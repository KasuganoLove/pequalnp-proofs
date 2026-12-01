#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <random>
#include <vector>
using namespace std;
struct Gate { int a, b, op; };
struct Candidate { vector<Gate> gates; int out0, out1, error, used, score; };
static int k, bound;
static uint64_t target, complement;
static vector<uint64_t> inputs;
static mt19937_64 generator;
static int rand_index(int n) { return generator() % n; }

static void evaluate(Candidate &c) {
  vector<uint64_t> values = inputs, deps(8, 0);
  for (int j = 0; j < k; ++j) {
    auto g = c.gates[j];
    values.push_back(g.op ? values[g.a] | values[g.b] : values[g.a] & values[g.b]);
    deps.push_back(deps[g.a] | deps[g.b] | (uint64_t(1) << j));
  }
  int e0 = 99, e1 = 99;
  vector<int> i0, i1;
  for (int i = 0; i < 8+k; ++i) {
    int a = __builtin_popcountll(values[i] ^ target);
    int b = __builtin_popcountll(values[i] ^ complement);
    if (a < e0) { e0 = a; i0.clear(); }
    if (a == e0) i0.push_back(i);
    if (b < e1) { e1 = b; i1.clear(); }
    if (b == e1) i1.push_back(i);
  }
  c.used = 100;
  for (int a : i0) for (int b : i1) {
    int cost = __builtin_popcountll(deps[a] | deps[b]);
    if (cost < c.used) { c.used = cost; c.out0 = a; c.out1 = b; }
  }
  c.error = e0+e1;
  c.score = 100*c.error+c.used;
}

static Candidate random_candidate() {
  Candidate c;
  for (int j = 0; j < k; ++j) c.gates.push_back({rand_index(8+j), rand_index(8+j), rand_index(2)});
  evaluate(c); return c;
}

static Candidate compact(Candidate c, bool print) {
  vector<bool> live(8+k, false);
  live[c.out0] = live[c.out1] = true;
  for (int j = k-1; j >= 0; --j) if (live[8+j]) live[c.gates[j].a] = live[c.gates[j].b] = true;
  vector<int> map(8+k, 0);
  for (int i = 0; i < 8; ++i) map[i] = i;
  Candidate out;
  for (int j = 0; j < k; ++j) if (live[8+j]) {
    auto g = c.gates[j]; map[8+j] = 8+out.gates.size();
    out.gates.push_back({map[g.a], map[g.b], g.op});
  }
  if (print) {
    printf("{\"mask\":%llu,\"bound\":%d,\"error\":%d,\"used\":%d,\"witness\":{\"gates\":[", (unsigned long long)target,bound,c.error,c.used);
    bool first = true;
    for (auto g : out.gates) { if (!first) printf(","); first=false; printf("[\"%s\",[%d,%d]]",g.op?"or":"and",g.a,g.b); }
    printf("],\"output\":%d,\"complement_output\":%d}}\n",map[c.out0],map[c.out1]);
  }
  while (int(out.gates.size()) < k) {
    int j = out.gates.size(); out.gates.push_back({rand_index(8+j),rand_index(8+j),rand_index(2)});
  }
  evaluate(out); return out;
}

int main(int argc, char **argv) {
  if (argc != 5 && argc != 6) return 2;
  target = strtoull(argv[1], nullptr, 10); complement = target ^ 65535;
  bound = atoi(argv[2]); int seconds = atoi(argv[3]); generator.seed(strtoull(argv[4],nullptr,10));
  k = min(60, max(24, 2*bound));
  for (int i=0; i<4; ++i) inputs.push_back(uint64_t(15)<<(4*i));
  for (int j=0; j<4; ++j) inputs.push_back(uint64_t(0x1111)<<j);
  auto start = chrono::steady_clock::now();
  Candidate parent = random_candidate();
  if (argc == 6) {
    ifstream seed(argv[5]);
    int count; seed >> count;
    if (!seed || count < 1 || count > k) return 2;
    for (int j = 0; j < count; ++j) {
      Gate g; seed >> g.a >> g.b >> g.op;
      if (!seed || g.a < 0 || g.b < 0 || g.a >= 8+j || g.b >= 8+j || g.op < 0 || g.op > 1) return 2;
      parent.gates[j] = g;
    }
    evaluate(parent);
  }
  Candidate best=parent;
  uint64_t steps=0, stale=0;
  while (chrono::duration<double>(chrono::steady_clock::now()-start).count() < seconds) {
    Candidate child=parent; int mutations=1+(rand_index(12)==0?rand_index(5):0);
    while (mutations--) {
      int j=rand_index(k), field=rand_index(3);
      if (field==0) child.gates[j].a=rand_index(8+j);
      else if (field==1) child.gates[j].b=rand_index(8+j);
      else child.gates[j].op=rand_index(2);
    }
    evaluate(child); ++steps; ++stale;
    if (child.score<=parent.score) parent=child;
    if (parent.score<best.score) { best=parent; stale=0; fprintf(stderr,"error=%d union_gates=%d steps=%llu\n",best.error,best.used,(unsigned long long)steps); }
    if (best.error==0 && best.used<=bound) { compact(best,true); return 0; }
    if (stale>200000) { parent=rand_index(4)?compact(best,false):random_candidate(); stale=0; }
  }
  compact(best,true); return 1;
}
