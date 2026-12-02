import hashlib, json, os, pathlib, shutil, stat, subprocess, time
W=pathlib.Path('/workspace/scratch/911358bbbac2'); D=W/'pnp-dec2/not-budget-compute'; R=W/'pequalnp-proofs'; C=R/'lean'
src=pathlib.Path('/home/agent/.elan/toolchains/leanprover--lean4---v4.36.0')
dst=W/'pnp-toolchains/leanprover--lean4---v4.36.0'; stage=dst.with_name(dst.name+'.copying'); backup=src.with_name(src.name+'.before-ext4-move')
def digest(p):
 h=hashlib.sha256()
 with p.open('rb') as f:
  for b in iter(lambda:f.read(8*1024*1024),b''):h.update(b)
 return h.hexdigest()
def manifest(root):
 data=[]
 for p in sorted(root.rglob('*')):
  s=p.lstat(); rec={'path':str(p.relative_to(root)),'mode':stat.S_IMODE(s.st_mode),'size':s.st_size}
  if stat.S_ISLNK(s.st_mode):rec.update(type='symlink',target=os.readlink(p))
  elif stat.S_ISDIR(s.st_mode):rec.update(type='directory'); rec.pop('size')
  elif stat.S_ISREG(s.st_mode):rec.update(type='file',sha256=digest(p))
  else:raise RuntimeError('Unexpected file type '+str(p))
  data.append(rec)
 return data
def shmem():
 return int(next(x.split()[1] for x in pathlib.Path('/proc/meminfo').read_text().splitlines() if x.startswith('Shmem:')))
def env_base():
 e={k:v for k,v in os.environ.items() if not k.startswith(('LEAN_','LAKE_')) and k!='ELAN_TOOLCHAIN'}
 e['PATH']='/home/agent/.elan/bin:'+e.get('PATH',''); e['LAKE_ARTIFACT_CACHE']='false';return e
def semantics():
 e=env_base()
 def run(a):return subprocess.check_output(a,cwd=C,env=e,text=True).strip()
 return {'version':run(['/home/agent/.elan/bin/lean','--version']),'lean_prefix':run(['/home/agent/.elan/bin/lean','--print-prefix']),'lake_sysroot':run(['/home/agent/.elan/bin/lake','env','python','-c',"import os;print(os.environ.get('LEAN_SYSROOT',''))"])}
protected=['lean/lakefile.toml','lean/lake-manifest.json','lean/lean-toolchain','tools/check-lean.mjs','lean/CheckLemma.lean','tools/build.sh','tools/bin/lake','lean/.lake/build/bin/checklemma']
def guard():return {p:digest(R/p) for p in protected}
def committed_guard():
 result={}
 for p in protected[:-1]:
  b=subprocess.check_output(['git','show','HEAD:'+p],cwd=R)
  result[p]=hashlib.sha256(b).hexdigest()
 return result
assert src.is_dir() and not src.is_symlink(),str(src)
assert not dst.exists() and not stage.exists() and not backup.exists(),'Destination/backup already exists'
start=time.monotonic(); report={'source':str(src),'destination':str(dst),'start_utc':time.strftime('%Y-%m-%dT%H:%M:%SZ',time.gmtime()),'shmem_before_kib':shmem(),'protected_before':guard(),'semantics_before':semantics()}
report['committed_source_hashes']=committed_guard()
assert all(report['protected_before'][p]==v for p,v in report['committed_source_hashes'].items()),'Checker/config differs from HEAD before move'
print('Hashing complete original toolchain',flush=True)
before=manifest(src); size=sum(x.get('size',0) for x in before if x['type']=='file'); free=shutil.disk_usage(W).free
report.update(file_count=sum(x['type']=='file' for x in before),entry_count=len(before),file_bytes=size,destination_free_before=free)
assert free>size+1024**3,'Insufficient disk margin'
(D/'toolchain-relocation-manifest-before.json').write_text(json.dumps({'root':str(src),'entries':before},indent=2))
print(json.dumps({'stage':'copying','files':report['file_count'],'bytes':size,'free':free}),flush=True)
dst.parent.mkdir(exist_ok=True)
shutil.copytree(src,stage,symlinks=True,copy_function=shutil.copy2)
print('Hashing copied toolchain',flush=True)
after=manifest(stage)
assert before==after,'Copied toolchain manifest mismatch; original retained'
(D/'toolchain-relocation-manifest-after.json').write_text(json.dumps({'root':str(dst),'entries':after},indent=2))
os.rename(stage,dst); os.rename(src,backup)
try:
 os.symlink(dst,src,target_is_directory=True)
 report['semantics_after']=semantics()
 assert report['semantics_before']['version']==report['semantics_after']['version'],'Version changed'
 for k in ['lean_prefix','lake_sysroot']:
  assert pathlib.Path(report['semantics_after'][k]).resolve()==dst,'Unexpected new sysroot'
 report['protected_after']=guard()
 assert report['protected_before']==report['protected_after'],'Protected checker/config bytes changed'
except BaseException:
 if src.is_symlink():src.unlink()
 os.rename(backup,src)
 raise
shutil.rmtree(backup)
report.update(shmem_after_kib=shmem(),seconds=time.monotonic()-start,manifest_equal=True,protected_equal=True,symlink_target=os.readlink(src),destination_free_after=shutil.disk_usage(W).free,status='completed')
(D/'toolchain-relocation-report.json').write_text(json.dumps(report,indent=2))
print(json.dumps(report,indent=2),flush=True)
