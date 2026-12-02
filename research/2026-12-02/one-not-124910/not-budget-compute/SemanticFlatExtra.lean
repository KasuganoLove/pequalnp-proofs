import Baseline125422

namespace PEqualNP.Research.SemanticFlatExtra
open PEqualNP.Outside.V_meta_125422__k13_aux

lemma bitLane_or_same {x y L : Nat} {P : Nat → Prop}
    (hx : bitLane x L P) (hy : bitLane y L P) :
    bitLane (x ||| y) L P := by
  refine ⟨lt_64_pow_lor hx.1 hy.1, fun l hl => ?_⟩
  rw [laneVal_lor]
  obtain ⟨hx1, hxP⟩ := hx.2 l hl
  obtain ⟨hy1, hyP⟩ := hy.2 l hl
  obtain ⟨h1, h2⟩ := bit01_or hx1 hy1
  exact ⟨h1, fun h => (h2 h).elim hxP hyP⟩

def enhanceFlags (w : W) (xa xb : Nat) : W :=
  ⟨w.tt, w.lo, w.hi, w.s0, w.s1,
    w.a ||| xa, w.b ||| xb, (w.a ||| xa) ||| (w.b ||| xb)⟩

lemma WWF_enhanceFlags {M : Nat} {pairs : List (Nat × Nat)}
    {lanes : List (Nat × Nat)} {w : W} {xa xb : Nat}
    (hw : WWF M pairs lanes w)
    (ha : bitLane xa lanes.length (fun l => w.tt &&& (lanes.getD l (0, 0)).1 = 0))
    (hb : bitLane xb lanes.length
      (fun l => w.tt &&& (lanes.getD l (0, 0)).1 = (lanes.getD l (0, 0)).1)) :
    WWF M pairs lanes (enhanceFlags w xa xb) := by
  exact ⟨hw.sub, hw.hlo, hw.hhi, hw.hs1, hw.hs0,
    bitLane_or_same hw.ha ha, bitLane_or_same hw.hb hb, rfl⟩

lemma bit01_le_or {x y : Nat} (hx : x ≤ 1) (hy : y ≤ 1) : x ≤ x ||| y := by
  have hx' : x = 0 ∨ x = 1 := by omega
  have hy' : y = 0 ∨ y = 1 := by omega
  rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl <;> decide

lemma enhanceFlags_c_domination {M : Nat} {pairs : List (Nat × Nat)}
    {lanes : List (Nat × Nat)} {w : W} {xa xb : Nat}
    (hw : WWF M pairs lanes w)
    (ha : bitLane xa lanes.length (fun l => w.tt &&& (lanes.getD l (0, 0)).1 = 0))
    (hb : bitLane xb lanes.length
      (fun l => w.tt &&& (lanes.getD l (0, 0)).1 = (lanes.getD l (0, 0)).1))
    {l : Nat} (hl : l < lanes.length) :
    laneVal w.c l ≤ laneVal (enhanceFlags w xa xb).c l := by
  have heq : (enhanceFlags w xa xb).c = w.c ||| (xa ||| xb) := by
    simp only [enhanceFlags, hw.hc]
    ac_rfl
  rw [heq, laneVal_lor, laneVal_lor]
  exact bit01_le_or ((WWF_c_bitLane hw).2 l hl).1
    (bit01_or (ha.2 l hl).1 (hb.2 l hl).1).1

def addExactFlat (w : W) (lanes : List (Nat × Nat)) : W :=
  enhanceFlags w (packFlatA w.tt lanes) (packFlatB w.tt lanes)

lemma WWF_addExactFlat {M : Nat} {pairs : List (Nat × Nat)}
    {lanes : List (Nat × Nat)} {w : W} (hw : WWF M pairs lanes w) :
    WWF M pairs lanes (addExactFlat w lanes) :=
  WWF_enhanceFlags hw (packFlatA_bitLane w.tt lanes) (packFlatB_bitLane w.tt lanes)

lemma addExactFlat_c_domination {M : Nat} {pairs : List (Nat × Nat)}
    {lanes : List (Nat × Nat)} {w : W} (hw : WWF M pairs lanes w)
    {l : Nat} (hl : l < lanes.length) :
    laneVal w.c l ≤ laneVal (addExactFlat w lanes).c l :=
  enhanceFlags_c_domination hw (packFlatA_bitLane w.tt lanes)
    (packFlatB_bitLane w.tt lanes) hl

end PEqualNP.Research.SemanticFlatExtra
