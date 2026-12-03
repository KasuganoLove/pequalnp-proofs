import PermanentTape

namespace Histogram33605

/-- Randomness can be shared: every individual binary permanent call fits
    in one polynomial-length prefix, before any deletion-parameter padding. -/
theorem oracle_budget {n m L a b : ℕ} (X : Finset (Fin n)) (d : ℕ)
    (hL : n + a + b + 8 ≤ L) (hm : m ≤ 2*n + (2*n)^2) :
    (m^2 + m + b + (a+extraConfidence X) + 5)^d ≤ L^(7*d) := by
  have posL : 1 ≤ L := by omega
  have hn : n ≤ L := by omega
  have hc : Nat.clog 2 (n/2+1) ≤ n := by
    apply Nat.clog_le_of_le_pow
    have h := Nat.lt_two_pow_self (n := n)
    omega
  have hx : X.card ≤ n := (Finset.card_le_univ X).trans_eq (Fintype.card_fin n)
  have hg : extraConfidence X ≤ 2*n := by unfold extraConfidence; omega
  have L2 : L ≤ L^2 := Nat.le_self_pow (by decide) L
  have m3 : m ≤ L^3 := calc
    m ≤ 2*n + (2*n)^2 := hm
    _ ≤ 2*L + (2*L)^2 := by gcongr
    _ ≤ 6*(L^2) := by nlinarith
    _ ≤ L*(L^2) := Nat.mul_le_mul_right _ (by omega)
    _ = L^3 := by ring
  have m6 : m^2 ≤ L^6 := calc
    m^2 ≤ (L^3)^2 := by gcongr
    _ = L^6 := by ring
  have pow36 : L^3 ≤ L^6 := Nat.pow_le_pow_right posL (by decide)
  have h6 : m ≤ L^6 := m3.trans pow36
  have coef : b+(a+extraConfidence X)+5 ≤ L^6 := calc
    b+(a+extraConfidence X)+5 ≤ 2*L := by omega
    _ ≤ L*L := Nat.mul_le_mul_right _ (by omega)
    _ = L^2 := by ring
    _ ≤ L^6 := Nat.pow_le_pow_right posL (by decide)
  have h : m^2 + m + b + (a+extraConfidence X) + 5 ≤ L^7 := calc
    _ ≤ 3 * L^6 := by omega
    _ ≤ L * L^6 := Nat.mul_le_mul_right _ (by omega)
    _ = L^7 := by ring
  calc
    _ ≤ (L^7)^d := Nat.pow_le_pow_left h d
    _ = L^(7*d) := (pow_mul ..).symm

end Histogram33605
