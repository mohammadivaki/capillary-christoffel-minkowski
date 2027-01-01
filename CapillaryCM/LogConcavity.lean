import CapillaryLp.AF

/-! # The successive ratios of the mixed volumes and (5.2)
-/
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace CapillaryCM

open CapillaryLp

variable {n k : ℕ} {R : ℝ} {u v w₀ g f : E n → ℝ} {x y : E n}


namespace Ratios

variable {a : ℕ → ℝ} {i j : ℕ}

def PositiveTerms (a : ℕ → ℝ) (k : ℕ) := ∀ j ≤ k+1, 0 < a j

def Decreasing (a : ℕ → ℝ) (k : ℕ) :=
  ∀ j, 1 ≤ j → j ≤ k → a (j+1) / a j ≤ a j / a (j-1)

theorem decreasing (hp : PositiveTerms a k)
    (h : ∀ j, 1 ≤ j → j ≤ k → a (j-1) * a (j+1) ≤ a j ^ 2) :
    Decreasing a k := by
  intro j hj hjk
  rw [div_le_div_iff₀ (hp j (by omega)) (hp (j-1) (by omega)),mul_comm,← sq]
  exact h j hj hjk

theorem last_le (h : Decreasing a k) (hi : i ≤ k) :
    a (k+1) / a k ≤ a (i+1) / a i := by
  induction hi using Nat.decreasingInduction with
  | self => exact le_rfl
  | of_succ j hj ih =>
    exact ih.trans (by simpa using h (j+1) (by omega) hj)

/-- Multiply the first i estimates by the corresponding positive terms. -/
theorem product (hp : PositiveTerms a k) (h : Decreasing a k) (hi : i ≤ k) :
    (a (k+1) / a k) ^ i * a 0 ≤ a i := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h₀ := div_pos (hp (k+1) le_rfl) (hp k (by omega))
    have ht := (le_div_iff₀ (hp i (by omega))).mp (last_le h (i:=i) (by omega))
    rw [pow_succ',mul_assoc]
    exact (mul_le_mul_of_nonneg_left (ih (by omega)) h₀.le).trans ht

theorem last_eq (hk : 1 ≤ k) (hp : PositiveTerms a k) (h : Decreasing a k)
    (he : a (k+1)^k * a 0 = a k^(k+1)) :
    a (k+1) / a k = a k / a (k-1) := by
  let r := a (k+1) / a k
  have hr : 0 < r := div_pos (hp _ le_rfl) (hp _ (by omega))
  have hh : r ^ k * a 0 = a k := by
    unfold r
    rw [div_pow,div_mul_eq_mul_div,he,pow_succ',
      mul_div_cancel_right₀ _ (pow_pos (hp k (by omega)) k).ne']
  refine le_antisymm (h _ hk le_rfl) ((div_le_iff₀ (hp (k-1) (by omega))).mpr ?_)
  have ht := mul_le_mul_of_nonneg_left (product hp h (Nat.sub_le k 1)) hr.le
  rw [← mul_assoc,← pow_succ',Nat.sub_add_cancel hk] at ht
  exact hh.symm.le.trans ht

/-- If the successive ratios agree, the sequence is geometric. -/
theorem constant_product (hp : PositiveTerms a k)
    (he : ∀ j, 1 ≤ j → j ≤ k → a (j+1) / a j = a j / a (j-1)) :
    a (k+1)^k * a 0 = a k^(k+1) := by
  let r := a (k+1) / a k
  have hc (j) (hj : j ≤ k) : r = a (j+1) / a j := by
    induction hj using Nat.decreasingInduction with
    | self => rfl
    | of_succ j hj ih => exact ih.trans (by simpa using he (j+1) (by omega) hj)
  have hn (i) (hi : i ≤ k) : r^i * a 0 = a i := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ',mul_assoc,ih (by omega)]
      exact (eq_div_iff (hp i (by omega)).ne').mp (hc i (by omega))
  have ht := hn k le_rfl
  unfold r at ht
  rwa [div_pow,div_mul_eq_mul_div,div_eq_iff (pow_pos (hp k (by omega)) k).ne',
    ← pow_succ'] at ht

theorem root_iff (hk : 1 ≤ k) (hp : PositiveTerms a k) :
    (a (k+1) / a 0) ^ (1 / ((k:ℝ)+1)) ≤ (a k / a 0) ^ (1 / (k:ℝ)) ↔
      a (k+1) ^ k * a 0 ≤ a k ^ (k+1) := by
  have h₀ := hp 0 (by omega)
  have h₁ := hp k (by omega)
  have h₂ := hp (k+1) le_rfl
  rw [← Nat.cast_one (R:=ℝ),← Nat.cast_add, Nat.cast_one,one_div,one_div]
  rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) (show (k+1)*k ≠ 0 from Nat.mul_ne_zero (by omega) (by omega)),
    pow_mul,Nat.mul_comm (k+1),pow_mul,
    Real.rpow_inv_natCast_pow (div_pos h₂ h₀).le (by omega),
    Real.rpow_inv_natCast_pow (div_pos h₁ h₀).le (by omega),
    div_pow,div_pow,div_le_div_iff₀ (by positivity) (by positivity),pow_succ (a 0)]
  rw [mul_comm (a 0 ^ k),← mul_assoc,mul_le_mul_iff_left₀ (pow_pos h₀ k)]

theorem eq_5_2 (hk : 1 ≤ k) (hp : PositiveTerms a k) (h : Decreasing a k) :
    (a (k+1) / a 0) ^ (1 / ((k:ℝ)+1)) ≤ (a k / a 0) ^ (1 / (k:ℝ)) := by
  apply (root_iff hk hp).mpr
  have ht := product hp h (le_refl k)
  rwa [div_pow,div_mul_eq_mul_div,div_le_iff₀ (pow_pos (hp k (by omega)) k),
    ← pow_succ'] at ht

end Ratios

end CapillaryCM
