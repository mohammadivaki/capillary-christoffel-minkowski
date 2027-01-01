import CapillaryCM.GlobalAF

/-! # The two forms of the inequality for repeated arguments
-/
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace CapillaryCM

open CapillaryLp

variable {n k : ℕ} {R : ℝ} {u v w₀ g f : E n → ℝ} {x y : E n}


theorem power_to_roots {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hi : a ^ k * b ≤ c ^ (k+1)) :
    (d*a) ^ ((k:ℝ)/(k+1)) * (d*b) ^ (1/(k+1:ℝ)) ≤ d*c ∧
    ((d*a) ^ ((k:ℝ)/(k+1)) * (d*b) ^ (1/(k+1:ℝ)) = d*c ↔
      a ^ k * b = c ^ (k+1)) := by
  let e := (k:ℝ) + 1
  have he : 0 < e := by unfold e; positivity
  have pow (x : ℝ) (hx : 0 < x) (t : ℝ) : (x ^ (t/e)) ^ (k+1) = x ^ t := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hx.le,Nat.cast_add,Nat.cast_one,div_mul_cancel₀ _ he.ne']
  let r := (d*a) ^ ((k:ℝ)/e) * (d*b) ^ (1/e)
  have hr : 0 < r := by unfold r; positivity
  have hh : r ^ (k+1) = d ^ (k+1) * (a ^ k * b) := by
    unfold r
    rw [mul_pow,pow _ (mul_pos hd ha) k,pow _ (mul_pos hd hb) 1,Real.rpow_natCast,Real.rpow_one,
      mul_pow,pow_succ]
    ring
  change r ≤ d*c ∧ (r = d*c ↔ _)
  have hl : r ≤ d*c := by
    apply le_of_pow_le_pow_left₀ (n:=k+1) (by omega) (mul_pos hd hc).le
    rw [hh,mul_pow]
    exact mul_le_mul_of_nonneg_left hi (by positivity)
  refine ⟨hl,fun h => ?_,fun h => hl.antisymm ?_⟩
  · rw [h,mul_pow] at hh
    exact mul_left_cancel₀ (by positivity : d ^ (k+1) ≠ 0) hh.symm
  apply le_of_pow_le_pow_left₀ (n:=k+1) (by omega) hr.le
  rw [hh,mul_pow,h]

end CapillaryCM
