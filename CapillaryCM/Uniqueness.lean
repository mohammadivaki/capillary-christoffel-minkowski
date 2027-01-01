import CapillaryCM.LocalAF

/-! # The equation determines the dilation factor
-/
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace CapillaryCM

open CapillaryLp

variable {n k : ℕ} {R : ℝ} {u v w₀ g f : E n → ℝ} {x y : E n}


theorem equal_scales (hR : 0 < R) (hk : 1 ≤ k) (hkn : k ≤ n)
    (hu : Cap R u) (hv : Cap R v) (hw : Cap R w₀)
    (he : EqOn (mixedHess k u w₀) (mixedHess k v w₀) (disk n R))
    {a : ℝ} {L : E n →L[ℝ] ℝ} (ha : 0 < a) (hL : EqOn v (a • u + ⇑L) (disk n R)) :
    a = 1 := by
  have hh : C2 R (a • u) := fun _ h => contDiffAt_const.smul (hu.reg _ h)
  have hc : C2 R (a • u + ⇑L) := fun _ h => (hh _ h).add L.contDiff.contDiffAt
  have h₀ := zero_mem_disk n hR.le
  have hh' := he h₀
  have hp := md_pos (hu.Hess_posDef h₀) (hw.Hess_posDef h₀) k
  rw [mixedHess,mixedHess,disk_Hess_eq hR hv.reg hc hL h₀,Hess_add (hh _ h₀) L.contDiff.contDiffAt,
    Hess_smul (hu.reg _ h₀),linear_hess,add_zero,md_smul k hkn] at hh'
  have he' : a ^ k = 1 ^ k := by
    rw [one_pow]
    apply mul_right_cancel₀ hp.ne'
    rw [one_mul,hh'.symm]
  exact le_antisymm (le_of_pow_le_pow_left₀ (by omega) zero_le_one he'.le)
    (le_of_pow_le_pow_left₀ (by omega) ha.le he'.ge)

end CapillaryCM
