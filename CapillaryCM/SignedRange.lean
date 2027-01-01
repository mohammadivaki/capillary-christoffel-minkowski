import CapillaryCM.Translations
import CapillaryLp.Steiner

/-! # The moment condition on the whole Robin space
-/
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace CapillaryCM

open CapillaryLp

variable {n k : ℕ} {R : ℝ} {u v w₀ g f : E n → ℝ} {x y : E n}


open Polynomial in
theorem coefficient_zero {a : ℕ → ℝ} (hk : k ≤ n)
    (he : ∀ᶠ t : ℝ in 𝓝 0, ∑ j ∈ Finset.range (n+1), a j * t^j = 0) : a k = 0 := by
  let P : ℝ[X] := ∑ j ∈ Finset.range (n+1), C (a j) * X^j
  obtain ⟨r,hr,h⟩ := Metric.eventually_nhds_iff.mp he
  have hp : P = 0 := by
    refine Polynomial.eq_of_infinite_eval_eq _ _ ((Set.Ioo_infinite hr).mono ?_)
    intro t ht
    have hh := h (y:=t) (by rw [dist_zero_right,Real.norm_of_nonneg ht.1.le]; exact ht.2)
    simpa [P,eval_finsetSum] using hh
  have hc : P.coeff k = a k := by
    simp [P,Finset.mem_range.mpr (Nat.lt_succ_of_le hk)]
  rw [← hc,hp,coeff_zero]

/-- Every mixed Hessian in §5 has zero first moments. Positivity and
strict convexity of the argument u are unnecessary. -/
theorem balanced_robin (hR : 0 < R) (hn : 0 < n) (hkn : k ≤ n)
    (hu : C2 R u) (hr : Robin R u) (hw : Cap R w₀) (hp : Positive R w₀) :
    Balanced R (mixedHess k u w₀) := by
  intro L
  let a (j : ℕ) := (n.choose j : ℝ) * integralPair R L (mixedHess j u w₀)
  have he : ∀ᶠ t : ℝ in 𝓝 0, ∑ j ∈ Finset.range (n+1), a j * t^j = 0 := by
    filter_upwards [hw.vary hp hu hr] with t ht
    unfold a integralPair
    rw [← integral_det_binomial hu hw.reg L.continuous.continuousOn Subset.rfl t]
    refine Eq.trans ?_ (balanced_mixed hR hn le_rfl ht.1 ht.2 hw L)
    refine setIntegral_congr_fun (disk_compact n R).measurableSet fun x hx => ?_
    have hc : C2 R (t • u) := fun _ hz => contDiffAt_const.smul (hu _ hz)
    rw [mixedHess,md_top,Hess_add (hw.reg _ hx) (hc _ hx),Hess_smul (hu _ hx)]
  exact (mul_eq_zero.mp (coefficient_zero hkn he)).resolve_left
    (Nat.cast_ne_zero.mpr (Nat.choose_pos hkn).ne')

end CapillaryCM
