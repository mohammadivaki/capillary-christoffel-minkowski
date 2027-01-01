import CapillaryCM.Green.Divergence

/-! # The first derivatives in the boundary term
-/
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace CapillaryCM.Round

open CapillaryLp

variable {n k : ℕ} {R : ℝ} {u v w₀ g f : E n → ℝ} {x y : E n}


open CapillaryLp.Wide
open scoped Matrix.Norms.Elementwise

variable {θ : ℝ} {Γ Λ : Set (E (n+1))} {K : Solid (n+1)}
    {ν : E (n+1) → E (n+1)} {Φ σ : E (n+1) → ℝ} {φ : E n → ℝ}
    {q : E (n+1)} {z : E n}

variable {a b c d : E n} {Y Z : E n → E (n+1)} {r A B : ℝ}
open Matrix
open scoped Matrix.Norms.Elementwise

variable {H P D G : Mat n}

def current (u v : E n → ℝ) (x : E n) := v x • gradient u x - u x • gradient v x

def rowMap (a : E n) : E n →L[ℝ] Mat n :=
  LinearMap.toContinuousLinearMap {
    toFun := outer a
    map_add' := fun b c => outer_sum_right b c a
    map_smul' := fun t b => by simp [outer,vecMulVec_smul] }

theorem current_reg (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    ContDiffAt ℝ 1 (current u v) x :=
  ((hv.of_le (by norm_num : (1:WithTop ℕ∞) ≤ 2)).smul (grad_reg hu)).sub
    ((hu.of_le (by norm_num : (1:WithTop ℕ∞) ≤ 2)).smul (grad_reg hv))

theorem current_height (u v : E n → ℝ) (x : E n) :
    ⟪x,current u v x⟫ = u x * height v x - v x * height u x := by
  rw [current,inner_sub_right,real_inner_smul_right,real_inner_smul_right,
    real_inner_comm _ x,inner_gradient_left,real_inner_comm _ x,inner_gradient_left,height,height]
  ring

theorem current_D (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) (a : E n) :
    fderiv ℝ (current u v) x a =
      v x • fderiv ℝ (gradient u) x a + fderiv ℝ v x a • gradient u x -
      (u x • fderiv ℝ (gradient v) x a + fderiv ℝ u x a • gradient v x) := by
  have hh := ((cd2_diff hv).hasFDerivAt.smul (grad_diff hu).hasFDerivAt).sub
    ((cd2_diff hu).hasFDerivAt.smul (grad_diff hv).hasFDerivAt)
  rw [show fderiv ℝ (current u v) x = _ from hh.fderiv]
  rfl

theorem gradient_rows (hu : ContDiffAt ℝ 2 u x) :
    ∑ i, rowMap (e i) (fderiv ℝ (gradient u) x (e i)) = Hess u x := by
  refine Eq.trans ?_ (rows_sum (Hess u x))
  refine Finset.sum_congr rfl fun i _ => congrArg (outer (e i)) ?_
  apply ext_inner_right ℝ
  intro b
  rw [rows_eq,form_Hess hu,grad_pair hu]
  exact (hu.isSymmSndFDerivAt (by simp)).eq _ _

theorem gradient_cross (u : E n → ℝ) (x y : E n) :
    ∑ i, fderiv ℝ u x (e i) • rowMap (e i) y = outer (gradient u x) y := by
  simp_rw [← inner_gradient_left]
  exact outer_left _ _

theorem current_rows (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    ∑ i, rowMap (e i) (fderiv ℝ (current u v) x (e i)) =
      v x • Hess u x + outer (gradient v x) (gradient u x) -
        (u x • Hess v x + outer (gradient u x) (gradient v x)) := by
  simp only [current_D hu hv,map_sub,map_add,map_smul,Finset.sum_sub_distrib,
    Finset.sum_add_distrib,← Finset.smul_sum,gradient_rows hu,gradient_rows hv,gradient_cross]

theorem current_contract (hn : 0 < n) (hh : H.IsHermitian) (k : ℕ)
    (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    ∑ i, newton k H (rowMap (e i) (fderiv ℝ (current u v) x (e i))) =
      v x * newton k H (Hess u x) - u x * newton k H (Hess v x) := by
  rw [← map_sum,current_rows hu hv,map_sub,map_add,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,
    newton_outer hn hh k (gradient v x) (gradient u x)]
  ring

end CapillaryCM.Round
