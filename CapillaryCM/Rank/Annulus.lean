import CapillaryCM.Rank.Barrier

/-! # Step 2 of Theorem 3.1 on the spherical annulus
-/
noncomputable section

open Set Metric Filter Topology Matrix
open scoped RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryCM.FRT

open CapillaryLp CapillaryLp.RankEquation

variable {n k : ℕ} {R A C r : ℝ} {a b c x y : E n} {u v f ψ : E n → ℝ}

theorem distance_gradient (hx : x ≠ 0) :
    gradient distance x = (‖x‖ * (1 + ‖x‖^2))⁻¹ • x := by
  apply ext_inner_right ℝ
  intro b
  rw [inner_gradient_left,real_inner_smul_left,distance_D hx]
  simp only [div_eq_mul_inv,mul_inv]
  ring

theorem unit_distance (hx : x ≠ 0) : gradientLength distance x = 1 := by
  have hn := norm_pos_iff.mpr hx
  have hp : 0 < ‖x‖ * (1 + ‖x‖^2) := by positivity
  have hh : rootNorm x x = ‖x‖ * (1 + ‖x‖^2) := by
    rw [rootNorm,w_sq,real_inner_self_eq_norm_sq,
      show (1 + ‖x‖^2) * (‖x‖^2 + (‖x‖^2)^2) = (‖x‖ * (1 + ‖x‖^2))^2 by ring,
      Real.sqrt_sq hp.le]
  rw [gradientLength,gradient_norm,distance_gradient hx,rootNorm_scale,hh,
    abs_of_pos (inv_pos.mpr hp),inv_mul_cancel₀ hp.ne']

theorem distanceSq_gradient (hx : x ≠ 0) :
    gradient distanceSq x = (2 * distance x) • gradient distance x := by
  apply ext_inner_right ℝ
  intro b
  rw [inner_gradient_left,real_inner_smul_left,inner_gradient_left,distanceSq_D hx]

theorem distanceSq_length (hx : x ≠ 0) : gradientLength distanceSq x = 2 * distance x := by
  have hu := unit_distance hx
  rw [gradientLength,gradient_norm] at hu
  rw [gradientLength,gradient_norm,distanceSq_gradient hx,rootNorm_scale,hu,mul_one,
    abs_of_pos (mul_pos zero_lt_two (distance_pos hx))]

theorem distanceSq_hessian (hx : x ≠ 0) :
    sphericalHessian distanceSq x =
      (2 - 2 * distance x * Real.cot (distance x)) • outer (gradient distance x) (gradient distance x)
        + (2 * distance x * Real.cot (distance x)) • gMat x := by
  have hc := distance_cd hx
  ext i j
  have ho : outer (gradient distance x) (gradient distance x) i j =
      ⟪gradient distance x,e j⟫ * ⟪gradient distance x,e i⟫ := by
    simpa [form,e,Matrix.mulVec,dotProduct] using
      outer_form (gradient distance x) (gradient distance x) (e j) (e i)
  have he := distance_hessian hx (e i) (e j)
  rw [covHess] at he
  rw [sphericalHessian,Matrix.of_apply,covHess,distanceSq_D hx,
    show distanceSq (n:=n) = fun y => distance y * distance y from funext fun _ => sq _,
    D2_mul hc hc,Matrix.add_apply,Matrix.smul_apply,Matrix.smul_apply,smul_eq_mul,smul_eq_mul,
    gMat,Matrix.of_apply,ho,inner_gradient_left,inner_gradient_left]
  linarith only [congrArg (fun z => 2 * distance x * z) he]

theorem distanceSq_outer (hx : x ≠ 0) :
    outer (gradient distanceSq x) (gradient distanceSq x) =
      (4 * distance x ^ 2) • outer (gradient distance x) (gradient distance x) := by
  rw [distanceSq_gradient hx]
  apply form_ext
  intro a b
  rw [form_smul,outer_form,outer_form,real_inner_smul_left,real_inner_smul_left]
  ring

/-- The contraction in Step 2, written for the lower test −w. -/
theorem annulus_contraction (hx : x ≠ 0) (k : ℕ) (u : E n → ℝ) (A R : ℝ) :
    linear k u x (sphericalHessian (test A R) x) =
      exponential A x * ((4*A^2*distance x^2 - 2*A + 2*A*distance x*Real.cot (distance x)) *
        linear k u x (outer (gradient distance x) (gradient distance x)) -
        2*A*distance x*Real.cot (distance x) * linear k u x (gMat x)) := by
  rw [test_contraction hx,distanceSq_outer hx,distanceSq_hessian hx]
  simp only [map_add,map_smul,smul_eq_mul]
  ring

end CapillaryCM.FRT
