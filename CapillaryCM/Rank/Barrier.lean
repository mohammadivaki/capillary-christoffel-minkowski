import CapillaryCM.Rank.Distance

/-! # The exponential barrier on a spherical annulus

The function test is −w in Step 2. Lower tests for the smallest
principal radius are positive multiples of test, possibly shifted
down by a constant.
-/
noncomputable section

open Set Metric Filter Topology Matrix
open scoped RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryCM.FRT

open CapillaryLp CapillaryLp.RankEquation

variable {n k : ℕ} {R A C r : ℝ} {a b c x y : E n} {u v f ψ : E n → ℝ}

def exponential (A : ℝ) (x : E n) := Real.exp (-A * distanceSq x)

def test (A R : ℝ) (x : E n) := exponential A x - Real.exp (-A * Real.arctan R ^ 2)

theorem test_cont (A R : ℝ) (n : ℕ) : Continuous (test (n:=n) A R) :=
  (Real.continuous_exp.comp (continuous_const.mul ((distance_cont n).pow 2))).sub continuous_const

theorem exponential_cd (hx : x ≠ 0) (A : ℝ) : ContDiffAt ℝ 2 (exponential A) x :=
  (contDiffAt_const.mul (distanceSq_cd hx)).exp

theorem test_cd (hx : x ≠ 0) (A R : ℝ) : ContDiffAt ℝ 2 (test A R) x :=
  (exponential_cd hx A).sub contDiffAt_const

theorem test_zero (hx : ‖x‖ = R) (A : ℝ) : test A R x = 0 := by
  simp [test,exponential,distanceSq,distance,hx]

theorem test_le (hA : 0 < A) (R : ℝ) (x : E n) : test A R x ≤ 1 :=
  (sub_le_self _ (Real.exp_pos _).le).trans (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hA.le) (sq_nonneg _)))

theorem exponential_D (hx : x ≠ 0) (A : ℝ) (a : E n) :
    fderiv ℝ (exponential A) x a = exponential A x * (-A * fderiv ℝ distanceSq x a) := by
  rw [show fderiv ℝ (exponential A) x = _ from
    ((cd2_diff (distanceSq_cd hx)).hasFDerivAt.const_smul (-A)).exp.fderiv]
  rfl

theorem test_D (hx : x ≠ 0) (A R : ℝ) (a : E n) :
    fderiv ℝ (test A R) x a = exponential A x * (-A * fderiv ℝ distanceSq x a) := by
  rw [show fderiv ℝ (test A R) x = _ from
    ((cd2_diff (exponential_cd hx A)).hasFDerivAt.sub_const
      (Real.exp (-A * Real.arctan R ^ 2))).fderiv,exponential_D hx]

theorem test_normal (hx : x ≠ 0) (hA : 0 < A) (R : ℝ) : fderiv ℝ (test A R) x x < 0 := by
  rw [test_D hx]
  exact mul_neg_of_pos_of_neg (Real.exp_pos _)
    (mul_neg_of_neg_of_pos (neg_neg_of_pos hA) (distanceSq_radial hx))

theorem test_gradient (hx : x ≠ 0) (A R : ℝ) :
    gradient (test A R) x = -A • (exponential A x • gradient distanceSq x) := by
  apply ext_inner_right ℝ
  intro b
  rw [inner_gradient_left,real_inner_smul_left,real_inner_smul_left,inner_gradient_left,test_D hx]
  ring

theorem test_length (hx : x ≠ 0) (hA : 0 < A) (R : ℝ) :
    gradientLength (test A R) x = A * (exponential A x * gradientLength distanceSq x) := by
  rw [gradientLength,gradient_norm,test_gradient hx,rootNorm_scale,rootNorm_scale,abs_neg,
    abs_of_pos hA,abs_of_pos (show 0 < exponential A x from Real.exp_pos _),gradientLength,gradient_norm]

theorem test_Hess (hx : x ≠ 0) (A R : ℝ) :
    Hess (test A R) x =
      exponential A x • (A^2 • outer (gradient distanceSq x) (gradient distanceSq x) -
        A • Hess distanceSq x) := by
  have hc := distanceSq_cd hx
  have hh : gradient (test A R) =ᶠ[𝓝 x]
      fun y => -A • (exponential A y • gradient distanceSq y) := by
    filter_upwards [eventually_ne_nhds hx] with y hy
    exact test_gradient hy A R
  have he : fderiv ℝ (fun y : E n => -A • (exponential A y • gradient distanceSq y)) x = _ :=
    (((cd2_diff (exponential_cd hx A)).hasFDerivAt.smul
    (grad_diff hc).hasFDerivAt).const_smul (-A)).fderiv
  apply form_ext
  intro b e
  rw [form_Hess (test_cd hx A R),← grad_pair (test_cd hx A R),hh.fderiv_eq,he,
    form_smul,form_sub,form_smul,form_smul,form_Hess hc,outer_form,← grad_pair hc]
  simp [real_inner_smul_left,inner_add_left,exponential_D hx,inner_gradient_left]
  ring

theorem test_contraction (hx : x ≠ 0) (k : ℕ) (u : E n → ℝ) (A R : ℝ) :
    linear k u x (sphericalHessian (test A R) x) =
      exponential A x * (A^2 * linear k u x (outer (gradient distanceSq x) (gradient distanceSq x)) -
        A * linear k u x (sphericalHessian distanceSq x)) := by
  rw [sphericalHessian_eq,test_Hess hx,test_gradient hx,sphericalHessian_eq]
  simp only [symOuter_smul_right,map_add,map_smul,map_sub,smul_eq_mul]
  ring

end CapillaryCM.FRT
