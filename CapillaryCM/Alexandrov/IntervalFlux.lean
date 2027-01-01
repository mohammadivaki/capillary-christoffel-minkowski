import CapillaryCM.Alexandrov.Interval

/-! # The negative square in dimension one
-/
noncomputable section

open Set Metric Filter Topology MeasureTheory TauCeti
open scoped NNReal RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryCM.Alexandrov

open CapillaryLp CapillaryLp.DiskSpace

variable {n k m j : ℕ} {R : ℝ} {α : ℝ≥0} {x y : E n}
    {u v w₀ f : E n → ℝ} {b d g w : E n → ℝ} {A B : E n → DualMat n} {t : ℝ}

open Matrix CapillaryCM.Round CapillaryLp.Wide

namespace Interval

variable {U V G : E 1 → ℝ} {a : E 1}

theorem height_eq (hR : 0 < R) (hu : Test R U) (hv : ContDiff ℝ 1 V)
    (he : EqOn U (⇑coord * V) (disk 1 R)) (ha : a ∈ disk 1 R) :
    height U a = -(coord a)^2 * fderiv ℝ V a axis := by
  have hd := hv.differentiable (by simp) a
  have hx : fderiv ℝ V a a = coord a * fderiv ℝ V a axis :=
    (congrArg (fderiv ℝ V a) (coord_smul a).symm).trans (map_smul _ _ _)
  rw [height,disk_deriv_eq hR ha (hu.reg.diff ha) (coord.differentiableAt.mul hd) he,
    deriv_product coord.differentiableAt hd,coord.hasFDerivAt.fderiv,he ha,Pi.mul_apply,hx]
  ring

def field (U V : E 1 → ℝ) (x : E 1) := (V x * altitude U x) • axis
def remainder (V : E 1 → ℝ) (x : E 1) := scale x * (coord x * fderiv ℝ V x axis)^2

theorem remainder_cont (hv : ContDiff ℝ 1 V) : Continuous (remainder V) :=
  (scale_smooth 1).continuous.mul
    ((coord.continuous.mul ((hv.continuous_fderiv one_ne_zero).clm_apply continuous_const)).pow _)

theorem field_reg (hu : ContDiffAt ℝ 2 U a) (hv : ContDiff ℝ 1 V) :
    ContDiffAt ℝ 1 (field U V) a := by
  have hc : ContDiffAt ℝ 1 (height U) a := (point_reg hu).snd
  have hs : ContDiffAt ℝ 1 scale a := (scale_smooth 1).contDiffAt.of_le (by simp)
  have ht : ContDiffAt ℝ 1 (altitude U) a := hs.mul hc
  exact (hv.contDiffAt.mul ht).smul contDiffAt_const

theorem field_div (hR : 0 < R) (hu : Test R U) (hv : ContDiff ℝ 1 V)
    (he : EqOn U (⇑coord * V) (disk 1 R)) (ha : a ∈ disk 1 R) (G : E 1 → ℝ) :
    LinearMap.trace ℝ (E 1) (fderiv ℝ (field U V) a).toLinearMap =
      -(U a * Qop 1 G U a + remainder V a) := by
  have hd := hv.differentiable (by simp) a
  have hc := altitude_diff (hu.reg _ ha)
  have hh : fderiv ℝ (field U V) a axis = fderiv ℝ (V * altitude U) a axis • axis := by
    exact congrArg (fun L : E 1 →L[ℝ] E 1 => L axis)
      ((hd.mul hc).hasFDerivAt.smul_const axis).fderiv
  rw [LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin 1) ℝ)]
  simp only [EuclideanSpace.basisFun_apply,ContinuousLinearMap.coe_coe,Finset.univ_unique,
    Finset.sum_singleton]
  change ⟪axis,fderiv ℝ (field U V) a axis⟫ = _
  rw [hh,real_inner_smul_right,real_inner_self_eq_norm_sq,norm_e,one_pow,mul_one,
    deriv_product hd hc,altitude_deriv (hu.reg _ ha) G,he ha,Pi.mul_apply,
    altitude,height_eq hR hu hv he ha,remainder]
  ring

theorem field_integral (hR : 0 < R) (hu : Test R U) (hv : ContDiff ℝ 1 V)
    (he : EqOn U (⇑coord * V) (disk 1 R)) (G : E 1 → ℝ) :
    (∫ x in disk 1 R, U x * Qop 1 G U x + remainder V x) = 0 := by
  have hd := TauCeti.setIntegral_ball_trace_fderiv (μ:=volume) (0:E 1) hR.le
    (V:=field U V) (fun x hx => field_reg (hu.reg _ hx) hv)
  have hz (x : sphere (0:E 1) 1) : field U V (0 + R • (x:E 1)) = 0 := by
    simp [field,altitude,height_boundary hu.robin (sphere_mul (a:=x) hR)]
  simp only [hz,inner_zero_left,integral_zero,mul_zero] at hd
  refine neg_eq_zero.mp ?_
  rw [← integral_neg,disk,Measure.restrict_closedBall_eq_restrict_ball]
  exact Eq.trans (setIntegral_congr_fun measurableSet_ball fun _ hx =>
    (field_div hR hu hv he (ball_subset_closedBall hx) G).symm) hd

end Interval

end CapillaryCM.Alexandrov
