import CapillaryCM.Alexandrov.Direction
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import CapillaryLp.TraceMetric

/-! # The one-dimensional case of the local inequality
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

abbrev axis : E 1 := e 0
def coord : E 1 →L[ℝ] ℝ := innerSL ℝ axis

theorem coord_axis : coord axis = 1 := by
  change ⟪axis,axis⟫ = _
  rw [real_inner_self_eq_norm_sq,norm_e,one_pow]

theorem coord_smul (x : E 1) : coord x • axis = x := by
  have he := (EuclideanSpace.basisFun (Fin 1) ℝ).sum_repr x
  change ⟪axis,x⟫ • axis = x
  simpa [axis,e,EuclideanSpace.inner_single_left] using he

theorem factor (hR : 0 < R) (hu : Test R U) (hz : U 0 = 0) :
    ∃ V : E 1 → ℝ, ContDiff ℝ 1 V ∧ EqOn U (⇑coord * V) (disk 1 R) := by
  obtain ⟨f,hf,he⟩ := extend_disk (m:=2) hR (f:=U)
    (fun x hx => (hu.reg _ hx).contDiffWithinAt)
  have hc : ContDiff ℝ 1 (fderiv ℝ f) :=
    (show ContDiff ℝ 2 f from hf).fderiv_right (by norm_num)
  let F (z : E 1 × ℝ) := fderiv ℝ f (z.2 • z.1) axis
  have hd : ContDiff ℝ 1 F := (hc.comp (contDiff_snd.smul contDiff_fst)).clm_apply contDiff_const
  refine ⟨_,hd.parametric_intervalIntegral (n:=1) (μ:=volume) (a:=0) (b:=1),fun x hx => ?_⟩
  have hh (t : ℝ) : HasDerivAt (fun s : ℝ => f (s • x)) (coord x * F (x,t)) t := by
    have hl : HasDerivAt (fun s : ℝ => s • x) x t := by
      simpa only [one_smul] using (hasDerivAt_id' t).smul_const x
    have h := ((hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t hl)
    have h₁ : coord x * F (x,t) = fderiv ℝ f (t • x) x := by
      rw [show coord x * F (x,t) = fderiv ℝ f (t • x) (coord x • axis) from
        (map_smul (fderiv ℝ f (t • x)) (coord x) axis).symm,coord_smul]
    rw [h₁]
    exact h
  have hi : Continuous (fun t => coord x * F (x,t)) :=
    continuous_const.mul (hd.continuous.comp (continuous_const.prodMk continuous_id))
  have hs := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=1) (fun t _ => hh t)
    (hi.intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul,one_smul,zero_smul,he hx,
    he (zero_mem_disk 1 hR.le),hz,sub_zero] at hs
  exact hs.symm

theorem altitude_deriv (hu : ContDiffAt ℝ 2 U a) (G : E 1 → ℝ) :
    fderiv ℝ (altitude U) a axis = -coord a * Qop 1 G U a := by
  have he (H : Mat 1) : form H axis a = coord a * H 0 0 := by
    calc
      form H axis a = form H axis (coord a • axis) := by rw [coord_smul]
      _ = _ := by simp [form,axis,e,mulVec,dotProduct]
  rw [altitude_D hu,← tensorMat_pair hu,op_eq,newton,TraceEstimate.slot_one le_rfl,
    md_top,det_fin_one,he]
  ring

end Interval

end CapillaryCM.Alexandrov
