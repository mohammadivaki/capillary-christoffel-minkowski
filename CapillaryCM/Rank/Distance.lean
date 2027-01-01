import CapillaryCM.Rank.Minimum
import CapillaryLp.RimNormals

/-! # Geodesic distance in a projective chart
-/
noncomputable section

open Set Metric Filter Topology Matrix
open scoped RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryCM.FRT

open CapillaryLp CapillaryLp.RankEquation

variable {n k : ℕ} {R A C r : ℝ} {a b c x y : E n} {u v f ψ : E n → ℝ}

def distance (x : E n) := Real.arctan ‖x‖

theorem distance_cos (x : E n) : Real.cos (distance x) = 1 / w x := by
  rw [distance,Real.cos_arctan,w_formula]

theorem distance_angle (x : E n) :
    distance x = Real.arccos ⟪direction x,vertical n⟫ := by
  have hp := Real.arctan_lt_pi_div_two ‖x‖
  rw [direction_vertical,← one_div,← distance_cos,Real.arccos_cos
    (show 0 ≤ distance x from Real.arctan_nonneg.mpr (norm_nonneg x)) (by unfold distance; linarith [Real.pi_pos])]

theorem distance_pos (hx : x ≠ 0) : 0 < distance x :=
  Real.arctan_pos.mpr (norm_pos_iff.mpr hx)

theorem distance_lt (x : E n) : distance x < Real.pi / 2 := Real.arctan_lt_pi_div_two _

theorem distance_cont (n : ℕ) : Continuous (distance (n:=n)) :=
  Real.continuous_arctan.comp continuous_norm

theorem distance_cd (hx : x ≠ 0) : ContDiffAt ℝ 2 distance x :=
  Real.contDiff_arctan.contDiffAt.comp x (contDiffAt_id.norm ℝ hx)

theorem distance_D (hx : x ≠ 0) (a : E n) :
    fderiv ℝ distance x a = ⟪x,a⟫ / ‖x‖ / (1 + ‖x‖^2) := by
  have hn := (hasFDerivAt_id (𝕜:=ℝ) x).norm hx
  have hd := (Real.hasDerivAt_arctan ‖x‖).comp_hasFDerivAt x hn
  rw [show fderiv ℝ distance x = _ from hd.fderiv]
  simp
  ring

theorem cos_hessian (hu : ContDiffAt ℝ 2 u x) (a b : E n) :
    covHess (fun z => Real.cos (u z)) x a b =
      -Real.cos (u x) * fderiv ℝ u x a * fderiv ℝ u x b -
        Real.sin (u x) * covHess u x a b := by
  have hd := (cd2_diff hu).hasFDerivAt.cos
  have he := ((fderiv_line (cd2_diff hu) a).sin.neg).mul (D2_line (cd2_diffD hu) a b)
  have hc := D2_line (cd2_diffD (ContDiffAt.cos hu)) a b
  have ht := he.unique (hc.congr_of_eventuallyEq (by
    have hh := (line_deriv x a 0).continuousAt.tendsto
    simp only [zero_smul,add_zero] at hh
    filter_upwards [hh.eventually (hu.eventually (by simp))] with t ht
    rw [show fderiv ℝ (fun z => Real.cos (u z)) (x+t • a) = _ from
      (cd2_diff ht).hasFDerivAt.cos.fderiv]
    rfl))
  simp only [zero_smul,add_zero] at ht
  rw [covHess,covHess,← ht,hd.fderiv]
  simp
  ring

theorem distance_hessian (hx : x ≠ 0) (a b : E n) :
    covHess distance x a b =
      Real.cot (distance x) * (metric x a b -
        fderiv ℝ distance x a * fderiv ℝ distance x b) := by
  have hh : tau (fun z => Real.cos (distance z)) x a b = 0 := by
    have he : (fun z : E n => Real.cos (distance z)) = support (fun _ => 1) :=
      funext distance_cos
    rw [he,tau_support contDiffAt_const]
    simp [D2]
  rw [tau,cos_hessian (distance_cd hx)] at hh
  have hp := Real.sin_pos_of_pos_of_lt_pi (distance_pos hx) (by linarith [distance_lt x,Real.pi_pos])
  rw [Real.cot_eq_cos_div_sin,div_mul_eq_mul_div,eq_div_iff hp.ne']
  linarith only [hh]

theorem distance_cot_bound (hx : x ≠ 0) :
    0 ≤ distance x * Real.cot (distance x) ∧ distance x * Real.cot (distance x) ≤ 1 := by
  have hp := norm_pos_iff.mpr hx
  rw [distance,Real.cot_eq_cos_div_sin,Real.cos_arctan,Real.sin_arctan,
    div_div_div_cancel_right₀ (by positivity),← mul_div_assoc,mul_one]
  exact ⟨div_nonneg (Real.arctan_nonneg.mpr hp.le) hp.le,
    (div_le_one hp).mpr (Real.arctan_le_self hp.le)⟩

def distanceSq (x : E n) := distance x ^ 2

theorem distanceSq_cd (hx : x ≠ 0) : ContDiffAt ℝ 2 distanceSq x := (distance_cd hx).pow 2

theorem distanceSq_D (hx : x ≠ 0) (a : E n) :
    fderiv ℝ distanceSq x a = 2 * distance x * fderiv ℝ distance x a := by
  have hd := (fderiv_line (cd2_diff (distance_cd hx)) a).pow 2
  simpa only [zero_smul,add_zero,Nat.cast_ofNat,Nat.reduceSub,pow_one] using
    (fderiv_line (cd2_diff (distanceSq_cd hx)) a).unique hd

theorem distanceSq_radial (hx : x ≠ 0) : 0 < fderiv ℝ distanceSq x x := by
  rw [distanceSq_D hx,distance_D hx,real_inner_self_eq_norm_sq]
  have h := distance_pos hx
  have hn := norm_pos_iff.mpr hx
  positivity

theorem distanceSq_grad_ne (hx : x ≠ 0) : gradient distanceSq x ≠ 0 := by
  intro he
  have hh := distanceSq_radial hx
  rw [← inner_gradient_left,he,inner_zero_left] at hh
  exact lt_irrefl _ hh

end CapillaryCM.FRT
