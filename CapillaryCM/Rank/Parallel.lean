import CapillaryCM.Rank.Meridian
import CapillaryLp.RankMeridian

/-! # Parallel transport on the inward unit speed geodesic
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

open Meridian

theorem parallel_metric (hR : 0 < R) (hx : ‖x‖ = R) (hb : ⟪x,b⟫ = 0) (t s : ℝ) :
    metric (curve R x t) (w (curve R x t) • b + s • velocity R x t)
      (w (curve R x t) • b + s • velocity R x t) = ‖b‖^2 + s^2 := by
  let z := curve R x t
  let v := velocity R x t
  have hw := w_pos z
  have hz : ⟪z,b⟫ = 0 := by
    simp [z,curve,axis,real_inner_smul_left,hb]
  have hv : ⟪v,b⟫ = 0 := by simp [v,velocity,axis,real_inner_smul_left,hb]
  have h₁ : D2 w z (w z • b) v = 0 := by
    rw [D2_w,real_inner_smul_left,real_inner_comm v b,hv,real_inner_smul_right,hz]
    ring
  have h₂ : D2 w z v (w z • b) = 0 := by
    rw [D2_w,real_inner_smul_right,hv,real_inner_smul_right,hz]
    ring
  have h₃ : D2 w z (w z • b) (w z • b) / w z = ‖b‖^2 := by
    rw [D2_w,real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq,
      real_inner_smul_right,hz]
    field_simp
    ring
  have h₄ : D2 w z v v / w z = 1 := (CapillaryLp.metric_eq _ _ _).symm.trans
    (velocity_unit hR hx t)
  rw [CapillaryLp.metric_eq,split_bil h₁ h₂,add_div,h₃,mul_div_assoc,h₄,mul_one]

theorem parallel_field (hR : 0 < R) (hx : ‖x‖ = R) (hb : ⟪x,b⟫ = 0)
    {s : ℝ} (hs : ‖b‖^2 + s^2 = 1) :
    UnitParallel (curve R x) (velocity R x)
      (fun t => w (curve R x t) • b + s • velocity R x t) := by
  filter_upwards [curve_deriv hR hx,velocity_parallel hR hx] with t ht ht'
  refine ⟨?_,(parallel_metric hR hx hb t s).trans hs⟩
  have hd := (w_diff _).hasFDerivAt.comp_hasDerivAt t ht
  have htang : fderiv ℝ w (curve R x t) b = 0 := by
    rw [D_w]
    simp [curve,axis,real_inner_smul_left,hb]
  have he := (hd.smul_const b).add (ht'.1.const_smul s)
  change HasDerivAt (fun r => w (curve R x r) • b + s • velocity R x r)
    (_ • b + s • -connection (curve R x t) (velocity R x t) (velocity R x t)) t at he
  convert he using 1
  simp only [connection,map_add,map_smul,smul_eq_mul,htang,mul_zero,zero_add,
    smul_add,smul_smul,smul_sub,smul_neg]
  have hw := w_pos (curve R x t)
  field_simp
  module

theorem parallel_exists (hR : 0 < R) (hx : ‖x‖ = R) (ha : metric x a a = 1) :
    ∃ V : ℝ → E n, UnitParallel (curve R x) (velocity R x) V ∧ V 0 = a := by
  obtain ⟨b,t,hb,he⟩ := split_radial hR hx a
  let p := (w x)⁻¹ • b
  let s := -t * R / (w x)^2
  have hw := w_pos x
  have hp : ⟪x,p⟫ = 0 := by rw [show p = _ from rfl,real_inner_smul_right,hb,mul_zero]
  have hg := geodesic hR hx
  have h₀ : w (curve R x 0) • p + s • velocity R x 0 = a := by
    rw [hg.start,hg.inward,mu,smul_neg,smul_smul s,
      show s * (w x ^ 2 / R) = -t by unfold s; field_simp,neg_smul,neg_neg]
    rw [show w x • p = b from smul_inv_smul₀ hw.ne' b,← he]
  have hs := parallel_metric hR hx hp 0 s
  rw [h₀,hg.start,ha] at hs
  exact ⟨_,parallel_field hR hx hp hs.symm,h₀⟩

end CapillaryCM.Round
