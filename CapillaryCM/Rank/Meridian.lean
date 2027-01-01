import CapillaryCM.Rank.Touching

/-! # The inward meridian at the contact point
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

theorem radial_direction_D (x : E n) :
    fderiv ℝ direction x x = (w x ^ 2)⁻¹ • direction x - (w x)⁻¹ • vertical n := by
  have hw := w_pos x
  have hd := normal_D x x
  rw [D_w,real_inner_self_eq_norm_sq] at hd
  have he : (x,(0:ℝ)) = w x • normal x - (0,1) := by
    simp [normal,smul_inv_smul₀ hw.ne',mul_inv_cancel₀ hw.ne']
  rw [he] at hd
  have hh : w x - ‖x‖^2 / w x = (w x)⁻¹ := by
    field_simp
    linarith only [w_sq x]
  rw [D_direction,direction,vertical,← map_smul,← map_smul,← map_sub]
  apply congrArg (ambient n)
  apply smul_right_injective (E n × ℝ) hw.ne'
  dsimp only
  rw [smul_sub,smul_inv_smul₀ hw.ne',smul_smul,
    show w x * (w x ^ 2)⁻¹ = (w x)⁻¹ by field_simp,← hh,sub_smul]
  exact (eq_sub_of_add_eq hd).trans (sub_right_comm _ _ _)

theorem stereo_radial_D (x : E n) :
    fderiv ℝ stereo x ((1/2:ℝ) • x) = (w x ^ 2)⁻¹ • stereo x - (w x)⁻¹ • direction x := by
  have hs : (w x ^ 2)⁻¹ = scale x / 2 := by rw [w_sq,scale]; ring
  have hd : fderiv ℝ scale x ((1/2:ℝ) • x) = (scale x / 2) * (scale x - 2) := by
    rw [scale_D,real_inner_smul_right,real_inner_self_eq_norm_sq]
    linear_combination -(scale x / 2) * scale_mul x
  rw [stereo_D,hd,stereo,direction,← map_smul,← map_smul,← map_sub]
  apply congrArg (ambient n)
  have hi : (w x)⁻¹ * (w x)⁻¹ = scale x / 2 := by rw [← sq,inv_pow,hs]
  simp only [normal,Prod.smul_mk,Prod.mk_sub_mk,smul_smul,smul_eq_mul,hi,hs,Prod.mk.injEq]
  constructor
  · rw [← add_smul,← sub_smul]
    congr 1
    ring
  · ring

theorem meridian_D (hy : -x ∈ chartRegion (tilt x)) :
    fderiv ℝ (transition (tilt x)) (-x) (-x) = (1/2:ℝ) • x := by
  have hh := transition_D hy (-x)
  rw [tilt_rim,radial_direction_D,map_sub,map_smul,map_smul,w_neg,tilt_point,tilt_pole] at hh
  exact stereo_rank x (hh.trans (stereo_radial_D x).symm)

end CapillaryCM.Round
