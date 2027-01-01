import CapillaryCM.Round.Radii
import CapillaryLp.WideIntegral

/-! # The capillary area measure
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

theorem normal_jacobian (hY : NormalPatch R Γ ν Y Z) (hx : x ∈ disk n R) :
    (fderiv ℝ Y x).normDet = (fderiv ℝ Z x).normDet / gaussCurvature Γ ν (Y x) := by
  obtain ⟨T,h₁,h₂,_⟩ := normal_forms hY hx
  have hc := (hY.principal_positive hx).1
  have he : gaussCurvature Γ ν (Y x) = T.det := by
    rw [gaussCurvature,← esymm_top,hc,hY.principal_esymm hx le_rfl,md_top,
      Nat.choose_self,Nat.cast_one,one_mul,← h₁,det_mul,mul_div_cancel_left₀ _
        (hY.first_pos hx).det_pos.ne']
  have ht : 0 < T.det := by
    apply pos_of_mul_pos_right _ (hY.first_pos hx).det_pos.le
    rw [← det_mul,h₁]
    exact (hY.second_pos hx).det_pos
  rw [he,eq_div_iff ht.ne']
  apply (sq_eq_sq₀ (mul_nonneg (LinearMap.normDet_nonneg _) ht.le)
    (LinearMap.normDet_nonneg _)).mp
  rw [mul_pow,pairMatrix_det,pairMatrix_det,← firstForm,← firstForm,← h₂,← h₁,
    det_mul,det_mul,sq T.det,mul_assoc]

def areaOn (θ : ℝ) (Γ : Set (E (n+1))) (ν : E (n+1) → E (n+1)) (W : Set (E (n+1))) :=
  ∫ p in Γ ∩ translatedNormal θ ν ⁻¹' W, (1 - Real.cos θ * ⟪ν p,vertical n⟫) ∂μHE[n]

theorem area_density (hθ : Angle θ) (h : CapillarySurface θ Γ K ν)
    {W : Set (E (n+1))} (hW : MeasurableSet W) :
    areaOn θ Γ ν W =
      ∫ q in unitCap n θ ∩ W, Wide.weight θ q / gaussCurvature Γ ν
        (inverseNormal θ Γ ν q) ∂μHE[n] := by
  obtain ⟨Y,hY⟩ := parametrization h hθ
  have hb := model_bijective n hθ
  have hm := patch_measurable hY θ hW
  have hs : patchDomain (radius θ) θ (stereo (n:=n)) W ⊆ disk n (radius θ) := patch_subset
  have hi : unitCap n θ ∩ W = modelPoint θ '' patchDomain (radius θ) θ stereo W := by
    ext q
    constructor
    · rintro ⟨hq,hw⟩
      obtain ⟨x,hx,rfl⟩ := hb.surjOn hq
      exact ⟨x,⟨hw,hx⟩,rfl⟩
    · rintro ⟨x,⟨hw,hx⟩,rfl⟩
      exact ⟨hb.mapsTo hx,hw⟩
  have h₁ := TauCeti.integral_image_eq_integral_normDet_fderiv_smul hm
    (fun x _ => hY.diffY x) (fun _ hx => hY.immersion (hs hx)) (hY.surface.injOn.mono hs)
    (fun p => 1 - Real.cos θ * ⟪ν p,vertical n⟫)
  have h₂ := TauCeti.integral_image_eq_integral_normDet_fderiv_smul hm
    (fun x _ => (Wide.model_smooth n θ).differentiable (by simp) x)
    (fun x _ => by rw [model_D]; exact stereo_rank x) (hb.injOn.mono hs)
    (fun q => Wide.weight θ q / gaussCurvature Γ ν (inverseNormal θ Γ ν q))
  rw [finrank_euclideanSpace_fin] at h₁ h₂
  rw [areaOn,normal_patch_image hY θ,hi,h₁,h₂]
  refine setIntegral_congr_fun hm fun x hx => ?_
  rw [normal_jacobian hY (hs hx),model_D,weight_eq,translate_model,
    hY.normal _ (hs hx),patch_inverse hY h hθ (hs hx),smul_eq_mul,smul_eq_mul]
  ring

end CapillaryCM.Round
