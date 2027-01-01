import CapillaryCM.Round.RegularArea
import CapillaryCM.Surface.Identification

/-! # The capillary area measure in charts of finite regularity

The area formula on p. 3 also applies at the regularity of Theorem 1.1.
The preimage calculation is adapted from CapillaryLp.WideLayer.
-/
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace CapillaryCM.Surface

open CapillaryLp

variable {n k : ℕ} {R : ℝ} {u v w₀ g f : E n → ℝ} {x y : E n}


open CapillaryLp.Wide
open scoped Matrix.Norms.Elementwise

variable {θ : ℝ} {Γ Λ : Set (E (n+1))} {K : Solid (n+1)}
    {ν : E (n+1) → E (n+1)} {Φ σ : E (n+1) → ℝ} {φ : E n → ℝ}
    {q : E (n+1)} {z : E n}

variable {a b c d : E n} {Y Z : E n → E (n+1)} {r A B : ℝ}

open Matrix CapillaryCM.Round

theorem normal_jacobian (hY : FinitePatch R Γ ν Y Z) (hx : x ∈ disk n R) :
    (fderiv ℝ Y x).normDet = (fderiv ℝ Z x).normDet / gauss Γ ν (Y x) := by
  obtain ⟨T,h₁,h₂,_⟩ := hY.normal_forms hx
  have hc := (hY.principal_positive hx).1
  have he : gauss Γ ν (Y x) = T.det := by
    rw [gauss,← esymm_top,hc,hY.principal_esymm hx le_rfl,md_top,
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

theorem FinitePatch.image (g : FinitePatch R Γ ν Y Z) (θ : ℝ) (W : Set (E (n+1))) :
    Γ ∩ translatedNormal θ ν ⁻¹' W = Y '' patchDomain R θ Z W := by
  ext q
  constructor
  · rintro ⟨hq,hw⟩
    obtain ⟨x,hx,rfl⟩ := g.surface.surjOn hq
    rw [mem_preimage,translatedNormal,g.normal _ hx] at hw
    exact ⟨_,⟨hw,hx⟩,rfl⟩
  rintro ⟨x,⟨hw,hx⟩,rfl⟩
  exact ⟨g.surface.mapsTo hx,by rw [mem_preimage,translatedNormal,g.normal _ hx]; exact hw⟩

theorem area_density (hθ : Angle θ) (h : FiniteSurface θ Γ K ν)
    {W : Set (E (n+1))} (hW : MeasurableSet W) :
    areaOn θ Γ ν W =
      ∫ q in unitCap n θ ∩ W, Wide.weight θ q / gauss Γ ν
        (inverseNormal θ Γ ν q) ∂μHE[n] := by
  obtain ⟨Y,hY⟩ := Surface.parametrization h hθ
  have hb := model_bijective n hθ
  have hm : MeasurableSet (patchDomain (radius θ) θ (stereo (n:=n)) W) :=
    ((Wide.model_smooth n θ).continuous.measurable hW).inter measurableSet_closedBall
  have hs : patchDomain (radius θ) θ (stereo (n:=n)) W ⊆ disk n (radius θ) := inter_subset_right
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
    (fun q => Wide.weight θ q / gauss Γ ν (inverseNormal θ Γ ν q))
  rw [finrank_euclideanSpace_fin] at h₁ h₂
  rw [areaOn,hY.image θ,hi,h₁,h₂]
  refine setIntegral_congr_fun hm fun x hx => ?_
  rw [normal_jacobian hY (hs hx),model_D,weight_eq,translate_model,
    hY.normal _ (hs hx),hY.at_point h hθ (hs hx),smul_eq_mul,smul_eq_mul]
  ring

theorem gauss_continuous (hθ : Angle θ) (h : FiniteSurface θ Γ K ν) :
    ContinuousOn ((fun q => 1 / gauss Γ ν (inverseNormal θ Γ ν q)) ∘ modelPoint θ)
      (disk n (radius θ)) := by
  obtain ⟨Y,hY⟩ := Surface.parametrization h hθ
  have hc : C2 (radius θ) (chartSupport Y) := fun _ _ => hY.support_reg.contDiffAt
  have hd : Continuous (fun H : Mat n => H.det) := continuous_id.matrix_det
  refine (hd.comp_continuousOn (tensor_cont hc)).congr (fun x hx => ?_)
  rw [Function.comp_apply,hY.at_point h hθ hx]
  exact hY.curvature hc hY.positions hx

theorem density_iff (hθ : Angle θ) (h : FiniteSurface θ Γ K ν)
    (hc : ContinuousOn Φ (unitCap n θ)) :
    HasDensity θ Γ ν Φ ↔
      ∀ q ∈ unitCap n θ, 1 / gauss Γ ν (inverseNormal θ Γ ν q) = Φ q := by
  have hd : HasDensity θ Γ ν (fun q => 1 / gauss Γ ν (inverseNormal θ Γ ν q)) := by
    intro W hW
    simp only [area_density hθ h hW,mul_one_div]
  exact ⟨fun hm _ hq => hd.unique hm hθ (gauss_continuous hθ h)
      (hc.comp (Wide.model_smooth n θ).continuous.continuousOn (model_bijective n hθ).mapsTo) hq,
    fun he => hd.congr hθ (fun _ hq => he _ hq)⟩

end CapillaryCM.Surface
