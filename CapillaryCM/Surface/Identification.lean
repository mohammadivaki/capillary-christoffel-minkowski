import CapillaryCM.Surface.Curvature

/-! # Identification of the radius tensor

The inverse normal is the same function as in Section 2.
The bijectivity and inverse identities are adapted from CapillaryLp.TranslatedGauss.
-/
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff NNReal Matrix.Norms.Elementwise

namespace CapillaryCM.Surface

open CapillaryLp CapillaryLp.Wide

variable {n : ℕ} {R θ : ℝ} {Γ Λ : Set (E (n+1))} {K : Solid (n+1)}
    {ν : E (n+1) → E (n+1)} {Φ σ : E (n+1) → ℝ} {u v : E n → ℝ}
    {x y : E n} {Y Z : E n → E (n+1)} {F G : E n → E n}
    {q d e₀ a b z : E (n+1)} {r t : ℝ} {α : ℝ≥0}


open Matrix CapillaryCM.Round

theorem translated_normal_bijective (h : FiniteSurface θ Γ K ν) (hθ : Angle θ) :
    BijOn (translatedNormal θ ν) Γ (unitCap n θ) := by
  have hb := normal_bijective h hθ
  refine ⟨fun p hp => ?_,fun _ ha _ hb' he => hb.injOn ha hb' (sub_left_inj.mp he),fun q hq => ?_⟩
  · rw [← translate_iff,translate_normal]
    exact hb.mapsTo hp
  · obtain ⟨p,hp,he⟩ := hb.surjOn (translate_iff.mpr hq)
    exact ⟨p,hp,by rw [translatedNormal,he,translate,add_sub_cancel_right]⟩

theorem inverse_left (h : FiniteSurface θ Γ K ν) (hθ : Angle θ) (hq : q ∈ Γ) :
    inverseNormal θ Γ ν (translatedNormal θ ν q) = q :=
  (translated_normal_bijective h hθ).injOn.leftInvOn_invFunOn hq

theorem inverse_right (h : FiniteSurface θ Γ K ν) (hθ : Angle θ) (hq : q ∈ unitCap n θ) :
    inverseNormal θ Γ ν q ∈ Γ ∧ translatedNormal θ ν (inverseNormal θ Γ ν q) = q :=
  Function.invFunOn_pos ((translated_normal_bijective h hθ).surjOn hq)

theorem normal_inverse (h : FiniteSurface θ Γ K ν) (hθ : Angle θ) (hq : q ∈ unitCap n θ) :
    ν (inverseNormal θ Γ ν q) = translate θ q := by
  rw [← translate_normal θ ν, (inverse_right h hθ hq).2]

theorem FinitePatch.at_point (h : FinitePatch (radius θ) Γ ν Y stereo)
    (hs : FiniteSurface θ Γ K ν) (hθ : Angle θ) (hx : x ∈ disk n (radius θ)) :
    inverseNormal θ Γ ν (modelPoint θ x) = Y x := by
  have he : translatedNormal θ ν (Y x) = modelPoint θ x := by
    rw [translatedNormal,h.normal x hx]
    rfl
  rw [← he,inverse_left hs hθ (h.surface.mapsTo hx)]

theorem FinitePatch.matrix (h : FinitePatch R Γ ν Y stereo)
    (hu : C2 R u) (he : EqOn (contact u) Y (disk n R)) (hx : x ∈ disk n R) :
    secondForm Y stereo x = scale x ^ 2 • tensorMat u x := by
  refine form_ext (fun a b => ?_)
  rw [secondForm,pairMatrix_form,h.second_symm hx,← disk_deriv_eq h.positive hx
    (contact_diff (hu _ hx)) (h.diffY _) he,contact_form (hu _ hx),form_smul,
    ← tensorMat_pair (hu _ hx),sq,mul_assoc]

theorem FinitePatch.curvature (h : FinitePatch R Γ ν Y stereo)
    (hu : C2 R u) (he : EqOn (contact u) Y (disk n R)) (hx : x ∈ disk n R) :
    1 / gauss Γ ν (Y x) = (tensorMat u x).det := by
  rw [h.reciprocal hx,h.matrix hu he hx,matrix_eq,det_smul,det_smul,det_one,mul_one,
    mul_div_cancel_left₀ _ (pow_ne_zero _ (pow_ne_zero _ (scale_pos _).ne'))]

def chartSupport (Y : E n → E (n+1)) (x : E n) := ⟪Y x,stereo x⟫ / scale x

theorem FinitePatch.support_reg (h : FinitePatch R Γ ν Y stereo) :
    ContDiff ℝ 2 (chartSupport Y) :=
  (h.smoothY.inner ℝ h.smoothZ).div ((scale_smooth n).of_le (by simp))
    fun _ => (scale_pos _).ne'

theorem FinitePatch.positions (h : FinitePatch R Γ ν Y stereo) :
    EqOn (contact (chartSupport Y)) Y (disk n R) := by
  have he : rescale (chartSupport Y) = patchSupport Y := by
    funext y
    rw [Round.rescale,chartSupport,mul_div_cancel₀ _ (scale_pos y).ne']
    rfl
  intro x hx
  have h₁ := decompose x _ (contact_value (chartSupport Y) x).symm
    (contact_pairing h.support_reg.contDiffAt)
  rw [he] at h₁
  exact h₁.trans (decompose x (Y x) (f:=patchSupport Y) rfl
    (patchSupport_D (h.diffY x) (fun a => (h.orthogonal hx a).1))).symm

theorem FinitePatch.strict (h : FinitePatch (radius θ) Γ ν Y stereo)
    (hs : FiniteSurface θ Γ K ν) (hθ : Angle θ) :
    StrictSupport (radius θ) (chartSupport Y) := by
  have hu : C2 (radius θ) (chartSupport Y) := fun _ _ => h.support_reg.contDiffAt
  refine ⟨hu,?_,?_⟩
  · intro x hx
    have hm := mem_disk.mpr hx.le
    have hz : ⟪Y x,vertical n⟫ = 0 := (floor_iff hs hθ (h.surface.mapsTo hm)).mpr (by
      rw [h.normal _ hm,stereo_height,scale_rim hθ hx]; ring)
    rw [← h.positions hm,Round.contact,vertical_component] at hz
    change altitude _ _ = 0 at hz
    rw [altitude,height,mul_eq_zero,or_iff_right (scale_pos _).ne',sub_eq_zero] at hz
    exact hz.symm
  intro x hx
  have hp := h.second_pos hx
  rw [h.matrix hu h.positions hx] at hp
  have hl := hp.smul (inv_pos.mpr (sq_pos_of_pos (scale_pos x)))
  rwa [inv_smul_smul₀ (sq_pos_of_pos (scale_pos x)).ne'] at hl

end CapillaryCM.Surface
