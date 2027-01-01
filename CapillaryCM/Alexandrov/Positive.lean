import CapillaryCM.Alexandrov.Translations
import CapillaryLp.Extrema

/-! # A positive translate at an arbitrary contact angle
-/
noncomputable section

open Set Metric Filter Topology MeasureTheory TauCeti
open scoped NNReal RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryCM.Alexandrov

open CapillaryLp CapillaryLp.DiskSpace

variable {n k m j : ℕ} {R : ℝ} {α : ℝ≥0} {x y : E n}
    {u v w₀ f : E n → ℝ} {b d g w : E n → ℝ} {A B : E n → DualMat n} {t : ℝ}

open Matrix CapillaryCM.Round CapillaryLp.Wide

variable {θ : ℝ} {Γ : Set (E (n+1))} {K : Solid (n+1)} {ν : E (n+1) → E (n+1)}
    {Φ σ : E (n+1) → ℝ} {q : E (n+1)} {z : E n}

theorem Test.below (hg : Test R g) (hs : Supported R g K) (hy : ‖y‖ = R)
    (hx : x ∈ disk n R) : ⟪gradient g y,x⟫ ≤ g x := by
  have hh := hs.le hx (hs.mem (mem_disk.mpr hy.le))
  rw [hg.rim hy,horizontal,stereo_pair,zero_mul,add_zero,Round.rescale] at hh
  exact (mul_le_mul_iff_right₀ (scale_pos x)).mp hh

theorem Test.touch (hg : Test R g) (hR : 0 < R) (hx : x ∈ disk n R)
    (hl : ∀ y ∈ disk n R, ⟪z,y⟫ ≤ g y) (he : ⟪z,x⟫ = g x) :
    z = gradient g x := by
  let L : E n →L[ℝ] ℝ := innerSL ℝ z
  let f := g + (-1:ℝ) • ⇑L
  have hf : Test R f := hg.add ((Test.linear R L).smul _)
  have heq (y : E n) : f y = g y - ⟪z,y⟫ := by
    change g y + -1 * ⟪z,y⟫ = _
    ring
  have hz : f x = 0 := by rw [heq,he,sub_self]
  have hd := min_stationary_robin hR (hf.reg.diff hx) hx hf.robin
    (fun y hy => by rw [hz,heq]; exact sub_nonneg.mpr (hl y hy)) hz.ge
  have hc : fderiv ℝ f x = fderiv ℝ g x - L := by
    simp only [f,neg_smul,one_smul,← sub_eq_add_neg,
      fderiv_sub (hg.reg.diff hx) L.differentiableAt,L.hasFDerivAt.fderiv]
  rw [hc,sub_eq_zero] at hd
  apply ext_inner_right ℝ
  intro a
  rw [inner_gradient_left,hd]
  rfl

theorem rim_injective (hθ : Angle θ) (h : CapillarySurface θ Γ K ν)
    (he : Represents θ (capSupport θ Γ ν) g) (hg : Test (radius θ) g)
    (hx : ‖x‖ = radius θ) (hy : ‖y‖ = radius θ)
    (heq : gradient g x = gradient g y) : x = y := by
  have hm := model_bijective n hθ
  have hc (z : E n) (hz : ‖z‖ = radius θ) :
      translatedNormal θ ν (horizontal (gradient g z)) = modelPoint θ z := by
    rw [← hg.rim hz,he.contact_inverse hθ h hg.reg (mem_disk.mpr hz.le)]
    exact (inverse_right h hθ (hm.mapsTo (mem_disk.mpr hz.le))).2
  exact hm.injOn (mem_disk.mpr hx.le) (mem_disk.mpr hy.le) (by rw [← hc x hx,← hc y hy,heq])

theorem positive_translate (hθ : Angle θ) (hn : 0 < n) (h : CapillarySurface θ Γ K ν)
    (he : Represents θ (capSupport θ Γ ν) g) (hg : Test (radius θ) g) :
    ∃ z : E n, Positive (radius θ) (g + ⇑(innerSL ℝ z)) := by
  have hR := radius_pos hθ
  have hs := he.supported hθ h hg.reg
  let y := radius θ • e (⟨0,hn⟩ : Fin n)
  have hy : ‖y‖ = radius θ := rim_norm hR (norm_e _)
  have hz : ‖-y‖ = radius θ := (norm_neg _).trans hy
  have hne : y ≠ -y := by
    intro e
    have hl := congrArg (fun a => ⟪a,y⟫) e
    simp only [inner_neg_left,real_inner_self_eq_norm_sq,hy] at hl
    nlinarith
  refine ⟨(-1/2:ℝ) • (gradient g y + gradient g (-y)),fun x hx => ?_⟩
  have hu := hg.below hs hy hx
  have hv := hg.below hs hz hx
  have ht : ⟪gradient g y,x⟫ + ⟪gradient g (-y),x⟫ < 2 * g x := by
    by_contra! hle
    apply hne
    exact rim_injective hθ h he hg hy hz
      ((hg.touch hR hx (fun _ hw => hg.below hs hy hw) (by linarith)).trans
        (hg.touch hR hx (fun _ hw => hg.below hs hz hw) (by linarith)).symm)
  change 0 < g x + ⟪(-1/2:ℝ) • (gradient g y + gradient g (-y)),x⟫
  rw [real_inner_smul_left,inner_add_left]
  linarith only [ht]

end CapillaryCM.Alexandrov
