import CapillaryCM.Round.Kernel

/-! # The horizontal kernel at a solution
-/
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace CapillaryCM

open CapillaryLp

variable {n k : ℕ} {R : ℝ} {u v w₀ g f : E n → ℝ} {x y : E n}


open CapillaryLp.Wide
open scoped Matrix.Norms.Elementwise

variable {θ : ℝ} {Γ Λ : Set (E (n+1))} {K : Solid (n+1)}
    {ν : E (n+1) → E (n+1)} {Φ σ : E (n+1) → ℝ} {φ : E n → ℝ}
    {q : E (n+1)} {z : E n}

open Round

def HorizontalKernel (R : ℝ) (k : ℕ) (u w₀ : E n → ℝ) : Prop :=
  ∀ v, C2 R v → Robin R v → (∀ x ∈ disk n R, mixedVariation k u w₀ v x = 0) →
    EqOn v (fderiv ℝ v 0) (disk n R)

theorem Round.AffineRep.capillary (he : AffineRep θ σ u) (hθ : Acute θ)
    (hu : C2 (Real.tan θ) u) (hr : Robin (Real.tan θ) u) :
    CapillaryFunction θ σ := by
  have hs : C2 (Real.tan θ) (support u) := fun _ hx => support_cd2 (hu _ hx)
  have hc : ContDiffOn ℝ 2 σ (unitCap n θ) := cap_regular_of_chart (by simp) hθ hs he
  refine ⟨hc,fun q hq => ?_⟩
  rw [← normal_eq hθ hc hq]
  obtain ⟨x,hx,rfl⟩ := (zeta_bijective n hθ).surjOn hq.1
  rw [capConormal_zeta hθ hx (hs.diff hx) he,← show support u x =
    σ (zeta (Real.tan θ) x) from he hx,Real.cot_eq_cos_div_sin,← inv_div,
    ← Real.tan_eq_sin_div_cos,mu_iff hθ.tan_pos (hs.diff hx),lift_support]
  exact hr x ((zeta_ground hθ).mp hq.2)

theorem variation_on_cap (hθ : Acute θ) (hu : C2 (Real.tan θ) u)
    (hr : Robin (Real.tan θ) u) :
    ∃ σ, AffineRep θ σ u ∧ CapillaryFunction θ σ := by
  let σ := support u ∘ coordinates (Real.tan θ)
  have he : AffineRep θ σ u := by
    intro x _
    simp only [σ,Wide.pull,Function.comp_apply,coordinates_zeta]
  exact ⟨σ,he,he.capillary hθ hu hr⟩

theorem model_kernel (hR : 0 < R) (hk : 1 ≤ k) (hkn : k ≤ n)
    (hu : Cap R u) (hs : Smooth R u) :
    HorizontalKernel R k u (model R) := by
  obtain ⟨θ,hθ,rfl⟩ : ∃ θ, Acute θ ∧ R = Real.tan θ :=
    ⟨Real.arctan R,⟨Real.arctan_pos.mpr hR,Real.arctan_lt_pi_div_two R⟩,(Real.tan_arctan R).symm⟩
  obtain ⟨hi,h,_,_⟩ := theorem_2_5_chart (hk.trans hkn) hθ hu hs
  have he : AffineRep θ (capSupport θ _ _) u := support_chart h hθ hu hi
  intro v hv hr hL
  obtain ⟨Φ,hf,hΦ⟩ := variation_on_cap hθ hv hr
  obtain ⟨p,hp,hg⟩ := Round.lemma_5_4 (of_acute hθ) (hk.trans hkn) hk hkn h hΦ
    ((he.kernel_iff hf hθ hu.reg hv hk hkn).mpr hL)
  obtain ⟨⟨z,t⟩,rfl⟩ := (ambient n).surjective p
  have ht : t = 0 := (vertical_component (z,t)).symm.trans hp
  subst t
  let L : E n →L[ℝ] ℝ := InnerProductSpace.toDual ℝ (E n) z
  have hlin : EqOn v L (disk n (Real.tan θ)) := by
    intro x hx
    apply (div_left_inj₀ (w_pos x).ne').mp
    change v x / w x = ⟪z,x⟫ / w x
    rw [← hf.eq hx,hg _ ((zeta_bijective n hθ).mapsTo hx),
      real_inner_comm (zeta (Real.tan θ) x) ((ambient n) (z,0))]
    exact horizontal_zeta _ _ _
  have h₀ := zero_mem_disk n hR.le
  rw [disk_deriv_eq hR h₀ (hv.diff h₀) L.differentiableAt hlin,L.hasFDerivAt.fderiv]
  exact hlin

theorem lifted_kernel (hR : 0 < R) (hk : 1 ≤ k) (hkn : k ≤ n)
    (hu : Cap R u) (hs : Smooth R u) (hv : C2 R v) (hw : C2 R w₀)
    (he : EqOn v u (disk n R)) (hf : EqOn w₀ (model R) (disk n R)) :
    HorizontalKernel R k v w₀ := by
  intro g hg hr hm
  refine model_kernel hR hk hkn hu hs _ hg hr fun x hx => ?_
  rw [mixedVariation,← disk_Hess_eq hR hv hu.reg he hx,
    ← disk_Hess_eq hR hw (model_cap n R).reg hf hx]
  exact hm _ hx

end CapillaryCM
