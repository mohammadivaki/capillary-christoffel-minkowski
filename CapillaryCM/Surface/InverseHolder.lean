import CapillaryCM.Surface.HolderCalculus

/-! # Hölder regularity of a local inverse up to the edge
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


open DiskSpace

variable {S : Set (E n)} {X W : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {f : E n → X} {g : X → W}

theorem diff_identity (hF : DifferentiableAt ℝ F (G x)) (hG : DifferentiableAt ℝ G x)
    (he : F ∘ G =ᶠ[𝓝 x] id) :
    (fderiv ℝ F (G x)).comp (fderiv ℝ G x) = ContinuousLinearMap.id ℝ (E n) ∧
    (fderiv ℝ G x).comp (fderiv ℝ F (G x)) = ContinuousLinearMap.id ℝ (E n) := by
  have hh := he.fderiv_eq (𝕜:=ℝ)
  rw [fderiv_comp _ hF hG,fderiv_id] at hh
  refine ⟨hh,ContinuousLinearMap.coe_injective ?_⟩
  exact (LinearMap.comp_eq_id_comm ℝ (E n) (f:=(fderiv ℝ F (G x)).toLinearMap)
    (g:=(fderiv ℝ G x).toLinearMap)).mp (congrArg ContinuousLinearMap.toLinearMap hh)

theorem inverse_holder (hs : IsCompact S) (hα : 0 < α) (ha : α ≤ 1) (hR : 0 < R)
    (hF : ContDiff ℝ 2 F) (h₂ : Regular R α 2 F)
    (hG : ∀ x ∈ S, ContDiffAt ℝ 2 G x) (hm : MapsTo G S (disk n R))
    (he : ∀ x ∈ S, F ∘ G =ᶠ[𝓝 x] id) :
    Holds α (fderiv ℝ (fderiv ℝ G)) S := by
  have h₁ : ∀ x ∈ S, ContDiffAt ℝ 1 G x := fun _ hx => (hG _ hx).of_le (by norm_num)
  obtain ⟨L,hl⟩ := compact_lipschitz hs h₁
  have hd : ContDiff ℝ 1 (fderiv ℝ F) := hF.fderiv_right (by norm_num)
  have hc : Regular R α 1 (fderiv ℝ F) :=
    h₂.diff hR (fun _ _ => hF.differentiable (by norm_num) _)
  have hb : Regular R α 0 (fderiv ℝ (fderiv ℝ F)) :=
    hc.diff hR (fun _ _ => hd.differentiable one_ne_zero _)
  have hh := derivative_holder hs hα (fun x hx => (h₁ _ hx).differentiableAt one_ne_zero)
    (fun _ _ => hd.differentiable one_ne_zero _)
    (holds_c1 ha hs (f:=fderiv ℝ G) (fun _ hx => (hG _ hx).fderiv_right (by norm_num)))
    (hb.holds.pre hl hm)
  have hi : ∀ x ∈ S, ContDiffAt ℝ 2 ContinuousLinearMap.inverse (fderiv ℝ F (G x)) := by
    intro x hx
    obtain ⟨hl,hr⟩ := diff_identity (hF.differentiable (by norm_num) _)
      ((h₁ _ hx).differentiableAt one_ne_zero) (he _ hx)
    exact (ContinuousLinearMap.IsInvertible.of_inverse hl hr).contDiffAt_map_inverse
  refine (smooth_holder hs hα ha (fun _ hx => hd.contDiffAt.comp _ (h₁ _ hx)) hi hh).congr
    fun x hx => ?_
  have hi' : ContinuousLinearMap.inverse ∘ (fderiv ℝ F ∘ G) =ᶠ[𝓝 x] fderiv ℝ G := by
    filter_upwards [(he x hx).eventuallyEq_nhds,(h₁ _ hx).eventually (by simp)] with z hz hz'
    obtain ⟨h₁,h₂⟩ := diff_identity (hF.differentiable (by norm_num) _)
      (hz'.differentiableAt one_ne_zero) hz
    exact ContinuousLinearMap.inverse_eq h₁ h₂
  exact hi'.fderiv_eq

end CapillaryCM.Surface
