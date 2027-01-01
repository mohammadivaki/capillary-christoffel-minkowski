import CapillaryCM.Surface.Immersion

/-! # Hölder estimates in local coordinates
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

theorem holder_product {g : E n → W} (hf : ∀ x ∈ S, DifferentiableAt ℝ f x)
    (hg : ∀ x ∈ S, DifferentiableAt ℝ g x) (h₁ : Holds α (fderiv ℝ f) S)
    (h₂ : Holds α (fderiv ℝ g) S) :
    Holds α (fderiv ℝ (fun x => (f x,g x))) S := by
  refine ((h₁.prod h₂).clm (ContinuousLinearMap.prodL ℝ
    (𝕜:=ℝ) (E:=E n) (F:=X) (G:=W)).toContinuousLinearMap).congr fun x hx => ?_
  exact ((hf x hx).hasFDerivAt.prodMk (hg x hx).hasFDerivAt).fderiv.symm

theorem derivative_holder (hs : IsCompact S) (hα : 0 < α)
    (hf : ∀ x ∈ S, DifferentiableAt ℝ f x) (hg : ∀ x ∈ S, DifferentiableAt ℝ g (f x))
    (h₁ : Holds α (fderiv ℝ f) S) (h₂ : Holds α (fderiv ℝ g ∘ f) S) :
    Holds α (fderiv ℝ (g ∘ f)) S := by
  let op (p : (X →L[ℝ] W) × (E n →L[ℝ] X)) := p.1.comp p.2
  have hc : ContDiff ℝ 1 op := contDiff_fst.clm_comp contDiff_snd
  refine ((h₂.prod h₁).comp (g:=op) hα hs fun _ _ => hc.contDiffAt).congr (fun x hx => ?_)
  exact (fderiv_comp _ (hg _ hx) (hf _ hx)).symm

theorem smooth_holder (hs : IsCompact S) (hα : 0 < α) (ha : α ≤ 1)
    (hf : ∀ x ∈ S, ContDiffAt ℝ 1 f x) (hg : ∀ x ∈ S, ContDiffAt ℝ 2 g (f x))
    (h₁ : Holds α (fderiv ℝ f) S) : Holds α (fderiv ℝ (g ∘ f)) S := by
  refine derivative_holder hs hα (fun _ hx => (hf _ hx).differentiableAt one_ne_zero)
    (fun _ hx => (hg _ hx).differentiableAt (by norm_num)) h₁ ?_
  exact (holds_c1 ha hs hf).comp hα hs (fun _ hx => (hg _ hx).fderiv_right (by norm_num))

theorem second_holder (hs : IsCompact S) (hα : 0 < α) (ha : α ≤ 1)
    (hf : ∀ x ∈ S, ContDiffAt ℝ 2 f x) (hg : ∀ x ∈ S, ContDiffAt ℝ 3 g (f x))
    (h₂ : Holds α (fderiv ℝ (fderiv ℝ f)) S) :
    Holds α (fderiv ℝ (fderiv ℝ (g ∘ f))) S := by
  let op (p : X × (E n →L[ℝ] X)) := (fderiv ℝ g p.1).comp p.2
  let j (x) := (f x,fderiv ℝ f x)
  have hc (x) (hx : x ∈ S) : ContDiffAt ℝ 1 (fderiv ℝ f) x := (hf _ hx).fderiv_right (by norm_num)
  have hj (x) (hx : x ∈ S) : ContDiffAt ℝ 1 j x :=
    ((hf _ hx).of_le (by norm_num)).prodMk (hc _ hx)
  have ht (x) (hx : x ∈ S) : ContDiffAt ℝ 2 op (j x) :=
    (((hg _ hx).fderiv_right (m:=2) (by norm_num)).comp (j x) (f:=Prod.fst) contDiffAt_fst).clm_comp contDiffAt_snd
  have hb : Holds α (fderiv ℝ j) S := holder_product
    (fun _ hx => (hf _ hx).differentiableAt (by norm_num))
    (fun _ hx => (hc _ hx).differentiableAt one_ne_zero) (holds_c1 ha hs hc) h₂
  refine (smooth_holder hs hα ha hj ht hb).congr fun x hx => ?_
  have he : fderiv ℝ (g ∘ f) =ᶠ[𝓝 x] op ∘ j := by
    filter_upwards [(hf x hx).eventually (by simp : (2:WithTop ℕ∞) ≠ ∞),
      (hf x hx).continuousAt.eventually ((hg x hx).eventually (by simp : (3:WithTop ℕ∞) ≠ ∞))]
      with y hy hy'
    exact fderiv_comp y (hy'.differentiableAt (by norm_num)) (hy.differentiableAt (by norm_num))
  exact he.symm.fderiv_eq

end CapillaryCM.Surface
