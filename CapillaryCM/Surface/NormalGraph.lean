import CapillaryCM.Surface.ProjectionChart

/-! # Local graphs over the tangent space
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


open DiskSpace CapillaryCM.Round

variable {B : E n →L[ℝ] E (n+1)} {L : E (n+1) →L[ℝ] E n}
    {c : E n} {S : Set (E n)} {D : E n → E n →L[ℝ] E (n+1)}

structure Graph (Y : E n → E (n+1)) (L : E (n+1) →L[ℝ] E n)
    (G : E n → E n) (x : E n) : Prop where
  reg : ContDiff ℝ 2 Y
  tangent : ∀ y v, ⟪fderiv ℝ Y y v,stereo y⟫ = 0
  ker : L (stereo x) = 0
  inv : ContDiffAt ℝ 2 G (L (Y x))
  left : ∀ᶠ z in 𝓝 x, G (L (Y z)) = z
  right : (L ∘ Y) ∘ G =ᶠ[𝓝 (L (Y x))] id

theorem StrictSupport.graph (h : StrictSupport R u) (hu : ContDiff ℝ 3 u) (hx : x ∈ disk n R) :
    ∃ L G, Graph (Round.contact u) L G x := by
  let L := ContinuousLinearMap.adjoint (fderiv ℝ (Round.contact u) x)
  have hc := contact_two hu
  have hd := L.contDiff.contDiffAt (n:=2) |>.comp x hc.contDiffAt
  have hi : Function.Injective (fderiv ℝ (L ∘ Round.contact u) x) := by
    rw [fderiv_comp _ L.differentiableAt (hc.differentiable (by norm_num) _),L.fderiv]
    exact adjoint_inj (h.rank hx)
  obtain ⟨G,hG,hl,hr⟩ := inverse_two hd hi
  refine ⟨L,G,hc,fun y => contact_orthogonal (hu.contDiffAt.of_le (by norm_num)),?_,hG,hl,hr⟩
  apply ext_inner_right ℝ
  intro a
  rw [inner_zero_left]
  exact (ContinuousLinearMap.adjoint_inner_left (fderiv ℝ (Round.contact u) x) a (stereo x)).trans
    ((real_inner_comm _ _).trans (contact_orthogonal (h.reg _ hx) a))

namespace Graph

variable (h : Graph Y L G x)

include h

theorem center : G (L (Y x)) = x := h.left.self_of_nhds

theorem base : (Y ∘ G) (L (Y x)) = Y x := congrArg Y h.center

theorem derivative :
    ∀ᶠ z in 𝓝 (L (Y x)), DifferentiableAt ℝ (Y ∘ G) z ∧
      L.comp (fderiv ℝ (Y ∘ G) z) = ContinuousLinearMap.id ℝ (E n) ∧
      ∀ a, ⟪fderiv ℝ (Y ∘ G) z a,stereo (G z)⟫ = 0 := by
  filter_upwards [h.inv.eventually (by simp),h.right.eventuallyEq_nhds] with z hz he
  have hd := hz.differentiableAt (by norm_num)
  have hy := h.reg.differentiable (by norm_num) (G z)
  refine ⟨hy.comp _ hd,?_,fun a => ?_⟩
  · have hh : L ∘ (Y ∘ G) =ᶠ[𝓝 z] id := he
    have hl := hh.fderiv_eq (𝕜:=ℝ)
    rwa [fderiv_comp _ L.differentiableAt (hy.comp _ hd),L.fderiv,fderiv_id] at hl
  rw [fderiv_comp _ hy hd,ContinuousLinearMap.comp_apply,h.tangent]

theorem transverse : ∀ᶠ z in 𝓝 (L (Y x)), ⟪stereo (G z),stereo x⟫ ≠ 0 := by
  have hc := (((stereo_smooth n).continuous.continuousAt.comp h.inv.continuousAt).inner (𝕜:=ℝ)
    (continuousAt_const (y:=stereo x)))
  apply hc.eventually_ne
  rw [Function.comp_apply,h.center,real_inner_self_eq_norm_sq,stereo_unit]
  norm_num

theorem formula : fderiv ℝ (Y ∘ G) =ᶠ[𝓝 (L (Y x))]
    graphSlope (fderiv ℝ (Y ∘ G) (L (Y x))) (stereo x) ∘ G := by
  obtain ⟨_,hB,ht⟩ := h.derivative.self_of_nhds
  rw [h.center] at ht
  filter_upwards [h.derivative,h.transverse] with z hz ht'
  exact identify_slope (stereo_unit x) h.ker hB ht ht' hz.2.1 hz.2.2

theorem cubic : ContDiffAt ℝ 3 (Y ∘ G) (L (Y x)) :=
  one_derivative_more (h.derivative.mono fun _ hz => hz.1) h.formula
    (((slope_smooth _ h.transverse.self_of_nhds).of_le (by simp)).comp _ h.inv)

end Graph

end CapillaryCM.Surface
