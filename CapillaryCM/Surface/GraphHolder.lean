import CapillaryCM.Surface.NormalGraph

/-! # Hölder regularity of the third derivative in graph coordinates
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

theorem Graph.holder (h : Graph Y L G x) (hr : 0 < R)
    (hα : 0 < α) (ha : α ≤ 1) (hY : Regular R α 2 Y)
    (hcut : ∀ᶠ y in 𝓝 x, Y y ∈ upperHalf n → y ∈ disk n R) :
    ∃ ε : ℝ, 0 < ε ∧ Holds α (fderiv ℝ (fderiv ℝ (fderiv ℝ (Y ∘ G))))
      (closedBall (L (Y x)) ε ∩ (Y ∘ G) ⁻¹' upperHalf n) := by
  let c := L (Y x)
  have hm : ∀ᶠ z in 𝓝 c, Y (G z) ∈ upperHalf n → G z ∈ disk n R :=
    h.inv.continuousAt.eventually (by rw [h.center]; exact hcut)
  have hh := (h.inv.eventually (by simp)).and (h.right.eventuallyEq_nhds.and
    (h.transverse.and (((h.formula.fderiv (𝕜:=ℝ)).fderiv (𝕜:=ℝ)).and hm)))
  obtain ⟨ε,hε,he⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hh
  let S := closedBall c ε ∩ (Y ∘ G) ⁻¹' upperHalf n
  have hG : ∀ z ∈ S, ContDiffAt ℝ 2 G z := fun _ hz => (he hz.1).1
  have hs : IsCompact S := by
    refine (isCompact_closedBall _ _).inter_preimage ?_ ?_
    · exact fun z hz => (h.reg.contDiffAt.comp z (he hz).1).continuousAt.continuousWithinAt
    · exact isClosed_le continuous_const (continuous_id.inner continuous_const)
  have h₂ := inverse_holder hs hα ha hr (L.contDiff.comp h.reg) (hY.linear L) hG
    (fun z hz => (he hz.1).2.2.2.2 hz.2) (fun _ hz => (he hz.1).2.1)
  have h₃ := second_holder hs hα ha hG
    (g:=graphSlope (fderiv ℝ (Y ∘ G) c) (stereo x))
    (fun _ hz => (slope_smooth _ (he hz.1).2.2.1).of_le (by simp)) h₂
  exact ⟨ε,hε,h₃.congr fun z hz => (he hz.1).2.2.2.1.symm⟩

end CapillaryCM.Surface
