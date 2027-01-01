import CapillaryCM.Surface.Reconstruction

/-! # The construction of Theorem 2.5 at the regularity used in Theorem 4.4

For positive C³ supports we use local graphs of class C³. The contact angle
may equal π/2. These are precisely the approximants used in §4.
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


open CapillaryCM.Round

theorem StrictSupport.of_form (hu : C2 R u) (hr : Robin R u) (hp : Round.Strict R u) :
    StrictSupport R u := by
  refine ⟨hu,hr,fun x hx => ?_⟩
  have he (b : E n) (hb : b ≠ 0) : 0 < form (tensorMat u x) b b := by
    rw [tensorMat_form (hu x hx)]
    exact div_pos (hp _ hx b hb) (scale_pos x)
  apply Matrix.PosDef.of_dotProduct_mulVec_pos (tensorMat_symm (hu x hx))
  intro b hb
  simpa only [form,star_trivial,WithLp.ofLp_toLp] using he (WithLp.toLp 2 b) (by simpa)

theorem construction (hn : 0 < n) (hθ : Nonobtuse θ) (hu : ContDiff ℝ 3 u)
    (hp : Positive (radius θ) u) (hr : Robin (radius θ) u) (hs : Round.Strict (radius θ) u) :
    ∃ (Γ : Set (E (n+1))) (ν : E (n+1) → E (n+1)),
      FiniteSurface θ Γ (Round.body θ u) ν ∧
      (∀ q ∈ Γ, ∃ C : FiniteChart Γ ν q, ContDiffAt ℝ 3 C.X C.center) ∧
      FinitePatch (radius θ) Γ ν (Round.contact u) stereo ∧
      Represents θ (capSupport θ Γ ν) u := by
  have hc : C2 (radius θ) u := fun _ _ => hu.contDiffAt.of_le (by norm_num)
  have he := StrictSupport.of_form hc hr hs
  have h := he.reconstruct hθ hn hp hu
  have hY := he.patch hθ hu h
  refine ⟨_,_,h,he.charts (radius_pos hθ.angle) hθ.radius_le hu,hY,fun x hx => ?_⟩
  rw [Function.comp_apply,capSupport,hY.at_point h hθ.angle hx,translate_model,contact_value]

theorem FinitePatch.supported (h : FinitePatch (radius θ) Γ ν (Round.contact u) stereo)
    (hΓ : FiniteSurface θ Γ K ν) (hr : Robin (radius θ) u) :
    Supported (radius θ) u K := by
  refine ⟨hΓ.upper,hr,fun x hx => ?_⟩
  rw [← h.normal _ hx]
  exact hΓ.outward _ (h.surface.mapsTo hx)

end CapillaryCM.Surface
