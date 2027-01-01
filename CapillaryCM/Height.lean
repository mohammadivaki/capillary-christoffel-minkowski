import CapillaryCM.Round.ChartControl
import CapillaryCM.Round.Volume

/-! # The hypersurfaces in the continuity argument
-/
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace CapillaryCM

open CapillaryLp

variable {n k : ℕ} {R : ℝ} {u v w₀ g f : E n → ℝ} {x y : E n}


open Round
open scoped NNReal Matrix.Norms.Elementwise

variable {θ δ : ℝ} {M : ℝ≥0}
    {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    {S : Set Y} {Φ : Y → E n → ℝ} {φ : E n → ℝ}

theorem normalized_hypersurface (hθ : Acute θ) (hk : 1 ≤ k) (hkn : k ≤ n)
    (hu : Normalized (Real.tan θ) k φ u) (hl : ∀ x ∈ disk n (Real.tan θ), δ ≤ φ x)
    {C : ℝ} (hb : ChartBound (Wide.radius θ) 2 C (toRound u)) :
    Controlled θ k C.toNNReal δ (sheet (Real.tan θ) u) (solid (Real.tan θ) u)
      (outerNormal (Real.tan θ) u) := by
  have hn := hk.trans hkn
  obtain ⟨h,hr,hb'⟩ := hu.centered_surface hn hθ
  refine ⟨h,hb',?_,?_⟩
  · obtain ⟨v,hv,hf⟩ := Represents.extend (m:=2) (Wide.of_acute hθ)
      (lemma_2_2_boundary (Wide.of_acute hθ) h).regular
    exact ⟨v,hv,hf,stereo_control hθ hr (fun _ _ => hv.contDiffAt) hf hb⟩
  · intro q hq
    obtain ⟨x,hx,rfl⟩ := (Wide.zeta_bijective n hθ).surjOn hq
    rw [hr.sigma hθ hu.cap.reg hx hkn,hu.equation hx]
    exact hl _ hx

/-- Apply Proposition 4.10 to the entire family before selecting a
subsequence. In particular every member satisfies the hypotheses of
Lemma 5.1 with the same constants. -/
theorem Path.hypersurfaces (h : Path (Real.tan θ) k S Φ) (hθ : Acute θ)
    (hk : 1 ≤ k) (hkn : k ≤ n) :
    ∃ (M : ℝ≥0) (δ : ℝ), 0 < δ ∧ ∀ t ∈ S, ∀ u, Normalized (Real.tan θ) k (Φ t) u →
      Controlled θ k M δ (sheet (Real.tan θ) u) (solid (Real.tan θ) u)
        (outerNormal (Real.tan θ) u) := by
  obtain ⟨C,hC,he⟩ := h.estimates.affine_bounds hθ.tan_pos hk hkn 2
  obtain ⟨D,_,hd⟩ := stereo_bounds n hθ 2 hC
  obtain ⟨δ,_,hδ,_,hl⟩ := h.family.uniform
  refine ⟨D.toNNReal,δ,hδ,fun t ht u hu => ?_⟩
  exact normalized_hypersurface hθ hk hkn hu (fun x hx => (hl _ ht _ hx).1)
    (hd u hu.smooth (he _ ht u hu))

end CapillaryCM
