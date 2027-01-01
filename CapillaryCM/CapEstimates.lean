import CapillaryCM.SmoothSupport
import CapillaryCM.Round.Gradient

/-! # The C² estimate on the spherical cap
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

open scoped NNReal

/-- The three estimates used in Proposition 4.10. -/
structure Round.SupportBounds (θ C B : ℝ) (σ : E (n+1) → ℝ) : Prop where
  value : ∀ q ∈ unitCap n θ, 0 < σ q ∧ σ q ≤ C
  gradient : ∀ q ∈ unitCap n θ, ‖Round.sphericalGradient θ σ q‖ ≤ C / Real.sin θ
  trace : ∀ q ∈ unitCap n θ, roundSigma θ 1 σ q ≤ B

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {S : Set Y} {P : Y → E n → ℝ}

/-- Lemmas 4.6, 4.8 and 4.9 with constants independent of the parameter. -/
theorem Family.cap_estimates (h : Family (Real.tan θ) S P) (hθ : Acute θ)
    (hk : 1 ≤ k) (hkn : k ≤ n) :
    ∃ C B : ℝ, 0 < C ∧ 1 ≤ B ∧ ∀ t ∈ S, ∀ u, Normalized (Real.tan θ) k (P t) u →
      Round.SupportBounds θ C B
        (capSupport θ (sheet (Real.tan θ) u) (outerNormal (Real.tan θ) u)) := by
  obtain ⟨C,hC,hb⟩ := h.support_bound hθ.tan_pos hk hkn
  obtain ⟨B,hB,ht⟩ := h.lemma_4_9 hθ.tan_pos hk hkn
  refine ⟨C,B,hC,hB,fun t ha u hu => ?_⟩
  have hn := hk.trans hkn
  obtain ⟨hs,he,hz⟩ := hu.centered_surface hn hθ
  have hp := he.positive_at_center hn hθ hs hz
  let σ := capSupport θ (sheet (Real.tan θ) u) (outerNormal (Real.tan θ) u)
  have hc : ∀ q ∈ unitCap n θ, 0 < σ q ∧ σ q ≤ C := by
    intro q hq
    obtain ⟨x,hx,rfl⟩ := (zeta_bijective n hθ).surjOn hq
    rw [show σ _ = _ from he.eq hx]
    exact hb t ha u hu.cap hp hu.equation x hx
  refine ⟨hc,fun _ hq => Round.lemma_4_8 (of_acute hθ) hs hc hq,?_⟩
  intro q hq
  obtain ⟨x,hx,rfl⟩ := (zeta_bijective n hθ).surjOn hq
  rw [he.sigma hθ hu.cap.reg hx hn]
  exact (ht t ha u hu.cap hu.c4 hu.equation x hx).1

/-- Pass from the spherical gradient to the derivative in the affine chart
using the position formula in Lemma 2.2. -/
theorem Round.SupportBounds.first {C B : ℝ} (hθ : Acute θ)
    (hu : Cap (Real.tan θ) u)
    (hs : CapillarySurface θ (sheet (Real.tan θ) u) K (outerNormal (Real.tan θ) u))
    (h : Round.SupportBounds θ C B
      (capSupport θ (sheet (Real.tan θ) u) (outerNormal (Real.tan θ) u)))
    (hx : x ∈ disk n (Real.tan θ)) :
    ‖fderiv ℝ u x‖ ≤ C / Real.sin θ + C := by
  have hh := (zeta_bijective n hθ).mapsTo hx
  have hi := Round.lemma_2_2_position (of_acute hθ) hs hh
  rw [inverse_position hs hθ (position_maps rfl) (fun _ hz => outerNormal_position hu hz) hx] at hi
  rw [norm_D1]
  refine (grad_radius _ _).trans ?_
  rw [hi]
  refine (norm_add_le _ _).trans (add_le_add (h.gradient _ hh) ?_)
  rw [norm_smul,(mem_unitCap.mp hh).2,mul_one,Real.norm_of_nonneg (h.value _ hh).1.le]
  exact (h.value _ hh).2

theorem Family.uniform_c2 (h : Family (Real.tan θ) S P) (hθ : Acute θ)
    (hk : 1 ≤ k) (hkn : k ≤ n) :
    ∃ D : ℝ≥0, ∀ t ∈ S, ∀ u, Normalized (Real.tan θ) k (P t) u →
      DiskSpace.JetBound (Real.tan θ) D u := by
  obtain ⟨C,B,hC,hB,hb⟩ := h.cap_estimates hθ hk hkn
  let M := C * Real.sqrt (1 + Real.tan θ ^ 2)
  have hM : 0 < M := by unfold M; positivity
  let D : ℝ≥0 := ⟨max M (max (C / Real.sin θ + C) B),by positivity⟩
  refine ⟨D,fun t ht u hu => ?_⟩
  obtain ⟨hs,he,_⟩ := hu.centered_surface (hk.trans hkn) hθ
  have ha := hb _ ht _ hu
  constructor
  · intro x hx
    obtain ⟨hp,hv⟩ := ha.value _ ((zeta_bijective n hθ).mapsTo hx)
    rw [he.eq hx] at hp hv
    rw [Real.norm_of_nonneg ((div_pos_iff_of_pos_right (w_pos x)).mp hp).le]
    exact ((div_le_iff₀ (w_pos x)).mp hv).trans
      ((mul_le_mul_of_nonneg_left (w_le hx) hC.le).trans (le_max_left _ _))
  · intro x hx
    exact (ha.first hθ hu.cap hs hx).trans ((le_max_left _ _).trans (le_max_right _ _))
  intro x hx
  have hh := ha.trace _ ((zeta_bijective n hθ).mapsTo hx)
  rw [he.sigma hθ hu.cap.reg hx (hk.trans hkn)] at hh
  exact (trace_controls_hessian (hk.trans hkn) hu.cap hx hB hh).2.1.trans
    ((le_max_right _ _).trans (le_max_right _ _))

end CapillaryCM
