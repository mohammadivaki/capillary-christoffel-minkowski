import CapillaryCM.Minkowski.Control

/-! # Uniform estimates for the rescaled supports
-/
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace CapillaryCM.Minkowski

open CapillaryLp

variable {n k : ℕ} {R : ℝ} {u v w₀ g f : E n → ℝ} {x y : E n}


open CapillaryLp.Wide CapillaryCM.Round
open scoped Matrix.Norms.Elementwise NNReal

variable {θ : ℝ} {Γ Λ : Set (E (n+1))} {K : Solid (n+1)}
    {ν : E (n+1) → E (n+1)} {Φ σ : E (n+1) → ℝ} {φ : E n → ℝ}
    {q : E (n+1)} {z : E n}

variable {a b c d : E n} {Y Z : E n → E (n+1)} {r A B : ℝ}

variable {U V : ℕ → E n → ℝ} {M D : ℝ≥0}

variable {T : ℕ → ℝ} {β : ℝ} {i : ℕ}

open Matrix CapillaryLp.TraceEstimate

variable {H P Q : Mat n} {F : E n → ℝ}


open DiskSpace

theorem unit_bounds (hθ : Acute θ) (hn : 0 < n)
    (hu : Cap (Real.tan θ) u) (hp : Positive (Real.tan θ) u)
    (hx : x ∈ disk n (Real.tan θ)) (hh : ‖position u x‖ ≤ A) :
    ‖unitSupport θ u (chart θ x)‖ ≤ A ∧
    0 ≤ height (unitSupport θ u) (chart θ x) ∧ height (unitSupport θ u) (chart θ x) ≤ A := by
  have hw := w_pos x
  have hc : Nonobtuse θ := ⟨hθ.1,hθ.2.le⟩
  have h₀ : 0 < support u x := div_pos (hp _ hx) hw
  have hz : 0 < unitSupport θ u (chart θ x) := by
    rw [← unit_value hθ] at h₀
    exact (mul_pos_iff_of_pos_left (scale_pos _)).mp h₀
  have hh₀ : 0 ≤ height (unitSupport θ u) (chart θ x) := by
    have hl := hu.height_nn hn hx
    rw [unit_height hθ hu.reg hx] at hl
    exact nonneg_of_mul_nonneg_right hl (by positivity)
  have he : 1 ≤ scale (changeChart x) :=
    sub_nonneg.mp (hc.up ((changeChart_bijOn n hθ).mapsTo hx))
  rw [Real.norm_of_nonneg hz.le]
  refine ⟨(le_mul_of_one_le_left hz.le he).trans
    ((unit_value hθ u x).trans_le ((support_radius u x).trans hh)),hh₀,?_⟩
  have h₁ : 1 ≤ (w x + 1)/w x := (le_div_iff₀ hw).mpr (by linarith)
  exact (le_mul_of_one_le_left hh₀ h₁).trans
    ((unit_height hθ hu.reg hx).symm.trans_le ((height_le_position _ _).trans hh))

theorem Approximants.jet (h : Approximants T U V β D) :
    ∃ M : ℝ≥0, ∀ i, JetBound 1 M (unitSupport (T i) (V i)) := by
  obtain ⟨A,hA,hp⟩ := h.support_bound
  obtain ⟨B,hB,ht⟩ := h.trace_bound
  let C := 2 * (A+B)
  have hC : 0 < C := by unfold C; positivity
  refine ⟨⟨C * 2 + (A+A),by positivity⟩,fun i => ?_⟩
  have hθ := h.acute i
  have hn := h.dim
  have hu := h.normal i
  have h₀ := hu.pos hn hθ.tan_pos
  have hreg : C2 1 (unitSupport (T i) (V i)) := fun _ hx =>
    unit_reg hθ (by simp) hu.cap.reg hx
  have hv (x) (hx : x ∈ disk n 1) : ‖unitSupport (T i) (V i) x‖ ≤ A := by
    obtain ⟨z,hz,rfl⟩ := chart_onto n hθ hx
    exact (unit_bounds hθ hn hu.cap h₀ hz (hp i _ hz)).1
  have hh (x) (hx : x ∈ disk n 1) : ‖D2 (unitSupport (T i) (V i)) x‖ ≤ C := by
    obtain ⟨z,hz,rfl⟩ := chart_onto n hθ hx
    have hc := (coefficient_bounds h.pos (h.angle i)
      ((radius_bounds hθ).1.trans (Real.sin_le_one _)) hx).1
    obtain ⟨_,h₁,h₂⟩ := unit_bounds hθ hn hu.cap h₀ hz (hp i _ hz)
    exact hess_bound hn hreg hx hc hA.le hB.le h₁ h₂ (unit_psd hθ hu.cap hx)
      ((unit_trace hθ hn hu.cap.reg hz).trans_le (ht i _ hz))
  exact ⟨fun x hx => (hv x hx).trans (show A ≤ C * 2 + (A+A) by linarith),
    fun _ hx => first_bound hreg hx hA.le hC.le hv hh,
    fun x hx => (hh x hx).trans (show C ≤ C * 2 + (A+A) by linarith)⟩

end CapillaryCM.Minkowski
