import CapillaryCM.Minkowski.Angles
import CapillaryCM.Round.Affine

/-! # The smooth solutions of Section 5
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


def chart (θ : ℝ) (x : E n) := (radius θ)⁻¹ • changeChart x

theorem chart_mem (hθ : Acute θ) (hx : x ∈ disk n (Real.tan θ)) :
    chart θ x ∈ disk n 1 :=
  shrink_mem (radius_pos (of_acute hθ)) ((changeChart_bijOn n hθ).mapsTo hx)

theorem chart_reg (θ : ℝ) (x : E n) : ContDiffAt ℝ ∞ (chart θ) x :=
  (contDiffAt_const (c:=(radius θ)⁻¹)).smul (changeChart_smooth x)

theorem radius_bounds (hθ : Acute θ) :
    radius θ ≤ Real.sin θ ∧ Real.sin θ ≤ Real.tan θ := by
  have hc := hθ.cos_pos
  have hs := Real.sin_pos_of_pos_of_lt_pi hθ.1 (of_acute hθ).2
  rw [radius_eq_sin_div (of_acute hθ),Real.tan_eq_sin_div_cos]
  constructor
  · exact div_le_self hs.le (by linarith)
  exact (le_div_iff₀ hc).mpr (mul_le_of_le_one_right hs.le (Real.cos_le_one θ))

theorem DataFamily.between (h : DataFamily T U β D) (i : ℕ) :
    Between (Real.tan (T i)) β D (U i ∘ chart (T i)) := by
  intro x hx
  have hm := chart_mem (h.acute i) hx
  exact ⟨h.lower _ _ hm,(le_abs_self _).trans ((h.bounded _).val _ hm)⟩

theorem DataFamily.solution (h : DataFamily T U β D) (hn : 0 < n) (i : ℕ) :
    Attained (Real.tan (T i)) n (U i ∘ chart (T i)) := by
  have hθ := h.acute i
  have hreg : Smooth (Real.tan (T i)) (U i ∘ chart (T i)) :=
    fun x _ => (h.reg _).contDiffAt.comp x (chart_reg _ _)
  let Ψ (q : E (n+1)) := U i ((radius (T i))⁻¹ • project (translate (T i) q))
  have hd : data (T i) Ψ = U i := by
    funext x
    rw [data]
    unfold Ψ
    rw [translate_model,project_stereo,inv_smul_smul₀ (radius_pos (of_acute hθ)).ne']
  have he : EqOn (U i ∘ chart (T i)) (Wide.pull (T i) Ψ) (disk n (Real.tan (T i))) := by
    intro x _
    simp only [Function.comp_apply,chart,Wide.pull,Ψ,← model_change hθ,
      translate_model,project_stereo]
  apply smooth_determinant_chart hθ.tan_pos hn hreg
    (fun x hx => h.positive i _ (chart_mem hθ hx))
  rw [← balance_iff hθ hreg.reg.cont he,zero_iff (of_acute hθ)]
  unfold density
  rw [hd]
  exact h.balanced i

structure Approximants (T : ℕ → ℝ) (U V : ℕ → E n → ℝ) (β : ℝ) (D : ℝ≥0) : Prop
    extends DataFamily T U β D where
  dim : 0 < n
  normal : ∀ i, Normalized (Real.tan (T i)) n (U i ∘ chart (T i)) (V i)

theorem DataFamily.solve (h : DataFamily T U β D) (hn : 0 < n) :
    ∃ V, Approximants T U V β D := by
  choose V hV using h.solution hn
  exact ⟨V,h,hn,hV⟩

theorem Approximants.tan_lower (h : Approximants T U V β D) (i : ℕ) :
    β ≤ Real.tan (T i) :=
  (h.angle i).trans ((radius_bounds (h.acute i)).1.trans (radius_bounds (h.acute i)).2)

end CapillaryCM.Minkowski
