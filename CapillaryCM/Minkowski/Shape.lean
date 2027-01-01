import CapillaryCM.Minkowski.ScaleJet
import CapillaryCM.Minkowski.Acute
import CapillaryCM.Rank.Transfer

/-! # The support function and the curvature equation under dilation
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


def unitSupport (θ : ℝ) (u : E n → ℝ) :=
  dilate (radius θ) (toRound u)

theorem unit_reg {m : WithTop ℕ∞} (hθ : Acute θ) (hm : m ≤ ∞)
    (hu : ∀ x ∈ disk n (Real.tan θ), ContDiffAt ℝ m u x) (hx : x ∈ disk n 1) :
    ContDiffAt ℝ m (unitSupport θ u) x :=
  dilate_reg (toRound_reg hθ hm hu ((scale_mem (radius_pos (of_acute hθ))).mpr hx))

theorem chart_onto (n : ℕ) (hθ : Acute θ) :
    SurjOn (chart (n:=n) θ) (disk n (Real.tan θ)) (disk n 1) := by
  intro y hy
  have hr := radius_pos (of_acute hθ)
  obtain ⟨x,hx,he⟩ := (changeChart_bijOn n hθ).surjOn ((scale_mem hr).mpr hy)
  exact ⟨x,hx,by rw [chart,he,inv_smul_smul₀ hr.ne']⟩

theorem chart_rescale (hθ : Acute θ) (x : E n) :
    radius θ • chart θ x = changeChart x := smul_inv_smul₀ (radius_pos (of_acute hθ)).ne' _

theorem unit_value (hθ : Acute θ) (u : E n → ℝ) (x : E n) :
    scale (changeChart x) * unitSupport θ u (chart θ x) = support u x := by
  change scale _ * toRound u (radius θ • chart θ x) = _
  rw [chart_rescale hθ]
  exact toRound_rescale u x

theorem unit_robin (hθ : Acute θ) (hu : C2 (Real.tan θ) u) (hb : Robin (Real.tan θ) u) :
    Robin 1 (unitSupport θ u) := by
  intro x hx
  have hr := radius_pos (of_acute hθ)
  have he := rim_norm hr hx
  have hc := toRound_reg hθ (by simp) hu (mem_disk.mpr he.le)
  rw [unitSupport,dilate_deriv (cd2_diff hc)]
  exact toRound_robin hθ hu hb _ he

theorem unit_height (hθ : Acute θ) (hu : C2 (Real.tan θ) u)
    (hx : x ∈ disk n (Real.tan θ)) :
    height u x = (w x + 1) / w x * height (unitSupport θ u) (chart θ x) := by
  have hz := (scale_mem (radius_pos (of_acute hθ))).mpr (chart_mem hθ hx)
  have hc := toRound_reg hθ (by simp) hu hz
  rw [unitSupport,dilate_height (cd2_diff hc),chart_rescale hθ,toRound_height hθ hu hx]

theorem unit_shape (hθ : Acute θ) (hu : C2 (Real.tan θ) u) (hx : x ∈ disk n 1) :
    shape (radius θ) (unitSupport θ u) x = tensorMat (toRound u) (radius θ • x) := by
  have hr := radius_pos (of_acute hθ)
  exact shape_dilate hr (toRound_reg hθ (by simp) hu ((scale_mem hr).mpr hx))

theorem unit_sigma (hθ : Acute θ) (hu : C2 (Real.tan θ) u) (hk : k ≤ n)
    (hx : x ∈ disk n (Real.tan θ)) :
    (n.choose k:ℝ) * md k (shape (radius θ) (unitSupport θ u) (chart θ x)) 1 = sigma k u x := by
  rw [unit_shape hθ hu (chart_mem hθ hx),chart_rescale hθ,← scaled_zero,toRound_sigma hθ hu hx hk]

theorem unit_trace (hθ : Acute θ) (hn : 1 ≤ n) (hu : C2 (Real.tan θ) u)
    (hx : x ∈ disk n (Real.tan θ)) :
    tr 1 (shape (radius θ) (unitSupport θ u) (chart θ x)) = sigma 1 u x := by
  rw [tr_eq hn,det_one,div_one,← unit_sigma hθ hu hn hx,Nat.choose_one_right]

theorem unit_psd (hθ : Acute θ) (hu : Cap (Real.tan θ) u) (hx : x ∈ disk n 1) :
    (shape (radius θ) (unitSupport θ u) x).PosSemidef := by
  have hz := (scale_mem (radius_pos (of_acute hθ))).mpr hx
  have hd := toRound_reg hθ (by simp) hu.reg hz
  rw [unit_shape hθ hu.reg hx]
  refine psd_form (tensorMat_symm hd) fun b => ?_
  rw [tensorMat_form hd]
  exact div_nonneg (toRound_convex hθ hu.reg (fun _ hy v =>
    le_of_eq_or_lt (by
      rcases eq_or_ne v 0 with rfl|hn
      · simp
      exact Or.inr (hu.pos _ hy _ hn))) hz _) (scale_pos _).le

theorem Approximants.determinant (h : Approximants T U V β D) (i : ℕ)
    (hx : x ∈ disk n 1) :
    (shape (radius (T i)) (unitSupport (T i) (V i)) x).det = U i x := by
  obtain ⟨z,hz,rfl⟩ := chart_onto n (h.acute i) hx
  have hh := unit_sigma (h.acute i) (h.normal i).cap.reg (Nat.le_refl n) hz
  rw [Nat.choose_self,Nat.cast_one,one_mul,md_top,(h.normal i).equation hz] at hh
  exact hh

end CapillaryCM.Minkowski
