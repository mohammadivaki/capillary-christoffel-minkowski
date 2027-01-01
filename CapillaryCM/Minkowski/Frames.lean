import CapillaryCM.Minkowski.UnitBounds
import CapillaryCM.EvansKrylov
import CapillaryLp.JetIdentities

/-! # An elliptic equation on the reflected disk

The factor 2 puts the coefficient of the reflected matrix in [0,1].
The mixed determinant in the frame has degree n.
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

open CapillaryLp.EK
variable {J L : ℝ≥0} {p : ℕ → ℝ} {S : Set (Mat n)}

structure UnitFamily (p : ℕ → ℝ) (U V : ℕ → E n → ℝ) (β : ℝ) (D M : ℝ≥0) : Prop where
  dim : 0 < n
  pos : 0 < β
  left : ∀ i, β ≤ p i
  right : ∀ i, p i ≤ 1
  smooth : ∀ i, Smooth 1 (V i)
  robin : ∀ i, Robin 1 (V i)
  psd : ∀ i, ∀ x ∈ disk n 1, (shape (p i) (V i) x).PosSemidef
  eq : ∀ i, ∀ x ∈ disk n 1, (shape (p i) (V i) x).det = U i x
  lower : ∀ i, ∀ x ∈ disk n 1, β ≤ U i x
  lip : ∀ i, LipschitzOnWith D (U i) (disk n 1)
  jet : ∀ i, JetBound 1 M (V i)

theorem Approximants.family (h : Approximants T U V β D) :
    ∃ M, UnitFamily (radius ∘ T) U (fun i => unitSupport (T i) (V i)) β D M := by
  obtain ⟨M,hm⟩ := h.jet
  exact ⟨M,h.dim,h.pos,h.angle,fun i => ((radius_bounds (h.acute i)).1.trans (Real.sin_le_one _)),
    fun i _ hx => unit_reg (h.acute i) le_rfl (h.normal i).smooth hx,
    fun i => unit_robin (h.acute i) (h.normal i).cap.reg (h.normal i).cap.robin,
    fun i _ hx => unit_psd (h.acute i) (h.normal i).cap hx,
    fun i _ hx => h.determinant i hx,h.lower,
    fun i => (h.bounded i).val_lip (fun _ _ => (h.reg i).contDiffAt.of_le (by simp)),hm⟩

def reflectedShape (r : ℝ) (u : E n → ℝ) :=
  EK.reflect 1 (fun y => (2:ℝ) • shape r u y)

def leading (r : ℝ) (x : E n) :=
  shrink 1 x * (2 * coefficient r (EK.foot 1 x))⁻¹

def zeroth (r : ℝ) (u : E n → ℝ) (x : E n) :=
  EK.correction 1 u x - leading r x * (2 * height u (EK.foot 1 x))

theorem reflected_shape (r : ℝ) (u : E n → ℝ) (x : E n) :
    reflectedShape r u x = (2 * coefficient r (EK.foot 1 x)) • EK.reflect 1 (Hess u) x +
      (2 * height u (EK.foot 1 x)) • (1:Mat n) := by
  unfold reflectedShape EK.reflect EK.foot glue
  split
  · simp [shape,smul_add,smul_smul]
  · have hn := outer_ne zero_lt_one (show x ∈ DiskSpace.outer n 1 from le_of_not_ge ‹_›)
    simp [shape,map_smul,mirror_one hn,smul_add,smul_smul]

theorem leading_mem (hr : 0 < r) (hr' : r ≤ 1) (x : E n) :
    leading r x ∈ Icc (0:ℝ) 1 := by
  have hh := (coefficient_bounds hr le_rfl hr' (EK.foot_mem zero_lt_one x)).1
  have hh' : 1 ≤ 2 * coefficient r (EK.foot 1 x) := by linarith
  have hs := EK.shrink_mem zero_lt_one x
  exact ⟨mul_nonneg hs.1 (inv_nonneg.mpr (zero_le_one.trans hh')),
    (mul_le_of_le_one_right hs.1 (inv_le_one_of_one_le₀ hh')).trans hs.2⟩

theorem reflected_formula (hr : 0 < r) (hu : C2 1 u) (hb : Robin 1 u) (x : E n) :
    Hess (kelvin 1 u) x = leading r x • reflectedShape r u x + zeroth r u x • 1 := by
  have he : leading r x * (2 * coefficient r (EK.foot 1 x)) = shrink 1 x := by
    have := coefficient_pos hr (EK.foot 1 x)
    rw [leading,mul_assoc,inv_mul_cancel₀ (by positivity),mul_one]
  rw [kelvin_formula zero_lt_one hu hb,reflected_shape,smul_add,smul_smul,he,smul_smul,
    zeroth,sub_smul,add_assoc,add_sub_cancel]

theorem UnitFamily.md (h : UnitFamily p U V β D M) (i : ℕ) (x : E n) :
    CapillaryLp.md n (reflectedShape (p i) (V i) x) 1 =
      (2:ℝ)^n * U i (EK.foot 1 x) := by
  rw [md_top,reflectedShape,← md_top _ (EK.reflect 1 (fun _ => 1) x),
    reflect_md zero_lt_one,md_smul _ le_rfl,md_top,h.eq _ _ (EK.foot_mem zero_lt_one x)]

theorem UnitFamily.pd (h : UnitFamily p U V β D M) (i : ℕ) (x : E n) :
    (reflectedShape (p i) (V i) x).PosDef :=
  reflect_pd zero_lt_one (fun y hy => ((h.psd i y hy).posDef_iff_det_ne_zero.mpr
    ((h.eq i y hy).trans_ne (h.pos.trans_le (h.lower i y hy)).ne')).smul (by norm_num)) x

end CapillaryCM.Minkowski
