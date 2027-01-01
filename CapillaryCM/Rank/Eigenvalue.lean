import CapillaryCM.Rank.Matrix

/-! # The smallest eigenvalue of the raised tensor
-/
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace CapillaryCM.Round

open CapillaryLp

variable {n k : ℕ} {R : ℝ} {u v w₀ g f : E n → ℝ} {x y : E n}


open CapillaryLp.Wide
open scoped Matrix.Norms.Elementwise

variable {θ : ℝ} {Γ Λ : Set (E (n+1))} {K : Solid (n+1)}
    {ν : E (n+1) → E (n+1)} {Φ σ : E (n+1) → ℝ} {φ : E n → ℝ}
    {q : E (n+1)} {z : E n}

variable {a b c d : E n} {Y Z : E n → E (n+1)} {r A B : ℝ}

open Matrix

def lowerBounds (θ : ℝ) (σ : E (n+1) → ℝ) (q : E (n+1)) :=
  {t : ℝ | ∀ b : E n, t * roundMetric (roundIndex θ q) b b ≤ tensor θ σ q b b}

def smallest (θ : ℝ) (σ : E (n+1) → ℝ) (q : E (n+1)) := sSup (lowerBounds θ σ q)

theorem Represents.lower (he : Represents θ σ u) (hθ : Angle θ) (hu : C2 (radius θ) u)
    (hx : x ∈ disk n (radius θ)) (r : ℝ) :
    r ∈ lowerBounds θ σ (modelPoint θ x) ↔
      ∀ a : E n, r * ‖a‖^2 ≤ CapillaryLp.form (tensorMat u x) a a := by
  simp only [lowerBounds,mem_ofPred_eq,roundIndex,translate_model,project_stereo,
    metric_eq,real_inner_self_eq_norm_sq,he.form hθ hu hx]
  exact forall_congr' fun a => by
    rw [mul_left_comm,mul_le_mul_iff_right₀ (sq_pos_of_pos (scale_pos x))]

theorem Represents.radii_symm (he : Represents θ σ u) (hθ : Angle θ) (hu : C2 (radius θ) u)
    (hx : x ∈ disk n (radius θ)) : (radiiMatrix θ σ (modelPoint θ x)).IsHermitian := by
  rw [he.matrix hθ hu hx]
  exact (tensorMat_symm (hu _ hx)).smul (by exact star_trivial _)

theorem Represents.smallest_eigenvalue (he : Represents θ σ u) (hn : 0 < n) (hθ : Angle θ)
    (hu : C2 (radius θ) u) (hx : x ∈ disk n (radius θ)) :
    IsLeast (Set.range (raised_symm (metricMatrix θ (modelPoint θ x))
      (he.radii_symm hθ hu hx)).eigenvalues) (smallest θ σ (modelPoint θ x)) := by
  let e := (raised_symm (metricMatrix θ (modelPoint θ x)) (he.radii_symm hθ hu hx)).eigenvalues
  have hh (r : ℝ) : r ∈ lowerBounds θ σ (modelPoint θ x) ↔ ∀ i, r ≤ e i := by
    unfold e
    rw [he.lower hθ hu hx,form_lower_iff (metricMatrix_pos _ _) (he.radii_symm hθ hu hx)]
    simp only [he.matrix hθ hu hx,metricMatrix,roundIndex,translate_model,project_stereo,
      matrix_eq,form_smul,form_one,real_inner_self_eq_norm_sq]
    exact forall_congr' fun a => by
      rw [mul_left_comm,mul_le_mul_iff_right₀ (sq_pos_of_pos (scale_pos x))]
  have hi : (Set.range e).Nonempty := ⟨_,⟨0,hn⟩,rfl⟩
  obtain ⟨l,hl⟩ := (Set.finite_range e).isCompact.exists_isLeast hi
  have hg : IsGreatest (lowerBounds θ σ (modelPoint θ x)) l :=
    ⟨(hh l).mpr fun i => hl.2 ⟨i,rfl⟩,fun r hr => by
      obtain ⟨i,hi⟩ := hl.1
      exact ((hh r).mp hr i).trans_eq hi⟩
  rw [smallest,hg.csSup_eq]
  exact hl

theorem Represents.smallest_form (he : Represents θ σ u) (hn : 0 < n) (hθ : Angle θ)
    (hu : C2 (radius θ) u) (hx : x ∈ disk n (radius θ)) :
    IsLeast (Set.range (tensorMat_symm (hu _ hx)).eigenvalues) (smallest θ σ (modelPoint θ x)) := by
  let eig := (tensorMat_symm (hu _ hx)).eigenvalues
  have hh (r : ℝ) : r ∈ lowerBounds θ σ (modelPoint θ x) ↔ ∀ i, r ≤ eig i := by
    unfold eig
    rw [he.lower hθ hu hx,eigen_lower_iff]
    have hl (a : E n) : 0 ≤ CapillaryLp.form (tensorMat u x - r • (1:Mat n)) a a ↔
        r * ‖a‖^2 ≤ CapillaryLp.form (tensorMat u x) a a := by
      rw [form_sub,form_smul,form_one,real_inner_self_eq_norm_sq,sub_nonneg]
    exact ⟨fun h => psd_form ((tensorMat_symm (hu x hx)).sub
        (isHermitian_one.smul (by exact star_trivial _))) fun a => (hl _).mpr (h _),
      fun h a => (hl _).mp (form_nn h _)⟩
  have hi : (Set.range eig).Nonempty := ⟨_,⟨0,hn⟩,rfl⟩
  obtain ⟨l,hl⟩ := (Set.finite_range eig).isCompact.exists_isLeast hi
  have hg : IsGreatest (lowerBounds θ σ (modelPoint θ x)) l :=
    ⟨(hh l).mpr fun i => hl.2 ⟨i,rfl⟩,fun r hr => by
      obtain ⟨i,hi⟩ := hl.1
      exact ((hh r).mp hr i).trans_eq hi⟩
  rw [smallest,hg.csSup_eq]
  exact hl

theorem Represents.smallest_pos (he : Represents θ σ u) (hn : 0 < n) (hθ : Angle θ)
    (hu : C2 (radius θ) u) (hx : x ∈ disk n (radius θ)) :
    0 < smallest θ σ (modelPoint θ x) ↔ (tensorMat u x).PosDef := by
  have hh := he.smallest_form hn hθ hu hx
  rw [(tensorMat_symm (hu _ hx)).posDef_iff_eigenvalues_pos]
  constructor
  · exact fun hp i => hp.trans_le (hh.2 ⟨i,rfl⟩)
  intro hp
  obtain ⟨i,hi⟩ := hh.1
  exact (hp i).trans_eq hi

theorem Represents.smallest_zero (he : Represents θ σ u) (hn : 0 < n) (hθ : Angle θ)
    (hu : C2 (radius θ) u) (hx : x ∈ disk n (radius θ))
    (h : (tensorMat u x).PosSemidef) :
    smallest θ σ (modelPoint θ x) = 0 ↔ ¬ (tensorMat u x).PosDef := by
  obtain ⟨i,hi⟩ := (he.smallest_form hn hθ hu hx).1
  have hn' := (h.eigenvalues_nonneg i).trans_eq hi
  rw [← he.smallest_pos hn hθ hu hx,not_lt]
  exact ⟨fun h => h.le,fun h => le_antisymm h hn'⟩

end CapillaryCM.Round
