import CapillaryCM.Minkowski.Laplacian

/-! # A uniform bound for the sum of the principal radii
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

theorem DataFamily.root_reg (h : DataFamily T U β D) (i : ℕ) :
    Smooth 1 (powerRoot (U i)) :=
  fun _ hx => (h.reg _).contDiffAt.rpow_const_of_ne (h.positive _ _ hx).ne'

theorem DataFamily.root_positive (h : DataFamily T U β D) (i : ℕ) :
    Positive 1 (powerRoot (U i)) :=
  fun _ hx => Real.rpow_pos_of_pos (h.positive _ _ hx) _

theorem DataFamily.root_eq (h : DataFamily T U β D) (hn : 0 < n) (i : ℕ) (hx : x ∈ disk n 1) :
    powerRoot (U i) x ^ n = U i x := by
  rw [powerRoot,one_div,Real.rpow_inv_natCast_pow (h.positive _ _ hx).le hn.ne']

theorem Approximants.laplace_lower (h : Approximants T U V β D) :
    ∃ C : ℝ, ∀ i, ∀ x ∈ disk n (Real.tan (T i)),
      -C ≤ laplace (powerRoot (U i) ∘ chart (T i)) x := by
  obtain ⟨M,hm⟩ := adjusted_bound n D
  let A := (1/β^2+1)/2
  refine ⟨(A * M + 2*M) * n + n * D,fun i x hx => ?_⟩
  have ha := h.acute i
  have hp := h.pos.trans_le (h.angle i)
  have hz := chart_mem ha hx
  have hr := (radius_bounds ha).1.trans (Real.sin_le_one _)
  have hf := h.root_reg i
  have hj := hm hp hr hf (h.root i)
  have ht := tr_lower h.dim hp (coefficient_bounds h.pos (h.angle i) hr hz).2
    (adjusted_reg _ hf).reg hj hz
  have hv : powerRoot (U i) (chart (T i) x) ≤ D := (le_abs_self _).trans ((h.root i).val _ hz)
  rw [laplace_chart ha h.dim hf hx]
  unfold A
  linarith only [ht,mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg (α:=ℝ) n)]

theorem height_le_position (u : E n → ℝ) (x : E n) :
    height u x ≤ ‖position u x‖ := by
  have hh := real_inner_le_norm (position u x) (vertical n)
  rw [position_vertical,vertical_unit,mul_one] at hh
  exact hh

theorem Approximants.trace_bound (h : Approximants T U V β D) :
    ∃ C : ℝ, 0 < C ∧ ∀ i, ∀ x ∈ disk n (Real.tan (T i)), sigma 1 (V i) x ≤ C := by
  have hp := h.pos
  let B := ((D:ℝ)+1) / (β^2 * β)
  have hB : 0 < B := by unfold B; positivity
  have hL : (D:ℝ) < B * β^2 * β := by
    unfold B
    rw [mul_assoc,div_mul_cancel₀ _ (by positivity)]
    linarith
  obtain ⟨A,hA,hp'⟩ := h.support_bound
  obtain ⟨L,hL'⟩ := h.laplace_lower
  refine ⟨max 1 (B * ((D:ℝ) + D) + n * D + L + B * A),zero_lt_one.trans_le
    (le_max_left _ _),fun i x hx => ?_⟩
  have hn := h.dim
  have hθ := h.acute i
  have hu := h.normal i
  have ht : ContinuousOn (test B (V i)) (disk n (Real.tan (T i))) :=
    fun _ hy => (test_radial (hu.c4.c3 _ hy) B).1.continuousAt.continuousWithinAt
  obtain ⟨z,hz,hm⟩ := (disk_compact _ _).exists_isMaxOn ⟨x,hx⟩ ht
  have hi := h.no_boundary hB hL hz hm
  let F := powerRoot (U i) ∘ chart (T i)
  have hF : C2 (Real.tan (T i)) F := fun _ hy => (((h.root_reg i) _ (chart_mem hθ hy)).comp _
    (chart_reg (T i) _)).of_le (by simp)
  have hf : Positive (Real.tan (T i)) F := fun y hy => h.root_positive _ _ (chart_mem hθ hy)
  have he (y) (hy : y ∈ disk n (Real.tan (T i))) : F y ^ n = sigma n (V i) y :=
    (h.root_eq hn i (chart_mem hθ hy)).trans (hu.equation hy).symm
  have hi' := interior_max hn hθ.tan_pos hu.cap (hu.c4 _ hz) hi (hF _ hz) hf he hm
  have hd : F z ≤ D := (le_abs_self _).trans ((h.root i).val _ (chart_mem hθ hz))
  have hr : F z / w z + w z * fderiv ℝ F z z ≤ (D:ℝ) + D :=
    add_le_add ((div_le_self (hf _ hz).le (one_le_w _)).trans hd)
      ((le_abs_self _).trans (radial_bound hθ (h.root_reg i).reg (h.root i) hz))
  have hh : height (V i) z ≤ A := (height_le_position _ _).trans (hp' i _ hz)
  have h₀ : 0 ≤ B * height (V i) x := mul_nonneg hB.le (hu.cap.height_nn hn hx)
  have hxz : sigma 1 (V i) x + B * height (V i) x ≤ sigma 1 (V i) z + B * height (V i) z := hm hx
  have hΔ : -L ≤ laplace F z := hL' i _ hz
  apply le_trans _ (le_max_right _ _)
  linarith only [h₀,hxz,hΔ,hi',mul_le_mul_of_nonneg_left hr hB.le,
    mul_le_mul_of_nonneg_left hh hB.le,mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α:=ℝ) n)]

end CapillaryCM.Minkowski
