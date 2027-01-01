import CapillaryCM.Minkowski.Shape
import CapillaryCM.Minkowski.Maximum

/-! # The Laplacian on the fixed disk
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

theorem shape_congr (hu : C2 1 u) (hv : C2 1 v) (he : EqOn u v (disk n 1))
    (hx : x ∈ disk n 1) :
    shape r u x = shape r v x := by
  rw [shape,shape,disk_Hess_eq zero_lt_one hu hv he hx,height,height,he hx,
    disk_deriv_eq zero_lt_one hx (hu.diff hx) (hv.diff hx) he]

theorem shape_symm (hu : ContDiffAt ℝ 2 u x) : (shape r u x).IsHermitian :=
  ((isHermitian_hessianMatrix hu).smul (by exact star_trivial _)).add
    (isHermitian_one.smul (by exact star_trivial _))

theorem shape_form (hu : ContDiffAt ℝ 2 u x) (a : E n) :
    form (shape r u x) a a = coefficient r x * D2 u x a a + height u x * ‖a‖^2 := by
  rw [shape,form_add,form_smul,form_Hess hu,form_smul,form_one,real_inner_self_eq_norm_sq]

theorem adjusted_reg (r : ℝ) (hf : Smooth 1 f) : Smooth 1 (adjusted r f) := by
  intro x hx
  exact (((scale_smooth n).comp (dilation n r).contDiff).contDiffAt.inv
    (scale_pos _).ne').mul (hf _ hx)

theorem laplace_chart (hθ : Acute θ) (hn : 1 ≤ n) (hf : Smooth 1 f)
    (hx : x ∈ disk n (Real.tan θ)) :
    laplace (f ∘ chart θ) x =
      tr 1 (shape (radius θ) (adjusted (radius θ) f) (chart θ x)) - n * f (chart θ x) := by
  let g := fun y => w y * f (chart θ y)
  have hg : C2 (Real.tan θ) g := by
    intro y hy
    exact (w_smooth.contDiffAt.mul
      ((hf _ (chart_mem hθ hy)).comp y (chart_reg θ y))).of_le (by simp)
  have he : support g = f ∘ chart θ := by
    funext y
    exact mul_div_cancel_left₀ _ (w_pos y).ne'
  have hu : C2 1 (unitSupport θ g) := fun _ hy => unit_reg hθ (by simp) hg hy
  have hh : EqOn (unitSupport θ g) (adjusted (radius θ) f) (disk n 1) := by
    intro y hy
    obtain ⟨z,_,rfl⟩ := chart_onto n hθ hy
    rw [adjusted,chart_rescale hθ,← show support g z = f (chart θ z) from congrFun he z,
      ← unit_value hθ,inv_mul_cancel_left₀ (scale_pos _).ne']
  have ht := unit_trace hθ hn hg hx
  rw [shape_congr hu (adjusted_reg _ hf).reg hh (chart_mem hθ hx)] at ht
  rw [ht,← he,laplace_support hn (hg _ hx),he]
  rfl

theorem coefficient_bounds (hb : 0 < β) (hr : β ≤ r) (hr' : r ≤ 1) (hx : x ∈ disk n 1) :
    1/2 ≤ coefficient r x ∧ coefficient r x ≤ (1/β^2 + 1)/2 := by
  have hp := hb.trans_le hr
  have h₁ : 1 ≤ 1/r^2 := (le_div_iff₀ (by positivity)).mpr (by
    nlinarith [sq_le_sq₀ hp.le zero_le_one |>.mpr hr'])
  have h₂ := one_div_le_one_div_of_le (sq_pos_of_pos hb) (pow_le_pow_left₀ hb.le hr 2)
  rw [coefficient_formula hp]
  constructor
  · linarith [sq_nonneg ‖x‖]
  nlinarith [sq_le_sq₀ (norm_nonneg x) zero_le_one |>.mpr (mem_disk.mp hx)]

theorem tr_lower (hn : 1 ≤ n) (hr : 0 < r) (hc : coefficient r x ≤ A)
    (hu : C2 1 u) (hj : JetBound 1 M u) (hx : x ∈ disk n 1) :
    -(A * M + 2 * M) * n ≤ tr 1 (shape r u x) := by
  have hl := ((fderiv ℝ u x).le_opNorm x).trans
    (mul_le_mul (hj.first x hx) (mem_disk.mp hx) (norm_nonneg _) M.coe_nonneg)
  have hh : -(2*M:ℝ) ≤ height u x := by
    have hu := hj.val x hx
    rw [height]
    rw [Real.norm_eq_abs] at hu hl
    linarith [(abs_le.mp hl).2,(abs_le.mp hu).1]
  have hp : (shape r u x - (-(A * M + 2 * M):ℝ) • (1:Mat n)).PosSemidef := by
    refine psd_form ((shape_symm (hu x hx)).sub
      (isHermitian_one.smul (by exact star_trivial _))) fun a => ?_
    have ha := ((D2 u x a).le_opNorm a).trans (mul_le_mul_of_nonneg_right
      (((D2 u x).le_opNorm a).trans (mul_le_mul_of_nonneg_right (hj.second x hx)
        (norm_nonneg a))) (norm_nonneg a))
    rw [Real.norm_eq_abs,mul_assoc,← sq] at ha
    rw [form_sub,shape_form (hu x hx),form_smul,form_one,real_inner_self_eq_norm_sq]
    have hm := mul_le_mul_of_nonneg_left (abs_le.mp ha).1 (coefficient_pos hr x).le
    linarith only [hm,mul_le_mul_of_nonneg_right hc (show 0 ≤ (M:ℝ) * ‖a‖^2 by positivity),
      mul_le_mul_of_nonneg_right hh (sq_nonneg ‖a‖)]
  have he := tr_mono (Matrix.PosDef.one) hp
  rw [map_smul,smul_eq_mul,tr_self hn Matrix.PosDef.one] at he
  exact he

end CapillaryCM.Minkowski
