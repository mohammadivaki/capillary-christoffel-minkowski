import CapillaryCM.Rank.Theorem

/-! # Affine and stereographic support functions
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

def toRound (u : E n → ℝ) (z : E n) :=
  u (inverseChangeChart z) / (w (inverseChangeChart z) + 1)

theorem north_transition (x : E n) : transition (north n) x = changeChart x := rfl

theorem north_multiplier (x : E n) : multiplier (north n) x = w x + 1 := by
  rw [multiplier_eq (north_region x)]
  have he := north_height x
  rw [eq_add_of_sub_eq he,mul_add,mul_inv_cancel₀ (w_pos x).ne',mul_one,add_comm]

theorem north_lift (u : E n → ℝ) :
    localLift (north n) u = fun x => (w x + 1) * (u ∘ changeChart) x := by
  ext x
  rw [localLift,north_transition,north_multiplier,Function.comp_apply]

@[simp] theorem toRound_eq (u : E n → ℝ) (x : E n) :
    toRound u (changeChart x) = u x / (w x + 1) := by
  rw [toRound,inverseChangeChart_changeChart]

@[simp] theorem north_toRound (u : E n → ℝ) : localLift (north n) (toRound u) = u := by
  ext x
  simp only [north_lift,Function.comp_apply,toRound_eq]
  exact mul_div_cancel₀ _ (by have := w_pos x; positivity)

theorem toRound_reg {m : WithTop ℕ∞} (hθ : Acute θ) (hm : m ≤ ∞)
    (hu : ∀ x ∈ disk n (Real.tan θ), ContDiffAt ℝ m u x) (hz : z ∈ disk n (radius θ)) :
    ContDiffAt ℝ m (toRound u) z := by
  have hc := (inverseChangeChart_smooth hθ hz).of_le hm
  have hx := hu _ (inverseChangeChart_region hθ hz)
  have := w_pos (inverseChangeChart z)
  exact (hx.comp z hc).div (((w_smooth.of_le hm).contDiffAt.comp z hc).add contDiffAt_const)
    (by change w _ + 1 ≠ 0; positivity)

theorem north_height_eq (hu : DifferentiableAt ℝ u (changeChart x)) :
    height (localLift (north n) u) x = (w x + 1) / w x * height u (changeChart x) := by
  have hw := w_pos x
  have hc := (changeChart_smooth x).differentiableAt (by simp)
  have hd := ((w_diff x).hasFDerivAt.add_const 1).mul (hu.hasFDerivAt.comp x hc.hasFDerivAt)
  rw [height,north_lift]
  erw [hd.fderiv]
  change (w x + 1) * u (changeChart x) - ((w x + 1) * fderiv ℝ u (changeChart x)
    (fderiv ℝ changeChart x x) + u (changeChart x) * fderiv ℝ w x x) = _
  rw [changeChart_radial,map_smul,smul_eq_mul,D_w,real_inner_self_eq_norm_sq,height]
  field_simp
  linear_combination u (changeChart x) * w_sq x

theorem toRound_height (hθ : Acute θ) (hu : C2 (Real.tan θ) u)
    (hx : x ∈ disk n (Real.tan θ)) :
    height u x = (w x + 1) / w x * height (toRound u) (changeChart x) := by
  have he := north_height_eq (x:=x) (cd2_diff (toRound_reg hθ (by simp) hu (changeChart_region hθ hx)))
  rwa [north_toRound] at he

theorem toRound_robin (hθ : Acute θ) (hu : C2 (Real.tan θ) u) (hb : Robin (Real.tan θ) u) :
    Robin (radius θ) (toRound u) := by
  intro z hz
  have hx := inverseChangeChart_rim hθ hz
  have he := toRound_height hθ hu (mem_disk.mpr hx.le)
  rw [height_boundary hb hx,changeChart_inverseChangeChart hθ (mem_disk.mpr hz.le)] at he
  have := w_pos (inverseChangeChart z)
  exact (sub_eq_zero.mp ((mul_eq_zero.mp he.symm).resolve_left (by positivity))).symm

end CapillaryCM.Round
