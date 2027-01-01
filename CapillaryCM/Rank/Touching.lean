import CapillaryCM.Rank.North

/-! # An interior geodesic ball touching the cap at a prescribed rim point

The reflection exchanges the north pole with the midpoint of the
meridian arc to stereo x. Both the distance of the center from the pole
and the geodesic radius are θ/2.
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

def tilt (x : E n) := (ℝ ∙ (vertical n - direction x))ᗮ.reflection

theorem tilt_pole (x : E n) : tilt x (vertical n) = direction x :=
  Submodule.reflection_sub ((vertical_unit n).trans (direction_unit x).symm)

theorem tilt_axis (x : E n) : tilt x (direction x) = vertical n := by
  calc
    _ = tilt x (tilt x (vertical n)) := congrArg (tilt x) (tilt_pole x).symm
    _ = _ := Submodule.reflection_reflection _ _

theorem tilt_inner (x : E n) (p : E (n+1)) :
    ⟪tilt x p,vertical n⟫ = ⟪p,direction x⟫ := by
  rw [← tilt_axis x,(tilt x).inner_map_map]

theorem tilt_height (x y : E n) :
    ⟪tilt x (direction y),vertical n⟫ = (1 + ⟪x,y⟫) / (w x * w y) := by
  rw [tilt_inner,direction,inner_direction,normal,plane]
  simp only [real_inner_smul_left,real_inner_comm x y]
  field_simp [(w_pos x).ne',(w_pos y).ne']
  ring

theorem tilt_point (x : E n) : tilt x (direction (-x)) = stereo x := by
  have he : direction (-x) + direction x = (2 / w x) • vertical n := by
    rw [direction,direction,vertical,← map_add,← map_smul]
    simp [normal,div_eq_mul_inv,two_mul]
  have hw : 2 / w x * (w x)⁻¹ = scale x := by
    rw [scale,← w_sq]
    field_simp [(w_pos x).ne']
  rw [eq_sub_of_add_eq he,map_sub,map_smul,tilt_pole,tilt_axis,direction,vertical,
    ← map_smul,← map_sub,stereo]
  simp [normal,smul_smul,hw]

theorem tilt_rim (x : E n) : transition (tilt x) (-x) = x := by
  rw [transition,tilt_point,project_stereo]

theorem lower_tilt (hr : R ≤ 1) (hx : ‖x‖ = R) (hy : ‖y‖ ≤ R) :
    rimHeight R ≤ ⟪tilt x (direction y),vertical n⟫ := by
  have hR := (norm_nonneg x).trans_eq hx
  have hh : w y ≤ w x := by simpa only [w_formula,hx] using w_le (mem_disk.mpr hy)
  have he : rimHeight R = (1-R^2)/(w x * w x) := by
    rw [← sq,w_sq,hx,rimHeight]
    field_simp
    ring
  have hp := w_pos x
  have hq := w_pos y
  rw [he,tilt_height]
  have hl := (abs_le.mp (abs_real_inner_le_norm x y)).1
  rw [hx] at hl
  exact (div_le_div_of_nonneg_left (by nlinarith : 0 ≤ 1-R^2) (by positivity)
    (mul_le_mul_of_nonneg_left hh hp.le)).trans
      (div_le_div_of_nonneg_right (by nlinarith) (by positivity))

theorem tilt_subcap (hR : 0 < R) (hr : R ≤ 1) (hx : ‖x‖ = R) :
    Subcap (tilt x) R R := by
  have hm : disk n R ⊆ chartRegion (tilt x) := fun y hy =>
    (by norm_num : (-1:ℝ) < 0).trans_le ((rimHeight_nn hR hr).trans
      (lower_tilt hr hx (mem_disk.mp hy)))
  refine ⟨hR,hm,fun y hy => ?_,fun y hy => ?_⟩
  · rw [← height_le_iff hR,transition_height (hm hy)]
    exact lower_tilt hr hx (mem_disk.mp hy)
  rw [← height_lt_iff hR,transition_height (hm (mem_disk.mpr hy.le))]
  have hh : w y ≤ w x := by simpa only [w_formula,hx] using w_le (mem_disk.mpr hy.le)
  have he : rimHeight R = (1-R^2)/(w x * w x) := by
    rw [← sq,w_sq,hx,rimHeight]
    field_simp
    ring
  have hp := w_pos x
  have hq := w_pos y
  rw [he,tilt_height]
  have hl := (abs_le.mp (abs_real_inner_le_norm x y)).1
  rw [hx] at hl
  exact (div_le_div_of_nonneg_left (by nlinarith : 0 ≤ 1-R^2) (by positivity)
    (mul_le_mul_of_nonneg_left hh hp.le)).trans_lt
      ((div_lt_div_iff_of_pos_right (by positivity)).mpr (by nlinarith))

end CapillaryCM.Round
