import CapillaryLp.Rim
import CapillaryLp.RimNormals
import CapillaryLp.DiskIntegralUpper

/-! # Maximum of the distance from the origin

At an interior maximum the position is normal. At the rim its
horizontal part is normal to the boundary of the base. These are
the two cases in Lemmas 4.6 and 4.8.
-/
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace CapillaryCM

open CapillaryLp

variable {n k : ℕ} {R : ℝ} {u v w₀ g f : E n → ℝ} {x y : E n}


def radiusSquare (u : E n → ℝ) (x : E n) := ⟪position u x,position u x⟫

theorem radiusSquare_eq (u : E n → ℝ) (x : E n) :
    radiusSquare u x = ‖gradient u x‖^2 + height u x ^ 2 := by
  rw [radiusSquare,real_inner_self_eq_norm_sq,position,ambient_norm_sq]
  rfl

theorem radiusSquare_diff (hu : ContDiffAt ℝ 2 u x) :
    DifferentiableAt ℝ (radiusSquare u) x :=
  (position_diff hu).inner ℝ (position_diff hu)

theorem radial_derivative (hu : ContDiffAt ℝ 2 u x) (b : E n) :
    fderiv ℝ (radiusSquare u) x b =
      2 * D2 u x b (gradient u x - height u x • x) := by
  have hh := (ambient n).hasFDerivAt.comp x
    ((point_reg hu).differentiableAt one_ne_zero).hasFDerivAt
  have he : fderiv ℝ (position u) x b = ambient n (fderiv ℝ (point u) x b) :=
    DFunLike.congr_fun hh.fderiv b
  unfold radiusSquare
  rw [fderiv_inner_apply ℝ (position_diff hu) (position_diff hu),
    real_inner_comm (position u x),he,D_point hu,position,ambient_inner]
  simp only [point,dot,map_sub,map_smul,smul_eq_mul]
  rw [real_inner_comm,grad_pair hu]
  ring

theorem radiusSquare_max (hu : Cap R u) (hR : 0 < R) :
    ∃ x ∈ disk n R, IsMaxOn (radiusSquare u) (disk n R) x :=
  (disk_compact n R).exists_isMaxOn ⟨_,zero_mem_disk n hR.le⟩
    (fun _ hx => (radiusSquare_diff (hu.reg _ hx)).continuousAt.continuousWithinAt)

theorem radial_interior (hu : Cap R u) (hx : ‖x‖ < R)
    (hm : IsMaxOn (radiusSquare u) (disk n R) x) :
    gradient u x = height u x • x := by
  have he : IsLocalMax (radiusSquare u) x :=
    hm.isLocalMax (closedBall_mem_nhds_of_mem (by simpa using hx))
  let a := gradient u x - height u x • x
  have hh := radial_derivative (hu.reg x (mem_disk.mpr hx.le)) a
  rw [he.fderiv_eq_zero] at hh
  exact sub_eq_zero.mp (by
    by_contra hn
    exact (mul_pos (by norm_num : (0:ℝ) < 2)
      (hu.pos x (mem_disk.mpr hx.le) a hn)).ne hh)

theorem radial_rim (hu : Cap R u) (hR : 0 < R) (hx : ‖x‖ = R)
    (hm : IsMaxOn (radiusSquare u) (disk n R) x) :
    gradient u x = (u x / R^2) • x := by
  have hc := hu.reg x (mem_disk.mpr hx.le)
  let a := gradient u x - (u x / R^2) • x
  have ha : ⟪x,a⟫ = 0 := by
    unfold a
    rw [real_inner_comm,inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,
      inner_gradient_left,hu.robin _ hx,hx,div_mul_cancel₀ _ (by positivity),sub_self]
  have h₀ := rim_min hR (radiusSquare_diff hc).neg hx ha
    (fun y hy => neg_le_neg (hm (mem_disk.mpr hy.le)))
  rw [fderiv_neg] at h₀
  change -(fderiv ℝ (radiusSquare u) x a) = 0 at h₀
  rw [neg_eq_zero,radial_derivative hc,
    height_boundary hu.robin hx,zero_smul,sub_zero] at h₀
  have hz : D2 u x a a = 0 := by
    have he : D2 u x a (gradient u x) = 0 := (mul_eq_zero.mp h₀).resolve_left (by norm_num)
    rw [show a = gradient u x - (u x / R^2) • x from rfl, map_sub,map_smul]
    change D2 u x a (gradient u x) - (_ : ℝ) • D2 u x a x = _
    rw [he,robin_cross hR hc hu.robin hx ha,smul_zero,sub_zero]
  exact sub_eq_zero.mp (by
    by_contra hn
    exact (hu.pos _ (mem_disk.mpr hx.le) a hn).ne' hz)

theorem radial_cases (hu : Cap R u) (hR : 0 < R) (hn : 0 < n) (hp : Positive R u)
    (hx : x ∈ disk n R) (hm : IsMaxOn (radiusSquare u) (disk n R) x) :
    (‖x‖ < R ∧ gradient u x = height u x • x ∧ ‖position u x‖ = support u x ∧
      ‖position u x‖ = height u x * w x) ∨
    (‖x‖ = R ∧ height u x = 0 ∧ gradient u x = (u x / R^2) • x ∧
      ‖position u x‖ = u x / R) := by
  rcases (mem_disk.mp hx).lt_or_eq with hi|hr
  · have hg := radial_interior hu hi hm
    have hh := hu.height_nn hn hx
    have he : ‖position u x‖ = height u x * w x := by
      apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg hh (w_pos x).le)).mp
      rw [position,ambient_norm_sq,point]
      simp only [hg,norm_smul,Real.norm_of_nonneg hh,mul_pow,w_sq]
      ring
    have hs := plane_point_self u x
    rw [plane,point] at hs
    simp only [hg,real_inner_smul_left,real_inner_self_eq_norm_sq] at hs
    refine Or.inl ⟨hi,hg,he.trans ?_,he⟩
    rw [support,eq_div_iff (w_pos _).ne',mul_assoc,← sq,w_sq]
    linarith only [hs]
  have hg := radial_rim hu hR hr hm
  have hz := height_boundary hu.robin hr
  have hp' := hp x hx
  refine Or.inr ⟨hr,hz,hg,?_⟩
  apply (sq_eq_sq₀ (norm_nonneg _) (div_pos hp' hR).le).mp
  rw [position,ambient_norm_sq,point]
  simp only [hg,hz,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ u x / R^2),hr]
  field_simp
  ring

theorem radius_max_le (hm : IsMaxOn (radiusSquare u) (disk n R) x) (hy : y ∈ disk n R) :
    ‖position u y‖ ≤ ‖position u x‖ := by
  have he : radiusSquare u y ≤ radiusSquare u x := hm hy
  rwa [radiusSquare,radiusSquare,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,
    sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)] at he

theorem support_radius (u : E n → ℝ) (x : E n) : support u x ≤ ‖position u x‖ := by
  simpa only [position,inner_direction,plane_point_self,direction_unit,mul_one,support] using
    real_inner_le_norm (position u x) (direction x)

theorem grad_radius (u : E n → ℝ) (x : E n) : ‖gradient u x‖ ≤ ‖position u x‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),position,ambient_norm_sq]
  exact le_add_of_nonneg_right (sq_nonneg _)

end CapillaryCM
