import CapillaryCM.Round.Support
import CapillaryLp.Minimum

/-! # The tangent planes of the strictly convex approximations

The normal has nonnegative last coordinate. At a boundary point the
projection of an interior normal on the tangent space points into the
cap. This also covers the Neumann condition at the equator.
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

variable {p d : E (n+1)} {t M δ : ℝ}

def normalFactor (x y : E n) := (1 + 2 * ⟪x,y⟫ - ‖y‖^2) / (1 + ‖x‖^2)

def aim (x y : E n) := y - normalFactor x y • x

theorem aim_inward (hx : ‖x‖ ≤ 1) (hy : ‖y‖ < ‖x‖) : ⟪x,aim x y⟫ < 0 := by
  have hh : 0 < 1 + ‖x‖^2 := by positivity
  have ht : 2 * (1 + ‖x‖^2) * ⟪x,aim x y⟫ =
      (1+‖x‖^2)*(‖y‖^2-‖x‖^2) - (1-‖x‖^2)*‖x-y‖^2 := by
    rw [aim,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,normalFactor,
      norm_sub_sq_real]
    field_simp
    ring
  apply neg_of_mul_neg_right _ (by positivity : 0 ≤ 2 * (1 + ‖x‖^2))
  rw [ht]
  apply sub_neg.mpr
  exact (mul_neg_of_pos_of_neg hh
    (sub_neg.mpr ((sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hy))).trans_le
    (mul_nonneg (by nlinarith [norm_nonneg x]) (sq_nonneg _))

theorem aim_ne (hx : ‖x‖ ≤ 1) (hy : ‖y‖ < 1) (hne : x ≠ y) : aim x y ≠ 0 := by
  intro he
  let c := normalFactor x y
  have ht : y = c • x := sub_eq_zero.mp he
  have hl : c * (1 + ‖x‖^2) = 1 + 2 * ⟪x,y⟫ - ‖y‖^2 :=
    div_mul_cancel₀ _ (by positivity)
  have hyx : ‖y‖^2 = c^2 * ‖x‖^2 := by rw [ht,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  have hi : ⟪x,y⟫ = c * ‖x‖^2 := by rw [ht,real_inner_smul_right,real_inner_self_eq_norm_sq]
  have h₀ : 0 < 1 + ⟪x,y⟫ := by
    have hh := (abs_real_inner_le_norm x y).trans_lt
      ((mul_le_mul_of_nonneg_right hx (norm_nonneg _)).trans_lt (by simpa))
    linarith [(abs_lt.mp hh).1]
  have h : (c-1) * (1+⟪x,y⟫) = 0 := by
    rw [hi,hyx] at hl
    rw [hi]
    linarith
  have hh := sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right h₀.ne')
  exact hne (by rw [ht,hh,one_smul])

theorem stereo_aim (x y b : E n) :
    ⟪fderiv ℝ stereo x b,stereo y⟫ = scale x * scale y * ⟪b,aim x y⟫ := by
  rw [stereo_D,stereo_pair,inner_add_left,real_inner_smul_left,real_inner_smul_left,scale_D,
    aim,inner_sub_right,real_inner_smul_right,real_inner_comm x b,normalFactor,scale,scale]
  field_simp
  ring

theorem contact_direction (hu : ContDiffAt ℝ 2 u x) (y b : E n) :
    fderiv ℝ (fun z => ⟪contact u z,stereo y⟫) x b = scale y * formAt u x b (aim x y) := by
  rw [fderiv_inner_fixed (contact_diff hu),contact_D hu,stereo_aim,real_inner_smul_left,
    formMap_pair hu]
  field_simp [(scale_pos x).ne']

theorem max_on_disk (hf : DifferentiableAt ℝ f x)
    (hx : x ∈ disk n R) (hm : IsMaxOn f (disk n R) x)
    (ha : ‖x‖ = R → ⟪x,a⟫ < 0) : fderiv ℝ f x a ≤ 0 := by
  rcases (mem_disk.mp hx).lt_or_eq with hi|hr
  · have hh : IsLocalMax f x := hm.isLocalMax (closedBall_mem_nhds_of_mem (by simpa using hi))
    rw [hh.fderiv_eq_zero]
    exact le_rfl
  have hd : HasDerivAt (fun t : ℝ => f (x+t • a)) (fderiv ℝ f x a) 0 := by
    simpa using along_deriv (x:=x) (a:=a) (t:=0) (f:=f) (by simpa using hf)
  apply le_of_tendsto (hd.tendsto_slope.mono_left (nhdsGT_le_nhdsNE 0))
  filter_upwards [inward_line hx (ha hr),self_mem_nhdsWithin] with t ht ht'
  rw [slope_def_field,sub_zero,zero_smul,add_zero]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hm ht)) (le_of_lt ht')

def Strict (R : ℝ) (u : E n → ℝ) :=
  ∀ x ∈ disk n R, ∀ b ≠ (0:E n), 0 < formAt u x b b

theorem maximizer (hR : R ≤ 1) (hu : C2 R u) (hs : Strict R u)
    (hx : x ∈ disk n R) (hy : ‖y‖ < R)
    (hm : IsMaxOn (fun z => ⟪contact u z,stereo y⟫) (disk n R) x) : x = y := by
  by_contra hne
  have hl := (mem_disk.mp hx).trans hR
  have ha := aim_ne hl (hy.trans_le hR) hne
  have ht := max_on_disk (a:=aim x y)
    ((contact_diff (hu _ hx)).inner ℝ (differentiableAt_const _)) hx hm
    (fun he => aim_inward hl (hy.trans_eq he.symm))
  rw [contact_direction (hu _ hx)] at ht
  exact (mul_pos (scale_pos _) (hs x hx _ ha)).not_ge ht

theorem planes_strict (hr : 0 < R) (hR : R ≤ 1) (hu : C2 R u) (hs : Strict R u)
    (hx : x ∈ disk n R) (hy : y ∈ disk n R) : ⟪contact u x,stereo y⟫ ≤ rescale u y := by
  have h (z : E n) (hz : z ∈ ball (0:E n) R) : ⟪contact u x,stereo z⟫ ≤ rescale u z := by
    have hc : ContinuousOn (fun a => ⟪contact u a,stereo z⟫) (disk n R) :=
      fun a ha => ((contact_diff (hu a ha)).continuousAt.inner continuousAt_const).continuousWithinAt
    obtain ⟨p,hp,hm⟩ := (disk_compact n R).exists_isMaxOn ⟨x,hx⟩ hc
    have he := maximizer hR hu hs hp (mem_ball_zero_iff.mp hz) hm
    exact (hm hx).trans_eq (by rw [he]; exact contact_value _ _)
  have ht : y ∈ closure (ball (0:E n) R) := by rw [closure_ball _ hr.ne']; exact hy
  have hv : ContinuousAt (rescale u) y := (cd2_diff (rescale_regular (hu y hy))).continuousAt
  have ht' : NeBot (𝓝[ball (0:E n) R] y) := mem_closure_iff_nhdsWithin_neBot.mp ht
  exact le_of_tendsto_of_tendsto
    ((continuous_const.inner (stereo_smooth n).continuous).continuousWithinAt.tendsto)
    hv.continuousWithinAt.tendsto (eventually_mem_nhdsWithin.mono h)

end CapillaryCM.Round
