import CapillaryCM.Widths
import CapillaryCM.Round.WeakBody

/-! # The ball about the centroid in Lemma 4.6

We integrate the distance to a support plane over the body and over its
homothetic copies with center in the opposite support plane. Differentiating
at ratio one proves the estimate cited from Schneider.
-/
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace CapillaryCM

open CapillaryLp

variable {n k : ℕ} {R : ℝ} {u v w₀ g f : E n → ℝ} {x y : E n}


open scoped NNReal
variable {K : Solid (n+1)} {p d : E (n+1)} {M c t a b : ℝ} {D : ℝ≥0}
    {U : ℕ → E n → ℝ} {A : ℕ → Solid (n+1)}


def centroid (K : Solid (n+1)) : E (n+1) :=
  (volume.real (K : Set (E (n+1))))⁻¹ • ∫ x in (K : Set (E (n+1))), x

def separation (K : Solid (n+1)) (d x : E (n+1)) : ℝ := K.innerSupportFun d - ⟪x,d⟫

theorem separation_integrable (K : Solid (n+1)) (d : E (n+1)) :
    IntegrableOn (separation K d) (K : Set (E (n+1))) := by
  exact (continuous_const.sub (continuous_id.inner continuous_const)).continuousOn.integrableOn_compact K.isCompact

theorem separation_integral (hV : 0 < volume.real (K : Set (E (n+1)))) (d : E (n+1)) :
    ∫ x in (K : Set (E (n+1))), separation K d x =
      volume.real (K : Set (E (n+1))) * separation K d (centroid K) := by
  have hc : IntegrableOn (fun x : E (n+1) => ⟪d,x⟫) (K : Set (E (n+1))) :=
    (continuous_const.inner continuous_id).continuousOn.integrableOn_compact K.isCompact
  have hi : IntegrableOn (fun x : E (n+1) => x) (K : Set (E (n+1))) :=
    continuous_id.continuousOn.integrableOn_compact K.isCompact
  have he : IntegrableOn (fun _ : E (n+1) => K.innerSupportFun d) (K : Set (E (n+1))) :=
    continuous_const.continuousOn.integrableOn_compact K.isCompact
  simp only [separation,real_inner_comm d _]
  rw [integral_sub he hc,setIntegral_const,smul_eq_mul,integral_inner (𝕜:=ℝ) hi,centroid,
    real_inner_smul_right]
  field_simp

theorem homothetic_integral (hp : p ∈ K) (h₀ : 0 ≤ t) (h₁ : t < 1) (d : E (n+1)) :
    (1-t)^(n+1) * ((1-t) * (∫ x in (K : Set (E (n+1))), separation K d x) +
      t * separation K d p * volume.real (K : Set (E (n+1)))) ≤
        ∫ x in (K : Set (E (n+1))), separation K d x := by
  let S := (K : Set (E (n+1)))
  let T : E (n+1) → E (n+1) := fun x => t • p + (1-t) • x
  let D := (1-t) • ContinuousLinearMap.id ℝ (E (n+1))
  have hs : T '' S ⊆ S := by
    rintro _ ⟨x,hx,rfl⟩
    exact K.convex hp hx h₀ (sub_nonneg.mpr h₁.le) (by ring)
  have ht : 0 < 1-t := sub_pos.mpr h₁
  have hd : ∀ x ∈ S, HasFDerivWithinAt T D S x := fun x _ =>
    (((hasFDerivAt_id (𝕜:=ℝ) x).const_smul (1-t)).const_add (t • p)).hasFDerivWithinAt
  have hi : InjOn T S := fun _ _ _ _ he =>
    smul_right_injective _ ht.ne' (add_left_cancel he)
  have he : |D.det| = (1-t)^(n+1) := by
    simp [D,ContinuousLinearMap.det_smul,ContinuousLinearMap.det_id,E,finrank_euclideanSpace,
      abs_of_pos ht]
  have ha : ∀ x, separation K d (T x) = (1-t) * separation K d x + t * separation K d p := by
    intro x
    rw [separation,show T x = t • p + (1-t) • x from rfl,inner_add_left,real_inner_smul_left,real_inner_smul_left]
    unfold separation
    ring
  have hn : 0 ≤ᵐ[volume.restrict S] separation K d := by
    filter_upwards [ae_restrict_mem K.isCompact.measurableSet] with x hx
    exact sub_nonneg.mpr (ConvexBody.inner_le_innerSupportFun d hx)
  have hh := setIntegral_mono_set (separation_integrable K d) hn (Eventually.of_forall hs)
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume K.isCompact.measurableSet hd hi] at hh
  have hc : IntegrableOn (fun _ : E (n+1) => t * separation K d p) S :=
    continuous_const.continuousOn.integrableOn_compact K.isCompact
  simp only [he,smul_eq_mul,ha] at hh
  rw [integral_const_mul,integral_add ((separation_integrable K d).const_mul _) hc,
    integral_const_mul,setIntegral_const,smul_eq_mul,mul_comm (volume.real S)] at hh
  exact hh

theorem centroid_variation {A B : ℝ} (n : ℕ)
    (h : ∀ t : ℝ, 0 ≤ t → t < 1 → (1-t)^(n+1)*((1-t)*A + t*B) ≤ A) :
    B ≤ (n + 2 : ℝ) * A := by
  let f := fun t : ℝ => (1-t)^(n+1)*((1-t)*A + t*B)
  have hd : HasDerivAt f (B - (n+2:ℝ)*A) 0 := by
    have hc := (hasDerivAt_id' (0:ℝ)).const_sub 1
    convert (hc.pow (n+1)).mul ((hc.mul_const A).add ((hasDerivAt_id' (0:ℝ)).mul_const B)) using 1
    simp
    ring
  apply sub_nonpos.mp
  apply le_of_tendsto (hd.tendsto_slope.mono_left (nhdsGT_le_nhdsNE 0))
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (zero_lt_one : (0:ℝ)<1))] with t ht ht'
  rw [slope_def_field,sub_zero,show f 0 = A by simp [f]]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (h t (le_of_lt ht) ht')) (le_of_lt ht)

theorem centroid_distance (hV : 0 < volume.real (K : Set (E (n+1)))) (d : E (n+1)) :
    width K d / (n+2:ℝ) ≤ separation K d (centroid K) := by
  obtain ⟨p,hp,he⟩ := K.exists_mem_inner_eq_innerSupportFun (-d)
  rw [inner_neg_right] at he
  have hw : width K d = separation K d p := by rw [width,separation,← he,sub_eq_add_neg]
  have hh := centroid_variation (A:=∫ x in (K : Set (E (n+1))), separation K d x)
      (B:=separation K d p * volume.real (K : Set (E (n+1)))) n
      (fun _ h₀ h₁ => by simpa only [mul_assoc] using homothetic_integral hp h₀ h₁ d)
  rw [separation_integral hV] at hh
  rw [hw,div_le_iff₀ (by positivity : 0 < (n+2:ℝ))]
  apply (mul_le_mul_iff_left₀ hV).mp
  convert hh using 1
  ring

theorem centroid_ball (hV : 0 < volume.real (K : Set (E (n+1)))) :
    closedBall (centroid K) (minWidth K / (n+2:ℝ)) ⊆ (K : Set (E (n+1))) := by
  intro p hp
  rw [mem_closedBall,dist_eq_norm] at hp
  apply Round.mem_of_unit_support
  intro d hd
  have hh := real_inner_le_norm (p - centroid K) d
  rw [inner_sub_left,hd,mul_one] at hh
  have hl := (hp.trans (div_le_div_of_nonneg_right (min_le_width K hd) (by positivity))).trans
    (centroid_distance hV d)
  unfold separation at hl
  linarith

theorem inscribed_at_centroid (hc : 0 < c) (hV : c ≤ volume.real (K : Set (E (n+1))))
    (hM : 0 < M) (hm : ∀ d, ‖d‖ = 1 → |K.innerSupportFun d| ≤ M) :
    closedBall (centroid K) (c / (2*M)^n / (n+2:ℝ)) ⊆ (K : Set (E (n+1))) :=
  (closedBall_subset_closedBall (div_le_div_of_nonneg_right
    (min_width_lower hV hM hm) (by positivity))).trans (centroid_ball (hc.trans_le hV))

end CapillaryCM
