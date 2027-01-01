import CapillaryCM.Round.Directions
import CapillaryCM.ExposedFace

/-! # The standard support, the capillary support and the base -/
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

/-- The supporting plane in each normal direction of the cap is attained
at the corresponding point of the support parametrization. -/
structure Supported (R : ℝ) (u : E n → ℝ) (K : Solid (n+1)) : Prop where
  upper : (K : Set (E (n+1))) ⊆ upperHalf n
  robin : Robin R u
  planes : ∀ x ∈ disk n R, stereo x ∈ supportingNormals K (contact u x)

theorem Represents.supported (he : Represents θ (capSupport θ Γ ν) u)
    (hθ : Angle θ) (h : CapillarySurface θ Γ K ν) (hu : C2 (radius θ) u) :
    Supported (radius θ) u K := by
  refine ⟨h.upper,he.robin hθ hu (lemma_2_2_boundary hθ h),fun x hx => ?_⟩
  have hm := (model_bijective n hθ).mapsTo hx
  have hp := h.outward _ (inverse_right h hθ hm).1
  rwa [normal_inverse h hθ hm,translate_model,← he.contact_inverse hθ h hu hx] at hp

namespace Supported

theorem mem (h : Supported R u K) (hx : x ∈ disk n R) : contact u x ∈ K :=
  (h.planes x hx).1

theorem le (h : Supported R u K) (hx : x ∈ disk n R) (hp : p ∈ K) :
    ⟪p,stereo x⟫ ≤ rescale u x := ((h.planes x hx).2 p hp).trans_eq (contact_value u x)

theorem support_eq (h : Supported R u K) (hx : x ∈ disk n R) :
    K.innerSupportFun (stereo x) = rescale u x := by
  exact le_antisymm (ConvexBody.innerSupportFun_le_iff.mpr (fun _ hp => h.le hx hp))
    ((contact_value u x).symm.le.trans (ConvexBody.inner_le_innerSupportFun _ (h.mem hx)))

theorem tilt (h : Supported R u K) (hx : x ∈ disk n R)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hr : 0 < B → ‖x‖ = R) :
    K.innerSupportFun (A • stereo x - B • vertical n) = A * rescale u x := by
  have he : B * ⟪contact u x,vertical n⟫ = 0 := by
    rcases hb.eq_or_lt with hz|hz
    · rw [← hz,zero_mul]
    rw [contact,vertical_component]
    simp [altitude,height_boundary h.robin (hr hz)]
  refine le_antisymm (ConvexBody.innerSupportFun_le_iff.mpr (fun p hp => ?_)) ?_
  · rw [inner_sub_right,real_inner_smul_right,real_inner_smul_right]
    exact (sub_le_self _ (mul_nonneg hb (h.upper hp))).trans
      (mul_le_mul_of_nonneg_left (h.le hx hp) ha)
  have hl := ConvexBody.inner_le_innerSupportFun (A • stereo x - B • vertical n) (h.mem hx)
  rwa [inner_sub_right,real_inner_smul_right,real_inner_smul_right,contact_value,he,sub_zero] at hl

theorem iff (h : Supported (radius θ) u K) (hn : 0 < n) (hθ : Nonobtuse θ) :
    p ∈ K ↔ 0 ≤ ⟪p,vertical n⟫ ∧
      ∀ x ∈ disk n (radius θ), ⟪p,stereo x⟫ ≤ rescale u x := by
  refine ⟨fun hp => ⟨h.upper hp,fun _ hx => h.le hx hp⟩,fun hp => mem_of_unit_support ?_⟩
  intro d hd
  obtain ⟨x,A,B,hx,ha,_,hb,hr,rfl⟩ := tilt_decomposition hn hθ hd
  rw [h.tilt hx ha hb hr,inner_sub_right,real_inner_smul_right,real_inner_smul_right]
  exact (sub_le_self _ (mul_nonneg hb hp.1)).trans
    (mul_le_mul_of_nonneg_left (hp.2 x hx) ha)

theorem base_eq (h : Supported (radius θ) u K) (hn : 0 < n) (hθ : Nonobtuse θ) :
    sectionBase K = Center.base (radius θ) u := by
  ext y
  change ambient n (y,0) ∈ K ↔ ∀ x ∈ disk n (radius θ), ⟪y,x⟫ ≤ u x
  rw [h.iff hn hθ,vertical_component]
  simp only [le_refl,true_and,stereo_pair,zero_mul,add_zero,rescale]
  exact forall_congr' fun x => forall_congr' fun _ => mul_le_mul_iff_right₀ (scale_pos x)

theorem projection (h : Supported (radius θ) u K) (hθ : Nonobtuse θ)
    (hp : ambient n (y,t) ∈ K) : y ∈ Center.base (radius θ) u := by
  have ht : 0 ≤ t := (show 0 ≤ ⟪ambient n (y,t),vertical n⟫ from h.upper hp).trans_eq
    (vertical_component (y,t))
  intro x hx
  have hh := h.le hx hp
  rw [stereo_pair,rescale] at hh
  exact (mul_le_mul_iff_right₀ (scale_pos x)).mp
    ((le_add_of_nonneg_right (mul_nonneg ht (hθ.up hx))).trans hh)

theorem inside (h : Supported (radius θ) u K) (hθ : Nonobtuse θ)
    (hp : ambient n (y,t) ∈ interior (K : Set (E (n+1)))) :
    Center.Inside (radius θ) u y := by
  intro x hx
  apply sub_pos.mpr
  refine (h.projection hθ (interior_subset hp) x hx).lt_of_ne (fun he => ?_)
  have hu : 0 ≤ t := (show 0 ≤ ⟪ambient n (y,t),vertical n⟫ from h.upper (interior_subset hp)).trans_eq
    (vertical_component (y,t))
  have hs : stereo x ∈ supportingNormals K (ambient n (y,t)) := by
    refine ⟨interior_subset hp,fun p hp' => (h.le hx hp').trans ?_⟩
    rw [stereo_pair,rescale,he]
    exact le_add_of_nonneg_right (mul_nonneg hu (hθ.up hx))
  exact (supporting_frontier (stereo_unit x) hs).2 hp

/-- The two supporting half-spaces in Lemma 4.3 force the whole body
into a vertical hyperplane if both translated supports are nonpositive.
This argument includes the right angle. -/
theorem zero_volume_of_opposite (h : Supported (radius θ) u K) (hθ : Nonobtuse θ)
    (hx : ‖x‖ = radius θ) (hp : Center.gap u y x ≤ 0) (hm : Center.gap u y (-x) ≤ 0) :
    volume (K : Set (E (n+1))) = 0 := by
  let L : Submodule ℝ (E (n+1)) := LinearMap.ker (innerSL ℝ (horizontal x)).toLinearMap
  have hn : L ≠ ⊤ := by
    intro he
    have hh : horizontal x ∈ L := by rw [he]; exact Submodule.mem_top
    change ⟪horizontal x,horizontal x⟫ = 0 at hh
    rw [real_inner_self_eq_norm_sq,horizontal,ambient_norm_sq] at hh
    rw [hx,zero_pow (by decide : (2 : ℕ) ≠ 0),add_zero] at hh
    exact (sq_pos_of_pos (radius_pos hθ.angle)).ne' hh
  have hz : volume ((fun p => p + -horizontal y) ⁻¹' (L : Set (E (n+1)))) = 0 := by
    rw [measure_preimage_add_right]
    exact volume.addHaar_submodule _ hn
  refine measure_mono_null (fun p hpk => ?_) hz
  obtain ⟨⟨a,t⟩,rfl⟩ := (ambient n).surjective p
  have hh := h.projection hθ hpk
  have h₁ := (hh x (mem_disk.mpr hx.le)).trans (sub_nonpos.mp hp)
  have h₂ := (hh (-x) (mem_disk.mpr ((norm_neg x).trans hx).le)).trans (sub_nonpos.mp hm)
  rw [inner_neg_right,inner_neg_right,neg_le_neg_iff] at h₂
  change ⟪horizontal x,ambient n (a,t) + -horizontal y⟫ = 0
  rw [real_inner_comm,inner_add_left,inner_neg_left,horizontal,horizontal,ambient_inner,ambient_inner]
  simp [dot,le_antisymm h₁ h₂]

theorem opposite_pos (h : Supported (radius θ) u K) (hθ : Nonobtuse θ)
    (hi : (interior (K : Set (E (n+1)))).Nonempty)
    (y x : E n) (hx : ‖x‖ = radius θ) (he : Center.gap u y x = 0) :
    0 < Center.gap u y (-x) := by
  by_contra! hle
  exact (volume.measure_pos_of_nonempty_interior hi).ne'
    (h.zero_volume_of_opposite hθ hx he.le hle)

theorem centered_support (h : Supported (radius θ) u K) (hθ : Nonobtuse θ)
    (hc : Continuous u) (hi : (interior (K : Set (E (n+1)))).Nonempty) :
    Center.Support (radius θ) u := by
  obtain ⟨p,hp⟩ := hi
  obtain ⟨⟨a,t⟩,rfl⟩ := (ambient n).surjective p
  refine ⟨hc,⟨a,h.inside hθ hp⟩,h.opposite_pos hθ ⟨_,hp⟩,?_,fun x hx => ⟨foot u x,h.projection hθ (h.mem hx),?_⟩⟩
  · intro x hx
    refine ⟨foot u x,h.projection hθ (h.mem (mem_disk.mpr hx.le)),?_⟩
    have he := contact_value u x
    rw [contact,stereo_pair,altitude,height_boundary h.robin hx,mul_zero,
      zero_mul,add_zero,rescale] at he
    exact mul_left_cancel₀ (scale_pos x).ne' he
  intro y hy
  have hh := h.le (mem_disk.mpr (hy.le.trans (mem_disk.mp hx))) (h.mem hx)
  have he := contact_value u x
  have hs : scale y = scale x := by rw [scale,scale,hy]
  rw [contact,stereo_pair,rescale,hs] at hh
  rw [contact,stereo_pair,rescale] at he
  rw [inner_sub_right,← mul_le_mul_iff_right₀ (scale_pos x)]
  linarith only [hh,he]

end Supported

theorem lemma_4_2 (hn : 0 < n) (hθ : Nonobtuse θ) (h : CapillarySurface θ Γ K ν)
    (hm : ∀ q ∈ unitCap n θ, |capSupport θ Γ ν q| ≤ M) (hd : ‖d‖ = 1) :
    |K.innerSupportFun d| ≤ M / Real.sin θ := by
  obtain ⟨u,hu,he⟩ := Represents.extend (m:=2) hθ.angle (lemma_2_2_boundary hθ.angle h).regular
  have hh := he.supported hθ.angle h (fun _ _ => hu.contDiffAt)
  obtain ⟨x,A,B,hx,ha,hs,hb,hr,rfl⟩ := tilt_decomposition hn hθ hd
  have hM := hm _ ((model_bijective n hθ.angle).mapsTo hx)
  rw [← show rescale u x = capSupport θ Γ ν (modelPoint θ x) from he hx] at hM
  rw [hh.tilt hx ha hb hr,abs_mul,abs_of_nonneg ha]
  exact (mul_le_mul hs hM (abs_nonneg _) (one_div_nonneg.mpr hθ.sin.le)).trans_eq (by ring)

end CapillaryCM.Round
