import CapillaryCM.Round.Belt
import CapillaryLp.SurfaceArea
import CapillaryLp.SphericalMeasure

/-! # Integration on the two caps and their complement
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

variable {p d : E (n+1)} {t M δ : ℝ}

open Double (mirror mirror_apply unionSet reflected)

theorem hausdorff_image {L : E (n+1) → E (n+1)} (hl : Isometry L)
    (S : Set (E (n+1))) (F : E (n+1) → ℝ) :
    (∫ p in L '' S, F p ∂μHE[n]) = ∫ p in S, F (L p) ∂μHE[n] := by
  have he : (μHE[n] : Measure (E (n+1))).restrict (L '' S) =
      Measure.map L ((μHE[n] : Measure (E (n+1))).restrict S) := by
    ext W hw
    rw [Measure.restrict_apply hw,Measure.map_apply hl.continuous.measurable hw,
      Measure.restrict_apply (hl.continuous.measurable hw),
      ← hl.euclideanHausdorffMeasure_image (L ⁻¹' W ∩ S),image_preimage_inter]
  rw [he,hl.isClosedEmbedding.measurableEmbedding.integral_map]

theorem sphere_image (L : E (n+1) ≃ₗᵢ[ℝ] E (n+1)) :
    L '' sphere 0 1 = sphere 0 1 := by
  ext p
  constructor
  · rintro ⟨q,hq,rfl⟩
    simpa only [mem_sphere_zero_iff_norm,L.norm_map] using hq
  · intro hp
    exact ⟨L.symm p,by simpa only [mem_sphere_zero_iff_norm,L.symm.norm_map] using hp,
      L.apply_symm_apply _⟩

theorem sphere_angular (n : ℕ) :
    (μHE[n] : Measure (E (n+1))).restrict (sphere 0 1) = Steiner.angular (E (n+1)) := by
  rw [Steiner.angular_hausdorff,finrank_euclideanSpace_fin,Nat.add_sub_cancel]

theorem sphere_integrable (hc : Continuous Φ) : IntegrableOn Φ (sphere 0 1) μHE[n] := by
  have hi := hc.continuousOn.integrableOn_compact
    (μ:=Steiner.angular (E (n+1))) (isCompact_sphere 0 1)
  rwa [IntegrableOn,← sphere_angular,Measure.restrict_restrict isClosed_sphere.measurableSet,
    inter_self] at hi

theorem directions_compact (n : ℕ) (hθ : Angle θ) : IsCompact (directions n θ) := by
  rw [← (stereo_bijective n hθ).image_eq]
  exact (disk_compact _ _).image (stereo_smooth n).continuous

theorem lower_compact (n : ℕ) (hθ : Angle θ) : IsCompact (lowerCap n θ) :=
  (directions_compact n hθ).image (flip n).continuous

theorem middle_measurable (n : ℕ) (hθ : Angle θ) : MeasurableSet (middle n θ) :=
  MeasurableSet.diff isClosed_sphere.measurableSet
    ((directions_compact n hθ).measurableSet.union (lower_compact n hθ).measurableSet)

theorem cap_overlap_null (hn : 0 < n) (hθ : Nonobtuse θ) :
    μHE[n] (directions n θ ∩ lowerCap n θ) = 0 := by
  have he := lintegral_normDet_fderiv_eq_euclideanHausdorffMeasure_image
    (isClosed_sphere (x:=(0:E n)) (ε:=radius θ)).measurableSet
    (fun x _ => (stereo_smooth n).differentiable (by simp) x)
    (fun x _ => stereo_rank x) ((stereo_bijective n hθ.angle).injOn.mono sphere_subset_closedBall)
  rw [finrank_euclideanSpace_fin,Measure.restrict_eq_zero.mpr (sphere_null hn (radius θ)),
    lintegral_zero_measure] at he
  refine measure_mono_null ?_ he.symm
  rintro p ⟨hp,hp'⟩
  obtain ⟨x,hx,rfl⟩ := (stereo_bijective n hθ.angle).surjOn hp
  have hl := (mem_lower.mp hp').2
  rw [flip_height,stereo_height] at hl
  have hh := hp.2
  rw [stereo_height] at hh
  have hr : 0 ≤ Real.cos θ := by exact hθ.cos
  have ht : scale x = 1 + Real.cos θ := by linarith
  refine ⟨x,mem_sphere_zero_iff_norm.mpr ?_,rfl⟩
  rw [← sq_eq_sq₀ (norm_nonneg _) (radius_pos hθ.angle).le,radius_sq hθ.angle,eq_div_iff (by linarith)]
  have hs := scale_mul x
  rw [ht] at hs
  linarith

theorem split_sphere (hn : 0 < n) (hθ : Nonobtuse θ) (hc : Continuous Φ) :
    (∫ p in sphere 0 1, Φ p ∂μHE[n]) =
      (∫ p in directions n θ, Φ p ∂μHE[n]) +
      (∫ p in lowerCap n θ, Φ p ∂μHE[n]) + (∫ p in middle n θ, Φ p ∂μHE[n]) := by
  have ha : directions n θ ⊆ sphere 0 1 := fun _ h => mem_sphere_zero_iff_norm.mpr h.1
  have hb : lowerCap n θ ⊆ sphere 0 1 := by
    rintro _ ⟨q,hq,rfl⟩
    rw [mem_sphere_zero_iff_norm,LinearIsometryEquiv.norm_map,hq.1]
  have hi := sphere_integrable hc
  have hh := setIntegral_union₀ (μ:=(μHE[n] : Measure (E (n+1))))
    (cap_overlap_null hn hθ) (lower_compact n hθ.angle).measurableSet.nullMeasurableSet
    (hi.mono_set ha) (hi.mono_set hb)
  rw [← hh,middle,← setIntegral_union disjoint_sdiff_right (middle_measurable n hθ.angle)
    (hi.mono_set (union_subset ha hb)) (hi.mono_set sdiff_subset)]
  have he : directions n θ ∪ lowerCap n θ ∪
      (sphere 0 1 \ (directions n θ ∪ lowerCap n θ)) = sphere 0 1 := by
    exact Set.Subset.antisymm (union_subset (union_subset ha hb) sdiff_subset)
      (fun p hp => or_iff_not_imp_left.mpr fun h => ⟨hp,h⟩)
  rw [he]

end CapillaryCM.Round
