import CapillaryCM.Volume

/-! # The limit body in the closedness proof

At a point of maximal height choose the horizontal direction of its
projection, or any unit direction if the projection is zero. The
support in the corresponding rim direction stays positive.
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


variable {δ : ℝ} {z : Space n}

theorem rim_of_height (hn : 0 < n) (hR : 0 < R)
    (hh : 0 < K.innerSupportFun (vertical n)) :
    ∃ x : E n, ‖x‖ = R ∧ 0 < affineSupport K x := by
  obtain ⟨p,hp,he⟩ := K.exists_mem_inner_eq_innerSupportFun (vertical n)
  obtain ⟨z,rfl⟩ := (ambient n).surjective p
  rw [vertical_component] at he
  have hz : 0 < z.2 := hh.trans_eq he.symm
  obtain ⟨y,hy,hl⟩ : ∃ y : E n, ‖y‖ = 1 ∧ 0 ≤ ⟪z.1,y⟫ := by
    by_cases h : z.1 = 0
    · exact ⟨e (⟨0,hn⟩ : Fin n),norm_e _,by rw [h,inner_zero_left]⟩
    refine ⟨NormedSpace.normalize z.1,NormedSpace.norm_normalize h,?_⟩
    rw [NormedSpace.normalize,real_inner_smul_right,real_inner_self_eq_norm_sq]
    positivity
  refine ⟨R • y,by rw [norm_smul,hy,Real.norm_of_nonneg hR.le,mul_one],
    lt_of_lt_of_le ?_ (affine_plane hp _)⟩
  rw [plane,real_inner_smul_right]
  exact add_pos_of_nonneg_of_pos (mul_nonneg hR.le hl) hz

theorem limit_volume {θ : ℝ} (hθ : Acute θ) (hk : 1 ≤ k) (hkn : k ≤ n) (hδ : 0 < δ)
    (hu : ∀ i, Cap (Real.tan θ) (U i))
    (hs : ∀ i, Round.Controlled θ k D δ (sheet (Real.tan θ) (U i))
      (solid (Real.tan θ) (U i)) (outerNormal (Real.tan θ) (U i)))
    (hK : Tendsto (fun i => solid (Real.tan θ) (U i)) atTop (𝓝 K)) :
    0 < volume.real (K : Set (E (n+1))) := by
  have hn := hk.trans hkn
  have hR := hθ.tan_pos
  have hθ' : Round.Nonobtuse θ := ⟨hθ.1,hθ.2.le⟩
  obtain ⟨b,hb,hl⟩ := Round.lemma_5_1 hθ' hk hkn hδ D
  have hh := hb.trans_le (ge_of_tendsto (ordinary_limit hK (vertical_unit n).le)
    (Eventually.of_forall fun i => hl _ _ _ (hs i)))
  obtain ⟨x,hx,hp⟩ := rim_of_height hn hR hh
  have ht := affine_limit hn hR hu hK (mem_disk.mpr hx.le)
  obtain ⟨v,hv,he⟩ := Round.theorem_5_2 hθ' hk hkn hδ D
    (show 0 < affineSupport K x / 2 / Real.tan θ by positivity)
  have hc : Continuous (fun L : Solid (n+1) => volume.real (L : Set (E (n+1)))) :=
    ConvexBody.volumeReal_continuous
  apply hv.trans_le
  apply ge_of_tendsto ((hc.tendsto K).comp hK)
  filter_upwards [ht.eventually (lt_mem_nhds (half_lt_self hp))] with i hi
  exact he _ _ _ (hs i) (large_section hn hR (hu i) hx hi.le)

theorem volume_interior (hv : 0 < volume.real (K : Set (E (n+1)))) :
    (interior (K : Set (E (n+1)))).Nonempty := by
  by_contra! h
  rw [Measure.real,← measure_interior_of_null_frontier (K.convex.addHaar_frontier volume),
    h,measure_empty,ENNReal.toReal_zero] at hv
  exact lt_irrefl _ hv

theorem mem_of_hausdorff {P : ℕ → E (n+1)} (hK : Tendsto A atTop (𝓝 K))
    (hp : Tendsto P atTop (𝓝 p)) (hm : ∀ i, P i ∈ A i) : p ∈ K := by
  apply CapillaryLp.Steiner.gap_eq_zero.mp
  apply norm_eq_zero.mp
  apply tendsto_nhds_unique (CapillaryLp.Steiner.gap_tendsto hK p).norm
  exact squeeze_zero (fun _ => norm_nonneg _)
    (fun i => CapillaryLp.Steiner.gap_le (hm i) p)
    (by simpa using (tendsto_const_nhds (x:=p) |>.sub hp).norm)

theorem limit_projection (hn : 0 < n) (hR : 0 < R) (hu : ∀ i, Cap R (U i))
    (hK : Tendsto (fun i => solid R (U i)) atTop (𝓝 K))
    (hz : ambient n z ∈ K) : z.1 ∈ sectionBase K := by
  let P (p : E (n+1)) := ambient n (((ambient n).symm p).1,0)
  have hc : Continuous P := by unfold P; fun_prop
  have he : P (ambient n z) = ambient n (z.1,0) := by simp [P]
  change ambient n (z.1,0) ∈ K
  rw [← he]
  apply mem_of_hausdorff hK ((hc.tendsto _).comp (point_limit hK hz))
  intro i
  suffices ∀ p ∈ solid R (U i), P p ∈ solid R (U i) from
    this _ (CapillaryLp.Steiner.foot_mem _ _)
  intro p hp
  obtain ⟨y,rfl⟩ := (ambient n).surjective p
  have hm := (mem_solid hn hR (hu i)).mp hp
  rw [show P (ambient n y) = ambient n (y.1,0) by simp [P]]
  refine (mem_solid hn hR (hu i)).mpr ⟨le_rfl,fun x hx =>
    le_trans ?_ (hm.2 x hx)⟩
  exact add_le_add le_rfl hm.1

theorem limit_interior (hn : 0 < n) (hR : 0 < R) (hu : ∀ i, Cap R (U i))
    (hK : Tendsto (fun i => solid R (U i)) atTop (𝓝 K))
    (hv : 0 < volume.real (K : Set (E (n+1)))) :
    ∃ y ∈ interior (sectionBase K), ∃ t > (0:ℝ), ambient n (y,t) ∈ K := by
  obtain ⟨p,hp⟩ := volume_interior hv
  obtain ⟨⟨y,t⟩,rfl⟩ := (ambient n).surjective p
  have hz := upper_limit hn hR hu hK (interior_subset hp)
  rw [vertical_component] at hz
  change 0 ≤ t at hz
  have ho : IsOpen ((ambient n) ⁻¹' interior (K : Set (E (n+1)))) :=
    isOpen_interior.preimage (ambient n).continuous
  obtain ⟨r,hr,hr'⟩ := Metric.isOpen_iff.mp ho (y,t) hp
  have ht : 0 < t := by
    have hh : (y,t-r/2) ∈ ball (y,t) r := by
      rw [mem_ball,Prod.dist_eq,dist_self,Real.dist_eq,sub_right_comm,sub_self,zero_sub,
        abs_neg,abs_of_pos (by positivity : 0 < r/2)]
      exact max_lt hr (half_lt_self hr)
    have h := upper_limit hn hR hu hK (interior_subset (hr' hh))
    rw [vertical_component] at h
    change 0 ≤ t-r/2 at h
    linarith
  refine ⟨y,mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr ⟨r,hr,?_⟩),t,ht,interior_subset hp⟩
  intro w hw
  have hh : (w,t) ∈ ball (y,t) r := by
    rw [mem_ball,Prod.dist_eq,dist_self]
    exact max_lt (mem_ball.mp hw) hr
  exact limit_projection hn hR hu hK (z:=(w,t)) (interior_subset (hr' hh))

end CapillaryCM
