import CapillaryCM.Surface.Basic

/-! # The Gauss map for finite regularity

Adapted from CapillaryLp.InverseOnCompact, LocalGauss, GroundSupport,
GroundNormal and NormalRange. The local inversion uses only two derivatives.
-/
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff NNReal Matrix.Norms.Elementwise

namespace CapillaryCM.Surface

open CapillaryLp CapillaryLp.Wide

variable {n : ℕ} {R θ : ℝ} {Γ Λ : Set (E (n+1))} {K : Solid (n+1)}
    {ν : E (n+1) → E (n+1)} {Φ σ : E (n+1) → ℝ} {u v : E n → ℝ}
    {x y : E n} {Y Z : E n → E (n+1)} {F G : E n → E n}
    {q d e₀ a b z : E (n+1)} {r t : ℝ} {α : ℝ≥0}


theorem inverse_two (hc : ContDiffAt ℝ 2 F x)
    (hi : Function.Injective (fderiv ℝ F x)) :
    ∃ G, ContDiffAt ℝ 2 G (F x) ∧ (∀ᶠ z in 𝓝 x, G (F z) = z) ∧
      ∀ᶠ z in 𝓝 (F x), F (G z) = z := by
  have hs : Function.Surjective (fderiv ℝ F x).toLinearMap :=
    LinearMap.injective_iff_surjective.mp hi
  let L := ContinuousLinearEquiv.ofBijective (fderiv ℝ F x)
    (LinearMap.ker_eq_bot.mpr hi) (LinearMap.range_eq_top.mpr hs)
  have hd : HasFDerivAt F (L : E n →L[ℝ] E n) x :=
    (hc.differentiableAt (by norm_num)).hasFDerivAt
  have hn : (2 : WithTop ℕ∞) ≠ 0 := by norm_num
  have h := hc.hasStrictFDerivAt hd hn
  exact ⟨hc.localInverse hd hn,hc.to_localInverse hd hn,h.eventually_left_inverse,
    h.eventually_right_inverse⟩

theorem FiniteChart.local_normal_inverse (C : FiniteChart Γ ν q) :
    ∃ F : E (n+1) → E (n+1), ContDiffAt ℝ 2 F (ν q) ∧
      ∀ᶠ p in 𝓝[Γ] q, F (ν p) = p := by
  let L := ContinuousLinearMap.adjoint (fderiv ℝ C.N C.center)
  let A := L ∘ C.N
  have hc : ContDiffAt ℝ 2 A C.center := L.contDiff.contDiffAt.comp _ C.smoothN
  have hi : Function.Injective (fderiv ℝ A C.center) := by
    have hh := L.hasFDerivAt.comp C.center (C.smoothN.differentiableAt (by norm_num)).hasFDerivAt
    rw [show fderiv ℝ A C.center = _ from hh.fderiv]
    exact adjoint_inj C.inj_N
  obtain ⟨G,hG,hl,_⟩ := inverse_two hc hi
  have he : A C.center = L (ν q) := congrArg L C.normal
  have hh : G (L (ν q)) = C.center := he ▸ hl.self_of_nhds
  refine ⟨C.X ∘ (G ∘ L),?_,?_⟩
  · have hs : ContDiffAt ℝ 2 C.X ((G ∘ L) (ν q)) := by
      rw [Function.comp_apply,hh]; exact C.smoothX
    rw [he] at hG
    exact hs.comp _ (hG.comp _ L.contDiff.contDiffAt)
  · have ht := C.smoothY.continuousAt.continuousWithinAt (s:=Γ) |>.tendsto
    rw [C.coord] at ht
    filter_upwards [ht.eventually hl,C.right] with p hg hp
    change C.X (G (L (ν p))) = p
    rw [← hp.2]
    exact (congrArg C.X hg).trans hp.1

theorem FiniteSurface.local_normal_inverse (h : FiniteSurface θ Γ K ν) (hq : q ∈ Γ) :
    ∃ F : E (n+1) → E (n+1), ContDiffAt ℝ 2 F (ν q) ∧
      ∀ᶠ p in 𝓝[Γ] q, F (ν p) = p := by
  obtain ⟨C⟩ := h.charts _ hq
  exact C.local_normal_inverse

theorem segment_at_ground (h : FiniteSurface θ Γ K ν) (hs : d ∈ supportingNormals K q)
    (hq : ⟪q,vertical n⟫ = 0) (hz : z ∈ interior (K : Set (E (n+1))))
    (hu : 0 < ⟪b,vertical n⟫) (ho : 0 < ⟪b,d⟫)
    {P : E (n+1) → Prop} (hp : ∀ᶠ y in 𝓝[Γ] q, P y) :
    ∃ t : ℝ, 0 < t ∧ ∃ s ∈ Icc (0:ℝ) 1,
      let y := (1-s) • (q + t • (z-q)) + s • (q + t • b)
      y ∈ Γ ∧ P y := by
  rw [eventually_nhdsWithin_iff] at hp
  obtain ⟨r,hr,hB⟩ := Metric.mem_nhds_iff.mp hp
  have ha := (along_zero q (z-q)).eventually (eventually_mem_set.mpr (ball_mem_nhds q hr))
  have hb := (along_zero q b).eventually (eventually_mem_set.mpr (ball_mem_nhds q hr))
  obtain ⟨t,ht,ht',ha,hb⟩ := ((eventually_mem_nhdsWithin (s:=Ioi (0:ℝ))).and
    (((eventually_lt_nhds (zero_lt_one : (0:ℝ) < 1)).filter_mono nhdsWithin_le_nhds).and
      (ha.and hb))).exists
  change 0 < t at ht
  have hi := K.convex.add_smul_sub_mem hs.1 (interior_subset hz) ⟨ht.le,ht'.le⟩
  have he : q + t • b ∉ K := by
    intro he
    have hh := hs.2 _ he
    rw [inner_add_left,real_inner_smul_left,add_le_iff_nonpos_right] at hh
    exact (mul_pos ht ho).not_ge hh
  obtain ⟨s,hsc,hf⟩ := segment_frontier hi he
  have h₁ : 0 < ⟪q+t • (z-q),vertical n⟫ := by
    rw [inner_add_left,real_inner_smul_left,inner_sub_left,hq,zero_add,sub_zero]
    exact mul_pos ht (h.inside_above hz)
  have h₂ : 0 < ⟪q+t • b,vertical n⟫ := by
    rw [inner_add_left,real_inner_smul_left,hq,zero_add]
    exact mul_pos ht hu
  rw [h.boundary] at hf
  have hx := hf.resolve_right (by
    rintro ⟨_,hv⟩
    change ⟪(1-s) • (q + t • (z-q)) + s • (q + t • b),vertical n⟫ = 0 at hv
    rw [inner_add_left,real_inner_smul_left,real_inner_smul_left] at hv
    rcases hsc.1.eq_or_lt with hh|hh
    · rw [← hh,sub_zero,one_mul,zero_mul,add_zero] at hv
      exact h₁.ne' hv
    · exact (add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hsc.2) h₁.le)
        (mul_pos hh h₂)).ne' hv)
  exact ⟨t,ht,s,hsc,hx,hB ((convex_ball q r) ha hb (sub_nonneg.mpr hsc.2) hsc.1
    (sub_add_cancel _ _)) hx⟩

theorem ground_mem (h : FiniteSurface θ Γ K ν) (hθ : Angle θ)
    (hs : d ∈ supportingNormals K q) (hq : ⟪q,vertical n⟫ = 0) (hd : d ∈ directions n θ) :
    q ∈ Γ := by
  by_contra hn
  obtain ⟨z,hz⟩ := h.interior
  have hh := hθ.lower.trans_le hd.2
  have hu : 0 < ⟪d + vertical n,vertical n⟫ := by
    rw [inner_add_left,real_inner_self_eq_norm_sq,vertical_unit]
    linarith
  have ho : 0 < ⟪d + vertical n,d⟫ := by
    rw [inner_add_left,real_inner_self_eq_norm_sq,hd.1,real_inner_comm d]
    linarith
  have hp := (h.compact.isClosed.isOpen_compl.eventually_mem hn).filter_mono
    (nhdsWithin_le_nhds (s:=Γ))
  obtain ⟨_,_,_,_,hy,hy'⟩ := segment_at_ground h hs hq hz hu ho hp
  exact hy' hy

theorem ground_normal (h : FiniteSurface θ Γ K ν) (hs : d ∈ supportingNormals K q)
    (hq : q ∈ Γ ∩ ground n) (hd : d ∈ directions n θ) : ν q = d := by
  by_contra hn
  obtain ⟨b,hu,ho,hi⟩ := separating_vector (h.unit _ hq.1) hd.1 hn
    ((h.angle _ hq).le.trans hd.2)
  obtain ⟨z,hz⟩ := h.interior
  have hh := supporting_strict (h.unit _ hq.1) (h.outward _ hq.1) hz
  have ht := (h.normal_cont _ hq.1).tendsto
  have hp : ∀ᶠ y in 𝓝[Γ] q, ⟪z-q,ν y⟫ < 0 ∧ ⟪b,ν y⟫ < 0 :=
    ((tendsto_const_nhds.inner ht).eventually (gt_mem_nhds hh)).and
      ((tendsto_const_nhds.inner ht).eventually (gt_mem_nhds hi))
  obtain ⟨t,ht,s,hsc,hy,h₁,h₂⟩ := segment_at_ground h hs hq.2 hz hu ho hp
  let y := (1-s) • (q + t • (z-q)) + s • (q + t • b)
  have he : 0 ≤ ⟪y-q,ν y⟫ := by
    rw [inner_sub_left]
    exact sub_nonneg.mpr ((h.outward _ hy).2 q hs.1)
  have hmem : y - q = (1-s) • (t • (z-q)) + s • (t • b) := by unfold y; module
  rw [hmem,inner_add_left,real_inner_smul_left,real_inner_smul_left,real_inner_smul_left,
    real_inner_smul_left] at he
  change ⟪z-q,ν y⟫ < 0 at h₁
  change ⟪b,ν y⟫ < 0 at h₂
  rcases hsc.1.eq_or_lt with hh|hh
  · rw [← hh,sub_zero,one_mul,zero_mul,add_zero] at he
    exact (mul_neg_of_pos_of_neg ht h₁).not_ge he
  exact (add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hsc.2)
    (mul_neg_of_pos_of_neg ht h₁).le) (mul_neg_of_pos_of_neg hh
      (mul_neg_of_pos_of_neg ht h₂))).not_ge he

theorem interior_normal (h : FiniteSurface θ Γ K ν)
    (hs : d ∈ supportingNormals K q) (hq : q ∈ Γ)
    (hi : 0 < ⟪q,vertical n⟫) (hd : ‖d‖ = 1) : ν q = d := by
  obtain ⟨C⟩ := h.charts q hq
  have hl : IsLocalMax (fun z => ⟪C.X z,d⟫) C.center := by
    filter_upwards [C.interior_patch hi] with z hz
    simp only [C.base]
    exact hs.2 _ (h.mem hz.1)
  have ht (a) : ⟪fderiv ℝ C.X C.center a,d⟫ = 0 := by
    rw [← fderiv_inner_fixed (C.smoothX.differentiableAt (by norm_num)),hl.fderiv_eq_zero]
    rfl
  rcases stationary_direction (h.unit _ hq) hd C.inj_X C.tangent ht with he|he
  · exact he
  obtain ⟨z,hz⟩ := h.interior
  have hh := supporting_strict (h.unit _ hq) (h.outward _ hq) hz
  rw [he,inner_neg_right] at hh
  linarith [supporting_strict hd hs hz]

theorem normal_contact (h : FiniteSurface θ Γ K ν) (hθ : Angle θ)
    (hs : d ∈ supportingNormals K q) (hd : ‖d‖ = 1)
    (hf : ⟪q,vertical n⟫ = 0 → Real.cos θ ≤ ⟪d,vertical n⟫) : q ∈ Γ ∧ ν q = d := by
  rcases (show 0 ≤ ⟪q,vertical n⟫ from h.upper hs.1).eq_or_lt with he|he
  · have hm := ground_mem h hθ hs he.symm ⟨hd,hf he.symm⟩
    exact ⟨hm,ground_normal h hs ⟨hm,he.symm⟩ ⟨hd,hf he.symm⟩⟩
  have hh := supporting_frontier hd hs
  rw [h.boundary] at hh
  have hm := hh.resolve_right (fun hs' => he.ne' hs'.2)
  exact ⟨hm,interior_normal h hs hm he hd⟩

theorem normal_segment (h : FiniteSurface θ Γ K ν) (hθ : Angle θ)
    (hq : q ∈ Γ) (hp : e₀ ∈ Γ) (he : ν q = ν e₀) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    q + t • (e₀ - q) ∈ Γ ∧ ν (q + t • (e₀ - q)) = ν q := by
  have hs := h.outward _ hq
  have hs' := h.outward _ hp
  rw [← he] at hs'
  have hm := (hs.2 _ hs'.1).antisymm (hs'.2 _ hs.1)
  have hc : ν q ∈ supportingNormals K (q + t • (e₀ - q)) := by
    refine ⟨K.convex.add_smul_sub_mem hs.1 hs'.1 ht,fun z hz => ?_⟩
    rw [inner_add_left,real_inner_smul_left,inner_sub_left,hm,sub_self,mul_zero,add_zero]
    exact hs.2 _ hz
  exact normal_contact h hθ hc (h.unit _ hq) (fun _ => h.normal_height hq)

theorem normal_inj (h : FiniteSurface θ Γ K ν) (hθ : Angle θ) :
    InjOn ν Γ := by
  intro q hq p hp he
  obtain ⟨F,_,hl⟩ := h.local_normal_inverse hq
  have hh : F (ν q) = q := hl.self_of_nhdsWithin hq
  have ht : Tendsto (fun t : ℝ => q + t • (p - q)) (𝓝[>] 0) (𝓝 q) :=
    along_zero q (p - q)
  have hs : ∀ᶠ t : ℝ in 𝓝[>] 0, q + t • (p - q) ∈ Γ ∧ ν (q + t • (p - q)) = ν q := by
    filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds (zero_lt_one : (0:ℝ) < 1)).filter_mono nhdsWithin_le_nhds]
      with t ht ht'
    exact normal_segment h hθ hq hp he ⟨le_of_lt ht,ht'.le⟩
  rw [eventually_nhdsWithin_iff] at hl
  obtain ⟨t,ht,hs,hl⟩ := ((eventually_mem_nhdsWithin (s:=Ioi (0:ℝ))).and (hs.and (ht.eventually hl))).exists
  have hy := hl hs.1
  rw [hs.2,hh,eq_comm,add_eq_left,smul_eq_zero] at hy
  exact (sub_eq_zero.mp (hy.resolve_left (ne_of_gt ht))).symm

theorem normal_bijective (h : FiniteSurface θ Γ K ν) (hθ : Angle θ) :
    BijOn ν Γ (directions n θ) := by
  refine ⟨fun _ hq => ⟨h.unit _ hq,h.normal_height hq⟩,normal_inj h hθ,?_⟩
  intro d hd
  obtain ⟨q,hq,hm⟩ := K.isCompact.exists_isMaxOn K.nonempty
    (show ContinuousOn (fun p => ⟪p,d⟫) (K : Set (E (n+1))) from
      continuousOn_id.inner continuousOn_const)
  have hs : d ∈ supportingNormals K q := ⟨hq,fun _ hz => hm hz⟩
  exact ⟨q,normal_contact h hθ hs hd.1 (fun _ => hd.2)⟩

end CapillaryCM.Surface
