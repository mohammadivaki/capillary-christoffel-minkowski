import CapillaryCM.Rank.Inward

/-! # The strong minimum principle and the boundary contradiction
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

variable {O : E (n+1) ≃ₗᵢ[ℝ] E (n+1)} {S : ℝ}

namespace RankData

theorem interior_propagation (h : RankData R k f u)
    (hx : ‖x‖ < R) (hz : ¬ (tensorMat u x).PosDef) (hy : ‖y‖ < R) :
    ¬ (tensorMat u y).PosDef := by
  obtain ⟨S,a,b,hs,ha,hb,rfl,rfl⟩ := common_subcap h.pos h.upper hx hy
  have he := h.on_ball hs
  have hn := localLift_positive (hs.region (mem_disk.mpr ha.le)) (h.regular.c2 _ (mem_disk.mpr hx.le))
    (h.semidef _ (mem_disk.mpr hx.le)).isHermitian
  have hc := localLift_positive (hs.region (mem_disk.mpr hb.le)) (h.regular.c2 _ (mem_disk.mpr hy.le))
    (h.semidef _ (mem_disk.mpr hy.le)).isHermitian
  have ha' := (he.leastRadius_zero_iff (mem_disk.mpr ha.le)).mpr (fun p => hz (hn.mp p))
  exact fun hp => (he.leastRadius_zero_iff (mem_disk.mpr hb.le)).mp
    (he.strong_minimum ha ha' hb) (hc.mpr hp)

theorem closed_propagation (h : RankData R k f u)
    (hx : ‖x‖ < R) (hz : ¬ (tensorMat u x).PosDef) (hy : y ∈ disk n R) :
    ¬ (tensorMat u y).PosDef := by
  have he : ContinuousAt (fun z => (tensorMat u z).det) y :=
    (show Continuous (fun H : Mat n => H.det) from continuous_id.matrix_det).continuousAt.comp
      (tensorMat_cont (h.regular.c2 _ hy))
  have hs : y ∈ closure (ball (0:E n) R) := by
    rw [closure_ball _ h.pos.ne']
    exact hy
  have hr : NeBot (𝓝[ball (0:E n) R] y) := mem_closure_iff_nhdsWithin_neBot.mp hs
  have hd : (tensorMat u y).det = 0 := by
    apply tendsto_nhds_unique (he.continuousWithinAt (s:=ball (0 : E n) R)).tendsto
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_mem_nhdsWithin] with z hZ
    have hu := mem_ball_zero_iff.mp hZ
    exact (not_ne_iff.mp (fun hne => h.interior_propagation hx hz hu
      ((h.semidef z (mem_disk.mpr hu.le)).posDef_iff_det_ne_zero.mpr hne))).symm
  exact fun hp => hp.det_pos.ne' hd

theorem barrier_comparison (h : RankData R k f u) (hs : Subcap O S R)
    (hp : ∀ x : E n, ‖x‖ < R → (tensorMat u x).PosDef) :
    ∃ A t : ℝ, 0 < A ∧ 0 < t ∧ ∀ y ∈ disk n S, ∀ b : E n,
      t * FRT.test A S y * ‖b‖^2 ≤ form (tensorMat u (transition O y)) b b := by
  have hi : ∀ y : E n, ‖y‖ < S → PosAt (localLift O u) y := by
    intro y hy
    have hm := mem_disk.mpr hy.le
    exact (localLift_positive (hs.region hm) (h.regular.c2 _ (hs.maps hm))
      (h.semidef _ (hs.maps hm)).isHermitian).mpr (hp _ (hs.strict y hy))
  obtain ⟨A,t,hA,ht,he⟩ := (h.on_ball hs).compare_geodesic hi
  refine ⟨A,t,hA,ht,fun y hy b => ?_⟩
  obtain ⟨a,rfl⟩ := transition_onto (hs.region hy) b
  have hh := he y hy a
  rw [localLift_form (hs.region hy) (h.regular.c2 _ (hs.maps hy)),transition_metric (hs.region hy),
    real_inner_self_eq_norm_sq,mul_left_comm] at hh
  exact (mul_le_mul_iff_right₀ (mul_pos (multiplier_pos (hs.region hy)) (scale_pos _))).mp hh

/-- The nonnegative tensor S = τ + εw g vanishes on the selected direction
at the contact point. Its inward derivative in that parallel direction is
at most −2αεr exp(−αr²), where r is the spherical radius arctan R. -/
theorem boundary_positive (h : RankData R k f u) (hx : ‖x‖ = R)
    (hp : ∀ x : E n, ‖x‖ < R → (tensorMat u x).PosDef) : (tensorMat u x).PosDef := by
  by_contra hn
  obtain ⟨a,ha,hz,hd⟩ := step_one_unit h hx hn
  have hs := tilt_subcap h.pos h.upper hx
  obtain ⟨A,ε,hA,hε,hb⟩ := h.barrier_comparison hs hp
  have hy : ‖-x‖ = R := (norm_neg x).trans hx
  have hm := hs.region (mem_disk.mpr hy.le)
  obtain ⟨b,hb₀,hb₁⟩ := inFrame_unit hm ha
  have hg := Meridian.geodesic h.pos hy
  obtain ⟨V,hV,hV₀⟩ := parallel_exists h.pos hy hb₀
  have he : inFrame (tilt x) (-x) (V 0) = a := by rw [hV₀,hb₁]
  have hτ := geodesic_tensor h hx hm hg hV he hz
  have hw := geodesic_test h.pos hy hg A
  have hS := hτ.sub (hw.const_mul ε)
  have hl : 0 ≤ -(w x ^ 2 / (2*R)) * form (fderiv ℝ (tensorMat u) x x) a a -
      ε * (2*A*Real.arctan R * Real.exp (-A * Real.arctan R^2)) := by
    apply ge_of_tendsto hS.tendsto_slope_zero_right
    filter_upwards [self_mem_nhdsWithin,hg.inside,hV.filter_mono nhdsWithin_le_nhds]
      with t ht ht' hV'
    have hmem := mem_disk.mpr ht'.le
    have hu := (inFrame_norm (hs.region hmem) (V t)).trans hV'.2
    have hs' := hb _ hmem (inFrame (tilt x) (Meridian.curve R (-x) t) (V t))
    rw [hu,mul_one] at hs'
    simp only [Pi.sub_apply,zero_add,hg.start,tilt_rim,he,hz,FRT.test_zero hy,mul_zero,sub_zero]
    exact smul_nonneg (inv_nonneg.mpr (le_of_lt (show 0 < t from ht))) (sub_nonneg.mpr hs')
  have hR := h.pos
  have hr := Real.arctan_pos.mpr h.pos
  have hneg : -(w x ^ 2 / (2*R)) * form (fderiv ℝ (tensorMat u) x x) a a ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) hd
  exact (sub_neg.mpr (hneg.trans_lt (by positivity))).not_ge hl

theorem dichotomy (h : RankData R k f u) :
    (∀ x ∈ disk n R, ¬ (tensorMat u x).PosDef) ∨ ∀ x ∈ disk n R, (tensorMat u x).PosDef := by
  by_cases hp : ∀ x : E n, ‖x‖ < R → (tensorMat u x).PosDef
  · right
    intro x hx
    rcases (mem_disk.mp hx).lt_or_eq with hi|hr
    · exact hp x hi
    exact h.boundary_positive hr hp
  push Not at hp
  obtain ⟨x,hx,hz⟩ := hp
  exact Or.inl (fun _ hy => h.closed_propagation hx hz hy)

end RankData

end CapillaryCM.Round
