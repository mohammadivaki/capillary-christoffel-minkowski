import CapillaryCM.Approximation

/-! # Hausdorff convergence of the approximating bodies and their bases -/
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace CapillaryCM

open CapillaryLp

variable {n k : ℕ} {R : ℝ} {u v w₀ g f : E n → ℝ} {x y : E n}


variable {c t : ℝ} {K : Solid n} {A : ℝ → Solid n}

theorem left_of_one : ∀ᶠ t : ℝ in 𝓝[<] 1, t ∈ Ico (0:ℝ) 1 := by
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds zero_lt_one)]
    with t ht ht'
  exact ⟨le_of_lt ht',ht⟩

theorem hausdorff_squeeze (hc : 0 < c)
    (hl : ∀ t ∈ Ico (0:ℝ) 1, ∀ p ∈ K, t • p ∈ A t)
    (hr : ∀ t ∈ Ico (0:ℝ) 1, ∀ p ∈ A t, (t+(1-t)*c)⁻¹ • p ∈ K) :
    Tendsto A (𝓝[<] 1) (𝓝 K) := by
  obtain ⟨M,hM⟩ := K.isBounded.exists_norm_le
  obtain ⟨p,hp⟩ := K.nonempty
  have hm := (norm_nonneg _).trans (hM p hp)
  let d (t : ℝ) := t+(1-t)*c
  have ht : Tendsto (fun t => (|d t-1| + |1-t|) * M) (𝓝[<] 1) (𝓝 0) := by
    have hh : Continuous (fun t => (|d t-1| + |1-t|) * M) := by unfold d; fun_prop
    simpa [d] using hh.continuousWithinAt (x:=1) (s:=Iio 1) |>.tendsto
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ ht
  filter_upwards [left_of_one] with t hs
  have hd : 0 < d t := add_pos_of_nonneg_of_pos hs.1 (mul_pos (sub_pos.mpr hs.2) hc)
  apply hausdorffDist_le_of_mem_dist (by positivity)
  · intro q hq
    let y := (d t)⁻¹ • q
    have hy : y ∈ K := hr t hs q hq
    refine ⟨y,hy,?_⟩
    rw [dist_eq_norm,show q - y = (d t - 1) • y by
      rw [sub_smul,one_smul,show d t • y = q from smul_inv_smul₀ hd.ne' q],
      norm_smul,Real.norm_eq_abs]
    exact mul_le_mul (le_add_of_nonneg_right (abs_nonneg _)) (hM y hy)
      (norm_nonneg _) (by positivity)
  intro q hq
  refine ⟨t • q,hl _ hs q hq,?_⟩
  rw [dist_eq_norm,show q - t • q = (1-t) • q by rw [sub_smul,one_smul],
    norm_smul,Real.norm_eq_abs]
  exact mul_le_mul (le_add_of_nonneg_left (abs_nonneg _)) (hM q hq)
    (norm_nonneg _) (by positivity)

theorem weakSolid_scale (hR : 0 < R) (hu : C2 R u) (hp : Positive R u)
    (hv : C2 R v) (hq : Positive R v) (ht : 0 ≤ t)
    (he : ∀ x ∈ disk n R, t * u x ≤ v x) :
    ∀ p ∈ weakSolid R u, t • p ∈ weakSolid R v := by
  intro p h
  obtain ⟨z,rfl⟩ := (ambient n).surjective p
  have hz := (weakSolid_mem hR hu hp).mp h
  rw [← map_smul]
  refine (weakSolid_mem hR hv hq).mpr ⟨mul_nonneg ht hz.1,fun x hx => ?_⟩
  rw [plane_smul]
  exact (mul_le_mul_of_nonneg_left (hz.2 x hx) ht).trans (he x hx)

theorem weakBase_scale (hR : 0 < R) (hu : C2 R u) (hp : Positive R u)
    (hv : C2 R v) (hq : Positive R v) (ht : 0 ≤ t)
    (he : ∀ x ∈ disk n R, t * u x ≤ v x) :
    ∀ p ∈ weakBase R u, t • p ∈ weakBase R v := by
  change ∀ p ∈ (weakBase R u : Set (E n)), t • p ∈ (weakBase R v : Set (E n))
  rw [weakBase_set hR hu hp,weakBase_set hR hv hq]
  intro p h x hx
  rw [real_inner_smul_left]
  exact (mul_le_mul_of_nonneg_left (h _ hx) ht).trans (he _ hx)

theorem weakSolid_limit (hn : 0 < n) (hR : 0 < R) (hu : ConvexRobin R u)
    (hp : Positive R u) :
    Tendsto (fun t => solid R (join R u t)) (𝓝[<] 1) (𝓝 (weakSolid R u)) := by
  obtain ⟨c,hc,hm⟩ := model_dominated hu.reg.c2 hp
  have hh (t) (ht : t ∈ Ico (0:ℝ) 1) := join_pos hR hp (Ico_subset_Icc_self ht)
  apply hausdorff_squeeze hc
  · intro t ht
    rw [← weakSolid_strict hn hR (join_strict hu ht) (hh t ht)]
    exact weakSolid_scale hR hu.reg.c2 hp (join_strict hu ht).reg (hh t ht) ht.1
      (fun x _ => join_left hR ht u x)
  intro t ht
  rw [← weakSolid_strict hn hR (join_strict hu ht) (hh t ht)]
  exact weakSolid_scale hR (join_strict hu ht).reg (hh t ht) hu.reg.c2 hp
    (inv_nonneg.mpr (add_nonneg ht.1 (mul_nonneg (sub_nonneg.mpr ht.2.le) hc.le)))
    (fun _ hx => join_right hc hm ht hx)

theorem weakBase_limit (hR : 0 < R) (hu : ConvexRobin R u) (hp : Positive R u) :
    Tendsto (fun t => weakBase R (join R u t)) (𝓝[<] 1) (𝓝 (weakBase R u)) := by
  obtain ⟨c,hc,hm⟩ := model_dominated hu.reg.c2 hp
  have hh (t) (ht : t ∈ Ico (0:ℝ) 1) := join_pos hR hp (Ico_subset_Icc_self ht)
  apply hausdorff_squeeze hc
  · exact fun t ht => weakBase_scale hR hu.reg.c2 hp (join_strict hu ht).reg (hh t ht) ht.1
      (fun x _ => join_left hR ht u x)
  exact fun t ht => weakBase_scale hR (join_strict hu ht).reg (hh t ht) hu.reg.c2 hp
    (inv_nonneg.mpr (add_nonneg ht.1 (mul_nonneg (sub_nonneg.mpr ht.2.le) hc.le)))
    (fun _ hx => join_right hc hm ht hx)

end CapillaryCM
