import CapillaryCM.WeakLimit

/-! # The two support identities in Theorem 4.4

The support point of the Hausdorff limit need not be unique. For the
reflection comparison it suffices to choose any point of the face.
-/
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace CapillaryCM

open CapillaryLp

variable {n k : ℕ} {R : ℝ} {u v w₀ g f : E n → ℝ} {x y : E n}


theorem close_support {A : ℝ → Solid n} {K : Solid n}
    (h : Tendsto A (𝓝[<] 1) (𝓝 K)) (x : E n) :
    Tendsto (fun t => (A t).innerSupportFun x) (𝓝[<] 1) (𝓝 (K.innerSupportFun x)) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero (g:=fun t => dist (A t) K * ‖x‖) (fun t => dist_nonneg)
    (fun t => by rw [Real.dist_eq]; exact (A t).abs_innerSupportFun_sub_le_dist_mul_norm K x)
  simpa only [zero_mul] using (tendsto_iff_dist_tendsto_zero.mp h).mul_const ‖x‖

theorem join_limit (R : ℝ) (u : E n → ℝ) (x : E n) :
    Tendsto (fun t => join R u t x) (𝓝[<] 1) (𝓝 (u x)) := by
  have hc : Continuous (fun t => join R u t x) := by unfold join; fun_prop
  simpa only [join_one] using hc.continuousWithinAt (x:=1) (s:=Iio 1) |>.tendsto

theorem weakSolid_support (hn : 0 < n) (hR : 0 < R) (hu : ConvexRobin R u)
    (hp : Positive R u) (hx : x ∈ disk n R) :
    (weakSolid R u).innerSupportFun (direction x) = support u x := by
  apply tendsto_nhds_unique (close_support (weakSolid_limit hn hR hu hp) (direction x))
  apply ((join_limit R u x).div_const (w x)).congr'
  filter_upwards [left_of_one] with t ht
  exact (Double.patch_support (solid_patch hn hR (join_strict hu ht)) hx).symm

theorem strictBase_support (hn : 0 < n) (hR : 0 < R) (hu : Cap R u)
    (hp : Positive R u) (hx : ‖x‖ = R) :
    (weakBase R u).innerSupportFun x = u x := by
  have hm := mem_disk.mpr hx.le
  have hh (y) : y ∈ weakBase R u ↔ y ∈ Center.base R u := by
    change y ∈ (weakBase R u : Set (E n)) ↔ _
    rw [weakBase_set hR hu.reg hp]
  refine le_antisymm (ConvexBody.innerSupportFun_le_iff.mpr fun p h =>
    (hh p).mp h x hm) ?_
  have h : gradient u x ∈ weakBase R u := (hh _).mpr fun y hy =>
    (le_add_of_nonneg_right (hu.height_nn hn hm)).trans (hu.le hm hy)
  have he := ConvexBody.inner_le_innerSupportFun x h
  rwa [inner_gradient_left,hu.robin _ hx] at he

theorem weakBase_support (hn : 0 < n) (hR : 0 < R) (hu : ConvexRobin R u)
    (hp : Positive R u) (hx : ‖x‖ = R) :
    (weakBase R u).innerSupportFun x = u x := by
  apply tendsto_nhds_unique (close_support (weakBase_limit hR hu hp) x)
  apply (join_limit R u x).congr'
  filter_upwards [left_of_one] with t ht
  exact (strictBase_support hn hR (join_strict hu ht) (join_pos hR hp (Ico_subset_Icc_self ht)) hx).symm

theorem weakBase_unit (hn : 0 < n) (hR : 0 < R) (hu : ConvexRobin R u)
    (hp : Positive R u) (hx : ‖x‖ = 1) :
    (weakBase R u).innerSupportFun x = u (R • x) / R ∧
      0 < (weakBase R u).innerSupportFun x := by
  have he : ‖R • x‖ = R := by rw [norm_smul,hx,mul_one,Real.norm_of_nonneg hR.le]
  have hh := weakBase_support hn hR hu hp he
  rw [ConvexBody.innerSupportFun_smul_of_nonneg _ _ hR.le,mul_comm,← eq_div_iff hR.ne'] at hh
  exact ⟨hh,(div_pos (hp _ (mem_disk.mpr he.le)) hR).trans_eq hh.symm⟩

theorem weak_contact (hn : 0 < n) (hR : 0 < R) (hu : ConvexRobin R u)
    (hp : Positive R u) (hx : x ∈ disk n R) :
    ∃ p ∈ body R u, plane p x = u x := by
  obtain ⟨p,h,he⟩ := (weakSolid R u).exists_mem_inner_eq_innerSupportFun (direction x)
  obtain ⟨p,rfl⟩ := (ambient n).surjective p
  rw [inner_direction,weakSolid_support hn hR hu hp hx,support,
    div_left_inj₀ (w_pos x).ne'] at he
  exact ⟨p,(weakSolid_mem hR hu.reg.c2 hp).mp h,he⟩

theorem weak_support (hn : 0 < n) (hR : 0 < R) (hu : ConvexRobin R u) (hp : Positive R u)
    (hc : Continuous v) (he : EqOn v u (disk n R)) : Center.Support R v := by
  have hi : Center.Inside R v 0 := fun x hx => by simpa [Center.gap,he hx] using hp x hx
  refine ⟨hc,⟨0,hi⟩,hi.opposite_pos,?_,?_⟩
  · intro x hx
    obtain ⟨p,hp',he'⟩ := (weakBase R u).exists_mem_inner_eq_innerSupportFun x
    change p ∈ (weakBase R u : Set (E n)) at hp'
    rw [weakBase_set hR hu.reg.c2 hp] at hp'
    refine ⟨p,fun y hy => (hp' y hy).trans_eq (he hy).symm,?_⟩
    rw [he',weakBase_support hn hR hu hp hx,he (mem_disk.mpr hx.le)]
  intro x hx
  obtain ⟨p,hm,hl⟩ := weak_contact hn hR hu hp hx
  refine ⟨p.1,fun y hy => ?_,fun y hy => ?_⟩
  · rw [he hy]
    exact (le_add_of_nonneg_right hm.1).trans (hm.2 _ hy)
  have ht := mem_disk.mpr (hy.trans_le (mem_disk.mp hx))
  rw [he hx,he ht,← hl,plane,inner_sub_right]
  exact le_trans (by linarith : _ ≤ ⟪p.1,y⟫ + p.2) (hm.2 y ht)

theorem weak_realization (hn : 0 < n) (hR : 0 < R) (hu : ConvexRobin R u)
    (hp : Positive R u) :
    Convex ℝ (body R u) ∧ IsCompact (body R u) ∧ (interior (body R u)).Nonempty ∧
    (interior {a | (a,0) ∈ body R u}).Nonempty ∧
    ∀ x ∈ disk n R, IsGreatest ((fun p => plane p x) '' body R u) (u x) := by
  refine ⟨body_convex _ _,compact_body hR hu.reg.c2,body_interior hR hu.reg.c2 hp,?_,?_⟩
  · obtain ⟨v,hv,he⟩ := extend_disk (m:=2) hR (f:=u)
      (fun x hx => (hu.reg.c2 x hx).contDiffWithinAt)
    have h : Center.base R u = Center.base R v := by
      ext a
      exact ⟨fun h x hx => (h x hx).trans_eq (he hx).symm,
        fun h x hx => (h x hx).trans_eq (he hx)⟩
    rw [← base_body,h]
    have hs := weak_support hn hR hu hp hv.continuous he
    obtain ⟨z,hz⟩ := hs.interior
    exact ⟨z,(Center.inside_iff hs.cont (hs.zero hR)).mp hz⟩
  intro x hx
  refine ⟨weak_contact hn hR hu hp hx,?_⟩
  rintro _ ⟨p,hp',rfl⟩
  exact hp'.2 x hx

end CapillaryCM
