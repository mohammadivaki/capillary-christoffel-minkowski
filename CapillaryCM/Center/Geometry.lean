import CapillaryLp.MixedEqualityCase
import CapillaryLp.SupportBounds

/-! # The horizontal section and the inward direction at a supporting plane

The chart may be affine or stereographic. The horizontal component of
the normal is a positive radial multiple of x. Dividing the support by
this factor makes a change of origin linear in the chart.
-/
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace CapillaryCM.Center

open CapillaryLp

variable {n : ℕ} {R δ ε : ℝ} {h f a J : E n → ℝ} {x y z b : E n} {j : ℝ → ℝ}

def gap (h : E n → ℝ) (z x : E n) := h x - ⟪z,x⟫

def base (R : ℝ) (h : E n → ℝ) : Set (E n) :=
  {z | ∀ x ∈ disk n R, ⟪z,x⟫ ≤ h x}

def Inside (R : ℝ) (h : E n → ℝ) (z : E n) := Positive R (gap h z)

theorem Inside.mem (hz : Inside R h z) : z ∈ base R h :=
  fun x hx => (sub_pos.mp (hz x hx)).le

theorem base_closed (R : ℝ) (h : E n → ℝ) : IsClosed (base R h) := by
  have he : base R h = ⋂ x ∈ disk n R, {z | ⟪z,x⟫ ≤ h x} := by
    ext z
    simp [base]
  rw [he]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_le (continuous_id.inner continuous_const) continuous_const

theorem base_convex (R : ℝ) (h : E n → ℝ) : Convex ℝ (base R h) := by
  intro z hz y hy p q hp hq he x hx
  rw [inner_add_left,real_inner_smul_left,real_inner_smul_left]
  refine (add_le_add (mul_le_mul_of_nonneg_left (hz x hx) hp)
    (mul_le_mul_of_nonneg_left (hy x hx) hq)).trans_eq ?_
  rw [← add_mul,he,one_mul]

theorem base_compact (hR : 0 < R) (hc : ContinuousOn h (disk n R)) :
    IsCompact (base R h) := by
  obtain ⟨C,hC⟩ := (disk_compact n R).bddAbove_image hc
  refine (isCompact_closedBall (0:E n) (C/R)).of_isClosed_subset (base_closed R h) ?_
  intro y hy
  exact mem_closedBall_zero_iff.mpr ((le_div_iff₀ hR).mpr
    (dual_estimate hR _ fun x hx => (hy _ hx).trans (hC ⟨x,hx,rfl⟩)))

theorem inside_open (hc : Continuous h) : IsOpen {z | Inside R h z} := by
  refine isOpen_iff_mem_nhds.mpr fun z hz => ?_
  change ∀ᶠ y in 𝓝 z, ∀ x ∈ disk n R, 0 < gap h y x
  apply (disk_compact n R).eventually_forall_of_forall_eventually
  intro x hx
  have hd : Continuous (fun p : E n × E n => gap h p.1 p.2) :=
    (hc.comp continuous_snd).sub (continuous_fst.inner continuous_snd)
  exact hd.continuousAt.eventually (lt_mem_nhds (hz _ hx))

theorem inside_iff (hc : Continuous h) (h₀ : 0 < h 0) :
    Inside R h z ↔ z ∈ interior (base R h) := by
  constructor
  · intro hz
    exact interior_maximal (fun _ hy => Inside.mem hy) (inside_open (R:=R) hc) hz
  intro hz x hx
  by_cases hn : x = 0
  · simpa [hn,gap]
  have ht : Tendsto (fun t : ℝ => z + t • x) (𝓝[>] 0) (𝓝 z) := by
    have hh : Continuous (fun t : ℝ => z + t • x) := by fun_prop
    simpa using (hh.continuousWithinAt (x:=0) (s:=Ioi 0)).tendsto
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht',hm⟩ := (hpos.and
    (ht.eventually (show ∀ᶠ w in 𝓝 z, w ∈ base R h from mem_interior_iff_mem_nhds.mp hz))).exists
  have hh := hm x hx
  rw [inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq] at hh
  exact sub_pos.mpr ((lt_add_of_pos_right _ (mul_pos (show 0 < t from ht')
    (sq_pos_of_pos (norm_pos_iff.mpr hn)))).trans_le hh)

/-- For a possibly degenerate support parametrization, the interior of
the base suffices to rule out two opposite supports through one point. -/
theorem Inside.opposite_pos (hz : Inside R h z) (y x : E n) (hx : ‖x‖ = R)
    (he : gap h y x = 0) : 0 < gap h y (-x) := by
  have hl := sub_pos.mp (hz _ (mem_disk.mpr hx.le))
  have hr := sub_pos.mp (hz _ (mem_disk.mpr ((norm_neg _).trans hx).le))
  rw [gap,inner_neg_right]
  rw [inner_neg_right] at hr
  exact sub_pos.mpr ((neg_lt_neg (hl.trans_eq (sub_eq_zero.mp he))).trans hr)

structure Support (R : ℝ) (h : E n → ℝ) : Prop where
  cont : Continuous h
  interior : ∃ z, Inside R h z
  opposite_pos : ∀ y x, ‖x‖ = R → gap h y x = 0 → 0 < gap h y (-x)
  rim : ∀ x, ‖x‖ = R → ∃ p ∈ base R h, ⟪p,x⟫ = h x
  contact : ∀ x ∈ disk n R, ∃ p ∈ base R h,
    ∀ y, ‖y‖ = ‖x‖ → h x + ⟪p,y-x⟫ ≤ h y

theorem Support.zero (hh : Support R h) (hR : 0 < R) : 0 < h 0 := by
  obtain ⟨z,hz⟩ := hh.interior
  simpa [gap] using hz 0 (zero_mem_disk n hR.le)

theorem Support.of_cap (hn : 0 < n) (hR : 0 < R) (hc : Continuous h)
    (hu : Cap R h) : Support R h := by
  have hg (x) (hx : x ∈ disk n R) : gradient h x ∈ base R h :=
    fun _ hy => (le_add_of_nonneg_right (hu.height_nn hn hx)).trans (hu.le hx hy)
  have hi : Inside R h (gradient h 0) := by
    intro x hx
    rw [gap,inner_gradient_left]
    exact centered_pos hn hR ⟨h,hu⟩ x hx
  refine ⟨hc,⟨gradient h 0,hi⟩,hi.opposite_pos,
    fun x hx => ⟨gradient h x,hg _ (mem_disk.mpr hx.le),?_⟩,
    fun x hx => ⟨gradient h x,hg x hx,?_⟩⟩
  · rw [inner_gradient_left,hu.robin _ hx]
  · intro y hy
    rw [inner_gradient_left,← plane_point]
    exact hu.le hx (mem_disk.mpr (hy.trans_le (mem_disk.mp hx)))

/-- A supporting normal pointing strictly into every active constraint.
The nearest point to the origin in a section of the normal cone works
also when the footprint has a corner. -/
theorem inward (hy : y ∈ base R h) (hz : Inside R h z) (hn : ¬ Inside R h y) :
    ∃ b : E n, b ≠ 0 ∧ (∀ p ∈ base R h, ⟪b,p-y⟫ ≤ 0) ∧
      ∀ x ∈ disk n R, gap h y x = 0 → 0 < ⟪b,x⟫ := by
  let S := {v : E n | 1 ≤ ⟪v,y-z⟫} ∩ ⋂ p ∈ base R h, {v : E n | ⟪v,p-y⟫ ≤ 0}
  have hc : IsClosed S := (isClosed_le continuous_const (continuous_id.inner continuous_const)).inter
    (isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_le (continuous_id.inner continuous_const) continuous_const)
  have hv : Convex ℝ S := by
    intro b hb d hd t s ht hs hts
    simp only [S,mem_inter_iff,mem_ofPred_eq,mem_iInter] at hb hd ⊢
    constructor
    · rw [inner_add_left,real_inner_smul_left,real_inner_smul_left]
      exact hts.ge.trans (add_le_add (le_mul_of_one_le_right ht hb.1)
        (le_mul_of_one_le_right hs hd.1))
    · intro p hp
      rw [inner_add_left,real_inner_smul_left,real_inner_smul_left]
      exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ht (hb.2 p hp))
        (mul_nonpos_of_nonneg_of_nonpos hs (hd.2 p hp))
  have ha (x) (hx : x ∈ disk n R) (he : gap h y x = 0) :
      0 < ⟪x,y-z⟫ ∧ ⟪x,y-z⟫⁻¹ • x ∈ S := by
    have he' : h x = ⟪y,x⟫ := sub_eq_zero.mp he
    have hp : 0 < ⟪x,y-z⟫ := by
      rw [real_inner_comm,inner_sub_left,← he']
      exact hz _ hx
    refine ⟨hp,?_,mem_iInter.mpr fun p => mem_iInter.mpr fun hp' => ?_⟩
    · simp [real_inner_smul_left,hp.ne']
    · change ⟪⟪x,y-z⟫⁻¹ • x,p-y⟫ ≤ 0
      rw [real_inner_smul_left]
      apply mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr hp).le
      rw [real_inner_comm,inner_sub_left,← he']
      exact sub_nonpos.mpr (hp' x hx)
  obtain ⟨x,hx,hx'⟩ : ∃ x ∈ disk n R, gap h y x = 0 := by
    by_contra! hne
    exact hn fun x hx => lt_of_le_of_ne (sub_nonneg.mpr (hy x hx)) (Ne.symm (hne x hx))
  obtain ⟨b,hb,hb'⟩ := exists_norm_eq_iInf_of_complete_convex
    ⟨_,(ha x hx hx').2⟩ hc.isComplete hv 0
  have hb₀ : b ≠ 0 := by
    intro he
    have h₁ : 1 ≤ ⟪b,y-z⟫ := hb.1
    norm_num [he] at h₁
  refine ⟨b,hb₀,fun _ hp => mem_iInter.mp (mem_iInter.mp hb.2 _) hp,?_⟩
  intro w hw he
  obtain ⟨hp,hs⟩ := ha w hw he
  have hi := (norm_eq_iInf_iff_real_inner_le_zero hv hb).mp hb' _ hs
  rw [zero_sub,inner_neg_left,inner_sub_right,real_inner_smul_right,
    real_inner_self_eq_norm_sq] at hi
  exact pos_of_mul_pos_right (by linarith only [hi,sq_pos_of_pos (norm_pos_iff.mpr hb₀)] :
    0 < ⟪w,y-z⟫⁻¹ * ⟪b,w⟫) (inv_pos.mpr hp).le

theorem inward_unit (hy : y ∈ base R h) (hz : Inside R h z) (hn : ¬ Inside R h y) :
    ∃ b : E n, ‖b‖ = 1 ∧ (∀ p ∈ base R h, ⟪b,p-y⟫ ≤ 0) ∧
      ∀ x ∈ disk n R, gap h y x = 0 → 0 < ⟪b,x⟫ := by
  obtain ⟨b,hb,hb',hs⟩ := inward hy hz hn
  refine ⟨NormedSpace.normalize b,NormedSpace.norm_normalize hb,?_,?_⟩
  · intro p hp
    change ⟪‖b‖⁻¹ • b,p-y⟫ ≤ 0
    rw [real_inner_smul_left]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (hb' p hp)
  intro x hx he
  change 0 < ⟪‖b‖⁻¹ • b,x⟫
  rw [real_inner_smul_left]
  exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr hb)) (hs x hx he)

/-- The two opposite horizontal directions in Lemma 4.3 and Theorem 4.4. -/
theorem Support.opposite (hh : Support R h) (hR : 0 < R) (hy : y ∈ base R h)
    (hu : ‖b‖ = 1) (hb : ∀ p ∈ base R h, ⟪b,p-y⟫ ≤ 0) :
    gap h y (R • b) = 0 ∧ 0 < gap h y (-(R • b)) := by
  have he : ‖R • b‖ = R := by rw [norm_smul,hu,mul_one,Real.norm_of_nonneg hR.le]
  have hx := mem_disk.mpr he.le
  obtain ⟨p,hp,hp'⟩ := hh.rim _ he
  have hm (p) (hp : p ∈ base R h) : ⟪p,R • b⟫ ≤ ⟪y,R • b⟫ := by
    rw [← sub_nonpos,← inner_sub_left,real_inner_smul_right,real_inner_comm b]
    exact mul_nonpos_of_nonneg_of_nonpos hR.le (hb p hp)
  have he' : h (R • b) = ⟪y,R • b⟫ := le_antisymm (hp' ▸ hm p hp) (hy _ hx)
  exact ⟨sub_eq_zero.mpr he',hh.opposite_pos y _ he (sub_eq_zero.mpr he')⟩

end CapillaryCM.Center
