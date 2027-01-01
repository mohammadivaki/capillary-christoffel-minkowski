import CapillaryCM.Center.MomentLimit
import CapillaryCM.Center.Extension

/-! # The two halves of the integral near the boundary

Subtract the integral with a fixed cutoff. On the half facing the normal the
remaining integrand increases as t decreases to zero. On the opposite half the
support is bounded away from zero and the remaining integrand vanishes.
-/
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace CapillaryCM.Center

open CapillaryLp

variable {n : ℕ} {R δ ε : ℝ} {h f a J : E n → ℝ} {x y z b : E n} {j : ℝ → ℝ}


theorem prim_difference_anti (hj : Increasing j) (hε : 0 < ε) (he : ε ≤ δ) :
    Antitone (fun s => primitive (trunc j ε) s - primitive (trunc j δ) s) := by
  intro s t hst
  have hc := hj.cont_trunc hε
  have hd := hj.cont_trunc (hε.trans_le he)
  have he₁ := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (1:ℝ) s) (hc.intervalIntegrable s t) (μ:=volume)
  have he₂ := intervalIntegral.integral_add_adjacent_intervals
    (hd.intervalIntegrable (1:ℝ) s) (hd.intervalIntegrable s t) (μ:=volume)
  have hm := intervalIntegral.integral_mono_on hst (hc.intervalIntegrable _ _)
    (hd.intervalIntegrable _ _) (μ:=volume) (fun x _ => hj.strict.monotoneOn
      (hε.trans_le (le_max_left _ _)) ((hε.trans_le he).trans_le (le_max_left _ _))
        (max_le_max he le_rfl))
  dsimp only [primitive]
  linarith only [he₁,he₂,hm]

theorem value_shift (a h : E n → ℝ) (y b x : E n) (t : ℝ) :
    value a h (y - t • b) x = value a h y x + t * (a x * ⟪b,x⟫) := by
  unfold value gap
  rw [inner_sub_left,real_inner_smul_left]
  ring

theorem shift_safe (ha : Weight a) (hc : Continuous h)
    (hi : ∀ᶠ t : ℝ in 𝓝[>] 0, Inside R h (y - t • b)) :
    ∃ δ > 0, δ ≤ 1 ∧ Safe R δ a h b y := by
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,ht'⟩ := (hp.and hi).exists
  obtain ⟨c,hc',hl⟩ := compact_positive (disk_compact n R)
    (cont_value_at ha hc (y - t • b)).continuousOn (fun _ hx => ht'.pos ha hx)
  obtain ⟨δ,hδ,he⟩ := exists_between (lt_min hc' one_pos)
  refine ⟨δ,hδ,he.le.trans (min_le_right _ _),fun x hx hp => ?_⟩
  apply (he.trans_le ((min_le_left _ _).trans (hl _ hx))).trans_le
  rw [value_shift]
  exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (le_of_lt ht)
    (mul_nonpos_of_nonneg_of_nonpos (ha.pos x).le hp))

open scoped ENNReal

theorem regular_half (hJ : Weight J) (hj : Increasing j) {c : Cut}
    (hs : Safe R c a h b y) (hx : x ∈ disk n R) (hp : ⟪b,x⟫ ≤ 0) :
    excess a J j h y c x = 0 := by
  rw [excess_eq hJ hj]
  have hl := (hs x hx hp).le
  have he (i) : (lowerCut c i).val ≤ c.val := min_le_left _ _
  simp only [remainder,prim_eq c.2.2 hl,prim_eq (lowerCut c _).2.2 ((he _).trans hl),
    sub_self,zero_mul,ENNReal.ofReal_zero,iSup_const]

theorem singular_half (ha : Weight a) (hJ : Weight J) (hj : Increasing j) {c : Cut}
    {s t : ℝ} (hst : s ≤ t) (hs : Safe R c a h b (y - t • b)) (hx : x ∈ disk n R) :
    excess a J j h (y - t • b) c x ≤ excess a J j h (y - s • b) c x := by
  rcases le_total ⟪b,x⟫ 0 with hp|hp
  · rw [regular_half hJ hj hs hx hp]
    exact bot_le
  have hv : value a h (y - s • b) x ≤ value a h (y - t • b) x := by
    rw [value_shift,value_shift]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hst (mul_nonneg (ha.pos x).le hp))
  rw [excess_eq hJ hj,excess_eq hJ hj]
  refine iSup_mono fun i => ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
    (prim_difference_anti hj (lowerCut c i).2.1 ?_ hv) (hJ.pos _).le)
  exact min_le_left _ _

theorem half_limit (ha : Weight a) (hJ : Weight J) (hj : Increasing j)
    (hc : Continuous h) {r : ℝ} (hr : 0 < r) {c : Cut}
    (hs : ∀ t ∈ Ioo (0:ℝ) r, Safe R c a h b (y - t • b))
    {T : ℕ → ℝ} (hT : ∀ i, T i ∈ Ioo (0:ℝ) r) (ht : Antitone T)
    (hl : Tendsto T atTop (𝓝[>] 0)) :
    Tendsto (fun t : ℝ => ∫⁻ x in disk n R, excess a J j h (y - t • b) c x) (𝓝[>] 0)
      (𝓝 (∫⁻ x in disk n R, excess a J j h y c x)) := by
  let G (t : ℝ) := excess a J j h (y - t • b) c
  let I (t : ℝ) := ∫⁻ x in disk n R, G t x
  have he := ae_restrict_mem (μ:=volume) (disk_compact n R).measurableSet
  have hi : AntitoneOn I (Ioo (0:ℝ) r) := by
    intro s _ t ht' hst
    exact lintegral_mono_ae (he.mono fun _ hx => singular_half ha hJ hj hst (hs _ ht') hx)
  have hm (x) (hx : x ∈ disk n R) : Monotone (fun i => G (T i) x) :=
    fun i _ hil => singular_half ha hJ hj (ht hil) (hs _ (hT i)) hx
  have hp (x) (hx : x ∈ disk n R) :
      Tendsto (fun i => G (T i) x) atTop (𝓝 (excess a J j h y c x)) := by
    have hu := tendsto_atTop_iSup (hm _ hx)
    have hv : Tendsto (fun i => value a h (y - T i • b) x) atTop (𝓝 (value a h y x)) := by
      have hh : Continuous (fun z => value a h z x) := by unfold value gap; fun_prop
      exact (hh.tendsto y).comp ((line_tendsto y b).comp (hl.mono_right nhdsWithin_le_nhds))
    have hh := excess_liminf (H:=fun _ => h) (Y:=fun i => y - T i • b) hj c J hv
    have h₁ : excess a J j h y c x ≤ ⨆ i, G (T i) x := hh.trans_eq hu.liminf_eq
    have h₂ : (⨆ i, G (T i) x) ≤ excess a J j h y c x := by
      refine iSup_le (fun i => ?_)
      simpa only [zero_smul,sub_zero] using
        singular_half ha hJ hj (hT i).1.le (hs _ (hT i)) hx
    exact (le_antisymm h₂ h₁) ▸ hu
  have hl' : Tendsto (I ∘ T) atTop (𝓝 (∫⁻ x in disk n R, excess a J j h y c x)) :=
    lintegral_tendsto_of_tendsto_of_monotone (f:=G ∘ T) (F:=excess a J j h y c)
      (fun i => (excess_measurable ha hJ hj hc _ _).aemeasurable)
      (he.mono hm) (he.mono hp)
  have hi' := AntitoneOn.tendsto_nhdsWithin_Ioo_right (nonempty_Ioo.mpr hr) hi
    (OrderTop.bddAbove _)
  exact (tendsto_nhds_unique (hi'.comp hl) hl') ▸ hi'

theorem boundary_limit (ha : Weight a) (hJ : Weight J) (hj : Increasing j)
    (hc : Continuous h) (hi : ∀ᶠ t : ℝ in 𝓝[>] 0, Inside R h (y - t • b)) :
    Tendsto (fun t : ℝ => improper R a J j h (y - t • b)) (𝓝[>] 0)
      (𝓝 (improper R a J j h y)) := by
  obtain ⟨δ,hδ,hd,hs⟩ := shift_safe ha hc hi
  let c : Cut := ⟨δ,hδ,hd⟩
  have ht := (line_tendsto y b).mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
  obtain ⟨r,hr,hε⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (ht.eventually (hs.near ha hc))
  obtain ⟨T,hm,_,hl⟩ := exists_seq_strictAnti_tendsto_nhdsWithin (0:ℝ)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hl.eventually (Ioo_mem_nhdsGT hr))
  have hs' (i : ℕ) := hN (i+N) (Nat.le_add_left _ _)
  have hh := half_limit (c:=c) ha hJ hj hc hr (fun _ hx => hε hx) hs'
    (fun _ _ hle => hm.antitone (Nat.add_le_add_right hle _)) (hl.comp (tendsto_add_atTop_nat N))
  have hg := ((cont_energy R ha hJ (hj.cont_trunc hδ) hc).tendsto y).comp ht
  rw [improper_decomposition R ha hJ hj hc y c]
  exact (real_add_tends hg hh).congr (fun _ => (improper_decomposition R ha hJ hj hc _ c).symm)

end CapillaryCM.Center
