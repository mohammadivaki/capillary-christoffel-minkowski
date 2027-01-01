import CapillaryCM.Center.Unique

/-! # Continuity of the minimizing point

The fixed competitor at the limiting parameter stays in the interior.
For the moving minimizers we apply Fatou's inequality, allowing a
boundary point and infinite energy in the limit.
-/
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace CapillaryCM.Center

open CapillaryLp

variable {n : ℕ} {R δ ε : ℝ} {h f a J : E n → ℝ} {x y z b : E n} {j : ℝ → ℝ}


variable {X : Type*} [MetricSpace X] [CompactSpace X]
    {H : X → E n → ℝ} {t : X} {U : ℕ → X} {Y : ℕ → E n}

omit [CompactSpace X] in
theorem slice_cont (hc : Continuous (Function.uncurry H)) (t : X) :
    Continuous (H t) :=
  hc.comp (show Continuous (fun x : E n => (t,x)) from continuous_const.prodMk continuous_id)

theorem joint_energy (R : ℝ) (ha : Weight a) (hJ : Weight J) (hj : Continuous j)
    (hc : Continuous (Function.uncurry H)) :
    Continuous (fun p : X × E n => energy R a J j (H p.1) p.2) := by
  have hv : Continuous (fun q : (X × E n) × E n => value a (H q.1.1) q.1.2 q.2) :=
    (ha.cont.comp continuous_snd).mul
      ((hc.comp ((continuous_fst.fst).prodMk continuous_snd)).sub
        ((continuous_fst.snd).inner continuous_snd))
  exact continuous_parametric_integral_of_continuous
    (f:=fun p : X × E n => fun x => primitive j (value a (H p.1) p.2 x) * J x)
    (((cont_primitive hj).comp hv).mul (hJ.cont.comp continuous_snd)) (disk_compact n R)

theorem fatou (R : ℝ) (ha : Weight a) (hJ : Weight J) (hj : Increasing j)
    (hc : Continuous (Function.uncurry H)) (hU : Tendsto U atTop (𝓝 t))
    (hY : Tendsto Y atTop (𝓝 z)) :
    improper R a J j (H t) z ≤ liminf (fun i => improper R a J j (H (U i)) (Y i)) atTop := by
  let c : Cut := ⟨1,one_pos,le_rfl⟩
  let G (i : ℕ) := excess a J j (H (U i)) (Y i) c
  let A (i : ℕ) := (energy R a J (trunc j c) (H (U i)) (Y i) : EReal)
  let B (i : ℕ) := (↑(∫⁻ x in disk n R, G i x) : EReal)
  have he : liminf A atTop = (energy R a J (trunc j c) (H t) z : EReal) := by
    have ht := ((joint_energy R ha hJ (hj.cont_trunc c.2.1) hc).tendsto
      (t,z)).comp (hU.prodMk_nhds hY)
    exact (EReal.tendsto_coe.mpr ht).liminf_eq
  have hm (i : ℕ) : Measurable (G i) := excess_measurable ha hJ hj (slice_cont hc _) _ _
  have hf := lintegral_liminf_le (μ:=volume.restrict (disk n R)) (u:=atTop) hm
  have hpt (x : E n) : excess a J j (H t) z c x ≤ liminf (fun i => G i x) atTop := by
    apply excess_liminf (H:=H ∘ U) (Y:=Y) hj
    exact (tendsto_const_nhds (x:=a x)).mul (((hc.tendsto (t,x)).comp
      (hU.prodMk_nhds (tendsto_const_nhds (x:=x)))).sub (hY.inner (tendsto_const_nhds (x:=x))))
  have hb : (↑(∫⁻ x in disk n R, excess a J j (H t) z c x) : EReal) ≤ liminf B atTop := by
    have hh := EReal.coe_ennreal_le_coe_ennreal_iff.mpr ((lintegral_mono hpt).trans hf)
    rwa [ennreal_liminf] at hh
  rw [improper_decomposition R ha hJ hj (slice_cont hc t) z c,← he]
  refine ((add_le_add le_rfl hb).trans EReal.le_liminf_add).trans (liminf_le_liminf ?_)
  exact Eventually.of_forall fun i => (improper_decomposition R ha hJ hj
    (slice_cont hc (U i)) (Y i) c).symm.le

theorem competitor_limit (ha : Weight a) (hJ : Weight J) (hj : Increasing j)
    (hc : Continuous (Function.uncurry H)) (hU : Tendsto U atTop (𝓝 t))
    (hy : Inside R (H t) y) :
    (∀ᶠ i in atTop, Inside R (H (U i)) y) ∧
    Tendsto (fun i => improper R a J j (H (U i)) y) atTop (𝓝 (improper R a J j (H t) y)) := by
  obtain ⟨δ,hδ,hd⟩ := eventually_positive ha hc hy
  let d : Cut := ⟨min 1 δ,lt_min one_pos hδ,min_le_left _ _⟩
  have he (r : X) (hr : ∀ x ∈ disk n R, δ < value a (H r) y x) :
      Inside R (H r) y ∧
        improper R a J j (H r) y = (energy R a J (trunc j d) (H r) y : EReal) := by
    have hh : Inside R (H r) y := fun x hx =>
      pos_of_mul_pos_right (hδ.trans (hr _ hx)) (ha.pos x).le
    exact ⟨hh,by rw [improper_eq ha hJ hj (slice_cont hc r) hh,
      energy_eq R J j d.2.2 (fun x hx => (min_le_right 1 δ).trans_lt (hr x hx))]⟩
  have ht := hU.prodMk_nhds (tendsto_const_nhds (x:=y))
  have hh := ht.eventually hd
  refine ⟨hh.mono fun _ hr => (he _ hr).1,?_⟩
  rw [(he t hd.self_of_nhds).2]
  exact (EReal.tendsto_coe.mpr ((joint_energy R ha hJ (hj.cont_trunc d.2.1) hc
    ).continuousAt.tendsto.comp ht)).congr' (hh.mono fun _ hr => (he _ hr).2.symm)

theorem center_limit (hR : 0 < R) (ha : Weight a) (hJ : Weight J)
    (hj : Increasing j) (hc : Continuous (Function.uncurry H))
    (hh : ∀ t, Support R (H t))
    (hU : Tendsto U atTop (𝓝 t)) (hY : Tendsto Y atTop (𝓝 z))
    (hy : Centered R a J j (H t) y) (hm : ∀ i, Centered R a J j (H (U i)) (Y i)) :
    z = y := by
  have hz : z ∈ base R (H t) := by
    intro x hx
    exact le_of_tendsto_of_tendsto (hY.inner tendsto_const_nhds)
      (hc.continuousAt.tendsto.comp (hU.prodMk_nhds tendsto_const_nhds))
        (Eventually.of_forall fun i => (hm i).1.mem x hx)
  obtain ⟨hi,hl⟩ := competitor_limit ha hJ hj hc hU hy.1
  have hbound : improper R a J j (H t) z ≤ improper R a J j (H t) y :=
    calc
      _ ≤ liminf (fun i => improper R a J j (H (U i)) (Y i)) atTop := fatou R ha hJ hj hc hU hY
      _ ≤ limsup (fun i => improper R a J j (H (U i)) (Y i)) atTop := liminf_le_limsup
      _ ≤ limsup (fun i => improper R a J j (H (U i)) y) atTop :=
        limsup_le_limsup (hi.mono fun i h => (hm i).minimum hR ha hJ hj (hh _) h.mem)
      _ = _ := hl.limsup_eq
  have hmin : IsMinOn (improper R a J j (H t)) (base R (H t)) z :=
    fun _ hu => hbound.trans (hy.minimum hR ha hJ hj (hh t) hu)
  exact (min_centered hR ha hJ hj (hh t) hz hmin).unique hR ha hJ hj (hh t).cont hy

theorem continuous_center (hR : 0 < R) (ha : Weight a) (hJ : Weight J)
    (hj : Increasing j) (hc : Continuous (Function.uncurry H))
    (hh : ∀ t, Support R (H t)) {Z : X → E n} (hz : ∀ t, Centered R a J j (H t) (Z t)) :
    Continuous Z := by
  obtain ⟨C,hC⟩ := (isCompact_univ.prod (disk_compact n R)).bddAbove_image hc.continuousOn
  have hB (t : X) : Z t ∈ closedBall 0 (C/R) :=
    mem_closedBall_zero_iff.mpr ((le_div_iff₀ hR).mpr (dual_estimate hR _ fun x hx =>
      ((hz t).1.mem x hx).trans (hC ⟨(t,x),⟨mem_univ _,hx⟩,rfl⟩)))
  apply continuous_iff_seqContinuous.mpr
  intro U t hU
  rw [Metric.tendsto_nhds]
  intro ε hε
  by_contra hn
  have hb : ∃ᶠ i in atTop, (Z ∘ U) i ∈ closedBall 0 (C/R) ∩ {w | ε ≤ dist w (Z t)} := by
    exact (not_eventually.mp hn).mono fun i hi => ⟨hB _,le_of_not_gt hi⟩
  obtain ⟨z,hz',φ,hφ,hz''⟩ := ((isCompact_closedBall (0:E n) (C/R)).inter_right
    (isClosed_le continuous_const (continuous_id.dist continuous_const))).tendsto_subseq' hb
  have he := center_limit hR ha hJ hj hc hh (hU.comp hφ.tendsto_atTop)
    hz'' (hz t) (fun i => hz (U (φ i)))
  have hh : ε ≤ dist z (Z t) := hz'.2
  rw [he,dist_self] at hh
  exact hε.not_ge hh

end CapillaryCM.Center
