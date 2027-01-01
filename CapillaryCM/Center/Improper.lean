import CapillaryCM.Center.Functional

/-! # The improper integral on the closed base

We normalize the primitive by ψ(1) = 0. For a lower cutoff ε the
integrand below ε is the tangent line at ε. Decreasing ε to zero
recovers the integral by monotone convergence, including the value +∞.
-/
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace CapillaryCM.Center

open CapillaryLp

variable {n : ℕ} {R δ ε : ℝ} {h f a J : E n → ℝ} {x y z b : E n} {j : ℝ → ℝ}


theorem eventually_positive {X : Type*} [TopologicalSpace X] {t : X} {H : X → E n → ℝ}
    (ha : Weight a) (hc : Continuous (Function.uncurry H)) (hy : Inside R (H t) y) :
    ∃ δ > 0, ∀ᶠ p in 𝓝 (t,y), ∀ x ∈ disk n R, δ < value a (H p.1) p.2 x := by
  have hv : Continuous (fun q : (X × E n) × E n => value a (H q.1.1) q.1.2 q.2) :=
    (ha.cont.comp continuous_snd).mul
      ((hc.comp ((continuous_fst.fst).prodMk continuous_snd)).sub
        ((continuous_fst.snd).inner continuous_snd))
  have hg : Continuous (value a (H t) y) :=
    hv.comp (show Continuous (fun x : E n => ((t,y),x)) from
      continuous_const.prodMk continuous_id)
  obtain ⟨c,hc',hl⟩ := compact_positive (disk_compact n R) hg.continuousOn
    (fun x hx => mul_pos (ha.pos x) (hy x hx))
  obtain ⟨δ,hδ,hδ'⟩ := exists_between hc'
  exact ⟨δ,hδ,(disk_compact n R).eventually_forall_of_forall_eventually
    fun x hx => hv.continuousAt.eventually (lt_mem_nhds (hδ'.trans_le (hl x hx)))⟩


abbrev Cut := Ioc (0 : ℝ) 1

def improper (R : ℝ) (a J : E n → ℝ) (j : ℝ → ℝ) (h : E n → ℝ) (y : E n) : EReal :=
  ⨆ d : Cut, (energy R a J (trunc j d) h y : EReal)

theorem prim_eq (he : ε ≤ 1) {r : ℝ} (hr : ε ≤ r) :
    primitive (trunc j ε) r = primitive j r := by
  apply intervalIntegral.integral_congr
  intro t ht
  exact congrArg j (max_eq_right ((le_min he hr).trans ht.1))

theorem prim_mono (hj : Increasing j) (hε : 0 < ε) (h₁ : ε ≤ δ) (h₂ : δ ≤ 1) (r : ℝ) :
    primitive (trunc j δ) r ≤ primitive (trunc j ε) r := by
  rcases le_total δ r with h|h
  · rw [prim_eq h₂ h,prim_eq (h₁.trans h₂) (h₁.trans h)]
  unfold primitive
  rw [intervalIntegral.integral_symm,intervalIntegral.integral_symm (f:=trunc j ε),
    neg_le_neg_iff]
  refine intervalIntegral.integral_mono_on (h.trans h₂)
    ((hj.cont_trunc hε).intervalIntegrable _ _)
    ((hj.cont_trunc (hε.trans_le h₁)).intervalIntegrable _ _) ?_
  intro t _
  exact hj.strict.monotoneOn (hε.trans_le (le_max_left _ _))
    (hε.trans_le (h₁.trans (le_max_left _ _))) (max_le_max h₁ le_rfl)

theorem energy_mono (ha : Weight a) (hJ : Weight J) (hj : Increasing j)
    (hc : Continuous h) (hε : 0 < ε) (h₁ : ε ≤ δ) (h₂ : δ ≤ 1) (y : E n) :
    energy R a J (trunc j δ) h y ≤ energy R a J (trunc j ε) h y := by
  have hi {r : ℝ} (hr : 0 < r) :
      IntegrableOn (fun x => primitive (trunc j r) (value a h y x) * J x) (disk n R) volume :=
    (((cont_primitive (hj.cont_trunc hr)).comp (cont_value_at ha hc y)).mul hJ.cont
      ).continuousOn.integrableOn_compact (disk_compact n R)
  exact setIntegral_mono_on (hi (hε.trans_le h₁)) (hi hε) (disk_compact n R).measurableSet
    fun _ _ => mul_le_mul_of_nonneg_right (prim_mono hj hε h₁ h₂ _) (hJ.pos _).le

theorem energy_eq (R : ℝ) (J : E n → ℝ) (j : ℝ → ℝ) (he : ε ≤ 1)
    (hh : ∀ x ∈ disk n R, ε < value a h y x) :
    energy R a J (trunc j ε) h y = energy R a J j h y := by
  apply setIntegral_congr_fun (disk_compact n R).measurableSet
  intro x hx
  dsimp only
  rw [prim_eq he (hh x hx).le]

theorem improper_eq (ha : Weight a) (hJ : Weight J) (hj : Increasing j)
    (hc : Continuous h) (hy : Inside R h y) :
    improper R a J j h y = (energy R a J j h y : EReal) := by
  obtain ⟨c,hc',hl⟩ := compact_positive (disk_compact n R) (cont_value_at ha hc y).continuousOn
    (fun x hx => mul_pos (ha.pos x) (hy x hx))
  obtain ⟨δ,hδ,hd⟩ := exists_between hc'
  have he {r : ℝ} (hr : r ≤ δ) (hr' : r ≤ 1) :
      energy R a J (trunc j r) h y = energy R a J j h y :=
    energy_eq R J j hr' fun x hx => hr.trans_lt (hd.trans_le (hl x hx))
  refine le_antisymm (iSup_le fun d => EReal.coe_le_coe_iff.mpr ?_) ?_
  · exact (energy_mono ha hJ hj hc (lt_min d.2.1 hδ) (min_le_left _ _) d.2.2 y).trans_eq
      (he (min_le_right _ _) ((min_le_left _ _).trans d.2.2))
  let d : Cut := ⟨min 1 δ,lt_min one_pos hδ,min_le_left _ _⟩
  apply le_iSup_of_le d
  exact EReal.coe_le_coe_iff.mpr (he (min_le_right _ _) d.2.2).symm.le

theorem monotone_integral_limit (R : ℝ) (ha : Weight a) (hJ : Weight J) (hj : Increasing j)
    (hc : Continuous h) (y : E n) :
    Tendsto (fun d : Cut => (energy R a J (trunc j d) h y : EReal)) atBot
      (𝓝 (improper R a J j h y)) :=
  tendsto_atTop_iSup (ι:=OrderDual Cut) fun d e hde =>
    EReal.coe_le_coe_iff.mpr (energy_mono ha hJ hj hc (OrderDual.ofDual e).2.1
      hde (OrderDual.ofDual d).2.2 y)

theorem lower_improper (R : ℝ) (ha : Weight a) (hJ : Weight J) (hj : Increasing j)
    (hc : Continuous h) : LowerSemicontinuous (improper R a J j h) := by
  apply lowerSemicontinuous_iSup
  exact fun d => (EReal.continuous_coe_iff.mpr
    (cont_energy R ha hJ (hj.cont_trunc d.2.1) hc)).lowerSemicontinuous

end CapillaryCM.Center
