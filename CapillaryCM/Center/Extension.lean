import CapillaryCM.Center.Fatou

/-! # Extension of the integral to the closed base
-/
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace CapillaryCM.Center

open CapillaryLp

variable {n : ℕ} {R δ ε : ℝ} {h f a J : E n → ℝ} {x y z b : E n} {j : ℝ → ℝ}


open scoped ENNReal

def excess (a J : E n → ℝ) (j : ℝ → ℝ) (h : E n → ℝ)
    (y : E n) (c : Cut) (x : E n) : ℝ≥0∞ :=
  ⨆ d : Cut, remainder a J j h y c d x

theorem remainder_anti (hJ : Weight J) (hj : Increasing j) (h a : E n → ℝ)
    (y : E n) (c : Cut) (x : E n) :
    Antitone (fun d => remainder a J j h y c d x) := by
  intro d e hde
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
    (sub_le_sub (prim_mono hj d.2.1 hde e.2.2 _) le_rfl) (hJ.pos x).le)

theorem excess_eq (hJ : Weight J) (hj : Increasing j) (h a : E n → ℝ)
    (y : E n) (c : Cut) (x : E n) :
    excess a J j h y c x = ⨆ i : ℕ, remainder a J j h y c (lowerCut c i) x := by
  refine le_antisymm (iSup_le (fun d => ?_)) (iSup_le (fun i => le_iSup_of_le
    (lowerCut c i) le_rfl))
  obtain ⟨i,hi⟩ := ((lowerCut_limit c).eventually (eventually_le_atBot d)).exists
  exact le_iSup_of_le i (remainder_anti hJ hj h a y c x hi)

theorem excess_measurable (ha : Weight a) (hJ : Weight J) (hj : Increasing j)
    (hc : Continuous h) (y : E n) (c : Cut) : Measurable (excess a J j h y c) := by
  rw [funext (excess_eq hJ hj h a y c)]
  exact Measurable.iSup fun _ => (remainder_cont ha hJ hj hc _ _ _).measurable

theorem real_add_tends {ι : Type*} {l : Filter ι} {f : ι → ℝ} {g : ι → ℝ≥0∞}
    {a : ℝ} {c : ℝ≥0∞} (hf : Tendsto f l (𝓝 a)) (hg : Tendsto g l (𝓝 c)) :
    Tendsto (fun i => (f i : EReal) + (g i : EReal)) l (𝓝 ((a:EReal) + (c:EReal))) := by
  have hc : ContinuousAt (fun p : EReal × EReal => p.1 + p.2) ((a:EReal),(c:EReal)) :=
    EReal.continuousAt_add (.inl (EReal.coe_ne_top _)) (.inl (EReal.coe_ne_bot _))
  exact hc.tendsto.comp ((EReal.tendsto_coe.mpr hf).prodMk_nhds (EReal.tendsto_coe_ennreal.mpr hg))

/-- The extension is an integral, possibly infinite. We subtract the
continuous integrand at c before applying monotone convergence. -/
theorem improper_decomposition (R : ℝ) (ha : Weight a) (hJ : Weight J) (hj : Increasing j)
    (hc : Continuous h) (y : E n) (c : Cut) :
    improper R a J j h y = (energy R a J (trunc j c) h y : EReal) +
      (↑(∫⁻ x in disk n R, excess a J j h y c x) : EReal) := by
  let G (i : ℕ) := remainder a J j h y c (lowerCut c i)
  have hm (x : E n) : Monotone (fun i => G i x) :=
    fun _ _ hle => remainder_anti hJ hj h a y c x (lowerCut_anti c hle)
  have ht (x : E n) : Tendsto (fun i => G i x) atTop (𝓝 (excess a J j h y c x)) := by
    rw [excess_eq hJ hj]
    exact tendsto_atTop_iSup (hm x)
  have hl := lintegral_tendsto_of_tendsto_of_monotone
    (μ:=volume.restrict (disk n R)) (f:=G) (F:=excess a J j h y c)
    (fun i => (remainder_cont ha hJ hj hc y c (lowerCut c i)).aemeasurable)
    (Eventually.of_forall hm) (Eventually.of_forall ht)
  apply tendsto_nhds_unique ((monotone_integral_limit R ha hJ hj hc y).comp (lowerCut_limit c))
  refine (real_add_tends (tendsto_const_nhds (x:=energy R a J (trunc j c) h y)) hl).congr
    (fun i => ?_)
  exact (energy_decomposition R ha hJ hj hc y c (lowerCut c i)
    (min_le_left c.val (1/((i:ℝ)+1)))).symm

theorem excess_liminf (hj : Increasing j) (c : Cut) (J : E n → ℝ)
    {H : ℕ → E n → ℝ} {Y : ℕ → E n}
    (hv : Tendsto (fun i => value a (H i) (Y i) x) atTop (𝓝 (value a h y x))) :
    excess a J j h y c x ≤ liminf (fun i => excess a J j (H i) (Y i) c x) atTop := by
  refine iSup_le (fun d => ?_)
  have ht : Tendsto (fun i => remainder a J j (H i) (Y i) c d x) atTop
      (𝓝 (remainder a J j h y c d x)) := by
    have hl := (((cont_primitive (hj.cont_trunc d.2.1)).tendsto _).comp hv).sub
      (((cont_primitive (hj.cont_trunc c.2.1)).tendsto _).comp hv)
    exact (ENNReal.continuous_ofReal.tendsto _).comp (hl.mul_const (J x))
  rw [← ht.liminf_eq]
  exact liminf_le_liminf (Eventually.of_forall fun _ => le_iSup_of_le d le_rfl)

end CapillaryCM.Center
