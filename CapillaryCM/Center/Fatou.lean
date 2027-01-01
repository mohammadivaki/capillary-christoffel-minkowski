import CapillaryCM.Center.Improper

/-! # The nonnegative part of the entropy integral
-/
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace CapillaryCM.Center

open CapillaryLp

variable {n : ℕ} {R δ ε : ℝ} {h f a J : E n → ℝ} {x y z b : E n} {j : ℝ → ℝ}


open scoped ENNReal

/-- Subtracting a fixed tangent extension leaves a nonnegative integrand.
It is continuous for each positive cutoff. -/
def remainder (a J : E n → ℝ) (j : ℝ → ℝ) (h : E n → ℝ)
    (y : E n) (c d : Cut) (x : E n) : ℝ≥0∞ :=
  ENNReal.ofReal ((primitive (trunc j d) (value a h y x) -
    primitive (trunc j c) (value a h y x)) * J x)

theorem remainder_cont (ha : Weight a) (hJ : Weight J) (hj : Increasing j)
    (hc : Continuous h) (y : E n) (c d : Cut) : Continuous (remainder a J j h y c d) :=
  ENNReal.continuous_ofReal.comp ((((cont_primitive (hj.cont_trunc d.2.1)).comp
    (cont_value_at ha hc y)).sub ((cont_primitive (hj.cont_trunc c.2.1)).comp
      (cont_value_at ha hc y))).mul hJ.cont)

theorem energy_decomposition (R : ℝ) (ha : Weight a) (hJ : Weight J) (hj : Increasing j)
    (hc : Continuous h) (y : E n) (c d : Cut) :
    d ≤ c → (energy R a J (trunc j d) h y : EReal) =
    (energy R a J (trunc j c) h y : EReal) +
    ((∫⁻ x in disk n R, remainder a J j h y c d x) : EReal) := by
  intro hdc
  let F (c : ℝ) (x : E n) := primitive (trunc j c) (value a h y x) * J x
  have hi {c : ℝ} (hc' : 0 < c) : IntegrableOn (F c) (disk n R) volume :=
    (((cont_primitive (hj.cont_trunc hc')).comp (cont_value_at ha hc y)).mul
      hJ.cont).continuousOn.integrableOn_compact (disk_compact _ _)
  have hn : 0 ≤ᵐ[volume.restrict (disk n R)] (F d - F c) :=
    Eventually.of_forall fun x => sub_nonneg.mpr (mul_le_mul_of_nonneg_right
      (prim_mono hj d.2.1 hdc c.2.2 _) (hJ.pos _).le)
  have hl := ofReal_integral_eq_lintegral_ofReal ((hi d.2.1).sub (hi c.2.1)) hn
  have hh : (∫⁻ x in disk n R, remainder a J j h y c d x) =
      ENNReal.ofReal (∫ x in disk n R, (F d - F c) x) := by
    rw [hl]
    simp only [remainder,Pi.sub_apply,F,sub_mul]
  rw [hh,EReal.coe_ennreal_ofReal,max_eq_left (integral_nonneg_of_ae hn)]
  simp only [Pi.sub_apply]
  rw [integral_sub (hi d.2.1) (hi c.2.1),← EReal.coe_add]
  change (↑(∫ x in disk n R, F d x) : EReal) =
    (((∫ x in disk n R, F c x) + ((∫ x in disk n R, F d x) - ∫ x in disk n R, F c x) : ℝ) : EReal)
  congr 1
  ring

def lowerCut (c : Cut) (i : ℕ) : Cut :=
  ⟨min c.val (1/((i:ℝ)+1)),lt_min c.2.1 (by positivity),(min_le_left _ _).trans c.2.2⟩

theorem lowerCut_anti (c : Cut) : Antitone (lowerCut c) := by
  intro i l hil
  exact min_le_min le_rfl (one_div_le_one_div_of_le (by positivity : 0 < (i:ℝ)+1)
    (by exact_mod_cast Nat.add_le_add_right hil 1))

theorem lowerCut_limit (c : Cut) : Tendsto (lowerCut c) atTop atBot := by
  refine tendsto_atBot.mpr (fun d => ?_)
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually
    (gt_mem_nhds d.2.1)] with i hi
  exact (min_le_right c.val _).trans (le_of_lt hi)

theorem ennreal_liminf (F : ℕ → ℝ≥0∞) :
    (↑(liminf F atTop) : EReal) = liminf (fun i => (F i : EReal)) atTop := by
  have hm : Monotone ((↑) : ℝ≥0∞ → EReal) :=
    fun _ _ h => EReal.coe_ennreal_le_coe_ennreal_iff.mpr h
  exact hm.map_liminf_of_continuousAt F (EReal.tendsto_coe_ennreal.mpr tendsto_id)

end CapillaryCM.Center
