import CapillaryCM.Minkowski.Projection

/-! # Convergence of the moment correction
-/
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace CapillaryCM.Minkowski

open CapillaryLp

variable {n k : ℕ} {R : ℝ} {u v w₀ g f : E n → ℝ} {x y : E n}


open CapillaryLp.Wide CapillaryCM.Round
open scoped Matrix.Norms.Elementwise NNReal

variable {θ : ℝ} {Γ Λ : Set (E (n+1))} {K : Solid (n+1)}
    {ν : E (n+1) → E (n+1)} {Φ σ : E (n+1) → ℝ} {φ : E n → ℝ}
    {q : E (n+1)} {z : E n}

variable {a b c d : E n} {Y Z : E n → E (n+1)} {r A B : ℝ}

variable {U V : ℕ → E n → ℝ} {M D : ℝ≥0}

theorem along_approx (hg : ContDiff ℝ 2 g) (ha : ApproxJets 1 g U) :
    Along (disk n 1) U g := by
  intro p hp z hz x _ ht
  have he := ha.eval hg hp hz ht (m:=0) (by simp) (tendsto_const_nhds (x:=(0 : Fin 0 → E n)))
  simpa only [iteratedFDeriv_zero_apply] using he

theorem moment_limit (hg : ContDiff ℝ 2 g) (ha : ApproxJets 1 g U) :
    Tendsto (fun i => moment (U i)) atTop (𝓝 (moment g)) := by
  let μ : Measure (E n) := volume.restrict (disk n 1)
  have he : ∀ᵐ x ∂μ, x ∈ disk n 1 := ae_restrict_mem (disk_compact n 1).measurableSet
  have hl := along_approx hg ha
  obtain ⟨B,hB⟩ := hl.bounded (disk_compact n 1)
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (disk_compact n 1).measure_lt_top.ne
  unfold moment
  apply tendsto_integral_filter_of_dominated_convergence (μ:=μ) (fun _ => B) _ _
    (integrable_const B)
  · filter_upwards [he] with x hx
    exact (hl id tendsto_id (fun _ => x) (fun _ => hx) _ hx tendsto_const_nhds).smul
      tendsto_const_nhds
  · exact Eventually.of_forall fun i => ((ha.smooth i).continuous.smul
      continuous_id).aestronglyMeasurable
  filter_upwards [hB] with i hi
  refine he.mono fun x hx => ?_
  rw [norm_smul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (mem_disk.mp hx)).trans (hi _ hx)

theorem offset_limit (hg : ContDiff ℝ 2 g) (ha : ApproxJets 1 g U) (hz : ZeroMoment g) :
    Tendsto (fun i => offset (U i)) atTop (𝓝 (0:E n)) := by
  have hm := ((liftMoment n).continuous.tendsto _).comp (moment_limit hg ha)
  rwa [(moment_zero hg.continuous).mpr hz,map_zero] at hm

theorem positive_uniform (hg : Continuous g) (hp : Positive 1 g)
    (hu : Along (disk n 1) U g) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ i in atTop, ∀ x ∈ disk n 1, b ≤ U i x := by
  obtain ⟨b,hb,hb'⟩ := compact_positive (disk_compact n 1) hg.continuousOn hp
  refine ⟨b/2,by positivity,?_⟩
  by_contra he
  have h (m : ℕ) : ∃ j ≥ m, ∃ x ∈ disk n 1, U j x < b/2 := by
    by_contra hc
    push Not at hc
    exact he (eventually_atTop.2 ⟨m,hc⟩)
  choose q hq z hz hsmall using h
  obtain ⟨x,hx,p,hp',ht⟩ := (disk_compact n 1).tendsto_subseq hz
  have hl := hu (q ∘ p) ((tendsto_atTop_mono hq tendsto_id).comp hp'.tendsto_atTop)
    _ (fun j => hz (p j)) _ hx ht
  exact (half_lt_self hb).not_ge ((hb' _ hx).trans
    (le_of_tendsto hl (Eventually.of_forall fun i => (hsmall (p i)).le)))

end CapillaryCM.Minkowski
