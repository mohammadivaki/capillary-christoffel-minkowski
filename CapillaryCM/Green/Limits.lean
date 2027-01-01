import CapillaryCM.Green.Rim
import TauCeti.Analysis.Calculus.BumpFunction.DerivativeApproximation

/-! # Passage to the limit on the ball and its boundary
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
open scoped Matrix.Norms.Elementwise

variable {H P D G : Mat n}

section Compact

variable {X : Type*} [MetricSpace X] {S : Set X} {F : ℕ → X → ℝ} {h : X → ℝ}

def Along (S : Set X) (F : ℕ → X → ℝ) (h : X → ℝ) : Prop :=
  ∀ (p : ℕ → ℕ), Tendsto p atTop atTop → ∀ (z : ℕ → X), (∀ i, z i ∈ S) →
    ∀ x ∈ S, Tendsto z atTop (𝓝 x) → Tendsto (fun i => F (p i) (z i)) atTop (𝓝 (h x))

theorem Along.bounded (hh : Along S F h) (hs : IsCompact S) :
    ∃ B : ℝ, ∀ᶠ j in atTop, ∀ z ∈ S, ‖F j z‖ ≤ B := by
  by_contra hn
  have he (m : ℕ) : ∃ j ≥ m, ∃ z ∈ S, (m:ℝ) < ‖F j z‖ := by
    by_contra hc
    push Not at hc
    exact hn ⟨m,eventually_atTop.2 ⟨m,hc⟩⟩
  choose p hp z hz hlarge using he
  obtain ⟨x,hx,φ,hφ,ht⟩ := hs.tendsto_subseq hz
  have hm := hh (p ∘ φ) ((tendsto_atTop_mono hp tendsto_id).comp hφ.tendsto_atTop)
    _ (fun j => hz (φ j)) _ hx ht
  have ht' := tendsto_natCast_atTop_atTop (R:=ℝ) |>.comp hφ.tendsto_atTop
  obtain ⟨i,hi,hi'⟩ := ((ht'.eventually (eventually_ge_atTop (‖h x‖+1))).and
    (hm.norm.eventually (gt_mem_nhds (lt_add_one _)))).exists
  exact hi'.not_ge (le_trans hi (hlarge (φ i)).le)

theorem Along.integral [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    (hh : Along S F h) (hs : IsCompact S) (hm : ∀ i, AEStronglyMeasurable (F i) μ)
    (ht : ∀ᵐ x ∂μ, x ∈ S) :
    Tendsto (fun i => ∫ x, F i x ∂μ) atTop (𝓝 (∫ x, h x ∂μ)) := by
  obtain ⟨B,hB⟩ := hh.bounded hs
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => B) (Eventually.of_forall hm)
    _ (integrable_const B)
  · filter_upwards [ht] with x hx
    exact hh id tendsto_id (fun _ => x) (fun _ => hx) _ hx tendsto_const_nhds
  filter_upwards [hB] with i hi
  exact ht.mono fun x hx => hi x hx

end Compact

variable {G₀ : ℕ → E n → ℝ}

structure ApproxJets (R : ℝ) (g : E n → ℝ) (G₀ : ℕ → E n → ℝ) : Prop where
  smooth : ∀ i, ContDiff ℝ ∞ (G₀ i)
  approx : ∀ j : ℕ, (j:ℕ∞) ≤ 2 →
    TendstoUniformlyOn (fun i => iteratedFDeriv ℝ j (G₀ i))
      (iteratedFDeriv ℝ j g) atTop (disk n R)

theorem approximate (R : ℝ) (hg : ContDiff ℝ 2 g) : ∃ G₀, ApproxJets R g G₀ := by
  obtain ⟨G₀,_,_,_,hc,ha⟩ :=
    ContDiffOn.exists_contDiff_hasCompactSupport_tendstoUniformlyOn_iteratedFDeriv (N:=2)
      hg.contDiffOn isOpen_univ (disk_compact n R) (subset_univ _)
  exact ⟨G₀,fun i => (hc i).1,ha⟩

theorem ApproxJets.eval (ha : ApproxJets R g G₀) (hg : ContDiff ℝ 2 g)
    {p : ℕ → ℕ} (hp : Tendsto p atTop atTop) {z : ℕ → E n}
    (hz : ∀ i, z i ∈ disk n R) (ht : Tendsto z atTop (𝓝 x))
    {m : ℕ} (hm : (m:ℕ∞) ≤ 2) {b : ℕ → Fin m → E n} {a : Fin m → E n}
    (hb : Tendsto b atTop (𝓝 a)) :
    Tendsto (fun i => iteratedFDeriv ℝ m (G₀ (p i)) (z i) (b i)) atTop
      (𝓝 (iteratedFDeriv ℝ m g x a)) := by
  have hh : TendstoUniformlyOn (fun i => iteratedFDeriv ℝ m (G₀ (p i)))
      (iteratedFDeriv ℝ m g) atTop (disk n R) :=
    fun s hs => hp.eventually (ha.approx m hm s hs)
  have hc := (hg.continuous_iteratedFDeriv (show (m:WithTop ℕ∞) ≤ 2 by exact_mod_cast hm))
  have hl := hh.tendsto_comp hc.continuousWithinAt
    (tendsto_nhdsWithin_iff.mpr ⟨ht,Eventually.of_forall hz⟩)
  have hv : Continuous (fun q : (E n [×m]→L[ℝ] ℝ) × (Fin m → E n) => q.1 q.2) := by
    fun_prop
  exact (hv.tendsto _).comp (hl.prodMk_nhds hb)

end CapillaryCM.Round
