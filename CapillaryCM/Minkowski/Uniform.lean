import CapillaryCM.Minkowski.Jets

/-! # Uniform bounds for the approximating data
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

def ToOrderTwo (U : ℕ → E n → ℝ) (g : E n → ℝ) : Prop :=
  ∀ {p : ℕ → ℕ}, Tendsto p atTop atTop → ∀ {Z : ℕ → E n}, (∀ i, Z i ∈ disk n 1) →
    ∀ {x : E n}, x ∈ disk n 1 → Tendsto Z atTop (𝓝 x) → AtPoint Z x (U ∘ p) g

theorem ToOrderTwo.along (h : ToOrderTwo U g) : Along (disk n 1) U g :=
  fun _ hp _ hz _ hx ht => (h hp hz hx ht).val

theorem ToOrderTwo.bound (h : ToOrderTwo U g) :
    ∃ B : ℝ≥0, ∀ᶠ i in atTop, DiskSpace.JetBound 1 B (U i) := by
  let S := disk n 1
  have hc := disk_compact n 1
  have h₁ : Along (S ×ˢ S) (fun i z => fderiv ℝ (U i) z.1 z.2)
      (fun z => fderiv ℝ g z.1 z.2) :=
    fun p hp Z hz x hx ht => (h hp (fun i => (hz i).1) hx.1 ht.fst_nhds).first ht.snd_nhds
  have h₂ : Along (S ×ˢ S ×ˢ S) (fun i z => D2 (U i) z.1 z.2.1 z.2.2)
      (fun z => D2 g z.1 z.2.1 z.2.2) :=
    fun p hp Z hz x hx ht => (h hp (fun i => (hz i).1) hx.1 ht.fst_nhds).second ht.snd_nhds.fst_nhds ht.snd_nhds.snd_nhds
  obtain ⟨A,hA⟩ := h.along.bounded hc
  obtain ⟨B,hB⟩ := h₁.bounded (hc.prod hc)
  obtain ⟨C,hC⟩ := h₂.bounded (hc.prod (hc.prod hc))
  let D := max 0 (max A (max B C))
  have hd : 0 ≤ D := le_max_left _ _
  refine ⟨⟨D,hd⟩,?_⟩
  filter_upwards [hA,hB,hC] with i hi hj hk
  refine ⟨fun x hx => (hi _ hx).trans ((le_max_left _ _).trans (le_max_right _ _)),
    fun x hx => ContinuousLinearMap.opNorm_le_of_unit_norm hd fun a ha => ?_,
    fun x hx => ContinuousLinearMap.opNorm_le_of_unit_norm hd fun a ha =>
      ContinuousLinearMap.opNorm_le_of_unit_norm hd fun b hb => ?_⟩
  · exact (hj (x,a) ⟨hx,mem_disk.mpr ha.le⟩).trans
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  exact (hk (x,a,b) ⟨hx,mem_disk.mpr ha.le,mem_disk.mpr hb.le⟩).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))

theorem toOrderTwo_of_approx (hg : ContDiff ℝ 2 g) (ha : ApproxJets 1 g U) :
    ToOrderTwo U g := by
  intro p hp Z hz x hx ht
  refine ⟨fun i => ((ha.smooth (p i)).of_le (by simp : (2:WithTop ℕ∞) ≤ ∞)).contDiffAt,
    hg.contDiffAt,along_approx hg ha _ hp _ hz _ hx ht,?_,?_⟩
  · intro P a hP
    have hu : Tendsto (fun i => fun _ : Fin 1 => P i) atTop (𝓝 (fun _ => a)) :=
      tendsto_pi_nhds.mpr fun _ => hP
    simpa only [iteratedFDeriv_one_apply,Function.comp_apply] using ha.eval hg hp hz ht (m:=1) (by simp) hu
  intro P Q a b hP hQ
  have hu : Tendsto (fun i => ![P i,Q i]) atTop (𝓝 ![a,b]) := by
    refine tendsto_pi_nhds.mpr fun j => ?_
    fin_cases j
    · exact hP
    exact hQ
  have he := ha.eval hg hp hz ht (m:=2) (by simp) hu
  simp only [iteratedFDeriv_two_apply] at he
  exact he

end CapillaryCM.Minkowski
