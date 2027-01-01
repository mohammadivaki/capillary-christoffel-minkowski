import CapillaryCM.Green.Limits

/-! # Passage to a twice continuously differentiable Newton tensor potential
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

variable {G₀ : ℕ → E n → ℝ} {p : ℕ → ℕ} {Z₀ : ℕ → E n}

theorem ApproxJets.tensor (ha : ApproxJets R g G₀) (hg : ContDiff ℝ 2 g)
    (hp : Tendsto p atTop atTop) (hz : ∀ i, Z₀ i ∈ disk n R) (ht : Tendsto Z₀ atTop (𝓝 x)) :
    Tendsto (fun i => tensorMat (G₀ (p i)) (Z₀ i)) atTop (𝓝 (tensorMat g x)) := by
  have h₀ := ha.eval hg hp hz ht (m:=0) (by simp) (tendsto_const_nhds (x:=(0 : Fin 0 → E n)))
  have hb : Tendsto (fun i => fun _ : Fin 1 => Z₀ i) atTop (𝓝 (fun _ => x)) :=
    tendsto_pi_nhds.mpr fun _ => ht
  have h₁ := ha.eval hg hp hz ht (m:=1) (by simp) hb
  simp only [iteratedFDeriv_zero_apply,iteratedFDeriv_one_apply] at h₀ h₁
  have h₂ : Tendsto (fun i => Hess (G₀ (p i)) (Z₀ i)) atTop (𝓝 (Hess g x)) := by
    refine tendsto_pi_nhds.mpr fun j => tendsto_pi_nhds.mpr fun l => ?_
    have he := ha.eval hg hp hz ht (m:=2) (by simp) (tendsto_const_nhds (x:=![e j,e l]))
    simp only [iteratedFDeriv_two_apply] at he
    exact he
  have hs := ((scale_smooth n).continuous.tendsto x).comp ht
  exact ((hs.inv₀ (scale_pos x).ne').smul h₂).add
    ((h₀.sub h₁).smul (tendsto_const_nhds (x:=(1:Mat n))))

set_option maxHeartbeats 600000 in
theorem tendsto_newton (hn : 0 < n) (k : ℕ) {A B : ℕ → Mat n}
    (hA : Tendsto A atTop (𝓝 H)) (hB : Tendsto B atTop (𝓝 P)) :
    Tendsto (fun i => newton k (A i) (B i)) atTop (𝓝 (newton k H P)) := by
  have hc : Continuous (fun q : Mat n × Mat n => newton k q.1 q.2) :=
    continuousOn_univ.mp (DiskSpace.slot_cont (A:=Prod.fst) (B:=fun _ => 1) (C:=Prod.snd)
      hn k continuous_fst.continuousOn continuousOn_const
      continuous_snd.continuousOn)
  have ht := (hc.tendsto (H,P)).comp (hA.prodMk_nhds hB)
  simpa only [Function.comp_def] using! ht

theorem ApproxJets.inside (ha : ApproxJets R g G₀) (hg : ContDiff ℝ 2 g) (hn : 0 < n)
    (k : ℕ) (hu : C2 R u) (hv : C2 R v) :
    Along (disk n R) (fun i => interiorTerm k (G₀ i) u v) (interiorTerm k g u v) := by
  intro p hp z hz x hx ht
  have hT := ha.tensor hg hp hz ht
  have hU := tendsto_newton hn k hT ((tensorMat_cont (hu x hx)).tendsto.comp ht)
  have hV := tendsto_newton hn k hT ((tensorMat_cont (hv x hx)).tendsto.comp ht)
  have ha' := ((hu x hx).continuousAt.tendsto.comp ht).mul hV
  have hb' := ((hv x hx).continuousAt.tendsto.comp ht).mul hU
  exact ((((scale_smooth n).continuous.tendsto x).comp ht).pow (n+1)).mul (hb'.sub ha')

theorem ApproxJets.rim (ha : ApproxJets R g G₀) (hg : ContDiff ℝ 2 g) (hn : 0 < n)
    (hR : 0 < R) (k : ℕ) (hu : C2 R u) (hv : C2 R v) :
    Along univ (fun i => rimTerm R k (G₀ i) u v) (rimTerm R k g u v) := by
  intro p hp z _ a _ ht
  let x := R • (a:E n)
  have hx : x ∈ disk n R := mem_disk.mpr (sphere_mul hR).le
  have ht' : Tendsto (fun i => R • (z i : E n)) atTop (𝓝 x) :=
    tendsto_const_nhds.smul ((continuous_subtypeVal.tendsto a).comp ht)
  have hT := ha.tensor hg hp (fun i => mem_disk.mpr (sphere_mul (a:=z i) hR).le) ht'
  have hc : Continuous (fun p : E n × E n => outer p.1 p.2) := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    simp only [outer,vecMulVec_apply]
    fun_prop
  have hY := ((current_reg (hu _ hx) (hv _ hx)).continuousAt.tendsto.comp ht')
  have ho := (hc.tendsto _).comp (((continuous_subtypeVal.tendsto a).comp ht).prodMk_nhds hY)
  simp only [rimTerm,flux_inner]
  exact ((((scale_smooth n).continuous.tendsto x).comp ht').pow n).mul (tendsto_newton hn k hT ho)

end CapillaryCM.Round
