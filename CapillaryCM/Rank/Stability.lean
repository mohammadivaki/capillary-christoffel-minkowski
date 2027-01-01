import CapillaryCM.Rank.Quotient

/-! # Touching a limit from below
-/
noncomputable section

open Set Metric Filter Topology Matrix
open scoped RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryCM.FRT

open CapillaryLp CapillaryLp.RankEquation

variable {n k : ℕ} {R A C r : ℝ} {a b c x y : E n} {u v f ψ : E n → ℝ}

/-- A strict minimum persists under locally uniform convergence. -/
theorem contact_near {U : ℝ → E n → ℝ} {P : ℝ → E n → Prop}
    (hU : ∀ᶠ y in 𝓝 x, Tendsto (fun p : ℝ × E n => U p.1 p.2) (through y) (𝓝 (u y)))
    (hs : ∀ᶠ y in 𝓝 x, y ≠ x → u x < u y)
    (hp : ∀ᶠ p in through x, ContinuousAt (U p.1) p.2 ∧ P p.1 p.2) :
    ∃ t y, P t y ∧ IsLocalMin (U t) y := by
  obtain ⟨A,hA,B,hB,h⟩ := eventually_prod_iff.mp hp
  obtain ⟨r,hr,hK⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp ((hU.and hs).and hB)
  have he : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ y ∈ sphere x r, U t x < U t y := by
    refine compact_eventually (isCompact_sphere _ _) ?_
    intro y hy
    obtain ⟨⟨hl,hm⟩,_⟩ := hK (sphere_subset_closedBall hy)
    have ht : Tendsto (fun p : ℝ × E n => (p.1,x)) (through y) (through x) :=
      tendsto_fst.prodMk tendsto_const_nhds
    exact (hU.self_of_nhds.comp ht).eventually_lt hl (hm (ne_of_mem_sphere hy hr.ne'))
  obtain ⟨t,ht,he⟩ := (hA.and he).exists
  have hc : ContinuousOn (U t) (closedBall x r) :=
    fun _ hy => (h ht (hK hy).2).1.continuousWithinAt
  have hx : x ∈ closedBall x r := mem_closedBall_self hr.le
  obtain ⟨y,hy,hm⟩ := (isCompact_closedBall _ _).exists_isMinOn ⟨x,hx⟩ hc
  have hy' : y ∈ ball x r :=
    lt_of_le_of_ne (mem_closedBall.mp hy) fun h => (he y h).not_ge (hm hx)
  exact ⟨t,y,(h ht (hK hy).2).2,hm.isLocalMin (closedBall_mem_nhds_of_mem hy')⟩

end CapillaryCM.FRT
