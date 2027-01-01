import CapillaryCM.Closed
import CapillaryCM.Round.Estimates

/-! # The lower bound along the homotopy
-/
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace CapillaryCM

open CapillaryLp

variable {n k : ℕ} {R : ℝ} {u v w₀ g f : E n → ℝ} {x y : E n}


open CapillaryLp.Wide
open scoped Matrix.Norms.Elementwise

variable {θ : ℝ} {Γ Λ : Set (E (n+1))} {K : Solid (n+1)}
    {ν : E (n+1) → E (n+1)} {Φ σ : E (n+1) → ℝ} {φ : E n → ℝ}
    {q : E (n+1)} {z : E n}

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    {S : Set Y} {P : Y → E n → ℝ} {U : ℕ → E n → ℝ}

theorem Converges.supports (h : Converges R U u) :
    TendstoUniformlyOn (fun i => support (U i)) (support u) atTop (disk n R) := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp h.value ε hε] with i hi x hx
  have hh := hi x hx
  rw [Real.dist_eq] at hh
  rw [Real.dist_eq,support,support,← sub_div,abs_div,abs_of_pos (w_pos x)]
  exact (div_le_self (abs_nonneg _) (one_le_w x)).trans_lt hh

/-- Uniform positivity of the normalized supports along the homotopy,
as noted in the introduction. Apply the closedness argument first. -/
theorem Path.support_lower (h : Path R k S P) (hR : 0 < R) (hk : 1 ≤ k) (hkn : k ≤ n) :
    ∃ c : ℝ, 0 < c ∧ ∀ t ∈ S, ∀ u, Normalized R k (P t) u →
      ∀ x ∈ disk n R, c ≤ support u x := by
  by_contra! hsmall
  let ε (i : ℕ) := 1 / ((i:ℝ) + 1)
  have hε : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose t ht U hU y hy hv using fun i => hsmall (ε i) (by unfold ε; positivity)
  obtain ⟨a,ha,ψ,hψ,hp⟩ := h.compact.tendsto_subseq ht
  obtain ⟨w,u,hw,hu,hl,_⟩ := h.closed_support (U:=U ∘ ψ) hR hk hkn (fun i => ht (ψ i)) ha hp
    (fun i => hU (ψ i))
  obtain ⟨x,hx,hm⟩ := (disk_compact n R).exists_isMinOn ⟨0,zero_mem_disk n hR.le⟩
    (support_cont hu.cap.reg)
  have hpos := support_pos (hu.pos (hk.trans hkn) hR) x hx
  have he := (hε.comp (hψ.comp hw).tendsto_atTop).eventually (gt_mem_nhds (half_pos hpos))
  obtain ⟨i,hi,hi'⟩ := (he.and (Metric.tendstoUniformlyOn_iff.mp hl.supports _ (half_pos hpos))).exists
  have hb := hi' _ (hy (ψ (w i)))
  rw [Real.dist_eq] at hb
  have hh := (hv (ψ (w i))).trans hi
  have ha' : support u x ≤ support u (y (ψ (w i))) := hm (hy _)
  simp only [Function.comp_apply] at hb
  linarith only [ha',hh,(abs_lt.mp hb).2]

/-- The estimate concerns solutions with zero horizontal moments.
The functions prescribed on the cap need only agree with the chart data
on the disk. -/
theorem Path.support_lower_on_cap (h : Path (Real.tan θ) k S P)
    (hθ : Acute θ) (hk : 1 ≤ k) (hkn : k ≤ n) :
    ∃ c : ℝ, 0 < c ∧ ∀ t ∈ S, ∀ {Φ : E (n+1) → ℝ},
      EqOn (P t) (Wide.pull θ Φ) (disk n (Real.tan θ)) →
      ∀ {Γ K ν}, CapillarySurface θ Γ K ν → Prescribed θ k Φ Γ ν →
      BalancedOnCap θ (capSupport θ Γ ν) →
      ∀ q ∈ unitCap n θ, c ≤ capSupport θ Γ ν q := by
  obtain ⟨c,hc,hb⟩ := h.support_lower hθ.tan_pos hk hkn
  refine ⟨c,hc,fun t ht Φ hΦ Γ K ν hs he hm q hq => ?_⟩
  have hh := (Round.solvesOnCap_iff (of_acute hθ) hkn).mpr ⟨hs,he⟩
  obtain ⟨u,hu,hr,_⟩ := hh.chart (hk.trans hkn) hθ hkn hΦ
  obtain ⟨x,hx,rfl⟩ := (zeta_bijective n hθ).surjOn hq
  rw [hr.eq hx]
  exact hb t ht u ⟨hu,hr.steiner hθ hu.cap.reg hm⟩ x hx

end CapillaryCM
