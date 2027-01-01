import CapillaryLp.FullRank

/-! # Convergence of directional difference quotients
-/
noncomputable section

open Set Metric Filter Topology Matrix
open scoped RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryCM.FRT

open CapillaryLp CapillaryLp.RankEquation

variable {n k : ℕ} {R A C r : ℝ} {a b c x y : E n} {u v f ψ : E n → ℝ}

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

def quotient (g : E n → F) (a : E n) (t : ℝ) (x : E n) : F :=
  t⁻¹ • (g (x + t • a) - g x)

abbrev through (x : E n) := (𝓝[>] (0:ℝ)) ×ˢ 𝓝 x

theorem shift_tendsto (x a : E n) :
    Tendsto (fun p : ℝ × E n => p.2 + p.1 • a) (through x) (𝓝 x) := by
  have ht : Tendsto Prod.fst (through x) (𝓝 (0:ℝ)) :=
    tendsto_fst.mono_right nhdsWithin_le_nhds
  simpa only [zero_smul,add_zero] using
    (show Tendsto Prod.snd (through x) (𝓝 x) from tendsto_snd).add
      (ht.smul (tendsto_const_nhds (x:=a)))

theorem quotient_limit {g : E n → F} (hg : ContDiffAt ℝ 1 g x) (ha : ‖a‖ = 1) :
    Tendsto (fun p : ℝ × E n => quotient g a p.1 p.2)
      (through x) (𝓝 (fderiv ℝ g x a)) := by
  have hd := hg.hasStrictFDerivAt (hg.differentiableAt one_ne_zero).hasFDerivAt one_ne_zero
  have hp := (shift_tendsto x a).prodMk_nhds
    (show Tendsto Prod.snd (through x) (𝓝 x) from tendsto_snd)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have ht : ∀ᶠ p in through x, 0 < p.1 := tendsto_fst.eventually self_mem_nhdsWithin
  filter_upwards [ht,hp.eventually (hd.isLittleO.def (half_pos hε))] with p ht he
  rw [add_sub_cancel_left,map_smul,norm_smul,ha,mul_one,Real.norm_of_nonneg ht.le] at he
  rw [dist_eq_norm,quotient,← inv_smul_smul₀ ht.ne' (fderiv ℝ g x a),← smul_sub,
    norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr ht.le),inv_mul_lt_iff₀ ht,mul_comm]
  exact he.trans_lt (mul_lt_mul_of_pos_right (half_lt_self hε) ht)

theorem compact_eventually {K : Set (E n)} (hK : IsCompact K) {P : ℝ → E n → Prop}
    (h : ∀ y ∈ K, ∀ᶠ p in through y, P p.1 p.2) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ y ∈ K, P t y := by
  have he : ∀ᶠ t in 𝓝 (0:ℝ), ∀ y ∈ K, 0 < t → P t y := by
    refine hK.eventually_forall_of_forall_eventually ?_
    intro y hy
    have hh := h y hy
    rw [through,← nhdsWithin_univ y,← nhdsWithin_prod_eq,eventually_nhdsWithin_iff] at hh
    exact hh.mono fun _ hz ht => hz ⟨ht,mem_univ _⟩
  filter_upwards [he.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t he ht y hy
  exact he y hy ht

end CapillaryCM.FRT
