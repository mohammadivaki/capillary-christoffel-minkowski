import CapillaryCM.Round.FlatFace

/-! # Lemma 5.1 for all nonobtuse angles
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

open scoped NNReal
variable {M : ℝ≥0} {δ : ℝ} {S : ℕ → Set (E (n+1))} {N : ℕ → E (n+1) → E (n+1)}
    {C : ℕ → Solid (n+1)} {U : ℕ → E n → ℝ} {p : E (n+1)}

theorem support_vanish (hθ : Angle θ) (h : ∀ i, Controlled θ k M δ (S i) (C i) (N i))
    (hK : Tendsto C atTop (𝓝 K)) (he : (K : Set (E (n+1))) = {0}) :
    TendstoUniformlyOn (fun i => capSupport θ (S i) (N i)) 0 atTop (unitCap n θ) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [hK.eventually (ball_mem_nhds _ hε)] with i hi q hq
  obtain ⟨x,hx,rfl⟩ := (model_bijective n hθ).surjOn hq
  obtain ⟨u,hu,hr,_⟩ := (h i).bound
  have hs := hr.supported hθ (h i).surface (fun _ _ => hu.contDiffAt)
  obtain ⟨p,hp,hx'⟩ := K.exists_mem_inner_eq_innerSupportFun (stereo x)
  change p ∈ (K : Set (E (n+1))) at hp
  rw [he,mem_singleton_iff] at hp
  rw [hp,inner_zero_left] at hx'
  have hl := (C i).abs_innerSupportFun_sub_le_dist K (stereo_unit x).le
  rw [← hx',sub_zero,hs.support_eq hx] at hl
  rw [Pi.zero_apply,dist_zero_left,Real.norm_eq_abs,hr.eq hx]
  exact hl.trans_lt (mem_ball.mp hi)

theorem lemma_5_1 (hθ : Nonobtuse θ) (hk : 1 ≤ k) (hkn : k ≤ n) (hδ : 0 < δ)
    (M : ℝ≥0) :
    ∃ b > (0:ℝ), ∀ (Γ : Set (E (n+1))) (K : Solid (n+1)) (ν : E (n+1) → E (n+1)),
      Controlled θ k M δ Γ K ν → b ≤ K.innerSupportFun (vertical n) := by
  have hn := hk.trans hkn
  obtain ⟨c,hc,hl⟩ := mixed_noncollapse hθ hk hkn hδ M
  by_contra! h
  choose S C N hs hb using fun i : ℕ => h (1/((i:ℝ)+1)) (by positivity)
  have hz : Tendsto (fun i => (C i).innerSupportFun (vertical n)) atTop (𝓝 0) := by
    refine squeeze_zero (fun i => ?_) (fun i => (hb i).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa using ConvexBody.inner_le_innerSupportFun (vertical n) ((hs i).zero_mem hn hθ)
  obtain ⟨K,ψ,hψ,hK⟩ := selection hn hθ hs
  have he := flat_singleton hn hθ (fun i => hs (ψ i)) hK (hz.comp hψ.tendsto_atTop)
  have ht := support_vanish hθ.angle (fun i => hs (ψ i)) hK he
  obtain ⟨i,hi⟩ := (Metric.tendstoUniformlyOn_iff.mp ht c hc).exists
  obtain ⟨q,hq,hb⟩ := hl (hs (ψ i))
  have hh := hi q hq
  rw [Pi.zero_apply,dist_zero_left,Real.norm_eq_abs] at hh
  exact hh.not_ge (hb.trans (le_abs_self _))

end CapillaryCM.Round
