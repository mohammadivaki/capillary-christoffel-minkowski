import CapillaryLp.Radii
import CapillaryLp.BarrierChoice

/-! # Lemma 4.9. The trace bound, independent of translations

At exponent one the prescribed root is independent of the solution.
The same constants work for compact parameter sets, including the graph
of the curve of centers in Theorem 5.3.
-/
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace CapillaryCM

open CapillaryLp

variable {n k : ℕ} {R : ℝ} {u v w₀ g f : E n → ℝ} {x y : E n}

open CapillaryLp.TraceEstimate
open scoped Matrix.Norms.Elementwise

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {S : Set Y}
    {Φ : Y → E n → ℝ} {a : Y}

structure Family (R : ℝ) (S : Set Y) (Φ : Y → E n → ℝ) : Prop where
  compact : IsCompact S
  reg : ∀ t ∈ S, ∀ x ∈ disk n R, ContDiffAt ℝ 2 (Function.uncurry Φ) (t,x)
  pos : ∀ t ∈ S, Positive R (Φ t)

theorem Family.uniform (h : Family R S Φ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ t ∈ S, Between R c C (Φ t) := by
  let V := S ×ˢ disk n R
  have hc : ContinuousOn (Function.uncurry Φ) V :=
    fun z hz => (h.reg _ hz.1 _ hz.2).continuousAt.continuousWithinAt
  have hv := h.compact.prod (disk_compact n R)
  obtain ⟨c,hc',hl⟩ := compact_positive hv hc (fun z hz => h.pos _ hz.1 _ hz.2)
  obtain ⟨C,hC⟩ := hv.bddAbove_image hc
  exact ⟨c,max 1 C,hc',zero_lt_one.trans_le (le_max_left _ _),
    fun t ht x hx => ⟨hl (t,x) ⟨ht,hx⟩,(hC ⟨(t,x),⟨ht,hx⟩,rfl⟩).trans (le_max_right _ _)⟩⟩

set_option maxHeartbeats 1000000 in
theorem Family.root_bounds (h : Family R S Φ) (hn : 1 ≤ n) (k : ℕ) :
    ∃ b B D : ℝ, 0 < b ∧ 0 ≤ B ∧ 0 ≤ D ∧
      ∀ t ∈ S, ∀ x ∈ disk n R, let F := datumRoot k (Φ t)
      ContDiffAt ℝ 2 F x ∧ F x ≤ b ∧ fderiv ℝ F x (mu R x) ≤ B ∧
      -(n * D) ≤ laplace F x := by
  let V := S ×ˢ disk n R
  let G (t : Y) := datumRoot k (Φ t)
  have hv : IsCompact V := h.compact.prod (disk_compact n R)
  have hc : ∀ z ∈ V, ContDiffAt ℝ 2 (Function.uncurry G) z :=
    fun z hz => (h.reg _ hz.1 _ hz.2).rpow_const_of_ne (h.pos _ hz.1 _ hz.2).ne'
  have hg : ContinuousOn (Function.uncurry G) V :=
    fun z hz => (hc z hz).continuousAt.continuousWithinAt
  have hd : ContinuousOn (fun z : Y × E n => fderiv ℝ (G z.1) z.2) V :=
    fun z hz => (cd_partial (F:=G) (y₀:=z.1) (x:=z.2) (hc z hz)).continuousAt.continuousWithinAt
  have hμ : ContinuousOn (fun z : Y × E n => mu R z.2) V :=
    ((continuous_iff_continuousAt.mpr fun x => (mu_diff R x).continuousAt).comp
      continuous_snd).continuousOn
  obtain ⟨A,hA⟩ := hv.bddAbove_image hg
  obtain ⟨B,hB⟩ := hv.bddAbove_image (hd.clm_apply hμ)
  obtain ⟨D,hD,hl⟩ := laplace_family (F:=G) hn hv hc
  refine ⟨max 1 A,max 0 B,D,zero_lt_one.trans_le (le_max_left _ _),le_max_left _ _,hD,?_⟩
  intro t ht x hx
  have hm : (t,x) ∈ V := ⟨ht,hx⟩
  change ContDiffAt ℝ 2 (G t) x ∧ G t x ≤ max 1 A ∧
    fderiv ℝ (G t) x (mu R x) ≤ max 0 B ∧ -(n*D) ≤ laplace (G t) x
  refine ⟨family_slice (F:=G) (y₀:=t) (x:=x) (hc (t,x) hm),le_max_of_le_right ?_,
    le_max_of_le_right ?_,hl (t,x) hm⟩
  · exact hA ⟨(t,x),hm,rfl⟩
  · exact hB ⟨(t,x),hm,rfl⟩

set_option maxHeartbeats 600000 in
theorem Family.max_trace (h : Family R S Φ) (hR : 0 < R) (hk : 2 ≤ k) (hkn : k ≤ n) :
    ∃ C : ℝ, ∀ t ∈ S, ∀ u, Cap R u → C4 R u → EqOn (sigma k u) (Φ t) (disk n R) →
      ∀ x ∈ disk n R, IsMaxOn (sigma 1 u) (disk n R) x → sigma 1 u x ≤ C := by
  have hk' : 1 ≤ k := by omega
  have hn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hk₀ : (0:ℝ) < k := by exact_mod_cast hk'
  obtain ⟨c₁,_,h₁,_,h₁'⟩ := h.uniform
  obtain ⟨b,B,D,hb,hB,hD,hdata⟩ := h.root_bounds (hk'.trans hkn) k
  let c₂ := k * b ^ (k-1)
  let c₃ := (n:ℝ)^2 * c₂ ^ ((k:ℝ) / ((k-1:ℕ):ℝ))
  have h₂ : 0 < c₂ := by unfold c₂; positivity
  have h₃ : 0 < c₃ := by unfold c₃; positivity
  let K := R⁻¹ * (((n:ℝ)+1) * b) + B
  have hK : 0 ≤ K := by unfold K; positivity
  let c := (n.choose k:ℝ) ^ (1 / (k:ℝ))
  have hc : 0 < c := Real.rpow_pos_of_pos (by exact_mod_cast Nat.choose_pos hkn) _
  obtain ⟨ε,hε,hlow⟩ := conormal_lower hk h₁ h₂ h₃ (inv_pos.mpr hR) hc hK
  refine ⟨max ((n*b + n*D)/c) (K/(R⁻¹ * ε)),?_⟩
  intro t ht u hu hd heq x hx hm
  let F := datumRoot k (Φ t)
  have hf : Positive R F := fun _ hy => Real.rpow_pos_of_pos (h.pos _ ht _ hy) _
  have he (y) (hy : y ∈ disk n R) : F y ^ k = sigma k u y := by
    rw [heq hy]
    exact (root_power hk' (h.pos _ ht _ hy) 1).trans (Real.rpow_one _)
  obtain ⟨hF,hb',hy,hL⟩ := hdata t ht x hx
  rcases (mem_disk.mp hx).lt_or_eq with hi|hr
  · apply le_max_of_le_left
    rw [le_div_iff₀ hc,mul_comm]
    exact (laplace_inequality hu hi (hd _ hx) hk' hkn hF hf he hm).trans
      (by linarith only [hL,mul_le_mul_of_nonneg_left hb' hn.le])
  apply le_max_of_le_right
  obtain ⟨frame⟩ := RankEquation.robin_frame hR hu.reg hu.robin hr
  obtain ⟨hT,hZ,hσ,hd₀,hI,hM⟩ := TraceEstimate.boundary hR hk hkn hu hd.c3 hr
    (cd2_diff hF) (hf _ hx) he hm hb' frame
  have ha : 0 ≤ sigma 1 u x := by
    rw [sigma]
    have := area_pos hu 1 hx
    have := (Hess_w_pos x).det_pos
    positivity
  have hl := (h₁' _ ht _ hx).1.trans_eq (heq hx).symm
  refine (hlow _ _ _ _ _ ha hσ hT hZ hd₀ (hI.trans ?_) (hl.trans hM)).2
  have hy' : R⁻¹ * (((n:ℝ)+1) * F x) + fderiv ℝ F x (mu R x) ≤ K :=
    add_le_add (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hb' (by positivity)) (by positivity)) hy
  linarith only [hy']

theorem Family.lemma_4_9 (h : Family R S Φ) (hR : 0 < R)
    (hk : 1 ≤ k) (hkn : k ≤ n) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ t ∈ S, ∀ u, Cap R u → C4 R u →
      EqOn (sigma k u) (Φ t) (disk n R) →
      ∀ x ∈ disk n R, sigma 1 u x ≤ C ∧ ‖D2 u x‖ ≤ C := by
  suffices hh : ∃ C : ℝ, ∀ t ∈ S, ∀ u, Cap R u → C4 R u →
      EqOn (sigma k u) (Φ t) (disk n R) → ∀ x ∈ disk n R, sigma 1 u x ≤ C by
    obtain ⟨C,hC⟩ := hh
    refine ⟨max 1 C,le_max_left _ _,fun t ht u hu hd he x hx => ?_⟩
    have hb := (hC t ht u hu hd he x hx).trans (le_max_right 1 _)
    exact ⟨hb,(trace_controls_hessian (hk.trans hkn) hu hx (le_max_left _ _) hb).2.1⟩
  rcases hk.eq_or_lt with rfl|hk'
  · obtain ⟨_,C,_,_,hC⟩ := h.uniform
    exact ⟨C,fun t ht u _ _ he x hx => (he hx).trans_le (hC _ ht _ hx).2⟩
  obtain ⟨C,hC⟩ := h.max_trace hR hk' hkn
  refine ⟨C,fun t ht u hu hd he x hx => ?_⟩
  obtain ⟨y,hy,hm⟩ := (disk_compact n R).exists_isMaxOn ⟨x,hx⟩ (sigma_cont hu.reg 1)
  exact (hm hx).trans (hC _ ht _ hu hd he y hy hm)

end CapillaryCM
