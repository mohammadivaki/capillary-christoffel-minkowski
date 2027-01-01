import CapillaryCM.Gradient

/-! # The convex body estimate used in Lemma 4.1

The inverse normal map G of the base is parametrized by the sphere
of radius R. An upper bound for its dilation implies a quadratic
lower bound on the gap between each supporting plane and a point
of the body. Apply it at the endpoints of a diameter.
-/
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace CapillaryCM

open CapillaryLp

variable {n k : ℕ} {R : ℝ} {u v w₀ g f : E n → ℝ} {x y : E n}


open scoped NNReal
variable {Ω : Set (E n)} {G : E n → E n} {M r : ℝ} {p q z : E n}


def outerRadius (Ω : Set (E n)) :=
  sInf {r : ℝ | 0 ≤ r ∧ ∃ c, Ω ⊆ closedBall c r}

def innerRadius (Ω : Set (E n)) :=
  sSup {r : ℝ | 0 ≤ r ∧ ∃ c, closedBall c r ⊆ Ω}

theorem diam_pair {V : Type*} [MetricSpace V] {Ω : Set V} (hc : IsCompact Ω) (hne : Ω.Nonempty) :
    ∃ p ∈ Ω, ∃ q ∈ Ω, dist p q = diam Ω := by
  have hd : Continuous (fun z : V × V => dist z.1 z.2) :=
    continuous_fst.dist continuous_snd
  obtain ⟨z,hz,hm⟩ := (hc.prod hc).exists_isMaxOn (hne.prod hne) hd.continuousOn
  refine ⟨z.1,hz.1,z.2,hz.2,(dist_le_diam_of_mem hc.isBounded hz.1 hz.2).antisymm ?_⟩
  apply diam_le_of_forall_dist_le dist_nonneg
  intro p hp q hq
  exact hm (show (p,q) ∈ Ω ×ˢ Ω from ⟨hp,hq⟩)

theorem outerRadius_bounds (hc : IsCompact Ω) (hne : Ω.Nonempty) :
    diam Ω / 2 ≤ outerRadius Ω ∧ outerRadius Ω ≤ diam Ω := by
  obtain ⟨p,hp⟩ := hne
  have hh : 0 ≤ diam Ω ∧ ∃ c, Ω ⊆ closedBall c (diam Ω) :=
    ⟨diam_nonneg,p,fun _ hq => mem_closedBall.mpr (dist_le_diam_of_mem hc.isBounded hq hp)⟩
  refine ⟨le_csInf ⟨_,hh⟩ ?_,csInf_le ⟨0,fun _ h => h.1⟩ hh⟩
  rintro r ⟨hr,c,hs⟩
  have he := (diam_mono hs isBounded_closedBall).trans (diam_closedBall hr)
  linarith

theorem innerRadius_le_diam (hn : 0 < n) (hc : IsCompact Ω) (hr : 0 ≤ r)
    (hz : closedBall z r ⊆ Ω) : r ≤ diam Ω := by
  let a := e (⟨0,hn⟩ : Fin n)
  have he : dist (z+r • a) z = r := by
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hr,norm_e,mul_one]
  exact he.symm.le.trans (dist_le_diam_of_mem hc.isBounded
    (hz (mem_closedBall.mpr he.le)) (hz (mem_closedBall_self hr)))

theorem le_innerRadius (hn : 0 < n) (hc : IsCompact Ω) (hr : 0 ≤ r)
    (hz : closedBall z r ⊆ Ω) : r ≤ innerRadius Ω := by
  refine le_csSup ⟨diam Ω,?_⟩ ⟨hr,z,hz⟩
  rintro t ⟨ht,w,hw⟩
  exact innerRadius_le_diam hn hc ht hw

structure Contact (R : ℝ) (Ω : Set (E n)) (G : E n → E n) : Prop where
  mem : ∀ x, ‖x‖ = R → G x ∈ Ω
  supports : ∀ x, ‖x‖ = R → ∀ p ∈ Ω, ⟪p,x⟫ ≤ ⟪G x,x⟫
  complete : ∀ p, (∀ x, ‖x‖ = R → ⟪p,x⟫ ≤ ⟪G x,x⟫) → p ∈ Ω

theorem near_direction (hR : 0 < R) (hx : ‖x‖ = R) (y : E n) :
    ∃ z, ‖z‖ = R ∧ ‖z-x‖ ≤ 2*‖y-x‖ ∧
      ∀ p q : E n, ⟪p,z⟫ ≤ ⟪q,z⟫ → ⟪p,y⟫ ≤ ⟪q,y⟫ := by
  by_cases hy : y = 0
  · exact ⟨x,hx,by simp [hy],fun p q _ => by simp [hy]⟩
  have hp := norm_pos_iff.mpr hy
  let z := (R/‖y‖) • y
  have he : ‖z‖ = R := by
    unfold z
    rw [norm_smul,Real.norm_of_nonneg (by positivity),div_mul_cancel₀ _ hp.ne']
  have hh : ‖z-y‖ = |‖y‖ - ‖x‖| := by
    rw [show z-y = (R/‖y‖-1) • y by rw [sub_smul,one_smul],
      norm_smul,Real.norm_eq_abs,hx]
    calc
      _ = |(R / ‖y‖ - 1) * ‖y‖| := by rw [abs_mul,abs_of_pos hp]
      _ = _ := by rw [sub_mul,one_mul,div_mul_cancel₀ _ hp.ne',abs_sub_comm]
  refine ⟨z,he,?_,?_⟩
  · have hl := norm_add_le (z-y) (y-x)
    rw [sub_add_sub_cancel] at hl
    linarith only [hl,hh,abs_norm_sub_norm_le y x]
  intro p q hh
  unfold z at hh
  rwa [real_inner_smul_right,real_inner_smul_right,mul_le_mul_iff_right₀ (div_pos hR hp)] at hh

theorem Contact.gap (h : Contact R Ω G) (hR : 0 < R) (hM : 0 < M)
    (hd : ∀ x, ‖x‖ = R → ∀ y, ‖y‖ = R → ‖G y-G x‖ ≤ M*‖y-x‖)
    (hx : ‖x‖ = R) (hp : p ∈ Ω) :
    ‖p-G x‖^2 ≤ 8*M * (⟪G x,x⟫ - ⟪p,x⟫) := by
  let a := p - G x
  let t := 1/(4*M)
  have ht : 0 < t := by unfold t; positivity
  obtain ⟨z,hz,hz',hz''⟩ := near_direction hR hx (x+t • a)
  rw [add_sub_cancel_left,norm_smul,Real.norm_of_nonneg ht.le] at hz'
  have ht' := hz'' _ _ (h.supports z hz p hp)
  have hs : ⟪G z - G x,x⟫ ≤ 0 := by
    rw [inner_sub_left,sub_nonpos]
    exact h.supports _ hx _ (h.mem z hz)
  have hh : ⟪a,x⟫ + t * ‖a‖^2 ≤ t * ⟪G z-G x,a⟫ := by
    have hu : ⟪a,x+t • a⟫ ≤ ⟪G z-G x,x+t • a⟫ := by
      unfold a
      rw [inner_sub_left,inner_sub_left]
      exact sub_le_sub_right ht' _
    rw [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
      inner_add_right,real_inner_smul_right] at hu
    linarith only [hu,hs]
  have hv := (real_inner_le_norm (G z-G x) a).trans
    (mul_le_mul_of_nonneg_right ((hd _ hx _ hz).trans (mul_le_mul_of_nonneg_left hz' hM.le))
      (norm_nonneg a))
  have hi := hh.trans (mul_le_mul_of_nonneg_left hv ht.le)
  have h₀ : ⟪a,x⟫ = ⟪p,x⟫ - ⟪G x,x⟫ := inner_sub_left _ _ _
  rw [h₀] at hi
  change ‖a‖^2 ≤ _
  unfold t at hi
  field_simp at hi
  linarith only [hi]

end CapillaryCM
