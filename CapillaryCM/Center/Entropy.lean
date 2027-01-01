import CapillaryCM.Center.Continuity

/-! # The three choices of ψ in Lemma 4.3 and Theorem 4.4 -/
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace CapillaryCM.Center

open CapillaryLp

variable {n : ℕ} {R δ ε : ℝ} {h f a J : E n → ℝ} {x y z b : E n} {j : ℝ → ℝ}


def Admissible (ψ : ℝ → ℝ) : Prop :=
  ψ = (fun r => r ^ 2) ∨ (∃ p : ℝ, p < 0 ∧ ψ = (fun r => r ^ p)) ∨
    ψ = (fun r => -Real.log r)

def negInvPow (k : ℕ) (s : ℝ) := -((s ^ k)⁻¹)

theorem Increasing.congr {j' : ℝ → ℝ} (hj : Increasing j) (he : EqOn j' j (Ioi 0)) :
    Increasing j' := by
  refine ⟨hj.cont.congr he,fun r hr s hs hrs => ?_⟩
  rw [he hr,he hs]
  exact hj.strict hr hs hrs

theorem Admissible.derivatives {ψ : ℝ → ℝ} (hψ : Admissible ψ) :
    Increasing (deriv ψ) ∧ ∀ r > 0, HasDerivAt ψ (deriv ψ r) r := by
  suffices hh : ∃ f, Increasing f ∧ ∀ r > 0, HasDerivAt ψ (f r) r by
    obtain ⟨f,hf,hd⟩ := hh
    exact ⟨hf.congr (fun _ hx => (hd _ hx).deriv),fun r hr => (hd r hr).differentiableAt.hasDerivAt⟩
  rcases hψ with rfl|⟨p,hp,rfl⟩|rfl
  · refine ⟨fun r => 2*r,⟨(continuous_const.mul continuous_id).continuousOn,
      fun _ _ _ _ h => mul_lt_mul_of_pos_left h (by norm_num)⟩,fun r _ => ?_⟩
    simpa using! (hasDerivAt_id' r).fun_pow 2
  · refine ⟨fun r => p * r ^ (p-1),⟨?_,?_⟩,fun _ hr =>
      Real.hasDerivAt_rpow_const (.inl hr.ne')⟩
    · exact continuousOn_const.mul fun x hx =>
        (Real.continuousAt_rpow_const x (p-1) (.inl (ne_of_gt hx))).continuousWithinAt
    · exact fun _ hx _ _ h =>
        mul_lt_mul_of_neg_left (Real.rpow_lt_rpow_of_neg hx h (by linarith)) hp
  · exact ⟨fun r => -r⁻¹,⟨(continuousOn_id.inv₀ (fun _ hx => ne_of_gt hx)).neg,
      fun _ hr _ hs h => neg_lt_neg ((inv_lt_inv₀ hs hr).mpr h)⟩,
      fun _ hr => (Real.hasDerivAt_log hr.ne').neg⟩

variable {ψ : ℝ → ℝ}

theorem Admissible.second (hψ : Admissible ψ) :
    ContinuousOn (deriv (deriv ψ)) (Ioi 0) ∧
    ∀ r > 0, HasDerivAt (deriv ψ) (deriv (deriv ψ) r) r ∧ 0 < deriv (deriv ψ) r := by
  suffices hh : ∃ f g : ℝ → ℝ, ContinuousOn g (Ioi 0) ∧
      ∀ r > 0, HasDerivAt ψ (f r) r ∧ HasDerivAt f (g r) r ∧ 0 < g r by
    obtain ⟨f,g,hg,hd⟩ := hh
    have hu (x) (hx : 0 < x) : HasDerivAt (deriv ψ) (g x) x := by
      refine (hd x hx).2.1.congr_of_eventuallyEq ?_
      filter_upwards [lt_mem_nhds hx] with y hy
      exact (hd y hy).1.deriv
    refine ⟨hg.congr (fun _ hx => (hu _ hx).deriv),fun r hr => ?_⟩
    rw [(hu _ hr).deriv]
    exact ⟨hu _ hr,(hd _ hr).2.2⟩
  rcases hψ with rfl|⟨p,hp,rfl⟩|rfl
  · refine ⟨fun r => 2*r,fun _ => 2,continuousOn_const,fun r _ => ⟨?_,?_,by norm_num⟩⟩
    · simpa using! (hasDerivAt_id' r).fun_pow 2
    simpa using! (hasDerivAt_id' r).const_mul 2
  · refine ⟨fun r => p * r ^ (p-1),fun r => p * ((p-1) * r ^ (p-1-1)),?_,fun r hr =>
      ⟨Real.hasDerivAt_rpow_const (.inl hr.ne'),
        (Real.hasDerivAt_rpow_const (.inl hr.ne')).const_mul p,?_⟩⟩
    · exact continuousOn_const.mul (continuousOn_const.mul fun x hx =>
        (Real.continuousAt_rpow_const x (p-1-1) (.inl (ne_of_gt hx))).continuousWithinAt)
    · exact mul_pos_of_neg_of_neg hp (mul_neg_of_neg_of_pos (by linarith)
        (Real.rpow_pos_of_pos hr _))
  refine ⟨fun r => -r⁻¹,fun r => -(-1 / r^2),?_,fun r hr =>
    ⟨(Real.hasDerivAt_log hr.ne').neg,((hasDerivAt_id' r).fun_inv hr.ne').neg,?_⟩⟩
  · exact (continuousOn_const.div (continuousOn_id.pow 2)
      (fun r hr => pow_ne_zero _ (ne_of_gt hr))).neg
  · simp only [neg_div,neg_neg]
    positivity

def functional (R : ℝ) (a J : E n → ℝ) (ψ : ℝ → ℝ) (h : E n → ℝ) (y : E n) :=
  ∫ x in disk n R, ψ (value a h y x) * J x

theorem functional_hasD (ha : Weight a) (hJ : Weight J) (hψ : Admissible ψ)
    (hc : Continuous h) (hy : Inside R h y) :
    HasFDerivAt (functional R a J ψ h) (weighted R a (factor a J) (deriv ψ) h y) y :=
  weighted_deriv ha hJ.cont hψ.derivatives.1.cont hψ.derivatives.2 hc hy

theorem functional_D (ha : Weight a) (hJ : Weight J) (hψ : Admissible ψ)
    (hc : Continuous h) (hy : Inside R h y) (b : E n) :
    fderiv ℝ (functional R a J ψ h) y b = -moment R a J (deriv ψ) h y b := by
  rw [(functional_hasD ha hJ hψ hc hy).fderiv]
  exact negative_moment ha hJ hψ.derivatives.1.cont hc hy b

theorem functional_C2 (ha : Weight a) (hJ : Weight J) (hψ : Admissible ψ)
    (hc : Continuous h) :
    ContDiffOn ℝ 2 (functional R a J ψ h) {z | Inside R h z} := by
  have hd := weighted_C1 (R:=R) ha (factor_cont ha hJ.cont) hψ.second.1
    (fun s hs => (hψ.second.2 s hs).1) hc
  rw [show (2:WithTop ℕ∞) = 1+1 by norm_num,
    contDiffOn_succ_iff_fderiv_of_isOpen (inside_open hc)]
  exact ⟨fun z hz => (functional_hasD ha hJ hψ hc hz).differentiableAt.differentiableWithinAt,
    by simp,hd.congr (fun z hz => (functional_hasD ha hJ hψ hc hz).fderiv)⟩

end CapillaryCM.Center
