import CapillaryCM.Regularity.WeakHessian

/-! # Estimates on a ball with the coefficients frozen at the center
-/
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace CapillaryCM.Regularity

open CapillaryLp

variable {n k : ℕ} {R : ℝ} {u v w₀ g f : E n → ℝ} {x y : E n}

open TauCeti Matrix
open scoped NNReal ENNReal Matrix.Norms.Elementwise
variable {B r s t : ℝ} {a b z : E n} {α β : ℝ≥0} {p : ℝ≥0∞}
    {L : DualMat n} {A : Mat n} {F : E n → DualMat n}

theorem Hess_continuous (hu : ContDiff ℝ 2 u) : Continuous (Hess u) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  exact ((D2_continuous hu).clm_apply (continuous_const (y:=e i))).clm_apply
    (continuous_const (y:=e j))

def Elliptic (L : DualMat n) : Prop := ∀ b : E n, b ≠ 0 → 0 < L (CapillaryLp.outer b b)

theorem Elliptic.lower (h : Elliptic L) :
    ∃ c : ℝ, 0 < c ∧ ∀ b : E n, c * ‖b‖^2 ≤ (principal n L).toQuadraticForm' b := by
  obtain ⟨c,_,hc,_,he⟩ := compact_elliptic (isCompact_singleton (x:=L))
    (fun P hp => by rw [mem_singleton_iff.mp hp]; exact h)
  refine ⟨c,hc,fun b => ?_⟩
  rw [Matrix.toQuadraticForm'_apply]
  exact (he L (mem_singleton _)).1 b

theorem entry_dist {D : Mat n} (h : dist A D ≤ B) (i j : Fin n) : |A i j - D i j| ≤ B := by
  rw [dist_eq_norm] at h
  exact (Real.norm_eq_abs _).symm.le.trans ((Matrix.norm_apply_le_norm (A - D)).trans h)

theorem entry_bound {D : Mat n} (h : dist A D ≤ B) (i j : Fin n) :
    |A i j| ≤ B + ‖D‖ := by
  rw [← Real.norm_eq_abs]
  refine (Matrix.norm_apply_le_norm A).trans ?_
  rw [← dist_zero_right A]
  exact (dist_triangle A D 0).trans (add_le_add h (dist_zero_right D).le)

set_option maxHeartbeats 800000 in
theorem cz_estimate (hL : Elliptic L) (hp : 1 < p) (hpt : p ≠ ⊤) :
    ∃ ε > (0:ℝ), ∀ (z : E n) (r R B : ℝ), r < R →
      ∃ D : ℝ≥0, ∀ (u : E n → ℝ) (F : E n → DualMat n), ContDiff ℝ 2 u →
        ContinuousOn F (ball z R) →
        (∀ x ∈ ball z R, dist (principal n (F x)) (principal n L) ≤ ε) →
        (∀ x ∈ ball z R, |u x| ≤ B) → (∀ x ∈ ball z R, |F x (Hess u x)| ≤ B) →
        eLpNorm (D2 u) p (volume.restrict (ball z r)) ≤ D := by
  have : Fact (1 ≤ p) := ⟨hp.le⟩
  obtain ⟨c,hc,he⟩ := hL.lower
  obtain ⟨C,δ,hδ,hl⟩ :=
    PDE.exists_mul_lpNorm_iteratedGradient_ball_le_of_sum_mul_inner_add_inner_add_mul_eq (n:=n) hp hpt
  let ε := δ*c
  refine ⟨ε,mul_pos hδ hc,?_⟩
  intro z r R B hr
  let Λ := ε + ‖principal n L‖
  let H := lpNorm (fun _ => B) p (volume.restrict (ball z R))
  let D := (C * (R ^ 2 / c * H + (1 + Λ/c)^2 * H)) / (R-r)^2
  refine ⟨D.toNNReal,?_⟩
  intro u F hu hf hd h₁ h₂
  let g (x : E n) := F x (Hess u x)
  obtain ⟨v,hv⟩ := Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact
    (mu:=volume) (Omega:=domain z R) (p:=p) 2 isOpen_univ hu.contDiffOn
    (isCompact_closedBall z R) ball_subset_closedBall (subset_univ _)
  have ha : AEStronglyMeasurable (fun x => principal n (F x)) (volume.restrict (ball z R)) :=
    (((principal n).continuous).comp_continuousOn hf).aestronglyMeasurable measurableSet_ball
  have hh := hl hc he (Omega:=domain z R) (x₀:=z) hr (by exact Set.Subset.rfl)
    (a:=fun x => principal n (F x)) (b:=fun _ => 0) (c:=fun _ => 0) (β:=0) (γ:=0) (Λ:=Λ) ha le_rfl
    (ae_of_all _ (fun x hx => entry_dist (hd x hx)))
    (ae_of_all _ (fun x hx => entry_bound (hd x hx)))
    aestronglyMeasurable_const (by simp) aestronglyMeasurable_const (by simp) v g (by
      filter_upwards [classical_trace hu hv F] with x hx
      simp only [inner_zero_left,zero_mul,add_zero,hx,g])
  have hg : ContinuousOn g (ball z R) := hf.clm_apply (Hess_continuous hu).continuousOn
  have hg' := lpNorm_bounded hg h₂ p
  have hu' := lpNorm_bounded hu.continuous.continuousOn h₁ p
  change (Wkp.value 2 v : E n → ℝ) =ᵐ[volume.restrict (ball z R)] u at hv
  simp only [lpNorm_congr_ae hv,zero_mul,add_zero] at hh
  have hm : lpNorm (Wkp.iteratedGradient 1 v) p (volume.restrict (ball z r)) ≤ D := by
    refine (le_div_iff₀' (sq_pos_of_pos (sub_pos.mpr hr))).mpr
      (hh.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) C.coe_nonneg))
    · exact mul_le_mul_of_nonneg_left hg' (by positivity)
    · exact mul_le_mul_of_nonneg_left hu' (sq_nonneg _)
  rw [← classical_hessian hu hv hr.le,← ENNReal.ofReal_coe_nnreal]
  have hfin := ((Lp.memLp (Wkp.iteratedGradient 1 v)).mono_measure
    (Measure.restrict_mono (ball_subset_ball (x:=z) hr.le) le_rfl)).eLpNorm_ne_top
  exact (ENNReal.le_ofReal_iff_toReal_le hfin (by positivity)).mpr
    (hm.trans (Real.le_coe_toNNReal _))

end CapillaryCM.Regularity
