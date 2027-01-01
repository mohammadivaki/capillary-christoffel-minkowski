import CapillaryLp.Schauder
import TauCeti.Analysis.PDE.Regularity.Hessian.Interior
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.Analysis.Sobolev.Morrey.Basic

/-! # The classical Hessian in the interior Calderón–Zygmund estimate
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

open TopologicalSpace

abbrev domain (z : E n) (R : ℝ) : Opens (E n) := ⟨ball z R,isOpen_ball⟩

theorem norm_D2 (u : E n → ℝ) (x : E n) :
    ‖iteratedFDeriv ℝ 2 u x‖ = ‖D2 u x‖ := by
  simp only [D2,iteratedFDeriv_succ_eq_comp_right,iteratedFDeriv_zero_eq_comp,
    Function.comp_apply,LinearIsometryEquiv.norm_map]

theorem D2_continuous (h : ContDiff ℝ 2 u) : Continuous (D2 u) :=
  (h.fderiv_right (m:=1) (by norm_num)).continuous_fderiv (by norm_num)

theorem lpNorm_bounded (h : ContinuousOn u (ball z R)) (hb : ∀ x ∈ ball z R, |u x| ≤ B)
    (p : ℝ≥0∞) :
    lpNorm u p (volume.restrict (ball z R)) ≤
      lpNorm (fun _ => B) p (volume.restrict (ball z R)) := by
  have : IsFiniteMeasure (volume.restrict (ball z R)) :=
    isFiniteMeasure_restrict.mpr (measure_ball_lt_top).ne
  refine ENNReal.toReal_mono (memLp_const B).eLpNorm_ne_top ?_
  refine eLpNorm_mono_ae (h.aestronglyMeasurable measurableSet_ball) ?_
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_ball (x:=z) (ε:=R))] with x hx
  simpa only [Real.norm_eq_abs] using (hb x hx).trans (le_abs_self B)

variable [Fact (1 ≤ p)] {v' : Wkp volume (domain z R) p 2}

theorem classical_hessian (hu : ContDiff ℝ 2 u)
    (hv : (Wkp.value 2 v' : E n → ℝ) =ᵐ[volume.restrict (ball z R)] u)
    (hr : r ≤ R) :
    eLpNorm (Wkp.iteratedGradient 1 v') p (volume.restrict (ball z r)) =
      eLpNorm (D2 u) p (volume.restrict (ball z r)) := by
  have hsub : volume.restrict (ball z r) ≤ (volume : Measure (E n)).restrict (domain z R) :=
    Measure.restrict_mono (ball_subset_ball hr) le_rfl
  refine eLpNorm_congr_norm_ae ((Lp.aestronglyMeasurable _).mono_measure hsub)
    (D2_continuous hu).aestronglyMeasurable ?_
  have hd := Wkp.iteratedGradient_ae_eq_of_contDiffOn 1 v' hu.contDiffOn hv
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (ball_subset_ball hr) hd] with x hx
  rw [hx,norm_iteratedGradientChain]
  exact norm_D2 u x

theorem classical_trace (hu : ContDiff ℝ 2 u)
    (hv : (Wkp.value 2 v' : E n → ℝ) =ᵐ[volume.restrict (ball z R)] u) (F : E n → DualMat n) :
    ∀ᵐ x ∂volume.restrict (ball z R),
      ∑ i, ∑ j, principal n (F x) i j *
        ⟪Wkp.iteratedGradient 1 v' x (EuclideanSpace.single i 1),EuclideanSpace.single j 1⟫ =
        F x (Hess u x) := by
  have hd := Wkp.iteratedGradient_one_single_apply_ae_eq_of_contDiffOn v' hu.contDiffOn hv
  filter_upwards [hd] with x hx
  rw [← contract]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [EuclideanSpace.inner_single_right,one_mul,starRingEnd_apply,star_trivial,hx,Hess_apply]
  rw [show D2 u x (e i) (e j) = D2 u x (e j) (e i) from
    hu.contDiffAt.isSymmSndFDerivAt (by norm_num) _ _]

end CapillaryCM.Regularity
