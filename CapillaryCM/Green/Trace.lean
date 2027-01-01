import CapillaryCM.Green.Flux
import Mathlib.Analysis.InnerProductSpace.Trace

/-! # Green’s identity with the boundary term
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

def interiorTerm (k : ℕ) (g u v : E n → ℝ) (x : E n) :=
  scale x ^ (n+1) * (v x * newton k (tensorMat g x) (tensorMat u x) -
    u x * newton k (tensorMat g x) (tensorMat v x))

theorem flux_divergence (hk : 1 ≤ k) (hkn : k ≤ n) (hg : ContDiffAt ℝ 3 g x)
    (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    LinearMap.trace ℝ (E n) (fderiv ℝ (flux k g u v) x).toLinearMap = interiorTerm k g u v x := by
  have he (i : Fin n) : ⟪e i,fderiv ℝ (flux k g u v) x (e i)⟫ =
      ⟪fderiv ℝ (flux k g u v) x (e i),e i⟫ := real_inner_comm _ _
  rw [LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin n) ℝ)]
  simp only [EuclideanSpace.basisFun_apply,ContinuousLinearMap.coe_coe]
  change ∑ i, ⟪e i,fderiv ℝ (flux k g u v) x (e i)⟫ = _
  simp_rw [he,flux_D hk hkn hg hu hv]
  have hl : ∑ i, ⟪x,e i⟫ * newton k (tensorMat g x) (outer (e i) (current u v x)) =
      newton k (tensorMat g x) (outer x (current u v x)) := by
    conv_rhs => rw [← outer_left x (current u v x),map_sum]
    simp only [map_smul,smul_eq_mul]
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_add_distrib,
    dNewton_div hk hkn hg,current_contract (by omega) (tensorMat_symm (cd3_to2 hg)) k hu hv,
    ← Finset.mul_sum,hl,current_height,interiorTerm]
  have hp := scale_pos x
  simp only [tensorMat,map_add,map_smul,smul_eq_mul,pow_succ]
  field_simp
  ring

def rimTerm (R : ℝ) (k : ℕ) (g u v : E n → ℝ) (a : sphere (0:E n) 1) :=
  ⟪flux k g u v (R • (a:E n)),(a:E n)⟫

theorem divergence_formula (hR : 0 < R) (hk : 1 ≤ k) (hkn : k ≤ n) (hg : C3 R g)
    (hu : C2 R u) (hv : C2 R v) :
    ∫ x in disk n R, interiorTerm k g u v x =
      R ^ (n-1) * ∫ a, rimTerm R k g u v a ∂(volume : Measure (E n)).toSphere := by
  have : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  have hd := TauCeti.setIntegral_ball_trace_fderiv (μ:=volume) (0:E n) hR.le
    (V:=flux k g u v) (fun x hx => flux_reg hk hkn (hg x hx) (hu x hx) (hv x hx))
  simp only [finrank_euclideanSpace_fin,zero_add] at hd
  refine Eq.trans ?_ hd
  rw [disk,Measure.restrict_closedBall_eq_restrict_ball]
  exact setIntegral_congr_fun measurableSet_ball fun _ hx =>
    (flux_divergence hk hkn (hg _ (ball_subset_closedBall hx)) (hu _ (ball_subset_closedBall hx))
      (hv _ (ball_subset_closedBall hx))).symm

end CapillaryCM.Round
