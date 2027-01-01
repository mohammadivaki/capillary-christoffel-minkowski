import CapillaryCM.Green.Wronskian
import TauCeti.MeasureTheory.Integral.DivergenceTheorem.Ball

/-! # The vector field in Green’s formula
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

def flux (k : ℕ) (g u v : E n → ℝ) (x : E n) :=
  ∑ i, (scale x ^ n * newton k (tensorMat g x) (rowMap (e i) (current u v x))) • e i

theorem flux_inner (k : ℕ) (g u v : E n → ℝ) (x b : E n) :
    ⟪flux k g u v x,b⟫ = scale x ^ n * newton k (tensorMat g x) (outer b (current u v x)) := by
  rw [flux,sum_inner]
  conv_rhs => rw [← outer_left b (current u v x),map_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_smul_left,map_smul,smul_eq_mul,real_inner_comm b (e i)]
  change scale x ^ n * newton k (tensorMat g x) (outer (e i) (current u v x)) * _ = _
  ring

theorem tensorMat_reg (hu : ContDiffAt ℝ 3 u x) : ContDiffAt ℝ 1 (tensorMat u) x := by
  have hh : ContDiffAt ℝ 1 (height u) x := (point_reg (cd3_to2 hu)).snd
  have hc : ContDiffAt ℝ 1 scale x := (scale_smooth n).contDiffAt.of_le (by simp : (1:WithTop ℕ∞) ≤ ∞)
  exact ((hc.inv (scale_pos x).ne').smul (cd3_Hess hu)).add (hh.smul contDiffAt_const)

theorem flux_reg (hk : 1 ≤ k) (hkn : k ≤ n) (hg : ContDiffAt ℝ 3 g x)
    (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    ContDiffAt ℝ 1 (flux k g u v) x := by
  have hc := (newton_reg hk hkn (tensorMat g x)).comp x (tensorMat_reg hg)
  have hl := ((scale_smooth n).of_le (by simp : (1:WithTop ℕ∞) ≤ ∞)).contDiffAt (x:=x)
  apply ContDiffAt.sum
  intro i _
  exact ((hl.pow n).mul (hc.clm_apply ((rowMap (e i)).contDiff.contDiffAt.comp x
    (current_reg hu hv)))).smul contDiffAt_const

theorem power_scale_D (x a : E n) (m : ℕ) :
    fderiv ℝ (fun z => scale z ^ m) x a = -(m:ℝ) * scale x ^ (m+1) * ⟪x,a⟫ := by
  cases m with
  | zero => simp
  | succ m =>
    have hd := (((scale_smooth n).differentiable (by simp) x).hasFDerivAt.pow (m+1))
    erw [hd.fderiv]
    simp [scale_D,pow_succ]
    ring

private theorem eval_D {M : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]
    {F : M → M →L[ℝ] ℝ} {Y Z : E n → M}
    (hF : DifferentiableAt ℝ F (Z x)) (hZ : DifferentiableAt ℝ Z x)
    (hY : DifferentiableAt ℝ Y x) (a : E n) :
    DifferentiableAt ℝ (fun y => F (Z y) (Y y)) x ∧
    fderiv ℝ (fun y => F (Z y) (Y y)) x a =
      fderiv ℝ F (Z x) (fderiv ℝ Z x a) (Y x) + F (Z x) (fderiv ℝ Y x a) := by
  refine ⟨(hF.comp x hZ).clm_apply hY,?_⟩
  change fderiv ℝ (fun y => (F ∘ Z) y (Y y)) x a = _
  rw [fderiv_clm_apply (hF.comp x hZ) hY,fderiv_comp _ hF hZ]
  exact add_comm _ _

theorem flux_D (hk : 1 ≤ k) (hkn : k ≤ n) (hg : ContDiffAt ℝ 3 g x)
    (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) (a : E n) :
    ⟪fderiv ℝ (flux k g u v) x a,a⟫ =
      scale x ^ n * (dNewton k (tensorMat g x) (fderiv ℝ (tensorMat g) x a) (outer a (current u v x))
        + newton k (tensorMat g x) (rowMap a (fderiv ℝ (current u v) x a))) -
      (n:ℝ) * scale x ^ (n+1) * (⟪x,a⟫ * newton k (tensorMat g x) (outer a (current u v x))) := by
  have he : (fun y => ⟪flux k g u v y,a⟫) = fun y =>
      scale y ^ n * newton k (tensorMat g y) (rowMap a (current u v y)) :=
    funext fun _ => flux_inner _ _ _ _ _ _
  have hx := congrArg (fun f => fderiv ℝ f x a) he
  have hr := (flux_reg hk hkn hg hu hv).differentiableAt one_ne_zero
  have hm := (newton_reg hk hkn (tensorMat g x)).differentiableAt one_ne_zero
  have ht := tensorMat_diff hg
  have hc := (current_reg hu hv).differentiableAt one_ne_zero
  have hd := (rowMap a).differentiableAt.comp x hc
  have hp : DifferentiableAt ℝ (fun y : E n => scale y ^ n) x :=
    ((scale_smooth n).differentiable (by simp) x).pow n
  obtain ⟨hq,hD⟩ := eval_D (M:=Mat n) (Z:=tensorMat g) hm ht hd a
  change DifferentiableAt ℝ (fun y => newton k (tensorMat g y) (rowMap a (current u v y))) x at hq
  rw [fderiv_inner_apply ℝ hr (differentiableAt_const a),fderiv_fun_mul hp hq,
    fderiv_const_apply,show (0:E n →L[ℝ] E n) a = 0 from rfl,inner_zero_right,zero_add] at hx
  rw [hx]
  change scale x ^ n * (fderiv ℝ (fun y => newton k (tensorMat g y)
    ((rowMap a ∘ current u v) y)) x a) + newton k (tensorMat g x) (rowMap a (current u v x)) *
    fderiv ℝ (fun y => scale y ^ n) x a = _
  rw [power_scale_D]
  erw [hD,
    fderiv_comp _ (rowMap a).differentiableAt hc,(rowMap a).hasFDerivAt.fderiv]
  simp only [Function.comp_apply,dNewton]
  change scale x ^ n * (fderiv ℝ (newton k) (tensorMat g x) (fderiv ℝ (tensorMat g) x a)
    (outer a (current u v x)) + newton k (tensorMat g x) (rowMap a (fderiv ℝ (current u v) x a))) +
    newton k (tensorMat g x) (outer a (current u v x)) * _ = _
  ring

end CapillaryCM.Round
