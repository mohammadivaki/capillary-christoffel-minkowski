import CapillaryCM.Rank.Domain
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Lifting a bilinear form through a singular Hessian
-/
noncomputable section

open Set Metric Filter Topology Matrix
open scoped RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryCM.FRT

open CapillaryLp CapillaryLp.RankEquation

variable {n k : ℕ} {R A C r : ℝ} {a b c x y : E n} {u v f ψ : E n → ℝ}

theorem lift_bilinear {H P : Bil n} (hs : ∀ c d, H c d = H d c)
    (hp : ∀ b c, H c c = 0 → P b c = 0) :
    ∃ L : E n →L[ℝ] E n, ∀ b c, H (L b) c = P b c := by
  let S := H.toBilinForm
  let T := P.toBilinForm
  have hr (b : E n) : T b ∈ LinearMap.range (LinearMap.flip S) := by
    rw [← LinearMap.dualAnnihilator_ker_eq_range_flip (B:=S),Submodule.mem_dualAnnihilator]
    intro c hc
    exact hp b c (DFunLike.congr_fun (LinearMap.mem_ker.mp hc) c)
  let W := T.codRestrict _ hr
  obtain ⟨L,hL⟩ := Module.projective_lifting_property (LinearMap.flip S).rangeRestrict W
    (LinearMap.range_eq_top.mp (LinearMap.range_rangeRestrict _))
  refine ⟨L.toContinuousLinearMap,fun b c => ?_⟩
  have he := congrArg Subtype.val (DFunLike.congr_fun hL b)
  rw [hs]
  exact DFunLike.congr_fun he c

def defect (u ψ : E n → ℝ) (x : E n) : Bil n := D2 u x - ψ x • D2 w x

theorem defect_apply (u ψ : E n → ℝ) (x a c : E n) :
    defect u ψ x a c = D2 u x a c - ψ x * D2 w x a c := rfl

theorem defect_symm (hu : ContDiffAt ℝ 2 u x) (ψ : E n → ℝ) (a c : E n) :
    defect u ψ x a c = defect u ψ x c a := by
  rw [defect_apply,defect_apply]
  have h₁ : D2 u x a c = D2 u x c a := (hu.isSymmSndFDerivAt (by simp)).eq a c
  have h₂ : D2 w x a c = D2 w x c a := ((w_cd2 x).isSymmSndFDerivAt (by simp)).eq a c
  rw [h₁,h₂]

theorem defect_cd (hu : ContDiffAt ℝ 3 u x) (hψ : ContDiffAt ℝ 2 ψ x) :
    ContDiffAt ℝ 1 (defect u ψ) x :=
  (cd3_D2 hu).sub ((hψ.of_le (by norm_num : (1:WithTop ℕ∞) ≤ 2)).smul (cd3_D2 (w_cd3 x)))

theorem defect_null (hu : ContDiffAt ℝ 2 u x) (ht : LowerTest u ψ x a) :
    defect u ψ x a = 0 := by
  ext c
  have he := congrArg (fun z => ⟪z,c⟫) (ht.principal hu)
  rw [inner_act,real_inner_smul_left,inner_act,form_Hess hu,form_Hess (w_cd2 x)] at he
  exact sub_eq_zero.mpr he

theorem defect_nonneg (ht : LowerTest u ψ x a) :
    ∀ᶠ y in 𝓝 x, ∀ c, 0 ≤ defect u ψ y c c :=
  ht.bound.mono fun _ hy c => sub_nonneg.mpr (hy c)

end CapillaryCM.FRT
