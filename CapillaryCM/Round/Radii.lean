import CapillaryCM.Round.Inverse
import CapillaryCM.Radii

/-! # The eigenvalues of the radii tensor, with multiplicities -/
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

theorem esymm_ext {s t : Multiset ℝ} (hc : s.card = t.card)
    (he : ∀ j ≤ s.card, s.esymm j = t.esymm j) : s = t := by
  have hh : (s.map fun x => Polynomial.X - Polynomial.C x).prod =
      (t.map fun x => Polynomial.X - Polynomial.C x).prod := by
    rw [Multiset.prod_X_sub_X_eq_sum_esymm,Multiset.prod_X_sub_X_eq_sum_esymm,← hc]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [he j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))]
  simpa only [Polynomial.roots_multiset_prod_X_sub_C] using congrArg Polynomial.roots hh

theorem md_right (L M T : Mat n) (k : ℕ) :
    md k (L*T) (M*T) = T.det * md k L M := by
  have hh : copies n k (L*T) (M*T) = fun i => (1 : Mat n) * copies n k L M i * T := by
    funext i
    unfold copies
    split <;> simp
  rw [md,hh,mixedDiscriminant_mul_left_right,det_one,one_mul,md]

theorem normal_forms (h : NormalPatch R Γ ν Y Z) (hx : x ∈ disk n R) :
    ∃ T : Mat n, firstForm Y x * T = secondForm Y Z x ∧
      secondForm Y Z x * T = firstForm Z x ∧ T.det ≠ 0 := by
  let T := (firstForm Y x)⁻¹ * secondForm Y Z x
  have h₁ : firstForm Y x * T = secondForm Y Z x := by
    rw [show T = _ from rfl,← mul_assoc,mul_nonsing_inv _
      (isUnit_iff_ne_zero.mpr (h.first_pos hx).det_pos.ne'),one_mul]
  have h₂ : secondForm Y Z x * T = firstForm Z x := by
    refine form_ext (fun a b => ?_)
    rw [← inner_act,act_mul,inner_act,secondForm,firstForm,pairMatrix_form,pairMatrix_form,
      h.second_symm hx,show fderiv ℝ Y x (act T a) = fderiv ℝ Z x a from h.shape_eq hx a,
      real_inner_comm]
  exact ⟨T,h₁,h₂,right_ne_zero_of_mul (by
    rw [← det_mul,h₁]; exact (h.second_pos hx).det_pos.ne')⟩

theorem radii_esymm (hθ : Angle θ) (h : CapillarySurface θ Γ K ν)
    (hq : q ∈ unitCap n θ) (hk : k ≤ n) :
    (principalRadii Γ ν (inverseNormal θ Γ ν q)).esymm k =
      roundSigma θ k (capSupport θ Γ ν) q := by
  obtain ⟨x,hx,rfl⟩ := (model_bijective n hθ).surjOn hq
  obtain ⟨Y,hY⟩ := parametrization h hθ
  obtain ⟨T,h₁,h₂,hT⟩ := normal_forms hY hx
  obtain ⟨hc,hp⟩ := hY.principal_positive hx
  have he := esymm_inverse _ hp k (n-k) (by omega)
  rw [← esymm_top,hc,hY.principal_esymm hx le_rfl,hY.principal_esymm hx (Nat.sub_le _ _),
    md_top,Nat.choose_self,Nat.cast_one,one_mul,Nat.choose_symm hk,← md_rev _ _ hk] at he
  rw [principalRadii,patch_inverse hY h hθ hx,roundSigma,radiiMatrix,metricMatrix,
    roundIndex,translate_model,project_stereo,roundTensor_eq hY h hθ hx,← h₂,← h₁,
    md_right,h₁,det_mul]
  have hl := (hY.first_pos hx).det_pos
  have hm := (hY.second_pos hx).det_pos
  field_simp at he ⊢
  linarith only [he]

theorem lemma_2_2_radii (hθ : Angle θ) (h : CapillarySurface θ Γ K ν)
    (hq : q ∈ unitCap n θ) :
    principalRadii Γ ν (inverseNormal θ Γ ν q) =
      Finset.univ.val.map (raised_symm (metricMatrix θ q)
        (radiiMatrix_pos h hθ hq).isHermitian).eigenvalues := by
  have hc : (principalRadii Γ ν (inverseNormal θ Γ ν q)).card = n := by
    obtain ⟨x,hx,rfl⟩ := (model_bijective n hθ).surjOn hq
    obtain ⟨Y,hY⟩ := parametrization h hθ
    rw [principalRadii,Multiset.card_map,patch_inverse hY h hθ hx]
    exact (hY.principal_positive hx).1
  refine esymm_ext (by simp [hc]) fun j hj => ?_
  rw [hc] at hj
  rw [radii_esymm hθ h hq hj,roundSigma_eigen hj (radiiMatrix_pos h hθ hq).isHermitian]
  rfl

theorem reciprocal_curvature (hθ : Angle θ) (h : CapillarySurface θ Γ K ν)
    (hq : q ∈ unitCap n θ) :
    roundSigma θ n (capSupport θ Γ ν) q =
      1 / gaussCurvature Γ ν (inverseNormal θ Γ ν q) := by
  rw [← radii_esymm hθ h hq le_rfl]
  obtain ⟨x,hx,rfl⟩ := (model_bijective n hθ).surjOn hq
  obtain ⟨Y,hY⟩ := parametrization h hθ
  rw [patch_inverse hY h hθ hx]
  obtain ⟨hc,hp⟩ := hY.principal_positive hx
  have he := esymm_inverse _ hp n 0 (by omega)
  rw [Multiset.esymm_zero] at he
  exact eq_div_of_mul_eq (right_ne_zero_of_mul_eq_one he) he

end CapillaryCM.Round
