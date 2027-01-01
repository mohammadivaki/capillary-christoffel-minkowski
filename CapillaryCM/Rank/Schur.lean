import CapillaryCM.Rank.Variation

/-! # The inverse-concavity inequality for a three times differentiable support

The Schur inequality is applied to the quadratic correction in the lower test.
It suffices to differentiate the equation once in the classical sense.
-/
noncomputable section

open Set Metric Filter Topology Matrix
open scoped RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryCM.FRT

open CapillaryLp CapillaryLp.RankEquation

variable {n k : ℕ} {R A C r : ℝ} {a b c x y : E n} {u v f ψ : E n → ℝ}

namespace BallEq

theorem variation_schur (h : BallEq R k f u) (hx : x ∈ disk n R)
    (ht : LowerTest u ψ x a) {L : E n →L[ℝ] E n}
    (hL : ∀ b c, D2 u x (L b) c = fderiv ℝ (defect u ψ) x b a c) :
    DD (operator k) (x,Hess u x) (0,restricted u ψ x a) (0,restricted u ψ x a) ≤
      lin k x (Hess u x) (Hess (correctionTerm (D2 u x) L x) x) := by
  have hc := h.reg _ hx
  have hc' := cd3_to2 hc
  have hj : DD (operator k) (x,Hess u x) (0,restricted u ψ x a) (0,restricted u ψ x a) =
      DD (recipSigma k x) (Hess u x) (restricted u ψ x a) (restricted u ψ x a) :=
    (joint_right (recipSigma_cd (h.level _ hx)) _).2
  rw [hj]
  refine semidefinite_schur (g:=gradientPart x a (gradient ψ x)) h.degree h.dim.le (h.psd hx)
    (h.level _ hx) (restricted_symm hc ψ a) (isHermitian_hessianMatrix (correction_cd _ _ _))
    (ht.principal hc') (ht.restricted_null hc) ?_
  intro b c
  rw [form_Hess (correction_cd _ _ _),correction_hess,form_Hess hc',
    restricted_form hc,← defect_D hc ht.smooth,← hL]
  have hs : D2 u x c (L b) = D2 u x (L b) c :=
    (hc'.isSymmSndFDerivAt (by simp)).eq c (L b)
  have he := h.nn _ hx (L b + c)
  rw [map_add,map_add] at he
  change 0 ≤ D2 u x (L b) (L b) + D2 u x c (L b) + (D2 u x (L b) c + D2 u x c c) at he
  linarith only [hs,he]

theorem test_ineq (h : BallEq R k f u) (hx : ‖x‖ < R) (ht : LowerTest u ψ x a) :
    lin k x (Hess u x) (Hess (ψ * directionForm a) x) ≤ rankError k u ψ x a := by
  have hm := mem_disk.mpr hx.le
  have hu := h.reg _ hm
  obtain ⟨L,hL⟩ := lift_defect hu ht
  have hψ : ContDiffAt ℝ 2 (ψ * directionForm a) x := ht.smooth.mul (directionForm_cd x a)
  have hc := correction_cd (D2 u x) L x
  have he : (ψ * directionForm a + correctionTerm (D2 u x) L x) x = D2 u x a a := by
    simp [correctionTerm,directionForm,ht.contact]
  have hi := h.lower hx ht.unit (hψ.add hc) he (variation_lower hu ht hL)
  change lin k x (Hess u x) (Hess (ψ * directionForm a + correctionTerm (D2 u x) L x) x) ≤ _ at hi
  rw [Hess_add hψ hc,map_add] at hi
  unfold rankError
  exact le_sub_iff_add_le.mpr ((add_le_add_right (h.variation_schur hm ht hL) _).trans hi)

end BallEq

end CapillaryCM.FRT
