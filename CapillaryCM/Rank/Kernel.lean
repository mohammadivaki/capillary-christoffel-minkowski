import CapillaryCM.Rank.Lift

/-! # First variation in a null direction
-/
noncomputable section

open Set Metric Filter Topology Matrix
open scoped RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryCM.FRT

open CapillaryLp CapillaryLp.RankEquation

variable {n k : ℕ} {R A C r : ℝ} {a b c x y : E n} {u v f ψ : E n → ℝ}

theorem defect_D (hu : ContDiffAt ℝ 3 u x) (hψ : ContDiffAt ℝ 2 ψ x)
    (b a c : E n) :
    fderiv ℝ (defect u ψ) x b a c =
      D3 u x b a c - ψ x * D3 w x b a c - fderiv ℝ ψ x b * D2 w x a c := by
  have hw := (cd3_D2 (w_cd3 x)).differentiableAt one_ne_zero
  have hs := cd2_diff hψ
  change fderiv ℝ (D2 u - ψ • (D2 w : E n → Bil n) : E n → Bil n) x b a c = _
  rw [fderiv_sub ((cd3_D2 hu).differentiableAt one_ne_zero) (hs.smul hw),fderiv_smul hs hw]
  change D3 u x b a c - (ψ x * D3 w x b a c + fderiv ℝ ψ x b * D2 w x a c) = _
  ring

theorem defect_D_zero (hu : ContDiffAt ℝ 3 u x) (ht : LowerTest u ψ x a)
    (b : E n) (hc : defect u ψ x c c = 0) : fderiv ℝ (defect u ψ) x b c c = 0 := by
  have hm : IsLocalMin (fun y => defect u ψ y c c) x :=
    (defect_nonneg ht).mono fun _ hy => hc.trans_le (hy c)
  have he := D_linear (pairOf c c) ((defect_cd hu ht.smooth).differentiableAt one_ne_zero) b
  change fderiv ℝ (fun y => defect u ψ y c c) x b = fderiv ℝ (defect u ψ) x b c c at he
  rw [← he,hm.fderiv_eq_zero]
  rfl

theorem cross_null (hu : ContDiffAt ℝ 3 u x) (ht : LowerTest u ψ x a)
    (b c : E n) (hc : D2 u x c c = 0) : fderiv ℝ (defect u ψ) x b a c = 0 := by
  have ha := defect_null (cd3_to2 hu) ht
  have hh : defect u ψ x c c = 0 := by
    refine le_antisymm ?_ ((defect_nonneg ht).self_of_nhds c)
    have hw : 0 ≤ D2 w x c c := by
      rw [← form_Hess (w_cd2 x)]
      exact form_nn (Hess_w_pos x).posSemidef c
    rw [defect_apply,hc]
    exact sub_nonpos.mpr (mul_nonneg ht.nonneg hw)
  have hd : defect u ψ x (a+c) (a+c) = 0 := by
    rw [map_add (defect u ψ x),ha,zero_add,map_add,defect_symm (cd3_to2 hu) ψ c a,ha,hh]
    simp
  have he := defect_D_zero hu ht b hd
  have he' := defect_D_zero hu ht b hh
  have he'' := defect_D_zero hu ht b (c:=a) (by rw [ha]; rfl)
  have hs : fderiv ℝ (defect u ψ) x b c a = fderiv ℝ (defect u ψ) x b a c := by
    have h₀ : D2 w x c a = D2 w x a c := ((w_cd2 x).isSymmSndFDerivAt (by simp)).eq c a
    rw [defect_D hu ht.smooth,defect_D hu ht.smooth,D3_right hu b c a,
      D3_right (w_cd3 x) b c a,h₀]
  let H := fderiv ℝ (defect u ψ) x b
  rw [map_add,map_add] at he
  change H a a + H c a + (H a c + H c c) = 0 at he
  dsimp only [H] at he
  linarith only [he,he',he'',hs]

theorem lift_defect (hu : ContDiffAt ℝ 3 u x) (ht : LowerTest u ψ x a) :
    ∃ L : E n →L[ℝ] E n, ∀ b c, D2 u x (L b) c = fderiv ℝ (defect u ψ) x b a c := by
  let P := (ContinuousLinearMap.apply ℝ (E n →L[ℝ] ℝ) a).comp (fderiv ℝ (defect u ψ) x)
  exact lift_bilinear (H:=D2 u x) (P:=P)
    (fun c d => ((cd3_to2 hu).isSymmSndFDerivAt (by simp)).eq c d) (cross_null hu ht)

end CapillaryCM.FRT
