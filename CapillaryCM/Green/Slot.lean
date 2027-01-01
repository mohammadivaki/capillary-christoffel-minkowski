import CapillaryCM.Round.Linearization
import CapillaryLp.Conjugate
import CapillaryLp.RankAffine

/-! # The Newton tensor and its derivative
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

def newton (k : ℕ) (H : Mat n) := slot k H 1

def dNewton (k : ℕ) (H : Mat n) := fderiv ℝ (newton (n:=n) k) H

theorem slot_pair_eq (hk : 1 ≤ k) (hkn : k ≤ n) :
    (fun p : Mat n × Mat n => slot k p.1 p.2) =
      fun p => (k:ℝ)⁻¹ • fderiv ℝ (fun A => md k A p.2) p.1 := by
  funext p
  ext Y
  simp [D_md_left hkn,show (k:ℝ) ≠ 0 by positivity]

private theorem scalar_cd {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {g : X → Y} {p : X}
    (c : ℝ) (hg : ContDiffAt ℝ 1 g p) :
    ContDiffAt ℝ 1 (fun z => c • g z) p := hg.const_smul c

theorem slot_pair_reg (hk : 1 ≤ k) (hkn : k ≤ n) (p : Mat n × Mat n) :
    ContDiffAt ℝ 1 (fun p : Mat n × Mat n => slot k p.1 p.2) p := by
  rw [slot_pair_eq hk hkn]
  exact scalar_cd (Y:=Mat n →L[ℝ] ℝ) (k:ℝ)⁻¹ (DiskSpace.md_partial_cd k p)

theorem newton_reg (hk : 1 ≤ k) (hkn : k ≤ n) (H : Mat n) : ContDiffAt ℝ 1 (newton k) H :=
  (slot_pair_reg hk hkn (H,1)).comp H (contDiffAt_id.prodMk contDiffAt_const)

theorem newton_symm (hn : 0 < n) (hh : H.IsHermitian) (k : ℕ) (Y : Mat n) :
    newton k H Yᵀ = newton k H Y := by
  rw [newton,slot_apply hn,slot_apply hn,← mixedDiscriminant_transpose
    (Function.update (copies n k H 1) ⟨0,hn⟩ Y)]
  refine congrArg mixedDiscriminant (funext fun i => ?_)
  by_cases hi : i = ⟨0,hn⟩
  · simp only [hi,Function.update_self]
  simp only [Function.update_of_ne hi,copies]
  split <;> simp [hh.isSymm.eq]

theorem newton_outer (hn : 0 < n) (hh : H.IsHermitian) (k : ℕ) (x y : E n) :
    newton k H (outer x y) = newton k H (outer y x) := by
  rw [← newton_symm hn hh k (outer x y),outer,transpose_vecMulVec]
  rfl

theorem dNewton_symm (hk : 1 ≤ k) (hkn : k ≤ n) (H G D : Mat n) :
    dNewton k H G D = dNewton k H D G := by
  let m := fun A : Mat n => md k A 1
  have hc : ContDiffAt ℝ 2 m H := md_cd contDiffAt_id contDiffAt_const k
  have he : newton (n:=n) k = (k:ℝ)⁻¹ • fderiv ℝ m := by
    funext A
    exact congrFun (slot_pair_eq hk hkn) (A,1)
  have hd := (hc.fderiv_right (by norm_num : (1:WithTop ℕ∞) + 1 ≤ 2)).differentiableAt (by simp)
  unfold dNewton
  rw [he]
  erw [fderiv_const_smul hd (k:ℝ)⁻¹]
  exact congrArg ((k:ℝ)⁻¹ * ·) ((hc.isSymmSndFDerivAt (by norm_num)).eq G D)

theorem dNewton_parallel (hk : 1 ≤ k) (hkn : k ≤ n) (H : Mat n) (x y : E n) :
    dNewton k H (outer x y) (outer x y) = 0 := by
  let A := outer x y
  have hf : HasDerivAt (fun t : ℝ => newton k (H + t • A)) (dNewton k H A) 0 := by
    have hh := ((newton_reg hk hkn (H + (0:ℝ) • A)).differentiableAt (by simp)).hasFDerivAt
    simpa only [zero_smul,add_zero,Function.comp_def,dNewton] using!
      hh.comp_hasDerivAt (0:ℝ) (Jet.line H A).first
  have hh := hf.clm_apply (hasDerivAt_const (0:ℝ) A)
  have he : (fun t : ℝ => newton k (H + t • A) A) = fun _ => newton k H A :=
    funext (slot_along_outer (by omega) k H 1 x y)
  have hz := hh.unique ((hasDerivAt_const (0:ℝ) (newton k H A)).congr_of_eventuallyEq (Eventually.of_forall (congrFun he)))
  have h0 : newton k (H + (0:ℝ) • A) (0:Mat n) = 0 := map_zero _
  exact (add_zero _).symm.trans ((congrArg (_ + ·) h0.symm).trans hz)

end CapillaryCM.Round
