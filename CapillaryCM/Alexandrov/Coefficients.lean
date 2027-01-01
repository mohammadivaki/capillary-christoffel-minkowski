import CapillaryCM.Alexandrov.Green
import CapillaryCM.Alexandrov.Index

/-! # Ellipticity and reflection of the Newton tensor
-/
noncomputable section

open Set Metric Filter Topology MeasureTheory TauCeti
open scoped NNReal RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryCM.Alexandrov

open CapillaryLp CapillaryLp.DiskSpace

variable {n k m j : ℕ} {R : ℝ} {α : ℝ≥0} {x y : E n}
    {u v w₀ f : E n → ℝ} {b d g w : E n → ℝ} {A B : E n → DualMat n} {t : ℝ}

open Matrix CapillaryCM.Round CapillaryLp.Wide

def Definite (R : ℝ) (g : E n → ℝ) := ∀ x ∈ disk n R, (tensorMat g x).PosDef

private theorem smul_reg {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : E n → X} (hf : ContDiffAt ℝ 1 f x) (hF : ContDiffAt ℝ 1 F x) :
    ContDiffAt ℝ 1 (fun z => f z • F z) x := hf.smul hF

theorem Test.elliptic (hg : Test R g) (hc : C3 R g) (hp : Definite R g)
    (hR : 0 < R) (hk : 1 ≤ k) (hkn : k ≤ n) :
    Elliptic R (principal k g) (lower k g) := by
  have ht (x : E n) (hx : x ∈ disk n R) :=
    (newton_reg hk hkn (tensorMat g x)).comp x (tensorMat_reg (hc x hx))
  have hl (x : E n) := ((scale_smooth n).of_le (by simp : (1:WithTop ℕ∞) ≤ ∞)).contDiffAt (x:=x)
  constructor
  · intro x hx
    exact smul_reg (X:=DualMat n) ((hl x).pow n) (ht _ hx)
  · intro x hx
    exact ((hl x).pow (n+1)).mul ((ht _ hx).clm_apply contDiffAt_const)
  · intro x hx z hz
    have hi : (1:Mat n).PosDef := PosDef.one
    exact mul_pos (pow_pos (scale_pos x) _)
      (FullDisk.slot_pos hk hkn (hp _ hx).posSemidef hi (md_pos (hp _ hx) hi _) hz)
  · intro x hx M
    have hn := norm_pos_iff.mp (hR.trans_eq hx.symm)
    have he : conjugate (mirror x) (tensorMat g x) = tensorMat g x := by
      rw [tensorMat,height_boundary hg.robin hx,zero_smul,add_zero,map_smul,
        Hess_mirror hR hg.reg hg.robin hx]
    have hs := slot_mirror hn k (tensorMat g x) 1 M
    rw [he,mirror_one hn] at hs
    exact congrArg (scale x ^ n * ·) hs
  · exact fun hu hv => hg.symmetric hu hv hR hk hkn

theorem Definite.op_pos (hg : Definite R g) (hb : Definite R b)
    (hn : 0 < n) (k : ℕ) : Positive R (Qop k g b) := by
  intro x hx
  rw [op_eq,newton,slot_apply hn]
  refine mul_pos (pow_pos (scale_pos _) _) (mixedDiscriminant_pos_of_posDef (fun i => ?_))
  rw [Function.update_apply]
  split
  · exact hb _ hx
  rw [copies]
  split
  · exact hg _ hx
  exact PosDef.one

theorem Test.form_pos (hg : Test R g) (hu : Test R u) (hv : Test R v)
    (hR : 0 < R) (hn : 0 < n) (hp : Definite R g) (hs : Positive R u)
    (hd : Definite R v) (k : ℕ) : 0 < Qform R k g u v :=
  integral_pair_positive hR hu.reg.cont (hg.op_cont hv hn k) hs (hp.op_pos hd hn k)

end CapillaryCM.Alexandrov
