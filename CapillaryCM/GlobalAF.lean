import CapillaryCM.RatioEquality

/-! # From (5.2) to the integral inequality
-/
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace CapillaryCM

open CapillaryLp

variable {n k : ℕ} {R : ℝ} {u v w₀ g f : E n → ℝ} {x y : E n}


open ConvexBody

theorem volumeTerm_eq (hR : 0 < R) (hn : 0 < n) (k : ℕ) (U V W : Caps n R) :
    (n+1:ℝ) * mixedVolume (Fin.cons (solid R V.val)
      (copies n k (solid R U.val) (solid R W.val))) =
    integralPair R V.val (mixedHess k U.val W.val) := by
  have he := mixed_integral_general hn hR V.property (copies n k U W)
  have hc : (fun i => solid R ((copies n k U W) i).val) =
      copies n k (solid R U.val) (solid R W.val) := by
    funext i
    unfold copies
    split <;> rfl
  have hd : mixedDensity (copies n k U W) = mixedHess k U.val W.val := by
    funext x
    unfold mixedDensity mixedHess md
    apply congrArg Matrix.mixedDiscriminant
    funext i
    unfold copies
    split <;> rfl
  rw [mixedSolid,firstMV,hc,mixedIntegral,hd] at he
  exact he.symm

theorem mixed_integral_pos (hR : 0 < R) (hk : 1 ≤ k) (hkn : k ≤ n)
    (U V : Caps n R) (hw : Cap R w₀) :
    0 < integralPair R V.val (mixedHess k U.val w₀) := by
  let W : Caps n R := ⟨w₀,hw⟩
  have hn := hk.trans hkn
  change 0 < integralPair R V.val (mixedHess k U.val W.val)
  rw [← volumeTerm_eq hR hn k U V W,← volumeSequence_k hkn U V W]
  exact mul_pos (by positivity) (volumeSequence_pos hR hn k U V W k (by omega))

/-- The integral form of (5.2), raised to the power k+1. Both supports
may change sign. The identity for mixed volumes requires no translation. -/
theorem mixed_integral_power (hR : 0 < R) (hk : 1 ≤ k) (hkn : k ≤ n)
    (U V : Caps n R) (hw : Cap R w₀) :
    integralPair R U.val (mixedHess k U.val w₀) ^ k * integralPair R V.val (mixedHess k V.val w₀) ≤
      integralPair R V.val (mixedHess k U.val w₀) ^ (k+1) ∧
    (integralPair R U.val (mixedHess k U.val w₀) ^ k * integralPair R V.val (mixedHess k V.val w₀) =
      integralPair R V.val (mixedHess k U.val w₀) ^ (k+1) ↔
      ∃ (a : ℝ) (L : E n →L[ℝ] ℝ), 0 < a ∧ EqOn V.val (a • U.val + ⇑L) (disk n R)) := by
  let W : Caps n R := ⟨w₀,hw⟩
  have hn := hk.trans hkn
  have hpos : 0 < (n+1:ℝ) ^ (k+1) := by positivity
  have hscale (A B : ℝ) : ((n+1:ℝ) * A) ^ k * ((n+1:ℝ) * B) =
      (n+1:ℝ) ^ (k+1) * (A ^ k * B) := by rw [mul_pow,pow_succ]; ring
  have hi := volumeSequence_power hR hk hkn U V W
  dsimp only at hi
  rw [volumeSequence_last,volumeSequence_zero,volumeSequence_k hkn,
    solid_homothetic_iff hn hR U V] at hi
  rw [← volumeTerm_eq hR hn k U U W,← volumeTerm_eq hR hn k V V W,
    ← volumeTerm_eq hR hn k U V W,hscale,mul_pow, mul_le_mul_iff_right₀ hpos,
    mul_right_inj' hpos.ne']
  exact hi

end CapillaryCM
