import CapillaryCM.LogConcavity
import CapillaryLp.SolidBoundary
import CapillaryCM.LocalAF

/-! # Log-concavity in the order of the mixed volumes in §5
-/
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace CapillaryCM

open CapillaryLp

variable {n k : ℕ} {R : ℝ} {u v w₀ g f : E n → ℝ} {x y : E n}


open ConvexBody Function

variable {U V W : Caps n R} {i : ℕ}

/-- The sequence aᵢ in §5. There are i copies of the first body,
k + 1 - i of the second, and n - k of the reference cap. -/
def volumeSequence (k : ℕ) (U V W : Caps n R) (i : ℕ) : ℝ :=
  mixedVolume (triple (n+1) (k+1) i (solid R U.val) (solid R V.val) (solid R W.val))

theorem volumeSequence_pos (hR : 0 < R) (hn : 0 < n) (k : ℕ) (U V W : Caps n R) :
    Ratios.PositiveTerms (volumeSequence k U V W) k := by
  intro i _
  apply mixedVolume_pos_of_nonempty_interior
  intro l
  unfold triple
  split
  · exact U.property.nonempty_interior hn hR
  split
  · exact V.property.nonempty_interior hn hR
  · exact W.property.nonempty_interior hn hR

theorem volumeSequence_ratios (hR : 0 < R) (hk : 1 ≤ k) (hkn : k ≤ n) (U V W : Caps n R) :
    Ratios.Decreasing (volumeSequence k U V W) k :=
  Ratios.decreasing (volumeSequence_pos hR (hk.trans hkn) k U V W)
    fun _ hi hi' => af_triple (Nat.succ_le_succ hkn) hi (Nat.succ_le_succ hi') _ _ _

theorem volumeSequence_5_2 (hR : 0 < R) (hk : 1 ≤ k) (hkn : k ≤ n) (U V W : Caps n R) :
    let a := volumeSequence k U V W
    (a (k+1) / a 0) ^ (1 / ((k:ℝ)+1)) ≤ (a k / a 0) ^ (1 / (k:ℝ)) :=
  Ratios.eq_5_2 hk (volumeSequence_pos hR (hk.trans hkn) k U V W)
    (volumeSequence_ratios hR hk hkn U V W)

theorem volumeSequence_zero (k : ℕ) (U V W : Caps n R) :
    volumeSequence k U V W 0 = mixedVolume (Fin.cons (solid R V.val)
      (copies n k (solid R V.val) (solid R W.val))) := by
  rw [volumeSequence,triple_zero,copies_succ]

theorem volumeSequence_last (k : ℕ) (U V W : Caps n R) :
    volumeSequence k U V W (k+1) = mixedVolume (Fin.cons (solid R U.val)
      (copies n k (solid R U.val) (solid R W.val))) := by
  rw [volumeSequence,triple_full,copies_succ]

theorem volumeSequence_k (hkn : k ≤ n) (U V W : Caps n R) :
    volumeSequence k U V W k = mixedVolume (Fin.cons (solid R V.val)
      (copies n k (solid R U.val) (solid R W.val))) := by
  let j : Fin (n+1) := ⟨k,by omega⟩
  rw [volumeSequence,← mixedVolume_comp_perm _ (Equiv.swap 0 j)]
  apply congrArg mixedVolume
  funext l
  cases l using Fin.cases with
  | zero =>
    simp [Equiv.swap_apply_left,j,triple]
  | succ l =>
    by_cases he : l.succ = j
    · have h : l.val + 1 = k := congrArg Fin.val he
      simp only [comp_apply,he,Equiv.swap_apply_right,triple,Fin.val_zero]
      rw [← he,Fin.cons_succ,copies]
      split_ifs <;> first | rfl | omega
    rw [comp_apply,Equiv.swap_apply_of_ne_of_ne l.succ_ne_zero he,Fin.cons_succ]
    have h : l.val+1 ≠ k := fun hh => he (Fin.ext hh)
    simp only [triple,copies,Fin.val_succ]
    split_ifs <;> first | rfl | omega

end CapillaryCM
