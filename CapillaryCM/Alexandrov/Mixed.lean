import CapillaryCM.Green.Identity
import CapillaryLp.MixedEquality

/-! # The mixed discriminant with two distinguished entries
-/
noncomputable section

open Set Metric Filter Topology MeasureTheory TauCeti
open scoped NNReal RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryCM.Alexandrov

open CapillaryLp CapillaryLp.DiskSpace

variable {n k m j : ℕ} {R : ℝ} {α : ℝ≥0} {x y : E n}
    {u v w₀ f : E n → ℝ} {b d g w : E n → ℝ} {A B : E n → DualMat n} {t : ℝ}

open Matrix Function CapillaryCM.Round

variable {H G D Y : Mat n}

def tailMatrices (m : ℕ) (H : Mat n) (i : Fin (n-2)) :=
  copies n (m+1) H 1 (nextTwo i)

def two (m : ℕ) (H D Y : Mat n) :=
  mixedDiscriminant (mdTuple D Y (tailMatrices m H))

theorem two_symm (hn : 2 ≤ n) (m : ℕ) (H D Y : Mat n) :
    two m H D Y = two m H Y D :=
  mixedDiscriminant_mdTuple_swap hn _ _ _

theorem two_update (hm : 1 ≤ m) (hmn : m < n) (H D Y : Mat n)
    {i : Fin n} (hi : 0 < i.val) (hi' : i.val ≤ m) :
    mixedDiscriminant (update (update (copies n (m+1) H 1) ⟨0,by omega⟩ D) i Y) = two m H D Y := by
  let j : Fin n := ⟨1,by omega⟩
  let X := update (copies n (m+1) H 1) ⟨0,by omega⟩ D
  have he : X i = X j := by
    have hz : i ≠ ⟨0,by omega⟩ := fun h => by have := congrArg Fin.val h; simp at this; omega
    simp [X,j,update_of_ne hz,copies,show i.val < m+1 by omega,show m ≠ 0 by omega]
  rw [slot_swap he,md_update (by omega)]
  rfl

theorem two_identity (hk : 1 ≤ k) (hkn : k < n) (H D : Mat n) :
    two k H D 1 = newton k H D := by
  let i : Fin n := ⟨k,hkn⟩
  rw [← two_update hk hkn H D 1 (i:=i) hk le_rfl,newton,slot_apply (by omega)]
  refine congrArg mixedDiscriminant (funext fun j => ?_)
  by_cases hj : j = i
  · simp [hj,i,copies,show k ≠ 0 by omega]
  rw [update_of_ne hj]
  by_cases hz : j = ⟨0,by omega⟩
  · simp [hz]
  have hne : j.val ≠ k := fun he => hj (Fin.ext he)
  rw [update_of_ne hz,update_of_ne hz]
  simp only [copies,show j.val < k+1 ↔ j.val < k by omega]

theorem two_top (hn : 2 ≤ n) (H D : Mat n) :
    two (n-1) H D H = newton n H D := by
  let i : Fin n := ⟨1,by omega⟩
  rw [← two_update (by omega : 1 ≤ n-1) (by omega) H D H (i:=i) (by simp [i]) (by simp [i]; omega),
    Nat.sub_add_cancel (by omega),newton,slot_apply (by omega)]
  refine congrArg mixedDiscriminant (funext fun j => ?_)
  by_cases hj : j = i
  · simp [hj,i]
  exact update_of_ne hj _ _

theorem two_bound (hn : 2 ≤ n) (hh : H.PosDef) (hg : G.PosDef)
    (hd : D.IsHermitian) (m : ℕ) :
    two m H D D * two m H G G ≤ two m H D G ^ 2 ∧
    (two m H D D * two m H G G = two m H D G ^ 2 → ∃ c : ℝ, D = c • G) := by
  have hp (i : Fin (n-2)) : (tailMatrices m H i).PosDef := by
    rw [tailMatrices,copies]
    split
    · exact hh
    exact PosDef.one
  exact ⟨mixedDiscriminant_mdTuple_mul_le_sq_of_posSemidef hn hd.isSymm hg.posSemidef
    (fun i => (hp i).posSemidef),
    (mixedDiscriminant_mdTuple_mul_eq_sq_iff hn hd.isSymm hg hp).mp⟩

end CapillaryCM.Alexandrov
