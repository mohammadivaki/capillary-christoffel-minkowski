import CapillaryCM.VolumeSequence
import CapillaryCM.Homothety

/-! # Equality in the successive ratios in §5

The scaling identity specializes the argument in CapillaryLp.MixedCharacterization
to include the case of curves.
-/
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace CapillaryCM

open CapillaryLp

variable {n k : ℕ} {R : ℝ} {u v w₀ g f : E n → ℝ} {x y : E n}


open ConvexBody Function

variable {U V W A B : Caps (n+1) R} {i j : ℕ}

/-- Write the two varying arguments first, keeping the other n fixed. -/
theorem volumeSequence_pair (hR : 0 < R)
    {σ : Equiv.Perm (Fin (n+2))} {X : Fin (n+2) → Caps (n+1) R}
    (hm : triple (n+2) (k+1) j U V W ∘ σ =
      update (update X ⟨0,by omega⟩ A) ⟨1,by omega⟩ B) :
    ((↑(n+1):ℝ)+1) * volumeSequence k U V W j =
      mixedPair (Fin.tail (Fin.tail X)) A B := by
  let L : Caps (n+1) R → Solid (n+2) := fun D => solid R D.val
  have he : triple (n+2) (k+1) j (L U) (L V) (L W) =
      fun l => L (triple (n+2) (k+1) j U V W l) := by
    funext l
    unfold triple
    split_ifs <;> rfl
  have hc : update (update X ⟨0,by omega⟩ A) ⟨1,by omega⟩ B =
      Fin.cons A (Fin.cons B (Fin.tail (Fin.tail X))) := by
    have hh := mv_cons_update A B (X 0) (Fin.tail X 0) (Fin.tail (Fin.tail X))
    rw [Fin.cons_self_tail,Fin.cons_self_tail] at hh
    exact hh
  rw [volumeSequence,← mixedVolume_comp_perm _ σ,mixedPair_cons hR]
  congr 2
  rw [he]
  change (fun l => L ((triple (n+2) (k+1) j U V W ∘ σ) l)) = _
  rw [hm,hc,cons_map L,cons_map L]

theorem mixedPair_homothetic (hR : 0 < R) (X : Fin n → Caps (n+1) R) :
    mixedPair X U U * mixedPair X V V = mixedPair X U V ^ 2 ↔
      ∃ (c : ℝ) (L : E (n+1) →L[ℝ] ℝ), 0 < c ∧
        EqOn V.val (c • U.val + ⇑L) (disk (n+1) R) := by
  refine ⟨mixed_equality_all hR,?_⟩
  rintro ⟨c,L,hc,he⟩
  have ha := U.property.smul hc
  have hL : C2 R (⇑L) := fun _ _ => L.contDiff.contDiffAt
  have hh : C2 R (c • U.val + ⇑L) := fun _ hx => (ha.reg _ hx).add (hL _ hx)
  have hd (x) (hx : x ∈ disk (n+1) R) : Hess V.val x = c • Hess U.val x := by
    rw [disk_Hess_eq hR V.property.reg hh he hx,Hess_add (ha.reg _ hx) (hL _ hx),linear_hess,
      add_zero,Hess_smul (U.property.reg _ hx)]
  rw [mixedPair_scaled X V hd,mixedPair_comm hR X V U,mixedPair_scaled X U hd]
  ring

/-- Equality in any one of the successive ratio inequalities in §5. -/
theorem volumeSequence_equality (hR : 0 < R) (hkn : k ≤ n+1)
    (hi : 1 ≤ i) (hik : i ≤ k) (U V W : Caps (n+1) R) :
    let a := volumeSequence k U V W
    a (i+1) / a i = a i / a (i-1) ↔ Homothetic (solid R U.val) (solid R V.val) := by
  have hp := volumeSequence_pos hR (Nat.succ_pos n) k U V W
  obtain ⟨σ,X,h₁,h₂,h₃⟩ := triple_step (Nat.succ_le_succ hkn) hi (Nat.succ_le_succ hik) U V W
  dsimp only
  rw [solid_homothetic_iff (Nat.succ_pos n) hR U V,
    div_eq_div_iff (hp i (by omega)).ne' (hp (i-1) (by omega)).ne',← sq,
    ← mixedPair_homothetic hR (Fin.tail (Fin.tail X)),
    ← volumeSequence_pair hR h₃,← volumeSequence_pair hR h₁,← volumeSequence_pair hR h₂,
    mul_mul_mul_comm,mul_pow,← sq,mul_right_inj' (by positivity)]

/-- The equality condition for (5.2), after clearing the common denominator
and raising to the power k(k+1). -/
theorem volumeSequence_power (hR : 0 < R) (hk : 1 ≤ k) (hkn : k ≤ n)
    (U V W : Caps n R) :
    let a := volumeSequence k U V W
    a (k+1)^k * a 0 ≤ a k^(k+1) ∧
    (a (k+1)^k * a 0 = a k^(k+1) ↔
      Homothetic (solid R U.val) (solid R V.val)) := by
  obtain ⟨m,rfl⟩ : ∃ m, n = m+1 := ⟨n-1,by omega⟩
  have hp := volumeSequence_pos hR (hk.trans hkn) k U V W
  have h := volumeSequence_ratios hR hk hkn U V W
  refine ⟨(Ratios.root_iff hk hp).mp (volumeSequence_5_2 hR hk hkn U V W),?_,?_⟩
  · intro he
    exact (volumeSequence_equality hR hkn hk le_rfl U V W).mp (Ratios.last_eq hk hp h he)
  intro he
  exact Ratios.constant_product hp fun i hi hi' =>
    (volumeSequence_equality hR hkn hi hi' U V W).mpr he

end CapillaryCM
