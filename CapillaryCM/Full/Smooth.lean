import CapillaryCM.Full.Pole

/-! # Regularity on the whole cap

Adapted from the smooth limit proofs in CapillaryLp for the full
Robin space, including the horizontal translation modes.
-/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.FullDisk

open CapillaryLp.DiskSpace

variable {n : ℕ} {R : ℝ} {α β : ℝ≥0} {x y : E n}

variable {k : ℕ} {a : ℝ} {g : E n → ℝ} {v : Solution n R α}

variable {p : ℝ} {φ : E n → ℝ}

theorem Level.replace (h : Level k a g v) {g' : E n → ℝ}
    (he : EqOn g' g (disk n R)) : Level k a g' v :=
  ⟨h.convex,h.pos,fun _ hx => (h.rhs _ hx).trans_eq (he hx).symm,
    fun _ hx => by rw [he hx,h.eq _ hx]⟩

theorem Level.smooth (h : Level k a g v) (hR : 0 < R) (hk : 1 ≤ k) (hkn : k ≤ n)
    (hα : 0 < α) (ha : α ≤ 1) (hp : 0 ≤ a)
    (hg : ContDiffOn ℝ ∞ g (disk n R)) :
    ContDiffOn ℝ ∞ (lift v) (disk n R) := by
  intro x hx
  by_cases hn : x = 0
  · subst x
    obtain ⟨f,hf,he⟩ := extend_disk hR hg
    exact (FullDisk.Interior.center hR hk hkn hα ha hp (h.replace he) hf).contDiffWithinAt
  exact h.noncentral hR hk hkn hg hα ha hx hn

end CapillaryLp.FullDisk
