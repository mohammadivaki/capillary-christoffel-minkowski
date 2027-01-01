import CapillaryCM.Full.Curvature

/-! # The mixed Hessian on the whole Robin space

At exponent zero the operator is polynomial in the second derivatives.
The input may change sign or vanish.
-/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

namespace CapillaryLp.DiskSpace

variable {n : ℕ} {R : ℝ} {α : ℝ≥0}

def mixedEntries (k : ℕ) (d : Entries n) :=
  md k (matOf n d.2.2.2) (matOf n d.1.2)

theorem mixedEntries_cd (k : ℕ) : ContDiff ℝ ∞ (mixedEntries (n:=n) k) :=
  contDiff_iff_contDiffAt.mpr fun z =>
    md_cd ((matOf n).contDiff.contDiffAt.comp z contDiffAt_snd.snd.snd)
      ((matOf n).contDiff.contDiffAt.comp z contDiffAt_fst.snd) k

theorem post_zero (k : ℕ) (f : H n R α (Entries n)) (hf : ∀ p : disk n R, (f p).1.1 = 0)
    (p : disk n R) : post (densityF k) f p = densityF k (f p) := by
  have ha (p : disk n R) : SmoothNear (mixedEntries k) (f p) :=
    Eventually.of_forall fun _ => (mixedEntries_cd k).contDiffAt
  have he (q : disk n R) : post (mixedEntries k) f q = densityF k (f q) := by
    rw [(post_smooth ha).2.self_of_nhds q,densityF,hf q,neg_zero,Real.rpow_zero,one_mul]
    rfl
  rw [post_eq he]
  exact he p

theorem even_elementary (hR : 0 < R) (k : ℕ) (w₀ u : Solution n R α) (p : disk n R) :
    (curvature k ((0,w₀),u)).val p = mixedHess k (lift u) (lift w₀) p := by
  let z : Argument n R α := ((0,w₀),u)
  have he (q : disk n R) : post (densityF k) (collectL z) q = density k z q :=
    (post_zero k _ (fun r => by rw [collectL_apply]) q).trans (densityF_apply hR k z q)
  have hh := project_eq he (density_even hR k z) p
  simpa only [curvature,density,z,neg_zero,Real.rpow_zero,one_mul] using hh

end CapillaryLp.DiskSpace

namespace CapillaryLp.FullDisk

open CapillaryLp.DiskSpace

variable {n : ℕ} {R : ℝ} {α : ℝ≥0}

theorem mixed_unrestricted (hR : 0 < R) (k : ℕ) (w₀ u : Solution n R α) (p : disk n R) :
    (curvature k ((0,w₀),u)).val p = mixedHess k (lift u) (lift w₀) p := by
  let z : Argument n R α := ((0,w₀),u)
  have hh : ∀ r : disk n R, (collectL z r).1.1 = 0 := fun r => by rw [collectL_apply]
  have he : post (densityF k) (collectL z) p = density k z p :=
    (post_zero k (collectL z) hh p).trans (densityF_apply hR k z p)
  change post (densityF k) (collectL z) p = _
  rw [he,density]
  simp [z]

end CapillaryLp.FullDisk
