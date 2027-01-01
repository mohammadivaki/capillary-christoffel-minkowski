import CapillaryCM.Full.SubspaceIFT
import CapillaryCM.Full.Restricted
import CapillaryCM.Full.Polynomial
import CapillaryCM.SignedRange

/-! # Local invertibility of the curvature map B₁ → B₂ -/
noncomputable section

open MeasureTheory Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.FullDisk

open CapillaryLp.DiskSpace
open Matrix
open scoped Matrix.Norms.Elementwise

variable {n k : ℕ} {R : ℝ} {α β : ℝ≥0} {x y : E n}
    {a : ℝ} {w₀ u v : Solution n R α} {z : Argument n R α}

open CapillaryCM (Balanced Steiner steiner_iff momentWeight momentWeight_cont)


def elementary (k : ℕ) (w₀ u : Solution n R α) := curvature k ((0,w₀),u)

theorem elementary_apply (hR : 0 < R) (k : ℕ) (w₀ u : Solution n R α)
    (p : disk n R) :
    (elementary k w₀ u).val p = mixedHess k (lift u) (lift w₀) p :=
  mixed_unrestricted hR k w₀ u p

theorem elementary_mem (hR : 0 < R) (hk : 1 ≤ k) (hkn : k ≤ n) (u : Solution n R α)
    (hw : Strict w₀) : elementary k w₀ u ∈ codomain n R α := by
  apply mem_codomain.mpr
  apply (CapillaryCM.balanced_robin hR (hk.trans hkn) hkn (lift_c2 hR u)
    (lift_robin hR u) hw.cap hw.pos).congr
  intro x hx
  rw [raw_apply _ hx,elementary_apply hR]

theorem elementary_deriv (k : ℕ) (w₀ : Solution n R α) (hu : Pos u) :
    HasStrictFDerivAt (elementary k w₀) (linearization k u w₀) u := by
  let z : Argument n R α := ((0,w₀),u)
  have hc : ContDiffAt ℝ ∞ (elementary k w₀) u :=
    (curvature_cd (z:=z) k hu).comp (f:=fun v => (z.1,v)) u
      (contDiffAt_const.prodMk contDiffAt_id)
  have hd : HasFDerivAt (elementary k w₀) (linearization k u w₀) u :=
    ((curvature_cd (z:=z) k hu).differentiableAt (by simp)).hasFDerivAt.comp
      (f:=fun v => (z.1,v)) u ((hasFDerivAt_const (𝕜:=ℝ) z.1 u).prodMk (hasFDerivAt_id _))
  exact hc.hasStrictFDerivAt hd (by simp)

theorem elementary_inverse_of_kernel (hR : 0 < R) (hα : 0 < α) (ha : α < 1)
    (hk : 1 ≤ k) (hkn : k ≤ n) (hu : Strict u) (hw : Strict w₀)
    (hs : Steiner R (lift u))
    (hker : CapillaryCM.HorizontalKernel R k (lift u) (lift w₀)) :
    InverseNear (domain n R α) (codomain n R α) (elementary k w₀) Strict
      ⟨u,mem_domain.mpr hs⟩ :=
  subspace_inverse (x:=⟨u,mem_domain.mpr hs⟩) (A:=domain n R α)
    (elementary_deriv k w₀ hu.pos) (restricted hR hk hkn hu hw) (fun _ => rfl)
    (restricted_bijective hR hα ha hk hkn hu hw hker)
    (strict_near hR hα hu) (fun v _ => elementary_mem hR hk hkn v hw)

/-- The inverse on the two subspaces for a general strictly convex reference function. -/
theorem elementary_inverse (hR : 0 < R) (hα : 0 < α) (ha : α < 1)
    (hk : 1 ≤ k) (hkn : k ≤ n) (hu : Strict u) (hw : Strict w₀)
    (hs : Steiner R (lift u)) :
    InverseNear (domain n R α) (codomain n R α) (elementary k w₀) Strict
      ⟨u,mem_domain.mpr hs⟩ :=
  elementary_inverse_of_kernel hR hα ha hk hkn hu hw hs
    (fun _ => CapillaryCM.lemma_5_4 hR (hk.trans hkn) hk hkn hu.cap hw.cap)

theorem elementary_open (hR : 0 < R) (hα : 0 < α) (ha : α < 1)
    (hk : 1 ≤ k) (hkn : k ≤ n) (hu : Strict u) (hw : Strict w₀)
    (hs : Steiner R (lift u))
    (hker : CapillaryCM.HorizontalKernel R k (lift u) (lift w₀)) :
    ∀ᶠ f in 𝓝 (elementary k w₀ u), f ∈ codomain n R α →
      ∃ v ∈ domain n R α, Strict v ∧ elementary k w₀ v = f :=
  (elementary_inverse_of_kernel hR hα ha hk hkn hu hw hs hker).range

end CapillaryLp.FullDisk
