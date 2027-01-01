import CapillaryCM.LimitEquation

/-! # Regularity of a strict solution from the implicit function theorem

Smooth data make the set of parameters independent of the order m and
the exponent α in the Hölder spaces.
-/
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace CapillaryCM

open CapillaryLp

variable {n k : ℕ} {R : ℝ} {u v w₀ g f : E n → ℝ} {x y : E n}


open scoped NNReal Matrix.Norms.Elementwise
variable {α : ℝ≥0} {φ : E n → ℝ}

theorem cap_congr (hR : 0 < R) (hv : Cap R v) (hu : C2 R u) (he : EqOn u v (disk n R)) :
    Cap R u := by
  refine ⟨hu,fun x hx a ha => ?_,fun x hx => ?_⟩
  · rw [EK.D2_eq hR hu hv.reg he hx]
    exact hv.pos _ hx a ha
  have hm := mem_disk.mpr hx.le
  rw [disk_deriv_eq hR hm (hu.diff hm) (hv.reg.diff hm) he,he hm,hv.robin x hx]

theorem strict_solution (hR : 0 < R) (hkn : k ≤ n)
    (hv : Cap R v) (hs : ContDiffOn ℝ ∞ v (disk n R))
    (hf : EqOn (area k v) (weight k 0 φ) (disk n R)) :
    ∃ u, ContDiff ℝ ∞ u ∧ Solution R k φ u ∧ EqOn u v (disk n R) := by
  obtain ⟨u,hu,he⟩ := extend_disk hR hs
  have hu' := cap_congr hR hv (fun _ _ => hu.contDiffAt.of_le (by simp)) he
  refine ⟨u,hu,⟨fun _ _ => hu.contDiffAt,hu',?_⟩,he⟩
  intro x hx
  apply (area_eq_iff hkn).mp
  have hc : area k u x = area k v x := by
    rw [area,area,mixedHess,mixedHess,disk_Hess_eq hR hu'.reg hv.reg he hx]
  exact hc.trans (hf hx)

theorem normalized_strict (hR : 0 < R) (hk : 1 ≤ k) (hkn : k ≤ n)
    (hα : 0 < α) (ha : α ≤ 1) (hs : Smooth R φ)
    {w : FullDisk.Solution n R α} (hw : FullDisk.Strict w)
    (hb : Steiner R (FullDisk.lift w)) (he : FullDisk.Level k 0 (weight k 0 φ) w) :
    Attained R k φ := by
  have hc := he.smooth hR hk hkn hα ha le_rfl (DiskSpace.smooth_weight hkn hs _)
  have hd : EqOn (area k (FullDisk.lift w)) (weight k 0 φ) (disk n R) :=
    fun x hx => by rw [he.eq x hx,Real.rpow_zero,mul_one]
  obtain ⟨u,_,hu,hv⟩ := strict_solution hR hkn hw.cap hc hd
  exact ⟨u,hu,hb.congr hv.symm⟩

theorem attained_iff_regular (hR : 0 < R) (hk : 1 ≤ k) (hkn : k ≤ n)
    (hα : 0 < α) (ha : α ≤ 1) (hs : Smooth R φ) (hp : Positive R φ) (m : ℕ) :
    Attained R k φ ↔ ∃ u : E n → ℝ, DiskSpace.Regular R α (m+2) u ∧
      Cap R u ∧ Steiner R u ∧ EqOn (sigma k u) φ (disk n R) := by
  constructor
  · rintro ⟨u,hu⟩
    exact ⟨u,DiskSpace.regular_smooth ha hu.smooth _,hu.cap,hu.steiner,hu.equation⟩
  rintro ⟨u,hr,hu,hb,he⟩
  have h₁ : DiskSpace.Regular R α (m+1) (fderiv ℝ u) :=
    hr.derivative hR (fun _ hx => (hu.reg.diff hx).hasFDerivAt.hasFDerivWithinAt)
  have h₂ : DiskSpace.Regular R α m (D2 u) :=
    h₁.derivative hR (fun _ hx => (hu.reg.diffD hx).hasFDerivAt.hasFDerivWithinAt)
  obtain ⟨_,hd⟩ := h₂.holds
  obtain ⟨v,hv⟩ := FullDisk.bundle ha hu.reg hu.robin hd
  have hpos := steiner_positive (hk.trans hkn) hR hu hb
  have hv' := FullDisk.strict_of_eq hR hu hpos hv
  refine normalized_strict hR hk hkn hα ha hs hv' (hb.congr hv.symm)
    ⟨?_,hv'.pos,DiskSpace.weight_pos hkn hp _,?_⟩
  · intro x hx b
    by_cases hz : b = 0
    · simp [hz]
    exact (hv'.cap.pos _ hx b hz).le
  intro x hx
  have hh : area k (FullDisk.lift v) x = area k u x := by
    rw [area,area,mixedHess,mixedHess,disk_Hess_eq hR hv'.cap.reg hu.reg hv hx]
  rw [hh,(area_eq_iff hkn).mpr (he hx),Real.rpow_zero,mul_one]

end CapillaryCM
