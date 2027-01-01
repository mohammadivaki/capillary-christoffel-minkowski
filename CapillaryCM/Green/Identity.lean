import CapillaryCM.Green.SmoothLimit

/-! # Green’s identity for capillary functions of class C²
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

theorem tensor_cont (hu : C2 R u) : ContinuousOn (tensorMat u) (disk n R) :=
  fun _ hx => (tensorMat_cont (hu _ hx)).continuousWithinAt

theorem interiorTerm_cont (hn : 0 < n) (k : ℕ) (hg : C2 R g) (hu : C2 R u) (hv : C2 R v) :
    ContinuousOn (interiorTerm k g u v) (disk n R) :=
  (((scale_smooth n).continuous.pow (n+1)).continuousOn).mul
    ((hv.cont.mul (DiskSpace.slot_cont hn k (tensor_cont hg) continuousOn_const (tensor_cont hu))).sub
      (hu.cont.mul (DiskSpace.slot_cont hn k (tensor_cont hg) continuousOn_const (tensor_cont hv))))

set_option maxHeartbeats 900000 in
theorem rimTerm_cont (hR : 0 < R) (hk : 1 ≤ k) (hkn : k ≤ n) (hg : C3 R g)
    (hu : C2 R u) (hv : C2 R v) : Continuous (rimTerm R k g u v) := by
  refine continuous_iff_continuousAt.mpr fun a => ?_
  have hx := mem_disk.mpr (sphere_mul (a:=a) hR).le
  have hh := (flux_reg hk hkn (hg _ hx) (hu _ hx) (hv _ hx)).continuousAt
  have ha : ContinuousAt (fun z : sphere (0:E n) 1 => R • (z:E n)) a :=
    (continuous_subtypeVal.const_smul R).continuousAt
  have hb : ContinuousAt (fun z : sphere (0:E n) 1 => (z:E n)) a := continuous_subtypeVal.continuousAt
  have hd : ContinuousAt (fun z : sphere (0:E n) 1 => flux k g u v (R • (z:E n))) a :=
    hh.comp (f := fun z : sphere (0:E n) 1 => R • (z:E n)) ha
  exact hd.inner hb

theorem green_formula (hR : 0 < R) (hk : 1 ≤ k) (hkn : k ≤ n) (hg : ContDiff ℝ 2 g)
    (hu : C2 R u) (hv : C2 R v) :
    ∫ x in disk n R, interiorTerm k g u v x =
      R ^ (n-1) * ∫ a, rimTerm R k g u v a ∂(volume : Measure (E n)).toSphere := by
  obtain ⟨G₀,ha⟩ := approximate R hg
  have hn : 0 < n := by omega
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have hs (i : ℕ) : C3 R (G₀ i) := fun _ _ => (ha.smooth i).contDiffAt.of_le (by simp)
  have hc := (disk_compact n R).measurableSet
  have : IsFiniteMeasure (volume.restrict (disk n R)) :=
    isFiniteMeasure_restrict.mpr (disk_compact n R).measure_lt_top.ne
  have hi := (ha.inside hg hn k hu hv).integral (μ:=volume.restrict (disk n R))
    (disk_compact n R) (fun i => (interiorTerm_cont hn k (hs i).c2 hu hv).aestronglyMeasurable hc)
    (ae_restrict_mem hc)
  have hb := (ha.rim hg hn hR k hu hv).integral (μ:=(volume : Measure (E n)).toSphere)
    isCompact_univ (fun i => (rimTerm_cont hR hk hkn (hs i) hu hv).aestronglyMeasurable)
    (Eventually.of_forall (fun _ => mem_univ _))
  apply tendsto_nhds_unique hi
  exact (hb.const_mul (R^(n-1))).congr'
    (Eventually.of_forall fun i => (divergence_formula hR hk hkn (hs i) hu hv).symm)

theorem green_robin (hR : 0 < R) (hk : 1 ≤ k) (hkn : k ≤ n) (hg : ContDiff ℝ 2 g)
    (hu : C2 R u) (hv : C2 R v) (hr : Robin R g) (hu' : Robin R u) (hv' : Robin R v) :
    ∫ x in disk n R, interiorTerm k g u v x = 0 := by
  rw [green_formula hR hk hkn hg hu hv]
  simp only [rimTerm_zero hR (fun _ _ => hg.contDiffAt) hr hu' hv',integral_zero,mul_zero]

end CapillaryCM.Round
