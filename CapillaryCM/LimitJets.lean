import CapillaryCM.LimitEquation

/-! # Uniform convergence of the support functions and their first two derivatives
-/
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace CapillaryCM

open CapillaryLp

variable {n k : ℕ} {R : ℝ} {u v w₀ g f : E n → ℝ} {x y : E n}


open scoped NNReal
open CapillaryLp.DiskSpace (raw raw_limit)
variable {U : ℕ → E n → ℝ} {β : ℝ≥0} {z : FullDisk.Solution n R β}
    {V : ℕ → FullDisk.Solution n R β}

/-- We measure C² convergence in the affine chart of the cap. -/
structure Converges (R : ℝ) (U : ℕ → E n → ℝ) (u : E n → ℝ) : Prop where
  value : TendstoUniformlyOn U u atTop (disk n R)
  gradient : TendstoUniformlyOn (fun i => fderiv ℝ (U i)) (fderiv ℝ u) atTop (disk n R)
  hessian : TendstoUniformlyOn (fun i => D2 (U i)) (D2 u) atTop (disk n R)

theorem Converges.subsequence (h : Converges R U u) {w : ℕ → ℕ} (hw : StrictMono w) :
    Converges R (U ∘ w) u :=
  ⟨h.value.comp_tendsto hw.tendsto_atTop,h.gradient.comp_tendsto hw.tendsto_atTop,
    h.hessian.comp_tendsto hw.tendsto_atTop⟩

theorem Converges.congr (h : Converges R U u) (hR : 0 < R) (hu : C2 R u)
    (hv : C2 R v) (he : EqOn u v (disk n R)) : Converges R U v :=
  ⟨h.value.congr_right he,h.gradient.congr_right
    (fun _ hx => disk_deriv_eq hR hx (hu.diff hx) (hv.diff hx) he),
    h.hessian.congr_right (EK.D2_eq hR hu hv he)⟩

theorem Converges.even (h : Converges R U u) (hh : ∀ i, EvenOn R (U i)) : EvenOn R u := by
  intro x hx
  exact tendsto_nhds_unique (h.value.tendsto_at (show -x ∈ disk n _ by simpa using hx))
    ((h.value.tendsto_at hx).congr fun i => (hh i x hx).symm)

theorem convergence_of_jets (hR : 0 < R) (hu : ∀ i, C2 R (U i))
    (he : ∀ i, EqOn (FullDisk.lift (V i)) (U i) (disk n R))
    (hv : Tendsto V atTop (𝓝 z)) : Converges R U (FullDisk.lift z) := by
  have hc := FullDisk.lift_c2 (n:=n) (α:=β) hR
  constructor
  · have hh := raw_limit ((FullDisk.value.continuous.tendsto _).comp hv)
    exact (hh.congr (Eventually.of_forall fun i => (FullDisk.lift_in _).symm.trans (he i))).congr_right
      (FullDisk.lift_in _).symm
  · have hh := raw_limit ((FullDisk.grad.continuous.tendsto _).comp hv)
    refine (hh.congr ?_).congr_right (FullDisk.first_in hR _).symm
    exact Eventually.of_forall fun i => (FullDisk.first_in hR _).symm.trans
      (fun _ hx => disk_deriv_eq hR hx ((hc _).diff hx) ((hu i).diff hx) (he i))
  have hh := raw_limit ((FullDisk.hess.continuous.tendsto _).comp hv)
  refine (hh.congr ?_).congr_right (FullDisk.second_in hR _).symm
  exact Eventually.of_forall fun i => (FullDisk.second_in hR _).symm.trans
    (EK.D2_eq hR (hc _) (hu i) (he i))

end CapillaryCM
