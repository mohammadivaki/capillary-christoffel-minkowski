import CapillaryCM.Holder.Curvature
import CapillaryCM.Full.Local

/-! # The local inverse with both moment conditions
-/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.FullDisk

open CapillaryLp.DiskSpace
open Matrix
open scoped Matrix.Norms.Elementwise

variable {n k m : ℕ} {R : ℝ} {α β : ℝ≥0} {x y : E n}
    {a : ℝ} {w₀ u v : Solution n R α} {z : Argument n R α}

    {M : HolderModel n R α (m+2) ℝ} {N : HolderModel n R α m ℝ}

open CapillaryCM (Steiner momentWeight_cont HorizontalKernel)
open CapillaryCM.Holder (RobinSpace)

theorem robinSpace (n : ℕ) (hr : RangeCondition R α) :
    RobinSpace R α (value (n:=n)) lift := by
  refine ⟨lift_in,lift_c2 hr.pos,lift_robin hr.pos,fun v => ?_⟩
  exact Regular.of_hess hr.high.le (lift_c2 hr.pos v) (D2_holds hr.pos v)

abbrev sourceSpace (M : HolderModel n R α (m+2) ℝ) :=
  CapillaryCM.Holder.space (domain n R α) value M

abbrev targetSpace (N : HolderModel n R α m ℝ) :=
  CapillaryCM.Holder.space (codomain n R α) (target n R α).subtypeL N

theorem inverse_of_kernel (N : HolderModel n R α m ℝ)
    (hr : RangeCondition R α) (hk : 1 ≤ k) (hkn : k ≤ n)
    (p : sourceSpace M) (hu : Strict p.val.1) (hw : Strict w₀)
    (hg : Regular R α (m+2) (lift w₀))
    (hker : HorizontalKernel R k (lift p.val.1) (lift w₀)) :
    ∃ G : M.Carrier → N.Carrier, ContDiff ℝ ∞ G ∧
      (∀ a, ∀ q : disk n R, CapillaryCM.Holder.eval N q (G a) =
        md k (CapillaryCM.Holder.hessian M a q) (Hess (lift w₀) q)) ∧
      InverseNear (sourceSpace M) (targetSpace N) (Prod.map (elementary k w₀) G)
        (fun v => Strict v.1) p := by
  have hs : IsClosed (domain n R α : Set (Solution n R α)) :=
    momentSpace_closed value (momentWeight_cont _ _)
  have ht : IsClosed (codomain n R α : Set (Target n R α)) :=
    momentSpace_closed (target n R α).subtypeL (m:=fun _ => 1) continuousOn_const
  exact (robinSpace n hr).inverse (D:=(target n R α).subtypeL) (z:=p) N hr hk hkn hs ht
    hu.cap hw.cap hg (elementary_deriv k w₀ hu.pos) (strict_near hr.pos hr.low hu)
    (fun v _ => elementary_mem hr.pos hk hkn v hw)
    (elementary_apply hr.pos k w₀)
    (linearization_apply hr.pos hkn hu.pos w₀) (restricted hr.pos hk hkn hu hw)
    (fun _ => rfl) (restricted_bijective hr.pos hr.low hr.high hk hkn hu hw hker)

theorem moment_inverse (N : HolderModel n R α m ℝ)
    (hr : RangeCondition R α) (hk : 1 ≤ k) (hkn : k ≤ n)
    (p : sourceSpace M) (hu : Strict p.val.1) (hw : Strict w₀)
    (hg : Regular R α (m+2) (lift w₀)) :
    ∃ G : M.Carrier → N.Carrier,
      InverseNear (sourceSpace M) (targetSpace N) (Prod.map (elementary k w₀) G)
        (fun v => Strict v.1) p := by
  obtain ⟨G,_,_,hi⟩ := inverse_of_kernel N hr hk hkn p hu hw hg
    (fun _ => CapillaryCM.lemma_5_4 hr.pos (hk.trans hkn) hk hkn hu.cap hw.cap)
  exact ⟨G,hi⟩

end CapillaryLp.FullDisk
