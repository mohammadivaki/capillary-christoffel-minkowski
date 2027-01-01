import CapillaryCM.Steiner
import CapillaryCM.Full.Isomorphism

/-! # The Banach spaces B₁ and B₂ in §5

An affine potential u represents the support u/w. The right side in the
chart is the spherical datum multiplied by det(D²w) and divided by the
binomial coefficient. Thus the weights for the two constraints differ.
-/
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

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m : E n → ℝ} {F : X →L[ℝ] H n R α ℝ}

def momentSpace (F : X →L[ℝ] H n R α ℝ) (hm : ContinuousOn m (disk n R)) :
    Submodule ℝ X where
  carrier := {u | Balanced R (fun x => m x * raw (F u) x)}
  zero_mem' := by
    intro L
    simp [integralPair]
  add_mem' := by
    intro u v (hu : Balanced R (fun x => m x * raw (F u) x))
      (hv : Balanced R (fun x => m x * raw (F v) x))
    refine (hu.add hv (hm.mul (raw_cont _)) (hm.mul (raw_cont _))).congr ?_
    intro x _
    simp [raw_add,mul_add]
  smul_mem' := by
    intro t u (hu : Balanced R (fun x => m x * raw (F u) x))
    refine (hu.smul t).congr ?_
    intro x _
    simp [raw_smul,mul_left_comm]

theorem momentSpace_closed (F : X →L[ℝ] H n R α ℝ) (hm : ContinuousOn m (disk n R)) :
    IsClosed (momentSpace F hm : Set X) := by
  apply IsSeqClosed.isClosed
  intro U u hU hu
  have ht := (F.continuous.tendsto _).comp hu
  intro L
  let G (v : X) (x : E n) := L x * (m x * raw (F v) x)
  have hc : ContinuousOn (⇑L) (disk n R) := L.continuous.continuousOn
  have hi (v) : IntegrableOn (G v) (disk n R) volume :=
    (hc.mul (hm.mul (raw_cont _))).integrableOn_compact (disk_compact n R)
  have hl : Tendsto (fun i => ∫ x in disk n R, G (U i) x) atTop (𝓝 (∫ x in disk n R, G u x)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x => ‖L x‖ * (‖m x‖ * (‖F u‖+1))) (Eventually.of_forall fun i =>
        (hi (U i)).aestronglyMeasurable) ?_
      ((hc.norm.mul (hm.norm.mul continuousOn_const)).integrableOn_compact (disk_compact n R)) ?_
    · filter_upwards [ht.norm.eventually (gt_mem_nhds (lt_add_one _))] with i hi'
      filter_upwards [ae_restrict_mem (disk_compact n R).measurableSet] with x hx
      unfold G
      rw [norm_mul,norm_mul]
      gcongr
      exact (raw_bound _ hx).trans hi'.le
    filter_upwards [ae_restrict_mem (disk_compact n R).measurableSet] with x hx
    exact tendsto_const_nhds.mul (tendsto_const_nhds.mul ((raw_limit ht).tendsto_at hx))
  have hz (i) : (∫ x in disk n R, G (U i) x) = 0 := hU i L
  exact tendsto_nhds_unique hl (tendsto_const_nhds.congr (fun i => (hz i).symm))

def domain (n : ℕ) (R : ℝ) (α : ℝ≥0) : Submodule ℝ (Solution n R α) :=
  momentSpace value (momentWeight_cont _ _)

def codomain (n : ℕ) (R : ℝ) (α : ℝ≥0) : Submodule ℝ (Target n R α) :=
  momentSpace (target n R α).subtypeL (m:=fun _ => 1) continuousOn_const

abbrev B₁ (n : ℕ) (R : ℝ) (α : ℝ≥0) := ↥(domain n R α)
abbrev B₂ (n : ℕ) (R : ℝ) (α : ℝ≥0) := ↥(codomain n R α)

instance (n : ℕ) (R : ℝ) (α : ℝ≥0) : CompleteSpace (B₁ n R α) :=
  (momentSpace_closed value (momentWeight_cont n R)).completeSpace_coe

instance (n : ℕ) (R : ℝ) (α : ℝ≥0) : CompleteSpace (B₂ n R α) :=
  (momentSpace_closed (target n R α).subtypeL (m:=fun _ => 1) continuousOn_const).completeSpace_coe

theorem mem_domain : u ∈ domain n R α ↔ Steiner R (lift u) := by
  change Balanced R (fun x => momentWeight x * raw (value u) x) ↔ _
  rw [← steiner_iff]
  exact ⟨fun h => h.congr (lift_in _).symm,fun h => h.congr (lift_in _)⟩

theorem mem_codomain {f : Target n R α} :
    f ∈ codomain n R α ↔ Balanced R (raw f.val) := by
  change Balanced R (fun x => 1 * raw f.val x) ↔ _
  simp

end CapillaryLp.FullDisk
