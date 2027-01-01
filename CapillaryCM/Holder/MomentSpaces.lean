import CapillaryCM.Holder.Range
import CapillaryCM.Holder.Moment

/-! # The two spaces with vanishing first moments
-/
noncomputable section

open Set Metric Filter Topology MeasureTheory TauCeti
open scoped NNReal RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryCM.Holder

open CapillaryLp CapillaryLp.DiskSpace

variable {n k m j : ℕ} {R : ℝ} {α : ℝ≥0} {x y : E n}
    {u v w₀ f : E n → ℝ} {a b : E n} {A : E n → DualMat n}

open CapillaryLp.Wide (unitCap zeta_bijective)
open Round (AffineRep CapillaryFunction)
variable {θ : ℝ} {σ Φ : E (n+1) → ℝ} {C : Condition n}

variable {M : HolderModel n (Real.tan θ) α (m+2) ℝ} {N : HolderModel n (Real.tan θ) α m ℝ}

abbrev momentSupport (p : FullDisk.sourceSpace M) := source FullDisk.lift p

abbrev momentDatum (k : ℕ) (p : FullDisk.targetSpace N) := datum k p

theorem moment_domain (M : HolderModel n (Real.tan θ) α (m+2) ℝ)
    (hθ : Acute θ) (hr : RangeCondition (Real.tan θ) α) :
    CapSpace θ (B₁ θ m α (BalancedOnCap θ)) (momentSupport (M:=M)) := by
  have hs : IsClosed (FullDisk.domain n (Real.tan θ) α :
      Set (FullDisk.Solution n (Real.tan θ) α)) :=
    FullDisk.momentSpace_closed FullDisk.value (momentWeight_cont _ _)
  refine domain hθ hr.low hr.high.le hs (FullDisk.robinSpace n hr)
    (fun _ _ => FullDisk.solution_ext hr.pos) ?_ ?_
  · intro σ p he hp
    exact (he.balanced hθ (FullDisk.lift_c2 hr.pos _)).mpr (FullDisk.mem_domain.mp hp)
  intro u hu hb hd σ he hc
  obtain ⟨_,hh⟩ := (hd.hess hr.pos hu).holds
  obtain ⟨p,hp⟩ := FullDisk.bundle hr.high.le hu hb hh
  exact ⟨p,FullDisk.mem_domain.mpr (((he.balanced hθ hu).mp hc).congr hp.symm),hp⟩

theorem moment_target (N : HolderModel n (Real.tan θ) α m ℝ)
    (hθ : Acute θ) (hr : RangeCondition (Real.tan θ) α) (hk : k ≤ n) :
    CapSpace θ (B₂ θ m α (BalancedOnCap θ)) (momentDatum (N:=N) k) := by
  have ht : IsClosed (FullDisk.codomain n (Real.tan θ) α :
      Set (FullDisk.Target n (Real.tan θ) α)) :=
    FullDisk.momentSpace_closed (FullDisk.target _ _ _).subtypeL (m:=fun _ => 1) continuousOn_const
  refine codomain hθ hr hk ht (fun _ _ h => Subtype.ext h) ?_ ?_
  · intro Φ hf p hp he
    apply (balance_iff (Φ:=Φ) hθ (hf.cont hr.low) (fun _ _ => rfl)).mpr
    exact (moment_weight_iff hk).mpr ((FullDisk.mem_codomain.mp hp).congr he)
  intro Φ hf hc a ha
  have hh := (balance_iff (Φ:=Φ) hθ (hf.cont hr.low) (fun _ _ => rfl)).mp hc
  exact ⟨⟨a,Submodule.mem_top⟩,FullDisk.mem_codomain.mpr ((hh.weight k).congr ha.symm),rfl⟩

end CapillaryCM.Holder
