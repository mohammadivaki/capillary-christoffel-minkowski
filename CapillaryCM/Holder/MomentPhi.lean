import CapillaryCM.Holder.MomentSpaces
import CapillaryCM.Holder.Transform

/-! # Local invertibility with both first moment conditions
-/
noncomputable section

open Set Metric Filter Topology MeasureTheory TauCeti
open scoped NNReal RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryCM.Holder

open CapillaryLp CapillaryLp.DiskSpace

variable {n k m j : ℕ} {R : ℝ} {α : ℝ≥0} {x y : E n}
    {u v w₀ f : E n → ℝ} {a b : E n} {A : E n → DualMat n}

open CapillaryLp.Wide (unitCap zeta_bijective roundSigma)
open Round (AffineRep CapillaryFunction)
variable {θ : ℝ} {σ Φ : E (n+1) → ℝ} {C : Condition n}

variable {M : HolderModel n (Real.tan θ) α (m+2) ℝ} {N : HolderModel n (Real.tan θ) α m ℝ}

variable {w₁ : FullDisk.Solution n (Real.tan θ) α}

theorem moment_operator (hθ : Acute θ) (hr : RangeCondition (Real.tan θ) α) (hkn : k ≤ n)
    (hw : EqOn (FullDisk.lift w₁) (model (Real.tan θ)) (disk n (Real.tan θ)))
    (v : FullDisk.sourceSpace M) (b : FullDisk.targetSpace N) :
    EqOn (roundSigma θ k (momentSupport v)) (momentDatum k b) (unitCap n θ) ↔
      FullDisk.elementary k w₁ v.val.1 = b.val.1 := by
  refine operator_iff hθ hkn (FullDisk.robinSpace n hr) (fun _ _ h => Subtype.ext h) ?_ v b
  intro u x
  exact (FullDisk.elementary_apply hr.pos k w₁ u x).trans
    (FullDisk.model_mixed hr.pos k hw x.2 _)

theorem moment_strict (hθ : Acute θ) (hn : 0 < n) (p : FullDisk.sourceSpace M) :
    Definite θ (momentSupport p) ↔ FullDisk.Strict p.val.1 := by
  have he := source_rep FullDisk.lift p
  refine ⟨fun h => ?_,fun h => he.strict hθ h.cap⟩
  have hr := FullDisk.lift_c2 hθ.tan_pos p.val.1
  have hc := he.cap hθ hr (he.capillary hθ hr (FullDisk.lift_robin hθ.tan_pos _)) h
  exact ⟨hc,steiner_positive hn hθ.tan_pos hc (FullDisk.mem_domain.mp p.property.1)⟩

theorem moment_phi_of_kernel (N : HolderModel n (Real.tan θ) α m ℝ)
    (hθ : Acute θ) (hr : RangeCondition (Real.tan θ) α) (hk : 1 ≤ k) (hkn : k ≤ n)
    (p : FullDisk.sourceSpace M) (hp : Definite θ (momentSupport p))
    (hw : EqOn (FullDisk.lift w₁) (model (Real.tan θ)) (disk n (Real.tan θ)))
    (hker : HorizontalKernel (Real.tan θ) k (FullDisk.lift p.val.1) (FullDisk.lift w₁)) :
    LocalPhi θ k m α (BalancedOnCap θ) (momentSupport (M:=M)) (momentDatum (N:=N) k) p := by
  have hw' := FullDisk.strict_of_eq hr.pos (model_cap _ _) (model_positive _ hr.pos) hw
  have hg : Regular (Real.tan θ) α (m+2) (FullDisk.lift w₁) :=
    (regular_smooth hr.high.le (fun _ _ => (model_smooth _).contDiffAt) _).congr hw.symm
  have hh := moment_strict (M:=M) hθ (hk.trans hkn)
  obtain ⟨_,_,_,hi⟩ := FullDisk.inverse_of_kernel N hr hk hkn p ((hh p).mp hp) hw' hg hker
  exact local_phi hθ (moment_domain M hθ hr) (moment_target N hθ hr hkn)
    (moment_operator hθ hr hkn hw) (fun v => (hh v).mpr) hi

/-- Local invertibility at any point of B₁ with positive definite τ. -/
theorem moment_phi (N : HolderModel n (Real.tan θ) α m ℝ)
    (hθ : Acute θ) (hα : 0 < α) (ha : α < 1) (hk : 1 ≤ k) (hkn : k ≤ n)
    (p : FullDisk.sourceSpace M) (hp : Definite θ (momentSupport p)) :
    LocalPhi θ k m α (BalancedOnCap θ) (momentSupport (M:=M)) (momentDatum (N:=N) k) p := by
  obtain ⟨b,hb⟩ := FullDisk.exists_model (R:=Real.tan θ) n ha.le
  have hu := (moment_strict hθ (hk.trans hkn) p).mp hp
  have hw := FullDisk.strict_of_eq hθ.tan_pos (model_cap _ _) (model_positive _ hθ.tan_pos) hb
  exact moment_phi_of_kernel N hθ ⟨hθ.tan_pos,hα,ha⟩ hk hkn p hp hb
    (fun _ => lemma_5_4 hθ.tan_pos (hk.trans hkn) hk hkn hu.cap hw.cap)

end CapillaryCM.Holder
