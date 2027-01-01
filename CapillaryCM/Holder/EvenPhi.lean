import CapillaryCM.Holder.EvenSpaces
import CapillaryCM.Holder.Transform

/-! # Local invertibility in the even subspaces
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

variable {w₁ : DiskSpace.Solution n (Real.tan θ) α}

theorem even_operator (hθ : Acute θ) (hr : RangeCondition (Real.tan θ) α) (hkn : k < n)
    (hw : EqOn (DiskSpace.lift w₁) (model (Real.tan θ)) (disk n (Real.tan θ)))
    (v : evenSource M) (b : evenTarget N) :
    EqOn (roundSigma θ k (evenSupport v)) (evenDatum k b) (unitCap n θ) ↔
      curvature k ((0,w₁),v.val.1) = b.val.1 := by
  refine operator_iff (F:=fun a => curvature k ((0,w₁),a)) hθ hkn.le (even_robin_space n hr) (fun _ _ h => Subtype.ext h) ?_ v b
  intro u x
  exact (even_elementary hr.pos k w₁ u x).trans
    (DiskSpace.model_mixed hr.pos k hw x.2 _)

theorem even_strict (hθ : Acute θ) (hn : 0 < n) (p : evenSource M) :
    Definite θ (evenSupport p) ↔ DiskSpace.Strict p.val.1 := by
  have he := source_rep DiskSpace.lift p
  refine ⟨fun h => ?_,fun h => he.strict hθ h.cap⟩
  have hr := DiskSpace.lift_c2 hθ.tan_pos p.val.1
  have hc := he.cap hθ hr (he.capillary hθ hr (DiskSpace.lift_robin hθ.tan_pos _)) h
  exact ⟨hc,steiner_positive hn hθ.tan_pos hc (steiner_even (lift_even _))⟩

theorem even_phi_of_kernel (N : HolderModel n (Real.tan θ) α m ℝ)
    (hθ : Acute θ) (hr : RangeCondition (Real.tan θ) α) (hk : 1 ≤ k) (hkn : k < n)
    (p : evenSource M) (hp : Definite θ (evenSupport p))
    (hw : EqOn (DiskSpace.lift w₁) (model (Real.tan θ)) (disk n (Real.tan θ)))
    (hker : HorizontalKernel (Real.tan θ) k (DiskSpace.lift p.val.1) (DiskSpace.lift w₁)) :
    LocalPhi θ k m α (EvenOnCap θ) (evenSupport (M:=M)) (evenDatum (N:=N) k) p := by
  have hw' := DiskSpace.strict_of_eq hr.pos (model_cap _ _) (model_positive _ hr.pos) hw
  have hg : Regular (Real.tan θ) α (m+2) (DiskSpace.lift w₁) :=
    (regular_smooth hr.high.le (fun _ _ => (model_smooth _).contDiffAt) _).congr hw.symm
  have hh := even_strict (M:=M) hθ (hk.trans hkn.le)
  obtain ⟨_,_,_,hi⟩ := even_inverse_of_kernel N hr hk hkn p ((hh p).mp hp) hw' hg hker
  exact local_phi hθ (even_domain M hθ hr) (even_target N hθ hr hkn.le)
    (even_operator hθ hr hkn hw) (fun v => (hh v).mpr) hi

/-- Local invertibility at any point of B₁ with positive definite τ. -/
theorem even_phi (N : HolderModel n (Real.tan θ) α m ℝ)
    (hθ : Acute θ) (hα : 0 < α) (ha : α < 1) (hk : 1 ≤ k) (hkn : k < n)
    (p : evenSource M) (hp : Definite θ (evenSupport p)) :
    LocalPhi θ k m α (EvenOnCap θ) (evenSupport (M:=M)) (evenDatum (N:=N) k) p := by
  obtain ⟨b,hb⟩ := DiskSpace.exists_model (R:=Real.tan θ) n ha.le
  have hu := (even_strict hθ (hk.trans hkn.le) p).mp hp
  have hw := DiskSpace.strict_of_eq hθ.tan_pos (model_cap _ _) (model_positive _ hθ.tan_pos) hb
  exact even_phi_of_kernel N hθ ⟨hθ.tan_pos,hα,ha⟩ hk hkn p hp hb
    (fun _ => lemma_5_4 hθ.tan_pos (hk.trans hkn.le) hk hkn.le hu.cap hw.cap)

end CapillaryCM.Holder
