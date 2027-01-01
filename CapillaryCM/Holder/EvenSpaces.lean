import CapillaryCM.Holder.Range
import CapillaryCM.Holder.Even

/-! # The two spaces of horizontally even functions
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

abbrev evenSupport (p : evenSource M) := source DiskSpace.lift p

abbrev evenDatum (k : ℕ) (p : evenTarget N) := datum k p

theorem even_domain (M : HolderModel n (Real.tan θ) α (m+2) ℝ)
    (hθ : Acute θ) (hr : RangeCondition (Real.tan θ) α) :
    CapSpace θ (B₁ θ m α (EvenOnCap θ)) (evenSupport (M:=M)) := by
  refine domain hθ hr.low hr.high.le isClosed_univ (even_robin_space n hr)
    (fun _ _ => solution_ext hr.pos) ?_ ?_
  · intro σ p he _
    exact (he.even hθ).mpr (lift_even p)
  intro u hu hb hd σ he hc
  obtain ⟨_,hh⟩ := (hd.hess hr.pos hu).holds
  obtain ⟨p,hp⟩ := bundle hr.high.le hu hb ((he.even hθ).mp hc) hh
  exact ⟨p,Submodule.mem_top,hp⟩

private theorem even_congr (hu : EvenOn R u) (he : EqOn u v (disk n R)) :
    EvenOn R v := by
  intro x hx
  rw [← he hx,← he (show -x ∈ disk n _ by simpa using hx),hu x hx]

theorem even_target (N : HolderModel n (Real.tan θ) α m ℝ)
    (hθ : Acute θ) (hr : RangeCondition (Real.tan θ) α) (hk : k ≤ n) :
    CapSpace θ (B₂ θ m α (EvenOnCap θ)) (evenDatum (N:=N) k) := by
  refine codomain hθ hr hk isClosed_univ (fun _ _ h => Subtype.ext h) ?_ ?_
  · intro Φ _ p _ he
    apply (even_iff (Φ:=Φ) hθ (fun _ _ => rfl)).mpr
    exact (even_weight_iff hk).mpr (even_congr p.property he)
  intro Φ _ hc a ha
  have hh := (even_iff (Φ:=Φ) hθ (fun _ _ => rfl)).mp hc
  exact ⟨⟨a,even_congr (weight_even hh k 0) ha.symm⟩,Submodule.mem_top,rfl⟩

end CapillaryCM.Holder
