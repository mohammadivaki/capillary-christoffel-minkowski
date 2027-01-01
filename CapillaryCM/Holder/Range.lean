import CapillaryCM.Holder.Domain
import CapillaryCM.Holder.Density

/-! # The range space on the spherical cap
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

variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {S : Submodule ℝ V} {T : Submodule ℝ W}
    {U : V →L[ℝ] H n (Real.tan θ) α ℝ} {D : W →L[ℝ] H n (Real.tan θ) α ℝ}
    {M : HolderModel n (Real.tan θ) α (m+2) ℝ} {N : HolderModel n (Real.tan θ) α m ℝ}
    {Z : V →ₗ[ℝ] (E n → ℝ)}

def datum (k : ℕ) (p : space T D N) : E (n+1) → ℝ :=
  unweight k (raw (D p.val.1)) ∘ coordinates (Real.tan θ)

theorem datum_at (k : ℕ) (p : space T D N) (x : disk n (Real.tan θ)) :
    datum k p (zeta (Real.tan θ) x) = (n.choose k : ℝ) * D p.val.1 x / (Hess w x.val).det := by
  rw [datum,Function.comp_apply,coordinates_zeta,unweight,raw_coe]

theorem datum_iff (hθ : Acute θ) (hk : k ≤ n) (p : space T D N) :
    EqOn (datum k p) Φ (unitCap n θ) ↔
      EqOn (raw (D p.val.1)) (weight k 0 (Wide.pull θ Φ)) (disk n (Real.tan θ)) := by
  constructor
  · intro h x hx
    apply (unweight_iff hk).mp
    have hh := h ((zeta_bijective n hθ).mapsTo hx)
    rw [datum,Function.comp_apply,coordinates_zeta] at hh
    exact hh
  intro h q hq
  obtain ⟨x,hx,rfl⟩ := (zeta_bijective n hθ).surjOn hq
  rw [datum,Function.comp_apply,coordinates_zeta]
  exact (unweight_iff hk).mpr (h hx)

theorem datum_linear (p v : space T D N) (t : ℝ) :
    datum k (p + t • v) = datum k p + t • datum k v := by
  funext q
  change unweight k (raw (D (p.val.1 + t • v.val.1))) (coordinates (Real.tan θ) q) = _
  simp only [map_add,map_smul,raw_add,raw_smul,datum,Function.comp_apply,unweight,
    Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem codomain [CompleteSpace W] (hθ : Acute θ) (hr : RangeCondition (Real.tan θ) α)
    (hk : k ≤ n) (ht : IsClosed (T : Set W)) (he : Function.Injective D)
    (hC : ∀ Φ, Regular (Real.tan θ) α m (Wide.pull θ Φ) → ∀ p ∈ T,
      EqOn (raw (D p)) (weight k 0 (Wide.pull θ Φ)) (disk n (Real.tan θ)) → C Φ)
    (pack : ∀ Φ, Regular (Real.tan θ) α m (Wide.pull θ Φ) → C Φ →
      ∀ a : H n (Real.tan θ) α ℝ,
      EqOn (raw a) (weight k 0 (Wide.pull θ Φ)) (disk n (Real.tan θ)) →
      ∃ p ∈ T, D p = a) :
    CapSpace θ (B₂ θ m α C) (datum (T:=T) (D:=D) (N:=N) k) := by
  refine ⟨?_,datum_linear,?_,?_⟩
  · let _ : IsClosed (space T D N : Set (W × N.Carrier)) := closed ht
    infer_instance
  · intro Φ
    constructor
    · rintro ⟨hh,hc⟩
      have hh' := (regular_weight hr hk).mpr hh
      obtain ⟨a,ha⟩ := hh'.pack hr.low
      obtain ⟨p,hp,rfl⟩ := pack Φ hh hc a ha
      obtain ⟨b,hb⟩ := exists_second (U:=D) hr.low N hp (hh'.congr ha.symm)
      exact ⟨⟨(p,b),hb⟩,(datum_iff hθ hk _).mpr ha⟩
    rintro ⟨p,hp⟩
    have hh := (datum_iff hθ hk p).mp hp
    have hh' := (regular_weight hr hk).mp ((regular p.property).congr hh)
    exact ⟨hh',hC _ hh' _ p.property.1 hh⟩
  intro p v hp
  have hh := ((datum_iff hθ hk p).mp hp).trans
    ((datum_iff hθ hk v).mp (fun _ _ => rfl)).symm
  apply Subtype.ext
  apply first_injective hθ.tan_pos p.property v.property
  apply he
  exact HolderSpace.ext fun x => (raw_coe _ _).symm.trans ((hh x.2).trans (raw_coe _ _))

end CapillaryCM.Holder
