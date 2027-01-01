import CapillaryCM.Holder.Classes
import CapillaryCM.Holder.Curvature

/-! # The Robin space on the spherical cap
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

/-- A Banach space of functions on the cap. Values of an ambient extension
outside the cap do not enter the norm or the equality of representatives. -/
structure CapSpace (θ : ℝ) (B : Condition n) (ρ : V → E (n+1) → ℝ) : Prop where
  complete : CompleteSpace V
  add_smul : ∀ p v t, ρ (p + (t : ℝ) • v) = ρ p + t • ρ v
  mem : ∀ σ, B σ ↔ ∃ p, EqOn (ρ p) σ (unitCap n θ)
  inj : ∀ p v, EqOn (ρ p) (ρ v) (unitCap n θ) → p = v

theorem CapSpace.unique {B : Condition n} {ρ : V → E (n+1) → ℝ}
    (h : CapSpace θ B ρ) (σ : E (n+1) → ℝ) :
    B σ ↔ ∃! v, EqOn (ρ v) σ (unitCap n θ) := by
  rw [h.mem]
  refine ⟨?_,fun h => h.exists⟩
  rintro ⟨p,hp⟩
  exact ⟨p,hp,fun w hw => h.inj _ _ (hw.trans hp.symm)⟩

theorem CapSpace.coe {B : Condition n} {ρ : V → E (n+1) → ℝ}
    (h : CapSpace θ B ρ) (p : V) : B (ρ p) := (h.mem _).mpr ⟨p,fun _ _ => rfl⟩

def source (Z : V →ₗ[ℝ] (E n → ℝ)) (p : space S U M) : E (n+1) → ℝ :=
  support (Z p.val.1) ∘ coordinates (Real.tan θ)

theorem source_rep (Z : V →ₗ[ℝ] (E n → ℝ)) (p : space S U M) :
    AffineRep θ (source Z p) (Z p.val.1) := by
  intro x _
  simp only [source,Wide.pull,Function.comp_apply,coordinates_zeta]

theorem source_iff (hθ : Acute θ) (p : space S U M) :
    EqOn (source Z p) σ (unitCap n θ) ↔ AffineRep θ σ (Z p.val.1) := by
  constructor
  · intro h x hx
    exact (source_rep Z p hx).trans (h ((zeta_bijective n hθ).mapsTo hx))
  intro h q hq
  obtain ⟨x,hx,rfl⟩ := (zeta_bijective n hθ).surjOn hq
  exact ((source_rep Z p).eq hx).trans (h.eq hx).symm

theorem source_linear (p v : space S U M) (t : ℝ) :
    source Z (p + t • v) = source Z p + t • source Z v := by
  funext q
  change (Z (p.val.1 + t • v.val.1)) (coordinates (Real.tan θ) q) / _ = _
  simp only [source,support,Function.comp_apply,map_add,map_smul,Pi.add_apply,Pi.smul_apply,
    smul_eq_mul,add_div,mul_div_assoc]

theorem domain [CompleteSpace V] (hθ : Acute θ) (hα : 0 < α) (ha : α ≤ 1)
    (hs : IsClosed (S : Set V)) (hz : RobinSpace (Real.tan θ) α U Z)
    (he : ∀ p q, EqOn (Z p) (Z q) (disk n (Real.tan θ)) → p = q)
    (hC : ∀ σ p, AffineRep θ σ (Z p) → (p ∈ S → C σ))
    (pack : ∀ u, C2 (Real.tan θ) u → Robin (Real.tan θ) u →
      Regular (Real.tan θ) α (m+2) u → ∀ σ, AffineRep θ σ u → C σ →
      ∃ p ∈ S, EqOn (Z p) u (disk n (Real.tan θ))) :
    CapSpace θ (B₁ θ m α C) (source (S:=S) (U:=U) (M:=M) Z) := by
  refine ⟨?_,source_linear,?_,?_⟩
  · let _ : IsClosed (space S U M : Set (V × M.Carrier)) := closed hs
    infer_instance
  · intro σ
    constructor
    · rintro ⟨hr,hf,hc⟩
      obtain ⟨u,hu,hu'⟩ := AffineRep.extend hθ hf.regular
      have hh := (hu'.regular hα ha).mp hr
      obtain ⟨p,hp,hp'⟩ := pack u hu (hu'.robin hθ hu hf) hh σ hu' hc
      have hr' := hh.congr (hp'.symm.trans (hz.represents p))
      obtain ⟨b,hb⟩ := exists_second (U:=U) hα M hp hr'
      refine ⟨⟨(p,b),hb⟩,(source_iff hθ _).mpr ?_⟩
      intro x hx
      change Z p x / w x = _
      rw [hp' hx]
      exact hu' hx
    rintro ⟨p,hp⟩
    have hh := (source_iff hθ p).mp hp
    exact ⟨(hh.regular hα ha).mpr ((regular p.property).congr (hz.represents _).symm),
      hh.capillary hθ (hz.c2 _) (hz.robin _),hC _ _ hh p.property.1⟩
  intro p v hp
  apply Subtype.ext
  apply first_injective hθ.tan_pos p.property v.property
  apply he
  intro x hx
  apply (div_left_inj₀ (w_pos x).ne').mp
  exact (((source_iff hθ p).mp hp).eq hx).symm.trans ((source_rep Z v).eq hx)

end CapillaryCM.Holder
