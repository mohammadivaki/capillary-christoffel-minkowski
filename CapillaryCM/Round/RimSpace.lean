import CapillaryCM.Round.Frame

/-! # Orthonormal frames along the boundary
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

/-- Tangent space of the rim in the stereographic chart. -/
def rimSpace (x : E n) := LinearMap.ker (innerSL ℝ x).toLinearMap

theorem mem_rimSpace : a ∈ rimSpace x ↔ ⟪x,a⟫ = 0 := Iff.rfl

abbrev RimIndex (x : E n) := Fin (Module.finrank ℝ (rimSpace x))

abbrev TangentFrame (x : E n) := OrthonormalBasis (RimIndex x) ℝ (rimSpace x)

/-- Diagonalize the restriction to the tangent space at the boundary. -/
theorem TangentFrame.diagonalize {L : E n →ₗ[ℝ] E n} (hs : L.IsSymmetric)
    (hi : ∀ a ∈ rimSpace x, L a ∈ rimSpace x) :
    ∃ B : TangentFrame x, ∃ l : RimIndex x → ℝ, ∀ i, L (B i) = l i • (B i : E n) := by
  let T := L.restrict hi
  have ht : T.IsSymmetric := fun a b => hs a b
  refine ⟨ht.eigenvectorBasis rfl,ht.eigenvalues rfl,fun i => ?_⟩
  exact congrArg (fun z : rimSpace x => (z : E n)) (ht.apply_eigenvectorBasis rfl i)

/-- An orthonormal tangent frame for the round metric. -/
def rimVector (B : TangentFrame x) (i : RimIndex x) :=
  (scale x)⁻¹ • (B i : E n)

theorem rimVector_tangent (B : TangentFrame x) (i : RimIndex x) :
    ⟪x,rimVector B i⟫ = 0 :=
  mem_rimSpace.mp ((rimSpace x).smul_mem _ (B i).2)

theorem rimVector_orthonormal (B : TangentFrame x)
    (i j : RimIndex x) :
    roundMetric x (rimVector B i) (rimVector B j) = if i = j then 1 else 0 := by
  rw [metric_eq,rimVector,rimVector,real_inner_smul_left,real_inner_smul_right,
    ← Submodule.coe_inner,B.inner_eq_ite]
  field_simp [(scale_pos x).ne']

theorem orthogonal_to_frame (B : TangentFrame x)
    (ha : ⟪x,a⟫ = 0) (ho : ∀ i, ⟪a,rimVector B i⟫ = 0) : a = 0 := by
  let v : rimSpace x := ⟨a,mem_rimSpace.mpr ha⟩
  have hz : v = 0 := by
    apply B.repr.injective
    rw [map_zero]
    apply PiLp.ext
    intro i
    rw [B.repr_apply_apply,Submodule.coe_inner]
    change ⟪(B i : E n),a⟫ = 0
    have hh := ho i
    rw [rimVector,real_inner_smul_right,real_inner_comm _ a] at hh
    exact (mul_eq_zero.mp hh).resolve_left (inv_ne_zero (scale_pos x).ne')
  exact Submodule.coe_eq_zero.mpr hz

end CapillaryCM.Round
