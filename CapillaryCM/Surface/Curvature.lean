import CapillaryCM.Surface.Patch

/-! # Gauss–Kronecker curvature in a finite chart

The definitions use the differential of the normal in a local chart.
Chart independence follows by conjugacy in inverse Gauss coordinates.
Adapted from CapillaryLp.ShapeOperator, PrincipalCurvatures and PatchShape.
-/
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff NNReal Matrix.Norms.Elementwise

namespace CapillaryCM.Surface

open CapillaryLp CapillaryLp.Wide

variable {n : ℕ} {R θ : ℝ} {Γ Λ : Set (E (n+1))} {K : Solid (n+1)}
    {ν : E (n+1) → E (n+1)} {Φ σ : E (n+1) → ℝ} {u v : E n → ℝ}
    {x y : E n} {Y Z : E n → E (n+1)} {F G : E n → E n}
    {q d e₀ a b z : E (n+1)} {r t : ℝ} {α : ℝ≥0}


open Matrix

variable {j : ℕ} {L : Module.End ℝ (E n)}

/-- In local coordinates the shape operator is the unique L with DX L = Dν. -/
def FiniteChart.IsShape (C : FiniteChart Γ ν q) (L : Module.End ℝ (E n)) :=
  ∀ a, fderiv ℝ C.X C.center (L a) = fderiv ℝ C.N C.center a

theorem FiniteChart.IsShape.unique {C : FiniteChart Γ ν q} {L' : Module.End ℝ (E n)}
    (h : C.IsShape L) (h' : C.IsShape L') : L = L' := by
  ext1 a
  exact C.inj_X ((h a).trans (h' a).symm)

/-- The principal curvatures are the roots of the characteristic polynomial
of the differential of the unit normal on the tangent space. -/
def curvatures (Γ : Set (E (n+1))) (ν : E (n+1) → E (n+1)) (q : E (n+1)) :
    Multiset ℝ :=
  Classical.epsilon fun κ => ∃ C : FiniteChart Γ ν q, ∃ L, C.IsShape L ∧ L.charpoly.roots = κ

def gauss (Γ : Set (E (n+1))) (ν : E (n+1) → E (n+1)) (q : E (n+1)) :=
  (curvatures Γ ν q).prod

namespace FinitePatch

theorem shape_eq (h : FinitePatch R Γ ν Y Z) (hx : x ∈ disk n R) (a : E n) :
    fderiv ℝ Y x (patchShape Y Z x a) = fderiv ℝ Z x a := by
  obtain ⟨b,hb⟩ := tangent_range (h.unit _ hx) (h.immersion hx)
    (fun z => (h.orthogonal hx z).1) (h.orthogonal hx a).2
  have he : act (firstForm Y x) b = act (secondForm Y Z x) a := by
    refine ext_inner_right ℝ (fun c => ?_)
    rw [inner_act,inner_act,firstForm,secondForm,pairMatrix_form,pairMatrix_form,hb]
  change fderiv ℝ Y x (act ((firstForm Y x)⁻¹ * secondForm Y Z x) a) = _
  rw [act_mul,← he,← act_mul,Matrix.nonsing_inv_mul _
    (isUnit_iff_ne_zero.mpr (h.first_pos hx).det_pos.ne'),act_one,hb]

theorem shape_chart (h : FinitePatch R Γ ν Y Z) (hx : x ∈ disk n R)
    (C : FiniteChart Γ ν (Y x)) :
    ∃ B : E n ≃ₗ[ℝ] E n, C.IsShape (B.conj (patchShape Y Z x)) := by
  obtain ⟨B,hB⟩ := h.transition hx C
  refine ⟨B,fun b => ?_⟩
  obtain ⟨a,rfl⟩ := B.surjective b
  change fderiv ℝ C.X C.center (B (patchShape Y Z x (B.symm (B a)))) = _
  rw [B.symm_apply_apply,(hB _).1,(hB _).2,h.shape_eq hx]

theorem shape_charpoly (h : FinitePatch R Γ ν Y Z) (hx : x ∈ disk n R) :
    (patchShape Y Z x).charpoly = (raised (firstForm Y x) (secondForm Y Z x)).charpoly := by
  rw [raised_charpoly (h.first_pos hx),patchShape,Matrix.toEuclideanLin_eq_toLin_orthonormal,
    Matrix.charpoly_toLin]

theorem principal_roots (h : FinitePatch R Γ ν Y Z) (hx : x ∈ disk n R) :
    curvatures Γ ν (Y x) = (patchShape Y Z x).charpoly.roots := by
  have hh : ∃ κ, ∃ C : FiniteChart Γ ν (Y x), ∃ L, C.IsShape L ∧ L.charpoly.roots = κ := by
    obtain ⟨C⟩ := h.charts _ hx
    obtain ⟨B,hB⟩ := h.shape_chart hx C
    exact ⟨_,C,_,hB,rfl⟩
  obtain ⟨C,L,hL,hκ⟩ := Classical.epsilon_spec hh
  obtain ⟨B,hB⟩ := h.shape_chart hx C
  rw [curvatures,← hκ,hL.unique hB,LinearEquiv.charpoly_conj]

theorem principal_values (h : FinitePatch R Γ ν Y Z) (hx : x ∈ disk n R) :
    curvatures Γ ν (Y x) =
      Finset.univ.val.map (raised_symm (firstForm Y x) (h.second_pos hx).isHermitian).eigenvalues := by
  rw [h.principal_roots hx,h.shape_charpoly hx,
    (raised_symm (firstForm Y x) (h.second_pos hx).isHermitian).roots_charpoly_eq_eigenvalues]
  rfl

theorem principal_positive (h : FinitePatch R Γ ν Y Z) (hx : x ∈ disk n R) :
    (curvatures Γ ν (Y x)).card = n ∧ ∀ t ∈ curvatures Γ ν (Y x), 0 < t := by
  rw [h.principal_values hx]
  refine ⟨by simp,fun t ht => ?_⟩
  obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp ht
  exact (raised_pos (h.second_pos hx) (h.first_pos hx)).eigenvalues_pos i

theorem principal_esymm (h : FinitePatch R Γ ν Y Z) (hx : x ∈ disk n R) (hj : j ≤ n) :
    (curvatures Γ ν (Y x)).esymm j =
      (n.choose j : ℝ) * md j (secondForm Y Z x) (firstForm Y x) / (firstForm Y x).det := by
  rw [h.principal_values hx]
  exact raised_esymm (h.first_pos hx) (h.second_pos hx).isHermitian hj

theorem normal_forms (h : FinitePatch R Γ ν Y Z) (hx : x ∈ disk n R) :
    ∃ T : Mat n, firstForm Y x * T = secondForm Y Z x ∧
      secondForm Y Z x * T = firstForm Z x ∧ T.det ≠ 0 := by
  let T := (firstForm Y x)⁻¹ * secondForm Y Z x
  have h₁ : firstForm Y x * T = secondForm Y Z x := by
    rw [show T = _ from rfl,← mul_assoc,mul_nonsing_inv _
      (isUnit_iff_ne_zero.mpr (h.first_pos hx).det_pos.ne'),one_mul]
  have h₂ : secondForm Y Z x * T = firstForm Z x := by
    refine form_ext (fun a b => ?_)
    rw [← inner_act,act_mul,inner_act,secondForm,firstForm,pairMatrix_form,pairMatrix_form,
      h.second_symm hx,show fderiv ℝ Y x (act T a) = fderiv ℝ Z x a from h.shape_eq hx a,
      real_inner_comm]
  exact ⟨T,h₁,h₂,right_ne_zero_of_mul (by
    rw [← det_mul,h₁]; exact (h.second_pos hx).det_pos.ne')⟩

theorem reciprocal (h : FinitePatch R Γ ν Y Z) (hx : x ∈ disk n R) :
    1 / gauss Γ ν (Y x) = (secondForm Y Z x).det / (firstForm Z x).det := by
  obtain ⟨hc,_⟩ := h.principal_positive hx
  obtain ⟨T,h₁,h₂,_⟩ := h.normal_forms hx
  have he := congrArg Matrix.det h₁
  rw [det_mul] at he
  rw [gauss,← esymm_top,hc,h.principal_esymm hx le_rfl,md_top,Nat.choose_self,
    Nat.cast_one,one_mul,← h₂,det_mul]
  have hl := (h.first_pos hx).det_pos
  have hm := (h.second_pos hx).det_pos
  have ht := right_ne_zero_of_mul (he.trans_ne hm.ne')
  field_simp
  linarith

end FinitePatch

end CapillaryCM.Surface
