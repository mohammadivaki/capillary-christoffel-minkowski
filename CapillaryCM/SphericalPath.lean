import CapillaryCM.CapData
import CapillaryCM.Path

/-! # The homotopy of Theorem 5.3 on the translated unit cap -/
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace CapillaryCM

open CapillaryLp

variable {n k : ℕ} {R : ℝ} {u v w₀ g f : E n → ℝ} {x y : E n}


open CapillaryLp.Wide
open scoped Matrix.Norms.Elementwise

variable {θ : ℝ} {Γ Λ : Set (E (n+1))} {K : Solid (n+1)}
    {ν : E (n+1) → E (n+1)} {Φ σ : E (n+1) → ℝ} {φ : E n → ℝ}
    {q : E (n+1)} {z : E n}

theorem GeneralData.of_chart (hθ : Acute θ) (h : Compatible (Real.tan θ) k φ)
    (he : EqOn φ (pull θ Φ) (disk n (Real.tan θ))) : GeneralData θ k Φ := by
  have ht := invRoot_pull k he
  have hc : C2 (Real.tan θ) (transform k 1 φ) := fun x hx =>
    cd_transform (h.smooth.reg _ hx) (h.pos x hx) _ _
  refine ⟨⟨cap_regular_of_chart le_rfl hθ h.smooth he,?_⟩,(balance_iff hθ h.smooth.reg.cont he).mpr
    h.balance,?_,?_⟩
  · intro q hq
    obtain ⟨x,hx,rfl⟩ := (zeta_bijective n hθ).surjOn hq
    exact (h.pos _ hx).trans_eq (he hx)
  · intro q hq a
    obtain ⟨x,hx,rfl⟩ := (zeta_bijective n hθ).surjOn hq
    rw [capTau_zeta hθ hx hc ht,tau_eq (hc x hx)]
    exact div_nonneg (h.robin.nn x hx a) (w_pos x).le
  rintro q ⟨hq,hg⟩
  obtain ⟨x,hx,rfl⟩ := (zeta_bijective n hθ).surjOn hq
  rw [capConormal_zeta hθ hx (hc.diff hx) ht,show Real.cot θ = (Real.tan θ)⁻¹ by
    rw [Real.cot_eq_cos_div_sin,Real.tan_eq_sin_div_cos,inv_div]]
  exact ((mu_iff hθ.tan_pos (hc.diff hx)).mpr
    (h.robin.robin x ((zeta_ground hθ).mp hg))).trans (congrArg (_ * ·) (ht hx))

def pathSupport (θ : ℝ) (k : ℕ) (Φ : E (n+1) → ℝ)
    (Z : unitInterval → E (n+1)) (t : unitInterval) (q : E (n+1)) :=
  (1-t.val) * Wide.weight θ q + t.val * invRoot k Φ q - ⟪q,Z t⟫

def capPath (θ : ℝ) (k : ℕ) (Φ : E (n+1) → ℝ)
    (Z : unitInterval → E (n+1)) (t : unitInterval) (q : E (n+1)) :=
  (pathSupport θ k Φ Z t q ^ k)⁻¹

variable {Z : unitInterval → E n}

theorem Homotopy.formula_at (h : Homotopy (Real.tan θ) k φ u Z) (hθ : Acute θ)
    (he : EqOn φ (pull θ Φ) (disk n (Real.tan θ))) (t : unitInterval) (b : E n)
    (hx : x ∈ disk n (Real.tan θ)) :
    support (Center.gap (join (Real.tan θ) u t) b) x =
      pathSupport θ k Φ (fun _ => horizontal b) t (zeta (Real.tan θ) x) := by
  have hw : Wide.weight θ (zeta (Real.tan θ) x) = support (model (Real.tan θ)) x :=
    weight_pull hθ x
  have hf : φ x = Φ (zeta (Real.tan θ) x) := he hx
  simp only [pathSupport,Center.gap,
    horizontal_zeta,hw,support,join,Pi.add_apply,Pi.smul_apply,smul_eq_mul,h.root_eq hx,
    CapillaryCM.root_eq,hf,invRoot]
  field_simp [(w_pos x).ne']

theorem Homotopy.formula (h : Homotopy (Real.tan θ) k φ u Z) (hθ : Acute θ)
    (he : EqOn φ (pull θ Φ) (disk n (Real.tan θ))) (t : unitInterval)
    (hx : x ∈ disk n (Real.tan θ)) :
    support (centeredRoot (Real.tan θ) u (graphPoint Z t)) x =
      pathSupport θ k Φ (horizontal ∘ Z) t (zeta (Real.tan θ) x) := by
  exact h.formula_at hθ he t (Z t) hx

theorem Homotopy.pull (h : Homotopy (Real.tan θ) k φ u Z) (hθ : Acute θ)
    (he : EqOn φ (Wide.pull θ Φ) (disk n (Real.tan θ))) (t : unitInterval) :
    EqOn (pathData (Real.tan θ) k u (graphPoint Z t))
      (Wide.pull θ (capPath θ k Φ (horizontal ∘ Z) t)) (disk n (Real.tan θ)) := by
  intro x hx
  rw [pathData,inversePower,h.formula hθ he t hx]
  rfl

end CapillaryCM
