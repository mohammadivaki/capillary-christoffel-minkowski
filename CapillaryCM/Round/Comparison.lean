import CapillaryCM.Round.Radii
import CapillaryCM.Round.Positive
import CapillaryLp.RankSpectrum

/-! # Comparison of the first and second fundamental forms

The two spectral order identities are adapted from CapillaryLp.RankSpectrum.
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

variable {p d : E (n+1)} {t M δ : ℝ}

open Matrix Unitary

theorem eigen_lower_iff {A : Mat n} (ha : A.IsHermitian) (r : ℝ) :
    (∀ i, r ≤ ha.eigenvalues i) ↔ (A - r • (1 : Mat n)).PosSemidef := by
  have he : A - r • (1 : Mat n) = conjStarAlgAut ℝ _ ha.eigenvectorUnitary
      (diagonal (RCLike.ofReal ∘ ha.eigenvalues) - r • (1 : Mat n)) := by
    rw [map_sub,map_smul,map_one,← ha.spectral_theorem]
  rw [he,smul_one_eq_diagonal,diagonal_sub]
  simp [isUnit_coe.posSemidef_star_right_conjugate_iff,posSemidef_diagonal_iff]

open scoped MatrixOrder in
theorem raised_lower_iff {A G : Mat n} (hg : G.PosDef) (r : ℝ) :
    (raised G A - r • (1 : Mat n)).PosSemidef ↔ (A - r • G).PosSemidef := by
  let S := CFC.sqrt G⁻¹
  have hs : S.IsHermitian := (CFC.sqrt_nonneg _).posSemidef.isHermitian
  have he : S * S = G⁻¹ := CFC.sqrt_mul_sqrt_self _ hg.inv.posSemidef.nonneg
  have hi : IsUnit S := (CFC.isUnit_sqrt_iff G⁻¹ hg.inv.posSemidef.nonneg).mpr hg.inv.isUnit
  have hh : S * G * S = 1 := by
    apply hi.mul_right_inj.mp
    rw [← mul_assoc,← mul_assoc,he,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hg.det_pos.ne'),
      one_mul,mul_one]
  rw [← hi.posSemidef_star_left_conjugate_iff (x:=A - r • G),star_eq_conjTranspose,hs.eq,
    Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,hh]
  rfl

theorem form_lower_iff {A G : Mat n} (hg : G.PosDef) (ha : A.IsHermitian) (r : ℝ) :
    (∀ i, r ≤ (raised_symm G ha).eigenvalues i) ↔
      ∀ a : E n, r * form G a a ≤ form A a a := by
  rw [eigen_lower_iff,raised_lower_iff hg]
  have he (a : E n) : 0 ≤ form (A-r • G) a a ↔ r * form G a a ≤ form A a a := by
    rw [form_sub,form_smul,sub_nonneg]
  exact ⟨fun h a => (he a).mp (form_nn h a),
    fun h => psd_form (ha.sub (hg.isHermitian.smul (by exact star_trivial _)))
      fun a => (he a).mpr (h a)⟩

def RadiusBound (Γ : Set (E (n+1))) (ν : E (n+1) → E (n+1)) (M : ℝ) :=
  ∀ p ∈ Γ, ∀ r ∈ principalRadii Γ ν p, r ≤ M

theorem fundamental_bound (h : NormalPatch R Γ ν Y Z) (hx : x ∈ disk n R)
    (hM : 0 < M) (hb : RadiusBound Γ ν M) (a : E n) :
    M⁻¹ * ‖fderiv ℝ Y x a‖^2 ≤ ⟪fderiv ℝ Y x a,fderiv ℝ Z x a⟫ := by
  have hh (i : Fin n) : M⁻¹ ≤
      (raised_symm (firstForm Y x) (h.second_pos hx).isHermitian).eigenvalues i := by
    have hl := hb (Y x) (h.surface.mapsTo hx)
    rw [principalRadii,h.principal_values hx,Multiset.map_map] at hl
    have hi := hl _ (Multiset.mem_map.mpr ⟨i,by simp,rfl⟩)
    exact (inv_le_comm₀ (raised_pos (h.second_pos hx) (h.first_pos hx) |>.eigenvalues_pos i) hM).mp hi
  have hl := (form_lower_iff (h.first_pos hx) (h.second_pos hx).isHermitian _).mp hh a
  rwa [firstForm,secondForm,pairMatrix_form,pairMatrix_form,real_inner_self_eq_norm_sq] at hl

theorem Represents.curvature_bound (he : Represents θ (capSupport θ Γ ν) u)
    (hθ : Angle θ) (h : CapillarySurface θ Γ K ν) (hu : C2 (radius θ) u)
    (hM : 0 < M) (hb : RadiusBound Γ ν M) (hx : x ∈ disk n (radius θ)) (a : E n) :
    M⁻¹ * ‖fderiv ℝ (contact u) x a‖^2 ≤
      ⟪fderiv ℝ (contact u) x a,fderiv ℝ stereo x a⟫ := by
  obtain ⟨Y,hY⟩ := parametrization h hθ
  rw [disk_deriv_eq (radius_pos hθ) hx (contact_diff (hu _ hx))
    (hY.diffY x) (he.patch_eq hθ h hu hY)]
  exact fundamental_bound hY hx hM hb a

theorem norm_of_quadratic (hM : 0 < M) (h : M⁻¹ * ‖p‖^2 ≤ ⟪p,d⟫) :
    ‖p‖ ≤ M * ‖d‖ := by
  by_cases hp : p = 0
  · rw [hp,norm_zero]; positivity
  have hl := (inv_mul_le_iff₀ hM).mp (h.trans (real_inner_le_norm _ _))
  exact (mul_le_mul_iff_right₀ (norm_pos_iff.mpr hp)).mp (by linarith)

theorem stereo_norm (x a : E n) : ‖fderiv ℝ stereo x a‖ = scale x * ‖a‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (scale_pos _).le (norm_nonneg _)),
    ← real_inner_self_eq_norm_sq,← roundMetric,metric_eq,real_inner_self_eq_norm_sq,mul_pow]

theorem Represents.deriv_bound (he : Represents θ (capSupport θ Γ ν) u)
    (hθ : Angle θ) (h : CapillarySurface θ Γ K ν) (hu : C2 (radius θ) u)
    (hM : 0 < M) (hb : RadiusBound Γ ν M) (hx : x ∈ disk n (radius θ)) (a : E n) :
    ‖fderiv ℝ (contact u) x a‖ ≤ M * scale x * ‖a‖ := by
  have hh := norm_of_quadratic hM (he.curvature_bound hθ h hu hM hb hx a)
  rwa [stereo_norm,← mul_assoc] at hh

end CapillaryCM.Round
