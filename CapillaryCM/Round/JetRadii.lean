import CapillaryCM.Round.Jet

/-! # Principal radii and the mixed area bound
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

open scoped NNReal
variable {M : ℝ≥0} {δ : ℝ} {S : ℕ → Set (E (n+1))} {N : ℕ → E (n+1) → E (n+1)}
    {C : ℕ → Solid (n+1)} {U : ℕ → E n → ℝ} {p : E (n+1)}

open Matrix Unitary

theorem eigen_upper_iff {A : Mat n} (ha : A.IsHermitian) (r : ℝ) :
    (∀ i, ha.eigenvalues i ≤ r) ↔ (r • (1 : Mat n) - A).PosSemidef := by
  have he : r • (1 : Mat n) - A = conjStarAlgAut ℝ _ ha.eigenvectorUnitary
      (r • (1 : Mat n) - diagonal (RCLike.ofReal ∘ ha.eigenvalues)) := by
    rw [map_sub,map_smul,map_one,← ha.spectral_theorem]
  rw [he,smul_one_eq_diagonal,diagonal_sub]
  simp [isUnit_coe.posSemidef_star_right_conjugate_iff,posSemidef_diagonal_iff]

open scoped MatrixOrder in
theorem raised_upper_iff {A G : Mat n} (hg : G.PosDef) (r : ℝ) :
    (r • (1 : Mat n) - raised G A).PosSemidef ↔ (r • G - A).PosSemidef := by
  let S := CFC.sqrt G⁻¹
  have hs : S.IsHermitian := (CFC.sqrt_nonneg _).posSemidef.isHermitian
  have he : S * S = G⁻¹ := CFC.sqrt_mul_sqrt_self _ hg.inv.posSemidef.nonneg
  have hi : IsUnit S := (CFC.isUnit_sqrt_iff G⁻¹ hg.inv.posSemidef.nonneg).mpr hg.inv.isUnit
  have hh : S * G * S = 1 := by
    apply hi.mul_right_inj.mp
    rw [← mul_assoc,← mul_assoc,he,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hg.det_pos.ne'),
      one_mul,mul_one]
  rw [← hi.posSemidef_star_left_conjugate_iff (x:=r • G - A),star_eq_conjTranspose,hs.eq,
    Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,hh]
  rfl

theorem form_upper_iff {A G : Mat n} (hg : G.PosDef) (ha : A.IsHermitian) (r : ℝ) :
    (∀ i, (raised_symm G ha).eigenvalues i ≤ r) ↔
      ∀ a : E n, form A a a ≤ r * form G a a := by
  rw [eigen_upper_iff,raised_upper_iff hg]
  have he (a : E n) : 0 ≤ form (r • G - A) a a ↔ form A a a ≤ r * form G a a := by
    rw [form_sub,form_smul,sub_nonneg]
  exact ⟨fun h a => (he a).mp (form_nn h a),
    fun h => psd_form ((hg.isHermitian.smul (by exact star_trivial _)).sub ha)
      fun a => (he a).mpr (h a)⟩


theorem C2Bound.radii (h : C2Bound θ M (capSupport θ Γ ν)) (hθ : Nonobtuse θ)
    (hs : CapillarySurface θ Γ K ν) : RadiusBound Γ ν (3 * M) := by
  obtain ⟨u,hu,he,hj⟩ := h
  have hc : C2 (radius θ) u := fun _ _ => hu.contDiffAt
  intro p hp r hr
  obtain ⟨Y,hY⟩ := parametrization hs hθ.angle
  obtain ⟨x,hx,rfl⟩ := hY.surface.surjOn hp
  have hq := (model_bijective n hθ.angle).mapsTo hx
  rw [← patch_inverse hY hs hθ.angle hx,lemma_2_2_radii hθ.angle hs hq] at hr
  obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp hr
  refine (form_upper_iff (metricMatrix_pos _ _) (radiiMatrix_pos hs hθ.angle hq).isHermitian
    _).mpr ?_ i
  intro a
  rw [he.matrix hθ.angle hc hx,metricMatrix,roundIndex,translate_model,project_stereo,
    matrix_eq,form_smul,form_smul,form_one,real_inner_self_eq_norm_sq,mul_left_comm (3 * (M:ℝ))]
  exact mul_le_mul_of_nonneg_left (jet_form hθ hc hj hx a) (sq_nonneg _)

theorem tensor_psd (hc : C2 R u) (hs : Strict R u) (hx : x ∈ disk n R) :
    (tensorMat u x).PosSemidef := by
  apply psd_form (tensorMat_symm (hc _ hx))
  intro a
  by_cases ha : a = 0
  · simp [ha,form]
  rw [tensorMat_form (hc _ hx)]
  exact (div_pos (hs _ hx a ha) (scale_pos _)).le

theorem jet_md (hθ : Nonobtuse θ) (hc : C2 (radius θ) u) (hs : Strict (radius θ) u)
    (hj : DiskSpace.JetBound (radius θ) M u) (hx : x ∈ disk n (radius θ)) (hk : k ≤ n) :
    md k (tensorMat u x) 1 ≤ (3*(M:ℝ))^k := by
  have hh := md_mono_left (tensor_psd hc hs hx) PosSemidef.one
    (jet_order hθ hc hj hx) k
  rwa [md_smul _ hk,md_self,det_one,mul_one] at hh

end CapillaryCM.Round
