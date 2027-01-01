import CapillaryCM.Round.Frame
import CapillaryCM.Center.Geometry

/-! # Directions below the spherical cap -/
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

def Nonobtuse (θ : ℝ) : Prop := 0 < θ ∧ θ ≤ Real.pi / 2

theorem Nonobtuse.angle (h : Nonobtuse θ) : Angle θ :=
  ⟨h.1,by linarith [h.2,Real.pi_pos]⟩

theorem Nonobtuse.cos (h : Nonobtuse θ) : 0 ≤ Real.cos θ :=
  Real.cos_nonneg_of_mem_Icc ⟨by linarith [h.1,Real.pi_pos],h.2⟩

theorem Nonobtuse.sin (h : Nonobtuse θ) : 0 < Real.sin θ :=
  Real.sin_pos_of_pos_of_lt_pi h.1 h.angle.2

theorem Nonobtuse.radius_le (h : Nonobtuse θ) : radius θ ≤ 1 := by
  rw [← sq_le_sq₀ (radius_pos h.angle).le zero_le_one,radius_sq h.angle,
    div_le_iff₀ (show 0 < 1+Real.cos θ by linarith [h.cos])]
  linarith [h.cos]

theorem Nonobtuse.up (h : Nonobtuse θ) (hx : x ∈ disk n (radius θ)) :
    0 ≤ scale x - 1 := by
  rw [← stereo_height]
  exact h.cos.trans ((stereo_region h.angle).mpr hx).2

theorem unit_multiple (hn : 0 < n) (x : E n) : ∃ a : E n, ‖a‖ = 1 ∧ ‖x‖ • a = x := by
  by_cases hx : x = 0
  · exact ⟨e (⟨0,hn⟩ : Fin n),norm_e _,by simp [hx]⟩
  exact ⟨NormedSpace.normalize x,NormedSpace.norm_normalize hx,NormedSpace.norm_smul_normalize x⟩

theorem rim_stereo (hθ : Angle θ) (ha : ‖a‖ = 1) :
    stereo (radius θ • a) = ambient n (Real.sin θ • a,Real.cos θ) := by
  have he : ‖radius θ • a‖ = radius θ := by
    rw [norm_smul,Real.norm_of_nonneg (radius_pos hθ).le,ha,mul_one]
  rw [stereo,smul_smul,rim_sin hθ he,scale_rim hθ he,add_sub_cancel_left]

theorem tilt_decomposition (hn : 0 < n) (hθ : Nonobtuse θ) (hd : ‖d‖ = 1) :
    ∃ (x : E n) (A B : ℝ), x ∈ disk n (radius θ) ∧ 0 ≤ A ∧ A ≤ 1 / Real.sin θ ∧
      0 ≤ B ∧ (0 < B → ‖x‖ = radius θ) ∧ d = A • stereo x - B • vertical n := by
  by_cases h : Real.cos θ ≤ ⟪d,vertical n⟫
  · obtain ⟨x,hx,rfl⟩ := (stereo_bijective n hθ.angle).surjOn (show d ∈ directions n θ from ⟨hd,h⟩)
    exact ⟨x,1,0,hx,zero_le_one,(le_div_iff₀ hθ.sin).mpr (by simpa using Real.sin_le_one θ),
      le_rfl,fun h => (lt_irrefl _ h).elim,by simp⟩
  obtain ⟨⟨y,r⟩,rfl⟩ := (ambient n).surjective d
  rw [vertical_component] at h
  change ¬ Real.cos θ ≤ r at h
  have hh : ‖y‖^2 + r^2 = 1 := by simpa [hd] using (ambient_norm_sq (y,r)).symm
  obtain ⟨a,ha,he⟩ := unit_multiple hn y
  have hs := hθ.sin
  have hx : ‖radius θ • a‖ = radius θ := by
    rw [norm_smul,Real.norm_of_nonneg (radius_pos hθ.angle).le,ha,mul_one]
  have hc : r ≤ ‖y‖ / Real.sin θ * Real.cos θ := by
    rcases le_total r 0 with hr|hr
    · exact hr.trans (mul_nonneg (by positivity) hθ.cos)
    have hl : Real.sin θ ≤ ‖y‖ := by
      rw [← sq_le_sq₀ hs.le (norm_nonneg _)]
      nlinarith [Real.sin_sq_add_cos_sq θ,lt_of_not_ge h]
    exact (le_of_not_ge h).trans (le_mul_of_one_le_left hθ.cos
      ((le_div_iff₀ hs).mpr (by simpa)))
  refine ⟨radius θ • a,‖y‖/Real.sin θ,‖y‖/Real.sin θ * Real.cos θ - r,mem_disk.mpr hx.le,
    by positivity,div_le_div_of_nonneg_right (by nlinarith [sq_nonneg r]) hs.le,
    sub_nonneg.mpr hc,fun _ => hx,?_⟩
  rw [rim_stereo hθ.angle ha,vertical,← map_smul,← map_smul,← map_sub]
  congr 1
  ext1
  · simp [smul_smul,div_mul_cancel₀ _ hs.ne',he]
  simp

theorem mem_of_unit_support {m : ℕ} {L : Solid m} {p : E m}
    (h : ∀ d : E m, ‖d‖ = 1 → ⟪p,d⟫ ≤ L.innerSupportFun d) : p ∈ L := by
  have ht (d : E m) : ⟪p,d⟫ ≤ L.innerSupportFun d := by
    by_cases hz : d = 0
    · rw [hz,inner_zero_right,ConvexBody.innerSupportFun_zero]
    conv => lhs; rhs; rw [← NormedSpace.norm_smul_normalize d]
    conv => rhs; arg 2; rw [← NormedSpace.norm_smul_normalize d]
    rw [real_inner_smul_right,ConvexBody.innerSupportFun_smul_of_nonneg _ _ (norm_nonneg _)]
    exact mul_le_mul_of_nonneg_left (h _ (NormedSpace.norm_normalize hz)) (norm_nonneg _)
  have he : ConvexBody.singleton p ≤ L := by
    refine ConvexBody.le_iff_forall_supportFun_le.mpr fun f => ?_
    obtain ⟨d,rfl⟩ := (InnerProductSpace.toDual ℝ (E m)).surjective f
    rw [← ConvexBody.innerSupportFun_eq_supportFun_toDual,← ConvexBody.innerSupportFun_eq_supportFun_toDual]
    refine ConvexBody.innerSupportFun_le_iff.mpr fun y hy => ?_
    rw [ConvexBody.mem_singleton.mp hy]
    exact ht d
  exact he (ConvexBody.mem_singleton.mpr rfl)

end CapillaryCM.Round
