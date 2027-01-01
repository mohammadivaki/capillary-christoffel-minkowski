import CapillaryCM.Round.BoundaryCurvature

/-! # The largest principal radius on a compact capillary hypersurface -/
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

def normalRatio (Y Z : E n → E (n+1)) (x a : E n) :=
  ⟪fderiv ℝ Y x a,fderiv ℝ Z x a⟫ / ‖fderiv ℝ Y x a‖^2

theorem normal_lower (h : NormalPatch R Γ ν Y Z) (hx : x ∈ disk n R) (t : ℝ) :
    (∀ c ∈ principalCurvatures Γ ν (Y x), t ≤ c) ↔
      ∀ a, ‖a‖ = 1 → t ≤ normalRatio Y Z x a := by
  have he : (∀ c ∈ principalCurvatures Γ ν (Y x), t ≤ c) ↔
      ∀ i, t ≤ (raised_symm (firstForm Y x) (h.second_pos hx).isHermitian).eigenvalues i := by
    rw [h.principal_values hx]
    simp
  rw [he,form_lower_iff (h.first_pos hx) (h.second_pos hx).isHermitian]
  simp only [firstForm,secondForm,pairMatrix_form,real_inner_self_eq_norm_sq]
  have hn (a : E n) (ha : ‖a‖ = 1) : 0 < ‖fderiv ℝ Y x a‖^2 := by
    apply sq_pos_of_pos
    exact norm_pos_iff.mpr (fun hz => by
      have hh := h.immersion hx (hz.trans (map_zero _).symm)
      rw [hh,norm_zero] at ha
      exact zero_ne_one ha)
  constructor
  · intro hm a ha
    exact (le_div_iff₀ (hn a ha)).mpr (hm a)
  intro hm a
  by_cases hz : a = 0
  · simp [hz]
  let b := NormedSpace.normalize a
  have hb : ‖b‖ = 1 := NormedSpace.norm_normalize hz
  have hh := (le_div_iff₀ (hn b hb)).mp (hm b hb)
  have he' : ‖a‖ • b = a := NormedSpace.norm_smul_normalize a
  have hl := mul_le_mul_of_nonneg_left hh (sq_nonneg ‖a‖)
  rw [← he',map_smul,map_smul,norm_smul,Real.norm_of_nonneg (norm_nonneg _),real_inner_smul_left,
    real_inner_smul_right]
  linarith only [hl]

set_option maxHeartbeats 600000 in
theorem minimum_curvature (hn : 0 < n) (h : NormalPatch R Γ ν Y Z) :
    ∃ c > (0:ℝ), (∃ p ∈ Γ, c ∈ principalCurvatures Γ ν p) ∧
      ∀ p ∈ Γ, ∀ b ∈ principalCurvatures Γ ν p, c ≤ b := by
  let S := disk n R ×ˢ sphere (0:E n) 1
  let F (z : E n × E n) := normalRatio Y Z z.1 z.2
  have hl (z : E n × E n) (hz : z ∈ S) : z.2 ≠ 0 :=
    norm_ne_zero_iff.mp ((mem_sphere_zero_iff_norm.mp hz.2).trans_ne one_ne_zero)
  have hd (z : E n × E n) (hz : z ∈ S) : 0 < ‖fderiv ℝ Y z.1 z.2‖^2 :=
    sq_pos_of_pos (norm_pos_iff.mpr fun he =>
      hl _ hz (h.immersion hz.1 (he.trans (map_zero _).symm)))
  have hy : Continuous (fun z : E n × E n => fderiv ℝ Y z.1 z.2) :=
    ((h.smoothY.continuous_fderiv (by simp)).comp continuous_fst).clm_apply continuous_snd
  have hz : Continuous (fun z : E n × E n => fderiv ℝ Z z.1 z.2) :=
    ((h.smoothZ.continuous_fderiv (by simp)).comp continuous_fst).clm_apply continuous_snd
  have hc : ContinuousOn F S := (hy.inner hz).continuousOn.div (hy.norm.pow 2).continuousOn
    (fun _ hs => (hd _ hs).ne')
  have hs : IsCompact S := (disk_compact _ _).prod (isCompact_sphere _ _)
  let i : Fin n := ⟨0,hn⟩
  obtain ⟨⟨x,a⟩,hm,hf⟩ := hs.exists_isMinOn
    ⟨(0,e i),zero_mem_disk n h.positive.le,mem_sphere_zero_iff_norm.mpr (norm_e _)⟩ hc
  have hx : x ∈ disk n R := hm.1
  have ha : ‖a‖ = 1 := mem_sphere_zero_iff_norm.mp hm.2
  have hh (p : E (n+1)) (hp : p ∈ Γ) :
      ∀ b ∈ principalCurvatures Γ ν p, F (x,a) ≤ b := by
    obtain ⟨y,hy,rfl⟩ := h.surface.surjOn hp
    apply (normal_lower h hy (F (x,a))).mpr
    intro c hc
    change F (x,a) ≤ F (y,c)
    exact hf (show (y,c) ∈ S from ⟨hy,mem_sphere_zero_iff_norm.mpr hc⟩)
  refine ⟨F (x,a),div_pos (h.second hx (hl (x,a) hm)) (hd (x,a) hm),?_,hh⟩
  let e' := (raised_symm (firstForm Y x) (h.second_pos hx).isHermitian).eigenvalues
  obtain ⟨j,_,hj⟩ := Finset.exists_min_image Finset.univ e' ⟨i,Finset.mem_univ _⟩
  have he : e' j ∈ principalCurvatures Γ ν (Y x) := by
    rw [h.principal_values hx]
    exact Multiset.mem_map.mpr ⟨j,by simp,rfl⟩
  have hm' : ∀ b ∈ principalCurvatures Γ ν (Y x), e' j ≤ b := by
    rw [h.principal_values hx]
    intro b hb
    obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp hb
    exact hj i (Finset.mem_univ _)
  have hi := h.surface.mapsTo hx
  have heq : F (x,a) = e' j := (hh _ hi _ he).antisymm ((normal_lower h hx _).mp hm' _ ha)
  exact ⟨Y x,hi,by rw [heq]; exact he⟩

def radiiSet (Γ : Set (E (n+1))) (ν : E (n+1) → E (n+1)) :=
  {r | ∃ p ∈ Γ, r ∈ principalRadii Γ ν p}

theorem maximum_radius (hn : 0 < n) (hθ : Angle θ) (h : CapillarySurface θ Γ K ν) :
    ∃ M > (0:ℝ), IsGreatest (radiiSet Γ ν) M := by
  obtain ⟨Y,hY⟩ := parametrization h hθ
  obtain ⟨c,hc,⟨p,hp,he⟩,hh⟩ := minimum_curvature hn hY
  refine ⟨c⁻¹,inv_pos.mpr hc,⟨p,hp,Multiset.mem_map.mpr ⟨c,he,rfl⟩⟩,?_⟩
  rintro r ⟨q,hq,hr⟩
  obtain ⟨b,hb,rfl⟩ := Multiset.mem_map.mp hr
  exact (inv_le_inv₀ (hc.trans_le (hh _ hq _ hb)) hc).mpr (hh _ hq _ hb)

theorem lemma_4_1_max (hn : 2 ≤ n) (hθ : Nonobtuse θ) (h : CapillarySurface θ Γ K ν) :
    outerRadius (sectionBase K) ^ 2 / innerRadius (sectionBase K) ≤
      128 * Real.sin θ * sSup (radiiSet Γ ν) := by
  obtain ⟨M,hM,hm⟩ := maximum_radius (by omega) hθ.angle h
  rw [hm.csSup_eq]
  exact lemma_4_1 hn hθ h hM (fun p hp _ hr => hm.2 ⟨p,hp,hr⟩)

end CapillaryCM.Round
