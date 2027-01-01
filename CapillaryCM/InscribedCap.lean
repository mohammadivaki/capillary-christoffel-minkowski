import CapillaryCM.Centroid
import CapillaryCM.VolumeLower

/-! # Projecting the center of an inscribed ball onto the base -/
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace CapillaryCM

open CapillaryLp

variable {n k : ℕ} {R : ℝ} {u v w₀ g f : E n → ℝ} {x y : E n}


open scoped NNReal
variable {K : Solid (n+1)} {p d : E (n+1)} {M c t a b : ℝ} {D : ℝ≥0}
    {U : ℕ → E n → ℝ} {A : ℕ → Solid (n+1)}


variable {r θ : ℝ} {z : E n}

def shifted (u : E n → ℝ) (z : E n) := u - ⇑(innerSL ℝ z)

theorem shifted_support (u : E n → ℝ) (z x : E n) :
    support (shifted u z) x = support u x - ⟪horizontal z,direction x⟫ := by
  rw [support,support,horizontal,inner_direction,← sub_div]
  simp [plane,shifted]

theorem projected_support (hn : 0 < n) (hR : 0 < R) (hu : Cap R u)
    (hr : 0 < r) (hB : closedBall (ambient n (z,t)) r ⊆ (solid R u : Set (E (n+1)))) :
    horizontal z ∈ solid R u ∧ ∀ x ∈ disk n R, r ≤ support (shifted u z) x := by
  have hp := (mem_solid hn hR hu).mp (hB (mem_closedBall_self hr.le))
  have ht : 0 ≤ t := hp.1
  refine ⟨(mem_solid hn hR hu).mpr (mem_body_mono hp le_rfl ht),fun x hx => ?_⟩
  have hh : ambient n (z,t) + r • direction x ∈ solid R u := by
    apply hB
    rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,
      direction_unit,mul_one,Real.norm_of_nonneg hr.le]
  have hl := ConvexBody.inner_le_innerSupportFun (direction x) hh
  rw [Double.patch_support (solid_patch hn hR hu) hx,inner_add_left,real_inner_smul_left,
    real_inner_self_eq_norm_sq,direction_unit,one_pow,mul_one,inner_direction] at hl
  rw [shifted_support,horizontal,inner_direction,le_sub_iff_add_le',plane]
  exact (add_le_add_left (div_le_div_of_nonneg_right
    (add_le_add_right ht _) (w_pos x).le) r).trans hl

theorem model_sin_bound (hθ : Acute θ) (hx : x ∈ disk n (Real.tan θ)) :
    support (model (Real.tan θ)) x ≤ Real.sin θ := by
  have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2,Real.pi_pos])
  have hi := (inv_w_bound hθ.tan_pos.le _).mpr hx
  rw [Real.inv_sqrt_one_add_tan_sq hθ.cos_pos] at hi
  rw [support,model_angle hθ.cos_pos,sub_div,div_self (w_pos x).ne',div_eq_mul_inv]
  nlinarith [Real.sin_le_one θ,Real.sin_sq_add_cos_sq θ,mul_le_mul_of_nonneg_left hi hθ.cos_pos.le]

/-- The inclusion from [SW24, (2.26)] after the horizontal translation by z. -/
theorem inscribed_cap (hn : 0 < n) (hθ : Acute θ) (hu : Cap (Real.tan θ) u)
    (hr : 0 < r) (hB : closedBall (ambient n (z,t)) r ⊆ (solid (Real.tan θ) u : Set (E (n+1)))) :
    ∀ q ∈ solid (Real.tan θ) (model (n:=n) (Real.tan θ)),
      horizontal z + (r / Real.sin θ) • q ∈ solid (Real.tan θ) u := by
  have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2,Real.pi_pos])
  have h := (projected_support hn hθ.tan_pos hu hr hB).2
  intro q hq
  obtain ⟨p,rfl⟩ := (ambient n).surjective q
  have hp := (mem_solid hn hθ.tan_pos (model_cap _ _)).mp hq
  rw [horizontal,← map_smul,← map_add,mem_solid hn hθ.tan_pos hu]
  have hh := mem_body_smul (div_nonneg hr.le hs.le) hp
  refine ⟨add_nonneg le_rfl hh.1,fun x hx => ?_⟩
  have hl : r / Real.sin θ * support (model (Real.tan θ)) x ≤ support (shifted u z) x :=
    (mul_le_mul_of_nonneg_left (model_sin_bound hθ hx) (div_nonneg hr.le hs.le)).trans
      ((div_mul_cancel₀ _ hs.ne').le.trans (h x hx))
  rw [support,support,← mul_div_assoc,div_le_div_iff_of_pos_right (w_pos _)] at hl
  rw [plane_add]
  exact (add_le_add_right (hh.2 _ hx) _).trans (by simpa [shifted,plane,le_sub_iff_add_le',
    add_comm] using hl)

theorem cap_lower_support (hn : 0 < n) (hθ : Acute θ) (hu : Cap (Real.tan θ) u)
    (hr : 0 < r)
    (hB : closedBall (ambient n (z,t)) r ⊆ (solid (Real.tan θ) u : Set (E (n+1))))
    (hx : x ∈ disk n (Real.tan θ)) :
    r / Real.sin θ * support (model (Real.tan θ)) x ≤ support (shifted u z) x := by
  have hm := model_cap n (Real.tan θ)
  have hp := (mem_solid hn hθ.tan_pos hm).mpr (hm.point_mem hn hx)
  have hh := inscribed_cap hn hθ hu hr hB _ hp
  have hl := ConvexBody.inner_le_innerSupportFun (direction x) hh
  rw [Double.patch_support (solid_patch hn hθ.tan_pos hu) hx,inner_add_left,
    real_inner_smul_left,inner_direction,plane_point_self] at hl
  rw [shifted_support,le_sub_iff_add_le']
  exact hl

theorem projection_bounds (hn : 0 < n) (hθ : Acute θ) (hR : R = Real.tan θ) (hu : Cap R u)
    (hm : ∀ x ∈ disk n R, |support u x| ≤ M)
    (hr : 0 < r) (hB : closedBall p r ⊆ (solid R u : Set (E (n+1)))) :
    ∃ z, horizontal z ∈ solid R u ∧ ‖horizontal z‖ ≤ M * Real.sqrt (1+R^2) / R ∧
      Between R (r / Real.sin θ * (1 - Real.cos θ)) (M + M * Real.sqrt (1+R^2) / R) (support (shifted u z)) := by
  obtain ⟨⟨z,t⟩,rfl⟩ := (ambient n).surjective p
  subst R
  have hz := (projected_support hn hθ.tan_pos hu hr hB).1
  have he := solid_radius hn hθ.tan_pos hu hm hz
  refine ⟨z,hz,he,fun x hx => ⟨?_,?_⟩⟩
  · have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2,Real.pi_pos])
    refine le_trans ?_ (cap_lower_support hn hθ hu hr hB hx)
    apply mul_le_mul_of_nonneg_left _ (div_nonneg hr.le hs.le)
    rw [support,model_angle hθ.cos_pos,sub_div,div_self (w_pos x).ne']
    exact sub_le_sub_left (div_le_self hθ.cos_pos.le (one_le_w x)) _
  rw [shifted_support,sub_eq_add_neg]
  refine add_le_add (le_trans (le_abs_self _) (hm x hx)) ?_
  have h := abs_real_inner_le_norm (horizontal z) (direction x)
  rw [direction_unit,mul_one] at h
  exact (neg_le_abs _).trans (h.trans he)

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {S : Set Y} {Φ : Y → E n → ℝ}

theorem Family.determinant_support_bound (h : Family R S Φ) (hn : 0 < n) (hR : 0 < R) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ a ∈ S, ∀ u, Cap R u → Positive R u →
      EqOn (sigma n u) (Φ a) (disk n R) →
      ∃ z, horizontal z ∈ solid R u ∧ Between R r C (support (shifted u z)) := by
  obtain ⟨l,H,hl,_,hf⟩ := h.uniform
  obtain ⟨M,hM,he⟩ := h.support_bound hR hn le_rfl
  obtain ⟨c,hc,hv⟩ := volume_lower hn hR hl
  let L := M * Real.sqrt (1+R^2) / R
  have hL : 0 < L := by unfold L; positivity
  let θ := Real.arctan R
  have hθ : Acute θ := ⟨Real.arctan_pos.mpr hR,Real.arctan_lt_pi_div_two R⟩
  have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2,Real.pi_pos])
  have hd : 0 < 1 - Real.cos θ := sub_pos.mpr (cos_lt_one hθ)
  refine ⟨c / (2*L)^n / (n+2:ℝ) / Real.sin θ * (1 - Real.cos θ),M+L,by positivity,by positivity,
    fun a ha u hu hs hq => ?_⟩
  have hm : ∀ x ∈ disk n R, |support u x| ≤ M := fun x hx => by
    have hh := he _ ha u hu hs hq x hx
    rw [abs_of_pos hh.1]
    exact hh.2
  have hj := hv u hu hs (fun x hx =>
    (hf a ha x hx).1.trans_eq (hq hx).symm)
  have hB := inscribed_at_centroid hc hj hL (fun _ hd => lemma_4_2_chart hn hR hu hm hd)
  obtain ⟨z,hz,_,hz'⟩ := projection_bounds hn hθ (Real.tan_arctan R).symm hu hm (by positivity) hB
  exact ⟨z,hz,hz'⟩

theorem Family.lemma_4_6_top (h : Family R S Φ) (hn : 0 < n) (hR : 0 < R) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ a ∈ S, ∀ u, Cap R u → Steiner R u →
      EqOn (sigma n u) (Φ a) (disk n R) →
      ∃ z, horizontal z ∈ solid R u ∧ Between R r C (support (shifted u z)) := by
  obtain ⟨r,C,hr,hC,hh⟩ := h.determinant_support_bound hn hR
  exact ⟨r,C,hr,hC,fun a ha u hu hs => hh a ha u hu (steiner_positive hn hR hu hs)⟩

end CapillaryCM
