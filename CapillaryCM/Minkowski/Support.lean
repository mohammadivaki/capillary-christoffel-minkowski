import CapillaryCM.Minkowski.Acute

/-! # The upper estimate of Lemma 4.6 on a fixed patch
-/
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace CapillaryCM.Minkowski

open CapillaryLp

variable {n k : ℕ} {R : ℝ} {u v w₀ g f : E n → ℝ} {x y : E n}


open CapillaryLp.Wide CapillaryCM.Round
open scoped Matrix.Norms.Elementwise NNReal

variable {θ : ℝ} {Γ Λ : Set (E (n+1))} {K : Solid (n+1)}
    {ν : E (n+1) → E (n+1)} {Φ σ : E (n+1) → ℝ} {φ : E n → ℝ}
    {q : E (n+1)} {z : E n}

variable {a b c d : E n} {Y Z : E n → E (n+1)} {r A B : ℝ}

variable {U V : ℕ → E n → ℝ} {M D : ℝ≥0}

variable {T : ℕ → ℝ} {β : ℝ} {i : ℕ}


theorem mass_upper (hθ : Acute θ) (n : ℕ) :
    sphericalMass n (Real.tan θ) ≤ ballVol n 1 * 2^n := by
  have he : sphericalMass n (Real.tan θ) = capIntegral θ (fun _ : E (n+1) => 1) := by
    rw [capIntegral_chart hθ]
    simp [sphericalMass,Wide.pull]
  rw [he,cap_integral (of_acute hθ)]
  simp only [mul_one]
  have hc := (scale_smooth n).continuous.pow n
  have hs : disk n (radius θ) ⊆ disk n 1 := fun _ hx =>
    mem_disk.mpr ((mem_disk.mp hx).trans (Nonobtuse.radius_le ⟨hθ.1,hθ.2.le⟩))
  apply (integral_mono_disk hc.continuousOn (fun x _ => (pow_pos (scale_pos x) _).le) hs).trans
  apply integral_upper hc.continuousOn
  intro x _
  exact pow_le_pow_left₀ (scale_pos x).le (div_le_self (by norm_num)
    (le_add_of_nonneg_right (sq_nonneg _))) n

theorem norm_position_le (u : E n → ℝ) (hh : 0 ≤ height u x) :
    ‖position u x‖ ≤ ‖gradient u x‖ + height u x := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity),position,ambient_norm_sq]
  change ‖gradient u x‖ ^ 2 + height u x ^ 2 ≤ _
  nlinarith [mul_nonneg (norm_nonneg (gradient u x)) hh]

theorem fixed_patch (hn : 0 < n) (hb : 0 < β) (hR : β ≤ R)
    (hu : Cap R u) (hx : x ∈ disk n R) :
    ∃ z, closedBall z (β/4) ⊆ disk n β ∧
      ∀ y ∈ closedBall z (β/4), ‖position u x‖ * min 1 (β/2) ≤ u y := by
  obtain ⟨z,hz,hz'⟩ := half_patch hb (gradient u x)
  refine ⟨z,hz,fun y hy => ?_⟩
  have hh := hu.height_nn hn hx
  refine le_trans ?_ (hu.le hx (mem_disk.mpr ((mem_disk.mp (hz hy)).trans hR)))
  change _ ≤ ⟪gradient u x,y⟫ + height u x
  apply (mul_le_mul_of_nonneg_right (norm_position_le u hh) (by positivity :
    0 ≤ min 1 (β/2))).trans
  rw [add_mul]
  exact add_le_add
    ((mul_le_mul_of_nonneg_left (min_le_right _ _) (norm_nonneg _)).trans (hz' _ hy))
    (mul_le_of_le_one_right hh (min_le_left _ _))

theorem fixed_constant (hn : 0 < n) (hb : 0 < β) :
    ∃ c > 0, ∀ {R : ℝ}, β ≤ R → ∀ {u : E n → ℝ}, Cap R u → Positive R u →
      ∀ x ∈ disk n R, ‖position u x‖ ≤ supportMoment R u 1 / c := by
  obtain ⟨d,hd,_,he⟩ := cont_lower hb (det_w_cont n β) (fun x _ => (Hess_w_pos x).det_pos)
  have hc : 0 < ballVol n (β/4) * (min 1 (β/2) * d) :=
    mul_pos (ballVol_pos _ (by positivity)) (by positivity)
  refine ⟨_,hc,?_⟩
  intro R hR u hu hp x hx
  obtain ⟨z,hz,hz'⟩ := fixed_patch hn hb hR hu hx
  have hs : closedBall z (β/4) ⊆ disk n R :=
    fun _ hy => mem_disk.mpr ((mem_disk.mp (hz hy)).trans hR)
  have ht : supportMoment R u 1 = ∫ y in disk n R, u y * (Hess w y).det := by
    refine setIntegral_congr_fun measurableSet_closedBall fun y _ => ?_
    rw [Real.rpow_one,sphericalDensity,support]
    field_simp [(w_pos y).ne']
  rw [ht,le_div_iff₀ hc,show ‖position u x‖ * (ballVol n (β/4) * (min 1 (β/2) * d)) =
    ballVol n (β/4) * (‖position u x‖ * min 1 (β/2) * d) by ring]
  exact integral_lower (hu.reg.cont.mul (det_w_cont n R))
    (fun z hz => (mul_pos (hp _ hz) (Hess_w_pos z).det_pos).le) hs
    (fun _ hy => mul_le_mul (hz' _ hy) (he _ (hz hy)) hd.le (hp _ (hs hy)).le)

theorem Approximants.support_bound (h : Approximants T U V β D) :
    ∃ C : ℝ, 0 < C ∧ ∀ i, ∀ x ∈ disk n (Real.tan (T i)), ‖position (V i) x‖ ≤ C := by
  obtain ⟨c,hc,he⟩ := fixed_constant h.dim h.pos
  have hb := h.pos
  refine ⟨max 1 ((D * (ballVol n 1 * 2^n)) / β ^ Wide.fraction n / c),
    zero_lt_one.trans_le (le_max_left _ _),fun i x hx => ?_⟩
  have hθ := (h.acute i).tan_pos
  have hi := first_integral hθ h.dim le_rfl h.pos ((h.normal i).solves h.dim hθ)
    (h.between i)
  simp only [Nat.choose_self,Nat.cast_one,div_one] at hi
  refine (he (h.tan_lower i) (h.normal i).cap ((h.normal i).pos h.dim hθ) _ hx).trans
    ((div_le_div_of_nonneg_right (hi.trans ?_) hc.le).trans (le_max_right _ _))
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mass_upper (h.acute i) n) D.coe_nonneg) (Real.rpow_pos_of_pos hb _).le

end CapillaryCM.Minkowski
