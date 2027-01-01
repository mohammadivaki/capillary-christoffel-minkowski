import CapillaryCM.Center.Geometry
import CapillaryLp.BarrierChoice

/-! # Reflection in a supporting plane

In the open half-ball facing a supporting normal b, reflecting the
argument increases the support relative to the contact point. At an
active constraint the inequality is strict. The radial factors are
kept separate to cover both charts.
-/
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace CapillaryCM.Center

open CapillaryLp

variable {n : ℕ} {R δ ε : ℝ} {h f a J : E n → ℝ} {x y z b : E n} {j : ℝ → ℝ}


structure Weight (a : E n → ℝ) : Prop where
  cont : Continuous a
  pos : ∀ x, 0 < a x
  radial : ∀ {x y}, ‖x‖ = ‖y‖ → a x = a y

structure Increasing (j : ℝ → ℝ) : Prop where
  cont : ContinuousOn j (Ioi 0)
  strict : StrictMonoOn j (Ioi 0)

def trunc (j : ℝ → ℝ) (ε r : ℝ) : ℝ := j (max ε r)

theorem Increasing.cont_trunc (hj : Increasing j) (hε : 0 < ε) : Continuous (trunc j ε) :=
  hj.cont.comp_continuous (continuous_const.max continuous_id)
    (fun _ => hε.trans_le (le_max_left _ _))

theorem Increasing.mono_trunc (hj : Increasing j) (hε : 0 < ε) :
    Monotone (trunc j ε) := fun _ _ hab =>
  hj.strict.monotoneOn (hε.trans_le (le_max_left _ _)) (hε.trans_le (le_max_left _ _))
    (max_le_max le_rfl hab)

def reflect (b : E n) : E n ≃ₗᵢ[ℝ] E n :=
  (Submodule.reflection (ℝ ∙ b)).trans (LinearIsometryEquiv.neg ℝ)

theorem reflect_formula (b x : E n) : reflect b x = x - (2 * (⟪b,x⟫ / ‖b‖ ^ 2)) • b := by
  change -((Submodule.reflection (ℝ ∙ b)) x) = _
  rw [Submodule.reflection_singleton_apply,neg_sub,mul_smul]
  simp [two_smul]

theorem reflect_involutive (b x : E n) : reflect b (reflect b x) = x := by
  change -((Submodule.reflection (ℝ ∙ b)) (-((Submodule.reflection (ℝ ∙ b)) x))) = x
  rw [map_neg,neg_neg,Submodule.reflection_reflection]

theorem inner_reflect (hb : b ≠ 0) (x : E n) : ⟪b,reflect b x⟫ = -⟪b,x⟫ := by
  rw [reflect_formula,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
    mul_assoc,div_mul_cancel₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr hb))]
  ring

theorem mem_reflect (b x : E n) : reflect b x ∈ disk n R ↔ x ∈ disk n R := by
  rw [mem_disk,mem_disk,LinearIsometryEquiv.norm_map]

theorem integral_isometry (R : ℝ) (T : E n ≃ₗᵢ[ℝ] E n) (f : E n → ℝ) :
    ∫ x in disk n R, f (T x) = ∫ x in disk n R, f x := by
  have hm := (disk_compact n R).measurableSet
  rw [← integral_indicator hm,← integral_indicator hm,
    ← T.measurePreserving.integral_comp T.toHomeomorph.measurableEmbedding ((disk n R).indicator f)]
  apply integral_congr_ae
  filter_upwards with x
  have he : T x ∈ disk n R ↔ x ∈ disk n R := by
    rw [mem_disk,mem_disk,T.norm_map]
  by_cases hx : x ∈ disk n R
  · rw [indicator_of_mem hx,indicator_of_mem (he.mpr hx)]
  · rw [indicator_of_notMem hx,indicator_of_notMem (mt he.mp hx)]

theorem Support.reflect_le (hh : Support R h) (hb : ∀ p ∈ base R h, ⟪b,p-y⟫ ≤ 0)
    (hx : x ∈ disk n R) (hx' : 0 ≤ ⟪b,x⟫) :
    gap h y x ≤ gap h y (reflect b x) := by
  obtain ⟨p,hp,hp'⟩ := hh.contact x hx
  have h₁ := hp' _ ((reflect b).norm_map x)
  have h₂ : ⟪p-y,reflect b x-x⟫ ≥ 0 := by
    rw [reflect_formula,sub_right_comm,sub_self,zero_sub,inner_neg_right,real_inner_smul_right,
      real_inner_comm b (p-y)]
    exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (by positivity) (hb _ hp))
  rw [inner_sub_left,inner_sub_right y] at h₂
  unfold gap
  linarith

def value (a h : E n → ℝ) (y x : E n) := a x * gap h y x

def density (a J : E n → ℝ) (j : ℝ → ℝ) (h : E n → ℝ) (y b x : E n) :=
  j (value a h y x) * ⟪b,x⟫ * (a x * J x)

def moment (R : ℝ) (a J : E n → ℝ) (j : ℝ → ℝ) (h : E n → ℝ) (y b : E n) :=
  ∫ x in disk n R, density a J j h y b x

theorem cont_density (ha : Weight a) (hJ : Weight J) (hj : Continuous j)
    (hc : Continuous h) (y b : E n) : Continuous (density a J j h y b) := by
  have ha' := ha.cont
  have hJ' := hJ.cont
  unfold density value gap
  fun_prop

end CapillaryCM.Center
