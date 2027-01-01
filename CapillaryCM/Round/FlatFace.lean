import CapillaryCM.Round.FlatLimit

/-! # Differentiability and the exposed face at the vertical normal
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

theorem Flat.affine_diff (hk : Flat K) (hR : 0 < R)
    (hu : ∀ i, C2 R (U i)) (hJ : ∀ i, DiskSpace.JetBound R M (U i))
    (hK : Tendsto C atTop (𝓝 K)) (hs : ∀ i, Supported R (U i) (C i)) :
    DifferentiableAt ℝ (affineSupport K) 0 := by
  have hz := zero_mem_disk n hR.le
  obtain ⟨L,_,ψ,hψ,hL⟩ :=
    (isCompact_closedBall (0:E n →L[ℝ] ℝ) (M:ℝ)).tendsto_subseq
      (x:=fun i => fderiv ℝ (U i) 0)
      (fun i => mem_closedBall_zero_iff.mpr ((hJ i).first _ hz))
  have hl (x) (hx : x ∈ disk n R) :=
    (hk.support_limit hK hs hx).comp hψ.tendsto_atTop
  have hq (x) (hx : x ∈ disk n R) :
      ‖affineSupport K x - affineSupport K 0 - L x‖ ≤ M * ‖x‖^2 :=
    le_of_tendsto (((hl x hx).sub (hl 0 hz)).sub (((ContinuousLinearMap.apply ℝ ℝ x).continuous.tendsto L).comp hL)).norm
      (Eventually.of_forall fun i => jet_taylor hR (hu (ψ i)) (hJ (ψ i)) hx)
  refine ⟨L,hasFDerivAt_iff_isLittleO.mpr ?_⟩
  apply Asymptotics.isLittleO_iff.mpr
  intro ε hε
  filter_upwards [closedBall_mem_nhds (0:E n) hR,
    closedBall_mem_nhds (0:E n) (show 0 < ε / (M+1) by positivity)] with x hx hx'
  rw [sub_zero]
  have hb := (le_div_iff₀ (by positivity : 0 < (M:ℝ)+1)).mp (mem_closedBall_zero_iff.mp hx')
  refine (hq x hx).trans ?_
  rw [sq,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by nlinarith [norm_nonneg x]) (norm_nonneg _)


theorem Flat.vertical_diff (hk : Flat K) (hθ : Nonobtuse θ)
    (h : ∀ i, Controlled θ k M δ (S i) (C i) (N i)) (hK : Tendsto C atTop (𝓝 K)) :
    DifferentiableAt ℝ K.innerSupportFun (vertical n) := by
  choose U hu he hj using fun i => (h i).bound
  have hc (i) : C2 (radius θ) (U i) := fun _ _ => (hu i).contDiffAt
  have hd := hk.affine_diff (radius_pos hθ.angle) hc hj hK
    (fun i => (he i).supported hθ.angle (h i).surface (hc i))
  have hh : K.innerSupportFun = affineSupport K ∘ Prod.fst ∘ (ambient n).symm := by
    funext p
    obtain ⟨z,rfl⟩ := (ambient n).surjective p
    simp only [Function.comp_apply,ContinuousLinearEquiv.symm_apply_apply,hk.affine]
  rw [hh]
  have hz : (Prod.fst ∘ (ambient n).symm) (vertical n) = 0 := by
    simp [vertical]
  apply DifferentiableAt.comp _ _ (differentiableAt_fst.comp _ (ambient n).symm.differentiableAt)
  rw [hz]
  exact hd

theorem exposed_derivative {d : E (n+1)} (hd : DifferentiableAt ℝ K.innerSupportFun d)
    (hp : p ∈ K) (hh : ⟪p,d⟫ = K.innerSupportFun d) :
    fderiv ℝ K.innerSupportFun d = innerSL ℝ p := by
  let L : E (n+1) →L[ℝ] ℝ := innerSL ℝ p
  have hm : IsLocalMin (K.innerSupportFun - ⇑L) d := by
    refine Eventually.of_forall fun y => ?_
    change K.innerSupportFun d - ⟪p,d⟫ ≤ K.innerSupportFun y - ⟪p,y⟫
    rw [hh,sub_self,sub_nonneg]
    exact ConvexBody.inner_le_innerSupportFun _ hp
  exact sub_eq_zero.mp (hm.hasFDerivAt_eq_zero (hd.hasFDerivAt.sub L.hasFDerivAt))

theorem flat_singleton (hn : 0 < n) (hθ : Nonobtuse θ)
    (h : ∀ i, Controlled θ k M δ (S i) (C i) (N i)) (hK : Tendsto C atTop (𝓝 K))
    (hz : Tendsto (fun i => (C i).innerSupportFun (vertical n)) atTop (𝓝 0)) :
    (K : Set (E (n+1))) = {0} := by
  have hk := limit_flat h hK hz
  have hd := hk.vertical_diff hθ h hK
  have h₀ := tendsto_nhds_unique (ordinary_limit hK (vertical_unit n).le) hz
  have hm := mem_limit hK (fun i => (h i).zero_mem hn hθ)
  have he := exposed_derivative hd hm ((hk _ hm).trans h₀.symm)
  ext p
  refine ⟨fun hp => ?_,fun hp => (mem_singleton_iff.mp hp).symm ▸ hm⟩
  have hh := exposed_derivative hd hp ((hk _ hp).trans h₀.symm)
  have hl := DFunLike.congr_fun (hh.symm.trans he) p
  simpa only [innerSL_apply_apply,inner_zero_left,inner_self_eq_zero,mem_singleton_iff] using hl

end CapillaryCM.Round
