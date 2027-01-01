import CapillaryCM.Selection

/-! # The exposed face at the vertical normal in Lemma 5.1 -/
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace CapillaryCM

open CapillaryLp

variable {n k : ℕ} {R : ℝ} {u v w₀ g f : E n → ℝ} {x y : E n}


open scoped NNReal
variable {K : Solid (n+1)} {p d : E (n+1)} {M c t a b : ℝ} {D : ℝ≥0}
    {U : ℕ → E n → ℝ} {A : ℕ → Solid (n+1)}


theorem pole_quadratic (hR : 0 < R) (hu : Cap R u) (hJ : DiskSpace.JetBound R D u)
    (hx : x ∈ disk n R) :
    ‖u x - u 0 - fderiv ℝ u 0 x‖ ≤ D * ‖x‖^2 := by
  have h := hu.le (zero_mem_disk n hR.le) hx
  rw [plane_point,sub_zero] at h
  have h' := hu.height_le hx
  rw [height] at h'
  have hl := (hJ.first_lip hu.reg).dist_le_mul x hx 0 (zero_mem_disk n hR.le)
  rw [dist_zero_right,dist_eq_norm] at hl
  have hh := ((fderiv ℝ u x - fderiv ℝ u 0).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right hl (norm_nonneg _))
  change ‖fderiv ℝ u x x - fderiv ℝ u 0 x‖ ≤ _ at hh
  rw [Real.norm_eq_abs,mul_assoc,← sq] at hh
  rw [Real.norm_eq_abs,abs_of_nonneg (by linarith only [h])]
  exact le_trans (by linarith only [h'] : u x - u 0 - fderiv ℝ u 0 x ≤
    fderiv ℝ u x x - fderiv ℝ u 0 x) ((le_abs_self _).trans hh)

theorem differential_at_pole (hn : 0 < n) (hR : 0 < R)
    (hu : ∀ i, Cap R (U i)) (hJ : ∀ i, DiskSpace.JetBound R D (U i))
    (hK : Tendsto (fun i => solid R (U i)) atTop (𝓝 K)) :
    DifferentiableAt ℝ (affineSupport K) 0 := by
  have hz := zero_mem_disk n hR.le
  obtain ⟨L,_,ψ,hψ,hL⟩ :=
    (isCompact_closedBall (0:E n →L[ℝ] ℝ) (D:ℝ)).tendsto_subseq
      (x:=fun i => fderiv ℝ (U i) 0)
      (fun i => mem_closedBall_zero_iff.mpr ((hJ i).first _ hz))
  have hl (x) (hx : x ∈ disk n R) :=
    (affine_limit hn hR hu hK hx).comp hψ.tendsto_atTop
  have hq (x) (hx : x ∈ disk n R) :
      ‖affineSupport K x - affineSupport K 0 - L x‖ ≤ D * ‖x‖^2 :=
    le_of_tendsto (((hl x hx).sub (hl 0 hz)).sub (((ContinuousLinearMap.apply ℝ ℝ x).continuous.tendsto L).comp hL)).norm
      (Eventually.of_forall fun i => pole_quadratic hR (hu (ψ i)) (hJ (ψ i)) hx)
  refine ⟨L,hasFDerivAt_iff_isLittleO.mpr ?_⟩
  apply Asymptotics.isLittleO_iff.mpr
  intro ε hε
  filter_upwards [closedBall_mem_nhds (0:E n) hR,
    closedBall_mem_nhds (0:E n) (show 0 < ε / (D+1) by positivity)] with x hx hx'
  rw [sub_zero]
  have hb := (le_div_iff₀ (by positivity : 0 < (D:ℝ)+1)).mp (mem_closedBall_zero_iff.mp hx')
  refine (hq x hx).trans ?_
  rw [sq,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by nlinarith [norm_nonneg x]) (norm_nonneg _)

theorem vertical_face (hR : 0 < R) (hd : DifferentiableAt ℝ (affineSupport K) 0)
    {z : Space n} (hp : ambient n z ∈ K) (hf : z.2 = affineSupport K 0) :
    fderiv ℝ (affineSupport K) 0 = innerSL ℝ z.1 := by
  let L : E n →L[ℝ] ℝ := innerSL ℝ z.1
  have hm : IsLocalMin (affineSupport K - ⇑L) 0 := by
    filter_upwards [closedBall_mem_nhds (0:E n) hR] with x _
    have hl := affine_plane hp x
    rw [plane,hf] at hl
    simp only [Pi.sub_apply,map_zero,sub_zero,le_sub_iff_add_le]
    exact (add_comm _ _).le.trans hl
  exact sub_eq_zero.mp (hm.hasFDerivAt_eq_zero (hd.hasFDerivAt.sub (L.hasFDerivAt)))

theorem flat_limit (hn : 0 < n) (hR : 0 < R)
    (hu : ∀ i, Cap R (U i)) (hp : ∀ i, Positive R (U i))
    (hJ : ∀ i, DiskSpace.JetBound R D (U i))
    (hK : Tendsto (fun i => solid R (U i)) atTop (𝓝 K))
    (hz : Tendsto (fun i => U i 0) atTop (𝓝 0)) :
    (K : Set (E (n+1))) = {0} := by
  have hd := differential_at_pole hn hR hu hJ hK
  have h₀ := tendsto_nhds_unique (affine_limit hn hR hu hK (zero_mem_disk n hR.le)) hz
  have hm := mem_limit hK fun i => solid_contains_zero hn hR (hu i) (hp i)
  have he := vertical_face hR hd (z:=0) (by rwa [map_zero]) h₀.symm
  ext p
  refine ⟨fun h => ?_,fun h => (mem_singleton_iff.mp h).symm ▸ hm⟩
  obtain ⟨z,rfl⟩ := (ambient n).surjective p
  change ambient n z ∈ K at h
  have ht := upper_limit hn hR hu hK h
  rw [vertical_component] at ht
  have hb := affine_plane h (0:E n)
  rw [plane,inner_zero_right,zero_add,h₀] at hb
  have hh := vertical_face hR hd h ((le_antisymm hb ht).trans h₀.symm)
  have hl := DFunLike.congr_fun (hh.symm.trans he) z.1
  have hz' : z.1 = 0 := by
    simpa only [innerSL_apply_apply,Prod.fst_zero,inner_zero_left,inner_self_eq_zero] using hl
  rw [show z = 0 from Prod.ext hz' (le_antisymm hb ht),map_zero]
  exact mem_singleton _

end CapillaryCM
