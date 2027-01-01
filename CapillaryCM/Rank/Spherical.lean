import CapillaryCM.Rank.Rayleigh

/-! # The spherical operator and the viscosity inequality of §3

These formulas specialize CapillaryLp.RankSphere and RankCovariant
to the local equation F(τ) = φ^(1/k).
-/
noncomputable section

open Set Metric Filter Topology Matrix
open scoped RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryCM.FRT

open CapillaryLp CapillaryLp.RankEquation

variable {n k : ℕ} {R A C r : ℝ} {a b c x y : E n} {u v f ψ : E n → ℝ}

namespace BallEq

theorem rhs_pos (h : BallEq R k f u) (hx : x ∈ disk n R) : 0 < f x := by
  rw [← h.eqn _ hx,recipSigma]
  exact Real.rpow_pos_of_pos (h.level _ hx) _

theorem value_eq (h : BallEq R k f u) (hx : x ∈ disk n R) :
    value k u x = w x / f x := by
  rw [value,root,tauMat_eq (support_cd2 (h.reg.c2 _ hx)),lift_support,
    smul_inv_smul₀ (w_pos x).ne',h.eqn _ hx]

theorem value_eigen (h : BallEq R k f u) (hx : x ∈ disk n R) :
    value k u x = (Matrix.eigenEsymm (raised (gMat x) (tauMat (support u) x))
      (raised_symm _ (tauMat_symm (support_cd2 (h.reg.c2 _ hx)))) k) ^ (1/(k:ℝ)) := by
  apply root_eigen h.degree h.dim.le (tauMat_symm (support_cd2 (h.reg.c2 _ hx)))
  rw [tauMat_eq (support_cd2 (h.reg.c2 _ hx)),lift_support,smul_inv_smul₀ (w_pos x).ne']
  exact h.level _ hx

theorem value_pos (h : BallEq R k f u) (hx : x ∈ disk n R) :
    0 < value k u x := by
  rw [h.value_eigen hx,sigma_eigen (h.reg.c2 _ hx) h.dim.le,← scaledSigma_eq h.dim.le]
  exact Real.rpow_pos_of_pos (mul_pos (h.level _ hx) (pow_pos (w_pos x) _)) _

private theorem root_derivative {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (g : X → ℝ) (r : ℝ) (A Y : X) (hg : DifferentiableAt ℝ g (r • A)) (hp : g (r • A) ≠ 0) :
    fderiv ℝ (fun Z => r / g (r • Z)) A Y = (r / g (r • A))^2 * (-(fderiv ℝ g (r • A) Y)) := by
  let L : X →L[ℝ] X := r • ContinuousLinearMap.id ℝ X
  have hd : HasFDerivAt (fun z => g (r • z)) ((fderiv ℝ g (r • A)).comp L) A :=
    hg.hasFDerivAt.comp A L.hasFDerivAt
  have hh := ((hasDerivAt_inv hp).comp_hasFDerivAt_of_eq A hd rfl).const_smul r
  simp only [div_eq_mul_inv]
  rw [show fderiv ℝ (fun Z => r * (g (r • Z))⁻¹) A = _ from hh.fderiv]
  change r * (-(g (r • A) ^ 2)⁻¹ * fderiv ℝ g (r • A) (r • Y)) = _
  rw [map_smul,smul_eq_mul]
  ring

theorem linear_eq (h : BallEq R k f u) (hx : x ∈ disk n R) (Y : Mat n) :
    linear k u x Y = value k u x ^ 2 * lin k x (Hess u x) Y := by
  let A := tauMat (support u) x
  have he : w x • A = Hess u x := by
    unfold A
    rw [tauMat_eq (support_cd2 (h.reg.c2 _ hx)),lift_support,
      smul_inv_smul₀ (w_pos x).ne']
  have hp : recipSigma k x (w x • A) ≠ 0 := by
    rw [he,h.eqn _ hx]
    exact (h.rhs_pos hx).ne'
  have hg : DifferentiableAt ℝ (recipSigma k x) (w x • A) := by
    rw [he]
    exact (recipSigma_fixed (h.level _ hx)).differentiableAt (by simp)
  have hr := root_derivative _ _ _ Y hg hp
  rw [he] at hr
  rw [h.value_eq hx,← h.eqn _ hx]
  exact hr

theorem lin_cont (h : BallEq R k f u) (hx : x ∈ disk n R) :
    ContinuousAt (fun y => lin k y (Hess u y)) x :=
  cont_lin continuousAt_id (cd3_Hess (h.reg _ hx)).continuousAt (h.level _ hx)

theorem value_cont (h : BallEq R k f u) :
    ContinuousOn (value k u) (disk n R) := by
  have hh : ContinuousOn f (disk n R) := by
    have hc : ContinuousOn (composed k u) (disk n R) := fun x hx =>
      ((recipSigma_cd (h.level _ hx)).continuousAt.comp (f:=fun y => (y,Hess u y))
        (continuousAt_id.prodMk (cd3_Hess (h.reg _ hx)).continuousAt)).continuousWithinAt
    exact hc.congr (fun _ hx => (h.eqn _ hx).symm)
  exact ((w_smooth.continuous.continuousOn).div hh
    (fun _ hx => (h.rhs_pos hx).ne')).congr fun _ hx => h.value_eq hx

theorem linear_cont (h : BallEq R k f u) :
    ContinuousOn (linear k u) (disk n R) := by
  have hh : ContinuousOn (fun x => lin k x (Hess u x)) (disk n R) :=
    fun _ hy => (h.lin_cont hy).continuousWithinAt
  refine ((h.value_cont.pow 2).smul hh).congr fun _ hx => ?_
  exact ContinuousLinearMap.ext (h.linear_eq hx)

set_option maxHeartbeats 550000 in
theorem connection_bound (h : BallEq R k f u) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ disk n R, ∀ z : E n,
      lin k x (Hess u x) (symOuter (drift x) z) ≤ B * ‖z‖ := by
  let S := disk n R ×ˢ sphere (0:E n) 1
  let G (p : E n × E n) := lin k p.1 (Hess u p.1) (symOuter (drift p.1) p.2)
  have hc : ContinuousOn G S := by
    intro p hp
    exact (((h.lin_cont hp.1).comp continuousAt_fst).clm_apply
      (cont_symOuter ((drift_cd _).continuousAt.comp continuousAt_fst)
        continuousAt_snd)).continuousWithinAt
  obtain ⟨B,hB⟩ := ((disk_compact n R).prod (isCompact_sphere _ _)).bddAbove_image hc
  refine ⟨max B 0,le_max_right _ _,fun x hx z => ?_⟩
  by_cases hz : z = 0
  · subst z
    rw [show symOuter (drift x) 0 = 0 from map_zero (symTensor n (drift x)),map_zero,norm_zero,mul_zero]
  have hp := norm_pos_iff.mpr hz
  have he : G (x,‖z‖⁻¹ • z) ≤ B :=
    hB ⟨(x,‖z‖⁻¹ • z),⟨hx,mem_sphere_zero_iff_norm.mpr (by simp [hz])⟩,rfl⟩
  unfold G at he
  simp only [symOuter_smul_right,map_smul,smul_eq_mul,← div_eq_inv_mul] at he
  exact (div_le_iff₀ hp).mp (he.trans (le_max_left _ _))

theorem spherical_viscosity (h : BallEq R k f u) :
    ∃ C : ℝ, 0 ≤ C ∧ SphericalViscosity R k u C := by
  obtain ⟨C,hC,hv⟩ := h.viscosity_inequality
  obtain ⟨B,hB,hb⟩ := h.connection_bound
  obtain ⟨A,hA⟩ := (disk_compact n R).bddAbove_image (h.value_cont.pow 2)
  refine ⟨max A 0 * (C+B),mul_nonneg (le_max_right _ _) (add_nonneg hC hB),
    fun x hx ψ hc he ht => ?_⟩
  have hm := mem_disk.mpr hx.le
  have ha : value k u x ^ 2 ≤ A := hA ⟨x,hm,rfl⟩
  have hp : 0 ≤ ψ x := by
    rw [he,h.leastRadius_lower hm]
    simpa only [zero_mul] using h.nn x hm
  have hg : ‖gradient ψ x‖ ≤ gradientLength ψ x := by
    rw [gradientLength,gradient_norm]
    exact norm_le_rootNorm _ _
  rw [h.linear_eq hm,sphericalHessian_eq,map_add,mul_assoc]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg (value k u x)))
    (mul_le_mul_of_nonneg_right (ha.trans (le_max_left _ _))
      (mul_nonneg (add_nonneg hC hB) (add_nonneg hp ((norm_nonneg _).trans hg))))
  rw [add_mul]
  exact add_le_add ((hv x hx ψ hc he ht).trans (mul_le_mul_of_nonneg_left
    (add_le_add_right hg _) hC)) ((hb _ hm _).trans (mul_le_mul_of_nonneg_left
    (hg.trans (le_add_of_nonneg_left hp)) hB))

theorem linear_pos (h : BallEq R k f u) (hx : x ∈ disk n R) (ha : a ≠ 0) :
    0 < linear k u x (outer a a) := by
  rw [h.linear_eq hx]
  exact mul_pos (sq_pos_of_pos (h.value_pos hx)) (h.elliptic hx ha)

end BallEq

end CapillaryCM.FRT
