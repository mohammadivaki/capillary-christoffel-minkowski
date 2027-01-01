import CapillaryCM.Full.Estimate
import CapillaryLp.Nonlinear
import CapillaryLp.PolynomialSolution

/-! # Mixed Hessians on the positive cone

Adapted from the nonlinear operator and derivative proofs in CapillaryLp for the full
Robin space, including the horizontal translation modes.
-/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.FullDisk

open CapillaryLp.DiskSpace

variable {n : ℕ} {R : ℝ} {α β : ℝ≥0} {x y : E n}

open Matrix
open scoped Matrix.Norms.Elementwise

abbrev Parameters (n : ℕ) (R : ℝ) (α : ℝ≥0) := ℝ × Solution n R α
abbrev Argument (n : ℕ) (R : ℝ) (α : ℝ≥0) := Parameters n R α × Solution n R α
abbrev Entries (n : ℕ) := (ℝ × Bil n) × Fields n

def collectL : Argument n R α →L[ℝ] H n R α (Entries n) :=
  HolderSpace.prodMkL ∘L
    (((HolderSpace.prodMkL ∘L ((HolderSpace.constL ∘L ContinuousLinearMap.fst ℝ _ _).prod
      (hess ∘L ContinuousLinearMap.snd ℝ _ _))) ∘L ContinuousLinearMap.fst ℝ _ _).prod
      ((space n R α).subtypeL ∘L ContinuousLinearMap.snd ℝ _ _))

def densityF (k : ℕ) (d : Entries n) :=
  d.2.1 ^ (-d.1.1) * md k (matOf n d.2.2.2) (matOf n d.1.2)

def curvature (k : ℕ) (z : Argument n R α) : Target n R α :=
  project (post (densityF k) (collectL z))

def density (k : ℕ) (z : Argument n R α) (x : E n) :=
  lift z.2 x ^ (-z.1.1) * mixedHess k (lift z.2) (lift z.1.2) x

def Pos (u : Solution n R α) := Positive R (lift u)

variable {k : ℕ} {a : ℝ} {w₀ u v : Solution n R α} {z : Argument n R α}

theorem collectL_apply (z : Argument n R α) (p : disk n R) :
    collectL z p = ((z.1.1,(z.1.2.val p).2.2),z.2.val p) := by
  simp [collectL]

theorem densityF_apply (hR : 0 < R) (k : ℕ) (z : Argument n R α) (p : disk n R) :
    densityF k (collectL z p) = density k z p := by
  have hm (u : E n → ℝ) (x : E n) : matOf n (D2 u x) = Hess u x := by
    ext i j
    rw [Hess_apply]
    rfl
  simp [densityF,collectL_apply,jet_at hR,density,mixedHess,hm]

theorem densityF_cd (k : ℕ) {z : Entries n} (hz : 0 < z.2.1) :
    ContDiffAt ℝ ∞ (densityF k) z :=
  (contDiffAt_snd.fst.rpow contDiffAt_fst.fst.neg hz.ne').mul
    (md_cd ((matOf n).contDiff.contDiffAt.comp z contDiffAt_snd.snd.snd)
      ((matOf n).contDiff.contDiffAt.comp z contDiffAt_fst.snd) k)

theorem densityF_near (k : ℕ) (h : Pos z.2) (p : disk n R) :
    SmoothNear (densityF k) (collectL z p) := by
  have hp : 0 < (collectL z p).2.1 := by
    rw [collectL_apply]
    have he := h p p.2
    rw [lift_in _ p.2,raw_coe] at he
    exact he
  exact ((continuous_snd.fst.continuousAt).eventually (lt_mem_nhds hp)).mono fun _ hz =>
    densityF_cd k hz

theorem curvature_cd (k : ℕ) (h : Pos z.2) : ContDiffAt ℝ ∞ (curvature k) z :=
  project.contDiff.contDiffAt.comp z
    ((post_smooth (densityF_near (z:=z) k h)).1.comp z collectL.contDiff.contDiffAt)

theorem curvature_near (hR : 0 < R) (k : ℕ) (h : Pos z.2) :
    ∀ᶠ y in 𝓝 z, ∀ p : disk n R, (curvature k y).val p = density k y p := by
  have he := collectL.continuous.continuousAt.eventually (post_smooth (densityF_near (z:=z) k h)).2
  filter_upwards [he] with y hy
  exact project_eq (fun p => (hy p).trans (densityF_apply hR k y p))

theorem curvature_apply (hR : 0 < R) (k : ℕ) (h : Pos z.2) (p : disk n R) :
    (curvature k z).val p = density k z p :=
  (curvature_near hR k h).self_of_nhds p

def derivative (k : ℕ) (z : Argument n R α) : Lin n R α :=
  fderiv ℝ (curvature k) z ∘L ContinuousLinearMap.inr ℝ _ _

def variation (k : ℕ) (z : Argument n R α) (v : Solution n R α) (x : E n) :=
  lift z.2 x ^ (-z.1.1) * ((k:ℝ) * mixedVariation k (lift z.2) (lift z.1.2) (lift v) x -
    z.1.1 * (mixedHess k (lift z.2) (lift z.1.2) x / lift z.2 x) * lift v x)

theorem derivative_cont (k : ℕ) (h : Pos z.2) :
    ContinuousAt (derivative (n:=n) (R:=R) (α:=α) k) z :=
  ((curvature_cd k h).continuousAt_fderiv (by simp)).clm_comp continuousAt_const

theorem affine_deriv {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (a b : Y) :
    HasDerivAt (fun t : ℝ => a + t • b) b 0 := by
  simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const b).const_add a

theorem density_deriv (hR : 0 < R) (hk : k ≤ n) (h : Pos z.2)
    (hx : x ∈ disk n R) (v : Solution n R α) :
    HasDerivAt (fun t : ℝ => density k (z.1,z.2 + t • v) x) (variation k z v x) 0 := by
  have hp := h _ hx
  have hf := (affine_deriv (lift z.2 x) (lift v x)).rpow_const (p:=-z.1.1)
    (Or.inl (by simpa using hp.ne'))
  have hg := md_hasDeriv hk (affine_deriv (Hess (lift z.2) x) (Hess (lift v) x))
    (hasDerivAt_const (0:ℝ) (Hess (lift z.1.2) x))
  have he (t : ℝ) : Hess (lift z.2 + t • lift v) x =
      Hess (lift z.2) x + t • Hess (lift v) x := by
    have hc := lift_c2 hR v _ hx
    rw [Hess_add (lift_c2 hR z.2 _ hx) (show ContDiffAt ℝ 2 (t • lift v) x from
      contDiffAt_const.smul hc),Hess_smul hc]
  simp only [density,mixedHess,map_add,map_smul,he,Pi.add_apply,Pi.smul_apply]
  apply (hf.fun_mul hg).congr_deriv
  simp only [zero_smul,add_zero,map_zero,mul_zero,variation,mixedVariation,mixedHess,
    Real.rpow_sub_one hp.ne']
  ring

def evalT (p : disk n R) : Target n R α →L[ℝ] ℝ :=
  HolderSpace.evalCLM p ∘L (target n R α).subtypeL

@[simp] theorem evalT_apply (p : disk n R) (f : Target n R α) : evalT p f = f.val p := rfl

theorem derivative_apply (hR : 0 < R) (hk : k ≤ n) (h : Pos z.2)
    (v : Solution n R α) (p : disk n R) : (derivative k z v).val p = variation k z v p := by
  let g (t : ℝ) := z + t • ((0,v) : Argument n R α)
  have he : g 0 = z := by simp [g]
  have hg : HasDerivAt g (0,v) 0 := affine_deriv _ _
  have hd : HasFDerivAt (curvature k) (fderiv ℝ (curvature k) z) (g 0) := by
    rw [he]
    exact ((curvature_cd k h).differentiableAt (by simp)).hasFDerivAt
  have ht := (evalT p).hasFDerivAt.comp_hasDerivAt 0 (hd.comp_hasDerivAt 0 hg)
  refine ht.unique ((density_deriv hR hk h p.2 v).congr_of_eventuallyEq ?_)
  have hc : Tendsto g (𝓝 0) (𝓝 z) := he ▸ hg.continuousAt
  filter_upwards [hc.eventually (curvature_near hR k h)] with t ht
  simp only [Function.comp_apply,evalT_apply,ht]
  have hz : g t = (z.1,z.2 + t • v) := Prod.ext (by simp [g]) rfl
  rw [hz]

theorem derivative_raw (hR : 0 < R) (hk : k ≤ n) (h : Pos z.2)
    (v : Solution n R α) (hx : x ∈ disk n R) :
    raw (derivative k z v).val x = variation k z v x := by
  rw [raw_apply _ hx,derivative_apply hR hk h]

structure Strict (u : Solution n R α) : Prop where
  cap : Cap R (lift u)
  pos : Pos u

theorem strict_of_eq (hR : 0 < R) {f : E n → ℝ} (hf : Cap R f) (hp : Positive R f)
    (hu : EqOn (lift u) f (disk n R)) : Strict u := by
  refine ⟨⟨lift_c2 hR _,?_,lift_robin hR _⟩,fun x hx => (hp x hx).trans_eq (hu hx).symm⟩
  intro x hx b hb
  rw [← form_Hess (lift_c2 hR u x hx),disk_Hess_eq hR (lift_c2 hR u) hf.reg hu hx,
    form_Hess (hf.reg x hx)]
  exact hf.pos x hx b hb

theorem exists_quad (n : ℕ) (hR : 0 < R) (ha : α ≤ 1) :
    ∃ b : Solution n R α, Strict b ∧ EqOn (lift b) (parabola R) (disk n R) := by
  have hc : ∀ x ∈ disk n R, ContDiffAt ℝ 3 (parabola R) x :=
    fun _ _ => ((quad_smooth n).of_le (by simp : (3:WithTop ℕ∞) ≤ ∞)).contDiffAt.add contDiffAt_const
  obtain ⟨b,hb⟩ := bundle_c3 ha hc (parabola_cap _ _).robin
  exact ⟨b,strict_of_eq hR (parabola_cap _ _) (parabola_pos _ hR) hb,hb⟩

theorem Strict.mix (hu : Strict u) (hv : Strict v) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    Strict ((1-t) • u + t • v) := by
  rcases ht.1.eq_or_lt with he|ht'
  · simpa [← he] using hu
  rcases ht.2.eq_or_lt with he|ht''
  · simpa [he] using hv
  refine ⟨?_,?_⟩
  · rw [map_add,map_smul,map_smul]
    exact (hu.cap.smul (sub_pos.mpr ht'')).add (hv.cap.smul ht')
  · intro x hx
    rw [map_add,map_smul,map_smul,Pi.add_apply,Pi.smul_apply,Pi.smul_apply]
    exact add_pos (mul_pos (sub_pos.mpr ht'') (hu.pos x hx)) (mul_pos ht' (hv.pos x hx))

theorem eval_joint (hα : 0 < α) :
    Continuous (fun p : Solution n R α × disk n R => p.1.val p.2) :=
  ((HolderSpace.continuous_evalCLM hα).comp continuous_snd).clm_apply
    (continuous_subtypeVal.comp continuous_fst)

theorem pos_near (hα : 0 < α) (h : Pos u) : ∀ᶠ v in 𝓝 u, Pos v := by
  have he : ∀ᶠ v in 𝓝 u, ∀ p : disk n R, 0 < (v.val p).1 := by
    suffices ∀ᶠ v in 𝓝 u, ∀ p ∈ (univ : Set (disk n R)), 0 < (v.val p).1 by simpa using this
    refine isCompact_univ.eventually_forall_of_forall_eventually ?_
    intro p _
    apply (eval_joint hα).fst.continuousAt.eventually
    apply lt_mem_nhds
    have hh := h p p.2
    rw [lift_in _ p.2,raw_coe] at hh
    exact hh
  filter_upwards [he] with v hv
  intro x hx
  rw [lift_in _ hx,raw_apply _ hx]
  exact hv ⟨x,hx⟩

theorem strict_near (hR : 0 < R) (hα : 0 < α) (h : Strict u) :
    ∀ᶠ v in 𝓝 u, Strict v := by
  let S := (univ : Set (disk n R)) ×ˢ sphere (0:E n) 1
  have hc : IsCompact S := isCompact_univ.prod (isCompact_sphere _ _)
  have he : ∀ᶠ v in 𝓝 u, ∀ p ∈ S, (0:ℝ) < (v.val p.1).2.2 p.2 p.2 := by
    refine hc.eventually_forall_of_forall_eventually ?_
    intro p hp
    have hd : Continuous (fun z : Solution n R α × disk n R × E n =>
        (z.1.val z.2.1).2.2 z.2.2 z.2.2) :=
      ((((eval_joint hα).comp (continuous_fst.prodMk continuous_snd.fst)).snd.snd).clm_apply
        continuous_snd.snd).clm_apply continuous_snd.snd
    exact hd.continuousAt.eventually (lt_mem_nhds (by
      simp only [jet_at hR]
      exact h.cap.pos _ p.1.2 p.2
        (norm_pos_iff.mp (by rw [mem_sphere_zero_iff_norm.mp hp.2]; norm_num))))
  filter_upwards [he,pos_near hα h.pos] with v hv hp
  refine ⟨⟨lift_c2 hR _,fun x hx => pos_unit_iff.mpr fun b hb => ?_,lift_robin hR _⟩,hp⟩
  have hb' := hv (⟨x,hx⟩,b) ⟨mem_univ _,mem_sphere_zero_iff_norm.mpr hb⟩
  rw [jet_at hR] at hb'
  exact hb'

end CapillaryLp.FullDisk
