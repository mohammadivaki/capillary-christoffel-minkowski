import CapillaryCM.Rank.DerivativeEquation
import CapillaryCM.Rank.Stability

/-! # The second derivative of the equation at a lower contact

The difference quotients of the first derivative converge locally uniformly.
Only the contraction of their Hessians needs to converge.
-/
noncomputable section

open Set Metric Filter Topology Matrix
open scoped RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryCM.FRT

open CapillaryLp CapillaryLp.RankEquation

variable {n k : ℕ} {R A C r : ℝ} {a b c x y : E n} {u v f ψ : E n → ℝ}

open CapillaryLp.DiskSpace.LLN

theorem limit_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {l : Filter (ℝ × E n)} {L : ℝ × E n → X →L[ℝ] ℝ} {M : X →L[ℝ] ℝ}
    {v : ℝ × E n → X} {b : X} (hl : Tendsto L l (𝓝 M)) (hv : Tendsto v l (𝓝 b)) :
    Tendsto (fun p => L p (v p)) l (𝓝 (M b)) := by
  have hc : Continuous (fun p : (X →L[ℝ] ℝ) × X => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  exact (hc.tendsto (M,b)).comp (hl.prodMk_nhds hv)

theorem hessian_at (hc : ContDiffAt ℝ 2 u x) : ContinuousAt (Hess u) x :=
  (matOf n).continuous.continuousAt.comp (((hc.fderiv_right (m:=1) (by norm_num)).fderiv_right (m:=0) (by simp)).continuousAt)

namespace BallEq

theorem difference_limit (h : BallEq R k f u) (hx : ‖x‖ < R) (ha : ‖a‖ = 1) :
    Tendsto (fun p : ℝ × E n => lin k p.2 (Hess u p.2)
      (Hess (quotient (directional a u) a p.1) p.2)) (through x)
      (𝓝 (DD (operator k) (x,Hess u x) (jetDir u a x) (jetDir u a x) - D2 f x a a)) := by
  have hm := mem_disk.mpr hx.le
  have hl := quotient_limit (h.linearization_cd hm) ha
  erw [h.linearization_D hm a] at hl
  have hd : ContinuousAt (fderiv ℝ (Hess u)) x :=
    ((cd3_Hess (h.reg _ hm)).fderiv_right (m:=0) (by simp)).continuousAt
  have ht : ContinuousAt (jetDir u a) x :=
    continuousAt_const.prodMk (hd.clm_apply continuousAt_const)
  have he := limit_apply hl (ht.tendsto.comp (shift_tendsto x a))
  have hf : ContDiffAt ℝ 1 (directional a f) x :=
    ((h.rhs _ hm).fderiv_right (m:=1) (by norm_num)).clm_apply contDiffAt_const
  have hh := quotient_limit hf ha
  rw [D_directional (h.rhs _ hm)] at hh
  refine (he.sub hh).congr' ?_
  have hi : ∀ᶠ p in through x, ‖p.2‖ < R := tendsto_snd.eventually (around hx)
  filter_upwards [hi,(shift_tendsto x a).eventually (around hx)] with p hp hq
  exact (h.difference_eq hp hq).symm

theorem strict_lower (h : BallEq R k f u) (hx : ‖x‖ < R) (ha : ‖a‖ = 1)
    (hc : ContDiffAt ℝ 2 ψ x) (he : ψ x = D2 u x a a)
    (ht : ∀ᶠ y in 𝓝 x, y ≠ x → ψ y < D2 u y a a) :
    lin k x (Hess u x) (Hess ψ x) ≤
      DD (operator k) (x,Hess u x) (jetDir u a x) (jetDir u a x) := by
  by_contra! hlt
  let V := quotient (directional a u) a
  let U (t : ℝ) := V t - ψ
  let P (t : ℝ) (y : E n) := ‖y‖ < R ∧ ContDiffAt ℝ 2 (V t) y ∧
    ContDiffAt ℝ 2 ψ y ∧ lin k y (Hess u y) (Hess (V t) y) < lin k y (Hess u y) (Hess ψ y)
  have hm := mem_disk.mpr hx.le
  have hl : ContinuousAt (fun y => lin k y (Hess u y)) x :=
    (lin_cd (h.level _ hm)).continuousAt.comp (f:=fun y => (y,Hess u y))
      (continuousAt_id.prodMk (hessian_at (h.reg.c2 _ hm)))
  have hb := (h.difference_limit hx ha).eventually_lt
    ((hl.clm_apply (hessian_at hc)).tendsto.comp (show Tendsto Prod.snd (through x) (𝓝 x)
      from tendsto_snd)) (lt_of_le_of_lt (sub_le_self _ (h.convex _ hm a)) hlt)
  have hd : ∀ᶠ p in through x, ContinuousAt (U p.1) p.2 ∧ P p.1 p.2 := by
    have hi : ∀ᶠ p in through x, ‖p.2‖ < R ∧ ContDiffAt ℝ 2 ψ p.2 :=
      tendsto_snd.eventually ((around hx).and (hc.eventually (by simp)))
    filter_upwards [hi,(shift_tendsto x a).eventually (around hx),hb] with p hp hq hg
    have hv : ContDiffAt ℝ 2 (V p.1) p.2 := quotient_cd
      (directional_cd (h.reg _ (mem_disk.mpr hp.1.le)) a)
      (directional_cd (h.reg _ (mem_disk.mpr hq.le)) a)
    exact ⟨(hv.sub hp.2).continuousAt,hp.1,hv,hp.2,hg⟩
  have hU : ∀ᶠ y in 𝓝 x, Tendsto (fun p : ℝ × E n => U p.1 p.2)
      (through y) (𝓝 (D2 u y a a - ψ y)) := by
    filter_upwards [around hx,hc.eventually (by simp)] with y hy hψ
    exact (directional_limit (h.reg _ (mem_disk.mpr hy.le)) ha).sub
      (hψ.continuousAt.tendsto.comp tendsto_snd)
  obtain ⟨t,y,⟨hy,hv,hψ,hg⟩,hm⟩ := contact_near (u:=fun y => D2 u y a a - ψ y) hU
    (ht.mono fun y hy hne => by rw [he,sub_self]; exact sub_pos.mpr (hy hne)) hd
  have hs := local_min_psd (hv.sub hψ) hm
  change (Hess (V t - ψ) y).PosSemidef at hs
  rw [Hess_sub hv hψ] at hs
  have hi := mem_disk.mpr hy.le
  have hn := lin_nn h.degree h.dim.le (h.psd hi) (h.level _ hi) hs
  rw [map_sub] at hn
  exact hg.not_ge (sub_nonneg.mp hn)

end BallEq

end CapillaryCM.FRT
