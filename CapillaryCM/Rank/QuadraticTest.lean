import CapillaryCM.Rank.JetLimit
import CapillaryLp.PullWeight

/-! # Quadratic lower tests for a single component
-/
noncomputable section

open Set Metric Filter Topology Matrix
open scoped RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryCM.FRT

open CapillaryLp CapillaryLp.RankEquation

variable {n k : ℕ} {R A C r : ℝ} {a b c x y : E n} {u v f ψ : E n → ℝ}

variable {L : E n →L[ℝ] E n} {H : Bil n}

def correctionTerm (H : Bil n) (L : E n →L[ℝ] E n) (x y : E n) :=
  H (L (y-x)) (L (y-x))

def penalty (L : E n →L[ℝ] E n) (x y : E n) :=
  ‖y-x‖^2 + ‖L (y-x)‖^2

theorem correction_cd (H : Bil n) (L : E n →L[ℝ] E n) (x : E n) :
    ContDiffAt ℝ 2 (correctionTerm H L x) x := by
  have hc : ContDiffAt ℝ 2 (fun y => L (y-x)) x :=
    L.contDiff.contDiffAt.comp x (contDiffAt_id.sub contDiffAt_const)
  exact (H.contDiff.contDiffAt.comp x hc).clm_apply hc

theorem penalty_cd (L : E n →L[ℝ] E n) (x : E n) :
    ContDiffAt ℝ 2 (penalty L x) x := by
  have hc : ContDiffAt ℝ 2 (fun y => y-x) x := contDiffAt_id.sub contDiffAt_const
  have hd : ContDiffAt ℝ 2 (fun y => L (y-x)) x := L.contDiff.contDiffAt.comp x hc
  unfold penalty
  simpa only [real_inner_self_eq_norm_sq] using (hc.inner ℝ hc).add (hd.inner ℝ hd)

theorem correction_hess (H : Bil n) (L : E n →L[ℝ] E n) (x b : E n) :
    D2 (correctionTerm H L x) x b b = 2 * H (L b) (L b) := by
  let G (y : E n) := L (y-x)
  have hc : ContDiffAt ℝ 2 G x :=
    L.contDiff.contDiffAt.comp x (contDiffAt_id.sub contDiffAt_const)
  have hf : ContDiffAt ℝ 2 (fun z => H z z) (G x) :=
    H.contDiff.contDiffAt.clm_apply contDiffAt_id
  have he : fderiv ℝ G = fun _ => L := by
    funext y
    exact (L.hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const x)).fderiv
  have hD : D2V G x = 0 := by simp [D2V,he]
  change D2 ((fun z => H z z) ∘ G) x b b = _
  rw [D2_comp hf hc,he,hD]
  simpa using D2_bilin H 0 1 (G x) (L b)

theorem BallEq.lower (h : BallEq R k f u) (hx : ‖x‖ < R) (ha : ‖a‖ = 1)
    (hc : ContDiffAt ℝ 2 ψ x) (he : ψ x = D2 u x a a)
    (ht : ∀ δ : ℝ, 0 < δ → ∀ᶠ y in 𝓝 x, y ≠ x →
      ψ y - δ * penalty L x y < D2 u y a a) :
    lin k x (Hess u x) (Hess ψ x) ≤
      DD (operator k) (x,Hess u x) (jetDir u a x) (jetDir u a x) := by
  let B := lin k x (Hess u x)
  have hl : Tendsto (fun δ : ℝ => B (Hess ψ x) - δ * B (Hess (penalty L x) x))
      (𝓝[>] 0) (𝓝 (B (Hess ψ x))) := by
    have hh : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using (tendsto_const_nhds (x:=B (Hess ψ x))).sub
      (hh.mul (tendsto_const_nhds (x:=B (Hess (penalty L x) x))))
  refine le_of_tendsto hl ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  have hs : ContDiffAt ℝ 2 (δ • penalty L x) x := contDiffAt_const.smul (penalty_cd L x)
  have hq : (ψ - δ • penalty L x) x = D2 u x a a := by simp [he,penalty]
  have hi := h.strict_lower hx ha (ψ:=ψ-δ • penalty L x) (hc.sub hs) hq (ht δ hδ)
  rw [Hess_sub hc hs,Hess_smul (penalty_cd L x),map_sub,map_smul,smul_eq_mul] at hi
  exact hi

end CapillaryCM.FRT
