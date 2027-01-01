import CapillaryCM.EvenClosed
import CapillaryLp.Existence

/-! # The even path in Theorem 1.2

For t in [0,1] we prescribe (1-t+t φ^(-1/k))^(-k).
Since σₖ is unnormalized, the initial model is scaled by
the inverse kth root of the binomial coefficient.
-/
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace CapillaryCM

open CapillaryLp

variable {n k : ℕ} {R : ℝ} {u v w₀ g f : E n → ℝ} {x y : E n}


variable {t : ℝ} {φ : E n → ℝ}

theorem round_one (hR : 0 < R) (hk : 1 ≤ k) (hkn : k ≤ n) :
    ∃ u : E n → ℝ, ContDiff ℝ ∞ u ∧ EvenOn R u ∧ Solves R k 1 (fun _ => 1) u := by
  let c := initial n k
  have hc : 0 < c := initial_pos hkn
  have hm := model_cap n R
  have hC : (0:ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hkn
  have he : c^k = (n.choose k:ℝ)⁻¹ := by
    have h : (0:ℝ) < k := by exact_mod_cast hk
    unfold c
    rw [← Real.rpow_natCast,initial,
      show 1+(k:ℝ)-1 = k by ring,← Real.rpow_mul hC.le,
      show -(1/(k:ℝ))*k = -1 by field_simp,Real.rpow_neg_one]
  refine ⟨c • model R,contDiff_const.smul (model_smooth _),?_,hm.smul hc,
    fun x _ => mul_pos hc (model_pos hR x),?_⟩
  · intro x hx
    simp [model_even _ _ _ hx]
  intro x hx
  rw [sigma_smul hm.reg hx hkn,he,sigma_model,inv_mul_cancel₀ hC.ne']
  simp

def evenPath (k : ℕ) (f : E n → ℝ) (t : ℝ) := recover k 1 (blend 1 f t)

theorem evenPath_near (k : ℕ) (ht : t ∈ Icc (0:ℝ) 1) (hf : Positive R f)
    (hd : ContDiff ℝ ∞ f) (hx : x ∈ disk n R) :
    DiskSpace.SmoothNear (Function.uncurry (evenPath k f)) (t,x) := by
  let F : ℝ × E n → ℝ := Function.uncurry (blend 1 f)
  have hc : ContDiff ℝ ∞ F := by
    unfold F Function.uncurry blend
    fun_prop
  have hp : 0 < F (t,x) := blend_pos one_pos ht hf x hx
  filter_upwards [hc.continuous.continuousAt.eventually (lt_mem_nhds hp)] with z hz
  exact hc.contDiffAt.rpow_const_of_ne (show 0 < F z from hz).ne'

theorem even_continuation (hR : 0 < R) (hk : 1 ≤ k) (hkn : k ≤ n)
    (hd : ContDiff ℝ ∞ f) (hf : Positive R f) (he : EvenOn R f) (hc : ConvexDatum R (lift f)) :
    DiskSpace.Continuation R k 1 (fun _ => 1) (evenPath k f) where
  compact := isCompact_Icc
  range := fun _ _ => ⟨le_rfl,le_rfl⟩
  exponent := fun _ _ => contDiffAt_const
  data := fun _ ht _ hx => (evenPath_near k ht hf hd hx).self_of_nhds.of_le (by simp)
  pos := fun _ ht x hx => Real.rpow_pos_of_pos (blend_pos one_pos ht hf x hx) _
  smooth := contDiff_const
  joint := fun _ ht _ hx => evenPath_near k ht hf hd hx
  even := fun t _ x hx => by simp [evenPath,recover,blend,he _ hx]
  convex := by
    intro t ht
    apply (blend_datum one_pos ht hc).congr hR
    · intro x hx
      refine cd_lift (cd_transform ?_ (Real.rpow_pos_of_pos (blend_pos one_pos ht hf x hx) _) _ _)
      have hh := (evenPath_near k ht hf hd hx).self_of_nhds
      exact (hh.of_le (by simp : (2:WithTop ℕ∞) ≤ ∞)).comp
        (g:=Function.uncurry (evenPath k f)) x (contDiffAt_const.prodMk contDiffAt_id)
    intro x hx
    rw [lift,lift,evenPath,transform_recover hk le_rfl (blend_pos one_pos ht hf x hx)]
  start := by
    rw [show evenPath k f 0 = fun _ => 1 by ext; simp [evenPath,recover,blend]]
    exact round_one hR hk hkn

theorem theorem_1_2_chart (hR : 0 < R) (hk : 1 ≤ k) (hkn : k < n)
    (hd : Smooth R φ) (hp : Positive R φ) (he : EvenOn R φ) (hc : ConvexDatum R (root k φ)) :
    ∃ u, Solution R k φ u ∧ EvenOn R u := by
  obtain ⟨f,hf,hf',he',hc',heq⟩ := smooth_transformed hR hd hp he hc
  have hh := even_continuation hR hk hkn.le hf hf' he' hc'
  obtain ⟨u,hu,hu',hs⟩ := symmetric_all hh hR hk hkn (right_mem_Icc.mpr zero_le_one)
  have hend : EqOn (evenPath k f 1) φ (disk n R) := by
    intro x hx
    simpa [evenPath,recover,blend,heq hx] using recover_transform hk (q:=1) le_rfl (hp x hx)
  exact ⟨u,Solution.of_solves (hs.replace hend) (fun _ _ => hu.contDiffAt),hu'⟩

end CapillaryCM
