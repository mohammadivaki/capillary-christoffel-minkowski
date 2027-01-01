import CapillaryCM.Full.Rim
import CapillaryLp.Center

/-! # Regularity at the pole by interior translation

Adapted from the local Dirichlet and implicit function proofs in CapillaryLp for the full
Robin space, including the horizontal translation modes.
-/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.FullDisk.Interior

open CapillaryLp.DiskSpace CapillaryLp.DiskSpace.Interior

variable {n : ℕ} {R r : ℝ} {α β : ℝ≥0} {x y : E n}

open Matrix
open scoped Matrix.Norms.Elementwise

variable {k : ℕ} {a : ℝ} {u f g : E n → ℝ} {v : Solution n R α} {z : LocalH n r β (Record n)}

theorem equation_level (h : Level k a g v) (hx : x ∈ disk n R) :
    equation k a (fields g (lift v) x) = 0 := by
  change lift v x ^ (-a) * area k (lift v) x - g x = 0
  have hp := h.pos _ hx
  rw [h.eq _ hx,Real.rpow_neg hp.le]
  have := Real.rpow_pos_of_pos hp a
  field_simp
  ring

theorem linearized_elliptic (hR : 0 < R) (hk : 1 ≤ k) (hkn : k ≤ n)
    (hα : 0 < α) (hle : α ≤ 1) (ha : 0 ≤ a) (h : Level k a g v) :
    EllipticOn R α (leading k a ∘ coefficients (lift v)) (orderZero k a ∘ coefficients (lift v)) := by
  have hc : Holds α (coefficients (lift v)) (disk n R) := by
    have hw : Holds α (Hess w) (disk n R) :=
        holds_c1 hle (disk_compact _ _) (fun _ _ => cd3_Hess (w_smooth.of_le (by simp)).contDiffAt)
    exact (lift_holds _).prod ((Hess_holds hR _).prod hw)
  have hp (x : E n) (hx : x ∈ disk n R) : 0 < area k (lift v) x := by
    rw [h.eq _ hx]
    exact mul_pos (h.rhs _ hx) (Real.rpow_pos_of_pos (h.pos _ hx) _)
  refine ⟨hc.comp hα (disk_compact _ _) (fun _ hx => leading_cd k a (h.pos _ hx)),
    hc.comp hα (disk_compact _ _) (fun _ hx => orderZero_cd k a (h.pos _ hx)),?_,?_⟩
  · intro x hx b hb
    rw [Function.comp_apply,leading_apply hkn]
    exact mul_pos (Real.rpow_pos_of_pos (h.pos _ hx) _)
      (mul_pos (by positivity) (slot_pos hk hkn (h.hess_psd hR hx)
        (Hess_w_pos _) (hp _ hx) hb))
  · intro x hx
    exact mul_nonneg (Real.rpow_pos_of_pos (h.pos _ hx) _).le (mul_nonneg ha
      (div_pos (hp _ hx) (h.pos _ hx)).le)

theorem fields_holds (hR : 0 < R) (ha : α ≤ 1) (hg : ContDiff ℝ ∞ g)
    (v : Solution n R α) : Holds α (fields g (lift v)) (disk n R) := by
  have hc := (fields_smooth hg (model_smooth (n:=n) R)).fst.of_le
    (by simp : (1:WithTop ℕ∞) ≤ ∞)
  exact (holds_c1 ha (disk_compact _ _) (fun _ _ => hc.contDiffAt)).prod
    ((lift_holds _).prod (D2_holds hR _))

theorem fields_diff (hR : 0 < R) (hb : β < α) (ha : α ≤ 1) (v : Solution n R α)
    (hf : ContDiff ℝ ∞ f) (g : E n → ℝ)
    (he : ∀ᶠ y in 𝓝 0, ∀ x, ‖x‖ = R/2 → lift v (x+y) = f (x+y))
    {B W : E n → LocalH n (R/2) β (Record n)}
    (hB : ∀ᶠ y in 𝓝 0, ∀ p : subball n (R/2), B y p = fields g f (p.val+y))
    (hW : ∀ᶠ y in 𝓝 0, ∀ p : subball n (R/2), W y p = fields g (lift v) (p.val+y)) :
    ∀ᶠ y in 𝓝 0, ∃ z, B y + encode (hb.le.trans ha) z = W y := by
  filter_upwards [he,hB,hW,shift_near (half_lt_self hR)] with y hy hb' hw hy'
  obtain ⟨q,hq⟩ := shift_encode (lift_cd hR v) hf (half_pos hR) ha hb.le (D2_holds hR v) hy' hy
  refine ⟨q,HolderSpace.ext fun p => ?_⟩
  rw [HolderSpace.add_apply,hb',hw,hq]
  simp [fields]

theorem center (hR : 0 < R) (hk : 1 ≤ k) (hkn : k ≤ n)
    (hα : 0 < α) (ha : α ≤ 1) (hp : 0 ≤ a)
    (h : Level k a g v) (hg : ContDiff ℝ ∞ g) :
    ContDiffAt ℝ ∞ (lift v) 0 := by
  obtain ⟨β,hβ,hb⟩ := exists_between hα
  have hr := half_lt_self hR
  obtain ⟨f,hf,he⟩ := outside_data hR (fun _ hx hn =>
    h.noncentral hR hk hkn hg.contDiffOn hα ha hx hn)
  have hc := fields_holds hR ha hg v
  obtain ⟨W,hW,hW'⟩ := translate_cont hr hα hb hc
  obtain ⟨B,hB,hB'⟩ := translate_smooth (hb.le.trans ha) (fields_smooth hg hf) (R/2)
  have hz (p : subball n (R/2)) : W 0 p = fields g (lift v) p :=
    by simpa using hW'.self_of_nhds p
  obtain ⟨hG,hG'⟩ := equation_smooth (z:=W 0) k a h.pos (hc.cont hα)
    (fun p => ⟨_,mem_large hr.le p,(hz p).symm⟩)
  have hl := linearized_elliptic hR hk hkn hα ha hp h
  have hi : (localD k a (W 0) (hb.le.trans ha)).IsInvertible := by
    refine hl.inv (by omega) hr.le hβ hb ha ?_
    intro q p
    exact localD_apply hkn hr.le _ h.pos (hc.cont hα) hz q q.val.extend_apply p
  have hw : ∀ᶠ y in 𝓝 0, post (equation k a) (W y) = 0 := by
    filter_upwards [hW.eventually hG',shift_near hr,hW'] with y hy hy' hw
    refine HolderSpace.ext fun p => ?_
    rw [hy p,hw p,HolderSpace.zero_apply]
    exact equation_level h (shift_mem hy' (subball_mem p))
  have hs : ContDiffAt ℝ ∞ W 0 :=
    affine_implicit hB hW hG (L:=encode (hb.le.trans ha)) hi
      (fields_diff hR hb ha v hf g he hB' hW') hw
  let p : subball n (R/2) := ⟨0,mem_ball_self (half_pos hR)⟩
  have hd : ContDiffAt ℝ ∞ (fun t => W t p) 0 :=
    (HolderSpace.evalCLM (Y:=Record n) p).contDiff.contDiffAt.comp 0 hs
  refine hd.snd.fst.congr_of_eventuallyEq ?_
  filter_upwards [hW'] with t ht
  simp [ht p,fields,p]

end CapillaryLp.FullDisk.Interior
