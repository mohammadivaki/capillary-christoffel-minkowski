import CapillaryCM.Full.Shifted

/-! # Local inversion at a positive level of the mixed Hessian

Adapted from the weak pair and implicit function proofs in CapillaryLp for the full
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

variable {k : ℕ} {a : ℝ} {w₀ u v : Solution n R α} {z : Argument n R α}

structure WeakInput (k : ℕ) (z : Argument n R α) : Prop where
  convex : ∀ x ∈ disk n R, ∀ b, 0 ≤ D2 (lift z.2) x b b
  pos : Pos z.2
  right : Strict z.1.2
  lo : 0 < z.1.1
  hi : z.1.1 < k
  level : Positive R (mixedHess k (lift z.2) (lift z.1.2))

theorem WeakInput.psd (h : WeakInput k z) (hR : 0 < R) (hx : x ∈ disk n R) :
    (Hess (lift z.2) x).PosSemidef := by
  apply psd_form
  · exact Matrix.isHermitian_hessianMatrix (lift_c2 hR _ _ hx)
  · intro b
    rw [form_Hess (lift_c2 hR _ _ hx)]
    exact h.convex _ hx b

theorem WeakInput.inj (h : WeakInput k z) (hR : 0 < R) (hk : 1 ≤ k) (hkn : k ≤ n) :
    Function.Injective (derivative k z) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv_zero
  have hc := lift_c2 hR z.2
  have hr := lift_robin hR z.2
  obtain ⟨hs,hf⟩ := weak_pair hR hk hkn (lift_cd hR z.2) h.pos hr h.convex h.right.cap
    (lift_cd hR _) (lift_cd hR v) (lift_robin hR _)
  have hl := variation_cont (by omega) k hc h.right.cap.reg (lift_c2 hR v)
  have hm := mixedHess_cont hc h.right.cap.reg k
  have hk' : (0:ℝ) < k := h.lo.trans h.hi
  let m := mixedHess k (lift z.2) (lift z.1.2)
  let l := mixedVariation k (lift z.2) (lift z.1.2) (lift v)
  have heq : EqOn (lift z.2 + (1:ℝ) • lift v) (lift z.2) (disk n R) := by
    have hl' : ContinuousOn (m + (1:ℝ) • l) (disk n R) := by simpa [m,l] using hm.add hl
    have hv := (lift_c2 hR v).cont
    have hu : ContinuousOn (lift z.2 + (1:ℝ) • lift v) (disk n R) := by simpa using hc.cont.add hv
    have he (x : E n) (_ : x ∈ disk n R) :
        (m + (1:ℝ) • l) x = m x + 1 * l x := rfl
    refine integral_pair_rigidity hR hc.cont hu hm hl' h.pos h.level (div_pos h.lo hk')
      ((div_lt_one hk').mpr h.hi) ?_ ?_ ?_
    · rw [pair_right_add hc.cont hm hl he,pair_left_add hc.cont hv hm,hs]
    · rw [pair_left_add hc.cont hv hl',pair_right_add hc.cont hm hl he,pair_right_add hv hm hl he]
      rw [← hs]
      linarith only [hf]
    · intro x hx
      simp only [Pi.add_apply,one_smul,add_sub_cancel_left,l,m]
      have hi := (derivative_raw hR hkn h.pos v hx).symm
      rw [hv_zero,Submodule.coe_zero,raw_zero,Pi.zero_apply,variation] at hi
      have h₀ := (mul_eq_zero.mp hi).resolve_left (Real.rpow_pos_of_pos (h.pos _ hx) _).ne'
      have hpos := h.pos x hx
      field_simp at h₀ ⊢
      linarith only [h₀]
  apply solution_ext hR
  rw [map_zero]
  intro x hx
  simpa using heq hx

theorem WeakInput.represents (h : WeakInput k z) (hR : 0 < R) (hα : 0 < α)
    (hk : 1 ≤ k) (hkn : k ≤ n) :
    Represents (derivative k z) (leading k z.1.1 ∘ coeffData z)
      (orderZero k z.1.1 ∘ coeffData z) := by
  refine ⟨⟨?_,?_,?_⟩,?_,?_⟩
  · exact (coeff_holds hR z).comp (g:=leading k z.1.1) hα (disk_compact n R)
      (fun _ hx => leading_cd _ _ (h.pos _ hx))
  · intro x hx b hb
    rw [Function.comp_apply,leading_apply hkn]
    exact mul_pos (Real.rpow_pos_of_pos (h.pos _ hx) _)
      (mul_pos (by positivity) (slot_pos hk hkn (h.psd hR hx)
        (h.right.cap.Hess_posDef hx) (h.level _ hx) hb))
  · intro x hx M
    have hn := outer_ne hR (show x ∈ DiskSpace.outer n R from hx.ge)
    have he := slot_mirror hn k (Hess (lift z.2) x) (Hess (lift z.1.2) x) M
    rw [Hess_mirror hR (lift_c2 hR _) (lift_robin hR _) hx,
      Hess_mirror hR (lift_c2 hR _) (lift_robin hR _) hx] at he
    simp only [Function.comp_apply,leading_apply hkn,coeffData,he]
  · exact (coeff_holds hR z).comp (g:=orderZero k z.1.1) hα (disk_compact n R)
      (fun _ hx => orderZero_cd _ _ (h.pos _ hx))
  · intro v x hx
    rw [derivative_raw hR hkn h.pos v hx,Function.comp_apply,Function.comp_apply,leading_apply hkn]
    simp only [variation,mixedVariation,mixedHess,orderZero,coeffData]
    ring

def improve (z : Argument n R α) (t : ℝ) : Argument n R α := (z.1,z.2 + t • z.1.2)

theorem WeakInput.improved (h : WeakInput k z) (hR : 0 < R) {t : ℝ} (ht : 0 < t) :
    RegularInput k (improve z t) := by
  refine ⟨⟨⟨lift_c2 hR _,?_,lift_robin hR _⟩,?_⟩,h.right,h.lo,h.hi⟩
  · intro x hx b hb
    simp only [FullDisk.improve,map_add,map_smul]
    have hc := h.right.cap.smul ht
    rw [D2_add (lift_c2 hR _ x hx) (hc.reg _ hx)]
    exact add_pos_of_nonneg_of_pos (h.convex _ hx b) (hc.pos x hx b hb)
  · intro x hx
    simp only [FullDisk.improve,map_add,map_smul,Pi.add_apply,Pi.smul_apply]
    exact add_pos (h.pos x hx) (mul_pos ht (h.right.pos x hx))

theorem WeakInput.bijective (h : WeakInput k z) (hR : 0 < R) (hα : 0 < α) (ha : α < 1)
    (hk : 1 ≤ k) (hkn : k ≤ n) : Function.Bijective (derivative k z) := by
  let D (t : ℝ) := derivative k (improve z t)
  have he : improve z 0 = z := by simp [improve]
  have hi (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      Function.Injective (D t) ∧ ∃ A c, Represents (D t) A c := by
    rcases ht.1.eq_or_lt with ht'|ht'
    · unfold D
      rw [← ht',he]
      exact ⟨h.inj hR hk hkn,_,_,h.represents hR hα hk hkn⟩
    have hd := h.improved hR ht'
    exact ⟨hd.inj hR hk hkn,_,_,derivative_represents hR hα hk hkn hd.left.cap hd.left.pos hd.right.cap⟩
  have hc : ContinuousOn D (Icc 0 1) := by
    intro t ht
    have hd : Continuous (improve z) := by unfold improve; fun_prop
    have hp : Pos (improve z t).2 := by
      rcases ht.1.eq_or_lt with ht'|ht'
      · rw [← ht',he]; exact h.pos
      exact (h.improved hR ht').left.pos
    exact ((derivative_cont k hp).comp hd.continuousAt).continuousWithinAt
  have ho : Function.Surjective (D 1) := derivative_surjective hR hα ha hk hkn (h.improved hR one_pos)
  have hf := robin_continuation isCompact_Icc isPreconnected_Icc hc (by omega) hR hα ha hi
    (right_mem_Icc.mpr zero_le_one) (left_mem_Icc.mpr zero_le_one) ho
  exact ⟨h.inj hR hk hkn,by simpa only [D,he] using hf⟩

theorem inverse_exists (h : Pos z.2) (hb : Function.Bijective (derivative k z)) :
    ∃ G : Target n R α → Solution n R α,
      ContDiffAt ℝ ∞ G (curvature k z) ∧
      (∀ᶠ v in 𝓝 z.2, G (curvature k (z.1,v)) = v) ∧
      ∀ᶠ f in 𝓝 (curvature k z), curvature k (z.1,G f) = f := by
  let F (v : Solution n R α) := curvature k (z.1,v)
  let L := ContinuousLinearEquiv.ofBijective (derivative k z)
    (LinearMap.ker_eq_bot.mpr hb.1) (LinearMap.range_eq_top.mpr hb.2)
  have hc : ContDiffAt ℝ ∞ F z.2 :=
    (curvature_cd (z:=z) k h).comp (f:=fun v => (z.1,v)) z.2 (contDiffAt_const.prodMk contDiffAt_id)
  have hd : HasFDerivAt F (L : Solution n R α →L[ℝ] Target n R α) z.2 := by
    exact ((curvature_cd (z:=z) k h).differentiableAt (by simp)).hasFDerivAt.comp
      (f:=fun v => (z.1,v)) z.2 ((hasFDerivAt_const (𝕜:=ℝ) z.1 z.2).prodMk (hasFDerivAt_id _))
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hi := hc.hasStrictFDerivAt hd hn
  exact ⟨hc.localInverse hd hn,hc.to_localInverse hd hn,hi.eventually_left_inverse,
    hi.eventually_right_inverse⟩

end CapillaryLp.FullDisk
