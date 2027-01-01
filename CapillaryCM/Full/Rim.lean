import CapillaryCM.Full.RegularOrbit
import CapillaryLp.Punctured

/-! # Recovery of the radial derivative up to the boundary

Adapted from the tangential and radial regularity proofs in CapillaryLp for the full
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

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {m : ℕ} {s : Set (E n)}
  {U : X → Solution n R α} {O : X → End n} {u : E n → ℝ}

variable {b c : E n}

theorem mixed_tangent (hR : 0 < R) (hs : s ⊆ disk n R)
    {V : X × ℝ → Solution n R α}
    (ht : OrbitFamily u (twist O b c) V) (hg : Gradients s m R α u) :
    AllMixed s m (fun t x => fderiv ℝ (lift (tangent V t)) x) := by
  let L : X →L[ℝ] X × ℝ := ContinuousLinearMap.inl ℝ _ _
  have he := ((hg ht).diff (0,1)).pre L
  refine he.congr ?_
  intro x hx
  have hh : (fun t => fderiv ℝ (lift (V t)) x) = fun t => evalFirst x (V t) :=
    funext fun _ => (evalFirst_eq hR (hs hx) _).symm
  have hl : Tendsto L (𝓝 0) (𝓝 0) := by simpa using L.continuous.tendsto 0
  filter_upwards [hl.eventually (pd_eval ht.regular (0,1) evalFirst x)] with t he'
  unfold pd at he' ⊢
  rw [hh,he',evalFirst_eq hR (hs hx)]
  rfl

theorem mixed_angular (hR : 0 < R) (hs : s ⊆ disk n R)
    (ho : SmoothRotations R α u) (h : OrbitFamily u O U)
    (hg : Gradients s m R α u) (hb : ‖b‖ = 1) (c a : E n) :
    AllMixed s m (fun t x => D2 (lift (U t)) x a (skew b c x)) := by
  obtain ⟨V,hv⟩ := ho (h.toMotion.twist hb c)
  have he := mixed_tangent hR hs hv hg
  have hi := he.linear (ContinuousLinearMap.apply ℝ ℝ a)
  have hj := (hg h).linear (ContinuousLinearMap.apply ℝ ℝ (skew b c a))
  refine (hi.sub hj).congr ?_
  intro x hx
  filter_upwards [h.tangent_value hR hb hv] with t ht
  exact angular_deriv hR (lift_c2 hR _) (lift_c2 hR _) ht (hs hx) a

theorem mixed_residual (hR : 0 < R) (hs : s ⊆ disk n R)
    (ho : SmoothRotations R α u) (h : OrbitFamily u O U)
    (hg : Gradients s m R α u) (hb : ‖b‖ = 1) (hne : ∀ x ∈ s, ⟪b,x⟫ ≠ 0) :
    AllMixed s m (fun t x => residual (lift (U t)) b x) := by
  have hp (c : E n) : AllMixed s m (fun _ : X => fun x => ⟪c,x⟫) :=
    DiskSpace.static (contDiff_const.inner ℝ contDiff_id).contDiffOn
  have ht := mixed_angular hR hs ho h hg hb
  refine mixed_matrix fun i j => ?_
  have h₁ := (ht (e j) (e i)).div (hp b) hne
  have h₂ := ((hp (e j)).mul (ht (e i) b)).div ((hp b).mul (hp b))
    fun x hx => mul_ne_zero (hne x hx) (hne x hx)
  exact (h₁.add h₂).ext fun _ _ hx => residual_entry (lift_c2 hR _ _ (hs hx)) (hne _ hx) i j

variable {k : ℕ} {a : ℝ} {g : E n → ℝ} {v : Solution n R α}

theorem mixed_area (hR : 0 < R) (hs : s ⊆ disk n R)
    (h : Level k a g v) (hg : ContDiffOn ℝ ∞ g (disk n R))
    (hf : OrbitFamily (lift v) O U) (hi : Gradients s m R α (lift v)) :
    AllMixed s m (fun t x => area k (lift (U t)) x) := by
  have hc : AllMixed s m (fun t x => lift (U t) x) :=
    fun d => Mixed.weaken m (mixed_value hR hs hf.regular (hi hf) d) (by omega)
  have hp (x : E n) (hx : x ∈ s) : 0 < lift (U 0) x := (h.pos _ (hs hx)).trans_eq (hf.center (hs hx)).symm
  have hh := hc.map (g:=fun t => t ^ a) (fun x hx =>
    contDiffAt_id.rpow contDiffAt_const (hp x hx).ne')
  refine ((mixed_data hR hs m hf.toMotion hg).mul hh).congr ?_
  intro x hx
  filter_upwards [hf.value,hf.orthogonal] with t ht ht'
  exact (h.rotate hR ht' ht).eq _ (hs hx)

theorem slope_eq_le (hk : k ≤ n) (hn : 0 < n) (u : E n → ℝ) (b x : E n) :
    slope k u b x = (k:ℝ) * slot k (Hess u x) (Hess w x) (CapillaryLp.outer x x) := by
  have hi := md_along_outer hk hn (residual u b x) (Hess w x) x x 1
  rw [one_smul,one_mul] at hi
  have he := slot_along_outer hn k (residual u b x) (Hess w x) x x (unknown u b x)
  rw [residual_add] at he
  rw [DiskSpace.slope,hi,he]
  ring

theorem Level.hess_psd (h : Level k a g v) (hR : 0 < R) (hx : x ∈ disk n R) :
    (Hess (lift v) x).PosSemidef := by
  have hc := lift_c2 hR v _ hx
  refine psd_form (Matrix.isHermitian_hessianMatrix hc) fun y => ?_
  rw [form_Hess hc]
  exact h.convex _ hx _

theorem Level.slope_pos (h : Level k a g v) (hR : 0 < R) (hk : 1 ≤ k)
    (hkn : k ≤ n) (hx : x ∈ disk n R) (hn : x ≠ 0) (b : E n) :
    0 < slope k (lift v) b x := by
  have hp : 0 < area k (lift v) x := by
    rw [h.eq _ hx]
    exact mul_pos (h.rhs _ hx) (Real.rpow_pos_of_pos (h.pos _ hx) _)
  rw [slope_eq_le hkn (hk.trans hkn)]
  exact mul_pos (by positivity)
    (slot_pos hk hkn (h.hess_psd hR hx) (Hess_w_pos _) hp hn)

theorem recover (hkn : k ≤ n) (hn : 0 < n) (h : slope k u b x ≠ 0) :
    unknown u b x =
      (area k u x - md k (residual u b x) (Hess w x)) / slope k u b x := by
  have hh := md_along_outer hkn hn (residual u b x) (Hess w x) x x (unknown u b x)
  rw [residual_add] at hh
  have hi := md_along_outer hkn hn (residual u b x) (Hess w x) x x 1
  rw [one_smul,one_mul] at hi
  rw [eq_div_iff h,area,mixedHess,hh,DiskSpace.slope,hi]
  ring

theorem mixed_unknown (hR : 0 < R) (hk : 1 ≤ k) (hkn : k ≤ n)
    (hs : s ⊆ disk n R) (h : Level k a g v) (hg : ContDiffOn ℝ ∞ g (disk n R))
    (hf : OrbitFamily (lift v) O U) (hi : Gradients s m R α (lift v))
    (hne : ∀ x ∈ s, ⟪b,x⟫ ≠ 0)
    (hr : AllMixed s m (fun t x => residual (lift (U t)) b x)) :
    AllMixed s m (fun t x => unknown (lift (U t)) b x) := by
  have hp := mixed_md k hr (mixed_weight _ _)
  have hq : AllMixed s m (fun t x => slope k (lift (U t)) b x) :=
    (mixed_md k (hr.add (mixed_outer _ _)) (mixed_weight _ _)).sub hp
  have he : ∀ᶠ t in 𝓝 0, ∀ x ∈ s, slope k (lift (U t)) b x ≠ 0 := by
    filter_upwards [hf.value,hf.orthogonal] with t ht ht'
    intro x hx
    have hn : x ≠ 0 := fun h => hne x hx (by simp [h])
    exact ((h.rotate hR ht' ht).slope_pos hR hk hkn (hs hx) hn _).ne'
  have hn := (mixed_area hR hs h hg hf hi).sub hp
  refine (hn.div hq he.self_of_nhds).congr ?_
  exact fun x hx => he.mono fun _ ht => recover hkn (hk.trans hkn) (ht x hx)

theorem gradients_succ (hR : 0 < R) (hk : 1 ≤ k) (hkn : k ≤ n)
    (hs : s ⊆ disk n R) (h : Level k a g v) (hg : ContDiffOn ℝ ∞ g (disk n R))
    (ho : SmoothRotations R α (lift v)) (hb : ‖b‖ = 1) (hne : ∀ x ∈ s, ⟪b,x⟫ ≠ 0)
    (hi : Gradients s m R α (lift v)) : Gradients s (m+1) R α (lift v) := by
  intro X _ _ O U hf
  have hr := mixed_residual hR hs ho hf hi hb hne
  have hh := mixed_unknown hR hk hkn hs h hg hf hi hne hr
  have hc : AllMixed s m (fun t x => Hess (lift (U t)) x) :=
    (hr.add (hh.smul (mixed_outer _ _))).ext fun _ _ _ => (residual_add _ _ _).symm
  apply mixed_second hR hs hf.regular
  exact (hc.linear (toBil n)).ext fun _ _ hx => (toBil_Hess (lift_c2 hR _ _ (hs hx))).symm

theorem Level.patch (h : Level k a g v) (hR : 0 < R) (hk : 1 ≤ k) (hkn : k ≤ n)
    (hg : ContDiffOn ℝ ∞ g (disk n R)) (ho : SmoothRotations R α (lift v))
    (hs : s ⊆ disk n R) (hb : ‖b‖ = 1) (hne : ∀ x ∈ s, ⟪b,x⟫ ≠ 0) :
    ContDiffOn ℝ ∞ (lift v) s := by
  have hi (m : ℕ) : Gradients s (m+1) R α (lift v) := by
    induction m with
    | zero => exact gradients_one hR hs _ _
    | succ m ih => exact gradients_succ hR hk hkn hs h hg ho hb hne ih
  have hf : OrbitFamily (lift v) (fun _ : ℝ => eye n) (fun _ => v) :=
    ⟨⟨contDiffAt_const,rfl,Eventually.of_forall fun _ => ortho_eye _⟩,
      contDiffAt_const,Eventually.of_forall fun _ => fun _ _ => rfl⟩
  apply contDiffOn_infty.mpr
  intro m
  have hc := (mixed_value hR hs hf.regular (hi m hf)).spatial
  exact hc.of_le (by exact_mod_cast (show m ≤ m+1+1 by omega))

theorem Level.noncentral (h : Level k a g v) (hR : 0 < R) (hk : 1 ≤ k) (hkn : k ≤ n)
    (hg : ContDiffOn ℝ ∞ g (disk n R)) (hα : 0 < α) (ha : α ≤ 1)
    (hx : x ∈ disk n R) (hn : x ≠ 0) :
    ContDiffWithinAt ℝ ∞ (lift v) (disk n R) x := by
  obtain ⟨β,hβ,hb⟩ := exists_between hα
  have ho : SmoothRotations R β (lift v) := h.rotations hR hβ hb ha hk hkn hg
  let b := ‖x‖⁻¹ • x
  have hbn : ‖b‖ = 1 := by simp [b,hn]
  have hi : ⟪b,x⟫ ≠ 0 := by simp [b,real_inner_smul_left,hn]
  let S := disk n R ∩ {y | ⟪b,y⟫ ≠ 0}
  have hs : S ∈ 𝓝[disk n R] x :=
    inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
      ((innerSL ℝ b).continuous.continuousAt.eventually_ne hi))
  have hh := (h.lower hb.le).patch hR hk hkn hg (by rw [lift_inclusion]; exact ho) (s:=S)
    inter_subset_left hbn (fun _ hy => hy.2)
  rw [lift_inclusion] at hh
  exact (hh x ⟨hx,hi⟩).mono_of_mem_nhdsWithin hs

end CapillaryLp.FullDisk
