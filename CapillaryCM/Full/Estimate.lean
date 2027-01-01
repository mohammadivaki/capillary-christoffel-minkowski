import CapillaryCM.Full.Bundle
import CapillaryLp.Coercivity

/-! # The Schauder estimate on the full Robin space

Adapted from the reflected operator and Schauder proofs in CapillaryLp for the full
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

variable {A : E n → DualMat n}

theorem trace_jet (h : PrincipalPart R α A) (hR : 0 < R) (v : Solution n R α)
    (hx : x ∈ DiskSpace.outer n R) :
    extendA R A x (Hess (lift v) x) =
      sourceOut R A (lift v) (fun y => A y (Hess (lift v) y)) x := by
  have he : kelvin R (lift v) = lift v := by
    funext y
    rcases le_total ‖y‖ R with hy|hy
    · exact kelvin_in (mem_disk.mpr hy)
    · rw [kelvin_out hR hy,vOut,lift_in v (invPt_mem hR hy)]
      exact (kelvin_out hR (u:=raw (value v)) hy).symm
  simpa only [he] using h.trace_out hR (lift_c2 hR v) (lift_robin hR v) hx

theorem lift_bound_outer (hR : 0 < R) (v : Solution n R α)
    (hv : ∀ y ∈ disk n R, |lift v y| ≤ 1) (hx : x ∈ disk n (2*R)) : |lift v x| ≤ 4 := by
  rcases le_total ‖x‖ R with h|h
  · exact (hv _ (mem_disk.mpr h)).trans (by norm_num)
  have he : lift v x = q R x * lift v (invPt R x) := by
    rw [lift_in v (invPt_mem hR h)]
    exact kelvin_out hR h
  have hq : q R x ≤ 4 := by
    rw [q,div_le_iff₀ (by positivity)]
    nlinarith [mem_disk.mp hx,norm_nonneg x]
  rw [he,abs_mul,abs_of_nonneg (le_trans zero_le_one (q_ge hR h))]
  simpa using mul_le_mul hq (hv _ (invPt_mem hR h)) (abs_nonneg _) (by norm_num)

abbrev Lin (n : ℕ) (R : ℝ) (α : ℝ≥0) := Solution n R α →L[ℝ] Target n R α

structure Represents (T : Lin n R α) (A : E n → DualMat n) (c : E n → ℝ) : Prop where
  principal : PrincipalPart R α A
  lower : Holds α c (disk n R)
  equation : ∀ v : Solution n R α, ∀ x ∈ disk n R,
    raw (T v).val x = A x (Hess (lift v) x) - c x * lift v x

variable {A : E n → DualMat n} {c : E n → ℝ} {T : Lin n R α}

abbrev Normalized (T : Lin n R α) :=
  {v : Solution n R α // ‖T v‖ ≤ 1 ∧ ‖inclusion (show 0 ≤ α from bot_le) v‖ ≤ 1}

theorem norm_jet (hR : 0 < R) (v : Normalized T) : DiskSpace.JetBound R 1 (lift v.val) :=
  jet_bound hR (show 0 ≤ α from bot_le) (by simpa using v.property.2)

theorem Represents.uniform_trace (h : Represents T A c) (hR : 0 < R) (hα : 0 < α) (ha : α ≤ 1) :
    Uniform α (fun v : Normalized T => fun x => A x (Hess (lift v.val) x)) (disk n R) := by
  have ht : Uniform α (fun v : Normalized T => raw (T v.val).val) (disk n R) := by
    refine ⟨1,1,fun v => ⟨(raw_holder _).mono_const (NNReal.coe_le_coe.mp ?_),fun _ hx =>
      (raw_bound _ hx).trans ?_⟩⟩ <;> simpa using v.property.1
  have hv : Uniform α (fun v : Normalized T => lift v.val) (disk n R) :=
    ⟨_,1,fun v => ⟨(norm_jet hR v).val_holder (lift_c2 hR _) ha,(norm_jet hR v).val⟩⟩
  refine (ht.add ((h.lower.uniform hα (disk_compact n R)).mul hv)).congr ?_
  intro v x hx
  dsimp only
  rw [h.equation v.val _ hx,sub_add_cancel]

theorem Represents.uniform_out (h : Represents T A c) (hR : 0 < R) (hα : 0 < α) (ha : α ≤ 1) :
    Uniform α (fun v : Normalized T => fun x => extendA R A x (Hess (lift v.val) x))
      (annulus n R) := by
  have hu := (h.uniform_trace hR hα ha).pre_inv hR
  have hh := (DiskSpace.uniform_height hα ha (fun v : Normalized T => lift_c2 hR v.val)
    (norm_jet hR)).pre_inv hR
  have hq : Holds α (fun x => (q R x)⁻¹) (annulus n R) :=
    holds_c1 ha (annulus_compact n R) (fun _ hx =>
      (q_cd _ _).contDiffAt.inv (q_pos hR (outer_ne hR hx.2)).ne')
  have hc : Holds α (fun x => A x ((2/R^2) • (1 : Mat n))) (disk n R) :=
    h.principal.holder.comp (g:=fun L : DualMat n => L ((2/R^2) • (1 : Mat n)))
      hα (disk_compact n R) (fun _ _ => contDiffAt_id.clm_apply contDiffAt_const)
  have he := ((hq.uniform hα (annulus_compact n R)).mul hu).add
    (((hc.uniform hα (disk_compact n R)).pre_inv hR).mul hh)
  exact he.congr fun v _ hx => (trace_jet h.principal hR v.val hx.2).symm

theorem Represents.source (h : Represents T A c) (hR : 0 < R) (hα : 0 < α) (ha : α ≤ 1) :
    ∃ K, ∀ v : Normalized T,
      HolderOnWith K α (fun x => extendA R A x (Hess (lift v.val) x)) (disk n (2 * R)) := by
  obtain ⟨K,hK⟩ := (h.uniform_trace hR hα ha).holder
  obtain ⟨L,hL⟩ := (h.uniform_out hR hα ha).holder
  exact ⟨K+L,fun v => holder_across hR ((hK v).congr
    (fun x hx => by dsimp; rw [extendA_in hx])) (hL v)⟩

theorem Represents.schauder (h : Represents T A c) (hn : 0 < n) (hR : 0 < R)
    (hα : 0 < α) (ha : α < 1) :
    ∃ B, ∀ v : Normalized T, HolderOnWith B α (D2 (lift v.val)) (disk n R) := by
  cases n with
  | zero => omega
  | succ n =>
    obtain ⟨l,L,hA⟩ := h.principal.uniform hR hα ha.le
    obtain ⟨Ka,he⟩ := h.principal.entries hR hα ha.le
    obtain ⟨K,hK⟩ := h.source hR hα ha.le
    let M := (Ka * R ^ (α:ℝ)).toNNReal
    obtain ⟨C,_,hS⟩ :=
      PDE.exists_holderOnWith_iteratedFDeriv_two_closedBall_of_sum_smul_fderiv_fderiv_add_fderiv_add_mul
        (n:=n) hα ha l L M
    have h₀ : HolderOnWith 0 α (fun _ : E (n+1) => (0:E (n+1))) (ball 0 (2*R)) :=
      HolderOnWith.of_dist_le (by simp)
    have h₁ : HolderOnWith 0 α (fun _ : E (n+1) => (0:ℝ)) (ball 0 (2*R)) :=
      HolderOnWith.of_dist_le (by simp)
    refine ⟨(C * (R ^ (-(2 + (α:ℝ))) * (4:ℝ≥0) + K)).toNNReal,fun v => ?_⟩
    have hu : ∀ x ∈ ball (0:E (n+1)) (2*R), |lift v.val x| ≤ ((4:ℝ≥0):ℝ) := by
      intro x hx
      have hv : ∀ y ∈ disk (n+1) R, |lift v.val y| ≤ 1 :=
        fun y hy => by simpa [Real.norm_eq_abs] using (norm_jet hR v).val y hy
      simpa using lift_bound_outer hR v.val hv (ball_subset_closedBall hx)
    have hs := hS (Mb:=0) (Mc:=0) (Mu:=4) (K:=K) (Ka:=Ka) hR
      (hA.mono_set ball_subset_closedBall) (fun i j => (he i j).mono ball_subset_closedBall)
      (Real.le_coe_toNNReal _) h₀ (by simp) (by simp) (by simp)
      h₁ (by simp) (by simp) (by simp) (lift_cd hR v.val).contDiffOn hu
      (((hK v).mono ball_subset_closedBall).congr (by
        intro x _
        dsimp only
        rw [contract_eq]
        simp only [D2,e,map_zero,zero_mul,add_zero]))
    exact HolderOnWith.of_dist_le fun x hx y hy => by
      rw [← iterated_two_dist]
      exact hs.dist_le hx hy

theorem Represents.normal_bound (h : Represents T A c) (hn : 0 < n) (hR : 0 < R)
    (hα : 0 < α) (ha : α < 1) : ∃ C : ℝ, ∀ v : Normalized T, ‖v.val‖ ≤ C := by
  obtain ⟨K,hK⟩ := h.schauder hn hR hα ha
  exact ⟨_,fun v => jet_norm hR ha.le (norm_jet hR v) (hK v)⟩

theorem inclusion_injective (h : β ≤ α) : Function.Injective (inclusion (n:=n) (R:=R) h) := by
  intro u v he
  refine Subtype.ext (HolderSpace.ext fun p => ?_)
  rw [← inclusion_at h u p,← inclusion_at h v p,he]

theorem Represents.estimate (h : Represents T A c) (hn : 0 < n) (hR : 0 < R)
    (hα : 0 < α) (ha : α < 1) :
    ∃ C : ℝ, ∀ v, ‖v‖ ≤ C * (‖T v‖ + ‖inclusion hα.le v‖) := by
  obtain ⟨C,hC⟩ := h.normal_bound hn hR hα ha
  refine ⟨C,fun v => ?_⟩
  by_cases hv : v = 0
  · simp [hv]
  let d := ‖T v‖ + ‖inclusion hα.le v‖
  have hn : inclusion hα.le v ≠ 0 :=
    fun he => hv (inclusion_injective hα.le (he.trans (map_zero _).symm))
  have hd : 0 < d := add_pos_of_nonneg_of_pos (norm_nonneg _) (norm_pos_iff.mpr hn)
  have he {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (y : Y) :
      ‖d⁻¹ • y‖ = d⁻¹ * ‖y‖ := by rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
  have ht : ‖T (d⁻¹ • v)‖ ≤ 1 := by
    rw [map_smul,he,inv_mul_le_iff₀ hd,mul_one]
    exact le_add_of_nonneg_right (norm_nonneg _)
  have hi : ‖inclusion hα.le (d⁻¹ • v)‖ ≤ 1 := by
    rw [map_smul,he,inv_mul_le_iff₀ hd,mul_one]
    exact le_add_of_nonneg_left (norm_nonneg _)
  have hb : ‖d⁻¹ • v‖ ≤ C := hC ⟨_,ht,hi⟩
  rw [he,inv_mul_le_iff₀ hd,mul_comm] at hb
  exact hb

theorem Represents.coercive (h : Represents T A c) (hn : 0 < n) (hR : 0 < R)
    (hα : 0 < α) (ha : α < 1) (hi : Function.Injective T) :
    ∃ C : ℝ, 0 < C ∧ ∀ v, ‖v‖ ≤ C * ‖T v‖ := by
  obtain ⟨C,hC⟩ := h.estimate hn hR hα ha
  obtain ⟨_,_,hK,hb⟩ :=
    ContinuousLinearMap.exists_compact_estimate_of_norm_le_mul_add_norm (inclusion_compact hα) hC
  have hd : Disjoint T.ker ⊤ := by rw [LinearMap.ker_eq_bot.mpr hi]; exact disjoint_bot_left
  obtain ⟨a,ha,he⟩ := T.exists_pos_mul_norm_le_of_compact_estimate hK hb
    (M:=⊤) (by rw [Submodule.top_coe]; exact isClosed_univ) hd
  refine ⟨a⁻¹,by positivity,fun v => ?_⟩
  rw [le_inv_mul_iff₀ ha]
  exact he v (Submodule.mem_top)

theorem robin_continuation {S : Set ℝ} {D : ℝ → Lin n R α} (hs : IsCompact S)
    (hp : IsPreconnected S) (hd : ContinuousOn D S) (hn : 0 < n) (hR : 0 < R)
    (hα : 0 < α) (ha : α < 1)
    (h : ∀ t ∈ S, Function.Injective (D t) ∧ ∃ A c, Represents (D t) A c)
    {s t : ℝ} (hs' : s ∈ S) (ht : t ∈ S) (ho : Function.Surjective (D s)) :
    Function.Surjective (D t) := by
  obtain ⟨C,hC⟩ := hs.exists_forall_norm_le_mul_norm_apply hd (by
    intro r hr
    obtain ⟨hi,A,c,h⟩ := h r hr
    obtain ⟨a,_,he⟩ := h.coercive hn hR hα ha hi
    exact ⟨a,he⟩)
  exact (hp.surjective_iff_of_forall_norm_le hd hC hs' ht).mp ho

end CapillaryLp.FullDisk
