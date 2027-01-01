import CapillaryCM.EvenInverse
import CapillaryCM.Holder.EvenPhi
import CapillaryCM.Holder.Branch

/-! # Relative openness on the whole parameter interval -/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

namespace CapillaryLp.DiskSpace

variable {n k : ℕ} {R t : ℝ} {α : ℝ≥0} {φ : E n → ℝ} {Φ : ℝ → E n → ℝ}
    {u v w₀ : Solution n R α}

set_option maxHeartbeats 600000 in
theorem Continuation.even_neighborhood {θ : ℝ}
    (h : Continuation (Real.tan θ) k 1 (fun _ => 1) Φ)
    (hθ : Acute θ) (hk : 1 ≤ k) (hkn : k < n)
    (m : ℕ) (hα : 0 < α) (ha : α < 1)
    (ht : t ∈ solvable (Real.tan θ) k (fun _ => 1) Φ) :
    ∀ᶠ s in 𝓝 t, s ∈ Icc (0:ℝ) 1 → s ∈ solvable (Real.tan θ) k (fun _ => 1) Φ := by
  let R := Real.tan θ
  have hR := hθ.tan_pos
  have hr : RangeCondition R α := ⟨hR,hα,ha⟩
  obtain ⟨w₀,hw⟩ := exists_model (R:=R) n ha.le
  obtain ⟨G,hG,hg⟩ := h.family hkn.le ha.le
  obtain ⟨u,hu,he,hs⟩ := ht.2
  obtain ⟨v,hv⟩ := bundle_c3 ha.le (fun _ _ =>
    (hu.of_le (by simp : (3:WithTop ℕ∞) ≤ ∞)).contDiffAt) hs.cap.robin he
  have hv' := strict_of_eq hR hs.cap hs.pos hv
  have heq : curvature k ((0,w₀),v) = G t := by
    have hh := target_eq hR hw (level_of_eq hR hkn.le (h.pos _ ht.1) hs hv) (hg t ht.1)
    simpa only [sub_self] using hh
  have hker := CapillaryCM.lifted_kernel hR hk hkn.le hs.cap (fun _ _ => hu.contDiffAt)
    (lift_c2 hR v) (lift_c2 hR w₀) hv hw
  let M := HolderModel.build n R α (m+2) ℝ
  let N := HolderModel.build n R α m ℝ
  have hc : Regular R α (m+2) (raw (value v)) :=
    (regular_smooth ha.le (fun _ _ => hu.contDiffAt) _).congr (hv.symm.trans (lift_in v))
  obtain ⟨p,hp⟩ := CapillaryCM.Holder.exists_second (U:=value) hα M
    (show v ∈ (⊤ : Submodule ℝ (Solution n R α)) from Submodule.mem_top) hc
  let q : evenSource M := ⟨(v,p),hp⟩
  have hd := (CapillaryCM.Holder.even_strict hθ (hk.trans hkn.le) q).mpr hv'
  have hi := CapillaryCM.Holder.even_phi_of_kernel N hθ hr hk hkn q hd hw hker
  have hop := CapillaryCM.Holder.branch (K:=Icc (0:ℝ) 1) (g:=pathWeight k (fun _ => 1) Φ)
    (Y₀:=G) (P:=Strict) (F:=fun a => curvature k ((0,w₀),a)) hr hi
    (CapillaryCM.Holder.even_operator hθ hr hkn hw)
    (fun p => (CapillaryCM.Holder.even_strict hθ (hk.trans hkn.le) p).mp)
    (fun _ hs _ hx => weight_near hkn.le h.smooth (h.joint _ hs _ hx))
    (fun _ hs => (hG _ hs).continuousAt.continuousWithinAt)
    (fun _ _ => Submodule.mem_top) hg ht.1 heq.symm
  filter_upwards [hop] with s h'
  intro hs'
  obtain ⟨w,_,hw',hw'',_⟩ := h' hs'
  have hf : Smooth R (Φ s) := fun x hx =>
    (h.joint _ hs' _ hx).self_of_nhds.comp (g:=Function.uncurry Φ) x
      (contDiffAt_const.prodMk contDiffAt_id)
  refine ⟨hs',attained_even_strict hR hk hkn hα ha.le hf hw'
    (strict_level hR hw hw' (weight_pos hkn.le (h.pos _ hs') _) ?_)⟩
  intro x
  rw [hw'']
  simpa only [pathWeight,sub_self] using hg _ hs' x

theorem attained_even_iff_regular (hR : 0 < R) (hk : 1 ≤ k) (hkn : k < n)
    (hα : 0 < α) (ha : α ≤ 1) (hs : Smooth R φ) (hp : Positive R φ) (m : ℕ) :
    Attained R k 1 φ ↔ ∃ u : E n → ℝ, Regular R α (m+2) u ∧
      Cap R u ∧ EvenOn R u ∧ EqOn (sigma k u) φ (disk n R) := by
  constructor
  · rintro ⟨u,hu,he,hf⟩
    exact ⟨u,regular_smooth ha (fun _ _ => hu.contDiffAt) _,hf.cap,he,
      (CapillaryCM.Solution.of_solves hf (fun _ _ => hu.contDiffAt)).equation⟩
  rintro ⟨u,hr,hu,hb,he⟩
  have h₁ : Regular R α (m+1) (fderiv ℝ u) :=
    hr.derivative hR (fun _ hx => (hu.reg.diff hx).hasFDerivAt.hasFDerivWithinAt)
  have h₂ : Regular R α m (D2 u) :=
    h₁.derivative hR (fun _ hx => (hu.reg.diffD hx).hasFDerivAt.hasFDerivWithinAt)
  obtain ⟨_,hd⟩ := h₂.holds
  obtain ⟨v,hv⟩ := bundle ha hu.reg hu.robin hb hd
  have hpos := CapillaryCM.steiner_positive (by omega) hR hu (CapillaryCM.steiner_even hb)
  have hv' := strict_of_eq hR hu hpos hv
  refine attained_even_strict hR hk hkn hα ha hs hv'
    ⟨fun _ hx => hv'.semidef hx,hv'.pos,weight_pos hkn.le hp _,?_⟩
  intro x hx
  have hh : area k (lift v) x = area k u x := by
    rw [area,area,mixedHess,mixedHess,disk_Hess_eq hR hv'.cap.reg hu.reg hv hx]
  rw [hh,(CapillaryCM.area_eq_iff hkn.le).mpr (he hx),Real.rpow_zero,mul_one]

end CapillaryLp.DiskSpace
