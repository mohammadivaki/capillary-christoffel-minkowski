import CapillaryCM.Closed
import CapillaryCM.Holder.Sphere
import CapillaryCM.Full.Family
import CapillaryCM.Holder.MomentPhi
import CapillaryCM.Holder.Branch

/-! # Openness in the two moment spaces and continuation -/
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace CapillaryCM

open CapillaryLp

variable {n k : ℕ} {R : ℝ} {u v w₀ g f : E n → ℝ} {x y : E n}


open scoped NNReal Matrix.Norms.Elementwise
open CapillaryLp.DiskSpace (SmoothNear)

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {S : Set Y} {Φ : Y → E n → ℝ} {a : Y} {φ : E n → ℝ}

variable {α : ℝ≥0} {v b : FullDisk.Solution n R α}

theorem level_of_elementary (hR : 0 < R) (hkn : k ≤ n) (hv : FullDisk.Strict v)
    (hb : EqOn (FullDisk.lift b) (model R) (disk n R))
    (h : Data R k φ) (he : ∀ p : disk n R,
      (FullDisk.elementary k b v).val p = weight k 0 φ p) :
    FullDisk.Level k 0 (weight k 0 φ) v := by
  refine ⟨?_,hv.pos,DiskSpace.weight_pos hkn h.pos _,fun x hx => ?_⟩
  · intro x hx a
    by_cases hz : a = 0
    · simp [hz]
    exact (hv.cap.pos x hx a hz).le
  have hh := he ⟨x,hx⟩
  rw [FullDisk.elementary_apply hR,FullDisk.model_mixed hR k hb hx] at hh
  rw [Real.rpow_zero,mul_one]
  exact hh

theorem elementary_initial (hR : 0 < R) (hk : 1 ≤ k) (hkn : k ≤ n) (h : Normalized R k φ u)
    (hb : EqOn (FullDisk.lift b) (model R) (disk n R))
    (he : EqOn (FullDisk.lift v) u (disk n R)) (p : disk n R) :
    (FullDisk.elementary k b v).val p = weight k 0 φ p := by
  have hv := FullDisk.strict_of_eq hR h.cap (h.pos (hk.trans hkn) hR) he
  rw [FullDisk.elementary_apply hR,FullDisk.model_mixed hR k hb p.2,← h.area_eq hkn p.2,
    area,area,mixedHess,mixedHess,disk_Hess_eq hR hv.cap.reg h.cap.reg he p.2]

variable [FiniteDimensional ℝ Y]

set_option maxHeartbeats 600000 in
theorem Path.neighborhood {θ : ℝ} (h : Path (Real.tan θ) k S Φ) (hθ : Acute θ)
    (hk : 1 ≤ k) (hkn : k ≤ n) (m : ℕ) (hα : 0 < α) (hα' : α < 1) (ha : a ∈ S)
    (hu : Attained (Real.tan θ) k (Φ a)) :
    ∀ᶠ t in 𝓝 a, t ∈ S → Attained (Real.tan θ) k (Φ t) := by
  let R := Real.tan θ
  have hR := hθ.tan_pos
  have hr : DiskSpace.RangeCondition R α := ⟨hR,hα,hα'⟩
  obtain ⟨u,hu⟩ := hu
  obtain ⟨v,hv⟩ := FullDisk.bundle_c3 hα'.le hu.c4.c3 hu.cap.robin
  obtain ⟨b,hb⟩ := FullDisk.exists_model (R:=R) n hα'.le
  have hv' := FullDisk.strict_of_eq hR hu.cap (hu.pos (by omega) hR) hv
  obtain ⟨F,hF,hF'⟩ := FullDisk.data_family (F:=prescribed k Φ) (S:=S) hα'.le
    (fun _ ht _ hx => h.estimates.near hkn ht hx)
  have he : F a = FullDisk.elementary k b v :=
    Subtype.ext (TauCeti.HolderSpace.ext fun p =>
      (hF' _ ha p).trans (elementary_initial hR hk hkn hu hb hv p).symm)
  have hker := lifted_kernel hR hk hkn hu.cap hu.smooth
    (FullDisk.lift_c2 hR v) (FullDisk.lift_c2 hR b) hv hb
  let M := DiskSpace.HolderModel.build n R α (m+2) ℝ
  let N := DiskSpace.HolderModel.build n R α m ℝ
  have hs : v ∈ FullDisk.domain n R α := FullDisk.mem_domain.mpr (hu.steiner.congr hv.symm)
  have hc : DiskSpace.Regular R α (m+2) (DiskSpace.raw (FullDisk.value v)) :=
    (DiskSpace.regular_smooth hα'.le hu.smooth _).congr (hv.symm.trans (FullDisk.lift_in v))
  obtain ⟨p,hp⟩ := Holder.exists_second (U:=FullDisk.value) hα M hs hc
  let q : FullDisk.sourceSpace M := ⟨(v,p),hp⟩
  have hd := (Holder.moment_strict hθ (hk.trans hkn) q).mpr hv'
  have hi := Holder.moment_phi_of_kernel N hθ hr hk hkn q hd hb hker
  have hm (t : Y) (hs : t ∈ S) : F t ∈ FullDisk.codomain n R α := by
    apply FullDisk.mem_codomain.mpr
    apply ((h.data _ hs).balance.weight k).congr
    intro x hx
    rw [DiskSpace.raw_apply _ hx,hF' _ hs]
    rfl
  have hop := Holder.branch (K:=S) (g:=prescribed k Φ) (Y₀:=F) (P:=FullDisk.Strict) hr hi
    (Holder.moment_operator hθ hr hkn hb)
    (fun p => (Holder.moment_strict hθ (hk.trans hkn) p).mp)
    (fun _ ht _ hx => h.estimates.near hkn ht hx)
    (fun _ ht => (hF _ ht).continuousAt.continuousWithinAt) hm hF' ha he
  filter_upwards [hop] with t ht
  intro hs
  obtain ⟨w,hws,hw,hw',_⟩ := ht hs
  apply normalized_strict hR hk hkn hα hα'.le (h.data t hs).smooth hw
    (FullDisk.mem_domain.mp hws)
  apply level_of_elementary hR hkn hw hb (h.data t hs)
  intro p
  rw [hw']
  exact hF' _ hs p

variable {θ : ℝ} {γ : unitInterval → Y} {P : unitInterval → E (n+1) → ℝ}

/-- The relatively open and closed set 𝒜ₖ of §5. The parameter γ(t)
can include a continuous horizontal translation. The derivatives in the
Hölder norms are spatial derivatives. -/
theorem Path.all_orders (h : Path (Real.tan θ) k S Φ) (hθ : Acute θ)
    (hk : 1 ≤ k) (hkn : k ≤ n) (m : ℕ) (hα : 0 < α) (ha : α < 1)
    (hc : Continuous γ) (hs : ∀ t, γ t ∈ S)
    (hf : ∀ t, EqOn (Φ (γ t)) (Wide.pull θ (P t)) (disk n (Real.tan θ)))
    (hu : Attained (Real.tan θ) k (Φ (γ 0))) : momentSet θ k m α P = univ := by
  let A := momentSet θ k m α P
  have hA (t) : t ∈ A ↔ Attained (Real.tan θ) k (Φ (γ t)) :=
    mem_momentSet hθ hk hkn hα ha.le (h.data _ (hs t)).smooth (h.data _ (hs t)).pos (hf t)
  have hclosed : IsClosed A := by
    have he : A = γ ⁻¹' solvable (Real.tan θ) k S Φ := by
      ext t
      exact (hA t).trans ⟨fun ht => ⟨hs t,ht⟩,fun ht => ht.2⟩
    rw [he]
    exact (h.closed hθ.tan_pos hk hkn).preimage hc
  have hopen : IsOpen A := by
    refine isOpen_iff_mem_nhds.mpr fun t ht => ?_
    have he := h.neighborhood hθ hk hkn m hα ha (hs t) ((hA t).mp ht)
    exact ((hc.tendsto t).eventually he).mono fun s he' => (hA s).mpr (he' (hs s))
  exact IsClopen.eq_univ ⟨hclosed,hopen⟩ ⟨0,(hA 0).mpr hu⟩

theorem Path.all (h : Path (Real.tan θ) k S Φ) (hθ : Acute θ) (hk : 1 ≤ k)
    (hkn : k ≤ n) (hc : Continuous γ) (hs : ∀ t, γ t ∈ S)
    (hf : ∀ t, EqOn (Φ (γ t)) (Wide.pull θ (P t)) (disk n (Real.tan θ)))
    (hu : Attained (Real.tan θ) k (Φ (γ 0))) (t : unitInterval) :
    Attained (Real.tan θ) k (Φ (γ t)) := by
  let α : ℝ≥0 := 1/2
  have hα : 0 < α := by unfold α; norm_num
  have ha : α < 1 := by unfold α; norm_num
  have hall := h.all_orders hθ hk hkn 2 hα ha hc hs hf hu
  apply (mem_momentSet (m:=2) hθ hk hkn hα ha.le
    (h.data _ (hs t)).smooth (h.data _ (hs t)).pos (hf t)).mp
  rw [hall]
  exact mem_univ _

end CapillaryCM
