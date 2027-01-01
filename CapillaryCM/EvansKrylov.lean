import CapillaryLp.ReflectedEstimate
import CapillaryCM.Full.Ellipticity

/-! # The uniform Evans–Krylov estimate through degree n

The argument is adapted from CapillaryLp.Supporting, Frame, and
ReflectedEstimate. At degree n, positivity of the determinant makes
each limiting nonnegative matrix positive definite.
-/
noncomputable section

open Set Metric Filter Topology TauCeti.PDE TauCeti.PDE.Capillary
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.EK

variable {n N : ℕ} {R r S ρ h l L B M K J δ γ θ : ℝ} {α : ℝ≥0} {x y z a b : E n}
    {u : E n → ℝ} {A : E n → Mat n} {f g : Fin N → E n → ℝ}

open DiskSpace Matrix
open scoped Matrix.Norms.Elementwise

variable {k : ℕ} {X Y P Q : Mat n} {V W : Set (Mat n)}

variable {D C : ℝ≥0}

theorem planes_elliptic_top (hk : 1 ≤ k) (hkn : k ≤ n) (hδ : 0 < δ)
    (hv : IsCompact V) (hw : IsCompact W) (hp : ∀ P ∈ W, P.PosDef) :
    ∃ l L, 0 < l ∧ l ≤ L ∧ ∀ z ∈ states k δ V W,
      (∀ a : E n, l * ‖a‖^2 ≤ form (principal n (plane k z.1 z.2)) a a) ∧
        ∀ a b : E n, |form (principal n (plane k z.1 z.2)) a b| ≤ L * ‖b‖ * ‖a‖ := by
  obtain ⟨l,L,hl,hL,he⟩ := compact_elliptic (planes_compact hk hkn δ hv hw) (by
    rintro _ ⟨z,hz,rfl⟩ b hb
    rw [plane_apply _ _ _ (outer_psd b).isHermitian]
    exact FullDisk.slot_pos hk hkn hz.2.2.1 (hp _ hz.2.1) (hδ.trans_le hz.2.2.2) hb)
  exact ⟨l,L,hl,hL,fun z hz => he _ (mem_image_of_mem _ hz)⟩

theorem frame_estimate_top (hR : 0 < R) (hk : 1 ≤ k) (hkn : k ≤ n) (hδ : 0 < δ)
    (D : ℝ≥0) (hv : IsCompact V) (hw : IsCompact W) (hp : ∀ P ∈ W, P.PosDef) :
    ∃ (α C : ℝ≥0), 0 < α ∧ α < 1 ∧ ∀ u, Frame R k δ D V W u →
      Holds α (D2 u) (disk n (2*R)) → HolderOnWith C α (D2 u) (disk n R) := by
  obtain ⟨l,L,hl,hL,he⟩ := planes_elliptic_top hk hkn hδ hv hw hp
  obtain ⟨M,hM,hm⟩ := form_bound hv
  obtain ⟨B,hB,hb⟩ := slot_bound hk hkn hv hw
  obtain ⟨K,hK,hg⟩ := md_lip k hv hw
  obtain ⟨α,C,hα,ha,hh⟩ := estimate (n:=n) (by omega) hl hL hR
    (show 0 ≤ (D:ℝ) + K*D + D*B + D*B by positivity) (show 0 ≤ M + D by positivity)
  refine ⟨α,C,hα,ha,fun u F hu => hh u F.field ?_ hu⟩
  refine ⟨F.reg,⟨hl,hL,fun x hx => ?_⟩,fun _ _ => plane_symm _ _ _,
    fun _ hx _ hy => F.test hk hkn hp hK hg hb hx hy,fun _ hx _ ha => F.bound hm hx ha⟩
  have hc := he _ (F.state hx)
  exact ⟨fun a => by rw [toQuadraticForm'_apply]; exact hc.1 a,fun a b => hc.2 b a⟩

theorem uniform_estimate_top {ι : Type*} {U : ι → E n → ℝ}
    (hR : 0 < R) (hk : 1 ≤ k) (hkn : k ≤ n) (hδ : 0 < δ)
    (hu : ∀ i, Cap R (U i)) (hd : ∀ i, C3 R (U i)) (h : ∀ i, DiskSpace.JetBound R D (U i))
    (hl : ∀ i, ∀ x ∈ disk n R, δ ≤ area k (U i) x)
    (hm : ∀ i, LipschitzOnWith C (area k (U i)) (disk n R)) :
    ∃ (α B : ℝ≥0), 0 < α ∧ α < 1 ∧ ∀ i, HolderOnWith B α (D2 (U i)) (disk n R) := by
  obtain ⟨T,ht⟩ := reflect_weight_lip n hR
  obtain ⟨S,hs⟩ := shrink_lip n hR
  obtain ⟨L,hf⟩ := foot_lip n hR
  obtain ⟨K,M,hc⟩ := correction_uniform hR (fun i => (hu i).reg) (fun i => (hu i).robin) h
  obtain ⟨J,hT,hS,hK,hM,hL⟩ := common_constant T S K M (C*L)
  obtain ⟨α,B,hα,ha,he⟩ := frame_estimate_top hR hk hkn hδ J
    (conjugates_compact hR (hessSet_compact n D)) (conjugates_compact hR (weightSet_compact n R))
    (conjugates_pd hR weightSet_pd)
  refine ⟨α,B,hα,ha,fun i => ?_⟩
  have hv : LipschitzOnWith J (correction R (U i)) (disk n (2*R)) :=
    holderOnWith_one.mp ((hc i).1.mono_const hK)
  have hg := (hm i).comp hf (show MapsTo (foot R) (disk n (2*R)) (disk n R) from
    fun _ _ => foot_mem hR _)
  obtain ⟨F⟩ := frame_exists hR (hu i) (h i) (ht.weaken hT) (hs.weaken hS)
    hv (fun _ hx => ((hc i).2 _ hx).trans (NNReal.coe_le_coe.mpr hM)) (hg.weaken hL) (hl i)
  have he' := he _ F (kelvin_holds hR (hd i) (hu i).robin hα ha.le hv)
  exact he'.congr (D2_eq hR (fun _ _ => F.reg.contDiffAt) (hu i).reg kelvin_in)

end CapillaryLp.EK
