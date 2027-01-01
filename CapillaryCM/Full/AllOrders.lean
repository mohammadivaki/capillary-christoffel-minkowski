import CapillaryCM.Full.Ellipticity
import CapillaryLp.SmoothPath

/-! # Tangential differentiation and recovery of ordinary derivatives

Adapted from CapillaryLp.PrincipalFamily, AreaFamily, HighTangential,
NormalRecovery and AllOrders. The positive determinant level also
provides uniform ellipticity when k = n.
-/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.DiskSpace

variable {ι : Type} {n : ℕ} {R : ℝ} {α : ℝ≥0} {x y : E n}
    {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {F H : ι → E n → X} {G : ι → E n → Y}
    {V : E n → E n} {m : ℕ}

variable {d : Orders n}

open Matrix
open scoped Matrix.Norms.Elementwise

variable {A : ι → E n → DualMat n} {U W : ι → E n → ℝ} {k : ℕ}

theorem coeff_common_top (hk : 1 ≤ k) (hkn : k ≤ n)
    (hu : ∀ i, Cap R (U i)) (hh : Bounded R α d (fun i => D2 (U i)))
    {δ : ℝ} (hδ : 0 < δ) (he : ∀ i x, x ∈ disk n R → δ ≤ area k (U i) x) :
    Common R α (coeff k U (weightFamily ι n)) := by
  have hR := hh.range.pos
  refine ⟨(hh.coefficients (weightFamily_bound hh.range _) k).uniform,?_,?_⟩
  · obtain ⟨K,hK,hm⟩ := hh.matrix.uniform.image_compact
    refine ⟨_,(EK.states_compact k δ hK (EK.weightSet_compact n R)).image
      (principalMD_cd k n).continuous,fun i x hx => ?_,?_⟩
    · exact ⟨(Hess (U i) x,Hess w x),⟨hm i hx,⟨x,hx,rfl⟩,
        ((hu i).Hess_posDef hx).posSemidef,he i x hx⟩,rfl⟩
    rintro _ ⟨z,hz,rfl⟩ b hb
    rw [principalMD,D_md_left hkn]
    exact mul_pos (by positivity) (FullDisk.slot_pos hk hkn hz.2.2.1 (EK.weightSet_pd _ hz.2.1)
      (hδ.trans_le hz.2.2.2) hb)
  intro i x hx M
  have hm := model_cap n R
  have hn := outer_ne hR (show x ∈ outer n R from hx.ge)
  have hc := slot_mirror hn k (Hess (U i) x) (Hess (model R) x) M
  rw [Hess_mirror hR (hu i).reg (hu i).robin hx,Hess_mirror hR hm.reg hm.robin hx,
    Hess_model R] at hc
  simp only [coeff,principalMD,weightFamily,D_md_left hkn,hc]

structure RegularFamily (R : ℝ) (k : ℕ) (α : ℝ≥0) (U : ι → E n → ℝ) : Prop where
  range : RangeCondition R α
  low : 1 ≤ k
  high : k ≤ n
  cap : ∀ i, Cap R (U i)
  smooth : ∀ i, Smooth R (U i)
  value : Uniform α U (disk n R)
  grad : Uniform α (fun i => fderiv ℝ (U i)) (disk n R)
  hess : Uniform α (fun i => D2 (U i)) (disk n R)
  level : ∃ δ > 0, ∀ i x, x ∈ disk n R → δ ≤ area k (U i) x
  rhs : ∀ d, Bounded R α d U → Bounded R α d (fun i => area k (U i))

theorem RegularFamily.common (h : RegularFamily R k α U) :
    Common R α (coeff k U (weightFamily ι n)) := by
  obtain ⟨_,hδ,he⟩ := h.level
  exact coeff_common_top (d:=.base) h.low h.high h.cap
    ⟨h.range,fun i => smooth_d (smooth_d (h.smooth i)),h.hess⟩ hδ he

theorem RegularFamily.tangential (h : RegularFamily R k α U) (m : ℕ) :
    Bounded R α (tang n R m) (fun i => D2 (U i)) := by
  induction m with
  | zero => exact ⟨h.range,fun i => smooth_d (smooth_d (h.smooth i)),h.hess⟩
  | succ m ih =>
    have hg := (tangential_up (fun i => smooth_d (h.smooth i)) h.grad ih).lower
    have hu := tangential_up h.smooth h.value hg
    have ht := h.rhs _ hu
    have ha := ih.coefficients (weightFamily_bound (ι:=ι) h.range _) k
    refine ⟨ih,fun V _ hV => ?_⟩
    have hl := area_linearHess h.high h.smooth hV.reg ih (ht.tangent hV)
    have hs := trace_linearHess hV.reg h.smooth ha hg ih hl
    have hv := (hu.tangent hV).uniform
    have hd := (field_first hV.reg h.smooth hg ih).uniform
    have hf := linear_tangential (h.low.trans h.high) h.common
      (field_smooth hV.reg h.smooth)
      (fun i => hV.robin h.range.pos (h.cap i).reg (h.cap i).robin) hv hd ha hs
    exact field_second hV.reg h.smooth hg ih hf

theorem RegularFamily.ordinary (h : RegularFamily R k α U) (m : ℕ) :
    Bounded R α (orders n R m) (fun i => D2 (U i)) := by
  induction m with
  | zero => exact h.tangential
  | succ m ih =>
    have hg := (ordinary_up (fun i => smooth_d (h.smooth i)) h.grad ih).down
    have hu := ordinary_up h.smooth h.value hg
    have ht := h.rhs _ hu
    have ha := ih.coefficients (weightFamily_bound (ι:=ι) h.range _) k
    refine upgrade ih (fun c => ?_)
    have hl := area_linearHess h.high h.smooth (V:=fun _ => c)
      (fun _ _ => contDiffAt_const) ih (ht.fixed c)
    exact h.common.recover ha (field_smooth (fun _ _ => contDiffAt_const) ih.smooth)
      (residue_bound h.smooth c ih) hl

theorem RegularFamily.bound (h : RegularFamily R k α U) (m : ℕ) :
    Bounded R α (orders n R m) U := by
  have hg := (ordinary_up (fun i => smooth_d (h.smooth i)) h.grad (h.ordinary m)).down
  exact (ordinary_up h.smooth h.value hg).down

theorem RegularFamily.support_bound (h : RegularFamily R k α U) (m : ℕ) :
    Uniform α (fun i => iteratedFDeriv ℝ m (support (U i))) (disk n R) := by
  have hw := invariant (ι:=ι) h.range (n:=n) (f:=fun x => (w x)⁻¹)
    (fun x _ => w_smooth.contDiffAt.inv (w_pos x).ne') (orders n R m)
  exact (Bounded.eq (H:=fun i => support (U i)) ((h.bound m).mul hw)
    (fun _ _ => (div_eq_mul_inv _ _).symm)).iterated

end CapillaryLp.DiskSpace
