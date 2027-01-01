import CapillaryCM.Full.Polynomial
import CapillaryCM.Holder.Curvature
import CapillaryCM.EvenInverse

/-! # The inverse on the even subspaces at every order
-/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.DiskSpace
open Matrix
open scoped Matrix.Norms.Elementwise

variable {n k m : ℕ} {R : ℝ} {α β : ℝ≥0} {x y : E n}
    {a : ℝ} {w₀ u v : Solution n R α} {z : Argument n R α}

    {M : HolderModel n R α (m+2) ℝ} {N : HolderModel n R α m ℝ}

open CapillaryCM (Steiner momentWeight_cont HorizontalKernel)
open CapillaryCM.Holder (RobinSpace)

theorem even_robin_space (n : ℕ) (hr : RangeCondition R α) :
    RobinSpace R α (value (n:=n)) lift := by
  refine ⟨lift_in,lift_c2 hr.pos,lift_robin hr.pos,fun v => ?_⟩
  exact Regular.of_hess hr.high.le (lift_c2 hr.pos v) (D2_holds hr.pos v)

abbrev evenSource (M : HolderModel n R α (m+2) ℝ) :=
  CapillaryCM.Holder.space ⊤ value M

abbrev evenTarget (N : HolderModel n R α m ℝ) :=
  CapillaryCM.Holder.space ⊤ (target n R α).subtypeL N

theorem even_derivative (k : ℕ) (w₀ : Solution n R α) (hu : Pos u) :
    HasStrictFDerivAt (fun u => curvature k ((0,w₀),u)) (derivative k ((0,w₀),u)) u := by
  let z : Argument n R α := ((0,w₀),u)
  have hc : ContDiffAt ℝ ∞ (fun u => curvature k ((0,w₀),u)) u :=
    (curvature_cd (z:=z) k hu).comp (f:=fun v => (z.1,v)) u
      (contDiffAt_const.prodMk contDiffAt_id)
  have hd : HasFDerivAt (fun u => curvature k ((0,w₀),u)) (derivative k ((0,w₀),u)) u :=
    ((curvature_cd (z:=z) k hu).differentiableAt (by simp)).hasFDerivAt.comp
      (f:=fun v => (z.1,v)) u ((hasFDerivAt_const (𝕜:=ℝ) z.1 u).prodMk (hasFDerivAt_id _))
  exact hc.hasStrictFDerivAt hd (by simp)

theorem even_inverse_of_kernel (N : HolderModel n R α m ℝ)
    (hr : RangeCondition R α) (hk : 1 ≤ k) (hkn : k < n)
    (p : evenSource M) (hu : Strict p.val.1) (hw : Strict w₀)
    (hg : Regular R α (m+2) (lift w₀))
    (hker : HorizontalKernel R k (lift p.val.1) (lift w₀)) :
    ∃ G : M.Carrier → N.Carrier, ContDiff ℝ ∞ G ∧
      (∀ a, ∀ q : disk n R, CapillaryCM.Holder.eval N q (G a) =
        md k (CapillaryCM.Holder.hessian M a q) (Hess (lift w₀) q)) ∧
      FullDisk.InverseNear (evenSource M) (evenTarget N)
        (Prod.map (fun v => curvature k ((0,w₀),v)) G) (fun v => Strict v.1) p := by
  let z : Argument n R α := ((0,w₀),p.val.1)
  have hi : RegularInput k z := ⟨hu,hw,le_rfl,by change (0:ℝ) < k; positivity⟩
  have hb : Function.Bijective (derivative k z) :=
    ⟨even_injective hr.pos hk hkn.le hu hker,
      derivative_surjective hr.pos hr.low hr.high hk hkn hi⟩
  let S : Submodule ℝ (Solution n R α) := ⊤
  let T : Submodule ℝ (Target n R α) := ⊤
  let L := ((derivative k z).comp S.subtypeL).codRestrict T (fun _ => Submodule.mem_top)
  have hL : Function.Bijective L := by
    refine ⟨fun _ _ h => Subtype.ext (hb.1 (congrArg Subtype.val h)),fun f => ?_⟩
    obtain ⟨a,ha⟩ := hb.2 f.val
    exact ⟨⟨a,Submodule.mem_top⟩,Subtype.ext ha⟩
  refine (even_robin_space n hr).inverse (D:=(target n R α).subtypeL) (z:=p)
    (T:=T) N hr hk hkn.le isClosed_univ isClosed_univ hu.cap hw.cap hg
    (even_derivative k w₀ hu.pos) (strict_near hr.pos hr.low hu)
    (fun _ _ => Submodule.mem_top) (even_elementary hr.pos k w₀) ?_ L (fun _ => rfl) hL
  intro v q
  change (derivative k z v).val q = _
  rw [derivative_apply hr.pos hkn.le (show Pos z.2 from hu.pos)]
  simp [variation,z]

theorem even_order_inverse (N : HolderModel n R α m ℝ)
    (hr : RangeCondition R α) (hk : 1 ≤ k) (hkn : k < n)
    (p : evenSource M) (hu : Strict p.val.1) (hw : Strict w₀)
    (hg : Regular R α (m+2) (lift w₀)) :
    ∃ G : M.Carrier → N.Carrier,
      FullDisk.InverseNear (evenSource M) (evenTarget N)
        (Prod.map (fun v => curvature k ((0,w₀),v)) G) (fun v => Strict v.1) p := by
  obtain ⟨G,_,_,hi⟩ := even_inverse_of_kernel N hr hk hkn p hu hw hg
    (fun _ => CapillaryCM.lemma_5_4 hr.pos (hk.trans hkn.le) hk hkn.le hu.cap hw.cap)
  exact ⟨G,hi⟩

end CapillaryLp.DiskSpace
