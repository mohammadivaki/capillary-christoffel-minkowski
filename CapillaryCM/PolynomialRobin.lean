import CapillaryCM.MomentOperator
import CapillaryLp.Approximation

/-! # The polynomial Robin problem without a symmetry assumption

On polynomials of degree at most m+2 and m, respectively, use the two
components u − Du·x − (|x|² − R²)p and kQ[D²u] + M(u). Here M(u) is
the linear form whose coefficients are the first horizontal moments.
The first equation imposes the Robin condition.
-/
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace CapillaryCM

open CapillaryLp

variable {n k : ℕ} {R : ℝ} {u v w₀ g f : E n → ℝ} {x y : E n}

namespace PolynomialRobin

open PolynomialData
open scoped NNReal Matrix.Norms.Elementwise

variable {m : ℕ}

theorem cd (hu : u ∈ poly n m) (x : E n) : ContDiffAt ℝ 2 u x :=
  ((poly_smooth hu).of_le (by simp : (2:WithTop ℕ∞) ≤ ∞)).contDiffAt

theorem height_add (hu : u ∈ poly n m) (hv : v ∈ poly n m) :
    height (u+v) = height u + height v := by
  funext x
  simp [height,fderiv_add (cd2_diff (cd hu x)) (cd2_diff (cd hv x))]
  ring

theorem height_smul (hu : u ∈ poly n m) (c : ℝ) : height (c • u) = c • height u := by
  funext x
  simp [height,fderiv_const_smul (cd2_diff (cd hu x))]
  ring

theorem height_mem (hu : u ∈ poly n m) : height u ∈ poly n m := by
  suffices u ∈ poly n m ∧ height u ∈ poly n m from this.2
  apply poly_ind (P := fun f => f ∈ poly n m ∧ height f ∈ poly n m) hu
  · intro j hj f hf
    rw [height_hom hf]
    exact ⟨hom_poly hf hj,Submodule.smul_mem _ _ (hom_poly hf hj)⟩
  · rw [PolynomialData.height_zero]
    exact ⟨Submodule.zero_mem _,Submodule.zero_mem _⟩
  · rintro f g ⟨h,h'⟩ ⟨l,l'⟩
    rw [height_add h l]
    exact ⟨Submodule.add_mem _ h l,Submodule.add_mem _ h' l'⟩

theorem hom_one (hu : u ∈ hom n 1) : u = ⇑(fderiv ℝ u 0) := by
  funext x
  have he := congrFun (hom_const (hom_partial (d:=0) hu x)) x
  simpa only [partialD,euler hu,Nat.cast_one,one_mul] using he

theorem hess_mem (hu : u ∈ poly n (m+2)) (L : Mat n →L[ℝ] ℝ) :
    (fun x => L (Hess u x)) ∈ poly n m := by
  suffices u ∈ poly n (m+2) ∧ (fun x => L (Hess u x)) ∈ poly n m from this.2
  have hz (c : ℝ) : (fun x => L (Hess (fun _ => c) x)) ∈ poly n m := by
    have he (x : E n) : Hess (fun _ => c) x = 0 := by ext; simp
    simp only [he,map_zero]
    exact (poly n m).zero_mem
  apply poly_ind (P := fun f => f ∈ poly n (m+2) ∧
    (fun x => L (Hess f x)) ∈ poly n m) hu
  · intro j hj f hf
    refine ⟨hom_poly hf hj,?_⟩
    match j with
    | 0 => rw [hom_const hf]; exact hz _
    | 1 =>
      rw [hom_one hf]
      simp only [linear_hess,map_zero]
      exact (poly n m).zero_mem
    | i+2 => exact hom_poly (hom_Hess hf L) (by omega)
  · exact ⟨Submodule.zero_mem _,hz 0⟩
  · rintro f g ⟨hf,hf'⟩ ⟨hg,hg'⟩
    refine ⟨Submodule.add_mem _ hf hg,?_⟩
    have he : (fun x => L (Hess (f+g) x)) =
        (fun x => L (Hess f x)) + (fun x => L (Hess g x)) := by
      funext x
      rw [Pi.add_apply,Hess_add (cd hf x) (cd hg x),map_add]
    rw [he]
    exact Submodule.add_mem _ hf' hg'

theorem linear_mem (hm : 1 ≤ m) (L : E n →L[ℝ] ℝ) : ⇑L ∈ poly n m := by
  refine hom_poly (d:=1) ⟨L.contDiff,fun t x => ?_⟩ hm
  rw [map_smul,pow_one,smul_eq_mul]

theorem weight_mem (R : ℝ) (hu : u ∈ poly n m) :
    PolynomialData.weight R * u ∈ poly n (m+2) := by
  rw [mul_comm]
  apply poly_mul hu
  have he : PolynomialData.weight (n:=n) R = (2:ℝ) • quad - fun _ => R^2 := by
    funext x
    rfl
  rw [he]
  exact Submodule.sub_mem _ (Submodule.smul_mem _ _ (hom_poly (quad_hom n) le_rfl))
    (poly_const _ _)

abbrev Pair (n m : ℕ) := poly n (m+2) × poly n m

def robinMap (n k : ℕ) (R : ℝ) (hm : 1 ≤ m) : Pair n m →ₗ[ℝ] Pair n m where
  toFun p :=
    (⟨height p.1.val - PolynomialData.weight R * p.2.val,Submodule.sub_mem _
      (height_mem p.1.property) (weight_mem R p.2.property)⟩,
     ⟨(k:ℝ) • (fun x => baseForm n k (Hess p.1.val x)) + ⇑(firstMoment R p.1.val),
       Submodule.add_mem _ (Submodule.smul_mem _ _ (hess_mem p.1.property _))
         (linear_mem hm _)⟩)
  map_add' p q := by
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · change height (p.1.val+q.1.val) - _ * (p.2.val+q.2.val) = _ - _ + (_ - _)
      rw [height_add p.1.property q.1.property,mul_add]
      abel
    · funext x
      change (k:ℝ) * baseForm n k (Hess (p.1.val+q.1.val) x) +
        firstMoment R (p.1.val+q.1.val) x = (k:ℝ) * baseForm n k (Hess p.1.val x) +
          firstMoment R p.1.val x + ((k:ℝ) * baseForm n k (Hess q.1.val x) + firstMoment R q.1.val x)
      rw [Hess_add (cd p.1.property x) (cd q.1.property x),map_add,
        firstMoment_add (poly_smooth p.1.property).continuous.continuousOn
          (poly_smooth q.1.property).continuous.continuousOn]
      simp
      ring
  map_smul' t p := by
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · change height (t • p.1.val) - _ * (t • p.2.val) = t • (_ - _)
      rw [height_smul p.1.property,mul_smul_comm,smul_sub]
    · funext x
      change (k:ℝ) * baseForm n k (Hess (t • p.1.val) x) +
        firstMoment R (t • p.1.val) x = t * ((k:ℝ) * baseForm n k (Hess p.1.val x) + firstMoment R p.1.val x)
      rw [Hess_smul (cd p.1.property x),map_smul,firstMoment_smul]
      simp
      ring

theorem boundary (h : height u - PolynomialData.weight R * v = 0) : Robin R u := by
  intro x hx
  have hh := congrFun (sub_eq_zero.mp h) x
  rw [height,Pi.mul_apply,weight_eq,hx,sub_self,zero_mul] at hh
  exact (sub_eq_zero.mp hh).symm

theorem injective (hn : 0 < n) (hk : 1 ≤ k) (hkn : k ≤ n) (hR : 0 < R)
    (hm : 1 ≤ m) : Function.Injective (robinMap n k R hm) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro p hp
  have hh : height p.1.val - PolynomialData.weight R * p.2.val = 0 :=
    congrArg (fun q : Pair n m => q.1.val) hp
  have he (x : E n) : (k : ℝ) * baseForm n k (Hess p.1.val x) + firstMoment R p.1.val x = 0 :=
    congrArg (fun q : Pair n m => q.2.val x) hp
  have hz : EqOn p.1.val 0 (disk n R) := by
    apply corrected_kernel hR hn hk hkn (parabola_cap n R) (parabola_pos _ hR)
      (parabola_cap n R) (fun x _ => cd p.1.property x) (boundary hh)
    intro x _
    rw [mixedVariation,parabola_Hess]
    exact he x
  have hu := poly_zero p.1.property hR (fun x hx => hz (mem_disk.mpr hx.le))
  refine Prod.ext (Subtype.ext hu) (Subtype.ext (poly_zero p.2.property hR ?_))
  intro x hx
  rw [hu,PolynomialData.height_zero] at hh
  have hw := congrFun (sub_eq_zero.mp hh).symm x
  rw [Pi.mul_apply,weight_eq,Pi.zero_apply] at hw
  exact (mul_eq_zero.mp hw).resolve_left (by nlinarith [norm_nonneg x])

theorem solve (hn : 0 < n) (hk : 1 ≤ k) (hkn : k ≤ n) (hR : 0 < R)
    (hu : u ∈ poly n m) : ∃ v, ContDiff ℝ ∞ v ∧ Robin R v ∧
      ∀ x, (k : ℝ) * baseForm n k (Hess v x) + firstMoment R v x = u x := by
  let p : Pair n (m+1) := (0,⟨u,poly_mono (Nat.le_succ m) hu⟩)
  obtain ⟨q,hq⟩ := LinearMap.injective_iff_surjective.mp
    (injective hn hk hkn hR (show 1 ≤ m+1 by omega)) p
  exact ⟨_,poly_smooth q.1.property,boundary (congrArg (fun z : Pair n (m+1) => z.1.val) hq),
    fun x => congrArg (fun z : Pair n (m+1) => z.2.val x) hq⟩

end PolynomialRobin

end CapillaryCM
