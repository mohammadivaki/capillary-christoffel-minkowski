import CapillaryCM.Data
import CapillaryLp.CapPairing
import CapillaryLp.CapOperators
import CapillaryLp.FullRank

/-! # The hypotheses on the translated spherical cap

All integrals below use n-dimensional Euclidean Hausdorff measure.
Only the values of the prescribed function on the cap are used.
-/
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace CapillaryCM

open CapillaryLp

variable {n k : ℕ} {R : ℝ} {u v w₀ g f : E n → ℝ} {x y : E n}


open CapillaryLp.Wide
open scoped Matrix.Norms.Elementwise

variable {θ : ℝ} {Γ Λ : Set (E (n+1))} {K : Solid (n+1)}
    {ν : E (n+1) → E (n+1)} {Φ σ : E (n+1) → ℝ} {φ : E n → ℝ}
    {q : E (n+1)} {z : E n}

def invRoot (k : ℕ) (Φ : E (n+1) → ℝ) (q : E (n+1)) :=
  Φ q ^ (-(1/(k:ℝ)))

def BalancedOnCap (θ : ℝ) (Φ : E (n+1) → ℝ) : Prop :=
  ∀ i : Fin n, capIntegral θ (fun q => ⟪q,horizontal (e i)⟫ * Φ q) = 0

def EvenOnCap (θ : ℝ) (Φ : E (n+1) → ℝ) : Prop :=
  ∀ q ∈ unitCap n θ, Φ (horizontalReflection q) = Φ q

structure RegularData (θ : ℝ) (Φ : E (n+1) → ℝ) : Prop where
  smooth : ContDiffOn ℝ ∞ Φ (unitCap n θ)
  positive : ∀ q ∈ unitCap n θ, 0 < Φ q

structure EvenData (θ : ℝ) (k : ℕ) (Φ : E (n+1) → ℝ) : Prop extends RegularData θ Φ where
  even : EvenOnCap θ Φ
  convex : ∀ q ∈ unitCap n θ, ∀ b, 0 ≤ capTau θ (invRoot k Φ) q b b
  conormal : ∀ q ∈ unitCap n θ ∩ ground n,
    capConormal θ (invRoot k Φ) q ≤ Real.cot θ * invRoot k Φ q

structure GeneralData (θ : ℝ) (k : ℕ) (Φ : E (n+1) → ℝ) : Prop extends RegularData θ Φ where
  balance : BalancedOnCap θ Φ
  convex : ∀ q ∈ unitCap n θ, ∀ b, 0 ≤ capTau θ (invRoot k Φ) q b b
  conormal : ∀ q ∈ unitCap n θ ∩ ground n,
    capConormal θ (invRoot k Φ) q = Real.cot θ * invRoot k Φ q

theorem horizontal_ground (z : E n) : horizontal z ∈ ground n := vertical_component (z,0)

theorem horizontal_zeta (R : ℝ) (z x : E n) :
    ⟪zeta R x,horizontal z⟫ = ⟪z,x⟫ / w x := by
  rw [real_inner_comm,horizontal,zeta,shiftDown,inner_sub_right,inner_direction,ambient_inner]
  simp [plane,dot,pole]

theorem cap_moment_chart (hθ : Acute θ) (he : EqOn φ (pull θ Φ) (disk n (Real.tan θ)))
    (b : E n) :
    capIntegral θ (fun q => ⟪q,horizontal b⟫ * Φ q) =
      ∫ x in disk n (Real.tan θ), ⟪b,x⟫ * ((Hess w x).det * φ x) := by
  rw [capIntegral_chart hθ]
  apply setIntegral_congr_fun measurableSet_closedBall
  intro x hx
  simp only [Wide.pull,Function.comp_apply,horizontal_zeta,he hx,sphericalDensity]
  field_simp [(w_pos x).ne']

theorem inner_coordinate_sum (b : E n) : ∑ i : Fin n, b i • e i = b := by
  simpa [OrthonormalBasis.repr_apply_apply,EuclideanSpace.basisFun_apply,e,
    EuclideanSpace.inner_single_left] using (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr b

theorem moment_of_components (hc : ContinuousOn f (disk n R))
    (h : ∀ i : Fin n, (∫ x in disk n R, ⟪e i,x⟫ * f x) = 0) (b : E n) :
    (∫ x in disk n R, ⟪b,x⟫ * f x) = 0 := by
  rw [← inner_coordinate_sum b]
  simp only [sum_inner,real_inner_smul_left,Finset.sum_mul,mul_assoc]
  have hi (i : Fin n) : IntegrableOn (fun x => b i * (⟪e i,x⟫ * f x)) (disk n R) volume :=
    (continuousOn_const.mul ((continuous_const.inner continuous_id).continuousOn.mul
      hc)).integrableOn_compact (disk_compact n R)
  rw [integral_finsetSum _ (fun i _ => hi i)]
  simp_rw [integral_const_mul,h,mul_zero,Finset.sum_const_zero]

theorem balance_iff (hθ : Acute θ) (hc : ContinuousOn φ (disk n (Real.tan θ)))
    (he : EqOn φ (pull θ Φ) (disk n (Real.tan θ))) :
    BalancedOnCap θ Φ ↔ MomentCondition (Real.tan θ) φ := by
  rw [moment_iff]
  constructor
  · intro hm
    exact moment_of_components ((det_w_cont n _).mul hc)
      (fun i => (cap_moment_chart hθ he (e i)).symm.trans (hm i))
  exact fun h i => (cap_moment_chart hθ he _).trans (h _)

theorem even_iff (hθ : Acute θ) (he : EqOn φ (pull θ Φ) (disk n (Real.tan θ))) :
    EvenOnCap θ Φ ↔ EvenOn (Real.tan θ) φ := by
  constructor
  · intro h x hx
    rw [he (show -x ∈ disk n _ by simpa using hx),he hx]
    simpa only [Wide.pull,Function.comp_apply,zeta_reflect] using h _ ((zeta_bijective n hθ).mapsTo hx)
  intro h q hq
  obtain ⟨x,hx,rfl⟩ := (zeta_bijective n hθ).surjOn hq
  rw [zeta_reflect]
  exact ((he (show -x ∈ disk n _ by simpa using hx)).symm.trans (h _ hx)).trans (he hx)

theorem RegularData.extend (h : RegularData θ Φ) (hθ : Acute θ) :
    ∃ φ, Smooth (Real.tan θ) φ ∧ Positive (Real.tan θ) φ ∧
      EqOn φ (pull θ Φ) (disk n (Real.tan θ)) := by
  obtain ⟨φ,hφ,he⟩ := extend_pull hθ h.smooth
  exact ⟨φ,hφ,fun _ hx => (h.positive _ ((zeta_bijective _ hθ).mapsTo hx)).trans_eq (he hx).symm,he⟩

theorem invRoot_pull (k : ℕ) (he : EqOn φ (pull θ Φ) (disk n (Real.tan θ))) :
    EqOn (transform k 1 φ) (pull θ (invRoot k Φ)) (disk n (Real.tan θ)) := by
  intro x hx
  rw [transform,show 1+(k:ℝ)-1 = k by ring,he hx]
  rfl

theorem EvenData.extend (h : EvenData θ k Φ) (hθ : Acute θ) :
    ∃ φ, Smooth (Real.tan θ) φ ∧ Positive (Real.tan θ) φ ∧
      EvenOn (Real.tan θ) φ ∧ ConvexDatum (Real.tan θ) (root k φ) ∧
      EqOn φ (pull θ Φ) (disk n (Real.tan θ)) := by
  obtain ⟨φ,hφ,hp,he⟩ := h.toRegularData.extend hθ
  have hc : C2 (Real.tan θ) (transform k 1 φ) := fun x hx =>
    cd_transform (hφ.reg _ hx) (hp x hx) _ _
  have ht := invRoot_pull k he
  have hm := (zeta_bijective n hθ).mapsTo
  refine ⟨φ,hφ,hp,(even_iff hθ he).mp h.even,datum_of_spherical hθ hc
    (fun x hx => Real.rpow_pos_of_pos (hp x hx) _) ?_ ?_,he⟩
  · intro x hx a
    rw [← capTau_zeta hθ hx hc ht]
    exact h.convex _ (hm hx) a
  intro x hx
  have hu := mem_disk.mpr hx.le
  rw [← capConormal_zeta hθ hu (hc.diff hu) ht,ht hu]
  exact h.conormal _ ⟨hm hu,(zeta_ground hθ).mpr hx⟩

theorem GeneralData.extend (h : GeneralData θ k Φ) (hθ : Acute θ) :
    ∃ φ, Compatible (Real.tan θ) k φ ∧ EqOn φ (pull θ Φ) (disk n (Real.tan θ)) := by
  obtain ⟨φ,hφ,hp,he⟩ := h.toRegularData.extend hθ
  have hc : C3 (Real.tan θ) (transform k 1 φ) := fun x hx =>
    ((hφ x hx).of_le (by simp : (3:WithTop ℕ∞) ≤ ∞)).rpow_const_of_ne (hp x hx).ne'
  have ht := invRoot_pull k he
  have hm := (zeta_bijective n hθ).mapsTo
  refine ⟨φ,⟨hφ,hp,(balance_iff hθ hφ.reg.cont he).mp h.balance,lift_convex hθ hc ?_ ?_⟩,he⟩
  · intro x hx a
    rw [← capTau_zeta hθ hx hc.c2 ht]
    exact h.convex _ (hm hx) a
  intro x hx
  have hu := mem_disk.mpr hx.le
  rw [← capConormal_zeta hθ hu (hc.c2.diff hu) ht,ht hu]
  exact h.conormal _ ⟨hm hu,(zeta_ground hθ).mpr hx⟩

theorem coordinates_regular (hθ : Acute θ) (hq : q ∈ unitCap n θ) :
    ContDiffAt ℝ ∞ (coordinates (Real.tan θ)) q := by
  obtain ⟨x,_,rfl⟩ := (zeta_bijective n hθ).surjOn hq
  have hc : ContDiff ℝ ∞ (ambient n).symm := (ambient n).symm.contDiff
  unfold coordinates inverseChart
  refine ((hc.contDiffAt.snd.add contDiffAt_const).inv ?_).smul hc.contDiffAt.fst
  change ((ambient n).symm (zeta (Real.tan θ) x)).2 +
    (Real.sqrt (1 + Real.tan θ ^ 2))⁻¹ ≠ 0
  rw [zeta_chart,ContinuousLinearEquiv.symm_apply_apply]
  simpa [chart,pole,normal] using (inv_ne_zero (w_pos x).ne')

theorem cap_regular_of_chart {m : WithTop ℕ∞} (hm : m ≤ ∞) (hθ : Acute θ)
    (hc : ∀ x ∈ disk n (Real.tan θ), ContDiffAt ℝ m φ x)
    (he : EqOn φ (pull θ Φ) (disk n (Real.tan θ))) :
    ContDiffOn ℝ m Φ (unitCap n θ) := by
  have hh : ContDiffOn ℝ m (φ ∘ coordinates (Real.tan θ)) (unitCap n θ) :=
    fun q hq => ((hc _ (region_coordinates hθ hq).1).comp q
      ((coordinates_regular hθ hq).of_le hm)).contDiffWithinAt
  refine hh.congr fun q hq => ?_
  rw [Function.comp_apply,he (region_coordinates hθ hq).1,Wide.pull,Function.comp_apply,
    (region_coordinates hθ hq).2]

end CapillaryCM
