import CapillaryCM.Inradius

/-! # The shear in Theorem 5.2
-/
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace CapillaryCM

open CapillaryLp

variable {n k : ℕ} {R : ℝ} {u v w₀ g f : E n → ℝ} {x y : E n}


open scoped NNReal
variable {Ω : Set (E n)} {G : E n → E n} {M r : ℝ} {p q z : E n}


variable {K : Set (Space n)} {H t : ℝ}

/-- The oblique cone over the base ball with vertex (p,H). -/
def coneHull (z : E n) (r : ℝ) (p : E n) (H : ℝ) :=
  convexHull ℝ (insert (p,H) ((fun y => (y,(0:ℝ))) '' closedBall z r))

theorem coneHull_subset (hc : Convex ℝ K) (hp : (p,H) ∈ K)
    (hz : ∀ y ∈ closedBall z r, (y,0) ∈ K) : coneHull z r p H ⊆ K :=
  convexHull_min (insert_subset hp (image_subset_iff.mpr hz)) hc

theorem coneHull_compact (z : E n) (r : ℝ) (p : E n) (H : ℝ) :
    IsCompact (coneHull z r p H) :=
  (((isCompact_closedBall z r).image (continuous_id.prodMk continuous_const)).insert _).convexHull

def shear (p : E n) : Space n →ₗ[ℝ] Space n where
  toFun x := (x.1 + x.2 • p,x.2)
  map_add' x y := by
    ext1
    · simp [add_smul]; abel
    · rfl
  map_smul' t x := by simp [smul_add,mul_smul]

theorem shear_base (p z : E n) : shear p (z,0) = (z,0) := by
  simp [shear]

theorem shear_of_cone (z p : E n) (r : ℝ) (hH : 0 < H) :
    shear (H⁻¹ • (p-z)) '' coneHull z r z H = coneHull z r p H := by
  have he : shear (H⁻¹ • (p-z)) (z,H) = (p,H) := by
    change (z + H • H⁻¹ • (p-z),H) = _
    rw [smul_inv_smul₀ hH.ne',add_sub_cancel]
  rw [coneHull,coneHull,LinearMap.image_convexHull,image_insert_eq,he,image_image]
  simp only [shear_base]

theorem shear_preserving (p : E n) : MeasurePreserving (shear p) volume volume := by
  have hm := (shear p).continuous_of_finiteDimensional.measurable
  refine ⟨hm,Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply hm hs,Measure.volume_eq_prod,Measure.prod_apply_symm (hm hs),
    Measure.prod_apply_symm hs]
  apply lintegral_congr
  intro t
  exact measure_preimage_add_right volume (t • p) ((fun x => (x,t)) ⁻¹' s)

theorem volume_oblique (z p : E n) (r : ℝ) (hH : 0 < H) :
    volume (coneHull z r p H) = volume (coneHull z r z H) := by
  let v := H⁻¹ • (p-z)
  have hi : Function.Injective (shear v) := by
    rintro ⟨a,t⟩ ⟨b,s⟩ h
    change (a+t • v,t) = (b+s • v,s) at h
    have ht : t = s := congrArg Prod.snd h
    subst s
    exact Prod.ext (add_right_cancel (congrArg Prod.fst h)) rfl
  rw [← (shear_preserving v).measure_preimage (coneHull_compact z r p H).measurableSet.nullMeasurableSet,
    ← shear_of_cone z p r hH,preimage_image_eq _ hi]

end CapillaryCM
