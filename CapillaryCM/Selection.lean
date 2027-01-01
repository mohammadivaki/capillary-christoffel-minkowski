import CapillaryCM.StandardSupport
import CapillaryLp.JetBound
import PaperLib.Geometry.Convex.HausdorffVolume

/-! # Hausdorff convergence and the support of the limit -/
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace CapillaryCM

open CapillaryLp

variable {n k : ℕ} {R : ℝ} {u v w₀ g f : E n → ℝ} {x y : E n}


open scoped NNReal
variable {K : Solid (n+1)} {p d : E (n+1)} {M c t a b : ℝ} {D : ℝ≥0}
    {U : ℕ → E n → ℝ} {A : ℕ → Solid (n+1)}


/-- The section in the horizontal support plane. -/
def sectionBase (K : Solid (n+1)) := {y : E n | ambient n (y,0) ∈ K}

theorem point_limit (hK : Tendsto A atTop (𝓝 K)) (hp : p ∈ K) :
    Tendsto (fun i => CapillaryLp.Steiner.foot (A i) p) atTop (𝓝 p) := by
  have hh := CapillaryLp.Steiner.gap_tendsto hK p
  rw [CapillaryLp.Steiner.gap_eq_zero.mpr hp] at hh
  simpa only [CapillaryLp.Steiner.gap,sub_zero,sub_sub_cancel] using
    (tendsto_const_nhds (x:=p)).sub hh

theorem mem_limit (hK : Tendsto A atTop (𝓝 K)) (hp : ∀ i, p ∈ A i) : p ∈ K := by
  apply CapillaryLp.Steiner.gap_eq_zero.mp
  apply tendsto_nhds_unique (CapillaryLp.Steiner.gap_tendsto hK p)
  exact tendsto_const_nhds.congr (fun i =>
    (CapillaryLp.Steiner.gap_eq_zero.mpr (hp i)).symm)

theorem upper_limit (hn : 0 < n) (hR : 0 < R) (hu : ∀ i, Cap R (U i))
    (hK : Tendsto (fun i => solid R (U i)) atTop (𝓝 K)) (hp : p ∈ K) :
    0 ≤ ⟪p,vertical n⟫ :=
  ge_of_tendsto ((point_limit hK hp).inner tendsto_const_nhds)
    (Eventually.of_forall fun i => solid_upper hn hR (hu i) (CapillaryLp.Steiner.foot_mem _ _))

theorem ordinary_limit (hK : Tendsto A atTop (𝓝 K)) (hd : ‖d‖ ≤ 1) :
    Tendsto (fun i => (A i).innerSupportFun d) atTop (𝓝 (K.innerSupportFun d)) :=
  tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg)
    (fun i => by rw [Real.dist_eq]; exact (A i).abs_innerSupportFun_sub_le_dist K hd)
    (tendsto_iff_dist_tendsto_zero.mp hK))

def affineSupport (K : Solid (n+1)) (x : E n) := K.innerSupportFun (direction x) * w x

theorem affine_limit (hn : 0 < n) (hR : 0 < R) (hu : ∀ i, Cap R (U i))
    (hK : Tendsto (fun i => solid R (U i)) atTop (𝓝 K)) (hx : x ∈ disk n R) :
    Tendsto (fun i => U i x) atTop (𝓝 (affineSupport K x)) := by
  apply ((ordinary_limit hK (direction_unit x).le).mul_const (w x)).congr
  intro i
  rw [Double.patch_support (solid_patch hn hR (hu i)) hx,support,div_mul_cancel₀ _ (w_pos x).ne']

theorem affine_plane {z : Space n} (hp : ambient n z ∈ K) (x : E n) :
    plane z x ≤ affineSupport K x := by
  have hl := ConvexBody.inner_le_innerSupportFun (direction x) hp
  rw [inner_direction] at hl
  exact (div_le_iff₀ (w_pos _)).mp hl

theorem affine_pole (K : Solid (n+1)) : affineSupport K 0 = K.innerSupportFun (vertical n) := by
  have he : direction (0 : E n) = vertical n := by simp [direction,normal,vertical]
  rw [affineSupport,he,w_zero,mul_one]

theorem solid_pole (hn : 0 < n) (hR : 0 < R) (hu : Cap R u) :
    (solid R u).innerSupportFun (vertical n) = u 0 := by
  rw [← affine_pole,affineSupport,Double.patch_support (solid_patch hn hR hu)
    (zero_mem_disk n hR.le),support,w_zero,div_one,mul_one]

theorem solid_contains_zero (hn : 0 < n) (hR : 0 < R) (hu : Cap R u)
    (hp : Positive R u) : (0 : E (n+1)) ∈ solid R u := by
  have hh : (0:E n) ∈ Center.base R u :=
    fun x hx => by rw [inner_zero_left]; exact (hp _ hx).le
  simpa only [show ((0:E n),(0:ℝ)) = (0:Space n) from rfl,map_zero] using
    (mem_solid hn hR hu).mpr (base_body_iff.mp hh)

theorem jet_selection (hn : 0 < n) (hR : 0 < R) (hu : ∀ i, Cap R (U i))
    (hJ : ∀ i, DiskSpace.JetBound R D (U i)) :
    ∃ (K : Solid (n+1)) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun i => solid R (U (φ i))) atTop (𝓝 K) := by
  apply solid_selection hn hR D.coe_nonneg hu
  intro i x hx
  rw [support,abs_div,abs_of_pos (w_pos x)]
  exact (div_le_self (abs_nonneg _) (one_le_w x)).trans (by simpa using (hJ i).val x hx)

end CapillaryCM
