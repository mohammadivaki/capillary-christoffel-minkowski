import CapillaryCM.EmbeddedRim

/-! # The tangent-plane argument for a convex cap

We use Theorem 3.5 of Ghomi in the case where the normal map already
parametrizes a subset of the open upper hemisphere. The farthest point
from a tangent plane cannot lie in the interior on the wrong side of
the plane. The boundary support is the one computed in Theorem 2.5.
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

structure EmbeddedBoundary (R : ℝ) (u : E n → ℝ) : Prop where
  embedding : IsEmbedding (fun x : sphere (0:E n) 1 => gradient (rimHomogeneous R u) x)
  frontier : gradient (rimHomogeneous R u) '' sphere 0 1 = _root_.frontier (footprint R u)
  image : horizontal '' (gradient (rimHomogeneous R u) '' sphere 0 1) = sheet R u ∩ ground n
  planes : ∀ a : E n, ‖a‖ = 1 →
    IsGreatest ((fun p => ⟪p,a⟫) '' footprint R u) (rimHomogeneous R u a)

theorem embedded_boundary (hn : 0 < n) (hR : 0 < R) (hu : Cap R u) (hs : Smooth R u) :
    EmbeddedBoundary R u :=
  ⟨rim_embedding hR hu,rim_frontier hR hu hs,rim_image hn hR hu,
    fun _ ha => (rim_support hn hR hu ha).1⟩

theorem EmbeddedBoundary.support (h : EmbeddedBoundary R u) (hn : 0 < n) (hR : 0 < R)
    (hu : Cap R u) (hp : q ∈ sheet R u ∩ ground n) (hx : x ∈ disk n R) :
    ⟪q,direction x⟫ ≤ ⟪position u x,direction x⟫ := by
  rw [← h.image,h.frontier] at hp
  obtain ⟨p,hp,rfl⟩ := hp
  have hm := (footprint_compact hu).isClosed.frontier_subset hp
  rw [horizontal,inner_direction,position,inner_direction,plane_point_self,
    div_le_div_iff_of_pos_right (w_pos x),plane,add_zero]
  by_cases hz : x = 0
  · have hh := hu.height_pos hn (show ‖(0:E n)‖ < R by simpa)
    simpa [hz] using hh.le
  let a := NormedSpace.normalize x
  have ha : ‖a‖ = 1 := NormedSpace.norm_normalize hz
  have he : ‖x‖ • a = x := NormedSpace.norm_smul_normalize x
  have ht := (h.planes a ha).2 (mem_image_of_mem _ hm)
  change ⟪p,a⟫ ≤ rimHomogeneous R u a at ht
  rw [rimHomogeneous,perspective,rim_coord hR ha,ha] at ht
  have hh := (hu.dilate hn (mem_disk.mpr (rim_norm hR ha).le)
    (div_pos (norm_pos_iff.mpr hz) hR) ((div_le_iff₀ hR).mpr (by simpa using mem_disk.mp hx))).1
  rw [smul_smul,div_mul_cancel₀ _ hR.ne',he] at hh
  calc
    _ = ‖x‖ * ⟪p,a⟫ := by rw [← real_inner_smul_right,he]
    _ ≤ _ := (mul_le_mul_of_nonneg_left ht (norm_nonneg _)).trans (by
      convert hh using 1
      ring)

theorem farthest_interior (hu : Cap R u) (hy : ‖y‖ < R)
    (hm : IsMaxOn (fun a => ⟪position u a,direction x⟫) (disk n R) y) : x = y := by
  have hh : IsLocalMax (fun a => ⟪position u a,direction x⟫) y :=
    hm.isLocalMax (closedBall_mem_nhds_of_mem (by simpa using hy))
  have hc := hu.reg y (mem_disk.mpr hy.le)
  have he := DFunLike.congr_fun hh.fderiv_eq_zero (x-y)
  rw [fderiv_inner_apply ℝ (position_diff hc) (differentiableAt_const _),(hasFDerivAt_const (𝕜:=ℝ) (direction x) y).fderiv] at he
  change ⟪position u y, (0:E (n+1))⟫ + ⟪fderiv ℝ (position u) y (x-y),direction x⟫ = 0 at he
  rw [inner_zero_right,zero_add,D_position_ambient hc,
    inner_direction,D_point hc,plane] at he
  simp only [grad_pair hc,div_eq_zero_iff,(w_pos x).ne',or_false,← sub_eq_add_neg,← map_sub] at he
  exact by_contra (fun hn => (hu.pos y (mem_disk.mpr hy.le) _ (sub_ne_zero.mpr hn)).ne' he)

theorem tangent_supports (h : EmbeddedBoundary R u) (hn : 0 < n) (hR : 0 < R)
    (hu : Cap R u) (hx : x ∈ disk n R) (hy : y ∈ disk n R) :
    ⟪position u y,direction x⟫ ≤ ⟪position u x,direction x⟫ := by
  have hc : ContinuousOn (fun a => ⟪position u a,direction x⟫) (disk n R) :=
    fun a ha => ((position_diff (hu.reg a ha)).continuousAt.inner continuousAt_const).continuousWithinAt
  obtain ⟨z,hz,hm⟩ := (disk_compact n R).exists_isMaxOn ⟨x,hx⟩ hc
  refine (hm hy).trans ?_
  rcases (mem_disk.mp hz).eq_or_lt with he|he
  · exact h.support hn hR hu ⟨⟨z,hz,rfl⟩,(position_vertical u z).trans (height_boundary hu.robin he)⟩ hx
  exact le_of_eq (by rw [farthest_interior hu he hm])

theorem tangent_body (h : EmbeddedBoundary R u) (hn : 0 < n) (hR : 0 < R)
    (hu : Cap R u) (hx : x ∈ disk n R) :
    direction x ∈ supportingNormals (solid R u) (position u x) := by
  constructor
  · apply (mem_solid hn hR hu (z:=point u x)).mpr
    refine ⟨hu.height_nn hn hx,fun y hy => ?_⟩
    have hh := tangent_supports h hn hR hu hy hx
    rwa [position,position,inner_direction,inner_direction,plane_point_self,
      div_le_div_iff_of_pos_right (w_pos _)] at hh
  intro p hp
  obtain ⟨z,rfl⟩ := (ambient n).surjective p
  rw [position,inner_direction,inner_direction,plane_point_self,
    div_le_div_iff_of_pos_right (w_pos _)]
  exact ((mem_solid hn hR hu).mp hp).2 _ hx

/-- Ghomi's convex-cap conclusion in the coordinates of the inverse Gauss map.
The body is the intersection of the upper half-space and the supporting
half-spaces. -/
theorem ghomi_cap (hn : 0 < n) (hθ : Acute θ) (hu : Cap (Real.tan θ) u)
    (hs : Smooth (Real.tan θ) u) (he : EmbeddedBoundary (Real.tan θ) u) :
    CapillarySurface θ (sheet (Real.tan θ) u) (solid (Real.tan θ) u)
      (outerNormal (Real.tan θ) u) := by
  have hp {x : E n} (hx : x ∈ disk n (Real.tan θ)) := tangent_body he hn hθ.tan_pos hu hx
  have hf : frontier (solid (Real.tan θ) u : Set (E (n+1))) =
      sheet (Real.tan θ) u ∪ baseFace (Real.tan θ) u := by
    refine Subset.antisymm (solid_frontier hn hθ.tan_pos hu).subset ?_
    rintro q (⟨x,hx,rfl⟩|hb)
    · exact supporting_frontier (direction_unit x) (hp hx)
    apply supporting_frontier (show ‖-vertical n‖ = 1 by rw [norm_neg,vertical_unit])
    refine ⟨hb.1,fun p h => ?_⟩
    rw [inner_neg_right,inner_neg_right,neg_le_neg_iff,show ⟪q,vertical n⟫ = 0 from hb.2]
    exact solid_upper hn hθ.tan_pos hu h
  refine ⟨?_,?_,?_,hu.nonempty_interior hn hθ.tan_pos,fun _ h => solid_upper hn hθ.tan_pos hu h,
    hf,fun _ _ => direction_unit _,?_,?_,?_⟩
  · rw [sheet_image]
    exact hu.surface_compact.image (ambient n).continuous
  · rw [sheet_image]
    exact (hu.surface_connected hθ.tan_pos).image _ (ambient n).continuous.continuousOn
  · rw [← he.image]
    exact ⟨_,⟨_,⟨e (⟨0,hn⟩ : Fin n),mem_sphere_zero_iff_norm.mpr (norm_e _),rfl⟩,rfl⟩⟩
  · rintro _ ⟨x,hx,rfl⟩
    rw [outerNormal,normalIndex_position hu hx]
    exact hp hx
  · rintro _ ⟨⟨x,hx,rfl⟩,hh⟩
    have hz : height u x = 0 := (position_vertical u x).symm.trans hh
    have h := (mem_disk.mp hx).eq_or_lt.resolve_right (fun h => (hu.height_pos hn h).ne' hz)
    rw [outerNormal,normalIndex_position hu hx,direction_vertical,inv_w_eq h,
      Real.inv_sqrt_one_add_tan_sq hθ.cos_pos]
  rintro _ ⟨x,hx,rfl⟩
  exact hu.local_chart hs hθ.tan_pos hx

end CapillaryCM
