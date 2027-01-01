import CapillaryCM.Rank.North

/-! # The least eigenvalue at a positive minimum of the support

For an acute angle the minimum lies in the interior. At the right angle
the normal derivative vanishes, and the Hessian is nonnegative at a
boundary minimum by taking one-sided second derivatives.
-/
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace CapillaryCM.Round

open CapillaryLp

variable {n k : ℕ} {R : ℝ} {u v w₀ g f : E n → ℝ} {x y : E n}


open CapillaryLp.Wide
open scoped Matrix.Norms.Elementwise

variable {θ : ℝ} {Γ Λ : Set (E (n+1))} {K : Solid (n+1)}
    {ν : E (n+1) → E (n+1)} {Φ σ : E (n+1) → ℝ} {φ : E n → ℝ}
    {q : E (n+1)} {z : E n}

variable {a b c d : E n} {Y Z : E n → E (n+1)} {r A B : ℝ}

open Matrix

theorem rescale_radial (hu : DifferentiableAt ℝ u x) :
    fderiv ℝ (rescale u) x x = (scale x - 1) * rescale u x - scale x * height u x := by
  rw [rescale_D hu,real_inner_self_eq_norm_sq,rescale,height]
  linear_combination -scale x * u x * scale_mul x

theorem minimum_interior (hr : R < 1) (hu : C2 R u) (hb : Robin R u)
    (hx : x ∈ disk n R) (hp : 0 < rescale u x) (hm : IsMinOn (rescale u) (disk n R) x) :
    ‖x‖ < R := by
  apply (mem_disk.mp hx).lt_of_ne
  intro he
  have hh := min_radial_nonpos (cd2_diff (rescale_regular (hu x hx))) hx (fun _ hy => hm hy)
  have hc : 0 < scale x - 1 := by
    have hl := (height_lt_iff one_pos _).mpr (he.trans_lt hr)
    norm_num [rimHeight] at hl
    exact sub_pos.mpr hl
  rw [rescale_radial (hu.diff hx),height_boundary hb he,mul_zero,sub_zero] at hh
  exact (mul_pos hc hp).not_ge hh

/-- At θ = π/2 the conormal derivative vanishes. The minimum may be
on the boundary. The first derivative still vanishes there. -/
theorem stationary_min (hR : 0 < R) (hr : R ≤ 1) (hu : C2 R u) (hb : Robin R u)
    (hx : x ∈ disk n R) (hp : 0 < rescale u x) (hm : IsMinOn (rescale u) (disk n R) x) :
    fderiv ℝ (rescale u) x = 0 := by
  rcases hr.lt_or_eq with ha|he
  · have hi := minimum_interior ha hu hb hx hp hm
    have hl : IsLocalMin (rescale u) x :=
      Filter.eventually_of_mem (closedBall_mem_nhds_of_mem
        (show x ∈ ball (0 : E n) R by simpa [mem_ball])) (fun _ hy => hm hy)
    exact hl.fderiv_eq_zero
  · apply min_stationary hR (cd2_diff (rescale_regular (hu x hx))) hx (fun _ hy => hm hy)
    intro hy
    rw [rescale_radial (hu.diff hx),height_boundary hb hy,mul_zero,sub_zero,scale,hy,he]
    norm_num

theorem minimum_definite (hR : 0 < R) (hr : R ≤ 1) (hu : C2 R u) (hb : Robin R u)
    (hx : x ∈ disk n R) (hp : 0 < rescale u x) (hm : IsMinOn (rescale u) (disk n R) x) :
    (tensorMat u x).PosDef := by
  have hd := stationary_min hR hr hu hb hx hp hm
  have hh := min_second hR (rescale_regular (hu x hx)) hx hd (fun _ hy => hm hy)
  have he (b : E n) (hb : b ≠ 0) : 0 < form (tensorMat u x) b b := by
    have hv : 0 < roundTau (rescale u) x b b := by
      rw [roundTau,hd,show (0:E n →L[ℝ] ℝ) (roundConnection x b b) = 0 from rfl,sub_zero,metric_eq,
        real_inner_self_eq_norm_sq]
      have h := scale_pos x
      have ht := norm_pos_iff.mpr hb
      exact add_pos_of_nonneg_of_pos (hh b) (by positivity)
    rw [tau_rescale (hu x hx)] at hv
    rw [tensorMat_form (hu x hx)]
    exact div_pos (pos_of_mul_pos_right hv (scale_pos x).le) (scale_pos x)
  apply Matrix.PosDef.of_dotProduct_mulVec_pos (tensorMat_symm (hu x hx))
  intro b hb
  simpa only [form,star_trivial,WithLp.ofLp_toLp] using he (WithLp.toLp 2 b) (by simpa)

theorem definite_somewhere (hR : 0 < R) (hr : R ≤ 1) (hu : C2 R u) (hb : Robin R u)
    (hp : Positive R u) : ∃ x ∈ disk n R, (tensorMat u x).PosDef := by
  have hc : ContinuousOn (rescale u) (disk n R) :=
    fun x hx => (rescale_regular (hu x hx)).continuousAt.continuousWithinAt
  obtain ⟨x,hx,hm⟩ := (disk_compact n R).exists_isMinOn ⟨0,zero_mem_disk n hR.le⟩ hc
  exact ⟨x,hx,minimum_definite hR hr hu hb hx (mul_pos (scale_pos _) (hp _ hx)) hm⟩

end CapillaryCM.Round
