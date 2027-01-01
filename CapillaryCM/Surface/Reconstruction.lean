import CapillaryCM.Surface.ImageChart

/-! # The capillary hypersurface determined by the support function
-/
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff NNReal Matrix.Norms.Elementwise

namespace CapillaryCM.Surface

open CapillaryLp CapillaryLp.Wide

variable {n : ℕ} {R θ : ℝ} {Γ Λ : Set (E (n+1))} {K : Solid (n+1)}
    {ν : E (n+1) → E (n+1)} {Φ σ : E (n+1) → ℝ} {u v : E n → ℝ}
    {x y : E n} {Y Z : E n → E (n+1)} {F G : E n → E n}
    {q d e₀ a b z : E (n+1)} {r t : ℝ} {α : ℝ≥0}


open DiskSpace CapillaryCM.Round

theorem StrictSupport.reconstruct (h : StrictSupport (radius θ) u) (hθ : Nonobtuse θ) (hn : 0 < n)
    (hp : Positive (radius θ) u) (hu : ContDiff ℝ 3 u) :
    FiniteSurface θ (Round.contact u '' disk n (radius θ)) (Round.body θ u)
      (imageNormal (radius θ) (Round.contact u)) := by
  have hr := radius_pos hθ.angle
  have hc := h.charts hr hθ.radius_le hu
  have hi := h.injective hr hθ.radius_le
  have hs := strict_supported hθ h.reg hp h.robin h.form_pos
  have hd := (contact_two hu).continuous
  have hz := zero_mem_disk n hr.le
  refine ⟨(disk_compact _ _).image hd,
    ((disk_convex n _).isConnected ⟨_,hz⟩).image _ hd.continuousOn,?_,
    body_has_interior hθ h.reg hp,hs.upper,h.frontier hθ hp,?_,?_,?_,
    fun q hq => ⟨(hc q hq).choose⟩⟩
  · have he := rim_norm hr (norm_e (⟨0,hn⟩ : Fin n))
    refine ⟨_,⟨_,mem_disk.mpr he.le,rfl⟩,?_⟩
    change ⟪Round.contact u _,vertical n⟫ = 0
    rw [Round.contact,vertical_component]
    change altitude u _ = 0
    rw [altitude,height_boundary h.robin he,mul_zero]
  · rintro _ ⟨x,hx,rfl⟩
    rw [imageNormal_apply hi hx,stereo_unit]
  · rintro _ ⟨x,hx,rfl⟩
    rw [imageNormal_apply hi hx]
    exact hs.planes _ hx
  · rintro _ ⟨⟨x,hx,rfl⟩,he⟩
    change ⟪Round.contact u x,vertical n⟫ = 0 at he
    rw [Round.contact,vertical_component] at he
    have hh := (mem_disk.mp hx).eq_or_lt.resolve_right
      (fun h' => (altitude_pos hr h.reg (hp _ hz) h.robin h.form_pos h').ne' he)
    rw [imageNormal_apply hi hx,stereo_height,scale_rim hθ.angle hh]
    ring

theorem StrictSupport.patch (h : StrictSupport (radius θ) u) (hθ : Nonobtuse θ) (hu : ContDiff ℝ 3 u)
    (hs : FiniteSurface θ (Round.contact u '' disk n (radius θ)) K
      (imageNormal (radius θ) (Round.contact u))) :
    FinitePatch (radius θ) (Round.contact u '' disk n (radius θ))
      (imageNormal (radius θ) (Round.contact u)) (Round.contact u) stereo := by
  have hr := radius_pos hθ.angle
  have hi := h.injective hr hθ.radius_le
  exact ⟨hr,⟨fun x hx => ⟨x,hx,rfl⟩,hi,Subset.rfl⟩,fun _ hx => imageNormal_apply hi hx,
    fun _ _ => stereo_unit _,fun x hx => hs.charts _ ⟨x,hx,rfl⟩,contact_two hu,
    (stereo_smooth n).of_le (by simp),fun _ _ => stereo_rank _⟩

end CapillaryCM.Surface
