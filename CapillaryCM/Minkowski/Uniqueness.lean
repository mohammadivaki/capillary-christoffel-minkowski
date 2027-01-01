import CapillaryCM.Minkowski.Comparison

/-! # Uniqueness up to a horizontal translation
-/
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff NNReal Matrix.Norms.Elementwise

namespace CapillaryCM.Minkowski

open CapillaryLp CapillaryLp.Wide

variable {n : ℕ} {R θ : ℝ} {Γ Λ : Set (E (n+1))} {K : Solid (n+1)}
    {ν : E (n+1) → E (n+1)} {Φ σ : E (n+1) → ℝ} {u v : E n → ℝ}
    {x y : E n} {Y Z : E n → E (n+1)} {F G : E n → E n}
    {q d e₀ a b z : E (n+1)} {r t : ℝ} {α : ℝ≥0}


open CapillaryCM.Round

theorem contact_diff_eq (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x)
    (he : tensorMat u x = tensorMat v x) :
    fderiv ℝ (Round.contact u) x = fderiv ℝ (Round.contact v) x := by
  ext1 a
  have hh : formMap u x a = formMap v x a := by
    apply ext_inner_right ℝ
    intro b
    rw [formMap_pair hu,formMap_pair hv,← tensorMat_pair hu,← tensorMat_pair hv,he]
  rw [contact_D hu,contact_D hv,hh]

theorem contact_difference (hr : 0 < R) (hu : C2 R u) (hv : C2 R v)
    (he : EqOn (tensorMat u) (tensorMat v) (disk n R))
    (hx : x ∈ disk n R) (hy : y ∈ disk n R) :
    Round.contact v x - Round.contact u x = Round.contact v y - Round.contact u y := by
  let f := Round.contact v - Round.contact u
  have hd : ∀ z ∈ disk n R, DifferentiableAt ℝ f z :=
    fun z hz => (contact_diff (hv _ hz)).sub (contact_diff (hu _ hz))
  change f x = f y
  refine (disk_convex n R).is_const_of_fderivWithin_eq_zero
    (fun z hz => (hd z hz).differentiableWithinAt) ?_ hx hy
  intro z hz
  rw [(hd z hz).fderivWithin (disk_unique n hr z hz),
    fderiv_sub (contact_diff (hv _ hz)) (contact_diff (hu _ hz)),
    contact_diff_eq (hu _ hz) (hv _ hz) (he hz),sub_self]

theorem uniqueness (hθ : Nonobtuse θ) (hn : 0 < n)
    (h : Realization θ Φ Γ) (h' : Realization θ Φ Λ) :
    ∃ a ∈ ground n, Λ = (fun p => p+a) '' Γ := by
  obtain ⟨u,hu,hs,rfl⟩ := h.support hθ.angle
  obtain ⟨v,hv,ht,rfl⟩ := h'.support hθ.angle
  have he := hs.tensor_eq ht hθ hn hu hv
  have hr := radius_pos hθ.angle
  let y := radius θ • e (⟨0,hn⟩ : Fin n)
  have hy : ‖y‖ = radius θ := rim_norm hr (norm_e _)
  let a := Round.contact v y - Round.contact u y
  refine ⟨a,?_,?_⟩
  · change ⟪Round.contact v y - Round.contact u y,vertical n⟫ = 0
    rw [inner_sub_left,Round.contact,Round.contact,vertical_component,vertical_component]
    change altitude v y - altitude u y = 0
    rw [altitude,altitude,height_boundary hs.robin hy,height_boundary ht.robin hy,sub_self]
  rw [image_image]
  refine image_congr (fun x hx => ?_)
  exact (sub_eq_iff_eq_add'.mp (contact_difference hr hs.reg ht.reg he hx (mem_disk.mpr hy.le)))

end CapillaryCM.Minkowski
