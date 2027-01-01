import CapillaryCM.PathTheorem

/-! # Using the spherical homotopy in the continuity method

The center need only be continuous in t. The graph of the horizontal shifts
is compact and connected. The formula for the datum is smooth in the space
variables and the independent parameters near this graph.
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

variable {Z : unitInterval → E (n+1)}

theorem horizontal_part (hq : q ∈ ground n) :
    horizontal (horizontalPart n q) = q := by
  obtain ⟨⟨a,r⟩,rfl⟩ := (ambient n).surjective q
  have he : r = 0 := (vertical_component (a,r)).symm.trans hq
  simp [horizontalPart,horizontal,he]

theorem Compatible.congr (hh : Compatible R k f) (hR : 0 < R)
    (hg : Smooth R g) (he : EqOn f g (disk n R)) : Compatible R k g := by
  have hp : Positive R g := fun _ hx => (hh.pos _ hx).trans_eq (he hx)
  refine ⟨hg,hp,hh.balance.congr he,weak_congr hR hh.robin
    (fun _ hx => (root_smooth k hg hp _ hx).of_le (by simp)) ?_⟩
  intro x hx
  rw [root_eq,root_eq,he hx]

theorem continuation_path (hθ : Acute θ) (h : GeneralData θ k Φ)
    (hc : Continuous Z) (hz : ∀ t, Z t ∈ ground n)
    (hp : ∀ t, ∀ q ∈ unitCap n θ, 0 < pathSupport θ k Φ Z t q)
    (hd : ∀ t, GeneralData θ k (capPath θ k Φ Z t)) :
    ∃ (X : unitInterval → ℝ × E n) (D : ℝ × E n → E n → ℝ),
      Continuous X ∧ Path (Real.tan θ) k (range X) D ∧
      ∀ t, EqOn (D (X t)) (Wide.pull θ (capPath θ k Φ Z t)) (disk n (Real.tan θ)) := by
  let R := Real.tan θ
  obtain ⟨φ,hφ,he⟩ := h.extend hθ
  obtain ⟨u,hu,hu'⟩ := extend_disk (m:=⊤) hθ.tan_pos (f:=root k φ)
    (fun x hx => (root_smooth k hφ.smooth hφ.pos _ hx).contDiffWithinAt)
  let X := graphPoint (horizontalPart n ∘ Z)
  have hX : Continuous X :=
    continuous_subtypeVal.prodMk ((horizontalPart n).continuous.comp hc)
  have hf (t) (x : E n) (hx : x ∈ disk n R) :
      support (centeredRoot R u (X t)) x = pathSupport θ k Φ Z t (zeta R x) := by
    have hh := join_chart (k:=k) hθ he t (horizontal_part (hz t)).symm hx
    refine Eq.trans ?_ hh
    simp only [support,centeredRoot,X,graphPoint,Center.gap,join,Pi.add_apply,Pi.smul_apply,
      Function.comp_apply,R,hu' hx]
  have hpos (t) : Positive R (centeredRoot R u (X t)) := by
    intro x hx
    have hh := hp t _ ((zeta_bijective n hθ).mapsTo hx)
    rw [← hf t x hx,support] at hh
    exact (div_pos_iff_of_pos_right (w_pos _)).mp hh
  have hD (t) : EqOn (pathData R k u (X t)) (Wide.pull θ (capPath θ k Φ Z t)) (disk n R) := by
    intro x hx
    rw [pathData,inversePower,hf t _ hx]
    rfl
  refine ⟨X,pathData R k u,hX,⟨isCompact_range hX,isPreconnected_range hX,?_,?_⟩,hD⟩
  · rintro _ ⟨t,rfl⟩ x hx
    exact pathData_near k hu (hpos t) hx
  rintro _ ⟨t,rfl⟩
  obtain ⟨g,hg,hg'⟩ := (hd t).extend hθ
  have hs : Smooth R (pathData R k u (X t)) :=
    inverse_smooth k (smooth_gap (join_smooth (fun _ _ => hu.contDiffAt) t) _) (hpos t)
  exact (hg.congr hθ.tan_pos hs (hg'.trans (hD t).symm)).data

end CapillaryCM
