import CapillaryCM.Rank.Matrix
import CapillaryCM.Homogeneous
import CapillaryLp.ClosedCalculus

/-! # Capillary hypersurfaces of finite differentiability

The local chart definition and the normal height estimate are adapted from
CapillaryLp.LocalSurface, NormalHeight, VerticalSegments and AngleRange.
This regularity class also accommodates the strict approximations of Theorem 4.4.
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


open CapillaryCM.Round

structure StrictSupport (R : ℝ) (u : E n → ℝ) : Prop where
  reg : C2 R u
  robin : Robin R u
  pd : ∀ x ∈ disk n R, (tensorMat u x).PosDef

/-- A local parametrization at q and its local coordinate map. The surface
at the boundary is the part of the parametrization in the closed half-space.
The second fundamental form is positive definite with the outer orientation. -/
structure FiniteChart (Γ : Set (E (n+1))) (ν : E (n+1) → E (n+1)) (q : E (n+1)) where
  center : E n
  X : E n → E (n+1)
  Y : E (n+1) → E n
  N : E n → E (n+1)
  base : X center = q
  coord : Y q = center
  normal : N center = ν q
  smoothX : ContDiffAt ℝ 2 X center
  smoothY : ContDiffAt ℝ 2 Y q
  smoothN : ContDiffAt ℝ 2 N center
  left : ∀ᶠ z in 𝓝 center, Y (X z) = z
  right : ∀ᶠ p in 𝓝[Γ] q, X (Y p) = p ∧ N (Y p) = ν p
  cut : ∀ᶠ z in 𝓝 center, X z ∈ upperHalf n → X z ∈ Γ ∧ N z = ν (X z)
  tangent : ∀ a, ⟪fderiv ℝ X center a,ν q⟫ = 0
  tangentN : ∀ a, ⟪fderiv ℝ N center a,ν q⟫ = 0
  second : ∀ a, a ≠ 0 → 0 < ⟪fderiv ℝ X center a,fderiv ℝ N center a⟫

/-- A compact strictly convex capillary hypersurface, its enclosed body and
its outer unit normal. No global parametrization is prescribed. -/
structure FiniteSurface (θ : ℝ) (Γ : Set (E (n+1))) (K : Solid (n+1))
    (ν : E (n+1) → E (n+1)) : Prop where
  compact : IsCompact Γ
  connected : IsConnected Γ
  contact : (Γ ∩ ground n).Nonempty
  interior : (interior (K : Set (E (n+1)))).Nonempty
  upper : (K : Set (E (n+1))) ⊆ upperHalf n
  boundary : frontier (K : Set (E (n+1))) = Γ ∪ ((K : Set (E (n+1))) ∩ ground n)
  unit : ∀ q ∈ Γ, ‖ν q‖ = 1
  outward : ∀ q ∈ Γ, ν q ∈ supportingNormals K q
  angle : ∀ q ∈ Γ ∩ ground n, ⟪ν q,vertical n⟫ = Real.cos θ
  charts : ∀ q ∈ Γ, Nonempty (FiniteChart Γ ν q)


/-- The Hölder estimate is required up to the edge of the chart on the
side of the hypersurface in the closed upper half-space. -/
def FiniteChart.IsCubic (C : FiniteChart Γ ν q) (α : ℝ≥0) : Prop :=
  ContDiffAt ℝ 3 C.X C.center ∧
  ∃ ε : ℝ, 0 < ε ∧ DiskSpace.Holds α (fderiv ℝ (fderiv ℝ (fderiv ℝ C.X)))
    (closedBall C.center ε ∩ C.X ⁻¹' upperHalf n)

def Cubic (α : ℝ≥0) (Γ : Set (E (n+1))) (ν : E (n+1) → E (n+1)) : Prop :=
  ∀ q ∈ Γ, ∃ C : FiniteChart Γ ν q, C.IsCubic α

namespace FiniteChart

theorem inj_X (h : FiniteChart Γ ν q) : Function.Injective (fderiv ℝ h.X h.center) := by
  refine (injective_iff_map_eq_zero _).mpr ?_
  intro a ha
  by_contra hn
  have hh := h.second a hn
  rw [ha,inner_zero_left] at hh
  exact lt_irrefl _ hh

theorem inj_N (h : FiniteChart Γ ν q) : Function.Injective (fderiv ℝ h.N h.center) := by
  refine (injective_iff_map_eq_zero _).mpr ?_
  intro a ha
  by_contra hn
  have hh := h.second a hn
  rw [ha,inner_zero_right] at hh
  exact lt_irrefl _ hh

theorem normal_cont (h : FiniteChart Γ ν q) : ContinuousWithinAt ν Γ q := by
  have hc : ContinuousAt (h.N ∘ h.Y) q :=
    (show ContinuousAt h.N (h.Y q) by rw [h.coord]; exact h.smoothN.continuousAt).comp
      h.smoothY.continuousAt
  have ht := hc.continuousWithinAt (s:=Γ) |>.tendsto
  rw [Function.comp_apply,h.coord,h.normal] at ht
  exact ht.congr' (h.right.mono fun _ hz => hz.2)

theorem interior_patch (h : FiniteChart Γ ν q) (hq : 0 < ⟪q,vertical n⟫) :
    ∀ᶠ z in 𝓝 h.center, h.X z ∈ Γ ∧ h.N z = ν (h.X z) := by
  have he : Tendsto (fun z => ⟪h.X z,vertical n⟫) (𝓝 h.center)
      (𝓝 ⟪h.X h.center,vertical n⟫) :=
    (h.smoothX.continuousAt.inner continuousAt_const).tendsto
  rw [h.base] at he
  filter_upwards [he.eventually (lt_mem_nhds hq),h.cut] with z hz hz'
  exact hz' (le_of_lt hz)

end FiniteChart

namespace FiniteSurface

theorem mem (h : FiniteSurface θ Γ K ν) (hq : q ∈ Γ) : q ∈ K :=
  (h.outward _ hq).1

theorem above (h : FiniteSurface θ Γ K ν) (hq : q ∈ Γ) : 0 ≤ ⟪q,vertical n⟫ :=
  h.upper (h.mem hq)

theorem normal_cont (h : FiniteSurface θ Γ K ν) : ContinuousOn ν Γ := by
  intro q hq
  obtain ⟨C⟩ := h.charts q hq
  exact C.normal_cont

theorem interior_critical (h : FiniteSurface θ Γ K ν) (hq : q ∈ Γ)
    (hi : 0 < ⟪q,vertical n⟫) (hm : ∀ y ∈ Γ, ⟪ν q,vertical n⟫ ≤ ⟪ν y,vertical n⟫) :
    ν q = vertical n := by
  obtain ⟨C⟩ := h.charts q hq
  have hl : IsLocalMin (fun z => ⟪C.N z,vertical n⟫) C.center := by
    filter_upwards [C.interior_patch hi] with z hz
    simp only [C.normal,hz.2]
    exact hm _ hz.1
  have ht (a) : ⟪fderiv ℝ C.N C.center a,vertical n⟫ = 0 := by
    rw [← fderiv_inner_fixed (C.smoothN.differentiableAt (by norm_num)),hl.fderiv_eq_zero]
    rfl
  rcases stationary_direction (h.unit _ hq) (vertical_unit n) C.inj_N C.tangentN ht with he|he
  · exact he
  obtain ⟨p,hp,hz⟩ := h.contact
  have hh := (h.outward _ hq).2 _ (h.mem hp)
  change ⟪p,vertical n⟫ = 0 at hz
  rw [he,inner_neg_right,inner_neg_right,neg_le_neg_iff,hz] at hh
  exact (hi.not_ge hh).elim

theorem normal_height (h : FiniteSurface θ Γ K ν) (hq : q ∈ Γ) :
    Real.cos θ ≤ ⟪ν q,vertical n⟫ := by
  obtain ⟨x,hx,hm⟩ := h.compact.exists_isMinOn h.connected.nonempty
    (show ContinuousOn (fun p => ⟪ν p,vertical n⟫) Γ from h.normal_cont.inner continuousOn_const)
  refine le_trans ?_ (hm hq)
  rcases (h.above hx).eq_or_lt with he|he
  · exact (h.angle _ ⟨hx,he.symm⟩).symm.le
  · change Real.cos θ ≤ ⟪ν x,vertical n⟫
    rw [h.interior_critical hx he (fun _ hy => hm hy),real_inner_self_eq_norm_sq,vertical_unit,
      one_pow]
    exact Real.cos_le_one _

theorem inside_above (h : FiniteSurface θ Γ K ν)
    (hq : q ∈ _root_.interior (K : Set (E (n+1)))) : 0 < ⟪q,vertical n⟫ := by
  have hm := interior_subset hq
  refine lt_of_le_of_ne (h.upper hm) ?_
  intro he
  have hn : -vertical n ∈ supportingNormals K q := by
    refine ⟨hm,fun y hy => ?_⟩
    rw [inner_neg_right,inner_neg_right,neg_le_neg_iff,← he]
    exact h.upper hy
  exact (supporting_frontier (by rw [norm_neg,vertical_unit]) hn).2 hq

end FiniteSurface

theorem floor_iff (h : FiniteSurface θ Γ K ν) (hθ : Angle θ) (hq : q ∈ Γ) :
    ⟪q,vertical n⟫ = 0 ↔ ⟪ν q,vertical n⟫ = Real.cos θ := by
  refine ⟨fun he => h.angle _ ⟨hq,he⟩,fun he => ?_⟩
  rcases (h.above hq).eq_or_lt with hh|hh
  · exact hh.symm
  have hc := h.interior_critical hq hh (fun _ hz => he.le.trans (h.normal_height hz))
  rw [hc,real_inner_self_eq_norm_sq,vertical_unit,one_pow] at he
  exact (hθ.upper.ne he.symm).elim

end CapillaryCM.Surface
