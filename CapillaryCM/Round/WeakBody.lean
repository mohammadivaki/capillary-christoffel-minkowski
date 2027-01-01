import CapillaryCM.Round.Limit

/-! # Theorem 4.4. The body and the unique center of a weakly convex support -/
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

variable {p d : E (n+1)} {t M δ : ℝ}

variable {ψ : ℝ → ℝ}

structure WeakSupport (θ : ℝ) (σ : E (n+1) → ℝ) : Prop extends CapillaryFunction θ σ where
  third : ContDiffOn ℝ 3 σ (unitCap n θ)
  positive : ∀ q ∈ unitCap n θ, 0 < σ q
  convex : ∀ q ∈ unitCap n θ, ∀ b : E n, 0 ≤ tensor θ σ q b b

theorem WeakSupport.approximate (hn : 0 < n) (hθ : Nonobtuse θ) (hσ : WeakSupport θ σ) :
    ∃ v u : E n → ℝ, Represents θ (weight θ) v ∧ Represents θ σ u ∧
      Continuous u ∧ Approximation (radius θ) v u := by
  obtain ⟨v,hv,hv',hp,hr,hs⟩ := standard_model hn hθ.angle
  obtain ⟨u,hu,he⟩ := Represents.extend (m:=3) hθ.angle hσ.third
  have hc : C2 (radius θ) u := fun _ _ => hu.contDiffAt.of_le (by norm_num)
  have hm := (model_bijective n hθ.angle).mapsTo
  refine ⟨v,u,hv',he,hu.continuous,hn,hu,?_,he.robin hθ.angle hc hσ.toCapillaryFunction,?_,
    hv.of_le (by simp),hp,hr,hs⟩
  · intro x hx
    have hh := hσ.positive _ (hm hx)
    rw [he.eq hx] at hh
    exact pos_of_mul_pos_right hh (scale_pos x).le
  intro x hx b
  have hh := hσ.convex _ (hm hx) b
  rw [he.tensor_eq hθ.angle hc hx] at hh
  exact nonneg_of_mul_nonneg_right hh (scale_pos x)

/-- Both Hausdorff limits and the support functions before and after the
passage to the limit. For t < 1 we construct a C³ strictly convex capillary
hypersurface with the prescribed interpolated support. -/
theorem weak_support_limits (hn : 0 < n) (hθ : Nonobtuse θ) (hσ : WeakSupport θ σ) :
    ∃ (A : ℝ → Solid (n+1)) (B : ℝ → Solid n),
      Tendsto A (𝓝[<] 1) (𝓝 (A 1)) ∧ Tendsto B (𝓝[<] 1) (𝓝 (B 1)) ∧
      ∀ t ∈ Icc (0:ℝ) 1,
        (B t : Set (E n)) = sectionBase (A t) ∧
        (∀ q ∈ unitCap n θ, (A t).innerSupportFun (translate θ q) =
          (1-t) * weight θ q + t * σ q) ∧
        (∀ a : E n, ‖a‖ = 1 → (B t).innerSupportFun a =
          (A t).innerSupportFun (ambient n (Real.sin θ • a,Real.cos θ)) / Real.sin θ) ∧
        (t < 1 → ∃ Γ ν, Surface.FiniteSurface θ Γ (A t) ν ∧
          (∀ q ∈ Γ, ∃ C : Surface.FiniteChart Γ ν q, ContDiffAt ℝ 3 C.X C.center) ∧
          ∀ q ∈ unitCap n θ, capSupport θ Γ ν q = (1-t) * weight θ q + t * σ q) := by
  obtain ⟨v,u,hv,he,_,h⟩ := hσ.approximate hn hθ
  have hh : blend v u 1 = u := by simp [blend]
  refine ⟨fun t => body θ (blend v u t),fun t => weakBase (radius θ) (blend v u t),
    by simpa only [hh] using (h.hausdorff hθ).1,
    by simpa only [hh] using (h.hausdorff hθ).2,fun t ht => ?_⟩
  have hr := radius_pos hθ.angle
  rcases ht.2.eq_or_lt with rfl|ht'
  · simp only [hh,sub_self,zero_mul,one_mul,zero_add,lt_self_iff_false,false_implies,and_true]
    exact ⟨(weakBase_set hr h.reg h.pos).trans (section_eq hθ h.reg h.pos).symm,
      fun _ hq => h.on_cap hθ he hq,fun _ ha => h.base_limit hθ ha⟩
  have ht'' : t ∈ Ico (0:ℝ) 1 := ⟨ht.1,ht'⟩
  have hs := h.supported hθ ht''
  obtain ⟨Γ,ν,hΓ,hc,_,hz⟩ := h.hypersurface hθ ht''
  refine ⟨(weakBase_set hr (h.regular t) (h.positive ht'')).trans (hs.base_eq hn hθ).symm,
    fun _ hq => h.strict_on_cap hθ he hv ht'' hq,
    fun _ ha => hs.base_support hθ (h.regular t) (h.positive ht'') ha,
    fun _ => ⟨Γ,ν,hΓ,hc,fun q hq => ?_⟩⟩
  obtain ⟨x,hx,rfl⟩ := (model_bijective n hθ.angle).surjOn hq
  rw [hz.eq hx,hv.eq hx,he.eq hx,blend,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,
    smul_eq_mul,smul_eq_mul]
  ring

theorem WeakSupport.realize (hn : 0 < n) (hθ : Nonobtuse θ) (hσ : WeakSupport θ σ)
    (hj : Center.Admissible ψ) :
    ∃ K : Solid (n+1), (K : Set (E (n+1))) ⊆ upperHalf n ∧
      (interior (K : Set (E (n+1)))).Nonempty ∧ (0:E n) ∈ interior (sectionBase K) ∧
      (∀ q ∈ unitCap n θ, K.innerSupportFun (translate θ q) = σ q) ∧
      (∃! z, IsCenter θ (deriv ψ) σ K z) ∧
      ∀ z ∈ interior (sectionBase K), ∀ q ∈ unitCap n θ, 0 < shifted σ z q := by
  obtain ⟨v,u,_,he,hc,h⟩ := hσ.approximate hn hθ
  have ha := h.center_support hθ hc
  have hb := section_eq hθ h.reg h.pos
  have hz : ∀ z, z ∈ interior (sectionBase (body θ u)) ↔ Center.Inside (radius θ) u z := by
    intro z
    rw [hb,Center.inside_iff hc (h.pos _ (zero_mem_disk n (radius_pos hθ.angle).le))]
  refine ⟨body θ u,fun _ hp => ((mem_body hθ h.reg h.pos).mp hp).1,
    body_has_interior hθ h.reg h.pos,h.base_interior hθ,fun _ hq => h.on_cap hθ he hq,
    unique_center hθ he hb ha hj,fun _ hy _ hq => he.positive hθ.angle ((hz _).mp hy) hq⟩

theorem Internal.weak_body (hn : 0 < n) (hθ : Nonobtuse θ)
    (hc : ContDiffOn ℝ 3 σ (unitCap n θ))
    (hr : ∀ q ∈ unitCap n θ ∩ ground n, conormal θ σ q = Real.cot θ * σ q)
    (hp : ∀ q ∈ unitCap n θ, 0 < σ q)
    (ht : ∀ q ∈ unitCap n θ, ∀ b : E n, 0 ≤ tensor θ σ q b b)
    (hψ : Center.Admissible ψ) :
    ∃ K : Solid (n+1), (K : Set (E (n+1))) ⊆ upperHalf n ∧
      (interior (K : Set (E (n+1)))).Nonempty ∧ (interior (sectionBase K)).Nonempty ∧
      (∀ q ∈ unitCap n θ, K.innerSupportFun (translate θ q) = σ q) ∧
      (∃! z, IsCenter θ (deriv ψ) σ K z) ∧
      ∀ z, IsCenter θ (deriv ψ) σ K z → ∀ q ∈ unitCap n θ, 0 < shifted σ z q := by
  have hσ : WeakSupport θ σ := ⟨⟨hc.of_le (by norm_num),hr⟩,hc,hp,ht⟩
  obtain ⟨K,hu,hi,hb,hs,hz,hh⟩ := hσ.realize hn hθ hψ
  exact ⟨K,hu,hi,⟨_,hb⟩,hs,hz,fun z h => hh z h.1⟩

/-- Theorem 4.4 for a smooth capillary function and an acute contact angle. -/
theorem theorem_4_4 (hn : 0 < n) (hθ : Acute θ)
    (hc : ContDiffOn ℝ ∞ σ (unitCap n θ))
    (hr : ∀ q ∈ unitCap n θ ∩ ground n, conormal θ σ q = Real.cot θ * σ q)
    (hp : ∀ q ∈ unitCap n θ, 0 < σ q)
    (ht : ∀ q ∈ unitCap n θ, ∀ b : E n, 0 ≤ tensor θ σ q b b)
    (hψ : Center.Admissible ψ) :
    ∃ K : Solid (n+1), (K : Set (E (n+1))) ⊆ upperHalf n ∧
      (interior (K : Set (E (n+1)))).Nonempty ∧ (interior (sectionBase K)).Nonempty ∧
      (∀ q ∈ unitCap n θ, K.innerSupportFun (translate θ q) = σ q) ∧
      (∃! z, IsCenter θ (deriv ψ) σ K z) ∧
      ∀ z, IsCenter θ (deriv ψ) σ K z → ∀ q ∈ unitCap n θ, 0 < shifted σ z q :=
  Internal.weak_body hn ⟨hθ.1,hθ.2.le⟩ (hc.of_le (by simp)) hr hp ht hψ

end CapillaryCM.Round
