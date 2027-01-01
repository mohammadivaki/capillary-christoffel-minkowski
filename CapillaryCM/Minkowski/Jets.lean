import CapillaryCM.Minkowski.Approximation

/-! # Convergence through order two in the fixed chart

The second derivative formula is the chain rule in CapillaryLp.Composition,
with an arbitrary intermediate normed space.
-/
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace CapillaryCM.Minkowski

open CapillaryLp

variable {n k : ℕ} {R : ℝ} {u v w₀ g f : E n → ℝ} {x y : E n}


open CapillaryLp.Wide CapillaryCM.Round
open scoped Matrix.Norms.Elementwise NNReal

variable {θ : ℝ} {Γ Λ : Set (E (n+1))} {K : Solid (n+1)}
    {ν : E (n+1) → E (n+1)} {Φ σ : E (n+1) → ℝ} {φ : E n → ℝ}
    {q : E (n+1)} {z : E n}

variable {a b c d : E n} {Y Z : E n → E (n+1)} {r A B : ℝ}

variable {U V : ℕ → E n → ℝ} {M D : ℝ≥0}

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {F : ℕ → E n → X} {G : ℕ → E n → Y} {f₀ : E n → X} {g₀ : E n → Y}
    {Z : ℕ → E n}


theorem diff₁ {l : X → Y} {t : X} (hl : ContDiffAt ℝ 2 l t) : DifferentiableAt ℝ l t :=
  hl.differentiableAt (by norm_num)

theorem diff₂ {l : X → Y} {t : X} (hl : ContDiffAt ℝ 2 l t) :
    DifferentiableAt ℝ (fderiv ℝ l) t :=
  (hl.fderiv_right (m:=1) (by norm_num)).differentiableAt one_ne_zero

theorem second_chain {u : X → ℝ} {ψ : E n → X} (hu : ContDiffAt ℝ 2 u (ψ x)) (hψ : ContDiffAt ℝ 2 ψ x)
    (a b : E n) :
    D2 (u ∘ ψ) x a b =
    fderiv ℝ (fderiv ℝ u) (ψ x) (fderiv ℝ ψ x a) (fderiv ℝ ψ x b) +
      fderiv ℝ u (ψ x) (D2V ψ x a b) := by
  let L : (E n →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ b
  have he : (fun y => L (fderiv ℝ (u ∘ ψ) y)) =ᶠ[𝓝 x]
      fun y => (fderiv ℝ u ∘ ψ) y (fderiv ℝ ψ y b) := by
    filter_upwards [hψ.eventually (by simp),
      hψ.continuousAt.eventually (hu.eventually (by simp))] with y hp hf
    rw [fderiv_comp _ (diff₁ hf) (cd2_diff hp)]
    rfl
  have hd := D_linear L (cd2_diffD (hu.comp x hψ)) a
  rw [he.fderiv_eq,fderiv_clm_apply ((diff₂ hu).comp x (cd2_diff hψ))
    ((cd2_diffD hψ).clm_apply (differentiableAt_const b)),fderiv_comp _ (diff₂ hu) (cd2_diff hψ),
    fderiv_clm_apply (cd2_diffD hψ) (differentiableAt_const b)] at hd
  simp [L,D2,D2V,add_comm] at hd ⊢
  exact hd.symm


structure AtPoint (Z : ℕ → E n) (x : E n) (F : ℕ → E n → X) (f₀ : E n → X) : Prop where
  reg : ∀ i, ContDiffAt ℝ 2 (F i) (Z i)
  lim : ContDiffAt ℝ 2 f₀ x
  val : Tendsto (fun i => F i (Z i)) atTop (𝓝 (f₀ x))
  first : ∀ {P : ℕ → E n} {a : E n}, Tendsto P atTop (𝓝 a) →
    Tendsto (fun i => fderiv ℝ (F i) (Z i) (P i)) atTop (𝓝 (fderiv ℝ f₀ x a))
  second : ∀ {P Q : ℕ → E n} {a b : E n},
    Tendsto P atTop (𝓝 a) → Tendsto Q atTop (𝓝 b) →
    Tendsto (fun i => D2V (F i) (Z i) (P i) (Q i)) atTop (𝓝 (D2V f₀ x a b))

theorem AtPoint.id (h : Tendsto Z atTop (𝓝 x)) :
    AtPoint Z x (fun _ => _root_.id) _root_.id := by
  refine ⟨fun _ => contDiffAt_id,contDiffAt_id,h,?_,?_⟩
  · intro _ _ hp
    simpa using hp
  intro _ _ _ _ _ _
  have he : fderiv ℝ (_root_.id : E n → E n) = fun _ => ContinuousLinearMap.id ℝ (E n) :=
    funext fun _ => fderiv_id
  simp [D2V,he]

theorem AtPoint.const {y : X} {p : ℕ → X} (hp : Tendsto p atTop (𝓝 y)) :
    AtPoint Z x (fun i _ => p i) (fun _ => y) := by
  refine ⟨fun _ => contDiffAt_const,contDiffAt_const,hp,?_,?_⟩
  · intro _ _ _
    simp
  intro _ _ _ _ _ _
  simp [D2V]

theorem D2V_prod (hf : ContDiffAt ℝ 2 f₀ x) (hg : ContDiffAt ℝ 2 g₀ x) (a b : E n) :
    D2V (fun z => (f₀ z,g₀ z)) x a b = (D2V f₀ x a b,D2V g₀ x a b) := by
  have hp := hf.prodMk hg
  exact Prod.ext (CapillaryLp.D2_linear (ContinuousLinearMap.fst ℝ X Y) hp a b).symm
    (CapillaryLp.D2_linear (ContinuousLinearMap.snd ℝ X Y) hp a b).symm

theorem AtPoint.prod (h : AtPoint Z x F f₀) (h' : AtPoint Z x G g₀) :
    AtPoint Z x (fun i z => (F i z,G i z)) (fun z => (f₀ z,g₀ z)) := by
  refine ⟨fun i => (h.reg i).prodMk (h'.reg i),h.lim.prodMk h'.lim,
    h.val.prodMk_nhds h'.val,?_,?_⟩
  · intro P a hp
    have hh (i : ℕ) := ((cd2_diff (h.reg i)).hasFDerivAt.prodMk
      (cd2_diff (h'.reg i)).hasFDerivAt).fderiv
    have hh₀ := ((cd2_diff h.lim).hasFDerivAt.prodMk (cd2_diff h'.lim).hasFDerivAt).fderiv
    simp_rw [hh,hh₀]
    exact (h.first hp).prodMk_nhds (h'.first hp)
  intro P Q a b hp hq
  simp_rw [fun i => D2V_prod (h.reg i) (h'.reg i),D2V_prod h.lim h'.lim]
  exact (h.second hp hq).prodMk_nhds (h'.second hp hq)

theorem apply_limit {u : ℕ → X →L[ℝ] Y} {u₀ : X →L[ℝ] Y}
    {v : ℕ → X} {v₀ : X} (hu : Tendsto u atTop (𝓝 u₀)) (hv : Tendsto v atTop (𝓝 v₀)) :
    Tendsto (fun i => u i (v i)) atTop (𝓝 (u₀ v₀)) :=
  ((show Continuous (fun p : (X →L[ℝ] Y) × X => p.1 p.2) by fun_prop).tendsto _).comp
    (hu.prodMk_nhds hv)

theorem AtPoint.comp (h : AtPoint Z x F f₀) {l : X → ℝ}
    (hl : ∀ i, ContDiffAt ℝ 2 l (F i (Z i))) (hl₀ : ContDiffAt ℝ 2 l (f₀ x)) :
    AtPoint Z x (fun i => l ∘ F i) (l ∘ f₀) := by
  have h₁ := (diff₂ hl₀).continuousAt.tendsto.comp h.val
  have h₂ := (hl₀.fderiv_right (m:=1) (by norm_num)).continuousAt_fderiv
    (by norm_num) |>.tendsto.comp h.val
  refine ⟨fun i => (hl i).comp _ (h.reg i),hl₀.comp _ h.lim,
    hl₀.continuousAt.tendsto.comp h.val,?_,?_⟩
  · intro P a hp
    simp_rw [fun i => fderiv_comp _ (diff₁ (hl i)) (cd2_diff (h.reg i)),
      fderiv_comp _ (diff₁ hl₀) (cd2_diff h.lim),ContinuousLinearMap.comp_apply]
    exact apply_limit h₁ (h.first hp)
  intro P Q a b hp hq
  change Tendsto (fun i => D2 (l ∘ F i) (Z i) (P i) (Q i)) _ (𝓝 (D2 (l ∘ f₀) x a b))
  simp_rw [fun i => second_chain (hl i) (h.reg i),second_chain hl₀ h.lim]
  exact (apply_limit (apply_limit h₂ (h.first hp)) (h.first hq)).add
    (apply_limit h₁ (h.second hp hq))

end CapillaryCM.Minkowski
