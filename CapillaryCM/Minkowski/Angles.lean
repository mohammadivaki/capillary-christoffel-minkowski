import CapillaryCM.Minkowski.Data

/-! # Approximation by smooth balanced data at acute angles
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

variable {T : ℕ → ℝ} {β : ℝ}

theorem radius_cont (hθ : Angle θ) : ContinuousAt radius θ := by
  exact Real.continuous_sqrt.continuousAt.comp
    ((continuousAt_const.sub Real.continuous_cos.continuousAt).div
      (continuousAt_const.add Real.continuous_cos.continuousAt) (by
        change 1 + Real.cos θ ≠ 0
        linarith [hθ.lower]))

theorem acute_sequence (hθ : Nonobtuse θ) :
    ∃ T : ℕ → ℝ, (∀ i, Acute (T i)) ∧ Tendsto T atTop (𝓝 θ) := by
  obtain ⟨W,_,hl,ht⟩ := exists_seq_strictMono_tendsto θ
  obtain ⟨N,hN⟩ := eventually_atTop.mp (ht.eventually (lt_mem_nhds hθ.1))
  exact ⟨fun i => W (i+N),fun i => ⟨hN _ (Nat.le_add_left _ _),
    (hl _).trans_le hθ.2⟩,ht.comp (tendsto_add_atTop_nat N)⟩

def powerRoot (g : E n → ℝ) (x : E n) := g x ^ (1 / (n:ℝ))

theorem ToOrderTwo.root (h : ToOrderTwo U g) (hp : Positive 1 g)
    (hu : ∀ i, Positive 1 (U i)) :
    ToOrderTwo (fun i => powerRoot (U i)) (powerRoot g) := by
  intro p hq Z hz x hx ht
  exact (h hq hz hx ht).comp (l:=fun t : ℝ => t ^ (1 / (n:ℝ)))
    (fun i => contDiffAt_id.rpow_const_of_ne (hu _ _ (hz i)).ne')
    (contDiffAt_id.rpow_const_of_ne (hp _ hx).ne')

structure DataFamily (T : ℕ → ℝ) (U : ℕ → E n → ℝ) (β : ℝ) (D : ℝ≥0) : Prop where
  pos : 0 < β
  acute : ∀ i, Acute (T i)
  angle : ∀ i, β ≤ radius (T i)
  reg : ∀ i, ContDiff ℝ ∞ (U i)
  lower : ∀ i, ∀ x ∈ disk n 1, β ≤ U i x
  balanced : ∀ i, ZeroMoment (fun x => scale (radius (T i) • x) ^ (n+1) * U i x)
  bounded : ∀ i, DiskSpace.JetBound 1 D (U i)
  root : ∀ i, DiskSpace.JetBound 1 D (powerRoot (U i))

theorem DataFamily.positive (h : DataFamily T U β D) (i : ℕ) : Positive 1 (U i) :=
  fun _ hx => h.pos.trans_le (h.lower i _ hx)

theorem ToOrderTwo.subsequence (h : ToOrderTwo U g)
    {p : ℕ → ℕ} (hp : Tendsto p atTop atTop) : ToOrderTwo (U ∘ p) g :=
  fun {_} hq {_} hz {_} hx ht => h (hp.comp hq) hz hx ht

theorem increase (h : DiskSpace.JetBound 1 D g) (hd : D ≤ M) :
    DiskSpace.JetBound 1 M g :=
  ⟨fun _ hx => (h.val _ hx).trans hd,fun _ hx => (h.first _ hx).trans hd,
    fun _ hx => (h.second _ hx).trans hd⟩

def RegularApprox (θ : ℝ) (Φ : E (n+1) → ℝ) (T : ℕ → ℝ) (U : ℕ → E n → ℝ) :=
  Tendsto T atTop (𝓝 θ) ∧ Along (disk n 1) U (data θ Φ) ∧ ∃ β D, DataFamily T U β D

theorem regular_approx (hθ : Nonobtuse θ)
    (hΦ : ContDiffOn ℝ 2 Φ (unitCap n θ)) (hp : ∀ q ∈ unitCap n θ, 0 < Φ q)
    (hb : BalancedOnCap θ Φ) :
    ∃ T U, RegularApprox θ Φ T U := by
  obtain ⟨T,ha,hT⟩ := acute_sequence hθ
  have hr := radius_pos hθ.angle
  have ht := (radius_cont hθ.angle).tendsto.comp hT
  obtain ⟨g,hg,he⟩ := extend_disk (m:=2) zero_lt_one (density_reg hθ.angle hΦ)
  have hz : ZeroMoment g := by
    intro i
    refine Eq.trans ?_ (((zero_iff hθ.angle).mp hb) i)
    exact setIntegral_congr_fun (disk_compact _ _).measurableSet
      fun x hx => by rw [he hx]
  obtain ⟨V,hV⟩ := approximate 1 hg
  let G := removeWeight (radius θ) g
  let U (i : ℕ) := smoothData (radius (T i)) (V i)
  have hU : ToOrderTwo U G := smooth_limit ht hg hV hz
  have h₀ : Positive 1 G := fun x hx => (hp _ ((model_bijective n hθ.angle).mapsTo
      ((scale_mem hr).mpr hx))).trans_eq (remove_data he hx).symm
  have hc : Continuous G := (remove_reg _ (by simp) hg).continuous
  obtain ⟨b,hb',hs⟩ := positive_uniform hc h₀ hU.along
  obtain ⟨N,hN⟩ := eventually_atTop.mp hs
  have h₁ := tendsto_add_atTop_nat N
  obtain ⟨A,hA⟩ := ToOrderTwo.bound (hU.subsequence h₁)
  obtain ⟨B,hB⟩ := ToOrderTwo.bound (ToOrderTwo.root (hU.subsequence h₁) h₀
    (fun i _ hx => hb'.trans_le (hN _ (Nat.le_add_left N i) _ hx)))
  obtain ⟨K,hK⟩ := eventually_atTop.mp
    ((hA.and hB).and ((ht.comp h₁).eventually (lt_mem_nhds (half_lt_self hr))))
  let p := (fun i => i + N) ∘ (fun j => j + K)
  have hq : Tendsto p atTop atTop := h₁.comp (tendsto_add_atTop_nat K)
  have hj (i : ℕ) := hK (i+K) (Nat.le_add_left _ _)
  refine ⟨T ∘ p,U ∘ p,hT.comp hq,?_,min b (radius θ / 2),max A B,lt_min hb' (by positivity),
    fun _ => ha _,fun i => (min_le_right _ _).trans (hj i).2.le,
    fun i => smooth_reg _ (hV.smooth _),fun i _ hx => (min_le_left _ _).trans
      (hN _ (Nat.le_add_left N (i+K)) _ hx),
    fun i => smooth_balanced _ (hV.smooth _).continuous,
    fun i => increase (hj i).1.1 (le_max_left _ _),
    fun i => increase (hj i).1.2 (le_max_right _ _)⟩
  intro q hq' z hz' x hx ht'
  rw [← remove_data he hx]
  exact ((hU.subsequence hq) hq' hz' hx ht').val

end CapillaryCM.Minkowski
