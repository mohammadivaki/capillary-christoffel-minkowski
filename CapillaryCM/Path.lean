import CapillaryCM.Data
import CapillaryLp.Superposition

/-! # The balanced homotopy of Theorem 5.3

The data depend smoothly on the independent variables (t,z,x). We
restrict (t,z) to the compact connected graph of the centers. This
only requires continuity of t ↦ z(t).
-/
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace CapillaryCM

open CapillaryLp

variable {n k : ℕ} {R : ℝ} {u v w₀ g f : E n → ℝ} {x y : E n}


open CapillaryLp.DiskSpace (SmoothNear)
open Center (gap Centered negInvPow)

variable {φ : E n → ℝ} {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ Y] {S : Set Y} {Φ : Y → E n → ℝ}

structure Path (R : ℝ) (k : ℕ) (S : Set Y) (Φ : Y → E n → ℝ) : Prop where
  compact : IsCompact S
  connected : IsPreconnected S
  regular : ∀ t ∈ S, ∀ x ∈ disk n R, SmoothNear (Function.uncurry Φ) (t,x)
  data : ∀ t ∈ S, Data R k (Φ t)

omit [FiniteDimensional ℝ Y] in
theorem Path.family (h : Path R k S Φ) : Family R S Φ :=
  ⟨h.compact,fun _ ht _ hx => (h.regular _ ht _ hx).self_of_nhds.of_le (by simp),
    fun _ ht => (h.data _ ht).pos⟩

def centeredRoot (R : ℝ) (u : E n → ℝ) (p : ℝ × E n) :=
  gap (join R u p.1) p.2

def pathData (R : ℝ) (k : ℕ) (u : E n → ℝ) (p : ℝ × E n) :=
  inversePower k (centeredRoot R u p)

def graphPoint (Z : unitInterval → E n) (t : unitInterval) : ℝ × E n := (t,Z t)

theorem centeredRoot_smooth (R : ℝ) (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (Function.uncurry (centeredRoot R u)) := by
  change ContDiff ℝ ∞ (fun p : (ℝ × E n) × E n =>
    ((1-p.1.1) * model R p.2 + p.1.1 * u p.2) - ⟪p.1.2,p.2⟫)
  have hm := model_smooth (n:=n) R
  exact (((contDiff_const.sub contDiff_fst.fst).mul (hm.comp contDiff_snd)).add
    (contDiff_fst.fst.mul (hu.comp contDiff_snd))).sub (contDiff_fst.snd.inner ℝ contDiff_snd)

theorem pathData_near (k : ℕ) (hu : ContDiff ℝ ∞ u) {p : ℝ × E n}
    (hp : Positive R (centeredRoot R u p)) (hx : x ∈ disk n R) :
    SmoothNear (Function.uncurry (pathData R k u)) (p,x) := by
  have hc := centeredRoot_smooth R hu
  have hl : ∀ᶠ q in 𝓝 (p,x), 0 < Function.uncurry (centeredRoot R u) q :=
    hc.continuous.continuousAt.eventually (lt_mem_nhds (hp _ hx))
  filter_upwards [hl] with q hq
  have hw : ContDiffAt ℝ ∞ (fun z : (ℝ × E n) × E n => w z.2) q :=
    w_smooth.contDiffAt.comp _ contDiffAt_snd
  exact ((hc.contDiffAt.div hw (w_pos q.2).ne').pow k).inv
    (pow_ne_zero _ (div_pos hq (w_pos q.2)).ne')

theorem endpoint_center (R : ℝ) (k : ℕ) (u : E n → ℝ) :
    Centered R factor sphericalDensity (negInvPow k) u 0 ↔
      Positive R u ∧ MomentCondition R (inversePower k u) := by
  rw [centered_inv_iff,show gap u 0 = u by ext; simp [gap]]

theorem model_moment (R : ℝ) (k n : ℕ) :
    MomentCondition R (inversePower k (model (n:=n) R)) := by
  apply moment_even
  intro x hx
  simp [inversePower,support,model_even _ _ _ hx]

structure Homotopy (R : ℝ) (k : ℕ) (φ u : E n → ℝ) (Z : unitInterval → E n) : Prop where
  root_eq : EqOn u (root k φ) (disk n R)
  regular : ContDiff ℝ ∞ u
  continuous : Continuous Z
  start : Z 0 = 0
  finish : Z 1 = 0
  positive : ∀ t, Positive R (centeredRoot R u (graphPoint Z t))
  compatible : ∀ t, Compatible R k (pathData R k u (graphPoint Z t))

variable {Z : unitInterval → E n}

theorem Homotopy.path (h : Homotopy R k φ u Z) :
    Path R k (range (graphPoint Z)) (pathData R k u) := by
  have hc : Continuous (graphPoint Z) := continuous_subtypeVal.prodMk h.continuous
  refine ⟨isCompact_range hc,isPreconnected_range hc,?_,?_⟩
  · rintro _ ⟨t,rfl⟩ _ hx
    exact pathData_near k h.regular (h.positive t) hx
  rintro _ ⟨t,rfl⟩
  exact (h.compatible t).data

theorem Homotopy.first (h : Homotopy R k φ u Z) :
    pathData R k u (graphPoint Z 0) = inversePower k (model R) := by
  have he : centeredRoot R u (graphPoint Z 0) = model R := by
    change gap (join R u 0) (Z 0) = _
    rw [h.start,join_zero]
    ext
    simp [gap]
  rw [pathData,he]

theorem Homotopy.last (h : Homotopy R k φ u Z) (hk : 1 ≤ k) (hp : Positive R φ) :
    EqOn (pathData R k u (graphPoint Z 1)) φ (disk n R) := by
  have he : centeredRoot R u (graphPoint Z 1) = u := by
    change gap (join R u 1) (Z 1) = _
    rw [h.finish,join_one]
    ext
    simp [gap]
  rw [pathData,he]
  refine EqOn.trans ?_ (inverse_root hk hp)
  intro x hx
  rw [inversePower,inversePower,support,support,h.root_eq hx]

end CapillaryCM
