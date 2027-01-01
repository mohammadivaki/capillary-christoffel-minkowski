import CapillaryCM.Center.Sign

/-! # The integral functional and feasible variations -/
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace CapillaryCM.Center

open CapillaryLp

variable {n : ℕ} {R δ ε : ℝ} {h f a J : E n → ℝ} {x y z b : E n} {j : ℝ → ℝ}


def primitive (j : ℝ → ℝ) (r : ℝ) := ∫ t in (1:ℝ)..r, j t

theorem cont_primitive (hj : Continuous j) : Continuous (primitive j) :=
  intervalIntegral.continuous_primitive (fun _ _ => hj.intervalIntegrable _ _) _

def energy (R : ℝ) (a J : E n → ℝ) (j : ℝ → ℝ) (h : E n → ℝ) (y : E n) :=
  ∫ x in disk n R, primitive j (value a h y x) * J x

theorem cont_energy (R : ℝ) (ha : Weight a) (hJ : Weight J) (hj : Continuous j)
    (hc : Continuous h) : Continuous (energy R a J j h) :=
  continuous_parametric_integral_of_continuous
    (f:=fun y x => primitive j (value a h y x) * J x)
    (((cont_primitive hj).comp (cont_value ha hc)).mul (hJ.cont.comp continuous_snd))
    (disk_compact n R)

def Safe (R δ : ℝ) (a h : E n → ℝ) (b y : E n) : Prop :=
  ∀ x ∈ disk n R, ⟪b,x⟫ ≤ 0 → δ < value a h y x

theorem Safe.near (ha : Weight a) (hc : Continuous h) (hs : Safe R δ a h b y) :
    ∀ᶠ z in 𝓝 y, Safe R δ a h b z := by
  have hK : IsCompact (disk n R ∩ {x | ⟪b,x⟫ ≤ 0}) :=
    (disk_compact n R).inter_right (isClosed_le (continuous_const.inner continuous_id)
      continuous_const)
  have hl : ∀ᶠ z in 𝓝 y, ∀ x ∈ disk n R ∩ {x | ⟪b,x⟫ ≤ 0}, δ < value a h z x :=
    hK.eventually_forall_of_forall_eventually (fun x hx =>
      (cont_value ha hc).continuousAt.eventually (lt_mem_nhds (hs x hx.1 hx.2)))
  exact hl.mono fun z hz x hx hx' => hz x ⟨hx,hx'⟩

end CapillaryCM.Center
