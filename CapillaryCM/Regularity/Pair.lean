import CapillaryCM.Regularity.Secant

/-! # The equation at two points
-/
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace CapillaryCM.Regularity

open CapillaryLp

variable {n k : ℕ} {R : ℝ} {u v w₀ g f : E n → ℝ} {x y : E n}

open TauCeti Matrix
open scoped NNReal ENNReal Matrix.Norms.Elementwise
variable {B r s t : ℝ} {a b z : E n} {α β : ℝ≥0} {p : ℝ≥0∞}
    {L : DualMat n} {A : Mat n} {F : E n → DualMat n}

open DiskSpace
variable {c d m : E n → ℝ}

def curvature (c d u : E n → ℝ) (x : E n) := c x • Hess u x + d x • (1 : Mat n)

def between (k : ℕ) (c d u : E n → ℝ)  : E n × E n → DualMat n :=
  (fun p : Mat n × Mat n => secant k p.1 p.2) ∘
    (fun p => ((curvature c d u ∘ Prod.snd) p,(curvature c d u ∘ Prod.fst) p))

set_option maxHeartbeats 600000 in
theorem between_cont (hu : C2 R u) (hc : Holds 1 c (disk n R))
    (hd : Holds 1 d (disk n R)) :
    ContinuousOn (between k c d u) (disk n R ×ˢ disk n R) := by
  have hc' : ContinuousOn (fun x => c x • Hess u x) (disk n R) :=
    (hc.cont one_pos).smul hu.Hess_cont
  have hd' : ContinuousOn (fun x => d x • (1:Mat n)) (disk n R) :=
    (hd.cont one_pos).smul continuousOn_const
  have hh : ContinuousOn (curvature c d u) (disk n R) := hc'.add hd'
  have hh₁ : ContinuousOn (curvature c d u ∘ Prod.fst) (disk n R ×ˢ disk n R) :=
    hh.comp continuousOn_fst (fun _ hx => hx.1)
  have hh₂ : ContinuousOn (curvature c d u ∘ Prod.snd) (disk n R ×ˢ disk n R) :=
    hh.comp continuousOn_snd (fun _ hx => hx.2)
  exact (secant_smooth (m:=1) k).continuous.comp_continuousOn (hh₂.prodMk hh₁)

theorem between_eq (hkn : k ≤ n) (c d u : E n → ℝ) (x y : E n) :
    (c y • between k c d u (x,y)) (Hess u y-Hess u x) =
    (md k (curvature c d u y) 1 - md k (curvature c d u x) 1) -
      (c y-c x) * between k c d u (x,y) (Hess u x) -
      (d y-d x) * between k c d u (x,y) 1 := by
  rw [← secant_sub hkn]
  let L := between k c d u (x,y)
  change c y * L (Hess u y-Hess u x) = L (curvature c d u y - curvature c d u x) -
    (c y-c x) * L (Hess u x) - (d y-d x) * L 1
  simp only [curvature,map_add,map_smul,map_sub,smul_eq_mul]
  ring

theorem between_bound (hkn : k ≤ n) (hu : C2 R u)
    (hc : Holds 1 c (disk n R)) (hd : Holds 1 d (disk n R)) (hm : Holds 1 m (disk n R))
    (he : ∀ x ∈ disk n R, md k (curvature c d u x) 1 = m x) :
    ∃ B : ℝ, ∀ x ∈ disk n R, ∀ y ∈ disk n R,
      |(c y • between k c d u (x,y)) (Hess u y - Hess u x)| ≤ B * dist y x := by
  have hl := between_cont (k:=k) hu hc hd
  have hs := (disk_compact n R).prod (disk_compact n R)
  obtain ⟨B,hB⟩ := hs.exists_bound_of_continuousOn
    (hl.clm_apply (hu.Hess_cont.comp continuousOn_fst (fun _ hx => hx.1)))
  obtain ⟨C,hC⟩ := hs.exists_bound_of_continuousOn (hl.clm_apply (continuousOn_const (c:=1)))
  obtain ⟨a,ha⟩ := hc
  obtain ⟨b,hb⟩ := hd
  obtain ⟨l,hL⟩ := hm
  refine ⟨l + a*B + b*C,fun x hx y hy => ?_⟩
  rw [between_eq hkn,he _ hx,he _ hy]
  have h₁ := (holderOnWith_one.mp hL).dist_le_mul _ hy _ hx
  have h₂ := (holderOnWith_one.mp ha).dist_le_mul _ hy _ hx
  have h₃ := (holderOnWith_one.mp hb).dist_le_mul _ hy _ hx
  rw [Real.dist_eq] at h₁ h₂ h₃
  have h₄ := hB (x,y) ⟨hx,hy⟩
  have h₅ := hC (x,y) ⟨hx,hy⟩
  simp only [Function.comp_apply,Real.norm_eq_abs] at h₄ h₅
  refine (abs_sub _ _).trans ((add_le_add_left (abs_sub _ _) _).trans ?_)
  rw [abs_mul,abs_mul]
  refine (add_le_add (add_le_add h₁ (mul_le_mul h₂ h₄ (abs_nonneg _) (by positivity)))
    (mul_le_mul h₃ h₅ (abs_nonneg _) (by positivity))).trans_eq ?_
  ring

theorem regular_pair (hk : 1 ≤ k) (hkn : k ≤ n)
    (hu : ContDiff ℝ 2 u) (hc : Holds 1 c (disk n (2*R))) (hd : Holds 1 d (disk n (2*R)))
    (hm : Holds 1 m (disk n (2*R))) (hpos : ∀ x ∈ disk n R, 0 < c x)
    (hH : ∀ x ∈ disk n R, (curvature c d u x).PosSemidef)
    (hp : ∀ x ∈ disk n R, 0 < md k (curvature c d u x) 1)
    (he : ∀ x ∈ disk n (2*R), md k (curvature c d u x) 1 = m x) :
    PairEstimate R u (fun p => c p.2 • between k c d u p) := by
  have hv : C2 (2*R) u := fun _ _ => hu.contDiffAt
  have hp' : ContinuousOn (c ∘ Prod.snd) (disk n (2*R) ×ˢ disk n (2*R)) :=
    (hc.cont one_pos).comp continuousOn_snd (fun _ hx => hx.2)
  refine ⟨hu,hp'.smul (between_cont hv hc hd),fun x hx => ?_,between_bound hkn hv hc hd hm he⟩
  exact (secant_elliptic hk hkn (hH x hx) (hp x hx)).smul (hpos x hx)

end CapillaryCM.Regularity
