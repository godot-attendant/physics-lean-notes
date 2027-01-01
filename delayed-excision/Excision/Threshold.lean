module

public import Excision.Hit
public import Excision.Normalize

/-! Exact time to reach a relative separation with a bounded instantaneous error. -/

@[expose] public section

noncomputable section
namespace Excision

variable {p : Limits} {R E T d t r s W y : ℝ} {n : ℕ}

variable {k g x a b z : ℝ} {h : ℝ → ℝ} {forward : Prop}


inductive Track (k g E : ℝ) : ℝ → ℝ → ℝ → ℝ → ℝ → Prop
  | leg {H B : ℝ → ℝ} {T : ℝ} :
      TrackLeg k g E H B T → Track k g E (H 0) (B 0) (H T) (B T) T
  | chain {R B x C y D t s : ℝ} :
      Track k g E R B x C t → Track k g E x C y D s → Track k g E R B y D (t+s)

variable {B C : ℝ}

theorem reduce_track (a : 0 < k) (q : Track k g E R B y C T) :
    Passage k g False (E*(R/B)) (E*(y/C)) T := by
  induction q with
  | leg d => exact Passage.leg (to_arc a d)
  | chain _ _ l m => exact Passage.chain l m

theorem constant_track (e : 0 < E) (q : Passage k g True R y T) : Track k g E R E y E T := by
  induction q with
  | leg d => exact Track.leg (stationary_leg e d)
  | chain _ _ l m => exact Track.chain l m

def hitSet (k g E R z : ℝ) :=
  {T | ∃ y C, Track k g E R E y C T ∧ z ≤ E*(y/C)}

theorem threshold_optimal (a : 0 < k) (b : 0 < g) (e : 0 < E) (r : 0 < R) (l : R ≤ z) :
    IsLeast (hitSet k g E R z) (firstHit k g R z) := by
  refine ⟨⟨z,E,constant_track e (sharp_hit a b r l),?_⟩,?_⟩
  · rw [mul_div_cancel₀ _ e.ne']
  rintro T ⟨y,C,q,v⟩
  have h := reduce_track a q
  rw [mul_div_cancel₀ _ e.ne'] at h
  have u : R ≤ switchAt k g R z := le_min l (le_max_left _ _)
  have w : switchAt k g R z ≤ z := min_le_left _ _
  have j := crossing_bound a b h u (w.trans v)
  exact le_trans (add_le_add le_rfl (div_le_div_of_nonneg_right
    (sub_le_sub_right v _) b.le)) j

theorem ratio_target (e : 0 < E) (c : 0 < C) (r : 0 < y) (u : 0 < a) :
    E/a ≤ E*(y/C) ↔ C/y ≤ a := by
  rw [← mul_one_div, mul_le_mul_iff_right₀ e,div_le_div_iff₀ u c,div_le_iff₀ r]
  rw [one_mul,mul_comm y]

end Excision
