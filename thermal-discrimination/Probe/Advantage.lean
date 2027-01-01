module

public import Probe.Alone

/-! Necessary and sufficient conditions for strict ancilla advantage. -/

@[expose] public section

noncomputable section
namespace Probe

variable {a b c d x y z u v h r s t l m k p q g j A B C D U V : ℝ}

def helps (a b c d g : ℝ) := alone a b c d g < score a b c d g

def penalty (a b c d : ℝ) :=
  (|a| *max 0 (|a|+|b| -(|d|+|c|))+|d| *max 0 (|d|+|c| -(|a|+|b|)))/2

def loss (a b c d : ℝ) := max (a*d) 0 + penalty a b c d

theorem penalty_nonneg (a b c d : ℝ) : 0 ≤ penalty a b c d := by
  unfold penalty
  positivity

theorem loss_nonneg (a b c d : ℝ) : 0 ≤ loss a b c d :=
  add_nonneg (le_max_right _ _) (penalty_nonneg _ _ _ _)

theorem edge_criterion (a b c d g : ℝ) :
    edge a b c d < score a b c d g ↔ loss a b c d < g^2 := by
  rw [edge,score,beats_iff (abs_nonneg _) (abs_nonneg _) (curvature_pos _ _ _)]
  have p := penalty_nonneg a b c d
  have k : 0 < threshold |a| |b| |c| |d| (curvature a d g) ↔
      penalty a b c d < curvature a d g := by
    unfold threshold penalty
    constructor <;> intro w <;> linarith only [w]
  rw [k,curvature,lt_max_iff,or_iff_right (not_lt.mpr p),loss]
  constructor <;> intro w <;> linarith only [w]

theorem strict_each (w : edge a b c d < score a b c d g) (j : b ≠ 0 ∨ c ≠ 0)
    (f : Split x y) : solo a b c d g x y < score a b c d g := by
  have v : g ≠ 0 := by
    have k := (edge_criterion a b c d g).mp w
    intro eq
    rw [eq,zero_pow (by decide : (2:ℕ) ≠ 0)] at k
    exact k.not_ge (loss_nonneg _ _ _ _)
  rcases f.left.eq_or_lt with h|h
  · subst x
    have p : y=1 := by linarith only [f.total]
    rw [p,solo_right]
    exact lt_of_le_of_lt (le_max_right _ _) w
  rcases f.right.eq_or_lt with e|e
  · subst y
    have p : x=1 := by linarith only [f.total]
    rw [p,solo_left]
    exact lt_of_le_of_lt (le_max_left _ _) w
  rw [solo_branches f]
  have p := (settled a b c d g).1 x y f
  rw [assist_corner f,corner] at p
  exact max_lt ((control_trace f _ _ _ _).trans_lt w)
    ((contrast_strict f h e v j _ _).trans_le
      ((add_le_add_right (le_max_right _ _) _).trans p))

theorem help_edge (a b c d g : ℝ) :
    helps a b c d g ↔ edge a b c d < score a b c d g ∧ (b ≠ 0 ∨ c ≠ 0) := by
  constructor
  · intro e
    rw [helps,alone,max_lt_iff] at e
    refine ⟨e.1,?_⟩
    by_contra! w
    have p := e.2
    simp [w.1,w.2] at p
  · rintro ⟨w,j⟩
    obtain ⟨x,y,f,h⟩ := (unassisted a b c d g).2
    rw [helps,← h]
    exact strict_each w j f

theorem help_iff (a b c d g : ℝ) :
    helps a b c d g ↔ loss a b c d < g^2 ∧ (b ≠ 0 ∨ c ≠ 0) := by
  rw [help_edge,edge_criterion]

end Probe
