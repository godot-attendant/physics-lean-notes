module

public import Probe.Record
public import Probe.Match

/-! A complete separation test against separable probes with a prescribed mean population. -/

@[expose] public section

noncomputable section
namespace Probe

variable {a b c d x y z u v h r s t l m k p q g j A B C D U V : ℝ}

variable {P Q : Process}

theorem premium_iff (h : Frame a b c d g) (p : Split x y) :
    Premium a b c d g x y ↔
    0 < x ∧ 0 < y ∧ 0 < curvature a d g ∧ (b ≠ 0 ∨ c ≠ 0) := by
  constructor
  · intro w
    by_contra e
    exact match_blocks (classical_match p e) w
  · rintro ⟨i,j,u,v⟩
    exact ⟨_,bonus_pos u v i j,fun _ f => flag_gap h u p i j f⟩

def gainAt (P Q : Process) (r x y : ℝ) :=
  Premium (aa P Q r) (bb P Q r) (cc P Q r) (dd P Q r) ‖zz P Q r‖ x y

def cut (P Q : Process) (r : ℝ) := ‖zz P Q r‖^2-aa P Q r*dd P Q r

def activeAt (P Q : Process) (r : ℝ) :=
  0 < cut P Q r ∧ zz P Q r ≠ 0 ∧ ¬ quiet P Q r

theorem population_iff (e : Law P) (f : Law Q) (v : Unit r) (p : Split x y) :
    gainAt P Q r x y ↔ 0 < x ∧ 0 < y ∧ activeAt P Q r := by
  rw [gainAt,premium_iff (experiment_frame e f v) p,curvature,lt_max_iff,
    or_iff_right (lt_irrefl _),sub_pos,max_lt_iff,activeAt,cut,sub_pos,
    sq_pos_iff,norm_ne_zero_iff,quiet,not_and_or,and_assoc]

theorem costs_only (e : Law P) (f : Law Q) (v : Unit r) (w : Win P Q r)
    (p : Split x y) (i : 0 < x) (j : 0 < y) : gainAt P Q r x y := by
  rw [population_iff e f v p]
  have k := (win_test _ _ _).mp w
  have t := lt_of_le_of_lt (le_add_of_nonneg_right (penalty_nonneg _ _ _ _)) (sub_pos.mp k.1)
  obtain ⟨l,m⟩ := max_lt_iff.mp t
  exact ⟨i,j,sub_pos.mpr l,norm_ne_zero_iff.mp (sq_pos_iff.mp m),k.2⟩

end Probe
