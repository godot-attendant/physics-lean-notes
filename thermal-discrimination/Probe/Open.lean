module

public import Probe.Three
public import Mathlib.Tactic.FunProp

/-! All strictly advantageous priors form an open set. -/

@[expose] public section

noncomputable section
namespace Probe

variable {a b c d x y z u v h r s t l m k p q g j A B C D U V : ℝ}

variable {P Q : Process}

theorem margin_continuous (P Q : Process) : Continuous (margin P Q) := by
  unfold margin loss penalty aa bb cc dd zz lin
  fun_prop

theorem win_open (P Q : Process) : IsOpen {r | Win P Q r} := by
  have p : Continuous (bb P Q) := by unfold bb lin;fun_prop
  have q : Continuous (cc P Q) := by unfold cc lin;fun_prop
  have eq : {r | Win P Q r} =
      {r | 0 < margin P Q r} ∩ ({r | bb P Q r ≠ 0} ∪ {r | cc P Q r ≠ 0}) := by
    ext
    simp only [Set.mem_ofPred_eq,win_test,quiet,not_and_or,Set.mem_inter_iff,Set.mem_union,ne_eq]
  rw [eq]
  exact (isOpen_lt continuous_const (margin_continuous P Q)).inter
    ((isOpen_ne_fun p continuous_const).union (isOpen_ne_fun q continuous_const))

theorem localized (e : Law P) (f : Law Q) (k : Unit r) (w : Win P Q r) : 0 < r ∧ r < 1 := by
  have g := (win_edge P Q r).mp w
  have t : |bias r| < bayes P Q r := by
    rw [edge_lines e f k] at g
    exact lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) g.1
  constructor
  · exact k.1.lt_of_ne (by rintro rfl;norm_num [bias,extreme_zero f] at t)
  · exact k.2.lt_of_ne (by rintro rfl;norm_num [bias,extreme_one e] at t)

end Probe
