module

public import Probe.Channel
public import Probe.Advantage
public import Probe.Single

/-! Operational quantities for a phase-covariant pair at each prior. -/

@[expose] public section

noncomputable section
namespace Probe

variable {a b c d x y z u v h r s t l m k p q g j A B C D U V : ℝ}

variable {P Q : Process}

def endpoints (P Q : Process) (r : ℝ) :=
  edge (aa P Q r) (bb P Q r) (cc P Q r) (dd P Q r)
def bare (P Q : Process) (r : ℝ) :=
  alone (aa P Q r) (bb P Q r) (cc P Q r) (dd P Q r) ‖zz P Q r‖
def Win (P Q : Process) (r : ℝ) := bare P Q r < bayes P Q r
def quiet (P Q : Process) (r : ℝ) := bb P Q r = 0 ∧ cc P Q r = 0
def margin (P Q : Process) (r : ℝ) :=
  ‖zz P Q r‖^2-loss (aa P Q r) (bb P Q r) (cc P Q r) (dd P Q r)

theorem operational (P Q : Process) (r : ℝ) :
    SDP (aa P Q r) (bb P Q r) (cc P Q r) (dd P Q r) (zz P Q r) (bayes P Q r) ∧
    Single (aa P Q r) (bb P Q r) (cc P Q r) (dd P Q r) (zz P Q r) (bare P Q r) :=
  ⟨full_sdp _ _ _ _ _,single_exact _ _ _ _ _⟩

theorem win_edge (P Q : Process) (r : ℝ) :
    Win P Q r ↔ endpoints P Q r < bayes P Q r ∧ ¬ quiet P Q r := by
  change helps (aa P Q r) (bb P Q r) (cc P Q r) (dd P Q r) ‖zz P Q r‖ ↔ _
  rw [help_edge,quiet,not_and_or]
  rfl

theorem win_test (P Q : Process) (r : ℝ) : Win P Q r ↔ 0 < margin P Q r ∧ ¬ quiet P Q r := by
  rw [win_edge,margin,sub_pos]
  exact and_congr (edge_criterion _ _ _ _ _) Iff.rfl

theorem endpoints_bound (P Q : Process) (r : ℝ) : endpoints P Q r ≤ bayes P Q r :=
  edge_le _ _ _ _ _

theorem flat (P Q : Process) (r : ℝ)
    (k : ‖zz P Q r‖^2 ≤ aa P Q r*dd P Q r) : bayes P Q r = endpoints P Q r := by
  apply le_antisymm _ (endpoints_bound _ _ _)
  apply le_of_not_gt
  intro v
  have w := (edge_criterion _ _ _ _ _).mp v
  exact w.not_ge (k.trans ((le_max_left _ _).trans
    (le_add_of_nonneg_right (penalty_nonneg _ _ _ _))))

theorem extreme_zero (e : Law Q) (P : Process) : bayes P Q 0 = 1 := by
  have h : ‖zz P Q 0‖^2 ≤ aa P Q 0*dd P Q 0 := by
    simp [zz,aa,dd,lin]
    linarith only [e.2.2]
  have f (x : ℝ) (t : x ∈ Set.Icc (0:ℝ) 1) : |x-1|+x=1 := by
    rw [abs_of_nonpos (sub_nonpos.mpr t.2)]
    ring
  rw [flat _ _ _ h]
  simp [endpoints,edge,aa,bb,cc,dd,lin,abs_of_nonneg e.1.1,abs_of_nonneg e.2.1.1,
    f _ e.1,f _ e.2.1]

theorem extreme_one (e : Law P) (Q : Process) : bayes P Q 1 = 1 := by
  have h : ‖zz P Q 1‖^2 ≤ aa P Q 1*dd P Q 1 := by
    simpa [zz,aa,dd,lin] using e.2.2
  have p := sub_nonneg.mpr e.1.2
  have q := sub_nonneg.mpr e.2.1.2
  rw [flat _ _ _ h]
  simp [endpoints,edge,aa,bb,cc,dd,lin,abs_of_nonneg p,abs_of_nonneg q,
    abs_of_nonneg e.1.1,abs_of_nonneg e.2.1.1]

end Probe
