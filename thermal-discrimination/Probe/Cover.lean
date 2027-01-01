module

public import Probe.Contacts

/-! Covering all internal gaps by two intervals, including proportional population changes. -/

@[expose] public section

noncomputable section
namespace Probe

variable {a b c d x y z u v h r s t l m k p q g j A B C D U V : ℝ}

variable {P Q : Process}

def leftLine (P Q : Process) := strategy P.up Q.up
def rightLine (P Q : Process) := strategy P.down Q.down

theorem edge_rows (P Q : Process) (r : ℝ) :
    endpoints P Q r = max (row P.up Q.up r) (row P.down Q.down r) := by
  simp only [endpoints,edge,aa,bb,cc,dd,row,lin_complement]

theorem edge_lines (e : Law P) (f : Law Q) (w : Unit r) :
    endpoints P Q r = max (max |bias r| (leftLine P Q r)) (max |bias r| (rightLine P Q r)) := by
  rw [edge_rows,domination e.1 f.1 w,domination e.2.1 f.2.1 w]
  rfl

def Blocks (P Q : Process) (F : ℝ → Prop) :=
  Interval F ∧ ∀ r, Unit r → F r → ¬ Win P Q r

def Cover (P Q : Process) :=
  ∃ F G : ℝ → Prop, Blocks P Q F ∧ Blocks P Q G ∧
    ∀ r, Unit r → |bias r| < bayes P Q r → ¬ Win P Q r → F r ∨ G r

theorem row_block (e : Law P) (f : Law Q) :
    Blocks P Q (meet P Q (leftLine P Q)) ∧ Blocks P Q (meet P Q (rightLine P Q)) := by
  constructor
  · refine ⟨meet_interval _ _ (strategy_straight _ _),?_⟩
    intro r w h k
    have p := ((win_edge P Q r).mp k).1
    rw [edge_lines e f w] at p
    exact (max_lt_iff.mp (max_lt_iff.mp p).1).2.not_ge h
  · refine ⟨meet_interval _ _ (strategy_straight _ _),?_⟩
    intro r w h k
    have p := ((win_edge P Q r).mp k).1
    rw [edge_lines e f w] at p
    exact (max_lt_iff.mp (max_lt_iff.mp p).2).2.not_ge h

theorem quiet_block (P Q : Process) : Blocks P Q (quiet P Q) :=
  ⟨quiet_interval _ _,fun _ _ w p => ((win_edge _ _ _).mp p).2 w⟩

theorem classify (w : ¬ Win P Q r) (e : ¬ quiet P Q r) :
    bayes P Q r ≤ endpoints P Q r :=
  le_of_not_gt (fun p => w ((win_edge P Q r).mpr ⟨p,e⟩))

theorem two_blocks (e : Law P) (f : Law Q) : Cover P Q := by
  obtain ⟨a,b⟩ := row_block e f
  by_cases n : ∃ z, quiet P Q z
  · obtain ⟨z,j,k⟩ := n
    rcases le_total (P.down+Q.down) (P.up+Q.up) with d|d
    · refine ⟨_,_,quiet_block P Q,a,?_⟩
      intro r u p v
      by_cases t : quiet P Q r
      · exact Or.inl t
      have g := classify v t
      have w := dominant_row (add_nonneg e.2.1.1 f.2.1.1) d k j r
      rw [edge_rows,max_eq_left w,domination e.1 f.1 u,le_max_iff] at g
      exact Or.inr (g.resolve_left p.not_ge)
    · refine ⟨_,_,quiet_block P Q,b,?_⟩
      intro r u p v
      by_cases t : quiet P Q r
      · exact Or.inl t
      have g := classify v t
      have w := dominant_row (add_nonneg e.1.1 f.1.1) d j k r
      rw [edge_rows,max_eq_right w,domination e.2.1 f.2.1 u,le_max_iff] at g
      exact Or.inr (g.resolve_left p.not_ge)
  · refine ⟨_,_,a,b,?_⟩
    intro r u p v
    have g := classify v (fun z => n ⟨r,z⟩)
    rw [edge_lines e f u,le_max_iff,le_max_iff,le_max_iff] at g
    exact g.imp (fun h => h.resolve_left p.not_ge) (fun h => h.resolve_left p.not_ge)

end Probe
