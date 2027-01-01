module

public import Probe.Open
public import Probe.Drift
public import Probe.Bands

/-! A finite robustness certificate under complex coherence and population errors. -/

@[expose] public section

noncomputable section
namespace Probe

variable {a b c d x y z u v h r s t l m k p q g j A B C D U V : ℝ}

variable {P Q : Process} {e : ℝ}

theorem win_persists (p : Close e P hot) (q : Close e Q cold) (u : Unit r)
    (h : 7*e < margin hot cold r) (t : e < |br r|) : Win P Q r := by
  have m := abs_sub_le_iff.mp (uniform_margin p q u)
  rw [win_test]
  refine ⟨by linarith only [m,h],?_⟩
  intro k
  have g := (pop_error p q u).2.1.err
  rw [Near,k.1,b_test,zero_sub,abs_neg] at g
  exact t.not_ge g

theorem tie_persists (p : Close e P hot) (q : Close e Q cold) (u : Unit r)
    (h : margin hot cold r ≤ -(7*e)) : ¬ Win P Q r := by
  have m := (abs_sub_le_iff.mp (uniform_margin p q u)).1
  rw [win_test]
  exact fun v => (not_lt_of_ge (by linarith only [m,h] : margin P Q r ≤ 0)) v.1

def radius : ℝ := 1/12500

theorem robust_three (p : Close radius P hot) (q : Close radius Q cold) :
    ThreeWindows P Q ∧ ¬ FourWindows P Q := by
  refine ⟨?_,at_most_three p.first q.first⟩
  refine ⟨18/100,29/100,40/100,1/2,78/100,by norm_num,by norm_num,by norm_num,
    by norm_num,by norm_num,by norm_num,?_,?_,?_,?_,?_⟩
  · apply win_persists p q (by norm_num [Unit,Set.mem_Icc])
    · rw [part1 (r:=18/100) (by norm_num) (by norm_num)]
      norm_num [bendL,radius]
    · norm_num [br,radius]
  · apply tie_persists p q (by norm_num [Unit,Set.mem_Icc])
    rw [part1 (r:=29/100) (by norm_num) (by norm_num)]
    norm_num [bendL,radius]
  · apply win_persists p q (by norm_num [Unit,Set.mem_Icc])
    · rw [part1 (r:=40/100) (by norm_num) (by norm_num)]
      norm_num [bendL,radius]
    · norm_num [br,radius]
  · apply tie_persists p q (by norm_num [Unit,Set.mem_Icc])
    rw [part3 (r:=1/2) (by norm_num) (by norm_num)]
    norm_num [bendR,radius]
  · apply win_persists p q (by norm_num [Unit,Set.mem_Icc])
    · rw [part5 (r:=78/100) (by norm_num)]
      norm_num [outer,radius]
    · norm_num [br,radius]

theorem self_close (h : Law P) : Close radius P P := by
  refine ⟨h,h,?_,?_,?_⟩ <;> norm_num [Near,radius]

theorem sharp_three : ThreeWindows hot cold ∧ ¬ FourWindows hot cold :=
  robust_three (self_close hot_law) (self_close cold_law)

end Probe
