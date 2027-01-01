module

public import Excision.Rigidity
public import Excision.Physical

/-! Three holds, heterogeneous dwell and reach limits, and a rejected equal calendar. -/

@[expose] public section

noncomputable section
namespace Excision

variable {p : Limits} {R E T d t r s W y : ℝ} {n : ℕ}

def testCase (m : ℝ) (h : 0 ≤ m) : Limits :=
  ⟨4/5,9/10,1/4,1/10,1,m,by norm_num,by norm_num,by norm_num,by norm_num,
    by norm_num,by norm_num,h⟩

def demo := testCase 1 (by norm_num)

theorem demo_ready : ready demo 10 9 := by
  norm_num [ready,demo,testCase,lower,upper]

theorem demo_opt : adaptive demo 3 10 9 T ↔ 0 ≤ T ∧ T ≤ 7 := by
  rw [budget_iff]
  norm_num [funded,ready,demo,testCase,scheduleOK,spacingOK,width,room,
    horizon,lower,upper,loss,ratio,gain,cost,min_def]
  constructor
  · rintro ⟨_,a,b,_⟩
    exact ⟨a,b⟩
  · rintro ⟨a,b⟩
    exact ⟨by linarith,a,b,Or.inr (by linarith)⟩

theorem demo_geometric : physicalPlan demo [1,2,4] 10 9 7 := by
  apply (plan_equivalent _ _ _ _ _).mpr
  apply execute_plan demo_ready
  · norm_num [demo,testCase,room,lower,loss,gain,cost,min_def]
  · norm_num [demo,testCase,width,upper,lower,charged,slot,loss,gain,cost,min_def]

theorem demo_equal : physicalPlan demo [2,2,2] 10 9 6 := by
  apply (plan_equivalent _ _ _ _ _).mpr
  apply execute_plan demo_ready
  · norm_num [demo,testCase,room,lower,loss,gain,cost,min_def]
  · norm_num [demo,testCase,width,upper,lower,charged,slot,loss,gain,cost,min_def]

theorem demo_equal_limit {f : ℝ → ℝ} (h : winningStep demo 2 10 9 T (T/3) f) : T ≤ 6 := by
  have z := (winning_price h).1
  norm_num [demo,testCase,width,upper,lower,loss,gain,cost,min_def] at z
  linarith

theorem demo_dwell :
    slowEnd (testCase 2 (by norm_num)) 10 9 3 = 6 ∧
    slowEnd (testCase 5 (by norm_num)) 10 9 3 = 4 ∧
    slowEnd demo 10 8.6 3 = 4 := by
  norm_num [demo,testCase,slowEnd,dwellBound,width,room,horizon,lower,upper,
    loss,ratio,gain,cost,min_def,max_def]

end Excision
