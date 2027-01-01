module

public import Excision.Plan
public import Excision.Necessity
public import Excision.Drive

/-! Exact minimax feasibility with any number of delayed reports. -/

@[expose] public section

noncomputable section
namespace Excision

variable {p : Limits} {R E T d t r s W y : ℝ} {n : ℕ}

theorem execute_plan {xs : List ℝ} (h : ready p R E)
    (u : loss p*T ≤ room p R E) (q : charged p (width p R) xs T) :
    fixedPlan p xs R E T := by
  induction xs generalizing R E T with
  | nil => exact ⟨h,q⟩
  | cons d xs ih =>
    rw [charged] at q
    obtain ⟨a,b,c⟩ := q
    refine ⟨h,a,drive_cap h a.1,drive_safe h a u b,?_⟩
    intro H z
    obtain ⟨e,f⟩ := drive_next a u b z
    exact ih e f (charged_mono (width_mono p (horizon_bounds z a.1.le).1) c)

theorem precommit (q : funded p R E T n) :
    ∃ xs : List ℝ, xs.length ≤ n ∧ xs.sum = T ∧ fixedPlan p xs R E T := by
  obtain ⟨xs,k,j⟩ := schedule_exists (ready_width q.1) q.2.2
  exact ⟨xs,k,charged_time j,execute_plan q.1 q.2.1 j⟩

theorem no_adaptive_gain :
    adaptive p n R E T ↔ ∃ xs : List ℝ, xs.length ≤ n ∧ xs.sum = T ∧ fixedPlan p xs R E T := by
  refine ⟨fun a => precommit (necessity a),?_⟩
  rintro ⟨xs,k,_,z⟩
  exact adaptive_of_fixed k z

theorem budget_iff : adaptive p n R E T ↔ funded p R E T n :=
  ⟨necessity,fun q => no_adaptive_gain.mpr (precommit q)⟩

theorem feasible_iff (q : ready p R E) (t0 : 0 ≤ T) :
    adaptive p n R E T ↔
      loss p*T ≤ room p R E ∧
      T ≤ horizon p (width p R) n ∧
      (cost p*T ≤ width p R ∨ loss p*T + gain p*p.dwell ≤ width p R) := by
  rw [budget_iff]
  exact ⟨fun h => ⟨h.2.1,h.2.2.2⟩, fun h => ⟨q,h.1,t0,h.2⟩⟩

theorem shorter (q : adaptive p n R E T) (hy : 0 ≤ y) (h : y ≤ T) :
    adaptive p n R E y := by
  obtain ⟨r,a,_,b,z⟩ := necessity q
  exact budget_iff.mpr ⟨r,(mul_le_mul_of_nonneg_left h (loss_nn p)).trans a,
    hy,h.trans b,spacing_mono p h z⟩

end Excision
