module

public import Excision.Flow

/-! A fixed calendar with quantified characteristic protection for every admissible mass. -/

@[expose] public section

noncomputable section
namespace Excision

variable {p : Limits} {R E T d t r s W y : ℝ} {n : ℕ}

def physicalPlan (p : Limits) : List ℝ → ℝ → ℝ → ℝ → Prop
  | [], R,E,T => ready p R E ∧ T=0
  | d::tail, R,E,T => ready p R E ∧ slot p T d ∧
      motion p E d (segment p R E d) ∧
      ∀ F H, Trend (influx p.rate) F → linked F H → H 0 = R →
        (∀ t, 0 ≤ t → t ≤ d →
          band p (H (p.lag+t)) (segment p R E d t) ∧
          0 < margin p ∧ margin p ≤
            speed F (p.lag+t) (segment p R E d t) (velocity p R E d)) ∧
        physicalPlan p tail (H d) (segment p R E d d) (T-d)

theorem plan_equivalent (p : Limits) (xs : List ℝ) (R E T : ℝ) :
    physicalPlan p xs R E T ↔ fixedPlan p xs R E T := by
  induction xs generalizing R E T with
  | nil => rw [physicalPlan,fixedPlan]
  | cons d xs ih =>
    rw [physicalPlan,fixedPlan]
    constructor
    · rintro ⟨h,a,b,z⟩
      refine ⟨h,a,b,?_,?_⟩
      · intro H u t ht td
        obtain ⟨F,m,q⟩ := physical_mass u.1
        exact ((z F H m q u.2).1 t ht td).1
      · intro H u
        obtain ⟨F,m,q⟩ := physical_mass u.1
        exact (ih _ _ _).mp (z F H m q u.2).2
    · rintro ⟨h,a,b,c,y⟩
      refine ⟨h,a,b,?_⟩
      intro F H m q v
      have k := (compatible_iff_mass p R H).mpr ⟨v,F,m,q⟩
      exact ⟨fun t ht td => ⟨c H k t ht td,guard_outflow h a.1 c m q k ht td⟩,
        (ih _ _ _).mpr (y H k)⟩

theorem physical_iff :
    (∃ xs : List ℝ, xs.length ≤ n ∧ xs.sum = T ∧ physicalPlan p xs R E T) ↔
    funded p R E T n := by
  simp_rw [plan_equivalent]
  exact no_adaptive_gain.symm.trans budget_iff

theorem safe_optimality :
    adaptive p n R E T ↔
    ∃ xs : List ℝ, xs.length ≤ n ∧ xs.sum = T ∧ physicalPlan p xs R E T :=
  budget_iff.trans physical_iff.symm

end Excision
