module

public import Alloy.Paths
public import Alloy.Bounds

/-! Exact weighted-path test for choosing the reversible rule itself. -/

@[expose] public section

noncomputable section
namespace Alloy

variable {a b c d x y z w u v h r s t f g p q l j k m n A B C D L H U V W : ℝ}

variable {T : Type*} {v : Four}

def jointLower (v : Four) (p q : ℝ) :=
  let L := (metro v p q).lower v
  max (max L.a L.b) (max L.c L.d)

def jointUpper (v : Four) (p q : ℝ) := min p q * v.floor

theorem interval_iff (hv : v.Pos) (h : Rates p q) :
    Valid v (metro v p q) (Four.flat t) ↔ jointLower v p q ≤ t ∧ t ≤ jointUpper v p q := by
  have u := common_upper hv h.p0 h.q0 (t := t)
  constructor
  · intro k
    exact ⟨max_le (max_le k.1.1 k.2.1.1) (max_le k.2.2.1.1 k.2.2.2.1),u k⟩
  · rintro ⟨k,j⟩
    simp only [jointLower,max_le_iff] at k
    obtain ⟨a,b,c,d⟩ := v.floor_le
    have p' : t ≤ p*v.floor := j.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hv.floor_pos.le)
    have q' : t ≤ q*v.floor := j.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hv.floor_pos.le)
    have ab := p'.trans (mul_le_mul_of_nonneg_left (le_min a b) h.p0)
    have ac := q'.trans (mul_le_mul_of_nonneg_left (le_min a c) h.q0)
    have bd := q'.trans (mul_le_mul_of_nonneg_left (le_min b d) h.q0)
    have cd := p'.trans (mul_le_mul_of_nonneg_left (le_min c d) h.p0)
    exact ⟨⟨k.1.1,le_min ab ac⟩,⟨k.1.2,le_min ab bd⟩,⟨k.2.1,le_min cd ac⟩,⟨k.2.2,le_min cd bd⟩⟩

inductive Blind (v w : Four) : ℝ → Prop where
  | A : v.a=w.a → v.b=w.b → v.c=w.c → Blind v w v.a
  | B : v.a=w.a → v.b=w.b → v.d=w.d → Blind v w v.b
  | C : v.a=w.a → v.c=w.c → v.d=w.d → Blind v w v.c
  | D : v.b=w.b → v.c=w.c → v.d=w.d → Blind v w v.d

def BudgetEdge (W : T → Four) (R : ℝ) (i j : T) (c : ℝ) :=
  ∃ u, Blind (W i) (W j) u ∧ c=R*u/2

def QueryBudget (W : T → Four) (p q R : ℝ) :=
  ∃ f : T → ℝ, (∀ i, Valid (W i) (metro (W i) p q) (Four.flat (f i))) ∧
    ∀ i j u, Blind (W i) (W j) u → 2*(f j-f i) ≤ R*u

theorem budget_iff (W : T → Four) (hw : ∀ i, (W i).Pos) (h : Rates p q) (R : ℝ) :
    QueryBudget W p q R ↔ PathTest (BudgetEdge W R)
      (fun i => jointLower (W i) p q) (fun i => jointUpper (W i) p q) := by
  rw [← paths_iff]
  constructor
  · rintro ⟨f,hv,k⟩
    refine ⟨f,fun i => (interval_iff (hw i) h).mp (hv i),?_⟩
    rintro i j _ ⟨u,e,rfl⟩
    linarith only [k i j u e]
  · rintro ⟨f,hv,k⟩
    refine ⟨f,fun i => (interval_iff (hw i) h).mpr (hv i),?_⟩
    intro i j u e
    linarith only [k i j _ ⟨u,e,rfl⟩]

end Alloy
