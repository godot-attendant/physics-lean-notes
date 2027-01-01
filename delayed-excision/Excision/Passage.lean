module

public import Excision.Arc

/-! First hitting times by splitting a finite path at an intermediate normalized radius. -/

@[expose] public section

noncomputable section
namespace Excision

variable {p : Limits} {R E T d t r s W y : ℝ} {n : ℕ}

variable {k g x a b z : ℝ} {h : ℝ → ℝ} {forward : Prop}


inductive Passage (k g : ℝ) (forward : Prop) : ℝ → ℝ → ℝ → Prop
  | leg {h : ℝ → ℝ} {T : ℝ} : Arc k g forward h T → Passage k g forward (h 0) (h T) T
  | chain {R x y t s : ℝ} : Passage k g forward R x t → Passage k g forward x y s →
      Passage k g forward R y (t+s)

theorem passage_estimates (q : Passage k g forward R y T) :
    y-R ≤ g*T ∧ Real.log y-Real.log R ≤ k*T := by
  induction q with
  | leg h => simpa only [sub_zero] using arc_estimates h le_rfl h.duration le_rfl
  | chain _ _ a b => constructor <;> linarith [a.1,a.2,b.1,b.2]

theorem passage_split (q : Passage k g forward R y T) (a : R ≤ x) (b : x ≤ y) :
    ∃ t, Real.log x-Real.log R ≤ k*t ∧ y-x ≤ g*(T-t) := by
  induction q with
  | @leg h T z =>
    obtain ⟨t,ht,rfl⟩ := intermediate_value_Icc z.duration z.continuous
      (show x ∈ Set.Icc (h 0) (h T) from ⟨a,b⟩)
    exact ⟨t,by simpa only [sub_zero] using (arc_estimates z le_rfl ht.1 ht.2).2,
      (arc_estimates z ht.1 ht.2 le_rfl).1⟩
  | @chain R w y u v left right i j =>
    rcases le_total x w with h|h
    · obtain ⟨t,l,r⟩ := i a h
      exact ⟨t,l,by linarith only [r,(passage_estimates right).1]⟩
    · obtain ⟨t,l,r⟩ := j h b
      exact ⟨u+t,by linarith only [l,(passage_estimates left).2],by linarith only [r]⟩

def switchAt (k g R y : ℝ) := min y (max R (g/k))
def crossing (k g R y x : ℝ) := (Real.log x-Real.log R)/k+(y-x)/g
def firstHit (k g R y : ℝ) := crossing k g R y (switchAt k g R y)

theorem crossing_bound (u : 0 < k) (v : 0 < g) (q : Passage k g forward R y T)
    (a : R ≤ x) (b : x ≤ y) : crossing k g R y x ≤ T := by
  obtain ⟨t,z,w⟩ := passage_split q a b
  have e : (Real.log x-Real.log R)/k ≤ t := (div_le_iff₀ u).mpr (by linarith)
  have f : (y-x)/g ≤ T-t := (div_le_iff₀ v).mpr (by linarith)
  unfold crossing
  linarith

theorem hit_bound (u : 0 < k) (v : 0 < g) (q : Passage k g forward R y T)
    (b : R ≤ y) : firstHit k g R y ≤ T :=
  crossing_bound u v q (le_min b (le_max_left _ _)) (min_le_left _ _)

theorem passage_forget (q : Passage k g True R y T) : Passage k g False R y T := by
  induction q with
  | leg h =>
    apply Passage.leg
    refine ⟨h.duration,h.positive,h.continuous,?_⟩
    intro x hx
    obtain ⟨v,d,l,f,_⟩ := h.slope x hx
    exact ⟨v,d,l,f,False.elim⟩
  | chain _ _ a b => exact Passage.chain a b

end Excision
