module

public import Alloy.Square

/-! A directed path certificate for simultaneous interval constraints. -/

@[expose] public section

noncomputable section
namespace Alloy

variable {a b c d x y z w u v h r s t f g p q l j k m n A B C D L H U V W : ℝ}

variable {V : Type*} {E : V → V → ℝ → Prop} {lo hi : V → ℝ}

inductive Walk (E : V → V → ℝ → Prop) : V → V → ℝ → Prop where
  | stay (x : V) : Walk E x x 0
  | step {x y z : V} {a b : ℝ} : E x y a → Walk E y z b → Walk E x z (a+b)

def Inside (lo hi f : V → ℝ) := ∀ x, lo x ≤ f x ∧ f x ≤ hi x
def Respects (E : V → V → ℝ → Prop) (f : V → ℝ) :=
  ∀ x y c, E x y c → f y ≤ f x + c
def PathTest (E : V → V → ℝ → Prop) (lo hi : V → ℝ) :=
  ∀ x y c, Walk E x y c → lo y ≤ hi x + c

def scores (E : V → V → ℝ → Prop) (lo : V → ℝ) (x : V) : Set ℝ :=
  {u | ∃ y c, Walk E x y c ∧ u=lo y-c}

def envelope (E : V → V → ℝ → Prop) (lo : V → ℝ) (x : V) := sSup (scores E lo x)

theorem path_sum {f : V → ℝ} (h : Respects E f) {x y : V} {t : ℝ}
    (w : Walk E x y t) : f y ≤ f x + t := by
  induction w with
  | stay => simp
  | step e _ ih =>
    linarith only [h _ _ _ e,ih]

theorem self_score (E : V → V → ℝ → Prop) (lo : V → ℝ) (x : V) :
    lo x ∈ scores E lo x := ⟨x,0,.stay x,by simp⟩

theorem scores_le (h : PathTest E lo hi) (x : V) : ∀ u ∈ scores E lo x, u ≤ hi x := by
  rintro _ ⟨y,c,w,rfl⟩
  linarith only [h x y c w]

theorem envelope_inside (h : PathTest E lo hi) : Inside lo hi (envelope E lo) := by
  intro x
  have a := self_score E lo x
  exact ⟨le_csSup ⟨hi x,scores_le h x⟩ a, csSup_le ⟨_,a⟩ (scores_le h x)⟩

theorem envelope_respects (h : PathTest E lo hi) : Respects E (envelope E lo) := by
  intro x y c e
  apply csSup_le ⟨_,self_score E lo y⟩
  rintro _ ⟨z,t,w,rfl⟩
  have s : lo z-(c+t) ∈ scores E lo x := ⟨z,c+t,.step e w,rfl⟩
  have k : lo z-(c+t) ≤ envelope E lo x := le_csSup ⟨hi x,scores_le h x⟩ s
  linarith only [k]

theorem paths_iff :
    (∃ f, Inside lo hi f ∧ Respects E f) ↔ PathTest E lo hi := by
  constructor
  · rintro ⟨f,i,r⟩ x y c w
    exact (i y).1.trans ((path_sum r w).trans (add_le_add (i x).2 le_rfl))
  · intro h
    exact ⟨_,envelope_inside h,envelope_respects h⟩

theorem minimal_envelope {f : V → ℝ} (i : Inside lo hi f) (r : Respects E f) (x : V) :
    envelope E lo x ≤ f x := by
  apply csSup_le ⟨_,self_score E lo x⟩
  rintro _ ⟨y,t,w,rfl⟩
  linarith only [(i y).1,path_sum r w]

end Alloy
