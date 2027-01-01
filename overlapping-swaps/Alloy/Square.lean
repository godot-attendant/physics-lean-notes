module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.GCongr


/-! Unnormalized mass transport on two commuting involutions. -/

@[expose] public section

noncomputable section
namespace Alloy

variable {a b c d x y z w u v h r s t f g p q l j k m n A B C D L H U V W : ℝ}

structure Four where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  deriving Inhabited

namespace Four

variable (v : Four)

def Pos : Prop := 0 < v.a ∧ 0 < v.b ∧ 0 < v.c ∧ 0 < v.d
def total : ℝ := v.a+v.b+v.c+v.d
def floor : ℝ := min (min v.a v.b) (min v.c v.d)
def flat (w : ℝ) : Four := ⟨w,w,w,w⟩
def parity := v.a+v.d-v.b-v.c

theorem floor_le : v.floor ≤ v.a ∧ v.floor ≤ v.b ∧ v.floor ≤ v.c ∧ v.floor ≤ v.d := by
  unfold floor
  exact ⟨(min_le_left _ _).trans (min_le_left _ _),(min_le_left _ _).trans (min_le_right _ _),
    (min_le_right _ _).trans (min_le_left _ _),(min_le_right _ _).trans (min_le_right _ _)⟩

theorem le_floor {v : Four} : x ≤ v.floor ↔ x ≤ v.a ∧ x ≤ v.b ∧ x ≤ v.c ∧ x ≤ v.d := by
  rw [floor,le_min_iff,le_min_iff,le_min_iff,and_assoc]

theorem Pos.floor_pos {v : Four} (k : v.Pos) : 0 < v.floor :=
  lt_min (lt_min k.1 k.2.1) (lt_min k.2.2.1 k.2.2.2)

theorem Pos.total_pos {v : Four} (k : v.Pos) : 0 < v.total :=
  add_pos (add_pos (add_pos k.1 k.2.1) k.2.2.1) k.2.2.2

end Four

/-- A row is ordered by event, in the order hold, first only, second only, both. -/
def row (w u v t : ℝ) : Four := ⟨w-u-v+t,u-t,v-t,t⟩

def Nonnegative (x : Four) := 0 ≤ x.a ∧ 0 ≤ x.b ∧ 0 ≤ x.c ∧ 0 ≤ x.d

def allowed (w u v t : ℝ) := max 0 (u+v-w) ≤ t ∧ t ≤ min u v

theorem row_valid : Nonnegative (row w u v t) ↔ allowed w u v t := by
  simp only [Nonnegative,row,allowed,max_le_iff,le_min_iff]
  constructor <;> rintro ⟨p,q⟩ <;> repeat' first | constructor | linarith

theorem row_mass (w u v t : ℝ) :
    (row w u v t).total=w ∧ (row w u v t).b+(row w u v t).d=u ∧
    (row w u v t).c+(row w u v t).d=v := by
  simp only [Four.total,row]
  constructor
  · ring
  constructor <;> ring

theorem row_unique {v : Four} (m : v.total=w) (p : v.b+v.d=x) (q : v.c+v.d=y) :
    v = row w x y v.d := by
  cases v
  simp only [Four.total,row,Four.mk.injEq] at *
  exact ⟨by linarith,by linarith,by linarith,trivial⟩

/-- Symmetric marginal edge flows on AB, AC, BD and CD. -/
structure Edges where
  ab : ℝ
  ac : ℝ
  bd : ℝ
  cd : ℝ

def metro (w : Four) (p q : ℝ) : Edges :=
  ⟨p*min w.a w.b,q*min w.a w.c,q*min w.b w.d,p*min w.c w.d⟩

def Valid (w : Four) (e : Edges) (z : Four) :=
  allowed w.a e.ab e.ac z.a ∧ allowed w.b e.ab e.bd z.b ∧
    allowed w.c e.cd e.ac z.c ∧ allowed w.d e.cd e.bd z.d

/-- Each row's entries are unnormalized outgoing fluxes. -/
def arrive (w : Four) (e : Edges) (z : Four) : Four :=
  let A := row w.a e.ab e.ac z.a
  let B := row w.b e.ab e.bd z.b
  let C := row w.c e.cd e.ac z.c
  let D := row w.d e.cd e.bd z.d
  ⟨A.a+B.b+C.c+D.d,A.b+B.a+C.d+D.c,A.c+B.d+C.a+D.b,A.d+B.c+C.b+D.a⟩

def Balanced (w : Four) (e : Edges) (z : Four) := arrive w e z = w

def Detailed (e : Edges) (z : Four) :=
  e.ab-z.a=e.ab-z.b ∧ e.ac-z.a=e.ac-z.c ∧ e.bd-z.b=e.bd-z.d ∧
    e.cd-z.c=e.cd-z.d ∧ z.a=z.d ∧ z.b=z.c

theorem inflow (w : Four) (e : Edges) (z : Four) :
    arrive w e z = ⟨w.a+z.parity,w.b-z.parity,w.c-z.parity,w.d+z.parity⟩ := by
  simp only [arrive,row,Four.parity,Four.mk.injEq]
  exact ⟨by ring,by ring,by ring,by ring⟩

theorem balance_iff (w : Four) (e : Edges) (z : Four) :
    Balanced w e z ↔ z.a+z.d=z.b+z.c := by
  rw [Balanced,inflow]
  constructor
  · intro k
    have h := congrArg Four.a k
    simp only [Four.parity] at h
    linarith only [h]
  · intro k
    have h : z.parity=0 := by unfold Four.parity;linarith only [k]
    simp [h]

theorem detailed_iff (e : Edges) (z : Four) :
    Detailed e z ↔ z = Four.flat z.a := by
  cases z
  simp only [Detailed,Four.flat,Four.mk.injEq]
  constructor <;> intro h <;> repeat' first | constructor | linarith

theorem Detailed.balanced {e : Edges} {z : Four} (k : Detailed e z) (w : Four) : Balanced w e z := by
  rw [balance_iff]
  unfold Detailed at k
  linarith

end Alloy
