module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

/-! Unit directions, four transverse sites and a pairwise change of angular kernel. -/

@[expose] public section

noncomputable section
namespace Sky

variable {a b c d x y z u v h r s t J : ℝ} {A B K : ℝ → ℝ} {m n i j : ℕ}

structure Dir where
  x : ℝ
  y : ℝ
  z : ℝ
  unit : x^2+y^2+z^2 = 1

def ip (p q : Dir) := p.x*q.x+p.y*q.y+p.z*q.z

theorem ip_self (p : Dir) : ip p p = 1 := by simpa [ip,pow_two] using p.unit
theorem ip_symm (p q : Dir) : ip p q = ip q p := by unfold ip; ring

structure Boundary (c : ℝ) : Prop where
  left : -1 < c
  right : c < 1

structure Offset (c h : ℝ) : Prop extends Boundary c where
  pos : 0 < h
  small : 2*h < 1-c

theorem Offset.lt (o : Offset c h) : h < 1 := by linarith only [o.small,o.left]

def switch (c : ℝ) (A B : ℝ → ℝ) (t : ℝ) := if c ≤ t then A t else B t

def closeDot (h : ℝ) := 1-2*h
def sameDot (c h : ℝ) := c+(1-c)*h
def crossDot (c h : ℝ) := c-(1+c)*h

theorem Offset.same (o : Offset c h) : c < sameDot c h := by
  unfold sameDot
  exact lt_add_of_pos_right _ (mul_pos (sub_pos.mpr o.right) o.pos)

theorem Offset.cross (o : Offset c h) : crossDot c h < c :=
  sub_lt_self _ (mul_pos (by linarith only [o.left]) o.pos)

theorem Offset.close (o : Offset c h) : c < closeDot h := by
  unfold closeDot
  linarith only [o.small]

def leftDir (z : ℝ) (r : z^2 ≤ 1) : Dir :=
  ⟨Real.sqrt (1-z^2),0,z,by rw [Real.sq_sqrt (sub_nonneg.mpr r)];ring⟩

def rightDir (w : Boundary c) (z : ℝ) (r : z^2 ≤ 1) : Dir :=
  ⟨c*Real.sqrt (1-z^2),Real.sqrt (1-c^2)*Real.sqrt (1-z^2),z,by
    have q : 0 ≤ 1-c^2 := by
      linarith only [mul_nonneg (sub_nonneg.mpr w.right.le) (sub_nonneg.mpr w.left.le)]
    rw [mul_pow,mul_pow,Real.sq_sqrt q,Real.sq_sqrt (sub_nonneg.mpr r)]
    ring⟩

structure Quad where
  p : Dir
  q : Dir
  r : Dir
  s : Dir

structure Shape (c h : ℝ) (X : Quad) : Prop where
  pq : ip X.p X.q = closeDot h
  rs : ip X.r X.s = closeDot h
  pr : ip X.p X.r = sameDot c h
  qs : ip X.q X.s = sameDot c h
  ps : ip X.p X.s = crossDot c h
  qr : ip X.q X.r = crossDot c h

def Balanced (X : Quad) : Prop :=
  X.p.x-X.q.x-X.r.x+X.s.x=0 ∧
  X.p.y-X.q.y-X.r.y+X.s.y=0 ∧
  X.p.z-X.q.z-X.r.z+X.s.z=0

theorem transverse (o : Offset c h) : ∃ X, Shape c h X ∧ Balanced X := by
  let z := Real.sqrt h
  have u : z^2 = h := Real.sq_sqrt o.pos.le
  have e := u.trans_le o.lt.le
  have j : (-z)^2 ≤ 1 := by simpa using e
  have v : Real.sqrt (1-h)^2 = 1-h := Real.sq_sqrt (sub_nonneg.mpr o.lt.le)
  have w : Real.sqrt (1-c^2)^2 = 1-c^2 := Real.sq_sqrt (by
    linarith only [mul_nonneg (sub_nonneg.mpr o.right.le) (sub_nonneg.mpr o.left.le)])
  refine ⟨⟨leftDir z e,leftDir (-z) j,rightDir o.toBoundary z e,rightDir o.toBoundary (-z) j⟩,
    ⟨?_,?_,?_,?_,?_,?_⟩,?_⟩
  all_goals simp only [ip,leftDir,rightDir,neg_sq,u,closeDot,sameDot,crossDot,Balanced]
  · linarith only [u,v]
  · linear_combination v + (Real.sqrt (1-h))^2*w - u
  · linear_combination c*v + u
  · linear_combination c*v + u
  · linear_combination c*v - u
  · linear_combination c*v - u
  · exact ⟨by ring,by ring,by ring⟩

end Sky
