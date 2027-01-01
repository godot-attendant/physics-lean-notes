module

public import Probe.Basic

/-! Two-by-two compression and scaling, with both singular marginal cases. -/

@[expose] public section

noncomputable section
namespace Probe

variable {a b c d x y z u v h r s t l m k p q g j A B C D U V : ℝ}

structure Cone (x y r s w : ℝ) : Prop where
  left : |r| ≤ x
  right : |s| ≤ y
  plus : w^2 ≤ (x+r)*(y+s)
  minus : w^2 ≤ (x-r)*(y-s)

theorem determinant (p : 0 ≤ a) (q : 0 ≤ b)
    (e : ∀ u v : ℝ, 0 ≤ a*u^2+b*v^2+2*z*u*v) : z^2 ≤ a*b := by
  rcases p.eq_or_lt with w|w
  · subst a
    rw [zero_mul]
    have k : 0 < b+2 := by linarith only [q]
    apply le_of_mul_le_mul_left _ k
    linarith only [e (-(b+1)) z]
  · apply le_of_mul_le_mul_left _ w
    linarith only [e z (-a)]

theorem cone_of_tests (e : ∀ u v : ℝ, |r*u^2+s*v^2+2*z*u*v| ≤ x*u^2+y*v^2) :
    Cone x y r s z := by
  have p : |r| ≤ x := by simpa using e 1 0
  have q : |s| ≤ y := by simpa using e 0 1
  obtain ⟨u,v⟩ := abs_le.mp p
  obtain ⟨a,b⟩ := abs_le.mp q
  refine ⟨p,q,?_,?_⟩
  · apply determinant (by linarith only [u]) (by linarith only [a])
    intro h k
    linarith only [(abs_le.mp (e h k)).1]
  · rw [← neg_sq z]
    apply determinant (sub_nonneg.mpr v) (sub_nonneg.mpr b)
    intro h k
    linarith only [(abs_le.mp (e h k)).2]

theorem linear_pair (p : 0 ≤ a) (q : 0 ≤ b) (e : z^2 ≤ a*b) (u v : ℝ) :
    2*z*u*v ≤ a*u^2+b*v^2 := by
  apply le_of_abs_le
  rw [← sq_le_sq₀ (abs_nonneg _) (by positivity : 0 ≤ a*u^2+b*v^2),sq_abs]
  linarith only [sq_nonneg (a*u^2-b*v^2),
    mul_le_mul_of_nonneg_right e (mul_nonneg (sq_nonneg u) (sq_nonneg v))]

theorem Cone.normalize (e : Cone x y r s z) (px : 0 < x) (py : 0 < y) :
    Cone 1 1 (r/x) (s/y) (z/Real.sqrt (x*y)) := by
  have v := mul_pos px py
  refine ⟨?_,?_,?_,?_⟩
  · rw [abs_div,abs_of_pos px,div_le_iff₀ px,one_mul]
    exact e.left
  · rw [abs_div,abs_of_pos py,div_le_iff₀ py,one_mul]
    exact e.right
  · rw [div_pow,Real.sq_sqrt v.le]
    field_simp
    linarith only [e.plus]
  · rw [div_pow,Real.sq_sqrt v.le]
    field_simp
    linarith only [e.minus]

theorem Cone.scale (e : Cone 1 1 r s z) (p : 0 ≤ x) (q : 0 ≤ y) :
    Cone x y (x*r) (y*s) (Real.sqrt (x*y)*z) := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [abs_mul,abs_of_nonneg p]
    exact mul_le_of_le_one_right p e.left
  · rw [abs_mul,abs_of_nonneg q]
    exact mul_le_of_le_one_right q e.right
  · rw [mul_pow,Real.sq_sqrt (mul_nonneg p q)]
    linarith only [mul_le_mul_of_nonneg_left e.plus (mul_nonneg p q)]
  · rw [mul_pow,Real.sq_sqrt (mul_nonneg p q)]
    linarith only [mul_le_mul_of_nonneg_left e.minus (mul_nonneg p q)]

end Probe
