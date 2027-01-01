module

public import Probe.Tangent

/-! A sharp global upper bound and all equality cases on the active branch. -/

@[expose] public section

noncomputable section
namespace Probe

variable {a b c d x y z u v h r s t l m k p q g j A B C D U V : ℝ}

structure Data (A D U h : ℝ) : Prop where
  a : 0 ≤ A
  d : 0 ≤ D
  k : 0 ≤ U
  gap : 0 ≤ h

def excess (A D U h x y : ℝ) := root A D U x y - (A*x+D*y+h*y)

theorem Data.base (e : Data A D U h) (f : Split x y) : 0 ≤ A*x+D*y+h*y :=
  add_nonneg (add_nonneg (mul_nonneg e.a f.left) (mul_nonneg e.d f.right))
    (mul_nonneg e.gap f.right)

theorem Data.zero (e : Data A D U h) (p : 2*U-A*h ≤ 0) : AtTop (excess A D U h) 0 := by
  constructor
  · intro x y f
    have z : A*h-2*U ≥ 0 := by linarith only [p]
    have w : 0 ≤ h*(2*D+h) := mul_nonneg e.gap (add_nonneg
      (mul_nonneg (by norm_num) e.d) e.gap)
    rw [excess,sub_nonpos,← sq_le_sq₀ (root_pos _ _ _ _ _) (e.base f),root_sq f e.k]
    linarith only [mul_nonneg z f.mul,mul_nonneg w (sq_nonneg y)]
  · exact ⟨1,0,pureL,by simp [excess,root,Real.sqrt_sq e.a]⟩

theorem Data.gap_eq (e : Data A D U h) (f : Split x y)
    (v : Contact A D h (2*U-A*h) g) :
    leftQ A g*((A*x+D*y+h*y+g)^2-(root A D U x y)^2) =
      (leftQ A g*x-middle A D h (2*U-A*h) g*y)^2 := by
  have q := v.square x y
  rw [support_identity,f.total,mul_one] at q
  rwa [root_sq f e.k]

theorem Data.upper (e : Data A D U h) (f : Split x y)
    (v : Contact A D h (2*U-A*h) g) : excess A D U h x y ≤ g := by
  have z := (e.gap_eq f v).symm ▸ sq_nonneg (leftQ A g*x-middle A D h (2*U-A*h) g*y)
  have w := sub_nonneg.mp (nonneg_of_mul_nonneg_right z v.left)
  exact sub_le_iff_le_add'.mpr ((sq_le_sq₀ (root_pos _ _ _ _ _)
    (add_nonneg (e.base f) v.pos.le)).mp w)

theorem Data.equality (e : Data A D U h) (f : Split x y)
    (v : Contact A D h (2*U-A*h) g) : excess A D U h x y = g ↔
      leftQ A g*x = middle A D h (2*U-A*h) g*y := by
  have w := e.gap_eq f v
  constructor
  · intro k
    rw [excess,sub_eq_iff_eq_add'] at k
    rw [k,sub_self,mul_zero] at w
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp w.symm)
  · intro p
    rw [p,sub_self,zero_pow (by decide : (2:ℕ) ≠ 0)] at w
    have z := sub_eq_zero.mp ((mul_eq_zero.mp w).resolve_left v.left.ne')
    exact sub_eq_iff_eq_add'.mpr
      ((sq_eq_sq₀ (root_pos _ _ _ _ _) (add_nonneg (e.base f) v.pos.le)).mp z.symm)

theorem balance (p : 0 < a) (q : 0 < b) :
    Split (b/(a+b)) (a/(a+b)) ∧ a*(b/(a+b))=b*(a/(a+b)) := by
  refine ⟨⟨by positivity,by positivity,?_⟩,?_⟩
  · rw [← add_div,add_comm b,div_self (by positivity)]
  · ring

theorem Data.active_top (e : Data A D U h)
    (v : Contact A D h (2*U-A*h) g) : AtTop (excess A D U h) g := by
  obtain ⟨k,p⟩ := balance v.left v.mid
  exact ⟨fun _ _ f => e.upper f v,_,_,k,(e.equality k v).mpr p⟩

end Probe
