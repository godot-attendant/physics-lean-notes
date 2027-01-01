module

public import Alloy.Square

/-! A finite rectangle estimate with no assumptions at infinity. -/

@[expose] public section

noncomputable section
namespace Alloy

variable {a b c d x y z w u v h r s t f g p q l j k m n A B C D L H U V W : ℝ}

open Finset Filter Topology

theorem shift_inner (N : ℕ) (b c f g : ℕ → ℝ)
    (h : b 0 ≤ f 0 + g 0)
    (s : ∀ j, b (j+1) + c j = f (j+1) + g (j+1)) :
    ∑ j ∈ range (N+1), (b j+c j) ≤ (∑ j ∈ range (N+1), (f j+g j)) + c N := by
  induction N with
  | zero => simpa using h
  | succ n ih =>
    rw [sum_range_succ,sum_range_succ (fun j => f j+g j)]
    linarith only [ih,s n]

theorem shift_outer (N : ℕ) (g : ℕ → ℝ) (hg : 0 ≤ g 0) :
    ∑ i ∈ range (N+1), g (i+1) ≤ (∑ i ∈ range (N+1), g i) + g (N+1) := by
  have h := sum_range_succ' g (N+1)
  rw [sum_range_succ g (N+1)] at h
  linarith only [h,hg]

def mass (N : ℕ) (f : ℕ → ℕ → Four) : ℝ :=
  ∑ i ∈ range (N+1), ∑ j ∈ range (N+1), ((f i j).a + (f i j).d)

theorem mass_start (N : ℕ) (f : ℕ → ℕ → Four) (hf : ∀ i j, Nonnegative (f i j)) :
    (f 0 0).a + (f 0 0).d ≤ mass N f := by
  have h : ∀ i j, 0 ≤ (f i j).a + (f i j).d :=
    fun i j => add_nonneg (hf i j).1 (hf i j).2.2.2
  have t : 0 ∈ range (N+1) := by simp
  unfold mass
  refine le_trans ?_ (single_le_sum (fun i _ => sum_nonneg fun j _ => h i j) t)
  exact single_le_sum (fun j _ => h 0 j) t

theorem mass_shift (N : ℕ) (f g : ℕ → ℕ → Four)
    (pos : ∀ i j, Nonnegative (g i j))
    (bal : ∀ i j, (f i j).a + (f i j).d = (f i j).b + (f i j).c)
    (init : ∀ i, (f i 0).b ≤ (g i 0).a + (g (i+1) 0).d)
    (step : ∀ i j, (f i (j+1)).b + (f i j).c = (g i (j+1)).a + (g (i+1) (j+1)).d)
    (hb : ∀ i, (f i N).c ≤ x) (ha : ∀ j, (g (N+1) j).d ≤ y) :
    mass N f ≤ mass N g + (N+1:ℝ)*(x+y) := by
  let Z := range (N+1)
  let A := fun i => ∑ j ∈ Z, (g i j).a
  let D := fun i => ∑ j ∈ Z, (g i j).d
  have row_le (i : ℕ) :
      ∑ j ∈ Z, ((f i j).a + (f i j).d) ≤ A i + D (i+1) + x := by
    simp only [bal]
    refine (shift_inner N (fun j => (f i j).b) (fun j => (f i j).c)
      (fun j => (g i j).a) (fun j => (g (i+1) j).d) (init i) (step i)).trans ?_
    rw [sum_add_distrib]
    exact add_le_add le_rfl (hb i)
  have rs : mass N f ≤ ∑ i ∈ Z, (A i + D (i+1) + x) :=
    sum_le_sum fun i _ => row_le i
  have ds : ∑ i ∈ Z, D (i+1) ≤ (∑ i ∈ Z, D i) + D (N+1) :=
    shift_outer N D (sum_nonneg fun j _ => (pos 0 j).2.2.2)
  have end_le : D (N+1) ≤ (N+1:ℝ)*y := by
    refine le_trans (b := ∑ _j ∈ Z, y) (sum_le_sum fun j _ => ha j) ?_
    simp [Z,nsmul_eq_mul]
  have eq : mass N g = (∑ i ∈ Z, A i) + (∑ i ∈ Z, D i) := by
    simp only [mass,Z,A,D,sum_add_distrib]
  have xx : ∑ _i ∈ Z, x = (N+1:ℝ)*x := by simp [Z,nsmul_eq_mul]
  rw [sum_add_distrib,sum_add_distrib,xx] at rs
  rw [eq]
  linarith only [rs,ds,end_le]

theorem iterate_bound (M : ℕ → ℝ) (h : ∀ n, M n ≤ M (n+1)+x) (n : ℕ) :
    M 0 ≤ M n + n*x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ]
    linarith only [ih,h n]

theorem escape_bound (a b c : ℝ) (hr : 0 ≤ r) (hr1 : r < 1) :
    Tendsto (fun n : ℕ => (n+1:ℝ)^2 * (2*c*r^n) +
      (2*n:ℝ) * ((n+1:ℝ) * (2*b*r^n+2*a*r^n))) atTop (𝓝 0) := by
  have h := fun k : ℕ => tendsto_pow_const_mul_const_pow_of_lt_one k hr hr1
  have t := (((h 2).const_mul (2*c+4*(a+b))).add
    ((h 1).const_mul (4*c+4*(a+b)))).add ((h 0).const_mul (2*c))
  simp only [mul_zero,add_zero] at t
  convert t using 1
  ext n
  ring

end Alloy
