module

public import Sky.Basic

/-! Legendre recurrence with a common positive denominator for all three rational dot products. -/

@[expose] public section

noncomputable section
namespace Sky

variable {a b c d x y z u v h r s t J : ℝ} {A B K : ℝ → ℝ} {m n i j : ℕ}

def legState (x : ℝ) : ℕ → ℝ × ℝ
  | 0 => (0,1)
  | n+1 => let s := legState x n
           (s.2,((2*n+1)*x*s.2-n*s.1)/(n+1))

def P (n : ℕ) (x : ℝ) := (legState x n).2

theorem leg_one (n : ℕ) : P n 1 = 1 := by
  have a (m : ℕ) : legState 1 (m+1) = (1,1) := by
    induction m with
    | zero => norm_num [legState]
    | succ i ih =>
      rw [legState,ih]
      simp only [Prod.mk.injEq,true_and]
      field_simp
      ring
  cases n with
  | zero => rfl
  | succ n => exact congrArg Prod.snd (a n)

theorem leg_cont (n : ℕ) : Continuous (P n) := by
  have a : Continuous (fun x => (legState x n).1) ∧ Continuous (fun x => (legState x n).2) := by
    induction n with
    | zero => exact ⟨continuous_const,continuous_const⟩
    | succ n ih => exact ⟨ih.2,((((continuous_const.mul continuous_id).mul ih.2).sub
        (continuous_const.mul ih.1)).div_const _)⟩
  exact a.2

def base : ℕ := 2000000
def legDen : ℕ → ℕ
  | 0 => 1
  | n+1 => (n+1)*base*legDen n

def legStep (a i : ℕ) : (ℕ × ℕ) × ℕ × ℕ → (ℕ × ℕ) × ℕ × ℕ
  | ((p,q),u,v) => (((i+1)*base*u,(i+1)*base*v),
    (2*i+1)*a*u+i*base*q,(2*i+1)*a*v+i*base*p)

def walk (a : ℕ) : ℕ → (ℕ × ℕ) × ℕ × ℕ
  | 0 => ((0,0),1,0)
  | n+1 => legStep a n (walk a n)

def signed (s : ℕ × ℕ) : ℤ := (s.1:ℤ)-s.2

def legNum (a n : ℕ) := signed (walk a n).2

theorem base_pos : 0 < (base:ℝ) := by norm_num [base]

theorem legDen_pos (n : ℕ) : 0 < (legDen n:ℝ) := by
  induction n with
  | zero => simp [legDen]
  | succ n ih =>
    have v := base_pos
    rw [legDen,Nat.cast_mul,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    positivity

theorem leg_step_eq (a n : ℕ) :
    (signed (walk a (n+1)).1:ℝ) = ((n:ℝ)+1)*base*↑(signed (walk a n).2) ∧
    (signed (walk a (n+1)).2:ℝ) = (2*(n:ℝ)+1)*a*↑(signed (walk a n).2) -
      (n:ℝ)*base*↑(signed (walk a n).1) := by
  rw [walk]
  generalize walk a n = p
  rcases p with ⟨⟨p,q⟩,u,v⟩
  simp only [legStep,signed]
  push_cast
  constructor <;> ring

theorem leg_exact (a n : ℕ) :
    (legNum a n:ℝ) = (legDen n:ℝ)*P n ((a:ℝ)/base) := by
  have k := base_pos
  suffices ∀ i : ℕ, (signed (walk a i).1:ℝ) =
      (legDen i:ℝ)*(legState ((a:ℝ)/base) i).1 ∧
      (signed (walk a i).2:ℝ) = (legDen i:ℝ)*(legState ((a:ℝ)/base) i).2 from (this n).2
  intro i
  induction i with
  | zero => simp [walk,signed,legDen,legState]
  | succ i ih =>
    rw [(leg_step_eq a i).1,(leg_step_eq a i).2,ih.1,ih.2,legState,legDen]
    push_cast
    constructor
    · ring
    · field_simp

end Sky
