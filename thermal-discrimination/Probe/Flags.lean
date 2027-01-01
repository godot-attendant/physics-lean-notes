module

public import Probe.Frame

/-! Classical preparation records with unrestricted branchwise readout and a fixed mean population. -/

@[expose] public section

noncomputable section
namespace Probe

variable {a b c d x y z u v h r s t l m k p q g j A B C D U V : ℝ}

/-- Exact optimum in a single branch of a flagged preparation. -/
def FixedSolo (a b c d : ℝ) (z : ℂ) (x y l : ℝ) :=
  (∀ (u : ℂ) r s w, ‖u‖^2 ≤ x*y → Observable r s w →
    readout (a*x+c*y) (b*x+d*y) (z*u) r s w ≤ l) ∧
  ∃ u : ℂ, ∃ r s w, ‖u‖^2 ≤ x*y ∧ Observable r s w ∧
    readout (a*x+c*y) (b*x+d*y) (z*u) r s w = l

theorem fixed_solo (f : Split x y) (a b c d : ℝ) (z : ℂ) :
    FixedSolo a b c d z x y (solo a b c d ‖z‖ x y) := by
  constructor
  · intro t r s w h k
    refine (readout_le k _ _ _).trans ?_
    have m : ‖z*t‖^2 ≤ (‖z‖*Real.sqrt (x*y))^2 := by
      rw [norm_mul,mul_pow,mul_pow,Real.sq_sqrt f.mul]
      exact mul_le_mul_of_nonneg_left h (sq_nonneg _)
    exact (mono_support _ _ m).trans_eq (support_corner _ _ _)
  · let t : ℂ := (Real.sqrt (x*y) : ℂ)
    have k : ‖t‖ = Real.sqrt (x*y) := by
      rw [show t = (Real.sqrt (x*y):ℂ) from rfl,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _)]
    obtain ⟨r,s,w,u,v⟩ := readout_attained (a*x+c*y) (b*x+d*y) (z*t)
    refine ⟨t,r,s,w,by rw [k,Real.sq_sqrt f.mul],u,?_⟩
    rw [v,support_corner,norm_mul,k]
    rfl

/-- Finite randomization trees. Each leaf can use its own optimal measurement.
    The only constraint on the distribution is the mean at the root. -/
inductive Flags (a b c d g : ℝ) : ℝ → ℝ → ℝ → Prop
  | leaf {u v : ℝ} (h : Split u v) : Flags a b c d g u v (solo a b c d g u v)
  | mix {u v t s i j p q : ℝ} (w : Split p q) (f : Flags a b c d g u v i)
      (k : Flags a b c d g t s j) : Flags a b c d g (p*u+q*t) (p*v+q*s) (p*i+q*j)

theorem Flags.linear {A B : ℝ} (e : Flags a b c d g x y l)
    (u : ∀ t s, Split t s → m*(solo a b c d g t s+k) ≤ A*t+B*s) :
    m*(l+k) ≤ A*x+B*y := by
  induction e with
  | leaf f => exact u _ _ f
  | @mix x y t s i j p q w _ _ h v =>
    linarith only [mul_le_mul_of_nonneg_left h w.left,mul_le_mul_of_nonneg_left v w.right,
      congrArg (fun r : ℝ => m*k*r) w.total]

theorem basis_flags (f : Split x y) (a b c d g : ℝ) :
    Flags a b c d g x y ((|a|+|b|)*x+(|d|+|c|)*y) := by
  have z := Flags.mix f (Flags.leaf (a:=a) (b:=b) (c:=c) (d:=d) (g:=g) pureL) (Flags.leaf pureR)
  simpa only [mul_one,mul_zero,one_mul,zero_mul,zero_add,add_zero,solo_left,solo_right,mul_comm x,mul_comm y] using z

def Premium (a b c d g x y : ℝ) :=
  ∃ k : ℝ, 0 < k ∧ ∀ l, Flags a b c d g x y l → l+k ≤ assist a b c d g x y

theorem match_blocks (v : Flags a b c d g x y (assist a b c d g x y)) :
    ¬ Premium a b c d g x y := by
  rintro ⟨k,p,f⟩
  have q := f _ v
  linarith only [q,p]

end Probe
