module

public import Probe.Physical
public import Probe.Alone

/-! The exact optimum over arbitrary complex single-qubit states and binary measurements. -/

@[expose] public section

noncomputable section
namespace Probe

variable {a b c d x y z u v h r s t l m k p q g j A B C D U V : ℝ}

theorem single_exact (a b c d : ℝ) (z : ℂ) :
    Single a b c d z (alone a b c d ‖z‖) := by
  obtain ⟨f,x,y,p,q⟩ := unassisted a b c d ‖z‖
  constructor
  · intro u v t r s w e h k
    refine (readout_le k _ _ _).trans ?_
    have m : ‖z*t‖^2 ≤ (‖z‖*Real.sqrt (u*v))^2 := by
      rw [norm_mul,mul_pow,mul_pow,Real.sq_sqrt e.mul]
      exact mul_le_mul_of_nonneg_left h (sq_nonneg _)
    apply (mono_support _ _ m).trans
    rw [support_corner]
    exact f u v e
  · let t : ℂ := (Real.sqrt (x*y) : ℂ)
    have k : ‖t‖ = Real.sqrt (x*y) := by
      rw [show t = (Real.sqrt (x*y):ℂ) from rfl,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _)]
    obtain ⟨r,s,w,u,v⟩ := readout_attained (a*x+c*y) (b*x+d*y) (z*t)
    refine ⟨x,y,t,r,s,w,p,by rw [k,Real.sq_sqrt p.mul],u,?_⟩
    rw [v,support_corner,norm_mul,k]
    exact q

end Probe
