module

public import Probe.Scale
public import Probe.Hermitian
public import Probe.Answer

/-! Exact support of the unrestricted complex discrimination program, with primal attainment. -/

@[expose] public section

noncomputable section
namespace Probe

variable {a b c d x y z u v h r s t l m k p q g j A B C D U V : ℝ}

open ComplexConjugate

variable {H : Test} {P : ℂ}

theorem Feasible.upper (e : Feasible H x y P) (a b c d : ℝ) (z : ℂ) :
    payoff a b c d z H ≤ assist a b c d ‖z‖ x y := by
  obtain ⟨k,f,h⟩ := e.compress
  have t := k.upper e.1 a d ‖z‖
  have q := Complex.re_le_norm (conj z*H.rs)
  rw [norm_mul,Complex.norm_conj] at q
  unfold payoff
  unfold objective at t
  rw [assist_corner e.1]
  linarith only [t,q,weighted_le h b,weighted_le f c]

theorem attain_scalar (p : 0 ≤ x) (a : ℝ) : ∃ r, |r| ≤ x ∧ a*r=|a| *x := by
  obtain ⟨v,b,c⟩ := sign_choice a
  refine ⟨v*x,?_,?_⟩
  · rw [abs_mul,abs_of_nonneg p]
    exact mul_le_of_le_one_left p b
  · rw [← mul_assoc,c]

theorem fixed_attained (e : Split x y) (a b c d : ℝ) (z : ℂ) :
    ∃ H, Feasible H x y 0 ∧ payoff a b c d z H = assist a b c d ‖z‖ x y := by
  obtain ⟨r,s,v,k,h⟩ := choose_pair e a d ‖z‖
  obtain ⟨m,p,j⟩ := attain_scalar e.right c
  obtain ⟨n,q,l⟩ := attain_scalar e.left b
  have w : Cone x y r s ‖align z v‖ := by
    rw [align_norm]
    exact ⟨k.left,k.right,by rw [sq_abs];exact k.plus,by rw [sq_abs];exact k.minus⟩
  refine ⟨_,sparse_feasible e w p q,?_⟩
  simp only [payoff,sparse,align_match,assist_corner e]
  unfold objective at h
  linarith only [j,l,h]

theorem full_sdp (a b c d : ℝ) (z : ℂ) : SDP a b c d z (score a b c d ‖z‖) := by
  obtain ⟨f,x,y,e,w⟩ := settled a b c d ‖z‖
  obtain ⟨H,k,t⟩ := fixed_attained e a b c d z
  exact ⟨fun _ x y _ q => (q.upper a b c d z).trans (f x y q.1),H,x,y,0,k,t.trans w⟩

theorem SDP.unique {z : ℂ} (e : SDP a b c d z l) (w : SDP a b c d z m) : l=m := by
  obtain ⟨H,x,y,r,h,k⟩ := e.2
  obtain ⟨Q,u,v,t,p,j⟩ := w.2
  exact le_antisymm (k ▸ w.1 _ _ _ _ h) (j ▸ e.1 _ _ _ _ p)

end Probe
