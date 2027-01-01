module

public import Probe.ComplexPair

/-! The full output-first Hermitian test and complex input marginal. -/

@[expose] public section

noncomputable section
namespace Probe

variable {a b c d x y z u v h r s t l m k p q g j A B C D U V : ℝ}

open ComplexConjugate

/-- Coordinates in the order 00,01,10,11, with the first bit the output. -/
structure Test where
  r : ℝ
  m : ℝ
  n : ℝ
  s : ℝ
  rm : ℂ
  rn : ℂ
  rs : ℂ
  mn : ℂ
  ms : ℂ
  ns : ℂ

def form (H : Test) (u v w t : ℂ) :=
  pair H.r H.s H.rs u t + H.m*‖v‖^2 + H.n*‖w‖^2 +
    2*(link H.rm u v+link H.rn u w+link H.mn v w+link H.ms v t+link H.ns w t)

def envelope (x y : ℝ) (z u v w t : ℂ) := pair x y z u v + pair x y z w t

def Feasible (H : Test) (x y : ℝ) (z : ℂ) :=
  Split x y ∧ ∀ u v w t : ℂ, |form H u v w t| ≤ envelope x y z u v w t

def payoff (a b c d : ℝ) (z : ℂ) (H : Test) :=
  a*H.r+b*H.n+c*H.m+d*H.s+2*(conj z*H.rs).re

def SDP (a b c d : ℝ) (z : ℂ) (l : ℝ) :=
  (∀ H x y w, Feasible H x y w → payoff a b c d z H ≤ l) ∧
  (∃ H x y w, Feasible H x y w ∧ payoff a b c d z H = l)

variable {H : Test} {P : ℂ}

theorem Feasible.marginal (e : Feasible H x y P) (u v : ℂ) : 0 ≤ pair x y P u v := by
  have h := (abs_nonneg _).trans (e.2 u v 0 0)
  simpa [pair,envelope,link] using h

theorem Feasible.compress (e : Feasible H x y P) :
    Cone x y H.r H.s ‖H.rs‖ ∧ |H.m| ≤ y ∧ |H.n| ≤ x := by
  refine ⟨cone_of_pair ?_,?_,?_⟩
  · intro u v
    simpa [form,pair,envelope,link] using e.2 u 0 0 v
  · simpa [form,pair,envelope,link] using e.2 0 1 0 0
  · simpa [form,pair,envelope,link] using e.2 0 0 1 0

def sparse (r m n s : ℝ) (z : ℂ) : Test := ⟨r,m,n,s,0,0,z,0,0,0⟩

theorem sparse_feasible {z : ℂ} (w : Split x y) (e : Cone x y r s ‖z‖)
    (p : |m| ≤ y) (q : |k| ≤ x) : Feasible (sparse r m k s z) x y 0 := by
  refine ⟨w,?_⟩
  intro u v f t
  have e1 := abs_le.mp (e.pair_le u t)
  have e2 := mul_le_mul_of_nonneg_right (abs_le.mp p).1 (sq_nonneg ‖v‖)
  have e3 := mul_le_mul_of_nonneg_right (abs_le.mp p).2 (sq_nonneg ‖v‖)
  have e4 := mul_le_mul_of_nonneg_right (abs_le.mp q).1 (sq_nonneg ‖f‖)
  have e5 := mul_le_mul_of_nonneg_right (abs_le.mp q).2 (sq_nonneg ‖f‖)
  have h (g p : ℂ) : link 0 g p = 0 := by simp [link]
  have j (g p : ℂ) : pair x y 0 g p = x*‖g‖^2+y*‖p‖^2 := by simp [pair,h]
  simp only [form,sparse,envelope,j,h,mul_zero,add_zero]
  rw [abs_le]
  constructor <;> linarith only [e1.1,e1.2,e2,e3,e4,e5]

end Probe
