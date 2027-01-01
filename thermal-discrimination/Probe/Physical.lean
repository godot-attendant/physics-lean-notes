module

public import Probe.Scale
public import Probe.ComplexPair

/-! Optimal binary readout of any two-dimensional Hermitian output. -/

@[expose] public section

noncomputable section
namespace Probe

variable {a b c d x y z u v h r s t l m k p q g j A B C D U V : ℝ}

open ComplexConjugate

def readout (a d : ℝ) (z : ℂ) (r s : ℝ) (w : ℂ) := a*r+d*s+2*(conj z*w).re

def Observable (r s : ℝ) (w : ℂ) := ∀ u v : ℂ,
  |pair r s w u v| ≤ 1*‖u‖^2+1*‖v‖^2

theorem readout_le {w : ℂ} (e : Observable r s w) (a d : ℝ) (z : ℂ) :
    readout a d z r s w ≤ support a d ‖z‖ := by
  have p := Complex.re_le_norm (conj z*w)
  rw [norm_mul,Complex.norm_conj] at p
  have q := (cone_of_pair e).bound a d ‖z‖
  unfold readout
  unfold objective at q
  linarith only [p,q]

theorem readout_attained (a d : ℝ) (z : ℂ) :
    ∃ r s w, Observable r s w ∧ readout a d z r s w = support a d ‖z‖ := by
  obtain ⟨r,s,v,k,h⟩ := support_attained a d ‖z‖
  have w : Cone 1 1 r s ‖align z v‖ := by
    rw [align_norm]
    exact ⟨k.left,k.right,by rw [sq_abs];exact k.plus,by rw [sq_abs];exact k.minus⟩
  refine ⟨r,s,align z v,w.pair_le,?_⟩
  rw [readout,align_match]
  simpa only [objective,mul_assoc] using h

def Single (a b c d : ℝ) (z : ℂ) (l : ℝ) :=
  (∀ x y (u : ℂ) r s w, Split x y → ‖u‖^2 ≤ x*y → Observable r s w →
    readout (a*x+c*y) (b*x+d*y) (z*u) r s w ≤ l) ∧
  ∃ x y, ∃ u : ℂ, ∃ r s w, Split x y ∧ ‖u‖^2 ≤ x*y ∧ Observable r s w ∧
    readout (a*x+c*y) (b*x+d*y) (z*u) r s w = l

theorem mono_support (a d : ℝ) (e : x^2 ≤ y^2) : support a d x ≤ support a d y := by
  unfold support
  exact max_le_max le_rfl (Real.sqrt_le_sqrt (by linarith only [e]))

theorem support_corner (a d z : ℝ) : support a d z = corner a d z 1 1 := by
  simp [support,corner,rad]

end Probe
