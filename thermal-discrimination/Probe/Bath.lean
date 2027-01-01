module

public import Probe.Budget
public import Probe.Thermal

/-! Two damping rates in a common bath, parameterized by survival amplitudes. -/

@[expose] public section

noncomputable section
namespace Probe

variable {a b c d x y z u v h r s t l m k p q g j A B C D U V : ℝ}

def damp (p u : ℝ) : Process :=
  ⟨(1-p)*(1-u^2),p*(1-u^2),(u:ℂ)⟩

structure Bath (p u v : ℝ) : Prop where
  warm : 1/2 ≤ p
  ground : p ≤ 1
  slow : u < 1
  fast : 0 < v
  order : v < u

def jump (u v r : ℝ) := r*(1-u^2)-(1-r)*(1-v^2)
def pol (u v r : ℝ) := r*u-(1-r)*v
def firstHole (u v : ℝ) := v/(u+v)
def lastHole (u v : ℝ) := (1-v^2)/(2-u^2-v^2)
def live (p u v r : ℝ) := activeAt (damp p u) (damp p v) r

theorem damp_thermal (q : 0 ≤ u) (p : ℝ) : damp p u = thermal p (1-u^2) := by
  unfold damp thermal
  rw [sub_sub_cancel,Real.sqrt_sq q]

theorem damp_law (w : Unit p) (z : Unit u) : Law (damp p u) := by
  rw [damp_thermal z.1]
  apply thermal_law w
  have k := pow_le_pow_left₀ z.1 z.2 2
  exact ⟨by linarith only [k],sub_le_self _ (sq_nonneg _)⟩

theorem Bath.laws (h : Bath p u v) : Law (damp p u) ∧ Law (damp p v) := by
  have k : Unit p := ⟨by linarith only [h.warm],h.ground⟩
  exact ⟨damp_law k ⟨(h.fast.trans h.order).le,h.slow.le⟩,
    damp_law k ⟨h.fast.le,(h.order.trans h.slow).le⟩⟩

theorem damp_pop (p u v r : ℝ) :
    bb (damp p u) (damp p v) r = (1-p)*jump u v r ∧
    cc (damp p u) (damp p v) r = p*jump u v r := by
  simp only [bb,cc,lin,damp,jump]
  constructor <;> ring

theorem damp_quiet (p u v r : ℝ) :
    quiet (damp p u) (damp p v) r ↔ jump u v r=0 := by
  rw [quiet,(damp_pop p u v r).1,(damp_pop p u v r).2]
  constructor
  · rintro ⟨x,y⟩
    linarith only [x,y]
  · rintro h
    simp [h]

theorem damp_amp (p u v r : ℝ) :
    zz (damp p u) (damp p v) r = (pol u v r:ℂ) := by
  simp only [zz,damp,pol]
  push_cast
  rfl

theorem damp_cut (p u v r : ℝ) :
    cut (damp p u) (damp p v) r =
    r*(1-r)*(u-v)^2 - p*(1-p)*(jump u v r)^2 := by
  rw [cut,damp_amp,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  simp only [aa,dd,damp,lin,pol,jump]
  ring

end Probe
