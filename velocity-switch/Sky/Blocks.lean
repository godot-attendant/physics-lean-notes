module

public import Sky.Basic

/-! The coupled blocks, four Walsh tests and the exact diagonal load. -/

@[expose] public section

noncomputable section
namespace Sky

variable {a b c d x y z u v h r s t J : ℝ} {A B K : ℝ → ℝ} {m n i j : ℕ}

variable {p q : ℝ}

def quad (d b p q u v x y z t : ℝ) :=
  d*(x^2+y^2+z^2+t^2)+2*b*(x*y+z*t)+2*(p*x*z+q*x*t+u*y*z+v*y*t)

def Good (d b p q u v : ℝ) := ∀ x y z t, 0 ≤ quad d b p q u v x y z t

def Safe (d b p q : ℝ) := |p+q| ≤ d+b ∧ |p-q| ≤ d-b

theorem block_nec (e : Good d b p q u v) :
    Safe d b ((p+v)/2) ((q+u)/2) := by
  have a1 := e 1 1 1 1
  have a2 := e 1 1 (-1) (-1)
  have a3 := e 1 (-1) 1 (-1)
  have a4 := e 1 (-1) (-1) 1
  unfold quad at *
  constructor <;> rw [abs_le] <;> constructor <;> linarith only [a1,a2,a3,a4]

theorem walsh (d b p q x y z t : ℝ) :
    4*quad d b p q q p x y z t =
      (d+b+(p+q))*(x+y+z+t)^2 + (d+b-(p+q))*(x+y-z-t)^2 +
      (d-b+(p-q))*(x-y+z-t)^2 + (d-b-(p-q))*(x-y-z+t)^2 := by
  unfold quad
  ring

theorem block_suff (e : Safe d b p q) : Good d b p q q p := by
  intro x y z t
  obtain ⟨a₁,a₂⟩ := abs_le.mp e.1
  obtain ⟨a₃,a₄⟩ := abs_le.mp e.2
  have k : 0 ≤ 4*quad d b p q q p x y z t := by
    rw [walsh]
    exact add_nonneg (add_nonneg (add_nonneg
      (mul_nonneg (by linarith only [a₁]) (sq_nonneg _))
      (mul_nonneg (sub_nonneg.mpr a₂) (sq_nonneg _)))
      (mul_nonneg (by linarith only [a₃]) (sq_nonneg _)))
      (mul_nonneg (sub_nonneg.mpr a₄) (sq_nonneg _))
  linarith only [k]

theorem block_iff : Good d b p q q p ↔ Safe d b p q := by
  refine ⟨fun e => ?_,block_suff⟩
  simpa only [add_self_div_two] using block_nec e

def load (d b p q : ℝ) := max 0 (max (|p+q|-(d+b)) (|p-q|-(d-b)))

theorem load_iff : load d b p q ≤ h ↔ 0 ≤ h ∧ Good (d+h) b p q q p := by
  simp only [load,max_le_iff,block_iff,Safe,sub_le_iff_le_add]
  constructor
  · rintro ⟨p1,p2,p3⟩
    exact ⟨p1,by linarith only [p2],by linarith only [p3]⟩
  · rintro ⟨p1,p2,p3⟩
    exact ⟨p1,by linarith only [p2],by linarith only [p3]⟩

theorem contrast_bound (e : Good (d+h) b p q u v) :
    0 ≤ d+h-b-((p+v)/2-(q+u)/2) :=
  sub_nonneg.mpr (abs_le.mp (block_nec e).2).2

end Sky
