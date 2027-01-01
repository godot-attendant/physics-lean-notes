module

public import Halo.Range

/-! A general quadratic-over-linear residual for the worst excess mass. -/

@[expose] public section

noncomputable section
namespace Halo

variable {L a b x y z u v M Q w t d : ℝ} {f h g W : ℝ → ℝ}

/-- The arguments are the excess mass interval length and the denominator at each endpoint. -/
def peak (u a b : ℝ) := a*u/(a+Real.sqrt (a*b))

theorem peak_range (z : 0 < a) (h : 0 < b) (v : 0 ≤ u) :
    peak u a b ∈ Set.Icc (0:ℝ) u := by
  have j := Real.sqrt_pos.mpr (mul_pos z h)
  unfold peak
  exact ⟨by positivity,(div_le_iff₀ (by positivity)).mpr
    (by linarith only [mul_nonneg v j.le])⟩

theorem peak_eq (z : 0 < a) (h : 0 < a+b*u) :
    let t := peak u a (a+b*u)
    a*(u-2*t) = b*t^2 := by
  have j := Real.sqrt_pos.mpr (mul_pos z h)
  have s := Real.sq_sqrt (mul_pos z h).le
  dsimp only [peak]
  field_simp
  rw [mul_comm b u] at s
  linear_combination u*s

theorem peak_identity (e : a*(u-2*t) = b*t^2) (p : 0 < a+b*t) (q : 0 < a+b*x) :
    t*(u-t)/(a+b*t)-x*(u-x)/(a+b*x) = (x-t)^2/(a+b*x) := by
  rw [sub_eq_iff_eq_add,← add_div,div_eq_div_iff p.ne' q.ne']
  linear_combination (t-x)*e

def width (L : ℝ) := maxMass L-1
def line (d x : ℝ) := 2*(d+1)+(3-d)*x
def contrast (L d x : ℝ) := (d+maxLight L (1+x))/(d+minLight (1+x))
def worst (L d : ℝ) := peak (width L) (2*(d+1)) (line d (width L))

theorem line_pos (z : 0 ≤ d) (e : 0 ≤ x) (h : x < 2) : 0 < line d x := by
  unfold line
  linarith only [e,mul_nonneg z (sub_nonneg.mpr h.le)]

theorem width_range (l : 1 ≤ L) : 0 ≤ width L ∧ width L < 2 := by
  have z := cap_positive l
  have v : 2/L ≤ 2 := div_le_self (by norm_num) l
  unfold width maxMass
  constructor <;> linarith only [v,div_pos (by norm_num : (0:ℝ)<2) z]

theorem contrast_form (l : 1 ≤ L) (z : 0 ≤ d) (e : 0 ≤ x) (h : x < 2) :
    contrast L d x = 1+2*L*(x*(width L-x)/line d x) := by
  have k := cap_positive l
  have m : 0 < 3-(1+x) := by linarith
  have j := line_pos z e h
  have u : d*(3-(1+x))+(3*(1+x)-1) = line d x := by unfold line; ring
  unfold contrast maxLight minLight width maxMass
  rw [add_div' _ _ _ m.ne',u,div_div_eq_mul_div]
  field_simp
  unfold line
  ring

theorem worst_domain (l : 1 ≤ L) (z : 0 ≤ d) : worst L d ∈ Set.Icc (0:ℝ) (width L) :=
  peak_range (by positivity) (line_pos z (width_range l).1 (width_range l).2) (width_range l).1

theorem gap_formula (l : 1 ≤ L) (z : 0 ≤ d) (q : x ∈ Set.Icc (0:ℝ) (width L)) :
    contrast L d (worst L d) - contrast L d x = 2*L*((x-worst L d)^2/line d x) := by
  have v := worst_domain l z
  have k := v.2.trans_lt (width_range l).2
  have m := q.2.trans_lt (width_range l).2
  have p : 0 < 2*(d+1) := by positivity
  have h := peak_eq (b := 3-d) p (line_pos z (width_range l).1 (width_range l).2)
  rw [contrast_form l z v.1 k,contrast_form l z q.1 m]
  have a : worst L d * (width L-worst L d)/line d (worst L d) -
      x*(width L-x)/line d x = (x-worst L d)^2/line d x :=
    peak_identity h (line_pos z v.1 k) (line_pos z q.1 m)
  rw [← a]
  ring

end Halo
