module

public import Probe.Thermal

/-! Exact quadratics for the thermal experiment, including all sign transitions. -/

@[expose] public section

noncomputable section
namespace Probe

variable {a b c d x y z u v h r s t l m k p q g j A B C D U V : ℝ}

def outer (r : ℝ) := -(224851*r^2-213736*r+24624)/4000000
def bendL (r : ℝ) := (28015*r^2-16468*r+2304)/200000
def bendR (r : ℝ) := 9*(14165*r^2-17148*r+4864)/200000

theorem part0 (v : r ≤ 4/23) :
    margin hot cold r = outer r := by
  have a : ar r ≤ 0 := by unfold ar;linarith
  have b : br r ≤ 0 := by unfold br;linarith
  have c : cr r ≤ 0 := by unfold cr;linarith
  have d : dr r ≤ 0 := by unfold dr;linarith
  have ad := mul_nonneg_of_nonpos_of_nonpos a d
  have m : 0 ≤ -ar r+-br r - (-dr r+-cr r) := by
    unfold ar br cr dr
    linarith
  have n : -dr r+-cr r - (-ar r+-br r) ≤ 0 := by
    unfold ar br cr dr
    linarith
  rw [thermal_margin,loss,penalty,max_eq_left ad,
    abs_of_nonpos a,abs_of_nonpos b,abs_of_nonpos c,abs_of_nonpos d,
    max_eq_right m,max_eq_left n]
  unfold ar br cr dr zr outer
  ring

theorem part1 (u : 4/23 ≤ r) (v : r ≤ 1316/3107) :
    margin hot cold r = bendL r := by
  have a : ar r ≤ 0 := by unfold ar;linarith
  have b : 0 ≤ br r := by unfold br;linarith
  have c : cr r ≤ 0 := by unfold cr;linarith
  have d : dr r ≤ 0 := by unfold dr;linarith
  have ad := mul_nonneg_of_nonpos_of_nonpos a d
  have m : 0 ≤ -ar r+br r - (-dr r+-cr r) := by
    unfold ar br cr dr
    linarith
  have n : -dr r+-cr r - (-ar r+br r) ≤ 0 := by
    unfold ar br cr dr
    linarith
  rw [thermal_margin,loss,penalty,max_eq_left ad,
    abs_of_nonpos a,abs_of_nonneg b,abs_of_nonpos c,abs_of_nonpos d,
    max_eq_right m,max_eq_left n]
  unfold ar br cr dr zr bendL
  ring

theorem part2 (u : 1316/3107 ≤ r) (v : r ≤ 64/145) :
    margin hot cold r = bendL r := by
  have a : ar r ≤ 0 := by unfold ar;linarith
  have b : 0 ≤ br r := by unfold br;linarith
  have c : cr r ≤ 0 := by unfold cr;linarith
  have d : 0 ≤ dr r := by unfold dr;linarith
  have ad := mul_nonpos_of_nonpos_of_nonneg a d
  have m : 0 ≤ -ar r+br r - (dr r+-cr r) := by
    unfold ar br cr dr
    linarith
  have n : dr r+-cr r - (-ar r+br r) ≤ 0 := by
    unfold ar br cr dr
    linarith
  rw [thermal_margin,loss,penalty,max_eq_right ad,
    abs_of_nonpos a,abs_of_nonneg b,abs_of_nonpos c,abs_of_nonneg d,
    max_eq_right m,max_eq_left n]
  unfold ar br cr dr zr bendL
  ring

theorem part3 (u : 64/145 ≤ r) (v : r ≤ 1964/3793) :
    margin hot cold r = bendR r := by
  have a : ar r ≤ 0 := by unfold ar;linarith
  have b : 0 ≤ br r := by unfold br;linarith
  have c : cr r ≤ 0 := by unfold cr;linarith
  have d : 0 ≤ dr r := by unfold dr;linarith
  have ad := mul_nonpos_of_nonpos_of_nonneg a d
  have m : -ar r+br r - (dr r+-cr r) ≤ 0 := by
    unfold ar br cr dr
    linarith
  have n : 0 ≤ dr r+-cr r - (-ar r+br r) := by
    unfold ar br cr dr
    linarith
  rw [thermal_margin,loss,penalty,max_eq_right ad,
    abs_of_nonpos a,abs_of_nonneg b,abs_of_nonpos c,abs_of_nonneg d,
    max_eq_left m,max_eq_right n]
  unfold ar br cr dr zr bendR
  ring

theorem part4 (u : 1964/3793 ≤ r) (v : r ≤ 36/47) :
    margin hot cold r = bendR r := by
  have a : 0 ≤ ar r := by unfold ar;linarith
  have b : 0 ≤ br r := by unfold br;linarith
  have c : cr r ≤ 0 := by unfold cr;linarith
  have d : 0 ≤ dr r := by unfold dr;linarith
  have ad := mul_nonneg a d
  have m : ar r+br r - (dr r+-cr r) ≤ 0 := by
    unfold ar br cr dr
    linarith
  have n : 0 ≤ dr r+-cr r - (ar r+br r) := by
    unfold ar br cr dr
    linarith
  rw [thermal_margin,loss,penalty,max_eq_left ad,
    abs_of_nonneg a,abs_of_nonneg b,abs_of_nonpos c,abs_of_nonneg d,
    max_eq_left m,max_eq_right n]
  unfold ar br cr dr zr bendR
  ring

theorem part5 (u : 36/47 ≤ r) :
    margin hot cold r = outer r := by
  have a : 0 ≤ ar r := by unfold ar;linarith
  have b : 0 ≤ br r := by unfold br;linarith
  have c : 0 ≤ cr r := by unfold cr;linarith
  have d : 0 ≤ dr r := by unfold dr;linarith
  have ad := mul_nonneg a d
  have m : ar r+br r - (dr r+cr r) ≤ 0 := by
    unfold ar br cr dr
    linarith
  have n : 0 ≤ dr r+cr r - (ar r+br r) := by
    unfold ar br cr dr
    linarith
  rw [thermal_margin,loss,penalty,max_eq_left ad,
    abs_of_nonneg a,abs_of_nonneg b,abs_of_nonneg c,abs_of_nonneg d,
    max_eq_left m,max_eq_right n]
  unfold ar br cr dr zr outer
  ring

end Probe
