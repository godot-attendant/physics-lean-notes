module

public import Alloy.Screen
public import Alloy.Window

/-! A three-regime optimum for the maximum probability of a joint query. -/

@[expose] public section

noncomputable section
namespace Alloy

variable {a b c d x y z w u v h r s t f g p q l j k m n A B C D L H U V W : ℝ}

def cost (b c x r : ℝ) := 2*(joint b c (b*c/r) x - joint b c (r*b*c) x)

theorem cost_eq (b c x r : ℝ) : cost b c x r = 2*x*window b c r := by
  simp only [cost,joint,Four.floor,star,window]
  ring

def peak (r : ℝ) :=
  if 2*r ≤ 1 then 1-r else if 2*r^2 ≤ 1 then 1/(4*r) else r*(1-r^2)

def winner (r : ℝ) :=
  if 2*r ≤ 1 then 1 else if 2*r^2 ≤ 1 then 1/(2*r) else r

theorem sharp_peak (hb : 0 < b) (hc : 0 < c) (hr : 0 < r) (hr1 : r ≤ 1) :
    0 < winner r ∧ window b c r ≤ peak r ∧ window (winner r) (winner r) r = peak r := by
  by_cases h : 2*r ≤ 1
  · simp only [peak,winner,ite_eq_left h]
    have e : window 1 1 r=1-r := by simpa using equal_star hr hr1 le_rfl
    exact ⟨one_pos,(broad_bound hb hc hr h).trans e.le,e⟩
  by_cases k : 2*r^2 ≤ 1
  · simp only [peak,winner,ite_eq_right h,ite_eq_left k]
    exact ⟨by positivity,vertex_bound hb hc hr hr1,vertex_eq hr (le_of_not_ge h) k⟩
  simp only [peak,winner,ite_eq_right h,ite_eq_right k]
  have e : window r r r=r*(1-r^2) := by rw [equal_star hr le_rfl hr1];ring
  exact ⟨hr,(narrow_bound hb hc hr hr1 (le_of_not_ge k)).trans e.le,e⟩

theorem sharp_cost (hx : 0 ≤ x) (hr : 0 < r) (hr1 : r ≤ 1) :
    (∀ b c : ℝ, 0 < b → 0 < c → cost b c x r ≤ 2*x*peak r) ∧
    ∃ t : ℝ, 0 < t ∧ cost t t x r = 2*x*peak r := by
  have eq := sharp_peak one_pos one_pos hr hr1
  constructor
  · intro b c hb hc
    rw [cost_eq]
    exact mul_le_mul_of_nonneg_left (sharp_peak hb hc hr hr1).2.1 (by positivity)
  · exact ⟨winner r,eq.1,by rw [cost_eq,eq.2.2]⟩

end Alloy
