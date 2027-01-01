module

public import Alloy.Budget

/-! A two-edge lower bound for any reversible interaction-free calibration. -/

@[expose] public section

noncomputable section
namespace Alloy

variable {a b c d x y z w u v h r s t f g p q l j k m n A B C D L H U V W : ℝ}

theorem calibrated_obstruction (hr : 0 < r) (hr1 : r ≤ 1)
    (f : Four → ℝ)
    (cal : ∀ w : Four, w.Pos → w.a*w.d=w.b*w.c → f w=x*w.floor)
    (k : ∀ v w : Four, v.Pos → w.Pos → Band v r → Band w r →
      ∀ u, Blind v w u → 2*(f w-f v) ≤ h*u) :
    2*x*(1-r) ≤ h*(1+r) := by
  let a : Four := ⟨1,1,1,1⟩
  let b : Four := ⟨1,1,1,r⟩
  let c : Four := ⟨1/r,1,1,r⟩
  have A : a.Pos := ⟨one_pos,one_pos,one_pos,one_pos⟩
  have B : b.Pos := ⟨one_pos,one_pos,one_pos,hr⟩
  have C : c.Pos := ⟨by dsimp [c]; positivity,one_pos,one_pos,hr⟩
  have ab : Band a r := by simpa [a,Band] using hr1
  have bb : Band b r := by simp [b,Band,show r*r ≤ 1 by nlinarith]
  have cb : Band c r := by
    simp only [Band,c,mul_one]
    rw [one_div,inv_mul_cancel₀ hr.ne',mul_inv_cancel₀ hr.ne',one_mul]
    exact ⟨hr1,hr1⟩
  have j := k b a B A bb ab 1 (.A rfl rfl rfl)
  have l := k c b C B cb bb r (.D rfl rfl rfl)
  have az : f a=x := by rw [cal a A (by rfl)]; simp [a,Four.floor]
  have cz : f c=x*r := by
    have ord : 1 ≤ 1/r := (le_div_iff₀ hr).mpr (by simpa using hr1)
    rw [cal c C (by simp [c,hr.ne'])]
    simp only [c,Four.floor,min_eq_right ord,min_eq_right hr1]
  rw [az] at j
  rw [cz] at l
  linarith only [j,l]

end Alloy
