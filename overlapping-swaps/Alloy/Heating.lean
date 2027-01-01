module

public import Alloy.Sign

/-! Heating from equilibrium and the impossibility of cancellation across pairs. -/

@[expose] public section

noncomputable section
namespace Alloy

variable {a b c d x y z w u v h r s t f g p q l j k m n A B C D L H U V W : ℝ}

open Real

def Four.gibbs (e : Four) (s : ℝ) : Four :=
  ⟨exp (-s*e.a),exp (-s*e.b),exp (-s*e.c),exp (-s*e.d)⟩

def energy (v e : Four) := v.a*e.a+v.b*e.b+v.c*e.c+v.d*e.d

def drift (e : Four) (s p q : ℝ) :=
  let w := e.gibbs s
  (energy (arrive w (metro w p q) (independent w p q)) e - energy w e)/w.total

theorem factor_energy (w e z : Four) (f : Edges) :
    energy (arrive w f z) e - energy w e = z.parity*e.parity := by
  rw [inflow]
  simp only [energy,Four.parity]
  ring

theorem gibbs_pos (e : Four) (s : ℝ) : (e.gibbs s).Pos :=
  ⟨exp_pos _,exp_pos _,exp_pos _,exp_pos _⟩

theorem mixed_weight (e : Four) (s : ℝ) :
    (e.gibbs s).a*(e.gibbs s).d =
    exp (-s*e.parity) * (e.gibbs s).b*(e.gibbs s).c := by
  simp only [Four.gibbs,Four.parity,←exp_add]
  congr 1
  ring

theorem heat (e : Four) (hs : 0 < s) (hp : 0 < p) (hq : 0 < q)
    (he : e.parity ≠ 0) : 0 < drift e s p q := by
  have hw := gibbs_pos e s
  simp only [drift,factor_energy]
  apply div_pos _ hw.total_pos
  rcases he.lt_or_gt with h|h
  · have t : (e.gibbs s).b*(e.gibbs s).c < (e.gibbs s).a*(e.gibbs s).d := by
      simp only [Four.gibbs,←exp_add,exp_lt_exp]
      unfold Four.parity at h
      linarith only [mul_neg_of_pos_of_neg hs h]
    exact mul_pos_of_neg_of_neg (negative_bias hw hp hq t) h
  · have t : (e.gibbs s).a*(e.gibbs s).d < (e.gibbs s).b*(e.gibbs s).c := by
      simp only [Four.gibbs,←exp_add,exp_lt_exp]
      unfold Four.parity at h
      linarith only [mul_pos hs h]
    exact mul_pos (positive_bias hw hp hq t) h

theorem no_heat (e : Four) (s p q : ℝ) (h : e.parity=0) : drift e s p q = 0 := by
  simp only [drift,factor_energy,h,mul_zero,zero_div]

theorem heat_nonneg (e : Four) (hs : 0 < s) (hp : 0 < p) (hq : 0 < q) :
    0 ≤ drift e s p q := by
  by_cases h : e.parity=0
  · exact (no_heat e s p q h).ge
  exact (heat e hs hp hq h).le

theorem positive_mixture {ι : Type*} (I : Finset ι) (E : ι → Four) (w : ι → ℝ)
    (hs : 0 < s) (hp : 0 < p) (hq : 0 < q) (hw : ∀ i ∈ I, 0 ≤ w i)
    (witness : ∃ i ∈ I, 0 < w i ∧ (E i).parity ≠ 0) :
    0 < ∑ i ∈ I, w i * drift (E i) s p q := by
  obtain ⟨i,hi,h,k⟩ := witness
  exact Finset.sum_pos' (fun j hj => mul_nonneg (hw j hj) (heat_nonneg _ hs hp hq))
    ⟨i,hi,mul_pos h (heat _ hs hp hq k)⟩

end Alloy
