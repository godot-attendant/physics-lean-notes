module

public import Alloy.Heating
public import Alloy.Odds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! A quadratic embedding realizes every positive square and encodes its odds. -/

@[expose] public section

noncomputable section
namespace Alloy

variable {a b c d x y z w u v h r s t f g p q l j k m n A B C D L H U V W : ℝ}

open Real
variable {w : Four}

def cluster (a b c d i j : ℝ) :=
  let ρ := (1+i)+(1+j)
  a+b*i+c*j+d/2*(ρ-2)*(ρ-3)

def five (a b c d : ℝ) : Four :=
  ⟨cluster a b c d 0 0,cluster a b c d 1 0,cluster a b c d 0 1,cluster a b c d 1 1⟩

theorem embedding_table (a b c d : ℝ) :
    five a b c d = ⟨a,a+b,a+c,a+b+c+d⟩ := by
  simp only [five,cluster,Four.mk.injEq]
  exact ⟨by ring,by ring,by ring,by ring⟩

theorem mixed_parameter (a b c d : ℝ) : (five a b c d).parity = d := by
  rw [embedding_table,Four.parity]
  dsimp
  ring

theorem all_energies (v : Four) : five v.a (v.b-v.a) (v.c-v.a) v.parity = v := by
  rw [embedding_table]
  cases v
  simp only [Four.parity,Four.mk.injEq]
  exact ⟨trivial,by ring,by ring,by ring⟩

theorem all_weights (hw : w.Pos) (hs : 0 < s) :
    ∃ a b c d : ℝ, (five a b c d).gibbs s=w := by
  let E : Four := ⟨-log w.a/s,-log w.b/s,-log w.c/s,-log w.d/s⟩
  refine ⟨E.a,E.b-E.a,E.c-E.a,E.parity,?_⟩
  rw [all_energies]
  have f (t : ℝ) (ht : 0 < t) : exp (-s*(-log t/s))=t := by
    rw [show -s*(-log t/s)=log t by field_simp,Real.exp_log ht]
  simp only [E,Four.gibbs,f _ hw.1,f _ hw.2.1,f _ hw.2.2.1,f _ hw.2.2.2]

theorem gibbs_band (E : Four) (hs : 0 ≤ s) (hb : |E.parity| ≤ B) :
    Band (E.gibbs s) (exp (-s*B)) := by
  obtain ⟨lo,hi⟩ := abs_le.mp hb
  simp only [Band,Four.gibbs,←exp_add,exp_le_exp]
  unfold Four.parity at lo hi
  exact ⟨by linarith only [mul_le_mul_of_nonneg_left hi hs],
    by linarith only [mul_le_mul_of_nonneg_left lo hs]⟩

end Alloy
