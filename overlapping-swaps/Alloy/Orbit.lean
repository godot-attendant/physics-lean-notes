module

public import Alloy.Heating

/-! Symmetrization over a finite ensemble of commuting flips. -/

@[expose] public section

noncomputable section
namespace Alloy

variable {a b c d x y z w u v h r s t f g p q l j k m n A B C D L H U V W : ℝ}

open Real Finset
variable {Ω : Type*} [Fintype Ω]

def weight (E : Ω → ℝ) (s : ℝ) (i : Ω) := exp (-s*E i)
def solo (E : Ω → ℝ) (s p : ℝ) (X : Equiv.Perm Ω) (i : Ω) :=
  p*min (weight E s i) (weight E s (X i)) * (E (X i)-E i)

def face (E : Ω → ℝ) (X Y : Equiv.Perm Ω) (i : Ω) : Four :=
  ⟨E i,E (X i),E (Y i),E (X (Y i))⟩

def crossHeat (E : Ω → ℝ) (s p q : ℝ) (X Y : Equiv.Perm Ω) (i : Ω) :=
  p*q*coin (weight E s i) (weight E s (X i)) (weight E s (Y i)) * (face E X Y i).parity

theorem solo_cancel (E : Ω → ℝ) (s p : ℝ) (X : Equiv.Perm Ω) (h : ∀ i, X (X i)=i) :
    ∑ i, solo E s p X i = 0 := by
  have eq (i : Ω) : solo E s p X (X i) = -solo E s p X i := by
    rw [solo,solo,h,min_comm]
    ring
  have a := Equiv.sum_comp X (solo E s p X)
  simp only [eq,sum_neg_distrib] at a
  linarith only [a]

def around (X Y : Equiv.Perm Ω) (f : Ω → ℝ) (i : Ω) := f i + f (X i) + f (Y i) + f (X (Y i))

theorem sum_around (X Y : Equiv.Perm Ω) (f : Ω → ℝ) :
    ∑ i, around X Y f i = 4*∑ i, f i := by
  have h : ∑ i, f (X (Y i)) = ∑ i, f i := by
    exact (Equiv.sum_comp Y (fun i => f (X i))).trans (Equiv.sum_comp X f)
  simp only [around,sum_add_distrib,Equiv.sum_comp X f,Equiv.sum_comp Y f,h]
  ring

omit [Fintype Ω] in
theorem around_eq (E : Ω → ℝ) (s p q : ℝ) (X Y : Equiv.Perm Ω)
    (hx : ∀ i, X (X i)=i) (hy : ∀ i, Y (Y i)=i) (hc : ∀ i, Y (X i)=X (Y i)) (i : Ω) :
    around X Y (crossHeat E s p q X Y) i =
      (independent ((face E X Y i).gibbs s) p q).parity * (face E X Y i).parity := by
  simp only [around,crossHeat,face,hx,hy,hc,Four.gibbs,Four.parity,independent,weight]
  ring

theorem aggregate (E : Ω → ℝ) (s p q : ℝ) (X Y : Equiv.Perm Ω)
    (hx : ∀ i, X (X i)=i) (hy : ∀ i, Y (Y i)=i) (hc : ∀ i, Y (X i)=X (Y i)) :
    4*∑ i, crossHeat E s p q X Y i =
      ∑ i, ((face E X Y i).gibbs s).total * drift (face E X Y i) s p q := by
  rw [← sum_around X Y]
  refine sum_congr rfl fun i _ => ?_
  rw [around_eq E s p q X Y hx hy hc]
  simp only [drift,factor_energy]
  exact (mul_div_cancel₀ _ (gibbs_pos (face E X Y i) s).total_pos.ne').symm

theorem aggregate_sign (E : Ω → ℝ) (hs : 0 < s) (hp : 0 < p) (hq : 0 < q)
    (X Y : Equiv.Perm Ω) (hx : ∀ i, X (X i)=i) (hy : ∀ i, Y (Y i)=i)
    (hc : ∀ i, Y (X i)=X (Y i)) :
    0 ≤ ∑ i, crossHeat E s p q X Y i ∧
    ((∃ i, (face E X Y i).parity ≠ 0) → 0 < ∑ i, crossHeat E s p q X Y i) := by
  have eq := aggregate E s p q X Y hx hy hc
  have nn (i : Ω) : 0 ≤ ((face E X Y i).gibbs s).total * drift (face E X Y i) s p q :=
    mul_nonneg (gibbs_pos _ _).total_pos.le (heat_nonneg _ hs hp hq)
  constructor
  · have h := sum_nonneg (s := univ) (fun i _ => nn i)
    linarith only [eq,h]
  · rintro ⟨i,h⟩
    have t := sum_pos' (fun j _ => nn j) ⟨i,mem_univ i,mul_pos (gibbs_pos _ _).total_pos
      (heat _ hs hp hq h)⟩
    linarith only [eq,t]

end Alloy
