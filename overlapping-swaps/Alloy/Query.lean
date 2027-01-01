module

public import Alloy.Square

/-! An information bound from a common unqueried subdistribution. -/

@[expose] public section

noncomputable section
namespace Alloy

variable {a b c d x y z w u v h r s t f g p q l j k m n A B C D L H U V W : ℝ}

def Below (v w : Four) := v.a ≤ w.a ∧ v.b ≤ w.b ∧ v.c ≤ w.c ∧ v.d ≤ w.d

def shared (u v l h : ℝ) : Four := ⟨1-u-v+l,u-h,v-h,l⟩
def residual (l h t : ℝ) : Four := ⟨t-l,h-t,h-t,t-l⟩

theorem query_lower {z : Four} (h0 : Below z (row 1 u v l)) (h1 : Below z (row 1 u v h)) :
    2*(h-l) ≤ 1-z.total := by
  simp only [Below,row,Four.total] at *
  linarith

theorem common_mass (u v l h : ℝ) : 1-(shared u v l h).total=2*(h-l) := by
  simp only [Four.total,shared]
  ring

theorem queried_mass (l h t : ℝ) : (residual l h t).total=2*(h-l) := by
  simp only [Four.total,residual]
  ring

theorem shared_valid (ha : allowed 1 u v l) (hb : allowed 1 u v h) :
    Nonnegative (shared u v l h) := by
  rw [←row_valid] at ha hb
  exact ⟨ha.1,hb.2.1,hb.2.2.1,ha.2.2.2⟩

theorem residual_valid (hl : l ≤ t) (hh : t ≤ h) :
    Nonnegative (residual l h t) :=
  ⟨sub_nonneg.mpr hl,sub_nonneg.mpr hh,sub_nonneg.mpr hh,sub_nonneg.mpr hl⟩

def sum4 (x y : Four) : Four := ⟨x.a+y.a,x.b+y.b,x.c+y.c,x.d+y.d⟩

theorem split_row (u v l h t : ℝ) : sum4 (shared u v l h) (residual l h t) = row 1 u v t := by
  simp only [sum4,shared,residual,row,Four.mk.injEq]
  exact ⟨by ring,by ring,by ring,by ring⟩

theorem below_row (u v : ℝ) (hl : l ≤ t) (hh : t ≤ h) :
    Below (shared u v l h) (row 1 u v t) :=
  ⟨add_le_add le_rfl hl,sub_le_sub_left hh _,sub_le_sub_left hh _,hl⟩

theorem query_attained (ha : allowed 1 u v l) (hb : allowed 1 u v h) :
    ∃ z, Nonnegative z ∧ 1-z.total=2*(h-l) ∧
      ∀ t : ℝ, l ≤ t → t ≤ h → Below z (row 1 u v t) ∧
      ∃ y, Nonnegative y ∧ y.total=2*(h-l) ∧ sum4 z y=row 1 u v t := by
  refine ⟨shared u v l h,shared_valid ha hb,common_mass u v l h,?_⟩
  intro t ht ht'
  exact ⟨below_row u v ht ht',residual l h t,residual_valid ht ht',
    queried_mass l h t,split_row u v l h t⟩

end Alloy
