module

public import Probe.ActiveBands
public import Probe.Holes

/-! The common-bath phase boundary includes the equality case. -/

@[expose] public section

noncomputable section
namespace Probe

variable {a b c d x y z u v h r s t l m k p q g j A B C D U V : ℝ}

variable {P Q : Process}

theorem around (l : a < r) (w : r < b) (v : 0 < cut P Q r) :
    ∃ i j, a < i ∧ i < r ∧ r < j ∧ j < b ∧ 0 < cut P Q i ∧ 0 < cut P Q j := by
  have k : Continuous (cut P Q) := by unfold cut zz aa dd lin;fun_prop
  have m : IsOpen {t | 0 < cut P Q t} := isOpen_lt continuous_const k
  obtain ⟨c,d,⟨g,h⟩,f⟩ := mem_nhds_iff_exists_Ioo_subset.mp (m.mem_nhds v)
  obtain ⟨i,s,t⟩ := exists_between (max_lt l g)
  obtain ⟨j,u,z⟩ := exists_between (lt_min w h)
  exact ⟨i,j,(max_lt_iff.mp s).1,t,u,(lt_min_iff.mp z).1,
    f ⟨(max_lt_iff.mp s).2,t.trans h⟩,f ⟨g.trans u,(lt_min_iff.mp z).2⟩⟩

theorem Bath.missing (h : Bath p u v) :
    ¬ live p u v (firstHole u v) ∧ ¬ live p u v (lastHole u v) := by
  rw [h.character,h.character]
  exact ⟨fun k => k.2.1 rfl,fun k => k.2.2 rfl⟩

theorem Bath.right_pair (h : Bath p u v) :
    ∃ i j, 1/2 < i ∧ i < lastHole u v ∧ lastHole u v < j ∧ j < 1 ∧
      live p u v i ∧ live p u v j := by
  obtain ⟨k,l,m,n⟩ := h.positions
  obtain ⟨i,j,a,b,c,d,e,f⟩ := around m n h.last_inside
  exact ⟨i,j,a,b,c,d,(h.character i).mpr ⟨e,(l.trans a).ne',b.ne⟩,
    (h.character j).mpr ⟨f,(l.trans (m.trans c)).ne',c.ne'⟩⟩

theorem Bath.two (h : Bath p u v) : TwoActive (damp p u) (damp p v) := by
  obtain ⟨i,j,a,b,c,d,e,f⟩ := h.right_pair
  exact ⟨i,lastHole u v,j,by linarith only [a],b,c,d.le,e,h.missing.2,f⟩

theorem Bath.more (h : Bath p u v) (w : 1 < p*(1+u*v)) :
    ThreeActive (damp p u) (damp p v) := by
  obtain ⟨k,l,m,n⟩ := h.positions
  obtain ⟨i,j,a,b,c,d,e,f⟩ := around k l (h.transition.mpr w)
  obtain ⟨_,s,_,_,o,z,_,t⟩ := h.right_pair
  exact ⟨i,firstHole u v,j,lastHole u v,s,a.le,b,c,d.trans m,o,z.le,
    (h.character i).mpr ⟨e,b.ne,(b.trans (l.trans m)).ne⟩,h.missing.1,
    (h.character j).mpr ⟨f,c.ne',(d.trans m).ne⟩,h.missing.2,t⟩

theorem Bath.count (h : Bath p u v) :
    ThreeActive (damp p u) (damp p v) ↔ 1 < p*(1+u*v) := by
  refine ⟨?_,h.more⟩
  rintro ⟨a,b,c,d,e,i,j,k,l,m,n,x,w,y,z,t⟩
  have A : Unit a := ⟨i,by linarith⟩
  have E : Unit e := ⟨by linarith,n⟩
  have f {r : ℝ} (q : a < r) (u : r < e) := no_other_gap h.laws.1 h.laws.2 A E q u x t
  obtain ⟨g,s⟩ := f j (by linarith) w
  obtain ⟨r,o⟩ := f (by linarith : a < d) m z
  rw [h.first_zero,h.last_zero] at s o
  apply h.transition.mp
  rcases s with s|s
  · rwa [← s]
  rcases o with o|o
  · rwa [← o]
  exact (ne_of_lt (k.trans l) (s.trans o.symm)).elim

theorem Bath.classification (h : Bath p u v) :
    TwoActive (damp p u) (damp p v) ∧ ¬ FourActive (damp p u) (damp p v) ∧
      (ThreeActive (damp p u) (damp p v) ↔ 1 < p*(1+u*v)) :=
  ⟨h.two,no_four_active h.laws.1 h.laws.2,h.count⟩

end Probe
