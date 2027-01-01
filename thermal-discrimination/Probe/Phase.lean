module

public import Probe.Warm

/-! Both resources have the same two-to-three transition but the windows differ when cold. -/

@[expose] public section

noncomputable section
namespace Probe

variable {a b c d x y z u v h r s t l m k p q g j A B C D U V : ℝ}

def TwoWindows (P Q : Process) :=
  ∃ a b c : ℝ, 0 ≤ a ∧ a<b ∧ b<c ∧ c ≤ 1 ∧ Win P Q a ∧ ¬ Win P Q b ∧ Win P Q c

theorem neighbors {F : ℝ → Prop} (o : IsOpen {t | F t}) (l : a < r) (w : r < b) (v : F r) :
    ∃ i j, a < i ∧ i < r ∧ r < j ∧ j < b ∧ F i ∧ F j := by
  obtain ⟨c,d,⟨g,h⟩,f⟩ := mem_nhds_iff_exists_Ioo_subset.mp (o.mem_nhds v)
  obtain ⟨i,s,t⟩ := exists_between (max_lt l g)
  obtain ⟨j,u,z⟩ := exists_between (lt_min w h)
  exact ⟨i,j,(max_lt_iff.mp s).1,t,u,(lt_min_iff.mp z).1,
    f ⟨(max_lt_iff.mp s).2,t.trans h⟩,f ⟨g.trans u,(lt_min_iff.mp z).2⟩⟩

theorem Bath.local_free (h : Bath p u v) :
    ∃ i j, 1/2 < i ∧ i < lastHole u v ∧ lastHole u v < j ∧ j < 1 ∧
      freeAt p u v i ∧ freeAt p u v j := by
  obtain ⟨_,l,m,n⟩ := h.positions
  have k : Continuous (cut (damp p u) (damp p v)) := by unfold cut zz aa dd lin;fun_prop
  have w : Continuous (lineD p u v) := by unfold lineD dd lin;fun_prop
  have q : Continuous (pol u v) := by unfold pol;fun_prop
  obtain ⟨i,j,a,b,c,d,⟨e,f⟩,⟨s,t⟩⟩ := neighbors
    (F:=fun r => 0 < cut (damp p u) (damp p v) r ∧ lineD p u v r < pol u v r)
    ((isOpen_lt continuous_const k).inter (isOpen_lt w q)) m n ⟨h.last_inside,h.away⟩
  refine ⟨i,j,a,b,c,d,?_,?_⟩
  · rw [h.free,h.character]
    exact ⟨⟨e,(l.trans a).ne',b.ne⟩,f.trans_le (le_abs_self _)⟩
  · rw [h.free,h.character]
    exact ⟨⟨s,(l.trans (m.trans c)).ne',c.ne'⟩,t.trans_le (le_abs_self _)⟩

theorem Bath.blocked (h : Bath p u v) :
    ¬ freeAt p u v (firstHole u v) ∧ ¬ freeAt p u v (lastHole u v) :=
  ⟨fun w => h.missing.1 ((h.free _).mp w).1,fun w => h.missing.2 ((h.free _).mp w).1⟩

theorem Bath.free_count (h : Bath p u v) :
    ThreeWindows (damp p u) (damp p v) ↔ 1 < p*(1+u*v) := by
  constructor
  · rintro ⟨a,b,c,d,e,i,j,k,l,m,n,x,w,y,z,t⟩
    by_contra! s
    exact s.not_gt (h.count.mp ⟨a,b,c,d,e,i,j,k,l,m,n,(h.same s _).mp x,
      (h.same s _).not.mp w,(h.same s _).mp y,(h.same s _).not.mp z,(h.same s _).mp t⟩)
  · intro w
    obtain ⟨i,j,a,b,c,d,e,f⟩ := h.local_free
    obtain ⟨m,n,t⟩ := h.early_win w
    exact ⟨touchAt p u v,firstHole u v,i,lastHole u v,j,m.le,n,
      h.positions.2.1.trans a,b,c,d.le,t,h.blocked.1,e,h.blocked.2,f⟩

theorem Bath.diagram (h : Bath p u v) :
    TwoWindows (damp p u) (damp p v) ∧ ¬ FourWindows (damp p u) (damp p v) ∧
      (ThreeWindows (damp p u) (damp p v) ↔ 1 < p*(1+u*v)) := by
  obtain ⟨i,j,a,b,c,d,e,f⟩ := h.local_free
  exact ⟨⟨i,lastHole u v,j,by linarith only [a],b,c,d.le,e,h.blocked.2,f⟩,
    at_most_three h.laws.1 h.laws.2,h.free_count⟩

end Probe
