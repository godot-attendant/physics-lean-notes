module

public import Sky.Basic

/-! Two centered differences, their projected covariance and the effect of a transverse split. -/

@[expose] public section

noncomputable section
namespace Sky

variable {a b c d x y z u v h r s t J : ℝ} {A B K : ℝ → ℝ} {m n i j : ℕ}

def difference (K : ℝ → ℝ) (p q r s : Dir) :=
  K (ip p r) - K (ip p s) - K (ip q r) + K (ip q s)

/-- Variance per unit coefficient norm of the contrast (1,-1,-t,t) when t²=1. -/
def cost (K : ℝ → ℝ) (X : Quad) (t : ℝ) :=
  (difference K X.p X.q X.p X.q -
    t*difference K X.p X.q X.r X.s -
    t*difference K X.r X.s X.p X.q +
    t^2*difference K X.r X.s X.r X.s)/4

def signal (A B : ℝ → ℝ) (c h t : ℝ) :=
  A 1-A (closeDot h)-t*(A (sameDot c h)-B (crossDot c h))

def ValidContrasts (K : ℝ → ℝ) := ∀ X t, 0 ≤ cost K X t

theorem cost_formula {X : Quad} (p : Shape c h X) (o : Offset c h) (e : t^2 = 1)
    (A B : ℝ → ℝ) : cost (switch c A B) X t = signal A B c h t := by
  unfold cost difference signal
  rw [ip_self,ip_self,ip_self,ip_self,ip_symm X.q X.p,ip_symm X.r X.p,
    ip_symm X.s X.p,ip_symm X.r X.q,ip_symm X.s X.q,ip_symm X.s X.r]
  simp only [p.pq,p.rs,p.pr,p.qs,p.ps,p.qr,switch,ite_eq_left o.right.le,
    ite_eq_left o.close.le,ite_eq_left o.same.le,ite_eq_right o.cross.not_ge,e]
  ring

theorem negative {X : Quad} (p : Shape c h X) (o : Offset c h) (e : t^2 = 1)
    (q : signal A B c h t < 0) : ¬ ValidContrasts (switch c A B) := by
  intro v
  exact q.not_ge ((cost_formula p o e A B).symm ▸ v X t)

theorem at_limit (A B : ℝ → ℝ) (c t : ℝ) :
    signal A B c 0 t = -(t*(A c-B c)) := by
  simp [signal,closeDot,sameDot,crossDot]

theorem continuous_signal (a : Continuous A) (b : Continuous B) (c t : ℝ) :
    Continuous (fun h => signal A B c h t) :=
  (continuous_const.sub (a.comp (continuous_const.sub (continuous_id.const_mul 2)))).sub
    (((a.comp (continuous_const.add (continuous_id.const_mul (1-c)))).sub
      (b.comp (continuous_const.sub (continuous_id.const_mul (1+c))))).const_mul _)

theorem choose_orientation (x : ℝ) : ∃ t : ℝ, t^2 = 1 ∧ t*x = |x| := by
  rcases le_total 0 x with h|h
  · exact ⟨1,one_pow _,by rw [one_mul,abs_of_nonneg h]⟩
  · exact ⟨-1,by norm_num,by rw [neg_one_mul,abs_of_nonpos h]⟩

theorem split_negative (a : Continuous A) (b : Continuous B) (q : Boundary c)
    (j : s < |A c-B c|) (z : 0 < u) :
    ∃ h X t, Offset c h ∧ h < u ∧ Shape c h X ∧ Balanced X ∧ t^2 = 1 ∧
      cost (switch c A B) X t < -s := by
  obtain ⟨t,e,v⟩ := choose_orientation (A c-B c)
  have d : 0 < |A c-B c|-s := sub_pos.mpr j
  obtain ⟨δ,p,hd⟩ := Metric.continuous_iff.mp (continuous_signal a b c t) 0 _ d
  have g : 0 < min (min u δ) ((1-c)/2) :=
    lt_min (lt_min z p) (half_pos (sub_pos.mpr q.right))
  obtain ⟨h,hz,hw⟩ := exists_between g
  obtain ⟨e1,e2⟩ := lt_min_iff.mp hw
  obtain ⟨e3,e4⟩ := lt_min_iff.mp e1
  have o : Offset c h := ⟨q,hz,by linarith only [e2]⟩
  obtain ⟨X,k,vx⟩ := transverse o
  refine ⟨h,X,t,o,e3,k,vx,e,?_⟩
  have w := hd h (by simpa [Real.dist_eq,abs_of_pos hz] using e4)
  rw [Real.dist_eq,at_limit,v] at w
  rw [cost_formula k o e]
  linarith only [(abs_lt.mp w).2]

theorem jump_forbids (a : Continuous A) (b : Continuous B) (q : Boundary c)
    (j : A c ≠ B c) : ¬ ValidContrasts (switch c A B) := by
  obtain ⟨_,X,t,_,_,_,_,_,v⟩ := split_negative a b q
    (abs_pos.mpr (sub_ne_zero.mpr j)) zero_lt_one
  exact fun w => by linarith only [w X t,v]

end Sky
