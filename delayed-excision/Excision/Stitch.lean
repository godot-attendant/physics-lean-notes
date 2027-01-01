module

public import Excision.Extend
public import Excision.Threshold
public import Excision.Flow

/-! A single global mass realizing the fastest subthreshold drift. -/

@[expose] public section

noncomputable section
namespace Excision

variable {p : Limits} {R E T d t r s W y : ℝ} {n : ℕ}

variable {k g x a b z : ℝ} {h : ℝ → ℝ} {forward : Prop}


inductive Built (k g : ℝ) : (ℝ → ℝ) → ℝ → Prop
  | piece {h : ℝ → ℝ} {t : ℝ} :
      Arc k g True h t → Built k g (fun x => h (pin t x)) t
  | pair {H J : ℝ → ℝ} {t s : ℝ} : Built k g H t → Built k g J s →
      J 0 = H t → Built k g (join H J t) (t+s)

theorem build_history (q : Passage k g True R y T) (b : 0 < g) :
    0 ≤ T ∧ ∃ H, Built k g H T ∧ Trend g H ∧ H 0 = R ∧ H T = y := by
  induction q with
  | @leg h T z =>
    refine ⟨z.duration,_,Built.piece z,extended z b,?_,?_⟩
    · exact congrArg h (pin_fixed ⟨le_rfl,z.duration⟩)
    · exact congrArg h (pin_fixed ⟨z.duration,le_rfl⟩)
  | @chain R x y t s _ _ l m =>
    obtain ⟨t0,H,u,v,f,a⟩ := l
    obtain ⟨s0,J,w,z,i,j⟩ := m
    have glue := i.trans a.symm
    refine ⟨add_nonneg t0 s0,_,Built.pair u w glue,join_trend v z glue,
       (join_past H J t0).trans f,?_⟩
    rw [join_future glue (show t ≤ t+s by linarith),add_sub_cancel_left,j]

theorem physical_hit (a : 0 < k) (e : 0 < E) (r : 0 < R)
    (l : R ≤ E/p.lo) (u : E ≤ p.hi*R) :
    let D := firstHit k p.rate R (E/p.lo)
    ∃ F H, Built k p.rate H D ∧ Trend (influx p.rate) F ∧ linked F H ∧
      H 0 = R ∧ H D = E/p.lo ∧
      ∀ t, 0 ≤ t → t ≤ D → band p (H t) E ∧ 0 < margin p ∧ margin p ≤ speed F t E 0 := by
  intro D
  obtain ⟨_,H,w,z,h,m⟩ := build_history (sharp_hit a p.growing r l) p.growing
  obtain ⟨F,f,j⟩ := physical_mass z
  refine ⟨F,H,w,f,j,h,m,?_⟩
  intro t ht td
  have b : E ≤ p.hi*H t := u.trans (mul_le_mul_of_nonneg_left (h ▸ z.mono ht) (hi_pos p).le)
  have c := (le_div_iff₀ p.positive).mp ((z.mono td).trans_eq m)
  exact ⟨⟨by linarith only [c],b⟩,flow_bound f j e b le_rfl⟩

end Excision
