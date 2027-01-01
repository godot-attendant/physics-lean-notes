module

public import Excision.Capacity

/-! When the information bound is tight, every successful policy has the same quiet calendar. -/

@[expose] public section

noncomputable section
namespace Excision

variable {p : Limits} {R E T d t r s W y : ℝ} {n : ℕ}

theorem frequent_iff (a : cost p ≤ p.cap) (q : ready p R E) (t0 : 0 ≤ T) :
    adaptive p n R E T ↔
    T ≤ (n:ℝ)*(width p R/cost p) ∧
    (T ≤ width p R/cost p ∨ p.dwell ≤ width p R/cost p) := by
  obtain ⟨_,b,c⟩ := fast_actuator p a (width p R) n
  have z := loss_split p
  rw [b,zero_add] at z
  rw [feasible_iff q t0,b,c,zero_mul,zero_add,z,and_iff_right (ready_room q),
    le_div_iff₀ (cost_pos p),le_div_iff₀ (cost_pos p),mul_comm T,mul_comm p.dwell]

theorem horizon_increment (p : Limits) (W : ℝ) (n : ℕ) :
    horizon p W (n+1)-horizon p W n = W/cost p * ratio p^n := by
  rw [geometric,geometric,countSum,Finset.sum_range_succ,countSum]
  ring

theorem exact_step (a : 0 < gain p)
    (b : cost p*d+loss p*(horizon p W (n+1)-d) ≤ W)
    (u : horizon p W (n+1)-d ≤ horizon p W n) :
    d = W/cost p * ratio p^n ∧ horizon p W (n+1)-d = horizon p W n := by
  have w := recurrence p n W
  unfold loss at b
  have h : horizon p W n ≤ horizon p W (n+1)-d := by
    apply le_of_mul_le_mul_left _ a
    linarith only [w,b]
  exact ⟨by linarith only [h,u,horizon_increment p W n],le_antisymm u h⟩

def winningStep (p : Limits) (n : ℕ) (R E T d : ℝ) (f : ℝ → ℝ) : Prop :=
  ready p R E ∧ slot p T d ∧ motion p E d f ∧ guards p R d f ∧
  ∀ H, compatible p R H → adaptive p n (H d) (f d) (T-d)

theorem winning_price {f : ℝ → ℝ} (h : winningStep p n R E T d f) :
    cost p*d+loss p*(T-d) ≤ width p R ∧ T-d ≤ horizon p (width p R) n := by
  obtain ⟨r,k,_,m,go⟩ := h
  have z := fast_need (necessity (go _ (surge_ok p r.1))) k.1.le
  have top := ((stage_iff r.1).mp m d k.1.le le_rfl).2
  exact ⟨by unfold width; linarith only [z,top],(necessity (go _ (quiet_ok p r.1))).2.2.2.1⟩

theorem quiet_rigidity {f : ℝ → ℝ} (a : 0 < gain p)
    (h : winningStep p n R E (horizon p (width p R) (n+1)) d f) :
    d = width p R/cost p * ratio p^n ∧
    horizon p (width p R) (n+1)-d = horizon p (width p R) n ∧
    f d = upper p R := by
  obtain ⟨u,v⟩ := exact_step a (winning_price h).1 (winning_price h).2
  obtain ⟨r,k,_,m,go⟩ := h
  have z := fast_need (necessity (go _ (surge_ok p r.1))) k.1.le
  have top := ((stage_iff r.1).mp m d k.1.le le_rfl).2
  have e := recurrence p n (width p R)
  have y := congrArg (gain p * ·) v
  unfold loss at z
  unfold width at e z y
  exact ⟨u,v,le_antisymm top (by linarith only [z,e,y])⟩

end Excision
