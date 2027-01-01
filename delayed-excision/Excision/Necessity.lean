module

public import Excision.Game

/-! A single early decision must survive two indistinguishable extremal continuations. -/

@[expose] public section

noncomputable section
namespace Excision

variable {p : Limits} {R E T d t r s W y : ℝ} {n : ℕ}

theorem initial_reserve (h : ready p R E)
    (top : y ≤ E+p.cap*d)
    (z : lower p R+cost p*d+loss p*(T-d) ≤ y) :
    loss p*T ≤ room p R E := by
  rcases le_total p.cap (cost p) with q|q
  · have l : loss p = cost p - p.cap := by rw [loss,gain,min_eq_left q]
    rw [l] at z ⊢
    unfold room
    linarith only [z,top]
  · have l : loss p = 0 := by rw [loss,gain,min_eq_right q,sub_self]
    rw [l,zero_mul]
    exact ready_room h

theorem fast_need (v : funded p (surge p R d) y (T-d) n) (h : 0 ≤ d) :
    lower p R+cost p*d+loss p*(T-d) ≤ y := by
  have z := v.2.1
  rw [room,surge_after p R h,lower_grows] at z
  linarith only [z]

theorem necessity (z : adaptive p n R E T) : funded p R E T n := by
  induction n generalizing R E T with
  | zero =>
    obtain ⟨h,rfl⟩ := z
    exact null_budget h 0
  | succ n ih =>
    rw [adaptive] at z
    obtain ⟨h,rfl|⟨d,f,k,g,m,go⟩⟩ := z
    · exact null_budget h _
    have h0 := k.1.le.trans k.2.1
    have a := ih (go _ (quiet_ok p h.1))
    have b := ih (go _ (surge_ok p h.1))
    have z := fast_need b k.1.le
    have cap := motion_cap g k.1.le
    have top := ((stage_iff h.1).mp m d k.1.le le_rfl).2
    have charge : cost p*d+loss p*(T-d) ≤ width p R := by
      unfold width
      linarith only [z,top]
    exact ⟨h,initial_reserve h cap z,
      ⟨h0,one_more charge a.2.2.2.1,slot_spacing k charge⟩⟩

end Excision
