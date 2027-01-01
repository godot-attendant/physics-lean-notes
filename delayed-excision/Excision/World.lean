module

public import Excision.Physical
public import Excision.Path

/-! Run every segment against one global mass function, without resetting the physical clock. -/

@[expose] public section

noncomputable section
namespace Excision

variable {p : Limits} {R E T d t r s W y : ℝ} {n : ℕ}

def realized (p : Limits) (F H : ℝ → ℝ) : List ℝ → ℝ → ℝ → ℝ → Prop
  | [], _,_,T => T=0
  | d::xs, y,E,T =>
    let v := velocity p (H y) E d
    slot p T d ∧ 0 ≤ v ∧ v ≤ p.cap ∧
    (∀ t, 0 ≤ t → t ≤ d →
      band p (H (y+p.lag+t)) (E+v*t) ∧
      0 < margin p ∧ margin p ≤ speed F (y+p.lag+t) (E+v*t) v) ∧
    realized p F H xs (y+d) (E+v*d) (T-d)

variable {H F : ℝ → ℝ} {xs : List ℝ}

theorem move_origin (j : linked F H) (y : ℝ) :
    linked (fun v => F (v+y)) (fun t => H (t+y)) := by
  intro t
  change F (t+H (t+y)+y) = H (t+y)
  rw [show t+H (t+y)+y = t+y+H (t+y) by ring,j]

theorem global_run (m : Trend (influx p.rate) F) (j : linked F H)
    (q : physicalPlan p xs (H y) E T) :
    realized p F H xs y E T ∧ trace p xs.length (H y) (H (y+T)) := by
  induction xs generalizing y E T with
  | nil =>
    rw [physicalPlan] at q
    rw [realized,List.length_nil,trace,q.2,add_zero]
    exact ⟨rfl,rfl⟩
  | cons d xs ih =>
    have w := (plan_equivalent _ _ _ _ _).mp q
    rw [fixedPlan] at w
    rw [physicalPlan] at q
    obtain ⟨r,a,_,k⟩ := q
    have l := advance m y
    have z := move_origin j y
    have e : H (0+y) = H y := by rw [zero_add]
    obtain ⟨v,b⟩ := k _ _ l z e
    rw [add_comm d y] at b
    obtain ⟨i,u⟩ := ih b
    obtain ⟨c,h⟩ := velocity_bounds r a.1
    refine ⟨⟨a,c,h,?_,i⟩,?_⟩
    · intro t ht td
      obtain ⟨s0,m0,m1⟩ := v t ht td
      rw [show y+p.lag+t = p.lag+t+y by ring]
      refine ⟨s0,m0,?_⟩
      unfold speed at m1 ⊢
      rw [show p.lag+t+y+(E+velocity p (H y) E d*t) =
        p.lag+t+segment p (H y) E d t+y by unfold segment; ring]
      exact m1
    · rw [List.length_cons,trace]
      refine ⟨d,_,fun t => H (t+y),a.1,w.2.2.2.1,
        (compatible_iff_mass _ _ _).mpr ⟨e,_,l,z⟩,?_⟩
      change trace p xs.length (H (d+y)) (H (y+T))
      rw [add_comm d y]
      rw [show y+d+(T-d)=y+T by ring] at u
      exact u

theorem one_world (q : funded p R E T n) :
    ∃ xs : List ℝ, xs.length ≤ n ∧ xs.sum = T ∧
      ∀ F H y, Trend (influx p.rate) F → linked F H → H y = R →
        realized p F H xs y E T ∧
        H (y+T)-critical p ≤ expansion p ^ xs.length * (R-critical p) := by
  obtain ⟨xs,k,s,z⟩ := physical_iff.mpr q
  refine ⟨xs,k,s,?_⟩
  rintro F H y m j rfl
  obtain ⟨u,v⟩ := global_run m j z
  exact ⟨u,trace_bound v⟩

end Excision
