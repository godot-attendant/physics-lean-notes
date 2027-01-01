module

public import Impulse.Basic

/-! Two half velocity increments bracket each free drift.
The cached increment is replaced at the force stage. -/

@[expose] public section

noncomputable section
namespace Impulse.Stages

variable {m : ℕ}

structure Body (m : ℕ) where
  pos : V m
  vel : V m
  cache : V m

def mid (b : Body m) := b.vel + (1/2 : ℝ) • b.cache
def tick (h : ℝ) (b : Body m) (force : V m) : Body m :=
  ⟨b.pos + h • mid b, mid b + (1/2 : ℝ) • force, force⟩

def run (h : ℝ) (b : Body m) (f : V m) : ℕ → Body m
  | 0 => b
  | k+1 => tick h (run h b f k) f

theorem mid_tick (h : ℝ) (b : Body m) (f : V m) :
    mid (tick h b f) = mid b + f := by
  funext i
  simp [mid, tick]
  ring

theorem mid_run (h : ℝ) (b : Body m) (f : V m) (k : ℕ) :
    mid (run h b f k) = mid b + (k:ℝ) • f := by
  induction k with
  | zero => simp [run]
  | succ k ih =>
    rw [run, mid_tick, ih]
    funext i
    simp
    ring

theorem cached (h : ℝ) (b : Body m) (f : V m) (k : ℕ) :
    (run h b f (k+1)).cache = f := rfl

theorem integer_velocity (h : ℝ) (b : Body m) (f : V m) (k : ℕ) :
    (run h b f (k+1)).vel = mid b + ((k:ℝ)+1/2) • f := by
  change mid (run h b f k) + (1/2 : ℝ) • f = _
  rw [mid_run]
  funext i
  simp
  ring

theorem position (h : ℝ) (b : Body m) (f : V m) (k : ℕ) :
    (run h b f k).pos =
      b.pos + (h*k) • mid b + (h*(k:ℝ)*(k-1)/2) • f := by
  induction k with
  | zero => simp [run]
  | succ k ih =>
    change (run h b f k).pos + h • mid (run h b f k) = _
    rw [mid_run, ih]
    funext i
    simp
    ring

def kick (r : ℝ) (d : V m) := (-2*r) • d
def fluid (r n : ℝ) (u d : V m) := u + (n*(1-2*r)) • d

theorem sampled_slip (b : Body m) (r : ℝ) (y u : V m) (hc : b.cache = kick r y) :
    b.vel - u = sample r (mid b - u) y := by
  funext i
  simp [sample, mid, hc, kick]
  ring

theorem block (h r : ℝ) (b : Body m) (u d : V m) (k : ℕ) :
    mid (run h b (kick r d) k) - fluid r k u d =
      advance k (mid b - u) d := by
  rw [mid_run]
  funext i
  simp [fluid, kick, advance]
  ring

def momentum (M F : ℝ) (v u : V m) := M • v + F • u

theorem conserved (h r M F : ℝ) (b : Body m) (u d : V m) (k : ℕ)
    (hr : 2*r*(M+F) = F) :
    momentum M F (mid (run h b (kick r d) k)) (fluid r k u d) =
      momentum M F (mid b) u := by
  rw [mid_run]
  funext i
  simp only [momentum, fluid, kick, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination -(k:ℝ) * d i * hr

theorem defect (h r M F : ℝ) (b : Body m) (u y d : V m) (k : ℕ)
    (hr : 2*r*(M+F) = F) (hc : b.cache = kick r y) :
    momentum M F (run h b (kick r d) (k+1)).vel (fluid r (k+1:ℕ) u d) -
      momentum M F b.vel u = (M*r) • (d-y) := by
  rw [integer_velocity]
  funext i
  simp only [momentum, mid, fluid, kick, hc, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, Nat.cast_add, Nat.cast_one]
  linear_combination -((k:ℝ)+1) * d i * hr

end Impulse.Stages
