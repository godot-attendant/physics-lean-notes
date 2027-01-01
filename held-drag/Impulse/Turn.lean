module

public import Impulse.Orbit

/-! An explicit sequence of two-axis drags. All entries are rational.
T scales both coordinates by the same factor as it turns the basis. -/

@[expose] public section

noncomputable section
namespace Impulse.Example

open Resistance Orbit

def a : ℝ := 102/55
def b : ℝ := 74/55
def r : ℝ := 5/11

def T : Plane → Plane := spin (1/2) 1
def back : Plane → Plane := spin (2/5) (-4/5)
def G (v : Plane) : Plane :=
  ![5/112 * (43*v 0 - 6*v 1),5/112 * (-6*v 0 + 8*v 1)]

def base : ℕ → Plane
  | 0 => ![-70/55,24/55]
  | k+1 => spin (-3/5) (4/5) (base k)

def K (k : ℕ) := drag a (base k 0) (base k 1)
def lab : ℕ → Plane → Plane
  | 0 => id
  | k+1 => fun z => T (lab k z)

theorem scale (x : Plane) : Q (T x) = (5/4)*Q x := by
  rw [T,spin_norm]
  ring

theorem cancel (x : Plane) : T (back x) = x := by
  funext i
  fin_cases i <;> simp [T,back,spin] <;> ring

theorem lab_norm (x : Plane) (k : ℕ) : Q (lab k x) = (5/4)^k * Q x := by
  induction k with
  | zero => simp [lab]
  | succ k ih =>
    rw [lab,scale,ih,pow_succ]
    ring

theorem lab_linear (x y : Plane) (d : ℝ) (k : ℕ) :
    lab k (x+d • y) = lab k x + d • lab k y := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [lab,ih]
    funext i
    fin_cases i <;> simp [T,spin] <;> ring

theorem lab_back (x : Plane) (k : ℕ) :
    lab (k+1) (back x) = lab k x := by
  induction k with
  | zero => exact cancel x
  | succ k ih => exact congrArg T ih

theorem fixed_spectrum (k : ℕ) : Spectrum a (b^2) (K k) := by
  refine ⟨base k 0,base k 1,?_,rfl⟩
  rw [←q2]
  induction k with
  | zero => norm_num [base,q2,b]
  | succ k ih =>
    rw [base,spin_norm,ih]
    ring

theorem eigenvalues :
    (a-b)⁻¹ = 55/28 ∧ (a+b)⁻¹ = 5/16 := by norm_num [a,b]

theorem generator (x : Plane) : K 0 x = G x := by
  funext i
  fin_cases i <;> simp [K,base,drag,a,reflect,G] <;> ring

theorem covariance (u v : ℝ) (x : Plane) :
    drag a ((-3*u-4*v)/5) ((4*u-3*v)/5) (T x) = T (drag a u v x) := by
  have he : ((-3*u-4*v)/5)^2 + ((4*u-3*v)/5)^2 = u^2+v^2 := by ring
  unfold drag
  rw [he]
  funext i
  fin_cases i <;> simp [T,spin,reflect] <;> ring

theorem conjugate (k : ℕ) (z : Plane) : K (k+1) (T z) = T (K k z) := by
  have he : base (k+1) =
      ![(-3*base k 0-4*base k 1)/5,(4*base k 0-3*base k 1)/5] := by
    rw [base]
    funext i
    fin_cases i <;> simp [spin] <;> ring
  unfold K
  rw [he]
  exact covariance _ _ _

theorem common_frame (z : Plane) (k : ℕ) : K k (lab k z) = lab k (G z) := by
  induction k with
  | zero => exact generator z
  | succ k ih =>
    change K (k+1) (T (lab k z)) = T (lab k (G z))
    rw [conjugate,ih]

theorem passive (k : ℕ) (z : Plane) :
    Passive (28/55) z (K k z) := by
  have hs := sector (b := b) (fixed_spectrum k) le_rfl (by norm_num [a,b]) z
  rw [show (28/55:ℝ) = a-b by norm_num [a,b]]
  exact hs.passive (by norm_num [b])

theorem dissipation (k : ℕ) {z : Plane} (hz : z ≠ 0) : 0 < dot z (K k z) :=
  positive (b := b) (fixed_spectrum k) le_rfl (by norm_num [b])
    (by norm_num [a,b]) hz

end Impulse.Example
