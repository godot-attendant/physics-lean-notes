module

public import Sky.Basic

/-! Testing a local prediction residual against a remote point. -/

@[expose] public section

noncomputable section
namespace Sky

variable {a b c d x y z u v h r s t J : ℝ} {A B K : ℝ → ℝ} {m n i j : ℕ}

variable {U : Fin n → Dir} {w : Fin n → ℝ} {p q : Dir}

/-- Covariance of an interpolation residual with one observation. -/
def errorRow (K : ℝ → ℝ) (U : Fin n → Dir) (w : Fin n → ℝ) (p q : Dir) :=
  K (ip p q) - ∑ i, w i * K (ip (U i) q)

/-- Variance with coefficients -h w on the nodes, h on p and 1 on q. -/
def panel (K : ℝ → ℝ) (U : Fin n → Dir) (w : Fin n → ℝ) (p q : Dir) (h : ℝ) :=
  K 1 + 2*h*errorRow K U w p q +
    h^2*(errorRow K U w p p - ∑ i, w i * errorRow K U w p (U i))

def Panels (n : ℕ) (K : ℝ → ℝ) :=
  ∀ (U : Fin n → Dir) (w : Fin n → ℝ) (p q : Dir) (h : ℝ), 0 ≤ panel K U w p q h

theorem zero_row (e : Panels n K) (k : errorRow K U w p p = 0)
    (t : ∀ i, errorRow K U w p (U i) = 0) (q : Dir) : errorRow K U w p q = 0 := by
  by_contra z
  have v := e U w p q ((-K 1-1)/(2*errorRow K U w p q))
  have r : 2*((-K 1-1)/(2*errorRow K U w p q))*errorRow K U w p q = -K 1-1 := by
    field_simp
  simp only [panel,k,t,mul_zero,Finset.sum_const_zero,sub_zero,add_zero,r] at v
  linarith only [v]

theorem row_congr (h : K (ip p q) = A (ip p q))
    (t : ∀ i, K (ip (U i) q) = A (ip (U i) q)) :
    errorRow K U w p q = errorRow A U w p q := by
  simp only [errorRow,h,t]

theorem propagate (e : Panels n K) (f : ∀ x, errorRow A U w p x = 0)
    (h1 : K 1 = A 1)
    (h2 : ∀ i, K (ip (U i) p) = A (ip (U i) p))
    (h3 : ∀ i j, K (ip (U i) (U j)) = A (ip (U i) (U j)))
    (h4 : ∀ i, K (ip (U i) q) = A (ip (U i) q)) : K (ip p q) = A (ip p q) := by
  have m : errorRow K U w p p = 0 :=
    (row_congr (by rwa [ip_self]) h2).trans (f p)
  have b (i : Fin n) : errorRow K U w p (U i) = 0 :=
    (row_congr (by rw [ip_symm];exact h2 i) (fun j => h3 j i)).trans (f _)
  have j := zero_row e m b q
  simp only [errorRow,h4] at j
  exact (sub_eq_zero.mp j).trans (sub_eq_zero.mp (f q)).symm

end Sky
