module

public import Impulse.Basic

/-! One storage function serves all block lengths within a given window. -/

@[expose] public section

noncomputable section
namespace Impulse.Window

variable {m : ℕ}

def energy (B r : ℝ) (x y : V m) := Q x + B*r*Q y
def loss (B r p n : ℝ) (y d : V m) :=
  n*(2*p - (B+2*r))*Q d + n*r*Q (y-d) + (B-n)*((n-r)*Q d + r*Q y)

theorem balance (B r p n : ℝ) (x y d : V m) :
    energy B r (advance n x d) d + loss B r p n y d +
      2*n*(dot (sample r x y) d - p*Q d) = energy B r x y := by
  simp only [energy, loss, advance, sample, norm_sub, norm_scale, dot_addL,
    dot_scaleL, dot_scaleR]
  ring

theorem loss_bound {B r p n : ℝ} (y d : V m)
    (hr : 0 ≤ r) (hn : r ≤ n) (hB : n ≤ B) :
    n*(2*p - (B+2*r))*Q d ≤ loss B r p n y d := by
  have h0 := hr.trans hn
  have h1 := sub_nonneg.mpr hn
  have h2 := sub_nonneg.mpr hB
  have hy := norm_nonneg y
  have hd := norm_nonneg d
  have hz := norm_nonneg (y-d)
  unfold loss
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity)

theorem dissipates {B r p n : ℝ} {x y d : V m}
    (hr : 0 ≤ r) (hn : r ≤ n) (hB : n ≤ B) (hd : Passive p (sample r x y) d) :
    energy B r (advance n x d) d + n*(2*p-(B+2*r))*Q d ≤ energy B r x y := by
  have a := loss_bound (p := p) y d hr hn hB
  have b := mul_nonneg (mul_nonneg (show (0:ℝ) ≤ 2 by norm_num) (hr.trans hn))
    (sub_nonneg.mpr hd)
  linarith only [a, b, balance B r p n x y d]

theorem upper {B r : ℝ} (x y : V m) (hr : 0 ≤ r) (hB : 0 ≤ B) :
    Q x ≤ energy B r x y :=
  le_add_of_nonneg_right (mul_nonneg (mul_nonneg hB hr) (norm_nonneg _))

theorem ledger {B r p : ℝ} {n : ℕ → ℝ} {x y : ℕ → V m}
    (hr : 0 ≤ r) (hn : ∀ k, r ≤ n k) (hB : ∀ k, n k ≤ B)
    (hd : ∀ k, Passive p (sample r (x k) (y k)) (y (k+1)))
    (hm : Moves n x y) (K : ℕ) :
    energy B r (x K) (y K) + (2*p-(B+2*r)) *
        ∑ k ∈ Finset.range K, n k * Q (y (k+1)) ≤ energy B r (x 0) (y 0) := by
  induction K with
  | zero => simp
  | succ k ih =>
    rw [hm k, Finset.sum_range_succ]
    linarith only [ih, dissipates hr (hn k) (hB k) (hd k)]

theorem bounded {B r p : ℝ} {n : ℕ → ℝ} {x y : ℕ → V m}
    (hr : 0 ≤ r) (hn : ∀ k, r ≤ n k) (hB : ∀ k, n k ≤ B)
    (hp : B+2*r ≤ 2*p)
    (hd : ∀ k, Passive p (sample r (x k) (y k)) (y (k+1)))
    (hm : Moves n x y) (K : ℕ) :
    Q (x K) ≤ energy B r (x 0) (y 0) := by
  have hy : 0 ≤ ∑ k ∈ Finset.range K, n k * Q (y (k+1)) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hr.trans (hn i)) (norm_nonneg _)
  exact (upper _ _ hr ((hr.trans (hn 0)).trans (hB 0))).trans
    ((le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hp) hy)).trans
      (ledger hr hn hB hd hm K))

theorem physical_window (M F B r h L : ℝ) (hM : 0 < M) (hF : 0 < F)
    (hr : 2*r*(M+F)=F) :
    (B+2*r)*(h*(1/M+1/F)*L) = h*L*((B+1)/M+B/F) := by
  field_simp
  linear_combination h*L*hr

end Impulse.Window
