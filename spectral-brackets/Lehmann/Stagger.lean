module

public import Lehmann.Sharp
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Semiring

/-! An exact deterministic guarantee for K evenly staggered meshes. -/

@[expose] public section

noncomputable section
namespace Lehmann

variable {A B w t L R g m h u v : ℝ} {n : ℕ}

variable {a b p : ℝ} {k : ℕ}

def hits (p a b : ℝ) (k : ℕ) :=
  ∀ u : ℝ, 0 ≤ u → u < p → ∃ j : ℕ, j < k ∧ a < u+j*p ∧ u+j*p < b

theorem find_shift (hp : 0 < p) (ha : 0 ≤ a) (hb : b ≤ k*p) (hw : p < b-a) :
    hits p a b k := by
  intro u hu h
  have aux (j : ℕ) (l : a < u+j*p) (r : u+j*p < b) :
      j < k ∧ a < u+j*p ∧ u+j*p < b := by
    have hj : (j:ℝ) < k := lt_of_mul_lt_mul_right (by linarith) hp.le
    exact ⟨by exact_mod_cast hj,l,r⟩
  rcases lt_or_ge a u with h1|h1
  · exact ⟨0,aux 0 (by simpa) (by simp;linarith)⟩
  let i := ⌊(a-u)/p⌋₊
  have hi : (i:ℝ)*p ≤ a-u :=
    (le_div_iff₀ hp).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr h1) hp.le))
  have hj : a-u < ((i:ℝ)+1)*p := (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one _)
  exact ⟨i+1,aux (i+1) (by push_cast;linarith) (by push_cast;linarith)⟩

theorem blocked_shift (hp : 0 < p) (ha : 0 ≤ a) (hw : b-a ≤ p) (k : ℕ) :
    ¬ hits p a b k := by
  let i := ⌊a/p⌋₊
  have hi : (i:ℝ)*p ≤ a := (le_div_iff₀ hp).mp (Nat.floor_le (div_nonneg ha hp.le))
  have hj : a < ((i:ℝ)+1)*p := (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one _)
  intro z
  obtain ⟨j,_,l,r⟩ := z (a-i*p) (sub_nonneg.mpr hi) (by linarith)
  have lt : (i:ℝ) < j := lt_of_mul_lt_mul_right (by linarith) hp.le
  have step : i+1 ≤ j := Nat.succ_le_of_lt (by exact_mod_cast lt)
  have step' : (i:ℝ)+1 ≤ j := by exact_mod_cast step
  linarith [mul_le_mul_of_nonneg_right step' hp.le]

def staggered (s : Spectrum A B w n) (h p : ℝ) (k : ℕ) :=
  ∀ u : ℝ, 0 ≤ u → u < p → ∃ j : ℕ, j < k ∧ captures s h (u+j*p)

theorem staggered_iff (hp : 0 < p) (hh : 0 < h) (hk : h = k*p)
    (ha : h ≤ A) (hb : h ≤ B) (hw : 0 < w) (hw1 : w ≤ 1) :
    (∀ (n : ℕ) (s : Spectrum A B w n), staggered s h p k) ↔ p < worst A B w h := by
  constructor
  · intro z
    obtain ⟨s,L,R,_,_,len,ph⟩ := sharp_width hh ha hb hw hw1
    by_contra! hbad
    rw [←len,lengthOf] at hbad
    apply blocked_shift hp (le_max_left 0 (h-R)) ((le_max_right _ _).trans hbad) k
    intro u hu h
    obtain ⟨j,hj,a⟩ := z 2 s u hu h
    exact ⟨j,hj,(ph _).mp a⟩
  · intro hwid n s u hu hphase
    obtain ⟨L,R,e⟩ := spans_exist s
    have q := hwid.trans_le (width_lower e h)
    rw [lengthOf,lt_max_iff] at q
    have len := q.resolve_left hp.not_gt
    have hba : endAt h L ≤ k*p := (min_le_left h L).trans_eq hk
    obtain ⟨j,hj,a⟩ := find_shift hp (le_max_left _ _) hba len u hu hphase
    exact ⟨j,hj,phase_sufficient e a⟩

end Lehmann
