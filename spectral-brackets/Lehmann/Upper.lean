module

public import Lehmann.Basic

/-! The opposing tangent bound and the harmonic-mean constraint. -/

@[expose] public section

noncomputable section
namespace Lehmann

variable {A B w t L R g m h u v : ℝ} {n : ℕ}

def excess (s : Spectrum A B w n) (m t : ℝ) (i : Fin n) : ℝ :=
  s.a i*(t*(s.y i-m))^2/(1-t*s.y i)

theorem excess_pos (s : Spectrum A B w n) (m : ℝ) (ht : inGap A B t) (i : Fin n) :
    0 ≤ excess s m t i :=
  div_nonneg (mul_nonneg (s.wt i) (sq_nonneg _)) (regular s ht i).le

theorem tangent_atom (s : Spectrum A B w n) (m : ℝ) (ht : inGap A B t) (i : Fin n) :
    (1-t*m)^2*(s.a i/(1-t*s.y i)) =
      (1-2*t*m)*s.a i + t*(s.a i*s.y i) + excess s m t i := by
  have hd := (regular s ht i).ne'
  unfold excess
  field_simp
  ring

theorem tangent (s : Spectrum A B w n) (hm : mu s = (1-w)*m) (ht : inGap A B t) :
    (1-t*m)^2 * Q s t = (1-t*m)*(w-t*m) - ∑ i, excess s m t i := by
  rw [Q, mul_sub, Finset.mul_sum]
  simp_rw [tangent_atom s m ht]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    s.total]
  unfold mu at hm
  rw [hm]
  ring

theorem ceiling_mean (s : Spectrum A B w n) (hm : mu s = (1-w)*m)
    (ht : inGap A B t) (ha : 0 < 1-t*m) : Q s t ≤ (w-t*m)/(1-t*m) := by
  apply (le_div_iff₀ ha).mpr
  apply le_of_mul_le_mul_left _ ha
  linarith only [tangent s hm ht, Finset.sum_nonneg (s := Finset.univ)
    (fun i _ => excess_pos s m ht i)]

theorem tangent_sum (s : Spectrum A B w n) (ht : inGap A B t) :
    Q s t = w - t*mu s - ∑ i, excess s 0 t i := by
  unfold Q
  have h := tangent_atom s 0 ht
  simp only [mul_zero, sub_zero, one_pow, one_mul] at h
  simp_rw [h]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, s.total]
  unfold mu
  ring

theorem symmetric_upper (s : Spectrum A B w n) (hp : inGap A B t)
    (hn : inGap A B (-t)) : Q s t + Q s (-t) ≤ 2*w := by
  rw [tangent_sum s hp, tangent_sum s hn]
  linarith only [Finset.sum_nonneg (s := Finset.univ) (fun i _ => excess_pos s 0 hp i),
    Finset.sum_nonneg (s := Finset.univ) (fun i _ => excess_pos s 0 hn i)]

end Lehmann
