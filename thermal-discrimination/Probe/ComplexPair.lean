module

public import Probe.Cone

/-! Hermitian compression on a complex two-dimensional coordinate plane. -/

@[expose] public section

noncomputable section
namespace Probe

variable {a b c d x y z u v h r s t l m k p q g j A B C D U V : ℝ}

open ComplexConjugate

def phase (z : ℂ) := if z = 0 then (1:ℂ) else z/(‖z‖:ℂ)
def link (z u v : ℂ) := (conj u*z*v).re
def align (z : ℂ) (w : ℝ) := phase z*(w:ℂ)
def pair (r s : ℝ) (z u v : ℂ) := r*‖u‖^2+s*‖v‖^2+2*link z u v

theorem phase_unit (z : ℂ) : ‖phase z‖ = 1 := by
  unfold phase
  split
  · exact norm_one
  · rename_i e
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg z),
      div_self (norm_ne_zero_iff.mpr e)]

theorem phase_match (z : ℂ) : conj (phase z)*z = (‖z‖:ℂ) := by
  by_cases e : z=0
  · simp [e]
  · have a : (‖z‖:ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr e
    rw [phase,ite_eq_right e,map_div₀,Complex.conj_ofReal,div_mul_eq_mul_div,
      mul_comm (conj z),Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_pow]
    field_simp

theorem align_norm (z : ℂ) (w : ℝ) : ‖align z w‖ = |w| := by
  rw [align,norm_mul,phase_unit,Complex.norm_real,Real.norm_eq_abs,one_mul]

theorem align_match (z : ℂ) (w : ℝ) : (conj z*align z w).re = ‖z‖*w := by
  have f := congrArg (conj : ℂ → ℂ) (phase_match z)
  rw [map_mul,starRingEnd_self_apply,Complex.conj_ofReal,mul_comm] at f
  rw [align,← mul_assoc,f,← Complex.ofReal_mul,Complex.ofReal_re]

theorem aligned_link (z : ℂ) (u v : ℝ) :
    link z (align z u) (v:ℂ) = ‖z‖*u*v := by
  unfold link align
  rw [map_mul,Complex.conj_ofReal,mul_right_comm _ (u:ℂ) z,phase_match,
    ← Complex.ofReal_mul,← Complex.ofReal_mul,Complex.ofReal_re]

theorem link_bound (z u v : ℂ) : |link z u v| ≤ ‖z‖*‖u‖*‖v‖ := by
  refine (Complex.abs_re_le_norm _).trans_eq ?_
  rw [norm_mul,norm_mul,Complex.norm_conj,mul_comm ‖u‖]

theorem cone_of_pair {z : ℂ} (e : ∀ u v : ℂ, |pair r s z u v| ≤ x*‖u‖^2+y*‖v‖^2) :
    Cone x y r s ‖z‖ := by
  apply cone_of_tests
  intro u v
  have k := e (align z u) (v:ℂ)
  rw [pair,aligned_link,align_norm,Complex.norm_real,Real.norm_eq_abs,sq_abs,sq_abs] at k
  rwa [mul_assoc (2:ℝ) ‖z‖,mul_assoc (2:ℝ) (‖z‖*u)]

theorem Cone.pair_le {z : ℂ} (e : Cone x y r s ‖z‖) (u v : ℂ) :
    |pair r s z u v| ≤ x*‖u‖^2+y*‖v‖^2 := by
  have a := abs_le.mp e.left
  have b := abs_le.mp e.right
  have p := linear_pair (show 0 ≤ x+r by linarith only [a.1])
    (show 0 ≤ y+s by linarith only [b.1]) e.plus ‖u‖ ‖v‖
  have q := linear_pair (sub_nonneg.mpr a.2) (sub_nonneg.mpr b.2) e.minus ‖u‖ ‖v‖
  have h := abs_le.mp (link_bound z u v)
  unfold pair
  exact abs_le.mpr ⟨by linarith only [h.1,p],by linarith only [h.2,q]⟩

end Probe
