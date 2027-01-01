module

public import Lehmann.Basic
public import Mathlib.Basic.Complex.Basic

/-! A causal single-pole self-energy with two independently prescribed roots. -/

@[expose] public section

noncomputable section
namespace Lehmann

variable {A B w t L R g m h u v : ℝ} {n : ℕ}

def amp (w d : ℝ) := w*(1-w)*d^2
def pole (w d : ℝ) := w*d
def reference (w d : ℝ) := (1-w)*d
def sigma (w d t : ℝ) := amp w d / (t-pole w d)
def qp (w d t : ℝ) := reference w d + sigma w d t - t
def residue (w d t : ℝ) := 1 / (1 + amp w d / (t-pole w d)^2)
def fdWeight (w d x t : ℝ) :=
  1/(1-(sigma w d (x+t)-sigma w d (x-t))/(2*t))

variable {d : ℝ}

theorem amp_pos (hw : 0 < w) (hu : w < 1) (hd : d ≠ 0) : 0 < amp w d :=
  mul_pos (mul_pos hw (sub_pos.mpr hu)) (sq_pos_of_ne_zero hd)

theorem retarded (hw : 0 < w) (hu : w < 1) (hd : d ≠ 0) (z : ℂ) (hz : 0 < z.im) :
    ((amp w d : ℂ) / (z - (pole w d : ℂ))).im < 0 := by
  have hp : z - (pole w d : ℂ) ≠ 0 := by
    intro h
    have u := congrArg Complex.im h
    simp at u
    linarith
  have hh : 0 < Complex.normSq (z - (pole w d : ℂ)) := Complex.normSq_pos.mpr hp
  simp only [Complex.div_im, Complex.ofReal_im, Complex.ofReal_re,
    Complex.sub_im,sub_zero,zero_mul,zero_div,zero_sub,← neg_div]
  exact div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos (amp_pos hw hu hd) hz)) hh

theorem qp_factor (h : t ≠ pole w d) :
    qp w d t = t*(d-t)/(t-pole w d) := by
  have hd := sub_ne_zero.mpr h
  unfold qp sigma
  field_simp
  unfold reference amp pole
  ring

theorem qp_roots (h : t ≠ pole w d) :
    qp w d t = 0 ↔ t = 0 ∨ t = d := by
  rw [qp_factor h,div_eq_zero_iff,mul_eq_zero]
  simp [sub_eq_zero, h,eq_comm (a := d) (b := t)]

theorem at_zero (hw : 0 < w) (hd : d ≠ 0) :
    qp w d 0 = 0 ∧ residue w d 0 = w := by
  have h : (0:ℝ) ≠ pole w d := (mul_ne_zero hw.ne' hd).symm
  refine ⟨(qp_roots h).mpr (Or.inl rfl),?_⟩
  have hh := sub_ne_zero.mpr h
  have ht : 1 + amp w d / (0-pole w d)^2 = 1/w := by
    field_simp
    unfold amp pole
    ring
  rw [residue, ht]
  field_simp

theorem at_second (hu : w < 1) (hd : d ≠ 0) :
    qp w d d = 0 ∧ residue w d d = 1-w := by
  have h : d ≠ pole w d := by
    intro z
    unfold pole at z
    have r := mul_right_cancel₀ hd ((one_mul d).trans z)
    linarith
  refine ⟨(qp_roots h).mpr (Or.inr rfl),?_⟩
  have h₁ := sub_ne_zero.mpr h
  have h₂ := (sub_pos.mpr hu).ne'
  have ht : 1 + amp w d / (d-pole w d)^2 = 1/(1-w) := by
    field_simp
    unfold amp pole
    ring
  rw [residue, ht]
  field_simp

theorem fd_exact {x : ℝ} (ht : t ≠ 0) (hp : x+t ≠ pole w d) (hn : x-t ≠ pole w d) :
    fdWeight w d x t =
      1/(1 + amp w d/((x+t-pole w d)*(x-t-pole w d))) := by
  have p := sub_ne_zero.mpr hp
  have n := sub_ne_zero.mpr hn
  have h : (sigma w d (x+t)-sigma w d (x-t))/(2*t) =
      -(amp w d/((x+t-pole w d)*(x-t-pole w d))) := by
    unfold sigma
    field_simp
    ring
  rw [fdWeight,h,sub_neg_eq_add]

end Lehmann
