module

public import Probe.Cone

/-! A complete support function for a Hermitian contraction in dimension two. -/

@[expose] public section

noncomputable section
namespace Probe

variable {a b c d x y z u v h r s t l m k p q g j A B C D U V : ℝ}

def support (a d z : ℝ) := max |a+d| (Real.sqrt ((a-d)^2+4*z^2))
def objective (a d z r s w : ℝ) := a*r+d*s+2*z*w

theorem hypotenuse (a d z : ℝ) : (Real.sqrt ((a-d)^2+4*z^2))^2 = (a-d)^2+4*z^2 :=
  Real.sq_sqrt (by positivity)

theorem disk_cauchy (e : j^2+v^2 ≤ (1-|l|)^2) (p : |l| ≤ 1) (a d z : ℝ) :
    (a-d)*j+2*z*v ≤ Real.sqrt ((a-d)^2+4*z^2)*(1-|l|) := by
  apply le_of_abs_le
  rw [← sq_le_sq₀ (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (sub_nonneg.mpr p)),
    sq_abs,mul_pow,hypotenuse]
  linarith only [mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ (a-d)^2+4*z^2),
    sq_nonneg ((a-d)*v-2*z*j)]

theorem Cone.disk (e : Cone 1 1 r s v) :
    |(r+s)/2| ≤ 1 ∧ ((r-s)/2)^2+v^2 ≤ (1-|(r+s)/2|)^2 := by
  obtain ⟨h1,h2⟩ := abs_le.mp e.left
  obtain ⟨h3,h4⟩ := abs_le.mp e.right
  constructor
  · exact abs_le.mpr ⟨by linarith only [h1,h3],by linarith only [h2,h4]⟩
  · rcases le_total 0 ((r+s)/2) with q|q
    · rw [abs_of_nonneg q]
      linarith only [e.minus]
    · rw [abs_of_nonpos q]
      linarith only [e.plus]

theorem Cone.bound (e : Cone 1 1 r s v) (a d z : ℝ) :
    objective a d z r s v ≤ support a d z := by
  obtain ⟨h,k⟩ := e.disk
  have p := disk_cauchy k h a d z
  have q : (a+d)*((r+s)/2) ≤ support a d z*|(r+s)/2| := by
    apply le_trans (le_abs_self _)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)
  have t : Real.sqrt ((a-d)^2+4*z^2) ≤ support a d z := le_max_right _ _
  unfold objective
  linarith only [p,q,mul_le_mul_of_nonneg_right t (sub_nonneg.mpr h)]

theorem sign_choice (a : ℝ) : ∃ x : ℝ, |x| ≤ 1 ∧ a*x=|a| := by
  rcases le_total 0 a with e|e
  · exact ⟨1,by norm_num,by rw [mul_one,abs_of_nonneg e]⟩
  · exact ⟨-1,by norm_num,by rw [abs_of_nonpos e];ring⟩

theorem scalar_cone (p : |x| ≤ 1) : Cone 1 1 x x 0 := by
  refine ⟨p,p,?_,?_⟩
  · linarith only [sq_nonneg (1+x)]
  · linarith only [sq_nonneg (1-x)]

theorem radial_cone (p : j^2+v^2 = 1) : Cone 1 1 j (-j) v := by
  have w : |j| ≤ 1 := by
    rw [← sq_le_sq₀ (abs_nonneg _) zero_le_one,sq_abs]
    linarith only [p,sq_nonneg v]
  exact ⟨w,by rwa [abs_neg],by linarith only [p],by linarith only [p]⟩

theorem support_attained (a d z : ℝ) :
    ∃ r s w, Cone 1 1 r s w ∧ objective a d z r s w = support a d z := by
  rcases le_or_gt (Real.sqrt ((a-d)^2+4*z^2)) |a+d| with p|p
  · obtain ⟨x,k,t⟩ := sign_choice (a+d)
    refine ⟨x,x,0,scalar_cone k,?_⟩
    rw [objective,support,max_eq_left p]
    linarith only [t]
  · let h := Real.sqrt ((a-d)^2+4*z^2)
    have e : 0 < h := lt_of_le_of_lt (abs_nonneg _) p
    have v : h^2 = (a-d)^2+4*z^2 := hypotenuse _ _ _
    have c : ((a-d)/h)^2+(2*z/h)^2=1 := by
      field_simp
      linarith only [v]
    refine ⟨_,_,_,radial_cone c,?_⟩
    rw [support,max_eq_right p.le,objective]
    change _ = h
    field_simp
    linarith only [v]

end Probe
