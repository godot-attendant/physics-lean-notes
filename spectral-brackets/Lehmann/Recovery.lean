module

public import Lehmann.Inference

/-! Every weight in the inferred interval has a finite realization. -/

@[expose] public section

noncomputable section
namespace Lehmann

variable {A B w t L R g m h u v : ℝ} {n : ℕ}

variable {z D : ℝ}

def modelDistance (w z t : ℝ) := Real.sqrt ((1-z)*t^2/(w*(w-z)))

theorem distance_conditions (ht : 0 < t) (hg : t < g) (hz : 0 < z)
    (hw : w < 1) (e : allowed g w t z) :
    g ≤ modelDistance w z t ∧ t < w*modelDistance w z t ∧
    zFloor (modelDistance w z t) w t = z := by
  let D := modelDistance w z t
  have hx := e.1
  have hw0 := hz.trans hx
  have a : 0 < w*(w-z) := mul_pos hw0 (sub_pos.mpr hx)
  have b : 0 < (1-z)*t^2 := mul_pos (sub_pos.mpr (hx.trans hw)) (sq_pos_of_ne_zero ht.ne')
  have c : 0 < D := Real.sqrt_pos.mpr (div_pos b a)
  have d : D^2 = (1-z)*t^2/(w*(w-z)) := Real.sq_sqrt (div_pos b a).le
  have r := (eq_div_iff a.ne').mp d
  have eq : w*(w-z)*D^2 = (1-z)*t^2 := by linarith only [r]
  have lg : g ≤ D := by
    have h : g^2 ≤ D^2 := le_of_mul_le_mul_left (e.2.trans_eq eq.symm) a
    nlinarith
  have qt : t < w*D := by
    have q : 0 < z*(1-w)*t^2 := by
      exact mul_pos (mul_pos hz (sub_pos.mpr hw)) (sq_pos_of_ne_zero ht.ne')
    have h : 0 < ((w*D)^2 - t^2)*(w-z) := by
      linarith only [q,congrArg (fun x : ℝ => w*x) eq]
    have u := pos_of_mul_pos_left h (sub_nonneg.mpr hx.le)
    nlinarith [mul_pos hw0 c]
  refine ⟨lg,qt,?_⟩
  change zFloor D w t = z
  rw [zFloor,div_eq_iff (scale_bound c hw.le ht qt).2.1.ne']
  linarith only [eq]

theorem recovery (ht : 0 < t) (hg : t < g) (hz : 0 < z)
    (hw : w < 1) (e : allowed g w t z) :
    ∃ s : Spectrum g g w 1, finiteOffsets s ∧ clearCell s t t ∧ stencil s t = z := by
  let D := modelDistance w z t
  obtain ⟨l,r,q⟩ := distance_conditions ht hg hz hw e
  have hd : 0 < D := (ht.trans hg).trans_le l
  obtain ⟨p,j⟩ := near_end_exists hd hd (hz.trans e.1) hw.le (min_self D).symm
  obtain ⟨L,R,f⟩ := spans_exist p
  have h : finiteOffsets p := by
    intro i
    fin_cases i
    change p.y 0 ≠ 0
    intro u
    simp [u] at j
  have c : clearCell p t t :=
    clear_of_bounds f (r.trans_le (left_guard f)) (r.trans_le (right_guard f))
  exact ⟨narrow p (ht.trans hg) l l,h,c,(single_extreme p j ht r).trans q⟩

theorem identification (ht : 0 < t) (hg : t < g) (hz : 0 < z) (hw : w < 1) :
    (∃ (n : ℕ) (s : Spectrum g g w n),
       finiteOffsets s ∧ clearCell s t t ∧ stencil s t = z) ↔ allowed g w t z := by
  constructor
  · rintro ⟨n,s,hy,c,rfl⟩
    exact infer s hy hw ht hg le_rfl le_rfl (c t (by linarith) le_rfl) (c (-t) le_rfl (by linarith))
  · intro e
    exact ⟨1,recovery ht hg hz hw e⟩

def ceilingZ (g z t : ℝ) := (z+Real.sqrt (z^2+4*(1-z)*(t/g)^2))/2

theorem allowed_interval (ht : 0 < t) (hg : t < g) (hz : 0 < z) (h1 : z < 1) :
    allowed g w t z ↔ z < w ∧ w ≤ ceilingZ g z t := by
  have p := ht.trans hg
  have q := sub_pos.mpr h1
  let a := Real.sqrt (z^2+4*(1-z)*(t/g)^2)
  have h : 0 < a := Real.sqrt_pos.mpr (by positivity)
  have b : a^2 = z^2+4*(1-z)*(t/g)^2 := Real.sq_sqrt (by positivity)
  change z < w ∧ _ ↔ z < w ∧ w ≤ (z+a)/2
  have r : a^2*g^2 = z^2*g^2+4*(1-z)*t^2 := by
    rw [b]
    field_simp
  apply and_congr_right
  intro x
  have d : 0 < 2*w-z := by linarith
  rw [show w ≤ (z+a)/2 ↔ (2*w-z)^2*g^2 ≤ a^2*g^2 from by
    rw [mul_le_mul_iff_left₀ (sq_pos_of_ne_zero p.ne')]
    constructor <;> intro u <;> nlinarith]
  constructor <;> intro u <;> linarith only [u,r]

end Lehmann
