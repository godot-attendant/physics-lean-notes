module

public import Sky.Mass

/-! The smaller centered bound when the threshold neighborhoods are nested. -/

@[expose] public section

noncomputable section
namespace Sky

variable {a b c d x y z u v h r s t J : ℝ} {A B K : ℝ → ℝ} {m n i j : ℕ}

variable {ι κ : Type} [Fintype ι] [Fintype κ]
variable {M : ι → κ → ℝ} {f u : ι → ℝ} {v : κ → ℝ}

def Nested (M : ι → κ → ℝ) :=
  (∀ i j, 0 ≤ M i j ∧ M i j ≤ 1) ∧
  ∀ i k, (∀ j, M i j ≤ M k j) ∨ (∀ j, M k j ≤ M i j)

theorem centered (s : ∑ i, u i = 0) (p : ∀ i, |f i-c| ≤ h) :
    |∑ i, u i * f i| ≤ mass u * h := by
  have a : (∑ i, u i*f i) = ∑ i, u i*(f i-c) := by
    simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,s,zero_mul,sub_zero]
  rw [a,mass,Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (p i) (abs_nonneg _)

omit [Fintype ι] in
theorem row_gap (g : Nested M) (s : ∑ j, v j = 0) (i k : ι) :
    |(∑ j, v j * M i j)-(∑ j, v j * M k j)| ≤ mass v * (1/2) := by
  rw [← Finset.sum_sub_distrib]
  simp only [← mul_sub]
  rcases g.2 i k with p|p
  · refine centered (c := -1/2) s (fun j => ?_)
    rw [abs_le]
    constructor <;> linarith only [p j,(g.1 i j).1,(g.1 k j).2]
  · refine centered (c := 1/2) s (fun j => ?_)
    rw [abs_le]
    constructor <;> linarith only [p j,(g.1 k j).1,(g.1 i j).2]

theorem half_diameter [Nonempty ι] (s : ∑ i, u i = 0) (p : ∀ i k, |f i-f k| ≤ h) :
    |∑ i, u i * f i| ≤ mass u * (h/2) := by
  obtain ⟨r,_,v⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  refine centered (c := f r-h/2) s (fun i => ?_)
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp (p i r)).1],
    by linarith only [v i (Finset.mem_univ i)]⟩

theorem nested_bound [Nonempty ι] (g : Nested M) (s : ∑ i, u i = 0) (r : ∑ j, v j = 0) :
    |bil M u v| ≤ mass u * mass v / 4 := by
  let b := fun i => ∑ j, v j * M i j
  have e : bil M u v = ∑ i, u i * b i := by simp only [bil,b,Finset.mul_sum,mul_assoc]
  rw [e]
  exact (half_diameter (f := b) s (row_gap g r)).trans_eq (by ring)

omit [Fintype ι] [Fintype κ] in
theorem nested_threshold (a : ι → ℝ) (b : κ → ℝ) :
    Nested (fun i j => if a i ≤ b j then (1:ℝ) else 0) := by
  unfold Nested
  dsimp only
  constructor
  · intro i j
    split <;> norm_num
  · intro i k
    rcases le_total (a i) (a k) with p|p
    · right
      intro j
      split <;> split <;> norm_num
      linarith
    · left
      intro j
      split <;> split <;> norm_num
      linarith

theorem nested_jump [Nonempty ι] (g : Nested M) (s : ∑ i, u i = 0) (w : ∑ j, v j = 0)
    (J : ℝ) : |2*J*bil M u v| ≤
      |J|/8*((Fintype.card ι:ℝ)+Fintype.card κ)*(energy u+energy v) := by
  rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have r : 2*|bil M u v| ≤
      ((Fintype.card ι:ℝ)+Fintype.card κ)*(energy u+energy v)/8 := by
    linarith only [nested_bound g s w,sq_nonneg (mass u - mass v),basic_total u v]
  linarith only [mul_le_mul_of_nonneg_left r (abs_nonneg J)]

end Sky
