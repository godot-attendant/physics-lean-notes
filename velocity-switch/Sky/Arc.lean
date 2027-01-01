module

public import Sky.Basic

/-! A rational great circle, uniform local agreement and full coverage of the cosine interval. -/

@[expose] public section

noncomputable section
namespace Sky

variable {a b c d x y z u v h r s t J : ℝ} {A B K : ℝ → ℝ} {m n i j : ℕ}

def normD (x : ℝ) := 1+x^2

theorem normD_pos (x : ℝ) : 0 < normD x := by unfold normD;positivity

def arc (x : ℝ) : Dir :=
  ⟨(1-x^2)/normD x,2*x/normD x,0,by
    have p := normD_pos x
    field_simp
    unfold normD
    ring⟩

theorem arc_dot (x y : ℝ) :
    ip (arc x) (arc y) = 1-2*(x-y)^2/(normD x * normD y) := by
  have a := normD_pos x
  have b := normD_pos y
  simp only [ip,arc]
  field_simp
  unfold normD
  ring

def reach (c : ℝ) := (1-c)/4

theorem reach_pos (v : Boundary c) : 0 < reach c :=
  div_pos (sub_pos.mpr v.right) (by norm_num)

theorem arc_close (v : Boundary c) (a : |x-y| ≤ 2*reach c) : c < ip (arc x) (arc y) := by
  have q : 1 ≤ normD x*normD y :=
    one_le_mul_of_one_le_of_one_le (by unfold normD;linarith only [sq_nonneg x])
      (by unfold normD;linarith only [sq_nonneg y])
  have r : 2*(x-y)^2 < 1-c := by
    have w := pow_le_pow_left₀ (abs_nonneg _) a 2
    rw [sq_abs] at w
    unfold reach at w
    linarith only [w,mul_pos (sub_pos.mpr v.right) (sub_pos.mpr v.left)]
  rw [arc_dot,lt_sub_comm,div_lt_iff₀ (zero_lt_one.trans_le q)]
  exact r.trans_le (le_mul_of_one_le_right (sub_nonneg.mpr v.right.le) q)

theorem arc_range (z : t ∈ Set.Icc (-1:ℝ) 1) :
    ∃ x ∈ Set.Icc (-1:ℝ) 1, ip (arc x) (arc (-1)) = t := by
  let f := fun y => ip (arc y) (arc (-1))
  have e : f = fun y => 1-2*(y-(-1))^2/(normD y * normD (-1)) :=
    funext fun y => arc_dot y (-1)
  have g : Continuous f := by
    rw [e]
    exact continuous_const.sub ((continuous_const.mul ((continuous_id.sub
      continuous_const).pow 2)).div
        ((continuous_const.add (continuous_id.pow 2)).mul continuous_const)
        (fun y => (mul_pos (normD_pos y) (normD_pos (-1))).ne'))
  have a : f (-1) = 1 := ip_self _
  have b : f 1 = -1 := by norm_num [f,arc_dot,normD]
  exact intermediate_value_Icc' (by norm_num : (-1:ℝ) ≤ 1) g.continuousOn
    (show t ∈ Set.Icc (f 1) (f (-1)) by rwa [a,b])

end Sky
