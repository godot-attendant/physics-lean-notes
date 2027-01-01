module

public import Halo.Band

/-! Continuous interpolation from the lower to upper admissible density band. -/

@[expose] public section

noncomputable section
namespace Halo

variable {L a b x y z u v M Q w t d : ℝ} {f h g W : ℝ → ℝ}

variable {l r : ℝ → ℝ} {k : ℝ}

def scaledCut (l r : ℝ → ℝ) (t x : ℝ) := cut (x^2*l x) (x^2*r x) t

def covered (W l r : ℝ → ℝ) (M : ℝ) := first W l ≤ M ∧ M ≤ first W r

theorem low_path (b : Band L l r) (s : Response W) :
    ContinuousOn (fun k => first (radial W) (clip l r (fun _ => k))) (Set.Icc (1:ℝ) (L^2)) :=
  param_cont (radial_response s)
    (fun _ => (continuousOn_const.sup b.low.continuous).inf b.high.continuous)
    (fun _ _ _ _ => cut_lip _ _ _ _)

theorem high_path (b : Band L l r) (s : Response W) :
    ContinuousOn (fun t => first W (scaledCut l r t)) unit :=
  param_cont s
    (fun _ => (continuousOn_const.sup ((continuousOn_id.pow 2).mul b.low.continuous)).inf
      ((continuousOn_id.pow 2).mul b.high.continuous))
    (fun _ _ _ _ => cut_lip _ _ _ _)

theorem endpoint_level (b : Band L l r) (W : ℝ → ℝ) :
    first W (clip l r (fun _ => 1)) = first W l ∧
    first W (clip l r (fun _ => L^2)) = first W r :=
  ⟨first_congr fun _ hx => cut_lower (b.order _ hx) (b.low.floor hx),
    first_congr fun _ hx => cut_upper (b.high.ceiling _ hx)⟩

theorem endpoint_scaled (b : Band L l r) (W : ℝ → ℝ) :
    first W (scaledCut l r 0) = first (radial W) l ∧
    first W (scaledCut l r 1) = first (radial W) r := by
  rw [move_shell,move_shell]
  exact ⟨first_congr fun _ hx =>
    cut_lower (mul_le_mul_of_nonneg_left (b.order _ hx) (sq_nonneg _))
      (mul_nonneg (sq_nonneg _) (zero_le_one.trans (b.low.floor hx))),
    first_congr fun _ hx => cut_upper (b.high.radial hx)⟩

theorem erase_outer (z : x ≤ a) (w : b ≤ y) (t : ℝ) :
    cut a b (max (min t y) x) = cut a b t := by
  rcases le_total t y with j|j
  · rw [min_eq_left j,cut,max_assoc,max_eq_right z]
    rfl
  · rw [min_eq_right j,cut_upper (w.trans (le_max_left _ _)),cut_upper (w.trans j)]

theorem scaled_dense (v : Band L l r) (z : 0 < b) (h : b ≤ 1)
    (hx : x ∈ unit) :
    x^2*clip l r (dense L b) x = scaledCut l r (b^2) x := by
  have p := concentrated_scale v.low.valid z h
  rw [clip,cut_mul (sq_nonneg _),dense,← narrow_match p (mul_div_cancel₀ _ v.low.pos.ne') _ hx]
  exact erase_outer (x := x^2) (y := L^2*x^2)
    (by simpa using mul_le_mul_of_nonneg_left (v.low.floor hx) (sq_nonneg x))
    (by rw [mul_comm (L^2)]; exact mul_le_mul_of_nonneg_left (v.high.ceiling _ hx) (sq_nonneg _)) _

theorem find_level (b : Band L l r) (s : Response W) (m : covered (radial W) l r M) :
    ∃ k ∈ Set.Icc (1:ℝ) (L^2), first (radial W) (clip l r (fun _ => k)) = M := by
  obtain ⟨a,c⟩ := endpoint_level b (radial W)
  exact intermediate_value_Icc (cap_at_least b.low.valid) (low_path b s)
    ⟨a.trans_le m.1,m.2.trans_eq c.symm⟩

theorem find_plate (v : Band L l r) (s : Response W) (m : covered (radial W) l r M)
    (j : first (radial W) l < M) :
    ∃ b, 0 < b ∧ b ≤ 1 ∧ first (radial W) (clip l r (dense L b)) = M := by
  obtain ⟨a,c⟩ := endpoint_scaled v W
  obtain ⟨t,ht,e⟩ := intermediate_value_Icc zero_le_one (high_path v s)
    (show M ∈ Set.Icc (first W (scaledCut l r 0)) (first W (scaledCut l r 1)) from
      ⟨a.trans_le m.1,m.2.trans_eq c.symm⟩)
  have t0 := lt_of_le_of_ne ht.1 (fun bad => j.ne (a.symm.trans (bad ▸ e)))
  have z := Real.sqrt_pos.mpr t0
  have h : Real.sqrt t ≤ 1 := Real.sqrt_le_iff.mpr ⟨zero_le_one,by simpa using ht.2⟩
  refine ⟨_,z,h,?_⟩
  rw [move_shell, first_congr (fun _ hx => scaled_dense v z h hx),Real.sq_sqrt ht.1]
  exact e

end Halo
