module

public import Sky.Jump

/-! Interaction of two four-site transverse contrasts at different heights. -/

@[expose] public section

noncomputable section
namespace Sky

variable {a b c d x y z u v h r s t J : ℝ} {A B K : ℝ → ℝ} {m n i j : ℕ}

def sheet (c z w : ℝ) := c*Real.sqrt (1-z^2)*Real.sqrt (1-w^2)+z*w

def coupling (A B : ℝ → ℝ) (c t z w : ℝ) :=
  A (sheet 1 z w)-A (sheet 1 z (-w))-t*(A (sheet c z w)-B (sheet c z (-w)))

def rectangle (c z w : ℝ) :=
  0 < z ∧ z < 1 ∧ 0 < w ∧ w < 1 ∧ c < sheet 1 z w ∧ c < sheet 1 z (-w) ∧
    c < sheet c z w ∧ sheet c z (-w) < c

def interact (K : ℝ → ℝ) (X Y : Quad) (t : ℝ) :=
  (difference K X.p X.q Y.p Y.q -
    t*difference K X.p X.q Y.r Y.s -
    t*difference K X.r X.s Y.p Y.q +
    t^2*difference K X.r X.s Y.r Y.s)/4

theorem left_left (a : z^2 ≤ 1) (b : x^2 ≤ 1) :
    ip (leftDir z a) (leftDir x b) = sheet 1 z x := by
  unfold ip leftDir sheet
  simp

theorem right_right (k : Boundary c) (a : z^2 ≤ 1) (b : x^2 ≤ 1) :
    ip (rightDir k z a) (rightDir k x b) = sheet 1 z x := by
  have q : Real.sqrt (1-c^2)^2 = 1-c^2 := Real.sq_sqrt (by
    linarith only [mul_nonneg (sub_nonneg.mpr k.right.le) (sub_nonneg.mpr k.left.le)])
  simp only [ip,rightDir,sheet]
  linear_combination Real.sqrt (1-z^2)*Real.sqrt (1-x^2)*q

theorem left_right (k : Boundary c) (a : z^2 ≤ 1) (b : x^2 ≤ 1) :
    ip (leftDir z a) (rightDir k x b) = sheet c z x := by
  simp only [ip,leftDir,rightDir,sheet]
  ring

theorem right_left (k : Boundary c) (a : z^2 ≤ 1) (b : x^2 ≤ 1) :
    ip (rightDir k z a) (leftDir x b) = sheet c z x := by
  simp only [ip,leftDir,rightDir,sheet]
  ring

def tile (k : Boundary c) (z : ℝ) (a : z^2 ≤ 1) : Quad :=
  ⟨leftDir z a,leftDir (-z) (by simpa using a),rightDir k z a,
   rightDir k (-z) (by simpa using a)⟩

theorem tile_balanced (k : Boundary c) (a : z^2 ≤ 1) : Balanced (tile k z a) := by
  simp only [Balanced,tile,leftDir,rightDir,neg_sq]
  exact ⟨by ring,by ring,by ring⟩

theorem sheet_flip (c z x : ℝ) : sheet c (-z) x = sheet c z (-x) := by simp [sheet]

theorem sheet_both (c z x : ℝ) : sheet c (-z) (-x) = sheet c z x := by simp [sheet]

theorem tile_eq (k : Boundary c) (a : z^2 ≤ 1) (b : x^2 ≤ 1) (j : rectangle c z x)
    (e : t^2 = 1) (A B : ℝ → ℝ) :
    interact (switch c A B) (tile k z a) (tile k x b) t = coupling A B c t z x := by
  obtain ⟨_,_,_,_,u1,u2,u3,u4⟩ := j
  simp only [interact,difference,tile,left_left,right_right,left_right,right_left,
    sheet_flip,neg_neg,switch,ite_eq_left u1.le,ite_eq_left u2.le,
    ite_eq_left u3.le,ite_eq_right u4.not_ge,e,coupling]
  ring

theorem sheet_diag (a : z^2 ≤ 1) (c : ℝ) :
    sheet c z z = sameDot c (z^2) ∧ sheet c z (-z) = crossDot c (z^2) := by
  have k := Real.sq_sqrt (sub_nonneg.mpr a)
  simp only [sheet,neg_sq,sameDot,crossDot]
  constructor <;> linear_combination c*k

theorem diag_values (a : z^2 ≤ 1) :
    sheet 1 z z = 1 ∧ sheet 1 z (-z) = closeDot (z^2) := by
  simpa [sameDot,crossDot,closeDot,one_add_one_eq_two] using sheet_diag a 1

theorem coupling_diag (a : z^2 ≤ 1) (c t : ℝ) (A B : ℝ → ℝ) :
    coupling A B c t z z = signal A B c (z^2) t := by
  rw [coupling,signal,(diag_values a).1,(diag_values a).2,(sheet_diag a c).1,(sheet_diag a c).2]

end Sky
