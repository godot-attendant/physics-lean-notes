module

public import Probe.Orbit

/-! Rational enclosures of six algebraic cut points. -/

@[expose] public section

noncomputable section
namespace Probe

variable {a b c d x y z u v h r s t l m k p q g j A B C D U V : ℝ}

theorem integer_box (ha : 0 ≤ a) (hn : a^2 < z) (hm : z < (a+1)^2) :
    a < Real.sqrt z ∧ Real.sqrt z < a+1 := by
  have h := Real.sqrt_nonneg z
  have g := Real.sq_sqrt ((sq_nonneg _).trans hn.le)
  constructor
  · by_contra! k
    nlinarith only [hn,g,mul_nonneg (sub_nonneg.mpr k) (add_nonneg ha h)]
  · by_contra! k
    nlinarith only [hm,g,mul_nonneg (sub_nonneg.mpr k) (add_nonneg h (add_nonneg ha zero_le_one))]

theorem box1 : (958:ℝ) < Real.sqrt 919381 ∧ Real.sqrt 919381 < 959 := by
  convert integer_box (a:=958) (z:=919381) (by norm_num) (by norm_num) (by norm_num) using 1; norm_num

def x1 : ℝ := (106868-80*Real.sqrt 919381)/224851

theorem x1_range : 13/100 < x1 ∧ x1 < 14/100 := by
  unfold x1
  constructor <;> linarith only [box1.1,box1.2]

def x6 : ℝ := (106868+80*Real.sqrt 919381)/224851

theorem x6_range : 81/100 < x6 ∧ x6 < 82/100 := by
  unfold x6
  constructor <;> linarith only [box1.1,box1.2]

theorem box2 : (901:ℝ) < Real.sqrt 813049 ∧ Real.sqrt 813049 < 902 := by
  convert integer_box (a:=901) (z:=813049) (by norm_num) (by norm_num) (by norm_num) using 1; norm_num

def x2 : ℝ := (8234-2*Real.sqrt 813049)/28015

theorem x2_range : 22/100 < x2 ∧ x2 < 24/100 := by
  unfold x2
  constructor <;> linarith only [box2.1,box2.2]

def x3 : ℝ := (8234+2*Real.sqrt 813049)/28015

theorem x3_range : 35/100 < x3 ∧ x3 < 37/100 := by
  unfold x3
  constructor <;> linarith only [box2.1,box2.2]

theorem box4 : (1074:ℝ) < Real.sqrt 1153729 ∧ Real.sqrt 1153729 < 1075 := by
  convert integer_box (a:=1074) (z:=1153729) (by norm_num) (by norm_num) (by norm_num) using 1; norm_num

def x4 : ℝ := (8574-2*Real.sqrt 1153729)/14165

theorem x4_range : 45/100 < x4 ∧ x4 < 46/100 := by
  unfold x4
  constructor <;> linarith only [box4.1,box4.2]

def x5 : ℝ := (8574+2*Real.sqrt 1153729)/14165

theorem x5_range : 75/100 < x5 ∧ x5 < 76/100 := by
  unfold x5
  constructor <;> linarith only [box4.1,box4.2]

end Probe
