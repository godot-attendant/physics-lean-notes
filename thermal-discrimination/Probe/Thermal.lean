module

public import Probe.Orbit

/-! A strictly positive-temperature pair without phase rotations or extra dephasing. -/

@[expose] public section

noncomputable section
namespace Probe

variable {a b c d x y z u v h r s t l m k p q g j A B C D U V : ℝ}

/-- p is the environment ground population, γ is the damping probability. -/
def thermal (p g : ℝ) : Process :=
  ⟨(1-p)*g,p*g,(Real.sqrt (1-g):ℂ)⟩

theorem thermal_law (h : p ∈ Set.Icc (0:ℝ) 1) (f : g ∈ Set.Icc (0:ℝ) 1) :
    Law (thermal p g) := by
  have a := sub_nonneg.mpr h.2
  have b := sub_nonneg.mpr f.2
  have k := mul_nonneg a f.1
  have v := mul_nonneg h.1 f.1
  refine ⟨⟨k,?_⟩,⟨v,?_⟩,?_⟩
  · change (1-p)*g ≤ 1
    linarith only [v,b]
  · change p*g ≤ 1
    linarith only [k,b]
  · simp only [thermal,Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt b]
    linarith only [mul_nonneg k v]

def hot : Process := ⟨171/2000,209/2000,9/10⟩
def cold : Process := ⟨9/500,171/500,4/5⟩

theorem hot_form : hot = thermal (11/20) (19/100) := by
  have k : Real.sqrt (1-19/100) = 9/10 := by
    rw [← sq_eq_sq₀ (Real.sqrt_nonneg _) (by norm_num : (0:ℝ) ≤ 9/10)]
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  unfold hot thermal
  rw [k]
  norm_num

theorem cold_form : cold = thermal (19/20) (9/25) := by
  have k : Real.sqrt (1-9/25) = 4/5 := by
    rw [← sq_eq_sq₀ (Real.sqrt_nonneg _) (by norm_num : (0:ℝ) ≤ 4/5)]
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  unfold cold thermal
  rw [k]
  norm_num

theorem hot_law : Law hot := by
  rw [hot_form]
  apply thermal_law <;> norm_num [Set.mem_Icc]

theorem cold_law : Law cold := by
  rw [cold_form]
  apply thermal_law <;> norm_num [Set.mem_Icc]

def ar (r : ℝ) := (3793*r-1964)/2000
def br (r : ℝ) := (207*r-36)/2000
def cr (r : ℝ) := (893*r-684)/2000
def dr (r : ℝ) := (3107*r-1316)/2000
def zr (r : ℝ) := (17*r-8)/10

theorem a_test (r : ℝ) : aa hot cold r = ar r := by unfold aa hot cold ar lin;dsimp;ring
theorem b_test (r : ℝ) : bb hot cold r = br r := by unfold bb hot cold br lin;dsimp;ring
theorem c_test (r : ℝ) : cc hot cold r = cr r := by unfold cc hot cold cr lin;dsimp;ring
theorem d_test (r : ℝ) : dd hot cold r = dr r := by unfold dd hot cold dr lin;dsimp;ring

theorem z_test (r : ℝ) : ‖zz hot cold r‖^2 = (zr r)^2 := by
  have k : zz hot cold r = ((zr r:ℝ):ℂ) := by
    simp only [zz,hot,cold,zr]
    push_cast
    ring
  rw [k,Complex.norm_real,Real.norm_eq_abs,sq_abs]

theorem never_quiet (r : ℝ) : ¬ quiet hot cold r := by
  rw [quiet,b_test,c_test,br,cr]
  rintro ⟨p,q⟩
  linarith only [p,q]

theorem thermal_margin (r : ℝ) :
    margin hot cold r = (zr r)^2-loss (ar r) (br r) (cr r) (dr r) := by
  rw [margin,a_test,b_test,c_test,d_test,z_test]

end Probe
