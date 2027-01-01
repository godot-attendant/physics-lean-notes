module

public import Probe.Bath

/-! A nonunital equal-prior regression with a unique nonmaximal Schmidt population. -/

@[expose] public section

noncomputable section
namespace Probe

variable {a b c d x y z u v h r s t l m k p q g j A B C D U V : ℝ}

def firstG : Process := damp (3/4) (2/5)
def secondG : Process := damp (3/4) (3/10)

theorem regression_maps :
    firstG = thermal (3/4) (21/25) ∧ secondG = thermal (3/4) (91/100) ∧
    Law firstG ∧ Law secondG := by
  have k : Bath (3/4) (2/5) (3/10) := by constructor <;> norm_num
  refine ⟨?_,?_,k.laws⟩
  · rw [firstG,damp_thermal (by norm_num : (0:ℝ) ≤ 2/5)]
    norm_num
  · rw [secondG,damp_thermal (by norm_num : (0:ℝ) ≤ 3/10)]
    norm_num

def response (x y : ℝ) :=
  assist (7/800) (-7/800) (-21/800) (21/800) (1/20) x y

theorem response_spec (p : Split x y) :
    response x y ≤ 1453/20800 ∧ (response x y = 1453/20800 ↔ x=19/52) := by
  let s : ℝ := (7*x+21*y)/800
  let R : ℝ := root (7/800) (21/800) (1453/640000) x y
  have k : response x y = s+R := by
    unfold response assist curve curvature s R
    norm_num
    ring
  have i : 0 ≤ R := root_pos _ _ _ _ _
  have v : 0 ≤ 1453/20800-s := by unfold s;linarith only [p.total,p.left]
  have r : R^2 = (7/800*x+21/800*y)^2+4*(1453/640000)*x*y :=
    root_sq p (by norm_num) _ _
  have m : (1453/20800-s)^2-R^2 = 1453*(52*x-19)^2/432640000 := by
    rw [r]
    unfold s
    rw [show y=1-x by linarith only [p.total]]
    ring
  have u : s+R ≤ 1453/20800 ↔ R ≤ 1453/20800-s := by constructor <;> intro e <;> linarith only [e]
  have z : s+R = 1453/20800 ↔ R = 1453/20800-s := by constructor <;> intro e <;> linarith only [e]
  rw [k,u,z,← sq_le_sq₀ i v,← sq_eq_sq₀ i v]
  constructor
  · linarith only [m,sq_nonneg (52*x-19)]
  · constructor
    · intro f
      have z : (52*x-19)^2=0 := by linarith only [m,f]
      linarith only [sq_eq_zero_iff.mp z]
    · intro f
      have z : 52*x-19=0 := by linarith only [f]
      rw [z] at m
      linarith only [m]

theorem regression_bias : bayes firstG secondG (1/2) = 1453/20800 := by
  have k : ‖zz firstG secondG (1/2)‖ = 1/20 := by
    rw [firstG,secondG,damp_amp,Complex.norm_real,Real.norm_eq_abs]
    norm_num [pol]
  rw [bayes,k]
  norm_num only [aa,bb,cc,dd,firstG,secondG,lin,damp]
  have w : AtTop response (1453/20800) := by
    have k : Split (19/52) (33/52) := by constructor <;> norm_num
    exact ⟨fun _ _ e => (response_spec e).1,_,_,k,(response_spec k).2.mpr rfl⟩
  have h := top_unique (settled (7/800) (-7/800) (-21/800) (21/800) (1/20)) w
  convert h using 1
  norm_num

theorem regression_diamond : 2*bayes firstG secondG (1/2) = 1453/10400 := by
  rw [regression_bias]
  norm_num

end Probe
