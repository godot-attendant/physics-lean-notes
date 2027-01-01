module

public import Thermal.Exact
public import Thermal.Optimal

/-! Rational witnesses for the four independent error bounds and the
effect of translating a three-level diagonal coupling. -/

@[expose] public section

noncomputable section
namespace Thermal.Examples
open Thermal.Star

def triCase : Frame := ⟨1,1/2,1/2,by norm_num,by norm_num,by norm_num⟩
def quadCase : Frame := ⟨1,0,1,by norm_num,by norm_num,by norm_num⟩
def leftCase : Frame := ⟨1,1/10,7/10,by norm_num,by norm_num,by norm_num⟩
def rightCase : Frame := ⟨1,3/10,9/10,by norm_num,by norm_num,by norm_num⟩

theorem tri_strict :
    triCase.tri = 1/6 ∧ triCase.quad < 1/6 ∧
    triCase.tiltL < 1/6 ∧ triCase.tiltR < 1/6 := by
  norm_num [triCase,Frame.tri,Frame.quad,Frame.tiltL,Frame.tiltR]

theorem quad_strict :
    quadCase.tri < 1/2 ∧ quadCase.quad = 1/2 ∧
    quadCase.tiltL < 1/2 ∧ quadCase.tiltR < 1/2 := by
  norm_num [quadCase,Frame.tri,Frame.quad,Frame.tiltL,Frame.tiltR]

theorem left_strict :
    leftCase.tri < 81/250 ∧ leftCase.quad < 81/250 ∧
    leftCase.tiltL = 81/250 ∧ leftCase.tiltR < 81/250 := by
  norm_num [leftCase,Frame.tri,Frame.quad,Frame.tiltL,Frame.tiltR]

theorem right_strict :
    rightCase.tri < 81/250 ∧ rightCase.quad < 81/250 ∧
    rightCase.tiltL < 81/250 ∧ rightCase.tiltR = 81/250 := by
  norm_num [rightCase,Frame.tri,Frame.quad,Frame.tiltL,Frame.tiltR]

def balanced : Frame := ⟨2,1,1,by norm_num,by norm_num,by norm_num⟩

theorem projector_benchmark : balanced.optimum = 2/3 := by
  norm_num [balanced,Frame.optimum,Frame.tri,Frame.quad,Frame.tiltL,Frame.tiltR,
    max_def]

def fitsThree (x y z e : ℝ) : Prop :=
  ∃ c, 0 ≤ c ∧ within e (independent c x y) (grouped 1 x y) ∧
    within e (independent c x z) (grouped 1 x z) ∧
    within e (independent c y z) (grouped 1 y z)

theorem scalar_centered (e : ℝ) : fitsThree (-1) 0 1 e ↔ 2/3 ≤ e := by
  simp only [fitsThree,independent,grouped,within_iff]
  constructor
  · rintro ⟨c,_,⟨_,h₁⟩,⟨h₂,_⟩,_⟩
    linarith
  · intro h
    refine ⟨5/3,by norm_num,?_,?_,?_⟩ <;> constructor <;> linarith

theorem scalar_shifted (e : ℝ) : fitsThree 0 1 2 e ↔ 16/9 ≤ e := by
  simp only [fitsThree,independent,grouped,within_iff]
  constructor
  · rintro ⟨c,_,_,⟨h₁,_⟩,⟨_,h₂⟩⟩
    linarith
  · intro h
    refine ⟨5/9,by norm_num,?_,?_,?_⟩ <;> constructor <;> linarith

end Thermal.Examples
