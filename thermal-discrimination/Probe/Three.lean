module

public import Probe.Cover

/-! Sharp universal upper bound in terms of alternating winning and losing priors. -/

@[expose] public section

noncomputable section
namespace Probe

variable {a b c d x y z u v h r s t l m k p q g j A B C D U V : ℝ}

variable {P Q : Process} {F : ℝ → Prop}

def FourWindows (P Q : Process) :=
  ∃ a b c d e f g : ℝ, 0 ≤ a ∧ a<b ∧ b<c ∧ c<d ∧ d<e ∧ e<f ∧ f<g ∧ g ≤ 1 ∧
    Win P Q a ∧ ¬ Win P Q b ∧ Win P Q c ∧ ¬ Win P Q d ∧
    Win P Q e ∧ ¬ Win P Q f ∧ Win P Q g

def ThreeWindows (P Q : Process) :=
  ∃ a b c d e : ℝ, 0 ≤ a ∧ a<b ∧ b<c ∧ c<d ∧ d<e ∧ e ≤ 1 ∧
    Win P Q a ∧ ¬ Win P Q b ∧ Win P Q c ∧ ¬ Win P Q d ∧ Win P Q e

theorem Blocks.separate (e : Blocks P Q F) (u : a < b) (v : b < c) (p : Unit b)
    (h : Win P Q b) (x : F a) (y : F c) : False :=
  e.2 b p (e.1 u v x y) h

theorem at_most_three (e : Law P) (f : Law Q) : ¬ FourWindows P Q := by
  rintro ⟨a,b,c,d,g,h,i,u,v,w,l,m,n,t,z,k1,j1,k2,j2,k3,j3,k4⟩
  obtain ⟨F,G,A,B,H⟩ := two_blocks e f
  have U : Unit a := ⟨u,by linarith⟩
  have V : Unit i := ⟨by linarith,z⟩
  have q (r : ℝ) (x : a < r) (y : r < i) (p : ¬ Win P Q r) : F r ∨ G r :=
    H r ⟨u.trans x.le,y.le.trans z⟩ (interior_bias e f U V x y k1 k4) p
  have s : Unit c := ⟨by linarith,by linarith⟩
  have r : Unit g := ⟨by linarith,by linarith⟩
  rcases q d (by linarith) (by linarith) j2 with p|p
  · have y := (q b v (by linarith) j1).resolve_left (fun x => A.separate w l s k2 x p)
    have x := (q h (by linarith) t j3).resolve_left (A.separate m n r k3 p)
    exact B.separate w (by linarith) s k2 y x
  · have y := (q b v (by linarith) j1).resolve_right (fun x => B.separate w l s k2 x p)
    have x := (q h (by linarith) t j3).resolve_right (B.separate m n r k3 p)
    exact A.separate w (by linarith) s k2 y x

end Probe
