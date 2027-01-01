module

public import Sky.Blocks
public import Sky.Clip

/-! Exact minimax cross-block repair under prescribed within-block covariances. -/

@[expose] public section

noncomputable section
namespace Sky

variable {a b c d x y z u v h r s t J : ℝ} {A B K : ℝ → ℝ} {m n i j : ℕ}

variable {p q : ℝ}

def radius (d b p q : ℝ) := (excess (d+b) (p+q) + excess (d-b) (p-q))/2

def Repairable (d b p q h : ℝ) :=
  ∃ x y z t : ℝ, Good d b x y z t ∧ |x-p| ≤ h ∧ |y-q| ≤ h ∧ |z-q| ≤ h ∧ |t-p| ≤ h

theorem radius_nec (e : Repairable d b p q h) : radius d b p q ≤ h := by
  obtain ⟨x,y,z,t,g,h1,h2,h3,h4⟩ := e
  let m := (x+t)/2
  let n := (y+z)/2
  have k : Safe d b m n := block_nec g
  have u := excess_lower k.1 (p+q)
  have v := excess_lower k.2 (p-q)
  have w : max |m-p| |n-q| ≤ h := max_le (mean_error h1 h4) (mean_error h2 h3)
  rw [show m+n-(p+q)=m-p+(n-q) by ring] at u
  rw [show m-n-(p-q)=m-p-(n-q) by ring] at v
  unfold radius
  linarith only [diamond (m-p) (n-q),u,v,w]

theorem radius_suff (a : |b| ≤ d) (k : radius d b p q ≤ h) :
    Repairable d b p q h := by
  have f : 0 ≤ d+b := by linarith only [(abs_le.mp a).1]
  have g : 0 ≤ d-b := by linarith only [(abs_le.mp a).2]
  let S := clip (d+b) (p+q)
  let T := clip (d-b) (p-q)
  let X := (S+T)/2
  let Y := (S-T)/2
  have e1 : X+Y=S := by unfold X Y;ring
  have e2 : X-Y=T := by unfold X Y;ring
  have c : Safe d b X Y := by
    rw [Safe,e1,e2]
    exact ⟨clip_ok f _,clip_ok g _⟩
  have u : |S-(p+q)| = excess (d+b) (p+q) := clip_error f _
  have v : |T-(p-q)| = excess (d-b) (p-q) := clip_error g _
  rw [show S-(p+q)=X-p+(Y-q) by rw [← e1];ring] at u
  rw [show T-(p-q)=X-p-(Y-q) by rw [← e2];ring] at v
  unfold radius at k
  have w : max |X-p| |Y-q| ≤ h := by linarith only [diamond (X-p) (Y-q),u,v,k]
  obtain ⟨a1,a2⟩ := max_le_iff.mp w
  exact ⟨X,Y,Y,X,block_suff c,a1,a2,a2,a1⟩

theorem radius_iff (a : |b| ≤ d) : Repairable d b p q h ↔ radius d b p q ≤ h :=
  ⟨radius_nec,radius_suff a⟩

theorem joint_frontier (a : |b| ≤ d) (f : 0 ≤ s) :
    Repairable (d+s) b p q h ↔
      (max 0 (|p+q|-(d+b)-s) + max 0 (|p-q|-(d-b)-s))/2 ≤ h := by
  rw [radius_iff (a.trans (le_add_of_nonneg_right f)),radius,excess,excess,
    show |p+q|-(d+s+b) = |p+q|-(d+b)-s by ring,
    show |p-q|-(d+s-b) = |p-q|-(d-b)-s by ring]

end Sky
