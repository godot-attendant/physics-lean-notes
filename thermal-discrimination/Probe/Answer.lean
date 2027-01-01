module

public import Probe.Optimize
public import Probe.Bridge

/-! A piecewise radical value and its exact endpoint threshold for arbitrary priors. -/

@[expose] public section

noncomputable section
namespace Probe

variable {a b c d x y z u v h r s t l m k p q g j A B C D U V : ℝ}

def extra (A D U h : ℝ) := if 2*U-A*h ≤ 0 then 0 else gain A D h (2*U-A*h)

def answer (A B C D U : ℝ) :=
  if D+C ≤ A+B then A+B+extra A D U (A+B-(D+C))
  else D+C+extra D A U (D+C-(A+B))

def score (a b c d g : ℝ) := answer |a| |b| |c| |d| (curvature a d g)

def threshold (A B C D U : ℝ) := 2*U -
  A*max 0 (A+B-(D+C))-D*max 0 (D+C-(A+B))

theorem Data.top (e : Data A D U h) : AtTop (excess A D U h) (extra A D U h) := by
  rw [extra]
  split
  · exact e.zero (by assumption)
  · exact e.active_top ((show Active A D h (2*U-A*h) from
      ⟨e.a,e.d,e.gap,by linarith⟩).contact)

theorem Data.strict_iff (e : Data A D U h) :
    0 < extra A D U h ↔ 0 < 2*U-A*h := by
  rw [extra]
  split
  · constructor <;> intro t <;> linarith
  · have w : Active A D h (2*U-A*h) := ⟨e.a,e.d,e.gap,by linarith⟩
    exact ⟨fun _ => w.strict,fun _ => w.gain_pos⟩

theorem translate (e : Split x y) (A B C D U : ℝ) :
    curve A B C D U x y = A+B+excess A D U (A+B-(D+C)) x y := by
  unfold curve excess
  linear_combination (A+B)*e.total

theorem heavier (p : 0 ≤ A) (q : 0 ≤ D) (k : 0 ≤ U) (w : D+C ≤ A+B) :
    AtTop (curve A B C D U) (A+B+extra A D U (A+B-(D+C))) := by
  have e : Data A D U (A+B-(D+C)) := ⟨p,q,k,sub_nonneg.mpr w⟩
  obtain ⟨f,x,y,t,v⟩ := e.top
  constructor
  · intro x y s
    rw [translate s]
    exact add_le_add_right (f x y s) _
  · exact ⟨x,y,t,by rw [translate t,v]⟩

theorem solve (p : 0 ≤ A) (q : 0 ≤ D) (k : 0 ≤ U) (B C : ℝ) :
    AtTop (curve A B C D U) (answer A B C D U) := by
  rw [answer]
  split
  · exact heavier p q k (by assumption)
  · obtain ⟨f,x,y,t,v⟩ := heavier q p k (by linarith : A+B ≤ D+C)
    exact ⟨fun u v r => by rw [← rev_curve];exact f v u r.swap,
      y,x,t.swap,by rw [← rev_curve];exact v⟩

theorem settled (a b c d g : ℝ) : AtTop (assist a b c d g) (score a b c d g) :=
  solve (abs_nonneg _) (abs_nonneg _) (curvature_pos _ _ _) _ _

theorem beats_iff (p : 0 ≤ A) (q : 0 ≤ D) (k : 0 ≤ U) (B C : ℝ) :
    max (A+B) (D+C) < answer A B C D U ↔ 0 < threshold A B C D U := by
  rw [answer,threshold]
  split
  · rename_i e
    have w : Data A D U (A+B-(D+C)) := ⟨p,q,k,sub_nonneg.mpr e⟩
    rw [max_eq_left e,max_eq_right w.gap,max_eq_left (sub_nonpos.mpr e),mul_zero,
      sub_zero,lt_add_iff_pos_right,w.strict_iff]
  · rename_i e
    have w : Data D A U (D+C-(A+B)) := ⟨q,p,k,sub_nonneg.mpr (le_of_not_ge e)⟩
    rw [max_eq_right (le_of_not_ge e),max_eq_right w.gap,
      max_eq_left (sub_nonpos.mpr (le_of_not_ge e)),mul_zero,
      sub_zero,lt_add_iff_pos_right,w.strict_iff]

end Probe
