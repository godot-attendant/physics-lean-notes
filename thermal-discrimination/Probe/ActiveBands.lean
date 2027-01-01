module

public import Probe.Prior
public import Probe.Open

/-! The fixed-mean advantage set has at most three components. -/

@[expose] public section

noncomputable section
namespace Probe

variable {a b c d x y z u v h r s t l m k p q g j A B C D U V : ℝ}

variable {P Q : Process}

def FourActive (P Q : Process) :=
  ∃ a b c d e f g : ℝ, 0 ≤ a ∧ a<b ∧ b<c ∧ c<d ∧ d<e ∧ e<f ∧ f<g ∧ g ≤ 1 ∧
    activeAt P Q a ∧ ¬ activeAt P Q b ∧ activeAt P Q c ∧ ¬ activeAt P Q d ∧
    activeAt P Q e ∧ ¬ activeAt P Q f ∧ activeAt P Q g

def ThreeActive (P Q : Process) :=
  ∃ a b c d e : ℝ, 0 ≤ a ∧ a<b ∧ b<c ∧ c<d ∧ d<e ∧ e ≤ 1 ∧
    activeAt P Q a ∧ ¬ activeAt P Q b ∧ activeAt P Q c ∧ ¬ activeAt P Q d ∧ activeAt P Q e

def TwoActive (P Q : Process) :=
  ∃ a b c : ℝ, 0 ≤ a ∧ a<b ∧ b<c ∧ c ≤ 1 ∧
    activeAt P Q a ∧ ¬ activeAt P Q b ∧ activeAt P Q c

theorem no_other_gap (e : Law P) (f : Law Q) (p : Unit a) (q : Unit c)
    (x : a < b) (y : b < c) (g : activeAt P Q a) (k : activeAt P Q c) (w : ¬ activeAt P Q b) :
    0 < cut P Q b ∧ (zz P Q b = 0 ∨ quiet P Q b) := by
  have v := (connected_cut e f x y ⟨p,g.1⟩ ⟨q,k.1⟩).2
  refine ⟨v,?_⟩
  by_contra! h
  exact w ⟨v,h⟩

theorem no_four_active (e : Law P) (f : Law Q) : ¬ FourActive P Q := by
  rintro ⟨a,b,c,d,g,h,i,u,v,w,l,m,n,t,z,k1,j1,k2,j2,k3,j3,k4⟩
  have U : Unit a := ⟨u,by linarith⟩
  have V : Unit i := ⟨by linarith,z⟩
  have H {r : ℝ} (p : a < r) (q : r < i) := no_other_gap e f U V p q k1 k4
  have s := (H v (by linarith) j1).2
  have r := (H (by linarith : a < h) t j3).2
  rcases (H (by linarith : a < d) (by linarith) j2).2 with p|p
  · have a1 := s.resolve_left (fun x => k2.2.1 (cancelled P Q w l x p))
    have a2 := r.resolve_left (fun x => k3.2.1 (cancelled P Q m n p x))
    exact k2.2.2 (quiet_interval P Q w (by linarith : c < h) a1 a2)
  · have a1 := s.resolve_right (fun x => k2.2.2 (quiet_interval P Q w l x p))
    have a2 := r.resolve_right (fun x => k3.2.2 (quiet_interval P Q m n p x))
    exact k2.2.1 (cancelled P Q w (by linarith : c < h) a1 a2)

theorem open_active (P Q : Process) : IsOpen {r | activeAt P Q r} := by
  have p : Continuous (bb P Q) := by unfold bb lin;fun_prop
  have q : Continuous (cc P Q) := by unfold cc lin;fun_prop
  have z : Continuous (zz P Q) := by unfold zz;fun_prop
  have c : Continuous (cut P Q) := by unfold cut zz aa dd lin;fun_prop
  have eq : {r | activeAt P Q r} =
      {r | 0 < cut P Q r} ∩ ({r | zz P Q r ≠ 0} ∩
        ({r | bb P Q r ≠ 0} ∪ {r | cc P Q r ≠ 0})) := by
    ext
    simp only [Set.mem_ofPred_eq,activeAt,quiet,not_and_or,Set.mem_inter_iff,Set.mem_union,ne_eq]
  rw [eq]
  exact (isOpen_lt continuous_const c).inter ((isOpen_ne_fun z continuous_const).inter
    ((isOpen_ne_fun p continuous_const).union (isOpen_ne_fun q continuous_const)))

end Probe
