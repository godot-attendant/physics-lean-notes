module

public import Alloy.Square

/-! Maximal total simultaneous traffic without imposing reversibility. -/

@[expose] public section

noncomputable section
namespace Alloy

variable {a b c d x y z w u v h r s t f g p q l j k m n A B C D L H U V W : ℝ}

variable {w z : Four} {e : Edges}

def Edges.lower (e : Edges) (w : Four) : Four :=
  ⟨max 0 (e.ab+e.ac-w.a),max 0 (e.ab+e.bd-w.b),
    max 0 (e.cd+e.ac-w.c),max 0 (e.cd+e.bd-w.d)⟩
def Edges.upper (e : Edges) : Four :=
  ⟨min e.ab e.ac,min e.ab e.bd,min e.cd e.ac,min e.cd e.bd⟩
def Four.even (w : Four) := w.a+w.d
def Four.odd (w : Four) := w.b+w.c
def Edges.limit (e : Edges) := min e.upper.even e.upper.odd

def Fits (w : Four) (e : Edges) :=
  (e.lower w).even ≤ e.limit ∧ (e.lower w).odd ≤ e.limit
def Regular (w : Four) (e : Edges) := Valid w e e.upper

def fill (x y s : ℝ) := max x (s-y)
def best (w : Four) (e : Edges) : Four :=
  let a := fill (e.lower w).a e.upper.d e.limit
  let b := fill (e.lower w).b e.upper.c e.limit
  ⟨a,b,e.limit-b,e.limit-a⟩

theorem fill_bounds (hx : x ≤ u) (hy : y ≤ v) (hl : x+y ≤ s) (hu : s ≤ u+v) :
    (x ≤ fill x v s ∧ fill x v s ≤ u) ∧ (y ≤ s - fill x v s ∧ s - fill x v s ≤ v) := by
  have h : fill x v s ≤ s-y := max_le (by linarith) (by linarith)
  exact ⟨⟨le_max_left _ _,max_le hx (by linarith)⟩,
    by linarith only [h],by linarith only [show s-v ≤ fill x v s from le_max_right _ _]⟩

theorem best_valid (h : Regular w e) (hf : Fits w e) : Valid w e (best w e) := by
  have A := fill_bounds (x := (e.lower w).a) (y := (e.lower w).d)
    (u := e.upper.a) (v := e.upper.d) h.1.1 h.2.2.2.1 hf.1 (min_le_left _ _)
  have B := fill_bounds (x := (e.lower w).b) (y := (e.lower w).c)
    (u := e.upper.b) (v := e.upper.c) h.2.1.1 h.2.2.1.1 hf.2 (min_le_right _ _)
  exact ⟨A.1,B.1,B.2,A.2⟩

theorem best_balanced (w : Four) (e : Edges) : Balanced w e (best w e) := by
  rw [balance_iff]
  simp [best]

theorem best_total (w : Four) (e : Edges) : (best w e).total = 2*e.limit := by
  simp only [best,Four.total]
  ring

theorem traffic_cap (h : Valid w e z) (b : Balanced w e z) :
    Fits w e ∧ z.total ≤ 2*e.limit := by
  rw [balance_iff] at b
  have even : z.a+z.d ≤ e.limit :=
    le_min (add_le_add h.1.2 h.2.2.2.2) (b.le.trans (add_le_add h.2.1.2 h.2.2.1.2))
  refine ⟨⟨(add_le_add h.1.1 h.2.2.2.1).trans even,
    (add_le_add h.2.1.1 h.2.2.1.1).trans (b.ge.trans even)⟩,?_⟩
  unfold Four.total
  linarith only [b,even]

theorem feasible_iff (h : Regular w e) :
    (∃ z, Valid w e z ∧ Balanced w e z) ↔ Fits w e :=
  ⟨fun ⟨_,k,b⟩ => (traffic_cap k b).1,
    fun hf => ⟨_,best_valid h hf,best_balanced _ _⟩⟩

end Alloy
