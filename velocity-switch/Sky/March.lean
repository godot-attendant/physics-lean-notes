module

public import Sky.Arc
public import Sky.Panel

/-! Rigidity via overlapping intervals on a rational chart. -/

@[expose] public section

noncomputable section
namespace Sky

variable {a b c d x y z u v h r s t J : ℝ} {A B K : ℝ → ℝ} {m n i j : ℕ}

def Predicts (n : ℕ) (A : ℝ → ℝ) :=
  ∀ (f : Fin n → ℝ), Function.Injective f → ∀ x : ℝ, ∃ w, ∀ q,
    errorRow A (fun i => arc (f i)) w (arc x) q = 0

def sameHere (K A : ℝ → ℝ) (x : ℝ) := K (ip (arc x) (arc (-1))) = A (ip (arc x) (arc (-1)))

theorem march_step (pred : Predicts n A) (ok : Panels n K)
    (o : Boundary c) (local_eq : ∀ t, c < t → K t = A t)
    (h : ∀ t ∈ Set.Icc a (a+reach c), sameHere K A t)
    (v : x ∈ Set.Icc (a+reach c) (a+reach c+reach c)) : sameHere K A x := by
  have d := reach_pos o
  have : Infinite (Set.Ioo a (a+reach c)) := Set.Ioo.infinite (lt_add_of_pos_right a d)
  let z := Infinite.natEmbedding (Set.Ioo a (a+reach c))
  let f := fun i : Fin n => (z i.val).val
  have j : Function.Injective f :=
    Subtype.val_injective.comp (z.injective.comp Fin.val_injective)
  have r (i : Fin n) : f i ∈ Set.Icc a (a+reach c) := Set.Ioo_subset_Icc_self (z i.val).property
  obtain ⟨w,hw⟩ := pred f j x
  refine propagate ok hw (local_eq _ o.right) ?_ ?_ (fun i => h _ (r i))
  · intro i
    apply local_eq
    apply arc_close o
    rw [abs_le]
    constructor <;> linarith only [d,(r i).1,(r i).2,v.1,v.2]
  · intro i j
    apply local_eq
    apply arc_close o
    rw [abs_le]
    constructor <;> linarith only [d,(r i).1,(r i).2,(r j).1,(r j).2]

theorem march (pred : Predicts n A) (ok : Panels n K)
    (o : Boundary c) (local_eq : ∀ t, c < t → K t = A t)
    (m : ℕ) (x : ℝ) (l : -1 ≤ x) (r : x ≤ -1+(m+1:ℝ)*reach c) :
    sameHere K A x := by
  have d := reach_pos o
  induction m generalizing x with
  | zero =>
    apply local_eq
    apply arc_close o
    push_cast at r
    rw [abs_le]
    constructor <;> linarith only [l,r,d]
  | succ m ih =>
    push_cast at r
    rcases le_total x (-1+(m+1:ℝ)*reach c) with z|z
    · exact ih x l z
    · have y : 0 ≤ (m:ℝ)*reach c := by positivity
      refine march_step (a := -1+(m:ℝ)*reach c) pred ok o local_eq ?_ ?_
      · intro t ht
        exact ih t (by linarith only [ht.1,y]) (by linarith only [ht.2])
      · exact ⟨by linarith only [z],by linarith only [r]⟩

theorem rigidity (pred : Predicts n A) (ok : Panels n K)
    (o : Boundary c) (local_eq : ∀ t, c < t → K t = A t) (z : t ∈ Set.Icc (-1:ℝ) 1) :
    K t = A t := by
  obtain ⟨x,h,rfl⟩ := arc_range z
  have d := reach_pos o
  obtain ⟨m,v⟩ := exists_nat_gt (2/reach c)
  have u := (div_lt_iff₀ d).mp v
  exact march pred ok o local_eq m x h.1 (by linarith only [d,u,h.2])

end Sky
