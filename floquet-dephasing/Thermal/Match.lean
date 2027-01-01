module

public import Thermal.Tensor
public import Thermal.Sidebands

/-! Simultaneous channelwise matching. The scalar at zero is freely
specified. A continuity constraint on the callback is not imposed. -/

@[expose] public section

noncomputable section
namespace Thermal
open scoped ComplexConjugate
open Op

structure Band where
  ω : ℝ
  n : ℝ
  X : ℂ
  pos : 0 < ω
  occupation : 0 ≤ n
  active : Complex.normSq X ≠ 0

def matched (P : ℝ) (J F : ℝ → ℝ) (b : Band) :=
  transition P b.n (F b.ω) (F (-b.ω)) b.X (conj b.X) =
    target b.n (2*J b.ω * Complex.normSq b.X)

theorem matched_iff (P : ℝ) (hP : P ≠ 0) (J F : ℝ → ℝ) (b : Band) :
    matched P J F b ↔ F b.ω = J b.ω/P ∧ F (-b.ω) = 0 :=
  transition_iff P _ _ _ _ b.X b.occupation hP b.active

def callback (P : ℝ) (J : ℝ → ℝ) (c w : ℝ) :=
  if 0 < w then J w/P else if w = 0 then c/(2*P) else 0

theorem callback_band (P : ℝ) (hP : P ≠ 0) (J : ℝ → ℝ) (c : ℝ) (b : Band) :
    matched P J (callback P J c) b := by
  rw [matched_iff _ hP]
  simp [callback,b.pos,not_lt.mpr (neg_nonpos.mpr b.pos.le),b.pos.ne']

theorem callback_zero (P : ℝ) (hP : P ≠ 0) (J : ℝ → ℝ) (c : ℝ) :
    2*P*callback P J c 0 = c := by
  simp only [callback,lt_self_iff_false,↓reduceIte]
  exact mul_div_cancel₀ _ (mul_ne_zero (by norm_num) hP)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem tensor_additive (A B ρ : Op ι) (i j : ι) :
    tensor (fun s t => A s t + B s t) ρ i j =
    tensor A ρ i j + tensor B ρ i j := by
  simp only [tensor,row,add_mul,Finset.sum_add_distrib]
  split_ifs <;> ring

/-- Once the nonzero transfers agree, an arbitrary common transfer block
cancels from equality of the two complete generators. -/
theorem common_transfers (A : Op ι) (d : ι → ℝ) (s c : ℝ) :
    (∀ ρ i j, tensor (fun x y => A x y + diagonal (fun k => c*(d k)^2) x y) ρ i j =
      tensor A ρ i j + groupedZero s d ρ i j) ↔
    codeZero c d = groupedZero s d := by
  simp only [tensor_additive,add_right_inj]
  constructor
  · intro h
    funext ρ i j
    exact h ρ i j
  · intro h ρ i j
    exact congrFun (congrFun (congrFun h ρ) i) j

/-- A single nonnegative zero response, together with the correct
nonzero samples, exists exactly in the two stated classes. -/
theorem simultaneous_iff {κ : Type*} (bands : κ → Band) (A : Op ι)
    (d : ι → ℝ) (P s : ℝ) (J : ℝ → ℝ) (hP : 0 < P) (hs : 0 < s) (hn : Third ι) :
    (∃ F, 0 ≤ 2*P*F 0 ∧ (∀ k, matched P J F (bands k)) ∧
      ∀ ρ i j, tensor (fun x y => A x y + diagonal (fun l => (2*P*F 0)*(d l)^2) x y) ρ i j =
        tensor A ρ i j + groupedZero s d ρ i j) ↔
    (∀ i j, d i = d j) ∨ (∀ i j, i ≠ j → d i*d j = 0) := by
  rw [← generator_exact_iff s d hn hs]
  constructor
  · rintro ⟨F,hc,_,h⟩
    exact ⟨_,hc,(common_transfers _ _ _ _).mp h⟩
  · rintro ⟨c,hc,h⟩
    refine ⟨callback P J c,?_,fun k => callback_band _ hP.ne' _ _ _,?_⟩
    · rwa [callback_zero _ hP.ne']
    · rw [common_transfers,callback_zero _ hP.ne']
      exact h

end Thermal
