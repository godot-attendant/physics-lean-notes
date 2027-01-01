module

public import Modal.Gauss

/-! From the unit endpoint factors to the folded current and field defect. -/

@[expose] public section

noncomputable section
namespace Modal
open scoped ComplexConjugate

theorem half_properties (u v h : ℂ) (hu : Complex.normSq u = 1)
    (hv : Complex.normSq v = 1) (hh : h^2 = v * conj u) :
    h * conj h = 1 ∧ u * h^2 = v := by
  have ht := congrArg Complex.normSq hh
  rw [pow_two, Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_conj, hv, hu] at ht
  have hone : Complex.normSq h = 1 := by
    nlinarith [Complex.normSq_nonneg h]
  constructor
  · rw [Complex.mul_conj, hone, Complex.ofReal_one]
  · rw [hh, mul_left_comm, Complex.mul_conj, hu, Complex.ofReal_one, mul_one]

def half (u v h : ℂ) (hu : Complex.normSq u = 1)
    (hv : Complex.normSq v = 1) (hh : h^2 = v * conj u) : HalfStep :=
  ⟨u,v,h,conj h,(half_properties _ _ _ hu hv hh).1,(half_properties _ _ _ hu hv hh).2⟩

/-- The conjugated factor in the actual mode loop is taken after exponentiation. -/
theorem modal_conjugate (h : ℂ) (m : ℕ) : conj (h ^ m) = (conj h) ^ m := by
  rw [map_pow]

def foldedJ (u v : Sweep) (d : HalfStep) (m : ℕ) (q μ p r : ℂ) :=
  angular q μ p r (d.raw m u.w) - angular q μ p r (d.raw m v.w)

theorem folded_term (u v : Sweep) (d : HalfStep) (m : ℕ) (q μ p r : ℂ)
    (hq : q ≠ 0) (hμ : μ ≠ 0) :
    angularDiv q μ (foldedJ u v d m q μ p r) =
      (p/r) * turn (u.w.minus v.w) (d.phase m) := by
  have sub (a b : ℂ) : angularDiv q μ (a-b) = angularDiv q μ a - angularDiv q μ b := by
    unfold angularDiv
    ring
  rw [foldedJ, sub, projected_source _ _ _ _ _ _ _ hq hμ,
    projected_source _ _ _ _ _ _ _ hq hμ, turn_sub, mul_sub]

theorem deposited_defect (u v : Sweep) (hu : u.valid) (hv : v.valid)
    (d : HalfStep) (m : ℕ) (q μ p r : ℂ) (hq : q ≠ 0) (hμ : μ ≠ 0) :
    foldBalance u v (d.phase m) (-1) (-1) (angularDiv q μ (foldedJ u v d m q μ p r)) =
      (1-p/r) * turn (u.w.minus v.w) (d.phase m) + 2 * (v.radial (d.phase m)).div := by
  rw [folded_term _ _ _ _ _ _ _ _ hq hμ, source_fold _ _ _ hu hv]

theorem projected_gauss (u v : Sweep) (hu : u.valid) (hv : v.valid) (d : HalfStep)
    (m : ℕ) (q μ p r : ℂ) (hq : q ≠ 0) (hμ : μ ≠ 0) (e : Cochain) (H : Magnetic) :
    let a := d.phase m
    let j := foldedCurrent u v a (-1) (-1) (angularDiv q μ (foldedJ u v d m q μ p r))
    let w := u.w.combine v.w (-1)
    gauss (ampere e H j) (w.b*a.new) - gauss e (w.a*a.old) =
      -((1-p/r)*turn (u.w.minus v.w) a + 2*(v.radial a).div) := by
  dsimp only
  rw [gauss_fold _ _ _ hu hv, folded_term _ _ _ _ _ _ _ _ hq hμ, required, turn_sub]
  ring

end Modal
