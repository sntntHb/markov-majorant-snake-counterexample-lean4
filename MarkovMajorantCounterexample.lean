/-!
Counterexample to the Folklore Conjecture on Markov's Inequality with a Majorant
(Geno Nikolov, "Snake polynomials with positive Chebyshev expansions", Problem 1,
in *Open problems on polynomials, their zero distribution and related questions: 2023*,
arXiv:2312.07754, lines 653-678).

Summary of results proved in this file (pure Lean 4 v4.36.0 core, zero external imports):
1. `OField`: self-contained typeclass for linear ordered fields, instantiated for `Rat`.
2. `poly_diff_quotient_bound`: exact quadratic Taylor remainder bound linking formal
   polynomial differentiation `deriv` to the calculus difference quotient.
3. `snake_unique`: complete algebraic proof (via Ruffini factor division, root counting,
   and the Lagrange leading-coefficient identity) that for every `n : Nat` and every
   majorant `mu : F -> F` over any ordered field `F`, the `n`-th snake polynomial is
   unique up to orientation (`+-1`).
4. `nikolov_markov_majorant_counterexample`: for `n = 5`, `k = 1`, and the strictly
   positive smooth even quartic polynomial majorant
     `mu(x) = 2000 * x^4 - 3215 * x^2 + 1296`,
   the unique (up to sign) 5th snake polynomial is
     `omega(x) = 2500 * x^5 - 4075 * x^3 + 1656 * x`,
   which satisfies `||omega'||_{[-1,1]} = 1931`, whereas `p(x) = mu(x)` satisfies
   `deg(p) <= 5`, `|p(x)| <= mu(x)` on `[-1, 1]`, and `|p'(1/2)| = 2215 > 1931`.
   Thus `M_{1,mu} >= 2215 > 1931 = ||omega_mu'||_{[-1,1]}`, refuting the folklore conjecture.
-/

class OField (F : Type) extends Zero F, One F, Add F, Sub F, Mul F, Neg F, Inv F, Div F, LE F, LT F where
  add_assoc : ∀ a b c : F, (a + b) + c = a + (b + c)
  add_comm : ∀ a b : F, a + b = b + a
  zero_add : ∀ a : F, 0 + a = a
  add_neg_cancel : ∀ a : F, a + (-a) = 0
  sub_eq_add_neg : ∀ a b : F, a - b = a + (-b)
  mul_assoc : ∀ a b c : F, (a * b) * c = a * (b * c)
  mul_comm : ∀ a b : F, a * b = b * a
  one_mul : ∀ a : F, 1 * a = a
  left_distrib : ∀ a b c : F, a * (b + c) = a * b + a * c
  zero_ne_one : (0 : F) ≠ 1
  mul_inv_cancel : ∀ a : F, a ≠ 0 → a * a⁻¹ = 1
  div_eq_mul_inv : ∀ a b : F, a / b = a * b⁻¹
  le_refl : ∀ a : F, a ≤ a
  le_trans : ∀ {a b c : F}, a ≤ b → b ≤ c → a ≤ c
  le_antisymm : ∀ {a b : F}, a ≤ b → b ≤ a → a = b
  le_total : ∀ a b : F, a ≤ b ∨ b ≤ a
  lt_iff_le_not_le : ∀ a b : F, a < b ↔ a ≤ b ∧ ¬ b ≤ a
  add_le_add_left : ∀ {a b : F} (c : F), a ≤ b → c + a ≤ c + b
  mul_nonneg : ∀ {a b : F}, 0 ≤ a → 0 ≤ b → 0 ≤ a * b

instance : OField Rat where
  add_assoc := Rat.add_assoc
  add_comm := Rat.add_comm
  zero_add := Rat.zero_add
  add_neg_cancel := Rat.add_neg_cancel
  sub_eq_add_neg := Rat.sub_eq_add_neg
  mul_assoc := Rat.mul_assoc
  mul_comm := Rat.mul_comm
  one_mul := Rat.one_mul
  left_distrib := Rat.mul_add
  zero_ne_one := by decide
  mul_inv_cancel := Rat.mul_inv_cancel
  div_eq_mul_inv := Rat.div_def
  le_refl := fun _ => Rat.le_refl
  le_trans := Rat.le_trans
  le_antisymm := Rat.le_antisymm
  le_total := fun _ _ => Rat.le_total
  lt_iff_le_not_le := fun a b => by
    constructor
    · intro h
      refine ⟨Rat.le_of_lt h, fun hba => ?_⟩
      exact (Rat.not_le.mpr h) hba
    · rintro ⟨_, hnba⟩
      exact Rat.not_le.mp hnba
  add_le_add_left := fun c h => Rat.add_le_add_left.mpr h
  mul_nonneg := Rat.mul_nonneg

namespace OField

section BasicAlgebra

variable {F : Type} [OField F]

theorem add_zero (a : F) : a + 0 = a := by
  rw [add_comm, zero_add]

theorem neg_add_cancel (a : F) : -a + a = 0 := by
  rw [add_comm, add_neg_cancel]

theorem mul_one (a : F) : a * 1 = a := by
  rw [mul_comm, one_mul]

theorem right_distrib (a b c : F) : (a + b) * c = a * c + b * c := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]

theorem inv_mul_cancel {a : F} (ha : a ≠ 0) : a⁻¹ * a = 1 := by
  rw [mul_comm, mul_inv_cancel a ha]

theorem add_left_cancel {a b c : F} (h : a + b = a + c) : b = c := by
  have h1 : -a + (a + b) = -a + (a + c) := congrArg (-a + ·) h
  rw [← add_assoc, ← add_assoc, neg_add_cancel, zero_add, zero_add] at h1
  exact h1

theorem add_right_cancel {a b c : F} (h : a + c = b + c) : a = b := by
  rw [add_comm a c, add_comm b c] at h
  exact add_left_cancel h

theorem mul_zero (a : F) : a * 0 = 0 := by
  have h : a * 0 + a * 0 = a * 0 + 0 := by
    calc a * 0 + a * 0 = a * (0 + 0) := by rw [← left_distrib]
    _ = a * 0 := by rw [zero_add]
    _ = a * 0 + 0 := by rw [add_zero]
  exact add_left_cancel h

theorem zero_mul (a : F) : 0 * a = 0 := by
  rw [mul_comm, mul_zero]

theorem neg_eq_of_add_eq_zero {a b : F} (h : a + b = 0) : -a = b := by
  have h1 : -a + (a + b) = -a + 0 := congrArg (-a + ·) h
  rw [← add_assoc, neg_add_cancel, zero_add, add_zero] at h1
  exact h1.symm

theorem neg_zero : -(0 : F) = 0 :=
  neg_eq_of_add_eq_zero (add_zero 0)

theorem neg_neg (a : F) : -(-a) = a :=
  neg_eq_of_add_eq_zero (neg_add_cancel a)

theorem neg_add (a b : F) : -(a + b) = -a + -b := by
  apply neg_eq_of_add_eq_zero
  calc (a + b) + (-a + -b) = a + (b + (-a + -b)) := by rw [add_assoc]
  _ = a + ((-a + -b) + b) := by rw [add_comm b (-a + -b)]
  _ = a + (-a + (-b + b)) := by rw [add_assoc (-a) (-b) b]
  _ = (a + -a) + (-b + b) := by rw [← add_assoc]
  _ = 0 + 0 := by rw [add_neg_cancel, neg_add_cancel]
  _ = 0 := add_zero 0

theorem neg_mul (a b : F) : (-a) * b = -(a * b) := by
  apply Eq.symm
  apply neg_eq_of_add_eq_zero
  rw [← right_distrib, add_neg_cancel, zero_mul]

theorem mul_neg (a b : F) : a * (-b) = -(a * b) := by
  rw [mul_comm, neg_mul, mul_comm]

theorem neg_mul_neg (a b : F) : (-a) * (-b) = a * b := by
  rw [neg_mul, mul_neg, neg_neg]

theorem neg_one_mul (a : F) : (-1 : F) * a = -a := by
  rw [neg_mul, one_mul]

theorem sub_self (a : F) : a - a = 0 := by
  rw [sub_eq_add_neg, add_neg_cancel]

theorem add_sub_cancel (a b : F) : (a + b) - b = a := by
  rw [sub_eq_add_neg, add_assoc, add_neg_cancel, add_zero]

theorem sub_add_cancel (a b : F) : (a - b) + b = a := by
  rw [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero]

theorem sub_zero (a : F) : a - 0 = a := by
  rw [sub_eq_add_neg, neg_zero, add_zero]

theorem zero_sub (a : F) : 0 - a = -a := by
  rw [sub_eq_add_neg, zero_add]

theorem neg_sub (a b : F) : -(a - b) = b - a := by
  rw [sub_eq_add_neg, neg_add, neg_neg, add_comm, ← sub_eq_add_neg]

theorem mul_sub (a b c : F) : a * (b - c) = a * b - a * c := by
  rw [sub_eq_add_neg, left_distrib, mul_neg, ← sub_eq_add_neg]

theorem sub_mul (a b c : F) : (a - b) * c = a * c - b * c := by
  rw [sub_eq_add_neg, right_distrib, neg_mul, ← sub_eq_add_neg]

theorem mul_eq_zero {a b : F} (h : a * b = 0) : a = 0 ∨ b = 0 := by
  by_cases ha : a = 0
  · exact Or.inl ha
  · right
    have h1 : a⁻¹ * (a * b) = a⁻¹ * 0 := congrArg (a⁻¹ * ·) h
    rw [← mul_assoc, inv_mul_cancel ha, one_mul, mul_zero] at h1
    exact h1

theorem mul_ne_zero {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  intro h
  rcases mul_eq_zero h with h1 | h2
  · exact ha h1
  · exact hb h2

theorem div_mul_cancel {a b : F} (hb : b ≠ 0) : (a / b) * b = a := by
  rw [div_eq_mul_inv, mul_assoc, inv_mul_cancel hb, mul_one]

theorem mul_div_cancel {a b : F} (hb : b ≠ 0) : b * (a / b) = a := by
  rw [mul_comm, div_mul_cancel hb]

theorem mul_div_cancel_right {a b : F} (hb : b ≠ 0) : (a * b) / b = a := by
  rw [div_eq_mul_inv, mul_assoc, mul_inv_cancel b hb, mul_one]

theorem div_self {a : F} (ha : a ≠ 0) : a / a = 1 := by
  rw [div_eq_mul_inv, mul_inv_cancel a ha]

theorem add_div (a b c : F) : (a + b) / c = a / c + b / c := by
  rw [div_eq_mul_inv, right_distrib, ← div_eq_mul_inv, ← div_eq_mul_inv]

theorem zero_div (a : F) : 0 / a = 0 := by
  rw [div_eq_mul_inv, zero_mul]

theorem neg_div (a b : F) : (-a) / b = -(a / b) := by
  rw [div_eq_mul_inv, neg_mul, ← div_eq_mul_inv]

theorem mul_div_assoc (a b c : F) : a * (b / c) = (a * b) / c := by
  rw [div_eq_mul_inv, ← mul_assoc, ← div_eq_mul_inv]

-- Order lemmas

theorem le_of_lt {a b : F} (h : a < b) : a ≤ b :=
  ((lt_iff_le_not_le a b).mp h).1

theorem not_le_of_lt {a b : F} (h : a < b) : ¬ b ≤ a :=
  ((lt_iff_le_not_le a b).mp h).2

theorem lt_of_not_le {a b : F} (h : ¬ b ≤ a) : a < b := by
  rcases le_total a b with hab | hba
  · exact (lt_iff_le_not_le a b).mpr ⟨hab, h⟩
  · exact absurd hba h

theorem lt_iff_not_le {a b : F} : a < b ↔ ¬ b ≤ a :=
  ⟨not_le_of_lt, lt_of_not_le⟩

theorem le_iff_not_lt {a b : F} : a ≤ b ↔ ¬ b < a := by
  rw [lt_iff_not_le]
  exact ⟨fun h hn => hn h, fun h => Classical.byContradiction h⟩

theorem ne_of_lt {a b : F} (h : a < b) : a ≠ b := by
  intro heq
  subst heq
  exact not_le_of_lt h (le_refl a)

theorem lt_of_le_of_ne {a b : F} (hle : a ≤ b) (hne : a ≠ b) : a < b := by
  rw [lt_iff_le_not_le]
  refine ⟨hle, fun hba => hne (le_antisymm hle hba)⟩

theorem lt_trans {a b c : F} (hab : a < b) (hbc : b < c) : a < c := by
  apply lt_of_not_le
  intro hca
  have hba : b ≤ a := le_trans (le_of_lt hbc) hca
  exact not_le_of_lt hab hba

theorem lt_of_lt_of_le {a b c : F} (hab : a < b) (hbc : b ≤ c) : a < c := by
  apply lt_of_not_le
  intro hca
  exact not_le_of_lt hab (le_trans hbc hca)

theorem lt_of_le_of_lt {a b c : F} (hab : a ≤ b) (hbc : b < c) : a < c := by
  apply lt_of_not_le
  intro hca
  exact not_le_of_lt hbc (le_trans hca hab)

theorem add_le_add_right {a b : F} (c : F) (h : a ≤ b) : a + c ≤ b + c := by
  rw [add_comm a c, add_comm b c]
  exact add_le_add_left c h

theorem add_le_add {a b c d : F} (hab : a ≤ b) (hcd : c ≤ d) : a + c ≤ b + d :=
  le_trans (add_le_add_right c hab) (add_le_add_left b hcd)

theorem add_nonneg {a b : F} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by
  have h := add_le_add ha hb
  rwa [add_zero] at h

theorem add_pos {a b : F} (ha : 0 < a) (hb : 0 < b) : 0 < a + b := by
  apply lt_of_le_of_ne (add_nonneg (le_of_lt ha) (le_of_lt hb))
  intro heq
  have hle : a + b ≤ 0 := by rw [← heq]; exact le_refl 0
  have ha0 : a ≤ -b := by
    have := add_le_add_right (-b) hle
    rwa [add_assoc, add_neg_cancel, add_zero, zero_add] at this
  have h0b : 0 ≤ -b := le_trans (le_of_lt ha) ha0
  have hb0 : b ≤ 0 := by
    have := add_le_add_right b h0b
    rwa [zero_add, neg_add_cancel] at this
  exact not_le_of_lt hb hb0

theorem add_pos_of_pos_of_nonneg {a b : F} (ha : 0 < a) (hb : 0 ≤ b) : 0 < a + b := by
  have h : 0 + 0 < a + b := by
    apply lt_of_not_le
    intro hle
    have h1 := add_le_add_right (-b) hle
    rw [zero_add, add_assoc, add_neg_cancel, add_zero] at h1
    have hb0 : -b ≤ 0 := by
      have := add_le_add_right (-b) hb
      rwa [zero_add, add_neg_cancel] at this
    have h2 : a ≤ 0 := le_trans (by rwa [zero_add] at h1) hb0
    exact not_le_of_lt ha h2
  rwa [zero_add] at h

theorem add_pos_of_nonneg_of_pos {a b : F} (ha : 0 ≤ a) (hb : 0 < b) : 0 < a + b := by
  rw [add_comm]
  exact add_pos_of_pos_of_nonneg hb ha

theorem sub_nonneg {a b : F} : 0 ≤ a - b ↔ b ≤ a := by
  constructor
  · intro h
    have h1 := add_le_add_right b h
    rwa [zero_add, sub_add_cancel] at h1
  · intro h
    have h1 := add_le_add_right (-b) h
    rwa [add_neg_cancel, ← sub_eq_add_neg] at h1

theorem sub_pos {a b : F} : 0 < a - b ↔ b < a := by
  rw [lt_iff_le_not_le, lt_iff_le_not_le, sub_nonneg]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun hba => h2 ?_⟩
    have hba' : 0 ≤ b - a := sub_nonneg.mpr hba
    have h3 := add_le_add_right (a - b) hba'
    rw [zero_add] at h3
    have heq : (b - a) + (a - b) = 0 := by
      rw [sub_eq_add_neg, sub_eq_add_neg]
      calc (b + -a) + (a + -b) = b + ((-a + a) + -b) := by rw [add_assoc, ← add_assoc (-a) a (-b)]
      _ = b + -b := by rw [neg_add_cancel, zero_add]
      _ = 0 := add_neg_cancel b
    rw [heq] at h3
    exact h3
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun hle => h2 ?_⟩
    have h3 := add_le_add_right b hle
    rwa [sub_add_cancel, zero_add] at h3

theorem neg_nonneg {a : F} : 0 ≤ -a ↔ a ≤ 0 := by
  have := @sub_nonneg F _ 0 a
  rwa [zero_sub] at this

theorem neg_nonpos {a : F} : -a ≤ 0 ↔ 0 ≤ a := by
  constructor
  · intro h
    have := add_le_add_right a h
    rwa [neg_add_cancel, zero_add] at this
  · intro h
    have := add_le_add_right (-a) h
    rwa [zero_add, add_neg_cancel] at this

theorem neg_pos {a : F} : 0 < -a ↔ a < 0 := by
  have := @sub_pos F _ 0 a
  rwa [zero_sub] at this

theorem neg_le_neg {a b : F} (h : a ≤ b) : -b ≤ -a := by
  have h1 : 0 ≤ b - a := sub_nonneg.mpr h
  have h2 : b - a = -a - -b := by rw [sub_eq_add_neg, sub_eq_add_neg, neg_neg, add_comm]
  rw [h2] at h1
  exact sub_nonneg.mp h1

theorem zero_lt_one : (0 : F) < 1 := by
  rcases le_total (0 : F) 1 with h01 | h10
  · exact lt_of_le_of_ne h01 zero_ne_one
  · have hneg : (0 : F) ≤ -1 := neg_nonneg.mpr h10
    have hsq : (0 : F) ≤ (-1 : F) * (-1) := mul_nonneg hneg hneg
    rw [neg_mul_neg, one_mul] at hsq
    exact absurd (le_antisymm hsq h10) zero_ne_one

theorem sq_nonneg (a : F) : 0 ≤ a * a := by
  rcases le_total 0 a with ha | ha
  · exact mul_nonneg ha ha
  · have hna : 0 ≤ -a := neg_nonneg.mpr ha
    have := mul_nonneg hna hna
    rwa [neg_mul_neg] at this

theorem mul_pos {a b : F} (ha : 0 < a) (hb : 0 < b) : 0 < a * b :=
  lt_of_le_of_ne (mul_nonneg (le_of_lt ha) (le_of_lt hb))
    (Ne.symm (mul_ne_zero (Ne.symm (ne_of_lt ha)) (Ne.symm (ne_of_lt hb))))

theorem inv_pos {a : F} (ha : 0 < a) : 0 < a⁻¹ := by
  apply lt_of_not_le
  intro hle
  have h1 : 0 ≤ -a⁻¹ := neg_nonneg.mpr hle
  have h2 : 0 ≤ a * (-a⁻¹) := mul_nonneg (le_of_lt ha) h1
  rw [mul_neg, mul_inv_cancel a (Ne.symm (ne_of_lt ha))] at h2
  have h3 : (1 : F) ≤ 0 := neg_nonneg.mp h2
  exact not_le_of_lt (zero_lt_one (F := F)) h3

theorem div_pos {a b : F} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  rw [div_eq_mul_inv]
  exact mul_pos ha (inv_pos hb)

theorem div_nonneg {a b : F} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b := by
  rw [div_eq_mul_inv]
  exact mul_nonneg ha (le_of_lt (inv_pos hb))

theorem mul_le_mul_of_nonneg_left {a b c : F} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b := by
  apply sub_nonneg.mp
  rw [← mul_sub]
  exact mul_nonneg hc (sub_nonneg.mpr h)

theorem mul_le_mul_of_nonneg_right {a b c : F} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c := by
  rw [mul_comm a c, mul_comm b c]
  exact mul_le_mul_of_nonneg_left h hc

noncomputable def absF (a : F) : F := @ite F (0 ≤ a) (Classical.propDecidable _) a (-a)

theorem absF_of_nonneg {a : F} (ha : 0 ≤ a) : absF a = a := by
  simp only [absF]; split <;> trivial

theorem absF_of_neg {a : F} (ha : a < 0) : absF a = -a := by
  have h : ¬ (0 ≤ a) := fun h0 => not_le_of_lt ha h0
  simp only [absF]; split <;> first | contradiction | rfl

theorem absF_nonneg (a : F) : 0 ≤ absF a := by
  by_cases ha : 0 ≤ a
  · rw [absF_of_nonneg ha]; exact ha
  · rw [absF_of_neg (lt_of_not_le ha)]; exact neg_nonneg.mpr (le_of_lt (lt_of_not_le ha))

theorem le_absF (a : F) : a ≤ absF a := by
  by_cases ha : 0 ≤ a
  · rw [absF_of_nonneg ha]; exact le_refl a
  · rw [absF_of_neg (lt_of_not_le ha)]
    have ha0 : a ≤ 0 := le_of_lt (lt_of_not_le ha)
    exact le_trans ha0 (neg_nonneg.mpr ha0)

theorem neg_le_absF (a : F) : -a ≤ absF a := by
  by_cases ha : 0 ≤ a
  · rw [absF_of_nonneg ha]
    exact le_trans (neg_nonpos.mpr ha) ha
  · rw [absF_of_neg (lt_of_not_le ha)]; exact le_refl (-a)

theorem absF_le_iff {a b : F} : absF a ≤ b ↔ -b ≤ a ∧ a ≤ b := by
  constructor
  · intro h
    constructor
    · have h1 : -a ≤ b := le_trans (neg_le_absF a) h
      have h2 := neg_le_neg h1
      rwa [neg_neg] at h2
    · exact le_trans (le_absF a) h
  · rintro ⟨h1, h2⟩
    by_cases ha : 0 ≤ a
    · rwa [absF_of_nonneg ha]
    · rw [absF_of_neg (lt_of_not_le ha)]
      have h3 := neg_le_neg h1
      rwa [neg_neg] at h3

theorem absF_neg (a : F) : absF (-a) = absF a := by
  apply le_antisymm
  · rw [absF_le_iff]
    constructor
    · exact neg_le_neg (le_absF a)
    · exact neg_le_absF a
  · rw [absF_le_iff]
    constructor
    · have h := neg_le_neg (le_absF (-a))
      rwa [neg_neg] at h
    · have h := neg_le_absF (-a)
      rwa [neg_neg] at h

theorem absF_add_le (a b : F) : absF (a + b) ≤ absF a + absF b := by
  rw [absF_le_iff]
  constructor
  · rw [neg_add]
    have ha : -absF a ≤ a := (absF_le_iff.mp (le_refl (absF a))).1
    have hb : -absF b ≤ b := (absF_le_iff.mp (le_refl (absF b))).1
    exact add_le_add ha hb
  · exact add_le_add (le_absF a) (le_absF b)

theorem absF_mul (a b : F) : absF (a * b) = absF a * absF b := by
  by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b
  · rw [absF_of_nonneg ha, absF_of_nonneg hb, absF_of_nonneg (mul_nonneg ha hb)]
  · have hnb : 0 ≤ -b := neg_nonneg.mpr (le_of_lt (lt_of_not_le hb))
    rw [absF_of_nonneg ha, absF_of_neg (lt_of_not_le hb)]
    have hab : a * b ≤ 0 := by
      have := mul_nonneg ha hnb
      rw [mul_neg] at this
      exact neg_nonneg.mp this
    by_cases hab0 : a * b = 0
    · rw [hab0, absF_of_nonneg (le_refl 0)]
      have hna : a = 0 := by
        rcases mul_eq_zero hab0 with h1 | h2
        · exact h1
        · exact absurd (by rw [h2]; exact le_refl 0) hb
      rw [hna, zero_mul]
    · have hlt : a * b < 0 := lt_of_le_of_ne hab hab0
      rw [absF_of_neg hlt, mul_neg]
  · have hna : 0 ≤ -a := neg_nonneg.mpr (le_of_lt (lt_of_not_le ha))
    rw [absF_of_neg (lt_of_not_le ha), absF_of_nonneg hb]
    have hab : a * b ≤ 0 := by
      have := mul_nonneg hna hb
      rw [neg_mul] at this
      exact neg_nonneg.mp this
    by_cases hab0 : a * b = 0
    · rw [hab0, absF_of_nonneg (le_refl 0)]
      have hnb : b = 0 := by
        rcases mul_eq_zero hab0 with h1 | h2
        · exact absurd (by rw [h1]; exact le_refl 0) ha
        · exact h2
      rw [hnb, mul_zero]
    · have hlt : a * b < 0 := lt_of_le_of_ne hab hab0
      rw [absF_of_neg hlt, neg_mul]
  · have ha' := lt_of_not_le ha
    have hb' := lt_of_not_le hb
    have hna : 0 ≤ -a := neg_nonneg.mpr (le_of_lt ha')
    have hnb : 0 ≤ -b := neg_nonneg.mpr (le_of_lt hb')
    rw [absF_of_neg ha', absF_of_neg hb']
    have hab : 0 ≤ a * b := by
      rw [← neg_mul_neg]
      exact mul_nonneg hna hnb
    rw [absF_of_nonneg hab, neg_mul_neg]

-- Casts, powers, signs, sums, products

def natCastF : Nat → F
  | 0 => 0
  | n + 1 => natCastF n + 1

def powF (x : F) : Nat → F
  | 0 => 1
  | n + 1 => powF x n * x

def signF : Nat → F
  | 0 => 1
  | n + 1 => -(signF n)

def sumRange : Nat → (Nat → F) → F
  | 0, _ => 0
  | n + 1, f => sumRange n f + f n

def prodRange : Nat → (Nat → F) → F
  | 0, _ => 1
  | n + 1, f => prodRange n f * f n

def prodExcept (d i : Nat) (f : Nat → F) : F :=
  prodRange (d + 1) (fun j => if j = i then 1 else f j)

theorem natCastF_zero : natCastF 0 = (0 : F) := rfl
theorem natCastF_one : natCastF 1 = (1 : F) := by simp [natCastF, zero_add]

theorem natCastF_add (m n : Nat) : natCastF (m + n) = natCastF m + natCastF n (F := F) := by
  induction n with
  | zero => simp [natCastF, add_zero]
  | succ k ih =>
    rw [← Nat.add_assoc, natCastF, ih, natCastF, add_assoc]

theorem natCastF_mul (m n : Nat) : natCastF (m * n) = natCastF m * natCastF n (F := F) := by
  induction n with
  | zero => simp [natCastF, mul_zero]
  | succ k ih =>
    rw [Nat.mul_succ, natCastF_add, ih, natCastF, left_distrib, mul_one]

theorem natCastF_pos {n : Nat} (hn : 0 < n) : (0 : F) < natCastF n := by
  induction n with
  | zero => contradiction
  | succ k ih =>
    cases k with
    | zero => simpa [natCastF, zero_add] using (zero_lt_one (F := F))
    | succ k' =>
      rw [natCastF]
      exact add_pos (ih (Nat.zero_lt_succ k')) zero_lt_one

theorem natCastF_nonneg (n : Nat) : (0 : F) ≤ natCastF n := by
  cases n with
  | zero => exact le_refl 0
  | succ k => exact le_of_lt (natCastF_pos (Nat.zero_lt_succ k))

theorem powF_zero (x : F) : powF x 0 = 1 := rfl
theorem powF_succ (x : F) (n : Nat) : powF x (n + 1) = powF x n * x := rfl

theorem powF_one (x : F) : powF x 1 = x := by
  rw [powF_succ, powF_zero, one_mul]

theorem powF_add (x : F) (m n : Nat) : powF x (m + n) = powF x m * powF x n := by
  induction n with
  | zero => rw [Nat.add_zero, powF_zero, mul_one]
  | succ k ih => rw [← Nat.add_assoc, powF_succ, ih, powF_succ, mul_assoc]

theorem absF_powF (x : F) (n : Nat) : absF (powF x n) = powF (absF x) n := by
  induction n with
  | zero => rw [powF_zero, powF_zero, absF_of_nonneg (le_of_lt zero_lt_one)]
  | succ k ih => rw [powF_succ, powF_succ, absF_mul, ih]

theorem powF_le_one_of_abs_le_one {x : F} (hx : absF x ≤ 1) (n : Nat) :
    absF (powF x n) ≤ 1 := by
  rw [absF_powF]
  induction n with
  | zero => rw [powF_zero]; exact le_refl 1
  | succ k ih =>
    rw [powF_succ]
    have h1 : powF (absF x) k * absF x ≤ 1 * absF x :=
      mul_le_mul_of_nonneg_right ih (absF_nonneg x)
    rw [one_mul] at h1
    exact le_trans h1 hx

theorem signF_sq (i : Nat) : signF i * signF i = (1 : F) := by
  induction i with
  | zero => simp [signF, one_mul]
  | succ k ih => simp [signF, neg_mul_neg, ih]

theorem signF_abs (i : Nat) : absF (signF i) = (1 : F) := by
  induction i with
  | zero => exact absF_of_nonneg (le_of_lt zero_lt_one)
  | succ k ih => simpa [signF, absF_neg] using ih

theorem sumRange_add (n : Nat) (f g : Nat → F) :
    sumRange n (fun i => f i + g i) = sumRange n f + sumRange n g := by
  induction n with
  | zero => simp [sumRange, add_zero]
  | succ k ih =>
    simp only [sumRange, ih]
    rw [add_assoc (sumRange k f) (sumRange k g) (f k + g k)]
    rw [← add_assoc (sumRange k g) (f k) (g k), add_comm (sumRange k g) (f k)]
    rw [add_assoc (f k) (sumRange k g) (g k), ← add_assoc (sumRange k f)]

theorem sumRange_sub (n : Nat) (f g : Nat → F) :
    sumRange n (fun i => f i - g i) = sumRange n f - sumRange n g := by
  induction n with
  | zero => simp [sumRange, sub_self]
  | succ k ih =>
    simp only [sumRange, ih]
    rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add]
    rw [add_assoc (sumRange k f) (-(sumRange k g)) (f k + -g k)]
    rw [← add_assoc (-(sumRange k g)) (f k) (-g k), add_comm (-(sumRange k g)) (f k)]
    rw [add_assoc (f k) (-(sumRange k g)) (-g k), ← add_assoc (sumRange k f)]

theorem sumRange_mul_left (n : Nat) (c : F) (f : Nat → F) :
    sumRange n (fun i => c * f i) = c * sumRange n f := by
  induction n with
  | zero => simp [sumRange, mul_zero]
  | succ k ih => simp only [sumRange, ih, left_distrib]

theorem sumRange_mul_right (n : Nat) (f : Nat → F) (c : F) :
    sumRange n (fun i => f i * c) = sumRange n f * c := by
  induction n with
  | zero => simp [sumRange, zero_mul]
  | succ k ih => simp only [sumRange, ih, right_distrib]

theorem sumRange_congr {n : Nat} {f g : Nat → F} (h : ∀ i, i < n → f i = g i) :
    sumRange n f = sumRange n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumRange]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

theorem sumRange_zero_terms {n : Nat} {f : Nat → F} (h : ∀ i, i < n → f i = 0) :
    sumRange n f = 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumRange]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k), add_zero]

theorem sumRange_nonneg {n : Nat} {f : Nat → F} (h : ∀ i, i < n → 0 ≤ f i) :
    0 ≤ sumRange n f := by
  induction n with
  | zero => exact le_refl 0
  | succ k ih =>
    simp only [sumRange]
    exact add_nonneg (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h k (Nat.lt_succ_self k))

theorem sumRange_le {n : Nat} {f g : Nat → F} (h : ∀ i, i < n → f i ≤ g i) :
    sumRange n f ≤ sumRange n g := by
  induction n with
  | zero => exact le_refl 0
  | succ k ih =>
    simp only [sumRange]
    exact add_le_add (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h k (Nat.lt_succ_self k))

theorem absF_sumRange_le (n : Nat) (f : Nat → F) :
    absF (sumRange n f) ≤ sumRange n (fun i => absF (f i)) := by
  induction n with
  | zero =>
    change absF (0 : F) ≤ 0
    rw [absF_of_nonneg (le_refl 0)]
    exact le_refl 0
  | succ k ih =>
    simp only [sumRange]
    exact le_trans (absF_add_le (sumRange k f) (f k)) (add_le_add ih (le_refl (absF (f k))))

theorem sumRange_nonneg_eq_zero {n : Nat} {f : Nat → F}
    (h : ∀ i, i < n → 0 ≤ f i) (hz : sumRange n f = 0) :
    ∀ i, i < n → f i = 0 := by
  induction n with
  | zero => intro i hi; exact absurd hi (Nat.not_lt_zero i)
  | succ k ih =>
    simp only [sumRange] at hz
    have hsum : 0 ≤ sumRange k f := sumRange_nonneg (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have hk : 0 ≤ f k := h k (Nat.lt_succ_self k)
    have hsum0 : sumRange k f = 0 := by
      apply le_antisymm _ hsum
      have h1 : sumRange k f + 0 ≤ sumRange k f + f k := add_le_add_left (sumRange k f) hk
      rw [add_zero, hz] at h1
      exact h1
    have hfk0 : f k = 0 := by
      rw [hsum0, zero_add] at hz
      exact hz
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hik | rfl
    · exact ih (fun j hj => h j (Nat.lt_succ_of_lt hj)) hsum0 i hik
    · exact hfk0

theorem sumRange_single {n k : Nat} (hk : k < n) (f : Nat → F)
    (h0 : ∀ i, i < n → i ≠ k → f i = 0) : sumRange n f = f k := by
  induction n with
  | zero => exact absurd hk (Nat.not_lt_zero k)
  | succ m ih =>
    simp only [sumRange]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hkm | rfl
    · rw [ih hkm (fun i hi hik => h0 i (Nat.lt_succ_of_lt hi) hik)]
      rw [h0 m (Nat.lt_succ_self m) (Nat.ne_of_gt hkm), add_zero]
    · have hzero : sumRange k f = 0 :=
        sumRange_zero_terms (fun i hi => h0 i (Nat.lt_succ_of_lt hi) (Nat.ne_of_lt hi))
      rw [hzero, zero_add]

theorem prodRange_congr {n : Nat} {f g : Nat → F} (h : ∀ i, i < n → f i = g i) :
    prodRange n f = prodRange n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [prodRange]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

theorem prodRange_pos {n : Nat} {f : Nat → F} (h : ∀ i, i < n → 0 < f i) :
    0 < prodRange n f := by
  induction n with
  | zero => exact zero_lt_one
  | succ k ih =>
    simp only [prodRange]
    exact mul_pos (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h k (Nat.lt_succ_self k))

theorem prodRange_ne_zero {n : Nat} {f : Nat → F} (h : ∀ i, i < n → f i ≠ 0) :
    prodRange n f ≠ 0 := by
  induction n with
  | zero => exact Ne.symm zero_ne_one
  | succ k ih =>
    simp only [prodRange]
    exact mul_ne_zero (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h k (Nat.lt_succ_self k))

theorem prodRange_eq_zero_of_exists {n : Nat} {f : Nat → F} {k : Nat}
    (hk : k < n) (hfk : f k = 0) : prodRange n f = 0 := by
  induction n with
  | zero => exact absurd hk (Nat.not_lt_zero k)
  | succ m ih =>
    simp only [prodRange]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hkm | rfl
    · rw [ih hkm, zero_mul]
    · rw [hfk, mul_zero]

theorem prodExcept_pos {d i : Nat} {f : Nat → F}
    (h : ∀ j, j ≤ d → j ≠ i → 0 < f j) :
    0 < prodExcept d i f := by
  apply prodRange_pos
  intro j hj
  by_cases hji : j = i
  · simp [hji, zero_lt_one]
  · simp [hji]; exact h j (Nat.lt_succ_iff.mp hj) hji

theorem prodExcept_ne_zero {d i : Nat} {f : Nat → F}
    (h : ∀ j, j ≤ d → j ≠ i → f j ≠ 0) :
    prodExcept d i f ≠ 0 := by
  apply prodRange_ne_zero
  intro j hj
  by_cases hji : j = i
  · simp [hji, Ne.symm zero_ne_one]
  · simp [hji]; exact h j (Nat.lt_succ_iff.mp hj) hji

theorem prodExcept_eq_zero_of_exists {d i k : Nat} {f : Nat → F}
    (hk : k ≤ d) (hki : k ≠ i) (hfk : f k = 0) : prodExcept d i f = 0 := by
  apply prodRange_eq_zero_of_exists (k := k) (Nat.lt_succ_of_le hk)
  simp [hki, hfk]

end BasicAlgebra

section Polynomials

variable {F : Type} [OField F]

def degLe (c : Nat → F) (n : Nat) : Prop := ∀ k, n < k → c k = 0

def eval (c : Nat → F) (n : Nat) (x : F) : F :=
  sumRange (n + 1) (fun k => c k * powF x k)

def deriv (c : Nat → F) (k : Nat) : F :=
  natCastF (k + 1) * c (k + 1)

def polySub (c d : Nat → F) (k : Nat) : F := c k - d k
def polySmul (a : F) (c : Nat → F) (k : Nat) : F := a * c k

theorem degLe_mono {c : Nat → F} {m n : Nat} (hm : degLe c m) (hmn : m ≤ n) : degLe c n :=
  fun k hk => hm k (Nat.lt_of_le_of_lt hmn hk)

theorem degLe_sub {c d : Nat → F} {n : Nat} (hc : degLe c n) (hd : degLe d n) :
    degLe (polySub c d) n := by
  intro k hk
  simp [polySub, hc k hk, hd k hk, sub_zero]

theorem degLe_smul {a : F} {c : Nat → F} {n : Nat} (hc : degLe c n) :
    degLe (polySmul a c) n := by
  intro k hk
  simp [polySmul, hc k hk, mul_zero]

theorem degLe_deriv {c : Nat → F} {n : Nat} (hc : degLe c n) :
    degLe (deriv c) (n - 1) := by
  intro k hk
  simp only [deriv]
  have hk1 : n < k + 1 := by omega
  rw [hc (k + 1) hk1, mul_zero]

theorem eval_sub (c d : Nat → F) (n : Nat) (x : F) :
    eval (polySub c d) n x = eval c n x - eval d n x := by
  unfold eval polySub
  have : (fun k => (c k - d k) * powF x k) = (fun k => c k * powF x k - d k * powF x k) := by
    funext k; rw [sub_mul]
  rw [this, sumRange_sub]

theorem eval_smul (a : F) (c : Nat → F) (n : Nat) (x : F) :
    eval (polySmul a c) n x = a * eval c n x := by
  unfold eval polySmul
  have : (fun k => (a * c k) * powF x k) = (fun k => a * (c k * powF x k)) := by
    funext k; rw [mul_assoc]
  rw [this, sumRange_mul_left]

-- Taylor / difference-quotient bound for polynomials

private def geomTail (x h : F) : Nat → F
  | 0 => 0
  | k + 1 => geomTail x h k * (x + h) + natCastF (k + 1) * powF x k

private theorem powF_add_expansion (x h : F) (k : Nat) :
    powF (x + h) k = powF x k + natCastF k * powF x (k - 1) * h + geomTail x h (k - 1) * (h * h) := by
  induction k with
  | zero =>
    simp [powF, natCastF, geomTail, zero_mul, add_zero]
  | succ m ih =>
    cases m with
    | zero =>
      simp [powF, natCastF, geomTail, zero_add, one_mul, mul_one, zero_mul, add_zero]
    | succ r =>
      simp only [Nat.succ_sub_one] at ih ⊢
      rw [powF_succ, ih]
      have h_lin : powF x (r + 1) * x + (powF x (r + 1) * h + natCastF (r + 1) * powF x r * h * x) =
          powF x (r + 2) + natCastF (r + 2) * powF x (r + 1) * h := by
        have h1 : natCastF (r + 1) * powF x r * h * x = natCastF (r + 1) * (powF x r * x) * h := by
          rw [mul_assoc (natCastF (r + 1) * powF x r) h x, mul_comm h x]
          rw [← mul_assoc (natCastF (r + 1) * powF x r) x h]
          rw [mul_assoc (natCastF (r + 1)) (powF x r) x]
        rw [h1, ← powF_succ x r, powF_succ x (r + 1)]
        have hnc : natCastF (F := F) (r + 2) = 1 + natCastF (r + 1) := by
          rw [natCastF, add_comm]
        rw [hnc, right_distrib (1 : F) (natCastF (r + 1)) (powF x (r + 1)), one_mul, right_distrib]
      have h_assoc1 : ∀ u v w z : F, (u + v) + (w + z) = (u + w) + (v + z) := by
        intro u v w z
        rw [add_assoc u v (w + z), ← add_assoc v w z, add_comm v w, add_assoc w v z, ← add_assoc u w (v + z)]
      calc (powF x (r + 1) + natCastF (r + 1) * powF x r * h + geomTail x h r * (h * h)) * (x + h)
        _ = (powF x (r + 1) + natCastF (r + 1) * powF x r * h) * (x + h) + geomTail x h r * (h * h) * (x + h) := by
          rw [right_distrib]
        _ = ((powF x (r + 1) * x + natCastF (r + 1) * powF x r * h * x) +
              (powF x (r + 1) * h + natCastF (r + 1) * powF x r * (h * h))) +
              geomTail x h r * (x + h) * (h * h) := by
          rw [right_distrib, left_distrib, left_distrib]
          have h2 : natCastF (r + 1) * powF x r * h * h = natCastF (r + 1) * powF x r * (h * h) := by
            rw [mul_assoc]
          have hgh : geomTail x h r * (h * h) * (x + h) = geomTail x h r * (x + h) * (h * h) := by
            rw [mul_assoc, mul_comm (h * h) (x + h), ← mul_assoc]
          rw [h2, hgh, h_assoc1 (powF x (r + 1) * x) (powF x (r + 1) * h) (natCastF (r + 1) * powF x r * h * x) (natCastF (r + 1) * powF x r * (h * h))]
        _ = (powF x (r + 1) * x + (powF x (r + 1) * h + natCastF (r + 1) * powF x r * h * x)) +
              (geomTail x h r * (x + h) + natCastF (r + 1) * powF x r) * (h * h) := by
          have h_swap : (powF x (r + 1) * x + natCastF (r + 1) * powF x r * h * x) +
              (powF x (r + 1) * h + natCastF (r + 1) * powF x r * (h * h)) =
              (powF x (r + 1) * x + (powF x (r + 1) * h + natCastF (r + 1) * powF x r * h * x)) +
              natCastF (r + 1) * powF x r * (h * h) := by
            rw [h_assoc1]
            rw [add_assoc (powF x (r + 1) * x) (powF x (r + 1) * h) (natCastF (r + 1) * powF x r * h * x + natCastF (r + 1) * powF x r * (h * h))]
            rw [← add_assoc (powF x (r + 1) * h) (natCastF (r + 1) * powF x r * h * x) (natCastF (r + 1) * powF x r * (h * h))]
            rw [← add_assoc (powF x (r + 1) * x) (powF x (r + 1) * h + natCastF (r + 1) * powF x r * h * x) (natCastF (r + 1) * powF x r * (h * h))]
          rw [h_swap, add_assoc, add_comm (natCastF (r + 1) * powF x r * (h * h)) (geomTail x h r * (x + h) * (h * h))]
          rw [← right_distrib (geomTail x h r * (x + h)) (natCastF (r + 1) * powF x r) (h * h)]
        _ = powF x (r + 2) + natCastF (r + 2) * powF x (r + 1) * h +
              geomTail x h (r + 1) * (h * h) := by
          rw [h_lin, geomTail]

private def tailBound : Nat → F
  | 0 => 0
  | k + 1 => tailBound k * natCastF 2 + natCastF (k + 1)

private theorem tailBound_nonneg (k : Nat) : (0 : F) ≤ tailBound k := by
  induction k with
  | zero => exact le_refl 0
  | succ m ih =>
    simp only [tailBound]
    exact add_nonneg (mul_nonneg ih (natCastF_nonneg 2)) (natCastF_nonneg (m + 1))

private theorem absF_geomTail_le {x h : F} (hx : absF x ≤ 1) (hh : absF h ≤ 1) (k : Nat) :
    absF (geomTail x h k) ≤ tailBound k := by
  induction k with
  | zero =>
    change absF (0 : F) ≤ 0
    rw [absF_of_nonneg (le_refl 0)]
    exact le_refl 0
  | succ m ih =>
    simp only [geomTail, tailBound]
    have hxh : absF (x + h) ≤ natCastF 2 := by
      have h2 : (natCastF 2 : F) = 1 + 1 := by simp [natCastF, zero_add]
      rw [h2]
      exact le_trans (absF_add_le x h) (add_le_add hx hh)
    have ht1 : absF (geomTail x h m * (x + h)) ≤ tailBound m * natCastF 2 := by
      rw [absF_mul]
      exact le_trans (mul_le_mul_of_nonneg_right ih (absF_nonneg (x + h)))
        (mul_le_mul_of_nonneg_left hxh (tailBound_nonneg m))
    have ht2 : absF (natCastF (m + 1) * powF x m) ≤ natCastF (m + 1) := by
      rw [absF_mul, absF_of_nonneg (natCastF_nonneg (m + 1))]
      have hp := powF_le_one_of_abs_le_one hx m
      have hmul := mul_le_mul_of_nonneg_left hp (natCastF_nonneg (m + 1))
      rwa [mul_one] at hmul
    exact le_trans (absF_add_le _ _) (add_le_add ht1 ht2)

theorem poly_diff_quotient_bound (c : Nat → F) (n : Nat) (hc : degLe c n) :
    ∃ C : F, 0 ≤ C ∧
      ∀ x h : F, -1 ≤ x → x ≤ 1 → -1 ≤ h → h ≤ 1 →
        absF (eval c n (x + h) - eval c n x - eval (deriv c) (n - 1) x * h) ≤ C * (h * h) := by
  refine ⟨sumRange (n + 1) (fun k => absF (c k) * tailBound (k - 1)), ?_, ?_⟩
  · exact sumRange_nonneg (fun k _ => mul_nonneg (absF_nonneg (c k)) (tailBound_nonneg (k - 1)))
  · intro x h hxm hx1 hhm hh1
    have hx : absF x ≤ 1 := absF_le_iff.mpr ⟨hxm, hx1⟩
    have hh : absF h ≤ 1 := absF_le_iff.mpr ⟨hhm, hh1⟩
    have h_split :
        eval c n (x + h) - eval c n x - eval (deriv c) (n - 1) x * h =
          sumRange (n + 1) (fun k => c k * geomTail x h (k - 1)) * (h * h) := by
      have h_exp : eval c n (x + h) =
          eval c n x + sumRange (n + 1) (fun k => c k * (natCastF k * powF x (k - 1) * h)) +
            sumRange (n + 1) (fun k => c k * (geomTail x h (k - 1) * (h * h))) := by
        unfold eval
        have hf : (fun k => c k * powF (x + h) k) =
            (fun k => (c k * powF x k + c k * (natCastF k * powF x (k - 1) * h)) +
              c k * (geomTail x h (k - 1) * (h * h))) := by
          funext k
          rw [powF_add_expansion x h k, left_distrib, left_distrib]
        rw [hf, sumRange_add, sumRange_add]
      have h_lin_term :
          sumRange (n + 1) (fun k => c k * (natCastF k * powF x (k - 1) * h)) =
            eval (deriv c) (n - 1) x * h := by
        have h_pull : sumRange (n + 1) (fun k => c k * (natCastF k * powF x (k - 1) * h)) =
            sumRange (n + 1) (fun k => (natCastF k * c k) * powF x (k - 1)) * h := by
          rw [← sumRange_mul_right (n + 1) (fun k => (natCastF k * c k) * powF x (k - 1)) h]
          apply sumRange_congr
          intro k _
          rw [← mul_assoc (c k) (natCastF k * powF x (k - 1)) h]
          rw [← mul_assoc (c k) (natCastF k) (powF x (k - 1)), mul_comm (c k) (natCastF k)]
        rw [h_pull]
        have h_shift : ∀ m : Nat,
            sumRange (m + 1) (fun k => (natCastF k * c k) * powF x (k - 1)) =
              sumRange m (fun k => deriv c k * powF x k) := by
          intro m
          induction m with
          | zero => simp [sumRange, natCastF, zero_mul, add_zero]
          | succ r ih =>
            conv => lhs; rw [sumRange]
            rw [ih]
            conv => rhs; rw [sumRange]
            simp only [deriv, Nat.succ_sub_one]
        rw [h_shift n]
        cases n with
        | zero =>
          unfold eval deriv
          simp only [Nat.zero_sub, zero_add, sumRange, powF_zero, mul_one]
          rw [hc 1 (Nat.zero_lt_succ 0), mul_zero, zero_mul]
        | succ m =>
          unfold eval
          simp only [Nat.succ_sub_one]
      have h_tail_term :
          sumRange (n + 1) (fun k => c k * (geomTail x h (k - 1) * (h * h))) =
            sumRange (n + 1) (fun k => c k * geomTail x h (k - 1)) * (h * h) := by
        rw [← sumRange_mul_right (n + 1) (fun k => c k * geomTail x h (k - 1)) (h * h)]
        apply sumRange_congr
        intro k _
        rw [mul_assoc]
      rw [h_exp, h_lin_term, h_tail_term]
      rw [add_assoc (eval c n x) (eval (deriv c) (n - 1) x * h)]
      rw [add_comm (eval c n x), add_sub_cancel, add_comm (eval (deriv c) (n - 1) x * h), add_sub_cancel]
    rw [h_split, absF_mul, absF_of_nonneg (sq_nonneg h)]
    have h_sum_le : absF (sumRange (n + 1) (fun k => c k * geomTail x h (k - 1))) ≤
        sumRange (n + 1) (fun k => absF (c k) * tailBound (k - 1)) := by
      apply le_trans (absF_sumRange_le (n + 1) (fun k => c k * geomTail x h (k - 1)))
      apply sumRange_le
      intro k _
      rw [absF_mul]
      exact mul_le_mul_of_nonneg_left (absF_geomTail_le hx hh (k - 1)) (absF_nonneg (c k))
    exact mul_le_mul_of_nonneg_right h_sum_le (sq_nonneg h)

theorem sumRange_succ_front (n : Nat) (f : Nat → F) :
    sumRange (n + 1) f = f 0 + sumRange n (fun k => f (k + 1)) := by
  induction n with
  | zero => simp [sumRange, add_zero, zero_add]
  | succ m ih =>
    conv => lhs; rw [sumRange]
    rw [ih, add_assoc]
    conv => rhs; rw [sumRange]

theorem eval_eq_of_degLe {c : Nat → F} {m n : Nat} (hc : degLe c m) (hmn : m ≤ n) (x : F) :
    eval c n x = eval c m x := by
  induction n with
  | zero =>
    have hm0 : m = 0 := Nat.eq_zero_of_le_zero hmn
    subst hm0; rfl
  | succ k ih =>
    rcases Nat.lt_or_eq_of_le hmn with hlt | heq
    · have hmk : m ≤ k := Nat.lt_succ_iff.mp hlt
      unfold eval
      rw [sumRange, hc (k + 1) (Nat.lt_of_le_of_lt hmk (Nat.lt_succ_self k)), zero_mul, add_zero]
      exact ih hmk
    · subst heq; rfl

theorem eq_of_sub_eq_zero {a b : F} (h : a - b = 0) : a = b := by
  rw [sub_eq_add_neg] at h
  exact add_right_cancel (c := -b) (by rwa [add_neg_cancel])

end Polynomials

section SnakeUnique

variable {F : Type} [OField F]

def mulLinear (a : F) (p : Nat → F) : Nat → F
  | 0 => -a * p 0
  | k + 1 => p k - a * p (k + 1)

theorem degLe_mulLinear (a : F) {p : Nat → F} {m : Nat} (hp : degLe p m) :
    degLe (mulLinear a p) (m + 1) := by
  intro k hk
  cases k with
  | zero => exact absurd hk (Nat.not_lt_zero _)
  | succ r =>
    simp only [mulLinear]
    have hr : m < r := Nat.lt_of_succ_lt_succ hk
    rw [hp r hr, hp (r + 1) (Nat.lt_succ_of_lt hr), mul_zero, sub_zero]

theorem mulLinear_top (a : F) {p : Nat → F} {m : Nat} (hp : degLe p m) :
    mulLinear a p (m + 1) = p m := by
  simp only [mulLinear, hp (m + 1) (Nat.lt_succ_self m), mul_zero, sub_zero]

theorem eval_mulLinear (a : F) {p : Nat → F} {m : Nat} (hp : degLe p m) (x : F) :
    eval (mulLinear a p) (m + 1) x = (x - a) * eval p m x := by
  unfold eval
  rw [sumRange_succ_front (m + 1) (fun k => mulLinear a p k * powF x k)]
  have h0 : mulLinear a p 0 * powF x 0 = -(a * p 0 * powF x 0) := by
    simp only [mulLinear, powF_zero, mul_one, neg_mul]
  have hshift :
      sumRange (m + 1) (fun k => mulLinear a p (k + 1) * powF x (k + 1)) =
        sumRange (m + 1) (fun k => p k * powF x k) * x -
          sumRange (m + 1) (fun k => a * (p (k + 1) * powF x (k + 1))) := by
    have hterm : (fun k => mulLinear a p (k + 1) * powF x (k + 1)) =
        (fun k => (p k * powF x k) * x - a * (p (k + 1) * powF x (k + 1))) := by
      funext k
      simp only [mulLinear, sub_mul, powF_succ]
      rw [← mul_assoc (p k) (powF x k) x, mul_assoc a (p (k + 1)) (powF x k * x)]
    rw [hterm, sumRange_sub, sumRange_mul_right]
  rw [h0, hshift]
  have h_assoc_sub : ∀ u v w : F, (-u) + (v - w) = v - (u + w) := by
    intro u v w
    rw [sub_eq_add_neg, sub_eq_add_neg, neg_add, add_comm (-u) (v + -w), add_assoc v (-w) (-u), add_comm (-w) (-u)]
  have ha2 : a * p 0 * powF x 0 + sumRange (m + 1) (fun k => a * (p (k + 1) * powF x (k + 1))) =
      a * sumRange (m + 2) (fun k => p k * powF x k) := by
    rw [sumRange_mul_left, sumRange_succ_front (m + 1) (fun k => p k * powF x k)]
    rw [left_distrib, mul_assoc a (p 0) (powF x 0)]
  rw [h_assoc_sub, ha2]
  have hm2 : sumRange (m + 2) (fun k => p k * powF x k) = sumRange (m + 1) (fun k => p k * powF x k) := by
    rw [sumRange, hp (m + 1) (Nat.lt_succ_self m), zero_mul, add_zero]
  rw [hm2, mul_comm (sumRange (m + 1) (fun k => p k * powF x k)) x, ← sub_mul]

theorem ruffini_step (m : Nat) (c : Nat → F) (a : F) :
    ∃ q : Nat → F, degLe q m ∧ q m = c (m + 1) ∧
      ∀ x : F, eval c (m + 1) x = (x - a) * eval q m x + eval c (m + 1) a := by
  induction m generalizing c with
  | zero =>
    refine ⟨fun k => if k = 0 then c 1 else 0, ?_, ?_, ?_⟩
    · intro k hk; simp [Nat.ne_of_gt hk]
    · simp
    · intro x
      unfold eval
      simp only [zero_add, sumRange, powF_zero, powF_one, mul_one, zero_add, ↓reduceIte]
      rw [sub_mul, mul_comm x (c 1), mul_comm a (c 1), sub_eq_add_neg]
      rw [add_assoc (c 1 * x) (-(c 1 * a)) (c 0 + c 1 * a), add_comm (c 0) (c 1 * a)]
      rw [← add_assoc (-(c 1 * a)) (c 1 * a) (c 0), neg_add_cancel, zero_add, add_comm]
  | succ r ih =>
    let c' : Nat → F := fun k =>
      if k = r + 1 then c (r + 1) + a * c (r + 2)
      else if k = r + 2 then 0
      else c k
    have hc'_eval : ∀ x : F, eval c (r + 2) x = eval c' (r + 1) x + (x - a) * (c (r + 2) * powF x (r + 1)) := by
      intro x
      unfold eval
      conv => lhs; rw [sumRange]
      conv => rhs; lhs; rw [sumRange]
      have h_prev : sumRange (r + 1) (fun k => c' k * powF x k) = sumRange (r + 1) (fun k => c k * powF x k) := by
        apply sumRange_congr
        intro k hk
        have h1 : k ≠ r + 1 := Nat.ne_of_lt hk
        have h2 : k ≠ r + 2 := Nat.ne_of_lt (Nat.lt_succ_of_lt hk)
        simp [c', h1, h2]
      have hr1 : c' (r + 1) = c (r + 1) + a * c (r + 2) := by simp [c']
      rw [h_prev, hr1, right_distrib]
      rw [sub_mul, powF_succ x (r + 1)]
      have hm1 : x * (c (r + 2) * powF x (r + 1)) = c (r + 2) * (powF x (r + 1) * x) := by
        rw [mul_comm x (c (r + 2) * powF x (r + 1)), mul_assoc]
      have hm2 : a * (c (r + 2) * powF x (r + 1)) = (a * c (r + 2)) * powF x (r + 1) := by
        rw [mul_assoc]
      rw [hm1, hm2, sub_eq_add_neg]
      have h_cancel : ∀ S T1 T2 T3 : F, (S + T1) + T3 = S + (T1 + T2) + (T3 + -T2) := by
        intro S T1 T2 T3
        rw [add_comm T3 (-T2), ← add_assoc (S + (T1 + T2)) (-T2) T3]
        rw [add_assoc S (T1 + T2) (-T2), add_assoc T1 T2 (-T2), add_neg_cancel, add_zero]
      conv => lhs; lhs; rw [sumRange]
      exact h_cancel (sumRange (r + 1) (fun k => c k * powF x k)) (c (r + 1) * powF x (r + 1)) (a * c (r + 2) * powF x (r + 1)) (c (r + 2) * (powF x (r + 1) * x))
    rcases ih c' with ⟨q', hq'deg, hq'top, hq'eval⟩
    let q : Nat → F := fun k => if k = r + 1 then c (r + 2) else q' k
    refine ⟨q, ?_, ?_, ?_⟩
    · intro k hk
      have hk1 : k ≠ r + 1 := Nat.ne_of_gt hk
      have hkr : r < k := Nat.lt_of_succ_lt hk
      simp [q, hk1, hq'deg k hkr]
    · simp [q]
    · intro x
      have hq_eval : eval q (r + 1) x = eval q' r x + c (r + 2) * powF x (r + 1) := by
        unfold eval
        conv => lhs; rw [sumRange]
        have hprev : sumRange (r + 1) (fun k => q k * powF x k) = sumRange (r + 1) (fun k => q' k * powF x k) := by
          apply sumRange_congr
          intro k hk
          simp [q, Nat.ne_of_lt hk]
        simp [q, hprev]
      have ha_eq : eval c (r + 2) a = eval c' (r + 1) a := by
        rw [hc'_eval a, sub_self, zero_mul, add_zero]
      rw [hc'_eval x, hq'eval x, ha_eq, hq_eval, left_distrib]
      rw [add_assoc ((x - a) * eval q' r x) (eval c' (r + 1) a) ((x - a) * (c (r + 2) * powF x (r + 1)))]
      rw [add_comm (eval c' (r + 1) a) ((x - a) * (c (r + 2) * powF x (r + 1)))]
      rw [← add_assoc ((x - a) * eval q' r x) ((x - a) * (c (r + 2) * powF x (r + 1))) (eval c' (r + 1) a)]

theorem poly_vanish_of_roots (d : Nat) (c : Nat → F) (hc : degLe c d)
    (x : Nat → F) (hx : ∀ i j, i ≤ d → j ≤ d → i ≠ j → x i ≠ x j)
    (hz : ∀ i, i ≤ d → eval c d (x i) = 0) :
    ∀ k, k ≤ d → c k = 0 := by
  induction d generalizing c with
  | zero =>
    intro k hk
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
    subst hk0
    have h0 := hz 0 (Nat.le_refl 0)
    unfold eval at h0
    simp only [zero_add, sumRange, powF_zero, mul_one, zero_add] at h0
    exact h0
  | succ m ih =>
    rcases ruffini_step m c (x (m + 1)) with ⟨q, hqdeg, hqtop, hqeval⟩
    have hza : eval c (m + 1) (x (m + 1)) = 0 := hz (m + 1) (Nat.le_refl (m + 1))
    have hqz : ∀ i, i ≤ m → eval q m (x i) = 0 := by
      intro i him
      have hi1 : i ≤ m + 1 := Nat.le_succ_of_le him
      have hne : x i - x (m + 1) ≠ 0 := fun h0 =>
        hx i (m + 1) hi1 (Nat.le_refl (m + 1)) (Nat.ne_of_lt (Nat.lt_succ_of_le him)) (eq_of_sub_eq_zero h0)
      have hev := hqeval (x i)
      rw [hz i hi1, hza, add_zero] at hev
      rcases mul_eq_zero hev.symm with h1 | h2
      · exact absurd h1 hne
      · exact h2
    have hq0 : ∀ k, k ≤ m → q k = 0 :=
      ih q hqdeg (fun i j hi hj hij => hx i j (Nat.le_succ_of_le hi) (Nat.le_succ_of_le hj) hij) hqz
    have hcm1 : c (m + 1) = 0 := by
      rw [← hqtop]
      exact hq0 m (Nat.le_refl m)
    have hcdeg_m : degLe c m := by
      intro k hk
      by_cases hkm : k = m + 1
      · subst hkm; exact hcm1
      · apply hc k
        omega
    have hcz_m : ∀ i, i ≤ m → eval c m (x i) = 0 := by
      intro i him
      rw [← eval_eq_of_degLe hcdeg_m (Nat.le_succ m) (x i)]
      exact hz i (Nat.le_succ_of_le him)
    have hc0_m : ∀ k, k ≤ m → c k = 0 :=
      ih c hcdeg_m (fun i j hi hj hij => hx i j (Nat.le_succ_of_le hi) (Nat.le_succ_of_le hj) hij) hcz_m
    intro k hk
    rcases Nat.lt_or_eq_of_le hk with hlt | heq
    · exact hc0_m k (Nat.lt_succ_iff.mp hlt)
    · subst heq; exact hcm1

def linProd (x : Nat → F) (i : Nat) : Nat → (Nat → F)
  | 0 => fun k => if k = 0 then 1 else 0
  | m + 1 => if m = i then linProd x i m else mulLinear (x m) (linProd x i m)

theorem degLe_linProd (x : Nat → F) (i m : Nat) :
    degLe (linProd x i m) (if i < m then m - 1 else m) := by
  induction m with
  | zero =>
    intro k hk
    simp only [Nat.not_lt_zero, ↓reduceIte] at hk
    simp [linProd, Nat.ne_of_gt hk]
  | succ r ih =>
    simp only [linProd]
    by_cases hri : r = i
    · subst hri
      simp only [↓reduceIte, Nat.lt_succ_self, Nat.succ_sub_one]
      have hnot : ¬ r < r := Nat.lt_irrefl r
      simpa [hnot] using ih
    · simp only [hri, ↓reduceIte]
      by_cases hir : i < r
      · have hir1 : i < r + 1 := Nat.lt_succ_of_lt hir
        simp only [hir, ↓reduceIte] at ih
        simp only [hir1, ↓reduceIte]
        have hr1 : r + 1 - 1 = (r - 1) + 1 := by omega
        rw [hr1]
        exact degLe_mulLinear (x r) ih
      · have hnot1 : ¬ i < r + 1 := by omega
        simp only [hir, ↓reduceIte] at ih
        simp only [hnot1, ↓reduceIte]
        exact degLe_mulLinear (x r) ih

theorem top_linProd (x : Nat → F) (i m : Nat) :
    linProd x i m (if i < m then m - 1 else m) = 1 := by
  induction m with
  | zero => simp [linProd]
  | succ r ih =>
    simp only [linProd]
    by_cases hri : r = i
    · subst hri
      have hnot : ¬ r < r := Nat.lt_irrefl r
      simp only [↓reduceIte, Nat.lt_succ_self, Nat.succ_sub_one]
      simpa [hnot] using ih
    · simp only [hri, ↓reduceIte]
      by_cases hir : i < r
      · have hir1 : i < r + 1 := Nat.lt_succ_of_lt hir
        have hdeg := degLe_linProd x i r
        simp only [hir, ↓reduceIte] at ih hdeg
        simp only [hir1, ↓reduceIte]
        have hr1 : r + 1 - 1 = (r - 1) + 1 := by omega
        rw [hr1, mulLinear_top (x r) hdeg, ih]
      · have hnot1 : ¬ i < r + 1 := by omega
        have hdeg := degLe_linProd x i r
        simp only [hir, ↓reduceIte] at ih hdeg
        simp only [hnot1, ↓reduceIte]
        rw [mulLinear_top (x r) hdeg, ih]

theorem eval_linProd (x : Nat → F) (i m : Nat) (t : F) :
    eval (linProd x i m) (if i < m then m - 1 else m) t =
      prodRange m (fun j => if j = i then 1 else t - x j) := by
  induction m with
  | zero =>
    simp [linProd, eval, sumRange, prodRange, powF_zero, mul_one, zero_add]
  | succ r ih =>
    simp only [linProd, prodRange]
    by_cases hri : r = i
    · subst hri
      have hnot : ¬ r < r := Nat.lt_irrefl r
      simp only [↓reduceIte, Nat.lt_succ_self, Nat.succ_sub_one, mul_one]
      simpa [hnot] using ih
    · simp only [hri, ↓reduceIte]
      by_cases hir : i < r
      · have hir1 : i < r + 1 := Nat.lt_succ_of_lt hir
        have hdeg := degLe_linProd x i r
        simp only [hir, ↓reduceIte] at ih hdeg
        simp only [hir1, ↓reduceIte]
        have hr1 : r + 1 - 1 = (r - 1) + 1 := by omega
        rw [hr1, eval_mulLinear (x r) hdeg t, ih, mul_comm]
      · have hnot1 : ¬ i < r + 1 := by omega
        have hdeg := degLe_linProd x i r
        simp only [hir, ↓reduceIte] at ih hdeg
        simp only [hnot1, ↓reduceIte]
        rw [eval_mulLinear (x r) hdeg t, ih, mul_comm]

def lagrangePoly (d : Nat) (x y : Nat → F) (k : Nat) : F :=
  sumRange (d + 1) (fun i => (y i / prodExcept d i (fun j => x i - x j)) * linProd x i (d + 1) k)

theorem degLe_lagrangePoly (d : Nat) (x y : Nat → F) : degLe (lagrangePoly d x y) d := by
  intro k hk
  unfold lagrangePoly
  apply sumRange_zero_terms
  intro i hi
  have hdeg := degLe_linProd x i (d + 1)
  simp only [hi, ↓reduceIte, Nat.succ_sub_one] at hdeg
  rw [hdeg k hk, mul_zero]

theorem lagrangePoly_top (d : Nat) (x y : Nat → F) :
    lagrangePoly d x y d = sumRange (d + 1) (fun i => y i / prodExcept d i (fun j => x i - x j)) := by
  unfold lagrangePoly
  apply sumRange_congr
  intro i hi
  have htop := top_linProd x i (d + 1)
  simp only [hi, ↓reduceIte, Nat.succ_sub_one] at htop
  rw [htop, mul_one]

theorem eval_lagrangePoly (d : Nat) (x y : Nat → F)
    (hx : ∀ i j, i ≤ d → j ≤ d → i ≠ j → x i ≠ x j)
    (k : Nat) (hk : k ≤ d) :
    eval (lagrangePoly d x y) d (x k) = y k := by
  unfold eval lagrangePoly
  have h_swap :
      sumRange (d + 1) (fun m => sumRange (d + 1) (fun i =>
        (y i / prodExcept d i (fun j => x i - x j)) * linProd x i (d + 1) m) * powF (x k) m) =
      sumRange (d + 1) (fun i =>
        (y i / prodExcept d i (fun j => x i - x j)) * eval (linProd x i (d + 1)) d (x k)) := by
    have h1 : ∀ m,
        sumRange (d + 1) (fun i => (y i / prodExcept d i (fun j => x i - x j)) * linProd x i (d + 1) m) * powF (x k) m =
        sumRange (d + 1) (fun i => (y i / prodExcept d i (fun j => x i - x j)) * (linProd x i (d + 1) m * powF (x k) m)) := by
      intro m
      rw [← sumRange_mul_right]
      apply sumRange_congr
      intro i _
      rw [mul_assoc]
    -- Prove finite sum exchange by induction on outer bound N:
    have h_comm : ∀ N : Nat, ∀ g : Nat → Nat → F,
        sumRange N (fun m => sumRange (d + 1) (fun i => g i m)) =
          sumRange (d + 1) (fun i => sumRange N (fun m => g i m)) := by
      intro N g
      induction N with
      | zero =>
        conv => lhs; rw [sumRange]
        exact (sumRange_zero_terms (fun _ _ => rfl)).symm
      | succ r ih =>
        conv => lhs; rw [sumRange]
        rw [ih, ← sumRange_add]
        apply sumRange_congr
        intro i _
        conv => rhs; rw [sumRange]
    have h2 : sumRange (d + 1) (fun m =>
          sumRange (d + 1) (fun i => (y i / prodExcept d i (fun j => x i - x j)) * linProd x i (d + 1) m) * powF (x k) m) =
        sumRange (d + 1) (fun m =>
          sumRange (d + 1) (fun i => (y i / prodExcept d i (fun j => x i - x j)) * (linProd x i (d + 1) m * powF (x k) m))) := by
      apply sumRange_congr
      intro m _
      exact h1 m
    rw [h2, h_comm (d + 1) (fun i m => (y i / prodExcept d i (fun j => x i - x j)) * (linProd x i (d + 1) m * powF (x k) m))]
    apply sumRange_congr
    intro i _
    rw [sumRange_mul_left]
    rfl
  rw [h_swap]
  have hsingle : sumRange (d + 1) (fun i =>
      (y i / prodExcept d i (fun j => x i - x j)) * eval (linProd x i (d + 1)) d (x k)) =
      (y k / prodExcept d k (fun j => x k - x j)) * eval (linProd x k (d + 1)) d (x k) := by
    apply sumRange_single (Nat.lt_succ_of_le hk)
    intro i hi hne
    have hev := eval_linProd x i (d + 1) (x k)
    simp only [hi, ↓reduceIte, Nat.succ_sub_one] at hev
    have hzero : prodRange (d + 1) (fun j => if j = i then (1 : F) else x k - x j) = 0 := by
      apply prodRange_eq_zero_of_exists (k := k) (Nat.lt_succ_of_le hk)
      have hki : k ≠ i := Ne.symm hne
      simp [hki, sub_self]
    rw [hev, hzero, mul_zero]
  rw [hsingle]
  have hevk := eval_linProd x k (d + 1) (x k)
  have hk1 : k < d + 1 := Nat.lt_succ_of_le hk
  simp only [hk1, ↓reduceIte, Nat.succ_sub_one] at hevk
  change _ * eval (linProd x k (d + 1)) d (x k) = y k
  rw [hevk]
  have hpe : prodRange (d + 1) (fun j => if j = k then (1 : F) else x k - x j) =
      prodExcept d k (fun j => x k - x j) := rfl
  rw [hpe]
  apply div_mul_cancel
  apply prodExcept_ne_zero
  intro j hj hjk h0
  exact hx k j hk hj (Ne.symm hjk) (eq_of_sub_eq_zero h0)

theorem lagrange_leading_coeff (d : Nat) (c : Nat → F) (hc : degLe c d)
    (x : Nat → F) (hx : ∀ i j, i ≤ d → j ≤ d → i ≠ j → x i ≠ x j) :
    c d = sumRange (d + 1) (fun i => eval c d (x i) / prodExcept d i (fun j => x i - x j)) := by
  let L := lagrangePoly d x (fun i => eval c d (x i))
  have hdeg_sub : degLe (polySub c L) d := degLe_sub hc (degLe_lagrangePoly d x _)
  have hroots : ∀ i, i ≤ d → eval (polySub c L) d (x i) = 0 := by
    intro i hi
    rw [eval_sub, eval_lagrangePoly d x _ hx i hi, sub_self]
  have hvan := poly_vanish_of_roots d (polySub c L) hdeg_sub x hx hroots d (Nat.le_refl d)
  simp only [polySub] at hvan
  have hcd : c d = L d := eq_of_sub_eq_zero hvan
  rw [hcd]
  exact lagrangePoly_top d x (fun i => eval c d (x i))

theorem strict_dec_ne {d : Nat} {x : Nat → F} (hdec : ∀ i, i < d → x (i + 1) < x i) :
    (∀ i j, i < j → j ≤ d → x j < x i) ∧ (∀ i j, i ≤ d → j ≤ d → i ≠ j → x i ≠ x j) := by
  have hlt : ∀ i j, i < j → j ≤ d → x j < x i := by
    intro i j hij hjd
    induction j with
    | zero => exact absurd hij (Nat.not_lt_zero i)
    | succ m ih =>
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hij) with him | rfl
      · exact lt_trans (hdec m (Nat.lt_of_lt_of_le (Nat.lt_succ_self m) hjd))
          (ih him (Nat.le_of_lt hjd))
      · exact hdec i (Nat.lt_of_lt_of_le (Nat.lt_succ_self i) hjd)
  refine ⟨hlt, ?_⟩
  intro i j hi hj hij
  rcases Nat.lt_trichotomy i j with h1 | h2 | h3
  · exact Ne.symm (ne_of_lt (hlt i j h1 hj))
  · exact absurd h2 hij
  · exact ne_of_lt (hlt j i h3 hi)

theorem sign_prodExcept_pos {d : Nat} {x : Nat → F} (hdec : ∀ i, i < d → x (i + 1) < x i)
    {i : Nat} (hi : i ≤ d) :
    (0 : F) < signF i * prodExcept d i (fun j => x i - x j) := by
  have hlt := (strict_dec_ne hdec).1
  -- Show signF i * prodExcept d i (fun j => x i - x j) = prodRange (d + 1) (fun j => if j = i then 1 else if j < i then x j - x i else x i - x j)
  have h_id : ∀ m : Nat, m ≤ d + 1 →
      (if i < m then signF i else signF m) *
        prodRange m (fun j => if j = i then (1 : F) else x i - x j) =
      prodRange m (fun j => if j = i then (1 : F) else if j < i then x j - x i else x i - x j) := by
    intro m hm
    induction m with
    | zero => simp [signF, prodRange, one_mul]
    | succ r ih =>
      have hr : r ≤ d + 1 := Nat.le_of_lt hm
      specialize ih hr
      simp only [prodRange]
      by_cases hir : i < r
      · have hir1 : i < r + 1 := Nat.lt_succ_of_lt hir
        have hri : r ≠ i := Nat.ne_of_gt hir
        have hrnot : ¬ r < i := Nat.not_lt.mpr (Nat.le_of_lt hir)
        simp only [hir, hir1, hri, hrnot, ↓reduceIte] at ih ⊢
        rw [← mul_assoc, ih]
      · by_cases hri : r = i
        · subst hri
          have hnot : ¬ r < r := Nat.lt_irrefl r
          have hr1 : r < r + 1 := Nat.lt_succ_self r
          simp only [hnot, hr1, ↓reduceIte, mul_one] at ih ⊢
          exact ih
        · have hir1 : ¬ i < r + 1 := by omega
          have hlt_ri : r < i := by omega
          simp only [hir, hir1, hri, hlt_ri, ↓reduceIte] at ih ⊢
          have hsign : signF (r + 1) = (-1 : F) * signF r := by
            rw [signF, neg_one_mul]
          rw [hsign, mul_assoc (-1 : F) (signF r) _, mul_comm (-1 : F) _, mul_assoc (signF r)]
          rw [mul_assoc (prodRange r _) (x i - x r) (-1 : F), mul_comm (x i - x r) (-1 : F)]
          rw [neg_one_mul, neg_sub, ← mul_assoc, ih]
  have hid := h_id (d + 1) (Nat.le_refl (d + 1))
  have hi1 : i < d + 1 := Nat.lt_succ_of_le hi
  simp only [hi1, ↓reduceIte] at hid
  change signF i * prodExcept d i (fun j => x i - x j) = _ at hid
  rw [hid]
  apply prodRange_pos
  intro j hj
  by_cases hji : j = i
  · simp [hji, zero_lt_one]
  · simp only [hji, ↓reduceIte]
    by_cases hlt_ji : j < i
    · simp only [hlt_ji, ↓reduceIte]
      exact sub_pos.mpr (hlt j i hlt_ji hi)
    · simp only [hlt_ji, ↓reduceIte]
      have hij : i < j := by omega
      exact sub_pos.mpr (hlt i j hij (Nat.lt_succ_iff.mp hj))

def IsSnakeAlt (μ : F → F) (n : Nat) (ω : Nat → F) (ε : F) : Prop :=
  (ε = 1 ∨ ε = -1) ∧
  degLe ω n ∧
  (∀ x : F, -1 ≤ x → x ≤ 1 → absF (eval ω n x) ≤ μ x) ∧
  ∃ τ : Nat → F,
    τ 0 ≤ 1 ∧ -1 ≤ τ n ∧
    (∀ i, i < n → τ (i + 1) < τ i) ∧
    (∀ i, i ≤ n → eval ω n (τ i) = ε * signF i * μ (τ i))

theorem snake_unique (μ : F → F) (n : Nat) (ω₁ ω₂ : Nat → F) {ε₁ ε₂ : F}
    (h1 : IsSnakeAlt μ n ω₁ ε₁) (h2 : IsSnakeAlt μ n ω₂ ε₂) :
    ∃ ε : F, (ε = 1 ∨ ε = -1) ∧ ∀ k : Nat, ω₂ k = ε * ω₁ k := by
  rcases h1 with ⟨hε₁, hdeg₁, hbd₁, τ₁, hτ₁_top, hτ₁_bot, hτ₁_dec, hτ₁_alt⟩
  rcases h2 with ⟨hε₂, hdeg₂, hbd₂, τ₂, hτ₂_top, hτ₂_bot, hτ₂_dec, hτ₂_alt⟩
  -- Normalize ω₂ by ε₁ * ε₂ so it has the same orientation as ω₁!
  let δ : F := ε₁ * ε₂
  have hδ : δ = 1 ∨ δ = -1 := by
    rcases hε₁ with rfl | rfl <;> rcases hε₂ with rfl | rfl
    · left; exact one_mul (1 : F)
    · right; exact one_mul (-1 : F)
    · right; exact mul_one (-1 : F)
    · left; exact (neg_mul_neg (1 : F) 1).trans (one_mul 1)
  have hδ_sq : δ * δ = 1 := by
    rcases hδ with h | h <;> rw [h]
    · exact one_mul (1 : F)
    · exact (neg_mul_neg (1 : F) 1).trans (one_mul 1)
  let ω₂' : Nat → F := polySmul δ ω₂
  have hdeg₂' : degLe ω₂' n := degLe_smul hdeg₂
  have hbd₂' : ∀ x : F, -1 ≤ x → x ≤ 1 → absF (eval ω₂' n x) ≤ μ x := by
    intro x hxm hx1
    rw [eval_smul, absF_mul]
    have hδabs : absF δ = 1 := by
      rcases hδ with h | h <;> rw [h]
      · exact absF_of_nonneg (le_of_lt zero_lt_one)
      · rw [absF_neg]; exact absF_of_nonneg (le_of_lt zero_lt_one)
    rw [hδabs, one_mul]
    exact hbd₂ x hxm hx1
  have hτ₂_alt' : ∀ i, i ≤ n → eval ω₂' n (τ₂ i) = ε₁ * signF i * μ (τ₂ i) := by
    intro i hi
    rw [eval_smul, hτ₂_alt i hi]
    have hε₂_sq : ε₂ * ε₂ = 1 := by
      rcases hε₂ with rfl | rfl
      · exact one_mul (1 : F)
      · exact (neg_mul_neg (1 : F) 1).trans (one_mul 1)
    calc δ * (ε₂ * signF i * μ (τ₂ i))
      _ = (ε₁ * (ε₂ * ε₂)) * (signF i * μ (τ₂ i)) := by
        simp only [δ, mul_assoc]
      _ = ε₁ * signF i * μ (τ₂ i) := by
        rw [hε₂_sq, mul_one, mul_assoc]
  -- Helper: for any bounded f and alternating g at points τ, ε₁ * (g n - f n) ≥ 0 and g = f!
  have h_top_le : ∀ (f g : Nat → F) (τ : Nat → F),
      degLe f n → degLe g n →
      (∀ x, -1 ≤ x → x ≤ 1 → absF (eval f n x) ≤ μ x) →
      τ 0 ≤ 1 → -1 ≤ τ n → (∀ i, i < n → τ (i + 1) < τ i) →
      (∀ i, i ≤ n → eval g n (τ i) = ε₁ * signF i * μ (τ i)) →
      0 ≤ ε₁ * (g n - f n) ∧
        (ε₁ * (g n - f n) = 0 → ∀ i, i ≤ n → eval f n (τ i) = eval g n (τ i)) := by
    intro f g τ hdegf hdegg hbdf htop hbot hdec halt
    have hne := (strict_dec_ne hdec).2
    have hlead : g n - f n =
        sumRange (n + 1) (fun i => (eval g n (τ i) - eval f n (τ i)) / prodExcept n i (fun j => τ i - τ j)) := by
      have hsub := lagrange_leading_coeff n (polySub g f) (degLe_sub hdegg hdegf) τ hne
      simp only [polySub, eval_sub] at hsub
      exact hsub
    have h_eps_lead : ε₁ * (g n - f n) =
        sumRange (n + 1) (fun i =>
          (μ (τ i) - (ε₁ * signF i) * eval f n (τ i)) / (signF i * prodExcept n i (fun j => τ i - τ j))) := by
      rw [hlead, ← sumRange_mul_left]
      apply sumRange_congr
      intro i hi
      have hi_le : i ≤ n := Nat.lt_succ_iff.mp hi
      have h_term : ε₁ * ((eval g n (τ i) - eval f n (τ i)) / prodExcept n i (fun j => τ i - τ j)) =
          (μ (τ i) - (ε₁ * signF i) * eval f n (τ i)) / (signF i * prodExcept n i (fun j => τ i - τ j)) := by
        have hp_ne : prodExcept n i (fun j => τ i - τ j) ≠ 0 := by
          apply prodExcept_ne_zero
          intro j hj hji h0
          exact hne i j hi_le hj (Ne.symm hji) (eq_of_sub_eq_zero h0)
        have hs_ne : signF (F := F) i ≠ 0 := by
          intro hs0
          have h1 := signF_sq (F := F) i
          rw [hs0, zero_mul] at h1
          exact zero_ne_one h1
        have hsp_ne : signF i * prodExcept n i (fun j => τ i - τ j) ≠ 0 := mul_ne_zero hs_ne hp_ne
        -- Multiply both sides by (signF i * prodExcept):
        have h_eq : (ε₁ * ((eval g n (τ i) - eval f n (τ i)) / prodExcept n i (fun j => τ i - τ j))) *
            (signF i * prodExcept n i (fun j => τ i - τ j)) =
            μ (τ i) - (ε₁ * signF i) * eval f n (τ i) := by
          have hm : (eval g n (τ i) - eval f n (τ i)) / prodExcept n i (fun j => τ i - τ j) *
              (signF i * prodExcept n i (fun j => τ i - τ j)) =
              signF i * (eval g n (τ i) - eval f n (τ i)) := by
            rw [mul_comm (signF i) (prodExcept n i _), ← mul_assoc, div_mul_cancel hp_ne, mul_comm]
          rw [mul_assoc ε₁, hm, ← mul_assoc, halt i hi_le, mul_sub]
          have hε₁_sq : ε₁ * ε₁ = 1 := by
            rcases hε₁ with rfl | rfl
            · exact one_mul (1 : F)
            · exact (neg_mul_neg (1 : F) 1).trans (one_mul 1)
          have h1 : (ε₁ * signF i) * (ε₁ * signF i * μ (τ i)) = μ (τ i) := by
            calc (ε₁ * signF i) * (ε₁ * signF i * μ (τ i))
              _ = ((ε₁ * ε₁) * (signF i * signF i)) * μ (τ i) := by
                rw [← mul_assoc (ε₁ * signF i) (ε₁ * signF i) (μ (τ i))]
                rw [mul_assoc ε₁ (signF i) (ε₁ * signF i), ← mul_assoc (signF i) ε₁ (signF i)]
                rw [mul_comm (signF i) ε₁, mul_assoc ε₁ (signF i) (signF i)]
                rw [← mul_assoc ε₁ ε₁ (signF i * signF i)]
              _ = μ (τ i) := by rw [hε₁_sq, signF_sq, one_mul, one_mul]
          rw [h1]
        have h_res := congrArg (· / (signF i * prodExcept n i (fun j => τ i - τ j))) h_eq
        rwa [mul_div_cancel_right hsp_ne] at h_res
      exact h_term
    have hτ_range : ∀ i, i ≤ n → -1 ≤ τ i ∧ τ i ≤ 1 := by
      intro i hi
      have hlt := (strict_dec_ne hdec).1
      have hhi : τ i ≤ τ 0 := by
        cases i with
        | zero => exact le_refl (τ 0)
        | succ k => exact le_of_lt (hlt 0 (k + 1) (Nat.zero_lt_succ k) hi)
      have hlo : τ n ≤ τ i := by
        rcases Nat.lt_or_eq_of_le hi with hlt_in | heq
        · exact le_of_lt (hlt i n hlt_in (Nat.le_refl n))
        · rw [heq]; exact le_refl (τ n)
      exact ⟨le_trans hbot hlo, le_trans hhi htop⟩
    have h_terms_nonneg : ∀ i, i < n + 1 →
        0 ≤ (μ (τ i) - (ε₁ * signF i) * eval f n (τ i)) / (signF i * prodExcept n i (fun j => τ i - τ j)) := by
      intro i hi
      have hi_le : i ≤ n := Nat.lt_succ_iff.mp hi
      have hr := hτ_range i hi_le
      have hbf := hbdf (τ i) hr.1 hr.2
      have hnum : 0 ≤ μ (τ i) - (ε₁ * signF i) * eval f n (τ i) := by
        apply sub_nonneg.mpr
        have habs : absF ((ε₁ * signF i) * eval f n (τ i)) ≤ μ (τ i) := by
          rw [absF_mul, absF_mul]
          have hεabs : absF ε₁ = 1 := by
            rcases hε₁ with rfl | rfl
            · exact absF_of_nonneg (le_of_lt zero_lt_one)
            · rw [absF_neg]; exact absF_of_nonneg (le_of_lt zero_lt_one)
          rw [hεabs, signF_abs, one_mul, one_mul]
          exact hbf
        exact le_trans (le_absF _) habs
      exact div_nonneg hnum (sign_prodExcept_pos hdec hi_le)
    constructor
    · rw [h_eps_lead]
      exact sumRange_nonneg h_terms_nonneg
    · intro hz i hi_le
      rw [h_eps_lead] at hz
      have hterm0 := sumRange_nonneg_eq_zero h_terms_nonneg hz i (Nat.lt_succ_of_le hi_le)
      have hpos := sign_prodExcept_pos hdec hi_le
      have hmul0 := congrArg (· * (signF i * prodExcept n i (fun j => τ i - τ j))) hterm0
      rw [div_mul_cancel (Ne.symm (ne_of_lt hpos)), zero_mul] at hmul0
      have h_eq1 : (ε₁ * signF i) * eval f n (τ i) = μ (τ i) :=
        (eq_of_sub_eq_zero hmul0).symm
      have hε₁_sq : ε₁ * ε₁ = 1 := by
        rcases hε₁ with rfl | rfl
        · exact one_mul (1 : F)
        · exact (neg_mul_neg (1 : F) 1).trans (one_mul 1)
      have h_eq2 := congrArg ((ε₁ * signF i) * ·) h_eq1
      have h_lhs : (ε₁ * signF i) * ((ε₁ * signF i) * eval f n (τ i)) = eval f n (τ i) := by
        calc (ε₁ * signF i) * ((ε₁ * signF i) * eval f n (τ i))
          _ = ((ε₁ * ε₁) * (signF i * signF i)) * eval f n (τ i) := by
            rw [← mul_assoc (ε₁ * signF i) (ε₁ * signF i) (eval f n (τ i))]
            rw [mul_assoc ε₁ (signF i) (ε₁ * signF i), ← mul_assoc (signF i) ε₁ (signF i)]
            rw [mul_comm (signF i) ε₁, mul_assoc ε₁ (signF i) (signF i)]
            rw [← mul_assoc ε₁ ε₁ (signF i * signF i)]
          _ = eval f n (τ i) := by rw [hε₁_sq, signF_sq, one_mul, one_mul]
      rw [h_lhs, ← halt i hi_le] at h_eq2
      exact h_eq2
  have h12 := h_top_le ω₂' ω₁ τ₁ hdeg₂' hdeg₁ hbd₂' hτ₁_top hτ₁_bot hτ₁_dec hτ₁_alt
  have h21 := h_top_le ω₁ ω₂' τ₂ hdeg₁ hdeg₂' hbd₁ hτ₂_top hτ₂_bot hτ₂_dec hτ₂_alt'
  have hneg_eq : ε₁ * (ω₂' n - ω₁ n) = -(ε₁ * (ω₁ n - ω₂' n)) := by
    rw [← mul_neg, neg_sub]
  have hzero : ε₁ * (ω₁ n - ω₂' n) = 0 := by
    apply le_antisymm _ h12.1
    have hle := neg_nonpos.mpr h21.1
    rw [hneg_eq, neg_neg] at hle
    exact hle
  have heq_pts := h12.2 hzero
  have hvan : ∀ k, k ≤ n → (polySub ω₁ ω₂') k = 0 := by
    apply poly_vanish_of_roots n (polySub ω₁ ω₂') (degLe_sub hdeg₁ hdeg₂') τ₁ (strict_dec_ne hτ₁_dec).2
    intro i hi
    rw [eval_sub, heq_pts i hi, sub_self]
  refine ⟨δ, hδ, ?_⟩
  intro k
  by_cases hkn : k ≤ n
  · have h0 := hvan k hkn
    simp only [polySub] at h0
    have hω : ω₁ k = ω₂' k := eq_of_sub_eq_zero h0
    have hω' := congrArg (δ * ·) hω
    simp only [ω₂', polySmul] at hω'
    rw [← mul_assoc, hδ_sq, one_mul] at hω'
    exact hω'.symm
  · have hnk : n < k := Nat.lt_of_not_le hkn
    rw [hdeg₂ k hnk, hdeg₁ k hnk, mul_zero]

end SnakeUnique

section Counterexample

variable {F : Type} [OField F]

theorem natCastF_sub {a b : Nat} (h : b ≤ a) :
    (natCastF a : F) - natCastF b = natCastF (a - b) := by
  have h1 : natCastF (a - b) + natCastF b = (natCastF a : F) := by
    rw [← natCastF_add, Nat.sub_add_cancel h]
  have h2 := congrArg (· - natCastF b) h1
  rw [add_sub_cancel] at h2
  exact h2.symm

theorem natCastF_lt {a b : Nat} (h : a < b) : (natCastF a : F) < natCastF b := by
  apply sub_pos.mp
  rw [natCastF_sub (Nat.le_of_lt h)]
  exact natCastF_pos (Nat.sub_pos_of_lt h)

def muFn (x : F) : F :=
  natCastF 2000 * powF x 4 - natCastF 3215 * powF x 2 + natCastF 1296

def muPoly : Nat → F
  | 0 => natCastF 1296
  | 2 => -(natCastF 3215)
  | 4 => natCastF 2000
  | _ => 0

def omegaPoly : Nat → F
  | 1 => natCastF 1656
  | 3 => -(natCastF 4075)
  | 5 => natCastF 2500
  | _ => 0

theorem degLe_muPoly : degLe (muPoly (F := F)) 5 := by
  intro k hk
  rcases k with _ | _ | _ | _ | _ | _ | k'
  · exact absurd hk (by decide)
  · exact absurd hk (by decide)
  · exact absurd hk (by decide)
  · exact absurd hk (by decide)
  · exact absurd hk (by decide)
  · exact absurd hk (by decide)
  · rfl

theorem degLe_omegaPoly : degLe (omegaPoly (F := F)) 5 := by
  intro k hk
  rcases k with _ | _ | _ | _ | _ | _ | k'
  · exact absurd hk (by decide)
  · exact absurd hk (by decide)
  · exact absurd hk (by decide)
  · exact absurd hk (by decide)
  · exact absurd hk (by decide)
  · exact absurd hk (by decide)
  · rfl

theorem eval_muPoly (x : F) : eval muPoly 5 x = muFn x := by
  unfold eval muPoly muFn
  simp only [sumRange, zero_add, powF_zero, mul_one, zero_mul, add_zero, neg_mul]
  rw [add_comm (natCastF 1296) (-(natCastF 3215 * powF x 2)), add_assoc]
  rw [add_comm (natCastF 1296) (natCastF 2000 * powF x 4), ← add_assoc]
  rw [add_comm (-(natCastF 3215 * powF x 2)) (natCastF 2000 * powF x 4), ← sub_eq_add_neg]

theorem eval_omegaPoly (x : F) :
    eval omegaPoly 5 x = natCastF 2500 * powF x 5 - natCastF 4075 * powF x 3 + natCastF 1656 * x := by
  unfold eval omegaPoly
  simp only [sumRange, zero_add, powF_zero, powF_one, zero_mul, add_zero, neg_mul]
  rw [sub_eq_add_neg (natCastF 2500 * powF x 5)]
  rw [add_comm (natCastF 1656 * x) (-(natCastF 4075 * powF x 3))]
  rw [add_assoc (-(natCastF 4075 * powF x 3)) (natCastF 1656 * x) (natCastF 2500 * powF x 5)]
  rw [add_comm (natCastF 1656 * x) (natCastF 2500 * powF x 5), ← add_assoc]
  rw [add_comm (-(natCastF 4075 * powF x 3)) (natCastF 2500 * powF x 5)]

-- Clean algebraic helpers for powers
private theorem powF_2 (x : F) : powF x 2 = x * x := by
  rw [powF_succ, powF_one]

private theorem powF_3 (x : F) : powF x 3 = powF x 2 * x := rfl
private theorem powF_4 (x : F) : powF x 4 = powF x 2 * powF x 2 := by
  rw [powF_succ, powF_succ, mul_assoc, ← powF_2]

private theorem powF_5 (x : F) : powF x 5 = powF x 4 * x := rfl

private theorem powF_neg_two (x : F) : powF (-x) 2 = powF x 2 := by
  rw [powF_2, powF_2, neg_mul_neg]

private theorem powF_neg_three (x : F) : powF (-x) 3 = -(powF x 3) := by
  rw [powF_3, powF_neg_two, mul_neg, powF_3]

private theorem powF_neg_four (x : F) : powF (-x) 4 = powF x 4 := by
  rw [powF_4, powF_neg_two, powF_4]

private theorem powF_neg_five (x : F) : powF (-x) 5 = -(powF x 5) := by
  rw [powF_5, powF_neg_four, mul_neg, powF_5]

private theorem quad_mul_expand (a b c d u : F) :
    (a * u + b) * (c * u + d) = (a * c) * (u * u) + (a * d + b * c) * u + b * d := by
  rw [right_distrib, left_distrib, left_distrib]
  have h1 : a * u * (c * u) = (a * c) * (u * u) := by
    rw [mul_assoc a u (c * u), ← mul_assoc u c u, mul_comm u c, mul_assoc c u u, ← mul_assoc a c (u * u)]
  have h2 : a * u * d = (a * d) * u := by
    rw [mul_assoc a u d, mul_comm u d, ← mul_assoc a d u]
  have h3 : b * (c * u) = (b * c) * u := by
    rw [mul_assoc b c u]
  rw [h1, h2, h3, right_distrib (a * d) (b * c) u]
  rw [add_assoc (a * c * (u * u)) (a * d * u) (b * c * u + b * d)]
  rw [← add_assoc (a * d * u) (b * c * u) (b * d)]
  rw [← add_assoc (a * c * (u * u)) (a * d * u + b * c * u) (b * d)]

private theorem quad_sub_sq_add (a b k u : F) :
    (a * u - b) * (a * u - b) + k =
      (a * a) * (u * u) - (a * b + b * a) * u + (b * b + k) := by
  rw [sub_eq_add_neg (a * u) b, quad_mul_expand a (-b) a (-b) u]
  rw [mul_neg, neg_mul, neg_mul_neg, ← neg_add, neg_mul (a * b + b * a) u]
  rw [← sub_eq_add_neg (a * a * (u * u)) ((a * b + b * a) * u)]
  rw [add_assoc ((a * a) * (u * u) - (a * b + b * a) * u) (b * b) k]

theorem muFn_pos (x : F) : (0 : F) < muFn x := by
  have h_id : natCastF 8000 * muFn x =
      (natCastF 4000 * powF x 2 - natCastF 3215) * (natCastF 4000 * powF x 2 - natCastF 3215) +
        natCastF 31775 := by
    unfold muFn
    rw [quad_sub_sq_add (natCastF 4000) (natCastF 3215) (natCastF 31775) (powF x 2)]
    rw [← powF_4, ← natCastF_mul, ← natCastF_mul, ← natCastF_mul, ← natCastF_add]
    rw [← natCastF_mul, ← natCastF_add]
    rw [left_distrib, mul_sub]
    rw [← mul_assoc (natCastF 8000) (natCastF 2000), ← natCastF_mul]
    rw [← mul_assoc (natCastF 8000) (natCastF 3215), ← natCastF_mul]
    rw [← natCastF_mul]
  have hpos_rhs : (0 : F) <
      (natCastF 4000 * powF x 2 - natCastF 3215) * (natCastF 4000 * powF x 2 - natCastF 3215) +
        natCastF 31775 :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) (natCastF_pos (by decide))
  rw [← h_id] at hpos_rhs
  have h8000 : (0 : F) < natCastF 8000 := natCastF_pos (by decide)
  have hdiv := div_pos hpos_rhs h8000
  rw [mul_comm (natCastF 8000) (muFn x), mul_div_cancel_right (Ne.symm (ne_of_lt h8000))] at hdiv
  exact hdiv

-- Multiply polynomial p by (a * X + b)
private def mulLinCoeff (a b : F) (p : Nat → F) : Nat → F
  | 0 => b * p 0
  | k + 1 => a * p k + b * p (k + 1)

private theorem degLe_mulLinCoeff (a b : F) {p : Nat → F} {m : Nat} (hp : degLe p m) :
    degLe (mulLinCoeff a b p) (m + 1) := by
  intro k hk
  cases k with
  | zero => exact absurd hk (Nat.not_lt_zero _)
  | succ r =>
    simp only [mulLinCoeff]
    have hr : m < r := Nat.lt_of_succ_lt_succ hk
    rw [hp r hr, hp (r + 1) (Nat.lt_succ_of_lt hr), mul_zero, mul_zero, add_zero]

private theorem eval_mulLinCoeff (a b : F) {p : Nat → F} {m : Nat} (hp : degLe p m) (x : F) :
    eval (mulLinCoeff a b p) (m + 1) x = (a * x + b) * eval p m x := by
  unfold eval
  rw [sumRange_succ_front (m + 1) (fun k => mulLinCoeff a b p k * powF x k)]
  have h0 : mulLinCoeff a b p 0 * powF x 0 = b * (p 0 * powF x 0) := by
    simp only [mulLinCoeff, powF_zero, mul_one]
  have hshift :
      sumRange (m + 1) (fun k => mulLinCoeff a b p (k + 1) * powF x (k + 1)) =
        (a * x) * sumRange (m + 1) (fun k => p k * powF x k) +
          b * sumRange (m + 1) (fun k => p (k + 1) * powF x (k + 1)) := by
    have hterm : (fun k => mulLinCoeff a b p (k + 1) * powF x (k + 1)) =
        (fun k => (a * x) * (p k * powF x k) + b * (p (k + 1) * powF x (k + 1))) := by
      funext k
      simp only [mulLinCoeff, right_distrib, powF_succ]
      have hL : (a * p k) * (powF x k * x) = (a * x) * (p k * powF x k) := by
        rw [mul_assoc a (p k) (powF x k * x), ← mul_assoc (p k) (powF x k) x]
        rw [mul_comm (p k * powF x k) x, ← mul_assoc a x (p k * powF x k)]
      have hR : (b * p (k + 1)) * (powF x k * x) = b * (p (k + 1) * (powF x k * x)) := by
        rw [mul_assoc]
      rw [hL, hR]
    rw [hterm, sumRange_add, sumRange_mul_left, sumRange_mul_left]
  rw [h0, hshift]
  have hcomb :
      b * (p 0 * powF x 0) +
        ((a * x) * sumRange (m + 1) (fun k => p k * powF x k) +
          b * sumRange (m + 1) (fun k => p (k + 1) * powF x (k + 1))) =
      (a * x) * sumRange (m + 1) (fun k => p k * powF x k) +
        b * sumRange (m + 2) (fun k => p k * powF x k) := by
    rw [add_comm ((a * x) * sumRange (m + 1) _)]
    rw [← add_assoc (b * (p 0 * powF x 0)) (b * sumRange (m + 1) _)]
    rw [← left_distrib b (p 0 * powF x 0) (sumRange (m + 1) _)]
    rw [← sumRange_succ_front (m + 1) (fun k => p k * powF x k)]
    rw [add_comm]
  rw [hcomb]
  have hm2 : sumRange (m + 2) (fun k => p k * powF x k) = sumRange (m + 1) (fun k => p k * powF x k) := by
    rw [sumRange, hp (m + 1) (Nat.lt_succ_self m), zero_mul, add_zero]
  rw [hm2, ← right_distrib]

private def rFactored (x : F) : F :=
  (1 - x) *
    ((natCastF 5 * x - natCastF 4) * (natCastF 5 * x - natCastF 4)) *
    ((natCastF 10 * x + natCastF 9) * (natCastF 10 * x + natCastF 9))

private theorem rFactored_nonneg {x : F} (hx : x ≤ 1) : (0 : F) ≤ rFactored x := by
  unfold rFactored
  exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hx) (sq_nonneg _)) (sq_nonneg _)

-- Build R(x) = (1 - x) * (5x - 4)^2 * (10x + 9)^2 via mulLinCoeff
private def rPoly0 : Nat → F := fun k => if k = 0 then 1 else 0
private def rPoly1 : Nat → F := mulLinCoeff (-1 : F) 1 rPoly0
private def rPoly2 : Nat → F := mulLinCoeff (natCastF 5) (-(natCastF 4)) rPoly1
private def rPoly3 : Nat → F := mulLinCoeff (natCastF 5) (-(natCastF 4)) rPoly2
private def rPoly4 : Nat → F := mulLinCoeff (natCastF 10) (natCastF 9) rPoly3
private def rPoly5 : Nat → F := mulLinCoeff (natCastF 10) (natCastF 9) rPoly4

private theorem rPoly_deg0 : degLe (rPoly0 (F := F)) 0 := by
  intro k hk; simp [rPoly0, Nat.ne_of_gt hk]
private theorem rPoly_deg1 : degLe (rPoly1 (F := F)) 1 := degLe_mulLinCoeff _ _ rPoly_deg0
private theorem rPoly_deg2 : degLe (rPoly2 (F := F)) 2 := degLe_mulLinCoeff _ _ rPoly_deg1
private theorem rPoly_deg3 : degLe (rPoly3 (F := F)) 3 := degLe_mulLinCoeff _ _ rPoly_deg2
private theorem rPoly_deg4 : degLe (rPoly4 (F := F)) 4 := degLe_mulLinCoeff _ _ rPoly_deg3

private theorem eval_rPoly5 (x : F) : eval rPoly5 5 x = rFactored x := by
  have e0 : eval (rPoly0 (F := F)) 0 x = 1 := by
    simp [eval, rPoly0, sumRange, powF_zero, zero_add, mul_one]
  have e1 : eval (rPoly1 (F := F)) 1 x = 1 - x := by
    rw [rPoly1, eval_mulLinCoeff _ _ rPoly_deg0, e0, mul_one, neg_one_mul, add_comm, ← sub_eq_add_neg]
  have e2 : eval (rPoly2 (F := F)) 2 x = (natCastF 5 * x - natCastF 4) * (1 - x) := by
    rw [rPoly2, eval_mulLinCoeff _ _ rPoly_deg1, e1, ← sub_eq_add_neg]
  have e3 : eval (rPoly3 (F := F)) 3 x =
      (natCastF 5 * x - natCastF 4) * ((natCastF 5 * x - natCastF 4) * (1 - x)) := by
    rw [rPoly3, eval_mulLinCoeff _ _ rPoly_deg2, e2, ← sub_eq_add_neg]
  have e4 : eval (rPoly4 (F := F)) 4 x =
      (natCastF 10 * x + natCastF 9) * ((natCastF 5 * x - natCastF 4) * ((natCastF 5 * x - natCastF 4) * (1 - x))) := by
    rw [rPoly4, eval_mulLinCoeff _ _ rPoly_deg3, e3]
  rw [rPoly5, eval_mulLinCoeff _ _ rPoly_deg4, e4]
  unfold rFactored
  rw [← mul_assoc (natCastF 10 * x + natCastF 9) (natCastF 10 * x + natCastF 9)]
  rw [← mul_assoc (natCastF 5 * x - natCastF 4) (natCastF 5 * x - natCastF 4) (1 - x)]
  rw [mul_comm ((natCastF 10 * x + natCastF 9) * (natCastF 10 * x + natCastF 9)) _]
  rw [mul_comm ((natCastF 5 * x - natCastF 4) * (natCastF 5 * x - natCastF 4)) (1 - x)]

-- Explicit coefficients of rPoly5:
private theorem rPoly_coeffs :
    rPoly5 (F := F) 0 = natCastF 1296 ∧
    rPoly5 (F := F) 1 = -(natCastF 1656) ∧
    rPoly5 (F := F) 2 = -(natCastF 3215) ∧
    rPoly5 (F := F) 3 = natCastF 4075 ∧
    rPoly5 (F := F) 4 = natCastF 2000 ∧
    rPoly5 (F := F) 5 = -(natCastF 2500) := by
  -- Compute rPoly1..rPoly5 values cleanly using Nat arithmetic!
  have hr1 : rPoly1 (F := F) 0 = 1 ∧ rPoly1 (F := F) 1 = -1 ∧ rPoly1 (F := F) 2 = 0 := by
    refine ⟨?_, ?_, ?_⟩
    · simp [rPoly1, mulLinCoeff, rPoly0, mul_one]
    · simp [rPoly1, mulLinCoeff, rPoly0, mul_zero, mul_one, add_zero]
    · exact rPoly_deg1 2 (by decide)
  have hr2 : rPoly2 (F := F) 0 = -(natCastF 4) ∧ rPoly2 (F := F) 1 = natCastF 9 ∧
      rPoly2 (F := F) 2 = -(natCastF 5) ∧ rPoly2 (F := F) 3 = 0 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [rPoly2, mulLinCoeff, hr1.1, mul_one]
    · simp only [rPoly2, mulLinCoeff, hr1.1, hr1.2.1, mul_one, mul_neg, neg_neg]
      rw [← natCastF_add]
    · simp only [rPoly2, mulLinCoeff, hr1.2.1, hr1.2.2, mul_zero, add_zero, mul_neg, mul_one]
    · exact rPoly_deg2 3 (by decide)
  have hr3 : rPoly3 (F := F) 0 = natCastF 16 ∧ rPoly3 (F := F) 1 = -(natCastF 56) ∧
      rPoly3 (F := F) 2 = natCastF 65 ∧ rPoly3 (F := F) 3 = -(natCastF 25) ∧ rPoly3 (F := F) 4 = 0 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [rPoly3, mulLinCoeff, hr2.1, neg_mul_neg, ← natCastF_mul]
    · simp only [rPoly3, mulLinCoeff, hr2.1, hr2.2.1, mul_neg, neg_mul, ← natCastF_mul, ← neg_add, ← natCastF_add]
    · simp only [rPoly3, mulLinCoeff, hr2.2.1, hr2.2.2.1, neg_mul_neg, ← natCastF_mul, ← natCastF_add]
    · simp only [rPoly3, mulLinCoeff, hr2.2.2.1, hr2.2.2.2, mul_zero, add_zero, mul_neg, ← natCastF_mul]
    · exact rPoly_deg3 4 (by decide)
  have hr4 : rPoly4 (F := F) 0 = natCastF 144 ∧ rPoly4 (F := F) 1 = -(natCastF 344) ∧
      rPoly4 (F := F) 2 = natCastF 25 ∧ rPoly4 (F := F) 3 = natCastF 425 ∧
      rPoly4 (F := F) 4 = -(natCastF 250) ∧ rPoly4 (F := F) 5 = 0 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [rPoly4, mulLinCoeff, hr3.1, ← natCastF_mul]
    · simp only [rPoly4, mulLinCoeff, hr3.1, hr3.2.1, mul_neg, ← natCastF_mul]
      have h_eq : (natCastF (10 * 16) : F) + -(natCastF (9 * 56)) = -(natCastF 344) := by
        have h1 : (natCastF (9 * 56) : F) = natCastF 344 + natCastF (10 * 16) := by
          rw [← natCastF_add]
        rw [h1, neg_add, add_comm (-(natCastF 344)), ← add_assoc, add_neg_cancel, zero_add]
      exact h_eq
    · simp only [rPoly4, mulLinCoeff, hr3.2.1, hr3.2.2.1, mul_neg, ← natCastF_mul]
      have h_eq : -(natCastF (10 * 56) : F) + natCastF (9 * 65) = natCastF 25 := by
        have h1 : (natCastF (9 * 65) : F) = natCastF (10 * 56) + natCastF 25 := by
          rw [← natCastF_add]
        rw [h1, ← add_assoc, neg_add_cancel, zero_add]
      exact h_eq
    · simp only [rPoly4, mulLinCoeff, hr3.2.2.1, hr3.2.2.2.1, mul_neg, ← natCastF_mul]
      have h_eq : (natCastF (10 * 65) : F) + -(natCastF (9 * 25)) = natCastF 425 := by
        have h1 : (natCastF (10 * 65) : F) = natCastF 425 + natCastF (9 * 25) := by
          rw [← natCastF_add]
        rw [h1, add_assoc, add_neg_cancel, add_zero]
      exact h_eq
    · simp only [rPoly4, mulLinCoeff, hr3.2.2.2.1, hr3.2.2.2.2, mul_zero, add_zero, mul_neg, ← natCastF_mul]
    · exact rPoly_deg4 5 (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [rPoly5, mulLinCoeff, hr4.1, ← natCastF_mul]
  · simp only [rPoly5, mulLinCoeff, hr4.1, hr4.2.1, mul_neg, ← natCastF_mul]
    have h1 : (natCastF (9 * 344) : F) = natCastF 1656 + natCastF (10 * 144) := by
      rw [← natCastF_add]
    rw [h1, neg_add, add_comm (-(natCastF 1656)), ← add_assoc, add_neg_cancel, zero_add]
  · simp only [rPoly5, mulLinCoeff, hr4.2.1, hr4.2.2.1, mul_neg, ← natCastF_mul]
    have h1 : (natCastF (10 * 344) : F) = natCastF 3215 + natCastF (9 * 25) := by
      rw [← natCastF_add]
    rw [h1, neg_add, add_assoc (-(natCastF (F := F) 3215)) (-(natCastF (F := F) (9 * 25))) (natCastF (9 * 25))]
    rw [neg_add_cancel, add_zero]
  · simp only [rPoly5, mulLinCoeff, hr4.2.2.1, hr4.2.2.2.1, ← natCastF_mul, ← natCastF_add]
  · simp only [rPoly5, mulLinCoeff, hr4.2.2.2.1, hr4.2.2.2.2.1, mul_neg, ← natCastF_mul]
    have h1 : (natCastF (10 * 425) : F) = natCastF 2000 + natCastF (9 * 250) := by
      rw [← natCastF_add]
    rw [h1, add_assoc, add_neg_cancel, add_zero]
  · simp only [rPoly5, mulLinCoeff, hr4.2.2.2.2.1, hr4.2.2.2.2.2, mul_zero, add_zero, mul_neg, ← natCastF_mul]

private theorem muFn_sub_omega (x : F) : muFn x - eval omegaPoly 5 x = rFactored x := by
  rw [← eval_rPoly5 x, ← eval_muPoly x, ← eval_sub]
  unfold eval polySub
  apply sumRange_congr
  intro k hk
  rcases rPoly_coeffs (F := F) with ⟨h0, h1, h2, h3, h4, h5⟩
  rcases k with _ | _ | _ | _ | _ | _ | k'
  · simp [muPoly, omegaPoly, h0, sub_zero]
  · simp [muPoly, omegaPoly, h1, zero_sub]
  · simp [muPoly, omegaPoly, h2, sub_zero]
  · simp [muPoly, omegaPoly, h3, zero_sub, neg_neg]
  · simp [muPoly, omegaPoly, h4, sub_zero]
  · simp [muPoly, omegaPoly, h5, zero_sub]
  · exact absurd hk (by omega)

private theorem muFn_add_omega (x : F) : muFn x + eval omegaPoly 5 x = rFactored (-x) := by
  have h_even : muFn (-x) = muFn x := by
    unfold muFn
    rw [powF_neg_four, powF_neg_two]
  have h_odd : eval omegaPoly 5 (-x) = -(eval omegaPoly 5 x) := by
    rw [eval_omegaPoly, eval_omegaPoly, powF_neg_five, powF_neg_three]
    rw [mul_neg, mul_neg, mul_neg, sub_eq_add_neg, neg_neg, sub_eq_add_neg]
    rw [neg_add, neg_add, neg_neg]
  have h := muFn_sub_omega (-x)
  rw [h_even, h_odd, sub_eq_add_neg, neg_neg] at h
  exact h

theorem omegaPoly_bounded :
    ∀ x : F, -1 ≤ x → x ≤ 1 → absF (eval omegaPoly 5 x) ≤ muFn x := by
  intro x hxm hx1
  rw [absF_le_iff]
  constructor
  · apply sub_nonneg.mp
    rw [sub_eq_add_neg, neg_neg, add_comm, muFn_add_omega x]
    apply rFactored_nonneg
    have := neg_le_neg hxm
    rwa [neg_neg] at this
  · apply sub_nonneg.mp
    rw [muFn_sub_omega x]
    exact rFactored_nonneg hx1

private def tauPoints : Nat → F
  | 0 => 1
  | 1 => natCastF 9 / natCastF 10
  | 2 => natCastF 4 / natCastF 5
  | 3 => -(natCastF 4 / natCastF 5)
  | 4 => -(natCastF 9 / natCastF 10)
  | 5 => -1
  | _ => 0

private theorem neg_lt_neg {a b : F} (h : a < b) : -b < -a :=
  sub_pos.mp (by
    rw [sub_eq_add_neg, neg_neg, add_comm, ← sub_eq_add_neg]
    exact sub_pos.mpr h)

theorem omegaPoly_isSnake : IsSnakeAlt muFn 5 (omegaPoly (F := F)) 1 := by
  refine ⟨Or.inl rfl, degLe_omegaPoly, omegaPoly_bounded, tauPoints, ?_, ?_, ?_, ?_⟩
  · exact le_refl 1
  · exact le_refl (-1)
  · intro i hi
    have h10 : (0 : F) < natCastF 10 := natCastF_pos (by decide)
    have h5 : (0 : F) < natCastF 5 := natCastF_pos (by decide)
    have h9_10 : natCastF 9 / natCastF 10 < (1 : F) := by
      apply sub_pos.mp
      have h1 : (1 : F) - natCastF 9 / natCastF 10 = (1 : F) / natCastF 10 := by
        have h10_ne : natCastF (F := F) 10 ≠ 0 := Ne.symm (ne_of_lt h10)
        have h_id : (1 : F) = natCastF 10 / natCastF 10 := (div_self h10_ne).symm
        conv => lhs; lhs; rw [h_id]
        rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, ← sub_mul, natCastF_sub (by decide), natCastF_one]
      rw [h1]
      exact div_pos zero_lt_one h10
    have h4_5 : natCastF (F := F) 4 / natCastF 5 < natCastF 9 / natCastF 10 := by
      apply sub_pos.mp
      have h5_ne : natCastF (F := F) 5 ≠ 0 := Ne.symm (ne_of_lt h5)
      have h10_ne : natCastF (F := F) 10 ≠ 0 := Ne.symm (ne_of_lt h10)
      have heq45 : natCastF (F := F) 4 / natCastF 5 = natCastF 8 / natCastF 10 := by
        have h_mul : (natCastF (F := F) 4 / natCastF 5) * natCastF 10 = natCastF 8 := by
          have h10_2 : natCastF (F := F) 10 = natCastF 5 * natCastF 2 := by rw [← natCastF_mul]
          rw [h10_2, ← mul_assoc, div_mul_cancel h5_ne, ← natCastF_mul]
        have := congrArg (· / natCastF (F := F) 10) h_mul
        rwa [mul_div_cancel_right h10_ne] at this
      rw [heq45, div_eq_mul_inv, div_eq_mul_inv, ← sub_mul, natCastF_sub (a := 9) (b := 8) (by decide), natCastF_one, ← div_eq_mul_inv]
      exact div_pos zero_lt_one h10
    have h0_45 : (0 : F) < natCastF 4 / natCastF 5 := div_pos (natCastF_pos (by decide)) h5
    have hneg_45 : -(natCastF (F := F) 4 / natCastF 5) < natCastF 4 / natCastF 5 :=
      lt_trans (by have h := neg_lt_neg h0_45; rwa [neg_zero] at h) h0_45
    rcases i with _ | _ | _ | _ | _ | i'
    · exact h9_10
    · exact h4_5
    · exact hneg_45
    · exact neg_lt_neg h4_5
    · exact neg_lt_neg h9_10
    · exact absurd hi (by omega)
  · intro i hi
    have h5_ne : natCastF (F := F) 5 ≠ 0 := Ne.symm (ne_of_lt (natCastF_pos (by decide)))
    have h10_ne : natCastF (F := F) 10 ≠ 0 := Ne.symm (ne_of_lt (natCastF_pos (by decide)))
    have hr1 : rFactored (F := F) 1 = 0 := by
      simp only [rFactored, sub_self, zero_mul]
    have hr45 : rFactored (F := F) (natCastF 4 / natCastF 5) = 0 := by
      simp only [rFactored, mul_div_cancel h5_ne, sub_self, mul_zero, zero_mul]
    have hr910 : rFactored (F := F) (-(natCastF 9 / natCastF 10)) = 0 := by
      simp only [rFactored, mul_neg, mul_div_cancel h10_ne, neg_add_cancel, mul_zero]
    rcases i with _ | _ | _ | _ | _ | _ | i'
    · simp only [tauPoints, signF, one_mul]
      have h := muFn_sub_omega (1 : F)
      rw [hr1] at h
      exact (eq_of_sub_eq_zero h).symm
    · simp only [tauPoints, signF, one_mul, neg_mul]
      have h := muFn_add_omega (natCastF (F := F) 9 / natCastF 10)
      rw [hr910] at h
      have h' := congrArg (· - muFn (natCastF (F := F) 9 / natCastF 10)) h
      rw [add_comm (muFn _) (eval omegaPoly 5 _), add_sub_cancel, zero_sub] at h'
      exact h'
    · simp only [tauPoints, signF, neg_neg, one_mul]
      have h := muFn_sub_omega (natCastF (F := F) 4 / natCastF 5)
      rw [hr45] at h
      exact (eq_of_sub_eq_zero h).symm
    · simp only [tauPoints, signF, neg_neg, one_mul, neg_mul]
      have h := muFn_add_omega (-(natCastF (F := F) 4 / natCastF 5))
      rw [neg_neg, hr45] at h
      have h' := congrArg (· - muFn (-(natCastF (F := F) 4 / natCastF 5))) h
      rw [add_comm (muFn _) (eval omegaPoly 5 _), add_sub_cancel, zero_sub] at h'
      exact h'
    · simp only [tauPoints, signF, neg_neg, one_mul]
      have h := muFn_sub_omega (-(natCastF (F := F) 9 / natCastF 10))
      rw [hr910] at h
      exact (eq_of_sub_eq_zero h).symm
    · simp only [tauPoints, signF, neg_neg, one_mul, neg_mul]
      have h := muFn_add_omega (-1 : F)
      rw [neg_neg, hr1] at h
      have h' := congrArg (· - muFn (-1 : F)) h
      rw [add_comm (muFn _) (eval omegaPoly 5 _), add_sub_cancel, zero_sub] at h'
      exact h'
    · exact absurd hi (by omega)

theorem eval_deriv_omegaPoly (x : F) :
    eval (deriv omegaPoly) 4 x =
      natCastF 12500 * powF x 4 - natCastF 12225 * powF x 2 + natCastF 1656 := by
  unfold eval deriv omegaPoly
  simp only [sumRange, zero_add, powF_zero, mul_one, mul_zero, zero_mul, add_zero, mul_neg]
  rw [← natCastF_mul, ← natCastF_mul, ← natCastF_mul]
  have e1 : 1 * 1656 = 1656 := rfl
  have e2 : 3 * 4075 = 12225 := rfl
  have e3 : 5 * 2500 = 12500 := rfl
  rw [e1, e2, e3, neg_mul, sub_eq_add_neg (natCastF 12500 * powF x 4)]
  rw [add_comm (natCastF 1656 + -(natCastF 12225 * powF x 2)) (natCastF 12500 * powF x 4)]
  rw [add_comm (natCastF 1656) (-(natCastF 12225 * powF x 2)), ← add_assoc]

theorem omegaPoly_deriv_bound :
    ∀ x : F, -1 ≤ x → x ≤ 1 → absF (eval (deriv omegaPoly) 4 x) ≤ natCastF 1931 := by
  intro x hxm hx1
  have hx : absF x ≤ 1 := absF_le_iff.mpr ⟨hxm, hx1⟩
  have hx2 : powF x 2 ≤ 1 := (absF_le_iff.mp (powF_le_one_of_abs_le_one hx 2)).2
  rw [absF_le_iff]
  constructor
  · apply sub_nonneg.mp
    rw [sub_eq_add_neg, neg_neg]
    have h_id : natCastF 2000 * (eval (deriv omegaPoly) 4 x + natCastF 1931) =
        (natCastF 5000 * powF x 2 - natCastF 2445) * (natCastF 5000 * powF x 2 - natCastF 2445) +
          natCastF 1195975 := by
      rw [eval_deriv_omegaPoly, quad_sub_sq_add (natCastF 5000) (natCastF 2445) (natCastF 1195975) (powF x 2)]
      rw [← powF_4, ← natCastF_mul, ← natCastF_mul, ← natCastF_mul, ← natCastF_add]
      rw [← natCastF_mul, ← natCastF_add]
      have h_add_c : natCastF 12500 * powF x 4 - natCastF 12225 * powF x 2 + natCastF 1656 + natCastF 1931 =
          natCastF 12500 * powF x 4 - natCastF 12225 * powF x 2 + natCastF 3587 := by
        rw [add_assoc (natCastF 12500 * powF x 4 - natCastF 12225 * powF x 2), ← natCastF_add]
      rw [h_add_c, left_distrib, mul_sub]
      rw [← mul_assoc (natCastF 2000) (natCastF 12500), ← natCastF_mul]
      rw [← mul_assoc (natCastF 2000) (natCastF 12225), ← natCastF_mul]
      rw [← natCastF_mul]
    have hnonneg : (0 : F) ≤
        (natCastF 5000 * powF x 2 - natCastF 2445) * (natCastF 5000 * powF x 2 - natCastF 2445) +
          natCastF 1195975 :=
      add_nonneg (sq_nonneg _) (natCastF_nonneg 1195975)
    rw [← h_id] at hnonneg
    have h2000 : (0 : F) < natCastF 2000 := natCastF_pos (by decide)
    have hdiv := div_nonneg hnonneg h2000
    rwa [mul_comm (natCastF 2000), mul_div_cancel_right (Ne.symm (ne_of_lt h2000))] at hdiv
  · apply sub_nonneg.mp
    have h_id : natCastF 1931 - eval (deriv omegaPoly) 4 x =
        (1 - powF x 2) * (natCastF 12500 * powF x 2 + natCastF 275) := by
      rw [eval_deriv_omegaPoly]
      have hq := quad_mul_expand (-1 : F) 1 (natCastF 12500) (natCastF 275) (powF x 2)
      rw [neg_one_mul, neg_one_mul, one_mul, one_mul, add_comm (-powF x 2) 1, ← sub_eq_add_neg] at hq
      rw [hq, ← powF_4, neg_mul]
      have h_coeff : -(natCastF (F := F) 275) + natCastF 12500 = natCastF 12225 := by
        have h1 : natCastF (F := F) 12500 = natCastF 12225 + natCastF 275 := by
          rw [← natCastF_add]
        rw [h1, add_comm (natCastF 12225) (natCastF 275), ← add_assoc, neg_add_cancel, zero_add]
      have h_coeff' : (-1 : F) * natCastF 275 + natCastF 12500 = natCastF 12225 := by
        rw [neg_one_mul]; exact h_coeff
      rw [h_coeff']
      have h_1931 : natCastF (F := F) 1931 = natCastF 1656 + natCastF 275 := by
        rw [← natCastF_add]
      rw [h_1931, sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_add, neg_neg]
      rw [add_assoc (natCastF 1656) (natCastF 275)]
      rw [add_comm (-(natCastF 12500 * powF x 4) + natCastF 12225 * powF x 2) (-(natCastF 1656))]
      rw [← add_assoc (natCastF 275) (-(natCastF 1656))]
      rw [add_comm (natCastF 275) (-(natCastF 1656))]
      rw [← add_assoc (natCastF (F := F) 1656) (-(natCastF 1656) + natCastF 275)]
      rw [← add_assoc (natCastF (F := F) 1656) (-(natCastF 1656)) (natCastF 275), add_neg_cancel, zero_add]
      rw [add_comm (natCastF (F := F) 275) (-(natCastF 12500 * powF x 4) + natCastF 12225 * powF x 2)]
    rw [h_id]
    exact mul_nonneg (sub_nonneg.mpr hx2) (add_nonneg (mul_nonneg (natCastF_nonneg 12500) (by rw [powF_2]; exact sq_nonneg x)) (natCastF_nonneg 275))

theorem omegaPoly_deriv_at_one : eval (deriv omegaPoly) 4 (1 : F) = natCastF 1931 := by
  rw [eval_deriv_omegaPoly]
  have hp2 : powF (1 : F) 2 = 1 := by rw [powF_2, one_mul]
  have hp4 : powF (1 : F) 4 = 1 := by rw [powF_4, hp2, one_mul]
  rw [hp4, hp2, mul_one, mul_one, natCastF_sub (by decide), ← natCastF_add]

theorem eval_deriv_muPoly (x : F) :
    eval (deriv muPoly) 4 x = natCastF 8000 * powF x 3 - natCastF 6430 * x := by
  unfold eval deriv muPoly
  simp only [sumRange, zero_add, powF_one, mul_zero, zero_mul, add_zero, zero_add, mul_neg]
  rw [← natCastF_mul, ← natCastF_mul]
  have e1 : 2 * 3215 = 6430 := rfl
  have e2 : 4 * 2000 = 8000 := rfl
  rw [e1, e2, neg_mul, add_comm (-(natCastF 6430 * x)) (natCastF 8000 * powF x 3), ← sub_eq_add_neg]

theorem muPoly_deriv_at_half :
    eval (deriv (muPoly (F := F))) 4 (1 / natCastF 2) = -(natCastF 2215) := by
  rw [eval_deriv_muPoly]
  have h2_ne : natCastF (F := F) 2 ≠ 0 := Ne.symm (ne_of_lt (natCastF_pos (by decide)))
  have h8_ne : natCastF (F := F) 8 ≠ 0 := Ne.symm (ne_of_lt (natCastF_pos (by decide)))
  have hp3 : powF (1 / natCastF (F := F) 2) 3 = 1 / natCastF 8 := by
    have h8_eq : natCastF (F := F) 8 = natCastF 2 * (natCastF 2 * natCastF 2) := by
      rw [← natCastF_mul, ← natCastF_mul]
    have hmul : powF (1 / natCastF (F := F) 2) 3 * natCastF 8 = 1 := by
      rw [h8_eq, powF_3, powF_2]
      have hc : ((1 : F) / natCastF 2) * natCastF 2 = 1 := div_mul_cancel h2_ne
      rw [mul_assoc (((1 : F) / natCastF 2) * (1 / natCastF 2)) (1 / natCastF 2) (natCastF 2 * (natCastF 2 * natCastF 2))]
      rw [← mul_assoc ((1 : F) / natCastF 2) (natCastF 2) (natCastF 2 * natCastF 2), hc, one_mul]
      rw [mul_assoc ((1 : F) / natCastF 2) (1 / natCastF 2) (natCastF 2 * natCastF 2)]
      rw [← mul_assoc ((1 : F) / natCastF 2) (natCastF 2) (natCastF 2), hc, one_mul, hc]
    have h := congrArg (· / natCastF 8) hmul
    rwa [mul_div_cancel_right h8_ne] at h
  rw [hp3]
  have ht1 : natCastF (F := F) 8000 * (1 / natCastF 8) = natCastF 1000 := by
    have h8000 : natCastF (F := F) 8000 = natCastF 1000 * natCastF 8 := by
      rw [← natCastF_mul]
    rw [h8000, mul_assoc, mul_div_cancel h8_ne, mul_one]
  have ht2 : natCastF (F := F) 6430 * (1 / natCastF 2) = natCastF 3215 := by
    have h6430 : natCastF (F := F) 6430 = natCastF 3215 * natCastF 2 := by
      rw [← natCastF_mul]
    rw [h6430, mul_assoc, mul_div_cancel h2_ne, mul_one]
  rw [ht1, ht2]
  have h3215 : natCastF (F := F) 3215 = natCastF 1000 + natCastF 2215 := by
    rw [← natCastF_add]
  rw [h3215, sub_eq_add_neg, neg_add, ← add_assoc, add_neg_cancel, zero_add]

theorem nikolov_markov_majorant_counterexample :
    ∃ (μ : F → F) (p : Nat → F) (x₀ : F),
      (∀ x : F, 0 < μ x) ∧
      degLe p 5 ∧
      (∀ x : F, -1 ≤ x → x ≤ 1 → absF (eval p 5 x) ≤ μ x) ∧
      IsSnakeAlt μ 5 (omegaPoly (F := F)) 1 ∧
      (∀ (ω : Nat → F) (ε : F), IsSnakeAlt μ 5 ω ε →
        (∀ x : F, -1 ≤ x → x ≤ 1 → absF (eval (deriv ω) 4 x) ≤ natCastF 1931) ∧
        absF (eval (deriv ω) 4 1) = natCastF 1931) ∧
      (-1 ≤ x₀ ∧ x₀ ≤ 1) ∧
      natCastF 1931 < absF (eval (deriv p) 4 x₀) := by
  refine ⟨muFn, muPoly, 1 / natCastF 2, muFn_pos, degLe_muPoly, ?_, omegaPoly_isSnake, ?_, ?_, ?_⟩
  · intro x _ _
    rw [eval_muPoly, absF_of_nonneg (le_of_lt (muFn_pos x))]
    exact le_refl (muFn x)
  · intro ω ε hω
    rcases snake_unique muFn 5 (omegaPoly (F := F)) ω omegaPoly_isSnake hω with ⟨δ, hδ, hcoeff⟩
    have hderiv_eq : ∀ x : F, eval (deriv ω) 4 x = δ * eval (deriv omegaPoly) 4 x := by
      intro x
      have hdc : deriv ω = polySmul δ (deriv omegaPoly) := by
        funext k
        simp only [deriv, polySmul, hcoeff (k + 1)]
        rw [← mul_assoc (natCastF (k + 1)) δ _, mul_comm (natCastF (k + 1)) δ, mul_assoc]
      rw [hdc, eval_smul]
    have hδabs : absF δ = 1 := by
      rcases hδ with rfl | rfl
      · exact absF_of_nonneg (le_of_lt zero_lt_one)
      · rw [absF_neg]; exact absF_of_nonneg (le_of_lt zero_lt_one)
    refine ⟨?_, ?_⟩
    · intro x hxm hx1
      rw [hderiv_eq x, absF_mul, hδabs, one_mul]
      exact omegaPoly_deriv_bound x hxm hx1
    · rw [hderiv_eq 1, absF_mul, hδabs, one_mul, omegaPoly_deriv_at_one]
      exact absF_of_nonneg (natCastF_nonneg 1931)
  · have h2pos : (0 : F) < natCastF 2 := natCastF_pos (by decide)
    have h0_half : (0 : F) ≤ 1 / natCastF 2 := div_nonneg (le_of_lt zero_lt_one) h2pos
    have h_half_1 : (1 : F) / natCastF 2 ≤ 1 := by
      apply sub_nonneg.mp
      have h2_ne : natCastF (F := F) 2 ≠ 0 := Ne.symm (ne_of_lt h2pos)
      have h1 : (1 : F) - 1 / natCastF 2 = 1 / natCastF 2 := by
        have h2d : (1 : F) = natCastF 2 / natCastF 2 := (div_self h2_ne).symm
        conv => lhs; lhs; rw [h2d]
        rw [div_eq_mul_inv, div_eq_mul_inv, ← sub_mul, ← natCastF_one (F := F), natCastF_sub (a := 2) (b := 1) (by decide)]
      rw [h1]
      exact h0_half
    exact ⟨le_trans (neg_nonpos.mpr (le_of_lt zero_lt_one)) h0_half, h_half_1⟩
  · rw [muPoly_deriv_at_half, absF_neg, absF_of_nonneg (natCastF_nonneg 2215)]
    exact natCastF_lt (by decide)

theorem nikolov_counterexample_rat :
    ∃ (μ : Rat → Rat) (p : Nat → Rat) (x₀ : Rat),
      (∀ x : Rat, 0 < μ x) ∧
      degLe p 5 ∧
      (∀ x : Rat, -1 ≤ x → x ≤ 1 → absF (eval p 5 x) ≤ μ x) ∧
      IsSnakeAlt μ 5 (omegaPoly (F := Rat)) 1 ∧
      (∀ (ω : Nat → Rat) (ε : Rat), IsSnakeAlt μ 5 ω ε →
        (∀ x : Rat, -1 ≤ x → x ≤ 1 → absF (eval (deriv ω) 4 x) ≤ natCastF 1931) ∧
        absF (eval (deriv ω) 4 1) = natCastF 1931) ∧
      (-1 ≤ x₀ ∧ x₀ ≤ 1) ∧
      natCastF 1931 < absF (eval (deriv p) 4 x₀) :=
  nikolov_markov_majorant_counterexample

end Counterexample

end OField

#print axioms OField.poly_diff_quotient_bound
#print axioms OField.snake_unique
#print axioms OField.nikolov_markov_majorant_counterexample
#print axioms OField.nikolov_counterexample_rat

