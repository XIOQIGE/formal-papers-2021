module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tuomas Hakoniemi, "Monomial-size vs.
   Bit-complexity in Sums-of-Squares and Polynomial Calculus", arXiv:2105.07525,
   https://arxiv.org/abs/2105.07525. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_07525.Defs
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Auxiliary SOS Degree Lemmas for the Size-Degree Trade-off

This module develops the degree-tracked literal-augmented SOS proof calculus `LSOSProof`, the
degree-preserving ideal membership lemma modulo `I_n + ⟨L⟩` (`deg_preserving_ideal_mem`), and the
even-degree Cauchy–Schwarz combination lemma (`lsos_combine`) used to prove Theorem 1
(`size-degree`) in `Papers.arxiv_2105_07525.SizeDegree`.

## Main definitions

* `Papers.arxiv_2105_07525.LSOSProof`: SOS proof of `p ≥ 0` from `Q` and literal-zero axioms `L`
  in degree at most `d`.
* `Papers.arxiv_2105_07525.LitConsistent`: consistency of a finite set of twin-variable literals.
* `Papers.arxiv_2105_07525.IsBoolAssignFor`: Boolean assignment satisfying `L`.

## Main results

* `Papers.arxiv_2105_07525.deg_preserving_ideal_mem`: degree-preserving membership in
  `I_n + ⟨L⟩` for polynomials vanishing on all Boolean assignments satisfying `L`.
* `Papers.arxiv_2105_07525.lsos_combine`: even-degree Cauchy–Schwarz combination of literal
  branches `L ∪ {ℓ}` (degree `2e - 2`) and `L ∪ {litFlip ℓ}` (degree `2e`).
* `Papers.arxiv_2105_07525.totalDegree_mul_eq_add` and
  `Papers.arxiv_2105_07525.totalDegree_mul_X_eq_add_one`: exact total-degree identities for
  nonzero real multivariate polynomial products.
-/

public section

namespace Papers.arxiv_2105_07525

open MvPolynomial Cslib.Logic.PL

/-- Flip the polarity of a twin-variable literal. -/
def litFlip {ι : Type*} (ℓ : Literal ι) : Literal ι := (ℓ.1, !ℓ.2)

theorem litFlip_true {ι : Type*} (i : ι) : litFlip (i, true) = (i, false) := by rfl

theorem litFlip_false {ι : Type*} (i : ι) : litFlip (i, false) = (i, true) := by rfl

theorem litFlip_flip {ι : Type*} (ℓ : Literal ι) : litFlip (litFlip ℓ) = ℓ := by
  cases ℓ with | mk i b => cases b <;> rfl

theorem litFlip_ne_self {ι : Type*} (ℓ : Literal ι) : litFlip ℓ ≠ ℓ := by
  cases ℓ with | mk i b => cases b <;> simp [litFlip]

/-- A set of twin-variable literals is consistent if it never contains both `x_i` and
`\bar{x}_i`. -/
def LitConsistent {ι : Type*} (L : Finset (Literal ι)) : Prop :=
  ∀ ℓ ∈ L, litFlip ℓ ∉ L

theorem litConsistent_iff {ι : Type*} {L : Finset (Literal ι)} :
    LitConsistent L ↔ ∀ ℓ ∈ L, litFlip ℓ ∉ L := by rfl

theorem litConsistent_empty {ι : Type*} : LitConsistent (∅ : Finset (Literal ι)) := by
  intro _ h; exact (Finset.notMem_empty _ h).elim

/-- A Boolean assignment `α : Literal ι → ℝ` satisfies `L` when `α (i, true) ∈ {0, 1}`,
`α (i, false) = 1 - α (i, true)`, and `α ℓ = 0` for all `ℓ ∈ L`. -/
def IsBoolAssignFor {ι : Type*} (L : Finset (Literal ι)) (α : Literal ι → ℝ) : Prop :=
  (∀ i : ι, (α (i, true) = 0 ∨ α (i, true) = 1) ∧ α (i, false) = 1 - α (i, true)) ∧
  (∀ ℓ ∈ L, α ℓ = 0)

theorem isBoolAssignFor_iff {ι : Type*} {L : Finset (Literal ι)} {α : Literal ι → ℝ} :
    IsBoolAssignFor L α ↔
      (∀ i : ι, (α (i, true) = 0 ∨ α (i, true) = 1) ∧ α (i, false) = 1 - α (i, true)) ∧
      (∀ ℓ ∈ L, α ℓ = 0) := by rfl

/-- An SOS proof of `p ≥ 0` from `Q` and literal-zero axioms `L` in degree at most `d`. -/
structure LSOSProof {ι : Type*} [Fintype ι]
    (Q : Finset (MvPolynomial (Literal ι) ℝ)) (L : Finset (Literal ι))
    (p : MvPolynomial (Literal ι) ℝ) (d : ℕ) where
  /-- Polynomials whose squares appear in the proof. -/
  squares : List (MvPolynomial (Literal ι) ℝ)
  /-- Multipliers for non-logical constraints `q ∈ Q`. -/
  lifts : MvPolynomial (Literal ι) ℝ → MvPolynomial (Literal ι) ℝ
  /-- Multipliers for literal-zero assumptions `ℓ ∈ L`. -/
  litLifts : Literal ι → MvPolynomial (Literal ι) ℝ
  /-- Multipliers for `x_i^2 - x_i`. -/
  boolLifts : ι → MvPolynomial (Literal ι) ℝ
  /-- Multipliers for `x_i + \bar{x}_i - 1`. -/
  compLifts : ι → MvPolynomial (Literal ι) ℝ
  /-- Polynomial identity certifying `p ≥ 0`. -/
  eq : p = (squares.map (· ^ 2)).sum + ∑ q ∈ Q, lifts q * q + ∑ ℓ ∈ L, litLifts ℓ * X ℓ +
    ∑ i : ι, (boolLifts i * posBoolAxiom i + compLifts i * twinCompAxiom i)
  /-- Degree bound on squared polynomials. -/
  deg_sq : ∀ r ∈ squares, (r ^ 2).totalDegree ≤ d
  /-- Degree bound on constraint terms. -/
  deg_lifts : ∀ q ∈ Q, (lifts q * q).totalDegree ≤ d
  /-- Degree bound on literal terms. -/
  deg_lits : ∀ ℓ ∈ L, (litLifts ℓ * X ℓ).totalDegree ≤ d
  /-- Degree bound on Boolean-axiom terms. -/
  deg_bool : ∀ i : ι, (boolLifts i * posBoolAxiom i).totalDegree ≤ d
  /-- Degree bound on twin-complementarity terms. -/
  deg_comp : ∀ i : ι, (compLifts i * twinCompAxiom i).totalDegree ≤ d

/-! ### Basic Degree Helpers -/

theorem totalDegree_monomial_le_degree {σ : Type*} (m : Monomial σ) (c : ℝ) :
    (monomial m c).totalDegree ≤ m.degree :=
  (totalDegree_monomial_le m c).trans_eq (Finsupp.degree_apply m).symm

theorem degree_le_totalDegree_of_mem_support {σ : Type*} {p : MvPolynomial σ ℝ}
    {m : Monomial σ} (hm : m ∈ p.support) : m.degree ≤ p.totalDegree :=
  (Finsupp.degree_apply m).trans_le
    (Finset.le_sup (f := fun s : Monomial σ => s.sum fun _ e => e) hm)

theorem totalDegree_sum_le {α σ : Type*} (s : Finset α) (f : α → MvPolynomial σ ℝ) {D : ℕ}
    (hf : ∀ a ∈ s, (f a).totalDegree ≤ D) : (∑ a ∈ s, f a).totalDegree ≤ D := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact (totalDegree_add _ _).trans
      (max_le (hf a (Finset.mem_insert_self a t))
        (ih fun b hb => hf b (Finset.mem_insert_of_mem hb)))

theorem mem_support_sub {σ : Type*} {p q : MvPolynomial σ ℝ} {m : Monomial σ}
    (hm : m ∈ (p - q).support) : m ∈ p.support ∨ m ∈ q.support := by
  by_contra h
  push Not at h
  have hp : p.coeff m = 0 := MvPolynomial.notMem_support_iff.1 h.1
  have hq : q.coeff m = 0 := MvPolynomial.notMem_support_iff.1 h.2
  exact (MvPolynomial.mem_support_iff.1 hm) (by rw [MvPolynomial.coeff_sub, hp, hq, sub_zero])

theorem totalDegree_mul_eq_add {σ : Type*} {p q : MvPolynomial σ ℝ}
    (hp : p ≠ 0) (hq : q ≠ 0) :
    (p * q).totalDegree = p.totalDegree + q.totalDegree :=
  MvPolynomial.totalDegree_mul_of_isDomain hp hq

theorem totalDegree_sq_eq_two_mul {σ : Type*} (p : MvPolynomial σ ℝ) :
    (p ^ 2).totalDegree = 2 * p.totalDegree := by
  by_cases hp : p = 0
  · simp [hp]
  · rw [sq, totalDegree_mul_eq_add hp hp, two_mul]

theorem totalDegree_mul_X_eq_add_one {σ : Type*} {p : MvPolynomial σ ℝ} (v : σ)
    (hp : p ≠ 0) :
    (p * X v).totalDegree = p.totalDegree + 1 := by
  rw [totalDegree_mul_eq_add hp (MvPolynomial.X_ne_zero v), totalDegree_X]

private theorem totalDegree_posBoolAxiom_le {ι : Type*} (i : ι) :
    (posBoolAxiom i : MvPolynomial (Literal ι) ℝ).totalDegree ≤ 2 := by
  rw [posBoolAxiom, Algebraic.boolAxiom, sq]
  exact (totalDegree_sub _ _).trans
    (max_le ((totalDegree_mul _ _).trans (Nat.add_le_add (totalDegree_X_le_one _)
      (totalDegree_X_le_one _))) ((totalDegree_X_le_one _).trans (by omega)))

private theorem totalDegree_twinCompAxiom_le {ι : Type*} (i : ι) :
    (twinCompAxiom i : MvPolynomial (Literal ι) ℝ).totalDegree ≤ 1 := by
  rw [twinCompAxiom, PCR.complementAxiom]
  exact (totalDegree_sub _ _).trans
    (max_le ((totalDegree_add _ _).trans (max_le (totalDegree_X_le_one _)
      (totalDegree_X_le_one _))) (by simp))

/-! ### `LSOSProof` Combinators -/

section LSOSCombinators

variable {ι : Type*} [Fintype ι]

/-- Zero proof in `LSOSProof`. -/
noncomputable def lsosZero (Q : Finset (MvPolynomial (Literal ι) ℝ)) (L : Finset (Literal ι))
    (d : ℕ) : LSOSProof Q L 0 d where
  squares := []
  lifts := fun _ => 0
  litLifts := fun _ => 0
  boolLifts := fun _ => 0
  compLifts := fun _ => 0
  eq := by simp
  deg_sq := by simp
  deg_lifts := by simp
  deg_lits := by simp
  deg_bool := by simp
  deg_comp := by simp

/-- Monotonicity of `LSOSProof` in `Q`, `L`, and degree `d`. -/
noncomputable def lsosMono {Q Q' : Finset (MvPolynomial (Literal ι) ℝ)} {L L' : Finset (Literal ι)}
    {p : MvPolynomial (Literal ι) ℝ} {d d' : ℕ}
    (hQ : Q ⊆ Q') (hL : L ⊆ L') (hd : d ≤ d') (π : LSOSProof Q L p d) :
    LSOSProof Q' L' p d' := by
  classical
  exact
    { squares := π.squares
      lifts := fun q => if q ∈ Q then π.lifts q else 0
      litLifts := fun ℓ => if ℓ ∈ L then π.litLifts ℓ else 0
      boolLifts := π.boolLifts
      compLifts := π.compLifts
      eq := by
        have heq := π.eq
        have h1 : ∑ q ∈ Q', (if q ∈ Q then π.lifts q else 0) * q = ∑ q ∈ Q, π.lifts q * q := by
          calc ∑ q ∈ Q', (if q ∈ Q then π.lifts q else 0) * q
              = ∑ q ∈ Q', if q ∈ Q then π.lifts q * q else 0 :=
                Finset.sum_congr rfl fun _ _ => by split_ifs <;> simp
            _ = ∑ q ∈ Q, π.lifts q * q := by
                rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hQ]
        have h2 : ∑ ℓ ∈ L', (if ℓ ∈ L then π.litLifts ℓ else 0) * X ℓ =
            ∑ ℓ ∈ L, π.litLifts ℓ * X ℓ := by
          calc ∑ ℓ ∈ L', (if ℓ ∈ L then π.litLifts ℓ else 0) * X ℓ
              = ∑ ℓ ∈ L', if ℓ ∈ L then π.litLifts ℓ * X ℓ else 0 :=
                Finset.sum_congr rfl fun _ _ => by split_ifs <;> simp
            _ = ∑ ℓ ∈ L, π.litLifts ℓ * X ℓ := by
                rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hL]
        rw [h1, h2]
        exact heq
      deg_sq := fun r hr => (π.deg_sq r hr).trans hd
      deg_lifts := fun q _ => by
        split_ifs with hq
        · exact (π.deg_lifts q hq).trans hd
        · simp
      deg_lits := fun ℓ _ => by
        split_ifs with hℓ
        · exact (π.deg_lits ℓ hℓ).trans hd
        · simp
      deg_bool := fun i => (π.deg_bool i).trans hd
      deg_comp := fun i => (π.deg_comp i).trans hd }

/-- Addition of two `LSOSProof`s. -/
noncomputable def lsosAdd {Q : Finset (MvPolynomial (Literal ι) ℝ)} {L : Finset (Literal ι)}
    {p₁ p₂ : MvPolynomial (Literal ι) ℝ} {d : ℕ}
    (π₁ : LSOSProof Q L p₁ d) (π₂ : LSOSProof Q L p₂ d) :
    LSOSProof Q L (p₁ + p₂) d where
  squares := π₁.squares ++ π₂.squares
  lifts := fun q => π₁.lifts q + π₂.lifts q
  litLifts := fun ℓ => π₁.litLifts ℓ + π₂.litLifts ℓ
  boolLifts := fun i => π₁.boolLifts i + π₂.boolLifts i
  compLifts := fun i => π₁.compLifts i + π₂.compLifts i
  eq := by
    have h1 := π₁.eq
    have h2 := π₂.eq
    rw [List.map_append, List.sum_append]
    have hQ : ∑ q ∈ Q, (π₁.lifts q + π₂.lifts q) * q =
        ∑ q ∈ Q, π₁.lifts q * q + ∑ q ∈ Q, π₂.lifts q * q := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => add_mul _ _ _
    have hL : ∑ ℓ ∈ L, (π₁.litLifts ℓ + π₂.litLifts ℓ) * X ℓ =
        ∑ ℓ ∈ L, π₁.litLifts ℓ * X ℓ + ∑ ℓ ∈ L, π₂.litLifts ℓ * X ℓ := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => add_mul _ _ _
    have hI : ∑ i : ι, ((π₁.boolLifts i + π₂.boolLifts i) * posBoolAxiom i +
        (π₁.compLifts i + π₂.compLifts i) * twinCompAxiom i) =
        ∑ i : ι, (π₁.boolLifts i * posBoolAxiom i + π₁.compLifts i * twinCompAxiom i) +
        ∑ i : ι, (π₂.boolLifts i * posBoolAxiom i + π₂.compLifts i * twinCompAxiom i) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hQ, hL, hI]
    linear_combination h1 + h2
  deg_sq := fun r hr => (List.mem_append.1 hr).elim (π₁.deg_sq r) (π₂.deg_sq r)
  deg_lifts := fun q hq => by
    rw [add_mul]; exact (totalDegree_add _ _).trans (max_le (π₁.deg_lifts q hq) (π₂.deg_lifts q hq))
  deg_lits := fun ℓ hℓ => by
    rw [add_mul]; exact (totalDegree_add _ _).trans (max_le (π₁.deg_lits ℓ hℓ) (π₂.deg_lits ℓ hℓ))
  deg_bool := fun i => by
    rw [add_mul]; exact (totalDegree_add _ _).trans (max_le (π₁.deg_bool i) (π₂.deg_bool i))
  deg_comp := fun i => by
    rw [add_mul]; exact (totalDegree_add _ _).trans (max_le (π₁.deg_comp i) (π₂.deg_comp i))

private noncomputable def lsosSmul {Q : Finset (MvPolynomial (Literal ι) ℝ)}
    {L : Finset (Literal ι)} {p : MvPolynomial (Literal ι) ℝ} {d : ℕ}
    {c : ℝ} (hc : 0 ≤ c) (π : LSOSProof Q L p d) :
    LSOSProof Q L (C c * p) d where
  squares := π.squares.map fun r => C (Real.sqrt c) * r
  lifts := fun q => C c * π.lifts q
  litLifts := fun ℓ => C c * π.litLifts ℓ
  boolLifts := fun i => C c * π.boolLifts i
  compLifts := fun i => C c * π.compLifts i
  eq := by
    have hpi := π.eq
    have hs : Real.sqrt c ^ 2 = c := Real.sq_sqrt hc
    have hsq : ((π.squares.map fun r => C (Real.sqrt c) * r).map (· ^ 2)).sum =
        C c * (π.squares.map (· ^ 2)).sum := by
      induction π.squares with
      | nil => simp
      | cons r rs ihr =>
        simp only [List.map_cons, List.sum_cons, mul_pow, ← map_pow, hs, ihr, mul_add]
    have hQ : ∑ q ∈ Q, C c * π.lifts q * q = C c * ∑ q ∈ Q, π.lifts q * q := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    have hL : ∑ ℓ ∈ L, C c * π.litLifts ℓ * X ℓ = C c * ∑ ℓ ∈ L, π.litLifts ℓ * X ℓ := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    have hI : ∑ i : ι, (C c * π.boolLifts i * posBoolAxiom i +
        C c * π.compLifts i * twinCompAxiom i) =
        C c * ∑ i : ι, (π.boolLifts i * posBoolAxiom i + π.compLifts i * twinCompAxiom i) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hsq, hQ, hL, hI]
    linear_combination C c * hpi
  deg_sq := fun r hr => by
    obtain ⟨r₀, hr₀, rfl⟩ := List.mem_map.1 hr
    rw [mul_pow, ← map_pow]
    exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add]; exact π.deg_sq r₀ hr₀)
  deg_lifts := fun q hq => by
    rw [mul_assoc]
    exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add]; exact π.deg_lifts q hq)
  deg_lits := fun ℓ hℓ => by
    rw [mul_assoc]
    exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add]; exact π.deg_lits ℓ hℓ)
  deg_bool := fun i => by
    rw [mul_assoc]
    exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add]; exact π.deg_bool i)
  deg_comp := fun i => by
    rw [mul_assoc]
    exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add]; exact π.deg_comp i)

private noncomputable def lsosSq {Q : Finset (MvPolynomial (Literal ι) ℝ)}
    {L : Finset (Literal ι)} {r : MvPolynomial (Literal ι) ℝ} {d : ℕ}
    (hr : (r ^ 2).totalDegree ≤ d) : LSOSProof Q L (r ^ 2) d where
  squares := [r]
  lifts := fun _ => 0
  litLifts := fun _ => 0
  boolLifts := fun _ => 0
  compLifts := fun _ => 0
  eq := by simp
  deg_sq := fun r' hr' => (List.mem_singleton.1 hr') ▸ hr
  deg_lifts := by simp
  deg_lits := by simp
  deg_bool := by simp
  deg_comp := by simp

private noncomputable def lsosSingleBool {Q : Finset (MvPolynomial (Literal ι) ℝ)}
    {L : Finset (Literal ι)} (i : ι) (u : MvPolynomial (Literal ι) ℝ) {d : ℕ}
    (hu : (u * posBoolAxiom i).totalDegree ≤ d) :
    LSOSProof Q L (u * posBoolAxiom i) d := by
  classical
  exact
    { squares := []
      lifts := fun _ => 0
      litLifts := fun _ => 0
      boolLifts := fun j => if j = i then u else 0
      compLifts := fun _ => 0
      eq := by
        simp only [List.map_nil, List.sum_nil, zero_mul, Finset.sum_const_zero, add_zero, zero_add]
        rw [Finset.sum_eq_single i]
        · simp
        · intro b _ hb; simp [hb]
        · intro h; exact (h (Finset.mem_univ _)).elim
      deg_sq := by simp
      deg_lifts := by simp
      deg_lits := by simp
      deg_bool := fun j => by split_ifs with h <;> simp [h, hu]
      deg_comp := by simp }

private noncomputable def lsosSingleComp {Q : Finset (MvPolynomial (Literal ι) ℝ)}
    {L : Finset (Literal ι)} (i : ι) (v : MvPolynomial (Literal ι) ℝ) {d : ℕ}
    (hv : (v * twinCompAxiom i).totalDegree ≤ d) :
    LSOSProof Q L (v * twinCompAxiom i) d := by
  classical
  exact
    { squares := []
      lifts := fun _ => 0
      litLifts := fun _ => 0
      boolLifts := fun _ => 0
      compLifts := fun j => if j = i then v else 0
      eq := by
        simp only [List.map_nil, List.sum_nil, zero_mul, Finset.sum_const_zero, add_zero, zero_add]
        rw [Finset.sum_eq_single i]
        · simp
        · intro b _ hb; simp [hb]
        · intro h; exact (h (Finset.mem_univ _)).elim
      deg_sq := by simp
      deg_lifts := by simp
      deg_lits := by simp
      deg_bool := by simp
      deg_comp := fun j => by split_ifs with h <;> simp [h, hv] }

private noncomputable def lsosSingleLit {Q : Finset (MvPolynomial (Literal ι) ℝ)}
    {L : Finset (Literal ι)} {ℓ : Literal ι} (hℓ : ℓ ∈ L) (w : MvPolynomial (Literal ι) ℝ)
    {d : ℕ} (hw : (w * X ℓ).totalDegree ≤ d) :
    LSOSProof Q L (w * X ℓ) d := by
  classical
  exact
    { squares := []
      lifts := fun _ => 0
      litLifts := fun ℓ' => if ℓ' = ℓ then w else 0
      boolLifts := fun _ => 0
      compLifts := fun _ => 0
      eq := by
        simp only [List.map_nil, List.sum_nil, zero_mul, Finset.sum_const_zero, add_zero, zero_add]
        rw [Finset.sum_eq_single ℓ]
        · simp
        · intro b _ hb; simp [hb]
        · intro h; exact (h hℓ).elim
      deg_sq := by simp
      deg_lifts := by simp
      deg_lits := fun ℓ' _ => by split_ifs with h <;> simp [h, hw]
      deg_bool := by simp
      deg_comp := by simp }

private noncomputable def lsosMulLitBool {Q : Finset (MvPolynomial (Literal ι) ℝ)}
    {L : Finset (Literal ι)} (ℓ : Literal ι) (u : MvPolynomial (Literal ι) ℝ) {d : ℕ}
    (hd : u.totalDegree + 2 ≤ d) : LSOSProof Q L (u * (X ℓ ^ 2 - X ℓ)) d := by
  rcases ℓ with ⟨i, b⟩
  cases b with
  | true =>
    have heq : u * (X (i, true) ^ 2 - X (i, true)) = u * posBoolAxiom i := by
      simp [posBoolAxiom_eq]
    rw [heq]
    exact lsosSingleBool i u ((totalDegree_mul _ _).trans
      ((Nat.add_le_add le_rfl (totalDegree_posBoolAxiom_le i)).trans hd))
  | false =>
    have heq : u * (X (i, false) ^ 2 - X (i, false)) =
        u * posBoolAxiom i + (u * (X (i, false) - X (i, true))) * twinCompAxiom i := by
      simp only [posBoolAxiom_eq, twinCompAxiom_eq]
      ring
    rw [heq]
    refine lsosAdd (lsosSingleBool i u ?_) (lsosSingleComp i _ ?_)
    · exact (totalDegree_mul _ _).trans
        ((Nat.add_le_add le_rfl (totalDegree_posBoolAxiom_le i)).trans hd)
    · have hdiff : (X (i, false) - X (i, true) : MvPolynomial (Literal ι) ℝ).totalDegree ≤ 1 :=
        (totalDegree_sub _ _).trans (max_le (totalDegree_X_le_one _) (totalDegree_X_le_one _))
      have hmul : (u * (X (i, false) - X (i, true))).totalDegree ≤ u.totalDegree + 1 :=
        (totalDegree_mul _ _).trans (Nat.add_le_add le_rfl hdiff)
      exact (totalDegree_mul _ _).trans
        ((Nat.add_le_add hmul (totalDegree_twinCompAxiom_le i)).trans (by omega))

private noncomputable def lsosMulLitProdFlip {Q : Finset (MvPolynomial (Literal ι) ℝ)}
    {L : Finset (Literal ι)} (ℓ : Literal ι) (u : MvPolynomial (Literal ι) ℝ) {d : ℕ}
    (hd : u.totalDegree + 2 ≤ d) : LSOSProof Q L (u * (X ℓ * X (litFlip ℓ))) d := by
  rcases ℓ with ⟨i, b⟩
  have heq : u * (X (i, b) * X (litFlip (i, b))) =
      (-u) * posBoolAxiom i + (u * X (i, true)) * twinCompAxiom i := by
    cases b <;> simp only [litFlip, Bool.not_true, Bool.not_false, posBoolAxiom_eq,
      twinCompAxiom_eq] <;> ring
  rw [heq]
  refine lsosAdd (lsosSingleBool i (-u) ?_) (lsosSingleComp i (u * X (i, true)) ?_)
  · exact (totalDegree_mul _ _).trans
      (by
        rw [totalDegree_neg]
        exact (Nat.add_le_add le_rfl (totalDegree_posBoolAxiom_le i)).trans hd)
  · have hmul : (u * X (i, true)).totalDegree ≤ u.totalDegree + 1 :=
      (totalDegree_mul _ _).trans (Nat.add_le_add le_rfl (totalDegree_X_le_one _))
    exact (totalDegree_mul _ _).trans
      ((Nat.add_le_add hmul (totalDegree_twinCompAxiom_le i)).trans (by omega))

private theorem lsosSum_exists {α : Type*} {Q : Finset (MvPolynomial (Literal ι) ℝ)}
    {L : Finset (Literal ι)} {d : ℕ} (s : Finset α) (f : α → MvPolynomial (Literal ι) ℝ)
    (hf : ∀ a ∈ s, Nonempty (LSOSProof Q L (f a) d)) :
    Nonempty (LSOSProof Q L (∑ a ∈ s, f a) d) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨lsosZero Q L d⟩
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    obtain ⟨π₁⟩ := hf a (Finset.mem_insert_self a t)
    obtain ⟨π₂⟩ := ih fun b hb => hf b (Finset.mem_insert_of_mem hb)
    exact ⟨lsosAdd π₁ π₂⟩

private theorem lsosSum_noSq_exists {α : Type*} {L : Finset (Literal ι)} {d : ℕ}
    (s : Finset α) (f : α → MvPolynomial (Literal ι) ℝ)
    (hf : ∀ a ∈ s, ∃ π : LSOSProof (∅ : Finset (MvPolynomial (Literal ι) ℝ)) L (f a) d,
      π.squares = []) :
    ∃ π : LSOSProof (∅ : Finset (MvPolynomial (Literal ι) ℝ)) L (∑ a ∈ s, f a) d,
      π.squares = [] := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨lsosZero ∅ L d, rfl⟩
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    obtain ⟨π₁, h1⟩ := hf a (Finset.mem_insert_self a t)
    obtain ⟨π₂, h2⟩ := ih fun b hb => hf b (Finset.mem_insert_of_mem hb)
    exact ⟨lsosAdd π₁ π₂, by simp [lsosAdd, h1, h2]⟩

private theorem lsosListSum_exists {Q : Finset (MvPolynomial (Literal ι) ℝ)}
    {L : Finset (Literal ι)} {d : ℕ} (l : List (MvPolynomial (Literal ι) ℝ))
    (hl : ∀ p ∈ l, Nonempty (LSOSProof Q L p d)) :
    Nonempty (LSOSProof Q L l.sum d) := by
  induction l with
  | nil => exact ⟨lsosZero Q L d⟩
  | cons p ps ih =>
    rw [List.sum_cons]
    obtain ⟨π₁⟩ := hl p (List.mem_cons_self ..)
    obtain ⟨π₂⟩ := ih fun q hq => hl q (List.mem_cons_of_mem _ hq)
    exact ⟨lsosAdd π₁ π₂⟩

/-! ### Step 1: Degree-Preserving Ideal Membership Modulo `I_n + ⟨L⟩` -/

private theorem lsos_eval_eq_zero_of_no_squares {L : Finset (Literal ι)}
    {p : MvPolynomial (Literal ι) ℝ} {d : ℕ}
    (π : LSOSProof (∅ : Finset (MvPolynomial (Literal ι) ℝ)) L p d)
    (hsq : π.squares = []) {α : Literal ι → ℝ} (hα : IsBoolAssignFor L α) :
    eval α p = 0 := by
  rw [π.eq, hsq]
  simp only [List.map_nil, List.sum_nil, Finset.sum_empty, add_zero, zero_add, map_add, map_sum,
    map_mul, eval_X]
  have h1 : ∑ ℓ ∈ L, eval α (π.litLifts ℓ) * α ℓ = 0 :=
    Finset.sum_eq_zero fun ℓ hℓ => by rw [hα.2 ℓ hℓ, mul_zero]
  have h2 : ∑ i : ι, (eval α (π.boolLifts i) * eval α (posBoolAxiom i) +
      eval α (π.compLifts i) * eval α (twinCompAxiom i)) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    have hb : eval α (posBoolAxiom i) = 0 := by
      simp only [posBoolAxiom_eq, map_sub, map_pow, eval_X]
      rcases (hα.1 i).1 with h | h <;> simp [h]
    have hc : eval α (twinCompAxiom i) = 0 := by
      simp only [twinCompAxiom_eq, map_sub, map_add, map_one, eval_X, (hα.1 i).2]
      ring
    rw [hb, hc, mul_zero, mul_zero, add_zero]
  rw [h1, h2, add_zero]

/-- Generic monomial-wise reduction driver: if every monomial with potential `≤ k + 1` can be
rewritten modulo `I_n + ⟨L⟩` (degree `≤ D`, no squares) to a polynomial preserving invariant `Inv`
and having potential `≤ k`, then any polynomial can be reduced to potential `0`. -/
private theorem monomial_reduction_driver {L : Finset (Literal ι)} {D : ℕ}
    (Inv : Monomial (Literal ι) → Prop) (pot : Monomial (Literal ι) → ℕ)
    (hstep : ∀ (k : ℕ) (m : Monomial (Literal ι)) (c : ℝ),
      m.degree ≤ D → Inv m → pot m ≤ k + 1 →
      ∃ q : MvPolynomial (Literal ι) ℝ,
        q.totalDegree ≤ D ∧
        (∀ n ∈ q.support, Inv n ∧ pot n ≤ k) ∧
        ∃ π : LSOSProof (∅ : Finset (MvPolynomial (Literal ι) ℝ)) L (monomial m c - q) D,
          π.squares = []) :
    ∀ (k : ℕ) (p : MvPolynomial (Literal ι) ℝ),
      p.totalDegree ≤ D →
      (∀ m ∈ p.support, Inv m ∧ pot m ≤ k) →
      ∃ p' : MvPolynomial (Literal ι) ℝ,
        p'.totalDegree ≤ D ∧
        (∀ m ∈ p'.support, Inv m ∧ pot m = 0) ∧
        ∃ π : LSOSProof (∅ : Finset (MvPolynomial (Literal ι) ℝ)) L (p - p') D,
          π.squares = [] := by
  intro k
  induction k with
  | zero =>
    intro p hp hinv
    refine ⟨p, hp, fun m hm => ⟨(hinv m hm).1, Nat.eq_zero_of_le_zero (hinv m hm).2⟩, ?_⟩
    rw [sub_self]
    exact ⟨lsosZero ∅ L D, rfl⟩
  | succ k ih =>
    intro p hp hinv
    have hmon : ∀ m ∈ p.support, ∃ q : MvPolynomial (Literal ι) ℝ,
        q.totalDegree ≤ D ∧ (∀ n ∈ q.support, Inv n ∧ pot n ≤ k) ∧
        ∃ π : LSOSProof (∅ : Finset (MvPolynomial (Literal ι) ℝ)) L
          (monomial m (p.coeff m) - q) D, π.squares = [] :=
      fun m hm => hstep k m (p.coeff m)
        ((degree_le_totalDegree_of_mem_support hm).trans hp) (hinv m hm).1 (hinv m hm).2
    choose q hq_deg hq_inv hq_pi using hmon
    let p_mid : MvPolynomial (Literal ι) ℝ := ∑ m ∈ p.support.attach, q m.1 m.2
    have hpmid_deg : p_mid.totalDegree ≤ D :=
      totalDegree_sum_le p.support.attach _ fun m _ => hq_deg m.1 m.2
    have hpmid_inv : ∀ n ∈ p_mid.support, Inv n ∧ pot n ≤ k := by
      classical
      intro n hn
      obtain ⟨m, _, hm⟩ := Finset.mem_biUnion.1 (MvPolynomial.support_sum hn)
      exact hq_inv m.1 m.2 n hm
    have hdiff_eq : p - p_mid =
        ∑ m ∈ p.support.attach, (monomial m.1 (p.coeff m.1) - q m.1 m.2) := by
      rw [Finset.sum_sub_distrib, Finset.sum_attach (f := fun m => monomial m (p.coeff m)),
        ← p.as_sum]
    obtain ⟨π_step, hsq_step⟩ :=
      lsosSum_noSq_exists p.support.attach _ fun m _ => hq_pi m.1 m.2
    obtain ⟨p', hp'_deg, hp'_inv, π_rest, hsq_rest⟩ := ih p_mid hpmid_deg hpmid_inv
    refine ⟨p', hp'_deg, hp'_inv, ?_⟩
    have hcomb : p - p' =
        (∑ m ∈ p.support.attach, (monomial m.1 (p.coeff m.1) - q m.1 m.2)) + (p_mid - p') := by
      rw [← hdiff_eq]; ring
    rw [hcomb]
    exact ⟨lsosAdd π_step π_rest, by simp [lsosAdd, hsq_step, hsq_rest]⟩

private theorem degree_eq_sum_pos_add_neg (m : Monomial (Literal ι)) :
    m.degree = (∑ i : ι, m (i, false)) + ∑ i : ι, m (i, true) := by
  rw [Finsupp.degree_apply,
    Finset.sum_subset (Finset.subset_univ m.support)
      (fun v _ hv => Finsupp.notMem_support_iff.1 hv),
    Fintype.sum_prod_type_right, Fintype.sum_bool, add_comm]

/-- **Step 1**: Any polynomial of degree `≤ D` vanishing on all Boolean assignments satisfying a
consistent literal set `L` lies in `I_n + ⟨L⟩` with a degree-`≤ D` representation. -/
theorem deg_preserving_ideal_mem {L : Finset (Literal ι)} (hL : LitConsistent L)
    {p : MvPolynomial (Literal ι) ℝ} {D : ℕ} (hp : p.totalDegree ≤ D)
    (hvan : ∀ α : Literal ι → ℝ, IsBoolAssignFor L α → eval α p = 0) :
    Nonempty (LSOSProof (∅ : Finset (MvPolynomial (Literal ι) ℝ)) L p D) := by
  classical
  -- Pass 1: eliminate negative literals `(i, false)`.
  obtain ⟨p₁, hp₁_deg, hp₁_inv, π₁, hsq₁⟩ :=
    monomial_reduction_driver (L := L) (D := D) (fun _ => True)
      (fun m => ∑ i : ι, m (i, false))
      (fun k m c hmd _ hpot => by
        by_cases hex : ∃ i : ι, 0 < m (i, false)
        · obtain ⟨i₀, hi₀⟩ := hex
          let m' : Monomial (Literal ι) := m - Finsupp.single (i₀, false) 1
          have hm_eq : m = m' + Finsupp.single (i₀, false) 1 := by
            ext v; by_cases hv : v = (i₀, false)
            · subst hv; simp [m']; omega
            · simp [m', hv]
          have hm'_deg : m'.degree + 1 = m.degree := by
            rw [hm_eq, map_add, Finsupp.degree_single]
          let q : MvPolynomial (Literal ι) ℝ := monomial m' c * (1 - X (i₀, true))
          have hdiff : monomial m c - q = monomial m' c * twinCompAxiom i₀ := by
            have hm_mul : monomial m c = monomial m' c * X (i₀, false) := by
              rw [hm_eq, X, MvPolynomial.monomial_mul_monomial, mul_one]
            rw [hm_mul]; simp only [q, twinCompAxiom_eq]; ring
          have hsum_m : (∑ i : ι, m (i, false)) = (∑ i : ι, m' (i, false)) + 1 := by
            rw [hm_eq]; simp only [Finsupp.add_apply, Finset.sum_add_distrib]
            congr 1; rw [Finset.sum_eq_single i₀]
            · simp
            · intro b _ hb; simp [Ne.symm hb]
            · intro h; exact (h (Finset.mem_univ _)).elim
          refine ⟨q, (totalDegree_mul _ _).trans
            ((Nat.add_le_add (totalDegree_monomial_le_degree _ _)
              ((totalDegree_sub _ _).trans (max_le (by simp) (totalDegree_X_le_one _)))).trans
              (by omega)), fun n hn => ⟨trivial, ?_⟩, ?_⟩
          · have hq_eq : q = monomial m' c - monomial (m' + Finsupp.single (i₀, true) 1) c := by
              simp only [q, mul_sub, mul_one, X, MvPolynomial.monomial_mul_monomial]
            rw [hq_eq] at hn
            rcases mem_support_sub hn with h1 | h2
            · rw [Finset.mem_singleton.1 (MvPolynomial.support_monomial_subset h1)]; omega
            · rw [Finset.mem_singleton.1 (MvPolynomial.support_monomial_subset h2)]
              have hsame : ∑ i : ι,
                  ((m' + Finsupp.single (i₀, true) 1 : Monomial (Literal ι)) (i, false)) =
                  ∑ i : ι, m' (i, false) := Finset.sum_congr rfl fun _ _ => by simp
              omega
          · rw [hdiff]
            refine ⟨lsosSingleComp i₀ (monomial m' c) ?_, rfl⟩
            exact (totalDegree_mul _ _).trans
              ((Nat.add_le_add (totalDegree_monomial_le_degree _ _)
                (totalDegree_twinCompAxiom_le i₀)).trans (by omega))
        · push Not at hex
          refine ⟨monomial m c, (totalDegree_monomial_le_degree _ _).trans hmd,
            fun n hn => ⟨trivial, ?_⟩, by rw [sub_self]; exact ⟨lsosZero ∅ L D, rfl⟩⟩
          rw [Finset.mem_singleton.1 (MvPolynomial.support_monomial_subset hn)]
          have h0 : ∑ i : ι, m (i, false) = 0 :=
            Finset.sum_eq_zero fun i _ => Nat.eq_zero_of_le_zero (hex i)
          omega)
      D p hp (fun m hm => ⟨trivial, by
        have := degree_le_totalDegree_of_mem_support hm
        have := degree_eq_sum_pos_add_neg m
        omega⟩)
  have hp₁_neg : ∀ m ∈ p₁.support, ∀ i : ι, m (i, false) = 0 := fun m hm i => by
    have h0 := (hp₁_inv m hm).2
    have hle : m (i, false) ≤ ∑ j : ι, m (j, false) :=
      Finset.single_le_sum (f := fun j => m (j, false)) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)
    omega
  -- Pass 2: eliminate fixed positive literals `(i, true)` for `i ∈ fixed`.
  let fixed : Finset ι := Finset.univ.filter fun i : ι => (i, true) ∈ L ∨ (i, false) ∈ L
  obtain ⟨p₂, hp₂_deg, hp₂_inv, π₂, hsq₂⟩ :=
    monomial_reduction_driver (L := L) (D := D)
      (fun m => ∀ i : ι, m (i, false) = 0) (fun m => ∑ i ∈ fixed, m (i, true))
      (fun k m c hmd hneg hpot => by
        by_cases hex : ∃ i ∈ fixed, 0 < m (i, true)
        · obtain ⟨i₀, hi₀_mem, hi₀⟩ := hex
          let m' : Monomial (Literal ι) := m - Finsupp.single (i₀, true) 1
          have hm_eq : m = m' + Finsupp.single (i₀, true) 1 := by
            ext v; by_cases hv : v = (i₀, true)
            · subst hv; simp [m']; omega
            · simp [m', hv]
          have hm'_deg : m'.degree + 1 = m.degree := by
            rw [hm_eq, map_add, Finsupp.degree_single]
          have hm_mul : monomial m c = monomial m' c * X (i₀, true) := by
            rw [hm_eq, X, MvPolynomial.monomial_mul_monomial, mul_one]
          rcases (Finset.mem_filter.1 hi₀_mem).2 with ht | hf
          · refine ⟨0, by simp, by simp, ?_⟩
            rw [sub_zero, hm_mul]
            refine ⟨lsosSingleLit ht (monomial m' c) ?_, rfl⟩
            exact (totalDegree_mul _ _).trans
              ((Nat.add_le_add (totalDegree_monomial_le_degree _ _) (totalDegree_X_le_one _)).trans
                (by omega))
          · have hdiff : monomial m c - monomial m' c =
                monomial m' c * twinCompAxiom i₀ + (- monomial m' c) * X (i₀, false) := by
              rw [hm_mul]; simp only [twinCompAxiom_eq]; ring
            have hsum_m : (∑ i ∈ fixed, m (i, true)) = (∑ i ∈ fixed, m' (i, true)) + 1 := by
              rw [hm_eq]; simp only [Finsupp.add_apply, Finset.sum_add_distrib]
              congr 1; rw [Finset.sum_eq_single i₀]
              · simp
              · intro j _ hj; simp [Ne.symm hj]
              · intro h; exact (h hi₀_mem).elim
            refine ⟨monomial m' c, (totalDegree_monomial_le_degree _ _).trans (by omega),
              fun n hn => ?_, ?_⟩
            · have heq := Finset.mem_singleton.1 (MvPolynomial.support_monomial_subset hn)
              subst heq
              exact ⟨fun i => by simp [m', hneg i], by omega⟩
            · rw [hdiff]
              refine ⟨lsosAdd (lsosSingleComp i₀ (monomial m' c) ?_)
                (lsosSingleLit hf (- monomial m' c) ?_),
                by simp [lsosAdd, lsosSingleComp, lsosSingleLit]⟩
              · exact (totalDegree_mul _ _).trans
                  ((Nat.add_le_add (totalDegree_monomial_le_degree _ _)
                    (totalDegree_twinCompAxiom_le i₀)).trans (by omega))
              · exact (totalDegree_mul _ _).trans
                  (by rw [totalDegree_neg]
                      exact (Nat.add_le_add (totalDegree_monomial_le_degree _ _)
                        (totalDegree_X_le_one _)).trans (by omega))
        · push Not at hex
          refine ⟨monomial m c, (totalDegree_monomial_le_degree _ _).trans hmd,
            fun n hn => ?_, by rw [sub_self]; exact ⟨lsosZero ∅ L D, rfl⟩⟩
          rw [Finset.mem_singleton.1 (MvPolynomial.support_monomial_subset hn)]
          have h0 : ∑ i ∈ fixed, m (i, true) = 0 :=
            Finset.sum_eq_zero fun i hi => Nat.eq_zero_of_le_zero (hex i hi)
          exact ⟨hneg, by omega⟩)
      D p₁ hp₁_deg (fun m hm => ⟨hp₁_neg m hm, by
        have hmd := (degree_le_totalDegree_of_mem_support hm).trans hp₁_deg
        have h1 : (∑ i ∈ fixed, m (i, true)) ≤ ∑ i : ι, m (i, true) :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
        have := degree_eq_sum_pos_add_neg m
        omega⟩)
  have hp₂_fix : ∀ m ∈ p₂.support, ∀ i : ι, (i, true) ∈ L ∨ (i, false) ∈ L → m (i, true) = 0 :=
    fun m hm i hi => by
      have h0 := (hp₂_inv m hm).2
      have hmem : i ∈ fixed := Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩
      have hle : m (i, true) ≤ ∑ j ∈ fixed, m (j, true) :=
        Finset.single_le_sum (f := fun j => m (j, true)) (fun _ _ => Nat.zero_le _) hmem
      omega
  -- Pass 3: reduce exponents `≥ 2` on remaining positive variables modulo `posBoolAxiom`.
  obtain ⟨p₃, _, hp₃_inv, π₃, hsq₃⟩ :=
    monomial_reduction_driver (L := L) (D := D)
      (fun m => (∀ i : ι, m (i, false) = 0) ∧
        (∀ i : ι, (i, true) ∈ L ∨ (i, false) ∈ L → m (i, true) = 0))
      (fun m => ∑ i : ι, (m (i, true) - 1))
      (fun k m c hmd hinv hpot => by
        by_cases hex : ∃ i : ι, 2 ≤ m (i, true)
        · obtain ⟨i₀, hi₀⟩ := hex
          let m2 : Monomial (Literal ι) := m - Finsupp.single (i₀, true) 2
          let m1 : Monomial (Literal ι) := m2 + Finsupp.single (i₀, true) 1
          have hm_eq : m = m2 + Finsupp.single (i₀, true) 2 := by
            ext v; by_cases hv : v = (i₀, true)
            · subst hv; simp [m2]; omega
            · simp [m2, hv]
          have hm2_deg : m2.degree + 2 = m.degree := by
            rw [hm_eq, map_add, Finsupp.degree_single]
          have hm1_deg : m1.degree ≤ D := by
            have : m1.degree = m2.degree + 1 := by simp [m1, map_add, Finsupp.degree_single]
            omega
          have hdiff : monomial m c - monomial m1 c = monomial m2 c * posBoolAxiom i₀ := by
            have hm_mul : monomial m c = monomial m2 c * X (i₀, true) ^ 2 := by
              have h2 : Finsupp.single (i₀, true) 2 =
                  Finsupp.single (i₀, true) 1 + Finsupp.single (i₀, true) 1 := by
                rw [← Finsupp.single_add]
              rw [hm_eq, h2, sq, X, MvPolynomial.monomial_mul_monomial,
                MvPolynomial.monomial_mul_monomial, mul_one, mul_one]
            have hm1_mul : monomial m1 c = monomial m2 c * X (i₀, true) := by
              rw [X, MvPolynomial.monomial_mul_monomial, mul_one]
            rw [hm_mul, hm1_mul]; simp only [posBoolAxiom_eq]; ring
          refine ⟨monomial m1 c, (totalDegree_monomial_le_degree _ _).trans hm1_deg,
            fun n hn => ?_, ?_⟩
          · rw [Finset.mem_singleton.1 (MvPolynomial.support_monomial_subset hn)]
            have hsum_eq : (∑ i : ι, (m (i, true) - 1)) = (∑ i : ι, (m1 (i, true) - 1)) + 1 := by
              have hpt : ∀ i : ι, m (i, true) - 1 =
                  (m1 (i, true) - 1) + (if i = i₀ then 1 else 0) := fun i => by
                by_cases hi : i = i₀
                · subst hi; simp [m1, m2]; omega
                · simp [m1, m2, hi]
              calc ∑ i : ι, (m (i, true) - 1)
                  = ∑ i : ι, ((m1 (i, true) - 1) + (if i = i₀ then 1 else 0)) :=
                    Finset.sum_congr rfl fun i _ => hpt i
                _ = (∑ i : ι, (m1 (i, true) - 1)) + 1 := by rw [Finset.sum_add_distrib]; simp
            refine ⟨⟨fun i => by simp [m1, m2, hinv.1 i], fun i hi => ?_⟩, by omega⟩
            have hne : i ≠ i₀ := by intro h; subst h; have := hinv.2 i hi; omega
            simp [m1, m2, hne, hinv.2 i hi]
          · rw [hdiff]
            refine ⟨lsosSingleBool i₀ (monomial m2 c) ?_, rfl⟩
            exact (totalDegree_mul _ _).trans
              ((Nat.add_le_add (totalDegree_monomial_le_degree _ _)
                (totalDegree_posBoolAxiom_le i₀)).trans (by omega))
        · push Not at hex
          refine ⟨monomial m c, (totalDegree_monomial_le_degree _ _).trans hmd,
            fun n hn => ?_, by rw [sub_self]; exact ⟨lsosZero ∅ L D, rfl⟩⟩
          rw [Finset.mem_singleton.1 (MvPolynomial.support_monomial_subset hn)]
          have h0 : ∑ i : ι, (m (i, true) - 1) = 0 :=
            Finset.sum_eq_zero fun i _ => by have := hex i; omega
          exact ⟨hinv, by omega⟩)
      D p₂ hp₂_deg (fun m hm => ⟨⟨(hp₂_inv m hm).1, hp₂_fix m hm⟩, by
        have hmd := (degree_le_totalDegree_of_mem_support hm).trans hp₂_deg
        have h1 : (∑ i : ι, (m (i, true) - 1)) ≤ ∑ i : ι, m (i, true) :=
          Finset.sum_le_sum fun _ _ => Nat.sub_le _ _
        have := degree_eq_sum_pos_add_neg m
        omega⟩)
  -- Uniqueness on the Boolean cube: `p₃ = 0`.
  have hp₃_zero : p₃ = 0 := by
    by_contra hne
    obtain ⟨m₀, hm₀, hmin⟩ :=
      Finset.exists_min_image p₃.support Finsupp.degree (MvPolynomial.support_nonempty.2 hne)
    have hml : ∀ m ∈ p₃.support, ∀ i : ι, m (i, true) ≤ 1 := fun m hm i => by
      have h0 := (hp₃_inv m hm).2
      have hle : m (i, true) - 1 ≤ ∑ j : ι, (m (j, true) - 1) :=
        Finset.single_le_sum (f := fun j => m (j, true) - 1) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ i)
      omega
    let α : Literal ι → ℝ := fun v =>
      match v.2 with
      | true =>
        if (v.1, true) ∈ L then 0
        else if (v.1, false) ∈ L then 1
        else if m₀ (v.1, true) = 1 then 1 else 0
      | false =>
        1 - (if (v.1, true) ∈ L then 0
             else if (v.1, false) ∈ L then 1
             else if m₀ (v.1, true) = 1 then 1 else 0)
    have hα : IsBoolAssignFor L α := by
      refine ⟨fun i => ⟨by simp only [α]; split_ifs <;> simp, by simp [α]⟩, fun ℓ hℓ => ?_⟩
      rcases ℓ with ⟨i, b⟩
      cases b with
      | true => simp [α, hℓ]
      | false =>
        have hnt : (i, true) ∉ L := fun ht => hL (i, false) hℓ (by simpa [litFlip] using ht)
        simp [α, hnt, hℓ]
    have hp₃_eval : eval α p₃ = 0 := by
      have h0 := hvan α hα
      have h1 := lsos_eval_eq_zero_of_no_squares π₁ hsq₁ hα
      have h2 := lsos_eval_eq_zero_of_no_squares π₂ hsq₂ hα
      have h3 := lsos_eval_eq_zero_of_no_squares π₃ hsq₃ hα
      simp only [map_sub] at h1 h2 h3
      linarith
    have heval_sum : eval α p₃ = ∑ m ∈ p₃.support, p₃.coeff m * eval α (monomial m 1) := by
      conv_lhs => rw [p₃.as_sum]
      rw [map_sum]
      exact Finset.sum_congr rfl fun m _ => by simp [eval_monomial]
    have hterm_m0 : eval α (monomial m₀ (1 : ℝ)) = 1 := by
      rw [eval_monomial, one_mul, Finsupp.prod]
      refine Finset.prod_eq_one fun v hv => ?_
      rcases v with ⟨i, b⟩
      cases b with
      | false => exact absurd ((hp₃_inv m₀ hm₀).1.1 i) (Finsupp.mem_support_iff.1 hv)
      | true =>
        have h1 : m₀ (i, true) = 1 := by
          have := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hv)
          have := hml m₀ hm₀ i
          omega
        have hnotL : (i, true) ∉ L ∧ (i, false) ∉ L :=
          ⟨fun h => by have := (hp₃_inv m₀ hm₀).1.2 i (Or.inl h); omega,
           fun h => by have := (hp₃_inv m₀ hm₀).1.2 i (Or.inr h); omega⟩
        simp [α, hnotL.1, hnotL.2, h1]
    have hterm_ne : ∀ m ∈ p₃.support, m ≠ m₀ → eval α (monomial m (1 : ℝ)) = 0 := by
      intro m hm hne'
      have hex_v : ∃ i : ι, m (i, true) = 1 ∧ m₀ (i, true) = 0 := by
        by_contra hall
        push Not at hall
        have hsub : ∀ v, m v ≤ m₀ v := fun ⟨i, b⟩ => by
          cases b with
          | false => simp [(hp₃_inv m hm).1.1 i]
          | true =>
            rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (hml m hm i) with h0 | h1
            · omega
            · have := hall i h1; have := hml m₀ hm₀ i; omega
        have hdeg_le : m.degree ≤ m₀.degree := by
          rw [Finsupp.degree_apply, Finsupp.degree_apply,
            Finset.sum_subset (Finset.subset_univ m.support)
              (fun v _ hv => Finsupp.notMem_support_iff.1 hv),
            Finset.sum_subset (Finset.subset_univ m₀.support)
              (fun v _ hv => Finsupp.notMem_support_iff.1 hv)]
          exact Finset.sum_le_sum fun v _ => hsub v
        have hdeg_eq : m.degree = m₀.degree := le_antisymm hdeg_le (hmin m hm)
        apply hne'
        ext v
        by_contra hnv
        have hstrict : ∑ w : Literal ι, m w < ∑ w : Literal ι, m₀ w :=
          Finset.sum_lt_sum (fun w _ => hsub w) ⟨v, Finset.mem_univ v, lt_of_le_of_ne (hsub v) hnv⟩
        rw [Finsupp.degree_apply, Finsupp.degree_apply,
          Finset.sum_subset (Finset.subset_univ m.support)
            (fun w _ hw => Finsupp.notMem_support_iff.1 hw),
          Finset.sum_subset (Finset.subset_univ m₀.support)
            (fun w _ hw => Finsupp.notMem_support_iff.1 hw)] at hdeg_eq
        omega
      obtain ⟨i, hmi, hm0i⟩ := hex_v
      rw [eval_monomial, one_mul, Finsupp.prod]
      have hnotL : (i, true) ∉ L ∧ (i, false) ∉ L :=
        ⟨fun h => by have := (hp₃_inv m hm).1.2 i (Or.inl h); omega,
         fun h => by have := (hp₃_inv m hm).1.2 i (Or.inr h); omega⟩
      exact Finset.prod_eq_zero (Finsupp.mem_support_iff.2 (by omega : m (i, true) ≠ 0))
        (by simp [α, hnotL.1, hnotL.2, hm0i, hmi])
    rw [heval_sum, Finset.sum_eq_single m₀ (fun m hm hne' => by rw [hterm_ne m hm hne', mul_zero])
      (fun h => (h hm₀).elim), hterm_m0, mul_one] at hp₃_eval
    exact (MvPolynomial.mem_support_iff.1 hm₀) hp₃_eval
  have hcomb : p = (p - p₁) + (p₁ - p₂) + (p₂ - p₃) := by rw [hp₃_zero]; ring
  rw [hcomb]
  exact ⟨lsosAdd (lsosAdd π₁ π₂) π₃⟩

/-! ### Step 3: Even-Degree Cauchy–Schwarz Combination Lemma -/

private theorem exists_monomial_split {σ : Type*} :
    ∀ (d : ℕ) (m : Monomial σ) (p q : ℕ), m.degree = d → d ≤ p + q →
      ∃ a b : Monomial σ, m = a + b ∧ a.degree ≤ p ∧ b.degree ≤ q := by
  classical
  intro d
  induction d with
  | zero =>
    intro m p q hdeg _
    have hm0 : m = 0 := by
      ext v
      by_cases hv : v ∈ m.support
      · have hle : m v ≤ ∑ x ∈ m.support, m x :=
          Finset.single_le_sum (f := fun x => m x) (fun _ _ => Nat.zero_le _) hv
        have : ∑ x ∈ m.support, m x = m.degree := (Finsupp.degree_apply m).symm
        simp only [Finsupp.coe_zero, Pi.zero_apply]
        omega
      · exact Finsupp.notMem_support_iff.1 hv
    exact ⟨0, 0, by simp [hm0], by simp, by simp⟩
  | succ d ih =>
    intro m p q hdeg hle
    have hne : m.support.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have h0 : m.degree = 0 := by rw [Finsupp.degree_apply, hempty]; simp
      omega
    obtain ⟨v, hv⟩ := hne
    have hpos : 0 < m v := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hv)
    let m' : Monomial σ := m - Finsupp.single v 1
    have hm_eq : m = m' + Finsupp.single v 1 := by
      ext w; by_cases hw : w = v
      · subst hw; simp [m']; omega
      · simp [m', hw]
    have hm'_deg : m'.degree = d := by
      have : m.degree = m'.degree + 1 := by rw [hm_eq, map_add, Finsupp.degree_single]
      omega
    by_cases hp : 0 < p
    · obtain ⟨a, b, hab, ha, hb⟩ := ih m' (p - 1) q hm'_deg (by omega)
      refine ⟨a + Finsupp.single v 1, b, by rw [hm_eq, hab]; abel, ?_, hb⟩
      rw [map_add, Finsupp.degree_single]; omega
    · obtain ⟨a, b, hab, ha, hb⟩ := ih m' p (q - 1) hm'_deg (by omega)
      refine ⟨a, b + Finsupp.single v 1, by rw [hm_eq, hab]; abel, ha, ?_⟩
      rw [map_add, Finsupp.degree_single]; omega

private theorem lsos_one_sub_monomial_sq {L : Finset (Literal ι)} :
    ∀ (d : ℕ) (m : Monomial (Literal ι)), m.degree = d →
      Nonempty (LSOSProof (∅ : Finset (MvPolynomial (Literal ι) ℝ)) L
        (1 - (monomial m 1) ^ 2) (2 * d)) := by
  classical
  intro d
  induction d with
  | zero =>
    intro m hdeg
    have hm0 : m = 0 := by
      ext v
      by_cases hv : v ∈ m.support
      · have hle : m v ≤ ∑ x ∈ m.support, m x :=
          Finset.single_le_sum (f := fun x => m x) (fun _ _ => Nat.zero_le _) hv
        have : ∑ x ∈ m.support, m x = m.degree := (Finsupp.degree_apply m).symm
        simp only [Finsupp.coe_zero, Pi.zero_apply]
        omega
      · exact Finsupp.notMem_support_iff.1 hv
    subst hm0
    have h1 : (1 - (monomial (0 : Monomial (Literal ι)) (1 : ℝ)) ^ 2) = 0 := by
      rw [MvPolynomial.monomial_zero', map_one, one_pow, sub_self]
    rw [h1]
    exact ⟨lsosZero ∅ L 0⟩
  | succ d ih =>
    intro m hdeg
    have hne : m.support.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have h0 : m.degree = 0 := by rw [Finsupp.degree_apply, hempty]; simp
      omega
    obtain ⟨v, hv⟩ := hne
    have hpos : 0 < m v := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hv)
    let m' : Monomial (Literal ι) := m - Finsupp.single v 1
    have hm_eq : m = m' + Finsupp.single v 1 := by
      ext w; by_cases hw : w = v
      · subst hw; simp [m']; omega
      · simp [m', hw]
    have hm'_deg : m'.degree = d := by
      have : m.degree = m'.degree + 1 := by rw [hm_eq, map_add, Finsupp.degree_single]
      omega
    obtain ⟨π_ih⟩ := ih m' hm'_deg
    have hmul : (monomial m (1 : ℝ)) = monomial m' 1 * X v := by
      rw [hm_eq, X, MvPolynomial.monomial_mul_monomial, mul_one]
    have hid : (1 : MvPolynomial (Literal ι) ℝ) - (monomial m 1) ^ 2 =
        (1 - (monomial m' 1) ^ 2) + (monomial m' 1 * (1 - X v)) ^ 2 +
        (-2 * (monomial m' 1) ^ 2) * (X v ^ 2 - X v) := by
      rw [hmul]; ring
    rw [hid]
    have hdeg_m' : (monomial m' (1 : ℝ)).totalDegree ≤ d :=
      (totalDegree_monomial_le_degree _ _).trans (by omega)
    have hsq_deg : ((monomial m' (1 : ℝ) * (1 - X v)) ^ 2).totalDegree ≤ 2 * (d + 1) := by
      rw [totalDegree_sq_eq_two_mul]
      have h1 : (1 - X v : MvPolynomial (Literal ι) ℝ).totalDegree ≤ 1 :=
        (totalDegree_sub _ _).trans (max_le (by simp) (totalDegree_X_le_one _))
      have h2 := (totalDegree_mul _ _).trans (Nat.add_le_add hdeg_m' h1)
      omega
    have hu_deg : (-2 * (monomial m' (1 : ℝ)) ^ 2).totalDegree + 2 ≤ 2 * (d + 1) := by
      have h2C : (-2 : MvPolynomial (Literal ι) ℝ) = C (-2 : ℝ) := by rw [map_neg, map_ofNat]
      rw [h2C]
      have h1 : (C (-2 : ℝ) * (monomial m' 1) ^ 2).totalDegree ≤ 2 * d := by
        refine (totalDegree_mul _ _).trans ?_
        rw [totalDegree_C, zero_add, totalDegree_sq_eq_two_mul]
        omega
      omega
    exact ⟨lsosAdd (lsosAdd (lsosMono (Finset.Subset.refl _) (Finset.Subset.refl _) (by omega) π_ih)
      (lsosSq hsq_deg)) (lsosMulLitBool v (-2 * (monomial m' 1) ^ 2) hu_deg)⟩

private noncomputable def lsosMulLitSq {L : Finset (Literal ι)}
    {p : MvPolynomial (Literal ι) ℝ} {e : ℕ} (he : 1 ≤ e) (ℓbar : Literal ι)
    (π : LSOSProof (∅ : Finset (MvPolynomial (Literal ι) ℝ)) L p (2 * e - 2)) :
    LSOSProof (∅ : Finset (MvPolynomial (Literal ι) ℝ)) L ((X ℓbar) ^ 2 * p) (2 * e) where
  squares := π.squares.map fun r => X ℓbar * r
  lifts := fun _ => 0
  litLifts := fun ℓ => (X ℓbar) ^ 2 * π.litLifts ℓ
  boolLifts := fun i => (X ℓbar) ^ 2 * π.boolLifts i
  compLifts := fun i => (X ℓbar) ^ 2 * π.compLifts i
  eq := by
    have hpi := π.eq
    have hsq : ((π.squares.map fun r => X ℓbar * r).map (· ^ 2)).sum =
        (X ℓbar) ^ 2 * (π.squares.map (· ^ 2)).sum := by
      induction π.squares with
      | nil => simp
      | cons r rs ihr => simp only [List.map_cons, List.sum_cons, mul_pow, ihr, mul_add]
    have hL : ∑ ℓ ∈ L, (X ℓbar) ^ 2 * π.litLifts ℓ * X ℓ =
        (X ℓbar) ^ 2 * ∑ ℓ ∈ L, π.litLifts ℓ * X ℓ := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    have hI : ∑ i : ι, ((X ℓbar) ^ 2 * π.boolLifts i * posBoolAxiom i +
        (X ℓbar) ^ 2 * π.compLifts i * twinCompAxiom i) =
        (X ℓbar) ^ 2 * ∑ i : ι, (π.boolLifts i * posBoolAxiom i +
          π.compLifts i * twinCompAxiom i) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    simp only [Finset.sum_empty, add_zero] at hpi ⊢
    rw [hsq, hL, hI]
    linear_combination (X ℓbar) ^ 2 * hpi
  deg_sq := fun r hr => by
    obtain ⟨r₀, hr₀, rfl⟩ := List.mem_map.1 hr
    rw [mul_pow]
    have hX2 : ((X ℓbar : MvPolynomial (Literal ι) ℝ) ^ 2).totalDegree ≤ 2 := by
      rw [totalDegree_sq_eq_two_mul]; have := totalDegree_X_le_one (R := ℝ) ℓbar; omega
    exact (totalDegree_mul _ _).trans ((Nat.add_le_add hX2 (π.deg_sq r₀ hr₀)).trans (by omega))
  deg_lifts := by simp
  deg_lits := fun ℓ hℓ => by
    rw [mul_assoc]
    have hX2 : ((X ℓbar : MvPolynomial (Literal ι) ℝ) ^ 2).totalDegree ≤ 2 := by
      rw [totalDegree_sq_eq_two_mul]; have := totalDegree_X_le_one (R := ℝ) ℓbar; omega
    exact (totalDegree_mul _ _).trans ((Nat.add_le_add hX2 (π.deg_lits ℓ hℓ)).trans (by omega))
  deg_bool := fun i => by
    rw [mul_assoc]
    have hX2 : ((X ℓbar : MvPolynomial (Literal ι) ℝ) ^ 2).totalDegree ≤ 2 := by
      rw [totalDegree_sq_eq_two_mul]; have := totalDegree_X_le_one (R := ℝ) ℓbar; omega
    exact (totalDegree_mul _ _).trans ((Nat.add_le_add hX2 (π.deg_bool i)).trans (by omega))
  deg_comp := fun i => by
    rw [mul_assoc]
    have hX2 : ((X ℓbar : MvPolynomial (Literal ι) ℝ) ^ 2).totalDegree ≤ 2 := by
      rw [totalDegree_sq_eq_two_mul]; have := totalDegree_X_le_one (R := ℝ) ℓbar; omega
    exact (totalDegree_mul _ _).trans ((Nat.add_le_add hX2 (π.deg_comp i)).trans (by omega))

private theorem lsos_neg_flip_of_refutation [DecidableEq ι]
    {Q : Finset (MvPolynomial (Literal ι) ℝ)} {L : Finset (Literal ι)}
    {ℓ : Literal ι} (hℓ : ℓ ∉ L) {e : ℕ} (he : 1 ≤ e)
    (π₁ : LSOSProof Q (insert ℓ L) (-1) (2 * e - 2)) :
    Nonempty (LSOSProof Q L (- X (litFlip ℓ)) (2 * e)) := by
  classical
  let ℓbar := litFlip ℓ
  have hpi := π₁.eq
  rw [Finset.sum_insert hℓ] at hpi
  have hsq_each : ∀ r ∈ π₁.squares,
      Nonempty (LSOSProof Q L (X ℓbar * r ^ 2) (2 * e)) := fun r hr => by
    have hdeg_r2 : (r ^ 2).totalDegree ≤ 2 * e - 2 := π₁.deg_sq r hr
    have hdeg_r : r.totalDegree ≤ e - 1 := by rw [totalDegree_sq_eq_two_mul] at hdeg_r2; omega
    have hid : X ℓbar * r ^ 2 = (X ℓbar * r) ^ 2 + (- r ^ 2) * (X ℓbar ^ 2 - X ℓbar) := by ring
    rw [hid]
    have h1 : ((X ℓbar * r) ^ 2).totalDegree ≤ 2 * e := by
      rw [totalDegree_sq_eq_two_mul]
      have hXr := (totalDegree_mul _ _).trans (Nat.add_le_add (totalDegree_X_le_one ℓbar) hdeg_r)
      omega
    exact ⟨lsosAdd (lsosSq h1) (lsosMulLitBool ℓbar (- r ^ 2) (by rw [totalDegree_neg]; omega))⟩
  have hsq_sum : Nonempty (LSOSProof Q L (X ℓbar * (π₁.squares.map (· ^ 2)).sum) (2 * e)) := by
    have hmul : X ℓbar * (π₁.squares.map (· ^ 2)).sum =
        (π₁.squares.map fun r => X ℓbar * r ^ 2).sum := by
      induction π₁.squares with
      | nil => simp
      | cons r rs ihr => simp only [List.map_cons, List.sum_cons, mul_add, ihr]
    rw [hmul]
    refine lsosListSum_exists _ fun p hp => ?_
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hp
    exact hsq_each r hr
  have hQ_part : LSOSProof Q L (X ℓbar * ∑ q ∈ Q, π₁.lifts q * q) (2 * e) :=
    { squares := [], lifts := fun q => X ℓbar * π₁.lifts q, litLifts := fun _ => 0,
      boolLifts := fun _ => 0, compLifts := fun _ => 0,
      eq := by
        simp only [List.map_nil, List.sum_nil, zero_mul, Finset.sum_const_zero, add_zero, zero_add,
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      deg_sq := by simp
      deg_lifts := fun q hq => by
        rw [mul_assoc]
        exact (totalDegree_mul _ _).trans
          ((Nat.add_le_add (totalDegree_X_le_one ℓbar) (π₁.deg_lifts q hq)).trans (by omega))
      deg_lits := by simp, deg_bool := by simp, deg_comp := by simp }
  have hL_part : LSOSProof Q L (X ℓbar * ∑ ℓ' ∈ L, π₁.litLifts ℓ' * X ℓ') (2 * e) :=
    { squares := [], lifts := fun _ => 0, litLifts := fun ℓ' => X ℓbar * π₁.litLifts ℓ',
      boolLifts := fun _ => 0, compLifts := fun _ => 0,
      eq := by
        simp only [List.map_nil, List.sum_nil, zero_mul, Finset.sum_const_zero, add_zero, zero_add,
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      deg_sq := by simp, deg_lifts := by simp
      deg_lits := fun ℓ' hℓ' => by
        rw [mul_assoc]
        exact (totalDegree_mul _ _).trans
          ((Nat.add_le_add (totalDegree_X_le_one ℓbar)
            (π₁.deg_lits ℓ' (Finset.mem_insert_of_mem hℓ'))).trans (by omega))
      deg_bool := by simp, deg_comp := by simp }
  have hI_part : LSOSProof Q L (X ℓbar * ∑ i : ι, (π₁.boolLifts i * posBoolAxiom i +
      π₁.compLifts i * twinCompAxiom i)) (2 * e) :=
    { squares := [], lifts := fun _ => 0, litLifts := fun _ => 0,
      boolLifts := fun i => X ℓbar * π₁.boolLifts i,
      compLifts := fun i => X ℓbar * π₁.compLifts i,
      eq := by
        simp only [List.map_nil, List.sum_nil, zero_mul, Finset.sum_const_zero, add_zero, zero_add,
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      deg_sq := by simp, deg_lifts := by simp, deg_lits := by simp
      deg_bool := fun i => by
        rw [mul_assoc]
        exact (totalDegree_mul _ _).trans
          ((Nat.add_le_add (totalDegree_X_le_one ℓbar) (π₁.deg_bool i)).trans (by omega))
      deg_comp := fun i => by
        rw [mul_assoc]
        exact (totalDegree_mul _ _).trans
          ((Nat.add_le_add (totalDegree_X_le_one ℓbar) (π₁.deg_comp i)).trans (by omega)) }
  have hℓ_part : LSOSProof Q L (X ℓbar * (π₁.litLifts ℓ * X ℓ)) (2 * e) := by
    have hdeg_ℓ : (π₁.litLifts ℓ * X ℓ).totalDegree ≤ 2 * e - 2 :=
      π₁.deg_lits ℓ (Finset.mem_insert_self ℓ L)
    by_cases hw0 : π₁.litLifts ℓ = 0
    · rw [hw0, zero_mul, mul_zero]; exact lsosZero Q L (2 * e)
    · have hw_deg : (π₁.litLifts ℓ).totalDegree + 2 ≤ 2 * e := by
        rw [totalDegree_mul_X_eq_add_one ℓ hw0] at hdeg_ℓ; omega
      have heq : X ℓbar * (π₁.litLifts ℓ * X ℓ) = π₁.litLifts ℓ * (X ℓ * X (litFlip ℓ)) := by ring
      rw [heq]; exact lsosMulLitProdFlip ℓ (π₁.litLifts ℓ) hw_deg
  obtain ⟨π_sq⟩ := hsq_sum
  have htotal : - X ℓbar =
      X ℓbar * (π₁.squares.map (· ^ 2)).sum + X ℓbar * ∑ q ∈ Q, π₁.lifts q * q +
      X ℓbar * (π₁.litLifts ℓ * X ℓ) + X ℓbar * ∑ ℓ' ∈ L, π₁.litLifts ℓ' * X ℓ' +
      X ℓbar * ∑ i : ι, (π₁.boolLifts i * posBoolAxiom i + π₁.compLifts i * twinCompAxiom i) := by
    linear_combination X ℓbar * hpi
  rw [htotal]
  exact ⟨lsosAdd (lsosAdd (lsosAdd (lsosAdd π_sq hQ_part) hℓ_part) hL_part) hI_part⟩

private theorem lsos_cauchy_schwarz_term {L : Finset (Literal ι)} (ℓbar : Literal ι)
    {e : ℕ} (he : 1 ≤ e) {m : Monomial (Literal ι)} (hm : m.degree ≤ 2 * e - 1)
    (c : ℝ) {R : ℝ} (hR : 0 < R) :
    Nonempty (LSOSProof (∅ : Finset (MvPolynomial (Literal ι) ℝ)) L
      (C (R * |c| / 2) * X ℓbar + C (|c| / (2 * R)) - C c * X ℓbar * monomial m 1) (2 * e)) := by
  obtain ⟨a, b, hab, ha, hb⟩ := exists_monomial_split m.degree m (e - 1) e rfl (by omega)
  let Ma : MvPolynomial (Literal ι) ℝ := monomial a 1
  let Mb : MvPolynomial (Literal ι) ℝ := monomial b 1
  have hM : monomial m (1 : ℝ) = Ma * Mb := by
    rw [hab, MvPolynomial.monomial_mul_monomial, mul_one]
  let s1 : ℝ := Real.sqrt (R * |c| / 2)
  let s2 : ℝ := (if 0 ≤ c then 1 else -1) * Real.sqrt (|c| / (2 * R))
  have hs1_sq : s1 ^ 2 = R * |c| / 2 := Real.sq_sqrt (by positivity)
  have hs2_sq : s2 ^ 2 = |c| / (2 * R) := by
    have hsign : ((if 0 ≤ c then (1 : ℝ) else -1)) ^ 2 = 1 := by split_ifs <;> norm_num
    rw [mul_pow, hsign, one_mul, Real.sq_sqrt (by positivity)]
  have h2s1s2 : 2 * s1 * s2 = c := by
    have hprod : Real.sqrt (R * |c| / 2) * Real.sqrt (|c| / (2 * R)) = |c| / 2 := by
      rw [← Real.sqrt_mul (by positivity)]
      have harg : R * |c| / 2 * (|c| / (2 * R)) = (|c| / 2) ^ 2 := by field_simp
      rw [harg, Real.sqrt_sq (by positivity)]
    have h1 : 2 * s1 * s2 = (if 0 ≤ c then 1 else -1) * |c| := by
      calc 2 * s1 * s2 = (if 0 ≤ c then 1 else -1) * (2 * (Real.sqrt (R * |c| / 2) *
            Real.sqrt (|c| / (2 * R)))) := by simp only [s1, s2]; ring
        _ = (if 0 ≤ c then 1 else -1) * |c| := by rw [hprod]; ring
    rw [h1]
    split_ifs with hc
    · rw [abs_of_nonneg hc, one_mul]
    · push Not at hc; rw [abs_of_neg hc]; ring
  have hid : C (R * |c| / 2) * X ℓbar + C (|c| / (2 * R)) - C c * X ℓbar * monomial m 1 =
      (C s1 * X ℓbar * Ma - C s2 * Mb) ^ 2 +
      C (R * |c| / 2) * ((X ℓbar) ^ 2 * (1 - Ma ^ 2)) +
      (- C (R * |c| / 2)) * (X ℓbar ^ 2 - X ℓbar) +
      C (|c| / (2 * R)) * (1 - Mb ^ 2) := by
    rw [hM]
    have hC1 : (C (s1 ^ 2) : MvPolynomial (Literal ι) ℝ) = C (R * |c| / 2) := congrArg C hs1_sq
    have hC2 : (C (s2 ^ 2) : MvPolynomial (Literal ι) ℝ) = C (|c| / (2 * R)) := congrArg C hs2_sq
    have hC3 : (C (2 * s1 * s2) : MvPolynomial (Literal ι) ℝ) = C c := congrArg C h2s1s2
    simp only [map_pow, map_mul, map_ofNat] at hC1 hC2 hC3
    linear_combination -(X ℓbar ^ 2 * Ma ^ 2) * hC1 - Mb ^ 2 * hC2 + (X ℓbar * Ma * Mb) * hC3
  rw [hid]
  have hsq_deg : ((C s1 * X ℓbar * Ma - C s2 * Mb) ^ 2).totalDegree ≤ 2 * e := by
    rw [totalDegree_sq_eq_two_mul]
    have hMa : Ma.totalDegree ≤ e - 1 := (totalDegree_monomial_le_degree _ _).trans ha
    have hMb : Mb.totalDegree ≤ e := (totalDegree_monomial_le_degree _ _).trans hb
    have h1 : (C s1 * X ℓbar * Ma).totalDegree ≤ e := by
      have hCX : (C s1 * X ℓbar).totalDegree ≤ 1 :=
        (totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add]; exact totalDegree_X_le_one _)
      exact (totalDegree_mul _ _).trans ((Nat.add_le_add hCX hMa).trans (by omega))
    have h2 : (C s2 * Mb).totalDegree ≤ e :=
      (totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add]; exact hMb)
    have hsub := (totalDegree_sub _ _).trans (max_le h1 h2)
    omega
  obtain ⟨π_a0⟩ := lsos_one_sub_monomial_sq (L := L) a.degree a rfl
  have π_a := lsosSmul (by positivity : 0 ≤ R * |c| / 2)
    (lsosMulLitSq he ℓbar (lsosMono (Finset.Subset.refl _) (Finset.Subset.refl _)
      (by omega : 2 * a.degree ≤ 2 * e - 2) π_a0))
  have π_bool : LSOSProof (∅ : Finset (MvPolynomial (Literal ι) ℝ)) L
      ((- C (R * |c| / 2)) * (X ℓbar ^ 2 - X ℓbar)) (2 * e) :=
    lsosMulLitBool ℓbar (- C (R * |c| / 2)) (by rw [totalDegree_neg, totalDegree_C]; omega)
  obtain ⟨π_b0⟩ := lsos_one_sub_monomial_sq (L := L) b.degree b rfl
  have π_b := lsosSmul (by positivity : 0 ≤ |c| / (2 * R))
    (lsosMono (Finset.Subset.refl _) (Finset.Subset.refl _)
      (by omega : 2 * b.degree ≤ 2 * e) π_b0)
  exact ⟨lsosAdd (lsosAdd (lsosAdd (lsosSq hsq_deg) π_a) π_bool) π_b⟩

/-- **Step 3 (Combination Lemma)**: If `Q ∪ L ∪ {ℓ}` has a degree-`(2e - 2)` refutation and
`Q ∪ L ∪ {litFlip ℓ}` has a degree-`(2e)` refutation (`e ≥ 1`), then `Q ∪ L` has a degree-`(2e)`
refutation. -/
theorem lsos_combine [DecidableEq ι] {Q : Finset (MvPolynomial (Literal ι) ℝ)}
    {L : Finset (Literal ι)} {ℓ : Literal ι} (hℓ : ℓ ∉ L) (hℓbar : litFlip ℓ ∉ L)
    {e : ℕ} (he : 1 ≤ e)
    (π₁ : LSOSProof Q (insert ℓ L) (-1) (2 * e - 2))
    (π₂ : LSOSProof Q (insert (litFlip ℓ) L) (-1) (2 * e)) :
    Nonempty (LSOSProof Q L (-1) (2 * e)) := by
  classical
  let ℓbar := litFlip ℓ
  obtain ⟨π_neg⟩ := lsos_neg_flip_of_refutation hℓ he π₁
  let w : MvPolynomial (Literal ι) ℝ := π₂.litLifts ℓbar
  have hw_deg : ∀ m ∈ w.support, m.degree ≤ 2 * e - 1 := by
    intro m hm
    have hw_ne : w ≠ 0 := fun h0 => by simp [h0] at hm
    have hdeg_wX : (w * X ℓbar).totalDegree ≤ 2 * e :=
      π₂.deg_lits ℓbar (Finset.mem_insert_self ℓbar L)
    rw [totalDegree_mul_X_eq_add_one ℓbar hw_ne] at hdeg_wX
    have hmd := degree_le_totalDegree_of_mem_support hm
    omega
  have π₂_sub : LSOSProof Q L (-1 - w * X ℓbar) (2 * e) :=
    { squares := π₂.squares, lifts := π₂.lifts, litLifts := π₂.litLifts,
      boolLifts := π₂.boolLifts, compLifts := π₂.compLifts,
      eq := by
        have hpi := π₂.eq
        rw [Finset.sum_insert hℓbar] at hpi
        linear_combination hpi
      deg_sq := π₂.deg_sq, deg_lifts := π₂.deg_lifts,
      deg_lits := fun ℓ' hℓ' => π₂.deg_lits ℓ' (Finset.mem_insert_of_mem hℓ'),
      deg_bool := π₂.deg_bool, deg_comp := π₂.deg_comp }
  let K : ℝ := ∑ m ∈ w.support, |w.coeff m| / 2
  have hK : 0 ≤ K := Finset.sum_nonneg fun _ _ => by positivity
  let R : ℝ := max 1 (2 * K)
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hKR : K / R ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hR_pos (by norm_num : (0 : ℝ) < 2)]
    have h2K : 2 * K ≤ R := le_max_right _ _
    linarith
  have hcs_sum : Nonempty (LSOSProof (∅ : Finset (MvPolynomial (Literal ι) ℝ)) L
      (C (R * K) * X ℓbar + C (K / R) + w * X ℓbar) (2 * e)) := by
    obtain ⟨π_s⟩ := lsosSum_exists w.support _ fun m hm =>
      lsos_cauchy_schwarz_term ℓbar he (hw_deg m hm) (- w.coeff m) hR_pos
    have heq : ∑ m ∈ w.support, (C (R * |(- w.coeff m)| / 2) * X ℓbar +
        C (|(- w.coeff m)| / (2 * R)) - C (- w.coeff m) * X ℓbar * monomial m 1) =
        C (R * K) * X ℓbar + C (K / R) + w * X ℓbar := by
      simp only [abs_neg, map_neg, neg_mul, sub_neg_eq_add, Finset.sum_add_distrib]
      have h1 : ∑ m ∈ w.support, C (R * |w.coeff m| / 2) * X ℓbar = C (R * K) * X ℓbar := by
        rw [← Finset.sum_mul, ← map_sum]
        congr 2; simp only [K, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      have h2 : ∑ m ∈ w.support, (C (|w.coeff m| / (2 * R)) : MvPolynomial (Literal ι) ℝ) =
          C (K / R) := by
        rw [← map_sum]; congr 1; simp only [K, div_eq_mul_inv, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ => by ring
      have h3 : ∑ m ∈ w.support, C (w.coeff m) * X ℓbar * monomial m 1 = w * X ℓbar := by
        conv_rhs => rw [w.as_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun m _ => ?_
        calc C (w.coeff m) * X ℓbar * monomial m 1
            = (C (w.coeff m) * monomial m 1) * X ℓbar := by ring
          _ = monomial m (w.coeff m) * X ℓbar := by rw [C_mul_monomial, mul_one]
      rw [h1, h2, h3]
    rw [← heq]; exact ⟨π_s⟩
  obtain ⟨π_cs0⟩ := hcs_sum
  have π_raw := lsosAdd (lsosAdd π₂_sub
    (lsosMono (Finset.empty_subset Q) (Finset.Subset.refl L) le_rfl π_cs0))
    (lsosSmul (by positivity : 0 ≤ R * K) π_neg)
  have hraw_eq : (-1 - w * X ℓbar) + (C (R * K) * X ℓbar + C (K / R) + w * X ℓbar) +
      C (R * K) * (- X ℓbar) = C (K / R - 1) := by rw [map_sub, map_one]; ring
  rw [hraw_eq] at π_raw
  have hpos : 0 < 1 - K / R := by linarith
  have π_fin := lsosSmul (inv_nonneg.2 hpos.le) π_raw
  have hfin_eq : C ((1 - K / R)⁻¹) * C (K / R - 1) = (-1 : MvPolynomial (Literal ι) ℝ) := by
    rw [← map_mul]
    have hmul : (1 - K / R)⁻¹ * (K / R - 1) = -1 := by
      rw [show K / R - 1 = -(1 - K / R) by ring, mul_neg, inv_mul_cancel₀ hpos.ne']
    rw [hmul, map_neg, map_one]
  rw [hfin_eq] at π_fin
  exact ⟨π_fin⟩

end LSOSCombinators

end Papers.arxiv_2105_07525
