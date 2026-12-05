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
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Papers.arxiv_2105_07525.HyperplaneSeparation
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# S-Pseudoexpectations: Soundness and Completeness

This module formalizes Section 3 of Tuomas Hakoniemi, *Monomial-size vs. Bit-complexity in
Sums-of-Squares and Polynomial Calculus* (`arXiv:2105.07525`):

* **Definition 1** (`ArXiv_Version.tex:262-268`): `SPseudoExpectation Q S`, a linear functional
  `E : ℝ[S^2] → ℝ` satisfying `E(1) = 1` and `E(p) ≥ 0` whenever `Q ⊢_S p ≥ 0`.
* **Lemma 1** (`ArXiv_Version.tex:275-286`, ``): for every `p ∈ ℝ[S^2]` there
  exists `r ≥ 0` such that `∅ ⊢_S r ≥ p`.
* **Theorem 2** (`ArXiv_Version.tex:290-302`, ``): for a finite set
  of monomials `S` containing `1`, there is no SOS refutation of `Q` over `S` if and only if there
  exists an `S`-pseudoexpectation for `Q`.

## Main definitions

* `Papers.arxiv_2105_07525.SPseudoExpectation`: an `S`-pseudoexpectation for `Q`.

## Main results

* `Papers.arxiv_2105_07525.exists_nonneg_sosDerives_sub`: Lemma 1 (`key-lemma`).
* `Papers.arxiv_2105_07525.not_sosRefutableOver_iff_nonempty_sPseudoExpectation`: Theorem 2
  (Soundness and Completeness).
* `Papers.arxiv_2105_07525.SPseudoExpectation.gram_posSemidef`: positive semidefiniteness of the
  moment matrix `(E(m₁ m₂))_{m₁, m₂ ∈ S}`.
-/

public section

namespace Papers.arxiv_2105_07525

open MvPolynomial Cslib.Logic.PL

variable {ι : Type*} [Fintype ι]

/-! ### Closure Properties of `SOSDerives` -/

section SOSDerivesAlgebra

variable {Q Q' : Finset (MvPolynomial (Literal ι) ℝ)} {S : Finset (Monomial (Literal ι))}

theorem sosDerives_zero : SOSDerives Q S 0 := by
  rw [sosDerives_iff]
  refine ⟨⟨[], fun _ => 0, fun _ => 0, fun _ => 0, by simp⟩, ?_⟩
  rw [SOSProof.over_iff]
  exact ⟨by simp, fun _ _ => Submodule.zero_mem _⟩

theorem sosDerives_add {p₁ p₂ : MvPolynomial (Literal ι) ℝ}
    (h₁ : SOSDerives Q S p₁) (h₂ : SOSDerives Q S p₂) : SOSDerives Q S (p₁ + p₂) := by
  rw [sosDerives_iff] at h₁ h₂ ⊢
  obtain ⟨π₁, hπ₁⟩ := h₁
  obtain ⟨π₂, hπ₂⟩ := h₂
  rw [SOSProof.over_iff] at hπ₁ hπ₂
  refine ⟨⟨π₁.squares ++ π₂.squares,
    fun q => π₁.lifts q + π₂.lifts q,
    fun i => π₁.boolLifts i + π₂.boolLifts i,
    fun i => π₁.compLifts i + π₂.compLifts i, ?_⟩, ?_⟩
  · have h1 := π₁.eq
    have h2 := π₂.eq
    rw [List.map_append, List.sum_append]
    have hQ : ∑ q ∈ Q, (π₁.lifts q + π₂.lifts q) * q =
        ∑ q ∈ Q, π₁.lifts q * q + ∑ q ∈ Q, π₂.lifts q * q := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => add_mul _ _ _
    have hI : ∑ i : ι, ((π₁.boolLifts i + π₂.boolLifts i) * posBoolAxiom i +
        (π₁.compLifts i + π₂.compLifts i) * twinCompAxiom i) =
        ∑ i : ι, (π₁.boolLifts i * posBoolAxiom i + π₁.compLifts i * twinCompAxiom i) +
        ∑ i : ι, (π₂.boolLifts i * posBoolAxiom i + π₂.compLifts i * twinCompAxiom i) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hQ, hI]
    linear_combination h1 + h2
  · rw [SOSProof.over_iff]
    refine ⟨fun r hr => ?_, fun q hq => Submodule.add_mem _ (hπ₁.2 q hq) (hπ₂.2 q hq)⟩
    rcases List.mem_append.1 hr with hr | hr
    · exact hπ₁.1 r hr
    · exact hπ₂.1 r hr

theorem sosDerives_smul {c : ℝ} (hc : 0 ≤ c) {p : MvPolynomial (Literal ι) ℝ}
    (h : SOSDerives Q S p) : SOSDerives Q S (c • p) := by
  rw [sosDerives_iff] at h ⊢
  obtain ⟨π, hπ⟩ := h
  rw [SOSProof.over_iff] at hπ
  let s : ℝ := Real.sqrt c
  have hs : s ^ 2 = c := Real.sq_sqrt hc
  refine ⟨⟨π.squares.map fun r => C s * r,
    fun q => C c * π.lifts q,
    fun i => C c * π.boolLifts i,
    fun i => C c * π.compLifts i, ?_⟩, ?_⟩
  · have hpi := π.eq
    rw [Algebra.smul_def, algebraMap_eq]
    have hsq : ((π.squares.map fun r => C s * r).map (· ^ 2)).sum =
        C c * (π.squares.map (· ^ 2)).sum := by
      induction π.squares with
      | nil => simp
      | cons r rs ihr =>
        simp only [List.map_cons, List.sum_cons, mul_pow, ← map_pow, hs, ihr, mul_add]
    have hQ : ∑ q ∈ Q, C c * π.lifts q * q = C c * ∑ q ∈ Q, π.lifts q * q := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have hI : ∑ i : ι, (C c * π.boolLifts i * posBoolAxiom i +
        C c * π.compLifts i * twinCompAxiom i) =
        C c * ∑ i : ι, (π.boolLifts i * posBoolAxiom i + π.compLifts i * twinCompAxiom i) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hsq, hQ, hI]
    linear_combination C c * hpi
  · rw [SOSProof.over_iff]
    refine ⟨fun r hr => ?_, fun q hq => by
      dsimp only; rw [C_mul']; exact Submodule.smul_mem _ c (hπ.2 q hq)⟩
    obtain ⟨r₀, hr₀, rfl⟩ := List.mem_map.1 hr
    rw [C_mul']
    exact Submodule.smul_mem _ s (hπ.1 r₀ hr₀)

theorem sosDerives_mono_Q (hQ : Q ⊆ Q') {p : MvPolynomial (Literal ι) ℝ}
    (h : SOSDerives Q S p) : SOSDerives Q' S p := by
  classical
  rw [sosDerives_iff] at h ⊢
  obtain ⟨π, hπ⟩ := h
  rw [SOSProof.over_iff] at hπ
  refine ⟨⟨π.squares, fun q => if q ∈ Q then π.lifts q else 0, π.boolLifts, π.compLifts, ?_⟩, ?_⟩
  · have hpi := π.eq
    have hQeq : ∑ q ∈ Q', (if q ∈ Q then π.lifts q else 0) * q = ∑ q ∈ Q, π.lifts q * q := by
      calc ∑ q ∈ Q', (if q ∈ Q then π.lifts q else 0) * q
          = ∑ q ∈ Q', if q ∈ Q then π.lifts q * q else 0 :=
            Finset.sum_congr rfl fun q _ => by split_ifs <;> simp
        _ = ∑ q ∈ Q, π.lifts q * q := by
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hQ]
    rw [hQeq]
    exact hpi
  · rw [SOSProof.over_iff]
    refine ⟨hπ.1, fun q _ => ?_⟩
    dsimp only
    split_ifs with hq
    · exact hπ.2 q hq
    · exact Submodule.zero_mem _

theorem sosDerives_of_mem_twinBoolIdeal {p : MvPolynomial (Literal ι) ℝ}
    (hp : p ∈ twinBoolIdeal ι ℝ) : SOSDerives Q S p := by
  rw [sosDerives_iff]
  obtain ⟨u, v, rfl⟩ := mem_twinBoolIdeal_iff.1 hp
  refine ⟨⟨[], fun _ => 0, u, v, by simp⟩, ?_⟩
  rw [SOSProof.over_iff]
  exact ⟨by simp, fun _ _ => Submodule.zero_mem _⟩

theorem sosDerives_sq {r : MvPolynomial (Literal ι) ℝ} (hr : r ∈ polySpan ℝ S) :
    SOSDerives Q S (r ^ 2) := by
  rw [sosDerives_iff]
  refine ⟨⟨[r], fun _ => 0, fun _ => 0, fun _ => 0, by simp⟩, ?_⟩
  rw [SOSProof.over_iff]
  exact ⟨fun r' hr' => (List.mem_singleton.1 hr') ▸ hr, fun _ _ => Submodule.zero_mem _⟩

theorem sosDerives_mul_axiom {q t : MvPolynomial (Literal ι) ℝ} (hq : q ∈ Q)
    (ht : t ∈ polySpan ℝ S) : SOSDerives Q S (t * q) := by
  classical
  rw [sosDerives_iff]
  refine ⟨⟨[], fun q' => if q' = q then t else 0, fun _ => 0, fun _ => 0, ?_⟩, ?_⟩
  · simp [hq]
  · rw [SOSProof.over_iff]
    refine ⟨by simp, fun q' _ => ?_⟩
    dsimp only
    split_ifs
    · exact ht
    · exact Submodule.zero_mem _

theorem sosDerives_sum {α : Type*} (t : Finset α) (f : α → MvPolynomial (Literal ι) ℝ)
    (hf : ∀ a ∈ t, SOSDerives Q S (f a)) : SOSDerives Q S (∑ a ∈ t, f a) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using sosDerives_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact sosDerives_add (hf a (Finset.mem_insert_self a s))
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

end SOSDerivesAlgebra

/-! ### Finite Dimensionality of `ℝ[S]` -/

/-- `polySpan ℝ T` is finite-dimensional over `ℝ` for every finite monomial set `T`. -/
theorem finiteDimensional_polySpan {σ : Type*} (T : Finset (Monomial σ)) :
    FiniteDimensional ℝ (polySpan ℝ T) := by
  let f : (T → ℝ) →ₗ[ℝ] MvPolynomial σ ℝ :=
    { toFun := fun c => ∑ m : T, C (c m) * monomial m.1 1
      map_add' := fun c₁ c₂ => by
        simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun r c => by
        simp only [Pi.smul_apply, smul_eq_mul, map_mul, RingHom.id_apply, mul_assoc,
          ← Finset.mul_sum, Algebra.smul_def, algebraMap_eq] }
  have hle : polySpan ℝ T ≤ LinearMap.range f := by
    intro p hp
    refine ⟨fun m => p.coeff m.1, ?_⟩
    change ∑ m : T, C (p.coeff m.1) * monomial m.1 1 = p
    rw [Finset.univ_eq_attach, Finset.sum_attach (f := fun m => C (p.coeff m) * monomial m 1)]
    conv_rhs => rw [p.as_sum]
    rw [← Finset.sum_subset (mem_polySpan.1 hp)]
    · refine Finset.sum_congr rfl fun m _ => ?_
      rw [C_mul_monomial, mul_one]
    · intro m _ hm
      rw [MvPolynomial.notMem_support_iff.1 hm, map_zero, zero_mul]
  exact Submodule.finiteDimensional_of_le hle

/-! ### Definition 1: `S`-Pseudoexpectations -/

/-- **Definition 1** (`ArXiv_Version.tex:262-268`): An `S`-pseudoexpectation for `Q` is a linear
functional `E : ℝ[S^2] → ℝ` satisfying `E(1) = 1` and `E(p) ≥ 0` whenever `Q ⊢_S p ≥ 0`. -/
structure SPseudoExpectation (Q : Finset (MvPolynomial (Literal ι) ℝ))
    (S : Finset (Monomial (Literal ι))) where
  /-- The underlying linear functional `E : ℝ[S^2] → ℝ`. -/
  toLinearMap : polySpan ℝ (monomialProd S) →ₗ[ℝ] ℝ
  /-- Normalization `E(1) = 1`. -/
  map_one : ∀ h1 : (1 : MvPolynomial (Literal ι) ℝ) ∈ polySpan ℝ (monomialProd S),
    toLinearMap ⟨1, h1⟩ = 1
  /-- Positivity on polynomials provably non-negative from `Q` over `S`. -/
  map_nonneg : ∀ p : polySpan ℝ (monomialProd S), SOSDerives Q S p.1 → 0 ≤ toLinearMap p

namespace SPseudoExpectation

variable {Q : Finset (MvPolynomial (Literal ι) ℝ)} {S : Finset (Monomial (Literal ι))}

/-- Evaluate an `S`-pseudoexpectation on a polynomial in `ℝ[S^2]`. -/
def eval (E : SPseudoExpectation Q S) (p : MvPolynomial (Literal ι) ℝ)
    (hp : p ∈ polySpan ℝ (monomialProd S)) : ℝ :=
  E.toLinearMap ⟨p, hp⟩

theorem eval_eq (E : SPseudoExpectation Q S) (p : MvPolynomial (Literal ι) ℝ)
    (hp : p ∈ polySpan ℝ (monomialProd S)) :
    E.eval p hp = E.toLinearMap ⟨p, hp⟩ := by rfl

theorem eval_eq_zero_of_both_derives (E : SPseudoExpectation Q S) {p : MvPolynomial (Literal ι) ℝ}
    (hp : p ∈ polySpan ℝ (monomialProd S)) (hpos : SOSDerives Q S p)
    (hneg : SOSDerives Q S (-p)) : E.eval p hp = 0 := by
  rw [eval_eq]
  have h1 : 0 ≤ E.toLinearMap ⟨p, hp⟩ := E.map_nonneg ⟨p, hp⟩ hpos
  have h2 : 0 ≤ E.toLinearMap ⟨-p, Submodule.neg_mem _ hp⟩ :=
    E.map_nonneg ⟨-p, Submodule.neg_mem _ hp⟩ hneg
  have hneg_eq : E.toLinearMap ⟨-p, Submodule.neg_mem _ hp⟩ = -E.toLinearMap ⟨p, hp⟩ := by
    change E.toLinearMap (-⟨p, hp⟩) = -E.toLinearMap ⟨p, hp⟩
    exact map_neg E.toLinearMap _
  rw [hneg_eq] at h2
  exact le_antisymm (by linarith) h1

theorem eval_eq_zero_of_mem_twinBoolIdeal (E : SPseudoExpectation Q S)
    {p : MvPolynomial (Literal ι) ℝ} (hp : p ∈ polySpan ℝ (monomialProd S))
    (hI : p ∈ twinBoolIdeal ι ℝ) : E.eval p hp = 0 :=
  E.eval_eq_zero_of_both_derives hp (sosDerives_of_mem_twinBoolIdeal hI)
    (sosDerives_of_mem_twinBoolIdeal (Submodule.neg_mem _ hI))

theorem eval_mul_axiom_eq_zero (E : SPseudoExpectation Q S) {q t : MvPolynomial (Literal ι) ℝ}
    (hq : q ∈ Q) (ht : t ∈ polySpan ℝ S) (htq : t * q ∈ polySpan ℝ (monomialProd S)) :
    E.eval (t * q) htq = 0 :=
  E.eval_eq_zero_of_both_derives htq (sosDerives_mul_axiom hq ht)
    (by
      rw [← neg_mul]
      exact sosDerives_mul_axiom hq (Submodule.neg_mem _ ht))

theorem eval_sq_nonneg (E : SPseudoExpectation Q S) {r : MvPolynomial (Literal ι) ℝ}
    (hr : r ∈ polySpan ℝ S) :
    0 ≤ E.eval (r ^ 2) (sq_mem_polySpan_monomialProd hr) :=
  E.map_nonneg ⟨r ^ 2, sq_mem_polySpan_monomialProd hr⟩ (sosDerives_sq hr)

/-- For every monomial `m ∈ S`, `0 ≤ E(m) ≤ 1` (assuming `1 ∈ S`). -/
theorem eval_monomial_mem_Icc (E : SPseudoExpectation Q S) (h0 : (0 : Monomial (Literal ι)) ∈ S)
    {m : Monomial (Literal ι)} (hm : m ∈ S) :
    0 ≤ E.eval (monomial m 1) (monomial_mem_polySpan (subset_monomialProd_of_zero_mem h0 hm) 1) ∧
    E.eval (monomial m 1)
      (monomial_mem_polySpan (subset_monomialProd_of_zero_mem h0 hm) 1) ≤ 1 := by
  rw [eval_eq]
  have hmS : monomial m (1 : ℝ) ∈ polySpan ℝ S := monomial_mem_polySpan hm 1
  have h1S : (1 : MvPolynomial (Literal ι) ℝ) ∈ polySpan ℝ S := one_mem_polySpan h0
  have h1mS : 1 - monomial m (1 : ℝ) ∈ polySpan ℝ S := Submodule.sub_mem _ h1S hmS
  have hI : (monomial m (1 : ℝ)) ^ 2 - monomial m 1 ∈ twinBoolIdeal ι ℝ :=
    monomial_sq_sub_self_mem_twinBoolIdeal m
  have hpos : SOSDerives Q S (monomial m 1) := by
    have heq : (monomial m (1 : ℝ)) = (monomial m 1) ^ 2 + (-((monomial m 1) ^ 2 - monomial m 1)) :=
      by ring
    rw [heq]
    exact sosDerives_add (sosDerives_sq hmS)
      (sosDerives_of_mem_twinBoolIdeal (Submodule.neg_mem _ hI))
  have hle1 : SOSDerives Q S (1 - monomial m 1) := by
    have heq : (1 : MvPolynomial (Literal ι) ℝ) - monomial m 1 =
        (1 - monomial m 1) ^ 2 + (-((monomial m 1) ^ 2 - monomial m 1)) := by ring
    rw [heq]
    exact sosDerives_add (sosDerives_sq h1mS)
      (sosDerives_of_mem_twinBoolIdeal (Submodule.neg_mem _ hI))
  have hlow := E.map_nonneg ⟨monomial m 1,
    monomial_mem_polySpan (subset_monomialProd_of_zero_mem h0 hm) 1⟩ hpos
  have hsub : (1 : MvPolynomial (Literal ι) ℝ) - monomial m 1 ∈ polySpan ℝ (monomialProd S) :=
    Submodule.sub_mem _ (one_mem_polySpan (zero_mem_monomialProd h0))
      (monomial_mem_polySpan (subset_monomialProd_of_zero_mem h0 hm) 1)
  have hhigh := E.map_nonneg ⟨1 - monomial m 1, hsub⟩ hle1
  have hsub_eq : E.toLinearMap ⟨1 - monomial m 1, hsub⟩ =
      E.toLinearMap ⟨1, one_mem_polySpan (zero_mem_monomialProd h0)⟩ -
      E.toLinearMap ⟨monomial m 1,
        monomial_mem_polySpan (subset_monomialProd_of_zero_mem h0 hm) 1⟩ := by
    have : (⟨1 - monomial m 1, hsub⟩ : polySpan ℝ (monomialProd S)) =
        ⟨1, one_mem_polySpan (zero_mem_monomialProd h0)⟩ -
        ⟨monomial m 1, monomial_mem_polySpan (subset_monomialProd_of_zero_mem h0 hm) 1⟩ := by
      ext; rfl
    rw [this, map_sub]
  rw [hsub_eq, E.map_one] at hhigh
  exact ⟨hlow, by linarith⟩

/-- The moment matrix `(E(m₁ m₂))_{m₁, m₂ ∈ S}` of an `S`-pseudoexpectation is positive
semidefinite. -/
theorem gram_posSemidef (E : SPseudoExpectation Q S) :
    Matrix.PosSemidef (fun m₁ m₂ : S =>
      E.eval (monomial (m₁.1 + m₂.1) 1) (monomial_mem_polySpan (add_mem_monomialProd m₁.2 m₂.2) 1))
    := by
  classical
  let M : Matrix S S ℝ := fun m₁ m₂ =>
    E.eval (monomial (m₁.1 + m₂.1) 1) (monomial_mem_polySpan (add_mem_monomialProd m₁.2 m₂.2) 1)
  refine ⟨?_, fun x => ?_⟩
  · change Matrix.conjTranspose M = M
    ext m₁ m₂
    rw [Matrix.conjTranspose_apply, star_trivial]
    simp only [M, eval_eq]
    congr 1
    apply Subtype.ext
    simp [add_comm]
  · let r : MvPolynomial (Literal ι) ℝ := ∑ m : S, C (x m) * monomial m.1 1
    have hr : r ∈ polySpan ℝ S := Submodule.sum_mem _ fun m _ => by
      rw [C_mul']; exact Submodule.smul_mem _ (x m) (monomial_mem_polySpan m.2 1)
    have hsq : r ^ 2 = ∑ m₁ : S, ∑ m₂ : S, C (x m₁ * x m₂) * monomial (m₁.1 + m₂.1) 1 := by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m₂ _ => ?_
      rw [map_mul]
      calc C (x m₁) * monomial m₁.1 (1 : ℝ) * (C (x m₂) * monomial m₂.1 1)
          = (C (x m₁) * C (x m₂)) * (monomial m₁.1 1 * monomial m₂.1 1) := by ring
        _ = C (x m₁) * C (x m₂) * monomial (m₁.1 + m₂.1) 1 := by
            rw [MvPolynomial.monomial_mul_monomial, mul_one]
    have hnn := E.eval_sq_nonneg hr
    have heval : E.eval (r ^ 2) (sq_mem_polySpan_monomialProd hr) =
        ∑ m₁ : S, ∑ m₂ : S, x m₁ * M m₁ m₂ * x m₂ := by
      have heq_sub : (⟨r ^ 2, sq_mem_polySpan_monomialProd hr⟩ : polySpan ℝ (monomialProd S)) =
          ∑ m₁ : S, ∑ m₂ : S, (x m₁ * x m₂) •
            (⟨monomial (m₁.1 + m₂.1) 1,
              monomial_mem_polySpan (add_mem_monomialProd m₁.2 m₂.2) 1⟩ :
              polySpan ℝ (monomialProd S)) := by
        ext
        simp only [hsq, Submodule.coe_sum, SetLike.val_smul, Algebra.smul_def, algebraMap_eq]
      rw [eval_eq, heq_sub, map_sum]
      refine Finset.sum_congr rfl fun m₁ _ => ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun m₂ _ => ?_
      rw [map_smul, smul_eq_mul]
      simp only [M, eval_eq]
      ring
    rw [heval] at hnn
    have hfinsupp : (x.sum fun m₁ x₁ => x.sum fun m₂ x₂ => star x₁ * M m₁ m₂ * x₂) =
        ∑ m₁ : S, ∑ m₂ : S, x m₁ * M m₁ m₂ * x m₂ := by
      rw [Finsupp.sum_fintype _ _ (by simp)]
      refine Finset.sum_congr rfl fun m₁ _ => ?_
      rw [Finsupp.sum_fintype _ _ (by simp)]
      refine Finset.sum_congr rfl fun m₂ _ => ?_
      simp
    rw [hfinsupp]
    exact hnn

end SPseudoExpectation

/-! ### Lemma 1 (`key-lemma`): Archimedian Upper Bound Over `S` -/

private theorem exists_nonneg_sosDerives_single_monomial {S : Finset (Monomial (Literal ι))}
    (h0 : (0 : Monomial (Literal ι)) ∈ S) {m : Monomial (Literal ι)} (hm : m ∈ S) (a : ℝ) :
    ∃ b : ℝ, 0 ≤ b ∧ SOSDerives (∅ : Finset (MvPolynomial (Literal ι) ℝ)) S
      (C b - C a * monomial m 1) := by
  have hmS : monomial m (1 : ℝ) ∈ polySpan ℝ S := monomial_mem_polySpan hm 1
  have h1S : (1 : MvPolynomial (Literal ι) ℝ) ∈ polySpan ℝ S := one_mem_polySpan h0
  have hI : (monomial m (1 : ℝ)) ^ 2 - monomial m 1 ∈ twinBoolIdeal ι ℝ :=
    monomial_sq_sub_self_mem_twinBoolIdeal m
  rcases le_or_gt a 0 with ha | ha
  · refine ⟨0, le_rfl, ?_⟩
    have heq : C (0 : ℝ) - C a * monomial m 1 =
        (-a) • (monomial m 1) ^ 2 + C a * ((monomial m 1) ^ 2 - monomial m 1) := by
      rw [Algebra.smul_def, algebraMap_eq, map_neg, map_zero]
      ring
    rw [heq]
    exact sosDerives_add (sosDerives_smul (by linarith) (sosDerives_sq hmS))
      (sosDerives_of_mem_twinBoolIdeal (Ideal.mul_mem_left _ _ hI))
  · refine ⟨a, ha.le, ?_⟩
    have heq : C a - C a * monomial m 1 =
        a • (1 - monomial m 1) ^ 2 + C (-a) * ((monomial m 1) ^ 2 - monomial m 1) := by
      rw [Algebra.smul_def, algebraMap_eq, map_neg]
      ring
    rw [heq]
    exact sosDerives_add (sosDerives_smul ha.le (sosDerives_sq (Submodule.sub_mem _ h1S hmS)))
      (sosDerives_of_mem_twinBoolIdeal (Ideal.mul_mem_left _ _ hI))

private theorem exists_nonneg_sosDerives_prod_monomial {S : Finset (Monomial (Literal ι))}
    (h0 : (0 : Monomial (Literal ι)) ∈ S) {m₁ m₂ : Monomial (Literal ι)}
    (h₁ : m₁ ∈ S) (h₂ : m₂ ∈ S) (a : ℝ) :
    ∃ b : ℝ, 0 ≤ b ∧ SOSDerives (∅ : Finset (MvPolynomial (Literal ι) ℝ)) S
      (C b - C a * monomial (m₁ + m₂) 1) := by
  have hm₁ : monomial m₁ (1 : ℝ) ∈ polySpan ℝ S := monomial_mem_polySpan h₁ 1
  have hm₂ : monomial m₂ (1 : ℝ) ∈ polySpan ℝ S := monomial_mem_polySpan h₂ 1
  have hI₁ : (monomial m₁ (1 : ℝ)) ^ 2 - monomial m₁ 1 ∈ twinBoolIdeal ι ℝ :=
    monomial_sq_sub_self_mem_twinBoolIdeal m₁
  have hI₂ : (monomial m₂ (1 : ℝ)) ^ 2 - monomial m₂ 1 ∈ twinBoolIdeal ι ℝ :=
    monomial_sq_sub_self_mem_twinBoolIdeal m₂
  have hmul : monomial m₁ (1 : ℝ) * monomial m₂ 1 = monomial (m₁ + m₂) 1 := by
    rw [MvPolynomial.monomial_mul_monomial, mul_one]
  have hhalf : (C ((2 : ℝ)⁻¹) * 2 : MvPolynomial (Literal ι) ℝ) = 1 := by
    rw [← map_ofNat C 2, ← map_mul]; norm_num
  rcases le_or_gt a 0 with ha | ha
  · obtain ⟨b₁, hb₁, hd₁⟩ := exists_nonneg_sosDerives_single_monomial h0 h₁ (-a)
    obtain ⟨b₂, hb₂, hd₂⟩ := exists_nonneg_sosDerives_single_monomial h0 h₂ (-a)
    refine ⟨(b₁ + b₂) / 2, by linarith, ?_⟩
    have hcore : SOSDerives (∅ : Finset (MvPolynomial (Literal ι) ℝ)) S
        (C (-a) * monomial m₁ 1 + C (-a) * monomial m₂ 1 - C (2 * a) * monomial (m₁ + m₂) 1) := by
      have heq : C (-a) * monomial m₁ 1 + C (-a) * monomial m₂ 1 -
          C (2 * a) * monomial (m₁ + m₂) 1 =
          (-a) • (monomial m₁ 1 + monomial m₂ 1) ^ 2 +
            (C a * ((monomial m₁ 1) ^ 2 - monomial m₁ 1) +
             C a * ((monomial m₂ 1) ^ 2 - monomial m₂ 1)) := by
        rw [Algebra.smul_def, algebraMap_eq, ← hmul, map_neg, map_mul, map_ofNat]
        ring
      rw [heq]
      exact sosDerives_add
        (sosDerives_smul (by linarith) (sosDerives_sq (Submodule.add_mem _ hm₁ hm₂)))
        (sosDerives_of_mem_twinBoolIdeal
          (Ideal.add_mem _ (Ideal.mul_mem_left _ _ hI₁) (Ideal.mul_mem_left _ _ hI₂)))
    have hsum := sosDerives_add (sosDerives_add hd₁ hd₂) hcore
    have hscaled := sosDerives_smul (c := (2 : ℝ)⁻¹) (by positivity) hsum
    have heq : (2 : ℝ)⁻¹ • ((C b₁ - C (-a) * monomial m₁ 1) + (C b₂ - C (-a) * monomial m₂ 1) +
        (C (-a) * monomial m₁ 1 + C (-a) * monomial m₂ 1 - C (2 * a) * monomial (m₁ + m₂) 1)) =
        C ((b₁ + b₂) / 2) - C a * monomial (m₁ + m₂) 1 := by
      simp only [Algebra.smul_def, algebraMap_eq, div_eq_mul_inv, map_mul, map_add, map_neg,
        map_ofNat]
      linear_combination (-C a * monomial (m₁ + m₂) 1) * hhalf
    rwa [heq] at hscaled
  · obtain ⟨b₁, hb₁, hd₁⟩ := exists_nonneg_sosDerives_single_monomial h0 h₁ a
    obtain ⟨b₂, hb₂, hd₂⟩ := exists_nonneg_sosDerives_single_monomial h0 h₂ a
    refine ⟨(b₁ + b₂) / 2, by linarith, ?_⟩
    have hcore : SOSDerives (∅ : Finset (MvPolynomial (Literal ι) ℝ)) S
        (C a * monomial m₁ 1 + C a * monomial m₂ 1 - C (2 * a) * monomial (m₁ + m₂) 1) := by
      have heq : C a * monomial m₁ 1 + C a * monomial m₂ 1 -
          C (2 * a) * monomial (m₁ + m₂) 1 =
          a • (monomial m₁ 1 - monomial m₂ 1) ^ 2 +
            (C (-a) * ((monomial m₁ 1) ^ 2 - monomial m₁ 1) +
             C (-a) * ((monomial m₂ 1) ^ 2 - monomial m₂ 1)) := by
        rw [Algebra.smul_def, algebraMap_eq, ← hmul, map_neg, map_mul, map_ofNat]
        ring
      rw [heq]
      exact sosDerives_add
        (sosDerives_smul ha.le (sosDerives_sq (Submodule.sub_mem _ hm₁ hm₂)))
        (sosDerives_of_mem_twinBoolIdeal
          (Ideal.add_mem _ (Ideal.mul_mem_left _ _ hI₁) (Ideal.mul_mem_left _ _ hI₂)))
    have hsum := sosDerives_add (sosDerives_add hd₁ hd₂) hcore
    have hscaled := sosDerives_smul (c := (2 : ℝ)⁻¹) (by positivity) hsum
    have heq : (2 : ℝ)⁻¹ • ((C b₁ - C a * monomial m₁ 1) + (C b₂ - C a * monomial m₂ 1) +
        (C a * monomial m₁ 1 + C a * monomial m₂ 1 - C (2 * a) * monomial (m₁ + m₂) 1)) =
        C ((b₁ + b₂) / 2) - C a * monomial (m₁ + m₂) 1 := by
      simp only [Algebra.smul_def, algebraMap_eq, div_eq_mul_inv, map_mul, map_add, map_ofNat]
      linear_combination (-C a * monomial (m₁ + m₂) 1) * hhalf
    rwa [heq] at hscaled

/-- **Lemma 1** (`ArXiv_Version.tex:275-286`, ``): For any `p ∈ ℝ[S^2]` (where
`1 ∈ S`), there exists `r ≥ 0` such that `∅ ⊢_S r ≥ p`. -/
theorem exists_nonneg_sosDerives_sub {S : Finset (Monomial (Literal ι))}
    (h0 : (0 : Monomial (Literal ι)) ∈ S) {p : MvPolynomial (Literal ι) ℝ}
    (hp : p ∈ polySpan ℝ (monomialProd S)) :
    ∃ r : ℝ, 0 ≤ r ∧ SOSDerives (∅ : Finset (MvPolynomial (Literal ι) ℝ)) S (C r - p) := by
  classical
  have hterm : ∀ m ∈ p.support, ∃ b : ℝ, 0 ≤ b ∧
      SOSDerives (∅ : Finset (MvPolynomial (Literal ι) ℝ)) S
        (C b - C (p.coeff m) * monomial m 1) := by
    intro m hm
    obtain ⟨m₁, hm₁, m₂, hm₂, rfl⟩ := mem_monomialProd.1 (mem_polySpan.1 hp hm)
    exact exists_nonneg_sosDerives_prod_monomial h0 hm₁ hm₂ (p.coeff (m₁ + m₂))
  choose b hb hder using hterm
  refine ⟨∑ m ∈ p.support.attach, b m.1 m.2, Finset.sum_nonneg fun m _ => hb m.1 m.2, ?_⟩
  have hsum := sosDerives_sum p.support.attach
    (fun m => C (b m.1 m.2) - C (p.coeff m.1) * monomial m.1 1)
    (fun m _ => hder m.1 m.2)
  have heq : (∑ m ∈ p.support.attach, (C (b m.1 m.2) - C (p.coeff m.1) * monomial m.1 1)) =
      C (∑ m ∈ p.support.attach, b m.1 m.2) - p := by
    rw [Finset.sum_sub_distrib, map_sum]
    congr 1
    rw [Finset.sum_attach (f := fun m => C (p.coeff m) * monomial m 1)]
    conv_rhs => rw [p.as_sum]
    exact Finset.sum_congr rfl fun m _ => by rw [C_mul_monomial, mul_one]
  rwa [heq] at hsum

/-! ### Theorem 2 (`soundnesscompleteness`): Soundness and Completeness -/

/-- **Theorem 2 (Soundness and Completeness)** (`ArXiv_Version.tex:290-302`,
``): Let `S` be a finite set of monomials containing `1`. Then there
is no SOS refutation of `Q` over `S` if and only if there exists an `S`-pseudoexpectation for
`Q`. -/
theorem not_sosRefutableOver_iff_nonempty_sPseudoExpectation
    {Q : Finset (MvPolynomial (Literal ι) ℝ)} {S : Finset (Monomial (Literal ι))}
    (h0 : (0 : Monomial (Literal ι)) ∈ S) :
    ¬ SOSRefutableOver Q S ↔ Nonempty (SPseudoExpectation Q S) := by
  have h1S2 : (1 : MvPolynomial (Literal ι) ℝ) ∈ polySpan ℝ (monomialProd S) :=
    one_mem_polySpan (zero_mem_monomialProd h0)
  have hneg1S2 : (-1 : MvPolynomial (Literal ι) ℝ) ∈ polySpan ℝ (monomialProd S) :=
    Submodule.neg_mem _ h1S2
  constructor
  · intro hno
    have : FiniteDimensional ℝ (polySpan ℝ (monomialProd S)) :=
      finiteDimensional_polySpan (monomialProd S)
    let Cone : Set (polySpan ℝ (monomialProd S)) := {p | SOSDerives Q S p.1}
    let D : Set (polySpan ℝ (monomialProd S)) := {⟨-1, hneg1S2⟩}
    have hC0 : (0 : polySpan ℝ (monomialProd S)) ∈ Cone := sosDerives_zero
    have hCadd : ∀ ⦃x y : polySpan ℝ (monomialProd S)⦄, x ∈ Cone → y ∈ Cone → x + y ∈ Cone :=
      fun _ _ hx hy => sosDerives_add hx hy
    have hCsmul : ∀ ⦃t : ℝ⦄ ⦃x : polySpan ℝ (monomialProd S)⦄, 0 ≤ t → x ∈ Cone → t • x ∈ Cone :=
      fun _ _ ht hx => sosDerives_smul ht hx
    have hdisj : Disjoint Cone D := by
      rw [Set.disjoint_singleton_right]
      exact fun h => hno (sosRefutableOver_iff.2 h)
    obtain ⟨L, hLne, hLC, hLD⟩ := exists_linearMap_separating_cone_convex hC0 hCadd hCsmul
      (convex_singleton _) (Set.singleton_nonempty _) hdisj
    have hL1_nonneg : 0 ≤ L ⟨1, h1S2⟩ := by
      have hneg : L ⟨-1, hneg1S2⟩ ≤ 0 := hLD ⟨-1, hneg1S2⟩ (Set.mem_singleton _)
      have hneg_eq : (⟨-1, hneg1S2⟩ : polySpan ℝ (monomialProd S)) = -⟨1, h1S2⟩ := by ext; rfl
      rw [hneg_eq, map_neg] at hneg
      linarith
    have hL1_pos : 0 < L ⟨1, h1S2⟩ := by
      rcases lt_or_eq_of_le hL1_nonneg with hpos | heq0
      · exact hpos
      · exfalso
        apply hLne
        ext p
        simp only [LinearMap.zero_apply]
        obtain ⟨r₁, hr₁, hd₁⟩ := exists_nonneg_sosDerives_sub h0 p.2
        obtain ⟨r₂, hr₂, hd₂⟩ := exists_nonneg_sosDerives_sub h0 (Submodule.neg_mem _ p.2)
        have h1 : 0 ≤ L (r₁ • ⟨1, h1S2⟩ - p) := by
          have hmem : (r₁ • ⟨1, h1S2⟩ - p : polySpan ℝ (monomialProd S)) ∈ Cone := by
            change SOSDerives Q S (r₁ • (1 : MvPolynomial (Literal ι) ℝ) - p.1)
            rw [Algebra.smul_def, algebraMap_eq, mul_one]
            exact sosDerives_mono_Q (Finset.empty_subset Q) hd₁
          exact hLC _ hmem
        have h2 : 0 ≤ L (r₂ • ⟨1, h1S2⟩ + p) := by
          have hmem : (r₂ • ⟨1, h1S2⟩ + p : polySpan ℝ (monomialProd S)) ∈ Cone := by
            change SOSDerives Q S (r₂ • (1 : MvPolynomial (Literal ι) ℝ) + p.1)
            rw [Algebra.smul_def, algebraMap_eq, mul_one, ← sub_neg_eq_add]
            exact sosDerives_mono_Q (Finset.empty_subset Q) hd₂
          exact hLC _ hmem
        rw [map_sub, map_smul, ← heq0, smul_zero, zero_sub] at h1
        rw [map_add, map_smul, ← heq0, smul_zero, zero_add] at h2
        linarith
    refine ⟨⟨(L ⟨1, h1S2⟩)⁻¹ • L, fun h1' => ?_, fun p hp => ?_⟩⟩
    · simp only [LinearMap.smul_apply, smul_eq_mul]
      exact inv_mul_cancel₀ hL1_pos.ne'
    · simp only [LinearMap.smul_apply, smul_eq_mul]
      exact mul_nonneg (inv_nonneg.2 hL1_pos.le) (hLC p hp)
  · rintro ⟨E⟩ href
    have hnn : 0 ≤ E.toLinearMap ⟨-1, hneg1S2⟩ :=
      E.map_nonneg ⟨-1, hneg1S2⟩ (sosRefutableOver_iff.1 href)
    have hneg_eq : (⟨-1, hneg1S2⟩ : polySpan ℝ (monomialProd S)) = -⟨1, h1S2⟩ := by ext; rfl
    rw [hneg_eq, map_neg, E.map_one h1S2] at hnn
    linarith

end Papers.arxiv_2105_07525
