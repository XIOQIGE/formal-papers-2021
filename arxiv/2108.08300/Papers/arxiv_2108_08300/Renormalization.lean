module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José Manuel Rodríguez Caballero,
   "Renormalized Wolfram model exhibiting non-relativistic quantum behavior", arXiv:2108.08300
   (v1), https://arxiv.org/abs/2108.08300. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
public import Mathlib.Data.Multiset.Filter
public import Mathlib.Data.Multiset.Replicate
public import Papers.arxiv_2108_08300.WolframModel
public import TauCeti.LinearAlgebra.Matrix.Pauli
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Renormalization of the Wolfram Model

This module formalizes Section 3 and Figure 2 (`pic2.png`) of
`JMRCaballero.tex` (`arXiv:2108.08300v1`), defining the
coarse-graining map from words over $\{a_0, \dots, a_K\}$ into $\mathbb{C}^2$, the Pauli-$x$
Hamiltonian, the renormalized multiway rule $\omega$, the renormalized multiway levels, and the
template vectors $|T_k\rangle$.

## Main declarations

- `Papers.arxiv_2108_08300.ket`, `Papers.arxiv_2108_08300.ket0`,
  `Papers.arxiv_2108_08300.ket1`: computational basis vectors of `Fin 2 → ℂ`.
- `Papers.arxiv_2108_08300.pauliX`: the Pauli-$x$ matrix via `TauCeti.pauli ![1, 0, 0]`.
- `Papers.arxiv_2108_08300.countLast`, `Papers.arxiv_2108_08300.coarseGrain`:
  coarse-graining of Wolfram model words into `Fin 2 → ℂ`.
- `Papers.arxiv_2108_08300.ruleKeep0`, `Papers.arxiv_2108_08300.ruleKeep1`,
  `Papers.arxiv_2108_08300.ruleFlip01`, `Papers.arxiv_2108_08300.ruleFlip10`,
  `Papers.arxiv_2108_08300.renormRuleMultiset`: the renormalized rule multiset $\omega$.
- `Papers.arxiv_2108_08300.renormStep`, `Papers.arxiv_2108_08300.renormLevel`,
  `Papers.arxiv_2108_08300.renormStep_coarseGrain`,
  `Papers.arxiv_2108_08300.renormLevel_eq_map_coarseGrain`: commutation of coarse-graining
  with Wolfram model evolution and level cardinality `(K + 1) ^ k`.
- `Papers.arxiv_2108_08300.template`, `Papers.arxiv_2108_08300.template_eq_pow_mulVec`,
  `Papers.arxiv_2108_08300.template_eq_inv_pow_mulVec`: the $k$-th template $|T_k\rangle$
  and its matrix-power representations.

## Source correspondence

- `JMRCaballero.tex` (`arXiv:2108.08300v1`), Section 3
  ("Renormalization", lines 66–102), Figure 2 (`pic2.png`), and the Pauli-$x$ Hamiltonian
  (Section 4, line 113):
  - State space and basis: `ket`, `ket0`, `ket1`, `pauliX`.
  - Coarse-graining `(-i)^m |m mod 2⟩`: `countLast`, `coarseGrain`, `coarseGrain_initWord`,
    `coarseGrain_mul_of_ne`, `coarseGrain_mul_of_last`, `coarseGrain_ne_zero`.
  - Renormalized rule multiset $\omega$: `ruleKeep0`, `ruleKeep1`, `ruleFlip01`, `ruleFlip10`,
    `renormRuleMultiset`, `renormRuleMultiset_card`, `renormRuleMultiset_sum`.
  - Renormalized multiway system and Figure 2 (`K = 2`, levels $0$ to $3$): `renormStep`,
    `renormLevel`, `renormStep_smul_ket0`, `renormStep_smul_ket1`, `renormStep_coarseGrain`,
    `renormLevel_eq_map_coarseGrain`, `renormLevel_card`, `renormStep_sum`,
    `renormLevel_two_ket0_zero`, `renormLevel_two_ket0_one`, `renormLevel_two_ket0_two`,
    `renormLevel_two_ket0_three`.
  - Templates $|T_k\rangle$: `template`, `template_zero`, `template_succ`,
    `template_eq_pow_mulVec`, `template_eq_coarseGrain_sum`, `template_eq_inv_pow_mulVec`,
    `template_two_zero`, `template_two_one`, `template_two_two`, `template_two_three`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2108_08300

open Matrix

section BasisAndPauli

/-- The computational basis vector `|b⟩` in `Fin 2 → ℂ`. -/
def ket (b : Fin 2) : Fin 2 → ℂ :=
  Pi.single b 1

/-- Unfolding identity for `ket`. -/
theorem ket_def (b : Fin 2) : ket b = Pi.single b 1 := by
  rfl

/-- The computational basis vector `|0⟩` in `Fin 2 → ℂ`. -/
def ket0 : Fin 2 → ℂ :=
  Pi.single 0 1

/-- Unfolding identity for `ket0`. -/
theorem ket0_def : ket0 = Pi.single 0 1 := by
  rfl

/-- The computational basis vector `|1⟩` in `Fin 2 → ℂ`. -/
def ket1 : Fin 2 → ℂ :=
  Pi.single 1 1

/-- Unfolding identity for `ket1`. -/
theorem ket1_def : ket1 = Pi.single 1 1 := by
  rfl

/-- `ket 0` equals `ket0`. -/
@[simp]
theorem ket_zero : ket 0 = ket0 := by
  rfl

/-- `ket 1` equals `ket1`. -/
@[simp]
theorem ket_one : ket 1 = ket1 := by
  rfl

/-- Componentwise evaluation of `ket0`. -/
@[simp]
theorem ket0_apply (i : Fin 2) : ket0 i = if i = 0 then 1 else 0 := by
  fin_cases i <;> simp [ket0_def]

/-- Componentwise evaluation of `ket1`. -/
@[simp]
theorem ket1_apply (i : Fin 2) : ket1 i = if i = 1 then 1 else 0 := by
  fin_cases i <;> simp [ket1_def]

/-- The basis vectors `ket0` and `ket1` are distinct. -/
@[simp]
theorem ket0_ne_ket1 : ket0 ≠ ket1 := by
  intro h
  have h0 := congrFun h 0
  simp at h0

/-- The basis vector `ket0` is nonzero. -/
@[simp]
theorem ket0_ne_zero : ket0 ≠ 0 := by
  intro h
  have h0 := congrFun h 0
  simp at h0

/-- The basis vector `ket1` is nonzero. -/
@[simp]
theorem ket1_ne_zero : ket1 ≠ 0 := by
  intro h
  have h1 := congrFun h 1
  simp at h1

/-- The Pauli-x matrix `σ_x` defined via `TauCeti.pauli`. -/
def pauliX : Matrix (Fin 2) (Fin 2) ℂ :=
  TauCeti.pauli ![1, 0, 0]

/-- Unfolding identity for `pauliX`. -/
theorem pauliX_def : pauliX = TauCeti.pauli ![1, 0, 0] := by
  rfl

/-- Explicit `2 × 2` matrix entries of `pauliX`. -/
theorem pauliX_eq_of : pauliX = Matrix.of ![![0, 1], ![1, 0]] := by
  rw [pauliX_def, TauCeti.pauli_apply]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- The Pauli-x matrix is Hermitian. -/
theorem pauliX_isHermitian : pauliX.IsHermitian := by
  rw [pauliX_def]
  exact TauCeti.isHermitian_pauli ![1, 0, 0]

/-- Squaring `pauliX` as a product yields the identity matrix. -/
theorem pauliX_mul_self : pauliX * pauliX = 1 := by
  rw [pauliX_def, TauCeti.pauli_mul_self]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [dotProduct, Fin.sum_univ_three]

/-- The square of `pauliX` is the identity matrix. -/
theorem pauliX_sq : pauliX ^ 2 = 1 := by
  rw [sq, pauliX_mul_self]

/-- `pauliX` maps `ket0` to `ket1`. -/
@[simp]
theorem pauliX_mulVec_ket0 : pauliX *ᵥ ket0 = ket1 := by
  rw [pauliX_eq_of]
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct]

/-- `pauliX` maps `ket1` to `ket0`. -/
@[simp]
theorem pauliX_mulVec_ket1 : pauliX *ᵥ ket1 = ket0 := by
  rw [pauliX_eq_of]
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct]

end BasisAndPauli

section CoarseGraining

/-- Number of occurrences of the last symbol `a_K` (`Fin.last K`) in a word `w`. -/
def countLast (K : ℕ) (w : FreeMonoid (Fin (K + 1))) : ℕ :=
  (FreeMonoid.count (Fin.last K) w).toAdd

/-- Unfolding identity for `countLast`. -/
theorem countLast_def (K : ℕ) (w : FreeMonoid (Fin (K + 1))) :
    countLast K w = (FreeMonoid.count (Fin.last K) w).toAdd := by
  rfl

/-- The empty word has zero occurrences of `Fin.last K`. -/
@[simp]
theorem countLast_one (K : ℕ) : countLast K 1 = 0 := by
  rw [countLast_def, map_one, toAdd_one]

/-- `countLast` is additive under word concatenation. -/
@[simp]
theorem countLast_mul (K : ℕ) (w₁ w₂ : FreeMonoid (Fin (K + 1))) :
    countLast K (w₁ * w₂) = countLast K w₁ + countLast K w₂ := by
  rw [countLast_def, countLast_def, countLast_def, map_mul, toAdd_mul]

/-- Occurrences of `Fin.last K` in a single-letter word `FreeMonoid.of j`. -/
theorem countLast_of (K : ℕ) (j : Fin (K + 1)) :
    countLast K (FreeMonoid.of j) = if j = Fin.last K then 1 else 0 := by
  rw [countLast_def, FreeMonoid.count_apply, toAdd_ofAdd, FreeMonoid.toList_of]
  split_ifs with h
  · simp [h]
  · simpa [List.count_cons] using h

/-- For `K > 0`, the initial word `initWord K` contains no occurrences of `Fin.last K`. -/
theorem countLast_initWord (K : ℕ) (hK : 0 < K) :
    countLast K (initWord K) = 0 := by
  rw [countLast_def]
  exact count_last_initWord K hK

/-- Coarse-graining map sending a word `w` to `(-i)^m |m mod 2⟩` in `Fin 2 → ℂ`. -/
noncomputable def coarseGrain (K : ℕ) (w : FreeMonoid (Fin (K + 1))) : Fin 2 → ℂ :=
  (-Complex.I) ^ countLast K w • ket (Fin.ofNat 2 (countLast K w % 2))

/-- Unfolding identity for `coarseGrain`. -/
theorem coarseGrain_def (K : ℕ) (w : FreeMonoid (Fin (K + 1))) :
    coarseGrain K w =
      (-Complex.I) ^ countLast K w • ket (Fin.ofNat 2 (countLast K w % 2)) := by
  rfl

/-- For `K > 0`, the initial word `initWord K` coarse-grains to `ket0`. -/
theorem coarseGrain_initWord (K : ℕ) (hK : 0 < K) :
    coarseGrain K (initWord K) = ket0 := by
  rw [coarseGrain_def, countLast_initWord K hK]
  simp

/-- Appending any symbol other than `Fin.last K` leaves `coarseGrain` invariant. -/
theorem coarseGrain_mul_of_ne (K : ℕ) (w : FreeMonoid (Fin (K + 1)))
    {j : Fin (K + 1)} (hj : j ≠ Fin.last K) :
    coarseGrain K (w * FreeMonoid.of j) = coarseGrain K w := by
  rw [coarseGrain_def, coarseGrain_def, countLast_mul, countLast_of,
    ite_eq_right_iff.mpr (fun h ↦ absurd h hj), add_zero]

/-- Appending `Fin.last K` multiplies `coarseGrain` on the left by `-Complex.I • pauliX`. -/
theorem coarseGrain_mul_of_last (K : ℕ) (w : FreeMonoid (Fin (K + 1))) :
    coarseGrain K (w * FreeMonoid.of (Fin.last K)) =
      (-Complex.I • pauliX) *ᵥ coarseGrain K w := by
  rw [coarseGrain_def, coarseGrain_def, countLast_mul, countLast_of,
    ite_eq_left_iff.mpr (by simp), Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul,
    pow_succ']
  rcases Nat.mod_two_eq_zero_or_one (countLast K w) with hm | hm
  · have hm1 : (countLast K w + 1) % 2 = 1 := by omega
    rw [hm, hm1]
    change (-Complex.I * (-Complex.I) ^ countLast K w) • ket 1 =
      (-Complex.I * (-Complex.I) ^ countLast K w) • (pauliX *ᵥ ket 0)
    rw [ket_zero, pauliX_mulVec_ket0, ket_one]
  · have hm1 : (countLast K w + 1) % 2 = 0 := by omega
    rw [hm, hm1]
    change (-Complex.I * (-Complex.I) ^ countLast K w) • ket 0 =
      (-Complex.I * (-Complex.I) ^ countLast K w) • (pauliX *ᵥ ket 1)
    rw [ket_one, pauliX_mulVec_ket1, ket_zero]

/-- Every coarse-grained word vector is nonzero. -/
theorem coarseGrain_ne_zero (K : ℕ) (w : FreeMonoid (Fin (K + 1))) :
    coarseGrain K w ≠ 0 := by
  rw [coarseGrain_def]
  refine smul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr Complex.I_ne_zero)) ?_
  rcases Nat.mod_two_eq_zero_or_one (countLast K w) with hm | hm <;> rw [hm]
  · change ket 0 ≠ 0
    simp
  · change ket 1 ≠ 0
    simp

end CoarseGraining

section RenormalizedRules

/-- Rank-1 operator representing the rule `|0⟩ ↦ |0⟩`. -/
noncomputable def ruleKeep0 : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![1, 0], ![0, 0]]

/-- Unfolding identity for `ruleKeep0`. -/
theorem ruleKeep0_def : ruleKeep0 = Matrix.of ![![1, 0], ![0, 0]] := by
  rfl

/-- Rank-1 operator representing the rule `|1⟩ ↦ |1⟩`. -/
noncomputable def ruleKeep1 : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![0, 0], ![0, 1]]

/-- Unfolding identity for `ruleKeep1`. -/
theorem ruleKeep1_def : ruleKeep1 = Matrix.of ![![0, 0], ![0, 1]] := by
  rfl

/-- Rank-1 operator representing the rule `|0⟩ ↦ -i |1⟩`. -/
noncomputable def ruleFlip01 : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![0, 0], ![-Complex.I, 0]]

/-- Unfolding identity for `ruleFlip01`. -/
theorem ruleFlip01_def : ruleFlip01 = Matrix.of ![![0, 0], ![-Complex.I, 0]] := by
  rfl

/-- Rank-1 operator representing the rule `|1⟩ ↦ -i |0⟩`. -/
noncomputable def ruleFlip10 : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![0, -Complex.I], ![0, 0]]

/-- Unfolding identity for `ruleFlip10`. -/
theorem ruleFlip10_def : ruleFlip10 = Matrix.of ![![0, -Complex.I], ![0, 0]] := by
  rfl

@[simp]
private theorem ruleKeep0_mulVec_ket0 : ruleKeep0 *ᵥ ket0 = ket0 := by
  rw [ruleKeep0_def]
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct]

@[simp]
private theorem ruleKeep0_mulVec_ket1 : ruleKeep0 *ᵥ ket1 = 0 := by
  rw [ruleKeep0_def]
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct]

@[simp]
private theorem ruleKeep1_mulVec_ket0 : ruleKeep1 *ᵥ ket0 = 0 := by
  rw [ruleKeep1_def]
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct]

@[simp]
private theorem ruleKeep1_mulVec_ket1 : ruleKeep1 *ᵥ ket1 = ket1 := by
  rw [ruleKeep1_def]
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct]

@[simp]
private theorem ruleFlip01_mulVec_ket0 : ruleFlip01 *ᵥ ket0 = (-Complex.I) • ket1 := by
  rw [ruleFlip01_def]
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct]

@[simp]
private theorem ruleFlip01_mulVec_ket1 : ruleFlip01 *ᵥ ket1 = 0 := by
  rw [ruleFlip01_def]
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct]

@[simp]
private theorem ruleFlip10_mulVec_ket0 : ruleFlip10 *ᵥ ket0 = 0 := by
  rw [ruleFlip10_def]
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct]

@[simp]
private theorem ruleFlip10_mulVec_ket1 : ruleFlip10 *ᵥ ket1 = (-Complex.I) • ket0 := by
  rw [ruleFlip10_def]
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct]

/-- The multiset `ω` of `2 * K + 2` elementary transition operators defining the renormalized
evolution rule. -/
noncomputable def renormRuleMultiset (K : ℕ) : Multiset (Matrix (Fin 2) (Fin 2) ℂ) :=
  Multiset.replicate K ruleKeep0 + Multiset.replicate K ruleKeep1 + {ruleFlip01, ruleFlip10}

/-- Unfolding identity for `renormRuleMultiset`. -/
theorem renormRuleMultiset_def (K : ℕ) :
    renormRuleMultiset K =
      Multiset.replicate K ruleKeep0 + Multiset.replicate K ruleKeep1 +
        {ruleFlip01, ruleFlip10} := by
  rfl

/-- `renormRuleMultiset K` has cardinality `2 * K + 2`. -/
theorem renormRuleMultiset_card (K : ℕ) :
    (renormRuleMultiset K).card = 2 * K + 2 := by
  rw [renormRuleMultiset_def]
  simp [two_mul]

/-- The sum of the operators in `renormRuleMultiset K` is `K • 1 - i • pauliX`. -/
theorem renormRuleMultiset_sum (K : ℕ) :
    (renormRuleMultiset K).sum =
      (K : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - Complex.I • pauliX := by
  rw [renormRuleMultiset_def]
  simp only [Multiset.sum_add, Multiset.sum_replicate, Multiset.sum_pair,
    ← Nat.cast_smul_eq_nsmul ℂ]
  rw [← smul_add, ruleKeep0_def, ruleKeep1_def, ruleFlip01_def, ruleFlip10_def, pauliX_eq_of]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

end RenormalizedRules

section MultiwaySystem

/-- One-step renormalized multiway evolution, applying each operator in `renormRuleMultiset K`
and retaining nonzero state vectors. -/
noncomputable def renormStep (K : ℕ) (v : Fin 2 → ℂ) : Multiset (Fin 2 → ℂ) :=
  ((renormRuleMultiset K).map (· *ᵥ v)).filter (· ≠ 0)

/-- Unfolding identity for `renormStep`. -/
theorem renormStep_def (K : ℕ) (v : Fin 2 → ℂ) :
    renormStep K v = ((renormRuleMultiset K).map (· *ᵥ v)).filter (· ≠ 0) := by
  rfl

/-- The multiset of state vectors at level `k` of the renormalized multiway system starting from
`v₀`. -/
noncomputable def renormLevel (K : ℕ) (v₀ : Fin 2 → ℂ) : ℕ → Multiset (Fin 2 → ℂ)
  | 0 => {v₀}
  | k + 1 => (renormLevel K v₀ k).bind (renormStep K)

/-- Recursion identity for `renormLevel`. -/
theorem renormLevel_def (K : ℕ) (v₀ : Fin 2 → ℂ) :
    renormLevel K v₀ = Nat.rec {v₀} (fun _ acc ↦ acc.bind (renormStep K)) := by
  funext k
  induction k with
  | zero => rfl
  | succ k ih => simp [renormLevel, ih]

/-- Level `0` of `renormLevel` is the singleton multiset `{v₀}`. -/
@[simp]
theorem renormLevel_zero (K : ℕ) (v₀ : Fin 2 → ℂ) :
    renormLevel K v₀ 0 = {v₀} := by
  rfl

/-- Level `k + 1` of `renormLevel` binds `renormStep K` over level `k`. -/
@[simp]
theorem renormLevel_succ (K : ℕ) (v₀ : Fin 2 → ℂ) (k : ℕ) :
    renormLevel K v₀ (k + 1) = (renormLevel K v₀ k).bind (renormStep K) := by
  rfl

/-- One renormalized step applied to a nonzero multiple `c • ket0`. -/
theorem renormStep_smul_ket0 (K : ℕ) {c : ℂ} (hc : c ≠ 0) :
    renormStep K (c • ket0) =
      Multiset.replicate K (c • ket0) + {(-Complex.I * c) • ket1} := by
  have h1 : c • ket0 ≠ 0 := smul_ne_zero hc ket0_ne_zero
  rw [renormStep_def, renormRuleMultiset_def]
  simp only [Multiset.insert_eq_cons, Multiset.map_add, Multiset.map_replicate,
    Multiset.map_cons, Multiset.map_singleton, Matrix.mulVec_smul, ruleKeep0_mulVec_ket0,
    ruleKeep1_mulVec_ket0, ruleFlip01_mulVec_ket0, ruleFlip10_mulVec_ket0, smul_zero,
    smul_smul, mul_comm c (-Complex.I)]
  rw [Multiset.filter_add, Multiset.filter_add,
    Multiset.filter_eq_self.mpr (fun x hx ↦ by rw [Multiset.eq_of_mem_replicate hx]; exact h1),
    Multiset.filter_eq_nil.mpr (fun x hx ↦ by rw [Multiset.eq_of_mem_replicate hx]; simp),
    add_zero]
  simp [hc, Multiset.filter_singleton]

/-- One renormalized step applied to a nonzero multiple `c • ket1`. -/
theorem renormStep_smul_ket1 (K : ℕ) {c : ℂ} (hc : c ≠ 0) :
    renormStep K (c • ket1) =
      Multiset.replicate K (c • ket1) + {(-Complex.I * c) • ket0} := by
  have h1 : c • ket1 ≠ 0 := smul_ne_zero hc ket1_ne_zero
  rw [renormStep_def, renormRuleMultiset_def]
  simp only [Multiset.insert_eq_cons, Multiset.map_add, Multiset.map_replicate,
    Multiset.map_cons, Multiset.map_singleton, Matrix.mulVec_smul, ruleKeep0_mulVec_ket1,
    ruleKeep1_mulVec_ket1, ruleFlip01_mulVec_ket1, ruleFlip10_mulVec_ket1, smul_zero,
    smul_smul, mul_comm c (-Complex.I)]
  rw [Multiset.filter_add, Multiset.filter_add,
    Multiset.filter_eq_nil.mpr (fun x hx ↦ by rw [Multiset.eq_of_mem_replicate hx]; simp),
    Multiset.filter_eq_self.mpr (fun x hx ↦ by rw [Multiset.eq_of_mem_replicate hx]; exact h1),
    zero_add]
  simp [hc, Multiset.filter_singleton]

private theorem list_finRange_succ_eq (K : ℕ) :
    List.finRange (K + 1) = (List.finRange K).map Fin.castSucc ++ [Fin.last K] := by
  refine List.ext_getElem ?_ ?_
  · simp
  · intro i hi₁ hi₂
    simp only [List.length_finRange] at hi₁
    by_cases h : i < K
    · simp [List.getElem_append_left, h]
    · have hiK : i = K := by omega
      subst hiK
      ext
      simp

/-- Coarse-graining intertwines one Wolfram model step and one renormalized step. -/
theorem renormStep_coarseGrain (K : ℕ) (w : FreeMonoid (Fin (K + 1))) :
    renormStep K (coarseGrain K w) = (wolframStep K w).map (coarseGrain K) := by
  have hmap : (wolframStep K w).map (coarseGrain K) =
      Multiset.replicate K (coarseGrain K w) +
        {(-Complex.I • pauliX) *ᵥ coarseGrain K w} := by
    rw [wolframStep_def, wolframRuleList_def, list_finRange_succ_eq, List.map_append,
      List.map_map, List.map_singleton, ← Multiset.coe_add, Multiset.map_add,
      Multiset.coe_singleton, Multiset.map_singleton, coarseGrain_mul_of_last]
    have hconst : (List.finRange K).map (fun x : Fin K ↦
        coarseGrain K (w * FreeMonoid.of x.castSucc)) =
        List.replicate K (coarseGrain K w) := by
      refine List.ext_getElem ?_ ?_
      · simp
      · intro i hi₁ hi₂
        simp only [List.length_map, List.length_finRange] at hi₁
        simp only [List.getElem_map, List.getElem_finRange, List.getElem_replicate]
        exact coarseGrain_mul_of_ne K w (Fin.castSucc_lt_last _).ne
    congr 1
    rw [Multiset.map_coe, List.map_map]
    exact congrArg (fun l : List (Fin 2 → ℂ) ↦ (l : Multiset (Fin 2 → ℂ))) hconst
  rw [hmap]
  have hc : (-Complex.I) ^ countLast K w ≠ 0 :=
    pow_ne_zero _ (neg_ne_zero.mpr Complex.I_ne_zero)
  rcases Nat.mod_two_eq_zero_or_one (countLast K w) with hm | hm
  · have hw : coarseGrain K w = (-Complex.I) ^ countLast K w • ket0 := by
      rw [coarseGrain_def, hm]
      change (-Complex.I) ^ countLast K w • ket 0 = _
      rw [ket_zero]
    rw [hw, renormStep_smul_ket0 K hc, Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul,
      pauliX_mulVec_ket0]
  · have hw : coarseGrain K w = (-Complex.I) ^ countLast K w • ket1 := by
      rw [coarseGrain_def, hm]
      change (-Complex.I) ^ countLast K w • ket 1 = _
      rw [ket_one]
    rw [hw, renormStep_smul_ket1 K hc, Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul,
      pauliX_mulVec_ket1]

private theorem renormLevel_coarseGrain (K : ℕ) (w₀ : FreeMonoid (Fin (K + 1))) (k : ℕ) :
    renormLevel K (coarseGrain K w₀) k = (wolframLevel K w₀ k).map (coarseGrain K) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [renormLevel_succ, ih, wolframLevel_succ, Multiset.bind_map, Multiset.map_bind]
    refine Multiset.bind_congr ?_
    intro w _
    exact renormStep_coarseGrain K w

/-- For `K > 0`, level `k` of the renormalized multiway system from `ket0` equals the
coarse-grained image of level `k` of the Wolfram model from `initWord K`. -/
theorem renormLevel_eq_map_coarseGrain (K : ℕ) (hK : 0 < K) (k : ℕ) :
    renormLevel K ket0 k = (wolframLevel K (initWord K) k).map (coarseGrain K) := by
  rw [← coarseGrain_initWord K hK]
  exact renormLevel_coarseGrain K (initWord K) k

/-- For `K > 0`, level `k` of the renormalized multiway system from `ket0` has cardinality
`(K + 1) ^ k`. -/
theorem renormLevel_card (K : ℕ) (hK : 0 < K) (k : ℕ) :
    (renormLevel K ket0 k).card = (K + 1) ^ k := by
  rw [renormLevel_eq_map_coarseGrain K hK k, Multiset.card_map, wolframLevel_card]

private theorem multiset_sum_filter_ne_zero {M : Type*} [AddCommMonoid M]
    [DecidablePred (fun x : M ↦ x ≠ 0)] (s : Multiset M) :
    (s.filter (· ≠ 0)).sum = s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    by_cases ha : a = 0
    · subst ha
      simp [ih]
    · simp [ha, ih]

/-- Zero-filtering does not alter the linear sum of a renormalized step for any state `v`. -/
theorem renormStep_sum (K : ℕ) (v : Fin 2 → ℂ) :
    (renormStep K v).sum =
      ((K : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - Complex.I • pauliX) *ᵥ v := by
  rw [renormStep_def, multiset_sum_filter_ne_zero]
  have hmap : ((renormRuleMultiset K).map (· *ᵥ v)).sum =
      (renormRuleMultiset K).sum *ᵥ v :=
    ((Matrix.mulVec.addMonoidHomLeft v).map_multiset_sum (renormRuleMultiset K)).symm
  rw [hmap, renormRuleMultiset_sum]

private theorem multiset_bind_replicate {α β : Type*} (n : ℕ) (a : α) (f : α → Multiset β) :
    (Multiset.replicate n a).bind f = n • f a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Multiset.replicate_succ, Multiset.cons_bind, ih, succ_nsmul']

private theorem nsmul_replicate_add_singleton {α : Type*} (n m : ℕ) (a b : α) :
    n • (Multiset.replicate m a + {b}) =
      Multiset.replicate (n * m) a + Multiset.replicate n b := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul', ih, Nat.succ_mul, Multiset.replicate_add, Multiset.replicate_succ]
    simp only [add_assoc, add_left_comm, Multiset.singleton_add]

private theorem renormStep_two_ket0 :
    renormStep 2 ket0 = Multiset.replicate 2 ket0 + {(-Complex.I) • ket1} := by
  simpa using renormStep_smul_ket0 2 (c := 1) one_ne_zero

private theorem renormStep_two_neg_I_ket1 :
    renormStep 2 ((-Complex.I) • ket1) =
      Multiset.replicate 2 ((-Complex.I) • ket1) + {-ket0} := by
  have h := renormStep_smul_ket1 2 (c := -Complex.I) (neg_ne_zero.mpr Complex.I_ne_zero)
  have hmul : (-Complex.I) * (-Complex.I) = -1 := by
    rw [neg_mul_neg, ← sq, Complex.I_sq]
  simpa [hmul] using h

/-- Concrete renormalized multiway level `0` for `K = 2` starting at `ket0` (`x`). -/
theorem renormLevel_two_ket0_zero :
    renormLevel 2 ket0 0 = {ket0} := by
  rfl

/-- Concrete renormalized multiway level `1` for `K = 2` starting at `ket0` (`2*x, -iy`). -/
theorem renormLevel_two_ket0_one :
    renormLevel 2 ket0 1 =
      Multiset.replicate 2 ket0 + {(-Complex.I) • ket1} := by
  rw [renormLevel_succ, renormLevel_two_ket0_zero, Multiset.singleton_bind, renormStep_two_ket0]

/-- Concrete renormalized multiway level `2` for `K = 2` starting at `ket0`
(`4*x, 4*(-iy), -x`). -/
theorem renormLevel_two_ket0_two :
    renormLevel 2 ket0 2 =
      Multiset.replicate 4 ket0 + Multiset.replicate 4 ((-Complex.I) • ket1) + {-ket0} := by
  rw [renormLevel_succ, renormLevel_two_ket0_one, Multiset.add_bind, multiset_bind_replicate,
    renormStep_two_ket0, nsmul_replicate_add_singleton, Multiset.singleton_bind,
    renormStep_two_neg_I_ket1]
  simp only [Nat.reduceMul, add_assoc]
  rw [← add_assoc (Multiset.replicate 2 ((-Complex.I) • ket1)), ← Multiset.replicate_add]

/-- Concrete renormalized multiway level `3` for `K = 2` starting at `ket0`
(`8*x, 12*(-iy), 6*(-x), iy`). -/
theorem renormLevel_two_ket0_three :
    renormLevel 2 ket0 3 =
      Multiset.replicate 8 ket0 + Multiset.replicate 12 ((-Complex.I) • ket1) +
        Multiset.replicate 6 (-ket0) + {Complex.I • ket1} := by
  have h3 : renormStep 2 (-ket0) = Multiset.replicate 2 (-ket0) + {Complex.I • ket1} := by
    simpa using renormStep_smul_ket0 2 (c := -1) (neg_ne_zero.mpr one_ne_zero)
  rw [renormLevel_succ, renormLevel_two_ket0_two, Multiset.add_bind, Multiset.add_bind,
    multiset_bind_replicate, multiset_bind_replicate, Multiset.singleton_bind,
    renormStep_two_ket0, renormStep_two_neg_I_ket1, h3, nsmul_replicate_add_singleton,
    nsmul_replicate_add_singleton]
  simp only [Nat.reduceMul]
  calc
    Multiset.replicate 8 ket0 + Multiset.replicate 4 ((-Complex.I) • ket1) +
        (Multiset.replicate 8 ((-Complex.I) • ket1) + Multiset.replicate 4 (-ket0)) +
        (Multiset.replicate 2 (-ket0) + {Complex.I • ket1})
      = Multiset.replicate 8 ket0 +
          (Multiset.replicate 4 ((-Complex.I) • ket1) +
            Multiset.replicate 8 ((-Complex.I) • ket1)) +
          (Multiset.replicate 4 (-ket0) + Multiset.replicate 2 (-ket0)) +
          {Complex.I • ket1} := by
        simp only [add_assoc]
    _ = Multiset.replicate 8 ket0 + Multiset.replicate 12 ((-Complex.I) • ket1) +
          Multiset.replicate 6 (-ket0) + {Complex.I • ket1} := by
        rw [← Multiset.replicate_add, ← Multiset.replicate_add]

end MultiwaySystem

section Templates

/-- The `k`-th template `|T_k⟩`, defined as the sum of the vectors in level `k` of the
renormalized multiway system starting from `ket0`. -/
noncomputable def template (K k : ℕ) : Fin 2 → ℂ :=
  (renormLevel K ket0 k).sum

/-- Unfolding identity for `template`. -/
theorem template_def (K k : ℕ) :
    template K k = (renormLevel K ket0 k).sum := by
  rfl

/-- The `0`-th template is `ket0`. -/
@[simp]
theorem template_zero (K : ℕ) : template K 0 = ket0 := by
  rw [template_def, renormLevel_zero, Multiset.sum_singleton]

private theorem multiset_sum_bind {α M : Type*} [AddCommMonoid M]
    (s : Multiset α) (f : α → Multiset M) :
    (s.bind f).sum = (s.map (fun x ↦ (f x).sum)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [ih]

/-- Step relation for templates under multiplication by `K • 1 - i • pauliX`. -/
theorem template_succ (K k : ℕ) :
    template K (k + 1) =
      ((K : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - Complex.I • pauliX) *ᵥ template K k := by
  rw [template_def, renormLevel_succ, multiset_sum_bind]
  have hcongr : (renormLevel K ket0 k).map (fun v ↦ (renormStep K v).sum) =
      (renormLevel K ket0 k).map
        (fun v ↦ ((K : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - Complex.I • pauliX) *ᵥ v) := by
    refine Multiset.map_congr rfl ?_
    intro v _
    exact renormStep_sum K v
  rw [hcongr]
  have hlin := (Matrix.mulVecLin
    ((K : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
      Complex.I • pauliX)).toAddMonoidHom.map_multiset_sum (renormLevel K ket0 k)
  rw [← template_def] at hlin
  exact hlin.symm

/-- Explicit matrix-power formula for the `k`-th template. -/
theorem template_eq_pow_mulVec (K k : ℕ) :
    template K k =
      (((K : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - Complex.I • pauliX) ^ k) *ᵥ ket0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [template_succ, ih, Matrix.mulVec_mulVec, ← pow_succ']

/-- For `K > 0`, the `k`-th template equals the sum of the coarse-grained level-`k` Wolfram
model words. -/
theorem template_eq_coarseGrain_sum (K : ℕ) (hK : 0 < K) (k : ℕ) :
    template K k = ((wolframLevel K (initWord K) k).map (coarseGrain K)).sum := by
  rw [template_def, renormLevel_eq_map_coarseGrain K hK k]

/-- Normalized matrix-power representation of `template K k` for `K > 0`. -/
theorem template_eq_inv_pow_mulVec (K : ℕ) (hK : 0 < K) (k : ℕ) :
    template K k =
      (K : ℂ) ^ k • ((1 + (K : ℂ)⁻¹ • (-Complex.I • pauliX)) ^ k *ᵥ ket0) := by
  have hKc : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  have hmat : (K : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - Complex.I • pauliX =
      (K : ℂ) • (1 + (K : ℂ)⁻¹ • (-Complex.I • pauliX)) := by
    rw [smul_add, smul_smul, mul_inv_cancel₀ hKc, one_smul, neg_smul, sub_eq_add_neg]
  rw [template_eq_pow_mulVec, hmat, smul_pow, Matrix.smul_mulVec]

/-- Concrete value of `template 2 0`. -/
theorem template_two_zero : template 2 0 = ket0 :=
  template_zero 2

/-- Concrete value of `template 2 1`. -/
theorem template_two_one : template 2 1 = 2 • ket0 - Complex.I • ket1 := by
  rw [template_def, renormLevel_two_ket0_one]
  simp only [Multiset.sum_add, Multiset.sum_replicate, Multiset.sum_singleton]
  ext i
  fin_cases i <;> simp

/-- Concrete value of `template 2 2`. -/
theorem template_two_two : template 2 2 = 3 • ket0 - (4 * Complex.I) • ket1 := by
  rw [template_def, renormLevel_two_ket0_two]
  simp only [Multiset.sum_add, Multiset.sum_replicate, Multiset.sum_singleton]
  ext i
  fin_cases i <;> simp <;> ring

/-- Concrete value of `template 2 3`. -/
theorem template_two_three : template 2 3 = 2 • ket0 - (11 * Complex.I) • ket1 := by
  rw [template_def, renormLevel_two_ket0_three]
  simp only [Multiset.sum_add, Multiset.sum_replicate, Multiset.sum_singleton]
  ext i
  fin_cases i <;> simp <;> ring

end Templates

end Papers.arxiv_2108_08300
