module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Deyuan Meng, Yuxin Wu, "From Control to
   Mathematics-Part I: Controllability-Based Design for Iterative Methods in Solving Linear
   Equations", arXiv:2101.04345 (v1), https://arxiv.org/abs/2101.04345, DOI:
   https://doi.org/10.1109/TAC.2021.3115455. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.Minpoly.Basic
public import Papers.arxiv_2101_04345.LeastSquares
public import Papers.arxiv_2101_04345.Synthesis

import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import TauCeti.LinearAlgebra.Matrix.MulVec

/-!
# Finite-Iteration Deadbeat Convergence of ILC (`arXiv:2101.04345v1`)

This module formalizes Section VI (finite-iteration deadbeat convergence of iterative learning
control) and Appendix C of Deyuan Meng and Yuxin Wu, *"From Control to Mathematics--Part I:
Controllability-Based Design for Iterative Methods in Solving Linear Equations"*
(`arXiv:2101.04345v1`, `tilc_s.tex`), under standard Lean axioms.

## Source correspondence

- `\eqref{e12}`, `\eqref{e14}`, & `` (lines 857–861, 885–903):
  `nilpotencyIndex`, `pow_nilpotencyIndex_eq_zero`, `pow_eq_zero_of_nilpotencyIndex_le`,
  `nilpotencyIndex_le_of_pow_eq_zero`, `nilpotencyIndex_le_dim`, `one_le_nilpotencyIndex`,
  `pow_nilpotencyIndex_sub_one_ne_zero`, `eq_nilpotencyIndex_iff`, `existsUnique_nilpotency_step`,
  `minpoly_eq_X_pow_nilpotencyIndex`, `natDegree_minpoly_eq_nilpotencyIndex`.
- `\eqref{e11}` & `\eqref{e13}` (lines 853–855, 881–883):
  `HasReducedDeadbeatCondition`, `HasSubsystemDeadbeatCondition`,
  `HasReducedDeadbeatCondition.hasReducedGainCondition`,
  `hasReducedDeadbeatCondition_iff_isNilpotent`,
  `HasSubsystemDeadbeatCondition.hasSubsystemGainCondition`,
  `hasSubsystemDeadbeatCondition_iff_isNilpotent`, `hasReducedDeadbeatCondition_mul_F₁_transpose`,
  `exists_hasSubsystemDeadbeatCondition`, `exists_hasReducedDeadbeatCondition`.
- Appendix C (`\eqref{e015}`–`\eqref{e016}`, lines 2229–2261):
  `ilcInput_eq_learnedInputLimit_iff_F₁_transpose_mul_G`,
  `ilcOutput_ilcInput_eq_iff_F₁_transpose_mul_G`, `F₁_transpose_mul_G_ilcInput_succ_sub`,
  `F₁_transpose_mul_G_ilcInput_eq_iff_pow_eq_zero`,
  `ilcInput_mul_F₁_transpose_eq_untrackableInputLimit_iff_F₁_transpose_mul_G`,
  `ilcOutput_ilcInput_mul_F₁_transpose_eq_iff_F₁_transpose_mul_G`,
  `F₁_transpose_mul_G_ilcInput_mul_F₁_transpose_succ_sub`,
  `F₁_transpose_mul_G_ilcInput_mul_F₁_transpose_eq_iff_pow_eq_zero`.
- `` (`\eqref{e013}`–`\eqref{e14}`, lines 834–890):
  `hasReducedDeadbeatCondition_iff_finite_convergence`,
  `deadbeat_convergence_of_hasReducedDeadbeatCondition`,
  `existsUnique_stopping_step_of_hasReducedDeadbeatCondition`,
  `hasSubsystemDeadbeatCondition_iff_finite_convergence`,
  `deadbeat_convergence_of_hasSubsystemDeadbeatCondition`,
  `existsUnique_stopping_step_of_hasSubsystemDeadbeatCondition`,
  `mem_solutionSet_ilcInput_of_hasReducedDeadbeatCondition`,
  `isLeastSquaresSolution_ilcInput_of_hasSubsystemDeadbeatCondition`.

## Formalization Notes

In `tilc_s.tex` (`arXiv:2101.04345v1`), `` (`\eqref{e013}`–`\eqref{e14}`, lines 834–890)
and Appendix C (line 2257) use a single symbol `ν₁` (respectively `ν₂`) for both the matrix
nilpotency index satisfying `(I - F₁ᵀ G K H₁)^{ν₁ - 1} ≠ 0` and `(I - F₁ᵀ G K H₁)^{ν₁} = 0`
(`\eqref{e12}`, `\eqref{e14}`) and the per-trajectory exact stopping index in `\eqref{e013}` and
`\eqref{e014}`. For a fixed initial input `U₀`, the trajectory can reach its limit strictly before
`ν₁` (at a unique trajectory-dependent step `ν₀ ≤ ν₁`), and conversely finite-step convergence for
a single `U₀` does not force spectral radius zero (`Papers/arxiv_2101_04345/Errata.lean`). Here we
prove both the uniform-in-`U₀` equivalence (`hasReducedDeadbeatCondition_iff_finite_convergence`,
`hasSubsystemDeadbeatCondition_iff_finite_convergence`), the sharp matrix nilpotency bound with an
initial-input witness attaining all `ν₁` (respectively `ν₂`) steps, and the unique per-trajectory
stopping index `ν₀ ≤ ν₁ ≤ m` (respectively `ν₀ ≤ ν₂ ≤ m`) for every `U₀`.
-/

public section

namespace Papers.arxiv_2101_04345

open Matrix

/-! ### Nilpotency index and minimal polynomial of nilpotent matrices -/

section NilpotencyIndex

/-- Nilpotency index of a real square matrix `N : Matrix (Fin n) (Fin n) ℝ`: the minimal natural
number `ν` satisfying `N ^ ν = 0` when `IsNilpotent N`, and `0` otherwise. -/
noncomputable def nilpotencyIndex {n : ℕ} (N : Matrix (Fin n) (Fin n) ℝ) : ℕ :=
  sInf { ν : ℕ | N ^ ν = 0 }

/-- Definitional unfolding of `nilpotencyIndex`. -/
theorem nilpotencyIndex_def {n : ℕ} (N : Matrix (Fin n) (Fin n) ℝ) :
    nilpotencyIndex N = sInf { ν : ℕ | N ^ ν = 0 } := by
  rfl

/-- Default value `nilpotencyIndex N = 0` when `N` is not nilpotent. -/
@[simp]
theorem nilpotencyIndex_of_not_isNilpotent {n : ℕ} {N : Matrix (Fin n) (Fin n) ℝ}
    (hN : ¬ IsNilpotent N) : nilpotencyIndex N = 0 := by
  have hemp : { ν : ℕ | N ^ ν = 0 } = ∅ :=
    Set.eq_empty_of_forall_notMem fun k hk ↦ hN ⟨k, hk⟩
  rw [nilpotencyIndex_def, hemp, Nat.sInf_empty]

/-- A nilpotent matrix raised to its `nilpotencyIndex` vanishes. -/
theorem pow_nilpotencyIndex_eq_zero {n : ℕ} {N : Matrix (Fin n) (Fin n) ℝ}
    (hN : IsNilpotent N) : N ^ nilpotencyIndex N = 0 := by
  obtain ⟨k, hk⟩ := hN
  exact Nat.sInf_mem (s := { ν : ℕ | N ^ ν = 0 }) ⟨k, hk⟩

/-- Every power `N ^ k` with `nilpotencyIndex N ≤ k` vanishes when `IsNilpotent N`. -/
theorem pow_eq_zero_of_nilpotencyIndex_le {n : ℕ} {N : Matrix (Fin n) (Fin n) ℝ}
    (hN : IsNilpotent N) {k : ℕ} (hk : nilpotencyIndex N ≤ k) : N ^ k = 0 := by
  rw [← Nat.add_sub_of_le hk, pow_add, pow_nilpotencyIndex_eq_zero hN, zero_mul]

/-- Minimality of `nilpotencyIndex`: if `N ^ k = 0`, then `nilpotencyIndex N ≤ k`. -/
theorem nilpotencyIndex_le_of_pow_eq_zero {n : ℕ} {N : Matrix (Fin n) (Fin n) ℝ}
    {k : ℕ} (hk : N ^ k = 0) : nilpotencyIndex N ≤ k :=
  Nat.sInf_le (s := { ν : ℕ | N ^ ν = 0 }) hk

/-- Every power `N ^ k` strictly below `nilpotencyIndex N` is nonzero. -/
theorem pow_ne_zero_of_lt_nilpotencyIndex {n : ℕ} {N : Matrix (Fin n) (Fin n) ℝ}
    {k : ℕ} (hk : k < nilpotencyIndex N) : N ^ k ≠ 0 := fun h0 ↦
  hk.not_ge (nilpotencyIndex_le_of_pow_eq_zero h0)

/-- Cayley–Hamilton upper bound `nilpotencyIndex N ≤ n` for `N : Matrix (Fin n) (Fin n) ℝ`. -/
theorem nilpotencyIndex_le_dim {n : ℕ} {N : Matrix (Fin n) (Fin n) ℝ} (hN : IsNilpotent N) :
    nilpotencyIndex N ≤ n :=
  nilpotencyIndex_le_of_pow_eq_zero <|
    pow_card_eq_zero_of_spectralRadius_eq_zero ((isNilpotent_iff_spectralRadius_eq_zero N).mp hN)

/-- In positive dimension `0 < n`, every nilpotent `n × n` matrix has `1 ≤ nilpotencyIndex N`. -/
theorem one_le_nilpotencyIndex {n : ℕ} {N : Matrix (Fin n) (Fin n) ℝ} (hn : 0 < n)
    (hN : IsNilpotent N) : 1 ≤ nilpotencyIndex N := by
  by_contra hlt
  have h0 : nilpotencyIndex N = 0 := by omega
  have hpow := pow_nilpotencyIndex_eq_zero hN
  rw [h0, pow_zero] at hpow
  let i₀ : Fin n := ⟨0, hn⟩
  have h10 : (1 : ℝ) = 0 := by simpa using congr_fun (congr_fun hpow i₀) i₀
  exact one_ne_zero h10

/-- In positive dimension `0 < n`, `N ^ (nilpotencyIndex N - 1) ≠ 0` when `IsNilpotent N`. -/
theorem pow_nilpotencyIndex_sub_one_ne_zero {n : ℕ} {N : Matrix (Fin n) (Fin n) ℝ} (hn : 0 < n)
    (hN : IsNilpotent N) : N ^ (nilpotencyIndex N - 1) ≠ 0 := by
  have h1 := one_le_nilpotencyIndex hn hN
  exact pow_ne_zero_of_lt_nilpotencyIndex (by omega)

/-- Characterization of `nilpotencyIndex N` in positive dimension `0 < n` via
`1 ≤ ν ∧ N ^ (ν - 1) ≠ 0 ∧ N ^ ν = 0`. -/
theorem eq_nilpotencyIndex_iff {n : ℕ} {N : Matrix (Fin n) (Fin n) ℝ} (hn : 0 < n)
    (hN : IsNilpotent N) {ν : ℕ} :
    ν = nilpotencyIndex N ↔ 1 ≤ ν ∧ N ^ (ν - 1) ≠ 0 ∧ N ^ ν = 0 := by
  refine ⟨?_, fun ⟨h1, hne, hzero⟩ ↦ ?_⟩
  · rintro rfl
    exact ⟨one_le_nilpotencyIndex hn hN, pow_nilpotencyIndex_sub_one_ne_zero hn hN,
      pow_nilpotencyIndex_eq_zero hN⟩
  · have hle : nilpotencyIndex N ≤ ν := nilpotencyIndex_le_of_pow_eq_zero hzero
    by_contra hne_idx
    have hsub : nilpotencyIndex N ≤ ν - 1 := by omega
    exact hne (pow_eq_zero_of_nilpotencyIndex_le hN hsub)

/-- Unique existence of the nilpotency step `ν` with `1 ≤ ν ≤ n`, `N ^ (ν - 1) ≠ 0`, and
`N ^ ν = 0` when `0 < n` and `IsNilpotent N`. -/
theorem existsUnique_nilpotency_step {n : ℕ} {N : Matrix (Fin n) (Fin n) ℝ} (hn : 0 < n)
    (hN : IsNilpotent N) :
    ∃! ν : ℕ, 1 ≤ ν ∧ ν ≤ n ∧ N ^ (ν - 1) ≠ 0 ∧ N ^ ν = 0 := by
  refine ⟨nilpotencyIndex N, ⟨one_le_nilpotencyIndex hn hN, nilpotencyIndex_le_dim hN,
    pow_nilpotencyIndex_sub_one_ne_zero hn hN, pow_nilpotencyIndex_eq_zero hN⟩, ?_⟩
  rintro ν ⟨h1, -, hne, hzero⟩
  exact (eq_nilpotencyIndex_iff hn hN).mpr ⟨h1, hne, hzero⟩

/-- Minimal polynomial of a nilpotent matrix: `minpoly ℝ N = X ^ nilpotencyIndex N`. -/
theorem minpoly_eq_X_pow_nilpotencyIndex {n : ℕ} {N : Matrix (Fin n) (Fin n) ℝ}
    (hN : IsNilpotent N) : minpoly ℝ N = Polynomial.X ^ nilpotencyIndex N := by
  have hint : IsIntegral ℝ N := Matrix.isIntegral N
  have hdvd : minpoly ℝ N ∣ Polynomial.X ^ nilpotencyIndex N := by
    refine minpoly.dvd ℝ N ?_
    rw [map_pow, Polynomial.aeval_X, pow_nilpotencyIndex_eq_zero hN]
  obtain ⟨k, hk_le, hassoc⟩ := (dvd_prime_pow Polynomial.prime_X _).mp hdvd
  have hmonic : (minpoly ℝ N).Monic := minpoly.monic hint
  have heq : minpoly ℝ N = Polynomial.X ^ k :=
    Polynomial.eq_of_monic_of_associated hmonic (Polynomial.monic_X_pow k) hassoc
  have hk_zero : N ^ k = 0 := by
    have haeval := minpoly.aeval ℝ N
    rwa [heq, map_pow, Polynomial.aeval_X] at haeval
  have hle_k : nilpotencyIndex N ≤ k := nilpotencyIndex_le_of_pow_eq_zero hk_zero
  rw [heq, le_antisymm hk_le hle_k]

/-- The degree of the minimal polynomial of a nilpotent matrix equals `nilpotencyIndex N`. -/
theorem natDegree_minpoly_eq_nilpotencyIndex {n : ℕ} {N : Matrix (Fin n) (Fin n) ℝ}
    (hN : IsNilpotent N) : (minpoly ℝ N).natDegree = nilpotencyIndex N := by
  rw [minpoly_eq_X_pow_nilpotencyIndex hN, Polynomial.natDegree_X_pow]

end NilpotencyIndex

/-! ### Deadbeat spectral-radius conditions and reduced-gain existence -/

section DeadbeatConditions

variable {p q m : ℕ} {G : Matrix (Fin p) (Fin q) ℝ}

/-- Reduced deadbeat spectral-radius condition
`spectralRadius ℂ ((1 - d.F₁ᵀ * G * K * d.H₁).map Complex.ofRealHom) = 0`. -/
def HasReducedDeadbeatCondition (d : ColumnSpaceDecomp G m) (K : Matrix (Fin q) (Fin p) ℝ) :
    Prop :=
  spectralRadius ℂ ((1 - d.F₁ᵀ * G * K * d.H₁).map Complex.ofRealHom) = 0

/-- Definitional unfolding of `HasReducedDeadbeatCondition`. -/
theorem hasReducedDeadbeatCondition_def (d : ColumnSpaceDecomp G m)
    (K : Matrix (Fin q) (Fin p) ℝ) :
    HasReducedDeadbeatCondition d K =
      (spectralRadius ℂ ((1 - d.F₁ᵀ * G * K * d.H₁).map Complex.ofRealHom) = 0) := by
  rfl

/-- Characterization of `HasReducedDeadbeatCondition`. -/
@[simp, grind =]
theorem hasReducedDeadbeatCondition_iff {d : ColumnSpaceDecomp G m}
    {K : Matrix (Fin q) (Fin p) ℝ} :
    HasReducedDeadbeatCondition d K ↔
      spectralRadius ℂ ((1 - d.F₁ᵀ * G * K * d.H₁).map Complex.ofRealHom) = 0 := by
  rfl

/-- Controllable-subsystem deadbeat spectral-radius condition
`spectralRadius ℂ ((1 - d.F₁ᵀ * G * Khat).map Complex.ofRealHom) = 0`. -/
def HasSubsystemDeadbeatCondition (d : ColumnSpaceDecomp G m)
    (Khat : Matrix (Fin q) (Fin m) ℝ) : Prop :=
  spectralRadius ℂ ((1 - d.F₁ᵀ * G * Khat).map Complex.ofRealHom) = 0

/-- Definitional unfolding of `HasSubsystemDeadbeatCondition`. -/
theorem hasSubsystemDeadbeatCondition_def (d : ColumnSpaceDecomp G m)
    (Khat : Matrix (Fin q) (Fin m) ℝ) :
    HasSubsystemDeadbeatCondition d Khat =
      (spectralRadius ℂ ((1 - d.F₁ᵀ * G * Khat).map Complex.ofRealHom) = 0) := by
  rfl

/-- Characterization of `HasSubsystemDeadbeatCondition`. -/
@[simp, grind =]
theorem hasSubsystemDeadbeatCondition_iff {d : ColumnSpaceDecomp G m}
    {Khat : Matrix (Fin q) (Fin m) ℝ} :
    HasSubsystemDeadbeatCondition d Khat ↔
      spectralRadius ℂ ((1 - d.F₁ᵀ * G * Khat).map Complex.ofRealHom) = 0 := by
  rfl

/-- Every deadbeat gain `K` satisfies the asymptotic stability condition `HasReducedGainCondition`.
-/
theorem HasReducedDeadbeatCondition.hasReducedGainCondition {d : ColumnSpaceDecomp G m}
    {K : Matrix (Fin q) (Fin p) ℝ} (hK : HasReducedDeadbeatCondition d K) :
    HasReducedGainCondition d K := by
  rw [hasReducedGainCondition_iff, hasReducedDeadbeatCondition_iff.mp hK]
  exact zero_lt_one

/-- `HasReducedDeadbeatCondition d K` holds iff `1 - d.F₁ᵀ * G * K * d.H₁` is nilpotent. -/
theorem hasReducedDeadbeatCondition_iff_isNilpotent {d : ColumnSpaceDecomp G m}
    {K : Matrix (Fin q) (Fin p) ℝ} :
    HasReducedDeadbeatCondition d K ↔ IsNilpotent (1 - d.F₁ᵀ * G * K * d.H₁) :=
  hasReducedDeadbeatCondition_iff.trans (isNilpotent_iff_spectralRadius_eq_zero _).symm

/-- Every subsystem deadbeat gain `Khat` satisfies `HasSubsystemGainCondition`. -/
theorem HasSubsystemDeadbeatCondition.hasSubsystemGainCondition {d : ColumnSpaceDecomp G m}
    {Khat : Matrix (Fin q) (Fin m) ℝ} (hK : HasSubsystemDeadbeatCondition d Khat) :
    HasSubsystemGainCondition d Khat := by
  rw [hasSubsystemGainCondition_iff, hasSubsystemDeadbeatCondition_iff.mp hK]
  exact zero_lt_one

/-- `HasSubsystemDeadbeatCondition d Khat` holds iff `1 - d.F₁ᵀ * G * Khat` is nilpotent. -/
theorem hasSubsystemDeadbeatCondition_iff_isNilpotent {d : ColumnSpaceDecomp G m}
    {Khat : Matrix (Fin q) (Fin m) ℝ} :
    HasSubsystemDeadbeatCondition d Khat ↔ IsNilpotent (1 - d.F₁ᵀ * G * Khat) :=
  hasSubsystemDeadbeatCondition_iff.trans (isNilpotent_iff_spectralRadius_eq_zero _).symm

/-- Designing `K = Khat * d.F₁ᵀ` reduces `HasReducedDeadbeatCondition` to
`HasSubsystemDeadbeatCondition d Khat`. -/
theorem hasReducedDeadbeatCondition_mul_F₁_transpose (d : ColumnSpaceDecomp G m)
    (Khat : Matrix (Fin q) (Fin m) ℝ) :
    HasReducedDeadbeatCondition d (Khat * d.F₁ᵀ) ↔ HasSubsystemDeadbeatCondition d Khat := by
  have hmul : d.F₁ᵀ * G * (Khat * d.F₁ᵀ) * d.H₁ = d.F₁ᵀ * G * Khat := by
    calc d.F₁ᵀ * G * (Khat * d.F₁ᵀ) * d.H₁ = d.F₁ᵀ * G * Khat * (d.F₁ᵀ * d.H₁) := by
          simp only [Matrix.mul_assoc]
      _ = d.F₁ᵀ * G * Khat := by rw [d.F₁_transpose_mul_H₁, Matrix.mul_one]
  rw [hasReducedDeadbeatCondition_iff, hasSubsystemDeadbeatCondition_iff, hmul]

/-- Universal existence of a reduced deadbeat gain `Khat` satisfying
`HasSubsystemDeadbeatCondition d Khat`. -/
theorem exists_hasSubsystemDeadbeatCondition (d : ColumnSpaceDecomp G m) :
    ∃ Khat : Matrix (Fin q) (Fin m) ℝ, HasSubsystemDeadbeatCondition d Khat := by
  obtain ⟨Khat, hKhat⟩ := exists_closedLoop_eq_of_rank_eq d.rank_F₁_transpose_mul_G 0
  refine ⟨Khat, hasSubsystemDeadbeatCondition_iff_isNilpotent.mpr ?_⟩
  rw [hKhat]
  exact IsNilpotent.zero

/-- Universal existence of a P-type ILC deadbeat gain `K` satisfying
`HasReducedDeadbeatCondition d K`. -/
theorem exists_hasReducedDeadbeatCondition (d : ColumnSpaceDecomp G m) :
    ∃ K : Matrix (Fin q) (Fin p) ℝ, HasReducedDeadbeatCondition d K :=
  let ⟨Khat, hKhat⟩ := exists_hasSubsystemDeadbeatCondition d
  ⟨Khat * d.F₁ᵀ, (hasReducedDeadbeatCondition_mul_F₁_transpose d Khat).mpr hKhat⟩

/-- Degree of the minimal polynomial of `1 - d.F₁ᵀ * G * K * d.H₁` under
`HasReducedDeadbeatCondition d K`. -/
theorem natDegree_minpoly_eq_nilpotencyIndex_of_hasReducedDeadbeatCondition
    {d : ColumnSpaceDecomp G m} {K : Matrix (Fin q) (Fin p) ℝ}
    (hK : HasReducedDeadbeatCondition d K) :
    (minpoly ℝ (1 - d.F₁ᵀ * G * K * d.H₁)).natDegree =
      nilpotencyIndex (1 - d.F₁ᵀ * G * K * d.H₁) :=
  natDegree_minpoly_eq_nilpotencyIndex (hasReducedDeadbeatCondition_iff_isNilpotent.mp hK)

/-- Degree of the minimal polynomial of `1 - d.F₁ᵀ * G * Khat` under
`HasSubsystemDeadbeatCondition d Khat`. -/
theorem natDegree_minpoly_eq_nilpotencyIndex_of_hasSubsystemDeadbeatCondition
    {d : ColumnSpaceDecomp G m} {Khat : Matrix (Fin q) (Fin m) ℝ}
    (hK : HasSubsystemDeadbeatCondition d Khat) :
    (minpoly ℝ (1 - d.F₁ᵀ * G * Khat)).natDegree =
      nilpotencyIndex (1 - d.F₁ᵀ * G * Khat) :=
  natDegree_minpoly_eq_nilpotencyIndex (hasSubsystemDeadbeatCondition_iff_isNilpotent.mp hK)

end DeadbeatConditions

/-! ### Step-wise equivalences and finite-iteration deadbeat convergence -/

section DeadbeatConvergence

variable {p q m : ℕ} {G : Matrix (Fin p) (Fin q) ℝ}

private lemma mulVec_eq_zero_iff_of_injective {r s : ℕ} {A : Matrix (Fin r) (Fin s) ℝ}
    (hinj : Function.Injective A.mulVec) (v : Fin s → ℝ) :
    A *ᵥ v = 0 ↔ v = 0 :=
  ⟨fun h ↦ hinj (by rw [h, mulVec_zero]), fun h ↦ by rw [h, mulVec_zero]⟩

private lemma isNilpotent_of_forall_exists_pow_mulVec_eq_zero {n : ℕ}
    {N : Matrix (Fin n) (Fin n) ℝ}
    (h : ∀ v : Fin n → ℝ, ∃ k : ℕ, N ^ k *ᵥ v = 0) : IsNilpotent N := by
  let step : Fin n → ℕ := fun j ↦ Classical.choose (h (Pi.single j 1))
  have hstep : ∀ j : Fin n, N ^ step j *ᵥ Pi.single j 1 = 0 := fun j ↦
    Classical.choose_spec (h (Pi.single j 1))
  let K : ℕ := Finset.univ.sup step
  refine ⟨K, ?_⟩
  ext i j
  have hj_le : step j ≤ K := Finset.le_sup (f := step) (Finset.mem_univ j)
  have hzero : N ^ K *ᵥ Pi.single j 1 = 0 := by
    rw [← Nat.sub_add_cancel hj_le, pow_add, ← mulVec_mulVec, hstep j, mulVec_zero]
  simpa [mulVec, dotProduct, Pi.single_apply] using congr_fun hzero i

private lemma exists_initial_residual_eq (d : ColumnSpaceDecomp G m) (Y_d : Fin p → ℝ)
    (v : Fin m → ℝ) :
    ∃ U₀ : Fin q → ℝ, d.F₁ᵀ *ᵥ (G *ᵥ U₀) - d.F₁ᵀ *ᵥ Y_d = v := by
  obtain ⟨U₀, hU₀⟩ := d.F₁_transpose_mul_G_mulVec_surjective (v + d.F₁ᵀ *ᵥ Y_d)
  refine ⟨U₀, ?_⟩
  rw [mulVec_mulVec, hU₀, add_sub_cancel_right]

private lemma exists_forall_lt_pow_mulVec_ne_zero {n : ℕ} {N : Matrix (Fin n) (Fin n) ℝ}
    (hn : 0 < n) (hN : IsNilpotent N) :
    ∃ v : Fin n → ℝ, ∀ k < nilpotencyIndex N, N ^ k *ᵥ v ≠ 0 := by
  have hne : N ^ (nilpotencyIndex N - 1) ≠ 0 := pow_nilpotencyIndex_sub_one_ne_zero hn hN
  have hex : ∃ v : Fin n → ℝ, N ^ (nilpotencyIndex N - 1) *ᵥ v ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hne
    ext i j
    simpa [mulVec, dotProduct, Pi.single_apply] using congr_fun (hall (Pi.single j 1)) i
  obtain ⟨v, hv⟩ := hex
  refine ⟨v, fun k hk hk0 ↦ hv ?_⟩
  have hle : k ≤ nilpotencyIndex N - 1 := by omega
  rw [← Nat.sub_add_cancel hle, pow_add, ← mulVec_mulVec, hk0, mulVec_zero]

private lemma existsUnique_pow_mulVec_stopping_step {n : ℕ} {N : Matrix (Fin n) (Fin n) ℝ}
    (hN : IsNilpotent N) (v : Fin n → ℝ) :
    ∃! ν₀ : ℕ, ν₀ ≤ nilpotencyIndex N ∧ ν₀ ≤ n ∧
      (∀ k < ν₀, N ^ k *ᵥ v ≠ 0) ∧ (∀ k ≥ ν₀, N ^ k *ᵥ v = 0) := by
  classical
  have hex : ∃ k : ℕ, N ^ k *ᵥ v = 0 :=
    ⟨nilpotencyIndex N, by rw [pow_nilpotencyIndex_eq_zero hN, zero_mulVec]⟩
  let ν₀ : ℕ := Nat.find hex
  have hν_spec : N ^ ν₀ *ᵥ v = 0 := Nat.find_spec hex
  have hν_le : ν₀ ≤ nilpotencyIndex N :=
    Nat.find_min' hex (by rw [pow_nilpotencyIndex_eq_zero hN, zero_mulVec])
  refine ⟨ν₀, ⟨hν_le, hν_le.trans (nilpotencyIndex_le_dim hN), fun k hk ↦ Nat.find_min hex hk,
    fun k hk ↦ ?_⟩, ?_⟩
  · rw [← Nat.sub_add_cancel hk, pow_add, ← mulVec_mulVec, hν_spec, mulVec_zero]
  · rintro ν' ⟨-, -, hlt', hge'⟩
    rcases lt_trichotomy ν' ν₀ with hlt | rfl | hgt
    · exact absurd (hge' ν' le_rfl) (Nat.find_min hex hlt)
    · rfl
    · exact absurd hν_spec (hlt' ν₀ hgt)

/-- Step-wise input equivalence: for trackable `Y_d` and invertible reduced matrix
`d.F₁ᵀ * G * K * d.H₁`, `ilcInput G K Y_d U₀ k = learnedInputLimit d K Y_d U₀` holds iff
`d.F₁ᵀ *ᵥ (G *ᵥ ilcInput G K Y_d U₀ k) = d.F₁ᵀ *ᵥ Y_d`. -/
theorem ilcInput_eq_learnedInputLimit_iff_F₁_transpose_mul_G {d : ColumnSpaceDecomp G m}
    {K : Matrix (Fin q) (Fin p) ℝ} {Y_d : Fin p → ℝ} (hY : IsTrackable G Y_d)
    (hM : IsUnit (d.F₁ᵀ * G * K * d.H₁)) (U₀ : Fin q → ℝ) (k : ℕ) :
    ilcInput G K Y_d U₀ k = learnedInputLimit d K Y_d U₀ ↔
      d.F₁ᵀ *ᵥ (G *ᵥ ilcInput G K Y_d U₀ k) = d.F₁ᵀ *ᵥ Y_d := by
  rw [← sub_eq_zero, ilcInput_sub_learnedInputLimit_eq hY hM U₀ k,
    ← F₁_transpose_mul_G_ilcInput_sub_eq_pow K hY U₀ k,
    mulVec_eq_zero_iff_of_injective (mulVec_K_mul_H₁_mul_inv_injective hM), sub_eq_zero]

/-- Step-wise output equivalence: for trackable `Y_d`, `ilcOutput G (ilcInput G K Y_d U₀ k) = Y_d`
holds iff `d.F₁ᵀ *ᵥ (G *ᵥ ilcInput G K Y_d U₀ k) = d.F₁ᵀ *ᵥ Y_d`. -/
theorem ilcOutput_ilcInput_eq_iff_F₁_transpose_mul_G (d : ColumnSpaceDecomp G m)
    (K : Matrix (Fin q) (Fin p) ℝ) {Y_d : Fin p → ℝ} (hY : IsTrackable G Y_d)
    (U₀ : Fin q → ℝ) (k : ℕ) :
    ilcOutput G (ilcInput G K Y_d U₀ k) = Y_d ↔
      d.F₁ᵀ *ᵥ (G *ᵥ ilcInput G K Y_d U₀ k) = d.F₁ᵀ *ᵥ Y_d := by
  rw [← sub_eq_zero, ilcOutput_ilcInput_sub_eq_H₁_mul_pow K hY U₀ k,
    ← F₁_transpose_mul_G_ilcInput_sub_eq_pow K hY U₀ k,
    mulVec_eq_zero_iff_of_injective d.H₁_mulVec_injective, sub_eq_zero]

/-- One-step recursion for the reduced residual `d.F₁ᵀ *ᵥ (G *ᵥ U_k) - d.F₁ᵀ *ᵥ Y_d` when `Y_d` is
trackable. -/
theorem F₁_transpose_mul_G_ilcInput_succ_sub (d : ColumnSpaceDecomp G m)
    (K : Matrix (Fin q) (Fin p) ℝ) {Y_d : Fin p → ℝ} (hY : IsTrackable G Y_d)
    (U₀ : Fin q → ℝ) (k : ℕ) :
    d.F₁ᵀ *ᵥ (G *ᵥ ilcInput G K Y_d U₀ (k + 1)) - d.F₁ᵀ *ᵥ Y_d =
      (1 - d.F₁ᵀ * G * K * d.H₁) *ᵥ
        (d.F₁ᵀ *ᵥ (G *ᵥ ilcInput G K Y_d U₀ k) - d.F₁ᵀ *ᵥ Y_d) := by
  rw [F₁_transpose_mul_G_ilcInput_sub_eq_pow K hY U₀ (k + 1),
    F₁_transpose_mul_G_ilcInput_sub_eq_pow K hY U₀ k, pow_succ', ← mulVec_mulVec]

/-- Reduced power-form equivalence for `d.F₁ᵀ *ᵥ (G *ᵥ ilcInput G K Y_d U₀ k) = d.F₁ᵀ *ᵥ Y_d`
when `Y_d` is trackable. -/
theorem F₁_transpose_mul_G_ilcInput_eq_iff_pow_eq_zero (d : ColumnSpaceDecomp G m)
    (K : Matrix (Fin q) (Fin p) ℝ) {Y_d : Fin p → ℝ} (hY : IsTrackable G Y_d)
    (U₀ : Fin q → ℝ) (k : ℕ) :
    d.F₁ᵀ *ᵥ (G *ᵥ ilcInput G K Y_d U₀ k) = d.F₁ᵀ *ᵥ Y_d ↔
      (1 - d.F₁ᵀ * G * K * d.H₁) ^ k *ᵥ (d.F₁ᵀ *ᵥ (G *ᵥ U₀) - d.F₁ᵀ *ᵥ Y_d) = 0 := by
  rw [← sub_eq_zero, F₁_transpose_mul_G_ilcInput_sub_eq_pow K hY U₀ k]

/-- Step-wise input equivalence under `K = Khat * d.F₁ᵀ` and `IsUnit (d.F₁ᵀ * G * Khat)`. -/
theorem ilcInput_mul_F₁_transpose_eq_untrackableInputLimit_iff_F₁_transpose_mul_G
    {d : ColumnSpaceDecomp G m} {Khat : Matrix (Fin q) (Fin m) ℝ}
    (hM : IsUnit (d.F₁ᵀ * G * Khat)) (Y_d : Fin p → ℝ) (U₀ : Fin q → ℝ) (k : ℕ) :
    ilcInput G (Khat * d.F₁ᵀ) Y_d U₀ k = untrackableInputLimit d Khat Y_d U₀ ↔
      d.F₁ᵀ *ᵥ (G *ᵥ ilcInput G (Khat * d.F₁ᵀ) Y_d U₀ k) = d.F₁ᵀ *ᵥ Y_d := by
  rw [← sub_eq_zero, ilcInput_mul_F₁_transpose_sub_untrackableInputLimit_eq hM Y_d U₀ k,
    ← F₁_transpose_mul_G_ilcInput_mul_F₁_transpose_sub_eq_pow d Khat Y_d U₀ k,
    mulVec_eq_zero_iff_of_injective (mulVec_Khat_mul_inv_injective hM), sub_eq_zero]

/-- Step-wise output equivalence under `K = Khat * d.F₁ᵀ`. -/
theorem ilcOutput_ilcInput_mul_F₁_transpose_eq_iff_F₁_transpose_mul_G
    (d : ColumnSpaceDecomp G m) (Khat : Matrix (Fin q) (Fin m) ℝ)
    (Y_d : Fin p → ℝ) (U₀ : Fin q → ℝ) (k : ℕ) :
    ilcOutput G (ilcInput G (Khat * d.F₁ᵀ) Y_d U₀ k) = (d.H₁ * d.F₁ᵀ) *ᵥ Y_d ↔
      d.F₁ᵀ *ᵥ (G *ᵥ ilcInput G (Khat * d.F₁ᵀ) Y_d U₀ k) = d.F₁ᵀ *ᵥ Y_d := by
  rw [← sub_eq_zero, ilcOutput_ilcInput_mul_F₁_transpose_sub_eq_H₁_mul_pow d Khat Y_d U₀ k,
    ← F₁_transpose_mul_G_ilcInput_mul_F₁_transpose_sub_eq_pow d Khat Y_d U₀ k,
    mulVec_eq_zero_iff_of_injective d.H₁_mulVec_injective, sub_eq_zero]

/-- One-step recursion for the reduced residual `d.F₁ᵀ *ᵥ (G *ᵥ U_k) - d.F₁ᵀ *ᵥ Y_d` under
`K = Khat * d.F₁ᵀ`. -/
theorem F₁_transpose_mul_G_ilcInput_mul_F₁_transpose_succ_sub
    (d : ColumnSpaceDecomp G m) (Khat : Matrix (Fin q) (Fin m) ℝ)
    (Y_d : Fin p → ℝ) (U₀ : Fin q → ℝ) (k : ℕ) :
    d.F₁ᵀ *ᵥ (G *ᵥ ilcInput G (Khat * d.F₁ᵀ) Y_d U₀ (k + 1)) - d.F₁ᵀ *ᵥ Y_d =
      (1 - d.F₁ᵀ * G * Khat) *ᵥ
        (d.F₁ᵀ *ᵥ (G *ᵥ ilcInput G (Khat * d.F₁ᵀ) Y_d U₀ k) - d.F₁ᵀ *ᵥ Y_d) := by
  rw [F₁_transpose_mul_G_ilcInput_mul_F₁_transpose_sub_eq_pow d Khat Y_d U₀ (k + 1),
    F₁_transpose_mul_G_ilcInput_mul_F₁_transpose_sub_eq_pow d Khat Y_d U₀ k, pow_succ',
    ← mulVec_mulVec]

/-- Reduced power-form equivalence under `K = Khat * d.F₁ᵀ`. -/
theorem F₁_transpose_mul_G_ilcInput_mul_F₁_transpose_eq_iff_pow_eq_zero
    (d : ColumnSpaceDecomp G m) (Khat : Matrix (Fin q) (Fin m) ℝ)
    (Y_d : Fin p → ℝ) (U₀ : Fin q → ℝ) (k : ℕ) :
    d.F₁ᵀ *ᵥ (G *ᵥ ilcInput G (Khat * d.F₁ᵀ) Y_d U₀ k) = d.F₁ᵀ *ᵥ Y_d ↔
      (1 - d.F₁ᵀ * G * Khat) ^ k *ᵥ (d.F₁ᵀ *ᵥ (G *ᵥ U₀) - d.F₁ᵀ *ᵥ Y_d) = 0 := by
  rw [← sub_eq_zero, F₁_transpose_mul_G_ilcInput_mul_F₁_transpose_sub_eq_pow d Khat Y_d U₀ k]

/-- Exact convergence of `ilcInput` and `ilcOutput` for all
`k ≥ nilpotencyIndex (1 - d.F₁ᵀ * G * K * d.H₁)` under `IsTrackable G Y_d` and
`HasReducedDeadbeatCondition d K`. -/
theorem ilcInput_and_output_eq_of_nilpotencyIndex_le {d : ColumnSpaceDecomp G m}
    {K : Matrix (Fin q) (Fin p) ℝ} {Y_d : Fin p → ℝ} (hY : IsTrackable G Y_d)
    (hK : HasReducedDeadbeatCondition d K) (U₀ : Fin q → ℝ) {k : ℕ}
    (hk : nilpotencyIndex (1 - d.F₁ᵀ * G * K * d.H₁) ≤ k) :
    ilcInput G K Y_d U₀ k = learnedInputLimit d K Y_d U₀ ∧
      ilcOutput G (ilcInput G K Y_d U₀ k) = Y_d := by
  have hM := isUnit_F₁_transpose_mul_G_mul_K_mul_H₁ hK.hasReducedGainCondition
  have hNil := hasReducedDeadbeatCondition_iff_isNilpotent.mp hK
  have hpow : (1 - d.F₁ᵀ * G * K * d.H₁) ^ k *ᵥ (d.F₁ᵀ *ᵥ (G *ᵥ U₀) - d.F₁ᵀ *ᵥ Y_d) = 0 := by
    rw [pow_eq_zero_of_nilpotencyIndex_le hNil hk, zero_mulVec]
  have hred := (F₁_transpose_mul_G_ilcInput_eq_iff_pow_eq_zero d K hY U₀ k).mpr hpow
  exact ⟨(ilcInput_eq_learnedInputLimit_iff_F₁_transpose_mul_G hY hM U₀ k).mpr hred,
    (ilcOutput_ilcInput_eq_iff_F₁_transpose_mul_G d K hY U₀ k).mpr hred⟩

/-- Uniform finite-iteration deadbeat convergence characterization for trackable desired
references. -/
theorem hasReducedDeadbeatCondition_iff_finite_convergence {d : ColumnSpaceDecomp G m}
    {K : Matrix (Fin q) (Fin p) ℝ} {Y_d : Fin p → ℝ} (hY : IsTrackable G Y_d) :
    HasReducedDeadbeatCondition d K ↔
      ∀ U₀ : Fin q → ℝ, ∃ ν ≤ m, ∃ U_d ∈ learnedInputSet d K Y_d,
        ∀ k ≥ ν, ilcInput G K Y_d U₀ k = U_d ∧ ilcOutput G (ilcInput G K Y_d U₀ k) = Y_d := by
  refine ⟨fun hK U₀ ↦ ?_, fun h ↦ ?_⟩
  · have hNil := hasReducedDeadbeatCondition_iff_isNilpotent.mp hK
    refine ⟨nilpotencyIndex (1 - d.F₁ᵀ * G * K * d.H₁), nilpotencyIndex_le_dim hNil,
      learnedInputLimit d K Y_d U₀, mem_learnedInputSet_iff.mpr ⟨U₀, rfl⟩,
      fun k hk ↦ ilcInput_and_output_eq_of_nilpotencyIndex_le hY hK U₀ hk⟩
  · rw [hasReducedDeadbeatCondition_iff_isNilpotent]
    refine isNilpotent_of_forall_exists_pow_mulVec_eq_zero fun v ↦ ?_
    obtain ⟨U₀, hU₀⟩ := exists_initial_residual_eq d Y_d v
    obtain ⟨ν, _, _, _, hν⟩ := h U₀
    have hout := (hν ν le_rfl).2
    have hpow := (F₁_transpose_mul_G_ilcInput_eq_iff_pow_eq_zero d K hY U₀ ν).mp
      ((ilcOutput_ilcInput_eq_iff_F₁_transpose_mul_G d K hY U₀ ν).mp hout)
    exact ⟨ν, hU₀ ▸ hpow⟩

/-- Sharp matrix nilpotency bound and full-horizon initial-input witness for trackable deadbeat ILC
when `0 < m`. -/
theorem deadbeat_convergence_of_hasReducedDeadbeatCondition {d : ColumnSpaceDecomp G m}
    {K : Matrix (Fin q) (Fin p) ℝ} {Y_d : Fin p → ℝ} (hY : IsTrackable G Y_d) (hm : 0 < m)
    (hK : HasReducedDeadbeatCondition d K) :
    let ν₁ := nilpotencyIndex (1 - d.F₁ᵀ * G * K * d.H₁)
    (1 ≤ ν₁ ∧ ν₁ ≤ m) ∧
      ((1 - d.F₁ᵀ * G * K * d.H₁) ^ (ν₁ - 1) ≠ 0 ∧
        (1 - d.F₁ᵀ * G * K * d.H₁) ^ ν₁ = 0) ∧
      (∀ U₀ : Fin q → ℝ, ∀ k ≥ ν₁,
        ilcInput G K Y_d U₀ k = learnedInputLimit d K Y_d U₀ ∧
          ilcOutput G (ilcInput G K Y_d U₀ k) = Y_d) ∧
      (∃ U₀ : Fin q → ℝ, ∀ k < ν₁,
        ilcInput G K Y_d U₀ k ≠ learnedInputLimit d K Y_d U₀ ∧
          ilcOutput G (ilcInput G K Y_d U₀ k) ≠ Y_d) := by
  dsimp only
  have hM := isUnit_F₁_transpose_mul_G_mul_K_mul_H₁ hK.hasReducedGainCondition
  have hNil := hasReducedDeadbeatCondition_iff_isNilpotent.mp hK
  refine ⟨⟨one_le_nilpotencyIndex hm hNil, nilpotencyIndex_le_dim hNil⟩,
    ⟨pow_nilpotencyIndex_sub_one_ne_zero hm hNil, pow_nilpotencyIndex_eq_zero hNil⟩,
    fun U₀ k hk ↦ ilcInput_and_output_eq_of_nilpotencyIndex_le hY hK U₀ hk, ?_⟩
  obtain ⟨v, hv⟩ := exists_forall_lt_pow_mulVec_ne_zero hm hNil
  obtain ⟨U₀, hU₀⟩ := exists_initial_residual_eq d Y_d v
  refine ⟨U₀, fun k hk ↦ ?_⟩
  have hpow_ne : (1 - d.F₁ᵀ * G * K * d.H₁) ^ k *ᵥ (d.F₁ᵀ *ᵥ (G *ᵥ U₀) - d.F₁ᵀ *ᵥ Y_d) ≠ 0 := by
    rw [hU₀]; exact hv k hk
  have hred_ne : d.F₁ᵀ *ᵥ (G *ᵥ ilcInput G K Y_d U₀ k) ≠ d.F₁ᵀ *ᵥ Y_d :=
    mt (F₁_transpose_mul_G_ilcInput_eq_iff_pow_eq_zero d K hY U₀ k).mp hpow_ne
  exact ⟨mt (ilcInput_eq_learnedInputLimit_iff_F₁_transpose_mul_G hY hM U₀ k).mp hred_ne,
    mt (ilcOutput_ilcInput_eq_iff_F₁_transpose_mul_G d K hY U₀ k).mp hred_ne⟩

/-- Unique per-trajectory exact stopping index
`ν₀ ≤ nilpotencyIndex (1 - d.F₁ᵀ * G * K * d.H₁) ≤ m` for any initial input `U₀` under trackable
deadbeat ILC. -/
theorem existsUnique_stopping_step_of_hasReducedDeadbeatCondition {d : ColumnSpaceDecomp G m}
    {K : Matrix (Fin q) (Fin p) ℝ} {Y_d : Fin p → ℝ} (hY : IsTrackable G Y_d)
    (hK : HasReducedDeadbeatCondition d K) (U₀ : Fin q → ℝ) :
    ∃! ν₀ : ℕ, ν₀ ≤ nilpotencyIndex (1 - d.F₁ᵀ * G * K * d.H₁) ∧ ν₀ ≤ m ∧
      (∀ k < ν₀, ilcInput G K Y_d U₀ k ≠ learnedInputLimit d K Y_d U₀ ∧
        ilcOutput G (ilcInput G K Y_d U₀ k) ≠ Y_d) ∧
      (∀ k ≥ ν₀, ilcInput G K Y_d U₀ k = learnedInputLimit d K Y_d U₀ ∧
        ilcOutput G (ilcInput G K Y_d U₀ k) = Y_d) := by
  have hM := isUnit_F₁_transpose_mul_G_mul_K_mul_H₁ hK.hasReducedGainCondition
  have hNil := hasReducedDeadbeatCondition_iff_isNilpotent.mp hK
  let v := d.F₁ᵀ *ᵥ (G *ᵥ U₀) - d.F₁ᵀ *ᵥ Y_d
  have hin : ∀ k : ℕ, ilcInput G K Y_d U₀ k = learnedInputLimit d K Y_d U₀ ↔
      (1 - d.F₁ᵀ * G * K * d.H₁) ^ k *ᵥ v = 0 := fun k ↦
    (ilcInput_eq_learnedInputLimit_iff_F₁_transpose_mul_G hY hM U₀ k).trans
      (F₁_transpose_mul_G_ilcInput_eq_iff_pow_eq_zero d K hY U₀ k)
  have hout : ∀ k : ℕ, ilcOutput G (ilcInput G K Y_d U₀ k) = Y_d ↔
      (1 - d.F₁ᵀ * G * K * d.H₁) ^ k *ᵥ v = 0 := fun k ↦
    (ilcOutput_ilcInput_eq_iff_F₁_transpose_mul_G d K hY U₀ k).trans
      (F₁_transpose_mul_G_ilcInput_eq_iff_pow_eq_zero d K hY U₀ k)
  obtain ⟨ν₀, ⟨hν_idx, hν_m, hlt, hge⟩, huniq⟩ := existsUnique_pow_mulVec_stopping_step hNil v
  refine ⟨ν₀, ⟨hν_idx, hν_m,
    fun k hk ↦ ⟨mt (hin k).mp (hlt k hk), mt (hout k).mp (hlt k hk)⟩,
    fun k hk ↦ ⟨(hin k).mpr (hge k hk), (hout k).mpr (hge k hk)⟩⟩, ?_⟩
  rintro ν' ⟨h1', h2', hlt', hge'⟩
  exact huniq ν' ⟨h1', h2', fun k hk ↦ mt (hin k).mpr (hlt' k hk).1,
    fun k hk ↦ (hin k).mp (hge' k hk).1⟩

/-- Exact convergence of `ilcInput` and `ilcOutput` under `K = Khat * d.F₁ᵀ` for all
`k ≥ nilpotencyIndex (1 - d.F₁ᵀ * G * Khat)` and arbitrary desired reference `Y_d`. -/
theorem ilcInput_mul_F₁_transpose_and_output_eq_of_nilpotencyIndex_le
    {d : ColumnSpaceDecomp G m} {Khat : Matrix (Fin q) (Fin m) ℝ}
    (hK : HasSubsystemDeadbeatCondition d Khat) (Y_d : Fin p → ℝ) (U₀ : Fin q → ℝ) {k : ℕ}
    (hk : nilpotencyIndex (1 - d.F₁ᵀ * G * Khat) ≤ k) :
    ilcInput G (Khat * d.F₁ᵀ) Y_d U₀ k = untrackableInputLimit d Khat Y_d U₀ ∧
      ilcOutput G (ilcInput G (Khat * d.F₁ᵀ) Y_d U₀ k) = (d.H₁ * d.F₁ᵀ) *ᵥ Y_d := by
  have hM := isUnit_F₁_transpose_mul_G_mul_Khat hK.hasSubsystemGainCondition
  have hNil := hasSubsystemDeadbeatCondition_iff_isNilpotent.mp hK
  have hpow : (1 - d.F₁ᵀ * G * Khat) ^ k *ᵥ (d.F₁ᵀ *ᵥ (G *ᵥ U₀) - d.F₁ᵀ *ᵥ Y_d) = 0 := by
    rw [pow_eq_zero_of_nilpotencyIndex_le hNil hk, zero_mulVec]
  have hred :=
    (F₁_transpose_mul_G_ilcInput_mul_F₁_transpose_eq_iff_pow_eq_zero d Khat Y_d U₀ k).mpr hpow
  exact ⟨(ilcInput_mul_F₁_transpose_eq_untrackableInputLimit_iff_F₁_transpose_mul_G
      hM Y_d U₀ k).mpr hred,
    (ilcOutput_ilcInput_mul_F₁_transpose_eq_iff_F₁_transpose_mul_G d Khat Y_d U₀ k).mpr hred⟩

/-- Uniform finite-iteration deadbeat convergence characterization under `K = Khat * d.F₁ᵀ` for
any desired reference `Y_d`, including untrackable references `¬ IsTrackable G Y_d`. -/
theorem hasSubsystemDeadbeatCondition_iff_finite_convergence {d : ColumnSpaceDecomp G m}
    {Khat : Matrix (Fin q) (Fin m) ℝ} (Y_d : Fin p → ℝ) :
    HasSubsystemDeadbeatCondition d Khat ↔
      ∀ U₀ : Fin q → ℝ, ∃ ν ≤ m, ∃ U_bar ∈ untrackableLearnedSet d Khat Y_d,
        ∀ k ≥ ν, ilcInput G (Khat * d.F₁ᵀ) Y_d U₀ k = U_bar ∧
          ilcOutput G (ilcInput G (Khat * d.F₁ᵀ) Y_d U₀ k) = (d.H₁ * d.F₁ᵀ) *ᵥ Y_d := by
  refine ⟨fun hK U₀ ↦ ?_, fun h ↦ ?_⟩
  · have hNil := hasSubsystemDeadbeatCondition_iff_isNilpotent.mp hK
    refine ⟨nilpotencyIndex (1 - d.F₁ᵀ * G * Khat), nilpotencyIndex_le_dim hNil,
      untrackableInputLimit d Khat Y_d U₀, mem_untrackableLearnedSet_iff.mpr ⟨U₀, rfl⟩,
      fun k hk ↦ ilcInput_mul_F₁_transpose_and_output_eq_of_nilpotencyIndex_le hK Y_d U₀ hk⟩
  · rw [hasSubsystemDeadbeatCondition_iff_isNilpotent]
    refine isNilpotent_of_forall_exists_pow_mulVec_eq_zero fun v ↦ ?_
    obtain ⟨U₀, hU₀⟩ := exists_initial_residual_eq d Y_d v
    obtain ⟨ν, _, _, _, hν⟩ := h U₀
    have hout := (hν ν le_rfl).2
    have hpow :=
      (F₁_transpose_mul_G_ilcInput_mul_F₁_transpose_eq_iff_pow_eq_zero d Khat Y_d U₀ ν).mp
        ((ilcOutput_ilcInput_mul_F₁_transpose_eq_iff_F₁_transpose_mul_G d Khat Y_d U₀ ν).mp hout)
    exact ⟨ν, hU₀ ▸ hpow⟩

/-- Sharp matrix nilpotency bound and full-horizon initial-input witness under `K = Khat * d.F₁ᵀ`
when `0 < m`, valid for any `Y_d` including `¬ IsTrackable G Y_d`. -/
theorem deadbeat_convergence_of_hasSubsystemDeadbeatCondition {d : ColumnSpaceDecomp G m}
    {Khat : Matrix (Fin q) (Fin m) ℝ} (hm : 0 < m) (hK : HasSubsystemDeadbeatCondition d Khat)
    (Y_d : Fin p → ℝ) :
    let ν₂ := nilpotencyIndex (1 - d.F₁ᵀ * G * Khat)
    (1 ≤ ν₂ ∧ ν₂ ≤ m) ∧
      ((1 - d.F₁ᵀ * G * Khat) ^ (ν₂ - 1) ≠ 0 ∧ (1 - d.F₁ᵀ * G * Khat) ^ ν₂ = 0) ∧
      (∀ U₀ : Fin q → ℝ, ∀ k ≥ ν₂,
        ilcInput G (Khat * d.F₁ᵀ) Y_d U₀ k = untrackableInputLimit d Khat Y_d U₀ ∧
          ilcOutput G (ilcInput G (Khat * d.F₁ᵀ) Y_d U₀ k) = (d.H₁ * d.F₁ᵀ) *ᵥ Y_d) ∧
      (∃ U₀ : Fin q → ℝ, ∀ k < ν₂,
        ilcInput G (Khat * d.F₁ᵀ) Y_d U₀ k ≠ untrackableInputLimit d Khat Y_d U₀ ∧
          ilcOutput G (ilcInput G (Khat * d.F₁ᵀ) Y_d U₀ k) ≠ (d.H₁ * d.F₁ᵀ) *ᵥ Y_d) := by
  dsimp only
  have hM := isUnit_F₁_transpose_mul_G_mul_Khat hK.hasSubsystemGainCondition
  have hNil := hasSubsystemDeadbeatCondition_iff_isNilpotent.mp hK
  refine ⟨⟨one_le_nilpotencyIndex hm hNil, nilpotencyIndex_le_dim hNil⟩,
    ⟨pow_nilpotencyIndex_sub_one_ne_zero hm hNil, pow_nilpotencyIndex_eq_zero hNil⟩,
    fun U₀ k hk ↦ ilcInput_mul_F₁_transpose_and_output_eq_of_nilpotencyIndex_le hK Y_d U₀ hk, ?_⟩
  obtain ⟨v, hv⟩ := exists_forall_lt_pow_mulVec_ne_zero hm hNil
  obtain ⟨U₀, hU₀⟩ := exists_initial_residual_eq d Y_d v
  refine ⟨U₀, fun k hk ↦ ?_⟩
  have hpow_ne : (1 - d.F₁ᵀ * G * Khat) ^ k *ᵥ (d.F₁ᵀ *ᵥ (G *ᵥ U₀) - d.F₁ᵀ *ᵥ Y_d) ≠ 0 := by
    rw [hU₀]; exact hv k hk
  have hred_ne : d.F₁ᵀ *ᵥ (G *ᵥ ilcInput G (Khat * d.F₁ᵀ) Y_d U₀ k) ≠ d.F₁ᵀ *ᵥ Y_d :=
    mt (F₁_transpose_mul_G_ilcInput_mul_F₁_transpose_eq_iff_pow_eq_zero d Khat Y_d U₀ k).mp
      hpow_ne
  exact ⟨mt (ilcInput_mul_F₁_transpose_eq_untrackableInputLimit_iff_F₁_transpose_mul_G
      hM Y_d U₀ k).mp hred_ne,
    mt (ilcOutput_ilcInput_mul_F₁_transpose_eq_iff_F₁_transpose_mul_G d Khat Y_d U₀ k).mp
      hred_ne⟩

/-- Unique per-trajectory exact stopping index `ν₀ ≤ nilpotencyIndex (1 - d.F₁ᵀ * G * Khat) ≤ m`
for any `Y_d` and initial input `U₀` under `K = Khat * d.F₁ᵀ`. -/
theorem existsUnique_stopping_step_of_hasSubsystemDeadbeatCondition {d : ColumnSpaceDecomp G m}
    {Khat : Matrix (Fin q) (Fin m) ℝ} (hK : HasSubsystemDeadbeatCondition d Khat)
    (Y_d : Fin p → ℝ) (U₀ : Fin q → ℝ) :
    ∃! ν₀ : ℕ, ν₀ ≤ nilpotencyIndex (1 - d.F₁ᵀ * G * Khat) ∧ ν₀ ≤ m ∧
      (∀ k < ν₀, ilcInput G (Khat * d.F₁ᵀ) Y_d U₀ k ≠ untrackableInputLimit d Khat Y_d U₀ ∧
        ilcOutput G (ilcInput G (Khat * d.F₁ᵀ) Y_d U₀ k) ≠ (d.H₁ * d.F₁ᵀ) *ᵥ Y_d) ∧
      (∀ k ≥ ν₀, ilcInput G (Khat * d.F₁ᵀ) Y_d U₀ k = untrackableInputLimit d Khat Y_d U₀ ∧
        ilcOutput G (ilcInput G (Khat * d.F₁ᵀ) Y_d U₀ k) = (d.H₁ * d.F₁ᵀ) *ᵥ Y_d) := by
  have hM := isUnit_F₁_transpose_mul_G_mul_Khat hK.hasSubsystemGainCondition
  have hNil := hasSubsystemDeadbeatCondition_iff_isNilpotent.mp hK
  let v := d.F₁ᵀ *ᵥ (G *ᵥ U₀) - d.F₁ᵀ *ᵥ Y_d
  have hin : ∀ k : ℕ,
      ilcInput G (Khat * d.F₁ᵀ) Y_d U₀ k = untrackableInputLimit d Khat Y_d U₀ ↔
        (1 - d.F₁ᵀ * G * Khat) ^ k *ᵥ v = 0 := fun k ↦
    (ilcInput_mul_F₁_transpose_eq_untrackableInputLimit_iff_F₁_transpose_mul_G hM Y_d U₀ k).trans
      (F₁_transpose_mul_G_ilcInput_mul_F₁_transpose_eq_iff_pow_eq_zero d Khat Y_d U₀ k)
  have hout : ∀ k : ℕ,
      ilcOutput G (ilcInput G (Khat * d.F₁ᵀ) Y_d U₀ k) = (d.H₁ * d.F₁ᵀ) *ᵥ Y_d ↔
        (1 - d.F₁ᵀ * G * Khat) ^ k *ᵥ v = 0 := fun k ↦
    (ilcOutput_ilcInput_mul_F₁_transpose_eq_iff_F₁_transpose_mul_G d Khat Y_d U₀ k).trans
      (F₁_transpose_mul_G_ilcInput_mul_F₁_transpose_eq_iff_pow_eq_zero d Khat Y_d U₀ k)
  obtain ⟨ν₀, ⟨hν_idx, hν_m, hlt, hge⟩, huniq⟩ := existsUnique_pow_mulVec_stopping_step hNil v
  refine ⟨ν₀, ⟨hν_idx, hν_m,
    fun k hk ↦ ⟨mt (hin k).mp (hlt k hk), mt (hout k).mp (hlt k hk)⟩,
    fun k hk ↦ ⟨(hin k).mpr (hge k hk), (hout k).mpr (hge k hk)⟩⟩, ?_⟩
  rintro ν' ⟨h1', h2', hlt', hge'⟩
  exact huniq ν' ⟨h1', h2', fun k hk ↦ mt (hin k).mpr (hlt' k hk).1,
    fun k hk ↦ (hin k).mp (hge' k hk).1⟩

/-- For trackable `Y_d` and deadbeat gain `K`, every iterate
`k ≥ nilpotencyIndex (1 - d.F₁ᵀ * G * K * d.H₁)` solves the LAE `G *ᵥ U = Y_d`. -/
theorem mem_solutionSet_ilcInput_of_hasReducedDeadbeatCondition {d : ColumnSpaceDecomp G m}
    {K : Matrix (Fin q) (Fin p) ℝ} {Y_d : Fin p → ℝ} (hY : IsTrackable G Y_d)
    (hK : HasReducedDeadbeatCondition d K) (U₀ : Fin q → ℝ) {k : ℕ}
    (hk : nilpotencyIndex (1 - d.F₁ᵀ * G * K * d.H₁) ≤ k) :
    ilcInput G K Y_d U₀ k ∈ solutionSet G Y_d := by
  rw [(ilcInput_and_output_eq_of_nilpotencyIndex_le hY hK U₀ hk).1,
    ← learnedInputSet_eq_solutionSet hY hK.hasReducedGainCondition]
  exact mem_learnedInputSet_iff.mpr ⟨U₀, rfl⟩

/-- When `d.H₁ᵀ * d.H₂ = 0` and `HasSubsystemDeadbeatCondition d Khat`, every iterate
`k ≥ nilpotencyIndex (1 - d.F₁ᵀ * G * Khat)` is a Euclidean least-squares solution for `Y_d`. -/
theorem isLeastSquaresSolution_ilcInput_of_hasSubsystemDeadbeatCondition
    {d : ColumnSpaceDecomp G m} {Khat : Matrix (Fin q) (Fin m) ℝ}
    (hK : HasSubsystemDeadbeatCondition d Khat) (horth : d.H₁ᵀ * d.H₂ = 0)
    (Y_d : Fin p → ℝ) (U₀ : Fin q → ℝ) {k : ℕ}
    (hk : nilpotencyIndex (1 - d.F₁ᵀ * G * Khat) ≤ k) :
    IsLeastSquaresSolution G Y_d (ilcInput G (Khat * d.F₁ᵀ) Y_d U₀ k) := by
  rw [(ilcInput_mul_F₁_transpose_and_output_eq_of_nilpotencyIndex_le hK Y_d U₀ hk).1]
  exact (isLeastSquaresSolution_untrackableInputLimit_of_H₁_transpose_mul_H₂_eq_zero
    hK.hasSubsystemGainCondition horth Y_d U₀).1

end DeadbeatConvergence

end Papers.arxiv_2101_04345
