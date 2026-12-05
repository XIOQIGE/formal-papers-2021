module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Akbary, Zafer Selcuk Aygin, "Sums of
   triangular numbers and sums of squares", arXiv:2107.00787, https://arxiv.org/abs/2107.00787,
   DOI: https://doi.org/10.1016/j.jmaa.2022.126580. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.NumberTheory.ModularForms.JacobiTheta.OneVariable
public import TauCeti.NumberTheory.ArithmeticFunction.TwistedDivisorSum
public import TauCeti.NumberTheory.DirichletCharacter.GeneralizedBernoulli
public import TauCeti.NumberTheory.LegendreSymbol.KroneckerSymbol
import PaperLib.NumberTheory.LegendreSymbol.GaussSum
import Mathlib.NumberTheory.LSeries.Dirichlet
import TauCeti.NumberTheory.DirichletCharacter.LValues
import TauCeti.Topology.Algebra.InfiniteSum.NatInt

/-!
# Core Definitions for Sums of Triangular Numbers and Sums of Squares

This file introduces the foundational objects from Sections 1–6 of Akbary and Aygin
(`arXiv:2107.00787`), restated on canonical Mathlib and TauCeti carriers.

## Main declarations

* `Papers.arxiv_2107_00787.N`, `NStar`, `NTilde`, `triCount`: representation counts for sums of
  squares, odd squares, squares with at least one odd component, and triangular numbers with
  coefficients `1` (`a` copies) and `3` (`b` copies).
* `Papers.arxiv_2107_00787.NStar_eight_mul_add`, `NTilde_eq_sub`: exact arithmetic
  identities relating `N*` to triangular representation counts and `\widetilde{N}` to `N`.
* `Papers.arxiv_2107_00787.chi1`, `chiNeg3`, `chiNeg4`, `chi12` (and rational counterparts
  `chi1Rat`, `chiNeg3Rat`, `chiNeg4Rat`, `chi12Rat`): primitive Kronecker characters
  `TauCeti.kroneckerChar` for `D ∈ {1, -3, -4, 12}`.
* `Papers.arxiv_2107_00787.sigmaTwisted`, `sigmaTwistedRat`: twisted divisor sums
  `σ_k(ε, ψ; n)`.
* `Papers.arxiv_2107_00787.phi`, `psi`, `psi8`: classical theta generating series.
* `Papers.arxiv_2107_00787.delta`, `S`, `STilde`, `limitRatioN`, `limitRatioNTilde`,
  `limitRatioNMod8`: exceptional exact-relation sets, deltas, and asymptotic ratios.

## Source correspondence

* Section 1 (`N`, `N^*`, `\widetilde{N}`, `S`, `\widetilde{S}`, `\delta(a, b, \nu)`,
  `\varphi`, `\Psi`, `\Psi_8`, `\alpha_n`, `\beta_n`), equations (1.1)–(1.23).
* Section 2 (`\chi_D`, `\sigma_k(\varepsilon, \psi; n)`, `B_{k,\chi}`).

## Formalization notes

None in the definitions (see `## Formalization Notes` in `Papers/arxiv_2107_00787/README.md` for
statement-level notes).
-/

public section

open Complex Real Filter
open UpperHalfPlane hiding I
open scoped BigOperators UpperHalfPlane

namespace Papers.arxiv_2107_00787

/-! ### Representation counts -/

private lemma abs_le_of_sq_sum_eq {a b n : ℕ} {x : Fin a → ℤ} {y : Fin b → ℤ}
    (h : ∑ i, x i ^ 2 + 3 * ∑ j, y j ^ 2 = (n : ℤ)) :
    (∀ i, x i ∈ Finset.Icc (-(n : ℤ)) n) ∧ (∀ j, y j ∈ Finset.Icc (-(n : ℤ)) n) := by
  have hx_nonneg : 0 ≤ ∑ i, x i ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hy_nonneg : 0 ≤ ∑ j, y j ^ 2 := Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  constructor
  · intro i
    have hi : x i ^ 2 ≤ (n : ℤ) := by
      have hle : x i ^ 2 ≤ ∑ i', x i' ^ 2 :=
        Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
      omega
    have hnn : (n : ℤ) ≤ (n : ℤ) * (n : ℤ) := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · have h1 : (1 : ℤ) ≤ n := by omega
        nlinarith
    have hsq : x i ^ 2 ≤ (n : ℤ) ^ 2 := by nlinarith
    exact Finset.mem_Icc.mpr (abs_le_of_sq_le_sq' hsq (Int.natCast_nonneg n))
  · intro j
    have hj : y j ^ 2 ≤ (n : ℤ) := by
      have hle : y j ^ 2 ≤ ∑ j', y j' ^ 2 :=
        Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
      omega
    have hnn : (n : ℤ) ≤ (n : ℤ) * (n : ℤ) := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · have h1 : (1 : ℤ) ≤ n := by omega
        nlinarith
    have hsq : y j ^ 2 ≤ (n : ℤ) ^ 2 := by nlinarith
    exact Finset.mem_Icc.mpr (abs_le_of_sq_le_sq' hsq (Int.natCast_nonneg n))

private lemma tri_nonneg (k : ℤ) : 0 ≤ k * (k - 1) / 2 := by
  have hk : 0 ≤ k * (k - 1) := by
    rcases le_or_gt k 0 with hk0 | hk0
    · exact mul_nonneg_of_nonpos_of_nonpos hk0 (by omega)
    · exact mul_nonneg (by omega) (by omega)
  exact Int.ediv_nonneg hk (by decide)

private lemma tri_abs_le {k : ℤ} {n : ℕ} (hk : k * (k - 1) / 2 ≤ n) :
    k ∈ Finset.Icc (-((n : ℤ) + 1)) ((n : ℤ) + 1) := by
  rw [Finset.mem_Icc]
  have heven : Even (k * (k - 1)) := by
    rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact ⟨m * (m + m - 1), by ring⟩
    · exact ⟨(2 * m + 1) * m, by ring⟩
  obtain ⟨t, ht⟩ := heven
  have hmul : k * (k - 1) ≤ 2 * (n : ℤ) := by
    have hdiv : k * (k - 1) / 2 = t := by
      rw [ht, show t + t = 2 * t by ring, Int.mul_ediv_cancel_left _ (by decide)]
    omega
  constructor <;> nlinarith

/-- `N a b n` is the number of integer tuples `(x, y) ∈ ℤ^a × ℤ^b` satisfying
`x₁² + ⋯ + xₐ² + 3(y₁² + ⋯ + y_b²) = n`. -/
noncomputable def N (a b n : ℕ) : ℕ :=
  Nat.card { p : (Fin a → ℤ) × (Fin b → ℤ) //
    ∑ i, p.1 i ^ 2 + 3 * ∑ j, p.2 j ^ 2 = (n : ℤ) }

/-- Unfolding lemma for `N`. -/
theorem N_def (a b n : ℕ) :
    N a b n = Nat.card { p : (Fin a → ℤ) × (Fin b → ℤ) //
      ∑ i, p.1 i ^ 2 + 3 * ∑ j, p.2 j ^ 2 = (n : ℤ) } := by rw [N]

/-- The set of representations counted by `N a b n` is finite. -/
theorem finite_N_set (a b n : ℕ) :
    { p : (Fin a → ℤ) × (Fin b → ℤ) |
      ∑ i, p.1 i ^ 2 + 3 * ∑ j, p.2 j ^ 2 = (n : ℤ) }.Finite := by
  let B : Finset ((Fin a → ℤ) × (Fin b → ℤ)) :=
    (Fintype.piFinset fun _ : Fin a ↦ Finset.Icc (-(n : ℤ)) n) ×ˢ
      (Fintype.piFinset fun _ : Fin b ↦ Finset.Icc (-(n : ℤ)) n)
  refine (Finset.finite_toSet B).subset fun p hp ↦ ?_
  have ⟨h1, h2⟩ := abs_le_of_sq_sum_eq hp
  simp only [B, Finset.mem_coe, Finset.mem_product, Fintype.mem_piFinset]
  exact ⟨h1, h2⟩

/-- `N* a b n` is the number of integer tuples `(x, y) ∈ ℤ^a × ℤ^b` with all components odd
satisfying `x₁² + ⋯ + xₐ² + 3(y₁² + ⋯ + y_b²) = n`. -/
noncomputable def NStar (a b n : ℕ) : ℕ :=
  Nat.card { p : (Fin a → ℤ) × (Fin b → ℤ) //
    (∀ i, Odd (p.1 i)) ∧ (∀ j, Odd (p.2 j)) ∧
      ∑ i, p.1 i ^ 2 + 3 * ∑ j, p.2 j ^ 2 = (n : ℤ) }

/-- Unfolding lemma for `NStar`. -/
theorem NStar_def (a b n : ℕ) :
    NStar a b n = Nat.card { p : (Fin a → ℤ) × (Fin b → ℤ) //
      (∀ i, Odd (p.1 i)) ∧ (∀ j, Odd (p.2 j)) ∧
        ∑ i, p.1 i ^ 2 + 3 * ∑ j, p.2 j ^ 2 = (n : ℤ) } := by rw [NStar]

/-- The set of representations counted by `NStar a b n` is finite. -/
theorem finite_NStar_set (a b n : ℕ) :
    { p : (Fin a → ℤ) × (Fin b → ℤ) |
      (∀ i, Odd (p.1 i)) ∧ (∀ j, Odd (p.2 j)) ∧
        ∑ i, p.1 i ^ 2 + 3 * ∑ j, p.2 j ^ 2 = (n : ℤ) }.Finite :=
  (finite_N_set a b n).subset fun _ hp ↦ hp.2.2

/-- `triCount a b n` is the number of integer tuples `(x, y) ∈ ℤ^a × ℤ^b` representing `n` as
`∑ xᵢ(xᵢ - 1)/2 + 3 ∑ yⱼ(yⱼ - 1)/2`. -/
noncomputable def triCount (a b n : ℕ) : ℕ :=
  Nat.card { p : (Fin a → ℤ) × (Fin b → ℤ) //
    ∑ i, p.1 i * (p.1 i - 1) / 2 + 3 * ∑ j, p.2 j * (p.2 j - 1) / 2 = (n : ℤ) }

/-- Unfolding lemma for `triCount`. -/
theorem triCount_def (a b n : ℕ) :
    triCount a b n = Nat.card { p : (Fin a → ℤ) × (Fin b → ℤ) //
      ∑ i, p.1 i * (p.1 i - 1) / 2 + 3 * ∑ j, p.2 j * (p.2 j - 1) / 2 = (n : ℤ) } := by
  rw [triCount]

/-- The set of representations counted by `triCount a b n` is finite. -/
theorem finite_triCount_set (a b n : ℕ) :
    { p : (Fin a → ℤ) × (Fin b → ℤ) |
      ∑ i, p.1 i * (p.1 i - 1) / 2 + 3 * ∑ j, p.2 j * (p.2 j - 1) / 2 = (n : ℤ) }.Finite := by
  let I := Finset.Icc (-((n : ℤ) + 1)) ((n : ℤ) + 1)
  let B : Finset ((Fin a → ℤ) × (Fin b → ℤ)) :=
    (Fintype.piFinset fun _ : Fin a ↦ I) ×ˢ (Fintype.piFinset fun _ : Fin b ↦ I)
  refine (Finset.finite_toSet B).subset fun p hp ↦ ?_
  rw [Set.mem_ofPred_eq] at hp
  have h1_nonneg : 0 ≤ ∑ i, p.1 i * (p.1 i - 1) / 2 :=
    Finset.sum_nonneg fun i _ ↦ tri_nonneg _
  have h2_nonneg : 0 ≤ ∑ j, p.2 j * (p.2 j - 1) / 2 :=
    Finset.sum_nonneg fun j _ ↦ tri_nonneg _
  simp only [B, Finset.mem_coe, Finset.mem_product, Fintype.mem_piFinset]
  refine ⟨fun i ↦ tri_abs_le ?_, fun j ↦ tri_abs_le ?_⟩
  · have hle : p.1 i * (p.1 i - 1) / 2 ≤ ∑ i', p.1 i' * (p.1 i' - 1) / 2 :=
      Finset.single_le_sum (fun _ _ ↦ tri_nonneg _) (Finset.mem_univ i)
    omega
  · have hle : p.2 j * (p.2 j - 1) / 2 ≤ ∑ j', p.2 j' * (p.2 j' - 1) / 2 :=
      Finset.single_le_sum (fun _ _ ↦ tri_nonneg _) (Finset.mem_univ j)
    omega

/-- `NTilde a b n` (`\widetilde{N}(a, b; n)`) is the number of representations of `n` as a sum
of squares with coefficients `1` and `3` having at least one odd component. -/
noncomputable def NTilde (a b n : ℕ) : ℕ :=
  Nat.card { p : (Fin a → ℤ) × (Fin b → ℤ) //
    ((∃ i, Odd (p.1 i)) ∨ (∃ j, Odd (p.2 j))) ∧
      ∑ i, p.1 i ^ 2 + 3 * ∑ j, p.2 j ^ 2 = (n : ℤ) }

/-- Unfolding lemma for `NTilde`. -/
theorem NTilde_def (a b n : ℕ) :
    NTilde a b n = Nat.card { p : (Fin a → ℤ) × (Fin b → ℤ) //
      ((∃ i, Odd (p.1 i)) ∨ (∃ j, Odd (p.2 j))) ∧
        ∑ i, p.1 i ^ 2 + 3 * ∑ j, p.2 j ^ 2 = (n : ℤ) } := by rw [NTilde]

/-- The set of representations counted by `NTilde a b n` is finite. -/
theorem finite_NTilde_set (a b n : ℕ) :
    { p : (Fin a → ℤ) × (Fin b → ℤ) |
      ((∃ i, Odd (p.1 i)) ∨ (∃ j, Odd (p.2 j))) ∧
        ∑ i, p.1 i ^ 2 + 3 * ∑ j, p.2 j ^ 2 = (n : ℤ) }.Finite :=
  (finite_N_set a b n).subset fun _ hp ↦ hp.2

/-- Every odd-square representation of `8n + a + 3b` corresponds bijectively to a representation
of `n` as a sum of triangular numbers (`main.tex` Section 1). -/
theorem NStar_eight_mul_add (a b n : ℕ) :
    NStar a b (8 * n + a + 3 * b) = triCount a b n := by
  rw [NStar_def, triCount_def]
  have hstep (x : ℤ) : (2 * x - 1) ^ 2 = 8 * (x * (x - 1) / 2) + 1 := by
    have heven : Even (x * (x - 1)) := by
      rcases Int.even_or_odd x with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · exact ⟨m * (m + m - 1), by ring⟩
      · exact ⟨(2 * m + 1) * m, by ring⟩
    obtain ⟨t, ht⟩ := heven
    have hdiv : x * (x - 1) / 2 = t := by
      rw [ht, show t + t = 2 * t by ring, Int.mul_ediv_cancel_left _ (by decide)]
    rw [hdiv]
    linarith [ht]
  refine Nat.card_congr ?_
  refine
    { toFun := fun p ↦ ⟨(fun i ↦ (p.1.1 i + 1) / 2, fun j ↦ (p.1.2 j + 1) / 2), ?_⟩
      invFun := fun q ↦ ⟨(fun i ↦ 2 * q.1.1 i - 1, fun j ↦ 2 * q.1.2 j - 1), ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · rcases p with ⟨⟨x, y⟩, hxo, hyo, hsum⟩
    dsimp only at hxo hyo hsum
    have hx' : ∀ i, 2 * ((x i + 1) / 2) - 1 = x i := fun i ↦ by
      obtain ⟨k, hk⟩ := hxo i
      have h1 : x i + 1 = 2 * (k + 1) := by rw [hk]; ring
      rw [h1, Int.mul_ediv_cancel_left _ (by decide), hk]; ring
    have hy' : ∀ j, 2 * ((y j + 1) / 2) - 1 = y j := fun j ↦ by
      obtain ⟨k, hk⟩ := hyo j
      have h1 : y j + 1 = 2 * (k + 1) := by rw [hk]; ring
      rw [h1, Int.mul_ediv_cancel_left _ (by decide), hk]; ring
    have h1 : ∑ i : Fin a, x i ^ 2 =
        8 * (∑ i : Fin a, ((x i + 1) / 2) * (((x i + 1) / 2) - 1) / 2) + (a : ℤ) := by
      calc ∑ i : Fin a, x i ^ 2
          = ∑ i : Fin a, (8 * (((x i + 1) / 2) * (((x i + 1) / 2) - 1) / 2) + 1) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [← hstep, hx' i]
        _ = _ := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
                Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have h2 : ∑ j : Fin b, y j ^ 2 =
        8 * (∑ j : Fin b, ((y j + 1) / 2) * (((y j + 1) / 2) - 1) / 2) + (b : ℤ) := by
      calc ∑ j : Fin b, y j ^ 2
          = ∑ j : Fin b, (8 * (((y j + 1) / 2) * (((y j + 1) / 2) - 1) / 2) + 1) := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [← hstep, hy' j]
        _ = _ := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
                Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    dsimp only
    push_cast at hsum
    omega
  · rcases q with ⟨⟨x, y⟩, hsum⟩
    dsimp only at hsum
    refine ⟨fun i ↦ ⟨x i - 1, by ring⟩, fun j ↦ ⟨y j - 1, by ring⟩, ?_⟩
    have h1 : ∑ i : Fin a, (2 * x i - 1) ^ 2 =
        8 * (∑ i : Fin a, x i * (x i - 1) / 2) + (a : ℤ) := by
      simp_rw [hstep, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have h2 : ∑ j : Fin b, (2 * y j - 1) ^ 2 =
        8 * (∑ j : Fin b, y j * (y j - 1) / 2) + (b : ℤ) := by
      simp_rw [hstep, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    dsimp only
    push_cast
    omega
  · rintro ⟨⟨x, y⟩, hxo, hyo, hsum⟩
    dsimp only at hxo hyo
    ext i
    · dsimp; obtain ⟨k, hk⟩ := hxo i
      have h1 : x i + 1 = 2 * (k + 1) := by rw [hk]; ring
      rw [h1, Int.mul_ediv_cancel_left _ (by decide), hk]; ring
    · dsimp; obtain ⟨k, hk⟩ := hyo i
      have h1 : y i + 1 = 2 * (k + 1) := by rw [hk]; ring
      rw [h1, Int.mul_ediv_cancel_left _ (by decide), hk]; ring
  · rintro ⟨⟨x, y⟩, hsum⟩
    ext i <;> dsimp <;> omega

/-- All-even representations of `4m` biject with `N a b m`, giving `N a b (n / 4) ≤ N a b n` when
`4 ∣ n`. -/
theorem N_div_four_le (a b : ℕ) {n : ℕ} (hn : 4 ∣ n) : N a b (n / 4) ≤ N a b n := by
  classical
  have _ : Finite { p : (Fin a → ℤ) × (Fin b → ℤ) //
      ∑ i, p.1 i ^ 2 + 3 * ∑ j, p.2 j ^ 2 = (n : ℤ) } := finite_N_set a b n
  rw [N_def, N_def]
  obtain ⟨m, rfl⟩ := hn
  rw [Nat.mul_div_right _ (by decide)]
  refine Nat.card_le_card_of_injective (fun p ↦ ⟨(fun i ↦ 2 * p.1.1 i, fun j ↦ 2 * p.1.2 j), ?_⟩)
    fun p q h ↦ ?_
  · have hs : ∑ i, (2 * p.1.1 i) ^ 2 + 3 * ∑ j, (2 * p.1.2 j) ^ 2 =
        4 * (∑ i, p.1.1 i ^ 2 + 3 * ∑ j, p.1.2 j ^ 2) := by
      have h1 : ∑ i : Fin a, (2 * p.1.1 i) ^ 2 = 4 * ∑ i : Fin a, p.1.1 i ^ 2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      have h2 : ∑ j : Fin b, (2 * p.1.2 j) ^ 2 = 4 * ∑ j : Fin b, p.1.2 j ^ 2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [h1, h2]; ring
    rw [hs, p.2]
    push_cast; ring
  · refine Subtype.ext (Prod.ext ?_ ?_) <;> ext i
    · have h1 := congrFun (congrArg Prod.fst (congrArg Subtype.val h)) i
      dsimp at h1; omega
    · have h2 := congrFun (congrArg Prod.snd (congrArg Subtype.val h)) i
      dsimp at h2; omega

/-- Identity `(1.7)` (`n-tilden`): `\widetilde{N}(a, b; n) = N(a, b; n) - N(a, b; n / 4)` when
`4 ∣ n`, and `N(a, b; n)` otherwise. -/
theorem NTilde_eq_sub (a b n : ℕ) :
    NTilde a b n = N a b n - if 4 ∣ n then N a b (n / 4) else 0 := by
  classical
  have _ : Finite { p : (Fin a → ℤ) × (Fin b → ℤ) //
      ∑ i, p.1 i ^ 2 + 3 * ∑ j, p.2 j ^ 2 = (n : ℤ) } := finite_N_set a b n
  let S_N := { p : (Fin a → ℤ) × (Fin b → ℤ) //
    ∑ i, p.1 i ^ 2 + 3 * ∑ j, p.2 j ^ 2 = (n : ℤ) }
  let P : S_N → Prop := fun p ↦ (∃ i, Odd (p.1.1 i)) ∨ (∃ j, Odd (p.1.2 j))
  have hsplit : Nat.card { p : S_N // P p } + Nat.card { p : S_N // ¬ P p } = Nat.card S_N := by
    have h1 : Fintype S_N := Fintype.ofFinite S_N
    simp only [Nat.card_eq_fintype_card]
    have hcompl := Fintype.card_subtype_compl P
    have hle := Fintype.card_subtype_le P
    omega
  have hodd : Nat.card { p : S_N // P p } = NTilde a b n := by
    rw [NTilde_def]
    refine Nat.card_congr ?_
    exact
      { toFun := fun p ↦ ⟨p.1.1, p.2, p.1.2⟩
        invFun := fun q ↦ ⟨⟨q.1, q.2.2⟩, q.2.1⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  have heven : Nat.card { p : S_N // ¬ P p } = if 4 ∣ n then N a b (n / 4) else 0 := by
    split_ifs with h4
    · obtain ⟨m, rfl⟩ := h4
      rw [Nat.mul_div_right _ (by decide), N_def]
      refine Nat.card_congr ?_
      refine
        { toFun := fun p ↦ ⟨(fun i ↦ p.1.1.1 i / 2, fun j ↦ p.1.1.2 j / 2), ?_⟩
          invFun := fun q ↦ ⟨⟨(fun i ↦ 2 * q.1.1 i, fun j ↦ 2 * q.1.2 j), ?_⟩, ?_⟩
          left_inv := ?_
          right_inv := ?_ }
      · have hne : (∀ i, Even (p.1.1.1 i)) ∧ (∀ j, Even (p.1.1.2 j)) := by
          have hp := p.2
          simp only [P, not_or, not_exists, Int.not_odd_iff_even] at hp
          exact hp
        have h1 : ∑ i : Fin a, p.1.1.1 i ^ 2 = 4 * ∑ i : Fin a, (p.1.1.1 i / 2) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          obtain ⟨k, hk⟩ := hne.1 i
          have hd : p.1.1.1 i / 2 = k := by
            rw [hk, show k + k = 2 * k by ring, Int.mul_ediv_cancel_left _ (by decide)]
          rw [hd, hk]; ring
        have h2 : ∑ j : Fin b, p.1.1.2 j ^ 2 = 4 * ∑ j : Fin b, (p.1.1.2 j / 2) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          obtain ⟨k, hk⟩ := hne.2 j
          have hd : p.1.1.2 j / 2 = k := by
            rw [hk, show k + k = 2 * k by ring, Int.mul_ediv_cancel_left _ (by decide)]
          rw [hd, hk]; ring
        have hsum := p.1.2
        dsimp only
        push_cast at hsum
        omega
      · have h1 : ∑ i : Fin a, (2 * q.1.1 i) ^ 2 = 4 * ∑ i : Fin a, q.1.1 i ^ 2 := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
        have h2 : ∑ j : Fin b, (2 * q.1.2 j) ^ 2 = 4 * ∑ j : Fin b, q.1.2 j ^ 2 := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
        rw [h1, h2]; have hsum := q.2; push_cast; omega
      · simp only [P, not_or, not_exists, Int.not_odd_iff_even]
        exact ⟨fun i ↦ ⟨q.1.1 i, by ring⟩, fun j ↦ ⟨q.1.2 j, by ring⟩⟩
      · intro p
        have hne : (∀ i, Even (p.1.1.1 i)) ∧ (∀ j, Even (p.1.1.2 j)) := by
          have hp := p.2
          simp only [P, not_or, not_exists, Int.not_odd_iff_even] at hp
          exact hp
        ext i
        · dsimp; obtain ⟨k, hk⟩ := hne.1 i
          have hd : p.1.1.1 i / 2 = k := by
            rw [hk, show k + k = 2 * k by ring, Int.mul_ediv_cancel_left _ (by decide)]
          rw [hd, hk]; ring
        · dsimp; obtain ⟨k, hk⟩ := hne.2 i
          have hd : p.1.1.2 i / 2 = k := by
            rw [hk, show k + k = 2 * k by ring, Int.mul_ediv_cancel_left _ (by decide)]
          rw [hd, hk]; ring
      · intro q; ext i <;> dsimp <;> rw [Int.mul_ediv_cancel_left _ (by decide)]
    · have hempty : IsEmpty { p : S_N // ¬ P p } := by
        refine ⟨fun p ↦ ?_⟩
        have hne : (∀ i, Even (p.1.1.1 i)) ∧ (∀ j, Even (p.1.1.2 j)) := by
          have hp := p.2
          simp only [P, not_or, not_exists, Int.not_odd_iff_even] at hp
          exact hp
        have h1 : (4 : ℤ) ∣ ∑ i, p.1.1.1 i ^ 2 :=
          Finset.dvd_sum fun i _ ↦ by obtain ⟨k, hk⟩ := hne.1 i; rw [hk]; exact ⟨k ^ 2, by ring⟩
        have h2 : (4 : ℤ) ∣ ∑ j, p.1.1.2 j ^ 2 :=
          Finset.dvd_sum fun j _ ↦ by obtain ⟨k, hk⟩ := hne.2 j; rw [hk]; exact ⟨k ^ 2, by ring⟩
        have hdvd : (4 : ℤ) ∣ (n : ℤ) := by
          rw [← p.1.2]
          exact dvd_add h1 (dvd_mul_of_dvd_right h2 3)
        exact h4 (Int.natCast_dvd_natCast.mp hdvd)
      exact Nat.card_of_isEmpty
  have hSN : Nat.card S_N = N a b n := by rw [N_def]
  omega

/-- Equation `(1.7)` specialized to `8n + a + 3b` when `4 ∣ a + 3b`. -/
theorem NTilde_eight_mul_add (a b n : ℕ) (h4 : 4 ∣ a + 3 * b) :
    NTilde a b (8 * n + a + 3 * b) =
      N a b (8 * n + a + 3 * b) - N a b (2 * n + (a + 3 * b) / 4) := by
  have hdvd : 4 ∣ 8 * n + a + 3 * b := by
    rw [show 8 * n + a + 3 * b = 4 * (2 * n) + (a + 3 * b) by ring]
    exact dvd_add (dvd_mul_right 4 _) h4
  rw [NTilde_eq_sub, ite_eq_left_iff.mpr fun h' ↦ absurd hdvd h']
  have hdiv : (8 * n + a + 3 * b) / 4 = 2 * n + (a + 3 * b) / 4 := by
    rw [show 8 * n + a + 3 * b = (a + 3 * b) + 4 * (2 * n) by ring,
      Nat.add_mul_div_left _ _ (by decide)]
    ring
  rw [hdiv]

/-- At `n = a + 3b`, `N* a b (a + 3b) > 0` via the all-ones witness. -/
theorem NStar_add_pos (a b : ℕ) : 0 < NStar a b (a + 3 * b) := by
  classical
  have _ : Finite { p : (Fin a → ℤ) × (Fin b → ℤ) //
      (∀ i, Odd (p.1 i)) ∧ (∀ j, Odd (p.2 j)) ∧
        ∑ i, p.1 i ^ 2 + 3 * ∑ j, p.2 j ^ 2 = ((a + 3 * b : ℕ) : ℤ) } :=
    finite_NStar_set a b (a + 3 * b)
  rw [NStar_def]
  refine Nat.card_pos_iff.mpr ⟨⟨⟨(fun _ ↦ 1, fun _ ↦ 1), ⟨fun _ ↦ odd_one, fun _ ↦ odd_one, ?_⟩⟩⟩,
    inferInstance⟩
  simp

/-- `NStar a b n ≤ N a b n`. -/
theorem NStar_le_N (a b n : ℕ) : NStar a b n ≤ N a b n := by
  classical
  have _ : Finite { p : (Fin a → ℤ) × (Fin b → ℤ) //
      ∑ i, p.1 i ^ 2 + 3 * ∑ j, p.2 j ^ 2 = (n : ℤ) } := finite_N_set a b n
  rw [NStar_def, N_def]
  refine Nat.card_le_card_of_injective (fun p ↦ ⟨p.1, p.2.2.2⟩) ?_
  rintro ⟨_, _⟩ ⟨_, _⟩ h
  cases h
  rfl

/-- `NStar a b n ≤ NTilde a b n` whenever `0 < a + b`. -/
theorem NStar_le_NTilde {a b : ℕ} (hab : 0 < a + b) (n : ℕ) : NStar a b n ≤ NTilde a b n := by
  classical
  have _ : Finite { p : (Fin a → ℤ) × (Fin b → ℤ) //
      ((∃ i, Odd (p.1 i)) ∨ (∃ j, Odd (p.2 j))) ∧
        ∑ i, p.1 i ^ 2 + 3 * ∑ j, p.2 j ^ 2 = (n : ℤ) } := finite_NTilde_set a b n
  rw [NStar_def, NTilde_def]
  refine Nat.card_le_card_of_injective (fun p ↦ ⟨p.1, ?_, p.2.2.2⟩) ?_
  · rcases Nat.eq_zero_or_pos a with ha | ha
    · have hb : 0 < b := by omega
      exact Or.inr ⟨⟨0, hb⟩, p.2.2.1 ⟨0, hb⟩⟩
    · exact Or.inl ⟨⟨0, ha⟩, p.2.1 ⟨0, ha⟩⟩
  · rintro ⟨_, _⟩ ⟨_, _⟩ h
    cases h
    rfl

/-- When `a = 0` and `¬ 3 ∣ n`, `N 0 b n = 0`. -/
theorem N_zero_left_of_not_dvd {b n : ℕ} (hn : ¬ 3 ∣ n) : N 0 b n = 0 := by
  rw [N_def]
  have hempty : IsEmpty { p : (Fin 0 → ℤ) × (Fin b → ℤ) //
      ∑ i, p.1 i ^ 2 + 3 * ∑ j, p.2 j ^ 2 = (n : ℤ) } := by
    refine ⟨fun p ↦ ?_⟩
    have h := p.2
    simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add] at h
    exact hn (Int.natCast_dvd_natCast.mp ⟨∑ j, p.1.2 j ^ 2, h.symm⟩)
  exact Nat.card_of_isEmpty

/-- When `a = 0` and `¬ 3 ∣ n`, `NStar 0 b n = 0`. -/
theorem NStar_zero_left_of_not_dvd {b n : ℕ} (hn : ¬ 3 ∣ n) : NStar 0 b n = 0 :=
  Nat.eq_zero_of_le_zero ((NStar_le_N 0 b n).trans (N_zero_left_of_not_dvd hn).le)

/-- When `a = 0` and `¬ 3 ∣ n`, `NTilde 0 b n = 0`. -/
theorem NTilde_zero_left_of_not_dvd {b n : ℕ} (hn : ¬ 3 ∣ n) : NTilde 0 b n = 0 := by
  rw [NTilde_eq_sub, N_zero_left_of_not_dvd hn, Nat.zero_sub]

/-- Reduction `N 0 b (3 * m) = N b 0 m`. -/
theorem N_zero_left_mul_three (b m : ℕ) : N 0 b (3 * m) = N b 0 m := by
  rw [N_def, N_def]
  refine Nat.card_congr ?_
  refine
    { toFun := fun p ↦ ⟨(p.1.2, Fin.elim0), ?_⟩
      invFun := fun q ↦ ⟨(Fin.elim0, q.1.1), ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · have h := p.2
    simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add, mul_zero, add_zero] at h ⊢
    push_cast at h; omega
  · have h := q.2
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, mul_zero, zero_add] at h ⊢
    push_cast; omega
  · intro p; ext i
    · exact i.elim0
    · rfl
  · intro q; ext i
    · rfl
    · exact i.elim0

/-- Reduction `NStar 0 b (3 * m) = NStar b 0 m`. -/
theorem NStar_zero_left_mul_three (b m : ℕ) : NStar 0 b (3 * m) = NStar b 0 m := by
  rw [NStar_def, NStar_def]
  refine Nat.card_congr ?_
  refine
    { toFun := fun p ↦ ⟨(p.1.2, Fin.elim0), p.2.2.1, fun j ↦ j.elim0, ?_⟩
      invFun := fun q ↦ ⟨(Fin.elim0, q.1.1), fun i ↦ i.elim0, q.2.1, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · have h := p.2.2.2
    simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add, mul_zero, add_zero] at h ⊢
    push_cast at h; omega
  · have h := q.2.2.2
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, mul_zero, zero_add] at h ⊢
    push_cast; omega
  · intro p; ext i
    · exact i.elim0
    · rfl
  · intro q; ext i
    · rfl
    · exact i.elim0

/-- Reduction `NTilde 0 b (3 * m) = NTilde b 0 m`. -/
theorem NTilde_zero_left_mul_three (b m : ℕ) : NTilde 0 b (3 * m) = NTilde b 0 m := by
  rw [NTilde_eq_sub, NTilde_eq_sub, N_zero_left_mul_three]
  split_ifs with h1 h2 h2
  · have hd : (3 * m) / 4 = 3 * (m / 4) := by
      have hm4 : 4 ∣ m := (Nat.Coprime.dvd_of_dvd_mul_left (by decide) h1)
      obtain ⟨t, rfl⟩ := hm4
      rw [show 3 * (4 * t) = 4 * (3 * t) by ring, Nat.mul_div_right _ (by decide),
        Nat.mul_div_right _ (by decide)]
    rw [hd, N_zero_left_mul_three]
  · exact absurd (Nat.Coprime.dvd_of_dvd_mul_left (by decide) h1) h2
  · exact absurd (dvd_mul_of_dvd_right h2 3) h1
  · rfl

/-! ### Quadratic Kronecker characters and Bernoulli numbers -/

/-- Principal Dirichlet character `χ₁` modulo `1`. -/
noncomputable def chi1 : DirichletCharacter ℂ 1 :=
  TauCeti.kroneckerChar ℂ 1 (by decide) (by decide)

/-- Primitive odd Kronecker character `χ₋₃` modulo `3`. -/
noncomputable def chiNeg3 : DirichletCharacter ℂ 3 :=
  TauCeti.kroneckerChar ℂ (Int.negSucc 2) (by decide) (by decide)

/-- Primitive odd Kronecker character `χ₋₄` modulo `4`. -/
noncomputable def chiNeg4 : DirichletCharacter ℂ 4 :=
  TauCeti.kroneckerChar ℂ (Int.negSucc 3) (by decide) (by decide)

/-- Primitive even Kronecker character `χ₁₂` modulo `12`. -/
noncomputable def chi12 : DirichletCharacter ℂ 12 :=
  TauCeti.kroneckerChar ℂ 12 (by decide) (by decide)

@[simp]
theorem chi1_eq_one : chi1 = 1 :=
  TauCeti.kroneckerChar_eq_one_of_isSquare (R := ℂ) (by decide) (by decide) IsSquare.one

theorem chi1_isPrimitive : chi1.IsPrimitive := by
  rw [chi1_eq_one]
  exact DirichletCharacter.isPrimitive_one_level_one

theorem chiNeg3_isPrimitive : chiNeg3.IsPrimitive := by
  have hD : (Int.negSucc 2).IsFundamentalDiscr := by
    rw [show (Int.negSucc 2 : ℤ) = -3 by decide, Int.isFundamentalDiscr_iff_squarefree]
    left
    exact ⟨by decide, Prime.squarefree (Int.prime_iff_natAbs_prime.mpr (by decide))⟩
  exact TauCeti.isPrimitive_kroneckerChar_of_isFundamentalDiscr (R := ℂ) hD

theorem chiNeg4_isPrimitive : chiNeg4.IsPrimitive := by
  have hD : (Int.negSucc 3).IsFundamentalDiscr := by
    rw [show (Int.negSucc 3 : ℤ) = 4 * (-1) by decide, Int.isFundamentalDiscr_four_mul]
    exact ⟨IsUnit.squarefree (by decide), by decide⟩
  exact TauCeti.isPrimitive_kroneckerChar_of_isFundamentalDiscr (R := ℂ) hD

theorem chi12_isPrimitive : chi12.IsPrimitive := by
  have hD : (12 : ℤ).IsFundamentalDiscr := by
    rw [show (12 : ℤ) = 4 * 3 by decide, Int.isFundamentalDiscr_four_mul]
    exact ⟨Prime.squarefree (Int.prime_iff_natAbs_prime.mpr (by decide)), by decide⟩
  exact TauCeti.isPrimitive_kroneckerChar_of_isFundamentalDiscr (R := ℂ) hD

@[simp]
theorem chiNeg3_neg_one : chiNeg3 (-1) = -1 := by
  have h := TauCeti.kroneckerChar_neg_one (R := ℂ) (D := Int.negSucc 2) (by decide) (by decide)
  rw [← chiNeg3, show Int.sign (Int.negSucc 2) = -1 by decide] at h
  simpa using h

@[simp]
theorem chiNeg4_neg_one : chiNeg4 (-1) = -1 := by
  have h := TauCeti.kroneckerChar_neg_one (R := ℂ) (D := Int.negSucc 3) (by decide) (by decide)
  rw [← chiNeg4, show Int.sign (Int.negSucc 3) = -1 by decide] at h
  simpa using h

@[simp]
theorem chi12_neg_one : chi12 (-1) = 1 := by
  have h := TauCeti.kroneckerChar_neg_one (R := ℂ) (D := 12) (by decide) (by decide)
  rw [← chi12, show Int.sign (12 : ℤ) = 1 by decide] at h
  simpa using h

theorem chiNeg3_intCast (a : ℤ) :
    chiNeg3 a = (TauCeti.kroneckerSym (-3) a : ℂ) := by
  have h := TauCeti.kroneckerChar_intCast (R := ℂ) (D := Int.negSucc 2) (by decide) (by decide) a
  have hD : TauCeti.kroneckerSym (Int.negSucc 2) a = TauCeti.kroneckerSym (-3) a :=
    congrArg (fun d ↦ TauCeti.kroneckerSym d a) (by decide)
  exact h.trans (congrArg Int.cast hD)

theorem chiNeg4_intCast (a : ℤ) :
    chiNeg4 a = (TauCeti.kroneckerSym (-4) a : ℂ) := by
  have h := TauCeti.kroneckerChar_intCast (R := ℂ) (D := Int.negSucc 3) (by decide) (by decide) a
  have hD : TauCeti.kroneckerSym (Int.negSucc 3) a = TauCeti.kroneckerSym (-4) a :=
    congrArg (fun d ↦ TauCeti.kroneckerSym d a) (by decide)
  exact h.trans (congrArg Int.cast hD)

theorem chi12_intCast (a : ℤ) :
    chi12 a = (TauCeti.kroneckerSym 12 a : ℂ) :=
  TauCeti.kroneckerChar_intCast (R := ℂ) (D := 12) (by decide) (by decide) a

@[simp]
theorem chiNeg3_two : chiNeg3 2 = -1 := by
  have hnat : (-3 : ℤ).natAbs = 3 := by decide
  rw [show (2 : ZMod 3) = ((2 : ℤ) : ZMod 3) by rfl, chiNeg3_intCast,
    TauCeti.kroneckerSym_eq_jacobiSym_natAbs (by decide), hnat,
    jacobiSym.at_two (by decide : Odd 3), ZMod.χ₈_nat_eq_if_mod_eight]
  norm_num

@[simp]
theorem chiNeg4_three : chiNeg4 3 = -1 := by
  rw [show (3 : ZMod 4) = ((3 : ℕ) : ZMod 4) by rfl, ← Int.cast_natCast, chiNeg4_intCast,
    TauCeti.kroneckerSym_eq_jacobiSym (-4) (by decide : Odd 3),
    jacobiSym.neg 4 (by decide : Odd 3), jacobiSym.at_four (by decide : Odd 3), mul_one,
    ZMod.χ₄_nat_three_mod_four (by decide)]
  norm_num

theorem chiNeg3_isQuadratic : chiNeg3.IsQuadratic :=
  TauCeti.kroneckerChar_isQuadratic (R := ℂ) (D := Int.negSucc 2) _ _

theorem chiNeg4_isQuadratic : chiNeg4.IsQuadratic :=
  TauCeti.kroneckerChar_isQuadratic (R := ℂ) (D := Int.negSucc 3) _ _

theorem chi12_isQuadratic : chi12.IsQuadratic :=
  TauCeti.kroneckerChar_isQuadratic (R := ℂ) (D := 12) _ _

/-- Product of `χ₋₃` and `χ₋₄` at level `12` equals `χ₁₂`. -/
theorem chiNeg3_mul_chiNeg4 :
    chiNeg3.changeLevel (by decide : 3 ∣ 12) * chiNeg4.changeLevel (by decide : 4 ∣ 12) =
      chi12 := by
  refine MulChar.ext' fun x ↦ ?_
  rw [MulChar.mul_apply]
  by_cases hx : IsUnit x
  · have h3 : (chiNeg3.changeLevel (by decide : 3 ∣ 12)) x = chiNeg3 ((x.val : ℤ) : ZMod 3) := by
      calc (chiNeg3.changeLevel (by decide : 3 ∣ 12)) x
          = (chiNeg3.changeLevel (by decide : 3 ∣ 12)) (hx.unit : ZMod 12) := by
              rw [hx.unit_spec]
        _ = chiNeg3 (ZMod.cast x) := by
              rw [DirichletCharacter.changeLevel_eq_cast_of_dvd, hx.unit_spec]
        _ = chiNeg3 ((x.val : ℤ) : ZMod 3) := by
              rw [Int.cast_natCast]
              conv_lhs => rw [← ZMod.natCast_zmod_val x, ZMod.cast_natCast (by decide : 3 ∣ 12)]
    have h4 : (chiNeg4.changeLevel (by decide : 4 ∣ 12)) x = chiNeg4 ((x.val : ℤ) : ZMod 4) := by
      calc (chiNeg4.changeLevel (by decide : 4 ∣ 12)) x
          = (chiNeg4.changeLevel (by decide : 4 ∣ 12)) (hx.unit : ZMod 12) := by
              rw [hx.unit_spec]
        _ = chiNeg4 (ZMod.cast x) := by
              rw [DirichletCharacter.changeLevel_eq_cast_of_dvd, hx.unit_spec]
        _ = chiNeg4 ((x.val : ℤ) : ZMod 4) := by
              rw [Int.cast_natCast]
              conv_lhs => rw [← ZMod.natCast_zmod_val x, ZMod.cast_natCast (by decide : 4 ∣ 12)]
    have h12 : chi12 x = chi12 ((x.val : ℤ) : ZMod 12) := by
      rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    rw [h3, h4, h12, chiNeg3_intCast, chiNeg4_intCast, chi12_intCast]
    norm_cast
    exact (TauCeti.kroneckerSym_mul_left (by decide : (-3 : ℤ) ≠ 0)
      (by decide : (-4 : ℤ) ≠ 0) x.val).symm
  · rw [MulChar.map_nonunit _ hx, zero_mul, MulChar.map_nonunit _ hx]

/-- Product of `χ₋₄` and `χ₋₃` at level `12` equals `χ₁₂`. -/
theorem chiNeg4_mul_chiNeg3 :
    chiNeg4.changeLevel (by decide : 4 ∣ 12) * chiNeg3.changeLevel (by decide : 3 ∣ 12) =
      chi12 := by
  rw [mul_comm]
  exact chiNeg3_mul_chiNeg4

/-- For any primitive character `χ` modulo `N` and `k ≥ 2` matching the parity `χ(-1) = (-1)^k`,
the generalized Bernoulli number `B_{k, χ}` is nonzero. -/
theorem generalizedBernoulli_ne_zero_of_isPrimitive {N k : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive) (hk : 2 ≤ k)
    (hpar : χ (-1) = (-1 : ℂ) ^ k) : χ.generalizedBernoulli k ≠ 0 := by
  intro hB
  have hrel := DirichletCharacter.gaussSum_mul_tsum_inv_pow_eq_generalizedBernoulli χ hχ hk
  rw [hB, mul_zero] at hrel
  have hgauss : gaussSum χ ZMod.stdAddChar ≠ 0 :=
    DirichletCharacter.gaussSum_ne_zero_of_isPrimitive hχ (ZMod.isPrimitive_stdAddChar N)
  have htsum_zero : ∑' n : ℤ, χ⁻¹ (n : ZMod N) * (n : ℂ) ^ (-(k : ℤ)) = 0 :=
    (mul_eq_zero.mp hrel).resolve_left hgauss
  let F : ℤ → ℂ := fun n ↦ χ⁻¹ (n : ZMod N) * (n : ℂ) ^ (-(k : ℤ))
  have hk0 : -(k : ℤ) ≠ 0 := by omega
  have hconv : LSeriesSummable (fun n : ℕ ↦ χ⁻¹ (n : ZMod N)) k := by
    rw [DirichletCharacter.LSeriesSummable_iff (NeZero.ne N)]
    have hk1 : (1 : ℝ) < k := by exact_mod_cast (by omega : 1 < k)
    simpa using hk1
  have hsum_pos : HasSum (fun n : ℕ ↦ F n) (LSeries (fun n : ℕ ↦ χ⁻¹ (n : ZMod N)) k) := by
    rw [LSeries]
    refine hconv.hasSum.congr_fun fun n ↦ ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp only [F, LSeries.term_zero, Nat.cast_zero, Int.cast_zero, zero_zpow _ hk0, mul_zero]
    · simp only [F, LSeries.term_of_ne_zero hn, Int.cast_natCast, cpow_natCast, div_eq_mul_inv,
        ← zpow_natCast, ← zpow_neg]
  have hinv_par : χ⁻¹ (-1) = (-1 : ℂ) ^ k := by
    rw [MulChar.inv_apply_eq_inv', hpar]
    rcases neg_one_pow_eq_or ℂ k with h | h <;> simp [h]
  have hsum_neg : HasSum (fun n : ℕ ↦ F (-n)) (LSeries (fun n : ℕ ↦ χ⁻¹ (n : ZMod N)) k) := by
    refine hsum_pos.congr_fun fun n ↦ ?_
    dsimp only [F]
    have hz : ((-(n : ℤ) : ℤ) : ℂ) ^ (-(k : ℤ)) = (-1 : ℂ) ^ k * ((n : ℤ) : ℂ) ^ (-(k : ℤ)) := by
      rw [Int.cast_neg, neg_eq_neg_one_mul, mul_zpow, zpow_neg, zpow_natCast,
        ← inv_pow, inv_neg_one]
    have hc : χ⁻¹ ((-(n : ℤ) : ℤ) : ZMod N) = (-1 : ℂ) ^ k * χ⁻¹ ((n : ℤ) : ZMod N) := by
      rw [Int.cast_neg, neg_eq_neg_one_mul, map_mul, hinv_par]
    rw [hc, hz]
    calc (-1 : ℂ) ^ k * χ⁻¹ ((n : ℤ) : ZMod N) * ((-1 : ℂ) ^ k * ((n : ℤ) : ℂ) ^ (-(k : ℤ)))
        = ((-1 : ℂ) ^ k * (-1 : ℂ) ^ k) * (χ⁻¹ ((n : ℤ) : ZMod N) * ((n : ℤ) : ℂ) ^ (-(k : ℤ))) :=
          by ring
      _ = χ⁻¹ ((n : ℤ) : ZMod N) * ((n : ℤ) : ℂ) ^ (-(k : ℤ)) := by
          rw [← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
  have hsplit : ∑' n : ℤ, F n = 2 * LSeries (fun n : ℕ ↦ χ⁻¹ (n : ZMod N)) k := by
    have hf0 : F 0 = 0 := by
      dsimp only [F]
      simp [zero_zpow _ hk0]
    have hsum := (hsum_pos.of_nat_of_neg hsum_neg).tsum_eq
    simpa only [hf0, sub_zero, two_mul] using hsum
  have hL0 : LSeries (fun n : ℕ ↦ χ⁻¹ (n : ZMod N)) k = 0 := by
    have hfz : ∑' n : ℤ, F n = 0 := htsum_zero
    rw [hfz] at hsplit
    exact (mul_eq_zero.mp hsplit.symm).resolve_left two_ne_zero
  have hre : (1 : ℝ) < ((k : ℕ) : ℂ).re := by
    rw [Complex.natCast_re]
    exact_mod_cast (by omega : 1 < k)
  exact DirichletCharacter.LSeries_ne_zero_of_one_lt_re χ⁻¹ hre hL0

/-- Rational principal Dirichlet character `χ₁` modulo `1`. -/
noncomputable def chi1Rat : DirichletCharacter ℚ 1 :=
  TauCeti.kroneckerChar ℚ 1 (by decide) (by decide)

/-- Rational primitive odd Kronecker character `χ₋₃` modulo `3`. -/
noncomputable def chiNeg3Rat : DirichletCharacter ℚ 3 :=
  TauCeti.kroneckerChar ℚ (Int.negSucc 2) (by decide) (by decide)

/-- Rational primitive odd Kronecker character `χ₋₄` modulo `4`. -/
noncomputable def chiNeg4Rat : DirichletCharacter ℚ 4 :=
  TauCeti.kroneckerChar ℚ (Int.negSucc 3) (by decide) (by decide)

/-- Rational primitive even Kronecker character `χ₁₂` modulo `12`. -/
noncomputable def chi12Rat : DirichletCharacter ℚ 12 :=
  TauCeti.kroneckerChar ℚ 12 (by decide) (by decide)

@[simp]
theorem chi1Rat_eq_one : chi1Rat = 1 :=
  TauCeti.kroneckerChar_eq_one_of_isSquare (R := ℚ) (by decide) (by decide) IsSquare.one

theorem chi1Rat_isPrimitive : chi1Rat.IsPrimitive := by
  rw [chi1Rat_eq_one]
  exact DirichletCharacter.isPrimitive_one_level_one

theorem chiNeg3Rat_intCast (a : ℤ) :
    chiNeg3Rat a = (TauCeti.kroneckerSym (-3) a : ℚ) := by
  have h := TauCeti.kroneckerChar_intCast (R := ℚ) (D := Int.negSucc 2) (by decide) (by decide) a
  have hD : TauCeti.kroneckerSym (Int.negSucc 2) a = TauCeti.kroneckerSym (-3) a :=
    congrArg (fun d ↦ TauCeti.kroneckerSym d a) (by decide)
  exact h.trans (congrArg Int.cast hD)

theorem chiNeg4Rat_intCast (a : ℤ) :
    chiNeg4Rat a = (TauCeti.kroneckerSym (-4) a : ℚ) := by
  have h := TauCeti.kroneckerChar_intCast (R := ℚ) (D := Int.negSucc 3) (by decide) (by decide) a
  have hD : TauCeti.kroneckerSym (Int.negSucc 3) a = TauCeti.kroneckerSym (-4) a :=
    congrArg (fun d ↦ TauCeti.kroneckerSym d a) (by decide)
  exact h.trans (congrArg Int.cast hD)

theorem chi12Rat_intCast (a : ℤ) :
    chi12Rat a = (TauCeti.kroneckerSym 12 a : ℚ) :=
  TauCeti.kroneckerChar_intCast (R := ℚ) (D := 12) (by decide) (by decide) a

theorem chiNeg3Rat_isQuadratic : chiNeg3Rat.IsQuadratic :=
  TauCeti.kroneckerChar_isQuadratic (R := ℚ) (D := Int.negSucc 2) _ _

theorem chiNeg4Rat_isQuadratic : chiNeg4Rat.IsQuadratic :=
  TauCeti.kroneckerChar_isQuadratic (R := ℚ) (D := Int.negSucc 3) _ _

theorem chi12Rat_isQuadratic : chi12Rat.IsQuadratic :=
  TauCeti.kroneckerChar_isQuadratic (R := ℚ) (D := 12) _ _

theorem chi1Rat_ringHomComp :
    chi1Rat.ringHomComp (algebraMap ℚ ℂ) = chi1 := by
  rw [chi1Rat_eq_one, chi1_eq_one]
  exact MulChar.ext' fun x ↦ by simp

theorem chiNeg3Rat_ringHomComp :
    chiNeg3Rat.ringHomComp (algebraMap ℚ ℂ) = chiNeg3 := by
  refine MulChar.ext' fun x ↦ ?_
  obtain ⟨a, rfl⟩ := ZMod.intCast_surjective x
  simp [MulChar.ringHomComp_apply, chiNeg3Rat_intCast, chiNeg3_intCast]

theorem chiNeg4Rat_ringHomComp :
    chiNeg4Rat.ringHomComp (algebraMap ℚ ℂ) = chiNeg4 := by
  refine MulChar.ext' fun x ↦ ?_
  obtain ⟨a, rfl⟩ := ZMod.intCast_surjective x
  simp [MulChar.ringHomComp_apply, chiNeg4Rat_intCast, chiNeg4_intCast]

theorem chi12Rat_ringHomComp :
    chi12Rat.ringHomComp (algebraMap ℚ ℂ) = chi12 := by
  refine MulChar.ext' fun x ↦ ?_
  obtain ⟨a, rfl⟩ := ZMod.intCast_surjective x
  simp [MulChar.ringHomComp_apply, chi12Rat_intCast, chi12_intCast]

theorem chiNeg3Rat_mul_chiNeg4Rat :
    chiNeg3Rat.changeLevel (by decide : 3 ∣ 12) *
      chiNeg4Rat.changeLevel (by decide : 4 ∣ 12) = chi12Rat := by
  refine MulChar.ext' fun x ↦ ?_
  rw [MulChar.mul_apply]
  by_cases hx : IsUnit x
  · have h3 : (chiNeg3Rat.changeLevel (by decide : 3 ∣ 12)) x =
        chiNeg3Rat ((x.val : ℤ) : ZMod 3) := by
      calc (chiNeg3Rat.changeLevel (by decide : 3 ∣ 12)) x
          = (chiNeg3Rat.changeLevel (by decide : 3 ∣ 12)) (hx.unit : ZMod 12) := by
              rw [hx.unit_spec]
        _ = chiNeg3Rat (ZMod.cast x) := by
              rw [DirichletCharacter.changeLevel_eq_cast_of_dvd, hx.unit_spec]
        _ = chiNeg3Rat ((x.val : ℤ) : ZMod 3) := by
              rw [Int.cast_natCast]
              conv_lhs => rw [← ZMod.natCast_zmod_val x, ZMod.cast_natCast (by decide : 3 ∣ 12)]
    have h4 : (chiNeg4Rat.changeLevel (by decide : 4 ∣ 12)) x =
        chiNeg4Rat ((x.val : ℤ) : ZMod 4) := by
      calc (chiNeg4Rat.changeLevel (by decide : 4 ∣ 12)) x
          = (chiNeg4Rat.changeLevel (by decide : 4 ∣ 12)) (hx.unit : ZMod 12) := by
              rw [hx.unit_spec]
        _ = chiNeg4Rat (ZMod.cast x) := by
              rw [DirichletCharacter.changeLevel_eq_cast_of_dvd, hx.unit_spec]
        _ = chiNeg4Rat ((x.val : ℤ) : ZMod 4) := by
              rw [Int.cast_natCast]
              conv_lhs => rw [← ZMod.natCast_zmod_val x, ZMod.cast_natCast (by decide : 4 ∣ 12)]
    have h12 : chi12Rat x = chi12Rat ((x.val : ℤ) : ZMod 12) := by
      rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    rw [h3, h4, h12, chiNeg3Rat_intCast, chiNeg4Rat_intCast, chi12Rat_intCast]
    norm_cast
    exact (TauCeti.kroneckerSym_mul_left (by decide : (-3 : ℤ) ≠ 0)
      (by decide : (-4 : ℤ) ≠ 0) x.val).symm
  · rw [MulChar.map_nonunit _ hx, zero_mul, MulChar.map_nonunit _ hx]

theorem chiNeg4Rat_mul_chiNeg3Rat :
    chiNeg4Rat.changeLevel (by decide : 4 ∣ 12) *
      chiNeg3Rat.changeLevel (by decide : 3 ∣ 12) = chi12Rat := by
  rw [mul_comm]
  exact chiNeg3Rat_mul_chiNeg4Rat

theorem coe_chi1Rat_generalizedBernoulli (m : ℕ) :
    (chi1Rat.generalizedBernoulli m : ℂ) = chi1.generalizedBernoulli m := by
  have h := DirichletCharacter.map_generalizedBernoulli chi1Rat (Algebra.ofId ℚ ℂ) m
  have hf : (↑(Algebra.ofId ℚ ℂ) : ℚ →+* ℂ) = algebraMap ℚ ℂ := rfl
  rw [hf, chi1Rat_ringHomComp] at h
  exact h

theorem coe_chiNeg3Rat_generalizedBernoulli (m : ℕ) :
    (chiNeg3Rat.generalizedBernoulli m : ℂ) = chiNeg3.generalizedBernoulli m := by
  have h := DirichletCharacter.map_generalizedBernoulli chiNeg3Rat (Algebra.ofId ℚ ℂ) m
  have hf : (↑(Algebra.ofId ℚ ℂ) : ℚ →+* ℂ) = algebraMap ℚ ℂ := rfl
  rw [hf, chiNeg3Rat_ringHomComp] at h
  exact h

theorem coe_chiNeg4Rat_generalizedBernoulli (m : ℕ) :
    (chiNeg4Rat.generalizedBernoulli m : ℂ) = chiNeg4.generalizedBernoulli m := by
  have h := DirichletCharacter.map_generalizedBernoulli chiNeg4Rat (Algebra.ofId ℚ ℂ) m
  have hf : (↑(Algebra.ofId ℚ ℂ) : ℚ →+* ℂ) = algebraMap ℚ ℂ := rfl
  rw [hf, chiNeg4Rat_ringHomComp] at h
  exact h

theorem coe_chi12Rat_generalizedBernoulli (m : ℕ) :
    (chi12Rat.generalizedBernoulli m : ℂ) = chi12.generalizedBernoulli m := by
  have h := DirichletCharacter.map_generalizedBernoulli chi12Rat (Algebra.ofId ℚ ℂ) m
  have hf : (↑(Algebra.ofId ℚ ℂ) : ℚ →+* ℂ) = algebraMap ℚ ℂ := rfl
  rw [hf, chi12Rat_ringHomComp] at h
  exact h

/-- Nonvanishing of `B_{2k, χ₁}` for `k ≥ 1`. -/
theorem chi1_generalizedBernoulli_ne_zero {k : ℕ} (hk : 1 ≤ k) :
    chi1.generalizedBernoulli (2 * k) ≠ 0 :=
  generalizedBernoulli_ne_zero_of_isPrimitive chi1_isPrimitive (by omega) (by simp)

/-- Nonvanishing of `B_{2k+1, χ₋₃}` for all `k : ℕ`. -/
theorem chiNeg3_generalizedBernoulli_ne_zero (k : ℕ) :
    chiNeg3.generalizedBernoulli (2 * k + 1) ≠ 0 := by
  rcases eq_or_ne k 0 with rfl | hk
  · exact DirichletCharacter.generalizedBernoulli_one_ne_zero chiNeg3 chiNeg3_isPrimitive
      chiNeg3_neg_one
  · exact generalizedBernoulli_ne_zero_of_isPrimitive chiNeg3_isPrimitive (by omega)
      (by simp [pow_add])

/-- Nonvanishing of `B_{2k+1, χ₋₄}` for all `k : ℕ`. -/
theorem chiNeg4_generalizedBernoulli_ne_zero (k : ℕ) :
    chiNeg4.generalizedBernoulli (2 * k + 1) ≠ 0 := by
  rcases eq_or_ne k 0 with rfl | hk
  · exact DirichletCharacter.generalizedBernoulli_one_ne_zero chiNeg4 chiNeg4_isPrimitive
      chiNeg4_neg_one
  · exact generalizedBernoulli_ne_zero_of_isPrimitive chiNeg4_isPrimitive (by omega)
      (by simp [pow_add])

/-- Nonvanishing of `B_{2k, χ₁₂}` for `k ≥ 1`. -/
theorem chi12_generalizedBernoulli_ne_zero {k : ℕ} (hk : 1 ≤ k) :
    chi12.generalizedBernoulli (2 * k) ≠ 0 :=
  generalizedBernoulli_ne_zero_of_isPrimitive chi12_isPrimitive (by omega) (by simp)

/-- Rational nonvanishing of `B_{2k, χ₁}` for `k ≥ 1`. -/
theorem chi1Rat_generalizedBernoulli_ne_zero {k : ℕ} (hk : 1 ≤ k) :
    chi1Rat.generalizedBernoulli (2 * k) ≠ 0 := by
  intro h
  have hc := congrArg ((↑) : ℚ → ℂ) h
  rw [coe_chi1Rat_generalizedBernoulli, Rat.cast_zero] at hc
  exact chi1_generalizedBernoulli_ne_zero hk hc

/-- Rational nonvanishing of `B_{2k+1, χ₋₃}` for all `k : ℕ`. -/
theorem chiNeg3Rat_generalizedBernoulli_ne_zero (k : ℕ) :
    chiNeg3Rat.generalizedBernoulli (2 * k + 1) ≠ 0 := by
  intro h
  have hc := congrArg ((↑) : ℚ → ℂ) h
  rw [coe_chiNeg3Rat_generalizedBernoulli, Rat.cast_zero] at hc
  exact chiNeg3_generalizedBernoulli_ne_zero k hc

/-- Rational nonvanishing of `B_{2k+1, χ₋₄}` for all `k : ℕ`. -/
theorem chiNeg4Rat_generalizedBernoulli_ne_zero (k : ℕ) :
    chiNeg4Rat.generalizedBernoulli (2 * k + 1) ≠ 0 := by
  intro h
  have hc := congrArg ((↑) : ℚ → ℂ) h
  rw [coe_chiNeg4Rat_generalizedBernoulli, Rat.cast_zero] at hc
  exact chiNeg4_generalizedBernoulli_ne_zero k hc

/-- Rational nonvanishing of `B_{2k, χ₁₂}` for `k ≥ 1`. -/
theorem chi12Rat_generalizedBernoulli_ne_zero {k : ℕ} (hk : 1 ≤ k) :
    chi12Rat.generalizedBernoulli (2 * k) ≠ 0 := by
  intro h
  have hc := congrArg ((↑) : ℚ → ℂ) h
  rw [coe_chi12Rat_generalizedBernoulli, Rat.cast_zero] at hc
  exact chi12_generalizedBernoulli_ne_zero hk hc

/-- Explicit value `B_{2, χ₁} = 1 / 6`. -/
theorem chi1Rat_generalizedBernoulli_two : chi1Rat.generalizedBernoulli 2 = 1 / 6 := by
  simp [DirichletCharacter.generalizedBernoulli_modOne, bernoulli'_two]

/-! ### Twisted divisor sums -/

/-- Complex-valued twisted divisor sum `σ_k(ε, ψ; n) = ∑_{d ∣ n} ε(n/d) ψ(d) d^k`. -/
noncomputable def sigmaTwisted {u v : ℕ} (k : ℕ)
    (ε : DirichletCharacter ℂ u) (ψ : DirichletCharacter ℂ v) (n : ℕ) : ℂ :=
  DirichletCharacter.twistedDivisorSum k ε ψ n

/-- Unfolding lemma for `sigmaTwisted`. -/
theorem sigmaTwisted_def {u v : ℕ} (k : ℕ)
    (ε : DirichletCharacter ℂ u) (ψ : DirichletCharacter ℂ v) (n : ℕ) :
    sigmaTwisted k ε ψ n = ∑ d ∈ n.divisors, ε (n / d) * ψ d * (d : ℂ) ^ k :=
  DirichletCharacter.twistedDivisorSum_apply k ε ψ n

@[simp]
theorem sigmaTwisted_zero {u v : ℕ} (k : ℕ)
    (ε : DirichletCharacter ℂ u) (ψ : DirichletCharacter ℂ v) :
    sigmaTwisted k ε ψ 0 = 0 := by
  simp [sigmaTwisted_def]

@[simp]
theorem sigmaTwisted_one {u v : ℕ} (k : ℕ)
    (ε : DirichletCharacter ℂ u) (ψ : DirichletCharacter ℂ v) :
    sigmaTwisted k ε ψ 1 = 1 :=
  DirichletCharacter.twistedDivisorSum_one k ε ψ

/-- Rational-valued twisted divisor sum `σ_k(ε, ψ; n)`. -/
noncomputable def sigmaTwistedRat {u v : ℕ} (k : ℕ)
    (ε : DirichletCharacter ℚ u) (ψ : DirichletCharacter ℚ v) (n : ℕ) : ℚ :=
  DirichletCharacter.twistedDivisorSum k ε ψ n

/-- Unfolding lemma for `sigmaTwistedRat`. -/
theorem sigmaTwistedRat_def {u v : ℕ} (k : ℕ)
    (ε : DirichletCharacter ℚ u) (ψ : DirichletCharacter ℚ v) (n : ℕ) :
    sigmaTwistedRat k ε ψ n = ∑ d ∈ n.divisors, ε (n / d) * ψ d * (d : ℚ) ^ k :=
  DirichletCharacter.twistedDivisorSum_apply k ε ψ n

@[simp]
theorem sigmaTwistedRat_zero {u v : ℕ} (k : ℕ)
    (ε : DirichletCharacter ℚ u) (ψ : DirichletCharacter ℚ v) :
    sigmaTwistedRat k ε ψ 0 = 0 := by
  simp [sigmaTwistedRat_def]

@[simp]
theorem sigmaTwistedRat_one {u v : ℕ} (k : ℕ)
    (ε : DirichletCharacter ℚ u) (ψ : DirichletCharacter ℚ v) :
    sigmaTwistedRat k ε ψ 1 = 1 :=
  DirichletCharacter.twistedDivisorSum_one k ε ψ

/-- Coercion of `sigmaTwistedRat` to `ℂ`. -/
theorem coe_sigmaTwistedRat {u v : ℕ} (k : ℕ)
    (ε : DirichletCharacter ℚ u) (ψ : DirichletCharacter ℚ v) (n : ℕ) :
    (sigmaTwistedRat k ε ψ n : ℂ) =
      sigmaTwisted k (ε.ringHomComp (algebraMap ℚ ℂ)) (ψ.ringHomComp (algebraMap ℚ ℂ)) n := by
  rw [sigmaTwistedRat_def, sigmaTwisted_def, Rat.cast_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  simp [MulChar.ringHomComp_apply]

/-! ### Classical theta generating functions -/

/-- Ramanujan's theta series `φ(z) = ∑_{m ∈ ℤ} q^{m^2}` with `q = exp(2πiz)`. -/
noncomputable def phi (z : ℍ) : ℂ :=
  ∑' m : ℤ, cexp (2 * π * I * (m : ℂ) ^ 2 * z)

/-- Unfolding lemma for `phi`. -/
theorem phi_def (z : ℍ) :
    phi z = ∑' m : ℤ, cexp (2 * π * I * (m : ℂ) ^ 2 * z) := by rw [phi]

/-- Triangular-number theta series `Ψ(z) = ∑_{m=1}^∞ q^{m(m-1)/2 + 1/8}`. -/
noncomputable def psi (z : ℍ) : ℂ :=
  ∑' m : ℕ, cexp (2 * π * I * (((m + 1 : ℕ) * m : ℂ) / 2 + 1 / 8) * z)

/-- Unfolding lemma for `psi`. -/
theorem psi_def (z : ℍ) :
    psi z = ∑' m : ℕ, cexp (2 * π * I * (((m + 1 : ℕ) * m : ℂ) / 2 + 1 / 8) * z) := by rw [psi]

/-- Scaled odd-square theta series `Ψ₈(z) = Ψ(8z)`. -/
noncomputable def psi8 (z : ℍ) : ℂ :=
  psi ⟨8 * (z : ℂ), by simp [z.im_pos]⟩

/-- Unfolding lemma for `psi8`. -/
theorem psi8_def (z : ℍ) :
    psi8 z = psi ⟨8 * (z : ℂ), by simp [z.im_pos]⟩ := by rw [psi8]

/-- `φ(z)` equals Mathlib's `jacobiTheta (2z)`. -/
theorem phi_eq_jacobiTheta (z : ℍ) : phi z = jacobiTheta (2 * (z : ℂ)) := by
  rw [phi_def, jacobiTheta]
  refine tsum_congr fun m ↦ ?_
  congr 1
  ring

/-- Series expansion `Ψ₈(z) = ∑_{m=0}^∞ q^{(2m+1)^2}`. -/
theorem psi8_eq_tsum (z : ℍ) :
    psi8 z = ∑' m : ℕ, cexp (2 * π * I * (2 * (m : ℂ) + 1) ^ 2 * z) := by
  rw [psi8_def, psi_def]
  refine tsum_congr fun m ↦ ?_
  congr 1
  push_cast
  ring

/-- Identity `2 Ψ₈(z) = φ(z) - φ(4z)` expressing odd-square theta terms via `φ`. -/
theorem two_mul_psi8_eq_phi_sub (z : ℍ) :
    2 * psi8 z = phi z - phi ⟨4 * (z : ℂ), by simp [z.im_pos]⟩ := by
  let f : ℤ → ℂ := fun n ↦ cexp (2 * π * I * (n : ℂ) ^ 2 * z)
  have hf_eq (n : ℤ) : f n = jacobiTheta₂_term n 0 (2 * (z : ℂ)) := by
    rw [jacobiTheta₂_term]
    dsimp only [f]
    congr 1
    ring
  have hf_sum : Summable f := by
    have hfun : f = fun n ↦ jacobiTheta₂_term n 0 (2 * (z : ℂ)) := funext hf_eq
    rw [hfun, summable_jacobiTheta₂_term_iff]
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.im_ofReal_mul]
    exact mul_pos zero_lt_two z.im_pos
  have hsplit := TauCeti.tsum_int_eq_sum_fin_tsum hf_sum 2
  rw [Fin.sum_univ_two] at hsplit
  simp only [Nat.cast_ofNat, Fin.val_zero, Nat.cast_zero, add_zero, Fin.val_one, Nat.cast_one]
    at hsplit
  have heven : (∑' q : ℤ, f (q * 2)) = phi ⟨4 * (z : ℂ), by simp [z.im_pos]⟩ := by
    rw [phi_def]
    refine tsum_congr fun q ↦ ?_
    dsimp only [f]
    congr 1
    push_cast
    ring
  have hodd_sum : Summable fun m : ℕ ↦ f ((2 * m + 1 : ℤ)) :=
    hf_sum.comp_injective fun a b hab ↦ by omega
  have hodd_sum' : Summable fun m : ℕ ↦ cexp (2 * π * I * (2 * (m : ℂ) + 1) ^ 2 * z) :=
    hodd_sum.congr fun m ↦ by
      dsimp only [f]
      congr 1
      push_cast
      ring
  have hodd : (∑' q : ℤ, f (q * 2 + 1)) = 2 * psi8 z := by
    let g : ℤ → ℂ := fun q ↦ f (q * 2 + 1)
    have hge : ∀ m : ℕ, g (-(m + 1 : ℕ)) = g m := fun m ↦ by
      simp only [g, f]
      congr 1
      push_cast
      ring
    have hsum_m : (fun m : ℕ ↦ g m) = fun m : ℕ ↦ cexp (2 * π * I * (2 * (m : ℂ) + 1) ^ 2 * z) := by
      funext m
      simp only [g, f]
      congr 1
      push_cast
      ring
    have hpos : HasSum (fun m : ℕ ↦ g m) (psi8 z) := by
      rw [hsum_m, psi8_eq_tsum]
      exact hodd_sum'.hasSum
    have hneg : HasSum (fun m : ℕ ↦ g (-(m + 1 : ℕ))) (psi8 z) := by
      simpa only [hge] using hpos
    have hts : HasSum g (psi8 z + psi8 z) := hpos.of_nat_of_neg_add_one hneg
    have hts' := hts.tsum_eq
    simpa only [g, two_mul] using hts'
  have hphi : phi z = ∑' n : ℤ, f n := by rw [phi_def]
  rw [hphi, hsplit, heven, hodd]
  ring

/-! ### Exceptional sets `S`, `\widetilde{S}` and asymptotic ratio functions -/

/-- Exceptional pairs `(a, b)` for exact proportionality `N*(a,b;8n+a+3b) = C N(a,b;8n+a+3b)`. -/
def S : Finset (ℕ × ℕ) :=
  {(0, 2), (0, 4), (0, 6), (1, 1), (1, 3), (2, 0), (3, 1), (4, 0), (6, 0)}

/-- Unfolding lemma for `S`. -/
theorem S_def :
    S = {(0, 2), (0, 4), (0, 6), (1, 1), (1, 3), (2, 0), (3, 1), (4, 0), (6, 0)} := by
  rw [S]

/-- Exceptional pairs `(a, b)` for exact proportionality with `\widetilde{N}`. -/
def STilde : Finset (ℕ × ℕ) :=
  {(0, 4), (0, 8), (1, 1), (1, 5), (2, 2), (4, 0), (5, 1), (8, 0)}

/-- Unfolding lemma for `STilde`. -/
theorem STilde_def :
    STilde = {(0, 4), (0, 8), (1, 1), (1, 5), (2, 2), (4, 0), (5, 1), (8, 0)} := by
  rw [STilde]

/-- Dyadic adjustment factor `δ(a, b, ν)` from equation `(1.11)`. -/
noncomputable def delta (a b ν : ℕ) : ℝ :=
  (∑ j ∈ Finset.Icc (ν - 1) ν,
      (-1 : ℝ) ^ (b * j) * (2 : ℝ) ^ ((j : ℝ) * (((a + b : ℝ) - 2) / 2))) /
    (-2 + ∑ j ∈ Finset.range (ν + 1),
      (-1 : ℝ) ^ (b * j) * (2 : ℝ) ^ ((j : ℝ) * (((a + b : ℝ) - 2) / 2)))

/-- Unfolding lemma for `delta`. -/
theorem delta_def (a b ν : ℕ) :
    delta a b ν =
      (∑ j ∈ Finset.Icc (ν - 1) ν,
          (-1 : ℝ) ^ (b * j) * (2 : ℝ) ^ ((j : ℝ) * (((a + b : ℝ) - 2) / 2))) /
        (-2 + ∑ j ∈ Finset.range (ν + 1),
          (-1 : ℝ) ^ (b * j) * (2 : ℝ) ^ ((j : ℝ) * (((a + b : ℝ) - 2) / 2))) := by
  rw [delta]

/-- Limiting ratio `lim N*(a,b;8n+a+3b) / N(a,b;8n+a+3b)` when `a + 3b ≢ 0 (mod 8)`. -/
noncomputable def limitRatioN (a b : ℕ) : ℝ :=
  2 / ((2 : ℝ) ^ ((a + b : ℝ) - 2) +
    (-1 : ℝ) ^ b * (2 : ℝ) ^ (((a + b : ℝ) - 2) / 2) *
      Real.cos (Real.pi * ((a + 3 * b : ℕ) : ℝ) / 4) + 1)

/-- Unfolding lemma for `limitRatioN`. -/
theorem limitRatioN_def (a b : ℕ) :
    limitRatioN a b =
      2 / ((2 : ℝ) ^ ((a + b : ℝ) - 2) +
        (-1 : ℝ) ^ b * (2 : ℝ) ^ (((a + b : ℝ) - 2) / 2) *
          Real.cos (Real.pi * ((a + 3 * b : ℕ) : ℝ) / 4) + 1) := by
  rw [limitRatioN]

/-- Limiting ratio `lim N*(a,b;8n+a+3b) / \widetilde{N}(a,b;8n+a+3b)` when `4 ∣ a + 3b`. -/
noncomputable def limitRatioNTilde (a b : ℕ) : ℝ :=
  2 / ((2 : ℝ) ^ ((a + b : ℝ) - 2) +
    (-1 : ℝ) ^ b * (2 : ℝ) ^ (((a + b : ℝ) - 2) / 2) *
      Real.cos (Real.pi * ((a + 3 * b : ℕ) : ℝ) / 4))

/-- Unfolding lemma for `limitRatioNTilde`. -/
theorem limitRatioNTilde_def (a b : ℕ) :
    limitRatioNTilde a b =
      2 / ((2 : ℝ) ^ ((a + b : ℝ) - 2) +
        (-1 : ℝ) ^ b * (2 : ℝ) ^ (((a + b : ℝ) - 2) / 2) *
          Real.cos (Real.pi * ((a + 3 * b : ℕ) : ℝ) / 4)) := by
  rw [limitRatioNTilde]

/-- Limiting ratio along `2^ν ‖ 8n + a + 3b` when `8 ∣ a + 3b`. -/
noncomputable def limitRatioNMod8 (a b ν : ℕ) : ℝ :=
  2 * delta a b ν / ((2 : ℝ) ^ ((a + b : ℝ) - 2) +
    (-1 : ℝ) ^ b * (2 : ℝ) ^ (((a + b : ℝ) - 2) / 2))

/-- Unfolding lemma for `limitRatioNMod8`. -/
theorem limitRatioNMod8_def (a b ν : ℕ) :
    limitRatioNMod8 a b ν =
      2 * delta a b ν / ((2 : ℝ) ^ ((a + b : ℝ) - 2) +
        (-1 : ℝ) ^ b * (2 : ℝ) ^ (((a + b : ℝ) - 2) / 2)) := by
  rw [limitRatioNMod8]

end Papers.arxiv_2107_00787
