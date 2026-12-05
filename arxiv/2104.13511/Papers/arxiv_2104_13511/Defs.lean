module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bjørn Kjos-Hanssen, David J. Webb,
   "KL-randomness and effective dimension under strong reducibility", arXiv:2104.13511,
   https://arxiv.org/abs/2104.13511. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.AlgorithmicRandomness.Basic
public import PaperLib.Computability.AlgorithmicRandomness.Schnorr
public import PaperLib.Computability.AlgorithmicRandomness.WeakGenericity
public import PaperLib.Computability.KolmogorovComplexity.Invariance
public import PaperLib.Computability.Simple.Cohesive

import PaperLib.Computability.KolmogorovComplexity.UpperBound

/-!
# Effective Dimension Notions and Prefix-Complexity Slice Estimates

This module defines the normalized prefix-complexity ratio $K(A \upharpoonright n)/n$ and the
effective dimensions from Bjørn Kjos-Hanssen and David J. Webb, *KL-randomness and effective
dimension under strong reducibility* (`arXiv:2104.13511`), establishes uniform upper and lower
bounds, proves the Freer–Kjos-Hanssen inequalities for complex packing dimension and Theorem
`\ref{iineq}` for inescapable dimension, records Schnorr's theorem (`\ref{sch}`), evaluates
dimensions on Martin-Löf random and computable sequences, and provides shared prefix-complexity
estimates on binary slices $A[m, n)$.

## Main declarations

- `Papers.arxiv_2104_13511.prefixComplexityRatio`: normalized prefix complexity
  $K(A \upharpoonright n)/n$, with uniform lower bound `0`, uniform upper bound
  `2 + prefixComplexityBoundConst`, and asymptotic upper bound `1`
  (`Papers.arxiv_2104_13511.tendsto_prefixComplexityRatio_le_one`).
- `Papers.arxiv_2104_13511.dimH`, `Papers.arxiv_2104_13511.dimP`: effective Hausdorff dimension
  $\dim_H(A)$ and effective packing dimension $\dim_p(A)$.
- `Papers.arxiv_2104_13511.dimIS`, `Papers.arxiv_2104_13511.dimSI`: generalized
  $is$-$\mathcal{B}$ and $si$-$\mathcal{B}$ dimensions for families
  $\mathcal{B} \subseteq \mathcal{P}(\mathbb{N})$.
- `Papers.arxiv_2104_13511.infiniteComputableSets`, `Papers.arxiv_2104_13511.dimCP`,
  `Papers.arxiv_2104_13511.dimI`: the family $\mathfrak{D}$ of infinite $\Delta^0_1$ sets,
  complex packing dimension $\dim_{cp}(A)$, and inescapable dimension $\dim_i(A)$.
- `Papers.arxiv_2104_13511.dimH_le_dimCP_le_dimP`,
  `Papers.arxiv_2104_13511.dimH_le_dimI_le_dimP`: the Freer–Kjos-Hanssen inequalities and
  Theorem `\ref{iineq}`.
- `Papers.arxiv_2104_13511.schnorr_theorem`: Schnorr's characterization (`\ref{sch}`) of
  Martin-Löf randomness via prefix-free Kolmogorov complexity.
- `Papers.arxiv_2104_13511.dimH_eq_one_of_isMartinLofRandom`,
  `Papers.arxiv_2104_13511.dimP_eq_one_of_isMartinLofRandom`,
  `Papers.arxiv_2104_13511.dimCP_eq_one_of_isMartinLofRandom`,
  `Papers.arxiv_2104_13511.dimI_eq_one_of_isMartinLofRandom`,
  `Papers.arxiv_2104_13511.dimP_eq_zero_of_computable`,
  `Papers.arxiv_2104_13511.dimCP_eq_zero_of_computable`,
  `Papers.arxiv_2104_13511.dimI_eq_zero_of_computable`: boundary values on Martin-Löf random
  and computable sequences.
- `Papers.arxiv_2104_13511.seqSlice`,
  `Papers.arxiv_2104_13511.prefixComplexity_prefixWord_le_add_slice`,
  `Papers.arxiv_2104_13511.prefixComplexity_slice_le_add_prefixWord`,
  `Papers.arxiv_2104_13511.prefixComplexity_prefixWord_le_of_zero_slice`,
  `Papers.arxiv_2104_13511.prefixComplexity_prefixWord_ge_of_shifted_random_slice`,
  `Papers.arxiv_2104_13511.prefixComplexity_prefixWord_ge_of_random_slice`: reusable
  slice-complexity bounds for block-segment constructions.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2104.13511`):
- Section 2 (``): ``, ``, ``,
  ``, and ``.
- Section 3: ``, generalized dimensions `\dim_{is\mathfrak{B}}` and
  `\dim_{si\mathfrak{B}}`, and slice-complexity primitives used in the proofs of ``,
  ``, and ``.

## Formalization Notes

None for the definitions and theorems in this module.
-/

@[expose] public section

namespace Papers.arxiv_2104_13511

section ComplexityRatio

/-- Normalized prefix-free Kolmogorov complexity ratio $K(A \upharpoonright n) / n$ on `ℕ`
(evaluating to `0` at `n = 0` by real division totalization; callers restrict to positive indices
`N \ {0}`). -/
noncomputable def prefixComplexityRatio (A : ℕ → Bool) (n : ℕ) : ℝ :=
  (Computability.prefixComplexity (Computability.prefixWord A n) : ℝ) / (n : ℝ)

/-- Definitional unfolding of `Papers.arxiv_2104_13511.prefixComplexityRatio`. -/
lemma prefixComplexityRatio_def (A : ℕ → Bool) (n : ℕ) :
    prefixComplexityRatio A n =
      (Computability.prefixComplexity (Computability.prefixWord A n) : ℝ) / (n : ℝ) := rfl

/-- Nonnegativity of `Papers.arxiv_2104_13511.prefixComplexityRatio`. -/
lemma prefixComplexityRatio_nonneg (A : ℕ → Bool) (n : ℕ) :
    0 ≤ prefixComplexityRatio A n := by
  rw [prefixComplexityRatio_def]
  positivity

/-- Uniform pointwise upper bound on `Papers.arxiv_2104_13511.prefixComplexityRatio`: for every
`A` and `n`, `prefixComplexityRatio A n ≤ 2 + Computability.prefixComplexityBoundConst`. -/
lemma prefixComplexityRatio_le_const (A : ℕ → Bool) (n : ℕ) :
    prefixComplexityRatio A n ≤ 2 + (Computability.prefixComplexityBoundConst : ℝ) := by
  rw [prefixComplexityRatio_def]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Computability.prefixWord_zero, CharP.cast_eq_zero, div_zero]
    positivity
  · have hbound : (Computability.prefixComplexity (Computability.prefixWord A n) : ℝ) ≤
        2 * (n : ℝ) + (Computability.prefixComplexityBoundConst : ℝ) := by
      have hspec := Computability.prefixComplexityBoundConst_spec (Computability.prefixWord A n)
      rw [Computability.length_prefixWord] at hspec
      exact_mod_cast hspec
    have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hc_nn : (0 : ℝ) ≤ (Computability.prefixComplexityBoundConst : ℝ) := Nat.cast_nonneg _
    rw [div_le_iff₀ hnR]
    nlinarith

/-- Any image of `Papers.arxiv_2104_13511.prefixComplexityRatio A` on a set `S : Set ℕ` is
bounded below by `0`. -/
lemma bddBelow_prefixComplexityRatio_image (A : ℕ → Bool) (S : Set ℕ) :
    BddBelow (prefixComplexityRatio A '' S) :=
  ⟨0, by rintro _ ⟨n, -, rfl⟩; exact prefixComplexityRatio_nonneg A n⟩

/-- Any image of `Papers.arxiv_2104_13511.prefixComplexityRatio A` on a set `S : Set ℕ` is
bounded above by `2 + (Computability.prefixComplexityBoundConst : ℝ)`. -/
lemma bddAbove_prefixComplexityRatio_image (A : ℕ → Bool) (S : Set ℕ) :
    BddAbove (prefixComplexityRatio A '' S) :=
  ⟨2 + (Computability.prefixComplexityBoundConst : ℝ),
    by rintro _ ⟨n, -, rfl⟩; exact prefixComplexityRatio_le_const A n⟩

private lemma sq_le_two_pow_of_four_le {e : ℕ} (he : 4 ≤ e) : e * e ≤ 2 ^ e := by
  induction e, he using Nat.le_induction with
  | base => decide
  | succ k _ ih =>
    have hquad : 2 * k + 1 ≤ k * k := by nlinarith
    calc (k + 1) * (k + 1)
        = k * k + (2 * k + 1) := by ring
      _ ≤ k * k + k * k := Nat.add_le_add_left hquad _
      _ = 2 * (k * k) := by ring
      _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (k + 1) := by rw [Nat.pow_succ']

private lemma exists_forall_mul_log2_add_lt (A B : ℕ) :
    ∃ M : ℕ, ∀ m ≥ M, A * Nat.log2 m + B < m := by
  let E := max 4 (max (A + 1) (B + 1))
  refine ⟨2 ^ E, fun m hm ↦ ?_⟩
  have h16 : 16 ≤ 2 ^ E := by
    calc 16 = 2 ^ 4 := by decide
      _ ≤ 2 ^ E := Nat.pow_le_pow_right (by decide) (le_max_left 4 _)
  have hm0 : m ≠ 0 := by omega
  have hEm : E ≤ Nat.log2 m := (Nat.le_log2 hm0).mpr hm
  have h4 : 4 ≤ Nat.log2 m := (le_max_left 4 _).trans hEm
  have hA : A + 1 ≤ Nat.log2 m := ((le_max_left _ _).trans (le_max_right 4 _)).trans hEm
  have hB : B + 1 ≤ Nat.log2 m := ((le_max_right _ _).trans (le_max_right 4 _)).trans hEm
  have hsq : Nat.log2 m * Nat.log2 m ≤ 2 ^ Nat.log2 m := sq_le_two_pow_of_four_le h4
  have hlog : 2 ^ Nat.log2 m ≤ m := Nat.log2_self_le hm0
  have hmul : A * Nat.log2 m ≤ (Nat.log2 m - 1) * Nat.log2 m :=
    Nat.mul_le_mul_right _ (by omega)
  have hprod : (Nat.log2 m - 1) * Nat.log2 m + Nat.log2 m = Nat.log2 m * Nat.log2 m := by
    calc (Nat.log2 m - 1) * Nat.log2 m + Nat.log2 m
        = (Nat.log2 m - 1 + 1) * Nat.log2 m := by ring
      _ = Nat.log2 m * Nat.log2 m := by rw [Nat.sub_add_cancel (by omega)]
  have hlt : A * Nat.log2 m + B < Nat.log2 m * Nat.log2 m := by omega
  exact hlt.trans_le (hsq.trans hlog)

/-- Asymptotic upper bound: for every `A : ℕ → Bool` and every `ε > 0`, eventually
`prefixComplexityRatio A n ≤ 1 + ε`. -/
theorem tendsto_prefixComplexityRatio_le_one (A : ℕ → Bool) :
    ∀ ε > 0, ∃ m₀ : ℕ, ∀ n ≥ m₀, prefixComplexityRatio A n ≤ 1 + ε := by
  intro ε hε
  obtain ⟨c, hc⟩ := Computability.prefixComplexity_le_length_add_two_log
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨M, hM⟩ := exists_forall_mul_log2_add_lt (2 * (k + 1)) (c * (k + 1))
  refine ⟨max M 1, fun n hn ↦ ?_⟩
  have hnM : M ≤ n := le_trans (le_max_left M 1) hn
  have hn_pos : 0 < n := lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right M 1) hn)
  have hlog_lt := hM n hnM
  have hK : Computability.prefixComplexity (Computability.prefixWord A n) ≤
      n + 2 * Nat.log2 n + c := by
    simpa [Computability.length_prefixWord] using hc (Computability.prefixWord A n)
  have hmul : (k + 1) * (2 * Nat.log2 n + c) < n := by
    calc (k + 1) * (2 * Nat.log2 n + c)
        = 2 * (k + 1) * Nat.log2 n + c * (k + 1) := by ring
      _ < n := hlog_lt
  have hboundNat : (k + 1) * Computability.prefixComplexity (Computability.prefixWord A n) ≤
      (k + 2) * n := by
    calc (k + 1) * Computability.prefixComplexity (Computability.prefixWord A n)
        ≤ (k + 1) * (n + (2 * Nat.log2 n + c)) := Nat.mul_le_mul_left _ (by omega)
      _ = (k + 1) * n + (k + 1) * (2 * Nat.log2 n + c) := by ring
      _ ≤ (k + 1) * n + n := Nat.add_le_add_left hmul.le _
      _ = (k + 2) * n := by ring
  have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hcast : ((k : ℝ) + 1) *
      (Computability.prefixComplexity (Computability.prefixWord A n) : ℝ) ≤
      ((k : ℝ) + 2) * (n : ℝ) := by
    exact_mod_cast hboundNat
  have hdiv : prefixComplexityRatio A n ≤ 1 + 1 / ((k : ℝ) + 1) := by
    rw [prefixComplexityRatio_def, div_le_iff₀ hnR]
    calc (Computability.prefixComplexity (Computability.prefixWord A n) : ℝ)
        ≤ (((k : ℝ) + 2) * (n : ℝ)) / ((k : ℝ) + 1) := by
          rw [le_div_iff₀' hk_pos]; exact hcast
      _ = (1 + 1 / ((k : ℝ) + 1)) * (n : ℝ) := by field_simp [hk_pos.ne']; ring
  linarith

/-- For any infinite set `N : Set ℕ`, the infimum of `prefixComplexityRatio A` over `N \ {0}` is
at most `1`. -/
lemma sInf_prefixComplexityRatio_le_one {A : ℕ → Bool} {N : Set ℕ} (hN : N.Infinite) :
    sInf (prefixComplexityRatio A '' (N \ {0})) ≤ 1 := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨m₀, hm₀⟩ := tendsto_prefixComplexityRatio_le_one A ε hε
  obtain ⟨n, hnN, hn_gt⟩ := hN.exists_gt m₀
  have hn_mem : n ∈ N \ {0} := ⟨hnN, Set.notMem_singleton_iff.mpr (by omega)⟩
  exact (csInf_le (bddBelow_prefixComplexityRatio_image A (N \ {0})) ⟨n, hn_mem, rfl⟩).trans
    (hm₀ n hn_gt.le)

/-- For any infinite set `N : Set ℕ`, the infimum of `prefixComplexityRatio A` over `N \ {0}` is
nonnegative. -/
lemma zero_le_sInf_prefixComplexityRatio {A : ℕ → Bool} {N : Set ℕ} (hN : N.Infinite) :
    0 ≤ sInf (prefixComplexityRatio A '' (N \ {0})) := by
  obtain ⟨n, hn⟩ := (hN.sdiff (Set.finite_singleton 0)).nonempty
  refine le_csInf ⟨prefixComplexityRatio A n, n, hn, rfl⟩ ?_
  rintro _ ⟨m, -, rfl⟩
  exact prefixComplexityRatio_nonneg A m

/-- For any infinite set `N : Set ℕ`, the supremum of `prefixComplexityRatio A` over `N \ {0}` is
nonnegative. -/
lemma zero_le_sSup_prefixComplexityRatio {A : ℕ → Bool} {N : Set ℕ} (hN : N.Infinite) :
    0 ≤ sSup (prefixComplexityRatio A '' (N \ {0})) := by
  obtain ⟨n, hn⟩ := (hN.sdiff (Set.finite_singleton 0)).nonempty
  exact le_csSup_of_le (bddAbove_prefixComplexityRatio_image A (N \ {0})) ⟨n, hn, rfl⟩
    (prefixComplexityRatio_nonneg A n)

/-- For any set `S : Set ℕ`, the supremum of `prefixComplexityRatio A` over `S` is at most
`2 + (Computability.prefixComplexityBoundConst : ℝ)`. -/
lemma sSup_prefixComplexityRatio_le_const (A : ℕ → Bool) (S : Set ℕ) :
    sSup (prefixComplexityRatio A '' S) ≤ 2 + (Computability.prefixComplexityBoundConst : ℝ) := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨n, hn⟩
  · simp only [Set.image_empty, Real.sSup_empty]
    positivity
  · refine csSup_le ⟨prefixComplexityRatio A n, n, hn, rfl⟩ ?_
    rintro _ ⟨m, -, rfl⟩
    exact prefixComplexityRatio_le_const A m

end ComplexityRatio

section DimensionDefinitions

/-- Effective Hausdorff dimension of `A : ℕ → Bool`,
$\dim_H(A) = \sup_{m \in \mathbb{N}} \inf_{n \ge m,\, n > 0} K(A \upharpoonright n) / n$. -/
noncomputable def dimH (A : ℕ → Bool) : ℝ :=
  sSup ((fun m : ℕ ↦ sInf (prefixComplexityRatio A '' (Set.Ici m \ {0}))) '' Set.univ)

/-- Effective packing dimension of `A : ℕ → Bool`,
$\dim_p(A) = \inf_{m \in \mathbb{N}} \sup_{n \ge m,\, n > 0} K(A \upharpoonright n) / n$. -/
noncomputable def dimP (A : ℕ → Bool) : ℝ :=
  sInf ((fun m : ℕ ↦ sSup (prefixComplexityRatio A '' (Set.Ici m \ {0}))) '' Set.univ)

/-- Generalized `is`-dimension relative to a family `ℬ : Set (Set ℕ)` of index sets,
$\dim_{is\mathcal{B}}(A) = \inf_{N \in \mathcal{B}} \sup_{n \in N \setminus \{0\}}
K(A \upharpoonright n) / n$. -/
noncomputable def dimIS (ℬ : Set (Set ℕ)) (A : ℕ → Bool) : ℝ :=
  sInf ((fun N : Set ℕ ↦ sSup (prefixComplexityRatio A '' (N \ {0}))) '' ℬ)

/-- Generalized `si`-dimension relative to a family `ℬ : Set (Set ℕ)` of index sets,
$\dim_{si\mathcal{B}}(A) = \sup_{N \in \mathcal{B}} \inf_{n \in N \setminus \{0\}}
K(A \upharpoonright n) / n$. -/
noncomputable def dimSI (ℬ : Set (Set ℕ)) (A : ℕ → Bool) : ℝ :=
  sSup ((fun N : Set ℕ ↦ sInf (prefixComplexityRatio A '' (N \ {0}))) '' ℬ)

/-- The collection $\mathfrak{D}$ of all infinite computable ($\Delta^0_1$) subsets of `ℕ`. -/
def infiniteComputableSets : Set (Set ℕ) := Set.infiniteDeltaClass ∅ 1

/-- Complex packing dimension of `A : ℕ → Bool`,
$\dim_{cp}(A) = \sup_{N \in \mathfrak{D}} \inf_{n \in N \setminus \{0\}}
K(A \upharpoonright n) / n$. -/
noncomputable def dimCP (A : ℕ → Bool) : ℝ := dimSI infiniteComputableSets A

/-- Inescapable dimension of `A : ℕ → Bool`,
$\dim_i(A) = \inf_{N \in \mathfrak{D}} \sup_{n \in N \setminus \{0\}}
K(A \upharpoonright n) / n$. -/
noncomputable def dimI (A : ℕ → Bool) : ℝ := dimIS infiniteComputableSets A

/-- Definitional unfolding of `Papers.arxiv_2104_13511.dimH`. -/
lemma dimH_def (A : ℕ → Bool) :
    dimH A =
      sSup ((fun m : ℕ ↦ sInf (prefixComplexityRatio A '' (Set.Ici m \ {0}))) '' Set.univ) := rfl

/-- Definitional unfolding of `Papers.arxiv_2104_13511.dimP`. -/
lemma dimP_def (A : ℕ → Bool) :
    dimP A =
      sInf ((fun m : ℕ ↦ sSup (prefixComplexityRatio A '' (Set.Ici m \ {0}))) '' Set.univ) := rfl

/-- Definitional unfolding of `Papers.arxiv_2104_13511.dimIS`. -/
lemma dimIS_def (ℬ : Set (Set ℕ)) (A : ℕ → Bool) :
    dimIS ℬ A =
      sInf ((fun N : Set ℕ ↦ sSup (prefixComplexityRatio A '' (N \ {0}))) '' ℬ) := rfl

/-- Definitional unfolding of `Papers.arxiv_2104_13511.dimSI`. -/
lemma dimSI_def (ℬ : Set (Set ℕ)) (A : ℕ → Bool) :
    dimSI ℬ A =
      sSup ((fun N : Set ℕ ↦ sInf (prefixComplexityRatio A '' (N \ {0}))) '' ℬ) := rfl

/-- Definitional unfolding of `Papers.arxiv_2104_13511.infiniteComputableSets`. -/
lemma infiniteComputableSets_def :
    infiniteComputableSets = Set.infiniteDeltaClass ∅ 1 := rfl

/-- Definitional unfolding of `Papers.arxiv_2104_13511.dimCP`. -/
lemma dimCP_def (A : ℕ → Bool) : dimCP A = dimSI infiniteComputableSets A := rfl

/-- Definitional unfolding of `Papers.arxiv_2104_13511.dimI`. -/
lemma dimI_def (A : ℕ → Bool) : dimI A = dimIS infiniteComputableSets A := rfl

end DimensionDefinitions

section DimensionProperties

private lemma bddAbove_dimH_set (A : ℕ → Bool) :
    BddAbove ((fun m : ℕ ↦ sInf (prefixComplexityRatio A '' (Set.Ici m \ {0}))) '' Set.univ) :=
  ⟨1, by rintro _ ⟨m, -, rfl⟩; exact sInf_prefixComplexityRatio_le_one (Set.Ici_infinite m)⟩

private lemma bddBelow_dimP_set (A : ℕ → Bool) :
    BddBelow ((fun m : ℕ ↦ sSup (prefixComplexityRatio A '' (Set.Ici m \ {0}))) '' Set.univ) :=
  ⟨0, by rintro _ ⟨m, -, rfl⟩; exact zero_le_sSup_prefixComplexityRatio (Set.Ici_infinite m)⟩

private lemma bddAbove_dimSI_set {ℬ : Set (Set ℕ)} (hinf : ∀ N ∈ ℬ, N.Infinite) (A : ℕ → Bool) :
    BddAbove ((fun N : Set ℕ ↦ sInf (prefixComplexityRatio A '' (N \ {0}))) '' ℬ) :=
  ⟨1, by rintro _ ⟨N, hN, rfl⟩; exact sInf_prefixComplexityRatio_le_one (hinf N hN)⟩

private lemma bddBelow_dimIS_set {ℬ : Set (Set ℕ)} (hinf : ∀ N ∈ ℬ, N.Infinite) (A : ℕ → Bool) :
    BddBelow ((fun N : Set ℕ ↦ sSup (prefixComplexityRatio A '' (N \ {0}))) '' ℬ) :=
  ⟨0, by rintro _ ⟨N, hN, rfl⟩; exact zero_le_sSup_prefixComplexityRatio (hinf N hN)⟩

/-- If `ℬ` contains every final segment `Set.Ici m`, then `dimH A ≤ dimSI ℬ A`. -/
theorem dimH_le_dimSI_of_forall_Ici {ℬ : Set (Set ℕ)} (hIci : ∀ m : ℕ, Set.Ici m ∈ ℬ)
    (hinf : ∀ N ∈ ℬ, N.Infinite) (A : ℕ → Bool) : dimH A ≤ dimSI ℬ A := by
  rw [dimH_def, dimSI_def]
  refine csSup_le ⟨_, 0, Set.mem_univ 0, rfl⟩ ?_
  rintro _ ⟨m, -, rfl⟩
  exact le_csSup (bddAbove_dimSI_set hinf A) ⟨Set.Ici m, hIci m, rfl⟩

/-- If `ℬ` is a nonempty collection of infinite sets, then `dimSI ℬ A ≤ dimP A`. -/
theorem dimSI_le_dimP_of_forall_infinite {ℬ : Set (Set ℕ)} (hℬ : ℬ.Nonempty)
    (hinf : ∀ N ∈ ℬ, N.Infinite) (A : ℕ → Bool) : dimSI ℬ A ≤ dimP A := by
  obtain ⟨N₀, hN₀⟩ := hℬ
  rw [dimSI_def, dimP_def]
  refine csSup_le ⟨_, N₀, hN₀, rfl⟩ ?_
  rintro _ ⟨N, hN, rfl⟩
  refine le_csInf ⟨_, 0, Set.mem_univ 0, rfl⟩ ?_
  rintro _ ⟨m, -, rfl⟩
  have hN_inter : ((N ∩ Set.Ici m) \ {0}).Nonempty := by
    have h1 : (N ∩ Set.Ici m).Infinite :=
      ((hinf N hN).sdiff (Set.finite_Iio m)).mono fun x hx ↦
        ⟨((Set.mem_sdiff _).mp hx).1,
          Set.mem_Ici.2 (not_lt.1 (by simpa [Set.mem_Iio] using ((Set.mem_sdiff _).mp hx).2))⟩
    exact (h1.sdiff (Set.finite_singleton 0)).nonempty
  obtain ⟨k, ⟨hkN, hkm⟩, hk0⟩ := hN_inter
  have hmemN : prefixComplexityRatio A k ∈ prefixComplexityRatio A '' (N \ {0}) :=
    ⟨k, ⟨hkN, hk0⟩, rfl⟩
  have hmemM : prefixComplexityRatio A k ∈ prefixComplexityRatio A '' (Set.Ici m \ {0}) :=
    ⟨k, ⟨hkm, hk0⟩, rfl⟩
  exact (csInf_le (bddBelow_prefixComplexityRatio_image A (N \ {0})) hmemN).trans
    (le_csSup (bddAbove_prefixComplexityRatio_image A (Set.Ici m \ {0})) hmemM)

/-- If `ℬ` is a nonempty collection of infinite sets, then `dimH A ≤ dimIS ℬ A`. -/
theorem dimH_le_dimIS_of_forall_infinite {ℬ : Set (Set ℕ)} (hℬ : ℬ.Nonempty)
    (hinf : ∀ N ∈ ℬ, N.Infinite) (A : ℕ → Bool) : dimH A ≤ dimIS ℬ A := by
  obtain ⟨N₀, hN₀⟩ := hℬ
  rw [dimH_def, dimIS_def]
  refine csSup_le ⟨_, 0, Set.mem_univ 0, rfl⟩ ?_
  rintro _ ⟨m, -, rfl⟩
  refine le_csInf ⟨_, N₀, hN₀, rfl⟩ ?_
  rintro _ ⟨N, hN, rfl⟩
  have hN_inter : ((N ∩ Set.Ici m) \ {0}).Nonempty := by
    have h1 : (N ∩ Set.Ici m).Infinite :=
      ((hinf N hN).sdiff (Set.finite_Iio m)).mono fun x hx ↦
        ⟨((Set.mem_sdiff _).mp hx).1,
          Set.mem_Ici.2 (not_lt.1 (by simpa [Set.mem_Iio] using ((Set.mem_sdiff _).mp hx).2))⟩
    exact (h1.sdiff (Set.finite_singleton 0)).nonempty
  obtain ⟨k, ⟨hkN, hkm⟩, hk0⟩ := hN_inter
  have hmemM : prefixComplexityRatio A k ∈ prefixComplexityRatio A '' (Set.Ici m \ {0}) :=
    ⟨k, ⟨hkm, hk0⟩, rfl⟩
  have hmemN : prefixComplexityRatio A k ∈ prefixComplexityRatio A '' (N \ {0}) :=
    ⟨k, ⟨hkN, hk0⟩, rfl⟩
  exact (csInf_le (bddBelow_prefixComplexityRatio_image A (Set.Ici m \ {0})) hmemM).trans
    (le_csSup (bddAbove_prefixComplexityRatio_image A (N \ {0})) hmemN)

/-- If `ℬ` contains every final segment `Set.Ici m`, then `dimIS ℬ A ≤ dimP A`. -/
theorem dimIS_le_dimP_of_forall_Ici {ℬ : Set (Set ℕ)} (hIci : ∀ m : ℕ, Set.Ici m ∈ ℬ)
    (hinf : ∀ N ∈ ℬ, N.Infinite) (A : ℕ → Bool) : dimIS ℬ A ≤ dimP A := by
  rw [dimIS_def, dimP_def]
  refine le_csInf ⟨_, 0, Set.mem_univ 0, rfl⟩ ?_
  rintro _ ⟨m, -, rfl⟩
  exact csInf_le (bddBelow_dimIS_set hinf A) ⟨Set.Ici m, hIci m, rfl⟩

/-- Nonnegativity of effective Hausdorff dimension `dimH A`. -/
lemma zero_le_dimH (A : ℕ → Bool) : 0 ≤ dimH A := by
  rw [dimH_def]
  exact le_csSup_of_le (bddAbove_dimH_set A) ⟨0, Set.mem_univ 0, rfl⟩
    (zero_le_sInf_prefixComplexityRatio (Set.Ici_infinite 0))

/-- Upper bound `dimP A ≤ 1` for effective packing dimension `dimP A`. -/
lemma dimP_le_one (A : ℕ → Bool) : dimP A ≤ 1 := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨m₀, hm₀⟩ := tendsto_prefixComplexityRatio_le_one A ε hε
  rw [dimP_def]
  refine (csInf_le (bddBelow_dimP_set A) ⟨max m₀ 1, Set.mem_univ _, rfl⟩).trans ?_
  refine csSup_le ⟨prefixComplexityRatio A (max m₀ 1), max m₀ 1,
    ⟨Set.mem_Ici.mpr le_rfl, Set.notMem_singleton_iff.mpr (by omega)⟩, rfl⟩ ?_
  rintro _ ⟨n, ⟨hn, -⟩, rfl⟩
  exact hm₀ n (le_trans (le_max_left m₀ 1) hn)

/-- Every binary sequence `A : ℕ → Bool` satisfies `dimH A ≤ dimP A`. -/
theorem dimH_le_dimP (A : ℕ → Bool) : dimH A ≤ dimP A := by
  have hIci : ∀ m : ℕ, Set.Ici m ∈ Set.range (Set.Ici : ℕ → Set ℕ) := fun m ↦ ⟨m, rfl⟩
  have hinf : ∀ N ∈ Set.range (Set.Ici : ℕ → Set ℕ), N.Infinite := by
    rintro _ ⟨m, rfl⟩; exact Set.Ici_infinite m
  exact (dimH_le_dimIS_of_forall_infinite ⟨Set.Ici 0, Set.mem_range.mpr ⟨0, rfl⟩⟩ hinf A).trans
    (dimIS_le_dimP_of_forall_Ici hIci hinf A)

/-- Monotonicity of `dimSI` in the index-set family `ℬ`. -/
theorem dimSI_mono {ℬ₁ ℬ₂ : Set (Set ℕ)} (hsub : ℬ₁ ⊆ ℬ₂) (h₁ : ℬ₁.Nonempty)
    (hinf₂ : ∀ N ∈ ℬ₂, N.Infinite) (A : ℕ → Bool) : dimSI ℬ₁ A ≤ dimSI ℬ₂ A := by
  rw [dimSI_def, dimSI_def]
  obtain ⟨N₀, hN₀⟩ := h₁
  exact csSup_le_csSup (bddAbove_dimSI_set hinf₂ A) ⟨_, N₀, hN₀, rfl⟩ (Set.image_mono hsub)

/-- Antitonicity of `dimIS` in the index-set family `ℬ`. -/
theorem dimIS_anti {ℬ₁ ℬ₂ : Set (Set ℕ)} (hsub : ℬ₁ ⊆ ℬ₂) (h₁ : ℬ₁.Nonempty)
    (hinf₂ : ∀ N ∈ ℬ₂, N.Infinite) (A : ℕ → Bool) : dimIS ℬ₂ A ≤ dimIS ℬ₁ A := by
  rw [dimIS_def, dimIS_def]
  obtain ⟨N₀, hN₀⟩ := h₁
  exact csInf_le_csInf (bddBelow_dimIS_set hinf₂ A) ⟨_, N₀, hN₀, rfl⟩ (Set.image_mono hsub)

/-- Nonnegativity of `dimSI ℬ A` whenever `ℬ` is a nonempty collection of infinite sets. -/
lemma zero_le_dimSI {ℬ : Set (Set ℕ)} (hℬ : ℬ.Nonempty) (hinf : ∀ N ∈ ℬ, N.Infinite)
    (A : ℕ → Bool) : 0 ≤ dimSI ℬ A := by
  obtain ⟨N₀, hN₀⟩ := hℬ
  rw [dimSI_def]
  exact le_csSup_of_le (bddAbove_dimSI_set hinf A) ⟨N₀, hN₀, rfl⟩
    (zero_le_sInf_prefixComplexityRatio (hinf N₀ hN₀))

/-- Upper bound `dimSI ℬ A ≤ 1` whenever `ℬ` is a nonempty collection of infinite sets. -/
lemma dimSI_le_one {ℬ : Set (Set ℕ)} (hℬ : ℬ.Nonempty) (hinf : ∀ N ∈ ℬ, N.Infinite)
    (A : ℕ → Bool) : dimSI ℬ A ≤ 1 :=
  (dimSI_le_dimP_of_forall_infinite hℬ hinf A).trans (dimP_le_one A)

/-- Nonnegativity of `dimIS ℬ A` whenever `ℬ` is a nonempty collection of infinite sets. -/
lemma zero_le_dimIS {ℬ : Set (Set ℕ)} (hℬ : ℬ.Nonempty) (hinf : ∀ N ∈ ℬ, N.Infinite)
    (A : ℕ → Bool) : 0 ≤ dimIS ℬ A :=
  (zero_le_dimH A).trans (dimH_le_dimIS_of_forall_infinite hℬ hinf A)

/-- Upper bound `dimIS ℬ A ≤ 1` whenever `ℬ` contains every final segment `Set.Ici m` and all
members of `ℬ` are infinite. -/
lemma dimIS_le_one {ℬ : Set (Set ℕ)} (hIci : ∀ m : ℕ, Set.Ici m ∈ ℬ)
    (hinf : ∀ N ∈ ℬ, N.Infinite) (A : ℕ → Bool) : dimIS ℬ A ≤ 1 :=
  (dimIS_le_dimP_of_forall_Ici hIci hinf A).trans (dimP_le_one A)

lemma Ici_mem_infiniteComputableSets (m : ℕ) : Set.Ici m ∈ infiniteComputableSets := by
  rw [infiniteComputableSets_def, Set.mem_infiniteDeltaClass]
  exact ⟨Set.Ici_infinite m, Set.isDelta_mem_Ici ∅ m 1⟩

lemma infinite_of_mem_infiniteComputableSets {N : Set ℕ} (hN : N ∈ infiniteComputableSets) :
    N.Infinite :=
  hN.1

/-- **Freer–Kjos-Hanssen Inequality**: for every `A : ℕ → Bool`,
`0 ≤ dimH A ≤ dimCP A ≤ dimP A ≤ 1`. -/
theorem dimH_le_dimCP_le_dimP (A : ℕ → Bool) :
    0 ≤ dimH A ∧ dimH A ≤ dimCP A ∧ dimCP A ≤ dimP A ∧ dimP A ≤ 1 := by
  refine ⟨zero_le_dimH A, ?_, ?_, dimP_le_one A⟩
  · rw [dimCP_def]
    exact dimH_le_dimSI_of_forall_Ici Ici_mem_infiniteComputableSets
      (fun _ hN ↦ infinite_of_mem_infiniteComputableSets hN) A
  · rw [dimCP_def]
    exact dimSI_le_dimP_of_forall_infinite ⟨Set.Ici 0, Ici_mem_infiniteComputableSets 0⟩
      (fun _ hN ↦ infinite_of_mem_infiniteComputableSets hN) A

/-- Fundamental inequalities for inescapable dimension: for every `A : ℕ → Bool`,
`0 ≤ dimH A ≤ dimI A ≤ dimP A ≤ 1`. -/
theorem dimH_le_dimI_le_dimP (A : ℕ → Bool) :
    0 ≤ dimH A ∧ dimH A ≤ dimI A ∧ dimI A ≤ dimP A ∧ dimP A ≤ 1 := by
  refine ⟨zero_le_dimH A, ?_, ?_, dimP_le_one A⟩
  · rw [dimI_def]
    exact dimH_le_dimIS_of_forall_infinite ⟨Set.Ici 0, Ici_mem_infiniteComputableSets 0⟩
      (fun _ hN ↦ infinite_of_mem_infiniteComputableSets hN) A
  · rw [dimI_def]
    exact dimIS_le_dimP_of_forall_Ici Ici_mem_infiniteComputableSets
      (fun _ hN ↦ infinite_of_mem_infiniteComputableSets hN) A

/-- Any Martin-Löf random sequence `R : ℕ → Bool` has effective Hausdorff dimension `1`. -/
theorem dimH_eq_one_of_isMartinLofRandom {R : ℕ → Bool}
    (hR : Computability.IsMartinLofRandom R) : dimH R = 1 := by
  have hle : dimH R ≤ 1 := (dimH_le_dimP R).trans (dimP_le_one R)
  refine le_antisymm hle ?_
  obtain ⟨c, hc⟩ := Computability.isMartinLofRandom_iff_isPrefixComplexRandom.mp hR
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  let m : ℕ := max 1 (c * (k + 1))
  have hm_pos : 0 < m := Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _)
  have hmin : 1 - 1 / ((k : ℝ) + 1) ≤
      sInf (prefixComplexityRatio R '' (Set.Ici m \ {0})) := by
    refine le_csInf ⟨prefixComplexityRatio R m, m,
      ⟨Set.mem_Ici.mpr le_rfl, Set.notMem_singleton_iff.mpr hm_pos.ne'⟩, rfl⟩ ?_
    rintro _ ⟨n, ⟨hn, -⟩, rfl⟩
    have hn_pos : 0 < n := lt_of_lt_of_le hm_pos hn
    have hcn : c * (k + 1) ≤ n := (le_max_right 1 _).trans hn
    have hKn := hc n
    have hmul :
        k * n ≤ (k + 1) * Computability.prefixComplexity (Computability.prefixWord R n) := by
      have h1 : (k + 1) * n ≤
          (k + 1) * Computability.prefixComplexity (Computability.prefixWord R n) +
            c * (k + 1) := by
        calc (k + 1) * n
            ≤ (k + 1) *
                (Computability.prefixComplexity (Computability.prefixWord R n) + c) :=
              Nat.mul_le_mul_left (k + 1) hKn
          _ = (k + 1) * Computability.prefixComplexity (Computability.prefixWord R n) +
                c * (k + 1) := by ring
      have h2 : k * n + n = (k + 1) * n := by ring
      omega
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
    have hcast : (k : ℝ) * (n : ℝ) ≤
        ((k : ℝ) + 1) * (Computability.prefixComplexity (Computability.prefixWord R n) : ℝ) := by
      exact_mod_cast hmul
    rw [prefixComplexityRatio_def, le_div_iff₀ hnR]
    calc (1 - 1 / ((k : ℝ) + 1)) * (n : ℝ)
        = ((k : ℝ) * (n : ℝ)) / ((k : ℝ) + 1) := by field_simp [hk_pos.ne']; ring
      _ ≤ (Computability.prefixComplexity (Computability.prefixWord R n) : ℝ) := by
          rw [div_le_iff₀' hk_pos]; exact hcast
  have h1 : 1 - 1 / ((k : ℝ) + 1) ≤ dimH R := by
    rw [dimH_def]
    exact hmin.trans (le_csSup (bddAbove_dimH_set R) ⟨m, Set.mem_univ m, rfl⟩)
  linarith

/-- Any Martin-Löf random sequence `R : ℕ → Bool` has effective packing dimension `1`. -/
theorem dimP_eq_one_of_isMartinLofRandom {R : ℕ → Bool}
    (hR : Computability.IsMartinLofRandom R) : dimP R = 1 :=
  le_antisymm (dimP_le_one R)
    ((dimH_eq_one_of_isMartinLofRandom hR).symm ▸ dimH_le_dimP R)

/-- Any Martin-Löf random sequence `R : ℕ → Bool` has complex packing dimension `1`. -/
theorem dimCP_eq_one_of_isMartinLofRandom {R : ℕ → Bool}
    (hR : Computability.IsMartinLofRandom R) : dimCP R = 1 := by
  have h := dimH_le_dimCP_le_dimP R
  rw [dimH_eq_one_of_isMartinLofRandom hR, dimP_eq_one_of_isMartinLofRandom hR] at h
  linarith

/-- Any Martin-Löf random sequence `R : ℕ → Bool` has inescapable dimension `1`. -/
theorem dimI_eq_one_of_isMartinLofRandom {R : ℕ → Bool}
    (hR : Computability.IsMartinLofRandom R) : dimI R = 1 := by
  have h := dimH_le_dimI_le_dimP R
  rw [dimH_eq_one_of_isMartinLofRandom hR, dimP_eq_one_of_isMartinLofRandom hR] at h
  linarith

/-- Any computable sequence `A : ℕ → Bool` has effective packing dimension `0`. -/
theorem dimP_eq_zero_of_computable {A : ℕ → Bool} (hA : Computable A) : dimP A = 0 := by
  have hge : 0 ≤ dimP A := (zero_le_dimH A).trans (dimH_le_dimP A)
  refine le_antisymm ?_ hge
  obtain ⟨c, hc⟩ := Computability.prefixComplexity_map_le
    ((Computability.computable_prefixWord hA).comp Computable.list_length)
  obtain ⟨c₂, hc₂⟩ := Computability.prefixComplexity_replicate_false_le
  have hK : ∀ n : ℕ, Computability.prefixComplexity (Computability.prefixWord A n) ≤
      2 * Nat.log2 n + (c₂ + c) := fun n ↦ by
    have h1 := hc (List.replicate n false)
    simp only [List.length_replicate] at h1
    have h2 := hc₂ n
    omega
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨M, hM⟩ := exists_forall_mul_log2_add_lt (2 * (k + 1)) ((c₂ + c) * (k + 1))
  let m : ℕ := max M 1
  rw [dimP_def]
  refine (csInf_le (bddBelow_dimP_set A) ⟨m, Set.mem_univ m, rfl⟩).trans ?_
  refine csSup_le ⟨prefixComplexityRatio A m, m,
    ⟨Set.mem_Ici.mpr le_rfl, Set.notMem_singleton_iff.mpr (by omega)⟩, rfl⟩ ?_
  rintro _ ⟨n, ⟨hn, -⟩, rfl⟩
  have hnM : M ≤ n := (le_max_left M 1).trans hn
  have hn_pos : 0 < n := lt_of_lt_of_le Nat.zero_lt_one ((le_max_right M 1).trans hn)
  have hlt := hM n hnM
  have hmul : (k + 1) * Computability.prefixComplexity (Computability.prefixWord A n) ≤ n := by
    calc (k + 1) * Computability.prefixComplexity (Computability.prefixWord A n)
        ≤ (k + 1) * (2 * Nat.log2 n + (c₂ + c)) := Nat.mul_le_mul_left _ (hK n)
      _ = 2 * (k + 1) * Nat.log2 n + (c₂ + c) * (k + 1) := by ring
      _ ≤ n := hlt.le
  have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hcast : ((k : ℝ) + 1) *
      (Computability.prefixComplexity (Computability.prefixWord A n) : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast hmul
  have hdiv : prefixComplexityRatio A n ≤ 1 / ((k : ℝ) + 1) := by
    rw [prefixComplexityRatio_def, div_le_iff₀ hnR]
    calc (Computability.prefixComplexity (Computability.prefixWord A n) : ℝ)
        ≤ (n : ℝ) / ((k : ℝ) + 1) := by rw [le_div_iff₀' hk_pos]; exact hcast
      _ = (1 / ((k : ℝ) + 1)) * (n : ℝ) := by ring
  linarith

/-- Any computable sequence `A : ℕ → Bool` has complex packing dimension `0`. -/
theorem dimCP_eq_zero_of_computable {A : ℕ → Bool} (hA : Computable A) : dimCP A = 0 := by
  have h := dimH_le_dimCP_le_dimP A
  rw [dimP_eq_zero_of_computable hA] at h
  linarith

/-- Any computable sequence `A : ℕ → Bool` has inescapable dimension `0`. -/
theorem dimI_eq_zero_of_computable {A : ℕ → Bool} (hA : Computable A) : dimI A = 0 := by
  have h := dimH_le_dimI_le_dimP A
  rw [dimP_eq_zero_of_computable hA] at h
  linarith

/-- Schnorr's prefix-complexity characterization of Martin-Löf randomness: a binary sequence
`A : ℕ → Bool` is Martin-Löf random if and only if
`∃ c : ℕ, ∀ n : ℕ, n ≤ prefixComplexity (prefixWord A n) + c`. -/
theorem schnorr_theorem (A : ℕ → Bool) :
    Computability.IsMartinLofRandom A ↔
      ∃ c : ℕ, ∀ n : ℕ, n ≤ Computability.prefixComplexity (Computability.prefixWord A n) + c :=
  Computability.isMartinLofRandom_iff_isPrefixComplexRandom.trans
    Computability.isPrefixComplexRandom_iff

end DimensionProperties

section SliceComplexity

/-- Finite slice $A[m, n) = A(m) A(m+1) \dots A(n-1)$ as `(prefixWord A n).drop m`. -/
def seqSlice (A : ℕ → Bool) (m n : ℕ) : List Bool :=
  (Computability.prefixWord A n).drop m

/-- Definitional unfolding of `Papers.arxiv_2104_13511.seqSlice`. -/
lemma seqSlice_def (A : ℕ → Bool) (m n : ℕ) :
    seqSlice A m n = (Computability.prefixWord A n).drop m := rfl

/-- Length of `Papers.arxiv_2104_13511.seqSlice A m n` is `n - m`. -/
@[simp, grind =] lemma length_seqSlice (A : ℕ → Bool) (m n : ℕ) :
    (seqSlice A m n).length = n - m := by
  simp [seqSlice, Computability.length_prefixWord]

/-- Indexing into `Papers.arxiv_2104_13511.seqSlice A m n` for
`i < (seqSlice A m n).length` gives `A (m + i)`. -/
@[simp, grind =] lemma getElem_seqSlice (A : ℕ → Bool) (m n i : ℕ)
    (hi : i < (seqSlice A m n).length) : (seqSlice A m n)[i] = A (m + i) := by
  simp [seqSlice, Computability.getElem_prefixWord]

/-- Concatenating `prefixWord A m` with `seqSlice A m n` recovers `prefixWord A n` when `m ≤ n`. -/
lemma prefixWord_eq_append_seqSlice (A : ℕ → Bool) {m n : ℕ} (hmn : m ≤ n) :
    Computability.prefixWord A n = Computability.prefixWord A m ++ seqSlice A m n := by
  rw [seqSlice_def, ← Computability.take_prefixWord A hmn, List.take_append_drop]

/-- Two sequences agreeing on `[m, n)` produce identical slices
`seqSlice A m n = seqSlice B m n`. -/
lemma seqSlice_eq_of_eqOn {A B : ℕ → Bool} {m n : ℕ}
    (h : ∀ j, m ≤ j → j < n → A j = B j) : seqSlice A m n = seqSlice B m n := by
  refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
  have hin : m + i < n := by rw [length_seqSlice] at hi₁; omega
  rw [getElem_seqSlice, getElem_seqSlice]
  exact h (m + i) (Nat.le_add_right m i) hin

/-- If `∀ j ∈ [m, n), A j = false`, then `seqSlice A m n = List.replicate (n - m) false`. -/
lemma seqSlice_eq_replicate_false {A : ℕ → Bool} {m n : ℕ}
    (h : ∀ j, m ≤ j → j < n → A j = false) :
    seqSlice A m n = List.replicate (n - m) false := by
  refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
  have hin : m + i < n := by rw [length_seqSlice] at hi₁; omega
  rw [getElem_seqSlice, List.getElem_replicate]
  exact h (m + i) (Nat.le_add_right m i) hin

/-- If `∀ j ∈ [m, n), B j = R (j - m)`, then `seqSlice B m n = prefixWord R (n - m)`. -/
lemma seqSlice_eq_prefixWord_of_shifted {B R : ℕ → Bool} {m n : ℕ}
    (h : ∀ j, m ≤ j → j < n → B j = R (j - m)) :
    seqSlice B m n = Computability.prefixWord R (n - m) := by
  refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
  have hin : m + i < n := by rw [length_seqSlice] at hi₁; omega
  rw [getElem_seqSlice, Computability.getElem_prefixWord]
  simpa [Nat.add_sub_cancel_left] using h (m + i) (Nat.le_add_right m i) hin

/-- Uniform prefix-complexity subadditivity over prefix and slice:
`K(A ↾ n) ≤ K(A ↾ m) + K(A[m, n)) + c` for `m ≤ n`. -/
theorem prefixComplexity_prefixWord_le_add_slice :
    ∃ c : ℕ, ∀ (A : ℕ → Bool) (m n : ℕ), m ≤ n →
      Computability.prefixComplexity (Computability.prefixWord A n) ≤
        Computability.prefixComplexity (Computability.prefixWord A m) +
          Computability.prefixComplexity (seqSlice A m n) + c := by
  obtain ⟨c, hc⟩ := Computability.prefixComplexity_append_le
  refine ⟨c, fun A m n hmn ↦ ?_⟩
  rw [prefixWord_eq_append_seqSlice A hmn]
  exact hc (Computability.prefixWord A m) (seqSlice A m n)

/-- Uniform upper bound for recovering the slice `A[m, n)` from `A ↾ m` and `A ↾ n`:
`K(A[m, n)) ≤ K(A ↾ m) + K(A ↾ n) + c` for `m ≤ n`. -/
theorem prefixComplexity_slice_le_add_prefixWord :
    ∃ c : ℕ, ∀ (A : ℕ → Bool) (m n : ℕ), m ≤ n →
      Computability.prefixComplexity (seqSlice A m n) ≤
        Computability.prefixComplexity (Computability.prefixWord A m) +
          Computability.prefixComplexity (Computability.prefixWord A n) + c := by
  have hf : Primrec (fun p : List Bool × List Bool ↦ p.2.drop p.1.length) :=
    Primrec.list_drop.comp (Primrec.list_length.comp Primrec.fst) Primrec.snd
  obtain ⟨c, hc⟩ := Computability.prefixComplexity_map₂_le hf
  refine ⟨c, fun A m n _ ↦ ?_⟩
  simpa [seqSlice_def, Computability.length_prefixWord] using
    hc (Computability.prefixWord A m) (Computability.prefixWord A n)

/-- Zero-slice upper bound: if `A` vanishes on `[m, n)` (`m ≤ n`), then
`K(A ↾ n) ≤ 2 * m + 2 * Nat.log2 (n - m) + c`. -/
theorem prefixComplexity_prefixWord_le_of_zero_slice :
    ∃ c : ℕ, ∀ (A : ℕ → Bool) (m n : ℕ), m ≤ n →
      (∀ j, m ≤ j → j < n → A j = false) →
        Computability.prefixComplexity (Computability.prefixWord A n) ≤
          2 * m + 2 * Nat.log2 (n - m) + c := by
  obtain ⟨c₁, hc₁⟩ := prefixComplexity_prefixWord_le_add_slice
  obtain ⟨c₂, hc₂⟩ := Computability.prefixComplexity_replicate_false_le
  refine ⟨Computability.prefixComplexityBoundConst + c₂ + c₁, fun A m n hmn hzero ↦ ?_⟩
  have h1 := hc₁ A m n hmn
  have h2 := Computability.prefixComplexityBoundConst_spec (Computability.prefixWord A m)
  rw [Computability.length_prefixWord] at h2
  have h3 := hc₂ (n - m)
  rw [← seqSlice_eq_replicate_false hzero] at h3
  omega

/-- Shifted random-slice lower bound: if `R : ℕ → Bool` is Martin-Löf random, then there exists
`c : ℕ` such that for any `B : ℕ → Bool` and `m ≤ n`, if `B j = R (j - m)` on `[m, n)`, then
`n ≤ K(B ↾ n) + 3 * m + c`. -/
theorem prefixComplexity_prefixWord_ge_of_shifted_random_slice {R : ℕ → Bool}
    (hR : Computability.IsMartinLofRandom R) :
    ∃ c : ℕ, ∀ (B : ℕ → Bool) (m n : ℕ), m ≤ n →
      (∀ j, m ≤ j → j < n → B j = R (j - m)) →
        n ≤ Computability.prefixComplexity (Computability.prefixWord B n) + 3 * m + c := by
  obtain ⟨c_R, hc_R⟩ := Computability.isMartinLofRandom_iff_isPrefixComplexRandom.mp hR
  obtain ⟨c_sl, hc_sl⟩ := prefixComplexity_slice_le_add_prefixWord
  refine ⟨c_R + c_sl + Computability.prefixComplexityBoundConst, fun B m n hmn hB ↦ ?_⟩
  have h1 := hc_R (n - m)
  have h2 := hc_sl B m n hmn
  rw [seqSlice_eq_prefixWord_of_shifted hB] at h2
  have h3 := Computability.prefixComplexityBoundConst_spec (Computability.prefixWord B m)
  rw [Computability.length_prefixWord] at h3
  omega

/-- Unshifted random-slice lower bound: if `R : ℕ → Bool` is Martin-Löf random, then there exists
`c : ℕ` such that for any `B : ℕ → Bool` and `m ≤ n`, if `B j = R j` on `[m, n)`, then
`n ≤ K(B ↾ n) + 4 * m + c`. -/
theorem prefixComplexity_prefixWord_ge_of_random_slice {R : ℕ → Bool}
    (hR : Computability.IsMartinLofRandom R) :
    ∃ c : ℕ, ∀ (B : ℕ → Bool) (m n : ℕ), m ≤ n →
      (∀ j, m ≤ j → j < n → B j = R j) →
        n ≤ Computability.prefixComplexity (Computability.prefixWord B n) + 4 * m + c := by
  obtain ⟨c_R, hc_R⟩ := Computability.isMartinLofRandom_iff_isPrefixComplexRandom.mp hR
  obtain ⟨c_add, hc_add⟩ := prefixComplexity_prefixWord_le_add_slice
  obtain ⟨c_sl, hc_sl⟩ := prefixComplexity_slice_le_add_prefixWord
  refine ⟨c_R + c_add + c_sl + 2 * Computability.prefixComplexityBoundConst,
    fun B m n hmn hB ↦ ?_⟩
  have h1 := hc_R n
  have h2 := hc_add R m n hmn
  have h3 := hc_sl B m n hmn
  rw [seqSlice_eq_of_eqOn hB] at h3
  have h4 := Computability.prefixComplexityBoundConst_spec (Computability.prefixWord R m)
  have h5 := Computability.prefixComplexityBoundConst_spec (Computability.prefixWord B m)
  rw [Computability.length_prefixWord] at h4 h5
  omega

end SliceComplexity

end Papers.arxiv_2104_13511

end
