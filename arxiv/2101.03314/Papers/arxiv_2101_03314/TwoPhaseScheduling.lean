module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi Wei, Ming-Min Zhao, Min-Jian Zhao,
   Yunlong Cai, "Channel Estimation for IRS-aided Multiuser Communications with Reduced Error
   Propagation", arXiv:2101.03314 (v1), https://arxiv.org/abs/2101.03314. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_03314.MSEComparison
public import Papers.arxiv_2101_03314.TwoPhaseProtocol

import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Proposed 2PCE Strategy: Phase II ($M < N$) Scheduling and Training Overhead

Formalization of Sections III-B2 ($M < N$ regime: Phase II-A and Phase II-B pilot and IRS
reflection scheduling) and III-C (overall channel training overhead) of Yi Wei, Ming-Min Zhao,
Min-Jian Zhao, and Yunlong Cai, *"Channel Estimation for IRS-aided Multiuser Communications with
Reduced Error Propagation"* (`arXiv:2101.03314v1`).

## Main declarations

* `Papers.«arxiv-2101.03314».chiBList`, `Papers.«arxiv-2101.03314».chiBSet`,
  `Papers.«arxiv-2101.03314».chiASet`, `Papers.«arxiv-2101.03314».chiAList`: partition of
  $\mathrm{Fin}\,N$ into $\chi_u^{\mathrm{A}}$ and $\chi_u^{\mathrm{B}}$.
* `Papers.«arxiv-2101.03314».phaseIIABlockMatLiteral`,
  `Papers.«arxiv-2101.03314».phaseIIA_literal_eq40_rank_deficient`: literal matrix from the
  published index formula and rank-deficiency counterexample at $(M, N, K) = (2, 5, 2)$.
* `Papers.«arxiv-2101.03314».phaseIIAPilot`, `Papers.«arxiv-2101.03314».phaseIIAReflection`,
  `Papers.«arxiv-2101.03314».phaseIIABlockMat`,
  `Papers.«arxiv-2101.03314».phaseIIABlockMat_mulVec_injective`,
  `Papers.«arxiv-2101.03314».phaseIIAEstimator_noiseless`: repaired Phase II-A schedule over
  $(K - 1)\gamma$ slots and exact recovery of $\mathbf{h}_{d,u}$ and $\chi_u^{\mathrm{A}}$ entries.
* `Papers.«arxiv-2101.03314».natCeilDiv`, `Papers.«arxiv-2101.03314».phaseIIBSlots`,
  `Papers.«arxiv-2101.03314».phaseIIB_pair_partition`,
  `Papers.«arxiv-2101.03314».phaseIIB_bijection_chiB`,
  `Papers.«arxiv-2101.03314».phaseIIBEstimator_noiseless`: Phase II-B shared-slot schedule over
  $\lceil (K - 1)\delta / M \rceil$ slots and exact recovery of $\chi_u^{\mathrm{B}}$ entries.
* `Papers.«arxiv-2101.03314».vandermondeChannel`,
  `Papers.«arxiv-2101.03314».vandermondeChannel_inGeneralLinearPosition`,
  `Papers.«arxiv-2101.03314».exists_channel_phaseII_caseB_exact_recovery`: complex Vandermonde
  channel in General Linear Position witnessing full Phase II ($M < N$) exact recovery.
* `Papers.«arxiv-2101.03314».totalTrainingOverhead2P`,
  `Papers.«arxiv-2101.03314».totalTrainingOverhead3P`,
  `Papers.«arxiv-2101.03314».totalTrainingOverhead2P_eq_3P`,
  `Papers.«arxiv-2101.03314».totalTrainingOverhead2P_le_noCorr`,
  `Papers.«arxiv-2101.03314».overheadPhaseII_caseB_mul_ge_unknowns`: Section III-C overhead results.

## Source correspondence

* Section III-B2, index partition (`\eqref{eq55}`, lines 624–630 of `IRS_chaEst9_2.tex`,
  `arXiv:2101.03314v1`): `chiBList`, `chiBSet`, `chiASet`, `chiAList`, `chiASet_card`.
* Section III-B2, Phase II-A (`\eqref{eq40-1}`–`\eqref{eq32-1}`, lines 644–725):
  `phaseIIABlockMatLiteral`, `phaseIIA_literal_eq40_rank_deficient`, `phaseIIAPilot`,
  `phaseIIAReflection`, `phaseIIABlockMat`, `phaseIIAUserReceived_eq`,
  `phaseIIABlockMat_mulVec_injective`, `phaseIIAEstimator`, `phaseIIAEstimator_noiseless`.
* Section III-B2, Phase II-B (`\eqref{eq28-1}`–`\eqref{eq30}`, lines 727–765): `natCeilDiv`,
  `phaseIIBSlots`, `phaseIIBBlockSize`, `phaseIIBUser`, `phaseIIBElem`, `phaseIIBPilot`,
  `phaseIIBReflection`, `phaseIIB_pair_partition`, `phaseIIB_bijection_chiB`,
  `phaseIIBReceived_eq`, `phaseIIBEstimator`, `phaseIIBEstimator_noiseless`.
* Section III-C, overall training overhead (lines 812–825): `overheadPhaseI`,
  `overheadPhaseII_caseA`, `overheadPhaseII_caseB`, `totalTrainingOverhead2P`,
  `totalTrainingOverhead3P`, `totalTrainingOverhead2P_eq_3P`, `totalTrainingOverhead2P_le_noCorr`.

## Formalization notes

* In `arXiv:2101.03314v1` (`IRS_chaEst9_2.tex`, Section III-B2, `\eqref{eq40-1}`, line 659), the
  active block for $i \in [\xi_k + 1, \xi_k + \gamma - 1]$ uses $\lfloor (i - \xi_k)/\gamma
  \rfloor M$, which vanishes identically for $1 \le i - \xi_k \le \gamma - 1$, repeating the first
  $M$-element block across all $\gamma - 1$ slots. For $\gamma \ge 3$ (e.g., $(M, N, K) =
  (2, 5, 2)$), `phaseIIABlockMatLiteral` has identical first two row blocks and `rank < 6` for
  every $\mathbf{H}_1 \in \mathbb{C}^{2 \times 5}$ (`phaseIIA_literal_eq40_rank_deficient`).
  Replacing $\lfloor (i - \xi_k)/\gamma \rfloor$ by $t = i - \xi_k - 1 \in \{0, \dots, \gamma - 2\}$
  (`phaseIIAReflection`, `phaseIIABlockMat`) restores full column rank and exact recovery.
-/

@[expose] public section

open scoped Matrix ComplexOrder

namespace Papers.arxiv_2101_03314

/-! ### Index-Set Partition for Phase II-A and Phase II-B -/

section IndexPartition

private lemma eq_of_mod_eq_of_lt {a b n : ℕ} (hmod : a % n = b % n)
    (hlt1 : a < b + n) (hlt2 : b < a + n) : a = b := by
  wlog hab : a ≤ b
  · exact (this hmod.symm hlt2 hlt1 (Nat.le_of_not_ge hab)).symm
  rcases eq_or_lt_of_le (Nat.div_le_div_right hab) with hdiv_eq | hdiv_lt
  · calc a = a / n * n + a % n := (Nat.div_add_mod' a n).symm
      _ = b / n * n + b % n := by rw [hdiv_eq, hmod]
      _ = b := Nat.div_add_mod' b n
  · have hstep : (a / n + 1) * n ≤ b / n * n := Nat.mul_le_mul_right n hdiv_lt
    have ha : a = a / n * n + a % n := (Nat.div_add_mod' a n).symm
    have hb : b = b / n * n + b % n := (Nat.div_add_mod' b n).symm
    have hmul : (a / n + 1) * n = a / n * n + n := by ring
    omega

/-- Ordered enumeration of the $\delta$ IRS reflecting-element indices $\chi_u^{\mathrm{B}}$
assigned to non-typical user `u` in Phase II-B. -/
def chiBList {N : ℕ} (hN : 1 ≤ N) (M : ℕ) (u : ℕ) : Fin (deltaParam M N) → Fin N :=
  fun j ↦ ⟨(u * deltaParam M N + j.1) % N, Nat.mod_lt _ hN⟩

/-- Unfolding lemma for `chiBList`. -/
theorem chiBList_def {N : ℕ} (hN : 1 ≤ N) (M : ℕ) (u : ℕ) :
    chiBList hN M u = fun j ↦ ⟨(u * deltaParam M N + j.1) % N, Nat.mod_lt _ hN⟩ := rfl

/-- Entrywise evaluation of `chiBList`. -/
@[simp, grind =]
theorem chiBList_apply {N : ℕ} (hN : 1 ≤ N) (M : ℕ) (u : ℕ) (j : Fin (deltaParam M N)) :
    chiBList hN M u j = ⟨(u * deltaParam M N + j.1) % N, Nat.mod_lt _ hN⟩ := rfl

/-- When $1 \le M < N$, the $\delta$ indices in `chiBList` for user `u` are pairwise distinct. -/
theorem chiBList_injective {M N : ℕ} (hM : 1 ≤ M) (hMN : M < N) (u : ℕ) :
    Function.Injective (chiBList (Nat.le_trans hM hMN.le) M u) := by
  intro j₁ j₂ h
  have hval : (u * deltaParam M N + j₁.1) % N = (u * deltaParam M N + j₂.1) % N :=
    congrArg Fin.val h
  have hδ : deltaParam M N < N := lt_trans (deltaParam_lt hM N) hMN
  exact Fin.ext (by have := eq_of_mod_eq_of_lt hval (by omega) (by omega); omega)

/-- Index set $\chi_u^{\mathrm{B}} \subseteq \mathrm{Fin}\,N$ of scaling-vector entries estimated
for non-typical user `u` in Phase II-B. -/
def chiBSet {N : ℕ} (hN : 1 ≤ N) (M : ℕ) (u : ℕ) : Finset (Fin N) :=
  Finset.univ.image (chiBList hN M u)

/-- Unfolding lemma for `chiBSet`. -/
theorem chiBSet_def {N : ℕ} (hN : 1 ≤ N) (M : ℕ) (u : ℕ) :
    chiBSet hN M u = Finset.univ.image (chiBList hN M u) := rfl

/-- Membership characterization for `chiBSet`. -/
@[simp, grind =]
theorem mem_chiBSet_iff {N : ℕ} (hN : 1 ≤ N) (M : ℕ) (u : ℕ) (n : Fin N) :
    n ∈ chiBSet hN M u ↔ ∃ j : Fin (deltaParam M N), chiBList hN M u j = n := by
  simp [chiBSet_def]

/-- Cardinality $|\chi_u^{\mathrm{B}}| = \delta$ for $1 \le M < N$. -/
theorem chiBSet_card {M N : ℕ} (hM : 1 ≤ M) (hMN : M < N) (u : ℕ) :
    (chiBSet (Nat.le_trans hM hMN.le) M u).card = deltaParam M N := by
  rw [chiBSet_def, Finset.card_image_of_injective _ (chiBList_injective hM hMN u),
    Finset.card_fin]

/-- Complementary index set $\chi_u^{\mathrm{A}} = \mathrm{Fin}\,N \setminus \chi_u^{\mathrm{B}}$
of scaling-vector entries estimated for non-typical user `u` in Phase II-A. -/
def chiASet {N : ℕ} (hN : 1 ≤ N) (M : ℕ) (u : ℕ) : Finset (Fin N) :=
  Finset.univ \ chiBSet hN M u

/-- Unfolding lemma for `chiASet`. -/
theorem chiASet_def {N : ℕ} (hN : 1 ≤ N) (M : ℕ) (u : ℕ) :
    chiASet hN M u = Finset.univ \ chiBSet hN M u := rfl

/-- Membership characterization for `chiASet`. -/
@[simp, grind =]
theorem mem_chiASet_iff {N : ℕ} (hN : 1 ≤ N) (M : ℕ) (u : ℕ) (n : Fin N) :
    n ∈ chiASet hN M u ↔ n ∉ chiBSet hN M u := by
  simp [chiASet_def]

/-- $\chi_u^{\mathrm{A}}$ and $\chi_u^{\mathrm{B}}$ are disjoint. -/
theorem disjoint_chiASet_chiBSet {N : ℕ} (hN : 1 ≤ N) (M : ℕ) (u : ℕ) :
    Disjoint (chiASet hN M u) (chiBSet hN M u) := Finset.sdiff_disjoint

/-- $\chi_u^{\mathrm{A}}$ and $\chi_u^{\mathrm{B}}$ partition $\mathrm{Fin}\,N$. -/
theorem chiASet_union_chiBSet {N : ℕ} (hN : 1 ≤ N) (M : ℕ) (u : ℕ) :
    chiASet hN M u ∪ chiBSet hN M u = Finset.univ :=
  Finset.sdiff_union_of_subset (Finset.subset_univ _)

/-- Cardinality $|\chi_u^{\mathrm{A}}| = (\gamma - 1)M$ for $1 \le M < N$. -/
theorem chiASet_card {M N : ℕ} (hM : 1 ≤ M) (hMN : M < N) (u : ℕ) :
    (chiASet (Nat.le_trans hM hMN.le) M u).card = (gammaParam M N - 1) * M := by
  have hunion :=
    Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (chiBSet (Nat.le_trans hM hMN.le) M u))
  rw [← chiASet_def, chiBSet_card hM hMN u, Finset.card_univ, Fintype.card_fin] at hunion
  have hdiv := gammaParam_mul_add_delta hM N; omega

/-- Strictly increasing enumeration `Fin ((γ - 1)M) ↪ Fin N` of $\chi_u^{\mathrm{A}}$. -/
def chiAList {M N : ℕ} (hM : 1 ≤ M) (hMN : M < N) (u : ℕ) :
    Fin ((gammaParam M N - 1) * M) ↪ Fin N :=
  ((chiASet (Nat.le_trans hM hMN.le) M u).orderIsoOfFin
    (chiASet_card hM hMN u)).toOrderEmbedding.toEmbedding.trans (Function.Embedding.subtype _)

/-- Unfolding lemma for `chiAList`. -/
theorem chiAList_def {M N : ℕ} (hM : 1 ≤ M) (hMN : M < N) (u : ℕ) :
    chiAList hM hMN u =
      ((chiASet (Nat.le_trans hM hMN.le) M u).orderIsoOfFin
        (chiASet_card hM hMN u)).toOrderEmbedding.toEmbedding.trans
        (Function.Embedding.subtype _) := rfl

/-- `chiAList` is injective. -/
theorem chiAList_injective {M N : ℕ} (hM : 1 ≤ M) (hMN : M < N) (u : ℕ) :
    Function.Injective (chiAList hM hMN u) := (chiAList hM hMN u).injective

/-- Every value of `chiAList` lies in `chiASet`. -/
theorem chiAList_mem_chiASet {M N : ℕ} (hM : 1 ≤ M) (hMN : M < N) (u : ℕ)
    (idx : Fin ((gammaParam M N - 1) * M)) :
    chiAList hM hMN u idx ∈ chiASet (Nat.le_trans hM hMN.le) M u :=
  ((chiASet (Nat.le_trans hM hMN.le) M u).orderIsoOfFin (chiASet_card hM hMN u) idx).2

/-- Inverse lookup in `Fin ((γ - 1)M)` for an element of `chiASet`. -/
def chiAIndex {M N : ℕ} (hM : 1 ≤ M) (hMN : M < N) (u : ℕ) {n : Fin N}
    (hn : n ∈ chiASet (Nat.le_trans hM hMN.le) M u) : Fin ((gammaParam M N - 1) * M) :=
  ((chiASet (Nat.le_trans hM hMN.le) M u).orderIsoOfFin (chiASet_card hM hMN u)).symm ⟨n, hn⟩

/-- Left-inverse property `chiAList (chiAIndex hn) = n`. -/
@[simp]
theorem chiAList_chiAIndex {M N : ℕ} (hM : 1 ≤ M) (hMN : M < N) (u : ℕ) {n : Fin N}
    (hn : n ∈ chiASet (Nat.le_trans hM hMN.le) M u) :
    chiAList hM hMN u (chiAIndex hM hMN u hn) = n :=
  congrArg Subtype.val
    (((chiASet (Nat.le_trans hM hMN.le) M u).orderIsoOfFin
      (chiASet_card hM hMN u)).apply_symm_apply ⟨n, hn⟩)

/-- The image of `chiAList` is `chiASet`. -/
theorem image_chiAList_univ {M N : ℕ} (hM : 1 ≤ M) (hMN : M < N) (u : ℕ) :
    Finset.univ.image (chiAList hM hMN u) = chiASet (Nat.le_trans hM hMN.le) M u := by
  ext n; simp only [Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨idx, h⟩ ↦ h ▸ chiAList_mem_chiASet hM hMN u idx,
    fun hn ↦ ⟨chiAIndex hM hMN u hn, chiAList_chiAIndex hM hMN u hn⟩⟩

end IndexPartition

/-! ### Phase II-A: Literal Schedule Counterexample and Repaired Schedule -/

noncomputable section PhaseIIA

private lemma phaseIIMatrix_mulVec_eq {K M N : ℕ} {τ₂ : Type*}
    (H1 : Matrix (Fin M) (Fin N) ℂ) (a : Fin (K - 1) → τ₂ → ℂ)
    (θ : τ₂ → Fin N → ℂ) (μ : Fin (K - 1) → Fin N → ℂ)
    (hd : Fin (K - 1) → Fin M → ℂ) :
    phaseIIMatrix H1 a θ *ᵥ phaseIIUnknownVec μ hd =
      (Matrix.of fun (tm : τ₂ × Fin M)
          (j : (Fin (K - 1) × Fin N) ⊕ (Fin (K - 1) × Fin M)) ↦
        match j with
        | Sum.inl un => a un.1 tm.1 * (H1 * Matrix.diagonal (θ tm.1)) tm.2 un.2
        | Sum.inr um => a um.1 tm.1 * (1 : Matrix (Fin M) (Fin M) ℂ) tm.2 um.2) *ᵥ
        Sum.elim (Function.uncurry μ) (Function.uncurry hd) :=
  rfl

private lemma phaseIIMatrix_mulVec_apply {K M N : ℕ} {τ₂ : Type*}
    (H1 : Matrix (Fin M) (Fin N) ℂ) (a : Fin (K - 1) → τ₂ → ℂ)
    (θ : τ₂ → Fin N → ℂ) (μ : Fin (K - 1) → Fin N → ℂ)
    (hd : Fin (K - 1) → Fin M → ℂ) (t : τ₂) (m : Fin M) :
    (phaseIIMatrix H1 a θ *ᵥ phaseIIUnknownVec μ hd) (t, m) =
      (∑ u : Fin (K - 1), a u t * ∑ n : Fin N, H1 m n * θ t n * μ u n) +
        ∑ u : Fin (K - 1), a u t * hd u m := by
  rw [phaseIIMatrix_mulVec_eq, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
    Fintype.sum_prod_type, Fintype.sum_prod_type]
  congr 1
  · refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp only [Matrix.of_apply, Sum.elim_inl, Function.uncurry_apply_pair, Matrix.mul_diagonal]
    ring
  · refine Finset.sum_congr rfl fun u _ ↦ ?_
    dsimp only [Matrix.of_apply, Sum.elim_inr, Function.uncurry_apply_pair]
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum]
    exact congrArg (a u t * ·) (congrFun (Matrix.one_mulVec (hd u)) m)

/-- Literal active element set $\mathcal{E}_i$ using $\lfloor (t + 1) / \gamma \rfloor M + r$ for
local time slot `t : Fin (gammaParam M N)`. -/
def phaseIIALiteralSet {M N : ℕ} (hM : 1 ≤ M) (hMN : M < N) (u : ℕ)
    (t : Fin (gammaParam M N)) : Finset (Fin N) :=
  (Finset.univ : Finset (Fin M)).image fun r ↦
    if h : ((t.1 + 1) / gammaParam M N) * M + r.1 < (gammaParam M N - 1) * M then
      chiAList hM hMN u ⟨((t.1 + 1) / gammaParam M N) * M + r.1, h⟩
    else
      chiAList hM hMN u ⟨0, Nat.mul_pos (by have := two_le_gammaParam hM hMN; omega) hM⟩

/-- Literal IRS reflection pattern from the published Phase II-A formula at local slot `t`. -/
def phaseIIAReflectionLiteral {M N : ℕ} (hM : 1 ≤ M) (hMN : M < N) (u : ℕ)
    (t : Fin (gammaParam M N)) (n : Fin N) : ℂ :=
  if t.1 + 1 < gammaParam M N then
    if n ∈ phaseIIALiteralSet hM hMN u t then 1 else 0
  else
    if n ∈ chiASet (Nat.le_trans hM hMN.le) M u then -1 else 0

/-- Literal block matrix $\mathbf{V}_k^{\mathrm{II}}$ built from `phaseIIAReflectionLiteral`. -/
def phaseIIABlockMatLiteral {M N : ℕ} (H1 : Matrix (Fin M) (Fin N) ℂ)
    (hM : 1 ≤ M := by omega) (hMN : M < N := by omega) (u : ℕ := 0) :
    Matrix (Fin (gammaParam M N) × Fin M) (Fin ((gammaParam M N - 1) * M) ⊕ Fin M) ℂ :=
  Matrix.of fun (tm : Fin (gammaParam M N) × Fin M)
      (j : Fin ((gammaParam M N - 1) * M) ⊕ Fin M) ↦
    match j with
    | Sum.inl idx =>
      H1 tm.2 (chiAList hM hMN u idx) *
        phaseIIAReflectionLiteral hM hMN u tm.1 (chiAList hM hMN u idx)
    | Sum.inr m' => (1 : Matrix (Fin M) (Fin M) ℂ) tm.2 m'

/-- Counterexample showing rank deficiency of the literal Phase II-A block matrix: at
$(M, N, K) = (2, 5, 2)$ ($\gamma = 3, \delta = 1$), block rows `0` and `1` are identical, so
`mulVec` is not injective and `rank < 6` for every `2 × 5` complex channel matrix `H1`. -/
theorem phaseIIA_literal_eq40_rank_deficient (H1 : Matrix (Fin 2) (Fin 5) ℂ) :
    ¬ Function.Injective (phaseIIABlockMatLiteral H1).mulVec ∧
      (phaseIIABlockMatLiteral H1).rank < 6 := by
  let V := phaseIIABlockMatLiteral H1
  have hg : gammaParam 2 5 = 3 := gammaParam_def 2 5
  have hrow : ∀ j, V (⟨0, by omega⟩, (0 : Fin 2)) j = V (⟨1, by omega⟩, (0 : Fin 2)) j := by
    intro j
    cases j with
    | inl idx =>
      let t₀ : Fin (gammaParam 2 5) := ⟨0, by rw [hg]; omega⟩
      let t₁ : Fin (gammaParam 2 5) := ⟨1, by rw [hg]; omega⟩
      have hlt0 : t₀.1 + 1 < gammaParam 2 5 := by dsimp [t₀]; omega
      have hlt1 : t₁.1 + 1 < gammaParam 2 5 := by dsimp [t₁]; omega
      have hset : phaseIIALiteralSet (by omega) (by omega) 0 t₀ =
          phaseIIALiteralSet (by omega) (by omega) 0 t₁ := by
        refine Finset.image_congr fun r _ ↦ ?_
        simp [Nat.div_eq_of_lt hlt0, Nat.div_eq_of_lt hlt1]
      change H1 0 (chiAList (by omega) (by omega) 0 idx) *
          phaseIIAReflectionLiteral (by omega) (by omega) 0 t₀ _ =
        H1 0 (chiAList (by omega) (by omega) 0 idx) *
          phaseIIAReflectionLiteral (by omega) (by omega) 0 t₁ _
      simp only [phaseIIAReflectionLiteral, hlt0, hlt1, ↓reduceIte]
      rw [hset]
    | inr m' => simp [V, phaseIIABlockMatLiteral]
  have hnot_inj : ¬ Function.Injective V.mulVec := by
    intro hinj
    let e : Fin ((gammaParam 2 5 - 1) * 2) ⊕ Fin 2 ≃ Fin (gammaParam 2 5) × Fin 2 :=
      Fintype.equivOfCardEq (by simp [hg])
    let W : Matrix (Fin (gammaParam 2 5) × Fin 2) (Fin (gammaParam 2 5) × Fin 2) ℂ :=
      V.submatrix id e.symm
    have hW_mul : ∀ z, W *ᵥ z = V *ᵥ (z ∘ e) := fun z ↦ by
      ext bm
      simp only [W, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq, Function.comp_apply]
      simpa using (Equiv.sum_comp e (fun i ↦ V bm (e.symm i) * z i)).symm
    have hW_unit : IsUnit W := Matrix.mulVec_injective_iff_isUnit.mp fun z₁ z₂ hz ↦ by
      rw [hW_mul, hW_mul] at hz
      ext bm; simpa using congrFun (hinj hz) (e.symm bm)
    let y : Fin (gammaParam 2 5) × Fin 2 → ℂ := fun bm ↦ if bm = (⟨0, by omega⟩, 0) then 1 else 0
    have hy : V *ᵥ ((W⁻¹ *ᵥ y) ∘ e) = y := by
      rw [← hW_mul, Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det W).mp hW_unit),
        Matrix.one_mulVec]
    have h01 : (V *ᵥ ((W⁻¹ *ᵥ y) ∘ e)) (⟨0, by omega⟩, 0) =
        (V *ᵥ ((W⁻¹ *ᵥ y) ∘ e)) (⟨1, by omega⟩, 0) := by
      simp only [Matrix.mulVec, dotProduct]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [hrow j]
    rw [hy] at h01
    simp [y] at h01
  refine ⟨hnot_inj, ?_⟩
  change V.rank < 6
  have hne : V.rank ≠ Fintype.card (Fin ((gammaParam 2 5 - 1) * 2) ⊕ Fin 2) :=
    mt (Matrix.rank_eq_card_iff_mulVec_injective V).mp hnot_inj
  have hle : V.rank ≤ Fintype.card (Fin ((gammaParam 2 5 - 1) * 2) ⊕ Fin 2) :=
    V.rank_le_card_width
  have hcard : Fintype.card (Fin ((gammaParam 2 5 - 1) * 2) ⊕ Fin 2) = 6 := by simp [hg]
  omega

/-- Repaired $M$-element active block $\mathcal{E}_{u,t} \subseteq \chi_u^{\mathrm{A}}$ for
user `u` at slot offset `t : Fin (gammaParam M N - 1)`. -/
def phaseIIABlockSet {M N : ℕ} (hM : 1 ≤ M) (hMN : M < N) (u : ℕ)
    (t : Fin (gammaParam M N - 1)) : Finset (Fin N) :=
  (Finset.univ : Finset (Fin M)).image fun r ↦
    chiAList hM hMN u ⟨t.1 * M + r.1, by
      calc t.1 * M + r.1 < t.1 * M + M := Nat.add_lt_add_left r.2 _
        _ = (t.1 + 1) * M := by ring
        _ ≤ (gammaParam M N - 1) * M := Nat.mul_le_mul_right M t.2⟩

/-- Every repaired Phase II-A active block `phaseIIABlockSet` is contained in `chiASet`. -/
theorem phaseIIABlockSet_subset_chiASet {M N : ℕ} (hM : 1 ≤ M) (hMN : M < N) (u : ℕ)
    (t : Fin (gammaParam M N - 1)) :
    phaseIIABlockSet hM hMN u t ⊆ chiASet (Nat.le_trans hM hMN.le) M u := by
  intro n hn; rcases Finset.mem_image.mp hn with ⟨r, _, rfl⟩; exact chiAList_mem_chiASet hM hMN u _

/-- Membership of `chiAList hM hMN u idx` in `phaseIIABlockSet hM hMN u t` characterizes the
$t$-th contiguous block of $M$ indices. -/
theorem chiAList_mem_phaseIIABlockSet_iff {M N : ℕ} (hM : 1 ≤ M) (hMN : M < N) (u : ℕ)
    (t : Fin (gammaParam M N - 1)) (idx : Fin ((gammaParam M N - 1) * M)) :
    chiAList hM hMN u idx ∈ phaseIIABlockSet hM hMN u t ↔
      t.1 * M ≤ idx.1 ∧ idx.1 < (t.1 + 1) * M := by
  simp only [phaseIIABlockSet, Finset.mem_image, Finset.mem_univ, true_and]
  have hmul : (t.1 + 1) * M = t.1 * M + M := by ring
  constructor
  · rintro ⟨r, hr⟩
    have hval : t.1 * M + r.1 = idx.1 := congrArg Fin.val (chiAList_injective hM hMN u hr)
    have hrM := r.2; omega
  · rintro ⟨hle, hlt⟩
    refine ⟨⟨idx.1 - t.1 * M, by omega⟩, ?_⟩
    congr 1; apply Fin.ext; dsimp only; omega

/-- Phase II-A user pilot schedule over $(K - 1)\gamma$ time slots: only user `u` transmits `1`. -/
def phaseIIAPilot (K M N : ℕ) (u' : Fin (K - 1))
    (ut : Fin (K - 1) × Fin (gammaParam M N)) : ℂ :=
  if u' = ut.1 then 1 else 0

/-- Unfolding lemma for `phaseIIAPilot`. -/
theorem phaseIIAPilot_def (K M N : ℕ) (u' : Fin (K - 1))
    (ut : Fin (K - 1) × Fin (gammaParam M N)) :
    phaseIIAPilot K M N u' ut = if u' = ut.1 then 1 else 0 := rfl

/-- Every Phase II-A user pilot symbol satisfies `IsValidPilotSymbol`. -/
theorem isValidPilotSymbol_phaseIIAPilot (K M N : ℕ) (u' : Fin (K - 1))
    (ut : Fin (K - 1) × Fin (gammaParam M N)) :
    IsValidPilotSymbol (phaseIIAPilot K M N u' ut) := by
  dsimp only [phaseIIAPilot]; split_ifs
  · exact isValidPilotSymbol_one
  · exact isValidPilotSymbol_zero

/-- Repaired Phase II-A IRS reflection pattern over $(K - 1)\gamma$ time slots. -/
def phaseIIAReflection {K M N : ℕ} (hM : 1 ≤ M) (hMN : M < N)
    (ut : Fin (K - 1) × Fin (gammaParam M N)) (n : Fin N) : ℂ :=
  if ht : ut.2.1 < gammaParam M N - 1 then
    if n ∈ phaseIIABlockSet hM hMN ut.1.1 ⟨ut.2.1, ht⟩ then 1 else 0
  else
    if n ∈ chiASet (Nat.le_trans hM hMN.le) M ut.1.1 then -1 else 0

/-- Unfolding lemma for `phaseIIAReflection`. -/
theorem phaseIIAReflection_def {K M N : ℕ} (hM : 1 ≤ M) (hMN : M < N)
    (ut : Fin (K - 1) × Fin (gammaParam M N)) (n : Fin N) :
    phaseIIAReflection hM hMN ut n =
      if ht : ut.2.1 < gammaParam M N - 1 then
        if n ∈ phaseIIABlockSet hM hMN ut.1.1 ⟨ut.2.1, ht⟩ then 1 else 0
      else
        if n ∈ chiASet (Nat.le_trans hM hMN.le) M ut.1.1 then -1 else 0 := rfl

/-- Every Phase II-A reflection coefficient satisfies `IsValidReflectionCoeff`. -/
theorem isValidReflectionCoeff_phaseIIAReflection {K M N : ℕ} (hM : 1 ≤ M) (hMN : M < N)
    (ut : Fin (K - 1) × Fin (gammaParam M N)) (n : Fin N) :
    IsValidReflectionCoeff (phaseIIAReflection hM hMN ut n) := by
  dsimp only [phaseIIAReflection]; split_ifs
  · exact isValidReflectionCoeff_of_norm_eq_one norm_one
  · exact isValidReflectionCoeff_zero
  · exact isValidReflectionCoeff_of_norm_eq_one (by simp)
  · exact isValidReflectionCoeff_zero

/-- In Phase II-A slot `(u, t)`, every reflecting element in $\chi_u^{\mathrm{B}}$ is `0`. -/
theorem phaseIIAReflection_eq_zero_of_mem_chiBSet {K M N : ℕ} (hM : 1 ≤ M) (hMN : M < N)
    (ut : Fin (K - 1) × Fin (gammaParam M N)) {n : Fin N}
    (hn : n ∈ chiBSet (Nat.le_trans hM hMN.le) M ut.1.1) :
    phaseIIAReflection hM hMN ut n = 0 := by
  have hnotA : n ∉ chiASet (Nat.le_trans hM hMN.le) M ut.1.1 :=
    (mem_chiASet_iff (Nat.le_trans hM hMN.le) M ut.1.1 n).not.mpr (not_not.mpr hn)
  by_cases ht : ut.2.1 < gammaParam M N - 1
  · simp only [phaseIIAReflection, ht, ↓reduceDIte]
    split_ifs with hmem
    · exact absurd (phaseIIABlockSet_subset_chiASet hM hMN ut.1.1 ⟨ut.2.1, ht⟩ hmem) hnotA
    · rfl
  · simp only [phaseIIAReflection, ht, ↓reduceDIte, hnotA, ↓reduceIte]

/-- Evaluation of `phaseIIAReflection` along `chiAList`. -/
theorem phaseIIAReflection_chiAList {K M N : ℕ} (hM : 1 ≤ M) (hMN : M < N)
    (u : Fin (K - 1)) (t : Fin (gammaParam M N)) (idx : Fin ((gammaParam M N - 1) * M)) :
    phaseIIAReflection hM hMN (u, t) (chiAList hM hMN u.1 idx) =
      if t.1 < gammaParam M N - 1 then
        if t.1 * M ≤ idx.1 ∧ idx.1 < (t.1 + 1) * M then 1 else 0
      else -1 := by
  dsimp only [phaseIIAReflection]
  by_cases ht : t.1 < gammaParam M N - 1
  · simp only [ht, ↓reduceDIte, ↓reduceIte,
      chiAList_mem_phaseIIABlockSet_iff hM hMN u.1 ⟨t.1, ht⟩ idx]
  · simp only [ht, ↓reduceDIte, ↓reduceIte, chiAList_mem_chiASet hM hMN u.1 idx]

/-- Column-selected IRS-BS subchannel matrix $\mathbf{H}_1^u \in
\mathbb{C}^{M \times (\gamma - 1)M}$ associated with $\chi_u^{\mathrm{A}}$. -/
def phaseIIASubchannel {M N : ℕ} (hM : 1 ≤ M) (hMN : M < N) (u : ℕ)
    (H1 : Matrix (Fin M) (Fin N) ℂ) : Matrix (Fin M) (Fin ((gammaParam M N - 1) * M)) ℂ :=
  H1.submatrix id (chiAList hM hMN u)

/-- Unfolding lemma for `phaseIIASubchannel`. -/
theorem phaseIIASubchannel_def {M N : ℕ} (hM : 1 ≤ M) (hMN : M < N) (u : ℕ)
    (H1 : Matrix (Fin M) (Fin N) ℂ) :
    phaseIIASubchannel hM hMN u H1 = H1.submatrix id (chiAList hM hMN u) := rfl

/-- Entrywise evaluation of `phaseIIASubchannel`. -/
@[simp, grind =]
theorem phaseIIASubchannel_apply {M N : ℕ} (hM : 1 ≤ M) (hMN : M < N) (u : ℕ)
    (H1 : Matrix (Fin M) (Fin N) ℂ) (m : Fin M) (idx : Fin ((gammaParam M N - 1) * M)) :
    phaseIIASubchannel hM hMN u H1 m idx = H1 m (chiAList hM hMN u idx) := rfl

/-- $t$-th $M \times M$ column-block of $\mathbf{H}_1^u$ for `t : Fin (gammaParam M N - 1)`. -/
def phaseIIASubchannelBlock {M N : ℕ}
    (H1k : Matrix (Fin M) (Fin ((gammaParam M N - 1) * M)) ℂ)
    (t : Fin (gammaParam M N - 1)) : Matrix (Fin M) (Fin M) ℂ :=
  Matrix.of fun m r ↦ H1k m ⟨t.1 * M + r.1, by
    calc t.1 * M + r.1 < t.1 * M + M := Nat.add_lt_add_left r.2 _
      _ = (t.1 + 1) * M := by ring
      _ ≤ (gammaParam M N - 1) * M := Nat.mul_le_mul_right M t.2⟩

/-- Repaired Phase II-A block system matrix $\mathbf{V}_u^{\mathrm{II}} \in
\mathbb{C}^{\gamma M \times \gamma M}$. -/
def phaseIIABlockMat {M N : ℕ}
    (H1k : Matrix (Fin M) (Fin ((gammaParam M N - 1) * M)) ℂ) :
    Matrix (Fin (gammaParam M N) × Fin M) (Fin ((gammaParam M N - 1) * M) ⊕ Fin M) ℂ :=
  Matrix.of fun (tm : Fin (gammaParam M N) × Fin M)
      (j : Fin ((gammaParam M N - 1) * M) ⊕ Fin M) ↦
    match j with
    | Sum.inl idx =>
      if tm.1.1 < gammaParam M N - 1 then
        if tm.1.1 * M ≤ idx.1 ∧ idx.1 < (tm.1.1 + 1) * M then H1k tm.2 idx else 0
      else -H1k tm.2 idx
    | Sum.inr m' => (1 : Matrix (Fin M) (Fin M) ℂ) tm.2 m'

private def blockIndexEquiv (B : ℕ) {M : ℕ} (hM : 1 ≤ M) : Fin B × Fin M ≃ Fin (B * M) where
  toFun tr := ⟨tr.1.1 * M + tr.2.1, by
    calc tr.1.1 * M + tr.2.1 < tr.1.1 * M + M := Nat.add_lt_add_left tr.2.2 _
      _ = (tr.1.1 + 1) * M := by ring
      _ ≤ B * M := Nat.mul_le_mul_right M tr.1.2⟩
  invFun idx := (⟨idx.1 / M, (Nat.div_lt_iff_lt_mul hM).mpr idx.2⟩,
    ⟨idx.1 % M, Nat.mod_lt _ hM⟩)
  left_inv tr := by
    ext
    · dsimp only
      rw [Nat.add_comm, Nat.add_mul_div_right tr.2.1 tr.1.1 hM, Nat.div_eq_of_lt tr.2.2, zero_add]
    · dsimp only
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt tr.2.2]
  right_inv idx := by ext; dsimp only; exact Nat.div_add_mod' idx.1 M

private lemma blockIndexEquiv_val (B : ℕ) {M : ℕ} (hM : 1 ≤ M) (t : Fin B) (r : Fin M) :
    (blockIndexEquiv B hM (t, r)).1 = t.1 * M + r.1 :=
  rfl

/-- When each $M \times M$ column-block of `H1k` has injective `mulVec`, the Phase II-A block
system matrix `phaseIIABlockMat H1k` has injective `mulVec` (full column rank $\gamma M$). -/
theorem phaseIIABlockMat_mulVec_injective {M N : ℕ} (hM : 1 ≤ M)
    {H1k : Matrix (Fin M) (Fin ((gammaParam M N - 1) * M)) ℂ}
    (hblocks : ∀ t : Fin (gammaParam M N - 1),
      Function.Injective (phaseIIASubchannelBlock H1k t).mulVec) :
    Function.Injective (phaseIIABlockMat H1k).mulVec := by
  change Function.Injective (phaseIIABlockMat H1k).mulVecLin
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro x hx
  have hx' : phaseIIABlockMat H1k *ᵥ x = 0 := by
    simpa [Matrix.mulVecLin_apply] using LinearMap.mem_ker.mp hx
  let e := blockIndexEquiv (gammaParam M N - 1) hM
  let xL : Fin ((gammaParam M N - 1) * M) → ℂ := fun idx ↦ x (Sum.inl idx)
  let xR : Fin M → ℂ := fun m ↦ x (Sum.inr m)
  let xBlock : Fin (gammaParam M N - 1) → Fin M → ℂ := fun t r ↦ xL (e (t, r))
  have hright_id : ∀ m : Fin M,
      (∑ m' : Fin M, (1 : Matrix (Fin M) (Fin M) ℂ) m m' * xR m') = xR m :=
    fun m ↦ congrFun (Matrix.one_mulVec xR) m
  have hblock_eq : ∀ t : Fin (gammaParam M N - 1),
      phaseIIASubchannelBlock H1k t *ᵥ xBlock t + xR = 0 := by
    intro t; ext m
    have ht_lt : t.1 < gammaParam M N := lt_of_lt_of_le t.2 (Nat.sub_le _ _)
    have hm := congrFun hx' (⟨t.1, ht_lt⟩, m)
    rw [Pi.zero_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type] at hm
    have hsum_inl :
        (∑ idx : Fin ((gammaParam M N - 1) * M),
            phaseIIABlockMat H1k (⟨t.1, ht_lt⟩, m) (Sum.inl idx) * x (Sum.inl idx)) =
          (phaseIIASubchannelBlock H1k t *ᵥ xBlock t) m := by
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Finset.sum_eq_single t]
      · simp only [phaseIIABlockMat, Matrix.of_apply, t.2, ↓reduceIte, Matrix.mulVec, dotProduct]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        have hcond : t.1 * M ≤ (e (t, r)).1 ∧ (e (t, r)).1 < (t.1 + 1) * M := by
          dsimp only [e]; rw [blockIndexEquiv_val]
          have hrM := r.2
          have hmul : (t.1 + 1) * M = t.1 * M + M := by ring
          omega
        by_cases h : t.1 * M ≤ (e (t, r)).1 ∧ (e (t, r)).1 < (t.1 + 1) * M
        · simp only [h]; rfl
        · exact absurd hcond h
      · intro t' _ ht'
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        simp only [phaseIIABlockMat, Matrix.of_apply, t.2, ↓reduceIte]
        have hnot : ¬ (t.1 * M ≤ (e (t', r)).1 ∧ (e (t', r)).1 < (t.1 + 1) * M) := by
          dsimp only [e]; rw [blockIndexEquiv_val]
          have hrM := r.2
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne ht') with hlt | hgt
          · have hle : (t'.1 + 1) * M ≤ t.1 * M := Nat.mul_le_mul_right M hlt
            have hmul : (t'.1 + 1) * M = t'.1 * M + M := by ring
            omega
          · have hle : (t.1 + 1) * M ≤ t'.1 * M := Nat.mul_le_mul_right M hgt; omega
        by_cases h : t.1 * M ≤ (e (t', r)).1 ∧ (e (t', r)).1 < (t.1 + 1) * M
        · exact absurd h hnot
        · simp [h]
      · intro ht; exact absurd (Finset.mem_univ t) ht
    have hsum_inr :
        (∑ m' : Fin M,
            phaseIIABlockMat H1k (⟨t.1, ht_lt⟩, m) (Sum.inr m') * x (Sum.inr m')) = xR m := by
      simpa [phaseIIABlockMat, xR] using hright_id m
    rw [hsum_inl, hsum_inr] at hm; exact hm
  have hg : 1 ≤ gammaParam M N := one_le_gammaParam hM N
  have hlast_lt : gammaParam M N - 1 < gammaParam M N := Nat.sub_lt hg Nat.zero_lt_one
  have hxR_zero : xR = 0 := by
    ext m
    have hm := congrFun hx' (⟨gammaParam M N - 1, hlast_lt⟩, m)
    rw [Pi.zero_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type] at hm
    have hsum_inl :
        (∑ idx : Fin ((gammaParam M N - 1) * M),
            phaseIIABlockMat H1k (⟨gammaParam M N - 1, hlast_lt⟩, m) (Sum.inl idx) *
              x (Sum.inl idx)) =
          ((gammaParam M N - 1 : ℕ) : ℂ) * xR m := by
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
      have hterm : ∀ t : Fin (gammaParam M N - 1),
          (∑ r : Fin M,
            phaseIIABlockMat H1k (⟨gammaParam M N - 1, hlast_lt⟩, m) (Sum.inl (e (t, r))) *
              x (Sum.inl (e (t, r)))) = xR m := by
        intro t
        have hneg :
            (∑ r : Fin M,
              phaseIIABlockMat H1k (⟨gammaParam M N - 1, hlast_lt⟩, m) (Sum.inl (e (t, r))) *
                x (Sum.inl (e (t, r)))) =
              -((phaseIIASubchannelBlock H1k t *ᵥ xBlock t) m) := by
          simp only [phaseIIABlockMat, Matrix.of_apply, lt_irrefl, ↓reduceIte, neg_mul,
            Finset.sum_neg_distrib, Matrix.mulVec, dotProduct]
          rfl
        rw [hneg]
        have hbt := congrFun (hblock_eq t) m
        rw [Pi.add_apply, Pi.zero_apply] at hbt
        linear_combination -hbt
      simp_rw [hterm]; simp
    have hsum_inr :
        (∑ m' : Fin M,
            phaseIIABlockMat H1k (⟨gammaParam M N - 1, hlast_lt⟩, m) (Sum.inr m') *
              x (Sum.inr m')) = xR m := by
      simpa [phaseIIABlockMat, xR] using hright_id m
    rw [hsum_inl, hsum_inr] at hm
    have hcoef : ((gammaParam M N - 1 : ℕ) : ℂ) + 1 = (gammaParam M N : ℂ) := by
      have hcast : ((gammaParam M N - 1 : ℕ) : ℂ) = (gammaParam M N : ℂ) - 1 := by
        rw [Nat.cast_sub hg]; norm_num
      rw [hcast]; ring
    have hmul : (gammaParam M N : ℂ) * xR m = 0 := by linear_combination hm - hcoef * xR m
    exact (mul_eq_zero.mp hmul).resolve_left (Nat.cast_ne_zero.mpr (by omega))
  ext j
  cases j with
  | inl idx =>
    obtain ⟨⟨t, r⟩, rfl⟩ := e.surjective idx
    have ht0 : phaseIIASubchannelBlock H1k t *ᵥ xBlock t = phaseIIASubchannelBlock H1k t *ᵥ 0 := by
      rw [Matrix.mulVec_zero]; simpa [hxR_zero] using hblock_eq t
    exact congrFun (hblocks t ht0) r
  | inr m => exact congrFun hxR_zero m

private lemma submatrix_mulVec_injective_of_inGeneralLinearPosition {M N r : ℕ}
    {H1 : Matrix (Fin M) (Fin N) ℂ} (hglp : H1.InGeneralLinearPosition)
    (hr : r ≤ M) {f : Fin r → Fin N} (hf : Function.Injective f) :
    Function.Injective (H1.submatrix id f).mulVec := by
  have hsub : (H1.submatrix id f).InGeneralLinearPosition :=
    Matrix.inGeneralLinearPosition_submatrix hglp hf
  have hrank : (H1.submatrix id f).rank = r := by
    rw [Matrix.rank_eq_min_of_inGeneralLinearPosition hsub]; simp [min_eq_right hr]
  exact (Matrix.rank_eq_card_iff_mulVec_injective (H1.submatrix id f)).mp (by simpa using hrank)

private lemma pinv_mulVec_of_mulVec_injective {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix m n ℂ} (hinj : Function.Injective A.mulVec) (x : n → ℂ) :
    A.pinv *ᵥ (A *ᵥ x) = x := by
  classical
  have hpinv : A.pinv * A = 1 := by
    rw [Matrix.pinv_eq_of_mulVec_injective hinj, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp
        ((Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective A).mpr hinj))]
  rw [Matrix.mulVec_mulVec, hpinv, Matrix.one_mulVec]

private lemma phaseIIASubchannelBlock_mulVec_injective_of_glp {M N : ℕ} (hM : 1 ≤ M) (hMN : M < N)
    (u : ℕ) {H1 : Matrix (Fin M) (Fin N) ℂ} (hglp : H1.InGeneralLinearPosition)
    (t : Fin (gammaParam M N - 1)) :
    Function.Injective (phaseIIASubchannelBlock (phaseIIASubchannel hM hMN u H1) t).mulVec := by
  let f : Fin M → Fin N :=
    fun r ↦ chiAList hM hMN u (blockIndexEquiv (gammaParam M N - 1) hM (t, r))
  have hf : Function.Injective f := fun r₁ r₂ h ↦
    congrArg Prod.snd
      ((blockIndexEquiv (gammaParam M N - 1) hM).injective (chiAList_injective hM hMN u h))
  have hsub_eq :
      phaseIIASubchannelBlock (phaseIIASubchannel hM hMN u H1) t = H1.submatrix id f := rfl
  rw [hsub_eq]
  exact submatrix_mulVec_injective_of_inGeneralLinearPosition hglp le_rfl hf

/-- When `H1.InGeneralLinearPosition` and $1 \le M < N$, `phaseIIABlockMat` for
`phaseIIASubchannel` has injective `mulVec`. -/
theorem phaseIIABlockMat_mulVec_injective_of_glp {M N : ℕ} (hM : 1 ≤ M) (hMN : M < N)
    (u : ℕ) {H1 : Matrix (Fin M) (Fin N) ℂ} (hglp : H1.InGeneralLinearPosition) :
    Function.Injective (phaseIIABlockMat (phaseIIASubchannel hM hMN u H1)).mulVec :=
  phaseIIABlockMat_mulVec_injective hM
    (phaseIIASubchannelBlock_mulVec_injective_of_glp hM hMN u hglp)

/-- Stacked Phase II-A received signal vector $\mathbf{y}_u^{\mathrm{II}} \in
\mathbb{C}^{\gamma M}$ for non-typical user `u : Fin (K - 1)`. -/
def phaseIIAUserReceived {K M N : ℕ} (hK : 1 ≤ K) (hM : 1 ≤ M) (hMN : M < N)
    (h_d : Fin K → Fin M → ℂ) (H : Fin K → Matrix (Fin M) (Fin N) ℂ) (p : ℝ)
    (n_IIA : (Fin (K - 1) × Fin (gammaParam M N)) → Fin M → ℂ)
    (u : Fin (K - 1)) : (Fin (gammaParam M N) × Fin M) → ℂ :=
  fun tm ↦ phaseIIReceivedVec hK h_d H p (phaseIIAPilot K M N)
    (phaseIIAReflection hM hMN) n_IIA ((u, tm.1), tm.2)

/-- Phase II-A received signal identity:
$\mathbf{y}_u^{\mathrm{II}} = \sqrt{p}\,\mathbf{V}_u^{\mathrm{II}}
[\mu_{u,\chi_u^{\mathrm{A}}(1)}, \dots, \mu_{u,\chi_u^{\mathrm{A}}((\gamma-1)M)},
\mathbf{h}_{d,u}^T]^T + \mathbf{n}_u^{\mathrm{II-A}}$. -/
theorem phaseIIAUserReceived_eq {K M N : ℕ} (hK : 1 ≤ K) (hM : 1 ≤ M) (hMN : M < N)
    (h_d : Fin K → Fin M → ℂ) (H : Fin K → Matrix (Fin M) (Fin N) ℂ)
    (μ : Fin (K - 1) → Fin N → ℂ)
    (h_scaled : ∀ u' : Fin (K - 1),
      IsScaledReflectedChannel (H ⟨0, hK⟩) (H ⟨u'.1 + 1, by omega⟩) (μ u'))
    (p : ℝ) (n_IIA : (Fin (K - 1) × Fin (gammaParam M N)) → Fin M → ℂ)
    (u : Fin (K - 1)) :
    phaseIIAUserReceived hK hM hMN h_d H p n_IIA u =
      (Real.sqrt p : ℂ) •
          (phaseIIABlockMat (phaseIIASubchannel hM hMN u.1 (H ⟨0, hK⟩)) *ᵥ
            Sum.elim (fun idx ↦ μ u (chiAList hM hMN u.1 idx))
              (fun m ↦ h_d ⟨u.1 + 1, by omega⟩ m)) +
        fun tm ↦ n_IIA (u, tm.1) tm.2 := by
  ext ⟨t, m⟩
  have hrec := congrFun (phaseIIReceivedVec_eq hK h_d H μ h_scaled p
    (phaseIIAPilot K M N) (phaseIIAReflection hM hMN) n_IIA) ((u, t), m)
  rw [phaseIIAUserReceived, hrec]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.uncurry_apply_pair]
  congr 2
  rw [phaseIIMatrix_mulVec_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  congr 1
  · rw [Finset.sum_eq_single u]
    · simp only [phaseIIAPilot_def, ↓reduceIte, one_mul]
      rw [← chiASet_union_chiBSet (Nat.le_trans hM hMN.le) M u.1,
        Finset.sum_union (disjoint_chiASet_chiBSet (Nat.le_trans hM hMN.le) M u.1)]
      have hzeroB :
          (∑ n ∈ chiBSet (Nat.le_trans hM hMN.le) M u.1,
            H ⟨0, hK⟩ m n * phaseIIAReflection hM hMN (u, t) n * μ u n) = 0 :=
        Finset.sum_eq_zero fun n hn ↦ by
          rw [phaseIIAReflection_eq_zero_of_mem_chiBSet hM hMN (u, t) hn]; ring
      rw [hzeroB, add_zero, ← image_chiAList_univ hM hMN u.1,
        Finset.sum_image (fun a _ b _ h ↦ chiAList_injective hM hMN u.1 h)]
      refine Finset.sum_congr rfl fun idx _ ↦ ?_
      rw [phaseIIAReflection_chiAList hM hMN u t idx]
      dsimp only [phaseIIABlockMat, phaseIIASubchannel]
      simp only [Matrix.of_apply, Matrix.submatrix_apply, id_eq, Sum.elim_inl]
      split_ifs <;> ring
    · intro u' _ hu'; simp [phaseIIAPilot_def, hu']
    · intro hu; exact absurd (Finset.mem_univ u) hu
  · rw [Finset.sum_eq_single u]
    · simp only [phaseIIAPilot_def, ↓reduceIte, one_mul]
      exact (congrFun (Matrix.one_mulVec fun m' ↦ h_d ⟨u.1 + 1, by omega⟩ m') m).symm
    · intro u' _ hu'; simp [phaseIIAPilot_def, hu']
    · intro hu; exact absurd (Finset.mem_univ u) hu

/-- Phase II-A least-squares estimator for user `u`. -/
def phaseIIAEstimator {M N : ℕ} (hM : 1 ≤ M) (hMN : M < N) (p : ℝ)
    (H1_hat : Matrix (Fin M) (Fin N) ℂ) (u : ℕ)
    (y_II_u : (Fin (gammaParam M N) × Fin M) → ℂ) :
    (Fin ((gammaParam M N - 1) * M) ⊕ Fin M) → ℂ :=
  ((Real.sqrt p : ℂ)⁻¹) •
    ((phaseIIABlockMat (phaseIIASubchannel hM hMN u H1_hat)).pinv *ᵥ y_II_u)

/-- Estimated scaling factor $\hat{\mu}_{u, n}$ from Phase II-A for $n \in \chi_u^{\mathrm{A}}$
(and `0` outside $\chi_u^{\mathrm{A}}$). -/
def phaseIIAScalingEst {M N : ℕ} (hM : 1 ≤ M) (hMN : M < N) (p : ℝ)
    (H1_hat : Matrix (Fin M) (Fin N) ℂ) (u : ℕ)
    (y_II_u : (Fin (gammaParam M N) × Fin M) → ℂ) (n : Fin N) : ℂ :=
  if hn : n ∈ chiASet (Nat.le_trans hM hMN.le) M u then
    phaseIIAEstimator hM hMN p H1_hat u y_II_u (Sum.inl (chiAIndex hM hMN u hn))
  else 0

/-- In the noiseless case (`n_IIA = 0`), `phaseIIAEstimator` recovers both
$\{\mu_{u,n} \mid n \in \chi_u^{\mathrm{A}}\}$ and $\mathbf{h}_{d,u}$ exactly whenever every
$M \times M$ column-block of $\mathbf{H}_1^u$ has injective `mulVec`. -/
theorem phaseIIAEstimator_noiseless {K M N : ℕ} (hK : 1 ≤ K) (hM : 1 ≤ M) (hMN : M < N)
    {p : ℝ} (hp : 0 < p) (h_d : Fin K → Fin M → ℂ)
    (H : Fin K → Matrix (Fin M) (Fin N) ℂ) (μ : Fin (K - 1) → Fin N → ℂ)
    (h_scaled : ∀ u' : Fin (K - 1),
      IsScaledReflectedChannel (H ⟨0, hK⟩) (H ⟨u'.1 + 1, by omega⟩) (μ u'))
    (u : Fin (K - 1))
    (hblocks : ∀ t : Fin (gammaParam M N - 1),
      Function.Injective
        (phaseIIASubchannelBlock (phaseIIASubchannel hM hMN u.1 (H ⟨0, hK⟩)) t).mulVec) :
    let y_u := phaseIIAUserReceived hK hM hMN h_d H p 0 u
    (∀ n ∈ chiASet (Nat.le_trans hM hMN.le) M u.1,
      phaseIIAScalingEst hM hMN p (H ⟨0, hK⟩) u.1 y_u n = μ u n) ∧
    (∀ m : Fin M,
      phaseIIAEstimator hM hMN p (H ⟨0, hK⟩) u.1 y_u (Sum.inr m) =
        h_d ⟨u.1 + 1, by omega⟩ m) := by
  dsimp only
  have hp_ne : (Real.sqrt p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hp).ne'
  have hinj := phaseIIABlockMat_mulVec_injective hM hblocks
  have hest : phaseIIAEstimator hM hMN p (H ⟨0, hK⟩) u.1
      (phaseIIAUserReceived hK hM hMN h_d H p 0 u) =
      Sum.elim (fun idx ↦ μ u (chiAList hM hMN u.1 idx)) (fun m ↦ h_d ⟨u.1 + 1, by omega⟩ m) := by
    rw [phaseIIAEstimator, phaseIIAUserReceived_eq hK hM hMN h_d H μ h_scaled p 0 u]
    change ((Real.sqrt p : ℂ)⁻¹) • ((phaseIIABlockMat _).pinv *ᵥ
      ((Real.sqrt p : ℂ) • (phaseIIABlockMat _ *ᵥ _) + 0)) = _
    rw [add_zero, Matrix.mulVec_smul, pinv_mulVec_of_mulVec_injective hinj, smul_smul,
      inv_mul_cancel₀ hp_ne, one_smul]
  exact ⟨fun n hn ↦ by
      simp only [phaseIIAScalingEst, hn, ↓reduceDIte, hest, Sum.elim_inl, chiAList_chiAIndex],
    fun m ↦ by simp [hest]⟩

end PhaseIIA

/-! ### Phase II-B: Shared-Slot Scheduling and Recovery for $1 \le M < N$ ($M \nmid N$) -/

section PhaseIIB

/-- Integer ceiling division $\lceil a / b \rceil = \lfloor (a + b - 1) / b \rfloor$. -/
def natCeilDiv (a b : ℕ) : ℕ := (a + b - 1) / b

/-- Unfolding lemma for `natCeilDiv`. -/
theorem natCeilDiv_def (a b : ℕ) : natCeilDiv a b = (a + b - 1) / b := rfl

/-- `natCeilDiv 0 b = 0` for `1 ≤ b`. -/
@[simp]
theorem natCeilDiv_zero_left {b : ℕ} (hb : 1 ≤ b) : natCeilDiv 0 b = 0 := by
  unfold natCeilDiv; exact Nat.div_eq_of_lt (by omega)

/-- Ceiling-division upper bound `a ≤ natCeilDiv a b * b` for `1 ≤ b`. -/
theorem mul_natCeilDiv_ge (a : ℕ) {b : ℕ} (hb : 1 ≤ b) : a ≤ natCeilDiv a b * b := by
  unfold natCeilDiv
  have hmod := Nat.div_add_mod' (a + b - 1) b
  have hlt : (a + b - 1) % b < b := Nat.mod_lt _ hb
  omega

/-- Strict inequality characterization `s < natCeilDiv a b ↔ s * b < a` for `1 ≤ b`. -/
theorem natCeilDiv_lt_iff {a b : ℕ} (hb : 1 ≤ b) (s : ℕ) : s < natCeilDiv a b ↔ s * b < a := by
  unfold natCeilDiv
  rw [Nat.lt_div_iff_mul_lt hb]
  have hmul : (s + 1) * b = s * b + b := by ring
  omega

/-- `natCeilDiv a b ≤ a` for `1 ≤ b`. -/
theorem natCeilDiv_le_self (a : ℕ) {b : ℕ} (hb : 1 ≤ b) : natCeilDiv a b ≤ a := by
  rcases a with _ | a
  · simp [natCeilDiv_zero_left hb]
  · rcases b with _ | b
    · omega
    · unfold natCeilDiv
      have hle : a + 1 + (b + 1) - 1 ≤ (a + 1) * (b + 1) := by
        have hmul : (a + 1) * (b + 1) = a * b + a + b + 1 := by ring
        omega
      exact le_trans (Nat.div_le_div_right hle) (by rw [Nat.mul_div_cancel _ (by omega)])

/-- Shifting the numerator by a multiple of the denominator:
`natCeilDiv (q * b + a) b = q + natCeilDiv a b` for `1 ≤ b`. -/
theorem natCeilDiv_mul_add (q a : ℕ) {b : ℕ} (hb : 1 ≤ b) :
    natCeilDiv (q * b + a) b = q + natCeilDiv a b := by
  unfold natCeilDiv
  have heq : q * b + a + b - 1 = (a + b - 1) + q * b := by omega
  rw [heq, Nat.add_mul_div_right _ _ hb, Nat.add_comm]

/-- Exact division under `natCeilDiv`: `natCeilDiv (q * b) b = q` for `1 ≤ b`. -/
theorem natCeilDiv_mul_right (q : ℕ) {b : ℕ} (hb : 1 ≤ b) : natCeilDiv (q * b) b = q := by
  simpa [natCeilDiv_zero_left hb] using natCeilDiv_mul_add q 0 hb

/-- Number of Phase II-B time slots $\lceil (K - 1)\delta / M \rceil$. -/
def phaseIIBSlots (K M N : ℕ) : ℕ := natCeilDiv ((K - 1) * deltaParam M N) M

/-- Unfolding lemma for `phaseIIBSlots`. -/
theorem phaseIIBSlots_def (K M N : ℕ) :
    phaseIIBSlots K M N = natCeilDiv ((K - 1) * deltaParam M N) M := rfl

/-- Number of active scaling-factor pairs $M_s = \min(M, (K - 1)\delta - sM)$ estimated in
Phase II-B time slot `s`. -/
def phaseIIBBlockSize (K M N : ℕ) (s : Fin (phaseIIBSlots K M N)) : ℕ :=
  min M ((K - 1) * deltaParam M N - s.1 * M)

/-- Unfolding lemma for `phaseIIBBlockSize`. -/
theorem phaseIIBBlockSize_def (K M N : ℕ) (s : Fin (phaseIIBSlots K M N)) :
    phaseIIBBlockSize K M N s = min M ((K - 1) * deltaParam M N - s.1 * M) := rfl

/-- `phaseIIBBlockSize K M N s ≤ M`. -/
theorem phaseIIBBlockSize_le_left (K M N : ℕ) (s : Fin (phaseIIBSlots K M N)) :
    phaseIIBBlockSize K M N s ≤ M := min_le_left _ _

/-- `phaseIIBBlockSize K M N s ≤ (K - 1) * deltaParam M N - s.1 * M`. -/
theorem phaseIIBBlockSize_le_right (K M N : ℕ) (s : Fin (phaseIIBSlots K M N)) :
    phaseIIBBlockSize K M N s ≤ (K - 1) * deltaParam M N - s.1 * M := min_le_right _ _

private lemma one_le_deltaParam_of_slot {K M N : ℕ} (hM : 1 ≤ M)
    (s : Fin (phaseIIBSlots K M N)) : 1 ≤ deltaParam M N := by
  have hs := (natCeilDiv_lt_iff hM s.1).mp s.2
  exact Nat.pos_of_ne_zero fun hd0 ↦ by rw [hd0, mul_zero] at hs; omega

/-- Non-typical user index $u(s, r) = \lfloor (sM + r) / \delta \rfloor \in \mathrm{Fin}(K - 1)$
scheduled at offset `r` in Phase II-B slot `s`. -/
def phaseIIBUser {K M N : ℕ} (hM : 1 ≤ M)
    (s : Fin (phaseIIBSlots K M N)) (r : Fin (phaseIIBBlockSize K M N s)) : Fin (K - 1) :=
  ⟨(s.1 * M + r.1) / deltaParam M N, by
    rw [Nat.div_lt_iff_lt_mul (one_le_deltaParam_of_slot hM s)]
    have := lt_of_lt_of_le r.2 (phaseIIBBlockSize_le_right K M N s)
    have := (natCeilDiv_lt_iff hM s.1).mp s.2; omega⟩

/-- Active non-typical user set $\mathcal{R}_s$ in Phase II-B slot `s`. -/
def phaseIIBUserSet {K M N : ℕ} (hM : 1 ≤ M)
    (s : Fin (phaseIIBSlots K M N)) : Finset (Fin (K - 1)) :=
  Finset.univ.image (phaseIIBUser hM s)

/-- Reflecting-element index $n(s, r) = (sM + r) \bmod N \in \mathrm{Fin}\,N$ scheduled at offset
`r` in Phase II-B slot `s`. -/
def phaseIIBElem {K M N : ℕ} (hN : 1 ≤ N)
    (s : Fin (phaseIIBSlots K M N)) (r : Fin (phaseIIBBlockSize K M N s)) : Fin N :=
  ⟨(s.1 * M + r.1) % N, Nat.mod_lt _ hN⟩

/-- Active IRS reflecting-element set $\mathcal{W}_s \subseteq \mathrm{Fin}\,N$ in Phase II-B
slot `s`. -/
def phaseIIBElemSet {K M N : ℕ} (hN : 1 ≤ N)
    (s : Fin (phaseIIBSlots K M N)) : Finset (Fin N) :=
  Finset.univ.image (phaseIIBElem hN s)

/-- For $1 \le M < N$, the $M_s$ reflecting elements scheduled in Phase II-B slot `s` are
pairwise distinct. -/
theorem phaseIIBElem_injective {K M N : ℕ} (hM : 1 ≤ M) (hMN : M < N)
    (s : Fin (phaseIIBSlots K M N)) :
    Function.Injective (phaseIIBElem (Nat.le_trans hM hMN.le) s) := by
  intro r₁ r₂ h
  have hval : (s.1 * M + r₁.1) % N = (s.1 * M + r₂.1) % N := congrArg Fin.val h
  have hr₁ : r₁.1 < N :=
    lt_of_lt_of_le r₁.2 (le_trans (phaseIIBBlockSize_le_left K M N s) hMN.le)
  have hr₂ : r₂.1 < N :=
    lt_of_lt_of_le r₂.2 (le_trans (phaseIIBBlockSize_le_left K M N s) hMN.le)
  exact Fin.ext (by have := eq_of_mod_eq_of_lt hval (by omega) (by omega); omega)

/-- Phase II-B user pilot symbol $a_{u, s}$ (`1` for $u \in \mathcal{R}_s$, `0` otherwise). -/
def phaseIIBPilot {K M N : ℕ} (hM : 1 ≤ M)
    (u : Fin (K - 1)) (s : Fin (phaseIIBSlots K M N)) : ℂ :=
  if u ∈ phaseIIBUserSet hM s then 1 else 0

/-- Every Phase II-B user pilot symbol satisfies `IsValidPilotSymbol`. -/
theorem isValidPilotSymbol_phaseIIBPilot {K M N : ℕ} (hM : 1 ≤ M)
    (u : Fin (K - 1)) (s : Fin (phaseIIBSlots K M N)) :
    IsValidPilotSymbol (phaseIIBPilot hM u s) := by
  dsimp only [phaseIIBPilot]; split_ifs
  · exact isValidPilotSymbol_one
  · exact isValidPilotSymbol_zero

/-- Phase II-B IRS reflection coefficient $\theta_{n, s}$ (`1` for $n \in \mathcal{W}_s$, `0`
otherwise). -/
def phaseIIBReflection {K M N : ℕ} (hN : 1 ≤ N)
    (s : Fin (phaseIIBSlots K M N)) (n : Fin N) : ℂ :=
  if n ∈ phaseIIBElemSet hN s then 1 else 0

/-- Every Phase II-B reflection coefficient satisfies `IsValidReflectionCoeff`. -/
theorem isValidReflectionCoeff_phaseIIBReflection {K M N : ℕ} (hN : 1 ≤ N)
    (s : Fin (phaseIIBSlots K M N)) (n : Fin N) :
    IsValidReflectionCoeff (phaseIIBReflection hN s n) := by
  dsimp only [phaseIIBReflection]; split_ifs
  · exact isValidReflectionCoeff_of_norm_eq_one norm_one
  · exact isValidReflectionCoeff_zero

/-- Every scheduled pair `(phaseIIBUser s r, phaseIIBElem s r)` lies in the Phase II-B index set
`chiBSet` of that user. -/
theorem phaseIIBElem_mem_chiBSet {K M N : ℕ} (hM : 1 ≤ M) (hMN : M < N)
    (s : Fin (phaseIIBSlots K M N)) (r : Fin (phaseIIBBlockSize K M N s)) :
    phaseIIBElem (Nat.le_trans hM hMN.le) s r ∈
      chiBSet (Nat.le_trans hM hMN.le) M (phaseIIBUser hM s r).1 := by
  have hδ : 1 ≤ deltaParam M N := one_le_deltaParam_of_slot hM s
  let j : Fin (deltaParam M N) := ⟨(s.1 * M + r.1) % deltaParam M N, Nat.mod_lt _ hδ⟩
  refine (mem_chiBSet_iff (Nat.le_trans hM hMN.le) M (phaseIIBUser hM s r).1 _).mpr ⟨j, ?_⟩
  ext; dsimp only [chiBList, phaseIIBUser, phaseIIBElem, j]; rw [Nat.div_add_mod']

/-- **Phase II-B interference-elimination partition**: every active pair $(u, n) \in
\mathcal{R}_s \times \mathcal{W}_s$ in slot `s` either has $n \in \chi_u^{\mathrm{A}}$ (already
estimated in Phase II-A) or equals `(phaseIIBUser s r, phaseIIBElem s r)` for a unique
$r \in \mathrm{Fin}(M_s)$, using $N = (\gamma - 1)M + \delta \ge M + \delta > M_s + \delta - 2$. -/
theorem phaseIIB_pair_partition {K M N : ℕ} (hM : 1 ≤ M) (hMN : M < N)
    (s : Fin (phaseIIBSlots K M N)) {u : Fin (K - 1)} {n : Fin N}
    (hu : u ∈ phaseIIBUserSet hM s)
    (hn : n ∈ phaseIIBElemSet (Nat.le_trans hM hMN.le) s) :
    n ∈ chiASet (Nat.le_trans hM hMN.le) M u.1 ∨
      ∃! r : Fin (phaseIIBBlockSize K M N s),
        phaseIIBUser hM s r = u ∧ phaseIIBElem (Nat.le_trans hM hMN.le) s r = n := by
  by_cases hnA : n ∈ chiASet (Nat.le_trans hM hMN.le) M u.1
  · exact Or.inl hnA
  · right
    have hnB : n ∈ chiBSet (Nat.le_trans hM hMN.le) M u.1 := by
      have huniv : n ∈ chiASet (Nat.le_trans hM hMN.le) M u.1 ∪
          chiBSet (Nat.le_trans hM hMN.le) M u.1 := by
        rw [chiASet_union_chiBSet]; exact Finset.mem_univ n
      exact (Finset.mem_union.mp huniv).resolve_left hnA
    rcases Finset.mem_image.mp hu with ⟨r₁, _, rfl⟩
    rcases Finset.mem_image.mp hn with ⟨r₂, _, rfl⟩
    rcases (mem_chiBSet_iff (Nat.le_trans hM hMN.le) M
      (phaseIIBUser hM s r₁).1 _).mp hnB with ⟨j, hj⟩
    have hδ_pos := one_le_deltaParam_of_slot hM s
    have hγ_ge := two_le_gammaParam hM hMN
    have hγ_div := gammaParam_mul_add_delta hM N
    have hMs_le := phaseIIBBlockSize_le_left K M N s
    have hN_ge : M + deltaParam M N ≤ N := by
      have hmul : 1 * M ≤ (gammaParam M N - 1) * M := Nat.mul_le_mul_right M (by omega)
      omega
    have hmod : (s.1 * M + r₂.1) % N =
        ((phaseIIBUser hM s r₁).1 * deltaParam M N + j.1) % N := (congrArg Fin.val hj).symm
    have hdiv_r1 := Nat.div_add_mod' (s.1 * M + r₁.1) (deltaParam M N)
    have hmod_r1 := Nat.mod_lt (s.1 * M + r₁.1) hδ_pos
    have hr₁_lt := r₁.2; have hr₂_lt := r₂.2; have hj_lt := j.2
    have heq : s.1 * M + r₂.1 = (phaseIIBUser hM s r₁).1 * deltaParam M N + j.1 := by
      dsimp only [phaseIIBUser] at hdiv_r1 ⊢
      exact eq_of_mod_eq_of_lt hmod (by omega) (by omega)
    have hu_eq : phaseIIBUser hM s r₂ = phaseIIBUser hM s r₁ := by
      ext; change (s.1 * M + r₂.1) / deltaParam M N = (phaseIIBUser hM s r₁).1
      rw [heq, Nat.add_comm, Nat.add_mul_div_right j.1 _ hδ_pos, Nat.div_eq_of_lt j.2, zero_add]
    exact ⟨r₂, ⟨hu_eq, rfl⟩, fun r' ⟨_, hr'_elem⟩ ↦ phaseIIBElem_injective hM hMN s hr'_elem⟩

/-- Explicit bijection between all Phase II-B slot-offset pairs `(s, r)` and the disjoint union
$\bigsqcup_{u} (\{u\} \times \chi_u^{\mathrm{B}})$ of remaining scaling-factor pairs. -/
noncomputable def phaseIIBBijection {K M N : ℕ} (hM : 1 ≤ M) (hMN : M < N) :
    (s : Fin (phaseIIBSlots K M N)) × Fin (phaseIIBBlockSize K M N s) ≃
      { un : Fin (K - 1) × Fin N // un.2 ∈ chiBSet (Nat.le_trans hM hMN.le) M un.1.1 } where
  toFun sr :=
    ⟨(phaseIIBUser hM sr.1 sr.2, phaseIIBElem (Nat.le_trans hM hMN.le) sr.1 sr.2),
      phaseIIBElem_mem_chiBSet hM hMN sr.1 sr.2⟩
  invFun un :=
    let j : Fin (deltaParam M N) :=
      Classical.choose ((mem_chiBSet_iff (Nat.le_trans hM hMN.le) M un.1.1.1 un.1.2).mp un.2)
    let q : ℕ := un.1.1.1 * deltaParam M N + j.1
    have hq_lt : q < (K - 1) * deltaParam M N := by
      have hu : un.1.1.1 + 1 ≤ K - 1 := un.1.1.2
      calc un.1.1.1 * deltaParam M N + j.1
          < un.1.1.1 * deltaParam M N + deltaParam M N := Nat.add_lt_add_left j.2 _
        _ = (un.1.1.1 + 1) * deltaParam M N := by ring
        _ ≤ (K - 1) * deltaParam M N := Nat.mul_le_mul_right _ hu
    let s : Fin (phaseIIBSlots K M N) :=
      ⟨q / M, (natCeilDiv_lt_iff hM (q / M)).mpr
        (lt_of_le_of_lt (Nat.div_mul_le_self q M) hq_lt)⟩
    let r : Fin (phaseIIBBlockSize K M N s) :=
      ⟨q % M, by
        unfold phaseIIBBlockSize
        refine lt_min (Nat.mod_lt q hM) ?_
        have hdm := Nat.div_add_mod' q M; dsimp only [s]; omega⟩
    ⟨s, r⟩
  left_inv sr := by
    rcases sr with ⟨s, r⟩
    have hδ : 1 ≤ deltaParam M N := one_le_deltaParam_of_slot hM s
    have hmem := (mem_chiBSet_iff (Nat.le_trans hM hMN.le) M (phaseIIBUser hM s r).1
      (phaseIIBElem (Nat.le_trans hM hMN.le) s r)).mp
      (phaseIIBElem_mem_chiBSet hM hMN s r)
    let j := Classical.choose hmem
    have hch : j = ⟨(s.1 * M + r.1) % deltaParam M N, Nat.mod_lt _ hδ⟩ := by
      apply chiBList_injective hM hMN (phaseIIBUser hM s r).1
      rw [Classical.choose_spec hmem]
      ext; dsimp only [chiBList, phaseIIBUser, phaseIIBElem]; rw [Nat.div_add_mod']
    have hq : (phaseIIBUser hM s r).1 * deltaParam M N + j.1 = s.1 * M + r.1 := by
      rw [hch]; dsimp only [phaseIIBUser]; exact Nat.div_add_mod' (s.1 * M + r.1) (deltaParam M N)
    have hrM : r.1 < M := lt_of_lt_of_le r.2 (phaseIIBBlockSize_le_left K M N s)
    suffices ∀ (s' : Fin (phaseIIBSlots K M N)) (r' : Fin (phaseIIBBlockSize K M N s')),
        s' = s → r'.1 = r.1 →
        (⟨s', r'⟩ : (s : Fin (phaseIIBSlots K M N)) × Fin (phaseIIBBlockSize K M N s)) = ⟨s, r⟩ by
      refine this _ _ ?_ ?_
      · ext; change ((phaseIIBUser hM s r).1 * deltaParam M N + j.1) / M = s.1
        rw [hq, Nat.add_comm, Nat.add_mul_div_right r.1 s.1 hM, Nat.div_eq_of_lt hrM, zero_add]
      · change ((phaseIIBUser hM s r).1 * deltaParam M N + j.1) % M = r.1
        rw [hq, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrM]
    rintro s' r' rfl hr; exact Sigma.ext rfl (heq_of_eq (Fin.ext hr))
  right_inv un := by
    rcases un with ⟨⟨u, n⟩, hn⟩
    let j := Classical.choose ((mem_chiBSet_iff (Nat.le_trans hM hMN.le) M u.1 n).mp hn)
    have hδ : 1 ≤ deltaParam M N := Nat.one_le_of_lt j.2
    have hj_spec : chiBList (Nat.le_trans hM hMN.le) M u.1 j = n :=
      Classical.choose_spec ((mem_chiBSet_iff (Nat.le_trans hM hMN.le) M u.1 n).mp hn)
    have hdm := Nat.div_add_mod' (u.1 * deltaParam M N + j.1) M
    ext
    · dsimp only [phaseIIBUser, j]
      rw [hdm, Nat.add_comm, Nat.add_mul_div_right j.1 u.1 hδ, Nat.div_eq_of_lt j.2, zero_add]
    · dsimp only [phaseIIBElem, j]; rw [hdm]; exact congrArg Fin.val hj_spec

/-- The Phase II-B schedule map `(s, r) ↦ (phaseIIBUser s r, phaseIIBElem s r)` is a bijection
onto `{(u, n) | n ∈ chiBSet M N u}`. -/
theorem phaseIIB_bijection_chiB {K M N : ℕ} (hM : 1 ≤ M) (hMN : M < N) :
    Function.Bijective
      (fun sr : (s : Fin (phaseIIBSlots K M N)) × Fin (phaseIIBBlockSize K M N s) ↦
        (⟨(phaseIIBUser hM sr.1 sr.2,
            phaseIIBElem (Nat.le_trans hM hMN.le) sr.1 sr.2),
          phaseIIBElem_mem_chiBSet hM hMN sr.1 sr.2⟩ :
          { un : Fin (K - 1) × Fin N //
            un.2 ∈ chiBSet (Nat.le_trans hM hMN.le) M un.1.1 })) :=
  (phaseIIBBijection hM hMN).bijective

noncomputable section PhaseIIBEst

/-- Received signal vector $\mathbf{y}^{(s)} \in \mathbb{C}^M$ in Phase II-B time slot `s`. -/
def phaseIIBReceived {K M N : ℕ} (hK : 1 ≤ K) (hM : 1 ≤ M) (hMN : M < N)
    (h_d : Fin K → Fin M → ℂ)
    (H : Fin K → Matrix (Fin M) (Fin N) ℂ) (p : ℝ)
    (n_IIB : Fin (phaseIIBSlots K M N) → Fin M → ℂ)
    (s : Fin (phaseIIBSlots K M N)) : Fin M → ℂ :=
  fun m ↦ phaseIIReceivedVec hK h_d H p (phaseIIBPilot hM)
    (phaseIIBReflection (Nat.le_trans hM hMN.le)) n_IIB (s, m)

/-- Phase II-B received signal identity:
$\mathbf{y}^{(s)} = \sqrt{p}\sum_{u \in \mathcal{R}_s} \mathbf{h}_{d,u} +
\sqrt{p}\sum_{u \in \mathcal{R}_s} \sum_{n \in \mathcal{W}_s} \mu_{u,n} \mathbf{h}_{1,n} +
\mathbf{n}^{(s)}$. -/
theorem phaseIIBReceived_eq {K M N : ℕ} (hK : 1 ≤ K) (hM : 1 ≤ M) (hMN : M < N)
    (h_d : Fin K → Fin M → ℂ)
    (H : Fin K → Matrix (Fin M) (Fin N) ℂ) (μ : Fin (K - 1) → Fin N → ℂ)
    (h_scaled : ∀ u : Fin (K - 1),
      IsScaledReflectedChannel (H ⟨0, hK⟩) (H ⟨u.1 + 1, by omega⟩) (μ u))
    (p : ℝ) (n_IIB : Fin (phaseIIBSlots K M N) → Fin M → ℂ)
    (s : Fin (phaseIIBSlots K M N)) :
    phaseIIBReceived hK hM hMN h_d H p n_IIB s =
      (Real.sqrt p : ℂ) •
          ((∑ u ∈ phaseIIBUserSet hM s, h_d ⟨u.1 + 1, by omega⟩) +
            ∑ u ∈ phaseIIBUserSet hM s,
              ∑ n ∈ phaseIIBElemSet (Nat.le_trans hM hMN.le) s, μ u n • (H ⟨0, hK⟩).col n) +
        n_IIB s := by
  ext m
  have hrec := congrFun (phaseIIReceivedVec_eq hK h_d H μ h_scaled p
    (phaseIIBPilot hM) (phaseIIBReflection (Nat.le_trans hM hMN.le)) n_IIB) (s, m)
  rw [phaseIIBReceived, hrec]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.uncurry_apply_pair,
    Finset.sum_apply, Matrix.col_apply]
  congr 2
  rw [phaseIIMatrix_mulVec_apply, add_comm]
  have hfiltU : (Finset.univ.filter fun u : Fin (K - 1) ↦ u ∈ phaseIIBUserSet hM s) =
      phaseIIBUserSet hM s := by ext u; simp
  congr 1
  · simp only [phaseIIBPilot, ite_mul, zero_mul, one_mul]; rw [← Finset.sum_filter, hfiltU]
  · simp only [phaseIIBPilot, ite_mul, zero_mul, one_mul]; rw [← Finset.sum_filter, hfiltU]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    simp only [phaseIIBReflection, mul_ite, mul_zero, mul_one, ite_mul, zero_mul]
    rw [← Finset.sum_filter]
    have hfiltW :
        (Finset.univ.filter fun n : Fin N ↦ n ∈ phaseIIBElemSet (Nat.le_trans hM hMN.le) s) =
          phaseIIBElemSet (Nat.le_trans hM hMN.le) s := by ext n; simp
    rw [hfiltW]; exact Finset.sum_congr rfl fun n _ ↦ by ring

/-- Residual received signal $\bar{\mathbf{y}}^{(s)}$ after cancelling the direct channels and
Phase II-A scaling factors of active users in slot `s`. -/
def phaseIIBResidual {K M N : ℕ} (hM : 1 ≤ M) (hMN : M < N)
    (p : ℝ) (H1_hat : Matrix (Fin M) (Fin N) ℂ)
    (hd_hat : Fin (K - 1) → Fin M → ℂ) (μA_hat : Fin (K - 1) → Fin N → ℂ)
    (y_s : Fin M → ℂ) (s : Fin (phaseIIBSlots K M N)) : Fin M → ℂ :=
  y_s - (∑ u ∈ phaseIIBUserSet hM s, (Real.sqrt p : ℂ) • hd_hat u) -
    (∑ u ∈ phaseIIBUserSet hM s,
      ∑ n ∈ phaseIIBElemSet (Nat.le_trans hM hMN.le) s ∩
        chiASet (Nat.le_trans hM hMN.le) M u.1,
        ((Real.sqrt p : ℂ) * μA_hat u n) • H1_hat.col n)

/-- Column-selected IRS-BS subchannel matrix $[\mathbf{h}_{1, \mathcal{W}_s(1)}, \dots,
\mathbf{h}_{1, \mathcal{W}_s(M_s)}] \in \mathbb{C}^{M \times M_s}$ in Phase II-B slot `s`. -/
def phaseIIBSubchannel {K M N : ℕ} (hN : 1 ≤ N)
    (s : Fin (phaseIIBSlots K M N)) (H1 : Matrix (Fin M) (Fin N) ℂ) :
    Matrix (Fin M) (Fin (phaseIIBBlockSize K M N s)) ℂ :=
  H1.submatrix id (phaseIIBElem hN s)

/-- Phase II-B least-squares estimator for the $M_s$ scaling factors scheduled
in time slot `s`. -/
def phaseIIBEstimator {K M N : ℕ} (hM : 1 ≤ M) (hMN : M < N)
    (p : ℝ) (H1_hat : Matrix (Fin M) (Fin N) ℂ)
    (hd_hat : Fin (K - 1) → Fin M → ℂ) (μA_hat : Fin (K - 1) → Fin N → ℂ)
    (y_s : Fin M → ℂ) (s : Fin (phaseIIBSlots K M N)) :
    Fin (phaseIIBBlockSize K M N s) → ℂ :=
  ((Real.sqrt p : ℂ)⁻¹) •
    ((phaseIIBSubchannel (Nat.le_trans hM hMN.le) s H1_hat).pinv *ᵥ
      phaseIIBResidual hM hMN p H1_hat hd_hat μA_hat y_s s)

/-- In the noiseless case (`n_IIB = 0`) with exact Phase I and Phase II-A estimates,
`phaseIIBEstimator` recovers $\mu_{u(s,r), n(s,r)}$ for every $r \in \mathrm{Fin}(M_s)$ whenever
the active column submatrix `phaseIIBSubchannel` has injective `mulVec`. -/
theorem phaseIIBEstimator_noiseless {K M N : ℕ} (hK : 1 ≤ K) (hM : 1 ≤ M) (hMN : M < N)
    {p : ℝ} (hp : 0 < p) (h_d : Fin K → Fin M → ℂ)
    (H : Fin K → Matrix (Fin M) (Fin N) ℂ) (μ : Fin (K - 1) → Fin N → ℂ)
    (h_scaled : ∀ u : Fin (K - 1),
      IsScaledReflectedChannel (H ⟨0, hK⟩) (H ⟨u.1 + 1, by omega⟩) (μ u))
    (hd_hat : Fin (K - 1) → Fin M → ℂ)
    (hhd : ∀ u : Fin (K - 1), hd_hat u = h_d ⟨u.1 + 1, by omega⟩)
    (μA_hat : Fin (K - 1) → Fin N → ℂ)
    (hμA : ∀ u : Fin (K - 1), ∀ n ∈ chiASet (Nat.le_trans hM hMN.le) M u.1,
      μA_hat u n = μ u n)
    (s : Fin (phaseIIBSlots K M N))
    (hsub_inj : Function.Injective
      (phaseIIBSubchannel (Nat.le_trans hM hMN.le) s (H ⟨0, hK⟩)).mulVec) :
    phaseIIBEstimator hM hMN p (H ⟨0, hK⟩) hd_hat μA_hat
        (phaseIIBReceived hK hM hMN h_d H p 0 s) s =
      fun r ↦ μ (phaseIIBUser hM s r) (phaseIIBElem (Nat.le_trans hM hMN.le) s r) := by
  have hp_ne : (Real.sqrt p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hp).ne'
  have hres :
      phaseIIBResidual hM hMN p (H ⟨0, hK⟩) hd_hat μA_hat
          (phaseIIBReceived hK hM hMN h_d H p 0 s) s =
        (Real.sqrt p : ℂ) • (phaseIIBSubchannel (Nat.le_trans hM hMN.le) s (H ⟨0, hK⟩) *ᵥ
          fun r ↦ μ (phaseIIBUser hM s r) (phaseIIBElem (Nat.le_trans hM hMN.le) s r)) := by
    rw [phaseIIBResidual, phaseIIBReceived_eq hK hM hMN h_d H μ h_scaled p 0 s,
      Pi.zero_apply, add_zero, smul_add, Finset.smul_sum]
    have hhd_sum : (∑ u ∈ phaseIIBUserSet hM s, (Real.sqrt p : ℂ) • hd_hat u) =
        ∑ u ∈ phaseIIBUserSet hM s, (Real.sqrt p : ℂ) • h_d ⟨u.1 + 1, by omega⟩ :=
      Finset.sum_congr rfl fun u _ ↦ by rw [hhd u]
    rw [hhd_sum, add_sub_cancel_left, Finset.smul_sum]
    have hsplit :
        (∑ u ∈ phaseIIBUserSet hM s, (Real.sqrt p : ℂ) •
          ∑ n ∈ phaseIIBElemSet (Nat.le_trans hM hMN.le) s, μ u n • (H ⟨0, hK⟩).col n) =
        (∑ u ∈ phaseIIBUserSet hM s,
          ∑ n ∈ phaseIIBElemSet (Nat.le_trans hM hMN.le) s ∩ chiASet (Nat.le_trans hM hMN.le) M u.1,
            ((Real.sqrt p : ℂ) * μA_hat u n) • (H ⟨0, hK⟩).col n) +
        ∑ u ∈ phaseIIBUserSet hM s,
          ∑ n ∈ (phaseIIBElemSet (Nat.le_trans hM hMN.le) s).filter
            (fun n ↦ n ∉ chiASet (Nat.le_trans hM hMN.le) M u.1),
            ((Real.sqrt p : ℂ) * μ u n) • (H ⟨0, hK⟩).col n := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.smul_sum]; simp_rw [← mul_smul]
      have hpart := (Finset.sum_filter_add_sum_filter_not
        (phaseIIBElemSet (Nat.le_trans hM hMN.le) s)
        (fun n ↦ n ∈ chiASet (Nat.le_trans hM hMN.le) M u.1)
        (fun n ↦ ((Real.sqrt p : ℂ) * μ u n) • (H ⟨0, hK⟩).col n)).symm
      have hinter : (phaseIIBElemSet (Nat.le_trans hM hMN.le) s).filter
          (fun n ↦ n ∈ chiASet (Nat.le_trans hM hMN.le) M u.1) =
          phaseIIBElemSet (Nat.le_trans hM hMN.le) s ∩ chiASet (Nat.le_trans hM hMN.le) M u.1 := by
        ext n; simp
      rw [hpart, hinter]
      exact congrArg₂ (· + ·)
        (Finset.sum_congr rfl fun n hn ↦ by rw [hμA u n (Finset.mem_inter.mp hn).2]) rfl
    rw [hsplit, add_sub_cancel_left]
    let S := (phaseIIBUserSet hM s ×ˢ phaseIIBElemSet (Nat.le_trans hM hMN.le) s).filter
      (fun un ↦ un.2 ∉ chiASet (Nat.le_trans hM hMN.le) M un.1.1)
    have hprod_sum :
        (∑ u ∈ phaseIIBUserSet hM s,
          ∑ n ∈ (phaseIIBElemSet (Nat.le_trans hM hMN.le) s).filter
            (fun n ↦ n ∉ chiASet (Nat.le_trans hM hMN.le) M u.1),
            ((Real.sqrt p : ℂ) * μ u n) • (H ⟨0, hK⟩).col n) =
        ∑ un ∈ S, ((Real.sqrt p : ℂ) * μ un.1 un.2) • (H ⟨0, hK⟩).col un.2 := by
      rw [Finset.sum_filter, Finset.sum_product]; simp only [Finset.sum_filter]
    rw [hprod_sum]
    have hbij :
        (∑ r : Fin (phaseIIBBlockSize K M N s), ((Real.sqrt p : ℂ) *
          μ (phaseIIBUser hM s r) (phaseIIBElem (Nat.le_trans hM hMN.le) s r)) •
          (H ⟨0, hK⟩).col (phaseIIBElem (Nat.le_trans hM hMN.le) s r)) =
        ∑ un ∈ S, ((Real.sqrt p : ℂ) * μ un.1 un.2) • (H ⟨0, hK⟩).col un.2 := by
      refine Finset.sum_bij
        (fun r _ ↦ (phaseIIBUser hM s r, phaseIIBElem (Nat.le_trans hM hMN.le) s r))
        (fun r _ ↦ ?_) (fun r₁ _ r₂ _ h ↦ ?_) (fun un hun ↦ ?_) (fun _ _ ↦ rfl)
      · simp only [S, Finset.mem_filter, Finset.mem_product]
        refine ⟨⟨Finset.mem_image_of_mem _ (Finset.mem_univ r),
          Finset.mem_image_of_mem _ (Finset.mem_univ r)⟩, ?_⟩
        exact (mem_chiASet_iff (Nat.le_trans hM hMN.le) M (phaseIIBUser hM s r).1 _).not.mpr
          (not_not.mpr (phaseIIBElem_mem_chiBSet hM hMN s r))
      · exact phaseIIBElem_injective hM hMN s (congrArg Prod.snd h)
      · simp only [S, Finset.mem_filter, Finset.mem_product] at hun
        rcases phaseIIB_pair_partition hM hMN s hun.1.1 hun.1.2 with hA | ⟨r, hr, _⟩
        · exact absurd hA hun.2
        · exact ⟨r, Finset.mem_univ r, Prod.ext hr.1 hr.2⟩
    rw [← hbij]; ext m
    simp only [Finset.sum_apply, Pi.smul_apply, Matrix.col_apply, smul_eq_mul,
      Matrix.mulVec, dotProduct, phaseIIBSubchannel, Matrix.submatrix_apply, id_eq,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ ↦ by ring
  rw [phaseIIBEstimator, hres, Matrix.mulVec_smul, pinv_mulVec_of_mulVec_injective hsub_inj,
    smul_smul, inv_mul_cancel₀ hp_ne, one_smul]

end PhaseIIBEst

end PhaseIIB

/-! ### Concrete GLP Witness and Full Phase II ($M < N$) Recovery -/

noncomputable section GLPWitness

/-- Concrete $M \times N$ complex Vandermonde channel matrix with `(m, n)` entry
`((n : ℂ) + 1) ^ m`. -/
def vandermondeChannel (M N : ℕ) : Matrix (Fin M) (Fin N) ℂ :=
  Matrix.of fun m n ↦ ((n.1 : ℂ) + 1) ^ m.1

/-- Unfolding lemma for `vandermondeChannel`. -/
theorem vandermondeChannel_def (M N : ℕ) :
    vandermondeChannel M N = Matrix.of fun m n ↦ ((n.1 : ℂ) + 1) ^ m.1 := rfl

/-- Entrywise evaluation of `vandermondeChannel`. -/
@[simp, grind =]
theorem vandermondeChannel_apply (M N : ℕ) (m : Fin M) (n : Fin N) :
    vandermondeChannel M N m n = ((n.1 : ℂ) + 1) ^ m.1 := rfl

/-- For $M \le N$, `vandermondeChannel M N` is in General Linear Position: every $M \times M$
column submatrix has nonzero determinant. -/
theorem vandermondeChannel_inGeneralLinearPosition {M N : ℕ} (hMN : M ≤ N) :
    (vandermondeChannel M N).InGeneralLinearPosition := by
  rw [Matrix.inGeneralLinearPosition_iff_forall_submatrix_det_ne_zero (by simpa using hMN)]
  intro f
  let v : Fin M → ℂ := fun i ↦ ((f i).1 : ℂ) + 1
  have hsub : (vandermondeChannel M N).submatrix id f = (Matrix.vandermonde v)ᵀ := by
    ext m i; simp [v]
  have hv_inj : Function.Injective v := fun i j hij ↦
    f.injective (Fin.ext (Nat.cast_injective (add_right_cancel hij)))
  rw [hsub, Matrix.det_transpose]
  exact Matrix.det_vandermonde_ne_zero_iff.mpr hv_inj

/-- Combined Phase II ($M < N$) scaling-factor estimator across Phase II-A ($\chi_u^{\mathrm{A}}$)
and Phase II-B ($\chi_u^{\mathrm{B}}$). -/
def phaseIICaseBScalingEst {K M N : ℕ} (hM : 1 ≤ M) (hMN : M < N)
    (p : ℝ) (H1_hat : Matrix (Fin M) (Fin N) ℂ)
    (y_IIA : Fin (K - 1) → (Fin (gammaParam M N) × Fin M) → ℂ)
    (y_IIB : Fin (phaseIIBSlots K M N) → Fin M → ℂ)
    (u : Fin (K - 1)) (n : Fin N) : ℂ :=
  if hnB : n ∈ chiBSet (Nat.le_trans hM hMN.le) M u.1 then
    let sr := (phaseIIBBijection hM hMN).symm ⟨(u, n), hnB⟩
    let hd_hat : Fin (K - 1) → Fin M → ℂ :=
      fun u' m ↦ phaseIIAEstimator hM hMN p H1_hat u'.1 (y_IIA u') (Sum.inr m)
    let μA_hat : Fin (K - 1) → Fin N → ℂ :=
      fun u' n' ↦ phaseIIAScalingEst hM hMN p H1_hat u'.1 (y_IIA u') n'
    phaseIIBEstimator hM hMN p H1_hat hd_hat μA_hat (y_IIB sr.1) sr.1 sr.2
  else
    phaseIIAScalingEst hM hMN p H1_hat u.1 (y_IIA u) n

private lemma phaseIIBBijection_symm_val {K M N : ℕ} (hM : 1 ≤ M) (hMN : M < N)
    (u : Fin (K - 1)) (n : Fin N)
    (hnB : n ∈ chiBSet (Nat.le_trans hM hMN.le) M u.1) :
    let sr := (phaseIIBBijection hM hMN).symm ⟨(u, n), hnB⟩
    phaseIIBUser hM sr.1 sr.2 = u ∧
      phaseIIBElem (Nat.le_trans hM hMN.le) sr.1 sr.2 = n := by
  have hbij := (phaseIIBBijection hM hMN).apply_symm_apply ⟨(u, n), hnB⟩
  exact ⟨congrArg (fun x ↦ x.1.1) hbij, congrArg (fun x ↦ x.1.2) hbij⟩

/-- Under General Linear Position of $\mathbf{H}_1$, the combined Phase II-A and Phase II-B
estimators recover all direct channels $\mathbf{h}_{d,u}$ and all scaling vectors
$\boldsymbol{\mu}_u$ exactly in the noiseless regime across all $1 \le M < N$ (including
$M \mid N$). -/
theorem phaseIICaseB_exact_recovery_of_glp {K M N : ℕ} (hK : 1 ≤ K) (hM : 1 ≤ M) (hMN : M < N)
    {p : ℝ} (hp : 0 < p) (h_d : Fin K → Fin M → ℂ)
    (H : Fin K → Matrix (Fin M) (Fin N) ℂ) (μ : Fin (K - 1) → Fin N → ℂ)
    (hglp : (H ⟨0, hK⟩).InGeneralLinearPosition)
    (h_scaled : ∀ u : Fin (K - 1),
      IsScaledReflectedChannel (H ⟨0, hK⟩) (H ⟨u.1 + 1, by omega⟩) (μ u)) :
    let y_IIA := phaseIIAUserReceived hK hM hMN h_d H p 0
    let y_IIB := phaseIIBReceived hK hM hMN h_d H p 0
    ∀ u : Fin (K - 1),
      (∀ m : Fin M,
        phaseIIAEstimator hM hMN p (H ⟨0, hK⟩) u.1 (y_IIA u) (Sum.inr m) =
          h_d ⟨u.1 + 1, by omega⟩ m) ∧
      (∀ n : Fin N,
        phaseIICaseBScalingEst hM hMN p (H ⟨0, hK⟩) y_IIA y_IIB u n = μ u n) := by
  dsimp only
  have hIIA : ∀ u' : Fin (K - 1),
      (∀ n ∈ chiASet (Nat.le_trans hM hMN.le) M u'.1,
        phaseIIAScalingEst hM hMN p (H ⟨0, hK⟩) u'.1
          (phaseIIAUserReceived hK hM hMN h_d H p 0 u') n = μ u' n) ∧
      (∀ m : Fin M,
        phaseIIAEstimator hM hMN p (H ⟨0, hK⟩) u'.1
          (phaseIIAUserReceived hK hM hMN h_d H p 0 u') (Sum.inr m) =
          h_d ⟨u'.1 + 1, by omega⟩ m) :=
    fun u' ↦ phaseIIAEstimator_noiseless hK hM hMN hp h_d H μ h_scaled u'
      (phaseIIASubchannelBlock_mulVec_injective_of_glp hM hMN u'.1 hglp)
  intro u
  refine ⟨(hIIA u).2, fun n ↦ ?_⟩
  dsimp only [phaseIICaseBScalingEst]
  split_ifs with hnB
  · set sr := (phaseIIBBijection hM hMN).symm ⟨(u, n), hnB⟩
    have hsub_inj :
        Function.Injective (phaseIIBSubchannel (Nat.le_trans hM hMN.le) sr.1 (H ⟨0, hK⟩)).mulVec :=
      submatrix_mulVec_injective_of_inGeneralLinearPosition hglp
        (phaseIIBBlockSize_le_left K M N sr.1) (phaseIIBElem_injective hM hMN sr.1)
    have hstep := congrFun (phaseIIBEstimator_noiseless hK hM hMN hp h_d H μ h_scaled
      (fun u' m ↦ phaseIIAEstimator hM hMN p (H ⟨0, hK⟩) u'.1
        (phaseIIAUserReceived hK hM hMN h_d H p 0 u') (Sum.inr m))
      (fun u' ↦ funext (hIIA u').2)
      (fun u' n' ↦ phaseIIAScalingEst hM hMN p (H ⟨0, hK⟩) u'.1
        (phaseIIAUserReceived hK hM hMN h_d H p 0 u') n')
      (fun u' ↦ (hIIA u').1) sr.1 hsub_inj) sr.2
    rw [hstep]
    have hval := phaseIIBBijection_symm_val hM hMN u n hnB
    exact congrArg₂ (μ · ·) hval.1 hval.2
  · exact (hIIA u).1 n ((mem_chiASet_iff (Nat.le_trans hM hMN.le) M u.1 n).mpr hnB)

/-- **Non-vacuity and full Phase II ($M < N$) recovery witness**: for all $1 \le M < N$,
$K \ge 2$, and $p > 0$, there exists a concrete non-degenerate channel matrix
`H1 : Matrix (Fin M) (Fin N) ℂ` (`vandermondeChannel M N`) in General Linear Position with rank $M$
for which Phase II-A and Phase II-B recover all direct channels and scaling vectors exactly. -/
theorem exists_channel_phaseII_caseB_exact_recovery {K M N : ℕ}
    (hM : 1 ≤ M) (hMN : M < N) (hK : 2 ≤ K) {p : ℝ} (hp : 0 < p) :
    ∃ H1 : Matrix (Fin M) (Fin N) ℂ,
      H1.InGeneralLinearPosition ∧ H1.rank = M ∧
      ∀ (h_d : Fin K → Fin M → ℂ) (H : Fin K → Matrix (Fin M) (Fin N) ℂ)
        (μ : Fin (K - 1) → Fin N → ℂ),
        H ⟨0, by omega⟩ = H1 →
        (∀ u : Fin (K - 1),
          IsScaledReflectedChannel H1 (H ⟨u.1 + 1, by omega⟩) (μ u)) →
        let y_IIA := phaseIIAUserReceived (by omega) hM hMN h_d H p 0
        let y_IIB := phaseIIBReceived (by omega) hM hMN h_d H p 0
        ∀ u : Fin (K - 1),
          (∀ m : Fin M,
            phaseIIAEstimator hM hMN p H1 u.1 (y_IIA u) (Sum.inr m) =
              h_d ⟨u.1 + 1, by omega⟩ m) ∧
          (∀ n : Fin N,
            phaseIICaseBScalingEst hM hMN p H1 y_IIA y_IIB u n = μ u n) := by
  let H1 := vandermondeChannel M N
  have hglp : H1.InGeneralLinearPosition := vandermondeChannel_inGeneralLinearPosition hMN.le
  have hrank : H1.rank = M := by
    rw [Matrix.rank_eq_min_of_inGeneralLinearPosition hglp]; simp [min_eq_left hMN.le]
  refine ⟨H1, hglp, hrank, fun h_d H μ hH0 h_scaled ↦ ?_⟩
  simpa [hH0] using phaseIICaseB_exact_recovery_of_glp (by omega) hM hMN hp h_d H μ
    (hH0 ▸ hglp) (fun u ↦ by rw [hH0]; exact h_scaled u)

end GLPWitness

/-! ### Section III-C: Overall Channel Training Overhead -/

section TrainingOverhead

/-- Phase I channel training overhead $\tau_1 = N + 1$ time slots. -/
def overheadPhaseI (N : ℕ) : ℕ := N + 1

/-- Unfolding lemma for `overheadPhaseI`. -/
theorem overheadPhaseI_def (N : ℕ) : overheadPhaseI N = N + 1 := rfl

/-- Phase II channel training overhead $\tau_2 = 2(K - 1)$ in the $M \ge N$ regime. -/
def overheadPhaseII_caseA (K : ℕ) : ℕ := 2 * (K - 1)

/-- Unfolding lemma for `overheadPhaseII_caseA`. -/
theorem overheadPhaseII_caseA_def (K : ℕ) : overheadPhaseII_caseA K = 2 * (K - 1) := rfl

/-- Phase II overhead $\tau_2 = (K - 1)\gamma + \lceil (K - 1)\delta / M \rceil$ for $M < N$. -/
def overheadPhaseII_caseB (K M N : ℕ) : ℕ := (K - 1) * gammaParam M N + phaseIIBSlots K M N

/-- Unfolding lemma for `overheadPhaseII_caseB`. -/
theorem overheadPhaseII_caseB_def (K M N : ℕ) :
    overheadPhaseII_caseB K M N = (K - 1) * gammaParam M N + phaseIIBSlots K M N := rfl

/-- Total 2PCE channel training overhead $\tau = \tau_1 + \tau_2$. -/
def totalTrainingOverhead2P (K M N : ℕ) : ℕ :=
  overheadPhaseI N + if N ≤ M then overheadPhaseII_caseA K else overheadPhaseII_caseB K M N

/-- Unfolding lemma for `totalTrainingOverhead2P`. -/
theorem totalTrainingOverhead2P_def (K M N : ℕ) :
    totalTrainingOverhead2P K M N =
      overheadPhaseI N + if N ≤ M then overheadPhaseII_caseA K else overheadPhaseII_caseB K M N :=
  rfl

/-- Total 3PCE overhead $\tau_{\mathrm{3P}} = K + N + \max(K - 1, \lceil (K - 1)N / M \rceil)$. -/
def totalTrainingOverhead3P (K M N : ℕ) : ℕ := K + N + max (K - 1) (natCeilDiv ((K - 1) * N) M)

/-- Unfolding lemma for `totalTrainingOverhead3P`. -/
theorem totalTrainingOverhead3P_def (K M N : ℕ) :
    totalTrainingOverhead3P K M N = K + N + max (K - 1) (natCeilDiv ((K - 1) * N) M) := rfl

/-- Phase II overhead identity $(K - 1)\gamma + \lceil (K - 1)\delta / M \rceil =
(K - 1) + \lceil (K - 1)N / M \rceil$ for $M \ge 1$. -/
theorem overheadPhaseII_caseB_eq (K : ℕ) {M : ℕ} (hM : 1 ≤ M) (N : ℕ) :
    overheadPhaseII_caseB K M N = (K - 1) + natCeilDiv ((K - 1) * N) M := by
  have hdiv : ((K - 1) * (gammaParam M N - 1)) * M + (K - 1) * deltaParam M N = (K - 1) * N := by
    rw [mul_assoc, ← mul_add, gammaParam_mul_add_delta hM N]
  have hceil :
      natCeilDiv ((K - 1) * N) M = (K - 1) * (gammaParam M N - 1) + phaseIIBSlots K M N := by
    rw [← hdiv, natCeilDiv_mul_add _ _ hM, phaseIIBSlots_def]
  have hg := one_le_gammaParam hM N
  have hγ : 1 + (gammaParam M N - 1) = gammaParam M N := by omega
  calc overheadPhaseII_caseB K M N
      = (K - 1) * (1 + (gammaParam M N - 1)) + phaseIIBSlots K M N := by
        rw [overheadPhaseII_caseB_def, hγ]
    _ = (K - 1) + natCeilDiv ((K - 1) * N) M := by rw [mul_add, mul_one, add_assoc, hceil]

/-- Closed-form total 2PCE training overhead $\tau = N + 2K - 1$ when $M \ge N$ and $K \ge 1$. -/
theorem totalTrainingOverhead2P_eq_caseA {K M N : ℕ} (hK : 1 ≤ K) (hNM : N ≤ M) :
    totalTrainingOverhead2P K M N = N + 2 * K - 1 := by
  simp only [totalTrainingOverhead2P_def, hNM, ↓reduceIte, overheadPhaseI_def,
    overheadPhaseII_caseA_def]; omega

/-- Closed-form total 2PCE training overhead $\tau = N + K + \lceil (K - 1)N / M \rceil$ when
$1 \le M < N$ and $K \ge 1$. -/
theorem totalTrainingOverhead2P_eq_caseB {K M N : ℕ} (hK : 1 ≤ K) (hM : 1 ≤ M) (hMN : M < N) :
    totalTrainingOverhead2P K M N = N + K + natCeilDiv ((K - 1) * N) M := by
  have hnot : ¬ N ≤ M := by omega
  simp only [totalTrainingOverhead2P_def, hnot, ↓reduceIte, overheadPhaseI_def,
    overheadPhaseII_caseB_eq K hM N]; omega

/-- The proposed 2PCE protocol achieves the exact same overall channel training overhead as the
3PCE protocol across both $M \ge N$ and $M < N$ regimes for all $K \ge 1$ and $M \ge 1$. -/
theorem totalTrainingOverhead2P_eq_3P {K M : ℕ} (hK : 1 ≤ K) (hM : 1 ≤ M) (N : ℕ) :
    totalTrainingOverhead2P K M N = totalTrainingOverhead3P K M N := by
  by_cases hNM : N ≤ M
  · have hle : natCeilDiv ((K - 1) * N) M ≤ K - 1 := by
      have hmul := Nat.mul_le_mul_left (K - 1) hNM
      exact (Nat.div_le_div_right (by omega)).trans_eq (natCeilDiv_mul_right (K - 1) hM)
    rw [totalTrainingOverhead2P_eq_caseA hK hNM, totalTrainingOverhead3P_def, max_eq_left hle]
    omega
  · have hMN : M < N := by omega
    have hge : K - 1 ≤ natCeilDiv ((K - 1) * N) M := by
      have hmul := Nat.mul_le_mul_left (K - 1) hMN.le
      exact (natCeilDiv_mul_right (K - 1) hM).symm.trans_le (Nat.div_le_div_right (by omega))
    rw [totalTrainingOverhead2P_eq_caseB hK hM hMN, totalTrainingOverhead3P_def, max_eq_right hge]
    omega

/-- Exploiting inter-user channel correlation never increases training overhead relative to
estimating each user's channels independently ($K(N + 1)$ time slots). -/
theorem totalTrainingOverhead2P_le_noCorr {K M N : ℕ} (hK : 1 ≤ K) (hM : 1 ≤ M) (hN : 1 ≤ N) :
    totalTrainingOverhead2P K M N ≤ K * (N + 1) := by
  by_cases hNM : N ≤ M
  · rw [totalTrainingOverhead2P_eq_caseA hK hNM]
    have hnonneg : 0 ≤ ((K : ℤ) - 1) * ((N : ℤ) - 1) := mul_nonneg (by omega) (by omega)
    zify [hK, show 1 ≤ N + 2 * K by omega]; linarith
  · rw [totalTrainingOverhead2P_eq_caseB hK hM (by omega)]
    have hceil := natCeilDiv_le_self ((K - 1) * N) hM
    calc N + K + natCeilDiv ((K - 1) * N) M ≤ N + K + (K - 1) * N := by omega
      _ = K * (N + 1) := by zify [hK]; ring

/-- In the $M < N$ regime, the Phase II training overhead $\tau_2$ satisfies the linear-system
dimension lower bound $\tau_2 M \ge (K - 1)(M + N)$ required for unique recovery. -/
theorem overheadPhaseII_caseB_mul_ge_unknowns (K : ℕ) {M : ℕ} (hM : 1 ≤ M) (N : ℕ) :
    (K - 1) * (M + N) ≤ overheadPhaseII_caseB K M N * M := by
  rw [overheadPhaseII_caseB_eq K hM N, add_mul, mul_add]
  exact Nat.add_le_add_left (mul_natCeilDiv_ge ((K - 1) * N) hM) _

end TrainingOverhead

end Papers.arxiv_2101_03314
