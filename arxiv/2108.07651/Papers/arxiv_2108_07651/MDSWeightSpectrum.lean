module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ghurumuruhan Ganesan,
"Approximate MDS Property of Linear Codes", arXiv:2108.07651 (v1),
https://arxiv.org/abs/2108.07651. Original paper copyright (c) 2021
Ghurumuruhan Ganesan, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See
README.md. -/

public import PaperLib.InformationTheory.Coding.SingletonBound
public import TauCeti.InformationTheory.Coding.Weight.Enumerator

import PaperLib.InformationTheory.Coding.ReedSolomon
import TauCeti.InformationTheory.Coding.Additive.Cardinality

/-!
# MDS Weight Spectrum, Alternating-Sum Bounds, and Comparison with Random Linear Codes

This module formalizes the coding-theoretic definitions, the MacWilliams–Sloane exact weight
spectrum of Maximum Distance Separable (`IsMDS`) linear codes, the alternating-sum representation
and paired-term bounds for the MDS weight counts $\lambda_w$, the Ezerman–Grassl–Solé positivity of
all MDS weights in the range $n - k + 1 \le w \le n$, and Lemma 1(b) comparing the MDS weight
spectrum $\lambda_w$ with the expected weight count $\mu_w$ of a random linear code from
Ghurumuruhan Ganesan, *"Approximate MDS Property of Linear Codes"*, `arXiv:2108.07651v1`.

## Main declarations

* `Papers.arxiv_2108_07651.IsNonlinearCode`, `Papers.arxiv_2108_07651.IsLinearNKCode`:
  $(n, k)_q$-codes and linear $[n, k]_q$-codes over a finite alphabet/field $F$ of size
  $q = \mathrm{Fintype.card}\ F$.
* `Papers.arxiv_2108_07651.weightSpectrum`: the $n$-tuple $(A_1, \dots, A_n)$ of positive-weight
  codeword counts $A_{i+1} = C.\mathrm{weightDistribution}(i + 1)$.
* `Papers.arxiv_2108_07651.hammingMinDist_le_singleton_bound`,
  `Papers.arxiv_2108_07651.exists_isMDS_isLinearNKCode`: the Singleton bound
  $d_H(C) \le n - k + 1$ for $[n, k]_q$-codes and existence of $[n, k]_q$-MDS codes whenever
  $n \le q$.
* `Papers.arxiv_2108_07651.mdsMinDist`, `Papers.arxiv_2108_07651.mdsWeightLambda`: the MDS
  minimum distance $D = n - k + 1$ and the MDS weight count $\lambda_w$ (``).
* `Papers.arxiv_2108_07651.weightDistribution_eq_zero_of_isMDS_of_le`,
  `Papers.arxiv_2108_07651.weightDistribution_eq_mdsWeightLambda_of_isMDS`: MacWilliams and
  Sloane exact weight distribution $A_w = \lambda_w$ of any $[n, k]_q$-MDS code.
* `Papers.arxiv_2108_07651.mdsWeightTheta`, `Papers.arxiv_2108_07651.mdsWeightPairTerm`,
  `Papers.arxiv_2108_07651.mdsWeightLambda_eq_mul_mdsWeightTheta`,
  `Papers.arxiv_2108_07651.mdsWeightPairTerm_nonneg`,
  `Papers.arxiv_2108_07651.mdsWeightTheta_le_one`,
  `Papers.arxiv_2108_07651.one_sub_div_le_mdsWeightTheta`,
  `Papers.arxiv_2108_07651.mdsWeightLambda_div_bounds`: the normalized alternating sum
  $\theta(w)$, paired terms $t_j(w)$, and two-sided bounds (``).
* `Papers.arxiv_2108_07651.mdsWeightLambda_pos`: Ezerman et al. positivity $\lambda_w > 0$ for
  $n - k + 1 \le w \le n \le q$ ($q \ge 2$).
* `Papers.arxiv_2108_07651.expectedWeightMu`,
  `Papers.arxiv_2108_07651.expectedWeightMu_eq_mul_one_sub`,
  `Papers.arxiv_2108_07651.expectedWeightMu_pos`,
  `Papers.arxiv_2108_07651.expectedWeightMu_div_bounds`: the expected weight count $\mu_w$
  (``) and its normalized bounds (``).
* `Papers.arxiv_2108_07651.le_mdsWeightLambda_div_expectedWeightMu`,
  `Papers.arxiv_2108_07651.mul_mdsWeightLambda_div_expectedWeightMu_le_one`,
  `Papers.arxiv_2108_07651.mdsWeightLambda_div_expectedWeightMu_bounds`: comparison bounds on
  the ratio $\lambda_w / \mu_w$ (``).

## Source correspondence

* `paper_21.tex`:
  Section 2, lines 71–87 (``),
  Lemma 1(b), lines 117–120 (``),
  Proof of Lemma 1(b), lines 142–159 (``, ``).

## Formalization Notes

None.
-/

public section

noncomputable section

open TauCeti TauCeti.LinearCode

namespace Papers.arxiv_2108_07651

variable {F : Type*} {n : ℕ}

/-! ### Section 1: Codes, weight spectrum, Singleton bound, and MDS code existence -/

/-- An `(n, k)_q`-code is a subset `C ⊆ F^n` of cardinality `q^k`, where `q = Fintype.card F`
(Section 2, line 72). -/
def IsNonlinearCode [Fintype F] (C : Set (Fin n → F)) (k : ℕ) : Prop :=
  Nat.card C = (Fintype.card F) ^ k

/-- Defining equation for `IsNonlinearCode`. -/
theorem isNonlinearCode_def [Fintype F] (C : Set (Fin n → F)) (k : ℕ) :
    IsNonlinearCode C k = (Nat.card C = (Fintype.card F) ^ k) := (rfl)

/-- `IsNonlinearCode C k` holds if and only if `Nat.card C = (Fintype.card F) ^ k`. -/
@[simp, grind =]
theorem isNonlinearCode_iff [Fintype F] {C : Set (Fin n → F)} {k : ℕ} :
    IsNonlinearCode C k ↔ Nat.card C = (Fintype.card F) ^ k := Iff.rfl

/-- A linear `[n, k]_q`-code is a `k`-dimensional vector subspace `C ≤ F^n`
(Section 2, line 73). -/
def IsLinearNKCode [Field F] (C : LinearCode F (Fin n)) (k : ℕ) : Prop :=
  Module.finrank F C = k

/-- Defining equation for `IsLinearNKCode`. -/
theorem isLinearNKCode_def [Field F] (C : LinearCode F (Fin n)) (k : ℕ) :
    IsLinearNKCode C k = (Module.finrank F C = k) := (rfl)

/-- `IsLinearNKCode C k` holds if and only if `Module.finrank F C = k`. -/
@[simp, grind =]
theorem isLinearNKCode_iff [Field F] {C : LinearCode F (Fin n)} {k : ℕ} :
    IsLinearNKCode C k ↔ Module.finrank F C = k := Iff.rfl

/-- Every linear `[n, k]_q`-code over a finite field `F` is also an `(n, k)_q`-code of cardinality
`q^k`. -/
theorem IsLinearNKCode.isNonlinearCode [Field F] [Fintype F]
    {C : LinearCode F (Fin n)} {k : ℕ} (hC : IsLinearNKCode C k) :
    IsNonlinearCode (C : Set (Fin n → F)) k := by
  classical
  rw [isNonlinearCode_iff]
  change Nat.card C = (Fintype.card F) ^ k
  rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := F), isLinearNKCode_iff.mp hC]

/-- A linear `[n, k]_q`-code with `1 ≤ k` is nonzero (`C ≠ ⊥`). -/
theorem IsLinearNKCode.ne_bot [Field F] {C : LinearCode F (Fin n)} {k : ℕ}
    (hk1 : 1 ≤ k) (hC : IsLinearNKCode C k) : C ≠ ⊥ := by
  intro hbot
  have hdim : Module.finrank F C = k := isLinearNKCode_iff.mp hC
  rw [hbot, finrank_bot] at hdim
  omega

/-- The weight spectrum `(A_1, ..., A_n)` of a code `C ⊆ F^n`, represented as a function
`Fin n → ℕ` sending `i` to `A_{i + 1} = C.weightDistribution (i.val + 1)` (Section 2, line 80). -/
def weightSpectrum [Zero F] [DecidableEq F] (C : Set (Fin n → F)) (i : Fin n) : ℕ :=
  C.weightDistribution (i.val + 1)

/-- Defining equation for `weightSpectrum`. -/
theorem weightSpectrum_def [Zero F] [DecidableEq F] (C : Set (Fin n → F)) :
    weightSpectrum C = fun i : Fin n ↦ C.weightDistribution (i.val + 1) := (rfl)

/-- Coordinate evaluation of `weightSpectrum C` at `i : Fin n`. -/
@[simp, grind =]
theorem weightSpectrum_apply [Zero F] [DecidableEq F] (C : Set (Fin n → F)) (i : Fin n) :
    weightSpectrum C i = C.weightDistribution (i.val + 1) := (rfl)

/-- **Singleton bound for `[n, k]_q`-codes** (Section 2, line 78): for `1 ≤ k ≤ n`, any linear
`[n, k]_q`-code `C` satisfies `d_H(C) ≤ n - k + 1`. -/
theorem hammingMinDist_le_singleton_bound [Field F] [DecidableEq F]
    {C : LinearCode F (Fin n)} {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ n) (hC : IsLinearNKCode C k) :
    (C : Set (Fin n → F)).hammingMinDist ≤ n - k + 1 := by
  have hsum := finrank_add_hammingMinDist_le_card_add_one (hC.ne_bot hk1)
  rw [isLinearNKCode_iff.mp hC, Fintype.card_fin] at hsum
  have hle : (C : Set (Fin n → F)).hammingMinDist ≤ (n + 1) - k :=
    Nat.le_sub_of_add_le' hsum
  rwa [Nat.succ_sub hkn] at hle

/-- **Existence of `[n, k]_q`-MDS codes** (Section 2, line 78): for `1 ≤ k ≤ n` and
`n ≤ Fintype.card F`, there exists a linear `[n, k]_q`-code `C : LinearCode F (Fin n)` that is
Maximum Distance Separable (`IsMDS C`), constructed as a Reed–Solomon evaluation code. -/
theorem exists_isMDS_isLinearNKCode [Field F] [Fintype F] [DecidableEq F]
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) (hnq : n ≤ Fintype.card F) :
    ∃ C : LinearCode F (Fin n), IsLinearNKCode C k ∧ IsMDS C := by
  let α : Fin n → F := fun i ↦ (Fintype.equivFin F).symm (Fin.castLE hnq i)
  have hα : Function.Injective α :=
    (Fintype.equivFin F).symm.injective.comp (Fin.castLE_injective hnq)
  have hk_card : k ≤ Fintype.card (Fin n) := by simpa only [Fintype.card_fin] using hkn
  refine ⟨reedSolomonCode α k, ?_, isMDS_reedSolomonCode hα hk1 hk_card⟩
  rw [isLinearNKCode_iff]
  exact finrank_reedSolomonCode hα hk_card

/-! ### Section 2: MDS weight spectrum formula $\lambda_w$ and MacWilliams–Sloane Theorem 6 -/

/-- The minimum Hamming distance `D := n - k + 1` of an `[n, k]_q`-MDS code
(Section 2, line 82). -/
def mdsMinDist (n k : ℕ) : ℕ := n - k + 1

/-- Defining equation for `mdsMinDist`. -/
@[simp, grind =]
theorem mdsMinDist_def (n k : ℕ) : mdsMinDist n k = n - k + 1 := (rfl)

/-- The **MDS weight count** $\lambda_w$ (``, Eq. (2.1), lines 81–85):
for $D = n - k + 1 \le w \le n$,
$$\lambda_w = \binom{n}{w}(q - 1) \sum_{j=0}^{w - D} (-1)^j \binom{w - 1}{j} q^{w - D - j},$$
and $\lambda_w = 0$ otherwise. -/
def mdsWeightLambda (n k q w : ℕ) : ℝ :=
  if n - k + 1 ≤ w ∧ w ≤ n then
    (n.choose w : ℝ) * ((q : ℝ) - 1) *
      ∑ j ∈ Finset.range (w - (n - k + 1) + 1),
        (-1 : ℝ) ^ j * ((w - 1).choose j : ℝ) * (q : ℝ) ^ (w - (n - k + 1) - j)
  else 0

/-- Defining equation for `mdsWeightLambda`. -/
theorem mdsWeightLambda_def (n k q w : ℕ) :
    mdsWeightLambda n k q w =
      if n - k + 1 ≤ w ∧ w ≤ n then
        (n.choose w : ℝ) * ((q : ℝ) - 1) *
          ∑ j ∈ Finset.range (w - (n - k + 1) + 1),
            (-1 : ℝ) ^ j * ((w - 1).choose j : ℝ) * (q : ℝ) ^ (w - (n - k + 1) - j)
      else 0 := (rfl)

/-- Property `(p1)` of the MDS weight spectrum (Section 2, line 81): for `w ≤ n - k`,
`mdsWeightLambda n k q w = 0`. -/
theorem mdsWeightLambda_eq_zero_of_le {n k q w : ℕ} (hw : w ≤ n - k) :
    mdsWeightLambda n k q w = 0 := by
  rw [mdsWeightLambda_def]
  split_ifs with h
  · omega
  · rfl

/-- Property `(p2)` of the MDS weight spectrum (Eq. (2.1), ``, lines 82–85):
for `n - k + 1 ≤ w ≤ n`, `mdsWeightLambda n k q w` equals the MacWilliams–Sloane alternating
binomial sum. -/
theorem mdsWeightLambda_eq_of_mem {n k q w : ℕ} (hw1 : n - k + 1 ≤ w) (hwn : w ≤ n) :
    mdsWeightLambda n k q w =
      (n.choose w : ℝ) * ((q : ℝ) - 1) *
        ∑ j ∈ Finset.range (w - (n - k + 1) + 1),
          (-1 : ℝ) ^ j * ((w - 1).choose j : ℝ) * (q : ℝ) ^ (w - (n - k + 1) - j) := by
  rw [mdsWeightLambda_def]
  split_ifs with h
  · rfl
  · exfalso
    exact h ⟨hw1, hwn⟩

/-! #### Internal combinatorics and shortening lemmas for MacWilliams–Sloane Theorem 6 -/

private def suppFinset [Zero F] [DecidableEq F] (x : Fin n → F) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ x i ≠ 0

private lemma card_suppFinset [Zero F] [DecidableEq F] (x : Fin n → F) :
    (suppFinset x).card = hammingNorm x := (rfl)

private lemma mem_suppFinset [Zero F] [DecidableEq F] {x : Fin n → F} {i : Fin n} :
    i ∈ suppFinset x ↔ x i ≠ 0 := by
  simp [suppFinset]

private lemma suppFinset_subset_iff [Zero F] [DecidableEq F]
    {x : Fin n → F} {T : Finset (Fin n)} :
    suppFinset x ⊆ T ↔ ∀ i ∉ (T : Set (Fin n)), x i = 0 := by
  constructor
  · intro h i hiT
    by_contra hxi
    exact hiT (h (mem_suppFinset.mpr hxi))
  · intro h i hi
    by_contra hiT
    exact (mem_suppFinset.mp hi) (h i hiT)

@[simp]
private lemma suppFinset_zero [Zero F] [DecidableEq F] :
    suppFinset (0 : Fin n → F) = ∅ := by
  ext i
  simp [suppFinset]

private lemma puncture_eq_top_of_isMDS_of_ncard_le [Field F] [DecidableEq F]
    {C : LinearCode F (Fin n)} {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (hMDS : IsMDS C) (hdim : Module.finrank F C = k) {S : Set (Fin n)}
    (hS : S.ncard ≤ k) :
    puncture C S = ⊤ := by
  classical
  have hC_ne : C ≠ ⊥ := IsLinearNKCode.ne_bot hk1 hdim
  have hS_fin : S.toFinset.card ≤ k := by
    rwa [← Set.ncard_eq_toFinset_card']
  obtain ⟨I, hSI, hI_card⟩ := Finset.exists_superset_card_eq hS_fin (by simpa using hkn)
  have hI_ncard : (I : Set (Fin n)).ncard = Module.finrank F C := by
    rw [Set.ncard_coe_finset, hdim, hI_card]
  have hI_info : IsInformationSet C (I : Set (Fin n)) :=
    (isMDS_iff_forall_isInformationSet hC_ne).mp hMDS (I : Set (Fin n)) hI_ncard
  have hI_top : puncture C (I : Set (Fin n)) = ⊤ := hI_info.puncture_eq_top
  refine top_unique fun y _ ↦ ?_
  let yI : ↥(I : Set (Fin n)) → F := fun i ↦ if h : i.1 ∈ S then y ⟨i.1, h⟩ else 0
  have hyI : yI ∈ puncture C (I : Set (Fin n)) := by rw [hI_top]; exact Submodule.mem_top
  obtain ⟨x, hxC, hxI⟩ := mem_puncture.mp hyI
  refine mem_puncture.mpr ⟨x, hxC, fun j ↦ ?_⟩
  have hjI : j.1 ∈ (I : Set (Fin n)) := Finset.mem_coe.mpr (hSI (Set.mem_toFinset.mpr j.2))
  have hj := hxI ⟨j.1, hjI⟩
  simpa [yI, j.2] using hj

private lemma finrank_shorten_eq_of_isMDS [Field F] [DecidableEq F]
    {C : LinearCode F (Fin n)} {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (hMDS : IsMDS C) (hdim : Module.finrank F C = k)
    {T : Finset (Fin n)} (hT : n - k ≤ T.card) :
    Module.finrank F (shorten C (T : Set (Fin n))) = T.card - (n - k) := by
  have hT_le : T.card ≤ n := by
    simpa only [Fintype.card_fin] using T.card_le_univ
  have hcompl_card : (T : Set (Fin n))ᶜ.ncard = n - T.card := by
    have hsum := Set.ncard_add_ncard_compl (T : Set (Fin n))
    rw [Set.ncard_coe_finset, Nat.card_eq_fintype_card, Fintype.card_fin] at hsum
    omega
  have hcompl_le : (T : Set (Fin n))ᶜ.ncard ≤ k := by
    rw [hcompl_card]
    omega
  have hpunc : puncture C (T : Set (Fin n))ᶜ = ⊤ :=
    puncture_eq_top_of_isMDS_of_ncard_le hk1 hkn hMDS hdim hcompl_le
  have hrn := finrank_shorten_add_finrank_puncture_compl C (T : Set (Fin n))
  rw [hpunc, finrank_top, Module.finrank_fintype_fun_eq_card, Set.fintypeCard_eq_ncard,
    hcompl_card, hdim] at hrn
  omega

private lemma card_filter_suppFinset_subset_of_isMDS
    [Field F] [Fintype F] [DecidableEq F]
    {C : LinearCode F (Fin n)} [Fintype C] {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ n) (hMDS : IsMDS C) (hdim : Module.finrank F C = k)
    {T : Finset (Fin n)} (hT : n - k ≤ T.card) :
    (Finset.univ.filter fun x : C ↦ suppFinset (x : Fin n → F) ⊆ T).card =
      (Fintype.card F) ^ (T.card - (n - k)) := by
  classical
  have heq :
      (Finset.univ.filter fun x : C ↦ suppFinset (x : Fin n → F) ⊆ T).card =
        Nat.card (AdditiveCode.punctureHom C.toAddSubgroup (T : Set (Fin n))ᶜ).ker := by
    rw [Nat.card_eq_fintype_card, ← Fintype.card_subtype]
    refine Fintype.card_congr (Equiv.subtypeEquivRight fun x ↦ ?_)
    rw [suppFinset_subset_iff, AddMonoidHom.mem_ker, AdditiveCode.punctureHom_eq_zero]
    exact ⟨fun h i ↦ h i.1 i.2, fun h i hi ↦ h ⟨i, hi⟩⟩
  rw [heq, Nat.card_congr
    (AdditiveCode.kerPunctureEquivShorten C.toAddSubgroup (T : Set (Fin n))).toEquiv,
    ← LinearCode.shorten_toAddSubgroup]
  change Nat.card (shorten C (T : Set (Fin n))) = (Fintype.card F) ^ (T.card - (n - k))
  rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := F),
    finrank_shorten_eq_of_isMDS hk1 hkn hMDS hdim hT]

private lemma card_filter_ne_zero_and_suppFinset_subset_of_isMDS
    [Field F] [Fintype F] [DecidableEq F]
    {C : LinearCode F (Fin n)} [Fintype C] {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ n) (hMDS : IsMDS C) (hdim : Module.finrank F C = k)
    {T : Finset (Fin n)} (hT : n - k ≤ T.card) :
    ((Finset.univ.filter fun x : C ↦ x ≠ 0 ∧ suppFinset (x : Fin n → F) ⊆ T).card : ℝ) =
      (Fintype.card F : ℝ) ^ (T.card - (n - k)) - 1 := by
  have hflt :
      (Finset.univ.filter fun x : C ↦ x ≠ 0 ∧ suppFinset (x : Fin n → F) ⊆ T) =
        (Finset.univ.filter fun x : C ↦ suppFinset (x : Fin n → F) ⊆ T).erase 0 := by
    ext x
    simp [and_comm]
  have h0 : (0 : C) ∈ Finset.univ.filter fun x : C ↦ suppFinset (x : Fin n → F) ⊆ T := by
    simp
  have hcard := card_filter_suppFinset_subset_of_isMDS hk1 hkn hMDS hdim hT
  have hpos : 1 ≤ (Fintype.card F) ^ (T.card - (n - k)) :=
    Nat.one_le_pow _ _ Fintype.card_pos
  rw [hflt, Finset.card_erase_of_mem h0, hcard, Nat.cast_sub hpos, Nat.cast_pow, Nat.cast_one]

private lemma card_powersetCard_filter_subset
    {W U : Finset (Fin n)} (hUW : U ⊆ W) {j : ℕ} (hj : j ≤ W.card) :
    ((W.powersetCard (W.card - j)).filter fun T ↦ U ⊆ T).card = (W \ U).card.choose j := by
  rw [← Finset.card_powersetCard j (W \ U)]
  refine Finset.card_bij (fun T _ ↦ W \ T) ?_ ?_ ?_
  · intro T hT
    simp only [Finset.mem_filter, Finset.mem_powersetCard] at hT ⊢
    refine ⟨Finset.sdiff_subset_sdiff Finset.Subset.rfl hT.2, ?_⟩
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hT.1.1, hT.1.2, Nat.sub_sub_self hj]
  · intro T₁ hT₁ T₂ hT₂ hEq
    simp only [Finset.mem_filter, Finset.mem_powersetCard] at hT₁ hT₂
    rw [← Finset.sdiff_sdiff_eq_self hT₁.1.1, hEq, Finset.sdiff_sdiff_eq_self hT₂.1.1]
  · intro B hB
    rw [Finset.mem_powersetCard] at hB
    have hBW : B ⊆ W := hB.1.trans Finset.sdiff_subset
    refine ⟨W \ B, ?_, Finset.sdiff_sdiff_eq_self hBW⟩
    simp only [Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨⟨Finset.sdiff_subset, ?_⟩, ?_⟩
    · rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hBW, hB.2]
    · intro x hxU
      rw [Finset.mem_sdiff]
      refine ⟨hUW hxU, fun hxB ↦ (Finset.mem_sdiff.mp (hB.1 hxB)).2 hxU⟩

private lemma alternating_sum_choose_eq_ite {r m : ℕ} (hrm : r ≤ m) :
    ∑ j ∈ Finset.range (m + 1), (-1 : ℝ) ^ j * (r.choose j : ℝ) =
      if r = 0 then 1 else 0 := by
  have hsub : Finset.range (r + 1) ⊆ Finset.range (m + 1) :=
    Finset.range_mono (Nat.add_le_add_right hrm 1)
  rw [← Finset.sum_subset hsub]
  · have hint := Int.alternating_sum_range_choose (n := r)
    have hreal : (∑ j ∈ Finset.range (r + 1), ((-1 : ℤ) ^ j * (r.choose j : ℤ)) : ℝ) =
        ((if r = 0 then (1 : ℤ) else 0 : ℤ) : ℝ) := by
      exact_mod_cast congrArg (Int.cast : ℤ → ℝ) hint
    simpa [Int.cast_sum, Int.cast_mul, Int.cast_pow] using hreal
  · intro j _ hjr
    rw [Finset.mem_range, not_lt] at hjr
    rw [Nat.choose_eq_zero_of_lt hjr, Nat.cast_zero, mul_zero]

private lemma sum_alternating_choose_mul {w : ℕ} (hw : 1 ≤ w) (A : ℕ → ℝ) (m : ℕ) :
    ∑ j ∈ Finset.range (m + 1), (-1 : ℝ) ^ j * (w.choose j : ℝ) * A j =
      ∑ j ∈ Finset.range (m + 1), (-1 : ℝ) ^ j * ((w - 1).choose j : ℝ) * (A j - A (j + 1)) +
        (-1 : ℝ) ^ m * ((w - 1).choose m : ℝ) * A (m + 1) := by
  induction m with
  | zero =>
    simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    conv_rhs => rw [Finset.sum_range_succ]
    have hchoose : (w.choose (m + 1) : ℝ) =
        ((w - 1).choose m : ℝ) + ((w - 1).choose (m + 1) : ℝ) := by
      have hw_eq : (w - 1) + 1 = w := Nat.sub_add_cancel hw
      have hc : w.choose (m + 1) = (w - 1).choose m + (w - 1).choose (m + 1) := by
        conv_lhs => rw [← hw_eq]
        exact Nat.choose_succ_succ' (w - 1) m
      exact_mod_cast hc
    rw [hchoose, pow_succ (-1 : ℝ)]
    ring

private lemma card_filter_suppFinset_eq_of_isMDS
    [Field F] [Fintype F] [DecidableEq F]
    {C : LinearCode F (Fin n)} [Fintype C] {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ n) (hMDS : IsMDS C) (hdim : Module.finrank F C = k)
    {W : Finset (Fin n)} (hW : n - k + 1 ≤ W.card) :
    ((Finset.univ.filter fun x : C ↦ suppFinset (x : Fin n → F) = W).card : ℝ) =
      ((Fintype.card F : ℝ) - 1) *
        ∑ j ∈ Finset.range (W.card - (n - k + 1) + 1),
          (-1 : ℝ) ^ j * ((W.card - 1).choose j : ℝ) *
            (Fintype.card F : ℝ) ^ (W.card - (n - k + 1) - j) := by
  set w := W.card
  set D := n - k + 1
  set m := w - D
  set q := Fintype.card F
  have hw1 : 1 ≤ w := by omega
  let CW : Finset C := Finset.univ.filter fun x : C ↦ x ≠ 0 ∧ suppFinset (x : Fin n → F) ⊆ W
  have hmin : ∀ x ∈ CW, D ≤ (suppFinset (x : Fin n → F)).card := by
    intro x hx
    simp only [CW, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    have hx0 : (x : Fin n → F) ≠ 0 := Subtype.coe_injective.ne hx.1
    have hd := Set.hammingMinDist_le_hammingNorm C.zero_mem x.2 hx0
    rw [hMDS.hammingMinDist_eq, Fintype.card_fin, hdim] at hd
    exact hd
  have hS_lhs :
      (∑ j ∈ Finset.range (m + 1), (-1 : ℝ) ^ j *
        ∑ T ∈ W.powersetCard (w - j),
          ((Finset.univ.filter fun x : C ↦ x ≠ 0 ∧ suppFinset (x : Fin n → F) ⊆ T).card : ℝ)) =
        ((Finset.univ.filter fun x : C ↦ suppFinset (x : Fin n → F) = W).card : ℝ) := by
    have hrewrite : ∀ j ∈ Finset.range (m + 1), ∀ T ∈ W.powersetCard (w - j),
        ((Finset.univ.filter fun x : C ↦ x ≠ 0 ∧ suppFinset (x : Fin n → F) ⊆ T).card : ℝ) =
          ∑ x ∈ CW, if suppFinset (x : Fin n → F) ⊆ T then (1 : ℝ) else 0 := by
      intro j _ T hT
      have hTW : T ⊆ W := (Finset.mem_powersetCard.mp hT).1
      rw [Finset.sum_boole]
      refine congrArg Nat.cast (congrArg Finset.card ?_)
      ext x
      simp only [CW, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨hx0, hxT⟩ ↦ ⟨⟨hx0, hxT.trans hTW⟩, hxT⟩,
        fun ⟨⟨hx0, _⟩, hxT⟩ ↦ ⟨hx0, hxT⟩⟩
    rw [Finset.sum_congr rfl fun j hj ↦ by
      rw [Finset.sum_congr rfl fun T hT ↦ hrewrite j hj T hT, Finset.sum_comm,
        Finset.mul_sum]]
    rw [Finset.sum_comm]
    have hterm : ∀ x ∈ CW,
        (∑ j ∈ Finset.range (m + 1), (-1 : ℝ) ^ j *
          ∑ T ∈ W.powersetCard (w - j),
            if suppFinset (x : Fin n → F) ⊆ T then (1 : ℝ) else 0) =
          if suppFinset (x : Fin n → F) = W then 1 else 0 := by
      intro x hx
      have hxW : suppFinset (x : Fin n → F) ⊆ W := (Finset.mem_filter.mp hx).2.2
      have hxD : D ≤ (suppFinset (x : Fin n → F)).card := hmin x hx
      have hrm : (W \ suppFinset (x : Fin n → F)).card ≤ m := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hxW]
        omega
      have dinner : ∀ j ∈ Finset.range (m + 1),
          (∑ T ∈ W.powersetCard (w - j),
            if suppFinset (x : Fin n → F) ⊆ T then (1 : ℝ) else 0) =
            ((W \ suppFinset (x : Fin n → F)).card.choose j : ℝ) := by
        intro j hj
        rw [Finset.mem_range] at hj
        have hjw : j ≤ w := by omega
        rw [Finset.sum_boole, card_powersetCard_filter_subset hxW hjw]
      rw [Finset.sum_congr rfl fun j hj ↦ by rw [dinner j hj]]
      rw [alternating_sum_choose_eq_ite hrm]
      have hiff : (W \ suppFinset (x : Fin n → F)).card = 0 ↔
          suppFinset (x : Fin n → F) = W := by
        rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset]
        exact ⟨fun h ↦ Finset.Subset.antisymm hxW h, fun h ↦ h ▸ Finset.Subset.rfl⟩
      exact if_congr hiff rfl rfl
    rw [Finset.sum_congr rfl hterm, Finset.sum_boole]
    refine congrArg Nat.cast (congrArg Finset.card ?_)
    ext x
    simp only [CW, Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
    intro hsupp
    refine ⟨?_, hsupp.le⟩
    intro hx0
    have h0 : w = 0 := by
      rw [show w = W.card from rfl, ← hsupp, hx0, ZeroMemClass.coe_zero, suppFinset_zero,
        Finset.card_empty]
    omega
  have hS_rhs :
      (∑ j ∈ Finset.range (m + 1), (-1 : ℝ) ^ j *
        ∑ T ∈ W.powersetCard (w - j),
          ((Finset.univ.filter fun x : C ↦ x ≠ 0 ∧ suppFinset (x : Fin n → F) ⊆ T).card : ℝ)) =
      ((q : ℝ) - 1) *
        ∑ j ∈ Finset.range (m + 1),
          (-1 : ℝ) ^ j * ((w - 1).choose j : ℝ) * (q : ℝ) ^ (m - j) := by
    have dinner : ∀ j ∈ Finset.range (m + 1),
        (∑ T ∈ W.powersetCard (w - j),
          ((Finset.univ.filter fun x : C ↦ x ≠ 0 ∧ suppFinset (x : Fin n → F) ⊆ T).card : ℝ)) =
          (w.choose j : ℝ) * ((q : ℝ) ^ (m + 1 - j) - 1) := by
      intro j hj
      rw [Finset.mem_range] at hj
      have hjw : j ≤ w := by omega
      have hcard_each : ∀ T ∈ W.powersetCard (w - j),
          ((Finset.univ.filter fun x : C ↦ x ≠ 0 ∧ suppFinset (x : Fin n → F) ⊆ T).card : ℝ) =
            (q : ℝ) ^ (m + 1 - j) - 1 := by
        intro T hT
        have hTcard : T.card = w - j := (Finset.mem_powersetCard.mp hT).2
        have hTge : n - k ≤ T.card := by omega
        rw [card_filter_ne_zero_and_suppFinset_subset_of_isMDS hk1 hkn hMDS hdim hTge, hTcard]
        have hexp : w - j - (n - k) = m + 1 - j := by omega
        rw [hexp]
      rw [Finset.sum_congr rfl hcard_each, Finset.sum_const, nsmul_eq_mul,
        Finset.card_powersetCard, Nat.choose_symm hjw]
    rw [Finset.sum_congr rfl fun j hj ↦ by rw [dinner j hj, ← mul_assoc]]
    let A : ℕ → ℝ := fun j ↦ (q : ℝ) ^ (m + 1 - j) - 1
    change (∑ j ∈ Finset.range (m + 1), (-1 : ℝ) ^ j * (w.choose j : ℝ) * A j) = _
    rw [sum_alternating_choose_mul hw1 A m]
    have hAm1 : A (m + 1) = 0 := by simp [A]
    rw [hAm1, mul_zero, add_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    have hexp : m + 1 - j = (m - j) + 1 := by omega
    have hdiff : A j - A (j + 1) = ((q : ℝ) - 1) * (q : ℝ) ^ (m - j) := by
      dsimp [A]
      rw [Nat.add_sub_add_right, hexp, pow_succ]
      ring
    rw [hdiff]
    ring
  exact hS_lhs.symm.trans hS_rhs

/-- **MacWilliams and Sloane Theorem 6, property `(p1)`** (Section 2, line 81):
for any `[n, k]_q`-MDS code `C` and any weight `1 ≤ w ≤ n - k`, there are no codewords in `C` of
Hamming weight `w` (`(C : Set (Fin n → F)).weightDistribution w = 0`). -/
theorem weightDistribution_eq_zero_of_isMDS_of_le
    [Field F] [DecidableEq F]
    {C : LinearCode F (Fin n)} {k w : ℕ}
    (hMDS : IsMDS C) (hdim : Module.finrank F C = k)
    (hw1 : 1 ≤ w) (hw : w ≤ n - k) :
    (C : Set (Fin n → F)).weightDistribution w = 0 := by
  rw [Set.weightDistribution_def, Nat.card_eq_zero]
  refine Or.inl ⟨fun ⟨x, hxC, hxw⟩ ↦ ?_⟩
  have hx0 : x ≠ 0 := by
    intro h0
    rw [h0, hammingNorm_zero] at hxw
    omega
  have hd := Set.hammingMinDist_le_hammingNorm C.zero_mem hxC hx0
  rw [hMDS.hammingMinDist_eq, Fintype.card_fin, hdim, hxw] at hd
  omega

/-- **MacWilliams and Sloane Theorem 6** (Section 2, lines 80–85, Eq. (2.1)):
for any `[n, k]_q`-MDS linear code `C : LinearCode F (Fin n)` ($1 \le k \le n$) over a finite field
`F` of cardinality `q = Fintype.card F` and every weight `1 ≤ w ≤ n`, the number of codewords of
weight `w` in `C` equals `mdsWeightLambda n k (Fintype.card F) w`. -/
theorem weightDistribution_eq_mdsWeightLambda_of_isMDS
    [Field F] [Fintype F] [DecidableEq F]
    {C : LinearCode F (Fin n)} {k w : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ n) (hMDS : IsMDS C) (hdim : Module.finrank F C = k)
    (hw1 : 1 ≤ w) (hwn : w ≤ n) :
    ((C : Set (Fin n → F)).weightDistribution w : ℝ) =
      mdsWeightLambda n k (Fintype.card F) w := by
  classical
  by_cases hw_low : w ≤ n - k
  · rw [weightDistribution_eq_zero_of_isMDS_of_le hMDS hdim hw1 hw_low, Nat.cast_zero,
      mdsWeightLambda_eq_zero_of_le hw_low]
  · have hw_ge : n - k + 1 ≤ w := by omega
    rw [mdsWeightLambda_eq_of_mem hw_ge hwn]
    have hcard_eq :
        (C : Set (Fin n → F)).weightDistribution w =
          (Finset.univ.filter fun x : C ↦ (suppFinset (x : Fin n → F)).card = w).card := by
      rw [Set.weightDistribution_def, Nat.card_eq_fintype_card, ← Fintype.card_subtype]
      refine Fintype.card_congr
        { toFun := fun x ↦ ⟨⟨x.1, x.2.1⟩, x.2.2⟩
          invFun := fun x ↦ ⟨x.1.1, x.1.2, x.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    have hfib := Finset.card_eq_sum_card_fiberwise
      (f := fun x : C ↦ suppFinset (x : Fin n → F))
      (s := Finset.univ.filter fun x : C ↦ (suppFinset (x : Fin n → F)).card = w)
      (t := (Finset.univ : Finset (Fin n)).powersetCard w)
      (fun x hx ↦ Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hx).2⟩)
    have hfib' :
        (C : Set (Fin n → F)).weightDistribution w =
          ∑ W ∈ (Finset.univ : Finset (Fin n)).powersetCard w,
            (Finset.univ.filter fun x : C ↦ suppFinset (x : Fin n → F) = W).card := by
      rw [hcard_eq, hfib]
      refine Finset.sum_congr rfl fun W hW ↦ ?_
      have hWcard : W.card = w := (Finset.mem_powersetCard.mp hW).2
      congr 1
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
      intro hsupp
      rw [hsupp, hWcard]
    rw [hfib', Nat.cast_sum]
    have hsum_each :
        ∀ W ∈ (Finset.univ : Finset (Fin n)).powersetCard w,
          ((Finset.univ.filter fun x : C ↦ suppFinset (x : Fin n → F) = W).card : ℝ) =
            ((Fintype.card F : ℝ) - 1) *
              ∑ j ∈ Finset.range (w - (n - k + 1) + 1),
                (-1 : ℝ) ^ j * ((w - 1).choose j : ℝ) *
                  (Fintype.card F : ℝ) ^ (w - (n - k + 1) - j) := by
      intro W hW
      have hWcard : W.card = w := (Finset.mem_powersetCard.mp hW).2
      rw [card_filter_suppFinset_eq_of_isMDS hk1 hkn hMDS hdim (hWcard.symm ▸ hw_ge), hWcard]
    rw [Finset.sum_congr rfl hsum_each, Finset.sum_const, nsmul_eq_mul,
      Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, ← mul_assoc]

/-- Coordinatewise form of MacWilliams–Sloane Theorem 6 for `weightSpectrum`: for any `[n, k]_q`-MDS
code `C` ($1 \le k \le n$) and `i : Fin n`, `weightSpectrum (C : Set (Fin n → F)) i` equals
`mdsWeightLambda n k (Fintype.card F) (i.val + 1)`. -/
theorem weightSpectrum_eq_mdsWeightLambda_of_isMDS
    [Field F] [Fintype F] [DecidableEq F]
    {C : LinearCode F (Fin n)} {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ n) (hMDS : IsMDS C) (hdim : Module.finrank F C = k)
    (i : Fin n) :
    (weightSpectrum (C : Set (Fin n → F)) i : ℝ) =
      mdsWeightLambda n k (Fintype.card F) (i.val + 1) := by
  rw [weightSpectrum_apply]
  exact weightDistribution_eq_mdsWeightLambda_of_isMDS hk1 hkn hMDS hdim
    (Nat.succ_le_succ (Nat.zero_le _)) (Nat.succ_le_of_lt i.isLt)

/-! ### Section 3: Alternating sum $\theta(w)$, paired terms $t_j(w)$, Eq. (2.9), and positivity -/

/-- The normalized alternating sum
$$\theta(w) := \sum_{j=0}^{w - D} (-1)^j \binom{w - 1}{j} \frac{1}{q^j}$$
from the proof of Lemma 1(b) (Section 2, line 147). -/
def mdsWeightTheta (n k q w : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (w - (n - k + 1) + 1),
    (-1 : ℝ) ^ j * ((w - 1).choose j : ℝ) * (1 / (q : ℝ) ^ j)

/-- Defining equation for `mdsWeightTheta`. -/
theorem mdsWeightTheta_def (n k q w : ℕ) :
    mdsWeightTheta n k q w =
      ∑ j ∈ Finset.range (w - (n - k + 1) + 1),
        (-1 : ℝ) ^ j * ((w - 1).choose j : ℝ) * (1 / (q : ℝ) ^ j) := (rfl)

/-- The paired difference term
$$t_j(w) := \binom{w - 1}{j} \frac{1}{q^j} - \binom{w - 1}{j + 1} \frac{1}{q^{j + 1}}$$
in the regrouped expansion of $\theta(w)$ (Eq. (2.10), line 150). -/
def mdsWeightPairTerm (q w j : ℕ) : ℝ :=
  ((w - 1).choose j : ℝ) * (1 / (q : ℝ) ^ j) -
    ((w - 1).choose (j + 1) : ℝ) * (1 / (q : ℝ) ^ (j + 1))

/-- Defining equation for `mdsWeightPairTerm`. -/
theorem mdsWeightPairTerm_def (q w j : ℕ) :
    mdsWeightPairTerm q w j =
      ((w - 1).choose j : ℝ) * (1 / (q : ℝ) ^ j) -
        ((w - 1).choose (j + 1) : ℝ) * (1 / (q : ℝ) ^ (j + 1)) := (rfl)

/-- Factored representation of $\lambda_w$ in terms of $\theta(w)$ (Section 2, line 146):
for $n - k + 1 \le w \le n$ and $1 \le q$,
$$\lambda_w = \frac{\binom{n}{w} q^w}{q^{n - k}} \left(1 - \frac{1}{q}\right) \theta(w).$$ -/
theorem mdsWeightLambda_eq_mul_mdsWeightTheta {n k q w : ℕ}
    (hw1 : n - k + 1 ≤ w) (hwn : w ≤ n) (hq1 : 1 ≤ q) :
    mdsWeightLambda n k q w =
      ((n.choose w : ℝ) * (q : ℝ) ^ w / (q : ℝ) ^ (n - k)) *
        (1 - 1 / (q : ℝ)) * mdsWeightTheta n k q w := by
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [mdsWeightLambda_eq_of_mem hw1 hwn, mdsWeightTheta_def]
  have hq_sub : (q : ℝ) - 1 = (q : ℝ) * (1 - 1 / (q : ℝ)) := by
    rw [mul_sub, mul_one, mul_one_div_cancel hq0]
  have hpow_w : (q : ℝ) ^ w / (q : ℝ) ^ (n - k) = (q : ℝ) * (q : ℝ) ^ (w - (n - k + 1)) := by
    have hw_eq : w = (n - k) + (1 + (w - (n - k + 1))) := by omega
    conv_lhs => rw [hw_eq, pow_add, mul_div_cancel_left₀ _ (pow_ne_zero _ hq0), pow_add, pow_one]
  rw [mul_div_assoc, hpow_w, hq_sub]
  have hsum :
      (∑ j ∈ Finset.range (w - (n - k + 1) + 1),
        (-1 : ℝ) ^ j * ((w - 1).choose j : ℝ) * (q : ℝ) ^ (w - (n - k + 1) - j)) =
      (q : ℝ) ^ (w - (n - k + 1)) *
        ∑ j ∈ Finset.range (w - (n - k + 1) + 1),
          (-1 : ℝ) ^ j * ((w - 1).choose j : ℝ) * (1 / (q : ℝ) ^ j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    have hj_le : j ≤ w - (n - k + 1) := by omega
    have hpow_j : (q : ℝ) ^ (w - (n - k + 1)) * (1 / (q : ℝ) ^ j) =
        (q : ℝ) ^ (w - (n - k + 1) - j) := by
      have hsplit : w - (n - k + 1) = (w - (n - k + 1) - j) + j := (Nat.sub_add_cancel hj_le).symm
      conv_lhs =>
        rw [hsplit, pow_add, mul_assoc, mul_one_div_cancel (pow_ne_zero _ hq0), mul_one]
    rw [← hpow_j]
    ring
  rw [hsum]
  ring

/-- Nonnegativity of the paired terms $t_j(w) \ge 0$ when $w \le n \le q$ and $1 \le q$
(Section 2, line 152). -/
theorem mdsWeightPairTerm_nonneg {n q w j : ℕ}
    (hwn : w ≤ n) (hnq : n ≤ q) (hq1 : 1 ≤ q) :
    0 ≤ mdsWeightPairTerm q w j := by
  have hq_pos : 0 < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnat : (w - 1).choose (j + 1) ≤ (w - 1).choose j * q := by
    calc (w - 1).choose (j + 1)
        ≤ (w - 1).choose (j + 1) * (j + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos j)
      _ = (w - 1).choose j * (w - 1 - j) := Nat.choose_succ_right_eq (w - 1) j
      _ ≤ (w - 1).choose j * q :=
          Nat.mul_le_mul_left _ ((Nat.sub_le _ _).trans ((Nat.sub_le _ _).trans (hwn.trans hnq)))
  have hreal : ((w - 1).choose (j + 1) : ℝ) ≤ ((w - 1).choose j : ℝ) * (q : ℝ) := by
    exact_mod_cast hnat
  rw [mdsWeightPairTerm_def, sub_nonneg]
  have hpow_pos : 0 < (q : ℝ) ^ (j + 1) := pow_pos hq_pos (j + 1)
  have hpowj_ne : (q : ℝ) ^ j ≠ 0 := ne_of_gt (pow_pos hq_pos j)
  rw [mul_one_div, mul_one_div, div_le_iff₀ hpow_pos]
  have hrhs : ((w - 1).choose j : ℝ) / (q : ℝ) ^ j * (q : ℝ) ^ (j + 1) =
      ((w - 1).choose j : ℝ) * (q : ℝ) := by
    rw [pow_succ, ← mul_assoc, div_mul_cancel₀ _ hpowj_ne]
  rwa [hrhs]

/-! #### General alternating-sum bounds via paired terms -/

private lemma alternating_sum_even_le_zero (a : ℕ → ℝ)
    (hpair : ∀ j, 0 ≤ a j - a (j + 1)) (r : ℕ) :
    ∑ j ∈ Finset.range (2 * r + 1), (-1 : ℝ) ^ j * a j ≤ a 0 := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hstep : 2 * (r + 1) + 1 = (2 * r + 1) + 1 + 1 := by omega
    rw [hstep, Finset.sum_range_succ, Finset.sum_range_succ]
    have hodd : (-1 : ℝ) ^ (2 * r + 1) = -1 := by
      rw [pow_add, pow_mul, neg_one_sq, one_pow, pow_one, one_mul]
    have heven : (-1 : ℝ) ^ (2 * r + 1 + 1) = 1 := by
      rw [pow_succ, hodd, mul_neg_one, neg_neg]
    rw [hodd, heven]
    linarith [hpair (2 * r + 1)]

private lemma alternating_sum_le_zero (a : ℕ → ℝ)
    (ha : ∀ j, 0 ≤ a j) (hpair : ∀ j, 0 ≤ a j - a (j + 1)) (m : ℕ) :
    ∑ j ∈ Finset.range (m + 1), (-1 : ℝ) ^ j * a j ≤ a 0 := by
  rcases Nat.even_or_odd' m with ⟨r, rfl | rfl⟩
  · exact alternating_sum_even_le_zero a hpair r
  · rw [Finset.sum_range_succ]
    have hodd : (-1 : ℝ) ^ (2 * r + 1) = -1 := by
      rw [pow_add, pow_mul, neg_one_sq, one_pow, pow_one, one_mul]
    rw [hodd]
    linarith [alternating_sum_even_le_zero a hpair r, ha (2 * r + 1)]

private lemma le_alternating_sum_odd (a : ℕ → ℝ)
    (hpair : ∀ j, 0 ≤ a j - a (j + 1)) (r : ℕ) :
    a 0 - a 1 ≤ ∑ j ∈ Finset.range (2 * r + 1 + 1), (-1 : ℝ) ^ j * a j := by
  induction r with
  | zero =>
    simp [Finset.sum_range_succ]
  | succ r ih =>
    have hstep : 2 * (r + 1) + 1 + 1 = (2 * r + 1 + 1) + 1 + 1 := by omega
    rw [hstep, Finset.sum_range_succ, Finset.sum_range_succ]
    have heven : (-1 : ℝ) ^ (2 * r + 1 + 1) = 1 := by
      have : 2 * r + 1 + 1 = 2 * (r + 1) := by omega
      rw [this, pow_mul, neg_one_sq, one_pow]
    have hodd : (-1 : ℝ) ^ (2 * r + 1 + 1 + 1) = -1 := by
      rw [pow_succ, heven, one_mul]
    rw [heven, hodd]
    linarith [hpair (2 * r + 2)]

private lemma le_alternating_sum (a : ℕ → ℝ)
    (ha : ∀ j, 0 ≤ a j) (hpair : ∀ j, 0 ≤ a j - a (j + 1)) (m : ℕ) :
    a 0 - a 1 ≤ ∑ j ∈ Finset.range (m + 1), (-1 : ℝ) ^ j * a j := by
  rcases Nat.even_or_odd' m with ⟨r, rfl | rfl⟩
  · rcases r with _ | r
    · simp only [mul_zero, zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, one_mul,
        tsub_le_iff_right, le_add_iff_nonneg_right]
      exact ha 1
    · have hstep : 2 * (r + 1) + 1 = (2 * r + 1 + 1) + 1 := by omega
      rw [hstep, Finset.sum_range_succ]
      have heven : (-1 : ℝ) ^ (2 * r + 1 + 1) = 1 := by
        have : 2 * r + 1 + 1 = 2 * (r + 1) := by omega
        rw [this, pow_mul, neg_one_sq, one_pow]
      rw [heven]
      linarith [le_alternating_sum_odd a hpair r, ha (2 * r + 2)]
  · exact le_alternating_sum_odd a hpair r

/-- Upper bound $\theta(w) \le 1$ when $w \le n \le q$ and $1 \le q$ (Section 2, line 152). -/
theorem mdsWeightTheta_le_one {n k q w : ℕ}
    (hwn : w ≤ n) (hnq : n ≤ q) (hq1 : 1 ≤ q) :
    mdsWeightTheta n k q w ≤ 1 := by
  let a : ℕ → ℝ := fun j ↦ ((w - 1).choose j : ℝ) * (1 / (q : ℝ) ^ j)
  have ha0 : a 0 = 1 := by simp [a]
  have ha_nonneg : ∀ j, 0 ≤ a j := fun j ↦ by
    dsimp [a]
    positivity
  have hpair : ∀ j, 0 ≤ a j - a (j + 1) := fun j ↦
    mdsWeightPairTerm_nonneg hwn hnq hq1 (j := j)
  calc mdsWeightTheta n k q w
      = ∑ j ∈ Finset.range (w - (n - k + 1) + 1), (-1 : ℝ) ^ j * a j := by
          simp only [mdsWeightTheta_def, a, mul_assoc]
    _ ≤ a 0 := alternating_sum_le_zero a ha_nonneg hpair (w - (n - k + 1))
    _ = 1 := ha0

/-- Lower bound $1 - \frac{w - 1}{q} \le \theta(w)$ when $n - k + 1 \le w \le n \le q$ and
$1 \le q$ (Section 2, line 154). -/
theorem one_sub_div_le_mdsWeightTheta {n k q w : ℕ}
    (hw1 : n - k + 1 ≤ w) (hwn : w ≤ n) (hnq : n ≤ q) (hq1 : 1 ≤ q) :
    1 - ((w : ℝ) - 1) / (q : ℝ) ≤ mdsWeightTheta n k q w := by
  have hw_pos : 1 ≤ w := (Nat.le_add_left 1 (n - k)).trans hw1
  let a : ℕ → ℝ := fun j ↦ ((w - 1).choose j : ℝ) * (1 / (q : ℝ) ^ j)
  have ha0 : a 0 = 1 := by simp [a]
  have ha1 : a 1 = ((w : ℝ) - 1) / (q : ℝ) := by
    dsimp [a]
    rw [Nat.choose_one_right, Nat.cast_sub hw_pos, Nat.cast_one, pow_one, mul_one_div]
  have ha_nonneg : ∀ j, 0 ≤ a j := fun j ↦ by
    dsimp [a]
    positivity
  have hpair : ∀ j, 0 ≤ a j - a (j + 1) := fun j ↦
    mdsWeightPairTerm_nonneg hwn hnq hq1 (j := j)
  calc 1 - ((w : ℝ) - 1) / (q : ℝ)
      = a 0 - a 1 := by rw [ha0, ha1]
    _ ≤ ∑ j ∈ Finset.range (w - (n - k + 1) + 1), (-1 : ℝ) ^ j * a j :=
        le_alternating_sum a ha_nonneg hpair (w - (n - k + 1))
    _ = mdsWeightTheta n k q w := by
        simp only [mdsWeightTheta_def, a, mul_assoc]

/-- Combined two-sided bounds $1 - \frac{w - 1}{q} \le \theta(w) \le 1$ (Section 2,
lines 152–154). -/
theorem mdsWeightTheta_bounds {n k q w : ℕ}
    (hw1 : n - k + 1 ≤ w) (hwn : w ≤ n) (hnq : n ≤ q) (hq1 : 1 ≤ q) :
    1 - ((w : ℝ) - 1) / (q : ℝ) ≤ mdsWeightTheta n k q w ∧
      mdsWeightTheta n k q w ≤ 1 :=
  ⟨one_sub_div_le_mdsWeightTheta hw1 hwn hnq hq1, mdsWeightTheta_le_one hwn hnq hq1⟩

/-- **Normalized MDS weight bounds** (Eq. (2.9), ``, line 144):
for $n - k + 1 \le w \le n \le q$ and $1 \le q$,
$$\left(1 - \frac{1}{q}\right)\left(1 - \frac{w - 1}{q}\right) \le
  \frac{\lambda_w}{\binom{n}{w} q^w / q^{n - k}} \le 1 - \frac{1}{q}.$$ -/
theorem mdsWeightLambda_div_bounds {n k q w : ℕ}
    (hw1 : n - k + 1 ≤ w) (hwn : w ≤ n) (hnq : n ≤ q) (hq1 : 1 ≤ q) :
    (1 - 1 / (q : ℝ)) * (1 - ((w : ℝ) - 1) / (q : ℝ)) ≤
        mdsWeightLambda n k q w / ((n.choose w : ℝ) * (q : ℝ) ^ w / (q : ℝ) ^ (n - k)) ∧
      mdsWeightLambda n k q w / ((n.choose w : ℝ) * (q : ℝ) ^ w / (q : ℝ) ^ (n - k)) ≤
        1 - 1 / (q : ℝ) := by
  have hq_pos : 0 < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hchoose_pos : 0 < (n.choose w : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hwn)
  have hB_pos : 0 < (n.choose w : ℝ) * (q : ℝ) ^ w / (q : ℝ) ^ (n - k) :=
    div_pos (mul_pos hchoose_pos (pow_pos hq_pos w)) (pow_pos hq_pos (n - k))
  have hratio :
      mdsWeightLambda n k q w / ((n.choose w : ℝ) * (q : ℝ) ^ w / (q : ℝ) ^ (n - k)) =
        (1 - 1 / (q : ℝ)) * mdsWeightTheta n k q w := by
    rw [mdsWeightLambda_eq_mul_mdsWeightTheta hw1 hwn hq1, mul_assoc,
      mul_div_cancel_left₀ _ (ne_of_gt hB_pos)]
  rw [hratio]
  have h1q : 0 ≤ 1 - 1 / (q : ℝ) := by
    rw [sub_nonneg, div_le_iff₀ hq_pos, one_mul]
    exact_mod_cast hq1
  constructor
  · exact mul_le_mul_of_nonneg_left (one_sub_div_le_mdsWeightTheta hw1 hwn hnq hq1) h1q
  · simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (mdsWeightTheta_le_one hwn hnq hq1) h1q

/-- **Ezerman et al. positivity of the MDS weight spectrum** (Section 2, line 86):
when $n - k + 1 \le w \le n \le q$ and $2 \le q$, $\lambda_w > 0$. -/
theorem mdsWeightLambda_pos {n k q w : ℕ}
    (hw1 : n - k + 1 ≤ w) (hwn : w ≤ n) (hnq : n ≤ q) (hq2 : 2 ≤ q) :
    0 < mdsWeightLambda n k q w := by
  have hq1 : 1 ≤ q := by omega
  have hq_pos : 0 < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hchoose_pos : 0 < (n.choose w : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hwn)
  have hB_pos : 0 < (n.choose w : ℝ) * (q : ℝ) ^ w / (q : ℝ) ^ (n - k) :=
    div_pos (mul_pos hchoose_pos (pow_pos hq_pos w)) (pow_pos hq_pos (n - k))
  have h1q_pos : 0 < 1 - 1 / (q : ℝ) := by
    rw [sub_pos, div_lt_iff₀ hq_pos, one_mul]
    have : (1 : ℝ) < (2 : ℝ) := by norm_num
    exact this.trans_le (by exact_mod_cast hq2)
  have hwq_pos : 0 < 1 - ((w : ℝ) - 1) / (q : ℝ) := by
    rw [sub_pos, div_lt_iff₀ hq_pos, one_mul]
    have hw_le_q : (w : ℝ) ≤ (q : ℝ) := by exact_mod_cast hwn.trans hnq
    linarith
  have hlb := (mdsWeightLambda_div_bounds hw1 hwn hnq hq1).1
  have hdiv_pos :
      0 < mdsWeightLambda n k q w / ((n.choose w : ℝ) * (q : ℝ) ^ w / (q : ℝ) ^ (n - k)) :=
    (mul_pos h1q_pos hwq_pos).trans_le hlb
  exact (div_pos_iff_of_pos_right hB_pos).mp hdiv_pos

/-! ### Section 4: Expected weight count $\mu_w$, Eq. (2.11), and Lemma 1(b) -/

/-- The expected number of codewords of weight `w` in the random linear code $\mathcal{G}$
(Lemma 1(a), Eq. (2.5), ``, line 114):
$$\mu_w := \binom{n}{w} (q - 1)^w \frac{q^k - 1}{q^n}.$$ -/
def expectedWeightMu (n k q w : ℕ) : ℝ :=
  (n.choose w : ℝ) * ((q : ℝ) - 1) ^ w * (((q : ℝ) ^ k - 1) / (q : ℝ) ^ n)

/-- Defining equation for `expectedWeightMu`. -/
theorem expectedWeightMu_def (n k q w : ℕ) :
    expectedWeightMu n k q w =
      (n.choose w : ℝ) * ((q : ℝ) - 1) ^ w * (((q : ℝ) ^ k - 1) / (q : ℝ) ^ n) := (rfl)

/-- Factored representation of $\mu_w$ from the proof of Lemma 1(b) (Section 2, line 154):
for $k \le n$ and $1 \le q$,
$$\mu_w = \frac{\binom{n}{w} q^w}{q^{n - k}} \left(1 - \frac{1}{q}\right)^w
  \left(1 - \frac{1}{q^k}\right).$$ -/
theorem expectedWeightMu_eq_mul_one_sub {n k q w : ℕ}
    (hkn : k ≤ n) (hq1 : 1 ≤ q) :
    expectedWeightMu n k q w =
      ((n.choose w : ℝ) * (q : ℝ) ^ w / (q : ℝ) ^ (n - k)) *
        (1 - 1 / (q : ℝ)) ^ w * (1 - 1 / (q : ℝ) ^ k) := by
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hqk0 : (q : ℝ) ^ k ≠ 0 := pow_ne_zero k hq0
  have hq_sub : ((q : ℝ) - 1) ^ w = (q : ℝ) ^ w * (1 - 1 / (q : ℝ)) ^ w := by
    rw [← mul_pow, mul_sub, mul_one, mul_one_div_cancel hq0]
  have hqk_sub : (q : ℝ) ^ k - 1 = (q : ℝ) ^ k * (1 - 1 / (q : ℝ) ^ k) := by
    rw [mul_sub, mul_one, mul_one_div_cancel hqk0]
  have hqn_split : (q : ℝ) ^ n = (q : ℝ) ^ k * (q : ℝ) ^ (n - k) := by
    rw [← pow_add, Nat.add_sub_of_le hkn]
  rw [expectedWeightMu_def, hq_sub, hqk_sub, hqn_split,
    mul_div_mul_left _ _ hqk0]
  ring

/-- Positivity of the expected weight count $\mu_w > 0$ when $1 \le k$, $w \le n$, and $2 \le q$. -/
theorem expectedWeightMu_pos {n k q w : ℕ}
    (hk1 : 1 ≤ k) (hwn : w ≤ n) (hq2 : 2 ≤ q) :
    0 < expectedWeightMu n k q w := by
  rw [expectedWeightMu_def]
  have hchoose_pos : 0 < (n.choose w : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hwn)
  have hq_pos : 0 < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hqm1_pos : 0 < (q : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
    linarith
  have hqk_pos : 0 < (q : ℝ) ^ k - 1 := by
    have h2k : 2 ≤ q ^ k :=
      calc 2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk1
        _ ≤ q ^ k := Nat.pow_le_pow_left hq2 k
    have h2k' : (2 : ℝ) ≤ (q : ℝ) ^ k := by exact_mod_cast h2k
    linarith
  exact mul_pos (mul_pos hchoose_pos (pow_pos hqm1_pos w)) (div_pos hqk_pos (pow_pos hq_pos n))

private lemma one_sub_mul_le_one_sub_pow {x : ℝ} (hx1 : x ≤ 1) (w : ℕ) :
    1 - (w : ℝ) * x ≤ (1 - x) ^ w := by
  induction w with
  | zero => simp
  | succ w ih =>
    rw [pow_succ, Nat.cast_add, Nat.cast_one]
    have h1x : 0 ≤ 1 - x := sub_nonneg.mpr hx1
    have hmul : (1 - (w : ℝ) * x) * (1 - x) ≤ (1 - x) ^ w * (1 - x) :=
      mul_le_mul_of_nonneg_right ih h1x
    have hwx_nonneg : 0 ≤ (w : ℝ) * x ^ 2 := by positivity
    linarith

/-- **Normalized expected weight bounds** (Eq. (2.11), ``, lines 155–158):
for $1 \le k \le n$, $w \le n \le q$, and $1 \le q$,
$$\left(1 - \frac{1}{q}\right)\left(1 - \frac{w}{q}\right) \le
  \frac{\mu_w}{\binom{n}{w} q^w / q^{n - k}} \le 1.$$ -/
theorem expectedWeightMu_div_bounds {n k q w : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ n) (hwn : w ≤ n) (hnq : n ≤ q) (hq1 : 1 ≤ q) :
    (1 - 1 / (q : ℝ)) * (1 - (w : ℝ) / (q : ℝ)) ≤
        expectedWeightMu n k q w / ((n.choose w : ℝ) * (q : ℝ) ^ w / (q : ℝ) ^ (n - k)) ∧
      expectedWeightMu n k q w / ((n.choose w : ℝ) * (q : ℝ) ^ w / (q : ℝ) ^ (n - k)) ≤ 1 := by
  have hq_pos : 0 < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
  have hchoose_pos : 0 < (n.choose w : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hwn)
  have hB_pos : 0 < (n.choose w : ℝ) * (q : ℝ) ^ w / (q : ℝ) ^ (n - k) :=
    div_pos (mul_pos hchoose_pos (pow_pos hq_pos w)) (pow_pos hq_pos (n - k))
  have hratio :
      expectedWeightMu n k q w / ((n.choose w : ℝ) * (q : ℝ) ^ w / (q : ℝ) ^ (n - k)) =
        (1 - 1 / (q : ℝ)) ^ w * (1 - 1 / (q : ℝ) ^ k) := by
    rw [expectedWeightMu_eq_mul_one_sub hkn hq1, mul_assoc,
      mul_div_cancel_left₀ _ (ne_of_gt hB_pos)]
  rw [hratio]
  have hinv_nonneg : 0 ≤ 1 / (q : ℝ) := by positivity
  have hinv_le1 : 1 / (q : ℝ) ≤ 1 := div_le_one_of_le₀ hq_ge1 (le_of_lt hq_pos)
  have h1q_nonneg : 0 ≤ 1 - 1 / (q : ℝ) := sub_nonneg.mpr hinv_le1
  have h1q_le1 : 1 - 1 / (q : ℝ) ≤ 1 := sub_le_self 1 hinv_nonneg
  have hqk_ge_q : (q : ℝ) ≤ (q : ℝ) ^ k :=
    calc (q : ℝ) = (q : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (q : ℝ) ^ k := pow_le_pow_right₀ hq_ge1 hk1
  have h1qk_ge : 1 - 1 / (q : ℝ) ≤ 1 - 1 / (q : ℝ) ^ k := by
    have : 1 / (q : ℝ) ^ k ≤ 1 / (q : ℝ) :=
      one_div_le_one_div_of_le hq_pos hqk_ge_q
    linarith
  have h1qk_le1 : 1 - 1 / (q : ℝ) ^ k ≤ 1 := by
    have : 0 ≤ 1 / (q : ℝ) ^ k := by positivity
    linarith
  have hbern : 1 - (w : ℝ) / (q : ℝ) ≤ (1 - 1 / (q : ℝ)) ^ w := by
    simpa [div_eq_mul_inv] using one_sub_mul_le_one_sub_pow hinv_le1 w
  have hwq_nonneg : 0 ≤ 1 - (w : ℝ) / (q : ℝ) := by
    rw [sub_nonneg, div_le_iff₀ hq_pos, one_mul]
    exact_mod_cast hwn.trans hnq
  constructor
  · calc (1 - 1 / (q : ℝ)) * (1 - (w : ℝ) / (q : ℝ))
        ≤ (1 - 1 / (q : ℝ) ^ k) * (1 - 1 / (q : ℝ)) ^ w :=
          mul_le_mul h1qk_ge hbern hwq_nonneg (h1q_nonneg.trans h1qk_ge)
      _ = (1 - 1 / (q : ℝ)) ^ w * (1 - 1 / (q : ℝ) ^ k) := mul_comm _ _
  · have hpow_le1 : (1 - 1 / (q : ℝ)) ^ w ≤ 1 := pow_le_one₀ h1q_nonneg h1q_le1
    calc (1 - 1 / (q : ℝ)) ^ w * (1 - 1 / (q : ℝ) ^ k)
        ≤ 1 * 1 := mul_le_mul hpow_le1 h1qk_le1 (h1q_nonneg.trans h1qk_ge) zero_le_one
      _ = 1 := mul_one 1

/-- **Lemma 1(b), lower bound** (Eq. (2.6), ``, line 119):
for $1 \le k \le n$, $n - k + 1 \le w \le n \le q$, and $2 \le q$,
$$\left(1 - \frac{1}{q}\right)\left(1 - \frac{w - 1}{q}\right) \le \frac{\lambda_w}{\mu_w}.$$ -/
theorem le_mdsWeightLambda_div_expectedWeightMu {n k q w : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ n) (hw1 : n - k + 1 ≤ w) (hwn : w ≤ n)
    (hnq : n ≤ q) (hq2 : 2 ≤ q) :
    (1 - 1 / (q : ℝ)) * (1 - ((w : ℝ) - 1) / (q : ℝ)) ≤
      mdsWeightLambda n k q w / expectedWeightMu n k q w := by
  have hq1 : 1 ≤ q := by omega
  have hq_pos : 0 < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hchoose_pos : 0 < (n.choose w : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hwn)
  let B : ℝ := (n.choose w : ℝ) * (q : ℝ) ^ w / (q : ℝ) ^ (n - k)
  have hB_pos : 0 < B :=
    div_pos (mul_pos hchoose_pos (pow_pos hq_pos w)) (pow_pos hq_pos (n - k))
  have hmu_pos : 0 < expectedWeightMu n k q w := expectedWeightMu_pos hk1 hwn hq2
  have hlam_lb : (1 - 1 / (q : ℝ)) * (1 - ((w : ℝ) - 1) / (q : ℝ)) ≤
      mdsWeightLambda n k q w / B :=
    (mdsWeightLambda_div_bounds hw1 hwn hnq hq1).1
  have hmu_ub : expectedWeightMu n k q w / B ≤ 1 :=
    (expectedWeightMu_div_bounds hk1 hkn hwn hnq hq1).2
  have hmuB_le : expectedWeightMu n k q w ≤ B :=
    (div_le_one hB_pos).mp hmu_ub
  have hlam_nonneg : 0 ≤ mdsWeightLambda n k q w :=
    le_of_lt (mdsWeightLambda_pos hw1 hwn hnq hq2)
  exact hlam_lb.trans (div_le_div_of_nonneg_left hlam_nonneg hmu_pos hmuB_le)

/-- **Lemma 1(b), denominator-cleared upper bound** (Eq. (2.6), ``, line 119):
for $1 \le k \le n$, $n - k + 1 \le w \le n \le q$, and $2 \le q$,
$$\left(1 - \frac{w}{q}\right) \frac{\lambda_w}{\mu_w} \le 1.$$
This holds unconditionally even at the boundary $w = n = q$. -/
theorem mul_mdsWeightLambda_div_expectedWeightMu_le_one {n k q w : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ n) (hw1 : n - k + 1 ≤ w) (hwn : w ≤ n)
    (hnq : n ≤ q) (hq2 : 2 ≤ q) :
    (1 - (w : ℝ) / (q : ℝ)) * (mdsWeightLambda n k q w / expectedWeightMu n k q w) ≤ 1 := by
  have hq1 : 1 ≤ q := by omega
  have hq_pos : 0 < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hchoose_pos : 0 < (n.choose w : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hwn)
  let B : ℝ := (n.choose w : ℝ) * (q : ℝ) ^ w / (q : ℝ) ^ (n - k)
  have hB_pos : 0 < B :=
    div_pos (mul_pos hchoose_pos (pow_pos hq_pos w)) (pow_pos hq_pos (n - k))
  have hmu_pos : 0 < expectedWeightMu n k q w := expectedWeightMu_pos hk1 hwn hq2
  have hlam_ub : mdsWeightLambda n k q w ≤ (1 - 1 / (q : ℝ)) * B :=
    (div_le_iff₀ hB_pos).mp (mdsWeightLambda_div_bounds hw1 hwn hnq hq1).2
  have hmu_lb : (1 - 1 / (q : ℝ)) * (1 - (w : ℝ) / (q : ℝ)) * B ≤ expectedWeightMu n k q w :=
    (le_div_iff₀ hB_pos).mp (expectedWeightMu_div_bounds hk1 hkn hwn hnq hq1).1
  have hwq_nonneg : 0 ≤ 1 - (w : ℝ) / (q : ℝ) := by
    rw [sub_nonneg, div_le_iff₀ hq_pos, one_mul]
    exact_mod_cast hwn.trans hnq
  rw [← mul_div_assoc, div_le_one hmu_pos]
  calc (1 - (w : ℝ) / (q : ℝ)) * mdsWeightLambda n k q w
      ≤ (1 - (w : ℝ) / (q : ℝ)) * ((1 - 1 / (q : ℝ)) * B) :=
        mul_le_mul_of_nonneg_left hlam_ub hwq_nonneg
    _ = (1 - 1 / (q : ℝ)) * (1 - (w : ℝ) / (q : ℝ)) * B := by ring
    _ ≤ expectedWeightMu n k q w := hmu_lb

/-- **Lemma 1(b)** (Eq. (2.6), ``, lines 117–120):
for $1 \le k \le n$, $n - k + 1 \le w \le n \le q$, $2 \le q$, and $w < q$,
$$\left(1 - \frac{1}{q}\right)\left(1 - \frac{w - 1}{q}\right) \le
  \frac{\lambda_w}{\mu_w} \le \frac{1}{1 - w / q}.$$ -/
theorem mdsWeightLambda_div_expectedWeightMu_bounds {n k q w : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ n) (hw1 : n - k + 1 ≤ w) (hwn : w ≤ n)
    (hnq : n ≤ q) (hq2 : 2 ≤ q) (hwq : w < q) :
    (1 - 1 / (q : ℝ)) * (1 - ((w : ℝ) - 1) / (q : ℝ)) ≤
        mdsWeightLambda n k q w / expectedWeightMu n k q w ∧
      mdsWeightLambda n k q w / expectedWeightMu n k q w ≤
        1 / (1 - (w : ℝ) / (q : ℝ)) := by
  refine ⟨le_mdsWeightLambda_div_expectedWeightMu hk1 hkn hw1 hwn hnq hq2, ?_⟩
  have hq_pos : 0 < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hwq_pos : 0 < 1 - (w : ℝ) / (q : ℝ) := by
    rw [sub_pos, div_lt_iff₀ hq_pos, one_mul]
    exact_mod_cast hwq
  rw [le_div_iff₀ hwq_pos, mul_comm]
  exact mul_mdsWeightLambda_div_expectedWeightMu_le_one hk1 hkn hw1 hwn hnq hq2

end Papers.arxiv_2108_07651
