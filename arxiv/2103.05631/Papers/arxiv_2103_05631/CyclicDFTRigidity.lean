module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bohdan Kivva, "Improved upper bounds for
   the rigidity of Kronecker products", arXiv:2103.05631, https://arxiv.org/abs/2103.05631, DOI:
   https://doi.org/10.4230/LIPIcs.MFCS.2021.68. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_05631.DFTFactorizations

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Finset.Sort
import Papers.arxiv_2103_05631.NonUniformRigidity
import Papers.arxiv_2103_05631.SmoothShiftedPrimes

/-!
# Complex Row–Column Rigidity Upper Bound for Cyclic DFT Matrices

This module proves the Dvir–Liu (2020) complex row–column rigidity upper bound for arbitrary
cyclic discrete Fourier transform matrices `dftMatrix N` unconditionally under standard Lean axioms.

Combining:
1. Smooth shifted-prime products (`Papers.«arxiv-2103.05631».SmoothShiftedPrimes`), giving
   $k$ distinct primes $q_i \in (d/4, d]$ with balanced dyadic factorizations $q_i - 1 = a_i b_i$
   and product $M = \prod_i q_i \in [2N, 2 d N]$;
2. Good–Thomas CRT, Rader's prime-order circulant decomposition, one-step Cooley–Tukey
   factorization, and Bluestein's Toeplitz-to-circulant embedding
   (`Papers.«arxiv-2103.05631».DFTFactorizations`); and
3. Kivva's linear-gap Kronecker rigidity theorem (`rowColumnRigidity_piKronecker_linearGap_le` in
   `Papers.«arxiv-2103.05631».NonUniformRigidity`);

we obtain constants $C_0 \ge 1$ and $K_0 \ge 1$ such that whenever $0 < \varepsilon < 1/2$ and
$\log N \ge C_0 (1/\varepsilon)^{K_0}$,
$$R_{\mathbb{C}}^{rc}\!\left(F_N,
  \left\lfloor \frac{N}{\exp(\varepsilon^4 (\log N)^{1/(4 \cdot 10^7)})} \right\rfloor\right)
  \le N^{\varepsilon}.$$

## Main results

* `rowColumnRigidity_dftMatrix_of_large_log`: unconditional complex row–column rigidity upper bound
  for `dftMatrix N` in the large-`log N` regime.
-/

public section

namespace Papers.arxiv_2103_05631

open PaperLib
open scoped BigOperators Kronecker Matrix

/-! ### 1. Combinatorial, rank, and Kronecker splitting helpers -/

section KroneckerExpansion

private lemma rank_sum_le_dft {m n F : Type*} [Fintype n] [Field F]
    {ι : Type*} (s : Finset ι) (f : ι → Matrix m n F) :
    (∑ i ∈ s, f i).rank ≤ ∑ i ∈ s, (f i).rank := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (Matrix.rank_add_le _ _).trans (Nat.add_le_add_left ih _)

private lemma rowColumnRigidity_sum_le {m n F : Type*} [Fintype m] [Fintype n] [Field F]
    {ι : Type*} (s : Finset ι) (f : ι → Matrix m n F) (r : ι → ℕ) :
    rowColumnRigidity (∑ i ∈ s, f i) (∑ i ∈ s, r i) ≤
      ∑ i ∈ s, rowColumnRigidity (f i) (r i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact (rowColumnRigidity_eq_zero_of_rank_le (by simp)).le
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha]
      exact (rowColumnRigidity_add_le _ _ _ _).trans (Nat.add_le_add_left ih _)

private lemma piKronecker_add_dft {k : ℕ} {d : Fin k → ℕ} {R : Type*} [CommRing R]
    (A E : ∀ i : Fin k, Matrix (Fin (d i)) (Fin (d i)) R) :
    piKronecker (fun i ↦ A i + E i) =
      ∑ S : Finset (Fin k), piKronecker (fun i ↦ if i ∈ S then A i else E i) := by
  ext x y
  simp only [piKronecker_apply, Matrix.add_apply, Matrix.sum_apply]
  rw [Finset.prod_add, Finset.powerset_univ]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [← Finset.prod_sdiff (Finset.subset_univ S), mul_comm]
  congr 1
  · refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hnot : i ∉ S := (Finset.mem_sdiff.mp hi).2
    simp [hnot]
  · refine Finset.prod_congr rfl fun i hi ↦ ?_
    simp [hi]

private noncomputable def smallPrefixCyc {k t : ℕ} (S : Finset (Fin k)) (ht : t ≤ S.card) :
    Finset (Fin k) :=
  Finset.univ.map
    ⟨fun j : Fin t ↦ S.orderEmbOfFin rfl (Fin.castLE ht j),
      fun _ _ h ↦ Fin.castLE_injective ht ((S.orderEmbOfFin rfl).injective h)⟩

private lemma smallPrefixCyc_card {k t : ℕ} (S : Finset (Fin k)) (ht : t ≤ S.card) :
    (smallPrefixCyc S ht).card = t := by
  simp [smallPrefixCyc]

private lemma smallPrefixCyc_subset {k t : ℕ} (S : Finset (Fin k)) (ht : t ≤ S.card) :
    smallPrefixCyc S ht ⊆ S := by
  intro i hi
  dsimp only [smallPrefixCyc] at hi
  obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hi
  exact Finset.orderEmbOfFin_mem S rfl _

private lemma smallPrefixCyc_downward {k t : ℕ} (S : Finset (Fin k)) (ht : t ≤ S.card)
    (ht1 : 1 ≤ t) {i : Fin k} (hi : i ∈ S)
    (hS₀ : (smallPrefixCyc S ht).Nonempty :=
      Finset.card_pos.mp (by rw [smallPrefixCyc_card]; omega)) :
    i ≤ (smallPrefixCyc S ht).max' hS₀ → i ∈ smallPrefixCyc S ht := by
  intro himax
  have hmax_mem : (smallPrefixCyc S ht).max' hS₀ ∈ smallPrefixCyc S ht := Finset.max'_mem _ hS₀
  dsimp only [smallPrefixCyc] at hmax_mem
  obtain ⟨j₀, _, hj₀⟩ := Finset.mem_map.mp hmax_mem
  change (S.orderEmbOfFin rfl) (Fin.castLE ht j₀) = (smallPrefixCyc S ht).max' hS₀ at hj₀
  have hrange : i ∈ Set.range (S.orderEmbOfFin rfl) := by
    rw [Finset.range_orderEmbOfFin]
    exact hi
  obtain ⟨r, hr⟩ := hrange
  have hle_emb : S.orderEmbOfFin rfl r ≤ S.orderEmbOfFin rfl (Fin.castLE ht j₀) := by
    rw [hr, hj₀]
    exact himax
  have hle_fin : r ≤ Fin.castLE ht j₀ := (S.orderEmbOfFin rfl).le_iff_le.mp hle_emb
  have hr_lt : r.val < t := lt_of_le_of_lt hle_fin j₀.isLt
  dsimp only [smallPrefixCyc]
  refine Finset.mem_map.mpr ⟨⟨r.val, hr_lt⟩, Finset.mem_univ _, ?_⟩
  exact hr

private lemma smallPrefixCyc_union_eq {k t : ℕ} (S₀ : Finset (Fin k))
    (hcard : S₀.card = t) (ht1 : 1 ≤ t) (R : Finset (Fin k))
    (hR : ∀ j ∈ R, S₀.max' (Finset.card_pos.mp (by omega)) < j) :
    ∃ ht : t ≤ (S₀ ∪ R).card, smallPrefixCyc (S₀ ∪ R) ht = S₀ := by
  have hsub_le := Finset.card_le_card (Finset.subset_union_left (s₁ := S₀) (s₂ := R))
  have ht : t ≤ (S₀ ∪ R).card := by omega
  refine ⟨ht, ?_⟩
  set S₁ := smallPrefixCyc (S₀ ∪ R) ht
  have hS₀ : S₀.Nonempty := Finset.card_pos.mp (by omega)
  have hS₁ : S₁.Nonempty := Finset.card_pos.mp (by rw [smallPrefixCyc_card]; omega)
  set m₀ := S₀.max' hS₀
  set m₁ := S₁.max' hS₁
  rcases le_total m₀ m₁ with h01 | h10
  · refine (Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_)
      (by rw [smallPrefixCyc_card, hcard])).symm
    have hxm : x ≤ m₁ := (Finset.le_max' S₀ x hx).trans h01
    exact smallPrefixCyc_downward (S₀ ∪ R) ht ht1 (Finset.mem_union_left R hx) hS₁ hxm
  · refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) (by rw [smallPrefixCyc_card, hcard])
    have hx_mem : x ∈ S₀ ∪ R := smallPrefixCyc_subset (S₀ ∪ R) ht hx
    have hxm : x ≤ m₀ := (Finset.le_max' S₁ x hx).trans h10
    rcases Finset.mem_union.mp hx_mem with hx0 | hxR
    · exact hx0
    · exact absurd hxm (not_le.mpr (hR x hxR))

private lemma sum_filter_card_ge_cyc {k t : ℕ} (ht1 : 1 ≤ t) {M : Type*} [AddCommMonoid M]
    (f : Finset (Fin k) → M) :
    ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin k) ↦ t ≤ S.card), f S =
      ∑ S₀ ∈ Finset.univ.powersetCard t,
        ∑ R ∈ (Finset.univ.filter (fun i : Fin k ↦ ∀ x ∈ S₀, x < i)).powerset,
          f (S₀ ∪ R) := by
  classical
  set Big := Finset.univ.filter (fun S : Finset (Fin k) ↦ t ≤ S.card)
  set P := (Finset.univ : Finset (Fin k)).powersetCard t
  let g : Finset (Fin k) → Finset (Fin k) := fun S ↦
    if h : t ≤ S.card then smallPrefixCyc S h else ∅
  have hmaps : ∀ S ∈ Big, g S ∈ P := by
    intro S hS
    have ht : t ≤ S.card := (Finset.mem_filter.mp hS).2
    simp only [g, ht, ↓reduceDIte, P, Finset.mem_powersetCard, Finset.subset_univ, true_and]
    exact smallPrefixCyc_card S ht
  rw [← Finset.sum_fiberwise_of_maps_to hmaps f]
  refine Finset.sum_congr rfl fun S₀ hS₀P ↦ ?_
  have hcard : S₀.card = t := (Finset.mem_powersetCard.mp hS₀P).2
  have hS₀ : S₀.Nonempty := Finset.card_pos.mp (by omega)
  set U := Finset.univ.filter (fun i : Fin k ↦ ∀ x ∈ S₀, x < i)
  have hU_eq : U = Finset.univ.filter (fun i : Fin k ↦ S₀.max' hS₀ < i) := by
    ext i; simp [U, Finset.max'_lt_iff]
  have hfib : Big.filter (fun S ↦ g S = S₀) = U.powerset.image (fun R ↦ S₀ ∪ R) := by
    ext S
    simp only [Big, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_powerset, hU_eq]
    constructor
    · rintro ⟨ht, hg⟩
      simp only [g, ht, ↓reduceDIte] at hg
      have hS₁ : (smallPrefixCyc S ht).Nonempty :=
        Finset.card_pos.mp (by rw [smallPrefixCyc_card]; omega)
      refine ⟨S \ S₀, fun i hi ↦ ?_, ?_⟩
      · obtain ⟨hiS, hinot⟩ := Finset.mem_sdiff.mp hi
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, not_le.mp fun hle ↦ hinot ?_⟩
        rw [← hg]
        have hle' : i ≤ (smallPrefixCyc S ht).max' hS₁ := by simpa [hg] using hle
        exact smallPrefixCyc_downward S ht ht1 hiS hS₁ hle'
      · have hsub : S₀ ⊆ S := hg ▸ smallPrefixCyc_subset S ht
        exact Finset.union_sdiff_of_subset hsub
    · rintro ⟨R, hRU, rfl⟩
      have hR : ∀ j ∈ R, S₀.max' hS₀ < j := fun j hj ↦ (Finset.mem_filter.mp (hRU hj)).2
      obtain ⟨ht, hpre⟩ := smallPrefixCyc_union_eq S₀ hcard ht1 R hR
      exact ⟨ht, by simp only [g, ht, ↓reduceDIte, hpre]⟩
  rw [hfib, Finset.sum_image]
  intro R₁ hR₁ R₂ hR₂ heq
  dsimp only at heq
  rw [hU_eq] at hR₁ hR₂
  have hdisj1 : Disjoint S₀ R₁ := Finset.disjoint_left.mpr fun x hx0 hx1 ↦
    not_lt.mpr (Finset.le_max' S₀ x hx0)
      (Finset.mem_filter.mp ((Finset.mem_powerset.mp hR₁) hx1)).2
  have hdisj2 : Disjoint S₀ R₂ := Finset.disjoint_left.mpr fun x hx0 hx2 ↦
    not_lt.mpr (Finset.le_max' S₀ x hx0)
      (Finset.mem_filter.mp ((Finset.mem_powerset.mp hR₂) hx2)).2
  calc R₁ = (S₀ ∪ R₁) \ S₀ := (Finset.union_sdiff_cancel_left hdisj1).symm
    _ = (S₀ ∪ R₂) \ S₀ := by rw [heq]
    _ = R₂ := Finset.union_sdiff_cancel_left hdisj2

private noncomputable def upperCompleteCyc {k : ℕ} {d : Fin k → ℕ} {R : Type*} [Add R]
    (A E : ∀ i : Fin k, Matrix (Fin (d i)) (Fin (d i)) R)
    (S₀ : Finset (Fin k)) : ∀ i : Fin k, Matrix (Fin (d i)) (Fin (d i)) R :=
  fun i ↦ if hS₀ : S₀.Nonempty then
    if i ∈ S₀ then A i else if i ≤ S₀.max' hS₀ then E i else A i + E i
  else E i

private lemma sum_powerset_upper_piKronecker_cyc {k : ℕ} {d : Fin k → ℕ} {R : Type*}
    [CommSemiring R] (A E : ∀ i : Fin k, Matrix (Fin (d i)) (Fin (d i)) R)
    (S₀ : Finset (Fin k)) (hS₀ : S₀.Nonempty) :
    let U := Finset.univ.filter (fun i : Fin k ↦ ∀ x ∈ S₀, x < i)
    ∑ V ∈ U.powerset, piKronecker (fun i ↦ if i ∈ S₀ ∪ V then A i else E i) =
      piKronecker (upperCompleteCyc A E S₀) := by
  intro U
  set m₀ := S₀.max' hS₀
  have hU_eq : U = Finset.univ.filter (fun i : Fin k ↦ m₀ < i) := by
    ext i; simp [U, m₀]
  ext x y
  simp only [Matrix.sum_apply, piKronecker_apply, upperCompleteCyc, hS₀, ↓reduceDIte]
  let I_le := Finset.univ.filter (fun i : Fin k ↦ i ≤ m₀)
  have huniv_split : (Finset.univ : Finset (Fin k)) = I_le ∪ U := by
    ext i
    simp only [I_le, hU_eq, Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and,
      true_iff]
    exact le_or_gt i m₀
  have hdisj_le_U : Disjoint I_le U := Finset.disjoint_left.mpr fun i h1 h2 ↦
    not_lt.mpr (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp (hU_eq ▸ h2)).2
  have hS₀_sub : S₀ ⊆ I_le := fun i hi ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.le_max' S₀ i hi⟩
  have hS₀_disj_diff : Disjoint S₀ (I_le \ S₀) := disjoint_sdiff_self_right
  have hI_le_split : I_le = S₀ ∪ (I_le \ S₀) := (Finset.union_sdiff_of_subset hS₀_sub).symm
  have hterm : ∀ V ∈ U.powerset,
      (∏ i : Fin k, (if i ∈ S₀ ∪ V then A i else E i) (x i) (y i)) =
      ((∏ i ∈ S₀, A i (x i) (y i)) * (∏ i ∈ I_le \ S₀, E i (x i) (y i))) *
        (∏ i ∈ U, if i ∈ V then A i (x i) (y i) else E i (x i) (y i)) := by
    intro V hVU
    have hVU' : V ⊆ U := Finset.mem_powerset.mp hVU
    have hsplit : (∏ i : Fin k, (if i ∈ S₀ ∪ V then A i else E i) (x i) (y i)) =
        ((∏ i ∈ S₀, (if i ∈ S₀ ∪ V then A i else E i) (x i) (y i)) *
          (∏ i ∈ I_le \ S₀, (if i ∈ S₀ ∪ V then A i else E i) (x i) (y i))) *
          (∏ i ∈ U, (if i ∈ S₀ ∪ V then A i else E i) (x i) (y i)) := by
      rw [← Finset.prod_union hS₀_disj_diff, ← hI_le_split, ← Finset.prod_union hdisj_le_U,
        ← huniv_split]
    rw [hsplit]
    congr 1
    · congr 1
      · refine Finset.prod_congr rfl fun i hi ↦ ?_
        have hiU : i ∈ S₀ ∪ V := Finset.mem_union_left V hi
        simp [hiU]
      · refine Finset.prod_congr rfl fun i hi ↦ ?_
        obtain ⟨hi_le, hi_not0⟩ := Finset.mem_sdiff.mp hi
        have hi_notU : i ∉ U := fun hiU ↦
          not_lt.mpr (Finset.mem_filter.mp hi_le).2 (Finset.mem_filter.mp (hU_eq ▸ hiU)).2
        have hi_notV : i ∉ V := fun hiV ↦ hi_notU (hVU' hiV)
        have hi_not : i ∉ S₀ ∪ V := by simp [hi_not0, hi_notV]
        simp [hi_not]
    · refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hi_not0 : i ∉ S₀ := fun hi0 ↦
        not_lt.mpr (Finset.le_max' S₀ i hi0) (Finset.mem_filter.mp (hU_eq ▸ hi)).2
      by_cases hiV : i ∈ V
      · have hiU : i ∈ S₀ ∪ V := Finset.mem_union_right S₀ hiV
        simp [hiV, hiU]
      · have hi_not : i ∉ S₀ ∪ V := by simp [hi_not0, hiV]
        simp [hiV, hi_not]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hprod_U : (∑ V ∈ U.powerset, ∏ i ∈ U, if i ∈ V then A i (x i) (y i) else E i (x i) (y i)) =
      ∏ i ∈ U, (A i (x i) (y i) + E i (x i) (y i)) := by
    rw [Finset.prod_add]
    refine Finset.sum_congr rfl fun V hVU ↦ ?_
    have hVU' : V ⊆ U := Finset.mem_powerset.mp hVU
    rw [← Finset.prod_sdiff hVU', mul_comm]
    congr 1
    · refine Finset.prod_congr rfl fun i hi ↦ by simp [hi]
    · refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hnot : i ∉ V := (Finset.mem_sdiff.mp hi).2
      simp [hnot]
  rw [hprod_U]
  let f : Fin k → R := fun i ↦
    (if i ∈ S₀ then A i else if i ≤ m₀ then E i else A i + E i) (x i) (y i)
  have hrhs_split : (∏ i : Fin k, f i) =
      ((∏ i ∈ S₀, f i) * (∏ i ∈ I_le \ S₀, f i)) * (∏ i ∈ U, f i) := by
    rw [← Finset.prod_union hS₀_disj_diff, ← hI_le_split, ← Finset.prod_union hdisj_le_U,
      ← huniv_split]
  rw [hrhs_split]
  congr 1
  · congr 1
    · refine Finset.prod_congr rfl fun i hi ↦ by simp [f, hi]
    · refine Finset.prod_congr rfl fun i hi ↦ ?_
      obtain ⟨hi_le, hi_not0⟩ := Finset.mem_sdiff.mp hi
      have hle : i ≤ m₀ := (Finset.mem_filter.mp hi_le).2
      simp [f, hi_not0, hle]
  · refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hgt : m₀ < i := (Finset.mem_filter.mp (hU_eq ▸ hi)).2
    have hi_not0 : i ∉ S₀ := fun hi0 ↦ not_lt.mpr (Finset.le_max' S₀ i hi0) hgt
    have hi_not_le : ¬ i ≤ m₀ := not_le.mpr hgt
    simp [f, hi_not0, hi_not_le]

private lemma rowColumnRigidity_piKronecker_split_cyc {k : ℕ} (S : Finset (Fin k))
    (d : Fin k → ℕ) {F : Type*} [Field F]
    (M : ∀ i : Fin k, Matrix (Fin (d i)) (Fin (d i)) F) (r : ℕ) :
    let eS : Fin S.card ≃ { i : Fin k // i ∈ S } :=
      (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
    let eSc : Fin Sᶜ.card ≃ { i : Fin k // i ∈ Sᶜ } :=
      (Fintype.equivFinOfCardEq (Fintype.card_coe Sᶜ)).symm
    rowColumnRigidity (piKronecker M) r =
      rowColumnRigidity
        (piKronecker (fun u : Fin S.card ↦ M (eS u).1) ⊗ₖ
          piKronecker (fun v : Fin Sᶜ.card ↦ M (eSc v).1)) r := by
  intro eS eSc
  let e1 : TupleIndex d ≃
      ((i : { i : Fin k // i ∈ S }) → Fin (d i.1)) ×
        ((i : { i : Fin k // i ∉ S }) → Fin (d i.1)) :=
    Equiv.piEquivPiSubtypeProd (fun i : Fin k ↦ i ∈ S) (fun i ↦ Fin (d i))
  let e2 : { i : Fin k // i ∉ S } ≃ { i : Fin k // i ∈ Sᶜ } :=
    Equiv.subtypeEquivRight fun _ ↦ (Finset.mem_compl).symm
  let eTotal : TupleIndex d ≃
      TupleIndex (fun u : Fin S.card ↦ d (eS u).1) ×
        TupleIndex (fun v : Fin Sᶜ.card ↦ d (eSc v).1) :=
    e1.trans (Equiv.prodCongr
      (Equiv.piCongrLeft' (fun i : { i : Fin k // i ∈ S } ↦ Fin (d i.1)) eS.symm)
      (Equiv.piCongrLeft' (fun i : { i : Fin k // i ∉ S } ↦ Fin (d i.1)) (e2.trans eSc.symm)))
  have hreidx : Matrix.reindex eTotal eTotal (piKronecker M) =
      piKronecker (fun u : Fin S.card ↦ M (eS u).1) ⊗ₖ
        piKronecker (fun v : Fin Sᶜ.card ↦ M (eSc v).1) := by
    ext ⟨x1, x2⟩ ⟨y1, y2⟩
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, piKronecker_apply,
      Matrix.kroneckerMap_apply]
    set zx := eTotal.symm (x1, x2)
    set zy := eTotal.symm (y1, y2)
    have hzx : eTotal zx = (x1, x2) := eTotal.apply_symm_apply (x1, x2)
    have hzy : eTotal zy = (y1, y2) := eTotal.apply_symm_apply (y1, y2)
    simp only [eTotal, e1, e2, Equiv.trans_apply] at hzx hzy
    rw [← Finset.prod_mul_prod_compl S]
    congr 1
    · rw [← Finset.prod_attach S]
      refine (Equiv.prod_comp eS _).symm.trans (Finset.prod_congr rfl fun u _ ↦ ?_)
      have hx : zx (eS u).1 = x1 u := congrFun (congrArg Prod.fst hzx) u
      have hy : zy (eS u).1 = y1 u := congrFun (congrArg Prod.fst hzy) u
      rw [hx, hy]
    · rw [← Finset.prod_attach Sᶜ]
      refine (Equiv.prod_comp eSc _).symm.trans (Finset.prod_congr rfl fun v _ ↦ ?_)
      have hx : zx (eSc v).1 = x2 v := congrFun (congrArg Prod.snd hzx) v
      have hy : zy (eSc v).1 = y2 v := congrFun (congrArg Prod.snd hzy) v
      rw [hx, hy]
  rw [← hreidx, rowColumnRigidity_reindex]

private lemma card_filter_lt_le_pow {k s : ℕ} :
    ((Finset.univ.filter fun S : Finset (Fin k) ↦ S.card < s).card : ℝ) ≤
      ((k + 1 : ℕ) : ℝ) ^ s := by
  have hsub : Finset.univ.filter (fun S : Finset (Fin k) ↦ S.card < s) =
      (Finset.range s).biUnion (fun j ↦ (Finset.univ : Finset (Fin k)).powersetCard j) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_range,
      Finset.mem_powersetCard, Finset.subset_univ]
    constructor
    · intro hlt; exact ⟨S.card, hlt, rfl⟩
    · rintro ⟨j, hj, rfl⟩; exact hj
  have hcard_eq : (Finset.univ.filter fun S : Finset (Fin k) ↦ S.card < s).card =
      ∑ j ∈ Finset.range s, Nat.choose k j := by
    rw [hsub, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun j _ ↦ by simp
    · intro i _ j _ hij
      exact Finset.disjoint_left.mpr fun S hi hj ↦
        hij ((Finset.mem_powersetCard.mp hi).2.symm.trans (Finset.mem_powersetCard.mp hj).2)
  have hnat : ∑ j ∈ Finset.range s, Nat.choose k j ≤ (k + 1) ^ s := by
    rw [add_pow]
    refine (Finset.sum_le_sum fun j hj ↦ ?_).trans
      (Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.le_succ s)))
    have hch : Nat.choose k j ≤ k ^ j := by
      have h1 : k.descFactorial j = j.factorial * k.choose j :=
        Nat.descFactorial_eq_factorial_mul_choose k j
      have h2 : k.descFactorial j ≤ k ^ j := Nat.descFactorial_le_pow k j
      have h3 : 1 ≤ j.factorial := Nat.factorial_pos j
      nlinarith only [h1, h2, h3]
    have hsc : 1 ≤ s.choose j := Nat.choose_pos (Finset.mem_range.mp hj).le
    simp only [one_pow, mul_one]
    nlinarith only [hch, hsc]
  rw [hcard_eq]
  exact_mod_cast hnat

end KroneckerExpansion

/-! ### 2. Analytic helpers and linear-gap factor bound -/

section AnalyticHelpers

private lemma log_le_rpow_div_cyc {u α : ℝ} (hu : 0 < u) (hα : 0 < α) :
    Real.log u ≤ u ^ α / α := by
  rw [le_div_iff₀ hα, mul_comm, ← Real.log_rpow hu]
  linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hu α)]

private lemma exp_200_gt : (10 ^ 40 : ℝ) ≤ Real.exp 200 := by
  have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h200 : (2 : ℝ) ^ 200 ≤ Real.exp 200 := by
    rw [show (200 : ℝ) = (200 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) he 200
  have h10 : (10 : ℝ) ^ 40 ≤ (2 : ℝ) ^ 200 := by
    calc (10 : ℝ) ^ 40 ≤ ((2 : ℝ) ^ 5) ^ 40 := pow_le_pow_left₀ (by norm_num) (by norm_num) 40
      _ = (2 : ℝ) ^ 200 := by rw [← pow_mul]
  exact h10.trans h200

/-- Applying Kivva's `rowColumnRigidity_piKronecker_linearGap_le` to a subset of `m ≥ k / 2`
balanced factors `u j ∈ [D / 10, D]` with `D ≤ d^(1 - δ)` and `u j ≥ d^δ / 5`. -/
private lemma linearGap_factor_bound {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hKivva :
      ∀ {ε c : ℝ}, 0 < ε → ε ≤ 1 → 0 < c → c ≤ 1 →
        ∀ {D : ℕ}, 2 ≤ D →
        ∃ γ : ℝ,
          c₀ * (c * ε ^ 2 /
            ((D : ℝ) * Real.log D * Real.log (Real.exp 1 / c) *
              Real.log (Real.exp 1 / (c * ε)) ^ 2)) ≤ γ ∧
          0 < γ ∧
          ∀ {m : ℕ} {u : Fin m → ℕ},
            (∀ j : Fin m, c * (D : ℝ) ≤ (u j : ℝ) ∧ (u j : ℝ) ≤ (D : ℝ)) →
            ∀ (M : ∀ j : Fin m, Matrix (Fin (u j)) (Fin (u j)) ℂ),
              let P : ℝ := ∏ j : Fin m, (u j : ℝ)
              (D : ℝ) ^ (1 / γ) ≤ P →
              (rowColumnRigidity (piKronecker M) ⌊P ^ (1 - γ)⌋₊ : ℝ) ≤ P ^ ε)
    {ε X : ℝ} (hε0 : 0 < ε) (hε_half : ε < 1 / 2)
    (hX_exp : Real.exp (10 ^ 11 : ℝ) ≤ X)
    (hX_eps : (10 ^ 20 / c₀) * (1 / ε) ^ (5 : ℕ) ≤ X ^ ((1 : ℝ) / (8 * 10 ^ 7)))
    {d D m : ℕ} (hD2 : 2 ≤ D)
    (hd_lo : X ≤ (d : ℝ))
    (hd_hi : (d : ℝ) ≤ X ^ (1 + (1 : ℝ) / (4 * 10 ^ 7)))
    (hD_le : (D : ℝ) ≤ (d : ℝ) ^ (1 - (1 : ℝ) / 10 ^ 7))
    (hm_ge : X / (8 * Real.log X) ≤ (m : ℝ))
    {u : Fin m → ℕ}
    (hu_b : ∀ j : Fin m, (D : ℝ) / 10 ≤ (u j : ℝ) ∧ u j ≤ D)
    (hu_lb : ∀ j : Fin m, (d : ℝ) ^ ((1 : ℝ) / 10 ^ 7) / 5 ≤ (u j : ℝ))
    (M : ∀ j : Fin m, Matrix (Fin (u j)) (Fin (u j)) ℂ) :
    let δ : ℝ := (1 : ℝ) / 10 ^ 7
    let P : ℝ := ∏ j : Fin m, (u j : ℝ)
    ∃ r_u : ℕ,
      (r_u : ℝ) ≤ P * Real.exp (-4 * X ^ (3 * δ / 8)) ∧
      (rowColumnRigidity (piKronecker M) r_u : ℝ) ≤ P ^ (ε / 32) := by
  intro δ P
  have hX_pos : 0 < X := lt_of_lt_of_le (Real.exp_pos _) hX_exp
  have hX_ge1 : 1 ≤ X := (Real.one_le_exp (by norm_num)).trans hX_exp
  have hlogX_ge : (10 ^ 11 : ℝ) ≤ Real.log X := by
    rw [← Real.log_exp (10 ^ 11 : ℝ)]
    exact Real.log_le_log (Real.exp_pos _) hX_exp
  have hlogX_pos : 0 < Real.log X := by linarith only [hlogX_ge]
  have hd_pos : 0 < (d : ℝ) := lt_of_lt_of_le hX_pos hd_lo
  have hD_pos : 0 < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
  have hlogD_le : Real.log (D : ℝ) ≤ 2 * Real.log X := by
    have hD_le_X2 : (D : ℝ) ≤ X ^ (2 : ℕ) := by
      have h1 : (D : ℝ) ≤ (d : ℝ) := by
        have hle : (d : ℝ) ^ (1 - (1 : ℝ) / 10 ^ 7) ≤ (d : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (hX_ge1.trans hd_lo) (by norm_num)
        rw [Real.rpow_one] at hle
        exact hD_le.trans hle
      have h2 : (d : ℝ) ≤ X ^ (2 : ℝ) := hd_hi.trans
        (Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num))
      rw [Real.rpow_two] at h2
      exact h1.trans h2
    calc Real.log (D : ℝ) ≤ Real.log (X ^ (2 : ℕ)) := Real.log_le_log hD_pos hD_le_X2
      _ = 2 * Real.log X := by rw [Real.log_pow]; norm_num
  have h2logX_le : 2 * Real.log X ≤ X ^ (δ / 8) := by
    have h1 := log_le_rpow_div_cyc hX_pos (by dsimp only [δ]; norm_num : 0 < δ / 16)
    have h2 : (32 * 10 ^ 7 : ℝ) ≤ X ^ (δ / 16) := by
      have he : Real.exp 200 ≤ X ^ (δ / 16) := by
        rw [Real.rpow_def_of_pos hX_pos]
        exact Real.exp_le_exp.mpr (by dsimp only [δ]; linarith only [hlogX_ge])
      linarith only [he, exp_200_gt]
    have hprod : 2 * (X ^ (δ / 16) / (δ / 16)) = (32 * 10 ^ 7 : ℝ) * X ^ (δ / 16) := by
      dsimp only [δ]; ring
    calc 2 * Real.log X ≤ 2 * (X ^ (δ / 16) / (δ / 16)) := by linarith only [h1]
      _ = (32 * 10 ^ 7 : ℝ) * X ^ (δ / 16) := hprod
      _ ≤ X ^ (δ / 16) * X ^ (δ / 16) :=
          mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hX_pos.le _)
      _ = X ^ (δ / 8) := by rw [← Real.rpow_add hX_pos]; congr 1; ring
  have hDlogD_le : (D : ℝ) * Real.log (D : ℝ) ≤ X ^ (1 - δ / 2) := by
    have hD_rpow : (D : ℝ) ≤ X ^ (1 - 3 * δ / 4) := by
      calc (D : ℝ) ≤ (d : ℝ) ^ (1 - δ) := hD_le
        _ ≤ (X ^ (1 + δ / 4)) ^ (1 - δ) :=
            Real.rpow_le_rpow hd_pos.le (by convert hd_hi using 2; dsimp only [δ]; ring)
              (by dsimp only [δ]; norm_num)
        _ = X ^ ((1 + δ / 4) * (1 - δ)) := (Real.rpow_mul hX_pos.le _ _).symm
        _ ≤ X ^ (1 - 3 * δ / 4) :=
            Real.rpow_le_rpow_of_exponent_le hX_ge1 (by dsimp only [δ]; norm_num)
    have hlogD_le_rpow : Real.log (D : ℝ) ≤ X ^ (δ / 4) :=
      (hlogD_le.trans h2logX_le).trans
        (Real.rpow_le_rpow_of_exponent_le hX_ge1 (by dsimp only [δ]; norm_num))
    calc (D : ℝ) * Real.log (D : ℝ)
        ≤ X ^ (1 - 3 * δ / 4) * X ^ (δ / 4) :=
          mul_le_mul hD_rpow hlogD_le_rpow (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ D)))
            (by positivity)
      _ = X ^ (1 - δ / 2) := by rw [← Real.rpow_add hX_pos]; congr 1; ring
  -- Apply Kivva's Corollary 5.2 at ε' = ε / 32, c = 1 / 10
  obtain ⟨γ, hγ_lb, hγ_pos, hγ_bound⟩ := hKivva
    (ε := ε / 32) (c := 1 / 10) (by positivity) (by linarith only [hε_half])
    (by norm_num) (by norm_num) hD2
  have hγ_simp : (c₀ / 10 ^ 11) * ε ^ (4 : ℕ) / ((D : ℝ) * Real.log (D : ℝ)) ≤ γ := by
    refine le_trans ?_ hγ_lb
    have hlog10e : Real.log (Real.exp 1 / (1 / 10 : ℝ)) ≤ 4 := by
      have h10 : Real.exp 1 / (1 / 10 : ℝ) ≤ Real.exp 4 := by
        have h3 : (10 : ℝ) ≤ Real.exp 3 := by
          have he : (25 / 10 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
          rw [show (3 : ℝ) = (3 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
          calc (10 : ℝ) ≤ (25 / 10 : ℝ) ^ 3 := by norm_num
            _ ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) he 3
        rw [show (4 : ℝ) = 1 + 3 by norm_num, Real.exp_add]
        have he1 := Real.exp_pos 1
        nlinarith only [h3, he1]
      calc Real.log (Real.exp 1 / (1 / 10 : ℝ)) ≤ Real.log (Real.exp 4) :=
            Real.log_le_log (by positivity) h10
        _ = 4 := Real.log_exp 4
    have hlog_eps : Real.log (Real.exp 1 / ((1 / 10 : ℝ) * (ε / 32))) ≤ 1000 / ε := by
      have h1 := Real.log_le_sub_one_of_pos
        (by positivity : 0 < Real.exp 1 / ((1 / 10 : ℝ) * (ε / 32)))
      have he3 : Real.exp 1 ≤ 3 := by linarith only [Real.exp_one_lt_d9]
      have h2 : Real.exp 1 / ((1 / 10 : ℝ) * (ε / 32)) ≤ 1000 / ε := by
        rw [div_le_div_iff₀ (by positivity) hε0]
        nlinarith only [he3, hε0]
      linarith only [h1, h2]
    have hlogD_pos : 0 < Real.log (D : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < D))
    have hlog10e_pos : 0 < Real.log (Real.exp 1 / (1 / 10 : ℝ)) :=
      Real.log_pos (by
        rw [one_lt_div (by norm_num)]
        linarith only [Real.exp_one_gt_d9])
    have hlog_eps_pos : 0 < Real.log (Real.exp 1 / ((1 / 10 : ℝ) * (ε / 32))) :=
      Real.log_pos (by
        rw [one_lt_div (by positivity)]
        have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
        nlinarith only [he2, hε_half])
    have hden_le : Real.log (Real.exp 1 / (1 / 10 : ℝ)) *
        Real.log (Real.exp 1 / ((1 / 10 : ℝ) * (ε / 32))) ^ 2 ≤ 4 * (1000 / ε) ^ 2 :=
      mul_le_mul hlog10e (pow_le_pow_left₀ hlog_eps_pos.le hlog_eps 2)
        (sq_nonneg _) (by norm_num)
    have hfrac : (1 / 10 ^ 11 : ℝ) * ε ^ (4 : ℕ) / ((D : ℝ) * Real.log (D : ℝ)) ≤
        (1 / 10 : ℝ) * (ε / 32) ^ 2 /
          ((D : ℝ) * Real.log (D : ℝ) * Real.log (Real.exp 1 / (1 / 10 : ℝ)) *
            Real.log (Real.exp 1 / ((1 / 10 : ℝ) * (ε / 32))) ^ 2) := by
      have h1 : (1 / 10 : ℝ) * (ε / 32) ^ 2 /
            ((D : ℝ) * Real.log (D : ℝ) * (4 * (1000 / ε) ^ 2)) ≤
          (1 / 10 : ℝ) * (ε / 32) ^ 2 /
            ((D : ℝ) * Real.log (D : ℝ) * Real.log (Real.exp 1 / (1 / 10 : ℝ)) *
              Real.log (Real.exp 1 / ((1 / 10 : ℝ) * (ε / 32))) ^ 2) := by
        refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
        rw [mul_assoc ((D : ℝ) * Real.log (D : ℝ))]
        exact mul_le_mul_of_nonneg_left hden_le (by positivity)
      refine le_trans ?_ h1
      have hid : (1 / 10 : ℝ) * (ε / 32) ^ 2 /
          ((D : ℝ) * Real.log (D : ℝ) * (4 * (1000 / ε) ^ 2)) =
          (1 / (4096 * 10 ^ 7) : ℝ) * ε ^ (4 : ℕ) / ((D : ℝ) * Real.log (D : ℝ)) := by
        field_simp [hε0.ne', hD_pos.ne', hlogD_pos.ne']
        ring
      rw [hid]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    calc (c₀ / 10 ^ 11) * ε ^ (4 : ℕ) / ((D : ℝ) * Real.log (D : ℝ))
        = c₀ * ((1 / 10 ^ 11 : ℝ) * ε ^ (4 : ℕ) / ((D : ℝ) * Real.log (D : ℝ))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hfrac hc₀.le
  have hγ_X : (c₀ / 10 ^ 11) * ε ^ (4 : ℕ) / X ^ (1 - δ / 2) ≤ γ :=
    (div_le_div_of_nonneg_left (by positivity)
      (mul_pos hD_pos (Real.log_pos (by exact_mod_cast (by omega : 1 < D)))) hDlogD_le).trans
      hγ_simp
  -- Lower bound log P ≥ (δ / 16) * X
  have hu_pos : ∀ j : Fin m, (0 : ℝ) < (u j : ℝ) := fun j ↦ by
    have h1 := hu_lb j
    have hpos : (0 : ℝ) < (d : ℝ) ^ δ / 5 := by positivity
    linarith only [h1, hpos]
  have hP_pos : 0 < P := Finset.prod_pos fun j _ ↦ hu_pos j
  have hlogP_ge : (δ / 16) * X ≤ Real.log P := by
    have hterm : ∀ j : Fin m, (δ / 2) * Real.log X ≤ Real.log (u j : ℝ) := by
      intro j
      have hu_X : X ^ δ / 5 ≤ (u j : ℝ) :=
        (div_le_div_of_nonneg_right
          (Real.rpow_le_rpow hX_pos.le hd_lo (by dsimp only [δ]; norm_num))
          (by norm_num)).trans (hu_lb j)
      have hlog5 : Real.log 5 ≤ (δ / 2) * Real.log X := by
        have h1 : Real.log 5 ≤ 5 := by
          linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5)]
        have h2 : (5 : ℝ) ≤ (δ / 2) * Real.log X := by dsimp only [δ]; linarith only [hlogX_ge]
        linarith only [h1, h2]
      calc (δ / 2) * Real.log X ≤ δ * Real.log X - Real.log 5 := by linarith only [hlog5]
        _ = Real.log (X ^ δ / 5) := by
            rw [Real.log_div (by positivity) (by norm_num), Real.log_rpow hX_pos]
        _ ≤ Real.log (u j : ℝ) := Real.log_le_log (by positivity) hu_X
    rw [show Real.log P = ∑ j : Fin m, Real.log (u j : ℝ) from
      Real.log_prod fun j _ ↦ (hu_pos j).ne']
    have hsum : (m : ℝ) * ((δ / 2) * Real.log X) ≤ ∑ j : Fin m, Real.log (u j : ℝ) := by
      calc (m : ℝ) * ((δ / 2) * Real.log X)
          = ∑ _j : Fin m, (δ / 2) * Real.log X := by simp
        _ ≤ ∑ j : Fin m, Real.log (u j : ℝ) := Finset.sum_le_sum fun j _ ↦ hterm j
    have hm_mul : (δ / 16) * X ≤ (m : ℝ) * ((δ / 2) * Real.log X) := by
      have h1 := mul_le_mul_of_nonneg_right hm_ge (by dsimp only [δ]; positivity : 0 ≤
        (δ / 2) * Real.log X)
      have h2 : X / (8 * Real.log X) * ((δ / 2) * Real.log X) = (δ / 16) * X := by
        field_simp [hlogX_pos.ne']; ring
      linarith only [h1, h2]
    exact hm_mul.trans hsum
  -- Verify γ * log P ≥ 4 * X^(3 δ / 8)
  have hγlogP_ge : 4 * X ^ (3 * δ / 8) ≤ γ * Real.log P := by
    have h1 : ((c₀ / 10 ^ 11) * ε ^ (4 : ℕ) / X ^ (1 - δ / 2)) * ((δ / 16) * X) ≤ γ * Real.log P :=
      mul_le_mul hγ_X hlogP_ge (by positivity) hγ_pos.le
    have h2 : ((c₀ / 10 ^ 11) * ε ^ (4 : ℕ) / X ^ (1 - δ / 2)) * ((δ / 16) * X) =
        (c₀ * δ / (16 * 10 ^ 11)) * ε ^ (4 : ℕ) * X ^ (δ / 2) := by
      have hX_split : X / X ^ (1 - δ / 2) = X ^ (δ / 2) := by
        rw [div_eq_iff (Real.rpow_pos_of_pos hX_pos _).ne', ← Real.rpow_add hX_pos]
        norm_num
      calc ((c₀ / 10 ^ 11) * ε ^ (4 : ℕ) / X ^ (1 - δ / 2)) * ((δ / 16) * X)
          = (c₀ * δ / (16 * 10 ^ 11)) * ε ^ (4 : ℕ) * (X / X ^ (1 - δ / 2)) := by ring
        _ = (c₀ * δ / (16 * 10 ^ 11)) * ε ^ (4 : ℕ) * X ^ (δ / 2) := by rw [hX_split]
    have hX_split2 : X ^ (δ / 2) = X ^ (δ / 8) * X ^ (3 * δ / 8) := by
      rw [← Real.rpow_add hX_pos]; congr 1; ring
    have hcoef : (4 : ℝ) ≤ (c₀ * δ / (16 * 10 ^ 11)) * ε ^ (4 : ℕ) * X ^ (δ / 8) := by
      have hX_e4 : (10 ^ 20 / c₀) * (1 / ε) ^ (4 : ℕ) ≤ X ^ (δ / 8) := by
        have h1ε : (1 : ℝ) ≤ 1 / ε := (one_le_div hε0).mpr (by linarith only [hε_half])
        have hpow : (1 / ε) ^ (4 : ℕ) ≤ (1 / ε) ^ (5 : ℕ) :=
          pow_le_pow_right₀ h1ε (by norm_num)
        exact (mul_le_mul_of_nonneg_left hpow (by positivity)).trans
          (by convert hX_eps using 2; dsimp only [δ]; ring)
      have hmul := mul_le_mul_of_nonneg_left hX_e4
        (by positivity : 0 ≤ (c₀ * δ / (16 * 10 ^ 11)) * ε ^ (4 : ℕ))
      have hcancel : (c₀ * δ / (16 * 10 ^ 11)) * ε ^ (4 : ℕ) *
          ((10 ^ 20 / c₀) * (1 / ε) ^ (4 : ℕ)) = 100 / 16 := by
        dsimp only [δ]
        field_simp [hc₀.ne', hε0.ne']
        norm_num
      linarith only [hmul, hcancel]
    calc 4 * X ^ (3 * δ / 8)
        ≤ ((c₀ * δ / (16 * 10 ^ 11)) * ε ^ (4 : ℕ) * X ^ (δ / 8)) * X ^ (3 * δ / 8) :=
          mul_le_mul_of_nonneg_right hcoef (by positivity)
      _ = (c₀ * δ / (16 * 10 ^ 11)) * ε ^ (4 : ℕ) * X ^ (δ / 2) := by rw [hX_split2]; ring
      _ ≤ γ * Real.log P := by linarith only [h1, h2]
  -- Verify threshold D ^ (1 / γ) ≤ P, i.e., Real.log D ≤ γ * Real.log P
  have hthresh : (D : ℝ) ^ (1 / γ) ≤ P := by
    rw [Real.rpow_def_of_pos hD_pos, ← Real.exp_log hP_pos, Real.exp_le_exp]
    have hlogD_lt : Real.log (D : ℝ) ≤ 4 * X ^ (3 * δ / 8) := by
      calc Real.log (D : ℝ) ≤ 2 * Real.log X := hlogD_le
        _ ≤ X ^ (δ / 8) := h2logX_le
        _ ≤ X ^ (3 * δ / 8) :=
            Real.rpow_le_rpow_of_exponent_le hX_ge1 (by dsimp only [δ]; norm_num)
        _ ≤ 4 * X ^ (3 * δ / 8) := by linarith [Real.rpow_pos_of_pos hX_pos (3 * δ / 8)]
    have hle : Real.log (D : ℝ) ≤ γ * Real.log P := hlogD_lt.trans hγlogP_ge
    rw [mul_one_div, div_le_iff₀ hγ_pos]
    linarith only [hle]
  have hu_kivva : ∀ j : Fin m, (1 / 10 : ℝ) * (D : ℝ) ≤ (u j : ℝ) ∧ (u j : ℝ) ≤ (D : ℝ) :=
    fun j ↦ ⟨by linarith only [(hu_b j).1], by exact_mod_cast (hu_b j).2⟩
  refine ⟨⌊P ^ (1 - γ)⌋₊, ?_, hγ_bound hu_kivva M hthresh⟩
  calc (⌊P ^ (1 - γ)⌋₊ : ℝ) ≤ P ^ (1 - γ) := Nat.floor_le (by positivity)
    _ = P * P ^ (-γ) := by
        rw [show (1 : ℝ) - γ = 1 + -γ by ring, Real.rpow_add hP_pos, Real.rpow_one]
    _ = P * Real.exp (-(γ * Real.log P)) := by
        rw [Real.rpow_def_of_pos hP_pos]; congr 2; ring
    _ ≤ P * Real.exp (-4 * X ^ (3 * δ / 8)) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hP_pos.le
        linarith only [hγlogP_ge]

end AnalyticHelpers

/-! ### 3. Main cyclic DFT row–column rigidity theorem -/

section MainDFTBound

private lemma dftMatrixFin_reindex_finCongr {m n : ℕ} (h : m = n) :
    Matrix.reindex (finCongr h) (finCongr h) (dftMatrixFin m) = dftMatrixFin n := by
  subst h
  ext i j
  simp [Matrix.reindex_apply]

private lemma rader_low_term_rigidity {k : ℕ} {q a b : Fin k → ℕ}
    [∀ i, NeZero (a i)] [∀ i, NeZero (b i)]
    (hfac : ∀ i : Fin k, q i - 1 = a i * b i)
    (fRow fCol : ∀ i : Fin k, Fin (q i - 1) ↪ Fin (q i))
    (w : ∀ i : Fin k, ZMod (q i - 1) → ℂ)
    (S : Finset (Fin k))
    (rA rB : ℕ) :
    let eSc : Fin Sᶜ.card ≃ { i : Fin k // i ∈ Sᶜ } :=
      (Fintype.equivFinOfCardEq (Fintype.card_coe Sᶜ)).symm
    let aS : Fin Sᶜ.card → ℕ := fun v ↦ a (eSc v).1
    let bS : Fin Sᶜ.card → ℕ := fun v ↦ b (eSc v).1
    rowColumnRigidity
        (piKronecker fun i : Fin k ↦
          if i ∈ S then raderBorder (q i)
          else zeroPadMatrix (fRow i) (fCol i)
            (@circulantFin (q i -
              1) ⟨by rw [hfac i]; exact Nat.mul_ne_zero (NeZero.ne _) (NeZero.ne _)⟩ (w i)))
        (2 * (rA * (∏ v : Fin Sᶜ.card, bS v) + rB * (∏ v : Fin Sᶜ.card, aS v)) *
          (∏ i ∈ S, q i)) ≤
      (∏ i ∈ S, q i) *
        (rowColumnRigidity (piKronecker fun v : Fin Sᶜ.card ↦ dftMatrixFin (aS v)) rA *
          rowColumnRigidity (piKronecker fun v : Fin Sᶜ.card ↦ dftMatrixFin (bS v)) rB) ^ 2 := by
  intro eSc aS bS
  have hq1_nz : ∀ i : Fin k, NeZero (q i - 1) := fun i ↦
    ⟨by rw [hfac i]; exact Nat.mul_ne_zero (NeZero.ne _) (NeZero.ne _)⟩
  let C : ∀ i : Fin k, Matrix (Fin (q i)) (Fin (q i)) ℂ := fun i ↦
    zeroPadMatrix (fRow i) (fCol i) (@circulantFin (q i - 1) (hq1_nz i) (w i))
  let eS : Fin S.card ≃ { i : Fin k // i ∈ S } :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  rw [rowColumnRigidity_piKronecker_split_cyc S q
    (fun i ↦ if i ∈ S then raderBorder (q i) else C i)]
  let L_S := piKronecker fun u : Fin S.card ↦
    (if (eS u).1 ∈ S then raderBorder (q (eS u).1) else C (eS u).1)
  let M_S := piKronecker fun v : Fin Sᶜ.card ↦
    (if (eSc v).1 ∈ S then raderBorder (q (eSc v).1) else C (eSc v).1)
  have hcardL : Fintype.card (TupleIndex fun u : Fin S.card ↦ q (eS u).1) = ∏ i ∈ S, q i := by
    simp only [Fintype.card_pi, Fintype.card_fin]
    rw [← Finset.prod_attach S]
    exact Equiv.prod_comp eS (fun x : { i : Fin k // i ∈ S } ↦ q x.1)
  have hkr : rowColumnRigidity (L_S ⊗ₖ M_S)
      (2 * (rA * (∏ v : Fin Sᶜ.card, bS v) + rB * (∏ v : Fin Sᶜ.card, aS v)) * (∏ i ∈ S, q i)) ≤
      rowColumnRigidity L_S 0 *
        rowColumnRigidity M_S
          (2 * (rA * (∏ v : Fin Sᶜ.card, bS v) + rB * (∏ v : Fin Sᶜ.card, aS v))) := by
    have h := rowColumnRigidity_kronecker_le L_S M_S 0
      (2 * (rA * (∏ v : Fin Sᶜ.card, bS v) + rB * (∏ v : Fin Sᶜ.card, aS v)))
    rw [zero_mul, zero_add, hcardL] at h
    exact h
  have hL_le : rowColumnRigidity L_S 0 ≤ ∏ i ∈ S, q i :=
    (rowColumnRigidity_le_card L_S 0).trans (by rw [max_self, hcardL])
  have hM_eq : M_S = piKronecker fun v : Fin Sᶜ.card ↦ C (eSc v).1 := by
    dsimp only [M_S]
    congr 1; funext v
    have hnot : (eSc v).1 ∉ S := Finset.mem_compl.mp (eSc v).2
    simp [hnot]
  have hM_le : rowColumnRigidity M_S
      (2 * (rA * (∏ v : Fin Sᶜ.card, bS v) + rB * (∏ v : Fin Sᶜ.card, aS v))) ≤
      (rowColumnRigidity (piKronecker fun v : Fin Sᶜ.card ↦ dftMatrixFin (aS v)) rA *
        rowColumnRigidity (piKronecker fun v : Fin Sᶜ.card ↦ dftMatrixFin (bS v)) rB) ^ 2 := by
    rw [hM_eq]
    have hpad := piKronecker_zeroPadMatrix
      (fun v : Fin Sᶜ.card ↦ fRow (eSc v).1) (fun v : Fin Sᶜ.card ↦ fCol (eSc v).1)
      (fun v : Fin Sᶜ.card ↦ @circulantFin (q (eSc v).1 - 1) (hq1_nz (eSc v).1) (w (eSc v).1))
    dsimp only [C]
    rw [hpad]
    refine (rowColumnRigidity_zeroPadMatrix_le _ _ _ _).trans ?_
    have hcirc := @rowColumnRigidity_piKronecker_circulantFin_le Sᶜ.card
      (fun v ↦ q (eSc v).1 - 1) (fun v ↦ hq1_nz (eSc v).1) (fun v ↦ w (eSc v).1)
      (rA * (∏ v : Fin Sᶜ.card, bS v) + rB * (∏ v : Fin Sᶜ.card, aS v))
    refine hcirc.trans ?_
    refine Nat.pow_le_pow_left ?_ 2
    -- Reindex Fin (q (eSc v).1 - 1) ≃ Fin (aS v * bS v)
    let eCast : TupleIndex (fun v : Fin Sᶜ.card ↦ q (eSc v).1 - 1) ≃
        TupleIndex (fun v : Fin Sᶜ.card ↦ aS v * bS v) :=
      Equiv.piCongrRight fun v ↦ finCongr (hfac (eSc v).1)
    have hreidx : Matrix.reindex eCast eCast
        (piKronecker fun v : Fin Sᶜ.card ↦ dftMatrixFin (q (eSc v).1 - 1)) =
        piKronecker fun v : Fin Sᶜ.card ↦ dftMatrixFin (aS v * bS v) := by
      ext x y
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, piKronecker_apply]
      refine Finset.prod_congr rfl fun v _ ↦ ?_
      have hx : eCast.symm x v = (finCongr (hfac (eSc v).1)).symm (x v) := by
        apply (finCongr (hfac (eSc v).1)).injective
        simp [eCast]
      have hy : eCast.symm y v = (finCongr (hfac (eSc v).1)).symm (y v) := by
        apply (finCongr (hfac (eSc v).1)).injective
        simp [eCast]
      rw [hx, hy]
      have h1 := congrFun (congrFun (dftMatrixFin_reindex_finCongr (hfac (eSc v).1)) (x v)) (y v)
      simpa only [Matrix.reindex_apply, Matrix.submatrix_apply] using h1
    rw [← rowColumnRigidity_reindex eCast eCast, hreidx]
    exact rowColumnRigidity_piKronecker_dftMatrixFin_mul_le aS bS rA rB
  exact hkr.trans (Nat.mul_le_mul hL_le hM_le)

/-- **Unconditional complex row–column rigidity upper bound for cyclic DFT matrices** (Dvir–Liu
2020): there exist explicit constants `C₀ ≥ 1` and `K₀ ≥ 1` such that for all `0 < ε < 1 / 2` and
all `N ≥ 1` with `C₀ * (1 / ε) ^ K₀ ≤ Real.log N`,
$$R_{\mathbb{C}}^{rc}\!\left(F_N,
  \left\lfloor \frac{N}{\exp(\varepsilon^4 (\log N)^{1/(4 \cdot 10^7)})} \right\rfloor\right)
  \le N^{\varepsilon}.$$ -/
theorem rowColumnRigidity_dftMatrix_of_large_log :
    ∃ (C₀ : ℝ) (K₀ : ℕ), 1 ≤ C₀ ∧ 1 ≤ K₀ ∧
      ∀ {ε : ℝ}, 0 < ε → ε < 1 / 2 →
        ∀ {N : ℕ} [NeZero N],
          C₀ * (1 / ε) ^ K₀ ≤ Real.log (N : ℝ) →
          (rowColumnRigidity (dftMatrix N)
            ⌊(N : ℝ) /
              Real.exp (ε ^ (4 : ℝ) * (Real.log (N : ℝ)) ^ ((1 : ℝ) / (4 * 10 ^ 7)))⌋₊ : ℝ) ≤
            (N : ℝ) ^ ε := by
  classical
  obtain ⟨c₀, hc₀, hKivva⟩ := rowColumnRigidity_piKronecker_linearGap_le (F := ℂ)
  obtain ⟨N₀, _hN₀_ge, hPrimes⟩ := exists_balanced_smooth_shifted_prime_product
  set δ : ℝ := (1 : ℝ) / 10 ^ 7
  set K₀ : ℕ := 4 * 10 ^ 8
  set C₀ : ℝ := max (max (Real.exp (10 ^ 11 : ℝ)) (Real.log (N₀ : ℝ) + 1))
    ((max 1 (10 ^ 20 / c₀)) ^ (8 * 10 ^ 7 : ℕ))
  have hC₀_exp : Real.exp (10 ^ 11 : ℝ) ≤ C₀ :=
    (le_max_left _ _).trans (le_max_left _ _)
  have hC₀_ge1 : 1 ≤ C₀ := (Real.one_le_exp (by norm_num)).trans hC₀_exp
  refine ⟨C₀, K₀, hC₀_ge1, by dsimp only [K₀]; norm_num, ?_⟩
  intro ε hε0 hε_half N _ hlogN_ge
  set X : ℝ := Real.log (N : ℝ)
  have h1ε_gt2 : (2 : ℝ) < 1 / ε := by
    rw [lt_div_iff₀ hε0]; linarith only [hε_half]
  have h1ε_pow_ge1 : (1 : ℝ) ≤ (1 / ε) ^ K₀ := one_le_pow₀ (by linarith only [h1ε_gt2])
  have hX_ge_C₀ : C₀ ≤ X := by
    have : C₀ * 1 ≤ C₀ * (1 / ε) ^ K₀ :=
      mul_le_mul_of_nonneg_left h1ε_pow_ge1 (by linarith only [hC₀_ge1])
    linarith only [this, hlogN_ge]
  have hX_exp : Real.exp (10 ^ 11 : ℝ) ≤ X := hC₀_exp.trans hX_ge_C₀
  have hX_pos : 0 < X := lt_of_lt_of_le (Real.exp_pos _) hX_exp
  have hX_ge1 : 1 ≤ X := (Real.one_le_exp (by norm_num)).trans hX_exp
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hlogX_ge : (10 ^ 11 : ℝ) ≤ Real.log X := by
    rw [← Real.log_exp (10 ^ 11 : ℝ)]; exact Real.log_le_log (Real.exp_pos _) hX_exp
  have hlogX_pos : 0 < Real.log X := by linarith only [hlogX_ge]
  have hexp200 : ∀ {c : ℝ}, 200 ≤ c * 10 ^ 11 → Real.exp 200 ≤ X ^ c := fun hc ↦ by
    rw [Real.rpow_def_of_pos hX_pos]
    exact Real.exp_le_exp.mpr (by nlinarith only [hc, hlogX_ge])
  have hN_ge_N₀ : N₀ ≤ N := by
    have hlog_lt : Real.log (N₀ : ℝ) < X := by
      have h1 : Real.log (N₀ : ℝ) + 1 ≤ C₀ := (le_max_right _ _).trans (le_max_left _ _)
      linarith only [h1, hX_ge_C₀]
    have hN₀_lt : (N₀ : ℝ) < (N : ℝ) := by
      rw [← Real.exp_log (by exact_mod_cast (by omega : 0 < N₀) : (0 : ℝ) < (N₀ : ℝ)),
        ← Real.exp_log hN_pos]
      exact Real.exp_lt_exp.mpr hlog_lt
    exact_mod_cast hN₀_lt.le
  -- Extract smooth shifted primes product M = ∏ q_i ∈ [2N, 2dN]
  obtain ⟨d, k, A, B, q, a, b, hq_inj, hq_b, hq_fac, hA2, hA_le, hB2, hB_le, hab_b, hab_lb,
    hM_lo, hM_hi, hd_ge_X, hd_le_200, hk_hi, hk_lo⟩ := hPrimes hN_ge_N₀
  set M : ℕ := ∏ i : Fin k, q i
  have hd_pos : (0 : ℝ) < (d : ℝ) := lt_of_lt_of_le hX_pos hd_ge_X
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := hX_ge1.trans hd_ge_X
  have hX_eps : (10 ^ 20 / c₀) * (1 / ε) ^ (5 : ℕ) ≤ X ^ (δ / 8) := by
    have hC_base : (10 ^ 20 / c₀) ≤ C₀ ^ (δ / 8) := by
      have h1 : (max 1 (10 ^ 20 / c₀)) ^ (8 * 10 ^ 7 : ℕ) ≤ C₀ := le_max_right _ _
      have h2 := Real.rpow_le_rpow (by positivity) h1 (by dsimp only [δ]; norm_num : 0 ≤ δ / 8)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h2
      have hexp : ((8 * 10 ^ 7 : ℕ) : ℝ) * (δ / 8) = 1 := by dsimp only [δ]; norm_num
      rw [hexp, Real.rpow_one] at h2
      exact (le_max_right 1 _).trans h2
    have hpow := Real.rpow_le_rpow (by positivity) hlogN_ge (by dsimp only [δ]; norm_num : 0 ≤
      δ / 8)
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast,
      ← Real.rpow_mul (by positivity)] at hpow
    have hK : (K₀ : ℝ) * (δ / 8) = 5 := by dsimp only [K₀, δ]; norm_num
    rw [hK, show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hpow
    exact (mul_le_mul_of_nonneg_right hC_base (by positivity)).trans hpow
  -- Basic scale bounds on d, log d, k, M
  have hd_le_Xrpow : (d : ℝ) ≤ X ^ (1 + δ / 4) := by
    have h1 := log_le_rpow_div_cyc hX_pos (by dsimp only [δ]; norm_num : 0 < δ / 12)
    have hsq : 200 * (Real.log X) ^ 2 ≤ X ^ (δ / 4) := by
      have h12 : 200 * (12 * 10 ^ 7 : ℝ) ^ 2 ≤ X ^ (δ / 12) := by
        linarith only [hexp200 (by dsimp only [δ]; norm_num : 200 ≤ (δ / 12) * 10 ^ 11), exp_200_gt]
      calc 200 * (Real.log X) ^ 2
          ≤ 200 * (X ^ (δ / 12) / (δ / 12)) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlogX_pos.le h1 2) (by norm_num)
        _ = (200 * (12 * 10 ^ 7 : ℝ) ^ 2) * (X ^ (δ / 12) * X ^ (δ / 12)) := by
            dsimp only [δ]; ring
        _ ≤ X ^ (δ / 12) * (X ^ (δ / 12) * X ^ (δ / 12)) :=
            mul_le_mul_of_nonneg_right h12 (by positivity)
        _ = X ^ (δ / 4) := by
            rw [← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos]; congr 1; ring
    calc (d : ℝ) ≤ 200 * X * (Real.log X) ^ 2 := hd_le_200
      _ = X * (200 * (Real.log X) ^ 2) := by ring
      _ ≤ X * X ^ (δ / 4) := mul_le_mul_of_nonneg_left hsq hX_pos.le
      _ = X ^ (1 + δ / 4) := by rw [Real.rpow_add hX_pos, Real.rpow_one]
  have hlogd_ge_logX : Real.log X ≤ Real.log (d : ℝ) := Real.log_le_log hX_pos hd_ge_X
  have hlogd_le_2logX : Real.log (d : ℝ) ≤ 2 * Real.log X := by
    have hd_le_X2 : (d : ℝ) ≤ X ^ (2 : ℕ) :=
      hd_le_Xrpow.trans (by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le hX_ge1 (by dsimp only [δ]; norm_num))
    calc Real.log (d : ℝ) ≤ Real.log (X ^ (2 : ℕ)) := Real.log_le_log hd_pos hd_le_X2
      _ = 2 * Real.log X := by rw [Real.log_pow]; norm_num
  have hlogd_pos : 0 < Real.log (d : ℝ) := lt_of_lt_of_le hlogX_pos hlogd_ge_logX
  have h2d_le_N : 2 * (d : ℝ) ≤ (N : ℝ) := by
    have hd_lt : 2 * (d : ℝ) ≤ X ^ (2 : ℕ) := by
      have h2X : (2 : ℝ) ≤ X ^ (1 / 2 : ℝ) := by
        have h4 : (4 : ℝ) ≤ X := by
          have : (4 : ℝ) ≤ Real.exp (10 ^ 11 : ℝ) := by linarith [Real.add_one_le_exp (10 ^ 11 : ℝ)]
          linarith only [this, hX_exp]
        rw [← Real.sqrt_eq_rpow]
        have hsq := Real.sqrt_le_sqrt h4
        have hsq4 : Real.sqrt 4 = 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        linarith only [hsq, hsq4]
      calc 2 * (d : ℝ) ≤ X ^ (1 / 2 : ℝ) * X ^ (1 + δ / 4) :=
            mul_le_mul h2X hd_le_Xrpow hd_pos.le (by positivity)
        _ = X ^ (1 / 2 + (1 + δ / 4)) := (Real.rpow_add hX_pos _ _).symm
        _ ≤ X ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX_ge1 (by dsimp only [δ]; norm_num)
        _ = X ^ (2 : ℕ) := Real.rpow_two X
    have hX2_le : X ^ (2 : ℕ) ≤ Real.exp X := by
      have h1 := log_le_rpow_div_cyc hX_pos (by norm_num : (0 : ℝ) < 1 / 2)
      have h2 : 2 * Real.log X ≤ X := by
        have hsqrt : (4 : ℝ) ≤ X ^ (1 / 2 : ℝ) := by
          have h16 : (16 : ℝ) ≤ X := by
            have : (16 : ℝ) ≤ Real.exp (10 ^ 11 : ℝ) := by
              linarith [Real.add_one_le_exp (10 ^ 11 : ℝ)]
            linarith only [this, hX_exp]
          rw [← Real.sqrt_eq_rpow]
          have hsq := Real.sqrt_le_sqrt h16
          have hsq16 : Real.sqrt 16 = 4 := by
            rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
          linarith only [hsq, hsq16]
        have hprod := mul_le_mul_of_nonneg_left hsqrt (by positivity : 0 ≤ X ^ (1 / 2 : ℝ))
        rw [← Real.rpow_add hX_pos] at hprod
        norm_num at hprod
        linarith only [h1, hprod]
      rw [← Real.exp_log (pow_pos hX_pos 2), Real.log_pow]
      exact Real.exp_le_exp.mpr (by simpa using h2)
    exact (hd_lt.trans hX2_le).trans_eq (Real.exp_log hN_pos)
  have hM_le_N2 : (M : ℝ) ≤ (N : ℝ) ^ (2 : ℕ) := by
    have hM_r : (M : ℝ) ≤ 2 * (d : ℝ) * (N : ℝ) := by exact_mod_cast hM_hi
    calc (M : ℝ) ≤ 2 * (d : ℝ) * (N : ℝ) := hM_r
      _ ≤ (N : ℝ) * (N : ℝ) := mul_le_mul_of_nonneg_right h2d_le_N hN_pos.le
      _ = (N : ℝ) ^ (2 : ℕ) := (sq _).symm
  -- Threshold s = ⌊X ^ (δ / 3)⌋₊
  set s : ℕ := ⌊X ^ (δ / 3)⌋₊
  have hs_ge_half : (1 / 2 : ℝ) * X ^ (δ / 3) ≤ (s : ℝ) := by
    have hX3_ge2 : (2 : ℝ) ≤ X ^ (δ / 3) := by
      linarith only [hexp200 (by dsimp only [δ]; norm_num : 200 ≤ (δ / 3) * 10 ^ 11), exp_200_gt]
    have hlt : X ^ (δ / 3) < (s : ℝ) + 1 := Nat.lt_floor_add_one (X ^ (δ / 3))
    linarith only [hlt, hX3_ge2]
  have hs_le : (s : ℝ) ≤ X ^ (δ / 3) := Nat.floor_le (by positivity)
  have hs_pos : 1 ≤ s := by
    have h1 : (1 : ℝ) ≤ X ^ (δ / 3) := Real.one_le_rpow hX_ge1 (by dsimp only [δ]; norm_num)
    exact Nat.floor_pos.mpr h1
  have hk_ge_X4 : X / (4 * Real.log X) ≤ (k : ℝ) := by
    have h1 : X / (4 * Real.log X) ≤ (1 / 2 : ℝ) * (X / Real.log (d : ℝ)) := by
      rw [show (1 / 2 : ℝ) * (X / Real.log (d : ℝ)) = X / (2 * Real.log (d : ℝ)) by ring]
      exact div_le_div_of_nonneg_left hX_pos.le (by positivity) (by linarith only [hlogd_le_2logX])
    exact h1.trans hk_lo
  have hk_le_6 : (k : ℝ) ≤ 6 * X / Real.log X := by
    have hlog2N : Real.log (2 * (N : ℝ)) ≤ 2 * X := by
      rw [Real.log_mul (by norm_num) hN_pos.ne']
      have hlog2 : Real.log 2 ≤ 1 := by
        linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith only [hlog2, hX_ge1]
    calc (k : ℝ) ≤ 3 * Real.log (2 * (N : ℝ)) / Real.log (d : ℝ) := hk_hi
      _ ≤ 3 * (2 * X) / Real.log X :=
          div_le_div₀ (by positivity) (by linarith only [hlog2N]) hlogX_pos hlogd_ge_logX
      _ = 6 * X / Real.log X := by ring
  have hs_le_half_k : (s : ℝ) ≤ X / (8 * Real.log X) := by
    have h1 := log_le_rpow_div_cyc hX_pos (by norm_num : (0 : ℝ) < 1 / 4)
    have h2 : 8 * Real.log X * X ^ (δ / 3) ≤ X := by
      have h3 : (32 : ℝ) * X ^ (1 / 4 + δ / 3 : ℝ) ≤ X := by
        have h32 : (32 : ℝ) ≤ X ^ (1 - (1 / 4 + δ / 3) : ℝ) := by
          linarith only [hexp200 (by dsimp only [δ]; norm_num :
            200 ≤ (1 - (1 / 4 + δ / 3)) * 10 ^ 11), exp_200_gt]
        calc (32 : ℝ) * X ^ (1 / 4 + δ / 3 : ℝ)
            ≤ X ^ (1 - (1 / 4 + δ / 3) : ℝ) * X ^ (1 / 4 + δ / 3 : ℝ) :=
              mul_le_mul_of_nonneg_right h32 (by positivity)
          _ = X := by rw [← Real.rpow_add hX_pos]; norm_num
      calc 8 * Real.log X * X ^ (δ / 3)
          ≤ 8 * (X ^ (1 / 4 : ℝ) / (1 / 4)) * X ^ (δ / 3) :=
            mul_le_mul_of_nonneg_right (by linarith only [h1]) (by positivity)
        _ = 32 * (X ^ (1 / 4 : ℝ) * X ^ (δ / 3)) := by ring
        _ = 32 * X ^ (1 / 4 + δ / 3 : ℝ) := by rw [← Real.rpow_add hX_pos]
        _ ≤ X := h3
    refine hs_le.trans ?_
    rw [le_div_iff₀ (by positivity)]
    linarith only [h2]
  have hslogX_le : (s : ℝ) * Real.log X ≤ X ^ (3 * δ / 8) := by
    have h1 := log_le_rpow_div_cyc hX_pos (by dsimp only [δ]; norm_num : 0 < δ / 48)
    have h48 : (48 * 10 ^ 7 : ℝ) ≤ X ^ (δ / 48) := by
      linarith only [hexp200 (by dsimp only [δ]; norm_num : 200 ≤ (δ / 48) * 10 ^ 11), exp_200_gt]
    have hlogX_rpow : Real.log X ≤ X ^ (δ / 24) := by
      calc Real.log X ≤ (48 * 10 ^ 7 : ℝ) * X ^ (δ / 48) := by
            have heq : X ^ (δ / 48) / (δ / 48) = (48 * 10 ^ 7 : ℝ) * X ^ (δ / 48) := by
              dsimp only [δ]; ring
            linarith only [h1, heq]
        _ ≤ X ^ (δ / 48) * X ^ (δ / 48) := mul_le_mul_of_nonneg_right h48 (by positivity)
        _ = X ^ (δ / 24) := by rw [← Real.rpow_add hX_pos]; congr 1; ring
    calc (s : ℝ) * Real.log X ≤ X ^ (δ / 3) * X ^ (δ / 24) :=
          mul_le_mul hs_le hlogX_rpow hlogX_pos.le (by positivity)
      _ = X ^ (3 * δ / 8) := by rw [← Real.rpow_add hX_pos]; congr 1; ring
  -- Good–Thomas CRT + Rader decomposition
  have : ∀ i : Fin k, NeZero (q i) := fun i ↦ ⟨(hq_b i).1.ne_zero⟩
  have hM_nz : NeZero M := ⟨by omega⟩
  have ha_nz : ∀ i : Fin k, NeZero (a i) := fun i ↦ ⟨by
    intro h0
    have h1 := (hab_lb i).1
    rw [h0, Nat.cast_zero] at h1
    have hpos : (0 : ℝ) < (d : ℝ) ^ δ / 5 := by positivity
    linarith only [h1, hpos]⟩
  have hb_nz : ∀ i : Fin k, NeZero (b i) := fun i ↦ ⟨by
    intro h0
    have h1 := (hab_lb i).2
    rw [h0, Nat.cast_zero] at h1
    have hpos : (0 : ℝ) < (d : ℝ) ^ δ / 5 := by positivity
    linarith only [h1, hpos]⟩
  have hq1_nz : ∀ i : Fin k, NeZero (q i - 1) := fun i ↦
    ⟨by rw [hq_fac i]; exact Nat.mul_ne_zero (NeZero.ne _) (NeZero.ne _)⟩
  have hcop : Pairwise fun i j : Fin k ↦ Nat.Coprime (q i) (q j) := fun i j hij ↦
    (Nat.coprime_primes (hq_b i).1 (hq_b j).1).mpr (fun h ↦ hij (hq_inj h))
  -- Choose Rader decomposition for each prime q i
  have hrader_ex : ∀ i : Fin k,
      ∃ (fRow fCol : Fin (q i - 1) ↪ Fin (q i)) (w : ZMod (q i - 1) → ℂ),
        dftMatrixFin (q i) =
          raderBorder (q i) + zeroPadMatrix fRow fCol (@circulantFin (q i - 1) (hq1_nz i) (w)) :=
    fun i ↦ exists_rader_decomp (hq_b i).1
  let fRow : ∀ i : Fin k, Fin (q i - 1) ↪ Fin (q i) := fun i ↦ Classical.choose (hrader_ex i)
  let fCol : ∀ i : Fin k, Fin (q i - 1) ↪ Fin (q i) :=
    fun i ↦ Classical.choose (Classical.choose_spec (hrader_ex i))
  let w : ∀ i : Fin k, ZMod (q i - 1) → ℂ :=
    fun i ↦ Classical.choose (Classical.choose_spec (Classical.choose_spec (hrader_ex i)))
  have hrader_eq : ∀ i : Fin k,
      dftMatrixFin (q i) =
        raderBorder (q i) + zeroPadMatrix (fRow i) (fCol i)
          (@circulantFin (q i - 1) (hq1_nz i) (w i)) :=
    fun i ↦ Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hrader_ex i)))
  let Rmat : ∀ i : Fin k, Matrix (Fin (q i)) (Fin (q i)) ℂ := fun i ↦ raderBorder (q i)
  let Cmat : ∀ i : Fin k, Matrix (Fin (q i)) (Fin (q i)) ℂ := fun i ↦
    zeroPadMatrix (fRow i) (fCol i) (@circulantFin (q i - 1) (hq1_nz i) (w i))
  let Low := Finset.univ.filter (fun S : Finset (Fin k) ↦ S.card < s)
  let High := Finset.univ.filter (fun S : Finset (Fin k) ↦ s ≤ S.card)
  -- High-|S| matrix and its rank bound
  let HighMat := ∑ S ∈ High, piKronecker fun i : Fin k ↦ if i ∈ S then Rmat i else Cmat i
  have hHigh_rank : (HighMat.rank : ℝ) ≤ (M : ℝ) * Real.exp (-2 * (s : ℝ)) := by
    have hrew : HighMat = ∑ S₀ ∈ (Finset.univ : Finset (Fin k)).powersetCard s,
        piKronecker (upperCompleteCyc Rmat Cmat S₀) := by
      dsimp only [HighMat, High]
      rw [sum_filter_card_ge_cyc hs_pos]
      refine Finset.sum_congr rfl fun S₀ hS₀ ↦ ?_
      have hne : S₀.Nonempty :=
        Finset.card_pos.mp (by rw [(Finset.mem_powersetCard.mp hS₀).2]; omega)
      exact sum_powerset_upper_piKronecker_cyc Rmat Cmat S₀ hne
    rw [hrew]
    have hsum_rk := rank_sum_le_dft ((Finset.univ : Finset (Fin k)).powersetCard s)
      (fun S₀ ↦ piKronecker (upperCompleteCyc Rmat Cmat S₀))
    have hterm_rk : ∀ S₀ ∈ (Finset.univ : Finset (Fin k)).powersetCard s,
        ((piKronecker (upperCompleteCyc Rmat Cmat S₀)).rank : ℝ) ≤
          (M : ℝ) * (8 / (d : ℝ)) ^ s := by
      intro S₀ hS₀
      have hcard : S₀.card = s := (Finset.mem_powersetCard.mp hS₀).2
      have hne : S₀.Nonempty := Finset.card_pos.mp (by omega)
      have hpi_rk : (piKronecker (upperCompleteCyc Rmat Cmat S₀)).rank ≤
          ∏ i : Fin k, if i ∈ S₀ then 2 else q i := by
        refine (rank_piKronecker _).le.trans (Finset.prod_le_prod fun i _ ↦ ?_)
        by_cases hi : i ∈ S₀
        · simp only [upperCompleteCyc, hne, ↓reduceDIte, hi, ite_true, Rmat]
          exact rank_raderBorder_le_two (q i)
        · simp only [hi, ite_false]
          exact (Matrix.rank_le_card_width _).trans_eq (Fintype.card_fin (q i))
      have hcast : ((∏ i : Fin k, if i ∈ S₀ then 2 else q i : ℕ) : ℝ) ≤
          (M : ℝ) * (8 / (d : ℝ)) ^ s := by
        rw [Nat.cast_prod, ← Finset.prod_mul_prod_compl S₀]
        have hcompl : (∏ i ∈ S₀ᶜ, ((if i ∈ S₀ then 2 else q i : ℕ) : ℝ)) =
            ∏ i ∈ S₀ᶜ, (q i : ℝ) :=
          Finset.prod_congr rfl fun i hi ↦ by
            have hnot : i ∉ S₀ := Finset.mem_compl.mp hi
            simp [hnot]
        rw [hcompl]
        have hM_split : (M : ℝ) = (∏ i ∈ S₀, (q i : ℝ)) * (∏ i ∈ S₀ᶜ, (q i : ℝ)) := by
          dsimp only [M]; rw [Nat.cast_prod, ← Finset.prod_mul_prod_compl S₀]
        rw [hM_split, mul_right_comm]
        refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun _ _ ↦ by positivity)
        have hpow_prod : (∏ i ∈ S₀, (q i : ℝ)) * (8 / (d : ℝ)) ^ s =
            ∏ i ∈ S₀, ((q i : ℝ) * (8 / (d : ℝ))) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, hcard]
        rw [hpow_prod]
        refine Finset.prod_le_prod₀ (fun i _ ↦ by positivity) fun i hi ↦ ?_
        simp only [hi, ite_true, Nat.cast_ofNat]
        have hlo : d / 4 < q i := (hq_b i).2.1
        have h4 : (d : ℝ) ≤ 4 * (q i : ℝ) := by exact_mod_cast (by omega : d ≤ 4 * q i)
        rw [mul_div_assoc', le_div_iff₀ hd_pos]
        linarith only [h4]
      exact (Nat.cast_le.mpr hpi_rk).trans hcast
    have hsum_r : ((∑ S₀ ∈ (Finset.univ : Finset (Fin k)).powersetCard s,
          (piKronecker (upperCompleteCyc Rmat Cmat S₀)).rank : ℕ) : ℝ) ≤
        ((k.choose s : ℕ) : ℝ) * ((M : ℝ) * (8 / (d : ℝ)) ^ s) := by
      rw [Nat.cast_sum]
      calc ∑ S₀ ∈ (Finset.univ : Finset (Fin k)).powersetCard s,
              ((piKronecker (upperCompleteCyc Rmat Cmat S₀)).rank : ℝ)
          ≤ ∑ _S₀ ∈ (Finset.univ : Finset (Fin k)).powersetCard s,
              (M : ℝ) * (8 / (d : ℝ)) ^ s := Finset.sum_le_sum hterm_rk
        _ = ((k.choose s : ℕ) : ℝ) * ((M : ℝ) * (8 / (d : ℝ)) ^ s) := by
            simp [Finset.card_powersetCard]
    have hch_le : ((k.choose s : ℕ) : ℝ) * (8 / (d : ℝ)) ^ s ≤ Real.exp (-2 * (s : ℝ)) := by
      have h1 : (k.choose s : ℝ) ≤ (k : ℝ) ^ s := by
        have hch : k.choose s ≤ k ^ s := by
          have ha := Nat.descFactorial_eq_factorial_mul_choose k s
          have hb := Nat.descFactorial_le_pow k s
          have hc := Nat.factorial_pos s
          nlinarith only [ha, hb, hc]
        exact_mod_cast hch
      have hratio : (k : ℝ) * (8 / (d : ℝ)) ≤ Real.exp (-2) := by
        have hk_div_d : (k : ℝ) * (8 / (d : ℝ)) ≤ 48 / Real.log X := by
          calc (k : ℝ) * (8 / (d : ℝ)) ≤ (6 * X / Real.log X) * (8 / X) :=
                mul_le_mul hk_le_6 (div_le_div_of_nonneg_left (by norm_num) hX_pos hd_ge_X)
                  (by positivity) (by positivity)
            _ = 48 / Real.log X := by field_simp [hX_pos.ne', hlogX_pos.ne']; ring
        have he2 : (48 : ℝ) / Real.log X ≤ Real.exp (-2) := by
          rw [Real.exp_neg, le_inv_comm₀ (by positivity) (Real.exp_pos 2), inv_div]
          have he2_le : Real.exp 2 ≤ 8 := by
            have h1 : Real.exp 1 < 272 / 100 := by linarith only [Real.exp_one_lt_d9]
            rw [show (2 : ℝ) = (2 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
            nlinarith only [h1, Real.exp_pos 1]
          rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 48)]
          nlinarith only [he2_le, hlogX_ge]
        exact hk_div_d.trans he2
      calc ((k.choose s : ℕ) : ℝ) * (8 / (d : ℝ)) ^ s
          ≤ (k : ℝ) ^ s * (8 / (d : ℝ)) ^ s := mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = ((k : ℝ) * (8 / (d : ℝ))) ^ s := (mul_pow _ _ _).symm
        _ ≤ (Real.exp (-2)) ^ s := pow_le_pow_left₀ (by positivity) hratio s
        _ = Real.exp (-2 * (s : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring
    calc (∑ S₀ ∈ (Finset.univ : Finset (Fin k)).powersetCard s,
            piKronecker (upperCompleteCyc Rmat Cmat S₀)).rank
        ≤ ((∑ S₀ ∈ (Finset.univ : Finset (Fin k)).powersetCard s,
              (piKronecker (upperCompleteCyc Rmat Cmat S₀)).rank : ℕ) : ℝ) :=
          Nat.cast_le.mpr hsum_rk
      _ ≤ ((k.choose s : ℕ) : ℝ) * ((M : ℝ) * (8 / (d : ℝ)) ^ s) := hsum_r
      _ = (M : ℝ) * (((k.choose s : ℕ) : ℝ) * (8 / (d : ℝ)) ^ s) := by ring
      _ ≤ (M : ℝ) * Real.exp (-2 * (s : ℝ)) := mul_le_mul_of_nonneg_left hch_le (by positivity)
  -- Per-term bound for every low-|S| term S ∈ Low
  have hLow_term : ∀ S ∈ Low,
      ∃ rS : ℕ,
        (rS : ℝ) ≤ 4 * (M : ℝ) * Real.exp (-4 * X ^ (3 * δ / 8)) ∧
        (rowColumnRigidity (piKronecker fun i : Fin k ↦ if i ∈ S then Rmat i else Cmat i) rS : ℝ) ≤
          (d : ℝ) ^ s * (M : ℝ) ^ (ε / 16) := by
    intro S hS
    have hScard_lt : S.card < s := (Finset.mem_filter.mp hS).2
    let eSc : Fin Sᶜ.card ≃ { i : Fin k // i ∈ Sᶜ } :=
      (Fintype.equivFinOfCardEq (Fintype.card_coe Sᶜ)).symm
    let aS : Fin Sᶜ.card → ℕ := fun v ↦ a (eSc v).1
    let bS : Fin Sᶜ.card → ℕ := fun v ↦ b (eSc v).1
    have hm_ge : X / (8 * Real.log X) ≤ (Sᶜ.card : ℝ) := by
      have hsum_card : S.card + Sᶜ.card = k := by
        rw [Finset.card_compl, Fintype.card_fin]
        have := Finset.card_le_univ S; rw [Fintype.card_fin] at this; omega
      have hcast : (S.card : ℝ) + (Sᶜ.card : ℝ) = (k : ℝ) := by exact_mod_cast hsum_card
      have hS_le : (S.card : ℝ) ≤ (s : ℝ) := by exact_mod_cast hScard_lt.le
      have hhalf : X / (4 * Real.log X) = 2 * (X / (8 * Real.log X)) := by ring
      linarith only [hcast, hS_le, hk_ge_X4, hs_le_half_k, hhalf]
    have hX_eps' : (10 ^ 20 / c₀) * (1 / ε) ^ (5 : ℕ) ≤ X ^ ((1 : ℝ) / (8 * 10 ^ 7)) := by
      convert hX_eps using 2; dsimp only [δ]; ring
    have hd_hi' : (d : ℝ) ≤ X ^ (1 + (1 : ℝ) / (4 * 10 ^ 7)) := by
      convert hd_le_Xrpow using 2; dsimp only [δ]; ring
    obtain ⟨rA, hrA_le, hrA_rc⟩ := linearGap_factor_bound hc₀ hKivva hε0 hε_half hX_exp hX_eps'
      hA2 hd_ge_X hd_hi' hA_le hm_ge
      (fun v ↦ ⟨(hab_b (eSc v).1).1, (hab_b (eSc v).1).2.1⟩)
      (fun v ↦ (hab_lb (eSc v).1).1) (fun v ↦ dftMatrixFin (aS v))
    obtain ⟨rB, hrB_le, hrB_rc⟩ := linearGap_factor_bound hc₀ hKivva hε0 hε_half hX_exp hX_eps'
      hB2 hd_ge_X hd_hi' hB_le hm_ge
      (fun v ↦ ⟨(hab_b (eSc v).1).2.2.1, (hab_b (eSc v).1).2.2.2⟩)
      (fun v ↦ (hab_lb (eSc v).1).2) (fun v ↦ dftMatrixFin (bS v))
    set PA : ℕ := ∏ v : Fin Sᶜ.card, aS v
    set PB : ℕ := ∏ v : Fin Sᶜ.card, bS v
    set QS : ℕ := ∏ i ∈ S, q i
    set QSc : ℕ := ∏ i ∈ Sᶜ, q i
    have hPAPB_le : PA * PB ≤ QSc := by
      have h1 : PA * PB = ∏ v : Fin Sᶜ.card, (q (eSc v).1 - 1) := by
        dsimp only [PA, PB]; rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun v _ ↦ (hq_fac (eSc v).1).symm
      rw [h1]
      calc ∏ v : Fin Sᶜ.card, (q (eSc v).1 - 1)
          ≤ ∏ v : Fin Sᶜ.card, q (eSc v).1 := Finset.prod_le_prod fun v _ ↦ Nat.sub_le _ 1
        _ = QSc := by
            dsimp only [QSc]; rw [← Finset.prod_attach Sᶜ]
            exact Equiv.prod_comp eSc (fun x : { i : Fin k // i ∈ Sᶜ } ↦ q x.1)
    have hQS_QSc : QS * QSc = M := Finset.prod_mul_prod_compl S q
    refine ⟨2 * (rA * PB + rB * PA) * QS, ?_, ?_⟩
    · have hPAPB_r : (PA : ℝ) * (PB : ℝ) ≤ (QSc : ℝ) := by exact_mod_cast hPAPB_le
      have hQ_r : (QS : ℝ) * (QSc : ℝ) = (M : ℝ) := by exact_mod_cast hQS_QSc
      have hPA_eq : (PA : ℝ) = ∏ v : Fin Sᶜ.card, (aS v : ℝ) := by
        dsimp only [PA]; rw [Nat.cast_prod]
      have hPB_eq : (PB : ℝ) = ∏ v : Fin Sᶜ.card, (bS v : ℝ) := by
        dsimp only [PB]; rw [Nat.cast_prod]
      rw [← hPA_eq] at hrA_le; rw [← hPB_eq] at hrB_le
      push_cast
      have h1 : (rA : ℝ) * (PB : ℝ) ≤ (QSc : ℝ) * Real.exp (-4 * X ^ (3 * δ / 8)) := by
        calc (rA : ℝ) * (PB : ℝ) ≤ ((PA : ℝ) * Real.exp (-4 * X ^ (3 * δ / 8))) * (PB : ℝ) :=
              mul_le_mul_of_nonneg_right hrA_le (by positivity)
          _ = ((PA : ℝ) * (PB : ℝ)) * Real.exp (-4 * X ^ (3 * δ / 8)) := by ring
          _ ≤ (QSc : ℝ) * Real.exp (-4 * X ^ (3 * δ / 8)) :=
              mul_le_mul_of_nonneg_right hPAPB_r (Real.exp_pos _).le
      have h2 : (rB : ℝ) * (PA : ℝ) ≤ (QSc : ℝ) * Real.exp (-4 * X ^ (3 * δ / 8)) := by
        calc (rB : ℝ) * (PA : ℝ) ≤ ((PB : ℝ) * Real.exp (-4 * X ^ (3 * δ / 8))) * (PA : ℝ) :=
              mul_le_mul_of_nonneg_right hrB_le (by positivity)
          _ = ((PA : ℝ) * (PB : ℝ)) * Real.exp (-4 * X ^ (3 * δ / 8)) := by ring
          _ ≤ (QSc : ℝ) * Real.exp (-4 * X ^ (3 * δ / 8)) :=
              mul_le_mul_of_nonneg_right hPAPB_r (Real.exp_pos _).le
      calc 2 * ((rA : ℝ) * (PB : ℝ) + (rB : ℝ) * (PA : ℝ)) * (QS : ℝ)
          ≤ 2 * ((QSc : ℝ) * Real.exp (-4 * X ^ (3 * δ / 8)) +
              (QSc : ℝ) * Real.exp (-4 * X ^ (3 * δ / 8))) * (QS : ℝ) :=
            mul_le_mul_of_nonneg_right (by linarith only [h1, h2]) (by positivity)
        _ = 4 * ((QS : ℝ) * (QSc : ℝ)) * Real.exp (-4 * X ^ (3 * δ / 8)) := by ring
        _ = 4 * (M : ℝ) * Real.exp (-4 * X ^ (3 * δ / 8)) := by rw [hQ_r]
    · have hrc := @rader_low_term_rigidity k q a b ha_nz hb_nz hq_fac fRow fCol w S rA rB
      set rcA : ℝ :=
        (rowColumnRigidity (piKronecker fun v : Fin Sᶜ.card ↦ dftMatrixFin (aS v)) rA : ℝ)
      set rcB : ℝ :=
        (rowColumnRigidity (piKronecker fun v : Fin Sᶜ.card ↦ dftMatrixFin (bS v)) rB : ℝ)
      have hrc_r : (rowColumnRigidity (piKronecker fun i : Fin k ↦ if i ∈ S then Rmat i else Cmat i)
            (2 * (rA * PB + rB * PA) * QS) : ℝ) ≤ (QS : ℝ) * (rcA * rcB) ^ 2 := by
        dsimp only at hrc
        dsimp only [Rmat, Cmat, PA, PB, QS, rcA, rcB, aS, bS, eSc]
        exact_mod_cast hrc
      have hQS_le_ds : (QS : ℝ) ≤ (d : ℝ) ^ s := by
        have h1 : QS ≤ d ^ S.card := by
          calc QS ≤ ∏ _i ∈ S, d := Finset.prod_le_prod fun i _ ↦ (hq_b i).2.2
            _ = d ^ S.card := by simp
        have h2 : d ^ S.card ≤ d ^ s := Nat.pow_le_pow_right (by exact_mod_cast hd_pos) hScard_lt.le
        exact_mod_cast h1.trans h2
      have hPA_eq : (PA : ℝ) = ∏ v : Fin Sᶜ.card, (aS v : ℝ) := by
        dsimp only [PA]; rw [Nat.cast_prod]
      have hPB_eq : (PB : ℝ) = ∏ v : Fin Sᶜ.card, (bS v : ℝ) := by
        dsimp only [PB]; rw [Nat.cast_prod]
      rw [← hPA_eq] at hrA_rc; rw [← hPB_eq] at hrB_rc
      have hprod_rc : (rcA * rcB) ^ 2 ≤ (M : ℝ) ^ (ε / 16) := by
        have h1 : rcA * rcB ≤ ((PA : ℝ) * (PB : ℝ)) ^ (ε / 32) := by
          rw [Real.mul_rpow (by positivity) (by positivity)]
          exact mul_le_mul hrA_rc hrB_rc (by positivity) (by positivity)
        have hPAPB_le_M : (PA : ℝ) * (PB : ℝ) ≤ (M : ℝ) := by
          have hQSc_le : QSc ≤ M := by
            rw [← hQS_QSc]
            exact Nat.le_mul_of_pos_left QSc (Finset.prod_pos fun i _ ↦ (hq_b i).1.pos)
          exact_mod_cast hPAPB_le.trans hQSc_le
        calc (rcA * rcB) ^ 2 ≤ (((PA : ℝ) * (PB : ℝ)) ^ (ε / 32)) ^ (2 : ℕ) :=
              pow_le_pow_left₀ (by positivity) h1 2
          _ = ((PA : ℝ) * (PB : ℝ)) ^ (ε / 16) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; congr 1; ring
          _ ≤ (M : ℝ) ^ (ε / 16) := Real.rpow_le_rpow (by positivity) hPAPB_le_M (by positivity)
      exact hrc_r.trans (mul_le_mul hQS_le_ds hprod_rc (sq_nonneg _) (by positivity))
  -- Combine Low and High sums for dftMatrix M
  let rLowOf : Finset (Fin k) → ℕ := fun S ↦
    if h : S ∈ Low then Classical.choose (hLow_term S h) else 0
  have hrLow_spec : ∀ S ∈ Low,
      (rLowOf S : ℝ) ≤ 4 * (M : ℝ) * Real.exp (-4 * X ^ (3 * δ / 8)) ∧
      (rowColumnRigidity (piKronecker fun i : Fin k ↦ if i ∈ S then Rmat i else Cmat i)
        (rLowOf S) : ℝ) ≤ (d : ℝ) ^ s * (M : ℝ) ^ (ε / 16) := fun S hS ↦ by
    simp only [rLowOf, dite_eq_left hS]
    exact Classical.choose_spec (hLow_term S hS)
  set rLow : ℕ := ∑ S ∈ Low, rLowOf S
  set rHigh : ℕ := HighMat.rank
  set rM : ℕ := rLow + rHigh
  have hFM_eq : piKronecker (fun i : Fin k ↦ dftMatrixFin (q i)) =
      (∑ S ∈ Low, piKronecker fun i : Fin k ↦ if i ∈ S then Rmat i else Cmat i) + HighMat := by
    have h1 : piKronecker (fun i : Fin k ↦ dftMatrixFin (q i)) =
        piKronecker (fun i : Fin k ↦ Rmat i + Cmat i) := by
      congr 1; funext i; exact hrader_eq i
    rw [h1, piKronecker_add_dft]
    have hdisj : Disjoint Low High := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
    have hun : (Finset.univ : Finset (Finset (Fin k))) = Low ∪ High := by
      ext S; simp only [Low, High, Finset.mem_univ, Finset.mem_union, Finset.mem_filter,
        true_and, true_iff]
      exact lt_or_ge S.card s
    conv_lhs => rw [hun, Finset.sum_union hdisj]
  have hLow_card_le : (Low.card : ℝ) ≤ X ^ s := by
    refine card_filter_lt_le_pow.trans (pow_le_pow_left₀ (by positivity) ?_ s)
    have hk1 : ((k + 1 : ℕ) : ℝ) ≤ X := by
      push_cast
      have h6 : 6 * X / Real.log X ≤ X / 2 := by
        rw [div_le_div_iff₀ hlogX_pos (by norm_num)]
        nlinarith only [hlogX_ge, hX_pos]
      have hX_ge2 : (2 : ℝ) ≤ X := by
        have h1 : (2 : ℝ) ≤ Real.exp (10 ^ 11 : ℝ) := by
          linarith [Real.add_one_le_exp (10 ^ 11 : ℝ)]
        linarith only [h1, hX_exp]
      linarith only [hk_le_6, h6, hX_ge2]
    exact hk1
  have hrc_M : (rowColumnRigidity (dftMatrix M) rM : ℝ) ≤ (N : ℝ) ^ (ε / 2) := by
    rw [rowColumnRigidity_dftMatrix_prod_eq_piKronecker q hcop rM, hFM_eq]
    have hstep1 : rowColumnRigidity
        ((∑ S ∈ Low, piKronecker fun i : Fin k ↦ if i ∈ S then Rmat i else Cmat i) + HighMat)
        (rLow + rHigh) ≤
        ∑ S ∈ Low, rowColumnRigidity
          (piKronecker fun i : Fin k ↦ if i ∈ S then Rmat i else Cmat i) (rLowOf S) := by
      refine (rowColumnRigidity_add_le _ _ rLow rHigh).trans ?_
      rw [rowColumnRigidity_eq_zero_of_rank_le (le_rfl : HighMat.rank ≤ rHigh), add_zero]
      exact rowColumnRigidity_sum_le Low _ rLowOf
    have hstep2 : (rowColumnRigidity
        ((∑ S ∈ Low, piKronecker fun i : Fin k ↦ if i ∈ S then Rmat i else Cmat i) + HighMat)
        (rLow + rHigh) : ℝ) ≤ (Low.card : ℝ) * ((d : ℝ) ^ s * (M : ℝ) ^ (ε / 16)) := by
      calc (rowColumnRigidity _ (rLow + rHigh) : ℝ)
          ≤ ∑ S ∈ Low, (rowColumnRigidity
              (piKronecker fun i : Fin k ↦ if i ∈ S then Rmat i else Cmat i) (rLowOf S) : ℝ) := by
            exact_mod_cast hstep1
        _ ≤ ∑ _S ∈ Low, ((d : ℝ) ^ s * (M : ℝ) ^ (ε / 16)) :=
            Finset.sum_le_sum fun S hS ↦ (hrLow_spec S hS).2
        _ = (Low.card : ℝ) * ((d : ℝ) ^ s * (M : ℝ) ^ (ε / 16)) := by simp
    refine hstep2.trans ?_
    have hXd_le : (Low.card : ℝ) * (d : ℝ) ^ s ≤ (N : ℝ) ^ (ε / 4) := by
      have h1 : (Low.card : ℝ) * (d : ℝ) ^ s ≤ Real.exp (3 * (s : ℝ) * Real.log X) := by
        have hXd : (Low.card : ℝ) * (d : ℝ) ^ s ≤ X ^ s * (X ^ (2 : ℕ)) ^ s := by
          refine mul_le_mul hLow_card_le ?_ (by positivity) (by positivity)
          refine pow_le_pow_left₀ hd_pos.le ?_ s
          exact hd_le_Xrpow.trans (by
            rw [← Real.rpow_natCast]
            exact Real.rpow_le_rpow_of_exponent_le hX_ge1 (by dsimp only [δ]; norm_num))
        have hX3 : X ^ s * (X ^ (2 : ℕ)) ^ s = Real.exp (3 * (s : ℝ) * Real.log X) := by
          rw [← mul_pow, ← pow_succ', ← Real.exp_log (pow_pos hX_pos _), Real.log_pow,
            ← Real.exp_nat_mul]
          congr 1; push_cast; ring
        exact hXd.trans_eq hX3
      have h2 : 3 * (s : ℝ) * Real.log X ≤ (ε / 4) * X := by
        have h1ε_le : (1 / ε) ≤ X ^ (δ / 8) := by
          have h12 : (1 : ℝ) ≤ 1 / ε := by linarith only [h1ε_gt2]
          have hpow1 : (1 / ε) ^ K₀ ≤ X := by
            have : 1 * (1 / ε) ^ K₀ ≤ C₀ * (1 / ε) ^ K₀ :=
              mul_le_mul_of_nonneg_right hC₀_ge1 (by positivity)
            linarith only [this, hlogN_ge]
          have hpow2 := Real.rpow_le_rpow (by positivity) hpow1
            (by dsimp only [δ]; norm_num : 0 ≤ δ / 8)
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at hpow2
          have hK : (K₀ : ℝ) * (δ / 8) = 5 := by dsimp only [K₀, δ]; norm_num
          rw [hK, show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hpow2
          exact (le_self_pow₀ h12 (by norm_num)).trans hpow2
        have h12_le : (12 : ℝ) ≤ X ^ (δ / 2) := by
          linarith only [hexp200 (by dsimp only [δ]; norm_num : 200 ≤
            (δ / 2) * 10 ^ 11), exp_200_gt]
        have h3 : 12 * (1 / ε) * X ^ (3 * δ / 8) ≤ X := by
          calc 12 * (1 / ε) * X ^ (3 * δ / 8)
              ≤ X ^ (δ / 2) * X ^ (δ / 8) * X ^ (3 * δ / 8) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul h12_le h1ε_le (by positivity) (by positivity)) (by positivity)
            _ = X ^ δ := by
                rw [← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos]; congr 1; ring
            _ ≤ X := by
                simpa using Real.rpow_le_rpow_of_exponent_le hX_ge1
                  (by dsimp only [δ]; norm_num : δ ≤ 1)
        have h4 : 3 * X ^ (3 * δ / 8) ≤ (ε / 4) * X := by
          have hmul := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ ε / 4)
          have hl : (ε / 4) * (12 * (1 / ε) * X ^ (3 * δ / 8)) = 3 * X ^ (3 * δ / 8) := by
            field_simp [hε0.ne']; ring
          linarith only [hmul, hl]
        linarith only [hslogX_le, h4]
      exact h1.trans (by
        rw [Real.rpow_def_of_pos hN_pos, mul_comm X]
        exact Real.exp_le_exp.mpr h2)
    have hM_eps : (M : ℝ) ^ (ε / 16) ≤ (N : ℝ) ^ (ε / 4) := by
      calc (M : ℝ) ^ (ε / 16) ≤ ((N : ℝ) ^ (2 : ℕ)) ^ (ε / 16) :=
            Real.rpow_le_rpow (by positivity) hM_le_N2 (by positivity)
        _ = (N : ℝ) ^ (ε / 8) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]; congr 1; ring
        _ ≤ (N : ℝ) ^ (ε / 4) :=
            Real.rpow_le_rpow_of_exponent_le (by
              have : (1 : ℝ) ≤ Real.exp X := Real.one_le_exp hX_pos.le
              rwa [Real.exp_log hN_pos] at this) (by linarith only [hε0])
    calc (Low.card : ℝ) * ((d : ℝ) ^ s * (M : ℝ) ^ (ε / 16))
        = ((Low.card : ℝ) * (d : ℝ) ^ s) * (M : ℝ) ^ (ε / 16) := by ring
      _ ≤ (N : ℝ) ^ (ε / 4) * (N : ℝ) ^ (ε / 4) :=
          mul_le_mul hXd_le hM_eps (by positivity) (by positivity)
      _ = (N : ℝ) ^ (ε / 2) := by rw [← Real.rpow_add hN_pos]; congr 1; ring
  -- Bound 2 * rM ≤ ⌊N / exp(ε^4 * X^(δ / 4))⌋₊
  have h2rM_le : 2 * rM ≤
      ⌊(N : ℝ) / Real.exp (ε ^ (4 : ℝ) * X ^ (δ / 4))⌋₊ := by
    refine Nat.le_floor ?_
    have hrLow_le : (rLow : ℝ) ≤ (M : ℝ) * Real.exp (-(X ^ (δ / 3))) := by
      have hsum : (rLow : ℝ) ≤
        (Low.card : ℝ) * (4 * (M : ℝ) * Real.exp (-4 * X ^ (3 * δ / 8))) := by
        dsimp only [rLow]; rw [Nat.cast_sum]
        calc ∑ S ∈ Low, (rLowOf S : ℝ)
            ≤ ∑ _S ∈ Low, (4 * (M : ℝ) * Real.exp (-4 * X ^ (3 * δ / 8))) :=
              Finset.sum_le_sum fun S hS ↦ (hrLow_spec S hS).1
          _ = _ := by simp
      have hcard_exp : (Low.card : ℝ) ≤ Real.exp (X ^ (3 * δ / 8)) := by
        calc (Low.card : ℝ) ≤ X ^ s := hLow_card_le
          _ = Real.exp ((s : ℝ) * Real.log X) := by
              rw [← Real.exp_log (pow_pos hX_pos s), Real.log_pow]
          _ ≤ Real.exp (X ^ (3 * δ / 8)) := Real.exp_le_exp.mpr hslogX_le
      have h4_le : (4 : ℝ) ≤ Real.exp (X ^ (3 * δ / 8)) := by
        have h1 : (4 : ℝ) ≤ Real.exp 2 := by
          have he : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
          rw [show (2 : ℝ) = (2 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
          calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
            _ ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) he 2
        have h2 : (2 : ℝ) ≤ X ^ (3 * δ / 8) := by
          linarith only [hexp200 (by dsimp only [δ]; norm_num : 200 ≤ (3 * δ / 8) * 10 ^ 11),
            exp_200_gt]
        exact h1.trans (Real.exp_le_exp.mpr h2)
      have h38_ge : X ^ (δ / 3) ≤ X ^ (3 * δ / 8) :=
        Real.rpow_le_rpow_of_exponent_le hX_ge1 (by dsimp only [δ]; norm_num)
      calc (rLow : ℝ)
          ≤ Real.exp (X ^ (3 * δ / 8)) * (Real.exp (X ^ (3 * δ / 8)) * (M : ℝ) *
              Real.exp (-4 * X ^ (3 * δ / 8))) :=
            hsum.trans (mul_le_mul hcard_exp
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right h4_le (by positivity)) (Real.exp_pos _).le)
              (by positivity) (Real.exp_pos _).le)
        _ = (M : ℝ) * (Real.exp (X ^ (3 * δ / 8)) * Real.exp (X ^ (3 * δ / 8)) *
              Real.exp (-4 * X ^ (3 * δ / 8))) := by ring
        _ = (M : ℝ) * Real.exp (-2 * X ^ (3 * δ / 8)) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 2; ring
        _ ≤ (M : ℝ) * Real.exp (-(X ^ (δ / 3))) :=
            mul_le_mul_of_nonneg_left
              (Real.exp_le_exp.mpr (by linarith only [h38_ge, Real.rpow_pos_of_pos hX_pos (δ / 3)]))
              (by positivity)
    have hrHigh_le : (rHigh : ℝ) ≤ (M : ℝ) * Real.exp (-(X ^ (δ / 3))) :=
      hHigh_rank.trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by linarith only [hs_ge_half])) (by positivity))
    have h2rM_M : ((2 * rM : ℕ) : ℝ) ≤ 4 * (M : ℝ) * Real.exp (-(X ^ (δ / 3))) := by
      push_cast [rM]
      linarith only [hrLow_le, hrHigh_le]
    have h8d_le : 8 * (d : ℝ) ≤ Real.exp ((1 / 2 : ℝ) * X ^ (δ / 3)) := by
      have h1 : 8 * (d : ℝ) ≤ Real.exp (2 * Real.log X + 3) := by
        have hd_X2 : (d : ℝ) ≤ X ^ (2 : ℕ) :=
          hd_le_Xrpow.trans (by
            rw [← Real.rpow_natCast]
            exact Real.rpow_le_rpow_of_exponent_le hX_ge1 (by dsimp only [δ]; norm_num))
        have h8 : (8 : ℝ) ≤ Real.exp 3 := by
          have he : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
          rw [show (3 : ℝ) = (3 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
          calc (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
            _ ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) he 3
        calc 8 * (d : ℝ) ≤ Real.exp 3 * X ^ (2 : ℕ) := mul_le_mul h8 hd_X2 hd_pos.le (by positivity)
          _ = Real.exp 3 * Real.exp (2 * Real.log X) := by
              rw [← Real.exp_log (pow_pos hX_pos 2), Real.log_pow]; norm_num
          _ = Real.exp (2 * Real.log X + 3) := by rw [← Real.exp_add]; congr 1; ring
      have h2 : 2 * Real.log X + 3 ≤ (1 / 2 : ℝ) * X ^ (δ / 3) := by
        have hlog1 := log_le_rpow_div_cyc hX_pos (by dsimp only [δ]; norm_num : 0 < δ / 6)
        have h6 : (12 * 10 ^ 7 : ℝ) ≤ (1 / 4 : ℝ) * X ^ (δ / 6) := by
          linarith only [hexp200 (by dsimp only [δ]; norm_num : 200 ≤
            (δ / 6) * 10 ^ 11), exp_200_gt]
        have h2log : 2 * Real.log X ≤ (1 / 4 : ℝ) * X ^ (δ / 3) := by
          calc 2 * Real.log X ≤ (12 * 10 ^ 7 : ℝ) * X ^ (δ / 6) := by
                have heq : 2 * (X ^ (δ / 6) / (δ / 6)) = (12 * 10 ^ 7 : ℝ) * X ^ (δ / 6) := by
                  dsimp only [δ]; ring
                linarith only [hlog1, heq]
            _ ≤ ((1 / 4 : ℝ) * X ^ (δ / 6)) * X ^ (δ / 6) :=
                mul_le_mul_of_nonneg_right h6 (by positivity)
            _ = (1 / 4 : ℝ) * X ^ (δ / 3) := by
                rw [mul_assoc, ← Real.rpow_add hX_pos]; congr 2; ring
        have h3_le : (3 : ℝ) ≤ (1 / 4 : ℝ) * X ^ (δ / 3) := by
          linarith only [hexp200 (by dsimp only [δ]; norm_num : 200 ≤
            (δ / 3) * 10 ^ 11), exp_200_gt]
        linarith only [h2log, h3_le]
      exact h1.trans (Real.exp_le_exp.mpr h2)
    have hgap34 : ε ^ (4 : ℝ) * X ^ (δ / 4) ≤ (1 / 2 : ℝ) * X ^ (δ / 3) := by
      have hε4_le1 : ε ^ (4 : ℝ) ≤ 1 :=
        Real.rpow_le_one hε0.le (by linarith only [hε_half]) (by norm_num)
      have h2_le : (2 : ℝ) ≤ X ^ (δ / 12) := by
        linarith only [hexp200 (by dsimp only [δ]; norm_num : 200 ≤ (δ / 12) * 10 ^ 11), exp_200_gt]
      have hX34 : X ^ (δ / 4) ≤ (1 / 2 : ℝ) * X ^ (δ / 3) := by
        have h1 : 2 * X ^ (δ / 4) ≤ X ^ (δ / 12) * X ^ (δ / 4) :=
          mul_le_mul_of_nonneg_right h2_le (by positivity)
        rw [← Real.rpow_add hX_pos] at h1
        have hexp : δ / 12 + δ / 4 = δ / 3 := by ring
        rw [hexp] at h1
        linarith only [h1]
      calc ε ^ (4 : ℝ) * X ^ (δ / 4) ≤ 1 * X ^ (δ / 4) :=
            mul_le_mul_of_nonneg_right hε4_le1 (by positivity)
        _ = X ^ (δ / 4) := one_mul _
        _ ≤ (1 / 2 : ℝ) * X ^ (δ / 3) := hX34
    have hM_r : (M : ℝ) ≤ 2 * (d : ℝ) * (N : ℝ) := by exact_mod_cast hM_hi
    calc ((2 * rM : ℕ) : ℝ)
        ≤ 4 * (2 * (d : ℝ) * (N : ℝ)) * Real.exp (-(X ^ (δ / 3))) :=
          h2rM_M.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hM_r (by norm_num)) (Real.exp_pos _).le)
      _ = (N : ℝ) * ((8 * (d : ℝ)) * Real.exp (-(X ^ (δ / 3)))) := by ring
      _ ≤ (N : ℝ) * (Real.exp ((1 / 2 : ℝ) * X ^ (δ / 3)) * Real.exp (-(X ^ (δ / 3)))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right h8d_le (Real.exp_pos _).le) hN_pos.le
      _ = (N : ℝ) * Real.exp (-((1 / 2 : ℝ) * X ^ (δ / 3))) := by
          rw [← Real.exp_add]; congr 2; ring
      _ ≤ (N : ℝ) * Real.exp (-(ε ^ (4 : ℝ) * X ^ (δ / 4))) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hgap34])) hN_pos.le
      _ = (N : ℝ) / Real.exp (ε ^ (4 : ℝ) * X ^ (δ / 4)) := by
          rw [Real.exp_neg, ← div_eq_mul_inv]
  -- Finish via Bluestein (rowColumnRigidity_dftMatrix_le_sq_of_two_mul_le)
  have hδ4 : (1 : ℝ) / (4 * 10 ^ 7) = δ / 4 := by dsimp only [δ]; ring
  rw [hδ4]
  have hblue := rowColumnRigidity_dftMatrix_le_sq_of_two_mul_le hM_lo rM
  calc (rowColumnRigidity (dftMatrix N)
          ⌊(N : ℝ) / Real.exp (ε ^ (4 : ℝ) * X ^ (δ / 4))⌋₊ : ℝ)
      ≤ (rowColumnRigidity (dftMatrix N) (2 * rM) : ℝ) :=
        Nat.cast_le.mpr (rowColumnRigidity_anti (dftMatrix N) h2rM_le)
    _ ≤ ((rowColumnRigidity (dftMatrix M) rM : ℝ)) ^ (2 : ℕ) := by exact_mod_cast hblue
    _ ≤ ((N : ℝ) ^ (ε / 2)) ^ (2 : ℕ) := pow_le_pow_left₀ (by positivity) hrc_M 2
    _ = (N : ℝ) ^ ε := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]; congr 1; ring

end MainDFTBound

end Papers.arxiv_2103_05631
