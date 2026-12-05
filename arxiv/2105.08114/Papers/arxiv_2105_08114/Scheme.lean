module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun-Woo Tak, Sang-Hyo Kim, Yongjune Kim,
   Jong-Seon No, "Weakly Private Information Retrieval Under R\'enyi Divergence",
   arXiv:2105.08114 (v1), https://arxiv.org/abs/2105.08114. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_08114.Defs

import Mathlib.Data.Nat.Choose.Sum
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Symmetric TSC and Alternative Subset-Sum Probabilistic PIR Schemes

Concrete construction and analysis of the unified subset-sum probabilistic private information
retrieval (PIR) protocol (`1 ≤ L ≤ N - 1`, `M = N (L + 1)^{K - 1}`) and its symmetric Tian–Sun–Chen
(TSC) specialization (`L = N - 1`, `M = N ^ K`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2105_08114.stepOptionCount`, `sum_stepOptionCount`, `tscOptionCount_eq`,
  `sum_stepOptionCount_tsc`, `altOptionCount_lt_tscOptionCount`: step-by-step and total option
  counts $N (L + 1)^{K - 1}$ and $N ^ K$.
- `Papers.arxiv_2105_08114.SubsetSumQuery`, `emptyQuery`, `evalSubsetSumQuery`,
  `map_evalSubsetSumQuery_uniform`, `symbolEntropy_evalSubsetSumQuery`: subset-sum query carrier
  and exact uniform marginal / unit symbol entropy of non-empty queries.
- `Papers.arxiv_2105_08114.sideQueryEquiv`, `liftSideQuery`, `subsetSumPIRProtocol`,
  `symmetricTSCProtocol`: canonical option indexing and probabilistic PIR protocol constructions.
- `Papers.arxiv_2105_08114.subsetSumPIRProtocol_isDecodable`,
  `subsetSumPIRProtocol_isEntropyCorrect`, `subsetSumPIRProtocol_optionDownloadCost`,
  `subsetSumPIRProtocol_expectedDownloadCost`, `subsetSumPIRProtocol_existsUnique_query_eq`,
  `subsetSumPIRProtocol_card_filter_emptyQuery`: exact decodability, conditional-entropy
  correctness, two-valued option download costs, affine expected download cost, and query fiber
  bijections (along with `symmetricTSCProtocol` specializations).

## Source correspondence

In `PIR.tex` (`arXiv:2105.08114v1`):
- Section II.C (`\label{table_NK}`, equations (12) and (45)): `stepOptionCount`,
  `tscOptionCount_eq`, `sum_stepOptionCount_tsc`, `symmetricTSCProtocol`,
  `symmetricTSCProtocol_isDecodable`, `symmetricTSCProtocol_isEntropyCorrect`,
  `symmetricTSCProtocol_optionDownloadCost`, `symmetricTSCProtocol_expectedDownloadCost`.
- Section IV.A–IV.B (`\label{table_N3K2_alt}`,
  equations (26)–(31)): `sum_stepOptionCount`, `altOptionCount_lt_tscOptionCount`,
  `subsetSumPIRProtocol`, `subsetSumPIRProtocol_isDecodable`,
  `subsetSumPIRProtocol_optionDownloadCost`, `subsetSumPIRProtocol_expectedDownloadCost`,
  `subsetSumPIRProtocol_existsUnique_query_eq`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2105_08114

/-! ### Step-by-step query option counts -/

/-- Number of query options $N L^k \binom{K - 1}{k}$ generated at step $k + 1$ ($0 \le k \le K - 1$)
for $N$ databases, $K$ messages, and message length $L$. -/
def stepOptionCount (N K L k : ℕ) : ℕ :=
  N * L ^ k * (K - 1).choose k

/-- Definitional unfolding of `stepOptionCount`. -/
lemma stepOptionCount_def (N K L k : ℕ) :
    stepOptionCount N K L k = N * L ^ k * (K - 1).choose k := by rfl

/-- Summing `stepOptionCount N K L k` over $0 \le k < K$ yields $N (L + 1)^{K - 1}$ when
$K \ge 1$. -/
theorem sum_stepOptionCount {N K L : ℕ} (hK : 1 ≤ K) :
    ∑ k ∈ Finset.range K, stepOptionCount N K L k = N * (L + 1) ^ (K - 1) := by
  have hK1 : K - 1 + 1 = K := Nat.sub_add_cancel hK
  rw [add_pow L 1 (K - 1), hK1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [stepOptionCount_def, one_pow, mul_one, Nat.cast_id, mul_assoc]

/-- For $N \ge 1$ and $K \ge 1$, specializing $L = N - 1$ gives $N ((N - 1) + 1)^{K - 1} = N^K$. -/
theorem tscOptionCount_eq {N K : ℕ} (hN : 1 ≤ N) (hK : 1 ≤ K) :
    N * (N - 1 + 1) ^ (K - 1) = N ^ K := by
  rw [Nat.sub_add_cancel hN, ← pow_succ', Nat.sub_add_cancel hK]

/-- Total number of query options across all $K$ steps of the symmetric TSC scheme equals $N^K$. -/
theorem sum_stepOptionCount_tsc {N K : ℕ} (hN : 1 ≤ N) (hK : 1 ≤ K) :
    ∑ k ∈ Finset.range K, stepOptionCount N K (N - 1) k = N ^ K := by
  rw [sum_stepOptionCount hK, tscOptionCount_eq hN hK]

/-- For shorter message lengths $L < N - 1$ with $N \ge 1$ and $K \ge 2$, the alternative scheme has
strictly fewer options than the symmetric TSC scheme: $N (L + 1)^{K - 1} < N^K$. -/
theorem altOptionCount_lt_tscOptionCount {N K L : ℕ} (hN : 1 ≤ N) (hLN : L < N - 1)
    (hK : 2 ≤ K) :
    N * (L + 1) ^ (K - 1) < N ^ K := by
  rw [← tscOptionCount_eq hN (by omega), Nat.sub_add_cancel hN]
  exact Nat.mul_lt_mul_of_pos_left
    (Nat.pow_lt_pow_left (by omega : L + 1 < N) (by omega : K - 1 ≠ 0)) hN

/-! ### Subset-sum query carrier, evaluation, and uniform symbol entropy -/

/-- A subset-sum query over $K$ messages of length $L$, selecting at most one symbol index in
`Fin L` from each message `i : Fin K`. -/
abbrev SubsetSumQuery (K L : ℕ) : Type :=
  Fin K → Option (Fin L)

/-- Cardinality $(L + 1)^K$ of `SubsetSumQuery K L`. -/
lemma card_subsetSumQuery (K L : ℕ) :
    Fintype.card (SubsetSumQuery K L) = (L + 1) ^ K := by
  simp [SubsetSumQuery, Fintype.card_option]

/-- The empty query $\emptyset$, requesting no symbols from any message. -/
def emptyQuery (K L : ℕ) : SubsetSumQuery K L :=
  fun _ ↦ none

/-- Definitional unfolding of `emptyQuery`. -/
lemma emptyQuery_def (K L : ℕ) : emptyQuery K L = fun _ ↦ none := by rfl

@[simp, grind =]
lemma emptyQuery_apply (K L : ℕ) (i : Fin K) : emptyQuery K L i = none := by rfl

/-- Support $\{i \in \mathrm{Fin}\,K \mid q(i) \ne \mathrm{none}\}$ of a subset-sum query `q`. -/
def querySupport {K L : ℕ} (q : SubsetSumQuery K L) : Finset (Fin K) :=
  Finset.univ.filter (fun i ↦ q i ≠ none)

/-- Definitional unfolding of `querySupport`. -/
lemma querySupport_def {K L : ℕ} (q : SubsetSumQuery K L) :
    querySupport q = Finset.univ.filter (fun i ↦ q i ≠ none) := by rfl

@[simp, grind =]
lemma mem_querySupport {K L : ℕ} {q : SubsetSumQuery K L} {i : Fin K} :
    i ∈ querySupport q ↔ q i ≠ none := by
  simp [querySupport]

@[simp]
lemma querySupport_emptyQuery (K L : ℕ) :
    querySupport (emptyQuery K L) = ∅ := by
  simp [querySupport]

@[simp]
lemma querySupport_eq_empty_iff {K L : ℕ} {q : SubsetSumQuery K L} :
    querySupport q = ∅ ↔ q = emptyQuery K L := by
  rw [Finset.eq_empty_iff_forall_notMem]
  simp [funext_iff, emptyQuery_def]

lemma card_querySupport_eq_zero_iff {K L : ℕ} {q : SubsetSumQuery K L} :
    (querySupport q).card = 0 ↔ q = emptyQuery K L := by
  rw [Finset.card_eq_zero, querySupport_eq_empty_iff]

private lemma ne_emptyQuery_iff {K L : ℕ} {q : SubsetSumQuery K L} :
    q ≠ emptyQuery K L ↔ ∃ (i : Fin K) (ℓ : Fin L), q i = some ℓ := by
  constructor
  · intro hne
    have hnotall : ¬ ∀ i : Fin K, q i = none := by
      intro hall
      exact hne (funext hall)
    push Not at hnotall
    obtain ⟨i, hi⟩ := hnotall
    obtain ⟨ℓ, hℓ⟩ := Option.ne_none_iff_exists'.1 hi
    exact ⟨i, ℓ, hℓ⟩
  · rintro ⟨i, ℓ, hi⟩ hEq
    rw [hEq, emptyQuery_apply] at hi
    simp at hi

/-- Database answer $\sum_{i : \mathrm{Fin}\,K} W_i(q(i))$ evaluating a subset-sum query `q` on
stored messages `W`. -/
def evalSubsetSumQuery {K L : ℕ} {A : Type*} [AddCommMonoid A] (W : Fin K → Fin L → A)
    (q : SubsetSumQuery K L) : A :=
  ∑ i : Fin K, match q i with
    | none => 0
    | some ℓ => W i ℓ

/-- Definitional unfolding of `evalSubsetSumQuery`. -/
lemma evalSubsetSumQuery_def {K L : ℕ} {A : Type*} [AddCommMonoid A] (W : Fin K → Fin L → A)
    (q : SubsetSumQuery K L) :
    evalSubsetSumQuery W q =
      ∑ i : Fin K, match q i with | none => 0 | some ℓ => W i ℓ := by rfl

@[simp, grind =]
lemma evalSubsetSumQuery_emptyQuery {K L : ℕ} {A : Type*} [AddCommMonoid A]
    (W : Fin K → Fin L → A) :
    evalSubsetSumQuery W (emptyQuery K L) = 0 := by
  simp [evalSubsetSumQuery]

/-- Updating a query `q` at an unused message index `θ` (`q θ = none`) to `some ℓ` adds `W θ ℓ` to
its subset-sum evaluation. -/
theorem evalSubsetSumQuery_update_of_eq_none {K L : ℕ} {A : Type*} [AddCommMonoid A]
    (W : Fin K → Fin L → A) {q : SubsetSumQuery K L} {θ : Fin K} (hq : q θ = none) (ℓ : Fin L) :
    evalSubsetSumQuery W (Function.update q θ (some ℓ)) = W θ ℓ + evalSubsetSumQuery W q := by
  classical
  rw [evalSubsetSumQuery_def, evalSubsetSumQuery_def]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ θ)]
  conv_rhs => rw [← Finset.add_sum_erase _ _ (Finset.mem_univ θ)]
  simp only [Function.update_self, hq, zero_add]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hne : i ≠ θ := Finset.ne_of_mem_erase hi
  simp [hne]

/-- Over a finite abelian group `A`, evaluating any non-empty subset-sum query `q` on a uniformly
random database `W` produces a uniformly random symbol in `A`. -/
theorem map_evalSubsetSumQuery_uniform {K L : ℕ} (A : Type*) [AddCommGroup A] [Fintype A]
    {q : SubsetSumQuery K L} (hq : q ≠ emptyQuery K L) :
    (PMF.uniformFintype (Fin K → Fin L → A)).map (fun W ↦ evalSubsetSumQuery W q) =
      PMF.uniformFintype A := by
  classical
  obtain ⟨i₀, ℓ₀, hq₀⟩ := ne_emptyQuery_iff.1 hq
  let P := {p : Fin K × Fin L // p ≠ (i₀, ℓ₀)}
  let baseOf : (P → A) → (Fin K → Fin L → A) :=
    fun f i ℓ ↦ if h : (i, ℓ) = (i₀, ℓ₀) then 0 else f ⟨(i, ℓ), h⟩
  let rest : (P → A) → A := fun f ↦ evalSubsetSumQuery (baseOf f) q
  let e : A × (P → A) ≃ (Fin K → Fin L → A) :=
    { toFun := fun ⟨a, f⟩ i ℓ ↦ if h : (i, ℓ) = (i₀, ℓ₀) then a - rest f else f ⟨(i, ℓ), h⟩
      invFun := fun W ↦ (W i₀ ℓ₀ + rest (fun p ↦ W p.1.1 p.1.2), fun p ↦ W p.1.1 p.1.2)
      left_inv := fun ⟨a, f⟩ ↦ by
        have hproj : (fun p : P ↦ (if h : (p.1.1, p.1.2) = (i₀, ℓ₀) then a - rest f
            else f ⟨(p.1.1, p.1.2), h⟩)) = f := by
          funext ⟨⟨i, ℓ⟩, hp⟩
          simp [hp]
        refine Prod.ext ?_ hproj
        simp only [↓reduceDIte, hproj, sub_add_cancel]
      right_inv := fun W ↦ by
        funext i ℓ
        by_cases h : (i, ℓ) = (i₀, ℓ₀)
        · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
          simp
        · simp [h] }
  have heval : ∀ (a : A) (f : P → A), evalSubsetSumQuery (e (a, f)) q = a := fun a f ↦ by
    have h1 : evalSubsetSumQuery (e (a, f)) q = (a - rest f) +
        ∑ i ∈ Finset.univ.erase i₀, match q i with
          | none => 0 | some ℓ => e (a, f) i ℓ := by
      rw [evalSubsetSumQuery_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
      congr 1
      change (match q i₀ with | none => 0 | some ℓ => e (a, f) i₀ ℓ) = a - rest f
      rw [hq₀]
      simp [e]
    have h2 : rest f = 0 + ∑ i ∈ Finset.univ.erase i₀, match q i with
        | none => 0 | some ℓ => baseOf f i ℓ := by
      dsimp [rest]
      rw [evalSubsetSumQuery_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
      congr 1
      rw [hq₀]
      simp [baseOf]
    have hsum : (∑ i ∈ Finset.univ.erase i₀, match q i with
          | none => 0 | some ℓ => e (a, f) i ℓ) =
        ∑ i ∈ Finset.univ.erase i₀, match q i with
          | none => 0 | some ℓ => baseOf f i ℓ := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hne : i ≠ i₀ := Finset.ne_of_mem_erase hi
      cases q i with
      | none => rfl
      | some ℓ =>
        have hp : (i, ℓ) ≠ (i₀, ℓ₀) := fun hEq ↦ hne (Prod.mk.inj hEq).1
        simp only [e, baseOf, Equiv.coe_fn_mk, hp, ↓reduceDIte]
    rw [h1, hsum]
    rw [zero_add] at h2
    rw [← h2, sub_add_cancel]
  ext v
  rw [PMF.map_apply, PMF.uniformFintype_apply, tsum_fintype]
  simp only [PMF.uniformFintype_apply]
  rw [← e.sum_comp, Fintype.sum_prod_type, Finset.sum_eq_single v]
  · simp only [heval, ↓reduceIte, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← Fintype.card_congr e, Fintype.card_prod, Nat.cast_mul,
      ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.2 Fintype.card_ne_zero))
        (Or.inl (ENNReal.natCast_ne_top _)),
      mul_comm ((Fintype.card A : ℝ≥0∞)⁻¹) _, ← mul_assoc,
      ENNReal.mul_inv_cancel (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
        (ENNReal.natCast_ne_top _), one_mul]
  · intro u _ hne
    refine Finset.sum_eq_zero fun f _ ↦ ?_
    simp [heval, hne.symm]
  · simp

/-- Over a nontrivial finite abelian group `A`, the symbol entropy of evaluating `q` on a uniform
database is `0` for the empty query and `1` for every non-empty subset-sum query. -/
theorem symbolEntropy_evalSubsetSumQuery (A : Type*) [AddCommGroup A] [Fintype A] [Nontrivial A]
    {K L : ℕ} (q : SubsetSumQuery K L) :
    symbolEntropy A
      ((PMF.uniformFintype (Fin K → Fin L → A)).map (fun W ↦ evalSubsetSumQuery W q)) =
      if q = emptyQuery K L then 0 else 1 := by
  by_cases hq : q = emptyQuery K L
  · subst hq
    simp only [↓reduceIte, evalSubsetSumQuery_emptyQuery]
    rw [show (fun _ : Fin K → Fin L → A ↦ (0 : A)) = Function.const _ 0 from rfl,
      PMF.map_const, symbolEntropy_pure]
  · simp only [hq, ↓reduceIte]
    rw [map_evalSubsetSumQuery_uniform A hq, symbolEntropy_uniform_self]

/-! ### Canonical option indexing, side-query lifting, and unified PIR protocol -/

/-- Equivalence between side-query indices `Fin ((L + 1) ^ (K - 1))` and interference subset-sum
queries `SubsetSumQuery (K - 1) L`, sending index `0` to `emptyQuery (K - 1) L`. -/
def sideQueryEquiv (K L : ℕ) : Fin ((L + 1) ^ (K - 1)) ≃ SubsetSumQuery (K - 1) L :=
  let e₀ := (Fintype.equivFinOfCardEq (card_subsetSumQuery (K - 1) L)).symm
  let z₀ : Fin ((L + 1) ^ (K - 1)) := ⟨0, pow_pos (Nat.succ_pos L) (K - 1)⟩
  (Equiv.swap z₀ (e₀.symm (emptyQuery (K - 1) L))).trans e₀

lemma sideQueryEquiv_zero (K L : ℕ) :
    sideQueryEquiv K L ⟨0, pow_pos (Nat.succ_pos L) (K - 1)⟩ = emptyQuery (K - 1) L := by
  simp [sideQueryEquiv]

@[simp]
lemma sideQueryEquiv_symm_emptyQuery (K L : ℕ) :
    (sideQueryEquiv K L).symm (emptyQuery (K - 1) L) =
      ⟨0, pow_pos (Nat.succ_pos L) (K - 1)⟩ := by
  apply (sideQueryEquiv K L).injective
  rw [Equiv.apply_symm_apply, sideQueryEquiv_zero]

/-- A side-query index maps to `emptyQuery (K - 1) L` if and only if its value is `0`. -/
lemma sideQueryEquiv_eq_emptyQuery_iff {K L : ℕ} (idx : Fin ((L + 1) ^ (K - 1))) :
    sideQueryEquiv K L idx = emptyQuery (K - 1) L ↔ idx.1 = 0 := by
  constructor
  · intro h
    have hEq := congrArg (sideQueryEquiv K L).symm h
    rw [Equiv.symm_apply_apply, sideQueryEquiv_symm_emptyQuery] at hEq
    exact congrArg Fin.val hEq
  · intro h0
    have hidx : idx = ⟨0, pow_pos (Nat.succ_pos L) (K - 1)⟩ := Fin.ext h0
    rw [hidx, sideQueryEquiv_zero]

/-- Lifts an interference query `g : SubsetSumQuery (K - 1) L` across all $K - 1$ undesired
messages $i \ne \theta$, setting coordinate $\theta$ to `none`. -/
def liftSideQuery {K L : ℕ} (hK : 1 ≤ K) (θ : Fin K) (g : SubsetSumQuery (K - 1) L) :
    SubsetSumQuery K L :=
  fun i ↦
    if hi : i = θ then none
    else if hlt : i.1 < θ.1 then g ⟨i.1, by have := θ.2; omega⟩
    else g ⟨i.1 - 1, by have := i.2; have := Fin.val_ne_of_ne hi; omega⟩

/-- Definitional unfolding of `liftSideQuery`. -/
lemma liftSideQuery_def {K L : ℕ} (hK : 1 ≤ K) (θ : Fin K) (g : SubsetSumQuery (K - 1) L) :
    liftSideQuery hK θ g = fun i ↦
      if hi : i = θ then none
      else if hlt : i.1 < θ.1 then g ⟨i.1, by have := θ.2; omega⟩
      else g ⟨i.1 - 1, by have := i.2; have := Fin.val_ne_of_ne hi; omega⟩ := by rfl

/-- Projects a full query `q : SubsetSumQuery K L` onto the $K - 1$ coordinates $i \ne \theta$. -/
def projectSideQuery {K L : ℕ} (hK : 1 ≤ K) (θ : Fin K) (q : SubsetSumQuery K L) :
    SubsetSumQuery (K - 1) L :=
  fun j ↦
    if j.1 < θ.1 then q ⟨j.1, by have := j.2; omega⟩
    else q ⟨j.1 + 1, by have := j.2; omega⟩

@[simp, grind =]
lemma liftSideQuery_self {K L : ℕ} (hK : 1 ≤ K) (θ : Fin K) (g : SubsetSumQuery (K - 1) L) :
    liftSideQuery hK θ g θ = none := by
  simp [liftSideQuery]

@[simp, grind =]
lemma projectSideQuery_liftSideQuery {K L : ℕ} (hK : 1 ≤ K) (θ : Fin K)
    (g : SubsetSumQuery (K - 1) L) :
    projectSideQuery hK θ (liftSideQuery hK θ g) = g := by
  funext j
  simp only [projectSideQuery, liftSideQuery]
  by_cases hlt : j.1 < θ.1
  · have hne : (⟨j.1, by have := j.2; omega⟩ : Fin K) ≠ θ := by
      intro hEq
      have hv := congrArg Fin.val hEq
      simp only at hv
      omega
    simp [hlt, hne]
  · have hne : (⟨j.1 + 1, by have := j.2; omega⟩ : Fin K) ≠ θ := by
      intro hEq
      have hv := congrArg Fin.val hEq
      simp only at hv
      omega
    have hlt' : ¬ (j.1 + 1 < θ.1) := by omega
    simp [hlt, hne, hlt']

lemma liftSideQuery_injective {K L : ℕ} (hK : 1 ≤ K) (θ : Fin K) :
    Function.Injective (liftSideQuery (L := L) hK θ) :=
  Function.LeftInverse.injective (projectSideQuery_liftSideQuery hK θ)

@[simp]
lemma liftSideQuery_emptyQuery {K L : ℕ} (hK : 1 ≤ K) (θ : Fin K) :
    liftSideQuery hK θ (emptyQuery (K - 1) L) = emptyQuery K L := by
  funext i
  simp only [liftSideQuery, emptyQuery_apply]
  split_ifs <;> rfl

@[simp]
lemma liftSideQuery_eq_emptyQuery_iff {K L : ℕ} (hK : 1 ≤ K) (θ : Fin K)
    (g : SubsetSumQuery (K - 1) L) :
    liftSideQuery hK θ g = emptyQuery K L ↔ g = emptyQuery (K - 1) L := by
  rw [← liftSideQuery_emptyQuery hK θ]
  exact (liftSideQuery_injective hK θ).eq_iff

lemma liftSideQuery_projectSideQuery_of_eq_none {K L : ℕ} (hK : 1 ≤ K) {θ : Fin K}
    {q : SubsetSumQuery K L} (hq : q θ = none) :
    liftSideQuery hK θ (projectSideQuery hK θ q) = q := by
  funext i
  by_cases hi : i = θ
  · subst hi
    simp [hq]
  · have hval : i.1 ≠ θ.1 := Fin.val_ne_of_ne hi
    simp only [liftSideQuery, projectSideQuery, hi, ↓reduceDIte]
    by_cases hlt : i.1 < θ.1
    · simp [hlt]
    · have hlt' : ¬ (i.1 - 1 < θ.1) := by omega
      have hsub : (⟨i.1 - 1 + 1, by have := i.2; omega⟩ : Fin K) = i := by
        ext
        simp only
        omega
      simp [hlt, hlt', hsub]

/-- Every query `q : SubsetSumQuery K L` with `q θ = none` is the lift of a unique interference
query `g : SubsetSumQuery (K - 1) L`. -/
theorem existsUnique_liftSideQuery_of_eq_none {K L : ℕ} (hK : 1 ≤ K) {θ : Fin K}
    {q : SubsetSumQuery K L} (hq : q θ = none) :
    ∃! g : SubsetSumQuery (K - 1) L, liftSideQuery hK θ g = q :=
  ⟨projectSideQuery hK θ q, liftSideQuery_projectSideQuery_of_eq_none hK hq,
    fun g hg ↦ by rw [← hg, projectSideQuery_liftSideQuery]⟩

@[simp]
lemma projectSideQuery_emptyQuery {K L : ℕ} (hK : 1 ≤ K) (θ : Fin K) :
    projectSideQuery hK θ (emptyQuery K L) = emptyQuery (K - 1) L := by
  rw [← liftSideQuery_emptyQuery hK θ, projectSideQuery_liftSideQuery]

@[simp]
lemma projectSideQuery_update_self {K L : ℕ} (hK : 1 ≤ K) (θ : Fin K) (q : SubsetSumQuery K L)
    (v : Option (Fin L)) :
    projectSideQuery hK θ (Function.update q θ v) = projectSideQuery hK θ q := by
  funext j
  simp only [projectSideQuery]
  by_cases hlt : j.1 < θ.1
  · have hne : (⟨j.1, by have := j.2; omega⟩ : Fin K) ≠ θ := by
      intro hEq; have hv := congrArg Fin.val hEq; simp only at hv; omega
    simp [hlt, hne]
  · have hne : (⟨j.1 + 1, by have := j.2; omega⟩ : Fin K) ≠ θ := by
      intro hEq; have hv := congrArg Fin.val hEq; simp only at hv; omega
    simp [hlt, hne]

@[simp]
lemma card_querySupport_liftSideQuery {K L : ℕ} (hK : 1 ≤ K) (θ : Fin K)
    (g : SubsetSumQuery (K - 1) L) :
    (querySupport (liftSideQuery hK θ g)).card = (querySupport g).card := by
  symm
  refine Finset.card_bij (fun (j : Fin (K - 1)) _ ↦
    if j.1 < θ.1 then ⟨j.1, by have := j.2; omega⟩ else ⟨j.1 + 1, by have := j.2; omega⟩)
    ?_ ?_ ?_
  · intro j hj
    rw [mem_querySupport] at hj ⊢
    have h := congrFun (projectSideQuery_liftSideQuery hK θ g) j
    by_cases hlt : j.1 < θ.1
    · simp only [projectSideQuery, hlt, ↓reduceIte] at h ⊢
      rwa [h]
    · simp only [projectSideQuery, hlt, ↓reduceIte] at h ⊢
      rwa [h]
  · intro j₁ _ j₂ _ hEq
    have hv := congrArg Fin.val hEq
    split_ifs at hv <;> simp only at hv <;> exact Fin.ext (by omega)
  · intro i hi
    rw [mem_querySupport] at hi
    have hne : i ≠ θ := fun hEq ↦ hi (hEq ▸ liftSideQuery_self hK θ g)
    have hval : i.1 ≠ θ.1 := Fin.val_ne_of_ne hne
    by_cases hlt : i.1 < θ.1
    · refine ⟨⟨i.1, by have := θ.2; omega⟩, ?_, ?_⟩
      · rw [mem_querySupport]
        simpa [liftSideQuery, hne, hlt] using hi
      · simp [hlt]
    · refine ⟨⟨i.1 - 1, by have := i.2; omega⟩, ?_, ?_⟩
      · rw [mem_querySupport]
        simpa [liftSideQuery, hne, hlt] using hi
      · have hlt' : ¬ (i.1 - 1 < θ.1) := by omega
        simp only [hlt', ↓reduceIte]
        ext
        simp only
        omega

@[simp]
lemma querySupport_update_some {K L : ℕ} (q : SubsetSumQuery K L) (θ : Fin K) (ℓ : Fin L) :
    querySupport (Function.update q θ (some ℓ)) = insert θ (querySupport q) := by
  classical
  ext i
  simp only [mem_querySupport, Finset.mem_insert]
  by_cases hi : i = θ
  · subst hi
    simp
  · simp [hi]

lemma card_querySupport_update_of_eq_none {K L : ℕ} {q : SubsetSumQuery K L} {θ : Fin K}
    (hq : q θ = none) (ℓ : Fin L) :
    (querySupport (Function.update q θ (some ℓ))).card = (querySupport q).card + 1 := by
  classical
  have hnotmem : θ ∉ querySupport q := by simp [hq]
  rw [querySupport_update_some, Finset.card_insert_of_notMem hnotmem]

/-- Unified subset-sum probabilistic PIR protocol over $N \ge 2$ databases and $K \ge 1$ messages
of length $L$, with $M = N (L + 1)^{K - 1}$ query options (`m.1 < N` corresponding to Step 1 and
`N ≤ m.1` to Steps $2 \dots K$). -/
def subsetSumPIRProtocol (K N L : ℕ) (hN : 2 ≤ N) (hK : 1 ≤ K) (A : Type*) [AddCommGroup A] :
    ProbabilisticPIR K N (N * (L + 1) ^ (K - 1)) L A (SubsetSumQuery K L) A where
  query θ m n :=
    let r : ℕ := m.1 % N
    let g := sideQueryEquiv K L
      ⟨m.1 / N, (Nat.div_lt_iff_lt_mul (by omega : 0 < N)).2 (by simp [mul_comm])⟩
    let d : ℕ := (n.1 + N - r) % N
    if m.1 < N then
      if hd : d < L then Function.update (emptyQuery K L) θ (some ⟨d, hd⟩)
      else emptyQuery K L
    else
      if d = 0 then liftSideQuery hK θ g
      else if hd : d - 1 < L then Function.update (liftSideQuery hK θ g) θ (some ⟨d - 1, hd⟩)
      else emptyQuery K L
  answer W _ q := evalSubsetSumQuery W q
  decode _ m _ ans :=
    let r : ℕ := m.1 % N
    if m.1 < N then
      fun ℓ ↦ ans ⟨(r + ℓ.1) % N, Nat.mod_lt _ (by omega)⟩
    else
      fun ℓ ↦ ans ⟨(r + 1 + ℓ.1) % N, Nat.mod_lt _ (by omega)⟩ -
        ans ⟨r, Nat.mod_lt m.1 (by omega)⟩

/-- Reindexes the option space `Fin M` of a probabilistic PIR protocol along an equality
`M' = M` via `Fin.cast`. -/
def ProbabilisticPIR.reindexOptions {K N M M' L : ℕ} {A Q Ans : Type*} (hM : M' = M)
    (S : ProbabilisticPIR K N M L A Q Ans) : ProbabilisticPIR K N M' L A Q Ans where
  query θ m n := S.query θ (Fin.cast hM m) n
  answer := S.answer
  decode θ m qs ans := S.decode θ (Fin.cast hM m) qs ans

@[simp]
lemma ProbabilisticPIR.reindexOptions_query {K N M M' L : ℕ} {A Q Ans : Type*} (hM : M' = M)
    (S : ProbabilisticPIR K N M L A Q Ans) (θ : Fin K) (m : Fin M') (n : Fin N) :
    (S.reindexOptions hM).query θ m n = S.query θ (Fin.cast hM m) n := by rfl

/-- Pointwise answer invariance under `ProbabilisticPIR.reindexOptions`. -/
lemma ProbabilisticPIR.reindexOptions_answerAt {K N M M' L : ℕ} {A Q Ans : Type*} (hM : M' = M)
    (S : ProbabilisticPIR K N M L A Q Ans) (W : Fin K → Fin L → A) (θ : Fin K) (m : Fin M')
    (n : Fin N) :
    (S.reindexOptions hM).answerAt W θ m n = S.answerAt W θ (Fin.cast hM m) n := by
  rw [ProbabilisticPIR.answerAt_apply, ProbabilisticPIR.answerAt_apply]
  rfl

@[simp]
lemma ProbabilisticPIR.reindexOptions_answerTuple {K N M M' L : ℕ} {A Q Ans : Type*} (hM : M' = M)
    (S : ProbabilisticPIR K N M L A Q Ans) (W : Fin K → Fin L → A) (θ : Fin K) (m : Fin M') :
    (S.reindexOptions hM).answerTuple W θ m = S.answerTuple W θ (Fin.cast hM m) := by
  ext n
  rw [ProbabilisticPIR.answerTuple_apply, ProbabilisticPIR.answerTuple_apply]
  rfl

@[simp]
lemma ProbabilisticPIR.reindexOptions_optionDownloadCost {K N M M' L : ℕ} {A Q Ans : Type*}
    [Fintype A] [Nonempty A] [Fintype Ans] (hM : M' = M) (S : ProbabilisticPIR K N M L A Q Ans)
    (θ : Fin K) (m : Fin M') :
    (S.reindexOptions hM).optionDownloadCost θ m =
      S.optionDownloadCost θ (Fin.cast hM m) := by
  simp only [ProbabilisticPIR.optionDownloadCost_def, ProbabilisticPIR.reindexOptions_answerAt]

lemma ProbabilisticPIR.reindexOptions_queryMarginal {K N M M' L : ℕ} {A Q Ans : Type*}
    (hM : M' = M) (S : ProbabilisticPIR K N M L A Q Ans) (p : PMF (Fin M')) (θ : Fin K)
    (n : Fin N) :
    (S.reindexOptions hM).queryMarginal p θ n =
      S.queryMarginal (p.map (Fin.cast hM)) θ n := by
  rw [ProbabilisticPIR.queryMarginal_def, ProbabilisticPIR.queryMarginal_def, PMF.map_comp]
  rfl

lemma ProbabilisticPIR.reindexOptions_maximalLeakage {K N M M' L : ℕ} {A Q Ans : Type*}
    [Fintype Q] (hM : M' = M) (S : ProbabilisticPIR K N M L A Q Ans) (p : PMF (Fin M'))
    (n : Fin N) :
    (S.reindexOptions hM).maximalLeakage p n =
      S.maximalLeakage (p.map (Fin.cast hM)) n := by
  simp only [ProbabilisticPIR.maximalLeakage_def, S.reindexOptions_queryMarginal hM]

lemma ProbabilisticPIR.reindexOptions_expectedDownloadCost {K N M M' L : ℕ} {A Q Ans : Type*}
    [Fintype A] [Nonempty A] [Fintype Ans] (hM : M' = M) (S : ProbabilisticPIR K N M L A Q Ans)
    (θ : Fin K) (p : PMF (Fin M')) :
    (S.reindexOptions hM).expectedDownloadCost θ p =
      S.expectedDownloadCost θ (p.map (Fin.cast hM)) := by
  subst hM
  have hid : (Fin.cast (rfl : M' = M')) = id := by funext m; rfl
  have hself : S.reindexOptions (rfl : M' = M') = S := rfl
  rw [hid, PMF.map_id, hself]

/-- Symmetric Tian–Sun–Chen (TSC) probabilistic PIR protocol over $N \ge 2$ databases and $K \ge 1$
messages of length $N - 1$, with $N^K$ query options. -/
def symmetricTSCProtocol (K N : ℕ) (hN : 2 ≤ N) (hK : 1 ≤ K) (A : Type*) [AddCommGroup A] :
    ProbabilisticPIR K N (N ^ K) (N - 1) A (SubsetSumQuery K (N - 1)) A :=
  (subsetSumPIRProtocol K N (N - 1) hN hK A).reindexOptions
    (tscOptionCount_eq (by omega) hK).symm

/-- Definitional unfolding of `symmetricTSCProtocol`. -/
lemma symmetricTSCProtocol_def (K N : ℕ) (hN : 2 ≤ N) (hK : 1 ≤ K) (A : Type*) [AddCommGroup A] :
    symmetricTSCProtocol K N hN hK A =
      (subsetSumPIRProtocol K N (N - 1) hN hK A).reindexOptions
        (tscOptionCount_eq (by omega) hK).symm := by rfl

/-! ### Internal cyclic-shift and option-decomposition equivalences -/

private def dbOffsetEquiv {N : ℕ} (hN : 0 < N) (r : Fin N) : Fin N ≃ Fin N where
  toFun n := ⟨(n.1 + N - r.1) % N, Nat.mod_lt _ hN⟩
  invFun d := ⟨(r.1 + d.1) % N, Nat.mod_lt _ hN⟩
  left_inv n := by
    ext
    simp only
    by_cases hle : r.1 ≤ n.1
    · have h1 : n.1 + N - r.1 = (n.1 - r.1) + N := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : n.1 - r.1 < N),
        show r.1 + (n.1 - r.1) = n.1 by omega, Nat.mod_eq_of_lt n.2]
    · rw [Nat.mod_eq_of_lt (by have := n.2; omega : n.1 + N - r.1 < N),
        show r.1 + (n.1 + N - r.1) = n.1 + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt n.2]
  right_inv d := by
    ext
    simp only
    by_cases hlt : r.1 + d.1 < N
    · rw [Nat.mod_eq_of_lt hlt, show r.1 + d.1 + N - r.1 = d.1 + N by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt d.2]
    · have h1 : r.1 + d.1 = (r.1 + d.1 - N) + N := by omega
      have h2 : r.1 + d.1 - N < N := by have := r.2; have := d.2; omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt h2,
        show r.1 + d.1 - N + N - r.1 = d.1 by omega, Nat.mod_eq_of_lt d.2]

private lemma shiftFromDb_involutive {N : ℕ} (hN : 0 < N) (n r : Fin N) :
    (⟨(n.1 + N - (n.1 + N - r.1) % N) % N, Nat.mod_lt _ hN⟩ : Fin N) = r := by
  ext
  simp only
  by_cases hle : r.1 ≤ n.1
  · have h1 : n.1 + N - r.1 = (n.1 - r.1) + N := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : n.1 - r.1 < N),
      show n.1 + N - (n.1 - r.1) = r.1 + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt r.2]
  · rw [Nat.mod_eq_of_lt (by have := n.2; omega : n.1 + N - r.1 < N),
      show n.1 + N - (n.1 + N - r.1) = r.1 by omega, Nat.mod_eq_of_lt r.2]

private def shiftFromDbEquiv {N : ℕ} (hN : 0 < N) (n : Fin N) : Fin N ≃ Fin N where
  toFun r := ⟨(n.1 + N - r.1) % N, Nat.mod_lt _ hN⟩
  invFun d := ⟨(n.1 + N - d.1) % N, Nat.mod_lt _ hN⟩
  left_inv := shiftFromDb_involutive hN n
  right_inv := shiftFromDb_involutive hN n

private def prodFinMulEquiv {N M' : ℕ} (hN : 0 < N) : Fin N × Fin M' ≃ Fin (N * M') where
  toFun p := ⟨p.1.1 + N * p.2.1, by
    calc p.1.1 + N * p.2.1 < N + N * p.2.1 := Nat.add_lt_add_right p.1.2 _
      _ = N * (p.2.1 + 1) := by ring
      _ ≤ N * M' := Nat.mul_le_mul_left N p.2.2⟩
  invFun m := (⟨m.1 % N, Nat.mod_lt _ hN⟩,
    ⟨m.1 / N, (Nat.div_lt_iff_lt_mul hN).2 (by simp [mul_comm])⟩)
  left_inv := fun ⟨r, idx⟩ ↦ by
    ext
    · simp only
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r.2]
    · simp only
      rw [Nat.add_mul_div_left _ _ hN, Nat.div_eq_of_lt r.2, zero_add]
  right_inv m := Fin.ext (Nat.mod_add_div m.1 N)

/-- Interference side-query in `SubsetSumQuery (K - 1) L` associated with option index `m`. -/
def optionSideQuery {N : ℕ} (K L : ℕ) (hN : 0 < N) (m : Fin (N * (L + 1) ^ (K - 1))) :
    SubsetSumQuery (K - 1) L :=
  sideQueryEquiv K L ⟨m.1 / N, (Nat.div_lt_iff_lt_mul hN).2 (by simp [mul_comm])⟩

/-- An option `m` has empty interference side-query if and only if `m.1 < N` (Step 1). -/
lemma optionSideQuery_eq_emptyQuery_iff {N K L : ℕ} (hN : 0 < N)
    (m : Fin (N * (L + 1) ^ (K - 1))) :
    optionSideQuery K L hN m = emptyQuery (K - 1) L ↔ m.1 < N := by
  rw [optionSideQuery, sideQueryEquiv_eq_emptyQuery_iff]
  simp only
  exact Nat.div_eq_zero_iff_lt hN

private def optionDecompEquiv {N K L : ℕ} (hN : 0 < N) :
    Fin N × SubsetSumQuery (K - 1) L ≃ Fin (N * (L + 1) ^ (K - 1)) :=
  (Equiv.prodCongr (Equiv.refl (Fin N)) (sideQueryEquiv K L).symm).trans (prodFinMulEquiv hN)

private lemma optionDecompEquiv_mod {N K L : ℕ} (hN : 0 < N) (r : Fin N)
    (g : SubsetSumQuery (K - 1) L) :
    (optionDecompEquiv hN (r, g)).1 % N = r.1 := by
  have h : (prodFinMulEquiv hN).symm (optionDecompEquiv hN (r, g)) =
      (r, (sideQueryEquiv K L).symm g) :=
    (prodFinMulEquiv hN).symm_apply_apply (r, (sideQueryEquiv K L).symm g)
  exact congrArg (Fin.val ∘ Prod.fst) h

private lemma optionSideQuery_optionDecompEquiv {N K L : ℕ} (hN : 0 < N) (r : Fin N)
    (g : SubsetSumQuery (K - 1) L) :
    optionSideQuery K L hN (optionDecompEquiv hN (r, g)) = g := by
  have h : (prodFinMulEquiv hN).symm (optionDecompEquiv hN (r, g)) =
      (r, (sideQueryEquiv K L).symm g) :=
    (prodFinMulEquiv hN).symm_apply_apply (r, (sideQueryEquiv K L).symm g)
  have h2 := congrArg Prod.snd h
  change sideQueryEquiv K L ((prodFinMulEquiv hN).symm (optionDecompEquiv hN (r, g))).2 = g
  rw [h2, Equiv.apply_symm_apply]

private lemma optionDecompEquiv_lt_iff {N K L : ℕ} (hN : 0 < N) (r : Fin N)
    (g : SubsetSumQuery (K - 1) L) :
    (optionDecompEquiv hN (r, g)).1 < N ↔ g = emptyQuery (K - 1) L := by
  rw [← optionSideQuery_eq_emptyQuery_iff hN, optionSideQuery_optionDecompEquiv]

private def rawQuery {K L : ℕ} (hK : 1 ≤ K) (θ : Fin K) (d : ℕ)
    (g : SubsetSumQuery (K - 1) L) : SubsetSumQuery K L :=
  if g = emptyQuery (K - 1) L then
    if hd : d < L then Function.update (emptyQuery K L) θ (some ⟨d, hd⟩)
    else emptyQuery K L
  else
    if d = 0 then liftSideQuery hK θ g
    else if hd : d - 1 < L then Function.update (liftSideQuery hK θ g) θ (some ⟨d - 1, hd⟩)
    else emptyQuery K L

private lemma subsetSumPIRProtocol_query_eq_rawQuery {K N L : ℕ} (hN : 2 ≤ N) (hK : 1 ≤ K)
    (A : Type*) [AddCommGroup A] (θ : Fin K) (m : Fin (N * (L + 1) ^ (K - 1))) (n : Fin N) :
    (subsetSumPIRProtocol K N L hN hK A).query θ m n =
      rawQuery hK θ
        (dbOffsetEquiv (by omega) ⟨m.1 % N, Nat.mod_lt _ (by omega)⟩ n).1
        (optionSideQuery K L (by omega) m) := by
  have hiff := (optionSideQuery_eq_emptyQuery_iff (K := K) (L := L) (by omega) m).symm
  dsimp only [subsetSumPIRProtocol, rawQuery, dbOffsetEquiv, optionSideQuery]
  by_cases hlt : m.1 < N
  · have hg : sideQueryEquiv K L ⟨m.1 / N, _⟩ = emptyQuery (K - 1) L := hiff.1 hlt
    simp [hlt, hg]
  · have hg : sideQueryEquiv K L ⟨m.1 / N, _⟩ ≠ emptyQuery (K - 1) L := fun h ↦ hlt (hiff.2 h)
    simp [hlt, hg]

private lemma rawQuery_eq_emptyQuery_iff {K L : ℕ} (hK : 1 ≤ K) (θ : Fin K) (d : ℕ)
    (g : SubsetSumQuery (K - 1) L) :
    rawQuery hK θ d g = emptyQuery K L ↔
      (g = emptyQuery (K - 1) L ∧ L ≤ d) ∨ (g ≠ emptyQuery (K - 1) L ∧ L + 1 ≤ d) := by
  dsimp only [rawQuery]
  by_cases hg : g = emptyQuery (K - 1) L
  · simp only [hg, ↓reduceIte, true_and, ne_eq, not_true_eq_false, false_and, or_false]
    by_cases hd : d < L
    · simp only [hd, ↓reduceDIte]
      refine ⟨fun hEq ↦ ?_, fun hle ↦ by omega⟩
      have hθ := congrFun hEq θ
      simp at hθ
    · simp only [hd, ↓reduceDIte, true_iff]
      omega
  · simp only [hg, ↓reduceIte, false_and, ne_eq, not_false_eq_true, true_and, false_or]
    by_cases hd0 : d = 0
    · simp only [hd0, ↓reduceIte, liftSideQuery_eq_emptyQuery_iff, hg, false_iff]
      omega
    · simp only [hd0, ↓reduceIte]
      by_cases hd : d - 1 < L
      · simp only [hd, ↓reduceDIte]
        refine ⟨fun hEq ↦ ?_, fun hle ↦ by omega⟩
        have hθ := congrFun hEq θ
        simp at hθ
      · simp only [hd, ↓reduceDIte, true_iff]
        omega

/-! ### Exact decodability and conditional-entropy correctness -/

/-- Exact decodability of `subsetSumPIRProtocol` whenever $L \le N - 1$. -/
theorem subsetSumPIRProtocol_isDecodable {K N L : ℕ} (hN : 2 ≤ N) (hK : 1 ≤ K) (hLN : L ≤ N - 1)
    (A : Type*) [AddCommGroup A] :
    (subsetSumPIRProtocol K N L hN hK A).IsDecodable := by
  rw [ProbabilisticPIR.isDecodable_iff]
  intro W θ m
  ext ℓ
  let S := subsetSumPIRProtocol K N L hN hK A
  let r : Fin N := ⟨m.1 % N, Nat.mod_lt _ (by omega)⟩
  have hℓL : ℓ.1 < L := ℓ.2
  change (if m.1 < N then fun ℓ' : Fin L ↦
      S.answerTuple W θ m ⟨(m.1 % N + ℓ'.1) % N, Nat.mod_lt _ (by omega)⟩
    else fun ℓ' : Fin L ↦
      S.answerTuple W θ m ⟨(m.1 % N + 1 + ℓ'.1) % N, Nat.mod_lt _ (by omega)⟩ -
        S.answerTuple W θ m r) ℓ = W θ ℓ
  by_cases hlt : m.1 < N
  · have hg : optionSideQuery K L (by omega) m = emptyQuery (K - 1) L :=
      (optionSideQuery_eq_emptyQuery_iff (by omega) m).2 hlt
    let d : Fin N := ⟨ℓ.1, by omega⟩
    have hn : (⟨(m.1 % N + ℓ.1) % N, Nat.mod_lt _ (by omega)⟩ : Fin N) =
        (dbOffsetEquiv (by omega) r).symm d := rfl
    have hd : (dbOffsetEquiv (by omega) r ((dbOffsetEquiv (by omega) r).symm d)).1 = ℓ.1 := by
      rw [Equiv.apply_symm_apply]
    simp only [hlt, ↓reduceIte, hn, ProbabilisticPIR.answerTuple_apply]
    change evalSubsetSumQuery W (S.query θ m ((dbOffsetEquiv (by omega) r).symm d)) = W θ ℓ
    rw [subsetSumPIRProtocol_query_eq_rawQuery]
    change evalSubsetSumQuery W (rawQuery hK θ
      (dbOffsetEquiv (by omega) r ((dbOffsetEquiv (by omega) r).symm d)).1
      (optionSideQuery K L (by omega) m)) = W θ ℓ
    rw [hd]
    simp only [rawQuery, hg, hℓL, ↓reduceIte, ↓reduceDIte]
    rw [evalSubsetSumQuery_update_of_eq_none W (emptyQuery_apply K L θ),
      evalSubsetSumQuery_emptyQuery, add_zero]
  · have hg : optionSideQuery K L (by omega) m ≠ emptyQuery (K - 1) L :=
      fun h ↦ hlt ((optionSideQuery_eq_emptyQuery_iff (by omega) m).1 h)
    let d₁ : Fin N := ⟨1 + ℓ.1, by omega⟩
    have hn₁ : (⟨(m.1 % N + 1 + ℓ.1) % N, Nat.mod_lt _ (by omega)⟩ : Fin N) =
        (dbOffsetEquiv (by omega) r).symm d₁ := by
      ext
      simp [dbOffsetEquiv, r, d₁, add_assoc]
    have hd₁ : (dbOffsetEquiv (by omega) r ((dbOffsetEquiv (by omega) r).symm d₁)).1 =
        1 + ℓ.1 := by rw [Equiv.apply_symm_apply]
    have hd₀ : (dbOffsetEquiv (by omega) r r).1 = 0 := by simp [dbOffsetEquiv]
    simp only [hlt, ↓reduceIte, hn₁, ProbabilisticPIR.answerTuple_apply]
    change evalSubsetSumQuery W (S.query θ m ((dbOffsetEquiv (by omega) r).symm d₁)) -
      evalSubsetSumQuery W (S.query θ m r) = W θ ℓ
    have h1ne : 1 + ℓ.1 ≠ 0 := by omega
    have hsub : 1 + ℓ.1 - 1 < L := by omega
    rw [subsetSumPIRProtocol_query_eq_rawQuery, subsetSumPIRProtocol_query_eq_rawQuery]
    change evalSubsetSumQuery W (rawQuery hK θ
        (dbOffsetEquiv (by omega) r ((dbOffsetEquiv (by omega) r).symm d₁)).1
        (optionSideQuery K L (by omega) m)) -
      evalSubsetSumQuery W (rawQuery hK θ (dbOffsetEquiv (by omega) r r).1
        (optionSideQuery K L (by omega) m)) = W θ ℓ
    rw [hd₁, hd₀]
    simp only [rawQuery, hg, h1ne, hsub, ↓reduceIte, ↓reduceDIte]
    have hfin : (⟨1 + ℓ.1 - 1, hsub⟩ : Fin L) = ℓ := by ext; simp only; omega
    rw [hfin, evalSubsetSumQuery_update_of_eq_none W (liftSideQuery_self hK θ _),
      add_sub_cancel_right]

/-- Exact decodability of `symmetricTSCProtocol`. -/
theorem symmetricTSCProtocol_isDecodable {K N : ℕ} (hN : 2 ≤ N) (hK : 1 ≤ K) (A : Type*)
    [AddCommGroup A] :
    (symmetricTSCProtocol K N hN hK A).IsDecodable := by
  rw [symmetricTSCProtocol_def, ProbabilisticPIR.isDecodable_iff]
  intro W θ m
  rw [ProbabilisticPIR.reindexOptions_answerTuple]
  exact (ProbabilisticPIR.isDecodable_iff _).1
    (subsetSumPIRProtocol_isDecodable hN hK (le_refl _) A) W θ (Fin.cast _ m)

/-- Conditional-entropy correctness $H(W_\theta \mid Q, A) = 0$ of `subsetSumPIRProtocol`. -/
theorem subsetSumPIRProtocol_isEntropyCorrect {K N L : ℕ} (hN : 2 ≤ N) (hK : 1 ≤ K)
    (hLN : L ≤ N - 1) (A : Type*) [AddCommGroup A] [Fintype A] [MeasurableSpace A]
    [MeasurableSingletonClass A] [MeasurableSpace (SubsetSumQuery K L)]
    [MeasurableSingletonClass (SubsetSumQuery K L)] :
    (subsetSumPIRProtocol K N L hN hK A).IsEntropyCorrect :=
  (subsetSumPIRProtocol_isDecodable hN hK hLN A).isEntropyCorrect

/-- Conditional-entropy correctness $H(W_\theta \mid Q, A) = 0$ of `symmetricTSCProtocol`. -/
theorem symmetricTSCProtocol_isEntropyCorrect {K N : ℕ} (hN : 2 ≤ N) (hK : 1 ≤ K) (A : Type*)
    [AddCommGroup A] [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [MeasurableSpace (SubsetSumQuery K (N - 1))]
    [MeasurableSingletonClass (SubsetSumQuery K (N - 1))] :
    (symmetricTSCProtocol K N hN hK A).IsEntropyCorrect :=
  (symmetricTSCProtocol_isDecodable hN hK A).isEntropyCorrect

/-! ### Exact per-option and expected download costs -/

private lemma card_fin_lt_eq {N B : ℕ} (hBN : B ≤ N) :
    (Finset.univ.filter (fun d : Fin N ↦ d.1 < B)).card = B := by
  conv_rhs => rw [← Finset.card_range B]
  refine Finset.card_bij (fun (d : Fin N) _ ↦ d.1) ?_ ?_ ?_
  · intro d hd
    exact Finset.mem_range.2 (Finset.mem_filter.1 hd).2
  · intro d₁ _ d₂ _ hEq
    exact Fin.ext hEq
  · intro b hb
    have hbB : b < B := Finset.mem_range.1 hb
    exact ⟨⟨b, by omega⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hbB⟩, rfl⟩

/-- Per-option download cost of `subsetSumPIRProtocol`: $d_m = L$ for Step-1 options (`m.1 < N`)
and $d_m = L + 1$ for higher-step options (`N ≤ m.1`). -/
theorem subsetSumPIRProtocol_optionDownloadCost {K N L : ℕ} (hN : 2 ≤ N) (hK : 1 ≤ K)
    (hLN : L ≤ N - 1) (A : Type*) [AddCommGroup A] [Fintype A] [Nontrivial A] (θ : Fin K)
    (m : Fin (N * (L + 1) ^ (K - 1))) :
    (subsetSumPIRProtocol K N L hN hK A).optionDownloadCost θ m =
      if m.1 < N then (L : ℝ) else (L + 1 : ℝ) := by
  rw [ProbabilisticPIR.optionDownloadCost_def]
  let r : Fin N := ⟨m.1 % N, Nat.mod_lt _ (by omega)⟩
  let g := optionSideQuery K L (by omega) m
  have hsum : (∑ n : Fin N, symbolEntropy A
        ((PMF.uniformFintype (Fin K → Fin L → A)).map
          (fun W ↦ (subsetSumPIRProtocol K N L hN hK A).answerAt W θ m n))) =
      ∑ d : Fin N, if rawQuery hK θ d.1 g = emptyQuery K L then (0 : ℝ) else 1 := by
    rw [← (dbOffsetEquiv (by omega) r).symm.sum_comp]
    refine Fintype.sum_congr _ _ fun d ↦ ?_
    have hqEq : (subsetSumPIRProtocol K N L hN hK A).query θ m
        ((dbOffsetEquiv (by omega) r).symm d) = rawQuery hK θ d.1 g := by
      rw [subsetSumPIRProtocol_query_eq_rawQuery]
      change rawQuery hK θ (dbOffsetEquiv (by omega) r ((dbOffsetEquiv (by omega) r).symm d)).1 g =
        rawQuery hK θ d.1 g
      rw [Equiv.apply_symm_apply]
    have hans : (fun W : Fin K → Fin L → A ↦
        (subsetSumPIRProtocol K N L hN hK A).answerAt W θ m
          ((dbOffsetEquiv (by omega) r).symm d)) =
        fun W ↦ evalSubsetSumQuery W (rawQuery hK θ d.1 g) := by
      funext W
      rw [ProbabilisticPIR.answerAt_apply, hqEq]
      rfl
    rw [hans, symbolEntropy_evalSubsetSumQuery]
  rw [hsum]
  by_cases hlt : m.1 < N
  · have hg : g = emptyQuery (K - 1) L := (optionSideQuery_eq_emptyQuery_iff (by omega) m).2 hlt
    simp only [hlt, ↓reduceIte]
    have hcongr : (∑ d : Fin N, if rawQuery hK θ d.1 g = emptyQuery K L then (0 : ℝ) else 1) =
        ∑ d : Fin N, if d.1 < L then (1 : ℝ) else 0 := by
      refine Fintype.sum_congr _ _ fun d ↦ ?_
      by_cases hd : d.1 < L
      · have hne : rawQuery hK θ d.1 g ≠ emptyQuery K L := by
          rw [ne_eq, rawQuery_eq_emptyQuery_iff]
          simp [hg]; omega
        simp [hd, hne]
      · have hEq : rawQuery hK θ d.1 g = emptyQuery K L :=
          (rawQuery_eq_emptyQuery_iff hK θ d.1 g).2 (Or.inl ⟨hg, by omega⟩)
        simp [hd, hEq]
    rw [hcongr, Finset.sum_boole, card_fin_lt_eq (by omega)]
  · have hg : g ≠ emptyQuery (K - 1) L :=
      fun h ↦ hlt ((optionSideQuery_eq_emptyQuery_iff (by omega) m).1 h)
    simp only [hlt, ↓reduceIte]
    have hcongr : (∑ d : Fin N, if rawQuery hK θ d.1 g = emptyQuery K L then (0 : ℝ) else 1) =
        ∑ d : Fin N, if d.1 < L + 1 then (1 : ℝ) else 0 := by
      refine Fintype.sum_congr _ _ fun d ↦ ?_
      by_cases hd : d.1 < L + 1
      · have hne : rawQuery hK θ d.1 g ≠ emptyQuery K L := by
          rw [ne_eq, rawQuery_eq_emptyQuery_iff]
          simp [hg]; omega
        simp [hd, hne]
      · have hEq : rawQuery hK θ d.1 g = emptyQuery K L :=
          (rawQuery_eq_emptyQuery_iff hK θ d.1 g).2 (Or.inr ⟨hg, by omega⟩)
        simp [hd, hEq]
    rw [hcongr, Finset.sum_boole, card_fin_lt_eq (by omega), Nat.cast_add, Nat.cast_one]

/-- Per-option download cost of `symmetricTSCProtocol`: $d_m = N - 1$ for `m.1 < N` and $d_m = N$
for `N ≤ m.1`. -/
theorem symmetricTSCProtocol_optionDownloadCost {K N : ℕ} (hN : 2 ≤ N) (hK : 1 ≤ K) (A : Type*)
    [AddCommGroup A] [Fintype A] [Nontrivial A] (θ : Fin K) (m : Fin (N ^ K)) :
    (symmetricTSCProtocol K N hN hK A).optionDownloadCost θ m =
      if m.1 < N then (N - 1 : ℝ) else (N : ℝ) := by
  rw [symmetricTSCProtocol_def, ProbabilisticPIR.reindexOptions_optionDownloadCost,
    subsetSumPIRProtocol_optionDownloadCost hN hK (le_refl _) A θ, Fin.val_cast]
  have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
  rw [hcast]
  split_ifs <;> ring

/-- Affine formula for the expected normalized download cost of `subsetSumPIRProtocol`:
$D = 1 + \frac{1}{L} \sum_{m : N \le m} p_m$, independent of the desired message $\theta$ and
alphabet $A$. -/
theorem subsetSumPIRProtocol_expectedDownloadCost {K N L : ℕ} (hN : 2 ≤ N) (hK : 1 ≤ K)
    (hL1 : 1 ≤ L) (hLN : L ≤ N - 1) (A : Type*) [AddCommGroup A] [Fintype A] [Nontrivial A]
    (θ : Fin K) (p : PMF (Fin (N * (L + 1) ^ (K - 1)))) :
    (subsetSumPIRProtocol K N L hN hK A).expectedDownloadCost θ p =
      1 + (L : ℝ)⁻¹ * ∑ m ∈ Finset.univ.filter (fun m ↦ N ≤ m.1), (p m).toReal := by
  rw [ProbabilisticPIR.expectedDownloadCost_def]
  have hLne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hterm : ∀ m : Fin (N * (L + 1) ^ (K - 1)),
      (p m).toReal * (subsetSumPIRProtocol K N L hN hK A).optionDownloadCost θ m =
        (p m).toReal * (L : ℝ) + if N ≤ m.1 then (p m).toReal else 0 := fun m ↦ by
    rw [subsetSumPIRProtocol_optionDownloadCost hN hK hLN A θ m]
    by_cases hlt : m.1 < N
    · have hnle : ¬ N ≤ m.1 := by omega
      simp [hlt, hnle]
    · have hle : N ≤ m.1 := by omega
      simp only [hlt, hle, ↓reduceIte]
      ring
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, p.sum_toReal_eq_one, one_mul, mul_add,
    inv_mul_cancel₀ hLne, ← Finset.sum_filter]

/-- Affine formula for the expected normalized download cost of `symmetricTSCProtocol`:
$D = 1 + \frac{1}{N - 1} \sum_{m : N \le m} p_m$. -/
theorem symmetricTSCProtocol_expectedDownloadCost {K N : ℕ} (hN : 2 ≤ N) (hK : 1 ≤ K)
    (A : Type*) [AddCommGroup A] [Fintype A] [Nontrivial A] (θ : Fin K) (p : PMF (Fin (N ^ K))) :
    (symmetricTSCProtocol K N hN hK A).expectedDownloadCost θ p =
      1 + ((N : ℝ) - 1)⁻¹ * ∑ m ∈ Finset.univ.filter (fun m ↦ N ≤ m.1), (p m).toReal := by
  have hM : N ^ K = N * (N - 1 + 1) ^ (K - 1) := (tscOptionCount_eq (by omega) hK).symm
  rw [symmetricTSCProtocol_def, ProbabilisticPIR.reindexOptions_expectedDownloadCost,
    subsetSumPIRProtocol_expectedDownloadCost hN hK (by omega) (le_refl _) A θ,
    Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
  congr 2
  let e : Fin (N ^ K) ≃ Fin (N * (N - 1 + 1) ^ (K - 1)) := (Fin.castOrderIso hM).toEquiv
  have hmap : ∀ m', ((p.map (Fin.cast hM)) m').toReal = (p (e.symm m')).toReal := fun m' ↦ by
    congr 1
    rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single (e.symm m')]
    · have heq : Fin.cast hM (e.symm m') = m' := e.apply_symm_apply m'
      simp [heq]
    · intro m _ hne
      have hne' : m' ≠ Fin.cast hM m := fun hEq ↦ hne (by
        apply e.injective
        simpa [e] using hEq.symm)
      simp [hne']
    · simp
  simp_rw [hmap, Finset.sum_filter]
  rw [← e.sum_comp]
  refine Fintype.sum_congr _ _ fun m ↦ ?_
  have hval : (e m).1 = m.1 := rfl
  simp [hval, e.symm_apply_apply]

/-! ### Query fiber bijection, perfect privacy, and uniform download cost -/

private lemma rawQuery_eq_nonempty_iff {K N L : ℕ} (hK : 1 ≤ K) (θ : Fin K) (d : Fin N)
    (g : SubsetSumQuery (K - 1) L) {q : SubsetSumQuery K L} (hq : q ≠ emptyQuery K L) :
    rawQuery hK θ d.1 g = q ↔
      g = projectSideQuery hK θ q ∧
        d.1 = match q θ with
          | none => 0
          | some ℓ => if projectSideQuery hK θ q = emptyQuery (K - 1) L then ℓ.1 else ℓ.1 + 1 := by
  constructor
  · intro hEq
    dsimp only [rawQuery] at hEq
    by_cases hg : g = emptyQuery (K - 1) L
    · simp only [hg, ↓reduceIte] at hEq
      by_cases hd : d.1 < L
      · simp only [hd, ↓reduceDIte] at hEq
        rw [← hEq]
        simp [hg]
      · simp only [hd, ↓reduceDIte] at hEq
        exact absurd hEq.symm hq
    · simp only [hg, ↓reduceIte] at hEq
      by_cases hd0 : d.1 = 0
      · simp only [hd0, ↓reduceIte] at hEq
        rw [← hEq]
        simp [hd0]
      · simp only [hd0, ↓reduceIte] at hEq
        by_cases hd : d.1 - 1 < L
        · simp only [hd, ↓reduceDIte] at hEq
          rw [← hEq, projectSideQuery_update_self, projectSideQuery_liftSideQuery,
            Function.update_self]
          refine ⟨rfl, ?_⟩
          change d.1 = if g = emptyQuery (K - 1) L then d.1 - 1 else d.1 - 1 + 1
          simp only [hg, ↓reduceIte]
          omega
        · simp only [hd, ↓reduceDIte] at hEq
          exact absurd hEq.symm hq
  · rintro ⟨rfl, hdEq⟩
    cases hqθ : q θ with
    | none =>
      rw [hqθ] at hdEq
      have hg : projectSideQuery hK θ q ≠ emptyQuery (K - 1) L := by
        intro hg0
        apply hq
        rw [← liftSideQuery_projectSideQuery_of_eq_none hK hqθ, hg0, liftSideQuery_emptyQuery]
      simp only [rawQuery, hg, hdEq, ↓reduceIte]
      exact liftSideQuery_projectSideQuery_of_eq_none hK hqθ
    | some ℓ =>
      rw [hqθ] at hdEq
      have hupd :
          Function.update (liftSideQuery hK θ (projectSideQuery hK θ q)) θ (some ℓ) = q := by
        have hnone : (Function.update q θ none) θ = none := by simp
        have h1 := liftSideQuery_projectSideQuery_of_eq_none hK hnone
        rw [projectSideQuery_update_self] at h1
        rw [h1]
        funext i
        by_cases hi : i = θ
        · subst hi; simp [hqθ]
        · simp [hi]
      by_cases hg : projectSideQuery hK θ q = emptyQuery (K - 1) L
      · simp only [hg, ↓reduceIte] at hdEq
        have hdL : d.1 < L := by have := ℓ.2; omega
        simp only [rawQuery, hg, hdL, ↓reduceIte, ↓reduceDIte]
        have hfin : (⟨d.1, hdL⟩ : Fin L) = ℓ := Fin.ext hdEq
        rw [hfin]
        simpa [hg] using hupd
      · simp only [hg, ↓reduceIte] at hdEq
        have hd0 : d.1 ≠ 0 := by omega
        have hdL : d.1 - 1 < L := by have := ℓ.2; omega
        simp only [rawQuery, hg, hd0, hdL, ↓reduceIte, ↓reduceDIte]
        have hfin : (⟨d.1 - 1, hdL⟩ : Fin L) = ℓ := by ext; simp only; omega
        rwa [hfin]

private lemma projectSideQuery_eq_emptyQuery_iff_singleton {K L : ℕ} (hK : 1 ≤ K) (θ : Fin K)
    {q : SubsetSumQuery K L} (hθ : q θ ≠ none) :
    projectSideQuery hK θ q = emptyQuery (K - 1) L ↔ (querySupport q).card = 1 := by
  obtain ⟨ℓ, hqθ⟩ := Option.ne_none_iff_exists'.1 hθ
  have hnone : (Function.update q θ none) θ = none := by simp
  have hupd : q = Function.update (liftSideQuery hK θ (projectSideQuery hK θ q)) θ (some ℓ) := by
    have h1 := liftSideQuery_projectSideQuery_of_eq_none hK hnone
    rw [projectSideQuery_update_self] at h1
    rw [h1]
    funext i
    by_cases hi : i = θ
    · subst hi; simp [hqθ]
    · simp [hi]
  have hcard : (querySupport q).card = (querySupport (projectSideQuery hK θ q)).card + 1 := by
    conv_lhs => rw [hupd]
    rw [card_querySupport_update_of_eq_none (liftSideQuery_self hK θ _),
      card_querySupport_liftSideQuery]
  rw [← card_querySupport_eq_zero_iff]
  omega

/-- For every message $\theta$, database $n$, and non-empty subset-sum query $q \ne \emptyset$
(with $L \le N - 1$), there exists a unique option $m$ sending query $q$ to database $n$, which
belongs to Step 1 (`m.1 < N`) iff $q$ is a singleton on $\theta$. -/
theorem subsetSumPIRProtocol_existsUnique_query_eq {K N L : ℕ} (hN : 2 ≤ N) (hK : 1 ≤ K)
    (hLN : L ≤ N - 1) (A : Type*) [AddCommGroup A] (θ : Fin K) (n : Fin N)
    {q : SubsetSumQuery K L} (hq : q ≠ emptyQuery K L) :
    (∃! m : Fin (N * (L + 1) ^ (K - 1)),
      (subsetSumPIRProtocol K N L hN hK A).query θ m n = q) ∧
      ∀ m, (subsetSumPIRProtocol K N L hN hK A).query θ m n = q →
        (m.1 < N ↔ (querySupport q).card = 1 ∧ q θ ≠ none) := by
  let g₀ := projectSideQuery hK θ q
  let d₀_val : ℕ := match q θ with
    | none => 0
    | some ℓ => if g₀ = emptyQuery (K - 1) L then ℓ.1 else ℓ.1 + 1
  have hd₀_lt : d₀_val < N := by
    dsimp only [d₀_val]
    cases hqθ : q θ with
    | none => simp only; omega
    | some ℓ =>
      simp only
      split_ifs <;> (have := ℓ.2; omega)
  let d₀ : Fin N := ⟨d₀_val, hd₀_lt⟩
  let r₀ : Fin N := (shiftFromDbEquiv (by omega) n).symm d₀
  let m₀ : Fin (N * (L + 1) ^ (K - 1)) := optionDecompEquiv (by omega) (r₀, g₀)
  have hm_iff : ∀ m : Fin (N * (L + 1) ^ (K - 1)),
      (subsetSumPIRProtocol K N L hN hK A).query θ m n = q ↔ m = m₀ := fun m ↦ by
    obtain ⟨⟨r, g⟩, rfl⟩ := (optionDecompEquiv (K := K) (L := L) (by omega)).surjective m
    rw [subsetSumPIRProtocol_query_eq_rawQuery]
    have hrmod : (⟨(optionDecompEquiv (by omega) (r, g)).1 % N, Nat.mod_lt _ (by omega)⟩ : Fin N) =
        r := Fin.ext (optionDecompEquiv_mod (by omega) r g)
    have hdoff : dbOffsetEquiv (by omega) r n = shiftFromDbEquiv (by omega) n r := rfl
    rw [hrmod, hdoff, optionSideQuery_optionDecompEquiv (by omega) r g,
      rawQuery_eq_nonempty_iff hK θ _ g hq,
      (optionDecompEquiv (K := K) (L := L) (by omega)).injective.eq_iff, Prod.mk.injEq, and_comm]
    refine and_congr_left fun _ ↦ ?_
    change (shiftFromDbEquiv (by omega) n r).1 = d₀.1 ↔ r = (shiftFromDbEquiv (by omega) n).symm d₀
    rw [← Fin.ext_iff]
    exact ⟨fun h ↦ by rw [← h, Equiv.symm_apply_apply],
      fun h ↦ by rw [h, Equiv.apply_symm_apply]⟩
  refine ⟨⟨m₀, (hm_iff m₀).2 rfl, fun m hm ↦ (hm_iff m).1 hm⟩, fun m hm ↦ ?_⟩
  rw [(hm_iff m).1 hm, optionDecompEquiv_lt_iff (by omega)]
  by_cases hθ : q θ = none
  · simp only [hθ, ne_eq, not_true_eq_false, and_false, iff_false]
    intro hg0
    dsimp only [g₀] at hg0
    apply hq
    rw [← liftSideQuery_projectSideQuery_of_eq_none hK hθ, hg0, liftSideQuery_emptyQuery]
  · simp only [g₀, projectSideQuery_eq_emptyQuery_iff_singleton hK θ hθ, ne_eq, hθ,
      not_false_eq_true, and_true]

/-- Every non-empty subset-sum query has fiber cardinality `1` at every database `n` and message
`θ`. -/
theorem subsetSumPIRProtocol_card_filter_query_eq_one {K N L : ℕ} (hN : 2 ≤ N) (hK : 1 ≤ K)
    (hLN : L ≤ N - 1) (A : Type*) [AddCommGroup A] (θ : Fin K) (n : Fin N)
    {q : SubsetSumQuery K L} (hq : q ≠ emptyQuery K L) :
    (Finset.univ.filter (fun m ↦
      (subsetSumPIRProtocol K N L hN hK A).query θ m n = q)).card = 1 := by
  obtain ⟨⟨m₀, hm₀, huniq⟩, _⟩ := subsetSumPIRProtocol_existsUnique_query_eq hN hK hLN A θ n hq
  have hset : Finset.univ.filter (fun m ↦
      (subsetSumPIRProtocol K N L hN hK A).query θ m n = q) = {m₀} := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨huniq m, fun h ↦ h ▸ hm₀⟩
  rw [hset, Finset.card_singleton]

private lemma card_fin_ge_eq {N B : ℕ} (hBN : B ≤ N) :
    (Finset.univ.filter (fun d : Fin N ↦ B ≤ d.1)).card = N - B := by
  have hcompl : (Finset.univ.filter (fun d : Fin N ↦ B ≤ d.1)) =
      (Finset.univ.filter (fun d : Fin N ↦ d.1 < B))ᶜ := by
    ext d
    simp only [Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  rw [hcompl, Finset.card_compl, Fintype.card_fin, card_fin_lt_eq hBN]

/-- Step-1 (`m.1 < N`) empty-query fiber cardinality at any database `n` equals $N - L$. -/
theorem subsetSumPIRProtocol_card_filter_lt_emptyQuery {K N L : ℕ} (hN : 2 ≤ N) (hK : 1 ≤ K)
    (hLN : L ≤ N - 1) (A : Type*) [AddCommGroup A] (θ : Fin K) (n : Fin N) :
    (Finset.univ.filter (fun m : Fin (N * (L + 1) ^ (K - 1)) ↦
      m.1 < N ∧ (subsetSumPIRProtocol K N L hN hK A).query θ m n = emptyQuery K L)).card =
      N - L := by
  rw [← card_fin_ge_eq (B := L) (N := N) (by omega)]
  symm
  refine Finset.card_bij (fun (d : Fin N) _ ↦
    optionDecompEquiv (by omega) ((shiftFromDbEquiv (by omega) n).symm d, emptyQuery (K - 1) L))
    ?_ ?_ ?_
  · intro d hd
    have hL : L ≤ d.1 := (Finset.mem_filter.1 hd).2
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_⟩
    · exact (optionDecompEquiv_lt_iff (by omega) _ _).2 rfl
    · rw [subsetSumPIRProtocol_query_eq_rawQuery]
      have hrmod : (⟨(optionDecompEquiv (by omega)
          ((shiftFromDbEquiv (by omega) n).symm d, emptyQuery (K - 1) L)).1 % N,
          Nat.mod_lt _ (by omega)⟩ : Fin N) = (shiftFromDbEquiv (by omega) n).symm d :=
        Fin.ext (optionDecompEquiv_mod (by omega) _ _)
      have hdoff : dbOffsetEquiv (by omega) ((shiftFromDbEquiv (by omega) n).symm d) n =
          shiftFromDbEquiv (by omega) n ((shiftFromDbEquiv (by omega) n).symm d) := rfl
      rw [hrmod, hdoff, Equiv.apply_symm_apply, optionSideQuery_optionDecompEquiv,
        rawQuery_eq_emptyQuery_iff]
      exact Or.inl ⟨rfl, hL⟩
  · intro d₁ _ d₂ _ hEq
    have h1 := (optionDecompEquiv (K := K) (L := L) (by omega)).injective hEq
    exact (shiftFromDbEquiv (by omega) n).symm.injective (Prod.mk.inj h1).1
  · intro m hm
    rcases (Finset.mem_filter.1 hm).2 with ⟨hlt, hq⟩
    obtain ⟨⟨r, g⟩, hmEq⟩ := (optionDecompEquiv (K := K) (L := L) (by omega)).surjective m
    rw [← hmEq] at hlt hq ⊢
    have hg : g = emptyQuery (K - 1) L := (optionDecompEquiv_lt_iff (by omega) r g).1 hlt
    subst hg
    refine ⟨shiftFromDbEquiv (by omega) n r, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · rw [subsetSumPIRProtocol_query_eq_rawQuery] at hq
      have hrmod : (⟨(optionDecompEquiv (by omega) (r, emptyQuery (K - 1) L)).1 % N,
          Nat.mod_lt _ (by omega)⟩ : Fin N) = r := Fin.ext (optionDecompEquiv_mod (by omega) _ _)
      rw [hrmod, optionSideQuery_optionDecompEquiv, rawQuery_eq_emptyQuery_iff] at hq
      rcases hq with ⟨_, hL⟩ | ⟨hne, _⟩
      · exact hL
      · exact absurd rfl hne
    · simp

/-- Higher-step (`N ≤ m.1`) empty-query fiber cardinality at any database `n` equals
$((L + 1)^{K - 1} - 1)(N - 1 - L)$. -/
theorem subsetSumPIRProtocol_card_filter_le_emptyQuery {K N L : ℕ} (hN : 2 ≤ N) (hK : 1 ≤ K)
    (hLN : L ≤ N - 1) (A : Type*) [AddCommGroup A] (θ : Fin K) (n : Fin N) :
    (Finset.univ.filter (fun m : Fin (N * (L + 1) ^ (K - 1)) ↦
      N ≤ m.1 ∧ (subsetSumPIRProtocol K N L hN hK A).query θ m n = emptyQuery K L)).card =
      ((L + 1) ^ (K - 1) - 1) * (N - 1 - L) := by
  let S_g := Finset.univ.filter (fun g : SubsetSumQuery (K - 1) L ↦ g ≠ emptyQuery (K - 1) L)
  let S_d := Finset.univ.filter (fun d : Fin N ↦ L + 1 ≤ d.1)
  have hcard_g : S_g.card = (L + 1) ^ (K - 1) - 1 := by
    have hEq : S_g = (Finset.univ : Finset (SubsetSumQuery (K - 1) L)).erase
        (emptyQuery (K - 1) L) := by
      ext g; simp [S_g]
    rw [hEq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, card_subsetSumQuery]
  have hcard_d : S_d.card = N - 1 - L := by
    have h := card_fin_ge_eq (B := L + 1) (N := N) (by omega)
    dsimp only [S_d]
    omega
  rw [← hcard_g, ← hcard_d, ← Finset.card_product]
  symm
  refine Finset.card_bij (fun (p : SubsetSumQuery (K - 1) L × Fin N) _ ↦
    optionDecompEquiv (by omega) ((shiftFromDbEquiv (by omega) n).symm p.2, p.1)) ?_ ?_ ?_
  · rintro ⟨g, d⟩ hp
    rcases Finset.mem_product.1 hp with ⟨hg_mem, hd_mem⟩
    have hg : g ≠ emptyQuery (K - 1) L := (Finset.mem_filter.1 hg_mem).2
    have hd : L + 1 ≤ d.1 := (Finset.mem_filter.1 hd_mem).2
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_⟩
    · dsimp only
      have hnlt : ¬ (optionDecompEquiv (by omega)
          ((shiftFromDbEquiv (by omega) n).symm d, g)).1 < N := by
        rw [optionDecompEquiv_lt_iff]
        exact hg
      omega
    · rw [subsetSumPIRProtocol_query_eq_rawQuery]
      have hrmod : (⟨(optionDecompEquiv (by omega)
          ((shiftFromDbEquiv (by omega) n).symm d, g)).1 % N,
          Nat.mod_lt _ (by omega)⟩ : Fin N) = (shiftFromDbEquiv (by omega) n).symm d :=
        Fin.ext (optionDecompEquiv_mod (by omega) _ _)
      have hdoff : dbOffsetEquiv (by omega) ((shiftFromDbEquiv (by omega) n).symm d) n =
          shiftFromDbEquiv (by omega) n ((shiftFromDbEquiv (by omega) n).symm d) := rfl
      rw [hrmod, hdoff, Equiv.apply_symm_apply, optionSideQuery_optionDecompEquiv,
        rawQuery_eq_emptyQuery_iff]
      exact Or.inr ⟨hg, hd⟩
  · rintro ⟨g₁, d₁⟩ _ ⟨g₂, d₂⟩ _ hEq
    have h1 := (optionDecompEquiv (K := K) (L := L) (by omega)).injective hEq
    exact Prod.ext (Prod.mk.inj h1).2
      ((shiftFromDbEquiv (by omega) n).symm.injective (Prod.mk.inj h1).1)
  · intro m hm
    rcases (Finset.mem_filter.1 hm).2 with ⟨hle, hq⟩
    obtain ⟨⟨r, g⟩, hmEq⟩ := (optionDecompEquiv (K := K) (L := L) (by omega)).surjective m
    rw [← hmEq] at hle hq ⊢
    have hg : g ≠ emptyQuery (K - 1) L := fun hEq ↦ by
      have := (optionDecompEquiv_lt_iff (by omega) r g).2 hEq
      omega
    refine ⟨(g, shiftFromDbEquiv (by omega) n r), Finset.mem_product.2
      ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hg⟩,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩, ?_⟩
    · rw [subsetSumPIRProtocol_query_eq_rawQuery] at hq
      have hrmod : (⟨(optionDecompEquiv (by omega) (r, g)).1 % N,
          Nat.mod_lt _ (by omega)⟩ : Fin N) = r := Fin.ext (optionDecompEquiv_mod (by omega) _ _)
      rw [hrmod, optionSideQuery_optionDecompEquiv, rawQuery_eq_emptyQuery_iff] at hq
      rcases hq with ⟨hEq, _⟩ | ⟨_, hL1⟩
      · exact absurd hEq hg
      · exact hL1
    · simp

/-- Total empty-query fiber cardinality at any database `n` and message `θ`, independent of `θ` and
`n`. -/
theorem subsetSumPIRProtocol_card_filter_emptyQuery {K N L : ℕ} (hN : 2 ≤ N) (hK : 1 ≤ K)
    (hLN : L ≤ N - 1) (A : Type*) [AddCommGroup A] (θ : Fin K) (n : Fin N) :
    (Finset.univ.filter (fun m : Fin (N * (L + 1) ^ (K - 1)) ↦
      (subsetSumPIRProtocol K N L hN hK A).query θ m n = emptyQuery K L)).card =
      (N - L) + ((L + 1) ^ (K - 1) - 1) * (N - 1 - L) := by
  have hunion : Finset.univ.filter (fun m : Fin (N * (L + 1) ^ (K - 1)) ↦
        (subsetSumPIRProtocol K N L hN hK A).query θ m n = emptyQuery K L) =
      Finset.univ.filter (fun m ↦
        m.1 < N ∧ (subsetSumPIRProtocol K N L hN hK A).query θ m n = emptyQuery K L) ∪
      Finset.univ.filter (fun m ↦
        N ≤ m.1 ∧ (subsetSumPIRProtocol K N L hN hK A).query θ m n = emptyQuery K L) := by
    ext m
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hq
      by_cases hlt : m.1 < N
      · exact Or.inl ⟨hlt, hq⟩
      · exact Or.inr ⟨by omega, hq⟩
    · rintro (⟨_, hq⟩ | ⟨_, hq⟩) <;> exact hq
  have hdisj : Disjoint
      (Finset.univ.filter (fun m : Fin (N * (L + 1) ^ (K - 1)) ↦
        m.1 < N ∧ (subsetSumPIRProtocol K N L hN hK A).query θ m n = emptyQuery K L))
      (Finset.univ.filter (fun m ↦
        N ≤ m.1 ∧ (subsetSumPIRProtocol K N L hN hK A).query θ m n = emptyQuery K L)) := by
    rw [Finset.disjoint_left]
    intro m hm1 hm2
    have h1 := (Finset.mem_filter.1 hm1).2.1
    have h2 := (Finset.mem_filter.1 hm2).2.1
    omega
  rw [hunion, Finset.card_union_of_disjoint hdisj,
    subsetSumPIRProtocol_card_filter_lt_emptyQuery hN hK hLN A θ n,
    subsetSumPIRProtocol_card_filter_le_emptyQuery hN hK hLN A θ n]

private lemma card_db_filter_eq {K N L : ℕ} (hN : 2 ≤ N) (hK : 1 ≤ K) (A : Type*)
    [AddCommGroup A] (θ : Fin K) (m : Fin (N * (L + 1) ^ (K - 1)))
    (P : SubsetSumQuery K L → Prop) [DecidablePred P] :
    (Finset.univ.filter (fun n : Fin N ↦
      P ((subsetSumPIRProtocol K N L hN hK A).query θ m n))).card =
      (Finset.univ.filter (fun d : Fin N ↦
        P (rawQuery hK θ d.1 (optionSideQuery K L (by omega) m)))).card := by
  let r₀ : Fin N := ⟨m.1 % N, Nat.mod_lt _ (by omega)⟩
  refine Finset.card_bij (fun (n : Fin N) _ ↦ dbOffsetEquiv (by omega) r₀ n) ?_ ?_ ?_
  · intro n hn
    have hP := (Finset.mem_filter.1 hn).2
    rw [subsetSumPIRProtocol_query_eq_rawQuery] at hP
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hP⟩
  · intro n₁ _ n₂ _ hEq
    exact (dbOffsetEquiv (by omega) r₀).injective hEq
  · intro d hd
    refine ⟨(dbOffsetEquiv (by omega) r₀).symm d, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩,
      Equiv.apply_symm_apply _ _⟩
    rw [subsetSumPIRProtocol_query_eq_rawQuery]
    change P (rawQuery hK θ (dbOffsetEquiv (by omega) r₀ ((dbOffsetEquiv (by omega) r₀).symm d)).1
      (optionSideQuery K L (by omega) m))
    rw [Equiv.apply_symm_apply]
    exact (Finset.mem_filter.1 hd).2

/-- Number of databases receiving `emptyQuery K L` under fixed option `m`: $N - L$ in Step 1
(`m.1 < N`) and $N - 1 - L$ in Steps $2 \dots K$ (`N ≤ m.1`). -/
theorem subsetSumPIRProtocol_card_db_emptyQuery {K N L : ℕ} (hN : 2 ≤ N) (hK : 1 ≤ K)
    (hLN : L ≤ N - 1) (A : Type*) [AddCommGroup A] (θ : Fin K)
    (m : Fin (N * (L + 1) ^ (K - 1))) :
    (Finset.univ.filter (fun n : Fin N ↦
      (subsetSumPIRProtocol K N L hN hK A).query θ m n = emptyQuery K L)).card =
      if m.1 < N then N - L else N - 1 - L := by
  rw [card_db_filter_eq hN hK A θ m (fun q ↦ q = emptyQuery K L)]
  set g := optionSideQuery K L (by omega) m
  by_cases hlt : m.1 < N
  · have hg : g = emptyQuery (K - 1) L := (optionSideQuery_eq_emptyQuery_iff (by omega) m).2 hlt
    simp only [hlt, ↓reduceIte]
    have hset : Finset.univ.filter (fun d : Fin N ↦ rawQuery hK θ d.1 g = emptyQuery K L) =
        Finset.univ.filter (fun d : Fin N ↦ L ≤ d.1) := by
      ext d; simp [rawQuery_eq_emptyQuery_iff, hg]
    rw [hset, card_fin_ge_eq (by omega)]
  · have hg : g ≠ emptyQuery (K - 1) L :=
      fun h ↦ hlt ((optionSideQuery_eq_emptyQuery_iff (by omega) m).1 h)
    simp only [hlt, ↓reduceIte]
    have hset : Finset.univ.filter (fun d : Fin N ↦ rawQuery hK θ d.1 g = emptyQuery K L) =
        Finset.univ.filter (fun d : Fin N ↦ L + 1 ≤ d.1) := by
      ext d; simp [rawQuery_eq_emptyQuery_iff, hg]
    rw [hset, card_fin_ge_eq (by omega)]
    omega

/-- Number of databases under option `m` receiving a support-`r` query that includes desired
message `θ`: equals `L` when the side-query support has size `r - 1`, and `0` otherwise. -/
theorem subsetSumPIRProtocol_card_db_mem_querySupport {K N L : ℕ} (hN : 2 ≤ N) (hK : 1 ≤ K)
    (hLN : L ≤ N - 1) (A : Type*) [AddCommGroup A] (θ : Fin K)
    (m : Fin (N * (L + 1) ^ (K - 1))) {r : ℕ} (hr : 1 ≤ r) :
    (Finset.univ.filter (fun n : Fin N ↦
      (querySupport ((subsetSumPIRProtocol K N L hN hK A).query θ m n)).card = r ∧
        (subsetSumPIRProtocol K N L hN hK A).query θ m n θ ≠ none)).card =
      if (querySupport (optionSideQuery K L (by omega) m)).card = r - 1 then L else 0 := by
  rw [card_db_filter_eq hN hK A θ m (fun q ↦ (querySupport q).card = r ∧ q θ ≠ none)]
  set g := optionSideQuery K L (by omega) m
  by_cases hlt : m.1 < N
  · have hg : g = emptyQuery (K - 1) L := (optionSideQuery_eq_emptyQuery_iff (by omega) m).2 hlt
    have hs : (querySupport g).card = 0 := by simp [hg]
    rw [hs]
    have hset : Finset.univ.filter (fun d : Fin N ↦
          (querySupport (rawQuery hK θ d.1 g)).card = r ∧ rawQuery hK θ d.1 g θ ≠ none) =
        if 0 = r - 1 then Finset.univ.filter (fun d : Fin N ↦ d.1 < L) else ∅ := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, rawQuery, hg, ↓reduceIte, ne_eq]
      by_cases hd : d.1 < L
      · simp only [hd, ↓reduceDIte, Function.update_self, reduceCtorEq, not_false_eq_true, and_true,
          card_querySupport_update_of_eq_none (emptyQuery_apply K L θ), querySupport_emptyQuery,
          Finset.card_empty, zero_add]
        by_cases hr1 : 0 = r - 1
        · simp only [hr1, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, hd, and_self, iff_true]
          omega
        · simp only [hr1, ↓reduceIte, Finset.notMem_empty, iff_false]
          omega
      · simp only [hd, ↓reduceDIte, emptyQuery_apply, not_true_eq_false, and_false, false_iff]
        split_ifs <;> simp [hd]
    rw [hset]
    split_ifs
    · exact card_fin_lt_eq (by omega)
    · exact Finset.card_empty
  · have hg : g ≠ emptyQuery (K - 1) L :=
      fun h ↦ hlt ((optionSideQuery_eq_emptyQuery_iff (by omega) m).1 h)
    have hs_pos : 0 < (querySupport g).card := by
      rw [Finset.card_pos, Finset.nonempty_iff_ne_empty, ne_eq, querySupport_eq_empty_iff]
      exact hg
    have hset : Finset.univ.filter (fun d : Fin N ↦
          (querySupport (rawQuery hK θ d.1 g)).card = r ∧ rawQuery hK θ d.1 g θ ≠ none) =
        if (querySupport g).card = r - 1
        then Finset.univ.filter (fun d : Fin N ↦ d.1 ≠ 0 ∧ d.1 - 1 < L) else ∅ := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, rawQuery, hg, ↓reduceIte, ne_eq]
      by_cases hd0 : d.1 = 0
      · simp only [hd0, ↓reduceIte, liftSideQuery_self, not_true_eq_false, and_false, false_iff]
        split_ifs <;> simp [hd0]
      · simp only [hd0, ↓reduceIte]
        by_cases hdL : d.1 - 1 < L
        · simp only [hdL, ↓reduceDIte, Function.update_self, reduceCtorEq, not_false_eq_true,
            and_true, card_querySupport_update_of_eq_none (liftSideQuery_self hK θ g),
            card_querySupport_liftSideQuery]
          by_cases hsr : (querySupport g).card = r - 1
          · simp only [hsr, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, hd0,
              not_false_eq_true, hdL, and_self, iff_true]
            omega
          · simp only [hsr, ↓reduceIte, Finset.notMem_empty, iff_false]
            omega
        · simp only [hdL, ↓reduceDIte, emptyQuery_apply, not_true_eq_false, and_false, false_iff]
          split_ifs <;> simp [hdL]
    rw [hset]
    split_ifs
    · conv_rhs => rw [← Fintype.card_fin L, ← Finset.card_univ]
      symm
      refine Finset.card_bij (fun (ℓ : Fin L) _ ↦ ⟨ℓ.1 + 1, by have := ℓ.2; omega⟩) ?_ ?_ ?_
      · intro ℓ _
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp only; omega,
          by simp only; exact ℓ.2⟩
      · intro ℓ₁ _ ℓ₂ _ hEq
        have hv := congrArg Fin.val hEq
        simp only at hv
        exact Fin.ext (by omega)
      · intro d hd
        rcases (Finset.mem_filter.1 hd).2 with ⟨hd0, hdL⟩
        exact ⟨⟨d.1 - 1, hdL⟩, Finset.mem_univ _, by ext; simp only; omega⟩
    · exact Finset.card_empty

/-- Number of databases under option `m` receiving a support-`r` query (`r ≥ 1`) that omits desired
message `θ`: equals `1` when the side-query support has size `r`, and `0` otherwise. -/
theorem subsetSumPIRProtocol_card_db_notMem_querySupport {K N L : ℕ} (hN : 2 ≤ N) (hK : 1 ≤ K)
    (A : Type*) [AddCommGroup A] (θ : Fin K) (m : Fin (N * (L + 1) ^ (K - 1))) {r : ℕ}
    (hr : 1 ≤ r) :
    (Finset.univ.filter (fun n : Fin N ↦
      (querySupport ((subsetSumPIRProtocol K N L hN hK A).query θ m n)).card = r ∧
        (subsetSumPIRProtocol K N L hN hK A).query θ m n θ = none)).card =
      if (querySupport (optionSideQuery K L (by omega) m)).card = r then 1 else 0 := by
  rw [card_db_filter_eq hN hK A θ m (fun q ↦ (querySupport q).card = r ∧ q θ = none)]
  set g := optionSideQuery K L (by omega) m
  have hr0 : r ≠ 0 := by omega
  by_cases hlt : m.1 < N
  · have hg : g = emptyQuery (K - 1) L := (optionSideQuery_eq_emptyQuery_iff (by omega) m).2 hlt
    have hs : (querySupport g).card = 0 := by simp [hg]
    have h0ne : 0 ≠ r := by omega
    rw [hs]
    simp only [h0ne, ↓reduceIte]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro d _
    simp only [rawQuery, hg, ↓reduceIte]
    split_ifs <;> simp [h0ne]
  · have hg : g ≠ emptyQuery (K - 1) L :=
      fun h ↦ hlt ((optionSideQuery_eq_emptyQuery_iff (by omega) m).1 h)
    let z₀ : Fin N := ⟨0, by omega⟩
    have hset : Finset.univ.filter (fun d : Fin N ↦
          (querySupport (rawQuery hK θ d.1 g)).card = r ∧ rawQuery hK θ d.1 g θ = none) =
        if (querySupport g).card = r then {z₀} else ∅ := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, rawQuery, hg, ↓reduceIte]
      by_cases hd0 : d.1 = 0
      · have hdEq : d = z₀ := Fin.ext hd0
        simp only [hd0, ↓reduceIte, card_querySupport_liftSideQuery, liftSideQuery_self, and_true]
        split_ifs with hsr <;> simp [hsr, hdEq]
      · have hdNe : d ≠ z₀ := fun h ↦ hd0 (congrArg Fin.val h)
        simp only [hd0, ↓reduceIte]
        by_cases hdL : d.1 - 1 < L
        · simp only [hdL, ↓reduceDIte, Function.update_self, reduceCtorEq, and_false, false_iff]
          split_ifs <;> simp [hdNe]
        · simp only [hdL, ↓reduceDIte, querySupport_emptyQuery, Finset.card_empty, emptyQuery_apply,
            and_true]
          have h0ne : 0 ≠ r := by omega
          simp only [h0ne, false_iff]
          split_ifs <;> simp [hdNe]
    rw [hset]
    split_ifs
    · exact Finset.card_singleton _
    · exact Finset.card_empty

end Papers.arxiv_2105_08114
