module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmed Farah, "Cutoff Phenomenon and
   Limiting Profile of a Random Walk on the Symmetric Group", arXiv:2112.04655 (v1),
   https://arxiv.org/abs/2112.04655. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.Charlier
public import PaperLib.RepresentationTheory.Symmetric.TensorStandard
public import Papers.arxiv_2112_04655.Defs
public import TauCeti.Combinatorics.Enumerative.Partition.Basic
public import TauCeti.Combinatorics.Young.Kostka
public import TauCeti.Combinatorics.Young.StandardTableau.Basic
public import TauCeti.RepresentationTheory.Symmetric.PermutationModule.Basic

import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Nat.Choose.Basic
import TauCeti.RepresentationTheory.Symmetric.PermutationModule.YoungRule
import TauCeti.RepresentationTheory.Symmetric.Specht.HookLength

/-!
# Charlier Character-Sum Identity on Large-First-Row Partitions

Exact Charlier polynomial evaluation and symmetric-group character-sum identity on the
large-first-row layer $(n - j, \mu)$ for Teyssier's limiting profile theorem (Theorem 2) in
Ahmed Farah, *Cutoff Phenomenon and Limiting Profile of a Random Walk on the
Symmetric Group* (`arXiv:2112.04655v1`), proved under standard Lean axioms on canonical `Mathlib`,
`TauCeti`, and `PaperLib` carriers.

## Main declarations

- `Papers.arxiv_2112_04655.eval_charlierPoly_one_eq_sum`: falling-factorial expansion of
  $(-1)^j C_j(x; 1)$ at $x \in \mathbb{N}$.
- `Papers.arxiv_2112_04655.char_permutationModule_hookPartition`: permutation-module character
  identity $\chi_{M^{(n - j, 1^j)}}(\sigma) = (\mathrm{fix}(\sigma))_j$ on canonical
  `Nat.Partition.hookPartition`.
- `Papers.arxiv_2112_04655.kostkaNumber_hookPartition_eq_zero_of_rowLen_lt`,
  `Papers.arxiv_2112_04655.kostkaNumber_attachFirstRow_hookPartition`: vanishing and exact
  formula $K_{(n - r, \nu), (n - j, 1^j)} = \binom{j}{r} f^\nu$ for hook Kostka numbers.
- `Papers.arxiv_2112_04655.sum_finrank_mul_spechtChar_attachFirstRow`: exact Charlier
  character-sum identity $\sum_{\mu \vdash j} d_\mu \chi^{(n - j, \mu)}(\sigma) =
  (-1)^j C_j(\mathrm{fix}(\sigma); 1)$.

## Source correspondence

- `main.tex` (`arXiv:2112.04655v1`):
  - Section 1 and Section 4 (Teyssier's limiting profile character-sum identity
    via Young's rule on hook partitions and binomial inversion).

## Formalization notes

None in this module; see `Papers/arxiv_2112_04655/README.md`.
-/

public section

open scoped BigOperators
open PaperLib

namespace Papers.arxiv_2112_04655

/-- Falling-factorial expansion of the parameter-$1$ Charlier polynomial at natural numbers:
$(-1)^j C_j(x; 1) = \sum_{r = 0}^j (-1)^{j - r} \binom{j}{r} (x)_r$. -/
theorem eval_charlierPoly_one_eq_sum (j x : ℕ) :
    (-1 : ℝ) ^ j * (Polynomial.charlierPoly ℝ 1 j).eval (x : ℝ) =
      ∑ r ∈ Finset.range (j + 1),
        (-1 : ℝ) ^ (j - r) * (j.choose r : ℝ) * (x.descFactorial r : ℝ) := by
  rw [Polynomial.eval_charlierPoly, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hrj : r ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  rw [inv_one, one_pow, mul_one, ascPochhammer_eval_neg_eq_descPochhammer,
    descPochhammer_eval_eq_descFactorial]
  have hsign : (-1 : ℝ) ^ j * (-1 : ℝ) ^ r = (-1 : ℝ) ^ (j - r) := by
    have h1 : (-1 : ℝ) ^ (j - r) * (-1 : ℝ) ^ r = (-1 : ℝ) ^ j := by
      rw [← pow_add, Nat.sub_add_cancel hrj]
    have h2 : (-1 : ℝ) ^ r * (-1 : ℝ) ^ r = 1 := by rw [← mul_pow]; norm_num
    calc (-1 : ℝ) ^ j * (-1 : ℝ) ^ r
        = ((-1 : ℝ) ^ (j - r) * (-1 : ℝ) ^ r) * (-1 : ℝ) ^ r := by rw [h1]
      _ = (-1 : ℝ) ^ (j - r) * ((-1 : ℝ) ^ r * (-1 : ℝ) ^ r) := by ring
      _ = (-1 : ℝ) ^ (j - r) := by rw [h2, mul_one]
  calc (-1 : ℝ) ^ j * ((j.choose r : ℝ) * ((-1 : ℝ) ^ r * (x.descFactorial r : ℝ)))
      = ((-1 : ℝ) ^ j * (-1 : ℝ) ^ r) * (j.choose r : ℝ) * (x.descFactorial r : ℝ) := by ring
    _ = (-1 : ℝ) ^ (j - r) * (j.choose r : ℝ) * (x.descFactorial r : ℝ) := by rw [hsign]

private lemma hookPartition_zero_eq_indiscrete (n : ℕ) :
    Nat.Partition.hookPartition n 0 = Nat.Partition.indiscrete n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Nat.Partition.ext ((Nat.Partition.partition_zero_parts _).trans
      (Nat.Partition.partition_zero_parts _).symm)
  · exact Nat.Partition.hookPartition_zero hn

/-- Permutation-module character of the canonical hook partition $(n - j, 1^j)$: for $2j \le n$
and every $\sigma \in \mathfrak{S}_n$, the character of $M^{(n - j, 1^j)}$ at $\sigma$ equals the
falling factorial $(\mathrm{fix}(\sigma))_j$. -/
theorem char_permutationModule_hookPartition {n j : ℕ} (hj : 2 * j ≤ n)
    (σ : Equiv.Perm (Fin n)) :
    (TauCeti.permutationModule (R := ℚ) (Nat.Partition.hookPartition n j)).ρ.character σ =
      ((Finset.univ.filter fun i : Fin n ↦ σ i = i).card.descFactorial j : ℚ) := by
  classical
  rw [TauCeti.char_permutationModule]
  congr 1
  rcases Nat.eq_zero_or_pos j with rfl | hjpos
  · rw [hookPartition_zero_eq_indiscrete, Nat.descFactorial_zero, TauCeti.youngSubgroup_indiscrete]
    rw [Nat.card_eq_one_iff_unique]
    refine ⟨⟨fun ⟨a, _⟩ ⟨b, _⟩ ↦ Subtype.ext ?_⟩, ⟨⟨(1 : Equiv.Perm (Fin n)), ?_⟩⟩⟩
    · induction a using QuotientGroup.induction_on with | H g₁ =>
      induction b using QuotientGroup.induction_on with | H g₂ =>
      exact QuotientGroup.eq.mpr trivial
    · rw [MulAction.Quotient.smul_coe, smul_eq_mul, mul_one]
      exact QuotientGroup.eq.mpr trivial
  · set μ := Nat.Partition.hookPartition n j
    have hsort : μ.parts.sort (· ≥ ·) = (n - j) :: List.replicate j 1 :=
      Nat.Partition.sort_parts_hookPartition (by omega : j < n)
    have hlen : (μ.parts.sort (· ≥ ·)).length = j + 1 := by simp [hsort]
    have hget : ∀ i : Fin j, (μ.parts.sort (· ≥ ·)).get ⟨i.1 + 1, by omega⟩ = 1 := fun i ↦ by
      simp [hsort]
    let base : Fin j → Fin n := fun i ↦
      TauCeti.youngBlocksEquiv μ ⟨⟨i.1 + 1, by omega⟩, ⟨0, by rw [hget i]; omega⟩⟩
    have hblock_base : ∀ i : Fin j, TauCeti.youngBlock μ (base i) = ⟨i.1 + 1, by omega⟩ :=
      fun i ↦ TauCeti.youngBlock_youngBlocksEquiv μ _
    have hbase_inj : Function.Injective base := fun i₁ i₂ h ↦ by
      have hb := congrArg (fun x ↦ (TauCeti.youngBlock μ x).1) h
      simp only [hblock_base] at hb
      exact Fin.ext (by omega)
    have huniq_block : ∀ (i : Fin j) (x : Fin n),
        TauCeti.youngBlock μ x = ⟨i.1 + 1, by omega⟩ → x = base i := fun i x hx ↦ by
      let bi : Fin (μ.parts.sort (· ≥ ·)).length := ⟨i.1 + 1, by omega⟩
      have hbi_eq : (μ.parts.sort (· ≥ ·))[(bi : ℕ)] = 1 := by simpa [bi] using hget i
      let k := (TauCeti.youngBlockEquiv μ bi).symm ⟨x, hx⟩
      have hk : k = ⟨0, by rw [hbi_eq]; omega⟩ := Fin.ext (by have := k.2; omega)
      have heq := congrArg (fun t ↦ (TauCeti.youngBlockEquiv μ bi t).1) hk
      rw [Equiv.apply_symm_apply, TauCeti.youngBlockEquiv_apply] at heq
      exact heq
    have hmem_iff : ∀ h : Equiv.Perm (Fin n),
        h ∈ TauCeti.youngSubgroup μ ↔ ∀ i : Fin j, h (base i) = base i := fun h ↦ by
      rw [TauCeti.mem_youngSubgroup_iff, funext_iff]
      simp only [Function.comp_apply]
      constructor
      · intro hh i
        exact huniq_block i (h (base i)) ((hh (base i)).trans (hblock_base i))
      · intro hh x
        by_cases h0 : (TauCeti.youngBlock μ x).1 = 0
        · apply Fin.ext
          rw [h0]
          by_contra hne
          have hlt : (TauCeti.youngBlock μ (h x)).1 - 1 < j := by
            have := (TauCeti.youngBlock μ (h x)).2; omega
          let idx : Fin j := ⟨(TauCeti.youngBlock μ (h x)).1 - 1, hlt⟩
          have hbx : TauCeti.youngBlock μ (h x) = ⟨idx.1 + 1, by omega⟩ :=
            Fin.ext (by simp [idx]; omega)
          have hxeq : x = base idx :=
            h.injective ((huniq_block idx (h x) hbx).trans (hh idx).symm)
          have := congrArg Fin.val ((congrArg (TauCeti.youngBlock μ) hxeq).trans (hblock_base idx))
          omega
        · have hlt : (TauCeti.youngBlock μ x).1 - 1 < j := by
            have := (TauCeti.youngBlock μ x).2; omega
          let idx : Fin j := ⟨(TauCeti.youngBlock μ x).1 - 1, hlt⟩
          have hbx : TauCeti.youngBlock μ x = ⟨idx.1 + 1, by omega⟩ :=
            Fin.ext (by simp [idx]; omega)
          have hxeq : x = base idx := huniq_block idx x hbx
          rw [hxeq, hh idx]
    let ψ : Equiv.Perm (Fin n) → (Fin j ↪ Fin n) := fun g ↦
      ⟨fun i ↦ g (base i), g.injective.comp hbase_inj⟩
    have hψ_eq : ∀ g₁ g₂ : Equiv.Perm (Fin n),
        (g₁ : Equiv.Perm (Fin n) ⧸ TauCeti.youngSubgroup μ) = g₂ ↔ ψ g₁ = ψ g₂ := fun g₁ g₂ ↦ by
      rw [QuotientGroup.eq, hmem_iff]
      constructor
      · intro h; exact Function.Embedding.ext fun i ↦ (g₁.symm_apply_eq.mp (h i)).symm
      · intro h i
        change g₁.symm (g₂ (base i)) = base i
        exact g₁.symm_apply_eq.mpr (congrArg (fun f : Fin j ↪ Fin n ↦ f i) h).symm
    let Φ : (Equiv.Perm (Fin n) ⧸ TauCeti.youngSubgroup μ) → (Fin j ↪ Fin n) := fun q ↦
      Quotient.liftOn' q ψ fun g₁ g₂ hr ↦ (hψ_eq g₁ g₂).mp (Quotient.sound' hr)
    have hΦ_inj : Function.Injective Φ := fun q₁ q₂ hq ↦ by
      induction q₁ using QuotientGroup.induction_on with | H g₁ =>
      induction q₂ using QuotientGroup.induction_on with | H g₂ =>
      exact (hψ_eq g₁ g₂).mpr hq
    have hcard_dom : Nat.card (Equiv.Perm (Fin n) ⧸ TauCeti.youngSubgroup μ) =
        n.descFactorial j := by
      rw [← Subgroup.index_eq_card, TauCeti.youngSubgroup_index,
        Nat.descFactorial_eq_div (by omega)]
      congr 1
      have hparts : μ.parts = ↑((n - j) :: List.replicate j 1) := by
        rw [← hsort, Multiset.sort_eq]
      rw [hparts, Multiset.map_coe, Multiset.prod_coe, List.map_cons, List.prod_cons,
        List.map_replicate, List.prod_replicate, Nat.factorial_one, one_pow, mul_one]
    have hcard_cod : Nat.card (Fin j ↪ Fin n) = n.descFactorial j := by
      rw [Nat.card_eq_fintype_card, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
    have : Fintype (Equiv.Perm (Fin n) ⧸ TauCeti.youngSubgroup μ) := Fintype.ofFinite _
    have hΦ_bij : Function.Bijective Φ :=
      (Fintype.bijective_iff_injective_and_card Φ).mpr ⟨hΦ_inj, by
        rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcard_dom, hcard_cod]⟩
    let eQ : (Equiv.Perm (Fin n) ⧸ TauCeti.youngSubgroup μ) ≃ (Fin j ↪ Fin n) :=
      Equiv.ofBijective Φ hΦ_bij
    have hΦ_smul : ∀ (q : Equiv.Perm (Fin n) ⧸ TauCeti.youngSubgroup μ) (i : Fin j),
        eQ (σ • q) i = σ (eQ q i) := fun q i ↦ by
      induction q using QuotientGroup.induction_on with | H g =>
      rw [MulAction.Quotient.smul_coe, smul_eq_mul]
      rfl
    have hfix_iff : ∀ q : Equiv.Perm (Fin n) ⧸ TauCeti.youngSubgroup μ,
        σ • q = q ↔ ∀ i : Fin j, σ (eQ q i) = eQ q i := fun q ↦ by
      rw [← eQ.injective.eq_iff, Function.Embedding.ext_iff]
      exact forall_congr' fun i ↦ by rw [hΦ_smul]
    let eFix : {q : Equiv.Perm (Fin n) ⧸ TauCeti.youngSubgroup μ // σ • q = q} ≃
        (Fin j ↪ {a : Fin n // σ a = a}) :=
      (Equiv.subtypeEquiv eQ (q := fun f ↦ ∀ i : Fin j, σ (f i) = f i) hfix_iff).trans
        { toFun := fun ⟨f, hf⟩ ↦
            ⟨fun i ↦ ⟨f i, hf i⟩, fun _ _ h ↦ f.injective (congrArg Subtype.val h)⟩
          invFun := fun g ↦
            ⟨⟨fun i ↦ (g i).1, fun _ _ h ↦ g.injective (Subtype.ext h)⟩, fun i ↦ (g i).2⟩
          left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (Function.Embedding.ext fun _ ↦ rfl)
          right_inv := fun _ ↦ Function.Embedding.ext fun _ ↦ Subtype.ext rfl }
    rw [Nat.card_congr eFix, Nat.card_eq_fintype_card, Fintype.card_embedding_eq,
      Fintype.card_fin, Fintype.card_subtype]

private lemma rowLen_ofPartition_hookPartition {n j : ℕ} (hj : 2 * j ≤ n) (k : ℕ) :
    (YoungDiagram.ofPartition (Nat.Partition.hookPartition n j)).rowLen k =
      if k = 0 then n - j else if k - 1 < j then 1 else 0 := by
  rcases Nat.eq_zero_or_pos j with rfl | hjpos
  · rw [hookPartition_zero_eq_indiscrete]
    rcases k with _ | k
    · simp only [↓reduceIte, Nat.sub_zero]
      have hcard := YoungDiagram.card_ofPartition (Nat.Partition.indiscrete n)
      have hcol : (YoungDiagram.ofPartition (Nat.Partition.indiscrete n)).colLen 0 ≤ 1 :=
        YoungDiagram.colLen_ofPartition_indiscrete_le_one n
      have hsum := YoungDiagram.card_eq_sum_range_rowLen
        (YoungDiagram.ofPartition (Nat.Partition.indiscrete n)) hcol
      simpa [hcard] using hsum.symm
    · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.not_lt_zero]
      have hcol : (YoungDiagram.ofPartition (Nat.Partition.indiscrete n)).colLen 0 ≤ 1 :=
        YoungDiagram.colLen_ofPartition_indiscrete_le_one n
      exact YoungDiagram.rowLen_eq_zero_of_colLen_le (by omega)
  · rw [← YoungDiagram.getD_rowLens, YoungDiagram.rowLens_ofPartition_eq_sort_parts,
      Nat.Partition.sort_parts_hookPartition (by omega : j < n)]
    rcases k with _ | k'
    · simp
    · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, List.getD_cons_succ]
      by_cases hk' : k' < j
      · rw [ite_eq_left hk', List.getD_eq_getElem _ _ (by simp [hk']), List.getElem_replicate]
      · rw [ite_eq_right hk', List.getD_eq_default _ _ (by simp; omega)]

/-- Vanishing of hook Kostka numbers: if $\lambda \vdash n$ has $\lambda_1 < n - j$, then
$K_{\lambda, (n - j, 1^j)} = 0$. -/
theorem kostkaNumber_hookPartition_eq_zero_of_rowLen_lt {n j : ℕ} (hj : 2 * j ≤ n)
    {lam : n.Partition} (hlt : (YoungDiagram.ofPartition lam).rowLen 0 < n - j) :
    TauCeti.kostkaNumber lam (Nat.Partition.hookPartition n j) = 0 := by
  refine TauCeti.kostkaNumber_eq_zero_of_not_dominates fun hdom ↦ ?_
  have h1 := Nat.Partition.dominates_iff.mp hdom 1
  rw [← YoungDiagram.rowLens_ofPartition_eq_sort_parts,
    ← YoungDiagram.rowLens_ofPartition_eq_sort_parts,
    YoungDiagram.sum_take_rowLens_eq_card_filter_fst,
    YoungDiagram.sum_take_rowLens_eq_card_filter_fst,
    ← YoungDiagram.sum_range_rowLen_eq_card_filter_fst,
    ← YoungDiagram.sum_range_rowLen_eq_card_filter_fst,
    Finset.range_one, Finset.sum_singleton, Finset.sum_singleton,
    rowLen_ofPartition_hookPartition hj 0] at h1
  simp only [↓reduceIte] at h1
  omega

private lemma orderEmbOfFin_congr {α : Type*} [LinearOrder α] {k : ℕ}
    {A B : Finset α} (hA : A.card = k) (hB : B.card = k) (hAB : A = B) (x : Fin k) :
    A.orderEmbOfFin hA x = B.orderEmbOfFin hB x := by
  subst hAB; rfl

private lemma diagramKostkaNumber_insertRow_hook {n j r : ℕ} (hj : 2 * j ≤ n)
    (hr : r ≤ j) (E : YoungDiagram) (hcardE : E.card = r) (hrow : E.rowLen 0 ≤ n - r) :
    TauCeti.diagramKostkaNumber (E.insertRow (n - r))
      (fun k ↦ if k = 0 then n - j else if k - 1 < j then 1 else 0) =
      j.choose r * TauCeti.standardCount E := by
  classical
  let D := E.insertRow (n - r)
  let w : ℕ → ℕ := fun k ↦ if k = 0 then n - j else if k - 1 < j then 1 else 0
  have hErow0 : E.rowLen 0 ≤ r := by
    rw [← hcardE, E.rowLen_eq_card (i := 0)]
    exact Finset.card_le_card fun c hc ↦ (YoungDiagram.mem_cells c).mpr (E.mem_row_iff.mp hc).1
  have hmemE_col : ∀ {i c : ℕ}, (i, c) ∈ E → c < n - j := fun {i c} h ↦ by
    have h1 : c < E.rowLen i := YoungDiagram.mem_iff_lt_rowLen.mp h
    have h2 : E.rowLen i ≤ E.rowLen 0 := E.rowLen_anti 0 i (Nat.zero_le i)
    omega
  -- Structural facts for any SSYT `T` of shape `D` and content `w`.
  have hbound : ∀ (T : SemistandardYoungTableau D), ⇑T.content = w →
      ∀ i c, (i, c) ∈ D → T i c ≤ j := fun T hT i c hmem ↦ by
    by_contra hgt
    have hpos : 0 < T.content (T i c) := by
      rw [SemistandardYoungTableau.content_apply, Finset.card_pos]
      exact ⟨(i, c), Finset.mem_filter.mpr ⟨(YoungDiagram.mem_cells _).mpr hmem, rfl⟩⟩
    have hw : w (T i c) = 0 := by
      dsimp only [w]
      rw [ite_eq_right (by omega : T i c ≠ 0), ite_eq_right (by omega : ¬ T i c - 1 < j)]
    rw [congrFun hT (T i c), hw] at hpos
    omega
  have hzero_iff : ∀ (T : SemistandardYoungTableau D), ⇑T.content = w →
      ∀ i c, (i, c) ∈ D → (T i c = 0 ↔ i = 0 ∧ c < n - j) := fun T hT i c hmem ↦ by
    let Z := (Finset.range (n - r)).filter fun col ↦ T 0 col = 0
    have hZ_card : Z.card = n - j := by
      have h0 : T.content 0 = n - j := by rw [congrFun hT 0]; simp [w]
      rw [SemistandardYoungTableau.content_apply] at h0
      rw [← h0]
      refine Finset.card_bij (fun col _ ↦ (0, col))
        (fun col hcol ↦ Finset.mem_filter.mpr ⟨(YoungDiagram.mem_cells _).mpr
          ((mem_insertRow_iff_of_rowLen_le hrow _).mpr
            (Or.inl ⟨rfl, Finset.mem_range.mp (Finset.mem_filter.mp hcol).1⟩)),
          (Finset.mem_filter.mp hcol).2⟩)
        (fun _ _ _ _ h ↦ (Prod.mk.inj h).2)
        (fun q hq ↦ ?_)
      have hqD : q ∈ D := (YoungDiagram.mem_cells _).mp (Finset.mem_filter.mp hq).1
      have hq0 : T q.1 q.2 = 0 := (Finset.mem_filter.mp hq).2
      have hqfst : q.1 = 0 :=
        Nat.eq_zero_of_le_zero ((SemistandardYoungTableau.le_entry T hqD).trans_eq hq0)
      have hqsnd : q.2 < n - r := by
        rcases (mem_insertRow_iff_of_rowLen_le hrow _).mp hqD with ⟨_, hlt⟩ | ⟨hpos, _⟩
        · exact hlt
        · omega
      exact ⟨q.2, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hqsnd, by simpa [hqfst] using hq0⟩,
        Prod.ext hqfst.symm rfl⟩
    have hZ_sub : Z ⊆ Finset.range (n - j) := fun col hcol ↦ by
      rw [Finset.mem_range]
      by_contra hge
      have hsub : Finset.range (col + 1) ⊆ Z := fun col' hcol' ↦ by
        have hle' : col' ≤ col := Nat.lt_succ_iff.mp (Finset.mem_range.mp hcol')
        have hlt : col < n - r := Finset.mem_range.mp (Finset.mem_filter.mp hcol).1
        have hD : (0, col) ∈ D := (mem_insertRow_iff_of_rowLen_le hrow _).mpr (Or.inl ⟨rfl, hlt⟩)
        have hle : T 0 col' ≤ T 0 col := T.row_weak_of_le hle' hD
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
          Nat.eq_zero_of_le_zero (hle.trans_eq (Finset.mem_filter.mp hcol).2)⟩
      have := (Finset.card_le_card hsub).trans_eq hZ_card
      rw [Finset.card_range] at this
      omega
    have hZ_eq : Z = Finset.range (n - j) :=
      Finset.eq_of_subset_of_card_le hZ_sub (by rw [Finset.card_range, hZ_card])
    constructor
    · intro hp0
      have hfst : i = 0 :=
        Nat.eq_zero_of_le_zero ((SemistandardYoungTableau.le_entry T hmem).trans_eq hp0)
      have hsnd : c < n - r := by
        rcases (mem_insertRow_iff_of_rowLen_le hrow _).mp hmem with ⟨_, hlt⟩ | ⟨hpos, _⟩
        · exact hlt
        · omega
      have hmemZ : c ∈ Z :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hsnd, by simpa [hfst] using hp0⟩
      rw [hZ_eq, Finset.mem_range] at hmemZ
      exact ⟨hfst, hmemZ⟩
    · rintro ⟨rfl, hsnd⟩
      have hmemZ : c ∈ Z := by rw [hZ_eq, Finset.mem_range]; exact hsnd
      exact (Finset.mem_filter.mp hmemZ).2
  have hinj_pos : ∀ (T : SemistandardYoungTableau D), ⇑T.content = w →
      ∀ i₁ c₁ i₂ c₂, (i₁, c₁) ∈ D → (i₂, c₂) ∈ D →
        0 < T i₁ c₁ → T i₁ c₁ = T i₂ c₂ → i₁ = i₂ ∧ c₁ = c₂ := by
    intro T hT i₁ c₁ i₂ c₂ h₁ h₂ hpos heq
    have hle := hbound T hT i₁ c₁ h₁
    have hcard1 : (D.cells.filter fun x ↦ T x.1 x.2 = T i₁ c₁).card = 1 := by
      rw [← SemistandardYoungTableau.content_apply, congrFun hT (T i₁ c₁)]
      dsimp only [w]
      rw [ite_eq_right (by omega : T i₁ c₁ ≠ 0), ite_eq_left (by omega : T i₁ c₁ - 1 < j)]
    have hp := Finset.card_le_one.mp hcard1.le
      (i₁, c₁) (Finset.mem_filter.mpr ⟨(YoungDiagram.mem_cells _).mpr h₁, rfl⟩)
      (i₂, c₂) (Finset.mem_filter.mpr ⟨(YoungDiagram.mem_cells _).mpr h₂, heq.symm⟩)
    exact Prod.mk.inj hp
  -- Forward map: SSYT `T` ↦ `(S, U)`.
  let lowVal (T : {T : SemistandardYoungTableau D // ⇑T.content = w}) (c : E.cells) : Fin j :=
    ⟨T.1 (c.1.1 + 1) c.1.2 - 1, by
      have hcD : (c.1.1 + 1, c.1.2) ∈ D := (mem_insertRow_iff_of_rowLen_le hrow _).mpr
        (Or.inr ⟨Nat.succ_pos _, (YoungDiagram.mem_cells _).mp c.2⟩)
      have hpos : 0 < T.1 (c.1.1 + 1) c.1.2 := Nat.pos_of_ne_zero fun h0 ↦ by
        have := (hzero_iff T.1 T.2 _ _ hcD).mp h0; omega
      have hle := hbound T.1 T.2 _ _ hcD
      omega⟩
  have hlow_inj : ∀ T : {T : SemistandardYoungTableau D // ⇑T.content = w},
      Function.Injective (lowVal T) := fun T c₁ c₂ heq ↦ by
    have hc₁D : (c₁.1.1 + 1, c₁.1.2) ∈ D := (mem_insertRow_iff_of_rowLen_le hrow _).mpr
      (Or.inr ⟨Nat.succ_pos _, (YoungDiagram.mem_cells _).mp c₁.2⟩)
    have hc₂D : (c₂.1.1 + 1, c₂.1.2) ∈ D := (mem_insertRow_iff_of_rowLen_le hrow _).mpr
      (Or.inr ⟨Nat.succ_pos _, (YoungDiagram.mem_cells _).mp c₂.2⟩)
    have hpos₁ : 0 < T.1 (c₁.1.1 + 1) c₁.1.2 := Nat.pos_of_ne_zero fun h0 ↦ by
      have := (hzero_iff T.1 T.2 _ _ hc₁D).mp h0; omega
    have hpos₂ : 0 < T.1 (c₂.1.1 + 1) c₂.1.2 := Nat.pos_of_ne_zero fun h0 ↦ by
      have := (hzero_iff T.1 T.2 _ _ hc₂D).mp h0; omega
    have hv := congrArg Fin.val heq
    dsimp only [lowVal] at hv
    have hp := hinj_pos T.1 T.2 _ _ _ _ hc₁D hc₂D hpos₁ (by omega)
    exact Subtype.ext (Prod.ext (Nat.succ.inj hp.1) hp.2)
  let toPair : {T : SemistandardYoungTableau D // ⇑T.content = w} →
      {S : Finset (Fin j) // S.card = r} × TauCeti.StandardYoungTableau E := fun T ↦
    let S : Finset (Fin j) := Finset.univ.image (lowVal T)
    have hScardE : S.card = E.card := by
      rw [Finset.card_image_of_injective _ (hlow_inj T), Finset.card_univ, Fintype.card_coe]
    have hbij : Function.Bijective (fun c : E.cells ↦
        (⟨lowVal T c, Finset.mem_image.mpr ⟨c, Finset.mem_univ c, rfl⟩⟩ : S)) :=
      ⟨fun c₁ c₂ h ↦ hlow_inj T (congrArg Subtype.val h),
       fun ⟨a, ha⟩ ↦ by
         rcases Finset.mem_image.mp ha with ⟨c, _, rfl⟩
         exact ⟨c, rfl⟩⟩
    let iso : E.cells ≃ Fin E.card :=
      (Equiv.ofBijective _ hbij).trans (S.orderIsoOfFin hScardE).symm.toEquiv
    (⟨S, hScardE.trans hcardE⟩,
     { toTableau := iso
       row_strict' := fun {i c₁ c₂} hlt hc₂ ↦ by
         have hc₁ : (i, c₁) ∈ E := E.up_left_mem le_rfl hlt.le hc₂
         change (S.orderIsoOfFin hScardE).symm _ < (S.orderIsoOfFin hScardE).symm _
         rw [OrderIso.lt_iff_lt, Subtype.mk_lt_mk]
         have hc₂D : (i + 1, c₂) ∈ D := (mem_insertRow_iff_of_rowLen_le hrow _).mpr
           (Or.inr ⟨Nat.succ_pos _, hc₂⟩)
         have hc₁D : (i + 1, c₁) ∈ D := (mem_insertRow_iff_of_rowLen_le hrow _).mpr
           (Or.inr ⟨Nat.succ_pos _, hc₁⟩)
         have hle := T.1.row_weak hlt hc₂D
         have hpos : 0 < T.1 (i + 1) c₁ := Nat.pos_of_ne_zero fun h0 ↦ by
           have := (hzero_iff T.1 T.2 _ _ hc₁D).mp h0; omega
         have hne : T.1 (i + 1) c₁ ≠ T.1 (i + 1) c₂ := fun heq ↦ by
           have := hinj_pos T.1 T.2 _ _ _ _ hc₁D hc₂D hpos heq; omega
         refine Fin.mk_lt_mk.mpr ?_
         change T.1 (i + 1) c₁ - 1 < T.1 (i + 1) c₂ - 1
         omega
       col_strict' := fun {i₁ i₂ c} hlt hi₂ ↦ by
         have hi₁ : (i₁, c) ∈ E := E.up_left_mem hlt.le le_rfl hi₂
         change (S.orderIsoOfFin hScardE).symm _ < (S.orderIsoOfFin hScardE).symm _
         rw [OrderIso.lt_iff_lt, Subtype.mk_lt_mk]
         have hi₂D : (i₂ + 1, c) ∈ D := (mem_insertRow_iff_of_rowLen_le hrow _).mpr
           (Or.inr ⟨Nat.succ_pos _, hi₂⟩)
         have hi₁D : (i₁ + 1, c) ∈ D := (mem_insertRow_iff_of_rowLen_le hrow _).mpr
           (Or.inr ⟨Nat.succ_pos _, hi₁⟩)
         have hlt' : T.1 (i₁ + 1) c < T.1 (i₂ + 1) c := T.1.col_strict (Nat.succ_lt_succ hlt) hi₂D
         have hpos : 0 < T.1 (i₁ + 1) c := Nat.pos_of_ne_zero fun h0 ↦ by
           have := (hzero_iff T.1 T.2 _ _ hi₁D).mp h0; omega
         refine Fin.mk_lt_mk.mpr ?_
         change T.1 (i₁ + 1) c - 1 < T.1 (i₂ + 1) c - 1
         omega })
  -- Inverse map: `(S, U)` ↦ SSYT `T`.
  let ofPair : {S : Finset (Fin j) // S.card = r} × TauCeti.StandardYoungTableau E →
      {T : SemistandardYoungTableau D // ⇑T.content = w} := fun ⟨S, U⟩ ↦
    have hcardS : S.1.card = E.card := S.2.trans hcardE.symm
    have hcardC : S.1ᶜ.card = j - r := by
      rw [Finset.card_compl, Fintype.card_fin, S.2]
    let f : ℕ → ℕ → ℕ := fun i c ↦
      match i with
      | 0 =>
        if h1 : c < n - j then 0
        else if hc : c < n - r then (S.1ᶜ.orderEmbOfFin hcardC ⟨c - (n - j), by omega⟩).1 + 1
        else 0
      | i' + 1 =>
        if hmem : (i', c) ∈ E then (S.1.orderEmbOfFin hcardS (U ⟨(i', c), hmem⟩)).1 + 1
        else 0
    let T : SemistandardYoungTableau D :=
      { entry := f
        row_weak' := fun {i c₁ c₂} hlt hc₂ ↦ by
          rcases i with _ | i'
          · have hc₂lt : c₂ < n - r := by
              rcases (mem_insertRow_iff_of_rowLen_le hrow _).mp hc₂ with ⟨_, h⟩ | ⟨h, _⟩
              · exact h
              · omega
            dsimp only [f]
            by_cases h1 : c₁ < n - j
            · rw [dite_eq_left h1]; exact Nat.zero_le _
            · rw [dite_eq_right h1, dite_eq_left (by omega : c₁ < n - r),
                dite_eq_right (by omega : ¬ c₂ < n - j), dite_eq_left hc₂lt]
              have hmono := (S.1ᶜ.orderEmbOfFin hcardC).strictMono
                (a := ⟨c₁ - (n - j), by omega⟩) (b := ⟨c₂ - (n - j), by omega⟩)
                (Fin.mk_lt_mk.mpr (by omega))
              exact Nat.succ_le_succ (Fin.mk_lt_mk.mp hmono).le
          · have hc₂E : (i', c₂) ∈ E := by
              rcases (mem_insertRow_iff_of_rowLen_le hrow _).mp hc₂ with ⟨h, _⟩ | ⟨_, h⟩
              · omega
              · exact h
            have hc₁E : (i', c₁) ∈ E := E.up_left_mem le_rfl hlt.le hc₂E
            dsimp only [f]
            rw [dite_eq_left hc₁E, dite_eq_left hc₂E]
            have hmono := (S.1.orderEmbOfFin hcardS).strictMono (U.row_strict hlt hc₂E)
            exact Nat.succ_le_succ (Fin.mk_lt_mk.mp hmono).le
        col_strict' := fun {i₁ i₂ c} hlt hi₂ ↦ by
          rcases i₂ with _ | i₂'
          · omega
          · have hi₂E : (i₂', c) ∈ E := by
              rcases (mem_insertRow_iff_of_rowLen_le hrow _).mp hi₂ with ⟨h, _⟩ | ⟨_, h⟩
              · omega
              · exact h
            rcases i₁ with _ | i₁'
            · dsimp only [f]
              rw [dite_eq_left (hmemE_col hi₂E), dite_eq_left hi₂E]
              exact Nat.succ_pos _
            · have hi₁E : (i₁', c) ∈ E :=
                E.up_left_mem (Nat.succ_lt_succ_iff.mp hlt).le le_rfl hi₂E
              dsimp only [f]
              rw [dite_eq_left hi₁E, dite_eq_left hi₂E]
              have hmono := (S.1.orderEmbOfFin hcardS).strictMono
                (U.col_strict (Nat.succ_lt_succ_iff.mp hlt) hi₂E)
              exact Nat.succ_lt_succ (Fin.mk_lt_mk.mp hmono)
        zeros' := fun {i c} hnot ↦ by
          rcases i with _ | i'
          · have hge : ¬ c < n - r := fun h ↦
              hnot ((mem_insertRow_iff_of_rowLen_le hrow _).mpr (Or.inl ⟨rfl, h⟩))
            dsimp only [f]
            by_cases h1 : c < n - j
            · rw [dite_eq_left h1]
            · rw [dite_eq_right h1, dite_eq_right hge]
          · have hnotE : (i', c) ∉ E := fun h ↦
              hnot ((mem_insertRow_iff_of_rowLen_le hrow _).mpr (Or.inr ⟨Nat.succ_pos _, h⟩))
            dsimp only [f]
            rw [dite_eq_right hnotE] }
    ⟨T, by
      funext k
      rw [SemistandardYoungTableau.content_apply]
      rcases k with _ | m
      · simp only [w, ↓reduceIte]
        have hfilt : (D.cells.filter fun p ↦ T p.1 p.2 = 0) =
            (Finset.range (n - j)).image fun c ↦ (0, c) := by
          ext ⟨i, c⟩
          simp only [Finset.mem_filter, YoungDiagram.mem_cells, D,
            mem_insertRow_iff_of_rowLen_le hrow, Finset.mem_image, Finset.mem_range,
            Prod.mk.injEq]
          rcases i with _ | i'
          · constructor
            · rintro ⟨⟨_, hc⟩ | ⟨h, _⟩, hT0⟩
              · by_cases hlt : c < n - j
                · exact ⟨c, hlt, rfl, rfl⟩
                · exfalso
                  change f 0 c = 0 at hT0
                  dsimp only [f] at hT0
                  rw [dite_eq_right hlt, dite_eq_left hc] at hT0
                  exact Nat.succ_ne_zero _ hT0
              · omega
            · rintro ⟨c', hc', _, rfl⟩
              refine ⟨Or.inl ⟨rfl, by omega⟩, ?_⟩
              change f 0 c' = 0; simp [f, hc']
          · constructor
            · rintro ⟨⟨h, _⟩ | ⟨_, hcE⟩, hT0⟩
              · omega
              · exfalso
                rw [Nat.add_sub_cancel] at hcE
                change f (i' + 1) c = 0 at hT0
                dsimp only [f] at hT0
                rw [dite_eq_left hcE] at hT0
                exact Nat.succ_ne_zero _ hT0
            · rintro ⟨_, _, h, _⟩; omega
        rw [hfilt, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2),
          Finset.card_range]
      · by_cases hm : m < j
        · simp only [w, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, hm]
          let a : Fin j := ⟨m, hm⟩
          by_cases ha : a ∈ S.1
          · let c₀ : E.cells := U.toTableau.symm ((S.1.orderIsoOfFin hcardS).symm ⟨a, ha⟩)
            have hfilt :
                (D.cells.filter fun p ↦ T p.1 p.2 = m + 1) = {(c₀.1.1 + 1, c₀.1.2)} := by
              ext ⟨i, c⟩
              simp only [Finset.mem_filter, YoungDiagram.mem_cells, D,
                mem_insertRow_iff_of_rowLen_le hrow, Finset.mem_singleton, Prod.mk.injEq]
              rcases i with _ | i'
              · constructor
                · rintro ⟨⟨_, hc⟩ | ⟨h, _⟩, hTm⟩
                  · exfalso
                    change f 0 c = m + 1 at hTm
                    dsimp only [f] at hTm
                    by_cases hlt : c < n - j
                    · rw [dite_eq_left hlt] at hTm; omega
                    · rw [dite_eq_right hlt, dite_eq_left hc] at hTm
                      have heq : S.1ᶜ.orderEmbOfFin hcardC ⟨c - (n - j), by omega⟩ = a :=
                        Fin.ext (Nat.succ.inj hTm)
                      have hmemC : a ∈ S.1ᶜ := heq ▸ Finset.orderEmbOfFin_mem _ _ _
                      exact Finset.mem_compl.mp hmemC ha
                  · omega
                · rintro ⟨h, _⟩; omega
              · constructor
                · rintro ⟨⟨h, _⟩ | ⟨_, hcE⟩, hTm⟩
                  · omega
                  · rw [Nat.add_sub_cancel] at hcE
                    change f (i' + 1) c = m + 1 at hTm
                    dsimp only [f] at hTm
                    rw [dite_eq_left hcE] at hTm
                    have hval : S.1.orderIsoOfFin hcardS (U ⟨(i', c), hcE⟩) = ⟨a, ha⟩ :=
                      Subtype.ext (Fin.ext (Nat.succ.inj hTm))
                    have hc_eq : (⟨(i', c), hcE⟩ : E.cells) = c₀ := by
                      dsimp only [c₀]
                      rw [← U.toTableau.symm_apply_apply ⟨(i', c), hcE⟩]
                      congr 1
                      exact ((S.1.orderIsoOfFin hcardS).symm_apply_eq.mpr hval.symm).symm
                    have hp := congrArg Subtype.val hc_eq
                    exact ⟨congrArg (· + 1) (Prod.mk.inj hp).1, (Prod.mk.inj hp).2⟩
                · rintro ⟨hi, hc⟩
                  have hi' : i' = c₀.1.1 := Nat.succ.inj hi
                  subst hi' hc
                  refine ⟨Or.inr ⟨Nat.succ_pos _, (YoungDiagram.mem_cells _).mp c₀.2⟩, ?_⟩
                  change f (c₀.1.1 + 1) c₀.1.2 = m + 1
                  dsimp only [f]
                  rw [dite_eq_left ((YoungDiagram.mem_cells _).mp c₀.2)]
                  have hU : U c₀ = (S.1.orderIsoOfFin hcardS).symm ⟨a, ha⟩ :=
                    U.toTableau.apply_symm_apply _
                  rw [show U ⟨(c₀.1.1, c₀.1.2), (YoungDiagram.mem_cells _).mp c₀.2⟩ = U c₀ from rfl,
                    hU, ← Finset.coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply]
            rw [hfilt, Finset.card_singleton]
          · have haC : a ∈ S.1ᶜ := Finset.mem_compl.mpr ha
            let t₀ : Fin (j - r) := (S.1ᶜ.orderIsoOfFin hcardC).symm ⟨a, haC⟩
            have hfilt : (D.cells.filter fun p ↦ T p.1 p.2 = m + 1) = {(0, n - j + t₀.1)} := by
              ext ⟨i, c⟩
              simp only [Finset.mem_filter, YoungDiagram.mem_cells, D,
                mem_insertRow_iff_of_rowLen_le hrow, Finset.mem_singleton, Prod.mk.injEq]
              rcases i with _ | i'
              · constructor
                · rintro ⟨⟨_, hc⟩ | ⟨h, _⟩, hTm⟩
                  · change f 0 c = m + 1 at hTm
                    dsimp only [f] at hTm
                    by_cases hlt : c < n - j
                    · rw [dite_eq_left hlt] at hTm; omega
                    · rw [dite_eq_right hlt, dite_eq_left hc] at hTm
                      have hval :
                          S.1ᶜ.orderIsoOfFin hcardC ⟨c - (n - j), by omega⟩ = ⟨a, haC⟩ :=
                        Subtype.ext (Fin.ext (Nat.succ.inj hTm))
                      have ht : t₀ = ⟨c - (n - j), by omega⟩ :=
                        (S.1ᶜ.orderIsoOfFin hcardC).symm_apply_eq.mpr hval.symm
                      have htv := congrArg Fin.val ht
                      exact ⟨rfl, by dsimp only at htv; omega⟩
                  · omega
                · rintro ⟨_, rfl⟩
                  refine ⟨Or.inl ⟨rfl, by omega⟩, ?_⟩
                  change f 0 (n - j + t₀.1) = m + 1
                  dsimp only [f]
                  rw [dite_eq_right (by omega : ¬ n - j + t₀.1 < n - j),
                    dite_eq_left (by omega : n - j + t₀.1 < n - r)]
                  have hsub : (⟨n - j + t₀.1 - (n - j), by omega⟩ : Fin (j - r)) = t₀ :=
                    Fin.ext (by simp)
                  rw [hsub, ← Finset.coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply]
              · constructor
                · rintro ⟨⟨h, _⟩ | ⟨_, hcE⟩, hTm⟩
                  · omega
                  · exfalso
                    rw [Nat.add_sub_cancel] at hcE
                    change f (i' + 1) c = m + 1 at hTm
                    dsimp only [f] at hTm
                    rw [dite_eq_left hcE] at hTm
                    have heq : S.1.orderEmbOfFin hcardS (U ⟨(i', c), hcE⟩) = a :=
                      Fin.ext (Nat.succ.inj hTm)
                    exact ha (heq ▸ Finset.orderEmbOfFin_mem _ _ _)
                · rintro ⟨h, _⟩; omega
            rw [hfilt, Finset.card_singleton]
        · simp only [w, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, hm]
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro ⟨i, c⟩ _ hTm
          rcases i with _ | i'
          · change f 0 c = m + 1 at hTm; dsimp only [f] at hTm
            split_ifs at hTm; omega
          · change f (i' + 1) c = m + 1 at hTm; dsimp only [f] at hTm
            split_ifs at hTm; omega⟩
  -- Build the equivalence `toPair` / `ofPair`.
  let e : {T : SemistandardYoungTableau D // ⇑T.content = w} ≃
      {S : Finset (Fin j) // S.card = r} × TauCeti.StandardYoungTableau E :=
    { toFun := toPair
      invFun := ofPair
      left_inv := fun T ↦ by
        refine Subtype.ext (SemistandardYoungTableau.ext fun i c ↦ ?_)
        by_cases hmem : (i, c) ∈ D
        · let S : Finset (Fin j) := Finset.univ.image (lowVal T)
          have hScardE : S.card = E.card := by
            rw [Finset.card_image_of_injective _ (hlow_inj T), Finset.card_univ, Fintype.card_coe]
          have hcardC : Sᶜ.card = j - r := by
            rw [Finset.card_compl, Fintype.card_fin, hScardE, hcardE]
          rcases i with _ | i'
          · have hc_lt : c < n - r := by
              rcases (mem_insertRow_iff_of_rowLen_le hrow _).mp hmem with ⟨_, h⟩ | ⟨h, _⟩
              · exact h
              · omega
            by_cases hlt : c < n - j
            · have hT0 : T.1 0 c = 0 := (hzero_iff T.1 T.2 0 c hmem).mpr ⟨rfl, hlt⟩
              rw [hT0]
              change (if h1 : c < n - j then 0 else _) = 0
              rw [dite_eq_left hlt]
            · -- Row 0 tail entries are uniquely ordered in `Sᶜ`.
              let g : Fin (j - r) → Fin j := fun t ↦
                ⟨T.1 0 (n - j + t.1) - 1, by
                  have htD : (0, n - j + t.1) ∈ D :=
                    (mem_insertRow_iff_of_rowLen_le hrow _).mpr (Or.inl ⟨rfl, by omega⟩)
                  have hpos : 0 < T.1 0 (n - j + t.1) := Nat.pos_of_ne_zero fun h0 ↦ by
                    have := (hzero_iff T.1 T.2 _ _ htD).mp h0; omega
                  have hle := hbound T.1 T.2 _ _ htD
                  omega⟩
              have hg_mem : ∀ t, g t ∈ Sᶜ := fun t ↦ by
                rw [Finset.mem_compl]
                intro hmemS
                rcases Finset.mem_image.mp hmemS with ⟨d, _, hd⟩
                have htD : (0, n - j + t.1) ∈ D :=
                  (mem_insertRow_iff_of_rowLen_le hrow _).mpr (Or.inl ⟨rfl, by omega⟩)
                have hdD : (d.1.1 + 1, d.1.2) ∈ D := (mem_insertRow_iff_of_rowLen_le hrow _).mpr
                  (Or.inr ⟨Nat.succ_pos _, (YoungDiagram.mem_cells _).mp d.2⟩)
                have hpos1 : 0 < T.1 (d.1.1 + 1) d.1.2 := Nat.pos_of_ne_zero fun h0 ↦ by
                  have := (hzero_iff T.1 T.2 _ _ hdD).mp h0; omega
                have hpos2 : 0 < T.1 0 (n - j + t.1) := Nat.pos_of_ne_zero fun h0 ↦ by
                  have := (hzero_iff T.1 T.2 _ _ htD).mp h0; omega
                have hv := congrArg Fin.val hd
                dsimp only [lowVal, g] at hv
                have hp := hinj_pos T.1 T.2 _ _ _ _ hdD htD hpos1 (by omega)
                exact Nat.succ_ne_zero _ hp.1
              have hg_mono : StrictMono g := fun t₁ t₂ hlt' ↦ by
                have ht₁D : (0, n - j + t₁.1) ∈ D :=
                  (mem_insertRow_iff_of_rowLen_le hrow _).mpr (Or.inl ⟨rfl, by omega⟩)
                have ht₂D : (0, n - j + t₂.1) ∈ D :=
                  (mem_insertRow_iff_of_rowLen_le hrow _).mpr (Or.inl ⟨rfl, by omega⟩)
                have hpos₁ : 0 < T.1 0 (n - j + t₁.1) := Nat.pos_of_ne_zero fun h0 ↦ by
                  have := (hzero_iff T.1 T.2 _ _ ht₁D).mp h0; omega
                have hle := T.1.row_weak (by omega : n - j + t₁.1 < n - j + t₂.1) ht₂D
                have hne : T.1 0 (n - j + t₁.1) ≠ T.1 0 (n - j + t₂.1) := fun heq ↦ by
                  have := hinj_pos T.1 T.2 _ _ _ _ ht₁D ht₂D hpos₁ heq; omega
                exact Fin.mk_lt_mk.mpr (by omega)
              have hg_eq : g = Sᶜ.orderEmbOfFin hcardC :=
                Finset.orderEmbOfFin_unique hcardC hg_mem hg_mono
              have hval := congrArg
                (fun fn : Fin (j - r) → Fin j ↦ (fn ⟨c - (n - j), by omega⟩).1) hg_eq
              dsimp only [g] at hval
              have hpos : 0 < T.1 0 c := Nat.pos_of_ne_zero fun h0 ↦
                hlt ((hzero_iff T.1 T.2 0 c hmem).mp h0).2
              have hc_add : n - j + (c - (n - j)) = c := by omega
              rw [hc_add] at hval
              change (if h1 : c < n - j then 0
                else if hc : c < n - r then
                  (Sᶜ.orderEmbOfFin hcardC ⟨c - (n - j), by omega⟩).1 + 1
                else 0) = T.1 0 c
              rw [dite_eq_right hlt, dite_eq_left hc_lt, ← hval]
              omega
          · have hcE : (i', c) ∈ E := by
              rcases (mem_insertRow_iff_of_rowLen_le hrow _).mp hmem with ⟨h, _⟩ | ⟨_, h⟩
              · omega
              · exact h
            have hpos : 0 < T.1 (i' + 1) c := Nat.pos_of_ne_zero fun h0 ↦ by
              have := (hzero_iff T.1 T.2 _ _ hmem).mp h0; omega
            change (if h : (i', c) ∈ E then
                (S.orderEmbOfFin hScardE
                  ((S.orderIsoOfFin hScardE).symm ⟨lowVal T ⟨(i', c), hcE⟩, _⟩)).1 + 1
              else 0) = T.1 (i' + 1) c
            rw [dite_eq_left hcE, ← Finset.coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply]
            dsimp only [lowVal]
            omega
        · rw [(ofPair (toPair T)).1.zeros hmem, T.1.zeros hmem]
      right_inv := fun ⟨S, U⟩ ↦ by
        have hcardS : S.1.card = E.card := S.2.trans hcardE.symm
        have hlow_eq : ∀ c : E.cells,
            lowVal (ofPair (S, U)) c = S.1.orderEmbOfFin hcardS (U c) := fun ⟨⟨i', c'⟩, hc⟩ ↦ by
          apply Fin.ext
          have hcE : (i', c') ∈ E := (YoungDiagram.mem_cells _).mp hc
          change (if hmem : (i', c') ∈ E then
              (S.1.orderEmbOfFin hcardS (U ⟨(i', c'), hmem⟩)).1 + 1 else 0) - 1 = _
          rw [dite_eq_left hcE]
          exact Nat.add_sub_cancel _ 1
        have hS_eq : (toPair (ofPair (S, U))).1 = S := by
          apply Subtype.ext
          change Finset.univ.image (lowVal (ofPair (S, U))) = S.1
          rw [show lowVal (ofPair (S, U)) = fun c ↦ S.1.orderEmbOfFin hcardS (U c) from
            funext hlow_eq]
          conv_rhs => rw [← Finset.image_orderEmbOfFin_univ S.1 hcardS]
          ext a
          simp only [Finset.mem_image, Finset.mem_univ, true_and]
          exact ⟨fun ⟨c, hc⟩ ↦ ⟨U c, hc⟩, fun ⟨k, hk⟩ ↦
            ⟨U.toTableau.symm k, by
              rw [← U.toTableau_apply, U.toTableau.apply_symm_apply]; exact hk⟩⟩
        refine Prod.ext hS_eq ?_
        apply TauCeti.StandardYoungTableau.ext
        intro c
        apply Fin.ext
        let S' := Finset.univ.image (lowVal (ofPair (S, U)))
        have hSval : S' = S.1 := congrArg Subtype.val hS_eq
        have hS'card : S'.card = E.card := by rw [hSval]; exact hcardS
        have h1 : S'.orderEmbOfFin hS'card ((toPair (ofPair (S, U))).2 c) =
            S.1.orderEmbOfFin hcardS (U c) := by
          rw [← hlow_eq c, ← Finset.coe_orderIsoOfFin_apply]
          exact congrArg Subtype.val ((S'.orderIsoOfFin hS'card).apply_symm_apply
            ⟨lowVal (ofPair (S, U)) c, Finset.mem_image.mpr ⟨c, Finset.mem_univ c, rfl⟩⟩)
        have h2 : S.1.orderEmbOfFin hcardS ((toPair (ofPair (S, U))).2 c) =
            S.1.orderEmbOfFin hcardS (U c) :=
          (orderEmbOfFin_congr hS'card hcardS hSval _).symm.trans h1
        exact (Finset.orderEmbOfFin_eq_orderEmbOfFin_iff (s := S.1)).mp h2 }
  rw [TauCeti.diagramKostkaNumber_def, Nat.card_congr e, Nat.card_prod,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, TauCeti.standardCount_def]
  congr 1
  let eSub : {S : Finset (Fin j) // S.card = r} ≃
      ↥(Finset.powersetCard r (Finset.univ : Finset (Fin j))) :=
    Equiv.subtypeEquivRight fun S ↦ by simp [Finset.mem_powersetCard]
  rw [Fintype.card_congr eSub, Fintype.card_coe, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin]

/-- Exact hook Kostka number formula: for $2j \le n$, $r \le j$, and $\nu \vdash r$,
$K_{(n - r, \nu), (n - j, 1^j)} = \binom{j}{r}\,f^\nu$. -/
theorem kostkaNumber_attachFirstRow_hookPartition {n j r : ℕ} (hj : 2 * j ≤ n) (hr : r ≤ j)
    (ν : r.Partition) :
    TauCeti.kostkaNumber (attachFirstRow n ν (by omega)) (Nat.Partition.hookPartition n j) =
      j.choose r * TauCeti.standardCount (YoungDiagram.ofPartition ν) := by
  rw [TauCeti.kostkaNumber_def, ofPartition_attachFirstRow,
    show (YoungDiagram.ofPartition (Nat.Partition.hookPartition n j)).rowLen =
        fun k ↦ if k = 0 then n - j else if k - 1 < j then 1 else 0 from
      funext (rowLen_ofPartition_hookPartition hj)]
  have hrow : (YoungDiagram.ofPartition ν).rowLen 0 ≤ n - r := by
    have hle : (YoungDiagram.ofPartition ν).rowLen 0 ≤ (YoungDiagram.ofPartition ν).card := by
      rw [(YoungDiagram.ofPartition ν).rowLen_eq_card (i := 0)]
      exact Finset.card_le_card fun c hc ↦
        (YoungDiagram.mem_cells c).mpr ((YoungDiagram.ofPartition ν).mem_row_iff.mp hc).1
    rw [YoungDiagram.card_ofPartition] at hle
    omega
  exact diagramKostkaNumber_insertRow_hook hj hr (YoungDiagram.ofPartition ν)
    (YoungDiagram.card_ofPartition ν) hrow

private lemma binomial_inversion {A B : ℕ → ℝ} {j : ℕ}
    (h : ∀ m ≤ j, B m = ∑ r ∈ Finset.range (m + 1), (m.choose r : ℝ) * A r) :
    A j = ∑ m ∈ Finset.range (j + 1), (-1 : ℝ) ^ (j - m) * (j.choose m : ℝ) * B m := by
  have hrhs : ∑ m ∈ Finset.range (j + 1), (-1 : ℝ) ^ (j - m) * (j.choose m : ℝ) * B m =
      ∑ m ∈ Finset.range (j + 1), ∑ r ∈ Finset.range (j + 1),
        if r ≤ m then
          (-1 : ℝ) ^ (j - m) * (j.choose m : ℝ) * (m.choose r : ℝ) * A r
        else 0 := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hmj : m ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    rw [h m hmj, Finset.mul_sum]
    symm
    rw [← Finset.sum_filter,
      show (Finset.range (j + 1)).filter (fun r ↦ r ≤ m) = Finset.range (m + 1) by
        ext r; simp only [Finset.mem_filter, Finset.mem_range]; omega]
    exact Finset.sum_congr rfl fun r _ ↦ by ring
  rw [hrhs, Finset.sum_comm]
  rw [Finset.sum_eq_single j]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro m hm hne
      have hmj : m ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      rw [ite_eq_right (by omega : ¬ j ≤ m)]
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self j)) hnot
  · intro r hr hne
    have hrlt : r < j := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)) hne
    rw [← Finset.sum_filter]
    have hfilt : (Finset.range (j + 1)).filter (fun m ↦ r ≤ m) = Finset.Icc r j := by
      ext m; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega
    rw [hfilt]
    have hinner : ∑ m ∈ Finset.Icc r j,
        (-1 : ℝ) ^ (j - m) * (j.choose m : ℝ) * (m.choose r : ℝ) * A r =
        (j.choose r : ℝ) * A r *
          ∑ t ∈ Finset.range (j - r + 1), (-1 : ℝ) ^ ((j - r) - t) * ((j - r).choose t : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun m _ ↦ m - r)
        (fun m hm ↦ Finset.mem_range.mpr (by
          have := Finset.mem_Icc.mp hm; omega))
        (fun m₁ h₁ m₂ h₂ heq ↦ by
          have := Finset.mem_Icc.mp h₁; have := Finset.mem_Icc.mp h₂; omega)
        (fun t ht ↦ ⟨t + r, Finset.mem_Icc.mpr (by
          have := Finset.mem_range.mp ht; omega), by omega⟩)
        (fun m hm ↦ ?_)
      have hrm : r ≤ m := (Finset.mem_Icc.mp hm).1
      have hch : (j.choose m : ℝ) * (m.choose r : ℝ) =
          (j.choose r : ℝ) * ((j - r).choose (m - r) : ℝ) := by
        exact_mod_cast Nat.choose_mul hrm
      rw [show j - r - (m - r) = j - m by omega]
      linear_combination (-1 : ℝ) ^ (j - m) * A r * hch
    rw [hinner]
    have hbin := add_pow (1 : ℝ) (-1 : ℝ) (j - r)
    rw [add_neg_cancel, zero_pow (by omega : j - r ≠ 0)] at hbin
    have hsum0 : ∑ t ∈ Finset.range (j - r + 1),
        (-1 : ℝ) ^ (j - r - t) * ((j - r).choose t : ℝ) = 0 := by
      rw [hbin]
      refine Finset.sum_congr rfl fun t _ ↦ by rw [one_pow, one_mul]
    rw [hsum0, mul_zero]
  · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self j)) hnot

/-- Exact Charlier character-sum identity on the large-first-row layer $(n - j, \mu)$:
for $2j \le n$ and every $\sigma \in \mathfrak{S}_n$,
$$\sum_{\mu \vdash j} d_\mu\,\chi^{(n - j, \mu)}(\sigma) = (-1)^j C_j(\mathrm{fix}(\sigma); 1).$$ -/
theorem sum_finrank_mul_spechtChar_attachFirstRow {n j : ℕ} (hj : 2 * j ≤ n)
    (σ : Equiv.Perm (Fin n)) :
    ∑ μ : j.Partition,
        (Module.finrank ℂ (TauCeti.spechtModuleℂ μ) : ℝ) *
          (TauCeti.spechtChar (attachFirstRow n μ hj) σ : ℝ) =
      (-1 : ℝ) ^ j * (Polynomial.charlierPoly ℝ 1 j).eval
        ((Finset.univ.filter fun i : Fin n ↦ σ i = i).card : ℝ) := by
  let A : ℕ → ℝ := fun r ↦
    if hr : 2 * r ≤ n then
      ∑ μ : r.Partition,
        (Module.finrank ℂ (TauCeti.spechtModuleℂ μ) : ℝ) *
          (TauCeti.spechtChar (attachFirstRow n μ hr) σ : ℝ)
    else 0
  let B : ℕ → ℝ := fun m ↦
    ((Finset.univ.filter fun i : Fin n ↦ σ i = i).card.descFactorial m : ℝ)
  have hrel : ∀ m ≤ j, B m = ∑ r ∈ Finset.range (m + 1), (m.choose r : ℝ) * A r := by
    intro m hmj
    have hm : 2 * m ≤ n := by omega
    have hyr := congrArg (Rat.cast (K := ℝ))
      (TauCeti.char_permutationModule_eq_sum_kostkaNumber_mul_spechtChar
        (Nat.Partition.hookPartition n m) σ)
    rw [char_permutationModule_hookPartition hm σ] at hyr
    push_cast at hyr
    change B m = ∑ lam : n.Partition,
      (TauCeti.kostkaNumber lam (Nat.Partition.hookPartition n m) : ℝ) *
        (TauCeti.spechtChar lam σ : ℝ) at hyr
    rw [hyr]
    have hsub : ∑ lam : n.Partition,
          (TauCeti.kostkaNumber lam (Nat.Partition.hookPartition n m) : ℝ) *
            (TauCeti.spechtChar lam σ : ℝ) =
        ∑ lam ∈ largeFirstRow n m,
          (TauCeti.kostkaNumber lam (Nat.Partition.hookPartition n m) : ℝ) *
            (TauCeti.spechtChar lam σ : ℝ) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun lam _ hnot ↦ ?_
      have hlt : (YoungDiagram.ofPartition lam).rowLen 0 < n - m := by
        rw [mem_largeFirstRow_iff] at hnot; omega
      rw [kostkaNumber_hookPartition_eq_zero_of_rowLen_lt hm hlt, Nat.cast_zero, zero_mul]
    rw [hsub]
    let Ssig : Finset (Σ r : ℕ, r.Partition) :=
      (Finset.range (m + 1)).sigma fun r ↦ (Finset.univ : Finset r.Partition)
    have hbij : ∑ x ∈ Ssig,
          (m.choose x.1 : ℝ) *
            ((Module.finrank ℂ (TauCeti.spechtModuleℂ x.2) : ℝ) *
              (if hr : 2 * x.1 ≤ n then (TauCeti.spechtChar (attachFirstRow n x.2 hr) σ : ℝ)
                else 0)) =
        ∑ lam ∈ largeFirstRow n m,
          (TauCeti.kostkaNumber lam (Nat.Partition.hookPartition n m) : ℝ) *
            (TauCeti.spechtChar lam σ : ℝ) := by
      refine Finset.sum_bij
        (fun x hx ↦ attachFirstRow n x.2 (by
          have := Finset.mem_range.mp (Finset.mem_sigma.mp hx).1; omega))
        (fun x hx ↦ (mem_largeFirstRow_iff_exists_attachFirstRow hm).mpr
          ⟨x.1, Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_sigma.mp hx).1), x.2, rfl⟩)
        (fun x₁ hx₁ x₂ hx₂ heq ↦ by
          obtain ⟨h1, h2⟩ := attachFirstRow_injective _ _ heq
          rcases x₁ with ⟨r₁, μ₁⟩
          rcases x₂ with ⟨r₂, μ₂⟩
          dsimp only at h1 h2
          subst h1
          exact Sigma.ext rfl (heq_of_eq h2))
        (fun lam hlam ↦ by
          obtain ⟨r, hr, μ, rfl⟩ := (mem_largeFirstRow_iff_exists_attachFirstRow hm).mp hlam
          exact ⟨⟨r, μ⟩, Finset.mem_sigma.mpr
            ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hr), Finset.mem_univ _⟩, rfl⟩)
        (fun x hx ↦ by
          have hxr : x.1 ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_sigma.mp hx).1)
          have hx2 : 2 * x.1 ≤ n := by omega
          rw [dite_eq_left hx2, kostkaNumber_attachFirstRow_hookPartition hm hxr x.2,
            TauCeti.finrank_spechtModuleℂ, TauCeti.finrank_spechtModule, Nat.cast_mul, mul_assoc])
    rw [← hbij, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hr2 : 2 * r ≤ n := by have := Finset.mem_range.mp hr; omega
    simp only [A, dite_eq_left hr2, Finset.mul_sum]
  have hinv := binomial_inversion hrel
  rw [eval_charlierPoly_one_eq_sum j (Finset.univ.filter fun i : Fin n ↦ σ i = i).card]
  simpa only [A, B, dite_eq_left hj] using hinv

end Papers.arxiv_2112_04655
