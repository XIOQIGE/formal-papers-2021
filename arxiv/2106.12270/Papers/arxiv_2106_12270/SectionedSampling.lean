module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hans-Peter Lehmann, Lorenz
   Hübschle-Schneider, Peter Sanders, "Weighted Random Sampling on GPUs", arXiv:2106.12270,
   https://arxiv.org/abs/2106.12270. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.IID
public import Mathlib.Probability.Distributions.Binomial
public import Papers.arxiv_2106_12270.AliasTable

import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Basic.ENNReal.BigOperators
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sectioned Batched Alias-Table Sampling (Section 5)

This module formalizes the batched sectioned alias-table sampling framework (Cached Sectioned
Sampling, Cached Limited Sectioned Sampling, and Shared Memory Sectioned Sampling via Algorithm R
binomial splitting) from Section 5 of Lehmann, Hübschle-Schneider, and Sanders,
*Weighted Random Sampling on GPUs* (`arXiv:2106.12270`, `main.tex:218–229`).

To improve cache locality when drawing `M` i.i.d. weighted samples from an `N`-row alias table,
the table rows are recursively partitioned into disjoint sections (`SectionTree`), with the sample
count `m` at each binary split divided between left and right sub-sections using a binomial draw
`k ~ Binomial(m, |S_L| / (|S_L| + |S_R|))` before drawing `k` and `m - k` samples within each
sub-section. Because each row of an alias table is selected uniformly, we prove that this recursive
binomial splitting reproduces the exact multiset distribution (`iidBag`) of `M` i.i.d. draws from
`weightedPMF w`.

## Main definitions

- `Papers.arxiv_2106_12270.binomialPMF`: binomial `PMF` on `Fin (n + 1)`, linked to Mathlib's
  `ProbabilityTheory.binomial` (`binomialPMF_eq_binomial_singleton`).
- `Papers.arxiv_2106_12270.iidBag`: multiset (order-invariant batch) law of `M` independent draws
  from `Cslib.Probability.PMF.iid`.
- `Papers.arxiv_2106_12270.mixPMF` and `Papers.arxiv_2106_12270.binomialSplitBag`: two-way
  mixture and binomial-split batch sampler.
- `Papers.arxiv_2106_12270.SectionTree`: recursive binary partition tree of alias-table rows.
- `Papers.arxiv_2106_12270.AliasTable.treeSectionedSample`: recursive Algorithm-R sectioned
  alias-table batch sampler (`main.tex:221–228`).

## Main results

- `Papers.arxiv_2106_12270.binomialPMF_apply` and
  `Papers.arxiv_2106_12270.binomialPMF_eq_binomial_singleton`: closed-form binomial mass and
  agreement with Mathlib's `ProbabilityTheory.binomial`.
- `Papers.arxiv_2106_12270.binomialSplitBag_eq_iidBag_mixPMF`: drawing `M` i.i.d. samples from a
  mixture `p · μ_L + (1 - p) · μ_R` yields the exact same multiset distribution as splitting `M`
  via `Binomial(M, p)` and summing independent batches from `μ_L` and `μ_R`.
- `Papers.arxiv_2106_12270.AliasTable.treeSectionedSample_eq_weighted_iidBag`: for any disjoint
  `SectionTree` covering `Finset.univ` and any valid alias table `T` for `w`, recursive sectioned
  sampling reproduces the exact batch law of `M` i.i.d. draws from `weightedPMF w`.
- `Papers.arxiv_2106_12270.AliasTable.treeSectionedSample_one_apply`: single-sample marginal
  exactness (`P({j}) = w_j / W`).
-/

public section

namespace Papers.arxiv_2106_12270

open scoped ENNReal NNReal

/-! ### Binomial `PMF` and bridge to `ProbabilityTheory.binomial` -/

/-- Binomial distribution `Bin(n, p)` as a `PMF (Fin (n + 1))`, constructed by summing `n`
independent `coinPMF p hp` Bernoulli trials. -/
noncomputable def binomialPMF (p : ℝ≥0) (hp : p ≤ 1) : (n : ℕ) → PMF (Fin (n + 1))
  | 0 => PMF.pure 0
  | n + 1 =>
    (coinPMF p hp).bind fun b ↦
      (binomialPMF p hp n).map fun k ↦ if b then k.succ else k.castSucc

/-- Closed-form point mass of `binomialPMF p hp n` at `k : Fin (n + 1)`. -/
theorem binomialPMF_apply (p : ℝ≥0) (hp : p ≤ 1) (n : ℕ) (k : Fin (n + 1)) :
    binomialPMF p hp n k =
      (p : ℝ≥0∞) ^ k.val * (1 - (p : ℝ≥0∞)) ^ (n - k.val) * (n.choose k.val : ℝ≥0∞) := by
  induction n with
  | zero =>
    fin_cases k
    simp [binomialPMF]
  | succ n ih =>
    rw [binomialPMF, PMF.bind_apply, tsum_bool]
    simp only [coinPMF_apply, ↓reduceIte, Bool.false_eq_true]
    have htrue : ((binomialPMF p hp n).map Fin.succ) k =
        if h : 0 < k.val then binomialPMF p hp n ⟨k.val - 1, by omega⟩ else 0 := by
      rw [PMF.map_apply]
      by_cases h : 0 < k.val
      · simp only [h, ↓reduceDIte]
        rw [tsum_eq_single (⟨k.val - 1, by omega⟩ : Fin (n + 1))]
        · have heq : Fin.succ (⟨k.val - 1, by omega⟩ : Fin (n + 1)) = k := by ext; simp; omega
          rw [heq]; simp
        · intro a ha
          have hne : k ≠ a.succ := by
            intro heq
            have hv := congrArg Fin.val heq
            simp only [Fin.val_succ] at hv
            exact ha (Fin.ext (by dsimp; omega))
          simp [hne]
      · simp only [h, ↓reduceDIte]
        rw [tsum_eq_zero_iff.mpr]
        intro a
        have hne : k ≠ a.succ := by
          intro heq; have := congrArg Fin.val heq; simp at this; omega
        simp [hne]
    have hfalse : ((binomialPMF p hp n).map Fin.castSucc) k =
        if h : k.val ≤ n then binomialPMF p hp n ⟨k.val, by omega⟩ else 0 := by
      rw [PMF.map_apply]
      by_cases h : k.val ≤ n
      · simp only [h, ↓reduceDIte]
        rw [tsum_eq_single (⟨k.val, by omega⟩ : Fin (n + 1))]
        · have heq : Fin.castSucc (⟨k.val, by omega⟩ : Fin (n + 1)) = k := by ext; simp
          rw [heq]; simp
        · intro a ha
          have hne : k ≠ a.castSucc := by
            intro heq; apply ha; ext
            have := congrArg Fin.val heq; simpa using this.symm
          simp [hne]
      · simp only [h, ↓reduceDIte]
        rw [tsum_eq_zero_iff.mpr]
        intro a
        have hne : k ≠ a.castSucc := by
          intro heq; have := congrArg Fin.val heq; simp at this; omega
        simp [hne]
    rw [htrue, hfalse]
    by_cases h0 : k.val = 0
    · have hnot0 : ¬ 0 < k.val := by omega
      have hle : k.val ≤ n := by omega
      rw [dite_eq_right hnot0, dite_eq_left hle, ih]
      simp only [h0, mul_zero, add_zero, Nat.sub_zero, Nat.choose_zero_right, pow_zero, one_mul,
        mul_one, Nat.cast_one]
      rw [pow_succ']
    · by_cases htop : k.val = n + 1
      · have hpos : 0 < k.val := by omega
        have hnotle : ¬ k.val ≤ n := by omega
        rw [dite_eq_left hpos, dite_eq_right hnotle, ih]
        simp only [htop, mul_zero, zero_add, Nat.add_sub_cancel, Nat.sub_self, Nat.choose_self,
          pow_zero, mul_one, Nat.cast_one]
        rw [pow_succ']
      · have hpos : 0 < k.val := by omega
        have hle : k.val ≤ n := by omega
        simp only [hpos, hle, ↓reduceDIte, ih]
        set i := k.val - 1
        have hk_eq : k.val = i + 1 := by omega
        have hsub1 : n - i = n + 1 - (i + 1) := by omega
        have hsub2 : n - (i + 1) + 1 = n - i := by omega
        rw [hk_eq]
        have hchoose : ((n + 1).choose (i + 1) : ℝ≥0∞) =
            (n.choose i : ℝ≥0∞) + (n.choose (i + 1) : ℝ≥0∞) := by
          rw [Nat.choose_succ_succ, Nat.cast_add]
        have hp1 : (p : ℝ≥0∞) * ((p : ℝ≥0∞) ^ i * (1 - (p : ℝ≥0∞)) ^ (n - i) *
            (n.choose i : ℝ≥0∞)) =
            (p : ℝ≥0∞) ^ (i + 1) * (1 - (p : ℝ≥0∞)) ^ (n - i) * (n.choose i : ℝ≥0∞) := by
          rw [pow_succ']; ring
        have hp2 : (1 - (p : ℝ≥0∞)) * ((p : ℝ≥0∞) ^ (i + 1) * (1 - (p : ℝ≥0∞)) ^ (n - (i + 1)) *
            (n.choose (i + 1) : ℝ≥0∞)) =
            (p : ℝ≥0∞) ^ (i + 1) * (1 - (p : ℝ≥0∞)) ^ (n - i) * (n.choose (i + 1) : ℝ≥0∞) := by
          rw [← hsub2, pow_succ']; ring
        rw [hp1, hp2, hsub1, hchoose, mul_add, add_comm]

/-- Exact agreement between `binomialPMF` and Mathlib's `ProbabilityTheory.binomial` measure. -/
theorem binomialPMF_eq_binomial_singleton (p : ℝ≥0) (hp : p ≤ 1) (n : ℕ) (k : Fin (n + 1)) :
    binomialPMF p hp n k =
      ProbabilityTheory.binomial n ⟨(p : ℝ), ⟨p.coe_nonneg, hp⟩⟩ {k.val} := by
  rw [binomialPMF_apply, ProbabilityTheory.binomial_singleton]
  have hp1 : (0 : ℝ) ≤ 1 - (p : ℝ) := sub_nonneg.mpr (by exact_mod_cast hp)
  have hsub : (1 : ℝ≥0∞) - (p : ℝ≥0∞) = ENNReal.ofReal (1 - (p : ℝ)) := by
    rw [ENNReal.ofReal_sub _ p.coe_nonneg, ENNReal.ofReal_one, ENNReal.ofReal_coe_nnreal]
  rw [hsub, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_pow p.coe_nonneg,
    ← ENNReal.ofReal_pow hp1, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (pow_nonneg p.coe_nonneg _),
    ← ENNReal.ofReal_mul (mul_nonneg (pow_nonneg p.coe_nonneg _) (pow_nonneg hp1 _))]
  congr 1
  ring

/-! ### Multiset batch law `iidBag` and mixture–binomial splitting theorem -/

/-- Order-invariant multiset law of `M` independent draws from `μ` via
`Cslib.Probability.PMF.iid`. -/
noncomputable def iidBag {α : Type*} (μ : PMF α) (M : ℕ) : PMF (Multiset α) :=
  (Cslib.Probability.PMF.iid μ M).map fun v ↦ Multiset.ofList (List.ofFn v)

/-- Drawing `0` samples yields the empty multiset with probability `1`. -/
@[simp]
theorem iidBag_zero {α : Type*} (μ : PMF α) : iidBag μ 0 = PMF.pure 0 := by
  unfold iidBag
  simp [Cslib.Probability.PMF.iid]

/-- Inductive law for `iidBag`: drawing `M + 1` i.i.d. samples draws one sample and inserts it
into an independent batch of `M` samples. -/
theorem iidBag_succ {α : Type*} (μ : PMF α) (M : ℕ) :
    iidBag μ (M + 1) = μ.bind fun a ↦ (iidBag μ M).map (a ::ₘ ·) := by
  unfold iidBag
  change ((μ.bind fun a ↦ (Cslib.Probability.PMF.iid μ M).map (Fin.cons a)).map
    fun v ↦ Multiset.ofList (List.ofFn v)) = _
  rw [PMF.map_bind]
  congr 1
  funext a
  rw [PMF.map_comp, PMF.map_comp]
  congr 1
  funext v
  simp only [Function.comp_apply, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ]
  rfl

/-- Every multiset in the support of `iidBag μ M` has cardinality `M`. -/
theorem card_eq_of_mem_support_iidBag {α : Type*} {μ : PMF α} {M : ℕ} {m : Multiset α}
    (hm : m ∈ (iidBag μ M).support) : m.card = M := by
  unfold iidBag at hm
  rw [PMF.mem_support_map_iff] at hm
  obtain ⟨v, _, rfl⟩ := hm
  simp

/-- Two-way mixture `p · μL + (1 - p) · μR` via `coinPMF`. -/
noncomputable def mixPMF {α : Type*} (p : ℝ≥0) (hp : p ≤ 1) (μL μR : PMF α) : PMF α :=
  (coinPMF p hp).bind fun b ↦ if b then μL else μR

/-- Two-way binomial-split batch sampler (`main.tex:222`): draw `k ~ Binomial(M, p)`, draw `k`
samples from `μL` and `M - k` samples from `μR`, and combine the multisets. -/
noncomputable def binomialSplitBag {α : Type*} (p : ℝ≥0) (hp : p ≤ 1)
    (μL μR : PMF α) (M : ℕ) : PMF (Multiset α) :=
  (binomialPMF p hp M).bind fun k ↦
    (iidBag μL k.val).bind fun mL ↦
      (iidBag μR (M - k.val)).map (mL + ·)

/-- Core binomial-splitting exactness theorem (`main.tex:222`): drawing `M` i.i.d. samples from a
convex mixture `p · μL + (1 - p) · μR` produces the exact same multiset distribution as splitting
`M` with a `Binomial(M, p)` deviate and sampling independently from `μL` and `μR`. -/
theorem binomialSplitBag_eq_iidBag_mixPMF {α : Type*} (p : ℝ≥0) (hp : p ≤ 1)
    (μL μR : PMF α) (M : ℕ) :
    binomialSplitBag p hp μL μR M = iidBag (mixPMF p hp μL μR) M := by
  induction M with
  | zero =>
    unfold binomialSplitBag
    rw [binomialPMF, PMF.pure_bind]
    simp [iidBag_zero]
  | succ M ih =>
    rw [iidBag_succ, ← ih]
    unfold binomialSplitBag mixPMF
    rw [binomialPMF, PMF.bind_bind, PMF.bind_bind]
    congr 1
    funext b
    cases b
    · -- `b = false`: sample 1 item from `μR`, keeping left count `k` and incrementing right count
      simp only [Bool.false_eq_true, ↓reduceIte, PMF.bind_map, Function.comp_def, Fin.val_castSucc]
      symm
      calc (μR.bind fun a ↦
              ((binomialPMF p hp M).bind fun k ↦
                (iidBag μL k.val).bind fun mL ↦
                  (iidBag μR (M - k.val)).map (mL + ·)).map (a ::ₘ ·))
          = (binomialPMF p hp M).bind fun k ↦
              μR.bind fun a ↦
                ((iidBag μL k.val).bind fun mL ↦
                  (iidBag μR (M - k.val)).map (mL + ·)).map (a ::ₘ ·) := by
            simp only [PMF.map_bind]
            exact PMF.bind_comm _ _ _
        _ = (binomialPMF p hp M).bind fun k ↦
              (iidBag μL k.val).bind fun mL ↦
                (iidBag μR (M + 1 - k.val)).map (mL + ·) := by
            congr 1; funext k
            have hsub : M + 1 - k.val = (M - k.val) + 1 := by omega
            rw [hsub, iidBag_succ]
            simp only [PMF.map_bind]
            rw [PMF.bind_comm μR (iidBag μL k.val)]
            congr 1; funext mL
            congr 1; funext a
            rw [PMF.map_comp, PMF.map_comp]
            congr 1; funext mR
            simp only [Function.comp_apply, Multiset.add_cons]
    · -- `b = true`: sample 1 item from `μL`, incrementing left count to `k + 1`
      simp only [↓reduceIte, PMF.bind_map, Function.comp_def, Fin.val_succ, Nat.add_sub_add_right]
      symm
      calc (μL.bind fun a ↦
              ((binomialPMF p hp M).bind fun k ↦
                (iidBag μL k.val).bind fun mL ↦
                  (iidBag μR (M - k.val)).map (mL + ·)).map (a ::ₘ ·))
          = (binomialPMF p hp M).bind fun k ↦
              μL.bind fun a ↦
                ((iidBag μL k.val).bind fun mL ↦
                  (iidBag μR (M - k.val)).map (mL + ·)).map (a ::ₘ ·) := by
            simp only [PMF.map_bind]
            exact PMF.bind_comm _ _ _
        _ = (binomialPMF p hp M).bind fun k ↦
              (iidBag μL (k.val + 1)).bind fun mL ↦
                (iidBag μR (M - k.val)).map (mL + ·) := by
            congr 1; funext k
            rw [iidBag_succ, PMF.bind_bind]
            congr 1; funext a
            rw [PMF.map_bind, PMF.bind_map]
            congr 1; funext mL
            rw [PMF.map_comp]
            congr 1; funext mR
            simp only [Function.comp_apply, Multiset.cons_add]

/-! ### Uniform section splitting and recursive `SectionTree` alias sampling (`main.tex:221–228`) -/

/-- Splitting probability `|sL| / (|sL| + |sR|) ∈ [0, 1]` for two nonempty `Finset`s. -/
noncomputable def sectionSplitProb {α : Type*} (sL sR : Finset α) : ℝ≥0 :=
  (sL.card : ℝ≥0) / ((sL.card + sR.card : ℕ) : ℝ≥0)

/-- `sectionSplitProb` never exceeds `1`. -/
theorem sectionSplitProb_le_one {α : Type*} (sL sR : Finset α) :
    sectionSplitProb sL sR ≤ 1 := by
  unfold sectionSplitProb
  by_cases h : (sL.card + sR.card : ℕ) = 0
  · simp [h]
  · have hpos : (0 : ℝ≥0) < ((sL.card + sR.card : ℕ) : ℝ≥0) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero h)
    rw [div_le_one hpos]
    exact_mod_cast Nat.le_add_right sL.card sR.card

/-- Uniform selection on a disjoint union `sL ∪ sR` is the exact convex mixture of uniform
selection on `sL` and `sR` with weight `|sL| / (|sL| + |sR|)` (`main.tex:222`). -/
theorem uniformOfFinset_union_eq_mixPMF {α : Type*} [DecidableEq α]
    {sL sR : Finset α} (hL : sL.Nonempty) (hR : sR.Nonempty) (hdisj : Disjoint sL sR) :
    Cslib.Probability.PMF.uniformOfFinset (sL ∪ sR) (hL.mono Finset.subset_union_left) =
      mixPMF (sectionSplitProb sL sR) (sectionSplitProb_le_one sL sR)
        (Cslib.Probability.PMF.uniformOfFinset sL hL)
        (Cslib.Probability.PMF.uniformOfFinset sR hR) := by
  ext x
  have hcardU : (sL ∪ sR).card = sL.card + sR.card := Finset.card_union_of_disjoint hdisj
  have hLpos : 0 < sL.card := hL.card_pos
  have hRpos : 0 < sR.card := hR.card_pos
  have hUpos : 0 < sL.card + sR.card := by omega
  have hp_coe : (sectionSplitProb sL sR : ℝ≥0∞) =
      (sL.card : ℝ≥0∞) / ((sL.card + sR.card : ℕ) : ℝ≥0∞) := by
    unfold sectionSplitProb
    rw [ENNReal.coe_div (Nat.cast_ne_zero.mpr (by omega)), ENNReal.coe_natCast, ENNReal.coe_natCast]
  have h1sub : (1 : ℝ≥0∞) - (sectionSplitProb sL sR : ℝ≥0∞) =
      (sR.card : ℝ≥0∞) / ((sL.card + sR.card : ℕ) : ℝ≥0∞) := by
    have hnn : (1 : ℝ≥0) - sectionSplitProb sL sR =
        (sR.card : ℝ≥0) / ((sL.card + sR.card : ℕ) : ℝ≥0) := by
      apply NNReal.eq
      rw [NNReal.coe_sub (sectionSplitProb_le_one sL sR)]
      unfold sectionSplitProb
      have hne : ((sL.card + sR.card : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast
      field_simp [hne]
      ring
    rw [← ENNReal.coe_one, ← ENNReal.coe_sub, hnn,
      ENNReal.coe_div (Nat.cast_ne_zero.mpr (by omega)), ENNReal.coe_natCast, ENNReal.coe_natCast]
  unfold mixPMF
  rw [PMF.bind_apply, tsum_bool]
  simp only [coinPMF_apply, ↓reduceIte, Bool.false_eq_true,
    Cslib.Probability.PMF.uniformOfFinset_apply, hcardU, Finset.mem_union]
  rw [h1sub, hp_coe]
  have hLne : (sL.card : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hLpos.ne'
  have hLtop : (sL.card : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hRne : (sR.card : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hRpos.ne'
  have hRtop : (sR.card : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  by_cases hxL : x ∈ sL
  · have hxR : x ∉ sR := Finset.disjoint_left.mp hdisj hxL
    simp only [hxL, hxR, true_or, ↓reduceIte, mul_zero, zero_add]
    rw [div_eq_mul_inv, mul_comm (sL.card : ℝ≥0∞), mul_assoc, ENNReal.mul_inv_cancel hLne hLtop,
      mul_one]
  · by_cases hxR : x ∈ sR
    · simp only [hxL, hxR, or_true, ↓reduceIte, mul_zero, add_zero]
      rw [div_eq_mul_inv, mul_comm (sR.card : ℝ≥0∞), mul_assoc, ENNReal.mul_inv_cancel hRne hRtop,
        mul_one]
    · simp [hxL, hxR]

/-- Recursive binary partition tree of alias-table rows for Cached / Shared-Memory Sectioned
Sampling (Algorithm R, `main.tex:221–228`). -/
inductive SectionTree (α : Type*) [DecidableEq α] where
  /-- A leaf section consisting of a nonempty `Finset` of rows. -/
  | leaf (rows : Finset α) (nonempty : rows.Nonempty)
  /-- An internal binary split into two sub-sections. -/
  | node (left right : SectionTree α)

/-- The set of all rows covered by a `SectionTree`. -/
@[expose] def SectionTree.rows {α : Type*} [DecidableEq α] : SectionTree α → Finset α
  | .leaf s _ => s
  | .node l r => l.rows ∪ r.rows

/-- Unfolding lemma for `SectionTree.rows` at a leaf. -/
@[simp] theorem SectionTree.rows_leaf {α : Type*} [DecidableEq α]
    (s : Finset α) (hs : s.Nonempty) :
    (SectionTree.leaf s hs).rows = s := rfl

/-- Unfolding lemma for `SectionTree.rows` at an internal node. -/
@[simp] theorem SectionTree.rows_node {α : Type*} [DecidableEq α]
    (l r : SectionTree α) :
    (SectionTree.node l r).rows = l.rows ∪ r.rows := rfl

/-- Every `SectionTree` covers a nonempty set of rows. -/
theorem SectionTree.rows_nonempty {α : Type*} [DecidableEq α] (t : SectionTree α) :
    t.rows.Nonempty := by
  induction t with
  | leaf s hs => exact hs
  | node l _ ihl _ => exact ihl.mono Finset.subset_union_left

/-- Disjointness predicate ensuring sibling sub-sections never share a table row. -/
@[expose] def SectionTree.IsDisjoint {α : Type*} [DecidableEq α] : SectionTree α → Prop
  | .leaf _ _ => True
  | .node l r => Disjoint l.rows r.rows ∧ l.IsDisjoint ∧ r.IsDisjoint

/-- Every leaf `SectionTree` is disjoint. -/
@[simp] theorem SectionTree.isDisjoint_leaf {α : Type*} [DecidableEq α]
    (s : Finset α) (hs : s.Nonempty) :
    (SectionTree.leaf s hs).IsDisjoint := trivial

/-- Disjointness characterization for an internal `SectionTree.node`. -/
@[simp] theorem SectionTree.isDisjoint_node {α : Type*} [DecidableEq α]
    (l r : SectionTree α) :
    (SectionTree.node l r).IsDisjoint ↔ Disjoint l.rows r.rows ∧ l.IsDisjoint ∧ r.IsDisjoint :=
  Iff.rfl

/-- Alias-table sampling distribution restricted to a nonempty section `s` of rows. -/
noncomputable def AliasTable.sectionSamplePMF {N : ℕ} (T : AliasTable N) (avg : ℝ)
    (s : Finset (Fin N)) (hs : s.Nonempty) : PMF (Fin N) :=
  (Cslib.Probability.PMF.uniformOfFinset s hs).bind (T.rowSamplePMF avg)

/-- Sampling restricted to `Finset.univ` equals Walker's full-table sampling `walkerSamplePMF`. -/
theorem AliasTable.sectionSamplePMF_univ {N : ℕ} [NeZero N] (T : AliasTable N) (avg : ℝ)
    (h : (Finset.univ : Finset (Fin N)).Nonempty) :
    T.sectionSamplePMF avg Finset.univ h = T.walkerSamplePMF avg := by
  unfold AliasTable.sectionSamplePMF
  rw [T.walkerSamplePMF_eq_bind]
  congr 1

private theorem sectionSamplePMF_congr {N : ℕ} (T : AliasTable N) (avg : ℝ)
    {s₁ s₂ : Finset (Fin N)} (h : s₁ = s₂) (h₁ : s₁.Nonempty) (h₂ : s₂.Nonempty) :
    T.sectionSamplePMF avg s₁ h₁ = T.sectionSamplePMF avg s₂ h₂ := by
  subst h; rfl

/-- Recursive sectioned alias-table batch sampler (`main.tex:221–228`): splits `M` samples down a
`SectionTree` using binomial deviates `Binomial(M, |L| / (|L| + |R|))` and samples i.i.d. within
each leaf section. -/
noncomputable def AliasTable.treeSectionedSample {N : ℕ} (T : AliasTable N) (avg : ℝ) :
    SectionTree (Fin N) → ℕ → PMF (Multiset (Fin N))
  | .leaf s hs, M => iidBag (T.sectionSamplePMF avg s hs) M
  | .node l r, M =>
    (binomialPMF (sectionSplitProb l.rows r.rows) (sectionSplitProb_le_one l.rows r.rows) M).bind
      fun k ↦
        (T.treeSectionedSample avg l k.val).bind fun mL ↦
          (T.treeSectionedSample avg r (M - k.val)).map (mL + ·)

/-- Recursive sectioned sampling on any disjoint `SectionTree` reproduces the exact multiset law
of `M` i.i.d. draws from the union of its rows (`main.tex:221–228`). -/
theorem AliasTable.treeSectionedSample_eq_iidBag {N : ℕ} (T : AliasTable N) (avg : ℝ)
    (t : SectionTree (Fin N)) (ht : t.IsDisjoint) (M : ℕ) :
    T.treeSectionedSample avg t M = iidBag (T.sectionSamplePMF avg t.rows t.rows_nonempty) M := by
  induction t generalizing M with
  | leaf s hs => rfl
  | node l r ihl ihr =>
    obtain ⟨hdisj, hl, hr⟩ := ht
    change ((binomialPMF (sectionSplitProb l.rows r.rows)
        (sectionSplitProb_le_one l.rows r.rows) M).bind fun k ↦
      (T.treeSectionedSample avg l k.val).bind fun mL ↦
        (T.treeSectionedSample avg r (M - k.val)).map (mL + ·)) = _
    have hstep :
        ((binomialPMF (sectionSplitProb l.rows r.rows)
          (sectionSplitProb_le_one l.rows r.rows) M).bind fun k ↦
          (T.treeSectionedSample avg l k.val).bind fun mL ↦
            (T.treeSectionedSample avg r (M - k.val)).map (mL + ·)) =
        binomialSplitBag (sectionSplitProb l.rows r.rows) (sectionSplitProb_le_one l.rows r.rows)
          (T.sectionSamplePMF avg l.rows l.rows_nonempty)
          (T.sectionSamplePMF avg r.rows r.rows_nonempty) M := by
      unfold binomialSplitBag
      congr 1; funext k
      rw [ihl hl k.val]
      congr 1; funext mL
      rw [ihr hr (M - k.val)]
    rw [hstep, binomialSplitBag_eq_iidBag_mixPMF]
    congr 1
    change mixPMF (sectionSplitProb l.rows r.rows) (sectionSplitProb_le_one l.rows r.rows)
        (T.sectionSamplePMF avg l.rows l.rows_nonempty)
        (T.sectionSamplePMF avg r.rows r.rows_nonempty) =
      T.sectionSamplePMF avg (l.rows ∪ r.rows) (l.rows_nonempty.mono Finset.subset_union_left)
    unfold AliasTable.sectionSamplePMF
    rw [uniformOfFinset_union_eq_mixPMF l.rows_nonempty r.rows_nonempty hdisj]
    unfold mixPMF
    rw [PMF.bind_bind]
    congr 1; funext b
    cases b <;> simp

/-- Main Section 5 exactness theorem (`main.tex:221–228`): for any valid alias table `T`
representing `w` and any disjoint `SectionTree` covering all `N` table rows, recursive sectioned
batch sampling reproduces the exact multiset law of `M` i.i.d. draws from `weightedPMF w`. -/
theorem AliasTable.treeSectionedSample_eq_weighted_iidBag {N : ℕ} [NeZero N] {T : AliasTable N}
    {w : Fin N → ℝ} (hw : ∀ i, 0 ≤ w i) (hW : 0 < totalWeight w) (hT : T.IsValidFor w)
    (t : SectionTree (Fin N)) (ht : t.IsDisjoint) (hcover : t.rows = Finset.univ) (M : ℕ) :
    T.treeSectionedSample (avgWeight w) t M = iidBag (weightedPMF w hw hW) M := by
  rw [T.treeSectionedSample_eq_iidBag (avgWeight w) t ht M]
  have hsec : T.sectionSamplePMF (avgWeight w) t.rows t.rows_nonempty = weightedPMF w hw hW := by
    rw [sectionSamplePMF_congr T (avgWeight w) hcover t.rows_nonempty (hcover ▸ t.rows_nonempty),
      T.sectionSamplePMF_univ, T.walkerSamplePMF_eq_weightedPMF hw hW hT]
  rw [hsec]

/-- Single-sample exactness (`M = 1`): drawing one sample via recursive sectioned sampling outputs
item `j` (as singleton multiset `{j}`) with exact probability `w_j / W`. -/
theorem AliasTable.treeSectionedSample_one_apply {N : ℕ} [NeZero N] {T : AliasTable N}
    {w : Fin N → ℝ} (hw : ∀ i, 0 ≤ w i) (hW : 0 < totalWeight w) (hT : T.IsValidFor w)
    (t : SectionTree (Fin N)) (ht : t.IsDisjoint) (hcover : t.rows = Finset.univ) (j : Fin N) :
    T.treeSectionedSample (avgWeight w) t 1 {j} = ENNReal.ofReal (w j / totalWeight w) := by
  rw [T.treeSectionedSample_eq_weighted_iidBag hw hW hT t ht hcover 1, iidBag_succ, iidBag_zero]
  simp only [PMF.pure_map, PMF.bind_apply, PMF.pure_apply, Multiset.cons_zero]
  rw [tsum_eq_single j]
  · simp [weightedPMF_apply]
  · intro a ha
    have hne : ({j} : Multiset (Fin N)) ≠ {a} := by
      intro h
      have hc := congrArg (Multiset.count j) h
      simp only [Multiset.count_singleton_self, Multiset.count_singleton] at hc
      have hja : j = a := by
        by_contra hnot
        simp [hnot] at hc
      exact ha hja.symm
    simp [hne]

/-- Every batch produced in the support of `treeSectionedSample T avg t M` contains exactly `M`
samples. -/
theorem AliasTable.card_eq_of_mem_support_treeSectionedSample {N : ℕ} (T : AliasTable N) (avg : ℝ)
    {t : SectionTree (Fin N)} (ht : t.IsDisjoint) {M : ℕ} {m : Multiset (Fin N)}
    (hm : m ∈ (T.treeSectionedSample avg t M).support) : m.card = M := by
  rw [T.treeSectionedSample_eq_iidBag avg t ht M] at hm
  exact card_eq_of_mem_support_iidBag hm

/-! ### Non-degenerate joint-hypothesis witness -/

/-- Non-degenerate 4-item witness with an unbalanced 3-leaf partition tree
`{0} ∪ ({1} ∪ {2, 3})` covering `Finset.univ`, jointly satisfying every hypothesis of
`treeSectionedSample_eq_weighted_iidBag`. -/
theorem sectionedSampling_nonvacuity_witness :
    let w : Fin 4 → ℝ := fun i ↦ if i.val < 2 then 2 else 4
    ∃ (hw : ∀ i, 0 ≤ w i) (hW : 0 < totalWeight w) (T : AliasTable 4)
      (t : SectionTree (Fin 4)),
      T.IsValidFor w ∧ t.IsDisjoint ∧ t.rows = Finset.univ ∧
      ∀ M : ℕ, T.treeSectionedSample (avgWeight w) t M = iidBag (weightedPMF w hw hW) M := by
  intro w
  have hw : ∀ i, 0 ≤ w i := by intro i; fin_cases i <;> norm_num [w]
  have hWval : totalWeight w = 12 := by
    rw [totalWeight_eq_sum]; simp only [Fin.sum_univ_four, w]; norm_num
  have hW : 0 < totalWeight w := by linarith
  let t : SectionTree (Fin 4) :=
    .node (.leaf {0} (Finset.singleton_nonempty 0))
      (.node (.leaf {1} (Finset.singleton_nonempty 1))
        (.leaf {2, 3} ⟨2, by simp⟩))
  have ht : t.IsDisjoint := by
    refine ⟨?_, trivial, ?_, trivial, trivial⟩ <;> decide
  have hcover : t.rows = Finset.univ := by decide
  refine ⟨hw, hW, voseConstruct w, t, voseConstruct_valid hw, ht, hcover, fun M ↦ ?_⟩
  exact AliasTable.treeSectionedSample_eq_weighted_iidBag hw hW (voseConstruct_valid hw) t ht
    hcover M

end Papers.arxiv_2106_12270
