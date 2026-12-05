module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amit Verma, Mark Lewis, Gary Kochenberger,
   "Efficient QUBO transformation for Higher Degree Pseudo Boolean Functions", arXiv:2107.11695,
   https://arxiv.org/abs/2107.11695. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_11695.Rosenberg

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Penalty Lower Bound and Pair-Cover Dominance Reduction

Formalization of Section 3 (`Cubic to Quadratic Transformation`) of Verma, Lewis, and
Kochenberger, *Efficient QUBO transformation for Higher Degree Pseudo Boolean Functions*
(`arXiv:2107.11695`), including Equation `(2)`, Equation `(3)`, worked examples, and Lemma 1.

## Main declarations

- `Papers.arxiv_2107_11695.nlpNumerator`, `Papers.arxiv_2107_11695.nlpDenominator`,
  `Papers.arxiv_2107_11695.nlpRatio`: the nonlinear fractional program in Equation `(2)`
  determining the minimum valid Rosenberg penalty coefficient $M_{LB}$.
- `Papers.arxiv_2107_11695.nlpRatio_le_exactPenaltyBound`,
  `Papers.arxiv_2107_11695.exists_binary_nlpRatio_eq_pairPenaltyThreshold`: proof that the exact
  supremum of Equation `(2)` over binary assignments with positive denominator equals
  `exactPenaltyBound`.
- `Papers.arxiv_2107_11695.paperPenaltyBound`,
  `Papers.arxiv_2107_11695.exactPenaltyBound_eq_paperPenaltyBound_of_uniform_sign`: Equation `(3)`
  of `arXiv:2107.11695` and its exact agreement with Equation `(2)` when coefficients sharing an
  auxiliary pair have uniform sign, alongside the worked example in Equation `(4)` ($M_{LB} = 4$)
  and a mixed-sign counterexample where Equation `(3)` underestimates Equation `(2)`.
- `Papers.arxiv_2107_11695.IsPairCover`, `Papers.arxiv_2107_11695.pairFreq`,
  `Papers.arxiv_2107_11695.IsStrictlyDominantPair`: auxiliary-variable pair-cover model for
  Lemma 1, proof of Lemma 1 in the regime $\mathrm{pairFreq}(p) \le 2$, the 6-term worked
  example from Section 3, and a 6-term counterexample for $\mathrm{pairFreq}(p) = 3$.

## Source correspondence

- Section 3 (``):
  - Lemma 1 (lines 190–196) and worked example (lines 201–202).
  - Equation `(2)` (``, line 205), Equation `(3)` (``, line 209),
    equivalence proof (line 212), and worked example Equation `(4)` (``,
    line 217).

## Formalization Notes

Two statements in Section 3 of `arXiv:2107.11695` require refinement in general:
1. Lemma 1 holds whenever $\mathrm{pairFreq}(p) \le 2$
   (`mem_of_isMinimumPairCover_of_pairFreq_le_two`), but fails for $\mathrm{pairFreq}(p) = 3$
   (`lemma1Counterexample_not_mem_optimal`).
2. Equation `(3)` equals the supremum of Equation `(2)` whenever coefficients assigned to each
   auxiliary variable have uniform sign (`exactPenaltyBound_eq_paperPenaltyBound_of_uniform_sign`),
   but underestimates Equation `(2)` when mixed-sign cubic terms share an auxiliary variable
   (`mixedSign_paperPenaltyBound_lt_exactPenaltyBound`).
See `README.md#formalization-notes` for full details.
-/

@[expose] public section

namespace Papers.arxiv_2107_11695

open PaperLib

/-! ### Fractional Nonlinear Program (Eq. 2) and Linearized Formula (Eq. 3) -/

section PenaltyLowerBound

/-- Numerator `∑ t, a_t * (x_i x_j x_k - y_{ij} x_k)` of Equation `(2)` in `arXiv:2107.11695`. -/
def nlpNumerator {ι τ : Type*} [Fintype τ] (terms : τ → CubicTerm ι) (coeff : τ → ℝ)
    (C : PairCoverAssignment ι τ terms) (x : ι → ℝ) (y : Sym2 ι → ℝ) : ℝ :=
  ∑ t : τ, coeff t * ((terms t).eval x - y (C.assign t) * x (C.thirdVar t))

/-- Denominator `∑ p ∈ C.pairs, pairRosenbergPenalty p x (y p)` of Equation `(2)`. -/
def nlpDenominator {ι τ : Type*} (terms : τ → CubicTerm ι)
    (C : PairCoverAssignment ι τ terms) (x : ι → ℝ) (y : Sym2 ι → ℝ) : ℝ :=
  ∑ p ∈ C.pairs, pairRosenbergPenalty p x (y p)

/-- Objective ratio `nlpNumerator / nlpDenominator` of Equation `(2)` (``). -/
noncomputable def nlpRatio {ι τ : Type*} [Fintype τ] (terms : τ → CubicTerm ι) (coeff : τ → ℝ)
    (C : PairCoverAssignment ι τ terms) (x : ι → ℝ) (y : Sym2 ι → ℝ) : ℝ :=
  nlpNumerator terms coeff C x y / nlpDenominator terms C x y

/-- Algebraic identity connecting `rosenbergObj`, `cubicObj`, `nlpNumerator`, and
`nlpDenominator`. -/
theorem rosenbergObj_eq_cubicObj_sub_nlp {ι τ : Type*} [Fintype τ] (quadPart : (ι → ℝ) → ℝ)
    (terms : τ → CubicTerm ι) (coeff : τ → ℝ)
    (C : PairCoverAssignment ι τ terms) (M : ℝ) (x : ι → ℝ) (y : Sym2 ι → ℝ) :
    rosenbergObj quadPart terms coeff C M x y =
      cubicObj quadPart terms coeff x - nlpNumerator terms coeff C x y -
        M * nlpDenominator terms C x y := by
  simp only [rosenbergObj_def, cubicObj_def, nlpNumerator, nlpDenominator, mul_sub,
    Finset.sum_sub_distrib]
  ring

/-- Negating all cubic coefficients leaves `exactPenaltyBound` invariant. -/
theorem exactPenaltyBound_neg {ι τ : Type*} [Fintype τ] {terms : τ → CubicTerm ι}
    (C : PairCoverAssignment ι τ terms) (coeff : τ → ℝ) :
    exactPenaltyBound C (-coeff) = exactPenaltyBound C coeff := by
  classical
  have hpt : ∀ p : Sym2 ι, pairPenaltyThreshold C (-coeff) p = pairPenaltyThreshold C coeff p := by
    intro p
    rw [pairPenaltyThreshold_def, pairPenaltyThreshold_def, posPairWeight_def, posPairWeight_def,
      negPairWeight_def, negPairWeight_def]
    simp only [Pi.neg_apply, neg_neg]
    exact max_comm _ _
  rw [exactPenaltyBound_def, exactPenaltyBound_def]
  generalize C.pairs = S
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.fold_insert ha, Finset.fold_insert ha, hpt a, ih]

/-- **Upper Bound on Equation `(2)`**: for every binary `(x, y)` with positive denominator,
`nlpRatio terms coeff C x y ≤ exactPenaltyBound C coeff`. -/
theorem nlpRatio_le_exactPenaltyBound {ι τ : Type*} [Fintype τ]
    (terms : τ → CubicTerm ι) (coeff : τ → ℝ) (C : PairCoverAssignment ι τ terms)
    {x : ι → ℝ} {y : Sym2 ι → ℝ}
    (hx : UnitCommitment.IsBinaryVec x) (hy : UnitCommitment.IsBinaryVec y)
    (hden : 0 < nlpDenominator terms C x y) :
    nlpRatio terms coeff C x y ≤ exactPenaltyBound C coeff := by
  have hM : exactPenaltyBound C (-coeff) ≤ exactPenaltyBound C coeff :=
    (exactPenaltyBound_neg C coeff).le
  have hle := rosenbergObj_le_cubicObj_of_ge (fun _ ↦ 0) terms (-coeff) C hM hx hy
  rw [rosenbergObj_eq_cubicObj_sub_nlp, cubicObj_def] at hle
  have hneg_num : nlpNumerator terms (-coeff) C x y = -nlpNumerator terms coeff C x y := by
    simp only [nlpNumerator, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
  rw [hneg_num, sub_neg_eq_add, zero_add, add_sub_assoc, add_le_iff_nonpos_right,
    sub_nonpos] at hle
  exact (div_le_iff₀ hden).mpr hle

/-- **Attainment of Each Per-Pair Threshold in Equation `(2)`**: for every `p ∈ C.pairs`, when
distinct indices correspond to distinct cubic monomials, there exists a binary assignment `(x, y)`
with `nlpDenominator = 1` achieving
`nlpRatio terms coeff C x y = pairPenaltyThreshold C coeff p`. -/
theorem exists_binary_nlpRatio_eq_pairPenaltyThreshold {ι τ : Type*} [Fintype τ]
    (terms : τ → CubicTerm ι) (coeff : τ → ℝ) (C : PairCoverAssignment ι τ terms)
    (hinj : ∀ t₁ t₂ : τ, C.assign t₁ = C.assign t₂ → C.thirdVar t₁ = C.thirdVar t₂ → t₁ = t₂)
    {p : Sym2 ι} (hp : p ∈ C.pairs) :
    ∃ (x : ι → ℝ) (y : Sym2 ι → ℝ),
      UnitCommitment.IsBinaryVec x ∧ UnitCommitment.IsBinaryVec y ∧
        nlpDenominator terms C x y = 1 ∧
        nlpRatio terms coeff C x y = pairPenaltyThreshold C coeff p := by
  classical
  have hnotdiag : ¬ p.IsDiag := C.nonDiag p hp
  induction p using Sym2.ind with
  | _ u v =>
    have huv : u ≠ v := by simpa using hnotdiag
    by_cases hge : negPairWeight C coeff s(u, v) ≤ posPairWeight C coeff s(u, v)
    · let x : ι → ℝ := fun w ↦
        if w = u ∨ w = v ∨ ∃ t : τ, C.assign t = s(u, v) ∧ C.thirdVar t = w ∧ 0 < coeff t then
          1
        else 0
      let y : Sym2 ι → ℝ := fun q ↦ if q = s(u, v) then 0 else pairProd q x
      have hx : UnitCommitment.IsBinaryVec x :=
        (UnitCommitment.isBinaryVec_iff x).mpr fun w ↦ by
          dsimp only [x]; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]
      have hy : UnitCommitment.IsBinaryVec y := by
        rw [UnitCommitment.isBinaryVec_iff]
        intro q
        dsimp only [y]
        split_ifs
        · exact Or.inl rfl
        · induction q using Sym2.ind with
          | _ a b =>
            rcases (UnitCommitment.isBinaryVec_iff x).mp hx a with ha | ha <;>
              rcases (UnitCommitment.isBinaryVec_iff x).mp hx b with hb | hb <;>
              simp [ha, hb]
      have hxu : x u = 1 := by simp [x]
      have hxv : x v = 1 := by simp [x]
      have hyp : y s(u, v) = 0 := by simp [y]
      have hden : nlpDenominator terms C x y = 1 := by
        unfold nlpDenominator
        rw [Finset.sum_eq_single s(u, v)]
        · simp [hxu, hxv, hyp]
        · intro q _ hqp
          have hyq : y q = pairProd q x := by simp [y, hqp]
          rw [hyq]
          induction q using Sym2.ind with
          | _ a b =>
            simp only [pairRosenbergPenalty_mk, pairProd_mk, rosenbergPenalty_apply]
            have ha := hx.sq_eq a
            have hb := hx.sq_eq b
            calc
              x a * x b - 2 * x a * (x a * x b) - 2 * x b * (x a * x b) + 3 * (x a * x b)
                  = 4 * (x a * x b) - 2 * (x a ^ 2) * x b - 2 * x a * (x b ^ 2) := by ring
              _ = 4 * (x a * x b) - 2 * x a * x b - 2 * x a * x b := by rw [ha, hb]
              _ = 0 := by ring
        · intro hnot
          exact False.elim (hnot hp)
      have hnum : nlpNumerator terms coeff C x y = posPairWeight C coeff s(u, v) := by
        rw [nlpNumerator, posPairWeight_def, Finset.sum_filter]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        by_cases hass : C.assign t = s(u, v)
        · have hnotmem : C.thirdVar t ∉ s(u, v) := hass ▸ C.thirdVar_notMem t
          have hne_u : C.thirdVar t ≠ u := fun h ↦ hnotmem (h ▸ Sym2.mem_mk_left u v)
          have hne_v : C.thirdVar t ≠ v := fun h ↦ hnotmem (h ▸ Sym2.mem_mk_right u v)
          have hx3 : x (C.thirdVar t) = if 0 < coeff t then 1 else 0 := by
            dsimp only [x]
            simp only [hne_u, hne_v, false_or]
            split_ifs with h1 h2 h2
            · rfl
            · obtain ⟨t', ht1, ht2, ht3⟩ := h1
              have hteq : t' = t := hinj t' t (ht1.trans hass.symm) ht2
              exact False.elim (h2 (hteq ▸ ht3))
            · exact False.elim (h1 ⟨t, hass, rfl, h2⟩)
            · rfl
          rw [C.eval_eq t x, hass, pairProd_mk, hxu, hxv, hyp, hx3]
          simp only [↓reduceIte]
          split_ifs with hpos
          · have hmax : max (coeff t) 0 = coeff t := max_eq_left (le_of_lt hpos)
            rw [hmax]; ring
          · have hmax : max (coeff t) 0 = 0 := max_eq_right (not_lt.mp hpos)
            rw [hmax]; ring
        · have hyq : y (C.assign t) = pairProd (C.assign t) x := by simp [y, hass]
          rw [C.eval_eq t x, hyq]
          simp [hass]
      refine ⟨x, y, hx, hy, hden, ?_⟩
      rw [nlpRatio, hnum, hden, div_one, pairPenaltyThreshold_def, max_eq_left hge]
    · push Not at hge
      let x : ι → ℝ := fun w ↦
        if w = u ∨ ∃ t : τ, C.assign t = s(u, v) ∧ C.thirdVar t = w ∧ coeff t < 0 then
          1
        else 0
      let y : Sym2 ι → ℝ := fun q ↦ if q = s(u, v) then 1 else pairProd q x
      have hx : UnitCommitment.IsBinaryVec x :=
        (UnitCommitment.isBinaryVec_iff x).mpr fun w ↦ by
          dsimp only [x]; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]
      have hy : UnitCommitment.IsBinaryVec y := by
        rw [UnitCommitment.isBinaryVec_iff]
        intro q
        dsimp only [y]
        split_ifs
        · exact Or.inr rfl
        · induction q using Sym2.ind with
          | _ a b =>
            rcases (UnitCommitment.isBinaryVec_iff x).mp hx a with ha | ha <;>
              rcases (UnitCommitment.isBinaryVec_iff x).mp hx b with hb | hb <;>
              simp [ha, hb]
      have hxu : x u = 1 := by simp [x]
      have hxv : x v = 0 := by
        dsimp only [x]
        rw [ite_eq_right_iff]
        rintro (hvu | ⟨t, hass, h3, _⟩)
        · exact False.elim (huv hvu.symm)
        · have hmem : C.thirdVar t ∈ s(u, v) := h3 ▸ Sym2.mem_mk_right u v
          exact False.elim ((hass ▸ C.thirdVar_notMem t) hmem)
      have hyp : y s(u, v) = 1 := by simp [y]
      have hden : nlpDenominator terms C x y = 1 := by
        unfold nlpDenominator
        rw [Finset.sum_eq_single s(u, v)]
        · simp [hxu, hxv, hyp]; norm_num
        · intro q _ hqp
          have hyq : y q = pairProd q x := by simp [y, hqp]
          rw [hyq]
          induction q using Sym2.ind with
          | _ a b =>
            simp only [pairRosenbergPenalty_mk, pairProd_mk, rosenbergPenalty_apply]
            have ha := hx.sq_eq a
            have hb := hx.sq_eq b
            calc
              x a * x b - 2 * x a * (x a * x b) - 2 * x b * (x a * x b) + 3 * (x a * x b)
                  = 4 * (x a * x b) - 2 * (x a ^ 2) * x b - 2 * x a * (x b ^ 2) := by ring
              _ = 4 * (x a * x b) - 2 * x a * x b - 2 * x a * x b := by rw [ha, hb]
              _ = 0 := by ring
        · intro hnot
          exact False.elim (hnot hp)
      have hnum : nlpNumerator terms coeff C x y = negPairWeight C coeff s(u, v) := by
        rw [nlpNumerator, negPairWeight_def, Finset.sum_filter]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        by_cases hass : C.assign t = s(u, v)
        · have hnotmem : C.thirdVar t ∉ s(u, v) := hass ▸ C.thirdVar_notMem t
          have hne_u : C.thirdVar t ≠ u := fun h ↦ hnotmem (h ▸ Sym2.mem_mk_left u v)
          have hx3 : x (C.thirdVar t) = if coeff t < 0 then 1 else 0 := by
            dsimp only [x]
            simp only [hne_u, false_or]
            split_ifs with h1 h2 h2
            · rfl
            · obtain ⟨t', ht1, ht2, ht3⟩ := h1
              have hteq : t' = t := hinj t' t (ht1.trans hass.symm) ht2
              exact False.elim (h2 (hteq ▸ ht3))
            · exact False.elim (h1 ⟨t, hass, rfl, h2⟩)
            · rfl
          rw [C.eval_eq t x, hass, pairProd_mk, hxu, hxv, hyp, hx3]
          simp only [↓reduceIte]
          split_ifs with hneg
          · have hmax : max (-coeff t) 0 = -coeff t := max_eq_left (by linarith)
            rw [hmax]; ring
          · have hmax : max (-coeff t) 0 = 0 := max_eq_right (by linarith)
            rw [hmax]; ring
        · have hyq : y (C.assign t) = pairProd (C.assign t) x := by simp [y, hass]
          rw [C.eval_eq t x, hyq]
          simp [hass]
      refine ⟨x, y, hx, hy, hden, ?_⟩
      rw [nlpRatio, hnum, hden, div_one, pairPenaltyThreshold_def, max_eq_right (le_of_lt hge)]

/-- Per-pair threshold formula stated in Equation `(3)` (``) of `arXiv:2107.11695`:
`max (∑_{t : assign t = p} a_t, -∑_{t : assign t = p} a_t)`. -/
noncomputable def paperPairThreshold {ι τ : Type*} [Fintype τ] {terms : τ → CubicTerm ι}
    (C : PairCoverAssignment ι τ terms) (coeff : τ → ℝ) (p : Sym2 ι) : ℝ := by
  classical
  exact max (∑ t ∈ Finset.univ.filter (fun t ↦ C.assign t = p), coeff t)
    (-(∑ t ∈ Finset.univ.filter (fun t ↦ C.assign t = p), coeff t))

/-- Penalty lower-bound formula stated in Equation `(3)` (``) of
`arXiv:2107.11695`. -/
noncomputable def paperPenaltyBound {ι τ : Type*} [Fintype τ] {terms : τ → CubicTerm ι}
    (C : PairCoverAssignment ι τ terms) (coeff : τ → ℝ) : ℝ :=
  C.pairs.fold max 0 (paperPairThreshold C coeff)

/-- Equation `(3)` is always at most `exactPenaltyBound` (Equation `(2)`). -/
theorem paperPenaltyBound_le_exactPenaltyBound {ι τ : Type*} [Fintype τ]
    {terms : τ → CubicTerm ι} (C : PairCoverAssignment ι τ terms) (coeff : τ → ℝ) :
    paperPenaltyBound C coeff ≤ exactPenaltyBound C coeff := by
  classical
  have hpt : ∀ p : Sym2 ι, paperPairThreshold C coeff p ≤ pairPenaltyThreshold C coeff p := by
    intro p
    rw [paperPairThreshold, pairPenaltyThreshold_def, posPairWeight_def, negPairWeight_def]
    refine max_le ?_ ?_
    · exact le_max_of_le_left (Finset.sum_le_sum fun t _ ↦ le_max_left _ _)
    · rw [← Finset.sum_neg_distrib]
      exact le_max_of_le_right (Finset.sum_le_sum fun t _ ↦ le_max_left _ _)
  rw [paperPenaltyBound, exactPenaltyBound_def]
  generalize C.pairs = S
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.fold_insert ha, Finset.fold_insert ha]
    exact max_le_max (hpt a) ih

/-- **Uniform-Sign Equivalence of Equation `(2)` and Equation `(3)`**: whenever all cubic terms
assigned to each auxiliary pair `p ∈ C.pairs` have coefficients of the same sign,
`exactPenaltyBound C coeff = paperPenaltyBound C coeff`. -/
theorem exactPenaltyBound_eq_paperPenaltyBound_of_uniform_sign {ι τ : Type*} [Fintype τ]
    {terms : τ → CubicTerm ι} (C : PairCoverAssignment ι τ terms) (coeff : τ → ℝ)
    (hsign : ∀ p ∈ C.pairs,
      (∀ t : τ, C.assign t = p → 0 ≤ coeff t) ∨ (∀ t : τ, C.assign t = p → coeff t ≤ 0)) :
    exactPenaltyBound C coeff = paperPenaltyBound C coeff := by
  classical
  have hpt : ∀ p ∈ C.pairs, pairPenaltyThreshold C coeff p = paperPairThreshold C coeff p := by
    intro p hp
    rw [pairPenaltyThreshold_def, paperPairThreshold, posPairWeight_def, negPairWeight_def]
    rcases hsign p hp with hnonneg | hnonpos
    · have hpos : (∑ t ∈ Finset.univ.filter (fun t ↦ C.assign t = p), max (coeff t) 0) =
          ∑ t ∈ Finset.univ.filter (fun t ↦ C.assign t = p), coeff t :=
        Finset.sum_congr rfl fun t ht ↦ max_eq_left (hnonneg t (Finset.mem_filter.mp ht).2)
      have hneg : (∑ t ∈ Finset.univ.filter (fun t ↦ C.assign t = p), max (-coeff t) 0) = 0 :=
        Finset.sum_eq_zero fun t ht ↦
          max_eq_right (by linarith [hnonneg t (Finset.mem_filter.mp ht).2])
      have hsum_nonneg : 0 ≤ ∑ t ∈ Finset.univ.filter (fun t ↦ C.assign t = p), coeff t :=
        Finset.sum_nonneg fun t ht ↦ hnonneg t (Finset.mem_filter.mp ht).2
      rw [hpos, hneg, max_eq_left hsum_nonneg, max_eq_left (by linarith)]
    · have hpos : (∑ t ∈ Finset.univ.filter (fun t ↦ C.assign t = p), max (coeff t) 0) = 0 :=
        Finset.sum_eq_zero fun t ht ↦ max_eq_right (hnonpos t (Finset.mem_filter.mp ht).2)
      have hneg : (∑ t ∈ Finset.univ.filter (fun t ↦ C.assign t = p), max (-coeff t) 0) =
          -(∑ t ∈ Finset.univ.filter (fun t ↦ C.assign t = p), coeff t) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun t ht ↦
          max_eq_left (by linarith [hnonpos t (Finset.mem_filter.mp ht).2])
      have hsum_nonpos : (∑ t ∈ Finset.univ.filter (fun t ↦ C.assign t = p), coeff t) ≤ 0 :=
        Finset.sum_nonpos fun t ht ↦ hnonpos t (Finset.mem_filter.mp ht).2
      rw [hpos, hneg, max_eq_right (by linarith), max_eq_right (by linarith)]
  rw [exactPenaltyBound_def, paperPenaltyBound]
  generalize C.pairs = S at hpt ⊢
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.fold_insert ha, Finset.fold_insert ha,
      hpt a (Finset.mem_insert_self a s),
      ih fun p hp ↦ hpt p (Finset.mem_insert_of_mem hp)]

/-! ### Worked Example (Equation 4) and Mixed-Sign Counterexample to Equation (3) -/

/-- Six cubic terms `x_1 x_2 x_3, x_1 x_2 x_4, x_1 x_2 x_5, x_1 x_2 x_6, x_2 x_3 x_7, x_2 x_3 x_8`
(with `0`-indexed variables `0..7`) from Section 3 (``) of `arXiv:2107.11695`. -/
def eq4Terms : Fin 6 → CubicTerm (Fin 8)
  | 0 => ⟨0, 1, 2, by decide, by decide, by decide⟩
  | 1 => ⟨0, 1, 3, by decide, by decide, by decide⟩
  | 2 => ⟨0, 1, 4, by decide, by decide, by decide⟩
  | 3 => ⟨0, 1, 5, by decide, by decide, by decide⟩
  | 4 => ⟨1, 2, 6, by decide, by decide, by decide⟩
  | 5 => ⟨1, 2, 7, by decide, by decide, by decide⟩

/-- Pair-cover assignment `x_1 x_2 = y_{12}` and `x_2 x_3 = y_{23}` for `eq4Terms`. -/
def eq4Cover : PairCoverAssignment (Fin 8) (Fin 6) eq4Terms where
  pairs := {s(0, 1), s(1, 2)}
  nonDiag := by decide
  assign
    | 0 | 1 | 2 | 3 => s(0, 1)
    | 4 | 5 => s(1, 2)
  assign_mem := by decide
  thirdVar
    | 0 => 2
    | 1 => 3
    | 2 => 4
    | 3 => 5
    | 4 => 6
    | 5 => 7
  thirdVar_notMem := by decide
  eval_eq t x := by
    fin_cases t <;> simp [eq4Terms]

/-- Verification of Equation `(4)` (``): for `eq4Terms` with unit coefficients,
both `exactPenaltyBound` and `paperPenaltyBound` evaluate to `4`. -/
theorem eq4_penaltyBound_eq_four :
    exactPenaltyBound eq4Cover (fun _ ↦ 1) = 4 ∧
      paperPenaltyBound eq4Cover (fun _ ↦ 1) = 4 := by
  have heq : exactPenaltyBound eq4Cover (fun _ ↦ 1) =
      paperPenaltyBound eq4Cover (fun _ ↦ 1) :=
    exactPenaltyBound_eq_paperPenaltyBound_of_uniform_sign eq4Cover (fun _ ↦ 1)
      fun _ _ ↦ Or.inl fun _ _ ↦ zero_le_one
  have hpaper : paperPenaltyBound eq4Cover (fun _ ↦ 1) = 4 := by
    unfold paperPenaltyBound paperPairThreshold eq4Cover
    rw [Finset.fold_insert (by decide), Finset.fold_singleton]
    simp only [Finset.sum_filter, Fin.sum_univ_six, Fin.isValue]
    norm_num
  exact ⟨heq.trans hpaper, hpaper⟩

/-- Two-term mixed-sign instance `x_1 x_2 x_3 - x_1 x_2 x_4` on `Fin 4` demonstrating that
Equation `(3)` underestimates Equation `(2)`. -/
def mixedSignTerms : Fin 2 → CubicTerm (Fin 4)
  | 0 => ⟨0, 1, 2, by decide, by decide, by decide⟩
  | 1 => ⟨0, 1, 3, by decide, by decide, by decide⟩

/-- Coefficients `+1` and `-1` for `mixedSignTerms`. -/
def mixedSignCoeff : Fin 2 → ℝ
  | 0 => 1
  | 1 => -1

/-- Single auxiliary variable `y_{12}` covering both cubic terms in `mixedSignTerms`. -/
def mixedSignCover : PairCoverAssignment (Fin 4) (Fin 2) mixedSignTerms where
  pairs := {s(0, 1)}
  nonDiag := by decide
  assign _ := s(0, 1)
  assign_mem _ := Finset.mem_singleton_self _
  thirdVar
    | 0 => 2
    | 1 => 3
  thirdVar_notMem := by decide
  eval_eq t x := by
    fin_cases t <;> simp [mixedSignTerms]

/-- Counterexample to Equation `(3)` in the mixed-sign regime: Equation `(3)` predicts
`M_LB = 0`, whereas Equation `(2)` attains `1`, so setting `M = 0` allows an infeasible binary
assignment `y_{12} = 1 ≠ x_1 x_2 = 0` to strictly exceed the true cubic objective. -/
theorem mixedSign_paperPenaltyBound_lt_exactPenaltyBound :
    paperPenaltyBound mixedSignCover mixedSignCoeff = 0 ∧
      exactPenaltyBound mixedSignCover mixedSignCoeff = 1 ∧
      ∃ (x : Fin 4 → ℝ) (y : Sym2 (Fin 4) → ℝ),
        UnitCommitment.IsBinaryVec x ∧ UnitCommitment.IsBinaryVec y ∧
          y s(0, 1) ≠ pairProd s(0, 1) x ∧
          cubicObj (fun _ ↦ 0) mixedSignTerms mixedSignCoeff x <
            rosenbergObj (fun _ ↦ 0) mixedSignTerms mixedSignCoeff mixedSignCover 0 x y := by
  have hpaper : paperPenaltyBound mixedSignCover mixedSignCoeff = 0 := by
    unfold paperPenaltyBound paperPairThreshold mixedSignCover
    rw [Finset.fold_singleton]
    simp only [Finset.sum_filter, Fin.sum_univ_two, Fin.isValue, mixedSignCoeff]
    norm_num
  have hexact : exactPenaltyBound mixedSignCover mixedSignCoeff = 1 := by
    rw [exactPenaltyBound_def]
    dsimp only [mixedSignCover]
    rw [Finset.fold_singleton, pairPenaltyThreshold_def, posPairWeight_def, negPairWeight_def]
    simp only [Finset.sum_filter, Fin.sum_univ_two, Fin.isValue, mixedSignCoeff]
    norm_num
  let x : Fin 4 → ℝ := ![1, 0, 1, 0]
  let y : Sym2 (Fin 4) → ℝ := fun _ ↦ 1
  have hx : UnitCommitment.IsBinaryVec x :=
    (UnitCommitment.isBinaryVec_iff x).mpr fun i ↦ by fin_cases i <;> simp [x]
  have hy : UnitCommitment.IsBinaryVec y :=
    (UnitCommitment.isBinaryVec_iff y).mpr fun _ ↦ Or.inr rfl
  have hne : y s(0, 1) ≠ pairProd s(0, 1) x := by simp [x, y]
  have hlt : cubicObj (fun _ ↦ 0) mixedSignTerms mixedSignCoeff x <
      rosenbergObj (fun _ ↦ 0) mixedSignTerms mixedSignCoeff mixedSignCover 0 x y := by
    rw [cubicObj_def, rosenbergObj_def]
    simp [Fin.sum_univ_two, mixedSignTerms, mixedSignCoeff, mixedSignCover, x, y]
  exact ⟨hpaper, hexact, x, y, hx, hy, hne, hlt⟩

end PenaltyLowerBound

/-! ### Pair-Cover Minimization and Lemma 1 -/

section PairCoverDominance

variable {ι : Type*} [DecidableEq ι]

/-- Number of cubic triples in `C` containing the variable pair `p`. -/
def pairFreq (C : Finset (Finset ι)) (p : Finset ι) : ℕ :=
  (C.filter fun e ↦ p ⊆ e).card

/-- A finite collection `S` of 2-element variable sets is a valid pair-cover of a collection `C`
of cubic variable triples if every `e ∈ C` contains at least one pair `p ∈ S`. -/
def IsPairCover (C S : Finset (Finset ι)) : Prop :=
  (∀ p ∈ S, p.card = 2) ∧ ∀ e ∈ C, ∃ p ∈ S, p ⊆ e

/-- `S` is a minimum-cardinality pair-cover of `C`. -/
def IsMinimumPairCover (C S : Finset (Finset ι)) : Prop :=
  IsPairCover C S ∧ ∀ S' : Finset (Finset ι), IsPairCover C S' → S.card ≤ S'.card

/-- Strict frequency dominance hypothesis of Lemma 1 in `arXiv:2107.11695`: `p` is a pair
appearing in at least one triple of `C`, and `pairFreq C q < pairFreq C p` for every competing
pair `q ≠ p` contained in any triple `e ∈ C` containing `p`. -/
def IsStrictlyDominantPair (C : Finset (Finset ι)) (p : Finset ι) : Prop :=
  p.card = 2 ∧ (∃ e ∈ C, p ⊆ e) ∧
    ∀ e ∈ C, p ⊆ e → ∀ q : Finset ι, q.card = 2 → q ⊆ e → q ≠ p → pairFreq C q < pairFreq C p

/-- **Valid Regime of Lemma 1 (`pairFreq C p ≤ 2`)**: if `p` strictly dominates all competing
sub-pairs in every triple of `C` containing `p` and appears in at most two triples of `C`,
then `p` must belong to every minimum pair-cover of `C`. -/
theorem mem_of_isMinimumPairCover_of_pairFreq_le_two {C S : Finset (Finset ι)} {p : Finset ι}
    (hdom : IsStrictlyDominantPair C p) (hfreq : pairFreq C p ≤ 2)
    (hmin : IsMinimumPairCover C S) : p ∈ S := by
  by_contra hpS
  rcases hdom with ⟨hp_card, ⟨e₁, he₁C, hpe₁⟩, hstrict⟩
  have hfreq_pos : 1 ≤ pairFreq C p :=
    Finset.card_pos.mpr ⟨e₁, Finset.mem_filter.mpr ⟨he₁C, hpe₁⟩⟩
  obtain ⟨q₁, hq₁S, hq₁e₁⟩ := hmin.1.2 e₁ he₁C
  have hq₁_card : q₁.card = 2 := hmin.1.1 q₁ hq₁S
  have hq₁_ne_p : q₁ ≠ p := fun h ↦ hpS (h ▸ hq₁S)
  have hq₁_lt : pairFreq C q₁ < pairFreq C p := hstrict e₁ he₁C hpe₁ q₁ hq₁_card hq₁e₁ hq₁_ne_p
  have hq₁_pos : 1 ≤ pairFreq C q₁ :=
    Finset.card_pos.mpr ⟨e₁, Finset.mem_filter.mpr ⟨he₁C, hq₁e₁⟩⟩
  have hfreq_eq_two : pairFreq C p = 2 := by omega
  have hq₁_eq_one : pairFreq C q₁ = 1 := by omega
  have hq₁_unique : ∀ e ∈ C, q₁ ⊆ e → e = e₁ := by
    intro e heC hq₁e
    have hsub : {e, e₁} ⊆ C.filter (fun f ↦ q₁ ⊆ f) := by
      intro f hf
      simp only [Finset.mem_insert, Finset.mem_singleton] at hf
      rcases hf with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨heC, hq₁e⟩
      · exact Finset.mem_filter.mpr ⟨he₁C, hq₁e₁⟩
    have hcard_le : ({e, e₁} : Finset (Finset ι)).card ≤ pairFreq C q₁ := Finset.card_le_card hsub
    rw [hq₁_eq_one] at hcard_le
    by_contra hne
    rw [Finset.card_pair hne] at hcard_le
    omega
  have hex_e₂ : ∃ e₂ ∈ C, p ⊆ e₂ ∧ e₂ ≠ e₁ := by
    by_contra! hall
    have hsub : C.filter (fun f ↦ p ⊆ f) ⊆ {e₁} := by
      intro f hf
      have hf' := Finset.mem_filter.mp hf
      exact Finset.mem_singleton.mpr (hall f hf'.1 hf'.2)
    have hle : pairFreq C p ≤ ({e₁} : Finset (Finset ι)).card := Finset.card_le_card hsub
    rw [Finset.card_singleton] at hle
    omega
  obtain ⟨e₂, he₂C, hpe₂, he₂_ne_e₁⟩ := hex_e₂
  obtain ⟨q₂, hq₂S, hq₂e₂⟩ := hmin.1.2 e₂ he₂C
  have hq₂_card : q₂.card = 2 := hmin.1.1 q₂ hq₂S
  have hq₂_ne_p : q₂ ≠ p := fun h ↦ hpS (h ▸ hq₂S)
  have hq₂_lt : pairFreq C q₂ < pairFreq C p := hstrict e₂ he₂C hpe₂ q₂ hq₂_card hq₂e₂ hq₂_ne_p
  have hq₂_pos : 1 ≤ pairFreq C q₂ :=
    Finset.card_pos.mpr ⟨e₂, Finset.mem_filter.mpr ⟨he₂C, hq₂e₂⟩⟩
  have hq₂_eq_one : pairFreq C q₂ = 1 := by omega
  have hq₂_unique : ∀ e ∈ C, q₂ ⊆ e → e = e₂ := by
    intro e heC hq₂e
    have hsub : {e, e₂} ⊆ C.filter (fun f ↦ q₂ ⊆ f) := by
      intro f hf
      simp only [Finset.mem_insert, Finset.mem_singleton] at hf
      rcases hf with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨heC, hq₂e⟩
      · exact Finset.mem_filter.mpr ⟨he₂C, hq₂e₂⟩
    have hcard_le : ({e, e₂} : Finset (Finset ι)).card ≤ pairFreq C q₂ := Finset.card_le_card hsub
    rw [hq₂_eq_one] at hcard_le
    by_contra hne
    rw [Finset.card_pair hne] at hcard_le
    omega
  have hq₁_ne_q₂ : q₁ ≠ q₂ := fun h ↦ he₂_ne_e₁ (hq₁_unique e₂ he₂C (h ▸ hq₂e₂))
  let S' : Finset (Finset ι) := insert p ((S.erase q₁).erase q₂)
  have hS'_cover : IsPairCover C S' := by
    refine ⟨?_, ?_⟩
    · intro r hr
      simp only [S', Finset.mem_insert, Finset.mem_erase] at hr
      rcases hr with rfl | ⟨_, _, hrS⟩
      · exact hp_card
      · exact hmin.1.1 r hrS
    · intro e heC
      by_cases hee₁ : e = e₁
      · subst hee₁
        exact ⟨p, Finset.mem_insert_self p _, hpe₁⟩
      · by_cases hee₂ : e = e₂
        · subst hee₂
          exact ⟨p, Finset.mem_insert_self p _, hpe₂⟩
        · obtain ⟨r, hrS, hre⟩ := hmin.1.2 e heC
          have hr_ne_q₁ : r ≠ q₁ := fun h ↦ hee₁ (hq₁_unique e heC (h ▸ hre))
          have hr_ne_q₂ : r ≠ q₂ := fun h ↦ hee₂ (hq₂_unique e heC (h ▸ hre))
          refine ⟨r, ?_, hre⟩
          simp only [S', Finset.mem_insert, Finset.mem_erase]
          exact Or.inr ⟨hr_ne_q₂, hr_ne_q₁, hrS⟩
  have hS'_card : S'.card < S.card := by
    have hq₂_mem : q₂ ∈ S.erase q₁ := Finset.mem_erase.mpr ⟨hq₁_ne_q₂.symm, hq₂S⟩
    have hc1 : (S.erase q₁).card + 1 = S.card := Finset.card_erase_add_one hq₁S
    have hc2 : ((S.erase q₁).erase q₂).card + 1 = (S.erase q₁).card :=
      Finset.card_erase_add_one hq₂_mem
    have hp_not : p ∉ (S.erase q₁).erase q₂ := by
      simp only [Finset.mem_erase, not_and]
      intro _ _ hpS'
      exact hpS hpS'
    rw [Finset.card_insert_of_notMem hp_not]
    omega
  exact Nat.not_lt_of_ge (hmin.2 S' hS'_cover) hS'_card

/-- Worked example of Lemma 1 from Section 3 (lines 201–202 of `arXiv:2107.11695`):
six cubic terms `{1,2,3}, {1,2,4}, {1,2,5}, {1,2,6}, {2,3,7}, {2,3,8}` on `Fin 8`. -/
def lemma1ExampleTriples : Finset (Finset (Fin 8)) :=
  {{0, 1, 2}, {0, 1, 3}, {0, 1, 4}, {0, 1, 5}, {1, 2, 6}, {1, 2, 7}}

private lemma pair_subset_triple_cases {a b c : Fin 8} {q : Finset (Fin 8)}
    (hq_card : q.card = 2) (hq_sub : q ⊆ {a, b, c}) :
    q = {a, b} ∨ q = {a, c} ∨ q = {b, c} := by
  obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hq_card
  have hx : x = a ∨ x = b ∨ x = c := by simpa using hq_sub (Finset.mem_insert_self x {y})
  have hy : y = a ∨ y = b ∨ y = c := by
    simpa using hq_sub (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
  · exact False.elim (hxy rfl)
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · left; exact Finset.pair_comm x y
  · exact False.elim (hxy rfl)
  · exact Or.inr (Or.inr rfl)
  · right; left; exact Finset.pair_comm x y
  · right; right; exact Finset.pair_comm x y
  · exact False.elim (hxy rfl)

/-- Verification of the frequency counts `f(x_1 x_2) = 4`, `f(x_1 x_3) = 1`, `f(x_2 x_3) = 3`,
strict dominance of `{1, 2}`, and optimality of the 2-variable cover `{{1, 2}, {2, 3}}` in the
Section 3 worked example. -/
theorem lemma1Example_frequencies_and_optimal_cover :
    pairFreq lemma1ExampleTriples {0, 1} = 4 ∧
      pairFreq lemma1ExampleTriples {0, 2} = 1 ∧
      pairFreq lemma1ExampleTriples {1, 2} = 3 ∧
      IsStrictlyDominantPair lemma1ExampleTriples {0, 1} ∧
      IsMinimumPairCover lemma1ExampleTriples {{0, 1}, {1, 2}} := by
  have hf01 : pairFreq lemma1ExampleTriples {0, 1} = 4 := by decide
  have hf02 : pairFreq lemma1ExampleTriples {0, 2} = 1 := by decide
  have hf12 : pairFreq lemma1ExampleTriples {1, 2} = 3 := by decide
  refine ⟨hf01, hf02, hf12, ?_, ?_⟩
  · refine ⟨by decide, ⟨{0, 1, 2}, by decide, by decide⟩, ?_⟩
    intro e he hsub q hq_card hq_sub hq_ne
    simp only [lemma1ExampleTriples, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl
    · rcases pair_subset_triple_cases hq_card hq_sub with rfl | rfl | rfl
      · exact False.elim (hq_ne rfl)
      · rw [hf02, hf01]; omega
      · rw [hf12, hf01]; omega
    · rcases pair_subset_triple_cases hq_card hq_sub with rfl | rfl | rfl
      · exact False.elim (hq_ne rfl)
      · have hf03 : pairFreq lemma1ExampleTriples {0, 3} = 1 := by decide
        rw [hf03, hf01]; omega
      · have hf13 : pairFreq lemma1ExampleTriples {1, 3} = 1 := by decide
        rw [hf13, hf01]; omega
    · rcases pair_subset_triple_cases hq_card hq_sub with rfl | rfl | rfl
      · exact False.elim (hq_ne rfl)
      · have hf04 : pairFreq lemma1ExampleTriples {0, 4} = 1 := by decide
        rw [hf04, hf01]; omega
      · have hf14 : pairFreq lemma1ExampleTriples {1, 4} = 1 := by decide
        rw [hf14, hf01]; omega
    · rcases pair_subset_triple_cases hq_card hq_sub with rfl | rfl | rfl
      · exact False.elim (hq_ne rfl)
      · have hf05 : pairFreq lemma1ExampleTriples {0, 5} = 1 := by decide
        rw [hf05, hf01]; omega
      · have hf15 : pairFreq lemma1ExampleTriples {1, 5} = 1 := by decide
        rw [hf15, hf01]; omega
    · exfalso; revert hsub; decide
    · exfalso; revert hsub; decide
  · refine ⟨⟨?_, ?_⟩, fun S' hS' ↦ ?_⟩
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl <;> decide
    · intro e he
      simp only [lemma1ExampleTriples, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨{0, 1}, by simp, by decide⟩
      · exact ⟨{0, 1}, by simp, by decide⟩
      · exact ⟨{0, 1}, by simp, by decide⟩
      · exact ⟨{0, 1}, by simp, by decide⟩
      · exact ⟨{1, 2}, by simp, by decide⟩
      · exact ⟨{1, 2}, by simp, by decide⟩
    · obtain ⟨p₁, hp₁S', hp₁⟩ := hS'.2 {0, 1, 3} (by decide)
      obtain ⟨p₂, hp₂S', hp₂⟩ := hS'.2 {1, 2, 6} (by decide)
      have hp₁_ne_p₂ : p₁ ≠ p₂ := by
        rcases pair_subset_triple_cases (hS'.1 p₁ hp₁S') hp₁ with rfl | rfl | rfl <;>
          rcases pair_subset_triple_cases (hS'.1 p₂ hp₂S') hp₂ with rfl | rfl | rfl <;>
          decide
      have hsub : {p₁, p₂} ⊆ S' := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have hle := Finset.card_le_card hsub
      rw [Finset.card_pair hp₁_ne_p₂] at hle
      exact hle

/-- Six-triple instance `{1,2,3}, {1,2,4}, {1,2,5}, {1,3,6}, {1,4,7}, {1,5,8}` on `Fin 8` where
`{1, 2}` has frequency `3` and strictly dominates all competing pairs in `{1,2,3}, {1,2,4},
{1,2,5}`, yet `{1, 2}` is excluded from the unique minimum pair-cover `{{1,3}, {1,4}, {1,5}}`. -/
def lemma1CounterTriples : Finset (Finset (Fin 8)) :=
  {{0, 1, 2}, {0, 1, 3}, {0, 1, 4}, {0, 2, 5}, {0, 3, 6}, {0, 4, 7}}

/-- Counterexample to Lemma 1 for `pairFreq C p = 3`: `{0, 1}` satisfies the strict dominance
hypothesis, `{{0, 2}, {0, 3}, {0, 4}}` is a valid pair-cover of size `3`, and every pair-cover
containing `{0, 1}` requires at least `4` auxiliary variables. -/
theorem lemma1Counterexample_not_mem_optimal :
    pairFreq lemma1CounterTriples {0, 1} = 3 ∧
      IsStrictlyDominantPair lemma1CounterTriples {0, 1} ∧
      IsPairCover lemma1CounterTriples {{0, 2}, {0, 3}, {0, 4}} ∧
      ({{0, 2}, {0, 3}, {0, 4}} : Finset (Finset (Fin 8))).card = 3 ∧
      ∀ S : Finset (Finset (Fin 8)),
        IsPairCover lemma1CounterTriples S → {0, 1} ∈ S → 4 ≤ S.card := by
  have hf01 : pairFreq lemma1CounterTriples {0, 1} = 3 := by decide
  refine ⟨hf01, ?_, ⟨?_, ?_⟩, by decide, ?_⟩
  · refine ⟨by decide, ⟨{0, 1, 2}, by decide, by decide⟩, ?_⟩
    intro e he hsub q hq_card hq_sub hq_ne
    simp only [lemma1CounterTriples, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl
    · rcases pair_subset_triple_cases hq_card hq_sub with rfl | rfl | rfl
      · exact False.elim (hq_ne rfl)
      · have hf02 : pairFreq lemma1CounterTriples {0, 2} = 2 := by decide
        rw [hf02, hf01]; omega
      · have hf12 : pairFreq lemma1CounterTriples {1, 2} = 1 := by decide
        rw [hf12, hf01]; omega
    · rcases pair_subset_triple_cases hq_card hq_sub with rfl | rfl | rfl
      · exact False.elim (hq_ne rfl)
      · have hf03 : pairFreq lemma1CounterTriples {0, 3} = 2 := by decide
        rw [hf03, hf01]; omega
      · have hf13 : pairFreq lemma1CounterTriples {1, 3} = 1 := by decide
        rw [hf13, hf01]; omega
    · rcases pair_subset_triple_cases hq_card hq_sub with rfl | rfl | rfl
      · exact False.elim (hq_ne rfl)
      · have hf04 : pairFreq lemma1CounterTriples {0, 4} = 2 := by decide
        rw [hf04, hf01]; omega
      · have hf14 : pairFreq lemma1CounterTriples {1, 4} = 1 := by decide
        rw [hf14, hf01]; omega
    · exfalso; revert hsub; decide
    · exfalso; revert hsub; decide
    · exfalso; revert hsub; decide
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> decide
  · intro e he
    simp only [lemma1CounterTriples, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨{0, 2}, by simp, by decide⟩
    · exact ⟨{0, 3}, by simp, by decide⟩
    · exact ⟨{0, 4}, by simp, by decide⟩
    · exact ⟨{0, 2}, by simp, by decide⟩
    · exact ⟨{0, 3}, by simp, by decide⟩
    · exact ⟨{0, 4}, by simp, by decide⟩
  · intro S hS h01
    obtain ⟨q₁, hq₁S, hq₁⟩ := hS.2 {0, 2, 5} (by decide)
    obtain ⟨q₂, hq₂S, hq₂⟩ := hS.2 {0, 3, 6} (by decide)
    obtain ⟨q₃, hq₃S, hq₃⟩ := hS.2 {0, 4, 7} (by decide)
    have hq₁c : q₁.card = 2 := hS.1 q₁ hq₁S
    have hq₂c : q₂.card = 2 := hS.1 q₂ hq₂S
    have hq₃c : q₃.card = 2 := hS.1 q₃ hq₃S
    have hd01_1 : ({0, 1} : Finset (Fin 8)) ≠ q₁ := by
      rcases pair_subset_triple_cases hq₁c hq₁ with rfl | rfl | rfl <;> decide
    have hd01_2 : ({0, 1} : Finset (Fin 8)) ≠ q₂ := by
      rcases pair_subset_triple_cases hq₂c hq₂ with rfl | rfl | rfl <;> decide
    have hd01_3 : ({0, 1} : Finset (Fin 8)) ≠ q₃ := by
      rcases pair_subset_triple_cases hq₃c hq₃ with rfl | rfl | rfl <;> decide
    have hd12 : q₁ ≠ q₂ := by
      rcases pair_subset_triple_cases hq₁c hq₁ with rfl | rfl | rfl <;>
        rcases pair_subset_triple_cases hq₂c hq₂ with rfl | rfl | rfl <;> decide
    have hd13 : q₁ ≠ q₃ := by
      rcases pair_subset_triple_cases hq₁c hq₁ with rfl | rfl | rfl <;>
        rcases pair_subset_triple_cases hq₃c hq₃ with rfl | rfl | rfl <;> decide
    have hd23 : q₂ ≠ q₃ := by
      rcases pair_subset_triple_cases hq₂c hq₂ with rfl | rfl | rfl <;>
        rcases pair_subset_triple_cases hq₃c hq₃ with rfl | rfl | rfl <;> decide
    have hsub : ({{0, 1}, q₁, q₂, q₃} : Finset (Finset (Fin 8))) ⊆ S := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
    have hle := Finset.card_le_card hsub
    have hcard4 : ({{0, 1}, q₁, q₂, q₃} : Finset (Finset (Fin 8))).card = 4 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hd23]
      · simp [hd12, hd13]
      · simp [hd01_1, hd01_2, hd01_3]
    omega

end PairCoverDominance

end Papers.arxiv_2107_11695
