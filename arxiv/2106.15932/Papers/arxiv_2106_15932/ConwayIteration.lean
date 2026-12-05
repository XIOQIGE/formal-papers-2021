module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radu Mardare, Prakash Panangaden, Gordon
   Plotkin, "Fixed-Points for Quantitative Equational Logics", arXiv:2106.15932,
   https://arxiv.org/abs/2106.15932. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_15932.FixedPointSemantics

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Basic.NNReal.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Quantitative Conway and Iteration Theories

Formalization of Section 6 (`Quantitative Fixed-Point Theories`, `main.tex:1318-1504`) of
Radu Mardare, Prakash Panangaden, and Gordon Plotkin,
*"Fixed-Points for Quantitative Equational Logics"* (`arXiv:2106.15932`).

## Main definitions

* `Papers.arxiv_2106_15932.spliceSlot`, `spliceTerm1`, and `spliceParams`:
  operadic splicing of `f : n + 1` and `g : m + 1` at active slot `i + j` with merged parameter
  tuple of length `n + m`.
* `Papers.arxiv_2106_15932.OverlapCounterOp` and `overlapCounterSig`: two-symbol binary Banach
  signature witnessing the Case-2 disproof of `Lemma ovelap-mu`.

## Main results

* `Papers.arxiv_2106_15932.dinaturality_iterate_close`: `Lemma l5` (`main.tex:1335-1342`),
  iterates of `f(g(·))` and `f` applied to iterates of `g(f(·))` are arbitrarily close in `U^μ`.
* `Papers.arxiv_2106_15932.quantitative_dinaturality`: `Theorem dinaturality`
  (`main.tex:1360-1366`), `⊢ μ y_j. f(g(y_j)) =_0 f(μ x_i. g(f(x_i))) ∈ U^μ`.
* `Papers.arxiv_2106_15932.quantitative_diagonal`: `Theorem diagonal` (`main.tex:1387-1393`),
  `⊢ μ x_i. f(x_i, x_i) =_0 μ x_j. μ x_i. f(x_i, x_j) ∈ U^μ`.
* `Papers.arxiv_2106_15932.limit_commute_nested`: true limit-commutation lemma
  (`main.tex:1440-1447`).
* `Papers.arxiv_2106_15932.ovelap_mu_counterexample` and `ovelap_mu_nonvacuity_witness`:
  Case-2 disproof (with a non-degenerate continuum complete model witness) showing that
  `Lemma ovelap-mu` (`main.tex:1425-1450`) is false as stated (`LHS = 1/2 ≠ 1/3 = RHS` on `[0, 1]`
  with strictly positive coefficients `a_i = 1/4, a_j = 1/2, b_u = 1/4, b_v = 1/2`).
* `Papers.arxiv_2106_15932.quantitative_amalgamation`: `Theorem amalgamation`
  (`main.tex:1455-1465`), proved in full for all `n : ℕ` directly in `U^μ` without `ovelap-mu`.
-/

public section

namespace Papers.arxiv_2106_15932

open scoped NNReal

universe u v

/-! ### Section 6.1: Operadic parameter splicing, `Lemma l5`, and `Theorem dinaturality` -/

/-- Active spliced slot `spliceIdx i j` typed explicitly in `Fin ((n + m) + 1)`. -/
@[expose]
public def spliceSlot {n m : ℕ} (i : Fin (n + 1)) (j : Fin (m + 1)) : Fin ((n + m) + 1) :=
  spliceIdx (n := n) (m := m + 1) i j

/-- Operadic splice `spliceTerm f i g` typed explicitly as a `((n + m) + 1)`-ary term. -/
@[expose]
public def spliceTerm1 {Ω : Signature.{u}} {n m : ℕ}
    (f : Term Ω (Fin (n + 1))) (i : Fin (n + 1)) (g : Term Ω (Fin (m + 1))) :
    Term Ω (Fin ((n + m) + 1)) :=
  spliceTerm (n := n) (m := m + 1) f i g

/-- Merge parameter tuples `paramsF : Fin n → α` and `paramsG : Fin m → α` into a single
`Fin (n + m)`-indexed tuple matching `spliceTerm1 f i g` with active slot `spliceSlot i j`
omitted. -/
@[expose]
public def spliceParams {α : Type*} {n m : ℕ} (i : Fin (n + 1)) (j : Fin (m + 1))
    (paramsF : Fin n → α) (paramsG : Fin m → α) : Fin (n + m) → α :=
  fun k ↦
    match h : (spliceEquiv i (m + 1)).symm ((spliceSlot i j).succAbove k) with
    | Sum.inl r => paramsF r
    | Sum.inr l =>
        have hlj : l ≠ j := by
          intro hEq
          have h1 := congrArg (spliceEquiv i (m + 1)) h
          rw [Equiv.apply_symm_apply, hEq] at h1
          exact Fin.succAbove_ne (spliceSlot i j) k h1
        if hlt : l.val < j.val then paramsG ⟨l.val, by omega⟩
        else paramsG ⟨l.val - 1, by
          have hne : l.val ≠ j.val := fun hv ↦ hlj (Fin.ext hv)
          omega⟩

private theorem insertNth_spliceParams_eq {α : Type*} {n m : ℕ} (i : Fin (n + 1))
    (j : Fin (m + 1)) (paramsF : Fin n → α) (paramsG : Fin m → α) (u : α) :
    ∀ k : Fin ((n + m) + 1),
      Fin.insertNth (α := fun _ ↦ α) (spliceSlot i j) u (spliceParams i j paramsF paramsG) k =
        match (spliceEquiv i (m + 1)).symm k with
        | Sum.inl r => paramsF r
        | Sum.inr l => Fin.insertNth (α := fun _ ↦ α) j u paramsG l := by
  intro k
  refine Fin.succAboveCases (spliceSlot i j) ?_ ?_ k
  · rw [Fin.insertNth_apply_same]
    change u = match (spliceEquiv i (m + 1)).symm (spliceEquiv i (m + 1) (Sum.inr j)) with
      | Sum.inl r => paramsF r
      | Sum.inr l => Fin.insertNth (α := fun _ ↦ α) j u paramsG l
    rw [Equiv.symm_apply_apply]
    simp
  · intro r
    simp only [Fin.insertNth_apply_succAbove, spliceParams]
    split
    · rename_i r' hEq
      simp [hEq]
    · rename_i l hEq
      simp only [hEq]
      have hlj : l ≠ j := by
        intro hljEq
        have h1 := congrArg (spliceEquiv i (m + 1)) hEq
        rw [Equiv.apply_symm_apply, hljEq] at h1
        exact Fin.succAbove_ne (spliceSlot i j) r h1
      have hne : l.val ≠ j.val := fun hv ↦ hlj (Fin.ext hv)
      split_ifs with hlt
      · have hEq' : j.succAbove ⟨l.val, by omega⟩ = l := by
          apply Fin.ext
          simp only [Fin.succAbove]
          split_ifs with hlt'
          · rfl
          · simp only [Fin.lt_def, Fin.val_castSucc] at hlt'
            omega
        conv_rhs => rw [← hEq']
        simp
      · have hEq' : j.succAbove ⟨l.val - 1, by omega⟩ = l := by
          apply Fin.ext
          simp only [Fin.succAbove]
          split_ifs with hlt'
          · simp only [Fin.lt_def, Fin.val_castSucc] at hlt'
            omega
          · simp only [Fin.val_succ]
            omega
        conv_rhs => rw [← hEq']
        simp

/-- Substituting `u` into slot `spliceSlot i j` of `spliceTerm1 f i g` with merged parameters
`spliceParams i j paramsF paramsG` yields `f(paramsF[g(paramsG[u/j])/i])`. -/
public theorem subst_spliceTerm1_insertNth {Ω : Signature.{u}} {X : Type v} {n m : ℕ}
    (f : Term Ω (Fin (n + 1))) (i : Fin (n + 1)) (g : Term Ω (Fin (m + 1))) (j : Fin (m + 1))
    (paramsF : Fin n → Term Ω X) (paramsG : Fin m → Term Ω X) (u : Term Ω X) :
    (spliceTerm1 f i g).subst
        (Fin.insertNth (α := fun _ ↦ Term Ω X) (spliceSlot i j) u
          (spliceParams i j paramsF paramsG)) =
      f.subst (Fin.insertNth (α := fun _ ↦ Term Ω X) i
        (g.subst (Fin.insertNth (α := fun _ ↦ Term Ω X) j u paramsG)) paramsF) := by
  change (f.subst (Fin.insertNth (α := fun _ ↦ Term Ω (Fin ((n + m) + 1))) i
      (g.subst fun l ↦ Term.var (spliceEquiv i (m + 1) (Sum.inr l)))
      (fun r ↦ Term.var (spliceEquiv i (m + 1) (Sum.inl r))))).subst _ = _
  rw [Term.subst_comp]
  congr 1
  funext k
  refine Fin.succAboveCases i ?_ ?_ k
  · simp only [Fin.insertNth_apply_same, Term.subst_comp]
    congr 1
    funext l
    rw [Term.subst_var, insertNth_spliceParams_eq]
    change (match (spliceEquiv i (m + 1)).symm (spliceEquiv i (m + 1) (Sum.inr l)) with
      | Sum.inl r => paramsF r
      | Sum.inr l' => Fin.insertNth (α := fun _ ↦ Term Ω X) j u paramsG l') = _
    rw [Equiv.symm_apply_apply]
  · intro r
    simp only [Fin.insertNth_apply_succAbove, Term.subst_var, insertNth_spliceParams_eq,
      Equiv.symm_apply_apply]

/-- Quantitative iteration bound underlying `Lemma l5`: for any `k : ℕ`,
`⊢ [f(g(·))]^k(s) =_{(a * b)^k} f([g(f(·))]^k(s)) ∈ U^μ`. -/
public theorem dinaturality_iterate_rate {Ω : BanachSignature.{u}} {X : Type v}
    (U : Set (Judgement (Term Ω.toSignature X))) {n m : ℕ}
    (f : Term (MuSig Ω).toSignature (Fin (n + 1))) (i : Fin (n + 1))
    (g : Term (MuSig Ω).toSignature (Fin (m + 1))) (j : Fin (m + 1))
    (paramsF : Fin n → Term (MuSig Ω).toSignature X)
    (paramsG : Fin m → Term (MuSig Ω).toSignature X)
    (s : Term (MuSig Ω).toSignature X) (k : ℕ) :
    let a : ℝ≥0 := ⟨(termPattern f).coeffMax i, (termPattern f).coeffMax_nonneg i⟩
    let b : ℝ≥0 := ⟨(termPattern g).coeffMax j, (termPattern g).coeffMax_nonneg j⟩
    Judgement.uncond
      ⟨iterSlot (spliceTerm1 f i g) (spliceSlot i j) (spliceParams i j paramsF paramsG) s k,
       f.subst (Fin.insertNth (α := fun _ ↦ _) i
         (iterSlot (spliceTerm1 g j f) (spliceSlot j i) (spliceParams j i paramsG paramsF) s k)
         paramsF),
       (a * b) ^ k⟩ ∈ fixedPointClosure U := by
  intro a b
  induction k with
  | zero =>
    simpa [iterSlot_zero] using
      oneBound_mem_fixedPointClosure U s (f.subst (Fin.insertNth (α := fun _ ↦ _) i s paramsF))
  | succ k ih =>
    have hG := slot_contraction_of_banach (isQETheory_fixedPointClosure U) j
      (banach_muTerm_mem U g) paramsG ih
    have hFG := slot_contraction_of_banach (isQETheory_fixedPointClosure U) i
      (banach_muTerm_mem U f) paramsF hG
    have hL : iterSlot (spliceTerm1 f i g) (spliceSlot i j) (spliceParams i j paramsF paramsG) s
        (k + 1) =
        f.subst (Fin.insertNth (α := fun _ ↦ _) i
          (g.subst (Fin.insertNth (α := fun _ ↦ _) j
            (iterSlot (spliceTerm1 f i g) (spliceSlot i j) (spliceParams i j paramsF paramsG) s k)
            paramsG))
          paramsF) := by
      rw [iterSlot_succ, subst_spliceTerm1_insertNth]
    have hR : iterSlot (spliceTerm1 g j f) (spliceSlot j i) (spliceParams j i paramsG paramsF) s
        (k + 1) =
        g.subst (Fin.insertNth (α := fun _ ↦ _) j
          (f.subst (Fin.insertNth (α := fun _ ↦ _) i
            (iterSlot (spliceTerm1 g j f) (spliceSlot j i) (spliceParams j i paramsG paramsF) s k)
            paramsF))
          paramsG) := by
      rw [iterSlot_succ, subst_spliceTerm1_insertNth]
    have hpow : a * (b * (a * b) ^ k) = (a * b) ^ (k + 1) := by ring
    change ⟨∅, Set.countable_empty, ⟨_, _, (a * b) ^ (k + 1)⟩⟩ ∈ fixedPointClosure U
    rw [hL, hR, ← hpow]
    exact hFG

/-- **Lemma `l5`** (`main.tex:1335-1342`): whenever `a * b < 1` (in particular whenever `f ▷ i`
and `g ▷ j`), for every `ε > 0` there exists `N` such that for all `r`,
`⊢ [f(g(·))]^{N+r}(s) =_ε f([g(f(·))]^{N+r}(s)) ∈ U^μ`. -/
public theorem dinaturality_iterate_close {Ω : BanachSignature.{u}} {X : Type v}
    (U : Set (Judgement (Term Ω.toSignature X))) {n m : ℕ}
    (f : Term (MuSig Ω).toSignature (Fin (n + 1))) (i : Fin (n + 1))
    (g : Term (MuSig Ω).toSignature (Fin (m + 1))) (j : Fin (m + 1))
    (hab : (termPattern f).coeffMax i * (termPattern g).coeffMax j < 1)
    (paramsF : Fin n → Term (MuSig Ω).toSignature X)
    (paramsG : Fin m → Term (MuSig Ω).toSignature X)
    (s : Term (MuSig Ω).toSignature X) {ε : ℝ≥0} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ r : ℕ,
      Judgement.uncond
        ⟨iterSlot (spliceTerm1 f i g) (spliceSlot i j) (spliceParams i j paramsF paramsG) s (N + r),
         f.subst (Fin.insertNth (α := fun _ ↦ _) i
           (iterSlot (spliceTerm1 g j f) (spliceSlot j i) (spliceParams j i paramsG paramsF) s
             (N + r))
           paramsF),
         ε⟩ ∈ fixedPointClosure U := by
  let a : ℝ≥0 := ⟨(termPattern f).coeffMax i, (termPattern f).coeffMax_nonneg i⟩
  let b : ℝ≥0 := ⟨(termPattern g).coeffMax j, (termPattern g).coeffMax_nonneg j⟩
  have hab0 : 0 ≤ ((a * b : ℝ≥0) : ℝ) := (a * b).coe_nonneg
  have hab1 : ((a * b : ℝ≥0) : ℝ) < 1 := hab
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (NNReal.coe_pos.2 hε) hab1
  refine ⟨N, fun r ↦ ?_⟩
  have hrate := dinaturality_iterate_rate U f i g j paramsF paramsG s (N + r)
  refine (isQETheory_fixedPointClosure U).mono ?_ hrate
  rw [← NNReal.coe_le_coe, NNReal.coe_pow]
  have hpow_le : ((a * b : ℝ≥0) : ℝ) ^ (N + r) ≤ ((a * b : ℝ≥0) : ℝ) ^ N :=
    pow_le_pow_of_le_one hab0 hab1.le (Nat.le_add_right N r)
  exact le_trans hpow_le hN.le

/-- **Theorem `dinaturality`** (Quantitative Dinaturality, `main.tex:1360-1366`):
whenever the operadic compositions `f[g/i]` and `g[f/j]` are contractive at the spliced slot
(equivalently `coeffMax f i * coeffMax g j < 1`),
`⊢ (μ y_j. f(g(y_j))) =_0 f(μ x_i. g(f(x_i))) ∈ U^μ`. -/
public theorem quantitative_dinaturality {Ω : BanachSignature.{u}} {X : Type v}
    (U : Set (Judgement (Term Ω.toSignature X))) {n m : ℕ}
    (f : Term (MuSig Ω).toSignature (Fin (n + 1))) (i : Fin (n + 1))
    (g : Term (MuSig Ω).toSignature (Fin (m + 1))) (j : Fin (m + 1))
    (hab : (termPattern f).coeffMax i * (termPattern g).coeffMax j < 1)
    (paramsF : Fin n → Term (MuSig Ω).toSignature X)
    (paramsG : Fin m → Term (MuSig Ω).toSignature X) :
    have hfg : (termPattern (spliceTerm1 f i g)).IsContractive (spliceSlot i j) :=
      (BanachPattern.isContractive_iff_coeffMax_lt_one _ _).2
        (lt_of_le_of_lt (coeffMax_termPattern_spliceTerm_le f i g j) hab)
    have hgf : (termPattern (spliceTerm1 g j f)).IsContractive (spliceSlot j i) :=
      (BanachPattern.isContractive_iff_coeffMax_lt_one _ _).2
        (lt_of_le_of_lt (coeffMax_termPattern_spliceTerm_le g j f i) (by rw [mul_comm]; exact hab))
    Judgement.uncond
      ⟨muTerm (spliceSlot i j) (spliceTerm1 f i g) hfg (spliceParams i j paramsF paramsG),
       f.subst (Fin.insertNth (α := fun _ ↦ _) i
         (muTerm (spliceSlot j i) (spliceTerm1 g j f) hgf (spliceParams j i paramsG paramsF))
         paramsF),
       0⟩ ∈ fixedPointClosure U := by
  intro hfg hgf
  set μFG := muTerm (spliceSlot i j) (spliceTerm1 f i g) hfg (spliceParams i j paramsF paramsG)
  set μGF := muTerm (spliceSlot j i) (spliceTerm1 g j f) hgf (spliceParams j i paramsG paramsF)
  set hV := isQETheory_fixedPointClosure U
  refine hV.cont ∅ Set.countable_empty _ _ 0 fun ε hε ↦ ?_
  have hε3 : (0 : ℝ≥0) < ε / 3 := div_pos hε (by norm_num)
  obtain ⟨N1, hN1⟩ := dinaturality_iterate_close U f i g j hab paramsF paramsG μFG hε3
  obtain ⟨N2, _, hN2⟩ :=
    banach_iter_approx_mu U (spliceTerm1 f i g) (spliceSlot i j) hfg
      (spliceParams i j paramsF paramsG) μFG hε3
  let a : ℝ≥0 := ⟨(termPattern f).coeffMax i, (termPattern f).coeffMax_nonneg i⟩
  have hStep3 : ∃ N3 : ℕ, ∀ r : ℕ,
      Judgement.uncond
        ⟨f.subst (Fin.insertNth (α := fun _ ↦ _) i
            (iterSlot (spliceTerm1 g j f) (spliceSlot j i) (spliceParams j i paramsG paramsF) μFG
              (N3 + r)) paramsF),
         f.subst (Fin.insertNth (α := fun _ ↦ _) i μGF paramsF),
         ε / 3⟩ ∈ fixedPointClosure U := by
    by_cases ha0 : a = 0
    · refine ⟨0, fun r ↦ ?_⟩
      have h1 := oneBound_mem_fixedPointClosure U
        (iterSlot (spliceTerm1 g j f) (spliceSlot j i) (spliceParams j i paramsG paramsF) μFG r) μGF
      have hc := slot_contraction_of_banach hV i (banach_muTerm_mem U f) paramsF h1
      have hle : a * 1 ≤ ε / 3 := by simp [ha0]
      change ⟨∅, Set.countable_empty, _⟩ ∈ fixedPointClosure U
      simpa only [Nat.zero_add] using hV.mono hle hc
    · have ha_pos : 0 < a := pos_iff_ne_zero.2 ha0
      obtain ⟨N3, _, hN3⟩ :=
        banach_iter_approx_mu U (spliceTerm1 g j f) (spliceSlot j i) hgf
          (spliceParams j i paramsG paramsF) μFG (div_pos hε3 ha_pos)
      refine ⟨N3, fun r ↦ ?_⟩
      have hc := slot_contraction_of_banach hV i (banach_muTerm_mem U f) paramsF (hN3 r)
      have hmul : a * (ε / 3 / a) = ε / 3 := mul_div_cancel₀ (ε / 3) ha0
      have hc' : Judgement.uncond
          ⟨f.subst (Fin.insertNth (α := fun _ ↦ _) i
              (iterSlot (spliceTerm1 g j f) (spliceSlot j i) (spliceParams j i paramsG paramsF) μFG
                (N3 + r)) paramsF),
           f.subst (Fin.insertNth (α := fun _ ↦ _) i μGF paramsF),
           a * (ε / 3 / a)⟩ ∈ fixedPointClosure U := hc
      rwa [hmul] at hc'
  obtain ⟨N3, hN3⟩ := hStep3
  let N := max N1 (max N2 N3)
  have h1 : Judgement.uncond
      ⟨iterSlot (spliceTerm1 f i g) (spliceSlot i j) (spliceParams i j paramsF paramsG) μFG N,
       f.subst (Fin.insertNth (α := fun _ ↦ _) i
         (iterSlot (spliceTerm1 g j f) (spliceSlot j i) (spliceParams j i paramsG paramsF) μFG N)
         paramsF),
       ε / 3⟩ ∈ fixedPointClosure U := by
    have hEq : N1 + (N - N1) = N := by omega
    simpa [hEq] using hN1 (N - N1)
  have h2 : Judgement.uncond
      ⟨iterSlot (spliceTerm1 f i g) (spliceSlot i j) (spliceParams i j paramsF paramsG) μFG N,
       μFG, ε / 3⟩ ∈ fixedPointClosure U := by
    have hEq : N2 + (N - N2) = N := by omega
    simpa [hEq] using hN2 (N - N2)
  have h3 : Judgement.uncond
      ⟨f.subst (Fin.insertNth (α := fun _ ↦ _) i
          (iterSlot (spliceTerm1 g j f) (spliceSlot j i) (spliceParams j i paramsG paramsF) μFG N)
          paramsF),
       f.subst (Fin.insertNth (α := fun _ ↦ _) i μGF paramsF),
       ε / 3⟩ ∈ fixedPointClosure U := by
    have hEq : N3 + (N - N3) = N := by omega
    simpa [hEq] using hN3 (N - N3)
  have htri := hV.triang_mem (hV.triang_mem (hV.symm_mem h2) h1) h3
  have hsum : ε / 3 + ε / 3 + ε / 3 = ε := by
    apply NNReal.eq
    push_cast
    ring
  exact hV.mono (le_of_eq hsum) htri

/-! ### `Theorem diagonal` (`main.tex:1387-1393`) -/

private theorem succAbove_comm_of_lt {n : ℕ} {i j : Fin (n + 2)} (hij : i < j) (r : Fin n) :
    j.succAbove ((predOfLt hij).succAbove r) =
      i.succAbove ((BanachPattern.predOfGt hij).succAbove r) := by
  apply Fin.ext
  have hlt : i.val < j.val := hij
  have hi' : (predOfLt hij).val = i.val := by
    have h := congrArg Fin.val (succAbove_predOfLt hij)
    simp only [Fin.succAbove] at h
    split_ifs at h with hlt'
    · simpa [Fin.val_castSucc] using h
    · simp only [Fin.lt_def, Fin.val_castSucc] at hlt'
      simp only [Fin.val_succ] at h
      omega
  have hj' : (BanachPattern.predOfGt hij).val = j.val - 1 := by
    have h := congrArg Fin.val (BanachPattern.succAbove_predOfGt hij)
    simp only [Fin.succAbove] at h
    split_ifs at h with hlt'
    · simp only [Fin.lt_def, Fin.val_castSucc] at hlt'
      simp only [Fin.val_castSucc] at h
      omega
    · simp only [Fin.val_succ] at h
      omega
  simp only [Fin.succAbove]
  split_ifs <;> simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ, hi', hj'] at * <;> omega

private theorem contractArg_insertNth_eq {α : Type*} {n : ℕ} {i j : Fin (n + 2)} (hij : i < j)
    (s : α) (params : Fin n → α) :
    contractArg hij (Fin.insertNth (α := fun _ ↦ α) (predOfLt hij) s params) =
      Fin.insertNth (α := fun _ ↦ α) i s
        (Fin.insertNth (α := fun _ ↦ α) (BanachPattern.predOfGt hij) s params) := by
  funext k
  refine Fin.succAboveCases i ?_ ?_ k
  · rw [Fin.insertNth_apply_same, contractArg_left, Fin.insertNth_apply_same]
  · intro m
    refine Fin.succAboveCases (BanachPattern.predOfGt hij) ?_ ?_ m
    · have hEq : i.succAbove (BanachPattern.predOfGt hij) = j :=
        BanachPattern.succAbove_predOfGt hij
      rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same, hEq, contractArg_self,
        Fin.insertNth_apply_same]
    · intro r
      rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove,
        ← succAbove_comm_of_lt hij r, contractArg_succAbove, Fin.insertNth_apply_succAbove]

/-- **Theorem `diagonal`** (Quantitative Diagonal property, `main.tex:1387-1393`):
for `i < j` and `∀ α ∈ termPattern f, α_i + α_j < 1`,
`⊢ (μ x_i. f(x_i, x_i)) =_0 (μ x_j. μ x_i. f(x_i, x_j)) ∈ U^μ`. -/
public theorem quantitative_diagonal {Ω : BanachSignature.{u}} {X : Type v}
    (U : Set (Judgement (Term Ω.toSignature X))) {n : ℕ}
    (f : Term (MuSig Ω).toSignature (Fin (n + 2))) {i j : Fin (n + 2)} (hij : i < j)
    (hadd : ∀ α ∈ (termPattern f).tuples, α.val i + α.val j < 1)
    (params : Fin n → Term (MuSig Ω).toSignature X) :
    have hdiag : (termPattern (contractTerm f hij)).IsContractive (predOfLt hij) := by
      rw [BanachPattern.isContractive_iff_coeffMax_lt_one, BanachPattern.coeffMax_eq_eval_single,
        eval_termPattern_contractTerm, ← BanachPattern.coeffMax_eq_eval_single,
        ← BanachPattern.isContractive_iff_coeffMax_lt_one]
      exact BanachPattern.isContractive_contract_of_add_lt_one _ hij hadd
    have hci : (termPattern f).IsContractive i := fun α hα ↦ by
      linarith [hadd α hα, α.nonneg j]
    let inner : Term (MuSig Ω).toSignature (Fin (n + 1)) := muTerm i f hci Term.var
    have hcj' : (termPattern inner).IsContractive (BanachPattern.predOfGt hij) := by
      rw [BanachPattern.isContractive_iff_coeffMax_lt_one, BanachPattern.coeffMax_eq_eval_single]
      have hEq : (termPattern inner).eval
            (fun r ↦ if r = BanachPattern.predOfGt hij then (1 : ℝ) else 0) =
          ((termPattern f).mu i hci).eval
            (fun r ↦ if r = BanachPattern.predOfGt hij then (1 : ℝ) else 0) := by
        change (termPattern (Term.app (muOp i f hci) Term.var)).eval _ = _
        simp only [termPattern_app, pattern_muOp, BanachPattern.eval_comp,
          termPattern_var, BanachPattern.eval_singleUnit]
      rw [hEq, ← BanachPattern.coeffMax_eq_eval_single,
        ← BanachPattern.isContractive_iff_coeffMax_lt_one]
      exact BanachPattern.isContractive_mu_of_add_lt_one _ hij hadd
    Judgement.uncond
      ⟨muTerm (predOfLt hij) (contractTerm f hij) hdiag params,
       muTerm (BanachPattern.predOfGt hij) inner hcj' params,
       0⟩ ∈ fixedPointClosure U := by
  intro hdiag hci inner hcj'
  set hV := isQETheory_fixedPointClosure U
  set s := muTerm (predOfLt hij) (contractTerm f hij) hdiag params
  -- Step 1: `⊢ s =_0 f(params[s/i, s/j])`.
  have h1 : Judgement.uncond
      ⟨s, f.subst (Fin.insertNth (α := fun _ ↦ _) i s
            (Fin.insertNth (α := fun _ ↦ _) (BanachPattern.predOfGt hij) s params)), 0⟩ ∈
      fixedPointClosure U := by
    have hunf := parametric_fixed_point_unfold U (contractTerm f hij) (predOfLt hij) hdiag params
    have hEq : (contractTerm f hij).subst (Fin.insertNth (α := fun _ ↦ _) (predOfLt hij) s params) =
        f.subst (Fin.insertNth (α := fun _ ↦ _) i s
          (Fin.insertNth (α := fun _ ↦ _) (BanachPattern.predOfGt hij) s params)) := by
      change (f.subst (contractArg hij Term.var)).subst _ = _
      rw [Term.subst_comp]
      congr 1
      have hfun : (fun k ↦ (contractArg hij Term.var k).subst
            (Fin.insertNth (α := fun _ ↦ _) (predOfLt hij) s params)) =
          contractArg hij (Fin.insertNth (α := fun _ ↦ _) (predOfLt hij) s params) := by
        funext k
        refine Fin.succAboveCases j ?_ ?_ k <;> simp
      rw [hfun, contractArg_insertNth_eq hij s params]
    rwa [hEq] at hunf
  -- Step 2: By uniqueness of `μ i. f`, `⊢ s =_0 (μ i. f)(params[s/j]) = inner(params[s/j])`.
  have h2 : Judgement.uncond
      ⟨s, inner.subst (Fin.insertNth (α := fun _ ↦ _) (BanachPattern.predOfGt hij) s params), 0⟩ ∈
      fixedPointClosure U := by
    have huniq := parametric_fixed_point_unique U f i hci
      (Fin.insertNth (α := fun _ ↦ _) (BanachPattern.predOfGt hij) s params) s
    change ⟨{⟨s, f.subst (Fin.insertNth (α := fun _ ↦ _) i s
        (Fin.insertNth (α := fun _ ↦ _) (BanachPattern.predOfGt hij) s params)), 0⟩},
      Set.countable_singleton _,
      ⟨s, muTerm i f hci
        (Fin.insertNth (α := fun _ ↦ _) (BanachPattern.predOfGt hij) s params), 0⟩⟩ ∈
      fixedPointClosure U at huniq
    have hcut := hV.cut
      ({⟨s, f.subst (Fin.insertNth (α := fun _ ↦ _) i s
          (Fin.insertNth (α := fun _ ↦ _) (BanachPattern.predOfGt hij) s params)), 0⟩} : Set _)
      (Set.countable_singleton _) ∅ Set.countable_empty _ huniq (by rintro _ rfl; exact h1)
    have hEq : inner.subst (Fin.insertNth (α := fun _ ↦ _) (BanachPattern.predOfGt hij) s params) =
        muTerm i f hci (Fin.insertNth (α := fun _ ↦ _) (BanachPattern.predOfGt hij) s params) := by
      change (Term.app (muOp i f hci) Term.var).subst _ = Term.app (muOp i f hci) _
      simp
    change ⟨∅, Set.countable_empty, _⟩ ∈ fixedPointClosure U
    rwa [hEq]
  -- Step 3: By uniqueness of `μ j'. inner`, `⊢ s =_0 (μ j'. inner)(params)`.
  have huniq2 := parametric_fixed_point_unique U inner (BanachPattern.predOfGt hij) hcj' params s
  change ⟨{⟨s, inner.subst (Fin.insertNth (α := fun _ ↦ _) (BanachPattern.predOfGt hij) s params),
      0⟩}, Set.countable_singleton _,
    ⟨s, muTerm (BanachPattern.predOfGt hij) inner hcj' params, 0⟩⟩ ∈ fixedPointClosure U at huniq2
  exact hV.cut
    ({⟨s, inner.subst (Fin.insertNth (α := fun _ ↦ _) (BanachPattern.predOfGt hij) s params), 0⟩} :
      Set _)
    (Set.countable_singleton _) ∅ Set.countable_empty _ huniq2 (by rintro _ rfl; exact h2)

/-! ### Section 6.2: True limit commutation and Case-2 disproof of `Lemma ovelap-mu` -/

/-- True limit-commutation property (`main.tex:1440-1447`): for any QEL theory `U` and convergent
sequences `s_k → s` and `t_r → t`, the iterated limits `lim_k f(s_k, lim_r g(s_k, t_r))` and
`lim_k lim_r f(s_k, g(s_k, t_r))` both converge to `f(s, g(s, t))` and are `0`-equivalent in `U`. -/
public theorem limit_commute_nested {Ω : Signature.{u}} {X : Type v}
    {U : Set (Judgement (Term Ω X))} (hU : IsQETheory U)
    (f g : Term Ω (Fin 2)) (sSeq tSeq : ℕ → Term Ω X) (s t : Term Ω X)
    (hs : IsLimit U sSeq s) (ht : IsLimit U tSeq t)
    (limG : ℕ → Term Ω X)
    (hlimG : ∀ k, IsLimit U (fun r ↦ g.subst ![sSeq k, tSeq r]) (limG k))
    (limFG : ℕ → Term Ω X)
    (hlimFG : ∀ k, IsLimit U (fun r ↦ f.subst ![sSeq k, g.subst ![sSeq k, tSeq r]]) (limFG k)) :
    IsLimit U (fun k ↦ f.subst ![sSeq k, limG k]) (f.subst ![s, g.subst ![s, t]]) ∧
    IsLimit U limFG (f.subst ![s, g.subst ![s, t]]) ∧
    ∀ L₁ L₂ : Term Ω X,
      IsLimit U (fun k ↦ f.subst ![sSeq k, limG k]) L₁ →
      IsLimit U limFG L₂ →
      Judgement.uncond ⟨L₁, L₂, 0⟩ ∈ U := by
  have hPair : ∀ {a₁ a₂ b₁ b₂ : Term Ω X} {ε : ℝ≥0},
      Judgement.uncond ⟨a₁, b₁, ε⟩ ∈ U → Judgement.uncond ⟨a₂, b₂, ε⟩ ∈ U →
      ∀ (h : Term Ω (Fin 2)), Judgement.uncond ⟨h.subst ![a₁, a₂], h.subst ![b₁, b₂], ε⟩ ∈ U := by
    intro a₁ a₂ b₁ b₂ ε h1 h2 h
    refine hU.term_nexp h fun idx ↦ ?_
    fin_cases idx
    · exact h1
    · exact h2
  have hRefl : ∀ (u : Term Ω X) (ε : ℝ≥0), Judgement.uncond ⟨u, u, ε⟩ ∈ U := fun u ε ↦
    hU.mono zero_le (hU.refl_mem ∅ Set.countable_empty u)
  have hlimG_eq : ∀ k, Judgement.uncond ⟨limG k, g.subst ![sSeq k, t], 0⟩ ∈ U := by
    intro k
    have hgt : IsLimit U (fun r ↦ g.subst ![sSeq k, tSeq r]) (g.subst ![sSeq k, t]) := by
      intro ε hε
      obtain ⟨N, hN⟩ := ht ε hε
      exact ⟨N, fun r hr ↦ hPair (hRefl _ ε) (hN r hr) g⟩
    exact limit_unique hU (hlimG k) hgt
  have hlimFG_eq : ∀ k,
      Judgement.uncond ⟨limFG k, f.subst ![sSeq k, g.subst ![sSeq k, t]], 0⟩ ∈ U := by
    intro k
    have hfgt : IsLimit U (fun r ↦ f.subst ![sSeq k, g.subst ![sSeq k, tSeq r]])
        (f.subst ![sSeq k, g.subst ![sSeq k, t]]) := by
      intro ε hε
      obtain ⟨N, hN⟩ := ht ε hε
      exact ⟨N, fun r hr ↦ hPair (hRefl _ ε) (hPair (hRefl _ ε) (hN r hr) g) f⟩
    exact limit_unique hU (hlimFG k) hfgt
  have hMain : IsLimit U (fun k ↦ f.subst ![sSeq k, g.subst ![sSeq k, t]])
      (f.subst ![s, g.subst ![s, t]]) := by
    intro ε hε
    obtain ⟨N, hN⟩ := hs ε hε
    exact ⟨N, fun k hk ↦ hPair (hN k hk) (hPair (hN k hk) (hRefl _ ε) g) f⟩
  have hL1 : IsLimit U (fun k ↦ f.subst ![sSeq k, limG k]) (f.subst ![s, g.subst ![s, t]]) := by
    intro ε hε
    obtain ⟨N, hN⟩ := hMain ε hε
    refine ⟨N, fun k hk ↦ ?_⟩
    have h0 : Judgement.uncond
        ⟨f.subst ![sSeq k, limG k], f.subst ![sSeq k, g.subst ![sSeq k, t]], 0⟩ ∈ U :=
      hPair (hRefl _ 0) (hlimG_eq k) f
    change ⟨∅, Set.countable_empty, _⟩ ∈ U
    simpa using hU.triang_mem h0 (hN k hk)
  have hL2 : IsLimit U limFG (f.subst ![s, g.subst ![s, t]]) := by
    intro ε hε
    obtain ⟨N, hN⟩ := hMain ε hε
    refine ⟨N, fun k hk ↦ ?_⟩
    change ⟨∅, Set.countable_empty, _⟩ ∈ U
    simpa using hU.triang_mem (hlimFG_eq k) (hN k hk)
  refine ⟨hL1, hL2, fun L₁ L₂ h1 h2 ↦ ?_⟩
  have hEq1 := limit_unique hU h1 hL1
  have hEq2 := limit_unique hU h2 hL2
  change ⟨∅, Set.countable_empty, _⟩ ∈ U
  simpa using hU.triang_mem hEq1 (hU.symm_mem hEq2)

/-- Two-symbol binary signature `{f, g}` witnessing the Case-2 disproof of `Lemma ovelap-mu`
(`main.tex:1425-1450`). -/
public inductive OverlapCounterOp : ℕ → Type
  | f : OverlapCounterOp 2
  | g : OverlapCounterOp 2

/-- Sub-probability tuple `⟨1/4, 1/2⟩ ∈ 𝕌_2`. -/
@[expose]
public noncomputable def quarterHalfTuple : SubProbTuple 2 :=
  ⟨![(1 / 4 : ℝ), 1 / 2],
   fun i ↦ by fin_cases i <;> norm_num,
   by simp [Fin.sum_univ_two]; norm_num⟩

/-- Banach signature assigning pattern `{⟨1/4, 1/2⟩}` to both binary symbols `f` and `g`. -/
@[expose]
public noncomputable def overlapCounterSig : BanachSignature.{0} where
  Op := OverlapCounterOp
  pattern {_} op := match op with
    | .f => BanachPattern.singleton quarterHalfTuple
    | .g => BanachPattern.singleton quarterHalfTuple

/-- Complete Banach algebra on `[0, 1]` with `f(x, z) = x/4 + z/2` and `g(x, y) = x/4 + y/2 + 1/4`
witnessing both non-vacuity and the Case-2 disproof of `Lemma ovelap-mu`. -/
private noncomputable def overlapCounterAlgebra : CompleteBanachAlgebra.{0, 0} overlapCounterSig :=
  let I := Set.Icc (0 : ℝ) 1
  have _ : CompleteSpace I := isClosed_Icc.completeSpace_coe
  have _ : Nonempty I := ⟨⟨0, by norm_num, by norm_num⟩⟩
  have hDist : ∀ x y : I, dist x y ≤ 1 := by
    rintro ⟨x, hx0, hx1⟩ ⟨y, hy0, hy1⟩
    change |x - y| ≤ 1
    rw [abs_le]
    constructor <;> linarith
  let interp : ∀ {n : ℕ}, overlapCounterSig.Op n → (Fin n → I) → I
    | _, .f, a =>
        ⟨(a 0 : ℝ) / 4 + (a 1 : ℝ) / 2,
         by linarith [(a 0).2.1, (a 1).2.1],
         by linarith [(a 0).2.2, (a 1).2.2]⟩
    | _, .g, a =>
        ⟨(a 0 : ℝ) / 4 + (a 1 : ℝ) / 2 + 1 / 4,
         by linarith [(a 0).2.1, (a 1).2.1],
         by linarith [(a 0).2.2, (a 1).2.2]⟩
  have hPat : ∀ {n : ℕ} (op : overlapCounterSig.Op n),
      AdmitsBanachPattern (interp op) (overlapCounterSig.pattern op) := by
    intro n op a b
    cases op with
    | f =>
      change |((a 0 : ℝ) / 4 + (a 1 : ℝ) / 2) - ((b 0 : ℝ) / 4 + (b 1 : ℝ) / 2)| ≤
        (BanachPattern.singleton quarterHalfTuple).eval (fun i ↦ dist (a i) (b i))
      rw [BanachPattern.eval_singleton, Fin.sum_univ_two]
      change |((a 0 : ℝ) / 4 + (a 1 : ℝ) / 2) - ((b 0 : ℝ) / 4 + (b 1 : ℝ) / 2)| ≤
        (1 / 4 : ℝ) * |(a 0 : ℝ) - (b 0 : ℝ)| + (1 / 2 : ℝ) * |(a 1 : ℝ) - (b 1 : ℝ)|
      have hEq : ((a 0 : ℝ) / 4 + (a 1 : ℝ) / 2) - ((b 0 : ℝ) / 4 + (b 1 : ℝ) / 2) =
          (1 / 4 : ℝ) * ((a 0 : ℝ) - (b 0 : ℝ)) + (1 / 2 : ℝ) * ((a 1 : ℝ) - (b 1 : ℝ)) := by ring
      rw [hEq]
      calc
        |(1 / 4 : ℝ) * ((a 0 : ℝ) - (b 0 : ℝ)) + (1 / 2 : ℝ) * ((a 1 : ℝ) - (b 1 : ℝ))|
            ≤ |(1 / 4 : ℝ) * ((a 0 : ℝ) - (b 0 : ℝ))| + |(1 / 2 : ℝ) * ((a 1 : ℝ) - (b 1 : ℝ))| :=
              abs_add_le _ _
        _ = (1 / 4 : ℝ) * |(a 0 : ℝ) - (b 0 : ℝ)| + (1 / 2 : ℝ) * |(a 1 : ℝ) - (b 1 : ℝ)| := by
              rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4),
                abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    | g =>
      change |((a 0 : ℝ) / 4 + (a 1 : ℝ) / 2 + 1 / 4) - ((b 0 : ℝ) / 4 + (b 1 : ℝ) / 2 + 1 / 4)| ≤
        (BanachPattern.singleton quarterHalfTuple).eval (fun i ↦ dist (a i) (b i))
      rw [BanachPattern.eval_singleton, Fin.sum_univ_two]
      change |((a 0 : ℝ) / 4 + (a 1 : ℝ) / 2 + 1 / 4) - ((b 0 : ℝ) / 4 + (b 1 : ℝ) / 2 + 1 / 4)| ≤
        (1 / 4 : ℝ) * |(a 0 : ℝ) - (b 0 : ℝ)| + (1 / 2 : ℝ) * |(a 1 : ℝ) - (b 1 : ℝ)|
      have hEq : ((a 0 : ℝ) / 4 + (a 1 : ℝ) / 2 + 1 / 4) -
            ((b 0 : ℝ) / 4 + (b 1 : ℝ) / 2 + 1 / 4) =
          (1 / 4 : ℝ) * ((a 0 : ℝ) - (b 0 : ℝ)) + (1 / 2 : ℝ) * ((a 1 : ℝ) - (b 1 : ℝ)) := by ring
      rw [hEq]
      calc
        |(1 / 4 : ℝ) * ((a 0 : ℝ) - (b 0 : ℝ)) + (1 / 2 : ℝ) * ((a 1 : ℝ) - (b 1 : ℝ))|
            ≤ |(1 / 4 : ℝ) * ((a 0 : ℝ) - (b 0 : ℝ))| + |(1 / 2 : ℝ) * ((a 1 : ℝ) - (b 1 : ℝ))| :=
              abs_add_le _ _
        _ = (1 / 4 : ℝ) * |(a 0 : ℝ) - (b 0 : ℝ)| + (1 / 2 : ℝ) * |(a 1 : ℝ) - (b 1 : ℝ)| := by
              rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4),
                abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  CompleteBanachAlgebra.ofPattern I hDist interp hPat

private theorem overlapCounterAlgebra_models_empty :
    overlapCounterAlgebra.ModelsBase (banachClosure (Ω := overlapCounterSig) (X := ℕ) ∅) := by
  refine QuantAlgebra.models_qeClosure (A := overlapCounterAlgebra.toQuantAlgebra) ?_
  rintro J (hEmpty | (⟨s, t, rfl⟩ | ⟨n, op, s, t, ε, rfl⟩))
  · exact False.elim hEmpty
  · intro _ _; exact overlapCounterAlgebra.dist_le_one _ _
  · intro α hhyps
    let _ : MetricSpace overlapCounterAlgebra.carrier := overlapCounterAlgebra.metricSpace
    have hpat := overlapCounterAlgebra.admitsPattern op
      (fun i ↦ overlapCounterAlgebra.toQuantAlgebra.eval α (s i))
      (fun i ↦ overlapCounterAlgebra.toQuantAlgebra.eval α (t i))
    have hle : ∀ i : Fin n,
        dist (overlapCounterAlgebra.toQuantAlgebra.eval α (s i))
          (overlapCounterAlgebra.toQuantAlgebra.eval α (t i)) ≤ (ε i : ℝ) :=
      fun i ↦ hhyps _ ⟨i, rfl⟩
    change dist (overlapCounterAlgebra.interp op _) (overlapCounterAlgebra.interp op _) ≤
      (banachBound (overlapCounterSig.pattern op) ε : ℝ)
    rw [coe_banachBound]
    exact le_trans hpat ((overlapCounterSig.pattern op).eval_mono hle)

/-- Non-vacuity witness for `ovelap_mu_counterexample`: the continuum complete Banach algebra on
`[0, 1]` models `banachClosure ∅` and has diameter `1`. -/
public theorem ovelap_mu_nonvacuity_witness :
    ∃ A : CompleteBanachAlgebra.{0, 0} overlapCounterSig,
      A.ModelsBase (banachClosure (Ω := overlapCounterSig) (X := ℕ) ∅) ∧
      ∃ x y : A.carrier, A.toQuantAlgebra.distA x y = 1 :=
  ⟨overlapCounterAlgebra, overlapCounterAlgebra_models_empty,
    ⟨0, by norm_num, by norm_num⟩, ⟨1, by norm_num, by norm_num⟩,
    by change |(0 : ℝ) - 1| = 1; norm_num⟩

/-- **Case-2 disproof of `Lemma ovelap-mu` (`main.tex:1425-1450`)**:
over `overlapCounterSig` (`f, g : 2 : {⟨1/4, 1/2⟩}`) and `U = banachClosure ∅`, both standing
inequalities `a_0 (1 - b_1) + b_0 = 3/8 < 1` and `a_0 + 2 a_1 b_1 = 3/4 < 1` hold strictly (with
all four coefficients strictly positive), all fixed points are well-defined, yet
`(∅ ⊢ μ x. f(x, μ y. g(x, y)) =_0 μ x. μ y. f(x, g(x, y))) ∉ U^μ` because in
`overlapCounterAlgebra` on `[0, 1]` the LHS evaluates to `1/2` while the RHS evaluates to `1/3`. -/
public theorem ovelap_mu_counterexample :
    ∃ (fTerm gTerm : Term (MuSig overlapCounterSig).toSignature (Fin 2))
      (hg1 : (termPattern gTerm).IsContractive 1)
      (hlhs : (termPattern
          (fTerm.subst ![Term.var 0, muTerm 1 gTerm hg1 ![Term.var 0]])).IsContractive 0)
      (hfg1 : (termPattern
          (fTerm.subst ![Term.var 0, gTerm.subst ![Term.var 0, Term.var 1]])).IsContractive 1)
      (hrhs : (termPattern (muTerm 1
          (fTerm.subst ![Term.var 0, gTerm.subst ![Term.var 0, Term.var 1]]) hfg1
          ![Term.var 0])).IsContractive 0),
      (termPattern fTerm).coeffMax 0 * (1 - (termPattern gTerm).coeffMax 1) +
        (termPattern gTerm).coeffMax 0 < 1 ∧
      (termPattern fTerm).coeffMax 0 +
        2 * (termPattern fTerm).coeffMax 1 * (termPattern gTerm).coeffMax 1 < 1 ∧
      Judgement.uncond
        ⟨muTerm (X := ℕ) 0 (fTerm.subst ![Term.var 0, muTerm 1 gTerm hg1 ![Term.var 0]]) hlhs
           Fin.elim0,
         muTerm (X := ℕ) 0
           (muTerm 1 (fTerm.subst ![Term.var 0, gTerm.subst ![Term.var 0, Term.var 1]]) hfg1
             ![Term.var 0])
           hrhs Fin.elim0,
         0⟩ ∉ fixedPointClosure (banachClosure (Ω := overlapCounterSig) (X := ℕ) ∅) := by
  let fTerm : Term (MuSig overlapCounterSig).toSignature (Fin 2) :=
    Term.app (liftBaseOp (Ω := overlapCounterSig) OverlapCounterOp.f) Term.var
  let gTerm : Term (MuSig overlapCounterSig).toSignature (Fin 2) :=
    Term.app (liftBaseOp (Ω := overlapCounterSig) OverlapCounterOp.g) Term.var
  have hPatF : ∀ ε : Fin 2 → ℝ, (termPattern fTerm).eval ε =
      (1 / 4 : ℝ) * ε 0 + (1 / 2 : ℝ) * ε 1 := by
    intro ε
    simp only [fTerm, termPattern_app, BanachPattern.eval_comp, termPattern_var,
      BanachPattern.eval_singleUnit]
    change (BanachPattern.singleton quarterHalfTuple).eval ε = _
    rw [BanachPattern.eval_singleton, Fin.sum_univ_two]
    rfl
  have hPatG : ∀ ε : Fin 2 → ℝ, (termPattern gTerm).eval ε =
      (1 / 4 : ℝ) * ε 0 + (1 / 2 : ℝ) * ε 1 := by
    intro ε
    simp only [gTerm, termPattern_app, BanachPattern.eval_comp, termPattern_var,
      BanachPattern.eval_singleUnit]
    change (BanachPattern.singleton quarterHalfTuple).eval ε = _
    rw [BanachPattern.eval_singleton, Fin.sum_univ_two]
    rfl
  have hf0 : (termPattern fTerm).coeffMax 0 = 1 / 4 := by
    rw [BanachPattern.coeffMax_eq_eval_single, hPatF]; norm_num
  have hf1 : (termPattern fTerm).coeffMax 1 = 1 / 2 := by
    rw [BanachPattern.coeffMax_eq_eval_single, hPatF]; norm_num
  have hg0 : (termPattern gTerm).coeffMax 0 = 1 / 4 := by
    rw [BanachPattern.coeffMax_eq_eval_single, hPatG]; norm_num
  have hg1_val : (termPattern gTerm).coeffMax 1 = 1 / 2 := by
    rw [BanachPattern.coeffMax_eq_eval_single, hPatG]; norm_num
  have hg1 : (termPattern gTerm).IsContractive 1 := by
    rw [BanachPattern.isContractive_iff_coeffMax_lt_one, hg1_val]; norm_num
  let lhsBody : Term (MuSig overlapCounterSig).toSignature (Fin 1) :=
    fTerm.subst ![Term.var 0, muTerm 1 gTerm hg1 ![Term.var 0]]
  have hMuG_cm :
      (termPattern (muTerm 1 gTerm hg1 ![Term.var (0 : Fin 1)])).coeffMax 0 ≤ 1 / 2 := by
    rw [BanachPattern.coeffMax_eq_eval_single]
    change (termPattern (Term.app (muOp 1 gTerm hg1) ![Term.var (0 : Fin 1)])).eval _ ≤ _
    simp only [termPattern_app, pattern_muOp, BanachPattern.eval_comp]
    rw [BanachPattern.eval_le_iff]
    intro β hβ
    rcases (BanachPattern.mem_mu_iff (termPattern gTerm) 1 hg1 β).1 hβ with ⟨α, hα, rfl⟩
    have hα0 : α.val 0 ≤ 1 / 4 := hg0 ▸ (termPattern gTerm).le_coeffMax 0 hα
    have hα1 : α.val 1 ≤ 1 / 2 := hg1_val ▸ (termPattern gTerm).le_coeffMax 1 hα
    have h1α : 0 < 1 - α.val 1 := by linarith
    have hdiv : α.val 0 / (1 - α.val 1) ≤ 1 / 2 := by
      rw [div_le_iff₀ h1α]; linarith
    simpa [Fin.sum_univ_one, SubProbTuple.iter_val] using hdiv
  have hlhs : (termPattern lhsBody).IsContractive 0 := by
    rw [BanachPattern.isContractive_iff_coeffMax_lt_one, BanachPattern.coeffMax_eq_eval_single]
    calc
      (termPattern lhsBody).eval (fun j ↦ if j = 0 then 1 else 0)
          ≤ ((termPattern fTerm).comp
              (fun k ↦ termPattern
                (![Term.var (0 : Fin 1), muTerm 1 gTerm hg1 ![Term.var (0 : Fin 1)]] k))).eval
              (fun j ↦ if j = 0 then 1 else 0) := eval_termPattern_subst_le fTerm _ _
      _ = (1 / 4 : ℝ) * 1 +
            (1 / 2 : ℝ) *
              (termPattern (muTerm 1 gTerm hg1 ![Term.var (0 : Fin 1)])).coeffMax 0 := by
            rw [BanachPattern.eval_comp, hPatF]
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
              termPattern_var, BanachPattern.eval_singleUnit, ite_true,
              BanachPattern.coeffMax_eq_eval_single]
      _ ≤ (1 / 4 : ℝ) * 1 + (1 / 2 : ℝ) * (1 / 2 : ℝ) := by
            gcongr
      _ < 1 := by norm_num
  let fgBody : Term (MuSig overlapCounterSig).toSignature (Fin 2) :=
    fTerm.subst ![Term.var 0, gTerm.subst ![Term.var 0, Term.var 1]]
  have hfg_le : ∀ ε : Fin 2 → ℝ,
      (termPattern fgBody).eval ε ≤ (3 / 8 : ℝ) * ε 0 + (1 / 4 : ℝ) * ε 1 := by
    intro ε
    have hgSub : (termPattern (gTerm.subst ![Term.var 0, Term.var 1])).eval ε ≤
        (1 / 4 : ℝ) * ε 0 + (1 / 2 : ℝ) * ε 1 := by
      calc
        (termPattern (gTerm.subst ![Term.var 0, Term.var 1])).eval ε
            ≤ ((termPattern gTerm).comp
                (fun k ↦ termPattern (![Term.var 0, Term.var 1] k))).eval ε :=
              eval_termPattern_subst_le gTerm _ _
        _ = (1 / 4 : ℝ) * ε 0 + (1 / 2 : ℝ) * ε 1 := by
              rw [BanachPattern.eval_comp, hPatG]; simp
    calc
      (termPattern fgBody).eval ε
          ≤ ((termPattern fTerm).comp
              (fun k ↦ termPattern
                (![Term.var 0, gTerm.subst ![Term.var 0, Term.var 1]] k))).eval ε :=
            eval_termPattern_subst_le fTerm _ _
      _ = (1 / 4 : ℝ) * ε 0 +
            (1 / 2 : ℝ) * (termPattern (gTerm.subst ![Term.var 0, Term.var 1])).eval ε := by
            rw [BanachPattern.eval_comp, hPatF]; simp
      _ ≤ (1 / 4 : ℝ) * ε 0 + (1 / 2 : ℝ) * ((1 / 4 : ℝ) * ε 0 + (1 / 2 : ℝ) * ε 1) := by
            linarith
      _ = (3 / 8 : ℝ) * ε 0 + (1 / 4 : ℝ) * ε 1 := by ring
  have hfg0_le : (termPattern fgBody).coeffMax 0 ≤ 3 / 8 := by
    rw [BanachPattern.coeffMax_eq_eval_single]
    simpa using hfg_le (fun j ↦ if j = 0 then 1 else 0)
  have hfg1_le : (termPattern fgBody).coeffMax 1 ≤ 1 / 4 := by
    rw [BanachPattern.coeffMax_eq_eval_single]
    simpa using hfg_le (fun j ↦ if j = 1 then 1 else 0)
  have hfg1 : (termPattern fgBody).IsContractive 1 := by
    rw [BanachPattern.isContractive_iff_coeffMax_lt_one]; linarith
  let rhsBody : Term (MuSig overlapCounterSig).toSignature (Fin 1) :=
    muTerm 1 fgBody hfg1 ![Term.var 0]
  have hrhs : (termPattern rhsBody).IsContractive 0 := by
    rw [BanachPattern.isContractive_iff_coeffMax_lt_one, BanachPattern.coeffMax_eq_eval_single]
    have hle : (termPattern rhsBody).eval (fun j ↦ if j = 0 then 1 else 0) ≤ 1 / 2 := by
      change (termPattern (Term.app (muOp 1 fgBody hfg1) ![Term.var (0 : Fin 1)])).eval _ ≤ _
      simp only [termPattern_app, pattern_muOp, BanachPattern.eval_comp]
      rw [BanachPattern.eval_le_iff]
      intro β hβ
      rcases (BanachPattern.mem_mu_iff (termPattern fgBody) 1 hfg1 β).1 hβ with ⟨α, hα, rfl⟩
      have hα0 : α.val 0 ≤ 3 / 8 := le_trans ((termPattern fgBody).le_coeffMax 0 hα) hfg0_le
      have hα1 : α.val 1 ≤ 1 / 4 := le_trans ((termPattern fgBody).le_coeffMax 1 hα) hfg1_le
      have h1α : 0 < 1 - α.val 1 := by linarith
      have hdiv : α.val 0 / (1 - α.val 1) ≤ 1 / 2 := by
        rw [div_le_iff₀ h1α]; linarith
      simpa [Fin.sum_univ_one, SubProbTuple.iter_val] using hdiv
    linarith
  refine ⟨fTerm, gTerm, hg1, hlhs, hfg1, hrhs, ?_, ?_, ?_⟩
  · rw [hf0, hg0, hg1_val]; norm_num
  · rw [hf0, hf1, hg1_val]; norm_num
  · intro hmem
    let z0 : overlapCounterAlgebra.carrier := ⟨0, by norm_num, by norm_num⟩
    have hsat := fixedPoint_soundness hmem overlapCounterAlgebra overlapCounterAlgebra_models_empty
      (fun _ ↦ z0) (by rintro e he; exact False.elim he)
    have hEvalF : ∀ (a : Fin 2 → overlapCounterAlgebra.carrier),
        (fTerm.eval overlapCounterAlgebra.interpMu a).val =
          (a 0).val / 4 + (a 1).val / 2 := fun a ↦
      congrArg Subtype.val
        (overlapCounterAlgebra.evalMu_liftBase a (Term.app OverlapCounterOp.f Term.var))
    have hEvalG : ∀ (a : Fin 2 → overlapCounterAlgebra.carrier),
        (gTerm.eval overlapCounterAlgebra.interpMu a).val =
          (a 0).val / 4 + (a 1).val / 2 + 1 / 4 := fun a ↦
      congrArg Subtype.val
        (overlapCounterAlgebra.evalMu_liftBase a (Term.app OverlapCounterOp.g Term.var))
    have hEvalMuG : ∀ (x : overlapCounterAlgebra.carrier),
        (overlapCounterAlgebra.evalMu ![x] (muTerm 1 gTerm hg1 ![Term.var 0])).val =
          (x.val + 1) / 2 := by
      intro x
      let y0 : overlapCounterAlgebra.carrier :=
        ⟨(x.val + 1) / 2, by linarith [x.2.1], by linarith [x.2.2]⟩
      have hfix : gTerm.eval overlapCounterAlgebra.interpMu
          (Fin.insertNth (α := fun _ ↦ overlapCounterAlgebra.carrier) 1 y0
            (fun r ↦ overlapCounterAlgebra.evalMu ![x] (![Term.var 0] r))) = y0 := by
        apply Subtype.ext
        rw [hEvalG]
        change x.val / 4 + ((x.val + 1) / 2) / 2 + 1 / 4 = (x.val + 1) / 2
        ring
      have heq := overlapCounterAlgebra.evalMu_muTerm_unique ![x] 1 gTerm hg1 ![Term.var 0] hfix
      exact congrArg Subtype.val heq.symm
    have hEvalLHS :
        (overlapCounterAlgebra.evalMu (fun _ : ℕ ↦ z0)
          (muTerm 0 lhsBody hlhs Fin.elim0)).val = 1 / 2 := by
      let x0 : overlapCounterAlgebra.carrier := ⟨1 / 2, by norm_num, by norm_num⟩
      have hfix : lhsBody.eval overlapCounterAlgebra.interpMu
          (Fin.insertNth (α := fun _ ↦ overlapCounterAlgebra.carrier) 0 x0
            (fun r ↦ overlapCounterAlgebra.evalMu (fun _ : ℕ ↦ z0) (Fin.elim0 r))) = x0 := by
        apply Subtype.ext
        have hIns : Fin.insertNth (α := fun _ ↦ overlapCounterAlgebra.carrier) 0 x0
            (fun r ↦ overlapCounterAlgebra.evalMu (fun _ : ℕ ↦ z0) (Fin.elim0 r)) = ![x0] := by
          funext k; fin_cases k; rfl
        rw [hIns]
        simp only [lhsBody, Term.eval_subst]
        rw [hEvalF]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          Term.eval_var]
        change x0.val / 4 +
            (overlapCounterAlgebra.evalMu ![x0] (muTerm 1 gTerm hg1 ![Term.var 0])).val / 2 =
          x0.val
        rw [hEvalMuG]
        change (1 / 2 : ℝ) / 4 + (((1 / 2 : ℝ) + 1) / 2) / 2 = 1 / 2
        norm_num
      have heq := overlapCounterAlgebra.evalMu_muTerm_unique (fun _ : ℕ ↦ z0) 0 lhsBody hlhs
        Fin.elim0 hfix
      exact congrArg Subtype.val heq.symm
    have hEvalFG : ∀ (a : Fin 2 → overlapCounterAlgebra.carrier),
        (fgBody.eval overlapCounterAlgebra.interpMu a).val =
          3 * (a 0).val / 8 + (a 1).val / 4 + 1 / 8 := by
      intro a
      simp only [fgBody, Term.eval_subst]
      rw [hEvalF]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Term.eval_var, Term.eval_subst]
      rw [hEvalG]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Term.eval_var]
      ring
    have hEvalRhsBody : ∀ (x : overlapCounterAlgebra.carrier),
        (overlapCounterAlgebra.evalMu ![x] rhsBody).val = x.val / 2 + 1 / 6 := by
      intro x
      let y0 : overlapCounterAlgebra.carrier :=
        ⟨x.val / 2 + 1 / 6, by linarith [x.2.1], by linarith [x.2.2]⟩
      have hfix : fgBody.eval overlapCounterAlgebra.interpMu
          (Fin.insertNth (α := fun _ ↦ overlapCounterAlgebra.carrier) 1 y0
            (fun r ↦ overlapCounterAlgebra.evalMu ![x] (![Term.var 0] r))) = y0 := by
        apply Subtype.ext
        rw [hEvalFG]
        change 3 * x.val / 8 + (x.val / 2 + 1 / 6) / 4 + 1 / 8 = x.val / 2 + 1 / 6
        ring
      have heq := overlapCounterAlgebra.evalMu_muTerm_unique ![x] 1 fgBody hfg1 ![Term.var 0] hfix
      exact congrArg Subtype.val heq.symm
    have hEvalRHS :
        (overlapCounterAlgebra.evalMu (fun _ : ℕ ↦ z0)
          (muTerm 0 rhsBody hrhs Fin.elim0)).val = 1 / 3 := by
      let x0 : overlapCounterAlgebra.carrier := ⟨1 / 3, by norm_num, by norm_num⟩
      have hfix : rhsBody.eval overlapCounterAlgebra.interpMu
          (Fin.insertNth (α := fun _ ↦ overlapCounterAlgebra.carrier) 0 x0
            (fun r ↦ overlapCounterAlgebra.evalMu (fun _ : ℕ ↦ z0) (Fin.elim0 r))) = x0 := by
        apply Subtype.ext
        have hIns : Fin.insertNth (α := fun _ ↦ overlapCounterAlgebra.carrier) 0 x0
            (fun r ↦ overlapCounterAlgebra.evalMu (fun _ : ℕ ↦ z0) (Fin.elim0 r)) = ![x0] := by
          funext k; fin_cases k; rfl
        rw [hIns]
        change (overlapCounterAlgebra.evalMu ![x0] rhsBody).val = 1 / 3
        rw [hEvalRhsBody]
        change (1 / 3 : ℝ) / 2 + 1 / 6 = 1 / 3
        norm_num
      have heq := overlapCounterAlgebra.evalMu_muTerm_unique (fun _ : ℕ ↦ z0) 0 rhsBody hrhs
        Fin.elim0 hfix
      exact congrArg Subtype.val heq.symm
    change |(overlapCounterAlgebra.evalMu (fun _ : ℕ ↦ z0)
          (muTerm 0 lhsBody hlhs Fin.elim0)).val -
        (overlapCounterAlgebra.evalMu (fun _ : ℕ ↦ z0)
          (muTerm 0 rhsBody hrhs Fin.elim0)).val| ≤ 0 at hsat
    rw [hEvalLHS, hEvalRHS] at hsat
    norm_num at hsat

/-! ### `Theorem amalgamation` (`main.tex:1455-1465`, proved in full for all `n : ℕ`) -/

/-- **Theorem `amalgamation`** (Quantitative Amalgamation, `main.tex:1455-1465`):
for ALL `n : ℕ`, if `f : Fin n → Term (MuSig Ω) (Fin n)` is a family of `n`-ary terms whose Banach
patterns have coordinate sums `≤ α < 1`, `g : Term (MuSig Ω) (Fin 1)` is contractive,
`⊢ f_i(x, …, x) =_0 g(x) ∈ U^μ` for all `i`, and `s : Fin n → Term (MuSig Ω) X` satisfies
`⊢ s_i =_0 f_i(s_1, …, s_n) ∈ U^μ` for all `i`, then `⊢ s_i =_0 μ x. g(x) ∈ U^μ` for all `i`.
Proved directly in `U^μ` by quantitative contraction induction without relying on `Lemma ovelap-mu`.
-/
public theorem quantitative_amalgamation {Ω : BanachSignature.{u}} {X : Type v}
    (U : Set (Judgement (Term Ω.toSignature X))) {n : ℕ}
    (f : Fin n → Term (MuSig Ω).toSignature (Fin n))
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hsum : ∀ (i : Fin n) (β : SubProbTuple n), β ∈ (termPattern (f i)).tuples →
      ∑ k : Fin n, β.val k ≤ α)
    (g : Term (MuSig Ω).toSignature (Fin 1)) (hg : (termPattern g).IsContractive 0)
    (x : X)
    (hfg : ∀ i : Fin n,
      Judgement.uncond ⟨(f i).subst (fun _ ↦ Term.var x), g.subst (fun _ ↦ Term.var x), 0⟩ ∈
        fixedPointClosure U)
    (s : Fin n → Term (MuSig Ω).toSignature X)
    (hs : ∀ i : Fin n, Judgement.uncond ⟨s i, (f i).subst s, 0⟩ ∈ fixedPointClosure U) :
    ∀ i : Fin n,
      Judgement.uncond ⟨s i, muTerm 0 g hg Fin.elim0, 0⟩ ∈ fixedPointClosure U := by
  set hV := isQETheory_fixedPointClosure U
  set t := muTerm (X := X) 0 g hg Fin.elim0
  let ann : ℝ≥0 := ⟨α, hα0⟩
  have ht_unfold : Judgement.uncond ⟨t, g.subst (fun _ ↦ t), 0⟩ ∈ fixedPointClosure U := by
    have hunf := parametric_fixed_point_unfold U g 0 hg Fin.elim0
    have hIns : Fin.insertNth (α := fun _ ↦ Term (MuSig Ω).toSignature X) 0 t Fin.elim0 =
        fun _ ↦ t := by
      funext k; fin_cases k; rfl
    rwa [hIns] at hunf
  have ht_fi : ∀ i : Fin n,
      Judgement.uncond ⟨(f i).subst (fun _ ↦ t), t, 0⟩ ∈ fixedPointClosure U := by
    intro i
    have hsub := hV.subst _ (hfg i) (fun _ ↦ t)
    have hEq : (Judgement.uncond ⟨(f i).subst (fun _ ↦ Term.var x),
          g.subst (fun _ ↦ Term.var x), 0⟩).subst (fun _ ↦ t) =
        Judgement.uncond ⟨(f i).subst (fun _ ↦ t), g.subst (fun _ ↦ t), 0⟩ := by
      apply Judgement.ext
      · change QEq.map (Term.subst (fun _ ↦ t)) '' ∅ = ∅
        simp
      · change QEq.mk (((f i).subst (fun _ ↦ Term.var x)).subst (fun _ ↦ t))
            ((g.subst (fun _ ↦ Term.var x)).subst (fun _ ↦ t)) 0 =
          QEq.mk ((f i).subst (fun _ ↦ t)) (g.subst (fun _ ↦ t)) 0
        simp [Term.subst_comp]
    rw [hEq] at hsub
    change ⟨∅, Set.countable_empty, _⟩ ∈ fixedPointClosure U
    simpa using hV.triang_mem hsub (hV.symm_mem ht_unfold)
  have hind : ∀ m : ℕ, ∀ i : Fin n,
      Judgement.uncond ⟨s i, t, ann ^ m⟩ ∈ fixedPointClosure U := by
    intro m
    induction m with
    | zero =>
      intro i
      simpa using oneBound_mem_fixedPointClosure U (s i) t
    | succ m ih =>
      intro i
      have hban := banach_muTerm_mem U (f i) (a := s) (b := fun _ ↦ t) (ε := fun _ ↦ ann ^ m) ih
      have hbound : banachBound (termPattern (f i)) (fun _ ↦ ann ^ m) ≤ ann ^ (m + 1) := by
        rw [← NNReal.coe_le_coe, coe_banachBound, NNReal.coe_pow]
        rw [BanachPattern.eval_le_iff]
        intro β hβ
        rw [← Finset.sum_mul, NNReal.coe_pow]
        change (∑ k : Fin n, β.val k) * α ^ m ≤ α ^ (m + 1)
        rw [pow_succ']
        exact mul_le_mul_of_nonneg_right (hsum i β hβ) (pow_nonneg hα0 m)
      have hban' : Judgement.uncond ⟨(f i).subst s, (f i).subst (fun _ ↦ t), ann ^ (m + 1)⟩ ∈
          fixedPointClosure U := hV.mono hbound hban
      have htri := hV.triang_mem (hV.triang_mem (hs i) hban') (ht_fi i)
      change ⟨∅, Set.countable_empty, _⟩ ∈ fixedPointClosure U
      simpa using htri
  intro i
  refine hV.cont ∅ Set.countable_empty (s i) t 0 fun ε hε ↦ ?_
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (NNReal.coe_pos.2 hε) hα1
  refine hV.mono ?_ (hind m i)
  rw [← NNReal.coe_le_coe, NNReal.coe_pow]
  exact hm.le

end Papers.arxiv_2106_15932
