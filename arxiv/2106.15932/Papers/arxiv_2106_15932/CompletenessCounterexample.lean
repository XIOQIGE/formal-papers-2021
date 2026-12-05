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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Cauchy

/-!
# Counterexample to Unrestricted Complete-Model Completeness

Formal Case-2 disproof (with a non-degenerate continuum complete-model witness) of unrestricted
`Theorem completeness'` (`main.tex:1301-1314`, Section 5.2) in Radu Mardare, Prakash Panangaden,
and Gordon Plotkin, *"Fixed-Points for Quantitative Equational Logics"* (`arXiv:2106.15932`).

## Main definitions

* `Papers.arxiv_2106_15932.CompletenessCounterOp`, `completenessCounterSig`, and
  `completenessCounterAxioms`: three-symbol Banach signature `{0 : 0, c : 0, s : 1 : {⟨1⟩}}`
  over `X = ℕ` with Cauchy axioms for `(s^n(0))` and a countable-premise limit-collapse rule
  `{x₀ =_{2^{-n}} s^n(0) | n : ℕ} ⊢ c =_0 0`.

## Main results

* `Papers.arxiv_2106_15932.completeness'_counterexample`: `0`-sorry disproof on standard Lean
  axioms showing that `∅ ⊢ c =_0 0` holds in every complete Banach algebra model `A ∈ CM(U)` yet
  `(∅ ⊢ c =_0 0) ∉ U^μ` (separated by the incomplete `1`-bounded metric space `{1 - 2^{-n}}`).
* `Papers.arxiv_2106_15932.completeness'_nonvacuity_witness`: non-vacuity witness showing that
  the continuum complete metric space `[0, 1]` (with `dist 0 1 = 1`) lies in `CM(U)`.
-/

public section

namespace Papers.arxiv_2106_15932

open scoped NNReal Topology
open Filter

/-- Three-symbol operation signature `{0 : 0, c : 0, s : 1}` used in the counterexample to
unrestricted `Theorem completeness'` (`main.tex:1301-1314`). -/
public inductive CompletenessCounterOp : ℕ → Type
  | zero : CompletenessCounterOp 0
  | constC : CompletenessCounterOp 0
  | succ : CompletenessCounterOp 1

/-- Banach signature `{0 : 0, c : 0, s : 1 : {⟨1⟩}}` used in `completeness'_counterexample`. -/
@[expose]
public noncomputable def completenessCounterSig : BanachSignature.{0} where
  Op := CompletenessCounterOp
  pattern {_} op := match op with
    | .zero => BanachPattern.constPattern
    | .constC => BanachPattern.constPattern
    | .succ => BanachPattern.singleUnit 0

private def sIterTerm : ℕ → Term completenessCounterSig.toSignature ℕ
  | 0 => Term.app CompletenessCounterOp.zero Fin.elim0
  | n + 1 => Term.app CompletenessCounterOp.succ (fun _ ↦ sIterTerm n)

private noncomputable def halfNN : ℝ≥0 := ⟨(1 / 2 : ℝ), by norm_num⟩

private noncomputable def halfPowNN (k : ℕ) : ℝ≥0 := halfNN ^ k

private theorem coe_halfPowNN (k : ℕ) : (halfPowNN k : ℝ) = (1 / 2 : ℝ) ^ k := by
  unfold halfPowNN
  rw [NNReal.coe_pow]
  rfl

/-- Counterexample axioms over `completenessCounterSig` and `X = ℕ`:
(1) `∅ ⊢ s^m(0) =_{2^{-k}} s^n(0)` for all `k ≤ m, n` (forcing `(s^n(0))` to be Cauchy),
(2) `{ x₀ =_{2^{-n}} s^n(0) | n : ℕ } ⊢ c =_0 0` (collapsing `c` to `0` whenever `(s^n(0))` has a
limit in the carrier). -/
public noncomputable def completenessCounterAxioms :
    Set (Judgement (Term completenessCounterSig.toSignature ℕ)) :=
  { J | (∃ k m n : ℕ, k ≤ m ∧ k ≤ n ∧
          J = Judgement.uncond ⟨sIterTerm m, sIterTerm n, halfPowNN k⟩) ∨
        J = ⟨Set.range fun n : ℕ ↦ ⟨Term.var 0, sIterTerm n, halfPowNN n⟩,
             Set.countable_range _,
             ⟨Term.app CompletenessCounterOp.constC Fin.elim0,
              Term.app CompletenessCounterOp.zero Fin.elim0, 0⟩⟩ }

/-- A Banach pattern evaluates every `{0, 1}`-valued vector to `{0, 1}`. -/
private def IsZeroOneEval {n : ℕ} (θ : BanachPattern n) : Prop :=
  ∀ v : Fin n → ℝ, (∀ r, v r = 0 ∨ v r = 1) → θ.eval v = 0 ∨ θ.eval v = 1

private theorem isZeroOneEval_coeffMax_zero {n : ℕ} {θ : BanachPattern (n + 1)}
    (h01 : IsZeroOneEval θ) (i : Fin (n + 1)) (hc : θ.IsContractive i) :
    θ.coeffMax i = 0 := by
  have hlt : θ.coeffMax i < 1 := (BanachPattern.isContractive_iff_coeffMax_lt_one θ i).1 hc
  have hv : ∀ r : Fin (n + 1), (if r = i then (1 : ℝ) else 0) = 0 ∨
      (if r = i then (1 : ℝ) else 0) = 1 := by
    intro r; by_cases h : r = i <;> simp [h]
  have hval := h01 _ hv
  rw [← BanachPattern.coeffMax_eq_eval_single] at hval
  exact hval.resolve_right (by linarith)

private theorem isZeroOneEval_mu_eval {n : ℕ} {θ : BanachPattern (n + 1)}
    (h01 : IsZeroOneEval θ) (i : Fin (n + 1)) (hc : θ.IsContractive i) (v : Fin n → ℝ) :
    (θ.mu i hc).eval v = θ.eval (Fin.insertNth (α := fun _ ↦ ℝ) i 0 v) := by
  have hcm0 : θ.coeffMax i = 0 := isZeroOneEval_coeffMax_zero h01 i hc
  have hα0 : ∀ α ∈ θ.tuples, α.val i = 0 := fun α hα ↦
    le_antisymm (hcm0 ▸ θ.le_coeffMax i hα) (α.nonneg i)
  apply le_antisymm
  · rw [BanachPattern.eval_le_iff]
    intro β hβ
    rcases (BanachPattern.mem_mu_iff θ i hc β).1 hβ with ⟨α, hα, rfl⟩
    have hsum := Fin.sum_univ_succAbove
      (fun j ↦ α.val j * Fin.insertNth (α := fun _ ↦ ℝ) i 0 v j) i
    simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, mul_zero, zero_add] at hsum
    have hEq : ∑ r : Fin n, (α.iter i (hc α hα)).val r * v r =
        ∑ j : Fin (n + 1), α.val j * Fin.insertNth (α := fun _ ↦ ℝ) i 0 v j := by
      rw [hsum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp [SubProbTuple.iter_val, hα0 α hα]
    rw [hEq]
    exact θ.le_eval _ hα
  · rw [BanachPattern.eval_le_iff]
    intro α hα
    have hsum := Fin.sum_univ_succAbove
      (fun j ↦ α.val j * Fin.insertNth (α := fun _ ↦ ℝ) i 0 v j) i
    simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, mul_zero, zero_add] at hsum
    rw [hsum]
    have hEq : ∑ r : Fin n, α.val (i.succAbove r) * v r =
        ∑ r : Fin n, (α.iter i (hc α hα)).val r * v r := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp [SubProbTuple.iter_val, hα0 α hα]
    rw [hEq]
    exact (θ.mu i hc).le_eval _ ((BanachPattern.mem_mu_iff θ i hc _).2 ⟨α, hα, rfl⟩)

private theorem counterSig_level_zeroOne :
    ∀ (k : ℕ) {n : ℕ} (op : (levelSig completenessCounterSig k).Op n),
      IsZeroOneEval ((levelSig completenessCounterSig k).pattern op) := by
  have hTerm : ∀ {k : ℕ},
      (∀ {n : ℕ} (op : (levelSig completenessCounterSig k).Op n),
        IsZeroOneEval ((levelSig completenessCounterSig k).pattern op)) →
      ∀ {n : ℕ} (t : Term (levelSig completenessCounterSig k).toSignature (Fin n)),
        IsZeroOneEval (termPattern t) := by
    intro k hOp n t
    induction t with
    | var r =>
      intro v hv
      simp only [termPattern_var, BanachPattern.eval_singleUnit]
      exact hv r
    | app op args ih =>
      intro v hv
      simp only [termPattern_app, BanachPattern.eval_comp]
      exact hOp op _ fun j ↦ ih j v hv
  intro k
  induction k with
  | zero =>
    intro n op
    cases op with
    | zero =>
      intro v _
      left
      apply le_antisymm
      · rw [BanachPattern.eval_le_iff]; intro α _; simp
      · exact BanachPattern.constPattern.eval_nonneg fun i ↦ Fin.elim0 i
    | constC =>
      intro v _
      left
      apply le_antisymm
      · rw [BanachPattern.eval_le_iff]; intro α _; simp
      · exact BanachPattern.constPattern.eval_nonneg fun i ↦ Fin.elim0 i
    | succ =>
      intro v hv
      change (BanachPattern.singleUnit (0 : Fin 1)).eval v = 0 ∨
        (BanachPattern.singleUnit (0 : Fin 1)).eval v = 1
      rw [BanachPattern.eval_singleUnit]
      exact hv 0
  | succ k ih =>
    intro n op
    cases op with
    | inl f => exact ih f
    | inr data =>
      rcases data with ⟨i, body, ⟨hc⟩⟩
      intro v hv
      have hbody01 : IsZeroOneEval (termPattern body) := hTerm ih body
      change ((termPattern body).mu i hc).eval v = 0 ∨ ((termPattern body).mu i hc).eval v = 1
      rw [isZeroOneEval_mu_eval hbody01 i hc v]
      refine hbody01 _ fun j ↦ ?_
      refine Fin.succAboveCases i ?_ ?_ j
      · left; simp
      · intro r; simpa using hv r

private theorem counterSig_term_zeroOne {k n : ℕ}
    (t : Term (levelSig completenessCounterSig k).toSignature (Fin n)) :
    IsZeroOneEval (termPattern t) := by
  induction t with
  | var r =>
    intro v hv
    simp only [termPattern_var, BanachPattern.eval_singleUnit]
    exact hv r
  | app op args ih =>
    intro v hv
    simp only [termPattern_app, BanachPattern.eval_comp]
    exact counterSig_level_zeroOne k op _ fun j ↦ ih j v hv

private theorem counterSig_contractive_coeffMax_zero {k n : ℕ}
    (body : Term (levelSig completenessCounterSig k).toSignature (Fin (n + 1))) (i : Fin (n + 1))
    (hc : (termPattern body).IsContractive i) :
    (termPattern body).coeffMax i = 0 :=
  isZeroOneEval_coeffMax_zero (counterSig_term_zeroOne body) i hc

/-- Wrapper around `ℕ` equipped with the incomplete `1`-bounded metric `d(m, n) = |2^{-m} - 2^{-n}|`
(representing `{1 - 2^{-n} | n : ℕ} ⊆ [0, 1]`). -/
private structure DyadicNat where
  val : ℕ

private theorem dyadicEmb_injective :
    Function.Injective (fun n : DyadicNat ↦ (1 : ℝ) - (1 / 2 : ℝ) ^ n.val) := by
  rintro ⟨m⟩ ⟨n⟩ h
  dsimp only at h
  have hpow : (1 / 2 : ℝ) ^ m = (1 / 2 : ℝ) ^ n := by linarith
  have h2 : (2 : ℝ) ^ m = (2 : ℝ) ^ n := by
    simp only [one_div, inv_pow] at hpow
    exact inv_injective hpow
  have hlt : ∀ a b : ℕ, a < b → (2 : ℝ) ^ a < (2 : ℝ) ^ b := fun a b hab ↦
    pow_lt_pow_right₀ (by norm_num) hab
  rcases lt_trichotomy m n with h1 | rfl | h1
  · linarith [hlt m n h1]
  · rfl
  · linarith [hlt n m h1]

@[instance_reducible]
private noncomputable def instMetricSpaceDyadicNat : MetricSpace DyadicNat :=
  MetricSpace.induced (fun n : DyadicNat ↦ (1 : ℝ) - (1 / 2 : ℝ) ^ n.val)
    dyadicEmb_injective inferInstance

attribute [local instance] instMetricSpaceDyadicNat

private theorem dyadicNat_dist_eq (m n : DyadicNat) :
    dist m n = |(1 / 2 : ℝ) ^ m.val - (1 / 2 : ℝ) ^ n.val| := by
  change |((1 : ℝ) - (1 / 2 : ℝ) ^ m.val) - ((1 : ℝ) - (1 / 2 : ℝ) ^ n.val)| = _
  rw [show ((1 : ℝ) - (1 / 2 : ℝ) ^ m.val) - ((1 : ℝ) - (1 / 2 : ℝ) ^ n.val) =
      -((1 / 2 : ℝ) ^ m.val - (1 / 2 : ℝ) ^ n.val) by ring, abs_neg]

private theorem dyadicNat_dist_le_one (m n : DyadicNat) : dist m n ≤ 1 := by
  rw [dyadicNat_dist_eq]
  have hm0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ m.val := by positivity
  have hn0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n.val := by positivity
  have hm1 : (1 / 2 : ℝ) ^ m.val ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hn1 : (1 / 2 : ℝ) ^ n.val ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  rw [abs_le]
  constructor <;> linarith

/-- Level-by-level interpretation of `levelSig completenessCounterSig k` on `DyadicNat`. -/
private noncomputable def counterMInterpPair :
    ∀ k : ℕ,
      Σ' (interp : ∀ {n : ℕ}, (levelSig completenessCounterSig k).Op n →
            (Fin n → DyadicNat) → DyadicNat),
        ∀ {n : ℕ} (f : (levelSig completenessCounterSig k).Op n),
          AdmitsBanachPattern (interp f) ((levelSig completenessCounterSig k).pattern f)
  | 0 =>
    ⟨fun {_} op args ↦ match op with
      | .zero => ⟨0⟩
      | .constC => ⟨1⟩
      | .succ => ⟨(args 0).val + 1⟩,
     fun {_} op ↦ match op with
      | .zero => fun _ _ ↦ by
          change dist (⟨0⟩ : DyadicNat) ⟨0⟩ ≤ _
          rw [dist_self]
          exact BanachPattern.constPattern.eval_nonneg fun i ↦ Fin.elim0 i
      | .constC => fun _ _ ↦ by
          change dist (⟨1⟩ : DyadicNat) ⟨1⟩ ≤ _
          rw [dist_self]
          exact BanachPattern.constPattern.eval_nonneg fun i ↦ Fin.elim0 i
      | .succ => fun a b ↦ by
          change dist (⟨(a 0).val + 1⟩ : DyadicNat) ⟨(b 0).val + 1⟩ ≤
            (BanachPattern.singleUnit 0).eval (fun i ↦ dist (a i) (b i))
          rw [BanachPattern.eval_singleUnit, dyadicNat_dist_eq, dyadicNat_dist_eq]
          have hEq : (1 / 2 : ℝ) ^ ((a 0).val + 1) - (1 / 2 : ℝ) ^ ((b 0).val + 1) =
              (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ (a 0).val - (1 / 2 : ℝ) ^ (b 0).val) := by
            rw [pow_succ, pow_succ]; ring
          rw [hEq, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
          linarith [abs_nonneg ((1 / 2 : ℝ) ^ (a 0).val - (1 / 2 : ℝ) ^ (b 0).val)]⟩
  | k + 1 =>
    let prev := counterMInterpPair k
    ⟨fun {_} op args ↦ match op with
      | Sum.inl f => prev.1 f args
      | Sum.inr ⟨i, body, _⟩ =>
          body.eval prev.1 (Fin.insertNth (α := fun _ ↦ DyadicNat) i ⟨0⟩ args),
     fun {_} op ↦ match op with
      | Sum.inl f => prev.2 f
      | Sum.inr ⟨i, body, ⟨hc⟩⟩ => fun a b ↦ by
          have hpat := eval_admitsBanachPattern prev.1 prev.2 body
            (Fin.insertNth (α := fun _ ↦ DyadicNat) i ⟨0⟩ a)
            (Fin.insertNth (α := fun _ ↦ DyadicNat) i ⟨0⟩ b)
          have hfun : (fun j ↦ dist (Fin.insertNth (α := fun _ ↦ DyadicNat) i ⟨0⟩ a j)
                (Fin.insertNth (α := fun _ ↦ DyadicNat) i ⟨0⟩ b j)) =
              Fin.insertNth (α := fun _ ↦ ℝ) i 0 (fun r ↦ dist (a r) (b r)) := by
            funext j
            refine Fin.succAboveCases i ?_ ?_ j <;> simp
          change dist _ _ ≤ ((termPattern body).mu i hc).eval (fun r ↦ dist (a r) (b r))
          rw [isZeroOneEval_mu_eval (counterSig_term_zeroOne body) i hc, ← hfun]
          exact hpat⟩

/-- **Case-2 disproof of unrestricted `Theorem completeness'` (`main.tex:1301-1314`)**:
there exists a Banach signature `Ω` (`completenessCounterSig`), infinite variable set `X = ℕ`,
Banach theory `U` over `Ω̂ X`, and fixed-point judgement `J` such that `J` holds in every complete
Banach algebra model `A ∈ CM(U)` yet `J ∉ U^μ` (separated by the incomplete `1`-bounded metric
space `{1 - 2^{-n} | n : ℕ}`). -/
public theorem completeness'_counterexample :
    ∃ (Ω : BanachSignature.{0}) (X : Type) (_ : Infinite X)
      (U : Set (Judgement (Term Ω.toSignature X)))
      (J : Judgement (Term (MuSig Ω).toSignature X)),
      IsBanachTheory U ∧
      (∀ A : CompleteBanachAlgebra.{0, 0} Ω, A.ModelsBase U → A.SatisfiesMu J) ∧
      J ∉ fixedPointClosure U := by
  let U : Set (Judgement (Term completenessCounterSig.toSignature ℕ)) :=
    banachClosure completenessCounterAxioms
  let J : Judgement (Term (MuSig completenessCounterSig).toSignature ℕ) :=
    Judgement.uncond
      ⟨Term.app (liftBaseOp CompletenessCounterOp.constC) Fin.elim0,
       Term.app (liftBaseOp CompletenessCounterOp.zero) Fin.elim0, 0⟩
  refine ⟨completenessCounterSig, ℕ, inferInstance, U, J, isBanachTheory_banachClosure _, ?_, ?_⟩
  · -- Part 1: Every complete Banach algebra `A ∈ CM(U)` satisfies `∅ ⊢ c =_0 0`.
    intro A hA α _
    let _ : MetricSpace A.carrier := A.metricSpace
    let _ : Nonempty A.carrier := A.nonempty
    let _ : CompleteSpace A.carrier := A.complete
    let a0 : A.carrier := Classical.arbitrary A.carrier
    let seq : ℕ → A.carrier := fun n ↦ A.toQuantAlgebra.eval (fun _ ↦ a0) (sIterTerm n)
    have hSeqClosed : ∀ (β : ℕ → A.carrier) (n : ℕ),
        A.toQuantAlgebra.eval β (sIterTerm n) = seq n := by
      intro β n
      induction n with
      | zero =>
        change A.interp CompletenessCounterOp.zero _ = A.interp CompletenessCounterOp.zero _
        congr 1; funext i; exact Fin.elim0 i
      | succ n ih =>
        change A.interp CompletenessCounterOp.succ (fun _ ↦ A.toQuantAlgebra.eval β (sIterTerm n)) =
          A.interp CompletenessCounterOp.succ (fun _ ↦ seq n)
        congr 1; funext _; exact ih
    have hCauchyBound : ∀ k m n : ℕ, k ≤ m → k ≤ n → dist (seq m) (seq n) ≤ (1 / 2 : ℝ) ^ k := by
      intro k m n hkm hkn
      have hmem : Judgement.uncond ⟨sIterTerm m, sIterTerm n, halfPowNN k⟩ ∈ U :=
        subset_banachClosure _ (Or.inl ⟨k, m, n, hkm, hkn, rfl⟩)
      have hsat := hA _ hmem (fun _ ↦ a0) (by rintro e he; exact False.elim he)
      change dist (seq m) (seq n) ≤ (halfPowNN k : ℝ) at hsat
      rwa [coe_halfPowNN] at hsat
    have hCauchy : CauchySeq seq := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
      exact ⟨k, fun m hm n hn ↦ lt_of_le_of_lt (hCauchyBound k m n hm hn) hk⟩
    obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hCauchy
    have hDistL : ∀ n : ℕ, dist L (seq n) ≤ (1 / 2 : ℝ) ^ n := by
      intro n
      exact le_of_tendsto (hL.dist (tendsto_const_nhds (x := seq n)))
        (Filter.eventually_atTop.2 ⟨n, fun m hm ↦ hCauchyBound n m n hm le_rfl⟩)
    have hThetaMem :
        (⟨Set.range fun n : ℕ ↦ ⟨Term.var 0, sIterTerm n, halfPowNN n⟩,
          Set.countable_range _,
          ⟨Term.app CompletenessCounterOp.constC Fin.elim0,
           Term.app CompletenessCounterOp.zero Fin.elim0, 0⟩⟩ :
          Judgement (Term completenessCounterSig.toSignature ℕ)) ∈ U :=
      subset_banachClosure _ (Or.inr rfl)
    have hSatTheta := hA _ hThetaMem (fun _ ↦ L) fun e he ↦ by
      rcases he with ⟨n, rfl⟩
      change dist L (A.toQuantAlgebra.eval (fun _ ↦ L) (sIterTerm n)) ≤ (halfPowNN n : ℝ)
      rw [hSeqClosed, coe_halfPowNN]
      exact hDistL n
    let α' : ℕ → A.carrier := α
    have hElimEq : ∀ {B : Type} (f g : Fin 0 → B), f = g := fun _ _ ↦ funext fun i ↦ Fin.elim0 i
    let cBase : Term completenessCounterSig.toSignature ℕ :=
      Term.app CompletenessCounterOp.constC Fin.elim0
    let zBase : Term completenessCounterSig.toSignature ℕ :=
      Term.app CompletenessCounterOp.zero Fin.elim0
    have hLhs : A.evalMu α' J.concl.lhs = A.toQuantAlgebra.eval (fun _ ↦ L) cBase := by
      have hLift : J.concl.lhs = liftBase cBase :=
        congrArg (Term.app (liftBaseOp (Ω := completenessCounterSig) CompletenessCounterOp.constC))
          (hElimEq _ _)
      rw [hLift, A.evalMu_liftBase]
      exact congrArg (A.interp CompletenessCounterOp.constC) (hElimEq _ _)
    have hRhs : A.evalMu α' J.concl.rhs = A.toQuantAlgebra.eval (fun _ ↦ L) zBase := by
      have hLift : J.concl.rhs = liftBase zBase :=
        congrArg (Term.app (liftBaseOp (Ω := completenessCounterSig) CompletenessCounterOp.zero))
          (hElimEq _ _)
      rw [hLift, A.evalMu_liftBase]
      exact congrArg (A.interp CompletenessCounterOp.zero) (hElimEq _ _)
    change A.toQuantAlgebra.distA (A.evalMu α' J.concl.lhs) (A.evalMu α' J.concl.rhs) ≤ 0
    rw [hLhs, hRhs]
    exact hSatTheta
  · -- Part 2: `J ∉ fixedPointClosure U`, separated by the incomplete model `DyadicNat`.
    intro hJ
    let interpMuM : ∀ {n : ℕ}, (MuSig completenessCounterSig).Op n →
        (Fin n → DyadicNat) → DyadicNat
      | _, Sum.inl f => (counterMInterpPair 0).1 f
      | _, Sum.inr ⟨k, i, body, ⟨hc⟩⟩ => (counterMInterpPair (k + 1)).1 (Sum.inr ⟨i, body, ⟨hc⟩⟩)
    have hPatM : ∀ {n : ℕ} (op : (MuSig completenessCounterSig).Op n),
        AdmitsBanachPattern (interpMuM op) ((MuSig completenessCounterSig).pattern op) := by
      intro n op
      cases op with
      | inl f => exact (counterMInterpPair 0).2 f
      | inr data =>
        rcases data with ⟨k, i, body, ⟨hc⟩⟩
        exact (counterMInterpPair (k + 1)).2 (Sum.inr ⟨i, body, ⟨hc⟩⟩)
    let M : QuantAlgebra.{0, 0} (MuSig completenessCounterSig).toSignature :=
      { carrier := DyadicNat
        metricSpace := instMetricSpaceDyadicNat
        interp := interpMuM
        nonexp := fun op a b ε hε hab ↦
          ((isNonexpansive_iff_exists_banachPattern _).2 ⟨_, hPatM op⟩) a b ε hε hab }
    have hLiftLevel : ∀ {k n : ℕ} (op : (levelSig completenessCounterSig k).Op n)
        (args : Fin n → DyadicNat),
        interpMuM (liftLevelOp op) args = (counterMInterpPair k).1 op args := by
      intro k
      induction k with
      | zero => intro n f args; rfl
      | succ k ih =>
        intro n op args
        cases op with
        | inl f => exact ih f args
        | inr _ => rfl
    have hEvalLiftLevel : ∀ {k : ℕ} {Y : Type} (α : Y → DyadicNat)
        (t : Term (levelSig completenessCounterSig k).toSignature Y),
        M.eval α (liftLevelTerm t) = t.eval (counterMInterpPair k).1 α := by
      intro k Y α t
      induction t with
      | var y => rfl
      | app op args ih =>
        change interpMuM (liftLevelOp op) (fun i ↦ M.eval α (liftLevelTerm (args i))) =
          (counterMInterpPair k).1 op (fun i ↦ (args i).eval (counterMInterpPair k).1 α)
        rw [hLiftLevel]
        exact congrArg ((counterMInterpPair k).1 op) (funext ih)
    let MBase : QuantAlgebra.{0, 0} completenessCounterSig.toSignature :=
      { carrier := DyadicNat
        metricSpace := instMetricSpaceDyadicNat
        interp := fun f ↦ interpMuM (liftBaseOp f)
        nonexp := fun f a b ε hε hab ↦
          ((isNonexpansive_iff_exists_banachPattern _).2 ⟨_, hPatM (liftBaseOp f)⟩) a b ε hε hab }
    have hEvalBase : ∀ (α : ℕ → DyadicNat) (t : Term completenessCounterSig.toSignature ℕ),
        M.eval α (liftBase t) = MBase.eval α t := by
      intro α t
      induction t with
      | var x => rfl
      | app f args ih =>
        change interpMuM (liftBaseOp f) (fun i ↦ M.eval α (liftBase (args i))) =
          interpMuM (liftBaseOp f) (fun i ↦ MBase.eval α (args i))
        exact congrArg (interpMuM (liftBaseOp f)) (funext ih)
    have hEvalSIter : ∀ (α : ℕ → DyadicNat) (n : ℕ), MBase.eval α (sIterTerm n) = ⟨n⟩ := by
      intro α n
      induction n with
      | zero => rfl
      | succ n ih =>
        change (⟨(MBase.eval α (sIterTerm n)).val + 1⟩ : DyadicNat) = ⟨n + 1⟩
        rw [ih]
    have hMBaseModelsU : MBase.Models U := by
      refine QuantAlgebra.models_qeClosure (A := MBase) ?_
      rintro K ((⟨k, m, n, hkm, hkn, rfl⟩ | rfl) | (⟨s, t, rfl⟩ | ⟨n, f, s, t, ε, rfl⟩))
      · intro α _
        change dist (MBase.eval α (sIterTerm m)) (MBase.eval α (sIterTerm n)) ≤ (halfPowNN k : ℝ)
        rw [hEvalSIter, hEvalSIter, dyadicNat_dist_eq, coe_halfPowNN]
        have hm : (1 / 2 : ℝ) ^ m ≤ (1 / 2 : ℝ) ^ k :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hkm
        have hn : (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ k :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hkn
        have hm0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ m := by positivity
        have hn0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n := by positivity
        rw [abs_le]
        constructor <;> linarith
      · intro α hhyps
        exfalso
        let n0 : ℕ := (α 0).val + 2
        have hbad := hhyps ⟨Term.var 0, sIterTerm n0, halfPowNN n0⟩ ⟨n0, rfl⟩
        change dist (α 0) (MBase.eval α (sIterTerm n0)) ≤ (halfPowNN n0 : ℝ) at hbad
        rw [hEvalSIter, dyadicNat_dist_eq, coe_halfPowNN] at hbad
        have hpow : (1 / 2 : ℝ) ^ n0 = (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (α 0).val := by
          change (1 / 2 : ℝ) ^ ((α 0).val + 2) = _
          rw [pow_add]; norm_num; ring
        have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ (α 0).val := by positivity
        have habs : (1 / 2 : ℝ) ^ (α 0).val - (1 / 2 : ℝ) ^ n0 ≤
            |(1 / 2 : ℝ) ^ (α 0).val - (1 / 2 : ℝ) ^ n0| := le_abs_self _
        linarith
      · intro _ _; exact dyadicNat_dist_le_one _ _
      · intro α hhyps
        have hpat := hPatM (liftBaseOp f) (fun i ↦ MBase.eval α (s i)) (fun i ↦ MBase.eval α (t i))
        have hle : ∀ i : Fin n, dist (MBase.eval α (s i)) (MBase.eval α (t i)) ≤ (ε i : ℝ) :=
          fun i ↦ hhyps _ ⟨i, rfl⟩
        change dist (interpMuM (liftBaseOp f) _) (interpMuM (liftBaseOp f) _) ≤
          (banachBound (completenessCounterSig.pattern f) ε : ℝ)
        rw [coe_banachBound]
        exact le_trans hpat ((completenessCounterSig.pattern f).eval_mono hle)
    have hMModelsU : M.Models (liftBaseJudgement '' U) := by
      rintro _ ⟨K, hK, rfl⟩ α hhyps
      have hsat := hMBaseModelsU K hK α fun e he ↦ by
        have h := hhyps (e.map liftBase) ⟨e, he, rfl⟩
        change dist (M.eval α (liftBase e.lhs)) (M.eval α (liftBase e.rhs)) ≤ (e.eps : ℝ) at h
        rwa [hEvalBase, hEvalBase] at h
      change dist (M.eval α (liftBase K.concl.lhs)) (M.eval α (liftBase K.concl.rhs)) ≤
        (K.concl.eps : ℝ)
      rwa [hEvalBase, hEvalBase]
    have hMModelsFix : M.Models (fixedPointClosure U) := by
      refine QuantAlgebra.models_qeClosure (A := M) ?_
      rintro K ((hU' | (⟨s, t, rfl⟩ | ⟨n, f, s, t, ε, rfl⟩)) |
          ⟨n, k, i, body, hc, u, params, ε, rfl⟩)
      · exact hMModelsU K hU'
      · intro _ _; exact dyadicNat_dist_le_one _ _
      · intro α hhyps
        have hpat := hPatM (liftBaseOp f) (fun i ↦ M.eval α (s i)) (fun i ↦ M.eval α (t i))
        have hle : ∀ i : Fin n, dist (M.eval α (s i)) (M.eval α (t i)) ≤ (ε i : ℝ) :=
          fun i ↦ hhyps _ ⟨i, rfl⟩
        change dist (interpMuM (liftBaseOp f) _) (interpMuM (liftBaseOp f) _) ≤
          (banachBound (completenessCounterSig.pattern f) ε : ℝ)
        rw [coe_banachBound]
        exact le_trans hpat ((completenessCounterSig.pattern f).eval_mono hle)
      · intro α hhyps
        have h1 := hhyps _ (Set.mem_singleton _)
        have hbody : M.eval α ((liftLevelTerm body).subst
            (Fin.insertNth (α := fun _ ↦ _) i u params)) =
            body.eval (counterMInterpPair k).1
              (Fin.insertNth (α := fun _ ↦ DyadicNat) i (M.eval α u)
                (fun r ↦ M.eval α (params r))) := by
          have h := hEvalLiftLevel
            (Fin.insertNth (α := fun _ ↦ DyadicNat) i (M.eval α u) (fun r ↦ M.eval α (params r)))
            body
          rw [← h]
          change ((liftLevelTerm body).subst _).eval M.interp α = _
          rw [Term.eval_subst]
          congr 1
          funext j
          refine Fin.succAboveCases i ?_ ?_ j
          · simp only [Fin.insertNth_apply_same]; rfl
          · intro r; simp only [Fin.insertNth_apply_succAbove]; rfl
        have hIndep : body.eval (counterMInterpPair k).1
            (Fin.insertNth (α := fun _ ↦ DyadicNat) i (M.eval α u) (fun r ↦ M.eval α (params r))) =
            body.eval (counterMInterpPair k).1
              (Fin.insertNth (α := fun _ ↦ DyadicNat) i ⟨0⟩ (fun r ↦ M.eval α (params r))) := by
          have hpat := eval_admitsBanachPattern (counterMInterpPair k).1 (counterMInterpPair k).2
            body
            (Fin.insertNth (α := fun _ ↦ DyadicNat) i (M.eval α u) (fun r ↦ M.eval α (params r)))
            (Fin.insertNth (α := fun _ ↦ DyadicNat) i ⟨0⟩ (fun r ↦ M.eval α (params r)))
          have hfun : (fun j ↦ dist
                (Fin.insertNth (α := fun _ ↦ DyadicNat) i (M.eval α u)
                  (fun r ↦ M.eval α (params r)) j)
                (Fin.insertNth (α := fun _ ↦ DyadicNat) i ⟨0⟩
                  (fun r ↦ M.eval α (params r)) j)) =
              fun j ↦ if j = i then dist (M.eval α u) ⟨0⟩ else 0 := by
            funext j
            refine Fin.succAboveCases i ?_ ?_ j
            · simp
            · intro r; simp [Fin.succAbove_ne]
          rw [hfun, (termPattern body).eval_update_zero i dist_nonneg,
            counterSig_contractive_coeffMax_zero body i hc, zero_mul] at hpat
          exact dist_eq_zero.1 (le_antisymm hpat dist_nonneg)
        have hcoeff0 : (termPattern body).coeffMax i = 0 :=
          counterSig_contractive_coeffMax_zero body i hc
        change dist (M.eval α u)
            (body.eval (counterMInterpPair k).1
              (Fin.insertNth (α := fun _ ↦ DyadicNat) i ⟨0⟩ (fun r ↦ M.eval α (params r)))) ≤
          (approxRadius (termPattern body) i hc ε : ℝ)
        rw [coe_approxRadius, hcoeff0, sub_zero, div_one, ← hIndep, ← hbody]
        exact h1
    have hbad := hMModelsFix J hJ (fun _ ↦ ⟨0⟩) (by rintro e he; exact False.elim he)
    change dist (⟨1⟩ : DyadicNat) ⟨0⟩ ≤ (0 : ℝ) at hbad
    rw [dyadicNat_dist_eq] at hbad
    norm_num at hbad

/-- Non-vacuity witness for `completeness'_counterexample`: the continuum complete metric space
`[0, 1]` (non-subsingleton, with `dist 0 1 = 1`) forms a
`CompleteBanachAlgebra completenessCounterSig` modeling `banachClosure completenessCounterAxioms`.
-/
public theorem completeness'_nonvacuity_witness :
    ∃ (A : CompleteBanachAlgebra.{0, 0} completenessCounterSig),
      A.ModelsBase (banachClosure completenessCounterAxioms) ∧
      ∃ x y : A.carrier, A.toQuantAlgebra.distA x y = 1 := by
  let I := Set.Icc (0 : ℝ) 1
  have _ : CompleteSpace I := isClosed_Icc.completeSpace_coe
  have _ : Nonempty I := ⟨⟨0, by norm_num, by norm_num⟩⟩
  have hDistI : ∀ x y : I, dist x y ≤ 1 := by
    rintro ⟨x, hx0, hx1⟩ ⟨y, hy0, hy1⟩
    change |x - y| ≤ 1
    rw [abs_le]
    constructor <;> linarith
  let interpI : ∀ {n : ℕ}, completenessCounterSig.Op n → (Fin n → I) → I
    | _, .zero, _ => ⟨0, by norm_num, by norm_num⟩
    | _, .constC, _ => ⟨0, by norm_num, by norm_num⟩
    | _, .succ, a => ⟨((a 0 : ℝ) + 1) / 2, by linarith [(a 0).2.1], by linarith [(a 0).2.2]⟩
  have hPatI : ∀ {n : ℕ} (f : completenessCounterSig.Op n),
      AdmitsBanachPattern (interpI f) (completenessCounterSig.pattern f) := by
    intro n f
    cases f with
    | zero =>
      intro _ _
      change dist (⟨0, _⟩ : I) ⟨0, _⟩ ≤ _
      rw [dist_self]
      exact BanachPattern.constPattern.eval_nonneg fun i ↦ Fin.elim0 i
    | constC =>
      intro _ _
      change dist (⟨0, _⟩ : I) ⟨0, _⟩ ≤ _
      rw [dist_self]
      exact BanachPattern.constPattern.eval_nonneg fun i ↦ Fin.elim0 i
    | succ =>
      intro a b
      change |(((a 0 : ℝ) + 1) / 2) - (((b 0 : ℝ) + 1) / 2)| ≤
        (BanachPattern.singleUnit 0).eval (fun i ↦ dist (a i) (b i))
      rw [BanachPattern.eval_singleUnit]
      have hEq : (((a 0 : ℝ) + 1) / 2) - (((b 0 : ℝ) + 1) / 2) =
          (1 / 2 : ℝ) * ((a 0 : ℝ) - (b 0 : ℝ)) := by
        ring
      rw [hEq, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      change (1 / 2 : ℝ) * dist (a 0) (b 0) ≤ dist (a 0) (b 0)
      linarith [dist_nonneg (x := a 0) (y := b 0)]
  let A : CompleteBanachAlgebra.{0, 0} completenessCounterSig :=
    CompleteBanachAlgebra.ofPattern I hDistI interpI hPatI
  have hEvalS : ∀ (α : ℕ → I) (n : ℕ),
      (Term.eval interpI α (sIterTerm n)).val = 1 - (1 / 2 : ℝ) ^ n := by
    intro α n
    induction n with
    | zero =>
      change (0 : ℝ) = 1 - (1 / 2 : ℝ) ^ 0
      norm_num
    | succ n ih =>
      change ((Term.eval interpI α (sIterTerm n)).val + 1) / 2 = 1 - (1 / 2 : ℝ) ^ (n + 1)
      rw [ih, pow_succ]
      ring
  refine ⟨A, ?_, ⟨0, by norm_num, by norm_num⟩, ⟨1, by norm_num, by norm_num⟩, ?_⟩
  · refine QuantAlgebra.models_qeClosure (A := A.toQuantAlgebra) ?_
    rintro J ((⟨k, m, n, hkm, hkn, rfl⟩ | rfl) | (⟨s, t, rfl⟩ | ⟨n, f, s, t, ε, rfl⟩))
    · intro α _
      let α' : ℕ → I := α
      change |(Term.eval interpI α' (sIterTerm m)).val -
          (Term.eval interpI α' (sIterTerm n)).val| ≤ (halfPowNN k : ℝ)
      rw [hEvalS, hEvalS, coe_halfPowNN]
      have hm : (1 / 2 : ℝ) ^ m ≤ (1 / 2 : ℝ) ^ k :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hkm
      have hn : (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ k :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hkn
      have hm0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ m := by positivity
      have hn0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n := by positivity
      rw [abs_le]
      constructor <;> linarith
    · intro _ _
      change |(0 : ℝ) - 0| ≤ 0
      norm_num
    · intro _ _; exact A.dist_le_one _ _
    · intro α hhyps
      let α' : ℕ → I := α
      have hpat := hPatI f
        (fun i ↦ Term.eval interpI α' (s i)) (fun i ↦ Term.eval interpI α' (t i))
      have hle : ∀ i : Fin n,
          dist (Term.eval interpI α' (s i)) (Term.eval interpI α' (t i)) ≤ (ε i : ℝ) :=
        fun i ↦ hhyps _ ⟨i, rfl⟩
      change dist (interpI f _) (interpI f _) ≤
        (banachBound (completenessCounterSig.pattern f) ε : ℝ)
      rw [coe_banachBound]
      exact le_trans hpat ((completenessCounterSig.pattern f).eval_mono hle)
  · change |(0 : ℝ) - 1| = 1
    norm_num

end Papers.arxiv_2106_15932
