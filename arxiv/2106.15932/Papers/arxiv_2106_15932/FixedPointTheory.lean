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

public import Papers.arxiv_2106_15932.BanachTheory

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Basic.NNReal.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Embedding.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Quantitative Fixed-Point Judgements

Formalization of Section 5.1 (`Quantitative Fixed-Point Judgements`, `main.tex:1069-1204`) and
`Remark signature` (`main.tex:1288-1297`) of Radu Mardare, Prakash Panangaden, and Gordon Plotkin,
*"Fixed-Points for Quantitative Equational Logics"* (`arXiv:2106.15932`).

## Main definitions

* `Papers.arxiv_2106_15932.levelSigStep`, `levelSig`, `MuSig`, `liftBase`, `muOp`, and `muTerm`:
  stratified fixed-point extension `Ω̂^μ X` represented as a genuine `BanachSignature`
  (`main.tex:1073-1079`, `Remark signature`, `main.tex:1288-1297`).
* `Papers.arxiv_2106_15932.iterSlot`:
  `k`-th iteration `[f]_i^k` of a term `f` in its `i`-th variable (`main.tex:1115-1124`).
* `Papers.arxiv_2106_15932.approxAxioms`, `baseBanachMuAxioms`, and `fixedPointClosure`:
  fixed-point extension `U^μ` of a Banach theory `U` closed under `(Approx)` (`main.tex:1085-1096`).

## Main results

* `Papers.arxiv_2106_15932.isBanachTheory_fixedPointClosure` and `banach_muTerm_mem`:
  every term in `Ω̂^μ X` satisfies its Banach pattern syntactically inside `U^μ`
  (`Remark signature`, `main.tex:1288-1297`).
* `Papers.arxiv_2106_15932.banach_iter_lipschitz`, `banach_iter_cauchy_rate`,
  `banach_iter_cauchy`, and `banach_iter_approx_mu`:
  all four parts of `Theorem Banach` (`main.tex:1133-1159`).
* `Papers.arxiv_2106_15932.mu_is_limit`: `Corollary mu-limit` (`main.tex:1168-1174`).
* `Papers.arxiv_2106_15932.parametric_fixed_point_unfold` and `parametric_fixed_point_unique`:
  `Theorem fixed-point` (1) and (2) (`main.tex:1180-1203`).
-/

public section

namespace Papers.arxiv_2106_15932

open scoped NNReal

universe u v

/-! ### Section 5.1: Fixed-point signature extension `Ω̂^μ` (`main.tex:1073-1079`) -/

/-- Single step extending a Banach signature `S` with all `1`-level fixed-point operators
`μ i. body` for `i`-contractive terms `body` over `S`. -/
@[expose]
public noncomputable def levelSigStep (S : BanachSignature.{u}) : BanachSignature.{u} where
  Op n :=
    S.Op n ⊕
      Σ (i : Fin (n + 1)) (body : Term S.toSignature (Fin (n + 1))),
        PLift ((termPattern body).IsContractive i)
  pattern {_} op := match op with
    | Sum.inl f => S.pattern f
    | Sum.inr ⟨i, body, ⟨hc⟩⟩ => (termPattern body).mu i hc

/-- Stratified tower of fixed-point Banach signatures `levelSig Ω k` (`main.tex:1076-1079`). -/
@[expose]
public noncomputable def levelSig (Ω : BanachSignature.{u}) : ℕ → BanachSignature.{u}
  | 0 => Ω
  | k + 1 => levelSigStep (levelSig Ω k)

/-- The full fixed-point Banach signature `Ω^μ = ⋃_{k ≥ 0} Ω_k` (`main.tex:1073-1079`,
`Remark signature`, `main.tex:1288-1297`), unifying base operations of `Ω` and arbitrarily nested
fixed-point operators `μ i. body`. -/
@[expose]
public noncomputable def MuSig (Ω : BanachSignature.{u}) : BanachSignature.{u} where
  Op n :=
    Ω.Op n ⊕
      Σ (k : ℕ) (i : Fin (n + 1)) (body : Term (levelSig Ω k).toSignature (Fin (n + 1))),
        PLift ((termPattern body).IsContractive i)
  pattern := fun {_} op ↦ match op with
    | Sum.inl f => Ω.pattern f
    | Sum.inr ⟨_, i, body, ⟨hc⟩⟩ => (termPattern body).mu i hc

/-- Embed an operation symbol from `Ω` into `MuSig Ω`. -/
@[expose]
public noncomputable def liftBaseOp {Ω : BanachSignature.{u}} {n : ℕ} (f : Ω.Op n) :
    (MuSig Ω).Op n :=
  Sum.inl f

/-- Embed a term in `Term Ω.toSignature X` into `Term (MuSig Ω).toSignature X`. -/
@[expose]
public noncomputable def liftBase {Ω : BanachSignature.{u}} {X : Type v} :
    Term Ω.toSignature X → Term (MuSig Ω).toSignature X :=
  Term.mapSig liftBaseOp

/-- Lift a judgement over `Ω̂ X` into a judgement over `Ω̂^μ X`. -/
@[expose]
public noncomputable def liftBaseJudgement {Ω : BanachSignature.{u}} {X : Type v}
    (J : Judgement (Term Ω.toSignature X)) : Judgement (Term (MuSig Ω).toSignature X) :=
  J.map liftBase

/-- Embed an operation from `levelSig Ω k` into `MuSig Ω`. -/
@[expose]
public noncomputable def liftLevelOp {Ω : BanachSignature.{u}} :
    ∀ {k n : ℕ}, (levelSig Ω k).Op n → (MuSig Ω).Op n
  | 0, _, f => Sum.inl f
  | _ + 1, _, Sum.inl f => liftLevelOp f
  | k + 1, _, Sum.inr ⟨i, body, hc⟩ => Sum.inr ⟨k, i, body, hc⟩

/-- `liftLevelOp` preserves Banach patterns. -/
public theorem pattern_liftLevelOp {Ω : BanachSignature.{u}} :
    ∀ {k n : ℕ} (f : (levelSig Ω k).Op n),
      (MuSig Ω).pattern (liftLevelOp f) = (levelSig Ω k).pattern f
  | 0, _, _ => by rfl
  | _ + 1, _, Sum.inl f => pattern_liftLevelOp f
  | _ + 1, _, Sum.inr _ => by rfl

/-- Embed a term from `levelSig Ω k` into `MuSig Ω`. -/
@[expose]
public noncomputable def liftLevelTerm {Ω : BanachSignature.{u}} {k : ℕ} {X : Type v} :
    Term (levelSig Ω k).toSignature X → Term (MuSig Ω).toSignature X :=
  Term.mapSig liftLevelOp

/-- `liftLevelTerm` preserves `termPattern`. -/
public theorem termPattern_liftLevelTerm {Ω : BanachSignature.{u}} {k n : ℕ}
    (t : Term (levelSig Ω k).toSignature (Fin n)) :
    termPattern (Ω := MuSig Ω) (liftLevelTerm t) = termPattern (Ω := levelSig Ω k) t :=
  termPattern_mapSig liftLevelOp pattern_liftLevelOp t

/-- Lift an operation from `levelSig Ω k` to `levelSig Ω (k + d)`. -/
public noncomputable def liftLevelOpAdd {Ω : BanachSignature.{u}} {n : ℕ} (k : ℕ) :
    ∀ d : ℕ, (levelSig Ω k).Op n → (levelSig Ω (k + d)).Op n
  | 0, f => f
  | d + 1, f => Sum.inl (liftLevelOpAdd k d f)

/-- `liftLevelOpAdd` commutes with `liftLevelOp`. -/
public theorem liftLevelOp_liftLevelOpAdd {Ω : BanachSignature.{u}} {n k : ℕ} (d : ℕ)
    (f : (levelSig Ω k).Op n) :
    liftLevelOp (liftLevelOpAdd k d f) = liftLevelOp f := by
  induction d with
  | zero => rfl
  | succ d ih => exact ih

/-- Lift an operation from `levelSig Ω k` to `levelSig Ω m` for `k ≤ m`. -/
public noncomputable def liftLevelOpLE {Ω : BanachSignature.{u}} {n k m : ℕ}
    (h : k ≤ m) (f : (levelSig Ω k).Op n) : (levelSig Ω m).Op n :=
  Nat.add_sub_of_le h ▸ liftLevelOpAdd k (m - k) f

private theorem liftLevelOp_cast {Ω : BanachSignature.{u}} {k₁ k₂ n : ℕ} (h : k₁ = k₂)
    (f : (levelSig Ω k₁).Op n) :
    liftLevelOp (h ▸ f) = liftLevelOp f := by
  subst h
  rfl

/-- `liftLevelOpLE` commutes with `liftLevelOp`. -/
public theorem liftLevelOp_liftLevelOpLE {Ω : BanachSignature.{u}} {k m n : ℕ} (h : k ≤ m)
    (f : (levelSig Ω k).Op n) :
    liftLevelOp (liftLevelOpLE h f) = liftLevelOp f := by
  rw [liftLevelOpLE, liftLevelOp_cast, liftLevelOp_liftLevelOpAdd]

/-- `μ`-nesting rank of a single operation symbol in `MuSig Ω`. -/
public noncomputable def muOpRank {Ω : BanachSignature.{u}} {n : ℕ} : (MuSig Ω).Op n → ℕ
  | Sum.inl _ => 0
  | Sum.inr ⟨k, _, _, _⟩ => k + 1

/-- Maximum `μ`-nesting rank of all operation symbols occurring in a term of `MuSig Ω`. -/
public noncomputable def muRank {Ω : BanachSignature.{u}} {X : Type v} :
    Term (MuSig Ω).toSignature X → ℕ
  | .var _ => 0
  | .app op args =>
      max (muOpRank op) (Finset.univ.sup fun i ↦ muRank (args i))

/-- Lower an operation of rank `≤ m` into `levelSig Ω m`. -/
public noncomputable def lowerOp {Ω : BanachSignature.{u}} {n m : ℕ} :
    (op : (MuSig Ω).Op n) → muOpRank op ≤ m → (levelSig Ω m).Op n
  | Sum.inl f, h => liftLevelOpLE (k := 0) h f
  | Sum.inr ⟨k, i, body, hc⟩, h =>
      liftLevelOpLE (k := k + 1) h (Sum.inr ⟨i, body, hc⟩)

/-- `liftLevelOp` is a left inverse to `lowerOp`. -/
public theorem liftLevelOp_lowerOp {Ω : BanachSignature.{u}} {n m : ℕ}
    (op : (MuSig Ω).Op n) (h : muOpRank op ≤ m) :
    liftLevelOp (lowerOp op h) = op := by
  cases op with
  | inl f =>
    exact liftLevelOp_liftLevelOpLE (k := 0) h f
  | inr data =>
    rcases data with ⟨k, i, body, hc⟩
    exact liftLevelOp_liftLevelOpLE (k := k + 1) h (Sum.inr ⟨i, body, hc⟩)

/-- Lower a term of `muRank ≤ m` into `Term (levelSig Ω m).toSignature X`. -/
public noncomputable def lowerTerm {Ω : BanachSignature.{u}} {X : Type v} {m : ℕ} :
    (t : Term (MuSig Ω).toSignature X) → muRank t ≤ m → Term (levelSig Ω m).toSignature X
  | .var x, _ => .var x
  | .app op args, h =>
      .app (lowerOp op (le_trans (le_max_left _ _) h))
        (fun i ↦ lowerTerm (args i)
          (le_trans (le_trans
            (Finset.le_sup (f := fun j ↦ muRank (args j)) (Finset.mem_univ i))
            (le_max_right _ _)) h))

/-- Lifting a lowered term recovers the original term identically. -/
public theorem liftLevelTerm_lowerTerm {Ω : BanachSignature.{u}} {X : Type v} {m : ℕ}
    (t : Term (MuSig Ω).toSignature X) (h : muRank t ≤ m) :
    liftLevelTerm (lowerTerm t h) = t := by
  induction t with
  | var x =>
    simp [lowerTerm, liftLevelTerm]
  | app op args ih =>
    simp only [lowerTerm, liftLevelTerm, Term.mapSig_app, liftLevelOp_lowerOp]
    congr 1
    funext i
    exact ih i _

/-- Lowering preserves `termPattern`. -/
public theorem termPattern_lowerTerm {Ω : BanachSignature.{u}} {n m : ℕ}
    (t : Term (MuSig Ω).toSignature (Fin n)) (h : muRank t ≤ m) :
    termPattern (Ω := levelSig Ω m) (lowerTerm t h) = termPattern (Ω := MuSig Ω) t := by
  rw [← termPattern_liftLevelTerm, liftLevelTerm_lowerTerm]

/-- First-class fixed-point operator `μ i. body` as an `n`-ary operation in `MuSig Ω`, defined for
any `i`-contractive `(n + 1)`-ary term `body` of `MuSig Ω` (`main.tex:1073-1079`). -/
@[expose]
public noncomputable def muOp {Ω : BanachSignature.{u}} {n : ℕ} (i : Fin (n + 1))
    (body : Term (MuSig Ω).toSignature (Fin (n + 1)))
    (hc : (termPattern body).IsContractive i) : (MuSig Ω).Op n :=
  Sum.inr ⟨muRank body, i, lowerTerm body le_rfl,
    ⟨by rw [termPattern_lowerTerm]; exact hc⟩⟩

/-- The Banach pattern of `muOp i body hc` is `(termPattern body).mu i hc`. -/
public theorem pattern_muOp {Ω : BanachSignature.{u}} {n : ℕ} (i : Fin (n + 1))
    (body : Term (MuSig Ω).toSignature (Fin (n + 1)))
    (hc : (termPattern body).IsContractive i) :
    (MuSig Ω).pattern (muOp i body hc) = (termPattern body).mu i hc := by
  ext α
  simp only [muOp, MuSig, BanachPattern.mem_mu_iff]
  constructor
  · rintro ⟨β, hβ, rfl⟩
    rw [termPattern_lowerTerm] at hβ
    exact ⟨β, hβ, rfl⟩
  · rintro ⟨β, hβ, rfl⟩
    refine ⟨β, ?_, rfl⟩
    rwa [termPattern_lowerTerm]

/-- Fixed-point term application `(μ i. body)(args)` in `Term (MuSig Ω).toSignature X`. -/
@[expose]
public noncomputable def muTerm {Ω : BanachSignature.{u}} {X : Type v} {n : ℕ} (i : Fin (n + 1))
    (body : Term (MuSig Ω).toSignature (Fin (n + 1)))
    (hc : (termPattern body).IsContractive i)
    (args : Fin n → Term (MuSig Ω).toSignature X) : Term (MuSig Ω).toSignature X :=
  Term.app (muOp i body hc) args

/-- The `k`-th iteration `[f]_i^k(params[s/i])` of `f` in slot `i` starting at `s`
(`main.tex:1115-1124`). -/
@[expose]
public def iterSlot {Ω : Signature.{u}} {X : Type v} {n : ℕ}
    (f : Term Ω (Fin (n + 1))) (i : Fin (n + 1))
    (params : Fin n → Term Ω X) (s : Term Ω X) : ℕ → Term Ω X
  | 0 => s
  | k + 1 => f.subst (Fin.insertNth (α := fun _ ↦ Term Ω X) i (iterSlot f i params s k) params)

@[simp]
public theorem iterSlot_zero {Ω : Signature.{u}} {X : Type v} {n : ℕ}
    (f : Term Ω (Fin (n + 1))) (i : Fin (n + 1)) (params : Fin n → Term Ω X) (s : Term Ω X) :
    iterSlot f i params s 0 = s := rfl

@[simp]
public theorem iterSlot_succ {Ω : Signature.{u}} {X : Type v} {n : ℕ}
    (f : Term Ω (Fin (n + 1))) (i : Fin (n + 1)) (params : Fin n → Term Ω X) (s : Term Ω X)
    (k : ℕ) :
    iterSlot f i params s (k + 1) =
      f.subst (Fin.insertNth (α := fun _ ↦ Term Ω X) i (iterSlot f i params s k) params) := rfl

/-! ### Fixed-point extension `U^μ` (`main.tex:1085-1096`) -/

/-- Approximation radius `ε / (1 - a)` as an `ℝ≥0` when `a = θ.coeffMax i < 1`. -/
public noncomputable def approxRadius {n : ℕ} (θ : BanachPattern n) (i : Fin n)
    (hc : θ.IsContractive i) (ε : ℝ≥0) : ℝ≥0 :=
  ⟨(ε : ℝ) / (1 - θ.coeffMax i),
    div_nonneg ε.coe_nonneg (by
      have hlt := (BanachPattern.isContractive_iff_coeffMax_lt_one θ i).1 hc
      linarith)⟩

@[simp]
public theorem coe_approxRadius {n : ℕ} (θ : BanachPattern n) (i : Fin n)
    (hc : θ.IsContractive i) (ε : ℝ≥0) :
    (approxRadius θ i hc ε : ℝ) = (ε : ℝ) / (1 - θ.coeffMax i) := by rfl

/-- The `(Approx)` axiom schema over `MuSig Ω` (`main.tex:1091-1095`): for every fixed-point
operator `Sum.inr ⟨k, i, body, ⟨hc⟩⟩` with lifted body `t = liftLevelTerm body`,
`{u =_ε t(insertNth i u params)} ⊢ u =_{ε / (1 - a)} (app op params)`. -/
@[expose]
public noncomputable def approxAxioms (Ω : BanachSignature.{u}) (X : Type v) :
    Set (Judgement (Term (MuSig Ω).toSignature X)) :=
  { J | ∃ (n k : ℕ) (i : Fin (n + 1)) (body : Term (levelSig Ω k).toSignature (Fin (n + 1)))
      (hc : (termPattern body).IsContractive i)
      (u : Term (MuSig Ω).toSignature X) (params : Fin n → Term (MuSig Ω).toSignature X)
      (ε : ℝ≥0),
      J = Judgement.single
        ⟨u, (liftLevelTerm body).subst (Fin.insertNth (α := fun _ ↦ _) i u params), ε⟩
        ⟨u, Term.app (Sum.inr ⟨k, i, body, ⟨hc⟩⟩) params,
          approxRadius (termPattern body) i hc ε⟩ }

/-- Base `(1-bound)` and base-symbol `(Banach)` axioms lifted to `Term (MuSig Ω).toSignature X`. -/
@[expose]
public noncomputable def baseBanachMuAxioms (Ω : BanachSignature.{u}) (X : Type v) :
    Set (Judgement (Term (MuSig Ω).toSignature X)) :=
  { J | (∃ s t : Term (MuSig Ω).toSignature X, J = Judgement.uncond ⟨s, t, 1⟩) ∨
        (∃ (n : ℕ) (f : Ω.Op n) (s t : Fin n → Term (MuSig Ω).toSignature X) (ε : Fin n → ℝ≥0),
          J = Judgement.ofFin (fun i ↦ ⟨s i, t i, ε i⟩)
            ⟨.app (liftBaseOp f) s, .app (liftBaseOp f) t, banachBound (Ω.pattern f) ε⟩) }

/-- Fixed-point extension `U^μ` of a Banach theory `U` (`main.tex:1085-1096`). -/
@[expose]
public noncomputable def fixedPointClosure {Ω : BanachSignature.{u}} {X : Type v}
    (U : Set (Judgement (Term Ω.toSignature X))) :
    Set (Judgement (Term (MuSig Ω).toSignature X)) :=
  qeClosure (liftBaseJudgement '' U ∪ baseBanachMuAxioms Ω X ∪ approxAxioms Ω X)

/-- `fixedPointClosure U` is a quantitative equational theory over `Ω̂^μ X`. -/
public theorem isQETheory_fixedPointClosure {Ω : BanachSignature.{u}} {X : Type v}
    (U : Set (Judgement (Term Ω.toSignature X))) :
    IsQETheory (fixedPointClosure U) :=
  isQETheory_qeClosure _

/-- `liftBaseJudgement '' U ⊆ fixedPointClosure U`. -/
public theorem liftBase_subset_fixedPointClosure {Ω : BanachSignature.{u}} {X : Type v}
    (U : Set (Judgement (Term Ω.toSignature X))) :
    liftBaseJudgement '' U ⊆ fixedPointClosure U :=
  Set.Subset.trans (Set.Subset.trans Set.subset_union_left Set.subset_union_left)
    (subset_qeClosure _)

/-- `(1-bound)` holds in `fixedPointClosure U` for all terms in `Ω̂^μ X`. -/
public theorem oneBound_mem_fixedPointClosure {Ω : BanachSignature.{u}} {X : Type v}
    (U : Set (Judgement (Term Ω.toSignature X))) (s t : Term (MuSig Ω).toSignature X) :
    Judgement.uncond ⟨s, t, 1⟩ ∈ fixedPointClosure U :=
  subset_qeClosure _ (Or.inl (Or.inr (Or.inl ⟨s, t, rfl⟩)))

/-- `(Approx)` holds in `fixedPointClosure U` for every `muOp i body hc`. -/
public theorem approx_mem_fixedPointClosure {Ω : BanachSignature.{u}} {X : Type v}
    (U : Set (Judgement (Term Ω.toSignature X))) {n : ℕ} (i : Fin (n + 1))
    (body : Term (MuSig Ω).toSignature (Fin (n + 1)))
    (hc : (termPattern body).IsContractive i)
    (u : Term (MuSig Ω).toSignature X) (params : Fin n → Term (MuSig Ω).toSignature X)
    (ε : ℝ≥0) :
    Judgement.single
      ⟨u, body.subst (Fin.insertNth (α := fun _ ↦ _) i u params), ε⟩
      ⟨u, muTerm i body hc params, approxRadius (termPattern body) i hc ε⟩ ∈
      fixedPointClosure U := by
  have hmem :
      Judgement.single
        ⟨u, (liftLevelTerm (lowerTerm body le_rfl)).subst
            (Fin.insertNth (α := fun _ ↦ _) i u params), ε⟩
        ⟨u, Term.app (Sum.inr ⟨muRank body, i, lowerTerm body le_rfl,
            ⟨by rw [termPattern_lowerTerm]; exact hc⟩⟩) params,
          approxRadius (termPattern (lowerTerm body le_rfl)) i
            (by rw [termPattern_lowerTerm]; exact hc) ε⟩ ∈
        fixedPointClosure U :=
    subset_qeClosure _ (Or.inr ⟨n, muRank body, i, lowerTerm body le_rfl,
      by rw [termPattern_lowerTerm]; exact hc, u, params, ε, rfl⟩)
  have hrad :
      approxRadius (termPattern (lowerTerm body le_rfl)) i
          (by rw [termPattern_lowerTerm]; exact hc) ε =
        approxRadius (termPattern body) i hc ε := by
    ext
    simp [termPattern_lowerTerm]
  rwa [liftLevelTerm_lowerTerm, hrad] at hmem

private noncomputable def finSumEmbeddingMu {X : Type v} [Infinite X] (n : ℕ) :
    Fin n ⊕ Fin n ↪ X :=
  ⟨fun s ↦ Infinite.natEmbedding X (Sum.elim Fin.val (fun i ↦ n + i.val) s), by
    rintro (a | a) (b | b) h
    · have hval := (Infinite.natEmbedding X).injective h
      exact congrArg Sum.inl (Fin.ext hval)
    · have hval := (Infinite.natEmbedding X).injective h
      exact False.elim (by dsimp at hval; omega)
    · have hval := (Infinite.natEmbedding X).injective h
      exact False.elim (by dsimp at hval; omega)
    · have hval := (Infinite.natEmbedding X).injective h
      exact congrArg Sum.inr (Fin.ext (by dsimp at hval; omega))⟩

/-- When `X` is infinite and `U` is a Banach theory, `baseBanachMuAxioms` are already derivable
from `liftBaseJudgement '' U` via `(Subst)`, so `fixedPointClosure U` coincides literally with
`qeClosure (liftBaseJudgement '' U ∪ approxAxioms Ω X)`. -/
public theorem fixedPointClosure_eq_qeClosure_of_infinite {Ω : BanachSignature.{u}} {X : Type v}
    [Infinite X] {U : Set (Judgement (Term Ω.toSignature X))} (hU : IsBanachTheory U) :
    fixedPointClosure U = qeClosure (liftBaseJudgement '' U ∪ approxAxioms Ω X) := by
  classical
  apply Set.Subset.antisymm
  · refine qeClosure_minimal ?_ (isQETheory_qeClosure _)
    rintro J ((hU' | hB) | hA)
    · exact subset_qeClosure _ (Or.inl hU')
    · rcases hB with ⟨s, t, rfl⟩ | ⟨n, f, s, t, ε, rfl⟩
      · obtain ⟨x, y, hxy⟩ := exists_pair_ne X
        have h1 : liftBaseJudgement (Judgement.uncond ⟨Term.var x, Term.var y, 1⟩) ∈
            qeClosure (liftBaseJudgement '' U ∪ approxAxioms Ω X) :=
          subset_qeClosure _ (Or.inl ⟨_, hU.oneBound (.var x) (.var y), rfl⟩)
        let σ : X → Term (MuSig Ω).toSignature X := fun z ↦ if z = x then s else t
        have hsub := (isQETheory_qeClosure _).subst _ h1 σ
        have hEq : (liftBaseJudgement (Judgement.uncond ⟨Term.var x, Term.var y, 1⟩)).subst σ =
            Judgement.uncond ⟨s, t, 1⟩ := by
          apply Judgement.ext
          · change QEq.map (Term.subst σ) '' (QEq.map liftBase '' ∅) = ∅
            simp
          · change QEq.mk ((liftBase (.var x)).subst σ) ((liftBase (.var y)).subst σ) 1 =
              QEq.mk s t 1
            simp [liftBase, σ, Ne.symm hxy]
        rwa [hEq] at hsub
      · let emb : Fin n ⊕ Fin n ↪ X := finSumEmbeddingMu n
        let xs : Fin n → Term Ω.toSignature X := fun i ↦ Term.var (emb (Sum.inl i))
        let ys : Fin n → Term Ω.toSignature X := fun i ↦ Term.var (emb (Sum.inr i))
        have hB0 : liftBaseJudgement (Judgement.ofFin (fun i ↦ ⟨xs i, ys i, ε i⟩)
            ⟨.app f xs, .app f ys, banachBound (Ω.pattern f) ε⟩) ∈
            qeClosure (liftBaseJudgement '' U ∪ approxAxioms Ω X) :=
          subset_qeClosure _ (Or.inl ⟨_, hU.banach f xs ys ε, rfl⟩)
        let σ : X → Term (MuSig Ω).toSignature X := fun z ↦
          if h1 : ∃ i, emb (Sum.inl i) = z then s h1.choose
          else if h2 : ∃ i, emb (Sum.inr i) = z then t h2.choose
          else Term.var z
        have hσ_inl : ∀ i, σ (emb (Sum.inl i)) = s i := by
          intro i
          have hex : ∃ k, emb (Sum.inl k) = emb (Sum.inl i) := ⟨i, rfl⟩
          simp only [σ, hex, ↓reduceDIte]
          exact congrArg s (Sum.inl.inj (emb.injective hex.choose_spec))
        have hσ_inr : ∀ i, σ (emb (Sum.inr i)) = t i := by
          intro i
          have hnot : ¬ ∃ k, emb (Sum.inl k) = emb (Sum.inr i) := by
            rintro ⟨k, hk⟩
            have h := emb.injective hk
            nomatch h
          have hex : ∃ k, emb (Sum.inr k) = emb (Sum.inr i) := ⟨i, rfl⟩
          simp only [σ, hnot, ↓reduceDIte, hex]
          exact congrArg t (Sum.inr.inj (emb.injective hex.choose_spec))
        have hsub := (isQETheory_qeClosure _).subst _ hB0 σ
        have hEq :
            (liftBaseJudgement (Judgement.ofFin (fun i ↦ ⟨xs i, ys i, ε i⟩)
              ⟨.app f xs, .app f ys, banachBound (Ω.pattern f) ε⟩)).subst σ =
            Judgement.ofFin (fun i ↦ ⟨s i, t i, ε i⟩)
              ⟨.app (liftBaseOp f) s, .app (liftBaseOp f) t, banachBound (Ω.pattern f) ε⟩ := by
          apply Judgement.ext
          · ext e
            change e ∈ QEq.map (Term.subst σ) ''
                (QEq.map liftBase '' Set.range fun i ↦ ⟨xs i, ys i, ε i⟩) ↔
              e ∈ Set.range fun i ↦ ⟨s i, t i, ε i⟩
            simp only [Set.mem_image, Set.mem_range]
            constructor
            · rintro ⟨_, ⟨_, ⟨i, rfl⟩, rfl⟩, rfl⟩
              refine ⟨i, ?_⟩
              change QEq.mk (s i) (t i) (ε i) =
                QEq.mk ((liftBase (xs i)).subst σ) ((liftBase (ys i)).subst σ) (ε i)
              simp [xs, ys, liftBase, hσ_inl, hσ_inr]
            · rintro ⟨i, rfl⟩
              refine ⟨_, ⟨_, ⟨i, rfl⟩, rfl⟩, ?_⟩
              change QEq.mk ((liftBase (xs i)).subst σ) ((liftBase (ys i)).subst σ) (ε i) =
                QEq.mk (s i) (t i) (ε i)
              simp [xs, ys, liftBase, hσ_inl, hσ_inr]
          · change QEq.mk ((liftBase (.app f xs)).subst σ) ((liftBase (.app f ys)).subst σ)
                (banachBound (Ω.pattern f) ε) =
              QEq.mk (.app (liftBaseOp f) s) (.app (liftBaseOp f) t) (banachBound (Ω.pattern f) ε)
            simp [liftBase, xs, ys, hσ_inl, hσ_inr]
        rwa [hEq] at hsub
    · exact subset_qeClosure _ (Or.inr hA)
  · refine qeClosure_minimal ?_ (isQETheory_fixedPointClosure U)
    rintro J (hU' | hA)
    · exact subset_qeClosure _ (Or.inl (Or.inl hU'))
    · exact subset_qeClosure _ (Or.inr hA)

/-! ### Reusable Banach-iteration & fixed-point derivation engine -/

section FixedPointEngine

variable {Ω : BanachSignature.{u}} {X : Type v}
variable {V : Set (Judgement (Term (MuSig Ω).toSignature X))}

/-- Single-slot Banach contraction step for any term `f` satisfying its syntactic Banach rule
in a QEL theory `V`. -/
public theorem slot_contraction_of_banach (hV : IsQETheory V) {n : ℕ}
    {f : Term (MuSig Ω).toSignature (Fin (n + 1))} (i : Fin (n + 1))
    (hBf : ∀ {Γ : Set (QEq (Term (MuSig Ω).toSignature X))} {hΓ : Γ.Countable}
      {a b : Fin (n + 1) → Term (MuSig Ω).toSignature X} {ε : Fin (n + 1) → ℝ≥0},
      (∀ k, ⟨Γ, hΓ, ⟨a k, b k, ε k⟩⟩ ∈ V) →
      ⟨Γ, hΓ, ⟨f.subst a, f.subst b, banachBound (termPattern f) ε⟩⟩ ∈ V)
    {Γ : Set (QEq (Term (MuSig Ω).toSignature X))} {hΓ : Γ.Countable}
    (params : Fin n → Term (MuSig Ω).toSignature X)
    {y z : Term (MuSig Ω).toSignature X} {ε : ℝ≥0}
    (hyz : ⟨Γ, hΓ, ⟨y, z, ε⟩⟩ ∈ V) :
    ⟨Γ, hΓ,
      ⟨f.subst (Fin.insertNth (α := fun _ ↦ _) i y params),
       f.subst (Fin.insertNth (α := fun _ ↦ _) i z params),
       ⟨(termPattern f).coeffMax i, (termPattern f).coeffMax_nonneg i⟩ * ε⟩⟩ ∈ V := by
  classical
  let εvec : Fin (n + 1) → ℝ≥0 := fun k ↦ if k = i then ε else 0
  have hstep := hBf (a := Fin.insertNth (α := fun _ ↦ _) i y params)
    (b := Fin.insertNth (α := fun _ ↦ _) i z params) (ε := εvec) fun k ↦ by
    refine Fin.succAboveCases i ?_ ?_ k
    · simpa [εvec] using hyz
    · intro r
      have hne : i.succAbove r ≠ i := Fin.succAbove_ne i r
      simpa [εvec, hne] using hV.refl_mem Γ hΓ (params r)
  have hEq : banachBound (termPattern f) εvec =
      ⟨(termPattern f).coeffMax i, (termPattern f).coeffMax_nonneg i⟩ * ε := by
    apply NNReal.eq
    rw [coe_banachBound]
    have hfun : (fun k ↦ (εvec k : ℝ)) = fun k ↦ if k = i then (ε : ℝ) else 0 := by
      funext k
      by_cases hk : k = i <;> simp [εvec, hk]
    rw [hfun, (termPattern f).eval_update_zero i ε.coe_nonneg]
    rfl
  rwa [hEq] at hstep

/-- **Theorem `Banach` (1)** (`main.tex:1137`) parameterized over any QEL theory `V` satisfying
the Banach rule for `f`: `y =_ε z ⊢ [f]_i^k(y) =_{ε a^k} [f]_i^k(z) ∈ V`. -/
public theorem banach_iter_lipschitz_of (hV : IsQETheory V) {n : ℕ}
    {f : Term (MuSig Ω).toSignature (Fin (n + 1))} (i : Fin (n + 1))
    (hBf : ∀ {Γ : Set (QEq (Term (MuSig Ω).toSignature X))} {hΓ : Γ.Countable}
      {a b : Fin (n + 1) → Term (MuSig Ω).toSignature X} {ε : Fin (n + 1) → ℝ≥0},
      (∀ k, ⟨Γ, hΓ, ⟨a k, b k, ε k⟩⟩ ∈ V) →
      ⟨Γ, hΓ, ⟨f.subst a, f.subst b, banachBound (termPattern f) ε⟩⟩ ∈ V)
    {Γ : Set (QEq (Term (MuSig Ω).toSignature X))} {hΓ : Γ.Countable}
    (params : Fin n → Term (MuSig Ω).toSignature X)
    {y z : Term (MuSig Ω).toSignature X} {ε : ℝ≥0}
    (hyz : ⟨Γ, hΓ, ⟨y, z, ε⟩⟩ ∈ V) (k : ℕ) :
    let a : ℝ≥0 := ⟨(termPattern f).coeffMax i, (termPattern f).coeffMax_nonneg i⟩
    ⟨Γ, hΓ, ⟨iterSlot f i params y k, iterSlot f i params z k, ε * a ^ k⟩⟩ ∈ V := by
  intro a
  induction k with
  | zero =>
    simpa [iterSlot_zero] using hyz
  | succ k ih =>
    have hstep := slot_contraction_of_banach hV i hBf params ih
    have hEq : a * (ε * a ^ k) = ε * a ^ (k + 1) := by ring
    simpa [iterSlot_succ, a, hEq] using hstep

/-- **Theorem `Banach` (2)** (`main.tex:1138-1139`) parameterized over any QEL theory `V`:
`y =_ε f(y) ⊢ [f]_i^k(y) =_{ε a^k (1 - a^l)/(1 - a)} [f]_i^{k+l}(y) ∈ V`. -/
public theorem banach_iter_cauchy_rate_of (hV : IsQETheory V) {n : ℕ}
    {f : Term (MuSig Ω).toSignature (Fin (n + 1))} (i : Fin (n + 1))
    (hc : (termPattern f).IsContractive i)
    (hBf : ∀ {Γ : Set (QEq (Term (MuSig Ω).toSignature X))} {hΓ : Γ.Countable}
      {a b : Fin (n + 1) → Term (MuSig Ω).toSignature X} {ε : Fin (n + 1) → ℝ≥0},
      (∀ k, ⟨Γ, hΓ, ⟨a k, b k, ε k⟩⟩ ∈ V) →
      ⟨Γ, hΓ, ⟨f.subst a, f.subst b, banachBound (termPattern f) ε⟩⟩ ∈ V)
    {Γ : Set (QEq (Term (MuSig Ω).toSignature X))} {hΓ : Γ.Countable}
    (params : Fin n → Term (MuSig Ω).toSignature X)
    {y : Term (MuSig Ω).toSignature X} {ε : ℝ≥0}
    (hy : ⟨Γ, hΓ, ⟨y, f.subst (Fin.insertNth (α := fun _ ↦ _) i y params), ε⟩⟩ ∈ V)
    (k l : ℕ) :
    let a : ℝ := (termPattern f).coeffMax i
    let r : ℝ≥0 := ⟨(ε : ℝ) * a ^ k * ((1 - a ^ l) / (1 - a)), by
      have ha0 : 0 ≤ a := (termPattern f).coeffMax_nonneg i
      have ha1 : a < 1 := (BanachPattern.isContractive_iff_coeffMax_lt_one _ i).1 hc
      have hpow : a ^ l ≤ 1 := pow_le_one₀ ha0 ha1.le
      exact mul_nonneg (mul_nonneg ε.coe_nonneg (pow_nonneg ha0 k))
        (div_nonneg (by linarith) (by linarith))⟩
    ⟨Γ, hΓ, ⟨iterSlot f i params y k, iterSlot f i params y (k + l), r⟩⟩ ∈ V := by
  dsimp only
  set a : ℝ := (termPattern f).coeffMax i
  have ha0 : 0 ≤ a := (termPattern f).coeffMax_nonneg i
  have ha1 : a < 1 := (BanachPattern.isContractive_iff_coeffMax_lt_one _ i).1 hc
  let ann : ℝ≥0 := ⟨a, ha0⟩
  induction l with
  | zero =>
    have hr0 : (⟨(ε : ℝ) * a ^ k * ((1 - a ^ 0) / (1 - a)), by
      have hpow : a ^ 0 ≤ 1 := pow_le_one₀ ha0 ha1.le
      exact mul_nonneg (mul_nonneg ε.coe_nonneg (pow_nonneg ha0 k))
        (div_nonneg (by linarith) (by linarith))⟩ : ℝ≥0) = 0 := by
      apply Subtype.ext
      simp
    rw [Nat.add_zero, hr0]
    exact hV.refl_mem Γ hΓ (iterSlot f i params y k)
  | succ l ih =>
    have hstep := banach_iter_lipschitz_of hV i hBf params hy (k + l)
    have hiter : iterSlot f i params (f.subst (Fin.insertNth (α := fun _ ↦ _) i y params)) (k + l) =
        iterSlot f i params y (k + l + 1) := by
      clear ih hstep
      induction (k + l) with
      | zero => rfl
      | succ m ihm => simp [iterSlot_succ, ihm]
    rw [hiter] at hstep
    have htri := hV.triang_mem ih hstep
    let r_l : ℝ≥0 := ⟨(ε : ℝ) * a ^ k * ((1 - a ^ l) / (1 - a)), by
      have hpow : a ^ l ≤ 1 := pow_le_one₀ ha0 ha1.le
      exact mul_nonneg (mul_nonneg ε.coe_nonneg (pow_nonneg ha0 k))
        (div_nonneg (by linarith) (by linarith))⟩
    let r_s : ℝ≥0 := ⟨(ε : ℝ) * a ^ k * ((1 - a ^ (l + 1)) / (1 - a)), by
      have hpow : a ^ (l + 1) ≤ 1 := pow_le_one₀ ha0 ha1.le
      exact mul_nonneg (mul_nonneg ε.coe_nonneg (pow_nonneg ha0 k))
        (div_nonneg (by linarith) (by linarith))⟩
    have hsum : r_l + ε * ann ^ (k + l) = r_s := by
      apply Subtype.ext
      have hne : 1 - a ≠ 0 := by linarith
      change (ε : ℝ) * a ^ k * ((1 - a ^ l) / (1 - a)) + (ε : ℝ) * a ^ (k + l) =
        (ε : ℝ) * a ^ k * ((1 - a ^ (l + 1)) / (1 - a))
      rw [pow_add, pow_succ]
      field_simp [hne]
      ring
    have htri' : ⟨Γ, hΓ, ⟨iterSlot f i params y k, iterSlot f i params y (k + l + 1),
        r_l + ε * ann ^ (k + l)⟩⟩ ∈ V := htri
    rw [hsum, Nat.add_assoc] at htri'
    exact htri'

/-- **Theorem `Banach` (3)** (`main.tex:1141-1142`) parameterized over any QEL theory `V` with
`(1-bound)` and `(Banach)` for `f`. -/
public theorem banach_iter_cauchy_of (hV : IsQETheory V)
    (h1 : ∀ s t : Term (MuSig Ω).toSignature X, Judgement.uncond ⟨s, t, 1⟩ ∈ V) {n : ℕ}
    {f : Term (MuSig Ω).toSignature (Fin (n + 1))} (i : Fin (n + 1))
    (hc : (termPattern f).IsContractive i)
    (hBf : ∀ {Γ : Set (QEq (Term (MuSig Ω).toSignature X))} {hΓ : Γ.Countable}
      {a b : Fin (n + 1) → Term (MuSig Ω).toSignature X} {ε : Fin (n + 1) → ℝ≥0},
      (∀ k, ⟨Γ, hΓ, ⟨a k, b k, ε k⟩⟩ ∈ V) →
      ⟨Γ, hΓ, ⟨f.subst a, f.subst b, banachBound (termPattern f) ε⟩⟩ ∈ V)
    (params : Fin n → Term (MuSig Ω).toSignature X) (s : Term (MuSig Ω).toSignature X)
    {ε : ℝ≥0} (hε : 0 < ε) :
    ∃ k : ℕ, 1 ≤ k ∧ ∀ m : ℕ,
      Judgement.uncond ⟨iterSlot f i params s k, iterSlot f i params s (k + m), ε⟩ ∈ V := by
  let a : ℝ := (termPattern f).coeffMax i
  have ha0 : 0 ≤ a := (termPattern f).coeffMax_nonneg i
  have ha1 : a < 1 := (BanachPattern.isContractive_iff_coeffMax_lt_one _ i).1 hc
  have h1a : 0 < 1 - a := by linarith
  obtain ⟨k0, hk0⟩ := exists_pow_lt_of_lt_one (mul_pos (NNReal.coe_pos.2 hε) h1a) ha1
  refine ⟨k0 + 1, Nat.succ_le_succ (Nat.zero_le k0), fun m ↦ ?_⟩
  have hbase := h1 s (f.subst (Fin.insertNth (α := fun _ ↦ _) i s params))
  have hrate := banach_iter_cauchy_rate_of hV i hc hBf params hbase (k0 + 1) m
  refine hV.mono ?_ hrate
  change (1 : ℝ) * a ^ (k0 + 1) * ((1 - a ^ m) / (1 - a)) ≤ (ε : ℝ)
  have hpow1 : a ^ (k0 + 1) ≤ a ^ k0 := by
    rw [pow_succ]
    calc
      a ^ k0 * a ≤ a ^ k0 * 1 := mul_le_mul_of_nonneg_left ha1.le (pow_nonneg ha0 k0)
      _ = a ^ k0 := mul_one _
  have hpowm : 1 - a ^ m ≤ 1 := by linarith [pow_nonneg ha0 m]
  calc
    (1 : ℝ) * a ^ (k0 + 1) * ((1 - a ^ m) / (1 - a))
        = a ^ (k0 + 1) * ((1 - a ^ m) / (1 - a)) := by rw [one_mul]
    _ ≤ a ^ k0 * (1 / (1 - a)) := by
          refine mul_le_mul hpow1 (div_le_div_of_nonneg_right hpowm h1a.le)
            (div_nonneg (by linarith [pow_le_one₀ (n := m) ha0 ha1.le]) h1a.le) (pow_nonneg ha0 k0)
    _ ≤ (ε : ℝ) := by
          rw [mul_one_div, div_le_iff₀ h1a]
          exact hk0.le

/-- **Theorem `Banach` (4)** (`main.tex:1143-1144`) parameterized over any QEL theory `V` with
`(1-bound)`, `(Banach)` for `f`, and `(Approx)` for `muRes`. -/
public theorem banach_iter_approx_mu_of (hV : IsQETheory V)
    (h1 : ∀ s t : Term (MuSig Ω).toSignature X, Judgement.uncond ⟨s, t, 1⟩ ∈ V) {n : ℕ}
    {f : Term (MuSig Ω).toSignature (Fin (n + 1))} (i : Fin (n + 1))
    (hc : (termPattern f).IsContractive i)
    (hBf : ∀ {Γ : Set (QEq (Term (MuSig Ω).toSignature X))} {hΓ : Γ.Countable}
      {a b : Fin (n + 1) → Term (MuSig Ω).toSignature X} {ε : Fin (n + 1) → ℝ≥0},
      (∀ k, ⟨Γ, hΓ, ⟨a k, b k, ε k⟩⟩ ∈ V) →
      ⟨Γ, hΓ, ⟨f.subst a, f.subst b, banachBound (termPattern f) ε⟩⟩ ∈ V)
    (muRes : (Fin n → Term (MuSig Ω).toSignature X) → Term (MuSig Ω).toSignature X)
    (hApprox : ∀ (u : Term (MuSig Ω).toSignature X) (params : Fin n → Term (MuSig Ω).toSignature X)
      (ε : ℝ≥0),
      Judgement.single
        ⟨u, f.subst (Fin.insertNth (α := fun _ ↦ _) i u params), ε⟩
        ⟨u, muRes params, approxRadius (termPattern f) i hc ε⟩ ∈ V)
    (params : Fin n → Term (MuSig Ω).toSignature X) (s : Term (MuSig Ω).toSignature X)
    {ε : ℝ≥0} (hε : 0 < ε) :
    ∃ k : ℕ, 1 ≤ k ∧ ∀ m : ℕ,
      Judgement.uncond ⟨iterSlot f i params s (k + m), muRes params, ε⟩ ∈ V := by
  let a : ℝ := (termPattern f).coeffMax i
  have ha1 : a < 1 := (BanachPattern.isContractive_iff_coeffMax_lt_one _ i).1 hc
  have h1a : 0 < 1 - a := by linarith
  let ε' : ℝ≥0 := ⟨(ε : ℝ) * (1 - a), mul_nonneg ε.coe_nonneg h1a.le⟩
  have hε' : 0 < ε' := NNReal.coe_pos.1 (mul_pos (NNReal.coe_pos.2 hε) h1a)
  obtain ⟨k, hk1, hkm⟩ := banach_iter_cauchy_of hV h1 i hc hBf params s (half_pos hε')
  refine ⟨k, hk1, fun m ↦ ?_⟩
  have hstep1 : Judgement.uncond
      ⟨iterSlot f i params s (k + m), iterSlot f i params s (k + m + 1), ε'⟩ ∈ V := by
    have htri := hV.triang_mem (hV.symm_mem (hkm m)) (hkm (m + 1))
    change ⟨∅, Set.countable_empty, _⟩ ∈ V
    simpa [add_halves, Nat.add_assoc] using htri
  have happ := hV.cut
    ({⟨iterSlot f i params s (k + m),
        f.subst (Fin.insertNth (α := fun _ ↦ _) i (iterSlot f i params s (k + m)) params),
        ε'⟩} : Set (QEq (Term (MuSig Ω).toSignature X)))
    (Set.countable_singleton _) ∅ Set.countable_empty
    ⟨iterSlot f i params s (k + m), muRes params, approxRadius (termPattern f) i hc ε'⟩
    (hApprox (iterSlot f i params s (k + m)) params ε')
    (by rintro ψ rfl; exact hstep1)
  have hrad : approxRadius (termPattern f) i hc ε' = ε := by
    apply Subtype.ext
    change ((ε : ℝ) * (1 - a)) / (1 - a) = (ε : ℝ)
    exact mul_div_cancel_right₀ (ε : ℝ) (by linarith)
  change ⟨∅, Set.countable_empty, _⟩ ∈ V
  rwa [hrad] at happ

/-- **Theorem `fixed-point` (1)** (`main.tex:1184-1185`) parameterized over any QEL theory `V`. -/
public theorem parametric_fixed_point_unfold_of (hV : IsQETheory V)
    (h1 : ∀ s t : Term (MuSig Ω).toSignature X, Judgement.uncond ⟨s, t, 1⟩ ∈ V) {n : ℕ}
    {f : Term (MuSig Ω).toSignature (Fin (n + 1))} (i : Fin (n + 1))
    (hc : (termPattern f).IsContractive i)
    (hBf : ∀ {Γ : Set (QEq (Term (MuSig Ω).toSignature X))} {hΓ : Γ.Countable}
      {a b : Fin (n + 1) → Term (MuSig Ω).toSignature X} {ε : Fin (n + 1) → ℝ≥0},
      (∀ k, ⟨Γ, hΓ, ⟨a k, b k, ε k⟩⟩ ∈ V) →
      ⟨Γ, hΓ, ⟨f.subst a, f.subst b, banachBound (termPattern f) ε⟩⟩ ∈ V)
    (muRes : (Fin n → Term (MuSig Ω).toSignature X) → Term (MuSig Ω).toSignature X)
    (hApprox : ∀ (u : Term (MuSig Ω).toSignature X) (params : Fin n → Term (MuSig Ω).toSignature X)
      (ε : ℝ≥0),
      Judgement.single
        ⟨u, f.subst (Fin.insertNth (α := fun _ ↦ _) i u params), ε⟩
        ⟨u, muRes params, approxRadius (termPattern f) i hc ε⟩ ∈ V)
    (params : Fin n → Term (MuSig Ω).toSignature X) :
    Judgement.uncond
      ⟨muRes params, f.subst (Fin.insertNth (α := fun _ ↦ _) i (muRes params) params), 0⟩ ∈ V := by
  let a : ℝ := (termPattern f).coeffMax i
  have ha0 : 0 ≤ a := (termPattern f).coeffMax_nonneg i
  let s0 : Term (MuSig Ω).toSignature X := muRes params
  refine hV.cont ∅ Set.countable_empty _ _ 0 fun ε hε ↦ ?_
  have hhalf : (0 : ℝ≥0) < ε / 2 := half_pos hε
  obtain ⟨k1, _, hk1⟩ := banach_iter_approx_mu_of hV h1 i hc hBf muRes hApprox params s0 hhalf
  by_cases ha_zero : a = 0
  · have h1m := hk1 1
    have hstep := slot_contraction_of_banach hV i hBf params (h1 (iterSlot f i params s0 k1) s0)
    let ann : ℝ≥0 := ⟨(termPattern f).coeffMax i, (termPattern f).coeffMax_nonneg i⟩
    have hmul0 : ann * 1 = 0 := by
      apply Subtype.ext
      change a * 1 = 0
      simp [ha_zero]
    have hstep0 :
        Judgement.uncond
          ⟨iterSlot f i params s0 (k1 + 1),
           f.subst (Fin.insertNth (α := fun _ ↦ _) i (muRes params) params), 0⟩ ∈ V := by
      change ⟨∅, Set.countable_empty,
        ⟨iterSlot f i params s0 (k1 + 1),
         f.subst (Fin.insertNth (α := fun _ ↦ _) i s0 params), 0⟩⟩ ∈ V
      rw [← hmul0]
      exact hstep
    have htri := hV.triang_mem (hV.symm_mem h1m) hstep0
    have hle : ε / 2 + 0 ≤ ε := by
      rw [add_zero]
      exact half_le_self zero_le
    exact hV.mono hle htri
  · have ha_pos : 0 < a := lt_of_le_of_ne ha0 (Ne.symm ha_zero)
    let ann : ℝ≥0 := ⟨(termPattern f).coeffMax i, (termPattern f).coeffMax_nonneg i⟩
    have hann_pos : 0 < ann := NNReal.coe_pos.1 ha_pos
    let δ : ℝ≥0 := (ε / 2) / ann
    have hδ : 0 < δ := div_pos hhalf hann_pos
    obtain ⟨k2, _, hk2⟩ := banach_iter_approx_mu_of hV h1 i hc hBf muRes hApprox params s0 hδ
    let k := max k1 k2
    have hA : Judgement.uncond ⟨iterSlot f i params s0 (k + 1), muRes params, ε / 2⟩ ∈ V := by
      have h := hk1 (k - k1 + 1)
      have hEq : k1 + (k - k1 + 1) = k + 1 := by omega
      rwa [hEq] at h
    have hB : Judgement.uncond ⟨iterSlot f i params s0 k, muRes params, δ⟩ ∈ V := by
      have h := hk2 (k - k2)
      have hEq : k2 + (k - k2) = k := by omega
      rwa [hEq] at h
    have hstep := slot_contraction_of_banach hV i hBf params hB
    have hmul : ann * δ = ε / 2 := mul_div_cancel₀ (ε / 2) hann_pos.ne'
    have hstep' : Judgement.uncond ⟨iterSlot f i params s0 (k + 1),
        f.subst (Fin.insertNth (α := fun _ ↦ _) i (muRes params) params), ε / 2⟩ ∈ V := by
      change ⟨∅, Set.countable_empty,
        ⟨iterSlot f i params s0 (k + 1),
         f.subst (Fin.insertNth (α := fun _ ↦ _) i (muRes params) params), ε / 2⟩⟩ ∈ V
      rw [← hmul]
      exact hstep
    have htri := hV.triang_mem (hV.symm_mem hA) hstep'
    change ⟨∅, Set.countable_empty, _⟩ ∈ V
    simpa [add_halves] using htri

/-- Inductive Banach-pattern rule for a fixed-point operator `μ i. f` inside any QEL theory `V`
satisfying `(1-bound)`, `(Banach)` for `f`, and `(Approx)` for `muRes`. -/
public theorem banach_of_mu_op (hV : IsQETheory V)
    (h1 : ∀ s t : Term (MuSig Ω).toSignature X, Judgement.uncond ⟨s, t, 1⟩ ∈ V) {n : ℕ}
    {f : Term (MuSig Ω).toSignature (Fin (n + 1))} (i : Fin (n + 1))
    (hc : (termPattern f).IsContractive i)
    (hBf : ∀ {Γ : Set (QEq (Term (MuSig Ω).toSignature X))} {hΓ : Γ.Countable}
      {a b : Fin (n + 1) → Term (MuSig Ω).toSignature X} {ε : Fin (n + 1) → ℝ≥0},
      (∀ k, ⟨Γ, hΓ, ⟨a k, b k, ε k⟩⟩ ∈ V) →
      ⟨Γ, hΓ, ⟨f.subst a, f.subst b, banachBound (termPattern f) ε⟩⟩ ∈ V)
    (muRes : (Fin n → Term (MuSig Ω).toSignature X) → Term (MuSig Ω).toSignature X)
    (hApprox : ∀ (u : Term (MuSig Ω).toSignature X) (params : Fin n → Term (MuSig Ω).toSignature X)
      (ε : ℝ≥0),
      Judgement.single
        ⟨u, f.subst (Fin.insertNth (α := fun _ ↦ _) i u params), ε⟩
        ⟨u, muRes params, approxRadius (termPattern f) i hc ε⟩ ∈ V)
    {Γ : Set (QEq (Term (MuSig Ω).toSignature X))} {hΓ : Γ.Countable}
    {p q : Fin n → Term (MuSig Ω).toSignature X} {ε : Fin n → ℝ≥0}
    (hpq : ∀ k, ⟨Γ, hΓ, ⟨p k, q k, ε k⟩⟩ ∈ V) :
    ⟨Γ, hΓ, ⟨muRes p, muRes q, banachBound ((termPattern f).mu i hc) ε⟩⟩ ∈ V := by
  let u := muRes p
  let v := muRes q
  let δ : ℝ≥0 := banachBound ((termPattern f).mu i hc) ε
  let a : ℝ := (termPattern f).coeffMax i
  have ha0 : 0 ≤ a := (termPattern f).coeffMax_nonneg i
  have ha1 : a < 1 := (BanachPattern.isContractive_iff_coeffMax_lt_one _ i).1 hc
  let ann : ℝ≥0 := ⟨a, ha0⟩
  have hu : ⟨Γ, hΓ, ⟨u, f.subst (Fin.insertNth (α := fun _ ↦ _) i u p), 0⟩⟩ ∈ V :=
    hV.weaken (Set.empty_subset Γ) (parametric_fixed_point_unfold_of hV h1 i hc hBf muRes hApprox p)
  have hv : ⟨Γ, hΓ, ⟨v, f.subst (Fin.insertNth (α := fun _ ↦ _) i v q), 0⟩⟩ ∈ V :=
    hV.weaken (Set.empty_subset Γ) (parametric_fixed_point_unfold_of hV h1 i hc hBf muRes hApprox q)
  have hstep : ∀ (η : ℝ≥0), δ ≤ η → ⟨Γ, hΓ, ⟨u, v, η⟩⟩ ∈ V →
      ⟨Γ, hΓ, ⟨u, v, δ + ann * (η - δ)⟩⟩ ∈ V := by
    intro η hδη huv
    let ε' : Fin (n + 1) → ℝ≥0 := Fin.insertNth (α := fun _ ↦ ℝ≥0) i η ε
    have hBf_app : ⟨Γ, hΓ,
        ⟨f.subst (Fin.insertNth (α := fun _ ↦ _) i u p),
         f.subst (Fin.insertNth (α := fun _ ↦ _) i v q),
         banachBound (termPattern f) ε'⟩⟩ ∈ V := by
      refine hBf fun k ↦ ?_
      refine Fin.succAboveCases i ?_ ?_ k
      · simpa [ε'] using huv
      · intro r
        simpa [ε'] using hpq r
    have htri1 := hV.triang_mem hu hBf_app
    have htri2 := hV.triang_mem htri1 (hV.symm_mem hv)
    have hbound : banachBound (termPattern f) ε' ≤ δ + ann * (η - δ) := by
      rw [← NNReal.coe_le_coe, coe_banachBound, NNReal.coe_add, NNReal.coe_mul]
      change (termPattern f).eval (fun k ↦ (ε' k : ℝ)) ≤
        (δ : ℝ) + a * ((η - δ : ℝ≥0) : ℝ)
      rw [BanachPattern.eval_le_iff]
      intro α hα
      have hαi : α.val i < 1 := hc α hα
      have h1α : 0 < 1 - α.val i := by linarith
      have hα_le : α.val i ≤ a := (termPattern f).le_coeffMax i hα
      have hsum := Fin.sum_univ_succAbove (fun k ↦ α.val k * (ε' k : ℝ)) i
      simp only [ε', Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] at hsum
      have hmu_mem : α.iter i hαi ∈ ((termPattern f).mu i hc).tuples :=
        (BanachPattern.mem_mu_iff _ _ _ _).2 ⟨α, hα, rfl⟩
      have hmu_le : ∑ r : Fin n, (α.iter i hαi).val r * (ε r : ℝ) ≤ (δ : ℝ) := by
        dsimp only [δ]
        rw [coe_banachBound]
        exact ((termPattern f).mu i hc).le_eval (fun r ↦ (ε r : ℝ)) hmu_mem
      have hrem : ∑ r : Fin n, α.val (i.succAbove r) * (ε r : ℝ) ≤ (1 - α.val i) * (δ : ℝ) := by
        have hdiv : (∑ r : Fin n, α.val (i.succAbove r) * (ε r : ℝ)) / (1 - α.val i) =
            ∑ r : Fin n, (α.iter i hαi).val r * (ε r : ℝ) := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          simp only [SubProbTuple.iter_val]
          ring
        rw [← hdiv, div_le_iff₀ h1α] at hmu_le
        linarith
      have hsub : ((η - δ : ℝ≥0) : ℝ) = (η : ℝ) - (δ : ℝ) := NNReal.coe_sub hδη
      have hηδ : 0 ≤ (η : ℝ) - (δ : ℝ) := sub_nonneg.2 (NNReal.coe_le_coe.2 hδη)
      rw [hsum, hsub]
      nlinarith
    have hle_tot : 0 + banachBound (termPattern f) ε' + 0 ≤ δ + ann * (η - δ) := by
      simpa using hbound
    exact hV.mono hle_tot htri2
  let η0 : ℝ≥0 := max δ 1
  have hind : ∀ m : ℕ, ⟨Γ, hΓ, ⟨u, v, δ + ann ^ m * (η0 - δ)⟩⟩ ∈ V := by
    intro m
    induction m with
    | zero =>
      have h1uv : ⟨Γ, hΓ, ⟨u, v, 1⟩⟩ ∈ V := hV.weaken (Set.empty_subset Γ) (h1 u v)
      have hEq : δ + ann ^ 0 * (η0 - δ) = η0 := by
        rw [pow_zero, one_mul]
        exact add_tsub_cancel_of_le (le_max_left δ 1)
      rw [hEq]
      exact hV.mono (le_max_right δ 1) h1uv
    | succ m ih =>
      have hle : δ ≤ δ + ann ^ m * (η0 - δ) := le_self_add
      have hnext := hstep _ hle ih
      have hEq : δ + ann * (δ + ann ^ m * (η0 - δ) - δ) =
          δ + ann ^ (m + 1) * (η0 - δ) := by
        rw [add_tsub_cancel_left]
        apply Subtype.ext
        change (δ : ℝ) + a * (a ^ m * ((η0 - δ : ℝ≥0) : ℝ)) =
          (δ : ℝ) + a ^ (m + 1) * ((η0 - δ : ℝ≥0) : ℝ)
        rw [pow_succ']
        ring
      rwa [hEq] at hnext
  refine hV.cont Γ hΓ u v δ fun ε' hlt ↦ ?_
  have hpos : (0 : ℝ) < (ε' : ℝ) - (δ : ℝ) := by
    have : (δ : ℝ) < (ε' : ℝ) := hlt
    linarith
  by_cases hη0 : η0 - δ = 0
  · have h0 := hind 0
    rw [hη0, mul_zero, add_zero] at h0
    exact hV.mono hlt.le h0
  · have hη0_pos : (0 : ℝ) < ((η0 - δ : ℝ≥0) : ℝ) := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hη0)
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (div_pos hpos hη0_pos) ha1
    refine hV.mono ?_ (hind m)
    change (δ : ℝ) + a ^ m * ((η0 - δ : ℝ≥0) : ℝ) ≤ (ε' : ℝ)
    have hmul : a ^ m * ((η0 - δ : ℝ≥0) : ℝ) < (ε' : ℝ) - (δ : ℝ) := (lt_div_iff₀ hη0_pos).1 hm
    linarith

end FixedPointEngine

/-! ### Strong induction on `μ`-rank: `Remark signature`, `Theorem Banach`, `Corollary mu-limit`,
and `Theorem fixed-point` (`main.tex:1133-1203, 1288-1297`) -/

section MuTheoryResults

variable {Ω : BanachSignature.{u}} {X : Type v}

/-- Master induction: every operation of `MuSig Ω` of rank `≤ k` (and hence every term of rank
`≤ k`) satisfies its syntactic Banach rule inside `fixedPointClosure U`. -/
private theorem banach_muOp_le_rank (U : Set (Judgement (Term Ω.toSignature X))) :
    ∀ k : ℕ,
      (∀ {n : ℕ} (op : (MuSig Ω).Op n), muOpRank op ≤ k →
        ∀ {Γ : Set (QEq (Term (MuSig Ω).toSignature X))} {hΓ : Γ.Countable}
          {a b : Fin n → Term (MuSig Ω).toSignature X} {ε : Fin n → ℝ≥0},
          (∀ j, ⟨Γ, hΓ, ⟨a j, b j, ε j⟩⟩ ∈ fixedPointClosure U) →
          ⟨Γ, hΓ, ⟨.app op a, .app op b, banachBound ((MuSig Ω).pattern op) ε⟩⟩ ∈
            fixedPointClosure U) ∧
      (∀ {n : ℕ} (t : Term (MuSig Ω).toSignature (Fin n)), muRank t ≤ k →
        ∀ {Γ : Set (QEq (Term (MuSig Ω).toSignature X))} {hΓ : Γ.Countable}
          {a b : Fin n → Term (MuSig Ω).toSignature X} {ε : Fin n → ℝ≥0},
          (∀ j, ⟨Γ, hΓ, ⟨a j, b j, ε j⟩⟩ ∈ fixedPointClosure U) →
          ⟨Γ, hΓ, ⟨t.subst a, t.subst b, banachBound (termPattern t) ε⟩⟩ ∈
            fixedPointClosure U) := by
  have hTermOfOp :
      ∀ {k : ℕ},
        (∀ {n : ℕ} (op : (MuSig Ω).Op n), muOpRank op ≤ k →
          ∀ {Γ : Set (QEq (Term (MuSig Ω).toSignature X))} {hΓ : Γ.Countable}
            {a b : Fin n → Term (MuSig Ω).toSignature X} {ε : Fin n → ℝ≥0},
            (∀ j, ⟨Γ, hΓ, ⟨a j, b j, ε j⟩⟩ ∈ fixedPointClosure U) →
            ⟨Γ, hΓ, ⟨.app op a, .app op b, banachBound ((MuSig Ω).pattern op) ε⟩⟩ ∈
              fixedPointClosure U) →
        ∀ {n : ℕ} (t : Term (MuSig Ω).toSignature (Fin n)), muRank t ≤ k →
          ∀ {Γ : Set (QEq (Term (MuSig Ω).toSignature X))} {hΓ : Γ.Countable}
            {a b : Fin n → Term (MuSig Ω).toSignature X} {ε : Fin n → ℝ≥0},
            (∀ j, ⟨Γ, hΓ, ⟨a j, b j, ε j⟩⟩ ∈ fixedPointClosure U) →
            ⟨Γ, hΓ, ⟨t.subst a, t.subst b, banachBound (termPattern t) ε⟩⟩ ∈
              fixedPointClosure U := by
    intro k hOp n t ht Γ hΓ a b ε hab
    induction t with
    | var j =>
      have hEq : banachBound (termPattern (Ω := MuSig Ω) (Term.var j)) ε = ε j := by
        ext; simp
      rw [hEq]
      exact hab j
    | app op args ih =>
      simp only [Term.subst_app]
      have hop : muOpRank op ≤ k := le_trans (le_max_left _ _) ht
      let δ : Fin _ → ℝ≥0 := fun j ↦ banachBound (termPattern (args j)) ε
      have hstep := hOp op hop (a := fun j ↦ (args j).subst a) (b := fun j ↦ (args j).subst b)
        (ε := δ) fun j ↦ ih j (by
          have hsup : muRank (args j) ≤ Finset.univ.sup (fun i ↦ muRank (args i)) :=
            Finset.le_sup (f := fun i ↦ muRank (args i)) (Finset.mem_univ j)
          exact le_trans (le_trans hsup (le_max_right _ _)) ht)
      have hEq : banachBound ((MuSig Ω).pattern op) δ =
          banachBound (termPattern (.app op args)) ε := by
        ext; simp [δ, BanachPattern.eval_comp]
      rwa [hEq] at hstep
  have hRankLift : ∀ {k n : ℕ} (t : Term (levelSig Ω k).toSignature (Fin n)),
      muRank (liftLevelTerm t) ≤ k := by
    intro k n t
    induction t with
    | var _ => exact Nat.zero_le k
    | app op args ih =>
      simp only [liftLevelTerm, Term.mapSig_app, muRank]
      refine max_le ?_ (Finset.sup_le fun j _ ↦ ih j)
      clear args ih
      induction k with
      | zero => exact le_rfl
      | succ k ihk =>
        cases op with
        | inl op' => exact Nat.le_succ_of_le (ihk op')
        | inr data => exact le_rfl
  intro k
  induction k with
  | zero =>
    have hOp0 :
        ∀ {n : ℕ} (op : (MuSig Ω).Op n), muOpRank op ≤ 0 →
          ∀ {Γ : Set (QEq (Term (MuSig Ω).toSignature X))} {hΓ : Γ.Countable}
            {a b : Fin n → Term (MuSig Ω).toSignature X} {ε : Fin n → ℝ≥0},
            (∀ j, ⟨Γ, hΓ, ⟨a j, b j, ε j⟩⟩ ∈ fixedPointClosure U) →
            ⟨Γ, hΓ, ⟨.app op a, .app op b, banachBound ((MuSig Ω).pattern op) ε⟩⟩ ∈
              fixedPointClosure U := by
      intro n op hop Γ hΓ a b ε hab
      cases op with
      | inl f =>
        have hB : Judgement.ofFin (fun j ↦ ⟨a j, b j, ε j⟩)
            ⟨.app (liftBaseOp f) a, .app (liftBaseOp f) b, banachBound (Ω.pattern f) ε⟩ ∈
            fixedPointClosure U :=
          subset_qeClosure _ (Or.inl (Or.inr (Or.inr ⟨n, f, a, b, ε, rfl⟩)))
        refine (isQETheory_fixedPointClosure U).cut
          (Set.range fun j ↦ ⟨a j, b j, ε j⟩) (Set.countable_range _) Γ hΓ _ hB ?_
        rintro _ ⟨j, rfl⟩
        exact hab j
      | inr data =>
        simp [muOpRank] at hop
    exact ⟨hOp0, hTermOfOp hOp0⟩
  | succ k ih =>
    have hOpS :
        ∀ {n : ℕ} (op : (MuSig Ω).Op n), muOpRank op ≤ k + 1 →
          ∀ {Γ : Set (QEq (Term (MuSig Ω).toSignature X))} {hΓ : Γ.Countable}
            {a b : Fin n → Term (MuSig Ω).toSignature X} {ε : Fin n → ℝ≥0},
            (∀ j, ⟨Γ, hΓ, ⟨a j, b j, ε j⟩⟩ ∈ fixedPointClosure U) →
            ⟨Γ, hΓ, ⟨.app op a, .app op b, banachBound ((MuSig Ω).pattern op) ε⟩⟩ ∈
              fixedPointClosure U := by
      intro n op hop Γ hΓ a b ε hab
      cases op with
      | inl f => exact ih.1 (Sum.inl f) (Nat.zero_le k) hab
      | inr data =>
        rcases data with ⟨m, i, body, ⟨hc⟩⟩
        have hmk : m ≤ k := Nat.le_of_succ_le_succ hop
        let fLift : Term (MuSig Ω).toSignature (Fin (n + 1)) := liftLevelTerm body
        have hfRank : muRank fLift ≤ k := le_trans (hRankLift body) hmk
        have hhc : (termPattern fLift).IsContractive i := by
          simpa [fLift, termPattern_liftLevelTerm] using hc
        have hBf : ∀ {Γ' : Set (QEq (Term (MuSig Ω).toSignature X))} {hΓ' : Γ'.Countable}
            {p q : Fin (n + 1) → Term (MuSig Ω).toSignature X} {ε' : Fin (n + 1) → ℝ≥0},
            (∀ j, ⟨Γ', hΓ', ⟨p j, q j, ε' j⟩⟩ ∈ fixedPointClosure U) →
            ⟨Γ', hΓ', ⟨fLift.subst p, fLift.subst q, banachBound (termPattern fLift) ε'⟩⟩ ∈
              fixedPointClosure U :=
          fun hpq ↦ ih.2 fLift hfRank hpq
        have hApp : ∀ (u : Term (MuSig Ω).toSignature X)
            (params : Fin n → Term (MuSig Ω).toSignature X) (δ : ℝ≥0),
            Judgement.single
              ⟨u, fLift.subst (Fin.insertNth (α := fun _ ↦ _) i u params), δ⟩
              ⟨u, Term.app (Sum.inr ⟨m, i, body, ⟨hc⟩⟩) params,
                approxRadius (termPattern fLift) i hhc δ⟩ ∈ fixedPointClosure U := by
          intro u params δ
          have hmem : Judgement.single
              ⟨u, fLift.subst (Fin.insertNth (α := fun _ ↦ _) i u params), δ⟩
              ⟨u, Term.app (Sum.inr ⟨m, i, body, ⟨hc⟩⟩) params,
                approxRadius (termPattern body) i hc δ⟩ ∈ fixedPointClosure U :=
            subset_qeClosure _ (Or.inr ⟨n, m, i, body, hc, u, params, δ, rfl⟩)
          have hrad : approxRadius (termPattern fLift) i hhc δ =
              approxRadius (termPattern body) i hc δ := by
            ext; simp [fLift, termPattern_liftLevelTerm]
          rwa [hrad]
        have hres := banach_of_mu_op (isQETheory_fixedPointClosure U)
          (oneBound_mem_fixedPointClosure U) i hhc hBf
          (fun params ↦ Term.app (Sum.inr ⟨m, i, body, ⟨hc⟩⟩) params) hApp hab
        have hpat : banachBound ((termPattern fLift).mu i hhc) ε =
            banachBound ((MuSig Ω).pattern (Sum.inr ⟨m, i, body, ⟨hc⟩⟩)) ε := by
          have hpatEq : (termPattern fLift).mu i hhc =
              (MuSig Ω).pattern (Sum.inr ⟨m, i, body, ⟨hc⟩⟩) := by
            ext α
            simp only [MuSig, BanachPattern.mem_mu_iff]
            constructor
            · rintro ⟨β, hβ, rfl⟩
              have hβ' : β ∈ (termPattern body).tuples := by
                rwa [← termPattern_liftLevelTerm]
              exact ⟨β, hβ', rfl⟩
            · rintro ⟨β, hβ, rfl⟩
              refine ⟨β, ?_, rfl⟩
              change β ∈ (termPattern (liftLevelTerm body)).tuples
              rwa [termPattern_liftLevelTerm]
          rw [hpatEq]
        rwa [hpat] at hres
    exact ⟨hOpS, hTermOfOp hOpS⟩

/-- **Remark `signature`** (`main.tex:1288-1297`): `fixedPointClosure U` is itself a Banach theory
over the extended Banach signature `MuSig Ω`! -/
public theorem isBanachTheory_fixedPointClosure (U : Set (Judgement (Term Ω.toSignature X))) :
    IsBanachTheory (fixedPointClosure U) where
  toIsQETheory := isQETheory_fixedPointClosure U
  oneBound := oneBound_mem_fixedPointClosure U
  banach op _ _ _ :=
    (banach_muOp_le_rank U (muOpRank op)).1 op le_rfl fun j ↦
      (isQETheory_fixedPointClosure U).assumpt _ _ _ ⟨j, rfl⟩

/-- Syntactic Banach rule for every `n`-ary term in `Ω̂^μ X` inside `U^μ`
(`Remark signature`, `main.tex:1288-1297`). -/
public theorem banach_muTerm_mem (U : Set (Judgement (Term Ω.toSignature X)))
    {Γ : Set (QEq (Term (MuSig Ω).toSignature X))} {hΓ : Γ.Countable}
    {n : ℕ} (t : Term (MuSig Ω).toSignature (Fin n))
    {a b : Fin n → Term (MuSig Ω).toSignature X} {ε : Fin n → ℝ≥0}
    (h : ∀ j, ⟨Γ, hΓ, ⟨a j, b j, ε j⟩⟩ ∈ fixedPointClosure U) :
    ⟨Γ, hΓ, ⟨t.subst a, t.subst b, banachBound (termPattern t) ε⟩⟩ ∈ fixedPointClosure U :=
  banach_term_mem (isBanachTheory_fixedPointClosure U) t h

/-- **Theorem `Banach` (1)** (`main.tex:1137`):
`{y =_ε z} ⊢ [f]_i^k(y) =_{ε a^k} [f]_i^k(z) ∈ U^μ`. -/
public theorem banach_iter_lipschitz (U : Set (Judgement (Term Ω.toSignature X))) {n : ℕ}
    (f : Term (MuSig Ω).toSignature (Fin (n + 1))) (i : Fin (n + 1))
    (params : Fin n → Term (MuSig Ω).toSignature X)
    (y z : Term (MuSig Ω).toSignature X) (ε : ℝ≥0) (k : ℕ) :
    let a : ℝ≥0 := ⟨(termPattern f).coeffMax i, (termPattern f).coeffMax_nonneg i⟩
    Judgement.single ⟨y, z, ε⟩
      ⟨iterSlot f i params y k, iterSlot f i params z k, ε * a ^ k⟩ ∈ fixedPointClosure U :=
  banach_iter_lipschitz_of (isQETheory_fixedPointClosure U) i
    (banach_muTerm_mem U f) params
    ((isQETheory_fixedPointClosure U).assumpt _ _ _ (Set.mem_singleton _)) k

/-- **Theorem `Banach` (2)** (`main.tex:1138-1139`):
`{y =_ε f(y)} ⊢ [f]_i^k(y) =_{ε a^k (1 - a^l)/(1 - a)} [f]_i^{k+l}(y) ∈ U^μ`. -/
public theorem banach_iter_cauchy_rate (U : Set (Judgement (Term Ω.toSignature X))) {n : ℕ}
    (f : Term (MuSig Ω).toSignature (Fin (n + 1))) (i : Fin (n + 1))
    (hc : (termPattern f).IsContractive i)
    (params : Fin n → Term (MuSig Ω).toSignature X)
    (y : Term (MuSig Ω).toSignature X) (ε : ℝ≥0) (k l : ℕ) :
    let a : ℝ := (termPattern f).coeffMax i
    let r : ℝ≥0 := ⟨(ε : ℝ) * a ^ k * ((1 - a ^ l) / (1 - a)), by
      have ha0 : 0 ≤ a := (termPattern f).coeffMax_nonneg i
      have ha1 : a < 1 := (BanachPattern.isContractive_iff_coeffMax_lt_one _ i).1 hc
      have hpow : a ^ l ≤ 1 := pow_le_one₀ ha0 ha1.le
      exact mul_nonneg (mul_nonneg ε.coe_nonneg (pow_nonneg ha0 k))
        (div_nonneg (by linarith) (by linarith))⟩
    Judgement.single
      ⟨y, f.subst (Fin.insertNth (α := fun _ ↦ _) i y params), ε⟩
      ⟨iterSlot f i params y k, iterSlot f i params y (k + l), r⟩ ∈ fixedPointClosure U :=
  banach_iter_cauchy_rate_of (isQETheory_fixedPointClosure U) i hc
    (banach_muTerm_mem U f) params
    ((isQETheory_fixedPointClosure U).assumpt _ _ _ (Set.mem_singleton _)) k l

/-- **Theorem `Banach` (3)** (`main.tex:1141-1142`):
for every `ε > 0`, `∃ k ≥ 1, ∀ m, ⊢ [f]_i^k(s) =_ε [f]_i^{k+m}(s) ∈ U^μ`. -/
public theorem banach_iter_cauchy (U : Set (Judgement (Term Ω.toSignature X))) {n : ℕ}
    (f : Term (MuSig Ω).toSignature (Fin (n + 1))) (i : Fin (n + 1))
    (hc : (termPattern f).IsContractive i)
    (params : Fin n → Term (MuSig Ω).toSignature X) (s : Term (MuSig Ω).toSignature X)
    {ε : ℝ≥0} (hε : 0 < ε) :
    ∃ k : ℕ, 1 ≤ k ∧ ∀ m : ℕ,
      Judgement.uncond ⟨iterSlot f i params s k, iterSlot f i params s (k + m), ε⟩ ∈
        fixedPointClosure U :=
  banach_iter_cauchy_of (isQETheory_fixedPointClosure U) (oneBound_mem_fixedPointClosure U)
    i hc (banach_muTerm_mem U f) params s hε

/-- **Theorem `Banach` (4)** (`main.tex:1143-1144`):
for every `ε > 0`, `∃ k ≥ 1, ∀ m, ⊢ [f]_i^{k+m}(s) =_ε (μ i. f)(params) ∈ U^μ`. -/
public theorem banach_iter_approx_mu (U : Set (Judgement (Term Ω.toSignature X))) {n : ℕ}
    (f : Term (MuSig Ω).toSignature (Fin (n + 1))) (i : Fin (n + 1))
    (hc : (termPattern f).IsContractive i)
    (params : Fin n → Term (MuSig Ω).toSignature X) (s : Term (MuSig Ω).toSignature X)
    {ε : ℝ≥0} (hε : 0 < ε) :
    ∃ k : ℕ, 1 ≤ k ∧ ∀ m : ℕ,
      Judgement.uncond ⟨iterSlot f i params s (k + m), muTerm i f hc params, ε⟩ ∈
        fixedPointClosure U :=
  banach_iter_approx_mu_of (isQETheory_fixedPointClosure U) (oneBound_mem_fixedPointClosure U)
    i hc (banach_muTerm_mem U f) (muTerm i f hc)
    (fun u p δ ↦ approx_mem_fixedPointClosure U i f hc u p δ) params s hε

/-- **Corollary `mu-limit`** (`main.tex:1168-1174`): the sequence `([f]_i^k(s))_{k ≥ 1}` converges
in `U^μ` to `(μ i. f)(params)`, and any limit `L` satisfies `⊢ L =_0 (μ i. f)(params) ∈ U^μ`. -/
public theorem mu_is_limit (U : Set (Judgement (Term Ω.toSignature X))) {n : ℕ}
    (f : Term (MuSig Ω).toSignature (Fin (n + 1))) (i : Fin (n + 1))
    (hc : (termPattern f).IsContractive i)
    (params : Fin n → Term (MuSig Ω).toSignature X) (s : Term (MuSig Ω).toSignature X) :
    IsLimit (fixedPointClosure U) (fun k ↦ iterSlot f i params s (k + 1)) (muTerm i f hc params) ∧
    ∀ L : Term (MuSig Ω).toSignature X,
      IsLimit (fixedPointClosure U) (fun k ↦ iterSlot f i params s (k + 1)) L →
      Judgement.uncond ⟨L, muTerm i f hc params, 0⟩ ∈ fixedPointClosure U := by
  have hlim : IsLimit (fixedPointClosure U)
      (fun k ↦ iterSlot f i params s (k + 1)) (muTerm i f hc params) := by
    intro ε hε
    obtain ⟨k, hk1, hkm⟩ := banach_iter_approx_mu U f i hc params s hε
    refine ⟨k, fun j hj ↦ ?_⟩
    have hEq : k + (j + 1 - k) = j + 1 := by omega
    simpa [hEq] using hkm (j + 1 - k)
  exact ⟨hlim, fun L hL ↦ limit_unique (isQETheory_fixedPointClosure U) hL hlim⟩

/-- **Theorem `fixed-point` (1)** (`main.tex:1184-1185`):
`⊢ (μ i. f)(params) =_0 f(params[(μ i. f)(params) / i]) ∈ U^μ`. -/
public theorem parametric_fixed_point_unfold (U : Set (Judgement (Term Ω.toSignature X))) {n : ℕ}
    (f : Term (MuSig Ω).toSignature (Fin (n + 1))) (i : Fin (n + 1))
    (hc : (termPattern f).IsContractive i)
    (params : Fin n → Term (MuSig Ω).toSignature X) :
    Judgement.uncond
      ⟨muTerm i f hc params,
       f.subst (Fin.insertNth (α := fun _ ↦ _) i (muTerm i f hc params) params), 0⟩ ∈
      fixedPointClosure U :=
  parametric_fixed_point_unfold_of (isQETheory_fixedPointClosure U)
    (oneBound_mem_fixedPointClosure U) i hc (banach_muTerm_mem U f) (muTerm i f hc)
    (fun u p δ ↦ approx_mem_fixedPointClosure U i f hc u p δ) params

/-- **Theorem `fixed-point` (2)** (`main.tex:1186`):
`{s =_0 f(params[s / i])} ⊢ s =_0 (μ i. f)(params) ∈ U^μ`. -/
public theorem parametric_fixed_point_unique (U : Set (Judgement (Term Ω.toSignature X))) {n : ℕ}
    (f : Term (MuSig Ω).toSignature (Fin (n + 1))) (i : Fin (n + 1))
    (hc : (termPattern f).IsContractive i)
    (params : Fin n → Term (MuSig Ω).toSignature X) (s : Term (MuSig Ω).toSignature X) :
    Judgement.single
      ⟨s, f.subst (Fin.insertNth (α := fun _ ↦ _) i s params), 0⟩
      ⟨s, muTerm i f hc params, 0⟩ ∈ fixedPointClosure U := by
  have happ := approx_mem_fixedPointClosure U i f hc s params 0
  have hrad : approxRadius (termPattern f) i hc 0 = 0 := by
    ext
    simp
  rwa [hrad] at happ

end MuTheoryResults

end Papers.arxiv_2106_15932
