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

public import Papers.arxiv_2106_15932.BanachPattern
public import Papers.arxiv_2106_15932.QuantitativeLogic

import Mathlib.Basic.NNReal.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Embedding.Basic

/-!
# Banach Quantitative Theories

Formalization of Section 4 (`Banach Quantitative Theories`, `main.tex:996-1064`) of Radu Mardare,
Prakash Panangaden, and Gordon Plotkin, *"Fixed-Points for Quantitative Equational Logics"*
(`arXiv:2106.15932`).

## Main definitions

* `Papers.arxiv_2106_15932.BanachSignature` and `termPattern`:
  signatures annotated with Banach patterns and their extension to arbitrary `n`-ary terms
  (`main.tex:1002-1020`).
* `Papers.arxiv_2106_15932.contractTerm` and `spliceTerm`:
  term-level variable contraction and operadic substitution (`main.tex:1011-1017`).
* `Papers.arxiv_2106_15932.IsBanachTheory` and `banachClosure`:
  Banach closure `U^B` and Banach theories (`main.tex:1023-1046`).

## Main results

* `Papers.arxiv_2106_15932.banach_term_rule` and `banach_term_mem`: syntactic Banach pattern
  rule for all terms in a Banach theory (`Lemma Banach`, `main.tex:1051-1057`).
* `Papers.arxiv_2106_15932.banach_model_admitsPattern_of_infinite` and
  `eval_admitsBanachPattern`: every model of a Banach theory satisfies the Banach pattern of every
  term (`Corollary`, `main.tex:1059-1064`).
-/

public section

namespace Papers.arxiv_2106_15932

open scoped NNReal

universe u v w

/-! ### Section 4: Banach signatures and term patterns (`main.tex:1002-1020`) -/

/-- A Banach signature assigns an arity `n` and a Banach pattern `θ : BanachPattern n` to each
operation symbol (`main.tex:1002-1003`). -/
public structure BanachSignature extends Signature.{u} where
  /-- Banach pattern associated with each `n`-ary operation symbol. -/
  pattern : ∀ {n : ℕ}, Op n → BanachPattern n

/-- Structural Banach pattern of an `n`-ary term `t : Term Ω.toSignature (Fin n)`
(`main.tex:1005-1017`). -/
public noncomputable def termPattern {Ω : BanachSignature.{u}} {n : ℕ} :
    Term Ω.toSignature (Fin n) → BanachPattern n
  | .var k => BanachPattern.singleUnit k
  | .app f args => (Ω.pattern f).comp (fun j ↦ termPattern (args j))

@[simp]
public theorem termPattern_var {Ω : BanachSignature.{u}} {n : ℕ} (k : Fin n) :
    termPattern (Ω := Ω) (Term.var k) = BanachPattern.singleUnit k := by rfl

@[simp]
public theorem termPattern_app {Ω : BanachSignature.{u}} {m n : ℕ} (f : Ω.Op m)
    (args : Fin m → Term Ω.toSignature (Fin n)) :
    termPattern (Ω := Ω) (Term.app f args) =
      (Ω.pattern f).comp (fun j ↦ termPattern (args j)) := by rfl

/-- `termPattern` commutes with `Term.mapSig` along a pattern-preserving signature morphism. -/
public theorem termPattern_mapSig {Ω₁ Ω₂ : BanachSignature.{u}}
    (φ : ∀ {n : ℕ}, Ω₁.Op n → Ω₂.Op n) (hφ : ∀ {n} (f : Ω₁.Op n), Ω₂.pattern (φ f) = Ω₁.pattern f)
    {n : ℕ} (t : Term Ω₁.toSignature (Fin n)) :
    termPattern (Ω := Ω₂) (t.mapSig φ) = termPattern (Ω := Ω₁) t := by
  induction t with
  | var k => rfl
  | app f args ih =>
    simp only [Term.mapSig_app, termPattern_app, hφ]
    congr 1
    funext j
    exact ih j

/-- Composition inequality for `termPattern`: the structural pattern of `t.subst g` is always
dominated by `(termPattern t).comp (fun j ↦ termPattern (g j))`. -/
public theorem eval_termPattern_subst_le {Ω : BanachSignature.{u}} {n m : ℕ}
    (t : Term Ω.toSignature (Fin n)) (g : Fin n → Term Ω.toSignature (Fin m))
    (ε : Fin m → ℝ) :
    (termPattern (t.subst g)).eval ε ≤
      ((termPattern t).comp (fun j ↦ termPattern (g j))).eval ε := by
  induction t with
  | var k =>
    simp [BanachPattern.eval_comp]
  | app f args ih =>
    simp only [Term.subst_app, termPattern_app, BanachPattern.eval_comp]
    refine (Ω.pattern f).eval_mono fun j ↦ ?_
    simpa only [BanachPattern.eval_comp] using ih j

/-- For variable-renaming substitutions `fun k ↦ Term.var (π k)`, `eval` of `termPattern` is
exact. -/
public theorem eval_termPattern_rename {Ω : BanachSignature.{u}} {n m : ℕ}
    (t : Term Ω.toSignature (Fin n)) (π : Fin n → Fin m) (ε : Fin m → ℝ) :
    (termPattern (t.subst fun k ↦ Term.var (π k))).eval ε =
      (termPattern t).eval (fun k ↦ ε (π k)) := by
  induction t with
  | var k =>
    simp
  | app f args ih =>
    simp only [Term.subst_app, termPattern_app, BanachPattern.eval_comp]
    congr 1
    funext j
    exact ih j

/-- Contraction of an `(n + 1)`-ary term identifying variables `i < j`. -/
@[expose]
public def contractTerm {Ω : Signature.{u}} {n : ℕ} (t : Term Ω (Fin (n + 1)))
    {i j : Fin (n + 1)} (hij : i < j) : Term Ω (Fin n) :=
  t.subst (contractArg hij Term.var)

/-- Contraction preserves evaluation of `termPattern` identically (`main.tex:1011`). -/
public theorem eval_termPattern_contractTerm {Ω : BanachSignature.{u}} {n : ℕ}
    (t : Term Ω.toSignature (Fin (n + 1))) {i j : Fin (n + 1)} (hij : i < j) (ε : Fin n → ℝ) :
    (termPattern (contractTerm t hij)).eval ε = ((termPattern t).contract hij).eval ε := by
  rw [BanachPattern.eval_contract]
  have hArg : contractArg hij (Term.var (Ω := Ω.toSignature)) =
      fun k ↦ Term.var (contractArg hij id k) := by
    funext k
    refine Fin.succAboveCases j ?_ ?_ k
    · simp
    · intro r; simp
  change (termPattern (t.subst (contractArg hij Term.var))).eval ε = _
  rw [hArg, eval_termPattern_rename]
  congr 1
  funext k
  refine Fin.succAboveCases j ?_ ?_ k
  · simp
  · intro r; simp

/-- Splicing an `m`-ary term `g` into slot `i` of an `(n + 1)`-ary term `f`. -/
@[expose]
public def spliceTerm {Ω : Signature.{u}} {n m : ℕ}
    (f : Term Ω (Fin (n + 1))) (i : Fin (n + 1)) (g : Term Ω (Fin m)) :
    Term Ω (Fin (n + m)) :=
  f.subst (Fin.insertNth (α := fun _ ↦ Term Ω (Fin (n + m))) i
    (g.subst (fun l ↦ Term.var (spliceIdx i l)))
    (fun r ↦ Term.var (spliceEquiv i m (Sum.inl r))))

/-- The Banach pattern of `spliceTerm f i g` is dominated by the operadic substitution
`(termPattern f).operadicSubst i (termPattern g)`. -/
public theorem eval_termPattern_spliceTerm_le {Ω : BanachSignature.{u}} {n m : ℕ}
    (f : Term Ω.toSignature (Fin (n + 1))) (i : Fin (n + 1)) (g : Term Ω.toSignature (Fin m))
    (ε : Fin (n + m) → ℝ) :
    (termPattern (spliceTerm f i g)).eval ε ≤
      ((termPattern f).operadicSubst i (termPattern g)).eval ε := by
  rw [BanachPattern.eval_operadicSubst]
  calc
    (termPattern (spliceTerm f i g)).eval ε
        ≤ ((termPattern f).comp (fun k ↦ termPattern
            (Fin.insertNth (α := fun _ ↦ Term Ω.toSignature (Fin (n + m))) i
              (g.subst (fun l ↦ Term.var (spliceIdx i l)))
              (fun r ↦ Term.var (spliceEquiv i m (Sum.inl r))) k))).eval ε :=
          eval_termPattern_subst_le f _ ε
    _ = (termPattern f).eval (fun k ↦ (termPattern
            (Fin.insertNth (α := fun _ ↦ Term Ω.toSignature (Fin (n + m))) i
              (g.subst (fun l ↦ Term.var (spliceIdx i l)))
              (fun r ↦ Term.var (spliceEquiv i m (Sum.inl r))) k)).eval ε) :=
          BanachPattern.eval_comp _ _ _
    _ = (termPattern f).eval (Fin.insertNth (α := fun _ ↦ ℝ) i
          ((termPattern g).eval (fun l ↦ ε (spliceIdx i l)))
          (fun r ↦ ε (spliceEquiv i m (Sum.inl r)))) := by
          congr 1
          funext k
          refine Fin.succAboveCases i ?_ ?_ k
          · simp [eval_termPattern_rename]
          · intro r
            simp

/-- `coeffMax` of `spliceTerm f i g` at slot `i + j` is bounded by
`(termPattern f).coeffMax i * (termPattern g).coeffMax j`. -/
public theorem coeffMax_termPattern_spliceTerm_le {Ω : BanachSignature.{u}} {n m : ℕ}
    (f : Term Ω.toSignature (Fin (n + 1))) (i : Fin (n + 1)) (g : Term Ω.toSignature (Fin m))
    (j : Fin m) :
    (termPattern (spliceTerm f i g)).coeffMax (spliceIdx i j) ≤
      (termPattern f).coeffMax i * (termPattern g).coeffMax j := by
  rw [BanachPattern.coeffMax_eq_eval_single, ← BanachPattern.coeffMax_operadicSubst,
    BanachPattern.coeffMax_eq_eval_single]
  exact eval_termPattern_spliceTerm_le f i g _

/-! ### Banach closure and Banach theories (`main.tex:1023-1064`) -/

/-- Nonnegative real bound `δ = max_{α ∈ θ} ∑ i, α_i ε_i` as an `ℝ≥0` for `ε : Fin n → ℝ≥0`. -/
public noncomputable def banachBound {n : ℕ} (θ : BanachPattern n) (ε : Fin n → ℝ≥0) : ℝ≥0 :=
  ⟨θ.eval (fun i ↦ (ε i : ℝ)), θ.eval_nonneg (fun i ↦ (ε i).coe_nonneg)⟩

@[simp]
public theorem coe_banachBound {n : ℕ} (θ : BanachPattern n) (ε : Fin n → ℝ≥0) :
    (banachBound θ ε : ℝ) = θ.eval (fun i ↦ (ε i : ℝ)) := by rfl

/-- A quantitative equational theory `U` over a Banach signature `Ω` is a Banach theory iff it
contains `(1-bound)` and `(Banach)` (`main.tex:1023-1046`). -/
public structure IsBanachTheory {Ω : BanachSignature.{u}} {X : Type v}
    (U : Set (Judgement (Term Ω.toSignature X))) : Prop extends IsQETheory U where
  /-- `(1-bound)`: `⊢ s =_1 t` for all terms `s, t`. -/
  oneBound : ∀ s t : Term Ω.toSignature X, Judgement.uncond ⟨s, t, 1⟩ ∈ U
  /-- `(Banach)`: `{s_i =_{ε_i} t_i} ⊢ f(s) =_δ f(t)` for every `f : n : θ ∈ Ω`. -/
  banach : ∀ {n : ℕ} (f : Ω.Op n) (s t : Fin n → Term Ω.toSignature X) (ε : Fin n → ℝ≥0),
    Judgement.ofFin (fun i ↦ ⟨s i, t i, ε i⟩)
      ⟨.app f s, .app f t, banachBound (Ω.pattern f) ε⟩ ∈ U

/-- The `(1-bound)` and `(Banach)` axiom set over a Banach signature `Ω` and variables `X`. -/
@[expose]
public def banachAxioms (Ω : BanachSignature.{u}) (X : Type v) :
    Set (Judgement (Term Ω.toSignature X)) :=
  { J | (∃ s t : Term Ω.toSignature X, J = Judgement.uncond ⟨s, t, 1⟩) ∨
        (∃ (n : ℕ) (f : Ω.Op n) (s t : Fin n → Term Ω.toSignature X) (ε : Fin n → ℝ≥0),
          J = Judgement.ofFin (fun i ↦ ⟨s i, t i, ε i⟩)
            ⟨.app f s, .app f t, banachBound (Ω.pattern f) ε⟩) }

/-- The Banach closure `U^B` of a set `U` of judgements (`main.tex:1023-1039`). -/
@[expose]
public def banachClosure {Ω : BanachSignature.{u}} {X : Type v}
    (U : Set (Judgement (Term Ω.toSignature X))) :
    Set (Judgement (Term Ω.toSignature X)) :=
  qeClosure (U ∪ banachAxioms Ω X)

/-- `U ⊆ banachClosure U`. -/
public theorem subset_banachClosure {Ω : BanachSignature.{u}} {X : Type v}
    (U : Set (Judgement (Term Ω.toSignature X))) : U ⊆ banachClosure U :=
  Set.Subset.trans Set.subset_union_left (subset_qeClosure _)

/-- `banachClosure U` is a Banach theory. -/
public theorem isBanachTheory_banachClosure {Ω : BanachSignature.{u}} {X : Type v}
    (U : Set (Judgement (Term Ω.toSignature X))) : IsBanachTheory (banachClosure U) where
  toIsQETheory := isQETheory_qeClosure _
  oneBound s t := subset_qeClosure _ (Or.inr (Or.inl ⟨s, t, rfl⟩))
  banach f s t ε := subset_qeClosure _ (Or.inr (Or.inr ⟨_, f, s, t, ε, rfl⟩))

/-- `banachClosure U` is the smallest Banach theory containing `U`. -/
public theorem banachClosure_minimal {Ω : BanachSignature.{u}} {X : Type v}
    {U V : Set (Judgement (Term Ω.toSignature X))} (hUV : U ⊆ V) (hV : IsBanachTheory V) :
    banachClosure U ⊆ V := by
  refine qeClosure_minimal ?_ hV.toIsQETheory
  rintro J (hJ | (⟨s, t, rfl⟩ | ⟨n, f, s, t, ε, rfl⟩))
  · exact hUV hJ
  · exact hV.oneBound s t
  · exact hV.banach f s t ε

/-- `U` is a Banach theory iff `U = banachClosure U` (`main.tex:1043-1046`). -/
public theorem isBanachTheory_iff_eq_banachClosure {Ω : BanachSignature.{u}} {X : Type v}
    (U : Set (Judgement (Term Ω.toSignature X))) :
    IsBanachTheory U ↔ U = banachClosure U := by
  constructor
  · intro hU
    exact Set.Subset.antisymm (subset_banachClosure U) (banachClosure_minimal Set.Subset.rfl hU)
  · intro hEq
    rw [hEq]
    exact isBanachTheory_banachClosure U

/-- **Lemma `Banach`** (`main.tex:1051-1057`): in any Banach theory `U`, every `n`-ary term
`t : Term Ω.toSignature (Fin n)` satisfies the Banach rule for its pattern `termPattern t`,
under any countable premise set `Γ`. -/
public theorem banach_term_mem {Ω : BanachSignature.{u}} {X : Type v}
    {U : Set (Judgement (Term Ω.toSignature X))} (hU : IsBanachTheory U)
    {Γ : Set (QEq (Term Ω.toSignature X))} {hΓ : Γ.Countable}
    {n : ℕ} (t : Term Ω.toSignature (Fin n)) {a b : Fin n → Term Ω.toSignature X}
    {ε : Fin n → ℝ≥0} (h : ∀ i, ⟨Γ, hΓ, ⟨a i, b i, ε i⟩⟩ ∈ U) :
    ⟨Γ, hΓ, ⟨t.subst a, t.subst b, banachBound (termPattern t) ε⟩⟩ ∈ U := by
  induction t with
  | var k =>
    have hEq : banachBound (termPattern (Ω := Ω) (Term.var k)) ε = ε k := by
      ext
      simp
    rw [hEq]
    exact h k
  | app f args ih =>
    simp only [Term.subst_app]
    let δ : Fin _ → ℝ≥0 := fun j ↦ banachBound (termPattern (args j)) ε
    have hstep : ⟨Γ, hΓ, ⟨.app f (fun j ↦ (args j).subst a),
        .app f (fun j ↦ (args j).subst b), banachBound (Ω.pattern f) δ⟩⟩ ∈ U := by
      refine hU.toIsQETheory.cut (Set.range fun j ↦ ⟨(args j).subst a, (args j).subst b, δ j⟩)
        (Set.countable_range _) Γ hΓ _ (hU.banach f _ _ δ) ?_
      rintro _ ⟨j, rfl⟩
      exact ih j
    have hEq : banachBound (Ω.pattern f) δ = banachBound (termPattern (.app f args)) ε := by
      ext
      simp [δ, BanachPattern.eval_comp]
    rwa [hEq] at hstep

/-- **Lemma `Banach`** in exact judgement form (`main.tex:1051-1057`). -/
public theorem banach_term_rule {Ω : BanachSignature.{u}} {X : Type v}
    {U : Set (Judgement (Term Ω.toSignature X))} (hU : IsBanachTheory U)
    {n : ℕ} (t : Term Ω.toSignature (Fin n)) (a b : Fin n → Term Ω.toSignature X)
    (ε : Fin n → ℝ≥0) :
    Judgement.ofFin (fun i ↦ ⟨a i, b i, ε i⟩)
      ⟨t.subst a, t.subst b, banachBound (termPattern t) ε⟩ ∈ U :=
  banach_term_mem hU t fun i ↦ hU.toIsQETheory.assumpt _ _ _ ⟨i, rfl⟩

private noncomputable def finSumEmbedding {X : Type v} [Infinite X] (n : ℕ) :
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

/-- **Corollary** (`main.tex:1059-1064`): in any quantitative algebra model `A` of a Banach theory
`U` (over an infinite variable set `X`), every `n`-ary term `t` admits its Banach pattern
`termPattern t`. -/
public theorem banach_model_admitsPattern_of_infinite {Ω : BanachSignature.{u}} {X : Type v}
    [Infinite X] {U : Set (Judgement (Term Ω.toSignature X))} (hU : IsBanachTheory U)
    (A : QuantAlgebra.{u, w} Ω.toSignature) (hA : A.Models U)
    {n : ℕ} (t : Term Ω.toSignature (Fin n)) :
    @AdmitsBanachPattern A.carrier A.carrier A.metricSpace.toPseudoMetricSpace
      A.metricSpace.toPseudoMetricSpace n (fun a ↦ t.eval A.interp a) (termPattern t) := by
  classical
  let _ : MetricSpace A.carrier := A.metricSpace
  intro a b
  cases n with
  | zero =>
    have heq : t.eval (fun f args ↦ A.interp f args) a =
        t.eval (fun f args ↦ A.interp f args) b := by
      congr 1
      funext i
      exact Fin.elim0 i
    change dist (t.eval (fun f args ↦ A.interp f args) a)
      (t.eval (fun f args ↦ A.interp f args) b) ≤ _
    rw [heq, dist_self]
    exact (termPattern t).eval_nonneg fun i ↦ Fin.elim0 i
  | succ m =>
    let emb : Fin (m + 1) ⊕ Fin (m + 1) ↪ X := finSumEmbedding (m + 1)
    let xs : Fin (m + 1) → Term Ω.toSignature X := fun i ↦ Term.var (emb (Sum.inl i))
    let ys : Fin (m + 1) → Term Ω.toSignature X := fun i ↦ Term.var (emb (Sum.inr i))
    let ε : Fin (m + 1) → ℝ≥0 := fun i ↦ ⟨dist (a i) (b i), dist_nonneg⟩
    let α' : X → A.carrier := fun x ↦
      if h1 : ∃ i : Fin (m + 1), emb (Sum.inl i) = x then a h1.choose
      else if h2 : ∃ i : Fin (m + 1), emb (Sum.inr i) = x then b h2.choose
      else a 0
    have hα_inl : ∀ i : Fin (m + 1), α' (emb (Sum.inl i)) = a i := by
      intro i
      have hex : ∃ k : Fin (m + 1), emb (Sum.inl k) = emb (Sum.inl i) := ⟨i, rfl⟩
      simp only [α', hex, ↓reduceDIte]
      exact congrArg a (Sum.inl.inj (emb.injective hex.choose_spec))
    have hα_inr : ∀ i : Fin (m + 1), α' (emb (Sum.inr i)) = b i := by
      intro i
      have hnot : ¬ ∃ k : Fin (m + 1), emb (Sum.inl k) = emb (Sum.inr i) := by
        rintro ⟨k, hk⟩
        have h := emb.injective hk
        nomatch h
      have hex : ∃ k : Fin (m + 1), emb (Sum.inr k) = emb (Sum.inr i) := ⟨i, rfl⟩
      simp only [α', hnot, ↓reduceDIte, hex]
      exact congrArg b (Sum.inr.inj (emb.injective hex.choose_spec))
    have hrule := banach_term_rule hU t xs ys ε
    have hsat := hA _ hrule α'
    have hhyps : ∀ e ∈ (Judgement.ofFin (fun i ↦ ⟨xs i, ys i, ε i⟩)
        ⟨t.subst xs, t.subst ys, banachBound (termPattern t) ε⟩).hyps,
        A.distA (A.eval α' e.lhs) (A.eval α' e.rhs) ≤ (e.eps : ℝ) := by
      rintro _ ⟨i, rfl⟩
      change dist (α' (emb (Sum.inl i))) (α' (emb (Sum.inr i))) ≤ dist (a i) (b i)
      rw [hα_inl i, hα_inr i]
    have hconcl : A.distA (A.eval α' (t.subst xs)) (A.eval α' (t.subst ys)) ≤
        (banachBound (termPattern t) ε : ℝ) := hsat hhyps
    rw [coe_banachBound] at hconcl
    have hlhs : A.eval α' (t.subst xs) = t.eval (fun f args ↦ A.interp f args) a := by
      change (t.subst xs).eval A.interp α' = _
      rw [Term.eval_subst]
      congr 1
      funext i
      exact hα_inl i
    have hrhs : A.eval α' (t.subst ys) = t.eval (fun f args ↦ A.interp f args) b := by
      change (t.subst ys).eval A.interp α' = _
      rw [Term.eval_subst]
      congr 1
      funext i
      exact hα_inr i
    change A.distA (t.eval (fun f args ↦ A.interp f args) a)
        (t.eval (fun f args ↦ A.interp f args) b) ≤
      (termPattern t).eval (fun i ↦ dist (a i) (b i))
    rwa [← hlhs, ← hrhs]

/-- Direct semantic counterpart of the Corollary (`main.tex:1059-1064`) requiring no cardinality
assumption on `X`: if every base operation `f ∈ Ω` admits `Ω.pattern f` on `A`, then every
`n`-ary term `t` admits `termPattern t`. -/
public theorem eval_admitsBanachPattern {Ω : BanachSignature.{u}} {A : Type w}
    [PseudoMetricSpace A] (interp : ∀ {n : ℕ}, Ω.Op n → (Fin n → A) → A)
    (hpat : ∀ {n : ℕ} (f : Ω.Op n), AdmitsBanachPattern (interp f) (Ω.pattern f))
    {n : ℕ} (t : Term Ω.toSignature (Fin n)) :
    AdmitsBanachPattern (fun a : Fin n → A ↦ t.eval interp a) (termPattern t) := by
  induction t with
  | var k =>
    intro a b
    simp
  | app f args ih =>
    intro a b
    simp only [Term.eval_app, termPattern_app, BanachPattern.eval_comp]
    exact le_trans (hpat f _ _) ((Ω.pattern f).eval_mono fun j ↦ ih j a b)

end Papers.arxiv_2106_15932
