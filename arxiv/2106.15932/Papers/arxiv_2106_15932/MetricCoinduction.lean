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

public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Papers.arxiv_2106_15932.FixedPointSemantics

import Mathlib.Basic.ENNReal.Operations
import Mathlib.Basic.ENNReal.Real
import Mathlib.Basic.NNReal.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Basic

/-!
# The Metric Coinduction Principle

Formalization of Section 7 (`The metric coinduction principle`, `main.tex:1507-1639`) of
Radu Mardare, Prakash Panangaden, and Gordon Plotkin,
*"Fixed-Points for Quantitative Equational Logics"* (`arXiv:2106.15932`).

## Main definitions

* `Papers.arxiv_2106_15932.syntacticDist`, `syntacticPseudoMetricSpace`: the syntactic
  `1`-bounded pseudometric on terms induced by any `1`-bounded quantitative equational theory `V`.
* `Papers.arxiv_2106_15932.syntacticBall`, `IsSyntacticallyClosed`: open balls
  `B_ε(x) = { y | ∃ δ < ε, (⊢ x =_δ y) ∈ V }` and closed predicates in the syntactic open-ball
  topology (`main.tex:1600-1612`).
* `Papers.arxiv_2106_15932.IsMCoindClosed`, `coinductiveClosure`: closure of a Banach theory
  extension over `Ω^μ X` under Kozen's metric coinduction principle `(MCoind)` and the smallest
  coinductive extension `U^M` (`main.tex:1532-1539`).

## Main results

* `Papers.arxiv_2106_15932.isSyntacticallyClosed_iff_isClosed`,
  `isSyntacticallyClosed_iff_biInter_compl_ball`: equivalence of syntactic closedness with
  topological closedness in the syntactic pseudometric space and with intersections of complements
  of open balls (`main.tex:1600-1612`).
* `Papers.arxiv_2106_15932.fixedPointClosure_isMCoindClosed`,
  `coinductiveClosure_subset_fixedPointClosure` (**Theorem `coind2`**, `main.tex:1589-1632`):
  every consequence of `(MCoind)` for a closed predicate holds in `U^μ`, so `U^M ⊆ U^μ`.
* `Papers.arxiv_2106_15932.fixedPointClosure_subset_coinductiveClosure`
  (**Theorem `coind1`**, `main.tex:1543-1583`): non-circular strong induction on `μ`-rank showing
  `U^μ ⊆ U^M`.
* `Papers.arxiv_2106_15932.coinductiveClosure_eq_fixedPointClosure`: `U^M = U^μ`.
* `Papers.arxiv_2106_15932.semantic_metric_coinduction`: semantic metric coinduction in every
  complete Banach algebra `A ∈ CM(Ω)` (`main.tex:1526-1535`).
-/

open scoped NNReal ENNReal

namespace Papers.arxiv_2106_15932

universe u v w

public section

/-! ### Syntactic pseudometric space and closed predicates (`main.tex:1526-1535, 1600-1612`) -/

section SyntacticTopology

variable {Ω : Signature.{u}} {X : Type v}

/-- Syntactic distance `d_V(u, v) = inf { ε | (⊢ u =_ε v) ∈ V }` on `Term Ω X`. -/
@[expose]
public noncomputable def syntacticDist (V : Set (Judgement (Term Ω X))) (u v : Term Ω X) : ℝ :=
  (termEDist V ∅ Set.countable_empty u v).toReal

/-- In a `1`-bounded QEL theory `V`, `termEDist V ∅ _ u v ≤ 1`. -/
public theorem termEDist_le_one_of_oneBound {V : Set (Judgement (Term Ω X))} (hV : IsQETheory V)
    (h1 : ∀ s t : Term Ω X, Judgement.uncond ⟨s, t, 1⟩ ∈ V) (u v : Term Ω X) :
    termEDist V ∅ Set.countable_empty u v ≤ 1 := by
  exact (termEDist_le_iff hV (ε := 1)).2 (h1 u v)

/-- In a `1`-bounded QEL theory `V`, `termEDist V ∅ _ u v ≠ ⊤`. -/
public theorem termEDist_ne_top_of_oneBound {V : Set (Judgement (Term Ω X))} (hV : IsQETheory V)
    (h1 : ∀ s t : Term Ω X, Judgement.uncond ⟨s, t, 1⟩ ∈ V) (u v : Term Ω X) :
    termEDist V ∅ Set.countable_empty u v ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (termEDist_le_one_of_oneBound hV h1 u v)

/-- `syntacticDist V u v ≤ ε` iff `(∅ ⊢ u =_ε v) ∈ V`. -/
public theorem syntacticDist_le_iff {V : Set (Judgement (Term Ω X))} (hV : IsQETheory V)
    (h1 : ∀ s t : Term Ω X, Judgement.uncond ⟨s, t, 1⟩ ∈ V) {u v : Term Ω X} {ε : ℝ≥0} :
    syntacticDist V u v ≤ (ε : ℝ) ↔ Judgement.uncond ⟨u, v, ε⟩ ∈ V := by
  change syntacticDist V u v ≤ (ε : ℝ) ↔ ⟨∅, Set.countable_empty, ⟨u, v, ε⟩⟩ ∈ V
  rw [← termEDist_le_iff hV (Γ := ∅) (hΓ := Set.countable_empty) (u := u) (v := v) (ε := ε)]
  constructor
  · intro h
    have hne := termEDist_ne_top_of_oneBound hV h1 u v
    rw [← ENNReal.ofReal_toReal hne]
    calc
      ENNReal.ofReal (syntacticDist V u v) ≤ ENNReal.ofReal (ε : ℝ) := ENNReal.ofReal_le_ofReal h
      _ = (ε : ℝ≥0∞) := ENNReal.ofReal_coe_nnreal
  · intro h
    have hto := ENNReal.toReal_mono ENNReal.coe_ne_top h
    simpa [syntacticDist] using hto

/-- `syntacticDist V u v < ε` iff `∃ δ < ε` with `(∅ ⊢ u =_δ v) ∈ V`. -/
public theorem syntacticDist_lt_iff {V : Set (Judgement (Term Ω X))} (hV : IsQETheory V)
    (h1 : ∀ s t : Term Ω X, Judgement.uncond ⟨s, t, 1⟩ ∈ V) {u v : Term Ω X} {ε : ℝ} :
    syntacticDist V u v < ε ↔ ∃ δ : ℝ≥0, (δ : ℝ) < ε ∧ Judgement.uncond ⟨u, v, δ⟩ ∈ V := by
  constructor
  · intro hlt
    have hnonneg : 0 ≤ syntacticDist V u v := ENNReal.toReal_nonneg
    let r : ℝ := (syntacticDist V u v + ε) / 2
    have hr0 : 0 ≤ r := by dsimp [r]; linarith
    let δ : ℝ≥0 := ⟨r, hr0⟩
    refine ⟨δ, by change r < ε; dsimp [r]; linarith, ?_⟩
    rw [← syntacticDist_le_iff hV h1]
    change syntacticDist V u v ≤ r
    dsimp [r]
    linarith
  · rintro ⟨δ, hδε, hmem⟩
    have hle : syntacticDist V u v ≤ (δ : ℝ) := (syntacticDist_le_iff hV h1).2 hmem
    exact lt_of_le_of_lt hle hδε

/-- The syntactic pseudometric space induced by a `1`-bounded quantitative equational theory `V`. -/
@[instance_reducible]
public noncomputable def syntacticPseudoMetricSpace {V : Set (Judgement (Term Ω X))}
    (hV : IsQETheory V) (h1 : ∀ s t : Term Ω X, Judgement.uncond ⟨s, t, 1⟩ ∈ V) :
    PseudoMetricSpace (Term Ω X) where
  dist := syntacticDist V
  dist_self u := by simp [syntacticDist, termEDist_self hV]
  dist_comm u v := by simp [syntacticDist, termEDist_comm hV]
  dist_triangle u v w := by
    have hne1 := termEDist_ne_top_of_oneBound hV h1 u v
    have hne2 := termEDist_ne_top_of_oneBound hV h1 v w
    have hle := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hne1, hne2⟩)
      (termEDist_triangle hV ∅ Set.countable_empty u v w)
    simpa [syntacticDist, ENNReal.toReal_add hne1 hne2] using hle

/-- Open ball `B_ε(x) = { y | ∃ δ < ε, (⊢ x =_δ y) ∈ V }` (`main.tex:1601-1602`). -/
@[expose]
public def syntacticBall (V : Set (Judgement (Term Ω X))) (x : Term Ω X) (ε : ℝ) :
    Set (Term Ω X) :=
  { y | ∃ δ : ℝ≥0, (δ : ℝ) < ε ∧ Judgement.uncond ⟨x, y, δ⟩ ∈ V }

/-- `syntacticBall V x ε` agrees identically with `Metric.ball x ε` in
`syntacticPseudoMetricSpace hV h1`. -/
public theorem syntacticBall_eq_metricBall {V : Set (Judgement (Term Ω X))} (hV : IsQETheory V)
    (h1 : ∀ s t : Term Ω X, Judgement.uncond ⟨s, t, 1⟩ ∈ V) (x : Term Ω X) (ε : ℝ) :
    @Metric.ball (Term Ω X) (syntacticPseudoMetricSpace hV h1) x ε = syntacticBall V x ε := by
  let _ : PseudoMetricSpace (Term Ω X) := syntacticPseudoMetricSpace hV h1
  ext y
  rw [Metric.mem_ball]
  change syntacticDist V y x < ε ↔ y ∈ syntacticBall V x ε
  have hcomm : syntacticDist V y x = syntacticDist V x y := by
    simp [syntacticDist, termEDist_comm hV]
  rw [hcomm, syntacticDist_lt_iff hV h1]
  rfl

/-- A predicate `P : Set (Term Ω X)` is syntactically closed in `V` if every `y ∉ P` has a
positive radius `ε > 0` whose `V`-neighborhood is disjoint from `P` (`main.tex:1600-1612`). -/
@[expose]
public def IsSyntacticallyClosed (V : Set (Judgement (Term Ω X))) (P : Set (Term Ω X)) : Prop :=
  ∀ y : Term Ω X, y ∉ P → ∃ ε : ℝ≥0, 0 < ε ∧ ∀ z : Term Ω X, Judgement.uncond ⟨y, z, ε⟩ ∈ V → z ∉ P

/-- Syntactic closedness in a `1`-bounded QEL theory `V` is equivalent to topological closedness
in `syntacticPseudoMetricSpace hV h1`. -/
public theorem isSyntacticallyClosed_iff_isClosed {V : Set (Judgement (Term Ω X))}
    (hV : IsQETheory V) (h1 : ∀ s t : Term Ω X, Judgement.uncond ⟨s, t, 1⟩ ∈ V)
    (P : Set (Term Ω X)) :
    IsSyntacticallyClosed V P ↔
      @IsClosed (Term Ω X)
        (syntacticPseudoMetricSpace hV h1).toUniformSpace.toTopologicalSpace P := by
  let _ : PseudoMetricSpace (Term Ω X) := syntacticPseudoMetricSpace hV h1
  rw [← isOpen_compl_iff, Metric.isOpen_iff]
  constructor
  · intro hP y hy
    rcases hP y hy with ⟨ε, hε, hdisj⟩
    refine ⟨(ε : ℝ), NNReal.coe_pos.2 hε, fun z hz ↦ ?_⟩
    rw [Metric.mem_ball] at hz
    have hcomm : syntacticDist V z y = syntacticDist V y z := by
      simp [syntacticDist, termEDist_comm hV]
    have hle : syntacticDist V y z ≤ (ε : ℝ) := by
      change syntacticDist V z y < (ε : ℝ) at hz
      linarith
    exact hdisj z ((syntacticDist_le_iff hV h1).1 hle)
  · intro hOpen y hy
    rcases hOpen y hy with ⟨ε, hε, hsub⟩
    let δ : ℝ≥0 := ⟨ε / 2, by linarith⟩
    refine ⟨δ, NNReal.coe_pos.1 (by change 0 < ε / 2; linarith), fun z hyz ↦ ?_⟩
    apply hsub
    rw [Metric.mem_ball]
    have hle : syntacticDist V y z ≤ (δ : ℝ) := (syntacticDist_le_iff hV h1).2 hyz
    have hcomm : syntacticDist V z y = syntacticDist V y z := by
      simp [syntacticDist, termEDist_comm hV]
    change syntacticDist V z y < ε
    change syntacticDist V y z ≤ ε / 2 at hle
    linarith

/-- Open-ball complement characterization of closed predicates (`main.tex:1604-1612`):
`P` is syntactically closed in a `1`-bounded QEL theory `V` iff `P` is an intersection of
complements of syntactic open balls `B_{ε_i}(s_i)`. -/
public theorem isSyntacticallyClosed_iff_biInter_compl_ball {V : Set (Judgement (Term Ω X))}
    (hV : IsQETheory V) (h1 : ∀ s t : Term Ω X, Judgement.uncond ⟨s, t, 1⟩ ∈ V)
    (P : Set (Term Ω X)) :
    IsSyntacticallyClosed V P ↔
      ∃ (I : Type (max u v)) (s : I → Term Ω X) (ε : I → ℝ),
        (∀ i : I, 0 < ε i) ∧ P = ⋂ i : I, (syntacticBall V (s i) (ε i))ᶜ := by
  constructor
  · intro hP
    let I : Type (max u v) := { y : Term Ω X // y ∉ P }
    let rad : I → ℝ≥0 := fun y ↦ Classical.choose (hP y.1 y.2)
    have hrad : ∀ y : I, 0 < rad y ∧
        ∀ z : Term Ω X, Judgement.uncond ⟨y.1, z, rad y⟩ ∈ V → z ∉ P :=
      fun y ↦ Classical.choose_spec (hP y.1 y.2)
    refine ⟨I, fun y ↦ y.1, fun y ↦ (rad y : ℝ), fun y ↦ NNReal.coe_pos.2 (hrad y).1, ?_⟩
    ext z
    simp only [Set.mem_iInter, Set.mem_compl_iff, syntacticBall, Set.mem_ofPred_eq, not_exists,
      not_and]
    constructor
    · intro hz y δ hδ hmem
      have hle : Judgement.uncond ⟨y.1, z, rad y⟩ ∈ V :=
        hV.mono (NNReal.coe_le_coe.1 (le_of_lt hδ)) hmem
      exact (hrad y).2 z hle hz
    · intro h
      by_contra hz
      have hrefl : Judgement.uncond ⟨z, z, 0⟩ ∈ V := hV.refl_mem ∅ Set.countable_empty z
      exact h ⟨z, hz⟩ 0 (NNReal.coe_pos.2 (hrad ⟨z, hz⟩).1) hrefl
  · rintro ⟨I, s, ε, hε, rfl⟩
    rw [isSyntacticallyClosed_iff_isClosed hV h1]
    let _ : PseudoMetricSpace (Term Ω X) := syntacticPseudoMetricSpace hV h1
    refine isClosed_iInter fun i ↦ ?_
    rw [← syntacticBall_eq_metricBall hV h1 (s i) (ε i)]
    exact Metric.isOpen_ball.isClosed_compl

/-- Syntactically closed predicates are sequentially closed under `IsLimit V`. -/
public theorem IsSyntacticallyClosed.mem_of_isLimit {V : Set (Judgement (Term Ω X))}
    (hV : IsQETheory V) {P : Set (Term Ω X)} (hP : IsSyntacticallyClosed V P)
    {s : ℕ → Term Ω X} {l : Term Ω X} (hlim : IsLimit V s l) (hs : ∀ k : ℕ, s k ∈ P) :
    l ∈ P := by
  by_contra hl
  rcases hP l hl with ⟨ε, hε, hdisj⟩
  rcases hlim ε hε with ⟨k, hk⟩
  have hsym := hV.symm_mem (hk k le_rfl)
  exact hdisj (s k) hsym (hs k)

/-- For any QEL theory `V`, countable context `Γ`, term `u`, and radius `r`, the predicate
`{ y | (Γ ⊢ u =_r y) ∈ V }` is syntactically closed in `V` (`main.tex:1555-1563`). -/
public theorem isSyntacticallyClosed_approxPred {V : Set (Judgement (Term Ω X))}
    (hV : IsQETheory V) {Γ : Set (QEq (Term Ω X))} (hΓ : Γ.Countable)
    (u : Term Ω X) (r : ℝ≥0) :
    IsSyntacticallyClosed V { y : Term Ω X | ⟨Γ, hΓ, ⟨u, y, r⟩⟩ ∈ V } := by
  intro y hy
  have hex : ∃ r' : ℝ≥0, r < r' ∧ ⟨Γ, hΓ, ⟨u, y, r'⟩⟩ ∉ V := by
    by_contra hall
    push Not at hall
    exact hy (hV.cont Γ hΓ u y r hall)
  rcases hex with ⟨r', hlt, hnot⟩
  refine ⟨r' - r, tsub_pos_of_lt hlt, fun z hyz hz ↦ ?_⟩
  have hzy : ⟨Γ, hΓ, ⟨z, y, r' - r⟩⟩ ∈ V :=
    hV.weaken (Set.empty_subset Γ) (hV.symm_mem hyz)
  have htri : ⟨Γ, hΓ, ⟨u, y, r + (r' - r)⟩⟩ ∈ V := hV.triang_mem hz hzy
  rw [add_tsub_cancel_of_le hlt.le] at htri
  exact hnot htri

end SyntacticTopology

/-! ### Coinductive extension `U^M` and equivalence `U^M = U^μ`
(`Theorems coind1, coind2`, `main.tex:1532-1632`) -/

section MetricCoinduction

variable {Ω : BanachSignature.{u}} {X : Type v}

/-- Closure of a quantitative equational theory `V` over `Ω^μ X` extending `U` and the base
Banach axioms under Kozen's metric coinduction principle `(MCoind)` (`main.tex:1532-1539`). -/
public structure IsMCoindClosed (U : Set (Judgement (Term Ω.toSignature X)))
    (V : Set (Judgement (Term (MuSig Ω).toSignature X))) : Prop where
  /-- `V` is a quantitative equational theory over `Ω^μ X`. -/
  isQETheory : IsQETheory V
  /-- `V` contains all base judgements lifted from `U`. -/
  base_subset : liftBaseJudgement '' U ⊆ V
  /-- `V` contains `(1-bound)` and the base `(Banach)` axioms over `Ω^μ X`. -/
  baseBanach_subset : baseBanachMuAxioms Ω X ⊆ V
  /-- Metric coinduction rule `(MCoind)` for every syntactically `V`-closed predicate `P`. -/
  mcoind : ∀ {n k : ℕ} (i : Fin (n + 1)) (body : Term (levelSig Ω k).toSignature (Fin (n + 1)))
    (hc : (termPattern body).IsContractive i)
    (params : Fin n → Term (MuSig Ω).toSignature X)
    (P : Set (Term (MuSig Ω).toSignature X)),
    IsSyntacticallyClosed V P →
    (∃ t : Term (MuSig Ω).toSignature X, t ∈ P) →
    (∀ y : Term (MuSig Ω).toSignature X, y ∈ P →
      (liftLevelTerm body).subst (Fin.insertNth (α := fun _ ↦ _) i y params) ∈ P) →
    Term.app (Sum.inr ⟨k, i, body, ⟨hc⟩⟩) params ∈ P

/-- The coinductive extension `U^M` of a Banach theory `U` (`main.tex:1537-1539`): the smallest
extension of `U` over `Ω^μ X` closed under `(MCoind)`. -/
@[expose]
public def coinductiveClosure (U : Set (Judgement (Term Ω.toSignature X))) :
    Set (Judgement (Term (MuSig Ω).toSignature X)) :=
  ⋂₀ { V | IsMCoindClosed U V }

private def opRank {n : ℕ} : (MuSig Ω).Op n → ℕ
  | Sum.inl _ => 0
  | Sum.inr ⟨k, _, _, _⟩ => k + 1

private def termRank {Y : Type*} : Term (MuSig Ω).toSignature Y → ℕ
  | .var _ => 0
  | .app op args => max (opRank op) (Finset.univ.sup fun i ↦ termRank (args i))

private theorem termRank_liftLevelTerm_le :
    ∀ {k n : ℕ} (t : Term (levelSig Ω k).toSignature (Fin n)),
      termRank (liftLevelTerm t) ≤ k := by
  intro k n t
  induction t with
  | var _ => exact Nat.zero_le k
  | app op args ih =>
    change max (opRank (liftLevelOp op)) (Finset.univ.sup fun j ↦ termRank (liftLevelTerm (args j)))
      ≤ k
    refine max_le ?_ (Finset.sup_le fun j _ ↦ ih j)
    clear args ih
    induction k with
    | zero => exact le_rfl
    | succ k ihk =>
      cases op with
      | inl op' => exact Nat.le_succ_of_le (ihk op')
      | inr _ => exact le_rfl

/-- **Theorem `coind2`** (direct form, `main.tex:1589-1632`): `U^μ` is closed under `(MCoind)` for
every syntactically `U^μ`-closed predicate `P` and every `i`-contractive `body : Term (MuSig Ω)`. -/
public theorem fixedPointClosure_mcoind (U : Set (Judgement (Term Ω.toSignature X))) {n : ℕ}
    (i : Fin (n + 1)) (body : Term (MuSig Ω).toSignature (Fin (n + 1)))
    (hc : (termPattern body).IsContractive i)
    (params : Fin n → Term (MuSig Ω).toSignature X)
    (P : Set (Term (MuSig Ω).toSignature X))
    (hP : IsSyntacticallyClosed (fixedPointClosure U) P)
    (hbase : ∃ t : Term (MuSig Ω).toSignature X, t ∈ P)
    (hstep : ∀ y : Term (MuSig Ω).toSignature X, y ∈ P →
      body.subst (Fin.insertNth (α := fun _ ↦ _) i y params) ∈ P) :
    muTerm i body hc params ∈ P := by
  rcases hbase with ⟨t, ht⟩
  have hiter : ∀ m : ℕ, iterSlot body i params t m ∈ P := by
    intro m
    induction m with
    | zero => exact ht
    | succ m ih => exact hstep _ ih
  exact hP.mem_of_isLimit (isQETheory_fixedPointClosure U) (mu_is_limit U body i hc params t).1
    (fun k ↦ hiter (k + 1))

/-- **Theorem `coind2`** (`main.tex:1589-1632`): `U^μ` satisfies `IsMCoindClosed U`. -/
public theorem fixedPointClosure_isMCoindClosed (U : Set (Judgement (Term Ω.toSignature X))) :
    IsMCoindClosed U (fixedPointClosure U) where
  isQETheory := isQETheory_fixedPointClosure U
  base_subset := liftBase_subset_fixedPointClosure U
  baseBanach_subset := fun _ h ↦ subset_qeClosure _ (Or.inl (Or.inr h))
  mcoind {n k} i body hc params P hP hbase hstep := by
    rcases hbase with ⟨t, ht⟩
    let fLift : Term (MuSig Ω).toSignature (Fin (n + 1)) := liftLevelTerm body
    have hhc : (termPattern fLift).IsContractive i := by
      simpa [fLift, termPattern_liftLevelTerm] using hc
    have hiter : ∀ m : ℕ, iterSlot fLift i params t m ∈ P := by
      intro m
      induction m with
      | zero => exact ht
      | succ m ih => exact hstep _ ih
    have hApp : ∀ (u : Term (MuSig Ω).toSignature X)
        (p : Fin n → Term (MuSig Ω).toSignature X) (δ : ℝ≥0),
        Judgement.single
          ⟨u, fLift.subst (Fin.insertNth (α := fun _ ↦ _) i u p), δ⟩
          ⟨u, Term.app (Sum.inr ⟨k, i, body, ⟨hc⟩⟩) p,
            approxRadius (termPattern fLift) i hhc δ⟩ ∈ fixedPointClosure U := by
      intro u p δ
      have hmem : Judgement.single
          ⟨u, fLift.subst (Fin.insertNth (α := fun _ ↦ _) i u p), δ⟩
          ⟨u, Term.app (Sum.inr ⟨k, i, body, ⟨hc⟩⟩) p,
            approxRadius (termPattern body) i hc δ⟩ ∈ fixedPointClosure U :=
        subset_qeClosure _ (Or.inr ⟨n, k, i, body, hc, u, p, δ, rfl⟩)
      have hrad : approxRadius (termPattern fLift) i hhc δ =
          approxRadius (termPattern body) i hc δ := by
        ext
        simp [fLift, termPattern_liftLevelTerm]
      rwa [hrad]
    have hlim : IsLimit (fixedPointClosure U) (iterSlot fLift i params t)
        (Term.app (Sum.inr ⟨k, i, body, ⟨hc⟩⟩) params) := by
      intro ε hε
      obtain ⟨N, _, hN⟩ := banach_iter_approx_mu_of (isQETheory_fixedPointClosure U)
        (oneBound_mem_fixedPointClosure U) i hhc (banach_muTerm_mem U fLift)
        (fun p ↦ Term.app (Sum.inr ⟨k, i, body, ⟨hc⟩⟩) p) hApp params t hε
      refine ⟨N, fun m hm ↦ ?_⟩
      have hEq : N + (m - N) = m := Nat.add_sub_of_le hm
      simpa [hEq] using hN (m - N)
    exact hP.mem_of_isLimit (isQETheory_fixedPointClosure U) hlim hiter

/-- **Theorem `coind2`** (inclusion form, `main.tex:1589-1597`): `U^M ⊆ U^μ`. -/
public theorem coinductiveClosure_subset_fixedPointClosure
    (U : Set (Judgement (Term Ω.toSignature X))) :
    coinductiveClosure U ⊆ fixedPointClosure U :=
  Set.sInter_subset_of_mem (fixedPointClosure_isMCoindClosed U)

/-- Key non-circular step for `Theorem coind1`: if `fLift = liftLevelTerm body` already satisfies
its syntactic Banach rule in a `(MCoind)`-closed theory `V`, then `(MCoind)` applied to the closed
predicate `R_u(y) := (({u =_ε f(params[u/i])} ⊢ u =_{ε/(1-a)} y) ∈ V)` directly derives `(Approx)`
without assuming convergence of iterates in `V`. -/
private theorem approx_of_banach_and_mcoind {U : Set (Judgement (Term Ω.toSignature X))}
    {V : Set (Judgement (Term (MuSig Ω).toSignature X))} (hM : IsMCoindClosed U V)
    {n m : ℕ} (i : Fin (n + 1)) (body : Term (levelSig Ω m).toSignature (Fin (n + 1)))
    (hc : (termPattern body).IsContractive i)
    (hBf : ∀ {Γ : Set (QEq (Term (MuSig Ω).toSignature X))} {hΓ : Γ.Countable}
      {a b : Fin (n + 1) → Term (MuSig Ω).toSignature X} {ε : Fin (n + 1) → ℝ≥0},
      (∀ j, ⟨Γ, hΓ, ⟨a j, b j, ε j⟩⟩ ∈ V) →
      ⟨Γ, hΓ, ⟨(liftLevelTerm body).subst a, (liftLevelTerm body).subst b,
        banachBound (termPattern (liftLevelTerm body)) ε⟩⟩ ∈ V)
    (u : Term (MuSig Ω).toSignature X) (params : Fin n → Term (MuSig Ω).toSignature X)
    (ε : ℝ≥0) :
    Judgement.single
      ⟨u, (liftLevelTerm body).subst (Fin.insertNth (α := fun _ ↦ _) i u params), ε⟩
      ⟨u, Term.app (Sum.inr ⟨m, i, body, ⟨hc⟩⟩) params,
        approxRadius (termPattern body) i hc ε⟩ ∈ V := by
  let fLift : Term (MuSig Ω).toSignature (Fin (n + 1)) := liftLevelTerm body
  let Γ : Set (QEq (Term (MuSig Ω).toSignature X)) :=
    {⟨u, fLift.subst (Fin.insertNth (α := fun _ ↦ _) i u params), ε⟩}
  have hΓ : Γ.Countable := Set.countable_singleton _
  let r : ℝ≥0 := approxRadius (termPattern body) i hc ε
  let P : Set (Term (MuSig Ω).toSignature X) := { y | ⟨Γ, hΓ, ⟨u, y, r⟩⟩ ∈ V }
  have hClosed : IsSyntacticallyClosed V P := isSyntacticallyClosed_approxPred hM.isQETheory hΓ u r
  have hu : u ∈ P := hM.isQETheory.mono (zero_le : 0 ≤ r) (hM.isQETheory.refl_mem Γ hΓ u)
  have hstep : ∀ y : Term (MuSig Ω).toSignature X, y ∈ P →
      fLift.subst (Fin.insertNth (α := fun _ ↦ _) i y params) ∈ P := by
    intro y hy
    have hcontr := slot_contraction_of_banach hM.isQETheory i hBf params hy
    have hass : ⟨Γ, hΓ, ⟨u, fLift.subst (Fin.insertNth (α := fun _ ↦ _) i u params), ε⟩⟩ ∈ V :=
      hM.isQETheory.assumpt Γ hΓ _ (Set.mem_singleton _)
    have htri := hM.isQETheory.triang_mem hass hcontr
    have hEq : ε + ⟨(termPattern fLift).coeffMax i, (termPattern fLift).coeffMax_nonneg i⟩ * r =
        r := by
      apply NNReal.eq
      have hcm : (termPattern fLift).coeffMax i = (termPattern body).coeffMax i := by
        simp [fLift, termPattern_liftLevelTerm]
      have ha1 : (termPattern body).coeffMax i < 1 :=
        (BanachPattern.isContractive_iff_coeffMax_lt_one (termPattern body) i).1 hc
      have hne : 1 - (termPattern body).coeffMax i ≠ 0 := by linarith
      change (ε : ℝ) + (termPattern fLift).coeffMax i * (r : ℝ) = (r : ℝ)
      rw [hcm]
      dsimp only [r]
      rw [coe_approxRadius]
      field_simp [hne]
      ring
    change ⟨Γ, hΓ, ⟨u, fLift.subst (Fin.insertNth (α := fun _ ↦ _) i y params), r⟩⟩ ∈ V
    rw [← hEq]
    exact htri
  exact hM.mcoind i body hc params P hClosed ⟨u, hu⟩ hstep

/-- Every `(MCoind)`-closed extension `V` of `U` satisfies the syntactic Banach rule for all
operations and terms of `μ`-rank `≤ k`, and therefore contains all `(Approx)` axioms. -/
private theorem banach_le_rank_of_isMCoindClosed {U : Set (Judgement (Term Ω.toSignature X))}
    {V : Set (Judgement (Term (MuSig Ω).toSignature X))} (hM : IsMCoindClosed U V) :
    ∀ k : ℕ,
      (∀ {n : ℕ} (op : (MuSig Ω).Op n), opRank op ≤ k →
        ∀ {Γ : Set (QEq (Term (MuSig Ω).toSignature X))} {hΓ : Γ.Countable}
          {a b : Fin n → Term (MuSig Ω).toSignature X} {ε : Fin n → ℝ≥0},
          (∀ j, ⟨Γ, hΓ, ⟨a j, b j, ε j⟩⟩ ∈ V) →
          ⟨Γ, hΓ, ⟨.app op a, .app op b, banachBound ((MuSig Ω).pattern op) ε⟩⟩ ∈ V) ∧
      (∀ {n : ℕ} (t : Term (MuSig Ω).toSignature (Fin n)), termRank t ≤ k →
        ∀ {Γ : Set (QEq (Term (MuSig Ω).toSignature X))} {hΓ : Γ.Countable}
          {a b : Fin n → Term (MuSig Ω).toSignature X} {ε : Fin n → ℝ≥0},
          (∀ j, ⟨Γ, hΓ, ⟨a j, b j, ε j⟩⟩ ∈ V) →
          ⟨Γ, hΓ, ⟨t.subst a, t.subst b, banachBound (termPattern t) ε⟩⟩ ∈ V) := by
  have h1 : ∀ s t : Term (MuSig Ω).toSignature X, Judgement.uncond ⟨s, t, 1⟩ ∈ V :=
    fun s t ↦ hM.baseBanach_subset (Or.inl ⟨s, t, rfl⟩)
  have hTermOfOp :
      ∀ {k : ℕ},
        (∀ {n : ℕ} (op : (MuSig Ω).Op n), opRank op ≤ k →
          ∀ {Γ : Set (QEq (Term (MuSig Ω).toSignature X))} {hΓ : Γ.Countable}
            {a b : Fin n → Term (MuSig Ω).toSignature X} {ε : Fin n → ℝ≥0},
            (∀ j, ⟨Γ, hΓ, ⟨a j, b j, ε j⟩⟩ ∈ V) →
            ⟨Γ, hΓ, ⟨.app op a, .app op b, banachBound ((MuSig Ω).pattern op) ε⟩⟩ ∈ V) →
        ∀ {n : ℕ} (t : Term (MuSig Ω).toSignature (Fin n)), termRank t ≤ k →
          ∀ {Γ : Set (QEq (Term (MuSig Ω).toSignature X))} {hΓ : Γ.Countable}
            {a b : Fin n → Term (MuSig Ω).toSignature X} {ε : Fin n → ℝ≥0},
            (∀ j, ⟨Γ, hΓ, ⟨a j, b j, ε j⟩⟩ ∈ V) →
            ⟨Γ, hΓ, ⟨t.subst a, t.subst b, banachBound (termPattern t) ε⟩⟩ ∈ V := by
    intro k hOp n t ht Γ hΓ a b ε hab
    induction t with
    | var j =>
      have hEq : banachBound (termPattern (Ω := MuSig Ω) (Term.var j)) ε = ε j := by
        ext; simp
      rw [hEq]
      exact hab j
    | app op args ih =>
      simp only [Term.subst_app]
      have hop : opRank op ≤ k := le_trans (le_max_left _ _) ht
      let δ : Fin _ → ℝ≥0 := fun j ↦ banachBound (termPattern (args j)) ε
      have hstep := hOp op hop (a := fun j ↦ (args j).subst a) (b := fun j ↦ (args j).subst b)
        (ε := δ) fun j ↦ ih j (by
          have hsup : termRank (args j) ≤ Finset.univ.sup (fun i ↦ termRank (args i)) :=
            Finset.le_sup (f := fun i ↦ termRank (args i)) (Finset.mem_univ j)
          exact le_trans (le_trans hsup (le_max_right _ _)) ht)
      have hEq : banachBound ((MuSig Ω).pattern op) δ =
          banachBound (termPattern (.app op args)) ε := by
        ext; simp [δ, BanachPattern.eval_comp]
      rwa [hEq] at hstep
  intro k
  induction k with
  | zero =>
    have hOp0 :
        ∀ {n : ℕ} (op : (MuSig Ω).Op n), opRank op ≤ 0 →
          ∀ {Γ : Set (QEq (Term (MuSig Ω).toSignature X))} {hΓ : Γ.Countable}
            {a b : Fin n → Term (MuSig Ω).toSignature X} {ε : Fin n → ℝ≥0},
            (∀ j, ⟨Γ, hΓ, ⟨a j, b j, ε j⟩⟩ ∈ V) →
            ⟨Γ, hΓ, ⟨.app op a, .app op b, banachBound ((MuSig Ω).pattern op) ε⟩⟩ ∈ V := by
      intro n op hop Γ hΓ a b ε hab
      cases op with
      | inl f =>
        have hB : Judgement.ofFin (fun j ↦ ⟨a j, b j, ε j⟩)
            ⟨.app (liftBaseOp f) a, .app (liftBaseOp f) b, banachBound (Ω.pattern f) ε⟩ ∈ V :=
          hM.baseBanach_subset (Or.inr ⟨n, f, a, b, ε, rfl⟩)
        refine hM.isQETheory.cut
          (Set.range fun j ↦ ⟨a j, b j, ε j⟩) (Set.countable_range _) Γ hΓ _ hB ?_
        rintro _ ⟨j, rfl⟩
        exact hab j
      | inr _ =>
        simp [opRank] at hop
    exact ⟨hOp0, hTermOfOp hOp0⟩
  | succ k ih =>
    have hOpS :
        ∀ {n : ℕ} (op : (MuSig Ω).Op n), opRank op ≤ k + 1 →
          ∀ {Γ : Set (QEq (Term (MuSig Ω).toSignature X))} {hΓ : Γ.Countable}
            {a b : Fin n → Term (MuSig Ω).toSignature X} {ε : Fin n → ℝ≥0},
            (∀ j, ⟨Γ, hΓ, ⟨a j, b j, ε j⟩⟩ ∈ V) →
            ⟨Γ, hΓ, ⟨.app op a, .app op b, banachBound ((MuSig Ω).pattern op) ε⟩⟩ ∈ V := by
      intro n op hop Γ hΓ a b ε hab
      cases op with
      | inl f => exact ih.1 (Sum.inl f) (Nat.zero_le k) hab
      | inr data =>
        rcases data with ⟨m, i, body, ⟨hc⟩⟩
        have hmk : m ≤ k := Nat.le_of_succ_le_succ hop
        let fLift : Term (MuSig Ω).toSignature (Fin (n + 1)) := liftLevelTerm body
        have hfRank : termRank fLift ≤ k := le_trans (termRank_liftLevelTerm_le body) hmk
        have hhc : (termPattern fLift).IsContractive i := by
          simpa [fLift, termPattern_liftLevelTerm] using hc
        have hBf : ∀ {Γ' : Set (QEq (Term (MuSig Ω).toSignature X))} {hΓ' : Γ'.Countable}
            {p q : Fin (n + 1) → Term (MuSig Ω).toSignature X} {ε' : Fin (n + 1) → ℝ≥0},
            (∀ j, ⟨Γ', hΓ', ⟨p j, q j, ε' j⟩⟩ ∈ V) →
            ⟨Γ', hΓ', ⟨fLift.subst p, fLift.subst q, banachBound (termPattern fLift) ε'⟩⟩ ∈ V :=
          fun hpq ↦ ih.2 fLift hfRank hpq
        have hApp : ∀ (u : Term (MuSig Ω).toSignature X)
            (params : Fin n → Term (MuSig Ω).toSignature X) (δ : ℝ≥0),
            Judgement.single
              ⟨u, fLift.subst (Fin.insertNth (α := fun _ ↦ _) i u params), δ⟩
              ⟨u, Term.app (Sum.inr ⟨m, i, body, ⟨hc⟩⟩) params,
                approxRadius (termPattern fLift) i hhc δ⟩ ∈ V := by
          intro u params δ
          have hmem := approx_of_banach_and_mcoind hM i body hc hBf u params δ
          have hrad : approxRadius (termPattern fLift) i hhc δ =
              approxRadius (termPattern body) i hc δ := by
            ext; simp [fLift, termPattern_liftLevelTerm]
          rwa [hrad]
        have hres := banach_of_mu_op hM.isQETheory h1 i hhc hBf
          (fun params ↦ Term.app (Sum.inr ⟨m, i, body, ⟨hc⟩⟩) params) hApp hab
        have hpat : banachBound ((termPattern fLift).mu i hhc) ε =
            banachBound ((MuSig Ω).pattern (Sum.inr ⟨m, i, body, ⟨hc⟩⟩)) ε := by
          have hpatEq : (termPattern fLift).mu i hhc =
              (MuSig Ω).pattern (Sum.inr ⟨m, i, body, ⟨hc⟩⟩) := by
            ext α
            change α ∈ ((termPattern fLift).mu i hhc).tuples ↔
              α ∈ ((termPattern body).mu i hc).tuples
            simp only [BanachPattern.mem_mu_iff]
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

/-- Every `(MCoind)`-closed extension `V` of `U` contains `fixedPointClosure U`. -/
public theorem fixedPointClosure_subset_of_isMCoindClosed
    {U : Set (Judgement (Term Ω.toSignature X))}
    {V : Set (Judgement (Term (MuSig Ω).toSignature X))} (hM : IsMCoindClosed U V) :
    fixedPointClosure U ⊆ V := by
  refine qeClosure_minimal ?_ hM.isQETheory
  rintro J ((hU | hB) | hA)
  · exact hM.base_subset hU
  · exact hM.baseBanach_subset hB
  · rcases hA with ⟨n, m, i, body, hc, u, params, ε, rfl⟩
    have hBf : ∀ {Γ : Set (QEq (Term (MuSig Ω).toSignature X))} {hΓ : Γ.Countable}
        {a b : Fin (n + 1) → Term (MuSig Ω).toSignature X} {δ : Fin (n + 1) → ℝ≥0},
        (∀ j, ⟨Γ, hΓ, ⟨a j, b j, δ j⟩⟩ ∈ V) →
        ⟨Γ, hΓ, ⟨(liftLevelTerm body).subst a, (liftLevelTerm body).subst b,
          banachBound (termPattern (liftLevelTerm body)) δ⟩⟩ ∈ V :=
      fun hab ↦ (banach_le_rank_of_isMCoindClosed hM m).2 (liftLevelTerm body)
        (termRank_liftLevelTerm_le body) hab
    exact approx_of_banach_and_mcoind hM i body hc hBf u params ε

/-- **Theorem `coind1`** (`main.tex:1543-1583`): `U^μ ⊆ U^M`. -/
public theorem fixedPointClosure_subset_coinductiveClosure
    (U : Set (Judgement (Term Ω.toSignature X))) :
    fixedPointClosure U ⊆ coinductiveClosure U :=
  Set.subset_sInter fun _ hM ↦ fixedPointClosure_subset_of_isMCoindClosed hM

/-- Combined equivalence of `Theorem coind1` and `Theorem coind2` (`main.tex:1543-1638`):
`U^M = U^μ`. -/
public theorem coinductiveClosure_eq_fixedPointClosure
    (U : Set (Judgement (Term Ω.toSignature X))) :
    coinductiveClosure U = fixedPointClosure U :=
  Set.Subset.antisymm (coinductiveClosure_subset_fixedPointClosure U)
    (fixedPointClosure_subset_coinductiveClosure U)

/-- `coinductiveClosure U` is itself closed under `(MCoind)`, confirming it is the least
coinductive extension of `U`. -/
public theorem coinductiveClosure_isMCoindClosed (U : Set (Judgement (Term Ω.toSignature X))) :
    IsMCoindClosed U (coinductiveClosure U) := by
  rw [coinductiveClosure_eq_fixedPointClosure]
  exact fixedPointClosure_isMCoindClosed U

/-- Semantic metric coinduction in every complete Banach algebra `A ∈ CM(Ω)` (`main.tex:1526-1535`):
if `P ⊆ A` is topologically closed, nonempty, and preserved by an `i`-contractive term `body`
with parameters `params`, then the fixed point `evalMu α (muTerm i body hc params)` lies in `P`. -/
public theorem semantic_metric_coinduction (A : CompleteBanachAlgebra.{u, w} Ω)
    (α : X → A.carrier) {n : ℕ} (i : Fin (n + 1))
    (body : Term (MuSig Ω).toSignature (Fin (n + 1)))
    (hc : (termPattern body).IsContractive i)
    (params : Fin n → Term (MuSig Ω).toSignature X)
    (P : Set A.carrier)
    (hP : @IsClosed A.carrier A.metricSpace.toUniformSpace.toTopologicalSpace P)
    (hbase : ∃ x₀ : A.carrier, x₀ ∈ P)
    (hstep : ∀ x : A.carrier, x ∈ P →
      body.eval A.interpMu
        (Fin.insertNth (α := fun _ ↦ A.carrier) i x (fun r ↦ A.evalMu α (params r))) ∈ P) :
    A.evalMu α (muTerm i body hc params) ∈ P := by
  let _ : MetricSpace A.carrier := A.metricSpace
  let _ : Nonempty A.carrier := A.nonempty
  let _ : CompleteSpace A.carrier := A.complete
  rcases hbase with ⟨x₀, hx₀⟩
  let lowBody := lowerTerm body le_rfl
  have hcLow : (termPattern lowBody).IsContractive i := by
    simpa [lowBody, termPattern_lowerTerm] using hc
  let F : A.carrier → A.carrier := fun x ↦
    lowBody.eval (A.interpLevel (muRank body))
      (Fin.insertNth (α := fun _ ↦ A.carrier) i x (fun r ↦ A.evalMu α (params r)))
  have hF_eq : ∀ x : A.carrier, F x =
      body.eval A.interpMu
        (Fin.insertNth (α := fun _ ↦ A.carrier) i x (fun r ↦ A.evalMu α (params r))) := by
    intro x
    have h := A.evalMu_liftLevelTerm
      (Fin.insertNth (α := fun _ ↦ A.carrier) i x (fun r ↦ A.evalMu α (params r))) lowBody
    rw [liftLevelTerm_lowerTerm] at h
    exact h.symm
  have hiter : ∀ m : ℕ, F^[m] x₀ ∈ P := by
    intro m
    induction m with
    | zero => exact hx₀
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      rw [hF_eq]
      exact hstep _ ih
  have htend := banachFixedPoint_tendsto i hcLow
    (fun a ↦ lowBody.eval (A.interpLevel (muRank body)) a)
    (eval_admitsBanachPattern (A.interpLevel (muRank body))
      (A.interpLevel_admitsPattern (muRank body)) lowBody)
    (fun r ↦ A.evalMu α (params r)) x₀
  have hfix : banachFixedPoint i hcLow
      (fun a ↦ lowBody.eval (A.interpLevel (muRank body)) a)
      (eval_admitsBanachPattern (A.interpLevel (muRank body))
        (A.interpLevel_admitsPattern (muRank body)) lowBody)
      (fun r ↦ A.evalMu α (params r)) = A.evalMu α (muTerm i body hc params) := by
    apply A.evalMu_muTerm_unique α i body hc params
    rw [← hF_eq]
    exact banachFixedPoint_eq i hcLow
      (fun a ↦ lowBody.eval (A.interpLevel (muRank body)) a)
      (eval_admitsBanachPattern (A.interpLevel (muRank body))
        (A.interpLevel_admitsPattern (muRank body)) lowBody)
      (fun r ↦ A.evalMu α (params r))
  rw [← hfix]
  exact hP.mem_of_tendsto htend (Filter.Eventually.of_forall hiter)

end MetricCoinduction

end

end Papers.arxiv_2106_15932
