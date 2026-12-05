module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vishnu Iyer, Avishay Tal, Michael
   Whitmeyer, "Junta Distance Approximation with Sub-Exponential Queries", arXiv:2106.00287,
   https://arxiv.org/abs/2106.00287. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_00287.NormalizedInfluenceBound
public import Papers.arxiv_2106_00287.Prelims

import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformBridge
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Local Correction of Signed Dictators, Influential Junta Correlation, and Oracle Descriptors

Formalizes the local-correction, influential-coordinate restriction, and coordinate-oracle
descriptor components of Section 4.1 (`subsection:approx-oracles`, `main-no-comments.tex:525-636`)
of Iyer, Tal, and Whitmeyer (`arXiv:2106.00287`) under standard Lean axioms:

* Indexed sequential oracle traversal `finMapM` with product-distribution semantics, worst-case
  query bounds, and union-bound failure amplification (`toOuterMeasure_finMapM_compl_le`).
* **Lemma 4.4 (`lemma:localcorrect`, `main-no-comments.tex:564-574`)**: `lemma_localcorrect` and
  `localCorrectAlg_spec`.
* **Corollary 4.5 (`corollary:localcorrect`, `main-no-comments.tex:578-584`)**:
  `corollary_localcorrect` and `exp_boostReps_le`.
* **Claim 4.6 (`claim:improved-junta-corr`, `main-no-comments.tex:589-614`)**:
  `claim_improved_junta_corr` and its class-distance consequence `distToClass_juntasOn_sub_le`.
* Coordinate-oracle descriptors `OracleDesc`, base and boosted functions `evalRawDesc` /
  `evalDesc`, and deterministic query algorithms `runRawDesc` / `runDesc`.
-/

public section

namespace Papers.arxiv_2106_00287

open Cslib Cslib.BitString Cslib.Probability PaperLib PaperLib.BooleanFunction Finset
open scoped BigOperators ENNReal

/-! ### Indexed Program Traversal Helper (`finMapM`) -/

section FinTraversal

/-- Sequentially execute an indexed family `Ps : Fin m → ProbOracleComp spec α` of oracle
programs, collecting their outputs in `Fin m → α`. -/
@[expose] def finMapM {Query : Type*} {spec : Query → Type} {α : Type} :
    {m : ℕ} → (Fin m → ProbOracleComp spec α) → ProbOracleComp spec (Fin m → α)
  | 0, _ => pure Fin.elim0
  | _ + 1, Ps =>
    Ps 0 >>= fun head ↦
      (fun tail ↦ Fin.cons (α := fun _ ↦ α) head tail) <$> finMapM (fun j ↦ Ps j.succ)

/-- Semantics of `finMapM`: under any stateless handler `h`, `finMapM Ps` has the product
distribution `PMF.pi (fun j ↦ evalWith h (Ps j))`. -/
@[simp]
theorem evalWith_finMapM {Query : Type*} {spec : Query → Type} {α : Type} [Finite α]
    (h : (q : ℕ ⊕ Query) → PMF ((probOracleSpec spec) q))
    {m : ℕ} (Ps : Fin m → ProbOracleComp spec α) :
    OracleComp.evalWith h (finMapM Ps) =
      Cslib.Probability.PMF.pi fun j : Fin m ↦ OracleComp.evalWith h (Ps j) := by
  classical
  let _ := Fintype.ofFinite α
  induction m with
  | zero =>
    ext ω
    have hω : ω = Fin.elim0 := Subsingleton.elim ω Fin.elim0
    subst hω
    simp [finMapM, Cslib.Probability.PMF.pi_apply]
  | succ m ih =>
    ext ω
    simp only [finMapM, OracleComp.evalWith_bind, OracleComp.evalWith_map, ih,
      PMF.bind_apply, PMF.map_apply, Cslib.Probability.PMF.pi_apply]
    rw [Fin.prod_univ_succ, tsum_eq_single (ω 0)]
    · congr 1
      rw [tsum_eq_single (Fin.tail ω)]
      · have hcons : Fin.cons (α := fun _ ↦ α) (ω 0) (Fin.tail ω) = ω := Fin.cons_self_tail ω
        simp [hcons, Fin.tail]
      · intro tail htail
        have hne : ω ≠ Fin.cons (α := fun _ ↦ α) (ω 0) tail := by
          intro heq
          apply htail
          have ht := congrArg Fin.tail heq
          simpa [Fin.tail_cons] using ht.symm
        simp [hne]
    · intro head hhead
      simp only [mul_eq_zero, tsum_eq_zero_iff, ite_eq_right_iff]
      right
      intro tail heq
      exfalso
      apply hhead
      have h0 := congrArg (fun f ↦ f 0) heq
      simpa [Fin.cons_zero] using h0.symm

/-- Query budget of `finMapM`: `m` sequential programs each bounded by `q` use at most `m * q`
queries. -/
theorem isQueryBounded_finMapM {Query : Type*} {spec : Query → Type} {α : Type}
    {m : ℕ} {Ps : Fin m → ProbOracleComp spec α} {q : ℕ}
    (hPs : ∀ j, ProbOracleComp.IsQueryBounded (Ps j) q) :
    ProbOracleComp.IsQueryBounded (finMapM Ps) (m * q) := by
  induction m with
  | zero =>
    simp only [finMapM, Nat.zero_mul]
    exact .pure Fin.elim0 0
  | succ m ih =>
    simp only [finMapM]
    rw [show (m + 1) * q = q + m * q by ring]
    exact (hPs 0).bind fun head ↦
      isQueryBounded_map (fun tail ↦ Fin.cons (α := fun _ ↦ α) head tail)
        (ih fun j ↦ hPs j.succ)

/-- Union bound for `finMapM`: if each coordinate `Ps j` fails `Good j` with probability at most
`δ₀` (`0 ≤ δ₀`), then `finMapM Ps` violates `∀ j, ω j ∈ Good j` with probability at most
`m * δ₀`. -/
theorem toOuterMeasure_finMapM_compl_le {Query : Type*} {spec : Query → Type} {α : Type}
    (h : (q : ℕ ⊕ Query) → PMF ((probOracleSpec spec) q))
    {m : ℕ} (Ps : Fin m → ProbOracleComp spec α)
    (Good : Fin m → Set α) {δ₀ : ℝ} (hδ₀ : 0 ≤ δ₀)
    (hGood : ∀ j : Fin m, ((OracleComp.evalWith h (Ps j)).toOuterMeasure (Good j)ᶜ).toReal ≤ δ₀) :
    ((OracleComp.evalWith h (finMapM Ps)).toOuterMeasure
      {ω : Fin m → α | ∀ j, ω j ∈ Good j}ᶜ).toReal ≤ (m : ℝ) * δ₀ := by
  induction m with
  | zero =>
    have hempty : ({ω : Fin 0 → α | ∀ j, ω j ∈ Good j}ᶜ : Set (Fin 0 → α)) = ∅ := by
      ext ω; simp
    rw [hempty]
    simp [finMapM]
  | succ m ih =>
    simp only [finMapM, OracleComp.evalWith_bind, OracleComp.evalWith_map, Nat.cast_add,
      Nat.cast_one]
    rw [show ((m : ℝ) + 1) * δ₀ = δ₀ + (m : ℝ) * δ₀ by ring]
    refine toOuterMeasure_bind_le_add (OracleComp.evalWith h (Ps 0))
      (fun head ↦ (OracleComp.evalWith h (finMapM fun j ↦ Ps j.succ)).map
        (fun tail ↦ Fin.cons (α := fun _ ↦ α) head tail))
      (Good 0) _ (hGood 0) (by positivity) fun head hhead ↦ ?_
    rw [PMF.toOuterMeasure_map_apply]
    refine (ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
      (MeasureTheory.measure_mono fun tail htail ↦ ?_)).trans
      (ih (fun j ↦ Ps j.succ) (fun j ↦ Good j.succ) fun j ↦ hGood j.succ)
    intro hall
    apply htail
    intro j
    exact Fin.cases hhead hall j

/-- Marginal distribution of the `r`-th coordinate of `finMapM Ps`. -/
public theorem finMapM_map_eval {Query : Type*} {spec : Query → Type} {α : Type}
    (h : (q : ℕ ⊕ Query) → PMF ((probOracleSpec spec) q))
    {m : ℕ} (Ps : Fin m → ProbOracleComp spec α) (r : Fin m) :
    (OracleComp.evalWith h (finMapM Ps)).map (fun s ↦ s r) =
      OracleComp.evalWith h (Ps r) := by
  induction m with
  | zero => exact r.elim0
  | succ m ih =>
    simp only [finMapM, OracleComp.evalWith_bind, OracleComp.evalWith_map,
      PMF.map_bind, PMF.map_comp]
    refine Fin.cases ?_ (fun r' ↦ ?_) r
    · simp only [Function.comp_def, Fin.cons_zero]
      have hconst (head : α) :
          (OracleComp.evalWith h (finMapM fun j ↦ Ps j.succ)).map (fun _ ↦ head) =
            PMF.pure head := by
        ext u
        rw [PMF.map_apply, PMF.pure_apply]
        by_cases hu : u = head
        · subst hu; simp [PMF.tsum_coe]
        · simp [hu]
      simp_rw [hconst, PMF.bind_pure]
    · simp only [Function.comp_def, Fin.cons_succ]
      simp_rw [ih (fun j ↦ Ps j.succ) r']
      ext u
      rw [PMF.bind_apply, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-- `evalQueryAlg` on `finMapM Ps` yields the product `PMF.pi`. -/
theorem evalQueryAlg_finMapM {ι : Type*} {α : Type} [Finite α]
    {m : ℕ} (Ps : Fin m → QueryAlg ι α) (f : (ι → Bool) → Bool) :
    evalQueryAlg (finMapM Ps) f =
      Cslib.Probability.PMF.pi fun j : Fin m ↦ evalQueryAlg (Ps j) f :=
  evalWith_finMapM _ Ps

end FinTraversal

/-! ### Lemma 4.4 and Corollary 4.5: Local Correction of Signed Dictators -/

section LocalCorrection

/-- Uniform probability of `g y ≠ h y` equals `relDist g h`. -/
theorem toOuterMeasure_uniform_ne_eq_relDist {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g h : (ι → Bool) → Bool) :
    ((PMF.uniformOfFintype (ι → Bool)).toOuterMeasure {y | g y ≠ h y}).toReal =
      relDist g h := by
  have hcard := Cslib.Probability.PMF.card_filter_univ_eq_card_mul_toOuterMeasure_uniformOfFintype
    (α := ι → Bool) (fun y ↦ g y ≠ h y)
  have hpos : (0 : ℝ) < 2 ^ Fintype.card ι := by positivity
  simp only [Fintype.card_fun, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat] at hcard
  rw [mul_comm] at hcard
  rw [relDist_eq_card_filter_ne_div]
  linarith [eq_div_iff hpos.ne' |>.mpr hcard.symm]

/-- Lemma 4.4 (`lemma:localcorrect`, `main-no-comments.tex:564-574`): if `g` is $\nu$-close to
$\pm\mathrm{Dict}_i$, then on **every** input `x : ι → Bool`, `localCorrectStep g x y` disagrees
with `dictator i x` with probability at most `2 * ν` over uniform `y`. -/
public theorem lemma_localcorrect {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ν : ℝ} {i : ι} {g : (ι → Bool) → Bool}
    (hg : IsCloseToSignedDictator ν i g) (x : ι → Bool) :
    ((PMF.uniformOfFintype (ι → Bool)).toOuterMeasure
      {y | localCorrectStep g x y ≠ dictator i x}).toReal ≤ 2 * ν := by
  obtain ⟨d, hd_sign, hd_close⟩ : ∃ d, IsSignedDictator i d ∧ relDist g d ≤ ν := by
    rcases hg with h1 | h2
    · exact ⟨dictator i, Or.inl rfl, h1⟩
    · exact ⟨antiDictator i, Or.inr rfl, h2⟩
  have hsub : {y : ι → Bool | localCorrectStep g x y ≠ dictator i x} ⊆
      {y | g y ≠ d y} ∪ {y | g (x + y) ≠ d (x + y)} := by
    intro y hy
    by_contra hboth
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_ne_iff] at hboth
    apply hy
    rw [localCorrectStep_congr hboth.1 hboth.2,
      localCorrectStep_of_isSignedDictator hd_sign x y]
  have hmono := (MeasureTheory.measure_mono
    (μ := (PMF.uniformOfFintype (ι → Bool)).toOuterMeasure) hsub).trans
    (MeasureTheory.measure_union_le _ _)
  have hle := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨Cslib.Probability.PMF.toOuterMeasure_ne_top _ _,
      Cslib.Probability.PMF.toOuterMeasure_ne_top _ _⟩) hmono
  rw [ENNReal.toReal_add (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
    (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)] at hle
  have hshift : (PMF.uniformOfFintype (ι → Bool)).toOuterMeasure
      {y | g (x + y) ≠ d (x + y)} =
      (PMF.uniformOfFintype (ι → Bool)).toOuterMeasure {y | g y ≠ d y} := by
    have heq : PMF.uniformOfFintype (ι → Bool) =
        (PMF.uniformOfFintype (ι → Bool)).map (Equiv.addLeft x) :=
      (PMF.uniformOfFintype_map_equiv (Equiv.addLeft x)).symm
    conv_rhs => rw [heq]
    rw [PMF.toOuterMeasure_map_apply]
    rfl
  rw [hshift, toOuterMeasure_uniform_ne_eq_relDist g d] at hle
  linarith

/-- Two-query oracle algorithm executing one step of `LocalCorrect` at input `x`. -/
@[expose] noncomputable def localCorrectAlg {ι : Type} [Fintype ι] [DecidableEq ι]
    (x : ι → Bool) : QueryAlg ι Bool := do
  let y ← sampleUniform (ι → Bool)
  let b₁ ← queryFn y
  let b₂ ← queryFn (x + y)
  return xor b₁ b₂

/-- Standalone `2`-query bound for `localCorrectAlg x`. -/
public theorem isQueryBounded_localCorrectAlg {ι : Type} [Fintype ι] [DecidableEq ι]
    (x : ι → Bool) : ProbOracleComp.IsQueryBounded (localCorrectAlg x) 2 := by
  change ProbOracleComp.IsQueryBounded
    (sampleUniform (ι → Bool) >>= fun y ↦
      queryFn y >>= fun b₁ ↦
        queryFn (x + y) >>= fun b₂ ↦ pure (xor b₁ b₂)) (0 + (1 + (1 + 0)))
  exact (isQueryBounded_sampleUniform (ι → Bool)).bind fun y ↦
    (isQueryBounded_queryFn y).bind fun b₁ ↦
      (isQueryBounded_queryFn (x + y)).bind fun b₂ ↦ .pure (xor b₁ b₂) 0

/-- `localCorrectAlg x` makes at most `2` queries and errs with probability at most `2 * ν` on any
`ν`-close signed dictator `g`. -/
theorem localCorrectAlg_spec {ι : Type} [Fintype ι] [DecidableEq ι]
    {ν : ℝ} {i : ι} {g : (ι → Bool) → Bool}
    (hg : IsCloseToSignedDictator ν i g) (x : ι → Bool) :
    ProbOracleComp.IsQueryBounded (localCorrectAlg x) 2 ∧
      (evalQueryAlg (localCorrectAlg x) g (!(dictator i x))).toReal ≤ 2 * ν := by
  refine ⟨isQueryBounded_localCorrectAlg x, ?_⟩
  have heval : evalQueryAlg (localCorrectAlg x) g =
      (PMF.uniformOfFintype (ι → Bool)).map (fun y ↦ localCorrectStep g x y) := by
    change evalQueryAlg
        (sampleUniform (ι → Bool) >>= fun y ↦
          queryFn y >>= fun b₁ ↦
            queryFn (x + y) >>= fun b₂ ↦ pure (xor b₁ b₂)) g =
      (PMF.uniformOfFintype (ι → Bool)).map (fun y ↦ xor (g y) (g (x + y)))
    simp only [evalQueryAlg_bind, evalQueryAlg_pure, evalQueryAlg_sampleUniform,
      evalQueryAlg_queryFn, PMF.pure_bind]
    ext b
    simp [PMF.bind_apply, PMF.map_apply]
  rw [heval]
  have hsingleton : ((PMF.uniformOfFintype (ι → Bool)).map
      (fun y ↦ localCorrectStep g x y) (!(dictator i x))) =
      (PMF.uniformOfFintype (ι → Bool)).toOuterMeasure
        {y | localCorrectStep g x y ≠ dictator i x} := by
    rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
    congr 1
    ext y
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq]
    cases localCorrectStep g x y <;> cases dictator i x <;> simp
  rw [hsingleton]
  exact lemma_localcorrect hg x

/-- Majority vote over a tuple `ω : Fin R → Bool` (`true` iff strictly more than half of entries
are `true`). -/
@[expose] def boolMajority {R : ℕ} (ω : Fin R → Bool) : Bool :=
  decide (R < 2 * #(univ.filter fun r : Fin R ↦ ω r = true))

private theorem boolMajority_ne_imp_sum_err_ge {R : ℕ} (ω : Fin R → Bool) (b : Bool)
    (hne : boolMajority ω ≠ b) :
    (R : ℝ) / 2 ≤ ∑ r : Fin R, if ω r ≠ b then (1 : ℝ) else 0 := by
  have hpart : #(univ.filter fun r : Fin R ↦ ω r = true) +
      #(univ.filter fun r : Fin R ↦ ω r = false) = R := by
    have h := card_filter_add_card_filter_not (fun r : Fin R ↦ ω r = true) (s := univ)
    simpa [Bool.not_eq_true] using h
  cases b
  · have hmaj : boolMajority ω = true := Bool.eq_true_of_not_eq_false hne
    simp only [boolMajority, decide_eq_true_eq] at hmaj
    have hsum : (∑ r : Fin R, if ω r ≠ false then (1 : ℝ) else 0) =
        #(univ.filter fun r : Fin R ↦ ω r = true) := by
      rw [← sum_boole]
      exact sum_congr rfl fun r _ ↦ by cases ω r <;> simp
    rw [hsum]
    have hcast : (R : ℝ) < 2 * (#(univ.filter fun r : Fin R ↦ ω r = true) : ℝ) := by
      exact_mod_cast hmaj
    linarith
  · have hmaj : boolMajority ω = false := Bool.eq_false_of_ne_true hne
    simp only [boolMajority, decide_eq_false_iff_not, not_lt] at hmaj
    have hsum : (∑ r : Fin R, if ω r ≠ true then (1 : ℝ) else 0) =
        #(univ.filter fun r : Fin R ↦ ω r = false) := by
      rw [← sum_boole]
      exact sum_congr rfl fun r _ ↦ by cases ω r <;> simp
    rw [hsum]
    have hpartR : (#(univ.filter fun r : Fin R ↦ ω r = true) : ℝ) +
        (#(univ.filter fun r : Fin R ↦ ω r = false) : ℝ) = R := by exact_mod_cast hpart
    have hleR : 2 * (#(univ.filter fun r : Fin R ↦ ω r = true) : ℝ) ≤ R := by
      exact_mod_cast hmaj
    linarith

/-- Boosted local-correction algorithm repeating `localCorrectAlg x` independently `R` times and
outputting the majority bit (`corollary:localcorrect`, `main-no-comments.tex:578-584`). -/
@[expose] noncomputable def localCorrectBoost {ι : Type} [Fintype ι] [DecidableEq ι]
    (R : ℕ) (x : ι → Bool) : QueryAlg ι Bool :=
  boolMajority <$> replicateFin R (localCorrectAlg x)

/-- Standalone `2 * R` query bound for `localCorrectBoost R x`. -/
public theorem isQueryBounded_localCorrectBoost {ι : Type} [Fintype ι] [DecidableEq ι]
    (R : ℕ) (x : ι → Bool) :
    ProbOracleComp.IsQueryBounded (localCorrectBoost R x) (2 * R) := by
  rw [Nat.mul_comm]
  exact isQueryBounded_map boolMajority
    (isQueryBounded_replicateFin R (isQueryBounded_localCorrectAlg x))

/-- Repetition count $\lceil \ln(1 / \delta) / (2 \gamma^2) \rceil + 1$ for majority amplification
with margin $\gamma > 0$. -/
@[expose] noncomputable def boostReps (γ δ : ℝ) : ℕ :=
  Nat.ceil (Real.log (1 / δ) / (2 * γ ^ 2)) + 1

/-- `boostReps γ δ` is always at least `1`. -/
public theorem boostReps_pos (γ δ : ℝ) : 1 ≤ boostReps γ δ :=
  Nat.le_add_left 1 _

/-- Real-cast upper bound `(boostReps γ δ : ℝ) ≤ log (1 / δ) / (2 * γ ^ 2) + 2`. -/
public theorem boostReps_cast_le_add_two {γ δ : ℝ}
    (h : 0 ≤ Real.log (1 / δ) / (2 * γ ^ 2)) :
    (boostReps γ δ : ℝ) ≤ Real.log (1 / δ) / (2 * γ ^ 2) + 2 := by
  rw [boostReps, Nat.cast_add, Nat.cast_one]
  linarith [(Nat.ceil_lt_add_one h).le]

/-- Pointwise majority-boost tail bound over uniform mask tuples `ys : Fin R → (ι → Bool)`. -/
theorem uniform_boost_masks_err_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ν : ℝ} {i : ι} {g : (ι → Bool) → Bool}
    (hν : ν ≤ 1 / 10) (hg : IsCloseToSignedDictator ν i g)
    (R : ℕ) (hR : 1 ≤ R) (x : ι → Bool) :
    ((PMF.uniformOfFintype (Fin R → (ι → Bool))).toOuterMeasure
      {ys : Fin R → (ι → Bool) |
        boolMajority (fun r ↦ localCorrectStep g x (ys r)) ≠ dictator i x}).toReal ≤
      Real.exp (-2 * (R : ℝ) * (3 / 10 : ℝ) ^ 2) := by
  set p1 : PMF Bool := (PMF.uniformOfFintype (ι → Bool)).map (fun y ↦ localCorrectStep g x y)
  have h1 : (p1 (!(dictator i x))).toReal ≤ 2 * ν := by
    have hs : p1 (!(dictator i x)) =
        (PMF.uniformOfFintype (ι → Bool)).toOuterMeasure
          {y | localCorrectStep g x y ≠ dictator i x} := by
      rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
      congr 1; ext y; cases localCorrectStep g x y <;> cases dictator i x <;> simp
    rw [hs]
    exact lemma_localcorrect hg x
  have herr_p1 : (p1 (!(dictator i x))).toReal ≤ 1 / 5 := by linarith
  set sc : Fin R → Bool → ℝ := fun _ b ↦ if b ≠ dictator i x then 1 else 0
  have hsc_mem (r : Fin R) (b : Bool) (_hb : b ∈ p1.support) : sc r b ∈ Set.Icc 0 1 := by
    dsimp [sc]; split_ifs <;> norm_num
  have hmean_coord (r : Fin R) : ∑ b : Bool, (p1 b).toReal * sc r b =
      (p1 (!(dictator i x))).toReal := by
    simp only [Fintype.sum_bool, sc]
    cases dictator i x <;> simp
  have hmean_le : (∑ r : Fin R, ∑ b : Bool, (p1 b).toReal * sc r b) ≤ (R : ℝ) * (1 / 5) := by
    simp_rw [hmean_coord, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left herr_p1 (by positivity)
  have hpi_eq : (Cslib.Probability.PMF.pi fun _ : Fin R ↦ p1) =
      (PMF.uniformOfFintype (Fin R → (ι → Bool))).map
        (fun ys r ↦ localCorrectStep g x (ys r)) := by
    ext ω
    simp only [Cslib.Probability.PMF.pi_apply, p1, PMF.map_apply, PMF.uniformOfFintype_apply]
    have hprod_sum : (∏ r : Fin R, ∑' y : ι → Bool,
        if ω r = localCorrectStep g x y then ((Fintype.card (ι → Bool) : ℝ≥0∞)⁻¹) else 0) =
        ∑' ys : Fin R → (ι → Bool),
          if ω = fun r ↦ localCorrectStep g x (ys r) then
            ∏ _r : Fin R, ((Fintype.card (ι → Bool) : ℝ≥0∞)⁻¹)
          else 0 := by
      simp_rw [tsum_fintype]
      rw [Fintype.prod_sum]
      refine sum_congr rfl fun ys _ ↦ ?_
      by_cases hall : ∀ r : Fin R, ω r = localCorrectStep g x (ys r)
      · have heq : ω = fun r ↦ localCorrectStep g x (ys r) := funext hall
        simp [heq]
      · have hne : ω ≠ fun r ↦ localCorrectStep g x (ys r) := fun h ↦ hall (congrFun h)
        push Not at hall
        obtain ⟨r₀, hr₀⟩ := hall
        rw [ite_eq_right hne]
        exact prod_eq_zero (mem_univ r₀) (by simp [hr₀])
    rw [hprod_sum]
    congr 1; ext ys
    have hcard_pow : ∏ _r : Fin R, ((Fintype.card (ι → Bool) : ℝ≥0∞)⁻¹) =
        (Fintype.card (Fin R → (ι → Bool)) : ℝ≥0∞)⁻¹ := by
      rw [prod_const, card_univ, Fintype.card_fin, ← ENNReal.inv_pow, ← Nat.cast_pow,
        Fintype.card_fun (α := Fin R), Fintype.card_fin]
    rw [hcard_pow]
  have hsub : ((PMF.uniformOfFintype (Fin R → (ι → Bool))).toOuterMeasure
      {ys | boolMajority (fun r ↦ localCorrectStep g x (ys r)) ≠ dictator i x}).toReal ≤
      ((Cslib.Probability.PMF.pi fun _ : Fin R ↦ p1).toOuterMeasure
        {ω : Fin R → Bool |
          (∑ r : Fin R, ∑ b : Bool, (p1 b).toReal * sc r b) + (R : ℝ) * (3 / 10 : ℝ) ≤
            ∑ r : Fin R, sc r (ω r)}).toReal := by
    rw [hpi_eq, PMF.toOuterMeasure_map_apply]
    refine ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
      (MeasureTheory.measure_mono fun ys hys ↦ ?_)
    have hhalf := boolMajority_ne_imp_sum_err_ge (fun r ↦ localCorrectStep g x (ys r))
      (dictator i x) hys
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    have hRpos : (1 : ℝ) ≤ R := by exact_mod_cast hR
    linarith
  have hch := fact_chernoff_upper (fun _ : Fin R ↦ p1) sc hsc_mem (η := 3 / 10) (by norm_num)
  simp only [Fintype.card_fin] at hch
  exact hsub.trans hch

/-- Corollary 4.5 (`corollary:localcorrect`, `main-no-comments.tex:578-584`): if `g` is $\nu$-close
to $\pm\mathrm{Dict}_i$ with $\nu \le 0.1$, `R` independent repetitions of `LocalCorrect` and
majority vote compute `dictator i x` on every `x` with error probability at most
$\exp(-2 R (0.3)^2)$ (hence $\le \delta$ when $R \ge \mathrm{boostReps}\;0.3\;\delta$). -/
public theorem corollary_localcorrect {ι : Type} [Fintype ι] [DecidableEq ι]
    {ν : ℝ} {i : ι} {g : (ι → Bool) → Bool}
    (hν : ν ≤ 1 / 10) (hg : IsCloseToSignedDictator ν i g)
    (R : ℕ) (hR : 1 ≤ R) (x : ι → Bool) :
    ProbOracleComp.IsQueryBounded (localCorrectBoost R x) (2 * R) ∧
      (evalQueryAlg (localCorrectBoost R x) g (!(dictator i x))).toReal ≤
        Real.exp (-2 * (R : ℝ) * (3 / 10 : ℝ) ^ 2) := by
  have h1 := localCorrectAlg_spec hg x
  refine ⟨isQueryBounded_localCorrectBoost R x, ?_⟩
  set p1 := evalQueryAlg (localCorrectAlg x) g
  have herr_p1 : (p1 (!(dictator i x))).toReal ≤ 1 / 5 := by linarith [h1.2]
  have heval : evalQueryAlg (localCorrectBoost R x) g =
      (Cslib.Probability.PMF.pi fun _ : Fin R ↦ p1).map boolMajority := by
    rw [localCorrectBoost, evalQueryAlg_map, evalQueryAlg_replicateFin]
  rw [heval]
  set sc : Fin R → Bool → ℝ := fun _ b ↦ if b ≠ dictator i x then 1 else 0
  have hsc_mem (r : Fin R) (b : Bool) (_hb : b ∈ p1.support) : sc r b ∈ Set.Icc 0 1 := by
    dsimp [sc]; split_ifs <;> norm_num
  have hmean_coord (r : Fin R) : ∑ b : Bool, (p1 b).toReal * sc r b =
      (p1 (!(dictator i x))).toReal := by
    simp only [Fintype.sum_bool, sc]
    cases dictator i x <;> simp
  have hmean_le : (∑ r : Fin R, ∑ b : Bool, (p1 b).toReal * sc r b) ≤ (R : ℝ) * (1 / 5) := by
    simp_rw [hmean_coord, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left herr_p1 (by positivity)
  have hsub : ((Cslib.Probability.PMF.pi fun _ : Fin R ↦ p1).map
      boolMajority (!(dictator i x))).toReal ≤
      ((Cslib.Probability.PMF.pi fun _ : Fin R ↦ p1).toOuterMeasure
        {ω : Fin R → Bool |
          (∑ r : Fin R, ∑ b : Bool, (p1 b).toReal * sc r b) + (R : ℝ) * (3 / 10 : ℝ) ≤
            ∑ r : Fin R, sc r (ω r)}).toReal := by
    have henn : ((Cslib.Probability.PMF.pi fun _ : Fin R ↦ p1).map
        boolMajority (!(dictator i x))) ≤
        (Cslib.Probability.PMF.pi fun _ : Fin R ↦ p1).toOuterMeasure
          {ω : Fin R → Bool |
            (∑ r : Fin R, ∑ b : Bool, (p1 b).toReal * sc r b) + (R : ℝ) * (3 / 10 : ℝ) ≤
              ∑ r : Fin R, sc r (ω r)} := by
      rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
      refine MeasureTheory.measure_mono fun ω hω ↦ ?_
      have hne : boolMajority ω ≠ dictator i x := by
        have heq : boolMajority ω = !(dictator i x) := hω
        rw [heq]
        cases dictator i x <;> decide
      have hhalf := boolMajority_ne_imp_sum_err_ge ω (dictator i x) hne
      simp only [Set.mem_ofPred_eq]
      have hRpos : (1 : ℝ) ≤ R := by exact_mod_cast hR
      linarith
    exact ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) henn
  have hch := fact_chernoff_upper (fun _ : Fin R ↦ p1) sc hsc_mem (η := 3 / 10) (by norm_num)
  simp only [Fintype.card_fin] at hch
  exact hsub.trans hch

/-- Exponential decay helper for `boostReps`: when `0 < γ` and `0 < δ`,
`exp (-2 * boostReps γ δ * γ ^ 2) ≤ δ`. -/
theorem exp_boostReps_le {γ δ : ℝ} (hγ : 0 < γ) (hδ : 0 < δ) :
    Real.exp (-2 * (boostReps γ δ : ℝ) * γ ^ 2) ≤ δ := by
  have hceil : Real.log (1 / δ) / (2 * γ ^ 2) ≤ boostReps γ δ := by
    have h1 := Nat.le_ceil (Real.log (1 / δ) / (2 * γ ^ 2))
    simp only [boostReps, Nat.cast_add, Nat.cast_one]
    linarith
  have h2γ : 0 < 2 * γ ^ 2 := by positivity
  rw [div_le_iff₀ h2γ] at hceil
  conv_rhs => rw [← Real.exp_log hδ]
  refine Real.exp_le_exp.mpr ?_
  have hlog_inv : Real.log (1 / δ) = -Real.log δ := by rw [one_div, Real.log_inv]
  linarith

end LocalCorrection

/-! ### Claim 4.6: Correlation Loss When Restricting to High-Low-Degree-Influence Coordinates -/

section InfluentialJuntaCorrelation

/-- Claim 4.6 (`claim:improved-junta-corr`, `main-no-comments.tex:589-614`): let `f, g` be Boolean
functions where `g` is a `k`-junta depending only on `U : Finset ι` (`#U ≤ k`, `1 ≤ k`), and let
`0 ≤ τ`. Setting `S = {i ∈ U | τ² / k ≤ lowDegInf k i (toRealSign f)}`, there exists a Boolean
junta `g'' ∈ juntasSub S` (`g'' ∈ juntasOn S k`) with `boolCorr f g - τ ≤ boolCorr f g''`. -/
public theorem claim_improved_junta_corr {ι : Type*} [Fintype ι] [DecidableEq ι]
    {k : ℕ} (hk : 1 ≤ k) (f g : (ι → Bool) → Bool)
    {U : Finset ι} (hUk : #U ≤ k) (hgU : DependsOn g (U : Set ι))
    {τ : ℝ} (hτ : 0 ≤ τ) :
    let S := U.filter fun i ↦ τ ^ 2 / (k : ℝ) ≤ lowDegInf k i (toRealSign f)
    ∃ g'' ∈ juntasSub S, boolCorr f g - τ ≤ boolCorr f g'' := by
  intro S
  set F := toRealSign f
  set G := toRealSign g
  set G' := projAvg S G
  refine ⟨signRound (projAvg S F), (claim_maximum_correlation_junta F S).1, ?_⟩
  have hG'_dep : DependsOn G' (S : Set ι) := dependsOn_subsetProjection S G
  have hG'_abs (x : ι → Bool) : |G' x| ≤ 1 :=
    abs_subsetProjection_le (fun y ↦ (abs_toRealSign g y).le) S x
  have hcorr_le_best : corr F G' ≤ boolCorr f (signRound (projAvg S F)) := by
    have hbest : boolCorr f (signRound (projAvg S F)) = 𝔼 x, |projAvg S F x| :=
      (claim_maximum_correlation_junta F S).2.1
    rw [hbest]
    change (𝔼 x, F x * G' x) ≤ 𝔼 x, |projAvg S F x|
    rw [expect_mul_eq_expect_subsetProjection_mul_of_dependsOn F hG'_dep]
    refine expect_le_expect fun x _ ↦ ?_
    calc projAvg S F x * G' x
        ≤ |projAvg S F x * G' x| := le_abs_self _
      _ = |projAvg S F x| * |G' x| := abs_mul _ _
      _ ≤ |projAvg S F x| * 1 := mul_le_mul_of_nonneg_left (hG'_abs x) (abs_nonneg _)
      _ = |projAvg S F x| := mul_one _
  have hG_U : projAvg U G = G :=
    subsetProjection_eq_self_of_dependsOn fun x y hxy ↦ congrArg signVal (hgU hxy)
  have hG_fourier_outside (T : Finset ι) (hTU : ¬T ⊆ U) : fourierCoeff G T = 0 := by
    rw [← hG_U, fourierCoeff_subsetProjection, ite_eq_right hTU]
  have hdiff_eq : corr F G - corr F G' =
      ∑ T with T ⊆ U ∧ ¬T ⊆ S, fourierCoeff F T * fourierCoeff G T := by
    rw [fact_plancherel, fact_plancherel, ← sum_sub_distrib, sum_filter]
    refine sum_congr rfl fun T _ ↦ ?_
    rw [fourierCoeff_subsetProjection]
    by_cases hTS : T ⊆ S
    · simp [hTS]
    · by_cases hTU : T ⊆ U
      · simp [hTS, hTU]
      · simp [hTS, hTU, hG_fourier_outside T hTU]
  have hcs : (corr F G - corr F G') ^ 2 ≤
      (∑ T with T ⊆ U ∧ ¬T ⊆ S, fourierCoeff F T ^ 2) *
        (∑ T with T ⊆ U ∧ ¬T ⊆ S, fourierCoeff G T ^ 2) := by
    rw [hdiff_eq]
    exact sum_mul_sq_le_sq_mul_sq _ _ _
  have hG_norm : (∑ T with T ⊆ U ∧ ¬T ⊆ S, fourierCoeff G T ^ 2) ≤ 1 := by
    calc ∑ T with T ⊆ U ∧ ¬T ⊆ S, fourierCoeff G T ^ 2
        ≤ ∑ T, fourierCoeff G T ^ 2 :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ sq_nonneg _
      _ = 1 := fact_parseval_bool g
  have hF_mass : (∑ T with T ⊆ U ∧ ¬T ⊆ S, fourierCoeff F T ^ 2) ≤ τ ^ 2 := by
    have hcover : (∑ T with T ⊆ U ∧ ¬T ⊆ S, fourierCoeff F T ^ 2) ≤
        ∑ i ∈ U \ S, lowDegInf k i F := by
      calc ∑ T with T ⊆ U ∧ ¬T ⊆ S, fourierCoeff F T ^ 2
          ≤ ∑ T with T ⊆ U ∧ ¬T ⊆ S, ∑ i ∈ U \ S,
              if i ∈ T then fourierCoeff F T ^ 2 else 0 := by
            refine sum_le_sum fun T hT ↦ ?_
            obtain ⟨_, hTU, hnotTS⟩ := mem_filter.mp hT
            obtain ⟨i, hiT, hiS⟩ := not_subset.mp hnotTS
            have hiUS : i ∈ U \ S := mem_sdiff.mpr ⟨hTU hiT, hiS⟩
            calc fourierCoeff F T ^ 2
                = if i ∈ T then fourierCoeff F T ^ 2 else 0 := by simp [hiT]
              _ ≤ ∑ j ∈ U \ S, if j ∈ T then fourierCoeff F T ^ 2 else 0 :=
                  single_le_sum (f := fun j ↦ if j ∈ T then fourierCoeff F T ^ 2 else 0)
                    (fun j _ ↦ by split_ifs <;> positivity) hiUS
        _ = ∑ i ∈ U \ S, ∑ T with T ⊆ U ∧ ¬T ⊆ S,
              if i ∈ T then fourierCoeff F T ^ 2 else 0 := sum_comm
        _ ≤ ∑ i ∈ U \ S, lowDegInf k i F := by
            refine sum_le_sum fun i _ ↦ ?_
            rw [← sum_filter]
            exact sum_fourierCoeff_sq_le_lowDegreeInfluence
              (fun T hT ↦ by
                obtain ⟨hT1, hiT⟩ := mem_filter.mp hT
                exact ⟨hiT, (card_le_card (mem_filter.mp hT1).2.1).trans hUk⟩) F
    calc ∑ T with T ⊆ U ∧ ¬T ⊆ S, fourierCoeff F T ^ 2
        ≤ ∑ i ∈ U \ S, lowDegInf k i F := hcover
      _ ≤ ∑ _i ∈ U \ S, (τ ^ 2 / (k : ℝ)) := by
          refine sum_le_sum fun i hi ↦ ?_
          obtain ⟨hiU, hiS⟩ := mem_sdiff.mp hi
          have hnot : ¬(τ ^ 2 / (k : ℝ) ≤ lowDegInf k i F) := fun h ↦
            hiS (mem_filter.mpr ⟨hiU, h⟩)
          exact le_of_not_ge hnot
      _ = (#(U \ S) : ℝ) * (τ ^ 2 / (k : ℝ)) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (k : ℝ) * (τ ^ 2 / (k : ℝ)) := by
          have hcard : (#(U \ S) : ℝ) ≤ k :=
            Nat.cast_le.mpr ((card_le_card sdiff_subset).trans hUk)
          exact mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = τ ^ 2 := by
          have hk_ne : (k : ℝ) ≠ 0 := by positivity
          field_simp
  have hsq_le : (corr F G - corr F G') ^ 2 ≤ τ ^ 2 := by
    calc (corr F G - corr F G') ^ 2
        ≤ (∑ T with T ⊆ U ∧ ¬T ⊆ S, fourierCoeff F T ^ 2) * 1 :=
          hcs.trans (mul_le_mul_of_nonneg_left hG_norm
            (sum_nonneg fun _ _ ↦ sq_nonneg _))
      _ ≤ τ ^ 2 := by linarith
  have hdiff_le : boolCorr f g - corr F G' ≤ τ := (abs_le_of_sq_le_sq' hsq_le hτ).2
  linarith

/-- Distance corollary of Claim 4.6 (`corollary:approximate-to-exact-oracles` Bullet 2,
`main-no-comments.tex:625`): if `S` contains `{i | ε² / k ≤ lowDegInf k i (toRealSign f)}` (`1 ≤ k`,
`0 ≤ ε`), then `|distToClass f (juntasOn S k) - distToClass f (juntas ι k)| ≤ ε`. -/
public theorem distToClass_juntasOn_sub_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {k : ℕ} (hk : 1 ≤ k) (f : (ι → Bool) → Bool)
    {ε : ℝ} (hε : 0 ≤ ε) {S : Finset ι}
    (hS : ∀ i : ι, ε ^ 2 / (k : ℝ) ≤ lowDegInf k i (toRealSign f) → i ∈ S) :
    |distToClass f (juntasOn S k) - distToClass f (juntas ι k)| ≤ ε := by
  have hd_S := distToClass_eq_of_nonempty f (juntasOn_nonempty S k)
  have hd_all := distToClass_eq_of_nonempty f (juntas_nonempty k)
  have hle_sup : corrWithClass (toRealSign f) (juntasOn S k) ≤
      corrWithClass (toRealSign f) (juntas ι k) := by
    refine csSup_le ((juntasOn_nonempty S k).image _) ?_
    rintro _ ⟨g, hg, rfl⟩
    refine le_csSup ⟨1, ?_⟩ ⟨g, juntasOn_subset_juntas S k hg, rfl⟩
    rintro _ ⟨h, _, rfl⟩
    exact corr_toRealSign_le_one f h
  have hge_sup : corrWithClass (toRealSign f) (juntas ι k) - ε ≤
      corrWithClass (toRealSign f) (juntasOn S k) := by
    rw [sub_le_iff_le_add]
    refine csSup_le ((juntas_nonempty k).image _) ?_
    rintro _ ⟨g, ⟨U, hUk, hgU⟩, rfl⟩
    obtain ⟨g'', hg''_sub, hcorr_lb⟩ := claim_improved_junta_corr hk f g hUk hgU hε
    set S_U := U.filter fun i ↦ ε ^ 2 / (k : ℝ) ≤ lowDegInf k i (toRealSign f)
    have hSU_S : S_U ⊆ S := fun i hi ↦ hS i (mem_filter.mp hi).2
    have hSU_k : #S_U ≤ k := (card_le_card (filter_subset _ U)).trans hUk
    have hg''_mem : g'' ∈ juntasOn S k := ⟨S_U, hSU_S, hSU_k, hg''_sub⟩
    have hle_S : corr (toRealSign f) (toRealSign g'') ≤
        corrWithClass (toRealSign f) (juntasOn S k) := by
      refine le_csSup ⟨1, ?_⟩ ⟨g'', hg''_mem, rfl⟩
      rintro _ ⟨h, _, rfl⟩
      exact corr_toRealSign_le_one f h
    change corr (toRealSign f) (toRealSign g) - ε ≤ corr (toRealSign f) (toRealSign g'') at hcorr_lb
    linarith
  rw [hd_S, hd_all]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end InfluentialJuntaCorrelation

/-! ### Coordinate-Oracle Descriptors and Deterministic Evaluation Algorithms -/

section OracleDescriptors

/-- Syntactic descriptor of a constructed coordinate oracle (`corollary:get-oracles`,
`main-no-comments.tex:555-558`): stores two-stage restriction data `(firstMask, firstFix,
secondMask)`, discretization pairs `pairs`, and local-correction boosting masks `boostMasks`. -/
structure OracleDesc (ι : Type*) where
  /-- First-stage active coordinate set `A`. -/
  firstMask : Finset ι
  /-- First-stage fixed assignment `z` outside `A`. -/
  firstFix : ι → Bool
  /-- Second-stage active coordinate set `B`. -/
  secondMask : Finset ι
  /-- Number of discretization sample pairs. -/
  numPairs : ℕ
  /-- Discretization sample pairs `(w_m, u_m)`. -/
  pairs : Fin numPairs → (ι → Bool) × (ι → Bool)
  /-- Number of fixed local-correction boosting masks (`0` when unboosted). -/
  numBoost : ℕ
  /-- Fixed local-correction masks `y_r` boosting `0.05`-closeness to arbitrary `ν`-closeness. -/
  boostMasks : Fin numBoost → (ι → Bool)

/-- Base `0.05`-close Boolean function `evalRawDesc f θ` defined by `(firstMask, firstFix,
secondMask, pairs)`. -/
@[expose] noncomputable def evalRawDesc {ι : Type*} [DecidableEq ι]
    (f : (ι → Bool) → Bool) (θ : OracleDesc ι) (x : ι → Bool) : Bool :=
  signRound (fun x' ↦
    (∑ m : Fin θ.numPairs,
      (toRealSign f (θ.firstMask.piecewise (θ.secondMask.piecewise x' (θ.pairs m).1) θ.firstFix) -
        toRealSign f (θ.firstMask.piecewise (θ.pairs m).2 θ.firstFix))) /
      (θ.numPairs : ℝ)) x

/-- Boosted Boolean function `evalDesc f θ`: equals `evalRawDesc f θ` when `θ.numBoost = 0`, and
otherwise takes the majority of `localCorrectStep (evalRawDesc f θ) x (θ.boostMasks r)`. -/
@[expose] noncomputable def evalDesc {ι : Type*} [DecidableEq ι]
    (f : (ι → Bool) → Bool) (θ : OracleDesc ι) (x : ι → Bool) : Bool :=
  if θ.numBoost = 0 then evalRawDesc f θ x
  else boolMajority fun r : Fin θ.numBoost ↦
    localCorrectStep (evalRawDesc f θ) x (θ.boostMasks r)

/-- When `θ.numBoost ≠ 0`, `evalDesc f θ x` takes the majority over `θ.boostMasks`. -/
public theorem evalDesc_eq_of_numBoost_ne_zero {ι : Type*} [DecidableEq ι]
    (f : (ι → Bool) → Bool) {θ : OracleDesc ι} (h : θ.numBoost ≠ 0) (x : ι → Bool) :
    evalDesc f θ x = boolMajority fun r : Fin θ.numBoost ↦
      localCorrectStep (evalRawDesc f θ) x (θ.boostMasks r) := by
  rw [evalDesc, ite_eq_right h]

/-- Deterministic `2 * θ.numPairs`-query algorithm evaluating `evalRawDesc f θ x` with zero
error. -/
@[expose] noncomputable def runRawDesc {ι : Type} [DecidableEq ι]
    (θ : OracleDesc ι) (x : ι → Bool) : QueryAlg ι Bool :=
  (fun vals : Fin θ.numPairs → Bool × Bool ↦
    decide (((∑ m : Fin θ.numPairs,
      (signVal (vals m).1 - signVal (vals m).2)) / (θ.numPairs : ℝ)) < 0)) <$>
    finMapM fun m : Fin θ.numPairs ↦ do
      let b₁ ← queryFn (θ.firstMask.piecewise (θ.secondMask.piecewise x (θ.pairs m).1) θ.firstFix)
      let b₂ ← queryFn (θ.firstMask.piecewise (θ.pairs m).2 θ.firstFix)
      return (b₁, b₂)

/-- `runRawDesc θ x` makes at most `2 * θ.numPairs` queries and returns
`PMF.pure (evalRawDesc f θ x)`. -/
theorem runRawDesc_spec {ι : Type} [DecidableEq ι]
    (f : (ι → Bool) → Bool) (θ : OracleDesc ι) (x : ι → Bool) :
    ProbOracleComp.IsQueryBounded (runRawDesc θ x) (2 * θ.numPairs) ∧
      evalQueryAlg (runRawDesc θ x) f = PMF.pure (evalRawDesc f θ x) := by
  have hpair (m : Fin θ.numPairs) :
      ProbOracleComp.IsQueryBounded
        (queryFn (θ.firstMask.piecewise (θ.secondMask.piecewise x (θ.pairs m).1) θ.firstFix) >>=
          fun b₁ ↦ queryFn (θ.firstMask.piecewise (θ.pairs m).2 θ.firstFix) >>=
            fun b₂ ↦ pure (b₁, b₂)) 2 := by
    change ProbOracleComp.IsQueryBounded _ (1 + (1 + 0))
    exact (isQueryBounded_queryFn _).bind fun b₁ ↦
      (isQueryBounded_queryFn _).bind fun b₂ ↦ .pure (b₁, b₂) 0
  have hq : ProbOracleComp.IsQueryBounded (runRawDesc θ x) (2 * θ.numPairs) := by
    rw [Nat.mul_comm]
    exact isQueryBounded_map _ (isQueryBounded_finMapM hpair)
  refine ⟨hq, ?_⟩
  have hpure_pi : (Cslib.Probability.PMF.pi fun m : Fin θ.numPairs ↦
      PMF.pure (f (θ.firstMask.piecewise (θ.secondMask.piecewise x (θ.pairs m).1) θ.firstFix),
        f (θ.firstMask.piecewise (θ.pairs m).2 θ.firstFix))) =
      PMF.pure fun m : Fin θ.numPairs ↦
        (f (θ.firstMask.piecewise (θ.secondMask.piecewise x (θ.pairs m).1) θ.firstFix),
          f (θ.firstMask.piecewise (θ.pairs m).2 θ.firstFix)) := by
    ext vals
    simp only [Cslib.Probability.PMF.pi_apply, PMF.pure_apply, funext_iff]
    by_cases hall : ∀ m : Fin θ.numPairs, vals m =
        (f (θ.firstMask.piecewise (θ.secondMask.piecewise x (θ.pairs m).1) θ.firstFix),
          f (θ.firstMask.piecewise (θ.pairs m).2 θ.firstFix))
    · simp [hall]
    · push Not at hall
      obtain ⟨m₀, hm₀⟩ := hall
      have hnot : ¬∀ m : Fin θ.numPairs, vals m =
          (f (θ.firstMask.piecewise (θ.secondMask.piecewise x (θ.pairs m).1) θ.firstFix),
            f (θ.firstMask.piecewise (θ.pairs m).2 θ.firstFix)) := fun h ↦ hm₀ (h m₀)
      rw [ite_eq_right hnot]
      exact prod_eq_zero (mem_univ m₀) (by simp [hm₀])
  simp only [runRawDesc, evalQueryAlg_map, evalQueryAlg_finMapM,
    evalQueryAlg_bind, evalQueryAlg_pure, evalQueryAlg_queryFn, PMF.pure_bind]
  rw [hpure_pi, PMF.pure_map]
  rfl

/-- Deterministic `(2 + 4 * θ.numBoost) * θ.numPairs`-query algorithm evaluating `evalDesc f θ x`
with zero error. -/
noncomputable def runDesc {ι : Type} [DecidableEq ι]
    (θ : OracleDesc ι) (x : ι → Bool) : QueryAlg ι Bool :=
  if _h : θ.numBoost = 0 then runRawDesc θ x
  else
    boolMajority <$> finMapM fun r : Fin θ.numBoost ↦ do
      let b₁ ← runRawDesc θ (θ.boostMasks r)
      let b₂ ← runRawDesc θ (x + θ.boostMasks r)
      return xor b₁ b₂

/-- `runDesc θ x` makes at most `(2 + 4 * θ.numBoost) * θ.numPairs` queries and returns
`PMF.pure (evalDesc f θ x)`. -/
theorem runDesc_spec {ι : Type} [DecidableEq ι]
    (f : (ι → Bool) → Bool) (θ : OracleDesc ι) (x : ι → Bool) :
    ProbOracleComp.IsQueryBounded (runDesc θ x) ((2 + 4 * θ.numBoost) * θ.numPairs) ∧
      evalQueryAlg (runDesc θ x) f = PMF.pure (evalDesc f θ x) := by
  by_cases hb0 : θ.numBoost = 0
  · simp only [runDesc, evalDesc, hb0, ↓reduceDIte, ↓reduceIte, Nat.mul_zero, Nat.add_zero]
    exact runRawDesc_spec f θ x
  · simp only [runDesc, evalDesc, hb0, ↓reduceDIte, ↓reduceIte]
    have hstep (r : Fin θ.numBoost) :
        ProbOracleComp.IsQueryBounded
          (runRawDesc θ (θ.boostMasks r) >>= fun b₁ ↦
            runRawDesc θ (x + θ.boostMasks r) >>= fun b₂ ↦ pure (xor b₁ b₂))
          (4 * θ.numPairs) := by
      rw [show 4 * θ.numPairs = 2 * θ.numPairs + (2 * θ.numPairs + 0) by ring]
      exact (runRawDesc_spec f θ (θ.boostMasks r)).1.bind fun b₁ ↦
        (runRawDesc_spec f θ (x + θ.boostMasks r)).1.bind fun b₂ ↦ .pure (xor b₁ b₂) 0
    have hq0 : ProbOracleComp.IsQueryBounded
        (boolMajority <$> finMapM fun r : Fin θ.numBoost ↦
          runRawDesc θ (θ.boostMasks r) >>= fun b₁ ↦
            runRawDesc θ (x + θ.boostMasks r) >>= fun b₂ ↦ pure (xor b₁ b₂))
        (θ.numBoost * (4 * θ.numPairs)) :=
      isQueryBounded_map boolMajority (isQueryBounded_finMapM hstep)
    have hq_le : θ.numBoost * (4 * θ.numPairs) ≤ (2 + 4 * θ.numBoost) * θ.numPairs := by
      nlinarith
    refine ⟨hq0.mono hq_le, ?_⟩
    have hstep_eval (r : Fin θ.numBoost) :
        evalQueryAlg
          (runRawDesc θ (θ.boostMasks r) >>= fun b₁ ↦
            runRawDesc θ (x + θ.boostMasks r) >>= fun b₂ ↦ pure (xor b₁ b₂)) f =
        PMF.pure (localCorrectStep (evalRawDesc f θ) x (θ.boostMasks r)) := by
      rw [evalQueryAlg_bind, (runRawDesc_spec f θ (θ.boostMasks r)).2, PMF.pure_bind,
        evalQueryAlg_bind, (runRawDesc_spec f θ (x + θ.boostMasks r)).2, PMF.pure_bind,
        evalQueryAlg_pure]
      rfl
    have hpure_pi : (Cslib.Probability.PMF.pi fun r : Fin θ.numBoost ↦
        PMF.pure (localCorrectStep (evalRawDesc f θ) x (θ.boostMasks r))) =
        PMF.pure fun r : Fin θ.numBoost ↦
          localCorrectStep (evalRawDesc f θ) x (θ.boostMasks r) := by
      ext vals
      simp only [Cslib.Probability.PMF.pi_apply, PMF.pure_apply, funext_iff]
      by_cases hall : ∀ r : Fin θ.numBoost,
          vals r = localCorrectStep (evalRawDesc f θ) x (θ.boostMasks r)
      · simp [hall]
      · push Not at hall
        obtain ⟨r₀, hr₀⟩ := hall
        have hnot : ¬∀ r : Fin θ.numBoost,
            vals r = localCorrectStep (evalRawDesc f θ) x (θ.boostMasks r) := fun h ↦ hr₀ (h r₀)
        rw [ite_eq_right hnot]
        exact prod_eq_zero (mem_univ r₀) (by simp [hr₀])
    rw [evalQueryAlg_map, evalQueryAlg_finMapM]
    simp_rw [hstep_eval]
    rw [hpure_pi, PMF.pure_map]

end OracleDescriptors

end Papers.arxiv_2106_00287
