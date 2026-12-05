module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Romano, "On the complexity of SAT",
   arXiv:2111.06967, https://arxiv.org/abs/2111.06967. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Computability.Machines.Turing.MultiTape.Deterministic
public import Cslib.Foundations.Data.Nat.PolynomialBound
public import Papers.arxiv_2111_06967.BooleanFunctions
import Cslib.Foundations.Data.Polynomial.Monotone
import CslibFrontier.Computability.Machines.Turing.MultiTape.InputPrefix
import Mathlib.Algebra.Polynomial.Eval.SMul

/-!
# Turing Machine Time Complexity and Non-Polynomiality of SAT in Variable Count

This module formalizes the deterministic Turing machine definitions of Section 1
(`on_the_complexity_of_sat.tex:107-117`) and the main theorem of Section 4
(`on_the_complexity_of_sat.tex:333-345`, `arXiv:2111.06967`): there is no deterministic Turing
machine `M` with polynomial time complexity in the number of Boolean variables of its input such
that `L(M) = SAT`.

## Main definitions

* `Papers.arxiv_2111_06967.language`: the language `L(M)` accepted by a deterministic multi-tape
  Turing machine `Turing.MultiTapeTM` with respect to an accepting output set `accept`
  (Definition 1.9).
* `Papers.arxiv_2111_06967.HasTimeComplexity`: time complexity bound `T(w)` for a deterministic
  Turing machine (Definition 1.10 `def:time_complexity`).
* `Papers.arxiv_2111_06967.HasPolyVarTimeComplexity`: polynomial time complexity in the number
  of distinct Boolean variables of an input expression.
* `Papers.arxiv_2111_06967.InClassP`: the complexity class `𝒫` of languages decided in time
  polynomial in input length (Definition 1.11 `def:class_P`).

## Main results

* `Papers.arxiv_2111_06967.computes_append_of_runsInTime_le`: a deterministic Turing machine
  that halts within `|x|` steps on `x` produces the same output on every extension `x ++ y`.
* `Papers.arxiv_2111_06967.length_lt_of_runsInTime_of_sat`: any deterministic Turing machine
  accepting `SAT` must make strictly more than `|E|` moves on every Boolean expression `E`.
* `Papers.arxiv_2111_06967.no_poly_var_time_sat_dtm`,
  `Papers.arxiv_2111_06967.not_exists_poly_var_time_sat_dtm`: Main Theorem
  (`on_the_complexity_of_sat.tex:333-345`).
-/

public section

namespace Papers.arxiv_2111_06967

open Turing

/-! ### Deterministic Turing Machine Definitions (Definitions 1.9–1.11) -/

/-- The language `L(M)` accepted by a deterministic multi-tape Turing machine `tm` relative to an
accepting output set `accept` (Definition 1.9, `on_the_complexity_of_sat.tex:107-109`). -/
def language {k : ℕ} {Symbol State : Type*} (tm : MultiTapeTM k Symbol State)
    (accept : Set (List Symbol)) : Set (List Symbol) :=
  {w | ∃ out ∈ accept, tm.Computes w out}

/-- A deterministic Turing machine `tm` has time complexity `T(w)` if on every input `w` it halts
after making at most `T w` moves
(Definition 1.10 `def:time_complexity`, `on_the_complexity_of_sat.tex:111-113`). -/
def HasTimeComplexity {k : ℕ} {Symbol State : Type*} (tm : MultiTapeTM k Symbol State)
    (T : List Symbol → ℕ) : Prop :=
  ∀ w : List Symbol, tm.RunsInTime w (T w)

/-- A deterministic Turing machine `tm` over `Σ` has polynomial time complexity `P` in the number
of Boolean variables of its input if on every Boolean expression `e` it halts after at most
`P(numVars(e))` moves (`on_the_complexity_of_sat.tex:333-343`). -/
def HasPolyVarTimeComplexity {k : ℕ} {State : Type*} (tm : MultiTapeTM k SatSymbol State)
    (P : Polynomial ℕ) : Prop :=
  ∀ e : BoolExpr, tm.RunsInTime e.toWord (P.eval e.numVars)

/-- The complexity class `𝒫`: a language `L ⊆ Σ*` belongs to `𝒫` iff there is a finite-state
deterministic Turing machine `M` accepting `L` via a fixed accepting output string `yes` with
time complexity `P(|w|)` for some polynomial `P`
(Definition 1.11 `def:class_P`, `on_the_complexity_of_sat.tex:115-117`). -/
def InClassP {Symbol : Type*} (L : Set (List Symbol)) : Prop :=
  ∃ (k : ℕ) (State : Type) (_ : Finite State) (tm : MultiTapeTM k Symbol State)
    (yes : List Symbol) (P : Polynomial ℕ),
    language tm {yes} = L ∧ HasTimeComplexity tm (fun w ↦ P.eval w.length)

/-! ### Input-Prefix Indistinguishability and Lower Bound on Moves -/

/-- A deterministic multi-tape Turing machine produces at most one halting output on any input. -/
theorem computes_unique {k : ℕ} {Symbol State : Type*} {tm : MultiTapeTM k Symbol State}
    {w out₁ out₂ : List Symbol} (h₁ : tm.Computes w out₁) (h₂ : tm.Computes w out₂) :
    out₁ = out₂ := by
  obtain ⟨u₁, hhalt₁, hout₁⟩ := h₁
  obtain ⟨u₂, hhalt₂, hout₂⟩ := h₂
  rcases le_total u₁ u₂ with hle | hle
  · have heq := tm.runFrom_eq_of_halt (tm.initCfg w) hle hhalt₁
    rw [← hout₁, ← hout₂, heq]
  · have heq := tm.runFrom_eq_of_halt (tm.initCfg w) hle hhalt₂
    rw [← hout₁, ← hout₂, heq]

/-- If a deterministic multi-tape Turing machine halts on `x` within `t ≤ x.length` moves and
computes `out`, then it computes the same output `out` on every extension `x ++ y`. -/
theorem computes_append_of_runsInTime_le {k : ℕ} {Symbol State : Type*}
    {tm : MultiTapeTM k Symbol State} {x y out : List Symbol} {t : ℕ}
    (ht : t ≤ x.length) (hrun : tm.RunsInTime x t) (hcomp : tm.Computes x out) :
    tm.Computes (x ++ y) out := by
  have hhalt : (tm.runFrom (tm.initCfg x) t).Halted := MultiTapeTM.runsInTime_iff_halted.mp hrun
  have hout : (tm.runFrom (tm.initCfg x) t).output = out :=
    computes_unique ⟨t, hhalt, rfl⟩ hcomp
  have hm := MultiTapeTM.matches_runFrom_append tm x y ht
  exact ⟨t, hm.state.symm.trans hhalt, hm.output.symm.trans hout⟩

/-- If a deterministic multi-tape Turing machine halts on `x` within `t ≤ x.length` moves, then
it accepts `x` iff it accepts any extension `x ++ y`. -/
theorem mem_language_iff_append_of_runsInTime_le {k : ℕ} {Symbol State : Type*}
    {tm : MultiTapeTM k Symbol State} {accept : Set (List Symbol)}
    {x y : List Symbol} {t : ℕ} (ht : t ≤ x.length) (hrun : tm.RunsInTime x t) :
    x ∈ language tm accept ↔ x ++ y ∈ language tm accept := by
  have hhalt : (tm.runFrom (tm.initCfg x) t).Halted := MultiTapeTM.runsInTime_iff_halted.mp hrun
  let out := (tm.runFrom (tm.initCfg x) t).output
  have hx : tm.Computes x out := ⟨t, hhalt, rfl⟩
  have hxy : tm.Computes (x ++ y) out := computes_append_of_runsInTime_le ht hrun hx
  constructor
  · rintro ⟨out', hout', hcomp'⟩
    rw [computes_unique hcomp' hx] at hout'
    exact ⟨out, hout', hxy⟩
  · rintro ⟨out', hout', hcomp'⟩
    rw [computes_unique hcomp' hxy] at hout'
    exact ⟨out, hout', hx⟩

/-- Any deterministic multi-tape Turing machine accepting `SAT` must take strictly more than
`|E|` moves on every Boolean expression `E` (`on_the_complexity_of_sat.tex:344`). -/
theorem length_lt_of_runsInTime_of_sat {k : ℕ} {State : Type*}
    {tm : MultiTapeTM k SatSymbol State} {accept : Set (List SatSymbol)}
    (hlang : language tm accept = SAT) (e : BoolExpr) {t : ℕ}
    (hrun : tm.RunsInTime e.toWord t) : e.length < t := by
  by_contra hle
  push Not at hle
  rw [e.length_eq_toWord_length] at hle
  by_cases hsat : e.toWord ∈ SAT
  · have hmem : e.toWord ++ [.lparen] ∈ SAT := by
      rw [← hlang] at hsat ⊢
      exact (mem_language_iff_append_of_runsInTime_le hle hrun).mp hsat
    exact append_lparen_not_mem_SAT e hmem
  · have hnot : e.toWord ++ [.or, .x, .one] ∉ SAT := by
      rw [← hlang] at hsat ⊢
      exact mt (mem_language_iff_append_of_runsInTime_le hle hrun).mpr hsat
    exact hnot (append_or_x1_mem_SAT e)

/-! ### Main Theorem (`on_the_complexity_of_sat.tex:333-345`) -/

/-- **Main Theorem** (`on_the_complexity_of_sat.tex:333-345`):
no deterministic Turing machine `tm` with polynomial time complexity in the number of Boolean
variables of its input can accept `SAT`. -/
theorem no_poly_var_time_sat_dtm {k : ℕ} {State : Type*}
    (tm : MultiTapeTM k SatSymbol State) (accept : Set (List SatSymbol))
    (P : Polynomial ℕ)
    (hlang : language tm accept = SAT)
    (htime : HasPolyVarTimeComplexity tm P) : False := by
  -- Step 1: obtain an N_P-ary Boolean function f with P(N_P) < length(f) (Lemma 2).
  obtain ⟨N, hN, f, hPlt⟩ := lemma_func_length_greater_poly P
  -- Step 2: pick a shortest Boolean expression F representing f (functional completeness).
  obtain ⟨F, hFequiv, hFlen⟩ := exists_boolExpr_length_eq hN f
  have hPltF : P.eval N < F.length := hFlen ▸ hPlt
  -- Step 3: by minimality of |F| and Lemma 3, every variable index in F is at most N.
  have hmax : F.maxVar ≤ N := by
    by_contra hgt
    push Not at hgt
    obtain ⟨F', _, hF'equiv, hF'lt⟩ := lemma_simplification hN f F hFequiv hgt
    have hle : funcLength f ≤ F'.length := funcLength_le hF'equiv
    omega
  -- Step 4: hence F contains at most N distinct variables, so P(numVars(F)) ≤ P(N).
  have hnum : F.numVars ≤ N := F.numVars_le_of_maxVar_le hmax
  have hPmono : P.eval F.numVars ≤ P.eval N := P.monotone_eval hnum
  -- Step 5: any dTM accepting SAT must make > |F| moves on F, contradicting P(N) < |F|.
  have hFlt : F.length < P.eval F.numVars :=
    length_lt_of_runsInTime_of_sat hlang F (htime F)
  omega

/-- Existential-negation form of the Main Theorem (`on_the_complexity_of_sat.tex:333-335`):
there is no deterministic Turing machine with polynomial time complexity in the number of Boolean
variables of its input whose language equals `SAT`. -/
theorem not_exists_poly_var_time_sat_dtm :
    ¬ ∃ (k : ℕ) (State : Type) (tm : MultiTapeTM k SatSymbol State)
      (accept : Set (List SatSymbol)) (P : Polynomial ℕ),
      language tm accept = SAT ∧ HasPolyVarTimeComplexity tm P := by
  rintro ⟨_, _, tm, accept, P, hlang, htime⟩
  exact no_poly_var_time_sat_dtm tm accept P hlang htime

/-- Strengthening of the Main Theorem to any `Cslib.PolynomiallyBounded` running-time function `T`
of the number of Boolean variables (covering all asymptotically polynomial bounds `O(n^d)`). -/
theorem no_polynomiallyBounded_var_time_sat_dtm {k : ℕ} {State : Type*}
    (tm : MultiTapeTM k SatSymbol State) (accept : Set (List SatSymbol))
    (T : ℕ → ℕ) (hT : Cslib.PolynomiallyBounded T)
    (hlang : language tm accept = SAT)
    (htime : ∀ e : BoolExpr, tm.RunsInTime e.toWord (T e.numVars)) : False := by
  obtain ⟨c, d, hcd⟩ := Cslib.polynomiallyBounded_iff_le.mp hT
  let P : Polynomial ℕ := Polynomial.C c * (Polynomial.X + 1) ^ d
  refine no_poly_var_time_sat_dtm tm accept P hlang fun e ↦ ?_
  refine (htime e).mono ?_
  simpa [P] using hcd e.numVars

/-! ### Non-Vacuity Witnesses -/

/-- Non-vacuity of `SAT` and its complement on Boolean expressions: `x1` is satisfiable (`∈ SAT`)
while `x1 ∧ ¬x1` is an unsatisfiable Boolean expression (`∉ SAT`). -/
theorem sat_nontrivial :
    (StratExpr.mkVar 1 Nat.one_pos).toWord ∈ SAT ∧ constFalseExpr.toWord ∉ SAT := by
  constructor
  · exact (toWord_mem_SAT_iff _).mpr ((isSatisfiable_iff _).mpr
      ⟨fun _ ↦ true, (satisfies_iff _ _).mpr (by simp)⟩)
  · intro h
    obtain ⟨T, hT⟩ := (isSatisfiable_iff _).mp ((toWord_mem_SAT_iff _).mp h)
    rw [satisfies_iff, eval_constFalseExpr] at hT
    exact Bool.noConfusion hT

/-- Non-vacuity of `lemma_simplification`: `x1 ∨ x2 ∧ ¬x2` represents the projection
`v ↦ v 0 : 𝔹^1 → 𝔹` with maximum variable index `2 > 1`, and satisfies all hypotheses of
`lemma_simplification`. -/
theorem lemma_simplification_nonvacuity :
    ∃ (n : ℕ), 0 < n ∧ ∃ (f : Cslib.BooleanFunction n) (F : BoolExpr),
      BoolFuncEquiv F.interp f ∧ n < F.maxVar := by
  let x1 : StratExpr .term := .ofNeg (.ofAtom (.var 1 Nat.one_pos))
  let x2 : StratExpr .neg := .ofAtom (.var 2 (by omega))
  let F : BoolExpr := .or x1 (.ofTerm (.and x2 (.ofNeg (.not x2))))
  refine ⟨1, Nat.one_pos, fun v ↦ v ⟨0, Nat.one_pos⟩, F, ?_, ?_⟩
  · rw [boolFuncEquiv_interp_iff]
    intro env
    simp [F, x1, x2]
  · have hmem : 2 ∈ F.vars := by simp [F, x1, x2]
    have hle : 2 ≤ F.maxVar := F.le_maxVar_of_mem_vars hmem
    omega

/-- Non-vacuity of `InClassP` and `HasPolyVarTimeComplexity`: the nontrivial language
`{w : List SatSymbol | w.head? = some .x}` is decided in 1 move by a 1-state `MultiTapeTM`. -/
theorem inClassP_and_polyVarTime_nonvacuity :
    InClassP {w : List SatSymbol | w.head? = some .x} ∧
    ∃ (tm : MultiTapeTM 0 SatSymbol Unit) (P : Polynomial ℕ),
      HasPolyVarTimeComplexity tm P := by
  let tm : MultiTapeTM 0 SatSymbol Unit :=
    MultiTapeTM.ofTr () fun _ inp _ ↦
      { inputTape := 0
        workTapes := fun i ↦ i.elim0
        output := if inp = some .x then some .one else some .zero
        state := none }
  have hstep : ∀ w : List SatSymbol,
      tm.runFrom (tm.initCfg w) 1 =
        { state := none
          inputPos := 1
          workTapes := fun i ↦ i.elim0
          workTapePos := fun i ↦ i.elim0
          output := if w.head? = some .x then [.one] else [.zero] } := by
    intro w
    change tm.step (tm.initCfg w) = _
    rw [tm.step_of_state (q := ()) rfl]
    have hinp : (tm.initCfg w).inputSymbol = w.head? := by
      cases w with
      | nil => exact inputSymbol_eq_none_of_boundary (Or.inr rfl)
      | cons a l =>
        have h := inputSymbolInner (cfg := tm.initCfg (a :: l)) 0 rfl (Nat.succ_pos l.length)
        exact h
    rw [hinp]
    simp only [tm, MultiTapeTM.tr_ofTr]
    refine Cfg.ext_zero_tapes rfl ?_ ?_
    · simp [Action.apply, MultiTapeNTM.initCfg, Cfg.init]
    · simp only [Action.apply, MultiTapeNTM.initCfg, Cfg.init, List.nil_append]
      split_ifs <;> rfl
  have hrun1 : ∀ w : List SatSymbol, tm.RunsInTime w 1 := fun w ↦
    MultiTapeTM.runsInTime_of_halted (by rw [hstep w])
  refine ⟨⟨0, Unit, inferInstance, tm, [.one], 1, ?_, fun w ↦ by simpa using hrun1 w⟩,
    ⟨tm, 1, fun e ↦ by simpa using hrun1 e.toWord⟩⟩
  ext w
  constructor
  · rintro ⟨out, hout, hcomp⟩
    simp only [Set.mem_singleton_iff] at hout
    subst hout
    have hcomp1 : tm.Computes w (if w.head? = some .x then [.one] else [.zero]) :=
      ⟨1, by rw [hstep w], by rw [hstep w]⟩
    have heq := computes_unique hcomp hcomp1
    by_contra hne
    have hne' : w.head? ≠ some .x := hne
    simp [hne'] at heq
  · intro hw
    have hw' : w.head? = some .x := hw
    refine ⟨[.one], rfl, 1, by rw [hstep w], ?_⟩
    rw [hstep w]
    simp [hw']

/-- Non-degeneracy regression check for `InClassP`: any language accepted by a machine with
constant `0`-move time complexity is either `∅` or `Set.univ`. -/
theorem inClassP_zero_bound_trivial {Symbol : Type*} {L : Set (List Symbol)}
    {k : ℕ} {State : Type} (tm : MultiTapeTM k Symbol State) (yes : List Symbol)
    (hlang : language tm {yes} = L) (htime : HasTimeComplexity tm (fun _ ↦ 0)) :
    L = ∅ ∨ L = Set.univ := by
  by_cases h0 : [] ∈ L
  · right
    ext y
    simp only [Set.mem_univ, iff_true]
    rw [← hlang] at h0 ⊢
    exact (mem_language_iff_append_of_runsInTime_le (Nat.le_refl 0) (htime [])).mp h0
  · left
    ext y
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hy
    rw [← hlang] at h0 hy
    exact h0 ((mem_language_iff_append_of_runsInTime_le (Nat.le_refl 0) (htime [])).mpr hy)

end Papers.arxiv_2111_06967
