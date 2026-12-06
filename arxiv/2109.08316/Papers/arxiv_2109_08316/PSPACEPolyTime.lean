module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dhananjay Raju, Rüdiger Ehlers, Ufuk Topcu,
   "Adapting to the Behavior of Environments with Bounded Memory", arXiv:2109.08316,
   https://arxiv.org/abs/2109.08316, DOI: https://doi.org/10.4204/EPTCS.346.4. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_08316.PSPACEHardness
public import CslibFrontier.Computability.Complexity.Classes.Space.TQBF.Prenex
import CslibFrontier.Computability.Complexity.Classes.Space.GeneralizedGeography.Reduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-!
# Theorem 1: Polynomial-Time Reduction and PSPACE-Hardness (Section 3)

This module completes the PSPACE-hardness result of Theorem 1 (`lemma:winf_pspace`,
`main.tex:321-526`) of Dhananjay Raju, Rüdiger Ehlers, and Ufuk Topcu, *Adapting to the Behavior
of Environments with Bounded Memory* (`arXiv:2109.08316`).

We reduce `Cslib.Complexity.TQBFCNF` (`∃ u₀ ∀ v₀ ⋯ ∃ u_{m-1} ∀ v_{m-1}, ψ`) to
`AlternatingQBF` (`∀ x₀ ∃ y₀ ⋯ ∀ x_m ∃ y_m, ψ'`) by inserting a dummy outer universal variable
`x₀` and a dummy inner existential variable `y_m`, compose with `qbfGame`, prove polynomial-time
computability of the composite reduction, and conclude `PSPACEHard` for Problem Statement 1
(`BoundedEnvSynthesisReach`, `BoundedEnvSynthesisBuchi`, and `BoundedEnvSynthesisParity`) via
`Cslib.Complexity.TQBFCNF_pspaceHard`.

## Main definitions

* `Papers.arxiv_2109_08316.prenexCNFToAlternatingQBF`: converts a `PrenexCNF` instance into an
  equivalid in-bounds `AlternatingQBF` with `numRounds ≥ 1`.
* `Papers.arxiv_2109_08316.qbfReduce`: polynomial-time many-one reduction from `TQBFCNF` to
  `FinGameInstance`.

## Main results

* `Papers.arxiv_2109_08316.prenexCNFToAlternatingQBF_valid_iff`: validity equivalence with
  `TQBFCNF`.
* `Papers.arxiv_2109_08316.computableInPolyTime_qbfReduce`: polynomial-time computability of
  `qbfReduce`.
* `Papers.arxiv_2109_08316.boundedEnvSynthesisReach_pspaceHard`,
  `Papers.arxiv_2109_08316.boundedEnvSynthesisBuchi_pspaceHard`, and
  `Papers.arxiv_2109_08316.boundedEnvSynthesisParity_pspaceHard`: PSPACE-hardness of bounded-
  environment reactive synthesis (Problem Statement 1) for reachability, Büchi, and parity games.
-/

public section

namespace Papers.arxiv_2109_08316

open Cslib Cslib.Complexity Cslib.Logic.PL Turing Turing.MultiTapeTM

/-! ### Reducing `PrenexCNF` to `AlternatingQBF` -/

/-- Convert a `PrenexCNF` instance `∃ u₀ ∀ v₀ ⋯ ∃ u_{m-1} ∀ v_{m-1}, matrix` into an
`AlternatingQBF` instance `∀ x₀ ∃ y₀ ∀ x₁ ⋯ ∀ x_m ∃ y_m, clauses` with `m + 1 ≥ 1` rounds by
mapping each variable's last quantifier index `2i` to `y_i` and `2i + 1` to `x_{i+1}`. Non-closed
formulas map to the trivially unsatisfiable 1-round formula with a single empty clause. -/
def prenexCNFToAlternatingQBF (x : PrenexCNF) : AlternatingQBF :=
  let xs := QBF.roundVars x.rounds
  if x.matrix.all (fun c => c.all fun l => decide (l.1 ∈ xs)) then
    { numRounds := x.rounds.length + 1
      clauses := x.matrix.map fun c =>
        c.map fun l =>
          let pos := GeneralizedGeography.lastIdx xs l.1
          if pos % 2 = 0 then ((true, pos / 2), l.2)
          else ((false, pos / 2 + 1), l.2) }
  else
    { numRounds := 1, clauses := [[]] }

/-- The polynomial-time many-one reduction from `TQBFCNF` to Problem Statement 1 (`qbfGame`). -/
def qbfReduce (x : PrenexCNF) : FinGameInstance :=
  qbfGame (prenexCNFToAlternatingQBF x)

private lemma lastIdx_lt_length {xs : List ℕ} {v : ℕ} (hv : v ∈ xs) :
    GeneralizedGeography.lastIdx xs v < xs.length := by
  have hupd_true : ∀ (l : List ℕ) (σ : ℕ → Bool), v ∈ l →
      QBF.updates σ l (List.replicate l.length true) v = true := by
    intro l
    induction l with
    | nil => intro _ h; exact absurd h List.not_mem_nil
    | cons a l ih =>
      intro σ hmem
      simp only [List.length_cons, List.replicate_succ, QBF.updates]
      by_cases hvl : v ∈ l
      · exact ih _ hvl
      · obtain rfl : v = a := by simpa [hvl] using hmem
        rw [QBF.updates_of_notMem hvl, Function.update_self]
  have h1 := GeneralizedGeography.updates_eq_getD_lastIdx (fun _ => false) xs
    (List.replicate xs.length true) (List.length_replicate) v hv
  rw [hupd_true xs _ hv] at h1
  by_contra hge
  have hget : (List.replicate xs.length true).getD (GeneralizedGeography.lastIdx xs v) false =
      false := by
    rw [List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (by simp only [List.length_replicate]; omega)]
    rfl
  rw [hget] at h1
  exact Bool.noConfusion h1

/-- `prenexCNFToAlternatingQBF x` always has at least one quantifier round. -/
theorem prenexCNFToAlternatingQBF_numRounds_pos (x : PrenexCNF) :
    0 < (prenexCNFToAlternatingQBF x).numRounds := by
  dsimp only [prenexCNFToAlternatingQBF]
  split_ifs <;> dsimp only <;> omega

/-- Every literal in `prenexCNFToAlternatingQBF x` has index `< numRounds`. -/
theorem prenexCNFToAlternatingQBF_inBounds (x : PrenexCNF) :
    (prenexCNFToAlternatingQBF x).InBounds := by
  dsimp only [prenexCNFToAlternatingQBF]
  split_ifs with hall
  · rw [AlternatingQBF.inBounds_iff]
    have hvars : ∀ c ∈ x.matrix, ∀ l ∈ c, l.1 ∈ QBF.roundVars x.rounds := by
      simpa only [List.all_eq_true, decide_eq_true_eq] using hall
    intro c hc l hl
    obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
    obtain ⟨l₀, hl₀, rfl⟩ := List.mem_map.mp hl
    have hmem := hvars c₀ hc₀ l₀ hl₀
    have hlen : (QBF.roundVars x.rounds).length = 2 * x.rounds.length :=
      QBF.length_roundVars x.rounds
    have hpos_lt : GeneralizedGeography.lastIdx (QBF.roundVars x.rounds) l₀.1 <
        2 * x.rounds.length := hlen ▸ lastIdx_lt_length hmem
    dsimp only
    split_ifs <;> dsimp only <;> omega
  · rw [AlternatingQBF.inBounds_iff]
    intro c hc l hl
    simp only [List.mem_singleton] at hc
    subst hc
    exact absurd hl List.not_mem_nil

private def ValidPairs (ψ : AlternatingQBF) (xs ys : ℕ → Bool) (i : ℕ) : ℕ → Prop
  | 0 => ∃ by_ : Bool, ψ.evalMatrix xs (Function.update ys i by_) = true
  | rem + 1 =>
    ∃ by_ : Bool, ∀ bx : Bool,
      ValidPairs ψ (Function.update xs (i + 1) bx) (Function.update ys i by_) (i + 1) rem

private theorem validFrom_succ_iff_forall_validPairs (ψ : AlternatingQBF)
    (xs ys : ℕ → Bool) (i rem : ℕ) :
    ψ.ValidFrom xs ys i (rem + 1) ↔
      ∀ bx : Bool, ValidPairs ψ (Function.update xs i bx) ys i rem := by
  induction rem generalizing xs ys i with
  | zero =>
    simp only [AlternatingQBF.validFrom_succ_iff, AlternatingQBF.validFrom_zero_iff, ValidPairs]
  | succ rem ih =>
    rw [AlternatingQBF.validFrom_succ_iff]
    simp only [ValidPairs]
    exact forall_congr' fun bx => exists_congr fun by_ => ih _ _ (i + 1)

private theorem alternation_pairs_iff_validPairs (ψ : AlternatingQBF) (m : ℕ)
    (hnoY : ∀ c ∈ ψ.clauses, ∀ l ∈ c, l.1.1 = true → l.1.2 < m)
    (hnoX : ∀ c ∈ ψ.clauses, ∀ l ∈ c, l.1.1 = false → 0 < l.1.2 ∧ l.1.2 ≤ m)
    (j rem : ℕ) (hjr : j + rem = m) (zPref : List Bool) (hzlen : zPref.length = 2 * j)
    (xs ys : ℕ → Bool)
    (hxs : ∀ i, 0 < i → i ≤ j → xs i = zPref.getD (2 * (i - 1) + 1) false)
    (hys : ∀ i, i < j → ys i = zPref.getD (2 * i) false) :
    Alternation true (List.replicate (2 * rem) 1)
      (fun zRem =>
        let z := zPref ++ zRem
        ψ.evalMatrix
          (fun i => if i = 0 then false else z.getD (2 * (i - 1) + 1) false)
          (fun i => z.getD (2 * i) false) = true) ↔
    ValidPairs ψ xs ys j rem := by
  induction rem generalizing j zPref xs ys with
  | zero =>
    have hjm : j = m := by omega
    simp only [Nat.mul_zero, List.replicate_zero, Alternation, List.append_nil, ValidPairs]
    have heq : ∀ by_ : Bool,
        ψ.evalMatrix
          (fun i => if i = 0 then false else zPref.getD (2 * (i - 1) + 1) false)
          (fun i => zPref.getD (2 * i) false) =
        ψ.evalMatrix xs (Function.update ys j by_) := by
      intro by_
      apply Bool.eq_iff_iff.mpr
      rw [AlternatingQBF.evalMatrix_eq_true_iff, AlternatingQBF.evalMatrix_eq_true_iff]
      refine forall_congr' fun c => imp_congr_right fun hc => ?_
      rw [AlternatingQBF.evalClause_eq_true_iff, AlternatingQBF.evalClause_eq_true_iff]
      refine exists_congr fun l => and_congr_right fun hl => ?_
      cases hb : l.1.1
      · have hx := hnoX c hc l hl hb
        have hne : l.1.2 ≠ 0 := by omega
        simp only [Bool.false_eq_true, ↓reduceIte, hne, hxs l.1.2 hx.1 (by omega)]
      · have hy := hnoY c hc l hl hb
        have hne : l.1.2 ≠ j := by omega
        simp only [↓reduceIte, Function.update_of_ne hne, hys l.1.2 (by omega)]
    constructor
    · intro h
      exact ⟨false, by rw [← heq false]; exact h⟩
    · rintro ⟨by_, h⟩
      rw [heq by_]
      exact h
  | succ rem ih =>
    have h2 : 2 * (rem + 1) = 2 * rem + 2 := by omega
    rw [h2, List.replicate_succ, List.replicate_succ, alternation_true_one_cons]
    simp only [alternation_false_one_cons, ValidPairs]
    refine exists_congr fun by_ => forall_congr' fun bx => ?_
    have hstep := ih (j + 1) (by omega) (zPref ++ [by_, bx])
      (by simp [hzlen]; omega)
      (Function.update xs (j + 1) bx) (Function.update ys j by_)
      (fun i hi0 hij => by
        rcases eq_or_ne i (j + 1) with rfl | hne
        · rw [Function.update_self]
          have hidx : 2 * j + 1 = zPref.length + 1 := by omega
          rw [Nat.add_sub_cancel, hidx, List.getD_eq_getElem?_getD,
            List.getElem?_append_right (by omega)]
          simp
        · rw [Function.update_of_ne hne, hxs i hi0 (by omega)]
          have hlt : 2 * (i - 1) + 1 < zPref.length := by omega
          rw [List.getD_append _ _ _ _ hlt])
      (fun i hi => by
        rcases eq_or_ne i j with rfl | hne
        · rw [Function.update_self]
          have hidx : 2 * i = zPref.length := by omega
          rw [hidx, List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl]
          simp
        · rw [Function.update_of_ne hne, hys i (by omega)]
          have hlt : 2 * i < zPref.length := by omega
          rw [List.getD_append _ _ _ _ hlt])
    refine Iff.trans ?_ hstep
    apply alternation_congr_of_length
    intro zRem _
    have happ : zPref ++ ([by_] ++ ([bx] ++ zRem)) = (zPref ++ [by_, bx]) ++ zRem := by simp
    change (ψ.evalMatrix
        (fun i => if i = 0 then false
          else (zPref ++ ([by_] ++ ([bx] ++ zRem))).getD (2 * (i - 1) + 1) false)
        (fun i => (zPref ++ ([by_] ++ ([bx] ++ zRem))).getD (2 * i) false) = true) ↔ _
    rw [happ]

/-- Validity equivalence between `x ∈ TQBFCNF` and `(prenexCNFToAlternatingQBF x).Valid`. -/
theorem prenexCNFToAlternatingQBF_valid_iff (x : PrenexCNF) :
    (prenexCNFToAlternatingQBF x).Valid ↔ x ∈ TQBFCNF := by
  obtain ⟨ps, mat⟩ := x
  dsimp only [prenexCNFToAlternatingQBF]
  split_ifs with hall
  · set ψ : AlternatingQBF :=
      { numRounds := ps.length + 1
        clauses := mat.map fun c =>
          c.map fun l =>
            let pos := GeneralizedGeography.lastIdx (QBF.roundVars ps) l.1
            if pos % 2 = 0 then ((true, pos / 2), l.2)
            else ((false, pos / 2 + 1), l.2) }
    have hvars : ∀ c ∈ mat, ∀ l ∈ c, l.1 ∈ QBF.roundVars ps := by
      simpa only [List.all_eq_true, decide_eq_true_eq] using hall
    have hclosed := (QBF.closed_rounds_ofCNF_iff ps mat).2 hvars
    have hlen : (QBF.roundVars ps).length = 2 * ps.length := QBF.length_roundVars ps
    have hpos_lt : ∀ v ∈ QBF.roundVars ps,
        GeneralizedGeography.lastIdx (QBF.roundVars ps) v < 2 * ps.length :=
      fun v hv => hlen ▸ lastIdx_lt_length hv
    have hnoY : ∀ c ∈ ψ.clauses, ∀ l ∈ c, l.1.1 = true → l.1.2 < ps.length := by
      intro c hc l hl htrue
      obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
      obtain ⟨l₀, hl₀, rfl⟩ := List.mem_map.mp hl
      have hlt := hpos_lt l₀.1 (hvars c₀ hc₀ l₀ hl₀)
      dsimp only at htrue ⊢
      by_cases hev : GeneralizedGeography.lastIdx (QBF.roundVars ps) l₀.1 % 2 = 0
      · simp only [hev, ↓reduceIte]; omega
      · simp only [hev, ↓reduceIte, Bool.false_eq_true] at htrue
    have hnoX : ∀ c ∈ ψ.clauses, ∀ l ∈ c, l.1.1 = false → 0 < l.1.2 ∧ l.1.2 ≤ ps.length := by
      intro c hc l hl hfalse
      obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
      obtain ⟨l₀, hl₀, rfl⟩ := List.mem_map.mp hl
      have hlt := hpos_lt l₀.1 (hvars c₀ hc₀ l₀ hl₀)
      dsimp only at hfalse ⊢
      by_cases hev : GeneralizedGeography.lastIdx (QBF.roundVars ps) l₀.1 % 2 = 0
      · simp only [hev, ↓reduceIte, Bool.true_eq_false] at hfalse
      · simp only [hev, ↓reduceIte]; omega
    rw [AlternatingQBF.valid_iff, show ψ.numRounds = ps.length + 1 from rfl,
      validFrom_succ_iff_forall_validPairs]
    rw [mk_mem_TQBFCNF, mem_TQBF_iff_of_closed hclosed (fun _ => false),
      QBF.eval_rounds_eq_true_iff]
    have hiff_bx : ∀ bx : Bool,
        ValidPairs ψ (Function.update (fun _ => false) 0 bx) (fun _ => false) 0 ps.length ↔
          Alternation true (List.replicate (2 * ps.length) 1)
            (fun z =>
              ψ.evalMatrix
                (fun i => if i = 0 then false else z.getD (2 * (i - 1) + 1) false)
                (fun i => z.getD (2 * i) false) = true) := fun bx => by
      have h := alternation_pairs_iff_validPairs ψ ps.length hnoY hnoX 0 ps.length
        (Nat.zero_add _) [] rfl (Function.update (fun _ => false) 0 bx) (fun _ => false)
        (fun i hi0 hi1 => by omega) (fun i hi => by omega)
      simpa using h.symm
    simp only [hiff_bx, forall_const]
    apply alternation_congr_of_length
    intro z hz
    rw [sum_replicate_one] at hz
    rw [QBF.eval_ofCNF]
    have heval :
        ψ.evalMatrix
          (fun i => if i = 0 then false else z.getD (2 * (i - 1) + 1) false)
          (fun i => z.getD (2 * i) false) =
        mat.eval (QBF.updates (fun _ => false) (QBF.roundVars ps) z) := by
      apply Bool.eq_iff_iff.mpr
      rw [AlternatingQBF.evalMatrix_eq_true_iff, CNF.eval_eq_true_iff]
      simp only [ψ, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
      refine forall_congr' fun c => imp_congr_right fun hc => ?_
      rw [AlternatingQBF.evalClause_eq_true_iff, Clause.eval_eq_true_iff]
      simp only [List.mem_map, exists_exists_and_eq_and]
      refine exists_congr fun l => and_congr_right fun hl => ?_
      have hmem := hvars c hc l hl
      have hupd := GeneralizedGeography.updates_eq_getD_lastIdx
        (fun _ => false) (QBF.roundVars ps) z (by rw [hz, hlen]) l.1 hmem
      rw [hupd]
      set pos := GeneralizedGeography.lastIdx (QBF.roundVars ps) l.1
      by_cases heven : pos % 2 = 0
      · simp only [heven, ↓reduceIte, Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero heven)]
      · have hne : pos / 2 + 1 ≠ 0 := Nat.succ_ne_zero _
        have hodd : 2 * (pos / 2) + 1 = pos := by omega
        simp only [heven, ↓reduceIte, Bool.false_eq_true, hne, Nat.add_sub_cancel, hodd]
    rw [heval]
  · refine iff_of_false ?_ fun h => hall ?_
    · rw [AlternatingQBF.valid_iff, show (AlternatingQBF.mk 1 [[]]).numRounds = 1 from rfl,
        AlternatingQBF.validFrom_succ_iff]
      intro hvalid
      obtain ⟨_, h0⟩ := hvalid false
      rw [AlternatingQBF.validFrom_zero_iff, AlternatingQBF.evalMatrix_eq_true_iff] at h0
      have hnil := h0 [] (by simp)
      rw [AlternatingQBF.evalClause_eq_true_iff] at hnil
      rcases hnil with ⟨_, hl, _⟩
      cases hl
    · rw [mk_mem_TQBFCNF] at h
      simpa only [List.all_eq_true, decide_eq_true_eq] using
        (QBF.closed_rounds_ofCNF_iff ps mat).1 h.1

/-- Membership equivalence for `qbfReduce` across reachability, Büchi, and parity versions of
Problem Statement 1. -/
theorem qbfReduce_mem_iff (x : PrenexCNF) :
    (qbfReduce x ∈ BoundedEnvSynthesisReach ↔ x ∈ TQBFCNF) ∧
    (qbfReduce x ∈ BoundedEnvSynthesisBuchi ↔ x ∈ TQBFCNF) ∧
    (qbfReduce x ∈ BoundedEnvSynthesisParity ↔ x ∈ TQBFCNF) := by
  dsimp only [qbfReduce]
  set ψ := prenexCNFToAlternatingQBF x
  have hk : 0 < ψ.numRounds := prenexCNFToAlternatingQBF_numRounds_pos x
  have hb : ψ.InBounds := prenexCNFToAlternatingQBF_inBounds x
  have hwf : (qbfGame ψ).WellFormed := qbfGameBuilder_wellFormed true ψ hk
  have hB : ((qbfGame ψ).toParityGame hwf).IsBuchiGame := qbfGameBuilder_isBuchi true ψ hk
  have hval : ψ.Valid ↔ x ∈ TQBFCNF := prenexCNFToAlternatingQBF_valid_iff x
  have hT1R := theorem1_qbf_valid_iff_p2Wins ψ hk hb
  have hT1BP := theorem1_qbf_valid_iff_p2Wins_buchi_parity ψ hk hb
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_boundedEnvSynthesisReach_iff]
    constructor
    · rintro ⟨hwf', _, hW⟩
      exact hval.mp (hT1R.mpr (by simpa [qbfGameBuilder_k] using hW))
    · intro hx
      exact ⟨hwf, hB, by simpa [qbfGameBuilder_k] using hT1R.mp (hval.mpr hx)⟩
  · rw [mem_boundedEnvSynthesisBuchi_iff]
    constructor
    · rintro ⟨hwf', _, hW⟩
      exact hval.mp (hT1BP.1.mpr (by simpa [qbfGameBuilder_k] using hW))
    · intro hx
      exact ⟨hwf, hB, by simpa [qbfGameBuilder_k] using hT1BP.1.mp (hval.mpr hx)⟩
  · rw [mem_boundedEnvSynthesisParity_iff]
    constructor
    · rintro ⟨hwf', hW⟩
      exact hval.mp (hT1BP.2.mpr (by simpa [qbfGameBuilder_k] using hW))
    · intro hx
      exact ⟨hwf, by simpa [qbfGameBuilder_k] using hT1BP.2.mp (hval.mpr hx)⟩

/-! ### Polynomial-Time Computability of `qbfReduce` -/

section PolyTime

open ComputableInPolyTime

/-- Encoding of `AlternatingQBF`: unary `numRounds` paired with framed CNF clauses whose variable
indices are encoded in unary (matching `lastIdx`). -/
def encAlternatingQBF : AlternatingQBF ↪ List Bool :=
  (⟨fun ψ => (ψ.numRounds, ψ.clauses),
    fun a b h => by
      cases a; cases b
      simp only [Prod.mk.injEq] at h
      exact congrArg₂ AlternatingQBF.mk h.1 h.2⟩ :
    AlternatingQBF ↪ ℕ × List (List ((Bool × ℕ) × Bool))).trans
    (encPair encUnary (encList (encList (encPair (encPair encBool encUnary) encBool))))

private lemma encAlternatingQBF_apply (ψ : AlternatingQBF) :
    encAlternatingQBF ψ =
      encPair encUnary (encList (encList (encPair (encPair encBool encUnary) encBool)))
        (ψ.numRounds, ψ.clauses) := rfl

private theorem computableInPolyTime_altToPair :
    ComputableInPolyTime (fun ψ : AlternatingQBF => (ψ.numRounds, ψ.clauses))
      encAlternatingQBF
      (encPair encUnary (encList (encList (encPair (encPair encBool encUnary) encBool)))) :=
  ComputableInPolyTime.of_eq fun _ => rfl

private theorem computableInPolyTime_altOfPair :
    ComputableInPolyTime
      (fun p : ℕ × List (List ((Bool × ℕ) × Bool)) => AlternatingQBF.mk p.1 p.2)
      (encPair encUnary (encList (encList (encPair (encPair encBool encUnary) encBool))))
      encAlternatingQBF :=
  ComputableInPolyTime.of_eq fun _ => rfl

private theorem computableInPolyTime_mkAlt {γ : Type} {encIn : γ ↪ List Bool}
    {k : γ → ℕ} {cs : γ → List (List ((Bool × ℕ) × Bool))}
    (hk : ComputableInPolyTime k encIn encUnary)
    (hcs : ComputableInPolyTime cs encIn
      (encList (encList (encPair (encPair encBool encUnary) encBool)))) :
    ComputableInPolyTime (fun x => AlternatingQBF.mk (k x) (cs x)) encIn encAlternatingQBF :=
  computableInPolyTime_altOfPair.comp' (hk.prod hcs)

@[fun_prop]
private theorem computableInPolyTime_altNumRounds {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → AlternatingQBF} (hf : ComputableInPolyTime f encIn encAlternatingQBF) :
    ComputableInPolyTime (fun x => (f x).numRounds) encIn encUnary :=
  (computableInPolyTime_altToPair.comp' hf).fst'

@[fun_prop]
private theorem computableInPolyTime_altClauses {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → AlternatingQBF} (hf : ComputableInPolyTime f encIn encAlternatingQBF) :
    ComputableInPolyTime (fun x => (f x).clauses) encIn
      (encList (encList (encPair (encPair encBool encUnary) encBool))) :=
  (computableInPolyTime_altToPair.comp' hf).snd'

/-- `prenexCNFToAlternatingQBF` is polynomial-time computable. -/
theorem computableInPolyTime_prenexCNFToAlternatingQBF :
    ComputableInPolyTime prenexCNFToAlternatingQBF encPrenexCNF encAlternatingQBF := by
  have hrounds : ComputableInPolyTime (fun x : PrenexCNF => x.rounds) encPrenexCNF
      (encList (encPair encNat encNat)) := encPrenexCNF_rounds_polyTime id'
  have hmat : ComputableInPolyTime (fun x : PrenexCNF => x.matrix) encPrenexCNF
      (encList (encList (encPair encNat encBool))) := encPrenexCNF_matrix_polyTime id'
  have hxs : ComputableInPolyTime (fun x : PrenexCNF => QBF.roundVars x.rounds) encPrenexCNF
      (encList encNat) := by
    dsimp only [QBF.roundVars]
    fun_prop
  have hclosed : ComputableInPolyTime
      (fun x : PrenexCNF =>
        x.matrix.all (fun c => c.all fun l => decide (l.1 ∈ QBF.roundVars x.rounds)))
      encPrenexCNF encBool := by
    have hmem_any : ∀ (a : ℕ) (l : List ℕ),
        decide (a ∈ l) = l.any (fun y => decide (y = a)) := fun a l => by
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq, List.any_eq_true]
      exact ⟨fun h => ⟨a, h, rfl⟩, fun ⟨_, h, heq⟩ => heq ▸ h⟩
    simp only [hmem_any]
    refine allWithInput hmat ?_
    refine allWithInput (snd _ _) ?_
    refine anyWithInput (hxs.comp' ((fst _ _).comp' (fst _ _))) ?_
    exact decide_eq' (snd _ _) ((fst _ _).comp' ((snd _ _).comp' (fst _ _)))
  have hthen : ComputableInPolyTime
      (fun x : PrenexCNF =>
        AlternatingQBF.mk (x.rounds.length + 1)
          (x.matrix.map fun c =>
            c.map fun l =>
              let pos := GeneralizedGeography.lastIdx (QBF.roundVars x.rounds) l.1
              if pos % 2 = 0 then ((true, pos / 2), l.2)
              else ((false, pos / 2 + 1), l.2)))
      encPrenexCNF encAlternatingQBF := by
    refine computableInPolyTime_mkAlt (by fun_prop) ?_
    refine mapWithInput hmat ?_
    refine mapWithInput (snd _ _) ?_
    have hpos : ComputableInPolyTime
        (fun p : (PrenexCNF × Clause ℕ) × Literal ℕ =>
          GeneralizedGeography.lastIdx (QBF.roundVars p.1.1.rounds) p.2.1)
        (encPair (encPair encPrenexCNF (encList (encPair encNat encBool)))
          (encPair encNat encBool)) encUnary := by
      exact GeneralizedGeography.computableInPolyTime_lastIdx
        (hxs.comp' ((fst _ _).comp' (fst _ _))) (fst _ _ |>.comp' (snd _ _))
    have hcond : ComputableInPolyTime
        (fun p : (PrenexCNF × Clause ℕ) × Literal ℕ =>
          decide (GeneralizedGeography.lastIdx (QBF.roundVars p.1.1.rounds) p.2.1 % 2 = 0))
        (encPair (encPair encPrenexCNF (encList (encPair encNat encBool)))
          (encPair encNat encBool)) encBool := by
      have hmod : ComputableInPolyTime
          (fun p : (PrenexCNF × Clause ℕ) × Literal ℕ =>
            GeneralizedGeography.lastIdx (QBF.roundVars p.1.1.rounds) p.2.1 % 2)
          _ encUnary := unary_mod.comp' (hpos.prod (const 2))
      exact decide_eq' hmod (const 0)
    have hdiv : ComputableInPolyTime
        (fun p : (PrenexCNF × Clause ℕ) × Literal ℕ =>
          GeneralizedGeography.lastIdx (QBF.roundVars p.1.1.rounds) p.2.1 / 2)
        (encPair (encPair encPrenexCNF (encList (encPair encNat encBool)))
          (encPair encNat encBool)) encUnary :=
      unary_div' hpos (const 2)
    have hpol : ComputableInPolyTime
        (fun p : (PrenexCNF × Clause ℕ) × Literal ℕ => p.2.2)
        (encPair (encPair encPrenexCNF (encList (encPair encNat encBool)))
          (encPair encNat encBool)) encBool := (snd _ _).comp' (snd _ _)
    have hbranch1 := ((const (encOut := encBool) true).prod hdiv).prod hpol
    have hbranch2 :=
      ((const (encOut := encBool) false).prod (unary_add.comp' (hdiv.prod (const 1)))).prod hpol
    exact ite_decide hcond hbranch1 hbranch2
  have helse : ComputableInPolyTime
      (fun _ : PrenexCNF => AlternatingQBF.mk 1 [[]]) encPrenexCNF encAlternatingQBF :=
    const (AlternatingQBF.mk 1 [[]])
  have hite := ite' hclosed hthen helse
  have hfn : (fun x : PrenexCNF =>
      if x.matrix.all (fun c => c.all fun l => decide (l.1 ∈ QBF.roundVars x.rounds)) then
        AlternatingQBF.mk (x.rounds.length + 1)
          (x.matrix.map fun c =>
            c.map fun l =>
              let pos := GeneralizedGeography.lastIdx (QBF.roundVars x.rounds) l.1
              if pos % 2 = 0 then ((true, pos / 2), l.2)
              else ((false, pos / 2 + 1), l.2))
      else AlternatingQBF.mk 1 [[]]) = prenexCNFToAlternatingQBF := by
    funext x; rfl
  rwa [hfn] at hite

@[fun_prop]
private theorem computableInPolyTime_clauseHasLit {γ : Type} {encIn : γ ↪ List Bool}
    {c : γ → List ((Bool × ℕ) × Bool)} {isY : γ → Bool} {idx : γ → ℕ} {pol : γ → Bool}
    (hc : ComputableInPolyTime c encIn (encList (encPair (encPair encBool encUnary) encBool)))
    (hisY : ComputableInPolyTime isY encIn encBool)
    (hidx : ComputableInPolyTime idx encIn encUnary)
    (hpol : ComputableInPolyTime pol encIn encBool) :
    ComputableInPolyTime (fun x => clauseHasLit (c x) (isY x) (idx x) (pol x)) encIn encBool := by
  have hfn :
      (fun x => clauseHasLit (c x) (isY x) (idx x) (pol x)) =
      (fun x => (c x).any fun l =>
        decide (l.1.1 = isY x) && decide (l.1.2 = idx x) && decide (l.2 = pol x)) := by
    funext x; exact clauseHasLit_eq_any _ _ _ _
  rw [hfn]
  refine anyWithInput hc ?_
  have h1 : ComputableInPolyTime
      (fun p : γ × ((Bool × ℕ) × Bool) => decide (p.2.1.1 = isY p.1))
      (encPair encIn (encPair (encPair encBool encUnary) encBool)) encBool :=
    decide_eq' (((fst _ _).comp' (fst _ _)).comp' (snd _ _)) (hisY.comp' (fst _ _))
  have h2 : ComputableInPolyTime
      (fun p : γ × ((Bool × ℕ) × Bool) => decide (p.2.1.2 = idx p.1))
      (encPair encIn (encPair (encPair encBool encUnary) encBool)) encBool :=
    decide_eq' (((snd _ _).comp' (fst _ _)).comp' (snd _ _)) (hidx.comp' (fst _ _))
  have h3 : ComputableInPolyTime
      (fun p : γ × ((Bool × ℕ) × Bool) => decide (p.2.2 = pol p.1))
      (encPair encIn (encPair (encPair encBool encUnary) encBool)) encBool :=
    decide_eq' ((snd _ _).comp' (snd _ _)) (hpol.comp' (fst _ _))
  exact bool_and' (bool_and' h1 h2) h3

private theorem computableInPolyTime_boolToNat {γ : Type} {encIn : γ ↪ List Bool}
    {b : γ → Bool} (hb : ComputableInPolyTime b encIn encBool) :
    ComputableInPolyTime (fun x => (b x).toNat) encIn encUnary := by
  have h : ComputableInPolyTime (fun x => if b x = true then (1 : ℕ) else 0) encIn encUnary :=
    ite' hb (const 1) (const 0)
  have hfn : (fun x => if b x = true then (1 : ℕ) else 0) = (fun x => (b x).toNat) := by
    funext x; cases b x <;> rfl
  rwa [hfn] at h

private theorem computableInPolyTime_qbfE1Fn :
    ComputableInPolyTime (fun p : (AlternatingQBF × ℕ) × ℕ => qbfE1Fn p.1.1 p.1.2 p.2)
      (encPair (encPair encAlternatingQBF encUnary) encUnary) encUnary := by
  let encP := encPair (encPair encAlternatingQBF encUnary) encUnary
  have hψ : ComputableInPolyTime (fun p : (AlternatingQBF × ℕ) × ℕ => p.1.1)
      encP encAlternatingQBF := (fst _ _).comp' (fst _ _)
  have hu : ComputableInPolyTime (fun p : (AlternatingQBF × ℕ) × ℕ => p.1.2)
      encP encUnary := (snd _ _).comp' (fst _ _)
  have ha : ComputableInPolyTime (fun p : (AlternatingQBF × ℕ) × ℕ => p.2)
      encP encUnary := snd _ _
  have hk : ComputableInPolyTime (fun p : (AlternatingQBF × ℕ) × ℕ => p.1.1.numRounds)
      encP encUnary := computableInPolyTime_altNumRounds hψ
  have hcs := computableInPolyTime_altClauses hψ
  have hr : ComputableInPolyTime (fun p : (AlternatingQBF × ℕ) × ℕ => p.1.1.clauses.length)
      encP encUnary :=
    (length (enc := encList (encPair (encPair encBool encUnary) encBool))).comp' hcs
  have hbase : ComputableInPolyTime (fun p : (AlternatingQBF × ℕ) × ℕ => 1 + p.1.1.numRounds)
      encP encUnary := unary_add.comp' ((const 1).prod hk)
  have h2k : ComputableInPolyTime (fun p : (AlternatingQBF × ℕ) × ℕ => 2 * p.1.1.numRounds)
      encP encUnary := unary_mul.comp' ((const 2).prod hk)
  have hphase3 : ComputableInPolyTime
      (fun p : (AlternatingQBF × ℕ) × ℕ => 2 * p.1.1.numRounds * p.1.1.clauses.length)
      encP encUnary := unary_mul.comp' (h2k.prod hr)
  have hvEnd : ComputableInPolyTime
      (fun p : (AlternatingQBF × ℕ) × ℕ =>
        1 + p.1.1.numRounds + 2 * p.1.1.numRounds * p.1.1.clauses.length)
      encP encUnary := unary_add.comp' (hbase.prod hphase3)
  have hp1Win₁ : ComputableInPolyTime
      (fun p : (AlternatingQBF × ℕ) × ℕ =>
        1 + p.1.1.numRounds + 2 * p.1.1.numRounds * p.1.1.clauses.length + 1)
      encP encUnary := unary_add.comp' (hvEnd.prod (const 1))
  have hoff : ComputableInPolyTime
      (fun p : (AlternatingQBF × ℕ) × ℕ => p.1.2 - (1 + p.1.1.numRounds))
      encP encUnary := unary_sub.comp' (hu.prod hbase)
  have hpos : ComputableInPolyTime
      (fun p : (AlternatingQBF × ℕ) × ℕ => (p.1.2 - (1 + p.1.1.numRounds)) / 2)
      encP encUnary := unary_div' hoff (const 2)
  have hsat : ComputableInPolyTime
      (fun p : (AlternatingQBF × ℕ) × ℕ => decide ((p.1.2 - (1 + p.1.1.numRounds)) % 2 = 1))
      encP encBool := decide_eq' (unary_mod.comp' (hoff.prod (const 2))) (const 1)
  have hj : ComputableInPolyTime
      (fun p : (AlternatingQBF × ℕ) × ℕ => (p.1.2 - (1 + p.1.1.numRounds)) / 2 / p.1.1.numRounds)
      encP encUnary := unary_div' hpos hk
  have hi3 : ComputableInPolyTime
      (fun p : (AlternatingQBF × ℕ) × ℕ => (p.1.2 - (1 + p.1.1.numRounds)) / 2 % p.1.1.numRounds)
      encP encUnary := unary_mod.comp' (hpos.prod hk)
  have hi2 : ComputableInPolyTime (fun p : (AlternatingQBF × ℕ) × ℕ => p.1.2 - 1)
      encP encUnary := unary_sub.comp' (hu.prod (const 1))
  have h2i2 : ComputableInPolyTime (fun p : (AlternatingQBF × ℕ) × ℕ => 2 * (p.1.2 - 1))
      encP encUnary := unary_mul.comp' ((const 2).prod hi2)
  have h2i2p1 : ComputableInPolyTime (fun p : (AlternatingQBF × ℕ) × ℕ => 2 * (p.1.2 - 1) + 1)
      encP encUnary := unary_add.comp' (h2i2.prod (const 1))
  have h2i3 : ComputableInPolyTime
      (fun p : (AlternatingQBF × ℕ) × ℕ =>
        2 * ((p.1.2 - (1 + p.1.1.numRounds)) / 2 % p.1.1.numRounds))
      encP encUnary := unary_mul.comp' ((const 2).prod hi3)
  have h2i3p1 : ComputableInPolyTime
      (fun p : (AlternatingQBF × ℕ) × ℕ =>
        2 * ((p.1.2 - (1 + p.1.1.numRounds)) / 2 % p.1.1.numRounds) + 1)
      encP encUnary := unary_add.comp' (h2i3.prod (const 1))
  have hclause : ComputableInPolyTime
      (fun p : (AlternatingQBF × ℕ) × ℕ =>
        p.1.1.clauses.getD ((p.1.2 - (1 + p.1.1.numRounds)) / 2 / p.1.1.numRounds) [])
      encP (encList (encPair (encPair encBool encUnary) encBool)) :=
    listGetDWithInput hcs hj []
  have hpol3 : ComputableInPolyTime
      (fun p : (AlternatingQBF × ℕ) × ℕ =>
        decide (p.2 = 2 * ((p.1.2 - (1 + p.1.1.numRounds)) / 2 % p.1.1.numRounds) + 1))
      encP encBool := decide_eq' ha h2i3p1
  have hsat' : ComputableInPolyTime
      (fun p : (AlternatingQBF × ℕ) × ℕ =>
        decide ((p.1.2 - (1 + p.1.1.numRounds)) % 2 = 1) ||
          clauseHasLit
            (p.1.1.clauses.getD ((p.1.2 - (1 + p.1.1.numRounds)) / 2 / p.1.1.numRounds) [])
            false ((p.1.2 - (1 + p.1.1.numRounds)) / 2 % p.1.1.numRounds)
            (decide (p.2 = 2 * ((p.1.2 - (1 + p.1.1.numRounds)) / 2 % p.1.1.numRounds) + 1)))
      encP encBool :=
    bool_or' hsat (computableInPolyTime_clauseHasLit hclause (const false) hi3 hpol3)
  have hstep3 : ComputableInPolyTime
      (fun p : (AlternatingQBF × ℕ) × ℕ =>
        1 + p.1.1.numRounds + 2 * ((p.1.2 - (1 + p.1.1.numRounds)) / 2) +
          (decide ((p.1.2 - (1 + p.1.1.numRounds)) % 2 = 1) ||
            clauseHasLit
              (p.1.1.clauses.getD ((p.1.2 - (1 + p.1.1.numRounds)) / 2 / p.1.1.numRounds) [])
              false ((p.1.2 - (1 + p.1.1.numRounds)) / 2 % p.1.1.numRounds)
              (decide (p.2 =
                2 * ((p.1.2 - (1 + p.1.1.numRounds)) / 2 % p.1.1.numRounds) + 1))).toNat)
      encP encUnary :=
    unary_add.comp' ((unary_add.comp' (hbase.prod (unary_mul.comp' ((const 2).prod hpos)))).prod
      (computableInPolyTime_boolToNat hsat'))
  have hb0 := ite_decide (decide_eq' ha h2k) (const 0) hp1Win₁
  have hb2 := ite' (bool_or' (decide_eq' ha h2i2) (decide_eq' ha h2i2p1)) hu hp1Win₁
  have hb3 := ite_decide (decide_eq' ha h2k)
    (ite_decide (decide_eq' hoff (const 0)) hp1Win₁ hvEnd)
    (ite' (bool_or' (decide_eq' ha h2i3) (decide_eq' ha h2i3p1)) hstep3 hp1Win₁)
  have hbEnd := ite_decide (decide_eq' ha h2k) hvEnd hp1Win₁
  have hbP1 := ite_decide (decide_eq' hu hp1Win₁) hvEnd hp1Win₁
  have hall :=
    ite_decide (decide_eq' hu (const 0)) hb0
      (ite_decide (unary_lt' hu hbase) hb2
        (ite_decide (unary_lt' hu hvEnd) hb3
          (ite_decide (decide_eq' hu hvEnd) hbEnd hbP1)))
  have hfn :
      (fun p : (AlternatingQBF × ℕ) × ℕ =>
        if p.1.2 = 0 then
          if p.2 = 2 * p.1.1.numRounds then 0
          else 1 + p.1.1.numRounds + 2 * p.1.1.numRounds * p.1.1.clauses.length + 1
        else if p.1.2 < 1 + p.1.1.numRounds then
          if (decide (p.2 = 2 * (p.1.2 - 1)) || decide (p.2 = 2 * (p.1.2 - 1) + 1)) = true then
            p.1.2
          else 1 + p.1.1.numRounds + 2 * p.1.1.numRounds * p.1.1.clauses.length + 1
        else if p.1.2 < 1 + p.1.1.numRounds + 2 * p.1.1.numRounds * p.1.1.clauses.length then
          if p.2 = 2 * p.1.1.numRounds then
            if p.1.2 - (1 + p.1.1.numRounds) = 0 then
              1 + p.1.1.numRounds + 2 * p.1.1.numRounds * p.1.1.clauses.length + 1
            else 1 + p.1.1.numRounds + 2 * p.1.1.numRounds * p.1.1.clauses.length
          else if (decide (p.2 = 2 * ((p.1.2 - (1 + p.1.1.numRounds)) / 2 % p.1.1.numRounds)) ||
              decide (p.2 = 2 * ((p.1.2 - (1 + p.1.1.numRounds)) / 2 % p.1.1.numRounds) + 1)) =
              true then
            1 + p.1.1.numRounds + 2 * ((p.1.2 - (1 + p.1.1.numRounds)) / 2) +
              (decide ((p.1.2 - (1 + p.1.1.numRounds)) % 2 = 1) ||
                clauseHasLit
                  (p.1.1.clauses.getD ((p.1.2 - (1 + p.1.1.numRounds)) / 2 / p.1.1.numRounds) [])
                  false ((p.1.2 - (1 + p.1.1.numRounds)) / 2 % p.1.1.numRounds)
                  (decide (p.2 = 2 * ((p.1.2 - (1 + p.1.1.numRounds)) / 2 % p.1.1.numRounds) +
                    1))).toNat
          else 1 + p.1.1.numRounds + 2 * p.1.1.numRounds * p.1.1.clauses.length + 1
        else if p.1.2 = 1 + p.1.1.numRounds + 2 * p.1.1.numRounds * p.1.1.clauses.length then
          if p.2 = 2 * p.1.1.numRounds then
            1 + p.1.1.numRounds + 2 * p.1.1.numRounds * p.1.1.clauses.length
          else 1 + p.1.1.numRounds + 2 * p.1.1.numRounds * p.1.1.clauses.length + 1
        else if p.1.2 = 1 + p.1.1.numRounds + 2 * p.1.1.numRounds * p.1.1.clauses.length + 1 then
          1 + p.1.1.numRounds + 2 * p.1.1.numRounds * p.1.1.clauses.length
        else 1 + p.1.1.numRounds + 2 * p.1.1.numRounds * p.1.1.clauses.length + 1) =
      (fun p : (AlternatingQBF × ℕ) × ℕ => qbfE1Fn p.1.1 p.1.2 p.2) := by
    funext p; rfl
  rwa [hfn] at hall

private theorem computableInPolyTime_qbfE2Fn :
    ComputableInPolyTime (fun p : (AlternatingQBF × ℕ) × ℕ => qbfE2Fn true p.1.1 p.1.2 p.2)
      (encPair (encPair encAlternatingQBF encUnary) encUnary) encUnary := by
  let encP := encPair (encPair encAlternatingQBF encUnary) encUnary
  have hψ : ComputableInPolyTime (fun p : (AlternatingQBF × ℕ) × ℕ => p.1.1)
      encP encAlternatingQBF := (fst _ _).comp' (fst _ _)
  have hv : ComputableInPolyTime (fun p : (AlternatingQBF × ℕ) × ℕ => p.1.2)
      encP encUnary := (snd _ _).comp' (fst _ _)
  have hc : ComputableInPolyTime (fun p : (AlternatingQBF × ℕ) × ℕ => p.2)
      encP encUnary := snd _ _
  have hk : ComputableInPolyTime (fun p : (AlternatingQBF × ℕ) × ℕ => p.1.1.numRounds)
      encP encUnary := computableInPolyTime_altNumRounds hψ
  have hcs := computableInPolyTime_altClauses hψ
  have hr : ComputableInPolyTime (fun p : (AlternatingQBF × ℕ) × ℕ => p.1.1.clauses.length)
      encP encUnary :=
    (length (enc := encList (encPair (encPair encBool encUnary) encBool))).comp' hcs
  have hbase := unary_add.comp' ((const 1).prod hk)
  have hphase3 := unary_mul.comp' ((unary_mul.comp' ((const 2).prod hk)).prod hr)
  have hvEnd := unary_add.comp' (hbase.prod hphase3)
  have hp1Win₁ := unary_add.comp' (hvEnd.prod (const 1))
  have hp2Win₁ := unary_add.comp' (hvEnd.prod (const 2))
  have hi2 := unary_sub.comp' (hv.prod (const 1))
  have h2i2 : ComputableInPolyTime (fun p : (AlternatingQBF × ℕ) × ℕ => 2 * (p.1.2 - 1))
      encP encUnary := unary_mul.comp' ((const 2).prod hi2)
  have h2i2p1 := unary_add.comp' (h2i2.prod (const 1))
  have hi2p1 := unary_add.comp' (hi2.prod (const 1))
  have hoff := unary_sub.comp' (hv.prod hbase)
  have hpos := unary_div' hoff (const 2)
  have hsat := decide_eq' (unary_mod.comp' (hoff.prod (const 2))) (const 1)
  have hj := unary_div' hpos hk
  have hi3 := unary_mod.comp' (hpos.prod hk)
  have h2i3 : ComputableInPolyTime
      (fun p : (AlternatingQBF × ℕ) × ℕ =>
        2 * ((p.1.2 - (1 + p.1.1.numRounds)) / 2 % p.1.1.numRounds))
      encP encUnary := unary_mul.comp' ((const 2).prod hi3)
  have h2i3p1 := unary_add.comp' (h2i3.prod (const 1))
  have hclause := listGetDWithInput hcs hj []
  have hpol3 := decide_eq' hc h2i3p1
  have hsat' := bool_or' hsat (computableInPolyTime_clauseHasLit hclause (const true) hi3 hpol3)
  have hstep3 := unary_add.comp'
    ((unary_add.comp' (hbase.prod
      (unary_mul.comp' ((const 2).prod (unary_add.comp' (hpos.prod (const 1))))))).prod
      (computableInPolyTime_boolToNat hsat'))
  have hnextC := unary_add.comp'
    (hbase.prod (unary_mul.comp' ((const 2).prod
      (unary_mul.comp' ((unary_add.comp' (hj.prod (const 1))).prod hk)))))
  have hb2 := ite' (bool_or' (decide_eq' hc h2i2) (decide_eq' hc h2i2p1))
    (ite_decide (unary_lt' hi2p1 hk) (unary_add.comp' ((const 1).prod hi2p1))
      (ite_decide (decide_eq' hr (const 0)) hp2Win₁ hbase))
    hp1Win₁
  have hb3 := ite' (bool_or' (decide_eq' hc h2i3) (decide_eq' hc h2i3p1))
    (ite_decide (unary_lt' (unary_add.comp' (hi3.prod (const 1))) hk) hstep3
      (ite' (bool_not.comp' hsat') hp1Win₁
        (ite_decide (unary_lt' (unary_add.comp' (hj.prod (const 1))) hr) hnextC hvEnd)))
    hp1Win₁
  have hbP1 := ite_decide (decide_eq' hv hvEnd) hp1Win₁ hp2Win₁
  have hall :=
    ite_decide (decide_eq' hv (const 0)) (const 1)
      (ite_decide (unary_lt' hv hbase) hb2
        (ite_decide (unary_lt' hv hvEnd) hb3 hbP1))
  have hfn :
      (fun p : (AlternatingQBF × ℕ) × ℕ =>
        if p.1.2 = 0 then 1
        else if p.1.2 < 1 + p.1.1.numRounds then
          if (decide (p.2 = 2 * (p.1.2 - 1)) || decide (p.2 = 2 * (p.1.2 - 1) + 1)) = true then
            if p.1.2 - 1 + 1 < p.1.1.numRounds then 1 + (p.1.2 - 1 + 1)
            else if p.1.1.clauses.length = 0 then
              1 + p.1.1.numRounds + 2 * p.1.1.numRounds * p.1.1.clauses.length + 2
            else 1 + p.1.1.numRounds
          else 1 + p.1.1.numRounds + 2 * p.1.1.numRounds * p.1.1.clauses.length + 1
        else if p.1.2 < 1 + p.1.1.numRounds + 2 * p.1.1.numRounds * p.1.1.clauses.length then
          if (decide (p.2 = 2 * ((p.1.2 - (1 + p.1.1.numRounds)) / 2 % p.1.1.numRounds)) ||
              decide (p.2 = 2 * ((p.1.2 - (1 + p.1.1.numRounds)) / 2 % p.1.1.numRounds) + 1)) =
              true then
            if (p.1.2 - (1 + p.1.1.numRounds)) / 2 % p.1.1.numRounds + 1 < p.1.1.numRounds then
              1 + p.1.1.numRounds + 2 * ((p.1.2 - (1 + p.1.1.numRounds)) / 2 + 1) +
                (decide ((p.1.2 - (1 + p.1.1.numRounds)) % 2 = 1) ||
                  clauseHasLit
                    (p.1.1.clauses.getD ((p.1.2 - (1 + p.1.1.numRounds)) / 2 / p.1.1.numRounds) [])
                    true ((p.1.2 - (1 + p.1.1.numRounds)) / 2 % p.1.1.numRounds)
                    (decide (p.2 = 2 * ((p.1.2 - (1 + p.1.1.numRounds)) / 2 % p.1.1.numRounds) +
                      1))).toNat
            else if (!(decide ((p.1.2 - (1 + p.1.1.numRounds)) % 2 = 1) ||
                clauseHasLit
                  (p.1.1.clauses.getD ((p.1.2 - (1 + p.1.1.numRounds)) / 2 / p.1.1.numRounds) [])
                  true ((p.1.2 - (1 + p.1.1.numRounds)) / 2 % p.1.1.numRounds)
                  (decide (p.2 = 2 * ((p.1.2 - (1 + p.1.1.numRounds)) / 2 % p.1.1.numRounds) +
                    1)))) = true then
              1 + p.1.1.numRounds + 2 * p.1.1.numRounds * p.1.1.clauses.length + 1
            else if (p.1.2 - (1 + p.1.1.numRounds)) / 2 / p.1.1.numRounds + 1 <
                p.1.1.clauses.length then
              1 + p.1.1.numRounds +
                2 * (((p.1.2 - (1 + p.1.1.numRounds)) / 2 / p.1.1.numRounds + 1) *
                  p.1.1.numRounds)
            else 1 + p.1.1.numRounds + 2 * p.1.1.numRounds * p.1.1.clauses.length
          else 1 + p.1.1.numRounds + 2 * p.1.1.numRounds * p.1.1.clauses.length + 1
        else if p.1.2 = 1 + p.1.1.numRounds + 2 * p.1.1.numRounds * p.1.1.clauses.length then
          1 + p.1.1.numRounds + 2 * p.1.1.numRounds * p.1.1.clauses.length + 1
        else 1 + p.1.1.numRounds + 2 * p.1.1.numRounds * p.1.1.clauses.length + 2) =
      (fun p : (AlternatingQBF × ℕ) × ℕ => qbfE2Fn true p.1.1 p.1.2 p.2) := by
    funext p; rfl
  rwa [hfn] at hall

/-- Building the Section 3 reachability/Büchi game `qbfGame ψ` is polynomial-time computable. -/
theorem computableInPolyTime_qbfGame :
    ComputableInPolyTime qbfGame encAlternatingQBF encFinGameInstance := by
  have hk : ComputableInPolyTime (fun ψ : AlternatingQBF => ψ.numRounds)
      encAlternatingQBF encUnary := computableInPolyTime_altNumRounds id'
  have hr : ComputableInPolyTime (fun ψ : AlternatingQBF => ψ.clauses.length)
      encAlternatingQBF encUnary :=
    (length (enc := encList (encPair (encPair encBool encUnary) encBool))).comp'
      (computableInPolyTime_altClauses id')
  have hbase := unary_add.comp' ((const 1).prod hk)
  have h2k := unary_mul.comp' ((const 2).prod hk)
  have hphase3 := unary_mul.comp' (h2k.prod hr)
  have hvEnd := unary_add.comp' (hbase.prod hphase3)
  have hp2Win₁ := unary_add.comp' (hvEnd.prod (const 2))
  have hp2Win₂ := unary_add.comp' (hvEnd.prod (const 1))
  have hnumV₁ := unary_add.comp' (hvEnd.prod (const 3))
  have hnumV₂ := unary_add.comp' (hvEnd.prod (const 2))
  have hnumSigma := unary_add.comp' (h2k.prod (const 1))
  have hnumGamma := h2k
  have hk1 := unary_add.comp' (hk.prod (const 1))
  have he₁ : ComputableInPolyTime
      (fun ψ : AlternatingQBF =>
        (List.range (1 + ψ.numRounds + 2 * ψ.numRounds * ψ.clauses.length + 3)).map fun u =>
          (List.range (2 * ψ.numRounds + 1)).map fun a => qbfE1Fn ψ u a)
      encAlternatingQBF (encList (encList encNat)) := by
    refine mapWithInput (unary_range' hnumV₁) ?_
    refine mapWithInput (unary_range' (hnumSigma.comp' (fst _ _))) ?_
    exact unary_to_binary.comp' computableInPolyTime_qbfE1Fn
  have he₂ : ComputableInPolyTime
      (fun ψ : AlternatingQBF =>
        (List.range (1 + ψ.numRounds + 2 * ψ.numRounds * ψ.clauses.length + 2)).map fun v =>
          (List.range (2 * ψ.numRounds)).map fun c => qbfE2Fn true ψ v c)
      encAlternatingQBF (encList (encList encNat)) := by
    refine mapWithInput (unary_range' hnumV₂) ?_
    refine mapWithInput (unary_range' (hnumGamma.comp' (fst _ _))) ?_
    exact unary_to_binary.comp' computableInPolyTime_qbfE2Fn
  have hc₁ : ComputableInPolyTime
      (fun ψ : AlternatingQBF =>
        (List.range (1 + ψ.numRounds + 2 * ψ.numRounds * ψ.clauses.length + 3)).map fun u =>
          if u = 1 + ψ.numRounds + 2 * ψ.numRounds * ψ.clauses.length + 2 then 2 else 1)
      encAlternatingQBF (encList encNat) := by
    refine mapWithInput (unary_range' hnumV₁) ?_
    exact ite_decide (decide_eq' (snd _ _) (hp2Win₁.comp' (fst _ _)))
      (const (2 : ℕ)) (const (1 : ℕ))
  have hc₂ : ComputableInPolyTime
      (fun ψ : AlternatingQBF =>
        (List.range (1 + ψ.numRounds + 2 * ψ.numRounds * ψ.clauses.length + 2)).map fun v =>
          if v = 1 + ψ.numRounds + 2 * ψ.numRounds * ψ.clauses.length + 1 then 2 else 1)
      encAlternatingQBF (encList encNat) := by
    refine mapWithInput (unary_range' hnumV₂) ?_
    exact ite_decide (decide_eq' (snd _ _) (hp2Win₂.comp' (fst _ _)))
      (const (2 : ℕ)) (const (1 : ℕ))
  have hmk := computableInPolyTime_mkFinGameInstance
    hnumV₁ hnumV₂ hnumSigma hnumGamma (const (0 : ℕ)) he₁ he₂ hc₁ hc₂ hk1
  have hfn :
      (fun ψ : AlternatingQBF =>
        FinGameInstance.mk
          (1 + ψ.numRounds + 2 * ψ.numRounds * ψ.clauses.length + 3)
          (1 + ψ.numRounds + 2 * ψ.numRounds * ψ.clauses.length + 2)
          (2 * ψ.numRounds + 1) (2 * ψ.numRounds) 0
          ((List.range (1 + ψ.numRounds + 2 * ψ.numRounds * ψ.clauses.length + 3)).map fun u =>
            (List.range (2 * ψ.numRounds + 1)).map fun a => qbfE1Fn ψ u a)
          ((List.range (1 + ψ.numRounds + 2 * ψ.numRounds * ψ.clauses.length + 2)).map fun v =>
            (List.range (2 * ψ.numRounds)).map fun c => qbfE2Fn true ψ v c)
          ((List.range (1 + ψ.numRounds + 2 * ψ.numRounds * ψ.clauses.length + 3)).map fun u =>
            if u = 1 + ψ.numRounds + 2 * ψ.numRounds * ψ.clauses.length + 2 then 2 else 1)
          ((List.range (1 + ψ.numRounds + 2 * ψ.numRounds * ψ.clauses.length + 2)).map fun v =>
            if v = 1 + ψ.numRounds + 2 * ψ.numRounds * ψ.clauses.length + 1 then 2 else 1)
          (ψ.numRounds + 1)) = qbfGame := by
    funext ψ; exact (qbfGameBuilder_eq true ψ).symm
  rwa [hfn] at hmk

/-- `qbfReduce` is polynomial-time computable. -/
theorem computableInPolyTime_qbfReduce :
    ComputableInPolyTime qbfReduce encPrenexCNF encFinGameInstance :=
  computableInPolyTime_qbfGame.comp' computableInPolyTime_prenexCNFToAlternatingQBF

end PolyTime

/-! ### Theorem 1: PSPACE-Hardness of Bounded-Environment Reactive Synthesis -/

/-- `TQBFCNF` polynomial-time reduces to `BoundedEnvSynthesisReach`. -/
theorem polyTimeReducible_TQBFCNF_boundedEnvSynthesisReach :
    PolyTimeReducible encPrenexCNF encFinGameInstance TQBFCNF BoundedEnvSynthesisReach :=
  ⟨qbfReduce, computableInPolyTime_qbfReduce, fun x => (qbfReduce_mem_iff x).1.symm⟩

/-- `TQBFCNF` polynomial-time reduces to `BoundedEnvSynthesisBuchi`. -/
theorem polyTimeReducible_TQBFCNF_boundedEnvSynthesisBuchi :
    PolyTimeReducible encPrenexCNF encFinGameInstance TQBFCNF BoundedEnvSynthesisBuchi :=
  ⟨qbfReduce, computableInPolyTime_qbfReduce, fun x => (qbfReduce_mem_iff x).2.1.symm⟩

/-- `TQBFCNF` polynomial-time reduces to `BoundedEnvSynthesisParity`. -/
theorem polyTimeReducible_TQBFCNF_boundedEnvSynthesisParity :
    PolyTimeReducible encPrenexCNF encFinGameInstance TQBFCNF BoundedEnvSynthesisParity :=
  ⟨qbfReduce, computableInPolyTime_qbfReduce, fun x => (qbfReduce_mem_iff x).2.2.symm⟩

/-- **Theorem 1 (`lemma:winf_pspace`, `main.tex:321-526`)**: deciding whether `P₂` has a winning
strategy against every `k`-transducer environment in a reachability game is **PSPACE-hard**. -/
theorem boundedEnvSynthesisReach_pspaceHard :
    PSPACEHard encFinGameInstance BoundedEnvSynthesisReach :=
  TQBFCNF_pspaceHard.trans polyTimeReducible_TQBFCNF_boundedEnvSynthesisReach

/-- **Theorem 1 (`lemma:winf_pspace`, `main.tex:321-526`)**: deciding whether `P₂` has a winning
strategy against every `k`-transducer environment in a Büchi game is **PSPACE-hard**. -/
theorem boundedEnvSynthesisBuchi_pspaceHard :
    PSPACEHard encFinGameInstance BoundedEnvSynthesisBuchi :=
  TQBFCNF_pspaceHard.trans polyTimeReducible_TQBFCNF_boundedEnvSynthesisBuchi

/-- **Theorem 1 (`lemma:winf_pspace`, `main.tex:321-526`)**: deciding whether `P₂` has a winning
strategy against every `k`-transducer environment in a parity game is **PSPACE-hard**. -/
theorem boundedEnvSynthesisParity_pspaceHard :
    PSPACEHard encFinGameInstance BoundedEnvSynthesisParity :=
  TQBFCNF_pspaceHard.trans polyTimeReducible_TQBFCNF_boundedEnvSynthesisParity

end Papers.arxiv_2109_08316
