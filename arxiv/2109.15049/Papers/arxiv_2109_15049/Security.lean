module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenhua Gao, Li Yang, DaoDe Zhang, Xia Liu,
   "Quantum Identity-Based Encryption from the Learning with Errors Problem", arXiv:2109.15049,
   https://arxiv.org/abs/2109.15049. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_15049.SecurityReduction
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Languages.Probabilistic.Simulation
import CslibFrontier.Probability.PMF.Bind
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Theorem 2: Full Adaptive ROM Security of QIBE from Prime-Modulus LWE (Section 3.4)

This module completes Section 3.4 (`main.tex:360–442`) of Gao–Yang–Zhang–Liu (`arXiv:2109.15049`):
1. `game3Idx_coin_prob`: exact algebraic abort-factor identity
   `Pr[Game_3_idx_coin = true] - 1 / 2 = (1 / Q_H) * (Pr[Game_3 = true] - 1 / 2)` for every valid
   adversary (`QIBEAdversary.IsValid`).
2. **Theorem 2 (`theorem2_security`, Eq. `\ref{finalEquation}`)**:
   combining Hops 1–5 and exact Game 5 uniformity yields
   `Adv_A^QIBE ≤ Q_H * Adv_B^LWE + (n * Q_H + n * Q_ID + 1) * (8 * 2^(-n / 12))`.
3. `theorem2_asymptotic_full_security`: asymptotic full security (`Cslib.Crypto.Negligible`
   QIBE advantage) under `Cslib.Crypto.PrimeLWE.DecisionLWE` and `Cslib.Crypto.IsPPTTest`.
4. Unconditional joint non-vacuity (`gpvSecurityParamFamily`, `exists_gpvSecurityParamFamily`,
   `concreteValidAdversary`, `theorem2_nonvacuity_witness`): constructs an explicit prime-modulus
   parameter family via Bertrand's postulate and a concrete two-phase adversary exercising both `H`
   and `Extract` on orthogonal quantum challenge states, jointly witnessing `theorem1_correctness`,
   `qibe_correctness`, and `theorem2_security` under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2109_15049.gpvSecurityParamFamily`: explicit Bertrand-postulate parameter
  family satisfying all `GPVParams`, smoothness (`hσ_smooth`), and decryption-margin conditions.
* `Papers.arxiv_2109_15049.concreteValidAdversary`: concrete two-phase adaptive adversary making
  non-trivial `H` and `Extract` queries on distinct identities and orthogonal quantum states.

## Main results

* `Papers.arxiv_2109_15049.game3Idx_coin_prob`: exact `1 / Q_H` abort-scaling identity for
  `game3Idx` post-processed by `coinOnNone`.
* `Papers.arxiv_2109_15049.theorem2_security`: **Theorem 2** (`\label{theorem2222}`, Eq.
  `\ref{finalEquation}`, `main.tex:362–368`).
* `Papers.arxiv_2109_15049.theorem2_asymptotic_full_security`: asymptotic negligible QIBE
  advantage under `Cslib.Crypto.PrimeLWE.DecisionLWE`.
* `Papers.arxiv_2109_15049.exists_gpvSecurityParamFamily`: unconditional joint parameter
  existence theorem for Theorems 1, QIBE correctness, and Theorem 2.
* `Papers.arxiv_2109_15049.theorem2_nonvacuity_witness`: unconditional joint instantiation of
  `theorem2_security`, `theorem1_correctness`, and `qibe_correctness`.
-/

public section

namespace Papers.arxiv_2109_15049

open Cslib.Crypto Cslib.OracleComp Cslib.Probability Cslib.Quantum Filter Real
open scoped BigOperators ENNReal Matrix NNReal

/-! ### Exact Abort-Factor Identity (`Game_3` vs `Game_3_idx`) -/

/-- Helper: under `eagerROMOracle`, a `ChooseWellFormed` Phase-1 execution records `cd.idStar`
with a valid `hashIdx = some idx`, `idx < s1.hCount`, and `isExtracted = false`. -/
private theorem eagerROMOracle_choose_wellFormed (P : GPVParams) {State : Type}
    (A : Matrix (Fin P.n) (Fin P.m) (ZMod P.q))
    {seenH seenExt : Finset (Fin P.n → Bool)}
    {prog : Cslib.OracleComp (qibeOracleSpec P) (ChallengeData P State)}
    (hwf : ChooseWellFormed seenH seenExt prog)
    (s : ROMState P)
    (hH : ∀ id, id ∈ seenH ↔ (s.table id).hashIdx.isSome)
    (hExt : ∀ id, id ∈ seenExt ↔ (s.table id).isExtracted = true)
    (hlt : ∀ id idx, (s.table id).hashIdx = some idx → idx < s.hCount)
    (hnoH : ∀ id U idx, s.table id ≠ .hashed U idx)
    {cd : ChallengeData P State} {s1 : ROMState P}
    (hmem : (cd, s1) ∈ ((interpret (eagerROMOracle P A) prog).run s).support) :
    (∃ idx < s1.hCount, (s1.table cd.idStar).hashIdx = some idx) ∧
      (s1.table cd.idStar).isExtracted = false := by
  induction hwf generalizing s with
  | pure seenH seenExt cd' hcdH hcdExt =>
    simp only [run_interpret_pure, Cslib.Probability.PMF.monad_pure_eq_pure,
      PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩
    have hsome : (s1.table cd.idStar).hashIdx.isSome := (hH cd.idStar).mp hcdH
    obtain ⟨idx, hidx⟩ := Option.isSome_iff_exists.mp hsome
    refine ⟨⟨idx, hlt cd.idStar idx hidx, hidx⟩, ?_⟩
    exact Bool.eq_false_iff.mpr fun ht => hcdExt ((hExt cd.idStar).mpr ht)
  | hash seenH seenExt id cont hcont ih =>
    have hbind : ((interpret (eagerROMOracle P A)
          (PFunctor.FreeM.liftBind (QIBEQuery.hash id) cont)).run s) =
        (eagerROMOracle P A (.hash id) s).bind fun x =>
          (interpret (eagerROMOracle P A) (cont x.1)).run x.2 := by
      let cont' : qibeOracleSpec P (QIBEQuery.hash id) →
          Cslib.OracleComp (qibeOracleSpec P) (ChallengeData P State) := cont
      have hq : PFunctor.FreeM.liftBind (QIBEQuery.hash id) cont =
          query (QIBEQuery.hash id) >>= cont' := rfl
      rw [hq, run_interpret_bind, run_interpret_query]
      rfl
    rw [hbind] at hmem
    obtain ⟨⟨U, s'⟩, hstep, hrest⟩ := (PMF.mem_support_bind_iff _ _ _).mp hmem
    rw [eagerROMOracle_hash] at hstep
    cases hst : s.table id with
    | empty =>
      rw [hst] at hstep
      obtain ⟨⟨U', R'⟩, _, heq⟩ := (PMF.mem_support_map_iff _ _ _).mp hstep
      cases heq
      refine ih U _ ?_ ?_ ?_ ?_ hrest
      · intro id'
        by_cases he : id' = id
        · subst he; simp
        · simp [he, hH id']
      · intro id'
        by_cases he : id' = id
        · subst he
          have hnot : id' ∉ seenExt := by
            intro hin
            have ht := (hExt id').mp hin
            simp [hst] at ht
          simp [hnot]
        · simp [he, hExt id']
      · intro id' idx hid'
        dsimp only at hid' ⊢
        by_cases he : id' = id
        · subst he; simp only [Function.update_self, ROMEntry.hashIdx_extracted,
            Option.some.injEq] at hid'
          omega
        · simp only [Function.update_of_ne he] at hid'
          have := hlt id' idx hid'; omega
      · intro id' U0 idx0
        by_cases he : id' = id
        · subst he; simp
        · simp only [Function.update_of_ne he]; exact hnoH id' U0 idx0
    | hashed U0 idx0 => exact absurd hst (hnoH id U0 idx0)
    | extracted U0 idx0 R0 ef0 =>
      rw [hst] at hstep
      simp only [PMF.support_pure, Set.mem_singleton_iff] at hstep
      cases hstep
      have hid_in : id ∈ seenH := (hH id).mpr (by simp [hst])
      rw [Finset.insert_eq_of_mem hid_in] at ih
      exact ih U s hH hExt hlt hnoH hrest
  | extract seenH seenExt id hseen cont hcont ih =>
    have hbind : ((interpret (eagerROMOracle P A)
          (PFunctor.FreeM.liftBind (QIBEQuery.extract id) cont)).run s) =
        (eagerROMOracle P A (.extract id) s).bind fun x =>
          (interpret (eagerROMOracle P A) (cont x.1)).run x.2 := by
      let cont' : qibeOracleSpec P (QIBEQuery.extract id) →
          Cslib.OracleComp (qibeOracleSpec P) (ChallengeData P State) := cont
      have hq : PFunctor.FreeM.liftBind (QIBEQuery.extract id) cont =
          query (QIBEQuery.extract id) >>= cont' := rfl
      rw [hq, run_interpret_bind, run_interpret_query]
      rfl
    rw [hbind] at hmem
    obtain ⟨⟨R, s'⟩, hstep, hrest⟩ := (PMF.mem_support_bind_iff _ _ _).mp hmem
    rw [eagerROMOracle_extract] at hstep
    cases hst : s.table id with
    | empty =>
      have hsome := (hH id).mp hseen
      simp [hst] at hsome
    | hashed U0 idx0 => exact absurd hst (hnoH id U0 idx0)
    | extracted U0 idx0 R0 ef0 =>
      rw [hst] at hstep
      simp only [PMF.support_pure, Set.mem_singleton_iff] at hstep
      cases hstep
      refine ih R _ ?_ ?_ ?_ ?_ hrest
      · intro id'
        by_cases he : id' = id
        · subst he; simp [hseen]
        · simp [he, hH id']
      · intro id'
        by_cases he : id' = id
        · subst he; simp
        · simp [he, hExt id']
      · intro id' idx hid'
        dsimp only at hid' ⊢
        by_cases he : id' = id
        · subst he
          simp only [Function.update_self, ROMEntry.hashIdx_extracted, Option.some.injEq] at hid'
          subst hid'
          exact hlt id' idx0 (by simp [hst])
        · simp only [Function.update_of_ne he] at hid'
          exact hlt id' idx hid'
      · intro id' U1 idx1
        by_cases he : id' = id
        · subst he; simp
        · simp only [Function.update_of_ne he]; exact hnoH id' U1 idx1

/-- Helper: under `eagerROMOracle`, Phase 1 satisfies `s1.hCount ≤ qH1` when hash-cost-bounded. -/
private theorem eagerROMOracle_hCount_le (P : GPVParams)
    (A : Matrix (Fin P.n) (Fin P.m) (ZMod P.q)) {α : Type}
    {prog : Cslib.OracleComp (qibeOracleSpec P) α} {b : ℕ}
    (hb : IsCostBounded hashCost prog b) {s s' : ROMState P} {a : α}
    (hmem : (a, s') ∈ ((interpret (eagerROMOracle P A) prog).run s).support) :
    s'.hCount ≤ s.hCount + b :=
  hb.measure_le (eagerROMOracle P A) (fun t => t.hCount) (fun q t res t' hx => by
    cases q with
    | hash id =>
      rw [eagerROMOracle_hash] at hx
      cases hst : t.table id with
      | empty =>
        rw [hst] at hx
        obtain ⟨⟨U, R⟩, _, heq⟩ := (PMF.mem_support_map_iff _ _ _).mp hx
        cases heq; simp
      | hashed _ _ =>
        rw [hst] at hx; simp only [PMF.support_pure, Set.mem_singleton_iff] at hx
        cases hx; simp
      | extracted _ _ _ _ =>
        rw [hst] at hx; simp only [PMF.support_pure, Set.mem_singleton_iff] at hx
        cases hx; simp
    | extract id =>
      rw [eagerROMOracle_extract] at hx
      cases hst : t.table id with
      | empty =>
        rw [hst] at hx; simp only [PMF.support_pure, Set.mem_singleton_iff] at hx
        cases hx; simp
      | hashed _ _ =>
        rw [hst] at hx; simp only [PMF.support_pure, Set.mem_singleton_iff] at hx
        cases hx; simp
      | extracted _ _ _ _ =>
        rw [hst] at hx; simp only [PMF.support_pure, Set.mem_singleton_iff] at hx
        cases hx; simp) hmem

/-- Helper: under `eagerROMOracle`, a Phase-2 program avoiding `Extract(idStar)` keeps
`(s2.table idStar).isExtracted = false`. -/
private theorem eagerROMOracle_not_extract_preserves (P : GPVParams)
    (A : Matrix (Fin P.n) (Fin P.m) (ZMod P.q)) (idStar : Fin P.n → Bool) {α : Type}
    {prog : Cslib.OracleComp (qibeOracleSpec P) α}
    (hno : QueriesSatisfy (fun q => q ≠ QIBEQuery.extract idStar) prog)
    {s s' : ROMState P} {a : α}
    (h0 : (s.table idStar).isExtracted = false)
    (hmem : (a, s') ∈ ((interpret (eagerROMOracle P A) prog).run s).support) :
    (s'.table idStar).isExtracted = false := by
  let size : ROMState P → ℕ := fun t => if (t.table idStar).isExtracted then 1 else 0
  have hle : size s' ≤ size s + 0 :=
    hno.measure_le (eagerROMOracle P A) size (fun q t res t' hx => by
      dsimp only [size]
      cases q with
      | hash id =>
        have hne : QIBEQuery.hash id ≠ QIBEQuery.extract idStar := by intro h; cases h
        rw [eagerROMOracle_hash] at hx
        have hstep : (if (t'.table idStar).isExtracted then 1 else 0) ≤
            (if (t.table idStar).isExtracted then 1 else 0) := by
          cases hst : t.table id with
          | empty =>
            rw [hst] at hx
            obtain ⟨⟨U, R⟩, _, heq⟩ := (PMF.mem_support_map_iff _ _ _).mp hx
            cases heq
            by_cases he : idStar = id
            · subst he; simp
            · simp [he]
          | hashed _ _ =>
            rw [hst] at hx; simp only [PMF.support_pure, Set.mem_singleton_iff] at hx
            cases hx; exact le_rfl
          | extracted _ _ _ _ =>
            rw [hst] at hx; simp only [PMF.support_pure, Set.mem_singleton_iff] at hx
            cases hx; exact le_rfl
        exact hstep.trans (Nat.le_add_right _ _)
      | extract id =>
        by_cases he : id = idStar
        · subst he
          cases (t'.table id).isExtracted <;> cases (t.table id).isExtracted
          all_goals simp only [Bool.false_eq_true, ↓reduceIte]
          all_goals split_ifs with h
          all_goals try exact absurd rfl h
          all_goals omega
        · have hstep : (if (t'.table idStar).isExtracted then 1 else 0) ≤
              (if (t.table idStar).isExtracted then 1 else 0) := by
            rw [eagerROMOracle_extract] at hx
            cases hst : t.table id with
            | empty =>
              rw [hst] at hx
              simp only [PMF.support_pure, Set.mem_singleton_iff] at hx
              cases hx; exact le_rfl
            | hashed _ _ =>
              rw [hst] at hx
              simp only [PMF.support_pure, Set.mem_singleton_iff] at hx
              cases hx; exact le_rfl
            | extracted _ _ _ _ =>
              rw [hst] at hx
              simp only [PMF.support_pure, Set.mem_singleton_iff] at hx
              cases hx
              have hne' : idStar ≠ id := Ne.symm he
              simp [hne']
          exact hstep.trans (Nat.le_add_right _ _)) hmem
  dsimp only [size] at hle
  simp only [h0, Bool.false_eq_true, ↓reduceIte, add_zero] at hle
  by_contra hne
  have ht : (s'.table idStar).isExtracted = true := Bool.eq_true_of_not_eq_false hne
  simp only [ht, ↓reduceIte] at hle
  omega

/-- Helper: every result in the support of interpreting an `AllReturns R` program satisfies `R`. -/
private theorem allReturns_of_support (P : GPVParams) {α : Type} {R : α → Prop}
    (O : (q : QIBEQuery P) → StateT (ROMState P) PMF (qibeOracleSpec P q))
    {prog : Cslib.OracleComp (qibeOracleSpec P) α} (h : AllReturns R prog)
    {s s' : ROMState P} {a : α}
    (hmem : (a, s') ∈ ((interpret O prog).run s).support) : R a := by
  induction h generalizing s with
  | pure a' ha' =>
    simp only [run_interpret_pure, Cslib.Probability.PMF.monad_pure_eq_pure,
      PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩
    exact ha'
  | liftBind q cont _ ih =>
    have hbind : ((interpret O (PFunctor.FreeM.liftBind q cont)).run s) =
        (O q s).bind fun x => (interpret O (cont x.1)).run x.2 := by
      change (interpret O (query q >>= cont)).run s = _
      rw [run_interpret_bind, run_interpret_query]
      rfl
    rw [hbind] at hmem
    obtain ⟨⟨r, s1⟩, _, hrest⟩ := (PMF.mem_support_bind_iff _ _ _).mp hmem
    exact ih r hrest

/-- **Exact abort-factor identity (`Game_3` vs `Game_3_idx`, `main.tex:413–421`)**:
for any valid adversary `Adv` (`QIBEAdversary.IsValid Q_H Q_ID Adv`), guessing `i* ← Unif(Fin Q_H)`
and outputting a fair coin on abort scales the bias away from `1 / 2` by exactly `1 / Q_H`:
`Pr[Game_3_idx_coin = true] - 1 / 2 = (1 / Q_H) * (Pr[Game_3 = true] - 1 / 2)`. -/
theorem game3Idx_coin_prob (P : GPVParams) {State : Type}
    {Q_H Q_ID : ℕ} (hQH : 0 < Q_H) (Adv : QIBEAdversary P State)
    (hval : Adv.IsValid Q_H Q_ID) :
    (((game3Idx P Q_H hQH Adv).bind coinOnNone).toOuterMeasure {true}).toReal - 1 / 2 =
      (1 / (Q_H : ℝ)) * (((game3 P Adv).toOuterMeasure {true}).toReal - 1 / 2) := by
  have _ : NeZero Q_H := ⟨hQH.ne'⟩
  obtain ⟨qH1, _, _, _, hQH_le, _, hchH, _, _, _, hchWF, hguNoExt⟩ := hval
  -- Define the joint distribution over `(A, β, cd, s1)` and the Phase-2 success probability.
  let stage1 : PMF (Matrix (Fin P.n) (Fin P.m) (ZMod P.q) × Bool ×
      ChallengeData P State × ROMState P) :=
    (PMF.uniformOfFintype (Matrix (Fin P.n) (Fin P.m) (ZMod P.q))).bind fun A =>
      (PMF.uniformOfFintype Bool).bind fun β =>
        ((interpret (eagerROMOracle P A) (Adv.choose A)).run (ROMState.empty P)).map
          fun ⟨cd, s1⟩ => (A, β, cd, s1)
  let phase2 (x : Matrix (Fin P.n) (Fin P.m) (ZMod P.q) × Bool ×
      ChallengeData P State × ROMState P) : PMF Bool :=
    let (A, β, cd, s1) := x
    (realChallengeView P A (s1.table cd.idStar).hashVal cd β).bind fun ⟨c1, c0⟩ =>
      ((interpret (eagerROMOracle P A) (Adv.guess cd.st c1 c0)).run s1).map fun ⟨β', _⟩ =>
        decide (β' = β)
  have hgame3_eq : game3 P Adv = stage1.bind phase2 := by
    rw [game3_eq]
    dsimp only [stage1, phase2]
    simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
  have hidx_eq : (game3Idx P Q_H hQH Adv).bind coinOnNone =
      stage1.bind fun x =>
        (PMF.uniformOfFintype (Fin Q_H)).bind fun iStar =>
          let (A, β, cd, s1) := x
          if ((s1.table cd.idStar).hashIdx == some iStar.val) &&
              !(s1.table cd.idStar).isExtracted then
            (realChallengeView P A (s1.table cd.idStar).hashVal cd β).bind fun ⟨c1, c0⟩ =>
              ((interpret (eagerROMOracle P A) (Adv.guess cd.st c1 c0)).run s1).bind fun ⟨β', s2⟩ =>
                coinOnNone (if !(s2.table cd.idStar).isExtracted then
                  some (decide (β' = β)) else none)
          else PMF.uniformOfFintype Bool := by
    rw [game3Idx_eq]
    dsimp only [stage1]
    simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
    congr 1; funext A
    rw [PMF.bind_comm]
    congr 1; funext β
    rw [PMF.bind_comm]
    congr 1; funext ⟨cd, s1⟩
    congr 1; funext iStar
    split_ifs
    · simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
    · rw [PMF.pure_bind, coinOnNone_none]
  -- On every `x ∈ stage1.support`, `cd.idStar` has a unique index `j : Fin Q_H` and is never
  -- extracted in Phase 1 or Phase 2, giving an exact pointwise formula at `true`.
  have hpointwise : ∀ x ∈ stage1.support,
      (((PMF.uniformOfFintype (Fin Q_H)).bind fun iStar =>
        let (A, β, cd, s1) := x
        if ((s1.table cd.idStar).hashIdx == some iStar.val) &&
            !(s1.table cd.idStar).isExtracted then
          (realChallengeView P A (s1.table cd.idStar).hashVal cd β).bind fun ⟨c1, c0⟩ =>
            ((interpret (eagerROMOracle P A) (Adv.guess cd.st c1 c0)).run s1).bind fun ⟨β', s2⟩ =>
              coinOnNone (if !(s2.table cd.idStar).isExtracted then
                some (decide (β' = β)) else none)
        else PMF.uniformOfFintype Bool) true) =
      (Q_H : ℝ≥0∞)⁻¹ * (phase2 x true) +
        ((Q_H - 1 : ℕ) : ℝ≥0∞) * (Q_H : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ := by
    rintro ⟨A, β, cd, s1⟩ hx
    dsimp only [stage1] at hx
    obtain ⟨A', _, hx1⟩ := (PMF.mem_support_bind_iff _ _ _).mp hx
    obtain ⟨β', _, hx2⟩ := (PMF.mem_support_bind_iff _ _ _).mp hx1
    obtain ⟨⟨cd', s1'⟩, hmem1, heq⟩ := (PMF.mem_support_map_iff _ _ _).mp hx2
    rcases Prod.mk.inj heq with ⟨rfl, heq1⟩
    rcases Prod.mk.inj heq1 with ⟨rfl, heq2⟩
    rcases Prod.mk.inj heq2 with ⟨rfl, rfl⟩
    have hwf1 := eagerROMOracle_choose_wellFormed P A' (hchWF A') (ROMState.empty P)
      (fun id => by simp)
      (fun id => by simp)
      (fun id idx h => by simp at h)
      (fun id U idx h => by simp at h)
      hmem1
    obtain ⟨⟨idx, hidx_lt, hidx_eq⟩, hext1⟩ := hwf1
    have hcnt_le : s1'.hCount ≤ qH1 := by
      simpa using eagerROMOracle_hCount_le P A' (hchH A') hmem1
    let j : Fin Q_H := ⟨idx, by omega⟩
    have hinner_eq :
        ((realChallengeView P A' (s1'.table cd'.idStar).hashVal cd' β').bind fun ⟨c1, c0⟩ =>
          ((interpret (eagerROMOracle P A') (Adv.guess cd'.st c1 c0)).run s1').bind fun ⟨β'', s2⟩ =>
            coinOnNone (if !(s2.table cd'.idStar).isExtracted then
              some (decide (β'' = β')) else none)) =
        phase2 (A', β', cd', s1') := by
      dsimp only [phase2]
      congr 1; funext ⟨c1, c0⟩
      rw [PMF.map]
      apply Cslib.Probability.PMF.bind_congr_on_support
      rintro ⟨β'', s2⟩ hmem2
      have hno := allReturns_of_support P (eagerROMOracle P A') (hguNoExt A') hmem1 c1 c0
      have hext2 := eagerROMOracle_not_extract_preserves P A' cd'.idStar hno hext1 hmem2
      simp only [hext2, Bool.not_false, ↓reduceIte, coinOnNone_some, Function.comp_def]
    rw [PMF.bind_apply, tsum_fintype]
    have hterm : ∀ iStar : Fin Q_H,
        (PMF.uniformOfFintype (Fin Q_H) iStar) *
          (if ((s1'.table cd'.idStar).hashIdx == some iStar.val) &&
              !(s1'.table cd'.idStar).isExtracted then
            (realChallengeView P A' (s1'.table cd'.idStar).hashVal cd' β').bind fun ⟨c1, c0⟩ =>
              ((interpret (eagerROMOracle P A') (Adv.guess cd'.st c1 c0)).run s1').bind
                fun ⟨β'', s2⟩ =>
                  coinOnNone (if !(s2.table cd'.idStar).isExtracted then
                    some (decide (β'' = β')) else none)
          else PMF.uniformOfFintype Bool) true =
        if iStar = j then (Q_H : ℝ≥0∞)⁻¹ * phase2 (A', β', cd', s1') true
        else (Q_H : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ := by
      intro iStar
      rw [PMF.uniformOfFintype_apply, Fintype.card_fin]
      by_cases hij : iStar = j
      · subst hij
        simp only [hidx_eq, hext1, j, beq_self_eq_true, Bool.not_false, Bool.and_self,
          ↓reduceIte, hinner_eq]
      · have hne_val : idx ≠ iStar.val := fun h => hij (Fin.ext h.symm)
        have hbeq : (some idx == some iStar.val) = false := beq_false_of_ne (by simpa using hne_val)
        simp only [hidx_eq, hext1, hij, hbeq, Bool.not_false, Bool.false_and,
          Bool.false_eq_true, ↓reduceIte, PMF.uniformOfFintype_apply, Fintype.card_bool,
          Nat.cast_ofNat]
    simp_rw [hterm]
    rw [Finset.sum_ite, Finset.filter_eq', Finset.filter_ne']
    simp only [Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_singleton, Nat.cast_one,
      one_mul, Finset.card_erase_of_mem, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_assoc]
  -- Integrate `hpointwise` over `stage1`.
  have henn : ((game3Idx P Q_H hQH Adv).bind coinOnNone) true =
      (Q_H : ℝ≥0∞)⁻¹ * (game3 P Adv) true +
        ((Q_H - 1 : ℕ) : ℝ≥0∞) * (Q_H : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ := by
    rw [hidx_eq, hgame3_eq, PMF.bind_apply, PMF.bind_apply]
    have hcongr : (∑' x, stage1 x *
        ((PMF.uniformOfFintype (Fin Q_H)).bind fun iStar =>
          let (A, β, cd, s1) := x
          if ((s1.table cd.idStar).hashIdx == some iStar.val) &&
              !(s1.table cd.idStar).isExtracted then
            (realChallengeView P A (s1.table cd.idStar).hashVal cd β).bind fun ⟨c1, c0⟩ =>
              ((interpret (eagerROMOracle P A) (Adv.guess cd.st c1 c0)).run s1).bind fun ⟨β', s2⟩ =>
                coinOnNone (if !(s2.table cd.idStar).isExtracted then
                  some (decide (β' = β)) else none)
          else PMF.uniformOfFintype Bool) true) =
        ∑' x, (stage1 x * ((Q_H : ℝ≥0∞)⁻¹ * phase2 x true) +
          stage1 x * (((Q_H - 1 : ℕ) : ℝ≥0∞) * (Q_H : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹)) := by
      refine tsum_congr fun x => ?_
      by_cases hx : x ∈ stage1.support
      · rw [hpointwise x hx, mul_add]
      · rw [PMF.mem_support_iff, not_not] at hx
        simp [hx]
    rw [hcongr, tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    congr 1
    calc (∑' x, stage1 x * ((Q_H : ℝ≥0∞)⁻¹ * phase2 x true))
        = ∑' x, (Q_H : ℝ≥0∞)⁻¹ * (stage1 x * phase2 x true) :=
            tsum_congr fun x => by ring
      _ = (Q_H : ℝ≥0∞)⁻¹ * ∑' x, stage1 x * phase2 x true := ENNReal.tsum_mul_left
  -- Convert the `ENNReal` identity to `ℝ` and rearrange.
  rw [PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_apply_singleton, henn]
  have hQ_ne0 : (Q_H : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hQH.ne'
  have hQ_neTop : (Q_H : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top Q_H
  have hQinv_neTop : (Q_H : ℝ≥0∞)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hQ_ne0
  have hg3_neTop : (game3 P Adv) true ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ _)
  have hterm1_neTop : (Q_H : ℝ≥0∞)⁻¹ * (game3 P Adv) true ≠ ⊤ :=
    ENNReal.mul_ne_top hQinv_neTop hg3_neTop
  have h2inv_neTop : (2 : ℝ≥0∞)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr (by norm_num)
  have hterm2_neTop : ((Q_H - 1 : ℕ) : ℝ≥0∞) * (Q_H : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hQinv_neTop) h2inv_neTop
  rw [ENNReal.toReal_add hterm1_neTop hterm2_neTop,
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
    ENNReal.toReal_ofNat]
  have hQH_posR : (0 : ℝ) < (Q_H : ℝ) := by exact_mod_cast hQH
  have hsub : ((Q_H - 1 : ℕ) : ℝ) = (Q_H : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ Q_H), Nat.cast_one]
  rw [hsub]
  field_simp [hQH_posR.ne']
  ring

/-! ### Theorem 2 (`\label{theorem2222}`, Eq. `\ref{finalEquation}`) -/

/-- Helper: extract the `ℝ` singleton-probability bound `|p(true) - q(true)| ≤ ε` from
`CloseTo p q (ENNReal.ofReal ε)`. -/
private theorem abs_toOuterMeasure_sub_le_of_closeTo {p q : PMF Bool} {ε : ℝ}
    (hε : 0 ≤ ε) (h : CloseTo p q (ENNReal.ofReal ε)) :
    |(p.toOuterMeasure {true}).toReal - (q.toOuterMeasure {true}).toReal| ≤ ε := by
  have hp_ne : p.toOuterMeasure {true} ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (pmf_toOuterMeasure_le_one _ _)
  have hq_ne : q.toOuterMeasure {true} ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (pmf_toOuterMeasure_le_one _ _)
  have h1 : (p.toOuterMeasure {true}).toReal ≤ (q.toOuterMeasure {true}).toReal + ε := by
    have hle := h {true}
    have hto := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hq_ne, ENNReal.ofReal_ne_top⟩) hle
    rwa [ENNReal.toReal_add hq_ne ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hε] at hto
  have h2 : (q.toOuterMeasure {true}).toReal ≤ (p.toOuterMeasure {true}).toReal + ε := by
    have hle := h.symm {true}
    have hto := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hp_ne, ENNReal.ofReal_ne_top⟩) hle
    rwa [ENNReal.toReal_add hp_ne ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hε] at hto
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **Theorem 2 (`Section 3.4`, Eq. `\ref{finalEquation}`,
`main.tex:362–368`)**:
for any valid adaptive classical adversary `Adv` making at most `Q_H > 0` random-oracle `H` queries
and `Q_ID` `Extract` queries against the LWE-based QIBE scheme, its distinguishing advantage is
bounded in terms of the explicit `(m + n)`-sample prime-modulus LWE distinguisher
`qibeLWEDistinguisher` by:
`Adv_A^QIBE ≤ Q_H * Adv_B^LWE + (n * Q_H + n * Q_ID + 1) * (8 * 2^(-n / 12))`. -/
theorem theorem2_security (P : GPVParams)
    (hσ_smooth : 8 * Real.sqrt ((P.n * gadgetWidth P.q : ℕ) : ℝ) *
      Real.sqrt ((P.n : ℝ) + Real.logb 2 P.m) ≤ P.σ)
    {State : Type} {Q_H Q_ID : ℕ} (hQH : 0 < Q_H) (Adv : QIBEAdversary P State)
    (hval : Adv.IsValid Q_H Q_ID) :
    qibeAdvantage P Adv ≤
      (Q_H : ℝ) * primeLWEAdvantage P (qibeLWEDistinguisher P Q_H hQH Adv) +
        ((P.n * Q_H + P.n * Q_ID + 1 : ℕ) : ℝ) * (8 * (2 : ℝ) ^ (-(P.n : ℝ) / 12)) := by
  have h01 := abs_toOuterMeasure_sub_le_of_closeTo (by positivity)
    (game0_closeTo_game1 P hσ_smooth Adv hval)
  have h12 := abs_toOuterMeasure_sub_le_of_closeTo (by positivity)
    (game1_closeTo_game2 P hσ_smooth Adv hval)
  have h23 := abs_toOuterMeasure_sub_le_of_closeTo (by positivity) (game2_closeTo_game3 P Adv)
  have h34_coin := abs_toOuterMeasure_sub_le_of_closeTo (by positivity)
    ((game3Idx_closeTo_game4 P hσ_smooth Q_H hQH Adv).bind_left coinOnNone)
  have h45 := game4_game5_diff_eq_lweAdv P Q_H hQH Adv
  have h5 := game5_coin_prob_eq_half P Q_H hQH Adv
  have h3idx := game3Idx_coin_prob P hQH Adv hval
  -- Bound `|Pr[Game_3 = true] - 1 / 2|` via `Q_H * (h34_coin + h45)`.
  have hQH_posR : (0 : ℝ) < (Q_H : ℝ) := by exact_mod_cast hQH
  have hg3_bias : |((game3 P Adv).toOuterMeasure {true}).toReal - 1 / 2| ≤
      (Q_H : ℝ) * primeLWEAdvantage P (qibeLWEDistinguisher P Q_H hQH Adv) +
        (Q_H : ℝ) * (((P.n + 1 : ℕ) : ℝ) * (2 * (2 : ℝ) ^ (-(P.n : ℝ) / 12))) := by
    have htri : |(((game3Idx P Q_H hQH Adv).bind coinOnNone).toOuterMeasure {true}).toReal -
          1 / 2| ≤
        (((P.n + 1 : ℕ) : ℝ) * (2 * (2 : ℝ) ^ (-(P.n : ℝ) / 12))) +
          primeLWEAdvantage P (qibeLWEDistinguisher P Q_H hQH Adv) := by
      rw [← h5, ← h45]
      have hsplit : (((game3Idx P Q_H hQH Adv).bind coinOnNone).toOuterMeasure {true}).toReal -
            (((game5 P Q_H hQH Adv).bind coinOnNone).toOuterMeasure {true}).toReal =
          ((((game3Idx P Q_H hQH Adv).bind coinOnNone).toOuterMeasure {true}).toReal -
            (((game4 P Q_H hQH Adv).bind coinOnNone).toOuterMeasure {true}).toReal) +
          ((((game4 P Q_H hQH Adv).bind coinOnNone).toOuterMeasure {true}).toReal -
            (((game5 P Q_H hQH Adv).bind coinOnNone).toOuterMeasure {true}).toReal) := by ring
      rw [hsplit]
      exact (abs_add_le _ _).trans (add_le_add h34_coin le_rfl)
    rw [h3idx, abs_mul, abs_of_pos (one_div_pos.mpr hQH_posR)] at htri
    have hmul := mul_le_mul_of_nonneg_left htri hQH_posR.le
    rw [← mul_assoc, mul_one_div_cancel hQH_posR.ne', one_mul] at hmul
    linarith
  -- Bound `|Pr[Game_0 = true] - 1 / 2|` by triangle inequality across `Game_0 → Game_1 → Game_2 →
  -- Game_3`.
  have hg0_tri : qibeAdvantage P Adv ≤
      |((game0 P Adv).toOuterMeasure {true}).toReal -
        ((game1 P Adv).toOuterMeasure {true}).toReal| +
      |((game1 P Adv).toOuterMeasure {true}).toReal -
        ((game2 P Adv).toOuterMeasure {true}).toReal| +
      |((game2 P Adv).toOuterMeasure {true}).toReal -
        ((game3 P Adv).toOuterMeasure {true}).toReal| +
      |((game3 P Adv).toOuterMeasure {true}).toReal - 1 / 2| := by
    rw [qibeAdvantage_eq]
    have hdecomp : ((game0 P Adv).toOuterMeasure {true}).toReal - 1 / 2 =
        (((game0 P Adv).toOuterMeasure {true}).toReal -
          ((game1 P Adv).toOuterMeasure {true}).toReal) +
        (((game1 P Adv).toOuterMeasure {true}).toReal -
          ((game2 P Adv).toOuterMeasure {true}).toReal) +
        (((game2 P Adv).toOuterMeasure {true}).toReal -
          ((game3 P Adv).toOuterMeasure {true}).toReal) +
        (((game3 P Adv).toOuterMeasure {true}).toReal - 1 / 2) := by ring
    rw [hdecomp]
    calc |(((game0 P Adv).toOuterMeasure {true}).toReal -
              ((game1 P Adv).toOuterMeasure {true}).toReal) +
            (((game1 P Adv).toOuterMeasure {true}).toReal -
              ((game2 P Adv).toOuterMeasure {true}).toReal) +
            (((game2 P Adv).toOuterMeasure {true}).toReal -
              ((game3 P Adv).toOuterMeasure {true}).toReal) +
            (((game3 P Adv).toOuterMeasure {true}).toReal - 1 / 2)|
        ≤ |(((game0 P Adv).toOuterMeasure {true}).toReal -
              ((game1 P Adv).toOuterMeasure {true}).toReal) +
            (((game1 P Adv).toOuterMeasure {true}).toReal -
              ((game2 P Adv).toOuterMeasure {true}).toReal) +
            (((game2 P Adv).toOuterMeasure {true}).toReal -
              ((game3 P Adv).toOuterMeasure {true}).toReal)| +
          |((game3 P Adv).toOuterMeasure {true}).toReal - 1 / 2| := abs_add_le _ _
      _ ≤ |(((game0 P Adv).toOuterMeasure {true}).toReal -
              ((game1 P Adv).toOuterMeasure {true}).toReal) +
            (((game1 P Adv).toOuterMeasure {true}).toReal -
              ((game2 P Adv).toOuterMeasure {true}).toReal)| +
          |((game2 P Adv).toOuterMeasure {true}).toReal -
            ((game3 P Adv).toOuterMeasure {true}).toReal| +
          |((game3 P Adv).toOuterMeasure {true}).toReal - 1 / 2| := by
            gcongr; exact abs_add_le _ _
      _ ≤ _ := by gcongr; exact abs_add_le _ _
  -- Collect statistical error terms using `2^(-n) ≤ 2^(-n / 12)` and `1 ≤ P.n`.
  have h2pow_le : (2 : ℝ) ^ (-(P.n : ℝ)) ≤ (2 : ℝ) ^ (-(P.n : ℝ) / 12) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
    have hn_nn : (0 : ℝ) ≤ (P.n : ℝ) := Nat.cast_nonneg P.n
    linarith
  have h2pow_pos : (0 : ℝ) ≤ (2 : ℝ) ^ (-(P.n : ℝ) / 12) := by positivity
  have hn_ge1 : (1 : ℝ) ≤ (P.n : ℝ) := by exact_mod_cast P.hn
  have hstat :
      (2 : ℝ) ^ (-(P.n : ℝ)) +
        (((P.n * Q_H + 1 : ℕ) : ℝ) * (2 * (2 : ℝ) ^ (-(P.n : ℝ) / 12))) +
        (((P.n * Q_ID : ℕ) : ℝ) * (8 * (2 : ℝ) ^ (-(P.n : ℝ))) + (2 : ℝ) ^ (-(P.n : ℝ))) +
        (Q_H : ℝ) * (((P.n + 1 : ℕ) : ℝ) * (2 * (2 : ℝ) ^ (-(P.n : ℝ) / 12))) ≤
      ((P.n * Q_H + P.n * Q_ID + 1 : ℕ) : ℝ) * (8 * (2 : ℝ) ^ (-(P.n : ℝ) / 12)) := by
    have hstep1 :
        (2 : ℝ) ^ (-(P.n : ℝ)) +
          (((P.n * Q_H + 1 : ℕ) : ℝ) * (2 * (2 : ℝ) ^ (-(P.n : ℝ) / 12))) +
          (((P.n * Q_ID : ℕ) : ℝ) * (8 * (2 : ℝ) ^ (-(P.n : ℝ))) + (2 : ℝ) ^ (-(P.n : ℝ))) +
          (Q_H : ℝ) * (((P.n + 1 : ℕ) : ℝ) * (2 * (2 : ℝ) ^ (-(P.n : ℝ) / 12))) ≤
        (2 : ℝ) ^ (-(P.n : ℝ) / 12) +
          (((P.n * Q_H + 1 : ℕ) : ℝ) * (2 * (2 : ℝ) ^ (-(P.n : ℝ) / 12))) +
          (((P.n * Q_ID : ℕ) : ℝ) * (8 * (2 : ℝ) ^ (-(P.n : ℝ) / 12)) +
            (2 : ℝ) ^ (-(P.n : ℝ) / 12)) +
          (Q_H : ℝ) * (((P.n + 1 : ℕ) : ℝ) * (2 * (2 : ℝ) ^ (-(P.n : ℝ) / 12))) := by
      gcongr
    refine hstep1.trans ?_
    have hcoeff :
        (1 + ((P.n * Q_H + 1 : ℕ) : ℝ) * 2 + ((P.n * Q_ID : ℕ) : ℝ) * 8 + 1 +
          (Q_H : ℝ) * ((P.n + 1 : ℕ) : ℝ) * 2) ≤
        ((P.n * Q_H + P.n * Q_ID + 1 : ℕ) : ℝ) * 8 := by
      push_cast
      have hQH_nn : (0 : ℝ) ≤ (Q_H : ℝ) := Nat.cast_nonneg Q_H
      nlinarith [hn_ge1, hQH_nn]
    have hfac := mul_le_mul_of_nonneg_right hcoeff h2pow_pos
    linarith
  linarith

/-! ### Asymptotic Full Security under `Cslib.Crypto.PrimeLWE.DecisionLWE` -/

/-- **Asymptotic full adaptive ROM security of QIBE (`Section 3.4`, `main.tex:362–368`)**:
for any parameter family `P : ℕ → GPVParams` with linear LWE dimension `l ≤ (P l).n`,
polynomially bounded `(n, Q_H, Q_ID)`, smoothness `hσ_smooth`, and any family of valid adversaries
`Adv l` whose explicit LWE distinguisher `qibeLWEDistinguisher` is realized by a uniform strict
PPT test (`Cslib.Crypto.IsPPTTest`), assuming `Cslib.Crypto.PrimeLWE.DecisionLWE`, the QIBE
distinguishing advantage `qibeAdvantage (P l) (Adv l)` is `Cslib.Crypto.Negligible` in `l`. -/
theorem theorem2_asymptotic_full_security
    (P : ℕ → GPVParams)
    (hn_lin : ∀ l : ℕ, l ≤ (P l).n)
    (hn_poly : Cslib.PolynomiallyBounded fun l => (P l).n)
    (hσ_smooth : ∀ l : ℕ, 8 * Real.sqrt (((P l).n * gadgetWidth (P l).q : ℕ) : ℝ) *
      Real.sqrt (((P l).n : ℝ) + Real.logb 2 (P l).m) ≤ (P l).σ)
    (hLWE : let _ : ∀ l, Fact (Nat.Prime (P l).q) := fun l => (P l).qPrime
      ComputationallyIndistinguishable
        (Cslib.Crypto.PrimeLWE.realEnsemble
          (fun l => (P l).n) (fun l => (P l).m + (P l).n) (fun l => (P l).q)
          (fun l => noiseModQ (P l)))
        (Cslib.Crypto.PrimeLWE.uniformEnsemble
          (fun l => (P l).n) (fun l => (P l).m + (P l).n) (fun l => (P l).q)))
    {State : ℕ → Type} (Q_H Q_ID : ℕ → ℕ)
    (hQH_pos : ∀ l : ℕ, 0 < Q_H l)
    (hQH_poly : Cslib.PolynomiallyBounded Q_H)
    (hQID_poly : Cslib.PolynomiallyBounded Q_ID)
    (Adv : (l : ℕ) → QIBEAdversary (P l) (State l))
    (hval : ∀ l : ℕ, (Adv l).IsValid (Q_H l) (Q_ID l))
    (hPPT : ∃ test : ℕ → List Bool → PMF Bool, IsPPTTest test ∧
      ∀ l (M : Matrix (Fin ((P l).m + (P l).n)) (Fin ((P l).n + 1)) (ZMod (P l).q)),
        test l (Cslib.Crypto.PrimeLWE.encMatrix _ _ _ M) =
          qibeLWEDistinguisher (P l) (Q_H l) (hQH_pos l) (Adv l) M) :
    Negligible (fun l => ⟨qibeAdvantage (P l) (Adv l), by rw [qibeAdvantage_eq]; positivity⟩) := by
  have _ : ∀ l, Fact (Nat.Prime (P l).q) := fun l => (P l).qPrime
  obtain ⟨test, htest_ppt, htest_eq⟩ := hPPT
  -- Step 1: `primeLWEAdvantage` is `Negligible` from `DecisionLWE` + `IsPPTTest`.
  have hneg_lwe_raw := (computationallyIndistinguishable_iff_tests.mp hLWE) test htest_ppt
  let advLWE : ℕ → ℝ≥0 := fun l =>
    ⟨primeLWEAdvantage (P l) (qibeLWEDistinguisher (P l) (Q_H l) (hQH_pos l) (Adv l)),
      by rw [primeLWEAdvantage_eq]; positivity⟩
  have hneg_lwe : Negligible advLWE := by
    refine negligible_of_le hneg_lwe_raw fun l => NNReal.coe_le_coe.mp ?_
    change primeLWEAdvantage (P l) (qibeLWEDistinguisher (P l) (Q_H l) (hQH_pos l) (Adv l)) ≤
      (Game.advantage _ _ : ℝ)
    rw [Game.coe_advantage, primeLWEAdvantage_eq]
    have hreal : (PrimeLWE.realEnsemble (fun l => (P l).n) (fun l => (P l).m + (P l).n)
          (fun l => (P l).q) (fun l => noiseModQ (P l)) l).bind (test l) =
        (Cslib.Crypto.LWE.publicMatrixLaw (P l).n ((P l).m + (P l).n) (noiseModQ (P l))).bind
          (qibeLWEDistinguisher (P l) (Q_H l) (hQH_pos l) (Adv l)) := by
      dsimp only [PrimeLWE.realEnsemble]
      rw [PMF.bind_map]
      congr 1; funext M
      exact htest_eq l M
    have hunif : (PrimeLWE.uniformEnsemble (fun l => (P l).n) (fun l => (P l).m + (P l).n)
          (fun l => (P l).q) l).bind (test l) =
        (PMF.uniformOfFintype (Matrix (Fin ((P l).m + (P l).n))
          (Fin ((P l).n + 1)) (ZMod (P l).q))).bind
          (qibeLWEDistinguisher (P l) (Q_H l) (hQH_pos l) (Adv l)) := by
      dsimp only [PrimeLWE.uniformEnsemble]
      rw [PMF.bind_map]
      congr 1; funext M
      exact htest_eq l M
    dsimp only
    rw [hreal, hunif, Game.coe_succProbability, Game.coe_succProbability,
      PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_apply_singleton]
  -- Step 2: `Q_H * primeLWEAdvantage` is `Negligible`.
  have hneg_term1 := hneg_lwe.polynomiallyBounded_mul hQH_poly
  -- Step 3: `(n * Q_H + n * Q_ID + 1) * (8 * 2^(-n / 12))` is `Negligible`.
  let r : ℝ≥0 := ⟨(2 : ℝ) ^ (-(1 : ℝ) / 12), by positivity⟩
  have hr_lt : r < 1 := by
    rw [← NNReal.coe_lt_coe]
    change (2 : ℝ) ^ (-(1 : ℝ) / 12) < (1 : ℝ)
    calc (2 : ℝ) ^ (-(1 : ℝ) / 12) < (2 : ℝ) ^ (0 : ℝ) :=
          Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
      _ = 1 := Real.rpow_zero 2
  have hneg_geom : Negligible (fun l => r ^ l) := negligible_geometric hr_lt
  have hpoly_coeff : Cslib.PolynomiallyBounded
      (fun l => 8 * ((P l).n * Q_H l + (P l).n * Q_ID l + 1)) := by
    rw [Cslib.polynomiallyBounded_iff_le] at hn_poly hQH_poly hQID_poly ⊢
    obtain ⟨c1, d1, h1⟩ := hn_poly
    obtain ⟨c2, d2, h2⟩ := hQH_poly
    obtain ⟨c3, d3, h3⟩ := hQID_poly
    refine ⟨8 * (c1 * c2 + c1 * c3 + 1), d1 + d2 + d3, fun l => ?_⟩
    have hge1 : 1 ≤ l + 1 := Nat.succ_pos l
    have hp1 : (l + 1) ^ d1 * (l + 1) ^ d2 ≤ (l + 1) ^ (d1 + d2 + d3) := by
      rw [← pow_add]; exact Nat.pow_le_pow_right hge1 (by omega)
    have hp2 : (l + 1) ^ d1 * (l + 1) ^ d3 ≤ (l + 1) ^ (d1 + d2 + d3) := by
      rw [← pow_add]; exact Nat.pow_le_pow_right hge1 (by omega)
    have hp3 : 1 ≤ (l + 1) ^ (d1 + d2 + d3) := Nat.one_le_pow _ _ hge1
    have hmul1 : (P l).n * Q_H l ≤ c1 * c2 * (l + 1) ^ (d1 + d2 + d3) := by
      calc (P l).n * Q_H l
          ≤ (c1 * (l + 1) ^ d1) * (c2 * (l + 1) ^ d2) := Nat.mul_le_mul (h1 l) (h2 l)
        _ = c1 * c2 * ((l + 1) ^ d1 * (l + 1) ^ d2) := by ring
        _ ≤ c1 * c2 * (l + 1) ^ (d1 + d2 + d3) := Nat.mul_le_mul_left _ hp1
    have hmul2 : (P l).n * Q_ID l ≤ c1 * c3 * (l + 1) ^ (d1 + d2 + d3) := by
      calc (P l).n * Q_ID l
          ≤ (c1 * (l + 1) ^ d1) * (c3 * (l + 1) ^ d3) := Nat.mul_le_mul (h1 l) (h3 l)
        _ = c1 * c3 * ((l + 1) ^ d1 * (l + 1) ^ d3) := by ring
        _ ≤ c1 * c3 * (l + 1) ^ (d1 + d2 + d3) := Nat.mul_le_mul_left _ hp2
    have hsum : (P l).n * Q_H l + (P l).n * Q_ID l + 1 ≤
        (c1 * c2 + c1 * c3 + 1) * (l + 1) ^ (d1 + d2 + d3) := by
      nlinarith
    nlinarith
  have hneg_term2 := hneg_geom.polynomiallyBounded_mul hpoly_coeff
  -- Step 4: Combine via `theorem2_security`.
  refine negligible_of_le (hneg_term1.add hneg_term2) fun l => NNReal.coe_le_coe.mp ?_
  have hrhs_coe :
      ((((fun n => (Q_H n : ℝ≥0) * advLWE n) +
        fun n => ((8 * ((P n).n * Q_H n + (P n).n * Q_ID n + 1) : ℕ) : ℝ≥0) * r ^ n) l : ℝ≥0) :
        ℝ) =
      (Q_H l : ℝ) *
        primeLWEAdvantage (P l) (qibeLWEDistinguisher (P l) (Q_H l) (hQH_pos l) (Adv l)) +
        ((8 * ((P l).n * Q_H l + (P l).n * Q_ID l + 1) : ℕ) : ℝ) * (r : ℝ) ^ l := by
    simp only [Pi.add_apply, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_pow]
    rfl
  rw [hrhs_coe]
  change qibeAdvantage (P l) (Adv l) ≤ _
  have hrpow : (2 : ℝ) ^ (-((P l).n : ℝ) / 12) ≤ (r : ℝ) ^ l := by
    change (2 : ℝ) ^ (-((P l).n : ℝ) / 12) ≤ ((2 : ℝ) ^ (-(1 : ℝ) / 12)) ^ l
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
    have hlin : (l : ℝ) ≤ ((P l).n : ℝ) := by exact_mod_cast hn_lin l
    linarith
  have h2 := theorem2_security (P l) (hσ_smooth l) (hQH_pos l) (Adv l) (hval l)
  have hcoeff_nn : (0 : ℝ) ≤ (((P l).n * Q_H l + (P l).n * Q_ID l + 1 : ℕ) : ℝ) * 8 := by
    positivity
  have hstat_le :
      (((P l).n * Q_H l + (P l).n * Q_ID l + 1 : ℕ) : ℝ) *
        (8 * (2 : ℝ) ^ (-((P l).n : ℝ) / 12)) ≤
      ((8 * ((P l).n * Q_H l + (P l).n * Q_ID l + 1) : ℕ) : ℝ) * (r : ℝ) ^ l := by
    have hmul := mul_le_mul_of_nonneg_left hrpow hcoeff_nn
    push_cast at hmul ⊢
    linarith
  linarith

/-! ### Unconditional Joint Non-Vacuity Witnesses (`Theorems 1, QIBE, and 2`) -/

/-- Explicit unconditional `GPVParams` family constructed via Bertrand's postulate with
`n = l + 4`, prime `q ∈ (10^9 n^6, 2 · 10^9 n^6]`, `m = 6 n ⌈log₂ q⌉`, and
`σ = 8 √(n ⌈log₂ q⌉) · √(n + log₂ m)`. Simultaneously satisfies every parameter hypothesis of
`TrapGen`, `SampleD`, `SyndromeRegularity`, `theorem1_correctness`, `qibe_correctness`, and
`theorem2_security` for EVERY `l : ℕ`. -/
noncomputable def gpvSecurityParamFamily (l : ℕ) : GPVParams :=
  let n : ℕ := l + 4
  let Q0 : ℕ := 1000000000 * n ^ 6
  let hBer := Nat.exists_prime_lt_and_le_two_mul Q0 (by positivity)
  let q : ℕ := hBer.choose
  let hq_prime : Nat.Prime q := hBer.choose_spec.1
  let hq_gt : Q0 < q := hBer.choose_spec.2.1
  let k : ℕ := gadgetWidth q
  let m : ℕ := 6 * n * k
  { n := n
    m := m
    q := q
    σ := 8 * Real.sqrt ((n * k : ℕ) : ℝ) * Real.sqrt ((n : ℝ) + Real.logb 2 m)
    hn := by dsimp [n]; omega
    hq := by
      have hn4 : 4 ≤ n := by dsimp [n]; omega
      have hQ0 : 5 ≤ Q0 := by
        dsimp [Q0]
        have : 1 ≤ n ^ 6 := Nat.one_le_pow 6 n (by omega)
        omega
      omega
    qPrime := ⟨hq_prime⟩
    hm := le_rfl
    hσ := by
      have hk1 : 1 ≤ k := gadgetWidth_pos (q := q) (by
        have : 1 ≤ n ^ 6 := Nat.one_le_pow 6 n (by dsimp [n]; omega)
        dsimp [Q0] at hq_gt; omega)
      have hm2 : (2 : ℝ) ≤ (m : ℝ) := by
        have hmnat : 2 ≤ m := by dsimp [m, n]; nlinarith
        exact_mod_cast hmnat
      have hlog_ge : (1 : ℝ) ≤ Real.logb 2 (m : ℝ) := by
        rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith), Real.rpow_one]
        exact hm2
      have hsq : (1 : ℝ) ≤ Real.sqrt ((n : ℝ) + Real.logb 2 (m : ℝ)) := by
        have h1 : (1 : ℝ) ≤ (n : ℝ) + Real.logb 2 (m : ℝ) := by
          have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
          linarith
        calc (1 : ℝ) = Real.sqrt 1 := by norm_num
          _ ≤ Real.sqrt ((n : ℝ) + Real.logb 2 (m : ℝ)) := Real.sqrt_le_sqrt h1
      have hnn : 0 ≤ 8 * Real.sqrt ((n * k : ℕ) : ℝ) := by positivity
      calc 8 * Real.sqrt ((n * k : ℕ) : ℝ)
          = 8 * Real.sqrt ((n * k : ℕ) : ℝ) * 1 := (mul_one _).symm
        _ ≤ 8 * Real.sqrt ((n * k : ℕ) : ℝ) * Real.sqrt ((n : ℝ) + Real.logb 2 (m : ℝ)) :=
            mul_le_mul_of_nonneg_left hsq hnn }

/-- **Unconditional joint parameter existence**: `gpvSecurityParamFamily` satisfies linear
dimension `l ≤ n`, polynomial bounds on `(n, m, q)`, exact smoothness `hσ_smooth` for Theorem 2,
and the Theorem 1 / QIBE decryption margin `√l * σ + l * σ² * m < ⌊q / 4⌋` for EVERY `l : ℕ`. -/
theorem exists_gpvSecurityParamFamily :
    (∀ l : ℕ, l ≤ (gpvSecurityParamFamily l).n) ∧
    (Cslib.PolynomiallyBounded fun l => (gpvSecurityParamFamily l).n) ∧
    (Cslib.PolynomiallyBounded fun l => (gpvSecurityParamFamily l).m) ∧
    (Cslib.PolynomiallyBounded fun l => (gpvSecurityParamFamily l).q) ∧
    (∀ l : ℕ, 8 * Real.sqrt (((gpvSecurityParamFamily l).n *
        gadgetWidth (gpvSecurityParamFamily l).q : ℕ) : ℝ) *
      Real.sqrt (((gpvSecurityParamFamily l).n : ℝ) +
        Real.logb 2 (gpvSecurityParamFamily l).m) ≤ (gpvSecurityParamFamily l).σ) ∧
    (∀ l : ℕ,
      Real.sqrt l * (gpvSecurityParamFamily l).σ +
        (l : ℝ) * (gpvSecurityParamFamily l).σ ^ 2 * ((gpvSecurityParamFamily l).m : ℝ) <
      (((gpvSecurityParamFamily l).q / 4 : ℕ) : ℝ)) := by
  have hk_bound : ∀ l : ℕ, gadgetWidth (gpvSecurityParamFamily l).q ≤ 28 * (l + 4) := by
    intro l
    let n := l + 4
    let Q0 := 1000000000 * n ^ 6
    have hq_le : (gpvSecurityParamFamily l).q ≤ 2 * Q0 :=
      (Nat.exists_prime_lt_and_le_two_mul Q0 (by positivity)).choose_spec.2.2
    have hpow : 2 * Q0 ≤ 2 ^ (31 + 6 * n) := by
      have hn2 : n ≤ 2 ^ n := (Nat.lt_two_pow_self (n := n)).le
      have hn6 : n ^ 6 ≤ 2 ^ (6 * n) := by
        calc n ^ 6 ≤ (2 ^ n) ^ 6 := Nat.pow_le_pow_left hn2 6
          _ = 2 ^ (6 * n) := by rw [← pow_mul, mul_comm]
      have h2Q : 2 * 1000000000 ≤ 2 ^ 31 := by norm_num
      calc 2 * Q0 = (2 * 1000000000) * n ^ 6 := by dsimp [Q0]; ring
        _ ≤ 2 ^ 31 * 2 ^ (6 * n) := Nat.mul_le_mul h2Q hn6
        _ = 2 ^ (31 + 6 * n) := (pow_add 2 31 (6 * n)).symm
    have hq_le_pow : ((gpvSecurityParamFamily l).q : ℝ) ≤ (2 : ℝ) ^ ((31 + 6 * n : ℕ) : ℝ) := by
      rw [Real.rpow_natCast]
      exact_mod_cast hq_le.trans hpow
    have hq_posR : (0 : ℝ) < ((gpvSecurityParamFamily l).q : ℝ) := by
      exact_mod_cast (gpvSecurityParamFamily l).hq_pos
    have hlog_le : Real.logb 2 ((gpvSecurityParamFamily l).q : ℝ) ≤ ((31 + 6 * n : ℕ) : ℝ) :=
      (Real.logb_le_iff_le_rpow (by norm_num) hq_posR).mpr hq_le_pow
    have h2log := gadgetWidth_le_two_logb (q := (gpvSecurityParamFamily l).q)
      (by have := (gpvSecurityParamFamily l).hq; omega)
    have hreal : (gadgetWidth (gpvSecurityParamFamily l).q : ℝ) ≤ (28 * (l + 4) : ℕ) := by
      have hn_ge : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 4 ≤ n by omega)
      have h31 : ((31 + 6 * n : ℕ) : ℝ) = 31 + 6 * (n : ℝ) := by push_cast; ring
      have h28 : ((28 * (l + 4) : ℕ) : ℝ) = 28 * (n : ℝ) := by
        change ((28 * n : ℕ) : ℝ) = _; push_cast; ring
      linarith
    exact_mod_cast hreal
  have hq_gt : ∀ l : ℕ, 1000000000 * (l + 4) ^ 6 < (gpvSecurityParamFamily l).q := fun l =>
    (Nat.exists_prime_lt_and_le_two_mul (1000000000 * (l + 4) ^ 6) (by positivity)).choose_spec.2.1
  have hq_le : ∀ l : ℕ, (gpvSecurityParamFamily l).q ≤ 2 * (1000000000 * (l + 4) ^ 6) := fun l =>
    (Nat.exists_prime_lt_and_le_two_mul (1000000000 * (l + 4) ^ 6) (by positivity)).choose_spec.2.2
  refine ⟨fun l => by dsimp [gpvSecurityParamFamily]; omega, ?_, ?_, ?_,
    fun l => le_rfl, fun l => ?_⟩
  · rw [Cslib.polynomiallyBounded_iff_le]
    refine ⟨4, 1, fun l => ?_⟩
    change l + 4 ≤ 4 * (l + 1) ^ 1
    simp only [pow_one]; omega
  · rw [Cslib.polynomiallyBounded_iff_le]
    refine ⟨6 * 28 * 16, 2, fun l => ?_⟩
    have hk := hk_bound l
    have h4 : l + 4 ≤ 4 * (l + 1) := by omega
    change 6 * (l + 4) * gadgetWidth (gpvSecurityParamFamily l).q ≤ 6 * 28 * 16 * (l + 1) ^ 2
    calc 6 * (l + 4) * gadgetWidth (gpvSecurityParamFamily l).q
        ≤ 6 * (l + 4) * (28 * (l + 4)) := Nat.mul_le_mul_left _ hk
      _ = 6 * 28 * (l + 4) ^ 2 := by ring
      _ ≤ 6 * 28 * (4 * (l + 1)) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h4 2)
      _ = 6 * 28 * 16 * (l + 1) ^ 2 := by ring
  · rw [Cslib.polynomiallyBounded_iff_le]
    refine ⟨2000000000 * 4 ^ 6, 6, fun l => ?_⟩
    have h4 : l + 4 ≤ 4 * (l + 1) := by omega
    calc (gpvSecurityParamFamily l).q
        ≤ 2 * (1000000000 * (l + 4) ^ 6) := hq_le l
      _ ≤ 2 * (1000000000 * (4 * (l + 1)) ^ 6) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h4 6))
      _ = 2000000000 * 4 ^ 6 * (l + 1) ^ 6 := by ring
  · -- Verify `√l * σ + l * σ² * m < ⌊q / 4⌋` for every `l : ℕ`.
    let n : ℕ := l + 4
    let k : ℕ := gadgetWidth (gpvSecurityParamFamily l).q
    have hk : (k : ℝ) ≤ 28 * (n : ℝ) := by exact_mod_cast hk_bound l
    have hn_ge : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 4 ≤ n by omega)
    have hl_le_n : (l : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show l ≤ n by omega)
    have hm_nat : (gpvSecurityParamFamily l).m ≤ 168 * n ^ 2 := by
      have hk' := hk_bound l
      change 6 * n * gadgetWidth (gpvSecurityParamFamily l).q ≤ 168 * n ^ 2
      calc 6 * n * gadgetWidth (gpvSecurityParamFamily l).q
          ≤ 6 * n * (28 * n) := Nat.mul_le_mul_left _ hk'
        _ = 168 * n ^ 2 := by ring
    have hm_pow : (gpvSecurityParamFamily l).m ≤ 2 ^ (8 + 2 * n) := by
      have hn2 : n ≤ 2 ^ n := (Nat.lt_two_pow_self (n := n)).le
      have hn2sq : n ^ 2 ≤ 2 ^ (2 * n) := by
        calc n ^ 2 ≤ (2 ^ n) ^ 2 := Nat.pow_le_pow_left hn2 2
          _ = 2 ^ (2 * n) := by rw [← pow_mul, mul_comm]
      calc (gpvSecurityParamFamily l).m
          ≤ 168 * n ^ 2 := hm_nat
        _ ≤ 2 ^ 8 * 2 ^ (2 * n) := Nat.mul_le_mul (by norm_num) hn2sq
        _ = 2 ^ (8 + 2 * n) := (pow_add 2 8 (2 * n)).symm
    have hm_posR : (0 : ℝ) < ((gpvSecurityParamFamily l).m : ℝ) := by
      exact_mod_cast (gpvSecurityParamFamily l).hm_pos
    have hlogm_le : Real.logb 2 ((gpvSecurityParamFamily l).m : ℝ) ≤ 4 * (n : ℝ) := by
      have hm_le_rpow : ((gpvSecurityParamFamily l).m : ℝ) ≤
          (2 : ℝ) ^ ((8 + 2 * n : ℕ) : ℝ) := by
        rw [Real.rpow_natCast]
        exact_mod_cast hm_pow
      have hlb := (Real.logb_le_iff_le_rpow (by norm_num) hm_posR).mpr hm_le_rpow
      have h82 : ((8 + 2 * n : ℕ) : ℝ) = 8 + 2 * (n : ℝ) := by push_cast; ring
      linarith
    have hlogm_nn : 0 ≤ Real.logb 2 ((gpvSecurityParamFamily l).m : ℝ) := by
      have hm_ge1 : (1 : ℝ) ≤ ((gpvSecurityParamFamily l).m : ℝ) := by
        exact_mod_cast (gpvSecurityParamFamily l).hm_pos
      exact Real.logb_nonneg (by norm_num) hm_ge1
    have hσ_def : (gpvSecurityParamFamily l).σ =
        8 * Real.sqrt ((n * k : ℕ) : ℝ) *
          Real.sqrt ((n : ℝ) + Real.logb 2 ((gpvSecurityParamFamily l).m : ℝ)) := rfl
    have hm_def : ((gpvSecurityParamFamily l).m : ℝ) = 6 * (n : ℝ) * (k : ℝ) := by
      change ((6 * n * k : ℕ) : ℝ) = _; push_cast; ring
    have hσ2 : (gpvSecurityParamFamily l).σ ^ 2 =
        64 * (n : ℝ) * (k : ℝ) * ((n : ℝ) + Real.logb 2 ((gpvSecurityParamFamily l).m : ℝ)) := by
      rw [hσ_def, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _),
        Real.sq_sqrt (by linarith)]
      push_cast; ring
    have hσ2_le : (gpvSecurityParamFamily l).σ ^ 2 ≤ 8960 * (n : ℝ) ^ 3 := by
      rw [hσ2]
      calc 64 * (n : ℝ) * (k : ℝ) * ((n : ℝ) + Real.logb 2 ((gpvSecurityParamFamily l).m : ℝ))
          ≤ 64 * (n : ℝ) * (28 * (n : ℝ)) * (5 * (n : ℝ)) := by gcongr; linarith
        _ = 8960 * (n : ℝ) ^ 3 := by ring
    have hm_le : ((gpvSecurityParamFamily l).m : ℝ) ≤ 168 * (n : ℝ) ^ 2 := by
      exact_mod_cast hm_nat
    have hterm1 : Real.sqrt l * (gpvSecurityParamFamily l).σ ≤ 8960 * (n : ℝ) ^ 6 := by
      have hsq_l : Real.sqrt l ≤ (n : ℝ) := by
        calc Real.sqrt l ≤ Real.sqrt ((n : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
          _ = (n : ℝ) := Real.sqrt_sq (by linarith)
      have hσ_le : (gpvSecurityParamFamily l).σ ≤ 8960 * (n : ℝ) ^ 3 := by
        have h1 : (1 : ℝ) ≤ (gpvSecurityParamFamily l).σ := (gpvSecurityParamFamily l).hσ_ge_one
        nlinarith [hσ2_le]
      have hσ_nn : 0 ≤ (gpvSecurityParamFamily l).σ := (gpvSecurityParamFamily l).hσ_pos.le
      have hn2_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
      calc Real.sqrt l * (gpvSecurityParamFamily l).σ
          ≤ (n : ℝ) * (8960 * (n : ℝ) ^ 3) := by gcongr
        _ = 8960 * (n : ℝ) ^ 4 * 1 := by ring
        _ ≤ 8960 * (n : ℝ) ^ 4 * (n : ℝ) ^ 2 := by gcongr
        _ = 8960 * (n : ℝ) ^ 6 := by ring
    have hterm2 : (l : ℝ) * (gpvSecurityParamFamily l).σ ^ 2 *
        ((gpvSecurityParamFamily l).m : ℝ) ≤ 1505280 * (n : ℝ) ^ 6 := by
      calc (l : ℝ) * (gpvSecurityParamFamily l).σ ^ 2 * ((gpvSecurityParamFamily l).m : ℝ)
          ≤ (n : ℝ) * (8960 * (n : ℝ) ^ 3) * (168 * (n : ℝ) ^ 2) := by gcongr
        _ = 1505280 * (n : ℝ) ^ 6 := by ring
    have hq4_ge : (250000000 : ℝ) * (n : ℝ) ^ 6 ≤
        (((gpvSecurityParamFamily l).q / 4 : ℕ) : ℝ) := by
      have hnat : 250000000 * n ^ 6 ≤ (gpvSecurityParamFamily l).q / 4 := by
        have hgt := hq_gt l
        dsimp [n]
        omega
      exact_mod_cast hnat
    have hn6_pos : (0 : ℝ) < (n : ℝ) ^ 6 := by positivity
    linarith

/-- Concrete non-trivial two-phase adaptive QIBE adversary (`Q_H = 3`, `Q_ID = 2`) querying `H`
and `Extract` on distinct identities (`id0 = 0^n`, `id1 = 10^{n-1}`) and choosing orthogonal
computational-basis quantum challenge states `|0^n⟩` and `|10^{n-1}⟩`. -/
noncomputable def concreteValidAdversary (P : GPVParams) : QIBEAdversary P Unit where
  choose := fun _A =>
    let id0 : Fin P.n → Bool := fun _ => false
    let id1 : Fin P.n → Bool := fun i => decide (i.val = 0)
    let cd : ChallengeData P Unit :=
      { idStar := id0
        ψ0 := Cslib.Quantum.ket id0
        hψ0 := by simp [Cslib.Quantum.ket]
        ψ1 := Cslib.Quantum.ket id1
        hψ1 := by simp [Cslib.Quantum.ket]
        st := () }
    PFunctor.FreeM.liftBind (QIBEQuery.hash id0) fun _ =>
      PFunctor.FreeM.liftBind (QIBEQuery.hash id1) fun _ =>
        PFunctor.FreeM.liftBind (QIBEQuery.extract id1) fun _ =>
          Pure.pure cd
  guess := fun _ _c1 c0 =>
    let id1 : Fin P.n → Bool := fun i => decide (i.val = 0)
    PFunctor.FreeM.liftBind (QIBEQuery.hash id1) fun _ =>
      PFunctor.FreeM.liftBind (QIBEQuery.extract id1) fun _ =>
        Pure.pure (decide (c0 ⟨0, P.hn⟩ = 0))

/-- `concreteValidAdversary P` satisfies `QIBEAdversary.IsValid 3 2` for every `P : GPVParams`. -/
theorem concreteValidAdversary_isValid (P : GPVParams) :
    (concreteValidAdversary P).IsValid 3 2 := by
  let id0 : Fin P.n → Bool := fun _ => false
  let id1 : Fin P.n → Bool := fun i => decide (i.val = 0)
  have hid_ne : id1 ≠ id0 := by
    intro h
    have h0 := congrFun h ⟨0, P.hn⟩
    simp [id0, id1] at h0
  refine ⟨2, 1, 1, 1, by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _A
    exact IsCostBounded.liftBind (QIBEQuery.hash id0) _ 1 fun _ =>
      IsCostBounded.liftBind (QIBEQuery.hash id1) _ 0 fun _ =>
        IsCostBounded.liftBind (QIBEQuery.extract id1) _ 0 fun _ =>
          IsCostBounded.pure _ 0
  · intro _A
    exact IsCostBounded.liftBind (QIBEQuery.hash id0) _ 1 fun _ =>
      IsCostBounded.liftBind (QIBEQuery.hash id1) _ 1 fun _ =>
        IsCostBounded.liftBind (QIBEQuery.extract id1) _ 0 fun _ =>
          IsCostBounded.pure _ 0
  · intro _ _ _
    exact IsCostBounded.liftBind (QIBEQuery.hash id1) _ 0 fun _ =>
      IsCostBounded.liftBind (QIBEQuery.extract id1) _ 0 fun _ =>
        IsCostBounded.pure _ 0
  · intro _ _ _
    exact IsCostBounded.liftBind (QIBEQuery.hash id1) _ 1 fun _ =>
      IsCostBounded.liftBind (QIBEQuery.extract id1) _ 0 fun _ =>
        IsCostBounded.pure _ 0
  · intro _A
    dsimp [concreteValidAdversary]
    refine ChooseWellFormed.hash ∅ ∅ id0 _ fun _ =>
      ChooseWellFormed.hash _ ∅ id1 _ fun _ =>
        ChooseWellFormed.extract _ ∅ id1 (by simp) _ fun _ =>
          ChooseWellFormed.pure _ _ _ (by simp [id0])
            (by simpa [Finset.mem_singleton] using hid_ne.symm)
  · intro _A
    dsimp [concreteValidAdversary]
    refine AllReturns.liftBind _ _ fun _ =>
      AllReturns.liftBind _ _ fun _ =>
        AllReturns.liftBind _ _ fun _ =>
          AllReturns.pure _ fun _ c0 => ?_
    have hne : QIBEQuery.extract id1 ≠ QIBEQuery.extract id0 :=
      fun h => hid_ne (QIBEQuery.extract.inj h)
    exact QueriesSatisfy.bind (QueriesSatisfy.query (by intro h; cases h)) fun _ =>
      QueriesSatisfy.bind (QueriesSatisfy.query hne) fun _ =>
        QueriesSatisfy.pure _

/-- **Unconditional joint non-vacuity witness**: for every `l : ℕ`, `gpvSecurityParamFamily l`
and `concreteValidAdversary (gpvSecurityParamFamily l)` simultaneously satisfy all hypotheses of
Theorem 1 (`theorem1_correctness`), QIBE correctness (`qibe_correctness`), and Theorem 2
(`theorem2_security`), instantiating the concrete security bound and negligible decryption
failure together under standard Lean axioms. -/
theorem theorem2_nonvacuity_witness :
    (∀ l : ℕ,
      qibeAdvantage (gpvSecurityParamFamily l)
        (concreteValidAdversary (gpvSecurityParamFamily l)) ≤
      (3 : ℝ) * primeLWEAdvantage (gpvSecurityParamFamily l)
        (qibeLWEDistinguisher (gpvSecurityParamFamily l) 3 (by omega)
          (concreteValidAdversary (gpvSecurityParamFamily l))) +
      (((gpvSecurityParamFamily l).n * 3 + (gpvSecurityParamFamily l).n * 2 + 1 : ℕ) : ℝ) *
        (8 * (2 : ℝ) ^ (-((gpvSecurityParamFamily l).n : ℝ) / 12))) ∧
    (∃ ε : ℕ → ℝ≥0, Negligible ε ∧
      ∀ l : ℕ, ∀ p (hp : p ∈ (gpvKeyGen (gpvSecurityParamFamily l)).support),
        ∀ (U : Matrix (Fin (gpvSecurityParamFamily l).n) (Fin (gpvSecurityParamFamily l).n)
            (ZMod (gpvSecurityParamFamily l).q))
          (msg : Fin (gpvSecurityParamFamily l).n → Bool),
        gpvDecryptFailureProb (gpvSecurityParamFamily l) p.1 p.2
          (gpvKeyGen_support_isLatticeBasis hp)
          (gpvKeyGen_support_surjective hp) U msg ≤ (ε l : ℝ)) ∧
    (∃ ε : ℕ → ℝ≥0, Negligible ε ∧
      ∀ l : ℕ, ∀ p (hp : p ∈ (gpvKeyGen (gpvSecurityParamFamily l)).support),
        ∀ (U : Matrix (Fin (gpvSecurityParamFamily l).n) (Fin (gpvSecurityParamFamily l).n)
            (ZMod (gpvSecurityParamFamily l).q))
          (ψ : Qubits (gpvSecurityParamFamily l).n),
        qibeDecryptFailureProb (gpvSecurityParamFamily l) p.1 p.2
          (gpvKeyGen_support_isLatticeBasis hp)
          (gpvKeyGen_support_surjective hp) U ψ ≤ (ε l : ℝ)) := by
  obtain ⟨_, hn_poly, hm_poly, _, hσ_smooth, hmargin⟩ := exists_gpvSecurityParamFamily
  refine ⟨fun l => ?_, ?_, ?_⟩
  · simpa only [Nat.cast_ofNat] using
      theorem2_security (gpvSecurityParamFamily l) (hσ_smooth l) (by omega : 0 < 3)
        (concreteValidAdversary (gpvSecurityParamFamily l))
        (concreteValidAdversary_isValid (gpvSecurityParamFamily l))
  · exact theorem1_correctness gpvSecurityParamFamily hn_poly hm_poly
      (Eventually.of_forall hmargin)
  · exact qibe_correctness gpvSecurityParamFamily hn_poly hm_poly
      (Eventually.of_forall hmargin)

end Papers.arxiv_2109_15049
