module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quanru Chen, Jinguang Han, Jiguo Li, Liquan
   Chen, Song Li, "A Privacy-Preserving Logistics Information System with Traceability",
   arXiv:2109.05216, https://arxiv.org/abs/2109.05216. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2109_05216.UnforgeabilityCore
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Foundations.Control.Monad.Memoize
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.RandomOracle
import CslibFrontier.Probability.Forking
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform

/-!
# PPLIST Multi-Signature Unforgeability (Theorem 1, Section 4)

This module proves the repaired Theorem 1 (§4, `main.tex:301-349`) of Chen et al.
(`arXiv:2109.05216`), establishing that the PPLIST multi-signature scheme is existentially
unforgeable under chosen-message attacks in the random-oracle model under the co-CDH assumption
via the Bellare–Neven General Forking Lemma.

## Main results

* `Papers.arxiv_2109_05216.pplist_unforgeability_concrete`: concrete upper bound
  `ε_forge ≤ n · (q₁ + ϱ + 1) · ((q₂ + ϱ + 1) / q + √((q₂ + ϱ + 1) · ε_coCDH))`.
* `Papers.arxiv_2109_05216.pplist_unforgeability_cocdh_lower`: quadratic co-CDH lower bound
  `(ε_forge / (n · (q₁ + ϱ + 1)))² / (q₂ + ϱ + 1) - (ε_forge / (n · (q₁ + ϱ + 1))) / q ≤ ε_coCDH`.
* `Papers.arxiv_2109_05216.pplist_unforgeability_asymptotic`: asymptotic negligibility of
  `unforgeAdvantage` when `n, q₁, q₂, ϱ` are polynomially bounded, `q⁻¹` is negligible, and the
  co-CDH reduction advantage is negligible.
-/

public section

namespace Papers.arxiv_2109_05216

open Cslib Cslib.Crypto Cslib.OracleComp Cslib.Probability Cslib.RandomOracle
open scoped ENNReal NNReal

/-! ### Ideal vs. Simulated Fork Program Equivalence -/

/-- Ideal (abort-free) handler matching `coCdhForkHandler` whenever the target station is never
queried on the target `H₁` index; uses the real secret key `β` at `targetStation`. -/
private def idealForkHandler {M : Type} [DecidableEq M] (P : PairingGroupFamily) (d : P.G₀.Desc)
    {n q₁ ϱ : ℕ} (F : UnforgeForger P d M n) (β : ZMod (P.G₀.order d))
    (s : UnforgeForkSeed P d M n q₁ ϱ F) :
    (q : UnforgeQuery P d M n) →
      StateT (SimState P d M n)
        (OracleComp (fun _ : Finset (P.G₁.Carrier d) => ZMod (P.G₀.order d)))
        (UnforgeSpec P d M n q)
  | .h₁ ps m => fun st =>
      let (p, cache₁') := stepH₁Det P d (seedVals s) (ps, m) st.cache₁
      pure (p.2, { st with cache₁ := cache₁' })
  | .h₂ y agY => fun st => do
      let (h, cache₂') ← forkedH₂Step P d (β • P.G₁.generator d) s.h₂Other y agY st.cache₂
      return (h, { st with cache₂ := cache₂' })
  | .sign i agY ps m => fun st => do
      let xReal : Fin n → ZMod (P.G₀.order d) := Function.update s.otherKeys s.targetStation β
      let (h, cache₂') ← forkedH₂Step P d (β • P.G₁.generator d) s.h₂Other
        (xReal i • P.G₁.generator d) agY st.cache₂
      let (p₁, cache₁') := stepH₁Det P d (seedVals s) (ps, m) st.cache₁
      return ((h * xReal i) • p₁.2, ⟨cache₁', cache₂', (i, ps, m) :: st.signedLog, false⟩)

/-- Ideal (abort-free) version of `coCdhForkProgram` using the real secret key `β` at
`targetStation`, used solely in the analysis to relate `coCdhForkProgram` to `unforgeGame`. -/
private def idealForkProgram {M : Type} [DecidableEq M] (P : PairingGroupFamily) (d : P.G₀.Desc)
    {n q₁ ϱ : ℕ} (F : UnforgeForger P d M n) (β : ZMod (P.G₀.order d))
    (s : UnforgeForkSeed P d M n q₁ ϱ F) :
    OracleComp (fun _ : Finset (P.G₁.Carrier d) => ZMod (P.G₀.order d))
      (Option ℕ × ForkPayload P d) :=
  let xReal : Fin n → ZMod (P.G₀.order d) := Function.update s.otherKeys s.targetStation β
  let pks : Fin n → P.G₁.Carrier d := fun i => xReal i • P.G₁.generator d
  let yTarget := β • P.G₁.generator d
  do
    let (out, st) ← (OracleComp.interpret (idealForkHandler P d F β s)
      (F.forge pks s.coins)).run ⟨[], [], [], false⟩
    let (p₁Star, _) := stepH₁Det P d (seedVals s) (out.pseudonym, out.msg) st.cache₁
    if yTarget ∈ out.agY then do
      let (p₂Star, _) ← dedupQuery out.agY st.cache₂
      let ya := p₂Star.2 • yTarget +
        ∑ y ∈ out.agY.erase yTarget, s.h₂Other (y, out.agY) • y
      if (s.targetStation, out.pseudonym, out.msg) ∉ st.signedLog ∧
          p₁Star.1 = s.targetH₁Idx.val ∧ verify P d out.sig p₁Star.2 ya = true then
        return (some p₂Star.1, ⟨out.sig, out.agY, p₂Star.2⟩)
      else
        return (none, ⟨0, ∅, 0⟩)
    else
      return (none, ⟨0, ∅, 0⟩)

/-- `idealForkProgram` makes at most `q₂ + ϱ + 1` queries to the forked `H₂^{=j*}` oracle. -/
private theorem isQueryBounded_idealForkProgram {M : Type} [DecidableEq M]
    (P : PairingGroupFamily) (d : P.G₀.Desc) {n q₁ q₂ ϱ : ℕ}
    {F : UnforgeForger P d M n} (hF : F.CallBounded q₁ q₂ ϱ)
    (β : ZMod (P.G₀.order d)) (s : UnforgeForkSeed P d M n q₁ ϱ F) :
    (idealForkProgram P d F β s).IsQueryBounded (q₂ + ϱ + 1) := by
  let xReal : Fin n → ZMod (P.G₀.order d) := Function.update s.otherKeys s.targetStation β
  let pks : Fin n → P.G₁.Carrier d := fun i => xReal i • P.G₁.generator d
  have hmain : ((OracleComp.interpret (idealForkHandler P d F β s)
      (F.forge pks s.coins)).run
        ({ cache₁ := [], cache₂ := [], signedLog := [], aborted := false } :
          SimState P d M n)).IsQueryBounded (q₂ + ϱ) := by
    refine IsCostBounded.run_interpret (cost := fun q => h₂Cost P d M n q + signCost P d M n q)
      (fun q st => ?_)
      ((hF.h₂_bounded pks s.coins).add (hF.sign_bounded pks s.coins))
      ({ cache₁ := [], cache₂ := [], signedLog := [], aborted := false } : SimState P d M n)
    cases q with
    | h₁ ps m => exact IsCostBounded.pure _ 0
    | h₂ y agY =>
      exact (isQueryBounded_forkedH₂Step P d (β • P.G₁.generator d) s.h₂Other y agY
        st.cache₂).bind fun _ => IsCostBounded.pure _ 0
    | sign i agY ps m =>
      exact (isQueryBounded_forkedH₂Step P d (β • P.G₁.generator d) s.h₂Other
        (xReal i • P.G₁.generator d) agY st.cache₂).bind fun _ => IsCostBounded.pure _ 0
  refine hmain.bind fun ⟨out, st⟩ => ?_
  dsimp only
  split_ifs
  · exact (isQueryBounded_dedupQuery out.agY st.cache₂).bind (m := 0) fun _ => by
      split_ifs <;> exact IsCostBounded.pure _ 0
  · exact IsCostBounded.pure _ 1

/-- Whenever `idealForkProgram` succeeds with `some idx` on answer list `answers`, the target
station was never queried on the winning `(pseudonym, msg)` whose `H₁` index is `s.targetH₁Idx`;
hence `coCdhForkProgram` never aborts and returns the exact same output and query trace. -/
private theorem coCdhForkProgram_eq_idealForkProgram_of_some {M : Type} [DecidableEq M]
    (P : PairingGroupFamily) (d : P.G₀.Desc) {n q₁ q₂ ϱ : ℕ}
    {F : UnforgeForger P d M n} (hF : F.CallBounded q₁ q₂ ϱ)
    (α β : ZMod (P.G₀.order d))
    (s : UnforgeForkSeed P d M n q₁ ϱ F)
    (hs : s.chalA = α • P.G₀.generator d ∧ s.chalB₁ = β • P.G₀.generator d ∧
      s.chalB₂ = β • P.G₁.generator d)
    (answers : List (ZMod (P.G₀.order d)))
    {idx : ℕ} {payload : ForkPayload P d} {qs : List (Finset (P.G₁.Carrier d))}
    (hideal : runWithAnswers 0 (idealForkProgram P d F β s) answers = ((some idx, payload), qs)) :
    runWithAnswers 0 (coCdhForkProgram P d F s) answers = ((some idx, payload), qs) := by
  let Q₁ := q₁ + ϱ + 1
  let xReal : Fin n → ZMod (P.G₀.order d) := Function.update s.otherKeys s.targetStation β
  have hpks_eq : seedPks s = fun i => xReal i • P.G₁.generator d :=
    seedPks_eq_update hs.2.2
  have hagree : ∀ {γ : Type} (p : OracleComp (UnforgeSpec P d M n) γ)
      {a b : ℕ} (ha : p.IsCostBounded (h₁Cost P d M n) a)
      (hb : p.IsCostBounded (signCost P d M n) b)
      (st : SimState P d M n) (ans : List (ZMod (P.G₀.order d))),
      st.aborted = false →
      st.cache₁.length + a + b < Q₁ →
      H₁DetInv P d (seedVals s) st.cache₁ →
      let rI := runWithAnswers 0 ((OracleComp.interpret (idealForkHandler P d F β s) p).run st) ans
      rI.1.2.aborted = false ∧
      rI.1.2.cache₁.length ≤ st.cache₁.length + a + b ∧
      H₁DetInv P d (seedVals s) rI.1.2.cache₁ ∧
      (∀ k v, st.cache₁.lookup k = some v → rI.1.2.cache₁.lookup k = some v) ∧
      (∀ e, e ∈ st.signedLog → e ∈ rI.1.2.signedLog) ∧
      ((∀ ps m, (s.targetStation, ps, m) ∈ rI.1.2.signedLog →
          ∀ u, rI.1.2.cache₁.lookup (ps, m) ≠ some (s.targetH₁Idx.val, u)) →
        runWithAnswers 0
          ((OracleComp.interpret (coCdhForkHandler P d F s) p).run st) ans = rI) := by
    intro γ p
    induction p using OracleComp.induction with
    | pure r =>
      intro a b _ _ st ans hab _ hinv
      simp only [OracleComp.interpret_pure, StateT.run_pure, runWithAnswers_pure]
      exact ⟨hab, by omega, hinv, fun _ _ h => h, fun _ h => h, fun _ => trivial⟩
    | query_bind q cont ih =>
      intro a b ha hb st ans hab hlen hinv
      rw [PFunctor.FreeM.bind_eq_bind] at ha hb ⊢
      obtain ⟨ha0, hac⟩ := OracleComp.IsCostBounded.liftBind_iff.mp ha
      obtain ⟨hb0, hbc⟩ := OracleComp.IsCostBounded.liftBind_iff.mp hb
      simp only [OracleComp.interpret_bind, OracleComp.interpret_query, StateT.run_bind,
        runWithAnswers_bind]
      cases q with
      | h₁ ps m =>
        have ha1 : 1 ≤ a := ha0
        set res1 := stepH₁Det P d (seedVals s) (ps, m) st.cache₁
        have hL : (idealForkHandler P d F β s (.h₁ ps m)).run st =
            pure (res1.1.2, { st with cache₁ := res1.2 }) := rfl
        have hR : (coCdhForkHandler P d F s (.h₁ ps m)).run st =
            pure (res1.1.2, { st with cache₁ := res1.2 }) := rfl
        rw [hL, hR]
        simp only [runWithAnswers_pure, List.nil_append]
        have hstep1 := stepH₁Det_inv P d (seedVals s) (ps, m) st.cache₁ hinv
        have hlen1 : res1.2.length ≤ st.cache₁.length + 1 := hstep1.2.1
        have hih := ih res1.1.2 (hac res1.1.2) (hbc res1.1.2)
          { st with cache₁ := res1.2 } ans hab
          (by simp only [h₁Cost_h₁, signCost_h₁] at *; omega) hstep1.1
        refine ⟨hih.1, ?_, hih.2.2.1,
          fun k v hk => hih.2.2.2.1 k v (hstep1.2.2.2.2 k v hk),
          hih.2.2.2.2.1, fun hfinal => hih.2.2.2.2.2 hfinal⟩
        calc _ ≤ res1.2.length + (a - h₁Cost P d M n (.h₁ ps m)) +
                (b - signCost P d M n (.h₁ ps m)) := hih.2.1
          _ ≤ st.cache₁.length + a + b := by simp only [h₁Cost_h₁, signCost_h₁] at *; omega
      | h₂ y agY =>
        have hL : (idealForkHandler P d F β s (.h₂ y agY)).run st =
            (forkedH₂Step P d (β • P.G₁.generator d) s.h₂Other y agY st.cache₂ >>=
              fun (h, c₂') => pure (h, { st with cache₂ := c₂' })) := rfl
        have hR : (coCdhForkHandler P d F s (.h₂ y agY)).run st =
            (forkedH₂Step P d (β • P.G₁.generator d) s.h₂Other y agY st.cache₂ >>=
              fun (h, c₂') => pure (h, { st with cache₂ := c₂' })) := by
          change forkedH₂Step P d s.chalB₂ s.h₂Other y agY st.cache₂ >>= _ = _
          rw [hs.2.2]
        rw [hL, hR]
        set rH := runWithAnswers 0
          (forkedH₂Step P d (β • P.G₁.generator d) s.h₂Other y agY st.cache₂) ans
        simp only [runWithAnswers_bind, runWithAnswers_pure, List.append_nil]
        have hih := ih rH.1.1 (hac rH.1.1) (hbc rH.1.1)
          { st with cache₂ := rH.1.2 } (ans.drop rH.2.length) hab
          (by simp only [h₁Cost_h₂, signCost_h₂] at *; omega) hinv
        refine ⟨hih.1, ?_, hih.2.2.1, hih.2.2.2.1, hih.2.2.2.2.1, fun hfinal => ?_⟩
        · have := hih.2.1
          simp only [h₁Cost_h₂, signCost_h₂] at *
          omega
        · have heq := hih.2.2.2.2.2 hfinal
          rw [heq]
      | sign i agY ps m =>
        have hb1 : 1 ≤ b := hb0
        have hpks_i : seedPks s i = xReal i • P.G₁.generator d := congrFun hpks_eq i
        have hL : (idealForkHandler P d F β s (.sign i agY ps m)).run st =
            (forkedH₂Step P d (β • P.G₁.generator d) s.h₂Other
              (xReal i • P.G₁.generator d) agY st.cache₂ >>= fun (h, c₂') =>
                let (p₁, c₁') := stepH₁Det P d (seedVals s) (ps, m) st.cache₁
                pure ((h * xReal i) • p₁.2,
                  ⟨c₁', c₂', (i, ps, m) :: st.signedLog, false⟩)) := rfl
        rw [hL]
        set rH := runWithAnswers 0
          (forkedH₂Step P d (β • P.G₁.generator d) s.h₂Other
            (xReal i • P.G₁.generator d) agY st.cache₂) ans
        have hstep1 := stepH₁Det_inv P d (seedVals s) (ps, m) st.cache₁ hinv
        set res1 := stepH₁Det P d (seedVals s) (ps, m) st.cache₁
        have hlen1 : res1.2.length ≤ st.cache₁.length + 1 := hstep1.2.1
        let stNext : SimState P d M n :=
          ⟨res1.2, rH.1.2, (i, ps, m) :: st.signedLog, false⟩
        simp only [runWithAnswers_bind, runWithAnswers_pure, List.append_nil]
        have hih := ih ((rH.1.1 * xReal i) • res1.1.2)
          (hac ((rH.1.1 * xReal i) • res1.1.2))
          (hbc ((rH.1.1 * xReal i) • res1.1.2))
          stNext (ans.drop rH.2.length) rfl
          (by simp only [h₁Cost_sign, signCost_sign, stNext] at *; omega) hstep1.1
        refine ⟨hih.1, ?_, hih.2.2.1,
          fun k v hk => hih.2.2.2.1 k v (hstep1.2.2.2.2 k v hk),
          fun e he => hih.2.2.2.2.1 e (List.mem_cons_of_mem _ he),
          fun hfinal => ?_⟩
        · calc _ ≤ res1.2.length + (a - h₁Cost P d M n (.sign i agY ps m)) +
                  (b - signCost P d M n (.sign i agY ps m)) := hih.2.1
            _ ≤ st.cache₁.length + a + b := by simp only [h₁Cost_sign, signCost_sign] at *; omega
        · have hmem_final : (i, ps, m) ∈
              (runWithAnswers 0 ((OracleComp.interpret (idealForkHandler P d F β s)
                (cont ((rH.1.1 * xReal i) • res1.1.2))).run stNext)
                (ans.drop rH.2.length)).1.2.signedLog :=
            hih.2.2.2.2.1 (i, ps, m) List.mem_cons_self
          have hlook_final :
              (runWithAnswers 0 ((OracleComp.interpret (idealForkHandler P d F β s)
                (cont ((rH.1.1 * xReal i) • res1.1.2))).run stNext)
                (ans.drop rH.2.length)).1.2.cache₁.lookup (ps, m) = some res1.1 :=
            hih.2.2.2.1 (ps, m) res1.1 hstep1.2.2.1
          have hmem1 := (list_lookup_eq_some_iff_of_nodup hstep1.1.1 (ps, m) res1.1).mp
            hstep1.2.2.1
          have hidx_lt : res1.1.1 < Q₁ := by
            have hlt_len := (hstep1.1.2.1 (ps, m) res1.1.1 res1.1.2 hmem1).1
            omega
          have hstep_sim :
              runWithAnswers 0 ((coCdhForkHandler P d F s (.sign i agY ps m)).run st) ans =
                (((rH.1.1 * xReal i) • res1.1.2, stNext), rH.2) := by
            rw [coCdhForkHandler_sign, hs.2.2, hpks_i, runWithAnswers_bind]
            dsimp only [rH]
            by_cases hi : i = s.targetStation
            · subst hi
              have hne_idx : (⟨res1.1.1, hidx_lt⟩ : Fin Q₁) ≠ s.targetH₁Idx := by
                intro heq
                have hval : res1.1.1 = s.targetH₁Idx.val := congrArg Fin.val heq
                exact hfinal ps m hmem_final res1.1.2 (by rw [hlook_final, ← hval])
              have hres_u : res1.1.2 = s.h₁Exps ⟨res1.1.1, hidx_lt⟩ • P.G₀.generator d := by
                rw [hstep1.2.2.2.1 hidx_lt, seedVals_of_ne s hne_idx]
              have hsig_eq : (rH.1.1 * s.h₁Exps ⟨res1.1.1, hidx_lt⟩) • s.chalB₁ =
                  (rH.1.1 * xReal s.targetStation) • res1.1.2 := by
                rw [hs.2.1, hres_u, smul_smul, smul_smul]
                congr 1
                simp only [xReal, Function.update_self]
                ring
              have h1 : (if hlt : res1.1.1 < q₁ + ϱ + 1 then
                  if (⟨res1.1.1, hlt⟩ : Fin (q₁ + ϱ + 1)) = s.targetH₁Idx then
                    pure ((0 : P.G₀.Carrier d),
                      (⟨res1.2, rH.1.2, (s.targetStation, ps, m) :: st.signedLog, true⟩ :
                        SimState P d M n))
                  else
                    pure ((rH.1.1 * s.h₁Exps ⟨res1.1.1, hlt⟩) • s.chalB₁,
                      ⟨res1.2, rH.1.2, (s.targetStation, ps, m) :: st.signedLog, st.aborted⟩)
                else
                  pure (0, ⟨res1.2, rH.1.2, (s.targetStation, ps, m) :: st.signedLog, true⟩) :
                  OracleComp (fun _ : Finset (P.G₁.Carrier d) => ZMod (P.G₀.order d))
                    (P.G₀.Carrier d × SimState P d M n)) =
                pure ((rH.1.1 * xReal s.targetStation) • res1.1.2, stNext) := by
                dsimp only [Q₁] at hidx_lt
                simp only [hidx_lt, ↓reduceDIte, hne_idx, ↓reduceIte, hsig_eq, hab]
                rfl
              simp only [↓reduceIte]
              change ((runWithAnswers 0 (if hlt : res1.1.1 < q₁ + ϱ + 1 then _ else _) _).1,
                rH.2 ++ (runWithAnswers 0 (if hlt : res1.1.1 < q₁ + ϱ + 1 then _ else _) _).2) = _
              rw [h1, runWithAnswers_pure, List.append_nil]
            · have hx_eq : xReal i = s.otherKeys i := by
                simp [xReal, Function.update_of_ne hi]
              simp only [hi, ↓reduceIte, runWithAnswers_pure, List.append_nil, ← hx_eq, hab]
              rfl
          rw [hstep_sim]
          dsimp only
          have heq := hih.2.2.2.2.2 hfinal
          rw [heq]
  have hinit_inv : H₁DetInv P d (seedVals s)
      ([] : List ((Pseudonym P d × M) × (ℕ × P.G₀.Carrier d))) :=
    ⟨List.nodup_nil, (fun _ _ _ h => nomatch h), (fun _ _ _ _ _ h => nomatch h)⟩
  have hmain := hagree (F.forge (seedPks s) s.coins)
    (hF.h₁_bounded (seedPks s) s.coins) (hF.sign_bounded (seedPks s) s.coins)
    ⟨[], [], [], false⟩ answers rfl (by simp [Q₁]) hinit_inv
  dsimp only [idealForkProgram] at hideal
  rw [← hpks_eq, runWithAnswers_bind] at hideal
  set rI := runWithAnswers 0
    ((OracleComp.interpret (idealForkHandler P d F β s) (F.forge (seedPks s) s.coins)).run
      ⟨[], [], [], false⟩) answers
  have hmain_rI : rI.1.2.aborted = false ∧
      H₁DetInv P d (seedVals s) rI.1.2.cache₁ ∧
      ((∀ ps m, (s.targetStation, ps, m) ∈ rI.1.2.signedLog →
          ∀ u, rI.1.2.cache₁.lookup (ps, m) ≠ some (s.targetH₁Idx.val, u)) →
        runWithAnswers 0 ((OracleComp.interpret (coCdhForkHandler P d F s)
          (F.forge (seedPks s) s.coins)).run ⟨[], [], [], false⟩) answers = rI) :=
    ⟨hmain.1, hmain.2.2.1, hmain.2.2.2.2.2⟩
  split_ifs at hideal with hmem
  · rw [runWithAnswers_bind] at hideal
    dsimp only at hideal
    split_ifs at hideal with hcond
    · obtain ⟨hfresh, hp1eq, hver⟩ := hcond
      have hno_hit : ∀ ps m, (s.targetStation, ps, m) ∈ rI.1.2.signedLog →
          ∀ u, rI.1.2.cache₁.lookup (ps, m) ≠ some (s.targetH₁Idx.val, u) := by
        intro ps m hsign_mem u hlook_ps
        have hstep_fin := stepH₁Det_inv P d (seedVals s) (rI.1.1.pseudonym, rI.1.1.msg)
          rI.1.2.cache₁ hmain_rI.2.1
        set fin₁ := stepH₁Det P d (seedVals s) (rI.1.1.pseudonym, rI.1.1.msg) rI.1.2.cache₁
        have hlook_fin_ps : fin₁.2.lookup (ps, m) = some (s.targetH₁Idx.val, u) :=
          hstep_fin.2.2.2.2 (ps, m) _ hlook_ps
        have hlook_fin_out : fin₁.2.lookup (rI.1.1.pseudonym, rI.1.1.msg) =
            some (s.targetH₁Idx.val, fin₁.1.2) := by
          rw [hstep_fin.2.2.1, ← hp1eq]
        have hm1 := (list_lookup_eq_some_iff_of_nodup hstep_fin.1.1 _ _).mp hlook_fin_ps
        have hm2 := (list_lookup_eq_some_iff_of_nodup hstep_fin.1.1 _ _).mp hlook_fin_out
        rcases Prod.mk.inj (hstep_fin.1.2.2 _ _ _ _ _ hm1 hm2) with ⟨rfl, rfl⟩
        exact hfresh hsign_mem
      have hrSim_eq := hmain_rI.2.2 hno_hit
      rw [runWithAnswers_coCdhForkProgram, hrSim_eq, hs.2.2]
      simp only [hmem, ↓reduceIte, runWithAnswers_bind]
      simp only [hmain_rI.1, hfresh, hp1eq, hver, Bool.not_false, and_self]
      exact hideal
    · rw [runWithAnswers_pure] at hideal; cases hideal
  · rw [runWithAnswers_pure] at hideal; cases hideal

/-! ### Uncached Ideal Program and Equivalence with `unforgeGame` -/

/-- Uncached single-oracle handler corresponding to `idealForkHandler`. -/
private def idealForkUncachedHandler {M : Type} [DecidableEq M]
    (P : PairingGroupFamily) (d : P.G₀.Desc) {n q₁ ϱ : ℕ}
    (F : UnforgeForger P d M n) (β : ZMod (P.G₀.order d))
    (s : UnforgeForkSeed P d M n q₁ ϱ F) :
    (q : UnforgeQuery P d M n) →
      StateT (List ((Pseudonym P d × M) × (ℕ × P.G₀.Carrier d)) ×
          List (Fin n × Pseudonym P d × M))
        (OracleComp (fun _ : Finset (P.G₁.Carrier d) => ZMod (P.G₀.order d)))
        (UnforgeSpec P d M n q)
  | .h₁ ps m => fun (cache₁, log) =>
      let (p, cache₁') := stepH₁Det P d (seedVals s) (ps, m) cache₁
      pure (p.2, (cache₁', log))
  | .h₂ y agY => fun st => do
      let h ← if y = β • P.G₁.generator d then OracleComp.query agY
        else pure (s.h₂Other (y, agY))
      return (h, st)
  | .sign i agY ps m => fun (cache₁, log) => do
      let xReal : Fin n → ZMod (P.G₀.order d) := Function.update s.otherKeys s.targetStation β
      let h ← if xReal i • P.G₁.generator d = β • P.G₁.generator d then OracleComp.query agY
        else pure (s.h₂Other (xReal i • P.G₁.generator d, agY))
      let (p₁, cache₁') := stepH₁Det P d (seedVals s) (ps, m) cache₁
      return ((h * xReal i) • p₁.2, (cache₁', (i, ps, m) :: log))

/-- Uncached single-oracle version of `idealForkProgram` returning `Bool`, used with
`Cslib.RandomOracle.interpret_eq_memoize` to equate eager `H₂Target` with `countingUniform`. -/
private def idealForkUncached {M : Type} [DecidableEq M] (P : PairingGroupFamily) (d : P.G₀.Desc)
    {n q₁ ϱ : ℕ} (F : UnforgeForger P d M n) (β : ZMod (P.G₀.order d))
    (s : UnforgeForkSeed P d M n q₁ ϱ F) :
    OracleComp (fun _ : Finset (P.G₁.Carrier d) => ZMod (P.G₀.order d)) Bool :=
  let xReal : Fin n → ZMod (P.G₀.order d) := Function.update s.otherKeys s.targetStation β
  let pks : Fin n → P.G₁.Carrier d := fun i => xReal i • P.G₁.generator d
  let yTarget := β • P.G₁.generator d
  do
    let (out, (cache₁, log)) ←
      (OracleComp.interpret (idealForkUncachedHandler P d F β s) (F.forge pks s.coins)).run ([], [])
    let (p₁Star, _) := stepH₁Det P d (seedVals s) (out.pseudonym, out.msg) cache₁
    if yTarget ∈ out.agY then do
      let hStar ← OracleComp.query out.agY
      let ya := hStar • yTarget +
        ∑ y ∈ out.agY.erase yTarget, s.h₂Other (y, out.agY) • y
      return decide ((s.targetStation, out.pseudonym, out.msg) ∉ log ∧
        p₁Star.1 = s.targetH₁Idx.val ∧ verify P d out.sig p₁Star.2 ya = true)
    else
      return false

/-- Evaluating `idealForkUncached` on a fixed `H₂Target : Finset G₂ → ZMod q` equals running
`unforgeH₁Core` on `H₂ := combineH₂ yTarget s.h₂Other H₂Target` with `H₁` answers
`List.ofFn (seedVals s)` and checking `s.targetStation` and `s.targetH₁Idx`. -/
private theorem eval_idealForkUncached_eq_bankedH₁ {M : Type} [DecidableEq M]
    (P : PairingGroupFamily) (d : P.G₀.Desc) {n q₁ ϱ : ℕ}
    (F : UnforgeForger P d M n) (β : ZMod (P.G₀.order d))
    (s : UnforgeForkSeed P d M n q₁ ϱ F)
    (H₂Target : Finset (P.G₁.Carrier d) → ZMod (P.G₀.order d)) :
    let xReal := Function.update s.otherKeys s.targetStation β
    let pks := fun i => xReal i • P.G₁.generator d
    let H₂ := combineH₂ (β • P.G₁.generator d) s.h₂Other H₂Target
    OracleComp.interpret (fun q => PMF.pure (H₂Target q)) (idealForkUncached P d F β s) =
      PMF.pure (
        let res := (runWithAnswers 0 (unforgeH₁Core P d xReal H₂ (F.forge pks s.coins))
          (List.ofFn (seedVals s))).1
        let out := res.1
        let p₁Star := res.2.1
        let log := res.2.2
        let ya := publicKeyAggregation P d H₂ out.agY
        decide (pks s.targetStation ∈ out.agY ∧
          (s.targetStation, out.pseudonym, out.msg) ∉ log ∧
          p₁Star.1 = s.targetH₁Idx.val ∧
          verify P d out.sig p₁Star.2 ya = true)) := by
  intro xReal pks H₂
  let Q₁ := q₁ + ϱ + 1
  let yTarget := β • P.G₁.generator d
  have hpks_t : pks s.targetStation = yTarget := by
    simp [pks, xReal, yTarget]
  have hstep_eq : ∀ {key : Pseudonym P d × M}
      {cache₁ : List ((Pseudonym P d × M) × (ℕ × P.G₀.Carrier d))}
      {qs : List (Pseudonym P d × M)},
      cache₁.length = qs.length →
      let r := runWithAnswers 0 (dedupQuery key cache₁) ((List.ofFn (seedVals s)).drop qs.length)
      r.1 = stepH₁Det P d (seedVals s) key cache₁ ∧ r.1.2.length = (qs ++ r.2).length := by
    intro key cache₁ qs hlen
    cases hc : cache₁.lookup key with
    | some p =>
      rw [dedupQuery_of_lookup_some hc, stepH₁Det_of_lookup_some P d (seedVals s) hc]
      simp only [runWithAnswers_pure, List.append_nil, hlen, and_self]
    | none =>
      rw [dedupQuery_of_lookup_none hc, stepH₁Det_of_lookup_none P d (seedVals s) hc]
      rw [runWithAnswers_query_bind, runWithAnswers_pure]
      have hhead : ((List.ofFn (seedVals s)).drop qs.length).headD 0 =
          if h : cache₁.length < q₁ + ϱ + 1 then seedVals s ⟨cache₁.length, h⟩ else 0 := by
        rw [← hlen]
        by_cases hlt : cache₁.length < q₁ + ϱ + 1
        · have hlen' : cache₁.length < (List.ofFn (seedVals s)).length := by
            rw [List.length_ofFn]; exact hlt
          have hdrop : ((List.ofFn (seedVals s)).drop cache₁.length)[0]? =
              (List.ofFn (seedVals s))[cache₁.length]? := by
            rw [List.getElem?_drop]; simp
          simp only [hlt, ↓reduceDIte]
          calc ((List.ofFn (seedVals s)).drop cache₁.length).headD 0
              = (List.ofFn (seedVals s))[cache₁.length]'hlen' := by
                  rw [List.headD_eq_getD, List.getD_eq_getElem?_getD, hdrop,
                    List.getElem?_eq_getElem hlen']
                  rfl
            _ = seedVals s ⟨cache₁.length, hlt⟩ := List.getElem_ofFn hlen'
        · rw [List.drop_eq_nil_of_le (by rw [List.length_ofFn]; omega), List.headD_nil]
          simp only [hlt, ↓reduceDIte]
      rw [hhead]
      simp [hlen]
  have hsim : ∀ {α : Type} (p : OracleComp (UnforgeSpec P d M n) α)
      (cache₁ : List ((Pseudonym P d × M) × (ℕ × P.G₀.Carrier d)))
      (log : List (Fin n × Pseudonym P d × M))
      (qs : List (Pseudonym P d × M)),
      cache₁.length = qs.length →
      let rC := runWithAnswers 0 ((OracleComp.interpret (unforgeH₁Handler P d xReal H₂) p).run
          (cache₁, log)) ((List.ofFn (seedVals s)).drop qs.length)
      OracleComp.interpret (fun q => PMF.pure (H₂Target q))
          ((OracleComp.interpret (idealForkUncachedHandler P d F β s) p).run (cache₁, log)) =
        PMF.pure rC.1 ∧
        rC.1.2.1.length = (qs ++ rC.2).length := by
    intro α p
    induction p using OracleComp.induction with
    | pure a =>
      intro cache₁ log qs hlen
      simp [interp_norm, pmf_norm, runWithAnswers_pure, hlen]
    | query_bind q cont ih =>
      intro cache₁ log qs hlen
      rw [PFunctor.FreeM.bind_eq_bind]
      simp only [OracleComp.interpret_bind, OracleComp.interpret_query, StateT.run_bind,
        runWithAnswers_bind]
      cases q with
      | h₁ ps m =>
        have hL : (idealForkUncachedHandler P d F β s (.h₁ ps m)).run (cache₁, log) =
            let (p, c₁') := stepH₁Det P d (seedVals s) (ps, m) cache₁
            pure (p.2, (c₁', log)) := rfl
        have hR : (unforgeH₁Handler P d xReal H₂ (.h₁ ps m)).run (cache₁, log) =
            (dedupQuery (ps, m) cache₁ >>= fun (p, c₁') => pure (p.2, (c₁', log))) := rfl
        rw [hL, hR]
        simp only [OracleComp.interpret_pure, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
          PMF.pure_bind, runWithAnswers_bind, runWithAnswers_pure, List.append_nil]
        have hs1 := hstep_eq (key := (ps, m)) hlen
        set r1 := runWithAnswers 0 (dedupQuery (ps, m) cache₁)
          ((List.ofFn (seedVals s)).drop qs.length)
        rw [← hs1.1, List.drop_drop, ← List.length_append]
        have hih := ih r1.1.1.2 r1.1.2 log (qs ++ r1.2) hs1.2
        refine ⟨hih.1, ?_⟩
        simpa [List.append_assoc] using hih.2
      | h₂ y agY =>
        have hR : (unforgeH₁Handler P d xReal H₂ (.h₂ y agY)).run (cache₁, log) =
            pure (H₂ (y, agY), (cache₁, log)) := rfl
        have hL : OracleComp.interpret (fun q => PMF.pure (H₂Target q))
            ((idealForkUncachedHandler P d F β s (.h₂ y agY)).run (cache₁, log)) =
            PMF.pure (H₂ (y, agY), (cache₁, log)) := by
          dsimp only [idealForkUncachedHandler, StateT.run, H₂]
          by_cases hy : y = β • P.G₁.generator d
          · subst hy; simp [combineH₂_self, interp_norm, pmf_norm]
          · simp [hy, combineH₂_of_ne hy, interp_norm, pmf_norm]
        rw [hR]
        simp only [PMF.monad_bind_eq_bind, hL, PMF.pure_bind, runWithAnswers_pure,
          List.nil_append]
        exact ih (H₂ (y, agY)) cache₁ log qs hlen
      | sign i agY ps m =>
        have hR : (unforgeH₁Handler P d xReal H₂ (.sign i agY ps m)).run (cache₁, log) =
            (dedupQuery (ps, m) cache₁ >>= fun (p, c₁') =>
              pure ((H₂ (xReal i • P.G₁.generator d, agY) * xReal i) • p.2,
                (c₁', (i, ps, m) :: log))) := rfl
        have hL : OracleComp.interpret (fun q => PMF.pure (H₂Target q))
            ((idealForkUncachedHandler P d F β s (.sign i agY ps m)).run (cache₁, log)) =
            let (p₁, c₁') := stepH₁Det P d (seedVals s) (ps, m) cache₁
            PMF.pure ((H₂ (xReal i • P.G₁.generator d, agY) * xReal i) • p₁.2,
              (c₁', (i, ps, m) :: log)) := by
          dsimp only [idealForkUncachedHandler, StateT.run, H₂]
          by_cases hy : Function.update s.otherKeys s.targetStation β i • P.G₁.generator d =
              β • P.G₁.generator d
          · simp [hy, xReal, combineH₂_self, interp_norm, pmf_norm]
          · simp [hy, xReal, combineH₂_of_ne hy, interp_norm, pmf_norm]
        rw [hR]
        simp only [PMF.monad_bind_eq_bind, hL, PMF.pure_bind, runWithAnswers_bind,
          runWithAnswers_pure, List.append_nil]
        have hs1 := hstep_eq (key := (ps, m)) hlen
        set r1 := runWithAnswers 0 (dedupQuery (ps, m) cache₁)
          ((List.ofFn (seedVals s)).drop qs.length)
        rw [← hs1.1, List.drop_drop, ← List.length_append]
        have hih := ih ((H₂ (xReal i • P.G₁.generator d, agY) * xReal i) • r1.1.1.2)
          r1.1.2 ((i, ps, m) :: log) (qs ++ r1.2) hs1.2
        refine ⟨hih.1, ?_⟩
        simpa [List.append_assoc] using hih.2
  have hmain := hsim (F.forge pks s.coins) [] [] [] rfl
  simp only [List.length_nil, List.drop_zero, List.nil_append] at hmain
  rw [runWithAnswers_unforgeH₁Core]
  dsimp only [idealForkUncached]
  simp only [OracleComp.interpret_bind, PMF.monad_bind_eq_bind]
  rw [hmain.1, PMF.pure_bind]
  set rMain := runWithAnswers 0
    ((OracleComp.interpret (unforgeH₁Handler P d xReal H₂) (F.forge pks s.coins)).run ([], []))
    (List.ofFn (seedVals s))
  have hlast := hstep_eq (key := (rMain.1.1.pseudonym, rMain.1.1.msg)) hmain.2
  change OracleComp.interpret (fun q => PMF.pure (H₂Target q))
      (if yTarget ∈ rMain.1.1.agY then do
        let hStar ← OracleComp.query rMain.1.1.agY
        return decide ((s.targetStation, rMain.1.1.pseudonym, rMain.1.1.msg) ∉ rMain.1.2.2 ∧
          (stepH₁Det P d (seedVals s) (rMain.1.1.pseudonym, rMain.1.1.msg) rMain.1.2.1).1.1 =
            s.targetH₁Idx.val ∧
          verify P d rMain.1.1.sig
            (stepH₁Det P d (seedVals s) (rMain.1.1.pseudonym, rMain.1.1.msg) rMain.1.2.1).1.2
            (hStar • yTarget +
              ∑ y ∈ rMain.1.1.agY.erase yTarget, s.h₂Other (y, rMain.1.1.agY) • y) = true)
      else return false) =
    PMF.pure (decide (pks s.targetStation ∈ rMain.1.1.agY ∧
      (s.targetStation, rMain.1.1.pseudonym, rMain.1.1.msg) ∉ rMain.1.2.2 ∧
      (runWithAnswers 0 (dedupQuery (rMain.1.1.pseudonym, rMain.1.1.msg) rMain.1.2.1)
        ((List.ofFn (seedVals s)).drop rMain.2.length)).1.1.1 = s.targetH₁Idx.val ∧
      verify P d rMain.1.1.sig
        (runWithAnswers 0 (dedupQuery (rMain.1.1.pseudonym, rMain.1.1.msg) rMain.1.2.1)
          ((List.ofFn (seedVals s)).drop rMain.2.length)).1.1.2
        (publicKeyAggregation P d H₂ rMain.1.1.agY) = true))
  rw [hlast.1, hpks_t]
  split_ifs with hmem
  · simp only [OracleComp.interpret_bind, OracleComp.interpret_query, OracleComp.interpret_pure,
      PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.pure_bind]
    have hya : H₂Target rMain.1.1.agY • yTarget +
        ∑ y ∈ rMain.1.1.agY.erase yTarget, s.h₂Other (y, rMain.1.1.agY) • y =
        publicKeyAggregation P d H₂ rMain.1.1.agY := by
      rw [publicKeyAggregation_erase_add P d H₂ hmem]
      congr 1
      · simp [H₂, yTarget]
      · refine Finset.sum_congr rfl fun y hy => ?_
        simp [H₂, yTarget, combineH₂_of_ne (Finset.ne_of_mem_erase hy)]
    congr 1
    rw [hya]
    simp [hmem]
  · simp [OracleComp.interpret_pure, PMF.monad_pure_eq_pure, hmem]

/-- Counting-uniform evaluation of `idealForkProgram` agrees with memoized evaluation of
`idealForkUncached`. -/
private theorem countingUniform_idealForkProgram_eq_memoize {M : Type} [DecidableEq M]
    (P : PairingGroupFamily) (d : P.G₀.Desc) {n q₁ q₂ ϱ : ℕ}
    {F : UnforgeForger P d M n} (hF : F.CallBounded q₁ q₂ ϱ)
    (β : ZMod (P.G₀.order d))
    (s : UnforgeForkSeed P d M n q₁ ϱ F) :
    ((OracleComp.interpret countingUniform (idealForkProgram P d F β s)).run 0).map
        (fun run => (validIndex (q₂ + ϱ + 1) run.2 run.1.1).isSome) =
      ((OracleComp.interpret (memoize (fun _ => PMF.uniformOfFintype (ZMod (P.G₀.order d))))
        (idealForkUncached P d F β s)).run []).map Prod.fst := by
  let Q₂ := q₂ + ϱ + 1
  let xReal : Fin n → ZMod (P.G₀.order d) := Function.update s.otherKeys s.targetStation β
  let pks : Fin n → P.G₁.Carrier d := fun i => xReal i • P.G₁.generator d
  let yTarget := β • P.G₁.generator d
  let strip₂ (c : List (Finset (P.G₁.Carrier d) × (ℕ × ZMod (P.G₀.order d)))) :
      List (Finset (P.G₁.Carrier d) × ZMod (P.G₀.order d)) :=
    c.map fun e => (e.1, e.2.2)
  have hdedup_step : ∀ (agY : Finset (P.G₁.Carrier d))
      (c₂ : List (Finset (P.G₁.Carrier d) × (ℕ × ZMod (P.G₀.order d)))),
      (∀ k idx v, (k, (idx, v)) ∈ c₂ → idx < c₂.length) →
      (∀ k p, c₂.lookup k = some p → (k, p) ∈ c₂) →
      ((OracleComp.interpret countingUniform (dedupQuery agY c₂)).run c₂.length).map
          (fun ((p, c₂'), _) => (p.2, strip₂ c₂')) =
        (memoize (fun _ => PMF.uniformOfFintype (ZMod (P.G₀.order d))) agY).run (strip₂ c₂) ∧
      ∀ res ∈ ((OracleComp.interpret countingUniform (dedupQuery agY c₂)).run c₂.length).support,
        res.2 = res.1.2.length ∧ res.1.1.1 < res.2 ∧
        (∀ k idx v, (k, (idx, v)) ∈ res.1.2 → idx < res.1.2.length) ∧
        (∀ k p, res.1.2.lookup k = some p → (k, p) ∈ res.1.2) ∧
        res.2 ≤ c₂.length + 1 := by
    intro agY c₂ hlt_c hlook_c
    have hlook_strip := list_lookup_map_snd_snd c₂ agY
    dsimp only [strip₂]
    cases hc : c₂.lookup agY with
    | some p =>
      rw [hc] at hlook_strip
      rw [dedupQuery_of_lookup_some hc]
      constructor
      · change _ = memoize (fun _ => PMF.uniformOfFintype (ZMod (P.G₀.order d))) agY (strip₂ c₂)
        rw [memoize_of_some _ _ _ _ hlook_strip]
        simp [interp_norm, pmf_norm]
      · intro res hres
        simp only [OracleComp.interpret_pure, StateT.run_pure, PMF.monad_pure_eq_pure,
          PMF.mem_support_pure_iff] at hres
        subst hres
        exact ⟨rfl, hlt_c agY p.1 p.2 (hlook_c agY p hc), hlt_c, hlook_c, Nat.le_succ _⟩
    | none =>
      rw [hc] at hlook_strip
      rw [dedupQuery_of_lookup_none hc]
      have hrun_none :
          (OracleComp.interpret countingUniform
            (OracleComp.query (spec := fun _ : Finset (P.G₁.Carrier d) =>
              ZMod (P.G₀.order d)) agY >>= fun v =>
                pure ((c₂.length, v), (agY, (c₂.length, v)) :: c₂))).run c₂.length =
          (PMF.uniformOfFintype (ZMod (P.G₀.order d))).map fun v =>
            (((c₂.length, v), (agY, (c₂.length, v)) :: c₂), c₂.length + 1) := by
        simp only [OracleComp.interpret_bind, OracleComp.interpret_query, OracleComp.interpret_pure,
          StateT.run_bind, StateT.run_pure, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
        change ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).map (·, c₂.length + 1)).bind
          (fun p => PMF.pure (((c₂.length, p.1), (agY, (c₂.length, p.1)) :: c₂), p.2)) = _
        rw [PMF.bind_map]
        rfl
      constructor
      · change _ = memoize (fun _ => PMF.uniformOfFintype (ZMod (P.G₀.order d))) agY (strip₂ c₂)
        rw [memoize_of_none _ _ _ hlook_strip, hrun_none, PMF.map_comp]
        rfl
      · intro res hres
        rw [hrun_none, PMF.mem_support_map_iff] at hres
        obtain ⟨v, _, rfl⟩ := hres
        refine ⟨by simp, by simp, ?_, ?_, by simp⟩
        · intro k idx u hm
          rcases List.mem_cons.mp hm with heq | ht
          · rcases Prod.mk.inj heq with ⟨rfl, hp⟩
            rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
            simp
          · exact Nat.lt_succ_of_lt (hlt_c k idx u ht)
        · intro k p hlk
          simp only [List.lookup_cons] at hlk
          by_cases hke : k = agY
          · subst hke
            simp only [beq_self_eq_true, Option.some.injEq] at hlk
            rw [← hlk]; exact List.mem_cons_self
          · simp only [beq_eq_false_iff_ne.mpr hke] at hlk
            exact List.mem_cons_of_mem _ (hlook_c k p hlk)
  have hmain_sim : ∀ {α : Type} (p : OracleComp (UnforgeSpec P d M n) α)
      {a b : ℕ} (ha : p.IsCostBounded (h₂Cost P d M n) a)
      (hb : p.IsCostBounded (signCost P d M n) b)
      (st : SimState P d M n),
      (∀ k idx v, (k, (idx, v)) ∈ st.cache₂ → idx < st.cache₂.length) →
      (∀ k u, st.cache₂.lookup k = some u → (k, u) ∈ st.cache₂) →
      ∀ (f : α → SimState P d M n → ℕ → PMF Bool)
        (g : α → (List ((Pseudonym P d × M) × (ℕ × P.G₀.Carrier d)) ×
          List (Fin n × Pseudonym P d × M)) →
          List (Finset (P.G₁.Carrier d) × ZMod (P.G₀.order d)) → PMF Bool),
      (∀ r st' cnt, cnt = st'.cache₂.length → cnt ≤ st.cache₂.length + a + b →
        (∀ k idx v, (k, (idx, v)) ∈ st'.cache₂ → idx < st'.cache₂.length) →
        (∀ k u, st'.cache₂.lookup k = some u → (k, u) ∈ st'.cache₂) →
        f r st' cnt = g r (st'.cache₁, st'.signedLog) (strip₂ st'.cache₂)) →
      ((OracleComp.interpret countingUniform
          ((OracleComp.interpret (idealForkHandler P d F β s) p).run st)).run st.cache₂.length).bind
          (fun x => f x.1.1 x.1.2 x.2) =
        ((OracleComp.interpret (memoize (fun _ => PMF.uniformOfFintype (ZMod (P.G₀.order d))))
          ((OracleComp.interpret (idealForkUncachedHandler P d F β s) p).run
            (st.cache₁, st.signedLog))).run (strip₂ st.cache₂)).bind
          (fun x => g x.1.1 x.1.2 x.2) := by
    intro α p
    induction p using OracleComp.induction with
    | pure r =>
      intro a b _ _ st hlt hlk f g hfg
      simp only [OracleComp.interpret_pure, StateT.run_pure, PMF.monad_pure_eq_pure, PMF.pure_bind]
      exact hfg r st st.cache₂.length rfl (by omega) hlt hlk
    | query_bind q cont ih =>
      intro a b ha hb st hlt hlk f g hfg
      rw [PFunctor.FreeM.bind_eq_bind] at ha hb ⊢
      obtain ⟨ha0, hac⟩ := OracleComp.IsCostBounded.liftBind_iff.mp ha
      obtain ⟨hb0, hbc⟩ := OracleComp.IsCostBounded.liftBind_iff.mp hb
      simp only [OracleComp.interpret_bind, OracleComp.interpret_query, StateT.run_bind,
        PMF.monad_bind_eq_bind, PMF.bind_bind]
      cases q with
      | h₁ ps m =>
        let p1 := stepH₁Det P d (seedVals s) (ps, m) st.cache₁
        have hL : (idealForkHandler P d F β s (.h₁ ps m)).run st =
            pure (p1.1.2, { st with cache₁ := p1.2 }) := rfl
        have hR : (idealForkUncachedHandler P d F β s (.h₁ ps m)).run (st.cache₁, st.signedLog) =
            pure (p1.1.2, (p1.2, st.signedLog)) := rfl
        rw [hL, hR]
        simp only [OracleComp.interpret_pure, StateT.run_pure, PMF.monad_pure_eq_pure,
          PMF.pure_bind]
        exact ih p1.1.2 (hac p1.1.2) (hbc p1.1.2) { st with cache₁ := p1.2 } hlt hlk f g
          fun r st' cnt hcnt hle hlt' hlk' =>
            hfg r st' cnt hcnt (by simp only [h₂Cost_h₁, signCost_h₁] at *; omega) hlt' hlk'
      | h₂ y agY =>
        have ha1 : 1 ≤ a := ha0
        by_cases hy : y = β • P.G₁.generator d
        · have hL : (idealForkHandler P d F β s (.h₂ y agY)).run st =
              (dedupQuery agY st.cache₂ >>= fun (p, c₂') =>
                pure (p.2, { st with cache₂ := c₂' })) := by
            dsimp only [idealForkHandler, StateT.run]
            rw [hy, forkedH₂Step_self]
            simp only [bind_assoc, pure_bind]
          have hR : (idealForkUncachedHandler P d F β s (.h₂ y agY)).run
                (st.cache₁, st.signedLog) =
              (OracleComp.query (spec := fun _ : Finset (P.G₁.Carrier d) => ZMod (P.G₀.order d))
                agY >>= fun h => pure (h, (st.cache₁, st.signedLog))) := by
            dsimp only [idealForkUncachedHandler, StateT.run]
            simp only [hy, ↓reduceIte]
          rw [hL, hR]
          simp only [OracleComp.interpret_bind, OracleComp.interpret_pure,
            OracleComp.interpret_query, StateT.run_bind, StateT.run_pure,
            PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind]
          have hd := hdedup_step agY st.cache₂ hlt hlk
          have hlhs :
              ((OracleComp.interpret countingUniform (dedupQuery agY st.cache₂)).run
                st.cache₂.length).bind (fun a =>
                  ((OracleComp.interpret countingUniform
                    ((OracleComp.interpret (idealForkHandler P d F β s)
                      (cont a.1.1.2)).run { st with cache₂ := a.1.2 })).run a.2).bind
                    (fun x => f x.1.1 x.1.2 x.2)) =
              ((OracleComp.interpret countingUniform (dedupQuery agY st.cache₂)).run
                st.cache₂.length).bind (fun a =>
                  ((OracleComp.interpret (memoize (fun _ => PMF.uniformOfFintype _))
                    ((OracleComp.interpret (idealForkUncachedHandler P d F β s) (cont a.1.1.2)).run
                      (st.cache₁, st.signedLog))).run (strip₂ a.1.2)).bind
                    (fun x => g x.1.1 x.1.2 x.2)) := by
            refine PMF.bind_congr_on_support _ _ _ fun ⟨⟨p, c₂'⟩, cnt⟩ hmem => ?_
            obtain ⟨hcnt_eq, _, hlt', hlk', hle_step⟩ := hd.2 _ hmem
            dsimp only at hcnt_eq hlt' hlk' hle_step ⊢
            rw [hcnt_eq]
            exact ih p.2 (hac p.2) (hbc p.2) { st with cache₂ := c₂' } hlt' hlk' f g
              fun r st' cnt' hcnt' hle' hlt'' hlk'' =>
                hfg r st' cnt' hcnt' (by simp only [h₂Cost_h₂, signCost_h₂] at *; omega) hlt'' hlk''
          rw [hlhs, ← hd.1, PMF.bind_map]
          rfl
        · have hL : (idealForkHandler P d F β s (.h₂ y agY)).run st =
              pure (s.h₂Other (y, agY), st) := by
            dsimp only [idealForkHandler, StateT.run]
            rw [forkedH₂Step_of_ne P d hy]
            simp only [pure_bind]
          have hR : (idealForkUncachedHandler P d F β s (.h₂ y agY)).run
                (st.cache₁, st.signedLog) =
              pure (s.h₂Other (y, agY), (st.cache₁, st.signedLog)) := by
            dsimp only [idealForkUncachedHandler, StateT.run]
            simp only [hy, ↓reduceIte, pure_bind]
          rw [hL, hR]
          simp only [OracleComp.interpret_pure, StateT.run_pure, PMF.monad_pure_eq_pure,
            PMF.pure_bind]
          exact ih (s.h₂Other (y, agY)) (hac _) (hbc _) st hlt hlk f g
            fun r st' cnt hcnt hle hlt' hlk' =>
              hfg r st' cnt hcnt (by simp only [h₂Cost_h₂, signCost_h₂] at *; omega) hlt' hlk'
      | sign i agY ps m =>
        have hb1 : 1 ≤ b := hb0
        let p1 := stepH₁Det P d (seedVals s) (ps, m) st.cache₁
        by_cases hy : Function.update s.otherKeys s.targetStation β i • P.G₁.generator d =
            β • P.G₁.generator d
        · have hL : (idealForkHandler P d F β s (.sign i agY ps m)).run st =
              (dedupQuery agY st.cache₂ >>= fun (p, c₂') =>
                pure ((p.2 * xReal i) • p1.1.2,
                  ⟨p1.2, c₂', (i, ps, m) :: st.signedLog, false⟩)) := by
            dsimp only [idealForkHandler, StateT.run]
            rw [hy, forkedH₂Step_self]
            simp only [bind_assoc, pure_bind]
            rfl
          have hR : (idealForkUncachedHandler P d F β s (.sign i agY ps m)).run
                (st.cache₁, st.signedLog) =
              (OracleComp.query (spec := fun _ : Finset (P.G₁.Carrier d) => ZMod (P.G₀.order d))
                agY >>= fun h =>
                pure ((h * xReal i) • p1.1.2, (p1.2, (i, ps, m) :: st.signedLog))) := by
            dsimp only [idealForkUncachedHandler, StateT.run]
            simp only [hy, ↓reduceIte]
            rfl
          rw [hL, hR]
          simp only [OracleComp.interpret_bind, OracleComp.interpret_pure,
            OracleComp.interpret_query, StateT.run_bind, StateT.run_pure,
            PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind]
          have hd := hdedup_step agY st.cache₂ hlt hlk
          have hlhs :
              ((OracleComp.interpret countingUniform (dedupQuery agY st.cache₂)).run
                st.cache₂.length).bind (fun a =>
                  ((OracleComp.interpret countingUniform
                    ((OracleComp.interpret (idealForkHandler P d F β s)
                      (cont ((a.1.1.2 * xReal i) • p1.1.2))).run
                      ⟨p1.2, a.1.2, (i, ps, m) :: st.signedLog, false⟩)).run a.2).bind
                    (fun x => f x.1.1 x.1.2 x.2)) =
              ((OracleComp.interpret countingUniform (dedupQuery agY st.cache₂)).run
                st.cache₂.length).bind (fun a =>
                  ((OracleComp.interpret (memoize (fun _ => PMF.uniformOfFintype _))
                    ((OracleComp.interpret (idealForkUncachedHandler P d F β s)
                      (cont ((a.1.1.2 * xReal i) • p1.1.2))).run
                      (p1.2, (i, ps, m) :: st.signedLog))).run (strip₂ a.1.2)).bind
                    (fun x => g x.1.1 x.1.2 x.2)) := by
            refine PMF.bind_congr_on_support _ _ _ fun ⟨⟨p, c₂'⟩, cnt⟩ hmem => ?_
            obtain ⟨hcnt_eq, _, hlt', hlk', hle_step⟩ := hd.2 _ hmem
            dsimp only at hcnt_eq hlt' hlk' hle_step ⊢
            rw [hcnt_eq]
            exact ih ((p.2 * xReal i) • p1.1.2) (hac _) (hbc _)
              ⟨p1.2, c₂', (i, ps, m) :: st.signedLog, false⟩ hlt' hlk' f g
              fun r st' cnt' hcnt' hle' hlt'' hlk'' =>
                hfg r st' cnt' hcnt' (by simp only [h₂Cost_sign, signCost_sign] at *; omega)
                  hlt'' hlk''
          rw [hlhs, ← hd.1, PMF.bind_map]
          rfl
        · have hL : (idealForkHandler P d F β s (.sign i agY ps m)).run st =
              pure ((s.h₂Other (xReal i • P.G₁.generator d, agY) * xReal i) • p1.1.2,
                ⟨p1.2, st.cache₂, (i, ps, m) :: st.signedLog, false⟩) := by
            dsimp only [idealForkHandler, StateT.run]
            rw [forkedH₂Step_of_ne P d hy]
            simp only [pure_bind]
            rfl
          have hR : (idealForkUncachedHandler P d F β s (.sign i agY ps m)).run
                (st.cache₁, st.signedLog) =
              pure ((s.h₂Other (xReal i • P.G₁.generator d, agY) * xReal i) • p1.1.2,
                (p1.2, (i, ps, m) :: st.signedLog)) := by
            dsimp only [idealForkUncachedHandler, StateT.run]
            simp only [hy, ↓reduceIte, pure_bind]
            rfl
          rw [hL, hR]
          simp only [OracleComp.interpret_pure, StateT.run_pure, PMF.monad_pure_eq_pure,
            PMF.pure_bind]
          exact ih ((s.h₂Other (xReal i • P.G₁.generator d, agY) * xReal i) • p1.1.2)
            (hac _) (hbc _) ⟨p1.2, st.cache₂, (i, ps, m) :: st.signedLog, false⟩ hlt hlk f g
            fun r st' cnt hcnt hle hlt' hlk' =>
              hfg r st' cnt hcnt (by simp only [h₂Cost_sign, signCost_sign] at *; omega) hlt' hlk'
  dsimp only [idealForkProgram, idealForkUncached]
  simp only [OracleComp.interpret_bind, StateT.run_bind, PMF.monad_bind_eq_bind, PMF.map_bind]
  refine hmain_sim (F.forge pks s.coins) (hF.h₂_bounded pks s.coins) (hF.sign_bounded pks s.coins)
    ⟨[], [], [], false⟩ (fun _ _ _ h => nomatch h) (fun _ _ h => by simp at h)
    (fun out st' cnt =>
      ((OracleComp.interpret countingUniform
        (let (p₁Star, _) := stepH₁Det P d (seedVals s) (out.pseudonym, out.msg) st'.cache₁
         if yTarget ∈ out.agY then do
           let (p₂Star, _) ← dedupQuery out.agY st'.cache₂
           let ya := p₂Star.2 • yTarget +
             ∑ y ∈ out.agY.erase yTarget, s.h₂Other (y, out.agY) • y
           if (s.targetStation, out.pseudonym, out.msg) ∉ st'.signedLog ∧
               p₁Star.1 = s.targetH₁Idx.val ∧ verify P d out.sig p₁Star.2 ya = true then
             return (some p₂Star.1, (⟨out.sig, out.agY, p₂Star.2⟩ : ForkPayload P d))
           else return (none, (⟨0, ∅, 0⟩ : ForkPayload P d))
         else return (none, (⟨0, ∅, 0⟩ : ForkPayload P d)))).run cnt).map
        fun run => (validIndex Q₂ run.2 run.1.1).isSome)
    (fun out stU cU =>
      ((OracleComp.interpret (memoize (fun _ => PMF.uniformOfFintype (ZMod (P.G₀.order d))))
        (let (p₁Star, _) := stepH₁Det P d (seedVals s) (out.pseudonym, out.msg) stU.1
         if yTarget ∈ out.agY then do
           let hStar ← OracleComp.query out.agY
           let ya := hStar • yTarget +
             ∑ y ∈ out.agY.erase yTarget, s.h₂Other (y, out.agY) • y
           return decide ((s.targetStation, out.pseudonym, out.msg) ∉ stU.2 ∧
             p₁Star.1 = s.targetH₁Idx.val ∧ verify P d out.sig p₁Star.2 ya = true)
         else return false)).run cU).map Prod.fst)
    fun out st' cnt hcnt hle hlt' hlk' => ?_
  dsimp only at hcnt hle ⊢
  let p₁Star := (stepH₁Det P d (seedVals s) (out.pseudonym, out.msg) st'.cache₁).1
  by_cases hmem : yTarget ∈ out.agY
  · simp only [hmem, ↓reduceIte, OracleComp.interpret_bind, OracleComp.interpret_query,
      OracleComp.interpret_pure, StateT.run_bind, StateT.run_pure, PMF.monad_bind_eq_bind,
      PMF.monad_pure_eq_pure, PMF.map_bind]
    have hd := hdedup_step out.agY st'.cache₂ hlt' hlk'
    subst hcnt
    have hrew :
        ((OracleComp.interpret countingUniform (dedupQuery out.agY st'.cache₂)).run
          st'.cache₂.length).bind (fun a =>
            ((OracleComp.interpret
              (countingUniform (Query := Finset (P.G₁.Carrier d)) (H := ZMod (P.G₀.order d)))
              (if (s.targetStation, out.pseudonym, out.msg) ∉ st'.signedLog ∧
                  p₁Star.1 = s.targetH₁Idx.val ∧
                  verify P d out.sig p₁Star.2 (a.1.1.2 • yTarget +
                    ∑ y ∈ out.agY.erase yTarget, s.h₂Other (y, out.agY) • y) = true then
                pure (some a.1.1.1, (⟨out.sig, out.agY, a.1.1.2⟩ : ForkPayload P d))
              else
                pure (none, (⟨0, ∅, 0⟩ : ForkPayload P d)))).run a.2).map
              (fun run => (validIndex Q₂ run.2 run.1.1).isSome)) =
        ((OracleComp.interpret countingUniform (dedupQuery out.agY st'.cache₂)).run
          st'.cache₂.length).bind (fun ((p₂Star, _), _) =>
            let ya := p₂Star.2 • yTarget +
              ∑ y ∈ out.agY.erase yTarget, s.h₂Other (y, out.agY) • y
            PMF.pure (decide ((s.targetStation, out.pseudonym, out.msg) ∉ st'.signedLog ∧
              p₁Star.1 = s.targetH₁Idx.val ∧ verify P d out.sig p₁Star.2 ya = true))) := by
      refine PMF.bind_congr_on_support _ _ _ fun ⟨⟨p₂Star, c₂'⟩, cnt'⟩ hsup => ?_
      obtain ⟨_, hp₂_lt, _, _, hcnt'_le⟩ := hd.2 _ hsup
      dsimp only at hp₂_lt hcnt'_le
      simp only [List.length_nil, zero_add] at hle
      have hp₂_ltQ₂ : p₂Star.1 < Q₂ := by dsimp only [Q₂]; omega
      split_ifs with hc
      · simp [validIndex, hp₂_ltQ₂, hp₂_lt, hc, interp_norm, pmf_norm]
      · simp [validIndex, hc, interp_norm, pmf_norm]
    refine hrew.trans ?_
    rw [← hd.1, PMF.bind_map]
    simp only [PMF.pure_map]
    rfl
  · simp [hmem, validIndex, OracleComp.interpret_pure, StateT.run_pure, PMF.monad_pure_eq_pure]

/-- Lower bound relating `unforgeAdvantage` to the acceptance probability of `coCdhForkProgram`
under `countingUniform`:
`unforgeAdvantage / (n * (q₁ + ϱ + 1)) ≤ acc(coCdhForkProgram)`. -/
private theorem unforgeAdvantage_div_le_forkAccept {M : Type} [DecidableEq M]
    (P : PairingGroupFamily) (d : P.G₀.Desc) {n q₁ q₂ ϱ : ℕ} [NeZero n]
    {F : UnforgeForger P d M n} (hF : F.CallBounded q₁ q₂ ϱ) :
    (unforgeAdvantage P d n F : ℝ) / ((n : ℝ) * ((q₁ + ϱ + 1 : ℕ) : ℝ)) ≤
      (((fullForkSeedDist (q₁ := q₁) (ϱ := ϱ) P d F).bind fun s =>
        ((OracleComp.interpret countingUniform (coCdhForkProgram P d F s)).run 0).bind fun run =>
          PMF.pure (validIndex (q₂ + ϱ + 1) run.2 run.1.1).isSome) true).toReal := by
  let _ : Fintype (P.G₀.Carrier d) := P.fintypeG₀ d
  let _ : Fintype (P.G₁.Carrier d) := fintypeG₁ P d
  let Q₁ := q₁ + ϱ + 1
  let Q₂ := q₂ + ϱ + 1
  have hunforge_banked := unforgeGame_eq_banked P d hF
  have hp₁_lt : ∀ x coins H₂ (vals : Fin Q₁ → P.G₀.Carrier d),
      let pks := fun i => x i • P.G₁.generator d
      let res := (runWithAnswers 0 (unforgeH₁Core P d x H₂ (F.forge pks coins))
        (List.ofFn vals)).1
      res.2.1.1 < Q₁ :=
    fun x coins H₂ vals =>
      runWithAnswers_unforgeH₁Core_idx_lt P d x H₂
        (hF.h₁_bounded (fun i => x i • P.G₁.generator d) coins)
        (hF.sign_bounded (fun i => x i • P.G₁.generator d) coins) vals
  have havg :
      ((n : ℝ≥0∞) * (Q₁ : ℝ≥0∞))⁻¹ * unforgeGame P d n F true ≤
        ((PMF.uniformOfFintype (Fin n)).bind fun jStar =>
          (PMF.uniformOfFintype (Fin Q₁)).bind fun kStar =>
            (PMF.uniformOfFintype (Fin n → ZMod (P.G₀.order d))).bind fun x =>
              let pks : Fin n → P.G₁.Carrier d := fun i => x i • P.G₁.generator d
              F.coins.bind fun coins =>
                (PMF.uniformOfFintype
                    (P.G₁.Carrier d × Finset (P.G₁.Carrier d) → ZMod (P.G₀.order d))).bind
                  fun H₂ =>
                    (PMF.uniformOfFintype (Fin Q₁ → P.G₀.Carrier d)).map fun vals =>
                      let res := (runWithAnswers 0
                        (unforgeH₁Core P d x H₂ (F.forge pks coins)) (List.ofFn vals)).1
                      let out := res.1
                      let p₁Star := res.2.1
                      let log := res.2.2
                      let ya := publicKeyAggregation P d H₂ out.agY
                      decide (pks jStar ∈ out.agY ∧
                        (jStar, out.pseudonym, out.msg) ∉ log ∧
                        p₁Star.1 = kStar.val ∧
                        verify P d out.sig p₁Star.2 ya = true)) true := by
    rw [hunforge_banked]
    have hcomm :
        ((PMF.uniformOfFintype (Fin n)).bind fun jStar =>
          (PMF.uniformOfFintype (Fin Q₁)).bind fun kStar =>
            (PMF.uniformOfFintype (Fin n → ZMod (P.G₀.order d))).bind fun x =>
              F.coins.bind fun coins =>
                (PMF.uniformOfFintype
                    (P.G₁.Carrier d × Finset (P.G₁.Carrier d) → ZMod (P.G₀.order d))).bind
                  fun H₂ =>
                    (PMF.uniformOfFintype (Fin Q₁ → P.G₀.Carrier d)).map fun vals =>
                      let pks := fun i => x i • P.G₁.generator d
                      let res := (runWithAnswers 0
                        (unforgeH₁Core P d x H₂ (F.forge pks coins)) (List.ofFn vals)).1
                      decide (pks jStar ∈ res.1.agY ∧
                        (jStar, res.1.pseudonym, res.1.msg) ∉ res.2.2 ∧
                        res.2.1.1 = kStar.val ∧
                        verify P d res.1.sig res.2.1.2
                          (publicKeyAggregation P d H₂ res.1.agY) = true)) =
        (PMF.uniformOfFintype (Fin n → ZMod (P.G₀.order d))).bind fun x =>
          F.coins.bind fun coins =>
            (PMF.uniformOfFintype
                (P.G₁.Carrier d × Finset (P.G₁.Carrier d) → ZMod (P.G₀.order d))).bind fun H₂ =>
              (PMF.uniformOfFintype (Fin Q₁ → P.G₀.Carrier d)).bind fun vals =>
                (PMF.uniformOfFintype (Fin n)).bind fun jStar =>
                  (PMF.uniformOfFintype (Fin Q₁)).map fun kStar =>
                    let pks := fun i => x i • P.G₁.generator d
                    let res := (runWithAnswers 0
                      (unforgeH₁Core P d x H₂ (F.forge pks coins)) (List.ofFn vals)).1
                    decide (pks jStar ∈ res.1.agY ∧
                      (jStar, res.1.pseudonym, res.1.msg) ∉ res.2.2 ∧
                      res.2.1.1 = kStar.val ∧
                      verify P d res.1.sig res.2.1.2
                        (publicKeyAggregation P d H₂ res.1.agY) = true) := by
      simp only [PMF.map, Function.comp_def]
      rw [PMF.bind_comm (PMF.uniformOfFintype (Fin n)) (PMF.uniformOfFintype (Fin Q₁))]
      conv_lhs => arg 2; ext kStar; rw [PMF.bind_comm]
      rw [PMF.bind_comm]
      refine PMF.bind_congr_on_support _ _ _ fun x _ => ?_
      conv_lhs => arg 2; ext kStar; rw [PMF.bind_comm]
      rw [PMF.bind_comm]
      refine PMF.bind_congr_on_support _ _ _ fun coins _ => ?_
      conv_lhs => arg 2; ext kStar; rw [PMF.bind_comm]
      rw [PMF.bind_comm]
      refine PMF.bind_congr_on_support _ _ _ fun H₂ _ => ?_
      conv_lhs => arg 2; ext kStar; rw [PMF.bind_comm]
      rw [PMF.bind_comm]
      refine PMF.bind_congr_on_support _ _ _ fun vals _ => ?_
      exact PMF.bind_comm _ _ _
    rw [hcomm]
    have hmul_bind : ∀ {α β : Type} (c : ℝ≥0∞) (p : PMF α) (f g : α → PMF β) (y : β),
        (∀ a ∈ p.support, c * f a y ≤ g a y) → c * (p.bind f) y ≤ (p.bind g) y := by
      intro α β c p f g y h
      rw [PMF.bind_apply, PMF.bind_apply, ← ENNReal.tsum_mul_left]
      refine tsum_le_tsum fun a => ?_
      by_cases ha : a ∈ p.support
      · rw [← mul_assoc, mul_comm c, mul_assoc]
        exact mul_le_mul_of_nonneg_left (h a ha) zero_le
      · rw [PMF.mem_support_iff, not_not] at ha
        simp [ha]
    refine hmul_bind _ _ _ _ true fun x _ => ?_
    dsimp only
    refine hmul_bind _ _ _ _ true fun coins _ =>
      hmul_bind _ _ _ _ true fun H₂ _ => ?_
    change _ * ((PMF.uniformOfFintype (Fin Q₁ → P.G₀.Carrier d)).bind fun vals => PMF.pure _) _ ≤ _
    refine hmul_bind _ _ _ _ true fun vals _ => ?_
    set pks := fun i => x i • P.G₁.generator d
    set res := (runWithAnswers 0 (unforgeH₁Core P d x H₂ (F.forge pks coins)) (List.ofFn vals)).1
    by_cases hwin : (∃ j : Fin n, x j • P.G₁.generator d ∈ res.1.agY ∧
        (j, res.1.pseudonym, res.1.msg) ∉ res.2.2) ∧
        verify P d res.1.sig res.2.1.2 (publicKeyAggregation P d H₂ res.1.agY) = true
    · obtain ⟨⟨j₀, hj₀, hfresh₀⟩, hver⟩ := hwin
      have hlt₀ : res.2.1.1 < Q₁ := hp₁_lt x coins H₂ vals
      let k₀ : Fin Q₁ := ⟨res.2.1.1, hlt₀⟩
      have hwin_eq : decide ((∃ j : Fin n, x j • P.G₁.generator d ∈ res.1.agY ∧
          (j, res.1.pseudonym, res.1.msg) ∉ res.2.2) ∧
          verify P d res.1.sig res.2.1.2 (publicKeyAggregation P d H₂ res.1.agY) = true) = true :=
        decide_eq_true ⟨⟨j₀, hj₀, hfresh₀⟩, hver⟩
      simp only [hwin_eq, PMF.pure_apply_self, mul_one]
      rw [PMF.bind_apply]
      calc ((n : ℝ≥0∞) * (Q₁ : ℝ≥0∞))⁻¹
          = (PMF.uniformOfFintype (Fin n) j₀) *
              ((PMF.uniformOfFintype (Fin Q₁)).map fun kStar =>
                decide (x j₀ • P.G₁.generator d ∈ res.1.agY ∧
                  (j₀, res.1.pseudonym, res.1.msg) ∉ res.2.2 ∧
                  res.2.1.1 = kStar.val ∧
                  verify P d res.1.sig res.2.1.2
                    (publicKeyAggregation P d H₂ res.1.agY) = true)) true := by
            rw [PMF.map_apply, tsum_eq_single k₀]
            · simp only [PMF.uniformOfFintype_apply, Fintype.card_fin, k₀, hj₀, hfresh₀, hver,
                not_false_eq_true, and_self, decide_true, ↓reduceIte, ENNReal.mul_inv
                  (Or.inl (Nat.cast_ne_zero.mpr (NeZero.ne n)))
                  (Or.inl (ENNReal.natCast_ne_top _))]
            · intro k hk
              have hne : res.2.1.1 ≠ k.val := fun h => hk (Fin.ext h.symm)
              simp [hne]
        _ ≤ _ := le_tsum (fun a : Fin n => PMF.uniformOfFintype (Fin n) a *
            ((PMF.uniformOfFintype (Fin Q₁)).map fun kStar =>
              decide (x a • P.G₁.generator d ∈ res.1.agY ∧
                (a, res.1.pseudonym, res.1.msg) ∉ res.2.2 ∧
                res.2.1.1 = kStar.val ∧
                verify P d res.1.sig res.2.1.2
                  (publicKeyAggregation P d H₂ res.1.agY) = true)) true) j₀
    · simp only [decide_eq_false hwin, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte, mul_zero]
      exact zero_le
  have hideal_eq :
      ((PMF.uniformOfFintype (Fin n)).bind fun jStar =>
        (PMF.uniformOfFintype (Fin Q₁)).bind fun kStar =>
          (PMF.uniformOfFintype (Fin n → ZMod (P.G₀.order d))).bind fun x =>
            F.coins.bind fun coins =>
              (PMF.uniformOfFintype
                  (P.G₁.Carrier d × Finset (P.G₁.Carrier d) → ZMod (P.G₀.order d))).bind fun H₂ =>
                (PMF.uniformOfFintype (Fin Q₁ → P.G₀.Carrier d)).map fun vals =>
                  let pks := fun i => x i • P.G₁.generator d
                  let res := (runWithAnswers 0
                    (unforgeH₁Core P d x H₂ (F.forge pks coins)) (List.ofFn vals)).1
                  decide (pks jStar ∈ res.1.agY ∧
                    (jStar, res.1.pseudonym, res.1.msg) ∉ res.2.2 ∧
                    res.2.1.1 = kStar.val ∧
                    verify P d res.1.sig res.2.1.2
                      (publicKeyAggregation P d H₂ res.1.agY) = true)) =
      (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun α =>
        (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun β =>
          (unforgeSeedDist (q₁ := q₁) (ϱ := ϱ) P d F (α • P.G₀.generator d)
              (β • P.G₀.generator d) (β • P.G₁.generator d)).bind fun s =>
            ((OracleComp.interpret countingUniform (idealForkProgram P d F β s)).run 0).map
              fun run => (validIndex Q₂ run.2 run.1.1).isSome := by
    have hvals_law : ∀ kStar : Fin Q₁,
        ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun α =>
          (PMF.uniformOfFintype (Fin Q₁ → ZMod (P.G₀.order d))).map fun h₁Exps =>
            (fun idx : Fin Q₁ =>
              if idx = kStar then α • P.G₀.generator d else h₁Exps idx • P.G₀.generator d)) =
          PMF.uniformOfFintype (Fin Q₁ → P.G₀.Carrier d) := by
      intro kStar
      let eG₀ : (Fin Q₁ → ZMod (P.G₀.order d)) ≃ (Fin Q₁ → P.G₀.Carrier d) :=
        Equiv.piCongrRight fun _ => Equiv.ofBijective _ (P.G₀.smul_generator_bijective d)
      have hupd := uniformOfFintype_bind_update (ι := Fin Q₁) (α := ZMod (P.G₀.order d)) kStar
      have hmap := congrArg (PMF.map eG₀) hupd
      rw [Probability.PMF.uniformOfFintype_map_equiv eG₀] at hmap
      rw [← hmap, PMF.map_bind]
      simp only [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
      rw [PMF.bind_comm]
      refine PMF.bind_congr_on_support _ _ _ fun h₁Exps _ =>
        PMF.bind_congr_on_support _ _ _ fun α _ => congrArg PMF.pure ?_
      funext idx
      dsimp only [eG₀, Equiv.piCongrRight_apply, Equiv.ofBijective_apply]
      by_cases hidx : idx = kStar
      · subst hidx; simp
      · simp [hidx]
    have hrhs_eval : ∀ (α β : ZMod (P.G₀.order d)) (s : UnforgeForkSeed P d M n q₁ ϱ F),
        s.chalA = α • P.G₀.generator d →
        ((OracleComp.interpret countingUniform (idealForkProgram P d F β s)).run 0).map
            (fun run => (validIndex Q₂ run.2 run.1.1).isSome) =
          (PMF.uniformOfFintype (Finset (P.G₁.Carrier d) → ZMod (P.G₀.order d))).map
            fun H₂Target =>
              let xReal := Function.update s.otherKeys s.targetStation β
              let pks := fun i => xReal i • P.G₁.generator d
              let vals : Fin Q₁ → P.G₀.Carrier d := fun idx =>
                if idx = s.targetH₁Idx then α • P.G₀.generator d
                else s.h₁Exps idx • P.G₀.generator d
              let H₂ := combineH₂ (β • P.G₁.generator d) s.h₂Other H₂Target
              let res := (runWithAnswers 0
                (unforgeH₁Core P d xReal H₂ (F.forge pks s.coins)) (List.ofFn vals)).1
              decide (pks s.targetStation ∈ res.1.agY ∧
                (s.targetStation, res.1.pseudonym, res.1.msg) ∉ res.2.2 ∧
                res.2.1.1 = s.targetH₁Idx.val ∧
                verify P d res.1.sig res.2.1.2 (publicKeyAggregation P d H₂ res.1.agY) = true) := by
      intro α β s hA
      rw [countingUniform_idealForkProgram_eq_memoize P d hF β s]
      have hmemo := Cslib.RandomOracle.interpret_eq_memoize
        (fun _ : Finset (P.G₁.Carrier d) => PMF.uniformOfFintype (ZMod (P.G₀.order d)))
        (idealForkUncached P d F β s)
      rw [← hmemo, PMF.pi_uniformOfFintype]
      simp only [PMF.monad_bind_eq_bind, PMF.map, Function.comp_def]
      refine PMF.bind_congr_on_support _ _ _ fun H₂Target _ => ?_
      have hev := eval_idealForkUncached_eq_bankedH₁ P d F β s H₂Target
      rw [hev, seedVals_eq_of_chalA hA]
    symm
    have hstep_rhs :
        ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun α =>
          (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun β =>
            (unforgeSeedDist (q₁ := q₁) (ϱ := ϱ) P d F (α • P.G₀.generator d)
                (β • P.G₀.generator d) (β • P.G₁.generator d)).bind fun s =>
              ((OracleComp.interpret countingUniform (idealForkProgram P d F β s)).run 0).map
                fun run => (validIndex Q₂ run.2 run.1.1).isSome) =
        (PMF.uniformOfFintype (Fin n)).bind fun jStar =>
          (PMF.uniformOfFintype (Fin Q₁)).bind fun kStar =>
            (PMF.uniformOfFintype (Fin n → ZMod (P.G₀.order d))).bind fun otherKeys =>
              (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun β =>
                let x := Function.update otherKeys jStar β
                F.coins.bind fun coins =>
                  (PMF.uniformOfFintype
                      (P.G₁.Carrier d × Finset (P.G₁.Carrier d) → ZMod (P.G₀.order d))).bind
                    fun h₂Other =>
                      (PMF.uniformOfFintype (Finset (P.G₁.Carrier d) → ZMod (P.G₀.order d))).bind
                        fun H₂Target =>
                          let H₂ := combineH₂ (β • P.G₁.generator d) h₂Other H₂Target
                          (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun α =>
                            (PMF.uniformOfFintype (Fin Q₁ → ZMod (P.G₀.order d))).map
                              fun h₁Exps =>
                                let vals : Fin Q₁ → P.G₀.Carrier d := fun idx =>
                                  if idx = kStar then α • P.G₀.generator d
                                  else h₁Exps idx • P.G₀.generator d
                                let pks := fun i => x i • P.G₁.generator d
                                let res := (runWithAnswers 0
                                  (unforgeH₁Core P d x H₂ (F.forge pks coins))
                                  (List.ofFn vals)).1
                                decide (pks jStar ∈ res.1.agY ∧
                                  (jStar, res.1.pseudonym, res.1.msg) ∉ res.2.2 ∧
                                  res.2.1.1 = kStar.val ∧
                                  verify P d res.1.sig res.2.1.2
                                    (publicKeyAggregation P d H₂ res.1.agY) = true) := by
      simp_rw [unforgeSeedDist_bind]
      simp_rw [fun α β jStar otherKeys coins kStar h₁Exps h₂Other =>
        hrhs_eval α β ⟨α • P.G₀.generator d, β • P.G₀.generator d, β • P.G₁.generator d,
          jStar, otherKeys, coins, kStar, h₁Exps, h₂Other⟩ rfl]
      conv_lhs => arg 2; ext α; rw [PMF.bind_comm]
      rw [PMF.bind_comm]
      refine PMF.bind_congr_on_support _ _ _ fun jStar _ => ?_
      conv_lhs => arg 2; ext α; arg 2; ext β; arg 2; ext otherKeys; rw [PMF.bind_comm]
      conv_lhs => arg 2; ext α; arg 2; ext β; rw [PMF.bind_comm]
      conv_lhs => arg 2; ext α; rw [PMF.bind_comm]
      rw [PMF.bind_comm]
      refine PMF.bind_congr_on_support _ _ _ fun kStar _ => ?_
      conv_lhs => arg 2; ext α; rw [PMF.bind_comm]
      rw [PMF.bind_comm]
      refine PMF.bind_congr_on_support _ _ _ fun otherKeys _ => ?_
      rw [PMF.bind_comm]
      refine PMF.bind_congr_on_support _ _ _ fun β _ => ?_
      rw [PMF.bind_comm]
      refine PMF.bind_congr_on_support _ _ _ fun coins _ => ?_
      conv_lhs => arg 2; ext α; rw [PMF.bind_comm]
      rw [PMF.bind_comm]
      refine PMF.bind_congr_on_support _ _ _ fun h₂Other _ => ?_
      simp only [PMF.map, Function.comp_def]
      conv_lhs => arg 2; ext α; rw [PMF.bind_comm]
      rw [PMF.bind_comm]
    rw [hstep_rhs]
    refine PMF.bind_congr_on_support _ _ _ fun jStar _ =>
      PMF.bind_congr_on_support _ _ _ fun kStar _ => ?_
    let win (x : Fin n → ZMod (P.G₀.order d)) (coins : F.Coins)
        (H₂ : P.G₁.Carrier d × Finset (P.G₁.Carrier d) → ZMod (P.G₀.order d))
        (vals : Fin Q₁ → P.G₀.Carrier d) : Bool :=
      let pks := fun i => x i • P.G₁.generator d
      let res := (runWithAnswers 0 (unforgeH₁Core P d x H₂ (F.forge pks coins)) (List.ofFn vals)).1
      decide (pks jStar ∈ res.1.agY ∧ (jStar, res.1.pseudonym, res.1.msg) ∉ res.2.2 ∧
        res.2.1.1 = kStar.val ∧
        verify P d res.1.sig res.2.1.2 (publicKeyAggregation P d H₂ res.1.agY) = true)
    have h1 : ∀ otherKeys β coins h₂Other H₂Target,
        ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun α =>
          (PMF.uniformOfFintype (Fin Q₁ → ZMod (P.G₀.order d))).map fun h₁Exps =>
            win (Function.update otherKeys jStar β) coins
              (combineH₂ (β • P.G₁.generator d) h₂Other H₂Target)
              (fun idx => if idx = kStar then α • P.G₀.generator d
                else h₁Exps idx • P.G₀.generator d)) =
        (PMF.uniformOfFintype (Fin Q₁ → P.G₀.Carrier d)).map
          (win (Function.update otherKeys jStar β) coins
            (combineH₂ (β • P.G₁.generator d) h₂Other H₂Target)) := by
      intro otherKeys β coins h₂Other H₂Target
      rw [← hvals_law kStar, PMF.map_bind]
      simp only [PMF.map_comp]
      rfl
    have h2 : ∀ otherKeys β coins,
        ((PMF.uniformOfFintype
            (P.G₁.Carrier d × Finset (P.G₁.Carrier d) → ZMod (P.G₀.order d))).bind fun h₂Other =>
          (PMF.uniformOfFintype (Finset (P.G₁.Carrier d) → ZMod (P.G₀.order d))).bind
            fun H₂Target =>
              (PMF.uniformOfFintype (Fin Q₁ → P.G₀.Carrier d)).map
                (win (Function.update otherKeys jStar β) coins
                  (combineH₂ (β • P.G₁.generator d) h₂Other H₂Target))) =
        (PMF.uniformOfFintype
            (P.G₁.Carrier d × Finset (P.G₁.Carrier d) → ZMod (P.G₀.order d))).bind fun H₂ =>
          (PMF.uniformOfFintype (Fin Q₁ → P.G₀.Carrier d)).map
            (win (Function.update otherKeys jStar β) coins H₂) := by
      intro otherKeys β coins
      conv_rhs => rw [← uniformOfFintype_combineH₂ (β • P.G₁.generator d), PMF.bind_bind]
      simp only [PMF.bind_map, Function.comp_def]
    change ((PMF.uniformOfFintype _).bind fun otherKeys => (PMF.uniformOfFintype _).bind fun β =>
      F.coins.bind fun coins => (PMF.uniformOfFintype _).bind fun h₂Other =>
      (PMF.uniformOfFintype _).bind fun H₂Target => (PMF.uniformOfFintype _).bind fun α =>
      (PMF.uniformOfFintype _).map fun h₁Exps => win _ coins _ _) = _
    simp_rw [h1, h2]
    conv_rhs => rw [← uniformOfFintype_bind_update jStar, PMF.bind_bind]
    simp only [PMF.bind_map, Function.comp_def]
    rfl
  have hmono :
      ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun α =>
        (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun β =>
          (unforgeSeedDist (q₁ := q₁) (ϱ := ϱ) P d F (α • P.G₀.generator d)
              (β • P.G₀.generator d) (β • P.G₁.generator d)).bind fun s =>
            ((OracleComp.interpret countingUniform (idealForkProgram P d F β s)).run 0).map
              fun run => (validIndex Q₂ run.2 run.1.1).isSome) true ≤
      ((fullForkSeedDist (q₁ := q₁) (ϱ := ϱ) P d F).bind fun s =>
        ((OracleComp.interpret countingUniform (coCdhForkProgram P d F s)).run 0).bind fun run =>
          PMF.pure (validIndex Q₂ run.2 run.1.1).isSome) true := by
    rw [fullForkSeedDist_bind]
    refine Probability.PMF.bind_apply_mono_on_support _ _ fun α _ =>
      Probability.PMF.bind_apply_mono_on_support _ _ fun β _ =>
      Probability.PMF.bind_apply_mono_on_support _ _ fun s hs => ?_
    have hs_ab := mem_support_unforgeSeedDist_chal hs
    have hqb_sim := isQueryBounded_coCdhForkProgram P d hF s
    have hqb_ideal := isQueryBounded_idealForkProgram P d hF β s
    rw [run_interpret_countingUniform_eq 0 (idealForkProgram P d F β s) hqb_ideal 0,
      run_interpret_countingUniform_eq 0 (coCdhForkProgram P d F s) hqb_sim 0,
      PMF.map_comp, PMF.bind_map]
    change ((PMF.uniformOfFintype (Fin Q₂ → ZMod (P.G₀.order d))).map _ true) ≤
      ((PMF.uniformOfFintype (Fin Q₂ → ZMod (P.G₀.order d))).map _ true)
    simp only [PMF.map_apply]
    refine tsum_le_tsum fun h => ?_
    dsimp only [Function.comp_apply, zero_add]
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso
      apply h2
      have hvalid := h1.symm
      cases hrunI : runWithAnswers 0 (idealForkProgram P d F β s) (List.ofFn h) with
      | mk outI qsI =>
        rcases outI with ⟨posI, payI⟩
        rw [hrunI] at hvalid
        cases posI with
        | none => simp [validIndex] at hvalid
        | some idx =>
          have hsim_eq := coCdhForkProgram_eq_idealForkProgram_of_some P d hF α β s hs_ab
            (List.ofFn h) hrunI
          rw [hsim_eq]
          exact hvalid.symm
    · exact zero_le
    · exact le_rfl
  have hcomb : ((n : ℝ≥0∞) * (Q₁ : ℝ≥0∞))⁻¹ * unforgeGame P d n F true ≤
      ((fullForkSeedDist (q₁ := q₁) (ϱ := ϱ) P d F).bind fun s =>
        ((OracleComp.interpret countingUniform (coCdhForkProgram P d F s)).run 0).bind fun run =>
          PMF.pure (validIndex Q₂ run.2 run.1.1).isSome) true :=
    havg.trans (hideal_eq ▸ hmono)
  have hreal := ENNReal.toReal_mono (PMF.apply_ne_top _ _) hcomb
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast, inv_mul_eq_div] at hreal
  rw [unforgeAdvantage_coe]
  exact hreal

/-! ### Repaired Theorem 1: Multi-Signature Unforgeability from Co-CDH (§4, `main.tex:301-349`) -/

/-- **Repaired Theorem 1 (Concrete Upper Bound)** (§4, `main.tex:301-349`):
For any call-bounded PPLIST unforgeability forger `F` making at most `q₁` `H₁`-queries, `q₂`
`H₂`-queries, and `ϱ` signing queries against `n ≥ 1` honest stations over pairing parameters
`d` of prime order `q = P.G₀.order d`, with `Q₁ = q₁ + ϱ + 1` and `Q₂ = q₂ + ϱ + 1`:
`ε_forge ≤ n · Q₁ · (Q₂ / q + √(Q₂ · ε_coCDH))`,
where `ε_coCDH` is the advantage of `unforgeCoCdhReduction P d F q₁ q₂ ϱ`. -/
theorem pplist_unforgeability_concrete {M : Type} [DecidableEq M]
    (P : PairingGroupFamily) (d : P.G₀.Desc) {n q₁ q₂ ϱ : ℕ} [NeZero n]
    (F : UnforgeForger P d M n) (hF : F.CallBounded q₁ q₂ ϱ) :
    (unforgeAdvantage P d n F : ℝ) ≤
      (n : ℝ) * ((q₁ + ϱ + 1 : ℕ) : ℝ) *
        (((q₂ + ϱ + 1 : ℕ) : ℝ) / (P.G₀.order d : ℝ) +
          √(((q₂ + ϱ + 1 : ℕ) : ℝ) *
            (coCdhPMFAdvantage P d (unforgeCoCdhReduction P d F q₁ q₂ ϱ) : ℝ))) := by
  let Q₁ := q₁ + ϱ + 1
  let Q₂ := q₂ + ϱ + 1
  have hacc := unforgeAdvantage_div_le_forkAccept P d hF
  have hfork := Cslib.OracleComp.le_add_sqrt_fork (fullForkSeedDist (q₁ := q₁) (ϱ := ϱ) P d F)
    (coCdhForkProgram (q₁ := q₁) (ϱ := ϱ) P d F) (0 : ZMod (P.G₀.order d))
    (fun s => isQueryBounded_coCdhForkProgram P d hF s)
  simp only [ZMod.card, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure] at hfork
  have hcocdh := ENNReal.toReal_mono (PMF.apply_ne_top _ _)
    (fork_le_coCdhPMFAdvantage (q₁ := q₁) (q₂ := q₂) (ϱ := ϱ) P d F)
  have hsqrt :
      √((Q₂ : ℝ) * ((Forking.fork (fullForkSeedDist (q₁ := q₁) (ϱ := ϱ) P d F)
          (forkingAlgorithm 0 Q₂ (coCdhForkProgram (q₁ := q₁) (ϱ := ϱ) P d F))).map
          Option.isSome true).toReal) ≤
        √((Q₂ : ℝ) * (coCdhPMFAdvantage P d (unforgeCoCdhReduction P d F q₁ q₂ ϱ) : ℝ)) := by
    refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg Q₂))
    rw [coCdhPMFAdvantage_coe]
    exact hcocdh
  have hdiv : (unforgeAdvantage P d n F : ℝ) / ((n : ℝ) * (Q₁ : ℝ)) ≤
      (Q₂ : ℝ) / (P.G₀.order d : ℝ) +
        √((Q₂ : ℝ) * (coCdhPMFAdvantage P d (unforgeCoCdhReduction P d F q₁ q₂ ϱ) : ℝ)) :=
    hacc.trans (hfork.trans (add_le_add le_rfl hsqrt))
  have hpos : (0 : ℝ) < (n : ℝ) * (Q₁ : ℝ) :=
    mul_pos (Nat.cast_pos.mpr (NeZero.pos n)) (Nat.cast_pos.mpr (Nat.succ_pos _))
  exact (div_le_iff₀ hpos).mp hdiv |>.trans_eq (mul_comm _ _)

/-- **Repaired Theorem 1 (Quadratic Co-CDH Lower Bound)** (§4, `main.tex:302, 347`):
Direct quadratic forking-lemma lower bound on the co-CDH advantage of `unforgeCoCdhReduction`:
`(ε_forge / (n · Q₁))² / Q₂ - (ε_forge / (n · Q₁)) / q ≤ ε_coCDH`. -/
theorem pplist_unforgeability_cocdh_lower {M : Type} [DecidableEq M]
    (P : PairingGroupFamily) (d : P.G₀.Desc) {n q₁ q₂ ϱ : ℕ} [NeZero n]
    (F : UnforgeForger P d M n) (hF : F.CallBounded q₁ q₂ ϱ) :
    ((unforgeAdvantage P d n F : ℝ) / ((n : ℝ) * ((q₁ + ϱ + 1 : ℕ) : ℝ))) ^ 2 /
        ((q₂ + ϱ + 1 : ℕ) : ℝ) -
      ((unforgeAdvantage P d n F : ℝ) / ((n : ℝ) * ((q₁ + ϱ + 1 : ℕ) : ℝ))) /
        (P.G₀.order d : ℝ) ≤
      (coCdhPMFAdvantage P d (unforgeCoCdhReduction P d F q₁ q₂ ϱ) : ℝ) := by
  let Q₁ := q₁ + ϱ + 1
  let Q₂ := q₂ + ϱ + 1
  have hpos : (0 : ℝ) < (n : ℝ) * (Q₁ : ℝ) :=
    mul_pos (Nat.cast_pos.mpr (NeZero.pos n)) (Nat.cast_pos.mpr (Nat.succ_pos _))
  have hQ₂_pos : (0 : ℝ) < Q₂ := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hq_pos : (0 : ℝ) < P.G₀.order d := Nat.cast_pos.mpr (P.G₀.prime_order d).pos
  set α := (unforgeAdvantage P d n F : ℝ) / ((n : ℝ) * (Q₁ : ℝ))
  set γ := (coCdhPMFAdvantage P d (unforgeCoCdhReduction P d F q₁ q₂ ϱ) : ℝ)
  have hα_nonneg : 0 ≤ α := div_nonneg (NNReal.coe_nonneg _) hpos.le
  have hγ_nonneg : 0 ≤ γ := NNReal.coe_nonneg _
  by_cases hcase : α ≤ (Q₂ : ℝ) / (P.G₀.order d : ℝ)
  · have hsub : α ^ 2 / (Q₂ : ℝ) - α / (P.G₀.order d : ℝ) ≤ 0 := by
      have : α ^ 2 / (Q₂ : ℝ) ≤ α * ((Q₂ : ℝ) / (P.G₀.order d : ℝ)) / (Q₂ : ℝ) := by
        rw [sq]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcase hα_nonneg) hQ₂_pos.le
      have hsimp : α * ((Q₂ : ℝ) / (P.G₀.order d : ℝ)) / (Q₂ : ℝ) = α / (P.G₀.order d : ℝ) := by
        field_simp
      linarith
    exact hsub.trans hγ_nonneg
  · push Not at hcase
    have hacc := unforgeAdvantage_div_le_forkAccept P d hF
    have hsq_fork := Forking.sq_div_sub_le_fork (fullForkSeedDist (q₁ := q₁) (ϱ := ϱ) P d F)
      (forkingAlgorithm 0 Q₂ (coCdhForkProgram (q₁ := q₁) (ϱ := ϱ) P d F))
    have hacc_eq :
        ((fullForkSeedDist (q₁ := q₁) (ϱ := ϱ) P d F).bind fun s =>
          ((OracleComp.interpret countingUniform (coCdhForkProgram P d F s)).run 0).bind fun run =>
            PMF.pure (validIndex Q₂ run.2 run.1.1).isSome) =
          Forking.accept (fullForkSeedDist (q₁ := q₁) (ϱ := ϱ) P d F)
            (forkingAlgorithm 0 Q₂ (coCdhForkProgram (q₁ := q₁) (ϱ := ϱ) P d F)) := by
      simp only [Forking.accept, forkingAlgorithm, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
      refine congrArg _ (funext fun s => ?_)
      rw [run_interpret_countingUniform_eq 0 (coCdhForkProgram P d F s)
        (isQueryBounded_coCdhForkProgram P d hF s) 0, PMF.bind_map]
      simp only [zero_add]
      rfl
    rw [← hacc_eq] at hsq_fork
    simp only [ZMod.card] at hsq_fork
    set acc := (((fullForkSeedDist (q₁ := q₁) (ϱ := ϱ) P d F).bind fun s =>
      ((OracleComp.interpret countingUniform (coCdhForkProgram P d F s)).run 0).bind fun run =>
        PMF.pure (validIndex Q₂ run.2 run.1.1).isSome) true).toReal
    have hcocdh := ENNReal.toReal_mono (PMF.apply_ne_top _ _)
      (fork_le_coCdhPMFAdvantage (q₁ := q₁) (q₂ := q₂) (ϱ := ϱ) P d F)
    have hcocdh' :
        ((Forking.fork (fullForkSeedDist (q₁ := q₁) (ϱ := ϱ) P d F)
          (forkingAlgorithm 0 Q₂ (coCdhForkProgram (q₁ := q₁) (ϱ := ϱ) P d F))).map
          Option.isSome true).toReal ≤ γ := by
      rw [show γ = (coCdhPMFGame P d (unforgeCoCdhReduction P d F q₁ q₂ ϱ) true).toReal from
        coCdhPMFAdvantage_coe P d _]
      exact hcocdh
    have hmono_quad : α ^ 2 / (Q₂ : ℝ) - α / (P.G₀.order d : ℝ) ≤
        acc ^ 2 / (Q₂ : ℝ) - acc / (P.G₀.order d : ℝ) := by
      have hfactor :
          (acc ^ 2 / (Q₂ : ℝ) - acc / (P.G₀.order d : ℝ)) -
            (α ^ 2 / (Q₂ : ℝ) - α / (P.G₀.order d : ℝ)) =
          (acc - α) * ((acc + α) / (Q₂ : ℝ) - 1 / (P.G₀.order d : ℝ)) := by
        field_simp
        ring
      have h1' : 0 ≤ acc - α := sub_nonneg.mpr hacc
      have h2' : 0 ≤ (acc + α) / (Q₂ : ℝ) - 1 / (P.G₀.order d : ℝ) := by
        have hsum_ge : (Q₂ : ℝ) / (P.G₀.order d : ℝ) ≤ acc + α := by linarith
        rw [sub_nonneg, div_le_div_iff₀ hq_pos hQ₂_pos, one_mul]
        have hmul := (div_le_iff₀ hq_pos).mp hsum_ge
        linarith
      linarith [mul_nonneg h1' h2']
    exact hmono_quad.trans (hsq_fork.trans hcocdh')

/-- **Repaired Theorem 1 (Asymptotic Unforgeability)** (§4, `main.tex:301-349`):
For a family of call-bounded forgers with polynomially bounded `n, q₁, q₂, ϱ`, if the inverse
group order `(P.G₀.order (desc l))⁻¹` is negligible and the co-CDH reduction advantage is
negligible, then the PPLIST multi-signature unforgeability advantage is negligible. -/
theorem pplist_unforgeability_asymptotic {M : Type} [DecidableEq M]
    (P : PairingGroupFamily) (desc : ℕ → P.G₀.Desc)
    (n q₁ q₂ ϱ : ℕ → ℕ) [∀ l, NeZero (n l)]
    (F : ∀ l, UnforgeForger P (desc l) M (n l))
    (hF : ∀ l, (F l).CallBounded (q₁ l) (q₂ l) (ϱ l))
    (hn : PolynomiallyBounded n) (hq₁ : PolynomiallyBounded q₁)
    (hq₂ : PolynomiallyBounded q₂) (hϱ : PolynomiallyBounded ϱ)
    (hord : Negligible fun l => ((P.G₀.order (desc l) : ℝ≥0))⁻¹)
    (hcdh : Negligible fun l =>
      coCdhPMFAdvantage P (desc l) (unforgeCoCdhReduction P (desc l) (F l) (q₁ l) (q₂ l) (ϱ l))) :
    Negligible fun l => unforgeAdvantage P (desc l) (n l) (F l) := by
  have hQ₁ : PolynomiallyBounded (fun l => q₁ l + ϱ l + 1) :=
    (hq₁.add hϱ).add (PolynomiallyBounded.const 1)
  have hQ₂ : PolynomiallyBounded (fun l => q₂ l + ϱ l + 1) :=
    (hq₂.add hϱ).add (PolynomiallyBounded.const 1)
  have hnQ₁ : PolynomiallyBounded (fun l => n l * (q₁ l + ϱ l + 1)) := hn.mul hQ₁
  have hterm1 : Negligible fun l =>
      ((q₂ l + ϱ l + 1 : ℕ) : ℝ≥0) / (P.G₀.order (desc l) : ℝ≥0) := by
    simpa only [div_eq_mul_inv] using hord.polynomiallyBounded_mul hQ₂
  have hterm2 : Negligible fun l =>
      NNReal.sqrt (((q₂ l + ϱ l + 1 : ℕ) : ℝ≥0) *
        coCdhPMFAdvantage P (desc l)
          (unforgeCoCdhReduction P (desc l) (F l) (q₁ l) (q₂ l) (ϱ l))) :=
    (hcdh.polynomiallyBounded_mul hQ₂).sqrt
  have hsum : Negligible fun l =>
      ((n l * (q₁ l + ϱ l + 1) : ℕ) : ℝ≥0) *
        (((q₂ l + ϱ l + 1 : ℕ) : ℝ≥0) / (P.G₀.order (desc l) : ℝ≥0) +
          NNReal.sqrt (((q₂ l + ϱ l + 1 : ℕ) : ℝ≥0) *
            coCdhPMFAdvantage P (desc l)
              (unforgeCoCdhReduction P (desc l) (F l) (q₁ l) (q₂ l) (ϱ l)))) :=
    (hterm1.add hterm2).polynomiallyBounded_mul hnQ₁
  refine negligible_of_le hsum fun l => ?_
  rw [← NNReal.coe_le_coe]
  have hsqrt_coe : ∀ r : ℝ≥0, ((NNReal.sqrt r : ℝ≥0) : ℝ) = √(r : ℝ) := fun r => by
    rw [← Real.sqrt_sq (NNReal.coe_nonneg (NNReal.sqrt r)), ← NNReal.coe_pow, NNReal.sq_sqrt]
  simpa only [NNReal.coe_mul, NNReal.coe_add, NNReal.coe_div, NNReal.coe_natCast,
    hsqrt_coe, Nat.cast_mul] using pplist_unforgeability_concrete P (desc l) (F l) (hF l)

end Papers.arxiv_2109_05216
