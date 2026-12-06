module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Changyong Hu, Vijay K. Garg, "Minimal Envy
   Matchings in the Hospitals/Residents Problem with Lower Quotas", arXiv:2110.15559,
   https://arxiv.org/abs/2110.15559. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_15559.WordRAMOdometer
public import CslibFrontier.Computability.WordRAM.Time

import CslibFrontier.Computability.WordRAM.Realization.Program.Standard
import CslibFrontier.Tactic.Realize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact Exponential-Time Word-RAM Algorithm for Min-EP HRLQ (Theorem 2, Section 3.1)

Implements the exact `O(|E|^{t+1})`-time algorithm of Hu & Garg (`main.tex:241-252`, Theorem 2)
as a single uniform flat program over `Cslib.WordRAM.Basis.exact`.

## Main definitions

- `Papers.arxiv_2110_15559.extractMatchingMem`: decodes `matchRes[0 .. m-1]` directly from final
  Word-RAM memory `mem : ℕ → ℕ`.
- `Papers.arxiv_2110_15559.minEPHRLQProg`: top-level `Memory.Prog ℕ` solver for Min-EP HRLQ.

## Main results

- `Papers.arxiv_2110_15559.minEPHRLQProg_spec`: correctness, optimality, and `memoryCost` bound.
- `Papers.arxiv_2110_15559.minEPHRLQProg_realizes`: exact-basis Word-RAM realization certificate.
- `Papers.arxiv_2110_15559.validHistory_minEPHRLQProg`: memory-safety history validity.
- `Papers.arxiv_2110_15559.exists_minEPHRLQ_wordRAM_program`: uniform Word-RAM decision &
  search theorem for all HRLQ instances.
- `Papers.arxiv_2110_15559.theorem_minEP_exact_algorithm_time`: **Theorem 2**
  (`main.tex:244-246`), showing `O(|E|^{t+1})` exact Word-RAM time for Min-EP HRLQ.
-/

public section

namespace Papers.arxiv_2110_15559

open Cslib.Algorithms.Lean.StableMatching
open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

attribute [local client_simps] StateTransitionSpec.clientState
  runClient_read runClient_write runClient_allocDirty runClient_ite
  StateTransitionSpec.clientState_map

/-! ### 1. Output Decoding and Top-Level Program -/

/-- Decode `matchRes[0 .. m-1]` directly from a Word-RAM memory map `mem : ℕ → ℕ`. -/
@[expose] def extractMatchingMem (m n E : ℕ) (mem : ℕ → ℕ) : ManyToOneMatching m n where
  hospital r :=
    let h := mem (matchResBase m n E + r.1)
    if hh : h < n then some ⟨h, hh⟩ else none

/-- `extractMatchingMem` agrees with `extractMatching` on any `Memory.State`. -/
theorem extractMatchingMem_eq {m n : ℕ} (E : ℕ) (s : Memory.State) :
    extractMatchingMem m n E s.mem = extractMatching (m := m) (n := n) E s := by
  ext r
  rw [extractMatching_hospital]
  rfl

/-- Outer loop step over deletion sizes `k = 1 .. E` (`state = ((k, active), found)`). -/
@[expose] def outerMinEPStep : ((ℕ × ℕ) × ℕ) × ((ℕ × ℕ) × ℕ) → Memory.Prog ((ℕ × ℕ) × ℕ)
  | (((m, n), E), ((k, _), _)) => do
    let _ ← Memory.read 0
    let ok ← trySizeKProg (((m, n), E), k)
    if ok = 1 then
      pure ((k, 0), 1)
    else if k < E then
      pure ((k + 1, 1), 0)
    else
      pure ((k + 1, 0), 0)

/-- Top-level exact-basis Word-RAM solver for **Min-EP HRLQ** (`main.tex:241-252`, Theorem 2).
Returns `1` iff the encoded HRLQ instance `I` is feasible, in which case `matchRes[0 .. m-1]` holds
a Min-EP optimal matching of `I`. -/
@[expose] def minEPHRLQProg (_ : Unit) : Memory.Prog ℕ := do
  let m ← Memory.read 1
  let n ← Memory.read 2
  let E ← Memory.read 3
  let _ ← Memory.allocDirty (hrlqScratch m n E)
  annotateProg ((m, n), E)
  hrlqFillRange ((deletedBase m n E, 0), E)
  let ok0 ← yokoiDAProg ((m, n), E)
  if ok0 = 1 then
    pure 1
  else if E = 0 then
    pure 0
  else
    let res ← boundedWhile (fun (_ : (ℕ × ℕ) × ℕ) (st : (ℕ × ℕ) × ℕ) ↦ 0 < st.1.2)
      outerMinEPStep ((m, n), E) E ((1, 1), 0)
    pure res.2

/-! ### 2. Functional Specification and Cost Bound -/

/-- Minimal linear layout order chain for `WordRAMAlgorithm` proofs. -/
private structure HRLQAlgOrder (m n E : ℕ) : Prop where
  pos_in : 6 ≤ inputEnd m n E
  in_le : inputEnd m n E ≤ edgeResRankBase m n E
  er_eq : edgeResRankBase m n E + E = deletedBase m n E
  de_le : deletedBase m n E + E ≤ matchResBase m n E
  mr_le : matchResBase m n E ≤ hrlqWorkspace m n E
  sc_le : hrlqScratch m n E ≤ hrlqWorkspace m n E

private lemma hrlqAlgOrder (m n E : ℕ) : HRLQAlgOrder m n E := by
  obtain ⟨_, _, _, h_in, h_ie, _, h_ch, h_mr, h_mk, h_pt, h_hd, h_st, h_ws, h_sc⟩ :=
    hrlqDALayout m n E
  exact ⟨by omega, h_ie, rfl, by omega, by omega, h_sc⟩

private theorem whileSafe_of_rank_alg {α β : Type}
    {guard : α → β → Prop} {inst : ∀ d a, Decidable (guard d a)}
    {body : α × β → Memory.Prog β} {safe : ℕ → α × β → Memory.State → Prop}
    {w : ℕ} {d : α}
    (inv : β → Memory.State → Prop) (rank : β → Memory.State → ℕ)
    (h_zero : ∀ a s, inv a s → rank a s = 0 → ¬guard d a)
    (h_step : ∀ a s, inv a s → guard d a → 0 < rank a s →
      safe w (d, a) s ∧
      inv ((Memory.spec 0).clientResult s (body (d, a)))
          ((Memory.spec 0).clientState s (body (d, a))) ∧
      rank ((Memory.spec 0).clientResult s (body (d, a)))
          ((Memory.spec 0).clientState s (body (d, a))) < rank a s)
    {k : ℕ} {a : β} {s : Memory.State} (hinv : inv a s) (hrk : rank a s ≤ k) :
    @whileSafe α β guard inst body safe w d k a s := by
  induction k generalizing a s with
  | zero => exact h_zero a s hinv (by omega)
  | succ k ih =>
    by_cases hg : guard d a
    · have hpos : 0 < rank a s := Nat.pos_of_ne_zero (fun h0 ↦ h_zero a s hinv h0 hg)
      obtain ⟨hs, hinv', hlt⟩ := h_step a s hinv hg hpos
      simpa only [whileSafe, hg, ↓reduceIte] using ⟨hs, ih hinv' (by omega)⟩
    · simp [whileSafe, hg]

private theorem sum_pow_le_two_mul_pow {E : ℕ} (hE : 2 ≤ E) :
    ∀ t : ℕ, (∑ k ∈ Finset.Icc 1 t, E ^ k) ≤ 2 * E ^ t
  | 0 => by simp
  | t + 1 => by
    have ih := sum_pow_le_two_mul_pow hE t
    have hIcc : Finset.Icc 1 (t + 1) = insert (t + 1) (Finset.Icc 1 t) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp)]
    have hmul : 2 * E ^ t ≤ E * E ^ t := Nat.mul_le_mul_right _ hE
    rw [pow_succ']
    omega

/-- **Main Specification of `minEPHRLQProg`**:
1. Returns `1` iff `I.HasFeasibleMatching` (else `0`).
2. When `res = 1`, `extractMatching E s'` is an `I.IsMinEPMatching`.
3. When `res = 1`, `memoryCost ≤ 85 * (E + m + n + 1) * (max E 1) ^ I.minEnvyPairs`. -/
theorem minEPHRLQProg_spec {m n : ℕ} (I : HRLQInstance m n) :
    let E := I.edges.card
    let s₀ := Memory.State.init (encodeHRLQInput I)
    let res := (Memory.spec 0).clientResult s₀ (minEPHRLQProg ())
    let s' := (Memory.spec 0).clientState s₀ (minEPHRLQProg ())
    res ≤ 1 ∧
    (res = 1 ↔ I.HasFeasibleMatching) ∧
    (res = 1 →
      I.IsMinEPMatching (extractMatching E s') ∧
      memoryCost (minEPHRLQProg ()) s₀ ≤ 85 * (E + m + n + 1) * (max E 1) ^ I.minEnvyPairs) := by
  set E := I.edges.card
  obtain ⟨hA_pos, hA_in, hA_er, hA_de, hA_mr, hA_sc⟩ := hrlqAlgOrder m n E
  set s₀ := Memory.State.init (encodeHRLQInput I)
  have hL0 : InputLoaded I s₀ := inputLoaded_init I
  have hm_r : s₀.mem 1 = m := hL0.mem_m
  have hn_r : s₀.mem 2 = n := hL0.mem_n
  have hE_r : s₀.mem 3 = E := hL0.mem_E
  have hfr0 : s₀.frontier = inputEnd m n E := by
    have := (hrlqDALayout m n E).inputEnd_eq
    simp [s₀, Memory.State.init, length_encodeHRLQInput]; omega
  set sA := (Memory.spec 0).clientState s₀ (Memory.allocDirty (hrlqScratch m n E))
  have hfrA : hrlqWorkspace m n E ≤ sA.frontier := by
    unfold sA; simp only [client_simps, hfr0, hrlqWorkspace_eq]; exact le_rfl
  have hLA : InputLoaded I sA := hL0.of_agree_lt fun a ha ↦ by
    unfold sA; simp only [client_simps]
  obtain ⟨hAnn1, _, hcost_ann, _⟩ := annotateProg_spec I sA hLA hfrA
  change memoryCost (annotateProg ((m, n), E)) sA ≤ 4 * m + 2 * n + 11 * E at hcost_ann
  set s1 := (Memory.spec 0).clientState sA (annotateProg ((m, n), E))
  obtain ⟨_, hf2, hp2⟩ := hrlqFillRange_spec (deletedBase m n E) 0 E s1
  set s2 := (Memory.spec 0).clientState s1 (hrlqFillRange ((deletedBase m n E, 0), E))
  have hAnn2 : Annotated I s2 := hAnn1.of_agree_lt fun a ha ↦ by
    change a < deletedBase m n E at ha
    exact hp2 a (Or.inl (by omega))
  have hdel2 : ∀ e < E, s2.mem (deletedBase m n E + e) = 0 := hf2
  have hdelEmpty : deletedEdgeSet I s2 = ∅ := by
    ext p
    rw [mem_deletedEdgeSet]
    simp only [Finset.notMem_empty, iff_false]
    rintro ⟨hrp, hpos⟩
    have hp_e : p ∈ I.edges := (I.mem_edges).2 ((I.acceptable_iff_mem_hospPref p.1 p.2).2 hrp)
    have he := edgeIdx_lt I hp_e
    change 0 < s2.mem (deletedBase m n E + edgeIdx I p) at hpos
    rw [hdel2 _ he] at hpos; omega
  obtain ⟨_, hok0_iff, hok0_mat, _, hp3, hcost_y0⟩ := yokoiDAProg_spec I s2 hAnn2
  set ok0 := (Memory.spec 0).clientResult s2 (yokoiDAProg ((m, n), E))
  set s3 := (Memory.spec 0).clientState s2 (yokoiDAProg ((m, n), E))
  change ∀ a < matchResBase m n E, s3.mem a = s2.mem a at hp3
  change memoryCost (yokoiDAProg ((m, n), E)) s2 ≤ 2 * m + 5 * n + 19 * (E + 1) at hcost_y0
  have hdel_eq : I.deleteEdges (deletedEdgeSet I s2) = I := by
    rw [hdelEmpty]; exact I.deleteEdges_empty
  have hcost_prefix : ∀ (tail : ℕ → ℕ → ℕ → ℕ → Memory.Prog ℕ),
      memoryCost (do
        let m' ← Memory.read 1
        let n' ← Memory.read 2
        let E' ← Memory.read 3
        let _ ← Memory.allocDirty (hrlqScratch m' n' E')
        annotateProg ((m', n'), E')
        hrlqFillRange ((deletedBase m' n' E', 0), E')
        let ok0' ← yokoiDAProg ((m', n'), E')
        tail m' n' E' ok0') s₀ ≤
      (6 * m + 7 * n + 31 * E + 25) + memoryCost (tail m n E ok0) s3 := by
    intro tail
    rw [memoryCost_bind', memoryCost_read]
    have hst1 : (Memory.spec 0).clientState s₀ (Memory.read 1) = s₀ := by simp only [client_simps]
    have hres1 : (Memory.spec 0).clientResult s₀ (Memory.read 1) = m := by
      simp only [client_simps, hm_r]
    rw [hst1, hres1, memoryCost_bind', memoryCost_read]
    have hst2 : (Memory.spec 0).clientState s₀ (Memory.read 2) = s₀ := by simp only [client_simps]
    have hres2 : (Memory.spec 0).clientResult s₀ (Memory.read 2) = n := by
      simp only [client_simps, hn_r]
    rw [hst2, hres2, memoryCost_bind', memoryCost_read]
    have hst3 : (Memory.spec 0).clientState s₀ (Memory.read 3) = s₀ := by simp only [client_simps]
    have hres3 : (Memory.spec 0).clientResult s₀ (Memory.read 3) = E := by
      simp only [client_simps, hE_r]
    rw [hst3, hres3, memoryCost_bind', memoryCost_allocDirty]
    change 1 + (1 + (1 + (1 + memoryCost (do
      annotateProg ((m, n), E)
      hrlqFillRange ((deletedBase m n E, 0), E)
      let ok0' ← yokoiDAProg ((m, n), E)
      tail m n E ok0') sA))) ≤ _
    rw [memoryCost_bind']
    change 1 + (1 + (1 + (1 + (memoryCost (annotateProg ((m, n), E)) sA +
      memoryCost (do
        hrlqFillRange ((deletedBase m n E, 0), E)
        let ok0' ← yokoiDAProg ((m, n), E)
        tail m n E ok0') s1)))) ≤ _
    rw [memoryCost_bind']
    have hcost_f2 := memoryCost_hrlqFillRange_le ((deletedBase m n E, 0), E) s1
    change 1 + (1 + (1 + (1 + (memoryCost (annotateProg ((m, n), E)) sA +
      (memoryCost (hrlqFillRange ((deletedBase m n E, 0), E)) s1 +
        memoryCost (do
          let ok0' ← yokoiDAProg ((m, n), E)
          tail m n E ok0') s2))))) ≤ _
    rw [memoryCost_bind']
    change 1 + (1 + (1 + (1 + (memoryCost (annotateProg ((m, n), E)) sA +
      (memoryCost (hrlqFillRange ((deletedBase m n E, 0), E)) s1 +
        (memoryCost (yokoiDAProg ((m, n), E)) s2 + memoryCost (tail m n E ok0) s3)))))) ≤ _
    omega
  by_cases h0 : ok0 = 1
  · have hM3 : I.IsFeasibleMatching (extractMatching E s3) ∧
    I.IsEnvyFree (extractMatching E s3) := by
      have := hok0_mat h0; rwa [hdel_eq] at this
    have hmin3 : I.IsMinEPMatching (extractMatching E s3) :=
      ⟨hM3.1, fun M' _ ↦ by
        rw [(I.isEnvyFree_iff_envyPairCount_eq_zero _).1 hM3.2]; exact Nat.zero_le _⟩
    have hprog_eval : (Memory.spec 0).clientResult s₀ (minEPHRLQProg ()) = 1 ∧
        (Memory.spec 0).clientState s₀ (minEPHRLQProg ()) = s3 := by
      have h0' := h0
      simp only [ok0, s2, s1, sA, client_simps] at h0'
      unfold minEPHRLQProg
      simp only [client_simps, hm_r, hn_r, hE_r, h0', ↓reduceIte]
      exact ⟨trivial, rfl⟩
    have hcost0 : memoryCost (minEPHRLQProg ()) s₀ ≤
        85 * (E + m + n + 1) * (max E 1) ^ I.minEnvyPairs := by
      have hmt : I.minEnvyPairs = 0 := by
        rw [← hmin3.envyPairCount_eq]; exact (I.isEnvyFree_iff_envyPairCount_eq_zero _).1 hM3.2
      rw [hmt, pow_zero, mul_one]
      have hcost_full : memoryCost (minEPHRLQProg ()) s₀ ≤ 6 * m + 7 * n + 31 * E + 25 := by
        have hp := hcost_prefix (fun m' n' E' ok0' ↦ if ok0' = 1 then pure 1 else if E' = 0 then
          pure 0 else do
            let res ← boundedWhile (fun (_ : (ℕ × ℕ) × ℕ) (st : (ℕ × ℕ) × ℕ) ↦ 0 < st.1.2)
              outerMinEPStep ((m', n'), E') E' ((1, 1), 0)
            pure res.2)
        have htail0 : memoryCost (if ok0 = 1 then pure 1 else if E = 0 then pure 0
          else do
            let res ← boundedWhile (fun (_ : (ℕ × ℕ) × ℕ) (st : (ℕ × ℕ) × ℕ) ↦ 0 < st.1.2)
              outerMinEPStep ((m, n), E) E ((1, 1), 0)
            pure res.2) s3 = 0 := by
          simp only [h0, ↓reduceIte, memoryCost_pure]
        change memoryCost (minEPHRLQProg ()) s₀ ≤ _ at hp
        omega
      omega
    dsimp only
    rw [hprog_eval.1, hprog_eval.2]
    exact ⟨le_rfl, ⟨fun _ ↦ ⟨extractMatching E s3, hM3.1⟩, fun _ ↦ rfl⟩,
      fun _ ↦ ⟨hmin3, hcost0⟩⟩
  · have hno_ef : ¬ ∃ M, I.IsFeasibleMatching M ∧ I.IsEnvyFree M := by
      intro hex; rw [← hdel_eq] at hex; exact h0 (hok0_iff.2 hex)
    by_cases hE0 : E = 0
    · have hinfeas : ¬ I.HasFeasibleMatching := by
        rintro ⟨M, hM⟩
        have hef : I.IsEnvyFree M :=
          (I.isEnvyFree_iff_envyPairCount_eq_zero M).2
            (Nat.eq_zero_of_le_zero
              ((Finset.card_le_card (I.envyPairs_subset_edges M)).trans (by omega)))
        exact hno_ef ⟨M, hM, hef⟩
      have hprog_eval : (Memory.spec 0).clientResult s₀ (minEPHRLQProg ()) = 0 := by
        have h0' := h0
        simp only [ok0, s2, s1, sA, client_simps] at h0'
        unfold minEPHRLQProg
        simp only [client_simps, hm_r, hn_r, hE_r, h0', ↓reduceIte]
        simp only [hE0, ↓reduceIte]
      dsimp only
      rw [hprog_eval]
      exact ⟨Nat.zero_le 1, ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h hinfeas⟩,
        fun h ↦ absurd h (by decide)⟩
    · have hE_pos : 0 < E := Nat.pos_of_ne_zero hE0
      have hAnn3 : Annotated I s3 := hAnn2.of_agree_lt fun a ha ↦ by
        change a < deletedBase m n E at ha
        exact hp3 a (by omega)
      have hdel3 : ∀ e < E, s3.mem (deletedBase m n E + e) = 0 := fun e he ↦
        (hp3 _ (by omega)).trans (hdel2 e he)
      have houter : ∀ rem (k active found : ℕ) (t : Memory.State),
          1 ≤ k → (active = 1 → k ≤ E) → (active = 1 → found = 0) →
          active ≤ 1 → found ≤ 1 →
          (if 0 < active then E + 1 - k else 0) ≤ rem →
          Annotated I t → (∀ e < E, t.mem (deletedBase m n E + e) = 0) →
          (found = 1 → I.IsMinEPMatching (extractMatching E t)) →
          (active = 1 → ∀ M, I.IsFeasibleMatching M → k ≤ I.envyPairCount M) →
          let p := boundedWhile (fun (_ : (ℕ × ℕ) × ℕ) (st : (ℕ × ℕ) × ℕ) ↦ 0 < st.1.2)
            outerMinEPStep ((m, n), E) rem ((k, active), found)
          let res := (Memory.spec 0).clientResult t p
          let t' := (Memory.spec 0).clientState t p
          res.2 ≤ 1 ∧
          (res.2 = 1 ↔ found = 1 ∨ (active = 1 ∧ I.HasFeasibleMatching)) ∧
          (res.2 = 1 → I.IsMinEPMatching (extractMatching E t')) ∧
          (active = 1 → I.HasFeasibleMatching →
            memoryCost p t ≤ (∑ j ∈ Finset.Icc k I.minEnvyPairs,
              (1 + j + E ^ j * (2 * m + 5 * n + 25 * E + 21)))) := by
        intro rem
        induction rem with
        | zero =>
          intro k active found t _ _ _ _ hf_le hrem _ _ hfound _
          have ha0 : ¬ 0 < active := by
            intro hpos; simp only [hpos, ↓reduceIte] at hrem; omega
          have ha_eq : active = 0 := by omega
          simp only [boundedWhile, client_simps, ha_eq]
          refine ⟨hf_le, by simp, hfound, fun h ↦ absurd h (by decide)⟩
        | succ rem ih =>
          intro k active found t hk_ge hk_le haf ha_le hf_le hrem hAt hdelt hfound hmin_ge
          by_cases hact : 0 < active
          · have ha1 : active = 1 := by omega
            have hf0' : found = 0 := haf ha1
            have hkE : k ≤ E := hk_le ha1
            obtain ⟨_, _, hpres_k, hdel_k, hok_mat, hok_comp, hcost_k⟩ :=
              trySizeKProg_spec I t hE_pos hkE hAt hdelt
            set ok := (Memory.spec 0).clientResult t (trySizeKProg (((m, n), E), k))
            set t1 := (Memory.spec 0).clientState t (trySizeKProg (((m, n), E), k))
            change ∀ a < deletedBase m n E, t1.mem a = t.mem a at hpres_k
            change ∀ e < E, t1.mem (deletedBase m n E + e) = 0 at hdel_k
            change memoryCost (trySizeKProg (((m, n), E), k)) t ≤
              k + E ^ k * (2 * m + 5 * n + 25 * E + 21) at hcost_k
            have hAt1 : Annotated I t1 := hAt.of_agree_lt fun a ha ↦ by
              change a < deletedBase m n E at ha
              exact hpres_k a ha
            have hstep_cost : memoryCost (outerMinEPStep (((m, n), E), ((k, active), found))) t ≤
                1 + k + E ^ k * (2 * m + 5 * n + 25 * E + 21) := by
              unfold outerMinEPStep
              rw [memoryCost_bind', memoryCost_read]
              have hst0 : (Memory.spec 0).clientState t (Memory.read 0) = t := by
                simp only [client_simps]
              rw [hst0, memoryCost_bind']
              have htail : memoryCost (if ok = 1 then pure ((k, 0), 1)
                  else if k < E then pure ((k + 1, 1), 0) else pure ((k + 1, 0), 0)) t1 = 0 := by
                split_ifs <;> exact memoryCost_pure _ t1
              change 1 + (memoryCost (trySizeKProg (((m, n), E), k)) t +
                memoryCost (if ok = 1 then pure ((k, 0), 1)
                  else if k < E then pure ((k + 1, 1), 0) else pure ((k + 1, 0), 0)) t1) ≤ _
              omega
            by_cases hok1 : ok = 1
            · obtain ⟨hMf, hMep⟩ := hok_mat hok1
              have hminM : I.IsMinEPMatching (extractMatching E t1) :=
                ⟨hMf, fun M' hM' ↦ hMep.trans (hmin_ge ha1 M' hM')⟩
              have hstep_res : (Memory.spec 0).clientResult t
                    (outerMinEPStep (((m, n), E), ((k, active), found))) = ((k, 0), 1) ∧
                  (Memory.spec 0).clientState t
                    (outerMinEPStep (((m, n), E), ((k, active), found))) = t1 := by
                have hok1' : (Memory.spec 0).clientResult t (trySizeKProg (((m, n), E), k)) = 1 :=
                  hok1
                unfold outerMinEPStep
                simp only [client_simps, hok1', ↓reduceIte]
                exact ⟨trivial, rfl⟩
              have hrec := ih k 0 1 t1 hk_ge (fun h ↦ absurd h (by decide))
                (fun h ↦ absurd h (by decide)) (Nat.zero_le 1) le_rfl (by simp)
                hAt1 hdel_k (fun _ ↦ hminM) (fun h ↦ absurd h (by decide))
              simp only [boundedWhile, hact, ↓reduceIte, client_simps, hstep_res.1, hstep_res.2]
              refine ⟨hrec.1, by simp [hrec.2.1, ha1, show I.HasFeasibleMatching from ⟨_, hMf⟩],
                hrec.2.2.1, fun _ _ ↦ ?_⟩
              have hmt_eq : I.minEnvyPairs = k :=
                le_antisymm (I.minEnvyPairs_le hMf |>.trans hMep)
                  (by rw [← hminM.envyPairCount_eq]; exact hmin_ge ha1 _ hMf)
              have hrem0 : memoryCost
                  (boundedWhile (fun (_ : (ℕ × ℕ) × ℕ) (st : (ℕ × ℕ) × ℕ) ↦ 0 < st.1.2)
                    outerMinEPStep ((m, n), E) rem ((k, 0), 1)) t1 = 0 := by
                cases rem <;> simp [boundedWhile]
              rw [hmt_eq, Finset.Icc_self, Finset.sum_singleton]
              omega
            · have hgt_k : ∀ M, I.IsFeasibleMatching M → k + 1 ≤ I.envyPairCount M := by
                intro M hM
                have hge := hmin_ge ha1 M hM
                by_contra hlt
                have heq : I.envyPairCount M = k := by omega
                have hB_sub : I.envyPairs M ⊆ I.edges := I.envyPairs_subset_edges M
                have hB_ex : ∃ M', (I.deleteEdges (I.envyPairs M)).IsFeasibleMatching M' ∧
                    (I.deleteEdges (I.envyPairs M)).IsEnvyFree M' :=
                  ⟨M, I.isFeasible_and_isEnvyFree_deleteEdges_envyPairs hM⟩
                exact hok1 (hok_comp (I.envyPairs M) hB_sub heq hB_ex)
              by_cases hk_lt : k < E
              · have hstep_res : (Memory.spec 0).clientResult t
                      (outerMinEPStep (((m, n), E), ((k, active), found))) = ((k + 1, 1), 0) ∧
                    (Memory.spec 0).clientState t
                      (outerMinEPStep (((m, n), E), ((k, active), found))) = t1 := by
                  have hok1' :
                      ¬(Memory.spec 0).clientResult t (trySizeKProg (((m, n), E), k)) = 1 := hok1
                  unfold outerMinEPStep
                  simp only [client_simps, hok1', hk_lt, ↓reduceIte]
                  exact ⟨trivial, rfl⟩
                have hrec := ih (k + 1) 1 0 t1 (by omega) (fun _ ↦ by omega) (fun _ ↦ rfl)
                  le_rfl (Nat.zero_le 1) (by
                    simp only [hact, ↓reduceIte] at hrem
                    simp only [Nat.zero_lt_one, ↓reduceIte]; omega)
                  hAt1 hdel_k (fun h ↦ absurd h (by decide)) (fun _ ↦ hgt_k)
                simp only [boundedWhile, hact, ↓reduceIte, client_simps, hstep_res.1, hstep_res.2]
                refine ⟨hrec.1, by simp [hrec.2.1, ha1, hf0'], hrec.2.2.1, fun _ hfeas ↦ ?_⟩
                obtain ⟨Mopt, hMopt⟩ := I.exists_isMinEPMatching hfeas
                have hmt_ge : k + 1 ≤ I.minEnvyPairs := by
                  rw [← hMopt.envyPairCount_eq]; exact hgt_k Mopt hMopt.1
                have hIcc : Finset.Icc k I.minEnvyPairs =
                    insert k (Finset.Icc (k + 1) I.minEnvyPairs) := by
                  ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
                rw [hIcc, Finset.sum_insert (by simp)]
                have hrec_c := hrec.2.2.2 rfl hfeas
                omega
              · have hinfeas : ¬ I.HasFeasibleMatching := by
                  rintro ⟨M, hM⟩
                  have h1 := hgt_k M hM
                  have h2 : I.envyPairCount M ≤ E :=
                    Finset.card_le_card (I.envyPairs_subset_edges M)
                  omega
                have hstep_res : (Memory.spec 0).clientResult t
                      (outerMinEPStep (((m, n), E), ((k, active), found))) = ((k + 1, 0), 0) ∧
                    (Memory.spec 0).clientState t
                      (outerMinEPStep (((m, n), E), ((k, active), found))) = t1 := by
                  have hok1' :
                      ¬(Memory.spec 0).clientResult t (trySizeKProg (((m, n), E), k)) = 1 := hok1
                  unfold outerMinEPStep
                  simp only [client_simps, hok1', hk_lt, ↓reduceIte]
                  exact ⟨trivial, rfl⟩
                have hrec := ih (k + 1) 0 0 t1 (by omega) (fun h ↦ absurd h (by decide))
                  (fun h ↦ absurd h (by decide)) (Nat.zero_le 1) (Nat.zero_le 1) (by simp)
                  hAt1 hdel_k (fun h ↦ absurd h (by decide)) (fun h ↦ absurd h (by decide))
                simp only [boundedWhile, hact, ↓reduceIte, client_simps, hstep_res.1, hstep_res.2]
                exact ⟨hrec.1, by simp [hrec.2.1, ha1, hf0', hinfeas], hrec.2.2.1,
                  fun _ hfeas ↦ absurd hfeas hinfeas⟩
          · have ha0 : active = 0 := by omega
            simp only [boundedWhile, client_simps, ha0]
            exact ⟨hf_le, by simp, hfound, fun h ↦ absurd h (by decide)⟩
      have hge1 : ∀ M, I.IsFeasibleMatching M → 1 ≤ I.envyPairCount M := by
        intro M hM
        by_contra hlt
        have hz : I.envyPairCount M = 0 := by omega
        exact hno_ef ⟨M, hM, (I.isEnvyFree_iff_envyPairCount_eq_zero M).2 hz⟩
      have hout := houter E 1 1 0 s3 le_rfl (fun _ ↦ hE_pos) (fun _ ↦ rfl) le_rfl (Nat.zero_le 1)
        (by simp) hAnn3 hdel3 (fun h ↦ absurd h (by decide)) (fun _ ↦ hge1)
      have hprog_eval : (Memory.spec 0).clientResult s₀ (minEPHRLQProg ()) =
            ((Memory.spec 0).clientResult s3
              (boundedWhile (fun (_ : (ℕ × ℕ) × ℕ) (st : (ℕ × ℕ) × ℕ) ↦ 0 < st.1.2)
                outerMinEPStep ((m, n), E) E ((1, 1), 0))).2 ∧
          (Memory.spec 0).clientState s₀ (minEPHRLQProg ()) =
            (Memory.spec 0).clientState s3
              (boundedWhile (fun (_ : (ℕ × ℕ) × ℕ) (st : (ℕ × ℕ) × ℕ) ↦ 0 < st.1.2)
                outerMinEPStep ((m, n), E) E ((1, 1), 0)) := by
        have h0' := h0
        simp only [ok0, s2, s1, sA, client_simps] at h0'
        unfold minEPHRLQProg
        simp only [client_simps, hm_r, hn_r, hE_r, h0', hE0, ↓reduceIte]
        exact ⟨rfl, rfl⟩
      dsimp only
      rw [hprog_eval.1, hprog_eval.2]
      refine ⟨hout.1, by simpa using hout.2.1, fun h1 ↦ ⟨hout.2.2.1 h1, ?_⟩⟩
      have hfeas : I.HasFeasibleMatching := (by simpa using hout.2.1 : _ ↔ _).1 h1
      obtain ⟨Mopt, hMopt⟩ := I.exists_isMinEPMatching hfeas
      have hE_ge2 : 2 ≤ E := by
        have hpos : 0 < I.envyPairCount Mopt := by
          have := hge1 Mopt hMopt.1; omega
        obtain ⟨⟨r, h⟩, hp⟩ := Finset.card_pos.1 hpos
        exact I.two_le_edges_card_of_envyPair hMopt.1.1 ((I.mem_envyPairs).1 hp)
      have hloop_cost := hout.2.2.2 rfl hfeas
      have hsum_bound : (∑ j ∈ Finset.Icc 1 I.minEnvyPairs,
            (1 + j + E ^ j * (2 * m + 5 * n + 25 * E + 21))) ≤
          54 * (E + m + n + 1) * E ^ I.minEnvyPairs := by
        calc ∑ j ∈ Finset.Icc 1 I.minEnvyPairs,
              (1 + j + E ^ j * (2 * m + 5 * n + 25 * E + 21))
            ≤ ∑ j ∈ Finset.Icc 1 I.minEnvyPairs, (27 * (E + m + n + 1) * E ^ j) := by
              refine Finset.sum_le_sum fun j hj ↦ ?_
              have hj_le_E : j ≤ E := by
                have ht_le : I.minEnvyPairs ≤ E := by
                  rw [← hMopt.envyPairCount_eq]
                  exact Finset.card_le_card (I.envyPairs_subset_edges Mopt)
                exact (Finset.mem_Icc.1 hj).2.trans ht_le
              have h1_le_Ej : 1 ≤ E ^ j := Nat.one_le_pow j E hE_pos
              have hterm1 : 1 + j ≤ 2 * (E + m + n + 1) * E ^ j :=
                calc 1 + j ≤ 2 * (E + m + n + 1) := by omega
                  _ = 2 * (E + m + n + 1) * 1 := (Nat.mul_one _).symm
                  _ ≤ 2 * (E + m + n + 1) * E ^ j := Nat.mul_le_mul_left _ h1_le_Ej
              have hterm2 : E ^ j * (2 * m + 5 * n + 25 * E + 21) ≤
                  25 * (E + m + n + 1) * E ^ j := by
                rw [Nat.mul_comm (E ^ j)]
                exact Nat.mul_le_mul_right (E ^ j) (by omega)
              have hsum27 : 2 * (E + m + n + 1) * E ^ j + 25 * (E + m + n + 1) * E ^ j =
                  27 * (E + m + n + 1) * E ^ j := by ring
              omega
          _ = 27 * (E + m + n + 1) * ∑ j ∈ Finset.Icc 1 I.minEnvyPairs, E ^ j := by
              rw [← Finset.mul_sum]
          _ ≤ 27 * (E + m + n + 1) * (2 * E ^ I.minEnvyPairs) :=
              Nat.mul_le_mul_left _ (sum_pow_le_two_mul_pow hE_ge2 I.minEnvyPairs)
          _ = 54 * (E + m + n + 1) * E ^ I.minEnvyPairs := by ring
      have hcost_total : memoryCost (minEPHRLQProg ()) s₀ ≤
          (6 * m + 7 * n + 31 * E + 25) + 54 * (E + m + n + 1) * E ^ I.minEnvyPairs := by
        have hp := hcost_prefix (fun m' n' E' ok0' ↦ if ok0' = 1 then pure 1 else if E' = 0 then
          pure 0 else do
            let res ← boundedWhile (fun (_ : (ℕ × ℕ) × ℕ) (st : (ℕ × ℕ) × ℕ) ↦ 0 < st.1.2)
              outerMinEPStep ((m', n'), E') E' ((1, 1), 0)
            pure res.2)
        have htail1 : memoryCost (if ok0 = 1 then pure 1 else if E = 0 then pure 0
          else do
            let res ← boundedWhile (fun (_ : (ℕ × ℕ) × ℕ) (st : (ℕ × ℕ) × ℕ) ↦ 0 < st.1.2)
              outerMinEPStep ((m, n), E) E ((1, 1), 0)
            pure res.2) s3 ≤ 54 * (E + m + n + 1) * E ^ I.minEnvyPairs := by
          simp only [h0, hE0, ↓reduceIte]
          rw [memoryCost_bind']
          have hpure := (memoryCost_pure
            ((Memory.spec 0).clientResult s3
              (boundedWhile (fun (_ : (ℕ × ℕ) × ℕ) (st : (ℕ × ℕ) × ℕ) ↦ 0 < st.1.2)
                outerMinEPStep ((m, n), E) E ((1, 1), 0))).2
            ((Memory.spec 0).clientState s3
              (boundedWhile (fun (_ : (ℕ × ℕ) × ℕ) (st : (ℕ × ℕ) × ℕ) ↦ 0 < st.1.2)
                outerMinEPStep ((m, n), E) E ((1, 1), 0)))).le
          omega
        change memoryCost (minEPHRLQProg ()) s₀ ≤ _ at hp
        omega
      have hmaxE : max E 1 = E := Nat.max_eq_left hE_pos
      rw [hmaxE]
      have hpow_ge1 : 1 ≤ E ^ I.minEnvyPairs := Nat.one_le_pow _ _ hE_pos
      have hpre1 : 6 * m + 7 * n + 31 * E + 25 ≤ 31 * (E + m + n + 1) := by omega
      have hpre2 : 31 * (E + m + n + 1) ≤ 31 * (E + m + n + 1) * E ^ I.minEnvyPairs := by
        simpa using Nat.mul_le_mul_left (31 * (E + m + n + 1)) hpow_ge1
      have hsum85 : 31 * (E + m + n + 1) * E ^ I.minEnvyPairs +
          54 * (E + m + n + 1) * E ^ I.minEnvyPairs =
          85 * (E + m + n + 1) * E ^ I.minEnvyPairs := by ring
      omega

/-! ### 3. Realization and History Validity of `minEPHRLQProg` -/

private theorem outerMinEPStep_realizes :
    Realizes .exact outerMinEPStep (WordEncoding.encode (α := ((ℕ × ℕ) × ℕ) × ((ℕ × ℕ) × ℕ)))
      (WordEncoding.encode (α := (ℕ × ℕ) × ℕ))
      (fun w d s ↦
        let m := d.1.1.1; let n := d.1.1.2; let E := d.1.2; let k := d.2.1.1
        ∃ (I : HRLQInstance m n), I.edges.card = E ∧ 0 < E ∧ 1 ≤ k ∧ k ≤ E ∧
          Fits w (hrlqWordBound I) ∧ Annotated I s)
      (fun _ _ ↦ 0) := by
  unfold outerMinEPStep
  realize [trySizeKProg_realizes]
  all_goals
    rcases d with ⟨⟨⟨m, n⟩, E⟩, ⟨⟨k, active⟩, found⟩⟩
    dsimp only at *
    rcases h with ⟨I, hE, hEpos, hk1, hkE, hw, hA⟩
    subst hE
    have hw_ws : Fits w (hrlqWorkspace m n I.edges.card) := hw.of_le (Nat.le_max_left _ _)
    obtain ⟨hA_pos, hA_in, hA_er, hA_de, hA_mr, hA_sc⟩ := hrlqAlgOrder m n I.edges.card
    try exact hw_ws.of_le (by omega)
  · exact ⟨I, rfl, hEpos, hkE, hw, hA⟩

/-- Exact-basis Word-RAM realization certificate for `minEPHRLQProg`. -/
theorem minEPHRLQProg_realizes :
    Realizes .exact minEPHRLQProg (WordEncoding.encode (α := Unit))
      (WordEncoding.encode (α := ℕ))
      (fun w _ s ↦
        ∃ (I : HRLQInstance (s.mem 1) (s.mem 2)),
          I.edges.card = s.mem 3 ∧
          s.frontier = inputEnd (s.mem 1) (s.mem 2) (s.mem 3) ∧
          Fits w (hrlqWordBound I) ∧
          InputLoaded I s)
      (fun _ _ ↦ 0) := by
  unfold minEPHRLQProg
  realize [annotateProg_realizes, hrlqFillRange_realizes, yokoiDAProg_realizes,
    outerMinEPStep_realizes]
  all_goals
    rcases h with ⟨I, hE, hfr, hw, hL⟩
    have hw_ws : Fits w (hrlqWorkspace (s.mem 1) (s.mem 2) (s.mem 3)) := by
      rw [← hE]; exact hw.of_le (Nat.le_max_left _ _)
    obtain ⟨hA_pos, hA_in, hA_er, hA_de, hA_mr, hA_sc⟩ :=
      hrlqAlgOrder (s.mem 1) (s.mem 2) (s.mem 3)
    try exact hw_ws.of_le (by omega)
  · simpa [hE, hospOffVal_zero] using hL.mem_hospOff 0 (Nat.zero_le _)
  · simpa [hE, hospOffVal_last] using hL.mem_hospOff (s.mem 2) le_rfl
  · intro h hh
    let hf : Fin (s.mem 2) := ⟨h, hh⟩
    have h1 := hL.mem_hospOff h (le_of_lt hh)
    have h2 := hL.mem_hospOff (h + 1) (Nat.add_one_le_iff.2 hh)
    have h3 : hospOffVal I (h + 1) = hospOffVal I h + (I.hospPref hf).length := hospOffVal_succ I hf
    have h4 := hospOffVal_mono I (Nat.add_one_le_iff.2 hh) le_rfl
    rw [hospOffVal_last] at h4
    rw [← hE, h1, show hospOffBase (s.mem 1) (s.mem 2) I.edges.card + h + 1 =
      hospOffBase (s.mem 1) (s.mem 2) I.edges.card + (h + 1) by omega, h2]
    exact ⟨by omega, h4⟩
  · intro e he
    rw [← hE] at he ⊢
    obtain ⟨h, ⟨h1, h2⟩, _⟩ := exists_unique_hosp_of_edge I he
    have hj : e - hospOffVal I h.1 < (I.hospPref h).length := by
      have := hospOffVal_succ I h; omega
    have hEq : hospOffVal I h.1 + (e - hospOffVal I h.1) = e := by omega
    have hma := hL.mem_hospAdj h (e - hospOffVal I h.1) hj
    rw [Nat.add_assoc, hEq] at hma
    rw [hma]; exact ((I.hospPref h)[e - hospOffVal I h.1]'hj).2
  · intro r hr
    let rf : Fin (s.mem 1) := ⟨r, hr⟩
    have h1 := hL.mem_resOff r (le_of_lt hr)
    have h2 := hL.mem_resOff (r + 1) (Nat.add_one_le_iff.2 hr)
    have h3 : resOffVal I (r + 1) = resOffVal I r + (I.resPref rf).length := resOffVal_succ I rf
    have h4 := resOffVal_mono I (Nat.add_one_le_iff.2 hr) le_rfl
    rw [resOffVal_last] at h4
    rw [← hE, h1, show resOffBase (s.mem 2) + r + 1 = resOffBase (s.mem 2) + (r + 1) by omega, h2]
    exact ⟨by omega, h4⟩
  · intro e he
    rw [← hE] at he
    have hex : ∀ k ≤ s.mem 1, e < resOffVal I k →
        ∃ r : Fin (s.mem 1), r.1 < k ∧ resOffVal I r.1 ≤ e ∧ e < resOffVal I (r.1 + 1) := by
      intro k
      induction k with
      | zero => intro _ hlt; rw [resOffVal_zero] at hlt; omega
      | succ k' ih =>
        intro hk hlt
        by_cases hle : resOffVal I k' ≤ e
        · exact ⟨⟨k', by omega⟩, Nat.lt_succ_self k', hle, hlt⟩
        · obtain ⟨r, hr_lt, h1, h2⟩ := ih (by omega) (by omega)
          exact ⟨r, by omega, h1, h2⟩
    obtain ⟨r, _, h1, h2⟩ := hex (s.mem 1) le_rfl (by rwa [resOffVal_last])
    have hj : e - resOffVal I r.1 < (I.resPref r).length := by
      have := resOffVal_succ I r; omega
    have hEq : resOffVal I r.1 + (e - resOffVal I r.1) = e := by omega
    have hma := hL.mem_resAdj r (e - resOffVal I r.1) hj
    rw [Nat.add_assoc, hEq] at hma
    rw [hma]; exact ((I.resPref r)[e - resOffVal I r.1]'hj).2
  · set sA := (Memory.spec 0).clientState s
      (Memory.allocDirty (hrlqScratch (s.mem 1) (s.mem 2) (s.mem 3)))
    have hfrA : hrlqWorkspace (s.mem 1) (s.mem 2) I.edges.card ≤ sA.frontier := by
      unfold sA; simp only [client_simps, hfr, hrlqWorkspace_eq, hE]; exact le_rfl
    have hLA : InputLoaded I sA := hL.of_agree_lt fun a _ ↦ by unfold sA; simp [client_simps]
    obtain ⟨hAnn1, _, _, _⟩ := annotateProg_spec I sA hLA hfrA
    obtain ⟨_, _, hp2⟩ := hrlqFillRange_spec (deletedBase (s.mem 1) (s.mem 2) I.edges.card) 0
      I.edges.card ((Memory.spec 0).clientState sA (annotateProg ((s.mem 1, s.mem 2),
        I.edges.card)))
    have hAnn2 : Annotated I ((Memory.spec 0).clientState
        ((Memory.spec 0).clientState sA (annotateProg ((s.mem 1, s.mem 2), I.edges.card)))
        (hrlqFillRange ((deletedBase (s.mem 1) (s.mem 2) I.edges.card, 0), I.edges.card))) :=
      hAnn1.of_agree_lt fun a ha ↦ hp2 a (Or.inl ha)
    dsimp only [sA] at hAnn2
    simp only [client_simps, ← hE] at hAnn2 ⊢
    exact ⟨I, rfl, hw, hAnn2⟩
  · have hE_pos : 0 < I.edges.card := by omega
    set sA := (Memory.spec 0).clientState s
      (Memory.allocDirty (hrlqScratch (s.mem 1) (s.mem 2) (s.mem 3)))
    have hfrA : hrlqWorkspace (s.mem 1) (s.mem 2) I.edges.card ≤ sA.frontier := by
      unfold sA; simp only [client_simps, hfr, hrlqWorkspace_eq, hE]; exact le_rfl
    have hLA : InputLoaded I sA := hL.of_agree_lt fun a _ ↦ by unfold sA; simp [client_simps]
    obtain ⟨hAnn1, _, _, _⟩ := annotateProg_spec I sA hLA hfrA
    set s1 := (Memory.spec 0).clientState sA (annotateProg ((s.mem 1, s.mem 2), I.edges.card))
    obtain ⟨_, hf2, hp2⟩ := hrlqFillRange_spec (deletedBase (s.mem 1) (s.mem 2) I.edges.card) 0
      I.edges.card s1
    set s2 := (Memory.spec 0).clientState s1
      (hrlqFillRange ((deletedBase (s.mem 1) (s.mem 2) I.edges.card, 0), I.edges.card))
    have hAnn2 : Annotated I s2 := hAnn1.of_agree_lt fun a ha ↦ hp2 a (Or.inl ha)
    obtain ⟨_, _, _, _, hp3, _⟩ := yokoiDAProg_spec I s2 hAnn2
    set s3 := (Memory.spec 0).clientState s2 (yokoiDAProg ((s.mem 1, s.mem 2), I.edges.card))
    have hAnn3 : Annotated I s3 := hAnn2.of_agree_lt fun a ha ↦
      hp3 a (by rw [hE] at ha ⊢; omega)
    have hdel3 : ∀ e < I.edges.card, s3.mem (deletedBase (s.mem 1) (s.mem 2) I.edges.card + e) =
      0 :=
      fun e he ↦ (hp3 _ (by rw [hE] at he ⊢; omega)).trans (hf2 e he)
    intro _
    refine whileSafe_of_rank_alg
      (fun (st : (ℕ × ℕ) × ℕ) t ↦ 1 ≤ st.1.1 ∧ (0 < st.1.2 → st.1.1 ≤ I.edges.card) ∧
        Annotated I t ∧
        ∀ e < I.edges.card, t.mem (deletedBase (s.mem 1) (s.mem 2) I.edges.card + e) = 0)
      (fun (st : (ℕ × ℕ) × ℕ) _ ↦ if 0 < st.1.2 then I.edges.card + 1 - st.1.1 else 0)
      ?_ ?_ ?_ ?_
    · intro st _ ⟨_, hkE, _, _⟩ hzero hg
      have := hkE hg; simp only [hg, ↓reduceIte] at hzero; omega
    · intro st t ⟨hk1, hkE, hAt, hdelt⟩ hg _
      dsimp only
      have hk_le := hkE hg
      refine ⟨⟨I, hE, by omega, hk1, by omega, hw, hAt⟩, ?_, ?_⟩
      · obtain ⟨_, _, hpres_k, hdel_k, _, _, _⟩ :=
          trySizeKProg_spec I t hE_pos hk_le hAt hdelt
        unfold outerMinEPStep; simp only [client_simps, ← hE]
        split_ifs <;> simp only [client_simps]
        · exact ⟨hk1, fun h ↦ absurd h (by decide),
            hAt.of_agree_lt fun a ha ↦ hpres_k a ha, hdel_k⟩
        · exact ⟨by omega, fun _ ↦ by omega,
            hAt.of_agree_lt fun a ha ↦ hpres_k a ha, hdel_k⟩
        · exact ⟨by omega, fun h ↦ absurd h (by decide),
            hAt.of_agree_lt fun a ha ↦ hpres_k a ha, hdel_k⟩
      · unfold outerMinEPStep; simp only [client_simps, ← hE, hg, ↓reduceIte]
        by_cases hok1 : (Memory.spec 0).clientResult t
            (trySizeKProg (((s.mem 1, s.mem 2), I.edges.card), st.1.1)) = 1
        · simp only [hok1, ↓reduceIte]; simp; omega
        · simp only [hok1, ↓reduceIte]
          by_cases hlt : st.1.1 < I.edges.card
          · simp only [hlt, ↓reduceIte, Nat.zero_lt_one]
            exact Nat.sub_lt_sub_left (Nat.lt_succ_of_lt hlt) (Nat.lt_succ_self _)
          · simp only [hlt, ↓reduceIte]; simp; omega
    · refine ⟨le_rfl, fun _ ↦ hE_pos, ?_, ?_⟩
      · dsimp only [s3, s2, s1, sA] at hAnn3; simp only [client_simps] at hAnn3
        simpa only [← hE] using hAnn3
      · dsimp only [s3, s2, s1, sA] at hdel3; simp only [client_simps] at hdel3
        simpa only [← hE] using hdel3
    · simp only [Nat.zero_lt_one, ↓reduceIte, ← hE]; omega

/-- Memory-safety history validity of `minEPHRLQProg` starting from
`State.init (encodeHRLQInput I)`. -/
theorem validHistory_minEPHRLQProg {m n w : ℕ} (I : HRLQInstance m n)
    (hw : Fits w (hrlqWordBound I)) :
    let s₀ := Memory.State.init (encodeHRLQInput I)
    (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ (minEPHRLQProg ())) := by
  set E := I.edges.card
  obtain ⟨hA_pos, hA_in, hA_er, hA_de, hA_mr, hA_sc⟩ := hrlqAlgOrder m n E
  set s₀ := Memory.State.init (encodeHRLQInput I)
  have hw_ws : Fits w (hrlqWorkspace m n E) := hw.of_le (Nat.le_max_left _ _)
  have hL0 : InputLoaded I s₀ := inputLoaded_init I
  have hfr0 : s₀.frontier = inputEnd m n E := by
    have := (hrlqDALayout m n E).inputEnd_eq
    simp [s₀, Memory.State.init, length_encodeHRLQInput]; omega
  have hwf0 : Memory.WellFormed w s₀ :=
    Memory.wellFormed_init (inputFits_encodeHRLQInput I hw)
      (hw_ws.of_le (by
        have := (hrlqDALayout m n E).inputEnd_eq
        rw [length_encodeHRLQInput]; omega))
  have hwf_fill : ∀ {base val len : ℕ} {t : Memory.State},
      Memory.WellFormed w t → Fits w val →
      Memory.WellFormed w ((Memory.spec 0).clientState t (hrlqFillRange ((base, val), len))) := by
    intro base val len t hwf hv
    obtain ⟨hfr, hf, hp⟩ := hrlqFillRange_spec base val len t
    refine ⟨hfr ▸ hwf.1, fun a ↦ ?_⟩
    by_cases ha : base ≤ a ∧ a < base + len
    · have hEq : a = base + (a - base) := by omega
      rw [hEq, hf _ (by omega)]; exact hv
    · rw [hp a (by omega)]; exact hwf.2 a
  have hwf_of_vh : ∀ {α : Type} {p : Memory.Prog α} {t : Memory.State},
      Memory.WellFormed w t →
      (Memory.spec w).ValidHistory t ((Memory.spec w).clientHistory t p) →
      Memory.WellFormed w ((Memory.spec 0).clientState t p) :=
    fun hwf hvh ↦ wellFormed_clientState hwf hvh
  unfold minEPHRLQProg
  refine validHistory_read_bind (by rw [hfr0]; omega)
    (validHistory_read_bind (by rw [hfr0]; omega)
      (validHistory_read_bind (by rw [hfr0]; omega) ?_))
  rw [hL0.mem_m, hL0.mem_n, hL0.mem_E]
  refine validHistory_allocDirty_bind (by rw [hfr0, hrlqWorkspace_eq]; exact hw_ws) ?_
  set sA := (Memory.spec 0).clientState s₀ (Memory.allocDirty (hrlqScratch m n E))
  have hfrA : sA.frontier = hrlqWorkspace m n E := by
    unfold sA; simp only [client_simps, hfr0, hrlqWorkspace_eq]
  have hwfA : Memory.WellFormed w sA :=
    ⟨hfrA ▸ hw_ws, fun a ↦ by unfold sA; simp only [client_simps]; exact hwf0.2 a⟩
  have hLA : InputLoaded I sA := hL0.of_agree_lt fun a _ ↦ by unfold sA; simp [client_simps]
  have hvh_ann := validHistory_annotateProg I hw hLA ⟨hwfA, hfrA.ge⟩
  refine validHistory_bind_step hvh_ann ?_
  obtain ⟨hAnn1, hfr1, _, _⟩ := annotateProg_spec I sA hLA hfrA.ge
  set s1 := (Memory.spec 0).clientState sA (annotateProg ((m, n), E))
  have hwf1 : Memory.WellFormed w s1 := hwf_of_vh hwfA hvh_ann
  refine validHistory_bind_step
    (validHistory_hrlqFillRange hwf1
      (by change deletedBase m n E + E ≤ s1.frontier; rw [hfr1, hfrA]; omega)
      (fits_zero w)) ?_
  obtain ⟨hfr2, hf2, hp2⟩ := hrlqFillRange_spec (deletedBase m n E) 0 E s1
  set s2 := (Memory.spec 0).clientState s1 (hrlqFillRange ((deletedBase m n E, 0), E))
  have hwf2 : Memory.WellFormed w s2 := hwf_fill hwf1 (fits_zero w)
  have hAnn2 : Annotated I s2 := hAnn1.of_agree_lt fun a ha ↦ by
    change a < deletedBase m n E at ha
    exact hp2 a (Or.inl (by omega))
  have hvh_y0 := validHistory_yokoiDAProg I hw hAnn2 ⟨hwf2, (hfr2.trans (hfr1.trans hfrA)).ge⟩
  refine validHistory_bind_step hvh_y0 ?_
  obtain ⟨_, _, _, hfr3, hp3, _⟩ := yokoiDAProg_spec I s2 hAnn2
  set s3 := (Memory.spec 0).clientState s2 (yokoiDAProg ((m, n), E))
  change ∀ a < matchResBase m n E, s3.mem a = s2.mem a at hp3
  have hwf3 : Memory.WellFormed w s3 := hwf_of_vh hwf2 hvh_y0
  have hAnn3 : Annotated I s3 := hAnn2.of_agree_lt fun a ha ↦ by
    change a < deletedBase m n E at ha
    exact hp3 a (by omega)
  have hdel3 : ∀ e < E, s3.mem (deletedBase m n E + e) = 0 := fun e he ↦
    (hp3 _ (by omega)).trans (hf2 e he)
  split_ifs with h0 hE0
  · exact validHistory_pure _ _ _
  · exact validHistory_pure _ _ _
  · have hEpos : 0 < E := Nat.pos_of_ne_zero hE0
    suffices hvh_out : ∀ rem (st : (ℕ × ℕ) × ℕ) (u : Memory.State),
        1 ≤ st.1.1 → (0 < st.1.2 → st.1.1 ≤ E) →
        Annotated I u → (∀ e < E, u.mem (deletedBase m n E + e) = 0) →
        Memory.WellFormed w u → hrlqWorkspace m n E ≤ u.frontier →
        (Memory.spec w).ValidHistory u
          ((Memory.spec w).clientHistory u
            (boundedWhile (fun (_ : (ℕ × ℕ) × ℕ) (st : (ℕ × ℕ) × ℕ) ↦ 0 < st.1.2)
              outerMinEPStep ((m, n), E) rem st)) from
      validHistory_bind_step
        (hvh_out E ((1, 1), 0) s3 le_rfl (fun _ ↦ hEpos) hAnn3 hdel3 hwf3
          (hfr3.trans (hfr2.trans (hfr1.trans hfrA))).ge)
        (validHistory_pure _ _ _)
    intro rem
    induction rem with
    | zero => intro _ _ _ _ _ _ _ _; exact validHistory_pure _ _ _
    | succ rem ih =>
      intro st u hk1 hkE hAu hdelu hwf_u hfr_u
      by_cases hact : 0 < st.1.2
      · have hk_le := hkE hact
        have hvh_k := validHistory_trySizeKProg I hw hEpos hk_le hAu ⟨hwf_u, hfr_u⟩
        have hvh_s : (Memory.spec w).ValidHistory u
            ((Memory.spec w).clientHistory u (outerMinEPStep (((m, n), E), st))) := by
          unfold outerMinEPStep
          refine validHistory_read_bind (by omega) (validHistory_bind_step hvh_k ?_)
          split_ifs <;> exact validHistory_pure _ _ _
        have hwf_next := hwf_of_vh hwf_u hvh_s
        obtain ⟨_, hfr_k, hpres_k, hdel_k, _, _, _⟩ := trySizeKProg_spec I u hEpos hk_le hAu hdelu
        set u1 := (Memory.spec 0).clientState u (trySizeKProg (((m, n), E), st.1.1))
        change ∀ a < deletedBase m n E, u1.mem a = u.mem a at hpres_k
        change ∀ e < E, u1.mem (deletedBase m n E + e) = 0 at hdel_k
        have hAu1 : Annotated I u1 := hAu.of_agree_lt fun a ha ↦ by
          change a < deletedBase m n E at ha
          exact hpres_k a ha
        have hnext_inv :
            let res := (Memory.spec 0).clientResult u (outerMinEPStep (((m, n), E), st))
            let u' := (Memory.spec 0).clientState u (outerMinEPStep (((m, n), E), st))
            1 ≤ res.1.1 ∧ (0 < res.1.2 → res.1.1 ≤ E) ∧ Annotated I u' ∧
            (∀ e < E, u'.mem (deletedBase m n E + e) = 0) ∧ hrlqWorkspace m n E ≤ u'.frontier := by
          unfold outerMinEPStep; simp only [client_simps]
          split_ifs <;> simp only [client_simps]
          · exact ⟨hk1, fun h ↦ absurd h (by decide), hAu1, hdel_k, hfr_k ▸ hfr_u⟩
          · exact ⟨by omega, fun _ ↦ by omega, hAu1, hdel_k, hfr_k ▸ hfr_u⟩
          · exact ⟨by omega, fun h ↦ absurd h (by decide), hAu1, hdel_k, hfr_k ▸ hfr_u⟩
        simp only [boundedWhile, hact, ↓reduceIte]
        exact validHistory_bind_step hvh_s
          (ih _ _ hnext_inv.1 hnext_inv.2.1 hnext_inv.2.2.1 hnext_inv.2.2.2.1 hwf_next
            hnext_inv.2.2.2.2)
      · simp only [boundedWhile, hact, ↓reduceIte]; exact validHistory_pure _ _ _

/-! ### 4. Main Uniform Word-RAM Theorems (Theorem 2, `main.tex:244-246`) -/

/-- Uniform Word-RAM decision & search algorithm for **Min-EP HRLQ**: a single fixed flat program
over `Basis.exact` decides `I.HasFeasibleMatching`, and on every feasible instance materializes a
Min-EP optimal matching in `matchResBase m n E .. matchResBase m n E + m - 1` within
`C * (|E| + |R| + |H| + 1) * max(|E|, 1) ^ t` instructions, where `t = I.minEnvyPairs`. -/
theorem exists_minEPHRLQ_wordRAM_program :
    ∃ r C pc : ℕ, 0 < C ∧ ∃ prog : Program .exact r,
      ∀ {m n w : ℕ} (I : HRLQInstance m n),
        Fits w (hrlqWordBound I) →
        ∃ (y : Data r) (steps res : ℕ),
          Runs w prog (State.init (encodeHRLQInput I)) ⟨pc, y⟩ steps ∧
          step w prog ⟨pc, y⟩ = .halt res ∧
          res ≤ 1 ∧
          (res = 1 ↔ I.HasFeasibleMatching) ∧
          (res = 1 →
            I.IsMinEPMatching (extractMatchingMem m n I.edges.card y.mem) ∧
            steps + 1 ≤
              C * (I.edges.card + m + n + 1) * (max I.edges.card 1) ^ I.minEnvyPairs) := by
  obtain ⟨r, C₀, pc, prog, frontier, _, hprog⟩ :=
    minEPHRLQProg_realizes.exists_standard_init_program_state_from_words 0
  refine ⟨r, 86 * C₀ + 2, pc, by omega, prog, ?_⟩
  intro m n w I hw
  let words := encodeHRLQInput I
  have hw_ws : Fits w (hrlqWorkspace m n I.edges.card) := hw.of_le (Nat.le_max_left _ _)
  have hlen_fit : Fits w (words.length + 1) := by
    obtain ⟨_, h1, h2, h3, h4, _⟩ := hrlqAlgOrder m n I.edges.card
    have := (hrlqDALayout m n I.edges.card).inputEnd_eq
    rw [length_encodeHRLQInput]
    exact hw_ws.of_le (by omega)
  have hin_fit : InputFits w words := inputFits_encodeHRLQInput I hw
  have hL0 : InputLoaded I (Memory.State.init words) := inputLoaded_init I
  have hsafe :
      ∃ (I' : HRLQInstance ((Memory.State.init words).mem 1) ((Memory.State.init words).mem 2)),
        I'.edges.card = (Memory.State.init words).mem 3 ∧
        (Memory.State.init words).frontier =
          inputEnd ((Memory.State.init words).mem 1) ((Memory.State.init words).mem 2)
            ((Memory.State.init words).mem 3) ∧
        Fits w (hrlqWordBound I') ∧
        InputLoaded I' (Memory.State.init words) := by
    have hm_eq : (Memory.State.init words).mem 1 = m := hL0.mem_m
    have hn_eq : (Memory.State.init words).mem 2 = n := hL0.mem_n
    have hE_eq : (Memory.State.init words).mem 3 = I.edges.card := hL0.mem_E
    have hfr_eq : (Memory.State.init words).frontier = inputEnd m n I.edges.card := by
      have := (hrlqDALayout m n I.edges.card).inputEnd_eq
      simp [Memory.State.init, words, length_encodeHRLQInput]; omega
    exact hm_eq.symm ▸ hn_eq.symm ▸ ⟨I, hE_eq.symm, by rw [hfr_eq, hE_eq], hw, hL0⟩
  have hv := validHistory_minEPHRLQProg I hw
  obtain ⟨y, steps, hruns, hhalt, hmem, _, hbound⟩ :=
    hprog w () words (fun j ↦ Fin.elim0 j) (Nat.zero_le _) hlen_fit hin_fit hsafe hv
  rw [clientResult_width w (minEPHRLQProg ())] at hhalt
  rw [clientState_width w (minEPHRLQProg ())] at hmem
  obtain ⟨hres_le, hres_iff, hres_ok⟩ := minEPHRLQProg_spec I
  set res := (Memory.spec 0).clientResult (Memory.State.init words) (minEPHRLQProg ())
  have hout_eq : WordEncoding.encode (α := ℕ) res 0 = res := rfl
  rw [hout_eq] at hhalt
  have hymem : y.mem =
      ((Memory.spec 0).clientState (Memory.State.init words) (minEPHRLQProg ())).mem :=
    congrArg Memory.State.mem hmem
  refine ⟨y, steps, res, hruns, hhalt, hres_le, hres_iff, fun h1 ↦ ?_⟩
  obtain ⟨hmin, hmc⟩ := hres_ok h1
  refine ⟨by rw [hymem, extractMatchingMem_eq]; exact hmin, ?_⟩
  set B := (I.edges.card + m + n + 1) * (max I.edges.card 1) ^ I.minEnvyPairs
  have hmc' : memoryCost (minEPHRLQProg ()) (Memory.State.init words) ≤ 85 * B := by
    simpa only [B, mul_assoc] using hmc
  have h1_le_B : 1 ≤ B :=
    Nat.mul_le_mul (Nat.le_add_left 1 _)
      (Nat.one_le_pow _ _ (lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_right _ _)))
  have h85 : 85 * B + 1 ≤ 86 * B := by omega
  have h1_2B : 1 ≤ 2 * B := by omega
  calc steps + 1
      ≤ C₀ * (memoryCost (minEPHRLQProg ()) (Memory.State.init words) + 0 + 1) + 1 := hbound
    _ ≤ C₀ * (85 * B + 1) + 1 :=
        Nat.add_le_add_right (Nat.mul_le_mul_left C₀ (Nat.add_le_add_right hmc' 1)) 1
    _ ≤ C₀ * (86 * B) + 2 * B := Nat.add_le_add (Nat.mul_le_mul_left C₀ h85) h1_2B
    _ = (86 * C₀ + 2) * (I.edges.card + m + n + 1) * (max I.edges.card 1) ^ I.minEnvyPairs := by
        dsimp only [B]; ring

/-- **Theorem 2** (`main.tex:244-246`): there is an `O(|E|^{t+1})`-time exact Word-RAM algorithm
for **Min-EP HRLQ**, where `t = I.minEnvyPairs` is the number of envy-pairs in an optimal feasible
matching of `I` (stated for feasible instances with no isolated vertices, `|R| + |H| ≤ 2 |E|` and
`1 ≤ |E|`). -/
theorem theorem_minEP_exact_algorithm_time :
    ∃ r C pc : ℕ, 0 < C ∧ ∃ prog : Program .exact r,
      ∀ {m n w : ℕ} (I : HRLQInstance m n),
        I.HasFeasibleMatching →
        1 ≤ I.edges.card →
        m + n ≤ 2 * I.edges.card →
        Fits w (hrlqWordBound I) →
        ∃ (y : Data r) (steps : ℕ),
          Runs w prog (State.init (encodeHRLQInput I)) ⟨pc, y⟩ steps ∧
          step w prog ⟨pc, y⟩ = .halt 1 ∧
          I.IsMinEPMatching (extractMatchingMem m n I.edges.card y.mem) ∧
          steps + 1 ≤ C * I.edges.card ^ (I.minEnvyPairs + 1) := by
  obtain ⟨r, C, pc, hC, prog, hprog⟩ := exists_minEPHRLQ_wordRAM_program
  refine ⟨r, 4 * C, pc, by omega, prog, ?_⟩
  intro m n w I hfeas hE1 hnoiso hw
  obtain ⟨y, steps, res, hruns, hhalt, _, hiff, hok⟩ := hprog I hw
  have h1 : res = 1 := hiff.2 hfeas
  subst h1
  obtain ⟨hmin, hsteps⟩ := hok rfl
  refine ⟨y, steps, hruns, hhalt, hmin, ?_⟩
  have hmax : max I.edges.card 1 = I.edges.card := Nat.max_eq_left hE1
  rw [hmax] at hsteps
  have hlin : I.edges.card + m + n + 1 ≤ 4 * I.edges.card := by omega
  calc steps + 1
      ≤ C * (I.edges.card + m + n + 1) * I.edges.card ^ I.minEnvyPairs := hsteps
    _ ≤ C * (4 * I.edges.card) * I.edges.card ^ I.minEnvyPairs :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left C hlin)
    _ = 4 * C * I.edges.card ^ (I.minEnvyPairs + 1) := by
        rw [pow_succ]; ring

end Papers.arxiv_2110_15559
