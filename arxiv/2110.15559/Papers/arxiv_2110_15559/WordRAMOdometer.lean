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

public import Papers.arxiv_2110_15559.WordRAMYokoi

import CslibFrontier.Tactic.Realize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Base-`|E|` Odometer and Fixed-Size Deletion Search (`trySizeKProg`, Section 3.1)

Implements the base-`|E|` odometer over `k`-tuples of acceptable edges stored in
`choice[0 .. k-1]` together with `trySizeKProg`, which marks each chosen `k`-tuple in
`deleted[0 .. E-1]`, invokes `yokoiDAProg` in `O(m + n + E)` instructions, unmarks `deleted`, and
halts immediately upon finding an envy-free feasible matching of `I \ B`.

## Main definitions

- `Papers.arxiv_2110_15559.edgeIdx`: hospital-CSR index `hospOffVal I h + (I.hospPref h).idxOf r`.
- `Papers.arxiv_2110_15559.trySizeKProg`: Word-RAM search over all `|E| ^ k` edge `k`-tuples.

## Main results

- `Papers.arxiv_2110_15559.edgeIdx_lt`, `Papers.arxiv_2110_15559.edgeIdx_injOn`: bijective
  bounds and injectivity of hospital-CSR edge indexing.
- `Papers.arxiv_2110_15559.trySizeKProg_spec`: soundness, completeness, memory preservation, and
  `k + |E| ^ k * (2m + 5n + 25|E| + 21)` memory cost bound.
- `Papers.arxiv_2110_15559.trySizeKProg_realizes`: exact-basis Word-RAM realization certificate.
- `Papers.arxiv_2110_15559.validHistory_trySizeKProg`: memory-safety history validity.
-/

public section

namespace Papers.arxiv_2110_15559

open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

attribute [local client_simps] StateTransitionSpec.clientState
  runClient_read runClient_write runClient_allocDirty runClient_ite
  StateTransitionSpec.clientState_map

/-! ### 1. Hospital-CSR Edge Indexing -/

/-- Hospital-CSR edge index of `(r, h) ∈ I.edges`: `hospOffVal I h + (I.hospPref h).idxOf r`. -/
@[expose] def edgeIdx {m n : ℕ} (I : HRLQInstance m n) (p : Fin m × Fin n) : ℕ :=
  hospOffVal I p.2.1 + (I.hospPref p.2).idxOf p.1

/-- Every acceptable edge has hospital-CSR index strictly below `I.edges.card`. -/
theorem edgeIdx_lt {m n : ℕ} (I : HRLQInstance m n) {p : Fin m × Fin n}
    (hp : p ∈ I.edges) : edgeIdx I p < I.edges.card := by
  have hr : p.1 ∈ I.hospPref p.2 := (I.acceptable_iff_mem_hospPref p.1 p.2).1 ((I.mem_edges).1 hp)
  have hlt : (I.hospPref p.2).idxOf p.1 < (I.hospPref p.2).length := List.idxOf_lt_length_of_mem hr
  have h1 := hospOffVal_succ I p.2
  have h2 := hospOffVal_mono I (Nat.add_one_le_iff.2 p.2.2) le_rfl
  rw [hospOffVal_last] at h2
  unfold edgeIdx; omega

/-- Hospital-CSR edge indexing is injective on `I.edges`. -/
theorem edgeIdx_injOn {m n : ℕ} (I : HRLQInstance m n) {p q : Fin m × Fin n}
    (hp : p ∈ I.edges) (hq : q ∈ I.edges) (hEq : edgeIdx I p = edgeIdx I q) : p = q := by
  have hrp : p.1 ∈ I.hospPref p.2 := (I.acceptable_iff_mem_hospPref p.1 p.2).1 ((I.mem_edges).1 hp)
  have hrq : q.1 ∈ I.hospPref q.2 := (I.acceptable_iff_mem_hospPref q.1 q.2).1 ((I.mem_edges).1 hq)
  have hlp : (I.hospPref p.2).idxOf p.1 < (I.hospPref p.2).length := List.idxOf_lt_length_of_mem hrp
  have hlq : (I.hospPref q.2).idxOf q.1 < (I.hospPref q.2).length := List.idxOf_lt_length_of_mem hrq
  have h2_eq : p.2 = q.2 := by
    by_contra hne
    rcases lt_or_gt_of_ne (fun h ↦ hne (Fin.ext h)) with hlt | hgt
    · have h1 := hospOffVal_succ I p.2
      have h2 := hospOffVal_mono I (Nat.add_one_le_iff.2 hlt) (le_of_lt q.2.2)
      unfold edgeIdx at hEq; omega
    · have h1 := hospOffVal_succ I q.2
      have h2 := hospOffVal_mono I (Nat.add_one_le_iff.2 hgt) (le_of_lt p.2.2)
      unfold edgeIdx at hEq; omega
  ext
  · rw [edgeIdx, edgeIdx, h2_eq] at hEq
    have hidx : (I.hospPref q.2).idxOf p.1 = (I.hospPref q.2).idxOf q.1 := by omega
    rw [h2_eq] at hrp
    exact congrArg Fin.val ((List.idxOf_inj hrp).1 hidx)
  · exact congrArg Fin.val h2_eq

/-! ### 2. Base-`E` Odometer and `trySizeKProg` Programs -/

/-- Mark `deleted[choice[j]] := 1` and advance `j`. -/
@[expose] def markChoiceStep : ((ℕ × ℕ) × ℕ) × ℕ → Memory.Prog ℕ
  | (((m, n), E), j) => do
    let e ← Memory.read (choiceBase m n E + j)
    Memory.write (deletedBase m n E + e) 1
    pure (j + 1)

/-- Unmark `deleted[choice[j]] := 0` and advance `j`. -/
@[expose] def unmarkChoiceStep : ((ℕ × ℕ) × ℕ) × ℕ → Memory.Prog ℕ
  | (((m, n), E), j) => do
    let e ← Memory.read (choiceBase m n E + j)
    Memory.write (deletedBase m n E + e) 0
    pure (j + 1)

/-- Single-digit carry step of the base-`E` odometer stored at `choiceBase m n E`. -/
@[expose] def incOdomStep : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ) → Memory.Prog (ℕ × ℕ)
  | (((m, n), E), (j, carry)) => do
    let dj ← Memory.read (choiceBase m n E + j)
    if carry = 1 then
      if dj < E - 1 then
        Memory.write (choiceBase m n E + j) (dj + 1)
        pure (j + 1, 0)
      else
        Memory.write (choiceBase m n E + j) 0
        pure (j + 1, 1)
    else
      pure (j + 1, 0)

/-- One odometer step for fixed deletion size `k`: mark `choice[0..k-1]`, run `yokoiDAProg`,
unmark `choice[0..k-1]`, and either halt with `(0, 1)` on success or advance the base-`E`
odometer. -/
@[expose] def trySizeKStep : (((ℕ × ℕ) × ℕ) × ℕ) × (ℕ × ℕ) → Memory.Prog (ℕ × ℕ)
  | ((((m, n), E), k), _) => do
    let _ ← Memory.read 0
    let _ ← iterate markChoiceStep ((m, n), E) k 0
    let ok ← yokoiDAProg ((m, n), E)
    let _ ← iterate unmarkChoiceStep ((m, n), E) k 0
    if ok = 1 then
      pure (0, 1)
    else
      let carryRes ← iterate incOdomStep ((m, n), E) k (0, 1)
      if carryRes.2 = 1 then
        pure (0, 0)
      else
        pure (1, 0)

/-- Enumerate all `E ^ k` edge `k`-tuples for deletion size `k` (`1 ≤ k ≤ E`, `1 ≤ E`). -/
@[expose] def trySizeKProg (d : ((ℕ × ℕ) × ℕ) × ℕ) : Memory.Prog ℕ := do
  let m := d.1.1.1
  let n := d.1.1.2
  let E := d.1.2
  let k := d.2
  hrlqFillRange ((choiceBase m n E, 0), k)
  let res ← boundedWhile (fun (_ : ((ℕ × ℕ) × ℕ) × ℕ) (st : ℕ × ℕ) ↦ 0 < st.1)
    trySizeKStep (((m, n), E), k) (E ^ k) (1, 0)
  pure res.2

/-! ### 3. Base-`E` Arithmetic and Odometer Specifications -/

/-- Minimal 5-inequality linear layout chain for odometer proofs. -/
private structure HRLQOdomOrder (m n E : ℕ) : Prop where
  pos_in : 6 ≤ inputEnd m n E
  in_le : inputEnd m n E ≤ edgeResRankBase m n E
  er_eq : edgeResRankBase m n E + E = deletedBase m n E
  de_eq : deletedBase m n E + E = choiceBase m n E
  ch_eq : choiceBase m n E + E = matchResBase m n E
  mr_le : matchResBase m n E + m ≤ hrlqWorkspace m n E

private lemma hrlqOdomOrder (m n E : ℕ) : HRLQOdomOrder m n E := by
  obtain ⟨_, _, _, h_in, h_ie, _, _, _, h_mk, h_pt, h_hd, h_st, h_ws, _⟩ := hrlqDALayout m n E
  exact ⟨by omega, h_ie, rfl, rfl, rfl, by omega⟩

/-- An `Annotated` state is preserved by any modification at addresses `≥ deletedBase m n E`. -/
theorem Annotated.of_agree_lt {m n : ℕ} {I : HRLQInstance m n} {s t : Memory.State}
    (hA : Annotated I s) (h : ∀ a < deletedBase m n I.edges.card, t.mem a = s.mem a) :
    Annotated I t where
  loaded := hA.loaded.of_agree_lt fun a ha ↦ h a (by
    obtain ⟨_, h1, h2, _, _, _⟩ := hrlqOdomOrder m n I.edges.card; omega)
  edge_resRank hr j hj := by
    rw [h _ (by
      have h1 := hospOffVal_succ I hr
      have h2 := hospOffVal_mono I (Nat.add_one_le_iff.2 hr.2) le_rfl
      rw [hospOffVal_last] at h2
      obtain ⟨_, _, h3, _, _, _⟩ := hrlqOdomOrder m n I.edges.card; omega)]
    exact hA.edge_resRank hr j hj

private theorem whileSafe_of_rank_odom {α β : Type}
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

/-- Clamped base-`E` value of `k` digits stored starting at `base` (for `0 < E`). -/
private def baseEAt (mem : ℕ → ℕ) (base E : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => baseEAt mem base E j + min (mem (base + j)) (E - 1) * E ^ j

private theorem baseEAt_lt (mem : ℕ → ℕ) (base : ℕ) {E : ℕ} (hE : 0 < E) :
    ∀ k, baseEAt mem base E k < E ^ k
  | 0 => by simp [baseEAt]
  | j + 1 => by
    have ih := baseEAt_lt mem base hE j
    have hmul := Nat.mul_le_mul_right (E ^ j) (Nat.min_le_right (mem (base + j)) (E - 1))
    simp only [baseEAt, pow_succ]
    have h1 : (E - 1) * E ^ j + E ^ j = E ^ j * E := by
      have : E - 1 + 1 = E := by omega
      calc (E - 1) * E ^ j + E ^ j = (E - 1 + 1) * E ^ j := by ring
        _ = E * E ^ j := by rw [this]
        _ = E ^ j * E := Nat.mul_comm _ _
    omega

private theorem baseEAt_congr {m₁ m₂ : ℕ → ℕ} {base E : ℕ} :
    ∀ {k}, (∀ i < k, m₁ (base + i) = m₂ (base + i)) →
      baseEAt m₁ base E k = baseEAt m₂ base E k
  | 0, _ => rfl
  | j + 1, h => by
    unfold baseEAt
    rw [baseEAt_congr fun i hi ↦ h i (Nat.lt_succ_of_lt hi), h j (Nat.lt_succ_self j)]

private theorem baseEAt_zero {mem : ℕ → ℕ} {base E : ℕ} :
    ∀ {k}, (∀ i < k, mem (base + i) = 0) → baseEAt mem base E k = 0
  | 0, _ => rfl
  | j + 1, h => by
    unfold baseEAt
    rw [baseEAt_zero fun i hi ↦ h i (Nat.lt_succ_of_lt hi), h j (Nat.lt_succ_self j)]
    simp

private theorem baseEAt_eq_imp_digits {m₁ m₂ : ℕ → ℕ} {base E : ℕ} (hE : 0 < E) :
    ∀ {k}, (∀ i < k, m₁ (base + i) < E) → (∀ i < k, m₂ (base + i) < E) →
      baseEAt m₁ base E k = baseEAt m₂ base E k →
      ∀ i < k, m₁ (base + i) = m₂ (base + i)
  | 0, _, _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | j + 1, h1, h2, hEq, i, hi => by
    unfold baseEAt at hEq
    have h1j : m₁ (base + j) < E := h1 j (Nat.lt_succ_self j)
    have h2j : m₂ (base + j) < E := h2 j (Nat.lt_succ_self j)
    rw [Nat.min_eq_left (by omega : m₁ (base + j) ≤ E - 1),
      Nat.min_eq_left (by omega : m₂ (base + j) ≤ E - 1)] at hEq
    have hlt1 := baseEAt_lt m₁ base hE j
    have hlt2 := baseEAt_lt m₂ base hE j
    have hpow : 0 < E ^ j := Nat.pow_pos hE
    have hdj : m₁ (base + j) = m₂ (base + j) := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : m₁ (base + j) + 1 ≤ m₂ (base + j) := hlt
        have hm : (m₁ (base + j) + 1) * E ^ j ≤ m₂ (base + j) * E ^ j :=
          Nat.mul_le_mul_right _ hle
        rw [Nat.add_mul, one_mul] at hm; omega
      · have hle : m₂ (base + j) + 1 ≤ m₁ (base + j) := hgt
        have hm : (m₂ (base + j) + 1) * E ^ j ≤ m₁ (base + j) * E ^ j :=
          Nat.mul_le_mul_right _ hle
        rw [Nat.add_mul, one_mul] at hm; omega
    have hrem : baseEAt m₁ base E j = baseEAt m₂ base E j := by rw [hdj] at hEq; omega
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hlt | rfl
    · exact baseEAt_eq_imp_digits hE (fun x hx ↦ h1 x (Nat.lt_succ_of_lt hx))
        (fun x hx ↦ h2 x (Nat.lt_succ_of_lt hx)) hrem i hlt
    · exact hdj

private theorem incOdom_spec {m n E k : ℕ} (hE : 0 < E) (_ : k ≤ E) (s : Memory.State) :
    let p := iterate incOdomStep ((m, n), E) k (0, 1)
    let res := (Memory.spec 0).clientResult s p
    let s' := (Memory.spec 0).clientState s p
    res.1 = k ∧ res.2 ≤ 1 ∧ s'.frontier = s.frontier ∧
    (∀ a, a < choiceBase m n E ∨ choiceBase m n E + k ≤ a → s'.mem a = s.mem a) ∧
    (∀ i < k, s.mem (choiceBase m n E + i) < E → s'.mem (choiceBase m n E + i) < E) ∧
    baseEAt s'.mem (choiceBase m n E) E k + res.2 * E ^ k =
      baseEAt s.mem (choiceBase m n E) E k + 1 ∧
    memoryCost p s ≤ 2 * k := by
  have hinv := iterate_invariant_of incOdomStep ((m, n), E)
    (fun rem (jc : ℕ × ℕ) t ↦ jc.1 + rem = k ∧ jc.2 ≤ 1 ∧ t.frontier = s.frontier ∧
      (∀ a, a < choiceBase m n E ∨ choiceBase m n E + jc.1 ≤ a → t.mem a = s.mem a) ∧
      (∀ i < jc.1, s.mem (choiceBase m n E + i) < E → t.mem (choiceBase m n E + i) < E) ∧
      baseEAt t.mem (choiceBase m n E) E jc.1 + jc.2 * E ^ jc.1 =
        baseEAt s.mem (choiceBase m n E) E jc.1 + 1)
    (fun rem jc t ⟨hsum, hcarry, hfr, hpres, hltE, hval⟩ ↦ by
      have hdj : t.mem (choiceBase m n E + jc.1) = s.mem (choiceBase m n E + jc.1) :=
        hpres _ (Or.inr le_rfl)
      have hpre (v : ℕ) : baseEAt (Function.update t.mem (choiceBase m n E + jc.1) v)
          (choiceBase m n E) E jc.1 = baseEAt t.mem (choiceBase m n E) E jc.1 :=
        baseEAt_congr fun i hi ↦ Function.update_of_ne (by omega) _ _
      unfold incOdomStep
      simp only [client_simps]
      split_ifs with hc hlt <;> simp only [client_simps]
      · refine ⟨by omega, Nat.zero_le _, hfr, fun a ha ↦ ?_, fun i hi hs_i ↦ ?_, ?_⟩
        · rw [Function.update_of_ne (by omega)]
          exact hpres a (by rcases ha with h | h <;> [exact Or.inl h; exact Or.inr (by omega)])
        · by_cases hEq : i = jc.1
          · subst hEq; simp; omega
          · rw [Function.update_of_ne (by omega)]; exact hltE i (by omega) hs_i
        · rw [hc, one_mul] at hval
          simp only [baseEAt, hpre, Function.update_self, zero_mul, add_zero, ← hdj,
            Nat.min_eq_left (by omega : t.mem (choiceBase m n E + jc.1) + 1 ≤ E - 1),
            Nat.min_eq_left (by omega : t.mem (choiceBase m n E + jc.1) ≤
              E - 1), Nat.succ_mul]
          omega
      · refine ⟨by omega, le_rfl, hfr, fun a ha ↦ ?_, fun i hi hs_i ↦ ?_, ?_⟩
        · rw [Function.update_of_ne (by omega)]
          exact hpres a (by rcases ha with h | h <;> [exact Or.inl h; exact Or.inr (by omega)])
        · by_cases hEq : i = jc.1
          · subst hEq; simp [hE]
          · rw [Function.update_of_ne (by omega)]; exact hltE i (by omega) hs_i
        · rw [hc, one_mul] at hval
          have h1 : (E - 1) * E ^ jc.1 + E ^ jc.1 = E ^ jc.1 * E := by
            have : E - 1 + 1 = E := by omega
            calc (E - 1) * E ^ jc.1 + E ^ jc.1 = (E - 1 + 1) * E ^ jc.1 := by ring
              _ = E * E ^ jc.1 := by rw [this]
              _ = E ^ jc.1 * E := Nat.mul_comm _ _
          simp only [baseEAt, hpre, Function.update_self, Nat.zero_min, zero_mul, add_zero,
            one_mul, pow_succ, ← hdj, Nat.min_eq_right (Nat.le_of_not_lt hlt)]
          omega
      · refine ⟨by omega, Nat.zero_le _, hfr, fun a ha ↦
          hpres a (by rcases ha with h | h <;> [exact Or.inl h; exact Or.inr (by omega)]),
          fun i hi hs_i ↦ ?_, ?_⟩
        · by_cases hEq : i = jc.1
          · subst hEq; rw [hdj]; exact hs_i
          · exact hltE i (by omega) hs_i
        · have hc0 : jc.2 = 0 := by omega
          rw [hc0, zero_mul, add_zero] at hval
          simp only [baseEAt, hdj, zero_mul, add_zero]
          omega)
    (n := k) (a := (0, 1)) (s := s)
    ⟨Nat.zero_add k, le_rfl, rfl, fun _ _ ↦ rfl, fun _ h ↦ absurd h (Nat.not_lt_zero _),
      by simp [baseEAt]⟩
  have hcost : memoryCost (iterate incOdomStep ((m, n), E) k (0, 1)) s ≤ 2 * k := by
    have := memoryCost_iterate_le_of incOdomStep 2 ((m, n), E)
      (fun _ t ↦ by
        unfold incOdomStep
        exact le_trans (memoryCost_bind_le (memoryCost_read _ t).le fun _ t1 ↦
          memoryCost_ite_le
            (memoryCost_ite_le
              (memoryCost_bind_le (memoryCost_write _ _ t1).le fun _ t2 ↦ (memoryCost_pure _ t2).le)
              (memoryCost_bind_le (memoryCost_write _ _ t1).le fun _ t2 ↦
                (memoryCost_pure _ t2).le))
            ((memoryCost_pure _ t1).le.trans (by decide))) (by decide))
      k (0, 1) s
    omega
  have hfst : ((Memory.spec 0).clientResult s (iterate incOdomStep ((m, n), E) k (0, 1))).1 =
    k := by
    omega
  rw [hfst] at hinv
  exact ⟨hfst, hinv.2.1, hinv.2.2.1, hinv.2.2.2.1, hinv.2.2.2.2.1, hinv.2.2.2.2.2, hcost⟩

private theorem markChoice_spec {m n E k : ℕ} (s : Memory.State)
    (hch : ∀ j < k, s.mem (choiceBase m n E + j) < E) :
    let p := iterate markChoiceStep ((m, n), E) k 0
    let s' := (Memory.spec 0).clientState s p
    s'.frontier = s.frontier ∧
    (∀ a, a < deletedBase m n E ∨ deletedBase m n E + E ≤ a → s'.mem a = s.mem a) ∧
    (∀ e < E, s'.mem (deletedBase m n E + e) =
      if ∃ j < k, s.mem (choiceBase m n E + j) = e then 1 else s.mem (deletedBase m n E + e)) ∧
    memoryCost p s ≤ 2 * k := by
  have hO := hrlqOdomOrder m n E
  have hinv := iterate_invariant_of markChoiceStep ((m, n), E)
    (fun rem j t ↦ j + rem = k ∧ t.frontier = s.frontier ∧
      (∀ a, a < deletedBase m n E ∨ deletedBase m n E + E ≤ a → t.mem a = s.mem a) ∧
      (∀ e < E, t.mem (deletedBase m n E + e) =
        if ∃ i < j, s.mem (choiceBase m n E + i) = e then 1 else s.mem (deletedBase m n E + e)))
    (fun rem j t ⟨hsum, hfr, hpres, hdel⟩ ↦ by
      have hj : j < k := by omega
      have hread : t.mem (choiceBase m n E + j) = s.mem (choiceBase m n E + j) :=
        hpres _ (Or.inr (by have := hO.de_eq; omega))
      have he : s.mem (choiceBase m n E + j) < E := hch j hj
      unfold markChoiceStep; simp only [client_simps, hread]
      refine ⟨by omega, hfr, fun a ha ↦ ?_, fun e heE ↦ ?_⟩
      · rw [Function.update_of_ne (by omega)]; exact hpres a ha
      · by_cases hEq : e = s.mem (choiceBase m n E + j)
        · subst hEq; simp only [Function.update_self]
          have hex : ∃ i < j + 1, s.mem (choiceBase m n E + i) = s.mem (choiceBase m n E + j) :=
            ⟨j, Nat.lt_succ_self j, rfl⟩
          simp only [hex, ↓reduceIte]
        · rw [Function.update_of_ne (by omega), hdel e heE]
          have hiff : (∃ i < j + 1, s.mem (choiceBase m n E + i) = e) ↔
              (∃ i < j, s.mem (choiceBase m n E + i) = e) := by
            constructor
            · rintro ⟨i, hi, hEq'⟩
              rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hlt | rfl
              · exact ⟨i, hlt, hEq'⟩
              · exact absurd hEq'.symm hEq
            · rintro ⟨i, hi, hEq'⟩; exact ⟨i, Nat.lt_succ_of_lt hi, hEq'⟩
          simp only [hiff])
    (n := k) (a := 0) (s := s)
    ⟨Nat.zero_add k, rfl, fun _ _ ↦ rfl, fun _ _ ↦ by simp⟩
  have hcost : memoryCost (iterate markChoiceStep ((m, n), E) k 0) s ≤ 2 * k := by
    have := memoryCost_iterate_le_of markChoiceStep 2 ((m, n), E)
      (fun _ t ↦ by
        unfold markChoiceStep
        exact le_trans (memoryCost_bind_le (memoryCost_read _ t).le fun _ t1 ↦
          memoryCost_bind_le (memoryCost_write _ _ t1).le fun _ t2 ↦ (memoryCost_pure _ t2).le)
          (by decide))
      k 0 s
    omega
  have hfst : (Memory.spec 0).clientResult s (iterate markChoiceStep ((m, n), E) k 0) = k := by
    omega
  rw [hfst] at hinv
  exact ⟨hinv.2.1, hinv.2.2.1, hinv.2.2.2, hcost⟩

private theorem unmarkChoice_spec {m n E k : ℕ} (s : Memory.State)
    (hch : ∀ j < k, s.mem (choiceBase m n E + j) < E) :
    let p := iterate unmarkChoiceStep ((m, n), E) k 0
    let s' := (Memory.spec 0).clientState s p
    s'.frontier = s.frontier ∧
    (∀ a, a < deletedBase m n E ∨ deletedBase m n E + E ≤ a → s'.mem a = s.mem a) ∧
    (∀ e < E, s'.mem (deletedBase m n E + e) =
      if ∃ j < k, s.mem (choiceBase m n E + j) = e then 0 else s.mem (deletedBase m n E + e)) ∧
    memoryCost p s ≤ 2 * k := by
  have hO := hrlqOdomOrder m n E
  have hinv := iterate_invariant_of unmarkChoiceStep ((m, n), E)
    (fun rem j t ↦ j + rem = k ∧ t.frontier = s.frontier ∧
      (∀ a, a < deletedBase m n E ∨ deletedBase m n E + E ≤ a → t.mem a = s.mem a) ∧
      (∀ e < E, t.mem (deletedBase m n E + e) =
        if ∃ i < j, s.mem (choiceBase m n E + i) = e then 0 else s.mem (deletedBase m n E + e)))
    (fun rem j t ⟨hsum, hfr, hpres, hdel⟩ ↦ by
      have hj : j < k := by omega
      have hread : t.mem (choiceBase m n E + j) = s.mem (choiceBase m n E + j) :=
        hpres _ (Or.inr (by have := hO.de_eq; omega))
      have he : s.mem (choiceBase m n E + j) < E := hch j hj
      unfold unmarkChoiceStep; simp only [client_simps, hread]
      refine ⟨by omega, hfr, fun a ha ↦ ?_, fun e heE ↦ ?_⟩
      · rw [Function.update_of_ne (by omega)]; exact hpres a ha
      · by_cases hEq : e = s.mem (choiceBase m n E + j)
        · subst hEq; simp only [Function.update_self]
          have hex : ∃ i < j + 1, s.mem (choiceBase m n E + i) = s.mem (choiceBase m n E + j) :=
            ⟨j, Nat.lt_succ_self j, rfl⟩
          simp only [hex, ↓reduceIte]
        · rw [Function.update_of_ne (by omega), hdel e heE]
          have hiff : (∃ i < j + 1, s.mem (choiceBase m n E + i) = e) ↔
              (∃ i < j, s.mem (choiceBase m n E + i) = e) := by
            constructor
            · rintro ⟨i, hi, hEq'⟩
              rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hlt | rfl
              · exact ⟨i, hlt, hEq'⟩
              · exact absurd hEq'.symm hEq
            · rintro ⟨i, hi, hEq'⟩; exact ⟨i, Nat.lt_succ_of_lt hi, hEq'⟩
          simp only [hiff])
    (n := k) (a := 0) (s := s)
    ⟨Nat.zero_add k, rfl, fun _ _ ↦ rfl, fun _ _ ↦ by simp⟩
  have hcost : memoryCost (iterate unmarkChoiceStep ((m, n), E) k 0) s ≤ 2 * k := by
    have := memoryCost_iterate_le_of unmarkChoiceStep 2 ((m, n), E)
      (fun _ t ↦ by
        unfold unmarkChoiceStep
        exact le_trans (memoryCost_bind_le (memoryCost_read _ t).le fun _ t1 ↦
          memoryCost_bind_le (memoryCost_write _ _ t1).le fun _ t2 ↦ (memoryCost_pure _ t2).le)
          (by decide))
      k 0 s
    omega
  have hfst : (Memory.spec 0).clientResult s (iterate unmarkChoiceStep ((m, n), E) k 0) = k := by
    omega
  rw [hfst] at hinv
  exact ⟨hinv.2.1, hinv.2.2.1, hinv.2.2.2, hcost⟩

/-! ### 4. Specification of `trySizeKProg` -/

/-- Specification of `trySizeKProg` for deletion size `k` (`k ≤ E`, `0 < E`). -/
theorem trySizeKProg_spec {m n k : ℕ} (I : HRLQInstance m n) (s : Memory.State)
    (hE : 0 < I.edges.card) (hk : k ≤ I.edges.card)
    (hA : Annotated I s)
    (hdel0 : ∀ e < I.edges.card, s.mem (deletedBase m n I.edges.card + e) = 0) :
    let E := I.edges.card
    let res := (Memory.spec 0).clientResult s (trySizeKProg (((m, n), E), k))
    let s' := (Memory.spec 0).clientState s (trySizeKProg (((m, n), E), k))
    res ≤ 1 ∧
    s'.frontier = s.frontier ∧
    (∀ a < deletedBase m n E, s'.mem a = s.mem a) ∧
    (∀ e < E, s'.mem (deletedBase m n E + e) = 0) ∧
    (res = 1 → I.IsFeasibleMatching (extractMatching E s') ∧
      I.envyPairCount (extractMatching E s') ≤ k) ∧
    (∀ B : Finset (Fin m × Fin n), B ⊆ I.edges → B.card = k →
      (∃ M, (I.deleteEdges B).IsFeasibleMatching M ∧ (I.deleteEdges B).IsEnvyFree M) →
      res = 1) ∧
    memoryCost (trySizeKProg (((m, n), E), k)) s ≤
      k + E ^ k * (2 * m + 5 * n + 25 * E + 21) := by
  set E := I.edges.card
  obtain ⟨hO_pos, hO_in, hO_er, hO_de, hO_ch, hO_mr⟩ := hrlqOdomOrder m n E
  obtain ⟨hfr0, hf0, hp0⟩ := hrlqFillRange_spec (choiceBase m n E) 0 k s
  set s0 := (Memory.spec 0).clientState s (hrlqFillRange ((choiceBase m n E, 0), k))
  have hA0 : Annotated I s0 := hA.of_agree_lt fun a ha ↦ by
    change a < deletedBase m n E at ha
    exact hp0 a (Or.inl (by omega))
  have hdel0' : ∀ e < E, s0.mem (deletedBase m n E + e) = 0 := fun e he ↦
    (hp0 _ (Or.inl (by omega))).trans (hdel0 e he)
  have hch0 : ∀ j < k, s0.mem (choiceBase m n E + j) < E := fun j hj ↦ by
    rw [hf0 j hj]; exact hE
  have hbase0 : baseEAt s0.mem (choiceBase m n E) E k = 0 :=
    baseEAt_zero fun j hj ↦ hf0 j hj
  have hwhile : ∀ rem (st : ℕ × ℕ) (t : Memory.State),
      st.1 ≤ 1 → st.2 ≤ 1 → (st.1 = 1 → st.2 = 0) →
      t.frontier = s.frontier →
      (∀ a < deletedBase m n E, t.mem a = s.mem a) →
      (∀ e < E, t.mem (deletedBase m n E + e) = 0) →
      (∀ j < k, t.mem (choiceBase m n E + j) < E) →
      (st.2 = 1 → I.IsFeasibleMatching (extractMatching E t) ∧
        I.envyPairCount (extractMatching E t) ≤ k) →
      (if 0 < st.1 then E ^ k - baseEAt t.mem (choiceBase m n E) E k else 0) ≤ rem →
      let p := boundedWhile (fun (_ : ((ℕ × ℕ) × ℕ) × ℕ) (st : ℕ × ℕ) ↦ 0 < st.1)
        trySizeKStep (((m, n), E), k) rem st
      let res := (Memory.spec 0).clientResult t p
      let t' := (Memory.spec 0).clientState t p
      res.1 = 0 ∧ res.2 ≤ 1 ∧ t'.frontier = s.frontier ∧
      (∀ a < deletedBase m n E, t'.mem a = s.mem a) ∧
      (∀ e < E, t'.mem (deletedBase m n E + e) = 0) ∧
      (res.2 = 1 → I.IsFeasibleMatching (extractMatching E t') ∧
        I.envyPairCount (extractMatching E t') ≤ k) ∧
      (∀ (v : ℕ), baseEAt t.mem (choiceBase m n E) E k ≤ v → v < E ^ k → 0 < st.1 →
        ∀ (B : Finset (Fin m × Fin n)), B ⊆ I.edges → B.card = k →
        (∃ (f : ℕ → ℕ), (∀ j < k, f j < E) ∧
          baseEAt (fun a ↦ f (a - choiceBase m n E)) (choiceBase m n E) E k = v ∧
          ∀ p ∈ I.edges, p ∈ B ↔ ∃ j < k, f j = edgeIdx I p) →
        (∃ M, (I.deleteEdges B).IsFeasibleMatching M ∧ (I.deleteEdges B).IsEnvyFree M) →
        res.2 = 1) ∧
      memoryCost p t ≤ rem * (2 * m + 5 * n + 25 * E + 21) := by
    intro rem
    induction rem with
    | zero =>
      intro st t _ hst2 _ hfr hpres hdel _ hfound hrank
      have hact0 : ¬ 0 < st.1 := by
        intro hpos
        simp only [hpos, ↓reduceIte] at hrank
        have := baseEAt_lt t.mem (choiceBase m n E) hE k
        omega
      simp only [boundedWhile, client_simps, Nat.zero_mul]
      exact ⟨by omega, hst2, hfr, hpres, hdel, hfound,
        fun _ _ _ hpos ↦ absurd hpos hact0, le_rfl⟩
    | succ rem ih =>
      intro st t hst1 hst2 hact_f hfr hpres hdel hch hfound hrank
      by_cases hact : 0 < st.1
      · have hAt : Annotated I t := hA.of_agree_lt fun a ha ↦ hpres a (by omega)
        obtain ⟨hfr1, hp1, hdel1, hcost1⟩ :=
          markChoice_spec (m := m) (n := n) (E := E) (k := k) t hch
        set t1 := (Memory.spec 0).clientState t (iterate markChoiceStep ((m, n), E) k 0)
        have hA1 : Annotated I t1 := hAt.of_agree_lt fun a ha ↦ hp1 a (Or.inl (by omega))
        obtain ⟨hok_le, hok_iff, hok_mat, hfr2, hp2, hcost2⟩ := yokoiDAProg_spec I t1 hA1
        set ok := (Memory.spec 0).clientResult t1 (yokoiDAProg ((m, n), E))
        set t2 := (Memory.spec 0).clientState t1 (yokoiDAProg ((m, n), E))
        change ∀ a < matchResBase m n E, t2.mem a = t1.mem a at hp2
        have hch2 : ∀ j < k, t2.mem (choiceBase m n E + j) < E := fun j hj ↦ by
          rw [hp2 _ (by omega), hp1 _ (Or.inr (by omega))]
          exact hch j hj
        obtain ⟨hfr3, hp3, hdel3, hcost3⟩ :=
          unmarkChoice_spec (m := m) (n := n) (E := E) (k := k) t2 hch2
        set t3 := (Memory.spec 0).clientState t2 (iterate unmarkChoiceStep ((m, n), E) k 0)
        have hpres3 : ∀ a < deletedBase m n E, t3.mem a = s.mem a := fun a ha ↦
          (hp3 a (Or.inl ha)).trans ((hp2 a (by omega)).trans
            ((hp1 a (Or.inl ha)).trans (hpres a ha)))
        have hdel3_zero : ∀ e < E, t3.mem (deletedBase m n E + e) = 0 := fun e he ↦ by
          rw [hdel3 e he]
          split_ifs with hex
          · rfl
          · rw [hp2 _ (by omega), hdel1 e he]
            have hiff : (∃ j < k, t.mem (choiceBase m n E + j) = e) ↔
                (∃ j < k, t2.mem (choiceBase m n E + j) = e) :=
              exists_congr fun j ↦ and_congr_right fun hj ↦ by
                rw [hp2 _ (by omega), hp1 _ (Or.inr (by omega))]
            have hnot : ¬ ∃ j < k, t.mem (choiceBase m n E + j) = e := mt hiff.1 hex
            simp only [hnot, ↓reduceIte]
            exact hdel e he
        have hch3_eq : ∀ j < k, t3.mem (choiceBase m n E + j) = t.mem (choiceBase m n E + j) :=
          fun j hj ↦ (hp3 _ (Or.inr (by omega))).trans
            ((hp2 _ (by omega)).trans (hp1 _ (Or.inr (by omega))))
        have hdel_card : (deletedEdgeSet I t1).card ≤ k := by
          let S_ch : Finset ℕ :=
            (Finset.univ : Finset (Fin k)).image fun j ↦ t.mem (choiceBase m n E + j.1)
          have hsub : (deletedEdgeSet I t1).image (edgeIdx I) ⊆ S_ch := by
            intro e he
            rcases Finset.mem_image.1 he with ⟨p, hp, rfl⟩
            rw [mem_deletedEdgeSet] at hp
            rcases hp with ⟨hrp, hpos⟩
            have hp_edge : p ∈ I.edges :=
              (I.mem_edges).2 ((I.acceptable_iff_mem_hospPref p.1 p.2).2 hrp)
            have he_lt : edgeIdx I p < E := edgeIdx_lt I hp_edge
            change 0 < t1.mem (deletedBase m n E + edgeIdx I p) at hpos
            rw [hdel1 _ he_lt] at hpos
            split_ifs at hpos with hex
            · rcases hex with ⟨j, hj, hEq⟩
              exact Finset.mem_image.2 ⟨⟨j, hj⟩, Finset.mem_univ _, hEq⟩
            · rw [hdel _ he_lt] at hpos; omega
          have hinj : Set.InjOn (edgeIdx I) (deletedEdgeSet I t1 : Set (Fin m × Fin n)) := by
            intro p hp q hq hEq
            rw [Finset.mem_coe, mem_deletedEdgeSet] at hp hq
            have hpe : p ∈ I.edges :=
              (I.mem_edges).2 ((I.acceptable_iff_mem_hospPref p.1 p.2).2 hp.1)
            have hqe : q ∈ I.edges :=
              (I.mem_edges).2 ((I.acceptable_iff_mem_hospPref q.1 q.2).2 hq.1)
            exact edgeIdx_injOn I hpe hqe hEq
          calc (deletedEdgeSet I t1).card
              = ((deletedEdgeSet I t1).image (edgeIdx I)).card :=
                  (Finset.card_image_of_injOn hinj).symm
            _ ≤ S_ch.card := Finset.card_le_card hsub
            _ ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_image_le
            _ = k := by simp
        have hM3_eq : extractMatching (m := m) (n := n) E t3 =
            extractMatching (m := m) (n := n) E t2 := by
          ext r
          rw [extractMatching_hospital, extractMatching_hospital, hp3 _ (Or.inr (by omega))]
        have hstep_cost : memoryCost (trySizeKStep ((((m, n), E), k), st)) t ≤
            2 * m + 5 * n + 25 * E + 21 := by
          unfold trySizeKStep
          rw [memoryCost_bind', memoryCost_read]
          have hst0 : (Memory.spec 0).clientState t (Memory.read 0) = t := by
            simp only [client_simps]
          rw [hst0, memoryCost_bind']
          change 1 + (memoryCost (iterate markChoiceStep ((m, n), E) k 0) t +
            memoryCost (do
              let ok ← yokoiDAProg ((m, n), E)
              let _ ← iterate unmarkChoiceStep ((m, n), E) k 0
              if ok = 1 then pure (0, 1)
              else
                let carryRes ← iterate incOdomStep ((m, n), E) k (0, 1)
                if carryRes.2 = 1 then pure (0, 0) else pure (1, 0)) t1) ≤ _
          rw [memoryCost_bind']
          change 1 + (memoryCost (iterate markChoiceStep ((m, n), E) k 0) t +
            (memoryCost (yokoiDAProg ((m, n), E)) t1 +
              memoryCost (do
                let _ ← iterate unmarkChoiceStep ((m, n), E) k 0
                if ok = 1 then pure (0, 1)
                else
                  let carryRes ← iterate incOdomStep ((m, n), E) k (0, 1)
                  if carryRes.2 = 1 then pure (0, 0) else pure (1, 0)) t2)) ≤ _
          rw [memoryCost_bind']
          change 1 + (memoryCost (iterate markChoiceStep ((m, n), E) k 0) t +
            (memoryCost (yokoiDAProg ((m, n), E)) t1 +
              (memoryCost (iterate unmarkChoiceStep ((m, n), E) k 0) t2 +
                memoryCost (if ok = 1 then pure (0, 1)
                else do
                  let carryRes ← iterate incOdomStep ((m, n), E) k (0, 1)
                  if carryRes.2 = 1 then pure (0, 0) else pure (1, 0)) t3))) ≤ _
          have htail : memoryCost (if ok = 1 then pure (0, 1)
              else do
                let carryRes ← iterate incOdomStep ((m, n), E) k (0, 1)
                if carryRes.2 = 1 then pure (0, 0) else pure (1, 0)) t3 ≤ 2 * k := by
            split_ifs
            · exact (memoryCost_pure _ t3).le.trans (Nat.zero_le _)
            · rw [memoryCost_bind']
              have h4 := (incOdom_spec (m := m) (n := n) hE hk t3).2.2.2.2.2.2
              have h5 : memoryCost (if ((Memory.spec 0).clientResult t3
                  (iterate incOdomStep ((m, n), E) k (0, 1))).2 = 1 then pure (0, 0)
                  else pure (1, 0))
                  ((Memory.spec 0).clientState t3
                    (iterate incOdomStep ((m, n), E) k (0, 1))) ≤ 0 := by
                split_ifs <;> exact (memoryCost_pure _ _).le
              omega
          change memoryCost (yokoiDAProg ((m, n), E)) t1 ≤ 2 * m + 5 * n + 19 * (E + 1) at hcost2
          omega
        by_cases hok1 : ok = 1
        · have hfeas_envy : I.IsFeasibleMatching (extractMatching E t3) ∧
              I.envyPairCount (extractMatching E t3) ≤ k := by
            rw [hM3_eq]
            obtain ⟨hfM, hefM⟩ := hok_mat hok1
            have hle := I.envyPairCount_le_of_deleteEdges_isEnvyFree hfM hefM
            exact ⟨hle.1, hle.2.trans hdel_card⟩
          have hstep_res : (Memory.spec 0).clientResult t (trySizeKStep ((((m, n), E), k), st)) =
                (0, 1) ∧
              (Memory.spec 0).clientState t (trySizeKStep ((((m, n), E), k), st)) = t3 := by
            have hok1' := hok1
            simp only [ok, t1, StateTransitionSpec.clientState] at hok1'
            unfold trySizeKStep
            simp only [client_simps, hok1', ↓reduceIte]
            exact ⟨trivial, rfl⟩
          have hrec := ih (0, 1) t3 (Nat.zero_le 1) le_rfl (fun h ↦ absurd h (by decide))
            (hfr3.trans (hfr2.trans (hfr1.trans hfr))) hpres3 hdel3_zero
            (fun j hj ↦ by rw [hch3_eq j hj]; exact hch j hj) (fun _ ↦ hfeas_envy)
            (by simp)
          simp only [boundedWhile, hact, ↓reduceIte, client_simps, hstep_res.1, hstep_res.2]
          refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, hrec.2.2.2.2.1, hrec.2.2.2.2.2.1,
            fun _ _ _ _ _ _ _ _ _ ↦ ?_, ?_⟩
          · have : (Memory.spec 0).clientResult t3
                (boundedWhile (fun (_ : ((ℕ × ℕ) × ℕ) × ℕ) (st : ℕ × ℕ) ↦ 0 < st.1)
                  trySizeKStep (((m, n), E), k) rem (0, 1)) = (0, 1) := by
              cases rem <;> simp [boundedWhile, client_simps]
            simp [this]
          · have hrec_c := hrec.2.2.2.2.2.2.2
            have : (rem + 1) * (2 * m + 5 * n + 25 * E + 21) =
                (2 * m + 5 * n + 25 * E + 21) + rem * (2 * m + 5 * n + 25 * E + 21) := by ring
            omega
        · obtain ⟨_, hcarry_le, hfr4, hp4, hch4, hodom4, _⟩ :=
            incOdom_spec (m := m) (n := n) hE hk t3
          set carryRes := (Memory.spec 0).clientResult t3 (iterate incOdomStep ((m, n), E) k (0, 1))
          set t4 := (Memory.spec 0).clientState t3 (iterate incOdomStep ((m, n), E) k (0, 1))
          have hbase3 : baseEAt t3.mem (choiceBase m n E) E k =
              baseEAt t.mem (choiceBase m n E) E k := baseEAt_congr hch3_eq
          rw [hbase3] at hodom4
          have hstep_res : (Memory.spec 0).clientResult t (trySizeKStep ((((m, n), E), k), st)) =
                (if carryRes.2 = 1 then (0, 0) else (1, 0)) ∧
              (Memory.spec 0).clientState t (trySizeKStep ((((m, n), E), k), st)) = t4 := by
            have hok1' := hok1
            simp only [ok, t1, StateTransitionSpec.clientState] at hok1'
            unfold trySizeKStep
            simp only [client_simps, hok1', ↓reduceIte]
            by_cases hc : carryRes.2 = 1
            · have hc' := hc
              simp only [carryRes, t3, t2, t1, StateTransitionSpec.clientState] at hc'
              simp only [hc, hc', ↓reduceIte, client_simps]
              exact ⟨trivial, rfl⟩
            · have hc' := hc
              simp only [carryRes, t3, t2, t1, StateTransitionSpec.clientState] at hc'
              simp only [hc, hc', ↓reduceIte, client_simps]
              exact ⟨trivial, rfl⟩
          have hpres4 : ∀ a < deletedBase m n E, t4.mem a = s.mem a := fun a ha ↦
            (hp4 a (Or.inl (by omega))).trans (hpres3 a ha)
          have hdel4 : ∀ e < E, t4.mem (deletedBase m n E + e) = 0 := fun e he ↦
            (hp4 _ (Or.inl (by omega))).trans (hdel3_zero e he)
          have hch4' : ∀ j < k, t4.mem (choiceBase m n E + j) < E := fun j hj ↦
            hch4 j hj (by rw [hch3_eq j hj]; exact hch j hj)
          have hcur_not_ex : ∀ (B : Finset (Fin m × Fin n)), B ⊆ I.edges → B.card = k →
              (∃ (f : ℕ → ℕ), (∀ j < k, f j < E) ∧
                baseEAt (fun a ↦ f (a - choiceBase m n E)) (choiceBase m n E) E k =
                  baseEAt t.mem (choiceBase m n E) E k ∧
                ∀ p ∈ I.edges, p ∈ B ↔ ∃ j < k, f j = edgeIdx I p) →
              ¬ ∃ M, (I.deleteEdges B).IsFeasibleMatching M ∧ (I.deleteEdges B).IsEnvyFree M := by
            rintro B hB _ ⟨f, hf_lt, hf_base, hf_iff⟩ hex
            have hf_eq : ∀ j < k, t.mem (choiceBase m n E + j) = f j := fun j hj ↦ by
              have := baseEAt_eq_imp_digits (m₁ := t.mem)
                (m₂ := fun a ↦ f (a - choiceBase m n E)) hE hch
                (fun i hi ↦ by simpa [Nat.add_sub_cancel_left] using hf_lt i hi) hf_base.symm j hj
              simpa [Nat.add_sub_cancel_left] using this
            have hB_eq : deletedEdgeSet I t1 = B := by
              ext p
              rw [mem_deletedEdgeSet]
              constructor
              · rintro ⟨hrp, hpos⟩
                have hp_e : p ∈ I.edges :=
                  (I.mem_edges).2 ((I.acceptable_iff_mem_hospPref p.1 p.2).2 hrp)
                have he_lt := edgeIdx_lt I hp_e
                change 0 < t1.mem (deletedBase m n E + edgeIdx I p) at hpos
                rw [hdel1 _ he_lt] at hpos
                split_ifs at hpos with hex'
                · rcases hex' with ⟨j, hj, hEq⟩
                  exact (hf_iff p hp_e).2 ⟨j, hj, (hf_eq j hj).symm.trans hEq⟩
                · rw [hdel _ he_lt] at hpos; omega
              · intro hpB
                have hp_e : p ∈ I.edges := hB hpB
                have hrp : p.1 ∈ I.hospPref p.2 :=
                  (I.acceptable_iff_mem_hospPref p.1 p.2).1 ((I.mem_edges).1 hp_e)
                refine ⟨hrp, ?_⟩
                change 0 < t1.mem (deletedBase m n E + edgeIdx I p)
                rw [hdel1 _ (edgeIdx_lt I hp_e)]
                obtain ⟨j, hj, hfj⟩ := (hf_iff p hp_e).1 hpB
                have hex' : ∃ j < k, t.mem (choiceBase m n E + j) = edgeIdx I p :=
                  ⟨j, hj, (hf_eq j hj).trans hfj⟩
                simp only [hex', ↓reduceIte]
                exact Nat.zero_lt_one
            rw [← hB_eq] at hex
            exact hok1 (hok_iff.2 hex)
          have hrank_next : (if 0 < (if carryRes.2 = 1 then (0, 0) else (1, 0)).1
              then E ^ k - baseEAt t4.mem (choiceBase m n E) E k else 0) ≤ rem := by
            simp only [hact, ↓reduceIte] at hrank
            by_cases hc : carryRes.2 = 1
            · simp [hc]
            · simp only [hc, ↓reduceIte, Nat.zero_lt_one]
              have hc0 : carryRes.2 = 0 := by omega
              rw [hc0, zero_mul, add_zero] at hodom4
              omega
          have hrec := ih (if carryRes.2 = 1 then (0, 0) else (1, 0)) t4
            (by split_ifs <;> decide) (by split_ifs <;> decide) (by split_ifs <;> simp)
            (hfr4.trans (hfr3.trans (hfr2.trans (hfr1.trans hfr)))) hpres4 hdel4 hch4'
            (by split_ifs <;> intro h <;> exact absurd h (by decide)) hrank_next
          simp only [boundedWhile, hact, ↓reduceIte, client_simps, hstep_res.1, hstep_res.2]
          refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, hrec.2.2.2.2.1, hrec.2.2.2.2.2.1, ?_,
            ?_⟩
          · intro v hv_ge hv_lt _ B hB hBcard hrep hex
            rcases Nat.eq_or_lt_of_le hv_ge with rfl | hv_gt
            · exact absurd hex (hcur_not_ex B hB hBcard hrep)
            · by_cases hc : carryRes.2 = 1
              · rw [hc, one_mul] at hodom4; omega
              · have hc0 : carryRes.2 = 0 := by omega
                rw [hc0, zero_mul, add_zero] at hodom4
                exact hrec.2.2.2.2.2.2.1 v (by omega) hv_lt (by simp [hc]) B hB hBcard hrep hex
          · have hrec_c := hrec.2.2.2.2.2.2.2
            have : (rem + 1) * (2 * m + 5 * n + 25 * E + 21) =
                (2 * m + 5 * n + 25 * E + 21) + rem * (2 * m + 5 * n + 25 * E + 21) := by ring
            omega
      · simp only [boundedWhile, hact, ↓reduceIte, client_simps]
        exact ⟨by omega, hst2, hfr, hpres, hdel, hfound,
          fun _ _ _ hpos ↦ hpos.elim, Nat.zero_le _⟩
  have hfin := hwhile (E ^ k) (1, 0) s0 le_rfl (Nat.zero_le 1) (fun _ ↦ rfl) hfr0
    (fun a ha ↦ hp0 a (Or.inl (by omega)))
    hdel0' hch0 (fun h ↦ absurd h (by decide)) (by rw [hbase0]; simp)
  have hcost_all : memoryCost (trySizeKProg (((m, n), E), k)) s ≤
      k + E ^ k * (2 * m + 5 * n + 25 * E + 21) := by
    unfold trySizeKProg
    dsimp only
    rw [memoryCost_bind']
    have h1 := memoryCost_hrlqFillRange_le ((choiceBase m n E, 0), k) s
    change memoryCost (hrlqFillRange ((choiceBase m n E, 0), k)) s +
        memoryCost (do
          let res ← boundedWhile (fun (_ : ((ℕ × ℕ) × ℕ) × ℕ) (st : ℕ × ℕ) ↦ 0 < st.1)
            trySizeKStep (((m, n), E), k) (E ^ k) (1, 0)
          pure res.2) s0 ≤ _
    rw [memoryCost_bind']
    have h2 := hfin.2.2.2.2.2.2.2
    have h3 := (memoryCost_pure
      ((Memory.spec 0).clientResult s0
        (boundedWhile (fun (_ : ((ℕ × ℕ) × ℕ) × ℕ) (st : ℕ × ℕ) ↦ 0 < st.1)
          trySizeKStep (((m, n), E), k) (E ^ k) (1, 0))).2
      ((Memory.spec 0).clientState s0
        (boundedWhile (fun (_ : ((ℕ × ℕ) × ℕ) × ℕ) (st : ℕ × ℕ) ↦ 0 < st.1)
          trySizeKStep (((m, n), E), k) (E ^ k) (1, 0)))).le
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hcost_all⟩
  · unfold trySizeKProg; simp only [client_simps]; exact hfin.2.1
  · unfold trySizeKProg; simp only [client_simps]; exact hfin.2.2.1
  · unfold trySizeKProg; simp only [client_simps]; exact hfin.2.2.2.1
  · unfold trySizeKProg; simp only [client_simps]; exact hfin.2.2.2.2.1
  · unfold trySizeKProg; simp only [client_simps]; exact hfin.2.2.2.2.2.1
  intro B hB hBcard hex
  unfold trySizeKProg; simp only [client_simps]
  let L := B.toList
  have hLlen : L.length = k := by simp [L, hBcard]
  let f : ℕ → ℕ := fun j ↦ if hj : j < L.length then edgeIdx I (L[j]'hj) else 0
  have hf_lt : ∀ j < k, f j < E := fun j hj ↦ by
    have hjL : j < L.length := by omega
    simp only [f, hjL, ↓reduceDIte]
    exact edgeIdx_lt I (hB (Finset.mem_toList.1 (List.getElem_mem hjL)))
  let v := baseEAt (fun a ↦ f (a - choiceBase m n E)) (choiceBase m n E) E k
  have hv_lt : v < E ^ k := baseEAt_lt _ (choiceBase m n E) hE k
  refine hfin.2.2.2.2.2.2.1 v (by rw [hbase0]; exact Nat.zero_le _) hv_lt Nat.zero_lt_one
    B hB hBcard ⟨f, hf_lt, rfl, fun p hp ↦ ?_⟩ hex
  constructor
  · intro hpB
    have hmemL : p ∈ L := Finset.mem_toList.2 hpB
    obtain ⟨j, hjL, hjEq⟩ := List.mem_iff_getElem.1 hmemL
    exact ⟨j, by omega, by simp [f, hjL, hjEq]⟩
  · rintro ⟨j, hj, hfj⟩
    have hjL : j < L.length := by omega
    simp only [f, hjL, ↓reduceDIte] at hfj
    have hLj_B : L[j]'hjL ∈ B := Finset.mem_toList.1 (List.getElem_mem hjL)
    have hEq := edgeIdx_injOn I (hB hLj_B) hp hfj
    rwa [← hEq]

/-! ### 5. Exact-Basis Word-RAM Realization and History Validity of `trySizeKProg` -/

private theorem markChoiceStep_realizes :
    Realizes .exact markChoiceStep (WordEncoding.encode (α := ((ℕ × ℕ) × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d s ↦
        let m := d.1.1.1; let n := d.1.1.2; let E := d.1.2; let j := d.2
        Fits w (hrlqWorkspace m n E) ∧ j < E ∧ s.mem (choiceBase m n E + j) < E)
      (fun _ _ ↦ 0) := by
  unfold markChoiceStep
  realize
  all_goals
    rcases d with ⟨⟨⟨m, n⟩, E⟩, j⟩
    dsimp only at *
    obtain ⟨hw, hj, he⟩ := h
    obtain ⟨hO_pos, hO_in, hO_er, hO_de, hO_ch, hO_mr⟩ := hrlqOdomOrder m n E
    first | omega | exact hw.of_le (by omega)

private theorem unmarkChoiceStep_realizes :
    Realizes .exact unmarkChoiceStep (WordEncoding.encode (α := ((ℕ × ℕ) × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d s ↦
        let m := d.1.1.1; let n := d.1.1.2; let E := d.1.2; let j := d.2
        Fits w (hrlqWorkspace m n E) ∧ j < E ∧ s.mem (choiceBase m n E + j) < E)
      (fun _ _ ↦ 0) := by
  unfold unmarkChoiceStep
  realize
  all_goals
    rcases d with ⟨⟨⟨m, n⟩, E⟩, j⟩
    dsimp only at *
    obtain ⟨hw, hj, he⟩ := h
    obtain ⟨hO_pos, hO_in, hO_er, hO_de, hO_ch, hO_mr⟩ := hrlqOdomOrder m n E
    first | omega | exact hw.of_le (by omega)

private theorem incOdomStep_realizes :
    Realizes .exact incOdomStep (WordEncoding.encode (α := ((ℕ × ℕ) × ℕ) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w d _ ↦
        let m := d.1.1.1; let n := d.1.1.2; let E := d.1.2; let j := d.2.1
        Fits w (hrlqWorkspace m n E) ∧ 0 < E ∧ j < E)
      (fun _ _ ↦ 0) := by
  unfold incOdomStep
  realize
  all_goals
    rcases d with ⟨⟨⟨m, n⟩, E⟩, ⟨j, carry⟩⟩
    dsimp only at *
    obtain ⟨hw, hE, hj⟩ := h
    obtain ⟨hO_pos, hO_in, hO_er, hO_de, hO_ch, hO_mr⟩ := hrlqOdomOrder m n E
    first | omega | exact hw.of_le (by omega)

private theorem trySizeKStep_realizes :
    Realizes .exact trySizeKStep (WordEncoding.encode (α := (((ℕ × ℕ) × ℕ) × ℕ) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w d s ↦
        let m := d.1.1.1.1; let n := d.1.1.1.2; let E := d.1.1.2; let k := d.1.2
        ∃ (I : HRLQInstance m n), I.edges.card = E ∧ 0 < E ∧ k ≤ E ∧
          Fits w (hrlqWordBound I) ∧ Annotated I s ∧
          (∀ j < k, s.mem (choiceBase m n E + j) < E))
      (fun _ _ ↦ 0) := by
  unfold trySizeKStep
  realize [markChoiceStep_realizes, yokoiDAProg_realizes, unmarkChoiceStep_realizes,
    incOdomStep_realizes]
  all_goals
    rcases d with ⟨⟨⟨⟨m, n⟩, E⟩, k⟩, st⟩
    dsimp only at *
    rcases h with ⟨I, hE, hEpos, hk, hw, hA, hch⟩
    subst hE
    have hw_ws : Fits w (hrlqWorkspace m n I.edges.card) := hw.of_le (Nat.le_max_left _ _)
    obtain ⟨hO_pos, hO_in, hO_er, hO_de, hO_ch, hO_mr⟩ := hrlqOdomOrder m n I.edges.card
    try exact hw_ws.of_le (by omega)
  · refine iterationSafe_of_stepInv _ _ w _
      (fun rem j t ↦ j + rem = k ∧
        ∀ i < k, t.mem (choiceBase m n I.edges.card + i) =
          s.mem (choiceBase m n I.edges.card + i)) ?_ ?_
    · intro rem j t ⟨hsum, hch_eq⟩
      dsimp only
      refine ⟨⟨hw_ws, by omega, by rw [hch_eq j (by omega)]; exact hch j (by omega)⟩,
        by unfold markChoiceStep; simp only [client_simps]; omega, fun i hi ↦ ?_⟩
      unfold markChoiceStep; simp only [client_simps]
      have he : t.mem (choiceBase m n I.edges.card + j) < I.edges.card := by
        rw [hch_eq j (by omega)]; exact hch j (by omega)
      rw [Function.update_of_ne (by omega)]
      exact hch_eq i hi
    · exact ⟨Nat.zero_add _, fun _ _ ↦ rfl⟩
  · obtain ⟨_, hp1, _, _⟩ := markChoice_spec (m := m) (n := n)
      (E := I.edges.card) (k := k) s hch
    exact ⟨I, rfl, hw, hA.of_agree_lt fun a ha ↦ hp1 a (Or.inl (by omega))⟩
  · obtain ⟨_, hp1, _, _⟩ := markChoice_spec (m := m) (n := n)
      (E := I.edges.card) (k := k) s hch
    set s1 := (Memory.spec 0).clientState s
      (iterate markChoiceStep ((m, n), I.edges.card) k 0)
    have hA1 : Annotated I s1 := hA.of_agree_lt fun a ha ↦ hp1 a (Or.inl (by omega))
    obtain ⟨_, _, _, _, hp2, _⟩ := yokoiDAProg_spec I s1 hA1
    set s2 := (Memory.spec 0).clientState s1 (yokoiDAProg ((m, n), I.edges.card))
    have hch2 : ∀ i < k, s2.mem (choiceBase m n I.edges.card + i) <
        I.edges.card := fun i hi ↦ by
      rw [hp2 _ (by omega), hp1 _ (Or.inr (by omega))]
      exact hch i hi
    refine iterationSafe_of_stepInv _ _ w _
      (fun rem j t ↦ j + rem = k ∧
        ∀ i < k, t.mem (choiceBase m n I.edges.card + i) =
          s2.mem (choiceBase m n I.edges.card + i)) ?_ ?_
    · intro rem j t ⟨hsum, hch_eq⟩
      dsimp only
      refine ⟨⟨hw_ws, by omega, by rw [hch_eq j (by omega)]; exact hch2 j (by omega)⟩,
        by unfold unmarkChoiceStep; simp only [client_simps]; omega, fun i hi ↦ ?_⟩
      unfold unmarkChoiceStep; simp only [client_simps]
      have he : t.mem (choiceBase m n I.edges.card + j) < I.edges.card := by
        rw [hch_eq j (by omega)]; exact hch2 j (by omega)
      rw [Function.update_of_ne (by omega)]
      exact hch_eq i hi
    · exact ⟨Nat.zero_add _, fun _ _ ↦ rfl⟩
  · refine iterationSafe_of_stepInv _ _ w _
      (fun rem (jc : ℕ × ℕ) _ ↦ jc.1 + rem = k) ?_ ?_
    · intro rem jc t hsum
      dsimp only
      refine ⟨⟨hw_ws, hEpos, by omega⟩, ?_⟩
      unfold incOdomStep; simp only [client_simps]
      split_ifs <;> simp only [client_simps] <;> omega
    · exact Nat.zero_add _

/-- Exact-basis Word-RAM realization certificate for `trySizeKProg`. -/
theorem trySizeKProg_realizes :
    Realizes .exact trySizeKProg (WordEncoding.encode (α := ((ℕ × ℕ) × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d s ↦
        let m := d.1.1.1; let n := d.1.1.2; let E := d.1.2; let k := d.2
        ∃ (I : HRLQInstance m n), I.edges.card = E ∧ 0 < E ∧ k ≤ E ∧
          Fits w (hrlqWordBound I) ∧ Annotated I s)
      (fun _ _ ↦ 0) := by
  unfold trySizeKProg
  realize [hrlqFillRange_realizes, trySizeKStep_realizes]
  all_goals
    rcases d with ⟨⟨⟨m, n⟩, E⟩, k⟩
    dsimp only at *
    rcases h with ⟨I, hE, hEpos, hk, hw, hA⟩
    subst hE
    have hw_ws : Fits w (hrlqWorkspace m n I.edges.card) := hw.of_le (Nat.le_max_left _ _)
    obtain ⟨hO_pos, hO_in, hO_er, hO_de, hO_ch, hO_mr⟩ := hrlqOdomOrder m n I.edges.card
    try exact hw_ws.of_le (by omega)
  · intro _
    obtain ⟨_, hf0, hp0⟩ := hrlqFillRange_spec (choiceBase m n I.edges.card) 0 k s
    refine whileSafe_of_rank_odom
      (fun (_ : ℕ × ℕ) t ↦ Annotated I t ∧
        ∀ j < k, t.mem (choiceBase m n I.edges.card + j) < I.edges.card)
      (fun (st : ℕ × ℕ) t ↦
        if 0 < st.1 then I.edges.card ^ k -
          baseEAt t.mem (choiceBase m n I.edges.card) I.edges.card k else 0)
      (fun st t _ hzero hg ↦ by
        simp only [hg, ↓reduceIte] at hzero
        have := baseEAt_lt t.mem (choiceBase m n I.edges.card) hEpos k
        omega)
      (fun st t ⟨hAt, hcht⟩ hg _ ↦ by
        refine ⟨⟨I, rfl, hEpos, hk, hw, hAt, hcht⟩, ?_, ?_⟩
        · obtain ⟨_, hp1, _, _⟩ := markChoice_spec (m := m) (n := n)
            (E := I.edges.card) (k := k) t hcht
          set t1 := (Memory.spec 0).clientState t (iterate markChoiceStep ((m, n),
            I.edges.card) k 0)
          have hA1 : Annotated I t1 := hAt.of_agree_lt fun a ha ↦ hp1 a (Or.inl (by omega))
          obtain ⟨_, _, _, _, hp2, _⟩ := yokoiDAProg_spec I t1 hA1
          set ok := (Memory.spec 0).clientResult t1 (yokoiDAProg ((m, n), I.edges.card))
          set t2 := (Memory.spec 0).clientState t1 (yokoiDAProg ((m, n), I.edges.card))
          have hch2 : ∀ j < k, t2.mem (choiceBase m n I.edges.card + j) <
              I.edges.card := fun j hj ↦ by
            rw [hp2 _ (by omega), hp1 _ (Or.inr (by omega))]
            exact hcht j hj
          obtain ⟨_, hp3, _, _⟩ := unmarkChoice_spec (m := m) (n := n)
            (E := I.edges.card) (k := k) t2 hch2
          set t3 := (Memory.spec 0).clientState t2
            (iterate unmarkChoiceStep ((m, n), I.edges.card) k 0)
          have hA3 : Annotated I t3 := hA1.of_agree_lt fun a ha ↦
            (hp3 a (Or.inl (by omega))).trans (hp2 a (by omega))
          have hch3 : ∀ j < k, t3.mem (choiceBase m n I.edges.card + j) <
              I.edges.card := fun j hj ↦ by
            rw [hp3 _ (Or.inr (by omega))]; exact hch2 j hj
          unfold trySizeKStep; simp only [client_simps]
          split_ifs
          · simp only [client_simps]; exact ⟨hA3, hch3⟩
          · simp only [client_simps]
            obtain ⟨_, _, _, hp4, hch4, _, _⟩ :=
              incOdom_spec (m := m) (n := n) hEpos hk t3
            split_ifs <;> simp only [client_simps] <;>
              exact ⟨hA3.of_agree_lt fun a ha ↦ hp4 a (Or.inl (by omega)),
                fun j hj ↦ hch4 j hj (hch3 j hj)⟩
        · obtain ⟨_, hp1, _, _⟩ := markChoice_spec (m := m) (n := n)
            (E := I.edges.card) (k := k) t hcht
          set t1 := (Memory.spec 0).clientState t (iterate markChoiceStep ((m, n),
            I.edges.card) k 0)
          have hA1 : Annotated I t1 := hAt.of_agree_lt fun a ha ↦ hp1 a (Or.inl (by omega))
          obtain ⟨_, _, _, _, hp2, _⟩ := yokoiDAProg_spec I t1 hA1
          set ok := (Memory.spec 0).clientResult t1 (yokoiDAProg ((m, n), I.edges.card))
          set t2 := (Memory.spec 0).clientState t1 (yokoiDAProg ((m, n), I.edges.card))
          have hch2 : ∀ j < k, t2.mem (choiceBase m n I.edges.card + j) <
              I.edges.card := fun j hj ↦ by
            rw [hp2 _ (by omega), hp1 _ (Or.inr (by omega))]
            exact hcht j hj
          obtain ⟨_, hp3, _, _⟩ := unmarkChoice_spec (m := m) (n := n)
            (E := I.edges.card) (k := k) t2 hch2
          set t3 := (Memory.spec 0).clientState t2
            (iterate unmarkChoiceStep ((m, n), I.edges.card) k 0)
          have hbase3 : baseEAt t3.mem (choiceBase m n I.edges.card) I.edges.card k =
              baseEAt t.mem (choiceBase m n I.edges.card) I.edges.card k :=
            baseEAt_congr fun j hj ↦
              (hp3 _ (Or.inr (by omega))).trans
                ((hp2 _ (by omega)).trans (hp1 _ (Or.inr (by omega))))
          have hlt := baseEAt_lt t.mem (choiceBase m n I.edges.card) hEpos k
          unfold trySizeKStep; simp only [client_simps, hg, ↓reduceIte]
          by_cases hok1 : ok = 1
          · simp only [ok, t1, StateTransitionSpec.clientState] at hok1
            simp only [hok1, ↓reduceIte, client_simps]; simp; omega
          · simp only [ok, t1, StateTransitionSpec.clientState] at hok1
            simp only [hok1, ↓reduceIte, client_simps]
            by_cases hc : ((Memory.spec 0).clientResult t3
                (iterate incOdomStep ((m, n), I.edges.card) k (0, 1))).2 = 1
            · simp only [t3, t2, t1, StateTransitionSpec.clientState] at hc
              simp only [hc, ↓reduceIte, client_simps]; simp; omega
            · have hc' := hc
              simp only [t3, t2, t1, StateTransitionSpec.clientState] at hc'
              simp only [hc', ↓reduceIte, client_simps]
              obtain ⟨_, hcarry_le, _, _, _, hodom4, _⟩ :=
                incOdom_spec (m := m) (n := n) hEpos hk t3
              have hc0 : ((Memory.spec 0).clientResult t3
                  (iterate incOdomStep ((m, n), I.edges.card) k (0, 1))).2 = 0 := by omega
              rw [hc0, zero_mul, add_zero, hbase3] at hodom4
              simp only [Nat.zero_lt_one, ↓reduceIte]
              change I.edges.card ^ k - baseEAt
                  ((Memory.spec 0).clientState t3
                    (iterate incOdomStep ((m, n), I.edges.card) k (0, 1))).mem
                  (choiceBase m n I.edges.card) I.edges.card k < _
              omega)
      ⟨hA.of_agree_lt fun a ha ↦ hp0 a (Or.inl (by omega)),
        fun j hj ↦ by rw [hf0 j hj]; exact hEpos⟩
      (by simp only [Nat.zero_lt_one, ↓reduceIte]; exact Nat.sub_le _ _)

/-- Memory-safety history validity of `trySizeKProg`. -/
theorem validHistory_trySizeKProg {m n w k : ℕ} (I : HRLQInstance m n) {t : Memory.State}
    (hw : Fits w (hrlqWordBound I)) (hEpos : 0 < I.edges.card) (hk : k ≤ I.edges.card)
    (hAt : Annotated I t) (hready : MemReady w m n I.edges.card t) :
    (Memory.spec w).ValidHistory t
      ((Memory.spec w).clientHistory t (trySizeKProg (((m, n), I.edges.card), k))) := by
  set E := I.edges.card
  obtain ⟨hO_pos, hO_in, hO_er, hO_de, hO_ch, hO_mr⟩ := hrlqOdomOrder m n E
  have hw_ws : Fits w (hrlqWorkspace m n E) := hw.of_le (Nat.le_max_left _ _)
  have hwf_upd : ∀ {u : Memory.State} {a v : ℕ},
      Memory.WellFormed w u → Fits w v →
      Memory.WellFormed w { u with mem := Function.update u.mem a v } :=
    fun {_ a _} hwf hv ↦ ⟨hwf.1, fun x ↦ by
      dsimp only
      by_cases h : x = a
      · subst h; simpa using hv
      · rw [Function.update_of_ne h]; exact hwf.2 x⟩
  have hwf_fill : ∀ {base val len : ℕ} {u : Memory.State},
      Memory.WellFormed w u → Fits w val →
      Memory.WellFormed w ((Memory.spec 0).clientState u (hrlqFillRange ((base, val), len))) := by
    intro base val len u hwf hv
    obtain ⟨hfr, hf, hp⟩ := hrlqFillRange_spec base val len u
    refine ⟨hfr ▸ hwf.1, fun a ↦ ?_⟩
    by_cases ha : base ≤ a ∧ a < base + len
    · have hEq : a = base + (a - base) := by omega
      rw [hEq, hf _ (by omega)]; exact hv
    · rw [hp a (by omega)]; exact hwf.2 a
  have hwf_of_vh : ∀ {α : Type} {p : Memory.Prog α} {u : Memory.State},
      Memory.WellFormed w u →
      (Memory.spec w).ValidHistory u ((Memory.spec w).clientHistory u p) →
      Memory.WellFormed w ((Memory.spec 0).clientState u p) :=
    fun hwf hvh ↦ wellFormed_clientState hwf hvh
  have hvh_mark : ∀ (u : Memory.State), Memory.WellFormed w u → hrlqWorkspace m n E ≤ u.frontier →
      (∀ j < k, u.mem (choiceBase m n E + j) < E) →
      (Memory.spec w).ValidHistory u
        ((Memory.spec w).clientHistory u (iterate markChoiceStep ((m, n), E) k 0)) ∧
      Memory.WellFormed w
        ((Memory.spec 0).clientState u (iterate markChoiceStep ((m, n), E) k 0)) := by
    intro u hwf hfr hch
    suffices h : ∀ rem j (u' : Memory.State), j + rem = k →
        Memory.WellFormed w u' → hrlqWorkspace m n E ≤ u'.frontier →
        (∀ i < k, u'.mem (choiceBase m n E + i) < E) →
        (Memory.spec w).ValidHistory u'
          ((Memory.spec w).clientHistory u' (iterate markChoiceStep ((m, n), E) rem j)) ∧
        Memory.WellFormed w ((Memory.spec 0).clientState u' (iterate markChoiceStep ((m, n),
          E) rem j)) from
      h k 0 u (Nat.zero_add k) hwf hfr hch
    intro rem
    induction rem with
    | zero => intro _ _ _ hwf' _ _; exact ⟨validHistory_pure _ _ _, hwf'⟩
    | succ rem ih =>
      intro j u' hsum hwf' hfr' hch'
      have hj : j < k := by omega
      have he : u'.mem (choiceBase m n E + j) < E := hch' j hj
      have hvh1 : (Memory.spec w).ValidHistory u'
          ((Memory.spec w).clientHistory u' (markChoiceStep (((m, n), E), j))) := by
        unfold markChoiceStep
        exact validHistory_read_bind (by omega)
          (validHistory_write_bind (by omega) (hw_ws.of_le (by omega)) (validHistory_pure _ _ _))
      have hwf1 : Memory.WellFormed w ((Memory.spec 0).clientState u' (markChoiceStep (((m, n), E),
        j))) := by
        unfold markChoiceStep; simp only [client_simps]
        exact hwf_upd hwf' (hw_ws.of_le (by omega))
      have hch1 : ∀ i < k, ((Memory.spec 0).clientState u' (markChoiceStep (((m, n), E), j))).mem
          (choiceBase m n E + i) < E := fun i hi ↦ by
        unfold markChoiceStep; simp only [client_simps]
        rw [Function.update_of_ne (by omega)]
        exact hch' i hi
      have hrec := ih (j + 1) _ (by omega) hwf1
        (by unfold markChoiceStep; simpa [client_simps] using hfr') hch1
      have hres1 : (Memory.spec 0).clientResult u' (markChoiceStep (((m, n), E), j)) = j + 1 := by
        unfold markChoiceStep; simp only [client_simps]
      simp only [iterate]
      exact ⟨validHistory_bind_step hvh1 (by rw [hres1]; exact hrec.1),
        by simp only [client_simps, hres1]; exact hrec.2⟩
  have hvh_unmark : ∀ (u : Memory.State), Memory.WellFormed w u → hrlqWorkspace m n E ≤ u.frontier →
      (∀ j < k, u.mem (choiceBase m n E + j) < E) →
      (Memory.spec w).ValidHistory u
        ((Memory.spec w).clientHistory u (iterate unmarkChoiceStep ((m, n), E) k 0)) ∧
      Memory.WellFormed w ((Memory.spec 0).clientState u (iterate unmarkChoiceStep ((m, n),
        E) k 0)) := by
    intro u hwf hfr hch
    suffices h : ∀ rem j (u' : Memory.State), j + rem = k →
        Memory.WellFormed w u' → hrlqWorkspace m n E ≤ u'.frontier →
        (∀ i < k, u'.mem (choiceBase m n E + i) < E) →
        (Memory.spec w).ValidHistory u'
          ((Memory.spec w).clientHistory u' (iterate unmarkChoiceStep ((m, n), E) rem j)) ∧
        Memory.WellFormed w ((Memory.spec 0).clientState u' (iterate unmarkChoiceStep ((m, n),
          E) rem j)) from
      h k 0 u (Nat.zero_add k) hwf hfr hch
    intro rem
    induction rem with
    | zero => intro _ _ _ hwf' _ _; exact ⟨validHistory_pure _ _ _, hwf'⟩
    | succ rem ih =>
      intro j u' hsum hwf' hfr' hch'
      have hj : j < k := by omega
      have he : u'.mem (choiceBase m n E + j) < E := hch' j hj
      have hvh1 : (Memory.spec w).ValidHistory u'
          ((Memory.spec w).clientHistory u' (unmarkChoiceStep (((m, n), E), j))) := by
        unfold unmarkChoiceStep
        exact validHistory_read_bind (by omega)
          (validHistory_write_bind (by omega) (fits_zero w) (validHistory_pure _ _ _))
      have hwf1 : Memory.WellFormed w
          ((Memory.spec 0).clientState u' (unmarkChoiceStep (((m, n), E), j))) := by
        unfold unmarkChoiceStep; simp only [client_simps]
        exact hwf_upd hwf' (fits_zero w)
      have hch1 : ∀ i < k, ((Memory.spec 0).clientState u' (unmarkChoiceStep (((m, n), E), j))).mem
          (choiceBase m n E + i) < E := fun i hi ↦ by
        unfold unmarkChoiceStep; simp only [client_simps]
        rw [Function.update_of_ne (by omega)]
        exact hch' i hi
      have hrec := ih (j + 1) _ (by omega) hwf1
        (by unfold unmarkChoiceStep; simpa [client_simps] using hfr') hch1
      have hres1 : (Memory.spec 0).clientResult u' (unmarkChoiceStep (((m, n), E), j)) =
          j + 1 := by
        unfold unmarkChoiceStep; simp only [client_simps]
      simp only [iterate]
      exact ⟨validHistory_bind_step hvh1 (by rw [hres1]; exact hrec.1),
        by simp only [client_simps, hres1]; exact hrec.2⟩
  have hvh_odom : ∀ (u : Memory.State), Memory.WellFormed w u → hrlqWorkspace m n E ≤ u.frontier →
      (Memory.spec w).ValidHistory u
        ((Memory.spec w).clientHistory u (iterate incOdomStep ((m, n), E) k (0, 1))) ∧
      Memory.WellFormed w ((Memory.spec 0).clientState u (iterate incOdomStep ((m, n), E) k (0,
        1))) := by
    intro u hwf hfr
    suffices h : ∀ rem (jc : ℕ × ℕ) (u' : Memory.State), jc.1 + rem = k →
        Memory.WellFormed w u' → hrlqWorkspace m n E ≤ u'.frontier →
        (Memory.spec w).ValidHistory u'
          ((Memory.spec w).clientHistory u' (iterate incOdomStep ((m, n), E) rem jc)) ∧
        Memory.WellFormed w ((Memory.spec 0).clientState u' (iterate incOdomStep ((m, n),
          E) rem jc)) from
      h k (0, 1) u (Nat.zero_add k) hwf hfr
    intro rem
    induction rem with
    | zero => intro _ _ _ hwf' _; exact ⟨validHistory_pure _ _ _, hwf'⟩
    | succ rem ih =>
      intro jc u' hsum hwf' hfr'
      have hvh1 : (Memory.spec w).ValidHistory u'
          ((Memory.spec w).clientHistory u' (incOdomStep (((m, n), E), jc))) := by
        unfold incOdomStep
        refine validHistory_read_bind (by omega) ?_
        split_ifs
        · exact validHistory_write_bind (by omega) (hw_ws.of_le (by omega))
            (validHistory_pure _ _ _)
        · exact validHistory_write_bind (by omega) (fits_zero w) (validHistory_pure _ _ _)
        · exact validHistory_pure _ _ _
      have hwf1 : Memory.WellFormed w ((Memory.spec 0).clientState u' (incOdomStep (((m, n), E),
        jc))) := by
        unfold incOdomStep; simp only [client_simps]
        split_ifs <;> simp only [client_simps]
        · exact hwf_upd hwf' (hw_ws.of_le (by omega))
        · exact hwf_upd hwf' (fits_zero w)
        · exact hwf'
      have hfr1 : hrlqWorkspace m n E ≤
          ((Memory.spec 0).clientState u' (incOdomStep (((m, n), E), jc))).frontier := by
        unfold incOdomStep; simp only [client_simps]
        split_ifs <;> simp only [client_simps] <;> exact hfr'
      have hfst1 : ((Memory.spec 0).clientResult u' (incOdomStep (((m, n), E), jc))).1 =
        jc.1 + 1 := by
        unfold incOdomStep; simp only [client_simps]
        split_ifs <;> simp only [client_simps]
      have hrec := ih ((Memory.spec 0).clientResult u' (incOdomStep (((m, n), E), jc)))
        ((Memory.spec 0).clientState u' (incOdomStep (((m, n), E), jc)))
        (by rw [hfst1]; omega) hwf1 hfr1
      simp only [iterate]
      exact ⟨validHistory_bind_step hvh1 hrec.1, by simp only [client_simps]; exact hrec.2⟩
  unfold trySizeKProg
  dsimp only
  have hfr := hready.2
  refine validHistory_bind_step
    (validHistory_hrlqFillRange hready.1 (by omega) (fits_zero w)) ?_
  obtain ⟨hfr0', hf0', hp0'⟩ := hrlqFillRange_spec (choiceBase m n E) 0 k t
  set t0 := (Memory.spec 0).clientState t (hrlqFillRange ((choiceBase m n E, 0), k))
  have hwf0' : Memory.WellFormed w t0 := hwf_fill hready.1 (fits_zero w)
  have hA0' : Annotated I t0 := hAt.of_agree_lt fun a ha ↦ by
    change a < deletedBase m n E at ha
    exact hp0' a (Or.inl (by omega))
  have hch0' : ∀ j < k, t0.mem (choiceBase m n E + j) < E := fun j hj ↦ by
    rw [hf0' j hj]; exact hEpos
  suffices hw_loop : ∀ rem (st : ℕ × ℕ) (u : Memory.State),
      Annotated I u → Memory.WellFormed w u → hrlqWorkspace m n E ≤ u.frontier →
      (∀ j < k, u.mem (choiceBase m n E + j) < E) →
      (Memory.spec w).ValidHistory u
        ((Memory.spec w).clientHistory u
          (boundedWhile (fun (_ : ((ℕ × ℕ) × ℕ) × ℕ) (st : ℕ × ℕ) ↦ 0 < st.1)
            trySizeKStep (((m, n), E), k) rem st)) from
    validHistory_bind_step (hw_loop (E ^ k) (1, 0) t0 hA0' hwf0' (hfr0' ▸ hfr) hch0')
      (validHistory_pure _ _ _)
  intro rem
  induction rem with
  | zero => intro _ _ _ _ _ _; exact validHistory_pure _ _ _
  | succ rem ih =>
    intro st u hAu hwf_u hfr_u hch_u
    by_cases hact : 0 < st.1
    · have hmk := hvh_mark u hwf_u hfr_u hch_u
      obtain ⟨hfr1, hp1, _, _⟩ := markChoice_spec (m := m) (n := n) (E := E) (k := k) u hch_u
      set u1 := (Memory.spec 0).clientState u (iterate markChoiceStep ((m, n), E) k 0)
      have hA1 : Annotated I u1 := hAu.of_agree_lt fun a ha ↦ by
        change a < deletedBase m n E at ha
        exact hp1 a (Or.inl (by omega))
      have hvh_y := validHistory_yokoiDAProg I hw hA1 ⟨hmk.2, hfr1 ▸ hfr_u⟩
      have hwf2 : Memory.WellFormed w ((Memory.spec 0).clientState u1 (yokoiDAProg ((m, n), E))) :=
        hwf_of_vh hmk.2 hvh_y
      obtain ⟨_, _, _, hfr2, hp2, _⟩ := yokoiDAProg_spec I u1 hA1
      set u2 := (Memory.spec 0).clientState u1 (yokoiDAProg ((m, n), E))
      change ∀ a < matchResBase m n E, u2.mem a = u1.mem a at hp2
      have hch2 : ∀ j < k, u2.mem (choiceBase m n E + j) < E := fun j hj ↦ by
        rw [hp2 _ (by omega), hp1 _ (Or.inr (by omega))]
        exact hch_u j hj
      have hunmk := hvh_unmark u2 hwf2 (hfr2 ▸ hfr1 ▸ hfr_u) hch2
      obtain ⟨hfr3, hp3, _, _⟩ := unmarkChoice_spec (m := m) (n := n) (E := E) (k := k) u2 hch2
      set u3 := (Memory.spec 0).clientState u2 (iterate unmarkChoiceStep ((m, n), E) k 0)
      have hA3 : Annotated I u3 := hA1.of_agree_lt fun a ha ↦ by
        change a < deletedBase m n E at ha
        exact (hp3 a (Or.inl (by omega))).trans (hp2 a (by omega))
      have hch3 : ∀ j < k, u3.mem (choiceBase m n E + j) < E := fun j hj ↦ by
        rw [hp3 _ (Or.inr (by omega))]; exact hch2 j hj
      have hvh_step : (Memory.spec w).ValidHistory u
          ((Memory.spec w).clientHistory u (trySizeKStep ((((m, n), E), k), st))) := by
        unfold trySizeKStep
        refine validHistory_read_bind (by omega)
          (validHistory_bind_step hmk.1 (validHistory_bind_step hvh_y
            (validHistory_bind_step hunmk.1 ?_)))
        split_ifs
        · exact validHistory_pure _ _ _
        · refine validHistory_bind_step (hvh_odom u3 hunmk.2 (hfr3 ▸ hfr2 ▸ hfr1 ▸ hfr_u)).1 ?_
          split_ifs <;> exact validHistory_pure _ _ _
      have hwf_next := hwf_of_vh hwf_u hvh_step
      have hnext_inv : Annotated I ((Memory.spec 0).clientState u (trySizeKStep ((((m, n), E), k),
        st))) ∧
          hrlqWorkspace m n E ≤
            ((Memory.spec 0).clientState u (trySizeKStep ((((m, n), E), k), st))).frontier ∧
          (∀ j < k, ((Memory.spec 0).clientState u (trySizeKStep ((((m, n), E), k), st))).mem
            (choiceBase m n E + j) < E) := by
        unfold trySizeKStep; simp only [client_simps]
        split_ifs
        · simp only [client_simps]; exact ⟨hA3, hfr3 ▸ hfr2 ▸ hfr1 ▸ hfr_u, hch3⟩
        · simp only [client_simps]
          obtain ⟨_, _, hfr4, hp4, hch4, _, _⟩ := incOdom_spec (m := m) (n := n) hEpos hk u3
          split_ifs <;> simp only [client_simps] <;>
            exact ⟨hA3.of_agree_lt fun a ha ↦ by
                change a < deletedBase m n E at ha
                exact hp4 a (Or.inl (by omega)),
              hfr4 ▸ hfr3 ▸ hfr2 ▸ hfr1 ▸ hfr_u, fun j hj ↦ hch4 j hj (hch3 j hj)⟩
      simp only [boundedWhile, hact, ↓reduceIte]
      exact validHistory_bind_step hvh_step
        (ih _ _ hnext_inv.1 hwf_next hnext_inv.2.1 hnext_inv.2.2)
    · simp only [boundedWhile, hact, ↓reduceIte]; exact validHistory_pure _ _ _

end Papers.arxiv_2110_15559
