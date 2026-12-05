module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Émilie Charlier, Célia Cisternino,
   "Expansions in Cantor real bases", arXiv:2102.07722, https://arxiv.org/abs/2102.07722, DOI:
   https://doi.org/10.1007/s00605-021-01598-6. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2102_07722.Alternate
public import Mathlib.Computability.NFA

/-!
# Automaton `𝒜_β` and Sufficiency for Sofic `β`-Shifts

Construction of the finite nondeterministic automaton `𝒜_β` (`altNFA`) over `β.Alphabet` when all
shifted quasi-greedy expansions `d_{β^{(i)}}^*(1)` (`i < p`) are ultimately periodic, proof that
its accepted language equals `Fac(Σ_β)` (`eq:UnionPref`), and deduction that `β.betaSubshift` and
`β.betaShiftNat` are sofic, following Section 7.3 of Émilie Charlier and Célia Cisternino,
*Expansions in Cantor real bases* (`arXiv:2102.07722`).

## Main declarations

* `Papers.arxiv_2102_07722.CantorRealBase.AltState`: finite state type
  `{q_{i,j,k} | i, j < p, k < m_i + n_i}`.
* `CantorRealBase.altNFA`: the automaton `𝒜_β` of Section 7.3.
* `CantorRealBase.acceptsFrom_altNFA_start_eq`, `CantorRealBase.accepts_altNFA_eq`: language
  recognition proof `L(𝒜_β) = Fac(Σ_β)`.
* `CantorRealBase.IsAlternate.isSofic_of_forall_isEventuallyPeriodic`: sufficiency direction of the
  main theorem (Theorem L1186–1188).

## Source correspondence

Corresponds to `CharlierCisternino2020.tex` (`arXiv:2102.07722`),
Section 7.3 (Eq. L1054–1077 and proof L1190–1201 of Theorem L1186–1188).

## Formalization Notes

None.
-/

public section

open Filter Finset
open scoped Topology

namespace Papers.arxiv_2102_07722

namespace CantorRealBase

/-! ### Index stepping along ultimately periodic quasi-greedy expansions -/

/-- One-step transition index along an ultimately periodic word of preperiod `m` and period
`n ≥ 1`. -/
def advanceIdx (m n k : ℕ) : ℕ :=
  if k + 1 < m + n then k + 1 else m

theorem advanceIdx_lt {m n k : ℕ} (hn : 0 < n) (hk : k < m + n) :
    advanceIdx m n k < m + n := by
  rw [advanceIdx]
  split_ifs with h
  · exact h
  · omega

theorem iterate_advanceIdx_lt {m n : ℕ} (hn : 0 < n) (r k : ℕ) (hk : k < m + n) :
    (advanceIdx m n)^[r] k < m + n := by
  induction r generalizing k with
  | zero => simpa using hk
  | succ r ih =>
    rw [Function.iterate_succ_apply]
    exact ih (advanceIdx m n k) (advanceIdx_lt hn hk)

theorem ultPeriodicWord_iterate_advanceIdx {u w : List ℕ} (hw : w ≠ []) (r k : ℕ)
    (hk : k < u.length + w.length) :
    ultPeriodicWord u w hw ((advanceIdx u.length w.length)^[r] k) =
      ultPeriodicWord u w hw (k + r) := by
  have hn : 0 < w.length := List.length_pos_iff.2 hw
  induction r generalizing k with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply, ih _ (advanceIdx_lt hn hk), advanceIdx]
    split_ifs with hlt
    · congr 1
      omega
    · have hkeq : k + 1 = u.length + w.length := by omega
      rw [show k + (r + 1) = u.length + (w.length + r) by omega,
        ultPeriodicWord_apply_add, ultPeriodicWord_apply_add, List.periodicWord_def,
        List.periodicWord_def]
      simp only [Nat.add_mod_left]

/-! ### State space and automaton `𝒜_β` -/

/-- State space `Q = {q_{i,j,k} | i, j < p, k < m_i + n_i}` of the automaton `𝒜_β`. -/
@[expose] def AltState (p : ℕ) (m n : Fin p → ℕ) : Type :=
  {q : Fin p × Fin p × ℕ // q.2.2 < m q.1 + n q.1}

/-- Equivalence between `AltState p m n` and the explicit sigma type
`Σ i : Fin p, Fin p × Fin (m i + n i)`. -/
def altStateEquiv (p : ℕ) (m n : Fin p → ℕ) :
    AltState p m n ≃ Σ i : Fin p, Fin p × Fin (m i + n i) where
  toFun q := ⟨q.1.1, q.1.2.1, ⟨q.1.2.2, q.2⟩⟩
  invFun s := ⟨(s.1, s.2.1, s.2.2.1), s.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instFintypeAltState (p : ℕ) (m n : Fin p → ℕ) : Fintype (AltState p m n) :=
  Fintype.ofEquiv _ (altStateEquiv p m n).symm

instance instDecidableEqAltState (p : ℕ) (m n : Fin p → ℕ) : DecidableEq (AltState p m n) :=
  Equiv.decidableEq (altStateEquiv p m n)

/-- Initial state `q_{i,i,0}` associated to shift `i : Fin p`. -/
def altStartState {p : ℕ} {m n : Fin p → ℕ} (hn : ∀ i, 0 < n i) (i : Fin p) :
    AltState p m n :=
  ⟨(i, i, 0), Nat.lt_of_lt_of_le (hn i) (Nat.le_add_left _ _)⟩

@[simp]
theorem val_altStartState {p : ℕ} {m n : Fin p → ℕ} (hn : ∀ i, 0 < n i) (i : Fin p) :
    (altStartState (m := m) hn i : AltState p m n).1 = (i, i, 0) := by
  rfl

/-- The finite nondeterministic automaton `𝒜_β` over `β.Alphabet`. -/
noncomputable def altNFA (β : CantorRealBase) (p : ℕ) (hp : 0 < p)
    (m n : Fin p → ℕ) (hn : ∀ i, 0 < n i) : NFA β.Alphabet (AltState p m n) where
  step q a :=
    { q' : AltState p m n |
      let i := q.1.1
      let j := q.1.2.1
      let k := q.1.2.2
      let t := (β.shift i.1).quasiGreedyOne k
      let j' : Fin p := ⟨(j.1 + 1) % p, Nat.mod_lt _ hp⟩
      (a.1 = t ∧ q'.1 = (i, j', advanceIdx (m i) (n i) k)) ∨
        (a.1 < t ∧ q' = altStartState hn j') }
  start := {q : AltState p m n | q.1.1 = q.1.2.1 ∧ q.1.2.2 = 0}
  accept := Set.univ

@[simp]
theorem mem_altNFA_step_iff {β : CantorRealBase} {p : ℕ} {hp : 0 < p} {m n : Fin p → ℕ}
    {hn : ∀ i, 0 < n i} {q q' : AltState p m n} {a : β.Alphabet} :
    q' ∈ (altNFA β p hp m n hn).step q a ↔
      let i := q.1.1
      let j := q.1.2.1
      let k := q.1.2.2
      let t := (β.shift i.1).quasiGreedyOne k
      let j' : Fin p := ⟨(j.1 + 1) % p, Nat.mod_lt _ hp⟩
      (a.1 = t ∧ q'.1 = (i, j', advanceIdx (m i) (n i) k)) ∨
        (a.1 < t ∧ q' = altStartState hn j') := by
  rw [altNFA]
  rfl

@[simp]
theorem mem_altNFA_start_iff {β : CantorRealBase} {p : ℕ} {hp : 0 < p} {m n : Fin p → ℕ}
    {hn : ∀ i, 0 < n i} {q : AltState p m n} :
    q ∈ (altNFA β p hp m n hn).start ↔ q.1.1 = q.1.2.1 ∧ q.1.2.2 = 0 := by
  rw [altNFA]
  rfl

@[simp]
theorem mem_altNFA_accept {β : CantorRealBase} {p : ℕ} {hp : 0 < p} {m n : Fin p → ℕ}
    {hn : ∀ i, 0 < n i} (q : AltState p m n) :
    q ∈ (altNFA β p hp m n hn).accept := by
  rw [altNFA]
  trivial

private lemma altNFA_start_eq_iUnion {β : CantorRealBase} {p : ℕ} {hp : 0 < p} {m n : Fin p → ℕ}
    {hn : ∀ i, 0 < n i} :
    (altNFA β p hp m n hn).start = ⋃ i : Fin p, {altStartState hn i} := by
  ext q
  rw [mem_altNFA_start_iff]
  simp only [Set.mem_iUnion, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hij, hk0⟩
    refine ⟨q.1.1, Subtype.ext ?_⟩
    rw [val_altStartState (m := m)]
    ext <;> simp [hij, hk0]
  · rintro ⟨i, rfl⟩
    rw [val_altStartState (m := m)]
    simp

private lemma acceptsFrom_mono {α σ : Type*} (M : NFA α σ) {S T : Set σ} (h : S ⊆ T)
    {v : List α} (hv : v ∈ M.acceptsFrom S) : v ∈ M.acceptsFrom T := by
  rw [NFA.mem_acceptsFrom] at hv ⊢
  obtain ⟨s, hs, hmem⟩ := hv
  obtain ⟨t, htS, hts⟩ := NFA.mem_evalFrom_iff_exists.1 hmem
  exact ⟨s, hs, NFA.mem_evalFrom_iff_exists.2 ⟨t, h htS, hts⟩⟩

private noncomputable def altSpineState {p : ℕ} {m n : Fin p → ℕ} (hp : 0 < p)
    (hn : ∀ i, 0 < n i) (i : Fin p) (r : ℕ) : AltState p m n :=
  ⟨(i, ⟨(i.1 + r) % p, Nat.mod_lt _ hp⟩, (advanceIdx (m i) (n i))^[r] 0),
    iterate_advanceIdx_lt (hn i) r 0 (Nat.lt_of_lt_of_le (hn i) (Nat.le_add_left _ _))⟩

private lemma altSpineState_zero {p : ℕ} {m n : Fin p → ℕ} (hp : 0 < p)
    (hn : ∀ i, 0 < n i) (i : Fin p) :
    altSpineState (m := m) (n := n) hp hn i 0 = altStartState hn i := by
  apply Subtype.ext
  rw [val_altStartState (m := m)]
  change (i, ⟨(i.1 + 0) % p, _⟩, 0) = (i, i, 0)
  simp [Nat.mod_eq_of_lt i.2]

private lemma altSpineState_succ_step {β : CantorRealBase} {p : ℕ} {hp : 0 < p}
    {m n : Fin p → ℕ} {hn : ∀ i, 0 < n i}
    {u w : Fin p → List ℕ} (hw : ∀ i, w i ≠ [])
    (hum : ∀ i, (u i).length = m i) (hwn : ∀ i, (w i).length = n i)
    (hqg : ∀ i, (β.shift i.1).quasiGreedyOne = ultPeriodicWord (u i) (w i) (hw i))
    (i : Fin p) (r : ℕ) {a : β.Alphabet}
    (ha : a.1 = (β.shift i.1).quasiGreedyOne r) :
    altSpineState (m := m) (n := n) hp hn i (r + 1) ∈
      (altNFA β p hp m n hn).step (altSpineState hp hn i r) a := by
  rw [mem_altNFA_step_iff]
  left
  have hk0 : 0 < (u i).length + (w i).length := by
    rw [hum i, hwn i]
    exact Nat.lt_of_lt_of_le (hn i) (Nat.le_add_left _ _)
  have ht_eq : (β.shift i.1).quasiGreedyOne ((advanceIdx (m i) (n i))^[r] 0) =
      (β.shift i.1).quasiGreedyOne r := by
    rw [hqg i, ← hum i, ← hwn i,
      ultPeriodicWord_iterate_advanceIdx (u := u i) (hw i) r 0 hk0,
      Nat.zero_add]
  refine ⟨ha.trans ht_eq.symm, ?_⟩
  simp only [altSpineState, Function.iterate_succ_apply']
  ext <;> simp [Nat.mod_add_mod, Nat.add_assoc]

private lemma altSpine_evalFrom_of_infSlice {β : CantorRealBase} {p : ℕ} {hp : 0 < p}
    {m n : Fin p → ℕ} {hn : ∀ i, 0 < n i}
    {u w : Fin p → List ℕ} (hw : ∀ i, w i ≠ [])
    (hum : ∀ i, (u i).length = m i) (hwn : ∀ i, (w i).length = n i)
    (hqg : ∀ i, (β.shift i.1).quasiGreedyOne = ultPeriodicWord (u i) (w i) (hw i))
    (i : Fin p) (v : List β.Alphabet)
    (hv : v.map Subtype.val = InfiniteWord.infSlice ((β.shift i.1).quasiGreedyOne) 0 v.length) :
    altSpineState (m := m) (n := n) hp hn i v.length ∈
      (altNFA β p hp m n hn).evalFrom {altStartState hn i} v := by
  suffices h : ∀ (r : ℕ) (v : List β.Alphabet),
      v.length = r →
      v.map Subtype.val = InfiniteWord.infSlice ((β.shift i.1).quasiGreedyOne) 0 r →
      altSpineState (m := m) (n := n) hp hn i r ∈
        (altNFA β p hp m n hn).evalFrom {altStartState hn i} v by
    exact h v.length v rfl hv
  intro r
  induction r with
  | zero =>
    intro v hlen _
    obtain rfl : v = [] := List.length_eq_zero_iff.1 hlen
    rw [NFA.evalFrom_nil, Set.mem_singleton_iff, altSpineState_zero]
  | succ r ih =>
    intro v hlen hv'
    obtain ⟨v₀, a, rfl⟩ : ∃ v₀ a, v = v₀ ++ [a] := by
      have hne : v ≠ [] := by intro h0; simp [h0] at hlen
      exact ⟨v.dropLast, v.getLast hne, (List.dropLast_append_getLast hne).symm⟩
    have hv0_len : v₀.length = r := by simpa using hlen
    have hv0_slice :
        v₀.map Subtype.val = InfiniteWord.infSlice ((β.shift i.1).quasiGreedyOne) 0 r := by
      rw [List.map_append, InfiniteWord.infSlice_add, InfiniteWord.infSlice_one,
        Nat.zero_add] at hv'
      have hlen_eq : (v₀.map Subtype.val).length =
          (InfiniteWord.infSlice ((β.shift i.1).quasiGreedyOne) 0 r).length := by
        simp [hv0_len]
      exact (List.append_inj hv' hlen_eq).1
    have ha_eq : a.1 = (β.shift i.1).quasiGreedyOne r := by
      have hidx := congrArg (fun l : List ℕ ↦ l[r]?) hv'
      have h1 : (v₀ ++ [a]).map Subtype.val = v₀.map Subtype.val ++ [a.1] := by simp
      rw [h1, List.getElem?_append_right (by simp [hv0_len]),
        InfiniteWord.infSlice_add, InfiniteWord.infSlice_one,
        List.getElem?_append_right (by simp)] at hidx
      simp only [List.length_map, hv0_len, InfiniteWord.length_infSlice, Nat.sub_self,
        List.getElem?_cons_zero, Nat.zero_add, Option.some.injEq] at hidx
      exact hidx
    rw [NFA.evalFrom_append, NFA.evalFrom_singleton]
    exact NFA.mem_stepSet.2 ⟨altSpineState hp hn i r, ih v₀ hv0_len hv0_slice,
      altSpineState_succ_step hw hum hwn hqg i r ha_eq⟩

private lemma exists_spine_or_branch_of_evalFrom {β : CantorRealBase} {p : ℕ} {hp : 0 < p}
    {m n : Fin p → ℕ} {hn : ∀ i, 0 < n i}
    {u w : Fin p → List ℕ} (hw : ∀ i, w i ≠ [])
    (hum : ∀ i, (u i).length = m i) (hwn : ∀ i, (w i).length = n i)
    (hqg : ∀ i, (β.shift i.1).quasiGreedyOne = ultPeriodicWord (u i) (w i) (hw i))
    {i : Fin p} {v : List β.Alphabet} {q_end : AltState p m n}
    (hq : q_end ∈ (altNFA β p hp m n hn).evalFrom {altStartState hn i} v) :
    v.map Subtype.val = InfiniteWord.infSlice ((β.shift i.1).quasiGreedyOne) 0 v.length ∨
      ∃ (r : ℕ) (v₁ : List β.Alphabet) (a : β.Alphabet) (v₂ : List β.Alphabet),
        v = v₁ ++ a :: v₂ ∧ v₁.length = r ∧
        v₁.map Subtype.val = InfiniteWord.infSlice ((β.shift i.1).quasiGreedyOne) 0 r ∧
        a.1 < (β.shift i.1).quasiGreedyOne r ∧
        v₂ ∈ (altNFA β p hp m n hn).acceptsFrom
          {altStartState hn ⟨(i.1 + (r + 1)) % p, Nat.mod_lt _ hp⟩} := by
  suffices h : ∀ (v : List β.Alphabet) (r : ℕ) (q_end : AltState p m n),
      q_end ∈ (altNFA β p hp m n hn).evalFrom {altSpineState hp hn i r} v →
      (∀ (k : ℕ) (hk : k < v.length), (v[k]'hk).1 = (β.shift i.1).quasiGreedyOne (r + k)) ∨
        ∃ (d : ℕ) (v₁ : List β.Alphabet) (a : β.Alphabet) (v₂ : List β.Alphabet),
          v = v₁ ++ a :: v₂ ∧ v₁.length = d ∧
          (∀ (k : ℕ) (hk : k < v₁.length),
            (v₁[k]'hk).1 = (β.shift i.1).quasiGreedyOne (r + k)) ∧
          a.1 < (β.shift i.1).quasiGreedyOne (r + d) ∧
          v₂ ∈ (altNFA β p hp m n hn).acceptsFrom
            {altStartState hn ⟨(i.1 + (r + d + 1)) % p, Nat.mod_lt _ hp⟩} by
    rw [← altSpineState_zero hp hn i] at hq
    rcases h v 0 q_end hq with hspine | ⟨d, v₁, a, v₂, rfl, rfl, hpre, halt, hacc⟩
    · left
      refine List.ext_getElem (by simp) fun k hk _ ↦ ?_
      have hk' : k < v.length := by simpa using hk
      rw [List.getElem_map, InfiniteWord.getElem_infSlice, Nat.zero_add]
      simpa using hspine k hk'
    · right
      refine ⟨v₁.length, v₁, a, v₂, rfl, rfl, ?_, by simpa using halt, by simpa using hacc⟩
      refine List.ext_getElem (by simp) fun k hk _ ↦ ?_
      have hk' : k < v₁.length := by simpa using hk
      rw [List.getElem_map, InfiniteWord.getElem_infSlice, Nat.zero_add]
      simpa using hpre k hk'
  intro v
  induction v with
  | nil =>
    intro r _ _
    left
    intro k hk
    exact absurd hk (Nat.not_lt_zero k)
  | cons a rest ih =>
    intro r q_end hq'
    rw [NFA.evalFrom_cons, NFA.stepSet_singleton] at hq'
    obtain ⟨q', hstep, hrest⟩ := NFA.mem_evalFrom_iff_exists.1 hq'
    rw [mem_altNFA_step_iff] at hstep
    have hk0 : 0 < (u i).length + (w i).length := by
      rw [hum i, hwn i]
      exact Nat.lt_of_lt_of_le (hn i) (Nat.le_add_left _ _)
    have ht_eq : (β.shift i.1).quasiGreedyOne ((advanceIdx (m i) (n i))^[r] 0) =
        (β.shift i.1).quasiGreedyOne r := by
      rw [hqg i, ← hum i, ← hwn i,
        ultPeriodicWord_iterate_advanceIdx (u := u i) (hw i) r 0 hk0,
        Nat.zero_add]
    change (a.1 = (β.shift i.1).quasiGreedyOne ((advanceIdx (m i) (n i))^[r] 0) ∧
        q'.1 = (i, ⟨((i.1 + r) % p + 1) % p, _⟩,
          advanceIdx (m i) (n i) ((advanceIdx (m i) (n i))^[r] 0))) ∨
      (a.1 < (β.shift i.1).quasiGreedyOne ((advanceIdx (m i) (n i))^[r] 0) ∧
        q' = altStartState hn ⟨((i.1 + r) % p + 1) % p, _⟩) at hstep
    rw [ht_eq] at hstep
    rcases hstep with ⟨ha, hq'_eq⟩ | ⟨ha, rfl⟩
    · have hq'_spine : q' = altSpineState hp hn i (r + 1) := by
        apply Subtype.ext
        rw [hq'_eq]
        simp only [altSpineState, Function.iterate_succ_apply']
        ext <;> simp [Nat.mod_add_mod, Nat.add_assoc]
      rw [hq'_spine] at hrest
      rcases ih (r + 1) q_end hrest with hspine | ⟨d, v₁, b, v₂, rfl, rfl, hpre, halt, hacc⟩
      · left
        intro k hk
        cases k with
        | zero => simpa using ha
        | succ k =>
          have hk' : k < rest.length := by simpa using hk
          rw [show r + (k + 1) = (r + 1) + k by omega]
          exact hspine k hk'
      · right
        refine ⟨v₁.length + 1, a :: v₁, b, v₂, rfl, rfl, ?_, ?_, ?_⟩
        · intro k hk
          cases k with
          | zero => simpa using ha
          | succ k =>
            have hk' : k < v₁.length := by simpa using hk
            rw [show r + (k + 1) = (r + 1) + k by omega]
            exact hpre k hk'
        · rw [show r + (v₁.length + 1) = (r + 1) + v₁.length by omega]
          exact halt
        · rw [show r + (v₁.length + 1) + 1 = (r + 1) + v₁.length + 1 by omega]
          exact hacc
    · right
      have hj'_eq : (⟨((i.1 + r) % p + 1) % p, Nat.mod_lt _ hp⟩ : Fin p) =
          ⟨(i.1 + (r + 1)) % p, Nat.mod_lt _ hp⟩ := by
        ext
        simp [Nat.mod_add_mod, Nat.add_assoc]
      refine ⟨0, [], a, rest, rfl, rfl, fun k hk ↦ absurd hk (Nat.not_lt_zero k),
        by simpa using ha, ?_⟩
      rw [← hj'_eq]
      exact NFA.mem_acceptsFrom.2 ⟨q_end, mem_altNFA_accept q_end, hrest⟩

/-- Every state `q_{i,i,0}` accepts precisely `Pref(D_{β^{(i)}})` (modulo subtype projection). -/
theorem acceptsFrom_altNFA_start_eq {β : CantorRealBase} {p : ℕ} (hβ : β.IsAlternate p)
    {m n : Fin p → ℕ} (hn : ∀ i, 0 < n i)
    {u w : Fin p → List ℕ} (hw : ∀ i, w i ≠ [])
    (hum : ∀ i, (u i).length = m i) (hwn : ∀ i, (w i).length = n i)
    (hqg : ∀ i, (β.shift i.1).quasiGreedyOne = ultPeriodicWord (u i) (w i) (hw i))
    (i : Fin p) :
    (altNFA β p hβ.pos m n hn).acceptsFrom {altStartState hn i} =
      {v : List β.Alphabet |
        v.map Subtype.val ∈
          SymbolicDynamics.FullShift.prefixLanguage ((β.shift i.1).greedyExpansions)} := by
  let M := altNFA β p hβ.pos m n hn
  have hmain : ∀ (N : ℕ) (i : Fin p) (v : List β.Alphabet), v.length = N →
      (v ∈ M.acceptsFrom {altStartState hn i} ↔
        v.map Subtype.val ∈
          SymbolicDynamics.FullShift.prefixLanguage ((β.shift i.1).greedyExpansions)) := by
    intro N
    induction N using Nat.strong_induction_on with
    | ind N ih =>
      intro i v hlen
      constructor
      · intro hv
        obtain ⟨q_end, _, hq⟩ := NFA.mem_acceptsFrom.1 hv
        rcases exists_spine_or_branch_of_evalFrom hw hum hwn hqg hq with
          hspine | ⟨r, v₁, a, v₂, rfl, rfl, hpre, halt, hacc⟩
        · rw [hspine]
          exact (β.shift i.1).infSlice_quasiGreedyOne_mem_prefixLanguage_greedyExpansions v.length
        · have hv2_len : v₂.length < N := by
            simp only [List.length_append, List.length_cons] at hlen
            omega
          let j' : Fin p := ⟨(i.1 + (v₁.length + 1)) % p, Nat.mod_lt _ hβ.pos⟩
          have hv2_pref : v₂.map Subtype.val ∈
              SymbolicDynamics.FullShift.prefixLanguage ((β.shift j'.1).greedyExpansions) :=
            (ih v₂.length hv2_len j' v₂ rfl).1 hacc
          obtain ⟨b, hb_exp, hb_slice⟩ :=
            SymbolicDynamics.FullShift.mem_prefixLanguage_iff.1 hv2_pref
          rw [SymbolicDynamics.FullShift.prefixWord_eq_iff] at hb_slice
          have hshift_eq : (β.shift i.1).shift (v₁.length + 1) = β.shift j'.1 := by
            rw [shift_shift]
            exact hβ.shift_mod _
          rw [← hshift_eq] at hb_exp
          let x : List ℕ := (v₁ ++ [a]).map Subtype.val
          have hx_X : x ∈ (β.shift i.1).XWords (v₁.length + 1) := by
            refine mem_XWords_iff.2 ⟨a.1, Nat.succ_le_succ (Nat.zero_le _), halt, ?_⟩
            simp [x, hpre]
          let c := PiNat.prependWord x b
          have hc_exp : c ∈ (β.shift i.1).greedyExpansions :=
            (β.shift i.1).mem_greedyExpansions_iff_XWords_cons.2
              ⟨v₁.length + 1, Nat.succ_le_succ (Nat.zero_le _), x, hx_X, b, hb_exp, rfl⟩
          refine SymbolicDynamics.FullShift.mem_prefixLanguage_iff.2 ⟨c, hc_exp, ?_⟩
          have hx_len : x.length = v₁.length + 1 := by simp [x]
          refine List.ext_getElem (by simp) fun k hk _ ↦ ?_
          have hk' : k < (v₁ ++ a :: v₂).length := by simpa using hk
          rw [SymbolicDynamics.FullShift.getElem_prefixWord _ _ _ hk, List.getElem_map]
          dsimp only [c]
          rcases lt_or_ge k (v₁.length + 1) with hk_x | hk_x
          · rw [PiNat.prependWord_apply_of_lt (hx_len.symm ▸ hk_x)]
            rcases lt_or_eq_of_le (Nat.le_of_lt_succ hk_x) with hk1 | rfl
            · rw [List.getElem_append_left hk1]
              simp [x, hk1]
            · simp [x]
          · rw [PiNat.prependWord_apply_of_le (hx_len.symm ▸ hk_x), hx_len]
            have hidx_v2 : k - (v₁.length + 1) < v₂.length := by
              simp only [List.length_append, List.length_cons] at hk'
              omega
            have hb_idx := hb_slice.2 (k - (v₁.length + 1)) (by simp [hidx_v2])
            rw [List.getElem_map] at hb_idx
            have hv_idx : (v₁ ++ a :: v₂)[k] = v₂[k - (v₁.length + 1)] := by
              have hcongr := congrArg (fun l : List β.Alphabet ↦ l[k]?)
                (show v₁ ++ a :: v₂ = (v₁ ++ [a]) ++ v₂ by simp)
              rw [List.getElem?_eq_getElem hk', List.getElem?_append_right (by simp [hk_x]),
                List.getElem?_eq_getElem (by simp; omega), Option.some.injEq] at hcongr
              simpa using hcongr
            rw [hb_idx, hv_idx]
      · intro hv
        obtain ⟨c, hc_exp, hc_slice⟩ := SymbolicDynamics.FullShift.mem_prefixLanguage_iff.1 hv
        rw [SymbolicDynamics.FullShift.prefixWord_eq_iff] at hc_slice
        obtain ⟨ℓ, hℓ, x, hx_X, b, hb_exp, rfl⟩ :=
          (β.shift i.1).mem_greedyExpansions_iff_XWords_cons.1 hc_exp
        obtain ⟨s, _, hs_lt, rfl⟩ := mem_XWords_iff.1 hx_X
        have hx_len :
            (InfiniteWord.infSlice ((β.shift i.1).quasiGreedyOne) 0 (ℓ - 1) ++ [s]).length = ℓ := by
          simp
          omega
        rcases lt_or_ge v.length ℓ with hv_lt | hv_le
        · have hv_slice :
              v.map Subtype.val =
                InfiniteWord.infSlice ((β.shift i.1).quasiGreedyOne) 0 v.length := by
            refine List.ext_getElem (by simp) fun k hk _ ↦ ?_
            have hk' : k < v.length := by simpa using hk
            have hk_x : k < ℓ - 1 := by omega
            have hc_idx := hc_slice.2 k (by simp [hk'])
            rw [PiNat.prependWord_apply_of_lt (by rw [hx_len]; omega),
              List.getElem_append_left (by simp [hk_x]), InfiniteWord.getElem_infSlice,
              Nat.zero_add, List.getElem_map] at hc_idx
            rw [List.getElem_map, InfiniteWord.getElem_infSlice, Nat.zero_add]
            exact hc_idx.symm
          refine NFA.mem_acceptsFrom.2 ⟨altSpineState hβ.pos hn i v.length,
            mem_altNFA_accept _, ?_⟩
          exact altSpine_evalFrom_of_infSlice hw hum hwn hqg i v hv_slice
        · let v₁ := v.take (ℓ - 1)
          let a := v[ℓ - 1]'(by omega)
          let v₂ := v.drop ℓ
          have hv1_len : v₁.length = ℓ - 1 := by simp [v₁]; omega
          have hv_eq : v = (v₁ ++ [a]) ++ v₂ := by
            have h1 : v₁ ++ [a] = v.take ℓ := by
              rw [show ℓ = (ℓ - 1) + 1 by omega]
              simp [v₁, a]
            rw [h1, List.take_append_drop]
          have hv1_slice :
              v₁.map Subtype.val =
                InfiniteWord.infSlice ((β.shift i.1).quasiGreedyOne) 0 v₁.length := by
            refine List.ext_getElem (by simp) fun k hk _ ↦ ?_
            have hk' : k < v₁.length := by simpa using hk
            have hk_v : k < v.length := by omega
            have hc_idx := hc_slice.2 k (by simp [hk_v])
            rw [PiNat.prependWord_apply_of_lt (by rw [hx_len]; omega),
              List.getElem_append_left (by simp; omega), InfiniteWord.getElem_infSlice,
              Nat.zero_add, List.getElem_map] at hc_idx
            rw [List.getElem_map, InfiniteWord.getElem_infSlice, Nat.zero_add]
            simpa [v₁] using hc_idx.symm
          have ha_eq : a.1 = s := by
            have hc_idx := hc_slice.2 (ℓ - 1) (by simp; omega)
            rw [PiNat.prependWord_apply_of_lt (by rw [hx_len]; omega),
              List.getElem_append_right (by simp), List.getElem_map] at hc_idx
            simp only [InfiniteWord.length_infSlice, Nat.sub_self, List.getElem_singleton] at hc_idx
            exact hc_idx.symm
          let j' : Fin p := ⟨(i.1 + ℓ) % p, Nat.mod_lt _ hβ.pos⟩
          have hstep_j' : altStartState hn j' ∈
              M.step (altSpineState hβ.pos hn i (ℓ - 1)) a := by
            rw [mem_altNFA_step_iff]
            right
            have hk0 : 0 < (u i).length + (w i).length := by
              rw [hum i, hwn i]
              exact Nat.lt_of_lt_of_le (hn i) (Nat.le_add_left _ _)
            have ht_eq : (β.shift i.1).quasiGreedyOne ((advanceIdx (m i) (n i))^[ℓ - 1] 0) =
                (β.shift i.1).quasiGreedyOne (ℓ - 1) := by
              rw [hqg i, ← hum i, ← hwn i,
                ultPeriodicWord_iterate_advanceIdx (u := u i) (hw i) (ℓ - 1) 0 hk0,
                Nat.zero_add]
            change a.1 < (β.shift i.1).quasiGreedyOne ((advanceIdx (m i) (n i))^[ℓ - 1] 0) ∧
              altStartState hn j' = altStartState hn ⟨((i.1 + (ℓ - 1)) % p + 1) % p, _⟩
            refine ⟨by rw [ht_eq, ha_eq]; exact hs_lt, ?_⟩
            congr 1
            ext
            simp only [j', Nat.mod_add_mod]
            congr 1
            omega
          have heval_pre : altStartState hn j' ∈
              M.evalFrom {altStartState hn i} (v₁ ++ [a]) := by
            rw [NFA.evalFrom_append, NFA.evalFrom_singleton]
            refine NFA.mem_stepSet.2 ⟨altSpineState hβ.pos hn i (ℓ - 1), ?_, hstep_j'⟩
            simpa [hv1_len] using altSpine_evalFrom_of_infSlice hw hum hwn hqg i v₁ hv1_slice
          have hv2_len : v₂.length < N := by
            simp only [v₂, List.length_drop]
            omega
          have hv2_pref : v₂.map Subtype.val ∈
              SymbolicDynamics.FullShift.prefixLanguage ((β.shift j'.1).greedyExpansions) := by
            have hshift_eq : (β.shift i.1).shift ℓ = β.shift j'.1 := by
              rw [shift_shift]
              exact hβ.shift_mod _
            rw [← hshift_eq]
            refine SymbolicDynamics.FullShift.mem_prefixLanguage_iff.2 ⟨b, hb_exp, ?_⟩
            refine List.ext_getElem (by simp) fun k hk _ ↦ ?_
            have hk' : k < v₂.length := by simpa using hk
            have hk_v : ℓ + k < v.length := by
              simp only [v₂, List.length_drop] at hk'
              omega
            have hc_idx := hc_slice.2 (ℓ + k) (by simp [hk_v])
            rw [PiNat.prependWord_apply_of_le (by rw [hx_len]; omega), hx_len,
              Nat.add_sub_cancel_left, List.getElem_map] at hc_idx
            rw [SymbolicDynamics.FullShift.getElem_prefixWord _ _ _ hk, List.getElem_map]
            simpa [v₂] using hc_idx
          have hv2_acc : v₂ ∈ M.acceptsFrom {altStartState hn j'} :=
            (ih v₂.length hv2_len j' v₂ rfl).2 hv2_pref
          rw [hv_eq, NFA.append_mem_acceptsFrom]
          exact acceptsFrom_mono M (Set.singleton_subset_iff.2 heval_pre) hv2_acc
  ext v
  change v ∈ M.acceptsFrom {altStartState hn i} ↔
    v.map Subtype.val ∈
      SymbolicDynamics.FullShift.prefixLanguage ((β.shift i.1).greedyExpansions)
  exact hmain v.length i v rfl

/-- The automaton `𝒜_β` recognizes the factor/prefix language `Fac(Σ_β)` of the `β`-shift. -/
theorem accepts_altNFA_eq {β : CantorRealBase} {p : ℕ} (hβ : β.IsAlternate p)
    {m n : Fin p → ℕ} (hn : ∀ i, 0 < n i)
    {u w : Fin p → List ℕ} (hw : ∀ i, w i ≠ [])
    (hum : ∀ i, (u i).length = m i) (hwn : ∀ i, (w i).length = n i)
    (hqg : ∀ i, (β.shift i.1).quasiGreedyOne = ultPeriodicWord (u i) (w i) (hw i)) :
    (altNFA β p hβ.pos m n hn).accepts =
      SymbolicDynamics.FullShift.prefixLanguage (β.betaSubshift : Set (ℕ → β.Alphabet)) := by
  let M := altNFA β p hβ.pos m n hn
  have hmem_accepts : ∀ v : List β.Alphabet,
      v ∈ M.accepts ↔ ∃ i : Fin p, v ∈ M.acceptsFrom {altStartState hn i} := by
    intro v
    rw [NFA.mem_accepts, altNFA_start_eq_iUnion]
    constructor
    · rintro ⟨q_end, hacc, hmem⟩
      obtain ⟨q₀, hq0, hreach⟩ := NFA.mem_evalFrom_iff_exists.1 hmem
      obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hq0
      rw [Set.mem_singleton_iff] at hi
      subst hi
      exact ⟨i, NFA.mem_acceptsFrom.2 ⟨q_end, hacc, hreach⟩⟩
    · rintro ⟨i, hi⟩
      obtain ⟨q_end, hacc, hreach⟩ := NFA.mem_acceptsFrom.1 hi
      exact ⟨q_end, hacc, NFA.mem_evalFrom_iff_exists.2
        ⟨altStartState hn i, Set.mem_iUnion.2 ⟨i, rfl⟩, hreach⟩⟩
  ext v
  change v ∈ M.accepts ↔
    v ∈ SymbolicDynamics.FullShift.prefixLanguage (β.betaSubshift : Set (ℕ → β.Alphabet))
  rw [hmem_accepts, hβ.prefixLanguage_betaSubshift_eq]
  change (∃ i : Fin p, v ∈ M.acceptsFrom {altStartState hn i}) ↔
    v.map Subtype.val ∈
      ⋃ i < p, SymbolicDynamics.FullShift.prefixLanguage ((β.shift i).greedyExpansions)
  simp only [Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨i, hi⟩
    rw [acceptsFrom_altNFA_start_eq hβ hn hw hum hwn hqg i] at hi
    exact ⟨i.1, i.2, hi⟩
  · rintro ⟨i, hi_lt, hi⟩
    refine ⟨⟨i, hi_lt⟩, ?_⟩
    rw [acceptsFrom_altNFA_start_eq hβ hn hw hum hwn hqg ⟨i, hi_lt⟩]
    exact hi

/-- Sufficiency half of Theorem (L1186–1188): if every shifted quasi-greedy expansion
`d_{β^{(i)}}^*(1)` (`i < p`) is ultimately periodic, then `β.betaSubshift` is sofic. -/
theorem IsAlternate.isSofic_of_forall_isEventuallyPeriodic {β : CantorRealBase} {p : ℕ}
    (hβ : β.IsAlternate p)
    (hper : ∀ i < p, SymbolicDynamics.FullShift.IsEventuallyPeriodic
      ((β.shift i).quasiGreedyOne)) :
    β.betaSubshift.IsSofic := by
  have hex : ∀ i : Fin p, ∃ (u w : List ℕ) (hw : w ≠ []),
      (β.shift i.1).quasiGreedyOne = ultPeriodicWord u w hw := fun i ↦
    exists_ultPeriodicWord_of_isEventuallyPeriodic (hper i.1 i.2)
  let u : Fin p → List ℕ := fun i ↦ Classical.choose (hex i)
  let w : Fin p → List ℕ := fun i ↦ Classical.choose (Classical.choose_spec (hex i))
  have hw : ∀ i, w i ≠ [] := fun i ↦
    Classical.choose (Classical.choose_spec (Classical.choose_spec (hex i)))
  have hqg : ∀ i, (β.shift i.1).quasiGreedyOne = ultPeriodicWord (u i) (w i) (hw i) := fun i ↦
    Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hex i)))
  let m : Fin p → ℕ := fun i ↦ (u i).length
  let n : Fin p → ℕ := fun i ↦ (w i).length
  have hn : ∀ i, 0 < n i := fun i ↦ List.length_pos_iff.2 (hw i)
  let M := altNFA β p hβ.pos m n hn
  have hreg : Language.IsRegular
      (SymbolicDynamics.FullShift.prefixLanguage (β.betaSubshift : Set (ℕ → β.Alphabet))) := by
    refine (Language.isRegular_iff (T := β.Alphabet)).2
      ⟨Set (AltState p m n), inferInstance, M.toDFA, ?_⟩
    rw [M.toDFA_correct]
    exact accepts_altNFA_eq hβ hn hw (fun _ ↦ rfl) (fun _ ↦ rfl) hqg
  exact hβ.isSofic_betaSubshift_iff_isRegular_prefixLanguage.2 hreg

/-- Sufficiency half of Theorem (L1186–1188) on `β.betaShiftNat`. -/
theorem IsAlternate.isSofic_betaShiftNat_of_forall_isEventuallyPeriodic {β : CantorRealBase}
    {p : ℕ} (hβ : β.IsAlternate p)
    (hper : ∀ i < p, SymbolicDynamics.FullShift.IsEventuallyPeriodic
      ((β.shift i).quasiGreedyOne)) :
    β.betaShiftNat.IsSofic :=
  (SymbolicDynamics.FullShift.Subshift.isSofic_congr β.subshiftEquivBetaSubshift).1
    (hβ.isSofic_of_forall_isEventuallyPeriodic hper)

end CantorRealBase

end Papers.arxiv_2102_07722
