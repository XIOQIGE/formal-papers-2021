module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tzalik Maimon, "Sleeping Model: Local and
   Dynamic Algorithms", arXiv:2112.05344, https://arxiv.org/abs/2112.05344. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2112_05344.Defs
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Binary-Tree Sleeping Schedule (Algorithm A)

Formalizes **The Performance Property of Algorithm `A`** (`arXiv:2112.05344`, Section 3, after
Barenboim and Maimon [BM21]) unconditionally under standard Lean axioms: given any proper
`d`-vertex-coloring (`d ≥ 1`) of a finite simple graph `G`, Algorithm `A` solves any **O-LOCAL**
problem in at most `Nat.clog 2 d + 1` (`O(log d)`) awake rounds and at most `2 * 2 ^ (Nat.clog 2 d)`
(`≤ 4 * d = O(d)`) clock rounds.

The schedule uses the in-order traversal of a complete binary tree of height `h = Nat.clog 2 d`:
leaf `c` wakes at even round `2 * c` to compute its decision, and at each ancestor level
`j ∈ {0, …, h - 1}` it wakes at odd round
`ancRound j c = (2 * (c / 2 ^ (j + 1)) + 1) * 2 ^ (j + 1) - 1`
(listening when bit `j` of `c` is `1`, and sending when bit `j` of `c` is `0`).

## Main definitions

* `Papers.arxiv_2112_05344.ancRound`: odd clock round associated with bit level `j` of color `c`.
* `Papers.arxiv_2112_05344.AlgAState`: local vertex state for Algorithm `A`.
* `Papers.arxiv_2112_05344.algorithmA`: the sleeping-model protocol for height `h` and decision
  rule `decide`.

## Main results

* `Papers.arxiv_2112_05344.algorithmA_run`: exact evaluation equality
  `(algorithmA decide h).run G (fun v ↦ (c v, x v)) (2 ^ (h + 1)) = evalOLocal decide ρ x`.
* `Papers.arxiv_2112_05344.algorithmA_awakeComplexity_le`: worst-case awake complexity is at most
  `h + 1`.
* `Papers.arxiv_2112_05344.algorithmA_performance`: **Performance Property of Algorithm `A`** —
  for any `d ≥ 1` and proper `d`-coloring, solves any `OLocalProblem` in `≤ Nat.clog 2 d + 1`
  awake rounds and `≤ 4 * d` clock rounds.
-/

public section

namespace Papers.arxiv_2112_05344

/-! ### Bitwise Complete Binary Tree In-Order Schedule -/

/-- The odd clock round corresponding to the height-`j` internal ancestor of leaf `c` in the
in-order traversal of a complete binary tree: `(2 * (c / 2 ^ (j + 1)) + 1) * 2 ^ (j + 1) - 1`. -/
def ancRound (j c : ℕ) : ℕ :=
  (2 * (c / 2 ^ (j + 1)) + 1) * 2 ^ (j + 1) - 1

private theorem ancRound_add_one (j c : ℕ) :
    ancRound j c + 1 = (2 * (c / 2 ^ (j + 1)) + 1) * 2 ^ (j + 1) := by
  unfold ancRound
  have hpos : 0 < (2 * (c / 2 ^ (j + 1)) + 1) * 2 ^ (j + 1) :=
    Nat.mul_pos (Nat.succ_pos _) (Nat.pos_of_ne_zero (by positivity))
  omega

private theorem ancRound_mod_two (j c : ℕ) : ancRound j c % 2 = 1 := by
  have h := ancRound_add_one j c
  have heven : 2 ∣ ancRound j c + 1 := by
    rw [h]
    exact ⟨(2 * (c / 2 ^ (j + 1)) + 1) * 2 ^ j, by rw [pow_succ]; ring⟩
  omega

private theorem ancRound_ne_two_mul (j c₁ c₂ : ℕ) : ancRound j c₁ ≠ 2 * c₂ := by
  have h := ancRound_mod_two j c₁
  omega

private theorem ancRound_eq_iff {j₁ j₂ c₁ c₂ : ℕ} :
    ancRound j₁ c₁ = ancRound j₂ c₂ ↔ j₁ = j₂ ∧ c₁ / 2 ^ (j₁ + 1) = c₂ / 2 ^ (j₂ + 1) := by
  constructor
  · intro heq
    set q₁ := c₁ / 2 ^ (j₁ + 1)
    set q₂ := c₂ / 2 ^ (j₂ + 1)
    have h1 : (2 * q₁ + 1) * 2 ^ (j₁ + 1) = (2 * q₂ + 1) * 2 ^ (j₂ + 1) := by
      rw [← ancRound_add_one, ← ancRound_add_one, heq]
    have hj : j₁ = j₂ := by
      rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
      · exfalso
        have hpow : 2 ^ (j₂ + 1) = 2 ^ (j₁ + 1) * 2 ^ (j₂ - j₁) := by
          rw [← pow_add]
          congr 1
          omega
        have h1' : (2 * q₁ + 1) * 2 ^ (j₁ + 1) =
            ((2 * q₂ + 1) * 2 ^ (j₂ - j₁)) * 2 ^ (j₁ + 1) := by
          rw [h1, hpow]
          ring
        have hcancel := Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by omega : 0 < 2)) h1'
        have hdvd : 2 ∣ 2 ^ (j₂ - j₁) := dvd_pow_self 2 (by omega)
        have h2 : 2 ∣ 2 * q₁ + 1 := by
          rw [hcancel]
          exact dvd_mul_of_dvd_right hdvd _
        omega
      · rfl
      · exfalso
        have hpow : 2 ^ (j₁ + 1) = 2 ^ (j₂ + 1) * 2 ^ (j₁ - j₂) := by
          rw [← pow_add]
          congr 1
          omega
        have h1' : ((2 * q₁ + 1) * 2 ^ (j₁ - j₂)) * 2 ^ (j₂ + 1) =
            (2 * q₂ + 1) * 2 ^ (j₂ + 1) := by
          rw [← h1, hpow]
          ring
        have hcancel := Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by omega : 0 < 2)) h1'.symm
        have hdvd : 2 ∣ 2 ^ (j₁ - j₂) := dvd_pow_self 2 (by omega)
        have h2 : 2 ∣ 2 * q₂ + 1 := by
          rw [hcancel]
          exact dvd_mul_of_dvd_right hdvd _
        omega
    subst hj
    have hcancel := Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by omega : 0 < 2)) h1
    exact ⟨rfl, by omega⟩
  · rintro ⟨rfl, hq⟩
    unfold ancRound
    rw [hq]

private theorem two_mul_lt_ancRound_iff (j c : ℕ) :
    2 * c < ancRound j c ↔ (c / 2 ^ j) % 2 = 0 := by
  have h1 := ancRound_add_one j c
  have hdiv : c / 2 ^ j = 2 * (c / 2 ^ (j + 1)) + (c / 2 ^ j) % 2 := by
    have hstep : c / 2 ^ (j + 1) = (c / 2 ^ j) / 2 := by
      rw [pow_succ, Nat.div_div_eq_div_mul]
    rw [hstep]
    exact (Nat.div_add_mod (c / 2 ^ j) 2).symm
  have hbase : c = (c / 2 ^ j) * 2 ^ j + c % 2 ^ j := (Nat.div_add_mod' c (2 ^ j)).symm
  have hmod : c % 2 ^ j < 2 ^ j := Nat.mod_lt c (Nat.pow_pos (by omega : 0 < 2))
  have hr : ancRound j c + 1 = 2 * ((2 * (c / 2 ^ (j + 1)) + 1) * 2 ^ j) := by
    rw [h1]
    set q := c / 2 ^ (j + 1)
    rw [pow_succ]
    ring
  have hbit : (c / 2 ^ j) % 2 = 0 ∨ (c / 2 ^ j) % 2 = 1 := by omega
  rcases hbit with hb | hb
  · have hlt : c < (2 * (c / 2 ^ (j + 1)) + 1) * 2 ^ j := by
      rw [hdiv, hb, add_zero] at hbase
      have : (2 * (c / 2 ^ (j + 1))) * 2 ^ j + c % 2 ^ j <
          (2 * (c / 2 ^ (j + 1)) + 1) * 2 ^ j := by
        rw [add_mul, one_mul]
        omega
      omega
    constructor
    · intro _; exact hb
    · intro _; omega
  · have hge : (2 * (c / 2 ^ (j + 1)) + 1) * 2 ^ j ≤ c := by
      rw [hdiv, hb] at hbase
      omega
    constructor
    · intro hlt; omega
    · intro h0; omega

private theorem ancRound_lt_two_mul_iff (j c : ℕ) :
    ancRound j c < 2 * c ↔ (c / 2 ^ j) % 2 = 1 := by
  have hne := ancRound_ne_two_mul j c c
  have hlt := two_mul_lt_ancRound_iff j c
  omega

private theorem div_pow_eq_of_div_pow_eq {a b j k : ℕ} (hjk : j ≤ k)
    (h : a / 2 ^ j = b / 2 ^ j) : a / 2 ^ k = b / 2 ^ k := by
  have hpow : 2 ^ k = 2 ^ j * 2 ^ (k - j) := by
    rw [← pow_add]
    congr 1
    omega
  rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, h]

private theorem exists_unique_meetBit {h c₁ c₂ : ℕ} (hlt : c₁ < c₂) (hc₂ : c₂ < 2 ^ h) :
    ∃ j < h,
      ancRound j c₁ = ancRound j c₂ ∧
      2 * c₁ < ancRound j c₁ ∧
      ancRound j c₂ < 2 * c₂ ∧
      ∀ j₁ < h, ∀ j₂ < h, ancRound j₁ c₁ = ancRound j₂ c₂ →
        2 * c₁ < ancRound j₁ c₁ → ancRound j₂ c₂ < 2 * c₂ → j₁ = j ∧ j₂ = j := by
  let S : Finset ℕ := (Finset.range h).filter fun j ↦ c₁ / 2 ^ j ≠ c₂ / 2 ^ j
  have h0_mem : 0 ∈ S := by
    have hh : 0 < h := by
      by_contra hh0
      have : h = 0 := by omega
      subst this
      omega
    simp [S, hh, Nat.ne_of_lt hlt]
  have hS_ne : S.Nonempty := ⟨0, h0_mem⟩
  let j := S.max' hS_ne
  have hj_mem : j ∈ S := Finset.max'_mem S hS_ne
  have hj_lt : j < h := (Finset.mem_range.1 (Finset.mem_filter.1 hj_mem).1)
  have hj_ne : c₁ / 2 ^ j ≠ c₂ / 2 ^ j := (Finset.mem_filter.1 hj_mem).2
  have hj1_eq : c₁ / 2 ^ (j + 1) = c₂ / 2 ^ (j + 1) := by
    by_cases hlt1 : j + 1 < h
    · by_contra hne
      have hmem1 : j + 1 ∈ S := Finset.mem_filter.2 ⟨Finset.mem_range.2 hlt1, hne⟩
      have hle := Finset.le_max' S (j + 1) hmem1
      omega
    · have hge : h ≤ j + 1 := by omega
      have hpow : 2 ^ h ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by omega) hge
      rw [Nat.div_eq_of_lt (lt_of_lt_of_le (lt_trans hlt hc₂) hpow),
        Nat.div_eq_of_lt (lt_of_lt_of_le hc₂ hpow)]
  have hdiv_le : c₁ / 2 ^ j ≤ c₂ / 2 ^ j := Nat.div_le_div_right (Nat.le_of_lt hlt)
  have hdiv_lt : c₁ / 2 ^ j < c₂ / 2 ^ j := lt_of_le_of_ne hdiv_le hj_ne
  have hstep1 : c₁ / 2 ^ j = 2 * (c₁ / 2 ^ (j + 1)) + (c₁ / 2 ^ j) % 2 := by
    rw [pow_succ, ← Nat.div_div_eq_div_mul]
    exact (Nat.div_add_mod (c₁ / 2 ^ j) 2).symm
  have hstep2 : c₂ / 2 ^ j = 2 * (c₂ / 2 ^ (j + 1)) + (c₂ / 2 ^ j) % 2 := by
    rw [pow_succ, ← Nat.div_div_eq_div_mul]
    exact (Nat.div_add_mod (c₂ / 2 ^ j) 2).symm
  have hb1 : (c₁ / 2 ^ j) % 2 = 0 := by omega
  have hb2 : (c₂ / 2 ^ j) % 2 = 1 := by omega
  refine ⟨j, hj_lt, ancRound_eq_iff.2 ⟨rfl, hj1_eq⟩,
    (two_mul_lt_ancRound_iff j c₁).2 hb1, (ancRound_lt_two_mul_iff j c₂).2 hb2, ?_⟩
  intro j₁ hj₁ j₂ hj₂ heq hleft hright
  obtain ⟨rfl, hqeq⟩ := ancRound_eq_iff.1 heq
  have hb1' : (c₁ / 2 ^ j₁) % 2 = 0 := (two_mul_lt_ancRound_iff j₁ c₁).1 hleft
  have hb2' : (c₂ / 2 ^ j₁) % 2 = 1 := (ancRound_lt_two_mul_iff j₁ c₂).1 hright
  have hne' : c₁ / 2 ^ j₁ ≠ c₂ / 2 ^ j₁ := fun h ↦ by rw [h] at hb1'; omega
  have hle1 : j₁ ≤ j := Finset.le_max' S j₁ (Finset.mem_filter.2 ⟨Finset.mem_range.2 hj₁, hne'⟩)
  have hge1 : j ≤ j₁ := by
    by_contra hlt'
    have := div_pow_eq_of_div_pow_eq (by omega : j₁ + 1 ≤ j) hqeq
    exact hj_ne this
  exact ⟨by omega, by omega⟩

private theorem lt_of_ancRound_send_recv {j₁ j₂ c₁ c₂ : ℕ}
    (heq : ancRound j₁ c₁ = ancRound j₂ c₂)
    (hleft : 2 * c₁ < ancRound j₁ c₁) (hright : ancRound j₂ c₂ < 2 * c₂) : c₁ < c₂ := by
  have : 2 * c₁ < 2 * c₂ := lt_trans hleft (heq ▸ hright)
  omega

/-- The unique meeting round between two colors `c₁ < c₂ < 2 ^ h` in the height-`h` binary tree. -/
private noncomputable def meetRound (h c₁ c₂ : ℕ) : ℕ :=
  if hlt : c₁ < c₂ ∧ c₂ < 2 ^ h then
    ancRound (exists_unique_meetBit hlt.1 hlt.2).choose c₁
  else 0

private theorem meetRound_spec {h c₁ c₂ : ℕ} (hlt : c₁ < c₂) (hc₂ : c₂ < 2 ^ h) :
    ∃ j < h,
      meetRound h c₁ c₂ = ancRound j c₁ ∧
      ancRound j c₁ = ancRound j c₂ ∧
      2 * c₁ < meetRound h c₁ c₂ ∧
      meetRound h c₁ c₂ < 2 * c₂ := by
  have hex := exists_unique_meetBit hlt hc₂
  let j := hex.choose
  have hj := hex.choose_spec
  have hmr : meetRound h c₁ c₂ = ancRound j c₁ := by
    simp only [meetRound, hlt, hc₂, and_self, ↓reduceDIte]
    rfl
  exact ⟨j, hj.1, hmr, hj.2.1, hmr ▸ hj.2.2.1, hmr ▸ hj.2.1 ▸ hj.2.2.2.1⟩

private theorem meetRound_unique {h c₁ c₂ r : ℕ} (hlt : c₁ < c₂) (hc₂ : c₂ < 2 ^ h)
    {j₁ j₂ : ℕ} (hj₁ : j₁ < h) (hj₂ : j₂ < h)
    (hr₁ : r = ancRound j₁ c₁) (hr₂ : r = ancRound j₂ c₂)
    (hleft : 2 * c₁ < r) (hright : r < 2 * c₂) :
    r = meetRound h c₁ c₂ := by
  have hex := exists_unique_meetBit hlt hc₂
  have hj := hex.choose_spec
  have huniq := hj.2.2.2.2 j₁ hj₁ j₂ hj₂ (hr₁.symm.trans hr₂) (hr₁ ▸ hleft) (hr₂ ▸ hright)
  have hmr : meetRound h c₁ c₂ = ancRound hex.choose c₁ := by
    simp only [meetRound, hlt, hc₂, and_self, ↓reduceDIte]
  rw [hr₁, hmr, huniq.1]

/-! ### Algorithm A Sleeping Protocol -/

/-- Local state of a vertex executing Algorithm `A`. -/
structure AlgAState (I O : Type*) where
  /-- Vertex's proper initial color. -/
  color : ℕ
  /-- Vertex's local O-LOCAL input. -/
  inp : I
  /-- Multiset of parent decisions received so far. -/
  received : Multiset O
  /-- Vertex's computed O-LOCAL decision (populated at round `2 * color`). -/
  decision : Option O

/-- **Algorithm `A`** (`arXiv:2112.05344`, Section 3; after Barenboim–Maimon [BM21]):
given tree height `h` and an O-LOCAL decision rule `rule : I → Multiset O → O`, solves the
O-LOCAL problem along the proper-coloring orientation for any proper coloring with colors `< 2 ^ h`
in `2 ^ (h + 1)` clock rounds and at most `h + 1` awake rounds per vertex. -/
def algorithmA {I O : Type*} (rule : I → Multiset O → O) (h : ℕ) :
    SleepingProtocol (ℕ × I) (AlgAState I O) (Option O) O where
  init p := { color := p.1, inp := p.2, received := 0, decision := none }
  isAwake r s := decide (r = 2 * s.color ∨ ∃ j ∈ Finset.range h, r = ancRound j s.color)
  send r s := if r % 2 = 1 ∧ 2 * s.color < r then s.decision else none
  recv r s msgs :=
    if r = 2 * s.color then
      { s with decision := some (rule s.inp s.received) }
    else if r < 2 * s.color then
      { s with received := s.received + msgs.filterMap id }
    else
      s
  output s := s.decision.getD (rule s.inp s.received)

private theorem algorithmA_state_color_inp {V I O : Type*}
    (rule : I → Multiset O → O) (h : ℕ) (G : SimpleGraph V) [G.LocallyFinite]
    (c : V → ℕ) (x : V → I) (r : ℕ) (u : V) :
    ((algorithmA rule h).state G (fun v ↦ (c v, x v)) r u).color = c u ∧
      ((algorithmA rule h).state G (fun v ↦ (c v, x v)) r u).inp = x u := by
  induction r with
  | zero => exact ⟨rfl, rfl⟩
  | succ r ih =>
    rw [SleepingProtocol.state_succ]
    set st := (algorithmA rule h).state G (fun v ↦ (c v, x v)) r u
    split_ifs with haw
    · have hrec : ∀ msgs,
          ((algorithmA rule h).recv r st msgs).color = st.color ∧
          ((algorithmA rule h).recv r st msgs).inp = st.inp := fun msgs ↦ by
        change (if r = 2 * st.color then { st with decision := some (rule st.inp st.received) }
          else if r < 2 * st.color then { st with received := st.received + msgs.filterMap id }
          else st).color = st.color ∧
          (if r = 2 * st.color then { st with decision := some (rule st.inp st.received) }
          else if r < 2 * st.color then { st with received := st.received + msgs.filterMap id }
          else st).inp = st.inp
        split_ifs <;> exact ⟨rfl, rfl⟩
      exact ⟨(hrec _).1.trans ih.1, (hrec _).2.trans ih.2⟩
    · exact ih

/-- Every vertex is awake for at most `h + 1` rounds during `algorithmA rule h`. -/
theorem algorithmA_awakeRounds_le {V I O : Type*}
    (rule : I → Multiset O → O) (h : ℕ) (G : SimpleGraph V) [G.LocallyFinite]
    (c : V → ℕ) (x : V → I) (R : ℕ) (u : V) :
    (algorithmA rule h).awakeRounds G (fun v ↦ (c v, x v)) R u ≤ h + 1 := by
  let S : Finset ℕ := insert (2 * c u) ((Finset.range h).image (fun j ↦ ancRound j (c u)))
  have hle : (algorithmA rule h).awakeRounds G (fun v ↦ (c v, x v)) R u ≤ S.card := by
    refine SleepingProtocol.awakeRounds_le_card_of_subset _ _ _ _ _ fun r _ haw ↦ ?_
    have hcol : ((algorithmA rule h).state G (fun v ↦ (c v, x v)) r u).color = c u :=
      (algorithmA_state_color_inp rule h G c x r u).1
    have hcond : r = 2 * c u ∨ ∃ j ∈ Finset.range h, r = ancRound j (c u) := by
      change decide (r = 2 * ((algorithmA rule h).state G (fun v ↦ (c v, x v)) r u).color ∨
        ∃ j ∈ Finset.range h,
          r = ancRound j ((algorithmA rule h).state G (fun v ↦ (c v, x v)) r u).color) = true
        at haw
      rw [hcol, decide_eq_true_iff] at haw
      exact haw
    rcases hcond with rfl | ⟨j, hj, rfl⟩
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨j, hj, rfl⟩)
  calc _ ≤ S.card := hle
    _ ≤ ((Finset.range h).image (fun j ↦ ancRound j (c u))).card + 1 := Finset.card_insert_le _ _
    _ ≤ (Finset.range h).card + 1 := Nat.add_le_add_right Finset.card_image_le 1
    _ = h + 1 := by rw [Finset.card_range]

/-- Worst-case awake complexity of `algorithmA rule h` is at most `h + 1`. -/
theorem algorithmA_awakeComplexity_le {V I O : Type*} [Fintype V]
    (rule : I → Multiset O → O) (h : ℕ) (G : SimpleGraph V) [G.LocallyFinite]
    (c : V → ℕ) (x : V → I) (R : ℕ) :
    (algorithmA rule h).awakeComplexity G (fun v ↦ (c v, x v)) R ≤ h + 1 :=
  ((algorithmA rule h).awakeComplexity_le_iff G _ R (h + 1)).2
    (algorithmA_awakeRounds_le rule h G c x R)

private theorem multiset_filterMap_id_map_ite {α β : Type*} (s : Multiset α)
    (p : α → Prop) [DecidablePred p] (f : α → β) :
    (s.map fun a ↦ if p a then some (f a) else none).filterMap id = (s.filter p).map f := by
  induction s using Quotient.inductionOn with
  | _ l =>
    change Multiset.ofList ((l.map fun a ↦ if p a then some (f a) else none).filterMap id) =
      Multiset.ofList ((l.filter fun a ↦ decide (p a)).map f)
    congr 1
    induction l with
    | nil => rfl
    | cons a t ih =>
      by_cases hp : p a
      · simp only [List.map_cons, hp, ↓reduceIte, List.filterMap_cons, id_eq, List.filter_cons,
          decide_eq_true_eq]
        exact congrArg (f a :: ·) ih
      · simp only [List.map_cons, hp, ↓reduceIte, List.filterMap_cons, id_eq, List.filter_cons,
          decide_eq_true_eq]
        exact ih

private theorem algorithmA_state_invariant {V I O : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (rule : I → Multiset O → O) (h : ℕ)
    (c : V → ℕ) (hc : ∀ u v, G.Adj u v → c u ≠ c v) (hbound : ∀ u, c u < 2 ^ h) (x : V → I) :
    ∀ r : ℕ, ∀ u : V,
      let st := (algorithmA rule h).state G (fun v ↦ (c v, x v)) r u
      let sol := evalOLocal rule (orientationOfProperColoring G c hc) x
      st.received =
        (((G.neighborFinset u).filter fun w ↦ c w < c u ∧ meetRound h (c w) (c u) < r).val.map
          sol) ∧
      st.decision = if 2 * c u < r then some (sol u) else none := by
  classical
  set sol := evalOLocal rule (orientationOfProperColoring G c hc) x
  set A := algorithmA rule h
  set inp : V → ℕ × I := fun v ↦ (c v, x v)
  intro r
  induction r with
  | zero =>
    intro u
    refine ⟨?_, by simp [A, algorithmA]⟩
    change (0 : Multiset O) = _
    have hempty : ((G.neighborFinset u).filter fun w ↦
        c w < c u ∧ meetRound h (c w) (c u) < 0) = ∅ := by
      ext w
      simp
    rw [hempty]
    rfl
  | succ r ih =>
    intro u
    obtain ⟨ih_rec, ih_dec⟩ := ih u
    have hcol_u : (A.state G inp r u).color = c u :=
      (algorithmA_state_color_inp rule h G c x r u).1
    have hinp_u : (A.state G inp r u).inp = x u :=
      (algorithmA_state_color_inp rule h G c x r u).2
    have h_isAwake_iff : ∀ v : V,
        A.isAwake r (A.state G inp r v) = true ↔
          r = 2 * c v ∨ ∃ j ∈ Finset.range h, r = ancRound j (c v) := fun v ↦ by
      have hv_col := (algorithmA_state_color_inp rule h G c x r v).1
      change (decide (r = 2 * (A.state G inp r v).color ∨
        ∃ j ∈ Finset.range h, r = ancRound j (A.state G inp r v).color)) = true ↔ _
      rw [hv_col, decide_eq_true_iff]
    rw [SleepingProtocol.state_succ]
    rcases lt_trichotomy r (2 * c u) with hlt | heq | hgt
    · -- Case 1: `r < 2 * c u` (before `u`'s leaf round)
      by_cases haw : A.isAwake r (A.state G inp r u) = true
      · -- Subcase 1a: `u` wakes up at ancestor round `r < 2 * c u` to listen
        have h_anc_u : ∃ j ∈ Finset.range h, r = ancRound j (c u) := by
          rcases (h_isAwake_iff u).1 haw with h2 | hanc
          · omega
          · exact hanc
        obtain ⟨ju, hju_mem, hju_eq⟩ := h_anc_u
        have hju_lt : ju < h := Finset.mem_range.1 hju_mem
        have hne_u : r ≠ 2 * c u := Nat.ne_of_lt hlt
        simp only [haw, ↓reduceIte]
        have hrec_lt : ∀ ms, A.recv r (A.state G inp r u) ms =
            { A.state G inp r u with received := (A.state G inp r u).received + ms.filterMap id } :=
          fun ms ↦ by
            change (if r = 2 * (A.state G inp r u).color then _
              else if r < 2 * (A.state G inp r u).color then _ else _) = _
            have h1 : r ≠ 2 * (A.state G inp r u).color := hcol_u ▸ hne_u
            have h2 : r < 2 * (A.state G inp r u).color := hcol_u ▸ hlt
            simp only [h1, h2, ↓reduceIte]
        rw [hrec_lt]
        have hnot1 : ¬ 2 * c u < r := by omega
        have hnot2 : ¬ 2 * c u < r + 1 := by omega
        refine ⟨?_, by simp only [ih_dec, hnot1, hnot2, ↓reduceIte]⟩
        dsimp only
        rw [ih_rec]
        -- Identify the messages received from awake neighbors sending `some _` at round `r`
        let awakeNbrs := (G.neighborFinset u).filter fun w ↦ A.isAwake r (A.state G inp r w)
        have hsend_eq : ∀ w ∈ awakeNbrs,
            A.send r (A.state G inp r w) =
              if c w < c u ∧ meetRound h (c w) (c u) = r then some (sol w) else none := by
          intro w hw
          have hw_aw : A.isAwake r (A.state G inp r w) = true := (Finset.mem_filter.1 hw).2
          have hw_col : (A.state G inp r w).color = c w :=
            (algorithmA_state_color_inp rule h G c x r w).1
          have hw_dec : (A.state G inp r w).decision = if 2 * c w < r then some (sol w) else none :=
            (ih w).2
          change (if r % 2 = 1 ∧ 2 * (A.state G inp r w).color < r then
            (A.state G inp r w).decision else none) = _
          rw [hw_col, hw_dec]
          have hrodd : r % 2 = 1 := hju_eq ▸ ancRound_mod_two ju (c u)
          by_cases hcond : c w < c u ∧ meetRound h (c w) (c u) = r
          · obtain ⟨hw_lt, hmr_eq⟩ := hcond
            obtain ⟨_, _, _, _, h2w_lt, _⟩ := meetRound_spec hw_lt (hbound u)
            have h2w : 2 * c w < r := hmr_eq ▸ h2w_lt
            simp [hrodd, h2w, hw_lt, hmr_eq]
          · simp only [hcond, ↓reduceIte]
            split_ifs with h1 h2
            · exfalso
              have h_anc_w : ∃ jw ∈ Finset.range h, r = ancRound jw (c w) := by
                rcases (h_isAwake_iff w).1 hw_aw with h2w | hanc
                · omega
                · exact hanc
              obtain ⟨jw, hjw_mem, hjw_eq⟩ := h_anc_w
              have hcw_lt : c w < c u :=
                lt_of_ancRound_send_recv (hjw_eq.symm.trans hju_eq)
                  (hjw_eq ▸ h1.2) (hju_eq ▸ hlt)
              have hmr := meetRound_unique hcw_lt (hbound u) (Finset.mem_range.1 hjw_mem) hju_lt
                hjw_eq hju_eq h1.2 hlt
              exact hcond ⟨hcw_lt, hmr.symm⟩
            · rfl
            · rfl
        have hmap_eq : (awakeNbrs.val.map fun w ↦ A.send r (A.state G inp r w)) =
            (awakeNbrs.val.map fun w ↦
              if c w < c u ∧ meetRound h (c w) (c u) = r then some (sol w) else none) :=
          Multiset.map_congr rfl fun w hw ↦ hsend_eq w hw
        rw [hmap_eq, multiset_filterMap_id_map_ite, ← Finset.filter_val]
        have hfilt_eq : (awakeNbrs.filter fun w ↦ c w < c u ∧ meetRound h (c w) (c u) = r) =
            ((G.neighborFinset u).filter fun w ↦ c w < c u ∧ meetRound h (c w) (c u) = r) := by
          ext w
          simp only [Finset.mem_filter, awakeNbrs]
          constructor
          · rintro ⟨⟨hw_nbr, _⟩, hw_lt, hmr⟩
            exact ⟨hw_nbr, hw_lt, hmr⟩
          · rintro ⟨hw_nbr, hw_lt, hmr⟩
            refine ⟨⟨hw_nbr, (h_isAwake_iff w).2 ?_⟩, hw_lt, hmr⟩
            obtain ⟨j, hj_lt, hmr_j, _, _, _⟩ := meetRound_spec hw_lt (hbound u)
            exact Or.inr ⟨j, Finset.mem_range.2 hj_lt, hmr.symm.trans hmr_j⟩
        rw [hfilt_eq, ← Multiset.map_add]
        congr 1
        have hdisj : Disjoint
            ((G.neighborFinset u).filter fun w ↦ c w < c u ∧ meetRound h (c w) (c u) < r)
            ((G.neighborFinset u).filter fun w ↦ c w < c u ∧ meetRound h (c w) (c u) = r) := by
          rw [Finset.disjoint_filter]
          intro w _ h1 h2
          omega
        have hunion :
            ((G.neighborFinset u).filter fun w ↦ c w < c u ∧ meetRound h (c w) (c u) < r).disjUnion
            ((G.neighborFinset u).filter fun w ↦ c w < c u ∧ meetRound h (c w) (c u) = r) hdisj =
            ((G.neighborFinset u).filter fun w ↦ c w < c u ∧ meetRound h (c w) (c u) < r + 1) := by
          ext w
          simp only [Finset.mem_disjUnion, Finset.mem_filter]
          constructor
          · rintro (⟨hw, h1, h2⟩ | ⟨hw, h1, h2⟩) <;> exact ⟨hw, h1, by omega⟩
          · rintro ⟨hw, h1, h2⟩
            rcases lt_or_eq_of_le (Nat.le_of_lt_succ h2) with hlt' | heq'
            · exact Or.inl ⟨hw, h1, hlt'⟩
            · exact Or.inr ⟨hw, h1, heq'⟩
        rw [← hunion, Finset.disjUnion_val]
      · -- Subcase 1b: `u` is asleep at round `r < 2 * c u`
        have haw_f : A.isAwake r (A.state G inp r u) = false := by
          cases hb : A.isAwake r (A.state G inp r u)
          · rfl
          · exact absurd hb haw
        simp only [haw_f, Bool.false_eq_true, ↓reduceIte]
        have hnot1 : ¬ 2 * c u < r := by omega
        have hnot2 : ¬ 2 * c u < r + 1 := by omega
        refine ⟨?_, by simp only [ih_dec, hnot1, hnot2, ↓reduceIte]⟩
        rw [ih_rec]
        congr 1
        have hfin : ((G.neighborFinset u).filter fun w ↦
            c w < c u ∧ meetRound h (c w) (c u) < r) =
            ((G.neighborFinset u).filter fun w ↦
            c w < c u ∧ meetRound h (c w) (c u) < r + 1) := by
          ext w
          simp only [Finset.mem_filter]
          constructor
          · rintro ⟨hw, hw_lt, hmr⟩; exact ⟨hw, hw_lt, by omega⟩
          · rintro ⟨hw, hw_lt, hmr⟩
            refine ⟨hw, hw_lt, ?_⟩
            by_contra hge
            have hmr_eq : meetRound h (c w) (c u) = r := by omega
            obtain ⟨j, hj_lt, hmr_j, hj_eq, _, _⟩ := meetRound_spec hw_lt (hbound u)
            have : A.isAwake r (A.state G inp r u) = true :=
              (h_isAwake_iff u).2 (Or.inr ⟨j, Finset.mem_range.2 hj_lt,
                hmr_eq.symm.trans (hmr_j.trans hj_eq)⟩)
            exact haw this
        rw [hfin]
    · -- Case 2: `r = 2 * c u` (leaf round of `u`: computes `sol u`)
      have haw : A.isAwake r (A.state G inp r u) = true := (h_isAwake_iff u).2 (Or.inl heq)
      simp only [haw, ↓reduceIte]
      have hrec_eq : ∀ ms, A.recv r (A.state G inp r u) ms =
          { A.state G inp r u with decision := some (rule (A.state G inp r u).inp
              (A.state G inp r u).received) } := fun ms ↦ by
        change (if r = 2 * (A.state G inp r u).color then _ else _) = _
        have h1 : r = 2 * (A.state G inp r u).color := hcol_u ▸ heq
        exact ite_eq_left_of_eq_true _ _ (eq_true h1)
      rw [hrec_eq, hinp_u]
      have hfilt_all : ((G.neighborFinset u).filter fun w ↦
          c w < c u ∧ meetRound h (c w) (c u) < r) =
          ((G.neighborFinset u).filter fun w ↦ c w < c u) := by
        ext w
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hw, hlt, _⟩; exact ⟨hw, hlt⟩
        · rintro ⟨hw, hlt⟩
          obtain ⟨_, _, _, _, _, hlt2⟩ := meetRound_spec hlt (hbound u)
          exact ⟨hw, hlt, heq ▸ hlt2⟩
      have hfilt_succ : ((G.neighborFinset u).filter fun w ↦
          c w < c u ∧ meetRound h (c w) (c u) < r + 1) =
          ((G.neighborFinset u).filter fun w ↦ c w < c u) := by
        ext w
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hw, hlt, _⟩; exact ⟨hw, hlt⟩
        · rintro ⟨hw, hlt⟩
          obtain ⟨_, _, _, _, _, hlt2⟩ := meetRound_spec hlt (hbound u)
          exact ⟨hw, hlt, by omega⟩
      have hlt_succ : 2 * c u < r + 1 := by omega
      refine ⟨?_, ?_⟩
      · exact ih_rec.trans (by rw [hfilt_all, hfilt_succ])
      · simp only [hlt_succ, ↓reduceIte]
        rw [ih_rec, hfilt_all]
        congr 1
        exact (evalOLocal_orientationOfProperColoring G rule c hc x u).symm
    · -- Case 3: `2 * c u < r` (after `u`'s leaf round: state unchanged)
      have hfilt_r : ((G.neighborFinset u).filter fun w ↦
          c w < c u ∧ meetRound h (c w) (c u) < r) =
          ((G.neighborFinset u).filter fun w ↦ c w < c u) := by
        ext w
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hw, hlt, _⟩; exact ⟨hw, hlt⟩
        · rintro ⟨hw, hlt⟩
          obtain ⟨_, _, _, _, _, hlt2⟩ := meetRound_spec hlt (hbound u)
          exact ⟨hw, hlt, lt_trans hlt2 hgt⟩
      have hfilt_succ : ((G.neighborFinset u).filter fun w ↦
          c w < c u ∧ meetRound h (c w) (c u) < r + 1) =
          ((G.neighborFinset u).filter fun w ↦ c w < c u) := by
        ext w
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hw, hlt, _⟩; exact ⟨hw, hlt⟩
        · rintro ⟨hw, hlt⟩
          obtain ⟨_, _, _, _, _, hlt2⟩ := meetRound_spec hlt (hbound u)
          exact ⟨hw, hlt, by omega⟩
      have hst_unch : ∀ ms : Multiset (Option O), (if A.isAwake r (A.state G inp r u) then
          A.recv r (A.state G inp r u) ms else A.state G inp r u) = A.state G inp r u :=
        fun ms ↦ by
          split_ifs with haw
          · change (if r = 2 * (A.state G inp r u).color then _
              else if r < 2 * (A.state G inp r u).color then _ else A.state G inp r u) = _
            have h1 : r ≠ 2 * (A.state G inp r u).color := by rw [hcol_u]; omega
            have h2 : ¬ r < 2 * (A.state G inp r u).color := by rw [hcol_u]; omega
            simp only [h1, h2, ↓reduceIte]
          · rfl
      rw [hst_unch]
      have hgt_succ : 2 * c u < r + 1 := by omega
      refine ⟨?_, ?_⟩
      · rw [ih_rec, hfilt_r, hfilt_succ]
      · simp only [ih_dec, hgt, hgt_succ, ↓reduceIte]

/-- After `2 ^ (h + 1)` clock rounds, `algorithmA rule h` outputs the exact O-LOCAL evaluation
`evalOLocal rule (orientationOfProperColoring G c hc) x` at every vertex. -/
theorem algorithmA_run {V I O : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (rule : I → Multiset O → O) (h : ℕ)
    (c : V → ℕ) (hc : ∀ u v, G.Adj u v → c u ≠ c v) (hbound : ∀ u, c u < 2 ^ h)
    (x : V → I) (u : V) :
    (algorithmA rule h).run G (fun v ↦ (c v, x v)) (2 ^ (h + 1)) u =
      evalOLocal rule (orientationOfProperColoring G c hc) x u := by
  rw [SleepingProtocol.run_eq_output_state]
  have hinv := (algorithmA_state_invariant G rule h c hc hbound x (2 ^ (h + 1)) u).2
  have hlt : 2 * c u < 2 ^ (h + 1) := by
    have := hbound u
    rw [pow_succ, mul_comm]
    omega
  simp only [hlt, ↓reduceIte] at hinv
  change ((algorithmA rule h).state G (fun v ↦ (c v, x v)) (2 ^ (h + 1)) u).decision.getD _ = _
  rw [hinv]
  rfl

/-- Clock-round bound for `algorithmA` with height `Nat.clog 2 d`: for `d ≥ 1`,
`2 ^ (Nat.clog 2 d + 1) ≤ 4 * d`. -/
theorem two_pow_clog_add_one_le {d : ℕ} (hd : 1 ≤ d) :
    2 ^ (Nat.clog 2 d + 1) ≤ 4 * d := by
  rcases eq_or_lt_of_le hd with rfl | hgt
  · simp
  · have hpos : 0 < Nat.clog 2 d := Nat.clog_pos (by omega) hgt
    have hprev : 2 ^ (Nat.clog 2 d - 1) < d := Nat.pow_pred_clog_lt_self (b := 2) hgt
    have hpow : 2 ^ (Nat.clog 2 d + 1) = 4 * 2 ^ (Nat.clog 2 d - 1) := by
      have : Nat.clog 2 d + 1 = (Nat.clog 2 d - 1) + 2 := by omega
      rw [this, pow_add]
      ring
    rw [hpow]
    omega

/-- **The Performance Property of Algorithm `A`** (`arXiv:2112.05344`, Section 3, after
Barenboim–Maimon [BM21]): given any proper `d`-vertex-coloring (`d ≥ 1`), `algorithmA` solves any
O-LOCAL problem `P` in `≤ Nat.clog 2 d + 1` (`O(log d)`) awake rounds and `2 ^ (Nat.clog 2 d + 1)`
(`≤ 4 * d = O(d)`) clock rounds. -/
theorem algorithmA_performance.{u} {I O : Type*} (P : OLocalProblem.{u} I O) (d : ℕ) (hd : 1 ≤ d) :
    let h := Nat.clog 2 d
    let R := 2 ^ (h + 1)
    R ≤ 4 * d ∧
    ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (c : V → ℕ) (_hc : ∀ u v, G.Adj u v → c u ≠ c v) (_hbound : ∀ u, c u < d) (x : V → I),
      P.Valid G x ((algorithmA P.decide h).run G (fun v ↦ (c v, x v)) R) ∧
        (algorithmA P.decide h).awakeComplexity G (fun v ↦ (c v, x v)) R ≤ h + 1 := by
  intro h R
  refine ⟨two_pow_clog_add_one_le hd, fun G _ c hc hbound x ↦ ?_⟩
  have hbound' : ∀ u, c u < 2 ^ h := fun u ↦
    lt_of_lt_of_le (hbound u) (Nat.le_pow_clog (by omega) d)
  have hrun : (algorithmA P.decide h).run G (fun v ↦ (c v, x v)) R =
      evalOLocal P.decide (orientationOfProperColoring G c hc) x :=
    funext fun u ↦ algorithmA_run G P.decide h c hc hbound' x u
  rw [hrun]
  exact ⟨P.valid_eval G (orientationOfProperColoring G c hc) x,
    algorithmA_awakeComplexity_le P.decide h G c x R⟩

end Papers.arxiv_2112_05344
