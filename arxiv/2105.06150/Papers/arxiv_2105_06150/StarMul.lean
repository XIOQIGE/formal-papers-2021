module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ath. Kehagias, A. C. Papazoglou, "An
   Algorithm for Limited Visibility Graph Searching", arXiv:2105.06150,
   https://arxiv.org/abs/2105.06150. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Papers.arxiv_2105_06150.Defs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases

/-!
# Star-Multiplication, Evolution Equivalence, and State-Space Size

This module proves the algebraic and graph-theoretic properties of star-multiplication
(``), the equivalence between the matrix evolution equation (``) at
target speed `s ≥ |V|` and infinite-speed connected-component contamination (`main.tex:462–463`),
the state-space cardinality formula `|Z| = |V|^K · 2^{|V|} + 1` (`main.tex:543–550`), the
equivalence of strict edge-only moves (``) and closed-neighborhood moves
(`main.tex:923`) for a single searcher (`K = 1`), the necessary visibility lemma, and the
counterexamples documenting the literal closed-neighborhood and loopless discrepancies in
Definitions 3.9–3.10 (``, ``).

## Main results

- `Papers.arxiv_2105_06150.starMul_assoc`, `starVecMul_starMul`, `starMul_mono`:
  associativity and monotonicity of max-min star-multiplication.
- `Papers.arxiv_2105_06150.evolveDirtySpeed_eq_evolveDirtyInf`:
  for any finite graph `G` with `|V| ≥ 1` and target speed `s ≥ |V| - 1` (with `s ≥ 1`, e.g.
  `s = |V|` as in `main.tex:462–463`), matrix evolution with `reflModAdjMatrix` coincides with
  infinite-speed reachability evolution `evolveDirtyInf`.
- `Papers.arxiv_2105_06150.card_searchState`, `card_searchState_one`:
  `|Z| = |V|^K · 2^{|V|} + 1` and concrete checks for `|V| ∈ {7, 10, 12, 20}`.
- `Papers.arxiv_2105_06150.minStrictClearingSteps_one_eq_minClearingSteps`:
  for `K = 1`, strict edge-only schedules and closed-neighborhood schedules have the same minimum
  clearing length.
- `Papers.arxiv_2105_06150.exists_visible_of_isClearingSchedule`:
  every vertex must be visible at some step of any clearing schedule.
- `Papers.arxiv_2105_06150.counterexample_literalModAdjMatrix_ne_visModAdjMatrix`,
  `counterexample_loopless_eq0303_clears_isolated_invisible`:
  compiling witnesses for the formalization notes on `` and ``.
-/

public section

namespace Papers.arxiv_2105_06150

open SimpleGraph

universe u

/-! ### Algebraic Properties of Star-Multiplication (``) -/

private theorem min_finset_sup {ι α : Type*} [LinearOrder α] [OrderBot α]
    (s : Finset ι) (a : α) (f : ι → α) :
    min a (s.sup f) = s.sup fun i ↦ min a (f i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons x s hx ih =>
    simp only [Finset.sup_cons]
    rw [min_max_distrib_left, ih]

private theorem finset_sup_min {ι α : Type*} [LinearOrder α] [OrderBot α]
    (s : Finset ι) (f : ι → α) (b : α) :
    min (s.sup f) b = s.sup fun i ↦ min (f i) b := by
  rw [min_comm, min_finset_sup]
  exact Finset.sup_congr rfl fun i _ ↦ min_comm _ _

/-- Star-multiplication is associative on any linearly ordered type with bottom element. -/
theorem starMul_assoc {ι κ μ ν α : Type*} [Fintype κ] [Fintype μ] [LinearOrder α] [OrderBot α]
    (P : Matrix ι κ α) (Q : Matrix κ μ α) (R : Matrix μ ν α) :
    starMul (starMul P Q) R = starMul P (starMul Q R) := by
  ext l p
  simp only [starMul_apply]
  calc
    Finset.univ.sup (fun m ↦ min (Finset.univ.sup fun k ↦ min (P l k) (Q k m)) (R m p))
      = Finset.univ.sup fun m ↦ Finset.univ.sup fun k ↦ min (min (P l k) (Q k m)) (R m p) := by
          refine Finset.sup_congr rfl fun m _ ↦ ?_
          exact finset_sup_min Finset.univ (fun k ↦ min (P l k) (Q k m)) (R m p)
    _ = Finset.univ.sup fun k ↦ Finset.univ.sup fun m ↦ min (P l k) (min (Q k m) (R m p)) := by
          rw [Finset.sup_comm]
          refine Finset.sup_congr rfl fun k _ ↦ Finset.sup_congr rfl fun m _ ↦ ?_
          exact min_assoc _ _ _
    _ = Finset.univ.sup fun k ↦ min (P l k) (Finset.univ.sup fun m ↦ min (Q k m) (R m p)) := by
          refine Finset.sup_congr rfl fun k _ ↦ ?_
          exact (min_finset_sup Finset.univ (P l k) (fun m ↦ min (Q k m) (R m p))).symm

/-- Compatibility of row-vector star-multiplication with matrix star-multiplication. -/
theorem starVecMul_starMul {κ μ ν α : Type*} [Fintype κ] [Fintype μ] [LinearOrder α] [OrderBot α]
    (v : κ → α) (P : Matrix κ μ α) (Q : Matrix μ ν α) :
    starVecMul (starVecMul v P) Q = starVecMul v (starMul P Q) := by
  ext n
  simp only [starVecMul_apply, starMul_apply]
  calc
    Finset.univ.sup (fun m ↦ min (Finset.univ.sup fun k ↦ min (v k) (P k m)) (Q m n))
      = Finset.univ.sup fun m ↦ Finset.univ.sup fun k ↦ min (min (v k) (P k m)) (Q m n) := by
          refine Finset.sup_congr rfl fun m _ ↦ ?_
          exact finset_sup_min Finset.univ (fun k ↦ min (v k) (P k m)) (Q m n)
    _ = Finset.univ.sup fun k ↦ Finset.univ.sup fun m ↦ min (v k) (min (P k m) (Q m n)) := by
          rw [Finset.sup_comm]
          refine Finset.sup_congr rfl fun k _ ↦ Finset.sup_congr rfl fun m _ ↦ ?_
          exact min_assoc _ _ _
    _ = Finset.univ.sup fun k ↦ min (v k) (Finset.univ.sup fun m ↦ min (P k m) (Q m n)) := by
          refine Finset.sup_congr rfl fun k _ ↦ ?_
          exact (min_finset_sup Finset.univ (v k) (fun m ↦ min (P k m) (Q m n))).symm

/-- Monotonicity of matrix star-multiplication. -/
@[gcongr]
theorem starMul_mono {ι κ μ α : Type*} [Fintype κ] [LinearOrder α] [OrderBot α]
    {P₁ P₂ : Matrix ι κ α} {Q₁ Q₂ : Matrix κ μ α}
    (hP : ∀ l m, P₁ l m ≤ P₂ l m) (hQ : ∀ m n, Q₁ m n ≤ Q₂ m n) (l : ι) (n : μ) :
    starMul P₁ Q₁ l n ≤ starMul P₂ Q₂ l n := by
  simp only [starMul_apply]
  exact Finset.sup_mono_fun fun m _ ↦ min_le_min (hP l m) (hQ m n)

/-- Monotonicity of row-vector star-multiplication. -/
@[gcongr]
theorem starVecMul_mono {κ μ α : Type*} [Fintype κ] [LinearOrder α] [OrderBot α]
    {v₁ v₂ : κ → α} {Q₁ Q₂ : Matrix κ μ α}
    (hv : ∀ m, v₁ m ≤ v₂ m) (hQ : ∀ m n, Q₁ m n ≤ Q₂ m n) (n : μ) :
    starVecMul v₁ Q₁ n ≤ starVecMul v₂ Q₂ n := by
  simp only [starVecMul_apply]
  exact Finset.sup_mono_fun fun m _ ↦ min_le_min (hv m) (hQ m n)

/-! ### Binary (`{0, 1}`-Valued) Star-Multiplication and Walk Reachability -/

/-- A `{0, 1}`-valued matrix predicate on `ℕ`-valued matrices. -/
def IsZeroOneMatrix {ι κ : Type*} (M : Matrix ι κ ℕ) : Prop :=
  ∀ i j, M i j = 0 ∨ M i j = 1

/-- A `{0, 1}`-valued vector predicate on `ℕ`-valued vectors. -/
def IsZeroOneVec {κ : Type*} (v : κ → ℕ) : Prop :=
  ∀ i, v i = 0 ∨ v i = 1

theorem isZeroOneVec_boolToNatVec {V : Type u} (d : V → Bool) :
    IsZeroOneVec (boolToNatVec d) := fun x ↦ by
  cases h : d x
  · exact Or.inl ((boolToNatVec_eq_zero_iff d x).2 h)
  · exact Or.inr ((boolToNatVec_eq_one_iff d x).2 h)

theorem isZeroOneMatrix_reflModAdjMatrix {V : Type u} {K : ℕ} (G : SimpleGraph V) [DecidableEq V]
    [DecidableRel G.Adj] (B : Matrix V V Bool) (u : PositionVec V K) :
    IsZeroOneMatrix (reflModAdjMatrix G B u) :=
  fun x y ↦ reflModAdjMatrix_eq_zero_or_one G B u x y

private theorem nat_sup_le_one {κ : Type*} [Fintype κ] {f : κ → ℕ}
    (hf : ∀ m, f m ≤ 1) : Finset.univ.sup f ≤ 1 :=
  Finset.sup_le fun m _ ↦ hf m

private theorem nat_sup_eq_one_iff {κ : Type*} [Fintype κ] {f : κ → ℕ}
    (hf : ∀ m, f m = 0 ∨ f m = 1) :
    Finset.univ.sup f = 1 ↔ ∃ m : κ, f m = 1 := by
  have hle : Finset.univ.sup f ≤ 1 := nat_sup_le_one fun m ↦ by
    rcases hf m with h | h <;> omega
  constructor
  · intro h1
    by_contra hno
    push Not at hno
    have h0 : Finset.univ.sup f ≤ 0 := Finset.sup_le fun m _ ↦ by
      rcases hf m with h | h
      · omega
      · exact absurd h (hno m)
    omega
  · rintro ⟨m, hm⟩
    have hge : 1 ≤ Finset.univ.sup f := hm ▸ Finset.le_sup (f := f) (Finset.mem_univ m)
    omega

theorem isZeroOneMatrix_starMul {ι κ μ : Type*} [Fintype κ]
    {P : Matrix ι κ ℕ} {Q : Matrix κ μ ℕ}
    (hP : IsZeroOneMatrix P) (hQ : IsZeroOneMatrix Q) :
    IsZeroOneMatrix (starMul P Q) := by
  intro l n
  have hle : starMul P Q l n ≤ 1 := by
    rw [starMul_apply]
    exact nat_sup_le_one fun m ↦ by
      rcases hP l m with h | h <;> rcases hQ m n with h' | h' <;> simp [h, h']
  omega

theorem starMul_eq_one_iff {ι κ μ : Type*} [Fintype κ]
    {P : Matrix ι κ ℕ} {Q : Matrix κ μ ℕ}
    (hP : IsZeroOneMatrix P) (hQ : IsZeroOneMatrix Q) (l : ι) (n : μ) :
    starMul P Q l n = 1 ↔ ∃ m : κ, P l m = 1 ∧ Q m n = 1 := by
  rw [starMul_apply, nat_sup_eq_one_iff]
  · constructor
    · rintro ⟨m, hm⟩
      refine ⟨m, ?_, ?_⟩
      · rcases hP l m with h | h <;> rcases hQ m n with h' | h' <;> simp_all
      · rcases hP l m with h | h <;> rcases hQ m n with h' | h' <;> simp_all
    · rintro ⟨m, h1, h2⟩
      exact ⟨m, by simp [h1, h2]⟩
  · intro m
    rcases hP l m with h | h <;> rcases hQ m n with h' | h' <;> simp [h, h']

theorem starVecMul_eq_one_iff {κ μ : Type*} [Fintype κ]
    {v : κ → ℕ} {Q : Matrix κ μ ℕ}
    (hv : IsZeroOneVec v) (hQ : IsZeroOneMatrix Q) (n : μ) :
    starVecMul v Q n = 1 ↔ ∃ m : κ, v m = 1 ∧ Q m n = 1 := by
  rw [starVecMul_apply, nat_sup_eq_one_iff]
  · constructor
    · rintro ⟨m, hm⟩
      refine ⟨m, ?_, ?_⟩
      · rcases hv m with h | h <;> rcases hQ m n with h' | h' <;> simp_all
      · rcases hv m with h | h <;> rcases hQ m n with h' | h' <;> simp_all
    · rintro ⟨m, h1, h2⟩
      exact ⟨m, by simp [h1, h2]⟩
  · intro m
    rcases hv m with h | h <;> rcases hQ m n with h' | h' <;> simp [h, h']

theorem isZeroOneMatrix_starPowNat {V : Type u} [Fintype V] [DecidableEq V]
    {M : Matrix V V ℕ} (hM : IsZeroOneMatrix M) (s : ℕ) :
    IsZeroOneMatrix (starPowNat M s) := by
  induction s with
  | zero =>
    intro x y
    rw [starPowNat_zero]
    split_ifs <;> simp
  | succ s ih =>
    rw [starPowNat_succ]
    exact isZeroOneMatrix_starMul ih hM

theorem starPowNat_one_of_isZeroOneMatrix {V : Type u} [Fintype V] [DecidableEq V]
    {M : Matrix V V ℕ} (hM : IsZeroOneMatrix M) : starPowNat M 1 = M := by
  ext x y
  have h1 : IsZeroOneMatrix (starPowNat M 1) := isZeroOneMatrix_starPowNat hM 1
  have h0 : IsZeroOneMatrix (starPowNat M 0) := isZeroOneMatrix_starPowNat hM 0
  have hiff : starPowNat M 1 x y = 1 ↔ M x y = 1 := by
    rw [starPowNat_succ, starMul_eq_one_iff h0 hM]
    constructor
    · rintro ⟨m, hm, hmy⟩
      rw [starPowNat_zero] at hm
      split_ifs at hm with hxm
      exact hxm ▸ hmy
    · intro hxy
      exact ⟨x, by simp [starPowNat_zero], hxy⟩
  rcases h1 x y with h | h <;> rcases hM x y with h' | h'
  · rw [h, h']
  · exact absurd (hiff.2 h') (by omega)
  · exact absurd (hiff.1 h) (by omega)
  · rw [h, h']

/-- Exact walk-length characterization of `starPowNat (reflModAdjMatrix G B u) (s + 1)`:
entry `(x, y)` equals `1` iff both `x` and `y` are invisible and joined by a walk of length
at most `s + 1` in the invisible subgraph `G.induce (visibleSet B u)ᶜ`. -/
theorem starPowNat_reflModAdjMatrix_succ_eq_one_iff {V : Type u} {K : ℕ}
    (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (B : Matrix V V Bool) (u : PositionVec V K) (s : ℕ) (x y : V) :
    starPowNat (reflModAdjMatrix G B u) (s + 1) x y = 1 ↔
      ∃ (hx : x ∈ (visibleSet B u)ᶜ) (hy : y ∈ (visibleSet B u)ᶜ)
        (p : (G.induce (visibleSet B u)ᶜ).Walk ⟨x, hx⟩ ⟨y, hy⟩), p.length ≤ s + 1 := by
  have hM := isZeroOneMatrix_reflModAdjMatrix G B u
  induction s generalizing y with
  | zero =>
    rw [starPowNat_one_of_isZeroOneMatrix hM, reflModAdjMatrix_eq_one_iff]
    constructor
    · rintro ⟨hx, hy, rfl | hadj⟩
      · exact ⟨hx, hy, .nil, by simp⟩
      · exact ⟨hx, hy, .cons (show (G.induce _).Adj ⟨x, hx⟩ ⟨y, hy⟩ from hadj) .nil, by simp⟩
    · rintro ⟨hx, hy, p, hlen⟩
      refine ⟨hx, hy, ?_⟩
      cases p with
      | nil => exact Or.inl rfl
      | cons hadj p' =>
        cases p' with
        | nil => exact Or.inr hadj
        | cons _ _ => simp at hlen
  | succ s ih =>
    rw [starPowNat_succ, starMul_eq_one_iff (isZeroOneMatrix_starPowNat hM (s + 1)) hM]
    constructor
    · rintro ⟨m, hm, hmy⟩
      obtain ⟨hx, hm', p, hlen⟩ := (ih m).1 hm
      obtain ⟨_, hy, rfl | hadj⟩ := (reflModAdjMatrix_eq_one_iff G B u m y).1 hmy
      · exact ⟨hx, hy, p, by omega⟩
      · refine ⟨hx, hy, p.concat (show (G.induce _).Adj ⟨m, hm'⟩ ⟨y, hy⟩ from hadj), ?_⟩
        simp only [SimpleGraph.Walk.length_concat]
        omega
    · rintro ⟨hx, hy, p, hlen⟩
      cases hr : p.reverse with
      | nil =>
        refine ⟨x, (ih x).2 ⟨hx, hx, .nil, by simp⟩, ?_⟩
        exact (reflModAdjMatrix_eq_one_iff G B u x x).2 ⟨hx, hx, Or.inl rfl⟩
      | @cons _ m _ hadjLast r' =>
        have hlenr : r'.length ≤ s + 1 := by
          have hrevlen := congrArg SimpleGraph.Walk.length hr
          simp only [SimpleGraph.Walk.length_reverse, SimpleGraph.Walk.length_cons] at hrevlen
          omega
        refine ⟨m.1, (ih m.1).2 ⟨hx, m.2, r'.reverse, by simpa using hlenr⟩, ?_⟩
        exact (reflModAdjMatrix_eq_one_iff G B u m.1 y).2 ⟨m.2, hy, Or.inr hadjLast.symm⟩

/-- **Finite-Speed to Infinite-Speed Equivalence (`main.tex:462–463`, ``)**:
On any finite graph with `N = |V|` vertices, whenever the target speed satisfies `s ≥ 1` and
`N - 1 ≤ s` (in particular `s = N` for any nonempty graph), the matrix evolution equation
`d(t + 1) = d(t) * (\overline{A}^+(u(t)))^{*s}` coincides identically with infinite-speed
connected-component contamination `evolveDirtyInf`. -/
theorem evolveDirtySpeed_eq_evolveDirtyInf {V : Type u} {K : ℕ}
    (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (B : Matrix V V Bool) {s : ℕ} (hs1 : 1 ≤ s) (hsN : Fintype.card V - 1 ≤ s)
    (d : ContaminationVec V) (u : PositionVec V K) :
    evolveDirtySpeed G B s d u = evolveDirtyInf G B d u := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
  ext y
  have hM := isZeroOneMatrix_reflModAdjMatrix G B u
  have hP := isZeroOneMatrix_starPowNat hM (k + 1)
  have hiff : evolveDirtySpeed G B (k + 1) d u y = true ↔ evolveDirtyInf G B d u y = true := by
    rw [evolveDirtySpeed_eq_true_iff, starVecMul_eq_one_iff (isZeroOneVec_boolToNatVec d) hP,
      evolveDirtyInf_eq_true_iff]
    constructor
    · rintro ⟨x, hdx, hpow⟩
      rw [boolToNatVec_eq_one_iff] at hdx
      obtain ⟨hx, hy, p, _⟩ := (starPowNat_reflModAdjMatrix_succ_eq_one_iff G B u k x y).1 hpow
      exact ⟨hy, x, hx, hdx, ⟨p⟩⟩
    · rintro ⟨hy, x, hx, hdx, hreach⟩
      classical
      obtain ⟨p⟩ := hreach
      let q := p.toPath
      have hnodup : q.1.support.Nodup := q.2.support_nodup
      have hcard : q.1.support.length ≤ Fintype.card ↥((visibleSet B u)ᶜ) := by
        have hsub : q.1.support.toFinset ⊆ Finset.univ := Finset.subset_univ _
        have hlen := List.toFinset_card_of_nodup hnodup
        calc q.1.support.length = q.1.support.toFinset.card := hlen.symm
          _ ≤ Finset.univ.card := Finset.card_le_card hsub
          _ = Fintype.card ↥((visibleSet B u)ᶜ) := rfl
      have hsubcard : Fintype.card ↥((visibleSet B u)ᶜ) ≤ Fintype.card V :=
        Fintype.card_subtype_le _
      have hqlen : q.1.length ≤ k + 1 := by
        have hsup : q.1.support.length = q.1.length + 1 := SimpleGraph.Walk.length_support q.1
        omega
      refine ⟨x, (boolToNatVec_eq_one_iff d x).2 hdx, ?_⟩
      exact (starPowNat_reflModAdjMatrix_succ_eq_one_iff G B u k x y).2 ⟨hx, hy, q.1, hqlen⟩
  cases h1 : evolveDirtySpeed G B (k + 1) d u y <;> cases h2 : evolveDirtyInf G B d u y <;>
    simp_all

/-- At `s = |V|` (for any nonempty finite graph), speed-`s` state evolution equals infinite-speed
evolution (`main.tex:462–463`). -/
theorem evolveStateSpeed_card_eq_evolveStateInf {V : Type u} {K : ℕ}
    (G : SimpleGraph V) [Fintype V] [Nonempty V] [DecidableEq V] [DecidableRel G.Adj]
    (B : Matrix V V Bool) (z : SearchState V K) (u : ControlVec V K) :
    evolveStateSpeed G B (Fintype.card V) z u = evolveStateInf G B z u := by
  rw [evolveStateSpeed_eq, evolveStateInf_eq,
    evolveDirtySpeed_eq_evolveDirtyInf G B Fintype.card_pos (Nat.sub_le _ _)]

/-- At `s = |V|`, Preliminary LVGS clearing schedules under matrix evolution (``)
are identical to infinite-speed clearing schedules. -/
theorem isSpeedClearingSchedule_card_iff {V : Type u} {K : ℕ}
    (G : SimpleGraph V) [Fintype V] [Nonempty V] [DecidableEq V] [DecidableRel G.Adj]
    (B : Matrix V V Bool) (u : List (ControlVec V K)) :
    IsSpeedClearingSchedule G B (Fintype.card V) u ↔ IsClearingSchedule G B u := by
  have hrun : ∀ z : SearchState V K,
      runScheduleSpeed G B (Fintype.card V) z u = runScheduleInf G B z u := by
    induction u with
    | nil => intro z; simp
    | cons a us ih =>
      intro z
      rw [runScheduleSpeed_cons, runScheduleInf_cons,
        evolveStateSpeed_card_eq_evolveStateInf, ih]
  rw [isSpeedClearingSchedule_iff, isClearingSchedule_iff, hrun]

/-! ### State Space Cardinality (`main.tex:543–550, 829–830, 838–840`) -/

/-- Exact cardinality of the state space `Z = (V^K × {0, 1}^V) ∪ {[λ, 1, ..., 1]}`:
`|Z| = |V|^K · 2^{|V|} + 1`. -/
theorem card_searchState {V : Type u} [Fintype V] [DecidableEq V] (K : ℕ) :
    Fintype.card (SearchState V K) = Fintype.card V ^ K * 2 ^ Fintype.card V + 1 := by
  rw [Fintype.card_congr (SearchState.equivSum V K), Fintype.card_sum, Fintype.card_unit,
    Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fun, Fintype.card_bool]
  omega

/-- Single-searcher state space cardinality `|Z| = |V| · 2^{|V|} + 1` (`main.tex:543–545`). -/
theorem card_searchState_one {V : Type u} [Fintype V] [DecidableEq V] :
    Fintype.card (SearchState V 1) = Fintype.card V * 2 ^ Fintype.card V + 1 := by
  simpa using card_searchState (V := V) 1

/-- Paper numerical check (`main.tex:546–548`): `|V| = 10`, `K = 1` gives `|Z| = 10,241`. -/
theorem card_searchState_fin10 :
    Fintype.card (SearchState (Fin 10) 1) = 10241 := by
  rw [card_searchState_one, Fintype.card_fin]
  decide

/-- Paper numerical check (`main.tex:548–550`): `|V| = 20`, `K = 1` gives `|Z| = 20,971,521`. -/
theorem card_searchState_fin20 :
    Fintype.card (SearchState (Fin 20) 1) = 20971521 := by
  rw [card_searchState_one, Fintype.card_fin]
  decide

/-- Paper numerical check (`main.tex:829–830`): `|V| = 7`, `K = 1` gives `|Z| = 897`. -/
theorem card_searchState_fin7 :
    Fintype.card (SearchState (Fin 7) 1) = 897 := by
  rw [card_searchState_one, Fintype.card_fin]
  decide

/-- Paper numerical check (`main.tex:838–840`): `|V| = 12`, `K = 1` gives `|Z| = 49,153`. -/
theorem card_searchState_fin12 :
    Fintype.card (SearchState (Fin 12) 1) = 49153 := by
  rw [card_searchState_one, Fintype.card_fin]
  decide

/-! ### Idempotence, Strict-vs-Closed Equivalence (`K = 1`), and Visibility Necessity -/

/-- Staying at the same configuration `u` does not change infinite-speed contamination. -/
theorem evolveDirtyInf_idempotent {V : Type u} {K : ℕ} (G : SimpleGraph V) (B : Matrix V V Bool)
    (d : ContaminationVec V) (u : PositionVec V K) :
    evolveDirtyInf G B (evolveDirtyInf G B d u) u = evolveDirtyInf G B d u := by
  ext y
  have hiff : evolveDirtyInf G B (evolveDirtyInf G B d u) u y = true ↔
      evolveDirtyInf G B d u y = true := by
    rw [evolveDirtyInf_eq_true_iff, evolveDirtyInf_eq_true_iff]
    constructor
    · rintro ⟨hy, x, hx, hdx, hxy⟩
      obtain ⟨_, w, hw, hdw, hwx⟩ := (evolveDirtyInf_eq_true_iff G B d u x).1 hdx
      exact ⟨hy, w, hw, hdw, hwx.trans hxy⟩
    · rintro ⟨hy, w, hw, hdw, hwy⟩
      exact ⟨hy, y, hy, (evolveDirtyInf_eq_true_iff G B d u y).2 ⟨hy, w, hw, hdw, hwy⟩, .refl _⟩
  cases h1 : evolveDirtyInf G B (evolveDirtyInf G B d u) u y <;>
    cases h2 : evolveDirtyInf G B d u y <;> simp_all

/-- Repeating control `u` immediately after transitioning by `u` is a no-op. -/
theorem evolveStateInf_idem {V : Type u} {K : ℕ} (G : SimpleGraph V) (B : Matrix V V Bool)
    (z : SearchState V K) (u : ControlVec V K) :
    evolveStateInf G B (evolveStateInf G B z u) u = evolveStateInf G B z u := by
  simp only [evolveStateInf_eq, SearchState.dirtyVec_placed, evolveDirtyInf_idempotent]

/-- Deduplicate consecutive identical elements in a list. -/
def dedupConsec {α : Type*} [DecidableEq α] : List α → List α
  | [] => []
  | [a] => [a]
  | a :: b :: l => if a = b then dedupConsec (b :: l) else a :: dedupConsec (b :: l)

private theorem dedupConsec_length_le {α : Type*} [DecidableEq α] (l : List α) :
    (dedupConsec l).length ≤ l.length := by
  match l with
  | [] => simp [dedupConsec]
  | [a] => simp [dedupConsec]
  | a :: b :: l =>
    simp only [dedupConsec]
    split_ifs
    · have := dedupConsec_length_le (b :: l)
      simp at this ⊢
      omega
    · have := dedupConsec_length_le (b :: l)
      simp at this ⊢
      omega

private theorem dedupConsec_head_eq {α : Type*} [DecidableEq α] (a : α) (l : List α) :
    ∃ t, dedupConsec (a :: l) = a :: t := by
  induction l generalizing a with
  | nil => exact ⟨[], rfl⟩
  | cons b l ih =>
    simp only [dedupConsec]
    split_ifs with hab
    · subst hab; exact ih a
    · exact ⟨dedupConsec (b :: l), rfl⟩

private theorem isStrictLegalSchedule_dedupConsec_one {V : Type u} [DecidableEq V]
    {G : SimpleGraph V} {u : List (ControlVec V 1)} (h : IsLegalSchedule G u) :
    IsStrictLegalSchedule G (dedupConsec u) := by
  match u with
  | [] => exact isStrictLegalSchedule_nil G
  | [a] => exact isStrictLegalSchedule_singleton G a
  | a :: b :: l =>
    rw [isLegalSchedule_cons_cons_iff] at h
    have ih := isStrictLegalSchedule_dedupConsec_one h.2
    simp only [dedupConsec]
    split_ifs with hab
    · exact ih
    · obtain ⟨t, ht⟩ := dedupConsec_head_eq b l
      rw [ht] at ih ⊢
      rw [isStrictLegalSchedule_cons_cons_iff]
      refine ⟨fun k ↦ ?_, ih⟩
      rcases h.1 k with heq | hadj
      · exfalso
        apply hab
        funext j
        have hk : j = k := Subsingleton.elim j k
        exact (hk ▸ heq).symm
      · exact hadj

private theorem runScheduleInf_dedupConsec {V : Type u} {K : ℕ} [DecidableEq V]
    (G : SimpleGraph V) (B : Matrix V V Bool) (z : SearchState V K) (u : List (ControlVec V K)) :
    runScheduleInf G B z (dedupConsec u) = runScheduleInf G B z u := by
  match u with
  | [] => rfl
  | [a] => rfl
  | a :: b :: l =>
    simp only [dedupConsec]
    split_ifs with hab
    · subst hab
      rw [runScheduleInf_dedupConsec G B z (a :: l)]
      simp only [runScheduleInf_cons, evolveStateInf_idem]
    · rw [runScheduleInf_cons, runScheduleInf_cons]
      exact runScheduleInf_dedupConsec G B (evolveStateInf G B z a) (b :: l)

/-- For a single searcher (`K = 1`), any closed-neighborhood clearing schedule (`main.tex:923`)
compresses to a strict edge-only clearing schedule (``) of at most the same
length. -/
theorem exists_strictClearingSchedule_of_isClearingSchedule_one {V : Type u}
    {G : SimpleGraph V} {B : Matrix V V Bool} {u : List (ControlVec V 1)}
    (hu : IsClearingSchedule G B u) :
    ∃ u' : List (ControlVec V 1), IsStrictClearingSchedule G B u' ∧ u'.length ≤ u.length := by
  classical
  rw [isClearingSchedule_iff] at hu
  refine ⟨dedupConsec u, (isStrictClearingSchedule_iff G B _).2
    ⟨isStrictLegalSchedule_dedupConsec_one hu.1, ?_⟩, dedupConsec_length_le u⟩
  rw [runScheduleInf_dedupConsec]
  exact hu.2

/-- **Strict vs. Closed-Neighborhood Equivalence (`K = 1`)**: For a single searcher, allowing
staying put (`j ∈ N[i]`, LVGS Algorithm line 923) and requiring strict edge moves
(`{x(t), u(t)} ∈ E`, Equation ``) yield the exact same minimum clearing length. -/
theorem minStrictClearingSteps_one_eq_minClearingSteps {V : Type u}
    (G : SimpleGraph V) (B : Matrix V V Bool) :
    minStrictClearingSteps G B 1 = minClearingSteps G B 1 := by
  refine le_antisymm ?_ ?_
  · rw [le_minClearingSteps_iff]
    intro u hu
    obtain ⟨u', hu', hlen⟩ := exists_strictClearingSchedule_of_isClearingSchedule_one hu
    exact (minStrictClearingSteps_le_of_isStrictClearingSchedule hu').trans (Nat.cast_le.2 hlen)
  · rw [le_minStrictClearingSteps_iff]
    intro u hu
    rw [isStrictClearingSchedule_iff] at hu
    exact minClearingSteps_le_of_isClearingSchedule
      ((isClearingSchedule_iff G B u).2 ⟨isLegalSchedule_of_isStrictLegalSchedule hu.1, hu.2⟩)

/-- If vertex `v` is never visible along schedule `u` and starts dirty in `z`, it remains dirty
after executing `u` under sequential dynamics. -/
theorem dirty_preserved_of_not_visible {V : Type u} {K : ℕ} (G : SimpleGraph V)
    (B : Matrix V V Bool) (v : V) (z : SearchState V K) (u : List (ControlVec V K))
    (hz : z.dirtyVec v = true) (hnot : ∀ w ∈ u, v ∉ visibleSet B w) :
    (runScheduleInf G B z u).dirtyVec v = true := by
  induction u generalizing z with
  | nil => simpa using hz
  | cons a us ih =>
    rw [runScheduleInf_cons]
    apply ih
    · rw [evolveStateInf_eq, SearchState.dirtyVec_placed, evolveDirtyInf_eq_true_iff]
      have ha : v ∈ (visibleSet B a)ᶜ := hnot a (List.mem_cons_self ..)
      exact ⟨ha, v, ha, hz, .refl _⟩
    · intro w hw
      exact hnot w (List.mem_cons_of_mem a hw)

/-- **Necessary Visibility Lemma (Sequential)**: In any clearing schedule `u`, every vertex
`v : V` must lie in the visible set of at least one searcher configuration along `u`. -/
theorem exists_visible_of_isClearingSchedule {V : Type u} {K : ℕ} {G : SimpleGraph V}
    {B : Matrix V V Bool} {u : List (ControlVec V K)} (hu : IsClearingSchedule G B u) (v : V) :
    ∃ w ∈ u, v ∈ visibleSet B w := by
  rw [isClearingSchedule_iff] at hu
  by_contra h
  push Not at h
  have hdirty := dirty_preserved_of_not_visible G B v .init u (by simp) h
  cases hz : runScheduleInf G B .init u with
  | init => exact SearchState.isClear_init (hz ▸ hu.2)
  | placed x d =>
    have hfalse : d v = false := (SearchState.isClear_placed_iff x d).1 (hz ▸ hu.2) v
    rw [hz, SearchState.dirtyVec_placed] at hdirty
    simp [hfalse] at hdirty

/-- If vertex `v` is never visible along `u` and starts dirty in `z`, it remains dirty after
executing `u` under concurrent dynamics. -/
theorem dirty_preserved_concurrent_of_not_visible {V : Type u} {K : ℕ} (G : SimpleGraph V)
    (B : Matrix V V Bool) (v : V) (z : SearchState V K) (u : List (ControlVec V K))
    (hz : z.dirtyVec v = true) (hnot : ∀ w ∈ u, v ∉ visibleSet B w) :
    (runScheduleConcurrent G B z u).dirtyVec v = true := by
  induction u generalizing z with
  | nil => simpa using hz
  | cons a us ih =>
    rw [runScheduleConcurrent_cons]
    apply ih
    · rw [evolveStateConcurrent_eq, SearchState.dirtyVec_placed]
      have ha : v ∈ (visibleSet B a)ᶜ := hnot a (List.mem_cons_self ..)
      cases hpos : z.extPos with
      | none =>
        rw [evolveDirtyConcurrent_none, evolveDirtyInf_eq_true_iff]
        exact ⟨ha, v, ha, hz, .refl _⟩
      | some x =>
        rw [evolveDirtyConcurrent_some_eq_true_iff]
        have hxa : v ∈ (visibleSet B x ∩ visibleSet B a)ᶜ := fun hmem ↦ ha hmem.2
        exact ⟨ha, hxa, v, hxa, hz, .refl _⟩
    · intro w hw
      exact hnot w (List.mem_cons_of_mem a hw)

/-- **Necessary Visibility Lemma (Concurrent)**: In any concurrent clearing schedule `u`, every
vertex `v : V` must be visible at some configuration along `u`. -/
theorem exists_visible_of_isConcurrentClearingSchedule {V : Type u} {K : ℕ} {G : SimpleGraph V}
    {B : Matrix V V Bool} {u : List (ControlVec V K)}
    (hu : IsConcurrentClearingSchedule G B u) (v : V) :
    ∃ w ∈ u, v ∈ visibleSet B w := by
  rw [isConcurrentClearingSchedule_iff] at hu
  by_contra h
  push Not at h
  have hdirty := dirty_preserved_concurrent_of_not_visible G B v .init u (by simp) h
  cases hz : runScheduleConcurrent G B .init u with
  | init => exact SearchState.isClear_init (hz ▸ hu.2)
  | placed x d =>
    have hfalse : d v = false := (SearchState.isClear_placed_iff x d).1 (hz ▸ hu.2) v
    rw [hz, SearchState.dirtyVec_placed] at hdirty
    simp [hfalse] at hdirty

/-! ### Formalization Note Counterexamples (`` and ``) -/

/-- **Counterexample to Literal Definition 3.9 (``, `main.tex:491–492`)**:
On the 3-vertex path `P_3` with zero-visibility `B = I` (`L = 0`) and a single searcher at vertex
`0`, vertices `1` and `2` are both invisible, so the visibility-filtered modified adjacency matrix
retains edge `(1, 2)` (`= 1`), whereas the literal `N[u_k]` formula in `` deletes
edge `(1, 2)` (`= 0`) because `1 ∈ N[0]`. -/
theorem counterexample_literalModAdjMatrix_ne_visModAdjMatrix :
    let G := pathGraph 3
    let B := distanceVisibility G 0
    let u : PositionVec (Fin 3) 1 := fun _ ↦ (0 : Fin 3)
    visModAdjMatrix G B u 1 2 = 1 ∧ literalModAdjMatrix G u 1 2 = 0 := by
  dsimp only
  have hadj12 : (pathGraph 3).Adj (1 : Fin 3) (2 : Fin 3) := by
    rw [pathGraph_adj]; left; rfl
  have hadj01 : (pathGraph 3).Adj (0 : Fin 3) (1 : Fin 3) := by
    rw [pathGraph_adj]; left; rfl
  constructor
  · rw [visModAdjMatrix_apply]
    have h1 : distanceVisibility (pathGraph 3) 0 0 1 = false := by
      rw [distanceVisibility_apply_eq_false_iff, Nat.cast_zero]
      exact (pathGraph 3).edist_pos_of_ne (by decide)
    have h2 : distanceVisibility (pathGraph 3) 0 0 2 = false := by
      rw [distanceVisibility_apply_eq_false_iff, Nat.cast_zero]
      exact (pathGraph 3).edist_pos_of_ne (by decide)
    have hcond : (∀ _ : Fin 1, distanceVisibility (pathGraph 3) 0 0 1 = false) ∧
        (∀ _ : Fin 1, distanceVisibility (pathGraph 3) 0 0 2 = false) :=
      ⟨fun _ ↦ h1, fun _ ↦ h2⟩
    split_ifs
    · rw [SimpleGraph.adjMatrix_apply]
      split_ifs
      rfl
  · rw [literalModAdjMatrix_apply]
    have hneg : ¬ ∀ _ : Fin 1,
        (1 : Fin 3) ≠ 0 ∧ ¬ (pathGraph 3).Adj 0 1 ∧ (2 : Fin 3) ≠ 0 ∧ ¬ (pathGraph 3).Adj 0 2 := by
      intro h
      exact (h 0).2.1 hadj01
    split_ifs
    rfl

/-- **Counterexample to Loopless Equation (``, `main.tex:508–509`)**:
On the 3-vertex path `P_3` with distance-`1` visibility `L = 1` and a single searcher at vertex
`0`, vertex `2` is invisible (`edist 0 2 = 2 > 1`) and isolated in `G \ Vis(0) = {2}`. Using the
loopless matrix `visModAdjMatrix`, every positive star-power `s ≥ 1` gives `0` at vertex `2`
(falsely marking `2` clear in one step), whereas `evolveDirtyInf` and the reflexive repair
`evolveDirtySpeed` keep vertex `2` dirty (`true`). -/
theorem counterexample_loopless_eq0303_clears_isolated_invisible (s : ℕ) (hs : 1 ≤ s) :
    let G := pathGraph 3
    let B := distanceVisibility G 1
    let u : PositionVec (Fin 3) 1 := fun _ ↦ (0 : Fin 3)
    starVecMul (boolToNatVec (allDirty (Fin 3))) (starPowNat (visModAdjMatrix G B u) s) 2 = 0 ∧
      evolveDirtyInf G B (allDirty (Fin 3)) u 2 = true ∧
      evolveDirtySpeed G B s (allDirty (Fin 3)) u 2 = true := by
  dsimp only
  have hvis0 : ∀ x : Fin 3, x ≠ 2 → distanceVisibility (pathGraph 3) 1 0 x = true := by
    intro x hx
    rw [distanceVisibility_one_eq_true_iff]
    fin_cases x
    · exact Or.inr rfl
    · exact Or.inl (by rw [pathGraph_adj]; left; rfl)
    · exact absurd rfl hx
  have hinvis2 : distanceVisibility (pathGraph 3) 1 0 2 = false := by
    rw [distanceVisibility_apply_eq_false_iff]
    have hnot1 : ¬ (pathGraph 3).edist 0 2 ≤ 1 := by
      rw [SimpleGraph.edist_le_one_iff_adj_or_eq, pathGraph_adj]
      decide
    exact lt_of_not_ge hnot1
  have hzero : visModAdjMatrix (pathGraph 3)
      (distanceVisibility (pathGraph 3) 1) (fun _ : Fin 1 ↦ 0) = 0 := by
    ext x y
    rw [visModAdjMatrix_apply, Matrix.zero_apply]
    split_ifs with h
    · by_cases hx : x = 2
      · by_cases hy : y = 2
        · subst hx; subst hy
          simp [SimpleGraph.adjMatrix_apply]
        · exact absurd (h.2 0) (by simp [hvis0 y hy])
      · exact absurd (h.1 0) (by simp [hvis0 x hx])
    · rfl
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
  have hpow0 : starPowNat (0 : Matrix (Fin 3) (Fin 3) ℕ) (k + 1) = 0 := by
    ext x y
    rw [starPowNat_succ, starMul_apply]
    simp
  have h2 : (2 : Fin 3) ∈
      (visibleSet (distanceVisibility (pathGraph 3) 1) (fun _ : Fin 1 ↦ 0))ᶜ := by
    rw [mem_compl_visibleSet_iff]; intro _; exact hinvis2
  refine ⟨?_, ?_, ?_⟩
  · rw [hzero, hpow0, starVecMul_apply]
    simp
  · rw [evolveDirtyInf_eq_true_iff]
    exact ⟨h2, 2, h2, allDirty_apply 2, .refl _⟩
  · rw [evolveDirtySpeed_eq_true_iff]
    have hM := isZeroOneMatrix_reflModAdjMatrix (pathGraph 3)
      (distanceVisibility (pathGraph 3) 1) (fun _ : Fin 1 ↦ 0)
    rw [starVecMul_eq_one_iff (isZeroOneVec_boolToNatVec _) (isZeroOneMatrix_starPowNat hM _)]
    refine ⟨2, by simp, ?_⟩
    rw [starPowNat_reflModAdjMatrix_succ_eq_one_iff]
    exact ⟨h2, h2, .nil, by simp⟩

end Papers.arxiv_2105_06150
