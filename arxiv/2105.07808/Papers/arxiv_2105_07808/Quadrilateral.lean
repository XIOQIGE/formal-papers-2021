module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shahbaz Ali, Raúl M. Falcón, Muhammad
   Khalid Mahmood, "Local fractional metric dimension of rotationally symmetric planar graphs
   arisen from planar chorded cycles", arXiv:2105.07808 (v1), https://arxiv.org/abs/2105.07808.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_07808.Preliminaries
public import Papers.arxiv_2105_07808.PeriodicStrip
public import Papers.arxiv_2105_07808.Coalescence
public import Papers.arxiv_2105_07808.ChordedCycles
public import Papers.arxiv_2105_07808.ChordedCyclesDim
public import Papers.arxiv_2105_07808.WheelGraphs
public import PaperLib.Combinatorics.FailedZeroForcing.Products

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Rotationally Symmetric Planar Graphs from Quadrilateral Chorded Cycles

Formalizes the local fractional metric dimension of the rotationally symmetric planar graph
$\mathcal{G}^m(Q_1)$ for all $m \ge 2$ via the explicit isomorphism
$\mathcal{G}^m(Q_1) \simeq W_{2m+1}$, together with the canonical representation `quadTwoGraph`
of $\mathcal{G}^m(Q_2)$, its adjacency API, isomorphism $\mathcal{G}^m(Q_2) \simeq
\mathrm{quadTwoGraph}\ m$, and connectedness (``), from Shahbaz Ali,
Raúl M. Falcón, and Muhammad Khalid Mahmood, *"Local fractional metric dimension of rotationally
symmetric planar graphs arisen from planar chorded cycles"*, `arXiv:2105.07808v1`, in Lean with
standard Lean axioms.

## Main declarations

- **Quadrilateral coalescence $\mathcal{G}^m(Q_1)$**: `rotSymmQuadOneIsoWheel`,
  `localFracMetricDim_rotSymm_quad1`.
- **Canonical representation and connectedness for $\mathcal{G}^m(Q_2)$**: `finSuccPub`,
  `finSuccPub_eq_add_one`, `quadTwoGraph`, `quadTwoGraph_def`, `quadTwoGraph_adj_none_none`,
  `quadTwoGraph_adj_none_some`, `quadTwoGraph_adj_some_none`, `quadTwoGraph_adj_true_true`,
  `quadTwoGraph_adj_false_true`, `quadTwoGraph_adj_true_false`, `quadTwoGraph_adj_false_false`,
  `instDecidableRelQuadTwoGraphAdj`, `rotSymmQuadTwoIsoGraph`, `connected_quadTwoGraph`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2105.07808v1`):
- `` (`main.tex` lines 249--271): exact formula for
  $\mathrm{ldim}_{\mathrm{f}}(\mathcal{G}^m(Q_1))$ (`localFracMetricDim_rotSymm_quad1`),
  isomorphism $\mathcal{G}^m(Q_1) \simeq W_{2m+1}$ (`rotSymmQuadOneIsoWheel`), and canonical
  graph `quadTwoGraph` for $\mathcal{G}^m(Q_2)$ (`rotSymmQuadTwoIsoGraph`,
  `connected_quadTwoGraph`).

## Formalization Notes

None for $\mathcal{G}^m(Q_1)$ or the structural representation of $\mathcal{G}^m(Q_2)$; the
$m = 5$ dimension erratum on $\mathcal{G}^m(Q_2)$ is formalized in `QuadrilateralDim.lean`.
-/

public section

namespace Papers.arxiv_2105_07808

/-! ### 1. Rotationally Symmetric Planar Graphs $\mathcal{G}^m(Q_1)$ and $\mathcal{G}^m(Q_2)$ -/

section QuadrilateralCoalescences

private def finSucc {m : ℕ} (i : Fin m) : Fin m :=
  ⟨(i.val + 1) % m, Nat.mod_lt _ i.pos⟩

private lemma finSucc_eq_add_one {m : ℕ} [NeZero m] (hm : 2 ≤ m) (i : Fin m) :
    finSucc i = i + 1 := by
  ext; simp [finSucc, Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < m)]

private lemma rotSymmGraph_four_adj_iff {G : SimpleGraph (Fin 4)} {m : ℕ} (hm : 2 ≤ m)
    (x y : Option (Fin m × Bool)) :
    (rotSymmGraph G m).Adj
        ((rotSymmVertFourEquiv hm).symm x) ((rotSymmVertFourEquiv hm).symm y) ↔
      x ≠ y ∧ ∃ k : Fin m, ∃ i j : Fin 4, G.Adj i j ∧
        rotSymmVertFourEquiv hm (rotSymmMk (k, i)) = x ∧
        rotSymmVertFourEquiv hm (rotSymmMk (k, j)) = y := by
  let e := rotSymmVertFourEquiv hm
  rw [rotSymmGraph_adj, e.symm.injective.ne_iff]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨⟨k, i⟩, ⟨k', j⟩, hp, hq, hk, hadj⟩; dsimp at hk; subst hk
    exact ⟨k, i, j, hadj, (congrArg e hp).trans (e.apply_symm_apply _),
      (congrArg e hq).trans (e.apply_symm_apply _)⟩
  · rintro ⟨k, i, j, hadj, rfl, rfl⟩
    exact ⟨(k, i), (k, j), (e.symm_apply_apply _).symm, (e.symm_apply_apply _).symm, rfl, hadj⟩

private lemma cycleGraph_adj_val_iff {n : ℕ} [NeZero n] (hn : 2 ≤ n) (u v : Fin n) :
    (SimpleGraph.cycleGraph n).Adj u v ↔
      (v.val + 1) % n = u.val ∨ (u.val + 1) % n = v.val := by
  rw [cycleGraph_adj_iff_eq_sub_or_add hn]
  have h1 : (1 : Fin n).val = 1 := by simp [Nat.mod_eq_of_lt (by omega : 1 < n)]
  simp only [eq_sub_iff_add_eq, Fin.ext_iff, Fin.val_add, h1]; exact or_congr_right eq_comm

private lemma cycleGraph_twoMul_even_odd {m : ℕ} [NeZero m] (hm : 2 ≤ m) (a c : Fin m) :
    (SimpleGraph.cycleGraph (2 * m)).Adj
        ⟨2 * a.val, by omega⟩ ⟨2 * c.val + 1, by omega⟩ ↔ a = c ∨ a = c + 1 := by
  have h2m : 2 ≤ 2 * m := by omega
  let _ : NeZero (2 * m) := ⟨by omega⟩
  rw [cycleGraph_adj_val_iff (n := 2 * m) h2m]
  have ha := a.isLt; have hc := c.isLt
  have h1m : (1 : Fin m).val = 1 := by simp [Nat.mod_eq_of_lt (by omega : 1 < m)]
  have hc1 : (c + 1).val = (c.val + 1) % m := by rw [Fin.val_add, h1m]
  dsimp only
  rw [show (2 * a.val + 1) % (2 * m) = 2 * a.val + 1 from Nat.mod_eq_of_lt (by omega)]
  constructor
  · rintro (h | h)
    · right; ext; rw [hc1]
      rcases eq_or_ne (c.val + 1) m with htop | hlt
      · have hmod : (2 * c.val + 1 + 1) % (2 * m) = 0 := by
          rw [show 2 * c.val + 1 + 1 = 2 * m by omega, Nat.mod_self]
        rw [htop, Nat.mod_self]; rw [hmod] at h; omega
      · have hmod : (2 * c.val + 1 + 1) % (2 * m) = 2 * c.val + 2 := Nat.mod_eq_of_lt (by omega)
        rw [Nat.mod_eq_of_lt (by omega : c.val + 1 < m)]; rw [hmod] at h; omega
    · left; exact Fin.ext (by omega)
  · rintro (rfl | rfl)
    · right; rfl
    · left; rw [hc1]
      rcases eq_or_ne (c.val + 1) m with htop | hlt
      · rw [htop, Nat.mod_self, show 2 * c.val + 1 + 1 = 2 * m by omega, Nat.mod_self]
      · rw [Nat.mod_eq_of_lt (by omega : c.val + 1 < m),
          Nat.mod_eq_of_lt (by omega : 2 * c.val + 1 + 1 < 2 * m)]; omega

private lemma cycleGraph_twoMul_parity_forbidden {m : ℕ} (hm : 2 ≤ m) :
    (∀ a c : Fin m, ¬ (SimpleGraph.cycleGraph (2 * m)).Adj
        ⟨2 * a.val, by omega⟩ ⟨2 * c.val, by omega⟩) ∧
    (∀ a c : Fin m, ¬ (SimpleGraph.cycleGraph (2 * m)).Adj
        ⟨2 * a.val + 1, by omega⟩ ⟨2 * c.val + 1, by omega⟩) := by
  have h2m : 2 ≤ 2 * m := by omega
  let _ : NeZero (2 * m) := ⟨by omega⟩
  have hmod : ∀ x < 2 * m, ((x + 1) % (2 * m)) % 2 ≠ x % 2 := fun x hx ↦ by
    rcases eq_or_ne (x + 1) (2 * m) with htop | hlt
    · rw [htop, Nat.mod_self]; omega
    · rw [Nat.mod_eq_of_lt (by omega : x + 1 < 2 * m)]; omega
  refine ⟨fun a c h ↦ ?_, fun a c h ↦ ?_⟩ <;> have ha := a.isLt <;> have hc := c.isLt <;>
    rcases (cycleGraph_adj_val_iff (n := 2 * m) h2m _ _).mp h with h1 | h1 <;>
      dsimp only at h1
  · exact absurd (congrArg (· % 2) h1) (by have := hmod (2 * c.val) (by omega); omega)
  · exact absurd (congrArg (· % 2) h1) (by have := hmod (2 * a.val) (by omega); omega)
  · exact absurd (congrArg (· % 2) h1) (by have := hmod (2 * c.val + 1) (by omega); omega)
  · exact absurd (congrArg (· % 2) h1) (by have := hmod (2 * a.val + 1) (by omega); omega)

private lemma quadChordedCycle1_adj_iff (i j : Fin 4) :
    quadChordedCycle1.Adj i j ↔
      (i = 0 ∧ (j = 1 ∨ j = 2 ∨ j = 3)) ∨ (i = 1 ∧ (j = 0 ∨ j = 2)) ∨
      (i = 2 ∧ (j = 0 ∨ j = 1 ∨ j = 3)) ∨ (i = 3 ∧ (j = 0 ∨ j = 2)) := by
  rw [← quadChordedCycle_zero]
  have h : ∀ a b : Fin 4, (quadChordedCycle 0).Adj a b ↔
      (a = 0 ∧ (b = 1 ∨ b = 2 ∨ b = 3)) ∨ (a = 1 ∧ (b = 0 ∨ b = 2)) ∨
      (a = 2 ∧ (b = 0 ∨ b = 1 ∨ b = 3)) ∨ (a = 3 ∧ (b = 0 ∨ b = 2)) := by decide
  exact h i j

private def quadOneEquiv (m : ℕ) : Option (Fin m × Bool) ≃ Option (Fin (2 * m)) where
  toFun
    | none => none
    | some (k, true) => some ⟨2 * k.val, by omega⟩
    | some (k, false) => some ⟨2 * k.val + 1, by omega⟩
  invFun
    | none => none
    | some j => some (⟨j.val / 2, by omega⟩, decide (j.val % 2 = 0))
  left_inv x := by
    rcases x with _ | ⟨k, _ | _⟩
    · rfl
    · simp only [Option.some.injEq, Prod.mk.injEq, Fin.ext_iff]
      exact ⟨(Nat.mul_add_div (by omega) k.val 1).trans (by simp), by simp⟩
    · simp
  right_inv x := by
    rcases x with _ | j
    · rfl
    · dsimp; rcases Nat.mod_two_eq_zero_or_one j.val with h0 | h1 <;>
        [simp [h0, Fin.ext_iff]; simp [h1, Fin.ext_iff]] <;> omega

@[simp] private lemma quadOneEquiv_none (m : ℕ) : quadOneEquiv m none = none := rfl
@[simp] private lemma quadOneEquiv_true (m : ℕ) (k : Fin m) :
    quadOneEquiv m (some (k, true)) = some ⟨2 * k.val, by omega⟩ := rfl
@[simp] private lemma quadOneEquiv_false (m : ℕ) (k : Fin m) :
    quadOneEquiv m (some (k, false)) = some ⟨2 * k.val + 1, by omega⟩ := rfl

private lemma rotSymmVertFour_match {m : ℕ} [NeZero m] (hm : 2 ≤ m) (k : Fin m) (i : Fin 4) :
    rotSymmVertFourEquiv hm (rotSymmMk (k, i)) = match i with
      | 0 => some (k, false) | 1 => some (k + 1, true)
      | 2 => none | 3 => some (k, true) := by
  rcases i with ⟨i, hi⟩; interval_cases i
  · exact rotSymmVertFourEquiv_mk_zero hm k
  · exact (rotSymmVertFourEquiv_mk_one hm k).trans (congrArg (fun z ↦ some (z, true))
      (finSucc_eq_add_one hm k))
  · exact rotSymmVertFourEquiv_mk_two hm k
  · exact rotSymmVertFourEquiv_mk_three hm k

private lemma quadOne_false_true_exists {m : ℕ} [NeZero m] (hm : 2 ≤ m) (a c : Fin m) :
    (∃ k : Fin m, ∃ i j : Fin 4, quadChordedCycle1.Adj i j ∧
      rotSymmVertFourEquiv hm (rotSymmMk (k, i)) = some (a, false) ∧
      rotSymmVertFourEquiv hm (rotSymmMk (k, j)) = some (c, true)) ↔ c = a ∨ c = a + 1 := by
  constructor
  · rintro ⟨k, i, j, _, hi, hj⟩
    fin_cases i <;> fin_cases j <;> simp only [rotSymmVertFour_match hm] at hi hj <;>
      cases hi <;> cases hj <;> first | exact Or.inl rfl | exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨c, 0, 3, (quadChordedCycle1_adj_iff 0 3).mpr (by decide),
        rotSymmVertFourEquiv_mk_zero hm c, rotSymmVertFourEquiv_mk_three hm c⟩
    · exact ⟨a, 0, 1, (quadChordedCycle1_adj_iff 0 1).mpr (by decide),
        rotSymmVertFourEquiv_mk_zero hm a, rotSymmVertFour_match hm a 1⟩

private lemma quadChordedCycle1_forbidden {m : ℕ} [NeZero m] (hm : 2 ≤ m)
    {x y : Option (Fin m × Bool)}
    (h : ∃ k : Fin m, ∃ i j : Fin 4, quadChordedCycle1.Adj i j ∧
      rotSymmVertFourEquiv hm (rotSymmMk (k, i)) = x ∧
      rotSymmVertFourEquiv hm (rotSymmMk (k, j)) = y) :
    match x, y with
    | some (_, false), some (_, false) => False
    | some (_, true), some (_, true) => False
    | _, _ => True := by
  rcases h with ⟨k, i, j, hadj, hi, hj⟩
  fin_cases i <;> fin_cases j <;> simp only [rotSymmVertFour_match hm] at hi hj <;>
    subst hi <;> subst hj <;> first
    | exact absurd hadj (by rw [quadChordedCycle1_adj_iff]; decide) | exact trivial

/-- Explicit graph isomorphism $\mathcal{G}^m(Q_1) \simeq W_{2m+1}$ for all `m ≥ 2`. -/
def rotSymmQuadOneIsoWheel {m : ℕ} (hm : 2 ≤ m) :
    rotSymmGraph quadChordedCycle1 m ≃g SimpleGraph.wheelGraph (2 * m) :=
  let _ : NeZero m := ⟨by omega⟩
  let e4 := rotSymmVertFourEquiv hm
  let f := quadOneEquiv m
  have hrel : ∀ x y : Option (Fin m × Bool),
      (rotSymmGraph quadChordedCycle1 m).Adj (e4.symm x) (e4.symm y) ↔
        (SimpleGraph.wheelGraph (2 * m)).Adj (f x) (f y) := by
    intro x y; rw [rotSymmGraph_four_adj_iff hm]
    have hpar := cycleGraph_twoMul_parity_forbidden hm
    rcases x with _ | ⟨a, _ | _⟩ <;> rcases y with _ | ⟨c, _ | _⟩
    · simp [f]
    · simp only [ne_eq, reduceCtorEq, not_false_eq_true, true_and, f, quadOneEquiv_none,
        quadOneEquiv_false, SimpleGraph.wheelGraph_adj_none_some, iff_true]
      exact ⟨c, 2, 0, (quadChordedCycle1_adj_iff 2 0).mpr (by decide),
        rotSymmVertFourEquiv_mk_two hm c, rotSymmVertFourEquiv_mk_zero hm c⟩
    · simp only [ne_eq, reduceCtorEq, not_false_eq_true, true_and, f, quadOneEquiv_none,
        quadOneEquiv_true, SimpleGraph.wheelGraph_adj_none_some, iff_true]
      exact ⟨c, 2, 3, (quadChordedCycle1_adj_iff 2 3).mpr (by decide),
        rotSymmVertFourEquiv_mk_two hm c, rotSymmVertFourEquiv_mk_three hm c⟩
    · simp only [ne_eq, reduceCtorEq, not_false_eq_true, true_and, f, quadOneEquiv_false,
        quadOneEquiv_none, SimpleGraph.wheelGraph_adj_some_none, iff_true]
      exact ⟨a, 0, 2, (quadChordedCycle1_adj_iff 0 2).mpr (by decide),
        rotSymmVertFourEquiv_mk_zero hm a, rotSymmVertFourEquiv_mk_two hm a⟩
    · simp only [f, quadOneEquiv_false, SimpleGraph.wheelGraph_adj_some_some]
      exact ⟨fun ⟨_, h⟩ ↦ (quadChordedCycle1_forbidden hm h).elim, fun h ↦ (hpar.2 a c h).elim⟩
    · simp only [ne_eq, Option.some.injEq, Prod.mk.injEq, Bool.false_eq_true, and_false,
        not_false_eq_true, true_and, f, quadOneEquiv_false, quadOneEquiv_true,
        SimpleGraph.wheelGraph_adj_some_some]
      rw [SimpleGraph.adj_comm, cycleGraph_twoMul_even_odd hm c a]
      exact quadOne_false_true_exists hm a c
    · simp only [ne_eq, reduceCtorEq, not_false_eq_true, true_and, f, quadOneEquiv_true,
        quadOneEquiv_none, SimpleGraph.wheelGraph_adj_some_none, iff_true]
      exact ⟨a, 3, 2, (quadChordedCycle1_adj_iff 3 2).mpr (by decide),
        rotSymmVertFourEquiv_mk_three hm a, rotSymmVertFourEquiv_mk_two hm a⟩
    · simp only [ne_eq, Option.some.injEq, Prod.mk.injEq, Bool.true_eq_false, and_false,
        not_false_eq_true, true_and, f, quadOneEquiv_true, quadOneEquiv_false,
        SimpleGraph.wheelGraph_adj_some_some, cycleGraph_twoMul_even_odd hm a c,
        ← quadOne_false_true_exists hm c a]
      exact ⟨fun ⟨k, i, j, hadj, hi, hj⟩ ↦ ⟨k, j, i, hadj.symm, hj, hi⟩,
        fun ⟨k, i, j, hadj, hi, hj⟩ ↦ ⟨k, j, i, hadj.symm, hj, hi⟩⟩
    · simp only [f, quadOneEquiv_true, SimpleGraph.wheelGraph_adj_some_some]
      exact ⟨fun ⟨_, h⟩ ↦ (quadChordedCycle1_forbidden hm h).elim, fun h ↦ (hpar.1 a c h).elim⟩
  { toEquiv := e4.trans f
    map_rel_iff' := fun {u v} ↦ by
      have h := hrel (e4 u) (e4 v)
      simpa only [Equiv.trans_apply, e4.symm_apply_apply] using h.symm }

/-- Exact local fractional metric dimension of $\mathcal{G}^m(Q_1)$ for all `m ≥ 2`. -/
theorem localFracMetricDim_rotSymm_quad1 {m : ℕ} (hm : 2 ≤ m) :
    (rotSymmGraph quadChordedCycle1 m).localFracMetricDim =
      if m = 2 then 3 / 2 else (m : ℝ) / 2 := by
  rw [SimpleGraph.Iso.localFracMetricDim_eq (rotSymmQuadOneIsoWheel hm),
    localFracMetricDim_wheelGraph_succ (k := 2 * m) (by omega)]
  by_cases hm2 : m = 2
  · subst hm2; simp
  · simp only [hm2, ↓reduceIte, show 2 * m ≠ 3 by omega,
      show ¬ (2 * m = 4 ∨ 2 * m = 5) by omega]
    push_cast; ring

/-- Cyclic successor on `Fin m` without requiring `NeZero m`. -/
@[expose] def finSuccPub {m : ℕ} (i : Fin m) : Fin m :=
  ⟨(i.val + 1) % m, Nat.mod_lt _ i.pos⟩

/-- When `2 ≤ m`, `finSuccPub i` agrees with `i + 1` in `Fin m`. -/
lemma finSuccPub_eq_add_one {m : ℕ} [NeZero m] (hm : 2 ≤ m) (i : Fin m) :
    finSuccPub i = i + 1 := by
  ext; simp [finSuccPub, Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < m)]

/-- Canonical graph of $\mathcal{G}^m(Q_2)$ on `Option (Fin m × Bool)` for `m ≥ 2`. -/
@[expose] def quadTwoGraph (m : ℕ) : SimpleGraph (Option (Fin m × Bool)) where
  Adj
    | none, none => False
    | none, some (_, b) => b = true
    | some (_, b), none => b = true
    | some (i, true), some (j, true) => (SimpleGraph.cycleGraph m).Adj i j
    | some (i, false), some (j, true) => j = i ∨ j = finSuccPub i
    | some (i, true), some (j, false) => i = j ∨ i = finSuccPub j
    | some (_, false), some (_, false) => False
  symm := ⟨fun x y h ↦ by
    rcases x with _ | ⟨i, _ | _⟩ <;> rcases y with _ | ⟨j, _ | _⟩ <;>
      simp_all [SimpleGraph.adj_comm]⟩
  loopless := ⟨fun x h ↦ by
    rcases x with _ | ⟨i, _ | _⟩ <;> simp_all [SimpleGraph.irrefl]⟩

/-- Definitional unfolding of adjacency in `quadTwoGraph m`. -/
lemma quadTwoGraph_def (m : ℕ) :
    (quadTwoGraph m).Adj = fun x y ↦ match x, y with
      | none, none => False | none, some (_, b) => b = true | some (_, b), none => b = true
      | some (i, true), some (j, true) => (SimpleGraph.cycleGraph m).Adj i j
      | some (i, false), some (j, true) => j = i ∨ j = finSuccPub i
      | some (i, true), some (j, false) => i = j ∨ i = finSuccPub j
      | some (_, false), some (_, false) => False := by rfl

/-- The center `none` is not adjacent to itself in `quadTwoGraph m`. -/
lemma quadTwoGraph_adj_none_none (m : ℕ) : ¬ (quadTwoGraph m).Adj none none := id

/-- Adjacency between `none` and `some (j, b)` in `quadTwoGraph m`. -/
@[simp, grind =] lemma quadTwoGraph_adj_none_some (m : ℕ) (j : Fin m) (b : Bool) :
    (quadTwoGraph m).Adj none (some (j, b)) ↔ b = true := Iff.rfl

/-- Adjacency between `some (i, b)` and `none` in `quadTwoGraph m`. -/
@[simp, grind =] lemma quadTwoGraph_adj_some_none (m : ℕ) (i : Fin m) (b : Bool) :
    (quadTwoGraph m).Adj (some (i, b)) none ↔ b = true := Iff.rfl

/-- Adjacency between `some (i, true)` and `some (j, true)` in `quadTwoGraph m`. -/
@[simp, grind =] lemma quadTwoGraph_adj_true_true (m : ℕ) (i j : Fin m) :
    (quadTwoGraph m).Adj (some (i, true)) (some (j, true)) ↔
      (SimpleGraph.cycleGraph m).Adj i j := Iff.rfl

/-- Adjacency between `some (i, false)` and `some (j, true)` in `quadTwoGraph m`. -/
@[simp, grind =] lemma quadTwoGraph_adj_false_true (m : ℕ) (i j : Fin m) :
    (quadTwoGraph m).Adj (some (i, false)) (some (j, true)) ↔
      j = i ∨ j = finSuccPub i := Iff.rfl

/-- Adjacency between `some (i, true)` and `some (j, false)` in `quadTwoGraph m`. -/
@[simp, grind =] lemma quadTwoGraph_adj_true_false (m : ℕ) (i j : Fin m) :
    (quadTwoGraph m).Adj (some (i, true)) (some (j, false)) ↔
      i = j ∨ i = finSuccPub j := Iff.rfl

/-- No two outer vertices `some (i, false)` and `some (j, false)` are adjacent in
`quadTwoGraph m`. -/
@[simp] lemma quadTwoGraph_adj_false_false (m : ℕ) (i j : Fin m) :
    ¬ (quadTwoGraph m).Adj (some (i, false)) (some (j, false)) := id

/-- Constructive decidability of adjacency in `quadTwoGraph m`. -/
instance instDecidableRelQuadTwoGraphAdj (m : ℕ) : DecidableRel (quadTwoGraph m).Adj
  | none, none => isFalse id
  | none, some (_, b) => inferInstanceAs (Decidable (b = true))
  | some (_, b), none => inferInstanceAs (Decidable (b = true))
  | some (i, true), some (j, true) =>
      inferInstanceAs (Decidable ((SimpleGraph.cycleGraph m).Adj i j))
  | some (i, false), some (j, true) =>
      inferInstanceAs (Decidable (j = i ∨ j = finSuccPub i))
  | some (i, true), some (j, false) =>
      inferInstanceAs (Decidable (i = j ∨ i = finSuccPub j))
  | some (_, false), some (_, false) => isFalse id

private lemma quadChordedCycle2_adj_iff (i j : Fin 4) :
    quadChordedCycle2.Adj i j ↔
      (i = 0 ∧ (j = 1 ∨ j = 3)) ∨ (i = 1 ∧ (j = 0 ∨ j = 2 ∨ j = 3)) ∨
      (i = 2 ∧ (j = 1 ∨ j = 3)) ∨ (i = 3 ∧ (j = 0 ∨ j = 1 ∨ j = 2)) := by
  rw [← quadChordedCycle_one]
  have h : ∀ a b : Fin 4, (quadChordedCycle 1).Adj a b ↔
      (a = 0 ∧ (b = 1 ∨ b = 3)) ∨ (a = 1 ∧ (b = 0 ∨ b = 2 ∨ b = 3)) ∨
      (a = 2 ∧ (b = 1 ∨ b = 3)) ∨ (a = 3 ∧ (b = 0 ∨ b = 1 ∨ b = 2)) := by decide
  exact h i j

private lemma quadTwo_false_true_exists {m : ℕ} [NeZero m] (hm : 2 ≤ m) (a c : Fin m) :
    (∃ k : Fin m, ∃ i j : Fin 4, quadChordedCycle2.Adj i j ∧
      rotSymmVertFourEquiv hm (rotSymmMk (k, i)) = some (a, false) ∧
      rotSymmVertFourEquiv hm (rotSymmMk (k, j)) = some (c, true)) ↔ c = a ∨ c = a + 1 := by
  constructor
  · rintro ⟨k, i, j, _, hi, hj⟩
    fin_cases i <;> fin_cases j <;> simp only [rotSymmVertFour_match hm] at hi hj <;>
      cases hi <;> cases hj <;> first | exact Or.inl rfl | exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨c, 0, 3, (quadChordedCycle2_adj_iff 0 3).mpr (by decide),
        rotSymmVertFourEquiv_mk_zero hm c, rotSymmVertFourEquiv_mk_three hm c⟩
    · exact ⟨a, 0, 1, (quadChordedCycle2_adj_iff 0 1).mpr (by decide),
        rotSymmVertFourEquiv_mk_zero hm a, rotSymmVertFour_match hm a 1⟩

/-- Explicit graph isomorphism $\mathcal{G}^m(Q_2) \simeq \mathrm{quadTwoGraph}\ m$ for `m ≥ 2`. -/
def rotSymmQuadTwoIsoGraph {m : ℕ} (hm : 2 ≤ m) :
    rotSymmGraph quadChordedCycle2 m ≃g quadTwoGraph m :=
  let _ : NeZero m := ⟨by omega⟩
  let e4 := rotSymmVertFourEquiv hm
  have hrel : ∀ x y : Option (Fin m × Bool),
      (rotSymmGraph quadChordedCycle2 m).Adj (e4.symm x) (e4.symm y) ↔
        (quadTwoGraph m).Adj x y := by
    intro x y; rw [rotSymmGraph_four_adj_iff hm]
    rcases x with _ | ⟨a, _ | _⟩ <;> rcases y with _ | ⟨c, _ | _⟩
    · simp only [ne_eq, not_true_eq_false, false_and, quadTwoGraph_adj_none_none]
    · simp only [ne_eq, reduceCtorEq, not_false_eq_true, true_and,
        quadTwoGraph_adj_none_some, Bool.false_eq_true, iff_false, not_exists]
      rintro k i j ⟨hadj, hi, hj⟩
      fin_cases i <;> fin_cases j <;> simp only [rotSymmVertFour_match hm] at hi hj <;>
        cases hi <;> cases hj; exact absurd hadj (by rw [quadChordedCycle2_adj_iff]; decide)
    · simp only [ne_eq, reduceCtorEq, not_false_eq_true, true_and,
        quadTwoGraph_adj_none_some, iff_true]
      exact ⟨c, 2, 3, (quadChordedCycle2_adj_iff 2 3).mpr (by decide),
        rotSymmVertFourEquiv_mk_two hm c, rotSymmVertFourEquiv_mk_three hm c⟩
    · simp only [ne_eq, reduceCtorEq, not_false_eq_true, true_and,
        quadTwoGraph_adj_some_none, Bool.false_eq_true, iff_false, not_exists]
      rintro k i j ⟨hadj, hi, hj⟩
      fin_cases i <;> fin_cases j <;> simp only [rotSymmVertFour_match hm] at hi hj <;>
        cases hi <;> cases hj; exact absurd hadj (by rw [quadChordedCycle2_adj_iff]; decide)
    · simp only [quadTwoGraph_adj_false_false, iff_false, not_and, not_exists]
      rintro _ k i j hadj hi hj
      fin_cases i <;> fin_cases j <;> simp only [rotSymmVertFour_match hm] at hi hj <;>
        cases hi <;> cases hj; exact absurd hadj (by rw [quadChordedCycle2_adj_iff]; decide)
    · simp only [ne_eq, Option.some.injEq, Prod.mk.injEq, Bool.false_eq_true, and_false,
        not_false_eq_true, true_and, quadTwoGraph_adj_false_true, finSuccPub_eq_add_one hm]
      exact quadTwo_false_true_exists hm a c
    · simp only [ne_eq, reduceCtorEq, not_false_eq_true, true_and,
        quadTwoGraph_adj_some_none, iff_true]
      exact ⟨a, 3, 2, (quadChordedCycle2_adj_iff 3 2).mpr (by decide),
        rotSymmVertFourEquiv_mk_three hm a, rotSymmVertFourEquiv_mk_two hm a⟩
    · simp only [ne_eq, Option.some.injEq, Prod.mk.injEq, Bool.true_eq_false, and_false,
        not_false_eq_true, true_and, quadTwoGraph_adj_true_false, finSuccPub_eq_add_one hm,
        ← quadTwo_false_true_exists hm c a]
      exact ⟨fun ⟨k, i, j, hadj, hi, hj⟩ ↦ ⟨k, j, i, hadj.symm, hj, hi⟩,
        fun ⟨k, i, j, hadj, hi, hj⟩ ↦ ⟨k, j, i, hadj.symm, hj, hi⟩⟩
    · simp only [ne_eq, Option.some.injEq, Prod.mk.injEq, and_true,
        quadTwoGraph_adj_true_true, cycleGraph_adj_iff_eq_sub_or_add hm]
      open Fin.CommRing in
      constructor
      · rintro ⟨hne, k, i, j, _, hi, hj⟩
        fin_cases i <;> fin_cases j <;> simp only [rotSymmVertFour_match hm] at hi hj <;>
          cases hi <;> cases hj <;> first
          | exact absurd rfl hne | exact Or.inl (add_sub_cancel_right c 1).symm | exact Or.inr rfl
      · rintro (rfl | rfl)
        · have hne : a ≠ a - 1 := fun h ↦ by
            have h1 : (Fin.ofNat m 1 : Fin m) = 0 := by
              change (1 : Fin m) = 0
              have := congrArg (· - (a - 1)) h; ring_nf at this; exact this
            exact fin_natCast_ne_zero (by omega) (by omega) h1
          exact ⟨hne, a - 1, 1, 3, (quadChordedCycle2_adj_iff 1 3).mpr (by decide),
            (rotSymmVertFour_match hm (a - 1) 1).trans (by rw [sub_add_cancel]),
            rotSymmVertFourEquiv_mk_three hm (a - 1)⟩
        · have hne : a ≠ a + 1 := fun h ↦ by
            have h1 : (Fin.ofNat m 1 : Fin m) = 0 := by
              change (1 : Fin m) = 0
              have := congrArg (· - a) h; ring_nf at this; exact this.symm
            exact fin_natCast_ne_zero (by omega) (by omega) h1
          exact ⟨hne, a, 3, 1, (quadChordedCycle2_adj_iff 3 1).mpr (by decide),
            rotSymmVertFourEquiv_mk_three hm a, rotSymmVertFour_match hm a 1⟩
  { toEquiv := e4
    map_rel_iff' := fun {u v} ↦ by
      have h := hrel (e4 u) (e4 v)
      simpa only [Equiv.trans_apply, e4.symm_apply_apply] using h.symm }

/-- Connectedness of `quadTwoGraph m` for every `m : ℕ`. -/
theorem connected_quadTwoGraph (m : ℕ) : (quadTwoGraph m).Connected :=
  connected_of_bellman (none : Option (Fin m × Bool))
    (f := fun x ↦ match x with | none => 0 | some (_, true) => 1 | some (_, false) => 2)
    fun w hw ↦ by
      rcases w with _ | ⟨j, _ | _⟩
      · exact (hw rfl).elim
      · exact ⟨some (j, true), (quadTwoGraph_adj_false_true m j j).mpr (Or.inl rfl), rfl⟩
      · exact ⟨none, (quadTwoGraph_adj_none_some m j true).mpr rfl, rfl⟩

end QuadrilateralCoalescences

end Papers.arxiv_2105_07808
