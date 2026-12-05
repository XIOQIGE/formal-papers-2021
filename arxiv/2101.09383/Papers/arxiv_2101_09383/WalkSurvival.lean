module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
James T. Campbell, Alexandra Deane, and Anthony Quas, "The Lightning Model", arXiv:2101.09383,
https://arxiv.org/abs/2101.09383. Original paper copyright (c) 2021 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2101_09383.Defs
public import Papers.arxiv_2101_09383.PWLCertificate

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Self-Avoiding Walk Survival Integrals for Subcritical Extinction (`arXiv:2101.09383`)

Formalization of nearest-neighbor lattice walks, rotational symmetries, non-shortcutting
walk constraints, finite-dimensional survival volumes, and recursive survival integrals
supporting Theorem 3.1 (``) of James T. Campbell, Alexandra Deane,
and Anthony Quas, *The Lightning Model*
(`Lightning_Model_revise_jtp.tex`, `arXiv:2101.09383`).

## Main declarations

- **Lattice steps, rotations, and self-avoiding walks**: `stepVec`, `oppDir`, `rotDir`,
  `rotVec`, `walkVertices`, `noBacktrackFrom`, `IsValidSAW`, `validSAWs`, `mem_validSAWs_iff`.
- **Non-shortcutting walks and survival integrals**: `IsNonShortcuttingFrom`,
  `ApproxNonShortcuttingFrom`, `sawSurvivalIntegral`, `Z`,
  `vertexMeasure_approxNonShortcutting_rot_le`, `intervalIntegrable_Z`, `Z_base_bounds`.

## Source correspondence

- `Lightning_Model_revise_jtp.tex` (``):
  iterated integral representation (Equation `\eqref{eq:pval}` and Definition 3.2) and
  U-turn recursive majorization for self-avoiding walk survival probabilities.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace Papers.arxiv_2101_09383

/-! ### 1. Nearest-Neighbor Lattice Steps, Rotations, and Self-Avoiding Walks -/

/-- Cardinal unit step vectors on $\mathbb{Z}^2$ indexed by `Fin 4`. -/
def stepVec : Fin 4 → Vertex
  | 0 => ![1, 0]
  | 1 => ![-1, 0]
  | 2 => ![0, 1]
  | 3 => ![0, -1]

/-- Opposite cardinal direction on `Fin 4`. -/
def oppDir : Fin 4 → Fin 4
  | 0 => 1
  | 1 => 0
  | 2 => 3
  | 3 => 2

/-- Quarter-turn counterclockwise rotation on cardinal directions `Fin 4`. -/
def rotDir : Fin 4 → Fin 4
  | 0 => 2
  | 2 => 1
  | 1 => 3
  | 3 => 0

/-- Quarter-turn counterclockwise rotation $(x, y) \mapsto (-y, x)$ on $\mathbb{Z}^2$. -/
def rotVec (v : Vertex) : Vertex := ![-v 1, v 0]

theorem oppDir_oppDir (d : Fin 4) : oppDir (oppDir d) = d := by
  fin_cases d <;> rfl

theorem oppDir_ne (d : Fin 4) : oppDir d ≠ d := by
  fin_cases d <;> decide

theorem stepVec_oppDir (d : Fin 4) : stepVec (oppDir d) = -stepVec d := by
  fin_cases d <;> ext i <;> fin_cases i <;> rfl

private lemma rotDir_oppDir (d : Fin 4) : rotDir (oppDir d) = oppDir (rotDir d) := by
  fin_cases d <;> rfl

theorem rotDir_iterate_oppDir (k : ℕ) (d : Fin 4) :
    rotDir^[k] (oppDir d) = oppDir (rotDir^[k] d) := by
  induction k generalizing d with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, rotDir_oppDir, ih]

theorem rotDir_iterate_four (d : Fin 4) : rotDir^[4] d = d := by
  fin_cases d <;> rfl

private lemma rotDir_bijective : Function.Bijective rotDir := by
  refine ⟨fun a b h ↦ ?_, fun b ↦ ?_⟩
  · fin_cases a <;> fin_cases b <;> first | rfl | cases h
  · fin_cases b
    · exact ⟨3, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩

theorem rotDir_iterate_bijective (k : ℕ) : Function.Bijective (rotDir^[k]) :=
  rotDir_bijective.iterate k

theorem exists_rotDir_iterate_eq (d : Fin 4) : ∃ k : Fin 4, rotDir^[k.1] d = 0 := by
  fin_cases d
  · exact ⟨0, rfl⟩
  · exact ⟨2, rfl⟩
  · exact ⟨3, rfl⟩
  · exact ⟨1, rfl⟩

private lemma rotVec_stepVec (d : Fin 4) : rotVec (stepVec d) = stepVec (rotDir d) := by
  fin_cases d <;> ext i <;> fin_cases i <;> rfl

private lemma rotVec_add (u v : Vertex) : rotVec (u + v) = rotVec u + rotVec v := by
  ext i; fin_cases i <;> simp [rotVec, neg_add_rev, add_comm]

private lemma rotVec_zero : rotVec 0 = 0 := by
  ext i; fin_cases i <;> rfl

theorem rotVec_iterate_four (v : Vertex) : rotVec^[4] v = v := by
  ext i; fin_cases i <;> simp [rotVec]

private lemma rotVec_bijective : Function.Bijective rotVec := by
  refine ⟨fun u v h ↦ ?_, fun v ↦ ?_⟩
  · ext i; fin_cases i
    · exact congrFun h 1
    · have h0 := congrFun h 0
      simp only [rotVec, Matrix.cons_val_zero, neg_inj] at h0
      exact h0
  · refine ⟨![v 1, -v 0], ?_⟩
    ext i; fin_cases i <;> simp [rotVec]

private lemma rotVec_iterate_bijective (k : ℕ) : Function.Bijective (rotVec^[k]) :=
  rotVec_bijective.iterate k

theorem rotVec_iterate_zero (k : ℕ) : rotVec^[k] 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, rotVec_zero]

private lemma rotVec_iterate_add (k : ℕ) (u v : Vertex) :
    rotVec^[k] (u + v) = rotVec^[k] u + rotVec^[k] v := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, rotVec_add,
      ← Function.iterate_succ_apply' rotVec k, ← Function.iterate_succ_apply' rotVec k]

private lemma rotVec_iterate_stepVec (k : ℕ) (d : Fin 4) :
    rotVec^[k] (stepVec d) = stepVec (rotDir^[k] d) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, rotVec_stepVec,
      ← Function.iterate_succ_apply' rotDir k]

theorem adj_add_stepVec (a : Vertex) (d : Fin 4) : baseGraph.Adj a (a + stepVec d) := by
  rw [baseGraph_adj, Fin.sum_univ_two]
  fin_cases d <;> simp [stepVec]

theorem baseGraph_adj_iff_exists_dir (a b : Vertex) :
    baseGraph.Adj a b ↔ ∃ d : Fin 4, b = a + stepVec d := by
  constructor
  · intro h
    rw [baseGraph_adj, Fin.sum_univ_two] at h
    rcases abs_cases (a 0 - b 0) with ⟨_, _⟩ | ⟨_, _⟩ <;>
      rcases abs_cases (a 1 - b 1) with ⟨_, _⟩ | ⟨_, _⟩
    · rcases (by omega : (a 0 - b 0 = 1 ∧ a 1 - b 1 = 0) ∨ (a 0 - b 0 = 0 ∧ a 1 - b 1 = 1)) with
        ⟨_, _⟩ | ⟨_, _⟩
      · exact ⟨1, by ext i; fin_cases i <;> simp [stepVec] <;> omega⟩
      · exact ⟨3, by ext i; fin_cases i <;> simp [stepVec] <;> omega⟩
    · rcases (by omega : (a 0 - b 0 = 1 ∧ a 1 - b 1 = 0) ∨ (a 0 - b 0 = 0 ∧ -(a 1 - b 1) = 1)) with
        ⟨_, _⟩ | ⟨_, _⟩
      · exact ⟨1, by ext i; fin_cases i <;> simp [stepVec] <;> omega⟩
      · exact ⟨2, by ext i; fin_cases i <;> simp [stepVec] <;> omega⟩
    · rcases (by omega : (-(a 0 - b 0) = 1 ∧ a 1 - b 1 = 0) ∨ (a 0 - b 0 = 0 ∧ a 1 - b 1 = 1)) with
        ⟨_, _⟩ | ⟨_, _⟩
      · exact ⟨0, by ext i; fin_cases i <;> simp [stepVec] <;> omega⟩
      · exact ⟨3, by ext i; fin_cases i <;> simp [stepVec] <;> omega⟩
    · rcases (by omega : (-(a 0 - b 0) = 1 ∧ a 1 - b 1 = 0) ∨ (a 0 - b 0 = 0 ∧ -(a 1 - b 1) = 1))
        with ⟨_, _⟩ | ⟨_, _⟩
      · exact ⟨0, by ext i; fin_cases i <;> simp [stepVec] <;> omega⟩
      · exact ⟨2, by ext i; fin_cases i <;> simp [stepVec] <;> omega⟩
  · rintro ⟨d, rfl⟩
    exact adj_add_stepVec a d

private lemma l1Norm_add_stepVec_le (v : Vertex) (d : Fin 4) :
    ∑ i : Fin 2, |(v + stepVec d) i| ≤ (∑ i : Fin 2, |v i|) + 1 := by
  rw [Fin.sum_univ_two, Fin.sum_univ_two]
  fin_cases d <;>
    simp only [stepVec, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, add_zero] <;>
    rcases abs_cases (v 0) with _ | _ <;> rcases abs_cases (v 1) with _ | _ <;>
    rcases abs_cases (v 0 + 1) with _ | _ <;> rcases abs_cases (v 0 + -1) with _ | _ <;>
    rcases abs_cases (v 1 + 1) with _ | _ <;> rcases abs_cases (v 1 + -1) with _ | _ <;> omega

private lemma append_singleton_inj {α : Type*} {xs ys : List α} {a b : α}
    (h : xs ++ [a] = ys ++ [b]) : xs = ys ∧ a = b := by
  have hlen : xs.length = ys.length := by
    have h' := congrArg List.length h
    simp only [List.length_append, List.length_singleton, Nat.add_right_cancel_iff] at h'
    exact h'
  obtain ⟨rfl, h2⟩ := List.append_inj h hlen
  exact ⟨rfl, (List.cons.inj h2).1⟩

/-- Vertex sequence visited by a walk starting at $v$ with step directions `ds`. -/
def walkVertices : Vertex → List (Fin 4) → List Vertex
  | v, [] => [v]
  | v, d :: ds => v :: walkVertices (v + stepVec d) ds

/-- A walk with no steps visits only its starting vertex. -/
@[simp]
theorem walkVertices_nil (v : Vertex) : walkVertices v [] = [v] := rfl

/-- Prepending a step prepends the starting vertex and shifts the remaining walk. -/
@[simp]
theorem walkVertices_cons (v : Vertex) (d : Fin 4) (ds : List (Fin 4)) :
    walkVertices v (d :: ds) = v :: walkVertices (v + stepVec d) ds := rfl

@[simp]
theorem walkVertices_length (v : Vertex) (ds : List (Fin 4)) :
    (walkVertices v ds).length = ds.length + 1 := by
  induction ds generalizing v with
  | nil => rfl
  | cons d ds ih => simp [walkVertices, ih]

/-- Shifting the starting vertex translates all visited vertices. -/
theorem walkVertices_add (v u : Vertex) (ds : List (Fin 4)) :
    walkVertices (v + u) ds = (walkVertices v ds).map (· + u) := by
  induction ds generalizing v with
  | nil => simp [walkVertices]
  | cons d ds ih =>
    simp only [walkVertices, List.map_cons]
    congr 1
    rw [show v + u + stepVec d = v + stepVec d + u by abel]
    exact ih (v + stepVec d)

private lemma walkVertices_map_rotDir (k : ℕ) (v : Vertex) (ds : List (Fin 4)) :
    walkVertices (rotVec^[k] v) (ds.map (rotDir^[k])) =
      (walkVertices v ds).map (rotVec^[k]) := by
  induction ds generalizing v with
  | nil => simp [walkVertices]
  | cons d ds ih =>
    simp only [List.map_cons, walkVertices]
    congr 1
    rw [← rotVec_iterate_stepVec, ← rotVec_iterate_add]
    exact ih (v + stepVec d)

private lemma walkVertices_getElem_zero (v : Vertex) (ds : List (Fin 4)) :
    (walkVertices v ds)[0]'(by simp) = v := by
  cases ds <;> rfl

theorem walkVertices_getElem_step (v : Vertex) :
    ∀ (ds : List (Fin 4)) (r : ℕ) (hr : r < ds.length),
      (walkVertices v ds)[r + 1]'(by simp; omega) =
        (walkVertices v ds)[r]'(by simp; omega) + stepVec (ds[r]'hr)
  | [], _, hr => by simp at hr
  | d :: _, 0, _ => by simp [walkVertices, walkVertices_getElem_zero]
  | d :: ds, r + 1, hr => walkVertices_getElem_step (v + stepVec d) ds r (by simp at hr; omega)

/-- Splitting a step list splits the visited vertex sequence at an intermediate vertex. -/
theorem walkVertices_append (v : Vertex) (pre suf : List (Fin 4)) :
    ∃ u : Vertex,
      walkVertices v (pre ++ suf) = (walkVertices v pre).dropLast ++ walkVertices u suf := by
  induction pre generalizing v with
  | nil => exact ⟨v, rfl⟩
  | cons d pre ih =>
    obtain ⟨u, hu⟩ := ih (v + stepVec d)
    have hne : walkVertices (v + stepVec d) pre ≠ [] := by
      intro h; cases pre <;> simp [walkVertices] at h
    exact ⟨u, by
      simp only [List.cons_append, walkVertices, List.dropLast_cons_of_ne_nil hne, hu]⟩

theorem walkVertices_getLast_l1Norm_le :
    ∀ (v : Vertex) (ds : List (Fin 4)),
      ∑ i : Fin 2, |((walkVertices v ds).getLast
          (by intro h; cases ds <;> simp [walkVertices] at h)) i| ≤
        (∑ i : Fin 2, |v i|) + ds.length
  | v, [] => by simp
  | v, d :: ds => by
    have hne : walkVertices (v + stepVec d) ds ≠ [] := by
      intro h; cases ds <;> simp [walkVertices] at h
    have hlast : (walkVertices v (d :: ds)).getLast
        (by intro h; simp [walkVertices] at h) =
        (walkVertices (v + stepVec d) ds).getLast hne := by
      simp [walkVertices, List.getLast_cons hne]
    rw [hlast]
    have ih := walkVertices_getLast_l1Norm_le (v + stepVec d) ds
    have h1 := l1Norm_add_stepVec_le v d
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]; linarith

/-- Predicate asserting that a step sequence has no immediate reversals after `prev`. -/
def noBacktrackFrom : Fin 4 → List (Fin 4) → Prop
  | _, [] => True
  | prev, d :: ds => d ≠ oppDir prev ∧ noBacktrackFrom d ds

theorem noBacktrackFrom_append_one :
    ∀ (prev : Fin 4) (pre : List (Fin 4)) (c : Fin 4),
      noBacktrackFrom prev (pre ++ [c]) ↔
        noBacktrackFrom prev pre ∧
          (pre = [] → c ≠ oppDir prev) ∧
          (∀ b, pre.getLast? = some b → c ≠ oppDir b)
  | _, [], _ => by simp [noBacktrackFrom]
  | _, [_], _ => by simp [noBacktrackFrom]
  | _, x :: y :: pre, c => by
    have ih := noBacktrackFrom_append_one x (y :: pre) c
    simp only [List.cons_append, noBacktrackFrom, List.getLast?_cons_cons, reduceCtorEq,
      IsEmpty.forall_iff, true_and] at ih ⊢
    tauto

theorem noBacktrackFrom_append_split :
    ∀ (prev : Fin 4) (pre suf : List (Fin 4)),
      noBacktrackFrom prev (pre ++ suf) →
        noBacktrackFrom prev pre ∧ (∀ b, pre.getLast? = some b → noBacktrackFrom b suf)
  | _, [], _, h => ⟨trivial, fun _ hb ↦ by simp at hb⟩
  | _, [d], _, h => ⟨⟨h.1, trivial⟩, fun b hb ↦ by
      have : d = b := by simpa using hb
      exact this ▸ h.2⟩
  | _, d₁ :: d₂ :: pre, suf, h => by
    obtain ⟨hd1, hrest⟩ := h
    obtain ⟨hpre, hsuf⟩ := noBacktrackFrom_append_split d₁ (d₂ :: pre) suf hrest
    refine ⟨⟨hd1, hpre⟩, fun b hb ↦ ?_⟩
    rw [List.getLast?_cons_cons] at hb; exact hsuf b hb

theorem noBacktrackFrom_of_nodup :
    ∀ {v : Vertex} {d : Fin 4} {ds : List (Fin 4)},
      (walkVertices v (d :: ds)).Nodup → noBacktrackFrom d (d :: ds) := by
  intro v d ds hnd
  refine ⟨(oppDir_ne d).symm, ?_⟩
  induction ds generalizing v d with
  | nil => trivial
  | cons d₁ rest ih =>
    rw [walkVertices, List.nodup_cons] at hnd
    have hne : d₁ ≠ oppDir d := by
      intro heq
      have hnd' := hnd.1
      rw [heq, walkVertices, stepVec_oppDir] at hnd'
      have hmem : v ∈ (v + stepVec d) :: walkVertices (v + stepVec d + -stepVec d) rest := by
        rw [add_neg_cancel_right]
        cases rest <;> simp [walkVertices]
      exact hnd' hmem
    exact ⟨hne, ih hnd.2⟩

/-- Predicate asserting that `ds` from the origin is vertex-simple and non-backtracking. -/
def IsValidSAW (prev : Fin 4) (ds : List (Fin 4)) : Prop :=
  (walkVertices 0 ds).Nodup ∧ noBacktrackFrom prev ds

theorem isValidSAW_map_rotDir (k : ℕ) (prev : Fin 4) (ds : List (Fin 4)) :
    IsValidSAW (rotDir^[k] prev) (ds.map (rotDir^[k])) ↔ IsValidSAW prev ds := by
  have hnb : noBacktrackFrom (rotDir^[k] prev) (ds.map (rotDir^[k])) ↔ noBacktrackFrom prev ds := by
    induction ds generalizing prev with
    | nil => simp [noBacktrackFrom]
    | cons d rest ih =>
      simp only [List.map_cons, noBacktrackFrom, ← rotDir_iterate_oppDir,
        (rotDir_iterate_bijective k).injective.ne_iff, ih]
  have hnd : (walkVertices 0 (ds.map (rotDir^[k]))).Nodup ↔ (walkVertices 0 ds).Nodup := by
    conv_lhs => rw [← rotVec_iterate_zero k]
    rw [walkVertices_map_rotDir, List.nodup_map_iff (rotVec_iterate_bijective k).injective]
  exact and_congr hnd hnb

/-- Finset of valid self-avoiding walks of length $n$ with initial incoming direction `prev`. -/
noncomputable def validSAWs (prev : Fin 4) (n : ℕ) : Finset (List (Fin 4)) := by
  classical
  exact ((Finset.univ : Finset (Fin n → Fin 4)).image List.ofFn).filter (IsValidSAW prev)

theorem mem_validSAWs_iff (prev : Fin 4) (n : ℕ) (ds : List (Fin 4)) :
    ds ∈ validSAWs prev n ↔ ds.length = n ∧ IsValidSAW prev ds := by
  classical
  simp only [validSAWs, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨by rintro ⟨⟨f, rfl⟩, h⟩; exact ⟨List.length_ofFn, h⟩,
    by rintro ⟨rfl, h⟩; exact ⟨⟨fun i ↦ ds[i.1], List.ofFn_getElem⟩, h⟩⟩

/-! ### 2. Non-Shortcutting Walks, Finite-Dimensional Volume, and Survival Integrals -/

/-- Exact non-shortcutting potential condition along a directed lattice walk. -/
def IsNonShortcuttingFrom (ε : ℝ) (φ : VertexConfig) : Vertex → List (Fin 4) → Prop
  | _, [] => True
  | v, d₀ :: rest =>
    let v₁ := v + stepVec d₀
    (φ v₁ : ℝ) < (φ v : ℝ) + ε ∧
    (match rest with
     | d₁ :: d₂ :: _ =>
       if d₂ = oppDir d₀ then
         (φ v : ℝ) + ε ≤ (φ (v₁ + stepVec d₁ + stepVec d₂) : ℝ)
       else True
     | _ => True) ∧
    IsNonShortcuttingFrom ε φ v₁ rest

/-- Three-step U-turn relaxation of `IsNonShortcuttingFrom`. -/
def ApproxNonShortcuttingFrom (ε : ℝ) (φ : VertexConfig) : Vertex → List (Fin 4) → Prop
  | _, [] => True
  | v, d₀ :: d₁ :: d₂ :: rest =>
    if d₂ = oppDir d₀ then
      let v₁ := v + stepVec d₀
      let v₂ := v₁ + stepVec d₁
      let v₃ := v₂ + stepVec d₂
      (φ v₁ : ℝ) < (φ v : ℝ) + ε ∧
      (φ v₂ : ℝ) < (φ v₁ : ℝ) + ε ∧
      (φ v₃ : ℝ) < (φ v₂ : ℝ) + ε ∧
      (φ v : ℝ) + ε ≤ (φ v₃ : ℝ) ∧
      ApproxNonShortcuttingFrom ε φ v₃ rest
    else
      (φ (v + stepVec d₀) : ℝ) < (φ v : ℝ) + ε ∧
      ApproxNonShortcuttingFrom ε φ (v + stepVec d₀) (d₁ :: d₂ :: rest)
  | v, d₀ :: rest =>
    (φ (v + stepVec d₀) : ℝ) < (φ v : ℝ) + ε ∧
    ApproxNonShortcuttingFrom ε φ (v + stepVec d₀) rest

theorem approxNonShortcuttingFrom_of_isNonShortcuttingFrom (ε : ℝ) (φ : VertexConfig)
    {v : Vertex} {ds : List (Fin 4)} (hns : IsNonShortcuttingFrom ε φ v ds) :
    ApproxNonShortcuttingFrom ε φ v ds := by
  suffices h : ∀ (m : ℕ) (v : Vertex) (ds : List (Fin 4)),
      ds.length = m → IsNonShortcuttingFrom ε φ v ds → ApproxNonShortcuttingFrom ε φ v ds from
    h ds.length v ds rfl hns
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro v ds hlen hns
    subst hlen
    cases ds with
    | nil => trivial
    | cons d₀ rest =>
      cases rest with
      | nil => exact ⟨hns.1, trivial⟩
      | cons d₁ rest₂ =>
        cases rest₂ with
        | nil => exact ⟨hns.1, hns.2.2.1, trivial⟩
        | cons d₂ rest₃ =>
          simp only [ApproxNonShortcuttingFrom]
          by_cases hd : d₂ = oppDir d₀
          · rw [ite_eq_left hd]
            have hut := hns.2.1
            simp only [hd, ↓reduceIte] at hut
            exact ⟨hns.1, hns.2.2.1, hns.2.2.2.2.1, by rwa [hd],
              ih rest₃.length (by simp; omega) _ rest₃ rfl hns.2.2.2.2.2.2⟩
          · rw [ite_eq_right hd]
            exact ⟨hns.1, ih (d₁ :: d₂ :: rest₃).length (by simp) _ (d₁ :: d₂ :: rest₃) rfl hns.2.2⟩

theorem approxNonShortcuttingFrom_rotVec (ε : ℝ) (φ : VertexConfig) (k : ℕ)
    (v : Vertex) (ds : List (Fin 4)) :
    ApproxNonShortcuttingFrom ε (fun u ↦ φ (rotVec^[k] u)) v ds ↔
      ApproxNonShortcuttingFrom ε φ (rotVec^[k] v) (ds.map (rotDir^[k])) := by
  suffices h : ∀ (m : ℕ) (v : Vertex) (ds : List (Fin 4)), ds.length = m →
      (ApproxNonShortcuttingFrom ε (fun u ↦ φ (rotVec^[k] u)) v ds ↔
        ApproxNonShortcuttingFrom ε φ (rotVec^[k] v) (ds.map (rotDir^[k]))) from
    h ds.length v ds rfl
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro v ds hlen
    subst hlen
    cases ds with
    | nil => simp [ApproxNonShortcuttingFrom]
    | cons d₀ rest =>
      cases rest with
      | nil =>
        simp only [List.map_cons, List.map_nil, ApproxNonShortcuttingFrom,
          rotVec_iterate_add, rotVec_iterate_stepVec]
      | cons d₁ rest₂ =>
        cases rest₂ with
        | nil =>
          simp only [List.map_cons, List.map_nil, ApproxNonShortcuttingFrom,
            rotVec_iterate_add, rotVec_iterate_stepVec]
        | cons d₂ rest₃ =>
          simp only [List.map_cons, ApproxNonShortcuttingFrom, ← rotDir_iterate_oppDir,
            (rotDir_iterate_bijective k).injective.eq_iff,
            rotVec_iterate_add, rotVec_iterate_stepVec]
          by_cases hd : d₂ = oppDir d₀
          · simp only [hd, ↓reduceIte, ih rest₃.length (by simp; omega) _ rest₃ rfl,
              rotVec_iterate_add, rotVec_iterate_stepVec]
          · simp only [hd, ↓reduceIte,
              ih (d₁ :: d₂ :: rest₃).length (by simp) _ (d₁ :: d₂ :: rest₃) rfl, List.map_cons,
              rotVec_iterate_add, rotVec_iterate_stepVec]

private def approxCond (ε : ℝ) : (ds : List (Fin 4)) → (Fin (ds.length + 1) → ℝ) → Prop
  | [], _ => True
  | d₀ :: d₁ :: d₂ :: rest, x =>
    if d₂ = oppDir d₀ then
      x 1 < x 0 + ε ∧ x 2 < x 1 + ε ∧ x 3 < x 2 + ε ∧ x 0 + ε ≤ x 3 ∧
      approxCond ε rest (fun i ↦ x ⟨i.1 + 3, by simp; omega⟩)
    else
      x 1 < x 0 + ε ∧ approxCond ε (d₁ :: d₂ :: rest) (fun i ↦ x ⟨i.1 + 1, by simp; omega⟩)
  | d₀ :: rest, x =>
    x 1 < x 0 + ε ∧ approxCond ε rest (fun i ↦ x ⟨i.1 + 1, by simp; omega⟩)

private lemma approxNonShortcuttingFrom_iff_approxCond (ε : ℝ) (φ : VertexConfig)
    (v : Vertex) (ds : List (Fin 4)) :
    ApproxNonShortcuttingFrom ε φ v ds ↔
      approxCond ε ds (fun i : Fin (ds.length + 1) ↦
        (φ ((walkVertices v ds)[i.1]'(by simp; omega)) : ℝ)) := by
  suffices h : ∀ (m : ℕ) (v : Vertex) (ds : List (Fin 4)), ds.length = m →
      (ApproxNonShortcuttingFrom ε φ v ds ↔
        approxCond ε ds (fun i : Fin (ds.length + 1) ↦
          (φ ((walkVertices v ds)[i.1]'(by simp; omega)) : ℝ))) from
    h ds.length v ds rfl
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro v ds hlen
    subst hlen
    cases ds with
    | nil => simp [ApproxNonShortcuttingFrom, approxCond]
    | cons d₀ rest =>
      cases rest with
      | nil => simp [ApproxNonShortcuttingFrom, approxCond, walkVertices]
      | cons d₁ rest₂ =>
        cases rest₂ with
        | nil => simp [ApproxNonShortcuttingFrom, approxCond, walkVertices]
        | cons d₂ rest₃ =>
          simp only [ApproxNonShortcuttingFrom, approxCond]
          by_cases hd : d₂ = oppDir d₀
          · subst hd
            have hmod0 : (0 : Fin ((d₀ :: d₁ :: oppDir d₀ :: rest₃).length + 1)).1 = 0 := rfl
            have hmod1 : (1 : Fin ((d₀ :: d₁ :: oppDir d₀ :: rest₃).length + 1)).1 = 1 :=
              Nat.mod_eq_of_lt (by simp)
            have hmod2 : (2 : Fin ((d₀ :: d₁ :: oppDir d₀ :: rest₃).length + 1)).1 = 2 :=
              Nat.mod_eq_of_lt (by simp)
            have hmod3 : (3 : Fin ((d₀ :: d₁ :: oppDir d₀ :: rest₃).length + 1)).1 = 3 :=
              Nat.mod_eq_of_lt (by simp)
            simp only [↓reduceIte, ih rest₃.length (by simp; omega) _ rest₃ rfl,
              hmod0, hmod1, hmod2, hmod3, walkVertices,
              List.getElem_cons_zero, List.getElem_cons_succ]
            simp_rw [walkVertices_getElem_zero]
          · simp only [hd, ↓reduceIte,
              ih (d₁ :: d₂ :: rest₃).length (by simp) _ (d₁ :: d₂ :: rest₃) rfl]; rfl

private lemma measurableSet_approxCond (ε : ℝ) (ds : List (Fin 4)) :
    MeasurableSet {x : Fin (ds.length + 1) → ℝ | approxCond ε ds x} := by
  suffices h : ∀ (m : ℕ) (ds : List (Fin 4)), ds.length = m →
      MeasurableSet {x : Fin (ds.length + 1) → ℝ | approxCond ε ds x} from
    h ds.length ds rfl
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro ds hlen
    subst hlen
    have hcoord : ∀ a : Fin (ds.length + 1),
        Measurable (fun x : Fin (ds.length + 1) → ℝ ↦ x a) := fun a ↦ measurable_pi_apply a
    have hlt : ∀ a b : Fin (ds.length + 1),
        MeasurableSet {x : Fin (ds.length + 1) → ℝ | x a < x b + ε} := fun a b ↦
      measurableSet_lt (hcoord a) ((hcoord b).add_const ε)
    have hle : ∀ a b : Fin (ds.length + 1),
        MeasurableSet {x : Fin (ds.length + 1) → ℝ | x a + ε ≤ x b} := fun a b ↦
      measurableSet_le ((hcoord a).add_const ε) (hcoord b)
    cases ds with
    | nil => simp [approxCond]
    | cons d₀ rest =>
      cases rest with
      | nil => simp only [approxCond, Set.ofPred_and]; exact (hlt 1 0).inter MeasurableSet.univ
      | cons d₁ rest₂ =>
        cases rest₂ with
        | nil =>
          simp only [approxCond, Set.ofPred_and]
          exact (hlt 1 0).inter ((hlt 2 1).inter MeasurableSet.univ)
        | cons d₂ rest₃ =>
          simp only [approxCond]
          by_cases hd : d₂ = oppDir d₀
          · simp only [hd, ↓reduceIte, Set.ofPred_and]
            have hrec := (ih rest₃.length (by simp; omega) rest₃ rfl).preimage
              (measurable_pi_iff.mpr fun i : Fin (rest₃.length + 1) ↦
                hcoord ⟨i.1 + 3, by simp; omega⟩)
            exact (hlt 1 0).inter ((hlt 2 1).inter ((hlt 3 2).inter ((hle 0 3).inter hrec)))
          · simp only [hd, ↓reduceIte, Set.ofPred_and]
            have hrec := (ih (d₁ :: d₂ :: rest₃).length (by simp)
              (d₁ :: d₂ :: rest₃) rfl).preimage
              (measurable_pi_iff.mpr fun i : Fin ((d₁ :: d₂ :: rest₃).length + 1) ↦
                hcoord ⟨i.1 + 1, by simp; omega⟩)
            exact (hlt 1 0).inter hrec

private noncomputable def clamp01 (x : ℝ) : unitInterval :=
  ⟨max (0 : ℝ) (min (1 : ℝ) x),
    ⟨le_max_left (0 : ℝ) _, max_le zero_le_one (min_le_left (1 : ℝ) x)⟩⟩

private lemma measurable_clamp01 : Measurable clamp01 := by
  unfold clamp01
  exact (measurable_const.max (measurable_const.min measurable_id)).subtype_mk

private lemma clamp01_coe_of_mem_Icc {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (clamp01 x : ℝ) = x := by
  dsimp [clamp01]; rw [min_eq_right hx.2, max_eq_right hx.1]

private noncomputable def finVol : (k : ℕ) → ((Fin k → ℝ) → Prop) → ℝ
  | 0, P => by classical exact if P Fin.elim0 then 1 else 0
  | k + 1, P => ∫ x₀ in (0 : ℝ)..1, finVol k (fun xs ↦ P (Fin.cons x₀ xs))

private lemma measure_pi_unitLebesgue_eq_finVol :
    ∀ (k : ℕ) (P : (Fin k → ℝ) → Prop),
      MeasurableSet {x : Fin k → ℝ | P x} →
        (Measure.pi (fun _ : Fin k ↦ unitLebesgue))
            {u : Fin k → unitInterval | P (fun i ↦ (u i : ℝ))} =
          ENNReal.ofReal (finVol k P) ∧ 0 ≤ finVol k P ∧ finVol k P ≤ 1
  | 0, P, _ => by
    classical
    simp only [finVol]
    have hu : ∀ u : Fin 0 → unitInterval, (fun i : Fin 0 ↦ (u i : ℝ)) = Fin.elim0 :=
      fun _ ↦ funext fun i ↦ Fin.elim0 i
    by_cases h0 : P Fin.elim0
    · have hset : {u : Fin 0 → unitInterval | P (fun i ↦ (u i : ℝ))} = Set.univ := by
        ext u; simp [hu u, h0]
      rw [hset, measure_univ, ite_eq_left h0, ENNReal.ofReal_one]
      exact ⟨rfl, zero_le_one, le_rfl⟩
    · have hset : {u : Fin 0 → unitInterval | P (fun i ↦ (u i : ℝ))} = ∅ := by
        ext u; simp [hu u, h0]
      rw [hset, measure_empty, ite_eq_right h0, ENNReal.ofReal_zero]
      exact ⟨rfl, le_rfl, zero_le_one⟩
  | k + 1, P, hP => by
    let μk := Measure.pi (fun _ : Fin k ↦ unitLebesgue)
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ unitInterval) 0
    have hemp : MeasurePreserving e (Measure.pi (fun _ : Fin (k + 1) ↦ unitLebesgue))
        (unitLebesgue.prod μk) :=
      MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ unitLebesgue) 0
    let S : Set (unitInterval × (Fin k → unitInterval)) :=
      {p | P (Fin.cons (p.1 : ℝ) (fun i ↦ (p.2 i : ℝ)))}
    have hS_meas : MeasurableSet S := hP.preimage (measurable_pi_iff.mpr fun i ↦
      Fin.cases (measurable_subtype_coe.comp measurable_fst)
        (fun j ↦ measurable_subtype_coe.comp ((measurable_pi_apply j).comp measurable_snd)) i)
    have hpre : e ⁻¹' S = {u : Fin (k + 1) → unitInterval | P (fun i ↦ (u i : ℝ))} := by
      ext u
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, S, e,
        MeasurableEquiv.piFinSuccAbove_apply]
      have hcons : (Fin.cons (u 0 : ℝ) fun i : Fin k ↦ (u i.succ : ℝ)) =
          fun i : Fin (k + 1) ↦ (u i : ℝ) := by ext i; exact Fin.cases rfl (fun _ ↦ rfl) i
      change P (Fin.cons (u 0 : ℝ) fun i : Fin k ↦ (u i.succ : ℝ)) ↔
        P (fun i : Fin (k + 1) ↦ (u i : ℝ))
      rw [hcons]
    have hslice : ∀ x₀ : unitInterval,
        μk (Prod.mk x₀ ⁻¹' S) = ENNReal.ofReal (finVol k (fun xs ↦ P (Fin.cons (x₀ : ℝ) xs))) ∧
          0 ≤ finVol k (fun xs ↦ P (Fin.cons (x₀ : ℝ) xs)) ∧
          finVol k (fun xs ↦ P (Fin.cons (x₀ : ℝ) xs)) ≤ 1 := fun x₀ ↦
      measure_pi_unitLebesgue_eq_finVol k (fun xs ↦ P (Fin.cons (x₀ : ℝ) xs))
        (hP.preimage (measurable_pi_iff.mpr fun i ↦
          Fin.cases measurable_const (fun j ↦ measurable_pi_apply j) i))
    let g : unitInterval → ℝ := fun x₀ ↦ (μk (Prod.mk x₀ ⁻¹' S)).toReal
    have hg_eq : ∀ x₀ : unitInterval, g x₀ = finVol k (fun xs ↦ P (Fin.cons (x₀ : ℝ) xs)) :=
      fun x₀ ↦ by dsimp [g]; rw [(hslice x₀).1, ENNReal.toReal_ofReal (hslice x₀).2.1]
    have hg_int : Integrable g unitLebesgue :=
      Integrable.of_bound
        (measurable_measure_prodMk_left hS_meas).ennreal_toReal.aestronglyMeasurable 1
        (ae_of_all _ fun x₀ ↦ by
          rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
          change g x₀ ≤ 1
          rw [hg_eq]
          exact (hslice x₀).2.2)
    have hint_eq : ∫ x₀ : unitInterval, g x₀ ∂unitLebesgue = finVol (k + 1) P := by
      have hg_eq_gR : g = fun x₀ : unitInterval ↦ g (clamp01 (x₀ : ℝ)) := by
        ext x₀; congr 1; exact Subtype.ext (clamp01_coe_of_mem_Icc x₀.2).symm
      rw [hg_eq_gR, integral_unitLebesgue (fun x ↦ g (clamp01 x))]
      exact intervalIntegral.integral_congr fun x hx ↦ by
        rw [Set.uIcc_of_le zero_le_one] at hx
        rw [hg_eq (clamp01 x), clamp01_coe_of_mem_Icc hx]
    refine ⟨?_, by rw [← hint_eq]; exact integral_nonneg fun _ ↦ ENNReal.toReal_nonneg, ?_⟩
    · rw [← hpre, hemp.measure_preimage hS_meas.nullMeasurableSet,
        Measure.prod_apply hS_meas,
        lintegral_congr fun x₀ ↦ (hslice x₀).1.trans (by rw [← hg_eq x₀]),
        ← ofReal_integral_eq_lintegral_ofReal hg_int (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg),
        hint_eq]
    · rw [← hint_eq]
      exact (integral_mono hg_int (integrable_const 1) fun x₀ ↦ by
        rw [hg_eq]; exact (hslice x₀).2.2).trans_eq (by simp)

private lemma vertexMeasure_coord_pred_eq_finVol {k : ℕ} {vs : Fin k → Vertex}
    (hvs : Function.Injective vs) {P : (Fin k → ℝ) → Prop}
    (hP : MeasurableSet {x : Fin k → ℝ | P x}) :
    vertexMeasure {φ : VertexConfig | P (fun i : Fin k ↦ (φ (vs i) : ℝ))} =
      ENNReal.ofReal (finVol k P) := by
  have hindep : iIndepFun (fun i (φ : VertexConfig) ↦ φ (vs i)) vertexMeasure :=
    iIndepFun_eval_vertexMeasure.precomp hvs
  have hmap : vertexMeasure.map (fun φ : VertexConfig ↦ fun i : Fin k ↦ φ (vs i)) =
      Measure.pi (fun _ : Fin k ↦ unitLebesgue) := by
    rw [hindep.map_fun_eq_pi_map (fun _ ↦ (measurable_pi_apply _).aemeasurable)]
    congr 1; funext i; exact map_eval_vertexMeasure (vs i)
  have hS : MeasurableSet {u : Fin k → unitInterval | P (fun i ↦ (u i : ℝ))} :=
    hP.preimage (measurable_pi_iff.mpr fun i ↦ measurable_subtype_coe.comp (measurable_pi_apply i))
  have hf : Measurable (fun φ : VertexConfig ↦ fun i : Fin k ↦ φ (vs i)) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (vs i)
  change vertexMeasure ((fun φ : VertexConfig ↦ fun i : Fin k ↦ φ (vs i)) ⁻¹'
    {u : Fin k → unitInterval | P (fun i ↦ (u i : ℝ))}) = ENNReal.ofReal (finVol k P)
  rw [← Measure.map_apply (μ := vertexMeasure) hf hS, hmap]
  exact (measure_pi_unitLebesgue_eq_finVol k P hP).1

private lemma finVol_congr {k : ℕ} {P Q : (Fin k → ℝ) → Prop} (hPQ : ∀ x, P x ↔ Q x) :
    finVol k P = finVol k Q := by
  classical
  induction k with
  | zero =>
    simp only [finVol]
    by_cases h : P Fin.elim0
    · rw [ite_eq_left h, ite_eq_left ((hPQ _).mp h)]
    · rw [ite_eq_right h, ite_eq_right (mt (hPQ _).mpr h)]
  | succ k ih =>
    simp only [finVol]
    exact intervalIntegral.integral_congr fun x₀ _ ↦ ih fun xs ↦ hPQ (Fin.cons x₀ xs)

private lemma finVol_false (k : ℕ) : finVol k (fun _ ↦ False) = 0 := by
  induction k with | zero => simp [finVol] | succ k ih => simp [finVol, ih]

private lemma integral_indicator_Iio {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1)
    {b : ℝ} (hb : 0 ≤ b) :
    ∫ t in (0 : ℝ)..1, (Set.Iio b).indicator f t = ∫ t in (0 : ℝ)..min b 1, f t := by
  have hbm : min b 1 ∈ Set.Icc (0 : ℝ) 1 := ⟨le_min hb zero_le_one, min_le_right _ _⟩
  have hfi : IntervalIntegrable ((Set.Iio b).indicator f) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at hf ⊢
    exact hf.indicator measurableSet_Iio
  have hfi_sub : ∀ {u v : ℝ}, u ∈ Set.Icc (0 : ℝ) 1 → v ∈ Set.Icc (0 : ℝ) 1 →
      IntervalIntegrable ((Set.Iio b).indicator f) volume u v := fun hu hv ↦ by
    refine hfi.mono_set ?_
    rw [← Set.uIcc_of_le zero_le_one] at hu hv; exact Set.uIcc_subset_Icc hu hv
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hfi_sub ⟨le_rfl, zero_le_one⟩ hbm) (hfi_sub hbm ⟨zero_le_one, le_rfl⟩),
    intervalIntegral.integral_congr_Ioo_of_le hbm.1 fun t ht ↦
      Set.indicator_of_mem (Set.mem_Iio.mpr (ht.2.trans_le (min_le_left _ _))) f]
  have hright : ∫ t in min b 1..1, (Set.Iio b).indicator f t = 0 := by
    rcases le_total b 1 with hb1 | h1b
    · rw [min_eq_left hb1, intervalIntegral.integral_congr_Ioo_of_le hb1 (g := 0)
        fun t ht ↦ Set.indicator_of_notMem (Set.notMem_Iio.mpr ht.1.le) f]; simp
    · rw [min_eq_right h1b, intervalIntegral.integral_same]
  rw [hright, add_zero]

/-- Recursive survival integral upper-bounding the probability of `ApproxNonShortcuttingFrom`. -/
noncomputable def sawSurvivalIntegral (ε : ℝ) : List (Fin 4) → ℝ → ℝ
  | [], _ => 1
  | d₀ :: d₁ :: d₂ :: rest, x₀ =>
    if d₂ = oppDir d₀ then
      uturnOp ε (sawSurvivalIntegral ε rest) x₀
    else
      lightningOp ε (sawSurvivalIntegral ε (d₁ :: d₂ :: rest)) x₀
  | _ :: rest, x₀ =>
    lightningOp ε (sawSurvivalIntegral ε rest) x₀

/-- Base case of `sawSurvivalIntegral` on the empty step list. -/
@[simp]
theorem sawSurvivalIntegral_nil (ε : ℝ) (x₀ : ℝ) : sawSurvivalIntegral ε [] x₀ = 1 := rfl

/-- Single-step case of `sawSurvivalIntegral`. -/
@[simp]
theorem sawSurvivalIntegral_singleton (ε : ℝ) (d₀ : Fin 4) (x₀ : ℝ) :
    sawSurvivalIntegral ε [d₀] x₀ = lightningOp ε (sawSurvivalIntegral ε []) x₀ := rfl

/-- Two-step case of `sawSurvivalIntegral`. -/
@[simp]
theorem sawSurvivalIntegral_pair (ε : ℝ) (d₀ d₁ : Fin 4) (x₀ : ℝ) :
    sawSurvivalIntegral ε [d₀, d₁] x₀ = lightningOp ε (sawSurvivalIntegral ε [d₁]) x₀ := rfl

/-- Recursive step of `sawSurvivalIntegral` for walks of length at least three. -/
@[simp]
theorem sawSurvivalIntegral_cons_cons_cons (ε : ℝ) (d₀ d₁ d₂ : Fin 4) (rest : List (Fin 4))
    (x₀ : ℝ) :
    sawSurvivalIntegral ε (d₀ :: d₁ :: d₂ :: rest) x₀ =
      if d₂ = oppDir d₀ then uturnOp ε (sawSurvivalIntegral ε rest) x₀
      else lightningOp ε (sawSurvivalIntegral ε (d₁ :: d₂ :: rest)) x₀ := rfl

theorem intervalIntegrable_and_nonneg_sawSurvivalIntegral {ε : ℝ} (hε : 0 ≤ ε)
    (ds : List (Fin 4)) :
    IntervalIntegrable (sawSurvivalIntegral ε ds) volume 0 1 ∧
      ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ sawSurvivalIntegral ε ds x := by
  suffices h : ∀ (m : ℕ) (ds : List (Fin 4)), ds.length = m →
      IntervalIntegrable (sawSurvivalIntegral ε ds) volume 0 1 ∧
        ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ sawSurvivalIntegral ε ds x from
    h ds.length ds rfl
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro ds hlen
    subst hlen
    have hstep_ok : ∀ (rest : List (Fin 4)), rest.length < ds.length →
        IntervalIntegrable (lightningOp ε (sawSurvivalIntegral ε rest)) volume 0 1 ∧
          ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ lightningOp ε (sawSurvivalIntegral ε rest) x := by
      intro rest hrest
      have hr := ih rest.length hrest rest rfl
      refine ⟨intervalIntegrable_lightningOp hε hr.1, fun x hx ↦ ?_⟩
      have hm : min (x + ε) 1 ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨le_min (add_nonneg hx.1 hε) zero_le_one, min_le_right _ _⟩
      exact lightningOp_nonneg hm.1 fun t ht ↦ hr.2 t ⟨ht.1, ht.2.trans hm.2⟩
    cases ds with
    | nil => exact ⟨intervalIntegrable_const, fun _ _ ↦ zero_le_one⟩
    | cons d₀ rest =>
      cases rest with
      | nil => exact hstep_ok [] (by simp)
      | cons d₁ rest₂ =>
        cases rest₂ with
        | nil => exact hstep_ok [d₁] (by simp)
        | cons d₂ rest₃ =>
          simp only [sawSurvivalIntegral]
          by_cases hd : d₂ = oppDir d₀
          · simp only [hd, ↓reduceIte]
            have h3 := ih rest₃.length (by simp; omega) rest₃ rfl
            exact ⟨intervalIntegrable_uturnOp hε h3.1, fun x hx ↦ uturnOp_nonneg hε h3.2 hx⟩
          · simp only [hd, ↓reduceIte]
            exact hstep_ok (d₁ :: d₂ :: rest₃) (by simp)

private lemma sawSurvivalIntegral_le_one {ε : ℝ} (hε : 0 ≤ ε) (ds : List (Fin 4)) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, sawSurvivalIntegral ε ds x ≤ 1 := by
  suffices h : ∀ (m : ℕ) (ds : List (Fin 4)), ds.length = m →
      ∀ x ∈ Set.Icc (0 : ℝ) 1, sawSurvivalIntegral ε ds x ≤ 1 from
    h ds.length ds rfl
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro ds hlen
    subst hlen
    intro x hx
    have hstep_le : ∀ (rest : List (Fin 4)), rest.length < ds.length →
        lightningOp ε (sawSurvivalIntegral ε rest) x ≤ 1 := by
      intro rest hrest
      have hm : min (x + ε) 1 ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨le_min (add_nonneg hx.1 hε) zero_le_one, min_le_right _ _⟩
      calc lightningOp ε (sawSurvivalIntegral ε rest) x
          ≤ lightningOp ε (fun _ ↦ 1) x :=
            lightningOp_mono hm.1
              ((intervalIntegrable_and_nonneg_sawSurvivalIntegral hε rest).1.mono_set (by
                rw [Set.uIcc_of_le hm.1, Set.uIcc_of_le zero_le_one]
                exact Set.Icc_subset_Icc le_rfl hm.2))
              intervalIntegrable_const fun t ht ↦
                ih rest.length hrest rest rfl t ⟨ht.1, ht.2.trans hm.2⟩
        _ = min (x + ε) 1 := lightningOp_const_one ε x
        _ ≤ 1 := min_le_right _ _
    cases ds with
    | nil => exact le_rfl
    | cons d₀ rest =>
      cases rest with
      | nil => exact hstep_le [] (by simp)
      | cons d₁ rest₂ =>
        cases rest₂ with
        | nil => exact hstep_le [d₁] (by simp)
        | cons d₂ rest₃ =>
          simp only [sawSurvivalIntegral]
          by_cases hd : d₂ = oppDir d₀
          · simp only [hd, ↓reduceIte]
            have hint3 := (intervalIntegrable_and_nonneg_sawSurvivalIntegral hε rest₃).1
            have hcut_le : ∀ t₂ ∈ Set.Icc (0 : ℝ) 1,
                cutStepOp ε (x + ε) (sawSurvivalIntegral ε rest₃) t₂ ≤ 1 := fun t₂ ht₂ ↦ by
              have hm2 : min (t₂ + ε) 1 ∈ Set.Icc (0 : ℝ) 1 :=
                ⟨le_min (add_nonneg ht₂.1 hε) zero_le_one, min_le_right _ _⟩
              calc cutStepOp ε (x + ε) (sawSurvivalIntegral ε rest₃) t₂
                  ≤ cutStepOp ε (x + ε) (fun _ ↦ 1) t₂ :=
                    cutStepOp_mono hε (x + ε) hint3 intervalIntegrable_const
                      (fun s hs ↦ ih rest₃.length (by simp; omega) rest₃ rfl s hs) ht₂
                _ ≤ lightningOp ε (fun _ ↦ 1) t₂ := by
                    rw [cutStepOp_def, lightningOp_def]
                    refine intervalIntegral.integral_mono_on hm2.1
                      (by rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hm2.1]
                          exact (integrableOn_const (hs := measure_Ioc_lt_top.ne)).indicator
                            measurableSet_Ici)
                      intervalIntegrable_const fun s _ ↦ ?_
                    by_cases hs : s ∈ Set.Ici (x + ε) <;> simp [Set.indicator, hs]
                _ = min (t₂ + ε) 1 := lightningOp_const_one ε t₂
                _ ≤ 1 := min_le_right _ _
            have hl1_le : ∀ t₁ ∈ Set.Icc (0 : ℝ) 1,
                lightningOp ε (cutStepOp ε (x + ε) (sawSurvivalIntegral ε rest₃)) t₁ ≤ 1 :=
              fun t₁ ht₁ ↦ by
                have hm1 : min (t₁ + ε) 1 ∈ Set.Icc (0 : ℝ) 1 :=
                  ⟨le_min (add_nonneg ht₁.1 hε) zero_le_one, min_le_right _ _⟩
                calc lightningOp ε (cutStepOp ε (x + ε) (sawSurvivalIntegral ε rest₃)) t₁
                    ≤ lightningOp ε (fun _ ↦ 1) t₁ :=
                      lightningOp_mono hm1.1
                        ((intervalIntegrable_cutStepOp hε (x + ε) hint3).mono_set (by
                          rw [Set.uIcc_of_le hm1.1, Set.uIcc_of_le zero_le_one]
                          exact Set.Icc_subset_Icc le_rfl hm1.2))
                        intervalIntegrable_const fun t₂ ht₂ ↦
                          hcut_le t₂ ⟨ht₂.1, ht₂.2.trans hm1.2⟩
                  _ = min (t₁ + ε) 1 := lightningOp_const_one ε t₁
                  _ ≤ 1 := min_le_right _ _
            have hm0 : min (x + ε) 1 ∈ Set.Icc (0 : ℝ) 1 :=
              ⟨le_min (add_nonneg hx.1 hε) zero_le_one, min_le_right _ _⟩
            calc uturnOp ε (sawSurvivalIntegral ε rest₃) x
                ≤ lightningOp ε (fun _ ↦ 1) x :=
                  lightningOp_mono hm0.1
                    ((intervalIntegrable_lightningOp hε
                      (intervalIntegrable_cutStepOp hε (x + ε) hint3)).mono_set (by
                        rw [Set.uIcc_of_le hm0.1, Set.uIcc_of_le zero_le_one]
                        exact Set.Icc_subset_Icc le_rfl hm0.2))
                    intervalIntegrable_const fun t₁ ht₁ ↦
                      hl1_le t₁ ⟨ht₁.1, ht₁.2.trans hm0.2⟩
              _ = min (x + ε) 1 := lightningOp_const_one ε x
              _ ≤ 1 := min_le_right _ _
          · simp only [hd, ↓reduceIte]
            exact hstep_le (d₁ :: d₂ :: rest₃) (by simp)

private lemma finVol_approxCond_eq_sawSurvivalIntegral {ε : ℝ} (hε : 0 ≤ ε)
    (ds : List (Fin 4)) :
    ∀ x₀ ∈ Set.Icc (0 : ℝ) 1,
      finVol ds.length (fun xs ↦ approxCond ε ds (Fin.cons x₀ xs)) =
        sawSurvivalIntegral ε ds x₀ := by
  suffices h : ∀ (m : ℕ) (ds : List (Fin 4)), ds.length = m →
      ∀ x₀ ∈ Set.Icc (0 : ℝ) 1,
        finVol ds.length (fun xs ↦ approxCond ε ds (Fin.cons x₀ xs)) =
          sawSurvivalIntegral ε ds x₀ from
    h ds.length ds rfl
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro ds hlen
    subst hlen
    intro x₀ hx₀
    have hstep1 : ∀ (rest : List (Fin 4)), rest.length < ds.length →
        finVol (rest.length + 1)
          (fun xs ↦ (Fin.cons (α := fun _ ↦ ℝ) x₀ xs) 1 <
              (Fin.cons (α := fun _ ↦ ℝ) x₀ xs) 0 + ε ∧
            approxCond ε rest
              (fun i ↦ (Fin.cons (α := fun _ ↦ ℝ) x₀ xs) ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)) =
          lightningOp ε (sawSurvivalIntegral ε rest) x₀ := by
      intro rest hrest
      simp only [finVol, Fin.cons_zero, lightningOp_def]
      rw [← integral_indicator_Iio (intervalIntegrable_and_nonneg_sawSurvivalIntegral hε rest).1
        (add_nonneg hx₀.1 hε)]
      refine intervalIntegral.integral_congr_Ioo_of_le zero_le_one fun x₁ hx₁ ↦ ?_
      by_cases hlt : x₁ < x₀ + ε
      · rw [Set.indicator_of_mem (Set.mem_Iio.mpr hlt),
          ← ih rest.length hrest rest rfl x₁ ⟨hx₁.1.le, hx₁.2.le⟩]
        exact finVol_congr fun ys ↦
          ⟨fun h ↦ h.2, fun h ↦ ⟨hlt, h⟩⟩
      · rw [Set.indicator_of_notMem hlt,
          finVol_congr (Q := fun _ ↦ False) (fun ys ↦ ⟨fun h ↦ absurd h.1 hlt, False.elim⟩),
          finVol_false]
    cases ds with
    | nil => simp [finVol, approxCond, sawSurvivalIntegral]
    | cons d₀ rest =>
      cases rest with
      | nil => simp only [approxCond, sawSurvivalIntegral]; exact hstep1 [] (by simp)
      | cons d₁ rest₂ =>
        cases rest₂ with
        | nil => simp only [approxCond, sawSurvivalIntegral]; exact hstep1 [d₁] (by simp)
        | cons d₂ rest₃ =>
          simp only [approxCond, sawSurvivalIntegral]
          by_cases hd : d₂ = oppDir d₀
          · simp only [hd, ↓reduceIte]
            have h3_rec := ih rest₃.length (by simp; omega) rest₃ rfl
            have h3_int := (intervalIntegrable_and_nonneg_sawSurvivalIntegral hε rest₃).1
            simp only [List.length_cons, finVol, Fin.cons_zero]
            rw [uturnOp_def, lightningOp_def,
              ← integral_indicator_Iio (intervalIntegrable_lightningOp hε
                (intervalIntegrable_cutStepOp hε (x₀ + ε) h3_int)) (add_nonneg hx₀.1 hε)]
            refine intervalIntegral.integral_congr_Ioo_of_le zero_le_one fun x₁ hx₁ ↦ ?_
            by_cases hlt1 : x₁ < x₀ + ε
            · rw [Set.indicator_of_mem (Set.mem_Iio.mpr hlt1), lightningOp_def,
                ← integral_indicator_Iio (intervalIntegrable_cutStepOp hε (x₀ + ε) h3_int)
                  (add_nonneg hx₁.1.le hε)]
              refine intervalIntegral.integral_congr_Ioo_of_le zero_le_one fun x₂ hx₂ ↦ ?_
              by_cases hlt2 : x₂ < x₁ + ε
              · rw [Set.indicator_of_mem (Set.mem_Iio.mpr hlt2), cutStepOp_def,
                  ← integral_indicator_Iio (by
                    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at h3_int ⊢
                    exact h3_int.indicator measurableSet_Ici) (add_nonneg hx₂.1.le hε)]
                refine intervalIntegral.integral_congr_Ioo_of_le zero_le_one fun x₃ hx₃ ↦ ?_
                by_cases hlt3 : x₃ < x₂ + ε
                · rw [Set.indicator_of_mem (Set.mem_Iio.mpr hlt3)]
                  by_cases hge0 : x₀ + ε ≤ x₃
                  · rw [Set.indicator_of_mem (Set.mem_Ici.mpr hge0),
                      ← h3_rec x₃ ⟨hx₃.1.le, hx₃.2.le⟩]
                    exact finVol_congr fun ys ↦
                      ⟨fun h ↦ h.2.2.2.2, fun h ↦ ⟨hlt1, hlt2, hlt3, hge0, h⟩⟩
                  · rw [Set.indicator_of_notMem hge0,
                      finVol_congr (Q := fun _ ↦ False)
                        (fun ys ↦ ⟨fun h ↦ absurd h.2.2.2.1 hge0, False.elim⟩),
                      finVol_false]
                · rw [Set.indicator_of_notMem hlt3,
                    finVol_congr (Q := fun _ ↦ False)
                      (fun ys ↦ ⟨fun h ↦ absurd h.2.2.1 hlt3, False.elim⟩),
                    finVol_false]
              · rw [Set.indicator_of_notMem hlt2]
                trans ∫ _ in (0 : ℝ)..1, (0 : ℝ)
                · exact intervalIntegral.integral_congr fun x₃ _ ↦ by
                    rw [finVol_congr (Q := fun _ ↦ False)
                      (fun ys ↦ ⟨fun h ↦ absurd h.2.1 hlt2, False.elim⟩), finVol_false]
                · exact intervalIntegral.integral_zero
            · rw [Set.indicator_of_notMem hlt1]
              trans ∫ _ in (0 : ℝ)..1, ∫ _ in (0 : ℝ)..1, (0 : ℝ)
              · exact intervalIntegral.integral_congr fun x₂ _ ↦
                  intervalIntegral.integral_congr fun x₃ _ ↦ by
                    rw [finVol_congr (Q := fun _ ↦ False)
                      (fun ys ↦ ⟨fun h ↦ absurd h.1 hlt1, False.elim⟩), finVol_false]
              · simp
          · simp only [hd, ↓reduceIte]
            exact hstep1 (d₁ :: d₂ :: rest₃) (by simp)

theorem vertexMeasure_approxNonShortcutting_rot_le {ε : ℝ} (hε : 0 ≤ ε)
    {ds : List (Fin 4)} (hnd : (walkVertices 0 ds).Nodup) (k : ℕ) :
    vertexMeasure {φ : VertexConfig |
      ApproxNonShortcuttingFrom ε (fun v ↦ φ (rotVec^[k] v)) 0 ds} ≤
      ENNReal.ofReal (∫ x₀ in (0 : ℝ)..1, sawSurvivalIntegral ε ds x₀) := by
  let vs : Fin (ds.length + 1) → Vertex :=
    fun i ↦ rotVec^[k] ((walkVertices 0 ds)[i.1]'(by simp; omega))
  have hvs_inj : Function.Injective vs := fun i j hij ↦
    Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp ((rotVec_iterate_bijective k).injective hij))
  have hpred_eq : {φ : VertexConfig |
      ApproxNonShortcuttingFrom ε (fun v ↦ φ (rotVec^[k] v)) 0 ds} =
      {φ : VertexConfig | approxCond ε ds (fun i : Fin (ds.length + 1) ↦ (φ (vs i) : ℝ))} := by
    ext φ; exact approxNonShortcuttingFrom_iff_approxCond ε (fun v ↦ φ (rotVec^[k] v)) 0 ds
  rw [hpred_eq, vertexMeasure_coord_pred_eq_finVol hvs_inj (measurableSet_approxCond ε ds)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [finVol]
  have hint := (intervalIntegrable_and_nonneg_sawSurvivalIntegral hε ds).1
  exact intervalIntegral.integral_mono_on zero_le_one
    (hint.congr fun x₀ hx₀ ↦ by
      rw [Set.uIoc_of_le zero_le_one] at hx₀
      exact (finVol_approxCond_eq_sawSurvivalIntegral hε ds x₀ (Set.Ioc_subset_Icc_self hx₀)).symm)
    hint fun x₀ hx₀ ↦ le_of_eq (finVol_approxCond_eq_sawSurvivalIntegral hε ds x₀ hx₀)

/-! ### 3. Renewal Inequality and Exponential Decay of Path-Survival Sums at $\epsilon_0$ -/

/-- Total survival integral $Z_n(x)$ summed over all valid self-avoiding walks of length $n$. -/
noncomputable def Z (n : ℕ) (x : ℝ) : ℝ :=
  ∑ ds ∈ validSAWs 0 n, sawSurvivalIntegral eps0 ds x

theorem Z_def (n : ℕ) (x : ℝ) :
    Z n x = ∑ ds ∈ validSAWs 0 n, sawSurvivalIntegral eps0 ds x := rfl

theorem intervalIntegrable_Z (n : ℕ) : IntervalIntegrable (Z n) volume 0 1 := by
  change IntervalIntegrable (fun x ↦ ∑ ds ∈ validSAWs 0 n, sawSurvivalIntegral eps0 ds x) volume 0 1
  rw [← Finset.sum_fn]
  exact IntervalIntegrable.sum (validSAWs 0 n) fun ds _ ↦
    (intervalIntegrable_and_nonneg_sawSurvivalIntegral eps0_nonneg ds).1

private def nbList (prev : Fin 4) : ℕ → Finset (List (Fin 4))
  | 0 => {[]}
  | n + 1 => (Finset.univ.erase (oppDir prev)).biUnion fun d ↦ (nbList d n).image (d :: ·)

private lemma mem_nbList_iff :
    ∀ (prev : Fin 4) (n : ℕ) (ds : List (Fin 4)),
      ds ∈ nbList prev n ↔ ds.length = n ∧ noBacktrackFrom prev ds
  | prev, 0, ds => by cases ds <;> simp [nbList, noBacktrackFrom]
  | prev, n + 1, ds => by
    cases ds with
    | nil => simp [nbList]
    | cons d rest =>
      simp only [nbList, Finset.mem_biUnion, Finset.mem_erase, Finset.mem_univ, and_true,
        Finset.mem_image, List.cons.injEq, List.length_cons, Nat.add_right_cancel_iff,
        noBacktrackFrom]
      constructor
      · rintro ⟨d', hd', r, hr, rfl, rfl⟩
        obtain ⟨hlen, hnb⟩ := (mem_nbList_iff d' n r).mp hr
        exact ⟨hlen, hd', hnb⟩
      · rintro ⟨hlen, hd, hnb⟩
        exact ⟨d, hd, rest, (mem_nbList_iff d n rest).mpr ⟨hlen, hnb⟩, rfl, rfl⟩

private lemma validSAWs_subset_nbList (prev : Fin 4) (n : ℕ) :
    validSAWs prev n ⊆ nbList prev n := fun ds hds ↦ by
  obtain ⟨hlen, _, hnb⟩ := (mem_validSAWs_iff prev n ds).mp hds
  exact (mem_nbList_iff prev n ds).mpr ⟨hlen, hnb⟩

private lemma card_nbList_le :
    ∀ (n : ℕ) (prev : Fin 4), (nbList prev n).card ≤ if n = 0 then 1 else 3 ^ n
  | 0, _ => by simp [nbList]
  | 1, prev => by
    simp only [nbList, Nat.one_ne_zero, ↓reduceIte, pow_one]
    calc ((Finset.univ.erase (oppDir prev)).biUnion fun d ↦ ({[]} : Finset _).image (d :: ·)).card
        ≤ ∑ _ ∈ Finset.univ.erase (oppDir prev), 1 :=
          Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le)
      _ = (Finset.univ.erase (oppDir prev)).card := by simp
      _ = 3 := by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; decide
  | n + 2, prev => by
    have hsub : (nbList prev (n + 2)).card ≤ 3 * 3 ^ (n + 1) := by
      simp only [nbList]
      calc ((Finset.univ.erase (oppDir prev)).biUnion
              fun d ↦ (nbList d (n + 1)).image (d :: ·)).card
          ≤ ∑ d ∈ Finset.univ.erase (oppDir prev), (nbList d (n + 1)).card :=
            Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le)
        _ ≤ ∑ _ ∈ Finset.univ.erase (oppDir prev), 3 ^ (n + 1) :=
            Finset.sum_le_sum fun d _ ↦ by simpa using card_nbList_le (n + 1) d
        _ = 3 * 3 ^ (n + 1) := by
            rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
              Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    simpa using hsub.trans_eq (by ring)

theorem Z_base_bounds {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    Z 0 x ≤ 1 ∧ Z 1 x ≤ 3 ∧ Z 2 x ≤ 9 := by
  have hbound : ∀ n : ℕ, Z n x ≤ ((validSAWs 0 n).card : ℝ) := fun n ↦ by
    calc Z n x ≤ ∑ _ ∈ validSAWs 0 n, (1 : ℝ) := Finset.sum_le_sum fun ds _ ↦
          sawSurvivalIntegral_le_one eps0_nonneg ds x hx
      _ = ((validSAWs 0 n).card : ℝ) := by simp
  refine ⟨?_, ?_, ?_⟩
  · have hc : (validSAWs 0 0).card ≤ 1 :=
      (Finset.card_le_card (validSAWs_subset_nbList 0 0)).trans (by simpa using card_nbList_le 0 0)
    exact (hbound 0).trans (by exact_mod_cast hc)
  · have hc : (validSAWs 0 1).card ≤ 3 :=
      (Finset.card_le_card (validSAWs_subset_nbList 0 1)).trans (by simpa using card_nbList_le 1 0)
    exact (hbound 1).trans (by exact_mod_cast hc)
  · have hc : (validSAWs 0 2).card ≤ 9 :=
      (Finset.card_le_card (validSAWs_subset_nbList 0 2)).trans (by simpa using card_nbList_le 2 0)
    exact (hbound 2).trans (by exact_mod_cast hc)


end Papers.arxiv_2101_09383
