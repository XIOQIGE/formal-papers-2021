module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akiko Fukuda, Etsuo Segawa, Sennosuke
   Watanabe, "A variant of the discrete Burgers equation derived from the correlated random walk
   and its ultradiscretization", arXiv:2104.14009 (v2), https://arxiv.org/abs/2104.14009.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.CellularAutomaton.Basic
public import Papers.arxiv_2104_14009.Ultradiscretization

import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Ultradiscrete Correlated Burgers Cellular Automata

This module formalizes Section 4 of Akiko Fukuda, Etsuo Segawa, and Sennosuke Watanabe,
*A variant of the discrete Burgers equation derived from the correlated random walk and its
ultradiscretization* (`arXiv:2104.14009v2`), working over general linearly ordered additive
commutative groups (in particular `ℤ` and `ℝ`) and realizing the evolution via the canonical
`Dynamics.twoSidedCA` cellular automaton carrier under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2104_14009.crwBurgersFlux`,
  `Papers.arxiv_2104_14009.IsCRWBurgersNormalized`,
  `Papers.arxiv_2104_14009.isCRWBurgersNormalized_of_withR`,
  `Papers.arxiv_2104_14009.isCRWBurgersNormalized_iff_flux`: parameter-eliminated udc-Burgers
  system (`\tilde{V}_j^n = V_j^n - R`) and its flux form.
* `Papers.arxiv_2104_14009.crwBurgersInitialInv`,
  `Papers.arxiv_2104_14009.crwBurgers_v_add_flux_eq_initialInv`,
  `Papers.arxiv_2104_14009.crwBurgers_v_eq_sub_flux`: local site-wise invariant
  `I_j^0 = X_j^0 + \tilde{V}_j^0` and telescoping identity `\tilde{V}_j^n = I_j^0 - X_j^n`.
* `Papers.arxiv_2104_14009.crwBurgersLocalRule`,
  `Papers.arxiv_2104_14009.crwBurgersCA`,
  `Papers.arxiv_2104_14009.crwBurgersTrajU`,
  `Papers.arxiv_2104_14009.crwBurgersTrajV`,
  `Papers.arxiv_2104_14009.isCRWBurgersNormalized_traj`,
  `Papers.arxiv_2104_14009.crwBurgersNormalized_unique`,
  `Papers.arxiv_2104_14009.continuous_crwBurgersCA_int`,
  `Papers.arxiv_2104_14009.continuous_crwBurgersCA_real`: realization of the forward evolution
  as a radius-2 two-sided cellular automaton `Dynamics.twoSidedCA 2`, continuity, and uniqueness.
* `Papers.arxiv_2104_14009.theorem_CA_literal_false`,
  `Papers.arxiv_2104_14009.theorem_CA_needs_vNeg1_nonneg`,
  `Papers.arxiv_2104_14009.theorem_CA_needs_vZero_nonneg`,
  `Papers.arxiv_2104_14009.theorem_CA`: counterexamples to the literal statement of Theorem 1
  (which omits individual nonnegativity `\tilde{V}_j^{-1} ≥ 0, \tilde{V}_j^0 ≥ 0`), sharpness of
  both nonnegativity conditions, and the sharp repaired Theorem 1.
* `Papers.arxiv_2104_14009.theorem_I`,
  `Papers.arxiv_2104_14009.corollary_CA_box`,
  `Papers.arxiv_2104_14009.corollary_CA_int`,
  `Papers.arxiv_2104_14009.corollary_CA_fuzzy`: Theorem 2, Corollary 3 (finite integer cellular
  automaton state space `{0, …, L} × {0, …, M}`), and its fuzzy real generalization
  `[0, L] × [0, M]`.

## Source correspondence

* `main.tex`, Section 4 (lines 345--367): `\eqref{udpb1}`,
  `\eqref{udpb2}`, and spatial periodicity.
* `main.tex`, Section 4 (lines 369--468): Theorem 1
  (``), `\eqref{a1}`, `\eqref{eq:thm1}`.
* `main.tex`, Section 4 (lines 471--512): `\eqref{tildeV}`,
  Theorem 2 (``), Corollary 3 (``), and fuzzy cellular automata.

## Formalization notes

* `main.tex:369-381` (Theorem 1, ``): hypothesis `\eqref{a1}` assumes only
  `0 ≤ \tilde{V}_j^{-1} + \tilde{V}_j^0 ≤ L` without individual nonnegativity
  `0 ≤ \tilde{V}_j^{-1}` and `0 ≤ \tilde{V}_j^0`, which is false even for `L = 1` with spatial
  period `N = 2` (see `theorem_CA_literal_false`). Adding `0 ≤ \tilde{V}_j^{-1}` and
  `0 ≤ \tilde{V}_j^0` yields the sharp repaired `theorem_CA`.
-/

public section

namespace Papers.arxiv_2104_14009

open Dynamics

/-! ### Normalized CRW-type ultradiscrete Burgers system and flux form -/

section NormalizedSystem

variable {α : Type*} [AddCommGroup α] [LinearOrder α]

/-- Flux `X_j^n = min(U_{j-1}^n, L - U_j^n, \tilde{V}_j^{n-1})` entering site `j` at time `n`. -/
def crwBurgersFlux (L : α) (U V : ℤ → ℤ → α) (n j : ℤ) : α :=
  min (U n (j - 1)) (min (L - U n j) (V (n - 1) j))

/-- Function-level expansion of `crwBurgersFlux`. -/
theorem crwBurgersFlux_def (L : α) (U V : ℤ → ℤ → α) :
    crwBurgersFlux L U V = fun n j ↦ min (U n (j - 1)) (min (L - U n j) (V (n - 1) j)) := by
  unfold crwBurgersFlux; rfl

/-- Pointwise evaluation of `crwBurgersFlux`. -/
@[simp, grind =]
theorem crwBurgersFlux_apply (L : α) (U V : ℤ → ℤ → α) (n j : ℤ) :
    crwBurgersFlux L U V n j = min (U n (j - 1)) (min (L - U n j) (V (n - 1) j)) := by
  rw [crwBurgersFlux_def]

/-- Parameter-eliminated CRW-type ultradiscrete Burgers equation (`\eqref{udpb1}`) for discrete
times `n ≥ 0` (evolving from initial data `U 0`, `V (-1)`, `V 0`). -/
def IsCRWBurgersNormalized (L : α) (U V : ℤ → ℤ → α) : Prop :=
  ∀ (n : ℕ) (j : ℤ),
    U ((n : ℤ) + 1) j =
      U n j + min (U n (j - 1)) (min (L - U n j) (V ((n : ℤ) - 1) j)) -
        min (U n j) (min (L - U n (j + 1)) (V ((n : ℤ) - 1) (j + 1))) ∧
    V ((n : ℤ) + 1) j =
      V n j + min (U n (j - 1)) (min (L - U n j) (V ((n : ℤ) - 1) j)) -
        min (U ((n : ℤ) + 1) (j - 1)) (min (L - U ((n : ℤ) + 1) j) (V n j))

/-- Definitional expansion of `IsCRWBurgersNormalized`. -/
theorem isCRWBurgersNormalized_def (L : α) (U V : ℤ → ℤ → α) :
    IsCRWBurgersNormalized L U V =
      (∀ (n : ℕ) (j : ℤ),
        U ((n : ℤ) + 1) j =
          U n j + min (U n (j - 1)) (min (L - U n j) (V ((n : ℤ) - 1) j)) -
            min (U n j) (min (L - U n (j + 1)) (V ((n : ℤ) - 1) (j + 1))) ∧
        V ((n : ℤ) + 1) j =
          V n j + min (U n (j - 1)) (min (L - U n j) (V ((n : ℤ) - 1) j)) -
            min (U ((n : ℤ) + 1) (j - 1)) (min (L - U ((n : ℤ) + 1) j) (V n j))) := by
  unfold IsCRWBurgersNormalized; rfl

/-- Characterization of `IsCRWBurgersNormalized`. -/
@[simp, grind =]
theorem isCRWBurgersNormalized_iff {L : α} {U V : ℤ → ℤ → α} :
    IsCRWBurgersNormalized L U V ↔
      ∀ (n : ℕ) (j : ℤ),
        U ((n : ℤ) + 1) j =
          U n j + min (U n (j - 1)) (min (L - U n j) (V ((n : ℤ) - 1) j)) -
            min (U n j) (min (L - U n (j + 1)) (V ((n : ℤ) - 1) (j + 1))) ∧
        V ((n : ℤ) + 1) j =
          V n j + min (U n (j - 1)) (min (L - U n j) (V ((n : ℤ) - 1) j)) -
            min (U ((n : ℤ) + 1) (j - 1)) (min (L - U ((n : ℤ) + 1) j) (V n j)) := by
  rw [isCRWBurgersNormalized_def]

/-- Eliminating `R` via `\tilde{V}_j^n = V_j^n - R` converts a solution of
`IsCRWUltradiscreteBurgersWithR L R U V` into a solution of `IsCRWBurgersNormalized L U \tilde{V}`.
-/
theorem isCRWBurgersNormalized_of_withR {L R : α} {U V : ℤ → ℤ → α}
    (h : IsCRWUltradiscreteBurgersWithR L R U V) :
    IsCRWBurgersNormalized L U (fun n j ↦ V n j - R) := by
  rw [isCRWBurgersNormalized_iff]
  intro n j
  have hnj := (isCRWUltradiscreteBurgersWithR_iff.mp h) (n : ℤ) j
  refine ⟨hnj.1, ?_⟩
  rw [hnj.2]
  abel

/-- Equivalence between `\eqref{udpb1}` (`IsCRWBurgersNormalized`) and its flux form
`\eqref{udpb2}` in terms of `crwBurgersFlux`. -/
theorem isCRWBurgersNormalized_iff_flux {L : α} {U V : ℤ → ℤ → α} :
    IsCRWBurgersNormalized L U V ↔
      ∀ (n : ℕ) (j : ℤ),
        U ((n : ℤ) + 1) j = U n j + crwBurgersFlux L U V n j - crwBurgersFlux L U V n (j + 1) ∧
        V ((n : ℤ) + 1) j =
          V n j + crwBurgersFlux L U V n j - crwBurgersFlux L U V ((n : ℤ) + 1) j := by
  rw [isCRWBurgersNormalized_iff]
  refine forall₂_congr fun n j ↦ ?_
  have hj : j + 1 - 1 = j := by omega
  have hn : (n : ℤ) + 1 - 1 = (n : ℤ) := by omega
  simp only [crwBurgersFlux_apply, hj, hn]

/-- Site-wise initial invariant
`I_j^0 = min(U_{j-1}^0, L - U_j^0, \tilde{V}_j^{-1}) + \tilde{V}_j^0` introduced before
Theorem 2. -/
def crwBurgersInitialInv (L : α) (U V : ℤ → ℤ → α) (j : ℤ) : α :=
  crwBurgersFlux L U V 0 j + V 0 j

/-- Function-level expansion of `crwBurgersInitialInv`. -/
theorem crwBurgersInitialInv_def (L : α) (U V : ℤ → ℤ → α) :
    crwBurgersInitialInv L U V = fun j ↦ crwBurgersFlux L U V 0 j + V 0 j := by
  unfold crwBurgersInitialInv; rfl

/-- Pointwise evaluation of `crwBurgersInitialInv`. -/
@[simp, grind =]
theorem crwBurgersInitialInv_apply (L : α) (U V : ℤ → ℤ → α) (j : ℤ) :
    crwBurgersInitialInv L U V j =
      min (U 0 (j - 1)) (min (L - U 0 j) (V (-1) j)) + V 0 j := by
  rw [crwBurgersInitialInv_def]
  dsimp only
  rw [crwBurgersFlux_apply]
  have h0 : (0 : ℤ) - 1 = -1 := by omega
  rw [h0]

/-- Conservation of `V_j^n + X_j^n = I_j^0` for all `n : ℕ` along any solution of
`\eqref{udpb1}`. -/
theorem crwBurgers_v_add_flux_eq_initialInv {L : α} {U V : ℤ → ℤ → α}
    (h : IsCRWBurgersNormalized L U V) (n : ℕ) (j : ℤ) :
    V n j + crwBurgersFlux L U V n j = crwBurgersInitialInv L U V j := by
  have hf := isCRWBurgersNormalized_iff_flux.mp h
  induction n with
  | zero =>
    rw [crwBurgersInitialInv_def]
    simp only [Nat.cast_zero, add_comm]
  | succ k ih =>
    have hV := (hf k j).2
    rw [Nat.cast_succ, hV]
    calc
      V k j + crwBurgersFlux L U V k j - crwBurgersFlux L U V ((k : ℤ) + 1) j +
          crwBurgersFlux L U V ((k : ℤ) + 1) j
          = V k j + crwBurgersFlux L U V k j := sub_add_cancel _ _
      _ = crwBurgersInitialInv L U V j := ih

/-- Explicit formula `\tilde{V}_j^n = I_j^0 - X_j^n` (`\eqref{tildeV}` and `\eqref{V=-X+I}`). -/
theorem crwBurgers_v_eq_sub_flux {L : α} {U V : ℤ → ℤ → α}
    (h : IsCRWBurgersNormalized L U V) (n : ℕ) (j : ℤ) :
    V n j = crwBurgersInitialInv L U V j - crwBurgersFlux L U V n j := by
  have hsum := crwBurgers_v_add_flux_eq_initialInv h n j
  exact eq_sub_of_add_eq hsum

/-! ### Radius-2 two-sided cellular automaton realization -/

/-- Radius-2 local rule on `α × α × α` (encoding `(U_n(j), \tilde{V}_{n-1}(j), \tilde{V}_n(j))`)
realizing one time step of `\eqref{udpb1}`. -/
def crwBurgersLocalRule (L : α) (w : Fin (2 * 2 + 1) → α × α × α) : α × α × α :=
  let u_m2 := (w 0).1
  let u_m1 := (w 1).1
  let vp_m1 := (w 1).2.1
  let u_0 := (w 2).1
  let vp_0 := (w 2).2.1
  let vc_0 := (w 2).2.2
  let u_1 := (w 3).1
  let vp_1 := (w 3).2.1
  let x_m1 := min u_m2 (min (L - u_m1) vp_m1)
  let x_0 := min u_m1 (min (L - u_0) vp_0)
  let x_1 := min u_0 (min (L - u_1) vp_1)
  let uNext_m1 := u_m1 + x_m1 - x_0
  let uNext_0 := u_0 + x_0 - x_1
  let xNext_0 := min uNext_m1 (min (L - uNext_0) vc_0)
  let vNext_0 := vc_0 + x_0 - xNext_0
  (uNext_0, vc_0, vNext_0)

/-- Definitional expansion of `crwBurgersLocalRule`. -/
theorem crwBurgersLocalRule_def (L : α) (w : Fin (2 * 2 + 1) → α × α × α) :
    crwBurgersLocalRule L w =
      let u_m2 := (w 0).1
      let u_m1 := (w 1).1
      let vp_m1 := (w 1).2.1
      let u_0 := (w 2).1
      let vp_0 := (w 2).2.1
      let vc_0 := (w 2).2.2
      let u_1 := (w 3).1
      let vp_1 := (w 3).2.1
      let x_m1 := min u_m2 (min (L - u_m1) vp_m1)
      let x_0 := min u_m1 (min (L - u_0) vp_0)
      let x_1 := min u_0 (min (L - u_1) vp_1)
      let uNext_m1 := u_m1 + x_m1 - x_0
      let uNext_0 := u_0 + x_0 - x_1
      let xNext_0 := min uNext_m1 (min (L - uNext_0) vc_0)
      let vNext_0 := vc_0 + x_0 - xNext_0
      (uNext_0, vc_0, vNext_0) := by
  unfold crwBurgersLocalRule; rfl

/-- Global two-sided radius-2 cellular automaton realizing one time step of `\eqref{udpb1}`. -/
def crwBurgersCA (L : α) : (ℤ → α × α × α) → (ℤ → α × α × α) :=
  twoSidedCA 2 (crwBurgersLocalRule L)

/-- Definitional expansion of `crwBurgersCA`. -/
theorem crwBurgersCA_def (L : α) :
    crwBurgersCA L = twoSidedCA 2 (crwBurgersLocalRule L) := by
  unfold crwBurgersCA; rfl

/-- First coordinate (`U_{n+1}`) of `crwBurgersCA L s j`. -/
@[simp]
theorem crwBurgersCA_fst (L : α) (s : ℤ → α × α × α) (j : ℤ) :
    (crwBurgersCA L s j).1 =
      (s j).1 + min (s (j - 1)).1 (min (L - (s j).1) (s j).2.1) -
        min (s j).1 (min (L - (s (j + 1)).1) (s (j + 1)).2.1) := by
  rw [crwBurgersCA_def, twoSidedCA_apply, crwBurgersLocalRule_def]
  simp only [twoSidedWindow_apply, Fin.val_one, Fin.val_two, Nat.cast_ofNat]
  have h1 : j - 2 + (1 : ℕ) = j - 1 := by omega
  have h2 : j - 2 + 2 = j := by omega
  have h3 : j - 2 + ((3 : Fin 5).1 : ℤ) = j + 1 := by omega
  rw [h1, h2, h3]

/-- Second coordinate (`\tilde{V}_n`) of `crwBurgersCA L s j`. -/
@[simp]
theorem crwBurgersCA_snd_fst (L : α) (s : ℤ → α × α × α) (j : ℤ) :
    (crwBurgersCA L s j).2.1 = (s j).2.2 := by
  rw [crwBurgersCA_def, twoSidedCA_apply, crwBurgersLocalRule_def]
  simp only [twoSidedWindow_apply, Fin.val_two, Nat.cast_ofNat]
  have h2 : j - 2 + 2 = j := by omega
  rw [h2]

/-- Third coordinate (`\tilde{V}_{n+1}`) of `crwBurgersCA L s j`. -/
@[simp]
theorem crwBurgersCA_snd_snd (L : α) (s : ℤ → α × α × α) (j : ℤ) :
    (crwBurgersCA L s j).2.2 =
      (s j).2.2 + min (s (j - 1)).1 (min (L - (s j).1) (s j).2.1) -
        min (crwBurgersCA L s (j - 1)).1 (min (L - (crwBurgersCA L s j).1) (s j).2.2) := by
  rw [crwBurgersCA_fst L s (j - 1), crwBurgersCA_fst L s j, crwBurgersCA_def, twoSidedCA_apply,
    crwBurgersLocalRule_def]
  simp only [twoSidedWindow_apply, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_ofNat]
  have h0 : j - 2 + (0 : ℕ) = j - 1 - 1 := by omega
  have h1 : j - 2 + (1 : ℕ) = j - 1 := by omega
  have h2 : j - 2 + 2 = j := by omega
  have h3 : j - 2 + ((3 : Fin 5).1 : ℤ) = j + 1 := by omega
  have hjm : j - 1 + 1 = j := by omega
  rw [h0, h1, h2, h3, hjm]

/-- Forward `U`-trajectory generated from initial data `(u0, vNeg1, v0)` by iterating
`crwBurgersCA L`. -/
def crwBurgersTrajU (L : α) (u0 vNeg1 v0 : ℤ → α) (n j : ℤ) : α :=
  match n with
  | Int.ofNat m => ((crwBurgersCA L)^[m] (fun k ↦ (u0 k, vNeg1 k, v0 k)) j).1
  | Int.negSucc _ => 0

/-- Forward `\tilde{V}`-trajectory generated from initial data `(u0, vNeg1, v0)` by iterating
`crwBurgersCA L`, with `V (-1) = vNeg1` and `V 0 = v0`. -/
def crwBurgersTrajV (L : α) (u0 vNeg1 v0 : ℤ → α) (n j : ℤ) : α :=
  match n with
  | Int.ofNat m => ((crwBurgersCA L)^[m] (fun k ↦ (u0 k, vNeg1 k, v0 k)) j).2.2
  | Int.negSucc 0 => vNeg1 j
  | Int.negSucc (_ + 1) => 0

/-- Evaluation of `crwBurgersTrajU` at `n : ℕ`. -/
@[simp]
theorem crwBurgersTrajU_nat (L : α) (u0 vNeg1 v0 : ℤ → α) (n : ℕ) (j : ℤ) :
    crwBurgersTrajU L u0 vNeg1 v0 n j =
      ((crwBurgersCA L)^[n] (fun k ↦ (u0 k, vNeg1 k, v0 k)) j).1 := by
  unfold crwBurgersTrajU; rfl

/-- Initial value of `crwBurgersTrajU` at `n = 0`. -/
@[simp]
theorem crwBurgersTrajU_zero (L : α) (u0 vNeg1 v0 : ℤ → α) (j : ℤ) :
    crwBurgersTrajU L u0 vNeg1 v0 0 j = u0 j := by
  rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, crwBurgersTrajU_nat]
  rfl

/-- Evaluation of `crwBurgersTrajV` at `n : ℕ`. -/
@[simp]
theorem crwBurgersTrajV_nat (L : α) (u0 vNeg1 v0 : ℤ → α) (n : ℕ) (j : ℤ) :
    crwBurgersTrajV L u0 vNeg1 v0 n j =
      ((crwBurgersCA L)^[n] (fun k ↦ (u0 k, vNeg1 k, v0 k)) j).2.2 := by
  unfold crwBurgersTrajV; rfl

/-- Initial value of `crwBurgersTrajV` at `n = -1`. -/
@[simp]
theorem crwBurgersTrajV_neg_one (L : α) (u0 vNeg1 v0 : ℤ → α) (j : ℤ) :
    crwBurgersTrajV L u0 vNeg1 v0 (-1) j = vNeg1 j := by
  unfold crwBurgersTrajV; rfl

/-- Initial value of `crwBurgersTrajV` at `n = 0`. -/
@[simp]
theorem crwBurgersTrajV_zero (L : α) (u0 vNeg1 v0 : ℤ → α) (j : ℤ) :
    crwBurgersTrajV L u0 vNeg1 v0 0 j = v0 j := by
  rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, crwBurgersTrajV_nat]
  rfl

private lemma crwBurgersCA_iterate_snd_fst (L : α) (u0 vNeg1 v0 : ℤ → α) (n : ℕ) (j : ℤ) :
    ((crwBurgersCA L)^[n] (fun k ↦ (u0 k, vNeg1 k, v0 k)) j).2.1 =
      crwBurgersTrajV L u0 vNeg1 v0 ((n : ℤ) - 1) j := by
  cases n with
  | zero =>
    simp
  | succ m =>
    rw [Function.iterate_succ_apply', crwBurgersCA_snd_fst]
    have hm : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by omega
    rw [hm, crwBurgersTrajV_nat]

/-- The trajectory `(crwBurgersTrajU, crwBurgersTrajV)` generated by iterating the radius-2
cellular automaton `crwBurgersCA L` solves `IsCRWBurgersNormalized L`. -/
theorem isCRWBurgersNormalized_traj (L : α) (u0 vNeg1 v0 : ℤ → α) :
    IsCRWBurgersNormalized L (crwBurgersTrajU L u0 vNeg1 v0) (crwBurgersTrajV L u0 vNeg1 v0) := by
  rw [isCRWBurgersNormalized_iff]
  intro n j
  have hstep : ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) := by omega
  rw [hstep, crwBurgersTrajU_nat, crwBurgersTrajV_nat, Function.iterate_succ_apply']
  refine ⟨?_, ?_⟩
  · rw [crwBurgersCA_fst]
    simp only [crwBurgersTrajU_nat, crwBurgersCA_iterate_snd_fst]
  · rw [crwBurgersCA_snd_snd]
    simp only [crwBurgersTrajU_nat, crwBurgersTrajV_nat, crwBurgersCA_iterate_snd_fst,
      Function.iterate_succ_apply']

/-- Uniqueness of forward trajectories: any solution `(U, V)` of `IsCRWBurgersNormalized L` agrees
for all `n : ℕ` with the iterated cellular automaton `crwBurgersCA L` started from
`(U 0, V (-1), V 0)`. -/
theorem crwBurgersNormalized_unique {L : α} {U V : ℤ → ℤ → α}
    (h : IsCRWBurgersNormalized L U V) (n : ℕ) (j : ℤ) :
    U n j = crwBurgersTrajU L (U 0) (V (-1)) (V 0) n j ∧
    V n j = crwBurgersTrajV L (U 0) (V (-1)) (V 0) n j := by
  have htraj := isCRWBurgersNormalized_iff.mp (isCRWBurgersNormalized_traj L (U 0) (V (-1)) (V 0))
  have hsol := isCRWBurgersNormalized_iff.mp h
  have hall : ∀ m : ℕ,
      (∀ i : ℤ, U m i = crwBurgersTrajU L (U 0) (V (-1)) (V 0) m i) ∧
      (∀ i : ℤ, V ((m : ℤ) - 1) i = crwBurgersTrajV L (U 0) (V (-1)) (V 0) ((m : ℤ) - 1) i) ∧
      (∀ i : ℤ, V m i = crwBurgersTrajV L (U 0) (V (-1)) (V 0) m i) := by
    intro m
    induction m with
    | zero =>
      refine ⟨fun i ↦ by simp, fun i ↦ by simp, fun i ↦ by simp⟩
    | succ k ih =>
      rcases ih with ⟨ihU, ihVprev, ihV⟩
      have hk : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by omega
      have hkm : ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) := by omega
      have hU : ∀ i : ℤ,
          U ((k + 1 : ℕ) : ℤ) i = crwBurgersTrajU L (U 0) (V (-1)) (V 0) ((k + 1 : ℕ) : ℤ) i := by
        intro i
        rw [hk, (hsol k i).1, (htraj k i).1, ihU i, ihU (i - 1), ihU (i + 1), ihVprev i,
          ihVprev (i + 1)]
      refine ⟨hU, fun i ↦ by rw [hkm]; exact ihV i, fun i ↦ ?_⟩
      rw [hk, (hsol k i).2, (htraj k i).2, ihV i, ihU (i - 1), ihU i, ihVprev i,
        ← hk, hU (i - 1), hU i]
  exact ⟨(hall n).1 j, (hall n).2.2 j⟩

/-! ### Spatial periodicity and topological properties of `crwBurgersCA` -/

/-- Spatial `N`-periodicity of a lattice configuration `f : ℤ → β`. -/
def IsSpatiallyPeriodic {β : Type*} (N : ℕ) (f : ℤ → β) : Prop :=
  ∀ j : ℤ, f (j + (N : ℤ)) = f j

/-- Definitional expansion of `IsSpatiallyPeriodic`. -/
theorem isSpatiallyPeriodic_def {β : Type*} (N : ℕ) (f : ℤ → β) :
    IsSpatiallyPeriodic N f = (∀ j : ℤ, f (j + (N : ℤ)) = f j) := by
  unfold IsSpatiallyPeriodic; rfl

/-- Characterization of `IsSpatiallyPeriodic`. -/
@[simp, grind =]
theorem isSpatiallyPeriodic_iff {β : Type*} {N : ℕ} {f : ℤ → β} :
    IsSpatiallyPeriodic N f ↔ ∀ j : ℤ, f (j + (N : ℤ)) = f j := by
  rw [isSpatiallyPeriodic_def]

/-- `crwBurgersCA L` preserves spatial `N`-periodicity in one step. -/
theorem isSpatiallyPeriodic_crwBurgersCA (L : α) {N : ℕ} {s : ℤ → α × α × α}
    (hs : IsSpatiallyPeriodic N s) :
    IsSpatiallyPeriodic N (crwBurgersCA L s) := by
  rw [isSpatiallyPeriodic_iff] at hs ⊢
  intro j
  rw [crwBurgersCA_def, twoSidedCA_apply, twoSidedCA_apply]
  congr 1
  funext k
  simp only [twoSidedWindow_apply, Nat.cast_ofNat]
  have hk : j + (N : ℤ) - 2 + (k.1 : ℤ) = j - 2 + (k.1 : ℤ) + (N : ℤ) := by omega
  rw [hk, hs]

/-- Iterating `crwBurgersCA L` preserves spatial `N`-periodicity for all `n : ℕ`. -/
theorem isSpatiallyPeriodic_crwBurgersCA_iterate (L : α) {N : ℕ} {s : ℤ → α × α × α}
    (hs : IsSpatiallyPeriodic N s) (n : ℕ) :
    IsSpatiallyPeriodic N ((crwBurgersCA L)^[n] s) := by
  induction n with
  | zero => exact hs
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact isSpatiallyPeriodic_crwBurgersCA L ih

/-- Spatial `N`-periodicity of initial data propagates to all `n : ℕ` for both `U` and `V`. -/
theorem isSpatiallyPeriodic_traj (L : α) {N : ℕ} {u0 vNeg1 v0 : ℤ → α}
    (hu0 : IsSpatiallyPeriodic N u0) (hvNeg1 : IsSpatiallyPeriodic N vNeg1)
    (hv0 : IsSpatiallyPeriodic N v0) (n : ℕ) :
    IsSpatiallyPeriodic N (crwBurgersTrajU L u0 vNeg1 v0 n) ∧
    IsSpatiallyPeriodic N (crwBurgersTrajV L u0 vNeg1 v0 n) := by
  have hs0 : IsSpatiallyPeriodic N (fun k ↦ (u0 k, vNeg1 k, v0 k)) := by
    rw [isSpatiallyPeriodic_iff] at hu0 hvNeg1 hv0 ⊢
    intro j
    simp only [hu0 j, hvNeg1 j, hv0 j]
  have hsn := isSpatiallyPeriodic_crwBurgersCA_iterate L hs0 n
  rw [isSpatiallyPeriodic_iff] at hsn
  refine ⟨?_, ?_⟩ <;> rw [isSpatiallyPeriodic_iff] <;> intro j
  · simp only [crwBurgersTrajU_nat, hsn j]
  · simp only [crwBurgersTrajV_nat, hsn j]

/-- The integer-state cellular automaton `crwBurgersCA L` on `ℤ → ℤ × ℤ × ℤ` is continuous for the
product discrete topology. -/
theorem continuous_crwBurgersCA_int (L : ℤ) : Continuous (crwBurgersCA L) := by
  rw [crwBurgersCA_def]
  exact continuous_twoSidedCA 2 (crwBurgersLocalRule L)

/-- The fuzzy real-state cellular automaton `crwBurgersCA L` on `ℤ → ℝ × ℝ × ℝ` is continuous for
the product Euclidean topology. -/
theorem continuous_crwBurgersCA_real (L : ℝ) : Continuous (crwBurgersCA L) := by
  rw [crwBurgersCA_def]
  refine continuous_twoSidedCA_of_continuous ?_
  have h_eq : crwBurgersLocalRule L = fun w : Fin (2 * 2 + 1) → ℝ × ℝ × ℝ ↦
      let u_m2 := (w 0).1
      let u_m1 := (w 1).1
      let vp_m1 := (w 1).2.1
      let u_0 := (w 2).1
      let vp_0 := (w 2).2.1
      let vc_0 := (w 2).2.2
      let u_1 := (w 3).1
      let vp_1 := (w 3).2.1
      let x_m1 := min u_m2 (min (L - u_m1) vp_m1)
      let x_0 := min u_m1 (min (L - u_0) vp_0)
      let x_1 := min u_0 (min (L - u_1) vp_1)
      let uNext_m1 := u_m1 + x_m1 - x_0
      let uNext_0 := u_0 + x_0 - x_1
      let xNext_0 := min uNext_m1 (min (L - uNext_0) vc_0)
      let vNext_0 := vc_0 + x_0 - xNext_0
      (uNext_0, vc_0, vNext_0) := by
    funext w; exact crwBurgersLocalRule_def L w
  rw [h_eq]
  fun_prop

/-- Shift equivariance of `crwBurgersCA L` for any topological ordered commutative group `α`. -/
theorem crwBurgersCA_twoSidedShift [TopologicalSpace α] (L : α) (s : ℤ → α × α × α) :
    crwBurgersCA L (twoSidedShift (α × α × α) s) =
      twoSidedShift (α × α × α) (crwBurgersCA L s) := by
  rw [crwBurgersCA_def]
  exact twoSidedCA_twoSidedShift 2 (crwBurgersLocalRule L) s

/-! ### Theorem 2, Theorem 1 (Case-1 repair + counterexamples), and Corollary 3 -/

section InvariantBounds

variable [IsOrderedAddMonoid α]

/-- Theorem 2 (``): under `0 ≤ U_j^0 ≤ L`, `0 ≤ \tilde{V}_j^{-1}`, and
`0 ≤ \tilde{V}_j^0`, any solution of `\eqref{udpb1}` over any ordered commutative group `α`
satisfies `0 ≤ U_j^n ≤ L` and `0 ≤ \tilde{V}_j^n ≤ I_j^0` for all `n : ℕ` (and in particular all
`n ≥ 1`). -/
theorem theorem_I {L : α} {U V : ℤ → ℤ → α}
    (h : IsCRWBurgersNormalized L U V)
    (hU0 : ∀ j : ℤ, 0 ≤ U 0 j ∧ U 0 j ≤ L)
    (hVm1 : ∀ j : ℤ, 0 ≤ V (-1) j)
    (hV0 : ∀ j : ℤ, 0 ≤ V 0 j) :
    ∀ (n : ℕ) (j : ℤ),
      0 ≤ U n j ∧ U n j ≤ L ∧ 0 ≤ V n j ∧ V n j ≤ crwBurgersInitialInv L U V j := by
  have hf := isCRWBurgersNormalized_iff_flux.mp h
  have hmain : ∀ n : ℕ,
      (∀ j : ℤ, 0 ≤ U n j ∧ U n j ≤ L) ∧
      (∀ j : ℤ, 0 ≤ V ((n : ℤ) - 1) j) ∧
      (∀ j : ℤ, 0 ≤ V n j) := by
    intro n
    induction n with
    | zero =>
      refine ⟨hU0, ?_, hV0⟩
      simpa using hVm1
    | succ k ih =>
      rcases ih with ⟨hUk, hVkm1, hVk⟩
      have hXk_nonneg : ∀ j : ℤ, 0 ≤ crwBurgersFlux L U V k j := by
        intro j
        rw [crwBurgersFlux_apply]
        exact le_min (hUk (j - 1)).1 (le_min (sub_nonneg.mpr (hUk j).2) (hVkm1 j))
      have hXk_le_sub : ∀ j : ℤ, crwBurgersFlux L U V k j ≤ L - U k j := by
        intro j
        rw [crwBurgersFlux_apply]
        exact (min_le_right _ _).trans (min_le_left _ _)
      have hXk_le_U : ∀ j : ℤ, crwBurgersFlux L U V k (j + 1) ≤ U k j := by
        intro j
        rw [crwBurgersFlux_apply]
        have hj : j + 1 - 1 = j := by omega
        rw [hj]
        exact min_le_left _ _
      have hUk1 : ∀ j : ℤ, 0 ≤ U ((k + 1 : ℕ) : ℤ) j ∧ U ((k + 1 : ℕ) : ℤ) j ≤ L := by
        intro j
        have hstep := (hf k j).1
        rw [Nat.cast_succ, hstep]
        refine ⟨?_, ?_⟩
        · have h1 : 0 ≤ U k j - crwBurgersFlux L U V k (j + 1) :=
            sub_nonneg.mpr (hXk_le_U j)
          have h2 : 0 ≤ crwBurgersFlux L U V k j := hXk_nonneg j
          have h3 : U k j + crwBurgersFlux L U V k j - crwBurgersFlux L U V k (j + 1) =
              crwBurgersFlux L U V k j + (U k j - crwBurgersFlux L U V k (j + 1)) := by abel
          rw [h3]
          exact add_nonneg h2 h1
        · have h1 : U k j + crwBurgersFlux L U V k j ≤ L :=
            add_le_of_le_sub_left (hXk_le_sub j)
          exact sub_le_iff_le_add.mpr (h1.trans (le_add_of_nonneg_right (hXk_nonneg (j + 1))))
      have hXk1_le_Vk : ∀ j : ℤ, crwBurgersFlux L U V ((k : ℤ) + 1) j ≤ V k j := by
        intro j
        rw [crwBurgersFlux_apply]
        have hk1 : (k : ℤ) + 1 - 1 = (k : ℤ) := by omega
        rw [hk1]
        exact (min_le_right _ _).trans (min_le_right _ _)
      have hVk1 : ∀ j : ℤ, 0 ≤ V ((k + 1 : ℕ) : ℤ) j := by
        intro j
        have hstep := (hf k j).2
        rw [Nat.cast_succ, hstep]
        have h1 : 0 ≤ V k j - crwBurgersFlux L U V ((k : ℤ) + 1) j :=
          sub_nonneg.mpr (hXk1_le_Vk j)
        have h2 : 0 ≤ crwBurgersFlux L U V k j := hXk_nonneg j
        have h3 : V k j + crwBurgersFlux L U V k j - crwBurgersFlux L U V ((k : ℤ) + 1) j =
            crwBurgersFlux L U V k j + (V k j - crwBurgersFlux L U V ((k : ℤ) + 1) j) := by abel
        rw [h3]
        exact add_nonneg h2 h1
      have hVprev : ∀ j : ℤ, 0 ≤ V (((k + 1 : ℕ) : ℤ) - 1) j := by
        intro j
        have hk1 : ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) := by omega
        rw [hk1]
        exact hVk j
      exact ⟨hUk1, hVprev, hVk1⟩
  intro n j
  rcases hmain n with ⟨hUn, hVnm1, hVn⟩
  have hXn_nonneg : 0 ≤ crwBurgersFlux L U V n j := by
    rw [crwBurgersFlux_apply]
    exact le_min (hUn (j - 1)).1 (le_min (sub_nonneg.mpr (hUn j).2) (hVnm1 j))
  have hVn_le : V n j ≤ crwBurgersInitialInv L U V j := by
    rw [crwBurgers_v_eq_sub_flux h n j]
    exact sub_le_self _ hXn_nonneg
  exact ⟨(hUn j).1, (hUn j).2, hVn j, hVn_le⟩

/-- Sharp repaired Theorem 1 (``): assuming `0 ≤ U_j^0 ≤ L`, individual
nonnegativity `0 ≤ \tilde{V}_j^{-1}` and `0 ≤ \tilde{V}_j^0`, and
`\tilde{V}_j^{-1} + \tilde{V}_j^0 ≤ L`, every solution of `\eqref{udpb1}` satisfies
`0 ≤ U_j^n ≤ L` and `0 ≤ \tilde{V}_j^n ≤ L` for all `n : ℕ`. -/
theorem theorem_CA {L : α} {U V : ℤ → ℤ → α}
    (h : IsCRWBurgersNormalized L U V)
    (hU0 : ∀ j : ℤ, 0 ≤ U 0 j ∧ U 0 j ≤ L)
    (hVm1 : ∀ j : ℤ, 0 ≤ V (-1) j)
    (hV0 : ∀ j : ℤ, 0 ≤ V 0 j)
    (hsum : ∀ j : ℤ, V (-1) j + V 0 j ≤ L) :
    ∀ (n : ℕ) (j : ℤ), 0 ≤ U n j ∧ U n j ≤ L ∧ 0 ≤ V n j ∧ V n j ≤ L := by
  intro n j
  rcases theorem_I h hU0 hVm1 hV0 n j with ⟨hU_lo, hU_hi, hV_lo, hV_I⟩
  have hI_le : crwBurgersInitialInv L U V j ≤ L := by
    rw [crwBurgersInitialInv_apply]
    have hmin : min (U 0 (j - 1)) (min (L - U 0 j) (V (-1) j)) ≤ V (-1) j :=
      (min_le_right _ _).trans (min_le_right _ _)
    exact (add_le_add_left hmin (V 0 j)).trans (hsum j)
  exact ⟨hU_lo, hU_hi, hV_lo, hV_I.trans hI_le⟩

/-- Corollary 3 (``) over any linearly ordered additive commutative group `α`: if
`M` is a uniform upper bound on `I_j^0`, then `(U_j^n, \tilde{V}_j^n) ∈ [0, L] × [0, M]` for all
`n : ℕ` and `j : ℤ`. -/
theorem corollary_CA_box {L M : α} {U V : ℤ → ℤ → α}
    (h : IsCRWBurgersNormalized L U V)
    (hU0 : ∀ j : ℤ, 0 ≤ U 0 j ∧ U 0 j ≤ L)
    (hVm1 : ∀ j : ℤ, 0 ≤ V (-1) j)
    (hV0 : ∀ j : ℤ, 0 ≤ V 0 j)
    (hM : ∀ j : ℤ, crwBurgersInitialInv L U V j ≤ M) :
    ∀ (n : ℕ) (j : ℤ), U n j ∈ Set.Icc 0 L ∧ V n j ∈ Set.Icc 0 M := by
  intro n j
  rcases theorem_I h hU0 hVm1 hV0 n j with ⟨hU_lo, hU_hi, hV_lo, hV_I⟩
  exact ⟨⟨hU_lo, hU_hi⟩, ⟨hV_lo, hV_I.trans (hM j)⟩⟩

end InvariantBounds

end NormalizedSystem

/-- Integer-valued Corollary 3 (``): for integer `L, M : ℤ` bounding `U_j^0` and
`I_j^0`, `(U_j^n, \tilde{V}_j^n)` stays in the finite discrete product box
`{0, …, L} × {0, …, M}` for all `n : ℕ` and `j : ℤ`. -/
theorem corollary_CA_int {L M : ℤ} {U V : ℤ → ℤ → ℤ}
    (h : IsCRWBurgersNormalized L U V)
    (hU0 : ∀ j : ℤ, 0 ≤ U 0 j ∧ U 0 j ≤ L)
    (hVm1 : ∀ j : ℤ, 0 ≤ V (-1) j)
    (hV0 : ∀ j : ℤ, 0 ≤ V 0 j)
    (hM : ∀ j : ℤ, crwBurgersInitialInv L U V j ≤ M) :
    (Set.Icc (0 : ℤ) L ×ˢ Set.Icc (0 : ℤ) M).Finite ∧
      ∀ (n : ℕ) (j : ℤ), (U n j, V n j) ∈ Set.Icc (0 : ℤ) L ×ˢ Set.Icc (0 : ℤ) M := by
  refine ⟨(Set.finite_Icc 0 L).prod (Set.finite_Icc 0 M), fun n j ↦ ?_⟩
  exact corollary_CA_box h hU0 hVm1 hV0 hM n j

/-- Fuzzy real-valued Corollary 3 (`main.tex:505-512`): for real `L, M : ℝ`, the continuous
cellular automaton `crwBurgersCA L` keeps `(U_j^n, \tilde{V}_j^n)` inside the compact fuzzy state
space `[0, L] × [0, M] ⊂ ℝ × ℝ` for all `n : ℕ` and `j : ℤ`. -/
theorem corollary_CA_fuzzy {L M : ℝ} {U V : ℤ → ℤ → ℝ}
    (h : IsCRWBurgersNormalized L U V)
    (hU0 : ∀ j : ℤ, 0 ≤ U 0 j ∧ U 0 j ≤ L)
    (hVm1 : ∀ j : ℤ, 0 ≤ V (-1) j)
    (hV0 : ∀ j : ℤ, 0 ≤ V 0 j)
    (hM : ∀ j : ℤ, crwBurgersInitialInv L U V j ≤ M) :
    Continuous (crwBurgersCA L) ∧
      ∀ (n : ℕ) (j : ℤ), (U n j, V n j) ∈ Set.Icc (0 : ℝ) L ×ˢ Set.Icc (0 : ℝ) M :=
  ⟨continuous_crwBurgersCA_real L, fun n j ↦ corollary_CA_box h hU0 hVm1 hV0 hM n j⟩

/-! ### Counterexamples to the literal statement of Theorem 1 (``) -/

private lemma isSpatiallyPeriodic_two_ite (a b : ℤ) :
    IsSpatiallyPeriodic 2 (fun j : ℤ ↦ if j % 2 = 0 then a else b) := by
  rw [isSpatiallyPeriodic_iff]
  intro j
  simp

/-- Disproof of the literal statement of Theorem 1 (`main.tex:369-381`): at `L = 1` with spatial
period `N = 2`, there exist `U, V : ℤ → ℤ → ℤ` satisfying `IsCRWBurgersNormalized 1 U V`,
`2`-periodicity for every `n : ℕ`, `0 ≤ U 0 j ≤ 1`, and `0 ≤ V (-1) j + V 0 j ≤ 1` for all `j`,
yet at `n = 1` all four conclusions of `\eqref{eq:thm1}` fail simultaneously
(`U 1 0 = 3 > 1`, `U 1 1 = -2 < 0`, `V 1 0 = 2 > 1`, `V 1 1 = -2 < 0`). -/
theorem theorem_CA_literal_false :
    ∃ (U V : ℤ → ℤ → ℤ),
      IsCRWBurgersNormalized (1 : ℤ) U V ∧
      (∀ n : ℕ, IsSpatiallyPeriodic 2 (U n) ∧ IsSpatiallyPeriodic 2 (V n)) ∧
      IsSpatiallyPeriodic 2 (V (-1)) ∧
      (∀ j : ℤ, 0 ≤ U 0 j ∧ U 0 j ≤ 1) ∧
      (∀ j : ℤ, 0 ≤ V (-1) j + V 0 j ∧ V (-1) j + V 0 j ≤ 1) ∧
      U 1 0 = 3 ∧ U 1 1 = -2 ∧ V 1 0 = 2 ∧ V 1 1 = -2 := by
  let u0 : ℤ → ℤ := fun j ↦ if j % 2 = 0 then 1 else 0
  let vNeg1 : ℤ → ℤ := fun j ↦ if j % 2 = 0 then 0 else -2
  let v0 : ℤ → ℤ := fun j ↦ if j % 2 = 0 then 0 else 2
  let U := crwBurgersTrajU (1 : ℤ) u0 vNeg1 v0
  let V := crwBurgersTrajV (1 : ℤ) u0 vNeg1 v0
  refine ⟨U, V, isCRWBurgersNormalized_traj 1 u0 vNeg1 v0,
    fun n ↦ isSpatiallyPeriodic_traj 1 (isSpatiallyPeriodic_two_ite 1 0)
      (isSpatiallyPeriodic_two_ite 0 (-2)) (isSpatiallyPeriodic_two_ite 0 2) n,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isSpatiallyPeriodic_iff]; intro j
    simp only [V, crwBurgersTrajV_neg_one]
    exact isSpatiallyPeriodic_iff.mp (isSpatiallyPeriodic_two_ite 0 (-2)) j
  · intro j
    simp only [U, crwBurgersTrajU_zero, u0]
    split_ifs <;> omega
  · intro j
    simp only [V, crwBurgersTrajV_neg_one, crwBurgersTrajV_zero, vNeg1, v0]
    split_ifs <;> omega
  · dsimp only [U]
    rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl, crwBurgersTrajU_nat]
    simp [u0, vNeg1, v0]
  · dsimp only [U]
    rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl, crwBurgersTrajU_nat]
    simp [u0, vNeg1, v0]
  · dsimp only [V]
    rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl, crwBurgersTrajV_nat]
    simp [u0, vNeg1, v0]
  · dsimp only [V]
    rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl, crwBurgersTrajV_nat]
    simp [u0, vNeg1, v0]

/-- Sharpness of `0 ≤ \tilde{V}_j^{-1}` in `theorem_CA`: even when `0 ≤ U_j^0 ≤ 1`,
`0 ≤ \tilde{V}_j^0`, and `0 ≤ \tilde{V}_j^{-1} + \tilde{V}_j^0 ≤ 1` hold for all `j` with period
`N = 2`, dropping `0 ≤ \tilde{V}_j^{-1}` breaks `0 ≤ U_j^1 ≤ 1`. -/
theorem theorem_CA_needs_vNeg1_nonneg :
    ∃ (U V : ℤ → ℤ → ℤ),
      IsCRWBurgersNormalized (1 : ℤ) U V ∧
      (∀ n : ℕ, IsSpatiallyPeriodic 2 (U n) ∧ IsSpatiallyPeriodic 2 (V n)) ∧
      (∀ j : ℤ, 0 ≤ U 0 j ∧ U 0 j ≤ 1) ∧
      (∀ j : ℤ, 0 ≤ V 0 j) ∧
      (∀ j : ℤ, 0 ≤ V (-1) j + V 0 j ∧ V (-1) j + V 0 j ≤ 1) ∧
      U 1 0 < 0 := by
  let u0 : ℤ → ℤ := fun _ ↦ 0
  let vNeg1 : ℤ → ℤ := fun j ↦ if j % 2 = 0 then -1 else 0
  let v0 : ℤ → ℤ := fun j ↦ if j % 2 = 0 then 1 else 0
  let U := crwBurgersTrajU (1 : ℤ) u0 vNeg1 v0
  let V := crwBurgersTrajV (1 : ℤ) u0 vNeg1 v0
  refine ⟨U, V, isCRWBurgersNormalized_traj 1 u0 vNeg1 v0,
    fun n ↦ isSpatiallyPeriodic_traj 1 (by rw [isSpatiallyPeriodic_iff]; intro j; rfl)
      (isSpatiallyPeriodic_two_ite (-1) 0) (isSpatiallyPeriodic_two_ite 1 0) n,
    ?_, ?_, ?_, ?_⟩
  · intro j; simp [U, u0]
  · intro j; simp only [V, crwBurgersTrajV_zero, v0]; split_ifs <;> omega
  · intro j; simp only [V, crwBurgersTrajV_neg_one, crwBurgersTrajV_zero, vNeg1, v0]
    split_ifs <;> omega
  · dsimp only [U]
    rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl, crwBurgersTrajU_nat]
    simp [u0, vNeg1, v0]

/-- Sharpness of `0 ≤ \tilde{V}_j^0` in `theorem_CA`: even when `0 ≤ U_j^0 ≤ 1`,
`0 ≤ \tilde{V}_j^{-1}`, and `0 ≤ \tilde{V}_j^{-1} + \tilde{V}_j^0 ≤ 1` hold for all `j` with
period `N = 2`, dropping `0 ≤ \tilde{V}_j^0` breaks `0 ≤ U_j^2 ≤ 1`. -/
theorem theorem_CA_needs_vZero_nonneg :
    ∃ (U V : ℤ → ℤ → ℤ),
      IsCRWBurgersNormalized (1 : ℤ) U V ∧
      (∀ n : ℕ, IsSpatiallyPeriodic 2 (U n) ∧ IsSpatiallyPeriodic 2 (V n)) ∧
      (∀ j : ℤ, 0 ≤ U 0 j ∧ U 0 j ≤ 1) ∧
      (∀ j : ℤ, 0 ≤ V (-1) j) ∧
      (∀ j : ℤ, 0 ≤ V (-1) j + V 0 j ∧ V (-1) j + V 0 j ≤ 1) ∧
      U 2 0 < 0 := by
  let u0 : ℤ → ℤ := fun _ ↦ 0
  let vNeg1 : ℤ → ℤ := fun j ↦ if j % 2 = 0 then 2 else 0
  let v0 : ℤ → ℤ := fun j ↦ if j % 2 = 0 then -1 else 0
  let U := crwBurgersTrajU (1 : ℤ) u0 vNeg1 v0
  let V := crwBurgersTrajV (1 : ℤ) u0 vNeg1 v0
  refine ⟨U, V, isCRWBurgersNormalized_traj 1 u0 vNeg1 v0,
    fun n ↦ isSpatiallyPeriodic_traj 1 (by rw [isSpatiallyPeriodic_iff]; intro j; rfl)
      (isSpatiallyPeriodic_two_ite 2 0) (isSpatiallyPeriodic_two_ite (-1) 0) n,
    ?_, ?_, ?_, ?_⟩
  · intro j; simp [U, u0]
  · intro j; simp only [V, crwBurgersTrajV_neg_one, vNeg1]; split_ifs <;> omega
  · intro j; simp only [V, crwBurgersTrajV_neg_one, crwBurgersTrajV_zero, vNeg1, v0]
    split_ifs <;> omega
  · dsimp only [U]
    rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, crwBurgersTrajU_nat]
    simp [Function.iterate_succ_apply', u0, vNeg1, v0]

/-! ### Non-vacuity witness on a genuinely evolving 3-periodic cellular automaton -/

/-- Non-vacuity witness: at `L = 2` with spatial period `N = 3`, there exists a genuinely
time-varying solution `(U, V)` satisfying all hypotheses of `theorem_CA`, `theorem_I`, and
`corollary_CA_int` with `U 1 1 ≠ U 0 1` and `V 1 2 ≠ V 0 2`. -/
theorem exists_nontrivial_crwBurgers_CA :
    ∃ (U V : ℤ → ℤ → ℤ),
      IsCRWBurgersNormalized (2 : ℤ) U V ∧
      (∀ n : ℕ, IsSpatiallyPeriodic 3 (U n) ∧ IsSpatiallyPeriodic 3 (V n)) ∧
      (∀ j : ℤ, 0 ≤ U 0 j ∧ U 0 j ≤ 2) ∧
      (∀ j : ℤ, 0 ≤ V (-1) j) ∧
      (∀ j : ℤ, 0 ≤ V 0 j) ∧
      (∀ j : ℤ, V (-1) j + V 0 j ≤ 2) ∧
      U 1 1 ≠ U 0 1 ∧ V 1 2 ≠ V 0 2 := by
  let u0 : ℤ → ℤ := fun j ↦ if j % 3 = 0 then 2 else 0
  let vNeg1 : ℤ → ℤ := fun _ ↦ 1
  let v0 : ℤ → ℤ := fun _ ↦ 1
  let U := crwBurgersTrajU (2 : ℤ) u0 vNeg1 v0
  let V := crwBurgersTrajV (2 : ℤ) u0 vNeg1 v0
  have hu0_per : IsSpatiallyPeriodic 3 u0 := by
    rw [isSpatiallyPeriodic_iff]; intro j; simp [u0]
  have hvNeg1_per : IsSpatiallyPeriodic 3 vNeg1 := by rw [isSpatiallyPeriodic_iff]; intro j; rfl
  have hv0_per : IsSpatiallyPeriodic 3 v0 := by rw [isSpatiallyPeriodic_iff]; intro j; rfl
  refine ⟨U, V, isCRWBurgersNormalized_traj 2 u0 vNeg1 v0,
    fun n ↦ isSpatiallyPeriodic_traj 2 hu0_per hvNeg1_per hv0_per n, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j; simp only [U, crwBurgersTrajU_zero, u0]; split_ifs <;> omega
  · intro j; simp [V, vNeg1]
  · intro j; simp [V, v0]
  · intro j; simp [V, vNeg1, v0]
  · dsimp only [U]
    rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl, crwBurgersTrajU_nat, crwBurgersTrajU_zero]
    simp [u0, vNeg1, v0]
  · dsimp only [V]
    rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl, crwBurgersTrajV_nat, crwBurgersTrajV_zero]
    simp [u0, vNeg1, v0]

end Papers.arxiv_2104_14009
