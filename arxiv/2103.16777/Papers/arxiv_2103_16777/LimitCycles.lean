module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shousuke Ohmori, Yoshihiro Yamazaki, "A
   simple model for ultradiscrete Hopf bifurcation", arXiv:2103.16777 (v1),
   https://arxiv.org/abs/2103.16777. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_16777.Model
public import PaperLib.Dynamics.DifferenceEquation.Stability
public import Mathlib.Dynamics.PeriodicPts.Defs

import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Supercritical Limit Cycles and Basin Dichotomy for `0 < B`

This module formalizes under standard Lean axioms the supercritical regime `0 < B` of Section 2
Case (ii) of Shousuke Ohmori and Yoshihiro Yamazaki, *"A simple model for ultradiscrete Hopf
bifurcation"* (`arXiv:2103.16777v1`).

## Main declarations

* **The two 7-periodic limit cycles**: `cycleCPt` ($\mathcal{C}$), `cycleCsPt` ($\mathcal{C}_s$),
  `cycleCSet`, `cycleCsSet`, exact one-step transitions (`ultradiscreteHopfStep_cycleCPt`,
  `ultradiscreteHopfStep_cycleCsPt`), closed-form $n$-step orbits
  (`ultradiscreteHopfOrbit_cycleCPt`, `ultradiscreteHopfOrbit_cycleCsPt`), injectivity, minimal
  period `7` (`minimalPeriod_cycleCPt`, `minimalPeriod_cycleCsPt`), clockwise orientation around
  `fixedPtI B` (`cycleCPt_clockwise`, `cycleCsPt_clockwise`), mutual disjointness
  (`disjoint_cycleCSet_cycleCsSet`), and forward invariance.
* **Instability of `fixedPtI B = (B, -B)` and universal hitting of `lineB B`**: every trajectory
  starting at `p ≠ fixedPtI B` leaves `regionI`, enters `regionII`, and hits `lineB B = {(x, B)}`
  in positive time (`exists_mem_lineB_of_ne_fixedPtI`), proving that `fixedPtI B` is not
  Lyapunov stable (`not_isDiscreteLyapunovStable_fixedPtI_of_pos`).
* **Exact return map and basin dichotomy on `lineB B`**: absorption predicates `AbsorbsToC` and
  `AbsorbsToCs`, mutual exclusivity (`not_absorbsToC_and_absorbsToCs`), the six-branch return map
  along `lineB B`, and the complete `↔` partition of `lineB B` into the basin of $\mathcal{C}$
  (`absorbsToC_of_Ioo_zero_B`, `absorbsToC_of_lineB_ne`, `absorbsToC_lineB_iff`) and the two
  exceptional points `(B / 15, B)` and `(17 * B / 15, B)` absorbed into $\mathcal{C}_s$
  (`absorbsToCs_of_lineB_exceptional`, `absorbsToCs_lineB_iff`).
* **Global absorption dichotomy, periodic-orbit uniqueness, and stability separation**:
  `global_absorption_dichotomy_of_pos`, `periodicPt_mem_fixedPtI_or_cycles`, local
  seven-step dead-beat superattraction onto $\mathcal{C}$ (`local_superattraction_cycleC`),
  instability of $\mathcal{C}_s$ under arbitrarily small perturbations along `lineB B`
  (`cycleCs_unstable_perturbation`), and explicit `B = 1` witnesses
  (`limitCycles_unit_witnesses`).

## Source correspondence

- Source preprint: Shousuke Ohmori and Yoshihiro Yamazaki, *A simple model for ultradiscrete Hopf
  bifurcation*, `arXiv:2103.16777v1` (2021), Section 2 Case (ii) and Fig. 5(a)–(b).
- Unstable fixed point $\bar{x}_I = (B, -B)$ and hitting of $l_B$:
  `exists_mem_lineB_of_ne_fixedPtI`, `not_isDiscreteLyapunovStable_fixedPtI_of_pos`.
- Seven-point clockwise limit cycles $\mathcal{C}$ and $\mathcal{C}_s$: `cycleCPt`, `cycleCsPt`,
  `cycleCSet`, `cycleCsSet`, `minimalPeriod_cycleCPt`, `minimalPeriod_cycleCsPt`,
  `cycleCPt_clockwise`, `cycleCsPt_clockwise`, `disjoint_cycleCSet_cycleCsSet`.
- Return map on $l_B$, exact basins of $\mathcal{C}$ and $\mathcal{C}_s$, global dichotomy, and
  uniqueness of periodic orbits: `AbsorbsToC`, `AbsorbsToCs`, `absorbsToC_of_Ioo_zero_B`,
  `absorbsToC_of_lineB_ne`, `absorbsToC_lineB_iff`, `absorbsToCs_of_lineB_exceptional`,
  `absorbsToCs_lineB_iff`, `global_absorption_dichotomy_of_pos`,
  `periodicPt_mem_fixedPtI_or_cycles`.
- Stability of $\mathcal{C}$, instability of $\mathcal{C}_s$, and $B = 1$ trajectories:
  `local_superattraction_cycleC`, `cycleCs_unstable_perturbation`, `limitCycles_unit_witnesses`.

## Formalization notes

- Section 2 (`20210331_arXiv.tex:562–567`): in Case (ii) (`0 < B`), the preprint states
  informally that every trajectory hits `lineB B`; because the fixed point `fixedPtI B = (B, -B)`
  remains off `lineB B` for all `n`, hitting `lineB B` holds precisely for `p ≠ fixedPtI B`
  (`exists_mem_lineB_of_ne_fixedPtI`, `exists_pos_mem_lineB_of_ne_fixedPtI`,
  `exists_mem_lineB_iff_of_pos`).
-/

public section

namespace Papers.arxiv_2103_16777

/-! ### 1. The Two Seven-Point Limit Cycles -/

section SevenPointCycles

/-- Vertices `0..6` of the outer seven-point limit cycle in clockwise order for parameter
`B : ℝ`. -/
@[nolint defsWithUnderscore]
def cycleCPt (B : ℝ) : Fin 7 → ℝ × ℝ
  | 0 => (B, B)
  | 1 => (3 * B, -B)
  | 2 => (5 * B, -5 * B)
  | 3 => (5 * B, -9 * B)
  | 4 => (B, -9 * B)
  | 5 => (-7 * B, -B)
  | 6 => (-B, B)

/-- Explicit defining equation for `cycleCPt`. -/
theorem cycleCPt_def (B : ℝ) (i : Fin 7) :
    cycleCPt B i = match i with
      | 0 => (B, B)
      | 1 => (3 * B, -B)
      | 2 => (5 * B, -5 * B)
      | 3 => (5 * B, -9 * B)
      | 4 => (B, -9 * B)
      | 5 => (-7 * B, -B)
      | 6 => (-B, B) := by
  fin_cases i <;> rfl

/-- Evaluation of `cycleCPt B` at index `0`. -/
@[simp, grind =]
theorem cycleCPt_zero (B : ℝ) : cycleCPt B 0 = (B, B) := by rfl

/-- Evaluation of `cycleCPt B` at index `1`. -/
@[simp, grind =]
theorem cycleCPt_one (B : ℝ) : cycleCPt B 1 = (3 * B, -B) := by rfl

/-- Evaluation of `cycleCPt B` at index `2`. -/
@[simp, grind =]
theorem cycleCPt_two (B : ℝ) : cycleCPt B 2 = (5 * B, -5 * B) := by rfl

/-- Evaluation of `cycleCPt B` at index `3`. -/
@[simp, grind =]
theorem cycleCPt_three (B : ℝ) : cycleCPt B 3 = (5 * B, -9 * B) := by rfl

/-- Evaluation of `cycleCPt B` at index `4`. -/
@[simp, grind =]
theorem cycleCPt_four (B : ℝ) : cycleCPt B 4 = (B, -9 * B) := by rfl

/-- Evaluation of `cycleCPt B` at index `5`. -/
@[simp, grind =]
theorem cycleCPt_five (B : ℝ) : cycleCPt B 5 = (-7 * B, -B) := by rfl

/-- Evaluation of `cycleCPt B` at index `6`. -/
@[simp, grind =]
theorem cycleCPt_six (B : ℝ) : cycleCPt B 6 = (-B, B) := by rfl

/-- Vertices `0..6` of the inner seven-point limit cycle in clockwise order for parameter
`B : ℝ`. -/
@[nolint defsWithUnderscore]
noncomputable def cycleCsPt (B : ℝ) : Fin 7 → ℝ × ℝ
  | 0 => (B / 15, B)
  | 1 => (17 * B / 15, 13 * B / 15)
  | 2 => (47 * B / 15, -19 * B / 15)
  | 3 => (5 * B, -79 * B / 15)
  | 4 => (71 * B / 15, -9 * B)
  | 5 => (7 * B / 15, -127 * B / 15)
  | 6 => (-113 * B / 15, B / 15)

/-- Explicit defining equation for `cycleCsPt`. -/
theorem cycleCsPt_def (B : ℝ) (i : Fin 7) :
    cycleCsPt B i = match i with
      | 0 => (B / 15, B)
      | 1 => (17 * B / 15, 13 * B / 15)
      | 2 => (47 * B / 15, -19 * B / 15)
      | 3 => (5 * B, -79 * B / 15)
      | 4 => (71 * B / 15, -9 * B)
      | 5 => (7 * B / 15, -127 * B / 15)
      | 6 => (-113 * B / 15, B / 15) := by
  fin_cases i <;> rfl

/-- Evaluation of `cycleCsPt B` at index `0`. -/
@[simp, grind =]
theorem cycleCsPt_zero (B : ℝ) : cycleCsPt B 0 = (B / 15, B) := by rfl

/-- Evaluation of `cycleCsPt B` at index `1`. -/
@[simp, grind =]
theorem cycleCsPt_one (B : ℝ) : cycleCsPt B 1 = (17 * B / 15, 13 * B / 15) := by rfl

/-- Evaluation of `cycleCsPt B` at index `2`. -/
@[simp, grind =]
theorem cycleCsPt_two (B : ℝ) : cycleCsPt B 2 = (47 * B / 15, -19 * B / 15) := by rfl

/-- Evaluation of `cycleCsPt B` at index `3`. -/
@[simp, grind =]
theorem cycleCsPt_three (B : ℝ) : cycleCsPt B 3 = (5 * B, -79 * B / 15) := by rfl

/-- Evaluation of `cycleCsPt B` at index `4`. -/
@[simp, grind =]
theorem cycleCsPt_four (B : ℝ) : cycleCsPt B 4 = (71 * B / 15, -9 * B) := by rfl

/-- Evaluation of `cycleCsPt B` at index `5`. -/
@[simp, grind =]
theorem cycleCsPt_five (B : ℝ) : cycleCsPt B 5 = (7 * B / 15, -127 * B / 15) := by rfl

/-- Evaluation of `cycleCsPt B` at index `6`. -/
@[simp, grind =]
theorem cycleCsPt_six (B : ℝ) : cycleCsPt B 6 = (-113 * B / 15, B / 15) := by rfl

/-- Underlying planar point set of the outer seven-point limit cycle for parameter `B : ℝ`. -/
@[expose, nolint defsWithUnderscore]
def cycleCSet (B : ℝ) : Set (ℝ × ℝ) := Set.range (cycleCPt B)

/-- Explicit defining equation for `cycleCSet`. -/
theorem cycleCSet_def (B : ℝ) : cycleCSet B = Set.range (cycleCPt B) := by rfl

/-- Membership characterization for `cycleCSet`. -/
@[simp, grind =]
theorem mem_cycleCSet_iff {B : ℝ} {p : ℝ × ℝ} :
    p ∈ cycleCSet B ↔ ∃ i : Fin 7, cycleCPt B i = p := by exact Iff.rfl

/-- Underlying planar point set of the inner seven-point limit cycle for parameter `B : ℝ`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def cycleCsSet (B : ℝ) : Set (ℝ × ℝ) := Set.range (cycleCsPt B)

/-- Explicit defining equation for `cycleCsSet`. -/
theorem cycleCsSet_def (B : ℝ) : cycleCsSet B = Set.range (cycleCsPt B) := by rfl

/-- Membership characterization for `cycleCsSet`. -/
@[simp, grind =]
theorem mem_cycleCsSet_iff {B : ℝ} {p : ℝ × ℝ} :
    p ∈ cycleCsSet B ↔ ∃ i : Fin 7, cycleCsPt B i = p := by exact Iff.rfl

private lemma step_of_pos {B x y : ℝ} (hx : 0 < x) :
    ultradiscreteHopfStep B (x, y) = (2 * x + y, -2 * x + B) := by
  rw [ultradiscreteHopfStep_eq_regionIAffine (mem_regionI_iff.mpr hx), regionIAffine_apply]

private lemma step_of_nonpos {B x y : ℝ} (hx : x ≤ 0) :
    ultradiscreteHopfStep B (x, y) = (y, B) := by
  rw [ultradiscreteHopfStep_eq_regionIIAffine (mem_regionII_iff.mpr hx), regionIIAffine_apply]

/-- For `0 < B`, one step of `ultradiscreteHopfStep B` advances `cycleCPt B i` to
`cycleCPt B (i + 1)`. -/
theorem ultradiscreteHopfStep_cycleCPt {B : ℝ} (hB : 0 < B) :
    ∀ i : Fin 7, ultradiscreteHopfStep B (cycleCPt B i) = cycleCPt B (i + 1) := by
  intro i
  fin_cases i
  · change ultradiscreteHopfStep B (B, B) = (3 * B, -B)
    rw [step_of_pos hB]; ext <;> ring
  · change ultradiscreteHopfStep B (3 * B, -B) = (5 * B, -5 * B)
    rw [step_of_pos (by linarith)]; ext <;> ring
  · change ultradiscreteHopfStep B (5 * B, -5 * B) = (5 * B, -9 * B)
    rw [step_of_pos (by linarith)]; ext <;> ring
  · change ultradiscreteHopfStep B (5 * B, -9 * B) = (B, -9 * B)
    rw [step_of_pos (by linarith)]; ext <;> ring
  · change ultradiscreteHopfStep B (B, -9 * B) = (-7 * B, -B)
    rw [step_of_pos hB]; ext <;> ring
  · change ultradiscreteHopfStep B (-7 * B, -B) = (-B, B)
    rw [step_of_nonpos (by linarith)]
  · change ultradiscreteHopfStep B (-B, B) = (B, B)
    rw [step_of_nonpos (by linarith)]

/-- For `0 < B`, one step of `ultradiscreteHopfStep B` advances `cycleCsPt B i` to
`cycleCsPt B (i + 1)`. -/
theorem ultradiscreteHopfStep_cycleCsPt {B : ℝ} (hB : 0 < B) :
    ∀ i : Fin 7, ultradiscreteHopfStep B (cycleCsPt B i) = cycleCsPt B (i + 1) := by
  intro i
  fin_cases i
  · change ultradiscreteHopfStep B (B / 15, B) = (17 * B / 15, 13 * B / 15)
    rw [step_of_pos (by linarith)]; ext <;> ring
  · change ultradiscreteHopfStep B (17 * B / 15, 13 * B / 15) = (47 * B / 15, -19 * B / 15)
    rw [step_of_pos (by linarith)]; ext <;> ring
  · change ultradiscreteHopfStep B (47 * B / 15, -19 * B / 15) = (5 * B, -79 * B / 15)
    rw [step_of_pos (by linarith)]; ext <;> ring
  · change ultradiscreteHopfStep B (5 * B, -79 * B / 15) = (71 * B / 15, -9 * B)
    rw [step_of_pos (by linarith)]; ext <;> ring
  · change ultradiscreteHopfStep B (71 * B / 15, -9 * B) = (7 * B / 15, -127 * B / 15)
    rw [step_of_pos (by linarith)]; ext <;> ring
  · change ultradiscreteHopfStep B (7 * B / 15, -127 * B / 15) = (-113 * B / 15, B / 15)
    rw [step_of_pos (by linarith)]; ext <;> ring
  · change ultradiscreteHopfStep B (-113 * B / 15, B / 15) = (B / 15, B)
    rw [step_of_nonpos (by linarith)]

/-- Closed-form `n`-step orbit formula along the outer seven-cycle `cycleCPt B` for `0 < B`. -/
theorem ultradiscreteHopfOrbit_cycleCPt {B : ℝ} (hB : 0 < B) :
    ∀ (i : Fin 7) (n : ℕ),
      ultradiscreteHopfOrbit B (cycleCPt B i) n =
        cycleCPt B ⟨(i.1 + n) % 7, Nat.mod_lt _ (by decide)⟩ := by
  intro i n
  induction n with
  | zero =>
    rw [ultradiscreteHopfOrbit_zero]
    congr 1
    exact Fin.ext (Nat.mod_eq_of_lt i.2).symm
  | succ n ih =>
    rw [ultradiscreteHopfOrbit_succ, ih, ultradiscreteHopfStep_cycleCPt hB]
    congr 1
    apply Fin.ext
    change ((i.1 + n) % 7 + 1) % 7 = (i.1 + (n + 1)) % 7
    omega

/-- Closed-form `n`-step orbit formula along the inner seven-cycle `cycleCsPt B` for `0 < B`. -/
theorem ultradiscreteHopfOrbit_cycleCsPt {B : ℝ} (hB : 0 < B) :
    ∀ (i : Fin 7) (n : ℕ),
      ultradiscreteHopfOrbit B (cycleCsPt B i) n =
        cycleCsPt B ⟨(i.1 + n) % 7, Nat.mod_lt _ (by decide)⟩ := by
  intro i n
  induction n with
  | zero =>
    rw [ultradiscreteHopfOrbit_zero]
    congr 1
    exact Fin.ext (Nat.mod_eq_of_lt i.2).symm
  | succ n ih =>
    rw [ultradiscreteHopfOrbit_succ, ih, ultradiscreteHopfStep_cycleCsPt hB]
    congr 1
    apply Fin.ext
    change ((i.1 + n) % 7 + 1) % 7 = (i.1 + (n + 1)) % 7
    omega

/-- For `0 < B`, all seven vertices of `cycleCPt B` are pairwise distinct. -/
theorem cycleCPt_injective {B : ℝ} (hB : 0 < B) : Function.Injective (cycleCPt B) := by
  intro i j
  fin_cases i <;> fin_cases j <;> intro hij <;> first
    | rfl
    | (dsimp [cycleCPt] at hij
       rcases Prod.ext_iff.mp hij with ⟨h1, h2⟩
       linarith)

/-- For `0 < B`, all seven vertices of `cycleCsPt B` are pairwise distinct. -/
theorem cycleCsPt_injective {B : ℝ} (hB : 0 < B) : Function.Injective (cycleCsPt B) := by
  intro i j
  fin_cases i <;> fin_cases j <;> intro hij <;> first
    | rfl
    | (dsimp [cycleCsPt] at hij
       rcases Prod.ext_iff.mp hij with ⟨h1, h2⟩
       linarith)

/-- For `0 < B`, every vertex `cycleCPt B i` has minimal period `7` under
`ultradiscreteHopfStep B`. -/
theorem minimalPeriod_cycleCPt {B : ℝ} (hB : 0 < B) :
    ∀ i : Fin 7, Function.minimalPeriod (ultradiscreteHopfStep B) (cycleCPt B i) = 7 := by
  intro i
  have h7 : Function.IsPeriodicPt (ultradiscreteHopfStep B) 7 (cycleCPt B i) := by
    change ultradiscreteHopfOrbit B (cycleCPt B i) 7 = cycleCPt B i
    rw [ultradiscreteHopfOrbit_cycleCPt hB i 7]
    congr 1
    exact Fin.ext (by simp [Nat.mod_eq_of_lt i.2])
  have hnot1 : ¬ Function.IsFixedPt (ultradiscreteHopfStep B) (cycleCPt B i) := by
    intro hfix
    rw [Function.IsFixedPt, ultradiscreteHopfStep_cycleCPt hB i] at hfix
    have hsucc := cycleCPt_injective hB hfix
    fin_cases i <;> cases hsucc
  have hp7 : Fact (Nat.Prime 7) := ⟨by decide⟩
  exact Function.minimalPeriod_eq_prime h7 hnot1

/-- For `0 < B`, every vertex `cycleCsPt B i` has minimal period `7` under
`ultradiscreteHopfStep B`. -/
theorem minimalPeriod_cycleCsPt {B : ℝ} (hB : 0 < B) :
    ∀ i : Fin 7, Function.minimalPeriod (ultradiscreteHopfStep B) (cycleCsPt B i) = 7 := by
  intro i
  have h7 : Function.IsPeriodicPt (ultradiscreteHopfStep B) 7 (cycleCsPt B i) := by
    change ultradiscreteHopfOrbit B (cycleCsPt B i) 7 = cycleCsPt B i
    rw [ultradiscreteHopfOrbit_cycleCsPt hB i 7]
    congr 1
    exact Fin.ext (by simp [Nat.mod_eq_of_lt i.2])
  have hnot1 : ¬ Function.IsFixedPt (ultradiscreteHopfStep B) (cycleCsPt B i) := by
    intro hfix
    rw [Function.IsFixedPt, ultradiscreteHopfStep_cycleCsPt hB i] at hfix
    have hsucc := cycleCsPt_injective hB hfix
    fin_cases i <;> cases hsucc
  have hp7 : Fact (Nat.Prime 7) := ⟨by decide⟩
  exact Function.minimalPeriod_eq_prime h7 hnot1

/-- For `0 < B`, the two seven-point cycles `cycleCSet B` and `cycleCsSet B` are disjoint. -/
theorem disjoint_cycleCSet_cycleCsSet {B : ℝ} (hB : 0 < B) :
    Disjoint (cycleCSet B) (cycleCsSet B) := by
  rw [Set.disjoint_left]
  rintro p ⟨i, rfl⟩ ⟨j, hij⟩
  revert hij
  fin_cases i <;> fin_cases j <;> intro hij <;>
    · dsimp [cycleCPt, cycleCsPt] at hij
      rcases Prod.ext_iff.mp hij with ⟨h1, h2⟩
      linarith

/-- Forward invariance of `cycleCSet B` under `ultradiscreteHopfOrbit B` for `0 < B`. -/
theorem ultradiscreteHopfOrbit_mem_cycleCSet {B : ℝ} (hB : 0 < B) {p : ℝ × ℝ}
    (hp : p ∈ cycleCSet B) (n : ℕ) :
    ultradiscreteHopfOrbit B p n ∈ cycleCSet B := by
  obtain ⟨i, rfl⟩ := hp
  rw [ultradiscreteHopfOrbit_cycleCPt hB i n]
  exact ⟨_, rfl⟩

/-- Forward invariance of `cycleCsSet B` under `ultradiscreteHopfOrbit B` for `0 < B`. -/
theorem ultradiscreteHopfOrbit_mem_cycleCsSet {B : ℝ} (hB : 0 < B) {p : ℝ × ℝ}
    (hp : p ∈ cycleCsSet B) (n : ℕ) :
    ultradiscreteHopfOrbit B p n ∈ cycleCsSet B := by
  obtain ⟨i, rfl⟩ := hp
  rw [ultradiscreteHopfOrbit_cycleCsPt hB i n]
  exact ⟨_, rfl⟩

/-- For `0 < B`, each consecutive step along `cycleCPt B` turns clockwise around
`fixedPtI B = (B, -B)`, witnessed by a strictly negative signed cross product. -/
theorem cycleCPt_clockwise {B : ℝ} (hB : 0 < B) (i : Fin 7) :
    ((cycleCPt B i).1 - B) * ((cycleCPt B (i + 1)).2 + B) -
      ((cycleCPt B i).2 + B) * ((cycleCPt B (i + 1)).1 - B) < 0 := by
  fin_cases i <;> dsimp [cycleCPt] <;> nlinarith

/-- For `0 < B`, each consecutive step along `cycleCsPt B` turns clockwise around
`fixedPtI B = (B, -B)`, witnessed by a strictly negative signed cross product. -/
theorem cycleCsPt_clockwise {B : ℝ} (hB : 0 < B) (i : Fin 7) :
    ((cycleCsPt B i).1 - B) * ((cycleCsPt B (i + 1)).2 + B) -
      ((cycleCsPt B i).2 + B) * ((cycleCsPt B (i + 1)).1 - B) < 0 := by
  fin_cases i <;> dsimp [cycleCsPt] <;> nlinarith

end SevenPointCycles

/-! ### 2. Universal Hitting of `lineB B` and Instability of `fixedPtI B` -/

section UniversalHittingAndInstability

private lemma ultradiscreteHopfOrbit_eq_regionIAffine_iterate {B : ℝ} {p : ℝ × ℝ} {n : ℕ}
    (h : ∀ k < n, ultradiscreteHopfOrbit B p k ∈ regionI) :
    ultradiscreteHopfOrbit B p n = (regionIAffine B)^[n] p := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [ultradiscreteHopfOrbit_succ, Function.iterate_succ_apply']
    rw [ultradiscreteHopfStep_eq_regionIAffine (h n (Nat.lt_succ_self n))]
    rw [ih (fun k hk ↦ h k (Nat.lt_succ_of_lt hk))]

private lemma regionIAffine_iterate_four_mul (B : ℝ) (q : ℝ × ℝ) (k : ℕ) :
    (regionIAffine B)^[4 * k] q - fixedPtI B = (-4 : ℝ) ^ k • (q - fixedPtI B) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hmul : 4 * (k + 1) = 4 + 4 * k := by ring
    rw [hmul, Function.iterate_add_apply, regionIAffine_iterate_four, ih, smul_smul, pow_succ']

private lemma exists_pow_neg_four_mul_add_nonpos (B c : ℝ) (hc : c ≠ 0) :
    ∃ k : ℕ, B + (-4 : ℝ) ^ k * c ≤ 0 := by
  rcases lt_or_gt_of_ne hc with hc_neg | hc_pos
  · have hpos : 0 < -c := neg_pos.mpr hc_neg
    obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (B / (-c)) (by norm_num : (1 : ℝ) < 16)
    refine ⟨2 * j, ?_⟩
    have hpow : (-4 : ℝ) ^ (2 * j) = (16 : ℝ) ^ j := by
      rw [pow_mul]
      norm_num
    rw [hpow]
    have hlt : B < (16 : ℝ) ^ j * (-c) := (div_lt_iff₀ hpos).mp hj
    linarith
  · have hpos : 0 < 4 * c := by linarith
    obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (B / (4 * c)) (by norm_num : (1 : ℝ) < 16)
    refine ⟨2 * j + 1, ?_⟩
    have hpow : (-4 : ℝ) ^ (2 * j + 1) = -4 * (16 : ℝ) ^ j := by
      rw [pow_succ', pow_mul]
      norm_num
    rw [hpow]
    have hlt : B < (16 : ℝ) ^ j * (4 * c) := (div_lt_iff₀ hpos).mp hj
    linarith

private lemma exists_regionIAffine_iterate_mem_regionII (B : ℝ) {p : ℝ × ℝ}
    (hp : p ≠ fixedPtI B) :
    ∃ m : ℕ, (regionIAffine B)^[m] p ∈ regionII := by
  by_cases hx : p.1 = B
  · have hy : p.2 ≠ -B := by
      intro hy_eq
      apply hp
      ext <;> simp only [fixedPtI_apply] <;> assumption
    let q : ℝ × ℝ := regionIAffine B p
    have hq_fst : q.1 = 2 * B + p.2 := by
      simp only [q, regionIAffine_apply, hx]
    have hne : q.1 - B ≠ 0 := by
      rw [hq_fst]
      intro h0
      apply hy
      linarith
    obtain ⟨k, hk⟩ := exists_pow_neg_four_mul_add_nonpos B (q.1 - B) hne
    refine ⟨4 * k + 1, ?_⟩
    rw [Function.iterate_add_apply, Function.iterate_one]
    change ((regionIAffine B)^[4 * k] q).1 ≤ 0
    have hsub := congrArg Prod.fst (regionIAffine_iterate_four_mul B q k)
    simp only [Prod.fst_sub, Prod.smul_fst, fixedPtI_apply, smul_eq_mul] at hsub
    linarith
  · have hne : p.1 - B ≠ 0 := sub_ne_zero.mpr hx
    obtain ⟨k, hk⟩ := exists_pow_neg_four_mul_add_nonpos B (p.1 - B) hne
    refine ⟨4 * k, ?_⟩
    change ((regionIAffine B)^[4 * k] p).1 ≤ 0
    have hsub := congrArg Prod.fst (regionIAffine_iterate_four_mul B p k)
    simp only [Prod.fst_sub, Prod.smul_fst, fixedPtI_apply, smul_eq_mul] at hsub
    linarith

/-- For any `B : ℝ` and `p ≠ fixedPtI B`, the forward orbit under `ultradiscreteHopfStep B`
cannot stay in `regionI` forever and must enter `regionII` at some step `n`. -/
theorem exists_mem_regionII_of_ne_fixedPtI (B : ℝ) {p : ℝ × ℝ} (hp : p ≠ fixedPtI B) :
    ∃ n : ℕ, ultradiscreteHopfOrbit B p n ∈ regionII := by
  obtain ⟨m, hm⟩ := exists_regionIAffine_iterate_mem_regionII B hp
  by_contra hnot
  have hI : ∀ k : ℕ, ultradiscreteHopfOrbit B p k ∈ regionI := by
    intro k
    rw [mem_regionI_iff]
    by_contra hk
    exact hnot ⟨k, mem_regionII_iff.mpr (le_of_not_gt hk)⟩
  have heq := ultradiscreteHopfOrbit_eq_regionIAffine_iterate (n := m) (fun k _ ↦ hI k)
  exact hnot ⟨m, heq ▸ hm⟩

/-- For any `B : ℝ` and `p ≠ fixedPtI B`, the forward orbit enters `lineB B` at some positive step
`n ≥ 1`. -/
theorem exists_pos_mem_lineB_of_ne_fixedPtI (B : ℝ) {p : ℝ × ℝ} (hp : p ≠ fixedPtI B) :
    ∃ n : ℕ, 1 ≤ n ∧ ultradiscreteHopfOrbit B p n ∈ lineB B := by
  obtain ⟨m, hm⟩ := exists_mem_regionII_of_ne_fixedPtI B hp
  refine ⟨m + 1, Nat.le_add_left 1 m, ?_⟩
  rw [ultradiscreteHopfOrbit_succ]
  exact ultradiscreteHopfStep_mem_lineB_of_mem_regionII hm

/-- Every trajectory starting at `p ≠ fixedPtI B` hits `lineB B` at some step `n`. -/
theorem exists_mem_lineB_of_ne_fixedPtI (B : ℝ) {p : ℝ × ℝ} (hp : p ≠ fixedPtI B) :
    ∃ n : ℕ, ultradiscreteHopfOrbit B p n ∈ lineB B := by
  obtain ⟨n, _, hn⟩ := exists_pos_mem_lineB_of_ne_fixedPtI B hp
  exact ⟨n, hn⟩

/-- Sharp boundary characterization for hitting `lineB B` when `0 < B`: an orbit enters `lineB B`
if and only if `p ≠ fixedPtI B` (since the fixed point `fixedPtI B = (B, -B)` remains off
`lineB B` forever). -/
theorem exists_mem_lineB_iff_of_pos {B : ℝ} (hB : 0 < B) (p : ℝ × ℝ) :
    (∃ n : ℕ, ultradiscreteHopfOrbit B p n ∈ lineB B) ↔ p ≠ fixedPtI B := by
  constructor
  · rintro ⟨n, hn⟩ rfl
    have hfix : ultradiscreteHopfOrbit B (fixedPtI B) n = fixedPtI B :=
      (isFixedPt_fixedPtI_of_pos hB).iterate n
    rw [hfix, mem_lineB_iff, fixedPtI_apply] at hn
    linarith
  · exact exists_mem_lineB_of_ne_fixedPtI B

/-- For `0 < B`, the unique fixed point `fixedPtI B = (B, -B)` is not discrete-time Lyapunov
stable under `ultradiscreteHopfStep B`. -/
theorem not_isDiscreteLyapunovStable_fixedPtI_of_pos {B : ℝ} (hB : 0 < B) :
    ¬ Dynamics.IsDiscreteLyapunovStable (ultradiscreteHopfStep B) (fixedPtI B) := by
  rw [Dynamics.isDiscreteLyapunovStable_iff_dist]
  push Not
  refine ⟨2 * B, by positivity, fun δ hδ ↦ ?_⟩
  let x : ℝ × ℝ := (B + δ / 2, -B)
  have hx_dist : dist x (fixedPtI B) < δ := by
    rw [Prod.dist_eq, fixedPtI_apply]
    simp only [x, Real.dist_eq, add_sub_cancel_left, sub_self, abs_zero]
    rw [abs_of_pos (by positivity)]
    exact max_lt (by linarith) hδ
  have hx_ne : x ≠ fixedPtI B := by
    intro h
    have h1 := congrArg Prod.fst h
    simp only [x, fixedPtI_apply] at h1
    linarith
  obtain ⟨n, hn⟩ := exists_mem_lineB_of_ne_fixedPtI B hx_ne
  refine ⟨x, hx_dist, n, ?_⟩
  change 2 * B ≤ dist (ultradiscreteHopfOrbit B x n) (fixedPtI B)
  have hsnd : (ultradiscreteHopfOrbit B x n).2 = B := mem_lineB_iff.mp hn
  have hle : dist (ultradiscreteHopfOrbit B x n).2 (fixedPtI B).2 ≤
      dist (ultradiscreteHopfOrbit B x n) (fixedPtI B) := le_max_right _ _
  have hval : dist (ultradiscreteHopfOrbit B x n).2 (fixedPtI B).2 = 2 * B := by
    rw [hsnd, fixedPtI_apply, Real.dist_eq, sub_neg_eq_add, abs_of_pos (by positivity)]
    ring
  linarith

end UniversalHittingAndInstability

/-! ### 3. Exact Return Map and Basin Dichotomy on `lineB B` -/

section ReturnMapAndLineBBasin

/-- Predicate asserting that the forward orbit of `p : ℝ × ℝ` under `ultradiscreteHopfStep B`
eventually enters the outer seven-cycle `cycleCSet B`. -/
@[nolint defsWithUnderscore]
def AbsorbsToC (B : ℝ) (p : ℝ × ℝ) : Prop :=
  ∃ N : ℕ, ultradiscreteHopfOrbit B p N ∈ cycleCSet B

/-- Explicit defining equation for `AbsorbsToC`. -/
theorem absorbsToC_def (B : ℝ) (p : ℝ × ℝ) :
    AbsorbsToC B p = (∃ N : ℕ, ultradiscreteHopfOrbit B p N ∈ cycleCSet B) := by rfl

/-- Membership characterization for `AbsorbsToC`. -/
@[simp, grind =]
theorem absorbsToC_iff {B : ℝ} {p : ℝ × ℝ} :
    AbsorbsToC B p ↔ ∃ N : ℕ, ultradiscreteHopfOrbit B p N ∈ cycleCSet B := by exact Iff.rfl

/-- Predicate asserting that the forward orbit of `p : ℝ × ℝ` under `ultradiscreteHopfStep B`
eventually enters the inner seven-cycle `cycleCsSet B`. -/
@[nolint defsWithUnderscore]
def AbsorbsToCs (B : ℝ) (p : ℝ × ℝ) : Prop :=
  ∃ N : ℕ, ultradiscreteHopfOrbit B p N ∈ cycleCsSet B

/-- Explicit defining equation for `AbsorbsToCs`. -/
theorem absorbsToCs_def (B : ℝ) (p : ℝ × ℝ) :
    AbsorbsToCs B p = (∃ N : ℕ, ultradiscreteHopfOrbit B p N ∈ cycleCsSet B) := by rfl

/-- Membership characterization for `AbsorbsToCs`. -/
@[simp, grind =]
theorem absorbsToCs_iff {B : ℝ} {p : ℝ × ℝ} :
    AbsorbsToCs B p ↔ ∃ N : ℕ, ultradiscreteHopfOrbit B p N ∈ cycleCsSet B := by exact Iff.rfl

private lemma ultradiscreteHopfOrbit_add (B : ℝ) (p : ℝ × ℝ) (m n : ℕ) :
    ultradiscreteHopfOrbit B p (m + n) =
      ultradiscreteHopfOrbit B (ultradiscreteHopfOrbit B p m) n := by
  simp only [ultradiscreteHopfOrbit_def]
  rw [add_comm m n, Function.iterate_add_apply]

private lemma absorbsToC_of_orbit {B : ℝ} {p : ℝ × ℝ} {m : ℕ}
    (h : AbsorbsToC B (ultradiscreteHopfOrbit B p m)) : AbsorbsToC B p := by
  obtain ⟨N, hN⟩ := h
  exact ⟨m + N, by rwa [ultradiscreteHopfOrbit_add]⟩

private lemma absorbsToCs_of_orbit {B : ℝ} {p : ℝ × ℝ} {m : ℕ}
    (h : AbsorbsToCs B (ultradiscreteHopfOrbit B p m)) : AbsorbsToCs B p := by
  obtain ⟨N, hN⟩ := h
  exact ⟨m + N, by rwa [ultradiscreteHopfOrbit_add]⟩

private lemma absorbsToC_orbit_iff {B : ℝ} (hB : 0 < B) (p : ℝ × ℝ) (m : ℕ) :
    AbsorbsToC B (ultradiscreteHopfOrbit B p m) ↔ AbsorbsToC B p := by
  refine ⟨absorbsToC_of_orbit, ?_⟩
  rintro ⟨N, hN⟩
  refine ⟨N, ?_⟩
  rw [← ultradiscreteHopfOrbit_add, add_comm m N, ultradiscreteHopfOrbit_add]
  exact ultradiscreteHopfOrbit_mem_cycleCSet hB hN m

private lemma absorbsToCs_orbit_iff {B : ℝ} (hB : 0 < B) (p : ℝ × ℝ) (m : ℕ) :
    AbsorbsToCs B (ultradiscreteHopfOrbit B p m) ↔ AbsorbsToCs B p := by
  refine ⟨absorbsToCs_of_orbit, ?_⟩
  rintro ⟨N, hN⟩
  refine ⟨N, ?_⟩
  rw [← ultradiscreteHopfOrbit_add, add_comm m N, ultradiscreteHopfOrbit_add]
  exact ultradiscreteHopfOrbit_mem_cycleCsSet hB hN m

/-- For `0 < B`, no initial state `p : ℝ × ℝ` can be absorbed into both `cycleCSet B` and
`cycleCsSet B`. -/
theorem not_absorbsToC_and_absorbsToCs {B : ℝ} (hB : 0 < B) (p : ℝ × ℝ) :
    ¬ (AbsorbsToC B p ∧ AbsorbsToCs B p) := by
  rintro ⟨⟨N₁, hN₁⟩, ⟨N₂, hN₂⟩⟩
  have h1 : ultradiscreteHopfOrbit B p (N₁ + N₂) ∈ cycleCSet B := by
    rw [ultradiscreteHopfOrbit_add]
    exact ultradiscreteHopfOrbit_mem_cycleCSet hB hN₁ N₂
  have h2 : ultradiscreteHopfOrbit B p (N₁ + N₂) ∈ cycleCsSet B := by
    rw [add_comm N₁ N₂, ultradiscreteHopfOrbit_add]
    exact ultradiscreteHopfOrbit_mem_cycleCsSet hB hN₂ N₁
  exact Set.disjoint_left.mp (disjoint_cycleCSet_cycleCsSet hB) h1 h2

/-- Return-map branch `X ≤ 0` on `lineB B`: one step maps `(X, B)` directly to `(B, B)`. -/
theorem ultradiscreteHopfOrbit_lineB_nonpos (B : ℝ) {X : ℝ} (hX : X ≤ 0) :
    ultradiscreteHopfOrbit B (X, B) 1 = (B, B) := by
  rw [ultradiscreteHopfOrbit_succ, ultradiscreteHopfOrbit_zero, step_of_nonpos hX]

private lemma orbit_lineB_four_of_pos {B X : ℝ} (hB : 0 < B) (hX : 0 < X) :
    ultradiscreteHopfOrbit B (X, B) 4 = (5 * B - 4 * X, -9 * B) := by
  have h1 : ultradiscreteHopfOrbit B (X, B) 1 = (2 * X + B, B - 2 * X) := by
    rw [ultradiscreteHopfOrbit_succ, ultradiscreteHopfOrbit_zero, step_of_pos hX]
    ext <;> ring
  have h2 : ultradiscreteHopfOrbit B (X, B) 2 = (2 * X + 3 * B, -4 * X - B) := by
    rw [ultradiscreteHopfOrbit_succ, h1, step_of_pos (by linarith)]
    ext <;> ring
  have h3 : ultradiscreteHopfOrbit B (X, B) 3 = (5 * B, -4 * X - 5 * B) := by
    rw [ultradiscreteHopfOrbit_succ, h2, step_of_pos (by linarith)]
    ext <;> ring
  rw [ultradiscreteHopfOrbit_succ, h3, step_of_pos (by linarith)]
  ext <;> ring

private lemma orbit_lineB_five_of_Ioo {B X : ℝ} (hB : 0 < B) (hlo : 0 < X)
    (hhi : X < 5 * B / 4) :
    ultradiscreteHopfOrbit B (X, B) 5 = (B - 8 * X, 8 * X - 9 * B) := by
  rw [ultradiscreteHopfOrbit_succ, orbit_lineB_four_of_pos hB hlo, step_of_pos (by linarith)]
  ext <;> dsimp <;> ring

/-- Return-map branch `0 < X ≤ B / 16` on `lineB B`: eight steps map `(X, B)` to `(B, B)`. -/
theorem ultradiscreteHopfOrbit_lineB_Ioc_sixteenth {B X : ℝ} (hB : 0 < B) (hlo : 0 < X)
    (hhi : X ≤ B / 16) :
    ultradiscreteHopfOrbit B (X, B) 8 = (B, B) := by
  have h5 : ultradiscreteHopfOrbit B (X, B) 5 = (B - 8 * X, 8 * X - 9 * B) :=
    orbit_lineB_five_of_Ioo hB hlo (by linarith)
  have h6 : ultradiscreteHopfOrbit B (X, B) 6 = (-8 * X - 7 * B, 16 * X - B) := by
    rw [ultradiscreteHopfOrbit_succ, h5, step_of_pos (by linarith)]
    ext <;> dsimp <;> ring
  have h7 : ultradiscreteHopfOrbit B (X, B) 7 = (16 * X - B, B) := by
    rw [ultradiscreteHopfOrbit_succ, h6, step_of_nonpos (by linarith)]
  rw [ultradiscreteHopfOrbit_succ, h7, step_of_nonpos (by linarith)]

/-- Return-map branch `B / 16 < X < B / 8` on `lineB B`: seven steps map `(X, B)` to
`(16 * X - B, B)`. -/
theorem ultradiscreteHopfOrbit_lineB_Ioo_sixteenth {B X : ℝ} (hB : 0 < B)
    (hlo : B / 16 < X) (hhi : X < B / 8) :
    ultradiscreteHopfOrbit B (X, B) 7 = (16 * X - B, B) := by
  have h5 : ultradiscreteHopfOrbit B (X, B) 5 = (B - 8 * X, 8 * X - 9 * B) :=
    orbit_lineB_five_of_Ioo hB (by linarith) (by linarith)
  have h6 : ultradiscreteHopfOrbit B (X, B) 6 = (-8 * X - 7 * B, 16 * X - B) := by
    rw [ultradiscreteHopfOrbit_succ, h5, step_of_pos (by linarith)]
    ext <;> dsimp <;> ring
  rw [ultradiscreteHopfOrbit_succ, h6, step_of_nonpos (by linarith)]

/-- Return-map branch `B / 8 ≤ X ≤ 9 * B / 8` on `lineB B`: seven steps map `(X, B)` to
`(B, B)`. -/
theorem ultradiscreteHopfOrbit_lineB_Icc_eighth {B X : ℝ} (hB : 0 < B)
    (hlo : B / 8 ≤ X) (hhi : X ≤ 9 * B / 8) :
    ultradiscreteHopfOrbit B (X, B) 7 = (B, B) := by
  have h5 : ultradiscreteHopfOrbit B (X, B) 5 = (B - 8 * X, 8 * X - 9 * B) :=
    orbit_lineB_five_of_Ioo hB (by linarith) (by linarith)
  have h6 : ultradiscreteHopfOrbit B (X, B) 6 = (8 * X - 9 * B, B) := by
    rw [ultradiscreteHopfOrbit_succ, h5, step_of_nonpos (by linarith)]
  rw [ultradiscreteHopfOrbit_succ, h6, step_of_nonpos (by linarith)]

/-- Return-map branch `9 * B / 8 < X < 5 * B / 4` on `lineB B`: six steps map `(X, B)` to
`(8 * X - 9 * B, B)`. -/
theorem ultradiscreteHopfOrbit_lineB_Ioo_nine_eighths {B X : ℝ} (hB : 0 < B)
    (hlo : 9 * B / 8 < X) (hhi : X < 5 * B / 4) :
    ultradiscreteHopfOrbit B (X, B) 6 = (8 * X - 9 * B, B) := by
  have h5 : ultradiscreteHopfOrbit B (X, B) 5 = (B - 8 * X, 8 * X - 9 * B) :=
    orbit_lineB_five_of_Ioo hB (by linarith) hhi
  rw [ultradiscreteHopfOrbit_succ, h5, step_of_nonpos (by linarith)]

/-- Return-map branch `5 * B / 4 ≤ X` on `lineB B`: six steps map `(X, B)` to `(B, B)`. -/
theorem ultradiscreteHopfOrbit_lineB_ge_five_fourths {B X : ℝ} (hB : 0 < B)
    (hX : 5 * B / 4 ≤ X) :
    ultradiscreteHopfOrbit B (X, B) 6 = (B, B) := by
  have h4 : ultradiscreteHopfOrbit B (X, B) 4 = (5 * B - 4 * X, -9 * B) :=
    orbit_lineB_four_of_pos hB (by linarith)
  have h5 : ultradiscreteHopfOrbit B (X, B) 5 = (-9 * B, B) := by
    rw [ultradiscreteHopfOrbit_succ, h4, step_of_nonpos (by linarith)]
  rw [ultradiscreteHopfOrbit_succ, h5, step_of_nonpos (by linarith)]

private lemma absorbsToC_of_Ioo_zero_B_aux {B : ℝ} (hB : 0 < B) :
    ∀ k : ℕ, ∀ X : ℝ, 0 < X → X < B → B ≤ (16 : ℝ) ^ k * |X - B / 15| →
      AbsorbsToC B (X, B) := by
  intro k
  induction k with
  | zero =>
    intro X hlo hhi hbound
    simp only [pow_zero, one_mul] at hbound
    have habs : |X - B / 15| < B := abs_lt.mpr ⟨by linarith, by linarith⟩
    linarith
  | succ k ih =>
    intro X hlo hhi hbound
    rcases le_or_gt X (B / 16) with h16 | h16
    · refine ⟨8, ?_⟩
      rw [ultradiscreteHopfOrbit_lineB_Ioc_sixteenth hB hlo h16]
      exact ⟨0, rfl⟩
    · rcases lt_or_ge X (B / 8) with h8 | h8
      · let X' : ℝ := 16 * X - B
        have hX'_lo : 0 < X' := by dsimp [X']; linarith
        have hX'_hi : X' < B := by dsimp [X']; linarith
        have hdiff : X' - B / 15 = 16 * (X - B / 15) := by dsimp [X']; ring
        have hbound' : B ≤ (16 : ℝ) ^ k * |X' - B / 15| := by
          rw [hdiff, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 16)]
          calc B ≤ (16 : ℝ) ^ (k + 1) * |X - B / 15| := hbound
            _ = (16 : ℝ) ^ k * (16 * |X - B / 15|) := by rw [pow_succ]; ring
        have hrec := ih X' hX'_lo hX'_hi hbound'
        have horb := ultradiscreteHopfOrbit_lineB_Ioo_sixteenth hB h16 h8
        exact absorbsToC_of_orbit (m := 7) (horb ▸ hrec)
      · refine ⟨7, ?_⟩
        rw [ultradiscreteHopfOrbit_lineB_Icc_eighth hB h8 (by linarith)]
        exact ⟨0, rfl⟩

/-- For `0 < B`, every point `(X, B)` in the open segment `0 < X < B` with `X ≠ B / 15` is
absorbed into `cycleCSet B`. -/
theorem absorbsToC_of_Ioo_zero_B {B X : ℝ} (hB : 0 < B) (hlo : 0 < X) (hhi : X < B)
    (hne : X ≠ B / 15) :
    AbsorbsToC B (X, B) := by
  have hpos : 0 < |X - B / 15| := abs_sub_pos.mpr hne
  obtain ⟨k, hk⟩ :=
    pow_unbounded_of_one_lt (B / |X - B / 15|) (by norm_num : (1 : ℝ) < 16)
  have hbound : B ≤ (16 : ℝ) ^ k * |X - B / 15| := le_of_lt ((div_lt_iff₀ hpos).mp hk)
  exact absorbsToC_of_Ioo_zero_B_aux hB k X hlo hhi hbound

/-- For `0 < B`, every point `(X, B)` on `lineB B` with `X ≠ B / 15` and `X ≠ 17 * B / 15` is
absorbed into `cycleCSet B`. -/
theorem absorbsToC_of_lineB_ne {B X : ℝ} (hB : 0 < B) (hne1 : X ≠ B / 15)
    (hne2 : X ≠ 17 * B / 15) :
    AbsorbsToC B (X, B) := by
  rcases le_or_gt X 0 with h0 | h0
  · exact ⟨1, ultradiscreteHopfOrbit_lineB_nonpos B h0 ▸ ⟨0, rfl⟩⟩
  · rcases lt_or_ge X B with hB1 | hB1
    · exact absorbsToC_of_Ioo_zero_B hB h0 hB1 hne1
    · rcases le_or_gt X (9 * B / 8) with h98 | h98
      · exact ⟨7, ultradiscreteHopfOrbit_lineB_Icc_eighth hB (by linarith) h98 ▸ ⟨0, rfl⟩⟩
      · rcases lt_or_ge X (5 * B / 4) with h54 | h54
        · let X' : ℝ := 8 * X - 9 * B
          have hX'_lo : 0 < X' := by dsimp [X']; linarith
          have hX'_hi : X' < B := by dsimp [X']; linarith
          have hX'_ne : X' ≠ B / 15 := by
            intro h
            apply hne2
            dsimp [X'] at h
            linarith
          have hrec := absorbsToC_of_Ioo_zero_B hB hX'_lo hX'_hi hX'_ne
          have horb := ultradiscreteHopfOrbit_lineB_Ioo_nine_eighths hB h98 h54
          exact absorbsToC_of_orbit (m := 6) (horb ▸ hrec)
        · exact ⟨6, ultradiscreteHopfOrbit_lineB_ge_five_fourths hB h54 ▸ ⟨0, rfl⟩⟩

/-- For `0 < B`, the exceptional point `(17 * B / 15, B)` maps in six steps onto
`(B / 15, B) = cycleCsPt B 0`. -/
theorem ultradiscreteHopfOrbit_exceptional_six {B : ℝ} (hB : 0 < B) :
    ultradiscreteHopfOrbit B (17 * B / 15, B) 6 = (B / 15, B) := by
  rw [ultradiscreteHopfOrbit_lineB_Ioo_nine_eighths hB (by linarith) (by linarith)]
  ext <;> ring

/-- For `0 < B`, the two exceptional points `(B / 15, B)` and `(17 * B / 15, B)` on `lineB B`
are absorbed into `cycleCsSet B`. -/
theorem absorbsToCs_of_lineB_exceptional {B X : ℝ} (hB : 0 < B)
    (hX : X = B / 15 ∨ X = 17 * B / 15) :
    AbsorbsToCs B (X, B) := by
  rcases hX with rfl | rfl
  · exact ⟨0, ⟨0, rfl⟩⟩
  · refine ⟨6, ?_⟩
    rw [ultradiscreteHopfOrbit_exceptional_six hB]
    exact ⟨0, rfl⟩

/-- Exact basin characterization on `lineB B` for `cycleCSet B` when `0 < B`: `(X, B)` is
absorbed into `cycleCSet B` if and only if `X ≠ B / 15` and `X ≠ 17 * B / 15`. -/
theorem absorbsToC_lineB_iff {B X : ℝ} (hB : 0 < B) :
    AbsorbsToC B (X, B) ↔ X ≠ B / 15 ∧ X ≠ 17 * B / 15 := by
  refine ⟨fun hC ↦ ⟨?_, ?_⟩, fun ⟨h1, h2⟩ ↦ absorbsToC_of_lineB_ne hB h1 h2⟩
  · intro hX
    exact not_absorbsToC_and_absorbsToCs hB (X, B)
      ⟨hC, absorbsToCs_of_lineB_exceptional hB (Or.inl hX)⟩
  · intro hX
    exact not_absorbsToC_and_absorbsToCs hB (X, B)
      ⟨hC, absorbsToCs_of_lineB_exceptional hB (Or.inr hX)⟩

/-- Exact basin characterization on `lineB B` for `cycleCsSet B` when `0 < B`: `(X, B)` is
absorbed into `cycleCsSet B` if and only if `X = B / 15` or `X = 17 * B / 15`. -/
theorem absorbsToCs_lineB_iff {B X : ℝ} (hB : 0 < B) :
    AbsorbsToCs B (X, B) ↔ X = B / 15 ∨ X = 17 * B / 15 := by
  refine ⟨fun hCs ↦ ?_, absorbsToCs_of_lineB_exceptional hB⟩
  by_contra hnot
  push Not at hnot
  exact not_absorbsToC_and_absorbsToCs hB (X, B)
    ⟨absorbsToC_of_lineB_ne hB hnot.1 hnot.2, hCs⟩

end ReturnMapAndLineBBasin

/-! ### 4. Global Absorption Dichotomy, Periodic-Orbit Uniqueness, and Stability Separation -/

section GlobalDichotomyAndStability

/-- Global basin dichotomy for `0 < B`: every planar state `p ≠ fixedPtI B` is absorbed into
precisely one of the two seven-point cycles `cycleCSet B` or `cycleCsSet B`. -/
theorem global_absorption_dichotomy_of_pos {B : ℝ} (hB : 0 < B) {p : ℝ × ℝ}
    (hp : p ≠ fixedPtI B) :
    (AbsorbsToC B p ∧ ¬ AbsorbsToCs B p) ∨ (AbsorbsToCs B p ∧ ¬ AbsorbsToC B p) := by
  obtain ⟨n, hn⟩ := exists_mem_lineB_of_ne_fixedPtI B hp
  set q : ℝ × ℝ := ultradiscreteHopfOrbit B p n
  have hq_eq : q = (q.1, B) := Prod.ext rfl (mem_lineB_iff.mp hn)
  by_cases hq : q.1 = B / 15 ∨ q.1 = 17 * B / 15
  · have hCs : AbsorbsToCs B p := by
      rw [← absorbsToCs_orbit_iff hB p n]
      change AbsorbsToCs B q
      rw [hq_eq]
      exact absorbsToCs_of_lineB_exceptional hB hq
    exact Or.inr ⟨hCs, fun hC ↦ not_absorbsToC_and_absorbsToCs hB p ⟨hC, hCs⟩⟩
  · push Not at hq
    have hC : AbsorbsToC B p := by
      rw [← absorbsToC_orbit_iff hB p n]
      change AbsorbsToC B q
      rw [hq_eq]
      exact absorbsToC_of_lineB_ne hB hq.1 hq.2
    exact Or.inl ⟨hC, fun hCs ↦ not_absorbsToC_and_absorbsToCs hB p ⟨hC, hCs⟩⟩

/-- Uniqueness of periodic orbits for `0 < B`: every periodic point of `ultradiscreteHopfStep B`
of positive period `k` is either `fixedPtI B`, a vertex of `cycleCSet B`, or a vertex of
`cycleCsSet B`. -/
theorem periodicPt_mem_fixedPtI_or_cycles {B : ℝ} (hB : 0 < B) {p : ℝ × ℝ} {k : ℕ}
    (hk : 0 < k) (hper : Function.IsPeriodicPt (ultradiscreteHopfStep B) k p) :
    p = fixedPtI B ∨ p ∈ cycleCSet B ∨ p ∈ cycleCsSet B := by
  by_cases hp : p = fixedPtI B
  · exact Or.inl hp
  · rcases global_absorption_dichotomy_of_pos hB hp with ⟨⟨N, hN⟩, _⟩ | ⟨⟨N, hN⟩, _⟩
    · refine Or.inr (Or.inl ?_)
      have hle : N ≤ N * k := Nat.le_mul_of_pos_right N hk
      have hperN : ultradiscreteHopfOrbit B p (N * k) = p := hper.const_mul N
      rw [← hperN, ← Nat.add_sub_of_le hle, ultradiscreteHopfOrbit_add]
      exact ultradiscreteHopfOrbit_mem_cycleCSet hB hN (N * k - N)
    · refine Or.inr (Or.inr ?_)
      have hle : N ≤ N * k := Nat.le_mul_of_pos_right N hk
      have hperN : ultradiscreteHopfOrbit B p (N * k) = p := hper.const_mul N
      rw [← hperN, ← Nat.add_sub_of_le hle, ultradiscreteHopfOrbit_add]
      exact ultradiscreteHopfOrbit_mem_cycleCsSet hB hN (N * k - N)

/-- For `0 < B`, every point of `cycleCSet B` has minimal period `7` under
`ultradiscreteHopfStep B`. -/
theorem minimalPeriod_eq_seven_of_mem_cycleCSet {B : ℝ} (hB : 0 < B) {p : ℝ × ℝ}
    (hp : p ∈ cycleCSet B) :
    Function.minimalPeriod (ultradiscreteHopfStep B) p = 7 := by
  obtain ⟨i, rfl⟩ := hp
  exact minimalPeriod_cycleCPt hB i

/-- For `0 < B`, every point of `cycleCsSet B` has minimal period `7` under
`ultradiscreteHopfStep B`. -/
theorem minimalPeriod_eq_seven_of_mem_cycleCsSet {B : ℝ} (hB : 0 < B) {p : ℝ × ℝ}
    (hp : p ∈ cycleCsSet B) :
    Function.minimalPeriod (ultradiscreteHopfStep B) p = 7 := by
  obtain ⟨i, rfl⟩ := hp
  exact minimalPeriod_cycleCsPt hB i

/-- Local dead-beat superattraction onto `cycleCSet B` for `0 < B`: every point `(B + u, B + v)`
in the open box `|u| < B / 8`, `|v| < B / 4` around `(B, B)` reaches `(B, B)` in exactly seven
steps. -/
theorem local_superattraction_cycleC {B : ℝ} (hB : 0 < B) :
    ∀ u v : ℝ, |u| < B / 8 → |v| < B / 4 →
      ultradiscreteHopfOrbit B (B + u, B + v) 7 = (B, B) := by
  intro u v hu hv
  obtain ⟨hu_lo, hu_hi⟩ := abs_lt.mp hu
  obtain ⟨hv_lo, hv_hi⟩ := abs_lt.mp hv
  have h1 : ultradiscreteHopfOrbit B (B + u, B + v) 1 =
      (3 * B + 2 * u + v, -B - 2 * u) := by
    rw [ultradiscreteHopfOrbit_succ, ultradiscreteHopfOrbit_zero, step_of_pos (by linarith)]
    ext <;> dsimp <;> ring
  have h2 : ultradiscreteHopfOrbit B (B + u, B + v) 2 =
      (5 * B + 2 * u + 2 * v, -5 * B - 4 * u - 2 * v) := by
    rw [ultradiscreteHopfOrbit_succ, h1, step_of_pos (by linarith)]
    ext <;> dsimp <;> ring
  have h3 : ultradiscreteHopfOrbit B (B + u, B + v) 3 =
      (5 * B + 2 * v, -9 * B - 4 * u - 4 * v) := by
    rw [ultradiscreteHopfOrbit_succ, h2, step_of_pos (by linarith)]
    ext <;> dsimp <;> ring
  have h4 : ultradiscreteHopfOrbit B (B + u, B + v) 4 = (B - 4 * u, -9 * B - 4 * v) := by
    rw [ultradiscreteHopfOrbit_succ, h3, step_of_pos (by linarith)]
    ext <;> dsimp <;> ring
  have h5 : ultradiscreteHopfOrbit B (B + u, B + v) 5 =
      (-7 * B - 8 * u - 4 * v, -B + 8 * u) := by
    rw [ultradiscreteHopfOrbit_succ, h4, step_of_pos (by linarith)]
    ext <;> dsimp <;> ring
  have h6 : ultradiscreteHopfOrbit B (B + u, B + v) 6 = (-B + 8 * u, B) := by
    rw [ultradiscreteHopfOrbit_succ, h5, step_of_nonpos (by linarith)]
  rw [ultradiscreteHopfOrbit_succ, h6, step_of_nonpos (by linarith)]

/-- Every point `(B + u, B + v)` in the open neighborhood `|u| < B / 8`, `|v| < B / 4` around
`cycleCPt B 0 = (B, B)` is absorbed into `cycleCSet B` in seven steps. -/
theorem absorbsToC_of_near_cycleC {B : ℝ} (hB : 0 < B) {u v : ℝ} (hu : |u| < B / 8)
    (hv : |v| < B / 4) :
    AbsorbsToC B (B + u, B + v) :=
  ⟨7, local_superattraction_cycleC hB u v hu hv ▸ ⟨0, rfl⟩⟩

/-- For `0 < B`, the seven-step return map `(ultradiscreteHopfStep B)^[7]` is locally
asymptotically stable at `cycleCPt B 0 = (B, B)`. -/
theorem isDiscreteLocallyAsymptoticallyStable_iterate_seven_cycleCPt {B : ℝ} (hB : 0 < B) :
    Dynamics.IsDiscreteLocallyAsymptoticallyStable ((ultradiscreteHopfStep B)^[7])
      (cycleCPt B 0) := by
  have hfix : (ultradiscreteHopfStep B)^[7] (B, B) = (B, B) := by
    have h0 : ultradiscreteHopfOrbit B (B + 0, B + 0) 7 = (B, B) :=
      local_superattraction_cycleC hB 0 0
        (by rw [abs_zero]; positivity) (by rw [abs_zero]; positivity)
    simpa [ultradiscreteHopfOrbit_def] using h0
  have hconst : ∀ q : ℝ × ℝ, dist q (B, B) < B / 8 →
      ∀ n : ℕ, 1 ≤ n → ((ultradiscreteHopfStep B)^[7])^[n] q = (B, B) := by
    intro q hq n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have hq1 : |q.1 - B| < B / 8 := by
      simpa [Real.dist_eq] using (le_max_left (dist q.1 B) (dist q.2 B)).trans_lt hq
    have hq2 : |q.2 - B| < B / 4 := by
      have hle : dist q.2 B < B / 8 := (le_max_right (dist q.1 B) (dist q.2 B)).trans_lt hq
      rw [Real.dist_eq] at hle
      linarith
    have hq_eq : q = (B + (q.1 - B), B + (q.2 - B)) := by ext <;> ring
    have hstep1 : (ultradiscreteHopfStep B)^[7] q = (B, B) := by
      rw [hq_eq]
      exact local_superattraction_cycleC hB (q.1 - B) (q.2 - B) hq1 hq2
    have hiter : ∀ k : ℕ, ((ultradiscreteHopfStep B)^[7])^[k + 1] q = (B, B) := by
      intro k
      induction k with
      | zero => simpa using hstep1
      | succ k ih => rw [Function.iterate_succ_apply', ih, hfix]
    exact hiter m
  rw [Dynamics.isDiscreteLocallyAsymptoticallyStable_iff_dist]
  refine ⟨fun ε hε ↦ ⟨min ε (B / 8), lt_min hε (by positivity), fun q hq n ↦ ?_⟩,
    B / 8, by positivity, fun q hq ↦ ?_⟩
  · cases n with
    | zero => simpa using hq.trans_le (min_le_left _ _)
    | succ n =>
      rw [hconst q (hq.trans_le (min_le_right _ _)) (n + 1) (Nat.succ_pos n)]
      simpa using hε
  · refine tendsto_atTop_of_eventually_const (i₀ := 1) fun n hn ↦ ?_
    rw [hconst q hq n hn]
    simp

/-- Instability of `cycleCsSet B` under arbitrarily small perturbations along `lineB B`: for
every `δ > 0`, there is `u : ℝ` with `|u| < δ` such that `(B / 15 + u, B)` is absorbed into
the outer cycle `cycleCSet B`. -/
theorem cycleCs_unstable_perturbation {B : ℝ} (hB : 0 < B) :
    ∀ δ > 0, ∃ u : ℝ, |u| < δ ∧ AbsorbsToC B (B / 15 + u, B) := by
  intro δ hδ
  let u : ℝ := min (δ / 2) (B / 15)
  have hu_pos : 0 < u := lt_min (by positivity) (by positivity)
  have hu_lt : |u| < δ := by
    rw [abs_of_pos hu_pos]
    exact (min_le_left _ _).trans_lt (by linarith)
  have hne1 : B / 15 + u ≠ B / 15 := by linarith
  have hne2 : B / 15 + u ≠ 17 * B / 15 := by
    have hu_le : u ≤ B / 15 := min_le_right _ _
    linarith
  exact ⟨u, hu_lt, absorbsToC_of_lineB_ne hB hne1 hne2⟩

/-- For `0 < B`, the inner cycle point `cycleCsPt B 0 = (B / 15, B)` is not Lyapunov stable
under the seven-step return map `(ultradiscreteHopfStep B)^[7]`. -/
theorem not_isDiscreteLyapunovStable_iterate_seven_cycleCsPt {B : ℝ} (hB : 0 < B) :
    ¬ Dynamics.IsDiscreteLyapunovStable ((ultradiscreteHopfStep B)^[7]) (cycleCsPt B 0) := by
  rw [Dynamics.isDiscreteLyapunovStable_iff_dist]
  push Not
  refine ⟨B / 15, by positivity, fun δ hδ ↦ ?_⟩
  obtain ⟨u, hu_lt, ⟨N, hN⟩⟩ := cycleCs_unstable_perturbation hB δ hδ
  refine ⟨(B / 15 + u, B), ?_, N, ?_⟩
  · rw [Prod.dist_eq, cycleCsPt_zero]
    simp only [Real.dist_eq, add_sub_cancel_left, sub_self, abs_zero]
    exact max_lt hu_lt hδ
  · have hmem : ((ultradiscreteHopfStep B)^[7])^[N] (B / 15 + u, B) ∈ cycleCSet B := by
      rw [← Function.iterate_mul]
      change ultradiscreteHopfOrbit B (B / 15 + u, B) (7 * N) ∈ cycleCSet B
      have hle : N ≤ 7 * N := Nat.le_mul_of_pos_left N (by decide)
      rw [← Nat.add_sub_of_le hle, ultradiscreteHopfOrbit_add]
      exact ultradiscreteHopfOrbit_mem_cycleCSet hB hN (7 * N - N)
    obtain ⟨i, hi⟩ := hmem
    change B / 15 ≤ dist (((ultradiscreteHopfStep B)^[7])^[N] (B / 15 + u, B)) (cycleCsPt B 0)
    rw [← hi, cycleCsPt_zero]
    refine (le_max_left _ _).trans' ?_
    rw [Real.dist_eq]
    fin_cases i <;>
      · dsimp [cycleCPt]
        first
        | exact (le_abs_self _).trans' (by linarith)
        | exact (neg_le_abs _).trans' (by linarith)

/-- Concrete `B = 1` witness bundle recording the unstable fixed point `(1, -1)`, the two
seven-periodic limit cycles `cycleCPt 1` and `cycleCsPt 1`, and the trajectories from `(0, 5)`,
`(0, 3)`, `(0, -3)`, `(0, -5)`, `(1 / 15, 1)`, and `(17 / 15, 1)`. -/
theorem limitCycles_unit_witnesses :
    Function.IsFixedPt (ultradiscreteHopfStep 1) (1, -1) ∧
    ¬ Dynamics.IsDiscreteLyapunovStable (ultradiscreteHopfStep 1) (1, -1) ∧
    Function.minimalPeriod (ultradiscreteHopfStep 1) (1, 1) = 7 ∧
    Function.minimalPeriod (ultradiscreteHopfStep 1) (1 / 15, 1) = 7 ∧
    (ultradiscreteHopfOrbit 1 (0, 5) 7 = (1, 1) ∧ AbsorbsToC 1 (0, 5)) ∧
    (ultradiscreteHopfOrbit 1 (0, 3) 7 = (1, 1) ∧ AbsorbsToC 1 (0, 3)) ∧
    (ultradiscreteHopfOrbit 1 (0, -3) 2 = (1, 1) ∧ AbsorbsToC 1 (0, -3)) ∧
    (ultradiscreteHopfOrbit 1 (0, -5) 2 = (1, 1) ∧ AbsorbsToC 1 (0, -5)) ∧
    (AbsorbsToCs 1 (1 / 15, 1) ∧
      ultradiscreteHopfOrbit 1 (17 / 15, 1) 6 = (1 / 15, 1) ∧ AbsorbsToCs 1 (17 / 15, 1)) := by
  have h1 : (0 : ℝ) < 1 := zero_lt_one
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [fixedPtI_apply] using isFixedPt_fixedPtI_of_pos h1
  · simpa [fixedPtI_apply] using not_isDiscreteLyapunovStable_fixedPtI_of_pos h1
  · simpa [cycleCPt_zero] using minimalPeriod_cycleCPt h1 0
  · simpa [cycleCsPt_zero] using minimalPeriod_cycleCsPt h1 0
  · have h51 : ultradiscreteHopfOrbit 1 (0, 5) 1 = (5, 1) := by
      rw [ultradiscreteHopfOrbit_succ, ultradiscreteHopfOrbit_zero, step_of_nonpos (by norm_num)]
    have h57 : ultradiscreteHopfOrbit 1 (0, 5) 7 = (1, 1) := by
      calc ultradiscreteHopfOrbit 1 (0, 5) 7
          = ultradiscreteHopfOrbit 1 (ultradiscreteHopfOrbit 1 (0, 5) 1) 6 :=
            ultradiscreteHopfOrbit_add 1 (0, 5) 1 6
        _ = ultradiscreteHopfOrbit 1 (5, 1) 6 := by rw [h51]
        _ = (1, 1) := ultradiscreteHopfOrbit_lineB_ge_five_fourths h1 (by norm_num)
    exact ⟨h57, ⟨7, h57 ▸ ⟨0, by simp⟩⟩⟩
  · have h31 : ultradiscreteHopfOrbit 1 (0, 3) 1 = (3, 1) := by
      rw [ultradiscreteHopfOrbit_succ, ultradiscreteHopfOrbit_zero, step_of_nonpos (by norm_num)]
    have h37 : ultradiscreteHopfOrbit 1 (0, 3) 7 = (1, 1) := by
      calc ultradiscreteHopfOrbit 1 (0, 3) 7
          = ultradiscreteHopfOrbit 1 (ultradiscreteHopfOrbit 1 (0, 3) 1) 6 :=
            ultradiscreteHopfOrbit_add 1 (0, 3) 1 6
        _ = ultradiscreteHopfOrbit 1 (3, 1) 6 := by rw [h31]
        _ = (1, 1) := ultradiscreteHopfOrbit_lineB_ge_five_fourths h1 (by norm_num)
    exact ⟨h37, ⟨7, h37 ▸ ⟨0, by simp⟩⟩⟩
  · have hm31 : ultradiscreteHopfOrbit 1 (0, -3) 1 = (-3, 1) := by
      rw [ultradiscreteHopfOrbit_succ, ultradiscreteHopfOrbit_zero, step_of_nonpos (by norm_num)]
    have hm32 : ultradiscreteHopfOrbit 1 (0, -3) 2 = (1, 1) := by
      rw [ultradiscreteHopfOrbit_succ, hm31, step_of_nonpos (by norm_num)]
    exact ⟨hm32, ⟨2, hm32 ▸ ⟨0, by simp⟩⟩⟩
  · have hm51 : ultradiscreteHopfOrbit 1 (0, -5) 1 = (-5, 1) := by
      rw [ultradiscreteHopfOrbit_succ, ultradiscreteHopfOrbit_zero, step_of_nonpos (by norm_num)]
    have hm52 : ultradiscreteHopfOrbit 1 (0, -5) 2 = (1, 1) := by
      rw [ultradiscreteHopfOrbit_succ, hm51, step_of_nonpos (by norm_num)]
    exact ⟨hm52, ⟨2, hm52 ▸ ⟨0, by simp⟩⟩⟩
  · refine ⟨?_, ?_, ?_⟩
    · simpa using absorbsToCs_of_lineB_exceptional h1 (Or.inl rfl)
    · simpa using ultradiscreteHopfOrbit_exceptional_six h1
    · simpa using absorbsToCs_of_lineB_exceptional h1 (Or.inr rfl)

end GlobalDichotomyAndStability

end Papers.arxiv_2103_16777

end
