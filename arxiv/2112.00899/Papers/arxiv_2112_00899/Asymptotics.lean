module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James East, Michael Hendriksen, Laurence
   Park, "On the enumeration of integer tetrahedra", arXiv:2112.00899,
   https://arxiv.org/abs/2112.00899. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_00899.Burnside
public import Papers.arxiv_2112_00899.DiameterBounds
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Asymptotic Conjectures, Nonemptiness, and Extrema–Ratio Bounds

Exact domain characterization, extrema and ratio functions, Burnside cardinality sandwich bounds,
and conjectural asymptotic equivalences from East–Hendriksen–Park, *"On the enumeration of
integer tetrahedra"* (`arXiv:2112.00899`), under standard Lean axioms:

1. **Exact parameter nonemptiness and domination**: exact characterizations `nonempty_Tn_iff` and
   `tn_pos_iff` (`n = 6 ∨ 9 ≤ n`, ruling out `n ≤ 5` and `n = 7, 8`), `nonempty_Td_iff` and
   `td_pos_iff` (`1 ≤ d`), together with `tnd_le_tn` and `tnd_le_td`.
2. **Extrema and ratios**: `muN`, `dStarN`, `rhoN` for fixed perimeter, and `muD`, `nStarD`,
   `rhoD` for fixed diameter, together with domain-guarded maximizing identities and `1 ≤ rhoN`,
   `1 ≤ rhoD`.
3. **Asymptotic bounds and conjectures**: unconditional Burnside sandwich bounds
   `card_Tn_le_twentyFour_mul_tn` and `twentyFour_mul_tn_le_card_Tn_add`, open asymptotic
   conjecture predicates `ConjAsympTn`, `ConjAsympCardTn`, `ConjAsympTd`, `ConjAsympRhoN`,
   `ConjAsympRhoD`, `ConjAsympTnViaRho`, `ConjAsympTdViaRho`, and unconditional equivalences
   linking them.

## Main declarations

- `nonempty_Tn_iff`, `tn_pos_iff`, `nonempty_Td_iff`, `td_pos_iff`, `tnd_pos_iff`,
  `tnd_le_tn`, `tnd_le_td`
- `muN`, `dStarN`, `rhoN`, `tnd_le_muN`, `muN_le_tn`, `muN_pos_iff`, `muN_seven`, `muN_eight`,
  `muN_eq_zero_of_seven_eight`, `dStarN_mem_Icc`, `tnd_dStarN_eq_muN`, `tn_eq_rhoN_mul_muN`,
  `one_le_rhoN`
- `muD`, `nStarD`, `rhoD`, `tnd_le_muD`, `muD_le_td`, `muD_pos_iff`, `nStarD_mem_Icc`,
  `tnd_nStarD_eq_muD`, `td_eq_rhoD_mul_muD`, `one_le_rhoD`
- `card_Tn_le_twentyFour_mul_tn`, `twentyFour_mul_tn_le_card_Tn_add`
- `ConjAsympTn`, `ConjAsympCardTn`, `ConjAsympTd`, `ConjAsympRhoN`, `ConjAsympRhoD`,
  `ConjAsympTnViaRho`, `ConjAsympTdViaRho`
- `tn_isEquivalent_card_Tn_div_twentyFour_of_tendsto`,
  `conjAsympTn_implies_tn_isEquivalent_card_div_twentyFour`, `conjAsympTn_iff_conjAsympCardTn`,
  `conjAsympTnViaRho_of_rhoN_muN`, `conjAsympTdViaRho_of_rhoD_muD`

## Source correspondence

- Section  and Lemma : `nonempty_Tn_iff`, `tn_pos_iff`,
  `nonempty_Td_iff`, `td_pos_iff`, `tnd_le_tn`, `tnd_le_td`.
- Subsection  (`\ref{c:as}`, `\ref{c:as2}`, Remark ,
  `\ref{e:td_con}`): `card_Tn_le_twentyFour_mul_tn`, `twentyFour_mul_tn_le_card_Tn_add`,
  `ConjAsympTn`, `ConjAsympCardTn`, `ConjAsympTd`,
  `tn_isEquivalent_card_Tn_div_twentyFour_of_tendsto`,
  `conjAsympTn_implies_tn_isEquivalent_card_div_twentyFour`, `conjAsympTn_iff_conjAsympCardTn`.
- Subsection  (`\ref{e:d*n*}`, `\ref{e:as_rho}`, `\ref{e:as_n}`, `\ref{e:as_d}`):
  `muN`, `dStarN`, `rhoN`, `muD`, `nStarD`, `rhoD`, `ConjAsympRhoN`, `ConjAsympRhoD`,
  `ConjAsympTnViaRho`, `ConjAsympTdViaRho`, `conjAsympTnViaRho_of_rhoN_muN`,
  `conjAsympTdViaRho_of_rhoD_muD`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_00899

open Asymptotics Filter

/-! ### 1. Exact parameter nonemptiness and perimeter–diameter partitions -/

private lemma nonempty_orbitQuotient_iff {G X : Type*} [Group G] [MulAction G X] :
    Nonempty (MulAction.orbitRel.Quotient G X) ↔ Nonempty X :=
  ⟨fun ⟨q⟩ ↦ Quotient.inductionOn' q fun x ↦ ⟨x⟩, fun ⟨x⟩ ↦ ⟨Quotient.mk _ x⟩⟩

private lemma natCard_orbitQuotient_pos_iff {G X : Type*} [Group G] [MulAction G X] [Finite X] :
    0 < Nat.card (MulAction.orbitRel.Quotient G X) ↔ Nonempty X := by
  let f : X → MulAction.orbitRel.Quotient G X := Quotient.mk _
  have hf : Function.Surjective f := fun q ↦ Quotient.inductionOn' q fun x ↦ ⟨x, rfl⟩
  let _ : Finite (MulAction.orbitRel.Quotient G X) := Finite.of_surjective f hf
  rw [Nat.card_pos_iff]
  exact ⟨fun ⟨h, _⟩ ↦ nonempty_orbitQuotient_iff.mp h,
    fun h ↦ ⟨nonempty_orbitQuotient_iff.mpr h, inferInstance⟩⟩

/-- There is at least one congruence class of perimeter `n` and diameter `d` iff `Tnd n d` is
nonempty. -/
theorem tnd_pos_iff (n d : ℕ) : 0 < tnd n d ↔ Nonempty (Tnd n d) := by
  rw [tnd_def]
  exact natCard_orbitQuotient_pos_iff

private def unifGraph1 (m : ℕ) (hm : 2 ≤ m) : K4EdgeGraph :=
  ⟨m, m, m, m + 1, m, m, by omega, by omega, by omega, by omega, by omega, by omega⟩

private lemma unifGraph1_mem_Tn (m : ℕ) (hm : 2 ≤ m) :
    CondT1 (6 * m + 1) (unifGraph1 m hm) ∧ CondT2_T6 (unifGraph1 m hm) := by
  refine ⟨by rw [condT1_def, K4EdgeGraph.perimeter_def]; dsimp [unifGraph1]; omega,
    by rw [condT2_def]; dsimp [unifGraph1]; omega,
    by rw [condT3_def]; dsimp [unifGraph1]; omega,
    by rw [condT4_def]; dsimp [unifGraph1]; omega,
    by rw [condT5_def]; dsimp [unifGraph1]; omega, ?_⟩
  rw [condT6_iff_condT6Int, condT6Int_def]
  dsimp only [unifGraph1]
  have hmZ : (2 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
  have hdiff :
      (4 * (m : ℤ) ^ 2 * (m : ℤ) ^ 2 - ((m : ℤ) ^ 2 + (m : ℤ) ^ 2 - (m : ℤ) ^ 2) ^ 2) *
        (4 * (m : ℤ) ^ 2 * (m : ℤ) ^ 2 - ((m : ℤ) ^ 2 + (m : ℤ) ^ 2 - (m : ℤ) ^ 2) ^ 2) -
      (2 * (m : ℤ) ^ 2 * (((m + 1 : ℕ) : ℤ) ^ 2 - (m : ℤ) ^ 2 - (m : ℤ) ^ 2) +
        ((m : ℤ) ^ 2 + (m : ℤ) ^ 2 - (m : ℤ) ^ 2) *
          ((m : ℤ) ^ 2 + (m : ℤ) ^ 2 - (m : ℤ) ^ 2)) ^ 2 =
      (m : ℤ) ^ 4 * (2 * (m : ℤ) ^ 2 + 4 * (m : ℤ) + 2) *
        (4 * (m : ℤ) ^ 2 - 4 * (m : ℤ) - 2) := by
    push_cast; ring
  have h1 : 0 < (m : ℤ) ^ 4 := by positivity
  have h2 : 0 < 2 * (m : ℤ) ^ 2 + 4 * (m : ℤ) + 2 := by positivity
  have h3 : 0 < 4 * (m : ℤ) ^ 2 - 4 * (m : ℤ) - 2 := by nlinarith
  have hpos : 0 < (m : ℤ) ^ 4 * (2 * (m : ℤ) ^ 2 + 4 * (m : ℤ) + 2) *
      (4 * (m : ℤ) ^ 2 - 4 * (m : ℤ) - 2) := mul_pos (mul_pos h1 h2) h3
  linarith only [hdiff, hpos]

private def unifGraph2 (m : ℕ) (hm : 2 ≤ m) : K4EdgeGraph :=
  ⟨m, m, m, m + 1, m + 1, m, by omega, by omega, by omega, by omega, by omega, by omega⟩

private lemma unifGraph2_mem_Tn (m : ℕ) (hm : 2 ≤ m) :
    CondT1 (6 * m + 2) (unifGraph2 m hm) ∧ CondT2_T6 (unifGraph2 m hm) := by
  refine ⟨by rw [condT1_def, K4EdgeGraph.perimeter_def]; dsimp [unifGraph2]; omega,
    by rw [condT2_def]; dsimp [unifGraph2]; omega,
    by rw [condT3_def]; dsimp [unifGraph2]; omega,
    by rw [condT4_def]; dsimp [unifGraph2]; omega,
    by rw [condT5_def]; dsimp [unifGraph2]; omega, ?_⟩
  rw [condT6_iff_condT6Int, condT6Int_def]
  dsimp only [unifGraph2]
  have hmZ : (2 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
  have hdiff :
      (4 * (m : ℤ) ^ 2 * (m : ℤ) ^ 2 - ((m : ℤ) ^ 2 + (m : ℤ) ^ 2 - (m : ℤ) ^ 2) ^ 2) *
        (4 * (m : ℤ) ^ 2 * (m : ℤ) ^ 2 -
          ((m : ℤ) ^ 2 + (m : ℤ) ^ 2 - ((m + 1 : ℕ) : ℤ) ^ 2) ^ 2) -
      (2 * (m : ℤ) ^ 2 * (((m + 1 : ℕ) : ℤ) ^ 2 - (m : ℤ) ^ 2 - (m : ℤ) ^ 2) +
        ((m : ℤ) ^ 2 + (m : ℤ) ^ 2 - (m : ℤ) ^ 2) *
          ((m : ℤ) ^ 2 + (m : ℤ) ^ 2 - ((m + 1 : ℕ) : ℤ) ^ 2)) ^ 2 =
      4 * (m : ℤ) ^ 4 *
        (2 * (m : ℤ) ^ 4 + 4 * (m : ℤ) ^ 3 - 2 * (m : ℤ) ^ 2 - 4 * (m : ℤ) - 1) := by
    push_cast; ring
  have hpoly : 0 < 2 * (m : ℤ) ^ 4 + 4 * (m : ℤ) ^ 3 - 2 * (m : ℤ) ^ 2 - 4 * (m : ℤ) - 1 := by
    have hfac :
        2 * (m : ℤ) ^ 4 + 4 * (m : ℤ) ^ 3 - 2 * (m : ℤ) ^ 2 - 4 * (m : ℤ) - 1 =
          2 * (m : ℤ) ^ 2 * ((m : ℤ) ^ 2 - 1) + 4 * (m : ℤ) * ((m : ℤ) ^ 2 - 1) - 1 := by ring
    have hsq : 3 ≤ (m : ℤ) ^ 2 - 1 := by nlinarith
    nlinarith
  have hpos : 0 < 4 * (m : ℤ) ^ 4 *
      (2 * (m : ℤ) ^ 4 + 4 * (m : ℤ) ^ 3 - 2 * (m : ℤ) ^ 2 - 4 * (m : ℤ) - 1) := by
    positivity
  linarith only [hdiff, hpos]

private def unifGraph3 (m : ℕ) (hm : 2 ≤ m) : K4EdgeGraph :=
  ⟨m, m, m, m + 1, m + 1, m + 1, by omega, by omega, by omega, by omega, by omega, by omega⟩

private lemma unifGraph3_mem_Tn (m : ℕ) (hm : 2 ≤ m) :
    CondT1 (6 * m + 3) (unifGraph3 m hm) ∧ CondT2_T6 (unifGraph3 m hm) := by
  refine ⟨by rw [condT1_def, K4EdgeGraph.perimeter_def]; dsimp [unifGraph3]; omega,
    by rw [condT2_def]; dsimp [unifGraph3]; omega,
    by rw [condT3_def]; dsimp [unifGraph3]; omega,
    by rw [condT4_def]; dsimp [unifGraph3]; omega,
    by rw [condT5_def]; dsimp [unifGraph3]; omega, ?_⟩
  rw [condT6_iff_condT6Int, condT6Int_def]
  dsimp only [unifGraph3]
  have hmZ : (2 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
  have hdiff :
      (4 * (m : ℤ) ^ 2 * (m : ℤ) ^ 2 - ((m : ℤ) ^ 2 + (m : ℤ) ^ 2 - (m : ℤ) ^ 2) ^ 2) *
        (4 * (m : ℤ) ^ 2 * ((m + 1 : ℕ) : ℤ) ^ 2 -
          ((m : ℤ) ^ 2 + ((m + 1 : ℕ) : ℤ) ^ 2 - ((m + 1 : ℕ) : ℤ) ^ 2) ^ 2) -
      (2 * (m : ℤ) ^ 2 * (((m + 1 : ℕ) : ℤ) ^ 2 - (m : ℤ) ^ 2 - ((m + 1 : ℕ) : ℤ) ^ 2) +
        ((m : ℤ) ^ 2 + (m : ℤ) ^ 2 - (m : ℤ) ^ 2) *
          ((m : ℤ) ^ 2 + ((m + 1 : ℕ) : ℤ) ^ 2 - ((m + 1 : ℕ) : ℤ) ^ 2)) ^ 2 =
      4 * (m : ℤ) ^ 6 * (2 * (m : ℤ) ^ 2 + 6 * (m : ℤ) + 3) := by
    push_cast; ring
  have hpos : 0 < 4 * (m : ℤ) ^ 6 * (2 * (m : ℤ) ^ 2 + 6 * (m : ℤ) + 3) := by positivity
  linarith only [hdiff, hpos]

private def unifGraph4 (m : ℕ) (hm : 2 ≤ m) : K4EdgeGraph :=
  ⟨m, m + 1, m + 1, m, m + 1, m + 1, by omega, by omega, by omega, by omega, by omega, by omega⟩

private lemma unifGraph4_mem_Tn (m : ℕ) (hm : 2 ≤ m) :
    CondT1 (6 * m + 4) (unifGraph4 m hm) ∧ CondT2_T6 (unifGraph4 m hm) := by
  refine ⟨by rw [condT1_def, K4EdgeGraph.perimeter_def]; dsimp [unifGraph4]; omega,
    by rw [condT2_def]; dsimp [unifGraph4]; omega,
    by rw [condT3_def]; dsimp [unifGraph4]; omega,
    by rw [condT4_def]; dsimp [unifGraph4]; omega,
    by rw [condT5_def]; dsimp [unifGraph4]; omega, ?_⟩
  rw [condT6_iff_condT6Int, condT6Int_def]
  dsimp only [unifGraph4]
  have hmZ : (2 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
  have hdiff :
      (4 * (m : ℤ) ^ 2 * ((m + 1 : ℕ) : ℤ) ^ 2 -
          ((m : ℤ) ^ 2 + ((m + 1 : ℕ) : ℤ) ^ 2 - ((m + 1 : ℕ) : ℤ) ^ 2) ^ 2) *
        (4 * (m : ℤ) ^ 2 * ((m + 1 : ℕ) : ℤ) ^ 2 -
          ((m : ℤ) ^ 2 + ((m + 1 : ℕ) : ℤ) ^ 2 - ((m + 1 : ℕ) : ℤ) ^ 2) ^ 2) -
      (2 * (m : ℤ) ^ 2 * ((m : ℤ) ^ 2 - ((m + 1 : ℕ) : ℤ) ^ 2 - ((m + 1 : ℕ) : ℤ) ^ 2) +
        ((m : ℤ) ^ 2 + ((m + 1 : ℕ) : ℤ) ^ 2 - ((m + 1 : ℕ) : ℤ) ^ 2) *
          ((m : ℤ) ^ 2 + ((m + 1 : ℕ) : ℤ) ^ 2 - ((m + 1 : ℕ) : ℤ) ^ 2)) ^ 2 =
      8 * (m : ℤ) ^ 6 * ((m : ℤ) ^ 2 + 4 * (m : ℤ) + 2) := by
    push_cast; ring
  have hpos : 0 < 8 * (m : ℤ) ^ 6 * ((m : ℤ) ^ 2 + 4 * (m : ℤ) + 2) := by positivity
  linarith only [hdiff, hpos]

private def unifGraph5 (m : ℕ) (hm : 2 ≤ m) : K4EdgeGraph :=
  ⟨m + 1, m + 1, m + 1, m, m + 1, m + 1,
    by omega, by omega, by omega, by omega, by omega, by omega⟩

private lemma unifGraph5_mem_Tn (m : ℕ) (hm : 2 ≤ m) :
    CondT1 (6 * m + 5) (unifGraph5 m hm) ∧ CondT2_T6 (unifGraph5 m hm) := by
  have hp : CondT1 (6 * m + 5) (unifGraph5 m hm) := by
    rw [condT1_def, K4EdgeGraph.perimeter_def]; dsimp [unifGraph5]; omega
  have hd : (unifGraph5 m hm).diameter = m + 1 := by
    rw [K4EdgeGraph.diameter_def]; dsimp [unifGraph5]; omega
  have hstab : 2 * (6 * (m + 1) - (unifGraph5 m hm).perimeter) ≤ m + 1 := by
    rw [show (unifGraph5 m hm).perimeter = 6 * m + 5 from hp]; omega
  exact ⟨hp, condT2_T6_of_two_mul_sub_le_diameter hd (by omega) hstab⟩

/-- Exact characterization of perimeters `n` admitting at least one integer tetrahedron:
`Tn n` is nonempty iff `n = 6` or `9 ≤ n`. -/
theorem nonempty_Tn_iff (n : ℕ) : Nonempty (Tn n) ↔ n = 6 ∨ 9 ≤ n := by
  constructor
  · rintro ⟨G⟩
    have h1 := three_mul_diameter_add_three_le_of_mem_Tn G
    have h2 := le_six_mul_diameter_of_mem_Tn G
    omega
  · intro hn
    rcases hn with rfl | hn9
    · have hmem := equilateralGraph_mem_Tnd 1 le_rfl
      exact ⟨⟨equilateralGraph 1 le_rfl, by simpa using hmem.1, hmem.2.2⟩⟩
    · by_cases h9 : n = 9
      · subst h9
        have hmem := thinEqGraph_mem_Tnd 2 (by decide)
        exact ⟨⟨thinEqGraph 2 (by decide), by simpa using hmem.1, hmem.2.2⟩⟩
      · by_cases h10 : n = 10
        · subst h10
          let G : K4EdgeGraph := ⟨2, 1, 2, 2, 1, 2,
            by decide, by decide, by decide, by decide, by decide, by decide⟩
          exact ⟨⟨G, by decide, by decide⟩⟩
        · by_cases h11 : n = 11
          · subst h11
            let G : K4EdgeGraph := ⟨2, 2, 2, 2, 2, 1,
              by decide, by decide, by decide, by decide, by decide, by decide⟩
            exact ⟨⟨G, by decide, by decide⟩⟩
          · have h12 : 12 ≤ n := by omega
            let m : ℕ := n / 6
            let r : ℕ := n % 6
            have hm : 2 ≤ m := by omega
            have hmr : 6 * m + r = n := by omega
            have hr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 := by omega
            rcases hr with hr | hr | hr | hr | hr | hr
            · have hm1 : 1 ≤ m := by omega
              have hmem := equilateralGraph_mem_Tnd m hm1
              exact ⟨⟨equilateralGraph m hm1,
                by rw [condT1_def, equilateralGraph_perimeter]; omega, hmem.2.2⟩⟩
            · have hmem := unifGraph1_mem_Tn m hm
              exact ⟨⟨unifGraph1 m hm, by rw [← hmr, hr]; exact hmem.1, hmem.2⟩⟩
            · have hmem := unifGraph2_mem_Tn m hm
              exact ⟨⟨unifGraph2 m hm, by rw [← hmr, hr]; exact hmem.1, hmem.2⟩⟩
            · have hmem := unifGraph3_mem_Tn m hm
              exact ⟨⟨unifGraph3 m hm, by rw [← hmr, hr]; exact hmem.1, hmem.2⟩⟩
            · have hmem := unifGraph4_mem_Tn m hm
              exact ⟨⟨unifGraph4 m hm, by rw [← hmr, hr]; exact hmem.1, hmem.2⟩⟩
            · have hmem := unifGraph5_mem_Tn m hm
              exact ⟨⟨unifGraph5 m hm, by rw [← hmr, hr]; exact hmem.1, hmem.2⟩⟩

/-- Exact characterization of positive perimeter counts: `0 < tn n ↔ n = 6 ∨ 9 ≤ n`. -/
theorem tn_pos_iff (n : ℕ) : 0 < tn n ↔ n = 6 ∨ 9 ≤ n := by
  rw [tn_def, natCard_orbitQuotient_pos_iff]
  exact nonempty_Tn_iff n

/-- Exact characterization of diameters `d` admitting at least one integer tetrahedron:
`Td d` is nonempty iff `1 ≤ d`. -/
theorem nonempty_Td_iff (d : ℕ) : Nonempty (Td d) ↔ 1 ≤ d := by
  constructor
  · rintro ⟨G⟩
    have hA : G.1.A ≤ G.1.diameter := G.1.edge_le_diameter 1 2
    have hpos := G.1.hA
    have hd : G.1.diameter = d := G.2.1
    omega
  · intro hd
    have hmem := equilateralGraph_mem_Tnd d hd
    exact ⟨⟨equilateralGraph d hd, hmem.2.1, hmem.2.2⟩⟩

/-- Exact characterization of positive diameter counts: `0 < td d ↔ 1 ≤ d`. -/
theorem td_pos_iff (d : ℕ) : 0 < td d ↔ 1 ≤ d := by
  rw [td_def, natCard_orbitQuotient_pos_iff]
  exact nonempty_Td_iff d

private lemma natCard_le_of_injective {A B : Type*} [Finite A] [Finite B]
    (f : A → B) (hf : Function.Injective f) : Nat.card A ≤ Nat.card B := by
  classical
  let _ := Fintype.ofFinite A
  let _ := Fintype.ofFinite B
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact Fintype.card_le_of_injective f hf

private lemma finite_tetClassPerimeter (n : ℕ) : Finite (TetClassPerimeter n) :=
  Finite.of_equiv _ (tetClassPerimeterEquiv n).symm

private lemma finite_tetClassDiameter (d : ℕ) : Finite (TetClassDiameter d) :=
  Finite.of_equiv _ (tetClassDiameterEquiv d).symm

private lemma finite_tetClassPerimDiam (n d : ℕ) : Finite (TetClassPerimDiam n d) :=
  Finite.of_equiv _ (tetClassPerimDiamEquiv n d).symm

/-- For every perimeter `n` and diameter `d`, `tnd n d ≤ tn n`. -/
theorem tnd_le_tn (n d : ℕ) : tnd n d ≤ tn n := by
  have _ := finite_tetClassPerimDiam n d
  have _ := finite_tetClassPerimeter n
  rw [tnd_eq_card_tetClassPerimDiam, tn_eq_card_tetClassPerimeter]
  exact natCard_le_of_injective (fun C : TetClassPerimDiam n d ↦ ⟨C.1, C.2.1⟩)
    fun _ _ h ↦ Subtype.ext (congrArg (fun z : TetClassPerimeter n ↦ z.1) h)

/-- For every perimeter `n` and diameter `d`, `tnd n d ≤ td d`. -/
theorem tnd_le_td (n d : ℕ) : tnd n d ≤ td d := by
  have _ := finite_tetClassPerimDiam n d
  have _ := finite_tetClassDiameter d
  rw [tnd_eq_card_tetClassPerimDiam, td_eq_card_tetClassDiameter]
  exact natCard_le_of_injective (fun C : TetClassPerimDiam n d ↦ ⟨C.1, C.2.2⟩)
    fun _ _ h ↦ Subtype.ext (congrArg (fun z : TetClassDiameter d ↦ z.1) h)

/-! ### 2. Extrema and ratios for fixed perimeter and fixed diameter -/

/-- Maximum number of congruence classes of integer tetrahedra of perimeter `n` and fixed
diameter, `max_d tnd n d`. -/
@[expose] noncomputable def muN (n : ℕ) : ℕ :=
  (Finset.Icc ((n + 5) / 6) ((n - 3) / 3)).sup (fun d ↦ tnd n d)

/-- Definitional unfolding of `muN`. -/
theorem muN_def (n : ℕ) :
    muN n = (Finset.Icc ((n + 5) / 6) ((n - 3) / 3)).sup (fun d ↦ tnd n d) := rfl

/-- For every `d : ℕ`, `tnd n d ≤ muN n`. -/
theorem tnd_le_muN (n d : ℕ) : tnd n d ≤ muN n := by
  by_cases h0 : tnd n d = 0
  · rw [h0]; exact Nat.zero_le _
  · have hpos : 0 < tnd n d := Nat.pos_of_ne_zero h0
    have hbounds := Tnd_nonempty_nat_bounds ((tnd_pos_iff n d).mp hpos)
    exact Finset.le_sup (f := fun d ↦ tnd n d) (Finset.mem_Icc.mpr hbounds)

/-- For every perimeter `n`, `muN n ≤ tn n`. -/
theorem muN_le_tn (n : ℕ) : muN n ≤ tn n :=
  Finset.sup_le fun d _ ↦ tnd_le_tn n d

/-- `muN n` is strictly positive iff `n = 6` or `9 ≤ n`. -/
theorem muN_pos_iff (n : ℕ) : 0 < muN n ↔ n = 6 ∨ 9 ≤ n := by
  constructor
  · intro h
    exact (tn_pos_iff n).mp (lt_of_lt_of_le h (muN_le_tn n))
  · intro hn
    obtain ⟨G⟩ := (nonempty_Tn_iff n).mpr hn
    let d := G.1.diameter
    have hpos : 0 < tnd n d := (tnd_pos_iff n d).mpr ⟨⟨G.1, G.2.1, rfl, G.2.2⟩⟩
    exact lt_of_lt_of_le hpos (tnd_le_muN n d)

/-- At perimeter `7`, `muN 7 = 0`. -/
theorem muN_seven : muN 7 = 0 := by
  rw [muN_def, show Finset.Icc ((7 + 5) / 6) ((7 - 3) / 3) = ∅ by decide]
  rfl

/-- At perimeter `8`, `muN 8 = 0`. -/
theorem muN_eight : muN 8 = 0 := by
  rw [muN_def, show Finset.Icc ((8 + 5) / 6) ((8 - 3) / 3) = ∅ by decide]
  rfl

/-- At the exceptional gap perimeters `7` and `8`, `muN n = 0`. -/
theorem muN_eq_zero_of_seven_eight {n : ℕ} (hn : n = 7 ∨ n = 8) : muN n = 0 := by
  rcases hn with rfl | rfl
  · exact muN_seven
  · exact muN_eight

/-- `muN n = 0` iff `¬ (n = 6 ∨ 9 ≤ n)`. -/
theorem muN_eq_zero_iff (n : ℕ) : muN n = 0 ↔ ¬ (n = 6 ∨ 9 ≤ n) := by
  rw [← muN_pos_iff]
  omega

/-- Existence of a maximizing diameter in `[(n + 5) / 6, (n - 3) / 3]` when `n = 6` or `9 ≤ n`. -/
theorem exists_mem_Icc_tnd_eq_muN {n : ℕ} (hn : n = 6 ∨ 9 ≤ n) :
    ∃ d ∈ Finset.Icc ((n + 5) / 6) ((n - 3) / 3), tnd n d = muN n := by
  have hle : (n + 5) / 6 ≤ (n - 3) / 3 := by omega
  have hne : (Finset.Icc ((n + 5) / 6) ((n - 3) / 3)).Nonempty :=
    ⟨(n + 5) / 6, Finset.mem_Icc.mpr ⟨le_rfl, hle⟩⟩
  obtain ⟨d, hd, heq⟩ := Finset.exists_mem_eq_sup _ hne (fun d ↦ tnd n d)
  exact ⟨d, hd, heq.symm⟩

/-- Canonical diameter maximizing `tnd n d` for perimeter `n` (`0` when `¬ (n = 6 ∨ 9 ≤ n)`). -/
@[expose] noncomputable def dStarN (n : ℕ) : ℕ :=
  if hn : n = 6 ∨ 9 ≤ n then Classical.choose (exists_mem_Icc_tnd_eq_muN hn) else 0

/-- Definitional unfolding of `dStarN`. -/
theorem dStarN_def (n : ℕ) :
    dStarN n = if hn : n = 6 ∨ 9 ≤ n then
      Classical.choose (exists_mem_Icc_tnd_eq_muN hn) else 0 := rfl

/-- Outside the nonempty perimeter domain `n = 6 ∨ 9 ≤ n`, `dStarN n = 0`. -/
theorem dStarN_eq_zero_of_not {n : ℕ} (hn : ¬ (n = 6 ∨ 9 ≤ n)) : dStarN n = 0 :=
  dite_eq_right hn

/-- For `n = 6` or `9 ≤ n`, `dStarN n` lies in the valid diameter range
`Finset.Icc ((n + 5) / 6) ((n - 3) / 3)`. -/
theorem dStarN_mem_Icc {n : ℕ} (hn : n = 6 ∨ 9 ≤ n) :
    dStarN n ∈ Finset.Icc ((n + 5) / 6) ((n - 3) / 3) := by
  rw [dStarN_def, dite_eq_left hn]
  exact (Classical.choose_spec (exists_mem_Icc_tnd_eq_muN hn)).1

/-- For `n = 6` or `9 ≤ n`, `dStarN n` attains `muN n`. -/
theorem tnd_dStarN_eq_muN {n : ℕ} (hn : n = 6 ∨ 9 ≤ n) : tnd n (dStarN n) = muN n := by
  rw [dStarN_def, dite_eq_left hn]
  exact (Classical.choose_spec (exists_mem_Icc_tnd_eq_muN hn)).2

/-- Ratio `tn n / muN n` as a real number (totalized to `0` when `muN n = 0`). -/
@[expose] noncomputable def rhoN (n : ℕ) : ℝ := (tn n : ℝ) / (muN n : ℝ)

/-- Definitional unfolding of `rhoN`. -/
theorem rhoN_def (n : ℕ) : rhoN n = (tn n : ℝ) / (muN n : ℝ) := rfl

/-- On the nonempty perimeter domain `n = 6 ∨ 9 ≤ n`, `(tn n : ℝ) = rhoN n * (muN n : ℝ)`. -/
theorem tn_eq_rhoN_mul_muN {n : ℕ} (hn : n = 6 ∨ 9 ≤ n) :
    (tn n : ℝ) = rhoN n * (muN n : ℝ) := by
  have hpos : 0 < muN n := (muN_pos_iff n).mpr hn
  have hne : (muN n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hpos).ne'
  rw [rhoN_def, div_mul_cancel₀ _ hne]

/-- On the nonempty perimeter domain `n = 6 ∨ 9 ≤ n`, `1 ≤ rhoN n`. -/
theorem one_le_rhoN {n : ℕ} (hn : n = 6 ∨ 9 ≤ n) : 1 ≤ rhoN n := by
  have hpos : (0 : ℝ) < (muN n : ℝ) := Nat.cast_pos.mpr ((muN_pos_iff n).mpr hn)
  have hle : (muN n : ℝ) ≤ (tn n : ℝ) := Nat.cast_le.mpr (muN_le_tn n)
  rw [rhoN_def]
  exact (one_le_div hpos).mpr hle

/-- Maximum number of congruence classes of integer tetrahedra of diameter `d` and fixed
perimeter, `max_n tnd n d`. -/
@[expose] noncomputable def muD (d : ℕ) : ℕ :=
  (Finset.Icc (3 * d + 3) (6 * d)).sup (fun n ↦ tnd n d)

/-- Definitional unfolding of `muD`. -/
theorem muD_def (d : ℕ) : muD d = (Finset.Icc (3 * d + 3) (6 * d)).sup (fun n ↦ tnd n d) := rfl

/-- At diameter `0`, `muD 0 = 0`. -/
theorem muD_zero : muD 0 = 0 := by
  rw [muD_def, show Finset.Icc (3 * 0 + 3) (6 * 0) = ∅ by decide]
  rfl

/-- For every `n : ℕ`, `tnd n d ≤ muD d`. -/
theorem tnd_le_muD (n d : ℕ) : tnd n d ≤ muD d := by
  by_cases h0 : tnd n d = 0
  · rw [h0]; exact Nat.zero_le _
  · have hpos : 0 < tnd n d := Nat.pos_of_ne_zero h0
    have hbounds := (Tnd_nonempty_bounds ((tnd_pos_iff n d).mp hpos)).1
    exact Finset.le_sup (f := fun n ↦ tnd n d) (Finset.mem_Icc.mpr hbounds)

/-- For every diameter `d`, `muD d ≤ td d`. -/
theorem muD_le_td (d : ℕ) : muD d ≤ td d :=
  Finset.sup_le fun n _ ↦ tnd_le_td n d

/-- `muD d` is strictly positive iff `1 ≤ d`. -/
theorem muD_pos_iff (d : ℕ) : 0 < muD d ↔ 1 ≤ d := by
  constructor
  · intro h
    exact (td_pos_iff d).mp (lt_of_lt_of_le h (muD_le_td d))
  · intro hd
    have hmem := equilateralGraph_mem_Tnd d hd
    have hpos : 0 < tnd (6 * d) d := (tnd_pos_iff (6 * d) d).mpr ⟨⟨equilateralGraph d hd, hmem⟩⟩
    exact lt_of_lt_of_le hpos (tnd_le_muD (6 * d) d)

/-- For every `1 ≤ d`, `0 < muD d`. -/
theorem muD_pos {d : ℕ} (hd : 1 ≤ d) : 0 < muD d :=
  (muD_pos_iff d).mpr hd

/-- Existence of a maximizing perimeter in `[3 * d + 3, 6 * d]` when `1 ≤ d`. -/
theorem exists_mem_Icc_tnd_eq_muD {d : ℕ} (hd : 1 ≤ d) :
    ∃ n ∈ Finset.Icc (3 * d + 3) (6 * d), tnd n d = muD d := by
  have hle : 3 * d + 3 ≤ 6 * d := by omega
  have hne : (Finset.Icc (3 * d + 3) (6 * d)).Nonempty :=
    ⟨3 * d + 3, Finset.mem_Icc.mpr ⟨le_rfl, hle⟩⟩
  obtain ⟨n, hn, heq⟩ := Finset.exists_mem_eq_sup _ hne (fun n ↦ tnd n d)
  exact ⟨n, hn, heq.symm⟩

/-- Canonical perimeter maximizing `tnd n d` for diameter `d` (`0` when `d = 0`). -/
@[expose] noncomputable def nStarD (d : ℕ) : ℕ :=
  if hd : 1 ≤ d then Classical.choose (exists_mem_Icc_tnd_eq_muD hd) else 0

/-- Definitional unfolding of `nStarD`. -/
theorem nStarD_def (d : ℕ) :
    nStarD d = if hd : 1 ≤ d then Classical.choose (exists_mem_Icc_tnd_eq_muD hd) else 0 := rfl

/-- At diameter `0`, `nStarD 0 = 0`. -/
theorem nStarD_zero : nStarD 0 = 0 :=
  dite_eq_right (by decide)

/-- For `1 ≤ d`, `nStarD d` lies in the valid perimeter range `Finset.Icc (3 * d + 3) (6 * d)`. -/
theorem nStarD_mem_Icc {d : ℕ} (hd : 1 ≤ d) :
    nStarD d ∈ Finset.Icc (3 * d + 3) (6 * d) := by
  rw [nStarD_def, dite_eq_left hd]
  exact (Classical.choose_spec (exists_mem_Icc_tnd_eq_muD hd)).1

/-- For `1 ≤ d`, `nStarD d` attains `muD d`. -/
theorem tnd_nStarD_eq_muD {d : ℕ} (hd : 1 ≤ d) : tnd (nStarD d) d = muD d := by
  rw [nStarD_def, dite_eq_left hd]
  exact (Classical.choose_spec (exists_mem_Icc_tnd_eq_muD hd)).2

/-- Ratio `td d / muD d` as a real number (totalized to `0` at `d = 0`). -/
@[expose] noncomputable def rhoD (d : ℕ) : ℝ := (td d : ℝ) / (muD d : ℝ)

/-- Definitional unfolding of `rhoD`. -/
theorem rhoD_def (d : ℕ) : rhoD d = (td d : ℝ) / (muD d : ℝ) := rfl

/-- For `1 ≤ d`, `(td d : ℝ) = rhoD d * (muD d : ℝ)`. -/
theorem td_eq_rhoD_mul_muD {d : ℕ} (hd : 1 ≤ d) : (td d : ℝ) = rhoD d * (muD d : ℝ) := by
  have hpos : 0 < muD d := muD_pos hd
  have hne : (muD d : ℝ) ≠ 0 := (Nat.cast_pos.mpr hpos).ne'
  rw [rhoD_def, div_mul_cancel₀ _ hne]

/-- For `1 ≤ d`, `1 ≤ rhoD d`. -/
theorem one_le_rhoD {d : ℕ} (hd : 1 ≤ d) : 1 ≤ rhoD d := by
  have hpos : (0 : ℝ) < (muD d : ℝ) := Nat.cast_pos.mpr (muD_pos hd)
  have hle : (muD d : ℝ) ≤ (td d : ℝ) := Nat.cast_le.mpr (muD_le_td d)
  rw [rhoD_def]
  exact (one_le_div hpos).mpr hle

/-! ### 3. Burnside sandwich bounds, asymptotic conjectures, and equivalences -/

private lemma sum_fix_split_one (n : ℕ) :
    ∑ σ : Equiv.Perm (Fin 4), fix n σ =
      Nat.card (Tn n) + ∑ σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin 4)), fix n σ := by
  rw [← Finset.add_sum_erase Finset.univ (fun σ ↦ fix n σ) (Finset.mem_univ 1),
    ← permId4_def, fix_permId4_eq_card_Tn]

/-- Every element of `Tn n` contributes to `24 * tn n`, yielding `Nat.card (Tn n) ≤ 24 * tn n`.
-/
theorem card_Tn_le_twentyFour_mul_tn (n : ℕ) : Nat.card (Tn n) ≤ 24 * tn n := by
  rw [twentyFour_mul_tn_eq_sum_fix, sum_fix_split_one]
  exact Nat.le_add_right _ _

/-- Burnside error bound `24 * tn n ≤ Nat.card (Tn n) + 23 * n ^ 4` from the `23` non-identity
permutations in `Equiv.Perm (Fin 4)`. -/
theorem twentyFour_mul_tn_le_card_Tn_add (n : ℕ) :
    24 * tn n ≤ Nat.card (Tn n) + 23 * n ^ 4 := by
  rw [twentyFour_mul_tn_eq_sum_fix, sum_fix_split_one]
  refine Nat.add_le_add_left ?_ _
  have hsum : ∑ σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin 4)), fix n σ ≤
      ∑ _ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin 4)), n ^ 4 :=
    Finset.sum_le_sum fun σ hσ ↦ fix_le_pow_four_of_ne_one (Finset.ne_of_mem_erase hσ)
  have hcard : (Finset.univ.erase (1 : Equiv.Perm (Fin 4))).card = 23 := by decide
  simpa [Finset.sum_const, hcard, smul_eq_mul] using hsum

/-- Tentative asymptotic conjecture for `tn`: `tn n ~ n ^ 5 / 229024` as `n → ∞`, with the
numerical denominator `229024` chosen tentatively from computational data. -/
@[expose] def ConjAsympTn : Prop :=
  (fun n : ℕ ↦ (tn n : ℝ)) ~[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ 5 / 229024)

/-- Definitional unfolding of `ConjAsympTn`. -/
theorem conjAsympTn_def :
    ConjAsympTn =
      ((fun n : ℕ ↦ (tn n : ℝ)) ~[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ 5 / 229024)) := rfl

/-- Equivalent tentative asymptotic conjecture for `Nat.card (Tn n)`:
`Nat.card (Tn n) ~ 3 * n ^ 5 / 28628` as `n → ∞` (with `229024 / 24 = 28628 / 3` tentative). -/
@[expose] def ConjAsympCardTn : Prop :=
  (fun n : ℕ ↦ (Nat.card (Tn n) : ℝ)) ~[Filter.atTop] (fun n : ℕ ↦ 3 * (n : ℝ) ^ 5 / 28628)

/-- Definitional unfolding of `ConjAsympCardTn`. -/
theorem conjAsympCardTn_def :
    ConjAsympCardTn =
      ((fun n : ℕ ↦ (Nat.card (Tn n) : ℝ)) ~[Filter.atTop]
        (fun n : ℕ ↦ 3 * (n : ℝ) ^ 5 / 28628)) := rfl

/-- Tentative asymptotic conjecture for `td`: `td d ~ (103 / 1000) * (d ^ 5 / 4)` as `d → ∞`,
approximated in the source as `d ^ 5 / 38.835`. -/
@[expose] def ConjAsympTd : Prop :=
  (fun d : ℕ ↦ (td d : ℝ)) ~[Filter.atTop] (fun d : ℕ ↦ (103 : ℝ) / 1000 * ((d : ℝ) ^ 5 / 4))

/-- Definitional unfolding of `ConjAsympTd`. -/
theorem conjAsympTd_def :
    ConjAsympTd =
      ((fun d : ℕ ↦ (td d : ℝ)) ~[Filter.atTop]
        (fun d : ℕ ↦ (103 : ℝ) / 1000 * ((d : ℝ) ^ 5 / 4))) := rfl

/-- Tentative asymptotic conjecture for `rhoN`: `rhoN n ~ 0.07122 * n` as `n → ∞`, where
`0.07122` is an empirical numerical approximation. -/
@[expose] def ConjAsympRhoN : Prop :=
  (fun n : ℕ ↦ rhoN n) ~[Filter.atTop] (fun n : ℕ ↦ (0.07122 : ℝ) * (n : ℝ))

/-- Definitional unfolding of `ConjAsympRhoN`. -/
theorem conjAsympRhoN_def :
    ConjAsympRhoN =
      ((fun n : ℕ ↦ rhoN n) ~[Filter.atTop] (fun n : ℕ ↦ (0.07122 : ℝ) * (n : ℝ))) := rfl

/-- Tentative asymptotic conjecture for `rhoD`: `rhoD d ~ 1.1657 * d` as `d → ∞`, where
`1.1657` is an empirical numerical approximation. -/
@[expose] def ConjAsympRhoD : Prop :=
  (fun d : ℕ ↦ rhoD d) ~[Filter.atTop] (fun d : ℕ ↦ (1.1657 : ℝ) * (d : ℝ))

/-- Definitional unfolding of `ConjAsympRhoD`. -/
theorem conjAsympRhoD_def :
    ConjAsympRhoD =
      ((fun d : ℕ ↦ rhoD d) ~[Filter.atTop] (fun d : ℕ ↦ (1.1657 : ℝ) * (d : ℝ))) := rfl

/-- Speculative asymptotic formula for `tn` obtained by multiplying the empirical approximations for
`rhoN` and `muN`, namely `0.07122 * n * (n ^ 4 / 16310.5)` (approximated numerically as
`n ^ 5 / 229016`). -/
@[expose] def ConjAsympTnViaRho : Prop :=
  (fun n : ℕ ↦ (tn n : ℝ)) ~[Filter.atTop]
    (fun n : ℕ ↦ (0.07122 : ℝ) * (n : ℝ) * ((n : ℝ) ^ 4 / 16310.5))

/-- Definitional unfolding of `ConjAsympTnViaRho`. -/
theorem conjAsympTnViaRho_def :
    ConjAsympTnViaRho =
      ((fun n : ℕ ↦ (tn n : ℝ)) ~[Filter.atTop]
        (fun n : ℕ ↦ (0.07122 : ℝ) * (n : ℝ) * ((n : ℝ) ^ 4 / 16310.5))) := rfl

/-- Speculative asymptotic formula for `td` obtained by multiplying the empirical approximations for
`rhoD` and `muD`, namely `1.1657 * d * (d ^ 4 / 45.301)` (approximated numerically as
`d ^ 5 / 38.86`). -/
@[expose] def ConjAsympTdViaRho : Prop :=
  (fun d : ℕ ↦ (td d : ℝ)) ~[Filter.atTop]
    (fun d : ℕ ↦ (1.1657 : ℝ) * (d : ℝ) * ((d : ℝ) ^ 4 / 45.301))

/-- Definitional unfolding of `ConjAsympTdViaRho`. -/
theorem conjAsympTdViaRho_def :
    ConjAsympTdViaRho =
      ((fun d : ℕ ↦ (td d : ℝ)) ~[Filter.atTop]
        (fun d : ℕ ↦ (1.1657 : ℝ) * (d : ℝ) * ((d : ℝ) ^ 4 / 45.301))) := rfl

/-- If `n ^ 4 / tn n → 0`, then almost all integer tetrahedra have trivial symmetry group:
`tn n ~ Nat.card (Tn n) / 24` as `n → ∞`. -/
theorem tn_isEquivalent_card_Tn_div_twentyFour_of_tendsto
    (h : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 4 / (tn n : ℝ)) Filter.atTop (nhds 0)) :
    (fun n : ℕ ↦ (tn n : ℝ)) ~[Filter.atTop] (fun n : ℕ ↦ (Nat.card (Tn n) : ℝ) / 24) := by
  have hratio : Filter.Tendsto (fun n : ℕ ↦ ((Nat.card (Tn n) : ℝ) / 24) / (tn n : ℝ))
      Filter.atTop (nhds 1) := by
    have hlow : Filter.Tendsto (fun n : ℕ ↦ 1 - (23 : ℝ) / 24 * ((n : ℝ) ^ 4 / (tn n : ℝ)))
        Filter.atTop (nhds 1) := by
      have h0 := (tendsto_const_nhds (x := (23 : ℝ) / 24)).mul h
      have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub h0
      simpa using h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
    · refine Filter.eventually_atTop.mpr ⟨9, fun n hn ↦ ?_⟩
      have htn_pos : (0 : ℝ) < (tn n : ℝ) :=
        Nat.cast_pos.mpr ((tn_pos_iff n).mpr (Or.inr hn))
      have h24 : 24 * (tn n : ℝ) ≤ (Nat.card (Tn n) : ℝ) + 23 * (n : ℝ) ^ 4 := by
        exact_mod_cast twentyFour_mul_tn_le_card_Tn_add n
      have hsub : (tn n : ℝ) - (23 : ℝ) / 24 * (n : ℝ) ^ 4 ≤ (Nat.card (Tn n) : ℝ) / 24 := by
        linarith
      rw [le_div_iff₀ htn_pos]
      calc
        (1 - (23 : ℝ) / 24 * ((n : ℝ) ^ 4 / (tn n : ℝ))) * (tn n : ℝ)
            = (tn n : ℝ) - (23 : ℝ) / 24 * (n : ℝ) ^ 4 := by
              field_simp [htn_pos.ne']
        _ ≤ (Nat.card (Tn n) : ℝ) / 24 := hsub
    · refine Filter.eventually_atTop.mpr ⟨9, fun n hn ↦ ?_⟩
      have htn_pos : (0 : ℝ) < (tn n : ℝ) :=
        Nat.cast_pos.mpr ((tn_pos_iff n).mpr (Or.inr hn))
      have hcard_le : (Nat.card (Tn n) : ℝ) ≤ 24 * (tn n : ℝ) := by
        exact_mod_cast card_Tn_le_twentyFour_mul_tn n
      rw [div_le_one htn_pos]
      linarith
  exact (isEquivalent_of_tendsto_one hratio).symm

private lemma tendsto_pow_four_div_of_isEquivalent_const_mul_pow_five {f : ℕ → ℝ} {c : ℝ}
    (hc : c ≠ 0) (hf : f ~[Filter.atTop] (fun n : ℕ ↦ c * (n : ℝ) ^ 5)) :
    Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 4 / f n) Filter.atTop (nhds 0) := by
  have heq : (fun n : ℕ ↦ (n : ℝ) ^ 4 / f n) ~[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ 4 / (c * (n : ℝ) ^ 5)) :=
    (IsEquivalent.refl (u := fun n : ℕ ↦ (n : ℝ) ^ 4)).div hf
  have hlim : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 4 / (c * (n : ℝ) ^ 5))
      Filter.atTop (nhds 0) := by
    have hinv : Filter.Tendsto (fun n : ℕ ↦ c⁻¹ * ((n : ℝ)⁻¹)) Filter.atTop (nhds 0) := by
      have h0 := (tendsto_const_nhds (x := c⁻¹)).mul
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
      simpa using h0
    refine hinv.congr' (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
    have hn0 : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
    field_simp [hc, hn0]
  exact (heq.tendsto_nhds_iff).mpr hlim

/-- Under `ConjAsympTn`, `tn n ~ Nat.card (Tn n) / 24` as `n → ∞`. -/
theorem conjAsympTn_implies_tn_isEquivalent_card_div_twentyFour (h : ConjAsympTn) :
    (fun n : ℕ ↦ (tn n : ℝ)) ~[Filter.atTop] (fun n : ℕ ↦ (Nat.card (Tn n) : ℝ) / 24) := by
  refine tn_isEquivalent_card_Tn_div_twentyFour_of_tendsto ?_
  refine tendsto_pow_four_div_of_isEquivalent_const_mul_pow_five (c := (1 : ℝ) / 229024)
    (by norm_num) ?_
  simpa [ConjAsympTn, div_eq_mul_inv, mul_comm] using h

/-- Equivalence between the asymptotic conjectures for `tn n` and for `Nat.card (Tn n)`. -/
theorem conjAsympTn_iff_conjAsympCardTn : ConjAsympTn ↔ ConjAsympCardTn := by
  constructor
  · intro h
    have heqv := conjAsympTn_implies_tn_isEquivalent_card_div_twentyFour h
    have hdiv : (fun n : ℕ ↦ (Nat.card (Tn n) : ℝ) / 24) ~[Filter.atTop]
        (fun n : ℕ ↦ (n : ℝ) ^ 5 / 229024) := heqv.symm.trans h
    have hmul := hdiv.mul (IsEquivalent.refl (u := fun _ : ℕ ↦ (24 : ℝ)))
    have hL : (fun n : ℕ ↦ ((Nat.card (Tn n) : ℝ) / 24) * 24) =
        fun n : ℕ ↦ (Nat.card (Tn n) : ℝ) := by
      ext n; ring
    have hR : (fun n : ℕ ↦ ((n : ℝ) ^ 5 / 229024) * 24) =
        fun n : ℕ ↦ 3 * (n : ℝ) ^ 5 / 28628 := by
      ext n; ring
    rw [conjAsympCardTn_def]
    simpa [Pi.mul_def, hL, hR] using hmul
  · intro h
    have hcard_lim : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 4 / (Nat.card (Tn n) : ℝ))
        Filter.atTop (nhds 0) := by
      refine tendsto_pow_four_div_of_isEquivalent_const_mul_pow_five (c := (3 : ℝ) / 28628)
        (by norm_num) ?_
      simpa [ConjAsympCardTn, div_eq_mul_inv, mul_assoc, mul_comm] using h
    have hcard_pos : ∀ᶠ n in Filter.atTop, (0 : ℝ) < (Nat.card (Tn n) : ℝ) := by
      refine h.eventually_pos (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      positivity
    have htn_lim : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 4 / (tn n : ℝ))
        Filter.atTop (nhds 0) := by
      have h24 : Filter.Tendsto (fun n : ℕ ↦ 24 * ((n : ℝ) ^ 4 / (Nat.card (Tn n) : ℝ)))
          Filter.atTop (nhds 0) := by
        simpa using (tendsto_const_nhds (x := (24 : ℝ))).mul hcard_lim
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h24 ?_ ?_
      · exact Filter.Eventually.of_forall fun n ↦ by positivity
      · filter_upwards [hcard_pos, Filter.eventually_ge_atTop 9] with n hcp hn9
        have htn_pos : (0 : ℝ) < (tn n : ℝ) :=
          Nat.cast_pos.mpr ((tn_pos_iff n).mpr (Or.inr hn9))
        have hle : (Nat.card (Tn n) : ℝ) ≤ 24 * (tn n : ℝ) := by
          exact_mod_cast card_Tn_le_twentyFour_mul_tn n
        have hnum_nn : 0 ≤ (n : ℝ) ^ 4 := by positivity
        rw [div_le_iff₀ htn_pos]
        calc
          (n : ℝ) ^ 4 = (n : ℝ) ^ 4 / (Nat.card (Tn n) : ℝ) * (Nat.card (Tn n) : ℝ) := by
            field_simp [hcp.ne']
          _ ≤ (n : ℝ) ^ 4 / (Nat.card (Tn n) : ℝ) * (24 * (tn n : ℝ)) :=
            mul_le_mul_of_nonneg_left hle (div_nonneg hnum_nn hcp.le)
          _ = 24 * ((n : ℝ) ^ 4 / (Nat.card (Tn n) : ℝ)) * (tn n : ℝ) := by ring
    have heqv := tn_isEquivalent_card_Tn_div_twentyFour_of_tendsto htn_lim
    have hdiv := h.div (IsEquivalent.refl (u := fun _ : ℕ ↦ (24 : ℝ)))
    have hR : (fun n : ℕ ↦ (3 * (n : ℝ) ^ 5 / 28628) / 24) =
        fun n : ℕ ↦ (n : ℝ) ^ 5 / 229024 := by
      ext n; ring
    rw [conjAsympTn_def]
    exact heqv.trans (by simpa [Pi.div_def, hR] using hdiv)

/-- Combining `ConjAsympRhoN` with `muN n ~ n ^ 4 / 16310.5` yields `ConjAsympTnViaRho`. -/
theorem conjAsympTnViaRho_of_rhoN_muN (hrho : ConjAsympRhoN)
    (hmu : (fun n : ℕ ↦ (muN n : ℝ)) ~[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ 4 / 16310.5)) :
    ConjAsympTnViaRho := by
  have hev : (fun n : ℕ ↦ (tn n : ℝ)) =ᶠ[Filter.atTop] (fun n : ℕ ↦ rhoN n * (muN n : ℝ)) :=
    Filter.eventually_atTop.mpr ⟨9, fun n hn ↦ tn_eq_rhoN_mul_muN (Or.inr hn)⟩
  exact hev.trans_isEquivalent (hrho.mul hmu)

/-- Combining `ConjAsympRhoD` with `muD d ~ d ^ 4 / 45.301` yields `ConjAsympTdViaRho`. -/
theorem conjAsympTdViaRho_of_rhoD_muD (hrho : ConjAsympRhoD)
    (hmu : (fun d : ℕ ↦ (muD d : ℝ)) ~[Filter.atTop] (fun d : ℕ ↦ (d : ℝ) ^ 4 / 45.301)) :
    ConjAsympTdViaRho := by
  have hev : (fun d : ℕ ↦ (td d : ℝ)) =ᶠ[Filter.atTop] (fun d : ℕ ↦ rhoD d * (muD d : ℝ)) :=
    Filter.eventually_atTop.mpr ⟨1, fun d hd ↦ td_eq_rhoD_mul_muD hd⟩
  exact hev.trans_isEquivalent (hrho.mul hmu)

end Papers.arxiv_2112_00899
