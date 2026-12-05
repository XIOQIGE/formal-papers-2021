module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: John Baptist Gauci and Jean Paul Zerafa,
"The Erdős–Faber–Lovász Conjecture revisited", Note Mat. 41(2), 1–8 (2021), arXiv:2103.00875,
https://arxiv.org/abs/2103.00875 (DOI: 10.1285/i15900932v41n2p1).
Original paper copyright © 2021 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Combinatorics.SimpleGraph.ErdosFaberLovasz.Correspondence
public import Papers.arxiv_2103_00875.Defs

import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Explicit Modular Vertex-Coloring Algorithm for Multiplicity-2 EFL Graphs

This module formalizes the Section 1 Vizing argument and all results of Section 2 of
John Baptist Gauci and Jean Paul Zerafa, *The Erdős–Faber–Lovász Conjecture revisited*
(`arXiv:2103.00875`, `Note Mat. 41, No. 2, 1–8 (2021)`;
`EFLnote7DEC2021.tex`), verified under standard Lean axioms:

1. **Vizing's theorem argument (Section 1, lines 49–50)**: proving $\chi(\mathcal{G}) = n$ for every
   $\mathcal{G} \in \mathbb{EFL}_n$ with shared multiplicity `2` by coloring the shared vertices
   with at most `n` colors via Vizing's theorem on $K_n$ and extending to the unshared vertices of
   each defining clique $Q_i$ using the unused colors in $\{1, \dots, n\} \setminus \mathcal{C}_i$.
2. **Lemma 1 (``, lines 60–108)**: for even $n \ge 2$, proving `evenSharedColor`
   is a proper `(n - 1)`-coloring of the shared vertices of $\mathcal{G}_n$ via the five-case
   modular analysis, extending it to a proper `n`-coloring of $\mathcal{G}_n$ by assigning color
   `n` to all unshared vertices, and proving `(canonicalEFLGraph n).chromaticNumber = n`.
3. **Example 1 (``, lines 110–136)**: explicit `9`-coloring of
   $\mathcal{G}_{10}$ with exact verification of all 45 entries of the nine color columns in
   Table 1, `(canonicalEFLGraph 10).chromaticNumber = 10`, and restriction to a proper `9`-coloring
   of $\mathcal{G}_9$ after removing the bold `(i, 10)` entries.
4. **Proposition 1 (``, lines 136–157)**: deriving the proper
   `n`-coloring `oddSharedColor` for odd $n$ by restricting Lemma 1 at $n + 1$, together with the
   unified even/odd theorem for $\mathcal{G}_n$.
5. **Theorem 1 (``, lines 159–176)**: for any
   $\mathcal{G} \in \mathbb{EFL}_n$ in which every shared vertex belongs to exactly two defining
   $n$-cliques, pulling back the explicit modular coloring along the canonical pair map
   `sharedPairOf` to obtain a proper `(n - 1)`-coloring (when $n$ is even) or `n`-coloring (when
   $n$ is odd) of the shared vertices and proving $\chi(\mathcal{G}) = n$, instantiated on
   `triangleOfTriangles` (`n = 3` odd), `canonicalEFLGraph 4` (`n = 4` even, maximal), and the
   sub-maximal 4-clique cycle `fourCliquesCycle` (`n = 4` even, $|\mathcal{V}| = 4 < \binom{4}{2}$).

## Main declarations

- `Papers.arxiv_2103_00875.iccOneEquivFin`,
  `Papers.arxiv_2103_00875.vizing_multiplicity_two`.
- `Papers.arxiv_2103_00875.evenSharedColor_ne_of_adj`,
  `Papers.arxiv_2103_00875.evenSharedPairColoring`,
  `Papers.arxiv_2103_00875.evenCanonicalSharedColoring`,
  `Papers.arxiv_2103_00875.evenCanonicalSharedColoring_apply_inl`,
  `Papers.arxiv_2103_00875.colorable_induce_sharedVertices_canonicalEFLGraph_of_even`,
  `Papers.arxiv_2103_00875.evenCanonicalFullColoring`,
  `Papers.arxiv_2103_00875.chromaticNumber_canonicalEFLGraph_of_even`.
- `Papers.arxiv_2103_00875.exampleTenSharedColoring_isProper`,
  `Papers.arxiv_2103_00875.exampleTenTable_columns`,
  `Papers.arxiv_2103_00875.chromaticNumber_canonicalEFLGraph_ten`,
  `Papers.arxiv_2103_00875.exampleNineRestriction_isProper`.
- `Papers.arxiv_2103_00875.oddSharedColorNat_eq_evenSharedColorNat_succ`,
  `Papers.arxiv_2103_00875.sharedPairGraphSuccEmb`,
  `Papers.arxiv_2103_00875.oddSharedColor_ne_of_adj`,
  `Papers.arxiv_2103_00875.oddSharedPairColoring`,
  `Papers.arxiv_2103_00875.oddCanonicalSharedColoring`,
  `Papers.arxiv_2103_00875.oddCanonicalSharedColoring_apply_inl`,
  `Papers.arxiv_2103_00875.prop_efl_algorithm1`,
  `Papers.arxiv_2103_00875.chromaticNumber_canonicalEFLGraph`.
- `Papers.arxiv_2103_00875.sharedPairOf`,
  `Papers.arxiv_2103_00875.sharedPairOf_eq_of_mem`,
  `Papers.arxiv_2103_00875.sharedPairOfHom`,
  `Papers.arxiv_2103_00875.evenSharedColoringOfMultTwo`,
  `Papers.arxiv_2103_00875.evenSharedColoringOfMultTwo_val_of_mem`,
  `Papers.arxiv_2103_00875.oddSharedColoringOfMultTwo`,
  `Papers.arxiv_2103_00875.oddSharedColoringOfMultTwo_val_of_mem`,
  `Papers.arxiv_2103_00875.theorem_efl_algorithm2`,
  `Papers.arxiv_2103_00875.fourCliquesCycleCliques`,
  `Papers.arxiv_2103_00875.fourCliquesCycle`,
  `Papers.arxiv_2103_00875.theorem_efl_algorithm2_fourCliquesCycle`,
  `Papers.arxiv_2103_00875.theorem_efl_algorithm2_triangleOfTriangles`,
  `Papers.arxiv_2103_00875.theorem_efl_algorithm2_canonicalEFLGraph_four`.

## Source correspondence

Corresponds to `EFLnote7DEC2021.tex`:
- Section 1 (``, lines 49–50): `vizing_multiplicity_two`.
- Lemma 1 (``, lines 60–108): `evenSharedColor_ne_of_adj`,
  `evenSharedPairColoring`, `evenCanonicalSharedColoring`, `evenCanonicalFullColoring`, and
  `chromaticNumber_canonicalEFLGraph_of_even`.
- Example 1 (``, lines 110–136): `exampleTenSharedColoring_isProper`,
  `exampleTenTable_columns`, `chromaticNumber_canonicalEFLGraph_ten`, and
  `exampleNineRestriction_isProper`.
- Proposition 1 (``, lines 136–157): `oddSharedPairColoring`,
  `oddCanonicalSharedColoring`, `prop_efl_algorithm1`, and `chromaticNumber_canonicalEFLGraph`.
- Theorem 1 (``, lines 159–176): `sharedPairOf`, `sharedPairOfHom`,
  `evenSharedColoringOfMultTwo`, `oddSharedColoringOfMultTwo`, `theorem_efl_algorithm2`, and
  `theorem_efl_algorithm2_fourCliquesCycle`.

## Formalization Notes

None. (In the proof of Lemma 1 on line 89 of `EFLnote7DEC2021.tex`, Case 3 with $j = k$ and
$\ell < n$ has the typographical slip "$i \equiv j \pmod{n-1}$" in place of
"$i \equiv \ell \pmod{n-1}$"; the lemma statement and five-case contradiction are unaffected.)
-/

public section

open Finset SimpleGraph

namespace Papers.arxiv_2103_00875

/-! ### 1. Positive-Palette Equivalence, Vizing's Argument, and Modular Helpers -/

section Helpers

/-- Canonical bijection between the `1`-based palette `Set.Icc 1 t` and `Fin t`. -/
def iccOneEquivFin (t : ℕ) : Set.Icc 1 t ≃ Fin t where
  toFun c := ⟨c.1 - 1, by have hc := Set.mem_Icc.mp c.2; omega⟩
  invFun i := ⟨i.1 + 1, by omega, i.isLt⟩
  left_inv c := Subtype.ext (Nat.sub_add_cancel (Set.mem_Icc.mp c.2).1)
  right_inv i := by ext; simp

/-- Evaluation of `iccOneEquivFin`. -/
@[simp]
theorem iccOneEquivFin_apply (t : ℕ) (c : Set.Icc 1 t) :
    (iccOneEquivFin t c : ℕ) = c.1 - 1 := by
  rfl

/-- Inverse evaluation of `iccOneEquivFin`. -/
@[simp]
theorem iccOneEquivFin_symm_apply (t : ℕ) (i : Fin t) :
    ((iccOneEquivFin t).symm i : ℕ) = i.1 + 1 := by
  rfl

/-- Converting a graph coloring with `1`-based palette `Set.Icc 1 t` to `G.Colorable t`. -/
theorem colorable_of_coloring_iccOne {V : Type*} {G : SimpleGraph V} {t : ℕ}
    (c : G.Coloring (Set.Icc 1 t)) : G.Colorable t :=
  ⟨Coloring.mk (fun v ↦ iccOneEquivFin t (c v))
    (fun hadj heq ↦ c.valid hadj ((iccOneEquivFin t).injective heq))⟩

/-- Every graph `G` with a linear `n`-clique family `Q` (`1 ≤ n`) in which every shared vertex
belongs to exactly two defining `n`-cliques admits an `n`-coloring of its shared vertices via
Vizing's edge-coloring bound on `K_n`, which extends to the unshared vertices of each clique `Q i`
using the `n - |C_i|` unused colors to give `G.chromaticNumber = n`. -/
theorem vizing_multiplicity_two {V : Type*} {G : SimpleGraph V} {n : ℕ} {Q : Fin n → Finset V}
    (hQ : G.IsLinearNCliqueFamily Q) (hn : 1 ≤ n) (hmult : HasSharedMultiplicityTwo Q) :
    (G.induce (sharedVertices Q)).Colorable n ∧ G.chromaticNumber = n := by
  have hsh : (G.induce (sharedVertices Q)).Colorable n :=
    hQ.colorable_induce_sharedVertices_of_hasSharedMultiplicityTwo_via_vizing hn hmult
  obtain ⟨c₀⟩ := hsh
  have hcard : Fintype.card (Fin n) = n := Fintype.card_fin n
  obtain ⟨c, -, -⟩ := hQ.exists_coloring_eqOn_sharedVertices hcard c₀
  exact ⟨⟨c₀⟩, le_antisymm (Colorable.chromaticNumber_le ⟨c⟩) (hQ.le_chromaticNumber hn)⟩

private lemma modEq_eq_of_one_le_le {m a b : ℕ} (hmod : a ≡ b [MOD m])
    (ha1 : 1 ≤ a) (ham : a ≤ m) (hb1 : 1 ≤ b) (hbm : b ≤ m) : a = b := by
  have h := (modResidueOne_eq_iff_modEq a b).mpr hmod
  rwa [modResidueOne_eq_self ha1 ham, modResidueOne_eq_self hb1 hbm] at h

private lemma two_mul_modEq_two_mul_eq_of_odd {m a b : ℕ} (hodd : Odd m)
    (hmod : 2 * a ≡ 2 * b [MOD m]) (ha1 : 1 ≤ a) (ham : a ≤ m) (hb1 : 1 ≤ b) (hbm : b ≤ m) :
    a = b := by
  obtain ⟨k, rfl⟩ := hodd
  have hmul : (k + 1) * (2 * a) ≡ (k + 1) * (2 * b) [MOD 2 * k + 1] := hmod.mul_left (k + 1)
  have ha_mod : a ≡ (k + 1) * (2 * a) [MOD 2 * k + 1] := by
    rw [Nat.ModEq]
    have heq : (k + 1) * (2 * a) = a + a * (2 * k + 1) := by ring
    rw [heq, Nat.add_mul_mod_self_right]
  have hb_mod : (k + 1) * (2 * b) ≡ b [MOD 2 * k + 1] := by
    rw [Nat.ModEq]
    have heq : (k + 1) * (2 * b) = b + b * (2 * k + 1) := by ring
    rw [heq, Nat.add_mul_mod_self_right]
  exact modEq_eq_of_one_le_le ((ha_mod.trans hmul).trans hb_mod) ha1 ham hb1 hbm

end Helpers

/-! ### 2. Lemma 1: Modular `(n - 1)`-Coloring of $\mathcal{V}_n$ for Even $n \ge 2$ -/

section LemmaMain

/-- For even `n ≥ 2`, adjacent vertices in `sharedPairGraph n` receive distinct colors under
`evenSharedColor n hn`. -/
theorem evenSharedColor_ne_of_adj {n : ℕ} (hn : 2 ≤ n) (heven : Even n)
    {p q : ↥(sharedPairFinset n)} (hadj : (sharedPairGraph n).Adj p q) :
    evenSharedColor n hn p ≠ evenSharedColor n hn q := by
  rw [sharedPairGraph_adj] at hadj
  rcases eq_or_lt_of_le hn with rfl | hgt
  · exfalso
    have hp := mem_sharedPairFinset.mp p.2
    have hq := mem_sharedPairFinset.mp q.2
    exact hadj.1 (Subtype.ext (by ext <;> omega))
  · have hodd : Odd (n - 1) := by
      obtain ⟨k, hk⟩ := heven
      exact ⟨k - 1, by omega⟩
    intro hcol
    have hnat : evenSharedColorNat n p.1.1 p.1.2 = evenSharedColorNat n q.1.1 q.1.2 := by
      simpa only [evenSharedColor_val] using congrArg Subtype.val hcol
    have hmod : (if p.1.2 < n then p.1.1 + p.1.2 else 2 * p.1.1) ≡
        (if q.1.2 < n then q.1.1 + q.1.2 else 2 * q.1.1) [MOD n - 1] :=
      (modResidueOne_eq_iff_modEq _ _).mp hnat
    have hp := mem_sharedPairFinset.mp p.2
    have hq := mem_sharedPairFinset.mp q.2
    have hne : p ≠ q := hadj.1
    have hpair_ne : p.1 ≠ q.1 := fun h ↦ hne (Subtype.ext h)
    rcases hadj.2 with hi | hij | hji | hj
    · -- `p.1.1 = q.1.1` (Cases 1 and 5)
      by_cases hpj : p.1.2 < n <;> by_cases hqj : q.1.2 < n
      · simp only [hpj, hqj, ↓reduceIte, hi] at hmod
        have hj_eq : p.1.2 = q.1.2 :=
          modEq_eq_of_one_le_le (hmod.add_left_cancel' q.1.1)
            (by omega) (by omega) (by omega) (by omega)
        exact hpair_ne (Prod.ext hi hj_eq)
      · simp only [hpj, hqj, ↓reduceIte, hi] at hmod
        have hmod' : q.1.1 + p.1.2 ≡ q.1.1 + q.1.1 [MOD n - 1] := by
          simpa [two_mul] using hmod
        have hpj_eq : p.1.2 = q.1.1 :=
          modEq_eq_of_one_le_le (hmod'.add_left_cancel' q.1.1)
            (by omega) (by omega) (by omega) (by omega)
        omega
      · simp only [hpj, hqj, ↓reduceIte, hi] at hmod
        have hmod' : q.1.1 + q.1.1 ≡ q.1.1 + q.1.2 [MOD n - 1] := by
          simpa [two_mul] using hmod
        have hqj_eq : q.1.1 = q.1.2 :=
          modEq_eq_of_one_le_le (hmod'.add_left_cancel' q.1.1)
            (by omega) (by omega) (by omega) (by omega)
        omega
      · exact hpair_ne (Prod.ext hi (by omega))
    · -- `p.1.1 = q.1.2` (Case 3b: `q.1.1 < q.1.2 = p.1.1 < p.1.2 ≤ n`)
      have hqj : q.1.2 < n := by omega
      by_cases hpj : p.1.2 < n
      · simp only [hpj, hqj, ↓reduceIte, hij] at hmod
        have hmod' : p.1.2 + q.1.2 ≡ q.1.1 + q.1.2 [MOD n - 1] := by
          simpa [Nat.add_comm] using hmod
        have heq : p.1.2 = q.1.1 :=
          modEq_eq_of_one_le_le (hmod'.add_right_cancel' q.1.2)
            (by omega) (by omega) (by omega) (by omega)
        omega
      · simp only [hpj, hqj, ↓reduceIte, hij] at hmod
        have hmod' : q.1.2 + q.1.2 ≡ q.1.1 + q.1.2 [MOD n - 1] := by
          simpa [two_mul] using hmod
        have heq : q.1.2 = q.1.1 :=
          modEq_eq_of_one_le_le (hmod'.add_right_cancel' q.1.2)
            (by omega) (by omega) (by omega) (by omega)
        omega
    · -- `p.1.2 = q.1.1` (Case 3a: `p.1.1 < p.1.2 = q.1.1 < q.1.2 ≤ n`)
      have hpj : p.1.2 < n := by omega
      by_cases hqj : q.1.2 < n
      · simp only [hpj, hqj, ↓reduceIte] at hmod
        rw [hji] at hmod
        have hmod' : p.1.1 + q.1.1 ≡ q.1.2 + q.1.1 [MOD n - 1] := by
          simpa [Nat.add_comm] using hmod
        have heq : p.1.1 = q.1.2 :=
          modEq_eq_of_one_le_le (hmod'.add_right_cancel' q.1.1)
            (by omega) (by omega) (by omega) (by omega)
        omega
      · simp only [hpj, hqj, ↓reduceIte] at hmod
        rw [hji] at hmod
        have hmod' : p.1.1 + q.1.1 ≡ q.1.1 + q.1.1 [MOD n - 1] := by
          simpa [two_mul] using hmod
        have heq : p.1.1 = q.1.1 :=
          modEq_eq_of_one_le_le (hmod'.add_right_cancel' q.1.1)
            (by omega) (by omega) (by omega) (by omega)
        omega
    · -- `p.1.2 = q.1.2` (Cases 2 and 4)
      by_cases hpj : p.1.2 < n
      · have hqj : q.1.2 < n := by omega
        simp only [hpj, hqj, ↓reduceIte] at hmod
        rw [hj] at hmod
        have hi_eq : p.1.1 = q.1.1 :=
          modEq_eq_of_one_le_le (hmod.add_right_cancel' q.1.2)
            (by omega) (by omega) (by omega) (by omega)
        exact hpair_ne (Prod.ext hi_eq hj)
      · have hqj : ¬ q.1.2 < n := by omega
        simp only [hpj, hqj, ↓reduceIte] at hmod
        have hi_eq : p.1.1 = q.1.1 :=
          two_mul_modEq_two_mul_eq_of_odd hodd hmod
            (by omega) (by omega) (by omega) (by omega)
        exact hpair_ne (Prod.ext hi_eq hj)

/-- Proper `(n - 1)`-coloring of `sharedPairGraph n` for even `n ≥ 2`. -/
def evenSharedPairColoring (n : ℕ) (hn : 2 ≤ n) (heven : Even n) :
    (sharedPairGraph n).Coloring (Set.Icc 1 (n - 1)) :=
  Coloring.mk (evenSharedColor n hn) (fun hadj ↦ evenSharedColor_ne_of_adj hn heven hadj)

/-- Evaluation of `evenSharedPairColoring`. -/
@[simp]
theorem evenSharedPairColoring_apply (n : ℕ) (hn : 2 ≤ n) (heven : Even n)
    (p : ↥(sharedPairFinset n)) :
    evenSharedPairColoring n hn heven p = evenSharedColor n hn p := by
  rfl

/-- Explicit proper `(n - 1)`-coloring of the shared-vertex induced subgraph of
`canonicalEFLGraph n` for even `n ≥ 2`. -/
noncomputable def evenCanonicalSharedColoring (n : ℕ) (hn : 2 ≤ n) (heven : Even n) :
    ((canonicalEFLGraph n).induce (sharedVertices (canonicalEFLCliques n))).Coloring
      (Set.Icc 1 (n - 1)) :=
  (evenSharedPairColoring n hn heven).comp (induceSharedVerticesCanonicalEFLIso n).toHom

/-- Evaluation of `evenCanonicalSharedColoring` on a shared vertex `Sum.inl p`. -/
@[simp]
theorem evenCanonicalSharedColoring_apply_inl (n : ℕ) (hn : 2 ≤ n) (heven : Even n)
    (p : ↥(sharedPairFinset n))
    (hp : Sum.inl p ∈ sharedVertices (canonicalEFLCliques n)) :
    evenCanonicalSharedColoring n hn heven ⟨Sum.inl p, hp⟩ = evenSharedColor n hn p := by
  change evenSharedPairColoring n hn heven
      (induceSharedVerticesCanonicalEFLIso n ⟨Sum.inl p, hp⟩) = evenSharedColor n hn p
  rw [induceSharedVerticesCanonicalEFLIso_apply_inl, evenSharedPairColoring_apply]

/-- For even `n ≥ 2`, the shared-vertex induced subgraph of `canonicalEFLGraph n` is
`(n - 1)`-colorable. -/
theorem colorable_induce_sharedVertices_canonicalEFLGraph_of_even {n : ℕ} (hn : 2 ≤ n)
    (heven : Even n) :
    ((canonicalEFLGraph n).induce (sharedVertices (canonicalEFLCliques n))).Colorable (n - 1) :=
  colorable_of_coloring_iccOne (evenCanonicalSharedColoring n hn heven)

/-- Assigning color `n` to every unshared vertex `Sum.inr k` extends `evenSharedColor n` to a
proper `n`-coloring of all vertices of `canonicalEFLGraph n` for even `n ≥ 2`. -/
noncomputable def evenCanonicalFullColoring (n : ℕ) (hn : 2 ≤ n) (heven : Even n) :
    (canonicalEFLGraph n).Coloring (Set.Icc 1 n) :=
  let col : CanonicalEFLVertex n → Set.Icc 1 n := fun v ↦
    match v with
    | Sum.inl p =>
      let c := evenSharedColor n hn p
      ⟨c.1, c.2.1, c.2.2.trans (Nat.sub_le n 1)⟩
    | Sum.inr _ => ⟨n, by omega, le_rfl⟩
  Coloring.mk col (by
    intro u v hadj heq
    rcases u with p | k₁ <;> rcases v with q | k₂
    · have hadj_ind : ((canonicalEFLGraph n).induce
          (sharedVertices (canonicalEFLCliques n))).Adj
          ⟨Sum.inl p, (sharedVertices_canonicalEFLCliques n).symm ▸ ⟨p, rfl⟩⟩
          ⟨Sum.inl q, (sharedVertices_canonicalEFLCliques n).symm ▸ ⟨q, rfl⟩⟩ := hadj
      have hadj_pair := (induceSharedVerticesCanonicalEFLIso n).map_rel_iff.mpr hadj_ind
      rw [induceSharedVerticesCanonicalEFLIso_apply_inl,
        induceSharedVerticesCanonicalEFLIso_apply_inl] at hadj_pair
      dsimp only [col] at heq
      have hval := congrArg Subtype.val heq
      exact evenSharedColor_ne_of_adj hn heven hadj_pair (Subtype.ext hval)
    · have hval : (evenSharedColor n hn p : ℕ) = n := congrArg Subtype.val heq
      have hle : (evenSharedColor n hn p : ℕ) ≤ n - 1 := (evenSharedColor n hn p).2.2
      omega
    · have hval : n = (evenSharedColor n hn q : ℕ) := congrArg Subtype.val heq
      have hle : (evenSharedColor n hn q : ℕ) ≤ n - 1 := (evenSharedColor n hn q).2.2
      omega
    · rw [canonicalEFLGraph_adj] at hadj
      obtain ⟨hne, k, hk₁, hk₂⟩ := hadj
      rw [mem_canonicalEFLCliques_inr] at hk₁ hk₂
      exact hne (congrArg Sum.inr (hk₁.trans hk₂.symm)))

/-- Evaluation of `evenCanonicalFullColoring` on a shared vertex `Sum.inl p`. -/
@[simp]
theorem evenCanonicalFullColoring_apply_inl (n : ℕ) (hn : 2 ≤ n) (heven : Even n)
    (p : ↥(sharedPairFinset n)) :
    (evenCanonicalFullColoring n hn heven (Sum.inl p) : ℕ) = evenSharedColorNat n p.1.1 p.1.2 := by
  change (evenSharedColor n hn p : ℕ) = _
  exact evenSharedColor_val n hn p

/-- Evaluation of `evenCanonicalFullColoring` on an unshared vertex `Sum.inr k`. -/
@[simp]
theorem evenCanonicalFullColoring_apply_inr (n : ℕ) (hn : 2 ≤ n) (heven : Even n) (k : Fin n) :
    (evenCanonicalFullColoring n hn heven (Sum.inr k) : ℕ) = n := by
  rfl

/-- For even `n ≥ 2`, `(canonicalEFLGraph n).chromaticNumber = n`. -/
theorem chromaticNumber_canonicalEFLGraph_of_even {n : ℕ} (hn : 2 ≤ n) (heven : Even n) :
    (canonicalEFLGraph n).chromaticNumber = n :=
  le_antisymm
    (colorable_of_coloring_iccOne (evenCanonicalFullColoring n hn heven)).chromaticNumber_le
    ((isLinearNCliqueFamily_canonicalEFLCliques n).le_chromaticNumber (by omega))

end LemmaMain

/-! ### 3. Example 1: Explicit 9-Coloring of $\mathcal{G}_{10}$ -/

section ExampleTen

/-- `evenCanonicalSharedColoring 10` is a proper `9`-coloring of the `45` shared vertices of
`canonicalEFLGraph 10`. -/
theorem exampleTenSharedColoring_isProper :
    ∀ ⦃u v : sharedVertices (canonicalEFLCliques 10)⦄,
      ((canonicalEFLGraph 10).induce (sharedVertices (canonicalEFLCliques 10))).Adj u v →
        evenCanonicalSharedColoring 10 (by decide) (by decide) u ≠
          evenCanonicalSharedColoring 10 (by decide) (by decide) v :=
  fun _ _ hadj ↦ (evenCanonicalSharedColoring 10 (by decide) (by decide)).valid hadj

/-- Exact evaluation of all `45` shared vertices in the `9` color columns for `n = 10`. -/
theorem exampleTenTable_columns :
    -- Color 1: (1,9), (2,8), (3,7), (4,6), (5,10)
    (evenSharedColorNat 10 1 9 = 1 ∧ evenSharedColorNat 10 2 8 = 1 ∧
      evenSharedColorNat 10 3 7 = 1 ∧ evenSharedColorNat 10 4 6 = 1 ∧
      evenSharedColorNat 10 5 10 = 1) ∧
    -- Color 2: (5,6), (2,9), (3,8), (4,7), (1,10)
    (evenSharedColorNat 10 5 6 = 2 ∧ evenSharedColorNat 10 2 9 = 2 ∧
      evenSharedColorNat 10 3 8 = 2 ∧ evenSharedColorNat 10 4 7 = 2 ∧
      evenSharedColorNat 10 1 10 = 2) ∧
    -- Color 3: (1,2), (3,9), (4,8), (5,7), (6,10)
    (evenSharedColorNat 10 1 2 = 3 ∧ evenSharedColorNat 10 3 9 = 3 ∧
      evenSharedColorNat 10 4 8 = 3 ∧ evenSharedColorNat 10 5 7 = 3 ∧
      evenSharedColorNat 10 6 10 = 3) ∧
    -- Color 4: (1,3), (4,9), (5,8), (6,7), (2,10)
    (evenSharedColorNat 10 1 3 = 4 ∧ evenSharedColorNat 10 4 9 = 4 ∧
      evenSharedColorNat 10 5 8 = 4 ∧ evenSharedColorNat 10 6 7 = 4 ∧
      evenSharedColorNat 10 2 10 = 4) ∧
    -- Color 5: (1,4), (2,3), (5,9), (6,8), (7,10)
    (evenSharedColorNat 10 1 4 = 5 ∧ evenSharedColorNat 10 2 3 = 5 ∧
      evenSharedColorNat 10 5 9 = 5 ∧ evenSharedColorNat 10 6 8 = 5 ∧
      evenSharedColorNat 10 7 10 = 5) ∧
    -- Color 6: (1,5), (2,4), (6,9), (7,8), (3,10)
    (evenSharedColorNat 10 1 5 = 6 ∧ evenSharedColorNat 10 2 4 = 6 ∧
      evenSharedColorNat 10 6 9 = 6 ∧ evenSharedColorNat 10 7 8 = 6 ∧
      evenSharedColorNat 10 3 10 = 6) ∧
    -- Color 7: (1,6), (2,5), (3,4), (7,9), (8,10)
    (evenSharedColorNat 10 1 6 = 7 ∧ evenSharedColorNat 10 2 5 = 7 ∧
      evenSharedColorNat 10 3 4 = 7 ∧ evenSharedColorNat 10 7 9 = 7 ∧
      evenSharedColorNat 10 8 10 = 7) ∧
    -- Color 8: (1,7), (2,6), (3,5), (8,9), (4,10)
    (evenSharedColorNat 10 1 7 = 8 ∧ evenSharedColorNat 10 2 6 = 8 ∧
      evenSharedColorNat 10 3 5 = 8 ∧ evenSharedColorNat 10 8 9 = 8 ∧
      evenSharedColorNat 10 4 10 = 8) ∧
    -- Color 9: (1,8), (2,7), (3,6), (4,5), (9,10)
    (evenSharedColorNat 10 1 8 = 9 ∧ evenSharedColorNat 10 2 7 = 9 ∧
      evenSharedColorNat 10 3 6 = 9 ∧ evenSharedColorNat 10 4 5 = 9 ∧
      evenSharedColorNat 10 9 10 = 9) := by
  decide

/-- Assigning color `10` to the unshared vertices of `canonicalEFLGraph 10` yields
`(canonicalEFLGraph 10).chromaticNumber = 10`. -/
theorem chromaticNumber_canonicalEFLGraph_ten :
    (canonicalEFLGraph 10).chromaticNumber = 10 :=
  chromaticNumber_canonicalEFLGraph_of_even (by decide) (by decide)

end ExampleTen

/-! ### 4. Proposition 1: Even and Odd Shared-Vertex Colorings of $\mathcal{G}_n$ -/

section PropositionOne

/-- For `p ∈ sharedPairFinset n`, `p.1.2 < n + 1`, so `oddSharedColorNat n p.1.1 p.1.2` equals
`evenSharedColorNat (n + 1) p.1.1 p.1.2`. -/
theorem oddSharedColorNat_eq_evenSharedColorNat_succ {n : ℕ} {p : ↥(sharedPairFinset n)} :
    oddSharedColorNat n p.1.1 p.1.2 = evenSharedColorNat (n + 1) p.1.1 p.1.2 := by
  have hp := mem_sharedPairFinset.mp p.2
  have hlt : p.1.2 < n + 1 := Nat.lt_succ_of_le hp.2.2
  rw [oddSharedColorNat_def, evenSharedColorNat_def]
  simp [hlt]

/-- Canonical graph embedding `sharedPairGraph n ↪g sharedPairGraph (n + 1)`. -/
def sharedPairGraphSuccEmb (n : ℕ) : sharedPairGraph n ↪g sharedPairGraph (n + 1) :=
  let f : ↥(sharedPairFinset n) → ↥(sharedPairFinset (n + 1)) := fun p ↦
    ⟨p.1, mem_sharedPairFinset.mpr
      (let hp := mem_sharedPairFinset.mp p.2; ⟨hp.1, hp.2.1, hp.2.2.trans (Nat.le_succ n)⟩)⟩
  have hf : Function.Injective f := fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)
  { toFun := f
    inj' := hf
    map_rel_iff' := by
      intro p q
      simp only [sharedPairGraph_adj]
      exact and_congr hf.ne_iff Iff.rfl }

/-- Value preservation under `sharedPairGraphSuccEmb`. -/
@[simp]
theorem sharedPairGraphSuccEmb_apply_coe (n : ℕ) (p : ↥(sharedPairFinset n)) :
    (sharedPairGraphSuccEmb n p).1 = p.1 := by
  rfl

/-- For odd `n` (`1 ≤ n`), adjacent vertices in `sharedPairGraph n` receive distinct colors under
`oddSharedColor n hn`, obtained directly by restricting `evenSharedColor (n + 1)` via
`sharedPairGraphSuccEmb n`. -/
theorem oddSharedColor_ne_of_adj {n : ℕ} (hn : 1 ≤ n) (hodd : Odd n)
    {p q : ↥(sharedPairFinset n)} (hadj : (sharedPairGraph n).Adj p q) :
    oddSharedColor n hn p ≠ oddSharedColor n hn q := by
  have heven : Even (n + 1) := hodd.add_one
  have hn1 : 2 ≤ n + 1 := by omega
  have hadj1 : (sharedPairGraph (n + 1)).Adj
      (sharedPairGraphSuccEmb n p) (sharedPairGraphSuccEmb n q) :=
    (sharedPairGraphSuccEmb n).map_rel_iff.mpr hadj
  have hne := evenSharedColor_ne_of_adj hn1 heven hadj1
  intro heq
  apply hne
  apply Subtype.ext
  have hval : (oddSharedColor n hn p : ℕ) = (oddSharedColor n hn q : ℕ) := congrArg Subtype.val heq
  rw [oddSharedColor_val, oddSharedColor_val,
    oddSharedColorNat_eq_evenSharedColorNat_succ,
    oddSharedColorNat_eq_evenSharedColorNat_succ] at hval
  simpa only [evenSharedColor_val, sharedPairGraphSuccEmb_apply_coe] using hval

/-- Proper `n`-coloring of `sharedPairGraph n` for odd `n` (`1 ≤ n`). -/
def oddSharedPairColoring (n : ℕ) (hn : 1 ≤ n) (hodd : Odd n) :
    (sharedPairGraph n).Coloring (Set.Icc 1 n) :=
  Coloring.mk (oddSharedColor n hn) (fun hadj ↦ oddSharedColor_ne_of_adj hn hodd hadj)

/-- Evaluation of `oddSharedPairColoring`. -/
@[simp]
theorem oddSharedPairColoring_apply (n : ℕ) (hn : 1 ≤ n) (hodd : Odd n)
    (p : ↥(sharedPairFinset n)) :
    oddSharedPairColoring n hn hodd p = oddSharedColor n hn p := by
  rfl

/-- Explicit proper `n`-coloring of the shared-vertex induced subgraph of `canonicalEFLGraph n` for
odd `n` (`1 ≤ n`). -/
noncomputable def oddCanonicalSharedColoring (n : ℕ) (hn : 1 ≤ n) (hodd : Odd n) :
    ((canonicalEFLGraph n).induce (sharedVertices (canonicalEFLCliques n))).Coloring
      (Set.Icc 1 n) :=
  (oddSharedPairColoring n hn hodd).comp (induceSharedVerticesCanonicalEFLIso n).toHom

/-- Evaluation of `oddCanonicalSharedColoring` on a shared vertex `Sum.inl p`. -/
@[simp]
theorem oddCanonicalSharedColoring_apply_inl (n : ℕ) (hn : 1 ≤ n) (hodd : Odd n)
    (p : ↥(sharedPairFinset n))
    (hp : Sum.inl p ∈ sharedVertices (canonicalEFLCliques n)) :
    oddCanonicalSharedColoring n hn hodd ⟨Sum.inl p, hp⟩ = oddSharedColor n hn p := by
  change oddSharedPairColoring n hn hodd
      (induceSharedVerticesCanonicalEFLIso n ⟨Sum.inl p, hp⟩) = oddSharedColor n hn p
  rw [induceSharedVerticesCanonicalEFLIso_apply_inl, oddSharedPairColoring_apply]

/-- Removing the `9` pairs `(i, 10)` from the `9`-coloring of `canonicalEFLGraph 10` restricts
`evenSharedColorNat 10` on `sharedPairFinset 9` to `oddSharedColorNat 9`, yielding a proper
`9`-coloring of the `36` shared vertices of `canonicalEFLGraph 9`. -/
theorem exampleNineRestriction_isProper :
    (∀ p : ↥(sharedPairFinset 9),
      oddSharedColorNat 9 p.1.1 p.1.2 = evenSharedColorNat 10 p.1.1 p.1.2) ∧
    (∀ ⦃u v : sharedVertices (canonicalEFLCliques 9)⦄,
      ((canonicalEFLGraph 9).induce (sharedVertices (canonicalEFLCliques 9))).Adj u v →
        oddCanonicalSharedColoring 9 (by decide) (by decide) u ≠
          oddCanonicalSharedColoring 9 (by decide) (by decide) v) :=
  ⟨fun _ ↦ oddSharedColorNat_eq_evenSharedColorNat_succ,
    fun _ _ hadj ↦ (oddCanonicalSharedColoring 9 (by decide) (by decide)).valid hadj⟩

/-- For `n ≥ 2`, if `n` is even then `evenCanonicalSharedColoring n` is a proper `(n - 1)`-coloring
of the shared vertices of `canonicalEFLGraph n`, and if `n` is odd then
`oddCanonicalSharedColoring n` is a proper `n`-coloring of the shared vertices of
`canonicalEFLGraph n`. -/
theorem prop_efl_algorithm1 {n : ℕ} (hn : 2 ≤ n) :
    (∀ heven : Even n,
      (∀ ⦃u v : sharedVertices (canonicalEFLCliques n)⦄,
        ((canonicalEFLGraph n).induce (sharedVertices (canonicalEFLCliques n))).Adj u v →
          evenCanonicalSharedColoring n hn heven u ≠ evenCanonicalSharedColoring n hn heven v) ∧
      ((canonicalEFLGraph n).induce (sharedVertices (canonicalEFLCliques n))).Colorable (n - 1)) ∧
    (∀ hodd : Odd n,
      (∀ ⦃u v : sharedVertices (canonicalEFLCliques n)⦄,
        ((canonicalEFLGraph n).induce (sharedVertices (canonicalEFLCliques n))).Adj u v →
          oddCanonicalSharedColoring n (by omega) hodd u ≠
            oddCanonicalSharedColoring n (by omega) hodd v) ∧
      ((canonicalEFLGraph n).induce (sharedVertices (canonicalEFLCliques n))).Colorable n) :=
  ⟨fun heven ↦ ⟨fun _ _ hadj ↦ (evenCanonicalSharedColoring n hn heven).valid hadj,
      colorable_induce_sharedVertices_canonicalEFLGraph_of_even hn heven⟩,
    fun hodd ↦ ⟨fun _ _ hadj ↦ (oddCanonicalSharedColoring n (by omega) hodd).valid hadj,
      colorable_of_coloring_iccOne (oddCanonicalSharedColoring n (by omega) hodd)⟩⟩

/-- For every `n ≥ 1`, `(canonicalEFLGraph n).chromaticNumber = n`. -/
theorem chromaticNumber_canonicalEFLGraph {n : ℕ} (hn : 1 ≤ n) :
    (canonicalEFLGraph n).chromaticNumber = n := by
  rcases Nat.even_or_odd n with heven | hodd
  · have hn2 : 2 ≤ n := by
      rcases heven with ⟨k, hk⟩
      omega
    exact chromaticNumber_canonicalEFLGraph_of_even hn2 heven
  · have hcol := colorable_of_coloring_iccOne (oddCanonicalSharedColoring n hn hodd)
    have hQ := isLinearNCliqueFamily_canonicalEFLCliques n
    exact hQ.chromaticNumber_eq_of_colorable_induce_sharedVertices hn hcol

end PropositionOne

/-! ### 5. Theorem 1: Explicit Algorithm for General Multiplicity-2 EFL Graphs -/

section TheoremAlgorithm2

/-- Given a linear `n`-clique family `Q` with `HasSharedMultiplicityTwo Q`, the unique ordered
pair `(i, j) ∈ sharedPairFinset n` (`1 ≤ i < j ≤ n`) such that shared vertex `v` belongs to
`Q (i - 1) ∩ Q (j - 1)`. -/
noncomputable def sharedPairOf {V : Type*} {n : ℕ} (Q : Fin n → Finset V)
    (hmult : HasSharedMultiplicityTwo Q) (v : sharedVertices Q) : ↥(sharedPairFinset n) :=
  let h := (hasSharedMultiplicityTwo_iff_exists_unique_pair Q).mp hmult v.1 v.2
  let i := h.choose
  let j := h.choose_spec.choose
  ⟨(i.val + 1, j.val + 1), mem_sharedPairFinset.mpr
    ⟨by omega, by have hij := h.choose_spec.choose_spec.1; exact Nat.succ_lt_succ hij, j.isLt⟩⟩

/-- `v.1` belongs to the first defining clique `(sharedPairOf Q hmult v).1.1 - 1`. -/
theorem mem_sharedPairOf_fst {V : Type*} {n : ℕ} {Q : Fin n → Finset V}
    (hmult : HasSharedMultiplicityTwo Q) (v : sharedVertices Q) :
    ∃ hlt : (sharedPairOf Q hmult v).1.1 - 1 < n,
      v.1 ∈ Q ⟨(sharedPairOf Q hmult v).1.1 - 1, hlt⟩ := by
  have hp := mem_sharedPairFinset.mp (sharedPairOf Q hmult v).2
  refine ⟨by omega, ?_⟩
  have h := (hasSharedMultiplicityTwo_iff_exists_unique_pair Q).mp hmult v.1 v.2
  have hmem := (h.choose_spec.choose_spec.2 h.choose).mpr (Or.inl rfl)
  simpa [sharedPairOf] using hmem

/-- `v.1` belongs to the second defining clique `(sharedPairOf Q hmult v).1.2 - 1`. -/
theorem mem_sharedPairOf_snd {V : Type*} {n : ℕ} {Q : Fin n → Finset V}
    (hmult : HasSharedMultiplicityTwo Q) (v : sharedVertices Q) :
    ∃ hlt : (sharedPairOf Q hmult v).1.2 - 1 < n,
      v.1 ∈ Q ⟨(sharedPairOf Q hmult v).1.2 - 1, hlt⟩ := by
  have hp := mem_sharedPairFinset.mp (sharedPairOf Q hmult v).2
  refine ⟨by omega, ?_⟩
  have h := (hasSharedMultiplicityTwo_iff_exists_unique_pair Q).mp hmult v.1 v.2
  have hmem := (h.choose_spec.choose_spec.2 h.choose_spec.choose).mpr (Or.inr rfl)
  simpa [sharedPairOf] using hmem

/-- Characterization of all defining cliques containing a shared vertex `v` via `sharedPairOf`. -/
theorem mem_clique_iff_eq_sharedPairOf {V : Type*} {n : ℕ} {Q : Fin n → Finset V}
    (hmult : HasSharedMultiplicityTwo Q) (v : sharedVertices Q) (k : Fin n) :
    v.1 ∈ Q k ↔ k.val + 1 = (sharedPairOf Q hmult v).1.1 ∨
      k.val + 1 = (sharedPairOf Q hmult v).1.2 := by
  have h := (hasSharedMultiplicityTwo_iff_exists_unique_pair Q).mp hmult v.1 v.2
  rw [h.choose_spec.choose_spec.2 k]
  simp only [sharedPairOf, Fin.ext_iff]
  omega

/-- If `i < j` in `Fin n` and a shared vertex `v` belongs to `Q i` and `Q j`, then
`sharedPairOf Q hmult v` has coordinates `(i.val + 1, j.val + 1)`. -/
theorem sharedPairOf_eq_of_mem {V : Type*} {n : ℕ} {Q : Fin n → Finset V}
    (hmult : HasSharedMultiplicityTwo Q) {v : sharedVertices Q} {i j : Fin n}
    (hij : i < j) (hi : v.1 ∈ Q i) (hj : v.1 ∈ Q j) :
    (sharedPairOf Q hmult v).1 = (i.val + 1, j.val + 1) := by
  have hp := mem_sharedPairFinset.mp (sharedPairOf Q hmult v).2
  have hi' := (mem_clique_iff_eq_sharedPairOf hmult v i).mp hi
  have hj' := (mem_clique_iff_eq_sharedPairOf hmult v j).mp hj
  have hij_val : i.val < j.val := hij
  ext <;> rcases hi' with h1 | h2 <;> rcases hj' with g1 | g2 <;> omega

/-- Injectivity of `sharedPairOf Q hmult` on a linear `n`-clique family with multiplicity `2`. -/
theorem sharedPairOf_injective {V : Type*} {G : SimpleGraph V} {n : ℕ} {Q : Fin n → Finset V}
    (hQ : G.IsLinearNCliqueFamily Q) (hmult : HasSharedMultiplicityTwo Q) :
    Function.Injective (sharedPairOf Q hmult) := by
  intro u v heq
  have hp := mem_sharedPairFinset.mp (sharedPairOf Q hmult u).2
  let i : Fin n := ⟨(sharedPairOf Q hmult u).1.1 - 1, by omega⟩
  let j : Fin n := ⟨(sharedPairOf Q hmult u).1.2 - 1, by omega⟩
  have hij : i ≠ j := fun h ↦ by have := congrArg Fin.val h; dsimp [i, j] at this; omega
  have hui : u.1 ∈ Q i :=
    (mem_clique_iff_eq_sharedPairOf hmult u i).mpr (Or.inl (by dsimp [i]; omega))
  have huj : u.1 ∈ Q j :=
    (mem_clique_iff_eq_sharedPairOf hmult u j).mpr (Or.inr (by dsimp [j]; omega))
  have hvi : v.1 ∈ Q i := (mem_clique_iff_eq_sharedPairOf hmult v i).mpr
    (Or.inl (by rw [← heq]; dsimp [i]; omega))
  have hvj : v.1 ∈ Q j := (mem_clique_iff_eq_sharedPairOf hmult v j).mpr
    (Or.inr (by rw [← heq]; dsimp [j]; omega))
  exact Subtype.ext (hQ.inter_subsingleton hij ⟨hui, huj⟩ ⟨hvi, hvj⟩)

/-- Canonical graph homomorphism `G.induce (sharedVertices Q) →g sharedPairGraph n` sending
every shared vertex `v` to its unique ordered clique-index pair `sharedPairOf Q hmult v`. -/
noncomputable def sharedPairOfHom {V : Type*} {G : SimpleGraph V} {n : ℕ} {Q : Fin n → Finset V}
    (hQ : G.IsLinearNCliqueFamily Q) (hmult : HasSharedMultiplicityTwo Q) :
    G.induce (sharedVertices Q) →g sharedPairGraph n where
  toFun := sharedPairOf Q hmult
  map_rel' := by
    intro u v hadj
    obtain ⟨huv, k, huk, hvk⟩ := (hQ.adj_iff u.1 v.1).mp hadj
    have hne : sharedPairOf Q hmult u ≠ sharedPairOf Q hmult v :=
      (sharedPairOf_injective hQ hmult).ne (fun h ↦ huv (congrArg Subtype.val h))
    rw [mem_clique_iff_eq_sharedPairOf hmult u k] at huk
    rw [mem_clique_iff_eq_sharedPairOf hmult v k] at hvk
    rw [sharedPairGraph_adj]
    refine ⟨hne, ?_⟩
    rcases huk with hu1 | hu2 <;> rcases hvk with hv1 | hv2
    · exact Or.inl (hu1.symm.trans hv1)
    · exact Or.inr (Or.inl (hu1.symm.trans hv2))
    · exact Or.inr (Or.inr (Or.inl (hu2.symm.trans hv1)))
    · exact Or.inr (Or.inr (Or.inr (hu2.symm.trans hv2)))

/-- For even `n ≥ 2` and any linear `n`-clique family `Q` with shared multiplicity `2`, pulling
back `evenSharedPairColoring n` along `sharedPairOf Q hmult` yields a proper `(n - 1)`-coloring of
`G.induce (sharedVertices Q)`. -/
noncomputable def evenSharedColoringOfMultTwo
    {V : Type*} {G : SimpleGraph V} {n : ℕ} {Q : Fin n → Finset V}
    (hQ : G.IsLinearNCliqueFamily Q) (hn : 2 ≤ n) (heven : Even n)
    (hmult : HasSharedMultiplicityTwo Q) :
    (G.induce (sharedVertices Q)).Coloring (Set.Icc 1 (n - 1)) :=
  (evenSharedPairColoring n hn heven).comp (sharedPairOfHom hQ hmult)

/-- Explicit formula evaluation of `evenSharedColoringOfMultTwo`: if `i < j`, `v.1 ∈ Q i`, and
`v.1 ∈ Q j`, then `v` receives color `evenSharedColorNat n (i.val + 1) (j.val + 1)`. -/
theorem evenSharedColoringOfMultTwo_val_of_mem
    {V : Type*} {G : SimpleGraph V} {n : ℕ} {Q : Fin n → Finset V}
    (hQ : G.IsLinearNCliqueFamily Q) (hn : 2 ≤ n) (heven : Even n)
    (hmult : HasSharedMultiplicityTwo Q) {v : sharedVertices Q} {i j : Fin n}
    (hij : i < j) (hi : v.1 ∈ Q i) (hj : v.1 ∈ Q j) :
    (evenSharedColoringOfMultTwo hQ hn heven hmult v : ℕ) =
      evenSharedColorNat n (i.val + 1) (j.val + 1) := by
  have hp := sharedPairOf_eq_of_mem hmult hij hi hj
  change (evenSharedColor n hn (sharedPairOf Q hmult v) : ℕ) = _
  rw [evenSharedColor_val, congrArg Prod.fst hp, congrArg Prod.snd hp]

/-- For odd `n ≥ 1` and any linear `n`-clique family `Q` with shared multiplicity `2`, pulling
back `oddSharedPairColoring n` along `sharedPairOf Q hmult` yields a proper `n`-coloring of
`G.induce (sharedVertices Q)`. -/
noncomputable def oddSharedColoringOfMultTwo
    {V : Type*} {G : SimpleGraph V} {n : ℕ} {Q : Fin n → Finset V}
    (hQ : G.IsLinearNCliqueFamily Q) (hn : 1 ≤ n) (hodd : Odd n)
    (hmult : HasSharedMultiplicityTwo Q) :
    (G.induce (sharedVertices Q)).Coloring (Set.Icc 1 n) :=
  (oddSharedPairColoring n hn hodd).comp (sharedPairOfHom hQ hmult)

/-- Explicit formula evaluation of `oddSharedColoringOfMultTwo`: if `i < j`, `v.1 ∈ Q i`, and
`v.1 ∈ Q j`, then `v` receives color `oddSharedColorNat n (i.val + 1) (j.val + 1)`. -/
theorem oddSharedColoringOfMultTwo_val_of_mem
    {V : Type*} {G : SimpleGraph V} {n : ℕ} {Q : Fin n → Finset V}
    (hQ : G.IsLinearNCliqueFamily Q) (hn : 1 ≤ n) (hodd : Odd n)
    (hmult : HasSharedMultiplicityTwo Q) {v : sharedVertices Q} {i j : Fin n}
    (hij : i < j) (hi : v.1 ∈ Q i) (hj : v.1 ∈ Q j) :
    (oddSharedColoringOfMultTwo hQ hn hodd hmult v : ℕ) =
      oddSharedColorNat n (i.val + 1) (j.val + 1) := by
  have hp := sharedPairOf_eq_of_mem hmult hij hi hj
  change (oddSharedColor n hn (sharedPairOf Q hmult v) : ℕ) = _
  rw [oddSharedColor_val, congrArg Prod.fst hp, congrArg Prod.snd hp]

/-- For `n ≥ 2` and any linear `n`-clique family `Q` on `G` with `HasSharedMultiplicityTwo Q`:
(i) if `n` is even, `evenSharedColoringOfMultTwo` properly `(n - 1)`-colors the shared vertices
of `G`;
(ii) if `n` is odd, `oddSharedColoringOfMultTwo` properly `n`-colors the shared vertices of `G`;
(iii) `G.chromaticNumber = n` (via extending the shared-vertex coloring by assigning the unused
colors of each clique to its unshared vertices). -/
theorem theorem_efl_algorithm2 {V : Type*} {G : SimpleGraph V} {n : ℕ} {Q : Fin n → Finset V}
    (hQ : G.IsLinearNCliqueFamily Q) (hn : 2 ≤ n) (hmult : HasSharedMultiplicityTwo Q) :
    (∀ heven : Even n,
      (∀ ⦃u v : sharedVertices Q⦄, (G.induce (sharedVertices Q)).Adj u v →
        evenSharedColoringOfMultTwo hQ hn heven hmult u ≠
          evenSharedColoringOfMultTwo hQ hn heven hmult v) ∧
      (G.induce (sharedVertices Q)).Colorable (n - 1)) ∧
    (∀ hodd : Odd n,
      (∀ ⦃u v : sharedVertices Q⦄, (G.induce (sharedVertices Q)).Adj u v →
        oddSharedColoringOfMultTwo hQ (by omega) hodd hmult u ≠
          oddSharedColoringOfMultTwo hQ (by omega) hodd hmult v) ∧
      (G.induce (sharedVertices Q)).Colorable n) ∧
    G.chromaticNumber = n := by
  let sharedCol : sharedVertices Q → Set.Icc 1 n := fun v ↦
    if h : Even n then
      let c := evenSharedColoringOfMultTwo hQ hn h hmult v
      ⟨c.1, c.2.1, c.2.2.trans (Nat.sub_le n 1)⟩
    else
      oddSharedColoringOfMultTwo hQ (by omega) (Nat.not_even_iff_odd.mp h) hmult v
  have hshared_valid : ∀ {u v : sharedVertices Q},
      (G.induce (sharedVertices Q)).Adj u v → sharedCol u ≠ sharedCol v := by
    intro u v hadj heq
    by_cases heven : Even n
    · have hu : sharedCol u =
          ⟨(evenSharedColoringOfMultTwo hQ hn heven hmult u).1,
            (evenSharedColoringOfMultTwo hQ hn heven hmult u).2.1,
            (evenSharedColoringOfMultTwo hQ hn heven hmult u).2.2.trans (Nat.sub_le n 1)⟩ := by
        dsimp only [sharedCol]; split_ifs; rfl
      have hv : sharedCol v =
          ⟨(evenSharedColoringOfMultTwo hQ hn heven hmult v).1,
            (evenSharedColoringOfMultTwo hQ hn heven hmult v).2.1,
            (evenSharedColoringOfMultTwo hQ hn heven hmult v).2.2.trans (Nat.sub_le n 1)⟩ := by
        dsimp only [sharedCol]; split_ifs; rfl
      rw [hu, hv] at heq
      have hval := congrArg Subtype.val heq
      exact (evenSharedColoringOfMultTwo hQ hn heven hmult).valid hadj (Subtype.ext hval)
    · have hu : sharedCol u = oddSharedColoringOfMultTwo
          hQ (by omega) (Nat.not_even_iff_odd.mp heven) hmult u := by
        dsimp only [sharedCol]; split_ifs; rfl
      have hv : sharedCol v = oddSharedColoringOfMultTwo
          hQ (by omega) (Nat.not_even_iff_odd.mp heven) hmult v := by
        dsimp only [sharedCol]; split_ifs; rfl
      rw [hu, hv] at heq
      exact (oddSharedColoringOfMultTwo
          hQ (by omega) (Nat.not_even_iff_odd.mp heven) hmult).valid hadj heq
  have hcard : Fintype.card (Set.Icc 1 n) = n := by simp
  obtain ⟨c, -, -⟩ := hQ.exists_coloring_eqOn_sharedVertices hcard
    (Coloring.mk sharedCol hshared_valid)
  have hχ : G.chromaticNumber = n :=
    le_antisymm (colorable_of_coloring_iccOne c).chromaticNumber_le
      (hQ.le_chromaticNumber (by omega))
  refine ⟨fun heven ↦ ⟨fun _ _ hadj ↦
        (evenSharedColoringOfMultTwo hQ hn heven hmult).valid hadj,
      colorable_of_coloring_iccOne
        (evenSharedColoringOfMultTwo hQ hn heven hmult)⟩,
    fun hodd ↦ ⟨fun _ _ hadj ↦
        (oddSharedColoringOfMultTwo hQ (by omega) hodd hmult).valid hadj,
      colorable_of_coloring_iccOne
        (oddSharedColoringOfMultTwo hQ (by omega) hodd hmult)⟩,
    hχ⟩

/-- Defining `4`-clique family on `Fin 12` arranged in a `4`-cycle of `4`-cliques: vertices
`0, 1, 2, 3` are shared in cyclic pairs while opposite cliques are disjoint, giving strictly fewer
than `Nat.choose 4 2 = 6` shared vertices. -/
def fourCliquesCycleCliques : Fin 4 → Finset (Fin 12)
  | ⟨0, _⟩ => {0, 1, 4, 5}
  | ⟨1, _⟩ => {1, 2, 6, 7}
  | ⟨2, _⟩ => {2, 3, 8, 9}
  | ⟨3, _⟩ => {3, 0, 10, 11}

/-- The `n = 4` sub-maximal EFL graph on `Fin 12` generated by `fourCliquesCycleCliques`. -/
def fourCliquesCycle : SimpleGraph (Fin 12) where
  Adj u v := u ≠ v ∧ ∃ i : Fin 4, u ∈ fourCliquesCycleCliques i ∧ v ∈ fourCliquesCycleCliques i
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.imp fun _ ⟨h1, h2⟩ ↦ ⟨h2, h1⟩⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Concrete sub-maximal (`|sharedVertices| = 4 < 6 = Nat.choose 4 2`) witness for `n = 4` (even):
`fourCliquesCycle` belongs to `EFL_4` with shared multiplicity `2`, `3`-colorable shared-vertex
subgraph, and chromatic number `4`. -/
theorem theorem_efl_algorithm2_fourCliquesCycle :
    fourCliquesCycle.IsLinearNCliqueFamily fourCliquesCycleCliques ∧
      HasSharedMultiplicityTwo fourCliquesCycleCliques ∧
      (sharedVertices fourCliquesCycleCliques).ncard = 4 ∧
      (fourCliquesCycle.induce (sharedVertices fourCliquesCycleCliques)).Colorable 3 ∧
      fourCliquesCycle.chromaticNumber = 4 := by
  have hQ : fourCliquesCycle.IsLinearNCliqueFamily fourCliquesCycleCliques := by
    refine ⟨?_, fun _ _ ↦ Iff.rfl, ?_, ?_⟩
    · intro v
      fin_cases v
      · exact ⟨0, by decide⟩
      · exact ⟨0, by decide⟩
      · exact ⟨1, by decide⟩
      · exact ⟨2, by decide⟩
      · exact ⟨0, by decide⟩
      · exact ⟨0, by decide⟩
      · exact ⟨1, by decide⟩
      · exact ⟨1, by decide⟩
      · exact ⟨2, by decide⟩
      · exact ⟨2, by decide⟩
      · exact ⟨3, by decide⟩
      · exact ⟨3, by decide⟩
    · intro i; fin_cases i <;> decide
    · intro i j hij a ha b hb
      fin_cases i <;> fin_cases j <;> simp only [Set.mem_inter_iff, Finset.mem_coe] at ha hb <;>
        first
        | exact absurd rfl hij
        | (rcases ha with ⟨ha1, ha2⟩; rcases hb with ⟨hb1, hb2⟩;
           fin_cases a <;> fin_cases b <;> revert ha1 ha2 hb1 hb2 <;> decide)
  have hsh_eq : sharedVertices fourCliquesCycleCliques =
      (({0, 1, 2, 3} : Finset (Fin 12)) : Set (Fin 12)) := by
    ext v
    simp only [mem_sharedVertices, Finset.mem_coe]
    fin_cases v <;> decide
  have hmult : HasSharedMultiplicityTwo fourCliquesCycleCliques := by
    rw [hasSharedMultiplicityTwo_def]
    intro v hv
    rw [hsh_eq, Finset.mem_coe] at hv
    have hcl : (Finset.univ.filter (fun i : Fin 4 ↦ v ∈ fourCliquesCycleCliques i)).card = 2 := by
      fin_cases v <;> revert hv <;> decide
    have heq : cliqueIndices fourCliquesCycleCliques v =
        Finset.univ.filter (fun i : Fin 4 ↦ v ∈ fourCliquesCycleCliques i) := by
      ext i; simp
    rwa [heq]
  have hncard : (sharedVertices fourCliquesCycleCliques).ncard = 4 := by
    rw [hsh_eq, Set.ncard_coe_finset]
    decide
  have hthm := theorem_efl_algorithm2 hQ (by decide) hmult
  exact ⟨hQ, hmult, hncard, (hthm.1 (by decide)).2, hthm.2.2⟩

/-- Concrete `n = 3` (odd) witness on `triangleOfTriangles`. -/
theorem theorem_efl_algorithm2_triangleOfTriangles :
    (triangleOfTriangles.induce (sharedVertices triangleOfTrianglesCliques)).Colorable 3 ∧
      triangleOfTriangles.chromaticNumber = 3 := by
  have hEFL := chromaticNumber_triangleOfTriangles
  have hthm := theorem_efl_algorithm2 isLinearNCliqueFamily_triangleOfTriangles (by decide)
    hEFL.2.1
  exact ⟨(hthm.2.1 (by decide)).2, hthm.2.2⟩

/-- Concrete `n = 4` (even, maximal) witness on `canonicalEFLGraph 4`. -/
theorem theorem_efl_algorithm2_canonicalEFLGraph_four :
    ((canonicalEFLGraph 4).induce (sharedVertices (canonicalEFLCliques 4))).Colorable 3 ∧
      (canonicalEFLGraph 4).chromaticNumber = 4 := by
  have hthm := theorem_efl_algorithm2 (isLinearNCliqueFamily_canonicalEFLCliques 4)
    (by decide) (hasSharedMultiplicityTwo_canonicalEFLCliques 4)
  exact ⟨(hthm.1 (by decide)).2, hthm.2.2⟩

end TheoremAlgorithm2

end Papers.arxiv_2103_00875
