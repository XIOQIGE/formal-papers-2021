module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Labib Haddad,
"A combinatorial theorem of Schur implies infinitude of primes",
arXiv:2106.03550 (2021-06-04), https://arxiv.org/abs/2106.03550.
Original paper copyright (c) 2021 Labib Haddad, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See
README.md. -/

public import Mathlib.Basic.Finite.Defs
public import Mathlib.Data.PNat.Basic
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Order.SetNotation

import PaperLib.Combinatorics.Ramsey.Folkman

/-!
# Schur's Theorem and Schur's Pigeonhole Lemma (`arXiv:2106.03550`, Section 1)

This module formalizes the first section (*The theorem of Schur*) of Labib Haddad,
*A combinatorial theorem of Schur implies infinitude of primes* (`arXiv:2106.03550`):

1. **Theorem of Schur (`Papers.arxiv_2106_03550.schurTheorem`,
   `Papers.arxiv_2106_03550.schurTheorem_surjective`)**: for every positive integer $t > 0$,
   there exists $s \ge t$ ($s > 0$) such that every (and in particular every surjective)
   $t$-coloring of the interval $[1, s]$ admits a monochromatic solution $a + b = c$ with
   $1 \le a < b < c \le s$, proved from `Combinatorics.exists_folkman_bound_fin` and
   `Combinatorics.hasMonoFiniteSums_two_iff`.
2. **Schur's lemma (`Papers.arxiv_2106_03550.schurLemma`,
   `Papers.arxiv_2106_03550.schurLemma_cover`)**: the selector/pigeonhole corollary stating that
   whenever the positive integers $\mathbb{N}_+$ are distributed into finitely many pigeonholes,
   some pigeonhole contains three positive integers $a < b < c$ with $a + b = c$, deduced directly
   from `Papers.arxiv_2106_03550.schurTheorem`.
3. **Exact two-color threshold witnesses**: `Papers.arxiv_2106_03550.schurTheorem_two_nine` and
   `Papers.arxiv_2106_03550.not_schurTheorem_two_eight` confirm $s = 9$ is sharp for $t = 2$,
   alongside `Papers.arxiv_2106_03550.exists_surjective_coloring_icc` ensuring surjective
   $t$-colorings exist whenever $0 < t \le s$.

## Main declarations

- `Papers.arxiv_2106_03550.schurTheorem_nat`: finitary Schur theorem on `ℕ → Fin t`.
- `Papers.arxiv_2106_03550.schurTheorem`: finitary Schur theorem on `[1, s] → Fin t` with
  $t \le s$ and $0 < s$.
- `Papers.arxiv_2106_03550.exists_surjective_coloring_icc`: existence of surjective $t$-colorings
  on `Set.Icc (1 : ℕ) s` whenever $0 < t \le s$.
- `Papers.arxiv_2106_03550.schurTheorem_surjective`: surjective $t$-coloring formulation of
  Schur's theorem on `[1, s] → Fin t`.
- `Papers.arxiv_2106_03550.schurLemma`: infinitary pigeonhole/coloring form of Schur's lemma on
  `ℕ+`.
- `Papers.arxiv_2106_03550.schurLemma_cover`: finite-cover formulation of Schur's lemma on `ℕ+`.
- `Papers.arxiv_2106_03550.schurTheorem_two_nine`,
  `Papers.arxiv_2106_03550.not_schurTheorem_two_eight`: sharpness witnesses for $t = 2$ at
  $s = 9$ and $s = 8$.

## Source correspondence

Corresponds to `main.tex`, Section *The theorem of Schur*
(lines 100–116):
- *Theorem of Schur* (line 106): `Papers.arxiv_2106_03550.schurTheorem`,
  `Papers.arxiv_2106_03550.schurTheorem_surjective`,
  `Papers.arxiv_2106_03550.schurTheorem_nat`,
  `Papers.arxiv_2106_03550.exists_surjective_coloring_icc`.
- *Schur's lemma* (lines 112–116): `Papers.arxiv_2106_03550.schurLemma`,
  `Papers.arxiv_2106_03550.schurLemma_cover`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2106_03550

open Combinatorics

/-- Finitary **Theorem of Schur** on `ℕ`: for every `t : ℕ`, there exists `s > 0` such that
every `t`-coloring `col : ℕ → Fin t` admits integers `1 ≤ a < b < c ≤ s` with `a + b = c` and
`col a = col b = col c`. -/
theorem schurTheorem_nat (t : ℕ) :
    ∃ s : ℕ, 0 < s ∧
      ∀ col : ℕ → Fin t,
        ∃ a b c : ℕ, 1 ≤ a ∧ a < b ∧ b < c ∧ c ≤ s ∧
          a + b = c ∧ col a = col b ∧ col b = col c := by
  obtain ⟨N, hNpos, hN⟩ := exists_folkman_bound_fin (κ := Fin t) 2
  refine ⟨N, hNpos, fun col ↦ ?_⟩
  obtain ⟨k, x, hpos, hmono, hsum⟩ := hN col
  have hmono2 : HasMonoFiniteSums N col k 2 := ⟨x, hpos, hmono, hsum⟩
  obtain ⟨a, b, ha, hab, hsum_le, hca, hcb, hcab⟩ := hasMonoFiniteSums_two_iff.mp hmono2
  exact ⟨a, b, a + b, ha, hab, Nat.lt_add_of_pos_left ha, hsum_le, rfl,
    hca.trans hcb.symm, hcb.trans hcab.symm⟩

/-- **Theorem of Schur** (`main.tex`, line 106): for every
integer `t > 0`, there exists a large enough integer `s ≥ t` (`0 < s`) such that every
`t`-coloring of the interval `[1, s]` admits a monochromatic solution `a + b = c` with
`1 ≤ a < b < c ≤ s`. -/
theorem schurTheorem (t : ℕ) (ht : 0 < t) :
    ∃ s : ℕ, t ≤ s ∧ 0 < s ∧
      ∀ col : Set.Icc (1 : ℕ) s → Fin t,
        ∃ a b c : Set.Icc (1 : ℕ) s,
          (a : ℕ) < (b : ℕ) ∧ (b : ℕ) < (c : ℕ) ∧ (a : ℕ) + (b : ℕ) = (c : ℕ) ∧
            col a = col b ∧ col b = col c := by
  obtain ⟨s₀, _, hs₀⟩ := schurTheorem_nat t
  let s : ℕ := max t s₀
  have hts : t ≤ s := le_max_left t s₀
  refine ⟨s, hts, lt_of_lt_of_le ht hts, fun col ↦ ?_⟩
  let colNat : ℕ → Fin t := fun n ↦
    if hn : n ∈ Set.Icc (1 : ℕ) s then col ⟨n, hn⟩ else ⟨0, ht⟩
  obtain ⟨a, b, c, ha, hab, hbc, hcs, habc, hcol1, hcol2⟩ := hs₀ colNat
  have hs₀_le : s₀ ≤ s := le_max_right t s₀
  have ha_mem : a ∈ Set.Icc (1 : ℕ) s := ⟨ha, by omega⟩
  have hb_mem : b ∈ Set.Icc (1 : ℕ) s := ⟨by omega, by omega⟩
  have hc_mem : c ∈ Set.Icc (1 : ℕ) s := ⟨by omega, by omega⟩
  refine ⟨⟨a, ha_mem⟩, ⟨b, hb_mem⟩, ⟨c, hc_mem⟩, hab, hbc, habc, ?_, ?_⟩
  · have hA : colNat a = col ⟨a, ha_mem⟩ := by simp [colNat, ha_mem.1, ha_mem.2]
    have hB : colNat b = col ⟨b, hb_mem⟩ := by simp [colNat, hb_mem.1, hb_mem.2]
    exact hA.symm.trans (hcol1.trans hB)
  · have hB : colNat b = col ⟨b, hb_mem⟩ := by simp [colNat, hb_mem.1, hb_mem.2]
    have hC : colNat c = col ⟨c, hc_mem⟩ := by simp [colNat, hc_mem.1, hc_mem.2]
    exact hB.symm.trans (hcol2.trans hC)

/-- Whenever `0 < t ≤ s`, surjective `t`-colorings of `[1, s]` exist, confirming that
`Papers.arxiv_2106_03550.schurTheorem` applies non-vacuously to colorings using all `t` distinct
colors. -/
theorem exists_surjective_coloring_icc {t s : ℕ} (ht : 0 < t) (hts : t ≤ s) :
    ∃ col : Set.Icc (1 : ℕ) s → Fin t, Function.Surjective col := by
  let col : Set.Icc (1 : ℕ) s → Fin t := fun n ↦
    if h : n.1 - 1 < t then ⟨n.1 - 1, h⟩ else ⟨0, ht⟩
  refine ⟨col, fun k ↦ ?_⟩
  have hk_mem : k.1 + 1 ∈ Set.Icc (1 : ℕ) s := ⟨by omega, by omega⟩
  refine ⟨⟨k.1 + 1, hk_mem⟩, ?_⟩
  ext
  simp [col]

/-- Surjective-coloring formulation of **Theorem of Schur**
(`main.tex`, line 106): for every integer `t > 0`, there exists
`s : ℕ` admitting at least one surjective `t`-coloring of `[1, s]`, and every surjective
`t`-coloring of `[1, s]` contains a monochromatic solution `a + b = c` with
`1 ≤ a < b < c ≤ s`. -/
theorem schurTheorem_surjective (t : ℕ) (ht : 0 < t) :
    ∃ s : ℕ,
      (∃ col : Set.Icc (1 : ℕ) s → Fin t, Function.Surjective col) ∧
      ∀ col : Set.Icc (1 : ℕ) s → Fin t, Function.Surjective col →
        ∃ a b c : Set.Icc (1 : ℕ) s,
          (a : ℕ) < (b : ℕ) ∧ (b : ℕ) < (c : ℕ) ∧ (a : ℕ) + (b : ℕ) = (c : ℕ) ∧
            col a = col b ∧ col b = col c := by
  obtain ⟨s, hts, _, hs⟩ := schurTheorem t ht
  exact ⟨s, exists_surjective_coloring_icc ht hts, fun col _ ↦ hs col⟩

/-- **Schur's lemma** (`main.tex`, lines 112–116): if the positive
integers `ℕ+` are distributed into a finite number of pigeonholes `pigeonhole : ℕ+ → κ`, then
at least one pigeonhole `k` contains three positive integers `a < b < c` such that
`a + b = c`. Deduced directly from `Papers.arxiv_2106_03550.schurTheorem`. -/
theorem schurLemma {κ : Type*} [Finite κ] (pigeonhole : ℕ+ → κ) :
    ∃ (k : κ) (a b c : ℕ+), a < b ∧ b < c ∧ a + b = c ∧
      pigeonhole a = k ∧ pigeonhole b = k ∧ pigeonhole c = k := by
  obtain ⟨t, ⟨e⟩⟩ := Finite.exists_equiv_fin κ
  have ht : 0 < t := Fin.pos (e (pigeonhole 1))
  obtain ⟨s, _, _, hs⟩ := schurTheorem t ht
  let col : Set.Icc (1 : ℕ) s → Fin t := fun n ↦ e (pigeonhole ⟨n.1, n.2.1⟩)
  obtain ⟨a, b, c, hab, hbc, habc, hcol1, hcol2⟩ := hs col
  let a' : ℕ+ := ⟨a.1, a.2.1⟩
  let b' : ℕ+ := ⟨b.1, b.2.1⟩
  let c' : ℕ+ := ⟨c.1, c.2.1⟩
  have hpa : pigeonhole a' = pigeonhole b' := e.injective hcol1
  have hpb : pigeonhole b' = pigeonhole c' := e.injective hcol2
  refine ⟨pigeonhole a', a', b', c', hab, hbc, Subtype.ext habc, rfl, hpa.symm, ?_⟩
  exact (hpa.trans hpb).symm

/-- Finite-cover formulation of **Schur's lemma**: if a finite family of subsets `P : ι → Set ℕ+`
covers `ℕ+`, then some `P i` contains three positive integers `a < b < c` with `a + b = c`. -/
theorem schurLemma_cover {ι : Type*} [Finite ι] (P : ι → Set ℕ+)
    (hcov : (⋃ i : ι, P i) = Set.univ) :
    ∃ (i : ι) (a b c : ℕ+), a ∈ P i ∧ b ∈ P i ∧ c ∈ P i ∧
      a < b ∧ b < c ∧ a + b = c := by
  classical
  have hmem : ∀ m : ℕ+, ∃ i : ι, m ∈ P i := fun m ↦
    Set.mem_iUnion.mp (hcov ▸ Set.mem_univ m)
  let pigeonhole : ℕ+ → ι := fun m ↦ Classical.choose (hmem m)
  obtain ⟨i, a, b, c, hab, hbc, habc, ha, hb, hc⟩ := schurLemma pigeonhole
  exact ⟨i, a, b, c,
    ha ▸ Classical.choose_spec (hmem a),
    hb ▸ Classical.choose_spec (hmem b),
    hc ▸ Classical.choose_spec (hmem c),
    hab, hbc, habc⟩

/-- Exact two-color Schur threshold witness: `s = 9` suffices for every `2`-coloring of
`[1, 9]`. -/
theorem schurTheorem_two_nine :
    ∀ col : Set.Icc (1 : ℕ) 9 → Fin 2,
      ∃ a b c : Set.Icc (1 : ℕ) 9,
        (a : ℕ) < (b : ℕ) ∧ (b : ℕ) < (c : ℕ) ∧ (a : ℕ) + (b : ℕ) = (c : ℕ) ∧
          col a = col b ∧ col b = col c := by
  intro col
  let colNat : ℕ → Fin 2 := fun n ↦ if hn : n ∈ Set.Icc (1 : ℕ) 9 then col ⟨n, hn⟩ else 0
  obtain ⟨k, x, hpos, hmono, hsum⟩ := isFolkmanRamsey_nine_two_two colNat
  obtain ⟨a, b, ha, hab, hsum_le, hca, hcb, hcab⟩ :=
    hasMonoFiniteSums_two_iff.mp ⟨x, hpos, hmono, hsum⟩
  have ha_mem : a ∈ Set.Icc (1 : ℕ) 9 := ⟨ha, by omega⟩
  have hb_mem : b ∈ Set.Icc (1 : ℕ) 9 := ⟨by omega, by omega⟩
  have hc_mem : a + b ∈ Set.Icc (1 : ℕ) 9 := ⟨by omega, hsum_le⟩
  refine ⟨⟨a, ha_mem⟩, ⟨b, hb_mem⟩, ⟨a + b, hc_mem⟩, hab, Nat.lt_add_of_pos_left ha, rfl, ?_, ?_⟩
  · have hA : colNat a = col ⟨a, ha_mem⟩ := by simp [colNat, ha_mem.1, ha_mem.2]
    have hB : colNat b = col ⟨b, hb_mem⟩ := by simp [colNat, hb_mem.1, hb_mem.2]
    exact hA.symm.trans (hca.trans (hcb.symm.trans hB))
  · have hB : colNat b = col ⟨b, hb_mem⟩ := by simp [colNat, hb_mem.1, hb_mem.2]
    have hC : colNat (a + b) = col ⟨a + b, hc_mem⟩ := by simp [colNat, hc_mem.1, hc_mem.2]
    exact hB.symm.trans (hcb.trans (hcab.symm.trans hC))

/-- Exact two-color Schur lower-bound witness: `s = 8` does not suffice for
`Papers.arxiv_2106_03550.schurTheorem` at `t = 2`, witnessed by `folkmanTwoTwoLowerColoring`. -/
theorem not_schurTheorem_two_eight :
    ∃ col : Set.Icc (1 : ℕ) 8 → Fin 2,
      ¬ ∃ a b c : Set.Icc (1 : ℕ) 8,
        (a : ℕ) < (b : ℕ) ∧ (b : ℕ) < (c : ℕ) ∧ (a : ℕ) + (b : ℕ) = (c : ℕ) ∧
          col a = col b ∧ col b = col c := by
  refine ⟨fun n ↦ folkmanTwoTwoLowerColoring n.1, ?_⟩
  rintro ⟨a, b, c, hab, _, habc, hcol1, hcol2⟩
  refine not_hasMonoFiniteSums_folkmanTwoTwoLowerColoring (folkmanTwoTwoLowerColoring a.1) ?_
  rw [hasMonoFiniteSums_two_iff]
  exact ⟨a.1, b.1, a.2.1, hab, habc ▸ c.2.2, rfl, hcol1.symm,
    habc ▸ (hcol1.trans hcol2).symm⟩

end Papers.arxiv_2106_03550
