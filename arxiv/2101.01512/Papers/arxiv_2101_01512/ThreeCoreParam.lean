module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olivier Brunat, Rishi Nath, "A crank-based
   approach to the theory of 3-core partitions", arXiv:2101.01512,
   https://arxiv.org/abs/2101.01512, DOI: https://doi.org/10.1090/proc/15748. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Young.CoreVector
public import Papers.arxiv_2101_01512.Crank

/-!
# Parameterization of $x^2 + 3y^2 = 12n + 4$ via $3$-Core Characteristic Vectors

Formalizes the connection between $3$-core partitions, pointed $3$-abaci, characteristic vectors,
and the integral solution set $\mathcal{U}_{12n+4}$ of $x^2 + 3y^2 = 12n + 4$ under standard Lean
axioms:

1. **$3$-core carriers, counts, and characteristic vectors**: `threeCoreDiagrams` ($\mathcal{E}$),
   `zeroSumVecThree` ($\mathcal{C}$), `phiThreeCoreEquiv` ($\varphi : \mathcal{E} \simeq
   \mathcal{C}$), `pairEquivZeroSumVecThree` ($\mathbb{Z}^2 \simeq \mathcal{C}$),
   `threeCorePartitions` ($\mathcal{E}_n$), `threeCoreCount` ($a_3(n)$), `charVecSet`
   ($\mathcal{C}_n$), `threeCoreEquivCharVec`, and `natCard_charVecSet`.
2. **Pointed $3$-abacus bridge**: `hasBlackBeadOverFence` and `hasWhiteBeadUnderFence` encode the
   slot predicates over and under the fence on runners $0, 1, 2$, with cardinality bridges to
   `YoungDiagram.blackBeads 3` and `YoungDiagram.whiteBeads 3`, runner mutual exclusion on
   $3$-cores, and the piecewise sign formula `pCoreVec_three_eq_ite` for `YoungDiagram.pCoreVec 3`.
3. **Injective map $\vartheta$ and orbit parameterization**: `thetaRaw`, `thetaMap` ($\vartheta :
   \mathcal{C}_n \to \mathcal{U}_{12n+4}$), `thetaMap_injective`, the $(1, 1) \bmod 3$
   representative set `repSet` ($\mathcal{F}_n$), `range_thetaMap_eq_repSet`, `thetaEquivRepSet`,
   explicit six-element orbit formulas `stepR_iter_thetaRaw`, the set parameterization `thm_main`,
   and the canonical bijections `charVecMulFinSixEquivIntSol` and `threeCoreMulFinSixEquivIntSol`.
4. **Counting identity and crank fiber recovery**: `intSolCount_twelve_mul_add_four` ($u(12n + 4) =
   6 a_3(n)$), the Remark 3.4 fiber counterexample `erratum_remark_reverse_one`, and the repaired
   crank-fiber bijections `threeCoreEquivCrankFiberTwoOne` and `threeCoreEquivCrankFiberOneOne`.

## Main declarations

- `threeCoreDiagrams`, `zeroSumVecThree`, `phiThreeCoreEquiv`, `threeCorePartitions`,
  `threeCoreCount`, `charVecSet`, `threeCoreEquivCharVec`, `natCard_charVecSet`.
- `hasBlackBeadOverFence`, `hasWhiteBeadUnderFence`, `natCard_hasBlackBeadOverFence`,
  `natCard_hasWhiteBeadUnderFence`, `not_hasBlackBeadOverFence_and_hasWhiteBeadUnderFence`,
  `pCoreVec_three_eq_ite`.
- `thetaRaw`, `thetaMap`, `thetaMap_injective`, `repSet`, `range_thetaMap_eq_repSet`,
  `thetaEquivRepSet`, `thetaOrbit`, `stepR_iter_thetaRaw`, `thm_main`,
  `charVecMulFinSixEquivIntSol`, `threeCoreMulFinSixEquivIntSol`.
- `intSolCount_twelve_mul_add_four`, `erratum_remark_reverse_one`,
  `crankMap_eq_two_one_iff_mem_repSet`, `threeCoreEquivCrankFiberTwoOne`,
  `threeCoreEquivCrankFiberOneOne`.

## Source correspondence

- `3cores-brunat-nath.tex` (`arXiv:2101.01512v1`):
  - Section 1 (, , lines 388–404) and Section 3 (lines
    678–723): `threeCoreDiagrams`, `zeroSumVecThree`, `phiThreeCoreEquiv`, `threeCorePartitions`,
    `threeCoreCount`, `charVecSet`, `threeCoreEquivCharVec`, `hasBlackBeadOverFence`,
    `hasWhiteBeadUnderFence`, `pCoreVec_three_eq_ite`.
  - Lemma 3.1 (, lines 724–744): `theta_quad_identity`, `thetaRaw`,
    `thetaMap`, `thetaMap_injective`.
  - Theorem 3.2 (, lines 750–818): `repSet`, `range_thetaMap_eq_repSet`,
    `thetaEquivRepSet`, `stepR_iter_thetaRaw`, `thm_main`, `charVecMulFinSixEquivIntSol`,
    `threeCoreMulFinSixEquivIntSol`.
  - Remark 3.3 (lines 820–826): `intSolCount_twelve_mul_add_four`.
  - Remark 3.4 (, lines 838–844): `erratum_remark_reverse_one`,
    `crankMap_eq_two_one_iff_mem_repSet`, `threeCoreEquivCrankFiberTwoOne`,
    `threeCoreEquivCrankFiberOneOne`.

## Formalization Notes

- Note on Lemma 3.1 (`3cores-brunat-nath.tex`, `arXiv:2101.01512v1`, line 737): the displayed
  rational identity prints $+\frac{1}{3}$ instead of $-\frac{1}{3}$ on the right-hand side of
  $3x^2 + 3xy + 3y^2 + x + 2y = \frac{1}{12}(6x + 3y + 1)^2 + \frac{1}{4}(3y + 1)^2 - \frac{1}{3}$
  (`theta_quad_identity_rat`); the subsequent integer equation $(6x + 3y + 1)^2 + 3(3y + 1)^2 =
  12n + 4$ on line 741 is unaffected (`theta_quad_identity`).
- In `3cores-brunat-nath.tex` (`arXiv:2101.01512v1`, Remark 3.4, , lines
  838–844), the text states that the fiber of $(\overline{1}, \overline{1})$ under the crank
  $\mathfrak{c}(u, v) = (2u, 2(u + v)) \bmod 3$ corresponds to $\mathcal{C}_n$ via $\vartheta$.
  Because $\mathrm{Im}(\vartheta) = \mathcal{F}_n$ consists of pairs with $u \equiv v \equiv
  1 \pmod 3$, their crank value is $\mathfrak{c}(1, 1) = (2, 1) \ne (1, 1)$, whereas
  $\mathfrak{c}^{-1}(1, 1)$ consists of pairs congruent to $(2, 0) \pmod 3$
  (`erratum_remark_reverse_one` at $n = 1$). Both the direct $(\overline{2}, \overline{1})$-fiber
  bijection (`threeCoreEquivCrankFiberTwoOne`) and the $R^5$-shifted $(\overline{1},
  \overline{1})$-fiber bijection (`threeCoreEquivCrankFiberOneOne`) are established below.
-/

public section

namespace Papers.arxiv_2101_01512

open scoped BigOperators

/-! ### $3$-core Young diagrams, partitions, counts, and characteristic vectors -/

/-- The set $\mathcal{E}$ of all $3$-core Young diagrams. -/
def threeCoreDiagrams : Set YoungDiagram := {μ | μ.IsCore 3}
theorem threeCoreDiagrams_def : threeCoreDiagrams = {μ : YoungDiagram | μ.IsCore 3} := (rfl)
@[simp, grind =] theorem mem_threeCoreDiagrams_iff {μ : YoungDiagram} :
    μ ∈ threeCoreDiagrams ↔ μ.IsCore 3 := (Iff.rfl)

/-- The set $\mathcal{C} = \{c \in \mathbb{Z}^3 \mid c_0 + c_1 + c_2 = 0\}$ of zero-sum $3$-core
characteristic vectors. -/
def zeroSumVecThree : Set (Fin 3 → ℤ) := {c | ∑ i : Fin 3, c i = 0}
theorem zeroSumVecThree_def : zeroSumVecThree = {c : Fin 3 → ℤ | ∑ i : Fin 3, c i = 0} := (rfl)
@[simp, grind =] theorem mem_zeroSumVecThree_iff {c : Fin 3 → ℤ} :
    c ∈ zeroSumVecThree ↔ ∑ i : Fin 3, c i = 0 := (Iff.rfl)
/-- Explicit three-term form of membership in `zeroSumVecThree`. -/
theorem mem_zeroSumVecThree_iff_add {c : Fin 3 → ℤ} :
    c ∈ zeroSumVecThree ↔ c 0 + c 1 + c 2 = 0 := by
  rw [mem_zeroSumVecThree_iff, Fin.sum_univ_three]

/-- Canonical bijection $\varphi : \mathcal{E} \simeq \mathcal{C}$ mapping each $3$-core Young
diagram to its characteristic vector `μ.pCoreVec 3`. -/
noncomputable def phiThreeCoreEquiv : threeCoreDiagrams ≃ zeroSumVecThree :=
  (Equiv.subtypeEquivRight fun _ ↦ mem_threeCoreDiagrams_iff).trans <|
    (YoungDiagram.isCoreEquivZeroSumVec 3 (by decide)).trans
      (Equiv.subtypeEquivRight fun _ ↦ mem_zeroSumVecThree_iff.symm)
@[simp, grind =] theorem coe_phiThreeCoreEquiv_apply (μ : threeCoreDiagrams) :
    (phiThreeCoreEquiv μ : Fin 3 → ℤ) = μ.1.pCoreVec 3 := by
  simp [phiThreeCoreEquiv]
@[simp, grind =] theorem pCoreVec_phiThreeCoreEquiv_symm (c : zeroSumVecThree) :
    (phiThreeCoreEquiv.symm c).1.pCoreVec 3 = c.1 := by
  simp [phiThreeCoreEquiv]

/-- Coordinate identification $\mathbb{Z}^2 \simeq \mathcal{C}$ via `(x, y) ↦ (-x - y, x, y)`. -/
def pairEquivZeroSumVecThree : (ℤ × ℤ) ≃ zeroSumVecThree where
  toFun xy := ⟨![-(xy.1 + xy.2), xy.1, xy.2], by
    rw [mem_zeroSumVecThree_iff, Fin.sum_univ_three]; dsimp; ring⟩
  invFun c := (c.1 1, c.1 2)
  left_inv _ := Prod.ext rfl rfl
  right_inv c := Subtype.ext <| funext fun i ↦ by
    have hsum : c.1 0 + c.1 1 + c.1 2 = 0 := mem_zeroSumVecThree_iff_add.1 c.2
    fin_cases i
    · dsimp; linarith
    · rfl
    · rfl
@[simp, grind =] theorem coe_pairEquivZeroSumVecThree_apply (xy : ℤ × ℤ) :
    (pairEquivZeroSumVecThree xy : Fin 3 → ℤ) = ![-(xy.1 + xy.2), xy.1, xy.2] := (rfl)
@[simp, grind =] theorem pairEquivZeroSumVecThree_symm_apply (c : zeroSumVecThree) :
    pairEquivZeroSumVecThree.symm c = (c.1 1, c.1 2) := (rfl)

/-- The set $\mathcal{E}_n$ of $3$-core integer partitions of $n$. -/
def threeCorePartitions (n : ℕ) : Set (Nat.Partition n) := {π | π.IsCore 3}
theorem threeCorePartitions_def (n : ℕ) :
    threeCorePartitions n = {π : Nat.Partition n | π.IsCore 3} := (rfl)
@[simp, grind =] theorem mem_threeCorePartitions_iff {n : ℕ} {π : Nat.Partition n} :
    π ∈ threeCorePartitions n ↔ π.IsCore 3 := (Iff.rfl)

/-- Finiteness of `threeCorePartitions n`. -/
scoped instance instFiniteThreeCorePartitions (n : ℕ) : Finite (threeCorePartitions n) :=
  Subtype.finite

/-- The count $a_3(n) = |\mathcal{E}_n|$ of $3$-core partitions of $n$. -/
noncomputable def threeCoreCount (n : ℕ) : ℕ := Nat.card (threeCorePartitions n)
theorem threeCoreCount_def (n : ℕ) : threeCoreCount n = Nat.card (threeCorePartitions n) := (rfl)
/-- `threeCoreCount n = 0` iff `threeCorePartitions n` is empty. -/
theorem threeCoreCount_eq_zero_iff (n : ℕ) :
    threeCoreCount n = 0 ↔ threeCorePartitions n = ∅ := by
  rw [threeCoreCount_def, Nat.card_eq_zero, Set.isEmpty_coe_sort]
  exact or_iff_left (not_infinite_iff_finite.2 (instFiniteThreeCorePartitions n))

/-- The set $\mathcal{C}_n = \{(x, y) \in \mathbb{Z}^2 \mid 3x^2 + 3xy + 3y^2 + x + 2y = n\}$ of
characteristic vectors of $3$-core partitions of size $n$. -/
def charVecSet (n : ℕ) : Set (ℤ × ℤ) :=
  {xy | 3 * xy.1 ^ 2 + 3 * xy.1 * xy.2 + 3 * xy.2 ^ 2 + xy.1 + 2 * xy.2 = (n : ℤ)}
theorem charVecSet_def (n : ℕ) : charVecSet n =
    {xy : ℤ × ℤ | 3 * xy.1 ^ 2 + 3 * xy.1 * xy.2 + 3 * xy.2 ^ 2 + xy.1 + 2 * xy.2 = (n : ℤ)} :=
  (rfl)
@[simp, grind =] theorem mem_charVecSet_iff {n : ℕ} {xy : ℤ × ℤ} :
    xy ∈ charVecSet n ↔
      3 * xy.1 ^ 2 + 3 * xy.1 * xy.2 + 3 * xy.2 ^ 2 + xy.1 + 2 * xy.2 = (n : ℤ) := (Iff.rfl)

/-- Canonical bijection $\mathcal{E}_n \simeq \mathcal{C}_n$ sending `π` to
`(π.pCoreVec 3 1, π.pCoreVec 3 2)`. -/
noncomputable def threeCoreEquivCharVec (n : ℕ) : threeCorePartitions n ≃ charVecSet n :=
  (Equiv.subtypeEquivRight fun _ ↦ mem_threeCorePartitions_iff).trans <|
    (Nat.Partition.threeCoreEquiv n).trans
      (Equiv.subtypeEquivRight fun _ ↦ mem_charVecSet_iff.symm)
@[simp, grind =] theorem coe_threeCoreEquivCharVec_apply (n : ℕ) (π : threeCorePartitions n) :
    (threeCoreEquivCharVec n π : ℤ × ℤ) = (π.1.pCoreVec 3 1, π.1.pCoreVec 3 2) := by
  simp [threeCoreEquivCharVec]
@[simp, grind =] theorem pCoreVec_threeCoreEquivCharVec_symm (n : ℕ) (xy : charVecSet n) :
    ((threeCoreEquivCharVec n).symm xy).1.pCoreVec 3 = ![-(xy.1.1 + xy.1.2), xy.1.1, xy.1.2] := by
  simp [threeCoreEquivCharVec]
/-- Conjugating a $3$-core partition sends its characteristic vector `(x, y)` to
`(-x, x + y)`. -/
theorem threeCoreEquivCharVec_conjugate (n : ℕ) (π : threeCorePartitions n) :
    (threeCoreEquivCharVec n ⟨π.1.conjugate,
      mem_threeCorePartitions_iff.2
        (Nat.Partition.isCore_conjugate_iff.2 (mem_threeCorePartitions_iff.1 π.2))⟩ : ℤ × ℤ) =
      (-(threeCoreEquivCharVec n π).1.1,
        (threeCoreEquivCharVec n π).1.1 + (threeCoreEquivCharVec n π).1.2) := by
  simpa [threeCoreEquivCharVec] using
    Nat.Partition.threeCoreEquiv_conjugate n ⟨π.1, mem_threeCorePartitions_iff.1 π.2⟩

/-- Finiteness of `charVecSet n` transferred across `threeCoreEquivCharVec n`. -/
scoped instance instFiniteCharVecSet (n : ℕ) : Finite (charVecSet n) :=
  Finite.of_equiv (threeCorePartitions n) (threeCoreEquivCharVec n)

/-- The cardinality of `charVecSet n` equals `threeCoreCount n`. -/
theorem natCard_charVecSet (n : ℕ) : Nat.card (charVecSet n) = threeCoreCount n := by
  rw [threeCoreCount_def]; exact Nat.card_congr (threeCoreEquivCharVec n).symm

/-! ### Pointed $3$-abacus interpretation -/

/-- Runner `r : Fin 3` of the pointed $3$-abacus of `μ` has a black bead over the fence at slot
`q : ℕ` when `3 * q + r.1 ∈ μ.frobeniusTop`. -/
def hasBlackBeadOverFence (μ : YoungDiagram) (r : Fin 3) (q : ℕ) : Prop :=
  3 * q + r.1 ∈ μ.frobeniusTop
theorem hasBlackBeadOverFence_def (μ : YoungDiagram) (r : Fin 3) (q : ℕ) :
    hasBlackBeadOverFence μ r q ↔ 3 * q + r.1 ∈ μ.frobeniusTop := (Iff.rfl)
@[simp, grind =] theorem hasBlackBeadOverFence_iff {μ : YoungDiagram} {r : Fin 3} {q : ℕ} :
    hasBlackBeadOverFence μ r q ↔ 3 * q + r.1 ∈ μ.frobeniusTop := (Iff.rfl)
/-- Decidability of `hasBlackBeadOverFence`. -/
instance instDecidableHasBlackBeadOverFence (μ : YoungDiagram) (r : Fin 3) (q : ℕ) :
    Decidable (hasBlackBeadOverFence μ r q) :=
  decidable_of_iff (3 * q + r.1 ∈ μ.frobeniusTop) hasBlackBeadOverFence_iff.symm

/-- Runner `r : Fin 3` of the pointed $3$-abacus of `μ` has a white bead under the fence at slot
`q : ℕ` when `3 * q + (2 - r.1) ∈ μ.frobeniusBot`. -/
def hasWhiteBeadUnderFence (μ : YoungDiagram) (r : Fin 3) (q : ℕ) : Prop :=
  3 * q + (2 - r.1) ∈ μ.frobeniusBot
theorem hasWhiteBeadUnderFence_def (μ : YoungDiagram) (r : Fin 3) (q : ℕ) :
    hasWhiteBeadUnderFence μ r q ↔ 3 * q + (2 - r.1) ∈ μ.frobeniusBot := (Iff.rfl)
@[simp, grind =] theorem hasWhiteBeadUnderFence_iff {μ : YoungDiagram} {r : Fin 3} {q : ℕ} :
    hasWhiteBeadUnderFence μ r q ↔ 3 * q + (2 - r.1) ∈ μ.frobeniusBot := (Iff.rfl)
/-- Decidability of `hasWhiteBeadUnderFence`. -/
instance instDecidableHasWhiteBeadUnderFence (μ : YoungDiagram) (r : Fin 3) (q : ℕ) :
    Decidable (hasWhiteBeadUnderFence μ r q) :=
  decidable_of_iff (3 * q + (2 - r.1) ∈ μ.frobeniusBot) hasWhiteBeadUnderFence_iff.symm

/-- Reversed-runner form: runner `2 - r` (`r.rev`) has a white bead under the fence at slot `q`
iff `3 * q + r.1` is a Frobenius leg of `μ`. -/
theorem hasWhiteBeadUnderFence_rev_iff (μ : YoungDiagram) (r : Fin 3) (q : ℕ) :
    hasWhiteBeadUnderFence μ r.rev q ↔ 3 * q + r.1 ∈ μ.frobeniusBot := by
  rw [hasWhiteBeadUnderFence_iff]
  have hr : 2 - r.rev.1 = r.1 := by fin_cases r <;> rfl
  rw [hr]

/-- Bijection between black-bead slot positions on runner `r` and Frobenius arms of `μ` congruent
to `r` modulo `3`. -/
def blackBeadOverFenceEquiv (μ : YoungDiagram) (r : Fin 3) :
    {q : ℕ // hasBlackBeadOverFence μ r q} ≃
      {a : ℕ // a ∈ μ.frobeniusTop.filter (· % 3 = r.1)} where
  toFun q := ⟨3 * q.1 + r.1, Finset.mem_filter.2 ⟨q.2, by have := r.2; omega⟩⟩
  invFun a := ⟨a.1 / 3, by
    obtain ⟨ha, hmod⟩ := Finset.mem_filter.1 a.2
    rw [hasBlackBeadOverFence_iff, show 3 * (a.1 / 3) + r.1 = a.1 by omega]; exact ha⟩
  left_inv q := Subtype.ext (by have := r.2; dsimp; omega)
  right_inv a := Subtype.ext (by
    obtain ⟨_, hmod⟩ := Finset.mem_filter.1 a.2; dsimp; omega)

/-- Bijection between white-bead slot positions on runner `r` and Frobenius legs of `μ` congruent
to `2 - r` modulo `3`. -/
def whiteBeadUnderFenceEquiv (μ : YoungDiagram) (r : Fin 3) :
    {q : ℕ // hasWhiteBeadUnderFence μ r q} ≃
      {b : ℕ // b ∈ μ.frobeniusBot.filter (· % 3 = 3 - 1 - r.1)} where
  toFun q := ⟨3 * q.1 + (2 - r.1), Finset.mem_filter.2 ⟨q.2, by have := r.2; omega⟩⟩
  invFun b := ⟨b.1 / 3, by
    obtain ⟨hb, hmod⟩ := Finset.mem_filter.1 b.2
    rw [hasWhiteBeadUnderFence_iff, show 3 * (b.1 / 3) + (2 - r.1) = b.1 by omega]; exact hb⟩
  left_inv q := Subtype.ext (by have := r.2; dsimp; omega)
  right_inv b := Subtype.ext (by
    obtain ⟨_, hmod⟩ := Finset.mem_filter.1 b.2; dsimp; omega)

/-- Finiteness of black-bead slots over the fence on runner `r`. -/
scoped instance instFiniteBlackBeadOverFence (μ : YoungDiagram) (r : Fin 3) :
    Finite {q : ℕ // hasBlackBeadOverFence μ r q} :=
  Finite.of_equiv _ (blackBeadOverFenceEquiv μ r).symm

/-- Finiteness of white-bead slots under the fence on runner `r`. -/
scoped instance instFiniteWhiteBeadUnderFence (μ : YoungDiagram) (r : Fin 3) :
    Finite {q : ℕ // hasWhiteBeadUnderFence μ r q} :=
  Finite.of_equiv _ (whiteBeadUnderFenceEquiv μ r).symm

/-- The number of black beads over the fence on runner `r` equals `μ.blackBeads 3 r.1`. -/
theorem natCard_hasBlackBeadOverFence (μ : YoungDiagram) (r : Fin 3) :
    Nat.card {q : ℕ // hasBlackBeadOverFence μ r q} = μ.blackBeads 3 r.1 := by
  rw [Nat.card_congr (blackBeadOverFenceEquiv μ r), Nat.card_eq_fintype_card, Fintype.card_coe,
    YoungDiagram.blackBeads_def]

/-- The number of white beads under the fence on runner `r` equals `μ.whiteBeads 3 r.1`. -/
theorem natCard_hasWhiteBeadUnderFence (μ : YoungDiagram) (r : Fin 3) :
    Nat.card {q : ℕ // hasWhiteBeadUnderFence μ r q} = μ.whiteBeads 3 r.1 := by
  rw [Nat.card_congr (whiteBeadUnderFenceEquiv μ r), Nat.card_eq_fintype_card, Fintype.card_coe,
    YoungDiagram.whiteBeads_def]

/-- Across all three runners, the total number of black beads over the fence equals the total
number of white beads under the fence (namely `μ.durfee`). -/
theorem sum_natCard_blackBeads_eq_whiteBeads (μ : YoungDiagram) :
    (∑ r : Fin 3, Nat.card {q : ℕ // hasBlackBeadOverFence μ r q}) =
      ∑ r : Fin 3, Nat.card {q : ℕ // hasWhiteBeadUnderFence μ r q} := by
  simp_rw [natCard_hasBlackBeadOverFence, natCard_hasWhiteBeadUnderFence]
  rw [μ.sum_blackBeads_eq_durfee (by decide), μ.sum_whiteBeads_eq_durfee (by decide)]

/-- On a $3$-core Young diagram `μ`, no runner `r` can simultaneously have a black bead over the
fence and a white bead under the fence. -/
theorem not_hasBlackBeadOverFence_and_hasWhiteBeadUnderFence {μ : YoungDiagram}
    (hcore : μ.IsCore 3) (r : Fin 3) (q₁ q₂ : ℕ) :
    ¬ (hasBlackBeadOverFence μ r q₁ ∧ hasWhiteBeadUnderFence μ r q₂) := by
  rintro ⟨hb, hw⟩
  obtain ⟨i, hi_dur, harm⟩ := YoungDiagram.mem_frobeniusTop_iff.1 hb
  obtain ⟨j, hj_dur, hleg⟩ := YoungDiagram.mem_frobeniusBot_iff.1 hw
  have hii : (i, i) ∈ μ := YoungDiagram.lt_durfee_iff.1 hi_dur
  have hjj : (j, j) ∈ μ := YoungDiagram.lt_durfee_iff.1 hj_dur
  have hij_mem : (i, j) ∈ μ := by
    rcases le_total i j with hij | hji
    · exact μ.isLowerSet (Prod.mk_le_mk.2 ⟨hij, le_rfl⟩) hjj
    · exact μ.isLowerSet (Prod.mk_le_mk.2 ⟨le_rfl, hji⟩) hii
  have hri : i < μ.rowLen i := YoungDiagram.mem_iff_lt_rowLen.1 hii
  have hcj : j < μ.colLen j := YoungDiagram.mem_iff_lt_colLen.1 hjj
  have hrj : j < μ.rowLen i := YoungDiagram.mem_iff_lt_rowLen.1 hij_mem
  have hci : i < μ.colLen j := YoungDiagram.mem_iff_lt_colLen.1 hij_mem
  rw [μ.frobeniusArm_eq_rowLen_sub] at harm
  rw [μ.frobeniusLeg_eq_colLen_sub] at hleg
  have hr_lt : r.1 < 3 := r.2
  have hhook : μ.hookLength (i, j) = 3 * (q₁ + q₂ + 1) := by
    rw [YoungDiagram.hookLength_def, YoungDiagram.armLength_def, YoungDiagram.legLength_def]
    dsimp only
    omega
  exact YoungDiagram.isCore_iff.1 hcore (i, j) hij_mem ⟨q₁ + q₂ + 1, hhook⟩

/-- On a $3$-core Young diagram `μ`, each runner has either zero white beads under the fence or
zero black beads over the fence. -/
theorem whiteBeads_eq_zero_or_blackBeads_eq_zero_of_isCore_three {μ : YoungDiagram}
    (hcore : μ.IsCore 3) (r : Fin 3) :
    μ.whiteBeads 3 r.1 = 0 ∨ μ.blackBeads 3 r.1 = 0 := by
  by_contra h
  push Not at h
  rw [← natCard_hasWhiteBeadUnderFence μ r, ← natCard_hasBlackBeadOverFence μ r] at h
  obtain ⟨q₂, hq₂⟩ := nonempty_subtype.1 (Nat.card_pos_iff.1 (Nat.pos_of_ne_zero h.1)).1
  obtain ⟨q₁, hq₁⟩ := nonempty_subtype.1 (Nat.card_pos_iff.1 (Nat.pos_of_ne_zero h.2)).1
  exact not_hasBlackBeadOverFence_and_hasWhiteBeadUnderFence hcore r q₁ q₂ ⟨hq₁, hq₂⟩

/-- Piecewise pointed-abacus formula for `μ.pCoreVec 3 r` on a $3$-core Young diagram `μ`: if
runner `r` has no white bead under the fence, `c_r = blackBeads`; otherwise `c_r = -whiteBeads`. -/
theorem pCoreVec_three_eq_ite {μ : YoungDiagram} (hcore : μ.IsCore 3) (r : Fin 3) :
    μ.pCoreVec 3 r =
      if μ.whiteBeads 3 r.1 = 0 then (μ.blackBeads 3 r.1 : ℤ)
      else -(μ.whiteBeads 3 r.1 : ℤ) := by
  rw [YoungDiagram.pCoreVec_def]
  split_ifs with hw
  · rw [hw, Nat.cast_zero, sub_zero]
  · rcases whiteBeads_eq_zero_or_blackBeads_eq_zero_of_isCore_three hcore r with hw0 | hb0
    · exact absurd hw0 hw
    · rw [hb0, Nat.cast_zero, zero_sub]

/-! ### Injective map $\vartheta : \mathcal{C}_n \to \mathcal{U}_{12n+4}$ -/

/-- Exact integer completion-of-squares identity relating the $3$-core quadratic weight to
$x^2 + 3y^2$. -/
theorem theta_quad_identity (x y : ℤ) :
    (6 * x + 3 * y + 1) ^ 2 + 3 * (3 * y + 1) ^ 2 =
      12 * (3 * x ^ 2 + 3 * x * y + 3 * y ^ 2 + x + 2 * y) + 4 := by
  ring

/-- Rational form of `theta_quad_identity` with the exact `- 1 / 3` constant term. -/
theorem theta_quad_identity_rat (x y : ℚ) :
    3 * x ^ 2 + 3 * x * y + 3 * y ^ 2 + x + 2 * y =
      1 / 12 * (6 * x + 3 * y + 1) ^ 2 + 1 / 4 * (3 * y + 1) ^ 2 - 1 / 3 := by
  ring

/-- Raw affine embedding `(x, y) ↦ (6x + 3y + 1, 3y + 1)` on `ℤ × ℤ`. -/
def thetaRaw (xy : ℤ × ℤ) : ℤ × ℤ := (6 * xy.1 + 3 * xy.2 + 1, 3 * xy.2 + 1)
theorem thetaRaw_def (xy : ℤ × ℤ) :
    thetaRaw xy = (6 * xy.1 + 3 * xy.2 + 1, 3 * xy.2 + 1) := (rfl)
@[simp, grind =] theorem fst_thetaRaw (xy : ℤ × ℤ) :
    (thetaRaw xy).1 = 6 * xy.1 + 3 * xy.2 + 1 := (rfl)
@[simp, grind =] theorem snd_thetaRaw (xy : ℤ × ℤ) : (thetaRaw xy).2 = 3 * xy.2 + 1 := (rfl)

/-- The affine map `thetaRaw` is injective on `ℤ × ℤ`. -/
theorem thetaRaw_injective : Function.Injective thetaRaw := by
  intro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h
  have h1 : 6 * x₁ + 3 * y₁ + 1 = 6 * x₂ + 3 * y₂ + 1 := congrArg Prod.fst h
  have h2 : 3 * y₁ + 1 = 3 * y₂ + 1 := congrArg Prod.snd h
  exact Prod.ext (by omega) (by omega)

/-- `thetaRaw xy` lies in `intSolSet (12 * n + 4)` if and only if `xy ∈ charVecSet n`. -/
@[grind =] theorem thetaRaw_mem_intSolSet_iff {n : ℕ} {xy : ℤ × ℤ} :
    thetaRaw xy ∈ intSolSet (12 * n + 4) ↔ xy ∈ charVecSet n := by
  rw [mem_intSolSet_iff, mem_charVecSet_iff, fst_thetaRaw, snd_thetaRaw, theta_quad_identity]
  push_cast
  omega

/-- Embedding $\vartheta : \mathcal{C}_n \to \mathcal{U}_{12n+4}$ sending `(x, y)` to
`(6x + 3y + 1, 3y + 1)`. -/
def thetaMap (n : ℕ) (xy : charVecSet n) : intSolSet (12 * n + 4) :=
  ⟨thetaRaw xy.1, thetaRaw_mem_intSolSet_iff.2 xy.2⟩
theorem thetaMap_def (n : ℕ) (xy : charVecSet n) :
    thetaMap n xy = ⟨thetaRaw xy.1, thetaRaw_mem_intSolSet_iff.2 xy.2⟩ := (rfl)
@[simp, grind =] theorem coe_thetaMap (n : ℕ) (xy : charVecSet n) :
    (thetaMap n xy : ℤ × ℤ) = thetaRaw xy.1 := (rfl)

/-- For every `n : ℕ`, the map `thetaMap n : charVecSet n → intSolSet (12 * n + 4)` is
injective. -/
theorem thetaMap_injective (n : ℕ) : Function.Injective (thetaMap n) := fun _ _ h ↦
  Subtype.ext (thetaRaw_injective (congrArg Subtype.val h))

/-! ### Orbit representative set $\mathcal{F}_n$ and parameterization of $\mathcal{U}_{12n+4}$ -/

/-- The subset $\mathcal{F}_n \subseteq \mathcal{U}_{12n+4}$ of solutions congruent to $(1, 1)$
modulo $3$. -/
def repSet (n : ℕ) : Set (intSolSet (12 * n + 4)) :=
  {p | p.1.1 ≡ 1 [ZMOD 3] ∧ p.1.2 ≡ 1 [ZMOD 3]}
theorem repSet_def (n : ℕ) :
    repSet n = {p : intSolSet (12 * n + 4) | p.1.1 ≡ 1 [ZMOD 3] ∧ p.1.2 ≡ 1 [ZMOD 3]} := (rfl)
@[simp, grind =] theorem mem_repSet_iff {n : ℕ} {p : intSolSet (12 * n + 4)} :
    p ∈ repSet n ↔ p.1.1 ≡ 1 [ZMOD 3] ∧ p.1.2 ≡ 1 [ZMOD 3] := (Iff.rfl)

/-- Every value of `thetaMap n` belongs to `repSet n`. -/
theorem thetaMap_mem_repSet (n : ℕ) (xy : charVecSet n) : thetaMap n xy ∈ repSet n := by
  rw [mem_repSet_iff, coe_thetaMap, fst_thetaRaw, snd_thetaRaw, Int.modEq_iff_dvd,
    Int.modEq_iff_dvd]
  exact ⟨⟨-2 * xy.1.1 - xy.1.2, by ring⟩, ⟨-xy.1.2, by ring⟩⟩

/-- The image of `thetaMap n` equals `repSet n`. -/
theorem range_thetaMap_eq_repSet (n : ℕ) : Set.range (thetaMap n) = repSet n := by
  ext p
  simp only [Set.mem_range, mem_repSet_iff]
  refine ⟨fun ⟨xy, hxy⟩ ↦ hxy ▸ thetaMap_mem_repSet n xy, fun ⟨hu1, hv1⟩ ↦ ?_⟩
  set u : ℤ := p.1.1
  set v : ℤ := p.1.2
  set z : ℤ := u - v
  have hsol : (z + v) ^ 2 + 3 * v ^ 2 = 12 * (n : ℤ) + 4 := by
    have hp := mem_intSolSet_iff.1 p.2
    have huv : z + v = u := sub_add_cancel u v
    rw [huv]; exact_mod_cast hp
  have hz_even : 2 ∣ z := by
    have hsq : z ^ 2 % 2 = 0 := by
      have hmod := congrArg (· % 2) (show z ^ 2 + 2 * (z * v + 2 * v ^ 2) = 12 * (n : ℤ) + 4 by
        linarith)
      omega
    rcases Int.emod_two_eq_zero_or_one z with hz0 | hz1
    · exact Int.dvd_of_emod_eq_zero hz0
    · exfalso; have : z ^ 2 % 2 = 1 := by simp [sq, Int.mul_emod, hz1]
      omega
  have hz_three : 3 ∣ z := by
    have hmod : v ≡ u [ZMOD 3] := hv1.trans hu1.symm
    exact hmod.dvd
  obtain ⟨x, hx⟩ : 6 ∣ z := by
    obtain ⟨a, ha⟩ := hz_even; obtain ⟨b, hb⟩ := hz_three
    exact ⟨a - b, by linarith⟩
  obtain ⟨y, hy⟩ : ∃ y : ℤ, v = 3 * y + 1 := by
    obtain ⟨s, hs⟩ := hv1.symm.dvd
    exact ⟨s, by linarith⟩
  have htheta : thetaRaw (x, y) = p.1 := by
    ext <;> dsimp only [thetaRaw, u, v, z] at hx hy ⊢ <;> linarith
  have hmem : (x, y) ∈ charVecSet n := thetaRaw_mem_intSolSet_iff.1 (htheta.symm ▸ p.2)
  exact ⟨⟨(x, y), hmem⟩, Subtype.ext htheta⟩

/-- Canonical bijection $\mathcal{C}_n \simeq \mathcal{F}_n$ induced by `thetaMap n`. -/
noncomputable def thetaEquivRepSet (n : ℕ) : charVecSet n ≃ repSet n :=
  (Equiv.ofInjective (thetaMap n) (thetaMap_injective n)).trans
    (Equiv.subtypeEquivRight fun p ↦ by rw [range_thetaMap_eq_repSet])
@[simp, grind =] theorem coe_thetaEquivRepSet_apply (n : ℕ) (xy : charVecSet n) :
    ((thetaEquivRepSet n xy : repSet n) : intSolSet (12 * n + 4)) = thetaMap n xy := by
  simp [thetaEquivRepSet]

/-- Every value of `thetaRaw` has coordinates of equal parity (`2 ∣ u + v`). -/
theorem two_dvd_add_thetaRaw (xy : ℤ × ℤ) : 2 ∣ (thetaRaw xy).1 + (thetaRaw xy).2 :=
  ⟨3 * xy.1 + 3 * xy.2 + 1, by rw [fst_thetaRaw, snd_thetaRaw]; ring⟩

/-- Explicit six-element `stepR`-orbit tuple attached to `xy = (x, y) ∈ ℤ × ℤ`. -/
def thetaOrbit (xy : ℤ × ℤ) : Fin 6 → ℤ × ℤ :=
  ![(6 * xy.1 + 3 * xy.2 + 1, 3 * xy.2 + 1),
    (3 * xy.1 - 3 * xy.2 - 1, 3 * xy.1 + 3 * xy.2 + 1),
    (-3 * xy.1 - 6 * xy.2 - 2, 3 * xy.1),
    (-6 * xy.1 - 3 * xy.2 - 1, -3 * xy.2 - 1),
    (-3 * xy.1 + 3 * xy.2 + 1, -3 * xy.1 - 3 * xy.2 - 1),
    (3 * xy.1 + 6 * xy.2 + 2, -3 * xy.1)]
theorem thetaOrbit_def (xy : ℤ × ℤ) : thetaOrbit xy =
    ![(6 * xy.1 + 3 * xy.2 + 1, 3 * xy.2 + 1),
      (3 * xy.1 - 3 * xy.2 - 1, 3 * xy.1 + 3 * xy.2 + 1),
      (-3 * xy.1 - 6 * xy.2 - 2, 3 * xy.1),
      (-6 * xy.1 - 3 * xy.2 - 1, -3 * xy.2 - 1),
      (-3 * xy.1 + 3 * xy.2 + 1, -3 * xy.1 - 3 * xy.2 - 1),
      (3 * xy.1 + 6 * xy.2 + 2, -3 * xy.1)] := (rfl)
@[simp, grind =] theorem thetaOrbit_zero (xy : ℤ × ℤ) :
    thetaOrbit xy 0 = (6 * xy.1 + 3 * xy.2 + 1, 3 * xy.2 + 1) := (rfl)
@[simp, grind =] theorem thetaOrbit_one (xy : ℤ × ℤ) :
    thetaOrbit xy 1 = (3 * xy.1 - 3 * xy.2 - 1, 3 * xy.1 + 3 * xy.2 + 1) := (rfl)
@[simp, grind =] theorem thetaOrbit_two (xy : ℤ × ℤ) :
    thetaOrbit xy 2 = (-3 * xy.1 - 6 * xy.2 - 2, 3 * xy.1) := (rfl)
@[simp, grind =] theorem thetaOrbit_three (xy : ℤ × ℤ) :
    thetaOrbit xy 3 = (-6 * xy.1 - 3 * xy.2 - 1, -3 * xy.2 - 1) := (rfl)
@[simp, grind =] theorem thetaOrbit_four (xy : ℤ × ℤ) :
    thetaOrbit xy 4 = (-3 * xy.1 + 3 * xy.2 + 1, -3 * xy.1 - 3 * xy.2 - 1) := (rfl)
@[simp, grind =] theorem thetaOrbit_five (xy : ℤ × ℤ) :
    thetaOrbit xy 5 = (3 * xy.1 + 6 * xy.2 + 2, -3 * xy.1) := (rfl)

/-- Explicit formulas for `stepR^[i.1] (thetaRaw xy)` across all `i : Fin 6`. -/
theorem stepR_iter_thetaRaw (xy : ℤ × ℤ) (i : Fin 6) :
    stepR^[i.1] (thetaRaw xy) = thetaOrbit xy i := by
  have hpar := two_dvd_add_thetaRaw xy
  fin_cases i
  · rfl
  · change stepR^[1] (thetaRaw xy) = thetaOrbit xy 1
    rw [stepR_iter_one, fst_thetaRaw, snd_thetaRaw, thetaOrbit_one]
    ext <;> omega
  · change stepR^[2] (thetaRaw xy) = thetaOrbit xy 2
    rw [stepR_iter_two hpar, fst_thetaRaw, snd_thetaRaw, thetaOrbit_two]
    ext <;> omega
  · change stepR^[3] (thetaRaw xy) = thetaOrbit xy 3
    rw [stepR_iter_three hpar, fst_thetaRaw, snd_thetaRaw, thetaOrbit_three]
    ext <;> omega
  · change stepR^[4] (thetaRaw xy) = thetaOrbit xy 4
    rw [stepR_iter_four hpar, fst_thetaRaw, snd_thetaRaw, thetaOrbit_four]
    ext <;> omega
  · change stepR^[5] (thetaRaw xy) = thetaOrbit xy 5
    rw [stepR_iter_five hpar, fst_thetaRaw, snd_thetaRaw, thetaOrbit_five]
    ext <;> omega

/-- Canonical orbit bijection $\mathcal{C}_n \times \mathrm{Fin}\,6 \simeq \mathcal{U}_{12n+4}$
sending `(xy, i)` to `rGen ^ (i : ℕ) • thetaMap n xy`. -/
noncomputable def charVecMulFinSixEquivIntSol (n : ℕ) :
    charVecSet n × Fin 6 ≃ intSolSet (12 * n + 4) :=
  Equiv.ofBijective (fun p ↦ rGen ^ (p.2 : ℕ) • thetaMap n p.1) ⟨by
    rintro ⟨xy₁, i₁⟩ ⟨xy₂, i₂⟩ heq
    dsimp only at heq
    have horb : thetaMap n xy₂ ∈ MulAction.orbit crankG (thetaMap n xy₁) :=
      ⟨(rGen ^ (i₂ : ℕ))⁻¹ * rGen ^ (i₁ : ℕ), by dsimp only; rw [mul_smul, heq, inv_smul_smul]⟩
    obtain ⟨q, _, huniq⟩ := existsUnique_mod_three_one_one_in_orbit (thetaMap n xy₁)
    have h1 := thetaMap_mem_repSet n xy₁
    have h2 := thetaMap_mem_repSet n xy₂
    have hq1 : thetaMap n xy₁ = q := huniq _ ⟨MulAction.mem_orbit_self _, h1.1, h1.2⟩
    have hq2 : thetaMap n xy₂ = q := huniq _ ⟨horb, h2.1, h2.2⟩
    obtain rfl : xy₁ = xy₂ := thetaMap_injective n (hq1.trans hq2.symm)
    have hfix : ((rGen ^ (i₂ : ℕ))⁻¹ * rGen ^ (i₁ : ℕ)) • thetaMap n xy₁ = thetaMap n xy₁ := by
      rw [mul_smul, heq, inv_smul_smul]
    have hpow : rGen ^ (i₁ : ℕ) = rGen ^ (i₂ : ℕ) :=
      (eq_of_inv_mul_eq_one
        ((crankG_smul_intSolSet_eq_self_iff (by omega)
          ((rGen ^ (i₂ : ℕ))⁻¹ * rGen ^ (i₁ : ℕ)) (thetaMap n xy₁)).1 hfix)).symm
    have hmod : (i₁ : ℕ) ≡ (i₂ : ℕ) [MOD 6] := by
      have := pow_eq_pow_iff_modEq.1 hpow; rwa [orderOf_rGen] at this
    exact Prod.ext rfl (Fin.ext (hmod.eq_of_lt_of_lt i₁.2 i₂.2)),
  fun p ↦ by
    obtain ⟨q, ⟨⟨g, hgp⟩, hq1, hq2⟩, _⟩ := existsUnique_mod_three_one_one_in_orbit p
    have hq_rep : q ∈ repSet n := ⟨hq1, hq2⟩
    rw [← range_thetaMap_eq_repSet n] at hq_rep
    obtain ⟨xy, hxy⟩ := hq_rep
    obtain ⟨i, hi⟩ := exists_pow_lt_six_of_mem_crankG g⁻¹
    refine ⟨(xy, i), ?_⟩
    dsimp only
    rw [← hi, hxy, ← hgp, inv_smul_smul]⟩

@[simp, grind =] theorem coe_charVecMulFinSixEquivIntSol_apply (n : ℕ) (xy : charVecSet n)
    (i : Fin 6) :
    (charVecMulFinSixEquivIntSol n (xy, i) : ℤ × ℤ) = thetaOrbit xy.1 i := by
  change ((rGen ^ (i : ℕ) • thetaMap n xy : intSolSet (12 * n + 4)) : ℤ × ℤ) = thetaOrbit xy.1 i
  rw [rGen_pow_smul_intSolSet, coe_thetaMap, stepR_iter_thetaRaw]

/-- Canonical bijection $\mathcal{E}_n \times \mathrm{Fin}\,6 \simeq \mathcal{U}_{12n+4}$ between
pairs of a $3$-core partition of $n$ with an orbit index in `Fin 6` and integral solutions to
$x^2 + 3y^2 = 12n + 4$. -/
noncomputable def threeCoreMulFinSixEquivIntSol (n : ℕ) :
    threeCorePartitions n × Fin 6 ≃ intSolSet (12 * n + 4) :=
  (Equiv.prodCongr (threeCoreEquivCharVec n) (Equiv.refl (Fin 6))).trans
    (charVecMulFinSixEquivIntSol n)

@[simp, grind =] theorem coe_threeCoreMulFinSixEquivIntSol_apply (n : ℕ)
    (π : threeCorePartitions n) (i : Fin 6) :
    (threeCoreMulFinSixEquivIntSol n (π, i) : ℤ × ℤ) =
      thetaOrbit (threeCoreEquivCharVec n π).1 i := by
  simp [threeCoreMulFinSixEquivIntSol]

/-- Explicit six-branch parameterization of $\mathcal{U}_{12n+4}$ in terms of characteristic
vectors $(x, y) \in \mathcal{C}_n$. -/
theorem thm_main (n : ℕ) :
    intSolSet (12 * n + 4) =
      {uv : ℤ × ℤ | ∃ xy ∈ charVecSet n,
        uv = (6 * xy.1 + 3 * xy.2 + 1, 3 * xy.2 + 1) ∨
        uv = (3 * xy.1 - 3 * xy.2 - 1, 3 * xy.1 + 3 * xy.2 + 1) ∨
        uv = (-3 * xy.1 - 6 * xy.2 - 2, 3 * xy.1) ∨
        uv = (-6 * xy.1 - 3 * xy.2 - 1, -3 * xy.2 - 1) ∨
        uv = (-3 * xy.1 + 3 * xy.2 + 1, -3 * xy.1 - 3 * xy.2 - 1) ∨
        uv = (3 * xy.1 + 6 * xy.2 + 2, -3 * xy.1)} := by
  ext uv
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro huv
    obtain ⟨⟨xy, i⟩, hxyi⟩ := (charVecMulFinSixEquivIntSol n).surjective ⟨uv, huv⟩
    have huv_eq : uv = thetaOrbit xy.1 i := by
      have := congrArg Subtype.val hxyi.symm
      rwa [coe_charVecMulFinSixEquivIntSol_apply] at this
    refine ⟨xy.1, xy.2, ?_⟩
    fin_cases i <;> simp [huv_eq]
  · rintro ⟨xy, hxy, h1 | h2 | h3 | h4 | h5 | h6⟩
    · simpa [h1] using (charVecMulFinSixEquivIntSol n (⟨xy, hxy⟩, 0)).2
    · simpa [h2] using (charVecMulFinSixEquivIntSol n (⟨xy, hxy⟩, 1)).2
    · simpa [h3] using (charVecMulFinSixEquivIntSol n (⟨xy, hxy⟩, 2)).2
    · simpa [h4] using (charVecMulFinSixEquivIntSol n (⟨xy, hxy⟩, 3)).2
    · simpa [h5] using (charVecMulFinSixEquivIntSol n (⟨xy, hxy⟩, 4)).2
    · simpa [h6] using (charVecMulFinSixEquivIntSol n (⟨xy, hxy⟩, 5)).2

/-! ### Counting identity and crank-fiber recovery -/

/-- Baruah–Nath counting formula: for every `n : ℕ`, the number of integral solutions to
$x^2 + 3y^2 = 12n + 4$ equals $6$ times the number of $3$-core partitions of $n$. -/
theorem intSolCount_twelve_mul_add_four (n : ℕ) :
    intSolCount (12 * n + 4) = 6 * threeCoreCount n := by
  rw [intSolCount_def, threeCoreCount_def, ← Nat.card_congr (threeCoreMulFinSixEquivIntSol n),
    Nat.card_prod, Nat.card_fin, mul_comm]

/-- Counterexample at `n = 1` showing that `thetaMap 1` lands in the `(2, 1)` fiber of `crankMap`
rather than the `(1, 1)` fiber: `(0, -1) ∈ charVecSet 1` maps to `(-2, -2)` with
`crankMap (-2, -2) = (2, 1) ≠ (1, 1)`, whereas `(-4, 0) ∈ intSolSet 16` has
`crankMap (-4, 0) = (1, 1)` and lies outside `Set.range (thetaMap 1)`. -/
theorem erratum_remark_reverse_one :
    ((0 : ℤ), (-1 : ℤ)) ∈ charVecSet 1 ∧
    thetaRaw (0, -1) = (-2, -2) ∧
    crankMap (thetaRaw (0, -1)) = (2, 1) ∧
    crankMap (thetaRaw (0, -1)) ≠ (1, 1) ∧
    ((-4 : ℤ), (0 : ℤ)) ∈ intSolSet (12 * 1 + 4) ∧
    crankMap (-4, 0) = (1, 1) ∧
    ((-4 : ℤ), (0 : ℤ)) ∉ Subtype.val '' Set.range (thetaMap 1) := by
  have hchar : ((0 : ℤ), (-1 : ℤ)) ∈ charVecSet 1 := by rw [mem_charVecSet_iff]; norm_num
  have htheta : thetaRaw (0, -1) = (-2, -2) := by rw [thetaRaw_def]; norm_num
  have hcm1 : crankMap (thetaRaw (0, -1)) = (2, 1) := by rw [htheta, crankMap_def]; decide
  have hcm_ne : crankMap (thetaRaw (0, -1)) ≠ (1, 1) := by rw [hcm1]; decide
  have hsol : ((-4 : ℤ), (0 : ℤ)) ∈ intSolSet (12 * 1 + 4) := by rw [mem_intSolSet_iff]; norm_num
  have hcm2 : crankMap (-4, 0) = (1, 1) := by rw [crankMap_def]; decide
  refine ⟨hchar, htheta, hcm1, hcm_ne, hsol, hcm2, ?_⟩
  rintro ⟨p, hp, hp_val⟩
  rw [range_thetaMap_eq_repSet 1, mem_repSet_iff] at hp
  have hv : (0 : ℤ) ≡ 1 [ZMOD 3] := by simpa [hp_val] using hp.2
  exact absurd hv (by decide)

/-- On `intSolSet (12 * n + 4)`, `crankMap p.1 = (2, 1)` iff `p ∈ repSet n`. -/
theorem crankMap_eq_two_one_iff_mem_repSet {n : ℕ} (p : intSolSet (12 * n + 4)) :
    crankMap p.1 = (2, 1) ↔ p ∈ repSet n := by
  have h1 : p.1.1 ≡ 1 [ZMOD 3] ↔ (p.1.1 : ZMod 3) = 1 := by
    simpa using (ZMod.intCast_eq_intCast_iff p.1.1 1 3).symm
  have h2 : p.1.2 ≡ 1 [ZMOD 3] ↔ (p.1.2 : ZMod 3) = 1 := by
    simpa using (ZMod.intCast_eq_intCast_iff p.1.2 1 3).symm
  rw [crankMap_def, mem_repSet_iff, h1, h2]
  exact (by decide : ∀ a b : ZMod 3, ((2 : ZMod 3) * a, (2 : ZMod 3) * (a + b)) = (2, 1) ↔
    a = 1 ∧ b = 1) (p.1.1 : ZMod 3) (p.1.2 : ZMod 3)

/-- Direct crank-fiber recovery: `threeCorePartitions n` is in bijection via `thetaMap n` with the
fiber of `crankRestricted n` over `(2, 1)`. -/
noncomputable def threeCoreEquivCrankFiberTwoOne (n : ℕ) :
    threeCorePartitions n ≃
      (crankRestricted n ⁻¹' {⟨(2, 1), mem_crankImage_iff.2 (by decide)⟩}) :=
  (threeCoreEquivCharVec n).trans <|
    (thetaEquivRepSet n).trans <|
      Equiv.subtypeEquivRight fun p ↦ by
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Subtype.ext_iff,
          coe_crankRestricted_apply, crankMap_eq_two_one_iff_mem_repSet]

@[simp, grind =] theorem coe_threeCoreEquivCrankFiberTwoOne_apply (n : ℕ)
    (π : threeCorePartitions n) :
    ((threeCoreEquivCrankFiberTwoOne n π).1 : intSolSet (12 * n + 4)) =
      thetaMap n (threeCoreEquivCharVec n π) := by
  simp [threeCoreEquivCrankFiberTwoOne]

private theorem crankStep_eq_two_one_iff (w : ZMod 3 × ZMod 3) :
    crankStep w = (2, 1) ↔ w = (1, 1) := by
  rcases w with ⟨a, b⟩
  rw [crankStep_def]
  change ((2 : ZMod 3) * a, (2 : ZMod 3) * (a + b)) = (2, 1) ↔ (a, b) = (1, 1)
  fin_cases a <;> fin_cases b <;> decide

private noncomputable def fiberTwoOneEquivOneOne (n : ℕ) :
    (crankRestricted n ⁻¹' {⟨(2, 1), mem_crankImage_iff.2 (by decide)⟩}) ≃
      (crankRestricted n ⁻¹' {⟨(1, 1), mem_crankImage_iff.2 (by decide)⟩}) where
  toFun x := ⟨rGen ^ 5 • x.1, by
    have hx : crankMap x.1.1 = (2, 1) := by
      simpa only [coe_crankRestricted_apply] using congrArg Subtype.val x.2
    have hr6 : (rGen : crankG) ^ 6 = 1 := by rw [← orderOf_rGen, pow_orderOf_eq_one]
    have hback : rGen • (rGen ^ 5 • x.1) = x.1 := by
      rw [← mul_smul, ← pow_succ', hr6, one_smul]
    have hstep : crankStep (crankMap (rGen ^ 5 • x.1).1) = (2, 1) := by
      rw [← crankMap_stepR_intSolSet (even_twelve_mul_add_four n), ← rGen_smul_intSolSet,
        hback, hx]
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Subtype.ext_iff,
      coe_crankRestricted_apply]
    exact (crankStep_eq_two_one_iff _).1 hstep⟩
  invFun y := ⟨rGen • y.1, by
    have hy : crankMap y.1.1 = (1, 1) := by
      simpa only [coe_crankRestricted_apply] using congrArg Subtype.val y.2
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Subtype.ext_iff,
      coe_crankRestricted_apply, rGen_smul_intSolSet,
      crankMap_stepR_intSolSet (even_twelve_mul_add_four n)]
    exact (crankStep_eq_two_one_iff _).2 hy⟩
  left_inv x := Subtype.ext <| by
    have hr6 : (rGen : crankG) ^ 6 = 1 := by rw [← orderOf_rGen, pow_orderOf_eq_one]
    dsimp only
    rw [← mul_smul, ← pow_succ', hr6, one_smul]
  right_inv y := Subtype.ext <| by
    have hr6 : (rGen : crankG) ^ 6 = 1 := by rw [← orderOf_rGen, pow_orderOf_eq_one]
    dsimp only
    rw [← mul_smul, ← pow_succ, hr6, one_smul]

/-- Shifted crank-fiber recovery: `threeCorePartitions n` is in bijection via
`rGen ^ 5 • thetaMap n (threeCoreEquivCharVec n π)` with the fiber of `crankRestricted n` over
`(1, 1)`. -/
noncomputable def threeCoreEquivCrankFiberOneOne (n : ℕ) :
    threeCorePartitions n ≃
      (crankRestricted n ⁻¹' {⟨(1, 1), mem_crankImage_iff.2 (by decide)⟩}) :=
  (threeCoreEquivCrankFiberTwoOne n).trans (fiberTwoOneEquivOneOne n)

/-- Explicit evaluation of `threeCoreEquivCrankFiberOneOne n π` via `rGen ^ 5`. -/
@[simp, grind =] theorem coe_threeCoreEquivCrankFiberOneOne_apply (n : ℕ)
    (π : threeCorePartitions n) :
    ((threeCoreEquivCrankFiberOneOne n π).1 : intSolSet (12 * n + 4)) =
      rGen ^ 5 • thetaMap n (threeCoreEquivCharVec n π) := by
  simp [threeCoreEquivCrankFiberOneOne, fiberTwoOneEquivOneOne]

end Papers.arxiv_2101_01512
