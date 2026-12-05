module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Heintze, "$ S $-unit values of $
   G_n + G_m $ in function fields", arXiv:2111.05085 (v1), https://arxiv.org/abs/2111.05085v1,
   DOI: https://doi.org/10.5486/PMD.2023.9439. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_05085.Heights

/-!
# Minimal Vanishing Subsum Partitions and Theorem 1 ($G_n \in \mathcal{O}_S^*$)

Formalizes the minimal vanishing subsum partition combinatorics and Theorem 1
(`\label{thm:onesummand}`) of Sebastian Heintze,
*"$S$-unit values of $G_n + G_m$ in function fields"*, `arXiv:2111.05085v1`
(*Publ. Math. Debrecen* 102 (2023), 429–437), entirely under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2111_05085.exists_partition_minimalVanishingSubsum`: every vanishing finite sum
  of elements of an additive abelian group admits a partition into pairwise disjoint minimal
  vanishing subsums.
- `Papers.arxiv_2111_05085.exists_same_or_cross_part_of_partition`: pigeonhole trichotomy for a
  subset `A` of cardinality at least `2` inside a vanishing sum with one auxiliary term (`-s`):
  either two distinct elements of `A` share a minimal vanishing subsum, or some element of `A`
  shares a minimal vanishing subsum with an element outside `A`.
- `Papers.arxiv_2111_05085.enlargePlacesForRecurrence`,
  `Papers.arxiv_2111_05085.sameExpBound`, and `Papers.arxiv_2111_05085.oneSummandBound`:
  explicit effective constants matching $C_1, C_2, C_3$ in Section 4 (`main.tex`, ll. 256–268).
- `Papers.arxiv_2111_05085.le_oneSummandBound_of_mem_sUnitSet` and
  `Papers.arxiv_2111_05085.exists_bound_of_mem_sUnitSet`: **Theorem 1**
  (`\label{thm:onesummand}`), showing that for a non-degenerate simple linear recurrence sequence
  $G_n$ of order $d \ge 2$ over $F / k$ ($k$ algebraically closed of characteristic zero) and a
  finite set of places $S$, $G_n \in \mathcal{O}_S^*$ implies $n \le C$ for an explicit effectively
  computable constant $C$.

## Source correspondence

- `main.tex`, Section 2, Theorem 1 (`\label{thm:onesummand}`,
  ll. 145–155): statement of finiteness / effective upper bound for $G_n \in \mathcal{O}_S^*$.
- `main.tex`, Section 4 (ll. 243–270): proof of Theorem 1 via
  enlarging $S$, extracting a minimal vanishing subsum containing $f_i \alpha_i^n$ and
  $f_j \alpha_j^n$ ($i \neq j$), applying Brownawell–Masser (Theorem 5), and applying Lemma 4.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2111_05085

open TauCeti

/-! ### 1. Minimal vanishing subsum partitions -/

section MinimalVanishingPartitions

/-- Every nonempty finite set `I` with vanishing sum `∑ x ∈ I, t x = 0` contains a minimal
vanishing subsum `M ⊆ I`. -/
theorem exists_minimalVanishingSubsum_subset {ι F : Type*} [AddCommMonoid F] {t : ι → F}
    {I : Finset ι} (hIne : I.Nonempty) (hsum : ∑ x ∈ I, t x = 0) :
    ∃ M : Finset ι, M ⊆ I ∧ IsMinimalVanishingSubsum t M := by
  classical
  induction hcard : I.card using Nat.strong_induction_on generalizing I with
  | _ n ih =>
    by_cases hmin : ∀ N : Finset ι, N ⊂ I → N.Nonempty → ∑ x ∈ N, t x ≠ 0
    · exact ⟨I, Finset.Subset.rfl, isMinimalVanishingSubsum_iff.mpr ⟨hIne, hsum, hmin⟩⟩
    · push Not at hmin
      obtain ⟨N, hNssub, hNne, hNsum⟩ := hmin
      have hNcard : N.card < n := hcard ▸ Finset.card_lt_card hNssub
      obtain ⟨M, hMN, hMmin⟩ := ih N.card hNcard hNne hNsum rfl
      exact ⟨M, hMN.trans hNssub.subset, hMmin⟩

/-- Every finite set `I` with vanishing sum `∑ x ∈ I, t x = 0` in an additive abelian group admits
a partition `P` into pairwise disjoint minimal vanishing subsums. -/
theorem exists_partition_minimalVanishingSubsum {ι F : Type*} [AddCommGroup F] {t : ι → F}
    (I : Finset ι) (hsum : ∑ x ∈ I, t x = 0) :
    ∃ P : Finset (Finset ι),
      (∀ M ∈ P, IsMinimalVanishingSubsum t M) ∧
      (∀ M₁ ∈ P, ∀ M₂ ∈ P, M₁ ≠ M₂ → Disjoint M₁ M₂) ∧
      (∀ M ∈ P, M ⊆ I) ∧
      (∀ x ∈ I, ∃ M ∈ P, x ∈ M) := by
  classical
  induction hcard : I.card using Nat.strong_induction_on generalizing I with
  | _ n ih =>
    rcases I.eq_empty_or_nonempty with rfl | hIne
    · exact ⟨∅, by simp, by simp, by simp, by simp⟩
    · obtain ⟨M, hMI, hMmin⟩ := exists_minimalVanishingSubsum_subset hIne hsum
      obtain ⟨hMne, hMsum, _⟩ := isMinimalVanishingSubsum_iff.mp hMmin
      have hsub_sum : ∑ x ∈ I \ M, t x = 0 := by
        have hsplit : ∑ x ∈ I \ M, t x + ∑ x ∈ M, t x = ∑ x ∈ I, t x :=
          Finset.sum_sdiff hMI
        rw [hMsum, hsum, add_zero] at hsplit
        exact hsplit
      have hlt : (I \ M).card < n := by
        have hssub : I \ M ⊂ I := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, fun heq ↦ ?_⟩
          obtain ⟨a, haM⟩ := hMne
          have haI : a ∈ I := hMI haM
          rw [← heq] at haI
          exact (Finset.mem_sdiff.mp haI).2 haM
        exact hcard ▸ Finset.card_lt_card hssub
      obtain ⟨P', hP'min, hP'disj, hP'sub, hP'cov⟩ :=
        ih (I \ M).card hlt (I \ M) hsub_sum rfl
      have hM_disj_P' : ∀ M' ∈ P', Disjoint M M' := fun M' hM' ↦
        Disjoint.mono_right (hP'sub M' hM') disjoint_sdiff_self_right
      refine ⟨insert M P', ?_, ?_, ?_, ?_⟩
      · intro M' hM'
        rcases Finset.mem_insert.mp hM' with rfl | hM'P'
        · exact hMmin
        · exact hP'min M' hM'P'
      · intro M₁ hM₁ M₂ hM₂ hne
        rcases Finset.mem_insert.mp hM₁ with rfl | hM₁P'
        · rcases Finset.mem_insert.mp hM₂ with rfl | hM₂P'
          · exact absurd rfl hne
          · exact hM_disj_P' M₂ hM₂P'
        · rcases Finset.mem_insert.mp hM₂ with rfl | hM₂P'
          · exact (hM_disj_P' M₁ hM₁P').symm
          · exact hP'disj M₁ hM₁P' M₂ hM₂P' hne
      · intro M' hM'
        rcases Finset.mem_insert.mp hM' with rfl | hM'P'
        · exact hMI
        · exact (hP'sub M' hM'P').trans Finset.sdiff_subset
      · intro x hxI
        by_cases hxM : x ∈ M
        · exact ⟨M, Finset.mem_insert_self M P', hxM⟩
        · obtain ⟨M', hM'P', hxM'⟩ := hP'cov x (Finset.mem_sdiff.mpr ⟨hxI, hxM⟩)
          exact ⟨M', Finset.mem_insert_of_mem hM'P', hxM'⟩

/-- **Pigeonhole trichotomy for a vanishing sum with one auxiliary term**: let `P` be a partition
of `α ⊕ Unit` into pairwise disjoint minimal vanishing subsums of nonzero terms `t : α ⊕ Unit → F`.
For any `A : Finset α` with `2 ≤ A.card`, either two distinct elements of `A` share a minimal
vanishing subsum `M ∈ P`, or some element of `A` shares a minimal vanishing subsum `M ∈ P` with an
element `b ∉ A`. -/
theorem exists_same_or_cross_part_of_partition {α F : Type*} [AddCommMonoid F]
    {t : α ⊕ Unit → F} (ht : ∀ x, t x ≠ 0) {P : Finset (Finset (α ⊕ Unit))}
    (hPmin : ∀ M ∈ P, IsMinimalVanishingSubsum t M)
    (hPdisj : ∀ M₁ ∈ P, ∀ M₂ ∈ P, M₁ ≠ M₂ → Disjoint M₁ M₂)
    (hPcov : ∀ x : α ⊕ Unit, ∃ M ∈ P, x ∈ M)
    {A : Finset α} (hA : 2 ≤ A.card) :
    (∃ M ∈ P, ∃ a₁ ∈ A, ∃ a₂ ∈ A, a₁ ≠ a₂ ∧ Sum.inl a₁ ∈ M ∧ Sum.inl a₂ ∈ M) ∨
      (∃ M ∈ P, ∃ a ∈ A, ∃ b : α, b ∉ A ∧ Sum.inl a ∈ M ∧ Sum.inl b ∈ M) := by
  obtain ⟨a₀, ha₀, a₁, ha₁, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < A.card)
  obtain ⟨M₀, hM₀P, ha₀M₀⟩ := hPcov (Sum.inl a₀)
  obtain ⟨M₁, hM₁P, ha₁M₁⟩ := hPcov (Sum.inl a₁)
  by_cases hMeq : M₀ = M₁
  · exact Or.inl ⟨M₀, hM₀P, a₀, ha₀, a₁, ha₁, hne, ha₀M₀, hMeq ▸ ha₁M₁⟩
  · have hdisj : Disjoint M₀ M₁ := hPdisj M₀ hM₀P M₁ hM₁P hMeq
    have hex_avoid : ∃ M ∈ P, ∃ a ∈ A, Sum.inl a ∈ M ∧ Sum.inr () ∉ M := by
      by_cases h0 : Sum.inr () ∈ M₀
      · refine ⟨M₁, hM₁P, a₁, ha₁, ha₁M₁, fun h1 ↦ ?_⟩
        exact Finset.disjoint_left.mp hdisj h0 h1
      · exact ⟨M₀, hM₀P, a₀, ha₀, ha₀M₀, h0⟩
    obtain ⟨M, hMP, a, haA, haM, hno_inr⟩ := hex_avoid
    have hcardM : 2 ≤ M.card :=
      two_le_card_of_isMinimalVanishingSubsum (hPmin M hMP) (fun x _ ↦ ht x)
    obtain ⟨y, hyM, hyne⟩ := Finset.exists_mem_ne (by omega : 1 < M.card) (Sum.inl a)
    cases y with
    | inr u =>
      cases u
      exact absurd hyM hno_inr
    | inl b =>
      by_cases hbA : b ∈ A
      · exact Or.inl ⟨M, hMP, a, haA, b, hbA, fun hab ↦ hyne (congrArg Sum.inl hab.symm), haM, hyM⟩
      · exact Or.inr ⟨M, hMP, a, haA, b, hbA, haM, hyM⟩

end MinimalVanishingPartitions

/-! ### 2. Enlarging $S$, height extrema, and the same-exponent bound -/

section SameExpBound

variable {k F : Type*} [Field k] [Field F] [Algebra k F] {d : ℕ}

/-- Enlarges a finite set of places `S` so that every Binet coefficient $f_i$ and characteristic
root $\alpha_i$ of `G` belongs to `Place.sUnits`. -/
def enlargePlacesForRecurrence (hF : IsFunctionField k F) (S : Finset (Place k F))
    (G : SimpleLinearRecurrence F d) : Finset (Place k F) :=
  let _ := Classical.decEq (Place k F)
  enlargePlacesByUnits hF S (Sum.elim G.coeffUnit G.rootUnit)

/-- Definitional formula for `enlargePlacesForRecurrence`. -/
theorem enlargePlacesForRecurrence_def [DecidableEq (Place k F)] (hF : IsFunctionField k F)
    (S : Finset (Place k F)) (G : SimpleLinearRecurrence F d) :
    enlargePlacesForRecurrence hF S G =
      enlargePlacesByUnits hF S (Sum.elim G.coeffUnit G.rootUnit) := by
  ext P
  simp only [enlargePlacesForRecurrence, enlargePlacesByUnits_def, Finset.mem_union,
    Finset.mem_biUnion, Finset.mem_univ, true_and]

/-- The original place set `S` is contained in `enlargePlacesForRecurrence hF S G`. -/
theorem subset_enlargePlacesForRecurrence (hF : IsFunctionField k F) (S : Finset (Place k F))
    (G : SimpleLinearRecurrence F d) :
    S ⊆ enlargePlacesForRecurrence hF S G := by
  classical
  rw [enlargePlacesForRecurrence_def]
  exact subset_enlargePlacesByUnits hF S _

/-- Every Binet coefficient unit `G.coeffUnit i` is an `S'`-unit after enlarging `S` for `G`. -/
theorem coeffUnit_mem_sUnits_enlargePlacesForRecurrence (hF : IsFunctionField k F)
    (S : Finset (Place k F)) (G : SimpleLinearRecurrence F d) (i : Fin d) :
    G.coeffUnit i ∈ Place.sUnits (enlargePlacesForRecurrence hF S G) := by
  classical
  rw [enlargePlacesForRecurrence_def]
  exact mem_sUnits_enlargePlacesByUnits hF S (Sum.elim G.coeffUnit G.rootUnit) (Sum.inl i)

/-- Every characteristic root unit `G.rootUnit i` is an `S'`-unit after enlarging `S` for `G`. -/
theorem rootUnit_mem_sUnits_enlargePlacesForRecurrence (hF : IsFunctionField k F)
    (S : Finset (Place k F)) (G : SimpleLinearRecurrence F d) (i : Fin d) :
    G.rootUnit i ∈ Place.sUnits (enlargePlacesForRecurrence hF S G) := by
  classical
  rw [enlargePlacesForRecurrence_def]
  exact mem_sUnits_enlargePlacesByUnits hF S (Sum.elim G.coeffUnit G.rootUnit) (Sum.inr i)

/-- Every Binet summand unit `G.termUnit n i` is an `S'`-unit after enlarging `S` for `G`. -/
theorem termUnit_mem_sUnits_enlargePlacesForRecurrence (hF : IsFunctionField k F)
    (S : Finset (Place k F)) (G : SimpleLinearRecurrence F d) (n : ℕ) (i : Fin d) :
    G.termUnit n i ∈ Place.sUnits (enlargePlacesForRecurrence hF S G) := by
  have heq : G.termUnit n i = G.coeffUnit i * G.rootUnit i ^ n := Units.ext (by simp)
  rw [heq]
  exact mul_mem (coeffUnit_mem_sUnits_enlargePlacesForRecurrence hF S G i)
    (pow_mem (rootUnit_mem_sUnits_enlargePlacesForRecurrence hF S G i) n)

/-- Maximum coefficient-ratio height $\max_{1 \le k, l \le d} \mathcal{H}(f_k / f_l)$. -/
def maxCoeffRatioHeight (hF : IsFunctionField k F) (G : SimpleLinearRecurrence F d) : ℕ :=
  Finset.univ.sup fun p : Fin d × Fin d ↦
    Divisor.globalHeight hF (G.coeffUnit p.1 / G.coeffUnit p.2)

/-- Definitional formula for `maxCoeffRatioHeight`. -/
theorem maxCoeffRatioHeight_def (hF : IsFunctionField k F) (G : SimpleLinearRecurrence F d) :
    maxCoeffRatioHeight hF G =
      Finset.univ.sup fun p : Fin d × Fin d ↦
        Divisor.globalHeight hF (G.coeffUnit p.1 / G.coeffUnit p.2) := by
  rw [maxCoeffRatioHeight]

/-- Every coefficient ratio height `globalHeight hF (G.coeffUnit i / G.coeffUnit j)` is bounded
above by `maxCoeffRatioHeight hF G`. -/
theorem globalHeight_coeffUnit_div_le_maxCoeffRatioHeight (hF : IsFunctionField k F)
    (G : SimpleLinearRecurrence F d) (i j : Fin d) :
    Divisor.globalHeight hF (G.coeffUnit i / G.coeffUnit j) ≤ maxCoeffRatioHeight hF G := by
  rw [maxCoeffRatioHeight_def]
  exact Finset.le_sup (f := fun p : Fin d × Fin d ↦
    Divisor.globalHeight hF (G.coeffUnit p.1 / G.coeffUnit p.2)) (Finset.mem_univ (i, j))

/-- The finite set of off-diagonal pairs `(i, j) : Fin d × Fin d` with `i ≠ j`. -/
def offDiagFin (d : ℕ) : Finset (Fin d × Fin d) :=
  (Finset.univ : Finset (Fin d × Fin d)).filter fun p ↦ p.1 ≠ p.2

/-- Definitional formula for `offDiagFin`. -/
theorem offDiagFin_def (d : ℕ) :
    offDiagFin d = (Finset.univ : Finset (Fin d × Fin d)).filter fun p ↦ p.1 ≠ p.2 := by
  rw [offDiagFin]

@[simp]
theorem mem_offDiagFin {d : ℕ} {p : Fin d × Fin d} :
    p ∈ offDiagFin d ↔ p.1 ≠ p.2 := by
  rw [offDiagFin_def, Finset.mem_filter]
  simp

/-- The off-diagonal index set `offDiagFin d` is nonempty whenever `2 ≤ d`. -/
theorem offDiagFin_nonempty {d : ℕ} (hd : 2 ≤ d) : (offDiagFin d).Nonempty := by
  refine ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), mem_offDiagFin.mpr ?_⟩
  intro h
  have hval := congrArg Fin.val h
  simp at hval

/-- Minimum off-diagonal characteristic-root ratio height
$\min_{k \neq l} \mathcal{H}(\alpha_k / \alpha_l)$ for $d \ge 2$. -/
def minRootRatioHeight (hF : IsFunctionField k F) (G : SimpleLinearRecurrence F d)
    (hd : 2 ≤ d) : ℕ :=
  (offDiagFin d).inf' (offDiagFin_nonempty hd) fun p ↦
    Divisor.globalHeight hF (G.rootUnit p.1 / G.rootUnit p.2)

/-- Definitional formula for `minRootRatioHeight`. -/
theorem minRootRatioHeight_def (hF : IsFunctionField k F) (G : SimpleLinearRecurrence F d)
    (hd : 2 ≤ d) :
    minRootRatioHeight hF G hd =
      (offDiagFin d).inf' (offDiagFin_nonempty hd) fun p ↦
        Divisor.globalHeight hF (G.rootUnit p.1 / G.rootUnit p.2) := by
  rw [minRootRatioHeight]

/-- For distinct indices `i ≠ j`, `minRootRatioHeight hF G hd` is at most
`globalHeight hF (G.rootUnit i / G.rootUnit j)`. -/
theorem minRootRatioHeight_le_globalHeight_rootUnit_div (hF : IsFunctionField k F)
    (G : SimpleLinearRecurrence F d) (hd : 2 ≤ d) {i j : Fin d} (hij : i ≠ j) :
    minRootRatioHeight hF G hd ≤ Divisor.globalHeight hF (G.rootUnit i / G.rootUnit j) := by
  rw [minRootRatioHeight_def]
  exact Finset.inf'_le (fun p : Fin d × Fin d ↦
    Divisor.globalHeight hF (G.rootUnit p.1 / G.rootUnit p.2))
    (mem_offDiagFin (p := (i, j)).mpr hij)

/-- For a non-degenerate recurrence `G` of order `d ≥ 2` over an algebraically closed constant
field `k`, the minimum off-diagonal root-ratio height is at least `1`. -/
theorem one_le_minRootRatioHeight [IsAlgClosed k] (hF : IsFunctionField k F)
    {G : SimpleLinearRecurrence F d} (hd : 2 ≤ d) (hnondeg : G.IsNondegenerate k) :
    1 ≤ minRootRatioHeight hF G hd := by
  rw [minRootRatioHeight_def, Finset.le_inf'_iff]
  intro p hp
  exact hnondeg.one_le_globalHeight_div hF
    (isIntegrallyClosedIn_of_isAlgClosed (k := k) (A := F)) (mem_offDiagFin.mp hp)

/-- Explicit upper bound $\lfloor (C_1(S, m) + \max_{k,l} \mathcal{H}(f_k/f_l)) /
\min_{k \neq l} \mathcal{H}(\alpha_k / \alpha_l) \rfloor$ on an exponent `n` whenever two
distinct summands $f_i \alpha_i^n, f_j \alpha_j^n$ ($i \neq j$) share a minimal vanishing subsum
of size at most `m + 1` over `S`. -/
def sameExpBound (hF : IsFunctionField k F) (S : Finset (Place k F))
    (G : SimpleLinearRecurrence F d) (hd : 2 ≤ d) (m : ℕ) : ℕ :=
  (brownawellMasserBound S m + maxCoeffRatioHeight hF G) / minRootRatioHeight hF G hd

/-- Definitional formula for `sameExpBound`. -/
theorem sameExpBound_def (hF : IsFunctionField k F) (S : Finset (Place k F))
    (G : SimpleLinearRecurrence F d) (hd : 2 ≤ d) (m : ℕ) :
    sameExpBound hF S G hd m =
      (brownawellMasserBound S m + maxCoeffRatioHeight hF G) / minRootRatioHeight hF G hd := by
  rw [sameExpBound]

/-- Core height-division step: if
`globalHeight hF (G.termUnit n i / G.termUnit n j) ≤ brownawellMasserBound S m` for `i ≠ j` and
`G` is non-degenerate of order `d ≥ 2`, then `n ≤ sameExpBound hF S G hd m`. -/
theorem le_sameExpBound_of_globalHeight_termUnit_div_le [IsAlgClosed k] (hF : IsFunctionField k F)
    (S : Finset (Place k F)) {G : SimpleLinearRecurrence F d} (hd : 2 ≤ d)
    (hnondeg : G.IsNondegenerate k) {m n : ℕ} {i j : Fin d} (hij : i ≠ j)
    (hH : Divisor.globalHeight hF (G.termUnit n i / G.termUnit n j) ≤
      brownawellMasserBound S m) :
    n ≤ sameExpBound hF S G hd m := by
  have hpow_eq : (G.rootUnit i / G.rootUnit j) ^ n =
      (G.termUnit n i / G.termUnit n j) * (G.coeffUnit j / G.coeffUnit i) := by
    apply Units.ext
    simp only [Units.val_pow_eq_pow_val, Units.val_mul, Units.val_div_eq_div_val,
      SimpleLinearRecurrence.coe_termUnit, SimpleLinearRecurrence.coe_coeffUnit,
      SimpleLinearRecurrence.coe_rootUnit, div_pow]
    have hfi : G.coeff i ≠ 0 := G.coeff_ne_zero i
    have hfj : G.coeff j ≠ 0 := G.coeff_ne_zero j
    have hai : G.root i ≠ 0 := G.root_ne_zero i
    have haj : G.root j ≠ 0 := G.root_ne_zero j
    field_simp [hfi, hfj, hai, haj]
  have hstep : n * Divisor.globalHeight hF (G.rootUnit i / G.rootUnit j) ≤
      brownawellMasserBound S m + maxCoeffRatioHeight hF G := by
    calc n * Divisor.globalHeight hF (G.rootUnit i / G.rootUnit j)
        = Divisor.globalHeight hF ((G.rootUnit i / G.rootUnit j) ^ n) :=
            (Divisor.globalHeight_pow hF _ n).symm
      _ = Divisor.globalHeight hF
            ((G.termUnit n i / G.termUnit n j) * (G.coeffUnit j / G.coeffUnit i)) := by
            rw [hpow_eq]
      _ ≤ Divisor.globalHeight hF (G.termUnit n i / G.termUnit n j) +
            Divisor.globalHeight hF (G.coeffUnit j / G.coeffUnit i) :=
            Divisor.globalHeight_mul_le hF _ _
      _ ≤ brownawellMasserBound S m + maxCoeffRatioHeight hF G :=
            Nat.add_le_add hH (globalHeight_coeffUnit_div_le_maxCoeffRatioHeight hF G j i)
  have hmin_pos : 0 < minRootRatioHeight hF G hd :=
    Nat.lt_of_lt_of_le Nat.zero_lt_one (one_le_minRootRatioHeight hF hd hnondeg)
  have hmin_le : minRootRatioHeight hF G hd ≤
      Divisor.globalHeight hF (G.rootUnit i / G.rootUnit j) :=
    minRootRatioHeight_le_globalHeight_rootUnit_div hF G hd hij
  rw [sameExpBound_def]
  exact (Nat.le_div_iff_mul_le hmin_pos).mpr
    ((Nat.mul_le_mul_left n hmin_le).trans hstep)

end SameExpBound

/-! ### 3. One-summand finiteness theorem -/

section TheoremOne

variable {k F : Type*} [Field k] [Field F] [Algebra k F] {d : ℕ}

/-- Explicit effectively computable upper bound $C_3$ on indices `n` with $G_n \in \mathcal{O}_S^*$
for a non-degenerate simple linear recurrence sequence `G` of order `d ≥ 2`. -/
def oneSummandBound (hF : IsFunctionField k F) (S : Finset (Place k F))
    (G : SimpleLinearRecurrence F d) (hd : 2 ≤ d) : ℕ :=
  sameExpBound hF (enlargePlacesForRecurrence hF S G) G hd d

/-- Definitional formula for `oneSummandBound`. -/
theorem oneSummandBound_def (hF : IsFunctionField k F) (S : Finset (Place k F))
    (G : SimpleLinearRecurrence F d) (hd : 2 ≤ d) :
    oneSummandBound hF S G hd =
      sameExpBound hF (enlargePlacesForRecurrence hF S G) G hd d := by
  rw [oneSummandBound]

/-- Explicit one-summand $S$-unit bound: if `G` is a non-degenerate simple linear recurrence
sequence of order `d ≥ 2` over a function field `F / k` (`k` algebraically closed of characteristic
zero), `S` is a finite set of places, and `G n ∈ sUnitSet S`, then
`n ≤ oneSummandBound hF S G hd`. -/
theorem le_oneSummandBound_of_mem_sUnitSet [CharZero k] [IsAlgClosed k]
    (hF : IsFunctionField k F) (S : Finset (Place k F)) {G : SimpleLinearRecurrence F d}
    (hd : 2 ≤ d) (hnondeg : G.IsNondegenerate k) {n : ℕ} (hGn : G n ∈ sUnitSet S) :
    n ≤ oneSummandBound hF S G hd := by
  let S₀ : Finset (Place k F) := enlargePlacesForRecurrence hF S G
  have hSsub : S ⊆ S₀ := subset_enlargePlacesForRecurrence hF S G
  let s : Fˣ := Units.mk0 (G n) (ne_zero_of_mem_sUnitSet hGn)
  have hsS₀ : s ∈ Place.sUnits S₀ :=
    (Place.sUnits_mono hSsub) (unitsMk0_mem_sUnits_of_mem_sUnitSet hGn)
  let T : Fin d ⊕ Unit → Fˣ := Sum.elim (G.termUnit n) (fun _ ↦ -s)
  have hTS₀ : ∀ x : Fin d ⊕ Unit, T x ∈ Place.sUnits S₀ := fun x ↦ by
    cases x with
    | inl i => exact termUnit_mem_sUnits_enlargePlacesForRecurrence hF S G n i
    | inr u =>
      cases u
      exact Place.neg_units_mem_sUnits.mpr hsS₀
  have hsum : ∑ x : Fin d ⊕ Unit, (T x : F) = 0 := by
    rw [Fintype.sum_sum_type]
    simp [T, s]
  obtain ⟨P, hPmin, hPdisj, _, hPcov⟩ :=
    exists_partition_minimalVanishingSubsum (t := fun x ↦ (T x : F)) Finset.univ hsum
  have hAcard : 2 ≤ (Finset.univ : Finset (Fin d)).card := by
    simpa [Finset.card_univ, Fintype.card_fin] using hd
  have htrich := exists_same_or_cross_part_of_partition
    (t := fun x ↦ (T x : F)) (fun x ↦ (T x).ne_zero) hPmin hPdisj
    (fun x ↦ hPcov x (Finset.mem_univ x)) hAcard
  rcases htrich with ⟨M, hMP, i, _, j, _, hij, hiM, hjM⟩ | ⟨_, _, _, _, b, hb, _, _⟩
  · have hMcard : M.card - 1 ≤ d := by
      have hle : M.card ≤ Fintype.card (Fin d ⊕ Unit) := Finset.card_le_univ M
      simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unique] at hle
      omega
    have hbm := globalHeight_div_le_of_minimalVanishingSubsum hF S₀
      (fun x _ ↦ hTS₀ x) (hPmin M hMP) hiM hjM
    have hH : Divisor.globalHeight hF (G.termUnit n i / G.termUnit n j) ≤
        brownawellMasserBound S₀ d :=
      hbm.trans (brownawellMasserBound_mono S₀ hMcard)
    rw [oneSummandBound_def]
    exact le_sameExpBound_of_globalHeight_termUnit_div_le hF S₀ hd hnondeg hij hH
  · exact absurd (Finset.mem_univ b) hb

/-- One-summand $S$-unit finiteness bound: for a non-degenerate simple linear recurrence sequence
`G` of order `d ≥ 2` over a function field `F / k` (`k` algebraically closed of characteristic
zero) and a finite set of places `S`, there exists an effectively computable constant `C` such that
`G n ∈ sUnitSet S` implies `n ≤ C`. -/
theorem exists_bound_of_mem_sUnitSet [CharZero k] [IsAlgClosed k]
    (hF : IsFunctionField k F) (S : Finset (Place k F)) {G : SimpleLinearRecurrence F d}
    (hd : 2 ≤ d) (hnondeg : G.IsNondegenerate k) :
    ∃ C : ℕ, ∀ n : ℕ, G n ∈ sUnitSet S → n ≤ C :=
  ⟨oneSummandBound hF S G hd, fun _ hGn ↦ le_oneSummandBound_of_mem_sUnitSet hF S hd hnondeg hGn⟩

end TheoremOne

end Papers.arxiv_2111_05085
