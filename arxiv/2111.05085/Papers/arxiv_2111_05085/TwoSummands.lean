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

public import Papers.arxiv_2111_05085.OneSummand

/-!
# Theorem 2: Effective $S$-Unit Bound for $G_n + G_m$

Formalizes Theorem 2 (`\label{thm:twosummands}`) of Sebastian Heintze,
*"$S$-unit values of $G_n + G_m$ in function fields"*, `arXiv:2111.05085v1`
(*Publ. Math. Debrecen* 102 (2023), 429–437), entirely under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2111_05085.maxCoeffHeight`, `Papers.arxiv_2111_05085.maxRootHeight`,
  and `Papers.arxiv_2111_05085.minRootHeight`: explicit height extrema of Binet coefficients and
  characteristic roots.
- `Papers.arxiv_2111_05085.twoSummandsExpDiffBound`,
  `Papers.arxiv_2111_05085.twoSummandsCrossExpBound`,
  `Papers.arxiv_2111_05085.enlargePlacesForShiftSum`,
  `Papers.arxiv_2111_05085.twoSummandsShiftSumBound`,
  `Papers.arxiv_2111_05085.twoSummandsIndepBound`, and
  `Papers.arxiv_2111_05085.twoSummandsBound`: explicit effective constants matching
  $C_4, \dots, C_{13}$ and the enlarged place set $S'$ in Section 4 (`main.tex`, ll. 286–341).
- `Papers.arxiv_2111_05085.le_twoSummandsBound_of_add_mem_sUnitSet` and
  `Papers.arxiv_2111_05085.exists_bound_add_mem_sUnitSet`: **Theorem 2**
  (`\label{thm:twosummands}`), showing that for a non-degenerate simple linear recurrence sequence
  $G_n$ of order $d \ge 2$ over $F / k$ ($k$ algebraically closed of characteristic zero) whose
  characteristic roots are non-constant and pairwise multiplicatively independent modulo $k$, and
  for a finite set of places $S$, $G_n + G_m \in \mathcal{O}_S^*$ with $m < n$ implies
  $\max(n, m) \le C$ for an explicit effectively computable constant $C$.
- `Papers.arxiv_2111_05085.twoSummands_nonvacuity_witness`: explicit joint witness on
  `RatFunc ℂ` ($G_n = X^n + (X - 1)^n$, $G_1 + G_0 = 2X + 1 \in \mathcal{O}_S^*$).

## Source correspondence

- `main.tex`, Section 2, Theorem 2 (`\label{thm:twosummands}`,
  ll. 159–169): statement of effective upper bound on $\max(n, m)$ when
  $G_n + G_m \in \mathcal{O}_S^*$.
- `main.tex`, Section 4 (ll. 274–343): proof via the
  $(2d + 1)$-term $S_0$-unit equation, case split on minimal vanishing subsums, reduction of
  $n = m + b$ to the shifted one-summand sequence, and multiplicative-independence bound for
  $i \neq j$.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2111_05085

open TauCeti

/-! ### 1. Height extrema for Binet coefficients and characteristic roots -/

section HeightExtrema

variable {k F : Type*} [Field k] [Field F] [Algebra k F] {d : ℕ}

/-- Maximum height $\max_{1 \le r \le d} \mathcal{H}(f_r)$ of the Binet coefficients of `G`. -/
def maxCoeffHeight (hF : IsFunctionField k F) (G : SimpleLinearRecurrence F d) : ℕ :=
  Finset.univ.sup fun r : Fin d ↦ Divisor.globalHeight hF (G.coeffUnit r)

/-- Definitional formula for `maxCoeffHeight`. -/
theorem maxCoeffHeight_def (hF : IsFunctionField k F) (G : SimpleLinearRecurrence F d) :
    maxCoeffHeight hF G =
      Finset.univ.sup fun r : Fin d ↦ Divisor.globalHeight hF (G.coeffUnit r) := by
  rw [maxCoeffHeight]

/-- Every Binet coefficient height is bounded above by `maxCoeffHeight hF G`. -/
theorem globalHeight_coeffUnit_le_maxCoeffHeight (hF : IsFunctionField k F)
    (G : SimpleLinearRecurrence F d) (r : Fin d) :
    Divisor.globalHeight hF (G.coeffUnit r) ≤ maxCoeffHeight hF G := by
  rw [maxCoeffHeight_def]
  exact Finset.le_sup (f := fun j : Fin d ↦ Divisor.globalHeight hF (G.coeffUnit j))
    (Finset.mem_univ r)

/-- Maximum height $\max_{1 \le r \le d} \mathcal{H}(\alpha_r)$ of the characteristic roots of
`G`. -/
def maxRootHeight (hF : IsFunctionField k F) (G : SimpleLinearRecurrence F d) : ℕ :=
  Finset.univ.sup fun r : Fin d ↦ Divisor.globalHeight hF (G.rootUnit r)

/-- Definitional formula for `maxRootHeight`. -/
theorem maxRootHeight_def (hF : IsFunctionField k F) (G : SimpleLinearRecurrence F d) :
    maxRootHeight hF G =
      Finset.univ.sup fun r : Fin d ↦ Divisor.globalHeight hF (G.rootUnit r) := by
  rw [maxRootHeight]

/-- Every characteristic root height is bounded above by `maxRootHeight hF G`. -/
theorem globalHeight_rootUnit_le_maxRootHeight (hF : IsFunctionField k F)
    (G : SimpleLinearRecurrence F d) (r : Fin d) :
    Divisor.globalHeight hF (G.rootUnit r) ≤ maxRootHeight hF G := by
  rw [maxRootHeight_def]
  exact Finset.le_sup (f := fun j : Fin d ↦ Divisor.globalHeight hF (G.rootUnit j))
    (Finset.mem_univ r)

/-- Minimum height $\min_{1 \le r \le d} \mathcal{H}(\alpha_r)$ of the characteristic roots of `G`
for order `d ≥ 2`. -/
def minRootHeight (hF : IsFunctionField k F) (G : SimpleLinearRecurrence F d)
    (hd : 2 ≤ d) : ℕ :=
  Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩) fun r : Fin d ↦
    Divisor.globalHeight hF (G.rootUnit r)

/-- Definitional formula for `minRootHeight`. -/
theorem minRootHeight_def (hF : IsFunctionField k F) (G : SimpleLinearRecurrence F d)
    (hd : 2 ≤ d) :
    minRootHeight hF G hd =
      Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩) fun r : Fin d ↦
        Divisor.globalHeight hF (G.rootUnit r) := by
  rw [minRootHeight]

/-- For every `r : Fin d`, `minRootHeight hF G hd ≤ globalHeight hF (G.rootUnit r)`. -/
theorem minRootHeight_le_globalHeight_rootUnit (hF : IsFunctionField k F)
    (G : SimpleLinearRecurrence F d) (hd : 2 ≤ d) (r : Fin d) :
    minRootHeight hF G hd ≤ Divisor.globalHeight hF (G.rootUnit r) := by
  rw [minRootHeight_def]
  exact Finset.inf'_le
    (fun j : Fin d ↦ Divisor.globalHeight hF (G.rootUnit j)) (Finset.mem_univ r)

/-- When no characteristic root of `G` lies in an algebraically closed constant field `k` and
`2 ≤ d`, the minimum root height is at least `1`. -/
theorem one_le_minRootHeight [IsAlgClosed k] (hF : IsFunctionField k F)
    {G : SimpleLinearRecurrence F d} (hd : 2 ≤ d)
    (hroots : ∀ i : Fin d, G.root i ∉ Set.range (algebraMap k F)) :
    1 ≤ minRootHeight hF G hd := by
  rw [minRootHeight_def, Finset.le_inf'_iff]
  intro i _
  have hne : Divisor.globalHeight hF (G.rootUnit i) ≠ 0 := by
    rw [ne_eq, Divisor.globalHeight_eq_zero_iff_mem_range_algebraMap hF
      (isIntegrallyClosedIn_of_isAlgClosed (k := k) (A := F))]
    simpa using hroots i
  omega

end HeightExtrema

/-! ### 2. Effective bounds for the two-summand equation -/

section TwoSummandsBounds

variable {k F : Type*} [Field k] [Field F] [Algebra k F] {d : ℕ}

/-- Explicit upper bound $\lfloor C_6 / \min_{1 \le r \le d} \mathcal{H}(\alpha_r) \rfloor$ on
the exponent difference `n - m` when `f_i \alpha_i^n` and `f_i \alpha_i^m` share a minimal
vanishing subsum. -/
def twoSummandsExpDiffBound (hF : IsFunctionField k F) (S : Finset (Place k F))
    (G : SimpleLinearRecurrence F d) (hd : 2 ≤ d) : ℕ :=
  brownawellMasserBound (enlargePlacesForRecurrence hF S G) (2 * d) / minRootHeight hF G hd

/-- Definitional formula for `twoSummandsExpDiffBound`. -/
theorem twoSummandsExpDiffBound_def (hF : IsFunctionField k F) (S : Finset (Place k F))
    (G : SimpleLinearRecurrence F d) (hd : 2 ≤ d) :
    twoSummandsExpDiffBound hF S G hd =
      brownawellMasserBound (enlargePlacesForRecurrence hF S G) (2 * d) /
        minRootHeight hF G hd := by
  rw [twoSummandsExpDiffBound]

/-- Explicit upper bound on the larger exponent `n` when `m` is bounded by the same-exponent
bound `C_4` and some `f_k \alpha_k^n` shares a minimal vanishing subsum with `f_l \alpha_l^m`. -/
def twoSummandsCrossExpBound (hF : IsFunctionField k F) (S : Finset (Place k F))
    (G : SimpleLinearRecurrence F d) (hd : 2 ≤ d) : ℕ :=
  let S₀ := enlargePlacesForRecurrence hF S G
  let C₄ := sameExpBound hF S₀ G hd (2 * d)
  let C₆ := brownawellMasserBound S₀ (2 * d)
  let C₇ := C₆ + 2 * maxCoeffHeight hF G + C₄ * maxRootHeight hF G
  C₇ / minRootHeight hF G hd

/-- Definitional formula for `twoSummandsCrossExpBound`. -/
theorem twoSummandsCrossExpBound_def (hF : IsFunctionField k F) (S : Finset (Place k F))
    (G : SimpleLinearRecurrence F d) (hd : 2 ≤ d) :
    twoSummandsCrossExpBound hF S G hd =
      (brownawellMasserBound (enlargePlacesForRecurrence hF S G) (2 * d) +
          2 * maxCoeffHeight hF G +
          sameExpBound hF (enlargePlacesForRecurrence hF S G) G hd (2 * d) *
            maxRootHeight hF G) /
        minRootHeight hF G hd := by
  rw [twoSummandsCrossExpBound]

/-- Enlarges `enlargePlacesForRecurrence hF S G` by the principal divisor supports of all shifted
factors `1 + G.root r ^ b` for `1 ≤ b ≤ twoSummandsExpDiffBound hF S G hd` and `r : Fin d`. -/
def enlargePlacesForShiftSum [IsAlgClosed k] (hF : IsFunctionField k F)
    (S : Finset (Place k F)) (G : SimpleLinearRecurrence F d) (hd : 2 ≤ d)
    (hroots : ∀ i : Fin d, G.root i ∉ Set.range (algebraMap k F)) : Finset (Place k F) :=
  let _ := Classical.decEq (Place k F)
  let C₉ := twoSummandsExpDiffBound hF S G hd
  let hex := isIntegrallyClosedIn_of_isAlgClosed (k := k) (A := F)
  enlargePlacesByUnits hF (enlargePlacesForRecurrence hF S G) fun p : Fin C₉ × Fin d ↦
    Units.mk0 (1 + G.root p.2 ^ (p.1.1 + 1))
      (SimpleLinearRecurrence.one_add_root_pow_ne_zero hF hex hroots (Nat.succ_pos p.1.1) p.2)

/-- Definitional formula for `enlargePlacesForShiftSum`. -/
theorem enlargePlacesForShiftSum_def [DecidableEq (Place k F)] [IsAlgClosed k]
    (hF : IsFunctionField k F) (S : Finset (Place k F)) (G : SimpleLinearRecurrence F d)
    (hd : 2 ≤ d) (hroots : ∀ i : Fin d, G.root i ∉ Set.range (algebraMap k F)) :
    enlargePlacesForShiftSum hF S G hd hroots =
      enlargePlacesByUnits hF (enlargePlacesForRecurrence hF S G)
        (fun p : Fin (twoSummandsExpDiffBound hF S G hd) × Fin d ↦
          Units.mk0 (1 + G.root p.2 ^ (p.1.1 + 1))
            (SimpleLinearRecurrence.one_add_root_pow_ne_zero hF
              (isIntegrallyClosedIn_of_isAlgClosed (k := k) (A := F))
              hroots (Nat.succ_pos p.1.1) p.2)) := by
  ext P
  simp only [enlargePlacesForShiftSum, enlargePlacesByUnits_def, Finset.mem_union,
    Finset.mem_biUnion, Finset.mem_univ, true_and]

/-- The original place set `S` is contained in `enlargePlacesForShiftSum hF S G hd hroots`. -/
theorem subset_enlargePlacesForShiftSum [IsAlgClosed k] (hF : IsFunctionField k F)
    (S : Finset (Place k F)) (G : SimpleLinearRecurrence F d) (hd : 2 ≤ d)
    (hroots : ∀ i : Fin d, G.root i ∉ Set.range (algebraMap k F)) :
    S ⊆ enlargePlacesForShiftSum hF S G hd hroots := by
  classical
  rw [enlargePlacesForShiftSum_def]
  exact (subset_enlargePlacesForRecurrence hF S G).trans (subset_enlargePlacesByUnits _ _ _)

/-- Uniform one-summand bound over the shifted sequences `G.shiftSum` for all positive exponent
differences `1 ≤ b ≤ twoSummandsExpDiffBound hF S G hd`. -/
def twoSummandsShiftSumBound [IsAlgClosed k] (hF : IsFunctionField k F)
    (S : Finset (Place k F)) (G : SimpleLinearRecurrence F d) (hd : 2 ≤ d)
    (hroots : ∀ i : Fin d, G.root i ∉ Set.range (algebraMap k F)) : ℕ :=
  let S' := enlargePlacesForShiftSum hF S G hd hroots
  let hex := isIntegrallyClosedIn_of_isAlgClosed (k := k) (A := F)
  Finset.univ.sup fun b : Fin (twoSummandsExpDiffBound hF S G hd) ↦
    oneSummandBound hF S' (G.shiftSum hF hex hroots (Nat.succ_pos b.1)) hd

/-- Definitional formula for `twoSummandsShiftSumBound`. -/
theorem twoSummandsShiftSumBound_def [IsAlgClosed k] (hF : IsFunctionField k F)
    (S : Finset (Place k F)) (G : SimpleLinearRecurrence F d) (hd : 2 ≤ d)
    (hroots : ∀ i : Fin d, G.root i ∉ Set.range (algebraMap k F)) :
    twoSummandsShiftSumBound hF S G hd hroots =
      Finset.univ.sup fun b : Fin (twoSummandsExpDiffBound hF S G hd) ↦
        oneSummandBound hF (enlargePlacesForShiftSum hF S G hd hroots)
          (G.shiftSum hF (isIntegrallyClosedIn_of_isAlgClosed (k := k) (A := F)) hroots
            (Nat.succ_pos b.1))
          hd := by
  rw [twoSummandsShiftSumBound]

/-- Uniform bound over distinct root pairs `(i, j) ∈ offDiagFin d` from the multiplicative
independence height bound. -/
def twoSummandsIndepBound (hF : IsFunctionField k F) (S : Finset (Place k F))
    (G : SimpleLinearRecurrence F d) : ℕ :=
  let C₁₂ := brownawellMasserBound (enlargePlacesForRecurrence hF S G) (2 * d) +
    maxCoeffRatioHeight hF G
  (offDiagFin d).sup fun p : Fin d × Fin d ↦
    quotOfIndepBound hF (G.rootUnit p.1) (G.rootUnit p.2) C₁₂

/-- Definitional formula for `twoSummandsIndepBound`. -/
theorem twoSummandsIndepBound_def (hF : IsFunctionField k F) (S : Finset (Place k F))
    (G : SimpleLinearRecurrence F d) :
    twoSummandsIndepBound hF S G =
      (offDiagFin d).sup fun p : Fin d × Fin d ↦
        quotOfIndepBound hF (G.rootUnit p.1) (G.rootUnit p.2)
          (brownawellMasserBound (enlargePlacesForRecurrence hF S G) (2 * d) +
            maxCoeffRatioHeight hF G) := by
  rw [twoSummandsIndepBound]

/-- Explicit effectively computable upper bound on `max n m` whenever `G n + G m ∈ sUnitSet S`
with `m < n`. -/
def twoSummandsBound [IsAlgClosed k] (hF : IsFunctionField k F) (S : Finset (Place k F))
    (G : SimpleLinearRecurrence F d) (hd : 2 ≤ d)
    (hroots : ∀ i : Fin d, G.root i ∉ Set.range (algebraMap k F)) : ℕ :=
  let C₄ := sameExpBound hF (enlargePlacesForRecurrence hF S G) G hd (2 * d)
  let C₈ := twoSummandsCrossExpBound hF S G hd
  let C₉ := twoSummandsExpDiffBound hF S G hd
  let C₁₀ := twoSummandsShiftSumBound hF S G hd hroots
  let C₁₁ := C₁₀ + C₉
  let C₁₃ := twoSummandsIndepBound hF S G
  max (max C₄ C₈) (max C₁₁ C₁₃)

/-- Definitional formula for `twoSummandsBound`. -/
theorem twoSummandsBound_def [IsAlgClosed k] (hF : IsFunctionField k F)
    (S : Finset (Place k F)) (G : SimpleLinearRecurrence F d) (hd : 2 ≤ d)
    (hroots : ∀ i : Fin d, G.root i ∉ Set.range (algebraMap k F)) :
    twoSummandsBound hF S G hd hroots =
      max
        (max (sameExpBound hF (enlargePlacesForRecurrence hF S G) G hd (2 * d))
          (twoSummandsCrossExpBound hF S G hd))
        (max (twoSummandsShiftSumBound hF S G hd hroots + twoSummandsExpDiffBound hF S G hd)
          (twoSummandsIndepBound hF S G)) := by
  rw [twoSummandsBound]

end TwoSummandsBounds

/-! ### 3. Two-summand $S$-unit finiteness theorem -/

section TheoremTwo

variable {k F : Type*} [Field k] [Field F] [Algebra k F] {d : ℕ}

private lemma twoSummands_card_sub_one_le {M : Finset ((Bool × Fin d) ⊕ Unit)} :
    M.card - 1 ≤ 2 * d := by
  have hle : M.card ≤ Fintype.card ((Bool × Fin d) ⊕ Unit) := Finset.card_le_univ M
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin,
    Fintype.card_unique] at hle
  omega

private lemma sameExp_bound_of_mem_same_part [CharZero k] [IsAlgClosed k]
    (hF : IsFunctionField k F) (S : Finset (Place k F)) {G : SimpleLinearRecurrence F d}
    (hd : 2 ≤ d) (hnondeg : G.IsNondegenerate k) {n m : ℕ} {s : Fˣ}
    (hs : s ∈ Place.sUnits (enlargePlacesForRecurrence hF S G))
    {M : Finset ((Bool × Fin d) ⊕ Unit)}
    (hMmin : IsMinimalVanishingSubsum
      (fun x : (Bool × Fin d) ⊕ Unit ↦
        ((Sum.elim (fun p : Bool × Fin d ↦ if p.1 then G.termUnit n p.2 else G.termUnit m p.2)
          (fun _ ↦ -s) x : Fˣ) : F))
      M)
    {b : Bool} {i j : Fin d} (hij : i ≠ j) (hi : Sum.inl (b, i) ∈ M)
    (hj : Sum.inl (b, j) ∈ M) :
    (if b then n else m) ≤ sameExpBound hF (enlargePlacesForRecurrence hF S G) G hd (2 * d) := by
  let S₀ := enlargePlacesForRecurrence hF S G
  let T : (Bool × Fin d) ⊕ Unit → Fˣ :=
    Sum.elim (fun p : Bool × Fin d ↦ if p.1 then G.termUnit n p.2 else G.termUnit m p.2)
      (fun _ ↦ -s)
  have hTS₀ : ∀ x ∈ M, T x ∈ Place.sUnits S₀ := fun x _ ↦ by
    cases x with
    | inl p =>
      cases hp : p.1
      · simpa [T, hp] using termUnit_mem_sUnits_enlargePlacesForRecurrence hF S G m p.2
      · simpa [T, hp] using termUnit_mem_sUnits_enlargePlacesForRecurrence hF S G n p.2
    | inr u =>
      cases u
      exact Place.neg_units_mem_sUnits.mpr hs
  have hbm := globalHeight_div_le_of_minimalVanishingSubsum hF S₀ hTS₀ hMmin hi hj
  have hH : Divisor.globalHeight hF (G.termUnit (if b then n else m) i /
        G.termUnit (if b then n else m) j) ≤
      brownawellMasserBound S₀ (2 * d) := by
    have hTij : T (Sum.inl (b, i)) / T (Sum.inl (b, j)) =
        G.termUnit (if b then n else m) i / G.termUnit (if b then n else m) j := by
      cases b <;> rfl
    rw [← hTij]
    exact hbm.trans (brownawellMasserBound_mono S₀ twoSummands_card_sub_one_le)
  exact le_sameExpBound_of_globalHeight_termUnit_div_le hF S₀ hd hnondeg hij hH

private lemma crossExp_bound_of_mem_same_part [CharZero k] [IsAlgClosed k]
    (hF : IsFunctionField k F) (S : Finset (Place k F)) {G : SimpleLinearRecurrence F d}
    (hd : 2 ≤ d) (hroots : ∀ i : Fin d, G.root i ∉ Set.range (algebraMap k F))
    {n m : ℕ} (hm : m ≤ sameExpBound hF (enlargePlacesForRecurrence hF S G) G hd (2 * d))
    {s : Fˣ} (hs : s ∈ Place.sUnits (enlargePlacesForRecurrence hF S G))
    {M : Finset ((Bool × Fin d) ⊕ Unit)}
    (hMmin : IsMinimalVanishingSubsum
      (fun x : (Bool × Fin d) ⊕ Unit ↦
        ((Sum.elim (fun p : Bool × Fin d ↦ if p.1 then G.termUnit n p.2 else G.termUnit m p.2)
          (fun _ ↦ -s) x : Fˣ) : F))
      M)
    {k₀ l₀ : Fin d} (hk : Sum.inl (true, k₀) ∈ M) (hl : Sum.inl (false, l₀) ∈ M) :
    n ≤ twoSummandsCrossExpBound hF S G hd := by
  let S₀ := enlargePlacesForRecurrence hF S G
  let T : (Bool × Fin d) ⊕ Unit → Fˣ :=
    Sum.elim (fun p : Bool × Fin d ↦ if p.1 then G.termUnit n p.2 else G.termUnit m p.2)
      (fun _ ↦ -s)
  have hTS₀ : ∀ x ∈ M, T x ∈ Place.sUnits S₀ := fun x _ ↦ by
    cases x with
    | inl p =>
      cases hp : p.1
      · simpa [T, hp] using termUnit_mem_sUnits_enlargePlacesForRecurrence hF S G m p.2
      · simpa [T, hp] using termUnit_mem_sUnits_enlargePlacesForRecurrence hF S G n p.2
    | inr u =>
      cases u
      exact Place.neg_units_mem_sUnits.mpr hs
  have hbm := globalHeight_div_le_of_minimalVanishingSubsum hF S₀ hTS₀ hMmin hk hl
  have hH : Divisor.globalHeight hF (G.termUnit n k₀ / G.termUnit m l₀) ≤
      brownawellMasserBound S₀ (2 * d) := by
    change Divisor.globalHeight hF (T (Sum.inl (true, k₀)) / T (Sum.inl (false, l₀))) ≤ _
    exact hbm.trans (brownawellMasserBound_mono S₀ twoSummands_card_sub_one_le)
  have hpow_eq : G.rootUnit k₀ ^ n =
      (G.termUnit n k₀ / G.termUnit m l₀) * (G.coeffUnit k₀)⁻¹ *
        G.coeffUnit l₀ * G.rootUnit l₀ ^ m := by
    apply Units.ext
    simp only [Units.val_pow_eq_pow_val, Units.val_mul, Units.val_div_eq_div_val,
      Units.val_inv_eq_inv_val, SimpleLinearRecurrence.coe_termUnit,
      SimpleLinearRecurrence.coe_coeffUnit, SimpleLinearRecurrence.coe_rootUnit]
    have hfk := G.coeff_ne_zero k₀
    have hfl := G.coeff_ne_zero l₀
    have hal := G.root_ne_zero l₀
    field_simp [hfk, hfl, hal]
  have hmul1 : Divisor.globalHeight hF
        (((G.termUnit n k₀ / G.termUnit m l₀) * (G.coeffUnit k₀)⁻¹ * G.coeffUnit l₀) *
          G.rootUnit l₀ ^ m) ≤
      Divisor.globalHeight hF
          ((G.termUnit n k₀ / G.termUnit m l₀) * (G.coeffUnit k₀)⁻¹ * G.coeffUnit l₀) +
        Divisor.globalHeight hF (G.rootUnit l₀ ^ m) :=
    Divisor.globalHeight_mul_le hF _ _
  have hmul2 : Divisor.globalHeight hF
        ((G.termUnit n k₀ / G.termUnit m l₀) * (G.coeffUnit k₀)⁻¹ * G.coeffUnit l₀) ≤
      Divisor.globalHeight hF ((G.termUnit n k₀ / G.termUnit m l₀) * (G.coeffUnit k₀)⁻¹) +
        Divisor.globalHeight hF (G.coeffUnit l₀) :=
    Divisor.globalHeight_mul_le hF _ _
  have hmul3 : Divisor.globalHeight hF
        ((G.termUnit n k₀ / G.termUnit m l₀) * (G.coeffUnit k₀)⁻¹) ≤
      Divisor.globalHeight hF (G.termUnit n k₀ / G.termUnit m l₀) +
        Divisor.globalHeight hF (G.coeffUnit k₀)⁻¹ :=
    Divisor.globalHeight_mul_le hF _ _
  rw [Divisor.globalHeight_inv] at hmul3
  rw [Divisor.globalHeight_pow] at hmul1
  have hfk_le := globalHeight_coeffUnit_le_maxCoeffHeight hF G k₀
  have hfl_le := globalHeight_coeffUnit_le_maxCoeffHeight hF G l₀
  have hal_le := globalHeight_rootUnit_le_maxRootHeight hF G l₀
  have hstep : n * Divisor.globalHeight hF (G.rootUnit k₀) ≤
      brownawellMasserBound S₀ (2 * d) + 2 * maxCoeffHeight hF G +
        sameExpBound hF S₀ G hd (2 * d) * maxRootHeight hF G := by
    calc n * Divisor.globalHeight hF (G.rootUnit k₀)
        = Divisor.globalHeight hF (G.rootUnit k₀ ^ n) := (Divisor.globalHeight_pow hF _ n).symm
      _ = Divisor.globalHeight hF (((G.termUnit n k₀ / G.termUnit m l₀) *
            (G.coeffUnit k₀)⁻¹ * G.coeffUnit l₀) * G.rootUnit l₀ ^ m) := by rw [hpow_eq]
      _ ≤ Divisor.globalHeight hF (G.termUnit n k₀ / G.termUnit m l₀) +
            Divisor.globalHeight hF (G.coeffUnit k₀) +
            Divisor.globalHeight hF (G.coeffUnit l₀) +
            m * Divisor.globalHeight hF (G.rootUnit l₀) := by omega
      _ ≤ brownawellMasserBound S₀ (2 * d) + maxCoeffHeight hF G + maxCoeffHeight hF G +
            sameExpBound hF S₀ G hd (2 * d) * maxRootHeight hF G := by
          have hm_mul : m * Divisor.globalHeight hF (G.rootUnit l₀) ≤
              sameExpBound hF S₀ G hd (2 * d) * maxRootHeight hF G :=
            Nat.mul_le_mul hm hal_le
          omega
      _ = brownawellMasserBound S₀ (2 * d) + 2 * maxCoeffHeight hF G +
            sameExpBound hF S₀ G hd (2 * d) * maxRootHeight hF G := by ring
  have hmin_pos : 0 < minRootHeight hF G hd :=
    Nat.lt_of_lt_of_le Nat.zero_lt_one (one_le_minRootHeight hF hd hroots)
  have hmin_le : minRootHeight hF G hd ≤ Divisor.globalHeight hF (G.rootUnit k₀) :=
    minRootHeight_le_globalHeight_rootUnit hF G hd k₀
  rw [twoSummandsCrossExpBound_def]
  exact (Nat.le_div_iff_mul_le hmin_pos).mpr ((Nat.mul_le_mul_left n hmin_le).trans hstep)

/-- Explicit two-summand $S$-unit bound: if `G` is a non-degenerate simple linear recurrence
sequence of order `d ≥ 2` over a function field `F / k` (`k` algebraically closed of
characteristic zero), no characteristic root of `G` lies in `k`, distinct characteristic roots are
multiplicatively independent modulo `k`, `S` is a finite set of places, `m < n`, and
`G n + G m ∈ sUnitSet S`, then `max n m ≤ twoSummandsBound hF S G hd hroots`. -/
theorem le_twoSummandsBound_of_add_mem_sUnitSet [CharZero k] [IsAlgClosed k]
    (hF : IsFunctionField k F) (S : Finset (Place k F)) {G : SimpleLinearRecurrence F d}
    (hd : 2 ≤ d) (hnondeg : G.IsNondegenerate k)
    (hroots : ∀ i : Fin d, G.root i ∉ Set.range (algebraMap k F))
    (hindep : ∀ i j : Fin d, i ≠ j → AreMulIndepModConstants k (G.root i) (G.root j))
    {n m : ℕ} (hmn : m < n) (hG : G n + G m ∈ sUnitSet S) :
    max n m ≤ twoSummandsBound hF S G hd hroots := by
  let S₀ : Finset (Place k F) := enlargePlacesForRecurrence hF S G
  have hSsub : S ⊆ S₀ := subset_enlargePlacesForRecurrence hF S G
  let s : Fˣ := Units.mk0 (G n + G m) (ne_zero_of_mem_sUnitSet hG)
  have hsS₀ : s ∈ Place.sUnits S₀ :=
    (Place.sUnits_mono hSsub) (unitsMk0_mem_sUnits_of_mem_sUnitSet hG)
  let T : (Bool × Fin d) ⊕ Unit → Fˣ :=
    Sum.elim (fun p : Bool × Fin d ↦ if p.1 then G.termUnit n p.2 else G.termUnit m p.2)
      (fun _ ↦ -s)
  have hTS₀ : ∀ x : (Bool × Fin d) ⊕ Unit, T x ∈ Place.sUnits S₀ := fun x ↦ by
    cases x with
    | inl p =>
      cases hp : p.1
      · simpa [T, hp] using termUnit_mem_sUnits_enlargePlacesForRecurrence hF S G m p.2
      · simpa [T, hp] using termUnit_mem_sUnits_enlargePlacesForRecurrence hF S G n p.2
    | inr u =>
      cases u
      exact Place.neg_units_mem_sUnits.mpr hsS₀
  have hsum : ∑ x : (Bool × Fin d) ⊕ Unit, (T x : F) = 0 := by
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_bool]
    simp [T, s]
  obtain ⟨P, hPmin, hPdisj, _, hPcov⟩ :=
    exists_partition_minimalVanishingSubsum (t := fun x ↦ (T x : F)) Finset.univ hsum
  rw [twoSummandsBound_def]
  set C₄ := sameExpBound hF S₀ G hd (2 * d)
  set C₈ := twoSummandsCrossExpBound hF S G hd
  set C₉ := twoSummandsExpDiffBound hF S G hd
  set C₁₀ := twoSummandsShiftSumBound hF S G hd hroots
  set C₁₃ := twoSummandsIndepBound hF S G
  by_cases hcase1 :
      ∃ M ∈ P, ∃ i j : Fin d, i ≠ j ∧ Sum.inl (false, i) ∈ M ∧ Sum.inl (false, j) ∈ M
  · obtain ⟨M, hMP, i, j, hij, hiM, hjM⟩ := hcase1
    have hm_le : m ≤ C₄ := by
      simpa using sameExp_bound_of_mem_same_part hF S hd hnondeg hsS₀ (hPmin M hMP) hij hiM hjM
    let fTrue : Fin d ↪ Bool × Fin d :=
      ⟨fun r ↦ (true, r), fun r₁ r₂ h ↦ by simpa using congrArg Prod.snd h⟩
    let A : Finset (Bool × Fin d) := Finset.univ.map fTrue
    have hAcard : 2 ≤ A.card := by
      simpa [A, Finset.card_map, Finset.card_univ, Fintype.card_fin] using hd
    have htrich := exists_same_or_cross_part_of_partition
      (t := fun x ↦ (T x : F)) (fun x ↦ (T x).ne_zero) hPmin hPdisj
      (fun x ↦ hPcov x (Finset.mem_univ x)) hAcard
    rcases htrich with
        ⟨M', hM'P, a₁, ha₁, a₂, ha₂, ha_ne, ha₁M', ha₂M'⟩ |
        ⟨M', hM'P, a, ha, b, hbA, haM', hbM'⟩
    · obtain ⟨k₀, _, rfl⟩ := Finset.mem_map.mp ha₁
      obtain ⟨l₀, _, rfl⟩ := Finset.mem_map.mp ha₂
      have hkl : k₀ ≠ l₀ := fun h ↦ ha_ne (congrArg fTrue h)
      have hn_le : n ≤ C₄ := by
        simpa using sameExp_bound_of_mem_same_part hF S hd hnondeg hsS₀ (hPmin M' hM'P) hkl
          ha₁M' ha₂M'
      exact (max_le hn_le hm_le).trans ((le_max_left _ _).trans (le_max_left _ _))
    · obtain ⟨k₀, _, rfl⟩ := Finset.mem_map.mp ha
      have hb_false : b = (false, b.2) := by
        cases hbf : b.1
        · exact Prod.ext hbf rfl
        · exfalso
          apply hbA
          simp only [A, fTrue, Finset.mem_map, Finset.mem_univ, true_and]
          exact ⟨b.2, Prod.ext hbf.symm rfl⟩
      rw [hb_false] at hbM'
      have hn_le : n ≤ C₈ :=
        crossExp_bound_of_mem_same_part hF S hd hroots hm_le hsS₀ (hPmin M' hM'P) haM' hbM'
      exact (max_le (hn_le.trans (le_max_right _ _))
        (hm_le.trans (le_max_left _ _))).trans (le_max_left _ _)
  · push Not at hcase1
    by_cases hcase2 :
        ∃ M ∈ P, ∃ i j : Fin d, i ≠ j ∧ Sum.inl (true, i) ∈ M ∧ Sum.inl (true, j) ∈ M
    · obtain ⟨M, hMP, i, j, hij, hiM, hjM⟩ := hcase2
      have hn_le : n ≤ C₄ := by
        simpa using sameExp_bound_of_mem_same_part hF S hd hnondeg hsS₀ (hPmin M hMP) hij hiM hjM
      have hm_le : m ≤ C₄ := (Nat.le_of_lt hmn).trans hn_le
      exact (max_le hn_le hm_le).trans ((le_max_left _ _).trans (le_max_left _ _))
    · push Not at hcase2
      let i₀ : Fin d := ⟨0, by omega⟩
      let i₁ : Fin d := ⟨1, by omega⟩
      have hi₀₁ : i₀ ≠ i₁ := fun h ↦ by
        have hv := congrArg Fin.val h
        simp [i₀, i₁] at hv
      obtain ⟨M₀, hM₀P, hi₀M₀⟩ := hPcov (Sum.inl (true, i₀)) (Finset.mem_univ _)
      obtain ⟨M₁, hM₁P, hi₁M₁⟩ := hPcov (Sum.inl (true, i₁)) (Finset.mem_univ _)
      have hM₀₁ : M₀ ≠ M₁ := fun h ↦ by
        rw [h] at hi₀M₀
        exact hi₀₁ (by_contra fun hne ↦ hcase2 M₁ hM₁P i₀ i₁ hne hi₀M₀ hi₁M₁)
      have havoid : ∃ M ∈ P, ∃ i : Fin d, Sum.inl (true, i) ∈ M ∧ Sum.inr () ∉ M := by
        by_cases h0 : Sum.inr () ∈ M₀
        · refine ⟨M₁, hM₁P, i₁, hi₁M₁, fun h1 ↦ ?_⟩
          exact Finset.disjoint_left.mp (hPdisj M₀ hM₀P M₁ hM₁P hM₀₁) h0 h1
        · exact ⟨M₀, hM₀P, i₀, hi₀M₀, h0⟩
      obtain ⟨M, hMP, i, hiM, hno_inr⟩ := havoid
      have hcardM : 2 ≤ M.card :=
        two_le_card_of_isMinimalVanishingSubsum (hPmin M hMP) (fun x _ ↦ (T x).ne_zero)
      obtain ⟨y, hyM, hyne⟩ := Finset.exists_mem_ne (by omega : 1 < M.card) (Sum.inl (true, i))
      have hex_j : ∃ j : Fin d, Sum.inl (false, j) ∈ M := by
        rcases y with ⟨b, k⟩ | u
        · cases b
          · exact ⟨k, hyM⟩
          · exfalso
            have hik : i ≠ k := fun heq ↦ hyne (by subst heq; rfl)
            exact hcase2 M hMP i k hik hiM hyM
        · cases u
          exact absurd hyM hno_inr
      obtain ⟨j, hjM⟩ := hex_j
      have hbm := globalHeight_div_le_of_minimalVanishingSubsum hF S₀
        (fun x _ ↦ hTS₀ x) (hPmin M hMP) hiM hjM
      have hH : Divisor.globalHeight hF (G.termUnit n i / G.termUnit m j) ≤
          brownawellMasserBound S₀ (2 * d) := by
        change Divisor.globalHeight hF (T (Sum.inl (true, i)) / T (Sum.inl (false, j))) ≤ _
        exact hbm.trans (brownawellMasserBound_mono S₀ twoSummands_card_sub_one_le)
      rcases eq_or_ne i j with rfl | hij
      · have hdiv_eq : G.termUnit n i / G.termUnit m i = G.rootUnit i ^ (n - m) := by
          apply Units.ext
          simp only [Units.val_div_eq_div_val, Units.val_pow_eq_pow_val,
            SimpleLinearRecurrence.coe_termUnit, SimpleLinearRecurrence.coe_rootUnit]
          have hadd : n = m + (n - m) := (Nat.add_sub_cancel' hmn.le).symm
          conv_lhs => rw [hadd, pow_add]
          have hfi := G.coeff_ne_zero i
          have hai := G.root_ne_zero i
          field_simp [hfi, hai]
        rw [hdiv_eq, Divisor.globalHeight_pow] at hH
        have hmin_pos : 0 < minRootHeight hF G hd :=
          Nat.lt_of_lt_of_le Nat.zero_lt_one (one_le_minRootHeight hF hd hroots)
        have hmin_le : minRootHeight hF G hd ≤ Divisor.globalHeight hF (G.rootUnit i) :=
          minRootHeight_le_globalHeight_rootUnit hF G hd i
        have hdiff_le : n - m ≤ C₉ := by
          dsimp only [C₉]
          rw [twoSummandsExpDiffBound_def]
          exact (Nat.le_div_iff_mul_le hmin_pos).mpr
            ((Nat.mul_le_mul_left (n - m) hmin_le).trans hH)
        have hdiff_pos : 0 < n - m := Nat.sub_pos_of_lt hmn
        let b₀ : Fin C₉ := ⟨n - m - 1, by omega⟩
        let hex := isIntegrallyClosedIn_of_isAlgClosed (k := k) (A := F)
        let G' := G.shiftSum hF hex hroots (Nat.succ_pos b₀.1)
        let S' := enlargePlacesForShiftSum hF S G hd hroots
        have hG'nondeg : G'.IsNondegenerate k :=
          (G.isNondegenerate_shiftSum_iff hF hex hroots (Nat.succ_pos b₀.1)).mpr hnondeg
        have hG'm : G' m ∈ sUnitSet S' := by
          have hshift : G' m = G n + G m := by
            have heq : m + (b₀.1 + 1) = n := by
              change m + ((n - m - 1) + 1) = n
              omega
            rw [SimpleLinearRecurrence.shiftSum_apply, heq]
          rw [hshift]
          exact sUnitSet_mono (subset_enlargePlacesForShiftSum hF S G hd hroots) hG
        have hm_le : m ≤ C₁₀ := by
          have h1 := le_oneSummandBound_of_mem_sUnitSet hF S' hd hG'nondeg hG'm
          dsimp only [C₁₀]
          rw [twoSummandsShiftSumBound_def]
          exact h1.trans (Finset.le_sup (f := fun b : Fin C₉ ↦
            oneSummandBound hF S' (G.shiftSum hF hex hroots (Nat.succ_pos b.1)) hd)
            (Finset.mem_univ b₀))
        have hn_le : n ≤ C₁₀ + C₉ := by omega
        have hmax_le : max n m ≤ C₁₀ + C₉ := max_le hn_le ((Nat.le_of_lt hmn).trans hn_le)
        exact hmax_le.trans ((le_max_left _ _).trans (le_max_right _ _))
      · have hmul_eq : G.rootUnit i ^ n / G.rootUnit j ^ m =
            (G.termUnit n i / G.termUnit m j) * (G.coeffUnit j / G.coeffUnit i) := by
          apply Units.ext
          simp only [Units.val_div_eq_div_val, Units.val_pow_eq_pow_val, Units.val_mul,
            SimpleLinearRecurrence.coe_termUnit, SimpleLinearRecurrence.coe_coeffUnit,
            SimpleLinearRecurrence.coe_rootUnit]
          have hfi := G.coeff_ne_zero i
          have hfj := G.coeff_ne_zero j
          have hai := G.root_ne_zero i
          have haj := G.root_ne_zero j
          field_simp [hfi, hfj, hai, haj]
        have hH_ind : Divisor.globalHeight hF (G.rootUnit i ^ n / G.rootUnit j ^ m) ≤
            brownawellMasserBound S₀ (2 * d) + maxCoeffRatioHeight hF G := by
          rw [hmul_eq]
          exact (Divisor.globalHeight_mul_le hF _ _).trans
            (Nat.add_le_add hH (globalHeight_coeffUnit_div_le_maxCoeffRatioHeight hF G j i))
        have hind_unit : IsMulIndepModConstants k F (G.rootUnit i) (G.rootUnit j) := by
          rw [← areMulIndepModConstants_coe_units, SimpleLinearRecurrence.coe_rootUnit,
            SimpleLinearRecurrence.coe_rootUnit]
          exact hindep i j hij
        have hmax_le := max_le_quotOfIndepBound hF
          (isIntegrallyClosedIn_of_isAlgClosed (k := k) (A := F)) hind_unit hH_ind
        have hsup_le : quotOfIndepBound hF (G.rootUnit i) (G.rootUnit j)
              (brownawellMasserBound S₀ (2 * d) + maxCoeffRatioHeight hF G) ≤ C₁₃ := by
          dsimp only [C₁₃]
          rw [twoSummandsIndepBound_def]
          exact Finset.le_sup (f := fun p : Fin d × Fin d ↦
            quotOfIndepBound hF (G.rootUnit p.1) (G.rootUnit p.2)
              (brownawellMasserBound S₀ (2 * d) + maxCoeffRatioHeight hF G))
            (mem_offDiagFin (p := (i, j)).mpr hij)
        exact (hmax_le.trans hsup_le).trans ((le_max_right _ _).trans (le_max_right _ _))

/-- Existential two-summand $S$-unit finiteness bound: for a non-degenerate simple linear
recurrence sequence `G` of order `d ≥ 2` over a function field `F / k` (`k` algebraically closed
of characteristic zero) whose characteristic roots are non-constant and pairwise multiplicatively
independent modulo `k`, and a finite set of places `S`, there exists an effectively computable
constant `C` such that `G n + G m ∈ sUnitSet S` with `m < n` implies `max n m ≤ C`. -/
theorem exists_bound_add_mem_sUnitSet [CharZero k] [IsAlgClosed k]
    (hF : IsFunctionField k F) (S : Finset (Place k F)) {G : SimpleLinearRecurrence F d}
    (hd : 2 ≤ d) (hnondeg : G.IsNondegenerate k)
    (hroots : ∀ i : Fin d, G.root i ∉ Set.range (algebraMap k F))
    (hindep : ∀ i j : Fin d, i ≠ j → AreMulIndepModConstants k (G.root i) (G.root j)) :
    ∃ C : ℕ, ∀ n m : ℕ, m < n → G n + G m ∈ sUnitSet S → max n m ≤ C :=
  ⟨twoSummandsBound hF S G hd hroots,
    fun _ _ hmn hG ↦ le_twoSummandsBound_of_add_mem_sUnitSet hF S hd hnondeg hroots hindep hmn hG⟩

end TheoremTwo

/-! ### 4. Joint non-vacuity witness on `RatFunc ℂ` -/

section NonVacuityWitness

open scoped Polynomial

/-- Concrete joint non-vacuity witness on `RatFunc ℂ`: the order-2 recurrence
$G_n = X^n + (X - 1)^n$ satisfies all hypotheses jointly (order `2 ≥ 2`, non-degenerate,
non-constant characteristic roots, pairwise multiplicatively independent roots via
`TauCeti.isMulIndepModConstants_X_X_sub_one`) and admits the explicit solution
$G_1 + G_0 = 2X + 1 \in \mathcal{O}_S^*$ with `0 < 1` for its divisor support `S`. -/
theorem twoSummands_nonvacuity_witness :
    ∃ (G : SimpleLinearRecurrence (RatFunc ℂ) 2) (S : Finset (Place ℂ (RatFunc ℂ))),
      (∀ n : ℕ, G n = RatFunc.X ^ n + (RatFunc.X - 1) ^ n) ∧
      G.IsNondegenerate ℂ ∧
      (∀ i : Fin 2, G.root i ∉ Set.range (algebraMap ℂ (RatFunc ℂ))) ∧
      (∀ i j : Fin 2, i ≠ j → AreMulIndepModConstants ℂ (G.root i) (G.root j)) ∧
      (0 : ℕ) < 1 ∧
      G 1 + G 0 ∈ sUnitSet S := by
  have hx1 : (RatFunc.X : RatFunc ℂ) - 1 ≠ 0 := by
    have heq : (RatFunc.X : RatFunc ℂ) - 1 =
        algebraMap ℂ[X] (RatFunc ℂ) (Polynomial.X - 1) := by
      simp [RatFunc.algebraMap_X]
    rw [heq]
    exact RatFunc.algebraMap_ne_zero (Polynomial.X_sub_C_ne_zero 1)
  have hroot_inj : Function.Injective ![RatFunc.X, (RatFunc.X : RatFunc ℂ) - 1] := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exfalso
      have hs : (RatFunc.X : RatFunc ℂ) - (RatFunc.X - 1) = 0 := sub_eq_zero.mpr hij
      simp [sub_sub_cancel] at hs
    · exfalso
      have hs : (RatFunc.X : RatFunc ℂ) - (RatFunc.X - 1) = 0 := sub_eq_zero.mpr hij.symm
      simp [sub_sub_cancel] at hs
    · rfl
  let G : SimpleLinearRecurrence (RatFunc ℂ) 2 :=
    { coeff := ![1, 1]
      root := ![RatFunc.X, RatFunc.X - 1]
      coeff_ne_zero := fun i ↦ by fin_cases i <;> exact one_ne_zero
      root_ne_zero := fun i ↦ by
        fin_cases i
        · exact RatFunc.X_ne_zero
        · exact hx1
      root_injective := hroot_inj }
  have hind01 : AreMulIndepModConstants ℂ (RatFunc.X : RatFunc ℂ) (RatFunc.X - 1) := by
    have hu := isMulIndepModConstants_X_X_sub_one (k := ℂ) hx1
    rw [← areMulIndepModConstants_coe_units] at hu
    simpa using hu
  have hindep : ∀ i j : Fin 2, i ≠ j → AreMulIndepModConstants ℂ (G.root i) (G.root j) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact hind01
    · exact hind01.symm
    · exact absurd rfl hij
  have hroots : ∀ i : Fin 2, G.root i ∉ Set.range (algebraMap ℂ (RatFunc ℂ)) := fun i ↦ by
    fin_cases i
    · exact hind01.left_notMem_range
    · exact hind01.right_notMem_range
  have hnondeg : G.IsNondegenerate ℂ :=
    SimpleLinearRecurrence.isNondegenerate_iff.mpr fun i j hij ↦ (hindep i j hij).div_notMem_range
  have hG_eval : ∀ n : ℕ, G n = RatFunc.X ^ n + (RatFunc.X - 1) ^ n := fun n ↦ by
    simp [G, Fin.sum_univ_two]
  have hval : G 1 + G 0 = 2 * RatFunc.X + 1 := by
    rw [hG_eval 1, hG_eval 0]
    ring
  have hne0 : G 1 + G 0 ≠ 0 := by
    rw [hval]
    have heq : (2 * RatFunc.X + 1 : RatFunc ℂ) =
        algebraMap ℂ[X] (RatFunc ℂ) (2 * Polynomial.X + 1) := by
      simp only [map_add, map_mul, map_ofNat, map_one, RatFunc.algebraMap_X]
    rw [heq]
    refine RatFunc.algebraMap_ne_zero fun h ↦ ?_
    have hc := congrArg (Polynomial.eval 0) h
    simp at hc
  let u : (RatFunc ℂ)ˣ := Units.mk0 (G 1 + G 0) hne0
  let hF := IsFunctionField.ratFunc ℂ
  let S : Finset (Place ℂ (RatFunc ℂ)) := (Divisor.principal hF u).support
  refine ⟨G, S, hG_eval, hnondeg, hroots, hindep, Nat.zero_lt_one, ?_⟩
  have huS : u ∈ Place.sUnits S :=
    (Place.support_principal_subset_iff_mem_sUnits hF).mp Finset.Subset.rfl
  simpa [u] using coe_mem_sUnitSet_iff.mpr huS

end NonVacuityWitness

end Papers.arxiv_2111_05085
