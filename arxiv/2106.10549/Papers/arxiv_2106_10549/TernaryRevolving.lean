module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobey Mathis and Kiko Kawamura,
   "Revolving sequences and Terdragon", arXiv:2106.10549 (v1),
   https://arxiv.org/abs/2106.10549. Original paper copyright (c) 2021 Tobey Mathis and
   Kiko Kawamura, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors or copyright holders is implied. See README.md. -/

public import Papers.arxiv_2106_10549.RevolvingAlphabet
public import Papers.arxiv_2106_10549.ClassicalFoundations

/-!
# Ternary Revolving Condition, Binary Static Sequence, and Terdragon Series

This module formalizes the foundational definitions and basic algebraic/analytic properties of
Section 3 of Tobey Mathis and Kiko Kawamura, *Revolving sequences and Terdragon*
(`arXiv:2106.10549v1`, `6-19-Revolving_Terdragon.tex`,
lines 356–459) under standard Lean axioms:

1. **Ternary Revolving Condition (`TRC`) and $W^3_\theta$** (Definition 3.1): sequences
   $\delta : \mathbb{N} \to \mathbb{C}$ taking values in $\Delta_\theta$ whose consecutive nonzero
   entries satisfy $\delta_m \in \{\delta_n, e^{i\theta} \delta_n\}$ (`SatisfiesTRC`,
   `ternaryRevolvingSet`), equivalence with the `Nat.findGreatest` transition formulation
   (`satisfiesTRC_iff_findGreatest`), and shift/scaling/prepend closure lemmas.
2. **Binary Static Sequence (`BSS`)** (Definition 3.2): the future-dependent indicator
   `binaryStaticSeq` ($b_\Sigma$) marking whether a nonzero digit agrees with the next nonzero
   digit, range bounds, adjacent-nonzero characterizations, shift/prepend rules, and the concrete
   finite-segment example from lines 408–411 (`binaryStaticSeq_example_segment`).
3. **Terdragon Series, Sets, and Three-Branch IFS** (`\eqref{eq:IFS3}` / `\eqref{eq: IFS-T}`):
   the power series `terdragonSeries`, the sets $T_{\alpha,\beta,\theta}$ (`terdragonFullSet`),
   $T_{1,\alpha,\beta,\theta}$ (`terdragonNormalizedSet`, normalized by `HasFirstNonzeroOne`),
   and its zero-inclusive variant (`terdragonNormalizedZeroSet`, normalized by
   `IsFirstNonzeroOne`), together with the three-branch affine iterated function system
   `terdragonIFS`.

## Main declarations

* `SatisfiesTRC`, `ternaryRevolvingSet`, `satisfiesTRC_iff_findGreatest`: Ternary Revolving
  Condition and sequence space $W^3_\theta$.
* `binaryStaticSeq`, `binaryStaticSeq_example_segment`: Binary Static Sequence
  $b_\Sigma : \mathbb{N} \to \mathbb{N}$ and its worked example.
* `terdragonSeries`, `terdragonFullSet`, `terdragonNormalizedSet`, `terdragonNormalizedZeroSet`,
  `terdragonIFS`: Terdragon series, sets $T_{\alpha,\beta,\theta}$ and $T_{1,\alpha,\beta,\theta}$,
  and 3-branch IFS.

## Source correspondence

* `6-19-Revolving_Terdragon.tex`, Section 3 (lines 356–459):
  * Equations `\eqref{eq:IFS3}` and `\eqref{eq: IFS-T}` (lines 359–367, 451–458):
    `terdragonIFS`.
  * Definition 3.1 (lines 373–391): `SatisfiesTRC`, `ternaryRevolvingSet`,
    `satisfiesTRC_iff_findGreatest`.
  * Definition 3.2 and example (lines 393–416): `binaryStaticSeq`,
    `binaryStaticSeq_example_segment`, and API lemmas.
  * Definitions of $T_{\alpha,\beta,\theta}$ and $T_{1,\alpha,\beta,\theta}$ (lines 419–442):
    `terdragonSeries`, `terdragonFullSet`, `terdragonNormalizedSet`, `terdragonNormalizedZeroSet`.

## Formalization Notes

None in this module; see `Papers/arxiv_2106_10549/TerdragonSetEquation.lean` and
`README.md#formalization-notes` for the boundary analysis of Theorem 3.3.
-/

@[expose] public section

namespace Papers.arxiv_2106_10549

open Dynamics

/-! ### Definition 3.1: Ternary Revolving Condition (`TRC`) and $W^3_\theta$ -/

/-- A sequence `δ : ℕ → ℂ` satisfies the Ternary Revolving Condition (`TRC`) with angle `θ` if
every entry belongs to `revolvingAlphabet θ` and every pair of consecutive nonzero entries `(n, m)`
satisfies `δ m = δ n` or `δ m = rotUnit θ * δ n`. -/
def SatisfiesTRC (θ : ℝ) (δ : ℕ → ℂ) : Prop :=
  (∀ n, δ n ∈ revolvingAlphabet θ) ∧
    ∀ n m, IsAdjacentNonzero δ n m → δ m = δ n ∨ δ m = rotUnit θ * δ n

/-- Definitional unfolding of `SatisfiesTRC`. -/
theorem satisfiesTRC_def (θ : ℝ) (δ : ℕ → ℂ) :
    SatisfiesTRC θ δ =
      ((∀ n, δ n ∈ revolvingAlphabet θ) ∧
        ∀ n m, IsAdjacentNonzero δ n m → δ m = δ n ∨ δ m = rotUnit θ * δ n) :=
  rfl

/-- Logical characterization of `SatisfiesTRC θ δ`. -/
@[simp, grind =]
theorem satisfiesTRC_iff {θ : ℝ} {δ : ℕ → ℂ} :
    SatisfiesTRC θ δ ↔
      (∀ n, δ n ∈ revolvingAlphabet θ) ∧
        ∀ n m, IsAdjacentNonzero δ n m → δ m = δ n ∨ δ m = rotUnit θ * δ n :=
  Iff.rfl

/-- The set $W^3_\theta$ of all sequences in $\mathbb{N} \to \mathbb{C}$ satisfying the Ternary
Revolving Condition with parameter $\theta$. -/
def ternaryRevolvingSet (θ : ℝ) : Set (ℕ → ℂ) :=
  {δ | SatisfiesTRC θ δ}

/-- Definitional unfolding of `ternaryRevolvingSet`. -/
theorem ternaryRevolvingSet_def (θ : ℝ) : ternaryRevolvingSet θ = {δ | SatisfiesTRC θ δ} :=
  rfl

/-- Membership characterization for `ternaryRevolvingSet θ`. -/
@[simp, grind =]
theorem mem_ternaryRevolvingSet_iff {θ : ℝ} {δ : ℕ → ℂ} :
    δ ∈ ternaryRevolvingSet θ ↔ SatisfiesTRC θ δ :=
  Iff.rfl

/-- Every entry of a sequence satisfying `SatisfiesTRC θ` has norm at most `1`. -/
theorem norm_le_one_of_satisfiesTRC {θ : ℝ} {δ : ℕ → ℂ} (h : SatisfiesTRC θ δ) (n : ℕ) :
    ‖δ n‖ ≤ 1 :=
  norm_le_one_of_mem_revolvingAlphabet (h.1 n)

/-- The identically zero sequence satisfies `SatisfiesTRC θ`. -/
theorem satisfiesTRC_zero (θ : ℝ) : SatisfiesTRC θ 0 :=
  ⟨fun _ ↦ zero_mem_revolvingAlphabet θ, fun _ _ h ↦ absurd rfl h.2.1⟩

/-- Every generalized revolving sequence (`SatisfiesGRC θ`) satisfies `SatisfiesTRC θ`. -/
theorem SatisfiesGRC.satisfiesTRC {θ : ℝ} {δ : ℕ → ℂ} (h : SatisfiesGRC θ δ) :
    SatisfiesTRC θ δ :=
  ⟨h.1, fun n m hadj ↦ Or.inr (h.2 n m hadj)⟩

/-- Step-by-step characterization of `SatisfiesTRC θ δ` via `Nat.findGreatest` (Definition 3.1). -/
theorem satisfiesTRC_iff_findGreatest {θ : ℝ} {δ : ℕ → ℂ} :
    SatisfiesTRC θ δ ↔
      (∀ n, δ n ∈ revolvingAlphabet θ) ∧
        ∀ k : ℕ, (∃ j ≤ k, δ j ≠ 0) →
          let j₀ := Nat.findGreatest (fun j ↦ δ j ≠ 0) k
          δ (k + 1) = 0 ∨ δ (k + 1) = δ j₀ ∨ δ (k + 1) = rotUnit θ * δ j₀ := by
  rw [satisfiesTRC_iff]
  exact and_congr_right'
    (forall_isAdjacentNonzero_iff_findGreatest (R := fun _ x y ↦ y = x ∨ y = rotUnit θ * x))

/-- `SatisfiesTRC θ` is closed under dropping the head entry via `seqTail`. -/
theorem satisfiesTRC_seqTail {θ : ℝ} {δ : ℕ → ℂ} (h : SatisfiesTRC θ δ) :
    SatisfiesTRC θ (seqTail δ) :=
  ⟨fun n ↦ h.1 (n + 1), fun _ _ hadj ↦ h.2 _ _ (isAdjacentNonzero_seqTail_iff.mp hadj)⟩

/-- Scaling every entry of a `TRC` sequence by `(rotUnit θ) ^ k` preserves `SatisfiesTRC θ`. -/
theorem satisfiesTRC_rotUnit_zpow_mul {θ : ℝ} {δ : ℕ → ℂ} (k : ℤ) (h : SatisfiesTRC θ δ) :
    SatisfiesTRC θ (fun n ↦ rotUnit θ ^ k * δ n) := by
  have hne : rotUnit θ ^ k ≠ 0 := zpow_ne_zero k (rotUnit_ne_zero θ)
  refine ⟨fun n ↦ rotUnit_zpow_mul_mem_revolvingAlphabet k (h.1 n), fun n m hadj ↦ ?_⟩
  have hadj' : IsAdjacentNonzero δ n m := (isAdjacentNonzero_const_mul_iff hne).mp hadj
  dsimp only
  rcases h.2 n m hadj' with heq | hrot
  · exact Or.inl (by rw [heq])
  · exact Or.inr (by rw [hrot, mul_left_comm])

/-- Scaling every entry of a `TRC` sequence by `(rotUnit θ) ^ l` (`l : ℕ`) preserves
`SatisfiesTRC θ`. -/
theorem satisfiesTRC_rotUnit_pow_mul {θ : ℝ} {δ : ℕ → ℂ} (l : ℕ) (h : SatisfiesTRC θ δ) :
    SatisfiesTRC θ (fun n ↦ rotUnit θ ^ l * δ n) := by
  simpa using satisfiesTRC_rotUnit_zpow_mul (l : ℤ) h

/-- Prepending `0` preserves `SatisfiesTRC θ` in both directions. -/
theorem satisfiesTRC_seqCons_zero_iff {θ : ℝ} {δ : ℕ → ℂ} :
    SatisfiesTRC θ (seqCons 0 δ) ↔ SatisfiesTRC θ δ := by
  constructor
  · intro h
    simpa using satisfiesTRC_seqTail h
  · intro h
    refine ⟨?_, ?_⟩
    · rintro (_ | n)
      · exact zero_mem_revolvingAlphabet θ
      · exact h.1 n
    · intro n m hadj
      rcases isAdjacentNonzero_seqCons_zero_iff.mp hadj with ⟨n', m', rfl, rfl, hadj'⟩
      exact h.2 n' m' hadj'

/-- Prepending `1` to `rotUnit θ • δ` preserves `SatisfiesTRC θ` for any `IsFirstNonzeroOne`
sequence `δ`, and conversely `SatisfiesTRC θ` descends from `seqCons 1 (rotUnit θ • δ)` to `δ`. -/
theorem satisfiesTRC_seqCons_one_rotUnit_iff {θ : ℝ} {δ : ℕ → ℂ} :
    SatisfiesTRC θ (seqCons 1 (fun n ↦ rotUnit θ * δ n)) ∧ IsFirstNonzeroOne δ ↔
      SatisfiesTRC θ δ ∧ IsFirstNonzeroOne δ := by
  have hrot : rotUnit θ ≠ 0 := rotUnit_ne_zero θ
  refine and_congr_left fun hfirst ↦ ⟨fun htrc ↦ ⟨?_, ?_⟩, fun htrc ↦ ⟨?_, ?_⟩⟩
  · intro n
    have hmem : rotUnit θ * δ n ∈ revolvingAlphabet θ := htrc.1 (n + 1)
    simpa [← mul_assoc] using rotUnit_neg_mul_mem_revolvingAlphabet hmem
  · intro n m hadj
    have hadj_mul : IsAdjacentNonzero (fun i ↦ rotUnit θ * δ i) n m :=
      (isAdjacentNonzero_const_mul_iff hrot).mpr hadj
    have hadj_cons :
        IsAdjacentNonzero (seqCons 1 (fun i ↦ rotUnit θ * δ i)) (n + 1) (m + 1) :=
      (isAdjacentNonzero_seqCons_succ_succ_iff 1).mpr hadj_mul
    rcases htrc.2 (n + 1) (m + 1) hadj_cons with heq | hstep
    · exact Or.inl (mul_left_cancel₀ hrot heq)
    · exact Or.inr (mul_left_cancel₀ hrot (by simpa [mul_left_comm] using hstep))
  · rintro (_ | n)
    · exact one_mem_revolvingAlphabet θ
    · exact rotUnit_mul_mem_revolvingAlphabet (htrc.1 n)
  · intro n m hadj
    rcases (isAdjacentNonzero_seqCons_of_ne_zero_iff one_ne_zero).mp hadj with
      ⟨rfl, m', rfl, hm_ne, hk0⟩ | ⟨n', m', rfl, rfl, hadj_mul⟩
    · have hm' : δ m' ≠ 0 := right_ne_zero_of_mul hm_ne
      have hk0' : ∀ k < m', δ k = 0 := fun k hkm ↦
        (mul_eq_zero.mp (hk0 k hkm)).resolve_left hrot
      exact Or.inr (by simp [hfirst m' hk0' hm'])
    · have hadj' : IsAdjacentNonzero δ n' m' :=
        (isAdjacentNonzero_const_mul_iff hrot).mp hadj_mul
      rcases htrc.2 n' m' hadj' with heq | hstep
      · exact Or.inl (by simp [heq])
      · exact Or.inr (by simp [hstep])

/-- Prepending `1` to a `TRC` sequence satisfying `IsFirstNonzeroOne` yields a `TRC` sequence. -/
theorem satisfiesTRC_seqCons_one_of_isFirstNonzeroOne {θ : ℝ} {δ : ℕ → ℂ}
    (htrc : SatisfiesTRC θ δ) (hfirst : IsFirstNonzeroOne δ) :
    SatisfiesTRC θ (seqCons 1 δ) := by
  refine ⟨?_, ?_⟩
  · rintro (_ | n)
    · exact one_mem_revolvingAlphabet θ
    · exact htrc.1 n
  · intro n m hadj
    rcases (isAdjacentNonzero_seqCons_of_ne_zero_iff one_ne_zero).mp hadj with
      ⟨rfl, m', rfl, hm', hk0⟩ | ⟨n', m', rfl, rfl, hadj'⟩
    · exact Or.inl (by simp [hfirst m' hk0 hm'])
    · exact htrc.2 n' m' hadj'

/-- Prepending `1` to a `TRC` sequence with `HasFirstNonzeroOne` yields a `TRC` sequence. -/
theorem satisfiesTRC_seqCons_one_of_hasFirstNonzeroOne {θ : ℝ} {δ : ℕ → ℂ}
    (htrc : SatisfiesTRC θ δ) (hfirst : HasFirstNonzeroOne δ) :
    SatisfiesTRC θ (seqCons 1 δ) :=
  satisfiesTRC_seqCons_one_of_isFirstNonzeroOne htrc hfirst.2

/-! ### Definition 3.2: Binary Static Sequence (`BSS`) -/

/-- The Binary Static Sequence $b_\Sigma : \mathbb{N} \to \{0, 1\}$ of a sequence
$\delta : \mathbb{N} \to \mathbb{C}$ (Definition 3.2): $b_\Sigma(n) = 1$ if there exists a later
nonzero entry and $\delta_n = \delta_{j_1(n)}$ for $j_1(n) = \min\{j > n : \delta_j \neq 0\}$, and
$b_\Sigma(n) = 0$ otherwise. -/
noncomputable def binaryStaticSeq (δ : ℕ → ℂ) (n : ℕ) : ℕ :=
  @dite _ (∃ j > n, δ j ≠ 0) (Classical.propDecidable _)
    (fun h ↦ @ite _ (δ n = δ (Nat.find h)) (Classical.propDecidable _) 1 0)
    (fun _ ↦ 0)

/-- Definitional unfolding of `binaryStaticSeq`. -/
theorem binaryStaticSeq_def (δ : ℕ → ℂ) (n : ℕ) :
    binaryStaticSeq δ n =
      @dite _ (∃ j > n, δ j ≠ 0) (Classical.propDecidable _)
        (fun h ↦ @ite _ (δ n = δ (Nat.find h)) (Classical.propDecidable _) 1 0)
        (fun _ ↦ 0) :=
  rfl

/-- Every entry of `binaryStaticSeq δ` is either `0` or `1`. -/
theorem binaryStaticSeq_eq_zero_or_one (δ : ℕ → ℂ) (n : ℕ) :
    binaryStaticSeq δ n = 0 ∨ binaryStaticSeq δ n = 1 := by
  classical
  rw [binaryStaticSeq_def]
  split_ifs <;> simp

/-- Every entry of `binaryStaticSeq δ` is at most `1`. -/
theorem binaryStaticSeq_le_one (δ : ℕ → ℂ) (n : ℕ) : binaryStaticSeq δ n ≤ 1 := by
  rcases binaryStaticSeq_eq_zero_or_one δ n with h0 | h1 <;> omega

/-- If `δ n = 0`, then `binaryStaticSeq δ n = 0`. -/
theorem binaryStaticSeq_eq_zero_of_eq_zero {δ : ℕ → ℂ} {n : ℕ} (hn : δ n = 0) :
    binaryStaticSeq δ n = 0 := by
  classical
  rw [binaryStaticSeq_def]
  split_ifs with hex heq
  · exact absurd (heq.symm.trans hn) (Nat.find_spec hex).2
  · rfl
  · rfl

/-- If `δ j = 0` for all `j > n`, then `binaryStaticSeq δ n = 0`. -/
theorem binaryStaticSeq_eq_zero_of_forall_gt_eq_zero {δ : ℕ → ℂ} {n : ℕ}
    (h : ∀ j > n, δ j = 0) : binaryStaticSeq δ n = 0 := by
  classical
  rw [binaryStaticSeq_def, dite_eq_right]
  rintro ⟨j, hjn, hj0⟩
  exact absurd (h j hjn) hj0

private lemma find_gt_eq_of_isAdjacentNonzero {δ : ℕ → ℂ} {n m : ℕ}
    (hadj : IsAdjacentNonzero δ n m) (hex : ∃ j > n, δ j ≠ 0) :
    Nat.find hex = m := by
  apply le_antisymm
  · exact Nat.find_min' hex ⟨hadj.1, hadj.2.2.1⟩
  · by_contra hlt
    push Not at hlt
    exact (Nat.find_spec hex).2 (hadj.2.2.2 (Nat.find hex) (Nat.find_spec hex).1 hlt)

/-- At consecutive nonzero positions `IsAdjacentNonzero δ n m`, `binaryStaticSeq δ n = 1` holds if
and only if `δ n = δ m`. -/
theorem binaryStaticSeq_eq_one_iff_of_isAdjacentNonzero {δ : ℕ → ℂ} {n m : ℕ}
    (hadj : IsAdjacentNonzero δ n m) :
    binaryStaticSeq δ n = 1 ↔ δ n = δ m := by
  classical
  have hex : ∃ j > n, δ j ≠ 0 := ⟨m, hadj.1, hadj.2.2.1⟩
  rw [binaryStaticSeq_def, dite_eq_left hex, find_gt_eq_of_isAdjacentNonzero hadj hex]
  split_ifs with heq <;> simp [heq]

/-- Shifting a sequence left via `seqTail` shifts its `binaryStaticSeq` left by one index. -/
theorem binaryStaticSeq_seqTail (δ : ℕ → ℂ) (n : ℕ) :
    binaryStaticSeq (seqTail δ) n = binaryStaticSeq δ (n + 1) := by
  classical
  have hex_iff : (∃ j > n, seqTail δ j ≠ 0) ↔ (∃ j' > n + 1, δ j' ≠ 0) :=
    ⟨fun ⟨j, hjn, hj⟩ ↦ ⟨j + 1, Nat.succ_lt_succ hjn, hj⟩,
      fun ⟨j', hj', hj0⟩ ↦ by
        cases j' with
        | zero => omega
        | succ j => exact ⟨j, Nat.lt_of_succ_lt_succ hj', hj0⟩⟩
  rw [binaryStaticSeq_def, binaryStaticSeq_def]
  by_cases hex : ∃ j > n, seqTail δ j ≠ 0
  · have hex' : ∃ j' > n + 1, δ j' ≠ 0 := hex_iff.mp hex
    have hfind : Nat.find hex + 1 = Nat.find hex' := by
      apply le_antisymm
      · have hpos : 0 < Nat.find hex' := by linarith [(Nat.find_spec hex').1]
        have hpred : Nat.find hex' - 1 > n ∧ seqTail δ (Nat.find hex' - 1) ≠ 0 := by
          have hs := Nat.find_spec hex'
          refine ⟨by omega, ?_⟩
          simpa [seqTail_apply, Nat.sub_add_cancel hpos] using hs.2
        have hle := Nat.find_min' hex hpred
        omega
      · exact Nat.find_min' hex'
          ⟨Nat.succ_lt_succ (Nat.find_spec hex).1, (Nat.find_spec hex).2⟩
    rw [dite_eq_left hex, dite_eq_left hex']
    change (if δ (n + 1) = δ (Nat.find hex + 1) then 1 else 0) =
      if δ (n + 1) = δ (Nat.find hex') then 1 else 0
    rw [hfind]
  · rw [dite_eq_right hex, dite_eq_right (fun h' ↦ hex (hex_iff.mpr h'))]

/-- Scaling a sequence by a nonzero complex constant leaves `binaryStaticSeq` unchanged. -/
theorem binaryStaticSeq_const_mul {c : ℂ} (hc : c ≠ 0) (δ : ℕ → ℂ) (n : ℕ) :
    binaryStaticSeq (fun k ↦ c * δ k) n = binaryStaticSeq δ n := by
  classical
  have hex_iff : (∃ j > n, c * δ j ≠ 0) ↔ (∃ j > n, δ j ≠ 0) := by
    simp [hc]
  rw [binaryStaticSeq_def, binaryStaticSeq_def]
  by_cases hex : ∃ j > n, δ j ≠ 0
  · have hex' : ∃ j > n, c * δ j ≠ 0 := hex_iff.mpr hex
    have hfind : Nat.find hex' = Nat.find hex := by
      apply le_antisymm
      · exact Nat.find_min' hex' ⟨(Nat.find_spec hex).1, mul_ne_zero hc (Nat.find_spec hex).2⟩
      · exact Nat.find_min' hex
          ⟨(Nat.find_spec hex').1, (mul_ne_zero_iff.mp (Nat.find_spec hex').2).2⟩
    rw [dite_eq_left hex', dite_eq_left hex, hfind]
    simp [hc]
  · rw [dite_eq_right (fun h' ↦ hex (hex_iff.mp h')), dite_eq_right hex]

/-- Prepending `0` gives `0` at index `0` in `binaryStaticSeq`. -/
theorem binaryStaticSeq_seqCons_zero (δ : ℕ → ℂ) :
    binaryStaticSeq (seqCons 0 δ) 0 = 0 :=
  binaryStaticSeq_eq_zero_of_eq_zero rfl

/-- Prepending any head `c` shifts `binaryStaticSeq` at positive indices. -/
theorem binaryStaticSeq_seqCons_succ (c : ℂ) (δ : ℕ → ℂ) (n : ℕ) :
    binaryStaticSeq (seqCons c δ) (n + 1) = binaryStaticSeq δ n := by
  rw [← binaryStaticSeq_seqTail (seqCons c δ) n, seqTail_seqCons]

/-- When $0 < |\theta| = 2\pi q / p \le \pi$ and `IsFirstNonzeroOne δ`, prepending `1` to
`rotUnit θ • δ` produces initial `binaryStaticSeq` value `0`. -/
theorem binaryStaticSeq_seqCons_one_rotUnit_mul {θ : ℝ} {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hθ : |θ| = 2 * Real.pi * (q : ℝ) / (p : ℝ)) (hθ_le : |θ| ≤ Real.pi)
    {δ : ℕ → ℂ} (hfirst : IsFirstNonzeroOne δ) :
    binaryStaticSeq (seqCons 1 (fun n ↦ rotUnit θ * δ n)) 0 = 0 := by
  classical
  have hrot_ne_one : rotUnit θ ≠ 1 := rotUnit_ne_one_of_abs_eq hp hq hθ hθ_le
  have hrot_ne_zero : rotUnit θ ≠ 0 := rotUnit_ne_zero θ
  rw [binaryStaticSeq_def]
  split_ifs with hex heq
  · exfalso
    obtain ⟨hj_pos, hj_ne⟩ := Nat.find_spec hex
    cases hj_eq : Nat.find hex with
    | zero => omega
    | succ m =>
      have hm_ne : δ m ≠ 0 := by
        rw [hj_eq, seqCons_succ] at hj_ne
        exact right_ne_zero_of_mul hj_ne
      have hk0 : ∀ k < m, δ k = 0 := by
        intro k hkm
        have hlt : k + 1 < Nat.find hex := by omega
        have hmin := Nat.find_min hex (m := k + 1) hlt
        push Not at hmin
        have hk_zero : seqCons 1 (fun n ↦ rotUnit θ * δ n) (k + 1) = 0 :=
          hmin (Nat.zero_lt_succ k)
        rw [seqCons_succ] at hk_zero
        exact (mul_eq_zero.mp hk_zero).resolve_left hrot_ne_zero
      have hm1 : δ m = 1 := hfirst m hk0 hm_ne
      rw [hj_eq, seqCons_zero, seqCons_succ, hm1, mul_one] at heq
      exact hrot_ne_one heq.symm
  · rfl
  · rfl

/-- When `HasFirstNonzeroOne δ`, prepending `1` to `δ` produces initial `binaryStaticSeq` value
`1`. -/
theorem binaryStaticSeq_seqCons_one_of_hasFirstNonzeroOne {δ : ℕ → ℂ}
    (hfirst : HasFirstNonzeroOne δ) :
    binaryStaticSeq (seqCons 1 δ) 0 = 1 := by
  classical
  obtain ⟨⟨m, hm⟩, h1⟩ := hfirst
  have hex : ∃ j > 0, seqCons 1 δ j ≠ 0 := ⟨m + 1, Nat.zero_lt_succ m, hm⟩
  rw [binaryStaticSeq_def, dite_eq_left hex]
  obtain ⟨hj_pos, hj_ne⟩ := Nat.find_spec hex
  cases hj_eq : Nat.find hex with
  | zero => omega
  | succ m' =>
    have hm'_ne : δ m' ≠ 0 := by simpa [hj_eq] using hj_ne
    have hk0 : ∀ k < m', δ k = 0 := by
      intro k hkm
      have hlt : k + 1 < Nat.find hex := by omega
      have hmin := Nat.find_min hex (m := k + 1) hlt
      push Not at hmin
      simpa using hmin (Nat.zero_lt_succ k)
    have hm'1 : δ m' = 1 := h1 m' hk0 hm'_ne
    simp [hm'1]

/-- Worked Binary Static Sequence example following Definition 3.2: for any sequence beginning
$(1, 0, 1, i, i, -1, \dots)$, the initial five values of $b_\Sigma$ are $(1, 0, 0, 1, 0)$. -/
theorem binaryStaticSeq_example_segment {δ : ℕ → ℂ}
    (h0 : δ 0 = 1) (h1 : δ 1 = 0) (h2 : δ 2 = 1)
    (h3 : δ 3 = Complex.I) (h4 : δ 4 = Complex.I) (h5 : δ 5 = -1) :
    binaryStaticSeq δ 0 = 1 ∧
      binaryStaticSeq δ 1 = 0 ∧
      binaryStaticSeq δ 2 = 0 ∧
      binaryStaticSeq δ 3 = 1 ∧
      binaryStaticSeq δ 4 = 0 := by
  have hadj02 : IsAdjacentNonzero δ 0 2 := by
    refine ⟨by omega, by simp [h0], by simp [h2], fun k hk0 hk2 ↦ ?_⟩
    have : k = 1 := by omega
    rw [this, h1]
  have hadj23 : IsAdjacentNonzero δ 2 3 :=
    ⟨by omega, by simp [h2], by simp [h3, Complex.I_ne_zero], fun k hk2 hk3 ↦ by omega⟩
  have hadj34 : IsAdjacentNonzero δ 3 4 :=
    ⟨by omega, by simp [h3, Complex.I_ne_zero], by simp [h4, Complex.I_ne_zero],
      fun k hk3 hk4 ↦ by omega⟩
  have hadj45 : IsAdjacentNonzero δ 4 5 :=
    ⟨by omega, by simp [h4, Complex.I_ne_zero], by simp [h5], fun k hk4 hk5 ↦ by omega⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (binaryStaticSeq_eq_one_iff_of_isAdjacentNonzero hadj02).mpr (h0.trans h2.symm)
  · exact binaryStaticSeq_eq_zero_of_eq_zero h1
  · by_contra hne
    have hb1 : binaryStaticSeq δ 2 = 1 := by
      rcases binaryStaticSeq_eq_zero_or_one δ 2 with h0' | h1' <;> omega
    have h1I : (1 : ℂ) = Complex.I :=
      h2.symm.trans (((binaryStaticSeq_eq_one_iff_of_isAdjacentNonzero hadj23).mp hb1).trans h3)
    simpa using congrArg Complex.re h1I
  · exact (binaryStaticSeq_eq_one_iff_of_isAdjacentNonzero hadj34).mpr (h3.trans h4.symm)
  · by_contra hne
    have hb1 : binaryStaticSeq δ 4 = 1 := by
      rcases binaryStaticSeq_eq_zero_or_one δ 4 with h0' | h1' <;> omega
    have hIm1 : Complex.I = (-1 : ℂ) :=
      h4.symm.trans (((binaryStaticSeq_eq_one_iff_of_isAdjacentNonzero hadj45).mp hb1).trans h5)
    simpa using congrArg Complex.re hIm1

/-! ### Terdragon Series, Sets $T_{\alpha,\beta,\theta}$ and $T_{1,\alpha,\beta,\theta}$, and IFS -/

/-- The Terdragon series evaluation
$\sum_{n=1}^{\infty} \delta_n \alpha^n (\beta/\alpha)^{b_\Sigma(n)}$ in 0-indexed coordinates. -/
noncomputable def terdragonSeries (α β : ℂ) (δ : ℕ → ℂ) : ℂ :=
  ∑' n : ℕ, δ n * α ^ (n + 1) * (β / α) ^ binaryStaticSeq δ n

/-- Definitional unfolding of `terdragonSeries`. -/
theorem terdragonSeries_def (α β : ℂ) (δ : ℕ → ℂ) :
    terdragonSeries α β δ =
      ∑' n : ℕ, δ n * α ^ (n + 1) * (β / α) ^ binaryStaticSeq δ n :=
  rfl

/-- Termwise norm domination of `terdragonSeries α β δ` by `(max ‖α‖ ‖β‖) ^ (n + 1)` whenever
`‖δ n‖ ≤ 1`. -/
theorem norm_terdragonTerm_le {α β : ℂ} {δ : ℕ → ℂ} (hδ : ∀ n, ‖δ n‖ ≤ 1) (n : ℕ) :
    ‖δ n * α ^ (n + 1) * (β / α) ^ binaryStaticSeq δ n‖ ≤ (max ‖α‖ ‖β‖) ^ (n + 1) := by
  let r : ℝ := max ‖α‖ ‖β‖
  have hr_nonneg : 0 ≤ r := le_max_of_le_left (norm_nonneg α)
  by_cases hα0 : α = 0
  · simp [hα0]
  · rcases binaryStaticSeq_eq_zero_or_one δ n with hb0 | hb1
    · rw [hb0, pow_zero, mul_one, norm_mul, norm_pow]
      calc ‖δ n‖ * ‖α‖ ^ (n + 1)
          ≤ 1 * r ^ (n + 1) :=
            mul_le_mul (hδ n) (pow_le_pow_left₀ (norm_nonneg α) (le_max_left _ _) _)
              (pow_nonneg (norm_nonneg α) _) zero_le_one
        _ = r ^ (n + 1) := one_mul _
    · rw [hb1, pow_one, pow_succ', mul_comm α (α ^ n), mul_assoc (δ n), mul_assoc (α ^ n),
        mul_div_cancel₀ _ hα0, ← mul_assoc, norm_mul, norm_mul, norm_pow]
      calc ‖δ n‖ * ‖α‖ ^ n * ‖β‖
          ≤ 1 * r ^ n * r :=
            mul_le_mul
              (mul_le_mul (hδ n) (pow_le_pow_left₀ (norm_nonneg α) (le_max_left _ _) _)
                (pow_nonneg (norm_nonneg α) _) zero_le_one)
              (le_max_right _ _) (norm_nonneg β)
              (mul_nonneg zero_le_one (pow_nonneg hr_nonneg _))
        _ = r ^ (n + 1) := by rw [one_mul, ← pow_succ]

/-- Norm-summability of `terdragonSeries α β δ` when `‖α‖ < 1`, `‖β‖ < 1`, and `‖δ n‖ ≤ 1`. -/
theorem summable_norm_terdragonSeries {α β : ℂ} (hα : ‖α‖ < 1) (hβ : ‖β‖ < 1)
    {δ : ℕ → ℂ} (hδ : ∀ n, ‖δ n‖ ≤ 1) :
    Summable fun n : ℕ ↦ ‖δ n * α ^ (n + 1) * (β / α) ^ binaryStaticSeq δ n‖ := by
  let r : ℝ := max ‖α‖ ‖β‖
  have hr_nonneg : 0 ≤ r := le_max_of_le_left (norm_nonneg α)
  have hr_lt_one : r < 1 := max_lt hα hβ
  have hgeom : Summable fun n : ℕ ↦ r ^ (n + 1) :=
    (summable_geometric_of_lt_one hr_nonneg hr_lt_one).comp_injective (add_left_injective 1)
  exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (norm_terdragonTerm_le hδ) hgeom

/-- Summability of `terdragonSeries α β δ` in `ℂ` when `‖α‖ < 1`, `‖β‖ < 1`, and `‖δ n‖ ≤ 1`. -/
theorem summable_terdragonSeries {α β : ℂ} (hα : ‖α‖ < 1) (hβ : ‖β‖ < 1)
    {δ : ℕ → ℂ} (hδ : ∀ n, ‖δ n‖ ≤ 1) :
    Summable fun n : ℕ ↦ δ n * α ^ (n + 1) * (β / α) ^ binaryStaticSeq δ n :=
  (summable_norm_terdragonSeries hα hβ hδ).of_norm

/-- Evaluating `terdragonSeries` on the zero sequence yields `0`. -/
@[simp]
theorem terdragonSeries_zero (α β : ℂ) : terdragonSeries α β 0 = 0 := by
  simp [terdragonSeries_def]

/-- Scaling `δ` by a nonzero constant `c` scales `terdragonSeries α β δ` by `c`. -/
theorem terdragonSeries_const_mul {c : ℂ} (hc : c ≠ 0) (α β : ℂ) (δ : ℕ → ℂ) :
    terdragonSeries α β (fun n ↦ c * δ n) = c * terdragonSeries α β δ := by
  simp only [terdragonSeries_def, binaryStaticSeq_const_mul hc, mul_assoc, tsum_mul_left]

/-- Splitting off the `n = 0` term of `terdragonSeries α β δ` relates it to `seqTail δ`. -/
theorem terdragonSeries_eq_add_tail {α β : ℂ} (hα : ‖α‖ < 1) (hβ : ‖β‖ < 1)
    {δ : ℕ → ℂ} (hδ : ∀ n, ‖δ n‖ ≤ 1) :
    terdragonSeries α β δ =
      δ 0 * α * (β / α) ^ binaryStaticSeq δ 0 + α * terdragonSeries α β (seqTail δ) := by
  have hsum := summable_terdragonSeries hα hβ hδ
  rw [terdragonSeries_def, hsum.tsum_eq_zero_add]
  simp only [zero_add, pow_one, binaryStaticSeq_seqTail, seqTail_apply, terdragonSeries_def]
  congr 1
  rw [← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  rw [pow_succ']
  ring

/-- The full Terdragon series set $T_{\alpha,\beta,\theta}$ over all sequences in $W^3_\theta$. -/
noncomputable def terdragonFullSet (α β : ℂ) (θ : ℝ) : Set ℂ :=
  {z | ∃ δ ∈ ternaryRevolvingSet θ, terdragonSeries α β δ = z}

/-- Definitional unfolding of `terdragonFullSet`. -/
theorem terdragonFullSet_def (α β : ℂ) (θ : ℝ) :
    terdragonFullSet α β θ = {z | ∃ δ ∈ ternaryRevolvingSet θ, terdragonSeries α β δ = z} :=
  rfl

/-- Membership characterization for `terdragonFullSet α β θ`. -/
@[simp, grind =]
theorem mem_terdragonFullSet_iff {α β : ℂ} {θ : ℝ} {z : ℂ} :
    z ∈ terdragonFullSet α β θ ↔ ∃ δ ∈ ternaryRevolvingSet θ, terdragonSeries α β δ = z :=
  Iff.rfl

/-- The normalized Terdragon series set $T_{1,\alpha,\beta,\theta}$ restricted to sequences in
$W^3_\theta$ whose first nonzero entry equals `1` (`HasFirstNonzeroOne`). -/
noncomputable def terdragonNormalizedSet (α β : ℂ) (θ : ℝ) : Set ℂ :=
  {z | ∃ δ ∈ ternaryRevolvingSet θ, HasFirstNonzeroOne δ ∧ terdragonSeries α β δ = z}

/-- Definitional unfolding of `terdragonNormalizedSet`. -/
theorem terdragonNormalizedSet_def (α β : ℂ) (θ : ℝ) :
    terdragonNormalizedSet α β θ =
      {z | ∃ δ ∈ ternaryRevolvingSet θ, HasFirstNonzeroOne δ ∧ terdragonSeries α β δ = z} :=
  rfl

/-- Membership characterization for `terdragonNormalizedSet α β θ`. -/
@[simp, grind =]
theorem mem_terdragonNormalizedSet_iff {α β : ℂ} {θ : ℝ} {z : ℂ} :
    z ∈ terdragonNormalizedSet α β θ ↔
      ∃ δ ∈ ternaryRevolvingSet θ, HasFirstNonzeroOne δ ∧ terdragonSeries α β δ = z :=
  Iff.rfl

/-- The zero-inclusive normalized Terdragon series set $T_{1,\alpha,\beta,\theta}^{(0)}$ over
sequences in $W^3_\theta$ satisfying the vacuous normalization `IsFirstNonzeroOne` (which includes
the identically zero sequence $\delta = 0$). -/
noncomputable def terdragonNormalizedZeroSet (α β : ℂ) (θ : ℝ) : Set ℂ :=
  {z | ∃ δ ∈ ternaryRevolvingSet θ, IsFirstNonzeroOne δ ∧ terdragonSeries α β δ = z}

/-- Definitional unfolding of `terdragonNormalizedZeroSet`. -/
theorem terdragonNormalizedZeroSet_def (α β : ℂ) (θ : ℝ) :
    terdragonNormalizedZeroSet α β θ =
      {z | ∃ δ ∈ ternaryRevolvingSet θ, IsFirstNonzeroOne δ ∧ terdragonSeries α β δ = z} :=
  rfl

/-- Membership characterization for `terdragonNormalizedZeroSet α β θ`. -/
@[simp, grind =]
theorem mem_terdragonNormalizedZeroSet_iff {α β : ℂ} {θ : ℝ} {z : ℂ} :
    z ∈ terdragonNormalizedZeroSet α β θ ↔
      ∃ δ ∈ ternaryRevolvingSet θ, IsFirstNonzeroOne δ ∧ terdragonSeries α β δ = z :=
  Iff.rfl

/-- Under `IsFirstNonzeroOne`, the normalized Terdragon set differs from `terdragonNormalizedSet`
solely by adjoining `0` (coming from $\delta = 0$). -/
theorem terdragonNormalizedZeroSet_eq_insert_zero (α β : ℂ) (θ : ℝ) :
    terdragonNormalizedZeroSet α β θ = insert 0 (terdragonNormalizedSet α β θ) := by
  ext z
  simp only [mem_terdragonNormalizedZeroSet_iff, mem_ternaryRevolvingSet_iff,
    Set.mem_insert_iff, mem_terdragonNormalizedSet_iff, hasFirstNonzeroOne_iff]
  constructor
  · rintro ⟨δ, htrc, hfirst, rfl⟩
    by_cases hex : ∃ n, δ n ≠ 0
    · exact Or.inr ⟨δ, htrc, ⟨hex, hfirst⟩, rfl⟩
    · left
      have hδ0 : δ = 0 := by
        ext n
        exact not_not.mp fun hn ↦ hex ⟨n, hn⟩
      simp [hδ0]
  · rintro (rfl | ⟨δ, htrc, ⟨_, hfirst⟩, rfl⟩)
    · exact ⟨0, satisfiesTRC_zero θ, isFirstNonzeroOne_zero, terdragonSeries_zero α β⟩
    · exact ⟨δ, htrc, hfirst, rfl⟩

/-- `terdragonNormalizedSet α β θ` is contained in `terdragonNormalizedZeroSet α β θ`. -/
theorem terdragonNormalizedSet_subset_terdragonNormalizedZeroSet (α β : ℂ) (θ : ℝ) :
    terdragonNormalizedSet α β θ ⊆ terdragonNormalizedZeroSet α β θ := by
  rw [terdragonNormalizedZeroSet_eq_insert_zero]
  exact Set.subset_insert 0 _

/-- The three-branch affine iterated function system `\eqref{eq:IFS3}` / `\eqref{eq: IFS-T}`:
$\Psi_1(z) = \alpha z$, $\Psi_2(z) = (\alpha e^{i\theta}) z + \alpha$, and
$\Psi_3(z) = \alpha z + \beta$. -/
noncomputable def terdragonIFS (α β : ℂ) (θ : ℝ) : Fin 3 → ℂ → ℂ
  | 0 => fun z ↦ α * z
  | 1 => fun z ↦ (α * rotUnit θ) * z + α
  | 2 => fun z ↦ α * z + β

/-- Definitional unfolding of `terdragonIFS`. -/
theorem terdragonIFS_def (α β : ℂ) (θ : ℝ) (i : Fin 3) :
    terdragonIFS α β θ i = match i with
      | 0 => fun z ↦ α * z
      | 1 => fun z ↦ (α * rotUnit θ) * z + α
      | 2 => fun z ↦ α * z + β := by
  fin_cases i <;> rfl

/-- Branch `0` of `terdragonIFS` is $\Psi_1(z) = \alpha z$. -/
@[simp, grind =]
theorem terdragonIFS_zero (α β : ℂ) (θ : ℝ) (z : ℂ) :
    terdragonIFS α β θ 0 z = α * z :=
  rfl

/-- Branch `1` of `terdragonIFS` is $\Psi_2(z) = (\alpha e^{i\theta}) z + \alpha$. -/
@[simp, grind =]
theorem terdragonIFS_one (α β : ℂ) (θ : ℝ) (z : ℂ) :
    terdragonIFS α β θ 1 z = (α * rotUnit θ) * z + α :=
  rfl

/-- Branch `2` of `terdragonIFS` is $\Psi_3(z) = \alpha z + \beta$. -/
@[simp, grind =]
theorem terdragonIFS_two (α β : ℂ) (θ : ℝ) (z : ℂ) :
    terdragonIFS α β θ 2 z = α * z + β :=
  rfl

/-- For `α ≠ 0` and `‖α‖ < 1`, each branch of `terdragonIFS α β θ` is a contracting similarity on
`ℂ` with ratio `‖α‖`. -/
theorem terdragonIFS_isContractingSimilarity {α : ℂ} (hα0 : α ≠ 0) (hα1 : ‖α‖ < 1)
    (β : ℂ) (θ : ℝ) (i : Fin 3) :
    IsContractingSimilarity ‖α‖ (terdragonIFS α β θ i) := by
  fin_cases i
  · dsimp only [terdragonIFS]
    simpa using isContractingSimilarity_mul_add_complex hα0 hα1 0
  · dsimp only [terdragonIFS]
    have hrot : α * rotUnit θ ≠ 0 := mul_ne_zero hα0 (rotUnit_ne_zero θ)
    have hnorm : ‖α * rotUnit θ‖ = ‖α‖ := by simp
    simpa [hnorm] using
      isContractingSimilarity_mul_add_complex hrot (hnorm.symm ▸ hα1) α
  · exact isContractingSimilarity_mul_add_complex hα0 hα1 β

/-- Whenever `‖α‖ < 1`, `terdragonIFS α β θ` is hyperbolic with contraction factor
`Real.toNNReal ‖α‖`. -/
theorem terdragonIFS_isHyperbolicIFSWith {α : ℂ} (hα : ‖α‖ < 1) (β : ℂ) (θ : ℝ) :
    IsHyperbolicIFSWith (Real.toNNReal ‖α‖) (terdragonIFS α β θ) := by
  refine ⟨Real.toNNReal_lt_one.mpr hα, fun i ↦ ?_⟩
  fin_cases i
  · dsimp only [terdragonIFS]
    simpa using lipschitzWith_mul_add_complex α 0
  · dsimp only [terdragonIFS]
    have hnorm : ‖α * rotUnit θ‖ = ‖α‖ := by simp
    simpa [hnorm] using lipschitzWith_mul_add_complex (α * rotUnit θ) α
  · exact lipschitzWith_mul_add_complex α β

/-- Whenever `‖α‖ < 1`, `terdragonIFS α β θ` is a hyperbolic iterated function system on `ℂ`. -/
theorem terdragonIFS_isHyperbolicIFS {α : ℂ} (hα : ‖α‖ < 1) (β : ℂ) (θ : ℝ) :
    IsHyperbolicIFS (terdragonIFS α β θ) :=
  (terdragonIFS_isHyperbolicIFSWith hα β θ).isHyperbolicIFS

end Papers.arxiv_2106_10549
