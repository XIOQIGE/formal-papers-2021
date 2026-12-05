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
# Signed Revolving Sequences and Anti-Holomorphic Dragon Attractors

This module formalizes Section 2 of Tobey Mathis and Kiko Kawamura, *Revolving sequences and
Terdragon* (`arXiv:2106.10549v1`, `6-19-Revolving_Terdragon.tex`).

Under Lean's $0$-based sequence indexing, entry $\delta_n$ corresponds to the paper's $1$-based
entry $\delta_{n+1}$, so $n + 1$ is odd if and only if `Even n`. A sequence
$\delta : \mathbb{N} \to \mathbb{C}$ satisfies the *Signed Revolving Condition* (`SatisfiesSRC`)
with angle $\theta$ if all entries lie in $\Delta_\theta$ and consecutive nonzero entries
$\delta_n, \delta_m$ ($n < m$) satisfy $\delta_m = e^{+i\theta} \delta_n$ when `Even n` and
$\delta_m = e^{-i\theta} \delta_n$ when `¬ Even n`.

## Main declarations

* `SatisfiesSRC`, `signedRevolvingSet`, `satisfiesSRC_iff_findGreatest`,
  `isClosed_satisfiesSRC_subtype`: the Signed Revolving Condition, the sequence space
  $W^\pm_\theta$, equivalence with the `Nat.findGreatest` transition rule, and product-topology
  closedness when $|\theta| = 2\pi q / p$ ($p > 0$).
* `satisfiesSRC_conj_seqTail`, `satisfiesSRC_seqCons_zero_conj_iff`,
  `satisfiesSRC_seqCons_one_rotUnit_conj_iff`, `satisfiesSRC_rotUnit_zpow_mul`,
  `exists_rotUnit_pow_mul_isFirstNonzeroOne_of_satisfiesSRC`: shift-conjugation, prepending, and
  cyclic rotation factorization on $W^\pm_\theta$.
* `kawamuraAllenIFS2`, `signedHeighwayIFS`: the anti-holomorphic two-map iterated function systems
  $\psi_1(z) = \alpha \overline{z}$, $\psi_2(z) = (\alpha e^{i\theta})\overline{z} + \alpha$ and
  $\phi_1(z) = \alpha \overline{z}$, $\phi_2(z) = (\alpha e^{i\theta})\overline{z} + 1$.
* `altConjProdZero`, `altConjProd`, `kawamuraAllenSeries2`, `signedHeighwaySeries`,
  `kawamuraAllenSet2`, `signedHeighwayNormalizedSet`, `genKawamuraAllenSet2`,
  `genSignedHeighwaySet`: alternating conjugate products $\prod_{j=1}^n \eta_j$ and parametric
  attractor sets $X^2_{1,\alpha,\theta}$, $H^2_{1,\alpha,\theta}$, $X^2_{\alpha,\theta}$, and
  $H^2_{\alpha,\theta}$.
* `kawamuraAllenAttractor2_eq`, `signedHeighwayAttractor_eq`,
  `signedHeighwayNormalizedSet_eq_div_image`: Kawamura–Allen Theorem 2 identifying the attractor of
  `kawamuraAllenIFS2` with $X^2_{1,\alpha,\theta}$, and Proposition 2.3 identifying the attractor of
  `signedHeighwayIFS` with $H^2_{1,\alpha,\theta} = X^2_{1,\overline{\alpha},\theta} /
  \overline{\alpha}$.
* `genSignedHeighwaySet_eq_iUnion`, `genKawamuraAllenSet2_eq_iUnion`, `figure3_attractors_eq`,
  `signedHeighwayNormalizedSet_figure3_ne_div_alpha`,
  `signedHeighwayAttractor_figure3_ne_div_alpha`, `genSignedHeighwaySet_figure3_ne_div_alpha`:
  cyclic decompositions and concrete non-vacuity and separation at
  $(\alpha, \theta) = (1/2 + (\sqrt{3}/6)i, \pi/6)$.

## Source correspondence

* `6-19-Revolving_Terdragon.tex`:
  * Section 2, Definition 2.1 (`\label{def:SRC}`, lines 235–250): `SatisfiesSRC`,
    `signedRevolvingSet`, `satisfiesSRC_iff_findGreatest`.
  * Section 2, Theorem 2.2 (`\label{th:main2}`,
    lines 252–278): `kawamuraAllenIFS2`, `altConjProd`, `kawamuraAllenSeries2`,
    `kawamuraAllenSet2`, `kawamuraAllenAttractor2_eq`.
  * Section 2, Remark 2.3 and Figure 3 (lines 280–300): `genSignedHeighwaySet`,
    `genKawamuraAllenSet2`, `genSignedHeighwaySet_eq_iUnion`, `genKawamuraAllenSet2_eq_iUnion`,
    `figure3Alpha`, `figure3Theta`, `figure3_attractors_eq`,
    `genSignedHeighwaySet_figure3_ne_div_alpha`.
  * Section 2, Proposition 2.3 (`\label{alpha-bar}`, lines 302–348) and Remark
    (lines 350–353): `signedHeighwayIFS`, `altConjProdZero`, `signedHeighwaySeries`,
    `signedHeighwayNormalizedSet`, `signedHeighwayNormalizedSet_eq_div_image`,
    `signedHeighwayAttractor_eq`, `signedHeighwayNormalizedSet_figure3_ne_div_alpha`,
    `signedHeighwayAttractor_figure3_ne_div_alpha`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2106_10549

open Dynamics

/-! ### Signed Revolving Condition (`SRC`) and the sequence space $W^\pm_\theta$ -/

/-- A sequence `δ : ℕ → ℂ` satisfies the Signed Revolving Condition (`SRC`) with angle `θ` if all
entries lie in `revolvingAlphabet θ` and consecutive nonzero entries `δ n, δ m` (`n < m`) satisfy
`δ m = e^{+iθ} δ n` when `Even n` (`1`-based index `n + 1` odd) and `δ m = e^{-iθ} δ n` when
`¬ Even n` (`1`-based index `n + 1` even). -/
@[expose] def SatisfiesSRC (θ : ℝ) (δ : ℕ → ℂ) : Prop :=
  (∀ n, δ n ∈ revolvingAlphabet θ) ∧
    ∀ n m, IsAdjacentNonzero δ n m →
      δ m = (if Even n then rotUnit θ else rotUnit (-θ)) * δ n

/-- Definitional unfolding of `SatisfiesSRC`. -/
theorem satisfiesSRC_def (θ : ℝ) (δ : ℕ → ℂ) :
    SatisfiesSRC θ δ =
      ((∀ n, δ n ∈ revolvingAlphabet θ) ∧
        ∀ n m, IsAdjacentNonzero δ n m →
          δ m = (if Even n then rotUnit θ else rotUnit (-θ)) * δ n) :=
  rfl

/-- Logical characterization of `SatisfiesSRC θ δ`. -/
@[simp, grind =]
theorem satisfiesSRC_iff {θ : ℝ} {δ : ℕ → ℂ} :
    SatisfiesSRC θ δ ↔
      (∀ n, δ n ∈ revolvingAlphabet θ) ∧
        ∀ n m, IsAdjacentNonzero δ n m →
          δ m = (if Even n then rotUnit θ else rotUnit (-θ)) * δ n :=
  Iff.rfl

/-- The set $W^\pm_\theta$ of all sequences in $\mathbb{N} \to \mathbb{C}$ satisfying the Signed
Revolving Condition with parameter $\theta$. -/
@[expose] def signedRevolvingSet (θ : ℝ) : Set (ℕ → ℂ) :=
  {δ | SatisfiesSRC θ δ}

/-- Definitional unfolding of `signedRevolvingSet`. -/
theorem signedRevolvingSet_def (θ : ℝ) : signedRevolvingSet θ = {δ | SatisfiesSRC θ δ} :=
  rfl

/-- Membership characterization for `signedRevolvingSet θ`. -/
@[simp, grind =]
theorem mem_signedRevolvingSet_iff {θ : ℝ} {δ : ℕ → ℂ} :
    δ ∈ signedRevolvingSet θ ↔ SatisfiesSRC θ δ :=
  Iff.rfl

/-- Every entry of a sequence satisfying `SatisfiesSRC θ` has norm at most `1`. -/
theorem norm_le_one_of_satisfiesSRC {θ : ℝ} {δ : ℕ → ℂ} (h : SatisfiesSRC θ δ) (n : ℕ) :
    ‖δ n‖ ≤ 1 :=
  norm_le_one_of_mem_revolvingAlphabet (h.1 n)

/-- The identically zero sequence satisfies `SatisfiesSRC θ`. -/
theorem satisfiesSRC_zero (θ : ℝ) : SatisfiesSRC θ 0 :=
  ⟨fun _ ↦ zero_mem_revolvingAlphabet θ, fun _ _ h ↦ absurd rfl h.2.1⟩

/-- Step-by-step characterization of `SatisfiesSRC θ δ` via `Nat.findGreatest` (Definition 2.1). -/
theorem satisfiesSRC_iff_findGreatest {θ : ℝ} {δ : ℕ → ℂ} :
    SatisfiesSRC θ δ ↔
      (∀ n, δ n ∈ revolvingAlphabet θ) ∧
        ∀ k : ℕ, (∃ j ≤ k, δ j ≠ 0) →
          let j₀ := Nat.findGreatest (fun j ↦ δ j ≠ 0) k
          δ (k + 1) = 0 ∨
            δ (k + 1) = (if Even j₀ then rotUnit θ else rotUnit (-θ)) * δ j₀ := by
  rw [satisfiesSRC_iff]
  exact and_congr_right'
    (forall_isAdjacentNonzero_iff_findGreatest
      (R := fun n x y ↦ y = (if Even n then rotUnit θ else rotUnit (-θ)) * x))

/-- When $|\theta| = 2\pi q / p$ with $p > 0$, the set of sequences in
`ℕ → revolvingAlphabet θ` satisfying `SatisfiesSRC θ` is closed in the product topology. -/
theorem isClosed_satisfiesSRC_subtype {θ : ℝ} {p q : ℕ} (hp : 0 < p)
    (hθ : |θ| = 2 * Real.pi * (q : ℝ) / (p : ℝ)) :
    IsClosed {x : ℕ → revolvingAlphabet θ | SatisfiesSRC θ (fun i ↦ (x i : ℂ))} := by
  have heq :
      {x : ℕ → revolvingAlphabet θ | SatisfiesSRC θ (fun i ↦ (x i : ℂ))} =
        {x : ℕ → revolvingAlphabet θ |
          ∀ n m, IsAdjacentNonzero (fun i ↦ (x i : ℂ)) n m →
            (x m : ℂ) = (if Even n then rotUnit θ else rotUnit (-θ)) * (x n : ℂ)} := by
    ext x
    simp [satisfiesSRC_iff]
  rw [heq]
  exact isClosed_adjacentRule_subtype (finite_revolvingAlphabet hp hθ)
    (fun n a b ↦ b = (if Even n then rotUnit θ else rotUnit (-θ)) * a)

private lemma star_ite_rotUnit_succ (θ : ℝ) (n : ℕ) :
    starRingEnd ℂ (if Even (n + 1) then rotUnit θ else rotUnit (-θ)) =
      if Even n then rotUnit θ else rotUnit (-θ) := by
  by_cases hn : Even n
  · have hn1 : ¬ Even (n + 1) := by simpa [Nat.even_add_one] using hn
    simp [hn, hn1, star_rotUnit]
  · have hn1 : Even (n + 1) := by simpa [Nat.even_add_one] using hn
    simp [hn, hn1, star_rotUnit]

private lemma star_ite_rotUnit (θ : ℝ) (n : ℕ) :
    starRingEnd ℂ (if Even n then rotUnit θ else rotUnit (-θ)) =
      if Even (n + 1) then rotUnit θ else rotUnit (-θ) := by
  simpa [starRingEnd_self_apply] using (congrArg (starRingEnd ℂ) (star_ite_rotUnit_succ θ n)).symm

/-- Pointwise conjugation of `seqTail δ` preserves `SatisfiesSRC θ`. -/
theorem satisfiesSRC_conj_seqTail {θ : ℝ} {δ : ℕ → ℂ} (h : SatisfiesSRC θ δ) :
    SatisfiesSRC θ (fun n ↦ starRingEnd ℂ (seqTail δ n)) := by
  refine ⟨fun n ↦ conj_mem_revolvingAlphabet (h.1 (n + 1)), fun n m hadj ↦ ?_⟩
  have hadj' : IsAdjacentNonzero δ (n + 1) (m + 1) :=
    isAdjacentNonzero_seqTail_iff.mp (isAdjacentNonzero_conj_iff.mp hadj)
  dsimp only [seqTail_apply]
  rw [h.2 (n + 1) (m + 1) hadj', map_mul, star_ite_rotUnit_succ]

/-- Prepending `0` to the pointwise complex conjugate of `δ` preserves `SatisfiesSRC θ`. -/
theorem satisfiesSRC_seqCons_zero_conj_iff {θ : ℝ} {δ : ℕ → ℂ} :
    SatisfiesSRC θ (seqCons 0 (fun n ↦ starRingEnd ℂ (δ n))) ↔ SatisfiesSRC θ δ := by
  constructor
  · intro h
    have htail := satisfiesSRC_conj_seqTail h
    simpa [seqTail_seqCons] using htail
  · intro h
    refine ⟨?_, ?_⟩
    · rintro (_ | n)
      · exact zero_mem_revolvingAlphabet θ
      · exact conj_mem_revolvingAlphabet (h.1 n)
    · intro n m hadj
      rcases isAdjacentNonzero_seqCons_zero_iff.mp hadj with ⟨n', m', rfl, rfl, hadj'⟩
      have hadj'' : IsAdjacentNonzero δ n' m' := isAdjacentNonzero_conj_iff.mp hadj'
      simp only [seqCons_succ]
      rw [h.2 n' m' hadj'', map_mul, star_ite_rotUnit]

/-- Prepending `1` to `n ↦ e^{i\theta} \overline{\delta_n}` yields a normalized `SRC` sequence if
and only if `δ` itself is a normalized `SRC` sequence. -/
theorem satisfiesSRC_seqCons_one_rotUnit_conj_iff {θ : ℝ} {δ : ℕ → ℂ} :
    SatisfiesSRC θ (seqCons 1 (fun n ↦ rotUnit θ * starRingEnd ℂ (δ n))) ∧
        IsFirstNonzeroOne (seqCons 1 (fun n ↦ rotUnit θ * starRingEnd ℂ (δ n))) ↔
      SatisfiesSRC θ δ ∧ IsFirstNonzeroOne δ := by
  have hrot : rotUnit θ ≠ 0 := rotUnit_ne_zero θ
  constructor
  · rintro ⟨hsrc, _⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro n
      have hmem : rotUnit θ * starRingEnd ℂ (δ n) ∈ revolvingAlphabet θ := hsrc.1 (n + 1)
      have hconj : starRingEnd ℂ (δ n) ∈ revolvingAlphabet θ := by
        simpa [← mul_assoc] using rotUnit_neg_mul_mem_revolvingAlphabet hmem
      simpa using conj_mem_revolvingAlphabet hconj
    · intro n m hadj
      have hadj_conj : IsAdjacentNonzero (fun i ↦ starRingEnd ℂ (δ i)) n m :=
        isAdjacentNonzero_conj_iff.mpr hadj
      have hadj_mul : IsAdjacentNonzero (fun i ↦ rotUnit θ * starRingEnd ℂ (δ i)) n m :=
        (isAdjacentNonzero_const_mul_iff hrot).mpr hadj_conj
      have hadj_cons :
          IsAdjacentNonzero
            (seqCons 1 (fun i ↦ rotUnit θ * starRingEnd ℂ (δ i))) (n + 1) (m + 1) :=
        (isAdjacentNonzero_seqCons_succ_succ_iff 1).mpr hadj_mul
      have heq := hsrc.2 (n + 1) (m + 1) hadj_cons
      simp only [seqCons_succ] at heq
      have hcancel :
          starRingEnd ℂ (δ m) =
            (if Even (n + 1) then rotUnit θ else rotUnit (-θ)) * starRingEnd ℂ (δ n) := by
        apply mul_left_cancel₀ hrot
        calc rotUnit θ * starRingEnd ℂ (δ m)
            = (if Even (n + 1) then rotUnit θ else rotUnit (-θ)) *
                (rotUnit θ * starRingEnd ℂ (δ n)) := heq
          _ = rotUnit θ * ((if Even (n + 1) then rotUnit θ else rotUnit (-θ)) *
                starRingEnd ℂ (δ n)) := by ring
      have hconj_eq := congrArg (starRingEnd ℂ) hcancel
      rw [map_mul, star_ite_rotUnit_succ, starRingEnd_self_apply, starRingEnd_self_apply]
        at hconj_eq
      exact hconj_eq
    · intro m hk hm
      have hadj0 :
          IsAdjacentNonzero (seqCons 1 (fun i ↦ rotUnit θ * starRingEnd ℂ (δ i))) 0 (m + 1) :=
        (isAdjacentNonzero_seqCons_zero_succ_iff one_ne_zero).mpr
          ⟨mul_ne_zero hrot (star_ne_zero.mpr hm), fun k hkm ↦ by simp [hk k hkm]⟩
      have heq := hsrc.2 0 (m + 1) hadj0
      simp only [seqCons_succ, seqCons_zero, Even.zero, ite_true, mul_one] at heq
      have hstar1 : starRingEnd ℂ (δ m) = 1 :=
        mul_left_cancel₀ hrot (heq.trans (mul_one _).symm)
      simpa using congrArg (starRingEnd ℂ) hstar1
  · rintro ⟨hsrc, hfirst⟩
    refine ⟨⟨?_, ?_⟩, isFirstNonzeroOne_seqCons_one _⟩
    · rintro (_ | n)
      · exact one_mem_revolvingAlphabet θ
      · exact rotUnit_mul_mem_revolvingAlphabet (conj_mem_revolvingAlphabet (hsrc.1 n))
    · intro n m hadj
      rcases (isAdjacentNonzero_seqCons_of_ne_zero_iff one_ne_zero).mp hadj with
        ⟨rfl, m', rfl, hm_ne, hk0⟩ | ⟨n', m', rfl, rfl, hadj_mul⟩
      · have hm' : δ m' ≠ 0 := star_ne_zero.mp (right_ne_zero_of_mul hm_ne)
        have hk0' : ∀ k < m', δ k = 0 := fun k hkm ↦ by
          have h0 := (mul_eq_zero.mp (hk0 k hkm)).resolve_left hrot
          simpa using congrArg (starRingEnd ℂ) h0
        simp [hfirst m' hk0' hm']
      · have hadj_conj : IsAdjacentNonzero (fun i ↦ starRingEnd ℂ (δ i)) n' m' :=
          (isAdjacentNonzero_const_mul_iff hrot).mp hadj_mul
        have hadj' : IsAdjacentNonzero δ n' m' := isAdjacentNonzero_conj_iff.mp hadj_conj
        have hstep := congrArg (starRingEnd ℂ) (hsrc.2 n' m' hadj')
        rw [map_mul, star_ite_rotUnit] at hstep
        simp only [seqCons_succ]
        calc rotUnit θ * starRingEnd ℂ (δ m')
            = rotUnit θ * ((if Even (n' + 1) then rotUnit θ else rotUnit (-θ)) *
                starRingEnd ℂ (δ n')) := by rw [hstep]
          _ = (if Even (n' + 1) then rotUnit θ else rotUnit (-θ)) *
                (rotUnit θ * starRingEnd ℂ (δ n')) := by ring

/-- Scaling every entry of an `SRC` sequence by `(rotUnit θ) ^ k` preserves `SatisfiesSRC θ`. -/
theorem satisfiesSRC_rotUnit_zpow_mul {θ : ℝ} {δ : ℕ → ℂ} (k : ℤ) (h : SatisfiesSRC θ δ) :
    SatisfiesSRC θ (fun n ↦ rotUnit θ ^ k * δ n) := by
  have hne : rotUnit θ ^ k ≠ 0 := zpow_ne_zero k (rotUnit_ne_zero θ)
  refine ⟨fun n ↦ rotUnit_zpow_mul_mem_revolvingAlphabet k (h.1 n), fun n m hadj ↦ ?_⟩
  have hadj' : IsAdjacentNonzero δ n m := (isAdjacentNonzero_const_mul_iff hne).mp hadj
  dsimp only
  rw [h.2 n m hadj', mul_left_comm]

/-- Scaling every entry of an `SRC` sequence by `(rotUnit θ) ^ l` (`l : ℕ`) preserves
`SatisfiesSRC θ`. -/
theorem satisfiesSRC_rotUnit_pow_mul {θ : ℝ} {δ : ℕ → ℂ} (l : ℕ) (h : SatisfiesSRC θ δ) :
    SatisfiesSRC θ (fun n ↦ rotUnit θ ^ l * δ n) := by
  simpa using satisfiesSRC_rotUnit_zpow_mul (l : ℤ) h

/-- When $|\theta| = 2\pi q / p$ with $p > 0$, every sequence $\delta \in W^\pm_\theta$ factors as
$\delta_n = (e^{i\theta})^l \delta'_n$ for some $l < p$ and some $\delta' \in W^\pm_\theta$
satisfying `IsFirstNonzeroOne δ'`. -/
theorem exists_rotUnit_pow_mul_isFirstNonzeroOne_of_satisfiesSRC {θ : ℝ} {p q : ℕ} (hp : 0 < p)
    (hθ : |θ| = 2 * Real.pi * (q : ℝ) / (p : ℝ)) {δ : ℕ → ℂ}
    (hδ : δ ∈ signedRevolvingSet θ) :
    ∃ l < p, ∃ δ' ∈ signedRevolvingSet θ, IsFirstNonzeroOne δ' ∧
      δ = fun n ↦ rotUnit θ ^ l * δ' n := by
  by_cases hex : ∃ n : ℕ, δ n ≠ 0
  · let n₀ : ℕ := Nat.find hex
    have hn₀_ne : δ n₀ ≠ 0 := Nat.find_spec hex
    have hn₀_min : ∀ k < n₀, δ k = 0 := fun k hk ↦ not_not.mp (Nat.find_min hex hk)
    have hmem : δ n₀ ∈ revolvingAlphabet θ := hδ.1 n₀
    rw [revolvingAlphabet_eq_insert_image_Iio hp hθ] at hmem
    rcases hmem with h0 | ⟨l, hl_lt, hl_eq⟩
    · exact absurd h0 hn₀_ne
    · dsimp only at hl_eq
      rw [← rotUnit_pow] at hl_eq
      let δ' : ℕ → ℂ := fun n ↦ rotUnit θ ^ (-(l : ℤ)) * δ n
      have hne_inv : rotUnit θ ^ (-(l : ℤ)) ≠ 0 := zpow_ne_zero _ (rotUnit_ne_zero θ)
      refine ⟨l, hl_lt, δ', satisfiesSRC_rotUnit_zpow_mul (-(l : ℤ)) hδ, ?_, ?_⟩
      · intro m hkm hm_ne
        have hm_δ : δ m ≠ 0 := right_ne_zero_of_mul hm_ne
        have hle : n₀ ≤ m := Nat.find_min' hex hm_δ
        rcases hle.eq_or_lt with rfl | hlt
        · dsimp only [δ']
          rw [← hl_eq, ← zpow_natCast, ← zpow_add₀ (rotUnit_ne_zero θ), neg_add_cancel, zpow_zero]
        · have : δ n₀ = 0 := (mul_eq_zero.mp (hkm n₀ hlt)).resolve_left hne_inv
          exact absurd this hn₀_ne
      · ext n
        dsimp only [δ']
        rw [← mul_assoc, ← zpow_natCast, ← zpow_add₀ (rotUnit_ne_zero θ), add_neg_cancel,
          zpow_zero, one_mul]
  · refine ⟨0, hp, 0, satisfiesSRC_zero θ, isFirstNonzeroOne_zero, ?_⟩
    push Not at hex
    ext n
    simp [hex n]

/-! ### Anti-holomorphic iterated function systems `\eqref{eq:second case}` and `\eqref{eq:H2}` -/

/-- The anti-holomorphic two-map IFS `\eqref{eq:second case}` generating $X^2_{1,\alpha,\theta}$:
$\psi_1(z) = \alpha \overline{z}$ and $\psi_2(z) = (\alpha e^{i\theta})\overline{z} + \alpha$. -/
@[expose] noncomputable def kawamuraAllenIFS2 (α : ℂ) (θ : ℝ) : Fin 2 → ℂ → ℂ
  | ⟨0, _⟩ => fun z ↦ α * starRingEnd ℂ z
  | ⟨1, _⟩ => fun z ↦ (α * rotUnit θ) * starRingEnd ℂ z + α

/-- Definitional unfolding of `kawamuraAllenIFS2`. -/
theorem kawamuraAllenIFS2_def (α : ℂ) (θ : ℝ) :
    kawamuraAllenIFS2 α θ = fun i : Fin 2 ↦ match i with
      | ⟨0, _⟩ => fun z ↦ α * starRingEnd ℂ z
      | ⟨1, _⟩ => fun z ↦ (α * rotUnit θ) * starRingEnd ℂ z + α :=
  rfl

/-- Evaluation of the first branch of `kawamuraAllenIFS2`. -/
@[simp, grind =]
theorem kawamuraAllenIFS2_zero (α : ℂ) (θ : ℝ) (z : ℂ) :
    kawamuraAllenIFS2 α θ 0 z = α * starRingEnd ℂ z :=
  rfl

/-- Evaluation of the second branch of `kawamuraAllenIFS2`. -/
@[simp, grind =]
theorem kawamuraAllenIFS2_one (α : ℂ) (θ : ℝ) (z : ℂ) :
    kawamuraAllenIFS2 α θ 1 z = (α * rotUnit θ) * starRingEnd ℂ z + α :=
  rfl

/-- For `‖α‖ < 1`, `kawamuraAllenIFS2 α θ` is hyperbolic with contraction factor `‖α‖`. -/
theorem kawamuraAllenIFS2_isHyperbolicIFSWith {α : ℂ} (hα : ‖α‖ < 1) (θ : ℝ) :
    IsHyperbolicIFSWith (Real.toNNReal ‖α‖) (kawamuraAllenIFS2 α θ) := by
  refine ⟨Real.toNNReal_lt_one.mpr hα, fun i ↦ ?_⟩
  rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
  · have h0 : kawamuraAllenIFS2 α θ 0 = fun z ↦ α * starRingEnd ℂ z + 0 := by
      ext z; simp
    rw [h0]
    exact lipschitzWith_mul_conj_add_complex α 0
  · have h1 : kawamuraAllenIFS2 α θ 1 = fun z ↦ (α * rotUnit θ) * starRingEnd ℂ z + α := by
      ext z; simp
    have hnorm : Real.toNNReal ‖α * rotUnit θ‖ = Real.toNNReal ‖α‖ := by simp
    rw [h1, ← hnorm]
    exact lipschitzWith_mul_conj_add_complex (α * rotUnit θ) α

/-- For `‖α‖ < 1`, `kawamuraAllenIFS2 α θ` is a hyperbolic IFS. -/
theorem kawamuraAllenIFS2_isHyperbolicIFS {α : ℂ} (hα : ‖α‖ < 1) (θ : ℝ) :
    IsHyperbolicIFS (kawamuraAllenIFS2 α θ) :=
  (kawamuraAllenIFS2_isHyperbolicIFSWith hα θ).isHyperbolicIFS

/-- For `α ≠ 0` and `‖α‖ < 1`, each branch of `kawamuraAllenIFS2 α θ` is a contracting similarity
with ratio `‖α‖`. -/
theorem kawamuraAllenIFS2_isContractingSimilarity {α : ℂ} (hα0 : α ≠ 0) (hα : ‖α‖ < 1) (θ : ℝ)
    (i : Fin 2) :
    IsContractingSimilarity ‖α‖ (kawamuraAllenIFS2 α θ i) := by
  rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
  · simpa using isContractingSimilarity_mul_conj_add_complex hα0 hα 0
  · have hne : α * rotUnit θ ≠ 0 := mul_ne_zero hα0 (rotUnit_ne_zero θ)
    have hnorm : ‖α * rotUnit θ‖ = ‖α‖ := by simp
    simpa [hnorm] using isContractingSimilarity_mul_conj_add_complex hne (hnorm ▸ hα) α

/-- The anti-holomorphic two-map IFS `\eqref{eq:H2}` generating $H^2_{1,\alpha,\theta}$:
$\phi_1(z) = \alpha \overline{z}$ and $\phi_2(z) = (\alpha e^{i\theta})\overline{z} + 1$. -/
@[expose] noncomputable def signedHeighwayIFS (α : ℂ) (θ : ℝ) : Fin 2 → ℂ → ℂ
  | ⟨0, _⟩ => fun z ↦ α * starRingEnd ℂ z
  | ⟨1, _⟩ => fun z ↦ (α * rotUnit θ) * starRingEnd ℂ z + 1

/-- Definitional unfolding of `signedHeighwayIFS`. -/
theorem signedHeighwayIFS_def (α : ℂ) (θ : ℝ) :
    signedHeighwayIFS α θ = fun i : Fin 2 ↦ match i with
      | ⟨0, _⟩ => fun z ↦ α * starRingEnd ℂ z
      | ⟨1, _⟩ => fun z ↦ (α * rotUnit θ) * starRingEnd ℂ z + 1 :=
  rfl

/-- Evaluation of the first branch of `signedHeighwayIFS`. -/
@[simp, grind =]
theorem signedHeighwayIFS_zero (α : ℂ) (θ : ℝ) (z : ℂ) :
    signedHeighwayIFS α θ 0 z = α * starRingEnd ℂ z :=
  rfl

/-- Evaluation of the second branch of `signedHeighwayIFS`. -/
@[simp, grind =]
theorem signedHeighwayIFS_one (α : ℂ) (θ : ℝ) (z : ℂ) :
    signedHeighwayIFS α θ 1 z = (α * rotUnit θ) * starRingEnd ℂ z + 1 :=
  rfl

/-- For `‖α‖ < 1`, `signedHeighwayIFS α θ` is hyperbolic with contraction factor `‖α‖`. -/
theorem signedHeighwayIFS_isHyperbolicIFSWith {α : ℂ} (hα : ‖α‖ < 1) (θ : ℝ) :
    IsHyperbolicIFSWith (Real.toNNReal ‖α‖) (signedHeighwayIFS α θ) := by
  refine ⟨Real.toNNReal_lt_one.mpr hα, fun i ↦ ?_⟩
  rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
  · have h0 : signedHeighwayIFS α θ 0 = fun z ↦ α * starRingEnd ℂ z + 0 := by
      ext z; simp
    rw [h0]
    exact lipschitzWith_mul_conj_add_complex α 0
  · have h1 : signedHeighwayIFS α θ 1 = fun z ↦ (α * rotUnit θ) * starRingEnd ℂ z + 1 := by
      ext z; simp
    have hnorm : Real.toNNReal ‖α * rotUnit θ‖ = Real.toNNReal ‖α‖ := by simp
    rw [h1, ← hnorm]
    exact lipschitzWith_mul_conj_add_complex (α * rotUnit θ) 1

/-- For `‖α‖ < 1`, `signedHeighwayIFS α θ` is a hyperbolic IFS. -/
theorem signedHeighwayIFS_isHyperbolicIFS {α : ℂ} (hα : ‖α‖ < 1) (θ : ℝ) :
    IsHyperbolicIFS (signedHeighwayIFS α θ) :=
  (signedHeighwayIFS_isHyperbolicIFSWith hα θ).isHyperbolicIFS

/-- For `α ≠ 0` and `‖α‖ < 1`, each branch of `signedHeighwayIFS α θ` is a contracting similarity
with ratio `‖α‖`. -/
theorem signedHeighwayIFS_isContractingSimilarity {α : ℂ} (hα0 : α ≠ 0) (hα : ‖α‖ < 1) (θ : ℝ)
    (i : Fin 2) :
    IsContractingSimilarity ‖α‖ (signedHeighwayIFS α θ i) := by
  rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
  · simpa using isContractingSimilarity_mul_conj_add_complex hα0 hα 0
  · have hne : α * rotUnit θ ≠ 0 := mul_ne_zero hα0 (rotUnit_ne_zero θ)
    have hnorm : ‖α * rotUnit θ‖ = ‖α‖ := by simp
    simpa [hnorm] using isContractingSimilarity_mul_conj_add_complex hne (hnorm ▸ hα) 1

/-- Scaling conjugacy between `kawamuraAllenIFS2 (starRingEnd ℂ α) θ` and
`signedHeighwayIFS α θ`: $\psi_i(z) = \overline{\alpha}\,\phi_i(z / \overline{\alpha})$. -/
theorem kawamuraAllenIFS2_conj_eq (α : ℂ) (θ : ℝ) (i : Fin 2) (z : ℂ) :
    kawamuraAllenIFS2 (starRingEnd ℂ α) θ i z =
      starRingEnd ℂ α * signedHeighwayIFS α θ i (z / starRingEnd ℂ α) := by
  by_cases hα0 : α = 0
  · subst hα0
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;> simp
  · have hbar0 : starRingEnd ℂ α ≠ 0 := star_ne_zero.mpr hα0
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
    · simp only [kawamuraAllenIFS2_zero, signedHeighwayIFS_zero, map_div₀,
        starRingEnd_self_apply]
      field_simp [hα0, hbar0]
    · simp only [kawamuraAllenIFS2_one, signedHeighwayIFS_one, map_div₀,
        starRingEnd_self_apply]
      field_simp [hα0, hbar0]

/-! ### Alternating conjugate products, series, and parametric attractor sets -/

/-- The alternating conjugate product $\prod_{j=1}^n \eta_j$ for `n : ℕ` (`1` at `n = 0`), where
$\eta_j = \alpha$ for odd $j$ (`Even (j - 1)`) and $\overline{\alpha}$ for even $j$. -/
@[expose] def altConjProdZero (α : ℂ) (n : ℕ) : ℂ :=
  ∏ j ∈ Finset.range n, if Even j then α else starRingEnd ℂ α

/-- Definitional unfolding of `altConjProdZero`. -/
theorem altConjProdZero_def (α : ℂ) (n : ℕ) :
    altConjProdZero α n = ∏ j ∈ Finset.range n, if Even j then α else starRingEnd ℂ α :=
  rfl

/-- At `n = 0`, `altConjProdZero α 0 = 1`. -/
@[simp]
theorem altConjProdZero_zero (α : ℂ) : altConjProdZero α 0 = 1 :=
  rfl

/-- Step recurrence for `altConjProdZero`. -/
theorem altConjProdZero_succ (α : ℂ) (n : ℕ) :
    altConjProdZero α (n + 1) =
      altConjProdZero α n * (if Even n then α else starRingEnd ℂ α) := by
  simp [altConjProdZero_def, Finset.prod_range_succ]

/-- The shifted alternating conjugate product $\prod_{j=1}^{n+1} \eta_j$ for `n : ℕ`. -/
@[expose] def altConjProd (α : ℂ) (n : ℕ) : ℂ :=
  altConjProdZero α (n + 1)

/-- Definitional unfolding of `altConjProd`. -/
theorem altConjProd_def (α : ℂ) (n : ℕ) : altConjProd α n = altConjProdZero α (n + 1) :=
  rfl

/-- At `n = 0`, `altConjProd α 0 = α`. -/
@[simp]
theorem altConjProd_zero (α : ℂ) : altConjProd α 0 = α := by
  simp [altConjProd_def, altConjProdZero_def]

/-- Step recurrence for `altConjProd`. -/
theorem altConjProd_succ (α : ℂ) (n : ℕ) :
    altConjProd α (n + 1) =
      altConjProd α n * (if Even (n + 1) then α else starRingEnd ℂ α) :=
  altConjProdZero_succ α (n + 1)

private lemma star_ite_alpha_succ (α : ℂ) (n : ℕ) :
    starRingEnd ℂ (if Even n then α else starRingEnd ℂ α) =
      if Even (n + 1) then α else starRingEnd ℂ α := by
  by_cases hn : Even n
  · have hn1 : ¬ Even (n + 1) := by simpa [Nat.even_add_one] using hn
    simp [hn, hn1]
  · have hn1 : Even (n + 1) := by simpa [Nat.even_add_one] using hn
    simp [hn, hn1]

/-- Key recurrence $\alpha \overline{\prod_{j=1}^n \eta_j} = \prod_{j=1}^{n+1} \eta_j$. -/
theorem mul_star_altConjProdZero (α : ℂ) (n : ℕ) :
    α * starRingEnd ℂ (altConjProdZero α n) = altConjProd α n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [altConjProdZero_succ, map_mul, star_ite_alpha_succ, ← mul_assoc, ih, altConjProd_succ]

/-- Key shifted recurrence $\alpha \overline{\prod_{j=1}^{n+1} \eta_j} =
\prod_{j=1}^{n+2} \eta_j$. -/
theorem mul_star_altConjProd (α : ℂ) (n : ℕ) :
    α * starRingEnd ℂ (altConjProd α n) = altConjProd α (n + 1) :=
  mul_star_altConjProdZero α (n + 1)

/-- Conjugating `altConjProdZero α n` exchanges `α` and `starRingEnd ℂ α`. -/
theorem star_altConjProdZero (α : ℂ) (n : ℕ) :
    starRingEnd ℂ (altConjProdZero α n) = altConjProdZero (starRingEnd ℂ α) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [altConjProdZero_succ, map_mul, ih, altConjProdZero_succ]
    congr 1
    by_cases hn : Even n <;> simp [hn]

/-- Scaling `altConjProdZero α n` by `starRingEnd ℂ α` yields `altConjProd (starRingEnd ℂ α) n`. -/
theorem star_mul_altConjProdZero (α : ℂ) (n : ℕ) :
    starRingEnd ℂ α * altConjProdZero α n = altConjProd (starRingEnd ℂ α) n := by
  simpa [star_altConjProdZero] using mul_star_altConjProdZero (starRingEnd ℂ α) n

/-- Complex norm of `altConjProdZero α n` equals `‖α‖ ^ n`. -/
theorem norm_altConjProdZero (α : ℂ) (n : ℕ) : ‖altConjProdZero α n‖ = ‖α‖ ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [altConjProdZero_succ, norm_mul, ih, pow_succ]
    congr 1
    by_cases hn : Even n <;> simp [hn]

/-- Complex norm of `altConjProd α n` equals `‖α‖ ^ (n + 1)`. -/
theorem norm_altConjProd (α : ℂ) (n : ℕ) : ‖altConjProd α n‖ = ‖α‖ ^ (n + 1) :=
  norm_altConjProdZero α (n + 1)

/-- Norm summability of `altConjProdZero α` when `‖α‖ < 1`. -/
theorem summable_norm_altConjProdZero {α : ℂ} (hα : ‖α‖ < 1) :
    Summable fun n : ℕ ↦ ‖altConjProdZero α n‖ := by
  simpa [norm_altConjProdZero] using summable_geometric_of_lt_one (norm_nonneg α) hα

/-- Norm summability of `altConjProd α` when `‖α‖ < 1`. -/
theorem summable_norm_altConjProd {α : ℂ} (hα : ‖α‖ < 1) :
    Summable fun n : ℕ ↦ ‖altConjProd α n‖ := by
  simpa [altConjProd_def] using (summable_nat_add_iff 1).mpr (summable_norm_altConjProdZero hα)

/-- The Kawamura–Allen power series $\sum_{n=1}^\infty \delta_n \prod_{j=1}^n \eta_j$
(indexed from $n = 0$ in Lean). -/
@[expose] noncomputable def kawamuraAllenSeries2 (α : ℂ) (δ : ℕ → ℂ) : ℂ :=
  ∑' n : ℕ, δ n * altConjProd α n

/-- Definitional unfolding of `kawamuraAllenSeries2`. -/
theorem kawamuraAllenSeries2_def (α : ℂ) (δ : ℕ → ℂ) :
    kawamuraAllenSeries2 α δ = ∑' n : ℕ, δ n * altConjProd α n :=
  rfl

/-- The signed Heighway power series $\sum_{n=0}^\infty \delta_n \prod_{j=1}^n \eta_j$. -/
@[expose] noncomputable def signedHeighwaySeries (α : ℂ) (δ : ℕ → ℂ) : ℂ :=
  ∑' n : ℕ, δ n * altConjProdZero α n

/-- Definitional unfolding of `signedHeighwaySeries`. -/
theorem signedHeighwaySeries_def (α : ℂ) (δ : ℕ → ℂ) :
    signedHeighwaySeries α δ = ∑' n : ℕ, δ n * altConjProdZero α n :=
  rfl

private lemma star_tsum_complex {f : ℕ → ℂ} (hf : Summable f) :
    starRingEnd ℂ (∑' n : ℕ, f n) = ∑' n : ℕ, starRingEnd ℂ (f n) :=
  Complex.conjCLE.toContinuousLinearMap.map_tsum hf

/-- Action of the first branch $\psi_1(z) = \alpha \overline{z}$ on `kawamuraAllenSeries2`. -/
theorem kawamuraAllenSeries2_seqCons_zero_conj {α : ℂ} (hα : ‖α‖ < 1) (θ : ℝ) {δ : ℕ → ℂ}
    (hδ : ∀ n, ‖δ n‖ ≤ 1) :
    kawamuraAllenSeries2 α (seqCons 0 (fun n ↦ starRingEnd ℂ (δ n))) =
      kawamuraAllenIFS2 α θ 0 (kawamuraAllenSeries2 α δ) := by
  have hsum := summable_mul_of_norm_le_one hδ (summable_norm_altConjProd hα)
  have hconj_bound : ∀ n, ‖starRingEnd ℂ (δ n)‖ ≤ 1 := fun n ↦ by simpa using hδ n
  rw [kawamuraAllenSeries2_def,
    tsum_seqCons_mul_of_norm_le_one 0 hconj_bound (summable_norm_altConjProd hα),
    zero_mul, zero_add]
  have hterm :
      (fun n : ℕ ↦ starRingEnd ℂ (δ n) * altConjProd α (n + 1)) =
        fun n : ℕ ↦ α * starRingEnd ℂ (δ n * altConjProd α n) := by
    ext n
    rw [← mul_star_altConjProd, map_mul]
    ring
  rw [hterm, tsum_mul_left, ← star_tsum_complex hsum, kawamuraAllenIFS2_zero,
    kawamuraAllenSeries2_def]

/-- Action of the second branch $\psi_2(z) = (\alpha e^{i\theta})\overline{z} + \alpha$ on
`kawamuraAllenSeries2`. -/
theorem kawamuraAllenSeries2_seqCons_one_rotUnit_conj {α : ℂ} (hα : ‖α‖ < 1) (θ : ℝ)
    {δ : ℕ → ℂ} (hδ : ∀ n, ‖δ n‖ ≤ 1) :
    kawamuraAllenSeries2 α (seqCons 1 (fun n ↦ rotUnit θ * starRingEnd ℂ (δ n))) =
      kawamuraAllenIFS2 α θ 1 (kawamuraAllenSeries2 α δ) := by
  have hsum := summable_mul_of_norm_le_one hδ (summable_norm_altConjProd hα)
  have hrot_bound : ∀ n, ‖rotUnit θ * starRingEnd ℂ (δ n)‖ ≤ 1 := fun n ↦ by
    simpa [norm_mul, norm_rotUnit] using hδ n
  rw [kawamuraAllenSeries2_def,
    tsum_seqCons_mul_of_norm_le_one 1 hrot_bound (summable_norm_altConjProd hα),
    one_mul, altConjProd_zero]
  have hterm :
      (fun n : ℕ ↦ (rotUnit θ * starRingEnd ℂ (δ n)) * altConjProd α (n + 1)) =
        fun n : ℕ ↦ (α * rotUnit θ) * starRingEnd ℂ (δ n * altConjProd α n) := by
    ext n
    rw [← mul_star_altConjProd, map_mul]
    ring
  rw [hterm, tsum_mul_left, ← star_tsum_complex hsum, kawamuraAllenIFS2_one,
    kawamuraAllenSeries2_def, add_comm]

/-- Scaling `signedHeighwaySeries α δ` by `starRingEnd ℂ α` yields
`kawamuraAllenSeries2 (starRingEnd ℂ α) δ`. -/
theorem star_mul_signedHeighwaySeries {α : ℂ} (hα : ‖α‖ < 1) {δ : ℕ → ℂ} (hδ : ∀ n, ‖δ n‖ ≤ 1) :
    starRingEnd ℂ α * signedHeighwaySeries α δ = kawamuraAllenSeries2 (starRingEnd ℂ α) δ := by
  have hsum := summable_mul_of_norm_le_one hδ (summable_norm_altConjProdZero hα)
  rw [signedHeighwaySeries_def, ← hsum.tsum_mul_left, kawamuraAllenSeries2_def]
  refine tsum_congr fun n ↦ ?_
  calc starRingEnd ℂ α * (δ n * altConjProdZero α n)
      = δ n * (starRingEnd ℂ α * altConjProdZero α n) := by ring
    _ = δ n * altConjProd (starRingEnd ℂ α) n := by rw [star_mul_altConjProdZero]

/-- The normalized signed Kawamura–Allen set $X^2_{1,\alpha,\theta}$. -/
@[expose] def kawamuraAllenSet2 (α : ℂ) (θ : ℝ) : Set ℂ :=
  {z | ∃ δ ∈ signedRevolvingSet θ, IsFirstNonzeroOne δ ∧ kawamuraAllenSeries2 α δ = z}

/-- Definitional unfolding of `kawamuraAllenSet2`. -/
theorem kawamuraAllenSet2_def (α : ℂ) (θ : ℝ) :
    kawamuraAllenSet2 α θ =
      {z | ∃ δ ∈ signedRevolvingSet θ, IsFirstNonzeroOne δ ∧ kawamuraAllenSeries2 α δ = z} :=
  rfl

/-- Membership characterization for `kawamuraAllenSet2 α θ`. -/
@[simp, grind =]
theorem mem_kawamuraAllenSet2_iff {α : ℂ} {θ : ℝ} {z : ℂ} :
    z ∈ kawamuraAllenSet2 α θ ↔
      ∃ δ ∈ signedRevolvingSet θ, IsFirstNonzeroOne δ ∧ kawamuraAllenSeries2 α δ = z :=
  Iff.rfl

/-- The normalized signed Heighway set $H^2_{1,\alpha,\theta}$. -/
@[expose] def signedHeighwayNormalizedSet (α : ℂ) (θ : ℝ) : Set ℂ :=
  {z | ∃ δ ∈ signedRevolvingSet θ, IsFirstNonzeroOne δ ∧ signedHeighwaySeries α δ = z}

/-- Definitional unfolding of `signedHeighwayNormalizedSet`. -/
theorem signedHeighwayNormalizedSet_def (α : ℂ) (θ : ℝ) :
    signedHeighwayNormalizedSet α θ =
      {z | ∃ δ ∈ signedRevolvingSet θ, IsFirstNonzeroOne δ ∧ signedHeighwaySeries α δ = z} :=
  rfl

/-- Membership characterization for `signedHeighwayNormalizedSet α θ`. -/
@[simp, grind =]
theorem mem_signedHeighwayNormalizedSet_iff {α : ℂ} {θ : ℝ} {z : ℂ} :
    z ∈ signedHeighwayNormalizedSet α θ ↔
      ∃ δ ∈ signedRevolvingSet θ, IsFirstNonzeroOne δ ∧ signedHeighwaySeries α δ = z :=
  Iff.rfl

/-- The unnormalized signed Kawamura–Allen set $X^2_{\alpha,\theta}$ (Remark 2.3). -/
@[expose] def genKawamuraAllenSet2 (α : ℂ) (θ : ℝ) : Set ℂ :=
  {z | ∃ δ ∈ signedRevolvingSet θ, kawamuraAllenSeries2 α δ = z}

/-- Definitional unfolding of `genKawamuraAllenSet2`. -/
theorem genKawamuraAllenSet2_def (α : ℂ) (θ : ℝ) :
    genKawamuraAllenSet2 α θ = {z | ∃ δ ∈ signedRevolvingSet θ, kawamuraAllenSeries2 α δ = z} :=
  rfl

/-- Membership characterization for `genKawamuraAllenSet2 α θ`. -/
@[simp, grind =]
theorem mem_genKawamuraAllenSet2_iff {α : ℂ} {θ : ℝ} {z : ℂ} :
    z ∈ genKawamuraAllenSet2 α θ ↔ ∃ δ ∈ signedRevolvingSet θ, kawamuraAllenSeries2 α δ = z :=
  Iff.rfl

/-- The unnormalized signed Heighway set $H^2_{\alpha,\theta}$ (Remark 2.3). -/
@[expose] def genSignedHeighwaySet (α : ℂ) (θ : ℝ) : Set ℂ :=
  {z | ∃ δ ∈ signedRevolvingSet θ, signedHeighwaySeries α δ = z}

/-- Definitional unfolding of `genSignedHeighwaySet`. -/
theorem genSignedHeighwaySet_def (α : ℂ) (θ : ℝ) :
    genSignedHeighwaySet α θ = {z | ∃ δ ∈ signedRevolvingSet θ, signedHeighwaySeries α δ = z} :=
  rfl

/-- Membership characterization for `genSignedHeighwaySet α θ`. -/
@[simp, grind =]
theorem mem_genSignedHeighwaySet_iff {α : ℂ} {θ : ℝ} {z : ℂ} :
    z ∈ genSignedHeighwaySet α θ ↔ ∃ δ ∈ signedRevolvingSet θ, signedHeighwaySeries α δ = z :=
  Iff.rfl

/-! ### Kawamura–Allen Theorem 2 (`th:main2`), Proposition 2.3 (`eq:H2`), and Remark 2.3 -/

/-- Compactness of $X^2_{1,\alpha,\theta}$ for `‖α‖ < 1` and $|\theta| = 2\pi q / p$ ($p > 0$). -/
theorem isCompact_kawamuraAllenSet2 {α : ℂ} (hα : ‖α‖ < 1) {θ : ℝ} {p q : ℕ} (hp : 0 < p)
    (hθ : |θ| = 2 * Real.pi * (q : ℝ) / (p : ℝ)) :
    IsCompact (kawamuraAllenSet2 α θ) := by
  let S : Set (ℕ → ℂ) := {δ | SatisfiesSRC θ δ ∧ IsFirstNonzeroOne δ}
  have himg : kawamuraAllenSet2 α θ = (fun δ : ℕ → ℂ ↦ ∑' n : ℕ, δ n * altConjProd α n) '' S := by
    ext z
    simp only [S, Set.mem_image, Set.mem_ofPred_eq, mem_kawamuraAllenSet2_iff,
      mem_signedRevolvingSet_iff, kawamuraAllenSeries2_def, and_assoc]
  rw [himg]
  refine isCompact_image_tsum_of_finite_alphabet (finite_revolvingAlphabet hp hθ)
    (fun δ (hδ : δ ∈ S) n ↦ hδ.1.1 n) ?_ (summable_norm_altConjProd hα)
  have hsub :
      {x : ℕ → revolvingAlphabet θ | (fun n ↦ (x n : ℂ)) ∈ S} =
        {x : ℕ → revolvingAlphabet θ | SatisfiesSRC θ (fun n ↦ (x n : ℂ))} ∩
          {x : ℕ → revolvingAlphabet θ | IsFirstNonzeroOne (fun n ↦ (x n : ℂ))} := by
    ext x
    simp [S]
  rw [hsub]
  exact (isClosed_satisfiesSRC_subtype hp hθ).inter
    (isClosed_isFirstNonzeroOne_subtype (finite_revolvingAlphabet hp hθ))

/-- Compactness of $H^2_{1,\alpha,\theta}$ for `‖α‖ < 1` and $|\theta| = 2\pi q / p$ ($p > 0$). -/
theorem isCompact_signedHeighwayNormalizedSet {α : ℂ} (hα : ‖α‖ < 1) {θ : ℝ} {p q : ℕ}
    (hp : 0 < p) (hθ : |θ| = 2 * Real.pi * (q : ℝ) / (p : ℝ)) :
    IsCompact (signedHeighwayNormalizedSet α θ) := by
  let S : Set (ℕ → ℂ) := {δ | SatisfiesSRC θ δ ∧ IsFirstNonzeroOne δ}
  have himg :
      signedHeighwayNormalizedSet α θ =
        (fun δ : ℕ → ℂ ↦ ∑' n : ℕ, δ n * altConjProdZero α n) '' S := by
    ext z
    simp only [S, Set.mem_image, Set.mem_ofPred_eq, mem_signedHeighwayNormalizedSet_iff,
      mem_signedRevolvingSet_iff, signedHeighwaySeries_def, and_assoc]
  rw [himg]
  refine isCompact_image_tsum_of_finite_alphabet (finite_revolvingAlphabet hp hθ)
    (fun δ (hδ : δ ∈ S) n ↦ hδ.1.1 n) ?_ (summable_norm_altConjProdZero hα)
  have hsub :
      {x : ℕ → revolvingAlphabet θ | (fun n ↦ (x n : ℂ)) ∈ S} =
        {x : ℕ → revolvingAlphabet θ | SatisfiesSRC θ (fun n ↦ (x n : ℂ))} ∩
          {x : ℕ → revolvingAlphabet θ | IsFirstNonzeroOne (fun n ↦ (x n : ℂ))} := by
    ext x
    simp [S]
  rw [hsub]
  exact (isClosed_satisfiesSRC_subtype hp hθ).inter
    (isClosed_isFirstNonzeroOne_subtype (finite_revolvingAlphabet hp hθ))

private lemma isFirstNonzeroOne_conj_iff {δ : ℕ → ℂ} :
    IsFirstNonzeroOne (fun n ↦ starRingEnd ℂ (δ n)) ↔ IsFirstNonzeroOne δ := by
  constructor
  · intro h n hk hn
    have h1 := h n (fun k hkn ↦ by simp [hk k hkn]) (star_ne_zero.mpr hn)
    simpa using congrArg (starRingEnd ℂ) h1
  · intro h n hk hn
    have hk' : ∀ k < n, δ k = 0 := fun k hkn ↦ by
      have h0 := hk k hkn
      simpa using congrArg (starRingEnd ℂ) h0
    simp [h n hk' (star_ne_zero.mp hn)]

/-- Set-level Hutchinson invariance
$\psi_1(X^2_{1,\alpha,\theta}) \cup \psi_2(X^2_{1,\alpha,\theta}) = X^2_{1,\alpha,\theta}$
for every `‖α‖ < 1` and `θ : ℝ`. -/
theorem setHutchinsonOp_kawamuraAllenSet2 {α : ℂ} (hα : ‖α‖ < 1) (θ : ℝ) :
    setHutchinsonOp (kawamuraAllenIFS2 α θ) (kawamuraAllenSet2 α θ) = kawamuraAllenSet2 α θ := by
  ext z
  simp only [setHutchinsonOp_apply, Set.mem_iUnion, Set.mem_image, mem_kawamuraAllenSet2_iff]
  constructor
  · rintro ⟨i, _, ⟨δ, hδ, hfirst, rfl⟩, rfl⟩
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
    · refine ⟨seqCons 0 (fun n ↦ starRingEnd ℂ (δ n)),
        satisfiesSRC_seqCons_zero_conj_iff.mpr hδ,
        isFirstNonzeroOne_seqCons_zero_iff.mpr (isFirstNonzeroOne_conj_iff.mpr hfirst), ?_⟩
      exact kawamuraAllenSeries2_seqCons_zero_conj hα θ (norm_le_one_of_satisfiesSRC hδ)
    · obtain ⟨hsrc', hfirst'⟩ :=
        satisfiesSRC_seqCons_one_rotUnit_conj_iff.mpr ⟨hδ, hfirst⟩
      exact ⟨seqCons 1 (fun n ↦ rotUnit θ * starRingEnd ℂ (δ n)), hsrc', hfirst',
        kawamuraAllenSeries2_seqCons_one_rotUnit_conj hα θ (norm_le_one_of_satisfiesSRC hδ)⟩
  · rintro ⟨δ, hδ, hfirst, rfl⟩
    rcases apply_zero_eq_zero_or_one_of_isFirstNonzeroOne hfirst with h0 | h1
    · let δ' : ℕ → ℂ := fun n ↦ starRingEnd ℂ (seqTail δ n)
      have hδ' : SatisfiesSRC θ δ' := satisfiesSRC_conj_seqTail hδ
      have hfirst' : IsFirstNonzeroOne δ' :=
        isFirstNonzeroOne_conj_iff.mpr (isFirstNonzeroOne_seqTail_of_zero hfirst h0)
      have hcons : seqCons 0 (fun n ↦ starRingEnd ℂ (δ' n)) = δ := by
        have hconj : (fun n ↦ starRingEnd ℂ (δ' n)) = seqTail δ := by
          ext n
          simp [δ']
        rw [hconj]
        exact seqCons_zero_seqTail h0
      refine ⟨0, kawamuraAllenSeries2 α δ', ⟨δ', hδ', hfirst', rfl⟩, ?_⟩
      rw [← kawamuraAllenSeries2_seqCons_zero_conj hα θ (norm_le_one_of_satisfiesSRC hδ'),
        hcons]
    · let δ' : ℕ → ℂ := fun n ↦ rotUnit θ * starRingEnd ℂ (seqTail δ n)
      have hcons : seqCons 1 (fun n ↦ rotUnit θ * starRingEnd ℂ (δ' n)) = δ := by
        have hback : (fun n ↦ rotUnit θ * starRingEnd ℂ (δ' n)) = seqTail δ := by
          ext n
          simp only [δ', map_mul, star_rotUnit, starRingEnd_self_apply]
          rw [← mul_assoc, rotUnit_mul_rotUnit_neg, one_mul]
        rw [hback, ← h1]
        exact seqCons_seqTail δ
      obtain ⟨hδ', hfirst'⟩ :=
        satisfiesSRC_seqCons_one_rotUnit_conj_iff.mp (by rw [hcons]; exact ⟨hδ, hfirst⟩)
      refine ⟨1, kawamuraAllenSeries2 α δ', ⟨δ', hδ', hfirst', rfl⟩, ?_⟩
      rw [← kawamuraAllenSeries2_seqCons_one_rotUnit_conj hα θ (norm_le_one_of_satisfiesSRC hδ'),
        hcons]

/-- **Kawamura–Allen Theorem 2**: for `‖α‖ < 1` and
$|\theta| = 2\pi q / p$ with $p > 0$, the self-similar attractor of the anti-holomorphic IFS
`\eqref{eq:second case}` equals $X^2_{1,\alpha,\theta}$. -/
theorem kawamuraAllenAttractor2_eq {α : ℂ} (hα : ‖α‖ < 1) {θ : ℝ} {p q : ℕ} (hp : 0 < p)
    (hθ : |θ| = 2 * Real.pi * (q : ℝ) / (p : ℝ)) :
    ((kawamuraAllenIFS2_isHyperbolicIFS hα θ).attractor : Set ℂ) = kawamuraAllenSet2 α θ := by
  have hcomp : IsCompact (kawamuraAllenSet2 α θ) := isCompact_kawamuraAllenSet2 hα hp hθ
  have hne : (kawamuraAllenSet2 α θ).Nonempty :=
    ⟨0, 0, satisfiesSRC_zero θ, isFirstNonzeroOne_zero, by simp [kawamuraAllenSeries2_def]⟩
  let K : TopologicalSpace.NonemptyCompacts ℂ := ⟨⟨kawamuraAllenSet2 α θ, hcomp⟩, hne⟩
  have hfix :
      (⋃ i : Fin 2, kawamuraAllenIFS2 α θ i '' (K : Set ℂ)) = (K : Set ℂ) := by
    simpa [K, setHutchinsonOp_apply] using setHutchinsonOp_kawamuraAllenSet2 hα θ
  exact (congr_arg SetLike.coe
    (eq_attractor_of_iUnion_image_eq (kawamuraAllenIFS2_isHyperbolicIFS hα θ) hfix)).symm

/-- For `α ≠ 0` and `‖α‖ < 1`, $H^2_{1,\alpha,\theta} = X^2_{1,\overline{\alpha},\theta} /
\overline{\alpha}$ (Remark at lines 350–353). -/
theorem signedHeighwayNormalizedSet_eq_div_image {α : ℂ} (hα0 : α ≠ 0) (hα : ‖α‖ < 1) (θ : ℝ) :
    signedHeighwayNormalizedSet α θ =
      (· / starRingEnd ℂ α) '' kawamuraAllenSet2 (starRingEnd ℂ α) θ := by
  have hbar0 : starRingEnd ℂ α ≠ 0 := star_ne_zero.mpr hα0
  ext z
  simp only [mem_signedHeighwayNormalizedSet_iff, Set.mem_image, mem_kawamuraAllenSet2_iff]
  constructor
  · rintro ⟨δ, hδ, hfirst, rfl⟩
    refine ⟨kawamuraAllenSeries2 (starRingEnd ℂ α) δ, ⟨δ, hδ, hfirst, rfl⟩, ?_⟩
    rw [← star_mul_signedHeighwaySeries hα (norm_le_one_of_satisfiesSRC hδ)]
    field_simp [hbar0]
  · rintro ⟨_, ⟨δ, hδ, hfirst, rfl⟩, rfl⟩
    refine ⟨δ, hδ, hfirst, ?_⟩
    rw [← star_mul_signedHeighwaySeries hα (norm_le_one_of_satisfiesSRC hδ)]
    field_simp [hbar0]

/-- Scaling conjugacy between the attractors of `\eqref{eq:H2}` and `\eqref{eq:second case}` with
conjugated parameter $\overline{\alpha}$ (lines 336–348). -/
theorem signedHeighwayAttractor_eq_div_image {α : ℂ} (hα0 : α ≠ 0) (hα : ‖α‖ < 1) (θ : ℝ) :
    have hα_conj : ‖starRingEnd ℂ α‖ < 1 := by simpa using hα
    ((signedHeighwayIFS_isHyperbolicIFS hα θ).attractor : Set ℂ) =
      (· / starRingEnd ℂ α) ''
        ((kawamuraAllenIFS2_isHyperbolicIFS hα_conj θ).attractor : Set ℂ) := by
  intro hα_conj
  exact attractor_eq_div_image_of_mul_conj
    (kawamuraAllenIFS2_isHyperbolicIFS hα_conj θ)
    (signedHeighwayIFS_isHyperbolicIFS hα θ)
    (star_ne_zero.mpr hα0)
    (kawamuraAllenIFS2_conj_eq α θ)

/-- **Proposition 2.3**: for `‖α‖ < 1` and $|\theta| = 2\pi q / p$ ($p > 0$), the
self-similar attractor of `\eqref{eq:H2}` equals $H^2_{1,\alpha,\theta}$. -/
theorem signedHeighwayAttractor_eq {α : ℂ} (hα : ‖α‖ < 1) {θ : ℝ} {p q : ℕ} (hp : 0 < p)
    (hθ : |θ| = 2 * Real.pi * (q : ℝ) / (p : ℝ)) :
    ((signedHeighwayIFS_isHyperbolicIFS hα θ).attractor : Set ℂ) =
      signedHeighwayNormalizedSet α θ := by
  by_cases hα0 : α = 0
  · subst hα0
    have hset0 : signedHeighwayNormalizedSet 0 θ = ({0, 1} : Set ℂ) := by
      ext z
      simp only [mem_signedHeighwayNormalizedSet_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨δ, _, hfirst, rfl⟩
        have hser : signedHeighwaySeries 0 δ = δ 0 := by
          rw [signedHeighwaySeries_def, tsum_eq_single 0]
          · simp
          · intro n hn
            obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
            simp [altConjProdZero_succ]
        rw [hser]
        exact apply_zero_eq_zero_or_one_of_isFirstNonzeroOne hfirst
      · rintro (rfl | rfl)
        · exact ⟨0, satisfiesSRC_zero θ, isFirstNonzeroOne_zero,
            by simp [signedHeighwaySeries_def]⟩
        · refine ⟨seqCons 1 0, ⟨?_, ?_⟩, isFirstNonzeroOne_seqCons_one 0, ?_⟩
          · rintro (_ | n)
            · exact one_mem_revolvingAlphabet θ
            · exact zero_mem_revolvingAlphabet θ
          · intro n m hadj
            rcases (isAdjacentNonzero_seqCons_of_ne_zero_iff one_ne_zero).mp hadj with
              ⟨rfl, m', rfl, hm_ne, _⟩ | ⟨_, _, rfl, rfl, hadj'⟩
            · exact absurd rfl hm_ne
            · exact absurd rfl hadj'.2.1
          · rw [signedHeighwaySeries_def, tsum_eq_single 0]
            · simp
            · intro n hn
              obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
              simp [altConjProdZero_succ]
    let K : TopologicalSpace.NonemptyCompacts ℂ :=
      ⟨⟨{0, 1}, (Set.finite_singleton (1 : ℂ)).insert 0 |>.isCompact⟩, ⟨0, by simp⟩⟩
    have hfix : (⋃ i : Fin 2, signedHeighwayIFS 0 θ i '' (K : Set ℂ)) = (K : Set ℂ) := by
      ext z
      change z ∈ (⋃ i : Fin 2, signedHeighwayIFS 0 θ i '' ({0, 1} : Set ℂ)) ↔
        z ∈ ({0, 1} : Set ℂ)
      simp only [Set.mem_iUnion, Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨i, y, rfl | rfl, rfl⟩ <;>
          rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;> simp
      · rintro (rfl | rfl)
        · exact ⟨0, 0, Or.inl rfl, by simp⟩
        · exact ⟨1, 0, Or.inl rfl, by simp⟩
    rw [hset0]
    exact (congr_arg SetLike.coe
      (eq_attractor_of_iUnion_image_eq (signedHeighwayIFS_isHyperbolicIFS hα θ) hfix)).symm
  · have hα_conj : ‖starRingEnd ℂ α‖ < 1 := by simpa using hα
    rw [signedHeighwayAttractor_eq_div_image hα0 hα θ,
      kawamuraAllenAttractor2_eq hα_conj hp hθ,
      signedHeighwayNormalizedSet_eq_div_image hα0 hα θ]

/-- Cyclic $p$-fold rotation decomposition of $H^2_{\alpha,\theta}$ (Remark 2.3):
$H^2_{\alpha,\theta} = \bigcup_{l=0}^{p-1} (e^{i\theta})^l H^2_{1,\alpha,\theta}$. -/
theorem genSignedHeighwaySet_eq_iUnion (α : ℂ) {θ : ℝ} {p q : ℕ} (hp : 0 < p)
    (hθ : |θ| = 2 * Real.pi * (q : ℝ) / (p : ℝ)) :
    genSignedHeighwaySet α θ =
      ⋃ l : Fin p, (fun z ↦ rotUnit θ ^ (l : ℕ) * z) '' signedHeighwayNormalizedSet α θ := by
  ext z
  simp only [mem_genSignedHeighwaySet_iff, Set.mem_iUnion, Set.mem_image,
    mem_signedHeighwayNormalizedSet_iff]
  constructor
  · rintro ⟨δ, hδ, rfl⟩
    obtain ⟨l, hl_lt, δ', hδ', hfirst', rfl⟩ :=
      exists_rotUnit_pow_mul_isFirstNonzeroOne_of_satisfiesSRC hp hθ hδ
    refine ⟨⟨l, hl_lt⟩, signedHeighwaySeries α δ', ⟨δ', hδ', hfirst', rfl⟩, ?_⟩
    rw [signedHeighwaySeries_def, signedHeighwaySeries_def, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    ring
  · rintro ⟨l, _, ⟨δ', hδ', _, rfl⟩, rfl⟩
    refine ⟨fun n ↦ rotUnit θ ^ (l : ℕ) * δ' n,
      satisfiesSRC_rotUnit_pow_mul (l : ℕ) hδ', ?_⟩
    rw [signedHeighwaySeries_def, signedHeighwaySeries_def, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    ring

/-- Cyclic $p$-fold rotation decomposition of $X^2_{\alpha,\theta}$ (Remark 2.3):
$X^2_{\alpha,\theta} = \bigcup_{l=0}^{p-1} (e^{i\theta})^l X^2_{1,\alpha,\theta}$. -/
theorem genKawamuraAllenSet2_eq_iUnion (α : ℂ) {θ : ℝ} {p q : ℕ} (hp : 0 < p)
    (hθ : |θ| = 2 * Real.pi * (q : ℝ) / (p : ℝ)) :
    genKawamuraAllenSet2 α θ =
      ⋃ l : Fin p, (fun z ↦ rotUnit θ ^ (l : ℕ) * z) '' kawamuraAllenSet2 α θ := by
  ext z
  simp only [mem_genKawamuraAllenSet2_iff, Set.mem_iUnion, Set.mem_image,
    mem_kawamuraAllenSet2_iff]
  constructor
  · rintro ⟨δ, hδ, rfl⟩
    obtain ⟨l, hl_lt, δ', hδ', hfirst', rfl⟩ :=
      exists_rotUnit_pow_mul_isFirstNonzeroOne_of_satisfiesSRC hp hθ hδ
    refine ⟨⟨l, hl_lt⟩, kawamuraAllenSeries2 α δ', ⟨δ', hδ', hfirst', rfl⟩, ?_⟩
    rw [kawamuraAllenSeries2_def, kawamuraAllenSeries2_def, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    ring
  · rintro ⟨l, _, ⟨δ', hδ', _, rfl⟩, rfl⟩
    refine ⟨fun n ↦ rotUnit θ ^ (l : ℕ) * δ' n,
      satisfiesSRC_rotUnit_pow_mul (l : ℕ) hδ', ?_⟩
    rw [kawamuraAllenSeries2_def, kawamuraAllenSeries2_def, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    ring

/-- For `α ≠ 0` and `‖α‖ < 1`, $H^2_{\alpha,\theta} = X^2_{\overline{\alpha},\theta} /
\overline{\alpha}$. -/
theorem genSignedHeighwaySet_eq_div_image {α : ℂ} (hα0 : α ≠ 0) (hα : ‖α‖ < 1) (θ : ℝ) :
    genSignedHeighwaySet α θ =
      (· / starRingEnd ℂ α) '' genKawamuraAllenSet2 (starRingEnd ℂ α) θ := by
  have hbar0 : starRingEnd ℂ α ≠ 0 := star_ne_zero.mpr hα0
  ext z
  simp only [mem_genSignedHeighwaySet_iff, Set.mem_image, mem_genKawamuraAllenSet2_iff]
  constructor
  · rintro ⟨δ, hδ, rfl⟩
    refine ⟨kawamuraAllenSeries2 (starRingEnd ℂ α) δ, ⟨δ, hδ, rfl⟩, ?_⟩
    rw [← star_mul_signedHeighwaySeries hα (norm_le_one_of_satisfiesSRC hδ)]
    field_simp [hbar0]
  · rintro ⟨_, ⟨δ, hδ, rfl⟩, rfl⟩
    refine ⟨δ, hδ, ?_⟩
    rw [← star_mul_signedHeighwaySeries hα (norm_le_one_of_satisfiesSRC hδ)]
    field_simp [hbar0]

/-! ### Non-vacuity and separation at Figure 3's parameter
$(\alpha, \theta) = (1/2 + (\sqrt{3}/6)i, \pi/6)$ -/

/-- The Figure 3 parameter $\alpha = \frac{1}{2} + \frac{\sqrt{3}}{6} i$. -/
@[expose] noncomputable def figure3Alpha : ℂ :=
  ⟨1 / 2, Real.sqrt 3 / 6⟩

/-- The Figure 3 rotation angle $\theta = \pi / 6$. -/
@[expose] noncomputable def figure3Theta : ℝ :=
  Real.pi / 6

/-- `‖figure3Alpha‖ ^ 2 = 1 / 3`. -/
theorem norm_figure3Alpha_sq : ‖figure3Alpha‖ ^ 2 = 1 / 3 := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hnorm : Complex.normSq figure3Alpha = 1 / 3 := by
    simp only [figure3Alpha, Complex.normSq_apply]
    nlinarith
  rw [← Complex.normSq_eq_norm_sq, hnorm]

/-- `figure3Alpha` lies strictly inside the open unit disk (`‖figure3Alpha‖ < 1`). -/
theorem norm_figure3Alpha_lt_one : ‖figure3Alpha‖ < 1 := by
  nlinarith [norm_figure3Alpha_sq, norm_nonneg figure3Alpha]

/-- `figure3Alpha` is nonzero. -/
theorem figure3Alpha_ne_zero : figure3Alpha ≠ 0 := by
  intro h0
  have hsq := norm_figure3Alpha_sq
  rw [h0, norm_zero] at hsq
  norm_num at hsq

/-- `|figure3Theta| = 2π · 1 / 12` ($p = 12, q = 1$). -/
theorem abs_figure3Theta_eq : |figure3Theta| = 2 * Real.pi * (1 : ℕ) / (12 : ℕ) := by
  rw [figure3Theta, abs_of_pos (by positivity [Real.pi_pos])]
  push_cast
  ring

/-- Non-vacuity instantiation of Theorem 2.2 and Proposition 2.3 at Figure 3's parameter
$(\alpha, \theta) = (1/2 + (\sqrt{3}/6)i, \pi/6)$. -/
theorem figure3_attractors_eq :
    ((kawamuraAllenIFS2_isHyperbolicIFS norm_figure3Alpha_lt_one figure3Theta).attractor :
        Set ℂ) = kawamuraAllenSet2 figure3Alpha figure3Theta ∧
      ((signedHeighwayIFS_isHyperbolicIFS norm_figure3Alpha_lt_one figure3Theta).attractor :
        Set ℂ) = signedHeighwayNormalizedSet figure3Alpha figure3Theta :=
  ⟨kawamuraAllenAttractor2_eq norm_figure3Alpha_lt_one (by decide) abs_figure3Theta_eq,
    signedHeighwayAttractor_eq norm_figure3Alpha_lt_one (by decide) abs_figure3Theta_eq⟩

private lemma rotUnit_figure3Theta :
    rotUnit figure3Theta = ⟨Real.sqrt 3 / 2, 1 / 2⟩ := by
  rw [rotUnit_def, figure3Theta, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi_div_six, Real.sin_pi_div_six]
  apply Complex.ext <;> simp

private lemma norm_figure3Alpha_eq : ‖figure3Alpha‖ = Real.sqrt 3 / 3 := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hpos : 0 < Real.sqrt 3 / 3 := by positivity
  nlinarith [norm_figure3Alpha_sq, norm_nonneg figure3Alpha]

private lemma star_figure3Alpha_mul_rotUnit :
    starRingEnd ℂ figure3Alpha * rotUnit figure3Theta = (‖figure3Alpha‖ : ℂ) := by
  rw [rotUnit_figure3Theta, norm_figure3Alpha_eq]
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  apply Complex.ext
  · simp only [figure3Alpha, Complex.conj_re, Complex.conj_im, Complex.mul_re, Complex.ofReal_re]
    nlinarith
  · simp only [figure3Alpha, Complex.conj_re, Complex.conj_im, Complex.mul_im, Complex.ofReal_im]
    nlinarith

private lemma figure3Alpha_mul_rotUnit_parts :
    (figure3Alpha * rotUnit figure3Theta).re = Real.sqrt 3 / 6 ∧
      (figure3Alpha * rotUnit figure3Theta).im = 1 / 2 := by
  rw [rotUnit_figure3Theta]
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  constructor
  · simp only [figure3Alpha, Complex.mul_re]
    nlinarith
  · simp only [figure3Alpha, Complex.mul_im]
    nlinarith

private lemma geom_tail_two_figure3Alpha :
    (∑' n : ℕ, ‖figure3Alpha‖ ^ (n + 2)) = 1 / 2 + Real.sqrt 3 / 6 := by
  have hlt := norm_figure3Alpha_lt_one
  have hnn := norm_nonneg figure3Alpha
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have htsum :
      (∑' n : ℕ, ‖figure3Alpha‖ ^ (n + 2)) =
        ‖figure3Alpha‖ ^ 2 * (1 - ‖figure3Alpha‖)⁻¹ := by
    have hpow : (fun n : ℕ ↦ ‖figure3Alpha‖ ^ (n + 2)) =
        fun n : ℕ ↦ ‖figure3Alpha‖ ^ 2 * ‖figure3Alpha‖ ^ n := by
      ext n; ring
    rw [hpow, tsum_mul_left, tsum_geometric_of_lt_one hnn hlt]
  rw [htsum, norm_figure3Alpha_sq]
  have hinv : (1 - ‖figure3Alpha‖)⁻¹ = (3 + 3 * ‖figure3Alpha‖) / 2 := by
    refine inv_eq_of_mul_eq_one_right ?_
    nlinarith [norm_figure3Alpha_sq]
  rw [hinv, norm_figure3Alpha_eq]
  ring

private noncomputable def maxFigure3Seq : ℕ → ℂ :=
  fun n ↦ if Even n then 1 else rotUnit figure3Theta

private lemma maxFigure3Seq_src : SatisfiesSRC figure3Theta maxFigure3Seq := by
  refine ⟨fun n ↦ ?_, fun n m hadj ↦ ?_⟩
  · dsimp only [maxFigure3Seq]
    split_ifs
    · exact one_mem_revolvingAlphabet figure3Theta
    · exact rotUnit_mem_revolvingAlphabet figure3Theta
  · have hm : m = n + 1 := by
      by_contra hne
      have hge : n + 1 ≤ m := Nat.succ_le_of_lt hadj.1
      have hlt : n + 1 < m := lt_of_le_of_ne hge (Ne.symm hne)
      have hz := hadj.2.2.2 (n + 1) (Nat.lt_succ_self n) hlt
      dsimp only [maxFigure3Seq] at hz
      split_ifs at hz
      · exact one_ne_zero hz
      · exact rotUnit_ne_zero figure3Theta hz
    subst hm
    by_cases hn : Even n
    · have hn1 : ¬ Even (n + 1) := by simpa [Nat.even_add_one] using hn
      simp [maxFigure3Seq, hn, hn1]
    · have hn1 : Even (n + 1) := by simpa [Nat.even_add_one] using hn
      simp [maxFigure3Seq, hn, hn1]

private lemma maxFigure3Seq_first : IsFirstNonzeroOne maxFigure3Seq := by
  intro n hk _
  cases n with
  | zero => simp [maxFigure3Seq]
  | succ m => exact absurd (hk 0 (Nat.zero_lt_succ m)) (by simp [maxFigure3Seq])

private lemma altConjProdZero_figure3Alpha :
    ∀ n : ℕ, altConjProdZero figure3Alpha n =
      ((‖figure3Alpha‖ ^ (n / 2 * 2) : ℝ) : ℂ) * (if Even n then 1 else figure3Alpha)
  | 0 => by simp
  | 1 => by simp [altConjProdZero_succ]
  | n + 2 => by
    rw [altConjProdZero_succ, altConjProdZero_succ, altConjProdZero_figure3Alpha n]
    have hmul : figure3Alpha * starRingEnd ℂ figure3Alpha = ((‖figure3Alpha‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    by_cases hn : Even n
    · have hn1 : ¬ Even (n + 1) := by simpa [Nat.even_add_one] using hn
      have hn2 : Even (n + 2) := by simpa [Nat.even_add_one] using hn1
      have hdiv : (n + 2) / 2 = n / 2 + 1 := by omega
      simp only [hn, hn1, hn2, ↓reduceIte, mul_one, hdiv]
      calc ((‖figure3Alpha‖ ^ (n / 2 * 2) : ℝ) : ℂ) * figure3Alpha * starRingEnd ℂ figure3Alpha
          = ((‖figure3Alpha‖ ^ (n / 2 * 2) : ℝ) : ℂ) *
              (figure3Alpha * starRingEnd ℂ figure3Alpha) := by ring
        _ = ((‖figure3Alpha‖ ^ (n / 2 * 2) : ℝ) : ℂ) * ((‖figure3Alpha‖ ^ 2 : ℝ) : ℂ) := by
            rw [hmul]
        _ = ((‖figure3Alpha‖ ^ ((n / 2 + 1) * 2) : ℝ) : ℂ) := by
            push_cast
            rw [← pow_add]
            ring_nf
    · have hn1 : Even (n + 1) := by simpa [Nat.even_add_one] using hn
      have hn2 : ¬ Even (n + 2) := by simpa [Nat.even_add_one] using hn1
      have hdiv : (n + 2) / 2 = n / 2 + 1 := by omega
      simp only [hn, hn1, hn2, ↓reduceIte, hdiv]
      calc ((‖figure3Alpha‖ ^ (n / 2 * 2) : ℝ) : ℂ) * figure3Alpha *
            starRingEnd ℂ figure3Alpha * figure3Alpha
          = ((‖figure3Alpha‖ ^ (n / 2 * 2) : ℝ) : ℂ) *
              (figure3Alpha * starRingEnd ℂ figure3Alpha) * figure3Alpha := by ring
        _ = ((‖figure3Alpha‖ ^ (n / 2 * 2) : ℝ) : ℂ) *
              ((‖figure3Alpha‖ ^ 2 : ℝ) : ℂ) * figure3Alpha := by rw [hmul]
        _ = ((‖figure3Alpha‖ ^ ((n / 2 + 1) * 2) : ℝ) : ℂ) * figure3Alpha := by
            push_cast
            rw [← pow_add]
            ring_nf

private lemma maxFigure3Seq_term_div (n : ℕ) :
    (maxFigure3Seq n * altConjProd figure3Alpha n) / figure3Alpha =
      ((‖figure3Alpha‖ ^ n : ℝ) : ℂ) := by
  rw [altConjProd_def, altConjProdZero_figure3Alpha (n + 1)]
  by_cases hn : Even n
  · have hn1 : ¬ Even (n + 1) := by simpa [Nat.even_add_one] using hn
    have hdiv : (n + 1) / 2 * 2 = n := by
      rcases hn with ⟨k, rfl⟩
      omega
    simp only [maxFigure3Seq, hn, hn1, ↓reduceIte, one_mul, hdiv]
    field_simp [figure3Alpha_ne_zero]
  · have hn1 : Even (n + 1) := by simpa [Nat.even_add_one] using hn
    obtain ⟨k, rfl⟩ := Nat.not_even_iff_odd.mp hn
    have hdiv : (2 * k + 1 + 1) / 2 * 2 = 2 * k + 2 := by omega
    simp only [maxFigure3Seq, hn, hn1, ↓reduceIte, mul_one, hdiv]
    have h1 :
        (rotUnit figure3Theta * ((‖figure3Alpha‖ ^ (2 * k + 2) : ℝ) : ℂ)) / figure3Alpha =
          ((‖figure3Alpha‖ ^ (2 * k) : ℝ) : ℂ) *
            (starRingEnd ℂ figure3Alpha * rotUnit figure3Theta) := by
      have hsq_eq :
          ((‖figure3Alpha‖ ^ (2 * k + 2) : ℝ) : ℂ) =
            ((‖figure3Alpha‖ ^ (2 * k) : ℝ) : ℂ) * (figure3Alpha * starRingEnd ℂ figure3Alpha) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow,
          ← Complex.ofReal_mul, ← pow_add, Complex.ofReal_pow]
      rw [hsq_eq]
      field_simp [figure3Alpha_ne_zero]
    rw [h1, star_figure3Alpha_mul_rotUnit, ← Complex.ofReal_mul, ← pow_succ]

private lemma norm_signedHeighwaySeries_lt_figure3 {δ : ℕ → ℂ}
    (hδ : SatisfiesSRC figure3Theta δ) (hfirst : IsFirstNonzeroOne δ) :
    ‖signedHeighwaySeries figure3Alpha δ‖ < (3 + Real.sqrt 3) / 2 := by
  have hsum := summable_mul_of_norm_le_one (norm_le_one_of_satisfiesSRC hδ)
    (summable_norm_altConjProdZero norm_figure3Alpha_lt_one)
  have hsplit :
      signedHeighwaySeries figure3Alpha δ =
        δ 0 + δ 1 * figure3Alpha +
          ∑' n : ℕ, δ (n + 2) * altConjProdZero figure3Alpha (n + 2) := by
    rw [signedHeighwaySeries_def, hsum.tsum_eq_zero_add,
      ((summable_nat_add_iff 1).mpr hsum).tsum_eq_zero_add]
    simp [altConjProdZero_succ, add_assoc]
  have htail_le :
      ‖∑' n : ℕ, δ (n + 2) * altConjProdZero figure3Alpha (n + 2)‖ ≤
        1 / 2 + Real.sqrt 3 / 6 := by
    calc ‖∑' n : ℕ, δ (n + 2) * altConjProdZero figure3Alpha (n + 2)‖
        ≤ ∑' n : ℕ, ‖δ (n + 2) * altConjProdZero figure3Alpha (n + 2)‖ :=
          norm_tsum_le_tsum_norm ((summable_nat_add_iff 2).mpr
            (summable_norm_mul_of_norm_le_one (norm_le_one_of_satisfiesSRC hδ)
              (summable_norm_altConjProdZero norm_figure3Alpha_lt_one)))
      _ ≤ ∑' n : ℕ, ‖figure3Alpha‖ ^ (n + 2) := by
          refine Summable.tsum_le_tsum (fun n ↦ ?_)
            ((summable_nat_add_iff 2).mpr
              (summable_norm_mul_of_norm_le_one (norm_le_one_of_satisfiesSRC hδ)
                (summable_norm_altConjProdZero norm_figure3Alpha_lt_one)))
            ((summable_nat_add_iff 2).mpr
              (summable_geometric_of_lt_one (norm_nonneg figure3Alpha) norm_figure3Alpha_lt_one))
          rw [norm_mul, norm_altConjProdZero]
          exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) _)
            (norm_le_one_of_satisfiesSRC hδ (n + 2))
      _ = 1 / 2 + Real.sqrt 3 / 6 := geom_tail_two_figure3Alpha
  have hd01_lt : ‖δ 0 + δ 1 * figure3Alpha‖ < 1 + Real.sqrt 3 / 3 := by
    have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    rcases apply_zero_eq_zero_or_one_of_isFirstNonzeroOne hfirst with h0 | h1
    · calc ‖δ 0 + δ 1 * figure3Alpha‖ = ‖δ 1‖ * ‖figure3Alpha‖ := by simp [h0]
        _ ≤ 1 * ‖figure3Alpha‖ :=
            mul_le_mul_of_nonneg_right (norm_le_one_of_satisfiesSRC hδ 1) (norm_nonneg _)
        _ = Real.sqrt 3 / 3 := by rw [one_mul, norm_figure3Alpha_eq]
        _ < 1 + Real.sqrt 3 / 3 := by linarith
    · by_cases hd1 : δ 1 = 0
      · simp only [h1, hd1, zero_mul, add_zero, norm_one]
        linarith
      · have hadj01 : IsAdjacentNonzero δ 0 1 :=
          ⟨Nat.zero_lt_one, by simp [h1], hd1, fun _ h1' h2' ↦ by omega⟩
        have hd1_eq : δ 1 = rotUnit figure3Theta := by
          simpa [h1] using hδ.2 0 1 hadj01
        rw [h1, hd1_eq, mul_comm]
        have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
        obtain ⟨hre, him⟩ := figure3Alpha_mul_rotUnit_parts
        have hnsq :
            ‖1 + figure3Alpha * rotUnit figure3Theta‖ ^ 2 < (1 + Real.sqrt 3 / 3) ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
          simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, hre, him]
          nlinarith
        nlinarith [norm_nonneg (1 + figure3Alpha * rotUnit figure3Theta)]
  calc ‖signedHeighwaySeries figure3Alpha δ‖
      ≤ ‖δ 0 + δ 1 * figure3Alpha‖ +
          ‖∑' n : ℕ, δ (n + 2) * altConjProdZero figure3Alpha (n + 2)‖ := by
        rw [hsplit]
        exact norm_add_le _ _
    _ < (1 + Real.sqrt 3 / 3) + (1 / 2 + Real.sqrt 3 / 6) := by linarith
    _ = (3 + Real.sqrt 3) / 2 := by ring

private lemma figure3_wMax_mem_div_kawamuraAllenSet2 :
    (((3 + Real.sqrt 3) / 2 : ℝ) : ℂ) ∈
      (· / figure3Alpha) '' kawamuraAllenSet2 figure3Alpha figure3Theta := by
  refine ⟨kawamuraAllenSeries2 figure3Alpha maxFigure3Seq,
    ⟨maxFigure3Seq, maxFigure3Seq_src, maxFigure3Seq_first, rfl⟩, ?_⟩
  dsimp only
  rw [kawamuraAllenSeries2_def, ← tsum_div_const]
  have hterm :
      (fun n : ℕ ↦ (maxFigure3Seq n * altConjProd figure3Alpha n) / figure3Alpha) =
        fun n : ℕ ↦ ((‖figure3Alpha‖ ^ n : ℝ) : ℂ) := funext maxFigure3Seq_term_div
  rw [hterm, ← Complex.ofReal_tsum,
    tsum_geometric_of_lt_one (norm_nonneg _) norm_figure3Alpha_lt_one]
  congr 1
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hinv : (1 - ‖figure3Alpha‖)⁻¹ = (3 + 3 * ‖figure3Alpha‖) / 2 := by
    refine inv_eq_of_mul_eq_one_right ?_
    nlinarith [norm_figure3Alpha_sq]
  rw [hinv, norm_figure3Alpha_eq]
  ring

private lemma norm_figure3WMax :
    ‖(((3 + Real.sqrt 3) / 2 : ℝ) : ℂ)‖ = (3 + Real.sqrt 3) / 2 := by
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]

/-- Separation at Figure 3's parameter (Remark at lines 350–353):
$H^2_{1,\alpha,\theta} \neq X^2_{1,\alpha,\theta} / \alpha$. -/
theorem signedHeighwayNormalizedSet_figure3_ne_div_alpha :
    signedHeighwayNormalizedSet figure3Alpha figure3Theta ≠
      (· / figure3Alpha) '' kawamuraAllenSet2 figure3Alpha figure3Theta := by
  intro heq
  have hwMax_mem_lhs :
      (((3 + Real.sqrt 3) / 2 : ℝ) : ℂ) ∈
        signedHeighwayNormalizedSet figure3Alpha figure3Theta :=
    heq ▸ figure3_wMax_mem_div_kawamuraAllenSet2
  rcases hwMax_mem_lhs with ⟨δ, hδ, hfirst, hser⟩
  have hnorm_lt := norm_signedHeighwaySeries_lt_figure3 hδ hfirst
  rw [hser, norm_figure3WMax] at hnorm_lt
  exact lt_irrefl _ hnorm_lt

/-- Attractor-level separation at Figure 3's parameter (Remark at lines 350–353):
$H^2_{1,\alpha,\theta} \neq X^2_{1,\alpha,\theta} / \alpha$ for the self-similar attractors. -/
theorem signedHeighwayAttractor_figure3_ne_div_alpha :
    ((signedHeighwayIFS_isHyperbolicIFS norm_figure3Alpha_lt_one figure3Theta).attractor :
        Set ℂ) ≠
      (· / figure3Alpha) ''
        ((kawamuraAllenIFS2_isHyperbolicIFS norm_figure3Alpha_lt_one figure3Theta).attractor :
          Set ℂ) := by
  rw [figure3_attractors_eq.1, figure3_attractors_eq.2]
  exact signedHeighwayNormalizedSet_figure3_ne_div_alpha

private lemma norm_lt_of_mem_genSignedHeighwaySet_figure3 {z : ℂ}
    (hz : z ∈ genSignedHeighwaySet figure3Alpha figure3Theta) :
    ‖z‖ < (3 + Real.sqrt 3) / 2 := by
  rcases hz with ⟨δ, hδ, rfl⟩
  obtain ⟨l, _, δ', hδ', hfirst', rfl⟩ :=
    exists_rotUnit_pow_mul_isFirstNonzeroOne_of_satisfiesSRC (by decide : 0 < 12)
      abs_figure3Theta_eq hδ
  have hser :
      signedHeighwaySeries figure3Alpha (fun n ↦ rotUnit figure3Theta ^ l * δ' n) =
        rotUnit figure3Theta ^ l * signedHeighwaySeries figure3Alpha δ' := by
    rw [signedHeighwaySeries_def, signedHeighwaySeries_def, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    ring
  rw [hser, norm_mul, norm_pow, norm_rotUnit, one_pow, one_mul]
  exact norm_signedHeighwaySeries_lt_figure3 hδ' hfirst'

/-- Unnormalized set-level separation at Figure 3's parameter (Remark 2.3):
$H^2_{\alpha,\theta} \neq X^2_{\alpha,\theta} / \alpha$. -/
theorem genSignedHeighwaySet_figure3_ne_div_alpha :
    genSignedHeighwaySet figure3Alpha figure3Theta ≠
      (· / figure3Alpha) '' genKawamuraAllenSet2 figure3Alpha figure3Theta := by
  intro heq
  rcases figure3_wMax_mem_div_kawamuraAllenSet2 with ⟨_, ⟨δ₀, hδ₀, _, rfl⟩, hy_eq⟩
  have hwMax_mem_lhs :
      (((3 + Real.sqrt 3) / 2 : ℝ) : ℂ) ∈ genSignedHeighwaySet figure3Alpha figure3Theta :=
    heq ▸ ⟨kawamuraAllenSeries2 figure3Alpha δ₀, ⟨δ₀, hδ₀, rfl⟩, hy_eq⟩
  have hnorm_lt := norm_lt_of_mem_genSignedHeighwaySet_figure3 hwMax_mem_lhs
  rw [norm_figure3WMax] at hnorm_lt
  exact lt_irrefl _ hnorm_lt

end Papers.arxiv_2106_10549
