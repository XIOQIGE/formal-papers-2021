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

public import Papers.arxiv_2106_10549.TernaryRevolving

/-!
# Set-Valued Self-Similarity Equation, Counterexamples, Sharp Repairs, and Remark 3.5

This module formalizes Theorem 3.3 (`\label{theorem:set equation}`, lines 444–572) and Remark 3.5
(lines 578–580) of Tobey Mathis and Kiko Kawamura, *Revolving sequences and Terdragon*
(`arXiv:2106.10549v1`, `6-19-Revolving_Terdragon.tex`) under
standard Lean axioms:

1. **Unconditional inclusions and sharp repairs for Theorem 3.3**:
   * Reverse inclusion $\mathcal{H}(T_{1,\alpha,\beta,\theta}) \subseteq T_{1,\alpha,\beta,\theta}$
     (`setHutchinsonOp_terdragonIFS_subset`).
   * Forward inclusion up to $\{\alpha\}$:
     $T_{1,\alpha,\beta,\theta} \subseteq \{\alpha\} \cup \mathcal{H}(T_{1,\alpha,\beta,\theta})$
     (`terdragonNormalizedSet_subset_insert_setHutchinsonOp`), with exact equality whenever
     $0 \in T_{1,\alpha,\beta,\theta}$ (`setHutchinsonOp_terdragonIFS_eq_of_zero_mem`).
   * Zero-inclusive counterpart $T_{1,\alpha,\beta,\theta}^{(0)} = \{0\} \cup
     T_{1,\alpha,\beta,\theta}$ (`terdragonNormalizedZeroSet`): unconditional forward inclusion
     $T_{1,\alpha,\beta,\theta}^{(0)} \subseteq \mathcal{H}(T_{1,\alpha,\beta,\theta}^{(0)})$
     (`terdragonNormalizedZeroSet_subset_setHutchinsonOp`), reverse inclusion up to $\{\beta\}$
     (`setHutchinsonOp_terdragonNormalizedZeroSet_subset_insert`), and exact equality whenever
     $\beta \in T_{1,\alpha,\beta,\theta}^{(0)}$
     (`setHutchinsonOp_terdragonNormalizedZeroSet_eq_of_beta_mem`).
2. **Counterexamples and negated-universal disproofs of literal Theorem 3.3**:
   * At $\alpha = 1/3$, $\beta = -1/4$, $\theta = \pi/2$ ($p = 4, q = 1$), $\alpha \in
     T_{1,\alpha,\beta,\theta}$ and $0 \notin T_{1,\alpha,\beta,\theta}$, refuting literal
     Theorem 3.3 (`terdragon_set_equation_counterexample`, `not_terdragon_set_equation`).
   * Even under the zero-inclusive convention $T_{1,\alpha,\beta,\theta}^{(0)}$ (`IsFirstNonzeroOne`
     including $\delta = 0$), at the same parameters $0 \in T_{1,\alpha,\beta,\theta}^{(0)}$,
     $\beta \in \mathcal{H}(T_{1,\alpha,\beta,\theta}^{(0)})$, and $\beta \notin
     T_{1,\alpha,\beta,\theta}^{(0)}$, so the set equation still fails in general
     (`terdragon_with_zero_set_equation_counterexample`, `not_terdragon_with_zero_set_equation`).
3. **Future-dependence discontinuity in the product topology (Remark 3.5)**:
   * Both $\delta \mapsto b_\Sigma(0)$ and $\delta \mapsto \sum_{n=1}^\infty \delta_n \alpha^n
     (\beta/\alpha)^{b_\Sigma(n)}$ fail to be continuous on $\{\delta \in W^3_\theta :
     \mathrm{HasFirstNonzeroOne}\,\delta\}$ (`not_continuous_binaryStaticSeq_zero`,
     `not_continuous_terdragonSeries`).

## Source correspondence

* `6-19-Revolving_Terdragon.tex`, Section 3 (lines 444–580):
  * Theorem 3.3 (`\label{theorem:set equation}`, lines 444–572):
    `setHutchinsonOp_terdragonIFS_subset`,
    `terdragonNormalizedSet_subset_insert_setHutchinsonOp`,
    `setHutchinsonOp_terdragonIFS_eq_of_zero_mem`, `terdragon_set_equation_counterexample`,
    `not_terdragon_set_equation`, `terdragon_with_zero_set_equation_counterexample`,
    `not_terdragon_with_zero_set_equation`.
  * Remark 3.5 (lines 578–580): `not_continuous_binaryStaticSeq_zero`,
    `not_continuous_terdragonSeries`.

## Formalization Notes

* Theorem 3.3 (`\label{theorem:set equation}`, lines 444–572): in the forward case
  $(\delta_1, b_1) = (1, 0)$ (lines 476–481), $b_1 = 0$ does not imply the existence of a next
  nonzero digit $e^{i\theta}$ because the terminating sequence $\delta = (1, 0, 0, \dots) \in
  W^3_\theta$ has $b_1 = 0$ and evaluates to $\alpha \in T_{1,\alpha,\beta,\theta} \setminus
  \mathcal{H}(T_{1,\alpha,\beta,\theta})$ whenever $0 \notin T_{1,\alpha,\beta,\theta}$. See
  `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2106_10549

open Dynamics

/-! ### Theorem 3.3: Unconditional Inclusions and Sharp Repairs -/

/-- **Unconditional reverse inclusion of Theorem 3.3**: for all $\alpha \neq 0$, $|\alpha| < 1$,
$|\beta| < 1$, and $0 < |\theta| = 2\pi q / p \le \pi$,
$\mathcal{H}(T_{1,\alpha,\beta,\theta}) \subseteq T_{1,\alpha,\beta,\theta}$. -/
theorem setHutchinsonOp_terdragonIFS_subset {α β : ℂ} {θ : ℝ} {p q : ℕ}
    (hα0 : α ≠ 0) (hα : ‖α‖ < 1) (hβ : ‖β‖ < 1)
    (hp : 0 < p) (hq : 0 < q) (hθ : |θ| = 2 * Real.pi * (q : ℝ) / (p : ℝ))
    (hθ_le : |θ| ≤ Real.pi) :
    setHutchinsonOp (terdragonIFS α β θ) (terdragonNormalizedSet α β θ) ⊆
      terdragonNormalizedSet α β θ := by
  intro w hw
  rcases mem_setHutchinsonOp_iff.mp hw with ⟨i, z, ⟨δ, hδ_trc, hδ_first, rfl⟩, rfl⟩
  fin_cases i
  · let δ' : ℕ → ℂ := seqCons 0 δ
    have hδ'_trc : SatisfiesTRC θ δ' := satisfiesTRC_seqCons_zero_iff.mpr hδ_trc
    have hδ'_first : HasFirstNonzeroOne δ' := by
      rcases hδ_first with ⟨⟨m, hm⟩, h1⟩
      exact ⟨⟨m + 1, hm⟩, isFirstNonzeroOne_seqCons_zero_iff.mpr h1⟩
    refine ⟨δ', hδ'_trc, hδ'_first, ?_⟩
    rw [terdragonSeries_eq_add_tail hα hβ (norm_le_one_of_satisfiesTRC hδ'_trc)]
    simp [δ']
  · let δ' : ℕ → ℂ := seqCons 1 (fun n ↦ rotUnit θ * δ n)
    have hδ'_trc : SatisfiesTRC θ δ' :=
      (satisfiesTRC_seqCons_one_rotUnit_iff.mpr ⟨hδ_trc, hδ_first.2⟩).1
    have hδ'_first : HasFirstNonzeroOne δ' :=
      ⟨⟨0, one_ne_zero⟩, isFirstNonzeroOne_seqCons_one _⟩
    have hb0 : binaryStaticSeq δ' 0 = 0 :=
      binaryStaticSeq_seqCons_one_rotUnit_mul hp hq hθ hθ_le hδ_first.2
    refine ⟨δ', hδ'_trc, hδ'_first, ?_⟩
    rw [terdragonSeries_eq_add_tail hα hβ (norm_le_one_of_satisfiesTRC hδ'_trc), hb0]
    simp only [δ', seqCons_zero, seqTail_seqCons, one_mul, pow_zero, mul_one]
    rw [terdragonSeries_const_mul (rotUnit_ne_zero θ)]
    change α + α * (rotUnit θ * terdragonSeries α β δ) =
      (α * rotUnit θ) * terdragonSeries α β δ + α
    ring
  · let δ' : ℕ → ℂ := seqCons 1 δ
    have hδ'_trc : SatisfiesTRC θ δ' :=
      satisfiesTRC_seqCons_one_of_hasFirstNonzeroOne hδ_trc hδ_first
    have hδ'_first : HasFirstNonzeroOne δ' :=
      ⟨⟨0, one_ne_zero⟩, isFirstNonzeroOne_seqCons_one δ⟩
    have hb1 : binaryStaticSeq δ' 0 = 1 :=
      binaryStaticSeq_seqCons_one_of_hasFirstNonzeroOne hδ_first
    refine ⟨δ', hδ'_trc, hδ'_first, ?_⟩
    rw [terdragonSeries_eq_add_tail hα hβ (norm_le_one_of_satisfiesTRC hδ'_trc), hb1]
    simp only [δ', seqCons_zero, seqTail_seqCons, one_mul, pow_one]
    rw [mul_div_cancel₀ _ hα0, add_comm]
    rfl

private lemma hasFirstNonzeroOne_seqTail_of_binaryStaticSeq_one {δ : ℕ → ℂ}
    (h1 : δ 0 = 1) (hb1 : binaryStaticSeq δ 0 = 1) :
    HasFirstNonzeroOne (seqTail δ) := by
  have hex : ∃ j > 0, δ j ≠ 0 := by
    by_contra hno
    have hb0' : binaryStaticSeq δ 0 = 0 := by rw [binaryStaticSeq_def, dite_eq_right hno]
    omega
  obtain ⟨hj_pos, _⟩ := Nat.find_spec hex
  have heq_find : δ 0 = δ (Nat.find hex) := by
    by_contra hne
    have hb0' : binaryStaticSeq δ 0 = 0 := by
      rw [binaryStaticSeq_def, dite_eq_left hex, ite_eq_right]
      intro heq; exact absurd heq hne
    omega
  cases hj_eq : Nat.find hex with
  | zero => omega
  | succ m₀ =>
    have hm₀1 : seqTail δ m₀ = 1 := by rw [seqTail_apply, ← hj_eq, ← heq_find, h1]
    have hm₀'_ne : seqTail δ m₀ ≠ 0 := by rw [hm₀1]; exact one_ne_zero
    refine ⟨⟨m₀, hm₀'_ne⟩, fun k hkm hne_k ↦ ?_⟩
    rcases Nat.lt_trichotomy k m₀ with hlt | rfl | hgt
    · exfalso
      have hk' : k + 1 < Nat.find hex := by rw [hj_eq]; omega
      have hmin := Nat.find_min hex (m := k + 1) hk'
      push Not at hmin
      have hzk : δ (k + 1) = 0 := hmin (Nat.zero_lt_succ k)
      apply hne_k; simp [seqTail_apply, hzk]
    · exact hm₀1
    · exact absurd (hkm m₀ hgt) hm₀'_ne

/-- **Unconditional forward inclusion up to `{α}` (sharp form of Theorem 3.3)**: for all
$\alpha \neq 0$, $|\alpha| < 1$, $|\beta| < 1$, and $\theta \in \mathbb{R}$,
$T_{1,\alpha,\beta,\theta} \subseteq \{\alpha\} \cup \mathcal{H}(T_{1,\alpha,\beta,\theta})$.
The exceptional point $\alpha$ arises exclusively from the terminating sequence
$\delta = (1, 0, 0, \dots)$. -/
theorem terdragonNormalizedSet_subset_insert_setHutchinsonOp {α β : ℂ} {θ : ℝ}
    (hα0 : α ≠ 0) (hα : ‖α‖ < 1) (hβ : ‖β‖ < 1) :
    terdragonNormalizedSet α β θ ⊆
      insert α (setHutchinsonOp (terdragonIFS α β θ) (terdragonNormalizedSet α β θ)) := by
  intro z ⟨δ, hδ_trc, hδ_first, hz⟩
  have hδ_norm : ∀ n, ‖δ n‖ ≤ 1 := norm_le_one_of_satisfiesTRC hδ_trc
  rw [← hz, terdragonSeries_eq_add_tail hα hβ hδ_norm]
  rcases apply_zero_eq_zero_or_one_of_isFirstNonzeroOne hδ_first.2 with h0 | h1
  · right
    refine mem_setHutchinsonOp_iff.mpr ⟨0, terdragonSeries α β (seqTail δ), ⟨seqTail δ,
      satisfiesTRC_seqTail hδ_trc, ?_, rfl⟩, ?_⟩
    · rcases hδ_first with ⟨⟨m, hm⟩, hfirst⟩
      cases m with
      | zero => exact absurd h0 hm
      | succ k => exact ⟨⟨k, hm⟩, isFirstNonzeroOne_seqTail_of_zero hfirst h0⟩
    · simp [h0]
  · rcases binaryStaticSeq_eq_zero_or_one δ 0 with hb0 | hb1
    · by_cases hex : ∃ j > 0, δ j ≠ 0
      · right
        obtain ⟨hj_pos, hj_ne⟩ := Nat.find_spec hex
        cases hj_eq : Nat.find hex with
        | zero => omega
        | succ m₀ =>
          have hm₀_ne : δ (m₀ + 1) ≠ 0 := by simpa [hj_eq] using hj_ne
          have hk0 : ∀ k, 0 < k → k < m₀ + 1 → δ k = 0 := by
            intro k hk0' hkm
            have hlt : k < Nat.find hex := by omega
            have hmin := Nat.find_min hex (m := k) hlt
            push Not at hmin
            exact hmin hk0'
          have hadj : IsAdjacentNonzero δ 0 (m₀ + 1) :=
            ⟨Nat.zero_lt_succ m₀, by simp [h1], hm₀_ne, hk0⟩
          have hne_eq : δ 0 ≠ δ (m₀ + 1) := by
            intro heq
            have hb1' := (binaryStaticSeq_eq_one_iff_of_isAdjacentNonzero hadj).mpr heq
            omega
          have hm₀_rot : δ (m₀ + 1) = rotUnit θ := by
            rcases hδ_trc.2 0 (m₀ + 1) hadj with heq | hstep
            · exact absurd heq.symm hne_eq
            · simpa [h1] using hstep
          let δ' : ℕ → ℂ := fun n ↦ rotUnit θ ^ (-1 : ℤ) * seqTail δ n
          have hδ'_trc : SatisfiesTRC θ δ' :=
            satisfiesTRC_rotUnit_zpow_mul (-1) (satisfiesTRC_seqTail hδ_trc)
          have hδ'_first : HasFirstNonzeroOne δ' := by
            have hm₀'_ne : δ' m₀ ≠ 0 := by
              dsimp only [δ', seqTail_apply]
              rw [hm₀_rot, zpow_neg_one, ← rotUnit_neg, rotUnit_neg_mul_rotUnit]
              exact one_ne_zero
            refine ⟨⟨m₀, hm₀'_ne⟩, fun k hkm hne_k ↦ ?_⟩
            rcases Nat.lt_trichotomy k m₀ with hlt | rfl | hgt
            · exfalso
              have hk' : k + 1 < Nat.find hex := by rw [hj_eq]; omega
              have hmin := Nat.find_min hex (m := k + 1) hk'
              push Not at hmin
              have hzk : δ (k + 1) = 0 := hmin (Nat.zero_lt_succ k)
              apply hne_k
              simp [δ', seqTail_apply, hzk]
            · dsimp only [δ', seqTail_apply]
              rw [hm₀_rot, zpow_neg_one, ← rotUnit_neg, rotUnit_neg_mul_rotUnit]
            · exact absurd (hkm m₀ hgt) hm₀'_ne
          refine mem_setHutchinsonOp_iff.mpr
            ⟨1, terdragonSeries α β δ', ⟨δ', hδ'_trc, hδ'_first, rfl⟩, ?_⟩
          have hscale :
              terdragonSeries α β (seqTail δ) = rotUnit θ * terdragonSeries α β δ' := by
            rw [terdragonSeries_const_mul (zpow_ne_zero (-1) (rotUnit_ne_zero θ))]
            simp only [zpow_neg_one, ← rotUnit_neg, ← mul_assoc, rotUnit_mul_rotUnit_neg,
              one_mul]
          rw [h1, hb0, pow_zero, one_mul, mul_one, hscale, terdragonIFS_one]
          ring
      · left
        have htail0 : seqTail δ = 0 := by
          ext n
          exact not_not.mp fun hn ↦ hex ⟨n + 1, Nat.zero_lt_succ n, hn⟩
        simp [h1, hb0, htail0]
    · right
      refine mem_setHutchinsonOp_iff.mpr
        ⟨2, terdragonSeries α β (seqTail δ), ⟨seqTail δ, satisfiesTRC_seqTail hδ_trc,
          hasFirstNonzeroOne_seqTail_of_binaryStaticSeq_one h1 hb1, rfl⟩, ?_⟩
      rw [h1, hb1, pow_one, one_mul, mul_div_cancel₀ _ hα0, terdragonIFS_two, add_comm]

/-- **Sharp Repair of Theorem 3.3**: whenever $(0 : \mathbb{C}) \in T_{1,\alpha,\beta,\theta}$,
$T_{1,\alpha,\beta,\theta}$ satisfies the exact set-valued self-similarity equation
$\mathcal{H}(T_{1,\alpha,\beta,\theta}) = T_{1,\alpha,\beta,\theta}$. -/
theorem setHutchinsonOp_terdragonIFS_eq_of_zero_mem {α β : ℂ} {θ : ℝ} {p q : ℕ}
    (hα0 : α ≠ 0) (hα : ‖α‖ < 1) (hβ : ‖β‖ < 1)
    (hp : 0 < p) (hq : 0 < q) (hθ : |θ| = 2 * Real.pi * (q : ℝ) / (p : ℝ))
    (hθ_le : |θ| ≤ Real.pi)
    (hzero : (0 : ℂ) ∈ terdragonNormalizedSet α β θ) :
    setHutchinsonOp (terdragonIFS α β θ) (terdragonNormalizedSet α β θ) =
      terdragonNormalizedSet α β θ := by
  apply Set.Subset.antisymm
  · exact setHutchinsonOp_terdragonIFS_subset hα0 hα hβ hp hq hθ hθ_le
  · refine (terdragonNormalizedSet_subset_insert_setHutchinsonOp hα0 hα hβ).trans
      (Set.insert_subset ?_ (Set.Subset.refl _))
    refine mem_setHutchinsonOp_iff.mpr ⟨1, 0, hzero, ?_⟩
    simp

/-- For the zero-inclusive normalized set $T_{1,\alpha,\beta,\theta}^{(0)}$, the forward inclusion
$T_{1,\alpha,\beta,\theta}^{(0)} \subseteq \mathcal{H}(T_{1,\alpha,\beta,\theta}^{(0)})$ holds
unconditionally since $0 = \Psi_1(0)$ and $\alpha = \Psi_2(0)$. -/
theorem terdragonNormalizedZeroSet_subset_setHutchinsonOp {α β : ℂ} {θ : ℝ}
    (hα0 : α ≠ 0) (hα : ‖α‖ < 1) (hβ : ‖β‖ < 1) :
    terdragonNormalizedZeroSet α β θ ⊆
      setHutchinsonOp (terdragonIFS α β θ) (terdragonNormalizedZeroSet α β θ) := by
  have h0_mem : (0 : ℂ) ∈ terdragonNormalizedZeroSet α β θ := by
    rw [terdragonNormalizedZeroSet_eq_insert_zero]
    exact Set.mem_insert 0 _
  intro z hz
  rw [terdragonNormalizedZeroSet_eq_insert_zero] at hz
  rcases hz with rfl | hzT
  · exact mem_setHutchinsonOp_iff.mpr ⟨0, 0, h0_mem, by simp⟩
  · rcases terdragonNormalizedSet_subset_insert_setHutchinsonOp hα0 hα hβ hzT with rfl | hstep
    · exact mem_setHutchinsonOp_iff.mpr ⟨1, 0, h0_mem, by simp⟩
    · rcases mem_setHutchinsonOp_iff.mp hstep with ⟨i, y, hyT, rfl⟩
      exact mem_setHutchinsonOp_iff.mpr
        ⟨i, y, terdragonNormalizedSet_subset_terdragonNormalizedZeroSet α β θ hyT, rfl⟩

/-- Unconditional reverse inclusion up to $\{\beta\}$ for $T_{1,\alpha,\beta,\theta}^{(0)}$:
$\mathcal{H}(T_{1,\alpha,\beta,\theta}^{(0)}) \subseteq
\{\beta\} \cup T_{1,\alpha,\beta,\theta}^{(0)}$. -/
theorem setHutchinsonOp_terdragonNormalizedZeroSet_subset_insert {α β : ℂ} {θ : ℝ} {p q : ℕ}
    (hα0 : α ≠ 0) (hα : ‖α‖ < 1) (hβ : ‖β‖ < 1)
    (hp : 0 < p) (hq : 0 < q) (hθ : |θ| = 2 * Real.pi * (q : ℝ) / (p : ℝ))
    (hθ_le : |θ| ≤ Real.pi) :
    setHutchinsonOp (terdragonIFS α β θ) (terdragonNormalizedZeroSet α β θ) ⊆
      insert β (terdragonNormalizedZeroSet α β θ) := by
  intro w hw
  rcases mem_setHutchinsonOp_iff.mp hw with ⟨i, z, hz0, rfl⟩
  rw [terdragonNormalizedZeroSet_eq_insert_zero] at hz0
  rcases hz0 with rfl | hzT
  · fin_cases i
    · right
      rw [terdragonNormalizedZeroSet_eq_insert_zero]
      simp
    · right
      rw [terdragonNormalizedZeroSet_eq_insert_zero]
      right
      let δ₀ : ℕ → ℂ := seqCons 1 0
      have hδ₀_trc : SatisfiesTRC θ δ₀ :=
        satisfiesTRC_seqCons_one_of_isFirstNonzeroOne (satisfiesTRC_zero θ) isFirstNonzeroOne_zero
      have hδ₀_first : HasFirstNonzeroOne δ₀ :=
        ⟨⟨0, one_ne_zero⟩, isFirstNonzeroOne_seqCons_one 0⟩
      have hb0 : binaryStaticSeq δ₀ 0 = 0 :=
        binaryStaticSeq_eq_zero_of_forall_gt_eq_zero fun j hj ↦ by
          cases j with
          | zero => omega
          | succ k => rfl
      refine ⟨δ₀, hδ₀_trc, hδ₀_first, ?_⟩
      rw [terdragonSeries_eq_add_tail hα hβ (norm_le_one_of_satisfiesTRC hδ₀_trc), hb0]
      simp [δ₀]
    · left
      simp
  · right
    exact terdragonNormalizedSet_subset_terdragonNormalizedZeroSet α β θ
      (setHutchinsonOp_terdragonIFS_subset hα0 hα hβ hp hq hθ hθ_le
        (mem_setHutchinsonOp_iff.mpr ⟨i, z, hzT, rfl⟩))

/-- Whenever $\beta \in T_{1,\alpha,\beta,\theta}^{(0)}$, the zero-inclusive set
$T_{1,\alpha,\beta,\theta}^{(0)}$ satisfies the exact set-valued self-similarity equation
$\mathcal{H}(T_{1,\alpha,\beta,\theta}^{(0)}) = T_{1,\alpha,\beta,\theta}^{(0)}$. -/
theorem setHutchinsonOp_terdragonNormalizedZeroSet_eq_of_beta_mem {α β : ℂ} {θ : ℝ} {p q : ℕ}
    (hα0 : α ≠ 0) (hα : ‖α‖ < 1) (hβ : ‖β‖ < 1)
    (hp : 0 < p) (hq : 0 < q) (hθ : |θ| = 2 * Real.pi * (q : ℝ) / (p : ℝ))
    (hθ_le : |θ| ≤ Real.pi)
    (hbeta : β ∈ terdragonNormalizedZeroSet α β θ) :
    setHutchinsonOp (terdragonIFS α β θ) (terdragonNormalizedZeroSet α β θ) =
      terdragonNormalizedZeroSet α β θ :=
  Set.Subset.antisymm
    ((setHutchinsonOp_terdragonNormalizedZeroSet_subset_insert hα0 hα hβ hp hq hθ hθ_le).trans
      (Set.insert_subset hbeta (Set.Subset.refl _)))
    (terdragonNormalizedZeroSet_subset_setHutchinsonOp hα0 hα hβ)

/-! ### Counterexamples and Negated-Universal Disproofs of Literal Theorem 3.3 -/

private lemma rotUnit_pi_div_two : rotUnit (Real.pi / 2) = Complex.I := by
  rw [rotUnit_def, Complex.ofReal_div, Complex.ofReal_ofNat]
  exact Complex.exp_pi_div_two_mul_I

private lemma norm_counterexample_series_le_half {δ : ℕ → ℂ}
    (hδ : SatisfiesTRC (Real.pi / 2) δ) :
    ‖terdragonSeries (1 / 3) (-1 / 4) δ‖ ≤ 1 / 2 := by
  have h13 : ‖(1 / 3 : ℂ)‖ = 1 / 3 := by norm_num
  have hdiv : ‖(-1 / 4 : ℂ) / (1 / 3 : ℂ)‖ = 3 / 4 := by norm_num
  have hsum := summable_norm_terdragonSeries (α := 1 / 3) (β := -1 / 4) (by norm_num) (by norm_num)
    (norm_le_one_of_satisfiesTRC hδ)
  have hterm_le : ∀ n : ℕ,
      ‖δ n * (1 / 3 : ℂ) ^ (n + 1) * ((-1 / 4 : ℂ) / (1 / 3 : ℂ)) ^ binaryStaticSeq δ n‖ ≤
        (1 / 3 : ℝ) ^ (n + 1) := by
    intro n
    have hδn : ‖δ n‖ ≤ 1 := norm_le_one_of_satisfiesTRC hδ n
    rcases binaryStaticSeq_eq_zero_or_one δ n with hb0 | hb1
    · rw [hb0, pow_zero, mul_one, norm_mul, norm_pow, h13]
      exact mul_le_of_le_one_left (by positivity) hδn
    · rw [hb1, pow_one, norm_mul, norm_mul, norm_pow, hdiv, h13]
      have : (0 : ℝ) ≤ (1 / 3 : ℝ) ^ (n + 1) := by positivity
      nlinarith
  have hgeom : Summable fun n : ℕ ↦ (1 / 3 : ℝ) ^ (n + 1) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective
      (add_left_injective 1)
  have htsum_geom : (∑' n : ℕ, (1 / 3 : ℝ) ^ (n + 1)) = 1 / 2 := by
    have h1 : (∑' n : ℕ, (1 / 3 : ℝ) ^ (n + 1)) =
        (1 / 3 : ℝ) * ∑' n : ℕ, (1 / 3 : ℝ) ^ n := by
      rw [← tsum_mul_left]; exact tsum_congr fun n ↦ by ring
    rw [h1, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
  calc ‖terdragonSeries (1 / 3) (-1 / 4) δ‖
      ≤ ∑' n : ℕ,
          ‖δ n * (1 / 3 : ℂ) ^ (n + 1) * ((-1 / 4 : ℂ) / (1 / 3 : ℂ)) ^ binaryStaticSeq δ n‖ :=
        norm_tsum_le_tsum_norm hsum
    _ ≤ ∑' n : ℕ, (1 / 3 : ℝ) ^ (n + 1) := hsum.tsum_le_tsum hterm_le hgeom
    _ = 1 / 2 := htsum_geom

private lemma norm_counterexample_series_pos {δ : ℕ → ℂ}
    (hδ : SatisfiesTRC (Real.pi / 2) δ) (hfirst : HasFirstNonzeroOne δ) :
    0 < ‖terdragonSeries (1 / 3) (-1 / 4) δ‖ := by
  let α : ℂ := 1 / 3
  let β : ℂ := -1 / 4
  let f : ℕ → ℂ := fun n ↦ δ n * α ^ (n + 1) * (β / α) ^ binaryStaticSeq δ n
  have h13 : ‖(1 / 3 : ℂ)‖ = 1 / 3 := by norm_num
  have hdiv : ‖(-1 / 4 : ℂ) / (1 / 3 : ℂ)‖ = 3 / 4 := by norm_num
  have hsum_norm : Summable fun n ↦ ‖f n‖ :=
    summable_norm_terdragonSeries (by norm_num [α]) (by norm_num [β])
      (norm_le_one_of_satisfiesTRC hδ)
  have hsum : Summable f := hsum_norm.of_norm
  let n₀ : ℕ := Nat.find hfirst.1
  have hn₀_ne : δ n₀ ≠ 0 := Nat.find_spec hfirst.1
  have hn₀_min : ∀ k < n₀, δ k = 0 := fun k hk ↦ not_not.mp (Nat.find_min hfirst.1 hk)
  have hn₀_one : δ n₀ = 1 := hfirst.2 n₀ hn₀_min hn₀_ne
  have hsplit1 : (∑' n, f n) = ∑' k, f (k + n₀) := by
    rw [← hsum.sum_add_tsum_nat_add n₀,
      Finset.sum_eq_zero (fun k hk ↦ by simp [f, hn₀_min k (Finset.mem_range.mp hk)]), zero_add]
  have hsum_shift : Summable fun k ↦ f (k + n₀) := (summable_nat_add_iff n₀).mpr hsum
  have hsplit2 : (∑' k, f (k + n₀)) = (f n₀ + f (n₀ + 1)) + ∑' m, f (m + (n₀ + 2)) := by
    rw [hsum_shift.tsum_eq_zero_add, ((summable_nat_add_iff 1).mpr hsum_shift).tsum_eq_zero_add]
    simp only [zero_add, Nat.add_comm 1 n₀, ← add_assoc]; ring_nf
  have htail_bound : ‖∑' m, f (m + (n₀ + 2))‖ ≤ (1 / 8 : ℝ) * (1 / 3 : ℝ) ^ n₀ := by
    have hsum_tail_norm : Summable fun m ↦ ‖f (m + (n₀ + 2))‖ :=
      (summable_nat_add_iff (n₀ + 2)).mpr hsum_norm
    have hterm : ∀ m : ℕ,
        ‖f (m + (n₀ + 2))‖ ≤ ((1 / 12 : ℝ) * (1 / 3 : ℝ) ^ n₀) * (1 / 3 : ℝ) ^ m := by
      intro m
      have hδm : ‖δ (m + (n₀ + 2))‖ ≤ 1 := norm_le_one_of_satisfiesTRC hδ _
      have hpow : (1 / 3 : ℝ) ^ (m + (n₀ + 2) + 1) =
          ((1 / 27 : ℝ) * (1 / 3 : ℝ) ^ n₀) * (1 / 3 : ℝ) ^ m := by
        rw [show m + (n₀ + 2) + 1 = n₀ + 3 + m by omega, pow_add, pow_add]; ring
      have hpos_m : (0 : ℝ) ≤ (1 / 3 : ℝ) ^ n₀ * (1 / 3 : ℝ) ^ m := by positivity
      rcases binaryStaticSeq_eq_zero_or_one δ (m + (n₀ + 2)) with hb0 | hb1
      · simp only [f, α, β, hb0, pow_zero, mul_one, norm_mul, norm_pow, h13, hpow]
        nlinarith
      · simp only [f, α, β, hb1, pow_one, norm_mul, norm_pow, h13, hdiv, hpow]
        nlinarith
    have hgeom : Summable fun m : ℕ ↦ ((1 / 12 : ℝ) * (1 / 3 : ℝ) ^ n₀) * (1 / 3 : ℝ) ^ m :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    calc ‖∑' m, f (m + (n₀ + 2))‖
        ≤ ∑' m, ‖f (m + (n₀ + 2))‖ := norm_tsum_le_tsum_norm hsum_tail_norm
      _ ≤ ∑' m, ((1 / 12 : ℝ) * (1 / 3 : ℝ) ^ n₀) * (1 / 3 : ℝ) ^ m :=
          hsum_tail_norm.tsum_le_tsum hterm hgeom
      _ = ((1 / 12 : ℝ) * (1 / 3 : ℝ) ^ n₀) * ∑' m : ℕ, (1 / 3 : ℝ) ^ m := tsum_mul_left
      _ = (1 / 8 : ℝ) * (1 / 3 : ℝ) ^ n₀ := by
          rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; ring
  have hhead_bound : (5 / 36 : ℝ) * (1 / 3 : ℝ) ^ n₀ ≤ ‖f n₀ + f (n₀ + 1)‖ := by
    have hpow_n₀ : (0 : ℝ) ≤ (1 / 3 : ℝ) ^ n₀ := by positivity
    by_cases hnext0 : δ (n₀ + 1) = 0
    · have hf1 : f (n₀ + 1) = 0 := by simp [f, hnext0]
      rw [hf1, add_zero]
      rcases binaryStaticSeq_eq_zero_or_one δ n₀ with hb0 | hb1
      · simp only [f, α, β, hn₀_one, hb0, pow_zero, one_mul, mul_one]
        rw [norm_pow, h13, pow_succ']
        linarith
      · simp only [f, α, β, hn₀_one, hb1, pow_one, one_mul]
        rw [norm_mul, norm_pow, h13, hdiv, pow_succ']
        linarith
    · have hadj : IsAdjacentNonzero δ n₀ (n₀ + 1) :=
        ⟨Nat.lt_succ_self n₀, hn₀_ne, hnext0, fun k hk1 hk2 ↦ by omega⟩
      rcases hδ.2 n₀ (n₀ + 1) hadj with heq1 | heqI
      · have hnext1 : δ (n₀ + 1) = 1 := heq1.trans hn₀_one
        have hb0_one : binaryStaticSeq δ n₀ = 1 :=
          (binaryStaticSeq_eq_one_iff_of_isAdjacentNonzero hadj).mpr (hn₀_one.trans hnext1.symm)
        have hf0 : f n₀ = (((-1 / 4 : ℝ) * (1 / 3 : ℝ) ^ n₀ : ℝ) : ℂ) := by
          simp only [f, α, β, hn₀_one, hb0_one, pow_one, one_mul]; push_cast; rw [pow_succ']; ring
        rcases binaryStaticSeq_eq_zero_or_one δ (n₀ + 1) with hb1_0 | hb1_1
        · have hf1 : f (n₀ + 1) = (((1 / 9 : ℝ) * (1 / 3 : ℝ) ^ n₀ : ℝ) : ℂ) := by
            simp only [f, α, β, hnext1, hb1_0, pow_zero, one_mul, mul_one]
            push_cast; rw [show n₀ + 1 + 1 = n₀ + 2 by omega, pow_add]; ring
          have hsum_f : f n₀ + f (n₀ + 1) = (((-5 / 36 : ℝ) * (1 / 3 : ℝ) ^ n₀ : ℝ) : ℂ) := by
            rw [hf0, hf1, ← Complex.ofReal_add]; congr 1; ring
          rw [hsum_f, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg hpow_n₀]
          norm_num
        · have hf1 : f (n₀ + 1) = (((-1 / 12 : ℝ) * (1 / 3 : ℝ) ^ n₀ : ℝ) : ℂ) := by
            simp only [f, α, β, hnext1, hb1_1, pow_one, one_mul]
            push_cast; rw [show n₀ + 1 + 1 = n₀ + 2 by omega, pow_add]; ring
          have hsum_f : f n₀ + f (n₀ + 1) = (((-1 / 3 : ℝ) * (1 / 3 : ℝ) ^ n₀ : ℝ) : ℂ) := by
            rw [hf0, hf1, ← Complex.ofReal_add]; congr 1; ring
          rw [hsum_f, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg hpow_n₀]
          norm_num
      · rw [hn₀_one, mul_one, rotUnit_pi_div_two] at heqI
        have hb0_zero : binaryStaticSeq δ n₀ = 0 := by
          by_contra hne0
          have hb0_one : binaryStaticSeq δ n₀ = 1 := by
            rcases binaryStaticSeq_eq_zero_or_one δ n₀ with h0 | h1 <;> omega
          have h1I : (1 : ℂ) = Complex.I :=
            hn₀_one.symm.trans
              (((binaryStaticSeq_eq_one_iff_of_isAdjacentNonzero hadj).mp hb0_one).trans heqI)
          simpa using congrArg Complex.re h1I
        have hf0 : f n₀ = (((1 / 3 : ℝ) * (1 / 3 : ℝ) ^ n₀ : ℝ) : ℂ) := by
          simp only [f, α, β, hn₀_one, hb0_zero, pow_zero, one_mul, mul_one]
          push_cast; rw [pow_succ']
        have hre_f1 : (f (n₀ + 1)).re = 0 := by
          rcases binaryStaticSeq_eq_zero_or_one δ (n₀ + 1) with hb1_0 | hb1_1
          · have hf1 : f (n₀ + 1) = Complex.I * (((1 / 3 : ℝ) ^ (n₀ + 2) : ℝ) : ℂ) := by
              simp only [f, α, β, heqI, hb1_0, pow_zero, mul_one]; push_cast; rfl
            rw [hf1, Complex.I_mul_re, Complex.ofReal_im, neg_zero]
          · have hf1 : f (n₀ + 1) =
                Complex.I * (((1 / 3 : ℝ) ^ (n₀ + 2) * (-3 / 4 : ℝ) : ℝ) : ℂ) := by
              simp only [f, α, β, heqI, hb1_1, pow_one]; push_cast; ring
            rw [hf1, Complex.I_mul_re, Complex.ofReal_im, neg_zero]
        have hre_sum : (f n₀ + f (n₀ + 1)).re = (1 / 3 : ℝ) * (1 / 3 : ℝ) ^ n₀ := by
          rw [Complex.add_re, hf0, Complex.ofReal_re, hre_f1, add_zero]
        have hre_le : (1 / 3 : ℝ) * (1 / 3 : ℝ) ^ n₀ ≤ ‖f n₀ + f (n₀ + 1)‖ := by
          rw [← hre_sum]; exact Complex.re_le_norm _
        linarith
  have hnorm_ge : (1 / 72 : ℝ) * (1 / 3 : ℝ) ^ n₀ ≤ ‖terdragonSeries (1 / 3) (-1 / 4) δ‖ := by
    rw [terdragonSeries_def]
    change (1 / 72 : ℝ) * (1 / 3 : ℝ) ^ n₀ ≤ ‖∑' n, f n‖
    rw [hsplit1, hsplit2]
    have htri := norm_sub_norm_le (f n₀ + f (n₀ + 1)) (-(∑' m, f (m + (n₀ + 2))))
    rw [sub_neg_eq_add, norm_neg] at htri
    linarith
  have hpos : 0 < (1 / 72 : ℝ) * (1 / 3 : ℝ) ^ n₀ := by positivity
  linarith

/-- **Counterexample to literal Theorem 3.3**: for $\alpha = 1/3$, $\beta = -1/4$, and
$\theta = \pi/2$ ($p = 4, q = 1$), all standing and local hypotheses hold
($|\alpha| < 1$, $|\beta| < 1$, $|\theta| = 2\pi \cdot 1 / 4 \le \pi$), yet
$\alpha \in T_{1,\alpha,\beta,\theta}$, $0 \notin T_{1,\alpha,\beta,\theta}$, and
$\mathcal{H}(T_{1,\alpha,\beta,\theta}) \neq T_{1,\alpha,\beta,\theta}$. -/
theorem terdragon_set_equation_counterexample :
    let α : ℂ := 1 / 3
    let β : ℂ := -1 / 4
    let θ : ℝ := Real.pi / 2
    α ≠ 0 ∧ ‖α‖ < 1 ∧ ‖β‖ < 1 ∧
      |θ| = 2 * Real.pi * (1 : ℕ) / (4 : ℕ) ∧ |θ| ≤ Real.pi ∧
      α ∈ terdragonNormalizedSet α β θ ∧
      (0 : ℂ) ∉ terdragonNormalizedSet α β θ ∧
      setHutchinsonOp (terdragonIFS α β θ) (terdragonNormalizedSet α β θ) ≠
        terdragonNormalizedSet α β θ := by
  dsimp only
  have hα_mem : (1 / 3 : ℂ) ∈ terdragonNormalizedSet (1 / 3) (-1 / 4) (Real.pi / 2) := by
    let δ₀ : ℕ → ℂ := seqCons 1 0
    have hδ₀_trc : SatisfiesTRC (Real.pi / 2) δ₀ :=
      satisfiesTRC_seqCons_one_of_isFirstNonzeroOne (satisfiesTRC_zero _) isFirstNonzeroOne_zero
    have hδ₀_first : HasFirstNonzeroOne δ₀ :=
      ⟨⟨0, one_ne_zero⟩, isFirstNonzeroOne_seqCons_one 0⟩
    have hb0 : binaryStaticSeq δ₀ 0 = 0 :=
      binaryStaticSeq_eq_zero_of_forall_gt_eq_zero fun j hj ↦ by
        cases j with
        | zero => omega
        | succ k => rfl
    refine ⟨δ₀, hδ₀_trc, hδ₀_first, ?_⟩
    rw [terdragonSeries_eq_add_tail (by norm_num) (by norm_num)
      (norm_le_one_of_satisfiesTRC hδ₀_trc), hb0]
    simp [δ₀]
  refine ⟨by norm_num, by norm_num, by norm_num, ?_, ?_, hα_mem, ?_, ?_⟩
  · rw [abs_of_pos (by positivity : 0 < Real.pi / 2)]
    push_cast; ring
  · rw [abs_of_pos (by positivity : 0 < Real.pi / 2)]
    linarith [Real.pi_pos]
  · rintro ⟨δ, hδ_trc, hδ_first, hz0⟩
    have hpos := norm_counterexample_series_pos hδ_trc hδ_first
    rw [hz0, norm_zero] at hpos
    exact lt_irrefl 0 hpos
  · intro heq
    have hmem : (1 / 3 : ℂ) ∈
        setHutchinsonOp (terdragonIFS (1 / 3) (-1 / 4) (Real.pi / 2))
          (terdragonNormalizedSet (1 / 3) (-1 / 4) (Real.pi / 2)) :=
      heq.symm ▸ hα_mem
    rcases mem_setHutchinsonOp_iff.mp hmem with ⟨i, z, ⟨δ, hδ_trc, hδ_first, rfl⟩, hzi⟩
    have hnorm_z : ‖terdragonSeries (1 / 3) (-1 / 4) δ‖ ≤ 1 / 2 :=
      norm_counterexample_series_le_half hδ_trc
    fin_cases i
    · change (1 / 3 : ℂ) * terdragonSeries (1 / 3) (-1 / 4) δ = 1 / 3 at hzi
      have hz1 : terdragonSeries (1 / 3) (-1 / 4) δ = 1 :=
        mul_left_cancel₀ (by norm_num : (1 / 3 : ℂ) ≠ 0) (hzi.trans (by norm_num))
      rw [hz1, norm_one] at hnorm_z
      linarith
    · change (1 / 3 * rotUnit (Real.pi / 2)) * terdragonSeries (1 / 3) (-1 / 4) δ + 1 / 3 =
        1 / 3 at hzi
      have hmul0 : (1 / 3 * rotUnit (Real.pi / 2)) * terdragonSeries (1 / 3) (-1 / 4) δ = 0 := by
        linear_combination hzi
      have hcoeff_ne : (1 / 3 : ℂ) * rotUnit (Real.pi / 2) ≠ 0 :=
        mul_ne_zero (by norm_num) (rotUnit_ne_zero _)
      have hz0 : terdragonSeries (1 / 3) (-1 / 4) δ = 0 :=
        (mul_eq_zero.mp hmul0).resolve_left hcoeff_ne
      have hpos := norm_counterexample_series_pos hδ_trc hδ_first
      rw [hz0, norm_zero] at hpos
      exact lt_irrefl 0 hpos
    · change (1 / 3 : ℂ) * terdragonSeries (1 / 3) (-1 / 4) δ + (-1 / 4) = 1 / 3 at hzi
      have hz74 : terdragonSeries (1 / 3) (-1 / 4) δ = 7 / 4 := by
        linear_combination (3 : ℂ) * hzi
      rw [hz74] at hnorm_z
      have h74 : ‖(7 / 4 : ℂ)‖ = 7 / 4 := by norm_num
      linarith

/-- Explicit negated-universal refutation of literal Theorem 3.3 under all standing and local
hypotheses. -/
theorem not_terdragon_set_equation :
    ¬ (∀ (α β : ℂ) (θ : ℝ) (p q : ℕ), α ≠ 0 → ‖α‖ < 1 → ‖β‖ < 1 → 0 < p → 0 < q →
      |θ| = 2 * Real.pi * (q : ℝ) / (p : ℝ) → |θ| ≤ Real.pi →
      setHutchinsonOp (terdragonIFS α β θ) (terdragonNormalizedSet α β θ) =
        terdragonNormalizedSet α β θ) := by
  intro hall
  obtain ⟨hα0, hα, hβ, hθ, hθ_le, _, _, hne⟩ := terdragon_set_equation_counterexample
  exact hne (hall (1 / 3) (-1 / 4) (Real.pi / 2) 4 1 hα0 hα hβ (by decide) (by decide) hθ hθ_le)

/-- **Counterexample under the zero-inclusive convention**: even when $\delta = 0$ is included via
`IsFirstNonzeroOne` (`terdragonNormalizedZeroSet`), at $\alpha = 1/3$, $\beta = -1/4$,
$\theta = \pi/2$ ($p = 4, q = 1$), we have $0 \in T_{1,\alpha,\beta,\theta}^{(0)}$,
$\beta = \Psi_3(0) \in \mathcal{H}(T_{1,\alpha,\beta,\theta}^{(0)})$, and
$\beta \notin T_{1,\alpha,\beta,\theta}^{(0)}$, so the set equation still fails. -/
theorem terdragon_with_zero_set_equation_counterexample :
    let α : ℂ := 1 / 3
    let β : ℂ := -1 / 4
    let θ : ℝ := Real.pi / 2
    α ≠ 0 ∧ ‖α‖ < 1 ∧ ‖β‖ < 1 ∧
      |θ| = 2 * Real.pi * (1 : ℕ) / (4 : ℕ) ∧ |θ| ≤ Real.pi ∧
      (0 : ℂ) ∈ terdragonNormalizedZeroSet α β θ ∧
      β ∈ setHutchinsonOp (terdragonIFS α β θ) (terdragonNormalizedZeroSet α β θ) ∧
      β ∉ terdragonNormalizedZeroSet α β θ ∧
      setHutchinsonOp (terdragonIFS α β θ) (terdragonNormalizedZeroSet α β θ) ≠
        terdragonNormalizedZeroSet α β θ := by
  dsimp only
  have h0_mem : (0 : ℂ) ∈ terdragonNormalizedZeroSet (1 / 3) (-1 / 4) (Real.pi / 2) := by
    rw [terdragonNormalizedZeroSet_eq_insert_zero]
    exact Set.mem_insert 0 _
  have hβ_hutch :
      (-1 / 4 : ℂ) ∈
        setHutchinsonOp (terdragonIFS (1 / 3) (-1 / 4) (Real.pi / 2))
          (terdragonNormalizedZeroSet (1 / 3) (-1 / 4) (Real.pi / 2)) :=
    mem_setHutchinsonOp_iff.mpr ⟨2, 0, h0_mem, by simp⟩
  have hβ_not_mem :
      (-1 / 4 : ℂ) ∉ terdragonNormalizedZeroSet (1 / 3) (-1 / 4) (Real.pi / 2) := by
    rw [terdragonNormalizedZeroSet_eq_insert_zero, Set.mem_insert_iff]
    rintro (h0 | ⟨δ, hδ_trc, hδ_first, hseries⟩)
    · norm_num at h0
    · have htail_trc : SatisfiesTRC (Real.pi / 2) (seqTail δ) := satisfiesTRC_seqTail hδ_trc
      have htail_norm : ‖terdragonSeries (1 / 3) (-1 / 4) (seqTail δ)‖ ≤ 1 / 2 :=
        norm_counterexample_series_le_half htail_trc
      rw [terdragonSeries_eq_add_tail (by norm_num) (by norm_num)
        (norm_le_one_of_satisfiesTRC hδ_trc)] at hseries
      rcases apply_zero_eq_zero_or_one_of_isFirstNonzeroOne hδ_first.2 with h0 | h1
      · rw [h0, zero_mul, zero_mul, zero_add] at hseries
        have hnorm_eq := congrArg norm hseries
        rw [norm_mul] at hnorm_eq
        have h13 : ‖(1 / 3 : ℂ)‖ = 1 / 3 := by norm_num
        have h14 : ‖(-1 / 4 : ℂ)‖ = 1 / 4 := by norm_num
        rw [h13, h14] at hnorm_eq
        linarith
      · rcases binaryStaticSeq_eq_zero_or_one δ 0 with hb0 | hb1
        · rw [h1, hb0, pow_zero, one_mul, mul_one] at hseries
          have hre_eq := congrArg Complex.re hseries
          rw [Complex.add_re, Complex.mul_re] at hre_eq
          have hre_tail : -(1 / 2 : ℝ) ≤ (terdragonSeries (1 / 3) (-1 / 4) (seqTail δ)).re := by
            have := neg_abs_le (terdragonSeries (1 / 3) (-1 / 4) (seqTail δ)).re
            have := (Complex.abs_re_le_norm (terdragonSeries (1 / 3) (-1 / 4) (seqTail δ))).trans
              htail_norm
            linarith
          norm_num at hre_eq
          linarith
        · have hdiv13 : (-1 / 4 : ℂ) / (1 / 3 : ℂ) = -3 / 4 := by norm_num
          rw [h1, hb1, pow_one, one_mul, hdiv13] at hseries
          have htail0 : terdragonSeries (1 / 3) (-1 / 4) (seqTail δ) = 0 := by
            have hmul0 : (1 / 3 : ℂ) * terdragonSeries (1 / 3) (-1 / 4) (seqTail δ) = 0 := by
              linear_combination hseries
            exact (mul_eq_zero.mp hmul0).resolve_left (by norm_num)
          have hpos := norm_counterexample_series_pos htail_trc
            (hasFirstNonzeroOne_seqTail_of_binaryStaticSeq_one h1 hb1)
          rw [htail0, norm_zero] at hpos
          exact lt_irrefl 0 hpos
  refine ⟨by norm_num, by norm_num, by norm_num, ?_, ?_, h0_mem, hβ_hutch, hβ_not_mem, ?_⟩
  · rw [abs_of_pos (by positivity : 0 < Real.pi / 2)]; push_cast; ring
  · rw [abs_of_pos (by positivity : 0 < Real.pi / 2)]; linarith [Real.pi_pos]
  · intro heq
    exact hβ_not_mem (heq ▸ hβ_hutch)

/-- Explicit negated-universal refutation of the set-valued self-similarity equation even for the
zero-inclusive normalized set `terdragonNormalizedZeroSet`. -/
theorem not_terdragon_with_zero_set_equation :
    ¬ (∀ (α β : ℂ) (θ : ℝ) (p q : ℕ), α ≠ 0 → ‖α‖ < 1 → ‖β‖ < 1 → 0 < p → 0 < q →
      |θ| = 2 * Real.pi * (q : ℝ) / (p : ℝ) → |θ| ≤ Real.pi →
      setHutchinsonOp (terdragonIFS α β θ) (terdragonNormalizedZeroSet α β θ) =
        terdragonNormalizedZeroSet α β θ) := by
  intro hall
  obtain ⟨hα0, hα, hβ, hθ, hθ_le, _, _, _, hne⟩ := terdragon_with_zero_set_equation_counterexample
  exact hne (hall (1 / 3) (-1 / 4) (Real.pi / 2) 4 1 hα0 hα hβ (by decide) (by decide) hθ hθ_le)

/-! ### Remark 3.5: Future-Dependence Discontinuity in the Product Topology -/

private noncomputable def seqSpike (k : ℕ) : ℕ → ℂ :=
  seqCons 1 (fun n ↦ if n = k then 1 else 0)

private lemma seqSpike_satisfiesTRC (θ : ℝ) (k : ℕ) : SatisfiesTRC θ (seqSpike k) := by
  refine ⟨?_, ?_⟩
  · rintro (_ | n)
    · exact one_mem_revolvingAlphabet θ
    · dsimp only [seqSpike, seqCons_succ]
      split_ifs
      · exact one_mem_revolvingAlphabet θ
      · exact zero_mem_revolvingAlphabet θ
  · intro n m hadj
    have hn_cases : n = 0 ∨ n = k + 1 := by
      cases n with
      | zero => exact Or.inl rfl
      | succ n' =>
        have hn' : (if n' = k then (1 : ℂ) else 0) ≠ 0 := hadj.2.1
        split_ifs at hn' with hnk
        · exact Or.inr (by omega)
        · exact absurd rfl hn'
    have hm_cases : m = 0 ∨ m = k + 1 := by
      cases m with
      | zero => exact Or.inl rfl
      | succ m' =>
        have hm' : (if m' = k then (1 : ℂ) else 0) ≠ 0 := hadj.2.2.1
        split_ifs at hm' with hmk
        · exact Or.inr (by omega)
        · exact absurd rfl hm'
    have hlt := hadj.1
    rcases hn_cases with rfl | rfl <;> rcases hm_cases with rfl | rfl <;> try omega
    left
    simp [seqSpike]

private lemma seqSpike_hasFirstNonzeroOne (k : ℕ) : HasFirstNonzeroOne (seqSpike k) :=
  ⟨⟨0, one_ne_zero⟩, isFirstNonzeroOne_seqCons_one _⟩

private lemma binaryStaticSeq_seqSpike_zero (k : ℕ) : binaryStaticSeq (seqSpike k) 0 = 1 := by
  have hadj : IsAdjacentNonzero (seqSpike k) 0 (k + 1) := by
    refine ⟨Nat.zero_lt_succ k, one_ne_zero, by simp [seqSpike], fun j hj0 hjk ↦ ?_⟩
    cases j with
    | zero => omega
    | succ m =>
      have hm_ne : m ≠ k := by omega
      simp [seqSpike, hm_ne]
  exact (binaryStaticSeq_eq_one_iff_of_isAdjacentNonzero hadj).mpr (by simp [seqSpike])

private lemma tendsto_seqSpike_subtype (θ : ℝ) :
    Filter.Tendsto
      (fun k : ℕ ↦
        (⟨seqSpike k, seqSpike_satisfiesTRC θ k, seqSpike_hasFirstNonzeroOne k⟩ :
          {δ : ℕ → ℂ // SatisfiesTRC θ δ ∧ HasFirstNonzeroOne δ}))
      Filter.atTop
      (nhds
        ⟨seqCons 1 0,
          satisfiesTRC_seqCons_one_of_isFirstNonzeroOne (satisfiesTRC_zero θ)
            isFirstNonzeroOne_zero,
          ⟨⟨0, one_ne_zero⟩, isFirstNonzeroOne_seqCons_one 0⟩⟩) := by
  rw [tendsto_subtype_rng, tendsto_pi_nhds]
  intro n
  cases n with
  | zero => exact tendsto_const_nhds
  | succ m =>
    refine tendsto_atTop_of_eventually_const (i₀ := m + 1) fun k hk ↦ ?_
    have hm_ne : m ≠ k := by omega
    simp [seqSpike, hm_ne]

/-- **Remark 3.5 (BSS future-dependence discontinuity)**: in the product topology on
$\{\delta \in W^3_\theta : \mathrm{HasFirstNonzeroOne}\,\delta\}$, the initial Binary Static
Sequence entry $\delta \mapsto b_\Sigma(0)$ is everywhere discontinuous (in particular,
discontinuous at $(1, 0, 0, \dots)$). -/
theorem not_continuous_binaryStaticSeq_zero (θ : ℝ) :
    ¬ Continuous
      (fun δ : {δ : ℕ → ℂ // SatisfiesTRC θ δ ∧ HasFirstNonzeroOne δ} ↦
        binaryStaticSeq δ.1 0) := by
  intro hcont
  have ht1 : Filter.Tendsto (fun k : ℕ ↦ binaryStaticSeq (seqSpike k) 0) Filter.atTop (nhds 1) := by
    simp [binaryStaticSeq_seqSpike_zero]
  have ht0 : Filter.Tendsto (fun k : ℕ ↦ binaryStaticSeq (seqSpike k) 0) Filter.atTop (nhds 0) := by
    have hb0 : binaryStaticSeq (seqCons 1 0) 0 = 0 :=
      binaryStaticSeq_eq_zero_of_forall_gt_eq_zero fun j hj ↦ by
        cases j with
        | zero => omega
        | succ m => rfl
    simpa [hb0] using hcont.continuousAt.tendsto.comp (tendsto_seqSpike_subtype θ)
  exact absurd (tendsto_nhds_unique ht1 ht0) (by decide)

/-- **Remark 3.5 (Series evaluation discontinuity)**: whenever $\alpha \neq 0$, $|\alpha| < 1$,
$|\beta| < 1$, and $\alpha \neq \beta$, the Terdragon series evaluation map
$\delta \mapsto \sum_{n=1}^\infty \delta_n \alpha^n (\beta/\alpha)^{b_\Sigma(n)}$ is not continuous
in the product topology on $\{\delta \in W^3_\theta : \mathrm{HasFirstNonzeroOne}\,\delta\}$. -/
theorem not_continuous_terdragonSeries {α β : ℂ} (hα0 : α ≠ 0) (hα : ‖α‖ < 1) (hβ : ‖β‖ < 1)
    (hαβ : α ≠ β) (θ : ℝ) :
    ¬ Continuous
      (fun δ : {δ : ℕ → ℂ // SatisfiesTRC θ δ ∧ HasFirstNonzeroOne δ} ↦
        terdragonSeries α β δ.1) := by
  intro hcont
  have heval : ∀ k : ℕ, terdragonSeries α β (seqSpike k) = β + α ^ (k + 2) := by
    intro k
    rw [terdragonSeries_eq_add_tail hα hβ
      (norm_le_one_of_satisfiesTRC (seqSpike_satisfiesTRC θ k)),
      binaryStaticSeq_seqSpike_zero]
    have htail :
        terdragonSeries α β (seqTail (seqSpike k)) = α ^ (k + 1) := by
      have hb_k : binaryStaticSeq (fun n ↦ if n = k then 1 else 0) k = 0 :=
        binaryStaticSeq_eq_zero_of_forall_gt_eq_zero fun j hjk ↦ by
          have hj_ne : j ≠ k := by omega
          simp [hj_ne]
      dsimp only [seqSpike]
      rw [seqTail_seqCons, terdragonSeries_def, tsum_eq_single k]
      · simp [hb_k]
      · intro n hn
        simp [hn]
    rw [htail]
    simp only [seqSpike, seqCons_zero, one_mul, pow_one]
    rw [mul_div_cancel₀ _ hα0, pow_succ']
    ring
  have ht_beta : Filter.Tendsto (fun k : ℕ ↦ terdragonSeries α β (seqSpike k)) Filter.atTop
      (nhds β) := by
    simp_rw [heval]
    have hpow : Filter.Tendsto (fun k : ℕ ↦ α ^ (k + 2)) Filter.atTop (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      simp_rw [norm_pow]
      exact (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg α) hα).comp
        (Filter.tendsto_add_atTop_nat 2)
    simpa using tendsto_const_nhds.add hpow
  have ht_alpha : Filter.Tendsto (fun k : ℕ ↦ terdragonSeries α β (seqSpike k)) Filter.atTop
      (nhds α) := by
    have h0 : terdragonSeries α β (seqCons 1 0) = α := by
      have hb0 : binaryStaticSeq (seqCons 1 0) 0 = 0 :=
        binaryStaticSeq_eq_zero_of_forall_gt_eq_zero fun j hj ↦ by
          cases j with
          | zero => omega
          | succ m => rfl
      rw [terdragonSeries_eq_add_tail hα hβ
        (norm_le_one_of_satisfiesTRC
          (satisfiesTRC_seqCons_one_of_isFirstNonzeroOne (satisfiesTRC_zero θ)
            isFirstNonzeroOne_zero)), hb0]
      simp
    conv_rhs => rw [← h0]
    exact hcont.continuousAt.tendsto.comp (tendsto_seqSpike_subtype θ)
  exact hαβ (tendsto_nhds_unique ht_alpha ht_beta)

end Papers.arxiv_2106_10549
