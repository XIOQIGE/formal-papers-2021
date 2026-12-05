module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher Ryba,
   "Kronecker Comultiplication of Stable Characters and Restriction From S_{mn} to S_m x S_n",
   arXiv:2112.01456, https://arxiv.org/abs/2112.01456. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_01456.StableRowTransition

/-!
# Inverse Row-Prepended Basis Transition Matrix $N_{\mu, \lambda}^{(i)}(n)$ (Proposition 5.2)

Formalization of Proposition 5.2 from Section 5 of Christopher Ryba, *Kronecker Comultiplication
of Stable Characters and Restriction From $S_{mn}$ to $S_m \times S_n$* (`arXiv:2112.01456`):

- `schurToStableRowCoeff mu lam i n` ($N_{\mu, \lambda}^{(i)}(n)$) and
  `schurToStableRowLimit mu lam i` ($N_{\mu, \lambda}^{(i)}$) via
  $s_{\mu[n]} = \sum_{i, \lambda} N_{\mu, \lambda}^{(i)}(n) \tilde{s}_{\lambda[n-i]}$, with
  triangular inversion against $M_{\lambda, \mu}^{(j)}(n - i)$, stabilization for
  $n \ge 2|\lambda| + 7i$, vanishing for $i < 0$, $N_{\mu, \lambda}^{(0)} = \delta_{\mu, \lambda}$,
  and off-diagonal support $\lvert |\mu| - |\lambda| \rvert \le 2i$.

## Source correspondence

- Proposition 5.2 (`kron_comult.tex`, lines 485–541): `schurToStableRowCoeff`,
  `schurToStableRowLimit`, `stableSchur_prependRowPartition_eq_sum`,
  `schurToStableRowCoeff_of_neg`, `schurToStableRowCoeff_zero`,
  `schurToStableRowCoeff_eq_limit_of_le`, `schurToStableRowLimit_eq_zero_of_lt`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_01456

open DirectSum Finset MvPolynomial TauCeti TauCeti.SymmetricFunction TensorProduct YoungDiagram

/-! ### 3. Proposition 5.2: Inverse transition from $s_{\mu[n]}$ to $\tilde{s}_{\lambda[n - i]}$ -/

section Proposition52

private noncomputable def schurToStableRowCoeffNat (mu lam : YoungDiagram) : ℕ → ℕ → ℚ
  | 0, n => @dite _ (CanPrependRow mu n ∧ CanPrependRow lam n) (Classical.propDecidable _)
      (fun _ ↦ @ite _ (mu = lam) (Classical.propDecidable _) 1 0) (fun _ ↦ 0)
  | k + 1, n => @dite _ (CanPrependRow mu n ∧ k + 1 ≤ n ∧ CanPrependRow lam (n - (k + 1)))
      (Classical.propDecidable _)
      (fun _ ↦ - ∑ j ∈ (Finset.range (k + 1)).attach, ∑ ν ∈ diagramsOfCardLE (mu.card + 2 * j.1),
        schurToStableRowCoeffNat mu ν j.1 n *
          stableToSchurRowCoeff ν lam ((k + 1 - j.1 : ℕ) : ℤ) (n - j.1))
      (fun _ ↦ 0)
termination_by k _ => k
decreasing_by simp_wf; have hj := Finset.mem_range.mp j.2; omega

private theorem schurToStableRowCoeffNat_zero (mu lam : YoungDiagram) (n : ℕ) :
    schurToStableRowCoeffNat mu lam 0 n =
      @dite _ (CanPrependRow mu n ∧ CanPrependRow lam n) (Classical.propDecidable _)
        (fun _ ↦ @ite _ (mu = lam) (Classical.propDecidable _) 1 0) (fun _ ↦ 0) := by
  rw [schurToStableRowCoeffNat]

private theorem schurToStableRowCoeffNat_succ (mu lam : YoungDiagram) (k n : ℕ) :
    schurToStableRowCoeffNat mu lam (k + 1) n =
      if _ : CanPrependRow mu n ∧ k + 1 ≤ n ∧ CanPrependRow lam (n - (k + 1)) then
        - ∑ j ∈ Finset.range (k + 1), ∑ ν ∈ diagramsOfCardLE (mu.card + 2 * j),
            schurToStableRowCoeffNat mu ν j n *
              stableToSchurRowCoeff ν lam ((k + 1 - j : ℕ) : ℤ) (n - j)
      else 0 := by
  rw [schurToStableRowCoeffNat]
  split_ifs with hcond
  · exact congrArg Neg.neg (Finset.sum_attach (Finset.range (k + 1)) fun j ↦
      ∑ ν ∈ diagramsOfCardLE (mu.card + 2 * j), schurToStableRowCoeffNat mu ν j n *
        stableToSchurRowCoeff ν lam ((k + 1 - j : ℕ) : ℤ) (n - j))
  · rfl

private theorem schurToStableRowCoeffNat_eq_zero_of_not_canPrependRow (mu lam : YoungDiagram)
    (k n : ℕ) (h : ¬ (CanPrependRow mu n ∧ k ≤ n ∧ CanPrependRow lam (n - k))) :
    schurToStableRowCoeffNat mu lam k n = 0 := by
  cases k with
  | zero => rw [schurToStableRowCoeffNat_zero, dite_eq_right]
            exact fun h0 ↦ h ⟨h0.1, Nat.zero_le n, by simpa using h0.2⟩
  | succ k => rw [schurToStableRowCoeffNat_succ, dite_eq_right h]

private theorem schurToStableRowCoeffNat_eq_zero_of_lt (mu lam : YoungDiagram) :
    ∀ (k n : ℕ), 2 * k < Int.natAbs ((lam.card : ℤ) - (mu.card : ℤ)) →
      schurToStableRowCoeffNat mu lam k n = 0 := by
  intro k; induction k using Nat.strong_induction_on generalizing mu lam with
  | ind k ih =>
    intro n hlt; cases k with
    | zero =>
      rw [schurToStableRowCoeffNat_zero]; split_ifs <;> first | rfl | (subst_vars; simp at hlt)
    | succ m =>
      rw [schurToStableRowCoeffNat_succ]; split_ifs with hcond
      · rw [neg_eq_zero]; refine Finset.sum_eq_zero fun j hj ↦ Finset.sum_eq_zero fun ν _ ↦ ?_
        have hjm : j < m + 1 := Finset.mem_range.mp hj
        by_cases h1 : 2 * j < Int.natAbs ((ν.card : ℤ) - (mu.card : ℤ))
        · rw [ih j hjm mu ν n h1, zero_mul]
        · have h1' : Int.natAbs ((ν.card : ℤ) - (mu.card : ℤ)) ≤ 2 * j := not_lt.mp h1
          have h2 : 2 * (m + 1 - j) < Int.natAbs ((lam.card : ℤ) - (ν.card : ℤ)) := by omega
          rw [stableToSchurRowCoeff_eq_zero_of_lt (Int.natCast_nonneg _) (n - j)
            (by simpa using h2), mul_zero]
      · rfl

/-- Inverse transition coefficient $N_{\mu, \lambda}^{(i)}(n)$ expressing $s_{\mu[n]}$ in the
row-prepended stable character basis $\{\tilde{s}_{\lambda[n - i]}\}$ (`kron_comult.tex`,
line 488). -/
noncomputable def schurToStableRowCoeff (mu lam : YoungDiagram) (i : ℤ) (n : ℕ) : ℚ :=
  if 0 ≤ i then schurToStableRowCoeffNat mu lam i.toNat n else 0

/-- Limiting inverse transition coefficient $N_{\mu, \lambda}^{(i)} = \lim_{n \to \infty}
N_{\mu, \lambda}^{(i)}(n)$, evaluated at the stabilization threshold $n = 2|\lambda| + 7i$
(`kron_comult.tex`, line 490). -/
noncomputable def schurToStableRowLimit (mu lam : YoungDiagram) (i : ℤ) : ℚ :=
  if 0 ≤ i then schurToStableRowCoeff mu lam i (2 * lam.card + 7 * i.toNat) else 0

/-- Definitional expansion of `schurToStableRowLimit`. -/
theorem schurToStableRowLimit_def (mu lam : YoungDiagram) (i : ℤ) :
    schurToStableRowLimit mu lam i =
      if 0 ≤ i then schurToStableRowCoeff mu lam i (2 * lam.card + 7 * i.toNat) else 0 := by rfl

/-- Vanishing of $N_{\mu, \lambda}^{(i)}(n)$ for $i < 0$ (Proposition 5.2). -/
@[simp] theorem schurToStableRowCoeff_of_neg (mu lam : YoungDiagram) {i : ℤ} (hi : i < 0)
    (n : ℕ) : schurToStableRowCoeff mu lam i n = 0 := by
  rw [schurToStableRowCoeff, ite_eq_right (not_le.mpr hi)]

/-- Vanishing of the limiting inverse coefficient $N_{\mu, \lambda}^{(i)}$ for $i < 0$
(Proposition 5.2). -/
@[simp] theorem schurToStableRowLimit_of_neg (mu lam : YoungDiagram) {i : ℤ} (hi : i < 0) :
    schurToStableRowLimit mu lam i = 0 := by
  rw [schurToStableRowLimit_def, ite_eq_right (not_le.mpr hi)]

/-- Degree-$0$ specialization $N_{\mu, \lambda}^{(0)}(n) = \delta_{\mu, \lambda}$ whenever
$\mu[n]$ is defined. -/
theorem schurToStableRowCoeff_zero_of_canPrependRow
    {mu : YoungDiagram} (lam : YoungDiagram) {n : ℕ} (hmu : CanPrependRow mu n) :
    schurToStableRowCoeff mu lam 0 n = @ite ℚ (mu = lam) (Classical.propDecidable _) 1 0 := by
  classical
  rw [schurToStableRowCoeff, ite_eq_left le_rfl, Int.toNat_zero, schurToStableRowCoeffNat_zero]
  by_cases heq : mu = lam
  · subst heq; rw [ite_eq_left rfl, dite_eq_left ⟨hmu, hmu⟩]
  · rw [ite_eq_right heq]; split_ifs <;> simp

/-- Degree-$0$ specialization $N_{\mu, \lambda}^{(0)}(n) = \delta_{\mu, \lambda}$ for
$n \ge 2|\mu|$ (Proposition 5.2). -/
theorem schurToStableRowCoeff_zero
    {mu : YoungDiagram} (lam : YoungDiagram) {n : ℕ} (hn : 2 * mu.card ≤ n) :
    schurToStableRowCoeff mu lam 0 n = @ite ℚ (mu = lam) (Classical.propDecidable _) 1 0 :=
  schurToStableRowCoeff_zero_of_canPrependRow lam (canPrependRow_of_two_mul_le hn)

/-- Degree-$0$ specialization of the limiting inverse coefficient:
$N_{\mu, \lambda}^{(0)} = \delta_{\mu, \lambda}$ (Proposition 5.2). -/
@[simp] theorem schurToStableRowLimit_zero (mu lam : YoungDiagram) :
    schurToStableRowLimit mu lam 0 = @ite ℚ (mu = lam) (Classical.propDecidable _) 1 0 := by
  classical
  rw [schurToStableRowLimit_def, ite_eq_left le_rfl, Int.toNat_zero, mul_zero, add_zero]
  by_cases heq : mu = lam
  · subst heq; rw [schurToStableRowCoeff_zero mu le_rfl, ite_eq_left rfl]
  · rw [ite_eq_right heq]
    by_cases hmu : CanPrependRow mu (2 * lam.card)
    · rw [schurToStableRowCoeff_zero_of_canPrependRow lam hmu, ite_eq_right heq]
    · rw [schurToStableRowCoeff, ite_eq_left le_rfl, Int.toNat_zero,
        schurToStableRowCoeffNat_eq_zero_of_not_canPrependRow]
      exact fun h ↦ hmu h.1

/-- Recursive defining equation for $N_{\mu, \lambda}^{(k + 1)}(n)$ (Proposition 5.2). -/
theorem schurToStableRowCoeff_succ (mu lam : YoungDiagram) (k n : ℕ) :
    schurToStableRowCoeff mu lam ((k + 1 : ℕ) : ℤ) n =
      if _ : CanPrependRow mu n ∧ k + 1 ≤ n ∧ CanPrependRow lam (n - (k + 1)) then
        - ∑ j ∈ Finset.range (k + 1), ∑ ν ∈ diagramsOfCardLE (mu.card + 2 * j),
            schurToStableRowCoeff mu ν (j : ℤ) n *
              stableToSchurRowCoeff ν lam ((k + 1 - j : ℕ) : ℤ) (n - j)
      else 0 := by
  rw [schurToStableRowCoeff, ite_eq_left (Int.natCast_nonneg _), Int.toNat_natCast,
    schurToStableRowCoeffNat_succ]
  split_ifs with hcond
  · refine congrArg Neg.neg (Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun ν _ ↦ ?_)
    rw [schurToStableRowCoeff, ite_eq_left (Int.natCast_nonneg j), Int.toNat_natCast]
  · rfl

/-- Off-diagonal support bound for $N_{\mu, \lambda}^{(i)}(n)$ (Proposition 5.2): for $i \ge 0$,
$N_{\mu, \lambda}^{(i)}(n) = 0$ unless $\lvert |\lambda| - |\mu| \rvert \le 2i$. -/
theorem schurToStableRowCoeff_eq_zero_of_lt (mu lam : YoungDiagram) {i : ℤ} (hi : 0 ≤ i)
    (n : ℕ) (hlt : 2 * i.toNat < Int.natAbs ((lam.card : ℤ) - (mu.card : ℤ))) :
    schurToStableRowCoeff mu lam i n = 0 := by
  rw [schurToStableRowCoeff, ite_eq_left hi]
  exact schurToStableRowCoeffNat_eq_zero_of_lt mu lam i.toNat n hlt

/-- Off-diagonal support bound for the limiting inverse coefficient $N_{\mu, \lambda}^{(i)}$
(Proposition 5.2): $N_{\mu, \lambda}^{(i)} = 0$ unless
$\lvert |\lambda| - |\mu| \rvert \le 2i$. -/
theorem schurToStableRowLimit_eq_zero_of_lt (mu lam : YoungDiagram) {i : ℤ}
    (hlt : 2 * i.toNat < Int.natAbs ((lam.card : ℤ) - (mu.card : ℤ))) :
    schurToStableRowLimit mu lam i = 0 := by
  by_cases hi : 0 ≤ i
  · rw [schurToStableRowLimit_def, ite_eq_left hi]
    exact schurToStableRowCoeff_eq_zero_of_lt mu lam hi _ hlt
  · exact schurToStableRowLimit_of_neg mu lam (not_le.mp hi)

/-- **Stabilization of $N_{\mu, \lambda}^{(i)}(n)$ (Proposition 5.2)**: for $i \ge 0$ and
$n \ge 2|\lambda| + 7i$, $N_{\mu, \lambda}^{(i)}(n) = N_{\mu, \lambda}^{(i)}$. -/
theorem schurToStableRowCoeff_eq_limit_of_le (mu lam : YoungDiagram) {i : ℤ} (hi : 0 ≤ i)
    {n : ℕ} (hn : 2 * lam.card + 7 * i.toNat ≤ n) :
    schurToStableRowCoeff mu lam i n = schurToStableRowLimit mu lam i := by
  classical
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hi
  rw [schurToStableRowLimit_def, ite_eq_left (Int.natCast_nonneg k)]
  simp only [Int.toNat_natCast] at hn ⊢
  induction k using Nat.strong_induction_on generalizing mu lam n with
  | ind k ih =>
    cases k with
    | zero =>
      simp only [Nat.cast_zero, mul_zero, add_zero] at hn ⊢
      by_cases heq : mu = lam
      · subst heq; rw [schurToStableRowCoeff_zero mu hn, schurToStableRowCoeff_zero mu le_rfl]
      · have h0 : ∀ m, schurToStableRowCoeff mu lam 0 m = 0 := fun m ↦ by
          by_cases hmu : CanPrependRow mu m
          · rw [schurToStableRowCoeff_zero_of_canPrependRow lam hmu, ite_eq_right heq]
          · rw [schurToStableRowCoeff, ite_eq_left le_rfl, Int.toNat_zero,
              schurToStableRowCoeffNat_eq_zero_of_not_canPrependRow]
            exact fun h ↦ hmu h.1
        rw [h0 n, h0 (2 * lam.card)]
    | succ m =>
      by_cases hsupp : 2 * (m + 1) < Int.natAbs ((lam.card : ℤ) - (mu.card : ℤ))
      · have hz := fun m' ↦ schurToStableRowCoeff_eq_zero_of_lt mu lam (Int.natCast_nonneg _) m'
          (by simpa using hsupp)
        rw [hz n, hz (2 * lam.card + 7 * (m + 1))]
      · have hsupp_le := not_lt.mp hsupp
        have hmu_le : mu.card ≤ lam.card + 2 * (m + 1) := by omega
        have hval : ∀ m', 2 * lam.card + 7 * (m + 1) ≤ m' →
            schurToStableRowCoeff mu lam ((m + 1 : ℕ) : ℤ) m' =
              - ∑ j ∈ Finset.range (m + 1), ∑ ν ∈ diagramsOfCardLE (mu.card + 2 * j),
                  schurToStableRowLimit mu ν (j : ℤ) *
                    stableToSchurRowLimit ν lam ((m + 1 - j : ℕ) : ℤ) := fun m' hm' ↦ by
          rw [schurToStableRowCoeff_succ, dite_eq_left ⟨canPrependRow_of_two_mul_le (by omega),
            by omega, canPrependRow_of_two_mul_le (by omega)⟩]
          congr 1; refine Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr rfl fun ν _ ↦ ?_
          have hjm : j < m + 1 := Finset.mem_range.mp hj
          by_cases hν_supp : 2 * (m + 1 - j) < Int.natAbs ((lam.card : ℤ) - (ν.card : ℤ))
          · rw [stableToSchurRowCoeff_eq_zero_of_lt (Int.natCast_nonneg _) (m' - j)
                (by simpa using hν_supp),
              stableToSchurRowLimit_eq_zero_of_lt (by simpa using hν_supp), mul_zero, mul_zero]
          · have hν_supp_le := not_lt.mp hν_supp
            have hν_le : ν.card ≤ lam.card + 2 * (m + 1 - j) := by omega
            rw [ih j hjm mu ν (n := m') (Int.natCast_nonneg j) (by omega),
              schurToStableRowLimit_def, ite_eq_left (Int.natCast_nonneg j), Int.toNat_natCast,
              stableToSchurRowCoeff_eq_limit_of_le (lam := ν) (mu := lam)
                (i := ((m + 1 - j : ℕ) : ℤ)) (Int.natCast_nonneg _) (n := m' - j)
                (by simp only [Int.toNat_natCast]; omega)]
        rw [hval n hn, hval (2 * lam.card + 7 * (m + 1)) le_rfl]

private theorem triangular_rowTransition_orthogonality [DecidableEq YoungDiagram]
    {mu τ : YoungDiagram} {n k : ℕ}
    (hmu : CanPrependRow mu n) (hkn : k ≤ n) (hτ : CanPrependRow τ (n - k)) :
    (∑ j ∈ Finset.range (k + 1), ∑ ν ∈ diagramsOfCardLE (n - j),
      if _ : CanPrependRow ν (n - j) then
        schurToStableRowCoeff mu ν (j : ℤ) n *
          stableToSchurRowCoeff ν τ ((k - j : ℕ) : ℤ) (n - j)
      else 0) =
      if k = 0 ∧ mu = τ then 1 else 0 := by
  trans (∑ j ∈ Finset.range (k + 1), ∑ ν ∈ diagramsOfCardLE (mu.card + 2 * j),
      schurToStableRowCoeff mu ν (j : ℤ) n *
        stableToSchurRowCoeff ν τ ((k - j : ℕ) : ℤ) (n - j))
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    let U := diagramsOfCardLE (n - j) ∪ diagramsOfCardLE (mu.card + 2 * j)
    trans (∑ ν ∈ U, schurToStableRowCoeff mu ν (j : ℤ) n *
      stableToSchurRowCoeff ν τ ((k - j : ℕ) : ℤ) (n - j))
    · rw [← Finset.sum_subset (s₁ := diagramsOfCardLE (n - j)) (s₂ := U)
        Finset.subset_union_left]
      · refine Finset.sum_congr rfl fun ν _ ↦ ?_
        split_ifs with hν
        · rfl
        · rw [stableToSchurRowCoeff_of_not_canPrependRow_left τ _ hν, mul_zero]
      · intro ν _ hnot; by_cases hν : CanPrependRow ν (n - j)
        · exact absurd (mem_diagramsOfCardLE.mpr hν.card_le) hnot
        · rw [stableToSchurRowCoeff_of_not_canPrependRow_left τ _ hν, mul_zero]
    · symm; refine Finset.sum_subset (s₁ := diagramsOfCardLE (mu.card + 2 * j)) (s₂ := U)
        Finset.subset_union_right fun ν _ hnot ↦ ?_
      have hν_gt : mu.card + 2 * j < ν.card := by
        have := mt (@mem_diagramsOfCardLE ν (mu.card + 2 * j)).mpr hnot; omega
      rw [schurToStableRowCoeff_eq_zero_of_lt mu ν (Int.natCast_nonneg j) n
        (by simp only [Int.toNat_natCast]; omega), zero_mul]
  cases k with
  | zero =>
    simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, Nat.sub_zero,
      Nat.cast_zero, mul_zero, add_zero, true_and]
    rw [Finset.sum_eq_single mu]
    · rw [schurToStableRowCoeff_zero_of_canPrependRow mu hmu, ite_eq_left rfl, one_mul,
        stableToSchurRowCoeff_zero_of_canPrependRow τ hmu]
      split_ifs <;> rfl
    · intro ν _ hne; rw [schurToStableRowCoeff_zero_of_canPrependRow ν hmu,
        ite_eq_right hne.symm, zero_mul]
    · intro hnot; exact absurd (mem_diagramsOfCardLE.mpr le_rfl) hnot
  | succ m =>
    rw [ite_eq_right (fun h ↦ Nat.succ_ne_zero m h.1), Finset.sum_range_succ, Nat.sub_self,
      Nat.cast_zero]
    have hdiag : (∑ ν ∈ diagramsOfCardLE (mu.card + 2 * (m + 1)),
        schurToStableRowCoeff mu ν ((m + 1 : ℕ) : ℤ) n *
          stableToSchurRowCoeff ν τ 0 (n - (m + 1))) =
        schurToStableRowCoeff mu τ ((m + 1 : ℕ) : ℤ) n := by
      by_cases hτ_mem : τ ∈ diagramsOfCardLE (mu.card + 2 * (m + 1))
      · rw [Finset.sum_eq_single τ]
        · rw [stableToSchurRowCoeff_zero_of_canPrependRow τ hτ, ite_eq_left rfl, mul_one]
        · intro ν _ hne; by_cases hν : CanPrependRow ν (n - (m + 1))
          · rw [stableToSchurRowCoeff_zero_of_canPrependRow τ hν, ite_eq_right hne, mul_zero]
          · rw [stableToSchurRowCoeff_of_not_canPrependRow_left τ 0 hν, mul_zero]
        · exact fun hnot ↦ absurd hτ_mem hnot
      · have hτ_gt : mu.card + 2 * (m + 1) < τ.card := by
          have := mt (@mem_diagramsOfCardLE τ (mu.card + 2 * (m + 1))).mpr hτ_mem; omega
        rw [schurToStableRowCoeff_eq_zero_of_lt mu τ (Int.natCast_nonneg _) n
          (by simp only [Int.toNat_natCast]; omega)]
        refine Finset.sum_eq_zero fun ν hν_mem ↦ ?_
        have hν_card := mem_diagramsOfCardLE.mp hν_mem
        by_cases hν : CanPrependRow ν (n - (m + 1)) <;>
          simp [stableToSchurRowCoeff_zero_of_canPrependRow,
            stableToSchurRowCoeff_of_not_canPrependRow_left, hν, show ν ≠ τ by rintro rfl; omega]
    rw [hdiag, schurToStableRowCoeff_succ, dite_eq_left ⟨hmu, hkn, hτ⟩, add_neg_cancel]

private noncomputable def doubleRowTransitionTerm (mu : YoungDiagram) (n i r : ℕ) :
    SymmetricFunction ℚ :=
  ∑ lam ∈ diagramsOfCardLE (n - i), ∑ τ ∈ diagramsOfCardLE (n - (i + r)),
    if _ : CanPrependRow lam (n - i) then
      if hτ : CanPrependRow τ (n - (i + r)) then
        (schurToStableRowCoeff mu lam (i : ℤ) n * stableToSchurRowCoeff lam τ (r : ℤ) (n - i)) •
          DirectSum.of _ (n - (i + r)) (stableSchur ℚ (prependRowPartition τ (n - (i + r)) hτ))
      else 0
    else 0

private noncomputable def tripleRowTransitionTerm (mu : YoungDiagram) (n k j : ℕ)
    (lam τ : YoungDiagram) : SymmetricFunction ℚ :=
  if _ : CanPrependRow lam (n - j) then
    if hτ : CanPrependRow τ (n - k) then
      (schurToStableRowCoeff mu lam (j : ℤ) n *
        stableToSchurRowCoeff lam τ ((k - j : ℕ) : ℤ) (n - j)) •
        DirectSum.of _ (n - k) (stableSchur ℚ (prependRowPartition τ (n - k) hτ))
    else 0
  else 0

/-- **Inverse basis expansion of $s_{\mu[n]}$ in $\{\tilde{s}_{\lambda[n - i]}\}$
(Proposition 5.2)**: for any $\mu[n]$,
$s_{\mu[n]} = \sum_{i = 0}^n \sum_{\lambda} N_{\mu, \lambda}^{(i)}(n)
  \tilde{s}_{\lambda[n - i]}$. -/
theorem stableSchur_prependRowPartition_eq_sum {mu : YoungDiagram} {n : ℕ}
    (hmu : CanPrependRow mu n) :
    DirectSum.of _ n (stableSchur ℚ (prependRowPartition mu n hmu)) =
      ∑ i ∈ Finset.range (n + 1), ∑ lam ∈ diagramsOfCardLE (n - i),
        if hlam : CanPrependRow lam (n - i) then
          schurToStableRowCoeff mu lam (i : ℤ) n •
            stableCharSymm ℚ (prependRowPartition lam (n - i) hlam)
        else 0 := by
  classical
  symm
  trans (∑ i ∈ Finset.range (n + 1), ∑ r ∈ Finset.range (n - i + 1),
      doubleRowTransitionTerm mu n i r)
  · simp only [doubleRowTransitionTerm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun lam _ ↦ ?_
    by_cases hlam : CanPrependRow lam (n - i)
    · rw [dite_eq_left hlam, stableCharSymm_prependRowPartition_eq_sum hlam, Finset.smul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hsub_r : n - i - r = n - (i + r) := by omega
      rw [Finset.smul_sum]; refine Finset.sum_congr (by rw [hsub_r]) fun τ _ ↦ ?_
      rw [dite_eq_left hlam]; split_ifs with hτ₁ hτ₂
      · rw [smul_smul]; revert hτ₁ hτ₂; rw [hsub_r]; intro _ _; rfl
      · exfalso; rw [hsub_r] at *; contradiction
      · exfalso; rw [hsub_r] at *; contradiction
      · rw [smul_zero]
    · rw [dite_eq_right hlam]
      exact (Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun τ _ ↦ dite_eq_right hlam).symm
  trans (∑ k ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (k + 1),
      doubleRowTransitionTerm mu n j (k - j))
  · rw [← Finset.sum_sigma (f := fun p : Σ _ : ℕ, ℕ ↦ doubleRowTransitionTerm mu n p.1 p.2),
      ← Finset.sum_sigma (f := fun p : Σ _ : ℕ, ℕ ↦ doubleRowTransitionTerm mu n p.2 (p.1 - p.2))]
    refine Finset.sum_nbij (fun p : Σ _ : ℕ, ℕ ↦ (⟨p.1 + p.2, p.1⟩ : Σ _ : ℕ, ℕ))
      (fun p hp ↦ ?_) (fun ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ heq ↦ ?_) (fun ⟨k_q, j_q⟩ hq ↦ ?_) (fun p _ ↦ ?_)
    · simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢; exact ⟨by omega, by omega⟩
    · simp only [Sigma.mk.injEq, heq_eq_eq] at heq ⊢
      obtain ⟨hsum, hfst⟩ := heq; exact ⟨hfst, by omega⟩
    · simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range] at hq
      have hle : j_q ≤ k_q := Nat.lt_succ_iff.mp hq.2
      refine ⟨⟨j_q, k_q - j_q⟩, Finset.mem_coe.mpr (Finset.mem_sigma.mpr ?_), ?_⟩
      · simp only [Finset.mem_range]; exact ⟨by omega, by omega⟩
      · simp only [Sigma.mk.injEq, heq_eq_eq]; exact ⟨Nat.add_sub_of_le hle, trivial⟩
    · rw [Nat.add_sub_cancel_left]
  trans (∑ k ∈ Finset.range (n + 1), ∑ τ ∈ diagramsOfCardLE (n - k),
      if hτ : CanPrependRow τ (n - k) then
        (if k = 0 ∧ mu = τ then 1 else 0) •
          DirectSum.of _ (n - k) (stableSchur ℚ (prependRowPartition τ (n - k) hτ))
      else 0)
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    simp only [doubleRowTransitionTerm]
    have hnot_zero : ∀ j lam, j ∈ Finset.range (k + 1) →
        lam ∉ diagramsOfCardLE (n - j) →
        tripleRowTransitionTerm mu n k j lam = fun _ ↦ 0 := fun j lam _ hnot ↦ funext fun _ ↦
      dite_eq_right fun (hlam : CanPrependRow lam (n - j)) ↦
        absurd (mem_diagramsOfCardLE.mpr hlam.card_le) hnot
    have h1 : (∑ j ∈ Finset.range (k + 1), ∑ lam ∈ diagramsOfCardLE (n - j),
        ∑ τ ∈ diagramsOfCardLE (n - (j + (k - j))),
          if _ : CanPrependRow lam (n - j) then
            if hτ : CanPrependRow τ (n - (j + (k - j))) then
              (schurToStableRowCoeff mu lam (j : ℤ) n *
                stableToSchurRowCoeff lam τ ((k - j : ℕ) : ℤ) (n - j)) •
                DirectSum.of _ (n - (j + (k - j)))
                  (stableSchur ℚ (prependRowPartition τ (n - (j + (k - j))) hτ))
            else 0
          else 0) = ∑ j ∈ Finset.range (k + 1), ∑ lam ∈ diagramsOfCardLE n,
          ∑ τ ∈ diagramsOfCardLE (n - k), tripleRowTransitionTerm mu n k j lam τ := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjk : j + (k - j) = k := Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
      rw [← Finset.sum_subset (s₁ := diagramsOfCardLE (n - j)) (s₂ := diagramsOfCardLE n)
        (fun lam h ↦ mem_diagramsOfCardLE.mpr (by have := mem_diagramsOfCardLE.mp h; omega))]
      · refine Finset.sum_congr rfl fun lam _ ↦ Finset.sum_congr (by rw [hjk]) fun τ _ ↦ ?_
        dsimp only [tripleRowTransitionTerm]; split_ifs with hlam hτ₁ hτ₂
        · congr 1; have hsub : n - (j + (k - j)) = n - k := by rw [hjk]
          revert hτ₁ hτ₂; rw [hsub]; intro _ _; rfl
        · exfalso; rw [hjk] at *; contradiction
        · exfalso; rw [hjk] at *; contradiction
        · rfl
        · rfl
      · exact fun lam _ hnot ↦ Finset.sum_eq_zero fun τ _ ↦ congrFun (hnot_zero j lam hj hnot) τ
    have h2 : (∑ j ∈ Finset.range (k + 1), ∑ lam ∈ diagramsOfCardLE n,
        ∑ τ ∈ diagramsOfCardLE (n - k), tripleRowTransitionTerm mu n k j lam τ) =
        ∑ τ ∈ diagramsOfCardLE (n - k), ∑ j ∈ Finset.range (k + 1),
          ∑ lam ∈ diagramsOfCardLE (n - j), tripleRowTransitionTerm mu n k j lam τ := by
      rw [Finset.sum_comm]; conv_lhs => arg 2; ext lam; rw [Finset.sum_comm]
      rw [Finset.sum_comm]; conv_lhs => arg 2; ext τ; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun τ _ ↦ Finset.sum_congr rfl fun j hj ↦ ?_
      symm
      refine Finset.sum_subset (s₁ := diagramsOfCardLE (n - j)) (s₂ := diagramsOfCardLE n)
        (fun lam h ↦ mem_diagramsOfCardLE.mpr (by have := mem_diagramsOfCardLE.mp h; omega))
        fun lam _ hnot ↦ congrFun (hnot_zero j lam hj hnot) τ
    rw [h1, h2]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    by_cases hτ : CanPrependRow τ (n - k)
    · simp only [hτ, ↓reduceDIte]
      have hpull : (∑ j ∈ Finset.range (k + 1), ∑ lam ∈ diagramsOfCardLE (n - j),
          tripleRowTransitionTerm mu n k j lam τ) =
          (∑ j ∈ Finset.range (k + 1), ∑ lam ∈ diagramsOfCardLE (n - j),
            if _ : CanPrependRow lam (n - j) then
              schurToStableRowCoeff mu lam (j : ℤ) n *
                stableToSchurRowCoeff lam τ ((k - j : ℕ) : ℤ) (n - j)
            else 0) •
            DirectSum.of _ (n - k) (stableSchur ℚ (prependRowPartition τ (n - k) hτ)) := by
        simp only [Finset.sum_smul]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun lam _ ↦ ?_
        dsimp only [tripleRowTransitionTerm]; split_ifs <;> simp
      rw [hpull, triangular_rowTransition_orthogonality hmu hkn hτ]; split_ifs <;> simp
    · simp only [hτ, ↓reduceDIte]
      refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun lam _ ↦ ?_
      dsimp only [tripleRowTransitionTerm]; split_ifs <;> rfl
  rw [Finset.sum_eq_single 0]
  · simp only [Nat.sub_zero, true_and]; rw [Finset.sum_eq_single mu]
    · simp only [hmu, ↓reduceDIte, ↓reduceIte, one_smul]
    · intro τ _ hne; split_ifs with hτ heq <;>
        first | exact absurd heq.symm hne | rw [zero_smul] | rfl
    · intro hnot; exact absurd (mem_diagramsOfCardLE.mpr hmu.card_le) hnot
  · intro k _ hk0; refine Finset.sum_eq_zero fun τ _ ↦ ?_
    split_ifs with hτ hzero <;> first | exact absurd hzero.1 hk0 | rw [zero_smul] | rfl
  · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ n)) hnot

private noncomputable def schurToStableRowCoeffNatInt (mu lam : YoungDiagram) : ℕ → ℕ → ℤ
  | 0, n => @dite _ (CanPrependRow mu n ∧ CanPrependRow lam n) (Classical.propDecidable _)
      (fun _ ↦ @ite _ (mu = lam) (Classical.propDecidable _) 1 0) (fun _ ↦ 0)
  | k + 1, n => @dite _ (CanPrependRow mu n ∧ k + 1 ≤ n ∧ CanPrependRow lam (n - (k + 1)))
      (Classical.propDecidable _)
      (fun _ ↦ - ∑ j ∈ (Finset.range (k + 1)).attach, ∑ ν ∈ diagramsOfCardLE (mu.card + 2 * j.1),
        schurToStableRowCoeffNatInt mu ν j.1 n *
          stableToSchurRowCoeffInt ν lam ((k + 1 - j.1 : ℕ) : ℤ) (n - j.1))
      (fun _ ↦ 0)
termination_by k _ => k
decreasing_by simp_wf; have hj := Finset.mem_range.mp j.2; omega

private theorem intCast_schurToStableRowCoeffNatInt (mu lam : YoungDiagram) (k n : ℕ) :
    (schurToStableRowCoeffNatInt mu lam k n : ℚ) = schurToStableRowCoeffNat mu lam k n := by
  induction k using Nat.strong_induction_on generalizing mu lam with
  | ind k ih =>
    cases k with
    | zero =>
      rw [schurToStableRowCoeffNatInt, schurToStableRowCoeffNat_zero]
      split_ifs <;> simp
    | succ m =>
      rw [schurToStableRowCoeffNatInt, schurToStableRowCoeffNat_succ]
      split_ifs with hcond
      · push_cast
        congr 1
        rw [← Finset.sum_attach (Finset.range (m + 1))]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun ν _ ↦ ?_
        have hjm : j.1 < m + 1 := Finset.mem_range.mp j.2
        rw [ih j.1 hjm mu ν, intCast_stableToSchurRowCoeffInt]
      · rfl

/-- Integral inverse transition coefficient $N_{\mu, \lambda}^{(i)}(n) \in \mathbb{Z}$
expressing $s_{\mu[n]}$ in $\{\tilde{s}_{\lambda[n - i]}\}$ over $\mathbb{Z}$
(`kron_comult.tex`, line 488). -/
noncomputable def schurToStableRowCoeffInt (mu lam : YoungDiagram) (i : ℤ) (n : ℕ) : ℤ :=
  if 0 ≤ i then schurToStableRowCoeffNatInt mu lam i.toNat n else 0

/-- Casting `schurToStableRowCoeffInt` to `ℚ` recovers `schurToStableRowCoeff`. -/
@[simp] theorem intCast_schurToStableRowCoeffInt (mu lam : YoungDiagram) (i : ℤ) (n : ℕ) :
    (schurToStableRowCoeffInt mu lam i n : ℚ) = schurToStableRowCoeff mu lam i n := by
  rw [schurToStableRowCoeffInt, schurToStableRowCoeff]
  split_ifs with hi
  · exact intCast_schurToStableRowCoeffNatInt _ _ _ _
  · simp

/-- Integral limiting inverse transition coefficient $N_{\mu, \lambda}^{(i)} \in \mathbb{Z}$
(`kron_comult.tex`, line 490). -/
noncomputable def schurToStableRowLimitInt (mu lam : YoungDiagram) (i : ℤ) : ℤ :=
  if 0 ≤ i then schurToStableRowCoeffInt mu lam i (2 * lam.card + 7 * i.toNat) else 0

/-- Casting `schurToStableRowLimitInt` to `ℚ` recovers `schurToStableRowLimit`. -/
@[simp] theorem intCast_schurToStableRowLimitInt (mu lam : YoungDiagram) (i : ℤ) :
    (schurToStableRowLimitInt mu lam i : ℚ) = schurToStableRowLimit mu lam i := by
  rw [schurToStableRowLimitInt, schurToStableRowLimit_def]
  split_ifs with hi
  · exact intCast_schurToStableRowCoeffInt _ _ _ _
  · simp

/-- Degree-$0$ specialization of `schurToStableRowLimitInt`:
$N_{\mu, \lambda}^{(0)} = \delta_{\mu, \lambda}$ in $\mathbb{Z}$. -/
@[simp] theorem schurToStableRowLimitInt_zero (mu lam : YoungDiagram) :
    schurToStableRowLimitInt mu lam 0 = @ite ℤ (mu = lam) (Classical.propDecidable _) 1 0 := by
  refine Int.cast_injective (α := ℚ) ?_
  rw [intCast_schurToStableRowLimitInt, schurToStableRowLimit_zero]
  split_ifs <;> simp

/-- Stabilization of `schurToStableRowCoeffInt` for $i \ge 0$ and
$n \ge 2|\lambda| + 7i$. -/
theorem schurToStableRowCoeffInt_eq_limit_of_le (mu lam : YoungDiagram) {i : ℤ} (hi : 0 ≤ i)
    {n : ℕ} (hn : 2 * lam.card + 7 * i.toNat ≤ n) :
    schurToStableRowCoeffInt mu lam i n = schurToStableRowLimitInt mu lam i :=
  Int.cast_injective (α := ℚ) (by
    rw [intCast_schurToStableRowCoeffInt, intCast_schurToStableRowLimitInt]
    exact schurToStableRowCoeff_eq_limit_of_le mu lam hi hn)

/-- Off-diagonal support bound for `schurToStableRowLimitInt`. -/
theorem schurToStableRowLimitInt_eq_zero_of_lt (mu lam : YoungDiagram) {i : ℤ}
    (hlt : 2 * i.toNat < Int.natAbs ((lam.card : ℤ) - (mu.card : ℤ))) :
    schurToStableRowLimitInt mu lam i = 0 :=
  Int.cast_injective (α := ℚ) (by
    rw [intCast_schurToStableRowLimitInt, Int.cast_zero]
    exact schurToStableRowLimit_eq_zero_of_lt mu lam hlt)

end Proposition52

end Papers.arxiv_2112_01456
