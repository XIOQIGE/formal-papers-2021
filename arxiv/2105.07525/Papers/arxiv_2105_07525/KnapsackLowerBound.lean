module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tuomas Hakoniemi, "Monomial-size vs.
   Bit-complexity in Sums-of-Squares and Polynomial Calculus", arXiv:2105.07525,
   https://arxiv.org/abs/2105.07525. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_07525.Defs
public import Papers.arxiv_2105_07525.PseudoExpectation
public import Papers.arxiv_2105_07525.SizeDegree
import Papers.arxiv_2105_07525.KnapsackHarmonic
import Papers.arxiv_2105_07525.SizeDegreeAux
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Knapsack SOS Degree Lower Bound and `S`-Pseudoexpectations (Section 4)

This module gives an unconditional proof under standard Lean axioms of Grigoriev's (2001a) linear
SOS degree lower bound for `KNAPSACK(2n, n + ε)` (`0 < ε < 1`), and combines it with Corollary 1
(`exp_le_significantMonomials_card`) and Theorem 2
(`not_sosRefutableOver_iff_nonempty_sPseudoExpectation`) to obtain the `S`-pseudoexpectation
existence result of Section 4 of `arXiv:2105.07525`.

## Main definitions

* `Papers.arxiv_2105_07525.knapsackSizeThreshold`: the threshold
  `s_n = exp((2n - 5)^2 / (32 (2n + 1)))` from Section 4 (`ArXiv_Version.tex:327`).

## Main results

* `Papers.arxiv_2105_07525.not_sosRefutableInDegree_knapsack`: for every `n ≥ 1` and
  `0 < ε < 1`, `KNAPSACK(2n, n + ε)` has no SOS refutation of degree at most `2n`.
* `Papers.arxiv_2105_07525.knapsack_significantMonomials_ge`: for every `n ≥ 3` and `0 < ε < 1`,
  every SOS refutation of `KNAPSACK(2n, n + ε)` has at least `s_n` distinct significant monomials.
* `Papers.arxiv_2105_07525.exists_sPseudoExpectation_knapsack`: for every `n ≥ 3`, `0 < ε < 1`,
  and finite `S` with `0 ∈ S` and `|S| < s_n`, there exists an `S`-pseudoexpectation for
  `KNAPSACK(2n, n + ε)`.
-/

public section

namespace Papers.arxiv_2105_07525

open MvPolynomial Cslib.Logic.PL

/-- The Section 4 monomial-size threshold `s_n = exp((2n - 5)^2 / (32 (2n + 1)))`
(`ArXiv_Version.tex:327`). -/
noncomputable def knapsackSizeThreshold (n : ℕ) : ℝ :=
  Real.exp (((2 * (n : ℝ) - 5) ^ 2) / (32 * (2 * (n : ℝ) + 1)))

theorem knapsackSizeThreshold_eq (n : ℕ) :
    knapsackSizeThreshold n =
      Real.exp (((2 * (n : ℝ) - 5) ^ 2) / (32 * (2 * (n : ℝ) + 1))) := by rfl

section GrigorievPositivity

/-! ### Harmonic Vanishing, Binomial Inversion, and Exact Eigenvalues -/

/-- Harmonic vanishing: if `h` is homogeneous of degree `r` with `downOp h = 0`, then
`∑_{A, W ⊆ A} h A = 0` for every subset `W` of size `< r`. -/
private theorem harmonic_sum_superset_eq_zero {N r : ℕ} {h : Finset (Fin N) → ℝ}
    (hh : IsHomog r h) (hker : downOp h = 0) :
    ∀ (d : ℕ) (W : Finset (Fin N)), W.card + d + 1 = r →
      ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin N) => W ⊆ A), h A = 0 := by
  intro d
  induction d with
  | zero =>
    intro W hW
    have h0 : downOp h W = 0 := by rw [hker]; rfl
    have heq : ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin N) => W ⊆ A), h A = downOp h W := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter fun A => W ⊆ A)
        (fun A : Finset (Fin N) => A.card = r)]
      have hrest : ∑ A ∈ (Finset.univ.filter fun A => W ⊆ A).filter (fun A => A.card ≠ r),
          h A = 0 :=
        Finset.sum_eq_zero fun A hA => isHomog_iff.1 hh A (Finset.mem_filter.1 hA).2
      rw [hrest, add_zero, downOp_apply]
      symm
      refine Finset.sum_nbij (fun j => insert j W) ?_ ?_ ?_ ?_
      · intro j hj
        have hjW : j ∉ W := (Finset.mem_filter.1 hj).2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨Finset.subset_insert j W, by rw [Finset.card_insert_of_notMem hjW]; omega⟩
      · intro j₁ hj₁ j₂ _ heq
        dsimp only at heq
        have h1 : j₁ ∉ W := (Finset.mem_filter.1 hj₁).2
        have hmem : j₁ ∈ insert j₂ W := heq ▸ Finset.mem_insert_self j₁ W
        exact (Finset.mem_insert.1 hmem).resolve_right h1
      · intro A hA
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hA
        obtain ⟨hWA, hAr⟩ := hA
        have hcard : (A \ W).card = 1 := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.2 hWA]; omega
        obtain ⟨j, hj⟩ := Finset.card_pos.1 (by omega : 0 < (A \ W).card)
        obtain ⟨hjA, hjW⟩ := Finset.mem_sdiff.1 hj
        refine ⟨j, Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ j, hjW⟩), ?_⟩
        exact Finset.eq_of_subset_of_card_le (Finset.insert_subset_iff.2 ⟨hjA, hWA⟩)
          (by rw [Finset.card_insert_of_notMem hjW]; omega)
      · intro _ _; rfl
    rw [heq, h0]
  | succ d ih =>
    intro W hW
    have hdouble : ((d + 2 : ℕ) : ℝ) *
        (∑ A ∈ Finset.univ.filter (fun A : Finset (Fin N) => W ⊆ A), h A) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin N => j ∉ W),
          ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin N) => insert j W ⊆ A), h A := by
      have hswap :
          ∑ j ∈ Finset.univ.filter (fun j : Fin N => j ∉ W),
            ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin N) => insert j W ⊆ A), h A =
          ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin N) => W ⊆ A),
            ((A \ W).card : ℝ) * h A := by
        calc ∑ j ∈ Finset.univ.filter (fun j : Fin N => j ∉ W),
              ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin N) => insert j W ⊆ A), h A
            = ∑ j : Fin N, ∑ A : Finset (Fin N),
                if j ∉ W ∧ insert j W ⊆ A then h A else 0 := by
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun j _ => ?_
              by_cases hj : j ∉ W
              · simp [hj, Finset.sum_filter]
              · simp [hj]
          _ = ∑ A : Finset (Fin N), ∑ j : Fin N,
                if j ∉ W ∧ insert j W ⊆ A then h A else 0 := Finset.sum_comm
          _ = ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin N) => W ⊆ A),
                ((A \ W).card : ℝ) * h A := by
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun A _ => ?_
              by_cases hWA : W ⊆ A
              · rw [ite_eq_left hWA]
                have hf : Finset.univ.filter (fun j : Fin N => j ∉ W ∧ insert j W ⊆ A) =
                    A \ W := by
                  ext j
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
                    Finset.insert_subset_iff]
                  exact ⟨fun ⟨hjW, hjA, _⟩ => ⟨hjA, hjW⟩, fun ⟨hjA, hjW⟩ => ⟨hjW, hjA, hWA⟩⟩
                rw [← Finset.sum_filter, hf]
                simp
              · rw [ite_eq_right hWA]
                refine Finset.sum_eq_zero fun j _ => ?_
                rw [ite_eq_right]
                intro ⟨_, hsub⟩
                exact hWA ((Finset.subset_insert j W).trans hsub)
      rw [hswap, Finset.mul_sum]
      refine Finset.sum_congr rfl fun A hA => ?_
      by_cases hAr : A.card = r
      · have hWA : W ⊆ A := (Finset.mem_filter.1 hA).2
        have hsdiff : (A \ W).card = d + 2 := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.2 hWA]; omega
        rw [hsdiff]
      · rw [isHomog_iff.1 hh A hAr, mul_zero, mul_zero]
    have hzero : ∑ j ∈ Finset.univ.filter (fun j : Fin N => j ∉ W),
        ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin N) => insert j W ⊆ A), h A = 0 :=
      Finset.sum_eq_zero fun j hj => ih (insert j W) (by
        rw [Finset.card_insert_of_notMem (Finset.mem_filter.1 hj).2]; omega)
    rw [hzero] at hdouble
    have hpos : ((d + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    exact (mul_eq_zero.1 hdouble).resolve_left hpos

/-- Binomial inversion coefficients `α_u = ∑_{j ≤ u} (-1)^(u - j) C(u, j) F(j)`. -/
private def binomInvCoeff (F : ℕ → ℝ) (u : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (u + 1), (-1 : ℝ) ^ (u - j) * (Nat.choose u j : ℝ) * F j

private theorem binom_inversion_nat (F : ℕ → ℝ) (t : ℕ) :
    ∑ u ∈ Finset.range (t + 1), (Nat.choose t u : ℝ) * binomInvCoeff F u = F t := by
  have hinner : ∀ u ∈ Finset.range (t + 1),
      (Nat.choose t u : ℝ) * binomInvCoeff F u =
        ∑ j ∈ Finset.range (t + 1),
          if j ≤ u then (-1 : ℝ) ^ (u - j) * (Nat.choose t u : ℝ) * (Nat.choose u j : ℝ) * F j
          else 0 := by
    intro u hu
    unfold binomInvCoeff
    rw [Finset.mul_sum, ← Finset.sum_filter]
    have hfilt : (Finset.range (t + 1)).filter (fun j => j ≤ u) = Finset.range (u + 1) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range] at hu ⊢
      omega
    rw [hfilt]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
  have hterm : ∀ j ∈ Finset.range (t + 1),
      (∑ u ∈ Finset.range (t + 1),
        if j ≤ u then (-1 : ℝ) ^ (u - j) * (Nat.choose t u : ℝ) * (Nat.choose u j : ℝ) * F j
        else 0) = if j = t then F t else 0 := by
    intro j hj
    have hjt : j ≤ t := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    rw [← Finset.sum_filter]
    have hreindex :
        ∑ u ∈ (Finset.range (t + 1)).filter (fun u => j ≤ u),
          (-1 : ℝ) ^ (u - j) * (Nat.choose t u : ℝ) * (Nat.choose u j : ℝ) * F j =
        (Nat.choose t j : ℝ) * F j *
          ∑ v ∈ Finset.range (t - j + 1), (-1 : ℝ) ^ v * (Nat.choose (t - j) v : ℝ) := by
      rw [Finset.mul_sum]
      symm
      refine Finset.sum_nbij (fun v => j + v) ?_ ?_ ?_ ?_
      · intro v hv
        simp only [Finset.mem_filter, Finset.mem_range] at hv ⊢
        omega
      · intro v₁ _ v₂ _ h; dsimp only at h; omega
      · intro u hu
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hu
        exact ⟨u - j, Finset.mem_coe.2 (Finset.mem_range.2 (by omega)), by dsimp only; omega⟩
      · intro v hv
        have hv' : v ≤ t - j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hv)
        have hmul : Nat.choose t (j + v) * Nat.choose (j + v) j =
            Nat.choose t j * Nat.choose (t - j) v := by
          have h1 := Nat.choose_mul (n := t) (k := j + v) (s := j) (by omega)
          have hsub : j + v - j = v := by omega
          rw [hsub] at h1
          exact h1
        have hmulR : (Nat.choose t (j + v) : ℝ) * (Nat.choose (j + v) j : ℝ) =
            (Nat.choose t j : ℝ) * (Nat.choose (t - j) v : ℝ) := by exact_mod_cast hmul
        have hsub : j + v - j = v := by omega
        rw [hsub]
        linear_combination (-1 : ℝ) ^ v * F j * hmulR.symm
    rw [hreindex]
    have halt : ∑ v ∈ Finset.range (t - j + 1), (-1 : ℝ) ^ v * (Nat.choose (t - j) v : ℝ) =
        ((-1 : ℝ) + 1) ^ (t - j) := by
      rw [add_pow]
      refine Finset.sum_congr rfl fun v _ => by rw [one_pow, mul_one]
    rw [halt, neg_add_cancel]
    by_cases hjeq : j = t
    · subst hjeq; simp
    · have hpos : t - j ≠ 0 := by omega
      rw [zero_pow hpos, mul_zero, ite_eq_right hjeq]
  rw [Finset.sum_congr rfl hterm]
  simp

private theorem subset_binom_inversion {N : ℕ} (F : ℕ → ℝ) (B I : Finset (Fin N)) (hIB : I ⊆ B) :
    ∑ W ∈ B.powerset, (if W ⊆ I then binomInvCoeff F W.card else 0) = F I.card := by
  rw [← Finset.sum_filter]
  have hfilt : B.powerset.filter (fun W => W ⊆ I) = I.powerset := by
    ext W
    simp only [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨fun h => h.2, fun h => ⟨h.trans hIB, h⟩⟩
  rw [hfilt]
  rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (I.card + 1))
    (fun W hW => Finset.mem_range.2
      (Nat.lt_succ_of_le (Finset.card_le_card (Finset.mem_powerset.1 hW))))]
  have hslice : ∀ u ∈ Finset.range (I.card + 1),
      ∑ W ∈ I.powerset.filter (fun W => W.card = u), binomInvCoeff F W.card =
        (Nat.choose I.card u : ℝ) * binomInvCoeff F u := by
    intro u _
    have hp : I.powerset.filter (fun W => W.card = u) = I.powersetCard u := by
      ext W; simp [Finset.mem_powersetCard]
    rw [hp]
    calc ∑ W ∈ I.powersetCard u, binomInvCoeff F W.card
        = ∑ _W ∈ I.powersetCard u, binomInvCoeff F u :=
          Finset.sum_congr rfl fun W hW => by rw [(Finset.mem_powersetCard.1 hW).2]
      _ = ((I.powersetCard u).card : ℝ) * binomInvCoeff F u := by simp
      _ = (Nat.choose I.card u : ℝ) * binomInvCoeff F u := by rw [Finset.card_powersetCard]
  rw [Finset.sum_congr rfl hslice, binom_inversion_nat]

/-- Finite difference `Δ(N, k, t, m) = ∑_{i=0}^m (-1)^i C(m, i) e_{t+i}`. -/
private noncomputable def grigDiff (N : ℕ) (k : ℝ) (t m : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (m + 1), (-1 : ℝ) ^ i * (Nat.choose m i : ℝ) * grigE N k (t + i)

private theorem grigDiff_succ (N : ℕ) (k : ℝ) (t m : ℕ) :
    grigDiff N k t (m + 1) = grigDiff N k t m - grigDiff N k (t + 1) m := by
  unfold grigDiff
  rw [Finset.sum_range_succ']
  simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, one_mul, add_zero]
  have hsplit : ∀ j ∈ Finset.range (m + 1),
      (-1 : ℝ) ^ (j + 1) * (Nat.choose (m + 1) (j + 1) : ℝ) * grigE N k (t + (j + 1)) =
      (-1 : ℝ) ^ (j + 1) * (Nat.choose m (j + 1) : ℝ) * grigE N k (t + (j + 1)) -
      (-1 : ℝ) ^ j * (Nat.choose m j : ℝ) * grigE N k (t + 1 + j) := by
    intro j _
    rw [Nat.choose_succ_succ, Nat.cast_add, pow_succ, show t + (j + 1) = t + 1 + j by omega]
    ring
  rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib]
  have hfirst :
      (∑ j ∈ Finset.range (m + 1),
        (-1 : ℝ) ^ (j + 1) * (Nat.choose m (j + 1) : ℝ) * grigE N k (t + (j + 1))) +
        grigE N k t =
      ∑ i ∈ Finset.range (m + 1), (-1 : ℝ) ^ i * (Nat.choose m i : ℝ) * grigE N k (t + i) := by
    rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self m)]
    simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero]
    symm
    rw [Finset.sum_range_succ']
    simp
  linarith

private theorem grigDiff_closed_form {N : ℕ} {k : ℝ} :
    ∀ m t : ℕ, t + m ≤ N →
      grigDiff N k t m =
        ((∏ j ∈ Finset.range t, (k - (j : ℝ))) *
         (∏ j ∈ Finset.range m, ((N : ℝ) - k - (j : ℝ)))) /
        (∏ j ∈ Finset.range (t + m), ((N : ℝ) - (j : ℝ))) := by
  intro m
  induction m with
  | zero =>
    intro t ht
    simp only [grigDiff, zero_add, Finset.range_one, Finset.sum_singleton, pow_zero,
      Nat.choose_zero_right, Nat.cast_one, mul_one, one_mul, add_zero, Finset.prod_range_zero]
    exact grigE_closed_form t (by omega)
  | succ m ih =>
    intro t ht
    rw [grigDiff_succ, ih t (by omega), ih (t + 1) (by omega)]
    have hden_ne : (∏ j ∈ Finset.range (t + m), ((N : ℝ) - (j : ℝ))) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro j hj
      have hjlt : j < N := lt_of_lt_of_le (Finset.mem_range.1 hj) (by omega)
      have : (j : ℝ) < (N : ℝ) := by exact_mod_cast hjlt
      linarith
    have hlast_ne : ((N : ℝ) - (t : ℝ) - (m : ℝ)) ≠ 0 := by
      have : (t : ℝ) + (m : ℝ) < (N : ℝ) := by exact_mod_cast (show t + m < N by omega)
      linarith
    have hidx : t + 1 + m = t + m + 1 := by omega
    have hidx2 : t + (m + 1) = t + m + 1 := by omega
    rw [hidx, hidx2, Finset.prod_range_succ (f := fun j => (N : ℝ) - (j : ℝ)) (t + m),
      Finset.prod_range_succ (f := fun j => k - (j : ℝ)) t,
      Finset.prod_range_succ (f := fun j => (N : ℝ) - k - (j : ℝ)) m]
    push_cast
    have hsub : (N : ℝ) - ((t : ℝ) + (m : ℝ)) = (N : ℝ) - (t : ℝ) - (m : ℝ) := by ring
    rw [hsub]
    field_simp [hden_ne, hlast_ne]
    ring

private theorem grigDiff_pos {n r : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hrn : r ≤ n) :
    0 < grigDiff (2 * n) ((n : ℝ) + ε) r r := by
  rw [grigDiff_closed_form r r (by omega)]
  apply div_pos
  · apply mul_pos
    · refine Finset.prod_pos fun j hj => ?_
      have hjlt : j < n := lt_of_lt_of_le (Finset.mem_range.1 hj) hrn
      have : (j : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hjlt
      linarith
    · refine Finset.prod_pos fun j hj => ?_
      have hjlt : j < n := lt_of_lt_of_le (Finset.mem_range.1 hj) hrn
      have : (j : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hjlt
      push_cast
      linarith
  · refine Finset.prod_pos fun j hj => ?_
    have hjlt : j < 2 * n := lt_of_lt_of_le (Finset.mem_range.1 hj) (by omega)
    have : (j : ℝ) < (2 * n : ℕ) := by exact_mod_cast hjlt
    linarith

/-- On harmonic functions `h₁ ∈ H_{r₁}` and `h₂ ∈ H_{r₂}`, `grigBilin` is diagonal with eigenvalue
`grigDiff N k r r`. -/
private theorem grigBilin_harmonic {N r₁ r₂ : ℕ} {k : ℝ} {h₁ h₂ : Finset (Fin N) → ℝ}
    (hh₁ : IsHomog r₁ h₁) (hker₁ : downOp h₁ = 0)
    (hh₂ : IsHomog r₂ h₂) (hker₂ : downOp h₂ = 0) :
    grigBilin N k h₁ h₂ =
      if r₁ = r₂ then grigDiff N k r₁ r₁ * ∑ B : Finset (Fin N), h₁ B * h₂ B else 0 := by
  have hpair : ∀ {r s : ℕ} {h : Finset (Fin N) → ℝ}, IsHomog r h → downOp h = 0 →
      ∀ B : Finset (Fin N), B.card = s → s ≤ r →
      ∑ A : Finset (Fin N), h A * grigE N k (A ∪ B).card =
        if s = r then grigDiff N k r r * h B else 0 := by
    intro r s h hh hker B hB hsr
    let F : ℕ → ℝ := fun j => grigE N k (r + s - j)
    have hrew : ∑ A : Finset (Fin N), h A * grigE N k (A ∪ B).card =
        ∑ A : Finset (Fin N), h A *
          ∑ W ∈ B.powerset, if W ⊆ A then binomInvCoeff F W.card else 0 := by
      refine Finset.sum_congr rfl fun A _ => ?_
      by_cases hAr : A.card = r
      · congr 1
        have hunion : (A ∪ B).card = r + s - (A ∩ B).card := by
          have hcu := Finset.card_union_add_card_inter A B
          omega
        rw [hunion]
        have hinv := subset_binom_inversion F B (A ∩ B) Finset.inter_subset_right
        change F (A ∩ B).card = _
        rw [← hinv]
        refine Finset.sum_congr rfl fun W hW => ?_
        have hWB : W ⊆ B := Finset.mem_powerset.1 hW
        have hiff : W ⊆ A ∩ B ↔ W ⊆ A :=
          ⟨fun h => h.trans Finset.inter_subset_left, fun h => Finset.subset_inter h hWB⟩
        simp only [hiff]
      · rw [isHomog_iff.1 hh A hAr, zero_mul, zero_mul]
    rw [hrew]
    have hswap : ∑ A : Finset (Fin N), h A *
          (∑ W ∈ B.powerset, if W ⊆ A then binomInvCoeff F W.card else 0) =
        ∑ W ∈ B.powerset, binomInvCoeff F W.card *
          ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin N) => W ⊆ A), h A := by
      calc ∑ A : Finset (Fin N), h A *
              (∑ W ∈ B.powerset, if W ⊆ A then binomInvCoeff F W.card else 0)
          = ∑ A : Finset (Fin N), ∑ W ∈ B.powerset,
              if W ⊆ A then binomInvCoeff F W.card * h A else 0 :=
            Finset.sum_congr rfl fun A _ => by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun W _ => by split_ifs <;> ring
        _ = ∑ W ∈ B.powerset, ∑ A : Finset (Fin N),
              if W ⊆ A then binomInvCoeff F W.card * h A else 0 := Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun W _ => by
              rw [← Finset.sum_filter, Finset.mul_sum]
    rw [hswap]
    by_cases hsr_eq : s = r
    · subst s
      rw [ite_eq_left hsr_eq]
      rw [Finset.sum_eq_single B]
      · have hsup : ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin N) => B ⊆ A), h A = h B := by
          rw [Finset.sum_eq_single B]
          · intro A hA hne
            have hBA : B ⊆ A := (Finset.mem_filter.1 hA).2
            have hcard : B.card < A.card :=
              Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hBA, hne.symm⟩)
            exact isHomog_iff.1 hh A (by omega)
          · intro h'
            exact (h' (Finset.mem_filter.2 ⟨Finset.mem_univ B, Finset.Subset.refl B⟩)).elim
        rw [hsup, hsr_eq]
        have hcoeff : binomInvCoeff F r = grigDiff N k r r := by
          unfold binomInvCoeff grigDiff
          rw [← Finset.sum_range_reflect]
          refine Finset.sum_congr rfl fun i hi => ?_
          have hir : i ≤ r := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
          have h1 : r + 1 - 1 - i = r - i := by omega
          have h2 : r - (r - i) = i := by omega
          have h3 : r + r - (r - i) = r + i := by omega
          rw [h1, h2, Nat.choose_symm hir]
          simp only [F, hsr_eq, h3]
        rw [hcoeff]
      · intro W hW hne
        have hWB : W ⊆ B := Finset.mem_powerset.1 hW
        have hlt : W.card < r := by
          have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hWB, hne⟩)
          omega
        rw [harmonic_sum_superset_eq_zero hh hker (r - 1 - W.card) W (by omega), mul_zero]
      · intro h'; exact (h' (Finset.mem_powerset.2 (Finset.Subset.refl B))).elim
    · rw [ite_eq_right hsr_eq]
      refine Finset.sum_eq_zero fun W hW => ?_
      have hlt : W.card < r := by
        have := Finset.card_le_card (Finset.mem_powerset.1 hW)
        omega
      rw [harmonic_sum_superset_eq_zero hh hker (r - 1 - W.card) W (by omega), mul_zero]
  by_cases hle : r₂ ≤ r₁
  · have hrew : grigBilin N k h₁ h₂ =
        ∑ B : Finset (Fin N), h₂ B * ∑ A : Finset (Fin N), h₁ A * grigE N k (A ∪ B).card := by
      rw [grigBilin_eq, Finset.sum_comm]
      refine Finset.sum_congr rfl fun B _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun A _ => by ring
    rw [hrew]
    by_cases heq : r₁ = r₂
    · subst heq
      rw [ite_eq_left rfl, Finset.mul_sum]
      refine Finset.sum_congr rfl fun B _ => ?_
      by_cases hB : B.card = r₁
      · rw [hpair hh₁ hker₁ B hB le_rfl, ite_eq_left rfl]; ring
      · rw [isHomog_iff.1 hh₂ B hB]; ring
    · rw [ite_eq_right heq]
      refine Finset.sum_eq_zero fun B _ => ?_
      by_cases hB : B.card = r₂
      · rw [hpair hh₁ hker₁ B hB hle, ite_eq_right (Ne.symm heq), mul_zero]
      · rw [isHomog_iff.1 hh₂ B hB, zero_mul]
  · push Not at hle
    rw [grigBilin_symm, ite_eq_right (by omega : r₁ ≠ r₂)]
    have hrew : grigBilin N k h₂ h₁ =
        ∑ A : Finset (Fin N), h₁ A * ∑ B : Finset (Fin N), h₂ B * grigE N k (B ∪ A).card := by
      rw [grigBilin_eq, Finset.sum_comm]
      refine Finset.sum_congr rfl fun A _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun B _ => by ring
    rw [hrew]
    refine Finset.sum_eq_zero fun A _ => ?_
    by_cases hA : A.card = r₁
    · rw [hpair hh₂ hker₂ A hA hle.le, ite_eq_right (by omega : r₁ ≠ r₂), mul_zero]
    · rw [isHomog_iff.1 hh₁ A hA, zero_mul]

/-- Positivity of `grigBilin (2 * n) (n + ε)` on functions supported on subsets of size `≤ n`. -/
private theorem grigBilin_nonneg {n : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {f : Finset (Fin (2 * n)) → ℝ} (hf : ∀ A : Finset (Fin (2 * n)), n < A.card → f A = 0) :
    0 ≤ grigBilin (2 * n) ((n : ℝ) + ε) f f := by
  let N := 2 * n
  let k := (n : ℝ) + ε
  let fSlice (t : ℕ) : Finset (Fin N) → ℝ := fun A => if A.card = t then f A else 0
  have hf_eq : f = ∑ t ∈ Finset.range (n + 1), fSlice t := by
    ext A
    rw [Finset.sum_apply]
    by_cases hAn : A.card ≤ n
    · rw [Finset.sum_eq_single A.card]
      · simp [fSlice]
      · intro t _ ht; simp [fSlice, Ne.symm ht]
      · intro h'; exact (h' (Finset.mem_range.2 (Nat.lt_succ_of_le hAn))).elim
    · push Not at hAn
      rw [hf A hAn]
      symm
      refine Finset.sum_eq_zero fun t ht => ?_
      have htn : t ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 ht)
      simp [fSlice, show A.card ≠ t by omega]
  have hdecomp : ∀ t ∈ Finset.range (n + 1),
      ∃ h : ℕ → (Finset (Fin N) → ℝ),
        (∀ r ≤ t, IsHomog r (h r) ∧ downOp (h r) = 0) ∧
        fSlice t = ∑ r ∈ Finset.range (t + 1), upOp^[t - r] (h r) := fun t ht =>
    exists_harmonic_decomp t (by have := Finset.mem_range.1 ht; omega) (fSlice t)
      (isHomog_iff.2 fun A hA => by simp [fSlice, hA])
  choose h hh hslice_eq using hdecomp
  let Htot (r : ℕ) : Finset (Fin N) → ℝ :=
    ∑ t ∈ (Finset.range (n + 1)).attach,
      if r ≤ t.1 then
        (∏ j ∈ Finset.range (t.1 - r), (k - ((r + j : ℕ) : ℝ))) • h t.1 t.2 r
      else 0
  have hHtot_prop : ∀ r ≤ n, IsHomog r (Htot r) ∧ downOp (Htot r) = 0 := by
    intro r _
    refine ⟨isHomog_iff.2 fun A hA => ?_, ?_⟩
    · simp only [Htot, Finset.sum_apply]
      refine Finset.sum_eq_zero fun t _ => ?_
      split_ifs with hrt
      · simp [isHomog_iff.1 (hh t.1 t.2 r hrt).1 A hA]
      · rfl
    · have hdown_sum : ∀ (s : Finset {t // t ∈ Finset.range (n + 1)})
          (G : {t // t ∈ Finset.range (n + 1)} → Finset (Fin N) → ℝ),
          downOp (∑ t ∈ s, G t) = ∑ t ∈ s, downOp (G t) := by
        intro s G
        induction s using Finset.induction_on with
        | empty => exact downOp_zero
        | insert a s' ha ihs => rw [Finset.sum_insert ha, Finset.sum_insert ha, downOp_add, ihs]
      rw [hdown_sum]
      refine Finset.sum_eq_zero fun t _ => ?_
      split_ifs with hrt
      · rw [downOp_smul, (hh t.1 t.2 r hrt).2, smul_zero]
      · exact downOp_zero
  have hcollapse : grigBilin N k f f =
      ∑ r₁ ∈ Finset.range (n + 1), ∑ r₂ ∈ Finset.range (n + 1),
        grigBilin N k (Htot r₁) (Htot r₂) := by
    have hstep1 : ∀ (t₁ : ℕ) (ht₁ : t₁ ∈ Finset.range (n + 1))
        (t₂ : ℕ) (ht₂ : t₂ ∈ Finset.range (n + 1)),
        grigBilin N k (fSlice t₁) (fSlice t₂) =
        ∑ r₁ ∈ Finset.range (n + 1), ∑ r₂ ∈ Finset.range (n + 1),
          (if r₁ ≤ t₁ then
            (if r₂ ≤ t₂ then
              (∏ j ∈ Finset.range (t₁ - r₁), (k - ((r₁ + j : ℕ) : ℝ))) *
              (∏ j ∈ Finset.range (t₂ - r₂), (k - ((r₂ + j : ℕ) : ℝ))) *
              grigBilin N k (h t₁ ht₁ r₁) (h t₂ ht₂ r₂)
            else 0)
          else 0) := by
      intro t₁ ht₁ t₂ ht₂
      have ht1n : t₁ ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 ht₁)
      have ht2n : t₂ ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 ht₂)
      rw [hslice_eq t₁ ht₁, hslice_eq t₂ ht₂, grigBilin_sum_left]
      have hsub1 : Finset.range (t₁ + 1) ⊆ Finset.range (n + 1) :=
        Finset.range_mono (Nat.succ_le_succ ht1n)
      have hsub2 : Finset.range (t₂ + 1) ⊆ Finset.range (n + 1) :=
        Finset.range_mono (Nat.succ_le_succ ht2n)
      symm
      rw [← Finset.sum_subset hsub1]
      · refine Finset.sum_congr rfl fun r₁ hr₁ => ?_
        have hr1t1 : r₁ ≤ t₁ := Nat.lt_succ_iff.1 (Finset.mem_range.1 hr₁)
        rw [grigBilin_sum_right, ← Finset.sum_subset hsub2]
        · refine Finset.sum_congr rfl fun r₂ hr₂ => ?_
          have hr2t2 : r₂ ≤ t₂ := Nat.lt_succ_iff.1 (Finset.mem_range.1 hr₂)
          rw [ite_eq_left hr1t1, ite_eq_left hr2t2]
          have h1 := grigBilin_upOp_iter_left (N := N) (k := k) (t₁ - r₁) (by omega)
            (hh t₁ ht₁ r₁ hr1t1).1 (isHomog_upOp_iter (t₂ - r₂) (hh t₂ ht₂ r₂ hr2t2).1)
          have h2 := grigBilin_upOp_iter_left (N := N) (k := k) (t₂ - r₂) (by omega)
            (hh t₂ ht₂ r₂ hr2t2).1 (hh t₁ ht₁ r₁ hr1t1).1
          rw [h1]
          conv_rhs => rw [grigBilin_symm (h t₁ ht₁ r₁), h2, grigBilin_symm (h t₂ ht₂ r₂)]
          ring
        · intro r₂ _ hnot
          have hnotle : ¬ r₂ ≤ t₂ := by simp [Finset.mem_range] at hnot; omega
          simp [hnotle]
      · intro r₁ _ hnot
        have hnotle : ¬ r₁ ≤ t₁ := by simp [Finset.mem_range] at hnot; omega
        exact Finset.sum_eq_zero fun _ _ => by simp [hnotle]
    have hlhs : grigBilin N k f f =
        ∑ t₁ ∈ (Finset.range (n + 1)).attach, ∑ t₂ ∈ (Finset.range (n + 1)).attach,
          grigBilin N k (fSlice t₁.1) (fSlice t₂.1) := by
      conv_lhs => rw [hf_eq]
      rw [grigBilin_sum_left, ← Finset.sum_attach (s := Finset.range (n + 1))]
      refine Finset.sum_congr rfl fun t₁ _ => ?_
      rw [grigBilin_sum_right, ← Finset.sum_attach (s := Finset.range (n + 1))]
    rw [hlhs]
    let term (t₁ t₂ : {t // t ∈ Finset.range (n + 1)}) (r₁ r₂ : ℕ) : ℝ :=
      if r₁ ≤ t₁.1 then
        if r₂ ≤ t₂.1 then
          (∏ j ∈ Finset.range (t₁.1 - r₁), (k - ((r₁ + j : ℕ) : ℝ))) *
          (∏ j ∈ Finset.range (t₂.1 - r₂), (k - ((r₂ + j : ℕ) : ℝ))) *
          grigBilin N k (h t₁.1 t₁.2 r₁) (h t₂.1 t₂.2 r₂)
        else 0
      else 0
    have hlhs2 : ∑ t₁ ∈ (Finset.range (n + 1)).attach, ∑ t₂ ∈ (Finset.range (n + 1)).attach,
          grigBilin N k (fSlice t₁.1) (fSlice t₂.1) =
        ∑ r₁ ∈ Finset.range (n + 1), ∑ r₂ ∈ Finset.range (n + 1),
          ∑ t₁ ∈ (Finset.range (n + 1)).attach, ∑ t₂ ∈ (Finset.range (n + 1)).attach,
            term t₁ t₂ r₁ r₂ := by
      calc ∑ t₁ ∈ (Finset.range (n + 1)).attach, ∑ t₂ ∈ (Finset.range (n + 1)).attach,
              grigBilin N k (fSlice t₁.1) (fSlice t₂.1)
          = ∑ t₁ ∈ (Finset.range (n + 1)).attach, ∑ t₂ ∈ (Finset.range (n + 1)).attach,
              ∑ r₁ ∈ Finset.range (n + 1), ∑ r₂ ∈ Finset.range (n + 1), term t₁ t₂ r₁ r₂ :=
            Finset.sum_congr rfl fun t₁ _ => Finset.sum_congr rfl fun t₂ _ =>
              hstep1 t₁.1 t₁.2 t₂.1 t₂.2
        _ = ∑ t₁ ∈ (Finset.range (n + 1)).attach, ∑ r₁ ∈ Finset.range (n + 1),
              ∑ t₂ ∈ (Finset.range (n + 1)).attach, ∑ r₂ ∈ Finset.range (n + 1),
                term t₁ t₂ r₁ r₂ :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ r₁ ∈ Finset.range (n + 1), ∑ t₁ ∈ (Finset.range (n + 1)).attach,
              ∑ t₂ ∈ (Finset.range (n + 1)).attach, ∑ r₂ ∈ Finset.range (n + 1),
                term t₁ t₂ r₁ r₂ := Finset.sum_comm
        _ = ∑ r₁ ∈ Finset.range (n + 1), ∑ t₁ ∈ (Finset.range (n + 1)).attach,
              ∑ r₂ ∈ Finset.range (n + 1), ∑ t₂ ∈ (Finset.range (n + 1)).attach,
                term t₁ t₂ r₁ r₂ :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ r₁ ∈ Finset.range (n + 1), ∑ r₂ ∈ Finset.range (n + 1),
              ∑ t₁ ∈ (Finset.range (n + 1)).attach, ∑ t₂ ∈ (Finset.range (n + 1)).attach,
                term t₁ t₂ r₁ r₂ :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [hlhs2]
    refine Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun r₂ _ => ?_
    dsimp only [Htot]
    rw [grigBilin_sum_left]
    refine Finset.sum_congr rfl fun t₁ _ => ?_
    rw [grigBilin_sum_right]
    refine Finset.sum_congr rfl fun t₂ _ => ?_
    dsimp only [term]
    by_cases h1 : r₁ ≤ t₁.1 <;> by_cases h2 : r₂ ≤ t₂.1
    · simp only [ite_eq_left h1, ite_eq_left h2, grigBilin_smul_left, grigBilin_smul_right]; ring
    · simp only [ite_eq_left h1, ite_eq_right h2, grigBilin_zero_right]
    · simp only [ite_eq_right h1, grigBilin_zero_left]
    · simp only [ite_eq_right h1, grigBilin_zero_left]
  rw [hcollapse]
  have hdiag : ∑ r₁ ∈ Finset.range (n + 1), ∑ r₂ ∈ Finset.range (n + 1),
        grigBilin N k (Htot r₁) (Htot r₂) =
      ∑ r ∈ Finset.range (n + 1),
        grigDiff N k r r * ∑ B : Finset (Fin N), (Htot r B) ^ 2 := by
    refine Finset.sum_congr rfl fun r₁ hr₁ => ?_
    have hr1n : r₁ ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hr₁)
    rw [Finset.sum_eq_single r₁]
    · rw [grigBilin_harmonic (hHtot_prop r₁ hr1n).1 (hHtot_prop r₁ hr1n).2
        (hHtot_prop r₁ hr1n).1 (hHtot_prop r₁ hr1n).2, ite_eq_left rfl]
      congr 1
      exact Finset.sum_congr rfl fun B _ => (sq _).symm
    · intro r₂ hr₂ hne
      have hr2n : r₂ ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hr₂)
      rw [grigBilin_harmonic (hHtot_prop r₁ hr1n).1 (hHtot_prop r₁ hr1n).2
        (hHtot_prop r₂ hr2n).1 (hHtot_prop r₂ hr2n).2, ite_eq_right (Ne.symm hne)]
    · intro h'; exact (h' hr₁).elim
  rw [hdiag]
  refine Finset.sum_nonneg fun r hr => ?_
  have hrn : r ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hr)
  exact mul_nonneg (grigDiff_pos hε0 hε1 hrn).le (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- Degree-preserving algebra homomorphism eliminating negative twin variables via
`\bar{x}_j ↦ 1 - x_j`. -/
private noncomputable def elimTwin (N : ℕ) :
    MvPolynomial (Literal (Fin N)) ℝ →ₐ[ℝ] MvPolynomial (Fin N) ℝ :=
  MvPolynomial.aeval fun v : Literal (Fin N) => if v.2 then X v.1 else 1 - X v.1

private theorem totalDegree_elimTwin_le {N : ℕ} (p : MvPolynomial (Literal (Fin N)) ℝ) :
    (elimTwin N p).totalDegree ≤ p.totalDegree := by
  have hsum : ∀ (s : Finset (Monomial (Literal (Fin N))))
      (g : Monomial (Literal (Fin N)) → MvPolynomial (Fin N) ℝ) (D : ℕ),
      (∀ m ∈ s, (g m).totalDegree ≤ D) → (∑ m ∈ s, g m).totalDegree ≤ D := by
    intro s g D hD
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
      rw [Finset.sum_insert ha]
      exact (totalDegree_add _ _).trans
        (max_le (hD a (Finset.mem_insert_self a t))
          (ih fun b hb => hD b (Finset.mem_insert_of_mem hb)))
  conv_lhs => rw [p.as_sum, map_sum]
  refine hsum p.support _ p.totalDegree fun m hm => ?_
  have hmd : m.degree ≤ p.totalDegree :=
    (Finsupp.degree_apply m).trans_le
      (Finset.le_sup (f := fun s : Monomial (Literal (Fin N)) => s.sum fun _ e => e) hm)
  have hmon : elimTwin N (monomial m (p.coeff m)) =
      C (p.coeff m) * ∏ v ∈ m.support, (if v.2 then X v.1 else 1 - X v.1) ^ m v := by
    simp only [elimTwin, MvPolynomial.aeval_monomial, algebraMap_eq, Finsupp.prod]
  rw [hmon]
  have hprod : (∏ v ∈ m.support,
      ((if v.2 then X v.1 else 1 - X v.1) : MvPolynomial (Fin N) ℝ) ^ m v).totalDegree ≤
      ∑ v ∈ m.support, m v := by
    have hgen : ∀ (s : Finset (Literal (Fin N))),
        (∏ v ∈ s, ((if v.2 then X v.1 else 1 - X v.1) : MvPolynomial (Fin N) ℝ) ^ m v).totalDegree
          ≤ ∑ v ∈ s, m v := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a t ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha]
        let linA : MvPolynomial (Fin N) ℝ := if a.2 then X a.1 else 1 - X a.1
        have ha_deg : (linA ^ m a).totalDegree ≤ m a := by
          have h1 : linA.totalDegree ≤ 1 := by
            dsimp only [linA]
            split_ifs
            · exact totalDegree_X_le_one _
            · exact (totalDegree_sub _ _).trans (max_le (by simp) (totalDegree_X_le_one _))
          exact (totalDegree_pow _ _).trans (by nlinarith)
        exact (totalDegree_mul _ _).trans (Nat.add_le_add ha_deg ih)
    exact hgen m.support
  have hsum_eq : ∑ v ∈ m.support, m v = m.degree := (Finsupp.degree_apply m).symm
  exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add]; omega)

private theorem totalDegree_mul_knapsack_eq {N : ℕ} (hN : 0 < N) (k : ℝ)
    {t : MvPolynomial (Fin N) ℝ} (ht : t ≠ 0) :
    (t * (∑ j : Fin N, X j - C k)).totalDegree = t.totalDegree + 1 := by
  classical
  let ks : MvPolynomial (Fin N) ℝ := ∑ j : Fin N, X j - C k
  have hks_le : ks.totalDegree ≤ 1 := by
    have hsum : (∑ j : Fin N, (X j : MvPolynomial (Fin N) ℝ)).totalDegree ≤ 1 :=
      totalDegree_sum_le Finset.univ _ fun _ _ => totalDegree_X_le_one _
    exact (totalDegree_sub _ _).trans (max_le hsum (by rw [totalDegree_C]; exact Nat.zero_le _))
  let j0 : Fin N := ⟨0, hN⟩
  have hcoeff1 : ks.coeff (Finsupp.single j0 1) = 1 := by
    simp only [ks, MvPolynomial.coeff_sub, MvPolynomial.coeff_sum, MvPolynomial.coeff_C,
      MvPolynomial.coeff_X]
    have hne0 : (0 : Monomial (Fin N)) ≠ Finsupp.single j0 1 :=
      (Finsupp.single_ne_zero.2 (by decide)).symm
    rw [ite_eq_right hne0, sub_zero, Finset.sum_eq_single j0]
    · simp
    · intro j _ hne
      have hne' : Finsupp.single j 1 ≠ Finsupp.single j0 1 := fun h =>
        hne (by have := congrArg (fun f : Monomial (Fin N) => f j) h; simp [hne] at this)
      simp [hne']
    · intro h'; exact (h' (Finset.mem_univ j0)).elim
  have hks_ne : ks ≠ 0 := fun h0 => by
    rw [h0, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hcoeff1
    norm_num at hcoeff1
  have hks_ge : 1 ≤ ks.totalDegree := by
    have hmem : Finsupp.single j0 1 ∈ ks.support :=
      MvPolynomial.mem_support_iff.2 (by rw [hcoeff1]; norm_num)
    have hle := degree_le_totalDegree_of_mem_support hmem
    rwa [Finsupp.degree_single] at hle
  rw [totalDegree_mul_eq_add ht hks_ne, le_antisymm hks_le hks_ge]

private theorem totalDegree_sq_eq_two_mul_fin {N : ℕ} (r : MvPolynomial (Fin N) ℝ) :
    (r ^ 2).totalDegree = 2 * r.totalDegree :=
  totalDegree_sq_eq_two_mul r

end GrigorievPositivity

/-! ### Main Knapsack Lower Bounds (Grigoriev 2001a & Section 4) -/

/-- **Grigoriev's (2001a) SOS degree lower bound** (`ArXiv_Version.tex:324`): For every `n ≥ 1` and
`0 < ε < 1`, `KNAPSACK(2n, n + ε)` has no SOS refutation of degree at most `2n`. -/
theorem not_sosRefutableInDegree_knapsack {n : ℕ} (hn : 1 ≤ n) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    ¬ SOSRefutableInDegree ({knapsackPoly (2 * n) ((n : ℝ) + ε)} :
      Finset (MvPolynomial (Literal (Fin (2 * n))) ℝ)) (2 * n) := by
  rw [sosRefutableInDegree_iff]
  rintro ⟨π, hdeg⟩
  rw [SOSProof.degreeLe_iff] at hdeg
  let N := 2 * n
  let k := (n : ℝ) + ε
  let q := knapsackPoly (R := ℝ) N k
  have hpi := congrArg (grigEval N k ∘ elimTwin N) π.eq
  simp only [Function.comp_apply, map_neg, map_one, map_add, map_sum, map_mul,
    Finset.sum_singleton] at hpi
  have hsq_nn : 0 ≤ grigEval N k (elimTwin N (π.squares.map (· ^ 2)).sum) := by
    have hlist : ∀ l : List (MvPolynomial (Literal (Fin N)) ℝ),
        (∀ r ∈ l, (r ^ 2).totalDegree ≤ 2 * n) →
        0 ≤ grigEval N k (elimTwin N (l.map (· ^ 2)).sum) := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons r rs ih =>
        intro h
        rw [List.map_cons, List.sum_cons, map_add, map_add, map_pow]
        refine add_nonneg ?_ (ih fun r' hr' => h r' (List.mem_cons_of_mem _ hr'))
        rw [grigEval_sq_eq_grigBilin]
        refine grigBilin_nonneg hε0 hε1 fun A hAn => ?_
        rw [mlinCoeff_eq]
        refine Finset.sum_eq_zero fun m hm => ?_
        exfalso
        have hm_supp := (Finset.mem_filter.1 hm).1
        have hm_A := (Finset.mem_filter.1 hm).2
        have hr_deg : (elimTwin N r).totalDegree ≤ n := by
          have h1 : ((elimTwin N r) ^ 2).totalDegree ≤ 2 * n := by
            rw [← map_pow]
            exact (totalDegree_elimTwin_le (r ^ 2)).trans (h r (List.mem_cons_self ..))
          rw [totalDegree_sq_eq_two_mul_fin] at h1
          omega
        have hcard_le : m.support.card ≤ m.degree := by
          rw [Finsupp.degree_apply]
          calc m.support.card = ∑ _v ∈ m.support, 1 := by simp
            _ ≤ ∑ v ∈ m.support, m v :=
              Finset.sum_le_sum fun v hv => Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hv)
        have hmd : m.degree ≤ (elimTwin N r).totalDegree :=
          (Finsupp.degree_apply m).trans_le
            (Finset.le_sup (f := fun s : Monomial (Fin N) => s.sum fun _ e => e) hm_supp)
        rw [hm_A] at hcard_le
        omega
    exact hlist π.squares hdeg.1
  have hq_zero : grigEval N k (elimTwin N (π.lifts q) * elimTwin N q) = 0 := by
    have helim_q : elimTwin N q = ∑ j : Fin N, X j - C k := by
      simp only [q, knapsackPoly_eq, posVar_eq, elimTwin, map_sub, map_sum, MvPolynomial.aeval_X,
        MvPolynomial.aeval_C, algebraMap_eq, ↓reduceIte]
    rw [helim_q]
    by_cases ht0 : elimTwin N (π.lifts q) = 0
    · simp [ht0]
    · apply grigEval_mul_knapsack
      have hdeg_prod :
          (elimTwin N (π.lifts q) * (∑ j : Fin N, X j - C k)).totalDegree ≤ 2 * n := by
        rw [← helim_q, ← map_mul]
        exact (totalDegree_elimTwin_le _).trans (hdeg.2.1 q (Finset.mem_singleton_self q))
      rw [totalDegree_mul_knapsack_eq (by omega) k ht0] at hdeg_prod
      omega
  have hI_zero : ∑ i : Fin N,
      (grigEval N k (elimTwin N (π.boolLifts i) * elimTwin N (posBoolAxiom i)) +
       grigEval N k (elimTwin N (π.compLifts i) * elimTwin N (twinCompAxiom i))) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    have hb : elimTwin N (posBoolAxiom i) = X i ^ 2 - X i := by
      simp [elimTwin, posBoolAxiom_eq]
    have hc : elimTwin N (twinCompAxiom i) = 0 := by
      simp only [elimTwin, twinCompAxiom_eq, map_sub, map_add, map_one,
        MvPolynomial.aeval_X, ↓reduceIte, Bool.false_eq_true]
      ring
    rw [hb, hc, grigEval_mul_bool, mul_zero, map_zero, add_zero]
  rw [grigEval_one, hq_zero, hI_zero, add_zero, add_zero] at hpi
  linarith

/-- Every SOS refutation of `KNAPSACK(2n, n + ε)` (`n ≥ 1`, `0 < ε < 1`) has degree `≥ 2n`. -/
theorem knapsack_sos_degree_ge {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {d : ℕ} (π : SOSRefutation ({knapsackPoly (2 * n) ((n : ℝ) + ε)} :
      Finset (MvPolynomial (Literal (Fin (2 * n))) ℝ)))
    (hdeg : π.DegreeLe d) : 2 * n ≤ d := by
  by_contra hlt
  push Not at hlt
  exact not_sosRefutableInDegree_knapsack hn hε0 hε1
    (sosRefutableInDegree_iff.2 ⟨π, hdeg.mono hlt.le⟩)

/-- **Section 4 monomial-size lower bound** (`ArXiv_Version.tex:326-328`): For every `n ≥ 3` and
`0 < ε < 1`, every SOS refutation of `KNAPSACK(2n, n + ε)` has at least
`knapsackSizeThreshold n = exp((2n - 5)^2 / (32 (2n + 1)))` distinct significant monomials. -/
theorem knapsack_significantMonomials_ge {n : ℕ} (hn : 3 ≤ n) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1)
    (π : SOSRefutation ({knapsackPoly (2 * n) ((n : ℝ) + ε)} :
      Finset (MvPolynomial (Literal (Fin (2 * n))) ℝ))) :
    knapsackSizeThreshold n ≤ (π.significantMonomials.card : ℝ) := by
  have hQdeg : ∀ q ∈ ({knapsackPoly (2 * n) ((n : ℝ) + ε)} :
      Finset (MvPolynomial (Literal (Fin (2 * n))) ℝ)), q.totalDegree ≤ 1 := by
    intro q hq
    rw [Finset.mem_singleton.1 hq, knapsackPoly_eq]
    have hsum :
        (∑ j : Fin (2 * n), (posVar j : MvPolynomial (Literal (Fin (2 * n))) ℝ)).totalDegree ≤
          1 := by
      have hgen : ∀ s : Finset (Fin (2 * n)),
          (∑ j ∈ s, (posVar j : MvPolynomial (Literal (Fin (2 * n))) ℝ)).totalDegree ≤ 1 := by
        intro s
        classical
        induction s using Finset.induction_on with
        | empty => simp
        | insert a t ha ih =>
          rw [Finset.sum_insert ha]
          exact (totalDegree_add _ _).trans (max_le (totalDegree_X_le_one _) ih)
      exact hgen Finset.univ
    exact (totalDegree_sub _ _).trans (max_le hsum (by rw [totalDegree_C]; exact Nat.zero_le _))
  have hcor := exp_le_significantMonomials_card hQdeg
    (fun d π' hdeg' => knapsack_sos_degree_ge (by omega) hε0 hε1 π' hdeg')
    (by omega : 1 + 4 ≤ 2 * n) π
  simpa only [knapsackSizeThreshold, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
    sub_sub, show (1 : ℝ) + 4 = 5 by norm_num] using hcor

/-- **Section 4 `S`-pseudoexpectation existence** (`ArXiv_Version.tex:332`): For every `n ≥ 3`,
`0 < ε < 1`, and finite set of monomials `S` containing `1` (`0 ∈ S`) of size strictly less than
`knapsackSizeThreshold n`, there exists an `S`-pseudoexpectation for `KNAPSACK(2n, n + ε)`. -/
theorem exists_sPseudoExpectation_knapsack {n : ℕ} (hn : 3 ≤ n) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1)
    {S : Finset (Monomial (Literal (Fin (2 * n))))}
    (h0 : (0 : Monomial (Literal (Fin (2 * n)))) ∈ S)
    (hcard : (S.card : ℝ) < knapsackSizeThreshold n) :
    Nonempty (SPseudoExpectation ({knapsackPoly (2 * n) ((n : ℝ) + ε)} :
      Finset (MvPolynomial (Literal (Fin (2 * n))) ℝ)) S) := by
  rw [← not_sosRefutableOver_iff_nonempty_sPseudoExpectation h0, sosRefutableOver_iff,
    sosDerives_iff]
  rintro ⟨π, hover⟩
  have hsub : π.significantMonomials ⊆ S := by
    intro m hm
    rw [SOSProof.mem_significantMonomials] at hm
    rw [SOSProof.over_iff] at hover
    rcases hm with ⟨r, hr, hmr⟩ | ⟨q, hq, hmq⟩
    · exact mem_polySpan.1 (hover.1 r hr) hmr
    · exact mem_polySpan.1 (hover.2 q hq) hmq
  have hle : (π.significantMonomials.card : ℝ) ≤ (S.card : ℝ) :=
    Nat.cast_le.2 (Finset.card_le_card hsub)
  have hge := knapsack_significantMonomials_ge hn hε0 hε1 π
  linarith

end Papers.arxiv_2105_07525
