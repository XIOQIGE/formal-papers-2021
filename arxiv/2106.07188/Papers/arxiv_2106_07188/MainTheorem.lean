module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabdolla Akishev, "On exact estimates of
   the order of approximation of functions of several variables in the anisotropic
   Lorentz-Zygmund space", arXiv:2106.07188, https://arxiv.org/abs/2106.07188, DOI:
   https://doi.org/10.62918/hjma.v4i1.51. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2106_07188.Embedding
public import Papers.arxiv_2106_07188.HyperbolicCrossLemma3

import TauCeti.Analysis.Fourier.Torus.Decay

/-!
# Exact Order of Step Hyperbolic-Cross Approximation in Anisotropic Lorentz–Zygmund Spaces

This module proves Section 2 of Gabdolla Akishev, *"On exact estimates of the order of
approximation of functions of several variables in the anisotropic Lorentz-Zygmund space"*,
`arXiv:2106.07188v2` (`main.tex`, lines 1129–1296), under standard
Lean axioms:

* Universal finiteness of class best approximation: `eClassBestTrigApprox_lt_top`.
* Repaired Theorem 1 (`((n : ℝ) + 1) ^ E`, `(n : ℝ) ^ E`, and `|A| = 2` recovery):
  `theorem_one_exact_order_succ`, `theorem_one_exact_order`, `theorem_one_card_two`.
* Counterexamples to the literal line 1136 condition of Theorem 1 (`m = 3` and `|A| = 1`):
  `not_theorem_one_literal_m_three`, `not_theorem_one_literal_singleton`.
* Section 2, Remark 2 specializations: `remark_two_anisotropic_lorentz`,
  `remark_two_temlyakov_romanyuk`, `remark_two_prefix_active`.
* Non-degenerate `m = 3` anisotropic witness (`θ = (6, 2, ∞)`, `A = {0, 2}`):
  `theorem_one_nontrivial_witness_m_three`.

See `README.md#formalization-notes` (Item 4) for the compiled-source admissibility discrepancy
in Section 2, Theorem 1 (`main.tex`, lines 1132 and 1136).
-/

public section

open scoped ENNReal NNReal

namespace Papers.arxiv_2106_07188

/-! ### Part 1: Universal Finiteness of Class Best Approximation -/

/-- Universal finiteness of the Nikol'skii–Besov class best step hyperbolic-cross trigonometric
approximation `E_n^{(γ̄')}(S^{r̄}_{p̄, ᾱ, τ̄₁, θ̄} B)_{q̄, β̄, τ̄₂}` for all `m : ℕ` and
admissible parameters (`1 < p_j < q_j`, `1 < τ_{1,j}, τ_{2,j}`, `0 < θ_j ≤ ∞`,
`r_j > 1 / p_j - 1 / q_j`, `γ'_j > 0`). -/
theorem eClassBestTrigApprox_lt_top {m : ℕ}
    {p q τ₁ τ₂ : Fin m → ℝ} (hp : ∀ j, 1 < p j) (hpq : ∀ j, p j < q j)
    (hτ₁ : ∀ j, 1 < τ₁ j) (hτ₂ : ∀ j, 1 < τ₂ j)
    {θ : Fin m → ℝ≥0∞} (hθ : ∀ j, 0 < θ j)
    {r γ' : Fin m → ℝ} (hr : ∀ j, 1 / p j - 1 / q j < r j) (hγ' : ∀ j, 0 < γ' j)
    (α β : Fin m → ℝ) (n : ℕ) :
    eClassBestTrigApprox γ' n p α τ₁ θ r q β τ₂ < ∞ := by
  obtain ⟨C, _, hC⟩ := eClassBestTrigApprox_le_dualGap_mixedSeqNorm hp hpq hτ₁ hτ₂ hθ hr hγ' α β
  let ε₂ : Fin m → ℝ≥0∞ := fun j ↦ dualGapExponent (ENNReal.ofReal (τ₂ j)) (θ j)
  let u : Fin m → ℕ → ℝ≥0∞ := fun j k ↦ ENNReal.ofReal
    ((2 : ℝ) ^ (-(k : ℝ) * (r j + 1 / q j - 1 / p j)) * ((k : ℝ) + 1) ^ (β j - α j))
  have hmono : eMixedSeqNorm ε₂ (Set.indicator (hypCrossComplement (n : ℝ) γ') fun s ↦
      ENNReal.ofReal (∏ j : Fin m,
        (2 : ℝ) ^ (-(s j : ℝ) * (r j + 1 / q j - 1 / p j)) * ((s j : ℝ) + 1) ^ (β j - α j))) ≤
      eMixedSeqNorm ε₂ (fun s ↦ ∏ j : Fin m, u j (s j)) := by
    refine eMixedSeqNorm_mono fun s ↦ ?_
    by_cases hs : s ∈ hypCrossComplement (n : ℝ) γ'
    · rw [Set.indicator_of_mem hs, ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ by positivity]
    · rw [Set.indicator_of_notMem hs]; exact zero_le
  have h1d_lt : ∀ j : Fin m, eSeqNorm1D (ε₂ j) (u j) < ∞ := fun j ↦ by
    have hρj : 0 < r j + 1 / q j - 1 / p j := by linarith [hr j]
    have hεj : 0 < ε₂ j := dualGapExponent_pos
      (ENNReal.ofReal_pos.2 (zero_lt_one.trans (hτ₂ j))) ENNReal.ofReal_lt_top (hθ j)
    obtain ⟨Cj, _, htail⟩ := tail_eSeqNorm1D_le zero_lt_one hρj zero_lt_one hεj (β j - α j)
    have hu_eq : u j = fun k : ℕ ↦ if (0 : ℝ) ≤ (k : ℝ) * 1 then ENNReal.ofReal
        ((2 : ℝ) ^ (-(k : ℝ) * (r j + 1 / q j - 1 / p j) * 1) * ((k : ℝ) + 1) ^ (β j - α j))
        else 0 := by
      ext k
      rw [ite_eq_left_iff.2 fun h ↦ absurd (by positivity : (0 : ℝ) ≤ (k : ℝ) * 1) h, mul_one]
    rw [hu_eq]
    exact (htail 0 le_rfl).trans_lt ENNReal.ofReal_lt_top
  refine (hC n).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_)
  exact (hmono.trans_eq (eMixedSeqNorm_prod_fn ε₂ u)).trans_lt
    (ENNReal.prod_lt_top fun j _ ↦ h1d_lt j)

/-! ### Part 2: Algebraic and Asymptotic Helpers for Theorem 1 -/

private lemma prod_weight_eq_two_rpow_sum {m : ℕ} {ρ : ℝ} (hρ : ρ ≠ 0)
    (r p q α β : Fin m → ℝ) (s : Fin m → ℕ) :
    (∏ j : Fin m, (2 : ℝ) ^ (-(s j : ℝ) * (r j + 1 / q j - 1 / p j)) *
        ((s j : ℝ) + 1) ^ (β j - α j)) =
      (2 : ℝ) ^ (-ρ * ∑ j : Fin m, (s j : ℝ) * ((r j + 1 / q j - 1 / p j) / ρ)) *
        ∏ j : Fin m, ((s j : ℝ) + 1) ^ (β j - α j) := by
  rw [Finset.prod_mul_distrib]; congr 1
  simp_rw [show ∀ j : Fin m, (2 : ℝ) ^ (-(s j : ℝ) * (r j + 1 / q j - 1 / p j)) =
      (2 : ℝ) ^ (-ρ * ((s j : ℝ) * ((r j + 1 / q j - 1 / p j) / ρ))) from
    fun j ↦ by congr 1; field_simp [hρ]]
  rw [Finset.mul_sum]
  induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
  | empty => simp
  | insert a S ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, Real.rpow_add two_pos, ih]

private lemma minRatio_eq_one_of_coord {m : ℕ} {γ' γ : Fin (m + 1) → ℝ} (j₀ : Fin (m + 1))
    (hγ0 : γ j₀ = 1) (hγ'_ge : ∀ j, 1 ≤ γ' j) (hγ'_le : ∀ j, γ' j ≤ γ j) :
    minRatio γ' γ = 1 := by
  have hγ'0 : γ' j₀ = 1 := le_antisymm ((hγ'_le j₀).trans_eq hγ0) (hγ'_ge j₀)
  refine le_antisymm ((minRatio_le γ' γ j₀).trans_eq (by rw [hγ0, hγ'0, div_one])) ?_
  rw [minRatio_def, Finset.le_inf'_iff]
  exact fun j _ ↦ (one_le_div (zero_lt_one.trans_le (hγ'_ge j))).2 (hγ'_le j)

private lemma nat_succ_rpow_bounds (E : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    min 1 ((2 : ℝ) ^ E) * (n : ℝ) ^ E ≤ ((n : ℝ) + 1) ^ E ∧
    ((n : ℝ) + 1) ^ E ≤ max 1 ((2 : ℝ) ^ E) * (n : ℝ) ^ E := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := zero_lt_one.trans_le (by exact_mod_cast hn)
  have hlo : (n : ℝ) ≤ (n : ℝ) + 1 := by linarith
  have hhi : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by linarith [show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn]
  rcases le_or_gt 0 E with hE | hE
  · exact ⟨(mul_le_of_le_one_left (by positivity) (min_le_left _ _)).trans
        (Real.rpow_le_rpow hn_pos.le hlo hE),
      ((Real.rpow_le_rpow (by positivity) hhi hE).trans_eq
        (Real.mul_rpow zero_le_two hn_pos.le)).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))⟩
  · exact ⟨(mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans
        ((Real.mul_rpow zero_le_two hn_pos.le).symm.trans_le
          (Real.rpow_le_rpow_of_nonpos (by positivity) hhi hE.le)),
      (Real.rpow_le_rpow_of_nonpos hn_pos hlo hE.le).trans
        (le_mul_of_one_le_left (by positivity) (le_max_left _ _))⟩

/-! ### Part 3: Section 2, Theorem 1 — Exact Asymptotic Order -/

/-- **Theorem 1 (`((n : ℝ) + 1) ^ E` formulation)** (`arXiv:2106.07188v1`, Section 2, pp. 12–15,
lines 1129–1149): exact two-sided order of best step hyperbolic-cross trigonometric approximation
of the Nikol'skii–Besov class `S^{r̄}_{p̄, ᾱ, τ̄₁, θ̄} B` in `L*_{q̄, β̄, τ̄₂}(𝕋^{m+1})` under the
sharp prefix admissibility condition `IsAdmissibleExponent`. -/
theorem theorem_one_exact_order_succ {m : ℕ}
    {p q : Fin (m + 1) → ℝ} (hp : ∀ j, 1 < p j) (hpq : ∀ j, p j < q j)
    (α β : Fin (m + 1) → ℝ)
    {τ₁ τ₂ : Fin (m + 1) → ℝ} (hτ₁ : ∀ j, 1 < τ₁ j) (hτ₂ : ∀ j, 1 < τ₂ j)
    {θ : Fin (m + 1) → ℝ≥0∞} (hθ : ∀ j, 0 < θ j)
    {r : Fin (m + 1) → ℝ} (hr : ∀ j, 1 / p j - 1 / q j < r j)
    {j₀ : Fin (m + 1)} (hj₀ : ∀ j, r j₀ + 1 / q j₀ - 1 / p j₀ ≤ r j + 1 / q j - 1 / p j)
    {γ' : Fin (m + 1) → ℝ} (hγ'_ge : ∀ j, 1 ≤ γ' j)
    (hγ'_le : ∀ j, γ' j ≤ (r j + 1 / q j - 1 / p j) / (r j₀ + 1 / q j₀ - 1 / p j₀))
    (hadm : IsAdmissibleExponent
      (activeCoords γ' (fun j ↦ (r j + 1 / q j - 1 / p j) / (r j₀ + 1 / q j₀ - 1 / p j₀)))
      (activeCoords_nonempty γ' _)
      (fun j ↦ dualGapExponent (ENNReal.ofReal (τ₂ j)) (θ j)) (fun j ↦ β j - α j)) :
    let ρ := r j₀ + 1 / q j₀ - 1 / p j₀
    let γ := fun j ↦ (r j + 1 / q j - 1 / p j) / ρ
    let A := activeCoords γ' γ
    let j₁ := A.min' (activeCoords_nonempty γ' γ)
    let E := ∑ j ∈ A, (β j - α j) +
      ∑ j ∈ A.erase j₁, max (1 / τ₂ j - (θ j)⁻¹.toReal) 0
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ n : ℕ, 1 ≤ n →
      c₁ * ((2 : ℝ) ^ (-(n : ℝ) * ρ) * ((n : ℝ) + 1) ^ E) ≤
        classBestTrigApprox γ' n p α τ₁ θ r q β τ₂ ∧
      classBestTrigApprox γ' n p α τ₁ θ r q β τ₂ ≤
        c₂ * ((2 : ℝ) ^ (-(n : ℝ) * ρ) * ((n : ℝ) + 1) ^ E) := by
  dsimp only
  let ρ : ℝ := r j₀ + 1 / q j₀ - 1 / p j₀
  have hρ : 0 < ρ := by dsimp [ρ]; linarith [hr j₀]
  let γ : Fin (m + 1) → ℝ := fun j ↦ (r j + 1 / q j - 1 / p j) / ρ
  have hγ'_pos : ∀ j, 0 < γ' j := fun j ↦ zero_lt_one.trans_le (hγ'_ge j)
  have hmin : minRatio γ' γ = 1 := minRatio_eq_one_of_coord j₀ (div_self hρ.ne') hγ'_ge hγ'_le
  let ε₂ : Fin (m + 1) → ℝ≥0∞ := fun j ↦ dualGapExponent (ENNReal.ofReal (τ₂ j)) (θ j)
  have hε₂_pos : ∀ j, 0 < ε₂ j := fun j ↦
    dualGapExponent_pos (ENNReal.ofReal_pos.2 (zero_lt_one.trans (hτ₂ j)))
      ENNReal.ofReal_lt_top (hθ j)
  let A := activeCoords γ' γ; let hA := activeCoords_nonempty γ' γ
  let E : ℝ := ∑ j ∈ A, (β j - α j) + ∑ j ∈ A.erase (A.min' hA), max (1 / τ₂ j - (θ j)⁻¹.toReal) 0
  have hsetE : setExponent A hA ε₂ (fun j ↦ β j - α j) = E := by
    rw [setExponent_def]; congr 1
    exact Finset.sum_congr rfl fun j _ ↦
      inv_dualGapExponent_ofReal_toReal (zero_lt_one.trans (hτ₂ j)) (hθ j)
  obtain ⟨C_emb, hC_emb, hemb⟩ :=
    eClassBestTrigApprox_le_dualGap_mixedSeqNorm hp hpq hτ₁ hτ₂ hθ hr hγ'_pos α β
  obtain ⟨C_l3, hC_l3, hl3⟩ :=
    lemma_three_ennreal hγ'_pos hγ'_le hε₂_pos hρ (fun j ↦ β j - α j) hadm
  obtain ⟨c_pkt, hc_pkt, hpkt⟩ := exists_shellPacket_lower_bound (r := r) hp hpq hτ₁ hτ₂ hθ
    (fun j ↦ by linarith [hr j₀, hj₀ j]) γ' α β
  obtain ⟨c_seq, hc_seq, hseq⟩ :=
    exists_theorem_one_lower_test_set hγ'_pos hγ'_le hmin hρ hτ₂ hθ (fun j ↦ β j - α j)
  refine ⟨c_pkt * c_seq, mul_pos hc_pkt hc_seq, C_emb * C_l3, mul_pos hC_emb hC_l3, fun n hn ↦ ?_⟩
  have hw_eq : (fun s : Fin (m + 1) → ℕ ↦ ENNReal.ofReal (∏ j : Fin (m + 1),
        (2 : ℝ) ^ (-(s j : ℝ) * (r j + 1 / q j - 1 / p j)) * ((s j : ℝ) + 1) ^ (β j - α j))) =
      fun s ↦ ENNReal.ofReal ((2 : ℝ) ^ (-ρ * ∑ j, (s j : ℝ) * γ j) *
        ∏ j, ((s j : ℝ) + 1) ^ (β j - α j)) :=
    funext fun s ↦ congrArg ENNReal.ofReal (prod_weight_eq_two_rpow_sum hρ.ne' r p q α β s)
  constructor
  · obtain ⟨Λ, hΛ_ne, hΛ_ge1, hΛ_cross, hM0, hMtop, hΛ_lo⟩ := hseq n hn
    set Mθ : ℝ≥0∞ := eMixedSeqNorm θ (Set.indicator (Λ : Set _) fun _ ↦ 1)
    have hpkt_n := hpkt n Λ hΛ_ne hΛ_ge1 hΛ_cross
    rw [hw_eq] at hpkt_n; rw [hsetE] at hΛ_lo
    have hmul_lo : ENNReal.ofReal
          (c_pkt * c_seq * ((2 : ℝ) ^ (-(n : ℝ) * ρ) * ((n : ℝ) + 1) ^ E)) * Mθ ≤
        eClassBestTrigApprox γ' n p α τ₁ θ r q β τ₂ * Mθ := by
      rw [show ENNReal.ofReal (c_pkt * c_seq * ((2 : ℝ) ^ (-(n : ℝ) * ρ) * ((n : ℝ) + 1) ^ E)) =
          ENNReal.ofReal c_pkt *
            ENNReal.ofReal (c_seq * (2 : ℝ) ^ (-(n : ℝ) * ρ) * ((n : ℝ) + 1) ^ E) by
        rw [← ENNReal.ofReal_mul hc_pkt.le]; congr 1; ring, mul_assoc]
      exact (mul_le_mul_right hΛ_lo _).trans hpkt_n
    have he_lo : ENNReal.ofReal (c_pkt * c_seq * ((2 : ℝ) ^ (-(n : ℝ) * ρ) * ((n : ℝ) + 1) ^ E)) ≤
        eClassBestTrigApprox γ' n p α τ₁ θ r q β τ₂ := by
      simpa only [mul_assoc, ENNReal.mul_inv_cancel hM0 hMtop, mul_one] using
        mul_le_mul_left hmul_lo Mθ⁻¹
    have hfin := eClassBestTrigApprox_lt_top hp hpq hτ₁ hτ₂ hθ hr hγ'_pos α β n
    rw [classBestTrigApprox_def]
    exact (ENNReal.toReal_ofReal (by positivity)).symm.trans_le (ENNReal.toReal_mono hfin.ne he_lo)
  · have hemb_n := hemb n; have hl3_n := hl3 n
    rw [hw_eq] at hemb_n; rw [hmin, mul_one, hsetE] at hl3_n
    have he_hi : eClassBestTrigApprox γ' n p α τ₁ θ r q β τ₂ ≤
        ENNReal.ofReal ((C_emb * C_l3) * ((2 : ℝ) ^ (-(n : ℝ) * ρ) * ((n : ℝ) + 1) ^ E)) := by
      refine (hemb_n.trans (mul_le_mul_right hl3_n _)).trans_eq ?_
      rw [← ENNReal.ofReal_mul hC_emb.le]; congr 1; ring
    rw [classBestTrigApprox_def]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top he_hi).trans_eq
      (ENNReal.toReal_ofReal (by positivity))

/-- **Theorem 1** (`arXiv:2106.07188v1`, Section 2, pp. 12–15, lines 1129–1149): exact order
`2^{-n (r_{j₀} + 1 / q_{j₀} - 1 / p_{j₀})} n^E` for `n ≥ 1` of the step hyperbolic-cross best
trigonometric approximation of `S^{r̄}_{p̄, ᾱ, τ̄₁, θ̄} B` in `L*_{q̄, β̄, τ̄₂}(𝕋^{m+1})`. -/
theorem theorem_one_exact_order {m : ℕ}
    {p q : Fin (m + 1) → ℝ} (hp : ∀ j, 1 < p j) (hpq : ∀ j, p j < q j)
    (α β : Fin (m + 1) → ℝ)
    {τ₁ τ₂ : Fin (m + 1) → ℝ} (hτ₁ : ∀ j, 1 < τ₁ j) (hτ₂ : ∀ j, 1 < τ₂ j)
    {θ : Fin (m + 1) → ℝ≥0∞} (hθ : ∀ j, 0 < θ j)
    {r : Fin (m + 1) → ℝ} (hr : ∀ j, 1 / p j - 1 / q j < r j)
    {j₀ : Fin (m + 1)} (hj₀ : ∀ j, r j₀ + 1 / q j₀ - 1 / p j₀ ≤ r j + 1 / q j - 1 / p j)
    {γ' : Fin (m + 1) → ℝ} (hγ'_ge : ∀ j, 1 ≤ γ' j)
    (hγ'_le : ∀ j, γ' j ≤ (r j + 1 / q j - 1 / p j) / (r j₀ + 1 / q j₀ - 1 / p j₀))
    (hadm : IsAdmissibleExponent
      (activeCoords γ' (fun j ↦ (r j + 1 / q j - 1 / p j) / (r j₀ + 1 / q j₀ - 1 / p j₀)))
      (activeCoords_nonempty γ' _)
      (fun j ↦ dualGapExponent (ENNReal.ofReal (τ₂ j)) (θ j)) (fun j ↦ β j - α j)) :
    let ρ := r j₀ + 1 / q j₀ - 1 / p j₀
    let γ := fun j ↦ (r j + 1 / q j - 1 / p j) / ρ
    let A := activeCoords γ' γ
    let j₁ := A.min' (activeCoords_nonempty γ' γ)
    let E := ∑ j ∈ A, (β j - α j) +
      ∑ j ∈ A.erase j₁, max (1 / τ₂ j - (θ j)⁻¹.toReal) 0
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ n : ℕ, 1 ≤ n →
      c₁ * ((2 : ℝ) ^ (-(n : ℝ) * ρ) * (n : ℝ) ^ E) ≤
        classBestTrigApprox γ' n p α τ₁ θ r q β τ₂ ∧
      classBestTrigApprox γ' n p α τ₁ θ r q β τ₂ ≤
        c₂ * ((2 : ℝ) ^ (-(n : ℝ) * ρ) * (n : ℝ) ^ E) := by
  dsimp only
  obtain ⟨c₁, hc₁, c₂, hc₂, hbd⟩ :=
    theorem_one_exact_order_succ hp hpq α β hτ₁ hτ₂ hθ hr hj₀ hγ'_ge hγ'_le hadm
  let ρ := r j₀ + 1 / q j₀ - 1 / p j₀
  let γ := fun j ↦ (r j + 1 / q j - 1 / p j) / ρ
  let A := activeCoords γ' γ
  let E := ∑ j ∈ A, (β j - α j) +
    ∑ j ∈ A.erase (A.min' (activeCoords_nonempty γ' γ)), max (1 / τ₂ j - (θ j)⁻¹.toReal) 0
  refine ⟨c₁ * min 1 ((2 : ℝ) ^ E), mul_pos hc₁ (lt_min zero_lt_one (by positivity)),
    c₂ * max 1 ((2 : ℝ) ^ E), mul_pos hc₂ (lt_of_lt_of_le zero_lt_one (le_max_left _ _)),
    fun n hn ↦ ?_⟩
  obtain ⟨hlo_n, hhi_n⟩ := nat_succ_rpow_bounds E hn
  obtain ⟨h1, h2⟩ := hbd n hn
  refine ⟨?_, ?_⟩
  · exact (by ring : c₁ * min 1 ((2 : ℝ) ^ E) * ((2 : ℝ) ^ (-(n : ℝ) * ρ) * (n : ℝ) ^ E) =
      c₁ * ((2 : ℝ) ^ (-(n : ℝ) * ρ) * (min 1 ((2 : ℝ) ^ E) * (n : ℝ) ^ E))).le.trans
      ((by gcongr : _ ≤ c₁ * ((2 : ℝ) ^ (-(n : ℝ) * ρ) * ((n : ℝ) + 1) ^ E)).trans h1)
  · exact (h2.trans (by gcongr : _ ≤ c₂ * ((2 : ℝ) ^ (-(n : ℝ) * ρ) *
      (max 1 ((2 : ℝ) ^ E) * (n : ℝ) ^ E)))).trans_eq (by ring)

/-- **Two-active-coordinate specialization of Theorem 1** (`main.tex`, line 1136): when
`A = {j₁, j'}` with `j₁ < j'` and `ENNReal.ofReal (τ₂ j') < θ j'`, the literal line 1136 inequality
`0 < min ((β j₁ - α j₁) + (1 / τ₂ j' - (θ j')⁻¹.toReal))
         ((β j' - α j') + (1 / τ₂ j' - (θ j')⁻¹.toReal))`
implies `IsAdmissibleExponent` and yields the exact Theorem 1 asymptotic order verbatim. -/
theorem theorem_one_card_two {m : ℕ}
    {p q : Fin (m + 1) → ℝ} (hp : ∀ j, 1 < p j) (hpq : ∀ j, p j < q j)
    (α β : Fin (m + 1) → ℝ)
    {τ₁ τ₂ : Fin (m + 1) → ℝ} (hτ₁ : ∀ j, 1 < τ₁ j) (hτ₂ : ∀ j, 1 < τ₂ j)
    {θ : Fin (m + 1) → ℝ≥0∞} (hθ : ∀ j, 0 < θ j)
    {r : Fin (m + 1) → ℝ} (hr : ∀ j, 1 / p j - 1 / q j < r j)
    {j₀ : Fin (m + 1)} (hj₀ : ∀ j, r j₀ + 1 / q j₀ - 1 / p j₀ ≤ r j + 1 / q j - 1 / p j)
    {γ' : Fin (m + 1) → ℝ} (hγ'_ge : ∀ j, 1 ≤ γ' j)
    (hγ'_le : ∀ j, γ' j ≤ (r j + 1 / q j - 1 / p j) / (r j₀ + 1 / q j₀ - 1 / p j₀))
    {j₁ j' : Fin (m + 1)} (hj12 : j₁ < j')
    (hA_eq : activeCoords γ'
      (fun j ↦ (r j + 1 / q j - 1 / p j) / (r j₀ + 1 / q j₀ - 1 / p j₀)) = {j₁, j'})
    (hτθ : ENNReal.ofReal (τ₂ j') < θ j')
    (hlit : 0 < min ((β j₁ - α j₁) + (1 / τ₂ j' - (θ j')⁻¹.toReal))
      ((β j' - α j') + (1 / τ₂ j' - (θ j')⁻¹.toReal))) :
    let ρ := r j₀ + 1 / q j₀ - 1 / p j₀
    let γ := fun j ↦ (r j + 1 / q j - 1 / p j) / ρ
    let A := activeCoords γ' γ
    let hA := activeCoords_nonempty γ' γ
    let E := ∑ j ∈ A, (β j - α j) +
      ∑ j ∈ A.erase (A.min' hA), max (1 / τ₂ j - (θ j)⁻¹.toReal) 0
    IsAdmissibleExponent A hA
      (fun j ↦ dualGapExponent (ENNReal.ofReal (τ₂ j)) (θ j)) (fun j ↦ β j - α j) ∧
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ n : ℕ, 1 ≤ n →
      c₁ * ((2 : ℝ) ^ (-(n : ℝ) * ρ) * (n : ℝ) ^ E) ≤
        classBestTrigApprox γ' n p α τ₁ θ r q β τ₂ ∧
      classBestTrigApprox γ' n p α τ₁ θ r q β τ₂ ≤
        c₂ * ((2 : ℝ) ^ (-(n : ℝ) * ρ) * (n : ℝ) ^ E) := by
  dsimp only
  let γ := fun j ↦ (r j + 1 / q j - 1 / p j) / (r j₀ + 1 / q j₀ - 1 / p j₀)
  let ε₂ := fun j ↦ dualGapExponent (ENNReal.ofReal (τ₂ j)) (θ j)
  have hε_ne_top : ε₂ j' ≠ ∞ := by
    dsimp [ε₂]; rw [dualGapExponent_def, ite_eq_right_iff.2 fun h ↦ absurd h (not_le_of_gt hτθ)]
    exact ENNReal.ofReal_ne_top
  have hgap_pos : 0 < 1 / τ₂ j' - (θ j')⁻¹.toReal := by
    have hτpos : 0 < τ₂ j' := zero_lt_one.trans (hτ₂ j')
    rcases eq_or_ne (θ j') ∞ with htop | hntop
    · rw [htop, ENNReal.inv_top, ENNReal.toReal_zero, sub_zero]; positivity
    · have hlt_r : τ₂ j' < (θ j').toReal := by
        simpa only [ENNReal.toReal_ofReal hτpos.le] using
          (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top hntop).2 hτθ
      rw [ENNReal.toReal_inv, ← one_div]
      exact sub_pos.2 (one_div_lt_one_div_of_lt hτpos hlt_r)
  have hinv_eq : (ε₂ j')⁻¹.toReal = 1 / τ₂ j' - (θ j')⁻¹.toReal := by
    dsimp [ε₂]
    rw [inv_dualGapExponent_ofReal_toReal (zero_lt_one.trans (hτ₂ j')) (hθ j'),
      max_eq_left hgap_pos.le]
  have hadm : IsAdmissibleExponent (activeCoords γ' γ) (activeCoords_nonempty γ' γ) ε₂
      (fun j ↦ β j - α j) := by
    rw [isAdmissibleExponent_iff_pair_of_ne_top hj12 hA_eq hε_ne_top, hinv_eq]
    exact lt_min_iff.1 hlit
  exact ⟨hadm, theorem_one_exact_order hp hpq α β hτ₁ hτ₂ hθ hr hj₀ hγ'_ge hγ'_le hadm⟩

/-! ### Part 4: Counterexamples to the Literal Line 1136 Condition of Theorem 1 -/

private lemma eSeqNorm1D_ite_singleton {η : ℝ≥0∞} (hη : 0 < η) (k₀ : ℕ) (c : ℝ≥0∞) :
    eSeqNorm1D η (fun k ↦ if k = k₀ then c else 0) = c := by
  rcases eq_or_ne η ∞ with rfl | hntop
  · rw [eSeqNorm1D_top]
    exact le_antisymm (iSup_le fun k ↦ by split_ifs <;> simp)
      (by simpa using le_iSup (fun k ↦ if k = k₀ then c else 0) k₀)
  · have hp : 0 < η.toReal := ENNReal.toReal_pos hη.ne' hntop
    rw [eSeqNorm1D_eq_tsum_rpow hη.ne' hntop, tsum_eq_single k₀ fun k hk ↦ by
      simp [hk, ENNReal.zero_rpow_of_pos hp]]
    simp only [↓reduceIte, ← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one]

private lemma eMixedSeqNorm_singleton_indicator {m : ℕ} {η : Fin m → ℝ≥0∞} (hη : ∀ j, 0 < η j)
    (s₀ : Fin m → ℕ) (a : (Fin m → ℕ) → ℝ≥0∞) :
    eMixedSeqNorm η (Set.indicator ({s₀} : Set (Fin m → ℕ)) a) = a s₀ := by
  have hfac : Set.indicator ({s₀} : Set (Fin m → ℕ)) a =
      fun s ↦ a s₀ * ∏ j : Fin m, if s j = s₀ j then (1 : ℝ≥0∞) else 0 := by
    ext s; by_cases hs : s = s₀
    · subst hs; simp
    · obtain ⟨j, hj⟩ : ∃ j, s j ≠ s₀ j := by contrapose! hs; exact funext hs
      have hp : (∏ i : Fin m, if s i = s₀ i then (1 : ℝ≥0∞) else 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])
      simp [hs, hp]
  rw [hfac, eMixedSeqNorm_const_mul, eMixedSeqNorm_prod_fn η fun j k ↦ if k = s₀ j then 1 else 0]
  simp [eSeqNorm1D_ite_singleton (hη _)]

/-- **Counterexample to the literal Theorem 1 condition for `m = 3`** (`arXiv:2106.07188v1`,
Section 2, line 1136): for the all-finite parameters `p = (2, 2, 2)`, `q = (4, 4, 4)`,
`r = (1, 1, 1)`, `τ₁ = (2, 2, 2)`, `τ₂ = (4/3, 4/3, 4/3)`, `θ = (4, 4, 4)`, `α = (0, 0, 0)`,
`β = (3, -3, 2)`, and `γ' = γ = (1, 1, 1)`, every standing hypothesis of Theorem 1 and the literal
two-term inequality at line 1136 (`min 1 (5/2) = 1 > 0`) hold with claimed exponent `E = 3` and
`ρ = 3/4`, yet single-shell Nikol'skii–Besov test functions at `s = (k, 1, k)` (`n = 2k`) force
growth `≫ 2^{-3n/4} n^5`, refuting the claimed upper bound `O(2^{-3n/4} n^3)`. -/
theorem not_theorem_one_literal_m_three :
    let p : Fin 3 → ℝ := ![2, 2, 2]; let q : Fin 3 → ℝ := ![4, 4, 4]
    let r : Fin 3 → ℝ := ![1, 1, 1]; let τ₁ : Fin 3 → ℝ := ![2, 2, 2]
    let τ₂ : Fin 3 → ℝ := ![4 / 3, 4 / 3, 4 / 3]; let θ : Fin 3 → ℝ≥0∞ := ![4, 4, 4]
    let α : Fin 3 → ℝ := ![0, 0, 0]; let β : Fin 3 → ℝ := ![3, -3, 2]
    let γ' : Fin 3 → ℝ := ![1, 1, 1]; let ρ := r 0 + 1 / q 0 - 1 / p 0
    let γ := fun j ↦ (r j + 1 / q j - 1 / p j) / ρ
    let A := activeCoords γ' γ; let hA := activeCoords_nonempty γ' γ
    let j₁ := A.min' hA; let j' := A.max' hA
    let E := ∑ j ∈ A, (β j - α j) + ∑ j ∈ A.erase j₁, max (1 / τ₂ j - (θ j)⁻¹.toReal) 0
    (∀ j, 1 < p j ∧ p j < q j ∧ 1 < τ₁ j ∧ 1 < τ₂ j ∧ 0 < θ j ∧ θ j < ∞ ∧
      1 / p j - 1 / q j < r j ∧ γ j = 1 ∧ 1 ≤ γ' j ∧ γ' j ≤ γ j) ∧
    (A = Finset.univ ∧ j₁ = 0 ∧ j' = 2 ∧ ρ = 3 / 4 ∧ E = 3) ∧
    0 < min (∑ j ∈ A.erase j', (β j - α j) + ∑ j ∈ A.erase j₁, (1 / τ₂ j - (θ j)⁻¹.toReal))
      ((β j' - α j') + (1 / τ₂ j' - (θ j')⁻¹.toReal)) ∧
    ¬ ∃ C > 0, ∀ n : ℕ, 1 ≤ n →
      classBestTrigApprox γ' n p α τ₁ θ r q β τ₂ ≤
        C * ((2 : ℝ) ^ (-(n : ℝ) * (3 / 4)) * (n : ℝ) ^ (3 : ℝ)) := by
  intro p q r τ₁ τ₂ θ α β γ' ρ γ A hA j₁ j' E
  have hρ : ρ = 3 / 4 := by dsimp [ρ, r, q, p]; norm_num
  have hγ_eq : ∀ j : Fin 3, γ j = 1 := fun j ↦ by fin_cases j <;> (dsimp [γ, ρ, r, q, p]; norm_num)
  have hstand : ∀ j : Fin 3, 1 < p j ∧ p j < q j ∧ 1 < τ₁ j ∧ 1 < τ₂ j ∧ 0 < θ j ∧ θ j < ∞ ∧
      1 / p j - 1 / q j < r j ∧ γ j = 1 ∧ 1 ≤ γ' j ∧ γ' j ≤ γ j := fun j ↦ by
    fin_cases j <;>
      refine ⟨by dsimp [p]; norm_num, by dsimp [p, q]; norm_num, by dsimp [τ₁]; norm_num,
        by dsimp [τ₂]; norm_num, by dsimp [θ]; norm_num, by dsimp [θ]; exact ENNReal.coe_lt_top,
        by dsimp [p, q, r]; norm_num, hγ_eq _, by dsimp [γ']; norm_num,
        by rw [hγ_eq]; dsimp [γ']; norm_num⟩
  have hmin : minRatio γ' γ = 1 := minRatio_eq_one_of_coord 0 (hγ_eq 0)
    (fun j ↦ (hstand j).2.2.2.2.2.2.2.2.1) (fun j ↦ (hstand j).2.2.2.2.2.2.2.2.2)
  have hA_eq : A = Finset.univ := by
    ext j; simp only [A, mem_activeCoords, hmin, Finset.mem_univ, iff_true, hγ_eq j]
    fin_cases j <;> (dsimp [γ']; norm_num)
  have hj₁_eq : j₁ = 0 := by
    dsimp [j₁]; rw [Finset.min'_eq_iff]; exact ⟨by rw [hA_eq]; simp, fun y _ ↦ Fin.zero_le y⟩
  have hj'_eq : j' = 2 := by
    dsimp [j']; rw [Finset.max'_eq_iff]; refine ⟨by rw [hA_eq]; simp, fun y _ ↦ ?_⟩
    fin_cases y <;> decide
  have her_j1 : A.erase j₁ = {1, 2} := by rw [hj₁_eq, hA_eq]; decide
  have her_j' : A.erase j' = {0, 1} := by rw [hj'_eq, hA_eq]; decide
  have hgap_val : ∀ j : Fin 3, 1 / τ₂ j - (θ j)⁻¹.toReal = 1 / 2 := fun j ↦ by
    fin_cases j <;> (dsimp [τ₂, θ]; simp [ENNReal.toReal_inv]; norm_num)
  have hE_eq : E = 3 := by
    dsimp [E]; rw [her_j1, hA_eq, Fin.sum_univ_three]; simp only [hgap_val]
    rw [Finset.sum_pair (by decide)]; dsimp [α, β]; norm_num
  refine ⟨hstand, ⟨hA_eq, hj₁_eq, hj'_eq, hρ, hE_eq⟩, ?_, ?_⟩
  · rw [her_j', her_j1, hj'_eq]; simp only [hgap_val]
    rw [Finset.sum_pair (by decide), Finset.sum_pair (by decide)]; dsimp [α, β]; norm_num
  · rintro ⟨C, hC, hupper⟩
    obtain ⟨c, hc, hpkt⟩ := exists_shellPacket_lower_bound
      (fun j ↦ (hstand j).1) (fun j ↦ (hstand j).2.1)
      (fun j ↦ (hstand j).2.2.1) (fun j ↦ (hstand j).2.2.2.1)
      (fun j ↦ (hstand j).2.2.2.2.1) (fun j ↦ (hstand j).2.2.2.2.2.2.1) γ' α β
    let c₀ : ℝ := c * (1 / 8) * (2 : ℝ) ^ (-3 / 4 : ℝ)
    have hc₀ : 0 < c₀ := by positivity
    let k : ℕ := ⌈8 * C / c₀⌉₊ + 1; let n : ℕ := 2 * k; let s₀ : Fin 3 → ℕ := ![k, 1, k]
    have hk1 : 1 ≤ k := Nat.succ_le_succ (Nat.zero_le _)
    have hs₀_ge1 : ∀ j : Fin 3, 1 ≤ s₀ j := fun j ↦ by fin_cases j <;> simp [s₀, hk1]
    have hs₀_cross : (n : ℝ) ≤ ∑ j : Fin 3, (s₀ j : ℝ) * γ' j := by
      rw [Fin.sum_univ_three]; dsimp [s₀, γ', n]; push_cast; linarith
    have hpkt_k := hpkt n {s₀} (Finset.singleton_nonempty s₀)
      (fun s hs ↦ (Finset.mem_singleton.1 hs) ▸ hs₀_ge1)
      (fun s hs ↦ (Finset.mem_singleton.1 hs) ▸ hs₀_cross)
    rw [Finset.coe_singleton,
      eMixedSeqNorm_singleton_indicator (fun j ↦ (hstand j).2.2.2.2.1),
      eMixedSeqNorm_singleton_indicator (fun j ↦
        ENNReal.ofReal_pos.2 (zero_lt_one.trans (hstand j).2.2.2.1)), mul_one,
      ← ENNReal.ofReal_mul hc.le] at hpkt_k
    have hw_eval : c * (∏ j : Fin 3,
        (2 : ℝ) ^ (-(s₀ j : ℝ) * (r j + 1 / q j - 1 / p j)) * ((s₀ j : ℝ) + 1) ^ (β j - α j)) =
        c₀ * (2 : ℝ) ^ (-(n : ℝ) * (3 / 4)) * ((k : ℝ) + 1) ^ 5 := by
      rw [Fin.prod_univ_three]; dsimp [s₀, r, q, p, α, β, c₀, n]
      have h12 : (1 + 1 : ℝ) ^ (-3 - 0 : ℝ) = 1 / 8 := by norm_num
      have hk3 : ((k : ℝ) + 1) ^ (3 - 0 : ℝ) = ((k : ℝ) + 1) ^ 3 := by norm_num [Real.rpow_natCast]
      have hk2 : ((k : ℝ) + 1) ^ (2 - 0 : ℝ) = ((k : ℝ) + 1) ^ 2 := by norm_num [Real.rpow_natCast]
      rw [Nat.cast_one, h12, hk3, hk2, show (1 + 1 / 4 - 1 / 2 : ℝ) = 3 / 4 by norm_num]
      have h2_combine : (2 : ℝ) ^ (-(k : ℝ) * (3 / 4)) * (2 : ℝ) ^ (-1 * (3 / 4) : ℝ) *
          (2 : ℝ) ^ (-(k : ℝ) * (3 / 4)) =
          (2 : ℝ) ^ (-3 / 4 : ℝ) * (2 : ℝ) ^ (-(((2 * k : ℕ) : ℝ)) * (3 / 4)) := by
        rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
        congr 1; push_cast; ring
      calc c * ((2 : ℝ) ^ (-(k : ℝ) * (3 / 4)) * ((k : ℝ) + 1) ^ 3 *
            ((2 : ℝ) ^ (-1 * (3 / 4) : ℝ) * (1 / 8)) *
            ((2 : ℝ) ^ (-(k : ℝ) * (3 / 4)) * ((k : ℝ) + 1) ^ 2))
          = c * (1 / 8) * ((2 : ℝ) ^ (-(k : ℝ) * (3 / 4)) * (2 : ℝ) ^ (-1 * (3 / 4) : ℝ) *
              (2 : ℝ) ^ (-(k : ℝ) * (3 / 4))) * (((k : ℝ) + 1) ^ 3 * ((k : ℝ) + 1) ^ 2) := by ring
        _ = c * (1 / 8) * (2 : ℝ) ^ (-3 / 4 : ℝ) *
              (2 : ℝ) ^ (-(((2 * k : ℕ) : ℝ)) * (3 / 4)) * ((k : ℝ) + 1) ^ 5 := by
            rw [h2_combine]; ring
    rw [hw_eval] at hpkt_k
    have hfin := eClassBestTrigApprox_lt_top
      (fun j ↦ (hstand j).1) (fun j ↦ (hstand j).2.1)
      (fun j ↦ (hstand j).2.2.1) (fun j ↦ (hstand j).2.2.2.1)
      (fun j ↦ (hstand j).2.2.2.2.1) (fun j ↦ (hstand j).2.2.2.2.2.2.1)
      (fun j ↦ zero_lt_one.trans_le (hstand j).2.2.2.2.2.2.2.2.1) α β n
    have hcomb : c₀ * (2 : ℝ) ^ (-(n : ℝ) * (3 / 4)) * ((k : ℝ) + 1) ^ 5 ≤
        C * ((2 : ℝ) ^ (-(n : ℝ) * (3 / 4)) * (n : ℝ) ^ (3 : ℝ)) := by
      refine (ENNReal.toReal_ofReal (by positivity)).symm.trans_le
        ((ENNReal.toReal_mono hfin.ne hpkt_k).trans ?_)
      rw [← classBestTrigApprox_def]; exact hupper n (by omega)
    have hn_pow3 : (n : ℝ) ^ (3 : ℝ) ≤ 8 * ((k : ℝ) + 1) ^ 3 := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        show (n : ℝ) = 2 * (k : ℝ) by dsimp [n]; push_cast; rfl]
      calc (2 * (k : ℝ)) ^ 3 = 8 * (k : ℝ) ^ 3 := by ring
        _ ≤ 8 * ((k : ℝ) + 1) ^ 3 := by gcongr; linarith
    have hcancel2 : c₀ * ((k : ℝ) + 1) ^ 5 ≤ 8 * C * ((k : ℝ) + 1) ^ 3 := by
      refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (-(n : ℝ) * (3 / 4)))
      calc (2 : ℝ) ^ (-(n : ℝ) * (3 / 4)) * (c₀ * ((k : ℝ) + 1) ^ 5)
          = c₀ * (2 : ℝ) ^ (-(n : ℝ) * (3 / 4)) * ((k : ℝ) + 1) ^ 5 := by ring
        _ ≤ C * ((2 : ℝ) ^ (-(n : ℝ) * (3 / 4)) * (8 * ((k : ℝ) + 1) ^ 3)) :=
            hcomb.trans (by gcongr)
        _ = (2 : ℝ) ^ (-(n : ℝ) * (3 / 4)) * (8 * C * ((k : ℝ) + 1) ^ 3) := by ring
    have hsq : c₀ * ((k : ℝ) + 1) ^ 2 ≤ 8 * C :=
      le_of_mul_le_mul_right (by linarith [show c₀ * ((k : ℝ) + 1) ^ 2 * ((k : ℝ) + 1) ^ 3 =
        c₀ * ((k : ℝ) + 1) ^ 5 by ring]) (by positivity : (0 : ℝ) < ((k : ℝ) + 1) ^ 3)
    have hk_lin : (k : ℝ) + 1 ≤ ((k : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) k]
    have hk_le_div : (k : ℝ) + 1 ≤ 8 * C / c₀ :=
      (le_div_iff₀' hc₀).2 ((mul_le_mul_of_nonneg_left hk_lin hc₀.le).trans hsq)
    have hk_gt : 8 * C / c₀ < (k : ℝ) := by
      dsimp [k]; push_cast; linarith [Nat.le_ceil (8 * C / c₀)]
    linarith

/-- **Counterexample to the literal Theorem 1 condition for `|A| = 1`** (`arXiv:2106.07188v1`,
Section 2, line 1136): for `m = 1` (`Fin 1`) with `p = (2)`, `q = (4)`, `r = (1)`, `τ₁ = (2)`,
`τ₂ = (2)`, `θ = (4)`, `α = (0)`, `β = (-1)`, and `γ' = (1)`, we have `A = {0}` and `j₁ = j' = 0`,
so the literal `min > 0` condition at line 1136 fails (`min 0 (-3/4) ≤ 0`), while the exact
Theorem 1 asymptotic order `2^{-3n/4} n^{-1}` holds unconditionally. -/
theorem not_theorem_one_literal_singleton :
    let p : Fin 1 → ℝ := ![2]; let q : Fin 1 → ℝ := ![4]; let r : Fin 1 → ℝ := ![1]
    let τ₁ : Fin 1 → ℝ := ![2]; let τ₂ : Fin 1 → ℝ := ![2]; let θ : Fin 1 → ℝ≥0∞ := ![4]
    let α : Fin 1 → ℝ := ![0]; let β : Fin 1 → ℝ := ![-1]; let γ' : Fin 1 → ℝ := ![1]
    let ρ := r 0 + 1 / q 0 - 1 / p 0
    let γ := fun j ↦ (r j + 1 / q j - 1 / p j) / ρ
    let A := activeCoords γ' γ; let hA := activeCoords_nonempty γ' γ
    let j₁ := A.min' hA; let j' := A.max' hA
    (∀ j, 1 < p j ∧ p j < q j ∧ 1 < τ₁ j ∧ 1 < τ₂ j ∧ 0 < θ j ∧ θ j < ∞ ∧
      1 / p j - 1 / q j < r j ∧ γ j = 1 ∧ 1 ≤ γ' j ∧ γ' j ≤ γ j) ∧
    (A = {0} ∧ j₁ = 0 ∧ j' = 0) ∧
    ¬ (0 < min (∑ j ∈ A.erase j', (β j - α j) + ∑ j ∈ A.erase j₁, (1 / τ₂ j - (θ j)⁻¹.toReal))
        ((β j' - α j') + (1 / τ₂ j' - (θ j')⁻¹.toReal))) ∧
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ n : ℕ, 1 ≤ n →
      c₁ * ((2 : ℝ) ^ (-(n : ℝ) * (3 / 4)) * (n : ℝ) ^ (-1 : ℝ)) ≤
        classBestTrigApprox γ' n p α τ₁ θ r q β τ₂ ∧
      classBestTrigApprox γ' n p α τ₁ θ r q β τ₂ ≤
        c₂ * ((2 : ℝ) ^ (-(n : ℝ) * (3 / 4)) * (n : ℝ) ^ (-1 : ℝ)) := by
  intro p q r τ₁ τ₂ θ α β γ' ρ γ A hA j₁ j'
  have hρ : ρ = 3 / 4 := by dsimp [ρ, r, q, p]; norm_num
  have hγ_eq : ∀ j : Fin 1, γ j = 1 := fun j ↦ by fin_cases j; dsimp [γ, ρ, r, q, p]; norm_num
  have hstand : ∀ j : Fin 1, 1 < p j ∧ p j < q j ∧ 1 < τ₁ j ∧ 1 < τ₂ j ∧ 0 < θ j ∧ θ j < ∞ ∧
      1 / p j - 1 / q j < r j ∧ γ j = 1 ∧ 1 ≤ γ' j ∧ γ' j ≤ γ j := fun j ↦ by
    fin_cases j
    exact ⟨by dsimp [p]; norm_num, by dsimp [p, q]; norm_num, by dsimp [τ₁]; norm_num,
      by dsimp [τ₂]; norm_num, by dsimp [θ]; norm_num, by dsimp [θ]; exact ENNReal.coe_lt_top,
      by dsimp [p, q, r]; norm_num, hγ_eq 0, by dsimp [γ']; norm_num,
      by rw [hγ_eq]; dsimp [γ']; norm_num⟩
  have hmin : minRatio γ' γ = 1 := minRatio_eq_one_of_coord 0 (hγ_eq 0)
    (fun j ↦ (hstand j).2.2.2.2.2.2.2.2.1) (fun j ↦ (hstand j).2.2.2.2.2.2.2.2.2)
  have hA_eq : A = {0} := by
    ext j; fin_cases j; simp only [A, mem_activeCoords, hmin, Finset.mem_singleton, hγ_eq _]
    dsimp [γ']; norm_num
  have hj₁_eq : j₁ = 0 := by
    dsimp [j₁]; rw [Finset.min'_eq_iff]; exact ⟨by rw [hA_eq]; simp, fun y _ ↦ Fin.zero_le y⟩
  have hj'_eq : j' = 0 := by
    dsimp [j']; rw [Finset.max'_eq_iff]; refine ⟨by rw [hA_eq]; simp, fun y hy ↦ ?_⟩
    rw [hA_eq, Finset.mem_singleton] at hy; rw [hy]
  refine ⟨hstand, ⟨hA_eq, hj₁_eq, hj'_eq⟩, by rw [hj'_eq, hj₁_eq, hA_eq]; simp, ?_⟩
  have hcard1 : A.card = 1 := by rw [hA_eq]; simp
  have hadm := isAdmissibleExponent_of_card_one (hA := hA) hcard1
    (fun j ↦ dualGapExponent (ENNReal.ofReal (τ₂ j)) (θ j)) (fun j ↦ β j - α j)
  obtain ⟨c₁, hc₁, c₂, hc₂, hbd⟩ := theorem_one_exact_order
    (fun j ↦ (hstand j).1) (fun j ↦ (hstand j).2.1) α β
    (fun j ↦ (hstand j).2.2.1) (fun j ↦ (hstand j).2.2.2.1)
    (fun j ↦ (hstand j).2.2.2.2.1) (fun j ↦ (hstand j).2.2.2.2.2.2.1)
    (j₀ := 0) (fun j ↦ by fin_cases j; exact le_rfl)
    (fun j ↦ (hstand j).2.2.2.2.2.2.2.2.1) (fun j ↦ (hstand j).2.2.2.2.2.2.2.2.2) hadm
  have hE_eq : ∑ j ∈ A, (β j - α j) +
      ∑ j ∈ A.erase j₁, max (1 / τ₂ j - (θ j)⁻¹.toReal) 0 = -1 := by
    rw [hj₁_eq, hA_eq, Finset.erase_singleton, Finset.sum_singleton, Finset.sum_empty]
    dsimp [α, β]; norm_num
  refine ⟨c₁, hc₁, c₂, hc₂, fun n hn ↦ ?_⟩
  rw [← hρ, ← hE_eq]; exact hbd n hn

/-! ### Part 5: Section 2, Remark 2 Specializations -/

/-- **Section 2, Remark 2 (anisotropic Lorentz case `α = β = 0`)** (`arXiv:2106.07188v1`, p. 15,
lines 1295–1296): when `α = 0` and `β = 0`, admissibility holds unconditionally for all
`0 < θ_j ≤ ∞` (`isAdmissibleExponent_zero_lam`), yielding exact order
`2^{-n ρ} n^{\sum_{j ∈ A \setminus \{j₁\}} (1 / τ_{2,j} - 1 / θ_j)_+}`. -/
theorem remark_two_anisotropic_lorentz {m : ℕ}
    {p q : Fin (m + 1) → ℝ} (hp : ∀ j, 1 < p j) (hpq : ∀ j, p j < q j)
    {τ₁ τ₂ : Fin (m + 1) → ℝ} (hτ₁ : ∀ j, 1 < τ₁ j) (hτ₂ : ∀ j, 1 < τ₂ j)
    {θ : Fin (m + 1) → ℝ≥0∞} (hθ : ∀ j, 0 < θ j)
    {r : Fin (m + 1) → ℝ} (hr : ∀ j, 1 / p j - 1 / q j < r j)
    {j₀ : Fin (m + 1)} (hj₀ : ∀ j, r j₀ + 1 / q j₀ - 1 / p j₀ ≤ r j + 1 / q j - 1 / p j)
    {γ' : Fin (m + 1) → ℝ} (hγ'_ge : ∀ j, 1 ≤ γ' j)
    (hγ'_le : ∀ j, γ' j ≤ (r j + 1 / q j - 1 / p j) / (r j₀ + 1 / q j₀ - 1 / p j₀)) :
    let ρ := r j₀ + 1 / q j₀ - 1 / p j₀
    let γ := fun j ↦ (r j + 1 / q j - 1 / p j) / ρ
    let A := activeCoords γ' γ
    let j₁ := A.min' (activeCoords_nonempty γ' γ)
    let E := ∑ j ∈ A.erase j₁, max (1 / τ₂ j - (θ j)⁻¹.toReal) 0
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ n : ℕ, 1 ≤ n →
      c₁ * ((2 : ℝ) ^ (-(n : ℝ) * ρ) * (n : ℝ) ^ E) ≤
        classBestTrigApprox γ' n p 0 τ₁ θ r q 0 τ₂ ∧
      classBestTrigApprox γ' n p 0 τ₁ θ r q 0 τ₂ ≤
        c₂ * ((2 : ℝ) ^ (-(n : ℝ) * ρ) * (n : ℝ) ^ E) := by
  dsimp only
  have hε₂_pos : ∀ j : Fin (m + 1), 0 < dualGapExponent (ENNReal.ofReal (τ₂ j)) (θ j) := fun j ↦
    dualGapExponent_pos (ENNReal.ofReal_pos.2 (zero_lt_one.trans (hτ₂ j)))
      ENNReal.ofReal_lt_top (hθ j)
  have hadm : IsAdmissibleExponent
      (activeCoords γ' (fun j ↦ (r j + 1 / q j - 1 / p j) / (r j₀ + 1 / q j₀ - 1 / p j₀)))
      (activeCoords_nonempty γ' _) (fun j ↦ dualGapExponent (ENNReal.ofReal (τ₂ j)) (θ j))
      (fun j ↦ (0 : Fin (m + 1) → ℝ) j - (0 : Fin (m + 1) → ℝ) j) := by
    simpa only [Pi.zero_apply, sub_zero] using
      isAdmissibleExponent_zero_lam _ (activeCoords_nonempty γ' _) hε₂_pos
  obtain ⟨c₁, hc₁, c₂, hc₂, hbd⟩ :=
    theorem_one_exact_order hp hpq 0 0 hτ₁ hτ₂ hθ hr hj₀ hγ'_ge hγ'_le hadm
  exact ⟨c₁, hc₁, c₂, hc₂, fun n hn ↦ by
    simpa only [Pi.zero_apply, sub_zero, Finset.sum_const_zero, zero_add] using hbd n hn⟩

/-- **Section 2, Remark 2 (Temlyakov–Romanyuk isotropic exponent specialization)**
(`arXiv:2106.07188v1`, p. 15, lines 1292–1294): for `α = β = 0`, `p_j = τ_{1,j} = p`,
`q_j = τ_{2,j} = q`, and `θ_j = θ` (`1 < p < q`, `0 < θ ≤ ∞`), the class best approximation has
exact order `2^{-n (r_{j₀} + 1 / q - 1 / p)} n^{(|A| - 1) (1 / q - 1 / θ)_+}`. -/
theorem remark_two_temlyakov_romanyuk {m : ℕ} {p q : ℝ} (hp : 1 < p) (hpq : p < q)
    {θ : ℝ≥0∞} (hθ : 0 < θ) {r : Fin (m + 1) → ℝ} (hr : ∀ j, 1 / p - 1 / q < r j)
    {j₀ : Fin (m + 1)} (hj₀ : ∀ j, r j₀ ≤ r j)
    {γ' : Fin (m + 1) → ℝ} (hγ'_ge : ∀ j, 1 ≤ γ' j)
    (hγ'_le : ∀ j, γ' j ≤ (r j + 1 / q - 1 / p) / (r j₀ + 1 / q - 1 / p)) :
    let ρ := r j₀ + 1 / q - 1 / p
    let γ := fun j ↦ (r j + 1 / q - 1 / p) / ρ
    let A := activeCoords γ' γ
    let E := ((A.card : ℝ) - 1) * max (1 / q - θ⁻¹.toReal) 0
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ n : ℕ, 1 ≤ n →
      c₁ * ((2 : ℝ) ^ (-(n : ℝ) * ρ) * (n : ℝ) ^ E) ≤
        classBestTrigApprox γ' n (fun _ ↦ p) 0 (fun _ ↦ p) (fun _ ↦ θ) r
          (fun _ ↦ q) 0 (fun _ ↦ q) ∧
      classBestTrigApprox γ' n (fun _ ↦ p) 0 (fun _ ↦ p) (fun _ ↦ θ) r
          (fun _ ↦ q) 0 (fun _ ↦ q) ≤
        c₂ * ((2 : ℝ) ^ (-(n : ℝ) * ρ) * (n : ℝ) ^ E) := by
  intro ρ γ A E
  obtain ⟨c₁, hc₁, c₂, hc₂, hbd⟩ := remark_two_anisotropic_lorentz
    (p := fun _ ↦ p) (q := fun _ ↦ q) (fun _ ↦ hp) (fun _ ↦ hpq)
    (τ₁ := fun _ ↦ p) (τ₂ := fun _ ↦ q) (fun _ ↦ hp) (fun _ ↦ hp.trans hpq)
    (θ := fun _ ↦ θ) (fun _ ↦ hθ) hr (fun j ↦ by linarith [hj₀ j]) hγ'_ge hγ'_le
  have hA : A.Nonempty := activeCoords_nonempty γ' γ
  have hsum_const : ∑ _j ∈ A.erase (A.min' hA), max (1 / q - θ⁻¹.toReal) 0 = E := by
    dsimp [E]; rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.min'_mem A hA),
      Nat.cast_sub hA.card_pos, Nat.cast_one]
  refine ⟨c₁, hc₁, c₂, hc₂, fun n hn ↦ ?_⟩
  rw [← hsum_const]; exact hbd n hn

/-- **Section 2, Remark 2 (prefix-active specialization)** (`arXiv:2106.07188v1`, p. 15, line 1295):
for `α = β = 0` and `1 ≤ ν ≤ m + 1`, when `γ'_j = γ_j = 1` for `j < ν` and `1 ≤ γ'_j < γ_j` for
`j ≥ ν`, the active coordinate set is `{j | j < ν}` with minimum `0` and the polynomial exponent is
`∑_{1 ≤ j < ν} (1 / τ_{2,j} - 1 / θ_j)_+`. -/
theorem remark_two_prefix_active {m ν : ℕ} (hν1 : 1 ≤ ν) (hνm : ν ≤ m + 1)
    {p q : Fin (m + 1) → ℝ} (hp : ∀ j, 1 < p j) (hpq : ∀ j, p j < q j)
    {τ₁ τ₂ : Fin (m + 1) → ℝ} (hτ₁ : ∀ j, 1 < τ₁ j) (hτ₂ : ∀ j, 1 < τ₂ j)
    {θ : Fin (m + 1) → ℝ≥0∞} (hθ : ∀ j, 0 < θ j)
    {r : Fin (m + 1) → ℝ} (hr : ∀ j, 1 / p j - 1 / q j < r j)
    {j₀ : Fin (m + 1)} (hj₀ : ∀ j, r j₀ + 1 / q j₀ - 1 / p j₀ ≤ r j + 1 / q j - 1 / p j)
    {γ' : Fin (m + 1) → ℝ}
    (hpref : ∀ j : Fin (m + 1), (j : ℕ) < ν →
      γ' j = 1 ∧ (r j + 1 / q j - 1 / p j) / (r j₀ + 1 / q j₀ - 1 / p j₀) = 1)
    (htail : ∀ j : Fin (m + 1), ν ≤ (j : ℕ) →
      1 ≤ γ' j ∧ γ' j < (r j + 1 / q j - 1 / p j) / (r j₀ + 1 / q j₀ - 1 / p j₀)) :
    let ρ := r j₀ + 1 / q j₀ - 1 / p j₀
    let γ := fun j ↦ (r j + 1 / q j - 1 / p j) / ρ
    let E := ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) ↦ 1 ≤ (j : ℕ) ∧ (j : ℕ) < ν),
      max (1 / τ₂ j - (θ j)⁻¹.toReal) 0
    (activeCoords γ' γ).card = ν ∧
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ n : ℕ, 1 ≤ n →
      c₁ * ((2 : ℝ) ^ (-(n : ℝ) * ρ) * (n : ℝ) ^ E) ≤
        classBestTrigApprox γ' n p 0 τ₁ θ r q 0 τ₂ ∧
      classBestTrigApprox γ' n p 0 τ₁ θ r q 0 τ₂ ≤
        c₂ * ((2 : ℝ) ^ (-(n : ℝ) * ρ) * (n : ℝ) ^ E) := by
  intro ρ γ E
  have hγ'_ge : ∀ j : Fin (m + 1), 1 ≤ γ' j := fun j ↦
    if hj : (j : ℕ) < ν then (hpref j hj).1.ge else (htail j (not_lt.1 hj)).1
  have hγ'_le : ∀ j : Fin (m + 1), γ' j ≤ γ j := fun j ↦ by
    by_cases hj : (j : ℕ) < ν
    · dsimp [γ, ρ]; rw [(hpref j hj).1, (hpref j hj).2]
    · exact (htail j (not_lt.1 hj)).2.le
  have h0_lt : ((0 : Fin (m + 1)) : ℕ) < ν := by rw [Fin.val_zero]; omega
  have hmin : minRatio γ' γ = 1 := minRatio_eq_one_of_coord 0 (hpref 0 h0_lt).2 hγ'_ge hγ'_le
  have hA : activeCoords γ' γ = Finset.univ.filter (fun j : Fin (m + 1) ↦ (j : ℕ) < ν) := by
    ext j; simp only [mem_activeCoords, hmin, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun hj ↦ ?_, fun hj ↦ by dsimp [γ, ρ]; rw [(hpref j hj).1, (hpref j hj).2, div_one]⟩
    by_contra hge
    linarith [(one_lt_div (zero_lt_one.trans_le (hγ'_ge j))).2 (htail j (not_lt.1 hge)).2]
  have hcard : (activeCoords γ' γ).card = ν := by
    rw [hA, Finset.card_bij (s := Finset.univ.filter (fun j : Fin (m + 1) ↦ (j : ℕ) < ν))
      (t := Finset.range ν) (fun j _ ↦ (j : ℕ))
      (fun j hj ↦ Finset.mem_range.2 (Finset.mem_filter.1 hj).2) (fun _ _ _ _ h ↦ Fin.ext h)
      (fun k hk ↦ ⟨⟨k, lt_of_lt_of_le (Finset.mem_range.1 hk) hνm⟩,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.mem_range.1 hk⟩, rfl⟩), Finset.card_range]
  have hminA : (activeCoords γ' γ).min' (activeCoords_nonempty γ' γ) = 0 := by
    rw [Finset.min'_eq_iff]
    exact ⟨by rw [hA, Finset.mem_filter]; exact ⟨Finset.mem_univ 0, h0_lt⟩,
      fun y _ ↦ Fin.zero_le y⟩
  have hE_eq : ∑ j ∈ (activeCoords γ' γ).erase
        ((activeCoords γ' γ).min' (activeCoords_nonempty γ' γ)),
        max (1 / τ₂ j - (θ j)⁻¹.toReal) 0 = E := by
    dsimp [E]; congr 1; rw [hminA, hA]; ext j
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨hne, hlt⟩ ↦ ⟨Nat.pos_of_ne_zero fun h0 ↦ hne (Fin.ext h0), hlt⟩,
      fun ⟨hge, hlt⟩ ↦ ⟨fun h0 ↦ by rw [h0] at hge; simp at hge, hlt⟩⟩
  obtain ⟨c₁, hc₁, c₂, hc₂, hbd⟩ :=
    remark_two_anisotropic_lorentz hp hpq hτ₁ hτ₂ hθ hr hj₀ hγ'_ge hγ'_le
  refine ⟨hcard, c₁, hc₁, c₂, hc₂, fun n hn ↦ ?_⟩
  rw [← hE_eq]; exact hbd n hn

/-! ### Part 6: Non-Degenerate Intended-Domain Witness in Dimension `m = 3` -/

/-- **Non-degenerate anisotropic `m = 3` intended-domain witness for Theorem 1**: for
`p = (2, 3, 4)`, `q = (4, 6, 8)`, `α = (1, -1/2, 0)`, `β = (2, 0, 1)`, `τ₁ = (2, 5/2, 3)`,
`τ₂ = (3, 4, 2)`, `θ = (6, 2, ∞)`, `r = (5/4, 13/6, 9/8)`, and `γ' = (1, 3/2, 1)` (`ρ = 1`,
`γ = (1, 2, 1)`, `A = {0, 2}`), `S^{r̄}_{p̄, ᾱ, τ̄₁, θ̄} B` contains a nonzero function and its
best step hyperbolic-cross approximation has exact order `2^{-n} n^{5/2}`. -/
theorem theorem_one_nontrivial_witness_m_three :
    let p : Fin 3 → ℝ := ![2, 3, 4]; let q : Fin 3 → ℝ := ![4, 6, 8]
    let α : Fin 3 → ℝ := ![1, -1 / 2, 0]; let β : Fin 3 → ℝ := ![2, 0, 1]
    let τ₁ : Fin 3 → ℝ := ![2, 5 / 2, 3]; let τ₂ : Fin 3 → ℝ := ![3, 4, 2]
    let θ : Fin 3 → ℝ≥0∞ := ![6, 2, ∞]; let r : Fin 3 → ℝ := ![5 / 4, 13 / 6, 9 / 8]
    let γ' : Fin 3 → ℝ := ![1, 3 / 2, 1]; let ρ := r 0 + 1 / q 0 - 1 / p 0
    let γ := fun j ↦ (r j + 1 / q j - 1 / p j) / ρ
    activeCoords γ' γ = {0, 2} ∧ (∃ f ∈ nikolskiiBesovClass p α τ₁ θ r, f ≠ 0) ∧
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ n : ℕ, 1 ≤ n →
      c₁ * ((2 : ℝ) ^ (-(n : ℝ)) * (n : ℝ) ^ (5 / 2 : ℝ)) ≤
        classBestTrigApprox γ' n p α τ₁ θ r q β τ₂ ∧
      classBestTrigApprox γ' n p α τ₁ θ r q β τ₂ ≤
        c₂ * ((2 : ℝ) ^ (-(n : ℝ)) * (n : ℝ) ^ (5 / 2 : ℝ)) := by
  intro p q α β τ₁ τ₂ θ r γ' ρ γ
  have hp : ∀ j : Fin 3, 1 < p j := fun j ↦ by fin_cases j <;> (dsimp [p]; norm_num)
  have hpq : ∀ j : Fin 3, p j < q j := fun j ↦ by fin_cases j <;> (dsimp [p, q]; norm_num)
  have hτ₁ : ∀ j : Fin 3, 1 < τ₁ j := fun j ↦ by fin_cases j <;> (dsimp [τ₁]; norm_num)
  have hτ₂ : ∀ j : Fin 3, 1 < τ₂ j := fun j ↦ by fin_cases j <;> (dsimp [τ₂]; norm_num)
  have hθ : ∀ j : Fin 3, 0 < θ j := fun j ↦ by fin_cases j <;> (dsimp [θ]; norm_num)
  have hr : ∀ j : Fin 3, 1 / p j - 1 / q j < r j := fun j ↦ by
    fin_cases j <;> (dsimp [p, q, r]; norm_num)
  have hr_nn : ∀ j : Fin 3, 0 ≤ r j := fun j ↦ by fin_cases j <;> (dsimp [r]; norm_num)
  have hρ : ρ = 1 := by dsimp [ρ, r, q, p]; norm_num
  have hj₀ : ∀ j : Fin 3, ρ ≤ r j + 1 / q j - 1 / p j := fun j ↦ by
    fin_cases j <;> (rw [hρ]; dsimp [r, q, p]; norm_num)
  have hγ0 : γ 0 = 1 := by dsimp [γ]; rw [hρ]; dsimp [r, q, p]; norm_num
  have hγ'_ge : ∀ j : Fin 3, 1 ≤ γ' j := fun j ↦ by fin_cases j <;> (dsimp [γ']; norm_num)
  have hγ'_le : ∀ j : Fin 3, γ' j ≤ γ j := fun j ↦ by
    fin_cases j <;> (dsimp [γ, γ']; rw [hρ]; dsimp [r, q, p]; norm_num)
  have hmin : minRatio γ' γ = 1 := minRatio_eq_one_of_coord 0 hγ0 hγ'_ge hγ'_le
  have hA : activeCoords γ' γ = {0, 2} := by
    ext j; fin_cases j <;>
      (simp only [mem_activeCoords, hmin]; dsimp [γ, γ']; rw [hρ]; dsimp [r, q, p]; norm_num)
  refine ⟨hA, ?_, ?_⟩
  · obtain ⟨c, hc, hmem⟩ := exists_pos_smul_shellPacket_mem_nikolskiiBesovClass hp hτ₁ hθ hr_nn α
    let s₁ : Fin 3 → ℕ := ![1, 1, 1]
    have hs₁ : ∀ j : Fin 3, 1 ≤ s₁ j := fun j ↦ by fin_cases j <;> simp [s₁]
    let coef : ℝ := c * ∏ j : Fin 3,
      (2 : ℝ) ^ (-(s₁ j : ℝ) * (r j + 1 - 1 / p j)) * ((s₁ j : ℝ) + 1) ^ (-α j)
    have hcoef_pos : 0 < coef := mul_pos hc (Finset.prod_pos fun _ _ ↦ by positivity)
    refine ⟨((coef : ℝ) : ℂ) • shellPacket s₁, hmem s₁ hs₁, fun hf0 ↦ ?_⟩
    have hfc := congrArg (fun g ↦ UnitAddTorus.mFourierCoeff g (![1, 1, 1] : Fin 3 → ℤ)) hf0
    have hmem_shell : (![1, 1, 1] : Fin 3 → ℤ) ∈ dyadicShell s₁ := by
      rw [mem_dyadicShell]; intro j
      fin_cases j <;> (dsimp [s₁]; rw [mem_dyadicShell1D_of_pos le_rfl]; decide)
    rw [UnitAddTorus.mFourierCoeff_smul, mFourierCoeff_shellPacket,
      ite_eq_left_iff.2 (fun h ↦ absurd hmem_shell h), smul_eq_mul, mul_one,
      show UnitAddTorus.mFourierCoeff (0 : UnitAddTorus (Fin 3) → ℂ) ![1, 1, 1] = 0 by
        simp [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]] at hfc
    exact hcoef_pos.ne' (Complex.ofReal_eq_zero.1 hfc)
  · have hτθ : ENNReal.ofReal (τ₂ 2) < θ 2 := by dsimp [τ₂, θ]; exact ENNReal.ofReal_lt_top
    have hlit : 0 < min ((β 0 - α 0) + (1 / τ₂ 2 - (θ 2)⁻¹.toReal))
        ((β 2 - α 2) + (1 / τ₂ 2 - (θ 2)⁻¹.toReal)) := by
      dsimp [α, β, τ₂, θ]; rw [ENNReal.inv_top, ENNReal.toReal_zero]; norm_num
    obtain ⟨_, c₁, hc₁, c₂, hc₂, hbd⟩ := theorem_one_card_two hp hpq α β hτ₁ hτ₂ hθ hr hj₀
      hγ'_ge hγ'_le (j₁ := 0) (j' := 2) (by decide) hA hτθ hlit
    have hj₁ : (activeCoords γ' γ).min' (activeCoords_nonempty γ' γ) = 0 := by
      rw [Finset.min'_eq_iff]; exact ⟨by rw [hA]; simp, fun y _ ↦ Fin.zero_le y⟩
    have her : (activeCoords γ' γ).erase
        ((activeCoords γ' γ).min' (activeCoords_nonempty γ' γ)) = {2} := by rw [hj₁, hA]; decide
    have hE : ∑ j ∈ activeCoords γ' γ, (β j - α j) +
        ∑ j ∈ (activeCoords γ' γ).erase ((activeCoords γ' γ).min' (activeCoords_nonempty γ' γ)),
          max (1 / τ₂ j - (θ j)⁻¹.toReal) 0 = 5 / 2 := by
      rw [her, hA, Finset.sum_pair (by decide), Finset.sum_singleton]
      dsimp [α, β, τ₂, θ]; rw [ENNReal.inv_top, ENNReal.toReal_zero]; norm_num
    refine ⟨c₁, hc₁, c₂, hc₂, fun n hn ↦ ?_⟩
    rw [show -(n : ℝ) = -(n : ℝ) * ρ by rw [hρ, mul_one], ← hE]; exact hbd n hn

end Papers.arxiv_2106_07188
