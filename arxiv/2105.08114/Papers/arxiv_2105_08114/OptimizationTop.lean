module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun-Woo Tak, Sang-Hyo Kim, Yongjune Kim,
   Jong-Seon No, "Weakly Private Information Retrieval Under R\'enyi Divergence",
   arXiv:2105.08114 (v1), https://arxiv.org/abs/2105.08114. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_08114.Optimization

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Infinite-Order Rényi Leakage Optimization and Epigraph KKT Theory

Epigraph KKT theory, high-cost active-set exclusion, complete global minimizer characterization for
max-divergence information leakage $\rho_\infty = D_\infty(P \Vert U)$ (equivalently min-entropy
$H_\infty(P)$ maximization), and explicit non-uniqueness / converse failure relative to finite
orders $0 < \alpha < \infty$ when $M \ge N + 2$ (`arXiv:2105.08114v1`, Section III.B, Section IV.B,
Remark 1, and Appendix B), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2105_08114.lagrangianTop`, `Papers.arxiv_2105_08114.hasDerivAt_lagrangianTop_p`,
  `Papers.arxiv_2105_08114.hasDerivAt_lagrangianTop_t`,
  `Papers.arxiv_2105_08114.eta_eq_two_values_of_stationary`: epigraph Lagrangian, coordinate and
  epigraph partial derivatives, and two-block multiplier formula.
- `Papers.arxiv_2105_08114.kkt_certificate_lagrangianTop`: explicit primal-dual KKT certificate
  on the low-cost active set $\Omega = \{m \mid m.1 < N\}$.
- `Papers.arxiv_2105_08114.not_exists_highBlock_active_pmf`: exclusion of the high-cost active
  set $\Omega = \{m \mid N \le m.1\}$ across $D < D_{\mathrm{unif}}$.
- `Papers.arxiv_2105_08114.twoLevelOptimalLeakage_top`,
  `Papers.arxiv_2105_08114.renyiLeakage_twoLevelPMF_le_top`,
  `Papers.arxiv_2105_08114.renyiLeakage_eq_twoLevelPMF_top_iff`,
  `Papers.arxiv_2105_08114.pmfRenyiEntropy_le_twoLevelPMF_top`,
  `Papers.arxiv_2105_08114.pmfRenyiEntropy_eq_twoLevelPMF_top_iff`: closed-form optimal value and
  complete iff characterization of all $\alpha = \infty$ global minimizers across
  $1 \le D \le D_{\mathrm{unif}}$.
- `Papers.arxiv_2105_08114.exists_maxDiv_minimizer_ne_twoLevelPMF`: explicit converse-failure
  distribution minimizing $\rho_\infty$ while strictly suboptimal for every $0 < \alpha < \infty$
  when $M \ge N + 2$ and $1 < D < D_{\mathrm{unif}}$.

## Source correspondence

In `PIR.tex` (`arXiv:2105.08114v1`):
- Section III.B and Section IV.B: `twoLevelOptimalLeakage_top`, `renyiLeakage_twoLevelPMF_le_top`,
  `renyiLeakage_eq_twoLevelPMF_top_iff`.
- Section III.B, Remark 1 (`PIR.tex:819–823`): `pmfRenyiEntropy_le_twoLevelPMF_top`,
  `pmfRenyiEntropy_eq_twoLevelPMF_top_iff`, `exists_maxDiv_minimizer_ne_twoLevelPMF`.
- Appendix B (`\label{app.B}`, `PIR.tex:1750–1771`): `lagrangianTop`,
  `hasDerivAt_lagrangianTop_p`, `hasDerivAt_lagrangianTop_t`, `eta_eq_two_values_of_stationary`,
  `kkt_certificate_lagrangianTop`, `not_exists_highBlock_active_pmf`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2105_08114

/-! ### Epigraph KKT theory and active-set exclusion -/

/-- Epigraph Lagrangian $t + \sum_m \eta_m (p_m - t) + \lambda (\frac{1}{L} \sum_m p_m d_m - D) +
\nu (\sum_m p_m - 1)$ for minimizing $\max_m p_m$ at Rényi order $\alpha = \infty$. -/
def lagrangianTop (L : ℕ) {M : ℕ} (D : ℝ) (d p : Fin M → ℝ) (t : ℝ) (η : Fin M → ℝ)
    (lam ν : ℝ) : ℝ :=
  t + (∑ m : Fin M, η m * (p m - t)) + lam * ((L : ℝ)⁻¹ * (∑ m : Fin M, p m * d m) - D) +
    ν * ((∑ m : Fin M, p m) - 1)

/-- Definitional unfolding of `lagrangianTop`. -/
lemma lagrangianTop_def (L : ℕ) {M : ℕ} (D : ℝ) (d p : Fin M → ℝ) (t : ℝ) (η : Fin M → ℝ)
    (lam ν : ℝ) :
    lagrangianTop L D d p t η lam ν =
      t + (∑ m : Fin M, η m * (p m - t)) + lam * ((L : ℝ)⁻¹ * (∑ m : Fin M, p m * d m) - D) +
        ν * ((∑ m : Fin M, p m) - 1) := by rfl

/-- Partial derivative $\frac{\partial \mathfrak{L}}{\partial p_m} = \eta_m + \frac{1}{L} \lambda
d_m + \nu$ of `lagrangianTop` with respect to coordinate $p_m$. -/
theorem hasDerivAt_lagrangianTop_p (L : ℕ) {M : ℕ} (D : ℝ) (d p : Fin M → ℝ) (t : ℝ)
    (η : Fin M → ℝ) (lam ν : ℝ) (m : Fin M) :
    HasDerivAt (fun x ↦ lagrangianTop L D d (Function.update p m x) t η lam ν)
      (η m + (L : ℝ)⁻¹ * lam * d m + ν) (p m) := by
  let S : Finset (Fin M) := Finset.univ.erase m
  let C : ℝ := t - η m * t + (∑ i ∈ S, η i * (p i - t)) +
    lam * ((L : ℝ)⁻¹ * (∑ i ∈ S, p i * d i) - D) + ν * ((∑ i ∈ S, p i) - 1)
  have hlin : (fun x : ℝ ↦ lagrangianTop L D d (Function.update p m x) t η lam ν) =
      fun x : ℝ ↦ (η m + (L : ℝ)⁻¹ * lam * d m + ν) * x + C := by
    funext x
    rw [lagrangianTop_def]
    have h₁ : ∑ i : Fin M, η i * (Function.update p m x i - t) =
        η m * (x - t) + ∑ i ∈ S, η i * (p i - t) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ m), Function.update_self]
      congr 1
      exact Finset.sum_congr rfl fun i hi ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    have h₂ : ∑ i : Fin M, Function.update p m x i * d i =
        x * d m + ∑ i ∈ S, p i * d i := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ m), Function.update_self]
      congr 1
      exact Finset.sum_congr rfl fun i hi ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    have h₃ : ∑ i : Fin M, Function.update p m x i = x + ∑ i ∈ S, p i := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ m), Function.update_self]
      congr 1
      exact Finset.sum_congr rfl fun i hi ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    rw [h₁, h₂, h₃]
    dsimp [C]
    ring
  have hd : HasDerivAt (fun x : ℝ ↦ (η m + (L : ℝ)⁻¹ * lam * d m + ν) * x + C)
      ((η m + (L : ℝ)⁻¹ * lam * d m + ν) * 1) (p m) :=
    ((hasDerivAt_id' (p m)).const_mul (η m + (L : ℝ)⁻¹ * lam * d m + ν)).add_const C
  rw [mul_one, ← hlin] at hd
  exact hd

/-- Partial derivative $\frac{\partial \mathfrak{L}}{\partial t} = 1 - \sum_m \eta_m$ of
`lagrangianTop` with respect to the epigraph variable $t$. -/
theorem hasDerivAt_lagrangianTop_t (L : ℕ) {M : ℕ} (D : ℝ) (d p : Fin M → ℝ) (t : ℝ)
    (η : Fin M → ℝ) (lam ν : ℝ) :
    HasDerivAt (fun x ↦ lagrangianTop L D d p x η lam ν) (1 - ∑ m : Fin M, η m) t := by
  let C : ℝ := (∑ m : Fin M, η m * p m) + lam * ((L : ℝ)⁻¹ * (∑ m : Fin M, p m * d m) - D) +
    ν * ((∑ m : Fin M, p m) - 1)
  have hlin : (fun x : ℝ ↦ lagrangianTop L D d p x η lam ν) =
      fun x : ℝ ↦ (1 - ∑ m : Fin M, η m) * x + C := by
    funext x
    rw [lagrangianTop_def]
    have hsum : ∑ m : Fin M, η m * (p m - x) =
        (∑ m : Fin M, η m * p m) - (∑ m : Fin M, η m) * x := by
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
    rw [hsum]
    dsimp [C]
    ring
  have hd : HasDerivAt (fun x : ℝ ↦ (1 - ∑ m : Fin M, η m) * x + C)
      ((1 - ∑ m : Fin M, η m) * 1) t :=
    ((hasDerivAt_id' t).const_mul (1 - ∑ m : Fin M, η m)).add_const C
  rw [mul_one, ← hlin] at hd
  exact hd

/-- Under coordinate stationarity $\eta_m + \frac{1}{L} \lambda d_m + \nu = 0$ on
`twoLevelCost N L` ($L \ge 1$), the dual multipliers $\eta_m$ take the two block values
$-\lambda - \nu$ (`m.1 < N`) and $-\frac{L + 1}{L} \lambda - \nu$ (`N ≤ m.1`). -/
theorem eta_eq_two_values_of_stationary {N L M : ℕ} (hL : 1 ≤ L) {η : Fin M → ℝ} {lam ν : ℝ}
    (hstat : ∀ m : Fin M, η m + (L : ℝ)⁻¹ * lam * twoLevelCost N L m + ν = 0) (m : Fin M) :
    η m = if m.1 < N then -lam - ν else -((L + 1 : ℝ) / (L : ℝ) * lam) - ν := by
  have hLne : (L : ℝ) ≠ 0 := by positivity
  have hm := hstat m
  rw [twoLevelCost_apply] at hm
  split_ifs with hlt <;> · simp only [hlt, ↓reduceIte] at hm; field_simp [hLne] at hm ⊢; linarith

/-- Explicit KKT optimality certificate on the low-cost active set $\Omega = \{m \mid m.1 < N\}$
for any feasible distribution `p` with normalized cost $D$ satisfying $p_m = \tau_1$ for $m.1 < N$
and $p_m \le \tau_1$ for $N \le m.1$. -/
theorem kkt_certificate_lagrangianTop {N M L : ℕ} (hN : 0 < N) (hNM : N ≤ M) (hL : 1 ≤ L)
    {D : ℝ} {p : PMF (Fin M)} (hpD : twoLevelNormalizedCost N L p = D)
    (hlow : ∀ m : Fin M, m.1 < N → (p m).toReal = twoLevelLowProb N L D)
    (hhigh : ∀ m : Fin M, N ≤ m.1 → (p m).toReal ≤ twoLevelLowProb N L D) :
    let pReal : Fin M → ℝ := fun m ↦ (p m).toReal
    let t : ℝ := twoLevelLowProb N L D
    let η : Fin M → ℝ := fun m ↦ if m.1 < N then (N : ℝ)⁻¹ else 0
    let lam : ℝ := (L : ℝ) / (N : ℝ)
    let ν : ℝ := -((L + 1 : ℝ) / (N : ℝ))
    ((L : ℝ)⁻¹ * (∑ m : Fin M, pReal m * twoLevelCost N L m) - D = 0 ∧
        (∑ m : Fin M, pReal m) - 1 = 0 ∧ ∀ m : Fin M, pReal m ≤ t) ∧
      (∀ m : Fin M, 0 ≤ η m) ∧
      (∀ m : Fin M, HasDerivAt
        (fun x ↦ lagrangianTop L D (twoLevelCost N L) (Function.update pReal m x) t η lam ν)
        0 (pReal m)) ∧
      HasDerivAt (fun x ↦ lagrangianTop L D (twoLevelCost N L) pReal x η lam ν) 0 t ∧
      (∀ m : Fin M, η m * (pReal m - t) = 0) := by
  intro pReal t η lam ν
  have hNne : (N : ℝ) ≠ 0 := by positivity
  have hLne : (L : ℝ) ≠ 0 := by positivity
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · rw [← twoLevelNormalizedCost_def, hpD, sub_self]
  · rw [p.sum_toReal_eq_one, sub_self]
  · intro m
    by_cases hm : m.1 < N
    · exact (hlow m hm).le
    · exact hhigh m (not_lt.1 hm)
  · intro m
    dsimp [η]
    split_ifs
    · positivity
    · exact le_rfl
  · intro m
    convert hasDerivAt_lagrangianTop_p L D (twoLevelCost N L) pReal t η lam ν m using 1
    dsimp [η, lam, ν]
    rw [twoLevelCost_apply]
    split_ifs <;> · field_simp [hNne, hLne]; ring
  · convert hasDerivAt_lagrangianTop_t L D (twoLevelCost N L) pReal t η lam ν using 1
    have hsum : ∑ m : Fin M, η m = 1 := by
      dsimp [η]
      rw [← Finset.sum_filter, Finset.sum_const, card_filter_lt_eq hNM, nsmul_eq_mul,
        mul_inv_cancel₀ hNne]
    linarith
  · intro m
    dsimp [η, pReal, t]
    split_ifs with hm
    · rw [hlow m hm, sub_self, mul_zero]
    · exact zero_mul _

/-- Exclusion of the high-cost active set $\Omega = \{m \mid N \le m.1\}$ in the strict operational
regime $D < D_{\mathrm{unif}}$: no distribution `p` with normalized cost $D$ can satisfy
$p_m \le \tau_2$ on the low-cost block `m.1 < N`. -/
theorem not_exists_highBlock_active_pmf {N M L : ℕ} (hN : 0 < N) (hNM : N < M) (hL : 1 ≤ L)
    {D : ℝ} (hDu : D < twoLevelUnifCost N M L) :
    ¬ ∃ p : PMF (Fin M), twoLevelNormalizedCost N L p = D ∧
      (∀ m : Fin M, N ≤ m.1 → (p m).toReal = twoLevelHighProb N M L D) ∧
      (∀ m : Fin M, m.1 < N → (p m).toReal ≤ twoLevelHighProb N M L D) := by
  rintro ⟨p, hpD, _, hlow⟩
  have hNpos : (0 : ℝ) < N := by positivity
  let B₁ : Finset (Fin M) := Finset.univ.filter (fun m : Fin M ↦ m.1 < N)
  have hsum_le : ∑ m ∈ B₁, (p m).toReal ≤ (N : ℝ) * twoLevelHighProb N M L D := by
    calc ∑ m ∈ B₁, (p m).toReal
        ≤ ∑ _m ∈ B₁, twoLevelHighProb N M L D :=
          Finset.sum_le_sum fun m hm ↦ hlow m (Finset.mem_filter.1 hm).2
      _ = (N : ℝ) * twoLevelHighProb N M L D := by
          rw [Finset.sum_const, card_filter_lt_eq hNM.le, nsmul_eq_mul]
  have hsum_eq : ∑ m ∈ B₁, (p m).toReal = (N : ℝ) * twoLevelLowProb N L D := by
    rw [sum_low_eq_of_twoLevelNormalizedCost_eq hL hpD, twoLevelLowProb_def,
      mul_div_cancel₀ _ hNpos.ne']
  rw [hsum_eq] at hsum_le
  have hle : twoLevelLowProb N L D ≤ twoLevelHighProb N M L D :=
    le_of_mul_le_mul_left hsum_le hNpos
  exact not_lt_of_ge hle ((twoLevelHighProb_lt_twoLevelLowProb_iff hN hNM hL D).2 hDu)

/-! ### Global max-divergence optimality, minimizer characterization, and converse failure -/

private lemma iSup_twoLevelPMF_eq {N M L : ℕ} (hN : 0 < N) (hNM : N < M) (hL : 1 ≤ L)
    {D : ℝ} (hD₁ : 1 ≤ D) (hDu : D ≤ twoLevelUnifCost N M L)
    (hD₂ : D ≤ 1 + (L : ℝ)⁻¹ := hDu.trans (one_lt_twoLevelUnifCost_and_lt hN hNM hL).2.le) :
    (⨆ m : Fin M, (twoLevelPMF N M L hN hNM hL D hD₁ hD₂ m).toReal) = twoLevelLowProb N L D := by
  have : Nonempty (Fin M) := ⟨⟨0, hN.trans hNM⟩⟩
  have hτ : twoLevelHighProb N M L D ≤ twoLevelLowProb N L D :=
    (twoLevelHighProb_le_twoLevelLowProb_iff hN hNM hL D).2 hDu
  refine le_antisymm (ciSup_le fun m ↦ ?_) ?_
  · rw [toReal_twoLevelPMF_apply]
    split_ifs
    · exact le_rfl
    · exact hτ
  · let m₀ : Fin M := ⟨0, hN.trans hNM⟩
    have hm₀ : (twoLevelPMF N M L hN hNM hL D hD₁ hD₂ m₀).toReal = twoLevelLowProb N L D :=
      toReal_twoLevelPMF_of_lt hN hNM hL hD₁ hD₂ hN
    rw [← hm₀]
    exact le_ciSup (f := fun m : Fin M ↦ (twoLevelPMF N M L hN hNM hL D hD₁ hD₂ m).toReal)
      (Finite.bddAbove_range _) m₀

/-- Closed-form optimal max-divergence leakage $\rho_\infty = \log \tau_1 + \log M$ of
`twoLevelPMF` across the operational interval $1 \le D \le D_{\mathrm{unif}}$. -/
theorem twoLevelOptimalLeakage_top {N M L : ℕ} (hN : 0 < N) (hNM : N < M) (hL : 1 ≤ L)
    {D : ℝ} (hD₁ : 1 ≤ D) (hDu : D ≤ twoLevelUnifCost N M L) :
    renyiLeakage ∞
      (twoLevelPMF N M L hN hNM hL D hD₁
        (hDu.trans (one_lt_twoLevelUnifCost_and_lt hN hNM hL).2.le))
      (uniformFinPMF M (hN.trans hNM)) =
      Real.log (twoLevelLowProb N L D) + Real.log M := by
  rw [renyiLeakage_uniform_top_eq (hN.trans hNM), iSup_twoLevelPMF_eq hN hNM hL hD₁ hDu]

/-- Global optimality of `twoLevelPMF` for minimizing max-divergence leakage `renyiLeakage ∞`
across the operational interval $1 \le D \le D_{\mathrm{unif}}$. -/
theorem renyiLeakage_twoLevelPMF_le_top {N M L : ℕ} (hN : 0 < N) (hNM : N < M) (hL : 1 ≤ L)
    {D : ℝ} (hD₁ : 1 ≤ D) (hDu : D ≤ twoLevelUnifCost N M L) {p : PMF (Fin M)}
    (hpD : twoLevelNormalizedCost N L p = D) :
    renyiLeakage ∞
      (twoLevelPMF N M L hN hNM hL D hD₁
        (hDu.trans (one_lt_twoLevelUnifCost_and_lt hN hNM hL).2.le))
      (uniformFinPMF M (hN.trans hNM)) ≤
      renyiLeakage ∞ p (uniformFinPMF M (hN.trans hNM)) := by
  have hNpos : (0 : ℝ) < N := by positivity
  have hDlt : D < 1 + (L : ℝ)⁻¹ :=
    lt_of_le_of_lt hDu (one_lt_twoLevelUnifCost_and_lt hN hNM hL).2
  have hτ₁_pos : 0 < twoLevelLowProb N L D := twoLevelLowProb_pos hN hL hDlt
  rw [twoLevelOptimalLeakage_top hN hNM hL hD₁ hDu, renyiLeakage_uniform_top_eq (hN.trans hNM)]
  let B₁ : Finset (Fin M) := Finset.univ.filter (fun m : Fin M ↦ m.1 < N)
  have hsum_le : (N : ℝ) * twoLevelLowProb N L D ≤ (N : ℝ) * ⨆ m : Fin M, (p m).toReal := by
    calc (N : ℝ) * twoLevelLowProb N L D
        = ∑ m ∈ B₁, (p m).toReal := by
          rw [sum_low_eq_of_twoLevelNormalizedCost_eq hL hpD, twoLevelLowProb_def,
            mul_div_cancel₀ _ hNpos.ne']
      _ ≤ ∑ _m ∈ B₁, (⨆ i : Fin M, (p i).toReal) :=
          Finset.sum_le_sum fun m _ ↦
            le_ciSup (f := fun i : Fin M ↦ (p i).toReal) (Finite.bddAbove_range _) m
      _ = (N : ℝ) * ⨆ m : Fin M, (p m).toReal := by
          rw [Finset.sum_const, card_filter_lt_eq hNM.le, nsmul_eq_mul]
  have hτ_le : twoLevelLowProb N L D ≤ ⨆ m : Fin M, (p m).toReal :=
    le_of_mul_le_mul_left hsum_le hNpos
  have hlog_le := Real.log_le_log hτ₁_pos hτ_le
  linarith

/-- Global maximization of min-entropy `(pmfRenyiEntropy ∞ ·).toReal` by `twoLevelPMF` across
$1 \le D \le D_{\mathrm{unif}}$. -/
theorem pmfRenyiEntropy_le_twoLevelPMF_top {N M L : ℕ} (hN : 0 < N) (hNM : N < M) (hL : 1 ≤ L)
    {D : ℝ} (hD₁ : 1 ≤ D) (hDu : D ≤ twoLevelUnifCost N M L) {p : PMF (Fin M)}
    (hpD : twoLevelNormalizedCost N L p = D) :
    (pmfRenyiEntropy ∞ p).toReal ≤
      (pmfRenyiEntropy ∞
        (twoLevelPMF N M L hN hNM hL D hD₁
          (hDu.trans (one_lt_twoLevelUnifCost_and_lt hN hNM hL).2.le))).toReal := by
  have hM : 0 < M := hN.trans hNM
  have h1 := renyiLeakage_uniform_add_entropy hM ∞ p
  have h2 := renyiLeakage_uniform_add_entropy hM ∞
    (twoLevelPMF N M L hN hNM hL D hD₁
      (hDu.trans (one_lt_twoLevelUnifCost_and_lt hN hNM hL).2.le))
  have hle := renyiLeakage_twoLevelPMF_le_top hN hNM hL hD₁ hDu hpD
  linarith

/-- Complete characterization of all max-divergence (`α = ∞`) global minimizers across
$1 \le D \le D_{\mathrm{unif}}$: a distribution `p` with normalized cost $D$ achieves optimal
leakage $\rho_\infty$ if and only if $p_m = \tau_1$ for all $m < N$ and $p_m \le \tau_1$ for all
$m \ge N$. -/
theorem renyiLeakage_eq_twoLevelPMF_top_iff {N M L : ℕ} (hN : 0 < N) (hNM : N < M) (hL : 1 ≤ L)
    {D : ℝ} (hD₁ : 1 ≤ D) (hDu : D ≤ twoLevelUnifCost N M L) {p : PMF (Fin M)}
    (hpD : twoLevelNormalizedCost N L p = D) :
    renyiLeakage ∞ p (uniformFinPMF M (hN.trans hNM)) =
      renyiLeakage ∞
        (twoLevelPMF N M L hN hNM hL D hD₁
          (hDu.trans (one_lt_twoLevelUnifCost_and_lt hN hNM hL).2.le))
        (uniformFinPMF M (hN.trans hNM)) ↔
      (∀ m : Fin M, m.1 < N → (p m).toReal = twoLevelLowProb N L D) ∧
        (∀ m : Fin M, N ≤ m.1 → (p m).toReal ≤ twoLevelLowProb N L D) := by
  have hNpos : (0 : ℝ) < N := by positivity
  have hDlt : D < 1 + (L : ℝ)⁻¹ :=
    lt_of_le_of_lt hDu (one_lt_twoLevelUnifCost_and_lt hN hNM hL).2
  have hτ₁_pos : 0 < twoLevelLowProb N L D := twoLevelLowProb_pos hN hL hDlt
  rw [twoLevelOptimalLeakage_top hN hNM hL hD₁ hDu, renyiLeakage_uniform_top_eq (hN.trans hNM)]
  constructor
  · intro hEq
    have hlog_eq : Real.log (⨆ m : Fin M, (p m).toReal) = Real.log (twoLevelLowProb N L D) := by
      linarith
    obtain ⟨a, ha⟩ := p.support_nonempty
    have hSup_pos : 0 < ⨆ m : Fin M, (p m).toReal :=
      (ENNReal.toReal_pos ((p.mem_support_iff a).1 ha) (p.apply_ne_top a)).trans_le
        (le_ciSup (f := fun m : Fin M ↦ (p m).toReal) (Finite.bddAbove_range _) a)
    have hSup_eq : (⨆ m : Fin M, (p m).toReal) = twoLevelLowProb N L D :=
      Real.log_injOn_pos hSup_pos hτ₁_pos hlog_eq
    have hall_le : ∀ m : Fin M, (p m).toReal ≤ twoLevelLowProb N L D := fun m ↦ by
      rw [← hSup_eq]
      exact le_ciSup (f := fun i : Fin M ↦ (p i).toReal) (Finite.bddAbove_range _) m
    refine ⟨?_, fun m _ ↦ hall_le m⟩
    intro m hm
    by_contra hne
    have hlt : (p m).toReal < twoLevelLowProb N L D := lt_of_le_of_ne (hall_le m) hne
    let B₁ : Finset (Fin M) := Finset.univ.filter (fun i : Fin M ↦ i.1 < N)
    have hsum_lt : ∑ i ∈ B₁, (p i).toReal < ∑ _i ∈ B₁, twoLevelLowProb N L D :=
      Finset.sum_lt_sum (fun i _ ↦ hall_le i)
        ⟨m, Finset.mem_filter.2 ⟨Finset.mem_univ m, hm⟩, hlt⟩
    rw [sum_low_eq_of_twoLevelNormalizedCost_eq hL hpD, Finset.sum_const,
      card_filter_lt_eq hNM.le, nsmul_eq_mul, twoLevelLowProb_def,
      mul_div_cancel₀ _ hNpos.ne'] at hsum_lt
    exact lt_irrefl _ hsum_lt
  · rintro ⟨hlow, hhigh⟩
    have : Nonempty (Fin M) := ⟨⟨0, hN.trans hNM⟩⟩
    have hSup_eq : (⨆ m : Fin M, (p m).toReal) = twoLevelLowProb N L D := by
      refine le_antisymm (ciSup_le fun m ↦ ?_) ?_
      · by_cases hm : m.1 < N
        · exact (hlow m hm).le
        · exact hhigh m (not_lt.1 hm)
      · let m₀ : Fin M := ⟨0, hN.trans hNM⟩
        rw [← hlow m₀ hN]
        exact le_ciSup (f := fun m : Fin M ↦ (p m).toReal) (Finite.bddAbove_range _) m₀
    rw [hSup_eq]

/-- Complete characterization of all min-entropy (`pmfRenyiEntropy ∞`) global maximizers across
$1 \le D \le D_{\mathrm{unif}}$. -/
theorem pmfRenyiEntropy_eq_twoLevelPMF_top_iff {N M L : ℕ} (hN : 0 < N) (hNM : N < M)
    (hL : 1 ≤ L) {D : ℝ} (hD₁ : 1 ≤ D) (hDu : D ≤ twoLevelUnifCost N M L) {p : PMF (Fin M)}
    (hpD : twoLevelNormalizedCost N L p = D) :
    (pmfRenyiEntropy ∞ p).toReal =
      (pmfRenyiEntropy ∞
        (twoLevelPMF N M L hN hNM hL D hD₁
          (hDu.trans (one_lt_twoLevelUnifCost_and_lt hN hNM hL).2.le))).toReal ↔
      (∀ m : Fin M, m.1 < N → (p m).toReal = twoLevelLowProb N L D) ∧
        (∀ m : Fin M, N ≤ m.1 → (p m).toReal ≤ twoLevelLowProb N L D) := by
  have hM : 0 < M := hN.trans hNM
  have h1 := renyiLeakage_uniform_add_entropy hM ∞ p
  have h2 := renyiLeakage_uniform_add_entropy hM ∞
    (twoLevelPMF N M L hN hNM hL D hD₁
      (hDu.trans (one_lt_twoLevelUnifCost_and_lt hN hNM hL).2.le))
  rw [← renyiLeakage_eq_twoLevelPMF_top_iff hN hNM hL hD₁ hDu hpD]
  constructor <;> intro h <;> linarith

/-- Converse failure between finite-order and infinite-order optimality: whenever $M \ge N + 2$ and
$1 < D < D_{\mathrm{unif}}$, there exists an explicit option distribution `pAlt` with normalized
cost $D$ that minimizes `renyiLeakage ∞` (and maximizes min-entropy) yet differs from
`twoLevelPMF` and is strictly suboptimal for `renyiLeakage (ENNReal.ofReal α)` at every finite
Rényi order $0 < \alpha < \infty$. -/
theorem exists_maxDiv_minimizer_ne_twoLevelPMF {N M L : ℕ} (hN : 0 < N) (hNM2 : N + 2 ≤ M)
    (hL : 1 ≤ L) {D : ℝ} (hD₁ : 1 < D) (hDu : D < twoLevelUnifCost N M L) :
    let hNM : N < M := by omega
    let hD₂ : D ≤ 1 + (L : ℝ)⁻¹ :=
      hDu.le.trans (one_lt_twoLevelUnifCost_and_lt hN hNM hL).2.le
    let pStar := twoLevelPMF N M L hN hNM hL D hD₁.le hD₂
    let U := uniformFinPMF M (hN.trans hNM)
    ∃ pAlt : PMF (Fin M),
      twoLevelNormalizedCost N L pAlt = D ∧
      renyiLeakage ∞ pAlt U = renyiLeakage ∞ pStar U ∧
      pAlt ≠ pStar ∧
      ∀ α : ℝ, 0 < α →
        renyiLeakage (ENNReal.ofReal α) pStar U < renyiLeakage (ENNReal.ofReal α) pAlt U := by
  intro hNM hD₂ pStar U
  let τ₁ : ℝ := twoLevelLowProb N L D
  let τ₂ : ℝ := twoLevelHighProb N M L D
  have hτ₂_pos : 0 < τ₂ := twoLevelHighProb_pos hNM hL hD₁
  have hτ₂_lt : τ₂ < τ₁ := (twoLevelHighProb_lt_twoLevelLowProb_iff hN hNM hL D).2 hDu
  let δ : ℝ := min (τ₂ / 2) ((τ₁ - τ₂) / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hτ₂_pos) (half_pos (sub_pos.2 hτ₂_lt))
  have hδ_le_τ₂ : δ ≤ τ₂ := (min_le_left _ _).trans (half_le_self hτ₂_pos.le)
  have hδ_le_diff : δ ≤ τ₁ - τ₂ :=
    (min_le_right _ _).trans (half_le_self (sub_nonneg.2 hτ₂_lt.le))
  let m₁ : Fin M := ⟨N, by omega⟩
  let m₂ : Fin M := ⟨N + 1, by omega⟩
  have hm₁₂ : m₁ ≠ m₂ := fun h ↦ by have := congrArg Fin.val h; dsimp [m₁, m₂] at this; omega
  let g : Fin M → ℝ := fun m ↦ if m.1 < N then τ₁ else τ₂
  let f : Fin M → ℝ := fun m ↦ g m + (if m = m₁ then δ else 0) - (if m = m₂ then δ else 0)
  have hf_nn : ∀ m : Fin M, 0 ≤ f m := fun m ↦ by
    dsimp [f, g]
    by_cases hm : m.1 < N
    · have h1 : m ≠ m₁ := fun h ↦ by subst h; dsimp [m₁] at hm; omega
      have h2 : m ≠ m₂ := fun h ↦ by subst h; dsimp [m₂] at hm; omega
      simp only [hm, h1, h2, ↓reduceIte]
      linarith
    · by_cases h1 : m = m₁
      · subst h1; simp only [hm, hm₁₂, ↓reduceIte]; linarith
      · by_cases h2 : m = m₂
        · subst h2; simp only [hm, h1, ↓reduceIte]; linarith
        · simp only [hm, h1, h2, ↓reduceIte]; linarith
  have hf_sum : ∑ m : Fin M, f m = 1 := by
    dsimp [f]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    have hg_sum : ∑ m : Fin M, g m = 1 := sum_twoLevel_probs_eq_one hN hNM D
    linarith
  let pAlt : PMF (Fin M) := PMF.ofFintype (fun m ↦ ENNReal.ofReal (f m)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun m _ ↦ hf_nn m, hf_sum, ENNReal.ofReal_one])
  have hpAlt_toReal : ∀ m : Fin M, (pAlt m).toReal = f m := fun m ↦ by
    simp [pAlt, ENNReal.toReal_ofReal (hf_nn m)]
  have hpAlt_cost : twoLevelNormalizedCost N L pAlt = D := by
    rw [twoLevelNormalizedCost_eq_one_add hL]
    have hm₁_ge : N ≤ m₁.1 := le_rfl
    have hm₂_ge : N ≤ m₂.1 := by dsimp [m₂]; omega
    have hhigh_sum : ∑ m ∈ Finset.univ.filter (fun m : Fin M ↦ N ≤ m.1), (pAlt m).toReal =
        ∑ m ∈ Finset.univ.filter (fun m : Fin M ↦ N ≤ m.1), (pStar m).toReal := by
      simp_rw [hpAlt_toReal]
      dsimp [f]
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
        Finset.mem_filter, Finset.mem_univ, hm₁_ge, hm₂_ge, and_self, ↓reduceIte,
        add_sub_cancel_right]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [toReal_twoLevelPMF_apply]
    rw [hhigh_sum, ← twoLevelNormalizedCost_eq_one_add hL, twoLevelNormalizedCost_twoLevelPMF]
  have hpAlt_top : renyiLeakage ∞ pAlt U = renyiLeakage ∞ pStar U := by
    refine (renyiLeakage_eq_twoLevelPMF_top_iff hN hNM hL hD₁.le hDu.le hpAlt_cost).2 ⟨?_, ?_⟩
    · intro m hm
      rw [hpAlt_toReal m]
      have h1 : m ≠ m₁ := fun h ↦ by subst h; dsimp [m₁] at hm; omega
      have h2 : m ≠ m₂ := fun h ↦ by subst h; dsimp [m₂] at hm; omega
      simp [f, g, hm, h1, h2, τ₁]
    · intro m hm
      rw [hpAlt_toReal m]
      have hnot : ¬ m.1 < N := not_lt.2 hm
      dsimp [f, g]
      by_cases h1 : m = m₁
      · subst h1; simp only [hnot, hm₁₂, ↓reduceIte]; linarith
      · by_cases h2 : m = m₂
        · subst h2; simp only [hnot, h1, ↓reduceIte]; linarith
        · simp only [hnot, h1, h2, ↓reduceIte]; linarith
  have hpAlt_ne : pAlt ≠ pStar := by
    intro hEq
    have hm₁_eq := congrArg (fun q : PMF (Fin M) ↦ (q m₁).toReal) hEq
    rw [hpAlt_toReal m₁, toReal_twoLevelPMF_apply] at hm₁_eq
    have hnot : ¬ m₁.1 < N := by dsimp [m₁]; omega
    simp only [f, g, hnot, hm₁₂, ↓reduceIte, τ₂] at hm₁_eq
    linarith
  exact ⟨pAlt, hpAlt_cost, hpAlt_top, hpAlt_ne, fun α hα ↦
    renyiLeakage_twoLevelPMF_lt_ofReal_of_ne hN hNM hL hD₁.le hD₂ hα hpAlt_cost hpAlt_ne⟩

end Papers.arxiv_2105_08114
