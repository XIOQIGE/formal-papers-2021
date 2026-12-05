module
/- Source paper attribution (adapted work):
   Adapted from: Guoce Xin and Yingrui Zhang, "The q,t-symmetry of the generalized q,t-Catalan
   number C_{(k_1,k_2,k_3)}(q,t) and C_{(k,k,k,k)}(q,t)", arXiv:2104.04338 (v2),
   https://arxiv.org/abs/2104.04338. Copyright (c) 2021-2022 Guoce Xin and Yingrui Zhang,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint; no
   endorsement by the original authors is implied.
-/
public import Papers.arxiv_2104_04338.Defs
public import Papers.arxiv_2104_04338.PartitionAnalysis

/-!
# Algebraic Proof of $q,t$-Symmetry for $C_{(k_1, k_2, k_3)}(q, t)$

This module formalizes the MacMahon partition-analysis proof of the $q,t$-symmetry of the
generalized $q,t$-Catalan polynomial $C_{(k_1, k_2, k_3)}(q, t)$ and its length-$3$ partition
corollary from Guoce Xin and Yingrui Zhang, "The $q,t$-symmetry of the generalized $q,t$-Catalan
number $C_{(k_1,k_2,k_3)}(q,t)$ and $C_{(k,k,k,k)}(q,t)$" (`arXiv:2104.04338v2`):

- **Generating series and four-region decomposition (`genSeriesThree`, `genSeriesThree11`,
  `genSeriesThree12`, `genSeriesThree21`, `genSeriesThree22`)**: Three-variable formal power series
  $F(x_1, x_2, x_3, y_2, y_3, q, t) \in R[[x_1, x_2, x_3]]$ enumerating length-$3$ $\vec{k}$-Dyck
  paths by area, bounce, and red ranks, decomposed into $F = F_{11} + F_{12} + F_{21} + F_{22}$.
- **MacMahon $\Omega_{\ge}$ and $\Omega_{\ge}\Omega_{\mu=}$ coefficient formulas**: Exact Laurent
  polynomial eliminations expressing the $(k_1, k_2, k_3)$-coefficients of $F_{11}, F_{21}$ via
  $\Omega_{\ge}$ and of $F_{12}, F_{22}$ via $\Omega_{\ge}\Omega_{\mu=}$.
- **Closed-form rational generating functions**: Unimodular simplicial-cone evaluations of
  $F_{11}, F_{12}, F_{21}, F_{22}$ in `MvPowerSeries (Fin 3) R`, their sum at $y_2 = y_3 = 1$ in
  both factored and manifestly $q,t$-symmetric product forms, and the resulting $q,t$-symmetry of
  $C_{(k_1, k_2, k_3)}(q, t)$, $C_{k^3}(q, t)$, and $C_\lambda(q, t)$ for $\ell(\lambda) = 3$.

## Main declarations

- `Papers.arxiv_2104_04338.genSeriesThree`,
  `Papers.arxiv_2104_04338.coeff_genSeriesThree_one_one`,
  `Papers.arxiv_2104_04338.genSeriesThree11`,
  `Papers.arxiv_2104_04338.genSeriesThree12`,
  `Papers.arxiv_2104_04338.genSeriesThree21`,
  `Papers.arxiv_2104_04338.genSeriesThree22`,
  `Papers.arxiv_2104_04338.genSeriesThree_eq_sum_parts`
- `Papers.arxiv_2104_04338.laurentExp4`,
  `Papers.arxiv_2104_04338.coeff_genSeriesThree11_eq_omegaGe`,
  `Papers.arxiv_2104_04338.coeff_genSeriesThree12_eq_omegaGe_omegaEq`,
  `Papers.arxiv_2104_04338.coeff_genSeriesThree21_eq_omegaGe`,
  `Papers.arxiv_2104_04338.coeff_genSeriesThree22_eq_omegaGe_omegaEq`
- `Papers.arxiv_2104_04338.genSeriesThree11_eq_rat`,
  `Papers.arxiv_2104_04338.genSeriesThree12_eq_rat`,
  `Papers.arxiv_2104_04338.genSeriesThree21_eq_rat`,
  `Papers.arxiv_2104_04338.genSeriesThree22_eq_rat`,
  `Papers.arxiv_2104_04338.genSeriesThree_one_one_eq_factored`,
  `Papers.arxiv_2104_04338.genSeriesThree_one_one_eq_symm_prod`,
  `Papers.arxiv_2104_04338.genSeriesThree_one_one_symm`
- `Papers.arxiv_2104_04338.qtCatalanVec_three_symm`,
  `Papers.arxiv_2104_04338.qtCatalanVec_fin3_symm`,
  `Papers.arxiv_2104_04338.qtCatalanUnif_three_symm`,
  `Papers.arxiv_2104_04338.qtCatalanPartition_symm_of_card_three`

## Source correspondence

Source preprint: Guoce Xin and Yingrui Zhang, `arXiv:2104.04338v2` (`Qtsym34K2.tex`):
- Section 1, `` and the length-$3$ partition corollary (p. 2):
  `qtCatalanVec_three_symm`, `qtCatalanVec_fin3_symm`, `qtCatalanUnif_three_symm`,
  `qtCatalanPartition_symm_of_card_three`.
- Section 2.1--2.2, `` (pp. 3--4): `genSeriesThree`,
  `genSeriesThree_eq_sum_parts`, `coeff_genSeriesThree11_eq_omegaGe`,
  `coeff_genSeriesThree12_eq_omegaGe_omegaEq`, `coeff_genSeriesThree21_eq_omegaGe`,
  `coeff_genSeriesThree22_eq_omegaGe_omegaEq`.
- Section 2.3, `` (pp. 4--5): `genSeriesThree11_eq_rat`,
  `genSeriesThree12_eq_rat`, `genSeriesThree21_eq_rat`, `genSeriesThree22_eq_rat`,
  `genSeriesThree_one_one_eq_factored`, `genSeriesThree_one_one_eq_symm_prod`,
  `genSeriesThree_one_one_symm`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2104_04338

private lemma ite_disjoint_split {α : Type*} [AddZeroClass α] (P Q₁ Q₂ : Prop)
    [Decidable P] [Decidable Q₁] [Decidable Q₂]
    (hiff : P ↔ Q₁ ∨ Q₂) (hdisj : ¬ (Q₁ ∧ Q₂)) (x : α) :
    (if P then x else 0) = (if Q₁ then x else 0) + (if Q₂ then x else 0) := by
  by_cases h1 : Q₁ <;> by_cases h2 : Q₂
  · exact absurd ⟨h1, h2⟩ hdisj
  · rw [ite_eq_left (hiff.mpr (Or.inl h1)), ite_eq_left h1, ite_eq_right h2, add_zero]
  · rw [ite_eq_left (hiff.mpr (Or.inr h2)), ite_eq_right h1, ite_eq_left h2, zero_add]
  · rw [ite_eq_right (fun hp ↦ (hiff.mp hp).elim h1 h2), ite_eq_right h1, ite_eq_right h2,
      add_zero]

/-! ### Three-Variable Generating Series and Four-Region Decomposition -/

section GeneratingSeries

variable {R : Type*} [CommRing R]

/-- Three-variable formal power series $F(x_1, x_2, x_3, y_2, y_3, q, t) \in R[[x_1, x_2, x_3]]$
whose $(k_1, k_2, k_3)$-coefficient sums $q^{\mathrm{area}(D)} t^{\mathrm{bounce}(D)} y_2^{r_2(D)}
y_3^{r_3(D)}$ over all $(k_1, k_2, k_3)$-Dyck paths $D$. -/
def genSeriesThree (y₂ y₃ q t : R) : MvPowerSeries (Fin 3) R := fun e ↦
  ∑ D : KDyckPath ![e 0, e 1, e 2],
    q ^ D.area * t ^ D.bounce * y₂ ^ (D.redRank 1) * y₃ ^ (D.redRank 2)

/-- Definitional formula for `genSeriesThree`. -/
theorem genSeriesThree_def (y₂ y₃ q t : R) : genSeriesThree y₂ y₃ q t = fun e ↦
    ∑ D : KDyckPath ![e 0, e 1, e 2],
      q ^ D.area * t ^ D.bounce * y₂ ^ (D.redRank 1) * y₃ ^ (D.redRank 2) := rfl

@[simp, grind =] theorem coeff_genSeriesThree (y₂ y₃ q t : R) (e : Fin 3 →₀ ℕ) :
    MvPowerSeries.coeff e (genSeriesThree y₂ y₃ q t) = ∑ D : KDyckPath ![e 0, e 1, e 2],
      q ^ D.area * t ^ D.bounce * y₂ ^ (D.redRank 1) * y₃ ^ (D.redRank 2) := rfl

/-- Specializing $y_2 = 1$ and $y_3 = 1$ in `genSeriesThree` extracts the generalized
$q,t$-Catalan polynomial $C_{(k_1, k_2, k_3)}(q, t)$ as the $(k_1, k_2, k_3)$-coefficient. -/
theorem coeff_genSeriesThree_one_one (q t : R) (k₁ k₂ k₃ : ℕ) :
    MvPowerSeries.coeff (exp3 k₁ k₂ k₃) (genSeriesThree (1 : R) 1 q t) =
      qtCatalanVec ![k₁, k₂, k₃] q t := by
  rw [coeff_genSeriesThree, exp3_apply_zero, exp3_apply_one, exp3_apply_two, qtCatalanVec_def]
  simp only [one_pow, mul_one]

/-- Sub-series $F_{11}(x_1, x_2, x_3, y_2, y_3, q, t)$ restricting `genSeriesThree` to paths whose
red ranks $(r_2, r_3) = (r_2(D), r_3(D))$ satisfy $r_2 > k_2$ and $r_3 + k_2 \le r_2$. -/
def genSeriesThree11 (y₂ y₃ q t : R) : MvPowerSeries (Fin 3) R := fun e ↦
  ∑ D : KDyckPath ![e 0, e 1, e 2], if e 1 < D.redRank 1 ∧ D.redRank 2 + e 1 ≤ D.redRank 1 then
    q ^ D.area * t ^ D.bounce * y₂ ^ (D.redRank 1) * y₃ ^ (D.redRank 2) else 0

/-- Definitional formula for `genSeriesThree11`. -/
theorem genSeriesThree11_def (y₂ y₃ q t : R) : genSeriesThree11 y₂ y₃ q t = fun e ↦
    ∑ D : KDyckPath ![e 0, e 1, e 2], if e 1 < D.redRank 1 ∧ D.redRank 2 + e 1 ≤ D.redRank 1 then
      q ^ D.area * t ^ D.bounce * y₂ ^ (D.redRank 1) * y₃ ^ (D.redRank 2) else 0 := rfl

@[simp, grind =] theorem coeff_genSeriesThree11 (y₂ y₃ q t : R) (e : Fin 3 →₀ ℕ) :
    MvPowerSeries.coeff e (genSeriesThree11 y₂ y₃ q t) = ∑ D : KDyckPath ![e 0, e 1, e 2],
      if e 1 < D.redRank 1 ∧ D.redRank 2 + e 1 ≤ D.redRank 1 then
        q ^ D.area * t ^ D.bounce * y₂ ^ (D.redRank 1) * y₃ ^ (D.redRank 2) else 0 := rfl

/-- Sub-series $F_{12}(x_1, x_2, x_3, y_2, y_3, q, t)$ restricting `genSeriesThree` to paths whose
red ranks $(r_2, r_3) = (r_2(D), r_3(D))$ satisfy $r_2 > k_2$ and $r_2 < r_3 + k_2$. -/
def genSeriesThree12 (y₂ y₃ q t : R) : MvPowerSeries (Fin 3) R := fun e ↦
  ∑ D : KDyckPath ![e 0, e 1, e 2], if e 1 < D.redRank 1 ∧ D.redRank 1 < D.redRank 2 + e 1 then
    q ^ D.area * t ^ D.bounce * y₂ ^ (D.redRank 1) * y₃ ^ (D.redRank 2) else 0

/-- Definitional formula for `genSeriesThree12`. -/
theorem genSeriesThree12_def (y₂ y₃ q t : R) : genSeriesThree12 y₂ y₃ q t = fun e ↦
    ∑ D : KDyckPath ![e 0, e 1, e 2], if e 1 < D.redRank 1 ∧ D.redRank 1 < D.redRank 2 + e 1 then
      q ^ D.area * t ^ D.bounce * y₂ ^ (D.redRank 1) * y₃ ^ (D.redRank 2) else 0 := rfl

@[simp, grind =] theorem coeff_genSeriesThree12 (y₂ y₃ q t : R) (e : Fin 3 →₀ ℕ) :
    MvPowerSeries.coeff e (genSeriesThree12 y₂ y₃ q t) = ∑ D : KDyckPath ![e 0, e 1, e 2],
      if e 1 < D.redRank 1 ∧ D.redRank 1 < D.redRank 2 + e 1 then
        q ^ D.area * t ^ D.bounce * y₂ ^ (D.redRank 1) * y₃ ^ (D.redRank 2) else 0 := rfl

/-- Sub-series $F_{21}(x_1, x_2, x_3, y_2, y_3, q, t)$ restricting `genSeriesThree` to paths whose
red ranks $(r_2, r_3) = (r_2(D), r_3(D))$ satisfy $r_2 \le k_2$ and $r_2 + r_3 \le k_2$. -/
def genSeriesThree21 (y₂ y₃ q t : R) : MvPowerSeries (Fin 3) R := fun e ↦
  ∑ D : KDyckPath ![e 0, e 1, e 2], if D.redRank 1 ≤ e 1 ∧ D.redRank 1 + D.redRank 2 ≤ e 1 then
    q ^ D.area * t ^ D.bounce * y₂ ^ (D.redRank 1) * y₃ ^ (D.redRank 2) else 0

/-- Definitional formula for `genSeriesThree21`. -/
theorem genSeriesThree21_def (y₂ y₃ q t : R) : genSeriesThree21 y₂ y₃ q t = fun e ↦
    ∑ D : KDyckPath ![e 0, e 1, e 2], if D.redRank 1 ≤ e 1 ∧ D.redRank 1 + D.redRank 2 ≤ e 1 then
      q ^ D.area * t ^ D.bounce * y₂ ^ (D.redRank 1) * y₃ ^ (D.redRank 2) else 0 := rfl

@[simp, grind =] theorem coeff_genSeriesThree21 (y₂ y₃ q t : R) (e : Fin 3 →₀ ℕ) :
    MvPowerSeries.coeff e (genSeriesThree21 y₂ y₃ q t) = ∑ D : KDyckPath ![e 0, e 1, e 2],
      if D.redRank 1 ≤ e 1 ∧ D.redRank 1 + D.redRank 2 ≤ e 1 then
        q ^ D.area * t ^ D.bounce * y₂ ^ (D.redRank 1) * y₃ ^ (D.redRank 2) else 0 := rfl

/-- Sub-series $F_{22}(x_1, x_2, x_3, y_2, y_3, q, t)$ restricting `genSeriesThree` to paths whose
red ranks $(r_2, r_3) = (r_2(D), r_3(D))$ satisfy $r_2 \le k_2$ and $k_2 < r_2 + r_3$. -/
def genSeriesThree22 (y₂ y₃ q t : R) : MvPowerSeries (Fin 3) R := fun e ↦
  ∑ D : KDyckPath ![e 0, e 1, e 2], if D.redRank 1 ≤ e 1 ∧ e 1 < D.redRank 1 + D.redRank 2 then
    q ^ D.area * t ^ D.bounce * y₂ ^ (D.redRank 1) * y₃ ^ (D.redRank 2) else 0

/-- Definitional formula for `genSeriesThree22`. -/
theorem genSeriesThree22_def (y₂ y₃ q t : R) : genSeriesThree22 y₂ y₃ q t = fun e ↦
    ∑ D : KDyckPath ![e 0, e 1, e 2], if D.redRank 1 ≤ e 1 ∧ e 1 < D.redRank 1 + D.redRank 2 then
      q ^ D.area * t ^ D.bounce * y₂ ^ (D.redRank 1) * y₃ ^ (D.redRank 2) else 0 := rfl

@[simp, grind =] theorem coeff_genSeriesThree22 (y₂ y₃ q t : R) (e : Fin 3 →₀ ℕ) :
    MvPowerSeries.coeff e (genSeriesThree22 y₂ y₃ q t) = ∑ D : KDyckPath ![e 0, e 1, e 2],
      if D.redRank 1 ≤ e 1 ∧ e 1 < D.redRank 1 + D.redRank 2 then
        q ^ D.area * t ^ D.bounce * y₂ ^ (D.redRank 1) * y₃ ^ (D.redRank 2) else 0 := rfl

/-- Four-part decomposition $F = F_{11} + F_{12} + F_{21} + F_{22}$ of the length-$3$ generating
series according to the piecewise-linear domains of the bounce statistic. -/
theorem genSeriesThree_eq_sum_parts (y₂ y₃ q t : R) :
    genSeriesThree y₂ y₃ q t = genSeriesThree11 y₂ y₃ q t + genSeriesThree12 y₂ y₃ q t +
      genSeriesThree21 y₂ y₃ q t + genSeriesThree22 y₂ y₃ q t := by
  ext e
  simp only [map_add, coeff_genSeriesThree, coeff_genSeriesThree11, coeff_genSeriesThree12,
    coeff_genSeriesThree21, coeff_genSeriesThree22, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun D _ ↦ ?_
  set w := q ^ D.area * t ^ D.bounce * y₂ ^ D.redRank 1 * y₃ ^ D.redRank 2
  have h1 : w = (if e 1 < D.redRank 1 then w else 0) + (if D.redRank 1 ≤ e 1 then w else 0) := by
    simpa using ite_disjoint_split True (e 1 < D.redRank 1) (D.redRank 1 ≤ e 1)
      ⟨fun _ ↦ lt_or_ge _ _, fun _ ↦ trivial⟩ (fun ⟨ha, hb⟩ ↦ not_lt_of_ge hb ha) w
  have h2 := ite_disjoint_split (e 1 < D.redRank 1)
    (e 1 < D.redRank 1 ∧ D.redRank 2 + e 1 ≤ D.redRank 1)
    (e 1 < D.redRank 1 ∧ D.redRank 1 < D.redRank 2 + e 1) (by omega) (by omega) w
  have h3 := ite_disjoint_split (D.redRank 1 ≤ e 1)
    (D.redRank 1 ≤ e 1 ∧ D.redRank 1 + D.redRank 2 ≤ e 1)
    (D.redRank 1 ≤ e 1 ∧ e 1 < D.redRank 1 + D.redRank 2) (by omega) (by omega) w
  rw [h2, h3, ← add_assoc] at h1; exact h1

end GeneratingSeries

/-! ### MacMahon $\Omega_{\ge}$ and $\Omega_{\ge}\Omega_{\mu=}$ Coefficient Representations -/

section OmegaRepresentations

/-- Four-variable integer exponent vector $(i_1, i_2, i_3, i_4)$ in $\mathrm{Fin}\,4 \to_0
\mathbb{Z}$ indexing Laurent monomials $\lambda_1^{i_1} \lambda_2^{i_2} \lambda_3^{i_3}
\lambda_4^{i_4}$. -/
noncomputable def laurentExp4 (i₁ i₂ i₃ i₄ : ℤ) : Fin 4 →₀ ℤ :=
  Finsupp.equivFunOnFinite.symm ![i₁, i₂, i₃, i₄]

/-- Definitional formula for `laurentExp4`. -/
theorem laurentExp4_def (i₁ i₂ i₃ i₄ : ℤ) :
    laurentExp4 i₁ i₂ i₃ i₄ = Finsupp.equivFunOnFinite.symm ![i₁, i₂, i₃, i₄] := rfl

@[simp, grind =] theorem laurentExp4_apply_zero (i₁ i₂ i₃ i₄ : ℤ) :
    laurentExp4 i₁ i₂ i₃ i₄ 0 = i₁ := rfl
@[simp, grind =] theorem laurentExp4_apply_one (i₁ i₂ i₃ i₄ : ℤ) :
    laurentExp4 i₁ i₂ i₃ i₄ 1 = i₂ := rfl
@[simp, grind =] theorem laurentExp4_apply_two (i₁ i₂ i₃ i₄ : ℤ) :
    laurentExp4 i₁ i₂ i₃ i₄ 2 = i₃ := rfl
@[simp, grind =] theorem laurentExp4_apply_three (i₁ i₂ i₃ i₄ : ℤ) :
    laurentExp4 i₁ i₂ i₃ i₄ 3 = i₄ := rfl

/-- Coordinatewise nonnegativity of `laurentExp4 i₁ i₂ i₃ i₄` holds if and only if each of
$i_1, i_2, i_3, i_4$ is nonnegative. -/
theorem forall_nonneg_laurentExp4_iff (i₁ i₂ i₃ i₄ : ℤ) :
    (∀ j : Fin 4, 0 ≤ laurentExp4 i₁ i₂ i₃ i₄ j) ↔ 0 ≤ i₁ ∧ 0 ≤ i₂ ∧ 0 ≤ i₃ ∧ 0 ≤ i₄ := by
  refine ⟨fun h ↦ ⟨h 0, h 1, h 2, h 3⟩, fun ⟨h0, h1, h2, h3⟩ j ↦ ?_⟩
  fin_cases j <;> assumption

private lemma ceil_nat_div_two (m : ℕ) : ⌈((m : ℕ) : ℚ) / 2⌉ = (((m + 1) / 2 : ℕ) : ℤ) := by
  have hm : (2 : ℤ) * (((m + 1) / 2 : ℕ) : ℤ) ∈ Finset.Icc (m : ℤ) ((m : ℤ) + (2 - 1)) := by
    rw [Finset.mem_Icc]; omega
  simpa using ((mul_mem_Icc_iff_eq_ceil (A := (m : ℤ)) (p := (((m + 1) / 2 : ℕ) : ℤ))
    (z := 2) (by decide)).mp hm).symm

private lemma kDyckPath_redRank_bounds {k₁ k₂ k₃ : ℕ} (D : KDyckPath ![k₁, k₂, k₃]) :
    D.redRank 1 ≤ k₁ ∧ D.redRank 2 ≤ D.redRank 1 + k₂ := by
  have hval := redRankEquiv3_apply k₁ k₂ k₃ D
  have h1 := congr_arg Prod.fst hval; have h2 := congr_arg Prod.snd hval
  have hprop := (redRankEquiv3 k₁ k₂ k₃ D).2; omega

private lemma bounce_eq_of_region11 {k₁ k₂ k₃ : ℕ} (D : KDyckPath ![k₁, k₂, k₃])
    (h1 : k₂ < D.redRank 1) (h2 : D.redRank 2 + k₂ ≤ D.redRank 1) :
    D.bounce = 2 * k₁ - D.redRank 1 - D.redRank 2 := by
  obtain ⟨hr1, _⟩ := kDyckPath_redRank_bounds D
  have hb := bounce_three_eq_redRank k₁ k₂ k₃ D
  rw [bounce3RedRankFormula_def, min_eq_right (by omega), ite_eq_left (by omega)] at hb; omega

private lemma bounce_eq_of_region21 {k₁ k₂ k₃ : ℕ} (D : KDyckPath ![k₁, k₂, k₃])
    (h1 : D.redRank 1 ≤ k₂) (h2 : D.redRank 1 + D.redRank 2 ≤ k₂) :
    D.bounce = 2 * k₁ + k₂ - 2 * D.redRank 1 - D.redRank 2 := by
  obtain ⟨hr1, _⟩ := kDyckPath_redRank_bounds D
  have hb := bounce_three_eq_redRank k₁ k₂ k₃ D
  rw [bounce3RedRankFormula_def, min_eq_left (by omega), ite_eq_left (by omega)] at hb; omega

private lemma bounce_eq_of_lt_two_min {k₁ k₂ k₃ : ℕ} (D : KDyckPath ![k₁, k₂, k₃])
    (hlt : D.redRank 1 + k₂ < 2 * min (D.redRank 1) k₂ + D.redRank 2) :
    D.bounce = 2 * (k₁ - D.redRank 1) + (D.redRank 1 + k₂ - D.redRank 2 + 1) / 2 := by
  obtain ⟨hr1, hr2⟩ := kDyckPath_redRank_bounds D
  have hb := bounce_three_eq_redRank k₁ k₂ k₃ D
  rw [bounce3RedRankFormula_def] at hb
  have hmin : min (D.redRank 1 : ℤ) (k₂ : ℤ) = (min (D.redRank 1) k₂ : ℕ) :=
    (Nat.cast_min (α := ℤ) (D.redRank 1) k₂).symm
  have hnot : ¬ 2 * min (D.redRank 1 : ℤ) (k₂ : ℤ) ≤
      (D.redRank 1 : ℤ) + k₂ - D.redRank 2 := by rw [hmin]; omega
  have hsub : ((D.redRank 1 : ℤ) + k₂ - D.redRank 2 : ℤ) =
      ((D.redRank 1 + k₂ - D.redRank 2 : ℕ) : ℤ) := by omega
  rw [ite_eq_right hnot, hsub, Int.cast_natCast, ceil_nat_div_two] at hb; omega

private lemma one_add_laurentMonomial1_eq_sum_Icc {S : Type*} [Semiring S] :
    (1 : AddMonoidAlgebra S (Unit →₀ ℤ)) + laurentMonomial1 1 1 =
      ∑ i ∈ Finset.Icc (0 : ℤ) (2 - 1), laurentMonomial1 i (1 : S) := by
  have hIcc : Finset.Icc (0 : ℤ) (2 - 1) = {0, 1} := by decide
  rw [hIcc, Finset.sum_pair (by decide), laurentMonomial1_zero_exp]

variable {R : Type*} [CommRing R]

private lemma sum_kDyck_ite_eq_sum_box (k₁ k₂ k₃ : ℕ) (P : ℕ × ℕ → Prop) [DecidablePred P]
    (g : ℕ → ℕ → R) :
    (∑ D : KDyckPath ![k₁, k₂, k₃],
        if P (D.redRank 1, D.redRank 2) then g (D.redRank 1) (D.redRank 2) else 0) =
      ∑ r₂ ∈ Finset.Iic (k₁ + k₂ + 1), ∑ r₃ ∈ Finset.Iic (k₁ + k₂ + 1),
        if r₂ ≤ k₁ ∧ r₃ ≤ r₂ + k₂ ∧ P (r₂, r₃) then g r₂ r₃ else 0 := by
  let S : Finset (ℕ × ℕ) := (Finset.Iic (k₁ + k₂ + 1) ×ˢ Finset.Iic (k₁ + k₂ + 1)).filter
    (fun r ↦ r.1 ≤ k₁ ∧ r.2 ≤ r.1 + k₂)
  let eqvS : { r : ℕ × ℕ // r.1 ≤ k₁ ∧ r.2 ≤ r.1 + k₂ } ≃ { r : ℕ × ℕ // r ∈ S } :=
    { toFun := fun r ↦ ⟨r.1, Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_Iic.mpr (by omega), Finset.mem_Iic.mpr (by omega)⟩,
          r.2⟩⟩
      invFun := fun r ↦ ⟨r.1, (Finset.mem_filter.mp r.2).2⟩
      left_inv := fun _ ↦ Subtype.ext rfl, right_inv := fun _ ↦ Subtype.ext rfl }
  have h1 : (∑ D : KDyckPath ![k₁, k₂, k₃],
        if P (D.redRank 1, D.redRank 2) then g (D.redRank 1) (D.redRank 2) else 0) =
      ∑ r : { r : ℕ × ℕ // r ∈ S }, if P r.1 then g r.1.1 r.1.2 else 0 := by
    refine Fintype.sum_equiv ((redRankEquiv3 k₁ k₂ k₃).trans eqvS) _ _ fun D ↦ ?_
    have hval : (redRankEquiv3 k₁ k₂ k₃ D).1 = (D.redRank 1, D.redRank 2) :=
      redRankEquiv3_apply k₁ k₂ k₃ D
    change (if P (D.redRank 1, D.redRank 2) then g (D.redRank 1) (D.redRank 2) else 0) =
      if P (redRankEquiv3 k₁ k₂ k₃ D).1 then
        g (redRankEquiv3 k₁ k₂ k₃ D).1.1 (redRankEquiv3 k₁ k₂ k₃ D).1.2 else 0
    rw [hval]
  rw [h1, Finset.sum_coe_sort S (fun r ↦ if P r then g r.1 r.2 else 0), Finset.sum_filter,
    Finset.sum_product]
  refine Finset.sum_congr rfl fun r₂ _ ↦ Finset.sum_congr rfl fun r₃ _ ↦ ?_
  by_cases h12 : r₂ ≤ k₁ ∧ r₃ ≤ r₂ + k₂
  · rw [ite_eq_left h12]
    by_cases hp : P (r₂, r₃)
    · rw [ite_eq_left hp, ite_eq_left ⟨h12.1, h12.2, hp⟩]
    · rw [ite_eq_right hp, ite_eq_right (fun h ↦ hp h.2.2)]
  · rw [ite_eq_right h12, ite_eq_right (fun h ↦ h12 ⟨h.1, h.2.1⟩)]

private lemma omegaGe_sum_box_eq (k₁ k₂ : ℕ) (e₃ e₄ : ℕ → ℕ → ℤ)
    (P : ℕ × ℕ → Prop) [DecidablePred P] (g : ℕ → ℕ → R)
    (hP : ∀ r₂ r₃ : ℕ, (0 ≤ (k₁ : ℤ) - r₂ ∧ 0 ≤ (k₂ : ℤ) + r₂ - r₃ ∧
      0 ≤ e₃ r₂ r₃ ∧ 0 ≤ e₄ r₂ r₃) ↔ r₂ ≤ k₁ ∧ r₃ ≤ r₂ + k₂ ∧ P (r₂, r₃)) :
    (∑ r₂ ∈ Finset.Iic (k₁ + k₂ + 1), ∑ r₃ ∈ Finset.Iic (k₁ + k₂ + 1),
        if r₂ ≤ k₁ ∧ r₃ ≤ r₂ + k₂ ∧ P (r₂, r₃) then g r₂ r₃ else 0) =
      omegaGe (∑ r₂ ∈ Finset.Iic (k₁ + k₂ + 1), ∑ r₃ ∈ Finset.Iic (k₁ + k₂ + 1),
        laurentMonomial
          (laurentExp4 ((k₁ : ℤ) - r₂) ((k₂ : ℤ) + r₂ - r₃) (e₃ r₂ r₃) (e₄ r₂ r₃)) (g r₂ r₃)) := by
  rw [map_sum]; refine Finset.sum_congr rfl fun r₂ _ ↦ ?_
  rw [map_sum]; refine Finset.sum_congr rfl fun r₃ _ ↦ ?_
  rw [omegaGe_laurentMonomial]
  have hiff := (forall_nonneg_laurentExp4_iff _ _ _ _).trans (hP r₂ r₃)
  by_cases hc : r₂ ≤ k₁ ∧ r₃ ≤ r₂ + k₂ ∧ P (r₂, r₃)
  · rw [ite_eq_left hc, ite_eq_left (hiff.mpr hc)]
  · rw [ite_eq_right hc, ite_eq_right (mt hiff.mp hc)]

/-- MacMahon $\Omega_{\ge}$ representation of the $(k_1, k_2, k_3)$-coefficient of
`genSeriesThree11`, encoding the inequalities $k_1 - r_2 \ge 0$, $k_2 + r_2 - r_3 \ge 0$,
$r_2 - k_2 - 1 \ge 0$, and $r_2 - k_2 - r_3 \ge 0$ in the exponents of
$(\lambda_1, \lambda_2, \lambda_3, \lambda_4)$. -/
theorem coeff_genSeriesThree11_eq_omegaGe (y₂ y₃ q t : R) (k₁ k₂ k₃ : ℕ) :
    MvPowerSeries.coeff (exp3 k₁ k₂ k₃) (genSeriesThree11 y₂ y₃ q t) =
      omegaGe (∑ r₂ ∈ Finset.Iic (k₁ + k₂ + 1), ∑ r₃ ∈ Finset.Iic (k₁ + k₂ + 1),
        laurentMonomial
          (laurentExp4 ((k₁ : ℤ) - r₂) ((k₂ : ℤ) + r₂ - r₃)
            ((r₂ : ℤ) - k₂ - 1) ((r₂ : ℤ) - k₂ - r₃))
          (q ^ (r₂ + r₃) * t ^ (2 * k₁ - r₂ - r₃) * y₂ ^ r₂ * y₃ ^ r₃)) := by
  rw [coeff_genSeriesThree11, exp3_apply_zero, exp3_apply_one, exp3_apply_two,
    ← omegaGe_sum_box_eq k₁ k₂ (fun r₂ _ ↦ (r₂ : ℤ) - k₂ - 1)
      (fun r₂ r₃ ↦ (r₂ : ℤ) - k₂ - r₃) (fun r ↦ k₂ < r.1 ∧ r.2 + k₂ ≤ r.1) _ (fun _ _ ↦ by omega),
    ← sum_kDyck_ite_eq_sum_box k₁ k₂ k₃ (fun r ↦ k₂ < r.1 ∧ r.2 + k₂ ≤ r.1)]
  refine Finset.sum_congr rfl fun D _ ↦ ?_
  split_ifs with h
  · rw [area_three_eq_redRank, bounce_eq_of_region11 D h.1 h.2]
  · rfl

/-- MacMahon $\Omega_{\ge}$ representation of the $(k_1, k_2, k_3)$-coefficient of
`genSeriesThree21`, encoding the inequalities $k_1 - r_2 \ge 0$, $k_2 + r_2 - r_3 \ge 0$,
$k_2 - r_2 \ge 0$, and $k_2 - r_2 - r_3 \ge 0$ in the exponents of
$(\lambda_1, \lambda_2, \lambda_3, \lambda_4)$. -/
theorem coeff_genSeriesThree21_eq_omegaGe (y₂ y₃ q t : R) (k₁ k₂ k₃ : ℕ) :
    MvPowerSeries.coeff (exp3 k₁ k₂ k₃) (genSeriesThree21 y₂ y₃ q t) =
      omegaGe (∑ r₂ ∈ Finset.Iic (k₁ + k₂ + 1), ∑ r₃ ∈ Finset.Iic (k₁ + k₂ + 1),
        laurentMonomial
          (laurentExp4 ((k₁ : ℤ) - r₂) ((k₂ : ℤ) + r₂ - r₃)
            ((k₂ : ℤ) - r₂) ((k₂ : ℤ) - r₂ - r₃))
          (q ^ (r₂ + r₃) * t ^ (2 * k₁ + k₂ - 2 * r₂ - r₃) * y₂ ^ r₂ * y₃ ^ r₃)) := by
  rw [coeff_genSeriesThree21, exp3_apply_zero, exp3_apply_one, exp3_apply_two,
    ← omegaGe_sum_box_eq k₁ k₂ (fun r₂ _ ↦ (k₂ : ℤ) - r₂)
      (fun r₂ r₃ ↦ (k₂ : ℤ) - r₂ - r₃) (fun r ↦ r.1 ≤ k₂ ∧ r.1 + r.2 ≤ k₂) _ (fun _ _ ↦ by omega),
    ← sum_kDyck_ite_eq_sum_box k₁ k₂ k₃ (fun r ↦ r.1 ≤ k₂ ∧ r.1 + r.2 ≤ k₂)]
  refine Finset.sum_congr rfl fun D _ ↦ ?_
  split_ifs with h
  · rw [area_three_eq_redRank, bounce_eq_of_region21 D h.1 h.2]
  · rfl

private lemma omegaGe_omegaEq_ceil_sum (y₂ y₃ q t : R) (k₁ k₂ : ℕ)
    (e₃ e₄ : ℕ → ℕ → ℤ) (P : ℕ × ℕ → Prop) [DecidablePred P]
    (hP : ∀ r₂ r₃ : ℕ, (0 ≤ (k₁ : ℤ) - r₂ ∧ 0 ≤ (k₂ : ℤ) + r₂ - r₃ ∧
      0 ≤ e₃ r₂ r₃ ∧ 0 ≤ e₄ r₂ r₃) ↔ r₂ ≤ k₁ ∧ r₃ ≤ r₂ + k₂ ∧ P (r₂, r₃)) :
    omegaGe (omegaEq
      (∑ r₂ ∈ Finset.Iic (k₁ + k₂ + 1), ∑ r₃ ∈ Finset.Iic (k₁ + k₂ + 1),
        ∑ p ∈ Finset.Iic (k₁ + k₂ + 1),
          laurentMonomial
            (laurentExp4 ((k₁ : ℤ) - r₂) ((k₂ : ℤ) + r₂ - r₃) (e₃ r₂ r₃) (e₄ r₂ r₃))
            (q ^ (r₂ + r₃) * t ^ (2 * k₁ - 2 * r₂ + p) * y₂ ^ r₂ * y₃ ^ r₃) •
          (((1 : AddMonoidAlgebra (AddMonoidAlgebra R (Fin 4 →₀ ℤ)) (Unit →₀ ℤ)) +
              laurentMonomial1 1 1) * laurentMonomial1 ((r₂ : ℤ) + k₂ - r₃ - 2 * p) 1))) =
      ∑ r₂ ∈ Finset.Iic (k₁ + k₂ + 1), ∑ r₃ ∈ Finset.Iic (k₁ + k₂ + 1),
        if r₂ ≤ k₁ ∧ r₃ ≤ r₂ + k₂ ∧ P (r₂, r₃) then
          q ^ (r₂ + r₃) * t ^ (2 * (k₁ - r₂) + (r₂ + k₂ - r₃ + 1) / 2) * y₂ ^ r₂ * y₃ ^ r₃
        else 0 := by
  rw [map_sum, map_sum]; refine Finset.sum_congr rfl fun r₂ _ ↦ ?_
  rw [map_sum, map_sum]; refine Finset.sum_congr rfl fun r₃ _ ↦ ?_
  rw [map_sum, map_sum]
  set A : ℤ := (r₂ : ℤ) + k₂ - r₃
  have hp_eval : ∀ p : ℕ,
      omegaGe (omegaEq
        (laurentMonomial (laurentExp4 ((k₁ : ℤ) - r₂) ((k₂ : ℤ) + r₂ - r₃) (e₃ r₂ r₃) (e₄ r₂ r₃))
          (q ^ (r₂ + r₃) * t ^ (2 * k₁ - 2 * r₂ + p) * y₂ ^ r₂ * y₃ ^ r₃) •
        (((1 : AddMonoidAlgebra (AddMonoidAlgebra R (Fin 4 →₀ ℤ)) (Unit →₀ ℤ)) +
            laurentMonomial1 1 1) * laurentMonomial1 (A - 2 * p) 1))) =
      if (p : ℤ) = ⌈(A : ℚ) / (2 : ℤ)⌉ then
        if r₂ ≤ k₁ ∧ r₃ ≤ r₂ + k₂ ∧ P (r₂, r₃) then
          q ^ (r₂ + r₃) * t ^ (2 * k₁ - 2 * r₂ + p) * y₂ ^ r₂ * y₃ ^ r₃ else 0
      else 0 := fun p ↦ by
    rw [LinearMap.map_smul, one_add_laurentMonomial1_eq_sum_Icc,
      omegaEq_sum_laurentMonomial1_mul_eq_ite_ceil (A := A) (p := (p : ℤ))
        (by decide : (2 : ℤ) ≤ 2)]
    by_cases hp : (p : ℤ) = ⌈(A : ℚ) / (2 : ℤ)⌉
    · rw [ite_eq_left hp, ite_eq_left hp, smul_eq_mul, mul_one, omegaGe_laurentMonomial]
      have hiff := (forall_nonneg_laurentExp4_iff _ _ _ _).trans (hP r₂ r₃)
      by_cases hc : r₂ ≤ k₁ ∧ r₃ ≤ r₂ + k₂ ∧ P (r₂, r₃)
      · rw [ite_eq_left hc, ite_eq_left (hiff.mpr hc)]
      · rw [ite_eq_right hc, ite_eq_right (mt hiff.mp hc)]
    · rw [ite_eq_right hp, ite_eq_right hp, smul_zero, map_zero]
  simp_rw [hp_eval]
  by_cases hc : r₂ ≤ k₁ ∧ r₃ ≤ r₂ + k₂ ∧ P (r₂, r₃)
  · rw [ite_eq_left hc]
    have hr2k1 := hc.1; have hr3 := hc.2.1
    set p₀ : ℕ := (r₂ + k₂ - r₃ + 1) / 2
    have hceil : ⌈(A : ℚ) / (2 : ℤ)⌉ = (p₀ : ℤ) := by
      rw [show A = ((r₂ + k₂ - r₃ : ℕ) : ℤ) by dsimp [A]; omega, Int.cast_natCast]
      exact ceil_nat_div_two (r₂ + k₂ - r₃)
    trans ∑ p ∈ Finset.Iic (k₁ + k₂ + 1),
      if p = p₀ then q ^ (r₂ + r₃) * t ^ (2 * k₁ - 2 * r₂ + p) * y₂ ^ r₂ * y₃ ^ r₃ else 0
    · refine Finset.sum_congr rfl fun p _ ↦ ?_
      by_cases hp : p = p₀
      · subst hp; rw [ite_eq_left hceil.symm, ite_eq_left hc, ite_eq_left rfl]
      · rw [ite_eq_right (fun h ↦ hp (Nat.cast_inj.mp (h.trans hceil))), ite_eq_right hp]
    · have hp₀_mem : p₀ ∈ Finset.Iic (k₁ + k₂ + 1) := by rw [Finset.mem_Iic]; dsimp [p₀]; omega
      rw [Finset.sum_ite_eq', ite_eq_left hp₀_mem,
        show 2 * k₁ - 2 * r₂ + p₀ = 2 * (k₁ - r₂) + p₀ by omega]
  · rw [ite_eq_right hc]; exact Finset.sum_eq_zero fun p _ ↦ by rw [ite_eq_right hc, ite_self]

/-- MacMahon $\Omega_{\ge}\Omega_{\mu=}$ representation of the $(k_1, k_2, k_3)$-coefficient of
`genSeriesThree12`, eliminating the ceiling exponent $p = \lceil (r_2 + k_2 - r_3)/2 \rceil$ via
$(1 + \mu)\mu^{r_2 + k_2 - r_3 - 2p}$ and the region-$12$ inequalities via
$(\lambda_1, \lambda_2, \lambda_3, \lambda_4)$. -/
theorem coeff_genSeriesThree12_eq_omegaGe_omegaEq (y₂ y₃ q t : R) (k₁ k₂ k₃ : ℕ) :
    MvPowerSeries.coeff (exp3 k₁ k₂ k₃) (genSeriesThree12 y₂ y₃ q t) =
      omegaGe (omegaEq
        (∑ r₂ ∈ Finset.Iic (k₁ + k₂ + 1), ∑ r₃ ∈ Finset.Iic (k₁ + k₂ + 1),
          ∑ p ∈ Finset.Iic (k₁ + k₂ + 1),
            laurentMonomial
              (laurentExp4 ((k₁ : ℤ) - r₂) ((k₂ : ℤ) + r₂ - r₃)
                ((r₂ : ℤ) - k₂ - 1) ((k₂ : ℤ) + r₃ - r₂ - 1))
              (q ^ (r₂ + r₃) * t ^ (2 * k₁ - 2 * r₂ + p) * y₂ ^ r₂ * y₃ ^ r₃) •
            (((1 : AddMonoidAlgebra (AddMonoidAlgebra R (Fin 4 →₀ ℤ)) (Unit →₀ ℤ)) +
                laurentMonomial1 1 1) * laurentMonomial1 ((r₂ : ℤ) + k₂ - r₃ - 2 * p) 1))) := by
  rw [omegaGe_omegaEq_ceil_sum y₂ y₃ q t k₁ k₂ (fun r₂ _ ↦ (r₂ : ℤ) - k₂ - 1)
    (fun r₂ r₃ ↦ (k₂ : ℤ) + r₃ - r₂ - 1) (fun r ↦ k₂ < r.1 ∧ r.1 < r.2 + k₂) (fun _ _ ↦ by omega),
    coeff_genSeriesThree12, exp3_apply_zero, exp3_apply_one, exp3_apply_two,
    ← sum_kDyck_ite_eq_sum_box k₁ k₂ k₃ (fun r ↦ k₂ < r.1 ∧ r.1 < r.2 + k₂)]
  refine Finset.sum_congr rfl fun D _ ↦ ?_
  split_ifs with h
  · rw [area_three_eq_redRank, bounce_eq_of_lt_two_min D
      (by rw [Nat.min_eq_right (le_of_lt h.1)]; omega)]
  · rfl

/-- MacMahon $\Omega_{\ge}\Omega_{\mu=}$ representation of the $(k_1, k_2, k_3)$-coefficient of
`genSeriesThree22`, eliminating the ceiling exponent $p = \lceil (r_2 + k_2 - r_3)/2 \rceil$ via
$(1 + \mu)\mu^{r_2 + k_2 - r_3 - 2p}$ and the region-$22$ inequalities via
$(\lambda_1, \lambda_2, \lambda_3, \lambda_4)$. -/
theorem coeff_genSeriesThree22_eq_omegaGe_omegaEq (y₂ y₃ q t : R) (k₁ k₂ k₃ : ℕ) :
    MvPowerSeries.coeff (exp3 k₁ k₂ k₃) (genSeriesThree22 y₂ y₃ q t) =
      omegaGe (omegaEq
        (∑ r₂ ∈ Finset.Iic (k₁ + k₂ + 1), ∑ r₃ ∈ Finset.Iic (k₁ + k₂ + 1),
          ∑ p ∈ Finset.Iic (k₁ + k₂ + 1),
            laurentMonomial
              (laurentExp4 ((k₁ : ℤ) - r₂) ((k₂ : ℤ) + r₂ - r₃)
                ((k₂ : ℤ) - r₂) ((r₂ : ℤ) + r₃ - k₂ - 1))
              (q ^ (r₂ + r₃) * t ^ (2 * k₁ - 2 * r₂ + p) * y₂ ^ r₂ * y₃ ^ r₃) •
            (((1 : AddMonoidAlgebra (AddMonoidAlgebra R (Fin 4 →₀ ℤ)) (Unit →₀ ℤ)) +
                laurentMonomial1 1 1) * laurentMonomial1 ((r₂ : ℤ) + k₂ - r₃ - 2 * p) 1))) := by
  rw [omegaGe_omegaEq_ceil_sum y₂ y₃ q t k₁ k₂ (fun r₂ _ ↦ (k₂ : ℤ) - r₂)
    (fun r₂ r₃ ↦ (r₂ : ℤ) + r₃ - k₂ - 1) (fun r ↦ r.1 ≤ k₂ ∧ k₂ < r.1 + r.2) (fun _ _ ↦ by omega),
    coeff_genSeriesThree22, exp3_apply_zero, exp3_apply_one, exp3_apply_two,
    ← sum_kDyck_ite_eq_sum_box k₁ k₂ k₃ (fun r ↦ r.1 ≤ k₂ ∧ k₂ < r.1 + r.2)]
  refine Finset.sum_congr rfl fun D _ ↦ ?_
  split_ifs with h
  · rw [area_three_eq_redRank, bounce_eq_of_lt_two_min D (by rw [Nat.min_eq_left h.1]; omega)]
  · rfl

end OmegaRepresentations

/-! ### Closed-Form Rational Generating Functions -/

section RationalGeneratingFunctions

private lemma exp3_eta (e : Fin 3 →₀ ℕ) : exp3 (e 0) (e 1) (e 2) = e := by
  ext i; fin_cases i <;> simp

private lemma prod_fin4 {M : Type*} [CommMonoid M] (f : Fin 4 → M) :
    (∏ j : Fin 4, f j) = f 0 * f 1 * f 2 * f 3 := by
  rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_one]
  simp only [mul_assoc]; rfl

private lemma sum_fin4 {M : Type*} [AddCommMonoid M] (f : Fin 4 → M) :
    (∑ j : Fin 4, f j) = f 0 + f 1 + f 2 + f 3 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
  simp only [add_assoc]; rfl

private lemma prod_fin5 {M : Type*} [CommMonoid M] (f : Fin 5 → M) :
    (∏ j : Fin 5, f j) = f 0 * f 1 * f 2 * f 3 * f 4 := by
  rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ,
    Fin.prod_univ_one]
  simp only [mul_assoc]; rfl

private lemma sum_fin5 {M : Type*} [AddCommMonoid M] (f : Fin 5 → M) :
    (∑ j : Fin 5, f j) = f 0 + f 1 + f 2 + f 3 + f 4 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_one]
  simp only [add_assoc]; rfl

private def kDyckSubEquivRedRank (k₁ k₂ k₃ : ℕ) (P : ℕ × ℕ → Prop) :
    { D : KDyckPath ![k₁, k₂, k₃] // P (D.redRank 1, D.redRank 2) } ≃
      { r : ℕ × ℕ // (r.1 ≤ k₁ ∧ r.2 ≤ r.1 + k₂) ∧ P r } where
  toFun D := ⟨(redRankEquiv3 k₁ k₂ k₃ D.1).1, ⟨(redRankEquiv3 k₁ k₂ k₃ D.1).2, by
    rw [redRankEquiv3_apply]; exact D.2⟩⟩
  invFun r := ⟨(redRankEquiv3 k₁ k₂ k₃).symm ⟨r.1, r.2.1⟩, by
    have h := redRankEquiv3_apply k₁ k₂ k₃ ((redRankEquiv3 k₁ k₂ k₃).symm ⟨r.1, r.2.1⟩)
    rw [Equiv.apply_symm_apply] at h; exact h ▸ r.2.2⟩
  left_inv D := Subtype.ext (Equiv.symm_apply_apply (redRankEquiv3 k₁ k₂ k₃) D.1)
  right_inv r := by
    apply Subtype.ext
    change (redRankEquiv3 k₁ k₂ k₃ ((redRankEquiv3 k₁ k₂ k₃).symm ⟨r.1, r.2.1⟩)).1 = r.1
    rw [Equiv.apply_symm_apply]

variable {R : Type*} [CommRing R]

private lemma sum_kDyck_ite_eq_coeff_cone {y₂ y₃ q t : R} (d : ℕ) (m₀ : Fin 3 →₀ ℕ) (w₀ : R)
    (m : Fin d → (Fin 3 →₀ ℕ)) (hm : ∀ j, m j ≠ 0) (w : Fin d → R)
    (k₁ k₂ k₃ : ℕ) (P : ℕ × ℕ → Prop) [DecidablePred P] (Q : (Fin d → ℕ) → Prop)
    (hcone : ∀ n : Fin d → ℕ, m₀ + ∑ j, n j • m j = exp3 k₁ k₂ k₃ ↔ Q n)
    (fwd : ℕ × ℕ → (Fin d → ℕ)) (bwd : (Fin d → ℕ) → ℕ × ℕ)
    (hbij : (∀ r : ℕ × ℕ, (r.1 ≤ k₁ ∧ r.2 ≤ r.1 + k₂) ∧ P r → Q (fwd r) ∧ bwd (fwd r) = r) ∧
      (∀ n : Fin d → ℕ, Q n → (((bwd n).1 ≤ k₁ ∧ (bwd n).2 ≤ (bwd n).1 + k₂) ∧ P (bwd n)) ∧
        ∀ j : Fin d, fwd (bwd n) j = n j))
    (hweight : ∀ D : KDyckPath ![k₁, k₂, k₃], P (D.redRank 1, D.redRank 2) →
      q ^ D.area * t ^ D.bounce * y₂ ^ D.redRank 1 * y₃ ^ D.redRank 2 =
        w₀ * ∏ j : Fin d, (w j) ^ (fwd (D.redRank 1, D.redRank 2) j)) :
    (∑ D : KDyckPath ![k₁, k₂, k₃],
        if P (D.redRank 1, D.redRank 2) then
          q ^ D.area * t ^ D.bounce * y₂ ^ D.redRank 1 * y₃ ^ D.redRank 2 else 0) =
      MvPowerSeries.coeff (exp3 k₁ k₂ k₃)
        ((MvPowerSeries.monomial m₀) w₀ * ∏ j : Fin d, mvInvOneSub (m j) (hm j) (w j)) := by
  rw [coeff_monomial_mul_prod_mvInvOneSub, ← Finset.sum_filter, ← Finset.sum_coe_sort]
  let _ : Fintype { n : Fin d → ℕ // m₀ + ∑ j, n j • m j = exp3 k₁ k₂ k₃ } :=
    fintypeMvSimplicialFiber d m₀ m hm (exp3 k₁ k₂ k₃)
  let eqvFilt :
      { D : KDyckPath ![k₁, k₂, k₃] //
          D ∈ Finset.univ.filter (fun D ↦ P (D.redRank 1, D.redRank 2)) } ≃
        { D : KDyckPath ![k₁, k₂, k₃] // P (D.redRank 1, D.redRank 2) } :=
    Equiv.subtypeEquivRight fun D ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ D))
  let coneEquiv : { r : ℕ × ℕ // (r.1 ≤ k₁ ∧ r.2 ≤ r.1 + k₂) ∧ P r } ≃
      { n : Fin d → ℕ // m₀ + ∑ j, n j • m j = exp3 k₁ k₂ k₃ } :=
    { toFun := fun r ↦ ⟨fwd r.1, (hcone _).mpr (hbij.1 r.1 r.2).1⟩
      invFun := fun n ↦ ⟨bwd n.1, (hbij.2 n.1 ((hcone _).mp n.2)).1⟩
      left_inv := fun r ↦ Subtype.ext (hbij.1 r.1 r.2).2
      right_inv := fun n ↦ Subtype.ext (funext (hbij.2 n.1 ((hcone _).mp n.2)).2) }
  change _ = ∑ n : { n : Fin d → ℕ // m₀ + ∑ j, n j • m j = exp3 k₁ k₂ k₃ },
    w₀ * ∏ j : Fin d, (w j) ^ (n.1 j)
  refine Fintype.sum_equiv (eqvFilt.trans ((kDyckSubEquivRedRank k₁ k₂ k₃ P).trans coneEquiv)) _ _
    fun D ↦ ?_
  have hval : ((kDyckSubEquivRedRank k₁ k₂ k₃ P (eqvFilt D)).1 : ℕ × ℕ) =
      (D.1.redRank 1, D.1.redRank 2) := redRankEquiv3_apply k₁ k₂ k₃ D.1
  change q ^ D.1.area * t ^ D.1.bounce * y₂ ^ D.1.redRank 1 * y₃ ^ D.1.redRank 2 =
    w₀ * ∏ j : Fin d, (w j) ^ (fwd (kDyckSubEquivRedRank k₁ k₂ k₃ P (eqvFilt D)).1 j)
  rw [hval]; exact hweight D.1 (eqvFilt D).2

private lemma sum_parity_cone5 {y₂ y₃ q t : R} {k₁ k₂ k₃ : ℕ} (m₀ : Fin 3 →₀ ℕ)
    (w_even w_odd w_tot : R) (hw : w_even + w_odd = w_tot)
    (m : Fin 5 → (Fin 3 →₀ ℕ)) (hm : ∀ j, m j ≠ 0) (w : Fin 5 → R)
    (P : ℕ × ℕ → Prop) [DecidablePred P]
    (hpar : ∀ u : ℕ, u < 2 → (∑ D : KDyckPath ![k₁, k₂, k₃],
        if P (D.redRank 1, D.redRank 2) ∧ (D.redRank 1 + k₂ - D.redRank 2) % 2 = u then
          q ^ D.area * t ^ D.bounce * y₂ ^ D.redRank 1 * y₃ ^ D.redRank 2 else 0) =
      MvPowerSeries.coeff (exp3 k₁ k₂ k₃) ((MvPowerSeries.monomial m₀)
        (if u = 0 then w_even else w_odd) * ∏ j : Fin 5, mvInvOneSub (m j) (hm j) (w j))) :
    (∑ D : KDyckPath ![k₁, k₂, k₃], if P (D.redRank 1, D.redRank 2) then
        q ^ D.area * t ^ D.bounce * y₂ ^ D.redRank 1 * y₃ ^ D.redRank 2 else 0) =
      MvPowerSeries.coeff (exp3 k₁ k₂ k₃)
        ((MvPowerSeries.monomial m₀) w_tot * mvInvOneSub (m 0) (hm 0) (w 0) *
          mvInvOneSub (m 1) (hm 1) (w 1) * mvInvOneSub (m 2) (hm 2) (w 2) *
          mvInvOneSub (m 3) (hm 3) (w 3) * mvInvOneSub (m 4) (hm 4) (w 4)) := by
  trans (∑ D : KDyckPath ![k₁, k₂, k₃],
      if P (D.redRank 1, D.redRank 2) ∧ (D.redRank 1 + k₂ - D.redRank 2) % 2 = 0 then
        q ^ D.area * t ^ D.bounce * y₂ ^ D.redRank 1 * y₃ ^ D.redRank 2 else 0) +
    (∑ D : KDyckPath ![k₁, k₂, k₃],
      if P (D.redRank 1, D.redRank 2) ∧ (D.redRank 1 + k₂ - D.redRank 2) % 2 = 1 then
        q ^ D.area * t ^ D.bounce * y₂ ^ D.redRank 1 * y₃ ^ D.redRank 2 else 0)
  · rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun D _ ↦ ite_disjoint_split _ _ _ ?_ (by omega) _
    have hm2 : (D.redRank 1 + k₂ - D.redRank 2) % 2 = 0 ∨
        (D.redRank 1 + k₂ - D.redRank 2) % 2 = 1 := by omega
    exact ⟨fun hp ↦ hm2.elim (fun h0 ↦ Or.inl ⟨hp, h0⟩) (fun h1 ↦ Or.inr ⟨hp, h1⟩),
      fun h ↦ h.elim And.left And.left⟩
  · rw [hpar 0 (by decide), hpar 1 (by decide), ← map_add]; congr 1
    rw [prod_fin5, ← add_mul, ← map_add]; simp only [ite_true, one_ne_zero, ite_false, hw]; ring

/-- Closed-form rational generating function for $F_{21}(x_1, x_2, x_3, y_2, y_3, q, t)$ in
`MvPowerSeries (Fin 3) R`. -/
theorem genSeriesThree21_eq_rat (y₂ y₃ q t : R) :
    genSeriesThree21 y₂ y₃ q t =
      mvInvOneSub (exp3 0 1 0) (by simp) t * mvInvOneSub (exp3 0 1 0) (by simp) (q * y₃) *
        mvInvOneSub (exp3 1 0 0) (by simp) (t ^ 2) *
        mvInvOneSub (exp3 1 1 0) (by simp) (q * y₂ * t) *
        mvInvOneSub (exp3 0 0 1) (by simp) 1 := by
  ext e; rw [← exp3_eta e]
  set k₁ := e 0; set k₂ := e 1; set k₃ := e 2
  let m : Fin 5 → (Fin 3 →₀ ℕ) := ![exp3 0 1 0, exp3 0 1 0, exp3 1 0 0, exp3 1 1 0, exp3 0 0 1]
  have hm : ∀ j : Fin 5, m j ≠ 0 := fun j ↦ by fin_cases j <;> simp [m]
  let w : Fin 5 → R := ![t, q * y₃, t ^ 2, q * y₂ * t, 1]
  have hrhs : mvInvOneSub (exp3 0 1 0) (by simp) t * mvInvOneSub (exp3 0 1 0) (by simp) (q * y₃) *
      mvInvOneSub (exp3 1 0 0) (by simp) (t ^ 2) * mvInvOneSub (exp3 1 1 0) (by simp) (q * y₂ * t) *
      mvInvOneSub (exp3 0 0 1) (by simp) 1 =
      (MvPowerSeries.monomial (0 : Fin 3 →₀ ℕ)) (1 : R) *
        ∏ j : Fin 5, mvInvOneSub (m j) (hm j) (w j) := by
    rw [MvPowerSeries.monomial_zero_one, one_mul, prod_fin5]
    simp only [m, w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_assoc]
  rw [hrhs, coeff_genSeriesThree21, exp3_apply_zero, exp3_apply_one, exp3_apply_two]
  exact sum_kDyck_ite_eq_coeff_cone 5 0 1 m hm w k₁ k₂ k₃
    (fun r ↦ r.1 ≤ k₂ ∧ r.1 + r.2 ≤ k₂) (fun n ↦ n 2 + n 3 = k₁ ∧ n 0 + n 1 + n 3 = k₂ ∧ n 4 = k₃)
    (fun n ↦ by
      rw [zero_add, sum_fin5]
      simp only [m, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, nsmul_exp3,
        mul_zero, mul_one, exp3_add, add_zero, zero_add, exp3_eq_iff])
    (fun r ↦ ![k₂ - r.1 - r.2, r.2, k₁ - r.1, r.1, k₃]) (fun n ↦ (n 3, n 1))
    ⟨fun _ _ ↦ ⟨by dsimp; omega, rfl⟩,
      fun _ _ ↦ ⟨by omega, fun j ↦ by fin_cases j <;> dsimp <;> omega⟩⟩
    (fun D hD ↦ by
      obtain ⟨hr1, _⟩ := kDyckPath_redRank_bounds D
      set n₀ := k₂ - D.redRank 1 - D.redRank 2
      set n₁ := D.redRank 2; set n₂ := k₁ - D.redRank 1; set n₃ := D.redRank 1
      rw [prod_fin5, area_three_eq_redRank k₁ k₂ k₃ D,
        show D.bounce = n₀ + 2 * n₂ + n₃ by rw [bounce_eq_of_region21 D hD.1 hD.2]; omega]
      simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        pow_add, pow_mul, mul_pow, one_pow, one_mul]; ring)

/-- Closed-form rational generating function for $F_{22}(x_1, x_2, x_3, y_2, y_3, q, t)$ in
`MvPowerSeries (Fin 3) R`. -/
theorem genSeriesThree22_eq_rat (y₂ y₃ q t : R) :
    genSeriesThree22 y₂ y₃ q t =
      MvPowerSeries.monomial (exp3 1 1 0) (y₃ * y₂ * q ^ 2 * (t + y₃ * q)) *
        mvInvOneSub (exp3 1 0 0) (by simp) (t ^ 2) *
        mvInvOneSub (exp3 0 1 0) (by simp) (q * y₃) *
        mvInvOneSub (exp3 1 1 0) (by simp) (q * y₂ * t) *
        mvInvOneSub (exp3 1 1 0) (by simp) (y₃ ^ 2 * q ^ 3 * y₂) *
        mvInvOneSub (exp3 0 0 1) (by simp) 1 := by
  ext e; rw [← exp3_eta e]
  set k₁ := e 0; set k₂ := e 1; set k₃ := e 2
  let m : Fin 5 → (Fin 3 →₀ ℕ) := ![exp3 1 0 0, exp3 0 1 0, exp3 1 1 0, exp3 1 1 0, exp3 0 0 1]
  have hm : ∀ j : Fin 5, m j ≠ 0 := fun j ↦ by fin_cases j <;> simp [m]
  let w : Fin 5 → R := ![t ^ 2, q * y₃, q * y₂ * t, y₃ ^ 2 * q ^ 3 * y₂, 1]
  rw [coeff_genSeriesThree22, exp3_apply_zero, exp3_apply_one, exp3_apply_two]
  exact sum_parity_cone5 (exp3 1 1 0) (y₃ ^ 2 * y₂ * q ^ 3) (y₃ * y₂ * q ^ 2 * t)
    (y₃ * y₂ * q ^ 2 * (t + y₃ * q)) (by ring) m hm w (fun r ↦ r.1 ≤ k₂ ∧ k₂ < r.1 + r.2)
    fun u hu ↦ sum_kDyck_ite_eq_coeff_cone 5 (exp3 1 1 0) _ m hm w k₁ k₂ k₃
      (fun r ↦ (r.1 ≤ k₂ ∧ k₂ < r.1 + r.2) ∧ (r.1 + k₂ - r.2) % 2 = u)
      (fun n ↦ 1 + n 0 + n 2 + n 3 = k₁ ∧ 1 + n 1 + n 2 + n 3 = k₂ ∧ n 4 = k₃)
      (fun n ↦ by
        rw [sum_fin5]
        simp only [m, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, nsmul_exp3,
          mul_zero, mul_one, exp3_add, add_zero, zero_add, exp3_eq_iff]
        constructor <;> (intro h; omega))
      (fun r ↦ ![k₁ - r.1, k₂ - r.1, (r.1 + k₂ - r.2) / 2, r.1 - 1 - (r.1 + k₂ - r.2) / 2, k₃])
      (fun n ↦ (1 + n 2 + n 3, 2 - u + n 1 + 2 * n 3))
      ⟨fun _ _ ↦ ⟨by dsimp; omega, by ext <;> dsimp <;> omega⟩,
        fun _ _ ↦ ⟨by dsimp; omega, fun j ↦ by fin_cases j <;> dsimp <;> omega⟩⟩
      fun D hD ↦ by
        obtain ⟨hr1, hr2⟩ := kDyckPath_redRank_bounds D; obtain ⟨⟨hD1, hD2⟩, hDu⟩ := hD
        set n₀ := k₁ - D.redRank 1; set n₁ := k₂ - D.redRank 1
        set n₂ := (D.redRank 1 + k₂ - D.redRank 2) / 2; set n₃ := D.redRank 1 - 1 - n₂
        have hb_base := bounce_eq_of_lt_two_min D (by rw [Nat.min_eq_left hD1]; omega)
        have ha_base := area_three_eq_redRank k₁ k₂ k₃ D
        rw [prod_fin5]
        rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl
        · rw [show D.area = 3 + n₁ + n₂ + 3 * n₃ by omega, show D.bounce = 2 * n₀ + n₂ by omega,
            show D.redRank 1 = 1 + n₂ + n₃ by omega, show D.redRank 2 = 2 + n₁ + 2 * n₃ by omega]
          simp only [w, ite_true, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
            pow_add, pow_mul, mul_pow, one_pow]; ring
        · rw [show D.area = 2 + n₁ + n₂ + 3 * n₃ by omega,
            show D.bounce = 2 * n₀ + n₂ + 1 by omega,
            show D.redRank 1 = 1 + n₂ + n₃ by omega, show D.redRank 2 = 1 + n₁ + 2 * n₃ by omega]
          simp only [w, one_ne_zero, ite_false, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val, pow_add, pow_mul, mul_pow, one_pow, pow_one]; ring

/-- Closed-form rational generating function for $F_{12}(x_1, x_2, x_3, y_2, y_3, q, t)$ in
`MvPowerSeries (Fin 3) R`. -/
theorem genSeriesThree12_eq_rat (y₂ y₃ q t : R) :
    genSeriesThree12 y₂ y₃ q t =
      MvPowerSeries.monomial (exp3 2 1 0) (q ^ 4 * y₃ ^ 2 * y₂ ^ 2 * (t + y₃ * q)) *
        mvInvOneSub (exp3 1 0 0) (by simp) (t ^ 2) *
        mvInvOneSub (exp3 1 1 0) (by simp) (q * y₂ * t) *
        mvInvOneSub (exp3 1 0 0) (by simp) (q ^ 2 * y₂ * y₃) *
        mvInvOneSub (exp3 1 1 0) (by simp) (y₃ ^ 2 * q ^ 3 * y₂) *
        mvInvOneSub (exp3 0 0 1) (by simp) 1 := by
  ext e; rw [← exp3_eta e]
  set k₁ := e 0; set k₂ := e 1; set k₃ := e 2
  let m : Fin 5 → (Fin 3 →₀ ℕ) := ![exp3 1 0 0, exp3 1 1 0, exp3 1 0 0, exp3 1 1 0, exp3 0 0 1]
  have hm : ∀ j : Fin 5, m j ≠ 0 := fun j ↦ by fin_cases j <;> simp [m]
  let w : Fin 5 → R := ![t ^ 2, q * y₂ * t, q ^ 2 * y₂ * y₃, y₃ ^ 2 * q ^ 3 * y₂, 1]
  rw [coeff_genSeriesThree12, exp3_apply_zero, exp3_apply_one, exp3_apply_two]
  exact sum_parity_cone5 (exp3 2 1 0) (q ^ 5 * y₃ ^ 3 * y₂ ^ 2) (q ^ 4 * y₃ ^ 2 * y₂ ^ 2 * t)
    (q ^ 4 * y₃ ^ 2 * y₂ ^ 2 * (t + y₃ * q)) (by ring) m hm w
    (fun r ↦ k₂ < r.1 ∧ r.1 < r.2 + k₂) fun u hu ↦
    sum_kDyck_ite_eq_coeff_cone 5 (exp3 2 1 0) _ m hm w k₁ k₂ k₃
      (fun r ↦ (k₂ < r.1 ∧ r.1 < r.2 + k₂) ∧ (r.1 + k₂ - r.2) % 2 = u)
      (fun n ↦ 2 + n 0 + n 1 + n 2 + n 3 = k₁ ∧ 1 + n 1 + n 3 = k₂ ∧ n 4 = k₃)
      (fun n ↦ by
        rw [sum_fin5]
        simp only [m, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, nsmul_exp3,
          mul_zero, mul_one, exp3_add, add_zero, zero_add, exp3_eq_iff]
        constructor <;> (intro h; omega))
      (fun r ↦ ![k₁ - r.1, (r.1 + k₂ - r.2) / 2, r.1 - k₂ - 1, k₂ - 1 - (r.1 + k₂ - r.2) / 2, k₃])
      (fun n ↦ (2 + n 1 + n 2 + n 3, 3 - u + n 2 + 2 * n 3))
      ⟨fun _ _ ↦ ⟨by dsimp; omega, by ext <;> dsimp <;> omega⟩,
        fun _ _ ↦ ⟨by dsimp; omega, fun j ↦ by fin_cases j <;> dsimp <;> omega⟩⟩
      fun D hD ↦ by
        obtain ⟨hr1, hr2⟩ := kDyckPath_redRank_bounds D; obtain ⟨⟨hD1, hD2⟩, hDu⟩ := hD
        set n₀ := k₁ - D.redRank 1; set n₁ := (D.redRank 1 + k₂ - D.redRank 2) / 2
        set n₂ := D.redRank 1 - k₂ - 1; set n₃ := k₂ - 1 - n₁
        have hb_base := bounce_eq_of_lt_two_min D (by rw [Nat.min_eq_right (le_of_lt hD1)]; omega)
        have ha_base := area_three_eq_redRank k₁ k₂ k₃ D
        rw [prod_fin5]
        rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl
        · rw [show D.area = 5 + n₁ + 2 * n₂ + 3 * n₃ by omega, show D.bounce = 2 * n₀ + n₁ by omega,
            show D.redRank 1 = 2 + n₁ + n₂ + n₃ by omega,
            show D.redRank 2 = 3 + n₂ + 2 * n₃ by omega]
          simp only [w, ite_true, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
            pow_add, pow_mul, mul_pow, one_pow]; ring
        · rw [show D.area = 4 + n₁ + 2 * n₂ + 3 * n₃ by omega,
            show D.bounce = 2 * n₀ + n₁ + 1 by omega,
            show D.redRank 1 = 2 + n₁ + n₂ + n₃ by omega,
            show D.redRank 2 = 2 + n₂ + 2 * n₃ by omega]
          simp only [w, one_ne_zero, ite_false, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val, pow_add, pow_mul, mul_pow, one_pow, pow_one]; ring

/-- Closed-form rational generating function for $F_{11}(x_1, x_2, x_3, y_2, y_3, q, t)$ in
`MvPowerSeries (Fin 3) R`. -/
theorem genSeriesThree11_eq_rat (y₂ y₃ q t : R) :
    genSeriesThree11 y₂ y₃ q t =
      (MvPowerSeries.monomial (exp3 1 0 0) (y₂ * q * (t + y₃ * q)) -
          MvPowerSeries.monomial (exp3 2 0 0) (y₂ ^ 2 * y₃ * q ^ 3 * t)) *
        mvInvOneSub (exp3 1 0 0) (by simp) (t ^ 2) *
        mvInvOneSub (exp3 1 0 0) (by simp) (q * y₂ * t) *
        mvInvOneSub (exp3 1 0 0) (by simp) (q ^ 2 * y₂ * y₃) *
        mvInvOneSub (exp3 1 1 0) (by simp) (q * y₂ * t) *
        mvInvOneSub (exp3 0 0 1) (by simp) 1 := by
  set u1 := mvInvOneSub (exp3 1 0 0) (by simp) (t ^ 2)
  set u2 := mvInvOneSub (exp3 1 0 0) (by simp) (q * y₂ * t)
  set u3 := mvInvOneSub (exp3 1 0 0) (by simp) (q ^ 2 * y₂ * y₃)
  set u4 := mvInvOneSub (exp3 1 1 0) (by simp) (q * y₂ * t)
  set u5 := mvInvOneSub (exp3 0 0 1) (by simp) (1 : R)
  have h11 : genSeriesThree11 y₂ y₃ q t =
      MvPowerSeries.monomial (exp3 1 0 0) (q * y₂ * t) * u1 * u2 * u3 * u4 * u5 +
        MvPowerSeries.monomial (exp3 1 0 0) (q ^ 2 * y₂ * y₃) * u1 * u3 * u4 * u5 := by
    ext e; rw [← exp3_eta e]; set k₁ := e 0; set k₂ := e 1; set k₃ := e 2
    let m5 : Fin 5 → Fin 3 →₀ ℕ := ![exp3 1 0 0, exp3 1 0 0, exp3 1 0 0, exp3 1 1 0, exp3 0 0 1]
    have hm5 : ∀ j : Fin 5, m5 j ≠ 0 := fun j ↦ by fin_cases j <;> simp [m5]
    let w5 : Fin 5 → R := ![t ^ 2, q * y₂ * t, q ^ 2 * y₂ * y₃, q * y₂ * t, 1]
    have hpos : (∑ D : KDyckPath ![k₁, k₂, k₃], if D.redRank 2 + k₂ < D.redRank 1 then
          q ^ D.area * t ^ D.bounce * y₂ ^ D.redRank 1 * y₃ ^ D.redRank 2 else 0) =
        MvPowerSeries.coeff (exp3 k₁ k₂ k₃)
          (MvPowerSeries.monomial (exp3 1 0 0) (q * y₂ * t) * u1 * u2 * u3 * u4 * u5) := by
      have hr : MvPowerSeries.monomial (exp3 1 0 0) (q * y₂ * t) * u1 * u2 * u3 * u4 * u5 =
          (MvPowerSeries.monomial (exp3 1 0 0)) (q * y₂ * t) *
            ∏ j : Fin 5, mvInvOneSub (m5 j) (hm5 j) (w5 j) := by
        rw [prod_fin5]; simp only [u1, u2, u3, u4, u5, m5, w5, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, mul_assoc]
      rw [hr]; exact sum_kDyck_ite_eq_coeff_cone 5 (exp3 1 0 0) (q * y₂ * t) m5 hm5 w5 k₁ k₂ k₃
        (fun r ↦ r.2 + k₂ < r.1) (fun n ↦ 1 + n 0 + n 1 + n 2 + n 3 = k₁ ∧ n 3 = k₂ ∧ n 4 = k₃)
        (fun n ↦ by
          rw [sum_fin5]; simp only [m5, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
            nsmul_exp3, mul_zero, mul_one, exp3_add, add_zero, zero_add, exp3_eq_iff]
          constructor <;> (intro h; omega))
        (fun r ↦ ![k₁ - r.1, r.1 - k₂ - r.2 - 1, r.2, k₂, k₃]) (fun n ↦ (1 + n 1 + n 2 + n 3, n 2))
        ⟨fun _ _ ↦ ⟨by dsimp; omega, by ext <;> dsimp; omega⟩,
          fun _ _ ↦ ⟨by dsimp; omega, fun j ↦ by fin_cases j <;> dsimp <;> omega⟩⟩
        fun D hD ↦ by
          obtain ⟨hr1, _⟩ := kDyckPath_redRank_bounds D
          set n₀ := k₁ - D.redRank 1; set n₁ := D.redRank 1 - k₂ - D.redRank 2 - 1
          set n₂ := D.redRank 2
          rw [prod_fin5, show D.area = 1 + n₁ + 2 * n₂ + k₂ by rw [area_three_eq_redRank]; omega,
            show D.bounce = 1 + 2 * n₀ + n₁ + k₂ by
              rw [bounce_eq_of_region11 D (by omega) (by omega)]; omega,
            show D.redRank 1 = 1 + n₁ + n₂ + k₂ by omega]
          simp only [w5, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
            pow_add, pow_mul, mul_pow, one_pow, pow_one]; ring
    let m4 : Fin 4 → Fin 3 →₀ ℕ := ![exp3 1 0 0, exp3 1 0 0, exp3 1 1 0, exp3 0 0 1]
    have hm4 : ∀ j : Fin 4, m4 j ≠ 0 := fun j ↦ by fin_cases j <;> simp [m4]
    let w4 : Fin 4 → R := ![t ^ 2, q ^ 2 * y₂ * y₃, q * y₂ * t, 1]
    have heq : (∑ D : KDyckPath ![k₁, k₂, k₃],
          if k₂ < D.redRank 1 ∧ D.redRank 2 + k₂ = D.redRank 1 then
            q ^ D.area * t ^ D.bounce * y₂ ^ D.redRank 1 * y₃ ^ D.redRank 2 else 0) =
        MvPowerSeries.coeff (exp3 k₁ k₂ k₃)
          (MvPowerSeries.monomial (exp3 1 0 0) (q ^ 2 * y₂ * y₃) * u1 * u3 * u4 * u5) := by
      have hr : MvPowerSeries.monomial (exp3 1 0 0) (q ^ 2 * y₂ * y₃) * u1 * u3 * u4 * u5 =
          (MvPowerSeries.monomial (exp3 1 0 0)) (q ^ 2 * y₂ * y₃) *
            ∏ j : Fin 4, mvInvOneSub (m4 j) (hm4 j) (w4 j) := by
        rw [prod_fin4]; simp only [u1, u3, u4, u5, m4, w4, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, mul_assoc]
      rw [hr]; exact sum_kDyck_ite_eq_coeff_cone 4 (exp3 1 0 0) (q ^ 2 * y₂ * y₃) m4 hm4 w4 k₁ k₂ k₃
        (fun r ↦ k₂ < r.1 ∧ r.2 + k₂ = r.1)
        (fun n ↦ 1 + n 0 + n 1 + n 2 = k₁ ∧ n 2 = k₂ ∧ n 3 = k₃)
        (fun n ↦ by
          rw [sum_fin4]; simp only [m4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
            nsmul_exp3, mul_zero, mul_one, exp3_add, add_zero, zero_add, exp3_eq_iff]
          constructor <;> (intro h; omega))
        (fun r ↦ ![k₁ - r.1, r.2 - 1, k₂, k₃]) (fun n ↦ (1 + n 1 + n 2, 1 + n 1))
        ⟨fun _ _ ↦ ⟨by dsimp; omega, by ext <;> dsimp <;> omega⟩,
          fun _ _ ↦ ⟨by dsimp; omega, fun j ↦ by fin_cases j <;> dsimp <;> omega⟩⟩
        fun D hD ↦ by
          obtain ⟨hr1, _⟩ := kDyckPath_redRank_bounds D
          set n₀ := k₁ - D.redRank 1; set n₁ := D.redRank 2 - 1
          rw [prod_fin4, show D.area = 2 + 2 * n₁ + k₂ by rw [area_three_eq_redRank]; omega,
            show D.bounce = 2 * n₀ + k₂ by rw [bounce_eq_of_region11 D hD.1 (le_of_eq hD.2)]; omega,
            show D.redRank 1 = 1 + n₁ + k₂ by omega, show D.redRank 2 = 1 + n₁ by omega]
          simp only [w4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
            pow_add, pow_mul, mul_pow, one_pow]; ring
    rw [map_add, ← hpos, ← heq, coeff_genSeriesThree11, exp3_apply_zero, exp3_apply_one,
      exp3_apply_two, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun D _ ↦ ite_disjoint_split _ _ _ (by omega) (by omega) _
  have hunit : (1 - MvPowerSeries.monomial (exp3 1 0 0) (q * y₂ * t)) * u2 = 1 :=
    mul_mvInvOneSub (exp3 1 0 0) (by simp) (q * y₂ * t)
  have hnum : MvPowerSeries.monomial (exp3 1 0 0) (q * y₂ * t) +
        MvPowerSeries.monomial (exp3 1 0 0) (q ^ 2 * y₂ * y₃) *
          (1 - MvPowerSeries.monomial (exp3 1 0 0) (q * y₂ * t)) =
      MvPowerSeries.monomial (exp3 1 0 0) (y₂ * q * (t + y₃ * q)) -
        MvPowerSeries.monomial (exp3 2 0 0) (y₂ ^ 2 * y₃ * q ^ 3 * t) := by
    rw [mul_sub, mul_one, MvPowerSeries.monomial_mul_monomial, exp3_add, ← add_sub_assoc,
      ← map_add]; congr 1 <;> (congr 1; ring)
  calc
    genSeriesThree11 y₂ y₃ q t
      = MvPowerSeries.monomial (exp3 1 0 0) (q * y₂ * t) * u1 * u2 * u3 * u4 * u5 +
          MvPowerSeries.monomial (exp3 1 0 0) (q ^ 2 * y₂ * y₃) *
            ((1 - MvPowerSeries.monomial (exp3 1 0 0) (q * y₂ * t)) * u2) *
            u1 * u3 * u4 * u5 := by rw [h11, hunit, mul_one]
    _ = (MvPowerSeries.monomial (exp3 1 0 0) (q * y₂ * t) +
          MvPowerSeries.monomial (exp3 1 0 0) (q ^ 2 * y₂ * y₃) *
            (1 - MvPowerSeries.monomial (exp3 1 0 0) (q * y₂ * t))) *
          u1 * u2 * u3 * u4 * u5 := by ring
    _ = _ := by rw [hnum]

end RationalGeneratingFunctions

/-! ### Specialized Generating Function and $q,t$-Symmetry of $C_{(k_1, k_2, k_3)}(q, t)$ -/

section SymmetryMainTheorems

section CommRing

variable {R : Type*} [CommRing R]

/-- Factored rational form of $F(x_1, x_2, x_3, 1, 1, q, t)$ in `MvPowerSeries (Fin 3) R` with
numerator $(1 - q t^2 x_1 x_2)(1 - q^2 t x_1 x_2)$. -/
theorem genSeriesThree_one_one_eq_factored (q t : R) :
    genSeriesThree (1 : R) 1 q t =
      (1 - MvPowerSeries.monomial (exp3 1 1 0) (q * t ^ 2)) *
        (1 - MvPowerSeries.monomial (exp3 1 1 0) (q ^ 2 * t)) *
        mvInvOneSub (exp3 0 1 0) (by simp) q * mvInvOneSub (exp3 0 1 0) (by simp) t *
        mvInvOneSub (exp3 1 0 0) (by simp) (q * t) * mvInvOneSub (exp3 1 0 0) (by simp) (t ^ 2) *
        mvInvOneSub (exp3 1 0 0) (by simp) (q ^ 2) * mvInvOneSub (exp3 1 1 0) (by simp) (q * t) *
        mvInvOneSub (exp3 0 0 1) (by simp) 1 := by
  rw [genSeriesThree_eq_sum_parts, genSeriesThree11_eq_rat, genSeriesThree12_eq_rat,
    genSeriesThree21_eq_rat, genSeriesThree22_eq_rat]; simp only [one_pow, one_mul, mul_one]
  set d1 := 1 - MvPowerSeries.monomial (exp3 0 1 0) q
  set d2 := 1 - MvPowerSeries.monomial (exp3 0 1 0) t
  set d3 := 1 - MvPowerSeries.monomial (exp3 1 0 0) (q * t)
  set d4 := 1 - MvPowerSeries.monomial (exp3 1 0 0) (t ^ 2)
  set d5 := 1 - MvPowerSeries.monomial (exp3 1 0 0) (q ^ 2)
  set d6 := 1 - MvPowerSeries.monomial (exp3 1 1 0) (q * t)
  set d7 := 1 - MvPowerSeries.monomial (exp3 1 1 0) (q ^ 3)
  set d8 := 1 - MvPowerSeries.monomial (exp3 0 0 1) (1 : R)
  let D := d1 * d2 * d3 * d4 * d5 * d6 * d7 * d8
  have hD : IsUnit D := (((((((isUnit_one_sub_mvMonomial (by simp) q).mul
    (isUnit_one_sub_mvMonomial (by simp) t)).mul (isUnit_one_sub_mvMonomial (by simp) (q * t))).mul
    (isUnit_one_sub_mvMonomial (by simp) (t ^ 2))).mul
    (isUnit_one_sub_mvMonomial (by simp) (q ^ 2))).mul
    (isUnit_one_sub_mvMonomial (by simp) (q * t))).mul
    (isUnit_one_sub_mvMonomial (by simp) (q ^ 3))).mul (isUnit_one_sub_mvMonomial (by simp) 1)
  refine hD.mul_left_inj.mp ?_
  set u1 := mvInvOneSub (exp3 0 1 0) (by simp) q; set u2 := mvInvOneSub (exp3 0 1 0) (by simp) t
  set u3 := mvInvOneSub (exp3 1 0 0) (by simp) (q * t)
  set u4 := mvInvOneSub (exp3 1 0 0) (by simp) (t ^ 2)
  set u5 := mvInvOneSub (exp3 1 0 0) (by simp) (q ^ 2)
  set u6 := mvInvOneSub (exp3 1 1 0) (by simp) (q * t)
  set u7 := mvInvOneSub (exp3 1 1 0) (by simp) (q ^ 3)
  set u8 := mvInvOneSub (exp3 0 0 1) (by simp) (1 : R)
  have hu1 : u1 * d1 = 1 := mvInvOneSub_mul _ _ _; have hu2 : u2 * d2 = 1 := mvInvOneSub_mul _ _ _
  have hu3 : u3 * d3 = 1 := mvInvOneSub_mul _ _ _; have hu4 : u4 * d4 = 1 := mvInvOneSub_mul _ _ _
  have hu5 : u5 * d5 = 1 := mvInvOneSub_mul _ _ _; have hu6 : u6 * d6 = 1 := mvInvOneSub_mul _ _ _
  have hu7 : u7 * d7 = 1 := mvInvOneSub_mul _ _ _; have hu8 : u8 * d8 = 1 := mvInvOneSub_mul _ _ _
  set n11 := MvPowerSeries.monomial (exp3 1 0 0) (q * (t + q)) -
    MvPowerSeries.monomial (exp3 2 0 0) (q ^ 3 * t)
  set n12 := MvPowerSeries.monomial (exp3 2 1 0) (q ^ 4 * (t + q))
  set n22 := MvPowerSeries.monomial (exp3 1 1 0) (q ^ 2 * (t + q))
  set nrhs := (1 - MvPowerSeries.monomial (exp3 1 1 0) (q * t ^ 2)) *
    (1 - MvPowerSeries.monomial (exp3 1 1 0) (q ^ 2 * t))
  have h11 : n11 * u4 * u3 * u5 * u6 * u8 * D = n11 * d1 * d2 * d7 * (u4 * d4) * (u3 * d3) *
      (u5 * d5) * (u6 * d6) * (u8 * d8) := by dsimp [D]; ring
  have h12 : n12 * u4 * u6 * u5 * u7 * u8 * D = n12 * d1 * d2 * d3 * (u4 * d4) * (u5 * d5) *
      (u6 * d6) * (u7 * d7) * (u8 * d8) := by dsimp [D]; ring
  have h21 : u2 * u1 * u4 * u6 * u8 * D = d3 * d5 * d7 * (u1 * d1) * (u2 * d2) * (u4 * d4) *
      (u6 * d6) * (u8 * d8) := by dsimp [D]; ring
  have h22 : n22 * u4 * u1 * u6 * u7 * u8 * D = n22 * d2 * d3 * d5 * (u1 * d1) * (u4 * d4) *
      (u6 * d6) * (u7 * d7) * (u8 * d8) := by dsimp [D]; ring
  have hr : nrhs * u1 * u2 * u3 * u4 * u5 * u6 * u8 * D = nrhs * d7 * (u1 * d1) * (u2 * d2) *
      (u3 * d3) * (u4 * d4) * (u5 * d5) * (u6 * d6) * (u8 * d8) := by dsimp [D]; ring
  rw [add_mul, add_mul, add_mul, h11, h12, h21, h22, hr, hu1, hu2, hu3, hu4, hu5, hu6, hu7, hu8]
  simp only [n11, n12, n22, nrhs, d1, d2, d3, d5, d7,
    mvMonomial_exp3_eq, map_add, map_mul, map_pow, pow_zero, pow_one, mul_one]; ring

private lemma mvInvOneSub_add_monomial_mul_eq (a b : R) :
    mvInvOneSub (exp3 1 0 0) (by simp) (b ^ 2) +
        MvPowerSeries.monomial (exp3 0 1 0) a * mvInvOneSub (exp3 0 1 0) (by simp) a =
      (1 - MvPowerSeries.monomial (exp3 1 1 0) (a * b ^ 2)) *
        mvInvOneSub (exp3 1 0 0) (by simp) (b ^ 2) * mvInvOneSub (exp3 0 1 0) (by simp) a := by
  set d1 := 1 - MvPowerSeries.monomial (exp3 1 0 0) (b ^ 2)
  set d2 := 1 - MvPowerSeries.monomial (exp3 0 1 0) a
  have hd : IsUnit (d1 * d2) :=
    (isUnit_one_sub_mvMonomial (by simp) (b ^ 2)).mul (isUnit_one_sub_mvMonomial (by simp) a)
  refine hd.mul_left_inj.mp ?_
  set u1 := mvInvOneSub (exp3 1 0 0) (by simp) (b ^ 2)
  set u2 := mvInvOneSub (exp3 0 1 0) (by simp) a
  have hu1 : u1 * d1 = 1 := mvInvOneSub_mul _ _ _; have hu2 : u2 * d2 = 1 := mvInvOneSub_mul _ _ _
  have hl : (u1 + MvPowerSeries.monomial (exp3 0 1 0) a * u2) * (d1 * d2) =
      d2 * (u1 * d1) + MvPowerSeries.monomial (exp3 0 1 0) a * d1 * (u2 * d2) := by ring
  have hr : (1 - MvPowerSeries.monomial (exp3 1 1 0) (a * b ^ 2)) * u1 * u2 * (d1 * d2) =
      (1 - MvPowerSeries.monomial (exp3 1 1 0) (a * b ^ 2)) * (u1 * d1) * (u2 * d2) := by ring
  rw [hl, hr, hu1, hu2]
  simp only [d1, d2, mvMonomial_exp3_eq, map_mul, map_pow, pow_zero, pow_one, mul_one]; ring

/-- Symmetric rational product formula for $F(x_1, x_2, x_3, 1, 1, q, t)$ in
`MvPowerSeries (Fin 3) R`, making invariance under exchanging $q$ and $t$ manifest. -/
theorem genSeriesThree_one_one_eq_symm_prod (q t : R) :
    genSeriesThree (1 : R) 1 q t =
      mvInvOneSub (exp3 1 0 0) (by simp) (q * t) *
        mvInvOneSub (exp3 1 1 0) (by simp) (q * t) * mvInvOneSub (exp3 0 0 1) (by simp) 1 *
        (mvInvOneSub (exp3 1 0 0) (by simp) (t ^ 2) +
          MvPowerSeries.monomial (exp3 0 1 0) q * mvInvOneSub (exp3 0 1 0) (by simp) q) *
        (mvInvOneSub (exp3 1 0 0) (by simp) (q ^ 2) +
          MvPowerSeries.monomial (exp3 0 1 0) t * mvInvOneSub (exp3 0 1 0) (by simp) t) := by
  rw [genSeriesThree_one_one_eq_factored, mvInvOneSub_add_monomial_mul_eq q t,
    mvInvOneSub_add_monomial_mul_eq t q, show t * q ^ 2 = q ^ 2 * t by ring]; ring

/-- The specialized three-variable generating series $F(x_1, x_2, x_3, 1, 1, q, t)$ is symmetric
in $q$ and $t$. -/
theorem genSeriesThree_one_one_symm (q t : R) :
    genSeriesThree (1 : R) 1 q t = genSeriesThree 1 1 t q := by
  rw [genSeriesThree_one_one_eq_symm_prod q t, genSeriesThree_one_one_eq_symm_prod t q,
    mul_comm t q]; ring

end CommRing

/-- For any triple $(k_1, k_2, k_3) \in \mathbb{N}^3$ and any commutative semiring $R$, the
generalized $q,t$-Catalan polynomial $C_{(k_1, k_2, k_3)}(q, t)$ is symmetric in $q$ and $t$. -/
theorem qtCatalanVec_three_symm {R : Type*} [CommSemiring R] (k₁ k₂ k₃ : ℕ) (q t : R) :
    qtCatalanVec ![k₁, k₂, k₃] q t = qtCatalanVec ![k₁, k₂, k₃] t q := by
  apply qtCatalanVec_symm_of_poly
  rw [← coeff_genSeriesThree_one_one, ← coeff_genSeriesThree_one_one, genSeriesThree_one_one_symm]

/-- For any length-$3$ vector $k : \mathrm{Fin}\,3 \to \mathbb{N}$ and any commutative semiring $R$,
the generalized $q,t$-Catalan polynomial $C_{\vec{k}}(q, t)$ is symmetric in $q$ and $t$. -/
theorem qtCatalanVec_fin3_symm {R : Type*} [CommSemiring R] (k : Fin 3 → ℕ) (q t : R) :
    qtCatalanVec k q t = qtCatalanVec k t q := by
  have hk : k = ![k 0, k 1, k 2] := by ext i; fin_cases i <;> rfl
  rw [hk]; exact qtCatalanVec_three_symm (k 0) (k 1) (k 2) q t

/-- For any $k \in \mathbb{N}$ and any commutative semiring $R$, the uniform length-$3$
generalized $q,t$-Catalan polynomial $C_{k^3}(q, t)$ is symmetric in $q$ and $t$. -/
theorem qtCatalanUnif_three_symm {R : Type*} [CommSemiring R] (k : ℕ) (q t : R) :
    qtCatalanUnif 3 k q t = qtCatalanUnif 3 k t q := by
  rw [qtCatalanUnif_def, qtCatalanUnif_def]; exact qtCatalanVec_fin3_symm (fun _ ↦ k) q t

/-- For any integer partition $\lambda$ of length $3$ (`lam.parts.card = 3`) and any commutative
semiring $R$, the partition-indexed generalized $q,t$-Catalan polynomial $C_\lambda(q, t)$ is
symmetric in $q$ and $t$. -/
theorem qtCatalanPartition_symm_of_card_three {N : ℕ} (lam : Nat.Partition N)
    (hlam : lam.parts.card = 3) {R : Type*} [CommSemiring R] (q t : R) :
    qtCatalanPartition lam q t = qtCatalanPartition lam t q := by
  rw [qtCatalanPartition_def, qtCatalanPartition_def]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hlen : 3 = c.1.length := ((composition_length_eq_parts_card c.2).trans hlam).symm
  rw [← qtCatalanVec_congr_finCongr hlen c.1.blocksFun q t,
    ← qtCatalanVec_congr_finCongr hlen c.1.blocksFun t q]
  exact qtCatalanVec_fin3_symm (c.1.blocksFun ∘ finCongr hlen) q t

end SymmetryMainTheorems

end Papers.arxiv_2104_04338

end
