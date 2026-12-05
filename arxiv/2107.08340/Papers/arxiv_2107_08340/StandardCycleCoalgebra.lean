module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge Guccione, Juan José Guccione,
   Christian Valqui, "Cocommutative q-cycle coalgebra structures on the dual of the truncated
   polynomial algebra", arXiv:2107.08340 (v1), https://arxiv.org/abs/2107.08340. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2107_08340.StandardCycleTheorem
public import Papers.arxiv_2107_08340.TruncatedPolySolutions

/-!
# Standard Cycle Coalgebras `SCC(f)` and Existence for Prescribed Parameters

Following Section 3 (lines 678–691) of Guccione, Guccione, and Valqui (`arXiv:2107.08340v1`),
this module packages the standard cycle-coalgebra structure constants `sccCoeff f v₀` into a
coalgebra morphism `sccCoalgHom n f v₀ : TruncPolyDual K n ⊗[K] TruncPolyDual K n →ₗc[K]
TruncPolyDual K n` (representing `SCC(f)`), verifies regularity and the cycle-coalgebra axiom
from the polynomial braid theorem, proves the existence theorem for prescribed parameters
`{p_v}_{v₀ ≤ v < n}` with `p_{v₀} = 1`, and establishes sharp coefficient-truncation congruence
lemmas for `sccSmallG`, `sccGSeq`, `sccCoeff`, and `sccCoalgHom`.

## Main declarations

* `Papers.arxiv_2107_08340.sccCoeff_zero_right`, `Papers.arxiv_2107_08340.sccCoeff_add`,
  `Papers.arxiv_2107_08340.sccCoeff_one_zero_one`,
  `Papers.arxiv_2107_08340.sccCoeff_zero_left`: counit, comultiplicativity, and boundary
  identities for `sccCoeff f v₀`.
* `Papers.arxiv_2107_08340.sccCoalgHom`, `Papers.arxiv_2107_08340.structCoeff_sccCoalgHom`,
  `Papers.arxiv_2107_08340.isRegularQMagmaCoalgebra_sccCoalgHom`,
  `Papers.arxiv_2107_08340.ternarySumLHS_sccCoeff_eq_braidSumR`,
  `Papers.arxiv_2107_08340.isCycleCoalgebra_sccCoalgHom`,
  `Papers.arxiv_2107_08340.structCoeff_sccCoalgHom_one_one`: the standard cycle coalgebra
  `SCC(f)` on `TruncPolyDual K n`.
* `Papers.arxiv_2107_08340.sccParamPoly`, `Papers.arxiv_2107_08340.coeff_sccParamPoly`,
  `Papers.arxiv_2107_08340.isStandardParamSeries_sccParamPoly`,
  `Papers.arxiv_2107_08340.exists_cycleCoalgebra_of_params`: polynomial parameter series
  `1 + ∑_{v=v₀}^{n-1} p_v X^v` and existence of a cycle coalgebra with prescribed `(1, v, 1)`
  structure constants.
* `Papers.arxiv_2107_08340.coeff_sccSmallG_congr`,
  `Papers.arxiv_2107_08340.coeff_sccGSeq_congr`,
  `Papers.arxiv_2107_08340.sccCoeff_congr_of_coeff_eq`,
  `Papers.arxiv_2107_08340.sccCoalgHom_congr_of_coeff_eq`,
  `Papers.arxiv_2107_08340.sccCoalgHom_one_congr_of_coeff_eq`,
  `Papers.arxiv_2107_08340.sccCoalgHom_eq_sccParamPoly`: sharp truncation congruence API.
* `Papers.arxiv_2107_08340.isCycleCoalgebra_sccCoalgHom_one_add_X_pow`: non-vacuity witness
  for `f = 1 + X^{v₀}`.

## Source correspondence

* `main.tex` (`arXiv:2107.08340v1`, Section 3, lines 678–691):
  * `` (Corollary 3.3):
    `Papers.arxiv_2107_08340.sccParamPoly`,
    `Papers.arxiv_2107_08340.isStandardParamSeries_sccParamPoly`,
    `Papers.arxiv_2107_08340.exists_cycleCoalgebra_of_params`.
  * `` (Definition 3.4):
    `Papers.arxiv_2107_08340.sccCoalgHom`,
    `Papers.arxiv_2107_08340.isCycleCoalgebra_sccCoalgHom`,
    `Papers.arxiv_2107_08340.structCoeff_sccCoalgHom_one_one`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2107_08340

open PowerSeries
open scoped TensorProduct Coalgebra

/-! ### 1. Comultiplicativity and Boundary Identities for `sccCoeff` -/

section SccCoeffAlgebra

variable {K : Type*} [Field K]

/-- Counit identity `\mathfrak{p}_{ij}^0 = \delta_{0, i + j}` for `sccCoeff f v₀`. -/
theorem sccCoeff_zero_right (f : PowerSeries K) (v₀ i j : ℕ) :
    sccCoeff f v₀ i j 0 = if i + j = 0 then 1 else 0 :=
  sccCoeff_zero f v₀ i j

/-- Comultiplicative Cauchy convolution identity for `sccCoeff f v₀` in the output degree
`l + h`. -/
theorem sccCoeff_add (f : PowerSeries K) (v₀ i j l h : ℕ) :
    sccCoeff f v₀ i j (l + h) =
      ∑ ab ∈ Finset.antidiagonal i, ∑ cd ∈ Finset.antidiagonal j,
        sccCoeff f v₀ ab.1 cd.1 l * sccCoeff f v₀ ab.2 cd.2 h := by
  rw [sccCoeff_eq_bivarCoeff_pow, pow_add, ← coeff_bivarYCoeff, bivarYCoeff_mul, map_sum]
  simp_rw [coeff_mul, coeff_bivarYCoeff, ← sccCoeff_eq_bivarCoeff_pow]
  exact Finset.sum_comm

/-- Normalization `\mathfrak{p}_{10}^1 = 1` for `sccCoeff f v₀`. -/
theorem sccCoeff_one_zero_one (f : PowerSeries K) (v₀ : ℕ) :
    sccCoeff f v₀ 1 0 1 = 1 := by
  simp

/-- Vanishing `\mathfrak{p}_{0j}^1 = 0` in characteristic zero for all `j`. -/
theorem sccCoeff_zero_left [CharZero K] (f : PowerSeries K) (v₀ j : ℕ) :
    sccCoeff f v₀ 0 j 1 = 0 := by
  rw [sccCoeff_one, bivarCoeff_zero_sccBigG]

end SccCoeffAlgebra

/-! ### 2. The Standard Cycle Coalgebra `SCC(f)` -/

section StandardCycleCoalgebraDef

variable {K : Type*} [Field K] [CharZero K]

/-- The standard cycle coalgebra morphism `SCC(f)` on `TruncPolyDual K n`, defined via the
structure constants `sccCoeff f v₀`. -/
def sccCoalgHom (n : ℕ) (f : PowerSeries K) (v₀ : ℕ) :
    TruncPolyDual K n ⊗[K] TruncPolyDual K n →ₗc[K] TruncPolyDual K n :=
  coalgHomOfStructCoeff n (sccCoeff f v₀)
    (fun i _ j _ ↦ sccCoeff_zero_right f v₀ i j)
    (fun i hi j _ l _ h _ ↦ by
      rw [← sccCoeff_add]
      split_ifs with hlt
      · rfl
      · exact (sccCoeff_eq_zero_of_lt f v₀ (by omega)).symm)

/-- Underlying linear map of `sccCoalgHom n f v₀`. -/
theorem sccCoalgHom_toLinearMap (n : ℕ) (f : PowerSeries K) (v₀ : ℕ) :
    (sccCoalgHom n f v₀).toLinearMap = linearMapOfStructCoeff n (sccCoeff f v₀) :=
  coalgHomOfStructCoeff_toLinearMap n (sccCoeff f v₀) _ _

/-- Structure constants of `sccCoalgHom n f v₀` on basis indices `< n`. -/
@[grind =] theorem structCoeff_sccCoalgHom (n : ℕ) (f : PowerSeries K) (v₀ : ℕ)
    {i j k : ℕ} (hi : i < n) (hj : j < n) (hk : k < n) :
    structCoeff (sccCoalgHom n f v₀).toLinearMap i j k = sccCoeff f v₀ i j k :=
  structCoeff_coalgHomOfStructCoeff n (sccCoeff f v₀) _ _ hi hj hk

/-- `simp`-normal form of `structCoeff_sccCoalgHom` using the linear-map coercion. -/
@[simp] theorem structCoeff_coe_sccCoalgHom (n : ℕ) (f : PowerSeries K) (v₀ : ℕ)
    {i j k : ℕ} (hi : i < n) (hj : j < n) (hk : k < n) :
    structCoeff (↑(sccCoalgHom n f v₀) :
      TruncPolyDual K n ⊗[K] TruncPolyDual K n →ₗ[K] TruncPolyDual K n) i j k =
      sccCoeff f v₀ i j k :=
  structCoeff_sccCoalgHom n f v₀ hi hj hk

/-- Regularity of `sccCoalgHom n f v₀` as a self-paired `q`-magma coalgebra for `n ≥ 2`. -/
theorem isRegularQMagmaCoalgebra_sccCoalgHom {n : ℕ} (hn : 2 ≤ n)
    (f : PowerSeries K) (v₀ : ℕ) :
    IsRegularQMagmaCoalgebra (sccCoalgHom n f v₀) (sccCoalgHom n f v₀) := by
  rw [isRegularQMagmaCoalgebra_iff_structCoeff _ _ hn,
    structCoeff_sccCoalgHom n f v₀ (by omega) (by omega) (by omega), sccCoeff_one_zero_one]
  exact ⟨one_ne_zero, one_ne_zero⟩

/-- Identification of the `m = 1` ternary structure-constant sum of `sccCoalgHom n f v₀` with
the cubic braid sum `braidSumR (sccCoeff f v₀) i j k` for `i, j, k < n`. -/
theorem ternarySumLHS_sccCoeff_eq_braidSumR {n : ℕ} (hn : 2 ≤ n)
    (f : PowerSeries K) (v₀ : ℕ) {i j k : ℕ} (hi : i < n) (hj : j < n) (hk : k < n) :
    ternarySumLHS (structCoeff (sccCoalgHom n f v₀).toLinearMap)
        (structCoeff (sccCoalgHom n f v₀).toLinearMap)
        (structCoeff (sccCoalgHom n f v₀).toLinearMap) i j k 1 =
      braidSumR (sccCoeff f v₀) i j k := by
  rw [ternarySumLHS_def, braidSumR_def]
  refine Finset.sum_congr rfl fun ab hab ↦ Finset.sum_congr rfl fun h hh ↦
    Finset.sum_congr rfl fun l hl ↦ ?_
  have hab' := Finset.mem_antidiagonal.mp hab
  have hh' := Finset.mem_range.mp hh
  have hl' := Finset.mem_range.mp hl
  rw [structCoeff_sccCoalgHom n f v₀ hi (by omega) (by omega),
    structCoeff_sccCoalgHom n f v₀ hk (by omega) (by omega),
    structCoeff_sccCoalgHom n f v₀ (by omega) (by omega) (by omega)]

/-- For any `n ≥ 2` and standard parameter series `f` of degree `v₀`, `sccCoalgHom n f v₀` is a
cycle coalgebra on `TruncPolyDual K n`. -/
theorem isCycleCoalgebra_sccCoalgHom {n : ℕ} (hn : 2 ≤ n)
    {f : PowerSeries K} {v₀ : ℕ} (hf : IsStandardParamSeries f v₀) :
    IsCycleCoalgebra (sccCoalgHom n f v₀) := by
  have h101 : structCoeff (sccCoalgHom n f v₀).toLinearMap 1 0 1 ≠ 0 := by
    rw [structCoeff_sccCoalgHom n f v₀ (by omega) (by omega) (by omega), sccCoeff_one_zero_one]
    exact one_ne_zero
  rw [isCycleCoalgebra_iff_structCoeff_one hn h101]
  intro i hi j hj k hk
  rw [ternarySumLHS_sccCoeff_eq_braidSumR hn f v₀ hi hj hk,
    ternarySumRHS_eq_ternarySumLHS,
    ternarySumLHS_sccCoeff_eq_braidSumR hn f v₀ hi hk hj]
  exact braidSumR_sccCoeff_symm hf i j k

/-- Recovery of the parameter coefficients `\mathfrak{p}_{1v}^1 = f_v` for `sccCoalgHom n f v₀`
and `v < n`. -/
theorem structCoeff_sccCoalgHom_one_one {n : ℕ} (hn : 2 ≤ n)
    {f : PowerSeries K} {v₀ : ℕ} (hf : IsStandardParamSeries f v₀) {v : ℕ} (hv : v < n) :
    structCoeff (sccCoalgHom n f v₀).toLinearMap 1 v 1 = coeff v f := by
  rw [structCoeff_sccCoalgHom n f v₀ (by omega) hv (by omega), hf.sccCoeff_one_one v]

/-- Low-degree values `\mathfrak{p}_{1v}^1 = \delta_{0v}` of `sccCoalgHom n f v₀` for
`v < v₀` and `v < n`. -/
theorem structCoeff_sccCoalgHom_one_of_lt {n : ℕ} (hn : 2 ≤ n)
    {f : PowerSeries K} {v₀ : ℕ} (hf : IsStandardParamSeries f v₀) {v : ℕ}
    (hv : v < v₀) (hvn : v < n) :
    structCoeff (sccCoalgHom n f v₀).toLinearMap 1 v 1 = if v = 0 then 1 else 0 := by
  rw [structCoeff_sccCoalgHom_one_one hn hf hvn]
  rcases Nat.eq_zero_or_pos v with rfl | hv0
  · simp [hf.coeff_zero]
  · rw [hf.coeff_eq_zero_of_lt hv0 hv, ite_eq_right_iff.mpr (by omega)]

end StandardCycleCoalgebraDef

/-! ### 3. Polynomial Parameter Series and Existence for Prescribed Parameters -/

section ParamPolyAndExistence

variable {K : Type*} [Field K]

/-- Polynomial parameter series `1 + ∑_{v = v₀}^{n - 1} p_v X^v` viewed in `PowerSeries K`. -/
def sccParamPoly (n v₀ : ℕ) (p : ℕ → K) : PowerSeries K :=
  1 + ∑ v ∈ Finset.Ico v₀ n, PowerSeries.C (p v) * PowerSeries.X ^ v

theorem sccParamPoly_def (n v₀ : ℕ) (p : ℕ → K) :
    sccParamPoly n v₀ p = 1 + ∑ v ∈ Finset.Ico v₀ n, PowerSeries.C (p v) * PowerSeries.X ^ v := by
  rfl

/-- Coefficient formula for `sccParamPoly n v₀ p`. -/
@[simp] theorem coeff_sccParamPoly (n v₀ : ℕ) (p : ℕ → K) (k : ℕ) :
    coeff k (sccParamPoly n v₀ p) =
      (if k = 0 then 1 else 0) + if v₀ ≤ k ∧ k < n then p k else 0 := by
  rw [sccParamPoly_def, map_add, coeff_one, map_sum]
  congr 1
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hk : k ∈ Finset.Ico v₀ n
  · rw [Finset.sum_eq_single k]
    · simp [Finset.mem_Ico.mp hk]
    · intro b _ hbk; exact ite_eq_right_iff.mpr fun h ↦ absurd h.symm hbk
    · intro h; exact absurd hk h
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd (Finset.mem_Ico.mpr h) hk]
    refine Finset.sum_eq_zero fun b hb ↦ ?_
    exact ite_eq_right_iff.mpr fun h ↦ absurd (h ▸ hb) hk

/-- For `1 ≤ v₀ < n` and `p v₀ = 1`, `sccParamPoly n v₀ p` is a standard parameter series of
degree `v₀`. -/
theorem isStandardParamSeries_sccParamPoly {n v₀ : ℕ} (hv₀ : 1 ≤ v₀) (hv₀n : v₀ < n)
    {p : ℕ → K} (hp : p v₀ = 1) :
    IsStandardParamSeries (sccParamPoly n v₀ p) v₀ := by
  rw [isStandardParamSeries_iff]
  refine ⟨hv₀, ?_, fun v hv0 hv ↦ ?_, ?_⟩
  · simp [show ¬ v₀ ≤ 0 by omega]
  · simp [show v ≠ 0 by omega, show ¬ v₀ ≤ v by omega]
  · simp [show v₀ ≠ 0 by omega, hv₀n, hp]

/-- Existence of a cycle coalgebra on `TruncPolyDual K n` with prescribed structure constants
`\mathfrak{p}_{1v}^1 = \delta_{0v}` for `v < v₀` and `\mathfrak{p}_{1v}^1 = p_v` for
`v₀ ≤ v < n`, given `n ≥ 2`, `1 ≤ v₀ < n`, and `p_{v₀} = 1`. -/
theorem exists_cycleCoalgebra_of_params [CharZero K] {n v₀ : ℕ} (hn : 2 ≤ n)
    (hv₀ : 1 ≤ v₀) (hv₀n : v₀ < n) (p : ℕ → K) (hp : p v₀ = 1) :
    ∃ φ : TruncPolyDual K n ⊗[K] TruncPolyDual K n →ₗc[K] TruncPolyDual K n,
      IsCycleCoalgebra φ ∧
      (∀ v < v₀, structCoeff φ.toLinearMap 1 v 1 = if v = 0 then 1 else 0) ∧
      (∀ v, v₀ ≤ v → v < n → structCoeff φ.toLinearMap 1 v 1 = p v) := by
  have hstd := isStandardParamSeries_sccParamPoly hv₀ hv₀n hp
  refine ⟨sccCoalgHom n (sccParamPoly n v₀ p) v₀, isCycleCoalgebra_sccCoalgHom hn hstd,
    fun v hv ↦ structCoeff_sccCoalgHom_one_of_lt hn hstd hv (by omega), fun v hv1 hv2 ↦ ?_⟩
  rw [structCoeff_sccCoalgHom_one_one hn hstd hv2, coeff_sccParamPoly]
  simp [show v ≠ 0 by omega, hv1, hv2]

/-- Non-vacuity witness: for every `n ≥ 2` and `v₀ ≥ 1`, `sccCoalgHom n (1 + X^{v₀}) v₀` is a
cycle coalgebra on `TruncPolyDual K n`. -/
theorem isCycleCoalgebra_sccCoalgHom_one_add_X_pow [CharZero K] {n v₀ : ℕ} (hn : 2 ≤ n)
    (hv₀ : 1 ≤ v₀) :
    IsCycleCoalgebra (sccCoalgHom n (1 + X ^ v₀ : PowerSeries K) v₀) :=
  isCycleCoalgebra_sccCoalgHom hn (isStandardParamSeries_one_add_X_pow hv₀)

end ParamPolyAndExistence

/-! ### 4. Sharp Truncation Congruence API -/

section TruncationCongruence

variable {K : Type*} [Field K]

private lemma coeff_mul_congr {a₁ a₂ b₁ b₂ : PowerSeries K} {N : ℕ}
    (ha : ∀ r ≤ N, coeff r a₁ = coeff r a₂) (hb : ∀ r ≤ N, coeff r b₁ = coeff r b₂) :
    ∀ r ≤ N, coeff r (a₁ * b₁) = coeff r (a₂ * b₂) := fun r hr ↦ by
  rw [coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun ab hab ↦ ?_
  have hab' := Finset.mem_antidiagonal.mp hab
  rw [ha ab.1 (by omega), hb ab.2 (by omega)]

private lemma coeff_pow_congr {f₁ f₂ : PowerSeries K} {N : ℕ}
    (h : ∀ r ≤ N, coeff r f₁ = coeff r f₂) (k : ℕ) :
    ∀ r ≤ N, coeff r (f₁ ^ k) = coeff r (f₂ ^ k) := by
  induction k with
  | zero => intro r _; rfl
  | succ k ih =>
    intro r hr
    rw [pow_succ, pow_succ]
    exact coeff_mul_congr ih h r hr

private lemma coeff_inv_congr {u₁ u₂ : PowerSeries K} {N : ℕ}
    (hu₁ : constantCoeff u₁ ≠ 0) (h : ∀ r ≤ N, coeff r u₁ = coeff r u₂) :
    ∀ r ≤ N, coeff r u₁⁻¹ = coeff r u₂⁻¹ := by
  have hu₂ : constantCoeff u₂ ≠ 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, ← h 0 (Nat.zero_le N),
      coeff_zero_eq_constantCoeff_apply]
    exact hu₁
  have h1 : u₁ * u₁⁻¹ = 1 := PowerSeries.mul_inv_cancel u₁ hu₁
  have h2 : u₂ * u₂⁻¹ = 1 := PowerSeries.mul_inv_cancel u₂ hu₂
  intro r
  induction r using Nat.strongRecOn with
  | ind r ih =>
    intro hr
    have heq : coeff r (u₁ * u₁⁻¹) = coeff r (u₂ * u₂⁻¹) := by rw [h1, h2]
    rw [coeff_mul, coeff_mul] at heq
    have hsplit (u v : PowerSeries K) :
        ∑ ab ∈ Finset.antidiagonal r, coeff ab.1 u * coeff ab.2 v =
          coeff 0 u * coeff r v +
            ∑ ab ∈ (Finset.antidiagonal r).erase (0, r), coeff ab.1 u * coeff ab.2 v := by
      have h0r : (0, r) ∈ Finset.antidiagonal r := Finset.mem_antidiagonal.mpr (Nat.zero_add r)
      exact (Finset.add_sum_erase _ _ h0r).symm
    rw [hsplit u₁ u₁⁻¹, hsplit u₂ u₂⁻¹] at heq
    have hrest :
        ∑ ab ∈ (Finset.antidiagonal r).erase (0, r), coeff ab.1 u₁ * coeff ab.2 u₁⁻¹ =
          ∑ ab ∈ (Finset.antidiagonal r).erase (0, r), coeff ab.1 u₂ * coeff ab.2 u₂⁻¹ := by
      refine Finset.sum_congr rfl fun ab hab ↦ ?_
      rw [Finset.mem_erase, Finset.mem_antidiagonal] at hab
      have hlt : ab.2 < r := by
        have hne : ab.2 ≠ r := fun h2' ↦ hab.1 (Prod.ext (by omega) h2')
        omega
      rw [h ab.1 (by omega), ih ab.2 hlt (by omega)]
    rw [hrest, h 0 (Nat.zero_le N)] at heq
    have hc0 : coeff 0 u₂ ≠ 0 := by
      rwa [coeff_zero_eq_constantCoeff_apply]
    exact mul_left_cancel₀ hc0 (add_right_cancel heq)

/-- Sharp truncation congruence for `sccSmallG`: `coeff m (sccSmallG f v₀)` depends only on
`coeff r f` for `r ≤ m + v₀ - 1`. -/
theorem coeff_sccSmallG_congr [CharZero K] {f₁ f₂ : PowerSeries K} {v₀ : ℕ}
    (hf₁ : IsStandardParamSeries f₁ v₀) {m : ℕ}
    (h : ∀ r ≤ m + v₀ - 1, coeff r f₁ = coeff r f₂) :
    coeff m (sccSmallG f₁ v₀) = coeff m (sccSmallG f₂ v₀) := by
  rcases m with _ | m
  · rw [coeff_zero_sccSmallG, coeff_zero_sccSmallG]
  · have hv₀ := hf₁.one_le
    have hM : m + v₀ = m + 1 + v₀ - 1 := by omega
    have hshift : ∀ r ≤ m, coeff r (sccShiftDeriv f₁ v₀) = coeff r (sccShiftDeriv f₂ v₀) :=
      fun r hr ↦ by rw [coeff_sccShiftDeriv, coeff_sccShiftDeriv, h (r + v₀) (by omega)]
    have hpow : ∀ r ≤ m, coeff r (sccShiftPowSubOne f₁ v₀) = coeff r (sccShiftPowSubOne f₂ v₀) :=
      fun r hr ↦ by
        rw [coeff_sccShiftPowSubOne, coeff_sccShiftPowSubOne, map_sub, map_sub,
          coeff_pow_congr (fun t ht ↦ h t (by omega)) v₀ (r + v₀) (by omega)]
    have hu₁ : constantCoeff (sccShiftDeriv f₁ v₀) ≠ 0 := by
      rw [constantCoeff_sccShiftDeriv, hf₁.coeff_self, one_mul]
      exact Nat.cast_ne_zero.mpr (by omega)
    have hinv : ∀ r ≤ m, coeff r (sccShiftDeriv f₁ v₀)⁻¹ = coeff r (sccShiftDeriv f₂ v₀)⁻¹ :=
      coeff_inv_congr hu₁ hshift
    have hmul : ∀ r ≤ m,
        coeff r (f₁ * sccShiftPowSubOne f₁ v₀ * (sccShiftDeriv f₁ v₀)⁻¹) =
          coeff r (f₂ * sccShiftPowSubOne f₂ v₀ * (sccShiftDeriv f₂ v₀)⁻¹) :=
      coeff_mul_congr (coeff_mul_congr (fun r hr ↦ h r (by omega)) hpow) hinv
    have hrw (f : PowerSeries K) :
        sccSmallG f v₀ = X * (f * sccShiftPowSubOne f v₀ * (sccShiftDeriv f v₀)⁻¹) := by
      rw [sccSmallG_def, mul_assoc X, mul_assoc X]
    rw [hrw f₁, hrw f₂, coeff_succ_X_mul, coeff_succ_X_mul]
    exact hmul m le_rfl

/-- Sharp truncation congruence for `sccGSeq`: `coeff u (sccGSeq f v₀ v)` depends only on
`coeff r f` for `r ≤ max (u + v₀ - 1) v`. -/
theorem coeff_sccGSeq_congr [CharZero K] {f₁ f₂ : PowerSeries K} {v₀ : ℕ}
    (hf₁ : IsStandardParamSeries f₁ v₀) :
    ∀ v u, (∀ r ≤ max (u + v₀ - 1) v, coeff r f₁ = coeff r f₂) →
      coeff u (sccGSeq f₁ v₀ v) = coeff u (sccGSeq f₂ v₀ v) := by
  intro v
  induction v using Nat.strongRecOn with
  | ind v ih =>
    intro u h
    rcases v with _ | v
    · simp
    · rcases u with _ | u
      · rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply,
          constantCoeff_sccGSeq, constantCoeff_sccGSeq]
      · rw [sccGSeq_succ, sccGSeq_succ, coeff_smul, coeff_smul]
        congr 1
        rw [map_sub, map_sub]
        congr 1
        · rw [coeff_mul, coeff_mul]
          refine Finset.sum_congr rfl fun ab hab ↦ ?_
          have hab' := Finset.mem_antidiagonal.mp hab
          rcases Nat.eq_zero_or_pos ab.1 with ha0 | ha_pos
          · rw [ha0, coeff_zero_sccSmallG, coeff_zero_sccSmallG, zero_mul, zero_mul]
          · congr 1
            · exact coeff_sccSmallG_congr hf₁ fun r hr ↦
                h r (le_trans hr (le_trans (by omega) (le_max_left _ _)))
            · rw [map_sum, map_sum]
              refine Finset.sum_congr rfl fun l _ ↦ ?_
              rw [coeff_smul, coeff_smul, coeff_derivative, coeff_derivative]
              congr 1
              · congr 1
                exact h (v - l.1 + 1) (le_trans (by omega) (le_max_right _ _))
              · congr 1
                exact ih l.1 l.2 (ab.2 + 1) fun r hr ↦
                  h r (le_trans hr (max_le (le_trans (by omega) (le_max_left _ _))
                    (le_trans (by omega) (le_max_right _ _))))
        · rw [map_sum, map_sum]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [coeff_smul, coeff_smul]
          congr 1
          · congr 1
            exact h (v - l.1) (le_trans (by omega) (le_max_right _ _))
          · exact ih (l.1 + 1) (by omega) (u + 1) fun r hr ↦
              h r (le_trans hr (max_le (le_max_left _ _) (le_trans (by omega) (le_max_right _ _))))

/-- Sharp truncation congruence for `sccCoeff`: `sccCoeff f v₀ u v w` depends only on
`coeff r f` for `r ≤ max (u + v₀ - 1) v`. -/
theorem sccCoeff_congr_of_coeff_eq [CharZero K] {f₁ f₂ : PowerSeries K} {v₀ : ℕ}
    (hf₁ : IsStandardParamSeries f₁ v₀) {u v w : ℕ}
    (h : ∀ r ≤ max (u + v₀ - 1) v, coeff r f₁ = coeff r f₂) :
    sccCoeff f₁ v₀ u v w = sccCoeff f₂ v₀ u v w := by
  induction w generalizing u v with
  | zero => simp
  | succ w ih =>
    rw [sccCoeff_succ, sccCoeff_succ]
    refine Finset.sum_congr rfl fun u12 hu12 ↦ Finset.sum_congr rfl fun v12 hv12 ↦ ?_
    have hu12' := Finset.mem_antidiagonal.mp hu12
    have hv12' := Finset.mem_antidiagonal.mp hv12
    congr 1
    · rw [sccCoeff_one, sccCoeff_one, bivarCoeff_sccBigG, bivarCoeff_sccBigG]
      exact coeff_sccGSeq_congr hf₁ v12.1 u12.1 fun r hr ↦
        h r (le_trans hr (max_le (le_trans (by omega) (le_max_left _ _))
          (le_trans (by omega) (le_max_right _ _))))
    · exact ih fun r hr ↦
        h r (le_trans hr (max_le (le_trans (by omega) (le_max_left _ _))
          (le_trans (by omega) (le_max_right _ _))))

/-- Truncation congruence for `sccCoeff` on indices `u < n` and `v < n`: agreement of `f₁` and
`f₂` on all degrees `r < n + v₀ - 1` forces `sccCoeff f₁ v₀ u v w = sccCoeff f₂ v₀ u v w`. -/
theorem sccCoeff_congr_of_lt [CharZero K] {n v₀ : ℕ} {f₁ f₂ : PowerSeries K}
    (hf₁ : IsStandardParamSeries f₁ v₀)
    (h : ∀ r < n + v₀ - 1, coeff r f₁ = coeff r f₂)
    {u v w : ℕ} (hu : u < n) (hv : v < n) :
    sccCoeff f₁ v₀ u v w = sccCoeff f₂ v₀ u v w := by
  have hv₀ := hf₁.one_le
  exact sccCoeff_congr_of_coeff_eq hf₁ fun r hr ↦ h r (by omega)

/-- Truncation congruence for `sccCoalgHom`: agreement of `f₁` and `f₂` on degrees
`r < n + v₀ - 1` implies `sccCoalgHom n f₁ v₀ = sccCoalgHom n f₂ v₀`. -/
theorem sccCoalgHom_congr_of_coeff_eq [CharZero K] {n v₀ : ℕ} {f₁ f₂ : PowerSeries K}
    (hf₁ : IsStandardParamSeries f₁ v₀)
    (h : ∀ r < n + v₀ - 1, coeff r f₁ = coeff r f₂) :
    sccCoalgHom n f₁ v₀ = sccCoalgHom n f₂ v₀ := by
  refine coalgHom_ext_structCoeff fun i hi j hj k hk ↦ ?_
  rw [structCoeff_sccCoalgHom n f₁ v₀ hi hj hk, structCoeff_sccCoalgHom n f₂ v₀ hi hj hk]
  exact sccCoeff_congr_of_lt hf₁ h hi hj

/-- When `v₀ = 1`, `sccCoalgHom n f 1` depends only on the coefficients `coeff r f` for
`r < n`. -/
theorem sccCoalgHom_one_congr_of_coeff_eq [CharZero K] {n : ℕ} {f₁ f₂ : PowerSeries K}
    (hf₁ : IsStandardParamSeries f₁ 1)
    (h : ∀ r < n, coeff r f₁ = coeff r f₂) :
    sccCoalgHom n f₁ 1 = sccCoalgHom n f₂ 1 :=
  sccCoalgHom_congr_of_coeff_eq hf₁ fun r hr ↦ h r (by omega)

/-- Every standard cycle coalgebra `sccCoalgHom n f v₀` agrees with the polynomial-parameter
instance `sccParamPoly (n + v₀ - 1) v₀ (fun v ↦ coeff v f)`. -/
theorem sccCoalgHom_eq_sccParamPoly [CharZero K] {n v₀ : ℕ} {f : PowerSeries K}
    (hf : IsStandardParamSeries f v₀) :
    sccCoalgHom n f v₀ =
      sccCoalgHom n (sccParamPoly (n + v₀ - 1) v₀ fun v ↦ coeff v f) v₀ := by
  refine sccCoalgHom_congr_of_coeff_eq hf fun r hr ↦ ?_
  rw [coeff_sccParamPoly]
  have hv₀ := hf.one_le
  rcases Nat.eq_zero_or_pos r with rfl | hr0
  · simp [hf.coeff_zero, show ¬ v₀ ≤ 0 by omega]
  · by_cases hrv : r < v₀
    · simp [hf.coeff_eq_zero_of_lt hr0 hrv, show r ≠ 0 by omega, show ¬ v₀ ≤ r by omega]
    · simp [show r ≠ 0 by omega, show v₀ ≤ r by omega, hr]

end TruncationCongruence

end Papers.arxiv_2107_08340

end

end
