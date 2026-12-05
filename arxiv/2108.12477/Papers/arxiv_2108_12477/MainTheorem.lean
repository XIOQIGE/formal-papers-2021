module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jessica K. Thompson, Ojas Parekh, Kunal
   Marwaha, "An explicit vector algorithm for high-girth MaxCut", arXiv:2108.12477,
   https://arxiv.org/abs/2108.12477, DOI: https://doi.org/10.1137/1.9781611977066.17. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_12477.HighGirth
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Spectral Analysis of `A_k`, Closed-Form Eigenvector `w`, and Theorem 1

Spectral characterization of the minimum eigenvalue `σ_{d,k} = λ_min(A_k)`, exact evaluation of
the closed-form Rayleigh quotient `wᵀ A_k w` using the path eigenvector `w` of `B_k`, Theorem 1
(`thm:main`, `main.tex`, lines 328–371), and radial / linear-FIID optimality (Section 3, line 402)
of `arXiv:2108.12477`.

## Main results

* `Papers.arxiv_2108_12477.sigma_le_quadForm`, `exists_unit_quadForm_eq_sigma`: Rayleigh
  quotient characterization of `σ_{d,k} = λ_min(A_k)`.
* `Papers.arxiv_2108_12477.abs_quadForm_matrixA_le`, `sigma_mem_Icc`: sum-of-squares proof that
  `βᵀ A_k β ∈ [-1, 1]` for every unit vector `β` (`1 ≤ d`), hence `σ_{d,k} ∈ [-1, 1]`.
* `Papers.arxiv_2108_12477.norm_closedFormVec`, `matrixB_mulVec_closedFormVec`,
  `quadForm_matrixA_closedFormVec`: unit norm and exact Rayleigh quotient
  `wᵀ A_k w = closedFormInner` (`main.tex`, lines 344–370).
* `Papers.arxiv_2108_12477.sigma_le_closedFormInner`, `closedFormInner_lt_pathBoundInner`: the
  eigenvalue chain `σ_{d,k} ≤ closedFormInner d k < pathBoundInner d k`.
* `Papers.arxiv_2108_12477.theorem_main`: **Theorem 1 (`thm:main`, `main.tex`, lines 328–341)**.
* `Papers.arxiv_2108_12477.expectedCut_explicitVec_le_optimal`: Section 3 optimality over all
  unit radial / linear-factor-of-i.i.d. vector assignments using `{α_ℓ}_{ℓ=0}^{k-1}`
  (`main.tex`, line 402).
-/

public section

open Filter Real SimpleGraph
open scoped Matrix RealInnerProductSpace Topology

namespace Papers.arxiv_2108_12477

/-! ### Rayleigh quotient characterization and `[-1, 1]` bounds for `matrixA` -/

/-- The quadratic form `βᵀ A_k β` equals the Euclidean inner product `⟪β, A_k β⟫`. -/
theorem dotProduct_matrixA_eq_inner (d k : ℕ) (β : EuclideanSpace ℝ (Fin k)) :
    dotProduct (⇑β) (matrixA d k *ᵥ ⇑β) = ⟪β, (matrixA d k).toEuclideanLin β⟫ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]

/-- Variational lower bound: `σ_{d,k} ≤ βᵀ A_k β` for every unit vector `β` (`main.tex`,
line 363). -/
theorem sigma_le_quadForm {d k : ℕ} (hk : 0 < k) {β : EuclideanSpace ℝ (Fin k)} (hβ : ‖β‖ = 1) :
    sigma d k ≤ dotProduct (⇑β) (matrixA d k *ᵥ ⇑β) := by
  have hne : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  let hA := isHermitian_matrixA d k
  let b := hA.eigenvectorBasis
  have hrepr : ∑ j : Fin k, ⟪b j, β⟫ • b j = β := b.sum_repr' β
  rw [dotProduct_matrixA_eq_inner, ← hrepr, hA.inner_toEuclideanLin_sum_smul_eigenvectorBasis]
  have hle : ∀ j : Fin k, sigma d k * ‖⟪b j, β⟫‖ ^ 2 ≤ hA.eigenvalues j * ‖⟪b j, β⟫‖ ^ 2 := by
    intro j
    have hinf : sigma d k ≤ hA.eigenvalues j := by
      rw [sigma_eq_inf' hk]
      exact Finset.inf'_le _ (Finset.mem_univ j)
    exact mul_le_mul_of_nonneg_right hinf (sq_nonneg _)
  calc
    sigma d k = sigma d k * ‖β‖ ^ 2 := by rw [hβ, one_pow, mul_one]
    _ = sigma d k * ∑ j : Fin k, ‖⟪b j, β⟫‖ ^ 2 := by rw [b.sum_sq_norm_inner_right β]
    _ = ∑ j : Fin k, sigma d k * ‖⟪b j, β⟫‖ ^ 2 := Finset.mul_sum _ _ _
    _ ≤ ∑ j : Fin k, hA.eigenvalues j * ‖⟪b j, β⟫‖ ^ 2 := Finset.sum_le_sum fun j _ ↦ hle j

/-- Attainment of `σ_{d,k}`: there exists a unit eigenvector `β` of `matrixA d k` with
`βᵀ A_k β = σ_{d,k}` (`main.tex`, lines 324–325). -/
theorem exists_unit_quadForm_eq_sigma {d k : ℕ} (hk : 0 < k) :
    ∃ β : EuclideanSpace ℝ (Fin k),
      ‖β‖ = 1 ∧ dotProduct (⇑β) (matrixA d k *ᵥ ⇑β) = sigma d k := by
  have hne : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  let hA := isHermitian_matrixA d k
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty hA.eigenvalues
  refine ⟨hA.eigenvectorBasis j, hA.eigenvectorBasis.orthonormal.1 j, ?_⟩
  rw [hA.mulVec_eigenvectorBasis j, dotProduct_smul, smul_eq_mul]
  have hdot : dotProduct (⇑(hA.eigenvectorBasis j)) (⇑(hA.eigenvectorBasis j)) = 1 := by
    have hnorm := hA.eigenvectorBasis.orthonormal.1 j
    have hsq : ‖hA.eigenvectorBasis j‖ ^ 2 = 1 := by rw [hnorm, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at hsq
    simpa [dotProduct, sq, Real.norm_eq_abs, sq_abs] using hsq
  rw [hdot, mul_one, ← hj, sigma_eq_inf' hk]

/-- Sum-of-squares upper bound: `|βᵀ A_k β| ≤ ‖β‖²` for every `1 ≤ d` and `β ∈ ℝ^k`. -/
theorem abs_quadForm_matrixA_le {d k : ℕ} (hd : 1 ≤ d) (β : EuclideanSpace ℝ (Fin k)) :
    |dotProduct (⇑β) (matrixA d k *ᵥ ⇑β)| ≤ ‖β‖ ^ 2 := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < d := by linarith
  rw [dotProduct_matrixA_mulVec, EuclideanSpace.norm_sq_eq]
  cases k with
  | zero => simp
  | succ m =>
    cases m with
    | zero =>
      simp [sq_nonneg]
    | succ r =>
      have hterm : ∀ ℓ : Fin (r + 1),
          |(if ℓ.1 = 0 then 2 * paramA d else 2 * paramB d) *
              β ⟨ℓ.1, by omega⟩ * β ⟨ℓ.1 + 1, by omega⟩| ≤
            (if ℓ.1 = 0 then (1 : ℝ) else ((d : ℝ) - 1) / (d : ℝ)) * (β ⟨ℓ.1, by omega⟩) ^ 2 +
              (1 / (d : ℝ)) * (β ⟨ℓ.1 + 1, by omega⟩) ^ 2 := by
        intro ℓ
        by_cases h0 : ℓ.1 = 0
        · simp only [h0, ↓reduceIte]
          rw [paramA_eq]
          set x := β ⟨0, by omega⟩
          set y := β ⟨1, by omega⟩
          have hsq : (1 / √(d : ℝ)) ^ 2 = 1 / (d : ℝ) := by
            rw [div_pow, one_pow, Real.sq_sqrt hd_pos.le]
          rw [abs_le]
          constructor
          · nlinarith [sq_nonneg (x + (1 / √(d : ℝ)) * y), hsq]
          · nlinarith [sq_nonneg (x - (1 / √(d : ℝ)) * y), hsq]
        · simp only [h0, ↓reduceIte]
          rw [paramB_eq]
          set x := β ⟨ℓ.1, by omega⟩
          set y := β ⟨ℓ.1 + 1, by omega⟩
          have hsq1 : (√((d : ℝ) - 1) / √(d : ℝ)) ^ 2 = ((d : ℝ) - 1) / (d : ℝ) := by
            rw [div_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt hd_pos.le]
          have hsq2 : (1 / √(d : ℝ)) ^ 2 = 1 / (d : ℝ) := by
            rw [div_pow, one_pow, Real.sq_sqrt hd_pos.le]
          have hprod : (√((d : ℝ) - 1) / √(d : ℝ)) * (1 / √(d : ℝ)) = √((d : ℝ) - 1) / (d : ℝ) := by
            rw [div_mul_div_comm, mul_one, Real.mul_self_sqrt hd_pos.le]
          have hpos_add :
              0 ≤ ((d : ℝ) - 1) / (d : ℝ) * x ^ 2 + 2 * (√((d : ℝ) - 1) / (d : ℝ)) * x * y +
                (1 / (d : ℝ)) * y ^ 2 := by
            have h0' : 0 ≤ (√((d : ℝ) - 1) / √(d : ℝ) * x + (1 / √(d : ℝ)) * y) ^ 2 := sq_nonneg _
            have hexp :
                (√((d : ℝ) - 1) / √(d : ℝ) * x + (1 / √(d : ℝ)) * y) ^ 2 =
                  ((d : ℝ) - 1) / (d : ℝ) * x ^ 2 + 2 * (√((d : ℝ) - 1) / (d : ℝ)) * x * y +
                    (1 / (d : ℝ)) * y ^ 2 := by
              linear_combination x ^ 2 * hsq1 + y ^ 2 * hsq2 + (2 * x * y) * hprod
            linarith
          have hpos_sub :
              0 ≤ ((d : ℝ) - 1) / (d : ℝ) * x ^ 2 - 2 * (√((d : ℝ) - 1) / (d : ℝ)) * x * y +
                (1 / (d : ℝ)) * y ^ 2 := by
            have h0' : 0 ≤ (√((d : ℝ) - 1) / √(d : ℝ) * x - (1 / √(d : ℝ)) * y) ^ 2 := sq_nonneg _
            have hexp :
                (√((d : ℝ) - 1) / √(d : ℝ) * x - (1 / √(d : ℝ)) * y) ^ 2 =
                  ((d : ℝ) - 1) / (d : ℝ) * x ^ 2 - 2 * (√((d : ℝ) - 1) / (d : ℝ)) * x * y +
                    (1 / (d : ℝ)) * y ^ 2 := by
              linear_combination x ^ 2 * hsq1 + y ^ 2 * hsq2 - (2 * x * y) * hprod
            linarith
          rw [abs_le]
          exact ⟨by linarith, by linarith⟩
      have hsum_abs :
          |∑ ℓ : Fin (r + 1),
              (if ℓ.1 = 0 then 2 * paramA d else 2 * paramB d) *
                β ⟨ℓ.1, by omega⟩ * β ⟨ℓ.1 + 1, by omega⟩| ≤
            ∑ ℓ : Fin (r + 1),
              ((if ℓ.1 = 0 then (1 : ℝ) else ((d : ℝ) - 1) / (d : ℝ)) * (β ⟨ℓ.1, by omega⟩) ^ 2 +
                (1 / (d : ℝ)) * (β ⟨ℓ.1 + 1, by omega⟩) ^ 2) :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ℓ _ ↦ hterm ℓ)
      refine hsum_abs.trans ?_
      rw [Finset.sum_add_distrib]
      have hleft :
          (∑ ℓ : Fin (r + 1),
              (if ℓ.1 = 0 then (1 : ℝ) else ((d : ℝ) - 1) / (d : ℝ)) * (β ⟨ℓ.1, by omega⟩) ^ 2) =
            (β 0) ^ 2 + ∑ j : Fin r, (((d : ℝ) - 1) / (d : ℝ)) * (β j.succ.castSucc) ^ 2 := by
        rw [Fin.sum_univ_succ]
        simp only [Fin.val_zero, ↓reduceIte, one_mul, Fin.val_succ, Nat.succ_ne_zero]
        rfl
      have hright :
          (∑ ℓ : Fin (r + 1), (1 / (d : ℝ)) * (β ⟨ℓ.1 + 1, by omega⟩) ^ 2) =
            (∑ j : Fin r, (1 / (d : ℝ)) * (β j.succ.castSucc) ^ 2) +
              (1 / (d : ℝ)) * (β (Fin.last (r + 1))) ^ 2 := by
        rw [Fin.sum_univ_castSucc]
        rfl
      have hnorm_split :
          (∑ i : Fin (r + 2), ‖β i‖ ^ 2) =
            (β 0) ^ 2 + (∑ j : Fin r, (β j.succ.castSucc) ^ 2) + (β (Fin.last (r + 1))) ^ 2 := by
        rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
        simp only [Real.norm_eq_abs, sq_abs]
        rfl
      rw [hleft, hright, hnorm_split]
      have hmid :
          (∑ j : Fin r, (((d : ℝ) - 1) / (d : ℝ)) * (β j.succ.castSucc) ^ 2) +
            (∑ j : Fin r, (1 / (d : ℝ)) * (β j.succ.castSucc) ^ 2) =
          ∑ j : Fin r, (β j.succ.castSucc) ^ 2 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        field_simp [hd_pos.ne']
        ring
      have htail : (1 / (d : ℝ)) * (β (Fin.last (r + 1))) ^ 2 ≤ (β (Fin.last (r + 1))) ^ 2 := by
        have h1d : 1 / (d : ℝ) ≤ 1 := by rw [div_le_one hd_pos]; exact hd1
        nlinarith [sq_nonneg (β (Fin.last (r + 1)))]
      linarith

/-- The minimum eigenvalue `σ_{d,k}` lies in `[-1, 1]` whenever `1 ≤ d` and `0 < k`. -/
theorem sigma_mem_Icc {d k : ℕ} (hd : 1 ≤ d) (hk : 0 < k) :
    sigma d k ∈ Set.Icc (-1 : ℝ) 1 := by
  obtain ⟨β, hβ, hval⟩ := exists_unit_quadForm_eq_sigma (d := d) hk
  have habs := abs_quadForm_matrixA_le hd β
  rw [hval, hβ, one_pow] at habs
  exact abs_le.mp habs

/-! ### Exact spectrum of `B_k` and evaluation of `wᵀ A_k w` -/

private lemma two_mul_sin_mul_sum_cos (n : ℕ) (θ : ℝ) :
    2 * sin θ * ∑ ℓ ∈ Finset.range n, cos (2 * ((ℓ : ℝ) + 1) * θ) =
      sin ((2 * (n : ℝ) + 1) * θ) - sin θ := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have htrig :
        2 * sin θ * cos (2 * ((m : ℝ) + 1) * θ) =
          sin ((2 * ((m + 1 : ℕ) : ℝ) + 1) * θ) - sin ((2 * (m : ℝ) + 1) * θ) := by
      have ha : (2 * ((m + 1 : ℕ) : ℝ) + 1) * θ = 2 * ((m : ℝ) + 1) * θ + θ := by
        push_cast; ring
      have hb : (2 * (m : ℝ) + 1) * θ = 2 * ((m : ℝ) + 1) * θ - θ := by ring
      rw [ha, hb, Real.sin_add, Real.sin_sub]
      ring
    linarith

/-- The closed-form vector `w = closedFormVec k` (`main.tex`, line 345) has unit Euclidean norm
for every `0 < k`. -/
theorem norm_closedFormVec {k : ℕ} (hk : 0 < k) : ‖closedFormVec k‖ = 1 := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
  set θ : ℝ := (k : ℝ) * π / ((k : ℝ) + 1)
  have hθ_pos : 0 < θ := by positivity
  have hθ_lt : θ < π := by
    rw [show θ = ((k : ℝ) / ((k : ℝ) + 1)) * π by simp only [θ]; ring]
    have hfrac : (k : ℝ) / ((k : ℝ) + 1) < 1 := (div_lt_one hk1_pos).mpr (by linarith)
    nlinarith [Real.pi_pos]
  have hsin_pos : 0 < sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt
  have hsum_cos : ∑ ℓ ∈ Finset.range k, cos (2 * ((ℓ : ℝ) + 1) * θ) = -1 := by
    have htele := two_mul_sin_mul_sum_cos k θ
    have hang : (2 * (k : ℝ) + 1) * θ = ((2 * k : ℕ) : ℝ) * π - θ := by
      simp only [θ]
      push_cast
      field_simp [hk1_pos.ne']
      ring
    have hsin_end : sin ((2 * (k : ℝ) + 1) * θ) = -sin θ := by
      rw [hang, Real.sin_sub, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi, pow_mul]
      norm_num
    rw [hsin_end] at htele
    nlinarith [hsin_pos]
  have hsum_sin_sq :
      ∑ ℓ : Fin k, sin (((ℓ.1 : ℝ) + 1) * θ) ^ 2 = ((k : ℝ) + 1) / 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun ℓ : ℕ ↦ sin (((ℓ : ℝ) + 1) * θ) ^ 2) k]
    have hident : ∀ ℓ : ℕ, sin (((ℓ : ℝ) + 1) * θ) ^ 2 =
        (1 - cos (2 * ((ℓ : ℝ) + 1) * θ)) / 2 := fun ℓ ↦ by
      have h2 := Real.cos_two_mul (((ℓ : ℝ) + 1) * θ)
      have h1 := Real.sin_sq_add_cos_sq (((ℓ : ℝ) + 1) * θ)
      have harg : 2 * (((ℓ : ℝ) + 1) * θ) = 2 * ((ℓ : ℝ) + 1) * θ := by ring
      rw [harg] at h2
      linarith
    simp_rw [hident]
    rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one, hsum_cos]
    ring
  have hnorm_sq : ‖closedFormVec k‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∀ ℓ : Fin k, ‖closedFormVec k ℓ‖ ^ 2 =
        (2 / ((k : ℝ) + 1)) * sin (((ℓ.1 : ℝ) + 1) * θ) ^ 2 := fun ℓ ↦ by
      rw [Real.norm_eq_abs, sq_abs, closedFormVec_apply, mul_pow,
        Real.sq_sqrt (by positivity : 0 ≤ 2 / ((k : ℝ) + 1))]
      have harg : ((ℓ.1 : ℝ) + 1) * (k : ℝ) * π / ((k : ℝ) + 1) = ((ℓ.1 : ℝ) + 1) * θ := by
        simp only [θ]; ring
      rw [harg]
    simp_rw [hterm, ← Finset.mul_sum, hsum_sin_sq]
    field_simp [hk1_pos.ne']
  nlinarith [norm_nonneg (closedFormVec k)]

/-- Action of `matrixB d k` on any vector `u : Fin k → ℝ`. -/
private lemma matrixB_mulVec_apply (d k : ℕ) (u : Fin k → ℝ) (ℓ : Fin k) :
    (matrixB d k *ᵥ u) ℓ =
      paramB d * ((if h0 : 0 < ℓ.1 then u ⟨ℓ.1 - 1, by omega⟩ else 0) +
        (if h1 : ℓ.1 + 1 < k then u ⟨ℓ.1 + 1, h1⟩ else 0)) := by
  rw [Matrix.mulVec, dotProduct]
  have hterm : ∀ j : Fin k, matrixB d k ℓ j * u j =
      (if j.1 + 1 = ℓ.1 then paramB d * u j else 0) +
      (if ℓ.1 + 1 = j.1 then paramB d * u j else 0) := fun j ↦ by
    rw [matrixB_apply]
    by_cases h1 : j.1 + 1 = ℓ.1
    · have h2 : ¬ (ℓ.1 + 1 = j.1) := by omega
      simp [h1, h2]
    · by_cases h2 : ℓ.1 + 1 = j.1
      · simp [h1, h2]
      · simp [h1, h2]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, mul_add]
  congr 1
  · by_cases h0 : 0 < ℓ.1
    · simp only [h0, ↓reduceDIte]
      rw [Finset.sum_eq_single ⟨ℓ.1 - 1, by omega⟩]
      · simp [Nat.sub_add_cancel h0]
      · intro j _ hne
        have hne' : j.1 + 1 ≠ ℓ.1 := fun hEq ↦ hne (Fin.ext (by dsimp; omega))
        simp [hne']
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · simp only [h0, ↓reduceDIte, mul_zero]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hne' : j.1 + 1 ≠ ℓ.1 := by omega
      simp [hne']
  · by_cases h1 : ℓ.1 + 1 < k
    · simp only [h1, ↓reduceDIte]
      rw [Finset.sum_eq_single ⟨ℓ.1 + 1, h1⟩]
      · simp
      · intro j _ hne
        have hne' : ℓ.1 + 1 ≠ j.1 := fun hEq ↦ hne (Fin.ext hEq.symm)
        simp [hne']
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · simp only [h1, ↓reduceDIte, mul_zero]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hne' : ℓ.1 + 1 ≠ j.1 := by omega
      simp [hne']

/-- Eigenvector equation for `B_k` (`main.tex`, lines 357–360): `closedFormVec k` is an
eigenvector of `matrixB d k` with eigenvalue `2 * b * cos (k * π / (k + 1))`. -/
theorem matrixB_mulVec_closedFormVec (d k : ℕ) :
    matrixB d k *ᵥ ⇑(closedFormVec k) =
      (2 * paramB d * cos ((k : ℝ) * π / ((k : ℝ) + 1))) • ⇑(closedFormVec k) := by
  funext ℓ
  rw [matrixB_mulVec_apply, Pi.smul_apply, smul_eq_mul]
  set c : ℝ := √(2 / ((k : ℝ) + 1))
  set θ : ℝ := (k : ℝ) * π / ((k : ℝ) + 1)
  have hhk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
  have hprev :
      (if h0 : 0 < ℓ.1 then closedFormVec k ⟨ℓ.1 - 1, by omega⟩ else 0) =
        c * sin ((ℓ.1 : ℝ) * θ) := by
    by_cases h0 : 0 < ℓ.1
    · simp only [h0, ↓reduceDIte, closedFormVec_apply]
      have hcast : ((ℓ.1 - 1 : ℕ) : ℝ) + 1 = (ℓ.1 : ℝ) := by
        rw [Nat.cast_sub h0, Nat.cast_one]; ring
      have harg : (((ℓ.1 - 1 : ℕ) : ℝ) + 1) * (k : ℝ) * π / ((k : ℝ) + 1) = (ℓ.1 : ℝ) * θ := by
        rw [hcast]; simp only [θ]; ring
      rw [harg]
    · have hzero : ℓ.1 = 0 := by omega
      simp [hzero]
  have hnext :
      (if h1 : ℓ.1 + 1 < k then closedFormVec k ⟨ℓ.1 + 1, h1⟩ else 0) =
        c * sin (((ℓ.1 : ℝ) + 2) * θ) := by
    by_cases h1 : ℓ.1 + 1 < k
    · simp only [h1, ↓reduceDIte, closedFormVec_apply]
      have harg : (((ℓ.1 + 1 : ℕ) : ℝ) + 1) * (k : ℝ) * π / ((k : ℝ) + 1) =
          ((ℓ.1 : ℝ) + 2) * θ := by
        push_cast; simp only [θ]; ring
      rw [harg]
    · have hlast : ℓ.1 + 1 = k := by omega
      have harg : ((ℓ.1 : ℝ) + 2) * θ = (k : ℝ) * π := by
        have h2 : (ℓ.1 : ℝ) + 2 = (k : ℝ) + 1 := by exact_mod_cast (by omega : ℓ.1 + 2 = k + 1)
        rw [h2]; simp only [θ]; field_simp [hhk1]
      simp [h1, harg, Real.sin_nat_mul_pi]
  rw [hprev, hnext, closedFormVec_apply]
  have harg0 : ((ℓ.1 : ℝ) + 1) * (k : ℝ) * π / ((k : ℝ) + 1) = ((ℓ.1 : ℝ) + 1) * θ := by
    simp only [θ]; ring
  rw [harg0]
  have hsum_sin :
      sin ((ℓ.1 : ℝ) * θ) + sin (((ℓ.1 : ℝ) + 2) * θ) =
        2 * sin (((ℓ.1 : ℝ) + 1) * θ) * cos θ := by
    have ha : (ℓ.1 : ℝ) * θ = ((ℓ.1 : ℝ) + 1) * θ - θ := by ring
    have hb : ((ℓ.1 : ℝ) + 2) * θ = ((ℓ.1 : ℝ) + 1) * θ + θ := by ring
    rw [ha, hb, Real.sin_sub, Real.sin_add]
    ring
  calc
    paramB d * (c * sin ((ℓ.1 : ℝ) * θ) + c * sin (((ℓ.1 : ℝ) + 2) * θ))
      = paramB d * c * (sin ((ℓ.1 : ℝ) * θ) + sin (((ℓ.1 : ℝ) + 2) * θ)) := by ring
    _ = paramB d * c * (2 * sin (((ℓ.1 : ℝ) + 1) * θ) * cos θ) := by rw [hsum_sin]
    _ = 2 * paramB d * cos θ * (c * sin (((ℓ.1 : ℝ) + 1) * θ)) := by ring

/-- Exact Rayleigh quotient of `B_k` at `w = closedFormVec k` (`main.tex`, line 359):
`wᵀ B_k w = 2 b cos (k π / (k + 1)) = -(2 √(d - 1) / d) cos (π / (k + 1)) = pathBoundInner d k`.
-/
theorem quadForm_matrixB_closedFormVec {d k : ℕ} (hk : 0 < k) :
    dotProduct (⇑(closedFormVec k)) (matrixB d k *ᵥ ⇑(closedFormVec k)) = pathBoundInner d k := by
  rw [matrixB_mulVec_closedFormVec, dotProduct_smul, smul_eq_mul]
  have hdot : dotProduct (⇑(closedFormVec k)) (⇑(closedFormVec k)) = 1 := by
    have hsq : ‖closedFormVec k‖ ^ 2 = 1 := by rw [norm_closedFormVec hk, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at hsq
    simpa [dotProduct, sq, Real.norm_eq_abs, sq_abs] using hsq
  have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
  have hcos : cos ((k : ℝ) * π / ((k : ℝ) + 1)) = -cos (π / ((k : ℝ) + 1)) := by
    have hang : (k : ℝ) * π / ((k : ℝ) + 1) = π - π / ((k : ℝ) + 1) := by
      field_simp [hk1]; ring
    rw [hang, Real.cos_pi_sub]
  rw [hdot, mul_one, hcos, paramB_eq, pathBoundInner_eq]
  ring

/-- Difference between the quadratic forms of `A_k` and `B_k` (`main.tex`, line 363):
`βᵀ A_k β = 2 (a - b) β_0 β_1 + βᵀ B_k β` for all `2 ≤ k`. -/
theorem quadForm_matrixA_eq_add_matrixB {d k : ℕ} (hk : 2 ≤ k) (β : Fin k → ℝ) :
    dotProduct β (matrixA d k *ᵥ β) =
      2 * (paramA d - paramB d) * β ⟨0, by omega⟩ * β ⟨1, by omega⟩ +
        dotProduct β (matrixB d k *ᵥ β) := by
  have hdiff : ∀ i j : Fin k, matrixA d k i j =
      matrixB d k i j +
        if (i.1 = 0 ∧ j.1 = 1) ∨ (i.1 = 1 ∧ j.1 = 0) then paramA d - paramB d else 0 := by
    intro i j
    rw [matrixA_apply, matrixB_apply]
    by_cases h1 : (i.1 = 0 ∧ j.1 = 1) ∨ (i.1 = 1 ∧ j.1 = 0)
    · have h2 : i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 := by omega
      simp [h1, h2]
    · by_cases h2 : i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 <;> simp [h1, h2]
  have hsum :
      dotProduct β (matrixA d k *ᵥ β) =
        dotProduct β (matrixB d k *ᵥ β) +
          ∑ i : Fin k, ∑ j : Fin k,
            β i * ((if (i.1 = 0 ∧ j.1 = 1) ∨ (i.1 = 1 ∧ j.1 = 0) then paramA d - paramB d else 0) *
              β j) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hdiff i j]
    ring
  rw [hsum, add_comm]
  congr 1
  have hinner : ∀ i : Fin k,
      ∑ j : Fin k,
          β i * ((if (i.1 = 0 ∧ j.1 = 1) ∨ (i.1 = 1 ∧ j.1 = 0) then paramA d - paramB d else 0) *
            β j) =
        (if i.1 = 0 then (paramA d - paramB d) * β ⟨0, by omega⟩ * β ⟨1, by omega⟩ else 0) +
        (if i.1 = 1 then (paramA d - paramB d) * β ⟨1, by omega⟩ * β ⟨0, by omega⟩ else 0) := by
    intro i
    by_cases hi0 : i.1 = 0
    · have hi1 : i.1 ≠ 1 := by omega
      simp only [hi0, ↓reduceIte, zero_ne_one, add_zero]
      rw [Finset.sum_eq_single ⟨1, by omega⟩]
      · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
        rw [hi_eq]; simp; ring
      · intro j _ hne
        have hj1 : j.1 ≠ 1 := fun hEq ↦ hne (Fin.ext hEq)
        simp [hj1]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · by_cases hi1 : i.1 = 1
      · simp only [hi1, one_ne_zero, ↓reduceIte, zero_add]
        rw [Finset.sum_eq_single ⟨0, by omega⟩]
        · have hi_eq : i = ⟨1, by omega⟩ := Fin.ext hi1
          rw [hi_eq]; simp; ring
        · intro j _ hne
          have hj0 : j.1 ≠ 0 := fun hEq ↦ hne (Fin.ext hEq)
          simp [hj0]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      · simp only [hi0, hi1, ↓reduceIte, add_zero]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        simp
  simp_rw [hinner]
  rw [Finset.sum_add_distrib]
  have hs0 :
      (∑ i : Fin k,
          if i.1 = 0 then (paramA d - paramB d) * β ⟨0, by omega⟩ * β ⟨1, by omega⟩ else 0) =
        (paramA d - paramB d) * β ⟨0, by omega⟩ * β ⟨1, by omega⟩ := by
    rw [Finset.sum_eq_single ⟨0, by omega⟩]
    · simp
    · intro i _ hne
      have hi0 : i.1 ≠ 0 := fun hEq ↦ hne (Fin.ext hEq)
      simp [hi0]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  have hs1 :
      (∑ i : Fin k,
          if i.1 = 1 then (paramA d - paramB d) * β ⟨1, by omega⟩ * β ⟨0, by omega⟩ else 0) =
        (paramA d - paramB d) * β ⟨1, by omega⟩ * β ⟨0, by omega⟩ := by
    rw [Finset.sum_eq_single ⟨1, by omega⟩]
    · simp
    · intro i _ hne
      have hi1 : i.1 ≠ 1 := fun hEq ↦ hne (Fin.ext hEq)
      simp [hi1]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  rw [hs0, hs1]
  ring

/-- Exact closed-form evaluation of `wᵀ A_k w` (`main.tex`, lines 335–338, 363–370). -/
theorem quadForm_matrixA_closedFormVec {d k : ℕ} (hd : 2 ≤ d) (hk : 2 ≤ k) :
    dotProduct (⇑(closedFormVec k)) (matrixA d k *ᵥ ⇑(closedFormVec k)) =
      closedFormInner d k := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
  rw [quadForm_matrixA_eq_add_matrixB hk, quadForm_matrixB_closedFormVec (by omega)]
  have hw0 :
      closedFormVec k ⟨0, by omega⟩ =
        √(2 / ((k : ℝ) + 1)) * sin (π / ((k : ℝ) + 1)) := by
    rw [closedFormVec_apply]
    have hang : ((0 : ℕ) + 1 : ℝ) * (k : ℝ) * π / ((k : ℝ) + 1) = π - π / ((k : ℝ) + 1) := by
      push_cast; field_simp [hk1]; ring
    rw [hang, Real.sin_pi_sub]
  have hw1 :
      closedFormVec k ⟨1, by omega⟩ =
        -√(2 / ((k : ℝ) + 1)) * sin (2 * π / ((k : ℝ) + 1)) := by
    rw [closedFormVec_apply]
    have hang : ((1 : ℕ) + 1 : ℝ) * (k : ℝ) * π / ((k : ℝ) + 1) =
        2 * π - 2 * π / ((k : ℝ) + 1) := by
      push_cast; field_simp [hk1]; ring
    rw [hang, Real.sin_sub, Real.sin_two_pi, Real.cos_two_pi]
    ring
  rw [hw0, hw1, paramA_eq, paramB_eq, pathBoundInner_eq, closedFormInner_eq]
  have hsqc : √(2 / ((k : ℝ) + 1)) * √(2 / ((k : ℝ) + 1)) = 2 / ((k : ℝ) + 1) :=
    Real.mul_self_sqrt (by positivity)
  have hcoef :
      2 * (1 / √(d : ℝ) - √((d : ℝ) - 1) / (d : ℝ)) =
        (2 * √((d : ℝ) - 1) / (d : ℝ)) * (√((d : ℝ) / ((d : ℝ) - 1)) - 1) := by
    rw [Real.sqrt_div hd0.le]
    have hsd : √(d : ℝ) * √(d : ℝ) = (d : ℝ) := Real.mul_self_sqrt hd0.le
    have hsd_ne : √(d : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr hd0
    have hsd1_ne : √((d : ℝ) - 1) ≠ 0 := Real.sqrt_ne_zero'.mpr hd1
    field_simp [hd0.ne', hsd_ne, hsd1_ne]
    nlinarith [hsd]
  have hwprod :
      (√(2 / ((k : ℝ) + 1)) * sin (π / ((k : ℝ) + 1))) *
          (-√(2 / ((k : ℝ) + 1)) * sin (2 * π / ((k : ℝ) + 1))) =
        -(2 / ((k : ℝ) + 1)) * sin (π / ((k : ℝ) + 1)) * sin (2 * π / ((k : ℝ) + 1)) := by
    linear_combination
      -(sin (π / ((k : ℝ) + 1)) * sin (2 * π / ((k : ℝ) + 1))) * hsqc
  calc
    2 * (1 / √(d : ℝ) - √((d : ℝ) - 1) / (d : ℝ)) *
          (√(2 / ((k : ℝ) + 1)) * sin (π / ((k : ℝ) + 1))) *
          (-√(2 / ((k : ℝ) + 1)) * sin (2 * π / ((k : ℝ) + 1))) +
        (-2 * √((d : ℝ) - 1) / (d : ℝ)) * cos (π / ((k : ℝ) + 1))
      = (2 * (1 / √(d : ℝ) - √((d : ℝ) - 1) / (d : ℝ))) *
          ((√(2 / ((k : ℝ) + 1)) * sin (π / ((k : ℝ) + 1))) *
            (-√(2 / ((k : ℝ) + 1)) * sin (2 * π / ((k : ℝ) + 1)))) +
        (-2 * √((d : ℝ) - 1) / (d : ℝ)) * cos (π / ((k : ℝ) + 1)) := by ring
    _ = ((2 * √((d : ℝ) - 1) / (d : ℝ)) * (√((d : ℝ) / ((d : ℝ) - 1)) - 1)) *
          (-(2 / ((k : ℝ) + 1)) * sin (π / ((k : ℝ) + 1)) * sin (2 * π / ((k : ℝ) + 1))) +
        (-2 * √((d : ℝ) - 1) / (d : ℝ)) * cos (π / ((k : ℝ) + 1)) := by
        rw [hcoef, hwprod]
    _ = (-2 * √((d : ℝ) - 1) / (d : ℝ)) *
          (cos (π / ((k : ℝ) + 1)) +
            (√((d : ℝ) / ((d : ℝ) - 1)) - 1) * (2 / ((k : ℝ) + 1)) *
              sin (π / ((k : ℝ) + 1)) * sin (2 * π / ((k : ℝ) + 1))) := by ring

/-- First inequality of Theorem 1: `σ_{d,k} ≤ closedFormInner d k` (`main.tex`, lines 335–338). -/
theorem sigma_le_closedFormInner {d k : ℕ} (hd : 2 ≤ d) (hk : 2 ≤ k) :
    sigma d k ≤ closedFormInner d k := by
  rw [← quadForm_matrixA_closedFormVec hd hk]
  exact sigma_le_quadForm (by omega) (norm_closedFormVec (by omega))

/-- Second (strict) inequality of Theorem 1:
`closedFormInner d k < (-2 √(d - 1) / d) cos (π / (k + 1))` (`main.tex`, lines 338–340). -/
theorem closedFormInner_lt_pathBoundInner {d k : ℕ} (hd : 2 ≤ d) (hk : 2 ≤ k) :
    closedFormInner d k < pathBoundInner d k := by
  rw [closedFormInner_eq, pathBoundInner_eq]
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by linarith
  have hfactor_neg : -2 * √((d : ℝ) - 1) / (d : ℝ) < 0 := by
    have hpos : 0 < 2 * √((d : ℝ) - 1) / (d : ℝ) := by positivity
    rw [show -2 * √((d : ℝ) - 1) / (d : ℝ) = -(2 * √((d : ℝ) - 1) / (d : ℝ)) by ring]
    linarith
  have hsqrt_gt : 1 < √((d : ℝ) / ((d : ℝ) - 1)) := by
    have hgt : (1 : ℝ) < (d : ℝ) / ((d : ℝ) - 1) := by
      rw [one_lt_div hd1]; linarith
    calc (1 : ℝ) = √1 := Real.sqrt_one.symm
      _ < √((d : ℝ) / ((d : ℝ) - 1)) := Real.sqrt_lt_sqrt zero_le_one hgt
  have hsin1_pos : 0 < sin (π / ((k : ℝ) + 1)) := by
    refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
    rw [div_lt_iff₀ hk1]
    nlinarith [Real.pi_pos]
  have hsin2_pos : 0 < sin (2 * π / ((k : ℝ) + 1)) := by
    refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
    rw [div_lt_iff₀ hk1]
    nlinarith [Real.pi_pos]
  have hbonus_pos :
      0 < (√((d : ℝ) / ((d : ℝ) - 1)) - 1) * (2 / ((k : ℝ) + 1)) *
        sin (π / ((k : ℝ) + 1)) * sin (2 * π / ((k : ℝ) + 1)) := by
    have hsub : 0 < √((d : ℝ) / ((d : ℝ) - 1)) - 1 := by linarith
    positivity
  nlinarith

/-- `closedFormInner d k` lies in `[-1, 1]` whenever `2 ≤ d` and `2 ≤ k`. -/
theorem closedFormInner_mem_Icc {d k : ℕ} (hd : 2 ≤ d) (hk : 2 ≤ k) :
    closedFormInner d k ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [← quadForm_matrixA_closedFormVec hd hk]
  have habs := abs_quadForm_matrixA_le (by omega : 1 ≤ d) (closedFormVec k)
  rw [norm_closedFormVec (by omega), one_pow] at habs
  exact abs_le.mp habs

/-- `pathBoundInner d k` lies in `[-1, 1]` whenever `2 ≤ d`. -/
theorem pathBoundInner_mem_Icc {d k : ℕ} (hd : 2 ≤ d) :
    pathBoundInner d k ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [pathBoundInner_eq]
  have h2b : 2 * paramB d ≤ 1 := two_mul_paramB_le_one (by omega)
  have h2b_nonneg : 0 ≤ 2 * paramB d := by
    have := paramB_pos hd; linarith
  rw [paramB_eq] at h2b h2b_nonneg
  have hcos : |cos (π / ((k : ℝ) + 1))| ≤ 1 := Real.abs_cos_le_one _
  have habs : |(-2 * √((d : ℝ) - 1) / (d : ℝ)) * cos (π / ((k : ℝ) + 1))| ≤ 1 := by
    rw [abs_mul, show -2 * √((d : ℝ) - 1) / (d : ℝ) = -(2 * (√((d : ℝ) - 1) / (d : ℝ))) by ring,
      abs_neg, abs_of_nonneg h2b_nonneg]
    nlinarith [abs_nonneg (cos (π / ((k : ℝ) + 1)))]
  exact abs_le.mp habs

/-! ### Theorem 1 (`thm:main`, `main.tex`, lines 328–371) -/

section MainTheoremSection

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- Goemans–Williamson expected cut size of the closed-form explicit vector solution using `w`:
`E[W] = (m / π) arccos(closedFormInner d k)` (`main.tex`, line 368). -/
theorem expectedCut_closedFormVec [DecidableRel G.Adj] [Fintype G.edgeSet] {d k : ℕ}
    (hd : 2 ≤ d) (hk : 2 ≤ k) (hreg : G.IsRegularOfDegree d) (hg : (2 * k : ℕ∞) ≤ G.egirth) :
    graphExpectedCut G (explicitVecFromBeta G d k ⇑(closedFormVec k)) =
      (G.edgeFinset.card : ℝ) / π * arccos (closedFormInner d k) := by
  have hv : ∀ i, ‖explicitVecFromBeta G d k ⇑(closedFormVec k) i‖ = 1 :=
    norm_explicitVecFromBeta hd hreg hg (norm_closedFormVec (by omega))
  have hconst : ∀ u w, G.Adj u w →
      ⟪explicitVecFromBeta G d k ⇑(closedFormVec k) u,
        explicitVecFromBeta G d k ⇑(closedFormVec k) w⟫ = closedFormInner d k := fun u w hadj ↦ by
    rw [inner_explicitVecFromBeta_of_adj hd hreg hg _ hadj, quadForm_matrixA_closedFormVec hd hk]
  exact graphExpectedCut_eq_of_const_inner G hv hconst

/-- Goemans–Williamson expected cut size of the optimal explicit vector solution using a minimum
eigenvector of `A_k`: there exists a unit-vector assignment `v` of the form `explicitVecFromBeta`
with `E[W] = (m / π) arccos(σ_{d,k})` (`main.tex`, line 368). -/
theorem exists_explicitVec_expectedCut_eq_sigma [DecidableRel G.Adj] [Fintype G.edgeSet] {d k : ℕ}
    (hd : 2 ≤ d) (hk : 2 ≤ k) (hreg : G.IsRegularOfDegree d) (hg : (2 * k : ℕ∞) ≤ G.egirth) :
    ∃ β : EuclideanSpace ℝ (Fin k), ‖β‖ = 1 ∧
      (∀ i, ‖explicitVecFromBeta G d k ⇑β i‖ = 1) ∧
      graphExpectedCut G (explicitVecFromBeta G d k ⇑β) =
        (G.edgeFinset.card : ℝ) / π * arccos (sigma d k) := by
  obtain ⟨β, hβ, hval⟩ := exists_unit_quadForm_eq_sigma (d := d) (by omega : 0 < k)
  have hv : ∀ i, ‖explicitVecFromBeta G d k ⇑β i‖ = 1 :=
    norm_explicitVecFromBeta hd hreg hg hβ
  have hconst : ∀ u w, G.Adj u w →
      ⟪explicitVecFromBeta G d k ⇑β u, explicitVecFromBeta G d k ⇑β w⟫ = sigma d k :=
    fun u w hadj ↦ by
      rw [inner_explicitVecFromBeta_of_adj hd hreg hg _ hadj, hval]
  exact ⟨β, hβ, hv, graphExpectedCut_eq_of_const_inner G hv hconst⟩

/-- **Theorem 1 (`thm:main`, `main.tex`, lines 328–341).**
Given a finite `d`-regular graph `G = (V, E)` with `m = |E|` and girth at least `2k` (`2 ≤ d`,
`2 ≤ k`), there exists an edge cut of `G` with size at least `(m / π) arccos(σ_{d,k})`, where
`σ_{d,k} ≤ closedFormInner d k < -(2 √(d - 1) / d) cos(π / (k + 1))`. -/
theorem theorem_main [DecidableRel G.Adj] [Fintype G.edgeSet] {d k : ℕ}
    (hd : 2 ≤ d) (hk : 2 ≤ k) (hreg : G.IsRegularOfDegree d) (hg : (2 * k : ℕ∞) ≤ G.egirth) :
    (∃ side : V → Bool, (G.edgeFinset.card : ℝ) / π * arccos (sigma d k) ≤ graphCutSize G side) ∧
      sigma d k ≤ closedFormInner d k ∧
      closedFormInner d k < pathBoundInner d k := by
  obtain ⟨β, -, -, hexp⟩ := exists_explicitVec_expectedCut_eq_sigma hd hk hreg hg
  obtain ⟨side, hcut⟩ := exists_graphCutSize_ge_expectedCut G (explicitVecFromBeta G d k ⇑β)
  rw [hexp] at hcut
  exact ⟨⟨side, hcut⟩, sigma_le_closedFormInner hd hk, closedFormInner_lt_pathBoundInner hd hk⟩

/-- Monotonicity chain for expected cut fractions (`main.tex`, lines 365–369):
`(1 / π) arccos(pathBoundInner d k) < closedFormCutFraction d k ≤ explicitCutFraction d k`. -/
theorem pathBound_lt_closedFormCutFraction_le_explicit {d k : ℕ} (hd : 2 ≤ d) (hk : 2 ≤ k) :
    arccos (pathBoundInner d k) / π < closedFormCutFraction d k ∧
      closedFormCutFraction d k ≤ explicitCutFraction d k := by
  rw [closedFormCutFraction_eq, explicitCutFraction_eq]
  have h1 : arccos (pathBoundInner d k) < arccos (closedFormInner d k) :=
    Real.strictAntiOn_arccos (closedFormInner_mem_Icc hd hk) (pathBoundInner_mem_Icc hd)
      (closedFormInner_lt_pathBoundInner hd hk)
  have h2 : arccos (closedFormInner d k) ≤ arccos (sigma d k) :=
    Real.strictAntiOn_arccos.antitoneOn (sigma_mem_Icc (by omega) (by omega))
      (closedFormInner_mem_Icc hd hk) (sigma_le_closedFormInner hd hk)
  exact ⟨div_lt_div_of_pos_right h1 Real.pi_pos, div_le_div_of_nonneg_right h2 Real.pi_pos.le⟩

/-- **Section 3 Optimality (`main.tex`, line 402):** among all radial / linear-factor-of-i.i.d.
unit vector assignments `explicitVec G k α` using parameters `{α_ℓ}_{ℓ=0}^{k-1}`, the optimal
explicit vector solution achieves the maximum Goemans–Williamson expected cut size. -/
theorem expectedCut_explicitVec_le_optimal [DecidableRel G.Adj] [Fintype G.edgeSet] {d k : ℕ}
    (hd : 2 ≤ d) (hk : 2 ≤ k) (hreg : G.IsRegularOfDegree d) (hg : (2 * k : ℕ∞) ≤ G.egirth)
    {α : Fin k → ℝ}
    (hunit : ∑ ℓ : Fin k,
      (if ℓ.1 = 0 then (1 : ℝ) else (d : ℝ) * ((d : ℝ) - 1) ^ (ℓ.1 - 1)) * (α ℓ) ^ 2 = 1) :
    graphExpectedCut G (explicitVec G k α) ≤
      (G.edgeFinset.card : ℝ) / π * arccos (sigma d k) := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  let β : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 fun ℓ : Fin k ↦
    if ℓ.1 = 0 then α ℓ else α ℓ * √((d : ℝ) * ((d : ℝ) - 1) ^ (ℓ.1 - 1))
  have hα_eq : betaToAlpha d k ⇑β = α := by
    funext ℓ
    rw [betaToAlpha_apply]
    dsimp only [β]
    split_ifs with h0
    · rfl
    · have hpos : 0 < (d : ℝ) * ((d : ℝ) - 1) ^ (ℓ.1 - 1) := by positivity
      have hs : √((d : ℝ) * ((d : ℝ) - 1) ^ (ℓ.1 - 1)) ≠ 0 := Real.sqrt_ne_zero'.mpr hpos
      field_simp [hs]
  have hβ_norm : ‖β‖ = 1 := by
    have hsq : ‖β‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, ← hunit]
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      rw [Real.norm_eq_abs, sq_abs]
      dsimp only [β]
      split_ifs with h0
      · ring
      · have hpos : 0 ≤ (d : ℝ) * ((d : ℝ) - 1) ^ (ℓ.1 - 1) := by positivity
        rw [mul_pow, Real.sq_sqrt hpos]
        ring
    nlinarith [norm_nonneg β]
  have hv_eq : explicitVec G k α = explicitVecFromBeta G d k ⇑β := by
    funext i
    rw [explicitVecFromBeta_eq, hα_eq]
  rw [hv_eq]
  have hv_norm : ∀ i, ‖explicitVecFromBeta G d k ⇑β i‖ = 1 :=
    norm_explicitVecFromBeta hd hreg hg hβ_norm
  have hconst : ∀ u w, G.Adj u w →
      ⟪explicitVecFromBeta G d k ⇑β u, explicitVecFromBeta G d k ⇑β w⟫ =
        dotProduct (⇑β) (matrixA d k *ᵥ ⇑β) :=
    fun u w hadj ↦ inner_explicitVecFromBeta_of_adj hd hreg hg _ hadj
  rw [graphExpectedCut_eq_of_const_inner G hv_norm hconst]
  have hle : sigma d k ≤ dotProduct (⇑β) (matrixA d k *ᵥ ⇑β) :=
    sigma_le_quadForm (by omega) hβ_norm
  have hmem : dotProduct (⇑β) (matrixA d k *ᵥ ⇑β) ∈ Set.Icc (-1 : ℝ) 1 := by
    have habs := abs_quadForm_matrixA_le (by omega : 1 ≤ d) β
    rw [hβ_norm, one_pow] at habs
    exact abs_le.mp habs
  have harccos : arccos (dotProduct (⇑β) (matrixA d k *ᵥ ⇑β)) ≤ arccos (sigma d k) :=
    Real.strictAntiOn_arccos.antitoneOn (sigma_mem_Icc (by omega) (by omega)) hmem hle
  have hm_nonneg : 0 ≤ (G.edgeFinset.card : ℝ) / π := by positivity
  exact mul_le_mul_of_nonneg_left harccos hm_nonneg

/-- As `d → ∞`, the off-diagonal difference `paramA d - paramB d` between `A_k` and `B_k` tends
to `0` (`main.tex`, line 373). -/
theorem tendsto_paramA_sub_paramB :
    Tendsto (fun d : ℕ ↦ paramA d - paramB d) atTop (𝓝 0) := by
  have hbound : ∀ d : ℕ, 1 ≤ d →
      0 ≤ paramA d - paramB d ∧ paramA d - paramB d ≤ 1 / (d : ℝ) := fun d hd ↦ by
    have hlt := paramB_lt_paramA hd
    refine ⟨by linarith, ?_⟩
    rw [paramA_eq, paramB_eq]
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have hd0 : (0 : ℝ) < d := by linarith
    have h1 : 1 / √(d : ℝ) - √((d : ℝ) - 1) / (d : ℝ) =
        (√(d : ℝ) - √((d : ℝ) - 1)) / (d : ℝ) := by
      have hsq : √(d : ℝ) * √(d : ℝ) = (d : ℝ) := Real.mul_self_sqrt hd0.le
      have hsd_ne : √(d : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr hd0
      field_simp [hd0.ne', hsd_ne]
      nlinarith [hsq]
    rw [h1]
    refine div_le_div_of_nonneg_right ?_ hd0.le
    have hdiff : (√(d : ℝ) - √((d : ℝ) - 1)) * (√(d : ℝ) + √((d : ℝ) - 1)) = 1 := by
      have hsq1 : √(d : ℝ) ^ 2 = (d : ℝ) := Real.sq_sqrt hd0.le
      have hsq2 : √((d : ℝ) - 1) ^ 2 = (d : ℝ) - 1 := Real.sq_sqrt (by linarith)
      nlinarith [hsq1, hsq2]
    have hsum_ge : 1 ≤ √(d : ℝ) + √((d : ℝ) - 1) := by
      have hge1 : 1 ≤ √(d : ℝ) := by
        calc (1 : ℝ) = √1 := Real.sqrt_one.symm
          _ ≤ √(d : ℝ) := Real.sqrt_le_sqrt hd1
      linarith [Real.sqrt_nonneg ((d : ℝ) - 1)]
    nlinarith
  refine squeeze_zero' ?_ ?_ tendsto_one_div_atTop_nhds_zero_nat
  · exact Filter.eventually_atTop.mpr ⟨1, fun d hd ↦ (hbound d hd).1⟩
  · exact Filter.eventually_atTop.mpr ⟨1, fun d hd ↦ (hbound d hd).2⟩

end MainTheoremSection

end Papers.arxiv_2108_12477
