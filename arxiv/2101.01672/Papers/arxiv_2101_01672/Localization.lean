module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcel Filoche, Svitlana Mayboroda, Terence
   Tao, "The effective potential of an $M$-matrix", arXiv:2101.01672,
   https://arxiv.org/abs/2101.01672, DOI: https://doi.org/10.1063/5.0042629. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_01672.Defs

import Papers.arxiv_2101_01672.DoubleCommutator

/-!
# Agmon Exponential Localization for Symmetric Z-Matrices and Nonsingular M-Matrices

Exponential localization estimates in Agmon distance for local and global eigenvectors of real
symmetric Z-matrices and nonsingular M-matrices (`arXiv:2101.01672`):

1. **Classical potential-well finite set**: `wellFinset` packages `wellSet` as a
   `Finset` without leaking decidability hypotheses onto downstream theorem signatures.
2. **Double-commutator local-eigenvector inequality**: for any local eigenvector `φ` of a symmetric
   Z-matrix `A` on `Dᶜ` with eigenvalue `E`, any strictly positive vector `u`, and any diagonal
   weight `g`, `sum_sq_mul_effectivePotential_sub_le` bounds the effective-potential
   weighted sum `∑ k, φ_k ^ 2 * g_k ^ 2 * (effectivePotential A u k - E)` by the off-diagonal
   Dirichlet energy `-(1 / 2) * ∑_{i, j ≠ i} A i j * φ_i * φ_j * (g_i - g_j) ^ 2`.
3. **Connected-component finiteness of Agmon distance**: whenever `φ_k ≠ 0` and `E ≤ Ebar`,
   `agmonSetDist_ne_top_of_isLocalEigenvector` proves that `k` lies at finite Agmon distance
   from the active well set `wellSet A u Ebar \ D` (in particular,
   `wellSet_diff_nonempty_of_isLocalEigenvector` ensures `(wellSet A u Ebar \ D).Nonempty`
   whenever `φ ≠ 0`).
4. **Agmon exponential localization**: combining the double-commutator estimate with Bernoulli's
   inequality along Agmon metric edges and connectivity Schur test bounds yields the local
   two-term localization estimate `agmon_exponential_localization_local`, its normalized
   global specialization `agmon_exponential_localization_global`, the localization
   landscape specialization `agmon_exponential_localization_landscape` for symmetric
   nonsingular M-matrices, and the real sublevel-set tail estimate
   `sum_sq_le_of_agmonSetDist_ge`.

## Main declarations

* `wellFinset`, `wellFinset_def`, `mem_wellFinset_iff`.
* `sum_sq_mul_effectivePotential_sub_le`.
* `agmonSetDist_ne_top_of_isLocalEigenvector`,
  `wellSet_diff_nonempty_of_isLocalEigenvector`.
* `agmon_exponential_localization_local`, `agmon_exponential_localization_global`,
  `agmon_exponential_localization_landscape`, `sum_sq_le_of_agmonSetDist_ge`.

## Source correspondence

Corresponds to `Filoche-Mayboroda-Tao-arXiv-v2.tex`:
* `` (`Finset` packaging of `K_E`): `wellFinset`,
  `wellFinset_def`, `mem_wellFinset_iff`.
* `` (``): `sum_sq_mul_effectivePotential_sub_le`.
* `` (``, ``, ``, ``):
  `agmonSetDist_ne_top_of_isLocalEigenvector`,
  `wellSet_diff_nonempty_of_isLocalEigenvector`,
  `agmon_exponential_localization_local`,
  `agmon_exponential_localization_global`,
  `sum_sq_le_of_agmonSetDist_ge`.
* ``: `agmon_exponential_localization_landscape`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2101_01672

open scoped InnerProductSpace Matrix ENNReal NNReal RealInnerProductSpace
open Real Matrix

/-! ### 1. Classical `Finset` wrapper for potential wells -/

section WellFinset

variable {ι : Type*} [Fintype ι]

/-- Classical `Finset` of indices belonging to the potential well `wellSet A u E`. -/
noncomputable def wellFinset (A : Matrix ι ι ℝ) (u : ι → ℝ) (E : ℝ) : Finset ι := by
  classical exact Finset.univ.filter (· ∈ wellSet A u E)

/-- Definitional expansion of `wellFinset`. -/
theorem wellFinset_def (A : Matrix ι ι ℝ) (u : ι → ℝ) (E : ℝ) :
    wellFinset A u E = (by classical exact Finset.univ.filter (· ∈ wellSet A u E)) := by
  rfl

/-- Membership in `wellFinset A u E` is equivalent to membership in
`wellSet A u E`. -/
@[simp, grind =]
theorem mem_wellFinset_iff {A : Matrix ι ι ℝ} {u : ι → ℝ} {E : ℝ} {i : ι} :
    i ∈ wellFinset A u E ↔ i ∈ wellSet A u E := by
  classical simp [wellFinset]

end WellFinset

/-! ### 2. Double-commutator inequality for local eigenvectors -/

section DoubleCommutatorInequality

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Double-commutator effective-potential inequality for local eigenvectors**: if `A` is a real
symmetric Z-matrix, `φ` is a local eigenvector of `A` on `Dᶜ` with eigenvalue `E`, `u` has strictly
positive coordinates, and `g : ι → ℝ` is any weight, then the weighted effective-potential sum
`∑ k, (φ k) ^ 2 * (g k) ^ 2 * (effectivePotential A u k - E)` is bounded above by
`-(1 / 2) * ∑ i, ∑ j ≠ i, A i j * φ i * φ j * (g i - g j) ^ 2`. -/
theorem sum_sq_mul_effectivePotential_sub_le {A : Matrix ι ι ℝ} (hSymm : A.IsSymm)
    (hZ : A.IsZMatrix) {D : Set ι} {E : ℝ} {φ : EuclideanSpace ℝ ι}
    (hφ : IsLocalEigenvector A Dᶜ E φ) {u : ι → ℝ} (hu : ∀ i, 0 < u i) (g : ι → ℝ) :
    ∑ k : ι, (φ.ofLp k) ^ 2 * (g k) ^ 2 * (effectivePotential A u k - E) ≤
      -(1 / 2 : ℝ) *
        ∑ i : ι, ∑ j ∈ Finset.univ.filter (· ≠ i),
          A i j * φ.ofLp i * φ.ofLp j * (g i - g j) ^ 2 := by
  let ψ : ι → ℝ := fun i ↦ φ.ofLp i / u i
  let Ψ : Matrix ι ι ℝ := diagonal ψ
  let G : Matrix ι ι ℝ := diagonal g
  let uLp : EuclideanSpace ℝ ι := WithLp.toLp 2 u
  have hΨ : Ψ.IsSymm := isSymm_diagonal ψ
  have hG : G.IsSymm := isSymm_diagonal g
  have hcomm : Ψ * G = G * Ψ := by
    simp only [Ψ, G, diagonal_mul_diagonal]
    congr 1; ext i; exact mul_comm _ _
  have hΨu : toEuclideanLin Ψ uLp = φ := by
    ext i
    simp only [Ψ, ψ, uLp, ofLp_toLpLin, toLin'_apply, mulVec_diagonal]
    exact div_mul_cancel₀ (φ.ofLp i) (hu i).ne'
  have hGΨu : toEuclideanLin (G * Ψ) uLp = toEuclideanLin G φ := by
    rw [toLpLin_mul_same, LinearMap.comp_apply, hΨu]
  have hdc := inner_commutator_eq_half_sub hSymm hΨ hG hcomm uLp
  rw [hGΨu, hΨu] at hdc
  have hGΨ_diag : G * Ψ = diagonal (fun i ↦ g i * ψ i) := diagonal_mul_diagonal g ψ
  have hnonpos : ⟪toEuclideanLin ⁅⁅A, G * Ψ⁆, G * Ψ⁆ uLp, uLp⟫_ℝ ≤ 0 := by
    rw [hGΨ_diag]
    exact inner_doubleCommutator_diagonal_nonpos hZ (fun i ↦ g i * ψ i)
      (Or.inl fun i ↦ (hu i).le)
  have hrhs :
      ⟪toEuclideanLin ⁅⁅A, G⁆, G⁆ φ, φ⟫_ℝ =
        ∑ i : ι, ∑ j ∈ Finset.univ.filter (· ≠ i),
          A i j * φ.ofLp i * φ.ofLp j * (g i - g j) ^ 2 :=
    inner_doubleCommutator_diagonal_eq A g φ
  have hlhs :
      ⟪toEuclideanLin G (toEuclideanLin ⁅Ψ, A⁆ uLp), toEuclideanLin G φ⟫_ℝ =
        ∑ k : ι, (φ.ofLp k) ^ 2 * (g k) ^ 2 * (effectivePotential A u k - E) := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    let y : EuclideanSpace ℝ ι := toEuclideanLin ⁅Ψ, A⁆ uLp
    have hy : y.ofLp k = ψ k * (A *ᵥ u) k - (A *ᵥ φ.ofLp) k := by
      have hsub : (⁅Ψ, A⁆ : Matrix ι ι ℝ) = Ψ * A - A * Ψ := Ring.lie_def Ψ A
      have hΨu_ofLp : Ψ *ᵥ u = φ.ofLp := congrArg WithLp.ofLp hΨu
      change (⁅Ψ, A⁆ *ᵥ u) k = _
      rw [hsub, sub_mulVec, Pi.sub_apply, ← mulVec_mulVec, ← mulVec_mulVec, hΨu_ofLp]
      simp only [Ψ, mulVec_diagonal]
    have hG1 : (toEuclideanLin G y).ofLp k = g k * (ψ k * (A *ᵥ u) k - (A *ᵥ φ.ofLp) k) := by
      change (diagonal g *ᵥ y.ofLp) k = _
      rw [mulVec_diagonal, hy]
    have hG2 : (toEuclideanLin G φ).ofLp k = g k * φ.ofLp k := by
      change (diagonal g *ᵥ φ.ofLp) k = _
      rw [mulVec_diagonal]
    simp only [RCLike.inner_apply, conj_trivial]
    change (toEuclideanLin G φ).ofLp k * (toEuclideanLin G y).ofLp k = _
    rw [hG1, hG2]
    by_cases hk : k ∈ Dᶜ
    · have hAφ : (A *ᵥ φ.ofLp) k = E * φ.ofLp k := hφ.mulVec_apply_of_mem hk
      have hψAu : ψ k * (A *ᵥ u) k = φ.ofLp k * effectivePotential A u k := by
        rw [effectivePotential_apply]
        simp only [ψ]
        ring
      rw [hAφ, hψAu]
      ring
    · have hφ0 : φ.ofLp k = 0 := hφ.ofLp_eq_zero_of_notMem hk
      simp [hφ0]
  linarith

end DoubleCommutatorInequality

/-! ### 3. Connected-component finiteness of Agmon distance -/

section AgmonFiniteness

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma isLocalEigenvector_compl_union_compl_of_apply_eq_zero {A : Matrix ι ι ℝ}
    {D C : Set ι} {E : ℝ} {φ : EuclideanSpace ℝ ι} (hφ : IsLocalEigenvector A Dᶜ E φ)
    (hC : ∀ i ∈ C, ∀ j ∉ C, A i j = 0) :
    IsLocalEigenvector A (D ∪ Cᶜ)ᶜ E (restrictVec C φ) := by
  classical
  let M : Set ι := (D ∪ Cᶜ)ᶜ
  let χ : EuclideanSpace ℝ ι := restrictVec C φ
  have hmem_M : ∀ {i : ι}, i ∈ M ↔ i ∉ D ∧ i ∈ C := by
    intro i; simp [M]
  have hχ_zero : ∀ i ∉ M, χ.ofLp i = 0 := by
    intro i hi
    by_cases hiC : i ∈ C
    · have hiD : i ∉ Dᶜ := by
        intro hiDc
        exact hi (hmem_M.mpr ⟨hiDc, hiC⟩)
      rw [restrictVec_ofLp_of_mem φ hiC, hφ.ofLp_eq_zero_of_notMem hiD]
    · exact restrictVec_ofLp_of_notMem φ hiC
  refine isLocalEigenvector_iff.mpr ⟨?_, ?_⟩
  · ext i
    by_cases hi : i ∈ M
    · exact restrictVec_ofLp_of_mem χ hi
    · rw [restrictVec_ofLp_of_notMem χ hi, hχ_zero i hi]
  · ext i
    simp only [ofLp_toLpLin, toLin'_apply, mulVec, dotProduct, PiLp.smul_apply, smul_eq_mul]
    by_cases hi : i ∈ M
    · obtain ⟨hiD, hiC⟩ := hmem_M.mp hi
      have hsum :
          ∑ j : ι, restrictMatrix A M i j * χ.ofLp j = ∑ j : ι, A i j * φ.ofLp j := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [restrictMatrix_apply]
        by_cases hj : j ∈ M
        · obtain ⟨-, hjC⟩ := hmem_M.mp hj
          simp [hi, hj, χ, restrictVec_ofLp_of_mem φ hjC]
        · simp only [hi, hj, and_false, ↓reduceIte, zero_mul]
          by_cases hjC : j ∈ C
          · have hjD : j ∉ Dᶜ := fun hjDc ↦ hj (hmem_M.mpr ⟨hjDc, hjC⟩)
            rw [hφ.ofLp_eq_zero_of_notMem hjD, mul_zero]
          · rw [hC i hiC j hjC, zero_mul]
      rw [hsum]
      have heig : (A *ᵥ φ.ofLp) i = E * φ.ofLp i := hφ.mulVec_apply_of_mem hiD
      simpa [mulVec, dotProduct, χ, restrictVec_ofLp_of_mem φ hiC] using heig
    · have hsum : ∑ j : ι, restrictMatrix A M i j * χ.ofLp j = 0 := by
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [restrictMatrix_apply]
        simp [hi]
      rw [hsum, hχ_zero i hi, mul_zero]

/-- **Connected-component finiteness of point-to-set Agmon distance**: if `φ` is a local
eigenvector of a symmetric Z-matrix `A` on `Dᶜ` with eigenvalue `E ≤ Ebar`, `u > 0`, and
`φ k ≠ 0`, then `agmonSetDist A u Ebar k (wellSet A u Ebar \ D)` is finite (`≠ ⊤`). -/
theorem agmonSetDist_ne_top_of_isLocalEigenvector {A : Matrix ι ι ℝ} (hSymm : A.IsSymm)
    (hZ : A.IsZMatrix) {D : Set ι} {E Ebar : ℝ} (hE : E ≤ Ebar)
    {φ : EuclideanSpace ℝ ι} (hφ : IsLocalEigenvector A Dᶜ E φ) {u : ι → ℝ}
    (hu : ∀ i, 0 < u i) {k : ι} (hk : φ.ofLp k ≠ 0) :
    agmonSetDist A u Ebar k (wellSet A u Ebar \ D) ≠ ⊤ := by
  intro htop
  have hkD : k ∉ D := fun hk_in_D ↦ hk (hφ.ofLp_eq_zero_of_notMem (by simpa using hk_in_D))
  let C : Set ι := {j : ι | agmonDist A u Ebar k j ≠ ⊤}
  have hkC : k ∈ C := by simp [C]
  have hC_cut : ∀ i ∈ C, ∀ j ∉ C, A i j = 0 := by
    intro i hi j hj
    by_contra hij
    have hedge : agmonDist A u Ebar i j < ⊤ :=
      (agmonDist_le_agmonEdgeWeight u Ebar hij).trans_lt
        (lt_top_iff_ne_top.mpr (agmonEdgeWeight_ne_top A u Ebar i j))
    have hki : agmonDist A u Ebar k i < ⊤ := lt_top_iff_ne_top.mpr hi
    have hkj : agmonDist A u Ebar k j ≠ ⊤ :=
      lt_top_iff_ne_top.mp
        ((agmonDist_triangle A u Ebar k i j).trans_lt (ENNReal.add_lt_top.mpr ⟨hki, hedge⟩))
    exact hj hkj
  let χ : EuclideanSpace ℝ ι := restrictVec C φ
  have hχ : IsLocalEigenvector A (D ∪ Cᶜ)ᶜ E χ :=
    isLocalEigenvector_compl_union_compl_of_apply_eq_zero hφ hC_cut
  have hcor := sum_sq_mul_effectivePotential_sub_le hSymm hZ hχ hu (fun _ ↦ 1)
  have hrhs_zero :
      -(1 / 2 : ℝ) *
          ∑ i : ι, ∑ j ∈ Finset.univ.filter (· ≠ i),
            A i j * χ.ofLp i * χ.ofLp j * ((1 : ℝ) - 1) ^ 2 = 0 := by
    simp
  rw [hrhs_zero] at hcor
  have hterm_nonneg :
      ∀ j : ι, 0 ≤ (χ.ofLp j) ^ 2 * (1 : ℝ) ^ 2 * (effectivePotential A u j - E) := by
    intro j
    by_cases hj : j ∈ (D ∪ Cᶜ)ᶜ
    · have hjD : j ∉ D := fun hj_in ↦ hj (Or.inl hj_in)
      have hjC : j ∈ C := by
        by_contra hj_notC
        exact hj (Or.inr hj_notC)
      have hj_not_well : j ∉ wellSet A u Ebar := by
        intro hj_well
        have hle := agmonSetDist_le_of_mem A u Ebar k
          (M := wellSet A u Ebar \ D) ⟨hj_well, hjD⟩
        rw [htop] at hle
        exact hjC (top_le_iff.mp hle)
      have hpot_gt : Ebar < effectivePotential A u j := notMem_wellSet_iff.mp hj_not_well
      exact mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (by linarith)
    · rw [hχ.ofLp_eq_zero_of_notMem hj]
      simp
  have hk_not_well : k ∉ wellSet A u Ebar := by
    intro hk_well
    have hzero := agmonSetDist_eq_zero_of_mem A u Ebar
      (M := wellSet A u Ebar \ D) ⟨hk_well, hkD⟩
    rw [hzero] at htop
    exact ENNReal.zero_ne_top htop
  have hk_pot_gt : Ebar < effectivePotential A u k := notMem_wellSet_iff.mp hk_not_well
  have hχk : χ.ofLp k = φ.ofLp k := restrictVec_ofLp_of_mem φ hkC
  have hk_pos : 0 < (χ.ofLp k) ^ 2 * (1 : ℝ) ^ 2 * (effectivePotential A u k - E) := by
    rw [hχk, one_pow, mul_one]
    exact mul_pos (sq_pos_of_ne_zero hk) (by linarith)
  have hsum_pos : 0 < ∑ j : ι, (χ.ofLp j) ^ 2 * (1 : ℝ) ^ 2 * (effectivePotential A u j - E) :=
    lt_of_lt_of_le hk_pos
      (Finset.single_le_sum (fun j _ ↦ hterm_nonneg j) (Finset.mem_univ k))
  linarith

/-- Any nonzero local eigenvector `φ` of a symmetric Z-matrix `A` on `Dᶜ` with eigenvalue
`E ≤ Ebar` and `u > 0` forces `(wellSet A u Ebar \ D).Nonempty`. -/
theorem wellSet_diff_nonempty_of_isLocalEigenvector {A : Matrix ι ι ℝ} (hSymm : A.IsSymm)
    (hZ : A.IsZMatrix) {D : Set ι} {E Ebar : ℝ} (hE : E ≤ Ebar)
    {φ : EuclideanSpace ℝ ι} (hφ : IsLocalEigenvector A Dᶜ E φ) (hφ0 : φ ≠ 0)
    {u : ι → ℝ} (hu : ∀ i, 0 < u i) :
    (wellSet A u Ebar \ D).Nonempty := by
  have hex : ∃ k : ι, φ.ofLp k ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hφ0
    ext k
    exact hall k
  obtain ⟨k, hk⟩ := hex
  have hne_top := agmonSetDist_ne_top_of_isLocalEigenvector hSymm hZ hE hφ hu hk
  rw [Set.nonempty_iff_ne_empty]
  intro hemp
  rw [hemp, agmonSetDist_empty] at hne_top
  exact hne_top rfl

end AgmonFiniteness

/-! ### 4. Agmon exponential localization and sublevel-set tail bounds -/

section LocalWeightHelpers

private lemma exp_sub_sq_le_of_sub_le_log {α r₁ r₂ x : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (hx : 0 ≤ x) (hle : r₂ ≤ r₁) (hdiff : r₁ - r₂ ≤ log (1 + x)) :
    (exp (α * r₁) - exp (α * r₂)) ^ 2 ≤ (α * x) ^ 2 * exp (α * r₁) * exp (α * r₂) := by
  have hexp_le : exp (α * r₂) ≤ exp (α * r₁) :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_left hle hα₀)
  have hfac : exp (α * r₁) - exp (α * r₂) = exp (α * r₂) * (exp (α * (r₁ - r₂)) - 1) := by
    rw [mul_sub, mul_one, ← exp_add]
    ring_nf
  have h1x : 0 < 1 + x := by linarith
  have hpow : exp (α * (r₁ - r₂)) - 1 ≤ α * x :=
    calc
      exp (α * (r₁ - r₂)) - 1 ≤ exp (α * log (1 + x)) - 1 :=
        sub_le_sub_right (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hdiff hα₀)) 1
      _ = (1 + x) ^ α - 1 := by rw [rpow_def_of_pos h1x, mul_comm]
      _ ≤ α * x := rpow_one_add_sub_one_le hx hα₀ hα₁
  have hdiff_le : exp (α * r₁) - exp (α * r₂) ≤ exp (α * r₂) * (α * x) := by
    rw [hfac]
    exact mul_le_mul_of_nonneg_left hpow (exp_pos _).le
  have hdiff_nonneg : 0 ≤ exp (α * r₁) - exp (α * r₂) := sub_nonneg.mpr hexp_le
  calc
    (exp (α * r₁) - exp (α * r₂)) ^ 2
      ≤ (exp (α * r₂) * (α * x)) ^ 2 := sq_le_sq' (by linarith) hdiff_le
    _ = (exp (α * r₂) * (α * x) ^ 2) * exp (α * r₂) := by ring
    _ ≤ (exp (α * r₂) * (α * x) ^ 2) * exp (α * r₁) :=
      mul_le_mul_of_nonneg_left hexp_le (mul_nonneg (exp_pos _).le (sq_nonneg _))
    _ = (α * x) ^ 2 * exp (α * r₁) * exp (α * r₂) := by ring

variable {ι : Type*} [Fintype ι]

private noncomputable def localWeight (A : Matrix ι ι ℝ) (u : ι → ℝ) (Ebar α : ℝ)
    (M : Set ι) (i : ι) : ℝ := by
  classical
  exact if i ∈ M ∨ agmonSetDist A u Ebar i M = ⊤ then 0
    else exp (α * (agmonSetDist A u Ebar i M).toReal)

private lemma localWeight_nonneg (A : Matrix ι ι ℝ) (u : ι → ℝ) (Ebar α : ℝ)
    (M : Set ι) (i : ι) : 0 ≤ localWeight A u Ebar α M i := by
  classical
  simp only [localWeight]
  split_ifs
  · exact le_rfl
  · exact (exp_pos _).le

private lemma localWeight_of_mem (A : Matrix ι ι ℝ) (u : ι → ℝ) (Ebar α : ℝ)
    {M : Set ι} {i : ι} (hi : i ∈ M) : localWeight A u Ebar α M i = 0 := by
  classical simp [localWeight, hi]

private lemma localWeight_of_eq_top (A : Matrix ι ι ℝ) (u : ι → ℝ) (Ebar α : ℝ)
    {M : Set ι} {i : ι} (hd : agmonSetDist A u Ebar i M = ⊤) :
    localWeight A u Ebar α M i = 0 := by
  classical simp [localWeight, hd]

private lemma localWeight_of_notMem_of_ne_top (A : Matrix ι ι ℝ) (u : ι → ℝ) (Ebar α : ℝ)
    {M : Set ι} {i : ι} (hi : i ∉ M) (hd : agmonSetDist A u Ebar i M ≠ ⊤) :
    localWeight A u Ebar α M i = exp (α * (agmonSetDist A u Ebar i M).toReal) := by
  classical simp [localWeight, hi, hd]

private lemma agmonSetDist_eq_top_of_apply_ne_zero {A : Matrix ι ι ℝ} {u : ι → ℝ} {Ebar : ℝ}
    {M : Set ι} {i j : ι} (hij : A i j ≠ 0) (hd : agmonSetDist A u Ebar i M = ⊤) :
    agmonSetDist A u Ebar j M = ⊤ := by
  by_contra hdj
  have hedge : agmonDist A u Ebar i j < ⊤ :=
    (agmonDist_le_agmonEdgeWeight u Ebar hij).trans_lt
      (lt_top_iff_ne_top.mpr (agmonEdgeWeight_ne_top A u Ebar i j))
  have hlt : agmonSetDist A u Ebar i M < ⊤ :=
    (agmonSetDist_le_agmonDist_add A u Ebar i j M).trans_lt
      (ENNReal.add_lt_top.mpr ⟨hedge, lt_top_iff_ne_top.mpr hdj⟩)
  exact hlt.ne hd

private lemma localWeight_cut_eq_one {A : Matrix ι ι ℝ} {u : ι → ℝ} {Ebar : ℝ} (α : ℝ)
    {M : Set ι} (hM : M ⊆ wellSet A u Ebar) {i j : ι} (hi : i ∉ M) (hj : j ∈ M)
    (hij : A i j ≠ 0) :
    localWeight A u Ebar α M i = 1 := by
  have hd_zero : agmonSetDist A u Ebar i M = 0 := by
    refine le_antisymm ?_ zero_le
    calc
      agmonSetDist A u Ebar i M ≤ agmonDist A u Ebar i j := agmonSetDist_le_of_mem A u Ebar i hj
      _ ≤ agmonEdgeWeight A u Ebar i j := agmonDist_le_agmonEdgeWeight u Ebar hij
      _ = 0 := agmonEdgeWeight_eq_zero_of_mem_wellSet_right i (hM hj)
  rw [localWeight_of_notMem_of_ne_top A u Ebar α hi (by simp [hd_zero])]
  simp [hd_zero]

private lemma toReal_agmonSetDist_sub_le_log {A : Matrix ι ι ℝ} {u : ι → ℝ} {Ebar : ℝ}
    {M : Set ι} {a b : ι} (hab : A a b ≠ 0) (hdb : agmonSetDist A u Ebar b M ≠ ⊤) :
    (agmonSetDist A u Ebar a M).toReal - (agmonSetDist A u Ebar b M).toReal ≤
      log (1 +
        sqrt (sqrt (shiftedPotential A u Ebar a * shiftedPotential A u Ebar b) / |A a b|)) := by
  let s : ℝ := sqrt (sqrt (shiftedPotential A u Ebar a * shiftedPotential A u Ebar b) / |A a b|)
  let L : ℝ := log (1 + s)
  have hs_nonneg : 0 ≤ s := sqrt_nonneg _
  have hL_nonneg : 0 ≤ L := log_nonneg (by linarith)
  have hle_enn : agmonSetDist A u Ebar a M ≤ ENNReal.ofReal L + agmonSetDist A u Ebar b M :=
    (agmonSetDist_le_agmonDist_add A u Ebar a b M).trans
      (add_le_add (agmonDist_le_of_apply_ne_zero u Ebar hab) le_rfl)
  have hrhs_ne_top : ENNReal.ofReal L + agmonSetDist A u Ebar b M ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, hdb⟩
  have htoReal := ENNReal.toReal_mono hrhs_ne_top hle_enn
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top hdb, ENNReal.toReal_ofReal hL_nonneg] at htoReal
  linarith

private lemma mul_localWeight_sub_sq_le_of_notMem {A : Matrix ι ι ℝ} (hSymm : A.IsSymm)
    {u : ι → ℝ} {Ebar α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) {M : Set ι} {i j : ι}
    (hi : i ∉ M) (hj : j ∉ M) (hij : A i j ≠ 0) :
    |A i j| * (localWeight A u Ebar α M i - localWeight A u Ebar α M j) ^ 2 ≤
      α ^ 2 * (localWeight A u Ebar α M i * sqrt (shiftedPotential A u Ebar i)) *
        (localWeight A u Ebar α M j * sqrt (shiftedPotential A u Ebar j)) := by
  by_cases hdi : agmonSetDist A u Ebar i M = ⊤
  · have hdj : agmonSetDist A u Ebar j M = ⊤ := agmonSetDist_eq_top_of_apply_ne_zero hij hdi
    rw [localWeight_of_eq_top A u Ebar α hdi, localWeight_of_eq_top A u Ebar α hdj]
    simp
  · have hji : A j i ≠ 0 := by rwa [hSymm.apply i j]
    have hdj : agmonSetDist A u Ebar j M ≠ ⊤ := fun htop ↦
      hdi (agmonSetDist_eq_top_of_apply_ne_zero hji htop)
    rw [localWeight_of_notMem_of_ne_top A u Ebar α hi hdi,
      localWeight_of_notMem_of_ne_top A u Ebar α hj hdj]
    let vi : ℝ := shiftedPotential A u Ebar i
    let vj : ℝ := shiftedPotential A u Ebar j
    let x : ℝ := sqrt (sqrt (vi * vj) / |A i j|)
    have hvi : 0 ≤ vi := shiftedPotential_nonneg A u Ebar i
    have hvj : 0 ≤ vj := shiftedPotential_nonneg A u Ebar j
    have hx : 0 ≤ x := sqrt_nonneg _
    let ri : ℝ := (agmonSetDist A u Ebar i M).toReal
    let rj : ℝ := (agmonSetDist A u Ebar j M).toReal
    have hexp_sq :
        (exp (α * ri) - exp (α * rj)) ^ 2 ≤
          (α * x) ^ 2 * exp (α * ri) * exp (α * rj) := by
      rcases le_total rj ri with hle | hle
      · exact exp_sub_sq_le_of_sub_le_log hα₀ hα₁ hx hle (toReal_agmonSetDist_sub_le_log hij hdj)
      · have hsymm_x :
            sqrt (sqrt (vj * vi) / |A j i|) = x := by
          simp only [x, mul_comm vj vi, hSymm.apply i j]
        have hdiff_ji : rj - ri ≤ log (1 + x) := by
          have hraw := toReal_agmonSetDist_sub_le_log hji hdi
          change rj - ri ≤ log (1 + sqrt (sqrt (vj * vi) / |A j i|)) at hraw
          rwa [hsymm_x] at hraw
        have hswap := exp_sub_sq_le_of_sub_le_log hα₀ hα₁ hx hle hdiff_ji
        calc
          (exp (α * ri) - exp (α * rj)) ^ 2 = (exp (α * rj) - exp (α * ri)) ^ 2 := by ring
          _ ≤ (α * x) ^ 2 * exp (α * rj) * exp (α * ri) := hswap
          _ = (α * x) ^ 2 * exp (α * ri) * exp (α * rj) := by ring
    have hAx2 : |A i j| * x ^ 2 = sqrt vi * sqrt vj := by
      have hA_pos : 0 < |A i j| := abs_pos.mpr hij
      have hquot_nonneg : 0 ≤ sqrt (vi * vj) / |A i j| := div_nonneg (sqrt_nonneg _) hA_pos.le
      calc
        |A i j| * x ^ 2 = |A i j| * (sqrt (vi * vj) / |A i j|) := by
          rw [sq_sqrt hquot_nonneg]
        _ = sqrt (vi * vj) := mul_div_cancel₀ _ hA_pos.ne'
        _ = sqrt vi * sqrt vj := sqrt_mul hvi vj
    calc
      |A i j| * (exp (α * ri) - exp (α * rj)) ^ 2
        ≤ |A i j| * ((α * x) ^ 2 * exp (α * ri) * exp (α * rj)) :=
          mul_le_mul_of_nonneg_left hexp_sq (abs_nonneg _)
      _ = α ^ 2 * exp (α * ri) * exp (α * rj) * (|A i j| * x ^ 2) := by ring
      _ = α ^ 2 * (exp (α * ri) * sqrt vi) * (exp (α * rj) * sqrt vj) := by
          rw [hAx2]; ring

end LocalWeightHelpers

section ExponentialLocalization

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma localWeight_edge_bound {A : Matrix ι ι ℝ} (hSymm : A.IsSymm) {u : ι → ℝ}
    {Ebar : ℝ} {M : Set ι} (hM : M ⊆ wellSet A u Ebar) {S : Finset ι}
    (hSM : ∀ x, x ∈ S ↔ x ∈ M) (φ : EuclideanSpace ℝ ι) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    {i j : ι} (hij : A i j ≠ 0) :
    |A i j| * |φ.ofLp i| * |φ.ofLp j| *
        (localWeight A u Ebar α M i - localWeight A u Ebar α M j) ^ 2 ≤
      α ^ 2 *
          (|(|φ.ofLp i| * localWeight A u Ebar α M i * sqrt (shiftedPotential A u Ebar i))| *
            |(|φ.ofLp j| * localWeight A u Ebar α M j * sqrt (shiftedPotential A u Ebar j))|) +
        if (i ∈ S ∧ j ∉ S) ∨ (i ∉ S ∧ j ∈ S) then |A i j| * |φ.ofLp i| * |φ.ofLp j|
        else 0 := by
  let g : ι → ℝ := localWeight A u Ebar α M
  let v : ι → ℝ := shiftedPotential A u Ebar
  let w : ι → ℝ := fun k ↦ |φ.ofLp k| * g k * sqrt (v k)
  have hw_nonneg : ∀ k : ι, 0 ≤ w k := fun k ↦
    mul_nonneg (mul_nonneg (abs_nonneg _) (localWeight_nonneg A u Ebar α M k)) (sqrt_nonneg _)
  have hnonneg_first : 0 ≤ α ^ 2 * (|w i| * |w j|) :=
    mul_nonneg (sq_nonneg _) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  by_cases hiS : i ∈ S
  · have hiM : i ∈ M := (hSM i).mp hiS
    by_cases hjS : j ∈ S
    · have hjM : j ∈ M := (hSM j).mp hjS
      have hcond : ¬ ((i ∈ S ∧ j ∉ S) ∨ (i ∉ S ∧ j ∈ S)) := by simp [hiS, hjS]
      rw [ite_eq_right hcond, add_zero, localWeight_of_mem A u Ebar α hiM,
        localWeight_of_mem A u Ebar α hjM]
      simp
    · have hjM : j ∉ M := mt (hSM j).mpr hjS
      have hji : A j i ≠ 0 := by rwa [hSymm.apply i j]
      have hgj : localWeight A u Ebar α M j = 1 := localWeight_cut_eq_one α hM hjM hiM hji
      have hgi : localWeight A u Ebar α M i = 0 := localWeight_of_mem A u Ebar α hiM
      have hcond : (i ∈ S ∧ j ∉ S) ∨ (i ∉ S ∧ j ∈ S) := Or.inl ⟨hiS, hjS⟩
      rw [ite_eq_left hcond, hgi, hgj]
      simp
  · have hiM : i ∉ M := mt (hSM i).mpr hiS
    by_cases hjS : j ∈ S
    · have hjM : j ∈ M := (hSM j).mp hjS
      have hgi : localWeight A u Ebar α M i = 1 := localWeight_cut_eq_one α hM hiM hjM hij
      have hgj : localWeight A u Ebar α M j = 0 := localWeight_of_mem A u Ebar α hjM
      have hcond : (i ∈ S ∧ j ∉ S) ∨ (i ∉ S ∧ j ∈ S) := Or.inr ⟨hiS, hjS⟩
      rw [ite_eq_left hcond, hgi, hgj]
      simp
    · have hjM : j ∉ M := mt (hSM j).mpr hjS
      have hcond : ¬ ((i ∈ S ∧ j ∉ S) ∨ (i ∉ S ∧ j ∈ S)) := by simp [hiS, hjS]
      rw [ite_eq_right hcond, add_zero]
      have hmul := mul_localWeight_sub_sq_le_of_notMem hSymm (u := u) (Ebar := Ebar)
        hα₀ hα₁ hiM hjM hij
      change |A i j| * |φ.ofLp i| * |φ.ofLp j| * (g i - g j) ^ 2 ≤ α ^ 2 * (|w i| * |w j|)
      rw [abs_of_nonneg (hw_nonneg i), abs_of_nonneg (hw_nonneg j)]
      calc
        |A i j| * |φ.ofLp i| * |φ.ofLp j| * (g i - g j) ^ 2
          = (|φ.ofLp i| * |φ.ofLp j|) * (|A i j| * (g i - g j) ^ 2) := by ring
        _ ≤ (|φ.ofLp i| * |φ.ofLp j|) *
              (α ^ 2 * (g i * sqrt (v i)) * (g j * sqrt (v j))) :=
            mul_le_mul_of_nonneg_left hmul (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        _ = α ^ 2 * (w i * w j) := by simp only [w]; ring

private lemma neg_half_sum_localWeight_sub_sq_le {A : Matrix ι ι ℝ} (hSymm : A.IsSymm)
    (hZ : A.IsZMatrix) {Wc : ℕ} (hConn : HasConnectivityAtMost A Wc) (u : ι → ℝ) (Ebar : ℝ)
    (D : Set ι) (φ : EuclideanSpace ℝ ι) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) :
    -(1 / 2 : ℝ) *
        ∑ i : ι, ∑ j ∈ Finset.univ.filter (· ≠ i),
          A i j * φ.ofLp i * φ.ofLp j *
            (localWeight A u Ebar α (wellSet A u Ebar \ D) i -
              localWeight A u Ebar α (wellSet A u Ebar \ D) j) ^ 2 ≤
      (1 / 2 : ℝ) *
        (α ^ 2 *
            ((Wc : ℝ) *
              ∑ k ∈ (wellFinset A u Ebar)ᶜ,
                (φ.ofLp k) ^ 2 * (localWeight A u Ebar α (wellSet A u Ebar \ D) k) ^ 2 *
                  shiftedPotential A u Ebar k) +
          (Wc : ℝ) * cutMaxEntryAbs A (wellSet A u Ebar \ D) * ‖φ‖ ^ 2) := by
  classical
  let M : Set ι := wellSet A u Ebar \ D
  let g : ι → ℝ := localWeight A u Ebar α M
  let v : ι → ℝ := shiftedPotential A u Ebar
  let S : Finset ι := Finset.univ.filter (· ∈ M)
  let w : ι → ℝ := fun i ↦ |φ.ofLp i| * g i * sqrt (v i)
  have hw_sq_sum :
      ∑ i : ι, (w i) ^ 2 =
        ∑ k ∈ (wellFinset A u Ebar)ᶜ, (φ.ofLp k) ^ 2 * (g k) ^ 2 * v k := by
    rw [← Finset.sum_compl_add_sum (wellFinset A u Ebar)]
    have hzero : ∑ k ∈ wellFinset A u Ebar, (w k) ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hv0 : v k = 0 := shiftedPotential_eq_zero_iff.mpr (mem_wellFinset_iff.mp hk)
      simp [w, hv0]
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hvk : 0 ≤ v k := shiftedPotential_nonneg A u Ebar k
    calc
      (|φ.ofLp k| * g k * sqrt (v k)) ^ 2 =
          |φ.ofLp k| ^ 2 * (g k) ^ 2 * (sqrt (v k)) ^ 2 := by ring
      _ = (φ.ofLp k) ^ 2 * (g k) ^ 2 * v k := by rw [sq_abs, sq_sqrt hvk]
  have hedge_bound :
      ∀ (i : ι), ∀ j ∈ Finset.univ.filter (fun j ↦ j ≠ i ∧ A i j ≠ 0),
        |A i j| * |φ.ofLp i| * |φ.ofLp j| * (g i - g j) ^ 2 ≤
          α ^ 2 * (|w i| * |w j|) +
            if (i ∈ S ∧ j ∉ S) ∨ (i ∉ S ∧ j ∈ S) then |A i j| * |φ.ofLp i| * |φ.ofLp j|
            else 0 := fun i j hj ↦
    localWeight_edge_bound hSymm Set.sdiff_subset
      (fun x ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ x))) φ hα₀ hα₁
      (Finset.mem_filter.mp hj).2.2
  have hrhs_step1 :
      -(1 / 2 : ℝ) *
          ∑ i : ι, ∑ j ∈ Finset.univ.filter (· ≠ i),
            A i j * φ.ofLp i * φ.ofLp j * (g i - g j) ^ 2 ≤
        (1 / 2 : ℝ) *
          ∑ i : ι, ∑ j ∈ Finset.univ.filter (fun j ↦ j ≠ i ∧ A i j ≠ 0),
            |A i j| * |φ.ofLp i| * |φ.ofLp j| * (g i - g j) ^ 2 := by
    have hpush :
        -(1 / 2 : ℝ) *
            ∑ i : ι, ∑ j ∈ Finset.univ.filter (· ≠ i),
              A i j * φ.ofLp i * φ.ofLp j * (g i - g j) ^ 2 =
          (1 / 2 : ℝ) *
            ∑ i : ι, ∑ j ∈ Finset.univ.filter (fun j ↦ j ≠ i ∧ A i j ≠ 0),
              (-A i j) * (φ.ofLp i * φ.ofLp j) * (g i - g j) ^ 2 := by
      rw [neg_mul, ← mul_neg, ← Finset.sum_neg_distrib]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_neg_distrib, Finset.sum_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hji : j ≠ i
      · by_cases hij0 : A i j = 0
        · rw [ite_eq_left hji, ite_eq_right (by simp [hij0]), hij0]
          ring
        · rw [ite_eq_left hji, ite_eq_left ⟨hji, hij0⟩]
          ring
      · rw [ite_eq_right hji, ite_eq_right (by simp [hji])]
    rw [hpush]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j hj ↦ ?_)
      (by norm_num)
    obtain ⟨hji, -⟩ := (Finset.mem_filter.mp hj).2
    have hA_neg : -A i j = |A i j| := (abs_of_nonpos (hZ.offDiag_nonpos hji.symm)).symm
    have hprod_le : φ.ofLp i * φ.ofLp j ≤ |φ.ofLp i| * |φ.ofLp j| :=
      (le_abs_self _).trans_eq (abs_mul _ _)
    rw [hA_neg]
    calc
      |A i j| * (φ.ofLp i * φ.ofLp j) * (g i - g j) ^ 2
        ≤ |A i j| * (|φ.ofLp i| * |φ.ofLp j|) * (g i - g j) ^ 2 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hprod_le (abs_nonneg _)) (sq_nonneg _)
      _ = |A i j| * |φ.ofLp i| * |φ.ofLp j| * (g i - g j) ^ 2 := by ring
  have hschur_off :
      ∑ i : ι, ∑ j ∈ Finset.univ.filter (fun j ↦ j ≠ i ∧ A i j ≠ 0), |w i| * |w j| ≤
        (Wc : ℝ) * ∑ k ∈ (wellFinset A u Ebar)ᶜ, (φ.ofLp k) ^ 2 * (g k) ^ 2 * v k := by
    rw [← hw_sq_sum]
    exact sum_offDiag_abs_mul_le_of_card_le A
      (fun i ↦ hConn.card_row_filter_le i) (fun j ↦ hConn.card_col_filter_le j) w
  have hcut_eq :
      (∑ i : ι, ∑ j ∈ Finset.univ.filter (fun j ↦ j ≠ i ∧ A i j ≠ 0),
          if (i ∈ S ∧ j ∉ S) ∨ (i ∉ S ∧ j ∈ S) then |A i j| * |φ.ofLp i| * |φ.ofLp j|
          else 0) =
        ∑ i : ι, ∑ j ∈ Finset.univ.filter
            (fun j ↦ ((i ∈ S ∧ j ∉ S) ∨ (i ∉ S ∧ j ∈ S)) ∧ A i j ≠ 0),
          |A i j| * |φ.ofLp i| * |φ.ofLp j| := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_filter, Finset.filter_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨_, hA⟩, hcut⟩
      exact ⟨hcut, hA⟩
    · rintro ⟨hcut, hA⟩
      refine ⟨⟨?_, hA⟩, hcut⟩
      rintro rfl
      rcases hcut with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact h2 h1
      · exact h1 h2
  have hschur_cut :
      ∑ i : ι, ∑ j ∈ Finset.univ.filter
          (fun j ↦ ((i ∈ S ∧ j ∉ S) ∨ (i ∉ S ∧ j ∈ S)) ∧ A i j ≠ 0),
          |A i j| * |φ.ofLp i| * |φ.ofLp j| ≤
        (Wc : ℝ) * cutMaxEntryAbs A M * ‖φ‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    exact sum_cut_abs_mul_le_of_card_le hSymm
      (fun i ↦ hConn.card_row_filter_le i) (fun j ↦ hConn.card_col_filter_le j)
      S (cutMaxEntryAbs_nonneg A M)
      (fun i hi j hj ↦ abs_apply_le_cutMaxEntryAbs A (Finset.mem_filter.mp hi).2
        (fun hjM ↦ hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjM⟩)))
      (fun i ↦ φ.ofLp i)
  have hrhs_step2 :
      ∑ i : ι, ∑ j ∈ Finset.univ.filter (fun j ↦ j ≠ i ∧ A i j ≠ 0),
          |A i j| * |φ.ofLp i| * |φ.ofLp j| * (g i - g j) ^ 2 ≤
        α ^ 2 * ((Wc : ℝ) * ∑ k ∈ (wellFinset A u Ebar)ᶜ, (φ.ofLp k) ^ 2 * (g k) ^ 2 * v k) +
          (Wc : ℝ) * cutMaxEntryAbs A M * ‖φ‖ ^ 2 := by
    calc
      ∑ i : ι, ∑ j ∈ Finset.univ.filter (fun j ↦ j ≠ i ∧ A i j ≠ 0),
          |A i j| * |φ.ofLp i| * |φ.ofLp j| * (g i - g j) ^ 2
        ≤ ∑ i : ι, ∑ j ∈ Finset.univ.filter (fun j ↦ j ≠ i ∧ A i j ≠ 0),
            (α ^ 2 * (|w i| * |w j|) +
              if (i ∈ S ∧ j ∉ S) ∨ (i ∉ S ∧ j ∈ S) then |A i j| * |φ.ofLp i| * |φ.ofLp j|
              else 0) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j hj ↦ hedge_bound i j hj
      _ = α ^ 2 * (∑ i : ι, ∑ j ∈ Finset.univ.filter (fun j ↦ j ≠ i ∧ A i j ≠ 0), |w i| * |w j|) +
            ∑ i : ι, ∑ j ∈ Finset.univ.filter (fun j ↦ j ≠ i ∧ A i j ≠ 0),
              if (i ∈ S ∧ j ∉ S) ∨ (i ∉ S ∧ j ∈ S) then |A i j| * |φ.ofLp i| * |φ.ofLp j|
              else 0 := by
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ α ^ 2 * ((Wc : ℝ) * ∑ k ∈ (wellFinset A u Ebar)ᶜ, (φ.ofLp k) ^ 2 * (g k) ^ 2 * v k) +
            (Wc : ℝ) * cutMaxEntryAbs A M * ‖φ‖ ^ 2 := by
          rw [hcut_eq]
          exact add_le_add (mul_le_mul_of_nonneg_left hschur_off (sq_nonneg α)) hschur_cut
  exact hrhs_step1.trans (mul_le_mul_of_nonneg_left hrhs_step2 (by norm_num))

/-- **Local Agmon exponential localization for symmetric Z-matrices**: for any symmetric Z-matrix
`A` of connectivity at most `Wc ≥ 2`, strictly positive vector `u`, energy threshold `E ≤ Ebar`,
subset `D : Set ι`, local eigenvector `φ` of `A` on `Dᶜ` with eigenvalue `E`, and exponent
`0 < α ≤ sqrt (2 / Wc)`, the two-term Agmon-weighted `ℓ²` energy outside `wellFinset A u Ebar` is
bounded by `(Wc / 2) * ‖φ‖ ^ 2 * cutMaxEntryAbs A (wellSet A u Ebar \ D)`. -/
theorem agmon_exponential_localization_local {A : Matrix ι ι ℝ} (hSymm : A.IsSymm)
    (hZ : A.IsZMatrix) {Wc : ℕ} (hWc : 2 ≤ Wc) (hConn : HasConnectivityAtMost A Wc)
    {u : ι → ℝ} (hu : ∀ i, 0 < u i) {E Ebar : ℝ} (hE : E ≤ Ebar) (D : Set ι)
    {φ : EuclideanSpace ℝ ι} (hφ : IsLocalEigenvector A Dᶜ E φ) {α : ℝ}
    (hα0 : 0 < α) (hα : α ≤ sqrt (2 / (Wc : ℝ))) :
    ENNReal.ofReal (Ebar - E) *
        (∑ k ∈ (wellFinset A u Ebar)ᶜ,
          ENNReal.ofReal ((φ.ofLp k) ^ 2) *
            agmonExp (2 * α) (agmonSetDist A u Ebar k (wellSet A u Ebar \ D))) +
      ENNReal.ofReal (1 - α ^ 2 * (Wc : ℝ) / 2) *
        (∑ k ∈ (wellFinset A u Ebar)ᶜ,
          ENNReal.ofReal ((φ.ofLp k) ^ 2) *
            agmonExp (2 * α) (agmonSetDist A u Ebar k (wellSet A u Ebar \ D)) *
            ENNReal.ofReal (shiftedPotential A u Ebar k)) ≤
      ENNReal.ofReal (((Wc : ℝ) / 2) * ‖φ‖ ^ 2 * cutMaxEntryAbs A (wellSet A u Ebar \ D)) := by
  let M : Set ι := wellSet A u Ebar \ D
  let g : ι → ℝ := localWeight A u Ebar α M
  let v : ι → ℝ := shiftedPotential A u Ebar
  have hWc_pos : (0 : ℝ) < Wc := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) hWc)
  have hWc_ge2 : (2 : ℝ) ≤ Wc := by exact_mod_cast hWc
  have hα_sq_le : α ^ 2 ≤ 2 / (Wc : ℝ) := by
    have hs_nonneg : 0 ≤ sqrt (2 / (Wc : ℝ)) := sqrt_nonneg _
    calc
      α ^ 2 ≤ (sqrt (2 / (Wc : ℝ))) ^ 2 := sq_le_sq' (by linarith) hα
      _ = 2 / (Wc : ℝ) := sq_sqrt (div_nonneg zero_le_two hWc_pos.le)
  have hα_le_one : α ≤ 1 := hα.trans (sqrt_le_one.mpr ((div_le_one hWc_pos).mpr hWc_ge2))
  have hcoeff1_nonneg : 0 ≤ Ebar - E := sub_nonneg.mpr hE
  have hcoeff2_nonneg : 0 ≤ 1 - α ^ 2 * (Wc : ℝ) / 2 := by
    have hmul : α ^ 2 * (Wc : ℝ) ≤ 2 := by
      calc
        α ^ 2 * (Wc : ℝ) ≤ (2 / (Wc : ℝ)) * (Wc : ℝ) :=
          mul_le_mul_of_nonneg_right hα_sq_le hWc_pos.le
        _ = 2 := div_mul_cancel₀ 2 hWc_pos.ne'
    linarith
  have hlhs_split :
      (Ebar - E) * (∑ k ∈ (wellFinset A u Ebar)ᶜ, (φ.ofLp k) ^ 2 * (g k) ^ 2) +
          ∑ k ∈ (wellFinset A u Ebar)ᶜ, (φ.ofLp k) ^ 2 * (g k) ^ 2 * v k =
        ∑ k : ι, (φ.ofLp k) ^ 2 * (g k) ^ 2 * (effectivePotential A u k - E) := by
    rw [← Finset.sum_compl_add_sum (wellFinset A u Ebar)]
    have hwell_zero :
        ∑ k ∈ wellFinset A u Ebar, (φ.ofLp k) ^ 2 * (g k) ^ 2 * (effectivePotential A u k - E) =
          0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hk_well : k ∈ wellSet A u Ebar := mem_wellFinset_iff.mp hk
      by_cases hkD : k ∈ D
      · have hφ0 : φ.ofLp k = 0 := hφ.ofLp_eq_zero_of_notMem (by simpa using hkD)
        simp [hφ0]
      · have hg0 : g k = 0 := localWeight_of_mem A u Ebar α ⟨hk_well, hkD⟩
        simp [hg0]
    rw [hwell_zero, add_zero, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_not_well : k ∉ wellSet A u Ebar :=
      mt mem_wellFinset_iff.mpr (Finset.mem_compl.mp hk)
    have hv_eq : v k = effectivePotential A u k - Ebar :=
      shiftedPotential_eq_sub_of_notMem_wellSet hk_not_well
    rw [hv_eq]
    ring
  have hcor := sum_sq_mul_effectivePotential_sub_le hSymm hZ hφ hu g
  have hoff := neg_half_sum_localWeight_sub_sq_le hSymm hZ hConn u Ebar D φ hα0.le hα_le_one
  have hreal_est :
      (Ebar - E) * (∑ k ∈ (wellFinset A u Ebar)ᶜ, (φ.ofLp k) ^ 2 * (g k) ^ 2) +
          (1 - α ^ 2 * (Wc : ℝ) / 2) *
            (∑ k ∈ (wellFinset A u Ebar)ᶜ, (φ.ofLp k) ^ 2 * (g k) ^ 2 * v k) ≤
        ((Wc : ℝ) / 2) * ‖φ‖ ^ 2 * cutMaxEntryAbs A M := by
    linarith [hlhs_split, hcor, hoff]
  have hterm_enn :
      ∀ k ∈ (wellFinset A u Ebar)ᶜ,
        ENNReal.ofReal ((φ.ofLp k) ^ 2) * agmonExp (2 * α) (agmonSetDist A u Ebar k M) =
          ENNReal.ofReal ((φ.ofLp k) ^ 2 * (g k) ^ 2) := by
    intro k hk
    by_cases hφk : φ.ofLp k = 0
    · simp [hφk]
    · have hk_not_well : k ∉ wellSet A u Ebar :=
        mt mem_wellFinset_iff.mpr (Finset.mem_compl.mp hk)
      have hkM : k ∉ M := fun h ↦ hk_not_well h.1
      have hdk : agmonSetDist A u Ebar k M ≠ ⊤ :=
        agmonSetDist_ne_top_of_isLocalEigenvector hSymm hZ hE hφ hu hφk
      have hg_eq : g k = exp (α * (agmonSetDist A u Ebar k M).toReal) :=
        localWeight_of_notMem_of_ne_top A u Ebar α hkM hdk
      have hgk_sq : (g k) ^ 2 = exp (2 * α * (agmonSetDist A u Ebar k M).toReal) := by
        rw [hg_eq, sq, ← exp_add]
        congr 1; ring
      have hd_ofReal :
          agmonSetDist A u Ebar k M = ENNReal.ofReal (agmonSetDist A u Ebar k M).toReal :=
        (ENNReal.ofReal_toReal hdk).symm
      rw [hd_ofReal, agmonExp_ofReal (2 * α) _ ENNReal.toReal_nonneg, ← hgk_sq,
        ← ENNReal.ofReal_mul (sq_nonneg _)]
  have hsum1_enn :
      ∑ k ∈ (wellFinset A u Ebar)ᶜ,
          ENNReal.ofReal ((φ.ofLp k) ^ 2) * agmonExp (2 * α) (agmonSetDist A u Ebar k M) =
        ENNReal.ofReal (∑ k ∈ (wellFinset A u Ebar)ᶜ, (φ.ofLp k) ^ 2 * (g k) ^ 2) := by
    rw [Finset.sum_congr rfl hterm_enn,
      ENNReal.ofReal_sum_of_nonneg fun k _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)]
  have hsum2_enn :
      ∑ k ∈ (wellFinset A u Ebar)ᶜ,
          ENNReal.ofReal ((φ.ofLp k) ^ 2) * agmonExp (2 * α) (agmonSetDist A u Ebar k M) *
            ENNReal.ofReal (v k) =
        ENNReal.ofReal (∑ k ∈ (wellFinset A u Ebar)ᶜ, (φ.ofLp k) ^ 2 * (g k) ^ 2 * v k) := by
    have hcongr :
        ∀ k ∈ (wellFinset A u Ebar)ᶜ,
          ENNReal.ofReal ((φ.ofLp k) ^ 2) * agmonExp (2 * α) (agmonSetDist A u Ebar k M) *
              ENNReal.ofReal (v k) =
            ENNReal.ofReal ((φ.ofLp k) ^ 2 * (g k) ^ 2 * v k) := by
      intro k hk
      rw [hterm_enn k hk, ← ENNReal.ofReal_mul (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    rw [Finset.sum_congr rfl hcongr,
      ENNReal.ofReal_sum_of_nonneg fun k _ ↦
        mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (shiftedPotential_nonneg A u Ebar k)]
  have hsum1_nonneg : 0 ≤ ∑ k ∈ (wellFinset A u Ebar)ᶜ, (φ.ofLp k) ^ 2 * (g k) ^ 2 :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hsum2_nonneg : 0 ≤ ∑ k ∈ (wellFinset A u Ebar)ᶜ, (φ.ofLp k) ^ 2 * (g k) ^ 2 * v k :=
    Finset.sum_nonneg fun k _ ↦
      mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (shiftedPotential_nonneg A u Ebar k)
  rw [hsum1_enn, hsum2_enn, ← ENNReal.ofReal_mul hcoeff1_nonneg,
    ← ENNReal.ofReal_mul hcoeff2_nonneg,
    ← ENNReal.ofReal_add (mul_nonneg hcoeff1_nonneg hsum1_nonneg)
      (mul_nonneg hcoeff2_nonneg hsum2_nonneg)]
  exact ENNReal.ofReal_le_ofReal hreal_est

/-- **Global Agmon exponential localization for symmetric Z-matrices**: if `A` is a symmetric
Z-matrix of connectivity at most `Wc ≥ 2`, `u > 0`, and `φ` is a unit global eigenvector of `A`
with eigenvalue `E`, then the global Agmon-weighted potential energy is at most
`Wc * maxEntryAbs A`. -/
theorem agmon_exponential_localization_global {A : Matrix ι ι ℝ} (hSymm : A.IsSymm)
    (hZ : A.IsZMatrix) {Wc : ℕ} (hWc : 2 ≤ Wc) (hConn : HasConnectivityAtMost A Wc)
    {u : ι → ℝ} (hu : ∀ i, 0 < u i) {E : ℝ} {φ : EuclideanSpace ℝ ι}
    (hnorm : ‖φ‖ = 1) (heig : toEuclideanLin A φ = E • φ) :
    ∑ k : ι,
        ENNReal.ofReal ((φ.ofLp k) ^ 2) *
          agmonExp (2 / sqrt (Wc : ℝ)) (agmonSetDist A u E k (wellSet A u E)) *
          ENNReal.ofReal (shiftedPotential A u E k) ≤
      ENNReal.ofReal ((Wc : ℝ) * maxEntryAbs A) := by
  have hWc_pos : (0 : ℝ) < Wc := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) hWc)
  have hsqrt_pos : 0 < sqrt (Wc : ℝ) := sqrt_pos.mpr hWc_pos
  let α : ℝ := 1 / sqrt (Wc : ℝ)
  have hα_pos : 0 < α := div_pos one_pos hsqrt_pos
  have hα_le : α ≤ sqrt (2 / (Wc : ℝ)) := by
    rw [sqrt_div zero_le_two]
    exact div_le_div_of_nonneg_right (le_sqrt_of_sq_le (by norm_num)) hsqrt_pos.le
  have hφ_loc : IsLocalEigenvector A (∅ : Set ι)ᶜ E φ := by
    rw [Set.compl_empty]
    exact isLocalEigenvector_univ_iff.mpr heig
  have hloc := agmon_exponential_localization_local hSymm hZ hWc hConn hu le_rfl ∅ hφ_loc
    hα_pos hα_le
  have h2α : 2 * α = 2 / sqrt (Wc : ℝ) := by simp only [α]; ring
  have hcoeff : 1 - α ^ 2 * (Wc : ℝ) / 2 = 1 / 2 := by
    have hsq : α ^ 2 * (Wc : ℝ) = 1 := by
      simp only [α, div_pow, one_pow, sq_sqrt hWc_pos.le]
      exact div_mul_cancel₀ 1 hWc_pos.ne'
    rw [hsq]
    ring
  simp only [sub_self, ENNReal.ofReal_zero, zero_mul, zero_add, Set.sdiff_empty, h2α, hcoeff,
    hnorm, one_pow, mul_one] at hloc
  let f : ι → ℝ≥0∞ := fun k ↦
    ENNReal.ofReal ((φ.ofLp k) ^ 2) *
      agmonExp (2 / sqrt (Wc : ℝ)) (agmonSetDist A u E k (wellSet A u E)) *
      ENNReal.ofReal (shiftedPotential A u E k)
  have hsum_eq : ∑ k : ι, f k = ∑ k ∈ (wellFinset A u E)ᶜ, f k := by
    rw [← Finset.sum_compl_add_sum (wellFinset A u E)]
    have hzero : ∑ k ∈ wellFinset A u E, f k = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hv0 : shiftedPotential A u E k = 0 :=
        shiftedPotential_eq_zero_iff.mpr (mem_wellFinset_iff.mp hk)
      simp only [f, hv0, ENNReal.ofReal_zero, mul_zero]
    rw [hzero, add_zero]
  have hrhs_le :
      ENNReal.ofReal (((Wc : ℝ) / 2) * cutMaxEntryAbs A (wellSet A u E)) ≤
        ENNReal.ofReal (((Wc : ℝ) / 2) * maxEntryAbs A) :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (cutMaxEntryAbs_le_maxEntryAbs A (wellSet A u E)) (div_nonneg hWc_pos.le zero_le_two))
  have hhalf : ENNReal.ofReal (1 / 2 : ℝ) * ∑ k : ι, f k ≤
      ENNReal.ofReal (((Wc : ℝ) / 2) * maxEntryAbs A) := by
    rw [hsum_eq]
    exact hloc.trans hrhs_le
  have hmul2 :
      ENNReal.ofReal 2 * (ENNReal.ofReal (1 / 2 : ℝ) * ∑ k : ι, f k) ≤
        ENNReal.ofReal 2 * ENNReal.ofReal (((Wc : ℝ) / 2) * maxEntryAbs A) :=
    mul_le_mul_of_nonneg_left hhalf zero_le
  have hlhs2 : ENNReal.ofReal 2 * (ENNReal.ofReal (1 / 2 : ℝ) * ∑ k : ι, f k) = ∑ k : ι, f k := by
    rw [← mul_assoc, ← ENNReal.ofReal_mul zero_le_two]
    norm_num
  have hrhs2 :
      ENNReal.ofReal 2 * ENNReal.ofReal (((Wc : ℝ) / 2) * maxEntryAbs A) =
        ENNReal.ofReal ((Wc : ℝ) * maxEntryAbs A) := by
    rw [← ENNReal.ofReal_mul zero_le_two]
    congr 1; ring
  rwa [hlhs2, hrhs2] at hmul2

/-- **Agmon exponential localization via the localization landscape**: for any symmetric
nonsingular M-matrix `A` of connectivity at most `Wc ≥ 2` and any unit eigenvector `φ` of `A` with
eigenvalue `E`, the landscape `u = landscape A` satisfies the Agmon localization bound with
effective potential `(landscape A k)⁻¹`. -/
theorem agmon_exponential_localization_landscape {A : Matrix ι ι ℝ} (hSymm : A.IsSymm)
    (hM : A.IsNonsingularMMatrix) {Wc : ℕ} (hWc : 2 ≤ Wc) (hConn : HasConnectivityAtMost A Wc)
    {E : ℝ} {φ : EuclideanSpace ℝ ι} (hnorm : ‖φ‖ = 1) (heig : toEuclideanLin A φ = E • φ) :
    ∑ k : ι,
        ENNReal.ofReal ((φ.ofLp k) ^ 2) *
          agmonExp (2 / sqrt (Wc : ℝ))
            (agmonSetDist A (landscape A) E k (wellSet A (landscape A) E)) *
          ENNReal.ofReal (max ((landscape A k)⁻¹ - E) 0) ≤
      ENNReal.ofReal ((Wc : ℝ) * maxEntryAbs A) := by
  have hZ : A.IsZMatrix := (isStieltjes_of_isNonsingularMMatrix hM hSymm).isZMatrix
  have hu : ∀ i, 0 < landscape A i := landscape_pos hSymm hM
  have hglob := agmon_exponential_localization_global hSymm hZ hWc hConn hu hnorm heig
  refine le_trans (le_of_eq ?_) hglob
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [shiftedPotential_apply, effectivePotential_landscape hSymm hM k]

/-- **Real sublevel-set tail bound away from active potential wells**: if `E < Ebar`, `0 ≤ S`, and
every index `k ∈ B` lies outside `wellSet A u Ebar` at Agmon distance at least `S` from
`wellSet A u Ebar \ D`, then `∑ k ∈ B, (φ k) ^ 2` decays as `exp (-(2 * α * S))`. -/
theorem sum_sq_le_of_agmonSetDist_ge {A : Matrix ι ι ℝ} (hSymm : A.IsSymm) (hZ : A.IsZMatrix)
    {Wc : ℕ} (hWc : 2 ≤ Wc) (hConn : HasConnectivityAtMost A Wc) {u : ι → ℝ}
    (hu : ∀ i, 0 < u i) {E Ebar : ℝ} (hE : E < Ebar) (D : Set ι)
    {φ : EuclideanSpace ℝ ι} (hφ : IsLocalEigenvector A Dᶜ E φ) {α : ℝ}
    (hα0 : 0 < α) (hα : α ≤ sqrt (2 / (Wc : ℝ))) {S : ℝ} (hS : 0 ≤ S) (B : Finset ι)
    (hBwell : ∀ k ∈ B, k ∉ wellSet A u Ebar)
    (hBdist : ∀ k ∈ B, ENNReal.ofReal S ≤ agmonSetDist A u Ebar k (wellSet A u Ebar \ D)) :
    ∑ k ∈ B, (φ.ofLp k) ^ 2 ≤
      ((Wc : ℝ) / (2 * (Ebar - E))) * cutMaxEntryAbs A (wellSet A u Ebar \ D) *
        exp (-(2 * α * S)) * ‖φ‖ ^ 2 := by
  let M : Set ι := wellSet A u Ebar \ D
  have hB_sub : B ⊆ (wellFinset A u Ebar)ᶜ := fun k hk ↦
    Finset.mem_compl.mpr (mt mem_wellFinset_iff.mp (hBwell k hk))
  have h2α_nonneg : 0 ≤ 2 * α := by linarith
  have hB_enn :
      ENNReal.ofReal ((Ebar - E) * exp (2 * α * S) * ∑ k ∈ B, (φ.ofLp k) ^ 2) ≤
        ENNReal.ofReal (Ebar - E) *
          ∑ k ∈ (wellFinset A u Ebar)ᶜ,
            ENNReal.ofReal ((φ.ofLp k) ^ 2) * agmonExp (2 * α) (agmonSetDist A u Ebar k M) := by
    have hlhs_eq :
        ENNReal.ofReal ((Ebar - E) * exp (2 * α * S) * ∑ k ∈ B, (φ.ofLp k) ^ 2) =
          ENNReal.ofReal (Ebar - E) *
            ∑ k ∈ B, ENNReal.ofReal ((φ.ofLp k) ^ 2) * ENNReal.ofReal (exp (2 * α * S)) := by
      have h1 : 0 ≤ Ebar - E := sub_nonneg.mpr hE.le
      have h2 : 0 ≤ exp (2 * α * S) := (exp_pos _).le
      rw [mul_assoc, ENNReal.ofReal_mul h1, ENNReal.ofReal_mul h2,
        ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _), Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
    rw [hlhs_eq]
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    refine le_trans (Finset.sum_le_sum fun k hk ↦ ?_) (Finset.sum_le_sum_of_subset hB_sub)
    rw [← agmonExp_ofReal (2 * α) S hS]
    exact mul_le_mul_of_nonneg_left (agmonExp_mono_right h2α_nonneg (hBdist k hk)) zero_le
  have hloc := agmon_exponential_localization_local hSymm hZ hWc hConn hu hE.le D hφ hα0 hα
  have hcomb :
      ENNReal.ofReal ((Ebar - E) * exp (2 * α * S) * ∑ k ∈ B, (φ.ofLp k) ^ 2) ≤
        ENNReal.ofReal (((Wc : ℝ) / 2) * ‖φ‖ ^ 2 * cutMaxEntryAbs A M) :=
    hB_enn.trans (le_self_add.trans hloc)
  have hWc_nonneg : (0 : ℝ) ≤ Wc := Nat.cast_nonneg Wc
  have hrhs_nonneg : 0 ≤ ((Wc : ℝ) / 2) * ‖φ‖ ^ 2 * cutMaxEntryAbs A M :=
    mul_nonneg (mul_nonneg (div_nonneg hWc_nonneg zero_le_two) (sq_nonneg _))
      (cutMaxEntryAbs_nonneg A M)
  have hreal := (ENNReal.ofReal_le_ofReal_iff hrhs_nonneg).mp hcomb
  have hE_pos : 0 < Ebar - E := sub_pos.mpr hE
  have hfac_pos : 0 < (Ebar - E) * exp (2 * α * S) := mul_pos hE_pos (exp_pos _)
  refine le_of_mul_le_mul_right ?_ hfac_pos
  calc
    (∑ k ∈ B, (φ.ofLp k) ^ 2) * ((Ebar - E) * exp (2 * α * S))
      = (Ebar - E) * exp (2 * α * S) * ∑ k ∈ B, (φ.ofLp k) ^ 2 := by ring
    _ ≤ ((Wc : ℝ) / 2) * ‖φ‖ ^ 2 * cutMaxEntryAbs A M := hreal
    _ = (((Wc : ℝ) / (2 * (Ebar - E))) * cutMaxEntryAbs A M * exp (-(2 * α * S)) * ‖φ‖ ^ 2) *
          ((Ebar - E) * exp (2 * α * S)) := by
        have hexp_inv : exp (-(2 * α * S)) * exp (2 * α * S) = 1 := by
          rw [← exp_add, neg_add_cancel, exp_zero]
        have hE_ne : Ebar - E ≠ 0 := hE_pos.ne'
        calc
          ((Wc : ℝ) / 2) * ‖φ‖ ^ 2 * cutMaxEntryAbs A M
            = (((Wc : ℝ) / (2 * (Ebar - E))) * (Ebar - E)) * ‖φ‖ ^ 2 *
                cutMaxEntryAbs A M * 1 := by
              field_simp [hE_ne]
          _ = (((Wc : ℝ) / (2 * (Ebar - E))) * (Ebar - E)) * ‖φ‖ ^ 2 *
                cutMaxEntryAbs A M * (exp (-(2 * α * S)) * exp (2 * α * S)) := by
              rw [hexp_inv]
          _ = (((Wc : ℝ) / (2 * (Ebar - E))) * cutMaxEntryAbs A M * exp (-(2 * α * S)) *
                ‖φ‖ ^ 2) * ((Ebar - E) * exp (2 * α * S)) := by
              ring

end ExponentialLocalization

end Papers.arxiv_2101_01672
