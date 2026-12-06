module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramakrishna Tipireddy, Panos Stinis,
   Alexandre M. Tartakovsky, "Time-dependent stochastic basis adaptation for uncertainty
   quantification", arXiv:2103.03316 (v1, 2021-03-04), https://arxiv.org/abs/2103.03316.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Moments.Covariance
public import Papers.arxiv_2103_03316.BasisAdaptationDefs
public import Papers.arxiv_2103_03316.StochasticExpansions

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Time-Dependent Stochastic Basis Adaptation (`arXiv:2103.03316`, §3)

Formalization of the time-dependent subdomain Hilbert Karhunen–Loève (KL) basis adaptation
construction from Section 3 (`main.tex` lines 129–191) of Tipireddy, Stinis, and Tartakovsky,
*Time-dependent stochastic basis adaptation for uncertainty quantification* (`arXiv:2103.03316v1`,
2021-03-04), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
linear PC equivalence (Eq. (9)), domain decomposition (Eq. (10)),
subdomain restriction (Eq. (11)), expectation and covariance
(Eq. (12)), Gram-matrix symmetry/PSD via `Matrix.gram`, `HilbertKLBasis`
existence, adaptation map equivalence (Eq. (15), Eq. (16)), `L²(P)`
covariance of adapted variables, and Hilbert KL reconstruction (Eq. (13)).
-/

public section

open MeasureTheory Matrix ProbabilityTheory Polynomial
open scoped BigOperators InnerProductSpace Matrix

namespace Papers.arxiv_2103_03316

/-! ### Linear PC surrogate and domain decomposition (Eqs. (9)–(11)) -/

section LinearPC

variable {T X : Type*}

/-- Characterization of `linearMultiIndexSet d` as multi-indices of total degree `≤ 1`. -/
@[simp]
theorem mem_linearMultiIndexSet_iff {d : ℕ} {α : Fin d → ℕ} :
    α ∈ linearMultiIndexSet d ↔ ∑ i : Fin d, α i ≤ 1 := by
  classical
  rw [linearMultiIndexSet_def, Finset.mem_insert, Finset.mem_image]
  constructor
  · rintro (rfl | ⟨i, _, rfl⟩) <;> simp
  · intro hsum
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hsum with h0 | h1
    · exact Or.inl (funext fun i ↦ Finset.sum_eq_zero_iff.mp h0 i (Finset.mem_univ i))
    · obtain ⟨i, hi⟩ : ∃ i : Fin d, α i ≠ 0 := by
        by_contra hall; push Not at hall; simp [Finset.sum_eq_zero fun i _ ↦ hall i] at h1
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at h1
      have hrest0 : ∀ j ≠ i, α j = 0 := fun j hji ↦
        Finset.sum_eq_zero_iff.mp (by omega : ∑ k ∈ Finset.univ.erase i, α k = 0)
          j (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
      refine Or.inr ⟨i, Finset.mem_univ i, funext fun j ↦ ?_⟩
      by_cases hji : j = i
      · subst hji; simp only [Pi.single_eq_same]; omega
      · simp [Pi.single_eq_of_ne hji, hrest0 j hji]

/-- Exact bridge between Section 3.2's linear PC surrogate `linearPC` (Eq. (9))
and Section 2.1's general multivariate Hermite chaos evaluation `truncatedPCEval`
(Eq. (7)) restricted to the degree-`≤ 1` multi-index set `linearMultiIndexSet d`. -/
theorem linearPC_eq_truncatedPCEval {d : ℕ} (u₀ : T → X → ℝ) (u : Fin d → T → X → ℝ)
    (c : (Fin d → ℕ) → ℝ) (t : T) (x : X) (hc0 : c 0 = u₀ t x)
    (hc1 : ∀ i : Fin d, c (Pi.single i 1) = u i t x) (ξ : Fin d → ℝ) :
    linearPC u₀ u t x ξ = truncatedPCEval (linearMultiIndexSet d) c ξ := by
  classical
  have hnotMem : (0 : Fin d → ℕ) ∉ Finset.univ.image (fun i : Fin d ↦ Pi.single i 1) := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro i h; simpa using congrFun h i
  have hinj : Function.Injective (fun i : Fin d ↦ (Pi.single i 1 : Fin d → ℕ)) := by
    intro i j hij; by_contra hne
    have hi := congrFun hij i
    simp [Pi.single_eq_same, Pi.single_eq_of_ne hne] at hi
  rw [truncatedPCEval_def, linearMultiIndexSet_def, Finset.sum_insert hnotMem,
    Finset.sum_image (fun i _ j _ h ↦ hinj h), linearPC_def]
  have h1 : ∀ i : Fin d,
      c (Pi.single i 1) * ∏ j : Fin d,
          aeval (ξ j) (hermite ((Pi.single i 1 : Fin d → ℕ) j)) /
            Real.sqrt (((Pi.single i 1 : Fin d → ℕ) j).factorial : ℝ) =
        u i t x * ξ i := fun i ↦ by
    rw [hc1 i, Finset.prod_eq_single i]
    · simp [Pi.single_eq_same]
    · intro j _ hji; simp [Pi.single_eq_of_ne hji, Polynomial.hermite_zero]
    · intro h; exact (h (Finset.mem_univ i)).elim
  simp only [Pi.zero_apply, hermite_zero, map_one, Nat.factorial_zero, Nat.cast_one,
    Real.sqrt_one, div_one, Finset.prod_const_one, hc0, mul_one]
  exact congrArg (u₀ t x + ·) (Finset.sum_congr rfl fun i _ ↦ h1 i).symm

/-- On a non-overlapping domain decomposition, the indicator restrictions sum pointwise to the
indicator of `D`. -/
theorem sum_subdomainRestrict_eq_indicator {K : ℕ} {D : Set X} {sub : Fin K → Set X}
    (hDD : IsDomainDecomposition D sub) (f : X → ℝ) (x : X) :
    ∑ s : Fin K, subdomainRestrict (sub s) f x = D.indicator f x := by
  classical
  by_cases hx : x ∈ D
  · rw [Set.indicator_of_mem hx]
    rw [← ((isDomainDecomposition_iff D sub).mp hDD).1] at hx
    rcases Set.mem_iUnion.mp hx with ⟨s₀, hs₀⟩
    rw [Finset.sum_eq_single s₀]
    · exact subdomainRestrict_of_mem hs₀
    · intro s _ hsne
      exact subdomainRestrict_of_notMem
        (Set.disjoint_left.mp (((isDomainDecomposition_iff D sub).mp hDD).2 hsne.symm) hs₀)
    · intro h; exact (h (Finset.mem_univ s₀)).elim
  · rw [Set.indicator_of_notMem hx]
    exact Finset.sum_eq_zero fun s _ ↦ subdomainRestrict_of_notMem fun hs ↦
      hx (((isDomainDecomposition_iff D sub).mp hDD).1 ▸ Set.mem_iUnion.mpr ⟨s, hs⟩)

/-- Symmetry of the subdomain covariance kernel: `C_{u_g}(x_1, x_2) = C_{u_g}(x_2, x_1)`. -/
theorem subdomainCovKernel_symm {d : ℕ} (u : Fin d → X → ℝ) (x₁ x₂ : X) :
    subdomainCovKernel u x₁ x₂ = subdomainCovKernel u x₂ x₁ := by
  simp only [subdomainCovKernel_def]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- Diagonal nonnegativity of the subdomain covariance kernel: `0 ≤ C_{u_g}(x, x)`. -/
@[simp]
theorem subdomainCovKernel_diag_nonneg {d : ℕ} (u : Fin d → X → ℝ) (x : X) :
    0 ≤ subdomainCovKernel u x x := by
  rw [subdomainCovKernel_def]
  exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (u i x)

/-- Positive semi-definiteness (`IsCovarianceKernel`) of the subdomain covariance kernel
`C_{u_g}^{s,t}(x_1, x_2) = \sum_{i : Fin d} u_i(x_1) u_i(x_2)`. -/
theorem isCovarianceKernel_subdomainCovKernel {d : ℕ} (u : Fin d → X → ℝ) :
    IsCovarianceKernel (subdomainCovKernel u) := by
  let φ : X → EuclideanSpace ℝ (Fin d) := fun x ↦
    (WithLp.equiv 2 (Fin d → ℝ)).symm (fun i ↦ u i x)
  have hEq : (fun x₁ x₂ ↦ inner ℝ (φ x₁) (φ x₂)) = subdomainCovKernel u := by
    ext x₁ x₂
    simp only [φ, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, subdomainCovKernel_def]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [← hEq]
  exact isCovarianceKernel_inner φ

end LinearPC

/-! ### Exact derivation of the linear adaptation map (`eq:pce_eta`, `eq:eta_xi`) -/

section AdaptationFormula

variable {X : Type*}

private lemma integrable_and_integral_finset_sum_ba {α ι : Type*} [MeasurableSpace α]
    (μ : Measure α) (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ ∧
      (∫ x, (∑ i ∈ s, f i x) ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  revert hf
  refine Finset.induction_on s (fun _ ↦ by simp) fun i t hit ih hf ↦ ?_
  obtain ⟨h_int, h_eq⟩ := ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
  have hi : Integrable (f i) μ := hf i (Finset.mem_insert_self i t)
  simp_rw [Finset.sum_insert hit]
  exact ⟨hi.add h_int, by rw [integral_add hi h_int, h_eq]⟩

private lemma memLp_finset_sum_ba {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, MemLp (f i) 2 P) :
    MemLp (fun ω ↦ ∑ i ∈ s, f i ω) 2 P := by
  classical
  revert hf
  refine Finset.induction_on s (fun _ ↦ by simp) fun i t hit ih hf ↦ ?_
  simp_rw [Finset.sum_insert hit]
  exact (hf i (Finset.mem_insert_self i t)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma integral_sum_mul_sum_orth {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} (ξ : Ω → Fin d → ℝ)
    (hProdInt : ∀ i j, Integrable (fun ω ↦ ξ ω i * ξ ω j) P)
    (hOrth : ∀ i j, ∫ ω, ξ ω i * ξ ω j ∂P = if i = j then 1 else 0)
    (a b : Fin d → ℝ) :
    ∫ ω, (∑ i : Fin d, a i * ξ ω i) * (∑ j : Fin d, b j * ξ ω j) ∂P =
      ∑ i : Fin d, a i * b i := by
  have hpt : ∀ ω, (∑ i : Fin d, a i * ξ ω i) * (∑ j : Fin d, b j * ξ ω j) =
      ∑ i : Fin d, ∑ j : Fin d, (a i * b j) * (ξ ω i * ξ ω j) := fun ω ↦ by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  simp_rw [hpt]
  have hinner : ∀ i : Fin d,
      Integrable (fun ω ↦ ∑ j : Fin d, (a i * b j) * (ξ ω i * ξ ω j)) P ∧
      ∫ ω, ∑ j : Fin d, (a i * b j) * (ξ ω i * ξ ω j) ∂P =
        ∑ j : Fin d, ∫ ω, (a i * b j) * (ξ ω i * ξ ω j) ∂P :=
    fun i ↦ integrable_and_integral_finset_sum_ba P Finset.univ _
      (fun j _ ↦ (hProdInt i j).const_mul _)
  obtain ⟨_, houter⟩ := integrable_and_integral_finset_sum_ba P Finset.univ _
    (fun i _ ↦ (hinner i).1)
  rw [houter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [(hinner i).2]; simp [integral_const_mul, hOrth]

/-- Expectation of the subdomain-restricted linear PC surrogate for zero-mean integrable inputs:
`\mathbb{E}[u_g^s(t, x, \xi)] = u_0^s(t, x)` for every `x : X`. -/
theorem integral_subdomainRestrict_linearPC {T Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} (D_s : Set X) (u₀ : T → X → ℝ) (u : Fin d → T → X → ℝ)
    (ξ : Ω → Fin d → ℝ)
    (hInt : ∀ i, Integrable (fun ω ↦ ξ ω i) P)
    (hZero : ∀ i, ∫ ω, ξ ω i ∂P = 0)
    (t : T) (x : X) :
    ∫ ω, subdomainRestrict D_s (fun y ↦ linearPC u₀ u t y (ξ ω)) x ∂P =
      subdomainRestrict D_s (u₀ t) x := by
  by_cases hx : x ∈ D_s
  · simp only [subdomainRestrict_of_mem hx, linearPC_def]
    obtain ⟨hsumInt, hsumEq⟩ := integrable_and_integral_finset_sum_ba P Finset.univ
      (fun i ω ↦ u i t x * ξ ω i) (fun i _ ↦ (hInt i).const_mul _)
    rw [integral_add (integrable_const _) hsumInt, integral_const, probReal_univ, one_smul,
      hsumEq]
    simp [integral_const_mul, hZero]
  · simp [subdomainRestrict_of_notMem hx]

/-- Stochastic covariance identity for equation `(12)` (Section 3.2):
for any `L^2(P)`-orthonormal random vector `ξ : Ω → Fin d → ℝ` and any `x₁, x₂ ∈ D_s`, the
stochastic covariance of the restricted linear PC field `u_g^s(t, ·, ξ(ω))` around `u_0^s(t, ·)`
equals `subdomainCovKernel (fun i ↦ u i t) x₁ x₂`. -/
theorem cov_subdomainRestrict_linearPC {T Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} (D_s : Set X) (u₀ : T → X → ℝ) (u : Fin d → T → X → ℝ)
    (ξ : Ω → Fin d → ℝ)
    (hProdInt : ∀ i j, Integrable (fun ω ↦ ξ ω i * ξ ω j) P)
    (hOrth : ∀ i j, ∫ ω, ξ ω i * ξ ω j ∂P = if i = j then 1 else 0)
    (t : T) {x₁ x₂ : X} (hx₁ : x₁ ∈ D_s) (hx₂ : x₂ ∈ D_s) :
    ∫ ω,
      (subdomainRestrict D_s (fun y ↦ linearPC u₀ u t y (ξ ω)) x₁ -
        subdomainRestrict D_s (u₀ t) x₁) *
      (subdomainRestrict D_s (fun y ↦ linearPC u₀ u t y (ξ ω)) x₂ -
        subdomainRestrict D_s (u₀ t) x₂) ∂P =
      subdomainCovKernel (fun i ↦ u i t) x₁ x₂ := by
  simp only [subdomainRestrict_of_mem hx₁, subdomainRestrict_of_mem hx₂, linearPC_def,
    add_sub_cancel_left]
  rw [integral_sum_mul_sum_orth ξ hProdInt hOrth (fun i ↦ u i t x₁) (fun j ↦ u j t x₂),
    subdomainCovKernel_def]

/-- `ProbabilityTheory.covariance` bridge for equation `(12)` (Section 3.2):
for zero-mean `L^2(P)`-orthonormal `ξ : Ω → Fin d → ℝ` and `x₁, x₂ ∈ D_s`,
`cov[u_g^s(t, x_1, \xi), u_g^s(t, x_2, \xi); P] = C_{u_g}^{s, t}(x_1, x_2)`. -/
theorem covariance_subdomainRestrict_linearPC {T Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} (D_s : Set X) (u₀ : T → X → ℝ) (u : Fin d → T → X → ℝ)
    (ξ : Ω → Fin d → ℝ)
    (hMem : ∀ i, MemLp (fun ω ↦ ξ ω i) 2 P)
    (hZero : ∀ i, ∫ ω, ξ ω i ∂P = 0)
    (hOrth : ∀ i j, ∫ ω, ξ ω i * ξ ω j ∂P = if i = j then 1 else 0)
    (t : T) {x₁ x₂ : X} (hx₁ : x₁ ∈ D_s) (hx₂ : x₂ ∈ D_s) :
    cov[fun ω ↦ subdomainRestrict D_s (fun y ↦ linearPC u₀ u t y (ξ ω)) x₁,
        fun ω ↦ subdomainRestrict D_s (fun y ↦ linearPC u₀ u t y (ξ ω)) x₂; P] =
      subdomainCovKernel (fun i ↦ u i t) x₁ x₂ := by
  let f : X → Ω → ℝ := fun x ω ↦ subdomainRestrict D_s (fun y ↦ linearPC u₀ u t y (ξ ω)) x
  have hf_mem : ∀ x ∈ D_s, MemLp (f x) 2 P := fun x hx ↦ by
    have hpt : f x = fun ω ↦ u₀ t x + ∑ i : Fin d, u i t x * ξ ω i := by
      ext ω; simp only [f, subdomainRestrict_of_mem hx, linearPC_def]
    rw [hpt]
    exact (memLp_const _).add (memLp_finset_sum_ba Finset.univ (fun i ω ↦ u i t x * ξ ω i)
      (fun i _ ↦ (hMem i).const_mul _))
  have hf_int : ∀ x ∈ D_s, Integrable (f x) P := fun x hx ↦ (hf_mem x hx).integrable one_le_two
  have hg_mem : ∀ x ∈ D_s, MemLp (fun ω ↦ f x ω - subdomainRestrict D_s (u₀ t) x) 2 P :=
    fun x hx ↦ (hf_mem x hx).sub (memLp_const _)
  have hg_mean : ∀ x ∈ D_s, ∫ ω, (f x ω - subdomainRestrict D_s (u₀ t) x) ∂P = 0 := fun x hx ↦ by
    rw [integral_sub (hf_int x hx) (integrable_const _),
      integral_subdomainRestrict_linearPC D_s u₀ u ξ
        (fun i ↦ (hMem i).integrable one_le_two) hZero t x,
      integral_const, probReal_univ, one_smul, sub_self]
  change cov[f x₁, f x₂; P] = subdomainCovKernel (fun i ↦ u i t) x₁ x₂
  rw [← covariance_sub_const_left (hf_int x₁ hx₁) (subdomainRestrict D_s (u₀ t) x₁),
    ← covariance_sub_const_right (hf_int x₂ hx₂) (subdomainRestrict D_s (u₀ t) x₂),
    covariance_eq_sub (hg_mem x₁ hx₁) (hg_mem x₂ hx₂),
    hg_mean x₁ hx₁, hg_mean x₂ hx₂, mul_zero, sub_zero]
  exact cov_subdomainRestrict_linearPC D_s u₀ u ξ
    (fun i j ↦ (hMem i).integrable_mul (hMem j)) hOrth t hx₁ hx₂

variable [MeasurableSpace X]

/-- Exact algebraic equivalence of equations `(15)` and `(16)` in Section 3.2:
for every integrable family `x ↦ u_j(x) \phi_i(x)` on `D_s`,
`(1 / \sqrt{\mu_i}) \int_{D_s} (u_g^s(x, \xi) - u_0^s(x)) \phi_i(x) d\mu(x) =
  \sum_{j=1}^d a_{ij}^s \xi_j`. -/
theorem adaptedVarFromIntegral_eq_adaptedVarLinear {d : ℕ}
    (μ : Measure X) (D_s : Set X) (hD_s : MeasurableSet D_s)
    (mu_i : ℝ) (u₀ : X → ℝ) (u : Fin d → X → ℝ) (phi_i : X → ℝ)
    (hInt : ∀ j : Fin d, IntegrableOn (fun x ↦ u j x * phi_i x) D_s μ)
    (ξ : Fin d → ℝ) :
    adaptedVarFromIntegral μ D_s mu_i u₀ u phi_i ξ =
      adaptedVarLinear μ D_s mu_i u phi_i ξ := by
  rw [adaptedVarFromIntegral_def, adaptedVarLinear_def]
  have hae :
      (fun x ↦ (subdomainRestrict D_s (fun y ↦ u₀ y + ∑ j : Fin d, u j y * ξ j) x -
          subdomainRestrict D_s u₀ x) * phi_i x)
        =ᵐ[μ.restrict D_s]
      fun x ↦ ∑ j : Fin d, (u j x * phi_i x) * ξ j := by
    filter_upwards [ae_restrict_mem hD_s] with x hx
    simp only [subdomainRestrict_of_mem hx, add_sub_cancel_left, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  obtain ⟨_, hsum⟩ := integrable_and_integral_finset_sum_ba (μ.restrict D_s) Finset.univ
    (fun j x ↦ (u j x * phi_i x) * ξ j) (fun j _ ↦ (hInt j).mul_const (ξ j))
  rw [integral_congr_ae hae, hsum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_mul_const, basisAdaptationCoeff_def]; ring

end AdaptationFormula

/-! ### Subdomain spatial Gram matrix and Hilbert KL spectral basis -/

section HilbertKL

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma inv_sqrt_mul_self_eq_one {x : ℝ} (hx : 0 < x) :
    (Real.sqrt x)⁻¹ * ((Real.sqrt x)⁻¹ * x) = 1 := by
  have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx.le
  calc
    (Real.sqrt x)⁻¹ * ((Real.sqrt x)⁻¹ * x)
        = (Real.sqrt x)⁻¹ * ((Real.sqrt x)⁻¹ * (Real.sqrt x * Real.sqrt x)) := by rw [hsq]
    _ = 1 := by field_simp [(Real.sqrt_pos.mpr hx).ne']

/-- Symmetry (`IsHermitian`) of the spatial Gram matrix `subdomainGramMatrix u`
via `Matrix.isHermitian_gram`. -/
theorem isHermitian_subdomainGramMatrix {d : ℕ} (u : Fin d → H) :
    (subdomainGramMatrix u).IsHermitian := by
  rw [subdomainGramMatrix_def]; exact Matrix.isHermitian_gram ℝ u

/-- Positive semidefiniteness of the spatial Gram matrix `subdomainGramMatrix u`
via `Matrix.posSemidef_gram`. -/
theorem posSemidef_subdomainGramMatrix {d : ℕ} (u : Fin d → H) :
    (subdomainGramMatrix u).PosSemidef := by
  rw [subdomainGramMatrix_def]; exact Matrix.posSemidef_gram ℝ u

/-- Fundamental identity: for every positive eigenvalue `\mu_i > 0`, the basis adaptation matrix
entry `a_{ij} = \mu_i^{-1/2} \langle u_j, \phi_i \rangle` equals the Gram eigenvector coordinate
`V_{ij}`. -/
theorem HilbertKLBasis.adaptMatrix_eq_gramVec {d : ℕ} {u : Fin d → H}
    (B : HilbertKLBasis u) {i : Fin d} (hpos : 0 < B.eigval i) (j : Fin d) :
    B.adaptMatrix i j = B.gramVec i j := by
  rw [adaptMatrix_apply, eigenfun_def, inner_smul_right, inner_sum]
  simp only [inner_smul_right]
  have hsum : ∑ k : Fin d, B.gramVec i k * inner ℝ (u j) (u k) =
      B.eigval i * B.gramVec i j := by
    convert B.gram_eig i j using 1
    exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  rw [hsum]
  have h1 := inv_sqrt_mul_self_eq_one hpos
  linear_combination B.gramVec i j * h1

/-- Inner product between two Hilbert KL eigenfunctions for positive eigenvalues:
`\langle \phi_i, \phi_k \rangle_H = \delta_{ik}`. -/
theorem HilbertKLBasis.inner_eigenfun {d : ℕ} {u : Fin d → H}
    (B : HilbertKLBasis u) {i k : Fin d} (hi : 0 < B.eigval i) (hk : 0 < B.eigval k) :
    inner ℝ (B.eigenfun i) (B.eigenfun k) = if i = k then 1 else 0 := by
  rw [eigenfun_def, eigenfun_def, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
    sum_inner]
  have hinner :
      ∑ j : Fin d, inner ℝ (B.gramVec i j • u j) (∑ m : Fin d, B.gramVec k m • u m) =
        B.eigval k * ∑ j : Fin d, B.gramVec i j * B.gramVec k j := by
    simp only [inner_smul_left, RCLike.conj_to_real, inner_sum, inner_smul_right, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h : ∑ m : Fin d, B.gramVec k m * inner ℝ (u j) (u m) =
        B.eigval k * B.gramVec k j := by
      convert B.gram_eig k j using 1
      exact Finset.sum_congr rfl fun m _ ↦ mul_comm _ _
    calc
      ∑ m : Fin d, B.gramVec k m * (B.gramVec i j * inner ℝ (u j) (u m))
          = B.gramVec i j * ∑ m : Fin d, B.gramVec k m * inner ℝ (u j) (u m) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ ↦ by ring
      _ = B.eigval k * (B.gramVec i j * B.gramVec k j) := by rw [h]; ring
  rw [hinner, B.gramVec_orthonormal i k]
  by_cases hik : i = k
  · subst hik
    simp only [↓reduceIte, mul_one]
    exact inv_sqrt_mul_self_eq_one hi
  · simp [hik]

/-- Every Hilbert KL eigenfunction `\phi_i` with `\mu_i > 0` has unit norm: `‖\phi_i‖ = 1`. -/
theorem HilbertKLBasis.norm_eigenfun {d : ℕ} {u : Fin d → H}
    (B : HilbertKLBasis u) {i : Fin d} (hi : 0 < B.eigval i) :
    ‖B.eigenfun i‖ = 1 := by
  have hsq : ‖B.eigenfun i‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, B.inner_eigenfun hi hi]
    simp only [↓reduceIte]
  nlinarith [norm_nonneg (B.eigenfun i)]

/-- Every eigenfunction `\phi_i` with `\mu_i > 0` satisfies the Hilbert KL covariance eigenvalue
equation `T(\phi_i) = \mu_i \phi_i` (equation `(14)` of Section 3.2). -/
theorem HilbertKLBasis.subdomainCovOp_eigenfun {d : ℕ} {u : Fin d → H}
    (B : HilbertKLBasis u) {i : Fin d} (hi : 0 < B.eigval i) :
    subdomainCovOp u (B.eigenfun i) = B.eigval i • B.eigenfun i := by
  rw [subdomainCovOp_def]
  have hsqrt_ne : Real.sqrt (B.eigval i) ≠ 0 := (Real.sqrt_pos.mpr hi).ne'
  have hsq : Real.sqrt (B.eigval i) * Real.sqrt (B.eigval i) = B.eigval i :=
    Real.mul_self_sqrt hi.le
  have hcoeff : ∀ j : Fin d, inner ℝ (u j) (B.eigenfun i) =
      Real.sqrt (B.eigval i) * B.gramVec i j := fun j ↦ by
    have h := B.adaptMatrix_eq_gramVec hi j
    rw [adaptMatrix_apply] at h
    rw [← h]; field_simp [hsqrt_ne]
  simp_rw [hcoeff, mul_smul, ← Finset.smul_sum]
  rw [eigenfun_def, smul_smul]
  congr 1
  conv_lhs => rw [← mul_one (Real.sqrt (B.eigval i)), ← mul_inv_cancel₀ hsqrt_ne, ← mul_assoc, hsq]

/-- Row orthonormality of the basis adaptation matrix on positive-eigenvalue rows:
`\sum_{j : Fin d} a_{ij} a_{kj} = \delta_{ik}`. -/
theorem HilbertKLBasis.adaptMatrix_row_orthonormal {d : ℕ} {u : Fin d → H}
    (B : HilbertKLBasis u) {i k : Fin d} (hi : 0 < B.eigval i) (hk : 0 < B.eigval k) :
    ∑ j : Fin d, B.adaptMatrix i j * B.adaptMatrix k j = if i = k then 1 else 0 := by
  simp_rw [B.adaptMatrix_eq_gramVec hi _, B.adaptMatrix_eq_gramVec hk _]
  exact B.gramVec_orthonormal i k

/-- Column completeness of the Gram eigenvectors:
`\sum_{i : Fin d} V_{ij} V_{ik} = \delta_{jk}`. -/
theorem HilbertKLBasis.gramVec_col_orthonormal {d : ℕ} {u : Fin d → H}
    (B : HilbertKLBasis u) (j k : Fin d) :
    ∑ i : Fin d, B.gramVec i j * B.gramVec i k = if j = k then 1 else 0 := by
  let V : Matrix (Fin d) (Fin d) ℝ := Matrix.of B.gramVec
  have hVVt : V * Vᵀ = 1 := by
    ext i m
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply, V]
    exact B.gramVec_orthonormal i m
  have hVtV : Vᵀ * V = 1 := mul_eq_one_comm.mp hVVt
  simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply, V]
    using congrFun (congrFun hVtV j) k

/-- Zero-eigenvalue modes vanish identically: if `\mu_i = 0`, then `\sum_j V_{ij} u_j = 0`. -/
theorem HilbertKLBasis.sum_gramVec_smul_eq_zero_of_eigval_eq_zero {d : ℕ} {u : Fin d → H}
    (B : HilbertKLBasis u) {i : Fin d} (h0 : B.eigval i = 0) :
    ∑ j : Fin d, B.gramVec i j • u j = 0 := by
  have hnorm : ‖∑ j : Fin d, B.gramVec i j • u j‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    simp only [inner_smul_left, RCLike.conj_to_real, inner_sum, inner_smul_right]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    calc
      ∑ k : Fin d, B.gramVec i k * (B.gramVec i j * inner ℝ (u j) (u k))
          = B.gramVec i j * ∑ k : Fin d, inner ℝ (u j) (u k) * B.gramVec i k := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
      _ = 0 := by rw [B.gram_eig i j, h0, zero_mul, mul_zero]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)

/-- Exact Hilbert KL reconstruction of each spatial coefficient vector `u_j`
(and hence of the full linear PC field `u_g^s - u_0^s`):
`u_j = \sum_{i : Fin d} \sqrt{\mu_i} a_{ij} \phi_i`. -/
theorem HilbertKLBasis.coeff_eq_sum_eigenfun {d : ℕ} {u : Fin d → H}
    (B : HilbertKLBasis u) (j : Fin d) :
    u j = ∑ i : Fin d, (Real.sqrt (B.eigval i) * B.adaptMatrix i j) • B.eigenfun i := by
  have hterm : ∀ i : Fin d,
      (Real.sqrt (B.eigval i) * B.adaptMatrix i j) • B.eigenfun i =
        B.gramVec i j • ∑ k : Fin d, B.gramVec i k • u k := fun i ↦ by
    rcases (B.eigval_nonneg i).eq_or_lt with h0 | hpos
    · rw [B.sum_gramVec_smul_eq_zero_of_eigval_eq_zero h0.symm, smul_zero, ← h0, Real.sqrt_zero,
        zero_mul, zero_smul]
    · rw [B.adaptMatrix_eq_gramVec hpos j, eigenfun_def, smul_smul]
      congr 1; field_simp [(Real.sqrt_pos.mpr hpos).ne']
  simp_rw [hterm, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  have hcol : ∀ k : Fin d,
      ∑ i : Fin d, (B.gramVec i j * B.gramVec i k) • u k =
        if j = k then u k else 0 := fun k ↦ by
    rw [← Finset.sum_smul, B.gramVec_col_orthonormal j k]
    by_cases hjk : j = k <;> simp [hjk]
  simp [hcol]

/-- Exact Hilbert KL expansion of the centered linear PC field (equation `(13)` of Section 3.2):
`\sum_j \xi_j u_j = \sum_i \sqrt{\mu_i} (\sum_j a_{ij} \xi_j) \phi_i`. -/
theorem HilbertKLBasis.kl_reconstruction {d : ℕ} {u : Fin d → H}
    (B : HilbertKLBasis u) (ξ : Fin d → ℝ) :
    ∑ j : Fin d, ξ j • u j =
      ∑ i : Fin d, (Real.sqrt (B.eigval i) * (∑ j : Fin d, B.adaptMatrix i j * ξ j)) •
        B.eigenfun i := by
  conv_lhs => arg 2; ext j; rw [B.coeff_eq_sum_eigenfun j, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum, Finset.sum_smul]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul]; congr 1; ring

/-- Trace-energy identity: the sum of squared spatial norms equals the sum of KL eigenvalues,
`\sum_{j : Fin d} ‖u_j‖^2 = \sum_{i : Fin d} \mu_i`. -/
theorem HilbertKLBasis.sum_norm_sq_eq_sum_eigval {d : ℕ} {u : Fin d → H}
    (B : HilbertKLBasis u) :
    ∑ j : Fin d, ‖u j‖ ^ 2 = ∑ i : Fin d, B.eigval i := by
  have htr : ∑ j : Fin d, inner ℝ (u j) (u j) = ∑ i : Fin d, B.eigval i := by
    have h1 : ∑ j : Fin d, inner ℝ (u j) (u j) =
        ∑ j : Fin d, ∑ k : Fin d, (if j = k then 1 else 0) * inner ℝ (u j) (u k) :=
      Finset.sum_congr rfl fun j _ ↦ by simp
    rw [h1]
    simp_rw [← B.gramVec_col_orthonormal, Finset.sum_mul]
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext k; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    have hrow : ∑ j : Fin d, ∑ k : Fin d, B.gramVec i j * B.gramVec i k * inner ℝ (u j) (u k) =
        ∑ j : Fin d, B.gramVec i j * ∑ k : Fin d, inner ℝ (u j) (u k) * B.gramVec i k := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hrow]
    simp_rw [B.gram_eig i, mul_left_comm (B.gramVec i _) (B.eigval i), ← Finset.mul_sum]
    simp [B.gramVec_orthonormal i i]
  simpa only [real_inner_self_eq_norm_sq] using htr

/-- Unconditional existence of a sorted Hilbert KL basis for any `d`-mode spatial coefficient
family `u : Fin d → H`, constructed via the spectral theorem for the symmetric positive
semidefinite Gram matrix `subdomainGramMatrix u`. -/
theorem exists_hilbertKLBasis {d : ℕ} (u : Fin d → H) :
    Nonempty (HilbertKLBasis u) := by
  by_cases hd : d = 0
  · subst hd
    exact ⟨⟨fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0,
      fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩⟩
  · have hHerm := isHermitian_subdomainGramMatrix u
    have hPSD := posSemidef_subdomainGramMatrix u
    let ev : Fin d → ℝ := hHerm.eigenvalues
    let σ : Equiv.Perm (Fin d) := Tuple.sort (fun i ↦ OrderDual.toDual (ev i))
    let eigval : Fin d → ℝ := fun i ↦ ev (σ i)
    let gramVec : Fin d → Fin d → ℝ := fun i j ↦ hHerm.eigenvectorBasis (σ i) j
    have hgram_orth : ∀ i k, ∑ j : Fin d, gramVec i j * gramVec k j = if i = k then 1 else 0 := by
      intro i k
      have hbasis := hHerm.eigenvectorBasis.orthonormal
      have hinner : inner ℝ (hHerm.eigenvectorBasis (σ i)) (hHerm.eigenvectorBasis (σ k)) =
          if i = k then 1 else 0 := by
        by_cases hik : i = k
        · subst hik; simp [hbasis.1 (σ i)]
        · simp [hik, hbasis.2 (fun h ↦ hik (σ.injective h))]
      rw [PiLp.inner_apply] at hinner
      simpa only [RCLike.inner_apply, conj_trivial, mul_comm, gramVec] using hinner
    have hgram_eig : ∀ i j, ∑ k : Fin d, inner ℝ (u j) (u k) * gramVec i k =
        eigval i * gramVec i j := fun i j ↦ by
      simpa only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul,
        subdomainGramMatrix_apply, gramVec, eigval] using
        congrFun (hHerm.mulVec_eigenvectorBasis (σ i)) j
    exact ⟨⟨eigval, gramVec, fun i ↦ hPSD.eigenvalues_nonneg (σ i),
      fun _ _ hle ↦ Tuple.monotone_sort (fun i ↦ OrderDual.toDual (ev i)) hle,
      hgram_orth, hgram_eig⟩⟩

/-- If the input random variables `\xi_1, \dots, \xi_d` are integrable with zero mean, then every
adapted variable `\eta_i = \sum_j a_{ij} \xi_j` has zero mean (`\mathbb{E}[\eta_i] = 0`). -/
theorem HilbertKLBasis.adaptedVar_mean_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {u : Fin d → H} (B : HilbertKLBasis u)
    (ξ : Ω → Fin d → ℝ)
    (hInt : ∀ j, Integrable (fun ω ↦ ξ ω j) P)
    (hZero : ∀ j, ∫ ω, ξ ω j ∂P = 0)
    (i : Fin d) :
    ∫ ω, (∑ j : Fin d, B.adaptMatrix i j * ξ ω j) ∂P = 0 := by
  obtain ⟨_, hsum⟩ := integrable_and_integral_finset_sum_ba P Finset.univ
    (fun j ω ↦ B.adaptMatrix i j * ξ ω j) (fun j _ ↦ (hInt j).const_mul _)
  rw [hsum]
  simp [integral_const_mul, hZero]

/-- If the input random variables `\xi_1, \dots, \xi_d` are orthonormal in `L^2(P)`, then the
adapted variables `\eta_i = \sum_j a_{ij} \xi_j` for positive eigenvalues `\mu_i > 0` satisfy
`\mathbb{E}[\eta_i \eta_m] = \delta_{im}`. -/
theorem HilbertKLBasis.adaptedVar_orthonormal_L2 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {u : Fin d → H} (B : HilbertKLBasis u)
    (ξ : Ω → Fin d → ℝ)
    (hProdInt : ∀ j k, Integrable (fun ω ↦ ξ ω j * ξ ω k) P)
    (hOrth : ∀ j k, ∫ ω, ξ ω j * ξ ω k ∂P = if j = k then 1 else 0)
    {i m : Fin d} (hi : 0 < B.eigval i) (hm : 0 < B.eigval m) :
    ∫ ω, (∑ j : Fin d, B.adaptMatrix i j * ξ ω j) *
        (∑ k : Fin d, B.adaptMatrix m k * ξ ω k) ∂P =
      if i = m then 1 else 0 := by
  rw [integral_sum_mul_sum_orth ξ hProdInt hOrth (B.adaptMatrix i) (B.adaptMatrix m)]
  exact B.adaptMatrix_row_orthonormal hi hm

/-- `ProbabilityTheory.covariance` bridge for the adapted random variables: for zero-mean
`L^2(P)`-orthonormal `\xi_1, \dots, \xi_d` and positive eigenvalues `\mu_i, \mu_m > 0`,
`cov[\eta_i, \eta_m; P] = \delta_{im}`. -/
theorem HilbertKLBasis.covariance_adaptedVar_eq_delta {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} {u : Fin d → H} (B : HilbertKLBasis u)
    (ξ : Ω → Fin d → ℝ)
    (hMem : ∀ j, MemLp (fun ω ↦ ξ ω j) 2 P)
    (hZero : ∀ j, ∫ ω, ξ ω j ∂P = 0)
    (hOrth : ∀ j k, ∫ ω, ξ ω j * ξ ω k ∂P = if j = k then 1 else 0)
    {i m : Fin d} (hi : 0 < B.eigval i) (hm : 0 < B.eigval m) :
    cov[fun ω ↦ ∑ j : Fin d, B.adaptMatrix i j * ξ ω j,
        fun ω ↦ ∑ k : Fin d, B.adaptMatrix m k * ξ ω k; P] =
      if i = m then 1 else 0 := by
  have hmem_η : ∀ q : Fin d, MemLp (fun ω ↦ ∑ j : Fin d, B.adaptMatrix q j * ξ ω j) 2 P :=
    fun q ↦ memLp_finset_sum_ba Finset.univ (fun j ω ↦ B.adaptMatrix q j * ξ ω j)
      (fun j _ ↦ (hMem j).const_mul (B.adaptMatrix q j))
  rw [covariance_eq_sub (hmem_η i) (hmem_η m)]
  simp only [Pi.mul_apply]
  have hint : ∀ j, Integrable (fun ω ↦ ξ ω j) P := fun j ↦ (hMem j).integrable one_le_two
  have hprod : ∀ j k, Integrable (fun ω ↦ ξ ω j * ξ ω k) P :=
    fun j k ↦ (hMem j).integrable_mul (hMem k)
  rw [B.adaptedVar_orthonormal_L2 ξ hprod hOrth hi hm,
    B.adaptedVar_mean_zero ξ hint hZero i, B.adaptedVar_mean_zero ξ hint hZero m]
  simp

end HilbertKL

end Papers.arxiv_2103_03316
