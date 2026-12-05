module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Bolten, Marco Donatelli, Paola
   Ferrari, Isabella Furci, "A Symbol-Based Analysis for Multigrid Methods for Block-Circulant
   and Block-Toeplitz Systems", arXiv:2101.06434, https://arxiv.org/abs/2101.06434, DOI:
   https://doi.org/10.1137/21m1390554. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_06434.MultilevelDefs

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Multilevel Tensor-Product Projectors: Lemmas 6.1–6.5 (`\label{sect:multiD}`)

Formalization of Lemmas 6.1–6.5 (`\label{lemma:prop_kron_p}`, `\label{lemma:positivity_kron_p}`,
`\label{lemma:tensor_s}`, `\label{lemma:eigenvector_one_multi}`, `\label{lemma:limit_s_multi}`)
from Section 6 (`\label{sect:multiD}`, lines 1879–2029) of Bolten, Donatelli, Ferrari, and Furci
(`arXiv:2101.06434v2`), with the 2D anisotropic counterexample to literal Lemma 6.5 and its sharp
repaired versions (uniform boundedness and exact multivariable zero limit), under standard Lean
axioms.

## Main declarations

* `multilevelTensorSymbol_mulVec_piVec_eigenvector`: tensor eigenvector preservation at
  $\boldsymbol{\theta}_0$ and annihilation on every nonzero corner $\varepsilon \ne 0$.
* `multilevelSymbolGram_multilevelTensorSymbol` (`\label{lemma:prop_kron_p}`, Lemma 6.1),
  `satisfiesMultilevelSymbolConditionI_multilevelTensorSymbol` (`\label{lemma:positivity_kron_p}`,
  Lemma 6.2), `multilevelSymbolProjector_multilevelTensorSymbol` (`\label{lemma:tensor_s}`,
  Lemma 6.3), `satisfiesMultilevelSymbolConditionII_multilevelTensorSymbol`
  (`\label{lemma:eigenvector_one_multi}`, Lemma 6.4).
* `hermitianMaxEigenvalue_multilevelSymbolProjector_tensor`, `one_sub_prod_le_sum_one_sub`,
  `one_sub_le_one_sub_prod`, `hermitianMinEigenvalue_multilevelTensorSumSymbol_ge`,
  `re_dotProduct_one_sub_multilevelSymbolProjector_le_sum`: spectral and product-complement bounds.
* `exists_counterexample_limit_s_multi_anisotropic`: 2D anisotropic counterexample to literal
  Lemma 6.5 (`\label{lemma:limit_s_multi}`, line 2005) with $c_1 = 1/4 \ne 0 = c_2$.
* `multilevelSymbolProjector_ratio_global_le`, `multilevelSymbolProjector_ratio_eventually_le`,
  `tendsto_multilevelSymbolProjector_ratio_zero`,
  `satisfiesMultilevelSymbolConditionIII_fin_one`: sharp repaired Lemma 6.5 theorems.

## Formalization notes

In `arXiv:2101.06434v2`, Lemma 6.5 (`\label{lemma:limit_s_multi}`, lines 2001–2018) asserts that
the full multivariable limit `\eqref{eqn:condition_on_s_f_multi}` exists whenever each 1D factor
satisfies Condition `(iii)`. When 1D limits differ across axes (e.g. $p_1(\theta_1) = 1 +
e^{i\theta_1}$ with $c_1 = 1/4$ and $p_2(\theta_2) = (1 + e^{i\theta_2})^2$ with $c_2 = 0$
against $f(\theta_1, \theta_2) = (2 - 2\cos\theta_1) + (2 - 2\cos\theta_2)$), the axis limits are
$1/4$ and $0$, so the multivariable limit does not exist
(`exists_counterexample_limit_s_multi_anisotropic`). Uniform ratio boundedness holds universally
(sufficient for multilevel TGM optimality), and the exact multivariable limit equals $0$ whenever
all 1D limits equal $0$ (see `README.md`, `## Formalization Notes`).
-/

public section

open scoped BigOperators ComplexOrder InnerProductSpace Kronecker Matrix MatrixOrder
  Matrix.Norms.L2Operator Topology

namespace Papers.arxiv_2101_06434

open Filter Matrix

/-! ### 1. Lemmas 6.1–6.4: Gram Factorization, Condition `(i)`, Tensor `s`, Condition `(ii)` -/

section MultilevelTensorLemmas

/-- **Tensor eigenvector preservation and corner annihilation**: if each 1D symbol satisfies
$\mathbf{p}_\ell(\theta_{0,\ell}) q_{0,\ell} = \mu_{0,\ell} q_{0,\ell}$ and
$\mathbf{p}_\ell(\theta_{0,\ell} + \pi) q_{0,\ell} = 0$, then the tensor symbol preserves
$\bigotimes_\ell q_{0,\ell}$ at $\boldsymbol{\theta}_0$ with eigenvalue $\prod_\ell \mu_{0,\ell}$
and annihilates $\bigotimes_\ell q_{0,\ell}$ at every nonzero corner $\varepsilon \ne 0$. -/
theorem multilevelTensorSymbol_mulVec_piVec_eigenvector {m : ℕ} {r : Fin m → ℕ}
    {p : ∀ ℓ : Fin m, ℝ → Matrix (Fin (r ℓ)) (Fin (r ℓ)) ℂ} {θ₀ : Fin m → ℝ}
    {q₀ : ∀ ℓ : Fin m, Fin (r ℓ) → ℂ} {μ₀ : Fin m → ℂ}
    (h0 : ∀ ℓ : Fin m, p ℓ (θ₀ ℓ) *ᵥ q₀ ℓ = μ₀ ℓ • q₀ ℓ)
    (hpi : ∀ ℓ : Fin m, p ℓ (θ₀ ℓ + Real.pi) *ᵥ q₀ ℓ = 0) :
    multilevelTensorSymbol p θ₀ *ᵥ piVec q₀ = (∏ ℓ : Fin m, μ₀ ℓ) • piVec q₀ ∧
      ∀ ε : Fin m → Bool, ε ≠ (fun _ ↦ false) →
        multilevelTensorSymbol p (cornerShift θ₀ ε) *ᵥ piVec q₀ = 0 := by
  refine ⟨?_, fun ε hε ↦ ?_⟩
  · rw [multilevelTensorSymbol_def, piKronecker_mulVec_piVec]; simp_rw [h0]; exact piVec_smul μ₀ q₀
  · have hex : ∃ ℓ : Fin m, ε ℓ = true := by
      by_contra h; push Not at h; exact hε (funext fun ℓ ↦ Bool.eq_false_iff.mpr (h ℓ))
    rcases hex with ⟨ℓ₀, hℓ₀⟩
    rw [multilevelTensorSymbol_def, piKronecker_mulVec_piVec]
    exact piVec_eq_zero_of_exists ⟨ℓ₀, by simp [cornerShift_apply, hℓ₀, hpi ℓ₀]⟩

/-- **Lemma 6.1 (`\label{lemma:prop_kron_p}`, lines 1900–1951)**: the multilevel Gram matrix of
the tensor-product symbol factors as the Kronecker product of the 1D Gram matrices. -/
theorem multilevelSymbolGram_multilevelTensorSymbol {m : ℕ} {r : Fin m → ℕ}
    (p : ∀ ℓ : Fin m, ℝ → Matrix (Fin (r ℓ)) (Fin (r ℓ)) ℂ) (θ : Fin m → ℝ) :
    multilevelSymbolGram (multilevelTensorSymbol p) θ =
      piKronecker fun ℓ : Fin m ↦ symbolGram (p ℓ) (θ ℓ) := by
  classical
  ext x y
  simp only [multilevelSymbolGram_def, Matrix.sum_apply, multilevelTensorSymbol_def,
    piKronecker_conjTranspose, piKronecker_mul, piKronecker_apply]
  have hsym : ∀ ℓ : Fin m,
      symbolGram (p ℓ) (θ ℓ) (x ℓ) (y ℓ) =
        ∑ b : Bool, ((p ℓ (if b then θ ℓ + Real.pi else θ ℓ))ᴴ *
          p ℓ (if b then θ ℓ + Real.pi else θ ℓ)) (x ℓ) (y ℓ) := fun ℓ ↦ by
    rw [Fintype.sum_bool, add_comm]; simp [symbolGram_def]
  simp_rw [hsym, Fintype.prod_sum, cornerShift_apply]

/-- **Lemma 6.2 (`\label{lemma:positivity_kron_p}`, lines 1952–1961)**: if every 1D symbol
$\mathbf{p}_\ell$ satisfies Condition `(i)`, then the tensor-product symbol satisfies multilevel
Condition `(i)` (`\eqref{eqn:condition_on_p_multi}`). -/
theorem satisfiesMultilevelSymbolConditionI_multilevelTensorSymbol {m : ℕ} {r : Fin m → ℕ}
    {p : ∀ ℓ : Fin m, ℝ → Matrix (Fin (r ℓ)) (Fin (r ℓ)) ℂ}
    (hp : ∀ ℓ : Fin m, SatisfiesSymbolConditionI (p ℓ)) :
    SatisfiesMultilevelSymbolConditionI (multilevelTensorSymbol p) := by
  rw [satisfiesMultilevelSymbolConditionI_iff]
  intro θ; rw [multilevelSymbolGram_multilevelTensorSymbol]
  exact posDef_piKronecker fun ℓ ↦ (satisfiesSymbolConditionI_iff _).mp (hp ℓ) (θ ℓ)

/-- **Lemma 6.3 (`\label{lemma:tensor_s}`, lines 1962–1986)**: under 1D Condition `(i)`, the
multilevel projector symbol factors as $\mathbf{s}(\boldsymbol{\theta}) =
\bigotimes_{\ell = 1}^m \mathbf{s}_{r_\ell}(\theta_\ell)$. -/
theorem multilevelSymbolProjector_multilevelTensorSymbol {m : ℕ} {r : Fin m → ℕ}
    {p : ∀ ℓ : Fin m, ℝ → Matrix (Fin (r ℓ)) (Fin (r ℓ)) ℂ}
    (hp : ∀ ℓ : Fin m, SatisfiesSymbolConditionI (p ℓ)) (θ : Fin m → ℝ) :
    multilevelSymbolProjector (multilevelTensorSymbol p) θ =
      piKronecker fun ℓ : Fin m ↦ symbolProjector (p ℓ) (θ ℓ) := by
  classical
  rw [multilevelSymbolProjector_def, multilevelSymbolGram_multilevelTensorSymbol,
    piKronecker_inv fun ℓ ↦ ((satisfiesSymbolConditionI_iff _).mp (hp ℓ) (θ ℓ)).isUnit,
    multilevelTensorSymbol_def, piKronecker_conjTranspose, piKronecker_mul, piKronecker_mul]
  congr 1; funext ℓ; rw [← symbolProjector_def]

/-- **Lemma 6.4 (`\label{lemma:eigenvector_one_multi}`, lines 1987–1999)**: if every 1D symbol
satisfies Conditions `(i)` and `(ii)` at $\theta_{0,\ell}$ with vector $q_{0,\ell}$, then
$\mathbf{s}(\boldsymbol{\theta}_0) \bigotimes_\ell q_{0,\ell} = \bigotimes_\ell q_{0,\ell}$. -/
theorem satisfiesMultilevelSymbolConditionII_multilevelTensorSymbol {m : ℕ} {r : Fin m → ℕ}
    {p : ∀ ℓ : Fin m, ℝ → Matrix (Fin (r ℓ)) (Fin (r ℓ)) ℂ} {θ₀ : Fin m → ℝ}
    {q₀ : ∀ ℓ : Fin m, Fin (r ℓ) → ℂ}
    (hp : ∀ ℓ : Fin m, SatisfiesSymbolConditionI (p ℓ))
    (hq : ∀ ℓ : Fin m, SatisfiesSymbolConditionII (p ℓ) (θ₀ ℓ) (q₀ ℓ)) :
    SatisfiesMultilevelSymbolConditionII (multilevelTensorSymbol p) θ₀ (piVec q₀) := by
  rw [satisfiesMultilevelSymbolConditionII_iff,
    multilevelSymbolProjector_multilevelTensorSymbol hp θ₀, piKronecker_mulVec_piVec]
  congr 1; funext ℓ; exact (satisfiesSymbolConditionII_iff _ _ _).mp (hq ℓ)

end MultilevelTensorLemmas

/-! ### 2. Product-Complement and Tensor-Sum Spectral Bounds -/

section ProductComplementBounds

private lemma prod_le_prod_nonneg {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
      rw [Finset.prod_insert hx, Finset.prod_insert hx]
      have hfx := hf x (Finset.mem_insert_self x s)
      have hfgx := hfg x (Finset.mem_insert_self x s)
      have hfs : ∀ i ∈ s, 0 ≤ f i := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      exact mul_le_mul hfgx (ih hfs fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi))
        (Finset.prod_nonneg hfs) (hfx.trans hfgx)

/-- Exact maximal eigenvalue factorization for a tensor-product projector symbol:
$\lambda_{\max}(\mathbf{s}(\boldsymbol{\theta})) =
\prod_\ell \lambda_{\max}(\mathbf{s}_{r_\ell}(\theta_\ell))$. -/
theorem hermitianMaxEigenvalue_multilevelSymbolProjector_tensor {m : ℕ} {r : Fin m → ℕ}
    [∀ ℓ, NeZero (r ℓ)] {p : ∀ ℓ : Fin m, ℝ → Matrix (Fin (r ℓ)) (Fin (r ℓ)) ℂ}
    (hp : ∀ ℓ : Fin m, SatisfiesSymbolConditionI (p ℓ)) (θ : Fin m → ℝ) :
    hermitianMaxEigenvalue (multilevelSymbolProjector (multilevelTensorSymbol p) θ) =
      ∏ ℓ : Fin m, maxHermitianEigenvalue (symbolProjector (p ℓ) (θ ℓ)) := by
  rw [multilevelSymbolProjector_multilevelTensorSymbol hp θ,
    hermitianMaxEigenvalue_piKronecker fun ℓ ↦ posSemidef_symbolProjector (hp ℓ) (θ ℓ)]
  exact Finset.prod_congr rfl fun ℓ _ ↦
    hermitianMaxEigenvalue_fin_eq (isHermitian_symbolProjector (p ℓ) (θ ℓ))

/-- Union / telescoping bound for products in $[0, 1]$:
$1 - \prod_{i \in s} a_i \le \sum_{i \in s} (1 - a_i)$. -/
theorem one_sub_prod_le_sum_one_sub {ι : Type*} (s : Finset ι) {a : ι → ℝ}
    (ha : ∀ i ∈ s, 0 ≤ a i ∧ a i ≤ 1) :
    1 - ∏ i ∈ s, a i ≤ ∑ i ∈ s, (1 - a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
      have hx01 := ha x (Finset.mem_insert_self x s)
      have hs01 : ∀ i ∈ s, 0 ≤ a i ∧ a i ≤ 1 := fun i hi ↦ ha i (Finset.mem_insert_of_mem hi)
      have hprod_le1 : ∏ i ∈ s, a i ≤ 1 :=
        Finset.prod_le_one₀ (fun i hi ↦ (hs01 i hi).1) (fun i hi ↦ (hs01 i hi).2)
      have hih := ih hs01
      rw [Finset.prod_insert hx, Finset.sum_insert hx]; nlinarith

/-- Lower bound for product complements in $[0, 1]$:
$1 - a_{i_0} \le 1 - \prod_{i \in s} a_i$ for every $i_0 \in s$. -/
theorem one_sub_le_one_sub_prod {ι : Type*} {s : Finset ι} {a : ι → ℝ}
    (ha : ∀ i ∈ s, 0 ≤ a i ∧ a i ≤ 1) {i₀ : ι} (hi₀ : i₀ ∈ s) :
    1 - a i₀ ≤ 1 - ∏ i ∈ s, a i := by
  classical
  have hprod_erase : ∏ i ∈ s.erase i₀, a i ≤ 1 :=
    Finset.prod_le_one₀ (fun i hi ↦ (ha i (Finset.mem_of_mem_erase hi)).1)
      (fun i hi ↦ (ha i (Finset.mem_of_mem_erase hi)).2)
  rw [← Finset.mul_prod_erase s a hi₀]; nlinarith [(ha i₀ hi₀).1]

/-- Minimal eigenvalue lower bound for a tensor-sum stiffness symbol
$\mathbf{f}(\boldsymbol{\theta}) = \sum_\ell (\bigotimes_{j \ne \ell} M_j(\theta_j)) \otimes
\mathbf{f}_\ell(\theta_\ell)$. -/
theorem hermitianMinEigenvalue_multilevelTensorSumSymbol_ge {m : ℕ} {r : Fin m → ℕ}
    [∀ ℓ, NeZero (r ℓ)] {f M : ∀ ℓ : Fin m, ℝ → Matrix (Fin (r ℓ)) (Fin (r ℓ)) ℂ}
    {θ : Fin m → ℝ} {μ : Fin m → ℝ}
    (hf : ∀ ℓ : Fin m, (f ℓ (θ ℓ)).PosSemidef) (hM : ∀ ℓ : Fin m, (M ℓ (θ ℓ)).PosSemidef)
    (hμ : ∀ ℓ : Fin m, 0 ≤ μ ℓ ∧ μ ℓ ≤ minHermitianEigenvalue (M ℓ (θ ℓ))) :
    ∑ ℓ : Fin m, (∏ j ∈ Finset.univ.erase ℓ, μ j) * minHermitianEigenvalue (f ℓ (θ ℓ)) ≤
      hermitianMinEigenvalue (multilevelTensorSumSymbol f M θ) := by
  rw [multilevelTensorSumSymbol_def]
  have hterm_psd : ∀ ℓ : Fin m,
      (piKronecker fun j : Fin m ↦ if j = ℓ then f j (θ j) else M j (θ j)).PosSemidef := fun ℓ ↦
    posSemidef_piKronecker fun j ↦ by
      split_ifs
      · exact hf j
      · exact hM j
  refine (Finset.sum_le_sum fun ℓ _ ↦ ?_).trans
    (sum_hermitianMinEigenvalue_le Finset.univ fun ℓ _ ↦ (hterm_psd ℓ).isHermitian)
  rw [hermitianMinEigenvalue_piKronecker (fun j ↦ by
      split_ifs
      · exact hf j
      · exact hM j),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ℓ)]
  simp only [↓reduceIte]
  rw [hermitianMinEigenvalue_fin_eq (hf ℓ).isHermitian, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (minHermitianEigenvalue_nonneg (hf ℓ))
  refine prod_le_prod_nonneg (Finset.univ.erase ℓ) (fun j _ ↦ (hμ j).1) fun j hj ↦ ?_
  have hne : j ≠ ℓ := (Finset.mem_erase.mp hj).1
  simp only [hne, ↓reduceIte]
  rw [hermitianMinEigenvalue_fin_eq (hM j).isHermitian]; exact (hμ j).2

/-- **Rayleigh quotient union bound**: for any unit vectors $q_{0,\ell}$ and
$Q_0 = \bigotimes_\ell q_{0,\ell}$,
$\mathrm{Re}(Q_0^H (I - \mathbf{s}(\boldsymbol{\theta})) Q_0) \le
\sum_\ell \mathrm{Re}(q_{0,\ell}^H (I - \mathbf{s}_{r_\ell}(\theta_\ell)) q_{0,\ell})$. -/
theorem re_dotProduct_one_sub_multilevelSymbolProjector_le_sum {m : ℕ} {r : Fin m → ℕ}
    {p : ∀ ℓ : Fin m, ℝ → Matrix (Fin (r ℓ)) (Fin (r ℓ)) ℂ}
    (hp : ∀ ℓ : Fin m, SatisfiesSymbolConditionI (p ℓ))
    {q₀ : ∀ ℓ : Fin m, Fin (r ℓ) → ℂ} (hq1 : ∀ ℓ : Fin m, ‖WithLp.toLp 2 (q₀ ℓ)‖ = 1)
    (θ : Fin m → ℝ) :
    RCLike.re (star (piVec q₀) ⬝ᵥ
      ((1 - multilevelSymbolProjector (multilevelTensorSymbol p) θ) *ᵥ piVec q₀)) ≤
      ∑ ℓ : Fin m,
        RCLike.re (star (q₀ ℓ) ⬝ᵥ ((1 - symbolProjector (p ℓ) (θ ℓ)) *ᵥ q₀ ℓ)) := by
  let a : Fin m → ℝ := fun ℓ ↦
    RCLike.re (star (q₀ ℓ) ⬝ᵥ (symbolProjector (p ℓ) (θ ℓ) *ᵥ q₀ ℓ))
  have hq_self : ∀ ℓ : Fin m, RCLike.re (star (q₀ ℓ) ⬝ᵥ q₀ ℓ) = 1 := fun ℓ ↦ by
    have h1 := hermitianNormSq_one (I := Fin (r ℓ)) (𝕜 := ℂ) (q₀ ℓ)
    rw [hermitianNormSq_def, one_mulVec, hq1 ℓ, one_pow] at h1; exact h1
  have ha01 : ∀ ℓ : Fin m, 0 ≤ a ℓ ∧ a ℓ ≤ 1 := fun ℓ ↦ by
    have hnn := (posSemidef_symbolProjector (hp ℓ) (θ ℓ)).re_dotProduct_nonneg (q₀ ℓ)
    have hle := (posSemidef_one_sub_symbolProjector (hp ℓ) (θ ℓ)).re_dotProduct_nonneg (q₀ ℓ)
    rw [sub_mulVec, one_mulVec, dotProduct_sub, map_sub, hq_self ℓ] at hle
    exact ⟨hnn, by linarith⟩
  have hQ1 : RCLike.re (star (piVec q₀) ⬝ᵥ piVec q₀) = 1 := by
    have h1 := hermitianNormSq_one (I := ∀ ℓ : Fin m, Fin (r ℓ)) (𝕜 := ℂ) (piVec q₀)
    rw [hermitianNormSq_def, one_mulVec, norm_piVec_eq_one hq1, one_pow] at h1; exact h1
  have hS_prod : RCLike.re (star (piVec q₀) ⬝ᵥ
      (multilevelSymbolProjector (multilevelTensorSymbol p) θ *ᵥ piVec q₀)) =
      ∏ ℓ : Fin m, a ℓ := by
    rw [multilevelSymbolProjector_multilevelTensorSymbol hp θ, piKronecker_mulVec_piVec,
      star_piVec, dotProduct_piVec]
    have hreal : ∀ ℓ : Fin m,
        star (q₀ ℓ) ⬝ᵥ (symbolProjector (p ℓ) (θ ℓ) *ᵥ q₀ ℓ) = ((a ℓ : ℝ) : ℂ) := fun ℓ ↦
      Complex.ext rfl (by simpa using
        (isHermitian_symbolProjector (p ℓ) (θ ℓ)).im_star_dotProduct_mulVec_self (q₀ ℓ))
    simp_rw [hreal, ← Complex.ofReal_prod]; exact Complex.ofReal_re _
  rw [sub_mulVec, one_mulVec, dotProduct_sub, map_sub, hQ1, hS_prod]
  simp_rw [sub_mulVec, one_mulVec, dotProduct_sub, map_sub, hq_self]
  exact one_sub_prod_le_sum_one_sub Finset.univ fun ℓ _ ↦ ha01 ℓ

end ProductComplementBounds

/-! ### 3. 2D Anisotropic Counterexample to Literal Lemma 6.5 (`\label{lemma:limit_s_multi}`) -/

section AnisotropicCounterexample

private lemma scalarMat_isHermitian {I : Type*} (a : ℝ) :
    (of (fun (_ _ : I) ↦ ((a : ℝ) : ℂ))).IsHermitian := by
  ext i j; simp [conjTranspose_apply]

private lemma scalarMat_posSemidef_iff {I : Type*} [Unique I] (a : ℝ) :
    (of (fun (_ _ : I) ↦ ((a : ℝ) : ℂ))).PosSemidef ↔ 0 ≤ a := by
  have : Fintype I := Unique.fintype
  have hH := scalarMat_isHermitian (I := I) a
  rw [posSemidef_iff_dotProduct_mulVec]
  refine ⟨fun ⟨_, h⟩ ↦ ?_, fun ha ↦ ⟨hH, fun x ↦ RCLike.nonneg_iff.mpr
    ⟨?_, hH.im_star_dotProduct_mulVec_self x⟩⟩⟩
  · have h0 := h (fun _ ↦ (1 : ℂ)); rw [RCLike.nonneg_iff] at h0
    simpa [dotProduct, mulVec] using h0.1
  · have hmul : (of (fun (_ _ : I) ↦ ((a : ℝ) : ℂ))) *ᵥ x = ((a : ℝ) : ℂ) • x := by
      funext i; rw [Subsingleton.elim i default]; simp [mulVec, dotProduct]
    rw [hmul, re_dotProduct_real_smul]; exact mul_nonneg ha (sq_nonneg _)

private lemma scalarMat_posDef_iff {I : Type*} [Unique I] (a : ℝ) :
    (of (fun (_ _ : I) ↦ ((a : ℝ) : ℂ))).PosDef ↔ 0 < a := by
  have : Fintype I := Unique.fintype
  have hH := scalarMat_isHermitian (I := I) a
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨fun ⟨_, h⟩ ↦ ?_, fun ha ↦ ⟨hH, fun x hx ↦ RCLike.pos_iff.mpr
    ⟨?_, hH.im_star_dotProduct_mulVec_self x⟩⟩⟩
  · have hne : (fun _ : I ↦ (1 : ℂ)) ≠ 0 := fun h0 ↦
      one_ne_zero (congrFun h0 default : (1 : ℂ) = 0)
    have h0 := h (x := fun _ ↦ (1 : ℂ)) hne; rw [RCLike.pos_iff] at h0
    simpa [dotProduct, mulVec] using h0.1
  · have hmul : (of (fun (_ _ : I) ↦ ((a : ℝ) : ℂ))) *ᵥ x = ((a : ℝ) : ℂ) • x := by
      funext i; rw [Subsingleton.elim i default]; simp [mulVec, dotProduct]
    have hnpos : 0 < ‖WithLp.toLp 2 x‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr fun h0 ↦ hx (congrArg WithLp.ofLp h0))
    rw [hmul, re_dotProduct_real_smul]; exact mul_pos ha hnpos

private lemma scalarMat_inv {a : ℝ} (ha : a ≠ 0) :
    (of (fun (_ _ : Fin 1) ↦ ((a : ℝ) : ℂ)))⁻¹ = of (fun (_ _ : Fin 1) ↦ ((a⁻¹ : ℝ) : ℂ)) := by
  refine Matrix.inv_eq_right_inv ?_
  ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
  simp only [Matrix.mul_apply, Fin.sum_univ_one, of_apply, Matrix.one_apply_eq]
  rw [← Complex.ofReal_mul, mul_inv_cancel₀ ha, Complex.ofReal_one]

private lemma hermitianMinEigenvalue_scalarMat {I : Type*} [Fintype I] [DecidableEq I] [Unique I]
    (a : ℝ) : hermitianMinEigenvalue (of (fun (_ _ : I) ↦ ((a : ℝ) : ℂ))) = a := by
  have hH := scalarMat_isHermitian (I := I) a
  have heq : of (fun (_ _ : I) ↦ ((a : ℝ) : ℂ)) = ((a : ℝ) : ℂ) • (1 : Matrix I I ℂ) := by
    ext i j; rw [Subsingleton.elim i j]; simp
  refine le_antisymm ?_ (le_hermitianMinEigenvalue_of_smul_one_le hH (heq ▸ le_rfl))
  have hq := hermitianMinEigenvalue_mul_norm_sq_le_re_dotProduct hH (fun _ : I ↦ (1 : ℂ))
  rw [show ‖WithLp.toLp 2 (fun _ : I ↦ (1 : ℂ))‖ ^ 2 = 1 by simp [EuclideanSpace.norm_sq_eq],
    mul_one] at hq
  simpa [dotProduct, mulVec] using hq

private lemma hermitianMaxEigenvalue_scalarMat {I : Type*} [Fintype I] [DecidableEq I] [Unique I]
    (a : ℝ) : hermitianMaxEigenvalue (of (fun (_ _ : I) ↦ ((a : ℝ) : ℂ))) = a := by
  have hH := scalarMat_isHermitian (I := I) a
  have heq : of (fun (_ _ : I) ↦ ((a : ℝ) : ℂ)) = ((a : ℝ) : ℂ) • (1 : Matrix I I ℂ) := by
    ext i j; rw [Subsingleton.elim i j]; simp
  refine le_antisymm (hermitianMaxEigenvalue_le_of_le_smul_one hH (heq ▸ le_rfl)) ?_
  have hq := re_dotProduct_le_hermitianMaxEigenvalue_mul_norm_sq hH (fun _ : I ↦ (1 : ℂ))
  rw [show ‖WithLp.toLp 2 (fun _ : I ↦ (1 : ℂ))‖ ^ 2 = 1 by simp [EuclideanSpace.norm_sq_eq],
    mul_one] at hq
  simpa [dotProduct, mulVec] using hq

private lemma star_one_add_exp_I_mul_self (θ : ℝ) :
    star ((1 : ℂ) + Complex.exp (Complex.I * (θ : ℂ))) *
      ((1 : ℂ) + Complex.exp (Complex.I * (θ : ℂ))) = ((2 + 2 * Real.cos θ : ℝ) : ℂ) := by
  have hexp : (1 : ℂ) + Complex.exp (Complex.I * (θ : ℂ)) =
      ((1 + Real.cos θ : ℝ) : ℂ) + ((Real.sin θ : ℝ) : ℂ) * Complex.I := by
    rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast; ring
  rw [hexp, Complex.star_def, map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal,
    Complex.conj_I]
  have hcs := Real.cos_sq_add_sin_sq θ
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im, Complex.add_im, Complex.mul_im]
    linarith
  · simp only [Complex.mul_im, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im, Complex.add_im, Complex.mul_re]
    ring

private lemma two_sub_two_cos_pos_of_ne_int_mul_two_pi {θ : ℝ}
    (h : ∀ m : ℤ, θ ≠ (m : ℝ) * (2 * Real.pi)) : 0 < 2 - 2 * Real.cos θ := by
  have hne : Real.cos θ ≠ 1 := fun h1 ↦ by
    rcases (Real.cos_eq_one_iff θ).mp h1 with ⟨m, hm⟩; exact h m hm.symm
  linarith [lt_of_le_of_ne (Real.cos_le_one θ) hne]

private lemma two_sub_two_cos_pos_on_Ioo {θ : ℝ} (h1 : -2 * Real.pi < θ) (h2 : θ < 2 * Real.pi)
    (h0 : θ ≠ 0) : 0 < 2 - 2 * Real.cos θ := by
  have hne : Real.cos θ ≠ 1 := fun hcos ↦
    h0 ((Real.cos_eq_one_iff_of_lt_of_lt (by linarith) h2).mp hcos)
  linarith [lt_of_le_of_ne (Real.cos_le_one θ) hne]

/-- **2D Anisotropic Counterexample to Literal Lemma 6.5 (`\label{lemma:limit_s_multi}`,
lines 2001–2018)**: on $m = 2$, $r = (1, 1)$, take $f_1(\theta_1) = 2 - 2\cos\theta_1$,
$f_2(\theta_2) = 2 - 2\cos\theta_2$ with tensor sum $F(\theta_1, \theta_2) = f_1(\theta_1) +
f_2(\theta_2)$, and the trigonometric polynomial projectors $p_1(\theta_1) = 1 + e^{i\theta_1}$
($c_1 = 1/4$) and $p_2(\theta_2) = (1 + e^{i\theta_2})^2$ ($c_2 = 0$). All 1D and multilevel
single-zero and Conditions `(i)`–`(ii)` hypotheses and both 1D Condition `(iii)` limits hold,
yet the multivariable limit `\eqref{eqn:condition_on_s_f_multi}` as $(\theta_1, \theta_2) \to
(0, 0)$ does not exist because the coordinate-axis limits are $1/4$ and $0$. -/
theorem exists_counterexample_limit_s_multi_anisotropic :
    ∃ (f₁ f₂ p₁ p₂ : ℝ → Matrix (Fin 1) (Fin 1) ℂ),
      let M : ∀ _ : Fin 2, ℝ → Matrix (Fin 1) (Fin 1) ℂ := fun _ _ ↦ 1
      let F := multilevelTensorSumSymbol ![f₁, f₂] M
      let P := multilevelTensorSymbol ![p₁, p₂]
      let q₀ : Fin 1 → ℂ := fun _ ↦ 1
      let Q₀ := piVec (fun _ : Fin 2 ↦ q₀)
      IsTrigPolySymbol f₁ ∧ IsTrigPolySymbol f₂ ∧ IsTrigPolySymbol p₁ ∧ IsTrigPolySymbol p₂ ∧
      SatisfiesSingleZeroSymbol f₁ 0 q₀ ∧ SatisfiesSingleZeroSymbol f₂ 0 q₀ ∧
      SatisfiesMultilevelSingleZeroSymbol F 0 Q₀ ∧
      SatisfiesSymbolConditionI p₁ ∧ SatisfiesSymbolConditionI p₂ ∧
      SatisfiesSymbolConditionII p₁ 0 q₀ ∧ SatisfiesSymbolConditionII p₂ 0 q₀ ∧
      Tendsto (fun θ ↦ (1 - maxHermitianEigenvalue (symbolProjector p₁ θ)) /
        minHermitianEigenvalue (f₁ θ)) (𝓝[≠] 0) (𝓝 (1 / 4 : ℝ)) ∧
      Tendsto (fun θ ↦ (1 - maxHermitianEigenvalue (symbolProjector p₂ θ)) /
        minHermitianEigenvalue (f₂ θ)) (𝓝[≠] 0) (𝓝 (0 : ℝ)) ∧
      SatisfiesSymbolConditionIII f₁ p₁ 0 q₀ ∧ SatisfiesSymbolConditionIII f₂ p₂ 0 q₀ ∧
      SatisfiesMultilevelSymbolConditionI P ∧
      SatisfiesMultilevelSymbolConditionII P 0 Q₀ ∧
      ¬ SatisfiesMultilevelSymbolConditionIII F P 0 Q₀ := by
  let f₁ : ℝ → Matrix (Fin 1) (Fin 1) ℂ := fun θ ↦ of fun _ _ ↦ ((2 - 2 * Real.cos θ : ℝ) : ℂ)
  let p₁ : ℝ → Matrix (Fin 1) (Fin 1) ℂ :=
    fun θ ↦ of fun _ _ ↦ (1 : ℂ) + Complex.exp (Complex.I * (θ : ℂ))
  let p₂ : ℝ → Matrix (Fin 1) (Fin 1) ℂ := fun θ ↦ p₁ θ * p₁ θ
  refine ⟨f₁, f₁, p₁, p₂, ?_⟩
  dsimp only
  let M : ∀ _ : Fin 2, ℝ → Matrix (Fin 1) (Fin 1) ℂ := fun _ _ ↦ 1
  let F := multilevelTensorSumSymbol ![f₁, f₁] M
  let P := multilevelTensorSymbol ![p₁, p₂]
  let q₀ : Fin 1 → ℂ := fun _ ↦ 1
  let Q₀ := piVec (fun _ : Fin 2 ↦ q₀)
  have hf₁_trig : IsTrigPolySymbol f₁ := (isTrigPolySymbol_iff f₁).mpr <|
    ⟨{-1, 0, 1}, fun k ↦ if k = 0 then (2 : ℂ) • 1 else (-1 : ℂ) • 1, fun θ ↦ by
      ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
      have hcos : (2 : ℂ) * Complex.cos (θ : ℂ) =
          Complex.exp (Complex.I * (θ : ℂ)) + Complex.exp (-(Complex.I * (θ : ℂ))) := by
        rw [Complex.cos, mul_comm (θ : ℂ) Complex.I, neg_mul, mul_comm (θ : ℂ) Complex.I]; ring
      simp only [f₁, of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        Finset.sum_insert (by decide : (-1 : ℤ) ∉ ({0, 1} : Finset ℤ)),
        Finset.sum_insert (by decide : (0 : ℤ) ∉ ({1} : Finset ℤ)), Finset.sum_singleton,
        show ((-1 : ℤ) = 0) = False by decide, show ((1 : ℤ) = 0) = False by decide, ↓reduceIte,
        Matrix.one_apply_eq, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat,
        Complex.ofReal_cos, Int.cast_neg, Int.cast_one, Int.cast_zero, mul_neg, mul_one,
        mul_zero, zero_mul, Complex.exp_zero, one_mul, neg_mul]
      linear_combination -hcos⟩
  have hp₁_trig : IsTrigPolySymbol p₁ := (isTrigPolySymbol_iff p₁).mpr <|
    ⟨{0, 1}, fun _ ↦ 1, fun θ ↦ by
      ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
      simp [p₁, Finset.sum_pair (by decide : (0 : ℤ) ≠ 1)]⟩
  have hp₂_trig : IsTrigPolySymbol p₂ := hp₁_trig.mul hp₁_trig
  have hq₀_norm : ‖WithLp.toLp 2 q₀‖ = 1 :=
    (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simp [q₀, EuclideanSpace.norm_sq_eq])
  have hf₁_sz : SatisfiesSingleZeroSymbol f₁ 0 q₀ := (satisfiesSingleZeroSymbol_iff _ _ _).mpr <|
    ⟨hf₁_trig.periodic, hf₁_trig.continuous,
      fun θ ↦ (scalarMat_posSemidef_iff _).mpr (by linarith [Real.cos_le_one θ]),
      hq₀_norm, by funext i; simp [f₁, mulVec, dotProduct],
      fun v _ ↦ ⟨v 0, funext fun i ↦ by rw [Subsingleton.elim i 0]; simp [q₀]⟩,
      fun θ hθ ↦ (scalarMat_posDef_iff _).mpr
        (two_sub_two_cos_pos_of_ne_int_mul_two_pi fun m hm ↦ hθ m (by simpa using hm))⟩
  have hF_eval : ∀ θ : Fin 2 → ℝ, F θ =
      of fun _ _ ↦ (((2 - 2 * Real.cos (θ 0)) + (2 - 2 * Real.cos (θ 1)) : ℝ) : ℂ) := fun θ ↦ by
    ext x y; rw [Subsingleton.elim x default, Subsingleton.elim y default]
    simp only [F, multilevelTensorSumSymbol_def, Matrix.sum_apply, Fin.sum_univ_two,
      piKronecker_apply, Fin.prod_univ_two, M, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    dsimp only [f₁]
    simp only [of_apply, Matrix.one_apply_eq, mul_one, one_mul]
    push_cast; ring
  have hF_sz : SatisfiesMultilevelSingleZeroSymbol F 0 Q₀ :=
    (satisfiesMultilevelSingleZeroSymbol_iff _ _ _).mpr <|
      ⟨fun θ k ↦ by rw [hF_eval, hF_eval, Real.cos_periodic.int_mul (k 0) (θ 0),
          Real.cos_periodic.int_mul (k 1) (θ 1)],
        (by
          rw [show F = fun θ : Fin 2 → ℝ ↦ of fun _ _ ↦
            (((2 - 2 * Real.cos (θ 0)) + (2 - 2 * Real.cos (θ 1)) : ℝ) : ℂ) from funext hF_eval]
          exact continuous_pi fun _ ↦ continuous_pi fun _ ↦ Complex.continuous_ofReal.comp
            ((continuous_const.sub (continuous_const.mul (Real.continuous_cos.comp
              (continuous_apply 0)))).add (continuous_const.sub (continuous_const.mul
                (Real.continuous_cos.comp (continuous_apply 1)))))),
        (fun θ ↦ by
          rw [hF_eval]
          exact (scalarMat_posSemidef_iff _).mpr
            (by linarith [Real.cos_le_one (θ 0), Real.cos_le_one (θ 1)])),
        norm_piVec_eq_one fun _ ↦ hq₀_norm,
        (by rw [hF_eval]; funext x; simp [mulVec, dotProduct]),
        fun v _ ↦ ⟨v default, funext fun x ↦ by rw [Subsingleton.elim x default]; simp [Q₀, q₀]⟩,
        fun θ hθ ↦ by
          rw [hF_eval]; refine (scalarMat_posDef_iff _).mpr ?_
          rcases hθ with ⟨ℓ, hℓ⟩; fin_cases ℓ
          · linarith [two_sub_two_cos_pos_of_ne_int_mul_two_pi fun m hm ↦ hℓ m (by simpa using hm),
              Real.cos_le_one (θ 1)]
          · linarith [two_sub_two_cos_pos_of_ne_int_mul_two_pi fun m hm ↦ hℓ m (by simpa using hm),
              Real.cos_le_one (θ 0)]⟩
  have hp₁_gram : ∀ θ : ℝ, symbolGram p₁ θ = of fun _ _ ↦ ((4 : ℝ) : ℂ) := fun θ ↦ by
    ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    have h1 := star_one_add_exp_I_mul_self θ
    have h2 := star_one_add_exp_I_mul_self (θ + Real.pi); rw [Real.cos_add_pi] at h2
    simp only [symbolGram_def, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_one,
      conjTranspose_apply, p₁, of_apply, h1, h2]; push_cast; ring
  have hp₁_cI : SatisfiesSymbolConditionI p₁ := (satisfiesSymbolConditionI_iff p₁).mpr fun θ ↦ by
    rw [hp₁_gram]; exact (scalarMat_posDef_iff 4).mpr (by norm_num)
  have hp₁_proj : ∀ θ : ℝ,
      symbolProjector p₁ θ = of fun _ _ ↦ (((1 + Real.cos θ) / 2 : ℝ) : ℂ) := fun θ ↦ by
    rw [symbolProjector_def, hp₁_gram, scalarMat_inv (by norm_num : (4 : ℝ) ≠ 0)]
    ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    have h1 := star_one_add_exp_I_mul_self θ
    simp only [Matrix.mul_apply, Fin.sum_univ_one, conjTranspose_apply, p₁, of_apply]
    push_cast at h1 ⊢; linear_combination (4 : ℂ)⁻¹ * h1
  have hp₁_cII : SatisfiesSymbolConditionII p₁ 0 q₀ := by
    rw [satisfiesSymbolConditionII_iff, hp₁_proj]
    funext i; rw [Subsingleton.elim i 0]; simp [mulVec, dotProduct, q₀]
  have hp₂_gram : ∀ θ : ℝ,
      symbolGram p₂ θ = of fun _ _ ↦ ((8 * (1 + Real.cos θ ^ 2) : ℝ) : ℂ) := fun θ ↦ by
    ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    have hsq : ∀ z : ℂ, star (z * z) * (z * z) = (star z * z) ^ 2 := fun z ↦ by rw [star_mul]; ring
    have h1 := star_one_add_exp_I_mul_self θ
    have h2 := star_one_add_exp_I_mul_self (θ + Real.pi); rw [Real.cos_add_pi] at h2
    simp only [symbolGram_def, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_one,
      conjTranspose_apply, p₂, p₁, of_apply, hsq, h1, h2]; push_cast; ring
  have hp₂_cI : SatisfiesSymbolConditionI p₂ := (satisfiesSymbolConditionI_iff p₂).mpr fun θ ↦ by
    rw [hp₂_gram]; exact (scalarMat_posDef_iff _).mpr (by positivity)
  have hp₂_proj : ∀ θ : ℝ, symbolProjector p₂ θ =
      of fun _ _ ↦ (((1 + Real.cos θ) ^ 2 / (2 * (1 + Real.cos θ ^ 2)) : ℝ) : ℂ) := fun θ ↦ by
    have hden : (8 * (1 + Real.cos θ ^ 2) : ℝ) ≠ 0 := by positivity
    rw [symbolProjector_def, hp₂_gram, scalarMat_inv hden]
    ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    set z : ℂ := (1 : ℂ) + Complex.exp (Complex.I * (θ : ℂ))
    simp only [Matrix.mul_apply, Fin.sum_univ_one, conjTranspose_apply, p₂, p₁, of_apply]
    change z * z * (((8 * (1 + Real.cos θ ^ 2))⁻¹ : ℝ) : ℂ) * star (z * z) = _
    rw [show z * z * (((8 * (1 + Real.cos θ ^ 2))⁻¹ : ℝ) : ℂ) * star (z * z) =
        (((8 * (1 + Real.cos θ ^ 2))⁻¹ : ℝ) : ℂ) * (star z * z) ^ 2 by rw [star_mul]; ring,
      star_one_add_exp_I_mul_self θ, ← Complex.ofReal_pow, ← Complex.ofReal_mul]
    congr 1; field_simp [hden]; ring
  have hp₂_cII : SatisfiesSymbolConditionII p₂ 0 q₀ := by
    rw [satisfiesSymbolConditionII_iff, hp₂_proj]
    funext i; rw [Subsingleton.elim i 0]; simp [mulVec, dotProduct, q₀]; norm_num
  have hmax1 : ∀ θ : ℝ, maxHermitianEigenvalue (symbolProjector p₁ θ) = (1 + Real.cos θ) / 2 :=
    fun θ ↦ by
      rw [← hermitianMaxEigenvalue_fin_eq (isHermitian_symbolProjector p₁ θ), hp₁_proj]
      exact hermitianMaxEigenvalue_scalarMat _
  have hmax2 : ∀ θ : ℝ, maxHermitianEigenvalue (symbolProjector p₂ θ) =
      (1 + Real.cos θ) ^ 2 / (2 * (1 + Real.cos θ ^ 2)) := fun θ ↦ by
    rw [← hermitianMaxEigenvalue_fin_eq (isHermitian_symbolProjector p₂ θ), hp₂_proj]
    exact hermitianMaxEigenvalue_scalarMat _
  have hmin1 : ∀ θ : ℝ, minHermitianEigenvalue (f₁ θ) = 2 - 2 * Real.cos θ := fun θ ↦ by
    rw [← hermitianMinEigenvalue_fin_eq (scalarMat_isHermitian _)]
    exact hermitianMinEigenvalue_scalarMat _
  have hnhds_ioo : ∀ᶠ θ : ℝ in 𝓝[≠] 0, θ ∈ Set.Ioo (-2 * Real.pi) (2 * Real.pi) ∧ θ ≠ 0 :=
    Filter.Eventually.and
      (nhdsWithin_le_nhds (Ioo_mem_nhds (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])))
      self_mem_nhdsWithin
  have hlim1 : Tendsto (fun θ ↦ (1 - maxHermitianEigenvalue (symbolProjector p₁ θ)) /
      minHermitianEigenvalue (f₁ θ)) (𝓝[≠] 0) (𝓝 (1 / 4 : ℝ)) := by
    refine tendsto_const_nhds.congr' (hnhds_ioo.mono fun θ ⟨⟨hlo, hhi⟩, hne⟩ ↦ ?_)
    dsimp only; rw [hmax1, hmin1]
    have hpos := two_sub_two_cos_pos_on_Ioo hlo hhi hne
    field_simp [hpos.ne', (by linarith : 1 - Real.cos θ ≠ 0)]; ring
  have hlim2 : Tendsto (fun θ ↦ (1 - maxHermitianEigenvalue (symbolProjector p₂ θ)) /
      minHermitianEigenvalue (f₁ θ)) (𝓝[≠] 0) (𝓝 (0 : ℝ)) := by
    have hcont : ContinuousAt (fun θ : ℝ ↦ (1 - Real.cos θ) / (4 * (1 + Real.cos θ ^ 2))) 0 :=
      (continuous_const.sub Real.continuous_cos).continuousAt.div
        (continuous_const.mul (continuous_const.add (Real.continuous_cos.pow 2))).continuousAt
        (by norm_num)
    have hlim2_aux : Tendsto (fun θ : ℝ ↦ (1 - Real.cos θ) / (4 * (1 + Real.cos θ ^ 2)))
        (𝓝[≠] 0) (𝓝 (0 : ℝ)) := by
      have ht := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
      rwa [show (1 - Real.cos 0) / (4 * (1 + Real.cos 0 ^ 2)) = 0 by simp] at ht
    refine hlim2_aux.congr' (hnhds_ioo.mono fun θ ⟨⟨hlo, hhi⟩, hne⟩ ↦ ?_)
    dsimp only; rw [hmax2, hmin1]
    have hpos := two_sub_two_cos_pos_on_Ioo hlo hhi hne
    field_simp [hpos.ne', (by linarith : 1 - Real.cos θ ≠ 0),
      (by positivity : (1 + Real.cos θ ^ 2 : ℝ) ≠ 0)]; ring
  have hp_all : ∀ ℓ : Fin 2, SatisfiesSymbolConditionI (![p₁, p₂] ℓ) := fun ℓ ↦ by
    fin_cases ℓ <;> assumption
  have hP_cI : SatisfiesMultilevelSymbolConditionI P :=
    satisfiesMultilevelSymbolConditionI_multilevelTensorSymbol hp_all
  have hP_cII : SatisfiesMultilevelSymbolConditionII P 0 Q₀ :=
    satisfiesMultilevelSymbolConditionII_multilevelTensorSymbol hp_all
      fun ℓ ↦ by fin_cases ℓ <;> assumption
  have hp₁_cIII : SatisfiesSymbolConditionIII f₁ p₁ 0 q₀ :=
    (satisfiesSymbolConditionIII_iff _ _ _ _).mpr
      ⟨fun _ ↦ q₀, fun θ ↦ maxHermitianEigenvalue (symbolProjector p₁ θ), 1 / 4,
        Filter.Eventually.of_forall fun θ ↦ ⟨hq₀_norm, by
          dsimp only; rw [hmax1, hp₁_proj]; funext i; rw [Subsingleton.elim i 0]
          simp [mulVec, dotProduct, q₀]⟩,
        tendsto_const_nhds, hlim1⟩
  have hp₂_cIII : SatisfiesSymbolConditionIII f₁ p₂ 0 q₀ :=
    (satisfiesSymbolConditionIII_iff _ _ _ _).mpr
      ⟨fun _ ↦ q₀, fun θ ↦ maxHermitianEigenvalue (symbolProjector p₂ θ), 0,
        Filter.Eventually.of_forall fun θ ↦ ⟨hq₀_norm, by
          dsimp only; rw [hmax2, hp₂_proj]; funext i; rw [Subsingleton.elim i 0]
          simp [mulVec, dotProduct, q₀]⟩,
        tendsto_const_nhds, hlim2⟩
  refine ⟨hf₁_trig, hf₁_trig, hp₁_trig, hp₂_trig, hf₁_sz, hf₁_sz, hF_sz, hp₁_cI, hp₂_cI,
    hp₁_cII, hp₂_cII, hlim1, hlim2, hp₁_cIII, hp₂_cIII, hP_cI, hP_cII, ?_⟩
  intro hcontra
  rcases (satisfiesMultilevelSymbolConditionIII_iff _ _ _ _).mp hcontra with
    ⟨w, μ, c, hw_ev, _hw_lim, hμ_lim⟩
  have hμ_eq : ∀ᶠ θ : Fin 2 → ℝ in 𝓝 (0 : Fin 2 → ℝ),
      μ θ = hermitianMaxEigenvalue (multilevelSymbolProjector P θ) :=
    hw_ev.mono fun θ ⟨hw1, hweig⟩ ↦ by
      have hA := isHermitian_multilevelSymbolProjector P θ
      have hle : μ θ ≤ hermitianMaxEigenvalue (multilevelSymbolProjector P θ) := by
        have hq := re_dotProduct_le_hermitianMaxEigenvalue_mul_norm_sq hA (w θ)
        rw [hweig, re_dotProduct_real_smul, hw1, one_pow, mul_one, mul_one] at hq
        exact hq
      have hge : hermitianMinEigenvalue (multilevelSymbolProjector P θ) ≤ μ θ := by
        have hq := hermitianMinEigenvalue_mul_norm_sq_le_re_dotProduct hA (w θ)
        rw [hweig, re_dotProduct_real_smul, hw1, one_pow, mul_one, mul_one] at hq
        exact hq
      have hminmax : hermitianMinEigenvalue (multilevelSymbolProjector P θ) =
          hermitianMaxEigenvalue (multilevelSymbolProjector P θ) := by
        rw [hermitianMinEigenvalue_of_isHermitian hA, hermitianMaxEigenvalue_of_isHermitian hA]
        simp only [Finset.univ_unique, Finset.inf'_singleton, Finset.sup'_singleton]
      linarith
  have hc : Tendsto (fun θ ↦
      (1 - hermitianMaxEigenvalue (multilevelSymbolProjector P θ)) /
        hermitianMinEigenvalue (F θ)) (𝓝[≠] 0) (𝓝 c) :=
    hμ_lim.congr' (Filter.Eventually.mono (nhdsWithin_le_nhds hμ_eq) fun θ hθ ↦ by
      dsimp only; rw [hθ])
  have hS_max : ∀ θ : Fin 2 → ℝ,
      hermitianMaxEigenvalue (multilevelSymbolProjector (multilevelTensorSymbol ![p₁, p₂]) θ) =
        maxHermitianEigenvalue (symbolProjector p₁ (θ 0)) *
          maxHermitianEigenvalue (symbolProjector p₂ (θ 1)) := fun θ ↦ by
    rw [hermitianMaxEigenvalue_multilevelSymbolProjector_tensor hp_all θ, Fin.prod_univ_two]; rfl
  have hF_min : ∀ θ : Fin 2 → ℝ,
      hermitianMinEigenvalue (multilevelTensorSumSymbol ![f₁, f₁] (fun _ _ ↦ 1) θ) =
        (2 - 2 * Real.cos (θ 0)) + (2 - 2 * Real.cos (θ 1)) := fun θ ↦ by
    rw [show multilevelTensorSumSymbol ![f₁, f₁] (fun _ _ ↦ 1) θ = F θ from rfl, hF_eval]
    exact hermitianMinEigenvalue_scalarMat _
  have hγ : ∀ k : Fin 2, Tendsto (fun t : ℝ ↦ (fun j : Fin 2 ↦ if j = k then t else 0))
      (𝓝[≠] 0) (𝓝[≠] (0 : Fin 2 → ℝ)) := fun k ↦ by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Filter.Eventually.mono self_mem_nhdsWithin fun t ht h0 ↦
      ht (by simpa using congrFun h0 k)⟩
    have hcont : Continuous (fun t : ℝ ↦ (fun j : Fin 2 ↦ if j = k then t else 0)) :=
      continuous_pi fun j ↦
        if hjk : j = k then by simp only [hjk, ↓reduceIte]; exact continuous_id
        else by simp only [hjk, ↓reduceIte]; exact continuous_const
    have ht := (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
    rwa [show (fun j : Fin 2 ↦ if j = k then (0 : ℝ) else 0) = 0 by ext j; simp] at ht
  have hc1 : c = 1 / 4 := tendsto_nhds_unique ((hc.comp (hγ 0)).congr fun t ↦ by
    dsimp only [Function.comp_apply, P, F]; rw [hS_max, hF_min]; simp [hmax2 0, hmin1]; ring) hlim1
  have hc2 : c = 0 := tendsto_nhds_unique ((hc.comp (hγ 1)).congr fun t ↦ by
    dsimp only [Function.comp_apply, P, F]; rw [hS_max, hF_min]; simp [hmax1 0, hmin1]) hlim2
  linarith

end AnisotropicCounterexample

/-! ### 4. Sharp Repaired Lemma 6.5 (`\label{lemma:limit_s_multi}`) -/

section RepairedLemmaSixFive

private lemma minHermitianEigenvalue_pos_on_punctured_Ioo {d : ℕ} [NeZero d]
    {f : ℝ → Matrix (Fin d) (Fin d) ℂ} {θ₀ : ℝ} {q₀ : Fin d → ℂ}
    (hf : SatisfiesSingleZeroSymbol f θ₀ q₀) {t : ℝ}
    (h1 : θ₀ - 2 * Real.pi < t) (h2 : t < θ₀ + 2 * Real.pi) (hne : t ≠ θ₀) :
    0 < minHermitianEigenvalue (f t) := by
  refine minHermitianEigenvalue_pos (((satisfiesSingleZeroSymbol_iff _ _ _).mp hf).2.2.2.2.2.2 t
    fun m hm ↦ ?_)
  have hpi : 0 < Real.pi := Real.pi_pos
  have hm0 : m = 0 := by
    have hlt1 : (-1 : ℤ) < m := by rw [← Int.cast_lt (R := ℝ)]; push_cast; nlinarith
    have hlt2 : m < (1 : ℤ) := by rw [← Int.cast_lt (R := ℝ)]; push_cast; nlinarith
    omega
  subst hm0; simp only [Int.cast_zero, zero_mul, add_zero] at hm; exact hne hm

private lemma multilevel_ratio_pointwise {m : ℕ} {r : Fin m → ℕ} [∀ ℓ, NeZero (r ℓ)]
    {f M p : ∀ ℓ : Fin m, ℝ → Matrix (Fin (r ℓ)) (Fin (r ℓ)) ℂ} {θ : Fin m → ℝ}
    {μ C : Fin m → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hp : ∀ ℓ : Fin m, SatisfiesSymbolConditionI (p ℓ))
    (hf : ∀ ℓ : Fin m, (f ℓ (θ ℓ)).PosSemidef) (hM : ∀ ℓ : Fin m, (M ℓ (θ ℓ)).PosSemidef)
    (hμ : ∀ ℓ : Fin m, 0 < μ ℓ ∧ μ ℓ ≤ minHermitianEigenvalue (M ℓ (θ ℓ)))
    (hCK : ∀ ℓ : Fin m, C ℓ ≤ K * ∏ j ∈ Finset.univ.erase ℓ, μ j)
    (hC : ∀ ℓ : Fin m, 1 - maxHermitianEigenvalue (symbolProjector (p ℓ) (θ ℓ)) ≤
      C ℓ * minHermitianEigenvalue (f ℓ (θ ℓ))) :
    1 - hermitianMaxEigenvalue (multilevelSymbolProjector (multilevelTensorSymbol p) θ) ≤
      K * hermitianMinEigenvalue (multilevelTensorSumSymbol f M θ) := by
  have hle_sum :
      1 - hermitianMaxEigenvalue (multilevelSymbolProjector (multilevelTensorSymbol p) θ) ≤
        ∑ ℓ : Fin m, (1 - maxHermitianEigenvalue (symbolProjector (p ℓ) (θ ℓ))) := by
    rw [hermitianMaxEigenvalue_multilevelSymbolProjector_tensor hp θ]
    refine one_sub_prod_le_sum_one_sub Finset.univ fun ℓ _ ↦ ⟨?_,
      maxHermitianEigenvalue_symbolProjector_le_one (hp ℓ) (θ ℓ)⟩
    rw [← hermitianMaxEigenvalue_fin_eq (isHermitian_symbolProjector (p ℓ) (θ ℓ))]
    exact hermitianMaxEigenvalue_nonneg (posSemidef_symbolProjector (hp ℓ) (θ ℓ))
  have hle_w : ∑ ℓ : Fin m, (1 - maxHermitianEigenvalue (symbolProjector (p ℓ) (θ ℓ))) ≤
      K * ∑ ℓ : Fin m, (∏ j ∈ Finset.univ.erase ℓ, μ j) * minHermitianEigenvalue (f ℓ (θ ℓ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun ℓ _ ↦ (hC ℓ).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hCK ℓ) (minHermitianEigenvalue_nonneg (hf ℓ))
  exact hle_sum.trans (hle_w.trans (mul_le_mul_of_nonneg_left
    (hermitianMinEigenvalue_multilevelTensorSumSymbol_ge hf hM fun ℓ ↦ ⟨(hμ ℓ).1.le, (hμ ℓ).2⟩) hK))

private lemma eigenbranch_at_zero_eq_one {d : ℕ}
    {p : ℝ → Matrix (Fin d) (Fin d) ℂ} {θ₀ : ℝ} {q₀ : Fin d → ℂ}
    {w : ℝ → Fin d → ℂ} {μw : ℝ → ℝ}
    (hpII : SatisfiesSymbolConditionII p θ₀ q₀)
    (hw_ev : ∀ᶠ t in 𝓝 θ₀, ‖WithLp.toLp 2 (w t)‖ = 1 ∧
      symbolProjector p t *ᵥ w t = (μw t : ℂ) • w t)
    (hw_lim : Tendsto w (𝓝 θ₀) (𝓝 q₀)) :
    μw θ₀ = 1 := by
  have hw0 : w θ₀ = q₀ :=
    tendsto_nhds_unique (tendsto_pure_nhds w θ₀) (hw_lim.mono_left (pure_le_nhds θ₀))
  obtain ⟨hw1, hweig⟩ := hw_ev.self_of_nhds
  rw [hw0] at hw1 hweig
  have h1 : RCLike.re (star q₀ ⬝ᵥ (symbolProjector p θ₀ *ᵥ q₀)) = 1 := by
    rw [(satisfiesSymbolConditionII_iff _ _ _).mp hpII]
    have hq := re_dotProduct_real_smul (1 : ℝ) q₀
    simpa [hw1] using hq
  rw [hweig, re_dotProduct_real_smul, hw1, one_pow, mul_one] at h1
  exact h1

private lemma eigenbranch_mem_Icc_zero_one {d : ℕ} [NeZero d]
    {p : ℝ → Matrix (Fin d) (Fin d) ℂ} {t : ℝ} {v : Fin d → ℂ} {μ : ℝ}
    (hpI : SatisfiesSymbolConditionI p) (hv1 : ‖WithLp.toLp 2 v‖ = 1)
    (hveig : symbolProjector p t *ᵥ v = (μ : ℂ) • v) :
    0 ≤ μ ∧ μ ≤ 1 := by
  refine ⟨?_, (eigenvalue_le_maxHermitianEigenvalue_of_mulVec
    (isHermitian_symbolProjector p t) hv1 hveig).trans
    (maxHermitianEigenvalue_symbolProjector_le_one hpI t)⟩
  have hnn := (RCLike.nonneg_iff.mp
    ((posSemidef_iff_dotProduct_mulVec.mp (posSemidef_symbolProjector hpI t)).2 v)).1
  rw [hveig, re_dotProduct_real_smul, hv1, one_pow, mul_one] at hnn
  exact hnn

private lemma tensor_eigenbranch_props {m : ℕ} {r : Fin m → ℕ}
    {p : ∀ ℓ : Fin m, ℝ → Matrix (Fin (r ℓ)) (Fin (r ℓ)) ℂ} {θ₀ : Fin m → ℝ}
    {q₀ : ∀ ℓ : Fin m, Fin (r ℓ) → ℂ}
    {w : ∀ ℓ : Fin m, ℝ → Fin (r ℓ) → ℂ} {μw : Fin m → ℝ → ℝ}
    (hpI : ∀ ℓ : Fin m, SatisfiesSymbolConditionI (p ℓ))
    (hw_ev : ∀ ℓ : Fin m, ∀ᶠ t in 𝓝 (θ₀ ℓ), ‖WithLp.toLp 2 (w ℓ t)‖ = 1 ∧
      symbolProjector (p ℓ) t *ᵥ w ℓ t = (μw ℓ t : ℂ) • w ℓ t)
    (hw_lim : ∀ ℓ : Fin m, Tendsto (w ℓ) (𝓝 (θ₀ ℓ)) (𝓝 (q₀ ℓ))) :
    (∀ᶠ θ in 𝓝 θ₀, ‖WithLp.toLp 2 (piVec fun ℓ ↦ w ℓ (θ ℓ))‖ = 1 ∧
      multilevelSymbolProjector (multilevelTensorSymbol p) θ *ᵥ
        (piVec fun ℓ ↦ w ℓ (θ ℓ)) =
        ((∏ ℓ : Fin m, μw ℓ (θ ℓ) : ℝ) : ℂ) • (piVec fun ℓ ↦ w ℓ (θ ℓ))) ∧
    Tendsto (fun θ ↦ piVec fun ℓ ↦ w ℓ (θ ℓ)) (𝓝 θ₀) (𝓝 (piVec q₀)) := by
  refine ⟨?_, ?_⟩
  · have hall : ∀ᶠ θ : Fin m → ℝ in 𝓝 θ₀, ∀ ℓ : Fin m,
        ‖WithLp.toLp 2 (w ℓ (θ ℓ))‖ = 1 ∧
        symbolProjector (p ℓ) (θ ℓ) *ᵥ w ℓ (θ ℓ) = (μw ℓ (θ ℓ) : ℂ) • w ℓ (θ ℓ) :=
      eventually_all.mpr fun ℓ ↦ (continuous_apply ℓ).continuousAt.eventually (hw_ev ℓ)
    refine hall.mono fun θ hθ ↦ ⟨norm_piVec_eq_one fun ℓ ↦ (hθ ℓ).1, ?_⟩
    rw [multilevelSymbolProjector_multilevelTensorSymbol hpI θ, piKronecker_mulVec_piVec]
    have hmul : (fun ℓ : Fin m ↦ symbolProjector (p ℓ) (θ ℓ) *ᵥ w ℓ (θ ℓ)) =
        fun ℓ : Fin m ↦ (μw ℓ (θ ℓ) : ℂ) • w ℓ (θ ℓ) := funext fun ℓ ↦ (hθ ℓ).2
    rw [hmul, piVec_smul, Complex.ofReal_prod]
  · rw [tendsto_pi_nhds]; intro x
    simp only [piVec_apply]
    suffices h : ∀ s : Finset (Fin m),
        Tendsto (fun θ ↦ ∏ ℓ ∈ s, w ℓ (θ ℓ) (x ℓ)) (𝓝 θ₀) (𝓝 (∏ ℓ ∈ s, q₀ ℓ (x ℓ))) from
      h Finset.univ
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert ℓ s hℓ ih =>
        have hℓ_lim : Tendsto (fun θ : Fin m → ℝ ↦ w ℓ (θ ℓ) (x ℓ)) (𝓝 θ₀) (𝓝 (q₀ ℓ (x ℓ))) :=
          ((tendsto_pi_nhds.mp (hw_lim ℓ)) (x ℓ)).comp
            ((continuous_apply ℓ).continuousAt (x := θ₀)).tendsto
        simpa [Finset.prod_insert hℓ] using hℓ_lim.mul ih

private lemma eventually_multilevel_eigenbranch_ratio_le {m : ℕ} {r : Fin m → ℕ}
    [∀ ℓ, NeZero (r ℓ)] {f M p : ∀ ℓ : Fin m, ℝ → Matrix (Fin (r ℓ)) (Fin (r ℓ)) ℂ}
    {θ₀ : Fin m → ℝ} {q₀ : ∀ ℓ : Fin m, Fin (r ℓ) → ℂ} {μ C : Fin m → ℝ} {K : ℝ} (hK : 0 ≤ K)
    {w : ∀ ℓ : Fin m, ℝ → Fin (r ℓ) → ℂ} {μw : Fin m → ℝ → ℝ}
    (hf : ∀ ℓ : Fin m, SatisfiesSingleZeroSymbol (f ℓ) (θ₀ ℓ) (q₀ ℓ))
    (hM : ∀ ℓ : Fin m, ∀ t : ℝ, (M ℓ t).PosSemidef)
    (hμ : ∀ ℓ : Fin m, 0 < μ ℓ ∧ ∀ t : ℝ, μ ℓ ≤ minHermitianEigenvalue (M ℓ t))
    (hpI : ∀ ℓ : Fin m, SatisfiesSymbolConditionI (p ℓ))
    (hpII : ∀ ℓ : Fin m, SatisfiesSymbolConditionII (p ℓ) (θ₀ ℓ) (q₀ ℓ))
    (hw_ev : ∀ ℓ : Fin m, ∀ᶠ t in 𝓝 (θ₀ ℓ), ‖WithLp.toLp 2 (w ℓ t)‖ = 1 ∧
      symbolProjector (p ℓ) t *ᵥ w ℓ t = (μw ℓ t : ℂ) • w ℓ t)
    (hw_lim : ∀ ℓ : Fin m, Tendsto (w ℓ) (𝓝 (θ₀ ℓ)) (𝓝 (q₀ ℓ)))
    (hC_nn : ∀ ℓ : Fin m, 0 ≤ C ℓ)
    (hCK : ∀ ℓ : Fin m, C ℓ ≤ K * ∏ j ∈ Finset.univ.erase ℓ, μ j)
    (h1D_ev : ∀ ℓ : Fin m, ∀ᶠ t : ℝ in 𝓝[≠] (θ₀ ℓ),
      (1 - μw ℓ t) / minHermitianEigenvalue (f ℓ t) ≤ C ℓ) :
    ∀ᶠ θ : Fin m → ℝ in 𝓝[≠] θ₀,
      0 < hermitianMinEigenvalue (multilevelTensorSumSymbol f M θ) ∧
      0 ≤ 1 - ∏ ℓ : Fin m, μw ℓ (θ ℓ) ∧
      (1 - ∏ ℓ : Fin m, μw ℓ (θ ℓ)) /
        hermitianMinEigenvalue (multilevelTensorSumSymbol f M θ) ≤ K := by
  have hw_pos : ∀ ℓ : Fin m, 0 < ∏ j ∈ Finset.univ.erase ℓ, μ j :=
    fun ℓ ↦ Finset.prod_pos fun j _ ↦ (hμ j).1
  have h1D_nhds : ∀ ℓ : Fin m, ∀ᶠ t : ℝ in 𝓝 (θ₀ ℓ),
      t ∈ Set.Ioo (θ₀ ℓ - 2 * Real.pi) (θ₀ ℓ + 2 * Real.pi) ∧
      (0 ≤ μw ℓ t ∧ μw ℓ t ≤ 1) ∧
      1 - μw ℓ t ≤ C ℓ * minHermitianEigenvalue (f ℓ t) := fun ℓ ↦ by
    have hioo : ∀ᶠ t : ℝ in 𝓝 (θ₀ ℓ),
        t ∈ Set.Ioo (θ₀ ℓ - 2 * Real.pi) (θ₀ ℓ + 2 * Real.pi) :=
      Ioo_mem_nhds (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    refine (hioo.and ((hw_ev ℓ).and (eventually_nhdsWithin_iff.mp (h1D_ev ℓ)))).mono
      fun t ⟨ht_ioo, ⟨hw1, hweig⟩, ht_le⟩ ↦
        ⟨ht_ioo, eigenbranch_mem_Icc_zero_one (hpI ℓ) hw1 hweig, ?_⟩
    by_cases hteq : t = θ₀ ℓ
    · subst hteq
      rw [eigenbranch_at_zero_eq_one (hpII ℓ) (hw_ev ℓ) (hw_lim ℓ), sub_self]
      exact mul_nonneg (hC_nn ℓ) (minHermitianEigenvalue_nonneg
        (((satisfiesSingleZeroSymbol_iff _ _ _).mp (hf ℓ)).2.2.1 (θ₀ ℓ)))
    · exact (div_le_iff₀ (minHermitianEigenvalue_pos_on_punctured_Ioo (hf ℓ) ht_ioo.1 ht_ioo.2
        hteq)).mp (ht_le hteq)
  have hprod_nhds : ∀ᶠ θ : Fin m → ℝ in 𝓝 θ₀, ∀ ℓ : Fin m,
      θ ℓ ∈ Set.Ioo (θ₀ ℓ - 2 * Real.pi) (θ₀ ℓ + 2 * Real.pi) ∧
      (0 ≤ μw ℓ (θ ℓ) ∧ μw ℓ (θ ℓ) ≤ 1) ∧
      1 - μw ℓ (θ ℓ) ≤ C ℓ * minHermitianEigenvalue (f ℓ (θ ℓ)) :=
    eventually_all.mpr fun ℓ ↦ (continuous_apply ℓ).continuousAt.eventually (h1D_nhds ℓ)
  refine (Filter.Eventually.and (nhdsWithin_le_nhds hprod_nhds) self_mem_nhdsWithin).mono
    fun θ ⟨hθ, hne⟩ ↦ ?_
  have hF_pos : 0 < hermitianMinEigenvalue (multilevelTensorSumSymbol f M θ) := by
    have hex : ∃ ℓ : Fin m, θ ℓ ≠ θ₀ ℓ := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    rcases hex with ⟨ℓ₀, hℓ₀⟩
    have hmin := hermitianMinEigenvalue_multilevelTensorSumSymbol_ge
      (fun ℓ ↦ ((satisfiesSingleZeroSymbol_iff _ _ _).mp (hf ℓ)).2.2.1 (θ ℓ))
      (fun ℓ ↦ hM ℓ (θ ℓ)) (fun ℓ ↦ ⟨(hμ ℓ).1.le, (hμ ℓ).2 (θ ℓ)⟩)
    have hterm_pos : 0 < (∏ j ∈ Finset.univ.erase ℓ₀, μ j) *
        minHermitianEigenvalue (f ℓ₀ (θ ℓ₀)) :=
      mul_pos (hw_pos ℓ₀)
        (minHermitianEigenvalue_pos_on_punctured_Ioo (hf ℓ₀) (hθ ℓ₀).1.1 (hθ ℓ₀).1.2 hℓ₀)
    have hle_sum : (∏ j ∈ Finset.univ.erase ℓ₀, μ j) * minHermitianEigenvalue (f ℓ₀ (θ ℓ₀)) ≤
        ∑ ℓ : Fin m, (∏ j ∈ Finset.univ.erase ℓ, μ j) * minHermitianEigenvalue (f ℓ (θ ℓ)) :=
      Finset.single_le_sum (fun ℓ _ ↦ mul_nonneg (hw_pos ℓ).le (minHermitianEigenvalue_nonneg
        (((satisfiesSingleZeroSymbol_iff _ _ _).mp (hf ℓ)).2.2.1 (θ ℓ)))) (Finset.mem_univ ℓ₀)
    exact lt_of_lt_of_le (lt_of_lt_of_le hterm_pos hle_sum) hmin
  have hnum_nn : 0 ≤ 1 - ∏ ℓ : Fin m, μw ℓ (θ ℓ) :=
    sub_nonneg.mpr (Finset.prod_le_one₀ (fun ℓ _ ↦ (hθ ℓ).2.1.1) (fun ℓ _ ↦ (hθ ℓ).2.1.2))
  have hle_sum : 1 - ∏ ℓ : Fin m, μw ℓ (θ ℓ) ≤ ∑ ℓ : Fin m, (1 - μw ℓ (θ ℓ)) :=
    one_sub_prod_le_sum_one_sub Finset.univ fun ℓ _ ↦ (hθ ℓ).2.1
  have hle_w : ∑ ℓ : Fin m, (1 - μw ℓ (θ ℓ)) ≤
      K * ∑ ℓ : Fin m, (∏ j ∈ Finset.univ.erase ℓ, μ j) * minHermitianEigenvalue (f ℓ (θ ℓ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun ℓ _ ↦ (hθ ℓ).2.2.trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hCK ℓ) (minHermitianEigenvalue_nonneg
      (((satisfiesSingleZeroSymbol_iff _ _ _).mp (hf ℓ)).2.2.1 (θ ℓ)))
  have hnum_le : 1 - ∏ ℓ : Fin m, μw ℓ (θ ℓ) ≤
      K * hermitianMinEigenvalue (multilevelTensorSumSymbol f M θ) :=
    hle_sum.trans (hle_w.trans (mul_le_mul_of_nonneg_left
      (hermitianMinEigenvalue_multilevelTensorSumSymbol_ge
        (fun ℓ ↦ ((satisfiesSingleZeroSymbol_iff _ _ _).mp (hf ℓ)).2.2.1 (θ ℓ))
        (fun ℓ ↦ hM ℓ (θ ℓ)) (fun ℓ ↦ ⟨(hμ ℓ).1.le, (hμ ℓ).2 (θ ℓ)⟩)) hK))
  exact ⟨hF_pos, hnum_nn, (div_le_iff₀ hF_pos).mpr hnum_le⟩

/-- **Repaired Lemma 6.5A (Global Uniform Ratio Bound)**: if each 1D factor satisfies
$1 - \lambda_{\max}(\mathbf{s}_{r_\ell}(\theta_\ell)) \le
C_\ell \lambda_{\min}(\mathbf{f}_\ell(\theta_\ell))$ globally and $\mu_j \le \lambda_{\min}(M_j)$,
then $1 - \lambda_{\max}(\mathbf{s}(\boldsymbol{\theta})) \le
\big(\sum_\ell C_\ell / \prod_{j \ne \ell} \mu_j\big)
\lambda_{\min}(\mathbf{f}(\boldsymbol{\theta}))$ for all $\boldsymbol{\theta} \in \mathbb{R}^m$. -/
theorem multilevelSymbolProjector_ratio_global_le {m : ℕ} {r : Fin m → ℕ} [∀ ℓ, NeZero (r ℓ)]
    {f M p : ∀ ℓ : Fin m, ℝ → Matrix (Fin (r ℓ)) (Fin (r ℓ)) ℂ} {μ C : Fin m → ℝ}
    (hp : ∀ ℓ : Fin m, SatisfiesSymbolConditionI (p ℓ))
    (hf : ∀ ℓ : Fin m, ∀ t : ℝ, (f ℓ t).PosSemidef)
    (hM : ∀ ℓ : Fin m, ∀ t : ℝ, (M ℓ t).PosSemidef)
    (hμ : ∀ ℓ : Fin m, 0 < μ ℓ ∧ ∀ t : ℝ, μ ℓ ≤ minHermitianEigenvalue (M ℓ t))
    (hC_nn : ∀ ℓ : Fin m, 0 ≤ C ℓ)
    (hC : ∀ ℓ : Fin m, ∀ t : ℝ, 1 - maxHermitianEigenvalue (symbolProjector (p ℓ) t) ≤
      C ℓ * minHermitianEigenvalue (f ℓ t)) (θ : Fin m → ℝ) :
    1 - hermitianMaxEigenvalue (multilevelSymbolProjector (multilevelTensorSymbol p) θ) ≤
      (∑ ℓ : Fin m, C ℓ / ∏ j ∈ Finset.univ.erase ℓ, μ j) *
        hermitianMinEigenvalue (multilevelTensorSumSymbol f M θ) := by
  have hw_pos : ∀ ℓ : Fin m, 0 < ∏ j ∈ Finset.univ.erase ℓ, μ j :=
    fun ℓ ↦ Finset.prod_pos fun j _ ↦ (hμ j).1
  exact multilevel_ratio_pointwise
    (Finset.sum_nonneg fun ℓ _ ↦ div_nonneg (hC_nn ℓ) (hw_pos ℓ).le)
    hp (fun ℓ ↦ hf ℓ (θ ℓ)) (fun ℓ ↦ hM ℓ (θ ℓ)) (fun ℓ ↦ ⟨(hμ ℓ).1, (hμ ℓ).2 (θ ℓ)⟩)
    (fun ℓ ↦ (div_le_iff₀ (hw_pos ℓ)).mp
      (Finset.single_le_sum (fun j _ ↦ div_nonneg (hC_nn j) (hw_pos j).le) (Finset.mem_univ ℓ)))
    fun ℓ ↦ hC ℓ (θ ℓ)

/-- **Repaired Lemma 6.5B (Neighborhood Uniform Boundedness on Tensor Eigenbranch)**:
under 1D single-zero and Conditions `(i)`–`(iii)`, the tensor-product unit eigenbranch
$(w(\boldsymbol{\theta}), \mu(\boldsymbol{\theta}))$ of $\mathbf{s}(\boldsymbol{\theta})$
converging to $\bigotimes_\ell q_{0,\ell}$ has ratio
$\lambda_{\min}(\mathbf{f}(\boldsymbol{\theta}))^{-1} (1 - \mu(\boldsymbol{\theta}))$
uniformly bounded on a punctured neighborhood of $\boldsymbol{\theta}_0$. -/
theorem multilevelSymbolProjector_ratio_eventually_le {m : ℕ} {r : Fin m → ℕ} [∀ ℓ, NeZero (r ℓ)]
    {f M p : ∀ ℓ : Fin m, ℝ → Matrix (Fin (r ℓ)) (Fin (r ℓ)) ℂ} {θ₀ : Fin m → ℝ}
    {q₀ : ∀ ℓ : Fin m, Fin (r ℓ) → ℂ} {μ : Fin m → ℝ}
    (hf : ∀ ℓ : Fin m, SatisfiesSingleZeroSymbol (f ℓ) (θ₀ ℓ) (q₀ ℓ))
    (hM : ∀ ℓ : Fin m, ∀ t : ℝ, (M ℓ t).PosSemidef)
    (hμ : ∀ ℓ : Fin m, 0 < μ ℓ ∧ ∀ t : ℝ, μ ℓ ≤ minHermitianEigenvalue (M ℓ t))
    (hpI : ∀ ℓ : Fin m, SatisfiesSymbolConditionI (p ℓ))
    (hpII : ∀ ℓ : Fin m, SatisfiesSymbolConditionII (p ℓ) (θ₀ ℓ) (q₀ ℓ))
    (hpIII : ∀ ℓ : Fin m, SatisfiesSymbolConditionIII (f ℓ) (p ℓ) (θ₀ ℓ) (q₀ ℓ)) :
    ∃ (w : (Fin m → ℝ) → (∀ ℓ : Fin m, Fin (r ℓ)) → ℂ) (μM : (Fin m → ℝ) → ℝ) (K : ℝ),
      0 ≤ K ∧
      (∀ᶠ θ in 𝓝 θ₀, ‖WithLp.toLp 2 (w θ)‖ = 1 ∧
        multilevelSymbolProjector (multilevelTensorSymbol p) θ *ᵥ w θ = (μM θ : ℂ) • w θ) ∧
      Tendsto w (𝓝 θ₀) (𝓝 (piVec q₀)) ∧
      ∀ᶠ θ : Fin m → ℝ in 𝓝[≠] θ₀,
        (1 - μM θ) / hermitianMinEigenvalue (multilevelTensorSumSymbol f M θ) ≤ K := by
  choose w μw c hw_ev hw_lim hc using fun ℓ ↦
    (satisfiesSymbolConditionIII_iff _ _ _ _).mp (hpIII ℓ)
  let C : Fin m → ℝ := fun ℓ ↦ |c ℓ| + 1
  have hC_nn : ∀ ℓ : Fin m, 0 ≤ C ℓ := fun ℓ ↦ by dsimp only [C]; positivity
  have hw_pos : ∀ ℓ : Fin m, 0 < ∏ j ∈ Finset.univ.erase ℓ, μ j :=
    fun ℓ ↦ Finset.prod_pos fun j _ ↦ (hμ j).1
  let K : ℝ := ∑ ℓ : Fin m, C ℓ / ∏ j ∈ Finset.univ.erase ℓ, μ j
  have hK_nn : 0 ≤ K := Finset.sum_nonneg fun ℓ _ ↦ div_nonneg (hC_nn ℓ) (hw_pos ℓ).le
  obtain ⟨hW_ev, hW_lim⟩ := tensor_eigenbranch_props hpI hw_ev hw_lim
  refine ⟨fun θ ↦ piVec fun ℓ ↦ w ℓ (θ ℓ), fun θ ↦ ∏ ℓ : Fin m, μw ℓ (θ ℓ), K, hK_nn,
    hW_ev, hW_lim, ?_⟩
  exact (eventually_multilevel_eigenbranch_ratio_le hK_nn hf hM hμ hpI hpII hw_ev hw_lim hC_nn
    (fun ℓ ↦ (div_le_iff₀ (hw_pos ℓ)).mp
      (Finset.single_le_sum (fun j _ ↦ div_nonneg (hC_nn j) (hw_pos j).le) (Finset.mem_univ ℓ)))
    fun ℓ ↦ ((hc ℓ).eventually (Iio_mem_nhds
      (lt_of_le_of_lt (le_abs_self (c ℓ)) (by dsimp only [C]; linarith)))).mono
        fun _ h ↦ h.le).mono fun _ h ↦ h.2.2

/-- **Repaired Lemma 6.5C (Exact Multivariable Zero Limit on Tensor Eigenbranch)**: whenever
every 1D factor satisfies eigenbranch Condition `(iii)` with limit $0$ (as holds for all 1D
linear-interpolation $Q_r$ projectors), the tensor-product unit eigenbranch
$(w(\boldsymbol{\theta}), \mu(\boldsymbol{\theta}))$ of $\mathbf{s}(\boldsymbol{\theta})$
converging to $\bigotimes_\ell q_{0,\ell}$ satisfies the full multivariable Condition `(iii)`
limit `\eqref{eqn:condition_on_s_f_multi}` with limit $0$. -/
theorem tendsto_multilevelSymbolProjector_ratio_zero {m : ℕ} {r : Fin m → ℕ} [∀ ℓ, NeZero (r ℓ)]
    {f M p : ∀ ℓ : Fin m, ℝ → Matrix (Fin (r ℓ)) (Fin (r ℓ)) ℂ} {θ₀ : Fin m → ℝ}
    {q₀ : ∀ ℓ : Fin m, Fin (r ℓ) → ℂ} {μ : Fin m → ℝ}
    (hf : ∀ ℓ : Fin m, SatisfiesSingleZeroSymbol (f ℓ) (θ₀ ℓ) (q₀ ℓ))
    (hM : ∀ ℓ : Fin m, ∀ t : ℝ, (M ℓ t).PosSemidef)
    (hμ : ∀ ℓ : Fin m, 0 < μ ℓ ∧ ∀ t : ℝ, μ ℓ ≤ minHermitianEigenvalue (M ℓ t))
    (hpI : ∀ ℓ : Fin m, SatisfiesSymbolConditionI (p ℓ))
    (hpII : ∀ ℓ : Fin m, SatisfiesSymbolConditionII (p ℓ) (θ₀ ℓ) (q₀ ℓ))
    (hpIII0 : ∀ ℓ : Fin m, ∃ (w : ℝ → Fin (r ℓ) → ℂ) (μw : ℝ → ℝ),
      (∀ᶠ t in 𝓝 (θ₀ ℓ), ‖WithLp.toLp 2 (w t)‖ = 1 ∧
        symbolProjector (p ℓ) t *ᵥ w t = (μw t : ℂ) • w t) ∧
      Tendsto w (𝓝 (θ₀ ℓ)) (𝓝 (q₀ ℓ)) ∧
      Tendsto (fun t : ℝ ↦ (1 - μw t) / minHermitianEigenvalue (f ℓ t))
        (𝓝[≠] (θ₀ ℓ)) (𝓝 (0 : ℝ))) :
    ∃ (w : (Fin m → ℝ) → (∀ ℓ : Fin m, Fin (r ℓ)) → ℂ) (μM : (Fin m → ℝ) → ℝ),
      (∀ᶠ θ in 𝓝 θ₀, ‖WithLp.toLp 2 (w θ)‖ = 1 ∧
        multilevelSymbolProjector (multilevelTensorSymbol p) θ *ᵥ w θ = (μM θ : ℂ) • w θ) ∧
      Tendsto w (𝓝 θ₀) (𝓝 (piVec q₀)) ∧
      Tendsto (fun θ : Fin m → ℝ ↦
        (1 - μM θ) / hermitianMinEigenvalue (multilevelTensorSumSymbol f M θ))
        (𝓝[≠] θ₀) (𝓝 (0 : ℝ)) := by
  choose w μw hw_ev hw_lim hc0 using hpIII0
  have hw_pos : ∀ ℓ : Fin m, 0 < ∏ j ∈ Finset.univ.erase ℓ, μ j :=
    fun ℓ ↦ Finset.prod_pos fun j _ ↦ (hμ j).1
  obtain ⟨hW_ev, hW_lim⟩ := tensor_eigenbranch_props hpI hw_ev hw_lim
  refine ⟨fun θ ↦ piVec fun ℓ ↦ w ℓ (θ ℓ), fun θ ↦ ∏ ℓ : Fin m, μw ℓ (θ ℓ),
    hW_ev, hW_lim, ?_⟩
  rw [Metric.tendsto_nhds]; intro ε hε
  have hev := eventually_multilevel_eigenbranch_ratio_le (half_pos hε).le hf hM hμ hpI hpII
    hw_ev hw_lim (fun ℓ ↦ mul_nonneg (half_pos hε).le (hw_pos ℓ).le) (fun _ ↦ le_rfl)
    fun ℓ ↦ ((hc0 ℓ).eventually
      (Iio_mem_nhds (mul_pos (half_pos hε) (hw_pos ℓ)))).mono fun _ h ↦ h.le
  refine hev.mono fun θ ⟨hF_pos, hnum_nn, hle⟩ ↦ ?_
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hnum_nn hF_pos.le)]
  exact lt_of_le_of_lt hle (half_lt_self hε)

/-- **One-dimensional specialization (`m = 1`) of Lemma 6.5**: when $m = 1$, multilevel
Condition `(iii)` holds with the exact same limit as 1D Condition `(iii)`. -/
theorem satisfiesMultilevelSymbolConditionIII_fin_one {r : Fin 1 → ℕ} [∀ ℓ, NeZero (r ℓ)]
    {f M p : ∀ ℓ : Fin 1, ℝ → Matrix (Fin (r ℓ)) (Fin (r ℓ)) ℂ} {θ₀ : Fin 1 → ℝ}
    {q₀ : ∀ ℓ : Fin 1, Fin (r ℓ) → ℂ}
    (hf : ∀ t : ℝ, (f 0 t).PosSemidef) (hpI : SatisfiesSymbolConditionI (p 0))
    (hpIII : SatisfiesSymbolConditionIII (f 0) (p 0) (θ₀ 0) (q₀ 0)) :
    SatisfiesMultilevelSymbolConditionIII
      (multilevelTensorSumSymbol f M) (multilevelTensorSymbol p) θ₀ (piVec q₀) := by
  rcases (satisfiesSymbolConditionIII_iff _ _ _ _).mp hpIII with
    ⟨w₀, μ₀, c, hw₀_ev, hw₀_lim, hμ₀_lim⟩
  let W : (Fin 1 → ℝ) → (∀ ℓ : Fin 1, Fin (r ℓ)) → ℂ := fun θ x ↦ w₀ (θ 0) (x 0)
  have hp_all : ∀ ℓ : Fin 1, SatisfiesSymbolConditionI (p ℓ) :=
    fun ℓ ↦ by rw [Subsingleton.elim ℓ 0]; exact hpI
  refine (satisfiesMultilevelSymbolConditionIII_iff _ _ _ _).mpr
    ⟨W, fun θ ↦ μ₀ (θ 0), c, ?_, ?_, ?_⟩
  · refine ((continuous_apply 0).continuousAt.eventually hw₀_ev).mono fun θ ⟨hw1, hweig⟩ ↦ ⟨?_, ?_⟩
    · refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
      rw [EuclideanSpace.norm_sq_eq]
      have hsum : ∑ x : ∀ ℓ : Fin 1, Fin (r ℓ), ‖W θ x‖ ^ 2 =
          ∑ z : Fin (r 0), ‖w₀ (θ 0) z‖ ^ 2 :=
        Fintype.sum_equiv (Equiv.piUnique (fun ℓ : Fin 1 ↦ Fin (r ℓ)))
          (fun x ↦ ‖W θ x‖ ^ 2) (fun z ↦ ‖w₀ (θ 0) z‖ ^ 2) (fun _ ↦ rfl)
      have hnorm0 : ∑ z : Fin (r 0), ‖w₀ (θ 0) z‖ ^ 2 = ‖WithLp.toLp 2 (w₀ (θ 0))‖ ^ 2 :=
        (EuclideanSpace.norm_sq_eq (WithLp.toLp 2 (w₀ (θ 0)))).symm
      rw [hsum, hnorm0, hw1]
    · funext x
      have h1 : (multilevelSymbolProjector (multilevelTensorSymbol p) θ *ᵥ W θ) x =
          (symbolProjector (p 0) (θ 0) *ᵥ w₀ (θ 0)) (x 0) := by
        rw [multilevelSymbolProjector_multilevelTensorSymbol hp_all θ]
        simp only [mulVec, dotProduct, piKronecker_apply, Fin.prod_univ_one, W]
        exact Fintype.sum_equiv (Equiv.piUnique (fun ℓ : Fin 1 ↦ Fin (r ℓ))) _ _ (fun _ ↦ rfl)
      rw [h1, hweig]; rfl
  · rw [tendsto_pi_nhds]; intro x
    have hq : piVec q₀ x = q₀ 0 (x 0) := by simp [piVec_apply]
    rw [hq]
    exact ((tendsto_pi_nhds.mp hw₀_lim) (x 0)).comp (continuous_apply 0).continuousAt
  · have heval0 : Tendsto (fun θ : Fin 1 → ℝ ↦ θ 0) (𝓝[≠] θ₀) (𝓝[≠] (θ₀ 0)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨(continuous_apply 0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
        Filter.Eventually.mono self_mem_nhdsWithin fun θ hθ h0 ↦
          hθ (funext fun i ↦ by rw [Subsingleton.elim i 0]; exact h0)⟩
    refine (hμ₀_lim.comp heval0).congr fun θ ↦ ?_
    have hmin : hermitianMinEigenvalue (multilevelTensorSumSymbol f M θ) =
        minHermitianEigenvalue (f 0 (θ 0)) := by
      rw [multilevelTensorSumSymbol_def, Fin.sum_univ_one,
        hermitianMinEigenvalue_piKronecker (fun j ↦ by rw [Subsingleton.elim j 0]; simp [hf (θ 0)]),
        Fin.prod_univ_one]
      simp only [↓reduceIte]
      exact hermitianMinEigenvalue_fin_eq (hf (θ 0)).isHermitian
    simp only [Function.comp_apply, hmin]

end RepairedLemmaSixFive

end Papers.arxiv_2101_06434
