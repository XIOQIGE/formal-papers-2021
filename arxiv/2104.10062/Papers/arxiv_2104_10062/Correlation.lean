module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Palash Sarkar, Sudhan Majhi, Zilong Liu,
   "Pseudo-Boolean Functions for Optimal Z-Complementary Code Sets with Flexible Lengths",
   arXiv:2104.10062 (v1), https://arxiv.org/abs/2104.10062. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.ComplementaryCode.AperiodicCorrelation
import Mathlib.Data.Fintype.Prod

/-!
# Aperiodic Correlations, Z-Complementary Code Sets, and Block Concatenation

Formalizes Section II (preliminary correlation definitions and Definition 1) together with the
block-concatenation correlation decompositions used in Section III of Palash Sarkar, Sudhan Majhi,
and Zilong Liu, *"Pseudo-Boolean Functions for Optimal Z-Complementary Code Sets with Flexible
Lengths"* (`arXiv:2104.10062v1`).

## Main declarations

- `Papers.arxiv_2104_10062.aperiodicCrossCorr`: aperiodic cross-correlation function (ACCF)
  $\theta(\mathbf{y}_1, \mathbf{y}_2)(\tau)$ of two length-$N$ complex sequences (Equation (1)),
  reusing `PaperLib.InformationTheory.aperiodicCrossCorr`.
- `Papers.arxiv_2104_10062.aperiodicAutoCorr`: aperiodic auto-correlation function (AACF)
  $\theta(\mathbf{y}_1, \mathbf{y}_1)(\tau)$, reusing
  `PaperLib.InformationTheory.aperiodicAutoCorr`.
- `Papers.arxiv_2104_10062.aperiodicCrossCorr_eq_sum_filter`: representation of the ACCF as a sum
  over index pairs $(i, j) \in \mathrm{Fin} N \times \mathrm{Fin} N$ with
  $i - j = \tau$.
- `Papers.arxiv_2104_10062.codeCrossCorr`: code ACCF
  $\theta(\mathcal{S}_{\mu_1}, \mathcal{S}_{\mu_2})(\tau) =
  \sum_{\nu=0}^{M-1} \theta(\mathbf{s}_\nu^{\mu_1}, \mathbf{s}_\nu^{\mu_2})(\tau)$ (Equation (3)).
- `Papers.arxiv_2104_10062.IsZCCS`: Definition 1 for a $(K, Z)\text{-ZCCS}_M^N$ code set, with
  equivalence `isZCCS_iff_isTypeIZCCS` to `PaperLib.InformationTheory.IsTypeIZCCS` for $Z > 0$.
- `Papers.arxiv_2104_10062.IsCCC`: Definition 1 specialization to a $(K, K, N)\text{-CCC}$ set of
  complete complementary codes ($K = M$ and $Z = N$), reusing
  `PaperLib.InformationTheory.IsCompleteComplementaryCode`.
- `Papers.arxiv_2104_10062.IsOptimalZCCS`: optimality of a $(K, Z)\text{-ZCCS}_M^N$ achieving the
  theoretical bound equality $K = M \lfloor N / Z \rfloor$.
- `Papers.arxiv_2104_10062.blockConcatSeq`, `Papers.arxiv_2104_10062.blockConcatCode`,
  `Papers.arxiv_2104_10062.codeCrossCorr_blockConcatCode_zero`,
  `Papers.arxiv_2104_10062.codeCrossCorr_blockConcatCode_nonneg`,
  `Papers.arxiv_2104_10062.codeCrossCorr_blockConcatCode_eq_zero_of_ne_zero`: block-concatenation
  correlation decompositions underlying Equations (17), (18), (23), (26), and Remark 2.
-/

public section

namespace Papers.arxiv_2104_10062

open scoped BigOperators

/-! ### Section II: Aperiodic Cross-Correlation and Auto-Correlation (Equation (1)) -/

/-- Aperiodic cross-correlation function (ACCF) $\theta(\mathbf{y}_1, \mathbf{y}_2)(\tau)$ between
two complex-valued sequences $\mathbf{y}_1, \mathbf{y}_2$ of length $N$ at integer shift $\tau$
(Equation (1)), reusing `PaperLib.InformationTheory.aperiodicCrossCorr`. -/
abbrev aperiodicCrossCorr {N : ℕ} (y₁ y₂ : Fin N → ℂ) (τ : ℤ) : ℂ :=
  PaperLib.InformationTheory.aperiodicCrossCorr y₁ y₂ τ

/-- The aperiodic cross-correlation equals the sum of $y_1(j)\,\overline{y_2(i)}$ over all index
pairs $(j, i) \in \mathrm{Fin} N \times \mathrm{Fin} N$ satisfying $j - i = \tau$. -/
theorem aperiodicCrossCorr_eq_sum_filter {N : ℕ} (y₁ y₂ : Fin N → ℂ) (τ : ℤ) :
    aperiodicCrossCorr y₁ y₂ τ =
      ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ (p.1.val : ℤ) - (p.2.val : ℤ) = τ),
        y₁ p.1 * star (y₂ p.2) :=
  PaperLib.InformationTheory.aperiodicCrossCorr_eq_sum_diffPairs y₁ y₂ τ

/-- Aperiodic auto-correlation function (AACF) $\theta(\mathbf{y}, \mathbf{y})(\tau)$ of a
length-$N$ complex sequence $\mathbf{y}$, reusing
`PaperLib.InformationTheory.aperiodicAutoCorr`. -/
abbrev aperiodicAutoCorr {N : ℕ} (y : Fin N → ℂ) (τ : ℤ) : ℂ :=
  PaperLib.InformationTheory.aperiodicAutoCorr y τ

lemma aperiodicAutoCorr_def {N : ℕ} (y : Fin N → ℂ) (τ : ℤ) :
    aperiodicAutoCorr y τ = aperiodicCrossCorr y y τ :=
  PaperLib.InformationTheory.aperiodicAutoCorr_def y τ

lemma aperiodicCrossCorr_of_nonneg {N : ℕ} (y₁ y₂ : Fin N → ℂ) {τ : ℤ}
    (h0 : 0 ≤ τ) (hN : τ < (N : ℤ)) :
    aperiodicCrossCorr y₁ y₂ τ =
      ∑ i : Fin (N - τ.toNat),
        y₁ ⟨i.val + τ.toNat, by omega⟩ * star (y₂ ⟨i.val, by omega⟩) := by
  rw [aperiodicCrossCorr_eq_sum_filter]
  refine (Finset.sum_bij
    (fun (i : Fin (N - τ.toNat)) _ ↦ (⟨i.val + τ.toNat, by omega⟩, ⟨i.val, by omega⟩))
    (fun i _ ↦ ?_) (fun i₁ _ i₂ _ h ↦ ?_) (fun p hp ↦ ?_) (fun _ _ ↦ rfl)).symm
  · rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, by dsimp; omega⟩
  · injection h with _ hsnd
    exact Fin.ext (Fin.mk.inj hsnd)
  · rw [Finset.mem_filter] at hp
    rcases p with ⟨⟨j, hj⟩, ⟨i, hi⟩⟩
    dsimp at hp
    refine ⟨⟨i, by omega⟩, Finset.mem_univ _, ?_⟩
    ext <;> dsimp; omega

lemma aperiodicCrossCorr_of_neg {N : ℕ} (y₁ y₂ : Fin N → ℂ) {τ : ℤ}
    (hN : -(N : ℤ) < τ) (h0 : τ < 0) :
    aperiodicCrossCorr y₁ y₂ τ =
      ∑ i : Fin (N - (-τ).toNat),
        y₁ ⟨i.val, by omega⟩ * star (y₂ ⟨i.val + (-τ).toNat, by omega⟩) := by
  rw [aperiodicCrossCorr_eq_sum_filter]
  refine (Finset.sum_bij
    (fun (i : Fin (N - (-τ).toNat)) _ ↦ (⟨i.val, by omega⟩, ⟨i.val + (-τ).toNat, by omega⟩))
    (fun i _ ↦ ?_) (fun i₁ _ i₂ _ h ↦ ?_) (fun p hp ↦ ?_) (fun _ _ ↦ rfl)).symm
  · rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, by dsimp; omega⟩
  · injection h with hfst _
    exact Fin.ext (Fin.mk.inj hfst)
  · rw [Finset.mem_filter] at hp
    rcases p with ⟨⟨j, hj⟩, ⟨i, hi⟩⟩
    dsimp at hp
    refine ⟨⟨j, by omega⟩, Finset.mem_univ _, ?_⟩
    ext <;> dsimp; omega

lemma aperiodicCrossCorr_of_ge {N : ℕ} (y₁ y₂ : Fin N → ℂ) {τ : ℤ} (h : (N : ℤ) ≤ τ) :
    aperiodicCrossCorr y₁ y₂ τ = 0 :=
  PaperLib.InformationTheory.aperiodicCrossCorr_eq_zero_of_le y₁ y₂ (le_trans h (le_abs_self τ))

lemma aperiodicCrossCorr_of_le_neg {N : ℕ} (y₁ y₂ : Fin N → ℂ) {τ : ℤ} (h : τ ≤ -(N : ℤ)) :
    aperiodicCrossCorr y₁ y₂ τ = 0 :=
  PaperLib.InformationTheory.aperiodicCrossCorr_eq_zero_of_le y₁ y₂
    (by rw [abs_of_nonpos (by omega)]; omega)

lemma aperiodicCrossCorr_def {N : ℕ} (y₁ y₂ : Fin N → ℂ) (τ : ℤ) :
    aperiodicCrossCorr y₁ y₂ τ =
      if h₁ : 0 ≤ τ ∧ τ < (N : ℤ) then
        ∑ i : Fin (N - τ.toNat),
          y₁ ⟨i.val + τ.toNat, by omega⟩ * star (y₂ ⟨i.val, by omega⟩)
      else if h₂ : -(N : ℤ) < τ ∧ τ < 0 then
        ∑ i : Fin (N - (-τ).toNat),
          y₁ ⟨i.val, by omega⟩ * star (y₂ ⟨i.val + (-τ).toNat, by omega⟩)
      else
        0 := by
  split_ifs with h₁ h₂
  · exact aperiodicCrossCorr_of_nonneg y₁ y₂ h₁.1 h₁.2
  · exact aperiodicCrossCorr_of_neg y₁ y₂ h₂.1 h₂.2
  · by_cases hge : (N : ℤ) ≤ τ
    · exact aperiodicCrossCorr_of_ge y₁ y₂ hge
    · by_cases hle : τ ≤ -(N : ℤ)
      · exact aperiodicCrossCorr_of_le_neg y₁ y₂ hle
      · exfalso; omega

/-- Zero-shift aperiodic cross-correlation is the standard inner product
$\sum_{i=0}^{N-1} y_{1,i}\,y_{2,i}^*$. -/
theorem aperiodicCrossCorr_zero {N : ℕ} (y₁ y₂ : Fin N → ℂ) :
    aperiodicCrossCorr y₁ y₂ 0 = ∑ i : Fin N, y₁ i * star (y₂ i) :=
  PaperLib.InformationTheory.aperiodicCrossCorr_zero y₁ y₂

private lemma star_sum {α : Type*} (s : Finset α) (f : α → ℂ) :
    star (∑ x ∈ s, f x) = ∑ x ∈ s, star (f x) :=
  map_sum (starRingEnd ℂ) f s

/-- Conjugate reflection symmetry $\theta(\mathbf{y}_1, \mathbf{y}_2)(-\tau) =
\overline{\theta(\mathbf{y}_2, \mathbf{y}_1)(\tau)}$. -/
theorem aperiodicCrossCorr_neg {N : ℕ} (y₁ y₂ : Fin N → ℂ) (τ : ℤ) :
    aperiodicCrossCorr y₁ y₂ (-τ) = star (aperiodicCrossCorr y₂ y₁ τ) :=
  PaperLib.InformationTheory.aperiodicCrossCorr_neg y₁ y₂ τ

/-- Aperiodic cross-correlation of elementwise complex-conjugated sequences. -/
theorem aperiodicCrossCorr_star {N : ℕ} (y₁ y₂ : Fin N → ℂ) (τ : ℤ) :
    aperiodicCrossCorr (fun i ↦ star (y₁ i)) (fun i ↦ star (y₂ i)) τ =
      star (aperiodicCrossCorr y₁ y₂ τ) := by
  rw [aperiodicCrossCorr_eq_sum_filter, aperiodicCrossCorr_eq_sum_filter, star_sum]
  refine Finset.sum_congr rfl (fun p _ ↦ ?_)
  simp [mul_comm]

/-- Left scalar linearity of aperiodic cross-correlation. -/
theorem aperiodicCrossCorr_const_mul_left {N : ℕ} (c : ℂ) (y₁ y₂ : Fin N → ℂ) (τ : ℤ) :
    aperiodicCrossCorr (fun i ↦ c * y₁ i) y₂ τ = c * aperiodicCrossCorr y₁ y₂ τ := by
  rw [aperiodicCrossCorr_eq_sum_filter, aperiodicCrossCorr_eq_sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun p _ ↦ by ring)

/-- Right conjugate-scalar linearity of aperiodic cross-correlation. -/
theorem aperiodicCrossCorr_const_mul_right {N : ℕ} (c : ℂ) (y₁ y₂ : Fin N → ℂ) (τ : ℤ) :
    aperiodicCrossCorr y₁ (fun i ↦ c * y₂ i) τ = star c * aperiodicCrossCorr y₁ y₂ τ := by
  rw [aperiodicCrossCorr_eq_sum_filter, aperiodicCrossCorr_eq_sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun p _ ↦ by simp [mul_left_comm])

/-! ### Section II: Codes, Code ACCF, ZCCS, CCC, and Optimality (Equations (2)–(4), Def. 1) -/

/-- Aperiodic cross-correlation function $\theta(\mathcal{S}_1, \mathcal{S}_2)(\tau) =
\sum_{\nu} \theta(\mathbf{s}_\nu^1, \mathbf{s}_\nu^2)(\tau)$ between two codes each consisting of
constituent sequences indexed by $\iota$ of length $N$ (Equation (3)). For
$\iota = \mathrm{Fin}\,M$, this agrees definitionally with
`PaperLib.InformationTheory.codeCrossCorr` (`codeCrossCorr_eq_paperLib`). -/
noncomputable def codeCrossCorr {ι : Type*} [Fintype ι] {N : ℕ}
    (S₁ S₂ : ι → Fin N → ℂ) (τ : ℤ) : ℂ :=
  ∑ ν : ι, aperiodicCrossCorr (S₁ ν) (S₂ ν) τ

lemma codeCrossCorr_def {ι : Type*} [Fintype ι] {N : ℕ}
    (S₁ S₂ : ι → Fin N → ℂ) (τ : ℤ) :
    codeCrossCorr S₁ S₂ τ = ∑ ν : ι, aperiodicCrossCorr (S₁ ν) (S₂ ν) τ := by
  rw [codeCrossCorr]

/-- When the constituent index is $\mathrm{Fin}\,M$, `codeCrossCorr` agrees with
`PaperLib.InformationTheory.codeCrossCorr` on complex $M \times N$ matrices. -/
theorem codeCrossCorr_eq_paperLib {M N : ℕ} (S₁ S₂ : Fin M → Fin N → ℂ) (τ : ℤ) :
    codeCrossCorr S₁ S₂ τ =
      PaperLib.InformationTheory.codeCrossCorr
        (_root_.Matrix.of S₁) (_root_.Matrix.of S₂) τ := by
  rw [codeCrossCorr, PaperLib.InformationTheory.codeCrossCorr_apply]
  rfl

/-- Elementwise complex conjugate $\psi^*(\mathcal{S})$ of a code $\mathcal{S}$. -/
noncomputable def conjCode {ι : Type*} {N : ℕ} (S : ι → Fin N → ℂ) : ι → Fin N → ℂ :=
  fun ν i ↦ star (S ν i)

@[simp]
lemma conjCode_apply {ι : Type*} {N : ℕ} (S : ι → Fin N → ℂ) (ν : ι) (i : Fin N) :
    conjCode S ν i = star (S ν i) := by
  rw [conjCode]

theorem codeCrossCorr_neg {ι : Type*} [Fintype ι] {N : ℕ}
    (S₁ S₂ : ι → Fin N → ℂ) (τ : ℤ) :
    codeCrossCorr S₁ S₂ (-τ) = star (codeCrossCorr S₂ S₁ τ) := by
  simp only [codeCrossCorr, star_sum, aperiodicCrossCorr_neg]

theorem codeCrossCorr_conjCode {ι : Type*} [Fintype ι] {N : ℕ}
    (S₁ S₂ : ι → Fin N → ℂ) (τ : ℤ) :
    codeCrossCorr (conjCode S₁) (conjCode S₂) τ = star (codeCrossCorr S₁ S₂ τ) := by
  unfold codeCrossCorr conjCode
  rw [star_sum]
  exact Finset.sum_congr rfl (fun ν _ ↦ aperiodicCrossCorr_star (S₁ ν) (S₂ ν) τ)

theorem codeCrossCorr_reindex {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] {N : ℕ}
    (e : ι₁ ≃ ι₂) (S₁ S₂ : ι₂ → Fin N → ℂ) (τ : ℤ) :
    codeCrossCorr (fun ν ↦ S₁ (e ν)) (fun ν ↦ S₂ (e ν)) τ = codeCrossCorr S₁ S₂ τ := by
  unfold codeCrossCorr
  exact Equiv.sum_comp e (fun ν ↦ aperiodicCrossCorr (S₁ ν) (S₂ ν) τ)

/-- Definition 1: A set of $K$ codes $\mathcal{S} = \{\mathcal{S}_0, \dots, \mathcal{S}_{K-1}\}$,
each consisting of $M$ constituent sequences of length $N$, forms a $(K, Z)\text{-ZCCS}_M^N$ with
zero-correlation zone (ZCZ) width $Z$ if (Equation (4)):
1. $\theta(\mathcal{S}_\mu, \mathcal{S}_\mu)(0) = M N$ for all $\mu$,
2. $\theta(\mathcal{S}_\mu, \mathcal{S}_\mu)(\tau) = 0$ for all $\mu$ and $0 < |\tau| < Z$,
3. $\theta(\mathcal{S}_{\mu_1}, \mathcal{S}_{\mu_2})(\tau) = 0$ for all $\mu_1 \neq \mu_2$ and
   $|\tau| < Z$. -/
def IsZCCS {K M N : ℕ} (Z : ℕ) (S : Fin K → Fin M → Fin N → ℂ) : Prop :=
  (∀ μ : Fin K, codeCrossCorr (S μ) (S μ) 0 = (M : ℂ) * (N : ℂ)) ∧
  (∀ μ : Fin K, ∀ τ : ℤ, 0 < |τ| → |τ| < (Z : ℤ) → codeCrossCorr (S μ) (S μ) τ = 0) ∧
  (∀ μ₁ μ₂ : Fin K, μ₁ ≠ μ₂ → ∀ τ : ℤ, |τ| < (Z : ℤ) → codeCrossCorr (S μ₁) (S μ₂) τ = 0)

lemma isZCCS_def {K M N : ℕ} (Z : ℕ) (S : Fin K → Fin M → Fin N → ℂ) :
    IsZCCS Z S ↔
      (∀ μ : Fin K, codeCrossCorr (S μ) (S μ) 0 = (M : ℂ) * (N : ℂ)) ∧
      (∀ μ : Fin K, ∀ τ : ℤ, 0 < |τ| → |τ| < (Z : ℤ) → codeCrossCorr (S μ) (S μ) τ = 0) ∧
      (∀ μ₁ μ₂ : Fin K, μ₁ ≠ μ₂ → ∀ τ : ℤ, |τ| < (Z : ℤ) → codeCrossCorr (S μ₁) (S μ₂) τ = 0) := by
  rw [IsZCCS]

/-- For any positive ZCZ width $Z > 0$, `IsZCCS Z S` is equivalent to the canonical
`PaperLib.InformationTheory.IsTypeIZCCS K M Z N` predicate on complex $M \times N$ matrices. -/
theorem isZCCS_iff_isTypeIZCCS {K M N Z : ℕ} (hZ : 0 < Z)
    (S : Fin K → Fin M → Fin N → ℂ) :
    IsZCCS Z S ↔
      PaperLib.InformationTheory.IsTypeIZCCS K M Z N (fun μ ↦ _root_.Matrix.of (S μ)) := by
  rw [isZCCS_def, PaperLib.InformationTheory.isTypeIZCCS_def]
  constructor
  · rintro ⟨hdiag, hauto, hcross⟩
    refine ⟨fun s t ↦ ?_, fun s t τ h1 hτ ↦ ?_⟩
    · rw [← codeCrossCorr_eq_paperLib]
      by_cases hst : s = t
      · subst hst
        simpa [mul_comm] using hdiag s
      · simp only [hst, ite_false]
        exact hcross s t hst 0 (by simpa using hZ)
    · rw [← codeCrossCorr_eq_paperLib]
      by_cases hst : s = t
      · subst hst
        exact hauto s τ (by omega) hτ
      · exact hcross s t hst τ hτ
  · rintro ⟨h0, hnz⟩
    refine ⟨fun μ ↦ ?_, fun μ τ hpos hτ ↦ ?_, fun μ₁ μ₂ hne τ hτ ↦ ?_⟩
    · have h0' := h0 μ μ
      rw [← codeCrossCorr_eq_paperLib] at h0'
      simpa [mul_comm] using h0'
    · rw [codeCrossCorr_eq_paperLib]
      exact hnz μ μ τ (by omega) hτ
    · by_cases hτ0 : τ = 0
      · subst hτ0
        have h0' := h0 μ₁ μ₂
        rw [← codeCrossCorr_eq_paperLib] at h0'
        simpa [hne] using h0'
      · rw [codeCrossCorr_eq_paperLib]
        exact hnz μ₁ μ₂ τ (by have : 0 < |τ| := abs_pos.mpr hτ0; omega) hτ

/-- Equation (4) piecewise evaluation for any $(K, Z)\text{-ZCCS}_M^N$ within the zero-correlation
zone $|\tau| < Z$. -/
theorem IsZCCS.codeCrossCorr_eq {K M N Z : ℕ} {S : Fin K → Fin M → Fin N → ℂ}
    (hS : IsZCCS Z S) (μ₁ μ₂ : Fin K) {τ : ℤ} (hτ : |τ| < (Z : ℤ)) :
    codeCrossCorr (S μ₁) (S μ₂) τ =
      if τ = 0 ∧ μ₁ = μ₂ then (M : ℂ) * (N : ℂ) else 0 := by
  rcases hS with ⟨hdiag, hauto, hcross⟩
  by_cases hμ : μ₁ = μ₂
  · subst hμ
    by_cases h0 : τ = 0
    · subst h0
      simp [hdiag μ₁]
    · have hpos : 0 < |τ| := abs_pos.mpr h0
      simp [h0, hauto μ₁ τ hpos hτ]
  · simp [hμ, hcross μ₁ μ₂ hμ τ hτ]

/-- Definition 1 specialization: For $K = M$ and $Z = N$, a $(K, Z)\text{-ZCCS}_M^N$ is called a
set of complete complementary codes, denoted $(K, K, N)\text{-CCC}$, formalized via
`PaperLib.InformationTheory.IsCompleteComplementaryCode`. -/
def IsCCC {K N : ℕ} (S : Fin K → Fin K → Fin N → ℂ) : Prop :=
  PaperLib.InformationTheory.IsCompleteComplementaryCode K K N (fun μ ↦ _root_.Matrix.of (S μ))

lemma isCCC_iff_isZCCS {K N : ℕ} (S : Fin K → Fin K → Fin N → ℂ) :
    IsCCC S ↔ IsZCCS N S := by
  rw [IsCCC, PaperLib.InformationTheory.isCompleteComplementaryCode_def, isZCCS_def]
  constructor
  · rintro ⟨_, hcorr⟩
    refine ⟨fun μ ↦ ?_, fun μ τ hpos _ ↦ ?_, fun μ₁ μ₂ hne τ _ ↦ ?_⟩
    · have hc := hcorr μ μ 0
      rw [← codeCrossCorr_eq_paperLib] at hc
      simpa [mul_comm] using hc
    · have hc := hcorr μ μ τ
      have hτ0 : τ ≠ 0 := abs_pos.mp hpos
      rw [← codeCrossCorr_eq_paperLib] at hc
      simpa [hτ0] using hc
    · have hc := hcorr μ₁ μ₂ τ
      rw [← codeCrossCorr_eq_paperLib] at hc
      simpa [hne] using hc
  · rintro ⟨hdiag, hauto, hcross⟩
    refine ⟨rfl, fun s t τ ↦ ?_⟩
    by_cases hτ : |τ| < (N : ℤ)
    · rw [← codeCrossCorr_eq_paperLib]
      by_cases hst : s = t
      · subst hst
        by_cases h0 : τ = 0
        · subst h0
          simpa [mul_comm] using hdiag s
        · simpa [h0] using hauto s τ (abs_pos.mpr h0) hτ
      · simpa [hst] using hcross s t hst τ hτ
    · have hle : (N : ℤ) ≤ |τ| := le_of_not_gt hτ
      have hzero :
          PaperLib.InformationTheory.codeCrossCorr
            (_root_.Matrix.of (S s)) (_root_.Matrix.of (S t)) τ = 0 :=
        PaperLib.InformationTheory.codeCrossCorr_eq_zero_of_le
          (_root_.Matrix.of (S s)) (_root_.Matrix.of (S t)) hle
      rw [hzero]
      split_ifs with h
      · have hN0 : N = 0 := by rcases h with ⟨_, rfl⟩; simp at hτ; omega
        simp [hN0]
      · rfl

/-- Optimality of a $(K, Z)\text{-ZCCS}_M^N$ (Section II, line 306): a $(K, Z)\text{-ZCCS}_M^N$ is
optimal if its parameters satisfy the theoretical upper-bound equality
$K = M \lfloor N / Z \rfloor$. -/
def IsOptimalZCCS {K M N : ℕ} (Z : ℕ) (S : Fin K → Fin M → Fin N → ℂ) : Prop :=
  IsZCCS Z S ∧ K = M * (N / Z)

lemma isOptimalZCCS_iff {K M N : ℕ} (Z : ℕ) (S : Fin K → Fin M → Fin N → ℂ) :
    IsOptimalZCCS Z S ↔ IsZCCS Z S ∧ K = M * (N / Z) := by
  rw [IsOptimalZCCS]

/-! ### Block-Concatenation Correlation Decomposition (Eqs. (17), (18), (23), (26), Remark 2) -/

/-- Sequence of length $p L$ formed by concatenating $p$ phase-weighted blocks of a length-$L$
base sequence $y$, with block $\alpha \in \{0, \dots, p-1\}$ and in-block index
$r \in \{0, \dots, L-1\}$ placed at $r' = \alpha L + r$:
$\mathrm{blockConcatSeq}(c, y)(\alpha L + r) = c(\alpha)\,y(r)$. -/
noncomputable def blockConcatSeq {p L : ℕ} (hL : 0 < L) (c : Fin p → ℂ) (y : Fin L → ℂ) :
    Fin (p * L) → ℂ :=
  fun i ↦ c ⟨i.val / L, Nat.div_lt_of_lt_mul (by linarith [i.isLt])⟩ *
    y ⟨i.val % L, Nat.mod_lt _ hL⟩

lemma blockConcatSeq_apply {p L : ℕ} (hL : 0 < L) (c : Fin p → ℂ) (y : Fin L → ℂ)
    (i : Fin (p * L)) :
    blockConcatSeq hL c y i =
      c ⟨i.val / L, Nat.div_lt_of_lt_mul (by linarith [i.isLt])⟩ *
        y ⟨i.val % L, Nat.mod_lt _ hL⟩ := by
  rw [blockConcatSeq]

lemma add_mul_lt {p L : ℕ} (α : Fin p) (r : Fin L) :
    α.val * L + r.val < p * L :=
  calc α.val * L + r.val < α.val * L + L := Nat.add_lt_add_left r.isLt _
    _ = (α.val + 1) * L := by ring
    _ ≤ p * L := Nat.mul_le_mul_right L (Nat.succ_le_of_lt α.isLt)

@[simp]
lemma blockConcatSeq_apply_add_mul {p L : ℕ} (hL : 0 < L) (c : Fin p → ℂ) (y : Fin L → ℂ)
    (α : Fin p) (r : Fin L) (h : α.val * L + r.val < p * L := add_mul_lt α r) :
    blockConcatSeq hL c y ⟨α.val * L + r.val, h⟩ = c α * y r := by
  unfold blockConcatSeq
  have hdiv :
      (⟨(α.val * L + r.val) / L, Nat.div_lt_of_lt_mul (by linarith)⟩ : Fin p) =
        α := by
    ext
    change (α.val * L + r.val) / L = α.val
    rw [mul_comm α.val L, Nat.mul_add_div hL, Nat.div_eq_of_lt r.isLt, add_zero]
  have hmod :
      (⟨(α.val * L + r.val) % L, Nat.mod_lt _ hL⟩ : Fin L) = r := by
    ext
    change (α.val * L + r.val) % L = r.val
    rw [mul_comm α.val L, Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
  dsimp only
  rw [hdiv, hmod]

/-- Equivalence `(Fin p × Fin L) ≃ Fin (p * L)` mapping `(α, r) ↦ α * L + r`. -/
def blockIndexEquiv {p L : ℕ} (hL : 0 < L) : Fin p × Fin L ≃ Fin (p * L) where
  toFun pair := ⟨pair.1.val * L + pair.2.val, add_mul_lt pair.1 pair.2⟩
  invFun i := (⟨i.val / L, Nat.div_lt_of_lt_mul (by linarith [i.isLt])⟩,
    ⟨i.val % L, Nat.mod_lt _ hL⟩)
  left_inv pair := by
    rcases pair with ⟨α, r⟩
    ext
    · change (α.val * L + r.val) / L = α.val
      rw [mul_comm α.val L, Nat.mul_add_div hL, Nat.div_eq_of_lt r.isLt, add_zero]
    · change (α.val * L + r.val) % L = r.val
      rw [mul_comm α.val L, Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
  right_inv i := by
    ext
    change i.val / L * L + i.val % L = i.val
    have := Nat.div_add_mod i.val L
    linarith

@[simp]
lemma blockConcatSeq_blockIndexEquiv {p L : ℕ} (hL : 0 < L) (c : Fin p → ℂ) (y : Fin L → ℂ)
    (pair : Fin p × Fin L) :
    blockConcatSeq hL c y (blockIndexEquiv hL pair) = c pair.1 * y pair.2 := by
  change blockConcatSeq hL c y ⟨pair.1.val * L + pair.2.val, add_mul_lt pair.1 pair.2⟩ =
    c pair.1 * y pair.2
  exact blockConcatSeq_apply_add_mul hL c y pair.1 pair.2 (add_mul_lt pair.1 pair.2)

/-- Zero-shift aperiodic cross-correlation of two block-concatenated sequences factors into the base
correlation times the sum of block phase products. -/
theorem aperiodicCrossCorr_blockConcatSeq_zero {p L : ℕ} (hL : 0 < L)
    (c₁ c₂ : Fin p → ℂ) (y₁ y₂ : Fin L → ℂ) :
    aperiodicCrossCorr (blockConcatSeq hL c₁ y₁) (blockConcatSeq hL c₂ y₂) 0 =
      aperiodicCrossCorr y₁ y₂ 0 * ∑ α : Fin p, c₁ α * star (c₂ α) := by
  simp only [aperiodicCrossCorr_zero]
  have hcomp :
      (∑ i : Fin (p * L), blockConcatSeq hL c₁ y₁ i * star (blockConcatSeq hL c₂ y₂ i)) =
        ∑ pair : Fin p × Fin L,
          (c₁ pair.1 * y₁ pair.2) * star (c₂ pair.1 * y₂ pair.2) := by
    rw [← (blockIndexEquiv hL).sum_comp]
    simp only [blockConcatSeq_blockIndexEquiv]
  rw [hcomp, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun α _ ↦ ?_)
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl (fun r _ ↦ ?_)
  simp only [star_mul']
  ring

/-- Positive-shift ($0 \le \tau < L$) aperiodic cross-correlation of two block-concatenated
sequences decomposes into an intra-block term at shift $\tau$ and an inter-block term at shift
$\tau - L$ (underlying Equations (18) and (26)). -/
theorem aperiodicCrossCorr_blockConcatSeq_nonneg {p L : ℕ} (hL : 0 < L)
    (c₁ c₂ : Fin p → ℂ) (y₁ y₂ : Fin L → ℂ) {τ : ℤ} (hτ0 : 0 ≤ τ) (hτL : τ < (L : ℤ)) :
    aperiodicCrossCorr (blockConcatSeq hL c₁ y₁) (blockConcatSeq hL c₂ y₂) τ =
      aperiodicCrossCorr y₁ y₂ τ * (∑ α : Fin p, c₁ α * star (c₂ α)) +
      aperiodicCrossCorr y₁ y₂ (τ - (L : ℤ)) *
        (∑ α : Fin (p - 1),
          c₁ ⟨α.val + 1, by omega⟩ * star (c₂ ⟨α.val, by omega⟩)) := by
  rw [aperiodicCrossCorr_eq_sum_filter]
  have hEquiv :
      ∑ pair ∈ Finset.univ.filter
          (fun pair : Fin (p * L) × Fin (p * L) ↦ (pair.1.val : ℤ) - (pair.2.val : ℤ) = τ),
        blockConcatSeq hL c₁ y₁ pair.1 * star (blockConcatSeq hL c₂ y₂ pair.2) =
      ∑ q ∈ Finset.univ.filter
          (fun q : (Fin p × Fin L) × (Fin p × Fin L) ↦
            ((q.1.1.val : ℤ) * L + q.1.2.val) - ((q.2.1.val : ℤ) * L + q.2.2.val) = τ),
        (c₁ q.1.1 * star (c₂ q.2.1)) * (y₁ q.1.2 * star (y₂ q.2.2)) := by
    let e := Equiv.prodCongr (blockIndexEquiv (p := p) hL) (blockIndexEquiv (p := p) hL)
    refine (Finset.sum_bij (fun q _ ↦ e q) (fun q hq ↦ ?_) (fun q₁ _ q₂ _ h ↦ e.injective h)
      (fun pair hpair ↦ ?_) (fun q _ ↦ ?_)).symm
    · rw [Finset.mem_filter] at hq ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      change (((q.1.1.val * L + q.1.2.val : ℕ) : ℤ) - ((q.2.1.val * L + q.2.2.val : ℕ) : ℤ)) = τ
      exact_mod_cast hq.2
    · refine ⟨e.symm pair, ?_, e.apply_symm_apply pair⟩
      rw [Finset.mem_filter] at hpair ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      have hp := hpair.2
      have h1 : (e.symm pair).1.1.val * L + (e.symm pair).1.2.val = pair.1.val :=
        congrArg Fin.val ((blockIndexEquiv (p := p) hL).apply_symm_apply pair.1)
      have h2 : (e.symm pair).2.1.val * L + (e.symm pair).2.2.val = pair.2.val :=
        congrArg Fin.val ((blockIndexEquiv (p := p) hL).apply_symm_apply pair.2)
      omega
    · change (c₁ q.1.1 * star (c₂ q.2.1)) * (y₁ q.1.2 * star (y₂ q.2.2)) =
        blockConcatSeq hL c₁ y₁ (blockIndexEquiv hL q.1) *
          star (blockConcatSeq hL c₂ y₂ (blockIndexEquiv hL q.2))
      rw [blockConcatSeq_blockIndexEquiv, blockConcatSeq_blockIndexEquiv]
      simp only [star_mul']
      ring
  rw [hEquiv]
  let S₁ := Finset.univ.filter (fun q : (Fin p × Fin L) × (Fin p × Fin L) ↦
    q.1.1 = q.2.1 ∧ (q.1.2.val : ℤ) - (q.2.2.val : ℤ) = τ)
  let S₂ := Finset.univ.filter (fun q : (Fin p × Fin L) × (Fin p × Fin L) ↦
    q.1.1.val = q.2.1.val + 1 ∧ (q.1.2.val : ℤ) - (q.2.2.val : ℤ) = τ - (L : ℤ))
  have hDisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_filter]
    intro q _ h1 h2
    have : q.1.1.val = q.2.1.val := congrArg Fin.val h1.1
    omega
  have hUnion :
      Finset.univ.filter
        (fun q : (Fin p × Fin L) × (Fin p × Fin L) ↦
          ((q.1.1.val : ℤ) * L + q.1.2.val) - ((q.2.1.val : ℤ) * L + q.2.2.val) = τ) =
      S₁ ∪ S₂ := by
    ext ⟨⟨⟨α₁, hα₁⟩, ⟨r₁, hr₁⟩⟩, ⟨⟨α₂, hα₂⟩, ⟨r₂, hr₂⟩⟩⟩
    simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff]
    constructor
    · intro h
      have hdiff : ((α₁ : ℤ) - (α₂ : ℤ)) * (L : ℤ) = τ - ((r₁ : ℤ) - (r₂ : ℤ)) := by linarith
      have hbound1 : -((L : ℤ) - 1) ≤ (r₁ : ℤ) - (r₂ : ℤ) := by omega
      have hbound2 : (r₁ : ℤ) - (r₂ : ℤ) ≤ (L : ℤ) - 1 := by omega
      have hα_ge : 0 ≤ (α₁ : ℤ) - (α₂ : ℤ) := by nlinarith
      have hα_le : (α₁ : ℤ) - (α₂ : ℤ) ≤ 1 := by nlinarith
      rcases (by omega : (α₁ : ℤ) - (α₂ : ℤ) = 0 ∨ (α₁ : ℤ) - (α₂ : ℤ) = 1) with h0 | h1
      · left; exact ⟨by omega, by nlinarith⟩
      · right; exact ⟨by omega, by nlinarith⟩
    · rintro (⟨hα, hr⟩ | ⟨hα, hr⟩)
      · subst hα
        linarith
      · subst hα
        push_cast
        linarith
  rw [hUnion, Finset.sum_union hDisj]
  congr 1
  · rw [aperiodicCrossCorr_eq_sum_filter, Finset.sum_mul]
    let P₁ := Finset.univ.filter (fun r : Fin L × Fin L ↦ (r.1.val : ℤ) - (r.2.val : ℤ) = τ)
    rw [show (∑ x ∈ P₁, y₁ x.1 * star (y₂ x.2) * ∑ α : Fin p, c₁ α * star (c₂ α)) =
        ∑ pair ∈ P₁ ×ˢ (Finset.univ : Finset (Fin p)),
          (c₁ pair.2 * star (c₂ pair.2)) * (y₁ pair.1.1 * star (y₂ pair.1.2)) by
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl (fun r _ ↦ ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun α _ ↦ by ring)]
    refine Finset.sum_bij
      (fun q _ ↦ ((q.1.2, q.2.2), q.2.1))
      (fun q hq ↦ ?_)
      (fun q₁ hq₁ q₂ hq₂ h ↦ ?_)
      (fun pair hpair ↦ ?_)
      (fun q hq ↦ ?_)
    · simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hq
      simp only [P₁, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true]
      exact hq.2
    · simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hq₁ hq₂
      rcases q₁ with ⟨⟨a₁, r₁⟩, ⟨b₁, s₁⟩⟩
      rcases q₂ with ⟨⟨a₂, r₂⟩, ⟨b₂, s₂⟩⟩
      dsimp at h hq₁ hq₂
      injection h with hr hb
      injection hr with hr1 hr2
      subst hb hr1 hr2
      rw [hq₁.1, hq₂.1]
    · simp only [P₁, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and,
        and_true] at hpair
      rcases pair with ⟨⟨r₁, r₂⟩, α⟩
      refine ⟨((α, r₁), (α, r₂)), ?_, rfl⟩
      simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hpair
    · simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hq
      rw [hq.1]
  · rw [aperiodicCrossCorr_eq_sum_filter, Finset.sum_mul]
    let P₂ := Finset.univ.filter
      (fun r : Fin L × Fin L ↦ (r.1.val : ℤ) - (r.2.val : ℤ) = τ - (L : ℤ))
    rw [show (∑ x ∈ P₂, y₁ x.1 * star (y₂ x.2) *
          ∑ α : Fin (p - 1), c₁ ⟨α.val + 1, by omega⟩ * star (c₂ ⟨α.val, by omega⟩)) =
        ∑ pair ∈ P₂ ×ˢ (Finset.univ : Finset (Fin (p - 1))),
          (c₁ ⟨pair.2.val + 1, by omega⟩ * star (c₂ ⟨pair.2.val, by omega⟩)) *
            (y₁ pair.1.1 * star (y₂ pair.1.2)) by
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl (fun r _ ↦ ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun α _ ↦ by ring)]
    refine Finset.sum_bij
      (fun q hq ↦
        have hq' : q.1.1.val = q.2.1.val + 1 := by
          simp only [S₂, Finset.mem_filter] at hq; exact hq.2.1
        ((q.1.2, q.2.2), ⟨q.2.1.val, by have := q.1.1.isLt; omega⟩))
      (fun q hq ↦ ?_)
      (fun q₁ hq₁ q₂ hq₂ h ↦ ?_)
      (fun pair hpair ↦ ?_)
      (fun q hq ↦ ?_)
    · simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hq
      simp only [P₂, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true]
      exact hq.2
    · simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hq₁ hq₂
      rcases q₁ with ⟨⟨a₁, r₁⟩, ⟨b₁, s₁⟩⟩
      rcases q₂ with ⟨⟨a₂, r₂⟩, ⟨b₂, s₂⟩⟩
      dsimp at h hq₁ hq₂
      injection h with hr hb
      injection hr with hr1 hr2
      have hb' : b₁ = b₂ := Fin.ext (Fin.mk.inj hb)
      have ha' : a₁ = a₂ := Fin.ext (by omega)
      subst hb' ha' hr1 hr2
      rfl
    · simp only [P₂, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and,
        and_true] at hpair
      rcases pair with ⟨⟨r₁, r₂⟩, α⟩
      refine ⟨((⟨α.val + 1, by omega⟩, r₁), (⟨α.val, by omega⟩, r₂)), ?_, rfl⟩
      simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hpair
    · simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hq
      have hα : (⟨q.2.1.val + 1, by have := q.1.1.isLt; omega⟩ : Fin p) = q.1.1 :=
        Fin.ext hq.1.symm
      dsimp
      rw [hα]

/-- Code of length $p L$ formed by block-concatenating each constituent sequence of a base code $C$
of length $L$ with phase weights $c : \mathrm{Fin} p \to \mathbb{C}$. -/
noncomputable def blockConcatCode {ι : Type*} {p L : ℕ} (hL : 0 < L)
    (c : Fin p → ℂ) (C : ι → Fin L → ℂ) :
    ι → Fin (p * L) → ℂ :=
  fun ν ↦ blockConcatSeq hL c (C ν)

@[simp]
lemma blockConcatCode_apply {ι : Type*} {p L : ℕ} (hL : 0 < L)
    (c : Fin p → ℂ) (C : ι → Fin L → ℂ) (ν : ι) :
    blockConcatCode hL c C ν = blockConcatSeq hL c (C ν) := by
  rw [blockConcatCode]

/-- Code ACCF at shift $\tau = 0$ for block-concatenated codes (Equations (17) and (23)). -/
theorem codeCrossCorr_blockConcatCode_zero {ι : Type*} [Fintype ι] {p L : ℕ} (hL : 0 < L)
    (c₁ c₂ : Fin p → ℂ) (C₁ C₂ : ι → Fin L → ℂ) :
    codeCrossCorr (blockConcatCode hL c₁ C₁) (blockConcatCode hL c₂ C₂) 0 =
      codeCrossCorr C₁ C₂ 0 * ∑ α : Fin p, c₁ α * star (c₂ α) := by
  simp only [codeCrossCorr, blockConcatCode, aperiodicCrossCorr_blockConcatSeq_zero,
    Finset.sum_mul]

/-- Code ACCF for $0 \le \tau < L$ for block-concatenated codes (Equations (18) and (26)). -/
theorem codeCrossCorr_blockConcatCode_nonneg {ι : Type*} [Fintype ι] {p L : ℕ} (hL : 0 < L)
    (c₁ c₂ : Fin p → ℂ) (C₁ C₂ : ι → Fin L → ℂ) {τ : ℤ} (hτ0 : 0 ≤ τ) (hτL : τ < (L : ℤ)) :
    codeCrossCorr (blockConcatCode hL c₁ C₁) (blockConcatCode hL c₂ C₂) τ =
      codeCrossCorr C₁ C₂ τ * (∑ α : Fin p, c₁ α * star (c₂ α)) +
      codeCrossCorr C₁ C₂ (τ - (L : ℤ)) *
        (∑ α : Fin (p - 1),
          c₁ ⟨α.val + 1, by omega⟩ * star (c₂ ⟨α.val, by omega⟩)) := by
  simp only [codeCrossCorr, blockConcatCode,
    aperiodicCrossCorr_blockConcatSeq_nonneg hL c₁ c₂ _ _ hτ0 hτL,
    Finset.sum_add_distrib, Finset.sum_mul]

/-- If two base codes $C_1, C_2$ of length $L$ have zero code ACCF at all non-zero shifts
$0 < |\sigma| < L$, then any block concatenations of $C_1$ and $C_2$ also have zero code ACCF at all
non-zero shifts $0 < |\tau| < L$ (Equations (20) and (26)). -/
theorem codeCrossCorr_blockConcatCode_eq_zero_of_ne_zero {ι : Type*} [Fintype ι] {p L : ℕ}
    (hL : 0 < L) (c₁ c₂ : Fin p → ℂ) (C₁ C₂ : ι → Fin L → ℂ)
    (hC : ∀ σ : ℤ, 0 < |σ| → |σ| < (L : ℤ) → codeCrossCorr C₁ C₂ σ = 0)
    {τ : ℤ} (hτ0 : 0 < |τ|) (hτL : |τ| < (L : ℤ)) :
    codeCrossCorr (blockConcatCode hL c₁ C₁) (blockConcatCode hL c₂ C₂) τ = 0 := by
  have hbounds := abs_lt.mp hτL
  rcases lt_trichotomy τ 0 with hneg | rfl | hpos
  · rw [show τ = -(-τ) by ring, codeCrossCorr_neg]
    have hpos' : 0 ≤ -τ := by omega
    have hlt' : -τ < (L : ℤ) := by omega
    rw [codeCrossCorr_blockConcatCode_nonneg hL c₂ c₁ C₂ C₁ hpos' hlt']
    have hC₁ : codeCrossCorr C₂ C₁ (-τ) = 0 := by
      rw [codeCrossCorr_neg, hC τ hτ0 hτL, star_zero]
    have hC₂ : codeCrossCorr C₂ C₁ (-τ - (L : ℤ)) = 0 := by
      have : -τ - (L : ℤ) = -(τ + (L : ℤ)) := by ring
      rw [this, codeCrossCorr_neg, hC (τ + L) (by rw [abs_of_pos (by omega)]; omega)
        (by rw [abs_of_pos (by omega)]; omega), star_zero]
    rw [hC₁, hC₂]
    simp
  · simp at hτ0
  · rw [codeCrossCorr_blockConcatCode_nonneg hL c₁ c₂ C₁ C₂ (le_of_lt hpos) hbounds.2]
    have hC₁ : codeCrossCorr C₁ C₂ τ = 0 := hC τ hτ0 hτL
    have hC₂ : codeCrossCorr C₁ C₂ (τ - (L : ℤ)) = 0 :=
      hC (τ - L) (by rw [abs_of_neg (by omega)]; omega) (by rw [abs_of_neg (by omega)]; omega)
    rw [hC₁, hC₂]
    simp

/-- Negative-shift ($-L < \tau < 0$) aperiodic cross-correlation of two block-concatenated
sequences decomposes into an intra-block term at shift $\tau$ and an inter-block term at shift
$\tau + L$ with swapped inter-block phase indices. -/
theorem aperiodicCrossCorr_blockConcatSeq_neg {p L : ℕ} (hL : 0 < L)
    (c₁ c₂ : Fin p → ℂ) (y₁ y₂ : Fin L → ℂ) {τ : ℤ} (hτL : -(L : ℤ) < τ) (hτ0 : τ < 0) :
    aperiodicCrossCorr (blockConcatSeq hL c₁ y₁) (blockConcatSeq hL c₂ y₂) τ =
      aperiodicCrossCorr y₁ y₂ τ * (∑ α : Fin p, c₁ α * star (c₂ α)) +
      aperiodicCrossCorr y₁ y₂ (τ + (L : ℤ)) *
        (∑ α : Fin (p - 1),
          c₁ ⟨α.val, by omega⟩ * star (c₂ ⟨α.val + 1, by omega⟩)) := by
  have hpos : 0 ≤ -τ := by omega
  have hlt : -τ < (L : ℤ) := by omega
  rw [show τ = -(-τ) by ring, aperiodicCrossCorr_neg,
    aperiodicCrossCorr_blockConcatSeq_nonneg hL c₂ c₁ y₂ y₁ hpos hlt]
  simp only [star_add, star_mul', star_sum, star_star]
  have h1 : star (aperiodicCrossCorr y₂ y₁ (-τ)) = aperiodicCrossCorr y₁ y₂ τ := by
    rw [← aperiodicCrossCorr_neg, neg_neg]
  have h2 : star (aperiodicCrossCorr y₂ y₁ (-τ - (L : ℤ))) =
      aperiodicCrossCorr y₁ y₂ (τ + (L : ℤ)) := by
    rw [← aperiodicCrossCorr_neg]
    ring_nf
  have hs1 : (∑ α : Fin p, star (c₂ α) * c₁ α) = ∑ α : Fin p, c₁ α * star (c₂ α) :=
    Finset.sum_congr rfl (fun α _ ↦ mul_comm _ _)
  have hs2 :
      (∑ α : Fin (p - 1), star (c₂ ⟨α.val + 1, by omega⟩) * c₁ ⟨α.val, by omega⟩) =
        ∑ α : Fin (p - 1), c₁ ⟨α.val, by omega⟩ * star (c₂ ⟨α.val + 1, by omega⟩) :=
    Finset.sum_congr rfl (fun α _ ↦ mul_comm _ _)
  rw [h1, h2, hs1, hs2, neg_neg]

/-- Two-sided ($|\tau| < L$) aperiodic cross-correlation decomposition for two block-concatenated
sequences. -/
theorem aperiodicCrossCorr_blockConcatSeq_abs_lt {p L : ℕ} (hL : 0 < L)
    (c₁ c₂ : Fin p → ℂ) (y₁ y₂ : Fin L → ℂ) {τ : ℤ} (hτ : |τ| < (L : ℤ)) :
    aperiodicCrossCorr (blockConcatSeq hL c₁ y₁) (blockConcatSeq hL c₂ y₂) τ =
      aperiodicCrossCorr y₁ y₂ τ * (∑ α : Fin p, c₁ α * star (c₂ α)) +
      if 0 ≤ τ then
        aperiodicCrossCorr y₁ y₂ (τ - (L : ℤ)) *
          (∑ α : Fin (p - 1),
            c₁ ⟨α.val + 1, by omega⟩ * star (c₂ ⟨α.val, by omega⟩))
      else
        aperiodicCrossCorr y₁ y₂ (τ + (L : ℤ)) *
          (∑ α : Fin (p - 1),
            c₁ ⟨α.val, by omega⟩ * star (c₂ ⟨α.val + 1, by omega⟩)) := by
  have hbounds := abs_lt.mp hτ
  split_ifs with hτ0
  · exact aperiodicCrossCorr_blockConcatSeq_nonneg hL c₁ c₂ y₁ y₂ hτ0 hbounds.2
  · exact aperiodicCrossCorr_blockConcatSeq_neg hL c₁ c₂ y₁ y₂ hbounds.1 (not_le.mp hτ0)

/-- Code ACCF for $-L < \tau < 0$ for block-concatenated codes. -/
theorem codeCrossCorr_blockConcatCode_neg {ι : Type*} [Fintype ι] {p L : ℕ} (hL : 0 < L)
    (c₁ c₂ : Fin p → ℂ) (C₁ C₂ : ι → Fin L → ℂ) {τ : ℤ} (hτL : -(L : ℤ) < τ) (hτ0 : τ < 0) :
    codeCrossCorr (blockConcatCode hL c₁ C₁) (blockConcatCode hL c₂ C₂) τ =
      codeCrossCorr C₁ C₂ τ * (∑ α : Fin p, c₁ α * star (c₂ α)) +
      codeCrossCorr C₁ C₂ (τ + (L : ℤ)) *
        (∑ α : Fin (p - 1),
          c₁ ⟨α.val, by omega⟩ * star (c₂ ⟨α.val + 1, by omega⟩)) := by
  simp only [codeCrossCorr, blockConcatCode,
    aperiodicCrossCorr_blockConcatSeq_neg hL c₁ c₂ _ _ hτL hτ0,
    Finset.sum_add_distrib, Finset.sum_mul]

/-- Two-sided code ACCF for $|\tau| < L$ for block-concatenated codes (Equation (18) for all
$|\tau| < L$). -/
theorem codeCrossCorr_blockConcatCode_abs_lt {ι : Type*} [Fintype ι] {p L : ℕ} (hL : 0 < L)
    (c₁ c₂ : Fin p → ℂ) (C₁ C₂ : ι → Fin L → ℂ) {τ : ℤ} (hτ : |τ| < (L : ℤ)) :
    codeCrossCorr (blockConcatCode hL c₁ C₁) (blockConcatCode hL c₂ C₂) τ =
      codeCrossCorr C₁ C₂ τ * (∑ α : Fin p, c₁ α * star (c₂ α)) +
      if 0 ≤ τ then
        codeCrossCorr C₁ C₂ (τ - (L : ℤ)) *
          (∑ α : Fin (p - 1),
            c₁ ⟨α.val + 1, by omega⟩ * star (c₂ ⟨α.val, by omega⟩))
      else
        codeCrossCorr C₁ C₂ (τ + (L : ℤ)) *
          (∑ α : Fin (p - 1),
            c₁ ⟨α.val, by omega⟩ * star (c₂ ⟨α.val + 1, by omega⟩)) := by
  have hbounds := abs_lt.mp hτ
  split_ifs with hτ0
  · exact codeCrossCorr_blockConcatCode_nonneg hL c₁ c₂ C₁ C₂ hτ0 hbounds.2
  · exact codeCrossCorr_blockConcatCode_neg hL c₁ c₂ C₁ C₂ hbounds.1 (not_le.mp hτ0)

end Papers.arxiv_2104_10062
