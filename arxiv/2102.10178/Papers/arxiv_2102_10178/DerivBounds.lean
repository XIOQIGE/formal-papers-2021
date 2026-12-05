module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arka Adhikari, Christian Brennecke, Per von
   Soosten, Horng-Tzer Yau, "Dynamical Approach to the TAP Equations for the
   Sherrington–Kirkpatrick Model", arXiv:2102.10178, https://arxiv.org/abs/2102.10178, DOI:
   https://doi.org/10.1007/s10955-021-02773-7. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_10178.Derivatives
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# Uniform Single-Bond Derivative Bounds for SK Observables

Uniform-in-$N$ bounds on first and second single-bond derivatives $\partial_{ik}$ and
$\partial_{ik}^2$ of Sherrington–Kirkpatrick (SK) Gibbs expectations, magnetizations, and two-point
correlations, including the product-difference second-derivative estimate for
$\partial_{ik}^2 m_{kj}$ used in deriving the TAP equations for two-point correlations.

## Main declarations

- **General `skExpect`, `skMag`, and `skTwoPt` bond-derivative bounds**:
  `Papers.arxiv_2102_10178.abs_deriv_skExpect_bondUpdate_le`,
  `Papers.arxiv_2102_10178.abs_deriv_deriv_skExpect_bondUpdate_le`,
  `Papers.arxiv_2102_10178.abs_deriv_skMag_bondUpdate_le`,
  `Papers.arxiv_2102_10178.abs_deriv_deriv_skMag_bondUpdate_le`,
  `Papers.arxiv_2102_10178.abs_deriv_skTwoPt_bondUpdate_le`,
  `Papers.arxiv_2102_10178.abs_deriv_deriv_skTwoPt_bondUpdate_le`.
- **Two-point off-diagonal second-derivative estimate**:
  `Papers.arxiv_2102_10178.abs_deriv_deriv_skTwoPt_bondUpdate_of_ne_pair_le`.

## Source correspondence

In `main.tex`:
- Section 5 (`sec:TAP`, `lm:hTAP1` / `cor:main`): uniform bounds on single-bond first and second
  derivatives of $m_a^{[A, B]}$ and $m_{ab}^{[A, B]}$, and
  `abs_deriv_deriv_skTwoPt_bondUpdate_of_ne_pair_le` controlling $\partial_{ik}^2 m_{kj}$
  (`eq:TAPpf2` differentiated) in terms of $|m_{ij}| + |m_{jk}| + |m_{ijk}| + |\delta_j m_k^{[j]}|$.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2102_10178

open ProbabilityTheory Finset

section UniformBondDerivativeBounds

private lemma skReducedHam_bondUpdate_self {N : ℕ} (g : Fin N → Fin N → ℝ) (h : ℝ)
    (A B : Finset (Fin N)) (i : Fin N) (y : ℝ) (σ : Fin N → Bool) :
    skReducedHam (skBondUpdate g i i y) h A B σ =
      skReducedHam (skBondUpdate g i i 0) h A B σ := by
  simp only [skReducedHam_def, skBondUpdate_def]
  congr 1
  · refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    by_cases hc : a < b ∧ a ∉ A ∪ B ∧ b ∉ A ∪ B
    · have hneq : ¬((a = i ∧ b = i) ∨ (a = i ∧ b = i)) := fun h0 ↦ by
        rcases h0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact lt_irrefl _ hc.1
      rw [ite_eq_left hc, ite_eq_left hc, ite_eq_right hneq, ite_eq_right hneq]
    · rw [ite_eq_right hc, ite_eq_right hc]
  · refine Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases ha : a ∉ A ∪ B
    · rw [ite_eq_left ha, ite_eq_left ha]
      congr 2
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have haj : a ≠ j := fun he ↦ ha (mem_union_left B (he ▸ hj))
      have hneq : ¬((a = i ∧ j = i) ∨ (a = i ∧ j = i)) := fun h0 ↦ by
        rcases h0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact haj rfl
      rw [ite_eq_right hneq, ite_eq_right hneq]
    · rw [ite_eq_right ha, ite_eq_right ha]

private lemma skExpect_bondUpdate_self {N : ℕ} (g : Fin N → Fin N → ℝ) (h : ℝ)
    (A B : Finset (Fin N)) (i : Fin N) (τ : Fin N → Bool) (f : (Fin N → Bool) → ℝ) (y : ℝ) :
    skExpect (skBondUpdate g i i y) h A B τ f =
      skExpect (skBondUpdate g i i 0) h A B τ f := by
  simp only [skExpect_def, skPartition_def, skWeight_def, skReducedHam_bondUpdate_self]

private lemma skExpect_bondUpdate_inactive {N : ℕ} (g : Fin N → Fin N → ℝ) (h : ℝ)
    {A B : Finset (Fin N)} {i k : Fin N}
    (hnot : ¬(i ≠ k ∧ ((i ∉ A ∪ B ∧ k ∉ A ∪ B) ∨
      (i ∈ A ∧ k ∉ A ∪ B) ∨ (k ∈ A ∧ i ∉ A ∪ B))))
    (τ : Fin N → Bool) (f : (Fin N → Bool) → ℝ) (y : ℝ) :
    skExpect (skBondUpdate g i k y) h A B τ f =
      skExpect (skBondUpdate g i k 0) h A B τ f := by
  classical
  by_cases hik : i = k
  · subst hik; exact skExpect_bondUpdate_self g h A B i τ f y
  · have h0 : ¬((i ∉ A ∪ B ∧ k ∉ A ∪ B) ∨
        (i ∈ A ∧ k ∉ A ∪ B) ∨ (k ∈ A ∧ i ∉ A ∪ B)) := fun hc ↦ hnot ⟨hik, hc⟩
    by_cases hB : i ∈ B \ A ∨ k ∈ B \ A
    · exact skExpect_bondUpdate_of_mem_right g h hik hB τ f y
    · push Not at hB
      have hiA : i ∈ A := by
        by_contra hiA
        have hiAB : i ∉ A ∪ B := fun hm ↦ by
          rcases mem_union.mp hm with hm | hm
          · exact hiA hm
          · exact hB.1 (mem_sdiff.mpr ⟨hm, hiA⟩)
        by_cases hkA : k ∈ A
        · exact h0 (Or.inr (Or.inr ⟨hkA, hiAB⟩))
        · have hkAB : k ∉ A ∪ B := fun hm ↦ by
            rcases mem_union.mp hm with hm | hm
            · exact hkA hm
            · exact hB.2 (mem_sdiff.mpr ⟨hm, hkA⟩)
          exact h0 (Or.inl ⟨hiAB, hkAB⟩)
      have hkA : k ∈ A := by
        by_contra hkA
        have hkAB : k ∉ A ∪ B := fun hm ↦ by
          rcases mem_union.mp hm with hm | hm
          · exact hkA hm
          · exact hB.2 (mem_sdiff.mpr ⟨hm, hkA⟩)
        exact h0 (Or.inr (Or.inl ⟨hiA, hkAB⟩))
      exact skExpect_bondUpdate_of_mem_left g h hik hiA hkA τ f y

/-- Uniform single-bond first-derivative bound for `skExpect`:
if $|f(\sigma)| \le M$ then $|\partial_{ik} \langle f \rangle^{[A, B]}| \le 2 M$. -/
theorem abs_deriv_skExpect_bondUpdate_le {N : ℕ} (g : Fin N → Fin N → ℝ) (h : ℝ)
    (A B : Finset (Fin N)) (i k : Fin N) (τ : Fin N → Bool)
    {f : (Fin N → Bool) → ℝ} {M : ℝ} (hM : 0 ≤ M) (hf : ∀ σ, |f σ| ≤ M) (y : ℝ) :
    |deriv (fun y' ↦ skExpect (skBondUpdate g i k y') h A B τ f) y| ≤ 2 * M := by
  by_cases hact : i ≠ k ∧ ((i ∉ A ∪ B ∧ k ∉ A ∪ B) ∨
      (i ∈ A ∧ k ∉ A ∪ B) ∨ (k ∈ A ∧ i ∉ A ∪ B))
  · rw [(hasDerivAt_skExpect_bondUpdate_active g h hact.1 hact.2 τ f y).deriv]
    have h1 : |skExpect (skBondUpdate g i k y) h A B τ
        (fun σ ↦ f σ * isingSpin (σ i) * isingSpin (σ k))| ≤ M :=
      abs_skExpect_le _ h A B τ fun σ _ ↦ by
        rw [abs_mul, abs_mul, abs_isingSpin, abs_isingSpin, mul_one, mul_one]; exact hf σ
    have h2 : |skExpect (skBondUpdate g i k y) h A B τ f| ≤ M :=
      abs_skExpect_le _ h A B τ fun σ _ ↦ hf σ
    have h3 : |skExpect (skBondUpdate g i k y) h A B τ
        (fun σ ↦ isingSpin (σ i) * isingSpin (σ k))| ≤ 1 :=
      abs_skExpect_le _ h A B τ fun σ _ ↦ by
        rw [abs_mul, abs_isingSpin, abs_isingSpin, mul_one]
    have hprod : |skExpect (skBondUpdate g i k y) h A B τ f *
        skExpect (skBondUpdate g i k y) h A B τ
          (fun σ ↦ isingSpin (σ i) * isingSpin (σ k))| ≤ M * 1 := by
      rw [abs_mul]
      exact mul_le_mul h2 h3 (abs_nonneg _) hM
    linarith [abs_sub (skExpect (skBondUpdate g i k y) h A B τ
        (fun σ ↦ f σ * isingSpin (σ i) * isingSpin (σ k)))
      (skExpect (skBondUpdate g i k y) h A B τ f *
        skExpect (skBondUpdate g i k y) h A B τ
          (fun σ ↦ isingSpin (σ i) * isingSpin (σ k)))]
  · have hconst : (fun y' ↦ skExpect (skBondUpdate g i k y') h A B τ f) =
        fun _ ↦ skExpect (skBondUpdate g i k 0) h A B τ f :=
      funext fun y' ↦ skExpect_bondUpdate_inactive g h hact τ f y'
    simp only [hconst, deriv_const', abs_zero]
    positivity

/-- Uniform single-bond second-derivative bound for `skExpect`:
if $|f(\sigma)| \le M$ then $|\partial_{ik}^2 \langle f \rangle^{[A, B]}| \le 6 M$. -/
theorem abs_deriv_deriv_skExpect_bondUpdate_le {N : ℕ} (g : Fin N → Fin N → ℝ) (h : ℝ)
    (A B : Finset (Fin N)) (i k : Fin N) (τ : Fin N → Bool)
    {f : (Fin N → Bool) → ℝ} {M : ℝ} (hM : 0 ≤ M) (hf : ∀ σ, |f σ| ≤ M) (y : ℝ) :
    |deriv (deriv (fun y' ↦ skExpect (skBondUpdate g i k y') h A B τ f)) y| ≤ 6 * M := by
  by_cases hact : i ≠ k ∧ ((i ∉ A ∪ B ∧ k ∉ A ∪ B) ∨
      (i ∈ A ∧ k ∉ A ∪ B) ∨ (k ∈ A ∧ i ∉ A ∪ B))
  · let u₁ : ℝ → ℝ := fun y' ↦ skExpect (skBondUpdate g i k y') h A B τ
      (fun σ ↦ f σ * isingSpin (σ i) * isingSpin (σ k))
    let u₂ : ℝ → ℝ := fun y' ↦ skExpect (skBondUpdate g i k y') h A B τ f
    let u₃ : ℝ → ℝ := fun y' ↦ skExpect (skBondUpdate g i k y') h A B τ
      (fun σ ↦ isingSpin (σ i) * isingSpin (σ k))
    have hcd₁ : ContDiff ℝ 1 u₁ := (contDiff_skExpect h A B τ _).comp (contDiff_skBondUpdate g i k)
    have hcd₂ : ContDiff ℝ 1 u₂ := (contDiff_skExpect h A B τ _).comp (contDiff_skBondUpdate g i k)
    have hcd₃ : ContDiff ℝ 1 u₃ := (contDiff_skExpect h A B τ _).comp (contDiff_skBondUpdate g i k)
    have hd₁ : HasDerivAt u₁ (deriv u₁ y) y := (hcd₁.differentiable one_ne_zero y).hasDerivAt
    have hd₂ : HasDerivAt u₂ (deriv u₂ y) y := (hcd₂.differentiable one_ne_zero y).hasDerivAt
    have hd₃ : HasDerivAt u₃ (deriv u₃ y) y := (hcd₃.differentiable one_ne_zero y).hasDerivAt
    have hglobal : ∀ y',
        HasDerivAt (fun z ↦ skExpect (skBondUpdate g i k z) h A B τ f)
          (u₁ y' - u₂ y' * u₃ y') y' :=
      fun y' ↦ hasDerivAt_skExpect_bondUpdate_active g h hact.1 hact.2 τ f y'
    have hdd : HasDerivAt (fun y' ↦ u₁ y' - u₂ y' * u₃ y')
        (deriv u₁ y - (deriv u₂ y * u₃ y + u₂ y * deriv u₃ y)) y :=
      hd₁.sub (hd₂.mul hd₃)
    rw [deriv_deriv_of_hasDerivAt_global hglobal hdd]
    have hb1 : |deriv u₁ y| ≤ 2 * M :=
      abs_deriv_skExpect_bondUpdate_le g h A B i k τ hM (fun σ ↦ by
        rw [abs_mul, abs_mul, abs_isingSpin, abs_isingSpin, mul_one, mul_one]; exact hf σ) y
    have hb2 : |deriv u₂ y| ≤ 2 * M :=
      abs_deriv_skExpect_bondUpdate_le g h A B i k τ hM hf y
    have hb3 : |deriv u₃ y| ≤ 2 * 1 :=
      abs_deriv_skExpect_bondUpdate_le g h A B i k τ zero_le_one (fun σ ↦ by
        rw [abs_mul, abs_isingSpin, abs_isingSpin, mul_one]) y
    have hbu2 : |u₂ y| ≤ M := abs_skExpect_le _ h A B τ fun σ _ ↦ hf σ
    have hbu3 : |u₃ y| ≤ 1 := abs_skExpect_le _ h A B τ fun σ _ ↦ by
      rw [abs_mul, abs_isingSpin, abs_isingSpin, mul_one]
    have htr1 : |deriv u₂ y * u₃ y| ≤ 2 * M * 1 := by
      rw [abs_mul]; exact mul_le_mul hb2 hbu3 (abs_nonneg _) (by positivity)
    have htr2 : |u₂ y * deriv u₃ y| ≤ M * 2 := by
      rw [abs_mul]; exact mul_le_mul hbu2 (by linarith) (abs_nonneg _) hM
    have hsum : |deriv u₂ y * u₃ y + u₂ y * deriv u₃ y| ≤ 4 * M := by
      linarith [abs_add_le (deriv u₂ y * u₃ y) (u₂ y * deriv u₃ y)]
    linarith [abs_sub (deriv u₁ y) (deriv u₂ y * u₃ y + u₂ y * deriv u₃ y)]
  · have hconst : (fun y' ↦ skExpect (skBondUpdate g i k y') h A B τ f) =
        fun _ ↦ skExpect (skBondUpdate g i k 0) h A B τ f :=
      funext fun y' ↦ skExpect_bondUpdate_inactive g h hact τ f y'
    simp only [hconst, deriv_const', abs_zero]
    positivity

/-- Uniform bound $|\partial_{ik} m_a^{[A, B]}| \le 2$ for every site `a` and bond `(i, k)`. -/
theorem abs_deriv_skMag_bondUpdate_le {N : ℕ} (g : Fin N → Fin N → ℝ) (h : ℝ)
    (A B : Finset (Fin N)) (i k : Fin N) (τ : Fin N → Bool) (a : Fin N) (y : ℝ) :
    |deriv (fun y' ↦ skMag (skBondUpdate g i k y') h A B τ a) y| ≤ 2 := by
  simp_rw [funext fun y' ↦ skMag_def (skBondUpdate g i k y') h A B τ a]
  simpa using abs_deriv_skExpect_bondUpdate_le g h A B i k τ zero_le_one
    (fun σ ↦ (abs_isingSpin (σ a)).le) y

/-- Uniform bound $|\partial_{ik}^2 m_a^{[A, B]}| \le 6$ for every site `a` and bond `(i, k)`. -/
theorem abs_deriv_deriv_skMag_bondUpdate_le {N : ℕ} (g : Fin N → Fin N → ℝ) (h : ℝ)
    (A B : Finset (Fin N)) (i k : Fin N) (τ : Fin N → Bool) (a : Fin N) (y : ℝ) :
    |deriv (deriv (fun y' ↦ skMag (skBondUpdate g i k y') h A B τ a)) y| ≤ 6 := by
  simp_rw [funext fun y' ↦ skMag_def (skBondUpdate g i k y') h A B τ a]
  simpa using abs_deriv_deriv_skExpect_bondUpdate_le g h A B i k τ zero_le_one
    (fun σ ↦ (abs_isingSpin (σ a)).le) y

private lemma deriv_sub_of_contDiff {u v : ℝ → ℝ} (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (y : ℝ) :
    deriv (fun y' ↦ u y' - v y') y = deriv u y - deriv v y :=
  ((hu.differentiable one_ne_zero y).hasDerivAt.sub
    (hv.differentiable one_ne_zero y).hasDerivAt).deriv

private lemma deriv_deriv_sub_of_contDiff {u v : ℝ → ℝ} (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (y : ℝ) :
    deriv (deriv (fun y' ↦ u y' - v y')) y = deriv (deriv u) y - deriv (deriv v) y := by
  have hu₁ : ContDiff ℝ 1 (deriv u) := hu.deriv' (n := 1)
  have hv₁ : ContDiff ℝ 1 (deriv v) := hv.deriv' (n := 1)
  have h1 : ∀ y', HasDerivAt (fun z ↦ u z - v z) (deriv u y' - deriv v y') y' := fun y' ↦
    (hu.differentiable two_ne_zero y').hasDerivAt.sub
      (hv.differentiable two_ne_zero y').hasDerivAt
  have h2 : HasDerivAt (fun y' ↦ deriv u y' - deriv v y')
      (deriv (deriv u) y - deriv (deriv v) y) y :=
    (hu₁.differentiable one_ne_zero y).hasDerivAt.sub
      (hv₁.differentiable one_ne_zero y).hasDerivAt
  exact deriv_deriv_of_hasDerivAt_global h1 h2

private lemma deriv_mul_of_contDiff {u v : ℝ → ℝ} (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (y : ℝ) :
    deriv (fun y' ↦ u y' * v y') y = deriv u y * v y + u y * deriv v y :=
  ((hu.differentiable one_ne_zero y).hasDerivAt.mul
    (hv.differentiable one_ne_zero y).hasDerivAt).deriv

/-- Second derivative product rule for $C^2$ real functions of one variable. -/
theorem deriv_deriv_mul_of_contDiff {u v : ℝ → ℝ} (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (y : ℝ) :
    deriv (deriv (fun y' ↦ u y' * v y')) y =
      deriv (deriv u) y * v y + 2 * deriv u y * deriv v y + u y * deriv (deriv v) y := by
  have hu₁ : ContDiff ℝ 1 (deriv u) := hu.deriv' (n := 1)
  have hv₁ : ContDiff ℝ 1 (deriv v) := hv.deriv' (n := 1)
  have h1 : ∀ y', HasDerivAt (fun z ↦ u z * v z) (deriv u y' * v y' + u y' * deriv v y') y' :=
    fun y' ↦ (hu.differentiable two_ne_zero y').hasDerivAt.mul
      (hv.differentiable two_ne_zero y').hasDerivAt
  have hdu : HasDerivAt u (deriv u y) y := (hu.differentiable two_ne_zero y).hasDerivAt
  have hdv : HasDerivAt v (deriv v y) y := (hv.differentiable two_ne_zero y).hasDerivAt
  have hddu : HasDerivAt (deriv u) (deriv (deriv u) y) y :=
    (hu₁.differentiable one_ne_zero y).hasDerivAt
  have hddv : HasDerivAt (deriv v) (deriv (deriv v) y) y :=
    (hv₁.differentiable one_ne_zero y).hasDerivAt
  have h2 : HasDerivAt (fun y' ↦ deriv u y' * v y' + u y' * deriv v y')
      (deriv (deriv u) y * v y + 2 * deriv u y * deriv v y + u y * deriv (deriv v) y) y := by
    refine ((hddu.mul hdv).add (hdu.mul hddv)).congr_deriv ?_
    ring
  exact deriv_deriv_of_hasDerivAt_global h1 h2

/-- Uniform bound $|\partial_{ik} m_{ab}^{[A, B]}| \le 6$ for any sites `a, b` and bond `(i, k)`. -/
theorem abs_deriv_skTwoPt_bondUpdate_le {N : ℕ} (g : Fin N → Fin N → ℝ) (h : ℝ)
    (A B : Finset (Fin N)) (i k : Fin N) (τ : Fin N → Bool) (a b : Fin N) (y : ℝ) :
    |deriv (fun y' ↦ skTwoPt (skBondUpdate g i k y') h A B τ a b) y| ≤ 6 := by
  let u : ℝ → ℝ := fun y' ↦
    skExpect (skBondUpdate g i k y') h A B τ (fun σ ↦ isingSpin (σ a) * isingSpin (σ b))
  let v₁ : ℝ → ℝ := fun y' ↦ skMag (skBondUpdate g i k y') h A B τ a
  let v₂ : ℝ → ℝ := fun y' ↦ skMag (skBondUpdate g i k y') h A B τ b
  have hcu : ContDiff ℝ 1 u := (contDiff_skExpect h A B τ _).comp (contDiff_skBondUpdate g i k)
  have hcv₁ : ContDiff ℝ 1 v₁ := (contDiff_skMag h A B τ a).comp (contDiff_skBondUpdate g i k)
  have hcv₂ : ContDiff ℝ 1 v₂ := (contDiff_skMag h A B τ b).comp (contDiff_skBondUpdate g i k)
  have hsub : (fun y' ↦ skTwoPt (skBondUpdate g i k y') h A B τ a b) =
      fun y' ↦ u y' - v₁ y' * v₂ y' :=
    funext fun y' ↦ skTwoPt_def _ h A B τ a b
  rw [hsub, deriv_sub_of_contDiff hcu (hcv₁.mul hcv₂) y, deriv_mul_of_contDiff hcv₁ hcv₂ y]
  have hdu : |deriv u y| ≤ 2 := by
    have hf : ∀ σ : Fin N → Bool, |isingSpin (σ a) * isingSpin (σ b)| ≤ 1 := fun σ ↦ by
      rw [abs_mul, abs_isingSpin, abs_isingSpin, mul_one]
    simpa using abs_deriv_skExpect_bondUpdate_le g h A B i k τ zero_le_one hf y
  have hdv₁ : |deriv v₁ y| ≤ 2 := abs_deriv_skMag_bondUpdate_le g h A B i k τ a y
  have hdv₂ : |deriv v₂ y| ≤ 2 := abs_deriv_skMag_bondUpdate_le g h A B i k τ b y
  have hv₁ : |v₁ y| ≤ 1 := abs_skMag_le_one _ h A B τ a
  have hv₂ : |v₂ y| ≤ 1 := abs_skMag_le_one _ h A B τ b
  have hm1 : |deriv v₁ y * v₂ y| ≤ 2 * 1 := by
    rw [abs_mul]; exact mul_le_mul hdv₁ hv₂ (abs_nonneg _) zero_le_two
  have hm2 : |v₁ y * deriv v₂ y| ≤ 1 * 2 := by
    rw [abs_mul]; exact mul_le_mul hv₁ hdv₂ (abs_nonneg _) zero_le_one
  have hm12 : |deriv v₁ y * v₂ y + v₁ y * deriv v₂ y| ≤ 4 := by
    linarith [abs_add_le (deriv v₁ y * v₂ y) (v₁ y * deriv v₂ y)]
  linarith [abs_sub (deriv u y) (deriv v₁ y * v₂ y + v₁ y * deriv v₂ y)]

/-- Uniform bound $|\partial_{ik}^2 m_{ab}^{[A, B]}| \le 26$ for any sites `a, b` and bond
`(i, k)`. -/
theorem abs_deriv_deriv_skTwoPt_bondUpdate_le {N : ℕ} (g : Fin N → Fin N → ℝ) (h : ℝ)
    (A B : Finset (Fin N)) (i k : Fin N) (τ : Fin N → Bool) (a b : Fin N) (y : ℝ) :
    |deriv (deriv (fun y' ↦ skTwoPt (skBondUpdate g i k y') h A B τ a b)) y| ≤ 26 := by
  let u : ℝ → ℝ := fun y' ↦
    skExpect (skBondUpdate g i k y') h A B τ (fun σ ↦ isingSpin (σ a) * isingSpin (σ b))
  let v₁ : ℝ → ℝ := fun y' ↦ skMag (skBondUpdate g i k y') h A B τ a
  let v₂ : ℝ → ℝ := fun y' ↦ skMag (skBondUpdate g i k y') h A B τ b
  have hcu : ContDiff ℝ 2 u := (contDiff_skExpect h A B τ _).comp (contDiff_skBondUpdate g i k)
  have hcv₁ : ContDiff ℝ 2 v₁ := (contDiff_skMag h A B τ a).comp (contDiff_skBondUpdate g i k)
  have hcv₂ : ContDiff ℝ 2 v₂ := (contDiff_skMag h A B τ b).comp (contDiff_skBondUpdate g i k)
  have hsub : (fun y' ↦ skTwoPt (skBondUpdate g i k y') h A B τ a b) =
      fun y' ↦ u y' - v₁ y' * v₂ y' :=
    funext fun y' ↦ skTwoPt_def _ h A B τ a b
  rw [hsub, deriv_deriv_sub_of_contDiff hcu (hcv₁.mul hcv₂) y,
    deriv_deriv_mul_of_contDiff hcv₁ hcv₂ y]
  have hddu : |deriv (deriv u) y| ≤ 6 := by
    have hf : ∀ σ : Fin N → Bool, |isingSpin (σ a) * isingSpin (σ b)| ≤ 1 := fun σ ↦ by
      rw [abs_mul, abs_isingSpin, abs_isingSpin, mul_one]
    simpa using abs_deriv_deriv_skExpect_bondUpdate_le g h A B i k τ zero_le_one hf y
  have hdv₁ : |deriv v₁ y| ≤ 2 := abs_deriv_skMag_bondUpdate_le g h A B i k τ a y
  have hdv₂ : |deriv v₂ y| ≤ 2 := abs_deriv_skMag_bondUpdate_le g h A B i k τ b y
  have hddv₁ : |deriv (deriv v₁) y| ≤ 6 := abs_deriv_deriv_skMag_bondUpdate_le g h A B i k τ a y
  have hddv₂ : |deriv (deriv v₂) y| ≤ 6 := abs_deriv_deriv_skMag_bondUpdate_le g h A B i k τ b y
  have hv₁ : |v₁ y| ≤ 1 := abs_skMag_le_one _ h A B τ a
  have hv₂ : |v₂ y| ≤ 1 := abs_skMag_le_one _ h A B τ b
  have ht1 : |deriv (deriv v₁) y * v₂ y| ≤ 6 * 1 := by
    rw [abs_mul]; exact mul_le_mul hddv₁ hv₂ (abs_nonneg _) (by positivity)
  have ht2 : |2 * deriv v₁ y * deriv v₂ y| ≤ 2 * 2 * 2 := by
    rw [abs_mul, abs_mul, abs_of_nonneg zero_le_two]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hdv₁ zero_le_two) hdv₂
      (abs_nonneg _) (by positivity)
  have ht3 : |v₁ y * deriv (deriv v₂) y| ≤ 1 * 6 := by
    rw [abs_mul]; exact mul_le_mul hv₁ hddv₂ (abs_nonneg _) zero_le_one
  have ht12 : |deriv (deriv v₁) y * v₂ y + 2 * deriv v₁ y * deriv v₂ y| ≤ 14 := by
    linarith [abs_add_le (deriv (deriv v₁) y * v₂ y) (2 * deriv v₁ y * deriv v₂ y)]
  have ht123 : |deriv (deriv v₁) y * v₂ y + 2 * deriv v₁ y * deriv v₂ y +
      v₁ y * deriv (deriv v₂) y| ≤ 20 := by
    linarith [abs_add_le (deriv (deriv v₁) y * v₂ y + 2 * deriv v₁ y * deriv v₂ y)
      (v₁ y * deriv (deriv v₂) y)]
  linarith [abs_sub (deriv (deriv u) y)
    (deriv (deriv v₁) y * v₂ y + 2 * deriv v₁ y * deriv v₂ y + v₁ y * deriv (deriv v₂) y)]

private lemma abs_poly_pair_sub_le {a₁ a₂ b₁ b₂ c₁ c₂ : ℝ}
    (ha₁ : |a₁| ≤ 1) (ha₂ : |a₂| ≤ 1) (hb₁ : |b₁| ≤ 1) (hb₂ : |b₂| ≤ 1)
    (hc₁ : |c₁| ≤ 2) (hc₂ : |c₂| ≤ 2) :
    |(-2 * a₁ * (1 - a₁ ^ 2) * b₁ ^ 2 + 2 * (2 * a₁ ^ 2 - 1) * b₁ * c₁ + 2 * a₁ * c₁ ^ 2) -
      (-2 * a₂ * (1 - a₂ ^ 2) * b₂ ^ 2 + 2 * (2 * a₂ ^ 2 - 1) * b₂ * c₂ + 2 * a₂ * c₂ ^ 2)| ≤
      28 * |a₁ - a₂| + 8 * |b₁ - b₂| + 10 * |c₁ - c₂| := by
  let P (a b c : ℝ) : ℝ :=
    -2 * a * (1 - a ^ 2) * b ^ 2 + 2 * (2 * a ^ 2 - 1) * b * c + 2 * a * c ^ 2
  have ha₁b := abs_le.mp ha₁
  have ha₂b := abs_le.mp ha₂
  have hb₁b := abs_le.mp hb₁
  have hb₂b := abs_le.mp hb₂
  have hc₁b := abs_le.mp hc₁
  have hc₂b := abs_le.mp hc₂
  have h1 : |P a₁ b₁ c₁ - P a₂ b₁ c₁| ≤ 28 * |a₁ - a₂| := by
    have hfac : P a₁ b₁ c₁ - P a₂ b₁ c₁ = 2 * (a₁ - a₂) *
        ((a₁ ^ 2 + a₁ * a₂ + a₂ ^ 2 - 1) * b₁ ^ 2 + 2 * (a₁ + a₂) * b₁ * c₁ + c₁ ^ 2) := by
      dsimp only [P]; ring
    have hs1 : |a₁ ^ 2 + a₁ * a₂ + a₂ ^ 2 - 1| ≤ 2 := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg (2 * a₁ + a₂), sq_nonneg a₂]
    have hb₁_sq : |b₁ ^ 2| ≤ 1 := by
      rw [abs_of_nonneg (sq_nonneg b₁)]; nlinarith
    have hq1 : |(a₁ ^ 2 + a₁ * a₂ + a₂ ^ 2 - 1) * b₁ ^ 2| ≤ 2 := by
      rw [abs_mul]; simpa using mul_le_mul hs1 hb₁_sq (abs_nonneg _) zero_le_two
    have hq2 : |2 * (a₁ + a₂) * b₁ * c₁| ≤ 8 := by
      have ha12 : |a₁ + a₂| ≤ 2 := by linarith [abs_add_le a₁ a₂]
      have h12 : |2 * (a₁ + a₂)| ≤ 4 := by
        rw [abs_mul, abs_of_nonneg zero_le_two]; linarith
      have h12b : |2 * (a₁ + a₂) * b₁| ≤ 4 := by
        rw [abs_mul]; simpa using mul_le_mul h12 hb₁ (abs_nonneg _) (by positivity)
      rw [abs_mul]
      calc |2 * (a₁ + a₂) * b₁| * |c₁| ≤ 4 * 2 :=
            mul_le_mul h12b hc₁ (abs_nonneg _) (by positivity)
        _ = 8 := by norm_num
    have hq3 : |c₁ ^ 2| ≤ 4 := by
      rw [abs_of_nonneg (sq_nonneg c₁)]; nlinarith
    have htot :
        |(a₁ ^ 2 + a₁ * a₂ + a₂ ^ 2 - 1) * b₁ ^ 2 + 2 * (a₁ + a₂) * b₁ * c₁ + c₁ ^ 2| ≤ 14 := by
      have h12 := abs_add_le ((a₁ ^ 2 + a₁ * a₂ + a₂ ^ 2 - 1) * b₁ ^ 2) (2 * (a₁ + a₂) * b₁ * c₁)
      have h123 := abs_add_le
        ((a₁ ^ 2 + a₁ * a₂ + a₂ ^ 2 - 1) * b₁ ^ 2 + 2 * (a₁ + a₂) * b₁ * c₁) (c₁ ^ 2)
      linarith
    rw [hfac, abs_mul, abs_mul, abs_of_nonneg zero_le_two]
    calc 2 * |a₁ - a₂| *
          |(a₁ ^ 2 + a₁ * a₂ + a₂ ^ 2 - 1) * b₁ ^ 2 + 2 * (a₁ + a₂) * b₁ * c₁ + c₁ ^ 2|
        ≤ 2 * |a₁ - a₂| * 14 := mul_le_mul_of_nonneg_left htot (by positivity)
      _ = 28 * |a₁ - a₂| := by ring
  have h2 : |P a₂ b₁ c₁ - P a₂ b₂ c₁| ≤ 8 * |b₁ - b₂| := by
    have hfac : P a₂ b₁ c₁ - P a₂ b₂ c₁ =
        (b₁ - b₂) * (-2 * a₂ * (1 - a₂ ^ 2) * (b₁ + b₂) + 2 * (2 * a₂ ^ 2 - 1) * c₁) := by
      dsimp only [P]; ring
    have ha₂sq : |1 - a₂ ^ 2| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith
    have h2a₂sq : |2 * a₂ ^ 2 - 1| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith
    have hb12 : |b₁ + b₂| ≤ 2 := by linarith [abs_add_le b₁ b₂]
    have hq1 : |-2 * a₂ * (1 - a₂ ^ 2) * (b₁ + b₂)| ≤ 4 := by
      have hp1 : |-2 * a₂| ≤ 2 := by rw [abs_mul, abs_neg, abs_of_nonneg zero_le_two]; linarith
      have hp2 : |-2 * a₂ * (1 - a₂ ^ 2)| ≤ 2 := by
        rw [abs_mul]; simpa using mul_le_mul hp1 ha₂sq (abs_nonneg _) zero_le_two
      rw [abs_mul]
      calc |-2 * a₂ * (1 - a₂ ^ 2)| * |b₁ + b₂| ≤ 2 * 2 :=
            mul_le_mul hp2 hb12 (abs_nonneg _) zero_le_two
        _ = 4 := by norm_num
    have hq2 : |2 * (2 * a₂ ^ 2 - 1) * c₁| ≤ 4 := by
      have hp1 : |2 * (2 * a₂ ^ 2 - 1)| ≤ 2 := by
        rw [abs_mul, abs_of_nonneg zero_le_two]; linarith
      rw [abs_mul]
      calc |2 * (2 * a₂ ^ 2 - 1)| * |c₁| ≤ 2 * 2 :=
            mul_le_mul hp1 hc₁ (abs_nonneg _) zero_le_two
        _ = 4 := by norm_num
    have htot :
        |-2 * a₂ * (1 - a₂ ^ 2) * (b₁ + b₂) + 2 * (2 * a₂ ^ 2 - 1) * c₁| ≤ 8 := by
      linarith [abs_add_le (-2 * a₂ * (1 - a₂ ^ 2) * (b₁ + b₂)) (2 * (2 * a₂ ^ 2 - 1) * c₁)]
    rw [hfac, abs_mul]
    calc |b₁ - b₂| * |-2 * a₂ * (1 - a₂ ^ 2) * (b₁ + b₂) + 2 * (2 * a₂ ^ 2 - 1) * c₁|
        ≤ |b₁ - b₂| * 8 := mul_le_mul_of_nonneg_left htot (abs_nonneg _)
      _ = 8 * |b₁ - b₂| := by ring
  have h3 : |P a₂ b₂ c₁ - P a₂ b₂ c₂| ≤ 10 * |c₁ - c₂| := by
    have hfac : P a₂ b₂ c₁ - P a₂ b₂ c₂ =
        (c₁ - c₂) * (2 * (2 * a₂ ^ 2 - 1) * b₂ + 2 * a₂ * (c₁ + c₂)) := by
      dsimp only [P]; ring
    have h2a₂sq : |2 * a₂ ^ 2 - 1| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith
    have hc12 : |c₁ + c₂| ≤ 4 := by linarith [abs_add_le c₁ c₂]
    have hq1 : |2 * (2 * a₂ ^ 2 - 1) * b₂| ≤ 2 := by
      have hp1 : |2 * (2 * a₂ ^ 2 - 1)| ≤ 2 := by
        rw [abs_mul, abs_of_nonneg zero_le_two]; linarith
      rw [abs_mul]; simpa using mul_le_mul hp1 hb₂ (abs_nonneg _) zero_le_two
    have hq2 : |2 * a₂ * (c₁ + c₂)| ≤ 8 := by
      have hp1 : |2 * a₂| ≤ 2 := by rw [abs_mul, abs_of_nonneg zero_le_two]; linarith
      rw [abs_mul]
      calc |2 * a₂| * |c₁ + c₂| ≤ 2 * 4 := mul_le_mul hp1 hc12 (abs_nonneg _) zero_le_two
        _ = 8 := by norm_num
    have htot : |2 * (2 * a₂ ^ 2 - 1) * b₂ + 2 * a₂ * (c₁ + c₂)| ≤ 10 := by
      linarith [abs_add_le (2 * (2 * a₂ ^ 2 - 1) * b₂) (2 * a₂ * (c₁ + c₂))]
    rw [hfac, abs_mul]
    calc |c₁ - c₂| * |2 * (2 * a₂ ^ 2 - 1) * b₂ + 2 * a₂ * (c₁ + c₂)|
        ≤ |c₁ - c₂| * 10 := mul_le_mul_of_nonneg_left htot (abs_nonneg _)
      _ = 10 * |c₁ - c₂| := by ring
  have htri : P a₁ b₁ c₁ - P a₂ b₂ c₂ =
      (P a₁ b₁ c₁ - P a₂ b₁ c₁) + (P a₂ b₁ c₁ - P a₂ b₂ c₁) + (P a₂ b₂ c₁ - P a₂ b₂ c₂) := by
    ring
  change |P a₁ b₁ c₁ - P a₂ b₂ c₂| ≤ _
  rw [htri]
  have habs1 := abs_add_le ((P a₁ b₁ c₁ - P a₂ b₁ c₁) + (P a₂ b₁ c₁ - P a₂ b₂ c₁))
    (P a₂ b₂ c₁ - P a₂ b₂ c₂)
  have habs2 := abs_add_le (P a₁ b₁ c₁ - P a₂ b₁ c₁) (P a₂ b₁ c₁ - P a₂ b₂ c₁)
  linarith

/-- Uniform second-derivative estimate for $\partial_{ik}^2 m_{kj}$ when $i, k, j$ are pairwise
distinct:
$$|\partial_{ik}^2 m_{kj}| \le 72 \bigl(|m_{ij}| + |m_{jk}| + |m_{ijk}| +
|\delta_j m_k^{[j]}|\bigr).$$ -/
theorem abs_deriv_deriv_skTwoPt_bondUpdate_of_ne_pair_le {N : ℕ}
    {g : Fin N → Fin N → ℝ} (hsym : ∀ a b, g b a = g a b) (h : ℝ) {i k j : Fin N}
    (hik : i ≠ k) (hji : j ≠ i) (hjk : j ≠ k) (τ : Fin N → Bool) (y : ℝ) :
    |deriv (deriv (fun y' ↦ skTwoPt (skBondUpdate g i k y') h ∅ ∅ τ k j)) y| ≤
      72 * (|skTwoPt (skBondUpdate g i k y) h ∅ ∅ τ i j| +
        |skTwoPt (skBondUpdate g i k y) h ∅ ∅ τ j k| +
        |skThreePt (skBondUpdate g i k y) h ∅ ∅ τ i j k| +
        |skDelta j (fun τ' ↦ skMag (skBondUpdate g i k y) h {j} ∅ τ' k) τ|) := by
  let gy := skBondUpdate g i k y
  have hsym_y : ∀ a b, gy b a = gy a b := skBondUpdate_symm hsym i k y
  let u : ℝ → ℝ := fun y' ↦ skMag (skBondUpdate g i k y') h ∅ ∅ τ j
  let D : ℝ → ℝ := fun y' ↦
    skMag (skBondUpdate g i k y') h ∅ ∅ τ i * skTwoPt (skBondUpdate g i k y') h ∅ ∅ τ j k +
    skMag (skBondUpdate g i k y') h ∅ ∅ τ k * skTwoPt (skBondUpdate g i k y') h ∅ ∅ τ i j +
    skThreePt (skBondUpdate g i k y') h ∅ ∅ τ i j k
  let dk : ℝ → ℝ := fun y' ↦
    skDelta j (fun τ' ↦ skMag (skBondUpdate g i k y') h {j} ∅ τ' k) τ
  let V : ℝ → (Fin N → Bool) → ℝ := fun y' τ' ↦
    (1 - (skMag (skBondUpdate g i k y') h {j} ∅ τ' k) ^ 2) *
      skMag (skBondUpdate g i k y') h {j} ∅ τ' i -
    skMag (skBondUpdate g i k y') h {j} ∅ τ' k *
      skTwoPt (skBondUpdate g i k y') h {j} ∅ τ' i k
  let dV : ℝ → ℝ := fun y' ↦ skDelta j (V y') τ
  have hu_cd : ContDiff ℝ 2 u := (contDiff_skMag h ∅ ∅ τ j).comp (contDiff_skBondUpdate g i k)
  have hu_d : ∀ y', HasDerivAt u (D y') y' := fun y' ↦ by
    refine (hasDerivAt_skMag_bondUpdate g h hik (by simp) (by simp) τ j y').congr_deriv ?_
    dsimp only [D]
    rw [skTwoPt_symm _ h ∅ ∅ τ j k, skThreePt_symm_snd_thd _ h ∅ ∅ τ i j k]
  have hD_eq : D = deriv u := funext fun y' ↦ (hu_d y').deriv.symm
  have hD_cd : ContDiff ℝ 1 D := by
    rw [hD_eq]
    exact hu_cd.deriv' (n := 1)
  have hD_d : HasDerivAt D (deriv D y) y := (hD_cd.differentiable one_ne_zero y).hasDerivAt
  have hdk_cd : ContDiff ℝ 1 dk :=
    (contDiff_skDelta j (fun τ' ↦ (contDiff_skMag h {j} ∅ τ' k).comp
      (contDiff_skBondUpdate g i k)) τ)
  have hdk_d : HasDerivAt dk (deriv dk y) y := (hdk_cd.differentiable one_ne_zero y).hasDerivAt
  have hhi_not : i ∉ ({j} : Finset (Fin N)) ∪ ∅ := by simp [hji.symm]
  have hhk_not : k ∉ ({j} : Finset (Fin N)) ∪ ∅ := by simp [hjk.symm]
  let a (τ' : Fin N → Bool) (y' : ℝ) : ℝ := skMag (skBondUpdate g i k y') h {j} ∅ τ' k
  let b (τ' : Fin N → Bool) (y' : ℝ) : ℝ := skMag (skBondUpdate g i k y') h {j} ∅ τ' i
  let c (τ' : Fin N → Bool) (y' : ℝ) : ℝ := skTwoPt (skBondUpdate g i k y') h {j} ∅ τ' i k
  let P (x₁ x₂ x₃ : ℝ) : ℝ :=
    -2 * x₁ * (1 - x₁ ^ 2) * x₂ ^ 2 + 2 * (2 * x₁ ^ 2 - 1) * x₂ * x₃ + 2 * x₁ * x₃ ^ 2
  have hV_d (τ' : Fin N → Bool) :
      HasDerivAt (fun y' ↦ V y' τ') (P (a τ' y) (b τ' y) (c τ' y)) y := by
    have ha_d : HasDerivAt (a τ') (b τ' y * (1 - a τ' y ^ 2) - a τ' y * c τ' y) y := by
      refine (hasDerivAt_skMag_bondUpdate g h hik hhi_not hhk_not τ' k y).congr_deriv ?_
      dsimp only [a, b, c]
      rw [skTwoPt_self, skThreePt_self_snd_thd]
      ring
    have hb_d : HasDerivAt (b τ') (a τ' y * (1 - b τ' y ^ 2) - b τ' y * c τ' y) y := by
      refine (hasDerivAt_skMag_bondUpdate g h hik hhi_not hhk_not τ' i y).congr_deriv ?_
      dsimp only [a, b, c]
      rw [skTwoPt_self, skTwoPt_symm _ h {j} ∅ τ' i k, skThreePt_self_fst_thd]
      ring
    have hc_d : HasDerivAt (c τ') ((1 - b τ' y ^ 2) * (1 - a τ' y ^ 2) - c τ' y ^ 2) y :=
      hasDerivAt_skTwoPt_bondUpdate_self g h hik hhi_not hhk_not τ' y
    have hV_eq : (fun y' ↦ V y' τ') = fun y' ↦ (1 - a τ' y' ^ 2) * b τ' y' - a τ' y' * c τ' y' :=
      rfl
    rw [hV_eq]
    refine ((((ha_d.pow 2).const_sub 1).mul hb_d).sub (ha_d.mul hc_d)).congr_deriv ?_
    simp only [Pi.pow_apply]
    dsimp only [P]
    ring
  let τp := Function.update τ j true
  let τm := Function.update τ j false
  let dV' : ℝ := (1 / 2 : ℝ) * (P (a τp y) (b τp y) (c τp y) - P (a τm y) (b τm y) (c τm y))
  have hdV_d : HasDerivAt dV dV' y := by
    have hdV_eq : dV = fun y' ↦ (1 / 2 : ℝ) * (V y' τp - V y' τm) :=
      funext fun y' ↦ skDelta_def j (V y') τ
    rw [hdV_eq]
    exact ((hV_d τp).sub (hV_d τm)).const_mul (1 / 2 : ℝ)
  have hglobal : ∀ y',
      HasDerivAt (fun z ↦ skTwoPt (skBondUpdate g i k z) h ∅ ∅ τ k j)
        (-2 * u y' * D y' * dk y' + (1 - u y' ^ 2) * dV y') y' := fun y' ↦
    hasDerivAt_skTwoPt_bondUpdate_of_ne_pair hsym h hik hji hjk τ y'
  have hdd : HasDerivAt (fun y' ↦ -2 * u y' * D y' * dk y' + (1 - u y' ^ 2) * dV y')
      ((-2 * D y * D y + -2 * u y * deriv D y) * dk y + (-2 * u y * D y) * deriv dk y +
        (-(2 * u y * D y) * dV y + (1 - u y ^ 2) * dV')) y := by
    have h1 := (((hu_d y).const_mul (-2)).mul hD_d).mul hdk_d
    have h2 := (((hu_d y).pow 2).const_sub 1).mul hdV_d
    refine (h1.add h2).congr_deriv ?_
    simp only [Pi.mul_apply, Pi.pow_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  rw [deriv_deriv_of_hasDerivAt_global hglobal hdd]
  -- Bounds on components
  have hu_bd : |u y| ≤ 1 := abs_skMag_le_one gy h ∅ ∅ τ j
  have h1mu2_nonneg : 0 ≤ 1 - u y ^ 2 := by
    have := abs_le.mp hu_bd; nlinarith
  have h1mu2_le : 1 - u y ^ 2 ≤ 1 := by nlinarith [sq_nonneg (u y)]
  have hD_le2 : |D y| ≤ 2 := by
    rw [hD_eq]
    exact abs_deriv_skMag_bondUpdate_le g h ∅ ∅ i k τ j y
  have hD_bd : |D y| ≤ |skTwoPt gy h ∅ ∅ τ i j| + |skTwoPt gy h ∅ ∅ τ j k| +
      |skThreePt gy h ∅ ∅ τ i j k| := by
    dsimp only [D, gy]
    have hmi : |skMag gy h ∅ ∅ τ i| ≤ 1 := abs_skMag_le_one gy h ∅ ∅ τ i
    have hmk : |skMag gy h ∅ ∅ τ k| ≤ 1 := abs_skMag_le_one gy h ∅ ∅ τ k
    have ht1 : |skMag gy h ∅ ∅ τ i * skTwoPt gy h ∅ ∅ τ j k| ≤ |skTwoPt gy h ∅ ∅ τ j k| := by
      rw [abs_mul]; simpa using mul_le_mul_of_nonneg_right hmi (abs_nonneg _)
    have ht2 : |skMag gy h ∅ ∅ τ k * skTwoPt gy h ∅ ∅ τ i j| ≤ |skTwoPt gy h ∅ ∅ τ i j| := by
      rw [abs_mul]; simpa using mul_le_mul_of_nonneg_right hmk (abs_nonneg _)
    have hadd1 := abs_add_le
      (skMag gy h ∅ ∅ τ i * skTwoPt gy h ∅ ∅ τ j k)
      (skMag gy h ∅ ∅ τ k * skTwoPt gy h ∅ ∅ τ i j)
    have hadd2 := abs_add_le
      (skMag gy h ∅ ∅ τ i * skTwoPt gy h ∅ ∅ τ j k +
        skMag gy h ∅ ∅ τ k * skTwoPt gy h ∅ ∅ τ i j)
      (skThreePt gy h ∅ ∅ τ i j k)
    linarith
  have hdD_bd : |deriv D y| ≤ 6 := by
    rw [hD_eq]
    exact abs_deriv_deriv_skMag_bondUpdate_le g h ∅ ∅ i k τ j y
  have hdk_bd1 : |dk y| ≤ 1 := abs_skDelta_le j τ
    (abs_skMag_le_one gy h {j} ∅ τp k) (abs_skMag_le_one gy h {j} ∅ τm k)
  have hddk_bd : |deriv dk y| ≤ 2 := by
    let fp : ℝ → ℝ := fun y' ↦ skMag (skBondUpdate g i k y') h {j} ∅ τp k
    let fm : ℝ → ℝ := fun y' ↦ skMag (skBondUpdate g i k y') h {j} ∅ τm k
    have hfp : ContDiff ℝ 1 fp := (contDiff_skMag h {j} ∅ τp k).comp (contDiff_skBondUpdate g i k)
    have hfm : ContDiff ℝ 1 fm := (contDiff_skMag h {j} ∅ τm k).comp (contDiff_skBondUpdate g i k)
    have hdk_eq : dk = fun y' ↦ (1 / 2 : ℝ) * (fp y' - fm y') :=
      funext fun y' ↦ skDelta_def j _ τ
    rw [hdk_eq, deriv_const_mul _ ((hfp.sub hfm).differentiable one_ne_zero y),
      deriv_sub_of_contDiff hfp hfm y, abs_mul, abs_of_nonneg (by positivity)]
    have hbp : |deriv fp y| ≤ 2 := abs_deriv_skMag_bondUpdate_le g h {j} ∅ i k τp k y
    have hbm : |deriv fm y| ≤ 2 := abs_deriv_skMag_bondUpdate_le g h {j} ∅ i k τm k y
    linarith [abs_sub (deriv fp y) (deriv fm y)]
  have hdV_bd : |dV y| ≤ 3 := by
    refine abs_skDelta_le j τ ?_ ?_
    · have ha : |a τp y| ≤ 1 := abs_skMag_le_one gy h {j} ∅ τp k
      have hb : |b τp y| ≤ 1 := abs_skMag_le_one gy h {j} ∅ τp i
      have hc : |c τp y| ≤ 2 := abs_skTwoPt_le gy h {j} ∅ τp i k
      have h1a : |1 - a τp y ^ 2| ≤ 1 := by
        have := abs_le.mp ha; rw [abs_le]; constructor <;> nlinarith
      have ht1 : |(1 - a τp y ^ 2) * b τp y| ≤ 1 := by
        rw [abs_mul]; simpa using mul_le_mul h1a hb (abs_nonneg _) zero_le_one
      have ht2 : |a τp y * c τp y| ≤ 2 := by
        rw [abs_mul]; simpa using mul_le_mul ha hc (abs_nonneg _) zero_le_one
      linarith [abs_sub ((1 - a τp y ^ 2) * b τp y) (a τp y * c τp y)]
    · have ha : |a τm y| ≤ 1 := abs_skMag_le_one gy h {j} ∅ τm k
      have hb : |b τm y| ≤ 1 := abs_skMag_le_one gy h {j} ∅ τm i
      have hc : |c τm y| ≤ 2 := abs_skTwoPt_le gy h {j} ∅ τm i k
      have h1a : |1 - a τm y ^ 2| ≤ 1 := by
        have := abs_le.mp ha; rw [abs_le]; constructor <;> nlinarith
      have ht1 : |(1 - a τm y ^ 2) * b τm y| ≤ 1 := by
        rw [abs_mul]; simpa using mul_le_mul h1a hb (abs_nonneg _) zero_le_one
      have ht2 : |a τm y * c τm y| ≤ 2 := by
        rw [abs_mul]; simpa using mul_le_mul ha hc (abs_nonneg _) zero_le_one
      linarith [abs_sub ((1 - a τm y ^ 2) * b τm y) (a τm y * c τm y)]
  -- Poly sub bound for `(1 - u y ^ 2) * dV'`
  have hdV'_bd : |dV'| ≤
      28 * |skDelta j (fun τ' ↦ skMag gy h {j} ∅ τ' k) τ| +
      8 * |skDelta j (fun τ' ↦ skMag gy h {j} ∅ τ' i) τ| +
      10 * |skDelta j (fun τ' ↦ skTwoPt gy h {j} ∅ τ' i k) τ| := by
    have hpoly := abs_poly_pair_sub_le
      (abs_skMag_le_one gy h {j} ∅ τp k) (abs_skMag_le_one gy h {j} ∅ τm k)
      (abs_skMag_le_one gy h {j} ∅ τp i) (abs_skMag_le_one gy h {j} ∅ τm i)
      (abs_skTwoPt_le gy h {j} ∅ τp i k) (abs_skTwoPt_le gy h {j} ∅ τm i k)
    have hd_a : |skDelta j (fun τ' ↦ skMag gy h {j} ∅ τ' k) τ| =
        (1 / 2 : ℝ) * |a τp y - a τm y| := by
      rw [skDelta_def, abs_mul, abs_of_nonneg (by positivity)]
    have hd_b : |skDelta j (fun τ' ↦ skMag gy h {j} ∅ τ' i) τ| =
        (1 / 2 : ℝ) * |b τp y - b τm y| := by
      rw [skDelta_def, abs_mul, abs_of_nonneg (by positivity)]
    have hd_c : |skDelta j (fun τ' ↦ skTwoPt gy h {j} ∅ τ' i k) τ| =
        (1 / 2 : ℝ) * |c τp y - c τm y| := by
      rw [skDelta_def, abs_mul, abs_of_nonneg (by positivity)]
    dsimp only [dV']
    rw [abs_mul, abs_of_nonneg (by positivity), hd_a, hd_b, hd_c]
    change (1 / 2 : ℝ) * |P (a τp y) (b τp y) (c τp y) - P (a τm y) (b τm y) (c τm y)| ≤ _
    linarith
  have hterm_b :
      (1 - u y ^ 2) * |skDelta j (fun τ' ↦ skMag gy h {j} ∅ τ' i) τ| =
      |skTwoPt gy h ∅ ∅ τ i j| := by
    have hid := skTwoPt_eq_var_mul_delta hsym_y h (notMem_empty j) (notMem_empty j) τ i
    change skTwoPt gy h ∅ ∅ τ j i =
      (1 - skMag gy h ∅ ∅ τ j ^ 2) * skDelta j (fun τ' ↦ skMag gy h {j} ∅ τ' i) τ at hid
    rw [← abs_of_nonneg h1mu2_nonneg, ← abs_mul]
    change |((1 - skMag gy h ∅ ∅ τ j ^ 2) * skDelta j (fun τ' ↦ skMag gy h {j} ∅ τ' i) τ)| = _
    rw [← hid, skTwoPt_symm gy h ∅ ∅ τ i j]
  have hterm_c :
      (1 - u y ^ 2) * |skDelta j (fun τ' ↦ skTwoPt gy h {j} ∅ τ' i k) τ| ≤
      |skThreePt gy h ∅ ∅ τ i j k| + 2 * |skTwoPt gy h ∅ ∅ τ j k| := by
    have hid := skThreePt_eq_cond hsym_y h (notMem_empty j) (notMem_empty j) τ i k
    change skThreePt gy h ∅ ∅ τ j i k =
      (1 - skMag gy h ∅ ∅ τ j ^ 2) * skDelta j (fun τ' ↦ skTwoPt gy h {j} ∅ τ' i k) τ -
      2 * skMag gy h ∅ ∅ τ j * skTwoPt gy h ∅ ∅ τ j k *
        skDelta j (fun τ' ↦ skMag gy h {j} ∅ τ' i) τ at hid
    have heq : (1 - skMag gy h ∅ ∅ τ j ^ 2) * skDelta j (fun τ' ↦ skTwoPt gy h {j} ∅ τ' i k) τ =
        skThreePt gy h ∅ ∅ τ i j k +
        2 * skMag gy h ∅ ∅ τ j * skTwoPt gy h ∅ ∅ τ j k *
          skDelta j (fun τ' ↦ skMag gy h {j} ∅ τ' i) τ := by
      rw [← skThreePt_symm_fst_snd gy h ∅ ∅ τ i j k]
      linarith
    rw [← abs_of_nonneg h1mu2_nonneg, ← abs_mul]
    change |(1 - skMag gy h ∅ ∅ τ j ^ 2) * skDelta j (fun τ' ↦ skTwoPt gy h {j} ∅ τ' i k) τ| ≤ _
    rw [heq]
    have hdelta_i : |skDelta j (fun τ' ↦ skMag gy h {j} ∅ τ' i) τ| ≤ 1 :=
      abs_skDelta_le j τ (abs_skMag_le_one gy h {j} ∅ τp i) (abs_skMag_le_one gy h {j} ∅ τm i)
    have h2m : |2 * skMag gy h ∅ ∅ τ j * skTwoPt gy h ∅ ∅ τ j k *
        skDelta j (fun τ' ↦ skMag gy h {j} ∅ τ' i) τ| ≤ 2 * |skTwoPt gy h ∅ ∅ τ j k| := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg zero_le_two]
      have hp1 : 2 * |skMag gy h ∅ ∅ τ j| * |skTwoPt gy h ∅ ∅ τ j k| ≤
          2 * 1 * |skTwoPt gy h ∅ ∅ τ j k| :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hu_bd zero_le_two) (abs_nonneg _)
      calc 2 * |skMag gy h ∅ ∅ τ j| * |skTwoPt gy h ∅ ∅ τ j k| *
            |skDelta j (fun τ' ↦ skMag gy h {j} ∅ τ' i) τ|
          ≤ (2 * 1 * |skTwoPt gy h ∅ ∅ τ j k|) * 1 :=
            mul_le_mul hp1 hdelta_i (abs_nonneg _) (by positivity)
        _ = 2 * |skTwoPt gy h ∅ ∅ τ j k| := by ring
    linarith [abs_add_le (skThreePt gy h ∅ ∅ τ i j k)
      (2 * skMag gy h ∅ ∅ τ j * skTwoPt gy h ∅ ∅ τ j k *
        skDelta j (fun τ' ↦ skMag gy h {j} ∅ τ' i) τ)]
  have hmain_dV : |(1 - u y ^ 2) * dV'| ≤
      28 * |dk y| + 8 * |skTwoPt gy h ∅ ∅ τ i j| +
      20 * |skTwoPt gy h ∅ ∅ τ j k| + 10 * |skThreePt gy h ∅ ∅ τ i j k| := by
    rw [abs_mul, abs_of_nonneg h1mu2_nonneg]
    calc (1 - u y ^ 2) * |dV'|
        ≤ (1 - u y ^ 2) *
            (28 * |skDelta j (fun τ' ↦ skMag gy h {j} ∅ τ' k) τ| +
            8 * |skDelta j (fun τ' ↦ skMag gy h {j} ∅ τ' i) τ| +
            10 * |skDelta j (fun τ' ↦ skTwoPt gy h {j} ∅ τ' i k) τ|) :=
          mul_le_mul_of_nonneg_left hdV'_bd h1mu2_nonneg
      _ = 28 * ((1 - u y ^ 2) * |dk y|) +
          8 * ((1 - u y ^ 2) * |skDelta j (fun τ' ↦ skMag gy h {j} ∅ τ' i) τ|) +
          10 * ((1 - u y ^ 2) * |skDelta j (fun τ' ↦ skTwoPt gy h {j} ∅ τ' i k) τ|) := by
          dsimp only [dk]; ring
      _ ≤ 28 * (1 * |dk y|) + 8 * |skTwoPt gy h ∅ ∅ τ i j| +
          10 * (|skThreePt gy h ∅ ∅ τ i j k| + 2 * |skTwoPt gy h ∅ ∅ τ j k|) := by
          refine add_le_add (add_le_add ?_ (le_of_eq (congrArg (8 * ·) hterm_b))) ?_
          · exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right h1mu2_le (abs_nonneg _)) (by norm_num)
          · exact mul_le_mul_of_nonneg_left hterm_c (by norm_num)
      _ = 28 * |dk y| + 8 * |skTwoPt gy h ∅ ∅ τ i j| +
          20 * |skTwoPt gy h ∅ ∅ τ j k| + 10 * |skThreePt gy h ∅ ∅ τ i j k| := by ring
  -- Combine remaining terms
  have htA : |(-2 * D y * D y) * dk y| ≤ 4 * |D y| := by
    rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_nonneg zero_le_two]
    calc 2 * |D y| * |D y| * |dk y|
        ≤ (2 * 2 * |D y|) * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hD_le2 zero_le_two) (abs_nonneg _))
            hdk_bd1 (abs_nonneg _) (by positivity)
      _ = 4 * |D y| := by ring
  have htB : |(-2 * u y * deriv D y) * dk y| ≤ 12 * |dk y| := by
    rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_nonneg zero_le_two]
    calc 2 * |u y| * |deriv D y| * |dk y|
        ≤ (2 * 1 * 6) * |dk y| :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul (mul_le_mul_of_nonneg_left hu_bd zero_le_two) hdD_bd (abs_nonneg _)
              (by positivity)) (abs_nonneg _)
      _ = 12 * |dk y| := by ring
  have htC : |(-2 * u y * D y) * deriv dk y| ≤ 4 * |D y| := by
    rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_nonneg zero_le_two]
    calc 2 * |u y| * |D y| * |deriv dk y|
        ≤ (2 * 1 * |D y|) * 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hu_bd zero_le_two) (abs_nonneg _))
            hddk_bd (abs_nonneg _) (by positivity)
      _ = 4 * |D y| := by ring
  have htD : |-(2 * u y * D y) * dV y| ≤ 6 * |D y| := by
    rw [abs_mul, abs_neg, abs_mul, abs_mul, abs_of_nonneg zero_le_two]
    calc 2 * |u y| * |D y| * |dV y|
        ≤ (2 * 1 * |D y|) * 3 :=
          mul_le_mul (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hu_bd zero_le_two) (abs_nonneg _))
            hdV_bd (abs_nonneg _) (by positivity)
      _ = 6 * |D y| := by ring
  have hsplit : (-2 * D y * D y + -2 * u y * deriv D y) * dk y + (-2 * u y * D y) * deriv dk y +
      (-(2 * u y * D y) * dV y + (1 - u y ^ 2) * dV') =
      (-2 * D y * D y) * dk y + (-2 * u y * deriv D y) * dk y +
      (-2 * u y * D y) * deriv dk y + (-(2 * u y * D y) * dV y) + (1 - u y ^ 2) * dV' := by ring
  rw [hsplit]
  have h12 := abs_add_le ((-2 * D y * D y) * dk y) ((-2 * u y * deriv D y) * dk y)
  have h123 := abs_add_le ((-2 * D y * D y) * dk y + (-2 * u y * deriv D y) * dk y)
    ((-2 * u y * D y) * deriv dk y)
  have h1234 := abs_add_le
    ((-2 * D y * D y) * dk y + (-2 * u y * deriv D y) * dk y + (-2 * u y * D y) * deriv dk y)
    (-(2 * u y * D y) * dV y)
  have h12345 := abs_add_le
    ((-2 * D y * D y) * dk y + (-2 * u y * deriv D y) * dk y + (-2 * u y * D y) * deriv dk y +
      (-(2 * u y * D y) * dV y)) ((1 - u y ^ 2) * dV')
  have htot :
      |(-2 * D y * D y) * dk y + (-2 * u y * deriv D y) * dk y + (-2 * u y * D y) * deriv dk y +
        -(2 * u y * D y) * dV y + (1 - u y ^ 2) * dV'| ≤
      72 * (|skTwoPt gy h ∅ ∅ τ i j| + |skTwoPt gy h ∅ ∅ τ j k| +
        |skThreePt gy h ∅ ∅ τ i j k| + |dk y|) := by
    linarith [abs_nonneg (skTwoPt gy h ∅ ∅ τ i j), abs_nonneg (skTwoPt gy h ∅ ∅ τ j k),
      abs_nonneg (skThreePt gy h ∅ ∅ τ i j k), abs_nonneg (dk y)]
  simpa only [gy, dk] using htot

end UniformBondDerivativeBounds

end Papers.arxiv_2102_10178
