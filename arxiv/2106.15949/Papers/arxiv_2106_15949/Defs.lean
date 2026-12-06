module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. Bochkov, R. Romanov, "On zeroes and
   poles of Helson zeta functions", arXiv:2106.15949, https://arxiv.org/abs/2106.15949, DOI:
   https://doi.org/10.1016/j.jfa.2022.109398. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.IsolatedSingularity
public import PaperLib.NumberTheory.ArithmeticFunction.CompletelyMultiplicative
public import Mathlib.Analysis.Meromorphic.NormalForm
public import Mathlib.NumberTheory.LSeries.Basic

import Mathlib.Data.Nat.Factorization.Basic

/-!
# Core Definitions for Zeroes and Poles of Helson Zeta Functions

This module defines the shared mathematical objects used throughout the formalization of
I. Bochkov and R. Romanov, *On zeroes and poles of Helson zeta functions* (`arXiv:2106.15949`):

- **Helson characters**: completely multiplicative arithmetic functions
  $\chi : \mathbb{N} \to \mathbb{T}$ (`IsHelsonCharacter`), together with their canonical
  construction from unimodular prime values (`helsonCharacterOfPrimeValues`).
- **Helson zeta functions and logarithmic-derivative components**:
  $\zeta_\chi(s) = \sum_{n=1}^\infty \chi(n) n^{-s}$ (`helsonZeta`, directly on Mathlib's
  `LSeries`), the prime Dirichlet series `primeLogSeries`, and the higher prime-power tail
  `primePowerTail`.
- **Domains, non-accumulation, and prescribed zeros/poles**: `rightHalfPlane`, `verticalStrip`,
  `HasNoAccPtOffLine`, `HasNoFiniteAccPt`, `HasSimplePolesWithResidues`, and
  `HasPrescribedZerosAndPoles`.

## Main declarations

- `Papers.arxiv_2106_15949.IsHelsonCharacter`,
  `Papers.arxiv_2106_15949.helsonCharacterOfPrimeValues`
- `Papers.arxiv_2106_15949.helsonZeta`, `Papers.arxiv_2106_15949.primeLogSeries`,
  `Papers.arxiv_2106_15949.primePowerTail`
- `Papers.arxiv_2106_15949.rightHalfPlane`, `Papers.arxiv_2106_15949.verticalStrip`,
  `Papers.arxiv_2106_15949.HasNoAccPtOffLine`, `Papers.arxiv_2106_15949.HasNoFiniteAccPt`,
  `Papers.arxiv_2106_15949.HasSimplePolesWithResidues`,
  `Papers.arxiv_2106_15949.HasPrescribedZerosAndPoles`

## Source correspondence

- `main.tex` (`arXiv:2106.15949`):
  - Lines 34--38 (eq. (1)): `IsHelsonCharacter`, `helsonZeta`.
  - Lines 53--61: `rightHalfPlane`, `verticalStrip`, `HasNoAccPtOffLine`,
    `HasPrescribedZerosAndPoles`.
  - Lines 75--78: `primeLogSeries`, `primePowerTail`.
  - Lines 151--164: `HasNoFiniteAccPt`, `HasSimplePolesWithResidues`.

## Formalization notes

None.
-/

public section

open Filter Set Topology

namespace Papers.arxiv_2106_15949

section Characters

/-- A completely multiplicative function $\chi : \mathbb{N} \to \mathbb{T}$, represented as an
`ArithmeticFunction ℂ` that is completely multiplicative (`χ 0 = 0`, `χ 1 = 1`,
`χ (m * n) = χ m * χ n`) and takes values on the unit circle (`‖χ n‖ = 1`) for all `n ≥ 1`. -/
def IsHelsonCharacter (χ : ArithmeticFunction ℂ) : Prop :=
  χ.IsCompletelyMultiplicative ∧ ∀ n : ℕ, n ≠ 0 → ‖χ n‖ = 1

/-- Definitional unfolding of `IsHelsonCharacter`. -/
theorem isHelsonCharacter_def (χ : ArithmeticFunction ℂ) :
    IsHelsonCharacter χ = (χ.IsCompletelyMultiplicative ∧ ∀ n : ℕ, n ≠ 0 → ‖χ n‖ = 1) := by
  rfl

/-- Characterization of `IsHelsonCharacter`. -/
@[simp]
theorem isHelsonCharacter_iff {χ : ArithmeticFunction ℂ} :
    IsHelsonCharacter χ ↔ χ.IsCompletelyMultiplicative ∧ ∀ n : ℕ, n ≠ 0 → ‖χ n‖ = 1 := by
  rfl

/-- A Helson character maps `1` to `1`. -/
theorem IsHelsonCharacter.map_one {χ : ArithmeticFunction ℂ} (hχ : IsHelsonCharacter χ) :
    χ 1 = 1 :=
  hχ.1.map_one

/-- A Helson character is completely multiplicative on all `m, n : ℕ`. -/
theorem IsHelsonCharacter.map_mul {χ : ArithmeticFunction ℂ} (hχ : IsHelsonCharacter χ)
    (m n : ℕ) : χ (m * n) = χ m * χ n :=
  hχ.1.map_mul m n

/-- A Helson character maps powers `n ^ k` to `(χ n) ^ k`. -/
theorem IsHelsonCharacter.map_pow {χ : ArithmeticFunction ℂ} (hχ : IsHelsonCharacter χ)
    (n k : ℕ) : χ (n ^ k) = χ n ^ k :=
  hχ.1.map_pow n k

/-- A Helson character has unit modulus at every nonzero `n : ℕ`. -/
theorem IsHelsonCharacter.norm_eq_one {χ : ArithmeticFunction ℂ} (hχ : IsHelsonCharacter χ)
    {n : ℕ} (hn : n ≠ 0) : ‖χ n‖ = 1 :=
  hχ.2 n hn

/-- A Helson character has norm at most `1` at every `n : ℕ`. -/
theorem IsHelsonCharacter.norm_le_one {χ : ArithmeticFunction ℂ} (hχ : IsHelsonCharacter χ)
    (n : ℕ) : ‖χ n‖ ≤ 1 := by
  by_cases hn : n = 0
  · simp [hn]
  · rw [hχ.norm_eq_one hn]

/-- Construct the unique completely multiplicative arithmetic function extending arbitrary values
`f : ℕ → ℂ` on primes, via prime factorization:
`n ↦ ∏ p ∈ n.primeFactors, f p ^ (n.factorization p)` for `n ≠ 0` and `0 ↦ 0`. -/
noncomputable def helsonCharacterOfPrimeValues (f : ℕ → ℂ) : ArithmeticFunction ℂ :=
  ⟨fun n ↦ if n = 0 then 0 else n.factorization.prod (fun p k ↦ f p ^ k), by simp⟩

/-- Evaluation of `helsonCharacterOfPrimeValues` at `n : ℕ`. -/
theorem helsonCharacterOfPrimeValues_apply (f : ℕ → ℂ) (n : ℕ) :
    helsonCharacterOfPrimeValues f n =
      if n = 0 then 0 else n.factorization.prod (fun p k ↦ f p ^ k) := by
  rfl

/-- Evaluation of `helsonCharacterOfPrimeValues` at `1`. -/
@[simp]
theorem helsonCharacterOfPrimeValues_one (f : ℕ → ℂ) :
    helsonCharacterOfPrimeValues f 1 = 1 := by
  simp [helsonCharacterOfPrimeValues_apply]

/-- Evaluation of `helsonCharacterOfPrimeValues` at a prime `p`. -/
@[simp]
theorem helsonCharacterOfPrimeValues_prime (f : ℕ → ℂ) {p : ℕ} (hp : p.Prime) :
    helsonCharacterOfPrimeValues f p = f p := by
  rw [helsonCharacterOfPrimeValues_apply, ite_eq_right (fun h ↦ absurd h hp.ne_zero),
    hp.factorization]
  simp [Finsupp.prod_single_index]

/-- `helsonCharacterOfPrimeValues f` is completely multiplicative for every `f : ℕ → ℂ`. -/
theorem isCompletelyMultiplicative_helsonCharacterOfPrimeValues (f : ℕ → ℂ) :
    (helsonCharacterOfPrimeValues f).IsCompletelyMultiplicative := by
  rw [ArithmeticFunction.isCompletelyMultiplicative_iff]
  refine ⟨helsonCharacterOfPrimeValues_one f, fun m n ↦ ?_⟩
  by_cases hm : m = 0
  · simp [hm]
  by_cases hn : n = 0
  · simp [hn]
  have hmn : m * n ≠ 0 := mul_ne_zero hm hn
  rw [helsonCharacterOfPrimeValues_apply, helsonCharacterOfPrimeValues_apply,
    helsonCharacterOfPrimeValues_apply,
    ite_eq_right (fun h ↦ absurd h hmn),
    ite_eq_right (fun h ↦ absurd h hm),
    ite_eq_right (fun h ↦ absurd h hn),
    Nat.factorization_mul hm hn]
  exact Finsupp.prod_add_index (fun _ _ ↦ pow_zero _) (fun _ _ _ _ ↦ pow_add _ _ _)

/-- If `‖f p‖ = 1` for every prime `p`, then `helsonCharacterOfPrimeValues f` is a Helson
character. -/
theorem isHelsonCharacter_helsonCharacterOfPrimeValues {f : ℕ → ℂ}
    (hf : ∀ p : ℕ, p.Prime → ‖f p‖ = 1) :
    IsHelsonCharacter (helsonCharacterOfPrimeValues f) := by
  refine ⟨isCompletelyMultiplicative_helsonCharacterOfPrimeValues f, fun n hn ↦ ?_⟩
  rw [helsonCharacterOfPrimeValues_apply, ite_eq_right (fun h ↦ absurd h hn),
    Finsupp.prod, norm_prod]
  refine Finset.prod_eq_one fun p hp ↦ ?_
  have hprime : p.Prime := Nat.prime_of_mem_primeFactors (Nat.support_factorization n ▸ hp)
  rw [norm_pow, hf p hprime, one_pow]

end Characters

section ZetaAndSeries

/-- The Helson zeta function $\zeta_\chi(s) = \sum_{n=1}^\infty \chi(n) n^{-s}$, defined directly
as Mathlib's `LSeries`. -/
noncomputable def helsonZeta (χ : ArithmeticFunction ℂ) (s : ℂ) : ℂ :=
  LSeries (fun n ↦ χ n) s

/-- Definitional unfolding of `helsonZeta`. -/
theorem helsonZeta_def (χ : ArithmeticFunction ℂ) :
    helsonZeta χ = LSeries (fun n ↦ χ n) := by
  rfl

/-- Pointwise evaluation of `helsonZeta`. -/
@[simp]
theorem helsonZeta_apply (χ : ArithmeticFunction ℂ) (s : ℂ) :
    helsonZeta χ s = LSeries (fun n ↦ χ n) s := by
  rfl

/-- The prime logarithmic Dirichlet series $\sum_p \chi(p) (\log p) p^{-s}$. -/
noncomputable def primeLogSeries (χ : ArithmeticFunction ℂ) (s : ℂ) : ℂ :=
  ∑' p : Nat.Primes, χ p * (Real.log (p : ℝ) : ℂ) * ((p : ℕ) : ℂ) ^ (-s)

/-- Definitional unfolding of `primeLogSeries`. -/
theorem primeLogSeries_def (χ : ArithmeticFunction ℂ) :
    primeLogSeries χ =
      fun s ↦ ∑' p : Nat.Primes, χ p * (Real.log (p : ℝ) : ℂ) * ((p : ℕ) : ℂ) ^ (-s) := by
  rfl

/-- Pointwise evaluation of `primeLogSeries`. -/
@[simp]
theorem primeLogSeries_apply (χ : ArithmeticFunction ℂ) (s : ℂ) :
    primeLogSeries χ s =
      ∑' p : Nat.Primes, χ p * (Real.log (p : ℝ) : ℂ) * ((p : ℕ) : ℂ) ^ (-s) := by
  rfl

/-- The higher prime-power tail $\sum_{p} \sum_{k \ge 2} \chi(p^k) (\log p) p^{-k s}$ arising from
the logarithmic derivative of the Euler product of $\zeta_\chi$. -/
noncomputable def primePowerTail (χ : ArithmeticFunction ℂ) (s : ℂ) : ℂ :=
  ∑' p : Nat.Primes, ∑' k : ℕ,
    χ ((p : ℕ) ^ (k + 2)) * (Real.log (p : ℝ) : ℂ) * (((p : ℕ) ^ (k + 2) : ℕ) : ℂ) ^ (-s)

/-- Definitional unfolding of `primePowerTail`. -/
theorem primePowerTail_def (χ : ArithmeticFunction ℂ) :
    primePowerTail χ = fun s ↦
      ∑' p : Nat.Primes, ∑' k : ℕ,
        χ ((p : ℕ) ^ (k + 2)) * (Real.log (p : ℝ) : ℂ) *
          (((p : ℕ) ^ (k + 2) : ℕ) : ℂ) ^ (-s) := by
  rfl

/-- Pointwise evaluation of `primePowerTail`. -/
@[simp]
theorem primePowerTail_apply (χ : ArithmeticFunction ℂ) (s : ℂ) :
    primePowerTail χ s =
      ∑' p : Nat.Primes, ∑' k : ℕ,
        χ ((p : ℕ) ^ (k + 2)) * (Real.log (p : ℝ) : ℂ) *
          (((p : ℕ) ^ (k + 2) : ℕ) : ℂ) ^ (-s) := by
  rfl

end ZetaAndSeries

section DomainsAndDivisors

/-- The open right half-plane $\{s \in \mathbb{C} : \Re s > \alpha\}$. -/
def rightHalfPlane (α : ℝ) : Set ℂ :=
  {s : ℂ | α < s.re}

/-- Definitional unfolding of `rightHalfPlane`. -/
theorem rightHalfPlane_def (α : ℝ) : rightHalfPlane α = {s : ℂ | α < s.re} := by
  rfl

/-- Membership characterization for `rightHalfPlane`. -/
@[simp]
theorem mem_rightHalfPlane_iff {α : ℝ} {s : ℂ} : s ∈ rightHalfPlane α ↔ α < s.re := by
  rfl

/-- `rightHalfPlane α` is open in `ℂ`. -/
theorem isOpen_rightHalfPlane (α : ℝ) : IsOpen (rightHalfPlane α) :=
  isOpen_lt continuous_const Complex.continuous_re

/-- `rightHalfPlane α` is convex in `ℂ`. -/
theorem convex_rightHalfPlane (α : ℝ) : Convex ℝ (rightHalfPlane α) := by
  intro x hx y hy a b ha hb hab
  simp only [mem_rightHalfPlane_iff, Complex.add_re, Complex.real_smul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hx hy ⊢
  rcases eq_or_lt_of_le ha with rfl | ha'
  · have hb1 : b = 1 := by linarith
    simp [hb1, hy]
  · have h1 : a * α < a * x.re := mul_lt_mul_of_pos_left hx ha'
    have h2 : b * α ≤ b * y.re := mul_le_mul_of_nonneg_left hy.le hb
    linarith [show a * α + b * α = α by linear_combination α * hab]

/-- Inclusion of right half-planes when $\alpha \le \beta$. -/
theorem rightHalfPlane_subset_rightHalfPlane {α β : ℝ} (h : α ≤ β) :
    rightHalfPlane β ⊆ rightHalfPlane α :=
  fun _ hs ↦ lt_of_le_of_lt h hs

/-- The open vertical strip $\{s \in \mathbb{C} : \alpha < \Re s < \beta\}$. -/
def verticalStrip (α β : ℝ) : Set ℂ :=
  {s : ℂ | α < s.re ∧ s.re < β}

/-- Definitional unfolding of `verticalStrip`. -/
theorem verticalStrip_def (α β : ℝ) : verticalStrip α β = {s : ℂ | α < s.re ∧ s.re < β} := by
  rfl

/-- Membership characterization for `verticalStrip`. -/
@[simp]
theorem mem_verticalStrip_iff {α β : ℝ} {s : ℂ} :
    s ∈ verticalStrip α β ↔ α < s.re ∧ s.re < β := by
  rfl

/-- `verticalStrip α β` is a subset of `rightHalfPlane α`. -/
theorem verticalStrip_subset_rightHalfPlane (α β : ℝ) :
    verticalStrip α β ⊆ rightHalfPlane α :=
  fun _ hs ↦ hs.1

/-- `S` has no accumulation points off the vertical line $\Re w = \alpha$. -/
def HasNoAccPtOffLine (α : ℝ) (S : Set ℂ) : Prop :=
  ∀ w : ℂ, w.re ≠ α → ¬ AccPt w (𝓟 S)

/-- Definitional unfolding of `HasNoAccPtOffLine`. -/
theorem hasNoAccPtOffLine_def (α : ℝ) (S : Set ℂ) :
    HasNoAccPtOffLine α S = (∀ w : ℂ, w.re ≠ α → ¬ AccPt w (𝓟 S)) := by
  rfl

/-- Characterization of `HasNoAccPtOffLine`. -/
@[simp]
theorem hasNoAccPtOffLine_iff {α : ℝ} {S : Set ℂ} :
    HasNoAccPtOffLine α S ↔ ∀ w : ℂ, w.re ≠ α → ¬ AccPt w (𝓟 S) := by
  rfl

/-- `S` has no accumulation points at finite distance (i.e., in $\mathbb{C}$). -/
def HasNoFiniteAccPt (S : Set ℂ) : Prop :=
  ∀ w : ℂ, ¬ AccPt w (𝓟 S)

/-- Definitional unfolding of `HasNoFiniteAccPt`. -/
theorem hasNoFiniteAccPt_def (S : Set ℂ) :
    HasNoFiniteAccPt S = (∀ w : ℂ, ¬ AccPt w (𝓟 S)) := by
  rfl

/-- Characterization of `HasNoFiniteAccPt`. -/
@[simp]
theorem hasNoFiniteAccPt_iff {S : Set ℂ} :
    HasNoFiniteAccPt S ↔ ∀ w : ℂ, ¬ AccPt w (𝓟 S) := by
  rfl

/-- No accumulation points at finite distance implies no accumulation points off any line. -/
theorem HasNoFiniteAccPt.hasNoAccPtOffLine {S : Set ℂ} (hS : HasNoFiniteAccPt S) (α : ℝ) :
    HasNoAccPtOffLine α S :=
  fun w _ ↦ hS w

/-- Union of two sets with no accumulation points off $\Re w = \alpha$ has no accumulation points
off $\Re w = \alpha$. -/
theorem HasNoAccPtOffLine.union {α : ℝ} {S T : Set ℂ}
    (hS : HasNoAccPtOffLine α S) (hT : HasNoAccPtOffLine α T) :
    HasNoAccPtOffLine α (S ∪ T) := by
  intro w hw hacc
  rw [AccPt, ← Filter.sup_principal, inf_sup_left, Filter.sup_neBot] at hacc
  exact hacc.elim (hS w hw) (hT w hw)

/-- Any compact subset of `rightHalfPlane α` meets a set with `HasNoAccPtOffLine α S` in a
finite set. -/
theorem HasNoAccPtOffLine.inter_isCompact_finite {α : ℝ} {S K : Set ℂ}
    (hS : HasNoAccPtOffLine α S) (hK : IsCompact K) (hKsub : K ⊆ rightHalfPlane α) :
    (S ∩ K).Finite := by
  by_contra hinf
  have hinf' : (S ∩ K).Infinite := hinf
  obtain ⟨w, hwK, hwacc⟩ := hinf'.exists_accPt_of_subset_isCompact hK Set.inter_subset_right
  have hwre : w.re ≠ α := (hKsub hwK).ne'
  exact hS w hwre (hwacc.mono (Filter.principal_mono.mpr Set.inter_subset_left))

/-- A meromorphic function `g` on `rightHalfPlane α` whose singularities in `rightHalfPlane α`
are at most simple poles at points `p ∈ S` with exact local principal part `m p / (z - p)`. -/
def HasSimplePolesWithResidues (α : ℝ) (g : ℂ → ℂ) (S : Set ℂ) (m : ℂ → ℂ) : Prop :=
  MeromorphicOn g (rightHalfPlane α) ∧
  DifferentiableOn ℂ g (rightHalfPlane α \ S) ∧
  ∀ p ∈ S, p ∈ rightHalfPlane α →
    ∃ U : Set ℂ, IsOpen U ∧ p ∈ U ∧ U ⊆ rightHalfPlane α ∧
      ∃ h : ℂ → ℂ, AnalyticOnNhd ℂ h U ∧
        ∀ z ∈ U \ {p}, g z = m p / (z - p) + h z

/-- Definitional unfolding of `HasSimplePolesWithResidues`. -/
theorem hasSimplePolesWithResidues_def (α : ℝ) (g : ℂ → ℂ) (S : Set ℂ) (m : ℂ → ℂ) :
    HasSimplePolesWithResidues α g S m =
      (MeromorphicOn g (rightHalfPlane α) ∧
       DifferentiableOn ℂ g (rightHalfPlane α \ S) ∧
       ∀ p ∈ S, p ∈ rightHalfPlane α →
         ∃ U : Set ℂ, IsOpen U ∧ p ∈ U ∧ U ⊆ rightHalfPlane α ∧
           ∃ h : ℂ → ℂ, AnalyticOnNhd ℂ h U ∧
             ∀ z ∈ U \ {p}, g z = m p / (z - p) + h z) := by
  rfl

/-- Characterization of `HasSimplePolesWithResidues`. -/
theorem hasSimplePolesWithResidues_iff {α : ℝ} {g : ℂ → ℂ} {S : Set ℂ} {m : ℂ → ℂ} :
    HasSimplePolesWithResidues α g S m ↔
      MeromorphicOn g (rightHalfPlane α) ∧
      DifferentiableOn ℂ g (rightHalfPlane α \ S) ∧
      ∀ p ∈ S, p ∈ rightHalfPlane α →
        ∃ U : Set ℂ, IsOpen U ∧ p ∈ U ∧ U ⊆ rightHalfPlane α ∧
          ∃ h : ℂ → ℂ, AnalyticOnNhd ℂ h U ∧
            ∀ z ∈ U \ {p}, g z = m p / (z - p) + h z := by
  rfl

/-- Adding an analytic function on `rightHalfPlane α` preserves `HasSimplePolesWithResidues`. -/
theorem HasSimplePolesWithResidues.add_analytic {α : ℝ} {g k : ℂ → ℂ} {S : Set ℂ} {m : ℂ → ℂ}
    (hg : HasSimplePolesWithResidues α g S m) (hk : AnalyticOnNhd ℂ k (rightHalfPlane α)) :
    HasSimplePolesWithResidues α (fun z ↦ g z + k z) S m := by
  refine ⟨hg.1.add hk.meromorphicOn,
    hg.2.1.add (hk.differentiableOn.mono Set.sdiff_subset), fun p hpS hpα ↦ ?_⟩
  obtain ⟨U, hUopen, hpU, hUsub, h, hh, hge⟩ := hg.2.2 p hpS hpα
  refine ⟨U, hUopen, hpU, hUsub, fun z ↦ h z + k z, hh.add (hk.mono hUsub), fun z hz ↦ ?_⟩
  dsimp only
  rw [hge z hz, add_assoc]

/-- Subtracting an analytic function on `rightHalfPlane α` preserves
`HasSimplePolesWithResidues`. -/
theorem HasSimplePolesWithResidues.sub_analytic {α : ℝ} {g k : ℂ → ℂ} {S : Set ℂ} {m : ℂ → ℂ}
    (hg : HasSimplePolesWithResidues α g S m) (hk : AnalyticOnNhd ℂ k (rightHalfPlane α)) :
    HasSimplePolesWithResidues α (fun z ↦ g z - k z) S m := by
  simpa only [sub_eq_add_neg, Pi.neg_apply] using hg.add_analytic hk.neg

/-- A meromorphic function `F` in normal form on `rightHalfPlane α` whose zero multiset is
`(Z, mZ)` and whose pole multiset is `(P, mP)`, with no other zeroes or poles in
`rightHalfPlane α`. -/
def HasPrescribedZerosAndPoles (α : ℝ) (F : ℂ → ℂ) (Z P : Set ℂ) (mZ mP : ℂ → ℕ) : Prop :=
  MeromorphicNFOn F (rightHalfPlane α) ∧
  (∀ s ∈ rightHalfPlane α, s ∈ Z →
    AnalyticAt ℂ F s ∧ F s = 0 ∧ meromorphicOrderAt F s = (mZ s : ℤ)) ∧
  (∀ s ∈ rightHalfPlane α, s ∈ P → Complex.IsPoleOfOrderAt F s (mP s)) ∧
  (∀ s ∈ rightHalfPlane α, s ∉ Z → s ∉ P → AnalyticAt ℂ F s ∧ F s ≠ 0)

/-- Definitional unfolding of `HasPrescribedZerosAndPoles`. -/
theorem hasPrescribedZerosAndPoles_def (α : ℝ) (F : ℂ → ℂ) (Z P : Set ℂ) (mZ mP : ℂ → ℕ) :
    HasPrescribedZerosAndPoles α F Z P mZ mP =
      (MeromorphicNFOn F (rightHalfPlane α) ∧
       (∀ s ∈ rightHalfPlane α, s ∈ Z →
         AnalyticAt ℂ F s ∧ F s = 0 ∧ meromorphicOrderAt F s = (mZ s : ℤ)) ∧
       (∀ s ∈ rightHalfPlane α, s ∈ P → Complex.IsPoleOfOrderAt F s (mP s)) ∧
       (∀ s ∈ rightHalfPlane α, s ∉ Z → s ∉ P → AnalyticAt ℂ F s ∧ F s ≠ 0)) := by
  rfl

/-- Characterization of `HasPrescribedZerosAndPoles`. -/
theorem hasPrescribedZerosAndPoles_iff {α : ℝ} {F : ℂ → ℂ} {Z P : Set ℂ} {mZ mP : ℂ → ℕ} :
    HasPrescribedZerosAndPoles α F Z P mZ mP ↔
      MeromorphicNFOn F (rightHalfPlane α) ∧
      (∀ s ∈ rightHalfPlane α, s ∈ Z →
        AnalyticAt ℂ F s ∧ F s = 0 ∧ meromorphicOrderAt F s = (mZ s : ℤ)) ∧
      (∀ s ∈ rightHalfPlane α, s ∈ P → Complex.IsPoleOfOrderAt F s (mP s)) ∧
      (∀ s ∈ rightHalfPlane α, s ∉ Z → s ∉ P → AnalyticAt ℂ F s ∧ F s ≠ 0) := by
  rfl

end DomainsAndDivisors

end Papers.arxiv_2106_15949
