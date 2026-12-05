module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ghurumuruhan Ganesan,
"Approximate MDS Property of Linear Codes", arXiv:2108.07651 (v1),
https://arxiv.org/abs/2108.07651. Original paper copyright (c) 2021
Ghurumuruhan Ganesan, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See
README.md. -/

public import Mathlib.Algebra.IsPrimePow
public import Papers.arxiv_2108_07651.RandomGeneratorCode
public import Papers.arxiv_2108_07651.WeightConcentrationBounds

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Nat.Log

/-!
# Probabilistic Concentration and the Approximate MDS Property of Linear Codes

This module completes the proof of the main theorem of Ghurumuruhan Ganesan,
*"Approximate MDS Property of Linear Codes"*, `arXiv:2108.07651v1`. Combining the random generator
matrix mean and variance formulas, the full-rank generator matrix probability and uniform fiber
identity over the Grassmannian $\mathcal{P}$ of $[n, k]_q$-codes, and the low-weight and
high-weight expectation and comparison estimates, we establish:

* Markov's inequality and the union-bound estimate on the complement of the low-weight event
  $F_{\mathrm{low}}$ (``).
* Chebyshev's inequality, pointwise high-weight concentration (``), and the
  union-bound estimate on the complement of the high-weight event $F_{\mathrm{up}}$.
* The combined intersection probability lower bound
  $\mathbb{P}(F_{\mathrm{up}} \cap F_{\mathrm{low}}) \ge 1 - 9q / n^2$ (``).
* The finite-$n$ and asymptotic proportion lower bounds
  $\#\mathcal{Q} \ge \#\mathcal{P} \cdot (1 - 18q / n^2)$ (``,
  ``, ``) and the asymptotic ratio limit
  $\#\mathcal{Q} / \#\mathcal{P} \to 1$ when $q / n^2 = o(1)$.
* Concrete prime-power witness sequences $(k(n), q(n))$ inhabiting the super-linear field-size
  regime with $q(n) / n^2 \to 0$.

## Main declarations

* `Papers.arxiv_2108_07651.approxMDSCodeFinset`,
  `Papers.arxiv_2108_07651.mem_approxMDSCodeFinset_iff`,
  `Papers.arxiv_2108_07651.approxMDSCodeFinset_subset_linearNKCodeFinset`:
  the family $\mathcal{Q} \subseteq \mathcal{P}$ of approximate-MDS linear $[n, k]_q$-codes.
* `Papers.arxiv_2108_07651.generatorWeightCount_eq_weightDistribution`,
  `Papers.arxiv_2108_07651.generatorWeightCountReal_eq_weightDistribution`:
  for any full-rank generator matrix $G \in F_{\mathrm{full}}$ and positive weight $w \ge 1$,
  $N_w(G)$ coincides with the codeword weight count of $\mathrm{generatedCode}(G)$.
* `Papers.arxiv_2108_07651.lowWeightEventFinset`,
  `Papers.arxiv_2108_07651.highWeightEventFinset`,
  `Papers.arxiv_2108_07651.generatedCode_mem_approxMDSCodeFinset_of_mem_inter`:
  the random generator events $F_{\mathrm{low}}$ and $F_{\mathrm{up}}$ and their bridge to
  $\mathcal{Q}$ on full-rank generator matrices.
* `Papers.arxiv_2108_07651.uniformMatrixProb_compl_lowWeightEventFinset_le`:
  the low-weight union-bound probability estimate
  $\mathbb{P}(F_{\mathrm{low}}^c) \le 4 e n^2 e^{-n}$ (``).
* `Papers.arxiv_2108_07651.uniformMatrixProb_abs_generatorWeightCountReal_sub_ge_le`,
  `Papers.arxiv_2108_07651.uniformMatrixProb_compl_highWeightEventFinset_le`:
  pointwise Chebyshev concentration (``) and the high-weight union-bound estimate
  $\mathbb{P}(F_{\mathrm{up}}^c) \le 4(2q + 1) / n^2$.
* `Papers.arxiv_2108_07651.one_sub_nine_mul_div_sq_le_uniformMatrixProb_inter`:
  combined probability bound
  $\mathbb{P}(F_{\mathrm{up}} \cap F_{\mathrm{low}}) \ge 1 - 9q / n^2$ (``).
* `Papers.arxiv_2108_07651.card_approxMDSCodeFinset_ge_of_bounds`,
  `Papers.arxiv_2108_07651.eventually_card_approxMDSCodeFinset_ge`,
  `Papers.arxiv_2108_07651.tendsto_card_approxMDSCodeFinset_div_atTop_nhds_one`:
  finite-$n$ and asymptotic Theorem 1 (``, ``, ``)
  and the asymptotic proportion corollary $\#\mathcal{Q} / \#\mathcal{P} \to 1$.
* `Papers.arxiv_2108_07651.exists_superLinearRegime_prime_power_witness`:
  concrete prime-power sequences $(k(n), q(n))$ satisfying `SatisfiesSuperLinearRegime k q` and
  $q(n) / n^2 \to 0$.

## Source correspondence

* `paper_21.tex`:
  Section 2, Theorem 1, lines 89–104 (``, ``,
  ``),
  Proof of Theorem 1, lines 162–210 (``, ``, ``,
  ``, ``).

## Formalization Notes

None.
-/

public section

noncomputable section

open TauCeti TauCeti.LinearCode

namespace Papers.arxiv_2108_07651

variable {F : Type*} {k n : ℕ}

/-! ### Section 1: Approximate-MDS code family $\mathcal{Q}$ and full-rank generator events -/

/-- Classical decidability instance for `IsApproxMDSCode`. -/
local instance instDecidableIsApproxMDSCode [Field F] [Fintype F] [DecidableEq F]
    (C : LinearCode F (Fin n)) (k : ℕ) : Decidable (IsApproxMDSCode C k) :=
  Classical.propDecidable _

/-- Classical decidability instance for `SatisfiesLowWeightBound`. -/
local instance instDecidableSatisfiesLowWeightBound (n k q : ℕ) (N : ℕ → ℝ) :
    Decidable (SatisfiesLowWeightBound n k q N) :=
  Classical.propDecidable _

/-- Classical decidability instance for `SatisfiesHighWeightApprox`. -/
local instance instDecidableSatisfiesHighWeightApprox (n k q : ℕ) (N : ℕ → ℝ) :
    Decidable (SatisfiesHighWeightApprox n k q N) :=
  Classical.propDecidable _

/-- The finite set $\mathcal{Q} \subseteq \mathcal{P}$ of all linear $[n, k]_q$-codes over $F$
satisfying the approximate-MDS properties `(a1)` and `(a2)`. -/
def approxMDSCodeFinset (F : Type*) [Field F] [Fintype F] [DecidableEq F] (n k : ℕ) :
    Finset (LinearCode F (Fin n)) :=
  Finset.univ.filter fun C : LinearCode F (Fin n) ↦ IsApproxMDSCode C k

/-- Defining equation for `approxMDSCodeFinset`. -/
theorem approxMDSCodeFinset_def (F : Type*) [Field F] [Fintype F] [DecidableEq F] (n k : ℕ) :
    approxMDSCodeFinset F n k =
      Finset.univ.filter fun C : LinearCode F (Fin n) ↦ IsApproxMDSCode C k := (rfl)

/-- Membership in `approxMDSCodeFinset F n k` holds if and only if `IsApproxMDSCode C k`. -/
@[simp, grind =]
theorem mem_approxMDSCodeFinset_iff [Field F] [Fintype F] [DecidableEq F]
    {C : LinearCode F (Fin n)} :
    C ∈ approxMDSCodeFinset F n k ↔ IsApproxMDSCode C k := by
  simp [approxMDSCodeFinset]

/-- The family $\mathcal{Q}$ of approximate-MDS $[n, k]_q$-codes is a subset of the family
$\mathcal{P}$ of all linear $[n, k]_q$-codes
(`approxMDSCodeFinset F n k ⊆ linearNKCodeFinset F n k`). -/
theorem approxMDSCodeFinset_subset_linearNKCodeFinset
    [Field F] [Fintype F] [DecidableEq F] (n k : ℕ) :
    approxMDSCodeFinset F n k ⊆ linearNKCodeFinset F n k := by
  intro C hC
  rw [mem_linearNKCodeFinset_iff]
  exact (isApproxMDSCode_iff.mp (mem_approxMDSCodeFinset_iff.mp hC)).1

/-- For $1 \le k \le n \le q$, the family `approxMDSCodeFinset F n k` is non-empty, since any
$[n, k]_q$-MDS code belongs to `approxMDSCodeFinset F n k`. -/
theorem card_approxMDSCodeFinset_pos_of_le_card [Field F] [Fintype F] [DecidableEq F]
    {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) (hnq : n ≤ Fintype.card F) :
    0 < (approxMDSCodeFinset F n k).card := by
  obtain ⟨C, hC, hMDS⟩ := exists_isMDS_isLinearNKCode (F := F) hk1 hkn hnq
  exact Finset.card_pos.mpr
    ⟨C, mem_approxMDSCodeFinset_iff.mpr (isApproxMDSCode_of_isMDS hk1 hkn hnq hC hMDS)⟩

/-- If $G \in \mathrm{fullRankMatrixFinset}\ F\ k\ n$, then the row-combination map
$x \mapsto x \cdot G$ from $F^k$ to $F^n$ is injective. -/
theorem vecMul_injective_of_mem_fullRankMatrixFinset [Field F] [Fintype F]
    {G : Matrix (Fin k) (Fin n) F} (hG : G ∈ fullRankMatrixFinset F k n) :
    Function.Injective (fun x : Fin k → F ↦ Matrix.vecMul x G) := by
  classical
  let f : (Fin k → F) → generatedCode G :=
    fun x ↦ ⟨Matrix.vecMul x G, mem_generatedCode_iff.mpr ⟨x, rfl⟩⟩
  have hf_surj : Function.Surjective f := by
    rintro ⟨y, hy⟩
    obtain ⟨x, rfl⟩ := mem_generatedCode_iff.mp hy
    exact ⟨x, rfl⟩
  have hcard : Fintype.card (Fin k → F) = Fintype.card (generatedCode G) := by
    rw [Module.card_eq_pow_finrank (K := F) (V := generatedCode G),
      mem_fullRankMatrixFinset_iff.mp hG,
      Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hf_bij : Function.Bijective f :=
    (Fintype.bijective_iff_surjective_and_card f).mpr ⟨hf_surj, hcard⟩
  intro x₁ x₂ hEq
  exact hf_bij.1 (Subtype.ext hEq)

/-- For any full-rank generator matrix $G \in \mathrm{fullRankMatrixFinset}\ F\ k\ n$ and any
positive Hamming weight $w \ge 1$, the generator weight count $N_w(G)$ equals the number of
weight-$w$ codewords in $\mathrm{generatedCode}(G)$. -/
theorem generatorWeightCount_eq_weightDistribution
    [Field F] [Fintype F] [DecidableEq F]
    {G : Matrix (Fin k) (Fin n) F} (hG : G ∈ fullRankMatrixFinset F k n)
    {w : ℕ} (hw1 : 1 ≤ w) :
    generatorWeightCount G w =
      (generatedCode G : Set (Fin n → F)).weightDistribution w := by
  classical
  have hinj := vecMul_injective_of_mem_fullRankMatrixFinset hG
  have h0_not_mem : Matrix.vecMul (0 : Fin k → F) G ∉ weightShell F n w := by
    rw [Matrix.zero_vecMul, mem_weightShell_iff, hammingNorm_zero]
    omega
  let S : Finset (Fin k → F) :=
    (Finset.univ.erase (0 : Fin k → F)).filter fun x ↦
      Matrix.vecMul x G ∈ weightShell F n w
  let T : Finset (Fin n → F) :=
    Finset.univ.filter fun y : Fin n → F ↦
      y ∈ (generatedCode G : Set (Fin n → F)) ∧ hammingNorm y = w
  have hST : S.card = T.card := by
    refine Finset.card_bij (fun x _ ↦ Matrix.vecMul x G) ?_ ?_ ?_
    · intro x hx
      have hxW : Matrix.vecMul x G ∈ weightShell F n w := (Finset.mem_filter.mp hx).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        mem_generatedCode_iff.mpr ⟨x, rfl⟩, mem_weightShell_iff.mp hxW⟩
    · intro x₁ _ x₂ _ hEq
      exact hinj hEq
    · intro y hy
      obtain ⟨_, hyG, hyw⟩ := Finset.mem_filter.mp hy
      obtain ⟨x, rfl⟩ := mem_generatedCode_iff.mp hyG
      have hxW : Matrix.vecMul x G ∈ weightShell F n w := mem_weightShell_iff.mpr hyw
      have hx0 : x ≠ 0 := by
        rintro rfl
        exact h0_not_mem hxW
      exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hx0, Finset.mem_univ x⟩, hxW⟩, rfl⟩
  rw [generatorWeightCount_def]
  change S.card = (generatedCode G : Set (Fin n → F)).weightDistribution w
  rw [hST, Set.weightDistribution_def, Nat.card_eq_fintype_card, ← Fintype.card_coe T]
  refine Fintype.card_congr
    { toFun := fun y ↦ ⟨y.1, (Finset.mem_filter.mp y.2).2⟩
      invFun := fun y ↦ ⟨y.1, Finset.mem_filter.mpr ⟨Finset.mem_univ y.1, y.2⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Real-valued form of `generatorWeightCount_eq_weightDistribution`: for
$G \in \mathrm{fullRankMatrixFinset}\ F\ k\ n$ and $1 \le w$,
`generatorWeightCountReal G w = ((generatedCode G : Set (Fin n → F)).weightDistribution w : ℝ)`. -/
theorem generatorWeightCountReal_eq_weightDistribution
    [Field F] [Fintype F] [DecidableEq F]
    {G : Matrix (Fin k) (Fin n) F} (hG : G ∈ fullRankMatrixFinset F k n)
    {w : ℕ} (hw1 : 1 ≤ w) :
    generatorWeightCountReal G w =
      ((generatedCode G : Set (Fin n → F)).weightDistribution w : ℝ) := by
  rw [generatorWeightCountReal_def, generatorWeightCount_eq_weightDistribution hG hw1]

/-- The low-weight generator matrix event $F_{\mathrm{low}} \subseteq F^{k \times n}$ consisting of
all $k \times n$ matrices $G$ whose weight counts satisfy property `(a1)`
(`SatisfiesLowWeightBound n k (Fintype.card F) (generatorWeightCountReal G)`). -/
def lowWeightEventFinset (F : Type*) [Field F] [Fintype F] [DecidableEq F] (k n : ℕ) :
    Finset (Matrix (Fin k) (Fin n) F) :=
  Finset.univ.filter fun G : Matrix (Fin k) (Fin n) F ↦
    SatisfiesLowWeightBound n k (Fintype.card F) (generatorWeightCountReal G)

/-- Defining equation for `lowWeightEventFinset`. -/
theorem lowWeightEventFinset_def (F : Type*) [Field F] [Fintype F] [DecidableEq F] (k n : ℕ) :
    lowWeightEventFinset F k n =
      Finset.univ.filter fun G : Matrix (Fin k) (Fin n) F ↦
        SatisfiesLowWeightBound n k (Fintype.card F) (generatorWeightCountReal G) := (rfl)

/-- Membership in `lowWeightEventFinset F k n` holds if and only if
`SatisfiesLowWeightBound n k (Fintype.card F) (generatorWeightCountReal G)`. -/
@[simp, grind =]
theorem mem_lowWeightEventFinset_iff [Field F] [Fintype F] [DecidableEq F]
    {G : Matrix (Fin k) (Fin n) F} :
    G ∈ lowWeightEventFinset F k n ↔
      SatisfiesLowWeightBound n k (Fintype.card F) (generatorWeightCountReal G) := by
  simp [lowWeightEventFinset]

/-- The high-weight generator matrix event $F_{\mathrm{up}} \subseteq F^{k \times n}$ consisting of
all $k \times n$ matrices $G$ whose weight counts satisfy property `(a2)`
(`SatisfiesHighWeightApprox n k (Fintype.card F) (generatorWeightCountReal G)`). -/
def highWeightEventFinset (F : Type*) [Field F] [Fintype F] [DecidableEq F] (k n : ℕ) :
    Finset (Matrix (Fin k) (Fin n) F) :=
  Finset.univ.filter fun G : Matrix (Fin k) (Fin n) F ↦
    SatisfiesHighWeightApprox n k (Fintype.card F) (generatorWeightCountReal G)

/-- Defining equation for `highWeightEventFinset`. -/
theorem highWeightEventFinset_def (F : Type*) [Field F] [Fintype F] [DecidableEq F] (k n : ℕ) :
    highWeightEventFinset F k n =
      Finset.univ.filter fun G : Matrix (Fin k) (Fin n) F ↦
        SatisfiesHighWeightApprox n k (Fintype.card F) (generatorWeightCountReal G) := (rfl)

/-- Membership in `highWeightEventFinset F k n` holds if and only if
`SatisfiesHighWeightApprox n k (Fintype.card F) (generatorWeightCountReal G)`. -/
@[simp, grind =]
theorem mem_highWeightEventFinset_iff [Field F] [Fintype F] [DecidableEq F]
    {G : Matrix (Fin k) (Fin n) F} :
    G ∈ highWeightEventFinset F k n ↔
      SatisfiesHighWeightApprox n k (Fintype.card F) (generatorWeightCountReal G) := by
  simp [highWeightEventFinset]

/-- Every full-rank generator matrix $G \in F_{\mathrm{full}} \cap (F_{\mathrm{up}} \cap
F_{\mathrm{low}})$ generates an approximate-MDS linear $[n, k]_q$-code
`generatedCode G ∈ approxMDSCodeFinset F n k`. -/
theorem generatedCode_mem_approxMDSCodeFinset_of_mem_inter
    [Field F] [Fintype F] [DecidableEq F]
    {G : Matrix (Fin k) (Fin n) F}
    (hfull : G ∈ fullRankMatrixFinset F k n)
    (hinter : G ∈ highWeightEventFinset F k n ∩ lowWeightEventFinset F k n) :
    generatedCode G ∈ approxMDSCodeFinset F n k := by
  obtain ⟨hup, hlow⟩ := Finset.mem_inter.mp hinter
  rw [mem_highWeightEventFinset_iff, satisfiesHighWeightApprox_iff] at hup
  rw [mem_lowWeightEventFinset_iff, satisfiesLowWeightBound_iff] at hlow
  rw [mem_approxMDSCodeFinset_iff, isApproxMDSCode_iff]
  refine ⟨mem_linearNKCodeFinset_iff.mp (generatedCode_mem_linearNKCodeFinset hfull), ?_, ?_⟩
  · rw [← satisfiesLowWeightBound_weightDistribution_iff, satisfiesLowWeightBound_iff]
    intro w hw1 hw_low
    rw [← generatorWeightCountReal_eq_weightDistribution hfull hw1]
    exact hlow w hw1 hw_low
  · rw [← satisfiesHighWeightApprox_weightDistribution_iff, satisfiesHighWeightApprox_iff]
    intro w hw_up hwn
    have hw1 : 1 ≤ w := by omega
    rw [← generatorWeightCountReal_eq_weightDistribution hfull hw1]
    exact hup w hw_up hwn

/-! ### Section 2: Markov and Chebyshev bounds on $F_{\mathrm{low}}^c$ and $F_{\mathrm{up}}^c$ -/

private lemma card_matrix_pos [Zero F] [Fintype F] (k n : ℕ) :
    0 < (Fintype.card (Matrix (Fin k) (Fin n) F) : ℝ) := by
  have _ : Nonempty (Matrix (Fin k) (Fin n) F) := ⟨0⟩
  exact Nat.cast_pos.mpr Fintype.card_pos

/-- Monotonicity of `uniformMatrixProb` with respect to subset inclusion. -/
theorem uniformMatrixProb_mono_of_subset [Zero F] [Fintype F]
    {P Q : Finset (Matrix (Fin k) (Fin n) F)} (hPQ : P ⊆ Q) :
    uniformMatrixProb P ≤ uniformMatrixProb Q := by
  rw [uniformMatrixProb_def, uniformMatrixProb_def]
  exact div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hPQ)
    (le_of_lt (card_matrix_pos k n))

/-- Complement formula $\mathbb{P}(P^c) = 1 - \mathbb{P}(P)$ for `uniformMatrixProb`. -/
theorem uniformMatrixProb_compl [Zero F] [Fintype F] [DecidableEq F]
    (P : Finset (Matrix (Fin k) (Fin n) F)) :
    uniformMatrixProb Pᶜ = 1 - uniformMatrixProb P := by
  have hM : (Fintype.card (Matrix (Fin k) (Fin n) F) : ℝ) ≠ 0 :=
    ne_of_gt (card_matrix_pos k n)
  have hsum : (P.card : ℝ) + (Pᶜ.card : ℝ) =
      (Fintype.card (Matrix (Fin k) (Fin n) F) : ℝ) := by
    exact_mod_cast Finset.card_add_card_compl P
  rw [uniformMatrixProb_def, uniformMatrixProb_def, ← div_self hM, ← sub_div]
  congr 1
  linarith

/-- Union bound for `uniformMatrixProb` over a finite indexed union. -/
theorem uniformMatrixProb_biUnion_le {α : Type*} [Zero F] [Fintype F] [DecidableEq F]
    (S : Finset α) (P : α → Finset (Matrix (Fin k) (Fin n) F)) :
    uniformMatrixProb (S.biUnion P) ≤ ∑ a ∈ S, uniformMatrixProb (P a) := by
  rw [uniformMatrixProb_def]
  simp_rw [uniformMatrixProb_def]
  rw [← Finset.sum_div]
  refine div_le_div_of_nonneg_right ?_ (le_of_lt (card_matrix_pos k n))
  exact_mod_cast Finset.card_biUnion_le

/-- Intersection probability lower bound
$\mathbb{P}(P \cap Q) \ge 1 - \mathbb{P}(P^c) - \mathbb{P}(Q^c)$. -/
theorem one_sub_compl_sub_compl_le_uniformMatrixProb_inter
    [Zero F] [Fintype F] [DecidableEq F]
    (P Q : Finset (Matrix (Fin k) (Fin n) F)) :
    1 - uniformMatrixProb Pᶜ - uniformMatrixProb Qᶜ ≤ uniformMatrixProb (P ∩ Q) := by
  have hcompl : uniformMatrixProb (P ∩ Q) = 1 - uniformMatrixProb (P ∩ Q)ᶜ := by
    linarith [uniformMatrixProb_compl (P ∩ Q)]
  rw [hcompl, Finset.compl_inter]
  have hunion : uniformMatrixProb (Pᶜ ∪ Qᶜ) ≤ uniformMatrixProb Pᶜ + uniformMatrixProb Qᶜ := by
    rw [uniformMatrixProb_def, uniformMatrixProb_def, uniformMatrixProb_def, ← add_div]
    refine div_le_div_of_nonneg_right ?_ (le_of_lt (card_matrix_pos k n))
    exact_mod_cast Finset.card_union_le Pᶜ Qᶜ
  linarith

/-- **Markov's inequality for `uniformMatrixProb`**:
for any non-negative random variable $f : F^{k \times n} \to \mathbb{R}$ and threshold $a > 0$,
$$\mathbb{P}(f(G) \ge a) \le \frac{\mathbb{E}[f(G)]}{a}.$$ -/
theorem uniformMatrixProb_filter_le_uniformMatrixExpect_div
    [Zero F] [Fintype F]
    (f : Matrix (Fin k) (Fin n) F → ℝ) (hf : ∀ G, 0 ≤ f G)
    {a : ℝ} (ha : 0 < a) :
    uniformMatrixProb (Finset.univ.filter fun G ↦ a ≤ f G) ≤
      uniformMatrixExpect f / a := by
  classical
  let E := Finset.univ.filter fun G : Matrix (Fin k) (Fin n) F ↦ a ≤ f G
  have hpoint : ∀ G : Matrix (Fin k) (Fin n) F,
      (if G ∈ E then a else 0) ≤ f G := by
    intro G
    by_cases hG : G ∈ E
    · simp only [hG, ↓reduceIte]
      exact (Finset.mem_filter.mp hG).2
    · simp only [hG, ↓reduceIte]
      exact hf G
  have hsum : (E.card : ℝ) * a ≤ ∑ G : Matrix (Fin k) (Fin n) F, f G := by
    calc (E.card : ℝ) * a
        = ∑ G : Matrix (Fin k) (Fin n) F, (if G ∈ E then a else 0) := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.filter_univ_mem,
            Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ G : Matrix (Fin k) (Fin n) F, f G :=
          Finset.sum_le_sum fun G _ ↦ hpoint G
  have hM_pos : 0 < (Fintype.card (Matrix (Fin k) (Fin n) F) : ℝ) := card_matrix_pos k n
  rw [uniformMatrixProb_def, uniformMatrixExpect_def, le_div_iff₀ ha, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right hsum (le_of_lt hM_pos)

/-- **Chebyshev's inequality for `uniformMatrixProb`**:
for any random variable $f : F^{k \times n} \to \mathbb{R}$ and threshold $\varepsilon > 0$,
$$\mathbb{P}(|f(G) - \mathbb{E}f| \ge \varepsilon) \le \frac{\mathrm{var}(f)}{\varepsilon^2}.$$ -/
theorem uniformMatrixProb_abs_sub_ge_le_uniformMatrixVar_div
    [Zero F] [Fintype F]
    (f : Matrix (Fin k) (Fin n) F → ℝ) {ε : ℝ} (hε : 0 < ε) :
    uniformMatrixProb (Finset.univ.filter fun G ↦ ε ≤ |f G - uniformMatrixExpect f|) ≤
      uniformMatrixVar f / ε ^ 2 := by
  let g : Matrix (Fin k) (Fin n) F → ℝ := fun G ↦ (f G - uniformMatrixExpect f) ^ 2
  have hsub :
      (Finset.univ.filter fun G : Matrix (Fin k) (Fin n) F ↦
        ε ≤ |f G - uniformMatrixExpect f|) ⊆
      (Finset.univ.filter fun G : Matrix (Fin k) (Fin n) F ↦ ε ^ 2 ≤ g G) := by
    intro G hG
    rw [Finset.mem_filter] at hG ⊢
    refine ⟨hG.1, ?_⟩
    dsimp [g]
    rw [← sq_abs (f G - uniformMatrixExpect f)]
    exact pow_le_pow_left₀ (le_of_lt hε) hG.2 2
  rw [uniformMatrixVar_def]
  exact (uniformMatrixProb_mono_of_subset hsub).trans
    (uniformMatrixProb_filter_le_uniformMatrixExpect_div g (fun G ↦ sq_nonneg _)
      (sq_pos_of_pos hε))

/-- **Low-weight complement probability bound**:
for $1 \le n$ and $k \le n$,
$$\mathbb{P}(F_{\mathrm{low}}^c) \le 4 e n^2 e^{-n}.$$ -/
theorem uniformMatrixProb_compl_lowWeightEventFinset_le
    [Field F] [Fintype F] [DecidableEq F]
    {k n : ℕ} (hn1 : 1 ≤ n) (hkn : k ≤ n) :
    uniformMatrixProb (lowWeightEventFinset F k n)ᶜ ≤
      4 * Real.exp 1 * (n : ℝ) ^ 2 * Real.exp (-(n : ℝ)) := by
  have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hq1 : 1 ≤ Fintype.card F := by omega
  let S : Finset ℕ :=
    (Finset.Icc 1 n).filter fun w : ℕ ↦
      (w : ℝ) ≤ lowWeightThreshold n k (Fintype.card F)
  let P : ℕ → Finset (Matrix (Fin k) (Fin n) F) := fun w ↦
    Finset.univ.filter fun G : Matrix (Fin k) (Fin n) F ↦ 1 ≤ generatorWeightCountReal G w
  have hcov : (lowWeightEventFinset F k n)ᶜ ⊆ S.biUnion P := by
    intro G hG
    rw [Finset.mem_compl, mem_lowWeightEventFinset_iff, satisfiesLowWeightBound_iff] at hG
    push Not at hG
    obtain ⟨w, hw1, hw_low, hGw⟩ := hG
    have hwn_real : (w : ℝ) ≤ (n : ℝ) := hw_low.trans (lowWeightThreshold_le_nat hq1)
    have hwn : w ≤ n := by exact_mod_cast hwn_real
    exact Finset.mem_biUnion.mpr
      ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hw1, hwn⟩, hw_low⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ G, hGw⟩⟩
  have hmarkov : ∀ w ∈ S,
      uniformMatrixProb (P w) ≤ expectedWeightMu n k (Fintype.card F) w := by
    intro w _
    have hm := uniformMatrixProb_filter_le_uniformMatrixExpect_div
      (fun G : Matrix (Fin k) (Fin n) F ↦ generatorWeightCountReal G w)
      (fun G ↦ by rw [generatorWeightCountReal_def]; exact Nat.cast_nonneg _) one_pos
    rwa [div_one, uniformMatrixExpect_generatorWeightCountReal] at hm
  calc uniformMatrixProb (lowWeightEventFinset F k n)ᶜ
      ≤ uniformMatrixProb (S.biUnion P) := uniformMatrixProb_mono_of_subset hcov
    _ ≤ ∑ w ∈ S, uniformMatrixProb (P w) := uniformMatrixProb_biUnion_le S P
    _ ≤ ∑ w ∈ S, expectedWeightMu n k (Fintype.card F) w := Finset.sum_le_sum hmarkov
    _ ≤ 4 * Real.exp 1 * (n : ℝ) ^ 2 * Real.exp (-(n : ℝ)) :=
        sum_expectedWeightMu_lowWeight_le hn1 hkn hq2

/-- **Pointwise Chebyshev concentration bound for $N_w$**:
for $1 \le k \le n$, $n - k + 5 \le w \le n$, and $2n \le q$,
$$\mathbb{P}\left(|N_w - \mu_w| \ge \frac{\mu_w}{n}\right) \le \frac{4(2q + 1)}{n^3}.$$ -/
theorem uniformMatrixProb_abs_generatorWeightCountReal_sub_ge_le
    [Field F] [Fintype F] [DecidableEq F]
    {k n w : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) (hw : n - k + 5 ≤ w) (hwn : w ≤ n)
    (hnq : 2 * n ≤ Fintype.card F) :
    uniformMatrixProb (Finset.univ.filter fun G : Matrix (Fin k) (Fin n) F ↦
      expectedWeightMu n k (Fintype.card F) w / (n : ℝ) ≤
        |generatorWeightCountReal G w - expectedWeightMu n k (Fintype.card F) w|) ≤
      4 * (2 * (Fintype.card F : ℝ) + 1) / (n : ℝ) ^ 3 := by
  have hn5 : 5 ≤ n := by omega
  have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmu_pos : 0 < expectedWeightMu n k (Fintype.card F) w :=
    expectedWeightMu_pos hk1 hwn hq2
  have hε_pos : 0 < expectedWeightMu n k (Fintype.card F) w / (n : ℝ) :=
    div_pos hmu_pos hn_pos
  have hcheb := uniformMatrixProb_abs_sub_ge_le_uniformMatrixVar_div
    (fun G : Matrix (Fin k) (Fin n) F ↦ generatorWeightCountReal G w) hε_pos
  rw [uniformMatrixExpect_generatorWeightCountReal] at hcheb
  have hrew :
      uniformMatrixVar (fun G : Matrix (Fin k) (Fin n) F ↦ generatorWeightCountReal G w) /
          (expectedWeightMu n k (Fintype.card F) w / (n : ℝ)) ^ 2 =
        (n : ℝ) ^ 2 *
          uniformMatrixVar (fun G : Matrix (Fin k) (Fin n) F ↦ generatorWeightCountReal G w) /
          (expectedWeightMu n k (Fintype.card F) w) ^ 2 := by
    rw [div_pow, div_div_eq_mul_div, mul_comm]
  rw [hrew] at hcheb
  exact hcheb.trans (chebyshev_ratio_le_four_mul_div_pow_three hk1 hkn hw hwn hnq
    (uniformMatrixVar_generatorWeightCountReal_le (F := F) k n w))

/-- **High-weight complement probability bound**:
for $1 \le k \le n$, $2n \le q$, and $18q \le n^2$,
$$\mathbb{P}(F_{\mathrm{up}}^c) \le \frac{4(2q + 1)}{n^2}.$$ -/
theorem uniformMatrixProb_compl_highWeightEventFinset_le
    [Field F] [Fintype F] [DecidableEq F]
    {k n : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (hnq : 2 * n ≤ Fintype.card F) (hqn2 : 18 * Fintype.card F ≤ n ^ 2) :
    uniformMatrixProb (highWeightEventFinset F k n)ᶜ ≤
      4 * (2 * (Fintype.card F : ℝ) + 1) / (n : ℝ) ^ 2 := by
  let S : Finset ℕ := Finset.Icc (n - k + 5) n
  let P : ℕ → Finset (Matrix (Fin k) (Fin n) F) := fun w ↦
    Finset.univ.filter fun G : Matrix (Fin k) (Fin n) F ↦
      expectedWeightMu n k (Fintype.card F) w / (n : ℝ) ≤
        |generatorWeightCountReal G w - expectedWeightMu n k (Fintype.card F) w|
  have hcov : (highWeightEventFinset F k n)ᶜ ⊆ S.biUnion P := by
    intro G hG
    rw [Finset.mem_compl, mem_highWeightEventFinset_iff] at hG
    by_contra hnot
    apply hG
    rw [satisfiesHighWeightApprox_iff]
    intro w hw_up hwn
    have hwS : w ∈ S := Finset.mem_Icc.mpr ⟨hw_up, hwn⟩
    have hnotP : G ∉ P w := fun hGP ↦ hnot (Finset.mem_biUnion.mpr ⟨w, hwS, hGP⟩)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le, P] at hnotP
    have habs := abs_lt.mp hnotP
    have hlo : expectedWeightMu n k (Fintype.card F) w * (1 - 1 / (n : ℝ)) ≤
        generatorWeightCountReal G w := by
      have : expectedWeightMu n k (Fintype.card F) w * (1 - 1 / (n : ℝ)) =
          expectedWeightMu n k (Fintype.card F) w -
            expectedWeightMu n k (Fintype.card F) w / (n : ℝ) := by ring
      linarith [habs.1]
    have hhi : generatorWeightCountReal G w ≤
        expectedWeightMu n k (Fintype.card F) w * (1 + 1 / (n : ℝ)) := by
      have : expectedWeightMu n k (Fintype.card F) w * (1 + 1 / (n : ℝ)) =
          expectedWeightMu n k (Fintype.card F) w +
            expectedWeightMu n k (Fintype.card F) w / (n : ℝ) := by ring
      linarith [habs.2]
    have hw1 : n - k + 1 ≤ w := by omega
    exact mdsWeightLambda_approx_of_expectedWeightMu_approx hk1 hkn hw1 hwn hnq hqn2 hlo hhi
  calc uniformMatrixProb (highWeightEventFinset F k n)ᶜ
      ≤ uniformMatrixProb (S.biUnion P) := uniformMatrixProb_mono_of_subset hcov
    _ ≤ ∑ w ∈ S, uniformMatrixProb (P w) := uniformMatrixProb_biUnion_le S P
    _ ≤ 4 * (2 * (Fintype.card F : ℝ) + 1) / (n : ℝ) ^ 2 := by
        refine sum_highWeight_chebyshev_bound_le fun w hw ↦ ?_
        obtain ⟨hw_up, hwn⟩ := Finset.mem_Icc.mp hw
        exact uniformMatrixProb_abs_generatorWeightCountReal_sub_ge_le hk1 hkn hw_up hwn hnq

/-- **Combined intersection probability bound**:
for $13 \le n$, $1 \le k \le n$, $2n \le q$, and $18q \le n^2$,
$$1 - \frac{9q}{n^2} \le \mathbb{P}(F_{\mathrm{up}} \cap F_{\mathrm{low}}).$$ -/
theorem one_sub_nine_mul_div_sq_le_uniformMatrixProb_inter
    [Field F] [Fintype F] [DecidableEq F]
    {k n : ℕ} (hn : 13 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (hnq : 2 * n ≤ Fintype.card F) (hqn2 : 18 * Fintype.card F ≤ n ^ 2) :
    1 - 9 * (Fintype.card F : ℝ) / (n : ℝ) ^ 2 ≤
      uniformMatrixProb (highWeightEventFinset F k n ∩ lowWeightEventFinset F k n) := by
  have hn1 : 1 ≤ n := by omega
  have hnq' : n ≤ Fintype.card F := by omega
  have hlow := uniformMatrixProb_compl_lowWeightEventFinset_le (F := F) hn1 hkn
  have hhigh := uniformMatrixProb_compl_highWeightEventFinset_le (F := F) hk1 hkn hnq hqn2
  have herr := low_and_high_weight_error_sum_le hn hnq'
  have hinter := one_sub_compl_sub_compl_le_uniformMatrixProb_inter
    (highWeightEventFinset F k n) (lowWeightEventFinset F k n)
  linarith

/-! ### Section 3: Finite-$n$ and asymptotic Theorem 1 and non-vacuity witness -/

/-- **Finite-$n$ Theorem 1**:
for $13 \le n$, $1 \le k$, $k + 2 \le n$, and $2n \le q$, the number $\#\mathcal{Q}$ of
approximate-MDS $[n, k]_q$-codes and the total number $\#\mathcal{P}$ of linear $[n, k]_q$-codes
satisfy
$$\#\mathcal{P} \cdot \left(1 - \frac{18q}{n^2}\right) \le \#\mathcal{Q}.$$ -/
theorem card_approxMDSCodeFinset_ge_of_bounds
    [Field F] [Fintype F] [DecidableEq F]
    {n k : ℕ} (hn : 13 ≤ n) (hk1 : 1 ≤ k) (hkn2 : k + 2 ≤ n)
    (hnq : 2 * n ≤ Fintype.card F) :
    ((linearNKCodeFinset F n k).card : ℝ) *
      (1 - 18 * (Fintype.card F : ℝ) / (n : ℝ) ^ 2) ≤
      ((approxMDSCodeFinset F n k).card : ℝ) := by
  have hkn : k ≤ n := by omega
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn2_pos : 0 < (n : ℝ) ^ 2 := sq_pos_of_pos hn_pos
  by_cases h18 : 18 * Fintype.card F ≤ n ^ 2
  · let B := highWeightEventFinset F k n ∩ lowWeightEventFinset F k n
    have hB_inter := one_sub_nine_mul_div_sq_le_uniformMatrixProb_inter hn hk1 hkn hnq h18
    have hB_compl : uniformMatrixProb Bᶜ ≤ 9 * (Fintype.card F : ℝ) / (n : ℝ) ^ 2 := by
      rw [uniformMatrixProb_compl]
      linarith
    have hfull_half : (1 : ℝ) / 2 ≤ uniformMatrixProb (fullRankMatrixFinset F k n) :=
      one_half_le_uniformMatrixProb_fullRankMatrixFinset hkn2
    have hB_compl_nonneg : 0 ≤ uniformMatrixProb Bᶜ := by
      rw [uniformMatrixProb_def]
      exact div_nonneg (Nat.cast_nonneg _) (le_of_lt (card_matrix_pos k n))
    have hdiv_le :
        uniformMatrixProb Bᶜ / uniformMatrixProb (fullRankMatrixFinset F k n) ≤
          18 * (Fintype.card F : ℝ) / (n : ℝ) ^ 2 := by
      calc uniformMatrixProb Bᶜ / uniformMatrixProb (fullRankMatrixFinset F k n)
          ≤ (9 * (Fintype.card F : ℝ) / (n : ℝ) ^ 2) / ((1 : ℝ) / 2) :=
            div_le_div₀ (by positivity) hB_compl (by norm_num) hfull_half
        _ = 18 * (Fintype.card F : ℝ) / (n : ℝ) ^ 2 := by ring
    have hrat := one_sub_uniformMatrixProb_compl_div_le_card_div_card_linearNKCodeFinset
      hkn (approxMDSCodeFinset_subset_linearNKCodeFinset (F := F) n k)
      (fun G hfull hGB ↦ generatedCode_mem_approxMDSCodeFinset_of_mem_inter hfull hGB)
    have hrat' :
        1 - 18 * (Fintype.card F : ℝ) / (n : ℝ) ^ 2 ≤
          ((approxMDSCodeFinset F n k).card : ℝ) / ((linearNKCodeFinset F n k).card : ℝ) :=
      (sub_le_sub_left hdiv_le 1).trans hrat
    have hP_pos : 0 < ((linearNKCodeFinset F n k).card : ℝ) := by
      have hfull_pos : 0 < (fullRankMatrixFinset F k n).card := card_fullRankMatrixFinset_pos hkn
      rw [card_fullRankMatrixFinset_eq_card_linearNKCodeFinset_mul] at hfull_pos
      exact Nat.cast_pos.mpr (Nat.pos_of_mul_pos_right hfull_pos)
    rw [mul_comm]
    exact (le_div_iff₀ hP_pos).mp hrat'
  · push Not at h18
    have h18_real : (n : ℝ) ^ 2 < 18 * (Fintype.card F : ℝ) := by exact_mod_cast h18
    have hneg : 1 - 18 * (Fintype.card F : ℝ) / (n : ℝ) ^ 2 ≤ 0 := by
      have : 1 < 18 * (Fintype.card F : ℝ) / (n : ℝ) ^ 2 := (one_lt_div hn2_pos).mpr h18_real
      linarith
    have hP_nonneg : 0 ≤ ((linearNKCodeFinset F n k).card : ℝ) := Nat.cast_nonneg _
    have hQ_nonneg : 0 ≤ ((approxMDSCodeFinset F n k).card : ℝ) := Nat.cast_nonneg _
    calc ((linearNKCodeFinset F n k).card : ℝ) *
          (1 - 18 * (Fintype.card F : ℝ) / (n : ℝ) ^ 2)
        ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hP_nonneg hneg
      _ ≤ ((approxMDSCodeFinset F n k).card : ℝ) := hQ_nonneg

/-- **Theorem 1: Approximate MDS property of linear codes with super-linear field size**:
for any sequences $k, q : \mathbb{N} \to \mathbb{N}$ and family of finite fields
$F : \mathbb{N} \to \mathrm{Type}*$ with $\#(F(n)) = q(n)$ satisfying the super-linear field-size
regime `SatisfiesSuperLinearRegime k q`, for all sufficiently large $n$,
$$\#\mathcal{P}_n \cdot \left(1 - \frac{18 q(n)}{n^2}\right) \le \#\mathcal{Q}_n.$$ -/
theorem eventually_card_approxMDSCodeFinset_ge
    {k q : ℕ → ℕ} (F : ℕ → Type*)
    [∀ n, Field (F n)] [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)]
    (hq : ∀ n, Fintype.card (F n) = q n)
    (hreg : SatisfiesSuperLinearRegime k q) :
    ∀ᶠ n in Filter.atTop,
      ((linearNKCodeFinset (F n) n (k n)).card : ℝ) *
        (1 - 18 * (q n : ℝ) / (n : ℝ) ^ 2) ≤
        ((approxMDSCodeFinset (F n) n (k n)).card : ℝ) := by
  filter_upwards [hreg.eventually_thresholds] with n ⟨hn13, hk1, hkn2, hnq⟩
  rw [← hq n] at hnq ⊢
  exact card_approxMDSCodeFinset_ge_of_bounds hn13 hk1 hkn2 hnq

/-- **Asymptotic proportion corollary of Theorem 1**:
under the super-linear field-size regime `SatisfiesSuperLinearRegime k q`, if in addition
$q(n) / n^2 \to 0$ as $n \to \infty$, then the proportion of approximate-MDS
$[n, k(n)]_{q(n)}$-codes converges to $1$:
$$\frac{\#\mathcal{Q}_n}{\#\mathcal{P}_n} \longrightarrow 1 \quad (n \to \infty).$$ -/
theorem tendsto_card_approxMDSCodeFinset_div_atTop_nhds_one
    {k q : ℕ → ℕ} (F : ℕ → Type*)
    [∀ n, Field (F n)] [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)]
    (hq : ∀ n, Fintype.card (F n) = q n)
    (hreg : SatisfiesSuperLinearRegime k q)
    (hq_o : Filter.Tendsto (fun n : ℕ ↦ (q n : ℝ) / (n : ℝ) ^ 2) Filter.atTop (nhds 0)) :
    Filter.Tendsto
      (fun n : ℕ ↦
        ((approxMDSCodeFinset (F n) n (k n)).card : ℝ) /
          ((linearNKCodeFinset (F n) n (k n)).card : ℝ))
      Filter.atTop (nhds 1) := by
  have hlower_tendsto :
      Filter.Tendsto (fun n : ℕ ↦ 1 - 18 * ((q n : ℝ) / (n : ℝ) ^ 2))
        Filter.atTop (nhds 1) := by
    have hmul := hq_o.const_mul 18
    rw [mul_zero] at hmul
    have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub hmul
    simpa only [sub_zero] using hsub
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower_tendsto tendsto_const_nhds ?_ ?_
  · filter_upwards [hreg.eventually_thresholds,
      eventually_card_approxMDSCodeFinset_ge F hq hreg] with n ⟨_, _, hkn2, _⟩ hcard
    have hkn : k n ≤ n := by omega
    have hP_pos : 0 < ((linearNKCodeFinset (F n) n (k n)).card : ℝ) := by
      have hfull_pos : 0 < (fullRankMatrixFinset (F n) (k n) n).card :=
        card_fullRankMatrixFinset_pos hkn
      rw [card_fullRankMatrixFinset_eq_card_linearNKCodeFinset_mul] at hfull_pos
      exact Nat.cast_pos.mpr (Nat.pos_of_mul_pos_right hfull_pos)
    rw [le_div_iff₀ hP_pos, mul_comm, ← mul_div_assoc]
    exact hcard
  · filter_upwards [hreg.eventually_thresholds] with n ⟨_, _, hkn2, _⟩
    have hkn : k n ≤ n := by omega
    have hP_pos : 0 < ((linearNKCodeFinset (F n) n (k n)).card : ℝ) := by
      have hfull_pos : 0 < (fullRankMatrixFinset (F n) (k n) n).card :=
        card_fullRankMatrixFinset_pos hkn
      rw [card_fullRankMatrixFinset_eq_card_linearNKCodeFinset_mul] at hfull_pos
      exact Nat.cast_pos.mpr (Nat.pos_of_mul_pos_right hfull_pos)
    rw [div_le_one hP_pos]
    exact_mod_cast Finset.card_le_card
      (approxMDSCodeFinset_subset_linearNKCodeFinset (F := F n) n (k n))

private lemma tendsto_nat_sqrt_atTop :
    Filter.Tendsto (fun n : ℕ ↦ (n.sqrt : ℝ)) Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro b
  let m : ℕ := Nat.ceil (max 0 b)
  refine ⟨m * m, fun n hn ↦ ?_⟩
  have hm_le : m ≤ n.sqrt := by
    rw [← Nat.sqrt_eq m]
    exact Nat.sqrt_le_sqrt hn
  have hm_real : (m : ℝ) ≤ (n.sqrt : ℝ) := by exact_mod_cast hm_le
  exact (le_max_right 0 b).trans ((Nat.le_ceil _).trans hm_real)

/-- **Intended-domain non-vacuity witness for Theorem 1**:
there exist explicit dimension and prime-power field-size sequences
$k, q : \mathbb{N} \to \mathbb{N}$ ($k(n) = \lfloor n / 2 \rfloor$ and
$q(n) = 2^{\lfloor \log_2(n \lfloor \sqrt{n} \rfloor + 1) \rfloor + 1}$)
satisfying the super-linear field-size regime `SatisfiesSuperLinearRegime k q`,
`IsPrimePow (q n)` for every $n \in \mathbb{N}$, and $q(n) / n^2 \to 0$ as $n \to \infty$. -/
theorem exists_superLinearRegime_prime_power_witness :
    ∃ k q : ℕ → ℕ,
      SatisfiesSuperLinearRegime k q ∧
        (∀ n : ℕ, IsPrimePow (q n)) ∧
        Filter.Tendsto (fun n : ℕ ↦ (q n : ℝ) / (n : ℝ) ^ 2) Filter.atTop (nhds 0) := by
  let k : ℕ → ℕ := fun n ↦ n / 2
  let q : ℕ → ℕ := fun n ↦ 2 ^ (Nat.log 2 (n * n.sqrt + 1) + 1)
  have hq_ge : ∀ n : ℕ, n * n.sqrt ≤ q n := fun n ↦
    le_of_lt (Nat.lt_succ_self (n * n.sqrt) |>.trans
      (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n * n.sqrt + 1)))
  have hq_le : ∀ n : ℕ, q n ≤ 2 * (n * n.sqrt + 1) := by
    intro n
    dsimp [q]
    rw [pow_succ']
    exact Nat.mul_le_mul_left 2
      (Nat.pow_log_le_self 2 (Nat.succ_ne_zero (n * n.sqrt)))
  refine ⟨k, q, ?_, ?_, ?_⟩
  · rw [satisfiesSuperLinearRegime_iff]
    refine ⟨?_, ?_⟩
    · have hev_log : ∀ᶠ n : ℕ in Filter.atTop, (9 : ℝ) ≤ Real.log (n : ℝ) :=
        (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 9
      have hev_n3 : ∀ᶠ n : ℕ in Filter.atTop, 3 ≤ n := Filter.eventually_ge_atTop 3
      filter_upwards [hev_log, hev_n3] with n hlog hn3
      have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hn_real : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
      have hsqrt_ge3 : (3 : ℝ) ≤ Real.sqrt (Real.log (n : ℝ)) := by
        have h9 : (3 : ℝ) = Real.sqrt 9 := by
          rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        rw [h9]
        exact Real.sqrt_le_sqrt hlog
      have hinv_le : 1 / Real.sqrt (Real.log (n : ℝ)) ≤ 1 / 3 :=
        one_div_le_one_div_of_le (by norm_num) hsqrt_ge3
      have hk_lo_nat : n ≤ 2 * k n + 1 := by
        dsimp [k]
        omega
      have hk_hi_nat : 2 * k n ≤ n := by
        dsimp [k]
        omega
      have hk_lo_real : (n : ℝ) ≤ 2 * (k n : ℝ) + 1 := by exact_mod_cast hk_lo_nat
      have hk_hi_real : 2 * (k n : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk_hi_nat
      have hkn_ge_third : (1 : ℝ) / 3 ≤ (k n : ℝ) / (n : ℝ) := by
        rw [div_le_div_iff₀ (by norm_num) hn_pos]
        linarith
      have hkn_le_half : (k n : ℝ) / (n : ℝ) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hn_pos (by norm_num)]
        linarith
      exact ⟨hinv_le.trans hkn_ge_third, by linarith⟩
    · refine Filter.tendsto_atTop_mono' Filter.atTop ?_ tendsto_nat_sqrt_atTop
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn1
      have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn1
      rw [le_div_iff₀ hn_pos, mul_comm]
      exact_mod_cast hq_ge n
  · intro n
    exact Nat.prime_two.isPrimePow.pow (Nat.succ_ne_zero _)
  · have hupper_zero :
        Filter.Tendsto (fun n : ℕ ↦ 4 * (n.sqrt : ℝ)⁻¹) Filter.atTop (nhds 0) := by
      simpa using (tendsto_inv_atTop_zero.comp tendsto_nat_sqrt_atTop).const_mul 4
    refine squeeze_zero' ?_ ?_ hupper_zero
    · filter_upwards with n
      positivity
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn1
      have hsqrt_pos_nat : 1 ≤ n.sqrt := by
        rw [← Nat.sqrt_one]
        exact Nat.sqrt_le_sqrt hn1
      have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn1
      have hn2_pos : 0 < (n : ℝ) ^ 2 := sq_pos_of_pos hn_pos
      have hsqrt_pos : 0 < (n.sqrt : ℝ) := Nat.cast_pos.mpr hsqrt_pos_nat
      have hq_le4_nat : q n ≤ 4 * n * n.sqrt := by
        have h1 : 1 ≤ n * n.sqrt := Nat.mul_pos hn1 hsqrt_pos_nat
        calc q n ≤ 2 * (n * n.sqrt + 1) := hq_le n
          _ ≤ 2 * (n * n.sqrt + n * n.sqrt) :=
            Nat.mul_le_mul_left 2 (Nat.add_le_add_left h1 (n * n.sqrt))
          _ = 4 * n * n.sqrt := by ring
      have hsqrt_sq_nat : n.sqrt * n.sqrt ≤ n := Nat.sqrt_le n
      have hprod_nat : q n * n.sqrt ≤ 4 * n ^ 2 := by
        calc q n * n.sqrt ≤ (4 * n * n.sqrt) * n.sqrt :=
              Nat.mul_le_mul_right n.sqrt hq_le4_nat
          _ = 4 * n * (n.sqrt * n.sqrt) := by ring
          _ ≤ 4 * n * n := Nat.mul_le_mul_left (4 * n) hsqrt_sq_nat
          _ = 4 * n ^ 2 := by ring
      have hprod_real : (q n : ℝ) * (n.sqrt : ℝ) ≤ 4 * (n : ℝ) ^ 2 := by
        exact_mod_cast hprod_nat
      rw [← div_eq_mul_inv, div_le_div_iff₀ hn2_pos hsqrt_pos]
      exact hprod_real

end Papers.arxiv_2108_07651
