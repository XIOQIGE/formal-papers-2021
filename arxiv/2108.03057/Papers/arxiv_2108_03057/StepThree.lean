module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dongyang Chen, Tomasz Kania, Yingbin Ruan,
   "$(1+)$-complemented, $(1+)$-isomorphic copies of $L_{1}$ in dual Banach spaces",
   arXiv:2108.03057, https://arxiv.org/abs/2108.03057, DOI:
   https://doi.org/10.1007/s00013-022-01778-2. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2108_03057.CantorPartition
public import Papers.arxiv_2108_03057.HaglerStegallTree
public import Papers.arxiv_2108_03057.QuantitativeInvariants

import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Topology.Algebra.Module.Spaces.WeakDual

/-!
# Step 3: Isomorphic Embedding of $(\bigoplus_{n=1}^\infty \ell_\infty^n)_{\ell_1}$ via Dual $L_1$

Formalizes Step 3 of Theorem A in Chen, Kania, and Ruan (`arXiv:2108.03057`, Section 3,
lines 342–417):
$$\alpha_{(\bigoplus_{n=1}^{\infty} \ell_{\infty}^{n})_{\ell_1}}(X) \le \beta_{L_{1}}(X^{*})$$
for every real Banach space `X`.

## Main declarations

- `Papers.«arxiv-2108.03057».psiCantor`: the $(n+1)$-tuples $(\psi_{n,j})_{j=0}^n$ in
  $C(\mathrm{cantorSet}, \mathbb{R})$ built on pairwise disjoint finite coordinate blocks of
  $\{0, 1\}^{\mathbb{N}}$.
- `Papers.«arxiv-2108.03057».exists_cantorIndicator_sum_eq_psi`: representation of each
  `psiCantor n j` as a finite linear combination of `cantorIndicator`s with coefficients in
  `[-1, 1]`.
- `Papers.«arxiv-2108.03057».ell1EllInftySumToCantor`: linear isometric embedding
  $(\bigoplus_{n=1}^\infty \ell_\infty^n)_{\ell_1} \hookrightarrow
  C(\mathrm{cantorSet}, \mathbb{R})$.
- `Papers.«arxiv-2108.03057».claim2a_ell1_linfty_bounds`: Claim 2a (`main.tex:382–385`), the
  two-sided norm estimate for $\sum_{n=1}^\infty \sum_{j=0}^{n-1} t_{n,j} y_{n,j}$ in `X`.
- `Papers.«arxiv-2108.03057».step3_alpha_ell1_le_beta_L1`: Step 3 (`main.tex:342–417`),
  `alpha Ell1EllInftySum X ≤ beta L1UnitInterval (StrongDual ℝ X)`.

## Source correspondence

- `main.tex` (Section 3, lines 342–417): Step 3 and Claim 2a.

## Formalization notes

None.
-/

public section

open Filter Metric Set Topology
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2108_03057

local instance instCompactSpaceCantorSetStepThree : CompactSpace cantorSet :=
  isCompact_iff_compactSpace.mp isCompact_cantorSet

/-- Local normed group instance on `Ell1EllInftySum`. -/
noncomputable local instance instNormedAddCommGroupEll1SumStepThree :
    NormedAddCommGroup Ell1EllInftySum :=
  lp.normedAddCommGroup

/-- Local normed space instance on `Ell1EllInftySum`. -/
noncomputable local instance instNormedSpaceEll1SumStepThree :
    NormedSpace ℝ Ell1EllInftySum :=
  lp.instNormedSpace

/-- Local additive group instance on `Ell1EllInftySum`. -/
noncomputable local instance instAddCommGroupEll1SumStepThree : AddCommGroup Ell1EllInftySum :=
  instNormedAddCommGroupEll1SumStepThree.toAddCommGroup

/-- Local additive commutative monoid instance on `Ell1EllInftySum`. -/
noncomputable local instance instAddCommMonoidEll1SumStepThree : AddCommMonoid Ell1EllInftySum :=
  instNormedAddCommGroupEll1SumStepThree.toAddCommMonoid

/-- Local additive monoid instance on `Ell1EllInftySum`. -/
noncomputable local instance instAddMonoidEll1SumStepThree : AddMonoid Ell1EllInftySum :=
  instNormedAddCommGroupEll1SumStepThree.toAddMonoid

/-- Local module instance on `Ell1EllInftySum`. -/
noncomputable local instance instModuleEll1SumStepThree : Module ℝ Ell1EllInftySum :=
  instNormedSpaceEll1SumStepThree.toModule

/-- Local scalar multiplication instance on `Ell1EllInftySum`. -/
noncomputable local instance instSMulEll1SumStepThree : SMul ℝ Ell1EllInftySum :=
  instModuleEll1SumStepThree.toSMul

/-! ### 1. Isometric embedding $(\bigoplus_{n=1}^\infty \ell_\infty^n)_{\ell_1} \hookrightarrow
C(\mathrm{cantorSet}, \mathbb{R})$ -/

section Ell1SumToCantor

private def blockStart : ℕ → ℕ
  | 0 => 0
  | n + 1 => blockStart n + (n + 2)

private lemma blockStart_strictMono : StrictMono blockStart :=
  strictMono_nat_of_lt_succ fun n ↦ by simp [blockStart]

private lemma blockStart_le_of_lt {m n : ℕ} (hmn : m < n) :
    blockStart (m + 1) ≤ blockStart n :=
  blockStart_strictMono.monotone (Nat.succ_le_of_lt hmn)

private def blockCoord (n : ℕ) (j : Fin (n + 1)) : ℕ :=
  blockStart n + 1 + j.1

private lemma blockStart_lt_blockCoord (n : ℕ) (j : Fin (n + 1)) :
    blockStart n < blockCoord n j := by
  dsimp [blockCoord]; omega

private lemma blockCoord_lt_blockStart_succ (n : ℕ) (j : Fin (n + 1)) :
    blockCoord n j < blockStart (n + 1) := by
  dsimp [blockCoord, blockStart]; omega

private lemma blockStart_ne_blockCoord (m n : ℕ) (j : Fin (n + 1)) :
    blockStart m ≠ blockCoord n j := by
  rcases lt_trichotomy m n with hlt | rfl | hgt
  · have h1 := blockStart_strictMono hlt
    have h2 := blockStart_lt_blockCoord n j
    omega
  · have := blockStart_lt_blockCoord m j; omega
  · have h1 := blockCoord_lt_blockStart_succ n j
    have h2 := blockStart_le_of_lt hgt
    omega

private lemma blockCoord_eq_iff {m n : ℕ} {i : Fin (m + 1)} {j : Fin (n + 1)} :
    blockCoord m i = blockCoord n j ↔ m = n ∧ HEq i j := by
  constructor
  · intro h
    rcases lt_trichotomy m n with hlt | rfl | hgt
    · have h1 := blockCoord_lt_blockStart_succ m i
      have h2 := blockStart_le_of_lt hlt
      have h3 := blockStart_lt_blockCoord n j
      omega
    · refine ⟨rfl, heq_of_eq (Fin.ext ?_)⟩
      dsimp [blockCoord] at h; omega
    · have h1 := blockCoord_lt_blockStart_succ n j
      have h2 := blockStart_le_of_lt hgt
      have h3 := blockStart_lt_blockCoord m i
      omega
  · rintro ⟨rfl, h⟩; obtain rfl := eq_of_heq h; rfl

private noncomputable def psiFun (n : ℕ) (j : Fin (n + 1)) (z : cantorSet) : ℝ :=
  let b := cantorSetHomeomorphNatToBool z
  if (∀ k : Fin (n + 1), k.1 < j.1 → b (blockCoord n k) = false) ∧ b (blockCoord n j) = true then
    if b (blockStart n) = true then 1 else -1
  else 0

private lemma abs_psiFun_le_one (n : ℕ) (j : Fin (n + 1)) (z : cantorSet) :
    |psiFun n j z| ≤ 1 := by
  dsimp [psiFun]; split_ifs <;> norm_num

private lemma psiFun_eq_of_prefix_eq {n : ℕ} (j : Fin (n + 1)) {z₁ z₂ : cantorSet}
    (hpre : ∀ r < blockStart (n + 1),
      cantorSetHomeomorphNatToBool z₁ r = cantorSetHomeomorphNatToBool z₂ r) :
    psiFun n j z₁ = psiFun n j z₂ := by
  have hs : cantorSetHomeomorphNatToBool z₁ (blockStart n) =
      cantorSetHomeomorphNatToBool z₂ (blockStart n) :=
    hpre _ (lt_trans (blockStart_lt_blockCoord n ⟨0, Nat.succ_pos n⟩)
      (blockCoord_lt_blockStart_succ n ⟨0, Nat.succ_pos n⟩))
  have hc : ∀ k : Fin (n + 1),
      cantorSetHomeomorphNatToBool z₁ (blockCoord n k) =
        cantorSetHomeomorphNatToBool z₂ (blockCoord n k) := fun k ↦
    hpre _ (blockCoord_lt_blockStart_succ n k)
  dsimp [psiFun]; simp only [hs, hc]

private lemma psiFun_eq_sum_cantorIndicator (n : ℕ) (j : Fin (n + 1)) (z : cantorSet) :
    psiFun n j z =
      (∑ i : Fin (2 ^ (blockStart (n + 1))),
        psiFun n j (cantorSample (blockStart (n + 1)) i) •
          cantorIndicator (blockStart (n + 1)) i) z := by
  set m := blockStart (n + 1)
  obtain ⟨i₀, hi₀⟩ := exists_mem_cantorClopen m z
  rw [sum_cantorIndicator_apply_of_mem _ hi₀]
  refine psiFun_eq_of_prefix_eq j fun r hr ↦ ?_
  have hz_word : cantorSetHomeomorphNatToBool z ∈ PiNat.wordCylinder (wordOfIndex m i₀) :=
    (mem_cantorWordCylinder_iff).mp hi₀
  have hs_word : cantorSetHomeomorphNatToBool (cantorSample m i₀) ∈
      PiNat.wordCylinder (wordOfIndex m i₀) :=
    (mem_cantorWordCylinder_iff).mp (cantorSample_mem m i₀)
  have hlen : r < (wordOfIndex m i₀).length := by simpa using hr
  rw [PiNat.mem_wordCylinder_iff.mp hz_word r hlen,
    PiNat.mem_wordCylinder_iff.mp hs_word r hlen]

/-- The $(n+1)$-tuple of continuous functions $(\psi_{n,j})_{j=0}^n$ in
$C(\mathrm{cantorSet}, \mathbb{R})$ supported on the $n$-th coordinate block of size $n + 2$. -/
noncomputable def psiCantor (n : ℕ) (j : Fin (n + 1)) : C(cantorSet, ℝ) where
  toFun := psiFun n j
  continuous_toFun := by
    have heq : psiFun n j =
        (∑ i : Fin (2 ^ (blockStart (n + 1))),
          psiFun n j (cantorSample (blockStart (n + 1)) i) •
            cantorIndicator (blockStart (n + 1)) i) :=
      funext (psiFun_eq_sum_cantorIndicator n j)
    rw [heq]
    exact ContinuousMap.continuous _

private lemma psiCantor_apply (n : ℕ) (j : Fin (n + 1)) (z : cantorSet) :
    psiCantor n j z = psiFun n j z :=
  rfl

/-- Each `psiCantor n j` equals a finite linear combination of `cantorIndicator`s with
coefficients in `[-1, 1]`. -/
theorem exists_cantorIndicator_sum_eq_psi (n : ℕ) (j : Fin (n + 1)) :
    ∃ (m : ℕ) (a : Fin (2 ^ m) → ℝ),
      (∀ i : Fin (2 ^ m), |a i| ≤ 1) ∧
      psiCantor n j = ∑ i : Fin (2 ^ m), a i • cantorIndicator m i := by
  refine ⟨blockStart (n + 1),
    fun i ↦ psiFun n j (cantorSample (blockStart (n + 1)) i),
    fun i ↦ abs_psiFun_le_one n j _,
    ContinuousMap.ext (psiFun_eq_sum_cantorIndicator n j)⟩

private lemma psiCantor_disjoint_support {n : ℕ} {j₁ j₂ : Fin (n + 1)} (hne : j₁ ≠ j₂)
    (z : cantorSet) : ¬ (psiCantor n j₁ z ≠ 0 ∧ psiCantor n j₂ z ≠ 0) := by
  rintro ⟨h1, h2⟩
  simp only [psiCantor_apply, psiFun, ne_eq, ite_eq_right_iff, not_forall] at h1 h2
  obtain ⟨⟨hall1, hb1⟩, _⟩ := h1
  obtain ⟨⟨hall2, hb2⟩, _⟩ := h2
  rcases lt_trichotomy j₁.1 j₂.1 with hlt | heq | hgt
  · have := hall2 j₁ hlt; rw [this] at hb1; exact Bool.false_ne_true hb1
  · exact hne (Fin.ext heq)
  · have := hall1 j₂ hgt; rw [this] at hb2; exact Bool.false_ne_true hb2

private lemma norm_sum_psiCantor_le (n : ℕ) (v : Fin (n + 1) → ℝ) :
    ‖∑ j : Fin (n + 1), v j • psiCantor n j‖ ≤
      ((Finset.univ.sup fun j : Fin (n + 1) ↦ ‖v j‖₊ : ℝ≥0) : ℝ) := by
  set M : ℝ := ((Finset.univ.sup fun j : Fin (n + 1) ↦ ‖v j‖₊ : ℝ≥0) : ℝ)
  rw [ContinuousMap.norm_le _ (NNReal.coe_nonneg _)]
  intro z
  by_cases hex : ∃ j₀ : Fin (n + 1), psiCantor n j₀ z ≠ 0
  · obtain ⟨j₀, hj₀⟩ := hex
    rw [ContinuousMap.sum_apply, Finset.sum_eq_single j₀]
    · simp only [ContinuousMap.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul]
      have hv_le : |v j₀| ≤ M := by
        rw [← Real.norm_eq_abs, ← coe_nnNorm]
        exact NNReal.coe_le_coe.mpr
          (Finset.le_sup (f := fun j : Fin (n + 1) ↦ ‖v j‖₊) (Finset.mem_univ j₀))
      calc |v j₀| * |psiCantor n j₀ z| ≤ M * 1 :=
            mul_le_mul hv_le (abs_psiFun_le_one n j₀ z) (abs_nonneg _) (NNReal.coe_nonneg _)
        _ = M := mul_one M
    · intro j _ hne
      have hj0 : psiCantor n j z = 0 := by
        by_contra hne0; exact psiCantor_disjoint_support hne z ⟨hne0, hj₀⟩
      simp [hj0]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ j₀))
  · push Not at hex
    rw [ContinuousMap.sum_apply]
    have hzero : (∑ j : Fin (n + 1), (v j • psiCantor n j) z) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by simp [hex j]
    rw [hzero, norm_zero]
    exact NNReal.coe_nonneg _

private lemma abs_le_norm_sum_psiCantor (n : ℕ) (v : Fin (n + 1) → ℝ) (j₀ : Fin (n + 1)) :
    |v j₀| ≤ ‖∑ j : Fin (n + 1), v j • psiCantor n j‖ := by
  let b : ℕ → Bool := fun r ↦
    if r = blockStart n then decide (0 ≤ v j₀)
    else if r = blockCoord n j₀ then true
    else false
  let z : cantorSet := cantorSetHomeomorphNatToBool.symm b
  have hb_start : cantorSetHomeomorphNatToBool z (blockStart n) = decide (0 ≤ v j₀) := by
    simp [z, b]
  have hb_coord : ∀ j : Fin (n + 1),
      cantorSetHomeomorphNatToBool z (blockCoord n j) = decide (j = j₀) := fun j ↦ by
    have hne : blockCoord n j ≠ blockStart n := (blockStart_ne_blockCoord n n j).symm
    simp only [z, cantorSetHomeomorphNatToBool.apply_symm_apply, b, hne, ↓reduceIte]
    by_cases hij : j = j₀
    · subst hij; simp
    · have hne_c : blockCoord n j ≠ blockCoord n j₀ := fun h ↦
        hij (eq_of_heq (blockCoord_eq_iff.mp h).2)
      simp [hij, hne_c]
  have heval : (∑ j : Fin (n + 1), v j • psiCantor n j) z = |v j₀| := by
    rw [ContinuousMap.sum_apply, Finset.sum_eq_single j₀]
    · simp only [ContinuousMap.smul_apply, smul_eq_mul, psiCantor_apply, psiFun, hb_coord,
        hb_start, decide_eq_true_eq]
      have hcond : (∀ k : Fin (n + 1), k.1 < j₀.1 → decide (k = j₀) = false) ∧ True :=
        ⟨fun k hk ↦ decide_eq_false (fun hkeq ↦ by subst hkeq; omega), trivial⟩
      rw [ite_eq_left hcond]
      by_cases hv : 0 ≤ v j₀
      · simp [hv, abs_of_nonneg hv]
      · simp only [hv, ↓reduceIte, mul_neg, mul_one]
        exact (abs_of_neg (lt_of_not_ge hv)).symm
    · intro j _ hne
      simp [psiCantor_apply, psiFun, hb_coord, hne]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ j₀))
  calc |v j₀| = ‖(∑ j : Fin (n + 1), v j • psiCantor n j) z‖ := by
        rw [heval, Real.norm_eq_abs, abs_abs]
    _ ≤ ‖∑ j : Fin (n + 1), v j • psiCantor n j‖ := ContinuousMap.norm_coe_le_norm _ z

private lemma norm_sum_psiCantor_eq_linfty (n : ℕ) (u : lp (fun _ : Fin (n + 1) ↦ ℝ) ⊤) :
    ‖∑ j : Fin (n + 1), u j • psiCantor n j‖ = ‖u‖ := by
  apply le_antisymm
  · refine (norm_sum_psiCantor_le n (fun j ↦ u j)).trans ?_
    rw [← coe_nnNorm]
    refine NNReal.coe_le_coe.mpr (Finset.sup_le fun j _ ↦ ?_)
    rw [← NNReal.coe_le_coe, coe_nnNorm, coe_nnNorm]
    exact lp.norm_apply_le_norm (p := ⊤) (by simp) u j
  · refine lp.norm_le_of_forall_le (norm_nonneg _) fun j ↦ ?_
    rw [Real.norm_eq_abs]
    exact abs_le_norm_sum_psiCantor n (fun k ↦ u k) j

private noncomputable def ell1BlockTerm (t : Ell1EllInftySum) (n : ℕ) : C(cantorSet, ℝ) :=
  ∑ j : Fin (n + 1), t n j • psiCantor n j

private lemma norm_ell1BlockTerm (t : Ell1EllInftySum) (n : ℕ) :
    ‖ell1BlockTerm t n‖ = ‖t n‖ :=
  norm_sum_psiCantor_eq_linfty n (t n)

private lemma summable_norm_ell1BlockTerm (t : Ell1EllInftySum) :
    Summable (fun n : ℕ ↦ ‖ell1BlockTerm t n‖) := by
  have ht : Summable (fun n : ℕ ↦ ‖t n‖ ^ (1 : ℝ≥0∞).toReal) :=
    (lp.memℓp t).summable (by simp)
  simpa only [ENNReal.toReal_one, Real.rpow_one, norm_ell1BlockTerm] using ht

private lemma tsum_norm_ell1BlockTerm (t : Ell1EllInftySum) :
    (∑' n : ℕ, ‖ell1BlockTerm t n‖) = ‖t‖ := by
  have hlp := lp.norm_eq_tsum_rpow (p := 1) (by simp) t
  simp only [ENNReal.toReal_one, Real.rpow_one, div_one, norm_ell1BlockTerm] at hlp ⊢
  exact hlp.symm

private lemma summable_ell1BlockTerm (t : Ell1EllInftySum) :
    Summable (ell1BlockTerm t) :=
  Summable.of_norm (summable_norm_ell1BlockTerm t)

private lemma norm_tsum_ell1BlockTerm (t : Ell1EllInftySum) :
    ‖∑' n : ℕ, ell1BlockTerm t n‖ = ‖t‖ := by
  apply le_antisymm
  · exact (norm_tsum_le_tsum_norm (summable_norm_ell1BlockTerm t)).trans_eq
      (tsum_norm_ell1BlockTerm t)
  · classical
    let j_max : ∀ n : ℕ, Fin (n + 1) := fun n ↦
      (Finset.exists_max_image Finset.univ (fun j : Fin (n + 1) ↦ ‖t n j‖)
        Finset.univ_nonempty).choose
    have hj_max_spec : ∀ (n : ℕ) (j : Fin (n + 1)),
        ‖t n j‖ ≤ ‖t n (j_max n)‖ := fun n j ↦
      (Finset.exists_max_image Finset.univ (fun j : Fin (n + 1) ↦ ‖t n j‖)
        Finset.univ_nonempty).choose_spec.2 j (Finset.mem_univ j)
    have hnorm_at_max : ∀ n : ℕ, |t n (j_max n)| = ‖t n‖ := fun n ↦ by
      rw [← Real.norm_eq_abs]
      refine le_antisymm (lp.norm_apply_le_norm (p := ⊤) (by simp) (t n) (j_max n)) ?_
      exact lp.norm_le_of_forall_le (norm_nonneg _) (hj_max_spec n)
    let b : ℕ → Bool := fun r ↦
      decide (∃ n : ℕ, (r = blockStart n ∧ 0 ≤ t n (j_max n)) ∨
        r = blockCoord n (j_max n))
    let z : cantorSet := cantorSetHomeomorphNatToBool.symm b
    have hb_start : ∀ n : ℕ,
        cantorSetHomeomorphNatToBool z (blockStart n) =
          decide (0 ≤ t n (j_max n)) := fun n ↦ by
      simp only [z, cantorSetHomeomorphNatToBool.apply_symm_apply, b, decide_eq_decide]
      constructor
      · rintro ⟨m, ⟨hm, hnonneg⟩ | hcoord⟩
        · obtain rfl := blockStart_strictMono.injective hm; exact hnonneg
        · exact False.elim (blockStart_ne_blockCoord n m (j_max m) hcoord)
      · intro hnonneg; exact ⟨n, Or.inl ⟨rfl, hnonneg⟩⟩
    have hb_coord : ∀ (n : ℕ) (j : Fin (n + 1)),
        cantorSetHomeomorphNatToBool z (blockCoord n j) = decide (j = j_max n) := fun n j ↦ by
      simp only [z, cantorSetHomeomorphNatToBool.apply_symm_apply, b, decide_eq_decide]
      constructor
      · rintro ⟨m, ⟨hstart, _⟩ | hcoord⟩
        · exact False.elim (blockStart_ne_blockCoord m n j hstart.symm)
        · obtain ⟨rfl, hheq⟩ := blockCoord_eq_iff.mp hcoord
          exact eq_of_heq hheq
      · rintro rfl; exact ⟨n, Or.inr rfl⟩
    have heval_term : ∀ n : ℕ, ell1BlockTerm t n z = ‖t n‖ := fun n ↦ by
      dsimp [ell1BlockTerm]
      rw [ContinuousMap.sum_apply, Finset.sum_eq_single (j_max n)]
      · simp only [ContinuousMap.smul_apply, smul_eq_mul, psiCantor_apply, psiFun, hb_coord,
          hb_start, decide_eq_true_eq]
        have hcond : (∀ k : Fin (n + 1), k.1 < (j_max n).1 → decide (k = j_max n) = false) ∧ True :=
          ⟨fun k hk ↦ decide_eq_false (fun hkeq ↦ by subst hkeq; omega), trivial⟩
        rw [ite_eq_left hcond]
        by_cases hv : 0 ≤ t n (j_max n)
        · simp [hv, ← hnorm_at_max n, abs_of_nonneg hv]
        · simp only [hv, ↓reduceIte, mul_neg, mul_one, ← hnorm_at_max n]
          exact (abs_of_neg (lt_of_not_ge hv)).symm
      · intro j _ hne
        simp [psiCantor_apply, psiFun, hb_coord, hne]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ (j_max n)))
    have hfin_le : ∀ N : ℕ,
        (∑ n ∈ Finset.range N, ‖t n‖) ≤ ‖∑ n ∈ Finset.range N, ell1BlockTerm t n‖ := fun N ↦ by
      have hsum_eq : (∑ n ∈ Finset.range N, ‖t n‖) =
          (∑ n ∈ Finset.range N, ell1BlockTerm t n) z := by
        rw [ContinuousMap.sum_apply]
        exact Finset.sum_congr rfl fun n _ ↦ (heval_term n).symm
      rw [hsum_eq]
      calc (∑ n ∈ Finset.range N, ell1BlockTerm t n) z
          ≤ |(∑ n ∈ Finset.range N, ell1BlockTerm t n) z| := le_abs_self _
        _ = ‖(∑ n ∈ Finset.range N, ell1BlockTerm t n) z‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖∑ n ∈ Finset.range N, ell1BlockTerm t n‖ := ContinuousMap.norm_coe_le_norm _ z
    have ht_norm_sum : Summable (fun n : ℕ ↦ ‖t n‖) := by
      simpa only [norm_ell1BlockTerm] using summable_norm_ell1BlockTerm t
    have hlim1 : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, ‖t n‖) atTop (𝓝 ‖t‖) := by
      have hts : (∑' n : ℕ, ‖t n‖) = ‖t‖ := by
        simpa only [norm_ell1BlockTerm] using tsum_norm_ell1BlockTerm t
      rw [← hts]
      exact ht_norm_sum.hasSum.tendsto_sum_nat
    have hlim2 : Tendsto (fun N : ℕ ↦ ‖∑ n ∈ Finset.range N, ell1BlockTerm t n‖) atTop
        (𝓝 ‖∑' n : ℕ, ell1BlockTerm t n‖) :=
      (continuous_norm.tendsto _).comp (summable_ell1BlockTerm t).hasSum.tendsto_sum_nat
    exact le_of_tendsto_of_tendsto hlim1 hlim2 (Eventually.of_forall hfin_le)

/-- Canonical linear isometric embedding
$(\bigoplus_{n=1}^\infty \ell_\infty^n)_{\ell_1} \hookrightarrow C(\mathrm{cantorSet}, \mathbb{R})$
mapping $(t_{n,j})$ to $\sum_{n=0}^\infty \sum_{j=0}^n t_{n,j} \psi_{n,j}$. -/
noncomputable def ell1EllInftySumToCantor : Ell1EllInftySum →ₗᵢ[ℝ] C(cantorSet, ℝ) where
  toFun t := ∑' n : ℕ, ell1BlockTerm t n
  map_add' t₁ t₂ := by
    have hterm : ∀ n : ℕ, ell1BlockTerm (t₁ + t₂) n = ell1BlockTerm t₁ n + ell1BlockTerm t₂ n := by
      intro n
      dsimp [ell1BlockTerm]
      simp only [add_smul, Finset.sum_add_distrib]
    simp_rw [hterm]
    exact (summable_ell1BlockTerm t₁).tsum_add (summable_ell1BlockTerm t₂)
  map_smul' c t := by
    have hterm : ∀ n : ℕ, ell1BlockTerm (c • t) n = c • ell1BlockTerm t n := by
      intro n
      dsimp [ell1BlockTerm]
      simp only [mul_smul, Finset.smul_sum]
    simp_rw [hterm, RingHom.id_apply]
    exact (summable_ell1BlockTerm t).tsum_const_smul c
  norm_map' := norm_tsum_ell1BlockTerm

/-- Evaluation formula for `ell1EllInftySumToCantor`. -/
theorem ell1EllInftySumToCantor_apply (t : Ell1EllInftySum) :
    ell1EllInftySumToCantor t =
      ∑' n : ℕ, ∑ j : Fin (n + 1), t n j • psiCantor n j := by
  simp [ell1EllInftySumToCantor, ell1BlockTerm]

end Ell1SumToCantor

/-! ### 2. Weak*-compact nested tree cells $W_{n,i} \subseteq B_{X^*}$, compact space $K$, and
Claim 2a (`main.tex:358–411`) -/

section WeakStarTreeAndClaim2a

private noncomputable def weakStarCell {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (x : (n : ℕ) → Fin (2 ^ n) → X) (ε_seq : ℕ → ℝ) :
    (n : ℕ) → Fin (2 ^ n) → Set (StrongDual ℝ X)
  | 0, i =>
      Metric.closedBall (0 : StrongDual ℝ X) 1 ∩
        {φ : StrongDual ℝ X | |φ (x 0 i) - 1| ≤ ε_seq 0}
  | n + 1, l =>
      weakStarCell x ε_seq n
          ⟨l.1 / 2, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_le l.2 (by rw [pow_succ']))⟩ ∩
        {φ : StrongDual ℝ X |
          |φ (x (n + 1) l) - 1| ≤ ε_seq (n + 1) ∧
          ∀ j : Fin (2 ^ (n + 1)), j ≠ l → |φ (x (n + 1) j)| ≤ ε_seq (n + 1)}

private lemma weakStarCell_subset_closedBall {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (x : (n : ℕ) → Fin (2 ^ n) → X) (ε_seq : ℕ → ℝ) (n : ℕ) (i : Fin (2 ^ n)) :
    weakStarCell x ε_seq n i ⊆ Metric.closedBall (0 : StrongDual ℝ X) 1 := by
  induction n with
  | zero => exact Set.inter_subset_left
  | succ n ih => exact Set.inter_subset_left.trans (ih _)

private lemma weakStarCell_parent {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (x : (n : ℕ) → Fin (2 ^ n) → X) (ε_seq : ℕ → ℝ) (n : ℕ) (l : Fin (2 ^ (n + 1))) :
    weakStarCell x ε_seq (n + 1) l ⊆
      weakStarCell x ε_seq n
        ⟨l.1 / 2, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_le l.2 (by rw [pow_succ']))⟩ :=
  Set.inter_subset_left

private lemma weakStarCell_isCompact {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (x : (n : ℕ) → Fin (2 ^ n) → X) (ε_seq : ℕ → ℝ) (n : ℕ) (i : Fin (2 ^ n)) :
    IsCompact (WeakDual.toStrongDual ⁻¹' (weakStarCell x ε_seq n i)) := by
  induction n with
  | zero =>
    have hclosed : IsClosed {ψ : WeakDual ℝ X | |ψ (x 0 i) - 1| ≤ ε_seq 0} :=
      isClosed_Iic.preimage (((WeakDual.eval_continuous (x 0 i)).sub continuous_const).abs)
    exact (WeakDual.isCompact_closedBall (0 : StrongDual ℝ X) 1).inter_right hclosed
  | succ n ih =>
    let l := i
    have hclosed1 : IsClosed {ψ : WeakDual ℝ X | |ψ (x (n + 1) l) - 1| ≤ ε_seq (n + 1)} :=
      isClosed_Iic.preimage (((WeakDual.eval_continuous (x (n + 1) l)).sub continuous_const).abs)
    have hclosed2 : IsClosed
        {ψ : WeakDual ℝ X |
          ∀ j : Fin (2 ^ (n + 1)), j ≠ l → |ψ (x (n + 1) j)| ≤ ε_seq (n + 1)} := by
      have heq : {ψ : WeakDual ℝ X |
            ∀ j : Fin (2 ^ (n + 1)), j ≠ l → |ψ (x (n + 1) j)| ≤ ε_seq (n + 1)} =
          ⋂ (j : Fin (2 ^ (n + 1))) (_ : j ≠ l),
            {ψ : WeakDual ℝ X | |ψ (x (n + 1) j)| ≤ ε_seq (n + 1)} := by
        ext ψ; simp
      rw [heq]
      exact isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
        isClosed_Iic.preimage (WeakDual.eval_continuous (x (n + 1) j)).abs
    have hsub : WeakDual.toStrongDual ⁻¹' (weakStarCell x ε_seq (n + 1) l) =
        (WeakDual.toStrongDual ⁻¹' (weakStarCell x ε_seq n
          ⟨l.1 / 2, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_le l.2 (by rw [pow_succ']))⟩)) ∩
        ({ψ : WeakDual ℝ X | |ψ (x (n + 1) l) - 1| ≤ ε_seq (n + 1)} ∩
         {ψ : WeakDual ℝ X |
           ∀ j : Fin (2 ^ (n + 1)), j ≠ l → |ψ (x (n + 1) j)| ≤ ε_seq (n + 1)}) := by
      ext ψ; rfl
    rw [hsub]
    exact (ih _).inter_right (hclosed1.inter hclosed2)

private lemma weakStarCell_disjoint {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (x : (n : ℕ) → Fin (2 ^ n) → X) {ε_seq : ℕ → ℝ} (hε_half : ∀ n, ε_seq n < 1 / 2)
    {n : ℕ} {i j : Fin (2 ^ n)} (hij : i ≠ j) :
    Disjoint (weakStarCell x ε_seq n i) (weakStarCell x ε_seq n j) := by
  rw [Set.disjoint_left]
  intro φ hφi hφj
  cases n with
  | zero =>
    have hi0 : i.1 = 0 := Nat.lt_one_iff.mp i.2
    have hj0 : j.1 = 0 := Nat.lt_one_iff.mp j.2
    exact hij (Fin.ext (hi0.trans hj0.symm))
  | succ m =>
    have h1 : |φ (x (m + 1) i) - 1| ≤ ε_seq (m + 1) := hφi.2.1
    have h2 : |φ (x (m + 1) i)| ≤ ε_seq (m + 1) := hφj.2.2 i hij
    have hlt := hε_half (m + 1)
    have htri : (1 : ℝ) ≤ |φ (x (m + 1) i) - 1| + |φ (x (m + 1) i)| := by
      calc (1 : ℝ) = |(φ (x (m + 1) i) - 1) - φ (x (m + 1) i)| := by
            rw [sub_sub_cancel_left, abs_neg, abs_one]
        _ ≤ |φ (x (m + 1) i) - 1| + |φ (x (m + 1) i)| := abs_sub _ _
    linarith

private lemma haglerStegall_mem_weakStarCell {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {A : L1UnitInterval →L[ℝ] StrongDual ℝ X} {f : (n : ℕ) → Fin (2 ^ n) → ℝ → ℝ}
    {hf_mem : ∀ n i, MeasureTheory.MemLp (f n i) 1 unitIntervalMeasure}
    {x : (n : ℕ) → Fin (2 ^ n) → X}
    {ε_seq : ℕ → ℝ} (hε_pos : ∀ n, 0 < ε_seq n)
    (hA_norm : ‖A‖ = 1) (hf_norm : ∀ n i, ‖(hf_mem n i).toLp (f n i)‖ = 1)
    (heval : ∀ n (i : Fin (2 ^ n)) m (j : Fin (2 ^ m)),
      A ((hf_mem n i).toLp (f n i)) (x m j) =
        if TreeIndex.le ⟨n, i⟩ ⟨m, j⟩ then 1
        else if TreeIndex.le ⟨m, j⟩ ⟨n, i⟩ then (2 : ℝ)⁻¹ ^ (m - n) else 0)
    {m n : ℕ} {j : Fin (2 ^ m)} {i : Fin (2 ^ n)} (hle : TreeIndex.le ⟨m, j⟩ ⟨n, i⟩) :
    A ((hf_mem m j).toLp (f m j)) ∈ weakStarCell x ε_seq n i := by
  set φ : StrongDual ℝ X := A ((hf_mem m j).toLp (f m j))
  have hφ_ball : φ ∈ Metric.closedBall (0 : StrongDual ℝ X) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right]
    calc ‖φ‖ ≤ ‖A‖ * ‖(hf_mem m j).toLp (f m j)‖ := A.le_opNorm _
      _ = 1 * 1 := by rw [hA_norm, hf_norm]
      _ = 1 := one_mul 1
  induction n with
  | zero =>
    refine ⟨hφ_ball, ?_⟩
    have hv := haglerStegall_tree_eval_of_le heval (Nat.zero_le m) j i
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hle h)] at hv
    change |φ (x 0 i) - 1| ≤ ε_seq 0
    rw [hv, sub_self, abs_zero]
    exact (hε_pos 0).le
  | succ n ih =>
    let parent : Fin (2 ^ n) :=
      ⟨i.1 / 2, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_le i.2 (by rw [pow_succ']))⟩
    have hle_step : TreeIndex.le ⟨n + 1, i⟩ ⟨n, parent⟩ := by
      rw [TreeIndex.le_succ_left_iff]
      dsimp [parent]; omega
    refine ⟨ih (TreeIndex.le_trans hle hle_step), ?_, ?_⟩
    · have hv := haglerStegall_tree_eval_of_le heval hle.1 j i
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hle h)] at hv
      change |φ (x (n + 1) i) - 1| ≤ ε_seq (n + 1)
      rw [hv, sub_self, abs_zero]
      exact (hε_pos (n + 1)).le
    · intro j' hj'
      have hnot_le : ¬ TreeIndex.le ⟨m, j⟩ ⟨n + 1, j'⟩ := by
        intro hle'
        rcases hle with ⟨hm, hlo1, hhi1⟩
        rcases hle' with ⟨_, hlo2, hhi2⟩
        dsimp only at hm hlo1 hhi1 hlo2 hhi2
        set d : ℕ := 2 ^ (m - (n + 1))
        have hd_pos : 1 ≤ d := Nat.one_le_two_pow
        have hd1 : d * (i.1 + 1) = d * i.1 + d := by ring
        have hd2 : d * (j'.1 + 1) = d * j'.1 + d := by ring
        have hne_val : j'.1 ≠ i.1 := Fin.val_ne_of_ne hj'
        rcases lt_or_gt_of_ne hne_val with hlt | hgt
        · have hmul : d * (j'.1 + 1) ≤ d * i.1 := Nat.mul_le_mul_left d hlt
          omega
        · have hmul : d * (i.1 + 1) ≤ d * j'.1 := Nat.mul_le_mul_left d hgt
          omega
      have hv := haglerStegall_tree_eval_of_le heval hle.1 j j'
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot_le)] at hv
      change |φ (x (n + 1) j')| ≤ ε_seq (n + 1)
      rw [hv, abs_zero]
      exact (hε_pos (n + 1)).le

private lemma treeIndex_le_ancestor (n : ℕ) (i : Fin (2 ^ n)) (m : ℕ) (hmn : m ≤ n) :
    TreeIndex.le ⟨n, i⟩
      ⟨m, ⟨i.1 / 2 ^ (n - m), Nat.div_lt_of_lt_mul (by
        rw [← pow_add, Nat.sub_add_cancel hmn]; exact i.2)⟩⟩ := by
  refine ⟨hmn, by simpa [Nat.mul_comm] using Nat.div_mul_le_self i.1 (2 ^ (n - m)), ?_⟩
  have hlt : i.1 < 2 ^ (n - m) * (i.1 / 2 ^ (n - m) + 1) :=
    Nat.lt_mul_div_succ i.1 (by positivity)
  have hpos : 1 ≤ 2 ^ (n - m) * (i.1 / 2 ^ (n - m) + 1) :=
    Nat.mul_pos Nat.one_le_two_pow (Nat.succ_pos _)
  dsimp only
  omega

private lemma treeIndex_le_descendant (n : ℕ) (i : Fin (2 ^ n)) (m : ℕ) (hnm : n ≤ m) :
    TreeIndex.le
      ⟨m, ⟨2 ^ (m - n) * i.1, by
        calc 2 ^ (m - n) * i.1 < 2 ^ (m - n) * 2 ^ n :=
              Nat.mul_lt_mul_of_pos_left i.2 (by positivity)
          _ = 2 ^ m := by rw [← pow_add, Nat.sub_add_cancel hnm]⟩⟩
      ⟨n, i⟩ := by
  refine ⟨hnm, le_rfl, ?_⟩
  have hpos : 1 ≤ 2 ^ (m - n) := Nat.one_le_two_pow
  have hmul : 2 ^ (m - n) * (i.1 + 1) = 2 ^ (m - n) * i.1 + 2 ^ (m - n) := by ring
  dsimp only
  omega

private lemma pow_add_two_ge_succ (n : ℕ) : n + 1 ≤ 2 ^ (n + 2) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have h1 : 1 ≤ 2 ^ (n + 2) := Nat.one_le_two_pow
    rw [pow_succ']; omega

/-- **Claim 2a (`main.tex:382–385`)**: Given `A : L1UnitInterval →L[ℝ] StrongDual ℝ X` and
`B : StrongDual ℝ X →L[ℝ] L1UnitInterval` with `B.comp A = id`, `‖A‖ = 1`, `‖B‖ < c` (`0 < c`),
and `0 < ε < 1`, there exists a sequence of $(n+1)$-tuples $(y_{n,j})_{j=0}^n$ in `X` such that
for every $t = (t_{n,j}) \in (\bigoplus_{n=1}^\infty \ell_\infty^n)_{\ell_1}$,
$$(1 - \tfrac{\varepsilon}{2}) \|t\| \le
\Bigl\|\sum_{n=0}^\infty \sum_{j=0}^n t_{n,j} y_{n,j}\Bigr\|
\le c(1 + \varepsilon)^2 \|t\|.$$ -/
theorem claim2a_ell1_linfty_bounds {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] (A : L1UnitInterval →L[ℝ] StrongDual ℝ X)
    (B : StrongDual ℝ X →L[ℝ] L1UnitInterval)
    (hBA : B.comp A = ContinuousLinearMap.id ℝ L1UnitInterval)
    (hA_norm : ‖A‖ = 1) {c : ℝ} (hc : 0 < c) (hB_norm : ‖B‖ < c)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ y : (n : ℕ) → Fin (n + 1) → X, ∀ t : Ell1EllInftySum,
      Summable (fun n : ℕ ↦ ∑ j : Fin (n + 1), t n j • y n j) ∧
      (1 - ε / 2) * ‖t‖ ≤ ‖∑' n : ℕ, ∑ j : Fin (n + 1), t n j • y n j‖ ∧
      ‖∑' n : ℕ, ∑ j : Fin (n + 1), t n j • y n j‖ ≤ c * (1 + ε) ^ 2 * ‖t‖ := by
  let ε_seq : ℕ → ℝ := fun n ↦ ε / (2 : ℝ) ^ (2 * n + 4)
  have hε_seq_pos : ∀ n : ℕ, 0 < ε_seq n := fun n ↦ by dsimp [ε_seq]; positivity
  have hε_seq_half : ∀ n : ℕ, ε_seq n < 1 / 2 := fun n ↦ by
    dsimp [ε_seq]
    have hpow : (16 : ℝ) ≤ (2 : ℝ) ^ (2 * n + 4) := by
      have h1 : (2 : ℕ) ^ 4 ≤ 2 ^ (2 * n + 4) := Nat.pow_le_pow_right (by omega) (by omega)
      exact_mod_cast h1
    have hdiv : ε / (2 : ℝ) ^ (2 * n + 4) ≤ ε / 16 :=
      div_le_div_of_nonneg_left hε0.le (by norm_num) hpow
    linarith
  obtain ⟨f, hf_mem, x, _, hf_norm, _, heval, hlinfty⟩ :=
    haglerStegall_tree A B hBA hA_norm hB_norm hε_seq_pos
  let K_weak : Set (WeakDual ℝ X) :=
    ⋂ n : ℕ, ⋃ i : Fin (2 ^ n), WeakDual.toStrongDual ⁻¹' (weakStarCell x ε_seq n i)
  have hU_compact : ∀ n : ℕ, IsCompact
      (⋃ i : Fin (2 ^ n), WeakDual.toStrongDual ⁻¹' (weakStarCell x ε_seq n i)) := fun n ↦
    isCompact_iUnion fun i ↦ weakStarCell_isCompact x ε_seq n i
  have hK_closed : IsClosed K_weak :=
    isClosed_iInter fun n ↦ (hU_compact n).isClosed
  have hK_compact : IsCompact K_weak :=
    IsCompact.of_isClosed_subset (hU_compact 0) hK_closed (Set.iInter_subset _ 0)
  let K := {u : WeakDual ℝ X // u ∈ K_weak}
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK_compact
  let K_part : (n : ℕ) → Fin (2 ^ n) → Set K := fun n i ↦
    {u : K | u.1.toStrongDual ∈ weakStarCell x ε_seq n i}
  have hK_part_closed : ∀ n i, IsClosed (K_part n i) := fun n i ↦
    ((weakStarCell_isCompact x ε_seq n i).isClosed).preimage continuous_subtype_val
  have hK_part_disj : ∀ {n} {i j : Fin (2 ^ n)}, i ≠ j → Disjoint (K_part n i) (K_part n j) := by
    intro n i j hij
    rw [Set.disjoint_left]
    intro u hui huj
    exact Set.disjoint_left.mp (weakStarCell_disjoint x hε_seq_half hij) hui huj
  have hK_part_iUnion : ∀ n : ℕ, (⋃ i : Fin (2 ^ n), K_part n i) = Set.univ := fun n ↦ by
    ext u
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true, K_part, Set.mem_ofPred_eq]
    have hu := Set.mem_iInter.mp u.2 n
    simpa only [Set.mem_iUnion, Set.mem_preimage] using hu
  have hK_part_clopen : ∀ n i, IsClopen (K_part n i) := fun n i ↦ by
    refine ⟨hK_part_closed n i, ?_⟩
    rw [← isClosed_compl_iff]
    have hcompl : (K_part n i)ᶜ = ⋃ (j : Fin (2 ^ n)) (_ : j ≠ i), K_part n j := by
      ext u
      simp only [Set.mem_compl_iff, Set.mem_iUnion, exists_prop]
      constructor
      · intro hnot
        have huniv : u ∈ ⋃ j : Fin (2 ^ n), K_part n j := by rw [hK_part_iUnion]; trivial
        obtain ⟨j, hj⟩ := Set.mem_iUnion.mp huniv
        exact ⟨j, fun hji ↦ hnot (hji ▸ hj), hj⟩
      · rintro ⟨j, hji, hj⟩ hi
        exact Set.disjoint_left.mp (hK_part_disj hji) hj hi
    rw [hcompl]
    exact isClosed_iUnion_of_finite fun j ↦ isClosed_iUnion_of_finite fun _ ↦ hK_part_closed n j
  have hK_part_nonempty : ∀ n i, (K_part n i).Nonempty := fun n i ↦ by
    let k_seq : ∀ d : ℕ, Fin (2 ^ (n + d)) := fun d ↦
      ⟨2 ^ d * i.1, by
        calc 2 ^ d * i.1 < 2 ^ d * 2 ^ n := Nat.mul_lt_mul_of_pos_left i.2 (by positivity)
          _ = 2 ^ (n + d) := by rw [← pow_add, Nat.add_comm]⟩
    let ψ_seq : ℕ → WeakDual ℝ X := fun d ↦
      StrongDual.toWeakDual (A ((hf_mem (n + d) (k_seq d)).toLp (f (n + d) (k_seq d))))
    have hψ_cell : ∀ d : ℕ,
        ψ_seq d ∈ WeakDual.toStrongDual ⁻¹' (weakStarCell x ε_seq n i) := fun d ↦ by
      have hdesc := treeIndex_le_descendant n i (n + d) (Nat.le_add_right n d)
      have hidx_eq :
          (⟨2 ^ (n + d - n) * i.1, by
            calc 2 ^ (n + d - n) * i.1 < 2 ^ (n + d - n) * 2 ^ n :=
                  Nat.mul_lt_mul_of_pos_left i.2 (by positivity)
              _ = 2 ^ (n + d) := by rw [← pow_add, Nat.sub_add_cancel (Nat.le_add_right n d)]⟩ :
            Fin (2 ^ (n + d))) = k_seq d := by
        ext; dsimp [k_seq]; rw [Nat.add_sub_cancel_left]
      rw [hidx_eq] at hdesc
      exact haglerStegall_mem_weakStarCell hε_seq_pos hA_norm hf_norm heval hdesc
    have hle_p : Filter.map ψ_seq atTop ≤
        Filter.principal (WeakDual.toStrongDual ⁻¹' (weakStarCell x ε_seq n i)) :=
      Filter.le_principal_iff.mpr (Filter.eventually_map.mpr (Eventually.of_forall hψ_cell))
    obtain ⟨ψ_lim, hψ_lim_cell, hclust⟩ :=
      (weakStarCell_isCompact x ε_seq n i).exists_clusterPt hle_p
    have hψ_lim_mem : ψ_lim ∈ K_weak := by
      rw [Set.mem_iInter]
      intro m
      refine (hU_compact m).isClosed.mem_of_nhdsWithin_neBot
        (hclust.mono (Filter.le_principal_iff.mpr ?_))
      rw [Filter.mem_map]
      refine Filter.eventually_atTop.mpr ⟨m, fun r hr ↦ ?_⟩
      have hm_le : m ≤ n + r := le_trans hr (Nat.le_add_left r n)
      rw [Set.mem_iUnion]
      refine ⟨⟨(k_seq r).1 / 2 ^ (n + r - m), Nat.div_lt_of_lt_mul (by
        rw [← pow_add, Nat.sub_add_cancel hm_le]; exact (k_seq r).2)⟩, ?_⟩
      exact haglerStegall_mem_weakStarCell hε_seq_pos hA_norm hf_norm heval
        (treeIndex_le_ancestor (n + r) (k_seq r) m hm_le)
    exact ⟨⟨ψ_lim, hψ_lim_mem⟩, hψ_lim_cell⟩
  let P : DyadicClopenPartition K :=
    { clopen := K_part
      isClopen := hK_part_clopen
      nonempty := hK_part_nonempty
      zero_eq_univ := by
        ext u
        simp only [Set.mem_univ, iff_true]
        have huniv : u ∈ ⋃ i : Fin (2 ^ 0), K_part 0 i := by rw [hK_part_iUnion]; trivial
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp huniv
        have hi0 : i = ⟨0, by norm_num⟩ := Fin.ext (Nat.lt_one_iff.mp i.2)
        rwa [hi0] at hi
      split := fun n i ↦ by
        ext u
        simp only [Set.mem_union]
        constructor
        · rintro (h0 | h1)
          · have hp := weakStarCell_parent x ε_seq n ⟨2 * i.1, by rw [pow_succ']; omega⟩ h0
            have hpar :
                (⟨(2 * i.1) / 2, Nat.div_lt_of_lt_mul
                  (Nat.lt_of_lt_of_le (⟨2 * i.1, by rw [pow_succ']; omega⟩ :
                    Fin (2 ^ (n + 1))).2 (by rw [pow_succ']))⟩ : Fin (2 ^ n)) = i :=
              Fin.ext (by dsimp only; omega)
            rwa [hpar] at hp
          · have hp := weakStarCell_parent x ε_seq n ⟨2 * i.1 + 1, by rw [pow_succ']; omega⟩ h1
            have hpar :
                (⟨(2 * i.1 + 1) / 2, Nat.div_lt_of_lt_mul
                  (Nat.lt_of_lt_of_le (⟨2 * i.1 + 1, by rw [pow_succ']; omega⟩ :
                    Fin (2 ^ (n + 1))).2 (by rw [pow_succ']))⟩ : Fin (2 ^ n)) = i :=
              Fin.ext (by dsimp only; omega)
            rwa [hpar] at hp
        · intro hu
          have huniv : u ∈ ⋃ l : Fin (2 ^ (n + 1)), K_part (n + 1) l := by
            rw [hK_part_iUnion]; trivial
          obtain ⟨l, hl⟩ := Set.mem_iUnion.mp huniv
          have hp := weakStarCell_parent x ε_seq n l hl
          have hidx_eq :
              (⟨l.1 / 2, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_le l.2 (by rw [pow_succ']))⟩ :
                Fin (2 ^ n)) = i := by
            by_contra hne
            exact Set.disjoint_left.mp (hK_part_disj hne) hp hu
          have hdiv_val : l.1 / 2 = i.1 := congrArg Fin.val hidx_eq
          by_cases hmod : l.1 % 2 = 0
          · left
            have hl0 : l = ⟨2 * i.1, by rw [pow_succ']; omega⟩ := Fin.ext (by dsimp only; omega)
            rwa [hl0] at hl
          · right
            have hl1 : l = ⟨2 * i.1 + 1, by rw [pow_succ']; omega⟩ :=
              Fin.ext (by dsimp only; omega)
            rwa [hl1] at hl
      disjoint := hK_part_disj }
  let T_lin : X →ₗ[ℝ] C(K, ℝ) :=
    { toFun := fun v ↦
        { toFun := fun u : K ↦ u.1 v
          continuous_toFun := (WeakDual.eval_continuous v).comp continuous_subtype_val }
      map_add' := fun v₁ v₂ ↦ by ext u; exact map_add u.1 v₁ v₂
      map_smul' := fun r v ↦ by ext u; exact map_smul u.1 r v }
  let T : X →L[ℝ] C(K, ℝ) :=
    T_lin.mkContinuous 1 fun v ↦ by
      rw [one_mul, ContinuousMap.norm_le _ (norm_nonneg v)]
      intro u
      change ‖u.1.toStrongDual v‖ ≤ ‖v‖
      have hu_norm : ‖u.1.toStrongDual‖ ≤ 1 := by
        have hu0 : u ∈ P.clopen 0 ⟨0, by norm_num⟩ := by rw [P.zero_eq_univ]; trivial
        have hb := weakStarCell_subset_closedBall x ε_seq 0 ⟨0, by norm_num⟩ hu0
        simpa [Metric.mem_closedBall, dist_zero_right] using hb
      calc ‖u.1.toStrongDual v‖ ≤ ‖u.1.toStrongDual‖ * ‖v‖ := u.1.toStrongDual.le_opNorm v
        _ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right hu_norm (norm_nonneg v)
        _ = ‖v‖ := one_mul _
  have hT_norm : ‖T‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
  have hTx_ind : ∀ (m : ℕ) (i : Fin (2 ^ m)), ‖T (x m i) - P.indicator m i‖ ≤ ε_seq m := by
    intro m i
    rw [ContinuousMap.norm_le _ (hε_seq_pos m).le]
    intro u
    rw [ContinuousMap.sub_apply, Real.norm_eq_abs]
    by_cases hu : u ∈ P.clopen m i
    · rw [P.indicator_apply_of_mem hu]
      cases m with
      | zero => exact hu.2
      | succ m' => exact hu.2.1
    · rw [P.indicator_apply_of_notMem hu, sub_zero]
      have huniv : u ∈ ⋃ j : Fin (2 ^ m), P.clopen m j := by rw [P.iUnion_eq_univ]; trivial
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp huniv
      have hji : i ≠ j := fun h ↦ hu (h ▸ hj)
      cases m with
      | zero =>
        exfalso; apply hji; ext
        have hi0 := i.2; have hj0 := j.2; omega
      | succ m' =>
        exact hj.2.2 i hji
  let m_of : ℕ → ℕ := fun n ↦ blockStart (n + 1)
  let a : (n : ℕ) → Fin (n + 1) → Fin (2 ^ (m_of n)) → ℝ := fun n j i ↦
    psiFun n j (cantorSample (m_of n) i)
  have ha_abs : ∀ n j i, |a n j i| ≤ 1 := fun n j i ↦ abs_psiFun_le_one n j _
  let z : (n : ℕ) → Fin (n + 1) → C(K, ℝ) := fun n j ↦
    partitionSubspaceIso P (psiCantor n j)
  have hz_eq_sum : ∀ n j, z n j = ∑ i : Fin (2 ^ (m_of n)), a n j i • P.indicator (m_of n) i := by
    intro n j
    dsimp [z]
    have hpsi : psiCantor n j = ∑ i : Fin (2 ^ (m_of n)), a n j i • cantorIndicator (m_of n) i :=
      ContinuousMap.ext (psiFun_eq_sum_cantorIndicator n j)
    rw [hpsi, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, P.partitionSubspaceIso_cantorIndicator]
  let y : (n : ℕ) → Fin (n + 1) → X := fun n j ↦
    ∑ i : Fin (2 ^ (m_of n)), a n j i • x (m_of n) i
  have hm_ge : ∀ n : ℕ, n + 1 ≤ m_of n := fun n ↦ by
    dsimp [m_of, blockStart]
    have : n ≤ blockStart n := blockStart_strictMono.id_le n
    omega
  have hTy_z_bound : ∀ (n : ℕ) (j : Fin (n + 1)), ‖T (y n j) - z n j‖ ≤ ε / (2 : ℝ) ^ (n + 3) := by
    intro n j
    rw [hz_eq_sum n j]
    have hdiff : T (y n j) - ∑ i : Fin (2 ^ (m_of n)), a n j i • P.indicator (m_of n) i =
        ∑ i : Fin (2 ^ (m_of n)), a n j i • (T (x (m_of n) i) - P.indicator (m_of n) i) := by
      dsimp [y]
      rw [map_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, smul_sub]
    rw [hdiff]
    have hsum_le :
        ‖∑ i : Fin (2 ^ (m_of n)), a n j i • (T (x (m_of n) i) - P.indicator (m_of n) i)‖ ≤
          ∑ i : Fin (2 ^ (m_of n)), (1 : ℝ) * ε_seq (m_of n) := by
      calc ‖∑ i : Fin (2 ^ (m_of n)), a n j i • (T (x (m_of n) i) - P.indicator (m_of n) i)‖
          ≤ ∑ i : Fin (2 ^ (m_of n)),
              ‖a n j i • (T (x (m_of n) i) - P.indicator (m_of n) i)‖ := norm_sum_le _ _
        _ ≤ ∑ i : Fin (2 ^ (m_of n)), (1 : ℝ) * ε_seq (m_of n) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [norm_smul, Real.norm_eq_abs]
            exact mul_le_mul (ha_abs n j i) (hTx_ind (m_of n) i) (norm_nonneg _) zero_le_one
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, one_mul,
      Nat.cast_pow, Nat.cast_ofNat] at hsum_le
    refine hsum_le.trans ?_
    dsimp [ε_seq]
    have hpow_eq : (2 : ℝ) ^ (m_of n) * (ε / (2 : ℝ) ^ (2 * m_of n + 4)) =
        ε / (2 : ℝ) ^ (m_of n + 4) := by
      have hsplit : (2 : ℝ) ^ (2 * m_of n + 4) = (2 : ℝ) ^ (m_of n) * (2 : ℝ) ^ (m_of n + 4) := by
        rw [← pow_add]; congr 1; omega
      rw [hsplit]
      field_simp
    rw [hpow_eq]
    refine div_le_div_of_nonneg_left hε0.le (by positivity) ?_
    have hexp : n + 3 ≤ m_of n + 4 := by have := hm_ge n; omega
    exact pow_le_pow_right₀ (by norm_num) hexp
  have hy_block_upper : ∀ (n : ℕ) (v : Fin (n + 1) → ℝ),
      ‖∑ j : Fin (n + 1), v j • y n j‖ ≤
        c * (1 + ε) ^ 2 * ((Finset.univ.sup fun j : Fin (n + 1) ↦ ‖v j‖₊ : ℝ≥0) : ℝ) := by
    intro n v
    set M : ℝ := ((Finset.univ.sup fun j : Fin (n + 1) ↦ ‖v j‖₊ : ℝ≥0) : ℝ)
    have hswap : (∑ j : Fin (n + 1), v j • y n j) =
        ∑ i : Fin (2 ^ (m_of n)), (∑ j : Fin (n + 1), v j * a n j i) • x (m_of n) i := by
      dsimp [y]
      simp_rw [Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      simp_rw [Finset.sum_smul]
    rw [hswap]
    have hcoeff_le : ∀ i : Fin (2 ^ (m_of n)), |∑ j : Fin (n + 1), v j * a n j i| ≤ M := by
      intro i
      obtain ⟨uᵢ, huᵢ⟩ := P.nonempty (m_of n) i
      have heval_i : (∑ j : Fin (n + 1), v j • z n j) uᵢ = ∑ j : Fin (n + 1), v j * a n j i := by
        rw [ContinuousMap.sum_apply]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [ContinuousMap.smul_apply, smul_eq_mul, hz_eq_sum n j,
          ContinuousMap.sum_apply, Finset.sum_eq_single i]
        · simp [P.indicator_apply_of_mem huᵢ]
        · intro i' _ hi'
          have hnot : uᵢ ∉ P.clopen (m_of n) i' :=
            Set.disjoint_left.mp (P.disjoint hi'.symm) huᵢ
          simp [P.indicator_apply_of_notMem hnot]
        · intro hmem; exact False.elim (hmem (Finset.mem_univ i))
      rw [← heval_i, ← Real.norm_eq_abs]
      calc ‖(∑ j : Fin (n + 1), v j • z n j) uᵢ‖
          ≤ ‖∑ j : Fin (n + 1), v j • z n j‖ := ContinuousMap.norm_coe_le_norm _ uᵢ
        _ = ‖partitionSubspaceIso P (∑ j : Fin (n + 1), v j • psiCantor n j)‖ := by
            dsimp [z]; rw [map_sum]; simp only [map_smul]
        _ = ‖∑ j : Fin (n + 1), v j • psiCantor n j‖ := (partitionSubspaceIso P).norm_map _
        _ ≤ M := norm_sum_psiCantor_le n v
    have hsup_le_M :
        ((Finset.univ.sup fun i : Fin (2 ^ (m_of n)) ↦
          ‖∑ j : Fin (n + 1), v j * a n j i‖₊ : ℝ≥0) : ℝ) ≤ M := by
      refine NNReal.coe_le_coe.mpr (Finset.sup_le fun i _ ↦ ?_)
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs]
      exact hcoeff_le i
    have hεm_le : ε_seq (m_of n) ≤ ε := by
      dsimp [ε_seq]
      exact div_le_self hε0.le (one_le_pow₀ (by norm_num))
    calc ‖∑ i : Fin (2 ^ (m_of n)), (∑ j : Fin (n + 1), v j * a n j i) • x (m_of n) i‖
        ≤ c * (1 + ε_seq (m_of n)) *
            ((Finset.univ.sup fun i : Fin (2 ^ (m_of n)) ↦
              ‖∑ j : Fin (n + 1), v j * a n j i‖₊ : ℝ≥0) : ℝ) :=
          (hlinfty (m_of n) _).2
      _ ≤ c * (1 + ε) ^ 2 * M := by
          refine mul_le_mul ?_ hsup_le_M (NNReal.coe_nonneg _) (by positivity)
          refine mul_le_mul_of_nonneg_left ?_ hc.le
          nlinarith
  refine ⟨y, fun t ↦ ?_⟩
  let u_term : ℕ → X := fun n ↦ ∑ j : Fin (n + 1), t n j • y n j
  have hu_norm_le : ∀ n : ℕ, ‖u_term n‖ ≤ c * (1 + ε) ^ 2 * ‖t n‖ := by
    intro n
    refine (hy_block_upper n (fun j ↦ t n j)).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← coe_nnNorm]
    refine NNReal.coe_le_coe.mpr (Finset.sup_le fun j _ ↦ ?_)
    rw [← NNReal.coe_le_coe, coe_nnNorm, coe_nnNorm]
    exact lp.norm_apply_le_norm (p := ⊤) (by simp) (t n) j
  have ht_norm_summable : Summable (fun n : ℕ ↦ ‖t n‖) := by
    simpa only [norm_ell1BlockTerm] using summable_norm_ell1BlockTerm t
  have ht_norm_tsum : (∑' n : ℕ, ‖t n‖) = ‖t‖ := by
    simpa only [norm_ell1BlockTerm] using tsum_norm_ell1BlockTerm t
  have hu_norm_summable : Summable (fun n : ℕ ↦ ‖u_term n‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hu_norm_le (ht_norm_summable.mul_left _)
  have hu_summable : Summable u_term := Summable.of_norm hu_norm_summable
  have hupper : ‖∑' n : ℕ, u_term n‖ ≤ c * (1 + ε) ^ 2 * ‖t‖ := by
    calc ‖∑' n : ℕ, u_term n‖
        ≤ ∑' n : ℕ, ‖u_term n‖ := norm_tsum_le_tsum_norm hu_norm_summable
      _ ≤ ∑' n : ℕ, (c * (1 + ε) ^ 2 * ‖t n‖) :=
          hu_norm_summable.tsum_le_tsum hu_norm_le (ht_norm_summable.mul_left _)
      _ = c * (1 + ε) ^ 2 * (∑' n : ℕ, ‖t n‖) := tsum_mul_left
      _ = c * (1 + ε) ^ 2 * ‖t‖ := by rw [ht_norm_tsum]
  let w_term : ℕ → C(K, ℝ) := fun n ↦ ∑ j : Fin (n + 1), t n j • z n j
  have hw_eq : ∀ n : ℕ, w_term n = (partitionSubspaceIso P).toContinuousLinearMap
      (ell1BlockTerm t n) := fun n ↦ by
    dsimp [w_term, ell1BlockTerm, z]; rw [map_sum]; simp only [map_smul]
  have hw_eq_fun : w_term = fun n : ℕ ↦
      (partitionSubspaceIso P).toContinuousLinearMap (ell1BlockTerm t n) :=
    funext hw_eq
  have hw_summable : Summable w_term := by
    rw [hw_eq_fun]
    exact ((partitionSubspaceIso P).toContinuousLinearMap.hasSum
      (summable_ell1BlockTerm t).hasSum).summable
  have hw_tsum : (∑' n : ℕ, w_term n) =
      partitionSubspaceIso P (ell1EllInftySumToCantor t) := by
    rw [hw_eq_fun]
    exact ((partitionSubspaceIso P).toContinuousLinearMap.hasSum
      (summable_ell1BlockTerm t).hasSum).tsum_eq
  have hTu_summable : Summable (fun n : ℕ ↦ T (u_term n)) :=
    (T.hasSum hu_summable.hasSum).summable
  have hTu_tsum : T (∑' n : ℕ, u_term n) = ∑' n : ℕ, T (u_term n) :=
    (T.hasSum hu_summable.hasSum).tsum_eq.symm
  have herr_le : ∀ n : ℕ, ‖T (u_term n) - w_term n‖ ≤ (ε / 2) * ‖t n‖ := by
    intro n
    have hsub : T (u_term n) - w_term n =
        ∑ j : Fin (n + 1), t n j • (T (y n j) - z n j) := by
      dsimp [u_term, w_term]
      rw [map_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, smul_sub]
    rw [hsub]
    have hsum_le :
        ‖∑ j : Fin (n + 1), t n j • (T (y n j) - z n j)‖ ≤
          ∑ j : Fin (n + 1), ‖t n‖ * (ε / (2 : ℝ) ^ (n + 3)) := by
      calc ‖∑ j : Fin (n + 1), t n j • (T (y n j) - z n j)‖
          ≤ ∑ j : Fin (n + 1), ‖t n j • (T (y n j) - z n j)‖ := norm_sum_le _ _
        _ ≤ ∑ j : Fin (n + 1), ‖t n‖ * (ε / (2 : ℝ) ^ (n + 3)) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            rw [norm_smul]
            exact mul_le_mul
              (lp.norm_apply_le_norm (p := ⊤) (by simp) (t n) j)
              (hTy_z_bound n j) (norm_nonneg _) (norm_nonneg _)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_le
    refine hsum_le.trans ?_
    have hpow_le : ((n + 1 : ℕ) : ℝ) * (ε / (2 : ℝ) ^ (n + 3)) ≤ ε / 2 := by
      have hn_le : ((n + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (n + 2) := by
        exact_mod_cast pow_add_two_ge_succ n
      calc ((n + 1 : ℕ) : ℝ) * (ε / (2 : ℝ) ^ (n + 3))
          ≤ (2 : ℝ) ^ (n + 2) * (ε / (2 : ℝ) ^ (n + 3)) :=
            mul_le_mul_of_nonneg_right hn_le (by positivity)
        _ = ε / 2 := by
            rw [pow_succ (2 : ℝ) (n + 2)]; field_simp
    calc ((n + 1 : ℕ) : ℝ) * (‖t n‖ * (ε / (2 : ℝ) ^ (n + 3)))
        = (((n + 1 : ℕ) : ℝ) * (ε / (2 : ℝ) ^ (n + 3))) * ‖t n‖ := by ring
      _ ≤ (ε / 2) * ‖t n‖ := mul_le_mul_of_nonneg_right hpow_le (norm_nonneg _)
  have herr_norm_summable : Summable (fun n : ℕ ↦ ‖T (u_term n) - w_term n‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) herr_le (ht_norm_summable.mul_left _)
  have herr_tsum_le : ‖∑' n : ℕ, (T (u_term n) - w_term n)‖ ≤ (ε / 2) * ‖t‖ := by
    calc ‖∑' n : ℕ, (T (u_term n) - w_term n)‖
        ≤ ∑' n : ℕ, ‖T (u_term n) - w_term n‖ := norm_tsum_le_tsum_norm herr_norm_summable
      _ ≤ ∑' n : ℕ, ((ε / 2) * ‖t n‖) :=
          herr_norm_summable.tsum_le_tsum herr_le (ht_norm_summable.mul_left _)
      _ = (ε / 2) * (∑' n : ℕ, ‖t n‖) := tsum_mul_left
      _ = (ε / 2) * ‖t‖ := by rw [ht_norm_tsum]
  have hlower : (1 - ε / 2) * ‖t‖ ≤ ‖∑' n : ℕ, u_term n‖ := by
    have hdecomp : (∑' n : ℕ, w_term n) =
        (∑' n : ℕ, T (u_term n)) - (∑' n : ℕ, (T (u_term n) - w_term n)) := by
      rw [← hTu_summable.tsum_sub (hTu_summable.sub hw_summable)]
      refine tsum_congr fun n ↦ ?_
      abel
    have hnorm_w : ‖∑' n : ℕ, w_term n‖ = ‖t‖ := by
      rw [hw_tsum, (partitionSubspaceIso P).norm_map, ell1EllInftySumToCantor.norm_map]
    have hnorm_Tu : ‖∑' n : ℕ, T (u_term n)‖ ≤ ‖∑' n : ℕ, u_term n‖ := by
      rw [← hTu_tsum]
      calc ‖T (∑' n : ℕ, u_term n)‖ ≤ ‖T‖ * ‖∑' n : ℕ, u_term n‖ := T.le_opNorm _
        _ ≤ 1 * ‖∑' n : ℕ, u_term n‖ := mul_le_mul_of_nonneg_right hT_norm (norm_nonneg _)
        _ = ‖∑' n : ℕ, u_term n‖ := one_mul _
    have htri : ‖∑' n : ℕ, w_term n‖ ≤
        ‖∑' n : ℕ, T (u_term n)‖ + ‖∑' n : ℕ, (T (u_term n) - w_term n)‖ := by
      rw [hdecomp]; exact norm_sub_le _ _
    linarith
  exact ⟨hu_summable, hlower, hupper⟩

end WeakStarTreeAndClaim2a

/-! ### 3. Step 3: $\alpha_{(\bigoplus_{n=1}^\infty \ell_\infty^n)_{\ell_1}}(X) \le
\beta_{L_1}(X^*)$ (`main.tex:342–417`) -/

section StepThreeMain

private lemma nontrivial_L1UnitInterval : Nontrivial L1UnitInterval := by
  let f₁ : L1UnitInterval :=
    (memLp_indicator_const' MeasurableSet.univ (1 : ℝ)).toLp (Set.univ.indicator fun _ ↦ (1 : ℝ))
  have hnorm : ‖f₁‖ = 1 := by
    rw [MeasureTheory.Lp.norm_def, MeasureTheory.eLpNorm_congr_ae
          (memLp_indicator_const' MeasurableSet.univ (1 : ℝ)).coeFn_toLp,
      MeasureTheory.eLpNorm_one_eq_lintegral_eNorm
        (memLp_indicator_const' MeasurableSet.univ (1 : ℝ)).aestronglyMeasurable]
    have hfun : (fun t : ℝ ↦ ‖(Set.univ.indicator (fun _ : ℝ ↦ (1 : ℝ))) t‖ₑ) =
        Set.univ.indicator (1 : ℝ → ℝ≥0∞) := by
      ext t; simp
    rw [hfun, MeasureTheory.lintegral_indicator_one MeasurableSet.univ,
      unitIntervalMeasure_univ, ENNReal.toReal_one]
  refine ⟨⟨f₁, 0, fun h ↦ ?_⟩⟩
  rw [h, norm_zero] at hnorm
  norm_num at hnorm

/-- **Step 3 (`main.tex:342–417`)**: For every real Banach space `X`,
$$\alpha_{(\bigoplus_{n=1}^{\infty} \ell_{\infty}^{n})_{\ell_1}}(X) \le \beta_{L_{1}}(X^{*}).$$ -/
theorem step3_alpha_ell1_le_beta_L1 (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] :
    alpha Ell1EllInftySum X ≤ beta L1UnitInterval (StrongDual ℝ X) := by
  have : Nontrivial L1UnitInterval := nontrivial_L1UnitInterval
  by_cases hbeta_top : beta L1UnitInterval (StrongDual ℝ X) = ⊤
  · rw [hbeta_top]; exact le_top
  refine ENNReal.le_of_forall_pos_le_add fun δ₀ hδ₀ _ ↦ ?_
  let c : ℝ := (beta L1UnitInterval (StrongDual ℝ X)).toReal + (δ₀ : ℝ)
  have hc : 0 < c := add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg (NNReal.coe_pos.mpr hδ₀)
  have hbeta_lt : beta L1UnitInterval (StrongDual ℝ X) < ENNReal.ofReal c := by
    have hceq : ENNReal.ofReal c = beta L1UnitInterval (StrongDual ℝ X) + (δ₀ : ℝ≥0∞) := by
      dsimp [c]
      rw [ENNReal.ofReal_add ENNReal.toReal_nonneg (NNReal.coe_nonneg δ₀),
        ENNReal.ofReal_toReal hbeta_top, ENNReal.ofReal_coe_nnreal]
    rw [hceq]
    exact ENNReal.lt_add_right hbeta_top (ENNReal.coe_pos.mpr hδ₀).ne'
  rw [beta_def] at hbeta_lt
  obtain ⟨d, ⟨A₀, B₀, hA₀B₀, rfl⟩, hd⟩ := sInf_lt_iff.mp hbeta_lt
  have hAB_norm : ‖A₀‖ * ‖B₀‖ < c := (ENNReal.ofReal_lt_ofReal_iff hc).mp hd
  have hAB_ge_one : 1 ≤ ‖A₀‖ * ‖B₀‖ := by
    calc (1 : ℝ) = ‖ContinuousLinearMap.id ℝ L1UnitInterval‖ := ContinuousLinearMap.norm_id.symm
      _ = ‖A₀.comp B₀‖ := by rw [hA₀B₀]
      _ ≤ ‖A₀‖ * ‖B₀‖ := ContinuousLinearMap.opNorm_comp_le A₀ B₀
  have hB₀_pos : 0 < ‖B₀‖ := by
    by_contra hB0
    have hB_eq : ‖B₀‖ = 0 := le_antisymm (not_lt.mp hB0) (norm_nonneg B₀)
    rw [hB_eq, mul_zero] at hAB_ge_one
    linarith
  let A : L1UnitInterval →L[ℝ] StrongDual ℝ X := (‖B₀‖⁻¹) • B₀
  let B : StrongDual ℝ X →L[ℝ] L1UnitInterval := ‖B₀‖ • A₀
  have hBA : B.comp A = ContinuousLinearMap.id ℝ L1UnitInterval := by
    ext f
    have hf := DFunLike.congr_fun hA₀B₀ f
    simp only [A, B, ContinuousLinearMap.comp_apply, smul_apply,
      map_smul, smul_smul, ContinuousLinearMap.id_apply] at hf ⊢
    rw [inv_mul_cancel₀ hB₀_pos.ne', one_smul]
    exact Filter.EventuallyEq.of_eq (by rw [hf])
  have hA_norm : ‖A‖ = 1 := by
    apply le_antisymm
    · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ ?_
      rw [one_mul]
      change ‖‖B₀‖⁻¹ • B₀ f‖ ≤ ‖f‖
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hB₀_pos.le)]
      calc ‖B₀‖⁻¹ * ‖B₀ f‖ ≤ ‖B₀‖⁻¹ * (‖B₀‖ * ‖f‖) :=
            mul_le_mul_of_nonneg_left (B₀.le_opNorm f) (inv_nonneg.mpr hB₀_pos.le)
        _ = ‖f‖ := by rw [← mul_assoc, inv_mul_cancel₀ hB₀_pos.ne', one_mul]
    · by_contra hlt
      push Not at hlt
      have hB₀_le : ‖B₀‖ ≤ ‖B₀‖ * ‖A‖ := by
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f ↦ ?_
        have hAf : B₀ f = ‖B₀‖ • A f := by
          change B₀ f = ‖B₀‖ • (‖B₀‖⁻¹ • B₀ f)
          rw [smul_smul, mul_inv_cancel₀ hB₀_pos.ne', one_smul]
        calc ‖B₀ f‖ = ‖‖B₀‖ • A f‖ := by rw [hAf]
          _ = ‖B₀‖ * ‖A f‖ := by
              rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hB₀_pos.le]
          _ ≤ ‖B₀‖ * (‖A‖ * ‖f‖) :=
              mul_le_mul_of_nonneg_left (A.le_opNorm f) hB₀_pos.le
          _ = ‖B₀‖ * ‖A‖ * ‖f‖ := by ring
      nlinarith
  have hB_norm : ‖B‖ < c := by
    have hB_le : ‖B‖ ≤ ‖B₀‖ * ‖A₀‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ψ ↦ ?_
      change ‖‖B₀‖ • A₀ ψ‖ ≤ ‖B₀‖ * ‖A₀‖ * ‖ψ‖
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hB₀_pos.le, mul_assoc]
      exact mul_le_mul_of_nonneg_left (A₀.le_opNorm ψ) hB₀_pos.le
    linarith
  have hstep : ∀ δ : ℝ≥0, 0 < δ → alpha Ell1EllInftySum X ≤ ENNReal.ofReal c + (δ : ℝ≥0∞) := by
    intro δ hδ
    have hδ_pos : 0 < (δ : ℝ) := NNReal.coe_pos.mpr hδ
    let ε : ℝ := min (1 / 2) ((δ : ℝ) / (8 * c + 2 * (δ : ℝ)))
    have hε0 : 0 < ε := lt_min (by norm_num) (div_pos hδ_pos (by linarith))
    have hε_half : ε ≤ 1 / 2 := min_le_left _ _
    have hε1 : ε < 1 := lt_of_le_of_lt hε_half (by norm_num)
    have hε_delta : ε ≤ (δ : ℝ) / (8 * c + 2 * (δ : ℝ)) := min_le_right _ _
    have h1_sub_pos : 0 < 1 - ε / 2 := by linarith
    obtain ⟨y, hy⟩ := claim2a_ell1_linfty_bounds A B hBA hA_norm hc hB_norm hε0 hε1
    let Φ_lin : Ell1EllInftySum →ₗ[ℝ] X :=
      { toFun := fun t ↦ ∑' n : ℕ, ∑ j : Fin (n + 1), t n j • y n j
        map_add' := fun t₁ t₂ ↦ by
          have hterm : ∀ n : ℕ,
              (∑ j : Fin (n + 1), (t₁ + t₂) n j • y n j) =
                (∑ j : Fin (n + 1), t₁ n j • y n j) +
                  (∑ j : Fin (n + 1), t₂ n j • y n j) := fun n ↦ by
            simp only [lp.coeFn_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
          simp_rw [hterm]
          exact (hy t₁).1.tsum_add (hy t₂).1
        map_smul' := fun r t ↦ by
          have hterm : ∀ n : ℕ,
              (∑ j : Fin (n + 1), (r • t) n j • y n j) =
                r • (∑ j : Fin (n + 1), t n j • y n j) := fun n ↦ by
            simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]
          simp_rw [hterm, RingHom.id_apply]
          exact (hy t).1.tsum_const_smul r }
    let Φ : Ell1EllInftySum →L[ℝ] X :=
      Φ_lin.mkContinuous (c * (1 + ε) ^ 2) fun t ↦ (hy t).2.2
    have hΦ_lb : ∀ t : Ell1EllInftySum, (1 - ε / 2) * ‖t‖ ≤ ‖Φ t‖ := fun t ↦ (hy t).2.1
    have hΦ_inj : Function.Injective Φ := by
      intro t₁ t₂ hteq
      have h0 : Φ (t₁ - t₂) = 0 := by rw [Φ.map_sub, hteq, sub_self]
      have h1 := hΦ_lb (t₁ - t₂)
      rw [h0, norm_zero] at h1
      have h2 : ‖t₁ - t₂‖ ≤ 0 := nonpos_of_mul_nonpos_right h1 h1_sub_pos
      exact sub_eq_zero.mp (norm_le_zero_iff.mp h2)
    let Z : Submodule ℝ X := LinearMap.range Φ.toLinearMap
    let e_lin : Ell1EllInftySum ≃ₗ[ℝ] Z := LinearEquiv.ofInjective Φ.toLinearMap hΦ_inj
    have hinv_bound : ∀ z : Z, ‖e_lin.symm z‖ ≤ (1 - ε / 2)⁻¹ * ‖z‖ := by
      rintro ⟨_, t, rfl⟩
      have h1 : e_lin.symm ⟨Φ t, ⟨t, rfl⟩⟩ = t :=
        hΦ_inj (LinearEquiv.ofInjective_symm_apply Φ.toLinearMap ⟨Φ t, ⟨t, rfl⟩⟩)
      change ‖e_lin.symm ⟨Φ t, ⟨t, rfl⟩⟩‖ ≤ (1 - ε / 2)⁻¹ * ‖(⟨Φ t, ⟨t, rfl⟩⟩ : Z)‖
      rw [h1]
      change ‖t‖ ≤ (1 - ε / 2)⁻¹ * ‖Φ t‖
      rw [inv_mul_eq_div, le_div_iff₀' h1_sub_pos]
      exact hΦ_lb t
    let e_inv_clm : Z →L[ℝ] Ell1EllInftySum :=
      e_lin.symm.toLinearMap.mkContinuous (1 - ε / 2)⁻¹ hinv_bound
    let e : Ell1EllInftySum ≃L[ℝ] Z :=
      { e_lin with
        continuous_toFun := Φ.continuous.subtype_mk _
        continuous_invFun := e_inv_clm.continuous }
    have hZ_closed : IsClosed (Z : Set X) := by
      have hZ_complete : CompleteSpace Z :=
        Metric.complete_of_cauchySeq_tendsto fun u hu ↦ by
          obtain ⟨t, ht⟩ := cauchySeq_tendsto_of_complete
            ((e.symm : Z →L[ℝ] Ell1EllInftySum).lipschitzWith.cauchySeq_comp hu)
          refine ⟨e t, ?_⟩
          have hlim := (e.continuous.tendsto t).comp ht
          exact hlim.congr fun n ↦ e.apply_symm_apply (u n)
      exact (completeSpace_coe_iff_isComplete.mp hZ_complete).isClosed
    have he_norm : ‖(e : Ell1EllInftySum →L[ℝ] Z)‖ ≤ c * (1 + ε) ^ 2 := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun t ↦ ?_
      change ‖Φ t‖ ≤ c * (1 + ε) ^ 2 * ‖t‖
      exact (hy t).2.2
    have heinv_norm : ‖(e.symm : Z →L[ℝ] Ell1EllInftySum)‖ ≤ (1 - ε / 2)⁻¹ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z ↦ ?_
      exact hinv_bound z
    have hratio : c * (1 + ε) ^ 2 * (1 - ε / 2)⁻¹ ≤ c + (δ : ℝ) := by
      rw [← div_eq_mul_inv, div_le_iff₀ h1_sub_pos]
      have hmul_delta : ε * (8 * c + 2 * (δ : ℝ)) ≤ (δ : ℝ) :=
        (le_div_iff₀ (by linarith)).mp hε_delta
      nlinarith
    calc alpha Ell1EllInftySum X
        ≤ ENNReal.ofReal (‖(e : Ell1EllInftySum →L[ℝ] Z)‖ *
            ‖(e.symm : Z →L[ℝ] Ell1EllInftySum)‖) := alpha_le_of_equiv_norm hZ_closed e
      _ ≤ ENNReal.ofReal (c * (1 + ε) ^ 2 * (1 - ε / 2)⁻¹) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul he_norm heinv_norm (norm_nonneg _) (by positivity))
      _ ≤ ENNReal.ofReal (c + (δ : ℝ)) := ENNReal.ofReal_le_ofReal hratio
      _ = ENNReal.ofReal c + (δ : ℝ≥0∞) := by
          rw [ENNReal.ofReal_add hc.le (NNReal.coe_nonneg δ), ENNReal.ofReal_coe_nnreal]
  have halpha_le_c : alpha Ell1EllInftySum X ≤ ENNReal.ofReal c :=
    ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ hstep δ hδ
  rw [← ENNReal.ofReal_toReal hbeta_top, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_add ENNReal.toReal_nonneg (NNReal.coe_nonneg δ₀)]
  exact halpha_le_c

end StepThreeMain

end Papers.arxiv_2108_03057
