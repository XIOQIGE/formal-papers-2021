module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Heejune Kim, "Cutoff phenomenon of the Glauber dynamics for the Ising model on complete
multipartite graphs in the high temperature regime", arXiv:2102.05279,
https://arxiv.org/abs/2102.05279. Original paper copyright (c) 2021 Heejune Kim, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Papers.arxiv_2102_05279.Contraction
public import Papers.arxiv_2102_05279.PostMagCoupling

/-!
# Expected Magnetization Bounds on Block Subsets

This module develops the subset magnetization observable `halfSubMag`, extremal configurations
`topConfig` and `botConfig`, and the first part of Proposition `\thlabel{expectedmagbound}` in
Section 3 of Heejune Kim, *Cutoff phenomenon of the Glauber dynamics for the Ising model on
complete multipartite graphs in the high temperature regime* (`arXiv:2102.05279`), together with
the top-configuration second-moment comparison bounds used in the burn-in analysis:

1. **Extremal configurations and subset magnetization**: `topConfig`, `botConfig`, `halfSubMag`,
   symmetry and monotonicity properties, full-block scaling `halfSubMag_univ_eq_mul_blockMag`,
   reference sub-block identities `halfSubMag_posRefSet_eq`, `halfSubMag_negRefSet_eq`, and
   `halfSubMag_posRefSet_sub_eq_coordDiffR`, and bounded single-step increment
   `abs_halfSubMag_sub_le_one_of_glauberMatrix_ne_zero`.
2. **Expected subset magnetization contraction**:
   `abs_vecExpect_pow_glauberMatrix_halfSubMag_le`, proving
   $|\mathbb{E}_\sigma[M_t(B)]| \le |B|\,g_n^t / \sqrt{p_i}$.
3. **Second-moment monotonicity reductions**:
   `vecExpect_pow_glauberMatrix_topConfig_halfSubMag_sq_le_univ` and
   `vecExpect_pow_glauberMatrix_halfSubMag_sq_le_two_mul_topConfig`.

## Main declarations

- `topConfig`, `botConfig`, `halfSubMag`
- `halfSubMag_univ_eq_mul_blockMag`, `halfSubMag_posRefSet_eq`, `halfSubMag_negRefSet_eq`,
  `halfSubMag_posRefSet_sub_eq_coordDiffR`
- `abs_halfSubMag_sub_le_one_of_glauberMatrix_ne_zero`
- `abs_vecExpect_pow_glauberMatrix_halfSubMag_le`
- `vecExpect_pow_glauberMatrix_topConfig_halfSubMag_sq_le_univ`
- `vecExpect_pow_glauberMatrix_halfSubMag_sq_le_two_mul_topConfig`

## Source correspondence

In `main.tex` (`arXiv:2102.05279`):
- Section `\label{section3}`, `\thlabel{expectedmagbound}`:
  `halfSubMag`, `abs_vecExpect_pow_glauberMatrix_halfSubMag_le`,
  `vecExpect_pow_glauberMatrix_topConfig_halfSubMag_sq_le_univ`,
  `vecExpect_pow_glauberMatrix_halfSubMag_sq_le_two_mul_topConfig`.

## Source notes

None.
-/

public section

namespace Papers.arxiv_2102_05279

open Finset Matrix ProbabilityTheory
open scoped BigOperators

section ExpectedMagBound

private lemma vecExpect_le_of_support_le {Ω : Type*} [Fintype Ω] {μ : Ω → ℝ}
    (hμ : IsProbDist μ) {f : Ω → ℝ} {M : ℝ} (hf : ∀ x : Ω, μ x ≠ 0 → f x ≤ M) :
    vecExpect μ f ≤ M := by
  rw [vecExpect_apply]
  calc ∑ x : Ω, μ x * f x
      ≤ ∑ x : Ω, μ x * M := Finset.sum_le_sum fun x _ ↦ by
        by_cases hx : μ x = 0
        · simp [hx]
        · exact mul_le_mul_of_nonneg_left (hf x hx) (hμ.nonneg x)
    _ = M := by rw [← Finset.sum_mul, hμ.sum_eq_one, one_mul]

/-- All-$+1$ configuration $+$ on `MultipartiteVertex sizes`. -/
def topConfig {m : ℕ} (sizes : Fin m → ℕ) : Config sizes := fun _ ↦ true

/-- Definitional unfolding of `topConfig`. -/
theorem topConfig_def {m : ℕ} (sizes : Fin m → ℕ) : topConfig sizes = fun _ ↦ true := by rfl

@[simp, grind =]
theorem topConfig_apply {m : ℕ} (sizes : Fin m → ℕ) (u : MultipartiteVertex sizes) :
    topConfig sizes u = true := by rfl

/-- All-$-1$ configuration $-$ on `MultipartiteVertex sizes`. -/
def botConfig {m : ℕ} (sizes : Fin m → ℕ) : Config sizes := fun _ ↦ false

/-- Definitional unfolding of `botConfig`. -/
theorem botConfig_def {m : ℕ} (sizes : Fin m → ℕ) : botConfig sizes = fun _ ↦ false := by rfl

@[simp, grind =]
theorem botConfig_apply {m : ℕ} (sizes : Fin m → ℕ) (u : MultipartiteVertex sizes) :
    botConfig sizes u = false := by rfl

theorem le_topConfig {m : ℕ} {sizes : Fin m → ℕ} (σ : Config sizes) : σ ≤ topConfig sizes :=
  fun _ ↦ Bool.le_true _

theorem botConfig_le {m : ℕ} {sizes : Fin m → ℕ} (σ : Config sizes) : botConfig sizes ≤ σ :=
  fun _ ↦ Bool.false_le _

@[simp, grind =]
theorem flipConfig_topConfig {m : ℕ} (sizes : Fin m → ℕ) :
    flipConfig (topConfig sizes) = botConfig sizes := by ext; simp

@[simp, grind =]
theorem flipConfig_botConfig {m : ℕ} (sizes : Fin m → ℕ) :
    flipConfig (botConfig sizes) = topConfig sizes := by ext; simp

@[simp, grind =]
theorem blockPermConfig_topConfig {m : ℕ} {sizes : Fin m → ℕ}
    (π : ∀ i : Fin m, Equiv.Perm (Fin (sizes i))) :
    blockPermConfig π (topConfig sizes) = topConfig sizes := by rfl

@[simp, grind =]
theorem blockPermConfig_botConfig {m : ℕ} {sizes : Fin m → ℕ}
    (π : ∀ i : Fin m, Equiv.Perm (Fin (sizes i))) :
    blockPermConfig π (botConfig sizes) = botConfig sizes := by rfl

/-- Half-spin sum $M(B)(\sigma) = \frac{1}{2}\sum_{v \in B} s(\sigma(i, v))$ on a subset
$B \subseteq J_i$ of block $i$. -/
noncomputable def halfSubMag {m : ℕ} (sizes : Fin m → ℕ) (i : Fin m)
    (B : Finset (Fin (sizes i))) (σ : Config sizes) : ℝ :=
  (1 / 2 : ℝ) * ∑ v ∈ B, isingSpin (σ ⟨i, v⟩)

/-- Definitional unfolding of `halfSubMag`. -/
theorem halfSubMag_def {m : ℕ} (sizes : Fin m → ℕ) (i : Fin m)
    (B : Finset (Fin (sizes i))) (σ : Config sizes) :
    halfSubMag sizes i B σ = (1 / 2 : ℝ) * ∑ v ∈ B, isingSpin (σ ⟨i, v⟩) := by rfl

@[simp, grind =]
theorem halfSubMag_empty {m : ℕ} (sizes : Fin m → ℕ) (i : Fin m) (σ : Config sizes) :
    halfSubMag sizes i ∅ σ = 0 := by simp [halfSubMag_def]

@[simp, grind =]
theorem halfSubMag_singleton {m : ℕ} (sizes : Fin m → ℕ) (i : Fin m) (v : Fin (sizes i))
    (σ : Config sizes) :
    halfSubMag sizes i {v} σ = (1 / 2 : ℝ) * isingSpin (σ ⟨i, v⟩) := by simp [halfSubMag_def]

/-- On the full block $J_i$, $M(J_i)(\sigma) = \frac{n}{2}\,S^{(i)}(\sigma)$. -/
theorem halfSubMag_univ_eq_mul_blockMag {m : ℕ} (sizes : Fin m → ℕ) (i : Fin m)
    (σ : Config sizes) :
    halfSubMag sizes i Finset.univ σ = ((totalVertices sizes : ℝ) / 2) * blockMag sizes σ i := by
  rw [halfSubMag_def, blockMag_def]
  by_cases hn : totalVertices sizes = 0
  · have hsi : sizes i = 0 := Nat.eq_zero_of_le_zero
      ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans hn.le)
    have : IsEmpty (Fin (sizes i)) := hsi ▸ Fin.isEmpty
    simp [hn]
  · have hn0 : (totalVertices sizes : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    field_simp [hn0]

@[simp, grind =]
theorem halfSubMag_flipConfig {m : ℕ} (sizes : Fin m → ℕ) (i : Fin m)
    (B : Finset (Fin (sizes i))) (σ : Config sizes) :
    halfSubMag sizes i B (flipConfig σ) = -halfSubMag sizes i B σ := by
  simp [halfSubMag_def, Finset.sum_neg_distrib]

/-- `halfSubMag sizes i B` is monotone with respect to the pointwise spin order on `Config sizes`.
-/
theorem monotone_halfSubMag {m : ℕ} (sizes : Fin m → ℕ) (i : Fin m)
    (B : Finset (Fin (sizes i))) : Monotone (halfSubMag sizes i B) := by
  intro σ σ' hle
  rw [halfSubMag_def, halfSubMag_def]
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun v _ ↦ monotone_isingSpin (hle ⟨i, v⟩)) (by positivity)

/-- Exact identity $M(\tilde A_i)(\sigma) = U_i(\sigma) - \tilde u_i / 2$ on the positive reference
sub-block `posRefSet sizes ref i`. -/
theorem halfSubMag_posRefSet_eq {m : ℕ} (sizes : Fin m → ℕ) (ref : Config sizes) (i : Fin m)
    (σ : Config sizes) :
    halfSubMag sizes i (posRefSet sizes ref i) σ =
      (coordU sizes ref σ i : ℝ) - (posSpinCount sizes ref i : ℝ) / 2 := by
  rw [halfSubMag_def, Finset.mul_sum]
  have hspin (b : Bool) : (1 / 2 : ℝ) * isingSpin b =
      (if b = true then (1 : ℝ) else 0) - 1 / 2 := by
    cases b <;> norm_num
  simp_rw [hspin, Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_const, nsmul_eq_mul]
  have hfilt : (posRefSet sizes ref i).filter (fun v ↦ σ ⟨i, v⟩ = true) =
      Finset.univ.filter (fun v : Fin (sizes i) ↦ σ ⟨i, v⟩ = true ∧ ref ⟨i, v⟩ = true) := by
    ext v; simp [and_comm]
  rw [hfilt, ← coordU_def, card_posRefSet]
  ring

/-- Exact identity $M(\tilde B_i)(\sigma) = \tilde v_i / 2 - V_i(\sigma)$ on the negative reference
sub-block `negRefSet sizes ref i`. -/
theorem halfSubMag_negRefSet_eq {m : ℕ} (sizes : Fin m → ℕ) (ref : Config sizes) (i : Fin m)
    (σ : Config sizes) :
    halfSubMag sizes i (negRefSet sizes ref i) σ =
      (negSpinCount sizes ref i : ℝ) / 2 - (coordV sizes ref σ i : ℝ) := by
  rw [halfSubMag_def, Finset.mul_sum]
  have hspin (b : Bool) : (1 / 2 : ℝ) * isingSpin b =
      1 / 2 - (if b = false then (1 : ℝ) else 0) := by
    cases b <;> norm_num
  simp_rw [hspin, Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_const, nsmul_eq_mul]
  have hfilt : (negRefSet sizes ref i).filter (fun v ↦ σ ⟨i, v⟩ = false) =
      Finset.univ.filter (fun v : Fin (sizes i) ↦ σ ⟨i, v⟩ = false ∧ ref ⟨i, v⟩ = false) := by
    ext v; simp [and_comm]
  rw [hfilt, ← coordV_def, card_negRefSet]
  ring

/-- Difference identity $M(\tilde A_i)(\sigma') - M(\tilde A_i)(\sigma) = R^{(i)}(\sigma, \sigma')$
connecting `halfSubMag` on `posRefSet` to `coordDiffR`. -/
theorem halfSubMag_posRefSet_sub_eq_coordDiffR {m : ℕ} (sizes : Fin m → ℕ)
    (ref σ σ' : Config sizes) (i : Fin m) :
    halfSubMag sizes i (posRefSet sizes ref i) σ' -
        halfSubMag sizes i (posRefSet sizes ref i) σ =
      coordDiffR sizes ref σ σ' i := by
  rw [halfSubMag_posRefSet_eq, halfSubMag_posRefSet_eq, coordDiffR_def]
  ring

/-- Single-step bounded increment $|M(B)(\tau) - M(B)(\sigma)| \le 1$ whenever
`glauberMatrix sizes β σ τ ≠ 0`. -/
theorem abs_halfSubMag_sub_le_one_of_glauberMatrix_ne_zero {m : ℕ} (sizes : Fin m → ℕ)
    (β : ℝ) (i : Fin m) (B : Finset (Fin (sizes i))) {σ τ : Config sizes}
    (hP : glauberMatrix sizes β σ τ ≠ 0) :
    |halfSubMag sizes i B τ - halfSubMag sizes i B σ| ≤ 1 := by
  by_cases hστ : σ = τ
  · subst hστ; simp
  · have hd_lt : hammingDist σ τ < 2 := by
      by_contra hd_ge; push Not at hd_ge
      rw [glauberMatrix_def] at hP
      exact hP (uniformizedChain_isingGlauberGenerator_eq_zero_of_two_le_hammingDist
        β (multipartiteCoupling sizes) 0 (totalVertices sizes : ℝ) hd_ge)
    have hd1 : hammingDist σ τ = 1 := by
      have := hammingDist_pos.mpr hστ
      omega
    obtain ⟨⟨j, w⟩, rfl⟩ := hammingDist_eq_one_iff.mp hd1
    rw [halfSubMag_def, halfSubMag_def, ← mul_sub, ← Finset.sum_sub_distrib]
    by_cases hji : j = i
    · subst hji
      by_cases hw : w ∈ B
      · rw [Finset.sum_eq_single w]
        · rw [isingFlipSite_same, isingSpin_not,
            show (1 / 2 : ℝ) * (-isingSpin (σ ⟨j, w⟩) - isingSpin (σ ⟨j, w⟩)) =
              -isingSpin (σ ⟨j, w⟩) by ring, abs_neg, abs_isingSpin]
        · intro v _ hvw
          have hne : (⟨j, v⟩ : MultipartiteVertex sizes) ≠ ⟨j, w⟩ :=
            fun h ↦ hvw (by simpa using h)
          rw [isingFlipSite_ne σ hne, sub_self]
        · intro hnot; exact (hnot hw).elim
      · have hzero : ∑ v ∈ B, (isingSpin (isingFlipSite σ ⟨j, w⟩ ⟨j, v⟩) -
            isingSpin (σ ⟨j, v⟩)) = 0 :=
          Finset.sum_eq_zero fun v hv ↦ by
            have hne : (⟨j, v⟩ : MultipartiteVertex sizes) ≠ ⟨j, w⟩ :=
              fun h ↦ hw ((show v = w by simpa using h) ▸ hv)
            rw [isingFlipSite_ne σ hne, sub_self]
        rw [hzero, mul_zero, abs_zero]
        exact zero_le_one
    · have hzero : ∑ v ∈ B, (isingSpin (isingFlipSite σ ⟨j, w⟩ ⟨i, v⟩) -
          isingSpin (σ ⟨i, v⟩)) = 0 :=
        Finset.sum_eq_zero fun v _ ↦ by
          have hne : (⟨i, v⟩ : MultipartiteVertex sizes) ≠ ⟨j, w⟩ :=
            fun h ↦ hji (congrArg Sigma.fst h).symm
          rw [isingFlipSite_ne σ hne, sub_self]
      rw [hzero, mul_zero, abs_zero]
      exact zero_le_one

private lemma vecExpect_pow_glauberMatrix_topConfig_blockMag_le {m : ℕ} {sizes : Fin m → ℕ}
    (hpos : ∀ j, 0 < sizes j) {β : ℝ} (hβ : 0 ≤ β) (i : Fin m) (t : ℕ) :
    vecExpect ((glauberMatrix sizes β ^ t) (topConfig sizes))
        (fun τ ↦ blockMag sizes τ i) ≤
      2 * Real.sqrt (partProp sizes i) *
        perronEigenvalue (partProp sizes) (totalVertices sizes) β ^ t := by
  have hn : 0 < totalVertices sizes := totalVertices_pos_of_part_pos (hpos i)
  have hn_pos : (0 : ℝ) < (totalVertices sizes : ℝ) := Nat.cast_pos.mpr hn
  set μ := gibbsVec sizes β
  have hμ : IsProbDist μ := isProbDist_gibbsVec sizes β
  have hstat_pow : ∀ τ : Config sizes,
      ∑ η : Config sizes, μ η * (glauberMatrix sizes β ^ t) η τ = μ τ := by
    have hstat := (isStationaryMeasure_glauberMatrix hn β).pow t
    intro τ
    simpa [Matrix.vecMul, dotProduct] using congrFun hstat τ
  have hstat_exp : ∑ η : Config sizes,
      μ η * vecExpect ((glauberMatrix sizes β ^ t) η) (fun τ ↦ blockMag sizes τ i) = 0 := by
    calc ∑ η : Config sizes,
            μ η * vecExpect ((glauberMatrix sizes β ^ t) η) (fun τ ↦ blockMag sizes τ i)
        = ∑ τ : Config sizes,
            (∑ η : Config sizes, μ η * (glauberMatrix sizes β ^ t) η τ) *
              blockMag sizes τ i := by
          simp_rw [vecExpect_apply, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = vecExpect μ (fun τ ↦ blockMag sizes τ i) := by
          rw [vecExpect_apply]
          exact Finset.sum_congr rfl fun τ _ ↦ by rw [hstat_pow τ]
      _ = 0 := vecExpect_gibbsVec_blockMag_eq_zero sizes β i
  have hpt (η : Config sizes) :
      vecExpect ((glauberMatrix sizes β ^ t) (topConfig sizes)) (fun τ ↦ blockMag sizes τ i) -
          vecExpect ((glauberMatrix sizes β ^ t) η) (fun τ ↦ blockMag sizes τ i) ≤
        2 * Real.sqrt (partProp sizes i) *
          perronEigenvalue (partProp sizes) (totalVertices sizes) β ^ t := by
    rw [← vecExpect_pow_monotoneCouplingMatrix_snd hn β η (topConfig sizes) t
          (fun τ ↦ blockMag sizes τ i),
        ← vecExpect_pow_monotoneCouplingMatrix_fst hn β η (topConfig sizes) t
          (fun τ ↦ blockMag sizes τ i),
        ← vecExpect_sub_right]
    change vecExpect ((monotoneCouplingMatrix sizes β ^ t) (η, topConfig sizes))
        (fun q ↦ blockMag sizes q.2 i - blockMag sizes q.1 i) ≤ _
    have heq : vecExpect ((monotoneCouplingMatrix sizes β ^ t) (η, topConfig sizes))
          (fun q ↦ blockMag sizes q.2 i - blockMag sizes q.1 i) =
        (2 / (totalVertices sizes : ℝ)) *
          vecExpect ((monotoneCouplingMatrix sizes β ^ t) (η, topConfig sizes))
            (fun q ↦ (blockHammingDist sizes i q.1 q.2 : ℝ)) := by
      rw [← vecExpect_smul_right, vecExpect_apply, vecExpect_apply]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      by_cases hq : q.1 ≤ q.2
      · simp only [Pi.smul_apply, smul_eq_mul, blockMag_sub_eq_of_le sizes hq i]; ring
      · rw [pow_monotoneCouplingMatrix_eq_zero_of_not_le sizes hβ t (le_topConfig η) hq,
          zero_mul, zero_mul]
    rw [heq]
    calc (2 / (totalVertices sizes : ℝ)) *
            vecExpect ((monotoneCouplingMatrix sizes β ^ t) (η, topConfig sizes))
              (fun q ↦ (blockHammingDist sizes i q.1 q.2 : ℝ))
        ≤ (2 / (totalVertices sizes : ℝ)) *
            ((totalVertices sizes : ℝ) * Real.sqrt (partProp sizes i) *
              perronEigenvalue (partProp sizes) (totalVertices sizes) β ^ t) :=
          mul_le_mul_of_nonneg_left
            (vecExpect_pow_monotoneCouplingMatrix_blockHammingDist_le_sqrt hpos hβ
              η (topConfig sizes) t i)
            (div_nonneg zero_le_two hn_pos.le)
      _ = 2 * Real.sqrt (partProp sizes i) *
            perronEigenvalue (partProp sizes) (totalVertices sizes) β ^ t := by
          field_simp [hn_pos.ne']
  calc vecExpect ((glauberMatrix sizes β ^ t) (topConfig sizes)) (fun τ ↦ blockMag sizes τ i)
      = (∑ η : Config sizes, μ η *
            vecExpect ((glauberMatrix sizes β ^ t) (topConfig sizes))
              (fun τ ↦ blockMag sizes τ i)) -
          ∑ η : Config sizes, μ η *
            vecExpect ((glauberMatrix sizes β ^ t) η) (fun τ ↦ blockMag sizes τ i) := by
        rw [← Finset.sum_mul, hμ.sum_eq_one, one_mul, hstat_exp, sub_zero]
    _ = ∑ η : Config sizes, μ η *
          (vecExpect ((glauberMatrix sizes β ^ t) (topConfig sizes))
            (fun τ ↦ blockMag sizes τ i) -
           vecExpect ((glauberMatrix sizes β ^ t) η) (fun τ ↦ blockMag sizes τ i)) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ (mul_sub ..).symm
    _ ≤ ∑ η : Config sizes, μ η *
          (2 * Real.sqrt (partProp sizes i) *
            perronEigenvalue (partProp sizes) (totalVertices sizes) β ^ t) :=
        Finset.sum_le_sum fun η _ ↦ mul_le_mul_of_nonneg_left (hpt η) (hμ.nonneg η)
    _ = 2 * Real.sqrt (partProp sizes i) *
          perronEigenvalue (partProp sizes) (totalVertices sizes) β ^ t := by
        rw [← Finset.sum_mul, hμ.sum_eq_one, one_mul]

private lemma vecExpect_pow_glauberMatrix_topConfig_isingSpin_eq {m : ℕ} (sizes : Fin m → ℕ)
    (β : ℝ) (t : ℕ) (i : Fin m) (v w : Fin (sizes i)) :
    vecExpect ((glauberMatrix sizes β ^ t) (topConfig sizes)) (fun τ ↦ isingSpin (τ ⟨i, v⟩)) =
      vecExpect ((glauberMatrix sizes β ^ t) (topConfig sizes)) (fun τ ↦ isingSpin (τ ⟨i, w⟩)) := by
  classical
  let π : ∀ j : Fin m, Equiv.Perm (Fin (sizes j)) := fun j ↦
    if hj : j = i then hj ▸ Equiv.swap v w else Equiv.refl _
  have hπi : π i = Equiv.swap v w := by simp [π]
  rw [vecExpect_apply, vecExpect_apply, ← Equiv.sum_comp (blockPermConfigEquiv π)]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  change (glauberMatrix sizes β ^ t) (topConfig sizes) (blockPermConfig π τ) *
      isingSpin (blockPermConfig π τ ⟨i, v⟩) = _
  nth_rw 1 [← blockPermConfig_topConfig π]
  rw [pow_glauberMatrix_blockPermConfig, blockPermConfig_apply, hπi, Equiv.swap_apply_left]

private lemma vecExpect_pow_glauberMatrix_botConfig_halfSubMag {m : ℕ} (sizes : Fin m → ℕ)
    (β : ℝ) (t : ℕ) (i : Fin m) (B : Finset (Fin (sizes i))) :
    vecExpect ((glauberMatrix sizes β ^ t) (botConfig sizes)) (halfSubMag sizes i B) =
      -vecExpect ((glauberMatrix sizes β ^ t) (topConfig sizes)) (halfSubMag sizes i B) := by
  let e : Config sizes ≃ Config sizes :=
    ⟨flipConfig, flipConfig, flipConfig_flipConfig, flipConfig_flipConfig⟩
  rw [← flipConfig_topConfig sizes, vecExpect_apply, vecExpect_apply, ← Equiv.sum_comp e,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  dsimp only [e, Equiv.coe_fn_mk]
  rw [pow_glauberMatrix_flipConfig, halfSubMag_flipConfig, mul_neg]

/-- **Expected magnetization bound on subsets, Part 1** (Proposition `\thlabel{expectedmagbound}`,
first inequality in `arXiv:2102.05279`): for `0 < sizes j`, `0 ≤ β`, any subset $B \subseteq J_i$,
starting configuration $\sigma$, and step $t \in \mathbb{N}$,
$$\bigl|\mathbb{E}_\sigma[M_t(B)]\bigr| \le \frac{|B|\,g_n^t}{\sqrt{p_i}}.$$ -/
theorem abs_vecExpect_pow_glauberMatrix_halfSubMag_le {m : ℕ} {sizes : Fin m → ℕ}
    (hpos : ∀ j, 0 < sizes j) {β : ℝ} (hβ : 0 ≤ β) (i : Fin m)
    (B : Finset (Fin (sizes i))) (σ : Config sizes) (t : ℕ) :
    |vecExpect ((glauberMatrix sizes β ^ t) σ) (halfSubMag sizes i B)| ≤
      (B.card : ℝ) * perronEigenvalue (partProp sizes) (totalVertices sizes) β ^ t /
        Real.sqrt (partProp sizes i) := by
  have hn : 0 < totalVertices sizes := totalVertices_pos_of_part_pos (hpos i)
  have hp_i : 0 < partProp sizes i := partProp_pos (hpos i)
  have hsi_pos : (0 : ℝ) < (sizes i : ℝ) := Nat.cast_pos.mpr (hpos i)
  set g := perronEigenvalue (partProp sizes) (totalVertices sizes) β
  have hsite (v : Fin (sizes i)) :
      (1 / 2 : ℝ) * vecExpect ((glauberMatrix sizes β ^ t) (topConfig sizes))
          (fun τ ↦ isingSpin (τ ⟨i, v⟩)) ≤
        g ^ t / Real.sqrt (partProp sizes i) := by
    have huniv : vecExpect ((glauberMatrix sizes β ^ t) (topConfig sizes))
          (halfSubMag sizes i Finset.univ) =
        (sizes i : ℝ) * ((1 / 2 : ℝ) * vecExpect ((glauberMatrix sizes β ^ t) (topConfig sizes))
          (fun τ ↦ isingSpin (τ ⟨i, v⟩))) := by
      have hsum : vecExpect ((glauberMatrix sizes β ^ t) (topConfig sizes))
            (halfSubMag sizes i Finset.univ) =
          (1 / 2 : ℝ) * ∑ w : Fin (sizes i),
            vecExpect ((glauberMatrix sizes β ^ t) (topConfig sizes))
              (fun τ ↦ isingSpin (τ ⟨i, w⟩)) := by
        simp only [halfSubMag_def, vecExpect_apply, mul_left_comm _ (1 / 2 : ℝ),
          ← Finset.mul_sum]
        congr 1
        simp_rw [Finset.mul_sum]
        exact Finset.sum_comm
      rw [hsum, Finset.sum_congr rfl fun w _ ↦
        (vecExpect_pow_glauberMatrix_topConfig_isingSpin_eq sizes β t i v w).symm,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    have huniv_le : vecExpect ((glauberMatrix sizes β ^ t) (topConfig sizes))
          (halfSubMag sizes i Finset.univ) ≤
        (totalVertices sizes : ℝ) * Real.sqrt (partProp sizes i) * g ^ t := by
      have hrew : vecExpect ((glauberMatrix sizes β ^ t) (topConfig sizes))
            (halfSubMag sizes i Finset.univ) =
          ((totalVertices sizes : ℝ) / 2) *
            vecExpect ((glauberMatrix sizes β ^ t) (topConfig sizes))
              (fun τ ↦ blockMag sizes τ i) := by
        rw [← vecExpect_smul_right]
        congr 1
        ext τ
        exact halfSubMag_univ_eq_mul_blockMag sizes i τ
      rw [hrew]
      calc ((totalVertices sizes : ℝ) / 2) *
              vecExpect ((glauberMatrix sizes β ^ t) (topConfig sizes))
                (fun τ ↦ blockMag sizes τ i)
          ≤ ((totalVertices sizes : ℝ) / 2) * (2 * Real.sqrt (partProp sizes i) * g ^ t) :=
            mul_le_mul_of_nonneg_left
              (vecExpect_pow_glauberMatrix_topConfig_blockMag_le hpos hβ i t) (by positivity)
        _ = (totalVertices sizes : ℝ) * Real.sqrt (partProp sizes i) * g ^ t := by ring
    rw [huniv] at huniv_le
    have hdiv := (le_div_iff₀' hsi_pos).mpr huniv_le
    refine hdiv.trans_eq ?_
    rw [← totalVertices_mul_partProp hn i]
    have hsq_p : Real.sqrt (partProp sizes i) * Real.sqrt (partProp sizes i) = partProp sizes i :=
      Real.mul_self_sqrt hp_i.le
    have hn0 : (totalVertices sizes : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
    have hsp0 : Real.sqrt (partProp sizes i) ≠ 0 := (Real.sqrt_pos.mpr hp_i).ne'
    calc (totalVertices sizes : ℝ) * Real.sqrt (partProp sizes i) * g ^ t /
            ((totalVertices sizes : ℝ) * partProp sizes i)
        = Real.sqrt (partProp sizes i) * g ^ t /
            (Real.sqrt (partProp sizes i) * Real.sqrt (partProp sizes i)) := by
          rw [hsq_p]; field_simp [hn0]
      _ = g ^ t / Real.sqrt (partProp sizes i) := by field_simp [hsp0]
  have htop_le : vecExpect ((glauberMatrix sizes β ^ t) (topConfig sizes))
        (halfSubMag sizes i B) ≤
      (B.card : ℝ) * g ^ t / Real.sqrt (partProp sizes i) := by
    have hsum : vecExpect ((glauberMatrix sizes β ^ t) (topConfig sizes))
          (halfSubMag sizes i B) =
        ∑ v ∈ B, (1 / 2 : ℝ) * vecExpect ((glauberMatrix sizes β ^ t) (topConfig sizes))
          (fun τ ↦ isingSpin (τ ⟨i, v⟩)) := by
      simp only [halfSubMag_def, vecExpect_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsum]
    calc ∑ v ∈ B, (1 / 2 : ℝ) * vecExpect ((glauberMatrix sizes β ^ t) (topConfig sizes))
            (fun τ ↦ isingSpin (τ ⟨i, v⟩))
        ≤ ∑ _v ∈ B, g ^ t / Real.sqrt (partProp sizes i) :=
          Finset.sum_le_sum fun v _ ↦ hsite v
      _ = (B.card : ℝ) * g ^ t / Real.sqrt (partProp sizes i) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_div_assoc]
  have hmono_upper := vecExpect_pow_glauberMatrix_mono hn hβ (le_topConfig σ)
    (monotone_halfSubMag sizes i B) t
  have hmono_lower := vecExpect_pow_glauberMatrix_mono hn hβ (botConfig_le σ)
    (monotone_halfSubMag sizes i B) t
  rw [vecExpect_pow_glauberMatrix_botConfig_halfSubMag] at hmono_lower
  exact abs_le.mpr ⟨by linarith, hmono_upper.trans htop_le⟩

private lemma exists_perm_pair {α : Type*} {v₁ v₂ w₁ w₂ : α}
    (hv : v₁ ≠ v₂) (hw : w₁ ≠ w₂) :
    ∃ π : Equiv.Perm α, π v₁ = w₁ ∧ π v₂ = w₂ := by
  classical
  let π₁ : Equiv.Perm α := Equiv.swap v₁ w₁
  let π₂ : Equiv.Perm α := Equiv.swap (π₁ v₂) w₂
  refine ⟨π₁.trans π₂, ?_, ?_⟩
  · simp only [Equiv.trans_apply, π₁, π₂, Equiv.swap_apply_left]
    have hne1 : w₁ ≠ Equiv.swap v₁ w₁ v₂ := by
      intro h
      apply hv
      exact (Equiv.swap v₁ w₁).injective (by simpa [Equiv.swap_apply_left] using h)
    exact Equiv.swap_apply_of_ne_of_ne hne1 hw
  · simp [π₁, π₂]

private lemma vecExpect_pow_glauberMatrix_topConfig_spin_pair_eq {m : ℕ} (sizes : Fin m → ℕ)
    (β : ℝ) (t : ℕ) (i : Fin m) {v₁ v₂ w₁ w₂ : Fin (sizes i)} (hv : v₁ ≠ v₂) (hw : w₁ ≠ w₂) :
    vecExpect ((glauberMatrix sizes β ^ t) (topConfig sizes))
        (fun τ ↦ isingSpin (τ ⟨i, v₁⟩) * isingSpin (τ ⟨i, v₂⟩)) =
      vecExpect ((glauberMatrix sizes β ^ t) (topConfig sizes))
        (fun τ ↦ isingSpin (τ ⟨i, w₁⟩) * isingSpin (τ ⟨i, w₂⟩)) := by
  classical
  obtain ⟨σ₀, h1, h2⟩ := exists_perm_pair hv hw
  let π : ∀ j : Fin m, Equiv.Perm (Fin (sizes j)) := fun j ↦
    if hj : j = i then hj ▸ σ₀ else Equiv.refl _
  have hπi : π i = σ₀ := by simp [π]
  rw [vecExpect_apply, vecExpect_apply, ← Equiv.sum_comp (blockPermConfigEquiv π)]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  change (glauberMatrix sizes β ^ t) (topConfig sizes) (blockPermConfig π τ) *
      (isingSpin (blockPermConfig π τ ⟨i, v₁⟩) * isingSpin (blockPermConfig π τ ⟨i, v₂⟩)) = _
  nth_rw 1 [← blockPermConfig_topConfig π]
  rw [pow_glauberMatrix_blockPermConfig, blockPermConfig_apply, blockPermConfig_apply, hπi, h1, h2]

/-- **Subset vs. full-block second-moment comparison from `topConfig`**:
$$\mathbb{E}_+[M_t(B)^2] \le \frac{n}{4} + \mathbb{E}_+[M_t(J_i)^2].$$ -/
theorem vecExpect_pow_glauberMatrix_topConfig_halfSubMag_sq_le_univ {m : ℕ}
    {sizes : Fin m → ℕ} (hpos : ∀ j, 0 < sizes j) (β : ℝ) (t : ℕ) (i : Fin m)
    (B : Finset (Fin (sizes i))) :
    vecExpect ((glauberMatrix sizes β ^ t) (topConfig sizes))
        (fun τ ↦ halfSubMag sizes i B τ ^ 2) ≤
      (totalVertices sizes : ℝ) / 4 +
        vecExpect ((glauberMatrix sizes β ^ t) (topConfig sizes))
          (fun τ ↦ halfSubMag sizes i Finset.univ τ ^ 2) := by
  have hn : 0 < totalVertices sizes := totalVertices_pos_of_part_pos (hpos i)
  set μ := (glauberMatrix sizes β ^ t) (topConfig sizes)
  have hP := (isStochasticMatrix_glauberMatrix hn β).pow t
  have hμ : IsProbDist μ := ⟨hP.nonneg _, hP.row_sum _⟩
  have huniv_nn : 0 ≤ vecExpect μ (fun τ ↦ halfSubMag sizes i Finset.univ τ ^ 2) :=
    Finset.sum_nonneg fun τ _ ↦ mul_nonneg (hμ.nonneg τ) (sq_nonneg _)
  have hb_card_le_n : (B.card : ℝ) ≤ (totalVertices sizes : ℝ) := by
    have h1 : B.card ≤ sizes i := (Finset.card_le_univ B).trans_eq (Fintype.card_fin _)
    have h2 : sizes i ≤ totalVertices sizes :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    exact_mod_cast h1.trans h2
  rcases lt_or_ge (sizes i) 2 with hsi1 | hsi2
  · have hcard_le1 : (B.card : ℝ) ≤ 1 := by
      have h1 : B.card ≤ sizes i := (Finset.card_le_univ B).trans_eq (Fintype.card_fin _)
      exact_mod_cast (show B.card ≤ 1 by omega)
    have hpt (τ : Config sizes) : halfSubMag sizes i B τ ^ 2 ≤ (totalVertices sizes : ℝ) / 4 := by
      have habs : |halfSubMag sizes i B τ| ≤ 1 / 2 := by
        rw [halfSubMag_def, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        calc (1 / 2 : ℝ) * |∑ v ∈ B, isingSpin (τ ⟨i, v⟩)|
            ≤ (1 / 2 : ℝ) * ∑ v ∈ B, |isingSpin (τ ⟨i, v⟩)| :=
              mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
          _ = (1 / 2 : ℝ) * (B.card : ℝ) := by simp [abs_isingSpin]
          _ ≤ 1 / 2 := by linarith
      have hsq : halfSubMag sizes i B τ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
      have hn1 : (1 : ℝ) ≤ (totalVertices sizes : ℝ) := by exact_mod_cast hn
      linarith
    have hexp_le := vecExpect_le_of_support_le hμ (fun τ _ ↦ hpt τ)
    linarith
  · let v₀ : Fin (sizes i) := ⟨0, by omega⟩
    let v₁ : Fin (sizes i) := ⟨1, by omega⟩
    have hv₀₁ : v₀ ≠ v₁ := by simp [v₀, v₁, Fin.ext_iff]
    set ρ : ℝ := vecExpect μ (fun τ ↦ isingSpin (τ ⟨i, v₀⟩) * isingSpin (τ ⟨i, v₁⟩))
    have hexpand (S : Finset (Fin (sizes i))) :
        4 * vecExpect μ (fun τ ↦ halfSubMag sizes i S τ ^ 2) =
          (S.card : ℝ) + (S.card : ℝ) * ((S.card : ℝ) - 1) * ρ := by
      have h4sq (τ : Config sizes) : 4 * halfSubMag sizes i S τ ^ 2 =
          (S.card : ℝ) + ∑ u ∈ S, ∑ w ∈ S.erase u,
            isingSpin (τ ⟨i, u⟩) * isingSpin (τ ⟨i, w⟩) := by
        rw [halfSubMag_def]
        have h1 : 4 * ((1 / 2 : ℝ) * ∑ v ∈ S, isingSpin (τ ⟨i, v⟩)) ^ 2 =
            (∑ v ∈ S, isingSpin (τ ⟨i, v⟩)) ^ 2 := by ring
        rw [h1, sq, Finset.sum_mul]
        have hsplit (u : Fin (sizes i)) (hu : u ∈ S) :
            isingSpin (τ ⟨i, u⟩) * ∑ w ∈ S, isingSpin (τ ⟨i, w⟩) =
              1 + ∑ w ∈ S.erase u, isingSpin (τ ⟨i, u⟩) * isingSpin (τ ⟨i, w⟩) := by
          rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ hu, ← sq, isingSpin_sq]
        rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
          mul_one]
      rw [← vecExpect_smul_right]
      have heq : ((4 : ℝ) • fun τ ↦ halfSubMag sizes i S τ ^ 2) =
          fun τ ↦ (S.card : ℝ) + ∑ u ∈ S, ∑ w ∈ S.erase u,
            isingSpin (τ ⟨i, u⟩) * isingSpin (τ ⟨i, w⟩) := funext fun τ ↦ h4sq τ
      rw [heq]
      have hadd := vecExpect_add_right μ (fun _ ↦ (S.card : ℝ))
        (fun τ ↦ ∑ u ∈ S, ∑ w ∈ S.erase u, isingSpin (τ ⟨i, u⟩) * isingSpin (τ ⟨i, w⟩))
      change vecExpect μ ((fun _ ↦ (S.card : ℝ)) +
        (fun τ ↦ ∑ u ∈ S, ∑ w ∈ S.erase u, isingSpin (τ ⟨i, u⟩) * isingSpin (τ ⟨i, w⟩))) = _
      rw [hadd, vecExpect_const hμ]
      congr 1
      have hsum_exp : vecExpect μ
            (fun τ ↦ ∑ u ∈ S, ∑ w ∈ S.erase u, isingSpin (τ ⟨i, u⟩) * isingSpin (τ ⟨i, w⟩)) =
          ∑ u ∈ S, ∑ w ∈ S.erase u,
            vecExpect μ (fun τ ↦ isingSpin (τ ⟨i, u⟩) * isingSpin (τ ⟨i, w⟩)) := by
        simp only [vecExpect_apply, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_comm
      rw [hsum_exp]
      have hpair : ∑ u ∈ S, ∑ w ∈ S.erase u,
            vecExpect μ (fun τ ↦ isingSpin (τ ⟨i, u⟩) * isingSpin (τ ⟨i, w⟩)) =
          ∑ u ∈ S, ∑ _w ∈ S.erase u, ρ :=
        Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun w hw ↦
          vecExpect_pow_glauberMatrix_topConfig_spin_pair_eq sizes β t i
            (Finset.ne_of_mem_erase hw).symm hv₀₁
      rw [hpair]
      rcases S.eq_empty_or_nonempty with rfl | hSne
      · simp
      · have h1le : 1 ≤ S.card := Finset.card_pos.mpr hSne
        have herase (u : Fin (sizes i)) (hu : u ∈ S) :
            ((S.erase u).card : ℝ) = (S.card : ℝ) - 1 := by
          rw [Finset.card_erase_of_mem hu, Nat.cast_sub h1le, Nat.cast_one]
        have hinner (u : Fin (sizes i)) (hu : u ∈ S) :
            (∑ _w ∈ S.erase u, ρ) = ((S.card : ℝ) - 1) * ρ := by
          rw [Finset.sum_const, nsmul_eq_mul, herase u hu]
        rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul, mul_assoc]
    have hB := hexpand B
    have hU := hexpand Finset.univ
    simp only [Finset.card_univ, Fintype.card_fin] at hU
    rcases le_or_gt ρ 0 with hρ_neg | hρ_pos
    · have hprod_nn : 0 ≤ (B.card : ℝ) * ((B.card : ℝ) - 1) := by
        rcases eq_or_lt_of_le (Nat.zero_le B.card) with hc0 | hc_pos
        · simp [← hc0]
        · have hc1 : (1 : ℝ) ≤ (B.card : ℝ) := by exact_mod_cast hc_pos
          exact mul_nonneg (by linarith) (by linarith)
      have hterm_le : (B.card : ℝ) * ((B.card : ℝ) - 1) * ρ ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hprod_nn hρ_neg
      linarith
    · have hcard_le : (B.card : ℝ) ≤ (sizes i : ℝ) := by
        exact_mod_cast (Finset.card_le_univ B).trans_eq (Fintype.card_fin _)
      have hprod_le : (B.card : ℝ) * ((B.card : ℝ) - 1) ≤
          (sizes i : ℝ) * ((sizes i : ℝ) - 1) := by
        rcases eq_or_lt_of_le (Nat.zero_le B.card) with hc0 | hc_pos
        · simp only [← hc0, Nat.cast_zero, zero_mul]
          have hsi1' : (1 : ℝ) ≤ (sizes i : ℝ) := by exact_mod_cast (show 1 ≤ sizes i by omega)
          exact mul_nonneg (by linarith) (by linarith)
        · have hc1 : (1 : ℝ) ≤ (B.card : ℝ) := by exact_mod_cast hc_pos
          exact mul_le_mul hcard_le (by linarith) (by linarith) (by positivity)
      have hmul_ρ := mul_le_mul_of_nonneg_right hprod_le hρ_pos.le
      have hn_nn : 0 ≤ (totalVertices sizes : ℝ) / 4 := by positivity
      linarith

/-- **Second-moment comparison to `topConfig`**: for `0 ≤ β` and any starting configuration `σ`,
$$\mathbb{E}_\sigma[M_t(B)^2] \le 2\,\mathbb{E}_+[M_t(B)^2].$$ -/
theorem vecExpect_pow_glauberMatrix_halfSubMag_sq_le_two_mul_topConfig {m : ℕ}
    {sizes : Fin m → ℕ} (hpos : ∀ j, 0 < sizes j) {β : ℝ} (hβ : 0 ≤ β) (i : Fin m)
    (B : Finset (Fin (sizes i))) (σ : Config sizes) (t : ℕ) :
    vecExpect ((glauberMatrix sizes β ^ t) σ) (fun τ ↦ halfSubMag sizes i B τ ^ 2) ≤
      2 * vecExpect ((glauberMatrix sizes β ^ t) (topConfig sizes))
        (fun τ ↦ halfSubMag sizes i B τ ^ 2) := by
  have hn : 0 < totalVertices sizes := totalVertices_pos_of_part_pos (hpos i)
  have hK := ((isStochasticMatrix_monotoneCouplingMatrix hn β).pow t).nonneg
  have hsq_split (x : ℝ) : x ^ 2 = max x 0 ^ 2 + min x 0 ^ 2 := by
    rcases le_total 0 x with hx | hx
    · rw [max_eq_left hx, min_eq_right hx]; ring
    · rw [max_eq_right hx, min_eq_left hx]; ring
  have hmax_le : vecExpect ((glauberMatrix sizes β ^ t) σ)
        (fun τ ↦ max (halfSubMag sizes i B τ) 0 ^ 2) ≤
      vecExpect ((glauberMatrix sizes β ^ t) (topConfig sizes))
        (fun τ ↦ halfSubMag sizes i B τ ^ 2) := by
    rw [← vecExpect_pow_monotoneCouplingMatrix_fst hn β σ (topConfig sizes) t
          (fun τ ↦ max (halfSubMag sizes i B τ) 0 ^ 2),
        ← vecExpect_pow_monotoneCouplingMatrix_snd hn β σ (topConfig sizes) t
          (fun τ ↦ halfSubMag sizes i B τ ^ 2),
        vecExpect_apply, vecExpect_apply]
    refine Finset.sum_le_sum fun q _ ↦ ?_
    by_cases hq : q.1 ≤ q.2
    · refine mul_le_mul_of_nonneg_left ?_ (hK _ q)
      have hm_le := monotone_halfSubMag sizes i B hq
      rcases le_total (halfSubMag sizes i B q.1) 0 with hx | hx
      · rw [max_eq_right hx, zero_pow two_ne_zero]; exact sq_nonneg _
      · rw [max_eq_left hx]
        exact pow_le_pow_left₀ hx hm_le 2
    · rw [pow_monotoneCouplingMatrix_eq_zero_of_not_le sizes hβ t (le_topConfig σ) hq,
        zero_mul, zero_mul]
  have hmin_le : vecExpect ((glauberMatrix sizes β ^ t) σ)
        (fun τ ↦ min (halfSubMag sizes i B τ) 0 ^ 2) ≤
      vecExpect ((glauberMatrix sizes β ^ t) (botConfig sizes))
        (fun τ ↦ halfSubMag sizes i B τ ^ 2) := by
    rw [← vecExpect_pow_monotoneCouplingMatrix_snd hn β (botConfig sizes) σ t
          (fun τ ↦ min (halfSubMag sizes i B τ) 0 ^ 2),
        ← vecExpect_pow_monotoneCouplingMatrix_fst hn β (botConfig sizes) σ t
          (fun τ ↦ halfSubMag sizes i B τ ^ 2),
        vecExpect_apply, vecExpect_apply]
    refine Finset.sum_le_sum fun q _ ↦ ?_
    by_cases hq : q.1 ≤ q.2
    · refine mul_le_mul_of_nonneg_left ?_ (hK _ q)
      have hm_le := monotone_halfSubMag sizes i B hq
      rcases le_total 0 (halfSubMag sizes i B q.2) with hy | hy
      · rw [min_eq_right hy, zero_pow two_ne_zero]; exact sq_nonneg _
      · rw [min_eq_left hy]
        nlinarith [sq_nonneg (halfSubMag sizes i B q.2 + halfSubMag sizes i B q.1)]
    · rw [pow_monotoneCouplingMatrix_eq_zero_of_not_le sizes hβ t (botConfig_le σ) hq,
        zero_mul, zero_mul]
  have hbot_eq : vecExpect ((glauberMatrix sizes β ^ t) (botConfig sizes))
        (fun τ ↦ halfSubMag sizes i B τ ^ 2) =
      vecExpect ((glauberMatrix sizes β ^ t) (topConfig sizes))
        (fun τ ↦ halfSubMag sizes i B τ ^ 2) := by
    let e : Config sizes ≃ Config sizes :=
      ⟨flipConfig, flipConfig, flipConfig_flipConfig, flipConfig_flipConfig⟩
    rw [← flipConfig_topConfig sizes, vecExpect_apply, vecExpect_apply, ← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    dsimp only [e, Equiv.coe_fn_mk]
    rw [pow_glauberMatrix_flipConfig, halfSubMag_flipConfig, neg_sq]
  have hsum_exp : vecExpect ((glauberMatrix sizes β ^ t) σ)
        (fun τ ↦ halfSubMag sizes i B τ ^ 2) =
      vecExpect ((glauberMatrix sizes β ^ t) σ)
        (fun τ ↦ max (halfSubMag sizes i B τ) 0 ^ 2) +
      vecExpect ((glauberMatrix sizes β ^ t) σ)
        (fun τ ↦ min (halfSubMag sizes i B τ) 0 ^ 2) := by
    rw [← vecExpect_add_right]
    exact congrArg (vecExpect _) (funext fun τ ↦ hsq_split _)
  linarith

end ExpectedMagBound

end Papers.arxiv_2102_05279
