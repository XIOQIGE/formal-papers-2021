module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Heejune Kim, "Cutoff phenomenon of the Glauber dynamics for the Ising model on complete
multipartite graphs in the high temperature regime", arXiv:2102.05279,
https://arxiv.org/abs/2102.05279. Original paper copyright (c) 2021 Heejune Kim, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Papers.arxiv_2102_05279.Model
public import TauCeti.Probability.MarkovChain.MarkovProperty

/-!
# Magnetization Markov Chain for Complete Multipartite Ising Glauber Dynamics

This module formalizes the lumped magnetization chain from Proposition `magmarkov` of Heejune Kim,
*Cutoff phenomenon of the Glauber dynamics for the Ising model on complete multipartite graphs in
the high temperature regime* (`arXiv:2102.05279`).

## Main declarations

- **Magnetization state space and canonical representatives**:
  `MagState`, `configToMagState`, `magOfState`, `meanFieldOfState`, `canonConfigOfMagState`,
  `monotone_canonConfigOfMagState`, `exists_blockPermConfig_eq_canon`.
- **Lumped transition matrix, lumpability, and one-step transition formulas**:
  `magMatrix`, `sum_glauberMatrix_fiber_eq_magMatrix`, `isStochasticMatrix_magMatrix`,
  `sum_pow_glauberMatrix_fiber_eq_pow_magMatrix`,
  `vecExpect_pow_glauberMatrix_comp_configToMagState`, `magMatrix_dec_apply`,
  `magMatrix_inc_apply`.
- **Path-space Markov chain law and spin-flip symmetry**:
  `magRowStochastic`, `magKernel`, `markovChainLaw_map_configToMagState`,
  `magStateFlip`, `magMatrix_magStateFlip`, `pow_magMatrix_magStateFlip`.

## Source correspondence

In `main.tex` (`arXiv:2102.05279`):
- Section 1.4 & `\thlabel{magmarkov}`: `MagState`, `configToMagState`, `magOfState`,
  `meanFieldOfState`, `canonConfigOfMagState`, `magMatrix`, `sum_glauberMatrix_fiber_eq_magMatrix`,
  `isStochasticMatrix_magMatrix`, `sum_pow_glauberMatrix_fiber_eq_pow_magMatrix`,
  `magMatrix_dec_apply`, `magMatrix_inc_apply`, `magRowStochastic`, `magKernel`,
  `markovChainLaw_map_configToMagState`, `magStateFlip`, `magMatrix_magStateFlip`,
  `pow_magMatrix_magStateFlip`.

## Source notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2102_05279

open Finset Matrix MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped BigOperators ENNReal NNReal

section MagChain

/-- Finite magnetization state space tracking the number of $+1$ spins `s i ∈ {0, ..., |J_i|}` in
each part $i$. -/
abbrev MagState {m : ℕ} (sizes : Fin m → ℕ) := ∀ i : Fin m, Fin (sizes i + 1)

/-- Projection sending a configuration $\sigma$ to the tuple of $+1$ spin counts per part. -/
def configToMagState {m : ℕ} (sizes : Fin m → ℕ) (σ : Config sizes) : MagState sizes :=
  fun i ↦ ⟨(Finset.univ.filter fun v : Fin (sizes i) ↦ σ ⟨i, v⟩ = true).card,
    Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans_eq (by simp))⟩

theorem configToMagState_def {m : ℕ} (sizes : Fin m → ℕ) (σ : Config sizes) (i : Fin m) :
    (configToMagState sizes σ i : ℕ) =
      (Finset.univ.filter fun v : Fin (sizes i) ↦ σ ⟨i, v⟩ = true).card := rfl

/-- Real-valued block magnetization $S^{(i)}(s) = (2 s_i - |J_i|) / n$ associated with a
magnetization state $s$. -/
noncomputable def magOfState {m : ℕ} (sizes : Fin m → ℕ) (s : MagState sizes) (i : Fin m) : ℝ :=
  (2 * (s i : ℝ) - (sizes i : ℝ)) / (totalVertices sizes : ℝ)

theorem magOfState_def {m : ℕ} (sizes : Fin m → ℕ) (s : MagState sizes) (i : Fin m) :
    magOfState sizes s i = (2 * (s i : ℝ) - (sizes i : ℝ)) / (totalVertices sizes : ℝ) := rfl

@[simp, grind =]
theorem magOfState_configToMagState {m : ℕ} (sizes : Fin m → ℕ) (σ : Config sizes) (i : Fin m) :
    magOfState sizes (configToMagState sizes σ) i = blockMag sizes σ i := by
  rw [magOfState_def, blockMag_def, configToMagState_def]; congr 1
  set A : Finset (Fin (sizes i)) := Finset.univ.filter fun v : Fin (sizes i) ↦ σ ⟨i, v⟩ = true
  have hsum : ∑ v : Fin (sizes i), isingSpin (σ ⟨i, v⟩) =
      (∑ v ∈ A, isingSpin (σ ⟨i, v⟩)) + ∑ v ∈ Aᶜ, isingSpin (σ ⟨i, v⟩) :=
    (Finset.sum_add_sum_compl A _).symm
  have hA : ∑ v ∈ A, isingSpin (σ ⟨i, v⟩) = (A.card : ℝ) := by
    calc ∑ v ∈ A, isingSpin (σ ⟨i, v⟩) = ∑ _v ∈ A, (1 : ℝ) :=
          Finset.sum_congr rfl fun v hv ↦ by simp [(Finset.mem_filter.mp hv).2]
      _ = (A.card : ℝ) := by simp
  have hAc : ∑ v ∈ Aᶜ, isingSpin (σ ⟨i, v⟩) = -(Aᶜ.card : ℝ) := by
    calc ∑ v ∈ Aᶜ, isingSpin (σ ⟨i, v⟩) = ∑ _v ∈ Aᶜ, (-1 : ℝ) :=
          Finset.sum_congr rfl fun v hv ↦ by
            have h : σ ⟨i, v⟩ ≠ true := fun ht ↦
              (Finset.mem_compl.mp hv) (Finset.mem_filter.mpr ⟨Finset.mem_univ v, ht⟩)
            simp [Bool.eq_false_iff.mpr h]
      _ = -(Aᶜ.card : ℝ) := by simp
  have hcard : (A.card : ℝ) + (Aᶜ.card : ℝ) = (sizes i : ℝ) := by
    exact_mod_cast (show A.card + Aᶜ.card = sizes i by
      simp [Finset.card_add_card_compl A])
  rw [hsum, hA, hAc]; linarith

/-- Mean-field $h^{(i)}(s) = \sum_{j \ne i} S^{(j)}(s)$ as a function of a magnetization state $s$.
-/
noncomputable def meanFieldOfState {m : ℕ} (sizes : Fin m → ℕ) (s : MagState sizes) (i : Fin m) :
    ℝ := ∑ j ∈ Finset.univ.erase i, magOfState sizes s j

theorem meanFieldOfState_def {m : ℕ} (sizes : Fin m → ℕ) (s : MagState sizes) (i : Fin m) :
    meanFieldOfState sizes s i = ∑ j ∈ Finset.univ.erase i, magOfState sizes s j := rfl

@[simp, grind =]
theorem meanFieldOfState_configToMagState {m : ℕ} (sizes : Fin m → ℕ) (σ : Config sizes)
    (i : Fin m) : meanFieldOfState sizes (configToMagState sizes σ) i = meanField sizes σ i := by
  simp [meanFieldOfState_def, meanField_def]

@[simp, grind =]
theorem configToMagState_blockPermConfig {m : ℕ} {sizes : Fin m → ℕ}
    (π : ∀ i : Fin m, Equiv.Perm (Fin (sizes i))) (σ : Config sizes) :
    configToMagState sizes (blockPermConfig π σ) = configToMagState sizes σ := by
  ext i; simp only [configToMagState_def, blockPermConfig_apply]
  refine Finset.card_bij (fun v _ ↦ π i v) ?_ ?_ ?_
  · intro v hv; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩
  · intro v₁ _ v₂ _ h; exact (π i).injective h
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    refine ⟨(π i).symm w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hw⟩, by simp⟩

/-- Canonical representative configuration for a magnetization state $s$, assigning `true` to the
first `s i` vertices of part $i$ and `false` to the remainder. -/
def canonConfigOfMagState {m : ℕ} (sizes : Fin m → ℕ) (s : MagState sizes) : Config sizes :=
  fun u ↦ decide (u.2.1 < (s u.1).1)

theorem canonConfigOfMagState_def {m : ℕ} (sizes : Fin m → ℕ) (s : MagState sizes)
    (u : MultipartiteVertex sizes) :
    canonConfigOfMagState sizes s u = decide (u.2.1 < (s u.1).1) := rfl

@[simp, grind =]
theorem configToMagState_canonConfigOfMagState {m : ℕ} (sizes : Fin m → ℕ) (s : MagState sizes) :
    configToMagState sizes (canonConfigOfMagState sizes s) = s := by
  ext i; simp only [configToMagState_def, canonConfigOfMagState_def, decide_eq_true_eq]
  have hcard :
      (Finset.univ.filter fun v : Fin (sizes i) ↦ v.1 < (s i).1).card =
        (Finset.range (s i).1).card := by
    refine Finset.card_bij (fun v _ ↦ v.1) ?_ ?_ ?_
    · intro v hv; exact Finset.mem_range.mpr (Finset.mem_filter.mp hv).2
    · intro v₁ _ v₂ _ h; exact Fin.ext h
    · intro k hk
      have hlt : k < (s i).1 := Finset.mem_range.mp hk
      exact ⟨⟨k, lt_of_lt_of_le hlt (Nat.le_of_lt_succ (s i).2)⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
  rw [hcard, Finset.card_range]

theorem monotone_canonConfigOfMagState {m : ℕ} (sizes : Fin m → ℕ) :
    Monotone (canonConfigOfMagState sizes) := by
  intro s₁ s₂ hle ⟨i, v⟩; simp only [canonConfigOfMagState_def]
  have hi : (s₁ i).1 ≤ (s₂ i).1 := hle i
  by_cases hv : v.1 < (s₁ i).1
  · simp [hv, lt_of_lt_of_le hv hi]
  · simp [hv]

private lemma finset_equiv_of_card_eq {α : Type*} {s t : Finset α} (h : s.card = t.card) :
    Nonempty (s ≃ t) := by
  rw [← Fintype.card_coe, ← Fintype.card_coe] at h; exact ⟨Fintype.equivOfCardEq h⟩

theorem exists_blockPermConfig_eq_canon {m : ℕ} (sizes : Fin m → ℕ) (σ : Config sizes) :
    ∃ π : ∀ i : Fin m, Equiv.Perm (Fin (sizes i)),
      blockPermConfig π σ = canonConfigOfMagState sizes (configToMagState sizes σ) := by
  classical
  have hpart (i : Fin m) :
      ∃ π : Equiv.Perm (Fin (sizes i)),
        ∀ v : Fin (sizes i), σ ⟨i, π v⟩ = decide (v.1 < (configToMagState sizes σ i).1) := by
    set A : Finset (Fin (sizes i)) := Finset.univ.filter fun v ↦ σ ⟨i, v⟩ = true
    set B : Finset (Fin (sizes i)) :=
      Finset.univ.filter fun v ↦ v.1 < (configToMagState sizes σ i).1
    have hcardB : B.card = A.card := by
      have hcanon := congrArg (fun x : Fin (sizes i + 1) ↦ x.1)
        (congrFun (configToMagState_canonConfigOfMagState sizes (configToMagState sizes σ)) i)
      simp only [configToMagState_def, canonConfigOfMagState_def] at hcanon; exact hcanon
    have hcardBc : Bᶜ.card = Aᶜ.card := by
      have h1 := Finset.card_add_card_compl B; have h2 := Finset.card_add_card_compl A; omega
    obtain ⟨e1⟩ := finset_equiv_of_card_eq hcardB; obtain ⟨e2⟩ := finset_equiv_of_card_eq hcardBc
    let π : Equiv.Perm (Fin (sizes i)) :=
      { toFun := fun v ↦ if hv : v ∈ B then (e1 ⟨v, hv⟩).1 else
          (e2 ⟨v, Finset.mem_compl.mpr hv⟩).1
        invFun := fun w ↦ if hw : w ∈ A then (e1.symm ⟨w, hw⟩).1 else
          (e2.symm ⟨w, Finset.mem_compl.mpr hw⟩).1
        left_inv := fun v ↦ by
          by_cases hv : v ∈ B
          · simp only [hv, ↓reduceDIte, (e1 ⟨v, hv⟩).2]
            exact congrArg Subtype.val (e1.symm_apply_apply ⟨v, hv⟩)
          · have hnotA : (e2 ⟨v, Finset.mem_compl.mpr hv⟩).1 ∉ A :=
              Finset.mem_compl.mp (e2 ⟨v, Finset.mem_compl.mpr hv⟩).2
            simp only [hv, ↓reduceDIte, hnotA]
            exact congrArg Subtype.val (e2.symm_apply_apply ⟨v, Finset.mem_compl.mpr hv⟩)
        right_inv := fun w ↦ by
          by_cases hw : w ∈ A
          · simp only [hw, ↓reduceDIte, (e1.symm ⟨w, hw⟩).2]
            exact congrArg Subtype.val (e1.apply_symm_apply ⟨w, hw⟩)
          · have hnotB : (e2.symm ⟨w, Finset.mem_compl.mpr hw⟩).1 ∉ B :=
              Finset.mem_compl.mp (e2.symm ⟨w, Finset.mem_compl.mpr hw⟩).2
            simp only [hw, ↓reduceDIte, hnotB]
            exact congrArg Subtype.val (e2.apply_symm_apply ⟨w, Finset.mem_compl.mpr hw⟩) }
    refine ⟨π, fun v ↦ ?_⟩
    by_cases hv : v ∈ B
    · have hlt : v.1 < (configToMagState sizes σ i).1 := (Finset.mem_filter.mp hv).2
      have hmemA : π v ∈ A := by
        dsimp only [π, Equiv.coe_fn_mk]; simp only [hv, ↓reduceDIte]; exact (e1 ⟨v, hv⟩).2
      rw [(Finset.mem_filter.mp hmemA).2, decide_eq_true hlt]
    · have hnlt : ¬ v.1 < (configToMagState sizes σ i).1 := fun h ↦
        hv (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩)
      have hnotA : π v ∉ A := by
        dsimp only [π, Equiv.coe_fn_mk]; simp only [hv, ↓reduceDIte]
        exact Finset.mem_compl.mp (e2 ⟨v, Finset.mem_compl.mpr hv⟩).2
      have hfalse : σ ⟨i, π v⟩ = false := Bool.eq_false_iff.mpr fun ht ↦
        hnotA (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩)
      rw [hfalse, decide_eq_false hnlt]
  choose π hπ using hpart; exact ⟨π, funext fun ⟨i, v⟩ ↦ hπ i v⟩

/-- Lumped transition matrix of the magnetization chain on `MagState sizes`:
$P_{\mathrm{mag}}(s, s') = \sum_{\tau : \mathrm{mag}(\tau) = s'} P(\sigma_{\mathrm{can}}(s), \tau)$.
-/
noncomputable def magMatrix {m : ℕ} (sizes : Fin m → ℕ) (β : ℝ) :
    Matrix (MagState sizes) (MagState sizes) ℝ :=
  Matrix.of fun s s' ↦
    ∑ τ ∈ Finset.univ.filter (fun τ : Config sizes ↦ configToMagState sizes τ = s'),
      glauberMatrix sizes β (canonConfigOfMagState sizes s) τ

theorem magMatrix_def {m : ℕ} (sizes : Fin m → ℕ) (β : ℝ) :
    magMatrix sizes β = Matrix.of fun s s' ↦
      ∑ τ ∈ Finset.univ.filter (fun τ : Config sizes ↦ configToMagState sizes τ = s'),
        glauberMatrix sizes β (canonConfigOfMagState sizes s) τ := rfl

theorem magMatrix_apply {m : ℕ} (sizes : Fin m → ℕ) (β : ℝ) (s s' : MagState sizes) :
    magMatrix sizes β s s' =
      ∑ τ ∈ Finset.univ.filter (fun τ : Config sizes ↦ configToMagState sizes τ = s'),
        glauberMatrix sizes β (canonConfigOfMagState sizes s) τ := rfl

/-- **Exact lumpability (Proposition `magmarkov`, matrix form)**: for every configuration $\sigma$
and target magnetization state $s'$, the fiber sum $\sum_{\tau : \mathrm{mag}(\tau) = s'}
P(\sigma, \tau)$ depends on $\sigma$ only through `configToMagState sizes σ`. -/
theorem sum_glauberMatrix_fiber_eq_magMatrix {m : ℕ} (sizes : Fin m → ℕ) (β : ℝ)
    (σ : Config sizes) (s' : MagState sizes) :
    ∑ τ ∈ Finset.univ.filter (fun τ : Config sizes ↦ configToMagState sizes τ = s'),
        glauberMatrix sizes β σ τ =
      magMatrix sizes β (configToMagState sizes σ) s' := by
  obtain ⟨π, hπ⟩ := exists_blockPermConfig_eq_canon sizes σ
  rw [magMatrix_apply, ← hπ]
  refine Finset.sum_bij (fun τ _ ↦ blockPermConfig π τ) ?_ ?_ ?_ ?_
  · intro τ hτ; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
    rw [configToMagState_blockPermConfig, hτ]
  · intro τ₁ _ τ₂ _ h; exact blockPermConfig_injective π h
  · intro τ' hτ'; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ'
    refine ⟨(blockPermConfigEquiv π).symm τ', ?_, (blockPermConfigEquiv π).apply_symm_apply τ'⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have := congrArg (configToMagState sizes) ((blockPermConfigEquiv π).apply_symm_apply τ')
    simpa only [blockPermConfigEquiv_apply, configToMagState_blockPermConfig, hτ'] using this
  · intro τ _; exact (glauberMatrix_blockPermConfig π β σ τ).symm

/-- The lumped magnetization transition matrix `magMatrix sizes β` is row-stochastic whenever
`0 < totalVertices sizes`. -/
theorem isStochasticMatrix_magMatrix {m : ℕ} {sizes : Fin m → ℕ}
    (hn : 0 < totalVertices sizes) (β : ℝ) : IsStochasticMatrix (magMatrix sizes β) := by
  have hP := isStochasticMatrix_glauberMatrix hn β
  refine ⟨fun s s' ↦ Finset.sum_nonneg fun τ _ ↦ hP.nonneg _ τ, fun s ↦ ?_⟩
  simp only [magMatrix_apply]
  have hsum : ∑ y : MagState sizes,
        ∑ τ ∈ Finset.univ.filter (fun τ : Config sizes ↦ configToMagState sizes τ = y),
          glauberMatrix sizes β (canonConfigOfMagState sizes s) τ =
      ∑ τ : Config sizes, glauberMatrix sizes β (canonConfigOfMagState sizes s) τ :=
    Finset.sum_fiberwise (s := Finset.univ) (g := configToMagState sizes)
      (f := fun τ ↦ glauberMatrix sizes β (canonConfigOfMagState sizes s) τ)
  rw [hsum]
  exact hP.row_sum (canonConfigOfMagState sizes s)

/-- Multi-step lumpability: for every $t \in \mathbb{N}$, configuration $\sigma$, and magnetization
state $s'$, $\sum_{\tau : \mathrm{mag}(\tau) = s'} (P^t)_{\sigma, \tau} =
(P_{\mathrm{mag}}^t)_{\mathrm{mag}(\sigma), s'}$. -/
theorem sum_pow_glauberMatrix_fiber_eq_pow_magMatrix {m : ℕ} (sizes : Fin m → ℕ) (β : ℝ) :
    ∀ t : ℕ, ∀ (σ : Config sizes) (s' : MagState sizes),
      ∑ τ ∈ Finset.univ.filter (fun τ : Config sizes ↦ configToMagState sizes τ = s'),
          (glauberMatrix sizes β ^ t) σ τ =
        (magMatrix sizes β ^ t) (configToMagState sizes σ) s' := by
  intro t; induction t with
  | zero =>
    intro σ s'; simp only [pow_zero]
    by_cases hs : configToMagState sizes σ = s'
    · subst hs; rw [Matrix.one_apply_eq, Finset.sum_eq_single σ]
      · simp
      · intro τ _ hne; simp [Matrix.one_apply_ne hne.symm]
      · intro hnot; exact (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ σ, rfl⟩)).elim
    · rw [Matrix.one_apply_ne hs]
      exact Finset.sum_eq_zero fun τ hτ ↦
        Matrix.one_apply_ne (fun h ↦ hs (h ▸ (Finset.mem_filter.mp hτ).2))
  | succ t ih =>
    intro σ s'; rw [pow_succ', pow_succ', Matrix.mul_apply]; simp_rw [Matrix.mul_apply]
    rw [Finset.sum_comm]
    have hstep (η : Config sizes) :
        ∑ τ ∈ Finset.univ.filter (fun τ : Config sizes ↦ configToMagState sizes τ = s'),
            glauberMatrix sizes β σ η * (glauberMatrix sizes β ^ t) η τ =
          glauberMatrix sizes β σ η * (magMatrix sizes β ^ t) (configToMagState sizes η) s' := by
      rw [← Finset.mul_sum, ih η s']
    simp_rw [hstep]
    rw [← Finset.sum_fiberwise (f := fun η ↦
        glauberMatrix sizes β σ η * (magMatrix sizes β ^ t) (configToMagState sizes η) s')
      (g := configToMagState sizes) (s := Finset.univ)]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hconst :
        ∑ η ∈ Finset.univ.filter (fun η : Config sizes ↦ configToMagState sizes η = r),
            glauberMatrix sizes β σ η * (magMatrix sizes β ^ t) (configToMagState sizes η) s' =
          (∑ η ∈ Finset.univ.filter (fun η : Config sizes ↦ configToMagState sizes η = r),
            glauberMatrix sizes β σ η) * (magMatrix sizes β ^ t) r s' := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun η hη ↦ by rw [(Finset.mem_filter.mp hη).2]
    rw [hconst, sum_glauberMatrix_fiber_eq_magMatrix]

theorem vecExpect_pow_glauberMatrix_comp_configToMagState {m : ℕ} (sizes : Fin m → ℕ) (β : ℝ)
    (t : ℕ) (σ : Config sizes) (f : MagState sizes → ℝ) :
    vecExpect ((glauberMatrix sizes β ^ t) σ) (fun τ ↦ f (configToMagState sizes τ)) =
      vecExpect ((magMatrix sizes β ^ t) (configToMagState sizes σ)) f := by
  rw [vecExpect_apply, vecExpect_apply,
    ← Finset.sum_fiberwise (f := fun τ ↦ (glauberMatrix sizes β ^ t) σ τ *
      f (configToMagState sizes τ)) (g := configToMagState sizes) (s := Finset.univ)]
  refine Finset.sum_congr rfl fun s' _ ↦ ?_
  have hconst :
      ∑ τ ∈ Finset.univ.filter (fun τ : Config sizes ↦ configToMagState sizes τ = s'),
          (glauberMatrix sizes β ^ t) σ τ * f (configToMagState sizes τ) =
        (∑ τ ∈ Finset.univ.filter (fun τ : Config sizes ↦ configToMagState sizes τ = s'),
          (glauberMatrix sizes β ^ t) σ τ) * f s' := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun τ hτ ↦ by rw [(Finset.mem_filter.mp hτ).2]
  rw [hconst, sum_pow_glauberMatrix_fiber_eq_pow_magMatrix]

private lemma configToMagState_isingFlipSite_true {m : ℕ} (sizes : Fin m → ℕ) (σ : Config sizes)
    (i : Fin m) (v : Fin (sizes i)) (hv : σ ⟨i, v⟩ = true) :
    (configToMagState sizes (isingFlipSite σ ⟨i, v⟩) i).1 + 1 =
        (configToMagState sizes σ i).1 ∧
      ∀ j ≠ i, configToMagState sizes (isingFlipSite σ ⟨i, v⟩) j = configToMagState sizes σ j := by
  refine ⟨?_, fun j hj ↦ ?_⟩
  · simp only [configToMagState_def]
    have hmem : v ∈ Finset.univ.filter (fun w : Fin (sizes i) ↦ σ ⟨i, w⟩ = true) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩
    have herase :
        (Finset.univ.filter fun w : Fin (sizes i) ↦ isingFlipSite σ ⟨i, v⟩ ⟨i, w⟩ = true) =
          (Finset.univ.filter fun w : Fin (sizes i) ↦ σ ⟨i, w⟩ = true).erase v := by
      ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      by_cases hwv : w = v
      · subst hwv; simp [hv]
      · have hne : (⟨i, w⟩ : MultipartiteVertex sizes) ≠ ⟨i, v⟩ := fun h ↦ hwv (by simpa using h)
        simp [hwv, hne]
    rw [herase, Finset.card_erase_add_one hmem]
  · ext; simp only [configToMagState_def]; congr 1; ext w
    have hne : (⟨j, w⟩ : MultipartiteVertex sizes) ≠ ⟨i, v⟩ := fun h ↦
      hj (congrArg Sigma.fst h)
    simp [isingFlipSite_ne σ hne]

private lemma configToMagState_isingFlipSite_false {m : ℕ} (sizes : Fin m → ℕ) (σ : Config sizes)
    (i : Fin m) (v : Fin (sizes i)) (hv : σ ⟨i, v⟩ = false) :
    (configToMagState sizes (isingFlipSite σ ⟨i, v⟩) i).1 =
        (configToMagState sizes σ i).1 + 1 ∧
      ∀ j ≠ i, configToMagState sizes (isingFlipSite σ ⟨i, v⟩) j = configToMagState sizes σ j := by
  refine ⟨?_, fun j hj ↦ ?_⟩
  · simp only [configToMagState_def]
    have hnot : v ∉ Finset.univ.filter (fun w : Fin (sizes i) ↦ σ ⟨i, w⟩ = true) := by simp [hv]
    have hins :
        (Finset.univ.filter fun w : Fin (sizes i) ↦ isingFlipSite σ ⟨i, v⟩ ⟨i, w⟩ = true) =
          insert v (Finset.univ.filter fun w : Fin (sizes i) ↦ σ ⟨i, w⟩ = true) := by
      ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      by_cases hwv : w = v
      · subst hwv; simp [hv]
      · have hne : (⟨i, w⟩ : MultipartiteVertex sizes) ≠ ⟨i, v⟩ := fun h ↦ hwv (by simpa using h)
        simp [hwv, hne]
    rw [hins, Finset.card_insert_of_notMem hnot]
  · ext; simp only [configToMagState_def]; congr 1; ext w
    have hne : (⟨j, w⟩ : MultipartiteVertex sizes) ≠ ⟨i, v⟩ := fun h ↦
      hj (congrArg Sigma.fst h)
    simp [isingFlipSite_ne σ hne]

private lemma magMatrix_single_step_aux {m : ℕ} {sizes : Fin m → ℕ}
    (hn : 0 < totalVertices sizes) (β : ℝ) (s s' : MagState sizes) (i : Fin m) (b : Bool)
    (hne : s' ≠ s)
    (hb : ∀ τ : Config sizes, configToMagState sizes τ = s' →
      ((∃ v : Fin (sizes i), canonConfigOfMagState sizes s ⟨i, v⟩ = b ∧
        τ = isingFlipSite (canonConfigOfMagState sizes s) ⟨i, v⟩) ↔
      ∃ u : MultipartiteVertex sizes, τ = isingFlipSite (canonConfigOfMagState sizes s) u))
    (hfib : ∀ v : Fin (sizes i), canonConfigOfMagState sizes s ⟨i, v⟩ = b →
      configToMagState sizes (isingFlipSite (canonConfigOfMagState sizes s) ⟨i, v⟩) = s') :
    magMatrix sizes β s s' =
      ((Finset.univ.filter fun v : Fin (sizes i) ↦ canonConfigOfMagState sizes s ⟨i, v⟩ = b).card :
        ℝ) / (totalVertices sizes : ℝ) *
        (if b then rMinus β (meanFieldOfState sizes s i)
          else rPlus β (meanFieldOfState sizes s i)) := by
  set σ : Config sizes := canonConfigOfMagState sizes s
  rw [magMatrix_apply]
  have hterm (τ : Config sizes) (hτ : configToMagState sizes τ = s') :
      glauberMatrix sizes β σ τ =
        if ∃ v : Fin (sizes i), σ ⟨i, v⟩ = b ∧ τ = isingFlipSite σ ⟨i, v⟩ then
          (totalVertices sizes : ℝ)⁻¹ *
            (if b then rMinus β (meanFieldOfState sizes s i)
              else rPlus β (meanFieldOfState sizes s i))
        else 0 := by
    have hτne : σ ≠ τ := fun h ↦ hne (by rw [← hτ, ← h, configToMagState_canonConfigOfMagState])
    rw [glauberMatrix_def, Matrix.uniformizedChain_of_ne _ _ hτne]
    by_cases hex : ∃ v : Fin (sizes i), σ ⟨i, v⟩ = b ∧ τ = isingFlipSite σ ⟨i, v⟩
    · simp only [hex, ↓reduceIte]
      obtain ⟨v, hv, rfl⟩ := hex
      rw [isingGlauberGenerator_flip, isingGlauberFlipRate_multipartite, hv,
        ← meanFieldOfState_configToMagState sizes σ i, configToMagState_canonConfigOfMagState]
    · simp only [hex, ↓reduceIte]
      have hno : ∀ u : MultipartiteVertex sizes, τ ≠ isingFlipSite σ u :=
        fun u hu ↦ hex ((hb τ hτ).mpr ⟨u, hu⟩)
      rw [isingGlauberGenerator_eq_zero_of_ne_flip _ _ _ hτne.symm hno, mul_zero]
  have hsum_eq :
      ∑ τ ∈ Finset.univ.filter (fun τ : Config sizes ↦ configToMagState sizes τ = s'),
          glauberMatrix sizes β σ τ =
        ∑ v ∈ Finset.univ.filter (fun v : Fin (sizes i) ↦ σ ⟨i, v⟩ = b),
          (totalVertices sizes : ℝ)⁻¹ *
            (if b then rMinus β (meanFieldOfState sizes s i)
              else rPlus β (meanFieldOfState sizes s i)) := by
    rw [Finset.sum_congr rfl fun τ hτ ↦ hterm τ (Finset.mem_filter.mp hτ).2, ← Finset.sum_filter]
    refine Finset.sum_bij (fun τ hτ ↦ (Finset.mem_filter.mp hτ).2.choose) ?_ ?_ ?_ ?_
    · intro τ hτ
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hτ).2.choose_spec.1⟩
    · intro τ₁ hτ₁ τ₂ hτ₂ heq
      rw [(Finset.mem_filter.mp hτ₁).2.choose_spec.2,
        (Finset.mem_filter.mp hτ₂).2.choose_spec.2, heq]
    · intro v hv
      have hvb : σ ⟨i, v⟩ = b := (Finset.mem_filter.mp hv).2
      have hmem : isingFlipSite σ ⟨i, v⟩ ∈
          (Finset.univ.filter fun τ : Config sizes ↦ configToMagState sizes τ = s').filter
            (fun τ ↦ ∃ w : Fin (sizes i), σ ⟨i, w⟩ = b ∧ τ = isingFlipSite σ ⟨i, w⟩) :=
        Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfib v hvb⟩, ⟨v, hvb, rfl⟩⟩
      refine ⟨isingFlipSite σ ⟨i, v⟩, hmem, ?_⟩
      simpa using (isingFlipSite_injective_site
        (Finset.mem_filter.mp hmem).2.choose_spec.2).symm
    · intro _ _; rfl
  rw [hsum_eq, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  have hn0 : (totalVertices sizes : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'; ring

/-- Exact single-block decrement transition probability from the proof of Proposition `magmarkov`
in `arXiv:2102.05279`:
$$P_{\mathrm{mag}}(s, s - e_i) = \frac{p_i + S^{(i)}(s)}{2}\,r_-\bigl(\beta, h^{(i)}(s)\bigr).$$
-/
theorem magMatrix_dec_apply {m : ℕ} {sizes : Fin m → ℕ} (hn : 0 < totalVertices sizes) (β : ℝ)
    (s : MagState sizes) (i : Fin m) (hi : 0 < (s i).1) :
    magMatrix sizes β s (Function.update s i ⟨(s i).1 - 1, by omega⟩) =
      ((partProp sizes i + magOfState sizes s i) / 2) * rMinus β (meanFieldOfState sizes s i) := by
  set σ : Config sizes := canonConfigOfMagState sizes s
  set s' : MagState sizes := Function.update s i ⟨(s i).1 - 1, by omega⟩
  have hne : s' ≠ s := fun h ↦ by
    have := congrArg (fun x : Fin (sizes i + 1) ↦ x.1) (congrFun h i)
    simp only [s', Function.update_self] at this; omega
  have hmain := magMatrix_single_step_aux hn β s s' i true hne (fun τ hτ ↦ by
    refine ⟨fun ⟨v, _, htv⟩ ↦ ⟨⟨i, v⟩, htv⟩, fun ⟨⟨j, w⟩, htw⟩ ↦ ?_⟩; subst htw
    cases hσw : σ ⟨j, w⟩
    · have hinc := configToMagState_isingFlipSite_false sizes σ j w hσw
      have hsj := congrArg (fun x : Fin (sizes j + 1) ↦ x.1) (congrFun hτ j)
      rw [hinc.1, configToMagState_canonConfigOfMagState] at hsj
      by_cases hji : j = i
      · subst hji; simp only [s', Function.update_self] at hsj; omega
      · simp only [s', Function.update_of_ne hji] at hsj; omega
    · have hdec := configToMagState_isingFlipSite_true sizes σ j w hσw
      by_cases hji : j = i
      · subst hji; exact ⟨w, hσw, rfl⟩
      · have hcongr := congrArg (fun x : Fin (sizes i + 1) ↦ x.1) (congrFun hτ i)
        rw [hdec.2 i (Ne.symm hji), configToMagState_canonConfigOfMagState] at hcongr
        simp only [s', Function.update_self] at hcongr; omega)
    (fun v hv ↦ by
      have hdec := configToMagState_isingFlipSite_true sizes σ i v hv
      ext j; by_cases hji : j = i
      · subst hji; have h1 := hdec.1; rw [configToMagState_canonConfigOfMagState] at h1
        change (configToMagState sizes (isingFlipSite σ ⟨j, v⟩) j).1 = (s' j).1
        simp only [s', Function.update_self]; omega
      · rw [hdec.2 j hji, configToMagState_canonConfigOfMagState]
        simp [s', Function.update_of_ne hji])
  simp only [↓reduceIte] at hmain
  have hcard :
      ((Finset.univ.filter fun v : Fin (sizes i) ↦ σ ⟨i, v⟩ = true).card : ℝ) = ((s i).1 : ℝ) := by
    exact_mod_cast (congrArg (fun x : Fin (sizes i + 1) ↦ x.1)
      (congrFun (configToMagState_canonConfigOfMagState sizes s) i))
  rw [hmain, hcard, partProp_def, magOfState_def]
  have hn0 : (totalVertices sizes : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'; field_simp [hn0]; ring

/-- Exact single-block increment transition probability for `magMatrix`:
$$P_{\mathrm{mag}}(s, s + e_i) = \frac{p_i - S^{(i)}(s)}{2}\,r_+\bigl(\beta, h^{(i)}(s)\bigr).$$
-/
theorem magMatrix_inc_apply {m : ℕ} {sizes : Fin m → ℕ} (hn : 0 < totalVertices sizes) (β : ℝ)
    (s : MagState sizes) (i : Fin m) (hi : (s i).1 < sizes i) :
    magMatrix sizes β s (Function.update s i ⟨(s i).1 + 1, by omega⟩) =
      ((partProp sizes i - magOfState sizes s i) / 2) * rPlus β (meanFieldOfState sizes s i) := by
  set σ : Config sizes := canonConfigOfMagState sizes s
  set s' : MagState sizes := Function.update s i ⟨(s i).1 + 1, by omega⟩
  have hne : s' ≠ s := fun h ↦ by
    have := congrArg (fun x : Fin (sizes i + 1) ↦ x.1) (congrFun h i)
    simp only [s', Function.update_self] at this; omega
  have hmain := magMatrix_single_step_aux hn β s s' i false hne (fun τ hτ ↦ by
    refine ⟨fun ⟨v, _, htv⟩ ↦ ⟨⟨i, v⟩, htv⟩, fun ⟨⟨j, w⟩, htw⟩ ↦ ?_⟩; subst htw
    cases hσw : σ ⟨j, w⟩
    · have hinc := configToMagState_isingFlipSite_false sizes σ j w hσw
      by_cases hji : j = i
      · subst hji; exact ⟨w, hσw, rfl⟩
      · have hcongr := congrArg (fun x : Fin (sizes i + 1) ↦ x.1) (congrFun hτ i)
        rw [hinc.2 i (Ne.symm hji), configToMagState_canonConfigOfMagState] at hcongr
        simp only [s', Function.update_self] at hcongr; omega
    · have hdec := configToMagState_isingFlipSite_true sizes σ j w hσw
      have h1 := hdec.1
      rw [configToMagState_canonConfigOfMagState] at h1
      have hsj := congrArg (fun x : Fin (sizes j + 1) ↦ x.1) (congrFun hτ j)
      by_cases hji : j = i
      · subst hji
        simp only [s', Function.update_self] at hsj
        rw [hsj] at h1
        omega
      · simp only [s', Function.update_of_ne hji] at hsj
        rw [hsj] at h1
        omega)
    (fun v hv ↦ by
      have hinc := configToMagState_isingFlipSite_false sizes σ i v hv
      ext j; by_cases hji : j = i
      · subst hji; have h1 := hinc.1; rw [configToMagState_canonConfigOfMagState] at h1
        change (configToMagState sizes (isingFlipSite σ ⟨j, v⟩) j).1 = (s' j).1
        simp only [s', Function.update_self]; omega
      · rw [hinc.2 j hji, configToMagState_canonConfigOfMagState]
        simp [s', Function.update_of_ne hji])
  simp only [Bool.false_eq_true, ↓reduceIte] at hmain
  have hcard_true : (Finset.univ.filter fun v : Fin (sizes i) ↦ σ ⟨i, v⟩ = true).card = (s i).1 :=
    congrArg (fun x : Fin (sizes i + 1) ↦ x.1)
      (congrFun (configToMagState_canonConfigOfMagState sizes s) i)
  have hcompl :
      (Finset.univ.filter fun v : Fin (sizes i) ↦ σ ⟨i, v⟩ = false) =
        (Finset.univ.filter fun v : Fin (sizes i) ↦ σ ⟨i, v⟩ = true)ᶜ := by
    ext v; cases σ ⟨i, v⟩ <;> simp
  have hcard_false :
      ((Finset.univ.filter fun v : Fin (sizes i) ↦ σ ⟨i, v⟩ = false).card : ℝ) =
        (sizes i : ℝ) - ((s i).1 : ℝ) := by
    rw [hcompl]
    have hadd : (Finset.univ.filter fun v : Fin (sizes i) ↦ σ ⟨i, v⟩ = true).card +
        (Finset.univ.filter fun v : Fin (sizes i) ↦ σ ⟨i, v⟩ = true)ᶜ.card = sizes i := by
      simpa using Finset.card_add_card_compl
        (Finset.univ.filter fun v : Fin (sizes i) ↦ σ ⟨i, v⟩ = true)
    rw [hcard_true] at hadd
    have hnat : (Finset.univ.filter fun v : Fin (sizes i) ↦ σ ⟨i, v⟩ = true)ᶜ.card =
        sizes i - (s i).1 := by omega
    rw [hnat, Nat.cast_sub hi.le]
  rw [hmain, hcard_false, partProp_def, magOfState_def]
  have hn0 : (totalVertices sizes : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'; field_simp [hn0]; ring

/-- The `ℝ≥0`-valued row-stochastic matrix associated with `magMatrix sizes β` when
`0 < totalVertices sizes`. -/
noncomputable def magRowStochastic {m : ℕ} {sizes : Fin m → ℕ}
    (hn : 0 < totalVertices sizes) (β : ℝ) : Matrix.rowStochastic ℝ≥0 (MagState sizes) :=
  ⟨Matrix.of fun s s' ↦ Real.toNNReal (magMatrix sizes β s s'),
    mem_rowStochastic_toNNReal (isStochasticMatrix_magMatrix hn β)⟩

@[simp, grind =]
theorem magRowStochastic_val_coe {m : ℕ} {sizes : Fin m → ℕ}
    (hn : 0 < totalVertices sizes) (β : ℝ) (s s' : MagState sizes) :
    ((magRowStochastic hn β).val s s' : ℝ) = magMatrix sizes β s s' :=
  Real.coe_toNNReal _ ((isStochasticMatrix_magMatrix hn β).nonneg s s')

/-- The Markov transition kernel on `MagState sizes` induced by `magRowStochastic`. -/
noncomputable def magKernel {m : ℕ} {sizes : Fin m → ℕ}
    (hn : 0 < totalVertices sizes) (β : ℝ) : Kernel (MagState sizes) (MagState sizes) :=
  Matrix.rowStochastic.toKernel (magRowStochastic hn β)

theorem magKernel_def {m : ℕ} {sizes : Fin m → ℕ}
    (hn : 0 < totalVertices sizes) (β : ℝ) :
    magKernel hn β = Matrix.rowStochastic.toKernel (magRowStochastic hn β) := rfl

/-- `magKernel hn β` is a Markov kernel. -/
instance instIsMarkovKernelMagKernel {m : ℕ} {sizes : Fin m → ℕ}
    (hn : 0 < totalVertices sizes) (β : ℝ) : IsMarkovKernel (magKernel hn β) := by
  rw [magKernel_def]; infer_instance

@[simp, grind =]
theorem magKernel_apply_singleton {m : ℕ} {sizes : Fin m → ℕ}
    (hn : 0 < totalVertices sizes) (β : ℝ) (s s' : MagState sizes) :
    magKernel hn β s {s'} = ENNReal.ofReal (magMatrix sizes β s s') := by
  rw [magKernel_def, Matrix.rowStochastic.toKernel_apply_singleton,
    ENNReal.ofReal_eq_coe_nnreal ((isStochasticMatrix_magMatrix hn β).nonneg s s')]
  congr 1; apply NNReal.coe_injective; simp

/-- **Proposition `magmarkov` (path-space Markov chain law form)** (`\thlabel{magmarkov}` in
`arXiv:2102.05279`): pushing the path-space law of the Glauber chain forward coordinatewise by
`configToMagState` produces the path-space law of the magnetization Markov chain with kernel
`magKernel`. -/
theorem markovChainLaw_map_configToMagState {m : ℕ} {sizes : Fin m → ℕ}
    (hn : 0 < totalVertices sizes) (β : ℝ) (ν : Measure (Config sizes)) [IsFiniteMeasure ν] :
    (markovChainLaw ν (glauberKernel hn β)).map (fun ω n ↦ configToMagState sizes (ω n)) =
      markovChainLaw (ν.map (configToMagState sizes)) (magKernel hn β) := by
  refine Measure.markovChainLaw_map_comp ν (glauberKernel hn β) (magKernel hn β)
    (measurable_of_finite _) fun σ ↦ ?_
  refine Measure.ext_of_singleton fun s' ↦ ?_
  rw [Measure.map_apply (measurable_of_finite _) (measurableSet_singleton s'),
    magKernel_apply_singleton]
  have hpre : configToMagState sizes ⁻¹' {s'} =
      ⋃ τ ∈ Finset.univ.filter (fun τ : Config sizes ↦ configToMagState sizes τ = s'),
        ({τ} : Set (Config sizes)) := by ext τ; simp
  rw [hpre, measure_biUnion_finset (fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne)
    (fun τ _ ↦ measurableSet_singleton τ)]
  simp_rw [glauberKernel_apply_singleton]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun τ _ ↦ (isStochasticMatrix_glauberMatrix hn β).nonneg σ τ),
    sum_glauberMatrix_fiber_eq_magMatrix]

/-- Global spin-flip involution on `MagState sizes` sending $s_i \mapsto |J_i| - s_i$. -/
def magStateFlip {m : ℕ} (sizes : Fin m → ℕ) (s : MagState sizes) : MagState sizes :=
  fun i ↦ ⟨sizes i - (s i).1, by omega⟩

theorem magStateFlip_def {m : ℕ} (sizes : Fin m → ℕ) (s : MagState sizes) (i : Fin m) :
    (magStateFlip sizes s i).1 = sizes i - (s i).1 := rfl

@[simp, grind =]
theorem magStateFlip_magStateFlip {m : ℕ} (sizes : Fin m → ℕ) (s : MagState sizes) :
    magStateFlip sizes (magStateFlip sizes s) = s := by
  ext i; simp only [magStateFlip_def]
  have hle : (s i).1 ≤ sizes i := Nat.le_of_lt_succ (s i).2; omega

theorem magStateFlip_injective {m : ℕ} (sizes : Fin m → ℕ) :
    Function.Injective (magStateFlip sizes) :=
  Function.Involutive.injective (magStateFlip_magStateFlip sizes)

@[simp, grind =]
theorem configToMagState_flipConfig {m : ℕ} (sizes : Fin m → ℕ) (σ : Config sizes) :
    configToMagState sizes (flipConfig σ) = magStateFlip sizes (configToMagState sizes σ) := by
  ext i; simp only [configToMagState_def, magStateFlip_def]
  have hcompl :
      (Finset.univ.filter fun v : Fin (sizes i) ↦ flipConfig σ ⟨i, v⟩ = true) =
        (Finset.univ.filter fun v : Fin (sizes i) ↦ σ ⟨i, v⟩ = true)ᶜ := by
    ext v; simp [flipConfig_apply]
  rw [hcompl]
  have hadd := Finset.card_add_card_compl
    (Finset.univ.filter fun v : Fin (sizes i) ↦ σ ⟨i, v⟩ = true)
  simp only [Fintype.card_fin] at hadd; omega

@[simp, grind =]
theorem magOfState_magStateFlip {m : ℕ} (sizes : Fin m → ℕ) (s : MagState sizes) (i : Fin m) :
    magOfState sizes (magStateFlip sizes s) i = -magOfState sizes s i := by
  rw [magOfState_def, magOfState_def, magStateFlip_def,
    Nat.cast_sub (Nat.le_of_lt_succ (s i).2)]; ring

@[simp, grind =]
theorem magMatrix_magStateFlip {m : ℕ} (sizes : Fin m → ℕ) (β : ℝ) (s s' : MagState sizes) :
    magMatrix sizes β (magStateFlip sizes s) (magStateFlip sizes s') = magMatrix sizes β s s' := by
  have hσ : configToMagState sizes (flipConfig (canonConfigOfMagState sizes s)) =
      magStateFlip sizes s := by
    rw [configToMagState_flipConfig, configToMagState_canonConfigOfMagState]
  rw [← hσ, ← sum_glauberMatrix_fiber_eq_magMatrix, magMatrix_apply]
  refine Finset.sum_bij (fun τ _ ↦ flipConfig τ) ?_ ?_ ?_ ?_
  · intro τ hτ; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
    rw [configToMagState_flipConfig, hτ, magStateFlip_magStateFlip]
  · intro τ₁ _ τ₂ _ h; exact flipConfig_injective h
  · intro τ' hτ'; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ'
    refine ⟨flipConfig τ', ?_, flipConfig_flipConfig τ'⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, configToMagState_flipConfig, hτ']
  · intro τ _
    simpa [flipConfig_flipConfig] using
      glauberMatrix_flipConfig sizes β (canonConfigOfMagState sizes s) (flipConfig τ)

@[simp, grind =]
theorem pow_magMatrix_magStateFlip {m : ℕ} (sizes : Fin m → ℕ) (β : ℝ) (t : ℕ)
    (s s' : MagState sizes) :
    (magMatrix sizes β ^ t) (magStateFlip sizes s) (magStateFlip sizes s') =
      (magMatrix sizes β ^ t) s s' := by
  induction t generalizing s s' with
  | zero =>
    rw [pow_zero]
    by_cases hs : s = s'
    · subst hs; simp
    · have hne : magStateFlip sizes s ≠ magStateFlip sizes s' :=
        fun h ↦ hs (magStateFlip_injective sizes h)
      simp [Matrix.one_apply_ne hs, Matrix.one_apply_ne hne]
  | succ t ih =>
    rw [pow_succ, Matrix.mul_apply, Matrix.mul_apply]
    let e : MagState sizes ≃ MagState sizes :=
      ⟨magStateFlip sizes, magStateFlip sizes, magStateFlip_magStateFlip sizes,
        magStateFlip_magStateFlip sizes⟩
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    dsimp only [e, Equiv.coe_fn_mk]
    rw [ih s r, magMatrix_magStateFlip]

end MagChain

end Papers.arxiv_2102_05279
