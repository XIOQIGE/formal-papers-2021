module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikola Sarajlija, "Intersections of various
   spectra of operator matrices", arXiv:2108.12310, https://arxiv.org/abs/2108.12310. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_12310.Preliminaries

import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Range, Perturbation, and Spectral Inclusion Lemmas for Operator Matrices

This module proves the structural operator-matrix lemmas of Section 2 of `arXiv:2108.12310`:

1. **Dense range across upper-triangular completions** (`denseRange_upperTriangularRectOp`,
   `forall_denseRange_upperTriangularOp_iff`): $T_n^d(A) - \lambda$ has dense range for every
   $A \in \mathcal{B}_n$ if and only if each diagonal entry $D_i - \lambda$ has dense range.
2. **Closed-range stability and $2 \times 2$ upper-triangular descent**
   (`isClosed_range_add_iff_of_hasFiniteRange`,
   `isClosed_range_snd_of_isClosed_range_upperTriangular`): finite-rank perturbations preserve
   closed range, and closed range of a $2 \times 2$ upper-triangular operator with dense
   $(1,1)$-block forces closed range of the $(2,2)$-block.
3. **$2 \times 2$ upper-triangular semi-Fredholm factorization and spectral inclusions**
   (`leftEssentialSpectrum_fst_subset`, `leftEssentialSpectrum_subset_iUnion`,
   `rightEssentialSpectrum_last_subset`, `rightEssentialSpectrum_subset_iUnion`,
   `leftWeylSpectrum_subset_iUnion`, `rightWeylSpectrum_subset_iUnion`,
   `leftEssentialSpectrum_leadingBlock_subset`, `isFredholm_upperTriangularOp_and_index_eq_sum`).

## Main declarations

- `Papers.arxiv_2108_12310.upperTriangularRectOp`,
  `Papers.arxiv_2108_12310.denseRange_upperTriangularRectOp`,
  `Papers.arxiv_2108_12310.forall_denseRange_upperTriangularOp_iff`
- `Papers.arxiv_2108_12310.isClosed_range_add_iff_of_hasFiniteRange`
- `Papers.arxiv_2108_12310.isClosed_range_snd_of_isClosed_range_upperTriangular`
- `Papers.arxiv_2108_12310.leftEssentialSpectrum_fst_subset`,
  `Papers.arxiv_2108_12310.leftEssentialSpectrum_subset_iUnion`,
  `Papers.arxiv_2108_12310.rightEssentialSpectrum_last_subset`,
  `Papers.arxiv_2108_12310.rightEssentialSpectrum_subset_iUnion`,
  `Papers.arxiv_2108_12310.leftWeylSpectrum_subset_iUnion`,
  `Papers.arxiv_2108_12310.rightWeylSpectrum_subset_iUnion`,
  `Papers.arxiv_2108_12310.leftEssentialSpectrum_leadingBlock_subset`,
  `Papers.arxiv_2108_12310.isFredholm_upperTriangularOp_and_index_eq_sum`

## Source correspondence

- `main.tex` (Section 2, `arXiv:2108.12310`):
  - `\label{VELIKALEMA}`: `denseRange_upperTriangularRectOp`,
    `forall_denseRange_upperTriangularOp_iff`.
  - `\label{POMOCNALEMA}`: `leftEssentialSpectrum_fst_subset`,
    `leftEssentialSpectrum_subset_iUnion`, `rightEssentialSpectrum_last_subset`,
    `rightEssentialSpectrum_subset_iUnion`, `leftWeylSpectrum_subset_iUnion`,
    `rightWeylSpectrum_subset_iUnion`, `leftEssentialSpectrum_leadingBlock_subset`.
  - `\label{PRVALEMA}`: `isClosed_range_add_iff_of_hasFiniteRange`.
  - `\label{DRUGALEMA}`: `isClosed_range_snd_of_isClosed_range_upperTriangular`.

## Formalization Notes

- None.
-/

@[expose] public section

namespace Papers.arxiv_2108_12310

open ContinuousLinearMap Filter Module Submodule Topology

/-! ### 1. Dense Range for Upper Triangular Block Operators -/

section DenseRange

variable {n : ℕ} {X Y : Fin n → Type*}
  [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℂ (X i)]
  [∀ i, NormedAddCommGroup (Y i)] [∀ i, NormedSpace ℂ (Y i)]

/-- Rectangular $n \times n$ upper-triangular block operator mapping $\bigoplus_{i=1}^n X_i$ to
$\bigoplus_{i=1}^n Y_i$ with diagonal entries $D_i \in \mathcal{B}(X_i, Y_i)$ and off-diagonal
entries $A_{ij} \in \mathcal{B}(X_j, Y_i)$ ($i < j$). -/
noncomputable def upperTriangularRectOp
    (D : ∀ i : Fin n, X i →L[ℂ] Y i)
    (A : ∀ (i j : Fin n), i < j → (X j →L[ℂ] Y i)) :
    (∀ i : Fin n, X i) →L[ℂ] (∀ i : Fin n, Y i) :=
  ContinuousLinearMap.pi fun i ↦
    (D i).comp (ContinuousLinearMap.proj i) +
      ∑ j : Fin n, if h : i < j then (A i j h).comp (ContinuousLinearMap.proj j) else 0

/-- Coordinate evaluation of `upperTriangularRectOp`. -/
@[simp, grind =] theorem upperTriangularRectOp_apply
    (D : ∀ i : Fin n, X i →L[ℂ] Y i)
    (A : ∀ (i j : Fin n), i < j → (X j →L[ℂ] Y i))
    (x : ∀ i : Fin n, X i) (i : Fin n) :
    upperTriangularRectOp D A x i =
      D i (x i) + ∑ j : Fin n, if h : i < j then A i j h (x j) else 0 := by
  simp only [upperTriangularRectOp, pi_apply, add_apply, sum_apply, comp_apply, proj_apply]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> rfl

/-- If every diagonal block $D_i \in \mathcal{B}(X_i, Y_i)$ has dense range, then every
upper-triangular block operator `upperTriangularRectOp D A` has dense range. -/
theorem denseRange_upperTriangularRectOp
    (D : ∀ i : Fin n, X i →L[ℂ] Y i)
    (A : ∀ (i j : Fin n), i < j → (X j →L[ℂ] Y i))
    (hD : ∀ i, DenseRange (D i)) :
    DenseRange (upperTriangularRectOp D A) := by
  induction n with
  | zero =>
    intro y
    refine Metric.mem_closure_iff.mpr fun ε hε ↦
      ⟨0, ⟨fun i ↦ i.elim0, Subsingleton.elim _ _⟩, ?_⟩
    have hy0 : y = 0 := Subsingleton.elim _ _
    subst hy0
    simpa using hε
  | succ m ih =>
    intro y
    rw [Metric.mem_closure_iff]
    intro ε hε
    let D' : ∀ j : Fin m, X j.succ →L[ℂ] Y j.succ := fun j ↦ D j.succ
    let A' : ∀ (i j : Fin m), i < j → (X j.succ →L[ℂ] Y i.succ) :=
      fun i j hij ↦ A i.succ j.succ (Fin.succ_lt_succ_iff.mpr hij)
    have h_tail := Metric.mem_closure_iff.mp (ih D' A' (fun j ↦ hD j.succ) (fun j ↦ y j.succ)) ε hε
    obtain ⟨_, ⟨x_tail, rfl⟩, hdist_tail⟩ := h_tail
    let z₀ : Y 0 := ∑ j : Fin m, A 0 j.succ (Fin.succ_pos j) (x_tail j)
    have h_head := Metric.mem_closure_iff.mp (hD 0 (y 0 - z₀)) ε hε
    obtain ⟨_, ⟨x₀, rfl⟩, hdist_head⟩ := h_head
    let x : ∀ i : Fin (m + 1), X i := Fin.cons x₀ x_tail
    refine ⟨upperTriangularRectOp D A x, ⟨x, rfl⟩, ?_⟩
    rw [dist_eq_norm, pi_norm_lt_iff hε]
    intro i
    refine Fin.cases ?_ ?_ i
    · have h0 : (y - upperTriangularRectOp D A x) 0 = (y 0 - z₀) - D 0 x₀ := by
        simp only [Pi.sub_apply, upperTriangularRectOp_apply, Fin.sum_univ_succ]
        have hself : ¬ ((0 : Fin (m + 1)) < 0) := lt_irrefl 0
        have hsum0 :
            (∑ j : Fin m, if h : (0 : Fin (m + 1)) < j.succ then
              A 0 j.succ h (x j.succ) else 0) = z₀ := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [dite_eq_left (Fin.succ_pos j)]
          rfl
        rw [dite_eq_right hself, hsum0]
        change y 0 - (D 0 x₀ + (0 + z₀)) = (y 0 - z₀) - D 0 x₀
        abel
      rw [h0, ← dist_eq_norm]
      exact hdist_head
    · intro j
      have hj : (y - upperTriangularRectOp D A x) j.succ =
          (y j.succ - upperTriangularRectOp D' A' x_tail j) := by
        simp only [Pi.sub_apply, upperTriangularRectOp_apply, Fin.sum_univ_succ]
        have hnot0 : ¬ (j.succ < (0 : Fin (m + 1))) := Fin.not_lt_zero _
        rw [dite_eq_right hnot0, zero_add]
        congr 2
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        by_cases hjr : j < r
        · have hjr' : j.succ < r.succ := Fin.succ_lt_succ_iff.mpr hjr
          rw [dite_eq_left hjr', dite_eq_left hjr]
          rfl
        · have hjr' : ¬ (j.succ < r.succ) := fun h ↦ hjr (Fin.succ_lt_succ_iff.mp h)
          rw [dite_eq_right hjr', dite_eq_right hjr]
      rw [hj]
      exact (norm_le_pi_norm _ j).trans_lt (by simpa [dist_eq_norm] using hdist_tail)

/-- For $D_1 \in \mathcal{B}(X_1), \dots, D_n \in \mathcal{B}(X_n)$ and $\lambda \in \mathbb{C}$,
$\overline{\mathcal{R}(T_n^d(A) - \lambda)} = X_1 \oplus \cdots \oplus X_n$ for every
$A \in \mathcal{B}_n$ if and only if $\overline{\mathcal{R}(D_i - \lambda)} = X_i$ for all
$i = 1, \dots, n$. -/
theorem forall_denseRange_upperTriangularOp_iff
    (D : ∀ i : Fin n, X i →L[ℂ] X i) (μ : ℂ) :
    (∀ A : UpperTriangularTuple X,
      DenseRange (upperTriangularOp D A - μ • (1 : (∀ i, X i) →L[ℂ] (∀ i, X i)))) ↔
    ∀ i : Fin n, DenseRange (D i - μ • (1 : X i →L[ℂ] X i)) := by
  refine ⟨fun hAll i y ↦ ?_, fun hD A ↦ ?_⟩
  · have hAll0 := hAll (fun _ _ _ ↦ 0)
    rw [upperTriangularOp_sub_smul] at hAll0
    have h0 := hAll0 (ContinuousLinearMap.single ℂ X i y)
    rw [Metric.mem_closure_iff] at h0 ⊢
    intro ε hε
    obtain ⟨_, ⟨x, rfl⟩, hdist⟩ := h0 ε hε
    refine ⟨(D i - μ • 1) (x i), ⟨x i, rfl⟩, ?_⟩
    rw [dist_eq_norm] at hdist ⊢
    have hcoord :
        (ContinuousLinearMap.single ℂ X i y -
          upperTriangularOp (fun j ↦ D j - μ • 1) (fun _ _ _ ↦ 0) x) i =
        y - (D i - μ • 1) (x i) := by
      simp [upperTriangularOp_apply]
    rw [← hcoord]
    exact (norm_le_pi_norm _ i).trans_lt hdist
  · rw [upperTriangularOp_sub_smul]
    exact denseRange_upperTriangularRectOp (fun i ↦ D i - μ • 1) A hD

end DenseRange

/-! ### 2. Finite-Rank Closed Range Invariance and $2 \times 2$ Closed-Range Descent -/

section ClosedRangeLemmas

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]

private lemma isClosed_range_add_of_hasFiniteRange {T F₀ : E →L[ℂ] G}
    (hT : IsClosed (T.range : Set G))
    (hF : LinearMap.HasFiniteRange (F₀ : E →ₗ[ℂ] G)) :
    IsClosed ((T + F₀).range : Set G) := by
  let K : Submodule ℂ E := F₀.ker
  have hK_closed : IsClosed (K : Set E) := F₀.isClosed_ker
  have : CompleteSpace K := hK_closed.completeSpace_coe
  have hK_cofg : K.CoFG := hF.cofg_ker
  have : FiniteDimensional ℂ (E ⧸ K) := hK_cofg
  obtain ⟨M, hM⟩ := K.exists_isCompl
  have hM_fin : FiniteDimensional ℂ M := (Submodule.quotientEquivOfIsCompl K M hM).finiteDimensional
  let V : Submodule ℂ G := T.range
  have : CompleteSpace V := hT.completeSpace_coe
  let T_K : K →L[ℂ] V := (T.comp K.subtypeL).codRestrict V fun x ↦ ⟨x.1, rfl⟩
  let M_G : Submodule ℂ G := M.map (T : E →ₗ[ℂ] G)
  have hM_G_fin : FiniteDimensional ℂ M_G := Module.Finite.map M (T : E →ₗ[ℂ] G)
  have hV_eq : V = T_K.range.map V.subtype ⊔ M_G := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      have hx : x ∈ K ⊔ M := hM.sup_eq_top ▸ Submodule.mem_top
      obtain ⟨k, hk, m, hm, rfl⟩ := Submodule.mem_sup.mp hx
      rw [map_add]
      refine Submodule.add_mem_sup ?_ ⟨m, hm, rfl⟩
      exact ⟨T_K ⟨k, hk⟩, ⟨⟨k, hk⟩, rfl⟩, rfl⟩
    · refine sup_le ?_ ?_
      · rintro _ ⟨⟨y, hy⟩, _, rfl⟩; exact hy
      · rintro _ ⟨m, _, rfl⟩; exact ⟨m, rfl⟩
  have hTK_cofg : T_K.range.CoFG := by
    let q : M_G →ₗ[ℂ] (V ⧸ T_K.range) :=
      T_K.range.mkQ.comp (M_G.inclusion (by rw [hV_eq]; exact le_sup_right))
    have hq_surj : Function.Surjective q := by
      intro z
      obtain ⟨⟨v, hv⟩, rfl⟩ := Submodule.Quotient.mk_surjective T_K.range z
      have hv_sup : v ∈ T_K.range.map V.subtype ⊔ M_G := hV_eq ▸ hv
      obtain ⟨u, hu, w, hw, hvw⟩ := Submodule.mem_sup.mp hv_sup
      obtain ⟨⟨u', hu'V⟩, hu'R, rfl⟩ := hu
      have hwV : w ∈ V := by rw [hV_eq]; exact Submodule.mem_sup_right hw
      refine ⟨⟨w, hw⟩, ?_⟩
      have hsub : (⟨v, hv⟩ : V) - ⟨w, hwV⟩ = ⟨u', hu'V⟩ :=
        Subtype.ext (sub_eq_of_eq_add hvw.symm)
      change T_K.range.mkQ ⟨w, hwV⟩ = T_K.range.mkQ ⟨v, hv⟩
      rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
      change (⟨w, hwV⟩ : V) - ⟨v, hv⟩ ∈ T_K.range
      rw [← neg_sub, hsub]
      exact T_K.range.neg_mem hu'R
    exact Module.Finite.of_surjective q hq_surj
  have hTK_closed : IsClosed (T_K.range : Set V) :=
    T_K.isClosed_range_of_finite_coker
  have hTK_map_closed : IsClosed ((T_K.range.map V.subtype : Submodule ℂ G) : Set G) := by
    have himg : ((T_K.range.map V.subtype : Submodule ℂ G) : Set G) =
        Subtype.val '' (T_K.range : Set V) := by
      ext g; simp
    rw [himg]
    exact hT.isClosedEmbedding_subtypeVal.isClosedMap _ hTK_closed
  let M_TF : Submodule ℂ G := M.map ((T + F₀ : E →L[ℂ] G) : E →ₗ[ℂ] G)
  have hM_TF_fin : FiniteDimensional ℂ M_TF :=
    Module.Finite.map M ((T + F₀ : E →L[ℂ] G) : E →ₗ[ℂ] G)
  have hTF_eq : (T + F₀).range = T_K.range.map V.subtype ⊔ M_TF := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      have hx : x ∈ K ⊔ M := hM.sup_eq_top ▸ Submodule.mem_top
      obtain ⟨k, hk, m, hm, rfl⟩ := Submodule.mem_sup.mp hx
      rw [map_add]
      refine Submodule.add_mem_sup ?_ ⟨m, hm, rfl⟩
      have hFk : F₀ k = 0 := hk
      have hTFk : (T + F₀) k = T k := by rw [add_apply, hFk, add_zero]
      change (T + F₀) k ∈ T_K.range.map V.subtype
      rw [hTFk]
      exact ⟨T_K ⟨k, hk⟩, ⟨⟨k, hk⟩, rfl⟩, rfl⟩
    · refine sup_le ?_ ?_
      · rintro _ ⟨_, ⟨⟨k, hk⟩, rfl⟩, rfl⟩
        refine ⟨k, ?_⟩
        have hFk : F₀ k = 0 := hk
        change (T + F₀) k = V.subtype (T_K ⟨k, hk⟩)
        rw [add_apply, hFk, add_zero]
        rfl
      · rintro _ ⟨m, hm, rfl⟩
        exact ⟨m, rfl⟩
  rw [hTF_eq]
  exact Submodule.isClosed_sup_finiteDimensional _ _ hTK_map_closed

/-- If $T, F_0 \in \mathcal{B}(E, G)$ between complex Banach spaces and $F_0$ has finite rank, then
$\mathcal{R}(T + F_0)$ is closed if and only if $\mathcal{R}(T)$ is closed. -/
theorem isClosed_range_add_iff_of_hasFiniteRange (T F₀ : E →L[ℂ] G)
    (hF : LinearMap.HasFiniteRange (F₀ : E →ₗ[ℂ] G)) :
    IsClosed ((T + F₀).range : Set G) ↔ IsClosed (T.range : Set G) := by
  refine ⟨fun hTF ↦ ?_, fun hT ↦ isClosed_range_add_of_hasFiniteRange hT hF⟩
  have hnegF : LinearMap.HasFiniteRange ((-F₀ : E →L[ℂ] G) : E →ₗ[ℂ] G) := by
    simpa using hF.neg
  have hT_eq : (T + F₀) + (-F₀) = T := add_neg_cancel_right T F₀
  rw [← hT_eq]
  exact isClosed_range_add_of_hasFiniteRange hTF hnegF

/-- If $D_1 \in \mathcal{B}(X_1, Y_1)$, $D_2 \in \mathcal{B}(X_2, Y_2)$, and
$A_{12} \in \mathcal{B}(X_2, Y_1)$ are bounded operators between complex Banach spaces such that
$\overline{\mathcal{R}(D_1)} = Y_1$ and the $2 \times 2$ upper-triangular operator
$(x_1, x_2) \mapsto (D_1 x_1 + A_{12} x_2, D_2 x_2)$ has closed range, then $\mathcal{R}(D_2)$
is closed. -/
theorem isClosed_range_snd_of_isClosed_range_upperTriangular
    {X₁ Y₁ X₂ Y₂ : Type*}
    [NormedAddCommGroup X₁] [NormedSpace ℂ X₁] [CompleteSpace X₁]
    [NormedAddCommGroup Y₁] [NormedSpace ℂ Y₁] [CompleteSpace Y₁]
    [NormedAddCommGroup X₂] [NormedSpace ℂ X₂] [CompleteSpace X₂]
    [NormedAddCommGroup Y₂] [NormedSpace ℂ Y₂] [CompleteSpace Y₂]
    (D₁ : X₁ →L[ℂ] Y₁) (D₂ : X₂ →L[ℂ] Y₂) (A₁₂ : X₂ →L[ℂ] Y₁)
    (hD₁ : DenseRange D₁)
    (hM : IsClosed (((D₁.comp (fst ℂ X₁ X₂) + A₁₂.comp (snd ℂ X₁ X₂)).prod
      (D₂.comp (snd ℂ X₁ X₂))).range : Set (Y₁ × Y₂))) :
    IsClosed (D₂.range : Set Y₂) := by
  let M : X₁ × X₂ →L[ℂ] Y₁ × Y₂ :=
    (D₁.comp (fst ℂ X₁ X₂) + A₁₂.comp (snd ℂ X₁ X₂)).prod (D₂.comp (snd ℂ X₁ X₂))
  have : CompleteSpace M.range := hM.completeSpace_coe
  have hopen := M.rangeRestrict.isOpenMap Set.rangeFactorization_surjective
  obtain ⟨ε, hε, hball⟩ :=
    Metric.isOpen_iff.mp (hopen _ (Metric.isOpen_ball : IsOpen (Metric.ball (0 : X₁ × X₂) 1)))
      0 ⟨0, by simp, Subtype.ext (map_zero M)⟩
  have hlift : ∀ z₂ : X₂, ∃ x₂ : X₂, D₂ x₂ = D₂ z₂ ∧ ‖x₂‖ ≤ (2 / ε) * ‖D₂ z₂‖ := by
    intro z₂
    by_cases hz₂ : D₂ z₂ = 0
    · refine ⟨0, by simp [hz₂], by simp [hz₂]⟩
    · have hpos : 0 < ‖D₂ z₂‖ := norm_pos_iff.mpr hz₂
      have hmem_clos : -A₁₂ z₂ ∈ closure (Set.range D₁) := hD₁ (-A₁₂ z₂)
      obtain ⟨_, ⟨z₁, rfl⟩, hdist⟩ := Metric.mem_closure_iff.mp hmem_clos ‖D₂ z₂‖ hpos
      rw [dist_eq_norm, ← norm_neg, neg_sub, sub_neg_eq_add] at hdist
      let y : M.range := M.rangeRestrict (z₁, z₂)
      have hy_norm : ‖y‖ ≤ ‖D₂ z₂‖ := by
        change ‖M (z₁, z₂)‖ ≤ ‖D₂ z₂‖
        rw [Prod.norm_def]
        exact max_le hdist.le le_rfl
      let c : ℂ := ((ε / (2 * ‖D₂ z₂‖) : ℝ) : ℂ)
      have hc_pos : 0 < ε / (2 * ‖D₂ z₂‖) := by positivity
      have hcy_ball : c • y ∈ Metric.ball (0 : M.range) ε := by
        rw [Metric.mem_ball, dist_zero_right, norm_smul, Complex.norm_real,
          Real.norm_of_nonneg hc_pos.le]
        calc (ε / (2 * ‖D₂ z₂‖)) * ‖y‖
            ≤ (ε / (2 * ‖D₂ z₂‖)) * ‖D₂ z₂‖ :=
              mul_le_mul_of_nonneg_left hy_norm hc_pos.le
          _ = ε / 2 := by field_simp
          _ < ε := half_lt_self hε
      obtain ⟨⟨w₁, w₂⟩, hw_ball, hw_eq⟩ := hball hcy_ball
      rw [Metric.mem_ball, dist_zero_right] at hw_ball
      let cinv : ℂ := ((2 * ‖D₂ z₂‖ / ε : ℝ) : ℂ)
      have hcinv_pos : 0 < 2 * ‖D₂ z₂‖ / ε := by positivity
      have hccinv : cinv * c = 1 := by
        rw [← Complex.ofReal_mul]
        congr 1
        field_simp
      refine ⟨cinv • w₂, ?_, ?_⟩
      · have hM_w : M (w₁, w₂) = c • M (z₁, z₂) := congrArg Subtype.val hw_eq
        have h2 : D₂ w₂ = c • D₂ z₂ := congrArg Prod.snd hM_w
        rw [map_smul, h2, smul_smul, hccinv, one_smul]
      · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hcinv_pos.le]
        have hw₂_le : ‖w₂‖ ≤ ‖(w₁, w₂)‖ := norm_snd_le (w₁, w₂)
        calc (2 * ‖D₂ z₂‖ / ε) * ‖w₂‖
            ≤ (2 * ‖D₂ z₂‖ / ε) * 1 :=
              mul_le_mul_of_nonneg_left (hw₂_le.trans hw_ball.le) hcinv_pos.le
          _ = (2 / ε) * ‖D₂ z₂‖ := by ring
  let q : (X₂ ⧸ D₂.ker) →L[ℂ] Y₂ :=
    (D₂.ker.liftQ (D₂ : X₂ →ₗ[ℂ] Y₂) le_rfl).mkContinuous ‖D₂‖ fun u ↦ by
      refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
      have hδ' : 0 < δ / (‖D₂‖ + 1) := by positivity
      obtain ⟨x, hx_eq, hx_norm⟩ :=
        QuotientAddGroup.exists_norm_mk_lt (S := D₂.ker.toAddSubgroup) u hδ'
      have hq_u : (D₂.ker.liftQ (D₂ : X₂ →ₗ[ℂ] Y₂) le_rfl) u = D₂ x := by
        rw [← hx_eq]; rfl
      rw [hq_u]
      calc ‖D₂ x‖ ≤ ‖D₂‖ * ‖x‖ := D₂.le_opNorm x
        _ ≤ ‖D₂‖ * (‖u‖ + δ / (‖D₂‖ + 1)) :=
          mul_le_mul_of_nonneg_left hx_norm.le (norm_nonneg D₂)
        _ = ‖D₂‖ * ‖u‖ + (‖D₂‖ / (‖D₂‖ + 1)) * δ := by ring
        _ ≤ ‖D₂‖ * ‖u‖ + 1 * δ := by
          gcongr
          rw [div_le_one (by positivity)]
          linarith
        _ = ‖D₂‖ * ‖u‖ + δ := by ring
  have hanti : AntilipschitzWith (Real.toNNReal (2 / ε)) q :=
    AntilipschitzWith.of_le_mul_dist fun u v ↦ by
      rw [dist_eq_norm, dist_eq_norm, ← map_sub]
      obtain ⟨z₂, hz₂_eq⟩ := D₂.ker.mkQ_surjective (u - v)
      rw [← hz₂_eq]
      obtain ⟨x₂, hx₂_eq, hx₂_norm⟩ := hlift z₂
      have hmk_eq : D₂.ker.mkQ z₂ = D₂.ker.mkQ x₂ :=
        (Submodule.Quotient.eq D₂.ker).mpr (by
          rw [LinearMap.mem_ker, map_sub]
          change D₂ z₂ - D₂ x₂ = 0
          rw [hx₂_eq, sub_self])
      have hq_norm : ‖D₂.ker.mkQ x₂‖ ≤ ‖x₂‖ := Submodule.Quotient.norm_mk_le D₂.ker x₂
      have hq_val : q (D₂.ker.mkQ x₂) = D₂ x₂ := rfl
      rw [hmk_eq, hq_val, hx₂_eq, Real.coe_toNNReal (2 / ε) (by positivity)]
      exact hq_norm.trans hx₂_norm
  have hrange_eq : (D₂.range : Set Y₂) = Set.range q := by
    ext y
    simp only [SetLike.mem_coe, LinearMap.mem_range, coe_coe, Set.mem_range]
    refine ⟨fun ⟨x, hx⟩ ↦ ⟨D₂.ker.mkQ x, hx⟩, fun ⟨u, hu⟩ ↦ ?_⟩
    obtain ⟨x, hx_eq⟩ := D₂.ker.mkQ_surjective u
    rw [← hx_eq] at hu
    exact ⟨x, hu⟩
  rw [hrange_eq]
  exact hanti.isClosed_range q.uniformContinuous

end ClosedRangeLemmas

/-! ### 3. $2 \times 2$ Upper Triangular Factorization and Basic Spectral Inclusions -/

section BasicSpectralInclusions

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- $2 \times 2$ upper-triangular block operator $\begin{bmatrix} P & B \\ 0 & Q \end{bmatrix}$
on $E \times F$. -/
noncomputable def upperTriangular2 (P : E →L[ℂ] E) (B : F →L[ℂ] E) (Q : F →L[ℂ] F) :
    E × F →L[ℂ] E × F :=
  (P.comp (fst ℂ E F) + B.comp (snd ℂ E F)).prod (Q.comp (snd ℂ E F))

/-- Coordinate evaluation of `upperTriangular2`. -/
@[simp, grind =] theorem upperTriangular2_apply
    (P : E →L[ℂ] E) (B : F →L[ℂ] E) (Q : F →L[ℂ] F) (p : E × F) :
    upperTriangular2 P B Q p = (P p.1 + B p.2, Q p.2) := rfl

/-- Invertible upper-triangular shear $\begin{bmatrix} I & B \\ 0 & I \end{bmatrix}$ on
$E \times F$. -/
noncomputable def shear2 (B : F →L[ℂ] E) : (E × F) ≃L[ℂ] (E × F) where
  toFun p := (p.1 + B p.2, p.2)
  invFun p := (p.1 - B p.2, p.2)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp
  map_add' p q := by ext <;> simp [add_assoc, add_left_comm, add_comm]
  map_smul' c p := by ext <;> simp
  continuous_toFun := (continuous_fst.add (B.continuous.comp continuous_snd)).prodMk continuous_snd
  continuous_invFun := (continuous_fst.sub (B.continuous.comp continuous_snd)).prodMk continuous_snd

/-- Factorization $\begin{bmatrix} P & B \\ 0 & Q \end{bmatrix} =
\begin{bmatrix} I & 0 \\ 0 & Q \end{bmatrix}
\begin{bmatrix} I & B \\ 0 & I \end{bmatrix}
\begin{bmatrix} P & 0 \\ 0 & I \end{bmatrix}$. -/
theorem upperTriangular2_eq_comp (P : E →L[ℂ] E) (B : F →L[ℂ] E) (Q : F →L[ℂ] F) :
    upperTriangular2 P B Q =
      (((ContinuousLinearMap.id ℂ E).prodMap Q).comp (shear2 B : (E × F) →L[ℂ] (E × F))).comp
        (P.prodMap (ContinuousLinearMap.id ℂ F)) := by
  ext x <;> simp [upperTriangular2, shear2]

private def kerProdMapIdRightEquiv (P : E →L[ℂ] E) :
    (P.prodMap (ContinuousLinearMap.id ℂ F)).ker ≃ₗ[ℂ] P.ker where
  toFun := fun ⟨⟨x, _⟩, h⟩ ↦ ⟨x, (Prod.mk.inj h).1⟩
  invFun := fun ⟨x, hx⟩ ↦ ⟨⟨x, 0⟩, Prod.ext hx rfl⟩
  left_inv := fun ⟨⟨x, y⟩, h⟩ ↦ by
    have hy : y = 0 := (Prod.mk.inj h).2
    subst hy; rfl
  right_inv := fun ⟨_, _⟩ ↦ rfl
  map_add' := fun _ _ ↦ rfl
  map_smul' := fun _ _ ↦ rfl

private def kerIdProdMapLeftEquiv (Q : F →L[ℂ] F) :
    ((ContinuousLinearMap.id ℂ E).prodMap Q).ker ≃ₗ[ℂ] Q.ker where
  toFun := fun ⟨⟨_, y⟩, h⟩ ↦ ⟨y, (Prod.mk.inj h).2⟩
  invFun := fun ⟨y, hy⟩ ↦ ⟨⟨0, y⟩, Prod.ext rfl hy⟩
  left_inv := fun ⟨⟨x, y⟩, h⟩ ↦ by
    have hx : x = 0 := (Prod.mk.inj h).1
    subst hx; rfl
  right_inv := fun ⟨_, _⟩ ↦ rfl
  map_add' := fun _ _ ↦ rfl
  map_smul' := fun _ _ ↦ rfl

private lemma isLeftFredholm_prodMap_id_right {P : E →L[ℂ] E} (hP : IsLeftFredholm P) :
    IsLeftFredholm (P.prodMap (ContinuousLinearMap.id ℂ F)) := by
  rw [isLeftFredholm_iff] at hP ⊢
  refine ⟨?_, ?_⟩
  · have : FiniteDimensional ℂ P.ker := hP.1
    exact (kerProdMapIdRightEquiv P (F := F)).symm.finiteDimensional
  · have hrange : ((P.prodMap (ContinuousLinearMap.id ℂ F)).range : Set (E × F)) =
        (P.range : Set E) ×ˢ Set.univ := by
      ext ⟨x, y⟩
      simp only [SetLike.mem_coe, LinearMap.mem_range, coe_coe, Set.mem_prod, Set.mem_univ,
        and_true]
      exact ⟨fun ⟨⟨a, b⟩, h⟩ ↦ ⟨a, (Prod.mk.inj h).1⟩, fun ⟨a, ha⟩ ↦ ⟨(a, y), Prod.ext ha rfl⟩⟩
    rw [hrange]
    exact hP.2.prod isClosed_univ

private lemma isLeftFredholm_id_prodMap_left {Q : F →L[ℂ] F} (hQ : IsLeftFredholm Q) :
    IsLeftFredholm ((ContinuousLinearMap.id ℂ E).prodMap Q) := by
  rw [isLeftFredholm_iff] at hQ ⊢
  refine ⟨?_, ?_⟩
  · have : FiniteDimensional ℂ Q.ker := hQ.1
    exact (kerIdProdMapLeftEquiv Q (E := E)).symm.finiteDimensional
  · have hrange : (((ContinuousLinearMap.id ℂ E).prodMap Q).range : Set (E × F)) =
        Set.univ ×ˢ (Q.range : Set F) := by
      ext ⟨x, y⟩
      simp only [SetLike.mem_coe, LinearMap.mem_range, coe_coe, Set.mem_prod, Set.mem_univ,
        true_and]
      exact ⟨fun ⟨⟨a, b⟩, h⟩ ↦ ⟨b, (Prod.mk.inj h).2⟩, fun ⟨b, hb⟩ ↦ ⟨(x, b), Prod.ext rfl hb⟩⟩
    rw [hrange]
    exact isClosed_univ.prod hQ.2

private noncomputable def quotProdMapIdRightEquiv (P : E →L[ℂ] E) :
    (E ⧸ P.range) ≃ₗ[ℂ] ((E × F) ⧸ (P.prodMap (ContinuousLinearMap.id ℂ F)).range) :=
  LinearEquiv.ofBijective
    (P.range.liftQ
      { toFun := fun x ↦ (P.prodMap (ContinuousLinearMap.id ℂ F)).range.mkQ (x, 0)
        map_add' := fun a b ↦ by
          have hpair : ((a + b, (0 : F)) : E × F) = (a, 0) + (b, 0) := by ext <;> simp
          rw [hpair, map_add]
        map_smul' := fun c a ↦ by
          have hpair : ((c • a, (0 : F)) : E × F) = c • (a, 0) := by ext <;> simp
          rw [hpair, map_smul]; rfl }
      (by
        rintro _ ⟨a, rfl⟩
        rw [LinearMap.mem_ker]
        change (P.prodMap (ContinuousLinearMap.id ℂ F)).range.mkQ (P a, 0) = 0
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact ⟨(a, 0), by simp⟩))
    ⟨(injective_iff_map_eq_zero _).mpr fun z hz ↦ by
      obtain ⟨x, rfl⟩ := P.range.mkQ_surjective z
      simp only [Submodule.liftQ_apply, LinearMap.coe_mk, AddHom.coe_mk, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero, LinearMap.mem_range, coe_coe] at hz ⊢
      obtain ⟨⟨a, b⟩, hab⟩ := hz
      exact ⟨a, congrArg Prod.fst hab⟩,
     fun z ↦ by
      obtain ⟨⟨x, y⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ z
      refine ⟨P.range.mkQ x, ?_⟩
      simp only [Submodule.liftQ_apply, LinearMap.coe_mk, AddHom.coe_mk, Submodule.mkQ_apply,
        Submodule.Quotient.eq, LinearMap.mem_range, coe_coe]
      refine ⟨(0, -y), by ext <;> simp⟩⟩

private noncomputable def quotIdProdMapLeftEquiv (Q : F →L[ℂ] F) :
    (F ⧸ Q.range) ≃ₗ[ℂ] ((E × F) ⧸ ((ContinuousLinearMap.id ℂ E).prodMap Q).range) :=
  LinearEquiv.ofBijective
    (Q.range.liftQ
      { toFun := fun y ↦ ((ContinuousLinearMap.id ℂ E).prodMap Q).range.mkQ (0, y)
        map_add' := fun a b ↦ by
          have hpair : (((0 : E), a + b) : E × F) = (0, a) + (0, b) := by ext <;> simp
          rw [hpair, map_add]
        map_smul' := fun c a ↦ by
          have hpair : (((0 : E), c • a) : E × F) = c • (0, a) := by ext <;> simp
          rw [hpair, map_smul]; rfl }
      (by
        rintro _ ⟨b, rfl⟩
        rw [LinearMap.mem_ker]
        change ((ContinuousLinearMap.id ℂ E).prodMap Q).range.mkQ (0, Q b) = 0
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact ⟨(0, b), by simp⟩))
    ⟨(injective_iff_map_eq_zero _).mpr fun z hz ↦ by
      obtain ⟨y, rfl⟩ := Q.range.mkQ_surjective z
      simp only [Submodule.liftQ_apply, LinearMap.coe_mk, AddHom.coe_mk, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero, LinearMap.mem_range, coe_coe] at hz ⊢
      obtain ⟨⟨a, b⟩, hab⟩ := hz
      exact ⟨b, congrArg Prod.snd hab⟩,
     fun z ↦ by
      obtain ⟨⟨x, y⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ z
      refine ⟨Q.range.mkQ y, ?_⟩
      simp only [Submodule.liftQ_apply, LinearMap.coe_mk, AddHom.coe_mk, Submodule.mkQ_apply,
        Submodule.Quotient.eq, LinearMap.mem_range, coe_coe]
      refine ⟨(-x, 0), by ext <;> simp⟩⟩

private noncomputable def strongDualProdEquiv :
    StrongDual ℂ (E × F) ≃L[ℂ] (StrongDual ℂ F × StrongDual ℂ E) where
  toFun f := (f.comp (inr ℂ E F), f.comp (inl ℂ E F))
  invFun g := g.2.comp (fst ℂ E F) + g.1.comp (snd ℂ E F)
  left_inv f := by
    refine ContinuousLinearMap.ext fun p ↦ ?_
    rcases p with ⟨x, y⟩
    have hxy : (x, y) = inl ℂ E F x + inr ℂ E F y := by ext <;> simp
    calc (f.comp (inl ℂ E F)) x + (f.comp (inr ℂ E F)) y
        = f (inl ℂ E F x + inr ℂ E F y) := (map_add f _ _).symm
      _ = f (x, y) := by rw [← hxy]
  right_inv g := by
    rcases g with ⟨g₁, g₂⟩
    refine Prod.ext (ContinuousLinearMap.ext fun y ↦ ?_) (ContinuousLinearMap.ext fun x ↦ ?_)
    · simp
    · simp
  map_add' _ _ := by ext <;> rfl
  map_smul' _ _ := by ext <;> rfl
  continuous_toFun :=
    ((ContinuousLinearMap.precomp ℂ (inr ℂ E F)).continuous).prodMk
      (ContinuousLinearMap.precomp ℂ (inl ℂ E F)).continuous
  continuous_invFun :=
    ((ContinuousLinearMap.precomp ℂ (fst ℂ E F)).continuous.comp continuous_snd).add
      ((ContinuousLinearMap.precomp ℂ (snd ℂ E F)).continuous.comp continuous_fst)

private lemma strongDualProdEquiv_comp_precomp_upperTriangular2
    (P : E →L[ℂ] E) (B : F →L[ℂ] E) (Q : F →L[ℂ] F) :
    ((strongDualProdEquiv (E := E) (F := F) :
        StrongDual ℂ (E × F) →L[ℂ] (StrongDual ℂ F × StrongDual ℂ E))).comp
        (precomp ℂ (upperTriangular2 P B Q)) =
      (upperTriangular2 (precomp ℂ Q : StrongDual ℂ F →L[ℂ] StrongDual ℂ F)
        (precomp ℂ B : StrongDual ℂ E →L[ℂ] StrongDual ℂ F)
        (precomp ℂ P : StrongDual ℂ E →L[ℂ] StrongDual ℂ E)).comp
        (strongDualProdEquiv (E := E) (F := F) :
          StrongDual ℂ (E × F) →L[ℂ] (StrongDual ℂ F × StrongDual ℂ E)) := by
  refine ContinuousLinearMap.ext fun f ↦
    Prod.ext (ContinuousLinearMap.ext fun y ↦ ?_) (ContinuousLinearMap.ext fun x ↦ ?_)
  · have hL : (((strongDualProdEquiv (E := E) (F := F) :
        StrongDual ℂ (E × F) →L[ℂ] (StrongDual ℂ F × StrongDual ℂ E)).comp
        (precomp ℂ (upperTriangular2 P B Q))) f).1 y =
        f (upperTriangular2 P B Q (inr ℂ E F y)) := rfl
    have hR : (((upperTriangular2 (precomp ℂ Q : StrongDual ℂ F →L[ℂ] StrongDual ℂ F)
        (precomp ℂ B : StrongDual ℂ E →L[ℂ] StrongDual ℂ F)
        (precomp ℂ P : StrongDual ℂ E →L[ℂ] StrongDual ℂ E)).comp
        (strongDualProdEquiv (E := E) (F := F) :
          StrongDual ℂ (E × F) →L[ℂ] (StrongDual ℂ F × StrongDual ℂ E))) f).1 y =
        f (inr ℂ E F (Q y)) + f (inl ℂ E F (B y)) := rfl
    rw [hL, hR, add_comm]
    have hvec : upperTriangular2 P B Q (inr ℂ E F y) =
        inl ℂ E F (B y) + inr ℂ E F (Q y) := by ext <;> simp [upperTriangular2]
    rw [hvec, map_add]
  · have hL : (((strongDualProdEquiv (E := E) (F := F) :
        StrongDual ℂ (E × F) →L[ℂ] (StrongDual ℂ F × StrongDual ℂ E)).comp
        (precomp ℂ (upperTriangular2 P B Q))) f).2 x =
        f (upperTriangular2 P B Q (inl ℂ E F x)) := rfl
    have hR : (((upperTriangular2 (precomp ℂ Q : StrongDual ℂ F →L[ℂ] StrongDual ℂ F)
        (precomp ℂ B : StrongDual ℂ E →L[ℂ] StrongDual ℂ F)
        (precomp ℂ P : StrongDual ℂ E →L[ℂ] StrongDual ℂ E)).comp
        (strongDualProdEquiv (E := E) (F := F) :
          StrongDual ℂ (E × F) →L[ℂ] (StrongDual ℂ F × StrongDual ℂ E))) f).2 x =
        f (inl ℂ E F (P x)) := rfl
    rw [hL, hR]
    have hvec : upperTriangular2 P B Q (inl ℂ E F x) = inl ℂ E F (P x) := by
      ext <;> simp [upperTriangular2]
    rw [hvec]

private lemma prodMap_id_right_index {P : E →L[ℂ] E} :
    (P.prodMap (ContinuousLinearMap.id ℂ F)).index = P.index := by
  have hker_eq : finrank ℂ (P.prodMap (ContinuousLinearMap.id ℂ F)).ker = finrank ℂ P.ker :=
    (kerProdMapIdRightEquiv P (F := F)).finrank_eq
  have hcoker_eq :
      finrank ℂ ((E × F) ⧸ (P.prodMap (ContinuousLinearMap.id ℂ F)).range) =
        finrank ℂ (E ⧸ P.range) :=
    (quotProdMapIdRightEquiv P (F := F)).finrank_eq.symm
  rw [index_def, LinearMap.index_eq_finrank_sub, P.index_def, LinearMap.index_eq_finrank_sub,
    hker_eq, hcoker_eq]

private lemma id_prodMap_left_index {Q : F →L[ℂ] F} :
    ((ContinuousLinearMap.id ℂ E).prodMap Q).index = Q.index := by
  have hker_eq :
      finrank ℂ ((ContinuousLinearMap.id ℂ E).prodMap Q).ker = finrank ℂ Q.ker :=
    (kerIdProdMapLeftEquiv Q (E := E)).finrank_eq
  have hcoker_eq :
      finrank ℂ ((E × F) ⧸ ((ContinuousLinearMap.id ℂ E).prodMap Q).range) =
        finrank ℂ (F ⧸ Q.range) :=
    (quotIdProdMapLeftEquiv Q (E := E)).finrank_eq.symm
  rw [index_def, LinearMap.index_eq_finrank_sub, Q.index_def, LinearMap.index_eq_finrank_sub,
    hker_eq, hcoker_eq]

variable [CompleteSpace E] [CompleteSpace F]

private lemma isLeftFredholm_iff_of_comp_eq
    {G₁ G₂ : Type*}
    [NormedAddCommGroup G₁] [NormedSpace ℂ G₁] [CompleteSpace G₁]
    [NormedAddCommGroup G₂] [NormedSpace ℂ G₂] [CompleteSpace G₂]
    {T₁ : G₁ →L[ℂ] G₁} {T₂ : G₂ →L[ℂ] G₂} (e : G₁ ≃L[ℂ] G₂)
    (hconj : e.toContinuousLinearMap.comp T₁ = T₂.comp e.toContinuousLinearMap) :
    IsLeftFredholm T₁ ↔ IsLeftFredholm T₂ := by
  have hT₁_eq : T₁ = (e.symm.toContinuousLinearMap.comp T₂).comp e.toContinuousLinearMap := by
    ext x
    have h1 := DFunLike.congr_fun hconj x
    simp only [comp_apply, ContinuousLinearEquiv.coe_coe] at h1 ⊢
    rw [← h1, e.symm_apply_apply]
  have hT₂_eq : T₂ = (e.toContinuousLinearMap.comp T₁).comp e.symm.toContinuousLinearMap := by
    ext y
    have h1 := DFunLike.congr_fun hconj (e.symm y)
    simp only [comp_apply, ContinuousLinearEquiv.coe_coe, e.apply_symm_apply] at h1 ⊢
    exact h1.symm
  rw [isLeftFredholm_iff_isUpperSemiFredholm, isLeftFredholm_iff_isUpperSemiFredholm]
  refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_⟩
  · rw [hT₂_eq]
    exact (e.isFredholm.isUpperSemiFredholm.comp h1).comp e.symm.isFredholm.isUpperSemiFredholm
  · rw [hT₁_eq]
    exact (e.symm.isFredholm.isUpperSemiFredholm.comp h2).comp e.isFredholm.isUpperSemiFredholm

/-- If $P \in \Phi_l(E)$ and $Q \in \Phi_l(F)$, then
$\begin{bmatrix} P & B \\ 0 & Q \end{bmatrix} \in \Phi_l(E \times F)$. -/
theorem isLeftFredholm_upperTriangular2 {P : E →L[ℂ] E} {Q : F →L[ℂ] F} (B : F →L[ℂ] E)
    (hP : IsLeftFredholm P) (hQ : IsLeftFredholm Q) :
    IsLeftFredholm (upperTriangular2 P B Q) := by
  rw [upperTriangular2_eq_comp, isLeftFredholm_iff_isUpperSemiFredholm]
  have h1 : (P.prodMap (ContinuousLinearMap.id ℂ F)).IsUpperSemiFredholm :=
    (isLeftFredholm_iff_isUpperSemiFredholm _).mp (isLeftFredholm_prodMap_id_right hP)
  have h2 : ((ContinuousLinearMap.id ℂ E).prodMap Q).IsUpperSemiFredholm :=
    (isLeftFredholm_iff_isUpperSemiFredholm _).mp (isLeftFredholm_id_prodMap_left hQ)
  exact h2.comp (((shear2 B).isFredholm.isUpperSemiFredholm).comp h1)

/-- If $P \in \Phi_r(E)$ and $Q \in \Phi_r(F)$, then
$\begin{bmatrix} P & B \\ 0 & Q \end{bmatrix} \in \Phi_r(E \times F)$. -/
theorem isRightFredholm_upperTriangular2 {P : E →L[ℂ] E} {Q : F →L[ℂ] F} (B : F →L[ℂ] E)
    (hP : IsRightFredholm P) (hQ : IsRightFredholm Q) :
    IsRightFredholm (upperTriangular2 P B Q) := by
  rw [isRightFredholm_iff_isLeftFredholm_precomp]
  rw [isLeftFredholm_iff_of_comp_eq (strongDualProdEquiv (E := E) (F := F))
    (strongDualProdEquiv_comp_precomp_upperTriangular2 P B Q)]
  exact isLeftFredholm_upperTriangular2 _
    ((isRightFredholm_iff_isLeftFredholm_precomp Q).mp hQ)
    ((isRightFredholm_iff_isLeftFredholm_precomp P).mp hP)

/-- If $\begin{bmatrix} P & B \\ 0 & Q \end{bmatrix} \in \Phi_l(E \times F)$, then
$P \in \Phi_l(E)$. -/
theorem isLeftFredholm_fst_of_isLeftFredholm_upperTriangular2
    {P : E →L[ℂ] E} {Q : F →L[ℂ] F} (B : F →L[ℂ] E)
    (hM : IsLeftFredholm (upperTriangular2 P B Q)) : IsLeftFredholm P := by
  have hcol : (upperTriangular2 P B Q).comp (inl ℂ E F) = (inl ℂ E F).comp P := by
    ext x <;> simp [upperTriangular2]
  have hinl : IsLeftFredholm (inl ℂ E F) := by
    rw [isLeftFredholm_iff]
    refine ⟨?_, ?_⟩
    · have hk : (inl ℂ E F).ker = ⊥ :=
        LinearMap.ker_eq_bot.mpr fun _ _ h ↦ (Prod.mk.inj h).1
      rw [hk]; infer_instance
    · have hr : ((inl ℂ E F).range : Set (E × F)) = Set.univ ×ˢ ({0} : Set F) := by
        ext ⟨x, y⟩
        simp only [SetLike.mem_coe, LinearMap.mem_range, coe_coe, inl_apply, Prod.mk.injEq,
          Set.mem_prod, Set.mem_univ, Set.mem_singleton_iff, true_and]
        exact ⟨fun ⟨a, _, hy⟩ ↦ hy.symm, fun hy ↦ ⟨x, rfl, hy.symm⟩⟩
      rw [hr]
      exact isClosed_univ.prod isClosed_singleton
  have hcomp : IsLeftFredholm ((upperTriangular2 P B Q).comp (inl ℂ E F)) := by
    rw [isLeftFredholm_iff_isUpperSemiFredholm] at hM hinl ⊢
    exact hM.comp hinl
  rw [hcol] at hcomp
  rw [isLeftFredholm_iff] at hcomp ⊢
  refine ⟨?_, ?_⟩
  · have hker_eq : ((inl ℂ E F).comp P).ker = P.ker := by
      ext x; simp
    rw [← hker_eq]; exact hcomp.1
  · have hrange_pre : (P.range : Set E) =
        (fun x : E ↦ (x, (0 : F))) ⁻¹' (((inl ℂ E F).comp P).range : Set (E × F)) := by
      ext x
      simp only [SetLike.mem_coe, LinearMap.mem_range, coe_coe, comp_apply, inl_apply,
        Set.mem_preimage, Prod.mk.injEq, and_true]
    rw [hrange_pre]
    exact hcomp.2.preimage (continuous_id.prodMk continuous_const)

omit [CompleteSpace E] [CompleteSpace F] in
private lemma not_cofg_range_upperTriangular2_of_not_cofg_snd
    {P : E →L[ℂ] E} {Q : F →L[ℂ] F} (B : F →L[ℂ] E) (hQR : ¬ Q.range.CoFG) :
    ¬ (upperTriangular2 P B Q).range.CoFG := by
  intro hMcofg
  have : FiniteDimensional ℂ ((E × F) ⧸ (upperTriangular2 P B Q).range) := hMcofg
  let q : ((E × F) ⧸ (upperTriangular2 P B Q).range) →ₗ[ℂ] (F ⧸ Q.range) :=
    (upperTriangular2 P B Q).range.liftQ
      (Q.range.mkQ.comp (snd ℂ E F : (E × F) →ₗ[ℂ] F))
      (by
        rintro _ ⟨⟨x, y⟩, rfl⟩
        rw [LinearMap.mem_ker, LinearMap.coe_comp, Function.comp_apply,
          ContinuousLinearMap.coe_coe, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact ⟨y, rfl⟩)
  have hq_surj : Function.Surjective q := by
    intro z
    obtain ⟨y, rfl⟩ := Q.range.mkQ_surjective z
    exact ⟨(upperTriangular2 P B Q).range.mkQ (0, y), rfl⟩
  exact hQR (Module.Finite.of_surjective q hq_surj)

omit [CompleteSpace E] [CompleteSpace F] in
private lemma not_cofg_range_upperTriangular2_of_not_cofg_fst
    {P : E →L[ℂ] E} {Q : F →L[ℂ] F} (B : F →L[ℂ] E)
    (hQ : IsLeftFredholm Q) (hPR : ¬ P.range.CoFG) :
    ¬ (upperTriangular2 P B Q).range.CoFG := by
  intro hMcofg
  have hQker : FiniteDimensional ℂ Q.ker := (isLeftFredholm_iff Q).mp hQ |>.1
  let S := ((ContinuousLinearMap.id ℂ E).prodMap Q : (E × F) →L[ℂ] (E × F))
  let T₀ := ((shear2 B : (E × F) →L[ℂ] (E × F)).comp (P.prodMap (ContinuousLinearMap.id ℂ F)))
  have hST_eq : S.comp T₀ = upperTriangular2 P B Q := (upperTriangular2_eq_comp P B Q).symm
  have hSker_fin : FiniteDimensional ℂ S.ker :=
    (kerIdProdMapLeftEquiv Q (E := E)).symm.finiteDimensional
  have : FiniteDimensional ℂ ((E × F) ⧸ (S.comp T₀).range) := hST_eq ▸ hMcofg
  let q₁ : ((E × F) ⧸ (T₀.range ⊔ S.ker)) →ₗ[ℂ] ((E × F) ⧸ (S.comp T₀).range) :=
    (T₀.range ⊔ S.ker).liftQ
      ((S.comp T₀).range.mkQ.comp (S : (E × F) →ₗ[ℂ] (E × F)))
      (sup_le
        (by rintro _ ⟨z, rfl⟩
            rw [LinearMap.mem_ker, LinearMap.coe_comp, Function.comp_apply,
              ContinuousLinearMap.coe_coe, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
            exact ⟨z, rfl⟩)
        (by rintro z hz
            have hz0 : S z = 0 := hz
            rw [LinearMap.mem_ker, LinearMap.coe_comp, Function.comp_apply,
              ContinuousLinearMap.coe_coe, hz0, map_zero]))
  have hq₁_inj : Function.Injective q₁ :=
    (injective_iff_map_eq_zero _).mpr fun u hu ↦ by
      obtain ⟨w, rfl⟩ := (T₀.range ⊔ S.ker).mkQ_surjective u
      change (S.comp T₀).range.mkQ (S w) = 0 at hu
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hu
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      obtain ⟨z, hz⟩ := hu
      have hsub_ker : w - T₀ z ∈ S.ker := by
        rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
        exact hz.symm
      have hw_eq : w = T₀ z + (w - T₀ z) := (add_sub_cancel _ _).symm
      rw [hw_eq]
      exact Submodule.add_mem_sup ⟨z, rfl⟩ hsub_ker
  have : FiniteDimensional ℂ ((E × F) ⧸ (T₀.range ⊔ S.ker)) :=
    FiniteDimensional.of_injective q₁ hq₁_inj
  let p₂ : ((E × F) ⧸ T₀.range) →ₗ[ℂ] ((E × F) ⧸ (T₀.range ⊔ S.ker)) :=
    Submodule.factor le_sup_left
  have hker_p₂_fin : FiniteDimensional ℂ (LinearMap.ker p₂) := by
    let φ : S.ker →ₗ[ℂ] LinearMap.ker p₂ :=
      { toFun := fun k ↦ ⟨T₀.range.mkQ (k : E × F), by
          change T₀.range.mapQ (T₀.range ⊔ S.ker) LinearMap.id le_sup_left
            (T₀.range.mkQ (k : E × F)) = 0
          change (T₀.range ⊔ S.ker).mkQ (k : E × F) = 0
          rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
          exact Submodule.mem_sup_right k.2⟩
        map_add' := fun a b ↦ Subtype.ext (by simp)
        map_smul' := fun c a ↦ Subtype.ext (by simp) }
    have hφ_surj : Function.Surjective φ := by
      rintro ⟨u, hu⟩
      obtain ⟨w, rfl⟩ := T₀.range.mkQ_surjective u
      change T₀.range.mapQ (T₀.range ⊔ S.ker) LinearMap.id le_sup_left (T₀.range.mkQ w) = 0 at hu
      change (T₀.range ⊔ S.ker).mkQ w = 0 at hu
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hu
      obtain ⟨t, ht, k, hk, rfl⟩ := Submodule.mem_sup.mp hu
      refine ⟨⟨k, hk⟩, Subtype.ext ?_⟩
      change T₀.range.mkQ k = T₀.range.mkQ (t + k)
      rw [map_add, Submodule.mkQ_apply T₀.range t,
        (Submodule.Quotient.mk_eq_zero T₀.range).mpr ht, zero_add]
    exact Module.Finite.of_surjective φ hφ_surj
  have : FiniteDimensional ℂ (((E × F) ⧸ T₀.range) ⧸ LinearMap.ker p₂) :=
    (LinearMap.quotKerEquivRange p₂).symm.finiteDimensional
  have hT₀_cofg : T₀.range.CoFG := Module.Finite.of_submodule_quotient (LinearMap.ker p₂)
  have hP1_cofg : (P.prodMap (ContinuousLinearMap.id ℂ F)).range.CoFG := by
    have hrange_eq :
        T₀.range = (P.prodMap (ContinuousLinearMap.id ℂ F)).range.map
          (shear2 B : (E × F) →ₗ[ℂ] (E × F)) :=
      LinearMap.range_comp _ _
    let e_quot :
        ((E × F) ⧸ (P.prodMap (ContinuousLinearMap.id ℂ F)).range) ≃ₗ[ℂ]
          ((E × F) ⧸ T₀.range) :=
      Submodule.Quotient.equiv _ _ (shear2 B).toLinearEquiv hrange_eq.symm
    have : FiniteDimensional ℂ ((E × F) ⧸ T₀.range) := hT₀_cofg
    exact e_quot.symm.finiteDimensional
  have :
      FiniteDimensional ℂ ((E × F) ⧸ (P.prodMap (ContinuousLinearMap.id ℂ F)).range) :=
    hP1_cofg
  exact hPR (quotProdMapIdRightEquiv P (F := F)).symm.finiteDimensional

/-- If $P \in \Phi_l^-(E)$ and $Q \in \Phi_l^-(F)$, then
$\begin{bmatrix} P & B \\ 0 & Q \end{bmatrix} \in \Phi_l^-(E \times F)$. -/
theorem isLeftWeyl_upperTriangular2 {P : E →L[ℂ] E} {Q : F →L[ℂ] F} (B : F →L[ℂ] E)
    (hP : IsLeftWeyl P) (hQ : IsLeftWeyl Q) :
    IsLeftWeyl (upperTriangular2 P B Q) := by
  refine ⟨isLeftFredholm_upperTriangular2 B hP.1 hQ.1, ?_⟩
  by_cases hPR : P.range.CoFG
  · by_cases hQR : Q.range.CoFG
    · have hPfred : P.IsFredholm :=
        (isFredholm_iff_isLeftFredholm_and_isRightFredholm P).mpr
          ⟨hP.1, (isRightFredholm_iff P).mpr hPR⟩
      have hQfred : Q.IsFredholm :=
        (isFredholm_iff_isLeftFredholm_and_isRightFredholm Q).mpr
          ⟨hQ.1, (isRightFredholm_iff Q).mpr hQR⟩
      have h1 : (P.prodMap (ContinuousLinearMap.id ℂ F)).IsFredholm := by
        rw [isFredholm_iff_isLeftFredholm_and_isRightFredholm]
        refine ⟨isLeftFredholm_prodMap_id_right hP.1, ?_⟩
        rw [isRightFredholm_iff]
        have : FiniteDimensional ℂ (E ⧸ P.range) := hPR
        exact (quotProdMapIdRightEquiv P (F := F)).finiteDimensional
      have h2 : ((ContinuousLinearMap.id ℂ E).prodMap Q).IsFredholm := by
        rw [isFredholm_iff_isLeftFredholm_and_isRightFredholm]
        refine ⟨isLeftFredholm_id_prodMap_left hQ.1, ?_⟩
        rw [isRightFredholm_iff]
        have : FiniteDimensional ℂ (F ⧸ Q.range) := hQR
        exact (quotIdProdMapLeftEquiv Q (E := E)).finiteDimensional
      have hMfred : (upperTriangular2 P B Q).IsFredholm := by
        rw [upperTriangular2_eq_comp]
        exact h2.comp ((shear2 B).isFredholm.comp h1)
      have hidxP : P.index ≤ 0 := by
        have := (isLeftWeyl_iff_extendedIndex_le_zero P).mp hP |>.2
        rw [extendedIndex_of_isFredholm hPfred] at this
        exact_mod_cast this
      have hidxQ : Q.index ≤ 0 := by
        have := (isLeftWeyl_iff_extendedIndex_le_zero Q).mp hQ |>.2
        rw [extendedIndex_of_isFredholm hQfred] at this
        exact_mod_cast this
      have hidxM : (upperTriangular2 P B Q).index ≤ 0 := by
        let S2 : (E × F) →L[ℂ] (E × F) := ContinuousLinearEquiv.toContinuousLinearMap (shear2 B)
        have hS2 : S2.IsFredholm := (shear2 B).isFredholm
        have hcomp1 := h2.index_comp (hS2.comp h1)
        have hcomp2 := hS2.index_comp h1
        dsimp only [S2] at hcomp1 hcomp2
        rw [upperTriangular2_eq_comp, index_def, comp_assoc, hcomp1, hcomp2,
          ← index_def, ← index_def, ← index_def,
          prodMap_id_right_index, id_prodMap_left_index, (shear2 B).index_eq_zero]
        linarith
      have hM_leftWeyl : IsLeftWeyl (upperTriangular2 P B Q) := by
        rw [isLeftWeyl_iff_extendedIndex_le_zero]
        refine ⟨isLeftFredholm_upperTriangular2 B hP.1 hQ.1, ?_⟩
        rw [extendedIndex_of_isFredholm hMfred]
        exact_mod_cast hidxM
      exact hM_leftWeyl.2
    · rw [((upperTriangular2 P B Q).deficiency_eq_top_iff).mpr
        (not_cofg_range_upperTriangular2_of_not_cofg_snd B hQR)]
      exact le_top
  · rw [((upperTriangular2 P B Q).deficiency_eq_top_iff).mpr
      (not_cofg_range_upperTriangular2_of_not_cofg_fst B hQ.1 hPR)]
    exact le_top

/-- If $P \in \Phi_r^+(E)$ and $Q \in \Phi_r^+(F)$, then
$\begin{bmatrix} P & B \\ 0 & Q \end{bmatrix} \in \Phi_r^+(E \times F)$. -/
theorem isRightWeyl_upperTriangular2 {P : E →L[ℂ] E} {Q : F →L[ℂ] F} (B : F →L[ℂ] E)
    (hP : IsRightWeyl P) (hQ : IsRightWeyl Q) :
    IsRightWeyl (upperTriangular2 P B Q) := by
  rw [isRightWeyl_iff_isLeftWeyl_precomp]
  let e : StrongDual ℂ (E × F) ≃L[ℂ] (StrongDual ℂ F × StrongDual ℂ E) :=
    strongDualProdEquiv (E := E) (F := F)
  have hconj :
      (e : StrongDual ℂ (E × F) →L[ℂ] (StrongDual ℂ F × StrongDual ℂ E)).comp
          (precomp ℂ (upperTriangular2 P B Q)) =
        (upperTriangular2 (precomp ℂ Q : StrongDual ℂ F →L[ℂ] StrongDual ℂ F)
          (precomp ℂ B : StrongDual ℂ E →L[ℂ] StrongDual ℂ F)
          (precomp ℂ P : StrongDual ℂ E →L[ℂ] StrongDual ℂ E)).comp
          (e : StrongDual ℂ (E × F) →L[ℂ] (StrongDual ℂ F × StrongDual ℂ E)) :=
    strongDualProdEquiv_comp_precomp_upperTriangular2 P B Q
  set P' : StrongDual ℂ (E × F) →L[ℂ] StrongDual ℂ (E × F) :=
    precomp ℂ (upperTriangular2 P B Q)
  set Q' : (StrongDual ℂ F × StrongDual ℂ E) →L[ℂ] (StrongDual ℂ F × StrongDual ℂ E) :=
    upperTriangular2 (precomp ℂ Q : StrongDual ℂ F →L[ℂ] StrongDual ℂ F)
      (precomp ℂ B : StrongDual ℂ E →L[ℂ] StrongDual ℂ F)
      (precomp ℂ P : StrongDual ℂ E →L[ℂ] StrongDual ℂ E)
  have hQ'_leftWeyl : IsLeftWeyl Q' :=
    isLeftWeyl_upperTriangular2 _
      ((isRightWeyl_iff_isLeftWeyl_precomp Q).mp hQ)
      ((isRightWeyl_iff_isLeftWeyl_precomp P).mp hP)
  have hker_map : P'.ker.map (e : _ →ₗ[ℂ] _) = Q'.ker := by
    ext y
    simp only [Submodule.mem_map, LinearMap.mem_ker, coe_coe]
    refine ⟨?_, fun hy ↦ ⟨e.symm y, ?_, e.apply_symm_apply y⟩⟩
    · rintro ⟨x, hx, rfl⟩
      have h1 := DFunLike.congr_fun hconj x
      simp only [comp_apply, ContinuousLinearEquiv.coe_coe] at h1
      change Q' (e x) = 0
      rw [← h1, hx, map_zero]
    · apply e.injective
      have h1 := DFunLike.congr_fun hconj (e.symm y)
      simp only [comp_apply, ContinuousLinearEquiv.coe_coe, e.apply_symm_apply] at h1
      change e (P' (e.symm y)) = 0
      rw [h1, hy]
  have hrange_map : P'.range.map (e : _ →ₗ[ℂ] _) = Q'.range := by
    ext y
    simp only [Submodule.mem_map, LinearMap.mem_range, coe_coe]
    refine ⟨?_, fun ⟨z, hz⟩ ↦ ⟨P' (e.symm z), ⟨e.symm z, rfl⟩, ?_⟩⟩
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      refine ⟨e x, ?_⟩
      have h1 := DFunLike.congr_fun hconj x
      simpa [comp_apply] using h1.symm
    · have h1 := DFunLike.congr_fun hconj (e.symm z)
      simp only [comp_apply, ContinuousLinearEquiv.coe_coe, e.apply_symm_apply] at h1
      change e (P' (e.symm z)) = y
      rw [h1, hz]
  have hker_equiv : P'.ker ≃ₗ[ℂ] Q'.ker :=
    (e.toLinearEquiv.submoduleMap P'.ker).trans (LinearEquiv.ofEq _ _ hker_map)
  have hcoker_equiv :
      (StrongDual ℂ (E × F) ⧸ P'.range) ≃ₗ[ℂ]
        ((StrongDual ℂ F × StrongDual ℂ E) ⧸ Q'.range) :=
    Submodule.Quotient.equiv P'.range Q'.range e.toLinearEquiv hrange_map
  have hL_iff : IsLeftFredholm P' ↔ IsLeftFredholm Q' :=
    isLeftFredholm_iff_of_comp_eq e hconj
  have hnul_eq : P'.nullity = Q'.nullity := nullity_eq_of_ker_linearEquiv hker_equiv
  have hdef_eq : P'.deficiency = Q'.deficiency := deficiency_eq_of_coker_linearEquiv hcoker_equiv
  rw [isLeftWeyl_iff, hL_iff, hnul_eq, hdef_eq]
  exact hQ'_leftWeyl

/-- If $P \in \Phi(E)$ and $Q \in \Phi(F)$, then $\begin{bmatrix} P & B \\ 0 & Q \end{bmatrix}
\in \Phi(E \times F)$ and $\mathrm{ind}\begin{bmatrix} P & B \\ 0 & Q \end{bmatrix} =
\mathrm{ind}(P) + \mathrm{ind}(Q)$. -/
theorem isFredholm_upperTriangular2_and_index {P : E →L[ℂ] E} {Q : F →L[ℂ] F} (B : F →L[ℂ] E)
    (hP : P.IsFredholm) (hQ : Q.IsFredholm) :
    (upperTriangular2 P B Q).IsFredholm ∧
      (upperTriangular2 P B Q).index = P.index + Q.index := by
  have hPL : IsLeftFredholm P :=
    (isLeftFredholm_iff_isUpperSemiFredholm P).mpr hP.isUpperSemiFredholm
  have hQL : IsLeftFredholm Q :=
    (isLeftFredholm_iff_isUpperSemiFredholm Q).mpr hQ.isUpperSemiFredholm
  have hPR : IsRightFredholm P :=
    (isRightFredholm_iff_hasClosedFiniteCoker P).mpr hP.hasClosedFiniteCoker
  have hQR : IsRightFredholm Q :=
    (isRightFredholm_iff_hasClosedFiniteCoker Q).mpr hQ.hasClosedFiniteCoker
  have hMfred : (upperTriangular2 P B Q).IsFredholm :=
    (isFredholm_iff_isLeftFredholm_and_isRightFredholm _).mpr
      ⟨isLeftFredholm_upperTriangular2 B hPL hQL, isRightFredholm_upperTriangular2 B hPR hQR⟩
  refine ⟨hMfred, ?_⟩
  have h1 : (P.prodMap (ContinuousLinearMap.id ℂ F)).IsFredholm := by
    rw [isFredholm_iff_isLeftFredholm_and_isRightFredholm]
    refine ⟨isLeftFredholm_prodMap_id_right hPL, ?_⟩
    rw [isRightFredholm_iff]
    have : FiniteDimensional ℂ (E ⧸ P.range) := hP.finite_coker
    exact (quotProdMapIdRightEquiv P (F := F)).finiteDimensional
  have h2 : ((ContinuousLinearMap.id ℂ E).prodMap Q).IsFredholm := by
    rw [isFredholm_iff_isLeftFredholm_and_isRightFredholm]
    refine ⟨isLeftFredholm_id_prodMap_left hQL, ?_⟩
    rw [isRightFredholm_iff]
    have : FiniteDimensional ℂ (F ⧸ Q.range) := hQ.finite_coker
    exact (quotIdProdMapLeftEquiv Q (E := E)).finiteDimensional
  let S2 : (E × F) →L[ℂ] (E × F) := ContinuousLinearEquiv.toContinuousLinearMap (shear2 B)
  have hS2 : S2.IsFredholm := (shear2 B).isFredholm
  have hcomp1 := h2.index_comp (hS2.comp h1)
  have hcomp2 := hS2.index_comp h1
  dsimp only [S2] at hcomp1 hcomp2
  rw [upperTriangular2_eq_comp, index_def, comp_assoc, hcomp1, hcomp2,
    ← index_def, ← index_def, ← index_def,
    prodMap_id_right_index, id_prodMap_left_index, (shear2 B).index_eq_zero]
  abel

end BasicSpectralInclusions

end Papers.arxiv_2108_12310
