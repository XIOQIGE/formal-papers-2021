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

public import Papers.arxiv_2108_12310.BlockBuilders

/-!
# Perturbations of the Left, Right, and Essential Spectra of $T_n^d(A)$ (Section 3)

This module formalizes Theorems 3.1, 3.3, and 3.5 and Corollaries 3.2, 3.4, and 3.6 of
`arXiv:2108.12310` (Sarajlija, *"Intersections of various spectra of operator matrices"*),
characterizing the intersections over $A \in \mathcal{B}_n$ of the left essential spectrum
$\sigma_{le}(T_n^d(A))$, the right essential spectrum $\sigma_{re}(T_n^d(A))$, and the essential
spectrum $\sigma_e(T_n^d(A))$.

In the source manuscript (`arXiv:2108.12310`), the hypotheses on the diagonal entries $D_i$
(complements condition / relative regularity and subspace embeddings between $\ker D_k$ and
$X_j / \mathcal{R}(D_j)$) are stated unshifted at $\lambda = 0$ while the proofs apply them to the
shifted operators $D_i - \lambda I$ for arbitrary $\lambda \in \mathbb{C}$. Each theorem below makes
the shifted hypotheses $D_i - \mu I$ explicit for all $\mu \in \mathbb{C}$.

## Main declarations

- `Papers.arxiv_2108_12310.leftEssentialSpectrum_iInter_upperTriangularOp` (Theorem 3.1)
- `Papers.arxiv_2108_12310.leftEssentialSpectrum_iInter_upperTriangularOp_of_isRelativelyRegular`
  (Corollary 3.2)
- `Papers.arxiv_2108_12310.rightEssentialSpectrum_iInter_upperTriangularOp` (Theorem 3.3)
- `Papers.arxiv_2108_12310.rightEssentialSpectrum_iInter_upperTriangularOp_of_isRelativelyRegular`
  (Corollary 3.4)
- `Papers.arxiv_2108_12310.essentialSpectrum_iInter_upperTriangularOp` (Theorem 3.5)
- `Papers.arxiv_2108_12310.essentialSpectrum_iInter_upperTriangularOp_of_isRelativelyRegular`
  (Corollary 3.6)
-/

@[expose] public section

namespace Papers.arxiv_2108_12310

open ContinuousLinearMap

section Helpers

theorem isLeftFredholm_shiftOp_iff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (T : E →L[ℂ] E) (μ : ℂ) :
    IsLeftFredholm (shiftOp T μ) ↔ IsLeftFredholm (T - μ • 1) := by
  have hker : (shiftOp T μ).ker = (T - μ • 1).ker := by
    ext x
    simp only [LinearMap.mem_ker, coe_coe, shiftOp_apply, sub_apply, smul_apply]
    exact ⟨fun h ↦ by rw [← neg_eq_zero, neg_sub]; exact h,
      fun h ↦ by rw [← neg_eq_zero, neg_sub]; exact h⟩
  have hrange : (shiftOp T μ).range = (T - μ • 1).range := by
    ext y
    simp only [LinearMap.mem_range, coe_coe, shiftOp_apply, sub_apply, smul_apply]
    exact ⟨fun ⟨x, hx⟩ ↦ ⟨-x, by simp [map_neg, ← hx]; abel⟩,
      fun ⟨x, hx⟩ ↦ ⟨-x, by simp [map_neg, ← hx]; abel⟩⟩
  rw [isLeftFredholm_iff, isLeftFredholm_iff, hker, hrange]

theorem isRightFredholm_shiftOp_iff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (T : E →L[ℂ] E) (μ : ℂ) :
    IsRightFredholm (shiftOp T μ) ↔ IsRightFredholm (T - μ • 1) := by
  have hrange : (shiftOp T μ).range = (T - μ • 1).range := by
    ext y
    simp only [LinearMap.mem_range, coe_coe, shiftOp_apply, sub_apply, smul_apply]
    exact ⟨fun ⟨x, hx⟩ ↦ ⟨-x, by simp [map_neg, ← hx]; abel⟩,
      fun ⟨x, hx⟩ ↦ ⟨-x, by simp [map_neg, ← hx]; abel⟩⟩
  rw [isRightFredholm_iff, isRightFredholm_iff, hrange]

private lemma isFredholm_shiftOp_iff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (T : E →L[ℂ] E) (μ : ℂ) :
    (shiftOp T μ).IsFredholm ↔ (T - μ • 1).IsFredholm := by
  have heq : shiftOp T μ = -(T - μ • 1) := by
    ext x; simp [shiftOp_apply]
  rw [heq]
  exact ⟨fun h ↦ neg_neg (T - μ • 1) ▸ h.neg, fun h ↦ h.neg⟩

private lemma cofg_pi_of_forall_cofg
    {n : ℕ} {X : Fin n → Type*}
    [∀ i, AddCommGroup (X i)] [∀ i, Module ℂ (X i)]
    (S : ∀ i : Fin n, Submodule ℂ (X i))
    (hS : ∀ i : Fin n, (S i).CoFG) :
    (Submodule.pi Set.univ S).CoFG := by
  let qPi : (∀ i : Fin n, X i) →ₗ[ℂ] (∀ i : Fin n, X i ⧸ S i) :=
    LinearMap.pi fun i ↦ (S i).mkQ.comp (LinearMap.proj i)
  have hqPi_ker : LinearMap.ker qPi = Submodule.pi Set.univ S := by
    ext x; simp [qPi, LinearMap.mem_ker, Submodule.mem_pi, funext_iff]
  have hfin : FiniteDimensional ℂ ((∀ i : Fin n, X i) ⧸ LinearMap.ker qPi) :=
    FiniteDimensional.of_injective
      ((LinearMap.range qPi).subtype.comp (LinearMap.quotKerEquivRange qPi).toLinearMap)
      ((Submodule.subtype_injective _).comp (LinearMap.quotKerEquivRange qPi).injective)
  rw [← hqPi_ker]
  exact hfin

/-- If $T \in \mathcal{B}(X, Y)$ satisfies the complements condition, then its Banach transpose
$T' \in \mathcal{B}(Y', X')$ also satisfies the complements condition. -/
theorem satisfiesComplementsCond_precomp
    {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {T : E →L[ℂ] F} (hT : SatisfiesComplementsCond T) :
    SatisfiesComplementsCond (precomp ℂ T : StrongDual ℂ F →L[ℂ] StrongDual ℂ E) := by
  rw [← isRelativelyRegular_iff_satisfiesComplementsCond] at hT ⊢
  obtain ⟨T', hT'⟩ := hT
  refine ⟨(precomp ℂ T' : StrongDual ℂ E →L[ℂ] StrongDual ℂ F), ?_⟩
  ext f x
  have h1 : T (T' (T x)) = T x := DFunLike.congr_fun hT' x
  simp [h1]

/-- Constructive superdiagonal chain perturbation for right Fredholmness: if $D_i - \mu I$ has
finite-codimensional range for $k \le i$, all $D_i - \mu I$ satisfy the complements condition,
and $X_i / \mathcal{R}(D_i - \mu I) \preceq \ker(D_{i+1} - \mu I)$ for $i < k$, there exists
$A \in \mathcal{B}_n$ such that $T_n^d(A) - \mu I$ is right Fredholm. -/
theorem exists_isRightFredholm_chain
    {n : ℕ} {X : Fin n → Type*}
    [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℂ (X i)]
    (D : ∀ i : Fin n, X i →L[ℂ] X i) (μ : ℂ)
    (h_comp : ∀ i : Fin n, SatisfiesComplementsCond (D i - μ • 1))
    (k : Fin n)
    (h_coker_fin : ∀ i : Fin n, k ≤ i → (D i - μ • 1).range.CoFG)
    (G : ∀ (i : Fin n) (hi : i.1 + 1 < n),
      i < k → (D ⟨i.1 + 1, hi⟩ - μ • 1).ker →L[ℂ] (X i ⧸ (D i - μ • 1).range))
    (hG_right : ∀ (i : Fin n) (hi : i.1 + 1 < n) (hik : i < k), (G i hi hik).HasRightInverse) :
    ∃ A : UpperTriangularTuple X,
      IsRightFredholm (shiftOp (upperTriangularOp D A) μ) := by
  let P : ∀ i : Fin n, X i →L[ℂ] X i := fun i ↦ D i - μ • 1
  choose M hM using fun i : Fin n ↦ (h_comp i).1.exists_isTopCompl
  choose R' hR' using fun i : Fin n ↦ (h_comp i).2.2.exists_isTopCompl
  let qR : ∀ i : Fin n, R' i ≃L[ℂ] (X i ⧸ (P i).range) := fun i ↦
    have : IsClosed ((P i).range : Set (X i)) := (h_comp i).2.1
    ((P i).range.quotientEquivOfIsTopCompl (R' i) (hR' i)).symm
  let G' : ∀ (i : Fin n) (hi : i.1 + 1 < n), i < k → (P ⟨i.1 + 1, hi⟩).ker →L[ℂ] R' i :=
    fun i hi hik ↦ (qR i).symm.toContinuousLinearMap.comp (G i hi hik)
  have hG'_right : ∀ (i : Fin n) (hi : i.1 + 1 < n) (hik : i < k),
      (G' i hi hik).HasRightInverse := by
    intro i hi hik
    obtain ⟨R, hR⟩ := hG_right i hi hik
    refine ⟨R.comp (qR i).toContinuousLinearMap, fun r' ↦ ?_⟩
    apply (qR i).injective
    change qR i ((qR i).symm (G i hi hik (R (qR i r')))) = qR i r'
    rw [(qR i).apply_symm_apply, hR]
  let A : UpperTriangularTuple X := fun i j hij ↦
    if hj_succ : j.1 = i.1 + 1 then
      if hik : i < k then
        have hi : i.1 + 1 < n := hj_succ ▸ j.2
        have hj_eq : j = ⟨i.1 + 1, hi⟩ := Fin.ext hj_succ
        blockEntry (hM j) (hR' i) (hj_eq ▸ G' i hi hik)
      else 0
    else 0
  refine ⟨A, ?_⟩
  have hshift : shiftOp (upperTriangularOp D A) μ = -(upperTriangularOp P A) := by
    ext x i; simp [P, shiftOp_apply, upperTriangularOp_apply]; abel
  have hrange_eq : (shiftOp (upperTriangularOp D A) μ).range = (upperTriangularOp P A).range := by
    rw [hshift]; ext y; simp only [LinearMap.mem_range, coe_coe, neg_apply]
    exact ⟨fun ⟨x, hx⟩ ↦ ⟨-x, by simp [map_neg, hx]⟩,
      fun ⟨x, hx⟩ ↦ ⟨-x, by simp [map_neg, hx]⟩⟩
  rw [isRightFredholm_iff, hrange_eq]
  let S : ∀ i : Fin n, Submodule ℂ (X i) := fun i ↦ if i < k then ⊤ else (P i).range
  have hpi_le : Submodule.pi Set.univ S ≤ (upperTriangularOp P A).range := by
    intro y hy
    rw [Submodule.mem_pi] at hy
    have hy' : ∀ i : Fin n, y i ∈ S i := fun i ↦ hy i (Set.mem_univ i)
    have hsplit : ∀ i : Fin n, ∃ (p : X i) (r' : R' i),
        p ∈ (P i).range ∧ (i < k → p + (r' : X i) = y i) ∧ (¬ i < k → p = y i) := by
      intro i
      by_cases hik : i < k
      · have hdecomp := Submodule.projectionL_add_projectionL_eq_self (hR' i) (y i)
        refine ⟨((P i).range.projectionOntoL (R' i) (hR' i) (y i) : X i),
          (R' i).projectionOntoL (P i).range (hR' i).symm (y i),
          ((P i).range.projectionOntoL (R' i) (hR' i) (y i)).2,
          fun _ ↦ hdecomp, fun h ↦ absurd hik h⟩
      · have hyi : y i ∈ (P i).range := by simpa [S, ite_eq_right hik] using hy' i
        exact ⟨y i, 0, hyi, fun h ↦ absurd h hik, fun _ ↦ rfl⟩
    choose p r' hp h_lt h_ge using hsplit
    let k_coord : ∀ j : Fin n, (P j).ker := fun j ↦
      if hj0 : 0 < j.1 then
        let prev : Fin n := ⟨j.1 - 1, Nat.lt_trans (Nat.sub_lt hj0 Nat.one_pos) j.2⟩
        if hprev_k : prev < k then
          have hj_succ : prev.1 + 1 < n := (Nat.sub_add_cancel hj0).symm ▸ j.2
          have hj_eq : (⟨prev.1 + 1, hj_succ⟩ : Fin n) = j :=
            Fin.ext (Nat.sub_add_cancel hj0)
          hj_eq ▸ Classical.choose (hG'_right prev hj_succ hprev_k) (r' prev)
        else 0
      else 0
    have hp_mem : ∀ i : Fin n, ∃ x : X i, P i x = p i := fun i ↦ hp i
    let m_coord : ∀ i : Fin n, M i := fun i ↦
      (M i).projectionOntoL (P i).ker (hM i).symm (Classical.choose (hp_mem i))
    have hm_spec : ∀ i : Fin n, P i (m_coord i : X i) = p i := by
      intro i
      have hdecomp :=
        Submodule.projectionL_add_projectionL_eq_self (hM i).symm (Classical.choose (hp_mem i))
      have hker0 :
          P i ((P i).ker.projectionOntoL (M i) (hM i) (Classical.choose (hp_mem i)) : X i) = 0 :=
        ((P i).ker.projectionOntoL (M i) (hM i) (Classical.choose (hp_mem i))).2
      calc P i (m_coord i : X i)
          = P i (m_coord i : X i) +
              P i ((P i).ker.projectionOntoL (M i) (hM i)
                (Classical.choose (hp_mem i)) : X i) := by rw [hker0, add_zero]
        _ = P i (Classical.choose (hp_mem i)) := by
            rw [← map_add]
            change P i ((M i).projectionL (D i - μ • 1).ker (hM i).symm
              (Classical.choose (hp_mem i)) +
              (D i - μ • 1).ker.projectionL (M i) (hM i) (Classical.choose (hp_mem i))) = _
            rw [hdecomp]
        _ = p i := Classical.choose_spec (hp_mem i)
    have hproj_coord : ∀ j : Fin n,
        (D j - μ • 1).ker.projectionOntoL (M j) (hM j)
          ((k_coord j : X j) + (m_coord j : X j)) = k_coord j := by
      intro j
      change (P j).ker.projectionOntoL (M j) (hM j)
        ((k_coord j : X j) + (m_coord j : X j)) = k_coord j
      rw [map_add, Submodule.projectionOntoL_apply_left (hM j),
        Submodule.projectionOntoL_apply_right (hM j), add_zero]
    refine ⟨fun j ↦ (k_coord j : X j) + (m_coord j : X j), funext fun i ↦ ?_⟩
    have hk0 : P i (k_coord i : X i) = 0 := (k_coord i).2
    change (upperTriangularOp P A) (fun j ↦ (k_coord j : X j) + (m_coord j : X j)) i = y i
    rw [upperTriangularOp_apply, map_add, hk0, zero_add, hm_spec i]
    by_cases hik : i < k
    · have hi : i.1 + 1 < n := by have := k.2; have : i.1 < k.1 := hik; omega
      have hsum_single :
          (∑ j : Fin n, if h : i < j then
            A i j h ((k_coord j : X j) + (m_coord j : X j)) else 0) =
            A i ⟨i.1 + 1, hi⟩ (Fin.lt_def.mpr (Nat.lt_succ_self _))
              ((k_coord ⟨i.1 + 1, hi⟩ : X _) + (m_coord ⟨i.1 + 1, hi⟩ : X _)) := by
        rw [Finset.sum_eq_single ⟨i.1 + 1, hi⟩]
        · simp [Fin.lt_def]
        · intro j _ hjne
          split_ifs with hij
          · have hj_ne : j.1 ≠ i.1 + 1 := Fin.val_ne_of_ne hjne
            simp [A, dite_eq_right hj_ne]
          · rfl
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      rw [hsum_single]
      have hk_next : k_coord ⟨i.1 + 1, hi⟩ =
          Classical.choose (hG'_right i hi hik) (r' i) := by
        simp only [k_coord]
        have hprev_eq : (⟨(i.1 + 1) - 1,
            Nat.lt_trans (Nat.sub_lt (Nat.succ_pos i.1) Nat.one_pos) hi⟩ : Fin n) = i :=
          Fin.ext (Nat.add_sub_cancel i.1 1)
        generalize hprev : (⟨(i.1 + 1) - 1,
            Nat.lt_trans (Nat.sub_lt (Nat.succ_pos i.1) Nat.one_pos) hi⟩ : Fin n) = prev
            at hprev_eq ⊢
        subst hprev_eq
        simp [dite_eq_left hik]
      simp only [A, dite_true, dite_eq_left hik, blockEntry_apply, hproj_coord]
      rw [hk_next]
      have hright_spec :=
        Classical.choose_spec (hG'_right i hi hik) (r' i)
      rw [hright_spec, h_lt i hik]
    · have hsum0 :
          (∑ j : Fin n, if h : i < j then
            A i j h ((k_coord j : X j) + (m_coord j : X j)) else 0) = 0 := by
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        split_ifs with hij
        · by_cases hj_succ : j.1 = i.1 + 1
          · simp [A, dite_eq_left hj_succ, dite_eq_right hik]
          · simp [A, dite_eq_right hj_succ]
        · rfl
      rw [hsum0, add_zero, h_ge i hik]
  have hS_cofg : ∀ i : Fin n, (S i).CoFG := by
    intro i
    by_cases hik : i < k
    · have htop : S i = ⊤ := ite_eq_left hik
      have : Subsingleton (X i ⧸ S i) := Submodule.Quotient.subsingleton_iff.mpr htop
      infer_instance
    · have hbot : S i = (D i - μ • 1).range := ite_eq_right hik
      rw [hbot]
      exact h_coker_fin i (not_lt.mp hik)
  have hpi_cofg : (Submodule.pi Set.univ S).CoFG := cofg_pi_of_forall_cofg S hS_cofg
  let q : ((∀ i : Fin n, X i) ⧸ Submodule.pi Set.univ S) →ₗ[ℂ]
      ((∀ i : Fin n, X i) ⧸ (upperTriangularOp P A).range) :=
    Submodule.factor hpi_le
  exact Module.Finite.of_surjective q (Submodule.factor_surjective hpi_le)

/-- Unconditional lower bound (`⊇` direction) for Theorem 3.1:
$\sigma_{le}(D_0) \cup \bigcup_{k > 0} \{ \mu \in \sigma_{le}(D_k) : \forall s < k,
\beta(D_s - \mu I) < \infty \} \subseteq \bigcap_{A \in \mathcal{B}_n} \sigma_{le}(T_n^d(A))$. -/
theorem leftEssentialSpectrum_lowerBound_subset
    {n : ℕ} (hn : 0 < n) {X : Fin n → Type*}
    [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℂ (X i)] [∀ i, CompleteSpace (X i)]
    (D : ∀ i : Fin n, X i →L[ℂ] X i) :
    leftEssentialSpectrum (D ⟨0, hn⟩) ∪
      ⋃ (k : Fin n) (_ : 0 < k.1),
        { μ ∈ leftEssentialSpectrum (D k) |
          ∀ s : Fin n, s < k → (D s - μ • 1).range.CoFG } ⊆
      ⋂ A : UpperTriangularTuple X, leftEssentialSpectrum (upperTriangularOp D A) := by
  classical
  intro μ hμ
  simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_iInter] at hμ ⊢
  intro A
  rcases hμ with h0 | ⟨k, hk_pos, hk_le, hk_cofg⟩
  · exact leftEssentialSpectrum_fst_subset hn D A h0
  · let bad : Finset (Fin n) := Finset.univ.filter fun s ↦ μ ∈ leftEssentialSpectrum (D s)
    have hbad_ne : bad.Nonempty := ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk_le⟩⟩
    let s₀ : Fin n := bad.min' hbad_ne
    have hs₀_mem : s₀ ∈ bad := Finset.min'_mem bad hbad_ne
    have hs₀_le_k : s₀ ≤ k :=
      Finset.min'_le bad k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk_le⟩)
    have hs₀_in : μ ∈ leftEssentialSpectrum (D s₀) := (Finset.mem_filter.mp hs₀_mem).2
    by_cases hs₀_zero : s₀.1 = 0
    · have hs₀_eq : s₀ = ⟨0, hn⟩ := by ext; exact hs₀_zero
      rw [hs₀_eq] at hs₀_in
      exact leftEssentialSpectrum_fst_subset hn D A hs₀_in
    · have hs₀_cofg_lt : ∀ r : Fin n, r < s₀ → (D r - μ • 1).range.CoFG := fun r hrs₀ ↦
        hk_cofg r (lt_of_lt_of_le hrs₀ hs₀_le_k)
      by_cases hclosed : IsClosed ((D s₀ - μ • 1).range : Set (X s₀))
      · have h_ker_inf : ¬ FiniteDimensional ℂ (D s₀ - μ • 1).ker := by
          rw [mem_leftEssentialSpectrum_iff, isLeftFredholm_shiftOp_iff,
            isLeftFredholm_iff] at hs₀_in
          exact fun hfin ↦ hs₀_in ⟨hfin, hclosed⟩
        exact mem_leftEssentialSpectrum_upperTriangularOp_of_cofg_and_infinite_nullity
          D μ s₀ hs₀_cofg_lt h_ker_inf A
      · exact mem_leftEssentialSpectrum_upperTriangularOp_of_not_isClosed_range
          D μ s₀ hs₀_cofg_lt hclosed A

/-- Unconditional lower bound (`⊇` direction) for Theorem 3.3:
$\sigma_{re}(D_{n-1}) \cup \bigcup_{k < n-1} \{ \mu \in \sigma_{re}(D_k) : \forall s > k,
\alpha(D_s - \mu I) < \infty \} \subseteq \bigcap_{A \in \mathcal{B}_n} \sigma_{re}(T_n^d(A))$. -/
theorem rightEssentialSpectrum_lowerBound_subset
    {n : ℕ} (hn : 0 < n) {X : Fin n → Type*}
    [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℂ (X i)] [∀ i, CompleteSpace (X i)]
    (D : ∀ i : Fin n, X i →L[ℂ] X i)
    (h_comp : ∀ (i : Fin n) (μ : ℂ), SatisfiesComplementsCond (D i - μ • 1)) :
    rightEssentialSpectrum (D ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) ∪
      ⋃ (k : Fin n) (_ : k.1 + 1 < n),
        { μ ∈ rightEssentialSpectrum (D k) |
          ∀ s : Fin n, k < s → FiniteDimensional ℂ (D s - μ • 1).ker } ⊆
      ⋂ A : UpperTriangularTuple X, rightEssentialSpectrum (upperTriangularOp D A) := by
  intro μ hμ
  rw [Set.mem_iInter]
  intro A
  rw [rightEssentialSpectrum_upperTriangularOp_eq]
  let D' : ∀ i : Fin n, StrongDual ℂ (X (Fin.rev i)) →L[ℂ] StrongDual ℂ (X (Fin.rev i)) :=
    fun i ↦ (precomp ℂ (D (Fin.rev i)) :
      StrongDual ℂ (X (Fin.rev i)) →L[ℂ] StrongDual ℂ (X (Fin.rev i)))
  have hpre_shift : ∀ (j : Fin n),
      (precomp ℂ (D j - μ • 1) : StrongDual ℂ (X j) →L[ℂ] StrongDual ℂ (X j)) =
        (precomp ℂ (D j) : StrongDual ℂ (X j) →L[ℂ] StrongDual ℂ (X j)) - μ • 1 := by
    intro j; ext f x; simp
  refine Set.mem_iInter.mp (leftEssentialSpectrum_lowerBound_subset hn D' ?_)
    (dualUpperTriangularTuple A)
  simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq] at hμ ⊢
  rcases hμ with hlast | ⟨k, hk_lt, hk_re, hk_fin⟩
  · left
    have hrev0 : Fin.rev (⟨0, hn⟩ : Fin n) = ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := by
      ext; simp [Fin.rev]
    rw [mem_leftEssentialSpectrum_iff, isLeftFredholm_shiftOp_iff]
    dsimp only [D']
    rw [← hpre_shift, ← isRightFredholm_iff_isLeftFredholm_precomp, hrev0]
    rw [mem_rightEssentialSpectrum_iff, isRightFredholm_shiftOp_iff] at hlast
    exact hlast
  · right
    refine ⟨Fin.rev k, ?_, ?_, ?_⟩
    · simp [Fin.rev]; omega
    · rw [mem_leftEssentialSpectrum_iff, isLeftFredholm_shiftOp_iff]
      dsimp only [D']
      rw [← hpre_shift, Fin.rev_rev, ← isRightFredholm_iff_isLeftFredholm_precomp]
      rw [mem_rightEssentialSpectrum_iff, isRightFredholm_shiftOp_iff] at hk_re
      exact hk_re
    · intro s hsk
      have hrev_gt : k < Fin.rev s := by
        simpa [Fin.rev_rev] using Fin.rev_lt_rev.mpr hsk
      have hfin_s := hk_fin (Fin.rev s) hrev_gt
      have hclosed_s : IsClosed ((D (Fin.rev s) - μ • 1).range : Set (X (Fin.rev s))) :=
        (h_comp (Fin.rev s) μ).2.1
      dsimp only [D']
      rw [← hpre_shift, ← (precomp ℂ (D (Fin.rev s) - μ • 1)).deficiency_lt_top_iff,
        deficiency_precomp_eq_nullity _ hclosed_s, (D (Fin.rev s) - μ • 1).nullity_lt_top_iff]
      exact hfin_s

end Helpers

/-! ### 1. Left and Right Essential Spectrum Intersections
(Theorems 3.1 & 3.3, Corollaries 3.2 & 3.4) -/

section LeftAndRightEssential

/-- **Theorem 3.1**: Let $D_i \in \mathcal{B}(X_i)$ ($i = 0, \dots, n-1$)
be bounded operators on complex Banach spaces such that $D_i - \mu I$ satisfies the complements
condition for every $i$ and $\mu \in \mathbb{C}$, and
$\ker(D_k - \mu I) \preceq X_j / \mathcal{R}(D_j - \mu I)$ for all $j < k$ and $\mu \in \mathbb{C}$.
Then
$$\bigcap_{A \in \mathcal{B}_n} \sigma_{le}(T_n^d(A)) =
  \sigma_{le}(D_0) \cup \bigcup_{k=1}^{n-1}
  \left\{ \mu \in \sigma_{le}(D_k) : \sum_{s < k} \beta(D_s - \mu I) < \infty \right\}.$$ -/
theorem leftEssentialSpectrum_iInter_upperTriangularOp
    {n : ℕ} (hn : 0 < n) {X : Fin n → Type*}
    [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℂ (X i)] [∀ i, CompleteSpace (X i)]
    (D : ∀ i : Fin n, X i →L[ℂ] X i)
    (h_comp : ∀ (i : Fin n) (μ : ℂ), SatisfiesComplementsCond (D i - μ • 1))
    (h_emb : ∀ (j k : Fin n), j < k → ∀ μ : ℂ,
      IsEmbedded (D k - μ • 1).ker (X j ⧸ (D j - μ • 1).range)) :
    (⋂ A : UpperTriangularTuple X, leftEssentialSpectrum (upperTriangularOp D A)) =
      leftEssentialSpectrum (D ⟨0, hn⟩) ∪
        ⋃ (k : Fin n) (_ : 0 < k.1),
          { μ ∈ leftEssentialSpectrum (D k) |
            ∀ s : Fin n, s < k → (D s - μ • 1).range.CoFG } := by
  classical
  apply le_antisymm _ (leftEssentialSpectrum_lowerBound_subset hn D)
  intro μ h_all
  simp only [Set.mem_iInter, Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq] at h_all ⊢
  by_contra h_not
  push Not at h_not
  obtain ⟨h_not0, h_not_k⟩ := h_not
  let bad : Finset (Fin n) := Finset.univ.filter fun k ↦ ¬ IsLeftFredholm (D k - μ • 1)
  by_cases hbad : bad.Nonempty
  · let k₀ : Fin n := bad.min' hbad
    have hk₀_mem : k₀ ∈ bad := Finset.min'_mem bad hbad
    have hk₀_notL : ¬ IsLeftFredholm (D k₀ - μ • 1) := (Finset.mem_filter.mp hk₀_mem).2
    have hk₀_pos : 0 < k₀.1 := by
      by_contra h0
      have hk₀_eq : k₀ = ⟨0, hn⟩ := by ext; dsimp; omega
      rw [← hk₀_eq, mem_leftEssentialSpectrum_iff, not_not, isLeftFredholm_shiftOp_iff] at h_not0
      exact hk₀_notL h_not0
    have hk₀_le : μ ∈ leftEssentialSpectrum (D k₀) := by
      rw [mem_leftEssentialSpectrum_iff, isLeftFredholm_shiftOp_iff]; exact hk₀_notL
    obtain ⟨s₀, hs₀_lt, hs₀_ncofg⟩ : ∃ s : Fin n, s < k₀ ∧ ¬ (D s - μ • 1).range.CoFG :=
      h_not_k k₀ hk₀_pos hk₀_le
    have h_ker_fin : ∀ i : Fin n, i ≤ s₀ → FiniteDimensional ℂ (D i - μ • 1).ker := by
      intro i his₀
      have hik₀ : i < k₀ := lt_of_le_of_lt his₀ hs₀_lt
      have hi_not_bad : i ∉ bad := fun hmem ↦ not_lt.mpr (Finset.min'_le bad i hmem) hik₀
      have hiL : IsLeftFredholm (D i - μ • 1) := by
        by_contra hnL
        exact hi_not_bad (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hnL⟩)
      exact ((isLeftFredholm_iff _).mp hiL).1
    choose J hJ_left using fun (i : Fin n) (hi : i.1 + 1 < n) (_ : s₀ ≤ i) ↦
      isEmbedded_iff.mp (h_emb i ⟨i.1 + 1, hi⟩ (Fin.lt_def.mpr (Nat.lt_succ_self _)) μ)
    obtain ⟨A, hAL, -⟩ :=
      exists_isLeftFredholm_chain hn D μ (fun i ↦ h_comp i μ) s₀ h_ker_fin J hJ_left
    have hμA := h_all A
    rw [mem_leftEssentialSpectrum_iff] at hμA
    exact hμA hAL
  · rw [Finset.not_nonempty_iff_eq_empty] at hbad
    let lastIdx : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
    have h_ker_fin : ∀ i : Fin n, i ≤ lastIdx → FiniteDimensional ℂ (D i - μ • 1).ker := by
      intro i _
      have hi_not_bad : i ∉ bad := by simp [hbad]
      have hiL : IsLeftFredholm (D i - μ • 1) := by
        by_contra hnL
        exact hi_not_bad (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hnL⟩)
      exact ((isLeftFredholm_iff _).mp hiL).1
    choose J hJ_left using fun (i : Fin n) (hi : i.1 + 1 < n) (_ : lastIdx ≤ i) ↦
      isEmbedded_iff.mp (h_emb i ⟨i.1 + 1, hi⟩ (Fin.lt_def.mpr (Nat.lt_succ_self _)) μ)
    obtain ⟨A, hAL, -⟩ :=
      exists_isLeftFredholm_chain hn D μ (fun i ↦ h_comp i μ) lastIdx h_ker_fin J hJ_left
    have hμA := h_all A
    rw [mem_leftEssentialSpectrum_iff] at hμA
    exact hμA hAL

/-- **Corollary 3.2**: Specialization of Theorem 3.1 to relatively regular diagonal shifts
$D_i - \mu I$. -/
theorem leftEssentialSpectrum_iInter_upperTriangularOp_of_isRelativelyRegular
    {n : ℕ} (hn : 0 < n) {X : Fin n → Type*}
    [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℂ (X i)] [∀ i, CompleteSpace (X i)]
    (D : ∀ i : Fin n, X i →L[ℂ] X i)
    (h_reg : ∀ (i : Fin n) (μ : ℂ), IsRelativelyRegular (D i - μ • 1))
    (h_emb : ∀ (j k : Fin n), j < k → ∀ μ : ℂ,
      IsEmbedded (D k - μ • 1).ker (X j ⧸ (D j - μ • 1).range)) :
    (⋂ A : UpperTriangularTuple X, leftEssentialSpectrum (upperTriangularOp D A)) =
      leftEssentialSpectrum (D ⟨0, hn⟩) ∪
        ⋃ (k : Fin n) (_ : 0 < k.1),
          { μ ∈ leftEssentialSpectrum (D k) |
            ∀ s : Fin n, s < k → (D s - μ • 1).range.CoFG } :=
  leftEssentialSpectrum_iInter_upperTriangularOp hn D
    (fun i μ ↦ (isRelativelyRegular_iff_satisfiesComplementsCond _).mp (h_reg i μ)) h_emb

/-- **Theorem 3.3**: Dual characterization of
$\bigcap_{A \in \mathcal{B}_n} \sigma_{re}(T_n^d(A))$: under the complements condition on
$D_i - \mu I$ and $X_k / \mathcal{R}(D_k - \mu I) \preceq \ker(D_j - \mu I)$ for $k < j$,
$$\bigcap_{A \in \mathcal{B}_n} \sigma_{re}(T_n^d(A)) =
  \sigma_{re}(D_{n-1}) \cup \bigcup_{k=0}^{n-2}
  \left\{ \mu \in \sigma_{re}(D_k) : \sum_{s > k} \alpha(D_s - \mu I) < \infty \right\}.$$ -/
theorem rightEssentialSpectrum_iInter_upperTriangularOp
    {n : ℕ} (hn : 0 < n) {X : Fin n → Type*}
    [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℂ (X i)] [∀ i, CompleteSpace (X i)]
    (D : ∀ i : Fin n, X i →L[ℂ] X i)
    (h_comp : ∀ (i : Fin n) (μ : ℂ), SatisfiesComplementsCond (D i - μ • 1))
    (h_emb : ∀ (k j : Fin n), k < j → ∀ μ : ℂ,
      IsEmbedded (X k ⧸ (D k - μ • 1).range) (D j - μ • 1).ker) :
    (⋂ A : UpperTriangularTuple X, rightEssentialSpectrum (upperTriangularOp D A)) =
      rightEssentialSpectrum (D ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) ∪
        ⋃ (k : Fin n) (_ : k.1 + 1 < n),
          { μ ∈ rightEssentialSpectrum (D k) |
            ∀ s : Fin n, k < s → FiniteDimensional ℂ (D s - μ • 1).ker } := by
  classical
  ext μ
  simp only [Set.mem_iInter, Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq]
  refine ⟨fun h_all ↦ ?_, fun h_rhs A ↦ ?_⟩
  · by_contra h_not
    push Not at h_not
    obtain ⟨h_not_last, h_not_k⟩ := h_not
    let bad : Finset (Fin n) := Finset.univ.filter fun k ↦ ¬ IsRightFredholm (D k - μ • 1)
    by_cases hbad : bad.Nonempty
    · let k₀ : Fin n := bad.max' hbad
      have hk₀_mem : k₀ ∈ bad := Finset.max'_mem bad hbad
      have hk₀_notR : ¬ IsRightFredholm (D k₀ - μ • 1) := (Finset.mem_filter.mp hk₀_mem).2
      have hk₀_lt_last : k₀.1 + 1 < n := by
        by_contra hlast
        have hk₀_eq : k₀ = ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := by ext; dsimp; omega
        rw [← hk₀_eq, mem_rightEssentialSpectrum_iff, not_not,
          isRightFredholm_shiftOp_iff] at h_not_last
        exact hk₀_notR h_not_last
      have hk₀_re : μ ∈ rightEssentialSpectrum (D k₀) := by
        rw [mem_rightEssentialSpectrum_iff, isRightFredholm_shiftOp_iff]; exact hk₀_notR
      obtain ⟨s₀, hs₀_gt, hs₀_nfin⟩ :
          ∃ s : Fin n, k₀ < s ∧ ¬ FiniteDimensional ℂ (D s - μ • 1).ker :=
        h_not_k k₀ hk₀_lt_last hk₀_re
      have h_coker_fin : ∀ i : Fin n, s₀ ≤ i → (D i - μ • 1).range.CoFG := by
        intro i hs₀i
        have hk₀i : k₀ < i := lt_of_lt_of_le hs₀_gt hs₀i
        have hi_not_bad : i ∉ bad := fun hmem ↦ not_lt.mpr (Finset.le_max' bad i hmem) hk₀i
        have hiR : IsRightFredholm (D i - μ • 1) := by
          by_contra hnR
          exact hi_not_bad (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hnR⟩)
        exact (isRightFredholm_iff _).mp hiR
      choose G hG_right using fun (i : Fin n) (hi : i.1 + 1 < n) (_ : i < s₀) ↦
        isEmbedded_iff_exists_hasRightInverse.mp
          (h_emb i ⟨i.1 + 1, hi⟩ (Fin.lt_def.mpr (Nat.lt_succ_self _)) μ)
      obtain ⟨A, hAR⟩ :=
        exists_isRightFredholm_chain D μ (fun i ↦ h_comp i μ) s₀ h_coker_fin G hG_right
      have hμA := h_all A
      rw [mem_rightEssentialSpectrum_iff] at hμA
      exact hμA hAR
    · rw [Finset.not_nonempty_iff_eq_empty] at hbad
      let firstIdx : Fin n := ⟨0, hn⟩
      have h_coker_fin : ∀ i : Fin n, firstIdx ≤ i → (D i - μ • 1).range.CoFG := by
        intro i _
        have hi_not_bad : i ∉ bad := by simp [hbad]
        have hiR : IsRightFredholm (D i - μ • 1) := by
          by_contra hnR
          exact hi_not_bad (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hnR⟩)
        exact (isRightFredholm_iff _).mp hiR
      choose G hG_right using fun (i : Fin n) (hi : i.1 + 1 < n) (_ : i < firstIdx) ↦
        isEmbedded_iff_exists_hasRightInverse.mp
          (h_emb i ⟨i.1 + 1, hi⟩ (Fin.lt_def.mpr (Nat.lt_succ_self _)) μ)
      obtain ⟨A, hAR⟩ :=
        exists_isRightFredholm_chain D μ (fun i ↦ h_comp i μ) firstIdx h_coker_fin G hG_right
      have hμA := h_all A
      rw [mem_rightEssentialSpectrum_iff] at hμA
      exact hμA hAR
  · rw [rightEssentialSpectrum_upperTriangularOp_eq]
    let D' : ∀ i : Fin n, StrongDual ℂ (X (Fin.rev i)) →L[ℂ] StrongDual ℂ (X (Fin.rev i)) :=
      fun i ↦ (precomp ℂ (D (Fin.rev i)) :
        StrongDual ℂ (X (Fin.rev i)) →L[ℂ] StrongDual ℂ (X (Fin.rev i)))
    have hpre_shift : ∀ (j : Fin n),
        (precomp ℂ (D j - μ • 1) : StrongDual ℂ (X j) →L[ℂ] StrongDual ℂ (X j)) =
          (precomp ℂ (D j) : StrongDual ℂ (X j) →L[ℂ] StrongDual ℂ (X j)) - μ • 1 := by
      intro j; ext f x; simp
    refine Set.mem_iInter.mp (leftEssentialSpectrum_lowerBound_subset hn D' ?_)
      (dualUpperTriangularTuple A)
    simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq]
    rcases h_rhs with hlast | ⟨k, hk_lt, hk_re, hk_fin⟩
    · left
      have hrev0 : Fin.rev (⟨0, hn⟩ : Fin n) = ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := by
        ext; simp [Fin.rev]
      rw [mem_leftEssentialSpectrum_iff, isLeftFredholm_shiftOp_iff]
      dsimp only [D']
      rw [← hpre_shift, ← isRightFredholm_iff_isLeftFredholm_precomp, hrev0]
      rw [mem_rightEssentialSpectrum_iff, isRightFredholm_shiftOp_iff] at hlast
      exact hlast
    · right
      refine ⟨Fin.rev k, ?_, ?_, ?_⟩
      · simp [Fin.rev]; omega
      · rw [mem_leftEssentialSpectrum_iff, isLeftFredholm_shiftOp_iff]
        dsimp only [D']
        rw [← hpre_shift, Fin.rev_rev, ← isRightFredholm_iff_isLeftFredholm_precomp]
        rw [mem_rightEssentialSpectrum_iff, isRightFredholm_shiftOp_iff] at hk_re
        exact hk_re
      · intro s hsk
        have hrev_gt : k < Fin.rev s := by
          simpa [Fin.rev_rev] using Fin.rev_lt_rev.mpr hsk
        have hfin_s := hk_fin (Fin.rev s) hrev_gt
        have hclosed_s : IsClosed ((D (Fin.rev s) - μ • 1).range : Set (X (Fin.rev s))) :=
          (h_comp (Fin.rev s) μ).2.1
        dsimp only [D']
        rw [← hpre_shift, ← (precomp ℂ (D (Fin.rev s) - μ • 1)).deficiency_lt_top_iff,
          deficiency_precomp_eq_nullity _ hclosed_s, (D (Fin.rev s) - μ • 1).nullity_lt_top_iff]
        exact hfin_s

/-- **Corollary 3.4**: Specialization of Theorem 3.3 to relatively regular diagonal shifts
$D_i - \mu I$. -/
theorem rightEssentialSpectrum_iInter_upperTriangularOp_of_isRelativelyRegular
    {n : ℕ} (hn : 0 < n) {X : Fin n → Type*}
    [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℂ (X i)] [∀ i, CompleteSpace (X i)]
    (D : ∀ i : Fin n, X i →L[ℂ] X i)
    (h_reg : ∀ (i : Fin n) (μ : ℂ), IsRelativelyRegular (D i - μ • 1))
    (h_emb : ∀ (k j : Fin n), k < j → ∀ μ : ℂ,
      IsEmbedded (X k ⧸ (D k - μ • 1).range) (D j - μ • 1).ker) :
    (⋂ A : UpperTriangularTuple X, rightEssentialSpectrum (upperTriangularOp D A)) =
      rightEssentialSpectrum (D ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) ∪
        ⋃ (k : Fin n) (_ : k.1 + 1 < n),
          { μ ∈ rightEssentialSpectrum (D k) |
            ∀ s : Fin n, k < s → FiniteDimensional ℂ (D s - μ • 1).ker } :=
  rightEssentialSpectrum_iInter_upperTriangularOp hn D
    (fun i μ ↦ (isRelativelyRegular_iff_satisfiesComplementsCond _).mp (h_reg i μ)) h_emb

end LeftAndRightEssential

/-! ### 2. Essential Spectrum Intersections (Theorems 3.5 & 3.7, Corollaries 3.6 & 3.8) -/

section EssentialSpectrum

/-- **Theorem 3.5**: Let $D_i \in \mathcal{B}(X_i)$ ($i = 0, \dots, n-1$)
satisfy the complements condition for all $\mu \in \mathbb{C}$, and suppose
$\ker(D_k - \mu I) \preceq_s X_j / \mathcal{R}(D_j - \mu I)$ for all $j < k$ and
$\mu \in \mathbb{C}$. Then
$$\bigcap_{A \in \mathcal{B}_n} \sigma_e(T_n^d(A)) =
  \sigma_{le}(D_0) \cup \sigma_{re}(D_{n-1}) \cup
  \left(\bigcup_{0 < k < n-1} \Delta_k\right) \cup \Delta_{\mathrm{end}},$$
where $\Delta_k = \{ \mu \in \sigma_{le}(D_k) : \forall s < k, \beta(D_s - \mu I) < \infty \} \cup
\{ \mu \in \sigma_{re}(D_k) : \forall s > k, \alpha(D_s - \mu I) < \infty \}$. -/
theorem essentialSpectrum_iInter_upperTriangularOp
    {n : ℕ} (hn : 0 < n) {X : Fin n → Type*}
    [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℂ (X i)] [∀ i, CompleteSpace (X i)]
    (D : ∀ i : Fin n, X i →L[ℂ] X i)
    (h_comp : ∀ (i : Fin n) (μ : ℂ), SatisfiesComplementsCond (D i - μ • 1))
    (h_strong : ∀ (j k : Fin n), j < k → ∀ μ : ℂ,
      IsStronglyEmbedded (D k - μ • 1).ker (X j ⧸ (D j - μ • 1).range)) :
    (⋂ A : UpperTriangularTuple X,
        ContinuousLinearMap.essentialSpectrum ℂ (upperTriangularOp D A)) =
      leftEssentialSpectrum (D ⟨0, hn⟩) ∪
        rightEssentialSpectrum (D ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) ∪
        (⋃ (k : Fin n) (_ : 0 < k.1 ∧ k.1 + 1 < n),
          { μ ∈ leftEssentialSpectrum (D k) |
            ∀ s : Fin n, s < k → (D s - μ • 1).range.CoFG } ∪
          { μ ∈ rightEssentialSpectrum (D k) |
            ∀ s : Fin n, k < s → FiniteDimensional ℂ (D s - μ • 1).ker }) ∪
        ({ μ : ℂ | ¬ (D ⟨0, hn⟩ - μ • 1).range.CoFG ∧
            ∀ s : Fin n, ⟨0, hn⟩ < s → FiniteDimensional ℂ (D s - μ • 1).ker } ∪
         { μ : ℂ | ¬ FiniteDimensional ℂ (D ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ - μ • 1).ker ∧
            ∀ s : Fin n, s < ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ →
              (D s - μ • 1).range.CoFG }) := by
  classical
  ext μ
  simp only [Set.mem_iInter, Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq]
  refine ⟨fun h_all ↦ ?_, fun h_rhs A ↦ ?_⟩
  · by_contra h_not
    push Not at h_not
    obtain ⟨⟨⟨h_not_le0, h_not_ren⟩, h_not_mid⟩, ⟨h_not_end1, h_not_end2⟩⟩ := h_not
    let bad : Finset (Fin n) := Finset.univ.filter fun s ↦ ¬ (D s - μ • 1).IsFredholm
    by_cases hbad : bad.Nonempty
    · let l₀ : Fin n := bad.min' hbad
      let k₀ : Fin n := bad.max' hbad
      have hl₀_mem : l₀ ∈ bad := Finset.min'_mem bad hbad
      have hk₀_mem : k₀ ∈ bad := Finset.max'_mem bad hbad
      have hl₀_nfred : ¬ (D l₀ - μ • 1).IsFredholm := (Finset.mem_filter.mp hl₀_mem).2
      have hk₀_nfred : ¬ (D k₀ - μ • 1).IsFredholm := (Finset.mem_filter.mp hk₀_mem).2
      have h_fred_lt : ∀ i : Fin n, i < l₀ → (D i - μ • 1).IsFredholm := by
        intro i hil₀
        have hi_not : i ∉ bad := fun hmem ↦ not_lt.mpr (Finset.min'_le bad i hmem) hil₀
        by_contra hnf
        exact hi_not (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hnf⟩)
      have h_fred_gt : ∀ i : Fin n, k₀ < i → (D i - μ • 1).IsFredholm := by
        intro i hk₀i
        have hi_not : i ∉ bad := fun hmem ↦ not_lt.mpr (Finset.le_max' bad i hmem) hk₀i
        by_contra hnf
        exact hi_not (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hnf⟩)
      have h_cofg_lt : ∀ s : Fin n, s < l₀ → (D s - μ • 1).range.CoFG := fun s hsl₀ ↦
        (isRightFredholm_iff _).mp
          ((isRightFredholm_iff_hasClosedFiniteCoker _).mpr (h_fred_lt s hsl₀).hasClosedFiniteCoker)
      have h_ker_gt : ∀ s : Fin n, k₀ < s → FiniteDimensional ℂ (D s - μ • 1).ker := fun s hk₀s ↦
        (h_fred_gt s hk₀s).finite_ker
      have hl₀_left : IsLeftFredholm (D l₀ - μ • 1) := by
        by_cases hl₀_zero : l₀.1 = 0
        · have hl₀_eq : l₀ = ⟨0, hn⟩ := by ext; dsimp; omega
          rw [← hl₀_eq, mem_leftEssentialSpectrum_iff, not_not,
            isLeftFredholm_shiftOp_iff] at h_not_le0
          exact h_not_le0
        · by_cases hl₀_last : l₀.1 + 1 < n
          · have h_not_l := (h_not_mid l₀ ⟨Nat.pos_of_ne_zero hl₀_zero, hl₀_last⟩).1
            by_contra hnL
            have hle_l : μ ∈ leftEssentialSpectrum (D l₀) := by
              rw [mem_leftEssentialSpectrum_iff, isLeftFredholm_shiftOp_iff]; exact hnL
            obtain ⟨s, hsl, hncofg⟩ := h_not_l hle_l
            exact hncofg (h_cofg_lt s hsl)
          · have hl₀_eq : l₀ = ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := by ext; dsimp; omega
            by_contra hnL
            have hnker :
                ¬ FiniteDimensional ℂ (D ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ - μ • 1).ker := by
              rw [← hl₀_eq]
              exact fun hfin ↦ hnL ((isLeftFredholm_iff _).mpr ⟨hfin, (h_comp l₀ μ).2.1⟩)
            obtain ⟨s, hs, hncofg⟩ := h_not_end2 hnker
            exact hncofg (h_cofg_lt s (hl₀_eq ▸ hs))
      have hk₀_right : IsRightFredholm (D k₀ - μ • 1) := by
        by_cases hk₀_last : k₀.1 + 1 < n
        · by_cases hk₀_zero : k₀.1 = 0
          · have hk₀_eq : k₀ = ⟨0, hn⟩ := by ext; dsimp; omega
            by_contra hnR
            have hncofg : ¬ (D ⟨0, hn⟩ - μ • 1).range.CoFG := by
              rw [← hk₀_eq]; exact fun hcofg ↦ hnR ((isRightFredholm_iff _).mpr hcofg)
            obtain ⟨s, hs, hnker⟩ := h_not_end1 hncofg
            exact hnker (h_ker_gt s (hk₀_eq ▸ hs))
          · have h_not_k := (h_not_mid k₀ ⟨Nat.pos_of_ne_zero hk₀_zero, hk₀_last⟩).2
            by_contra hnR
            have hre_k : μ ∈ rightEssentialSpectrum (D k₀) := by
              rw [mem_rightEssentialSpectrum_iff, isRightFredholm_shiftOp_iff]; exact hnR
            obtain ⟨s, hsk, hnker⟩ := h_not_k hre_k
            exact hnker (h_ker_gt s hsk)
        · have hk₀_eq : k₀ = ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := by ext; dsimp; omega
          rw [← hk₀_eq, mem_rightEssentialSpectrum_iff, not_not,
            isRightFredholm_shiftOp_iff] at h_not_ren
          exact h_not_ren
      have hlk : l₀ < k₀ := by
        have hle : l₀ ≤ k₀ := Finset.min'_le bad k₀ hk₀_mem
        by_contra hnot_lt
        have heq : l₀ = k₀ := le_antisymm hle (not_lt.mp hnot_lt)
        rw [← heq] at hk₀_right
        exact hl₀_nfred ((isFredholm_iff_isLeftFredholm_and_isRightFredholm _).mpr
          ⟨hl₀_left, hk₀_right⟩)
      have h_ker_l : FiniteDimensional ℂ (D l₀ - μ • 1).ker :=
        ((isLeftFredholm_iff _).mp hl₀_left).1
      have h_coker_k : (D k₀ - μ • 1).range.CoFG := (isRightFredholm_iff _).mp hk₀_right
      choose J hJ_strong using
        fun (i : Fin n) (hi : i.1 + 1 < n) (_ : l₀ ≤ i) (_ : i.1 + 1 < k₀.1) ↦
          h_strong i ⟨i.1 + 1, hi⟩ (Fin.lt_def.mpr (Nat.lt_succ_self _)) μ
      choose J' hJ'_strong using fun (i : Fin n) (_ : l₀ ≤ i) (hik : i < k₀) ↦
        h_strong i k₀ hik μ
      obtain ⟨A, hA_fred⟩ := exists_isFredholm_chain_and_col hn D μ (fun i ↦ h_comp i μ)
        l₀ k₀ hlk h_fred_lt h_ker_l h_coker_k h_fred_gt J hJ_strong J' hJ'_strong
      have hμA := h_all A
      rw [mem_essentialSpectrum_iff, ← isFredholm_shiftOp_iff] at hμA
      exact hμA hA_fred
    · rw [Finset.not_nonempty_iff_eq_empty] at hbad
      have h_all_fred : ∀ s : Fin n, (D s - μ • 1).IsFredholm := by
        intro s
        have hs_not : s ∉ bad := by simp [hbad]
        by_contra hnf
        exact hs_not (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hnf⟩)
      let zeroTuple : UpperTriangularTuple X := fun _ _ _ ↦ 0
      have hshift_eq : shiftOp (upperTriangularOp D zeroTuple) μ =
          -(upperTriangularOp (fun s ↦ D s - μ • 1) zeroTuple) := by
        ext x i; simp [zeroTuple, shiftOp_apply, upperTriangularOp_apply]
      have h0_fred : (shiftOp (upperTriangularOp D zeroTuple) μ).IsFredholm := by
        rw [hshift_eq]
        exact (isFredholm_upperTriangularOp_and_index_eq_sum _ _ h_all_fred).1.neg
      have hμ0 := h_all zeroTuple
      rw [mem_essentialSpectrum_iff, ← isFredholm_shiftOp_iff] at hμ0
      exact hμ0 h0_fred
  · rw [essentialSpectrum_eq_leftEssentialSpectrum_union_rightEssentialSpectrum]
    rcases h_rhs with ((h0 | hlast) | ⟨k, ⟨hk_pos, hk_lt⟩, hk_le | hk_re⟩) | (hend1 | hend2)
    · exact Or.inl (leftEssentialSpectrum_fst_subset hn D A h0)
    · exact Or.inr (rightEssentialSpectrum_last_subset hn D A hlast)
    · left
      exact Set.mem_iInter.mp
        (leftEssentialSpectrum_lowerBound_subset hn D
          (Set.mem_union_right _ (Set.mem_iUnion₂.mpr ⟨k, hk_pos, hk_le⟩))) A
    · right
      exact Set.mem_iInter.mp
        (rightEssentialSpectrum_lowerBound_subset hn D h_comp
          (Set.mem_union_right _ (Set.mem_iUnion₂.mpr ⟨k, hk_lt, hk_re⟩))) A
    · right
      obtain ⟨hncofg0, hfin_gt⟩ := hend1
      have hre0 : μ ∈ rightEssentialSpectrum (D ⟨0, hn⟩) := by
        rw [mem_rightEssentialSpectrum_iff, isRightFredholm_shiftOp_iff, isRightFredholm_iff]
        exact hncofg0
      by_cases hn1 : n = 1
      · subst hn1
        exact rightEssentialSpectrum_last_subset hn D A hre0
      · have h0_lt : (⟨0, hn⟩ : Fin n).1 + 1 < n := by simp; omega
        exact Set.mem_iInter.mp
          (rightEssentialSpectrum_lowerBound_subset hn D h_comp
            (Set.mem_union_right _ (Set.mem_iUnion₂.mpr ⟨⟨0, hn⟩, h0_lt, ⟨hre0, hfin_gt⟩⟩))) A
    · left
      obtain ⟨hnker_last, hcofg_lt⟩ := hend2
      let lastIdx : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
      have hle_last : μ ∈ leftEssentialSpectrum (D lastIdx) := by
        rw [mem_leftEssentialSpectrum_iff, isLeftFredholm_shiftOp_iff, isLeftFredholm_iff]
        exact fun h ↦ hnker_last h.1
      by_cases hn1 : n = 1
      · subst hn1
        exact leftEssentialSpectrum_fst_subset hn D A hle_last
      · have hlast_pos : 0 < lastIdx.1 := by simp [lastIdx]; omega
        exact Set.mem_iInter.mp
          (leftEssentialSpectrum_lowerBound_subset hn D
            (Set.mem_union_right _
              (Set.mem_iUnion₂.mpr ⟨lastIdx, hlast_pos, ⟨hle_last, hcofg_lt⟩⟩))) A

/-- **Corollary 3.6**: Specialization of Theorem 3.5 to relatively regular diagonal shifts
$D_i - \mu I$. -/
theorem essentialSpectrum_iInter_upperTriangularOp_of_isRelativelyRegular
    {n : ℕ} (hn : 0 < n) {X : Fin n → Type*}
    [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℂ (X i)] [∀ i, CompleteSpace (X i)]
    (D : ∀ i : Fin n, X i →L[ℂ] X i)
    (h_reg : ∀ (i : Fin n) (μ : ℂ), IsRelativelyRegular (D i - μ • 1))
    (h_strong : ∀ (j k : Fin n), j < k → ∀ μ : ℂ,
      IsStronglyEmbedded (D k - μ • 1).ker (X j ⧸ (D j - μ • 1).range)) :
    (⋂ A : UpperTriangularTuple X,
        ContinuousLinearMap.essentialSpectrum ℂ (upperTriangularOp D A)) =
      leftEssentialSpectrum (D ⟨0, hn⟩) ∪
        rightEssentialSpectrum (D ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) ∪
        (⋃ (k : Fin n) (_ : 0 < k.1 ∧ k.1 + 1 < n),
          { μ ∈ leftEssentialSpectrum (D k) |
            ∀ s : Fin n, s < k → (D s - μ • 1).range.CoFG } ∪
          { μ ∈ rightEssentialSpectrum (D k) |
            ∀ s : Fin n, k < s → FiniteDimensional ℂ (D s - μ • 1).ker }) ∪
        ({ μ : ℂ | ¬ (D ⟨0, hn⟩ - μ • 1).range.CoFG ∧
            ∀ s : Fin n, ⟨0, hn⟩ < s → FiniteDimensional ℂ (D s - μ • 1).ker } ∪
         { μ : ℂ | ¬ FiniteDimensional ℂ (D ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ - μ • 1).ker ∧
            ∀ s : Fin n, s < ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ →
              (D s - μ • 1).range.CoFG }) :=
  essentialSpectrum_iInter_upperTriangularOp hn D
    (fun i μ ↦ (isRelativelyRegular_iff_satisfiesComplementsCond _).mp (h_reg i μ)) h_strong

end EssentialSpectrum

end Papers.arxiv_2108_12310
