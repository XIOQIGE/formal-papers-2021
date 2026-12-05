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

public import Papers.arxiv_2108_12310.InductiveSpectral
public import Papers.arxiv_2108_12310.BlockLowerBounds

/-!
# Constructive Off-Diagonal Perturbation Builders for $T_n^d(A)$

This module constructs explicit off-diagonal perturbations $A \in \mathcal{B}_n$ (`blockEntry`,
`exists_isLeftFredholm_chain`, and `exists_isFredholm_chain_and_col`) establishing the `⊆`
inclusions in Theorems 3.1, 3.5, 3.7, 4.1, and 4.3 of `arXiv:2108.12310`.
-/

@[expose] public section

namespace Papers.arxiv_2108_12310

open ContinuousLinearMap Filter Module Submodule Topology

/-! ### 2. Constructive Off-Diagonal Perturbation Builders -/

section ConstructiveBuilders

/-- Given complemented decompositions $X_j = \ker P_j \oplus M_j$ and
$X_i = \mathcal{R}(P_i) \oplus R'_i$ and a bounded operator $K : \ker P_j \to_L[\mathbb{C}] R'_i$,
constructs the off-diagonal block operator $X_j \to_L[\mathbb{C}] X_i$ projecting onto $\ker P_j$
along $M_j$ and mapping into $R'_i$ via $K$. -/
noncomputable def blockEntry {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {P_j : E →L[ℂ] E} {P_i : F →L[ℂ] F}
    {M_j : Submodule ℂ E} (hM_j : P_j.ker.IsTopCompl M_j)
    {R'_i : Submodule ℂ F} (_hR'_i : P_i.range.IsTopCompl R'_i)
    (K : P_j.ker →L[ℂ] R'_i) : E →L[ℂ] F :=
  R'_i.subtypeL.comp (K.comp (P_j.ker.projectionOntoL M_j hM_j))

@[simp] theorem blockEntry_apply {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {P_j : E →L[ℂ] E} {P_i : F →L[ℂ] F}
    {M_j : Submodule ℂ E} (hM_j : P_j.ker.IsTopCompl M_j)
    {R'_i : Submodule ℂ F} (_hR'_i : P_i.range.IsTopCompl R'_i)
    (K : P_j.ker →L[ℂ] R'_i) (x : E) :
    blockEntry hM_j _hR'_i K x = (K (P_j.ker.projectionOntoL M_j hM_j x) : F) := rfl

theorem blockEntry_mem_compl {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {P_j : E →L[ℂ] E} {P_i : F →L[ℂ] F}
    {M_j : Submodule ℂ E} (hM_j : P_j.ker.IsTopCompl M_j)
    {R'_i : Submodule ℂ F} (_hR'_i : P_i.range.IsTopCompl R'_i)
    (K : P_j.ker →L[ℂ] R'_i) (x : E) :
    blockEntry hM_j _hR'_i K x ∈ R'_i :=
  (K (P_j.ker.projectionOntoL M_j hM_j x)).2

theorem blockEntry_of_mem_ker {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {P_j : E →L[ℂ] E} {P_i : F →L[ℂ] F}
    {M_j : Submodule ℂ E} (hM_j : P_j.ker.IsTopCompl M_j)
    {R'_i : Submodule ℂ F} (_hR'_i : P_i.range.IsTopCompl R'_i)
    (K : P_j.ker →L[ℂ] R'_i) (u : P_j.ker) :
    blockEntry hM_j _hR'_i K (u : E) = (K u : F) := by
  simp [blockEntry, Submodule.projectionOntoL_apply_left hM_j u]

private lemma eq_zero_of_add_mem_of_isCompl {F : Type*}
    [AddCommGroup F] [Module ℂ F] {R R' : Submodule ℂ F}
    (h : IsCompl R R') {r r' : F} (hr : r ∈ R) (hr' : r' ∈ R') (hsum : r + r' = 0) :
    r = 0 ∧ r' = 0 := by
  have hr_eq : r = -r' := eq_neg_of_add_eq_zero_left hsum
  have hmem : r ∈ R ⊓ R' := ⟨hr, hr_eq ▸ R'.neg_mem hr'⟩
  rw [h.inf_eq_bot, Submodule.mem_bot] at hmem
  exact ⟨hmem, neg_eq_zero.mp (hr_eq ▸ hmem)⟩

private lemma isClosed_sup_of_closedComplemented_in_compl {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {R R' : Submodule ℂ F} (hR : R.IsTopCompl R')
    (W : Submodule ℂ R') (hW : W.ClosedComplemented) :
    IsClosed (((R ⊔ W.map R'.subtype : Submodule ℂ F)) : Set F) := by
  obtain ⟨pW, hpW⟩ := hW
  let pR' : F →L[ℂ] R' := R'.projectionOntoL R hR.symm
  have hset : (((R ⊔ W.map R'.subtype : Submodule ℂ F)) : Set F) =
      { y : F | (pW (pR' y) : R') = pR' y } := by
    ext y
    simp only [SetLike.mem_coe, Set.mem_ofPred_eq]
    refine ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩
    · obtain ⟨r, hr, w0, ⟨w, hw, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hy
      have hpR'_eq : pR' (r + (w : F)) = w := by
        simp only [pR', map_add, Submodule.projectionOntoL_apply_right hR.symm ⟨r, hr⟩,
          zero_add, Submodule.projectionOntoL_apply_left hR.symm w]
      simp only [Submodule.coe_subtype, hpR'_eq]
      exact congrArg Subtype.val (hpW ⟨w, hw⟩)
    · have hy_decomp := Submodule.projectionL_add_projectionL_eq_self hR y
      have hpR'_mem : pR' y ∈ W := by
        rw [← hy]
        exact (pW (pR' y)).2
      rw [← hy_decomp]
      exact Submodule.add_mem_sup (R.projectionOntoL R' hR y).2 ⟨pR' y, hpR'_mem, rfl⟩
  rw [hset]
  exact isClosed_eq (continuous_subtype_val.comp (pW.continuous.comp pR'.continuous)) pR'.continuous

private lemma cofg_sup_of_cofg_in_compl {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {R R' : Submodule ℂ F} (hR : R.IsTopCompl R')
    (W : Submodule ℂ R') (hW : W.CoFG) :
    (R ⊔ W.map R'.subtype : Submodule ℂ F).CoFG := by
  have : FiniteDimensional ℂ (R' ⧸ W) := hW
  obtain ⟨U, hU⟩ := W.exists_isCompl
  have hU_fin : FiniteDimensional ℂ U := (W.quotientEquivOfIsCompl U hU).finiteDimensional
  let q : U →ₗ[ℂ] (F ⧸ (R ⊔ W.map R'.subtype)) :=
    (R ⊔ W.map R'.subtype).mkQ.comp (R'.subtype.comp U.subtype)
  have hq_surj : Function.Surjective q := by
    intro z
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    have hy := Submodule.projectionL_add_projectionL_eq_self hR y
    let r' : R' := R'.projectionOntoL R hR.symm y
    let u₀ : U := (W.quotientEquivOfIsCompl U hU) (W.mkQ r')
    have hu₀_mk : W.mkQ (u₀ : R') = W.mkQ r' :=
      (W.quotientEquivOfIsCompl U hU).symm_apply_apply (W.mkQ r')
    have hw_mem : r' - (u₀ : R') ∈ W := by
      rw [← Submodule.Quotient.eq]
      exact hu₀_mk.symm
    refine ⟨u₀, ?_⟩
    simp only [q, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
    change ((u₀ : R') : F) - y ∈ R ⊔ Submodule.map R'.subtype W
    have hdiff : ((u₀ : R') : F) - y =
        -(R.projectionL R' hR y) + ((-(r' - (u₀ : R')) : R') : F) := by
      conv_lhs => rw [← hy]
      rw [Submodule.coe_neg, Submodule.coe_sub]
      change ((u₀ : R') : F) - ((R.projectionL R' hR y) + (r' : F)) =
        -(R.projectionL R' hR y) + (-((r' : F) - ((u₀ : R') : F)))
      abel
    rw [hdiff]
    refine Submodule.add_mem_sup (R.neg_mem (R.projectionOntoL R' hR y).2)
      (Submodule.mem_map.mpr
        ⟨-(r' - (u₀ : R')), W.neg_mem hw_mem, Submodule.subtype_apply _⟩)
  exact Module.Finite.of_surjective q hq_surj

private noncomputable def castKer
    {n : ℕ} {X : Fin n → Type*}
    [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℂ (X i)]
    (P : ∀ i : Fin n, X i →L[ℂ] X i) {j j' : Fin n} (h : j = j') :
    (P j).ker ≃ₗ[ℂ] (P j').ker := by
  subst h
  exact LinearEquiv.refl ℂ _

private lemma blockEntry_castKer
    {n : ℕ} {X : Fin n → Type*}
    [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℂ (X i)]
    (P : ∀ i : Fin n, X i →L[ℂ] X i)
    (M : ∀ i : Fin n, Submodule ℂ (X i))
    (R' : ∀ i : Fin n, Submodule ℂ (X i))
    (hM : ∀ i : Fin n, (P i).ker.IsTopCompl (M i))
    (hR' : ∀ i : Fin n, (P i).range.IsTopCompl (R' i))
    {i j j' : Fin n} (h : j = j')
    (K : (P j').ker →L[ℂ] R' i) (u : (P j).ker) :
    blockEntry (hM j) (hR' i) (h ▸ K) (u : X j) = (K (castKer P h u) : X i) := by
  subst h
  exact blockEntry_of_mem_ker (hM j) (hR' i) K u

/-- Constructive superdiagonal chain perturbation for Theorems 3.1, 4.1, and 4.3:
given a cutoff `k : Fin n` such that `D i - μ • 1` has finite-dimensional kernel for `i ≤ k`,
all `D i - μ • 1` satisfy `SatisfiesComplementsCond`, and for every `i` with `k ≤ i` and
`i.1 + 1 < n` we are given a left-invertible operator
`J i : (D (i + 1) - μ • 1).ker →L[ℂ] (X i ⧸ (D i - μ • 1).range)`, there exists
`A : UpperTriangularTuple X` such that `shiftOp (upperTriangularOp D A) μ` is left Fredholm
(and moreover has infinite deficiency if either some `J i` has infinite-codimensional range or
`D (Fin.last _) - μ • 1` has infinite deficiency). -/
theorem exists_isLeftFredholm_chain
    {n : ℕ} (hn : 0 < n) {X : Fin n → Type*}
    [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℂ (X i)]
    (D : ∀ i : Fin n, X i →L[ℂ] X i) (μ : ℂ)
    (h_comp : ∀ i : Fin n, SatisfiesComplementsCond (D i - μ • 1))
    (k : Fin n)
    (h_ker_fin : ∀ i : Fin n, i ≤ k → FiniteDimensional ℂ (D i - μ • 1).ker)
    (J : ∀ (i : Fin n) (hi : i.1 + 1 < n),
      k ≤ i → (D ⟨i.1 + 1, hi⟩ - μ • 1).ker →L[ℂ] (X i ⧸ (D i - μ • 1).range))
    (hJ_left : ∀ (i : Fin n) (hi : i.1 + 1 < n) (hki : k ≤ i), (J i hi hki).HasLeftInverse) :
    ∃ A : UpperTriangularTuple X,
      IsLeftFredholm (shiftOp (upperTriangularOp D A) μ) ∧
      (((∃ (i : Fin n) (hi : i.1 + 1 < n) (hki : k ≤ i), ¬ (J i hi hki).range.CoFG) ∨
        ¬ (D ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ - μ • 1).range.CoFG) →
        ¬ (shiftOp (upperTriangularOp D A) μ).range.CoFG) := by
  let P : ∀ i : Fin n, X i →L[ℂ] X i := fun i ↦ D i - μ • 1
  choose M hM using fun i : Fin n ↦ (h_comp i).1.exists_isTopCompl
  choose R' hR' using fun i : Fin n ↦ (h_comp i).2.2.exists_isTopCompl
  let qR : ∀ i : Fin n, R' i ≃L[ℂ] (X i ⧸ (P i).range) := fun i ↦
    have : IsClosed ((P i).range : Set (X i)) := (h_comp i).2.1
    ((P i).range.quotientEquivOfIsTopCompl (R' i) (hR' i)).symm
  let J' : ∀ (i : Fin n) (hi : i.1 + 1 < n), k ≤ i → (P ⟨i.1 + 1, hi⟩).ker →L[ℂ] R' i :=
    fun i hi hki ↦ (qR i).symm.toContinuousLinearMap.comp (J i hi hki)
  have hJ'_left : ∀ (i : Fin n) (hi : i.1 + 1 < n) (hki : k ≤ i), (J' i hi hki).HasLeftInverse := by
    intro i hi hki
    obtain ⟨L, hL⟩ := hJ_left i hi hki
    refine ⟨L.comp (qR i).toContinuousLinearMap, fun u ↦ ?_⟩
    change L (qR i ((qR i).symm (J i hi hki u))) = u
    rw [(qR i).apply_symm_apply, hL]
  let A : UpperTriangularTuple X := fun i j hij ↦
    if hj_succ : j.1 = i.1 + 1 then
      if hki : k ≤ i then
        have hi : i.1 + 1 < n := hj_succ ▸ j.2
        have hj_eq : j = ⟨i.1 + 1, hi⟩ := Fin.ext hj_succ
        blockEntry (hM j) (hR' i) (hj_eq ▸ J' i hi hki)
      else 0
    else 0
  refine ⟨A, ?_, ?_⟩
  · have hshift : shiftOp (upperTriangularOp D A) μ = -(upperTriangularOp P A) := by
      ext x i; simp [P, shiftOp_apply, upperTriangularOp_apply]; abel
    have hker_eq : (shiftOp (upperTriangularOp D A) μ).ker = (upperTriangularOp P A).ker := by
      rw [hshift]; ext x; simp
    have hrange_eq : (shiftOp (upperTriangularOp D A) μ).range = (upperTriangularOp P A).range := by
      rw [hshift]; ext y; simp only [LinearMap.mem_range, coe_coe, neg_apply]
      exact ⟨fun ⟨x, hx⟩ ↦ ⟨-x, by simp [map_neg, hx]⟩,
        fun ⟨x, hx⟩ ↦ ⟨-x, by simp [map_neg, hx]⟩⟩
    rw [isLeftFredholm_iff, hker_eq, hrange_eq]
    have hA_mem_R' : ∀ (i : Fin n) (x : ∀ j : Fin n, X j),
        (∑ j : Fin n, if h : i < j then A i j h (x j) else 0) ∈ R' i := by
      intro i x
      refine Submodule.sum_mem (R' i) fun j _ ↦ ?_
      split_ifs with hij
      · simp only [A]
        split_ifs with hj_succ hki
        · exact blockEntry_mem_compl _ _ _ _
        · exact (R' i).zero_mem
        · exact (R' i).zero_mem
      · exact (R' i).zero_mem
    have hker_vanish : ∀ (x : (upperTriangularOp P A).ker) (r : ℕ) (hr : r < n),
        k.1 < n - 1 - r → x.1 ⟨n - 1 - r, by omega⟩ = 0 := by
      intro x r
      induction r with
      | zero =>
        intro _ hgt
        let last : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
        suffices hlast0 : x.1 last = 0 by
          have heq : (⟨n - 1 - 0, by omega⟩ : Fin n) = last := by ext; simp [last]
          rw [heq]; exact hlast0
        have hx0 : upperTriangularOp P A x.1 last = 0 := congrFun x.2 last
        simp only [upperTriangularOp_apply] at hx0
        have hsum0 : (∑ j : Fin n, if h : last < j then A last j h (x.1 j) else 0) = 0 := by
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          split_ifs with hlt
          · exfalso; have := hlt; simp [last, Fin.lt_def] at this; omega
          · rfl
        rw [hsum0, add_zero] at hx0
        have hmem_ker : x.1 last ∈ (P last).ker := hx0
        let i₀ : Fin n := ⟨n - 1 - 1, by omega⟩
        have hx_i₀ : upperTriangularOp P A x.1 i₀ = 0 := congrFun x.2 i₀
        simp only [upperTriangularOp_apply] at hx_i₀
        obtain ⟨_, hR'_0⟩ := eq_zero_of_add_mem_of_isCompl (hR' i₀).isCompl
          ⟨x.1 i₀, rfl⟩ (hA_mem_R' i₀ x.1) hx_i₀
        have hi₀_lt : i₀ < last := by simp [i₀, last, Fin.lt_def]; omega
        have hsum_single :
            (∑ j : Fin n, if h : i₀ < j then A i₀ j h (x.1 j) else 0) =
              A i₀ last hi₀_lt (x.1 last) := by
          rw [Finset.sum_eq_single last]
          · simp [hi₀_lt]
          · intro j _ hjne
            split_ifs with hij
            · exfalso
              have : j.1 < n := j.2
              have : i₀.1 < j.1 := hij
              have : j.1 ≠ last.1 := Fin.val_ne_of_ne hjne
              simp [i₀, last] at *; omega
            · rfl
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        rw [hsum_single] at hR'_0
        have hki₀ : k ≤ i₀ := by simp [i₀, Fin.le_def]; omega
        have hsucc : last.1 = i₀.1 + 1 := by simp [i₀, last]; omega
        have hj_eq : last = ⟨i₀.1 + 1, by simp [i₀]; omega⟩ := Fin.ext hsucc
        simp only [A, dite_eq_left hsucc, dite_eq_left hki₀] at hR'_0
        rw [blockEntry_castKer P M R' hM hR' hj_eq
          (J' i₀ (by simp [i₀]; omega) hki₀) ⟨x.1 last, hmem_ker⟩] at hR'_0
        have hJ0 : J' i₀ (by simp [i₀]; omega) hki₀
            (castKer P hj_eq ⟨x.1 last, hmem_ker⟩) =
            J' i₀ (by simp [i₀]; omega) hki₀ 0 := by
          rw [map_zero]; exact Subtype.ext hR'_0
        have hu0 : castKer P hj_eq ⟨x.1 last, hmem_ker⟩ = 0 :=
          (hJ'_left i₀ (by simp [i₀]; omega) hki₀).injective hJ0
        have hsub0 : (⟨x.1 last, hmem_ker⟩ : (P last).ker) = 0 :=
          (castKer P hj_eq).injective (hu0.trans (map_zero _).symm)
        exact congrArg Subtype.val hsub0
      | succ r ih =>
        intro hr hgt
        have hprev : x.1 ⟨n - 1 - r, by omega⟩ = 0 := ih (by omega) (by omega)
        let idx : Fin n := ⟨n - 1 - (r + 1), by omega⟩
        have hx0 : upperTriangularOp P A x.1 idx = 0 := congrFun x.2 idx
        simp only [upperTriangularOp_apply] at hx0
        obtain ⟨hP0, _⟩ := eq_zero_of_add_mem_of_isCompl (hR' idx).isCompl
          ⟨x.1 idx, rfl⟩ (hA_mem_R' idx x.1) hx0
        have hmem_ker : x.1 idx ∈ (P idx).ker := hP0
        let i₀ : Fin n := ⟨n - 1 - (r + 2), by omega⟩
        have hx_i₀ : upperTriangularOp P A x.1 i₀ = 0 := congrFun x.2 i₀
        simp only [upperTriangularOp_apply] at hx_i₀
        obtain ⟨_, hR'_0⟩ := eq_zero_of_add_mem_of_isCompl (hR' i₀).isCompl
          ⟨x.1 i₀, rfl⟩ (hA_mem_R' i₀ x.1) hx_i₀
        have hi₀_lt : i₀ < idx := by simp [i₀, idx, Fin.lt_def]; omega
        have hsum_single :
            (∑ j : Fin n, if h : i₀ < j then A i₀ j h (x.1 j) else 0) =
              A i₀ idx hi₀_lt (x.1 idx) := by
          rw [Finset.sum_eq_single idx]
          · simp [hi₀_lt]
          · intro j _ hjne
            split_ifs with hij
            · by_cases hj_next : j.1 = i₀.1 + 1
              · exfalso; apply hjne; ext; simp [idx, i₀] at hj_next ⊢; omega
              · simp [A, dite_eq_right hj_next]
            · rfl
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        rw [hsum_single] at hR'_0
        have hki₀ : k ≤ i₀ := by simp [i₀, Fin.le_def]; omega
        have hsucc : idx.1 = i₀.1 + 1 := by simp [idx, i₀]; omega
        have hj_eq : idx = ⟨i₀.1 + 1, by simp [i₀]; omega⟩ := Fin.ext hsucc
        simp only [A, dite_eq_left hsucc, dite_eq_left hki₀] at hR'_0
        rw [blockEntry_castKer P M R' hM hR' hj_eq
          (J' i₀ (by simp [i₀]; omega) hki₀) ⟨x.1 idx, hmem_ker⟩] at hR'_0
        have hJ0 : J' i₀ (by simp [i₀]; omega) hki₀
            (castKer P hj_eq ⟨x.1 idx, hmem_ker⟩) =
            J' i₀ (by simp [i₀]; omega) hki₀ 0 := by
          rw [map_zero]; exact Subtype.ext hR'_0
        have hu0 : castKer P hj_eq ⟨x.1 idx, hmem_ker⟩ = 0 :=
          (hJ'_left i₀ (by simp [i₀]; omega) hki₀).injective hJ0
        have hsub0 : (⟨x.1 idx, hmem_ker⟩ : (P idx).ker) = 0 :=
          (castKer P hj_eq).injective (hu0.trans (map_zero _).symm)
        exact congrArg Subtype.val hsub0
    refine ⟨?_, ?_⟩
    · let φ : (upperTriangularOp P A).ker →ₗ[ℂ] (∀ i : Fin (k.1 + 1), (P ⟨i.1, by omega⟩).ker) :=
        { toFun := fun x i ↦ ⟨x.1 ⟨i.1, by omega⟩, by
            have hx0 : upperTriangularOp P A x.1 ⟨i.1, by omega⟩ = 0 := congrFun x.2 _
            simp only [upperTriangularOp_apply] at hx0
            exact (eq_zero_of_add_mem_of_isCompl (hR' _).isCompl
              ⟨x.1 _, rfl⟩ (hA_mem_R' _ x.1) hx0).1⟩
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      have hφ_inj : Function.Injective φ := by
        intro x₁ x₂ h
        apply Subtype.ext
        funext j
        by_cases hjk : j ≤ k
        · exact congrArg (fun f ↦ (f ⟨j.1, Nat.lt_succ_of_le hjk⟩).1) h
        · have hj_gt : k.1 < j.1 := not_le.mp hjk
          let r := n - 1 - j.1
          have hr : r < n := by omega
          have hj_eq : j = ⟨n - 1 - r, by omega⟩ := by ext; simp [r]; omega
          rw [hj_eq, hker_vanish x₁ r (by omega) (by omega), hker_vanish x₂ r (by omega) (by omega)]
      have : ∀ i : Fin (k.1 + 1), FiniteDimensional ℂ (P ⟨i.1, by omega⟩).ker := fun i ↦
        h_ker_fin ⟨i.1, by omega⟩ (Fin.le_def.mpr (Nat.lt_succ_iff.mp i.2))
      exact FiniteDimensional.of_injective φ hφ_inj
    · let W : ∀ i : Fin n, Submodule ℂ (R' i) := fun i ↦
        if hi : i.1 + 1 < n then
          if hki : k ≤ i then (J' i hi hki).range else ⊥
        else ⊥
      have hW_comp : ∀ i : Fin n, (W i).ClosedComplemented := by
        intro i
        simp only [W]
        split_ifs with hi hki
        · exact (hJ'_left i hi hki).closedComplemented_range
        · exact ⟨0, fun x ↦ Subtype.ext (by
            have hx : (x : R' i) ∈ (⊥ : Submodule ℂ (R' i)) := x.2
            rw [Submodule.mem_bot] at hx; exact hx.symm)⟩
        · exact ⟨0, fun x ↦ Subtype.ext (by
            have hx : (x : R' i) ∈ (⊥ : Submodule ℂ (R' i)) := x.2
            rw [Submodule.mem_bot] at hx; exact hx.symm)⟩
      have hrange_Sub : (upperTriangularOp P A).range =
          Submodule.pi Set.univ fun i : Fin n ↦ (P i).range ⊔ (W i).map (R' i).subtype := by
        ext y
        rw [LinearMap.mem_range, Submodule.mem_pi]
        simp only [Set.mem_univ, forall_true_left]
        refine ⟨fun ⟨x, hx⟩ i ↦ ?_, fun hy ↦ ?_⟩
        · have hxi : (upperTriangularOp P A) x i = y i := congrFun hx i
          rw [← hxi, upperTriangularOp_apply]
          refine Submodule.add_mem_sup ⟨x i, rfl⟩ ?_
          simp only [W]
          split_ifs with hi hki
          · have hsum_single :
                (∑ j : Fin n, if h : i < j then A i j h (x j) else 0) =
                  A i ⟨i.1 + 1, hi⟩ (Fin.lt_def.mpr (Nat.lt_succ_self _)) (x ⟨i.1 + 1, hi⟩) := by
              rw [Finset.sum_eq_single ⟨i.1 + 1, hi⟩]
              · simp [Fin.lt_def]
              · intro j _ hjne
                split_ifs with hij
                · have hj_ne : j.1 ≠ i.1 + 1 := Fin.val_ne_of_ne hjne
                  simp [A, dite_eq_right hj_ne]
                · rfl
              · intro hmem; exact absurd (Finset.mem_univ _) hmem
            rw [hsum_single]
            simp only [A, dite_true, dite_eq_left hki, blockEntry_apply]
            exact ⟨_, ⟨_, rfl⟩, rfl⟩
          · have hsum0 : (∑ j : Fin n, if h : i < j then A i j h (x j) else 0) = 0 := by
              refine Finset.sum_eq_zero fun j _ ↦ ?_
              split_ifs with hij
              · by_cases hj_succ : j.1 = i.1 + 1
                · simp [A, dite_eq_left hj_succ, dite_eq_right hki]
                · simp [A, dite_eq_right hj_succ]
              · rfl
            rw [hsum0]; exact Submodule.zero_mem _
          · have hsum0 : (∑ j : Fin n, if h : i < j then A i j h (x j) else 0) = 0 := by
              refine Finset.sum_eq_zero fun j _ ↦ ?_
              split_ifs with hij
              · exfalso; have := hij; have := j.2; simp at this; omega
              · rfl
            rw [hsum0]; exact Submodule.zero_mem _
        · choose p hp w hw hsum_y using fun i : Fin n ↦ Submodule.mem_sup.mp (hy i)
          choose u hu hwu using fun i : Fin n ↦ hw i
          have hu_mem : ∀ i : Fin n, u i ∈ W i := fun i ↦ hu i
          let k_coord : ∀ i : Fin n, (P i).ker := fun i ↦
            if hi0 : 0 < i.1 then
              let prev : Fin n := ⟨i.1 - 1, by omega⟩
              have hprev_succ : prev.1 + 1 < n := by simp [prev]; omega
              have hi_eq : (⟨prev.1 + 1, hprev_succ⟩ : Fin n) = i := by ext; simp [prev]; omega
              if hkip : k ≤ prev then
                have hu_range : u prev ∈ (J' prev hprev_succ hkip).range := by
                  have h := hu_mem prev
                  simp only [W, dite_eq_left hprev_succ, dite_eq_left hkip] at h
                  exact h
                hi_eq ▸ Classical.choose hu_range
              else 0
            else 0
          have hp_mem : ∀ i : Fin n, ∃ x : X i, P i x = p i := fun i ↦ hp i
          let m_coord : ∀ i : Fin n, M i := fun i ↦
            (M i).projectionOntoL (P i).ker (hM i).symm (Classical.choose (hp_mem i))
          have hm_spec : ∀ i : Fin n, P i (m_coord i : X i) = p i := by
            intro i
            have hdecomp := Submodule.projectionL_add_projectionL_eq_self
              (hM i).symm (Classical.choose (hp_mem i))
            have hker0 :
                P i ((P i).ker.projectionOntoL (M i) (hM i)
                  (Classical.choose (hp_mem i)) : X i) = 0 :=
              ((P i).ker.projectionOntoL (M i) (hM i) (Classical.choose (hp_mem i))).2
            calc P i (m_coord i : X i)
                = P i (m_coord i : X i) +
                    P i ((P i).ker.projectionOntoL (M i) (hM i)
                      (Classical.choose (hp_mem i)) : X i) := by rw [hker0, add_zero]
              _ = P i ((m_coord i : X i) +
                    ((P i).ker.projectionOntoL (M i) (hM i)
                      (Classical.choose (hp_mem i)) : X i)) := by rw [← map_add]
              _ = P i (Classical.choose (hp_mem i)) := congrArg (P i) hdecomp
              _ = p i := Classical.choose_spec (hp_mem i)
          have hproj_coord : ∀ j : Fin n,
              (D j - μ • 1).ker.projectionOntoL (M j) (hM j)
                ((k_coord j : X j) + (m_coord j : X j)) = k_coord j := by
            intro j
            rw [map_add, Submodule.projectionOntoL_apply_left (hM j),
              Submodule.projectionOntoL_apply_right (hM j), add_zero]
          refine ⟨fun i ↦ (k_coord i : X i) + (m_coord i : X i), funext fun i ↦ ?_⟩
          change (upperTriangularOp P A) (fun j ↦ (k_coord j : X j) + (m_coord j : X j)) i = y i
          have hk0 : P i (k_coord i : X i) = 0 := (k_coord i).2
          rw [upperTriangularOp_apply, map_add, hk0, zero_add, hm_spec i, ← hsum_y i]
          congr 1
          have hui := hu_mem i
          simp only [W] at hui
          split_ifs at hui with hi hki
          · have hsum_single :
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
            have hk_next : k_coord ⟨i.1 + 1, hi⟩ = Classical.choose hui := by
              simp only [k_coord, dite_eq_left (Nat.succ_pos i.1)]
              have hprev_eq : (⟨(i.1 + 1) - 1, by omega⟩ : Fin n) = i := by ext; simp
              have hkip : k ≤ (⟨(i.1 + 1) - 1, by omega⟩ : Fin n) := by rwa [hprev_eq]
              rw [dite_eq_left hkip]
            simp only [A, dite_true, dite_eq_left hki, blockEntry_apply, hproj_coord]
            rw [hk_next]
            calc ((J' i hi hki (Classical.choose hui) : R' i) : X i)
                = ((u i : R' i) : X i) := congrArg Subtype.val (Classical.choose_spec hui)
              _ = w i := hwu i
          · have hsum0 :
                (∑ j : Fin n, if h : i < j then
                  A i j h ((k_coord j : X j) + (m_coord j : X j)) else 0) = 0 := by
              refine Finset.sum_eq_zero fun j _ ↦ ?_
              split_ifs with hij
              · by_cases hj_succ : j.1 = i.1 + 1
                · simp [A, dite_eq_left hj_succ, dite_eq_right hki]
                · simp [A, dite_eq_right hj_succ]
              · rfl
            rw [Submodule.mem_bot] at hui
            rw [hsum0, ← hwu i, hui, map_zero]
          · have hsum0 :
                (∑ j : Fin n, if h : i < j then
                  A i j h ((k_coord j : X j) + (m_coord j : X j)) else 0) = 0 := by
              refine Finset.sum_eq_zero fun j _ ↦ ?_
              split_ifs with hij
              · exfalso; have := hij; have := j.2; simp at this; omega
              · rfl
            rw [Submodule.mem_bot] at hui
            rw [hsum0, ← hwu i, hui, map_zero]
      rw [hrange_Sub, Submodule.coe_pi]
      exact isClosed_set_pi fun i _ ↦
        isClosed_sup_of_closedComplemented_in_compl (hR' i) (W i) (hW_comp i)
  · intro h_obst hcofg
    have hshift : shiftOp (upperTriangularOp D A) μ = -(upperTriangularOp P A) := by
      ext x i; simp [P, shiftOp_apply, upperTriangularOp_apply]; abel
    have hrange_eq : (shiftOp (upperTriangularOp D A) μ).range = (upperTriangularOp P A).range := by
      rw [hshift]; ext y; simp only [LinearMap.mem_range, coe_coe, neg_apply]
      exact ⟨fun ⟨x, hx⟩ ↦ ⟨-x, by simp [map_neg, hx]⟩,
        fun ⟨x, hx⟩ ↦ ⟨-x, by simp [map_neg, hx]⟩⟩
    have hcofgP : FiniteDimensional ℂ ((∀ i : Fin n, X i) ⧸ (upperTriangularOp P A).range) := by
      rw [← hrange_eq]; exact hcofg
    let W : ∀ i : Fin n, Submodule ℂ (R' i) := fun i ↦
      if hi : i.1 + 1 < n then
        if hki : k ≤ i then (J' i hi hki).range else ⊥
      else ⊥
    have hW_cofg : ∀ i₀ : Fin n, (W i₀).CoFG := by
      intro i₀
      let φ : R' i₀ →ₗ[ℂ] ((∀ i : Fin n, X i) ⧸ (upperTriangularOp P A).range) :=
        (upperTriangularOp P A).range.mkQ.comp
          ((LinearMap.single ℂ X i₀).comp (R' i₀).subtype)
      have hker_φ : LinearMap.ker φ = W i₀ := by
        ext r'
        simp only [φ, LinearMap.mem_ker, LinearMap.comp_apply, Submodule.coe_subtype,
          Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, LinearMap.mem_range, coe_coe]
        refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun hr' ↦ ?_⟩
        · have hx_i₀ : upperTriangularOp P A x i₀ = (r' : X i₀) := by
            have := congrFun hx i₀
            simpa using this
          simp only [upperTriangularOp_apply] at hx_i₀
          have hsum_mem :
              (∑ j : Fin n, if h : i₀ < j then A i₀ j h (x j) else 0) ∈
                (W i₀).map (R' i₀).subtype := by
            simp only [W]
            split_ifs with hi hki
            · have hsum_single :
                  (∑ j : Fin n, if h : i₀ < j then A i₀ j h (x j) else 0) =
                    A i₀ ⟨i₀.1 + 1, hi⟩ (Fin.lt_def.mpr (Nat.lt_succ_self _))
                      (x ⟨i₀.1 + 1, hi⟩) := by
                rw [Finset.sum_eq_single ⟨i₀.1 + 1, hi⟩]
                · simp [Fin.lt_def]
                · intro j _ hjne
                  split_ifs with hij
                  · have hj_ne : j.1 ≠ i₀.1 + 1 := Fin.val_ne_of_ne hjne
                    simp [A, dite_eq_right hj_ne]
                  · rfl
                · intro hmem; exact absurd (Finset.mem_univ _) hmem
              rw [hsum_single]
              simp only [A, dite_eq_left rfl, dite_eq_left hki, blockEntry_apply]
              exact ⟨_, ⟨_, rfl⟩, rfl⟩
            · have hsum0 : (∑ j : Fin n, if h : i₀ < j then A i₀ j h (x j) else 0) = 0 := by
                refine Finset.sum_eq_zero fun j _ ↦ ?_
                split_ifs with hij
                · by_cases hj_succ : j.1 = i₀.1 + 1
                  · simp [A, dite_eq_left hj_succ, dite_eq_right hki]
                  · simp [A, dite_eq_right hj_succ]
                · rfl
              rw [hsum0]; exact Submodule.zero_mem _
            · have hsum0 : (∑ j : Fin n, if h : i₀ < j then A i₀ j h (x j) else 0) = 0 := by
                refine Finset.sum_eq_zero fun j _ ↦ ?_
                split_ifs with hij
                · exfalso; have := hij; have := j.2; simp at this; omega
                · rfl
              rw [hsum0]; exact Submodule.zero_mem _
          obtain ⟨w, hw, hw_eq⟩ := hsum_mem
          change (w : X i₀) = ∑ j : Fin n, if h : i₀ < j then A i₀ j h (x j) else 0 at hw_eq
          have hP0 : P i₀ (x i₀) = 0 := by
            have hdiff : P i₀ (x i₀) + ((w : R' i₀) : X i₀) - (r' : X i₀) = 0 := by
              rw [hw_eq, hx_i₀, sub_self]
            have hsum_eq0 : P i₀ (x i₀) + (((w : R' i₀) : X i₀) - (r' : X i₀)) = 0 := by
              rw [← add_sub_assoc]; exact hdiff
            exact (eq_zero_of_add_mem_of_isCompl (hR' i₀).isCompl
              ⟨x i₀, rfl⟩ ((R' i₀).sub_mem w.2 r'.2) hsum_eq0).1
          rw [hP0, zero_add] at hx_i₀
          have hr_eq : r' = w := Subtype.ext (hw_eq.trans hx_i₀).symm
          rw [hr_eq]; exact hw
        · by_cases hr0 : r' = 0
          · subst hr0
            refine ⟨0, ?_⟩
            ext i; simp [upperTriangularOp_apply]
          · simp only [W] at hr'
            split_ifs at hr' with hi hki
            · obtain ⟨u, hu_eq⟩ := hr'
              refine ⟨fun j ↦ if hj : j = ⟨i₀.1 + 1, hi⟩ then hj ▸ (u : X _) else 0, ?_⟩
              ext i
              simp only [upperTriangularOp_apply, LinearMap.single_apply]
              by_cases hii₀ : i = i₀
              · subst hii₀
                have hP0 : P i (if hj : i = ⟨i.1 + 1, hi⟩ then hj ▸ (u : X _) else 0) = 0 := by
                  have hne : i ≠ ⟨i.1 + 1, hi⟩ := by
                    intro h; have := congrArg Fin.val h; simp at this
                  rw [dite_eq_right hne, map_zero]
                have hsum_single :
                    (∑ j : Fin n, if h : i < j then
                      A i j h (if hj : j = ⟨i.1 + 1, hi⟩ then hj ▸ (u : X _) else 0) else 0) =
                      A i ⟨i.1 + 1, hi⟩ (Fin.lt_def.mpr (Nat.lt_succ_self _)) (u : X _) := by
                  rw [Finset.sum_eq_single ⟨i.1 + 1, hi⟩]
                  · simp [Fin.lt_def]
                  · intro j _ hjne
                    split_ifs with hij
                    · simp only [map_zero]
                    · rfl
                  · intro hmem; exact absurd (Finset.mem_univ _) hmem
                rw [hP0, zero_add, hsum_single, Pi.single_eq_same]
                simp only [A, dite_eq_left rfl, dite_eq_left hki, blockEntry_of_mem_ker]
                exact congrArg Subtype.val hu_eq
              · rw [Pi.single_eq_of_ne hii₀]
                have hP0 : P i (if hj : i = ⟨i₀.1 + 1, hi⟩ then hj ▸ (u : X _) else 0) = 0 := by
                  split_ifs with hj
                  · subst hj; exact u.2
                  · exact map_zero _
                have hsum0 :
                    (∑ j : Fin n, if h : i < j then
                      A i j h (if hj : j = ⟨i₀.1 + 1, hi⟩ then hj ▸ (u : X _) else 0)
                        else 0) = 0 := by
                  refine Finset.sum_eq_zero fun j _ ↦ ?_
                  split_ifs with hij hj
                  · subst hj
                    have hi_ne : (⟨i₀.1 + 1, hi⟩ : Fin n).1 ≠ i.1 + 1 := by
                      dsimp; intro h; apply hii₀; ext; omega
                    simp [A, dite_eq_right hi_ne]
                  · exact map_zero _
                  · rfl
                rw [hP0, hsum0, add_zero]
            · exact absurd (by simpa using hr') hr0
            · exact absurd (by simpa using hr') hr0
      have hinj_quot : Function.Injective
          ((LinearMap.range φ).subtype.comp (LinearMap.quotKerEquivRange φ).toLinearMap) :=
        (Submodule.subtype_injective _).comp (LinearMap.quotKerEquivRange φ).injective
      have hfin_quot : FiniteDimensional ℂ (R' i₀ ⧸ LinearMap.ker φ) :=
        Module.Finite.of_injective _ hinj_quot
      rw [hker_φ] at hfin_quot
      exact hfin_quot
    rcases h_obst with ⟨i, hi, hki, hnot_cofg⟩ | hnot_cofg_last
    · have hWi : (W i).CoFG := hW_cofg i
      simp only [W, dite_eq_left hi, dite_eq_left hki] at hWi
      have hmap_range :
          (J' i hi hki).range.map ((qR i).toLinearEquiv.toLinearMap :
            R' i →ₗ[ℂ] (X i ⧸ (D i - μ • 1).range)) = (J i hi hki).range := by
        ext z
        simp only [Submodule.mem_map, LinearMap.mem_range, coe_coe,
          LinearEquiv.coe_coe, ContinuousLinearEquiv.coe_toLinearEquiv]
        refine ⟨?_, fun ⟨u, hu⟩ ↦ ⟨J' i hi hki u, ⟨u, rfl⟩, ?_⟩⟩
        · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
          exact ⟨u, ((qR i).apply_symm_apply _).symm⟩
        · change qR i ((qR i).symm (J i hi hki u)) = z
          rw [(qR i).apply_symm_apply, hu]
      have hcoker_eq : (R' i ⧸ (J' i hi hki).range) ≃ₗ[ℂ]
          ((X i ⧸ (D i - μ • 1).range) ⧸ (J i hi hki).range) :=
        Submodule.Quotient.equiv _ _ (qR i).toLinearEquiv hmap_range
      have : FiniteDimensional ℂ (R' i ⧸ (J' i hi hki).range) := hWi
      exact hnot_cofg hcoker_eq.finiteDimensional
    · let lastIdx : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
      have hWlast : (W lastIdx).CoFG := hW_cofg lastIdx
      have hnot_lt : ¬ (lastIdx.1 + 1 < n) := by simp [lastIdx]; omega
      simp only [W, dite_eq_right hnot_lt] at hWlast
      have : FiniteDimensional ℂ (R' lastIdx ⧸ (⊥ : Submodule ℂ (R' lastIdx))) := hWlast
      have : FiniteDimensional ℂ (R' lastIdx) :=
        (Submodule.quotEquivOfEqBot (⊥ : Submodule ℂ (R' lastIdx)) rfl).finiteDimensional
      exact hnot_cofg_last ((qR lastIdx).toLinearEquiv.finiteDimensional)

private noncomputable def chainAndColPerturbation
    {n : ℕ} {X : Fin n → Type*}
    [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℂ (X i)]
    (D : ∀ i : Fin n, X i →L[ℂ] X i) (μ : ℂ) (l k : Fin n)
    (M : ∀ i : Fin n, Submodule ℂ (X i))
    (R' : ∀ i : Fin n, Submodule ℂ (X i))
    (hM : ∀ i : Fin n, (D i - μ • 1).ker.IsTopCompl (M i))
    (hR' : ∀ i : Fin n, (D i - μ • 1).range.IsTopCompl (R' i))
    (K : ∀ (i : Fin n) (hi : i.1 + 1 < n), l ≤ i → i.1 + 1 < k.1 →
      (D ⟨i.1 + 1, hi⟩ - μ • 1).ker →L[ℂ] R' i)
    (K' : ∀ (i : Fin n), l ≤ i → i < k → (D k - μ • 1).ker →L[ℂ] R' i) :
    UpperTriangularTuple X :=
  fun i j hij ↦
    if hjk : j = k then
      if hli : l ≤ i then
        blockEntry (hM j) (hR' i) (hjk ▸ K' i hli (hjk ▸ hij))
      else 0
    else if hj_succ : j.1 = i.1 + 1 then
      if hli : l ≤ i then
        if hik : i.1 + 1 < k.1 then
          have hi : i.1 + 1 < n := hj_succ ▸ j.2
          have hj_eq : j = ⟨i.1 + 1, hi⟩ := Fin.ext hj_succ
          blockEntry (hM j) (hR' i) (hj_eq ▸ K i hi hli hik)
        else 0
      else 0
    else 0

private lemma finiteDimensional_ker_chainAndColPerturbation
    {n : ℕ} {X : Fin n → Type*}
    [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℂ (X i)]
    (D : ∀ i : Fin n, X i →L[ℂ] X i) (μ : ℂ) (l k : Fin n) (hlk : l < k)
    (h_fred_lt : ∀ i : Fin n, i < l → (D i - μ • 1).IsFredholm)
    (h_ker_l : FiniteDimensional ℂ (D l - μ • 1).ker)
    (h_fred_gt : ∀ i : Fin n, k < i → (D i - μ • 1).IsFredholm)
    (M : ∀ i : Fin n, Submodule ℂ (X i))
    (R' : ∀ i : Fin n, Submodule ℂ (X i))
    (hM : ∀ i : Fin n, (D i - μ • 1).ker.IsTopCompl (M i))
    (hR' : ∀ i : Fin n, (D i - μ • 1).range.IsTopCompl (R' i))
    (K : ∀ (i : Fin n) (hi : i.1 + 1 < n), l ≤ i → i.1 + 1 < k.1 →
      (D ⟨i.1 + 1, hi⟩ - μ • 1).ker →L[ℂ] R' i)
    (hK_left : ∀ (i : Fin n) (hi : i.1 + 1 < n) (hli : l ≤ i) (hik : i.1 + 1 < k.1),
      (K i hi hli hik).HasLeftInverse)
    (K' : ∀ (i : Fin n), l ≤ i → i < k → (D k - μ • 1).ker →L[ℂ] R' i)
    (hK'_left : ∀ (i : Fin n) (hli : l ≤ i) (hik : i < k),
      (K' i hli hik).HasLeftInverse) :
    FiniteDimensional ℂ
      (upperTriangularOp (fun i ↦ D i - μ • 1)
        (chainAndColPerturbation D μ l k M R' hM hR' K K')).ker := by
  let P : ∀ i : Fin n, X i →L[ℂ] X i := fun i ↦ D i - μ • 1
  let A := chainAndColPerturbation D μ l k M R' hM hR' K K'
  change FiniteDimensional ℂ (upperTriangularOp P A).ker
  have hA_mem_R' : ∀ (i : Fin n) (x : ∀ j : Fin n, X j),
      (∑ j : Fin n, if h : i < j then A i j h (x j) else 0) ∈ R' i := by
    intro i x
    refine Submodule.sum_mem (R' i) fun j _ ↦ ?_
    split_ifs with hij
    · simp only [A, chainAndColPerturbation]
      split_ifs with hjk hli hj_succ hli' hik
      · exact blockEntry_mem_compl _ _ _ _
      · exact (R' i).zero_mem
      · exact blockEntry_mem_compl _ _ _ _
      · exact (R' i).zero_mem
      · exact (R' i).zero_mem
      · exact (R' i).zero_mem
    · exact (R' i).zero_mem
  have hker_mem_P : ∀ (x : (upperTriangularOp P A).ker) (i : Fin n), x.1 i ∈ (P i).ker := by
    intro x i
    have hx0 : upperTriangularOp P A x.1 i = 0 := congrFun x.2 i
    simp only [upperTriangularOp_apply] at hx0
    exact (eq_zero_of_add_mem_of_isCompl (hR' i).isCompl
      ⟨x.1 i, rfl⟩ (hA_mem_R' i x.1) hx0).1
  have hker_vanish_k : ∀ x : (upperTriangularOp P A).ker, x.1 k = 0 := by
    intro x
    let k1 : Fin n := ⟨k.1 - 1, by omega⟩
    have hxk1 : upperTriangularOp P A x.1 k1 = 0 := congrFun x.2 k1
    simp only [upperTriangularOp_apply] at hxk1
    obtain ⟨_, hR'_0⟩ := eq_zero_of_add_mem_of_isCompl (hR' k1).isCompl
      ⟨x.1 k1, rfl⟩ (hA_mem_R' k1 x.1) hxk1
    have hk1_lt : k1 < k := by simp [k1, Fin.lt_def]; omega
    have hsum_single :
        (∑ j : Fin n, if h : k1 < j then A k1 j h (x.1 j) else 0) =
          A k1 k hk1_lt (x.1 k) := by
      rw [Finset.sum_eq_single k]
      · simp [hk1_lt]
      · intro j _ hjk
        split_ifs with hk1j
        · have hj_succ : j.1 ≠ k1.1 + 1 := by
            intro h; apply hjk; ext; simp [k1] at h ⊢; omega
          simp [A, chainAndColPerturbation, dite_eq_right hjk, dite_eq_right hj_succ]
        · rfl
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    rw [hsum_single] at hR'_0
    have hlk1 : l ≤ k1 := by simp [k1, Fin.le_def]; omega
    dsimp only [A] at hR'_0
    rw [chainAndColPerturbation, dite_eq_left rfl, dite_eq_left hlk1,
      blockEntry_of_mem_ker _ _ _ ⟨x.1 k, hker_mem_P x k⟩] at hR'_0
    have hK0 : K' k1 hlk1 hk1_lt ⟨x.1 k, hker_mem_P x k⟩ = K' k1 hlk1 hk1_lt 0 := by
      rw [map_zero]; exact Subtype.ext hR'_0
    exact congrArg Subtype.val ((hK'_left k1 hlk1 hk1_lt).injective hK0)
  have hker_vanish_mid : ∀ (x : (upperTriangularOp P A).ker) (r : ℕ) (hr : r < k.1),
      l.1 < k.1 - 1 - r → x.1 ⟨k.1 - 1 - r, by omega⟩ = 0 := by
    intro x r
    induction r with
    | zero =>
      intro hr hgt
      let idx : Fin n := ⟨k.1 - 1 - 0, by omega⟩
      have hprev_k : x.1 k = 0 := hker_vanish_k x
      let i₀ : Fin n := ⟨k.1 - 2, by omega⟩
      have hx_i₀ : upperTriangularOp P A x.1 i₀ = 0 := congrFun x.2 i₀
      simp only [upperTriangularOp_apply] at hx_i₀
      obtain ⟨_, hR'_0⟩ := eq_zero_of_add_mem_of_isCompl (hR' i₀).isCompl
        ⟨x.1 i₀, rfl⟩ (hA_mem_R' i₀ x.1) hx_i₀
      have hi₀_lt : i₀ < idx := by simp [i₀, idx, Fin.lt_def]; omega
      have hsum_single :
          (∑ j : Fin n, if h : i₀ < j then A i₀ j h (x.1 j) else 0) =
            A i₀ idx hi₀_lt (x.1 idx) := by
        rw [Finset.sum_eq_single idx]
        · simp [hi₀_lt]
        · intro j _ hjne
          split_ifs with hij
          · by_cases hjk : j = k
            · subst hjk; rw [hprev_k, map_zero]
            · have hj_succ : j.1 ≠ i₀.1 + 1 := by
                intro h; apply hjne; ext; simp [idx, i₀] at h ⊢; omega
              simp [A, chainAndColPerturbation, dite_eq_right hjk, dite_eq_right hj_succ]
          · rfl
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      rw [hsum_single] at hR'_0
      have hidx_ne_k : idx ≠ k := by intro h; have := congrArg Fin.val h; simp [idx] at this; omega
      have hsucc : idx.1 = i₀.1 + 1 := by simp [idx, i₀]; omega
      have hli₀ : l ≤ i₀ := by simp [i₀, Fin.le_def]; omega
      have hi₀k : i₀.1 + 1 < k.1 := by simp [i₀]; omega
      have hj_eq : idx = ⟨i₀.1 + 1, by simp [i₀]; omega⟩ := Fin.ext hsucc
      dsimp only [A] at hR'_0
      rw [chainAndColPerturbation, dite_eq_right hidx_ne_k, dite_eq_left hsucc,
        dite_eq_left hli₀, dite_eq_left hi₀k,
        blockEntry_castKer P M R' hM hR' hj_eq
          (K i₀ (by simp [i₀]; omega) hli₀ hi₀k) ⟨x.1 idx, hker_mem_P x idx⟩] at hR'_0
      have hK0 : K i₀ (by simp [i₀]; omega) hli₀ hi₀k
          (castKer P hj_eq ⟨x.1 idx, hker_mem_P x idx⟩) =
          K i₀ (by simp [i₀]; omega) hli₀ hi₀k 0 := by
        rw [map_zero]; exact Subtype.ext hR'_0
      have hu0 : castKer P hj_eq ⟨x.1 idx, hker_mem_P x idx⟩ = 0 :=
        (hK_left i₀ (by simp [i₀]; omega) hli₀ hi₀k).injective hK0
      have hsub0 : (⟨x.1 idx, hker_mem_P x idx⟩ : (P idx).ker) = 0 :=
        (castKer P hj_eq).injective (hu0.trans (map_zero _).symm)
      exact congrArg Subtype.val hsub0
    | succ r ih =>
      intro hr hgt
      have hprev : x.1 ⟨k.1 - 1 - r, by omega⟩ = 0 := ih (by omega) (by omega)
      have hprev_k : x.1 k = 0 := hker_vanish_k x
      let idx : Fin n := ⟨k.1 - 1 - (r + 1), by omega⟩
      let i₀ : Fin n := ⟨k.1 - 1 - (r + 2), by omega⟩
      have hx_i₀ : upperTriangularOp P A x.1 i₀ = 0 := congrFun x.2 i₀
      simp only [upperTriangularOp_apply] at hx_i₀
      obtain ⟨_, hR'_0⟩ := eq_zero_of_add_mem_of_isCompl (hR' i₀).isCompl
        ⟨x.1 i₀, rfl⟩ (hA_mem_R' i₀ x.1) hx_i₀
      have hi₀_lt : i₀ < idx := by simp [i₀, idx, Fin.lt_def]; omega
      have hsum_single :
          (∑ j : Fin n, if h : i₀ < j then A i₀ j h (x.1 j) else 0) =
            A i₀ idx hi₀_lt (x.1 idx) := by
        rw [Finset.sum_eq_single idx]
        · simp [hi₀_lt]
        · intro j _ hjne
          split_ifs with hij
          · by_cases hjk : j = k
            · subst hjk; rw [hprev_k, map_zero]
            · have hj_succ : j.1 ≠ i₀.1 + 1 := by
                intro h; apply hjne; ext; simp [idx, i₀] at h ⊢; omega
              simp [A, chainAndColPerturbation, dite_eq_right hjk, dite_eq_right hj_succ]
          · rfl
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      rw [hsum_single] at hR'_0
      have hidx_ne_k : idx ≠ k := by intro h; have := congrArg Fin.val h; simp [idx] at this; omega
      have hsucc : idx.1 = i₀.1 + 1 := by simp [idx, i₀]; omega
      have hli₀ : l ≤ i₀ := by simp [i₀, Fin.le_def]; omega
      have hi₀k : i₀.1 + 1 < k.1 := by simp [i₀]; omega
      have hj_eq : idx = ⟨i₀.1 + 1, by simp [i₀]; omega⟩ := Fin.ext hsucc
      dsimp only [A] at hR'_0
      rw [chainAndColPerturbation, dite_eq_right hidx_ne_k, dite_eq_left hsucc,
        dite_eq_left hli₀, dite_eq_left hi₀k,
        blockEntry_castKer P M R' hM hR' hj_eq
          (K i₀ (by simp [i₀]; omega) hli₀ hi₀k) ⟨x.1 idx, hker_mem_P x idx⟩] at hR'_0
      have hK0 : K i₀ (by simp [i₀]; omega) hli₀ hi₀k
          (castKer P hj_eq ⟨x.1 idx, hker_mem_P x idx⟩) =
          K i₀ (by simp [i₀]; omega) hli₀ hi₀k 0 := by
        rw [map_zero]; exact Subtype.ext hR'_0
      have hu0 : castKer P hj_eq ⟨x.1 idx, hker_mem_P x idx⟩ = 0 :=
        (hK_left i₀ (by simp [i₀]; omega) hli₀ hi₀k).injective hK0
      have hsub0 : (⟨x.1 idx, hker_mem_P x idx⟩ : (P idx).ker) = 0 :=
        (castKer P hj_eq).injective (hu0.trans (map_zero _).symm)
      exact congrArg Subtype.val hsub0
  let φ : (upperTriangularOp P A).ker →ₗ[ℂ]
      ((∀ i : Fin (l.1 + 1), (P ⟨i.1, by omega⟩).ker) ×
       (∀ i : Fin (n - 1 - k.1), (P ⟨k.1 + 1 + i.1, by omega⟩).ker)) :=
    { toFun := fun x ↦
        (fun i ↦ ⟨x.1 ⟨i.1, by omega⟩, hker_mem_P x _⟩,
         fun i ↦ ⟨x.1 ⟨k.1 + 1 + i.1, by omega⟩, hker_mem_P x _⟩)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hφ_inj : Function.Injective φ := by
    intro x₁ x₂ h
    apply Subtype.ext
    funext j
    by_cases hjl : j ≤ l
    · exact congrArg (fun p ↦ (p.1 ⟨j.1, Nat.lt_succ_of_le hjl⟩).1) h
    · have hj_gt_l : l.1 < j.1 := not_le.mp hjl
      by_cases hjk : j < k
      · let r := k.1 - 1 - j.1
        have hj_eq : j = ⟨k.1 - 1 - r, by omega⟩ := by ext; simp [r]; omega
        rw [hj_eq, hker_vanish_mid x₁ r (by omega) (by omega),
          hker_vanish_mid x₂ r (by omega) (by omega)]
      · by_cases hjeq : j = k
        · subst hjeq; rw [hker_vanish_k x₁, hker_vanish_k x₂]
        · have hj_gt_k : k.1 < j.1 := by
            have : k ≤ j := not_lt.mp hjk
            have : j.1 ≠ k.1 := Fin.val_ne_of_ne hjeq
            omega
          let idx : Fin (n - 1 - k.1) := ⟨j.1 - (k.1 + 1), by omega⟩
          have hj_eq : j = ⟨k.1 + 1 + idx.1, by omega⟩ := by ext; simp [idx]; omega
          rw [hj_eq]
          exact congrArg (fun p ↦ (p.2 idx).1) h
  have : ∀ i : Fin (l.1 + 1), FiniteDimensional ℂ (P ⟨i.1, by omega⟩).ker := by
    intro i
    by_cases hil : i.1 < l.1
    · exact (h_fred_lt ⟨i.1, by omega⟩ (Fin.lt_def.mpr hil)).finite_ker
    · have hieq : (⟨i.1, by omega⟩ : Fin n) = l := by ext; dsimp; have := i.2; omega
      rw [hieq]; exact h_ker_l
  have : ∀ i : Fin (n - 1 - k.1), FiniteDimensional ℂ (P ⟨k.1 + 1 + i.1, by omega⟩).ker :=
    fun i ↦ (h_fred_gt ⟨k.1 + 1 + i.1, by omega⟩ (Fin.lt_def.mpr (by dsimp; omega))).finite_ker
  exact FiniteDimensional.of_injective φ hφ_inj

private noncomputable def colShearEquiv
    {n : ℕ} {X : Fin n → Type*}
    [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℂ (X i)]
    (D : ∀ i : Fin n, X i →L[ℂ] X i) (μ : ℂ) (l k : Fin n) (hlk : l < k)
    (R' : ∀ i : Fin n, Submodule ℂ (X i))
    (hR' : ∀ i : Fin n, (D i - μ • 1).range.IsTopCompl (R' i))
    (K' : ∀ (i : Fin n), l ≤ i → i < k → (D k - μ • 1).ker →L[ℂ] R' i)
    (L' : R' ⟨k.1 - 1, by omega⟩ →L[ℂ] (D k - μ • 1).ker) :
    (∀ i : Fin n, X i) ≃L[ℂ] (∀ i : Fin n, X i) :=
  let k1 : Fin n := ⟨k.1 - 1, by omega⟩
  let extractUk : (∀ i : Fin n, X i) →L[ℂ] (D k - μ • 1).ker :=
    L'.comp ((R' k1).projectionOntoL (D k1 - μ • 1).range (hR' k1).symm |>.comp
      (ContinuousLinearMap.proj k1))
  have hk1_not : ¬ (l ≤ k1 ∧ k1.1 + 1 < k.1) := by simp [k1]; omega
  { toFun := fun y i ↦
      if hik : l ≤ i ∧ i.1 + 1 < k.1 then
        y i - (K' i hik.1 (Fin.lt_def.mpr (by omega)) (extractUk y) : X i)
      else y i
    invFun := fun z i ↦
      if hik : l ≤ i ∧ i.1 + 1 < k.1 then
        z i + (K' i hik.1 (Fin.lt_def.mpr (by omega)) (extractUk z) : X i)
      else z i
    left_inv := fun y ↦ by
      have hext : extractUk (fun i ↦
          if hik : l ≤ i ∧ i.1 + 1 < k.1 then
            y i - (K' i hik.1 (Fin.lt_def.mpr (by omega)) (extractUk y) : X i)
          else y i) = extractUk y := by
        simp only [extractUk, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
          dite_eq_right hk1_not]
      ext i
      dsimp only
      rw [hext]
      split_ifs with hik
      · exact sub_add_cancel _ _
      · rfl
    right_inv := fun z ↦ by
      have hext : extractUk (fun i ↦
          if hik : l ≤ i ∧ i.1 + 1 < k.1 then
            z i + (K' i hik.1 (Fin.lt_def.mpr (by omega)) (extractUk z) : X i)
          else z i) = extractUk z := by
        simp only [extractUk, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
          dite_eq_right hk1_not]
      ext i
      dsimp only
      rw [hext]
      split_ifs with hik
      · exact add_sub_cancel_right _ _
      · rfl
    map_add' := fun y₁ y₂ ↦ by
      ext i
      dsimp only [Pi.add_apply]
      by_cases hik : l ≤ i ∧ i.1 + 1 < k.1
      · simp only [dite_eq_left hik, map_add, Submodule.coe_add]
        abel
      · simp only [dite_eq_right hik]
    map_smul' := fun c y ↦ by
      ext i
      dsimp only [Pi.smul_apply]
      by_cases hik : l ≤ i ∧ i.1 + 1 < k.1
      · simp only [dite_eq_left hik, map_smul, Submodule.coe_smul,
          RingHom.id_apply, smul_sub]
      · simp only [dite_eq_right hik, RingHom.id_apply]
    continuous_toFun := continuous_pi fun i ↦ by
      by_cases hik : l ≤ i ∧ i.1 + 1 < k.1
      · simp only [dite_eq_left hik]
        exact (continuous_apply i).sub
          (continuous_subtype_val.comp ((K' i hik.1 _).continuous.comp extractUk.continuous))
      · simp only [dite_eq_right hik]
        exact continuous_apply i
    continuous_invFun := continuous_pi fun i ↦ by
      by_cases hik : l ≤ i ∧ i.1 + 1 < k.1
      · simp only [dite_eq_left hik]
        exact (continuous_apply i).add
          (continuous_subtype_val.comp ((K' i hik.1 _).continuous.comp extractUk.continuous))
      · simp only [dite_eq_right hik]
        exact continuous_apply i }

private lemma colShearEquiv_symm_apply
    {n : ℕ} {X : Fin n → Type*}
    [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℂ (X i)]
    (D : ∀ i : Fin n, X i →L[ℂ] X i) (μ : ℂ) (l k : Fin n) (hlk : l < k)
    (R' : ∀ i : Fin n, Submodule ℂ (X i))
    (hR' : ∀ i : Fin n, (D i - μ • 1).range.IsTopCompl (R' i))
    (K' : ∀ (i : Fin n), l ≤ i → i < k → (D k - μ • 1).ker →L[ℂ] R' i)
    (L' : R' ⟨k.1 - 1, by omega⟩ →L[ℂ] (D k - μ • 1).ker)
    (z : ∀ i : Fin n, X i) (i : Fin n) :
    (colShearEquiv D μ l k hlk R' hR' K' L').symm z i =
      if hik : l ≤ i ∧ i.1 + 1 < k.1 then
        z i + (K' i hik.1 (Fin.lt_def.mpr (by omega))
          (L' ((R' ⟨k.1 - 1, by omega⟩).projectionOntoL (D ⟨k.1 - 1, by omega⟩ - μ • 1).range
            (hR' ⟨k.1 - 1, by omega⟩).symm (z ⟨k.1 - 1, by omega⟩))) : X i)
      else z i :=
  rfl

private lemma cofg_range_chainAndColPerturbation
    {n : ℕ} {X : Fin n → Type*}
    [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℂ (X i)]
    (D : ∀ i : Fin n, X i →L[ℂ] X i) (μ : ℂ) (l k : Fin n) (hlk : l < k)
    (h_fred_lt : ∀ i : Fin n, i < l → (D i - μ • 1).IsFredholm)
    (h_coker_k : (D k - μ • 1).range.CoFG)
    (h_fred_gt : ∀ i : Fin n, k < i → (D i - μ • 1).IsFredholm)
    (M : ∀ i : Fin n, Submodule ℂ (X i))
    (R' : ∀ i : Fin n, Submodule ℂ (X i))
    (hM : ∀ i : Fin n, (D i - μ • 1).ker.IsTopCompl (M i))
    (hR' : ∀ i : Fin n, (D i - μ • 1).range.IsTopCompl (R' i))
    (K : ∀ (i : Fin n) (hi : i.1 + 1 < n), l ≤ i → i.1 + 1 < k.1 →
      (D ⟨i.1 + 1, hi⟩ - μ • 1).ker →L[ℂ] R' i)
    (hK_cofg : ∀ (i : Fin n) (hi : i.1 + 1 < n) (hli : l ≤ i) (hik : i.1 + 1 < k.1),
      (K i hi hli hik).range.CoFG)
    (K' : ∀ (i : Fin n), l ≤ i → i < k → (D k - μ • 1).ker →L[ℂ] R' i)
    (hK'_left : ∀ (i : Fin n) (hli : l ≤ i) (hik : i < k),
      (K' i hli hik).HasLeftInverse)
    (hK'_cofg : ∀ (i : Fin n) (hli : l ≤ i) (hik : i < k),
      (K' i hli hik).range.CoFG) :
    (upperTriangularOp (fun i ↦ D i - μ • 1)
      (chainAndColPerturbation D μ l k M R' hM hR' K K')).range.CoFG := by
  let P : ∀ i : Fin n, X i →L[ℂ] X i := fun i ↦ D i - μ • 1
  let A := chainAndColPerturbation D μ l k M R' hM hR' K K'
  change (upperTriangularOp P A).range.CoFG
  let k1 : Fin n := ⟨k.1 - 1, by omega⟩
  have hlk1 : l ≤ k1 := Fin.le_def.mpr (by dsimp [k1]; omega)
  have hk1_lt : k1 < k := Fin.lt_def.mpr (by dsimp [k1]; omega)
  obtain ⟨L', hL'⟩ := hK'_left k1 hlk1 hk1_lt
  let Ψ := colShearEquiv D μ l k hlk R' hR' K' L'
  let W_sub : ∀ i : Fin n, Submodule ℂ (R' i) := fun i ↦
    if hil : i < l then ⊥
    else if hik1 : i.1 + 1 < k.1 then
      (K i (by omega) (not_lt.mp hil) hik1).range
    else if hik : i < k then
      (K' i (not_lt.mp hil) hik).range
    else ⊥
  let S : ∀ i : Fin n, Submodule ℂ (X i) := fun i ↦
    (P i).range ⊔ (W_sub i).map (R' i).subtype
  have hS_cofg : ∀ i : Fin n, (S i).CoFG := by
    intro i
    simp only [S, W_sub]
    split_ifs with hil hik1 hik
    · simp only [Submodule.map_bot, sup_bot_eq]
      exact (h_fred_lt i hil).hasClosedFiniteCoker.finite_coker
    · exact cofg_sup_of_cofg_in_compl (hR' i) _
        (hK_cofg i (by omega) (not_lt.mp hil) hik1)
    · exact cofg_sup_of_cofg_in_compl (hR' i) _
        (hK'_cofg i (not_lt.mp hil) hik)
    · simp only [Submodule.map_bot, sup_bot_eq]
      by_cases hik_eq : i = k
      · subst hik_eq; exact h_coker_k
      · have hgt : k < i := by
          have : k ≤ i := not_lt.mp hik
          have : i.1 ≠ k.1 := Fin.val_ne_of_ne hik_eq
          omega
        exact (h_fred_gt i hgt).hasClosedFiniteCoker.finite_coker
  have hpi_le : Submodule.pi Set.univ S ≤
      ((upperTriangularOp P A).range).map Ψ.toLinearMap := by
    intro y hy
    rw [Submodule.mem_pi] at hy
    have hy' : ∀ i : Fin n, y i ∈ (P i).range ⊔ (W_sub i).map (R' i).subtype :=
      fun i ↦ hy i (Set.mem_univ i)
    choose p hp w hw hsum_y using fun i : Fin n ↦ Submodule.mem_sup.mp (hy' i)
    choose u hu hwu using fun i : Fin n ↦ hw i
    have huk1 : u k1 ∈ (K' k1 hlk1 hk1_lt).range := by
      have h := hu k1
      simp only [W_sub, dite_eq_right (not_lt.mpr hlk1),
        dite_eq_right (by simp [k1]; omega : ¬ k1.1 + 1 < k.1), dite_eq_left hk1_lt] at h
      exact h
    let uk : (D k - μ • 1).ker := Classical.choose huk1
    have huk_spec : K' k1 hlk1 hk1_lt uk = u k1 := Classical.choose_spec huk1
    have hext_y :
        L' ((R' k1).projectionOntoL (D k1 - μ • 1).range (hR' k1).symm (y k1)) = uk := by
      have hyk1 : y k1 = p k1 + ((u k1 : R' k1) : X k1) := by
        simp only [← hsum_y k1, ← hwu k1, Submodule.coe_subtype]
      have hproj_k1 :
          (R' k1).projectionOntoL (D k1 - μ • 1).range (hR' k1).symm (y k1) = u k1 := by
        rw [hyk1, map_add, Submodule.projectionOntoL_apply_right (hR' k1).symm ⟨p k1, hp k1⟩,
          zero_add, Submodule.projectionOntoL_apply_left (hR' k1).symm (u k1)]
      rw [hproj_k1, ← huk_spec]
      exact hL' uk
    have huprev_all : ∀ (j : Fin n) (hj_mid : l.1 < j.1 ∧ j < k),
        u ⟨j.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.2⟩ ∈
          (K ⟨j.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.2⟩ (by dsimp; omega)
            (Fin.le_def.mpr (Nat.le_sub_one_of_lt hj_mid.1))
            (by have : j.1 < k.1 := hj_mid.2; dsimp; omega)).range := by
      intro j hj_mid
      have hjk_lt : j.1 < k.1 := hj_mid.2
      have h := hu ⟨j.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.2⟩
      have hnot_lt : ¬ (⟨j.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.2⟩ : Fin n) < l :=
        not_lt.mpr (Fin.le_def.mpr (Nat.le_sub_one_of_lt hj_mid.1))
      have hlt_k : (⟨j.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.2⟩ : Fin n).1 + 1 < k.1 := by
        dsimp; omega
      simp only [W_sub, dite_eq_right hnot_lt, dite_eq_left hlt_k] at h
      exact h
    let k_coord : ∀ j : Fin n, (P j).ker := fun j ↦
      if hjk : j = k then hjk ▸ uk
      else if hj_mid : l.1 < j.1 ∧ j < k then
        have hj_eq : (⟨(j.1 - 1) + 1, by omega⟩ : Fin n) = j := Fin.ext (by dsimp; omega)
        hj_eq ▸ Classical.choose (huprev_all j hj_mid)
      else 0
    let x_p : ∀ i : Fin n, X i := fun i ↦ Classical.choose (hp i)
    have hx_p : ∀ i : Fin n, P i (x_p i) = p i := fun i ↦ Classical.choose_spec (hp i)
    let m_coord : ∀ i : Fin n, M i := fun i ↦
      (M i).projectionOntoL (P i).ker (hM i).symm (x_p i)
    have hm_spec : ∀ i : Fin n, P i (m_coord i : X i) = p i := by
      intro i
      have hdecomp :=
        Submodule.projectionL_add_projectionL_eq_self (hM i).symm (x_p i)
      have hker0 :
          P i ((P i).ker.projectionOntoL (M i) (hM i) (x_p i) : X i) = 0 :=
        ((P i).ker.projectionOntoL (M i) (hM i) (x_p i)).2
      calc P i (m_coord i : X i)
          = P i (m_coord i : X i) +
              P i ((P i).ker.projectionOntoL (M i) (hM i) (x_p i) : X i) := by rw [hker0, add_zero]
        _ = P i ((m_coord i : X i) +
              ((P i).ker.projectionOntoL (M i) (hM i) (x_p i) : X i)) := by rw [← map_add]
        _ = P i (x_p i) := congrArg (P i) hdecomp
        _ = p i := hx_p i
    have hproj_coord : ∀ j : Fin n,
        (D j - μ • 1).ker.projectionOntoL (M j) (hM j)
          ((k_coord j : X j) + (m_coord j : X j)) = k_coord j := by
      intro j
      rw [map_add, Submodule.projectionOntoL_apply_left (hM j),
        Submodule.projectionOntoL_apply_right (hM j), add_zero]
    refine ⟨upperTriangularOp P A (fun j ↦ (k_coord j : X j) + (m_coord j : X j)),
      ⟨fun j ↦ (k_coord j : X j) + (m_coord j : X j), rfl⟩, ?_⟩
    apply Ψ.symm.injective
    change Ψ.symm (Ψ _) = Ψ.symm y
    rw [Ψ.symm_apply_apply]
    ext i
    dsimp only [Ψ]
    rw [upperTriangularOp_apply, colShearEquiv_symm_apply]
    have hk0 : P i (k_coord i : X i) = 0 := (k_coord i).2
    rw [map_add, hk0, zero_add, hm_spec i]
    by_cases hil : i < l
    · have hnot_li : ¬ l ≤ i := not_le.mpr hil
      rw [dite_eq_right (fun h ↦ hnot_li h.1)]
      have hsum0 : (∑ j : Fin n, if h : i < j then
          A i j h ((k_coord j : X j) + (m_coord j : X j)) else 0) = 0 := by
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        split_ifs with hij
        · simp [A, chainAndColPerturbation, dite_eq_right hnot_li]
        · rfl
      have hw0 : w i = 0 := by
        rw [← hwu i]
        have hui := hu i
        simp only [W_sub, dite_eq_left hil, Submodule.bot_coe, Set.mem_singleton_iff] at hui
        rw [hui, map_zero]
      rw [hsum0, add_zero, ← hsum_y i, hw0, add_zero]
    · have hli : l ≤ i := not_lt.mp hil
      by_cases hik1 : i.1 + 1 < k.1
      · rw [dite_eq_left ⟨hli, hik1⟩, ← hsum_y i, add_assoc]
        congr 1
        let nxt : Fin n := ⟨i.1 + 1, by omega⟩
        have hinxt : i < nxt := Fin.lt_def.mpr (Nat.lt_succ_self _)
        have hik : i < k := Fin.lt_def.mpr (by omega)
        have hnxt_ne_k : nxt ≠ k := by
          intro h; have := congrArg Fin.val h; simp [nxt] at this; omega
        have hsum_two :
            (∑ j : Fin n, if h : i < j then
              A i j h ((k_coord j : X j) + (m_coord j : X j)) else 0) =
              A i nxt hinxt ((k_coord nxt : X nxt) + (m_coord nxt : X nxt)) +
              A i k hik ((k_coord k : X k) + (m_coord k : X k)) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ nxt),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hnxt_ne_k.symm, Finset.mem_univ k⟩)]
          simp only [hinxt, hik, ↓reduceDIte]
          have hrest0 :
              (∑ j ∈ (Finset.univ.erase nxt).erase k,
                if h : i < j then A i j h ((k_coord j : X j) + (m_coord j : X j)) else 0) = 0 := by
            refine Finset.sum_eq_zero fun j hj ↦ ?_
            have hjk : j ≠ k := (Finset.mem_erase.mp hj).1
            have hjnxt : j ≠ nxt := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
            split_ifs with hij
            · have hj_succ : j.1 ≠ i.1 + 1 := by
                intro h; apply hjnxt; ext; simp only [nxt]; exact h
              simp [A, chainAndColPerturbation, dite_eq_right hjk, dite_eq_right hj_succ]
            · rfl
          rw [hrest0, add_zero]
        rw [hsum_two]
        have hk_k : k_coord k = uk := by simp [k_coord]
        have hk_nxt : A i nxt hinxt ((k_coord nxt : X nxt) + (m_coord nxt : X nxt)) = w i := by
          have hmid : l.1 < nxt.1 ∧ nxt < k := ⟨by simp [nxt]; omega, Fin.lt_def.mpr hik1⟩
          simp only [A, chainAndColPerturbation, dite_eq_right hnxt_ne_k,
            nxt, dite_true, dite_eq_left hli, dite_eq_left hik1, blockEntry_apply, hproj_coord]
          have hui : u i ∈ (K i (by omega) hli hik1).range := by
            have h := hu i
            simp only [W_sub, dite_eq_right hil, dite_eq_left hik1] at h
            exact h
          have hchoose_eq : ∀ (a b : Fin n) (hab : a = b)
              (hia : a.1 + 1 < n) (hib : b.1 + 1 < n)
              (hla : l ≤ a) (hlb : l ≤ b)
              (hka : a.1 + 1 < k.1) (hkb : b.1 + 1 < k.1)
              (hua : u a ∈ (K a hia hla hka).range)
              (hub : u b ∈ (K b hib hlb hkb).range)
              (hsucc : (⟨b.1 + 1, hib⟩ : Fin n) = ⟨a.1 + 1, hia⟩),
              hsucc ▸ Classical.choose hub = Classical.choose hua := by
            intro a b hab; subst hab; intro _ _ _ _ _ _ _ _ _; rfl
          have hk_nxt_val : k_coord nxt = Classical.choose hui := by
            simp only [k_coord, dite_eq_right hnxt_ne_k, dite_eq_left hmid]
            have hprev_eq :
                (⟨nxt.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) nxt.2⟩ : Fin n) = i := by
              ext; simp [nxt]
            exact hchoose_eq i _ hprev_eq.symm (by omega) (by dsimp; omega)
              hli (Fin.le_def.mpr (Nat.le_sub_one_of_lt hmid.1))
              hik1 (by have : nxt.1 < k.1 := hmid.2; dsimp; omega)
              hui (huprev_all nxt hmid) (Fin.ext (by simp [nxt]))
          rw [hk_nxt_val]
          calc ((K i (by omega) hli hik1 (Classical.choose hui) : R' i) : X i)
              = ((u i : R' i) : X i) := congrArg Subtype.val (Classical.choose_spec hui)
            _ = w i := hwu i
        have hcol_k : A i k hik ((k_coord k : X k) + (m_coord k : X k)) =
            (K' i hli hik uk : X i) := by
          simp only [A, chainAndColPerturbation, dite_true, dite_eq_left hli,
            blockEntry_apply, hproj_coord]
          rw [hk_k]
        rw [hk_nxt, hcol_k]
        exact congrArg (fun u ↦ w i + (K' i hli hik u : X i)) hext_y.symm
      · rw [dite_eq_right (fun h ↦ hik1 h.2)]
        by_cases hik : i < k
        · have hik1_eq : i = k1 := by ext; simp [k1]; omega
          have hsum_single :
              (∑ j : Fin n, if h : i < j then
                A i j h ((k_coord j : X j) + (m_coord j : X j)) else 0) =
                A i k hik ((k_coord k : X k) + (m_coord k : X k)) := by
            rw [Finset.sum_eq_single k]
            · simp [hik]
            · intro j _ hjk
              split_ifs with hij
              · have hj_succ : j.1 ≠ i.1 + 1 := by
                  intro h; apply hjk; ext; omega
                simp [A, chainAndColPerturbation, dite_eq_right hjk, dite_eq_right hj_succ]
              · rfl
            · intro hmem; exact absurd (Finset.mem_univ _) hmem
          have hk_k : k_coord k = uk := by simp [k_coord]
          rw [hsum_single]
          simp only [A, chainAndColPerturbation, dite_true, dite_eq_left hli,
            blockEntry_apply, hproj_coord]
          rw [hk_k]
          have hw_eq : (K' i hli hik uk : X i) = w i := by
            rcases hik1_eq with rfl
            rw [congrArg Subtype.val huk_spec]
            exact hwu k1
          rw [hw_eq, hsum_y i]
        · have hki : k ≤ i := not_lt.mp hik
          have hnot_succ_lt : ¬ i.1 + 1 < k.1 := by
            have hki' : k.1 ≤ i.1 := Fin.le_def.mp hki
            omega
          have hsum0 : (∑ j : Fin n, if h : i < j then
              A i j h ((k_coord j : X j) + (m_coord j : X j)) else 0) = 0 := by
            refine Finset.sum_eq_zero fun j _ ↦ ?_
            split_ifs with hij
            · have hjk : j ≠ k := by intro h; subst h; exact not_lt.mpr hki hij
              simp [A, chainAndColPerturbation, dite_eq_right hjk, dite_eq_right hnot_succ_lt]
            · rfl
          have hw0 : w i = 0 := by
            rw [← hwu i]
            have hui := hu i
            simp only [W_sub, dite_eq_right hil, dite_eq_right hik1, dite_eq_right hik,
              Submodule.bot_coe, Set.mem_singleton_iff] at hui
            rw [hui, map_zero]
          rw [hsum0, add_zero, ← hsum_y i, hw0, add_zero]
  let qPi : (∀ i : Fin n, X i) →ₗ[ℂ] (∀ i : Fin n, X i ⧸ S i) :=
    LinearMap.pi fun i ↦ (S i).mkQ.comp (LinearMap.proj i)
  have hqPi_ker : LinearMap.ker qPi = Submodule.pi Set.univ S := by
    ext x
    simp [qPi, LinearMap.mem_ker, Submodule.mem_pi, funext_iff]
  have : ∀ i : Fin n, FiniteDimensional ℂ (X i ⧸ S i) := hS_cofg
  have : FiniteDimensional ℂ ((∀ i : Fin n, X i) ⧸ LinearMap.ker qPi) :=
    FiniteDimensional.of_injective
      ((LinearMap.range qPi).subtype.comp (LinearMap.quotKerEquivRange qPi).toLinearMap)
      ((Submodule.subtype_injective _).comp (LinearMap.quotKerEquivRange qPi).injective)
  have : (Submodule.pi Set.univ S).CoFG :=
    (Submodule.Quotient.equiv (LinearMap.ker qPi) (Submodule.pi Set.univ S)
      (LinearEquiv.refl ℂ _) (by simpa using hqPi_ker)).finiteDimensional
  have : (((upperTriangularOp P A).range).map Ψ.toLinearMap).CoFG := by
    let q : ((∀ i : Fin n, X i) ⧸ Submodule.pi Set.univ S) →ₗ[ℂ]
        ((∀ i : Fin n, X i) ⧸ ((upperTriangularOp P A).range).map Ψ.toLinearMap) :=
      Submodule.factor hpi_le
    exact Module.Finite.of_surjective q (Submodule.factor_surjective hpi_le)
  exact (Submodule.Quotient.equiv _ _ Ψ.toLinearEquiv rfl).symm.finiteDimensional

/-- Constructive superdiagonal-plus-column-$k$ perturbation for Theorems 3.5 and 3.7:
given indices $l < k$ with $D_i - \mu I$ Fredholm for $i < l$ and $i > k$,
$\alpha(D_l - \mu I) < \infty$, $\beta(D_k - \mu I) < \infty$, all $D_i - \mu I$ satisfying the
complements condition, and strong embeddings on the superdiagonal ($l \le i < k - 1$) and into
column $k$ ($l \le i < k$), there exists $A \in \mathcal{B}_n$ such that
$T_n^d(A) - \mu I$ is Fredholm. -/
theorem exists_isFredholm_chain_and_col
    {n : ℕ} (_hn : 0 < n) {X : Fin n → Type*}
    [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℂ (X i)] [∀ i, CompleteSpace (X i)]
    (D : ∀ i : Fin n, X i →L[ℂ] X i) (μ : ℂ)
    (h_comp : ∀ i : Fin n, SatisfiesComplementsCond (D i - μ • 1))
    (l k : Fin n) (hlk : l < k)
    (h_fred_lt : ∀ i : Fin n, i < l → (D i - μ • 1).IsFredholm)
    (h_ker_l : FiniteDimensional ℂ (D l - μ • 1).ker)
    (h_coker_k : (D k - μ • 1).range.CoFG)
    (h_fred_gt : ∀ i : Fin n, k < i → (D i - μ • 1).IsFredholm)
    (J : ∀ (i : Fin n) (hi : i.1 + 1 < n),
      l ≤ i → i.1 + 1 < k.1 →
        (D ⟨i.1 + 1, hi⟩ - μ • 1).ker →L[ℂ] (X i ⧸ (D i - μ • 1).range))
    (hJ_strong : ∀ (i : Fin n) (hi : i.1 + 1 < n) (hli : l ≤ i) (hik : i.1 + 1 < k.1),
      (J i hi hli hik).HasLeftInverse ∧ (J i hi hli hik).range.CoFG)
    (J' : ∀ (i : Fin n), l ≤ i → i < k →
      (D k - μ • 1).ker →L[ℂ] (X i ⧸ (D i - μ • 1).range))
    (hJ'_strong : ∀ (i : Fin n) (hli : l ≤ i) (hik : i < k),
      (J' i hli hik).HasLeftInverse ∧ (J' i hli hik).range.CoFG) :
    ∃ A : UpperTriangularTuple X,
      (shiftOp (upperTriangularOp D A) μ).IsFredholm := by
  let P : ∀ i : Fin n, X i →L[ℂ] X i := fun i ↦ D i - μ • 1
  choose M hM using fun i : Fin n ↦ (h_comp i).1.exists_isTopCompl
  choose R' hR' using fun i : Fin n ↦ (h_comp i).2.2.exists_isTopCompl
  let qR : ∀ i : Fin n, R' i ≃L[ℂ] (X i ⧸ (D i - μ • 1).range) := fun i ↦
    have : IsClosed ((D i - μ • 1).range : Set (X i)) := (h_comp i).2.1
    ((D i - μ • 1).range.quotientEquivOfIsTopCompl (R' i) (hR' i)).symm
  let K : ∀ (i : Fin n) (hi : i.1 + 1 < n), l ≤ i → i.1 + 1 < k.1 →
      (D ⟨i.1 + 1, hi⟩ - μ • 1).ker →L[ℂ] R' i :=
    fun i hi hli hik ↦ (qR i).symm.toContinuousLinearMap.comp (J i hi hli hik)
  let K' : ∀ (i : Fin n), l ≤ i → i < k → (D k - μ • 1).ker →L[ℂ] R' i :=
    fun i hli hik ↦ (qR i).symm.toContinuousLinearMap.comp (J' i hli hik)
  have hK_left : ∀ (i : Fin n) (hi : i.1 + 1 < n) (hli : l ≤ i) (hik : i.1 + 1 < k.1),
      (K i hi hli hik).HasLeftInverse := by
    intro i hi hli hik
    obtain ⟨L, hL⟩ := (hJ_strong i hi hli hik).1
    refine ⟨L.comp (qR i).toContinuousLinearMap, fun u ↦ ?_⟩
    change L (qR i ((qR i).symm (J i hi hli hik u))) = u
    rw [(qR i).apply_symm_apply, hL]
  have hK_cofg : ∀ (i : Fin n) (hi : i.1 + 1 < n) (hli : l ≤ i) (hik : i.1 + 1 < k.1),
      (K i hi hli hik).range.CoFG := by
    intro i hi hli hik
    have hmap : (K i hi hli hik).range.map ((qR i).toLinearEquiv.toLinearMap :
        R' i →ₗ[ℂ] (X i ⧸ (D i - μ • 1).range)) = (J i hi hli hik).range := by
      ext z
      simp only [Submodule.mem_map, LinearMap.mem_range, coe_coe,
        LinearEquiv.coe_coe, ContinuousLinearEquiv.coe_toLinearEquiv]
      refine ⟨?_, fun ⟨u, hu⟩ ↦ ⟨K i hi hli hik u, ⟨u, rfl⟩, ?_⟩⟩
      · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
        exact ⟨u, ((qR i).apply_symm_apply _).symm⟩
      · change qR i ((qR i).symm (J i hi hli hik u)) = z
        rw [(qR i).apply_symm_apply, hu]
    have : FiniteDimensional ℂ ((X i ⧸ (D i - μ • 1).range) ⧸ (J i hi hli hik).range) :=
      (hJ_strong i hi hli hik).2
    exact (Submodule.Quotient.equiv _ _ (qR i).toLinearEquiv hmap).symm.finiteDimensional
  have hK'_left : ∀ (i : Fin n) (hli : l ≤ i) (hik : i < k),
      (K' i hli hik).HasLeftInverse := by
    intro i hli hik
    obtain ⟨L, hL⟩ := (hJ'_strong i hli hik).1
    refine ⟨L.comp (qR i).toContinuousLinearMap, fun u ↦ ?_⟩
    change L (qR i ((qR i).symm (J' i hli hik u))) = u
    rw [(qR i).apply_symm_apply, hL]
  have hK'_cofg : ∀ (i : Fin n) (hli : l ≤ i) (hik : i < k),
      (K' i hli hik).range.CoFG := by
    intro i hli hik
    have hmap : (K' i hli hik).range.map ((qR i).toLinearEquiv.toLinearMap :
        R' i →ₗ[ℂ] (X i ⧸ (D i - μ • 1).range)) = (J' i hli hik).range := by
      ext z
      simp only [Submodule.mem_map, LinearMap.mem_range, coe_coe,
        LinearEquiv.coe_coe, ContinuousLinearEquiv.coe_toLinearEquiv]
      refine ⟨?_, fun ⟨u, hu⟩ ↦ ⟨K' i hli hik u, ⟨u, rfl⟩, ?_⟩⟩
      · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
        exact ⟨u, ((qR i).apply_symm_apply _).symm⟩
      · change qR i ((qR i).symm (J' i hli hik u)) = z
        rw [(qR i).apply_symm_apply, hu]
    have : FiniteDimensional ℂ ((X i ⧸ (D i - μ • 1).range) ⧸ (J' i hli hik).range) :=
      (hJ'_strong i hli hik).2
    exact (Submodule.Quotient.equiv _ _ (qR i).toLinearEquiv hmap).symm.finiteDimensional
  let A : UpperTriangularTuple X := chainAndColPerturbation D μ l k M R' hM hR' K K'
  refine ⟨A, ?_⟩
  have hshift : shiftOp (upperTriangularOp D A) μ = -(upperTriangularOp P A) := by
    ext x i; simp [P, shiftOp_apply, upperTriangularOp_apply]; abel
  rw [hshift]
  suffices hfredP : (upperTriangularOp P A).IsFredholm from hfredP.neg
  exact ContinuousLinearMap.IsFredholm.of_finite_ker_coker _
    (finiteDimensional_ker_chainAndColPerturbation D μ l k hlk
      h_fred_lt h_ker_l h_fred_gt M R' hM hR' K hK_left K' hK'_left)
    (cofg_range_chainAndColPerturbation D μ l k hlk
      h_fred_lt h_coker_k h_fred_gt M R' hM hR' K hK_cofg K' hK'_left hK'_cofg)

end ConstructiveBuilders

end Papers.arxiv_2108_12310
