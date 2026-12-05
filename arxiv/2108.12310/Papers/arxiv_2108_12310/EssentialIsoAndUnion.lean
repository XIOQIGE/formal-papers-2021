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

public import Papers.arxiv_2108_12310.EssentialPerturbations

/-!
# Essential Spectrum Intersections Up to Finite-Dimensional Subspaces and Union Criteria

This module formalizes Theorem 3.7, Corollary 3.8, and Subsection 3.1 (Corollaries 3.9–3.11) of
`arXiv:2108.12310` (Sarajlija, *"Intersections of various spectra of operator matrices"*):

- `Papers.arxiv_2108_12310.exists_isFredholm_of_isIsoUpToFiniteDim`:
  isomorphism up to finite-dimensional subspaces $E \cong F\ (\mathrm{u.f.d.s.})$ yields a
  Fredholm operator $K : E \to_L[\mathbb{C}] F$.
- `Papers.arxiv_2108_12310.essentialSpectrum_iInter_upperTriangularOp_of_isIsoUpToFiniteDim`
  (Theorem 3.7): characterization of $\bigcap_{A \in \mathcal{B}_n} \sigma_e(T_n^d(A))$ when
  $\ker(D_k - \mu I) \cong X_j / \mathcal{R}(D_j - \mu I)\ (\mathrm{u.f.d.s.})$ for all $j < k$.
- `essentialSpectrum_iInter_upperTriangularOp_of_isRelativelyRegular_and_isIsoUpToFiniteDim`
  (Corollary 3.8): specialization to relatively regular diagonal shifts $D_i - \mu I$.
- `Papers.arxiv_2108_12310.forall_leftEssentialSpectrum_upperTriangularOp_eq_iUnion_iff`
  (Corollary 3.9): necessary and sufficient condition for
  $\sigma_{le}(T_n^d(A)) = \bigcup_{k=0}^{n-1} \sigma_{le}(D_k)$ for all $A \in \mathcal{B}_n$.
- `Papers.arxiv_2108_12310.forall_rightEssentialSpectrum_upperTriangularOp_eq_iUnion_iff`
  (Corollary 3.10): necessary and sufficient condition for
  $\sigma_{re}(T_n^d(A)) = \bigcup_{k=0}^{n-1} \sigma_{re}(D_k)$ for all $A \in \mathcal{B}_n$.
- `Papers.arxiv_2108_12310.forall_essentialSpectrum_upperTriangularOp_eq_iUnion_iff`
  (Corollary 3.11): necessary and sufficient condition for
  $\sigma_e(T_n^d(A)) = \bigcup_{k=0}^{n-1} \sigma_e(D_k)$ for all $A \in \mathcal{B}_n$.
-/

@[expose] public section

namespace Papers.arxiv_2108_12310

open ContinuousLinearMap Filter Module Submodule Topology

/-! ### 1. Fredholm Operators from Isomorphisms Up to Finite-Dimensional Subspaces -/

section IsoUpToFiniteDim

/-- If $E \cong F\ (\mathrm{u.f.d.s.})$, then there exists a Fredholm bounded linear operator
$K : E \to_L[\mathbb{C}] F$. -/
theorem exists_isFredholm_of_isIsoUpToFiniteDim
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (h : IsIsoUpToFiniteDim E F) :
    ∃ K : E →L[ℂ] F, K.IsFredholm := by
  obtain ⟨E₀, F₁, F₀, F₂, hE, hF, hF₁_fin, hF₂_fin, ⟨e⟩⟩ := h
  let K : E →L[ℂ] F :=
    F₀.subtypeL.comp (e.toContinuousLinearMap.comp (E₀.projectionOntoL F₁ hE))
  have hker : K.ker = F₁ := by
    ext x
    simp only [LinearMap.mem_ker, coe_coe, K, ContinuousLinearMap.comp_apply,
      Submodule.coe_subtypeL]
    refine ⟨fun h0 ↦ ?_, fun hx ↦ ?_⟩
    · have h0' : e (E₀.projectionOntoL F₁ hE x) = 0 := Subtype.ext h0
      have hproj0 : E₀.projectionOntoL F₁ hE x = 0 := e.map_eq_zero_iff.mp h0'
      have hdecomp := Submodule.projectionL_add_projectionL_eq_self hE x
      change (E₀.projectionOntoL F₁ hE x : E) + (F₁.projectionOntoL E₀ hE.symm x : E) = x at hdecomp
      rw [hproj0, Submodule.coe_zero, zero_add] at hdecomp
      rw [← hdecomp]
      exact (F₁.projectionOntoL E₀ hE.symm x).2
    · rw [Submodule.projectionOntoL_apply_right hE ⟨x, hx⟩, map_zero]
      rfl
  have hrange : K.range = F₀ := by
    ext y
    simp only [LinearMap.mem_range, coe_coe, K, ContinuousLinearMap.comp_apply,
      Submodule.coe_subtypeL]
    refine ⟨?_, fun hy ↦ ⟨(e.symm ⟨y, hy⟩ : E), ?_⟩⟩
    · rintro ⟨x, rfl⟩
      exact (e (E₀.projectionOntoL F₁ hE x)).2
    · change (e (E₀.projectionOntoL F₁ hE (e.symm ⟨y, hy⟩ : E)) : F) = y
      rw [Submodule.projectionOntoL_apply_left hE, e.apply_symm_apply]
  have hker_fin : FiniteDimensional ℂ K.ker := by
    rw [hker]
    exact hF₁_fin
  have hcoker_fin : K.range.CoFG := by
    unfold Submodule.CoFG
    rw [hrange]
    exact (F₀.quotientEquivOfIsCompl F₂ hF.isCompl).symm.finiteDimensional
  exact ⟨K, ContinuousLinearMap.IsFredholm.of_finite_ker_coker K hker_fin hcoker_fin⟩

private lemma eq_zero_of_add_mem_of_isCompl_aux {F : Type*}
    [AddCommGroup F] [Module ℂ F] {R R' : Submodule ℂ F}
    (h : IsCompl R R') {r r' : F} (hr : r ∈ R) (hr' : r' ∈ R') (hsum : r + r' = 0) :
    r = 0 ∧ r' = 0 := by
  have hr_eq : r = -r' := eq_neg_of_add_eq_zero_left hsum
  have hmem : r ∈ R ⊓ R' := ⟨hr, hr_eq ▸ R'.neg_mem hr'⟩
  rw [h.inf_eq_bot, Submodule.mem_bot] at hmem
  rw [hmem] at hr_eq
  exact ⟨hmem, neg_eq_zero.mp hr_eq.symm⟩

private lemma cofg_sup_of_cofg_compl {F : Type*}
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

private noncomputable def fredholmChainAndColPerturbation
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

private lemma finiteDimensional_ker_fredholmChainAndColPerturbation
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
    (hK_ker_fin : ∀ (i : Fin n) (hi : i.1 + 1 < n) (hli : l ≤ i) (hik : i.1 + 1 < k.1),
      FiniteDimensional ℂ (K i hi hli hik).ker)
    (K' : ∀ (i : Fin n), l ≤ i → i < k → (D k - μ • 1).ker →L[ℂ] R' i)
    (hK'_ker_fin : ∀ (i : Fin n) (hli : l ≤ i) (hik : i < k),
      FiniteDimensional ℂ (K' i hli hik).ker) :
    FiniteDimensional ℂ
      (upperTriangularOp (fun i ↦ D i - μ • 1)
        (fredholmChainAndColPerturbation D μ l k M R' hM hR' K K')).ker := by
  let P : ∀ i : Fin n, X i →L[ℂ] X i := fun i ↦ D i - μ • 1
  let A := fredholmChainAndColPerturbation D μ l k M R' hM hR' K K'
  change FiniteDimensional ℂ (upperTriangularOp P A).ker
  have hA_mem_R' : ∀ (i : Fin n) (x : ∀ j : Fin n, X j),
      (∑ j : Fin n, if h : i < j then A i j h (x j) else 0) ∈ R' i := by
    intro i x
    refine Submodule.sum_mem (R' i) fun j _ ↦ ?_
    split_ifs with hij
    · simp only [A, fredholmChainAndColPerturbation]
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
    exact (eq_zero_of_add_mem_of_isCompl_aux (hR' i).isCompl
      ⟨x.1 i, rfl⟩ (hA_mem_R' i x.1) hx0).1
  let k1 : Fin n := ⟨k.1 - 1, by omega⟩
  have hlk1 : l ≤ k1 := by simp [k1, Fin.le_def]; omega
  have hk1_lt : k1 < k := by simp [k1, Fin.lt_def]; omega
  let ψ₀ : (upperTriangularOp P A).ker →ₗ[ℂ] (K' k1 hlk1 hk1_lt).ker :=
    { toFun := fun x ↦ ⟨⟨x.1 k, hker_mem_P x k⟩, by
        have hxk1 : upperTriangularOp P A x.1 k1 = 0 := congrFun x.2 k1
        simp only [upperTriangularOp_apply] at hxk1
        obtain ⟨_, hR'_0⟩ := eq_zero_of_add_mem_of_isCompl_aux (hR' k1).isCompl
          ⟨x.1 k1, rfl⟩ (hA_mem_R' k1 x.1) hxk1
        have hsum_single :
            (∑ j : Fin n, if h : k1 < j then A k1 j h (x.1 j) else 0) =
              A k1 k hk1_lt (x.1 k) := by
          rw [Finset.sum_eq_single k]
          · simp [hk1_lt]
          · intro j _ hjk
            split_ifs with hk1j
            · have hj_succ : j.1 ≠ k1.1 + 1 := by
                intro h; apply hjk; ext; simp [k1] at h ⊢; omega
              simp [A, fredholmChainAndColPerturbation, dite_eq_right hjk, dite_eq_right hj_succ]
            · rfl
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        rw [hsum_single] at hR'_0
        dsimp only [A] at hR'_0
        rw [fredholmChainAndColPerturbation, dite_eq_left rfl, dite_eq_left hlk1,
          blockEntry_of_mem_ker _ _ _ ⟨x.1 k, hker_mem_P x k⟩] at hR'_0
        exact Subtype.ext hR'_0⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let prev : Fin (k.1 - 1 - l.1) → Fin n := fun i ↦ ⟨l.1 + i.1, by omega⟩
  let idx : Fin (k.1 - 1 - l.1) → Fin n := fun i ↦ ⟨l.1 + i.1 + 1, by omega⟩
  have hprev_hi : ∀ i : Fin (k.1 - 1 - l.1), (prev i).1 + 1 < n := fun i ↦ by dsimp [prev]; omega
  have hprev_li : ∀ i : Fin (k.1 - 1 - l.1), l ≤ prev i := fun i ↦
    Fin.le_def.mpr (by dsimp [prev]; omega)
  have hprev_ik : ∀ i : Fin (k.1 - 1 - l.1), (prev i).1 + 1 < k.1 := fun i ↦ by
    dsimp [prev]; omega
  have hprevk : ∀ i : Fin (k.1 - 1 - l.1), prev i < k := fun i ↦
    Fin.lt_def.mpr (by dsimp [prev]; omega)
  have hidx_eq : ∀ i : Fin (k.1 - 1 - l.1), idx i = ⟨(prev i).1 + 1, hprev_hi i⟩ := fun i ↦ by
    ext; dsimp [idx, prev]
  let midKerMap : ∀ i : Fin (k.1 - 1 - l.1),
      (upperTriangularOp P A).ker →ₗ[ℂ]
        (P ⟨(prev i).1 + 1, hprev_hi i⟩).ker := fun i ↦
    { toFun := fun x ↦
        castKer P (hidx_eq i) ⟨x.1 (idx i), hker_mem_P x (idx i)⟩
      map_add' := fun x₁ x₂ ↦
        (castKer P (hidx_eq i)).map_add
          ⟨x₁.1 (idx i), hker_mem_P x₁ (idx i)⟩ ⟨x₂.1 (idx i), hker_mem_P x₂ (idx i)⟩
      map_smul' := fun c x ↦
        (castKer P (hidx_eq i)).map_smul
          c ⟨x.1 (idx i), hker_mem_P x (idx i)⟩ }
  let jointMap : ∀ i : Fin (k.1 - 1 - l.1),
      ((K' k1 hlk1 hk1_lt).ker × (P ⟨(prev i).1 + 1, hprev_hi i⟩).ker) →ₗ[ℂ]
        R' (prev i) := fun i ↦
    (K (prev i) (hprev_hi i) (hprev_li i) (hprev_ik i)).toLinearMap.comp (LinearMap.snd _ _ _) +
      ((K' (prev i) (hprev_li i) (hprevk i)).toLinearMap.comp
        ((K' k1 hlk1 hk1_lt).ker.subtype.comp (LinearMap.fst _ _ _)))
  let φ : (upperTriangularOp P A).ker →ₗ[ℂ]
      ((K' k1 hlk1 hk1_lt).ker ×
       (∀ i : Fin (l.1 + 1), (P ⟨i.1, by omega⟩).ker) ×
       (∀ i : Fin (k.1 - 1 - l.1), (jointMap i).ker) ×
       (∀ i : Fin (n - 1 - k.1), (P ⟨k.1 + 1 + i.1, by omega⟩).ker)) :=
    { toFun := fun x ↦
        (ψ₀ x,
         fun i ↦ ⟨x.1 ⟨i.1, by omega⟩, hker_mem_P x _⟩,
         fun i ↦ ⟨(ψ₀ x, midKerMap i x), by
           have hx_prev : upperTriangularOp P A x.1 (prev i) = 0 := congrFun x.2 (prev i)
           simp only [upperTriangularOp_apply] at hx_prev
           obtain ⟨_, hR'_0⟩ := eq_zero_of_add_mem_of_isCompl_aux (hR' (prev i)).isCompl
             ⟨x.1 (prev i), rfl⟩ (hA_mem_R' (prev i) x.1) hx_prev
           have hiprev : prev i < idx i := Fin.lt_def.mpr (by dsimp [prev, idx]; omega)
           have hidx_ne_k : idx i ≠ k := by
             intro h; have := congrArg Fin.val h; dsimp [idx] at this; omega
           have hsum_two :
               (∑ j : Fin n, if h : prev i < j then A (prev i) j h (x.1 j) else 0) =
                 A (prev i) (idx i) hiprev (x.1 (idx i)) +
                 A (prev i) k (hprevk i) (x.1 k) := by
             rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (idx i)),
               ← Finset.add_sum_erase _ _
                 (Finset.mem_erase.mpr ⟨hidx_ne_k.symm, Finset.mem_univ k⟩)]
             simp only [hiprev, hprevk i, ↓reduceDIte]
             have hrest0 :
                 (∑ j ∈ (Finset.univ.erase (idx i)).erase k,
                   if h : prev i < j then A (prev i) j h (x.1 j) else 0) = 0 := by
               refine Finset.sum_eq_zero fun j hj ↦ ?_
               have hjk : j ≠ k := (Finset.mem_erase.mp hj).1
               have hjidx : j ≠ idx i := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
               split_ifs with hij
               · have hj_succ : j.1 ≠ (prev i).1 + 1 := by
                   intro h; apply hjidx; ext; dsimp [idx, prev]; exact h
                 simp [A, fredholmChainAndColPerturbation, dite_eq_right hjk, dite_eq_right hj_succ]
               · rfl
             rw [hrest0, add_zero]
           rw [hsum_two] at hR'_0
           have hsucc : (idx i).1 = (prev i).1 + 1 := by dsimp [idx, prev]
           have hA_idx : A (prev i) (idx i) hiprev (x.1 (idx i)) =
               (K (prev i) (hprev_hi i) (hprev_li i) (hprev_ik i) (midKerMap i x) :
                 X (prev i)) := by
             dsimp only [A, fredholmChainAndColPerturbation]
             rw [dite_eq_right hidx_ne_k, dite_eq_left hsucc,
               dite_eq_left (hprev_li i), dite_eq_left (hprev_ik i)]
             exact blockEntry_castKer P M R' hM hR' (hidx_eq i)
               (K (prev i) (hprev_hi i) (hprev_li i) (hprev_ik i))
               ⟨x.1 (idx i), hker_mem_P x (idx i)⟩
           have hA_k :
               A (prev i) k (hprevk i) (x.1 k) =
                 (K' (prev i) (hprev_li i) (hprevk i) (ψ₀ x).1 : X (prev i)) := by
             dsimp only [A, fredholmChainAndColPerturbation]
             rw [dite_eq_left rfl, dite_eq_left (hprev_li i)]
             exact blockEntry_of_mem_ker (hM k) (hR' (prev i)) _ (ψ₀ x).1
           rw [hA_idx, hA_k, ← Submodule.coe_add, Submodule.coe_eq_zero] at hR'_0
           simp only [LinearMap.mem_ker, jointMap, LinearMap.add_apply, LinearMap.comp_apply,
             LinearMap.snd_apply, LinearMap.fst_apply, Submodule.coe_subtype, coe_coe]
           exact hR'_0⟩,
         fun i ↦ ⟨x.1 ⟨k.1 + 1 + i.1, by omega⟩, hker_mem_P x _⟩)
      map_add' := fun x₁ x₂ ↦ by
        refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ ?_))
        · funext i; exact Subtype.ext rfl
        · funext i; exact Subtype.ext (Prod.ext rfl ((midKerMap i).map_add x₁ x₂))
        · funext i; exact Subtype.ext rfl
      map_smul' := fun c x ↦ by
        refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ ?_))
        · funext i; exact Subtype.ext rfl
        · funext i; exact Subtype.ext (Prod.ext rfl ((midKerMap i).map_smul c x))
        · funext i; exact Subtype.ext rfl }
  have hφ_inj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hψ0 : ψ₀ x = 0 := congrArg Prod.fst hx
    have hxk : x.1 k = 0 := congrArg (fun u : (K' k1 hlk1 hk1_lt).ker ↦ (u.1 : X k)) hψ0
    apply Subtype.ext
    funext j
    by_cases hjl : j ≤ l
    · exact congrArg (fun p ↦ (p.2.1 ⟨j.1, Nat.lt_succ_of_le hjl⟩).1) hx
    · have hj_gt_l : l.1 < j.1 := not_le.mp hjl
      by_cases hjk : j < k
      · let i : Fin (k.1 - 1 - l.1) := ⟨j.1 - (l.1 + 1), by omega⟩
        have hj_idx : j = idx i := by ext; dsimp [idx, i]; omega
        have hmid_i :
            (⟨(ψ₀ x, midKerMap i x), ((φ x).2.2.1 i).2⟩ : (jointMap i).ker) = 0 :=
          congrFun (congrArg (fun p ↦ p.2.2.1) hx) i
        have hmid_zero : midKerMap i x = 0 :=
          congrArg (fun q : (jointMap i).ker ↦ q.1.2) hmid_i
        have hsub_zero : (⟨x.1 (idx i), hker_mem_P x (idx i)⟩ : (P (idx i)).ker) = 0 :=
          (castKer P (hidx_eq i)).injective
            (by simpa [midKerMap] using hmid_zero)
        rw [hj_idx]
        exact congrArg Subtype.val hsub_zero
      · by_cases hjeq : j = k
        · subst hjeq; exact hxk
        · have hj_gt_k : k.1 < j.1 := by
            have : k ≤ j := not_lt.mp hjk
            have : j.1 ≠ k.1 := Fin.val_ne_of_ne hjeq
            omega
          let r : Fin (n - 1 - k.1) := ⟨j.1 - (k.1 + 1), by omega⟩
          have hj_eq : j = ⟨k.1 + 1 + r.1, by omega⟩ := by ext; dsimp [r]; omega
          rw [hj_eq]
          exact congrArg (fun p ↦ (p.2.2.2 r).1) hx
  have hfin_k1 : FiniteDimensional ℂ (K' k1 hlk1 hk1_lt).ker := hK'_ker_fin k1 hlk1 hk1_lt
  have : ∀ i : Fin (l.1 + 1), FiniteDimensional ℂ (P ⟨i.1, by omega⟩).ker := by
    intro i
    by_cases hil : i.1 < l.1
    · exact (h_fred_lt ⟨i.1, by omega⟩ (Fin.lt_def.mpr hil)).finite_ker
    · have hieq : (⟨i.1, by omega⟩ : Fin n) = l := by ext; dsimp; have := i.2; omega
      rw [hieq]; exact h_ker_l
  have : ∀ i : Fin (k.1 - 1 - l.1), FiniteDimensional ℂ (jointMap i).ker := by
    intro i
    let fstProj : (jointMap i).ker →ₗ[ℂ] (K' k1 hlk1 hk1_lt).ker :=
      (LinearMap.fst _ _ _).comp (jointMap i).ker.subtype
    have hK_fin := hK_ker_fin (prev i) (hprev_hi i) (hprev_li i) (hprev_ik i)
    let kerIncl : (K (prev i) (hprev_hi i) (hprev_li i) (hprev_ik i)).ker →ₗ[ℂ]
        LinearMap.ker fstProj :=
      { toFun := fun u ↦ ⟨⟨(0, u.1), by
          simp only [LinearMap.mem_ker, jointMap, LinearMap.add_apply, LinearMap.comp_apply,
            LinearMap.snd_apply, LinearMap.fst_apply, map_zero, add_zero, coe_coe]
          exact u.2⟩, rfl⟩
        map_add' := fun _ _ ↦ Subtype.ext (Subtype.ext (Prod.ext (add_zero 0).symm rfl))
        map_smul' := fun c _ ↦ Subtype.ext (Subtype.ext (Prod.ext (smul_zero c).symm rfl)) }
    have hkerIncl_surj : Function.Surjective kerIncl := by
      rintro ⟨⟨⟨v, w⟩, hvw⟩, hv0⟩
      have hv_eq : v = 0 := hv0
      have hw_mem : w ∈ (K (prev i) (hprev_hi i) (hprev_li i) (hprev_ik i)).ker := by
        simp only [LinearMap.mem_ker, jointMap, LinearMap.add_apply, LinearMap.comp_apply,
          LinearMap.snd_apply, LinearMap.fst_apply, hv_eq, map_zero, add_zero, coe_coe] at hvw
        exact hvw
      refine ⟨⟨w, hw_mem⟩, Subtype.ext (Subtype.ext (Prod.ext hv_eq.symm rfl))⟩
    have hker_fin : FiniteDimensional ℂ (LinearMap.ker fstProj) :=
      Module.Finite.of_surjective kerIncl hkerIncl_surj
    have : FiniteDimensional ℂ (↥(jointMap i).ker ⧸ LinearMap.ker fstProj) :=
      FiniteDimensional.of_injective
        ((LinearMap.range fstProj).subtype.comp (LinearMap.quotKerEquivRange fstProj).toLinearMap)
        ((Submodule.subtype_injective _).comp (LinearMap.quotKerEquivRange fstProj).injective)
    obtain ⟨U, hU⟩ := (LinearMap.ker fstProj).exists_isCompl
    have hU_fin : FiniteDimensional ℂ U :=
      ((LinearMap.ker fstProj).quotientEquivOfIsCompl U hU).finiteDimensional
    exact (Submodule.prodEquivOfIsCompl (LinearMap.ker fstProj) U hU).finiteDimensional
  have : ∀ i : Fin (n - 1 - k.1), FiniteDimensional ℂ (P ⟨k.1 + 1 + i.1, by omega⟩).ker :=
    fun i ↦ (h_fred_gt ⟨k.1 + 1 + i.1, by omega⟩ (Fin.lt_def.mpr (by dsimp; omega))).finite_ker
  exact FiniteDimensional.of_injective φ hφ_inj

private noncomputable def fredholmColShearEquiv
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

private lemma fredholmColShearEquiv_symm_apply
    {n : ℕ} {X : Fin n → Type*}
    [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℂ (X i)]
    (D : ∀ i : Fin n, X i →L[ℂ] X i) (μ : ℂ) (l k : Fin n) (hlk : l < k)
    (R' : ∀ i : Fin n, Submodule ℂ (X i))
    (hR' : ∀ i : Fin n, (D i - μ • 1).range.IsTopCompl (R' i))
    (K' : ∀ (i : Fin n), l ≤ i → i < k → (D k - μ • 1).ker →L[ℂ] R' i)
    (L' : R' ⟨k.1 - 1, by omega⟩ →L[ℂ] (D k - μ • 1).ker)
    (z : ∀ i : Fin n, X i) (i : Fin n) :
    (fredholmColShearEquiv D μ l k hlk R' hR' K' L').symm z i =
      if hik : l ≤ i ∧ i.1 + 1 < k.1 then
        z i + (K' i hik.1 (Fin.lt_def.mpr (by omega))
          (L' ((R' ⟨k.1 - 1, by omega⟩).projectionOntoL (D ⟨k.1 - 1, by omega⟩ - μ • 1).range
            (hR' ⟨k.1 - 1, by omega⟩).symm (z ⟨k.1 - 1, by omega⟩))) : X i)
      else z i :=
  rfl

private lemma cofg_range_fredholmChainAndColPerturbation
    {n : ℕ} {X : Fin n → Type*}
    [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℂ (X i)] [∀ i, CompleteSpace (X i)]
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
    (hK'_fred : ∀ (i : Fin n) (hli : l ≤ i) (hik : i < k),
      (K' i hli hik).IsFredholm)
    (hK'_cofg : ∀ (i : Fin n) (hli : l ≤ i) (hik : i < k),
      (K' i hli hik).range.CoFG) :
    (upperTriangularOp (fun i ↦ D i - μ • 1)
      (fredholmChainAndColPerturbation D μ l k M R' hM hR' K K')).range.CoFG := by
  let P : ∀ i : Fin n, X i →L[ℂ] X i := fun i ↦ D i - μ • 1
  let A := fredholmChainAndColPerturbation D μ l k M R' hM hR' K K'
  change (upperTriangularOp P A).range.CoFG
  let k1 : Fin n := ⟨k.1 - 1, by omega⟩
  have hlk1 : l ≤ k1 := Fin.le_def.mpr (by dsimp [k1]; omega)
  have hk1_lt : k1 < k := Fin.lt_def.mpr (by dsimp [k1]; omega)
  let K'k1 := K' k1 hlk1 hk1_lt
  have hK'k1_fred : K'k1.IsFredholm := hK'_fred k1 hlk1 hk1_lt
  obtain ⟨N_k, hN_k⟩ := hK'k1_fred.closedComplemented_ker.exists_isTopCompl
  obtain ⟨C_k1, hC_k1⟩ := hK'k1_fred.closedComplemented_range.exists_isTopCompl
  have : ∀ i : Fin n, CompleteSpace (R' i) := fun i ↦ (hR' i).isClosed'.completeSpace_coe
  have : CompleteSpace N_k := hN_k.isClosed'.completeSpace_coe
  have : CompleteSpace K'k1.range := hK'k1_fred.isClosed_range.completeSpace_coe
  let resK' : N_k →L[ℂ] K'k1.range :=
    K'k1.codRestrict K'k1.range (fun u ↦ ⟨u, rfl⟩) |>.comp N_k.subtypeL
  have hresK'_bij : Function.Bijective resK' := by
    refine ⟨?_, ?_⟩
    · rw [injective_iff_map_eq_zero]
      intro u hu
      have hu0 : (u : (D k - μ • 1).ker) ∈ K'k1.ker := Subtype.ext_iff.mp hu
      have hmem : (u : (D k - μ • 1).ker) ∈ K'k1.ker ⊓ N_k := ⟨hu0, u.2⟩
      rw [hN_k.isCompl.inf_eq_bot, Submodule.mem_bot] at hmem
      exact Subtype.ext hmem
    · rintro ⟨_, ⟨u, rfl⟩⟩
      let uN : N_k := N_k.projectionOntoL K'k1.ker hN_k.symm u
      refine ⟨uN, Subtype.ext ?_⟩
      have hdecomp := Submodule.projectionL_add_projectionL_eq_self hN_k.symm u
      have hker0 : K'k1 (K'k1.ker.projectionOntoL N_k hN_k u : (D k - μ • 1).ker) = 0 :=
        (K'k1.ker.projectionOntoL N_k hN_k u).2
      calc K'k1 (uN : (D k - μ • 1).ker)
          = K'k1 (uN : (D k - μ • 1).ker) +
              K'k1 (K'k1.ker.projectionOntoL N_k hN_k u : (D k - μ • 1).ker) := by
            rw [hker0, add_zero]
        _ = K'k1 ((uN : (D k - μ • 1).ker) +
              (K'k1.ker.projectionOntoL N_k hN_k u : (D k - μ • 1).ker)) := by
            rw [← map_add]
        _ = K'k1 u := congrArg K'k1 hdecomp
  let eK' : N_k ≃L[ℂ] K'k1.range :=
    ContinuousLinearEquiv.ofBijective resK'
      (LinearMap.ker_eq_bot.mpr hresK'_bij.1) (LinearMap.range_eq_top.mpr hresK'_bij.2)
  let L' : R' k1 →L[ℂ] (D k - μ • 1).ker :=
    N_k.subtypeL.comp (eK'.symm.toContinuousLinearMap.comp (K'k1.range.projectionOntoL C_k1 hC_k1))
  have hL'_on_Nk : ∀ u : N_k, L' (K'k1 (u : (D k - μ • 1).ker)) = (u : (D k - μ • 1).ker) := by
    intro u
    have hproj :
        K'k1.range.projectionOntoL C_k1 hC_k1 (K'k1 (u : (D k - μ • 1).ker)) = resK' u := by
      apply Subtype.ext
      exact congrArg Subtype.val
        (Submodule.projectionOntoL_apply_left hC_k1 ⟨K'k1 (u : (D k - μ • 1).ker), ⟨u, rfl⟩⟩)
    change ((eK'.symm (K'k1.range.projectionOntoL C_k1 hC_k1 (K'k1 (u : (D k - μ • 1).ker))) :
      N_k) : (D k - μ • 1).ker) = (u : (D k - μ • 1).ker)
    rw [hproj]
    have heK : eK' u = resK' u := rfl
    rw [← heK]
    exact congrArg Subtype.val (eK'.symm_apply_apply u)
  let Ψ := fredholmColShearEquiv D μ l k hlk R' hR' K' L'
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
    · exact cofg_sup_of_cofg_compl (hR' i) _
        (hK_cofg i (by omega) (not_lt.mp hil) hik1)
    · exact cofg_sup_of_cofg_compl (hR' i) _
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
    have huk1 : u k1 ∈ K'k1.range := by
      have h := hu k1
      simp only [W_sub, dite_eq_right (not_lt.mpr hlk1),
        dite_eq_right (by simp [k1]; omega : ¬ k1.1 + 1 < k.1), dite_eq_left hk1_lt] at h
      exact h
    let u_raw : (D k - μ • 1).ker := Classical.choose huk1
    let uk_N : N_k := N_k.projectionOntoL K'k1.ker hN_k.symm u_raw
    let uk : (D k - μ • 1).ker := (uk_N : (D k - μ • 1).ker)
    have huk_spec : K' k1 hlk1 hk1_lt uk = u k1 := by
      change K'k1 (uk_N : (D k - μ • 1).ker) = u k1
      have hdecomp := Submodule.projectionL_add_projectionL_eq_self hN_k.symm u_raw
      have hker0 : K'k1 (K'k1.ker.projectionOntoL N_k hN_k u_raw : (D k - μ • 1).ker) = 0 :=
        (K'k1.ker.projectionOntoL N_k hN_k u_raw).2
      calc K'k1 (uk_N : (D k - μ • 1).ker)
          = K'k1 (uk_N : (D k - μ • 1).ker) +
              K'k1 (K'k1.ker.projectionOntoL N_k hN_k u_raw : (D k - μ • 1).ker) := by
            rw [hker0, add_zero]
        _ = K'k1 ((uk_N : (D k - μ • 1).ker) +
              (K'k1.ker.projectionOntoL N_k hN_k u_raw : (D k - μ • 1).ker)) := by
            rw [← map_add]
        _ = K'k1 u_raw := congrArg K'k1 hdecomp
        _ = u k1 := Classical.choose_spec huk1
    have hext_y :
        L' ((R' k1).projectionOntoL (D k1 - μ • 1).range (hR' k1).symm (y k1)) = uk := by
      have hyk1 : y k1 = p k1 + ((u k1 : R' k1) : X k1) := by
        simp only [← hsum_y k1, ← hwu k1, Submodule.coe_subtype]
      have hproj_k1 :
          (R' k1).projectionOntoL (D k1 - μ • 1).range (hR' k1).symm (y k1) = u k1 := by
        rw [hyk1, map_add, Submodule.projectionOntoL_apply_right (hR' k1).symm ⟨p k1, hp k1⟩,
          zero_add, Submodule.projectionOntoL_apply_left (hR' k1).symm (u k1)]
      rw [hproj_k1, ← huk_spec]
      exact hL'_on_Nk uk_N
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
    rw [upperTriangularOp_apply, fredholmColShearEquiv_symm_apply]
    have hk0 : P i (k_coord i : X i) = 0 := (k_coord i).2
    rw [map_add, hk0, zero_add, hm_spec i]
    by_cases hil : i < l
    · have hnot_li : ¬ l ≤ i := not_le.mpr hil
      rw [dite_eq_right (fun h ↦ hnot_li h.1)]
      have hsum0 : (∑ j : Fin n, if h : i < j then
          A i j h ((k_coord j : X j) + (m_coord j : X j)) else 0) = 0 := by
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        split_ifs with hij
        · simp [A, fredholmChainAndColPerturbation, dite_eq_right hnot_li]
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
              simp [A, fredholmChainAndColPerturbation, dite_eq_right hjk, dite_eq_right hj_succ]
            · rfl
          rw [hrest0, add_zero]
        rw [hsum_two]
        have hk_k : k_coord k = uk := by simp [k_coord]
        have hk_nxt : A i nxt hinxt ((k_coord nxt : X nxt) + (m_coord nxt : X nxt)) = w i := by
          have hmid : l.1 < nxt.1 ∧ nxt < k := ⟨by simp [nxt]; omega, Fin.lt_def.mpr hik1⟩
          simp only [A, fredholmChainAndColPerturbation, dite_eq_right hnxt_ne_k,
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
          simp only [A, fredholmChainAndColPerturbation, dite_true, dite_eq_left hli,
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
                simp [A, fredholmChainAndColPerturbation, dite_eq_right hjk, dite_eq_right hj_succ]
              · rfl
            · intro hmem; exact absurd (Finset.mem_univ _) hmem
          have hk_k : k_coord k = uk := by simp [k_coord]
          rw [hsum_single]
          simp only [A, fredholmChainAndColPerturbation, dite_true, dite_eq_left hli,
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
              simp [A, fredholmChainAndColPerturbation,
                dite_eq_right hjk, dite_eq_right hnot_succ_lt]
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

private lemma isFredholm_comp_symm_equiv
    {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]
    (e : G ≃L[ℂ] F) {T : E →L[ℂ] F} (hT : T.IsFredholm) :
    (e.symm.toContinuousLinearMap.comp T).IsFredholm := by
  have hker_eq : (e.symm.toContinuousLinearMap.comp T).ker = T.ker := by
    ext u; change e.symm (T u) = 0 ↔ T u = 0; exact e.symm.map_eq_zero_iff
  have hker_fin : FiniteDimensional ℂ (e.symm.toContinuousLinearMap.comp T).ker :=
    hker_eq ▸ hT.finite_ker
  let W : Submodule ℂ G := T.range.map e.symm.toLinearMap
  have hW_eq : (e.symm.toContinuousLinearMap.comp T).range = W := by
    ext r
    simp only [LinearMap.mem_range, coe_coe, ContinuousLinearMap.comp_apply,
      W, Submodule.mem_map, LinearEquiv.coe_coe, ContinuousLinearEquiv.coe_toLinearEquiv]
    exact ⟨fun ⟨u, hu⟩ ↦ ⟨T u, ⟨u, rfl⟩, hu⟩, fun ⟨_, ⟨u, rfl⟩, hu⟩ ↦ ⟨u, hu⟩⟩
  have : FiniteDimensional ℂ (F ⧸ T.range) := hT.hasClosedFiniteCoker.finite_coker
  let q : (F ⧸ T.range) →ₗ[ℂ] (G ⧸ W) :=
    Submodule.liftQ T.range (W.mkQ.comp e.symm.toLinearMap) fun z hz ↦ by
      simp only [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      exact Submodule.mem_map_of_mem hz
  have hq_surj : Function.Surjective q := by
    intro w
    obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective W w
    refine ⟨Submodule.Quotient.mk (e r), ?_⟩
    change W.mkQ (e.symm (e r)) = W.mkQ r
    rw [e.symm_apply_apply]
  have hcofg : (e.symm.toContinuousLinearMap.comp T).range.CoFG := by
    rw [hW_eq]; exact Module.Finite.of_surjective q hq_surj
  exact ContinuousLinearMap.IsFredholm.of_finite_ker_coker _ hker_fin hcofg

/-- Constructive superdiagonal-plus-column-$k$ perturbation for Theorem 3.7:
given indices $l < k$ with $D_i - \mu I$ Fredholm for $i < l$ and $i > k$,
$\alpha(D_l - \mu I) < \infty$, $\beta(D_k - \mu I) < \infty$, all $D_i - \mu I$ satisfying the
complements condition, and Fredholm operators on the superdiagonal ($l \le i < k - 1$) and into
column $k$ ($l \le i < k$), there exists $A \in \mathcal{B}_n$ such that
$T_n^d(A) - \mu I$ is Fredholm. -/
theorem exists_isFredholm_chain_and_col_of_isFredholm
    {n : ℕ} {X : Fin n → Type*}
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
    (hJ_fred : ∀ (i : Fin n) (hi : i.1 + 1 < n) (hli : l ≤ i) (hik : i.1 + 1 < k.1),
      (J i hi hli hik).IsFredholm)
    (J' : ∀ (i : Fin n), l ≤ i → i < k →
      (D k - μ • 1).ker →L[ℂ] (X i ⧸ (D i - μ • 1).range))
    (hJ'_fred : ∀ (i : Fin n) (hli : l ≤ i) (hik : i < k),
      (J' i hli hik).IsFredholm) :
    ∃ A : UpperTriangularTuple X,
      (shiftOp (upperTriangularOp D A) μ).IsFredholm := by
  let P : ∀ i : Fin n, X i →L[ℂ] X i := fun i ↦ D i - μ • 1
  have hexM : ∃ M : ∀ i : Fin n, Submodule ℂ (X i),
      ∀ i : Fin n, (D i - μ • 1).ker.IsTopCompl (M i) :=
    ⟨fun i ↦ Classical.choose (h_comp i).1.exists_isTopCompl,
     fun i ↦ Classical.choose_spec (h_comp i).1.exists_isTopCompl⟩
  have hexR' : ∃ R' : ∀ i : Fin n, Submodule ℂ (X i),
      ∀ i : Fin n, (D i - μ • 1).range.IsTopCompl (R' i) :=
    ⟨fun i ↦ Classical.choose (h_comp i).2.2.exists_isTopCompl,
     fun i ↦ Classical.choose_spec (h_comp i).2.2.exists_isTopCompl⟩
  obtain ⟨M, hM⟩ := hexM
  obtain ⟨R', hR'⟩ := hexR'
  have h_closed : ∀ i : Fin n, IsClosed ((D i - μ • 1).range : Set (X i)) :=
    fun i ↦ (h_comp i).2.1
  let instNormed : ∀ i : Fin n, NormedAddCommGroup (X i ⧸ (D i - μ • 1).range) := fun i ↦
    have : IsClosed ((D i - μ • 1).range : Set (X i)) := h_closed i
    Submodule.Quotient.normedAddCommGroup _
  let instComp : ∀ i : Fin n, CompleteSpace (X i ⧸ (D i - μ • 1).range) := fun i ↦
    have : IsClosed ((D i - μ • 1).range : Set (X i)) := h_closed i
    Submodule.Quotient.completeSpace _
  have : ∀ i : Fin n, CompleteSpace (R' i) := fun i ↦ (hR' i).isClosed'.completeSpace_coe
  let qR : ∀ i : Fin n, R' i ≃L[ℂ] (X i ⧸ (D i - μ • 1).range) := fun i ↦
    have : IsClosed ((D i - μ • 1).range : Set (X i)) := h_closed i
    ((D i - μ • 1).range.quotientEquivOfIsTopCompl (R' i) (hR' i)).symm
  have hexK : ∃ K : ∀ (i : Fin n) (hi : i.1 + 1 < n), l ≤ i → i.1 + 1 < k.1 →
      (D ⟨i.1 + 1, hi⟩ - μ • 1).ker →L[ℂ] R' i,
      ∀ i hi hli hik, (K i hi hli hik).IsFredholm :=
    ⟨fun i hi hli hik ↦ (qR i).symm.toContinuousLinearMap.comp (J i hi hli hik),
     fun i hi hli hik ↦ @isFredholm_comp_symm_equiv _ (X i ⧸ (D i - μ • 1).range) (R' i)
       _ _ _ (instNormed i) _ _ _ _ (qR i) _ (hJ_fred i hi hli hik)⟩
  have hexK' : ∃ K' : ∀ (i : Fin n), l ≤ i → i < k → (D k - μ • 1).ker →L[ℂ] R' i,
      ∀ i hli hik, (K' i hli hik).IsFredholm :=
    ⟨fun i hli hik ↦ (qR i).symm.toContinuousLinearMap.comp (J' i hli hik),
     fun i hli hik ↦ @isFredholm_comp_symm_equiv _ (X i ⧸ (D i - μ • 1).range) (R' i)
       _ _ _ (instNormed i) _ _ _ _ (qR i) _ (hJ'_fred i hli hik)⟩
  obtain ⟨K, hK_fred⟩ := hexK
  obtain ⟨K', hK'_fred⟩ := hexK'
  let A : UpperTriangularTuple X := fredholmChainAndColPerturbation D μ l k M R' hM hR' K K'
  refine ⟨A, ?_⟩
  have hshift : shiftOp (upperTriangularOp D A) μ = -(upperTriangularOp P A) := by
    ext x i; simp [P, shiftOp_apply, upperTriangularOp_apply]; abel
  rw [hshift]
  suffices hfredP : (upperTriangularOp P A).IsFredholm from hfredP.neg
  have hkerA : FiniteDimensional ℂ (upperTriangularOp P A).ker :=
    finiteDimensional_ker_fredholmChainAndColPerturbation D μ l k hlk
      h_fred_lt h_ker_l h_fred_gt M R' hM hR' K
      (fun i hi hli hik ↦ (hK_fred i hi hli hik).finite_ker) K'
      (fun i hli hik ↦ (hK'_fred i hli hik).finite_ker)
  have hcofgA : (upperTriangularOp P A).range.CoFG :=
    cofg_range_fredholmChainAndColPerturbation D μ l k hlk
      h_fred_lt h_coker_k h_fred_gt M R' hM hR' K
      (fun i hi hli hik ↦ (hK_fred i hi hli hik).hasClosedFiniteCoker.finite_coker)
      K' hK'_fred
      (fun i hli hik ↦ (hK'_fred i hli hik).hasClosedFiniteCoker.finite_coker)
  exact ContinuousLinearMap.IsFredholm.of_finite_ker_coker _ hkerA hcofgA

/-- **Theorem 3.7**: Let $D_i \in \mathcal{B}(X_i)$ ($i = 0, \dots, n-1$) satisfy the complements
condition for all $\mu \in \mathbb{C}$, and suppose
$\ker(D_k - \mu I) \cong X_j / \mathcal{R}(D_j - \mu I)\ (\mathrm{u.f.d.s.})$ for all $j < k$
and $\mu \in \mathbb{C}$. Then $\bigcap_{A \in \mathcal{B}_n} \sigma_e(T_n^d(A))$ equals the same
formula as in Theorem 3.5. -/
theorem essentialSpectrum_iInter_upperTriangularOp_of_isIsoUpToFiniteDim
    {n : ℕ} (hn : 0 < n) {X : Fin n → Type*}
    [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℂ (X i)] [∀ i, CompleteSpace (X i)]
    (D : ∀ i : Fin n, X i →L[ℂ] X i)
    (h_comp : ∀ (i : Fin n) (μ : ℂ), SatisfiesComplementsCond (D i - μ • 1))
    (h_iso : ∀ (j k : Fin n), j < k → ∀ μ : ℂ,
      IsIsoUpToFiniteDim (D k - μ • 1).ker (X j ⧸ (D j - μ • 1).range)) :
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
  refine ⟨fun h_all ↦ ?_, fun h_rhs ↦ ?_⟩
  · rw [Set.mem_iInter] at h_all
    simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq]
    by_contra h_not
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
            obtain ⟨s, hks, hnker⟩ := h_not_k hre_k
            exact hnker (h_ker_gt s hks)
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
      have h_closed : ∀ i : Fin n, IsClosed ((D i - μ • 1).range : Set (X i)) :=
        fun i ↦ (h_comp i μ).2.1
      let instNormed : ∀ i : Fin n, NormedAddCommGroup (X i ⧸ (D i - μ • 1).range) := fun i ↦
        have : IsClosed ((D i - μ • 1).range : Set (X i)) := h_closed i
        Submodule.Quotient.normedAddCommGroup _
      let instComp : ∀ i : Fin n, CompleteSpace (X i ⧸ (D i - μ • 1).range) := fun i ↦
        have : IsClosed ((D i - μ • 1).range : Set (X i)) := h_closed i
        Submodule.Quotient.completeSpace _
      choose J hJ_fred using fun (i : Fin n) (hi : i.1 + 1 < n) (_ : l₀ ≤ i) (_ : i.1 + 1 < k₀.1) ↦
        @exists_isFredholm_of_isIsoUpToFiniteDim
          (D ⟨i.1 + 1, hi⟩ - μ • 1).ker (X i ⧸ (D i - μ • 1).range)
          _ _ _ (instNormed i) _ (instComp i)
          (h_iso i ⟨i.1 + 1, hi⟩ (Fin.lt_def.mpr (Nat.lt_succ_self _)) μ)
      choose J' hJ'_fred using fun (i : Fin n) (_ : l₀ ≤ i) (hik : i < k₀) ↦
        @exists_isFredholm_of_isIsoUpToFiniteDim
          (D k₀ - μ • 1).ker (X i ⧸ (D i - μ • 1).range)
          _ _ _ (instNormed i) _ (instComp i)
          (h_iso i k₀ hik μ)
      obtain ⟨A, hA_fred⟩ := exists_isFredholm_chain_and_col_of_isFredholm D μ
        (fun i ↦ h_comp i μ) l₀ k₀ hlk h_fred_lt h_ker_l h_coker_k h_fred_gt J hJ_fred J' hJ'_fred
      have hμA := h_all A
      rw [mem_essentialSpectrum_iff_not_isFredholm_shiftOp] at hμA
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
      rw [mem_essentialSpectrum_iff_not_isFredholm_shiftOp] at hμ0
      exact hμ0 h0_fred
  · rw [Set.mem_iInter]
    intro A
    simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq] at h_rhs
    rw [essentialSpectrum_eq_leftEssentialSpectrum_union_rightEssentialSpectrum]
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
      · have h0_lt : (⟨0, hn⟩ : Fin n).1 + 1 < n := by dsimp; omega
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
      · have hlast_pos : 0 < lastIdx.1 := by dsimp [lastIdx]; omega
        exact Set.mem_iInter.mp
          (leftEssentialSpectrum_lowerBound_subset hn D
            (Set.mem_union_right _
              (Set.mem_iUnion₂.mpr ⟨lastIdx, hlast_pos, ⟨hle_last, hcofg_lt⟩⟩))) A

/-- **Corollary 3.8**: Specialization of Theorem 3.7 to relatively regular diagonal shifts
$D_i - \mu I$. -/
theorem essentialSpectrum_iInter_upperTriangularOp_of_isRelativelyRegular_and_isIsoUpToFiniteDim
    {n : ℕ} (hn : 0 < n) {X : Fin n → Type*}
    [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℂ (X i)] [∀ i, CompleteSpace (X i)]
    (D : ∀ i : Fin n, X i →L[ℂ] X i)
    (h_reg : ∀ (i : Fin n) (μ : ℂ), IsRelativelyRegular (D i - μ • 1))
    (h_iso : ∀ (j k : Fin n), j < k → ∀ μ : ℂ,
      IsIsoUpToFiniteDim (D k - μ • 1).ker (X j ⧸ (D j - μ • 1).range)) :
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
  essentialSpectrum_iInter_upperTriangularOp_of_isIsoUpToFiniteDim hn D
    (fun i μ ↦ (isRelativelyRegular_iff_satisfiesComplementsCond _).mp (h_reg i μ)) h_iso

end IsoUpToFiniteDim

/-! ### 2. Union Criteria for Left, Right, and Essential Spectra (Subsection 3.1) -/

section EssentialUnionCriteria

/-- **Corollary 3.9**: Under the complements condition and the Banach-space embedding hypothesis
$\ker(D_k - \mu I) \preceq X_j / \mathcal{R}(D_j - \mu I)$ ($j < k$), we have
$\sigma_{le}(T_n^d(A)) = \bigcup_{k=0}^{n-1} \sigma_{le}(D_k)$ for all $A \in \mathcal{B}_n$ iff
$$\bigcup_{k > 0} \left\{ \mu \in \sigma_{le}(D_k) :
\neg \forall s < k, \beta(D_s - \mu I) < \infty \right\}
\subseteq \sigma_{le}(D_0) \cup \bigcup_{0 < k < n-1} \left\{ \mu \in \sigma_{le}(D_k) :
\forall s < k, \beta(D_s - \mu I) < \infty \right\}.$$ -/
theorem forall_leftEssentialSpectrum_upperTriangularOp_eq_iUnion_iff
    {n : ℕ} (hn : 0 < n) {X : Fin n → Type*}
    [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℂ (X i)] [∀ i, CompleteSpace (X i)]
    (D : ∀ i : Fin n, X i →L[ℂ] X i)
    (h_comp : ∀ (i : Fin n) (μ : ℂ), SatisfiesComplementsCond (D i - μ • 1))
    (h_emb : ∀ (j k : Fin n), j < k → ∀ μ : ℂ,
      IsEmbedded (D k - μ • 1).ker (X j ⧸ (D j - μ • 1).range)) :
    (∀ A : UpperTriangularTuple X,
        leftEssentialSpectrum (upperTriangularOp D A) =
          ⋃ k : Fin n, leftEssentialSpectrum (D k)) ↔
      (⋃ (k : Fin n) (_ : 0 < k.1),
        { μ ∈ leftEssentialSpectrum (D k) |
          ¬ ∀ s : Fin n, s < k → (D s - μ • 1).range.CoFG }) ⊆
      leftEssentialSpectrum (D ⟨0, hn⟩) ∪
        ⋃ (k : Fin n) (_ : 0 < k.1 ∧ k.1 + 1 < n),
          { μ ∈ leftEssentialSpectrum (D k) |
            ∀ s : Fin n, s < k → (D s - μ • 1).range.CoFG } := by
  have hinter := leftEssentialSpectrum_iInter_upperTriangularOp hn D h_comp h_emb
  refine ⟨fun hall ↦ ?_, fun hsub A ↦ ?_⟩
  · intro μ hμ
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at hμ
    obtain ⟨k, _, hk_le, hk_ncofg⟩ := hμ
    have hμ_inter :
        μ ∈ ⋂ A : UpperTriangularTuple X, leftEssentialSpectrum (upperTriangularOp D A) := by
      rw [Set.mem_iInter]
      intro A
      rw [hall A]
      exact Set.mem_iUnion.mpr ⟨k, hk_le⟩
    rw [hinter] at hμ_inter; rcases hμ_inter with h0 | hmid
    · exact Or.inl h0
    · simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at hmid
      obtain ⟨k', hk'_pos, hk'_le, hk'_cofg⟩ := hmid
      by_cases hk'_last : k'.1 + 1 < n
      · exact Or.inr (Set.mem_iUnion₂.mpr ⟨k', ⟨hk'_pos, hk'_last⟩, ⟨hk'_le, hk'_cofg⟩⟩)
      · exact False.elim (hk_ncofg fun s hsk ↦ hk'_cofg s (Fin.lt_def.mpr (by omega)))
  · apply Set.Subset.antisymm (leftEssentialSpectrum_subset_iUnion D A)
    intro μ hμ; obtain ⟨k, hk_le⟩ := Set.mem_iUnion.mp hμ
    have hμ_inter :
        μ ∈ ⋂ B : UpperTriangularTuple X, leftEssentialSpectrum (upperTriangularOp D B) := by
      rw [hinter]
      by_cases hk0 : k.1 = 0
      · have hkeq : k = ⟨0, hn⟩ := by ext; exact hk0
        exact Or.inl (hkeq ▸ hk_le)
      · have hk_pos : 0 < k.1 := Nat.pos_of_ne_zero hk0
        by_cases hcofg : ∀ s : Fin n, s < k → (D s - μ • 1).range.CoFG
        · exact Or.inr (Set.mem_iUnion₂.mpr ⟨k, hk_pos, ⟨hk_le, hcofg⟩⟩)
        · have hmem_lhs : μ ∈ ⋃ (k : Fin n) (_ : 0 < k.1),
              { μ ∈ leftEssentialSpectrum (D k) |
                ¬ ∀ s : Fin n, s < k → (D s - μ • 1).range.CoFG } :=
            Set.mem_iUnion₂.mpr ⟨k, hk_pos, ⟨hk_le, hcofg⟩⟩
          rcases hsub hmem_lhs with h0 | hmid
          · exact Or.inl h0
          · simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at hmid
            obtain ⟨k', ⟨hk'_pos, _⟩, hk'_le, hk'_cofg⟩ := hmid
            exact Or.inr (Set.mem_iUnion₂.mpr ⟨k', hk'_pos, ⟨hk'_le, hk'_cofg⟩⟩)
    exact Set.mem_iInter.mp hμ_inter A

/-- **Corollary 3.10**: Under the complements condition and the Banach-space embedding hypothesis
$X_k / \mathcal{R}(D_k - \mu I) \preceq \ker(D_j - \mu I)$ ($k < j$), we have
$\sigma_{re}(T_n^d(A)) = \bigcup_{k=0}^{n-1} \sigma_{re}(D_k)$ for all $A \in \mathcal{B}_n$ iff
$$\bigcup_{k < n-1} \left\{ \mu \in \sigma_{re}(D_k) :
\neg \forall s > k, \alpha(D_s - \mu I) < \infty \right\}
\subseteq \sigma_{re}(D_{n-1}) \cup \bigcup_{0 < k < n-1} \left\{ \mu \in \sigma_{re}(D_k) :
\forall s > k, \alpha(D_s - \mu I) < \infty \right\}.$$ -/
theorem forall_rightEssentialSpectrum_upperTriangularOp_eq_iUnion_iff
    {n : ℕ} (hn : 0 < n) {X : Fin n → Type*}
    [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℂ (X i)] [∀ i, CompleteSpace (X i)]
    (D : ∀ i : Fin n, X i →L[ℂ] X i)
    (h_comp : ∀ (i : Fin n) (μ : ℂ), SatisfiesComplementsCond (D i - μ • 1))
    (h_emb : ∀ (k j : Fin n), k < j → ∀ μ : ℂ,
      IsEmbedded (X k ⧸ (D k - μ • 1).range) (D j - μ • 1).ker) :
    (∀ A : UpperTriangularTuple X,
        rightEssentialSpectrum (upperTriangularOp D A) =
          ⋃ k : Fin n, rightEssentialSpectrum (D k)) ↔
      (⋃ (k : Fin n) (_ : k.1 + 1 < n),
        { μ ∈ rightEssentialSpectrum (D k) |
          ¬ ∀ s : Fin n, k < s → FiniteDimensional ℂ (D s - μ • 1).ker }) ⊆
      rightEssentialSpectrum (D ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) ∪
        ⋃ (k : Fin n) (_ : 0 < k.1 ∧ k.1 + 1 < n),
          { μ ∈ rightEssentialSpectrum (D k) |
            ∀ s : Fin n, k < s → FiniteDimensional ℂ (D s - μ • 1).ker } := by
  have hinter := rightEssentialSpectrum_iInter_upperTriangularOp hn D h_comp h_emb
  refine ⟨fun hall ↦ ?_, fun hsub A ↦ ?_⟩
  · intro μ hμ
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at hμ
    obtain ⟨k, _, hk_re, hk_nfin⟩ := hμ
    have hμ_inter :
        μ ∈ ⋂ A : UpperTriangularTuple X, rightEssentialSpectrum (upperTriangularOp D A) := by
      rw [Set.mem_iInter]; intro A; rw [hall A]; exact Set.mem_iUnion.mpr ⟨k, hk_re⟩
    rw [hinter] at hμ_inter; rcases hμ_inter with hlast | hmid
    · exact Or.inl hlast
    · simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at hmid
      obtain ⟨k', hk'_lt, hk'_re, hk'_fin⟩ := hmid
      by_cases hk'0 : k'.1 = 0
      · exact False.elim (hk_nfin fun s hks ↦ hk'_fin s (Fin.lt_def.mpr (by omega)))
      · exact Or.inr
          (Set.mem_iUnion₂.mpr ⟨k', ⟨Nat.pos_of_ne_zero hk'0, hk'_lt⟩, ⟨hk'_re, hk'_fin⟩⟩)
  · apply Set.Subset.antisymm (rightEssentialSpectrum_subset_iUnion D A)
    intro μ hμ; obtain ⟨k, hk_re⟩ := Set.mem_iUnion.mp hμ
    have hμ_inter :
        μ ∈ ⋂ B : UpperTriangularTuple X, rightEssentialSpectrum (upperTriangularOp D B) := by
      rw [hinter]
      by_cases hk_last : k.1 + 1 < n
      · by_cases hfin : ∀ s : Fin n, k < s → FiniteDimensional ℂ (D s - μ • 1).ker
        · exact Or.inr (Set.mem_iUnion₂.mpr ⟨k, hk_last, ⟨hk_re, hfin⟩⟩)
        · have hmem_lhs : μ ∈ ⋃ (k : Fin n) (_ : k.1 + 1 < n),
              { μ ∈ rightEssentialSpectrum (D k) |
                ¬ ∀ s : Fin n, k < s → FiniteDimensional ℂ (D s - μ • 1).ker } :=
            Set.mem_iUnion₂.mpr ⟨k, hk_last, ⟨hk_re, hfin⟩⟩
          rcases hsub hmem_lhs with hlast | hmid
          · exact Or.inl hlast
          · simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at hmid
            obtain ⟨k', ⟨_, hk'_lt⟩, hk'_re, hk'_fin⟩ := hmid
            exact Or.inr (Set.mem_iUnion₂.mpr ⟨k', hk'_lt, ⟨hk'_re, hk'_fin⟩⟩)
      · have hkeq : k = ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := by ext; dsimp; omega
        exact Or.inl (hkeq ▸ hk_re)
    exact Set.mem_iInter.mp hμ_inter A

/-- **Corollary 3.11**: Under the complements condition and the strong embedding hypothesis
$\ker(D_k - \mu I) \preceq_s X_j / \mathcal{R}(D_j - \mu I)$ ($j < k$), we have
$\sigma_e(T_n^d(A)) = \bigcup_{k=0}^{n-1} \sigma_e(D_k)$ for all $A \in \mathcal{B}_n$ iff
$$\bigcup_{k < n-1} \left\{ \mu \in \mathbb{C} : \beta(D_k - \mu I) = \infty \land
\neg \forall s > k, \alpha(D_s - \mu I) < \infty \right\}
\subseteq \sigma_{le}(D_0) \cup \sigma_{re}(D_{n-1}) \cup \bigcup_{0 < k < n-1} \Delta_k.$$ -/
theorem forall_essentialSpectrum_upperTriangularOp_eq_iUnion_iff
    {n : ℕ} (hn : 0 < n) {X : Fin n → Type*}
    [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℂ (X i)] [∀ i, CompleteSpace (X i)]
    (D : ∀ i : Fin n, X i →L[ℂ] X i)
    (h_comp : ∀ (i : Fin n) (μ : ℂ), SatisfiesComplementsCond (D i - μ • 1))
    (h_strong : ∀ (j k : Fin n), j < k → ∀ μ : ℂ,
      IsStronglyEmbedded (D k - μ • 1).ker (X j ⧸ (D j - μ • 1).range)) :
    (∀ A : UpperTriangularTuple X,
        ContinuousLinearMap.essentialSpectrum ℂ (upperTriangularOp D A) =
          ⋃ k : Fin n, ContinuousLinearMap.essentialSpectrum ℂ (D k)) ↔
      (⋃ (k : Fin n) (_ : k.1 + 1 < n),
        { μ : ℂ | ¬ (D k - μ • 1).range.CoFG ∧
            ¬ ∀ s : Fin n, k < s → FiniteDimensional ℂ (D s - μ • 1).ker }) ⊆
      leftEssentialSpectrum (D ⟨0, hn⟩) ∪
        rightEssentialSpectrum (D ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) ∪
        (⋃ (k : Fin n) (_ : 0 < k.1 ∧ k.1 + 1 < n),
          { μ ∈ leftEssentialSpectrum (D k) |
            ∀ s : Fin n, s < k → (D s - μ • 1).range.CoFG } ∪
          { μ ∈ rightEssentialSpectrum (D k) |
            ∀ s : Fin n, k < s → FiniteDimensional ℂ (D s - μ • 1).ker }) := by
  classical
  have hinter := essentialSpectrum_iInter_upperTriangularOp hn D h_comp h_strong
  refine ⟨fun hall ↦ ?_, fun hsub A ↦ ?_⟩
  · intro μ hμ
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at hμ
    obtain ⟨k, hk_lt, hncofg_k, hnfin_gt⟩ := hμ
    have hk_e : μ ∈ ContinuousLinearMap.essentialSpectrum ℂ (D k) := by
      rw [essentialSpectrum_eq_leftEssentialSpectrum_union_rightEssentialSpectrum]
      right
      rw [mem_rightEssentialSpectrum_iff, isRightFredholm_shiftOp_iff, isRightFredholm_iff]
      exact hncofg_k
    have hμ_inter : μ ∈ ⋂ A : UpperTriangularTuple X,
        ContinuousLinearMap.essentialSpectrum ℂ (upperTriangularOp D A) := by
      rw [Set.mem_iInter]; intro A; rw [hall A]; exact Set.mem_iUnion.mpr ⟨k, hk_e⟩
    rw [hinter] at hμ_inter; rcases hμ_inter with hbase | (hend1 | hend2)
    · exact hbase
    · exact False.elim (hnfin_gt fun s hks ↦ hend1.2 s (Fin.lt_def.mpr (by dsimp; omega)))
    · exact False.elim (hncofg_k (hend2.2 k (Fin.lt_def.mpr (by dsimp; omega))))
  · apply Set.Subset.antisymm
    · intro μ hμ
      rw [essentialSpectrum_eq_leftEssentialSpectrum_union_rightEssentialSpectrum] at hμ
      rcases hμ with hle | hre
      · obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (leftEssentialSpectrum_subset_iUnion D A hle)
        refine Set.mem_iUnion.mpr ⟨k, ?_⟩
        rw [essentialSpectrum_eq_leftEssentialSpectrum_union_rightEssentialSpectrum]
        exact Or.inl hk
      · obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (rightEssentialSpectrum_subset_iUnion D A hre)
        refine Set.mem_iUnion.mpr ⟨k, ?_⟩
        rw [essentialSpectrum_eq_leftEssentialSpectrum_union_rightEssentialSpectrum]
        exact Or.inr hk
    · intro μ hμ
      obtain ⟨k, hk_e⟩ := Set.mem_iUnion.mp hμ
      have hμ_inter : μ ∈ ⋂ B : UpperTriangularTuple X,
          ContinuousLinearMap.essentialSpectrum ℂ (upperTriangularOp D B) := by
        rw [hinter]
        by_cases hbase : μ ∈ leftEssentialSpectrum (D ⟨0, hn⟩) ∪
            rightEssentialSpectrum (D ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) ∪
            (⋃ (k : Fin n) (_ : 0 < k.1 ∧ k.1 + 1 < n),
              { μ ∈ leftEssentialSpectrum (D k) |
                ∀ s : Fin n, s < k → (D s - μ • 1).range.CoFG } ∪
              { μ ∈ rightEssentialSpectrum (D k) |
                ∀ s : Fin n, k < s → FiniteDimensional ℂ (D s - μ • 1).ker })
        · exact Or.inl hbase
        · simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq] at hbase
          push Not at hbase
          obtain ⟨⟨hnot_le0, hnot_ren⟩, hnot_mid⟩ := hbase
          rw [essentialSpectrum_eq_leftEssentialSpectrum_union_rightEssentialSpectrum] at hk_e
          rcases hk_e with hk_le | hk_re
          · have hk_pos : 0 < k.1 := by
              by_contra hk0; have hkeq : k = ⟨0, hn⟩ := by ext; dsimp; omega
              exact hnot_le0 (hkeq ▸ hk_le)
            by_cases hcofg_lt : ∀ s : Fin n, s < k → (D s - μ • 1).range.CoFG
            · by_cases hk_last : k.1 + 1 < n
              · obtain ⟨s, hsk, hncofg⟩ := (hnot_mid k ⟨hk_pos, hk_last⟩).1 hk_le
                exact False.elim (hncofg (hcofg_lt s hsk))
              · have hkeq : k = ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := by ext; dsimp; omega
                by_cases hker_last : FiniteDimensional ℂ
                    (D ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ - μ • 1).ker
                · rw [hkeq, mem_leftEssentialSpectrum_iff, isLeftFredholm_shiftOp_iff,
                    isLeftFredholm_iff] at hk_le
                  exact False.elim (hk_le ⟨hker_last, (h_comp _ μ).2.1⟩)
                · exact Or.inr (Or.inr ⟨hker_last, hkeq ▸ hcofg_lt⟩)
            · push Not at hcofg_lt
              obtain ⟨r, hrk, hr_ncofg⟩ := hcofg_lt
              have hr_lt : r.1 + 1 < n := by have := k.2; have : r.1 < k.1 := hrk; omega
              have hnot_fin_gt : ¬ ∀ s : Fin n, r < s → FiniteDimensional ℂ (D s - μ • 1).ker := by
                intro hfin
                have hk_re' : μ ∈ rightEssentialSpectrum (D k) := by
                  rw [mem_leftEssentialSpectrum_iff, isLeftFredholm_shiftOp_iff,
                    isLeftFredholm_iff] at hk_le
                  exact absurd ⟨hfin k hrk, (h_comp k μ).2.1⟩ hk_le
                by_cases hk_last : k.1 + 1 < n
                · obtain ⟨s, hks, hnfin⟩ := (hnot_mid k ⟨hk_pos, hk_last⟩).2 hk_re'
                  exact hnfin (hfin s (lt_trans hrk hks))
                · have hkeq : k = ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := by ext; dsimp; omega
                  exact hnot_ren (hkeq ▸ hk_re')
              exact Or.inl (hsub (Set.mem_iUnion₂.mpr ⟨r, hr_lt, ⟨hr_ncofg, hnot_fin_gt⟩⟩))
          · have hk_lt : k.1 + 1 < n := by
              by_contra hklast
              have hkeq : k = ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := by ext; dsimp; omega
              exact hnot_ren (hkeq ▸ hk_re)
            by_cases hfin_gt : ∀ s : Fin n, k < s → FiniteDimensional ℂ (D s - μ • 1).ker
            · by_cases hk0 : k.1 = 0
              · have hkeq : k = ⟨0, hn⟩ := by ext; exact hk0
                by_cases hcofg0 : (D ⟨0, hn⟩ - μ • 1).range.CoFG
                · rw [hkeq, mem_rightEssentialSpectrum_iff, isRightFredholm_shiftOp_iff,
                    isRightFredholm_iff] at hk_re
                  exact False.elim (hk_re hcofg0)
                · exact Or.inr (Or.inl ⟨hcofg0, hkeq ▸ hfin_gt⟩)
              · obtain ⟨s, hks, hnfin⟩ :=
                  (hnot_mid k ⟨Nat.pos_of_ne_zero hk0, hk_lt⟩).2 hk_re
                exact False.elim (hnfin (hfin_gt s hks))
            · by_cases hk_ncofg : ¬ (D k - μ • 1).range.CoFG
              · exact Or.inl (hsub (Set.mem_iUnion₂.mpr ⟨k, hk_lt, ⟨hk_ncofg, hfin_gt⟩⟩))
              · push Not at hk_ncofg
                have hk_le' : μ ∈ leftEssentialSpectrum (D k) := by
                  rw [mem_rightEssentialSpectrum_iff, isRightFredholm_shiftOp_iff,
                    isRightFredholm_iff] at hk_re
                  exact absurd hk_ncofg hk_re
                have hk_pos : 0 < k.1 := by
                  by_contra hk0; have hkeq : k = ⟨0, hn⟩ := by ext; dsimp; omega
                  exact hnot_le0 (hkeq ▸ hk_le')
                have hnot_cofg_lt : ¬ ∀ s : Fin n, s < k → (D s - μ • 1).range.CoFG := by
                  intro hcofg
                  obtain ⟨s, hsk, hncofg⟩ := (hnot_mid k ⟨hk_pos, hk_lt⟩).1 hk_le'
                  exact hncofg (hcofg s hsk)
                push Not at hnot_cofg_lt
                obtain ⟨r, hrk, hr_ncofg⟩ := hnot_cofg_lt
                have hr_lt : r.1 + 1 < n := by have := k.2; have : r.1 < k.1 := hrk; omega
                have hr_not_fin : ¬ ∀ s : Fin n, r < s → FiniteDimensional ℂ (D s - μ • 1).ker :=
                  fun hfin ↦ hfin_gt fun s hks ↦ hfin s (lt_trans hrk hks)
                exact Or.inl (hsub (Set.mem_iUnion₂.mpr ⟨r, hr_lt, ⟨hr_ncofg, hr_not_fin⟩⟩))
      exact Set.mem_iInter.mp hμ_inter A

end EssentialUnionCriteria

end Papers.arxiv_2108_12310
