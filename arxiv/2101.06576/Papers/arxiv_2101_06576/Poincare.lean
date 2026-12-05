module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaoshi Chen, Ruyong Feng, Ziming Li,
   Michael F. Singer, Stephen Watt, "Telescopers for differential forms with one parameter",
   arXiv:2101.06576, https://arxiv.org/abs/2101.06576. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2101_06576.DiffForms

import Mathlib.Tactic.Ring

/-!
# Parameterized Poincaré Lemma, Telescoper Reduction, and Calabi–Yau Example

This module proves the main results of Section 3 of `arXiv:2101.06576`:
- **Theorem `THM:ppl`** (`parameterized_poincare_theorem`, `main.tex:336-426`);
- **Remark `rem:form`** (`partialExtDeriv_zeroForm_eq_zero_iff`, `main.tex:343-349`);
- **Parameterized Poincaré Lemma `LM:ppl`** (`parameterized_poincare_lemma`, `main.tex:268-271`);
- **Reduction to Problem 1** (`has_telescoper_iff_exists_ann_extDeriv`, `main.tex:476-486`);
- **Example 1 (`EX:calabi-yau`, `main.tex:188-207`)**: closedness and existence of a telescoper for
  the mirror-quintic Calabi–Yau 4-form.
-/

public section

noncomputable section

namespace Papers.arxiv_2101_06576

private lemma ring_sub_zsmul_mul_add {A : Type*} [Ring A] (m : ℤ) (a b c d : A) :
    a * d + c = (a - m • b) * d + (c + m • (b * d)) := by
  have h : (m • b) * d = m • (b * d) := by rw [zsmul_eq_mul, zsmul_eq_mul, mul_assoc]
  rw [sub_mul, h, add_comm c, ← add_assoc, sub_add_cancel]

private lemma mul_zsmul_alg_smul_eq {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (a b b' : A) (m : ℤ) (c : R) (hab : a * b = m • b') (hm : m * m = 1) :
    a * (m • (c • b)) = c • b' := by
  rw [mul_smul_comm, Algebra.mul_smul_comm, hab, smul_comm m c, ← mul_smul, hm, one_zsmul]

private lemma mul_zsmul_alg_smul_eq_zero {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (a b : A) (m : ℤ) (c : R) (hab : a * b = 0) :
    a * (m • (c • b)) = 0 := by
  rw [mul_smul_comm, Algebra.mul_smul_comm, hab, smul_zero, smul_zero]

private lemma poincare_elim_x (k : Type*) [Field k] [CharZero k] (n : ℕ)
    (U : Type*) [Field U] [Algebra k U] [Algebra (ParamRatFunc k n) U]
    [IsScalarTower k (ParamRatFunc k n) U] [DiffExtension k n U]
    {ℓ : ℕ} (j₀ : Fin n) (hj₀ : j₀.val = ℓ)
    {S_base : Set (WeylGen n)}
    (hS_base_free : ∀ j : Fin n, j.val < ℓ + 1 → Sum.inl (some j) ∉ S_base)
    (hS_base_free_j₀ : Sum.inl (some j₀) ∉ S_base)
    (hS_base_free_dj₀ : Sum.inr (some j₀) ∉ S_base)
    {p : ℕ} {u v μ₀ : DiffForm k n U} {Ltilde : DiffOpRing k n}
    (hv_free : IsFreeOfDx k n U j₀ v)
    (hup : u ∈ pFormSubmodule k n U ((p : ℤ) - 1))
    (hμ₀_p : μ₀ ∈ pFormSubmodule k n U ((p : ℤ) - 1))
    (hdx_v_eq : formOpApply k n U (opDX k n j₀) v =
      (-1 : ℤ) ^ (p + 1) • partialExtDeriv k n U ℓ u)
    (hLtilde_mem : Ltilde ∈ weylSubalg k n (insert (Sum.inl (some j₀)) S_base))
    (hLtilde_ne : Ltilde ≠ 0)
    (hLtilde_v : formOpApply k n U Ltilde v = partialExtDeriv k n U ℓ μ₀) :
    ∃ (Nd : DiffOpRing k n) (μtilde : DiffForm k n U),
      Nd ∈ weylSubalg k n S_base ∧ Nd ≠ 0 ∧ IsFreeOfDx k n U j₀ μtilde ∧
      μtilde ∈ pFormSubmodule k n U ((p : ℤ) - 1) ∧
      formOpApply k n U Nd v = partialExtDeriv k n U ℓ μtilde := by
  have hcomm_x : ∀ P ∈ weylSubalg k n S_base,
      weylGenOp k n (Sum.inl (some j₀)) * P = P * weylGenOp k n (Sum.inl (some j₀)) := by
    intro P hP
    rw [weylGenOp_inl]
    exact commute_opVar_of_mem_weylSubalg k n hS_base_free_dj₀ hP
  obtain ⟨cN, hcN_mem, hcN_eq⟩ := exists_poly_in_comm_gen k n hcomm_x hLtilde_mem
  have hcN_ne : cN ≠ 0 := by
    intro h0; rw [h0, Finsupp.sum_zero_index] at hcN_eq; exact hLtilde_ne hcN_eq
  let d := cN.support.sup id
  have hd_mem : d ∈ cN.support := by
    simpa [d] using Finset.sup_mem_of_nonempty (f := id) (Finsupp.support_nonempty_iff.mpr hcN_ne)
  let Nd : DiffOpRing k n := cN d
  have hNd_mem : Nd ∈ weylSubalg k n S_base := hcN_mem d
  have hNd_ne : Nd ≠ 0 := Finsupp.mem_support_iff.mp hd_mem
  let S_both : Set (WeylGen n) := insert (Sum.inl (some j₀)) (insert (Sum.inr (some j₀)) S_base)
  have hS_both_free : ∀ j : Fin n, j.val < ℓ → Sum.inl (some j) ∉ S_both := by
    intro j hj hmem
    rcases hmem with h1 | h2 | h3
    · have : j = j₀ := Option.some_injective _ (Sum.inl.inj h1)
      have : j.val = ℓ := (congrArg Fin.val this).trans hj₀
      omega
    · exact Sum.inl_ne_inr h2
    · exact hS_base_free j (Nat.lt_succ_of_lt hj) h3
  have hred1 : ∃ Ntilde ∈ weylSubalg k n S_both,
      opDX k n j₀ ^ d * Ltilde = (d.factorial : k) • Nd + Ntilde * opDX k n j₀ := by
    have hterm : ∀ r ∈ cN.support, ∃ R_r ∈ weylSubalg k n S_both,
        opDX k n j₀ ^ d * (weylGenOp k n (Sum.inl (some j₀)) ^ r * cN r) =
          (if r = d then (d.factorial : k) • Nd else 0) + R_r * opDX k n j₀ := by
      intro r hr
      obtain ⟨R₀, hR₀, hform⟩ := weyl_formula1 k n (some j₀) d r
      have hR₀_both : R₀ ∈ weylSubalg k n S_both := by
        refine weylSubalg_mono k n ?_ hR₀
        rintro g (rfl | rfl)
        · exact Set.mem_insert _ _
        · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
      have hcN_both : cN r ∈ weylSubalg k n S_both :=
        weylSubalg_mono k n (fun g hg ↦ Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hg))
          (hcN_mem r)
      have hcomm_dr : opDX k n j₀ * cN r = cN r * opDX k n j₀ := by
        rw [opDX_eq]
        exact commute_opD_of_mem_weylSubalg k n hS_base_free_j₀ (hcN_mem r)
      refine ⟨R₀ * cN r, (weylSubalg k n S_both).mul_mem hR₀_both hcN_both, ?_⟩
      rw [← mul_assoc, opDX_eq, weylGenOp_inl, hform, add_mul, mul_assoc, ← opDX_eq, hcomm_dr,
        ← mul_assoc]
      have hrle : r ≤ d := Finset.le_sup (f := id) hr
      by_cases hrd : r = d
      · subst hrd
        simp only [le_rfl, ↓reduceIte, tsub_self, pow_zero, Nat.descFactorial_self,
          smul_mul_assoc, one_mul, Nd]
      · have hnot : ¬ d ≤ r := by omega
        simp only [hnot, hrd, ↓reduceIte, zero_mul]
    choose Rr hRr_mem hRr_eq using hterm
    refine ⟨∑ r ∈ cN.support.attach, Rr r.val r.prop,
      (weylSubalg k n S_both).sum_mem fun r _ ↦ hRr_mem r.val r.prop, ?_⟩
    conv_lhs => rw [hcN_eq]
    rw [Finsupp.sum, Finset.mul_sum, ← Finset.sum_attach]
    have hsum : ∑ r ∈ cN.support.attach,
        opDX k n j₀ ^ d * (weylGenOp k n (Sum.inl (some j₀)) ^ r.val * cN r.val) =
        ∑ r ∈ cN.support.attach,
          ((if r.val = d then (d.factorial : k) • Nd else 0) + Rr r.val r.prop * opDX k n j₀) :=
      Finset.sum_congr rfl fun r _ ↦ hRr_eq r.val r.prop
    rw [hsum, Finset.sum_add_distrib, ← Finset.sum_mul]
    congr 1
    rw [Finset.sum_attach cN.support (fun r ↦ if r = d then (d.factorial : k) • Nd else 0),
      Finset.sum_ite_eq' cN.support d]
    simp [hd_mem]
  obtain ⟨Ntilde, hNtilde_mem, hred1_eq⟩ := hred1
  have hfac_d_ne : (d.factorial : k) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
  let π : DiffForm k n U :=
    (algebraMap k (dfiniteSubalgebra k n U) (d.factorial : k)⁻¹) •
      (formOpApply k n U (opDX k n j₀ ^ d) μ₀ -
        (-1 : ℤ) ^ (p + 1) • formOpApply k n U Ntilde u)
  have hπ_p : π ∈ pFormSubmodule k n U ((p : ℤ) - 1) :=
    (pFormSubmodule k n U _).smul_mem _
      ((pFormSubmodule k n U _).sub_mem (formOpApply_mem_pForm k n U _ hμ₀_p)
        ((pFormSubmodule k n U _).smul_mem _ (formOpApply_mem_pForm k n U _ hup)))
  have hNd_v_π : formOpApply k n U Nd v = partialExtDeriv k n U ℓ π := by
    have hdxpow_mem : opDX k n j₀ ^ d ∈ weylSubalg k n S_both := by
      refine (weylSubalg k n S_both).pow_mem ?_ d
      rw [opDX_eq, ← weylGenOp_inr]
      exact weylGenOp_mem_weylSubalg k n (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    have happ := congrArg (fun P ↦ formOpApply k n U P v) hred1_eq
    rw [formOpApply_mul, hLtilde_v, formOpApply_partialExtDeriv_comm k n U ℓ hS_both_free
        hdxpow_mem μ₀,
      formOpApply_add_left, formOpApply_smul_left, formOpApply_mul, hdx_v_eq,
      formOpApply_zsmul_right,
      formOpApply_partialExtDeriv_comm k n U ℓ hS_both_free hNtilde_mem u,
      ← partialExtDeriv_zsmul] at happ
    have hsub : (algebraMap k (dfiniteSubalgebra k n U) (d.factorial : k)) •
        formOpApply k n U Nd v =
        partialExtDeriv k n U ℓ (formOpApply k n U (opDX k n j₀ ^ d) μ₀ -
          (-1 : ℤ) ^ (p + 1) • formOpApply k n U Ntilde u) := by
      rw [partialExtDeriv_sub]
      exact eq_sub_of_add_eq happ.symm
    have hmul := congrArg
      (fun η : DiffForm k n U ↦
        (algebraMap k (dfiniteSubalgebra k n U) (d.factorial : k)⁻¹) • η) hsub
    rw [smul_smul, ← map_mul, inv_mul_cancel₀ hfac_d_ne, map_one, one_smul,
      ← partialExtDeriv_smul] at hmul
    exact hmul
  obtain ⟨π₁, μtilde, hπ₁_free, hμtilde_free, _, hμtilde_p, hπ_eq⟩ :=
    exists_decomp_dx k n U j₀ hπ_p
  refine ⟨Nd, μtilde, hNd_mem, hNd_ne, hμtilde_free, hμtilde_p, ?_⟩
  have h1 : partialExtDeriv k n U ℓ π₁ * dx k n U j₀ +
      (partialExtDeriv k n U ℓ μtilde - formOpApply k n U Nd v) = 0 := by
    have hmul_dx : partialExtDeriv k n U ℓ (π₁ * dx k n U j₀) =
        partialExtDeriv k n U ℓ π₁ * dx k n U j₀ := by
      rw [partialExtDeriv_eq, partialExtDeriv_eq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ by rw [formOpApply_mul_dx, mul_assoc]
    rw [hNd_v_π, hπ_eq, partialExtDeriv_add, hmul_dx, ← add_sub_assoc, sub_self]
  have hzero := (eq_zero_of_mul_dx_add_eq_zero k n U
    (isFreeOfDx_partialExtDeriv k n U (le_of_eq hj₀.symm) hπ₁_free)
    (isFreeOfDx_sub k n U (isFreeOfDx_partialExtDeriv k n U (le_of_eq hj₀.symm) hμtilde_free)
      (isFreeOfDx_formOpApply k n U Nd hv_free)) h1).2
  exact (sub_eq_zero.mp hzero).symm

private lemma poincare_elim_dx (k : Type*) [Field k] [CharZero k] (n : ℕ)
    (U : Type*) [Field U] [Algebra k U] [Algebra (ParamRatFunc k n) U]
    [IsScalarTower k (ParamRatFunc k n) U] [DiffExtension k n U]
    {ℓ : ℕ} (hℓ_lt : ℓ < n)
    {S_base : Set (WeylGen n)}
    (hS_base_free : ∀ j : Fin n, j.val < ℓ + 1 → Sum.inl (some j) ∉ S_base)
    (hS_base_free_j₀ : Sum.inl (some ⟨ℓ, hℓ_lt⟩) ∉ S_base)
    {p' : ℕ} {ω w μtilde μbar : DiffForm k n U} {Nd Lbar : DiffOpRing k n}
    (hNd_mem : Nd ∈ weylSubalg k n S_base) (hNd_ne : Nd ≠ 0)
    (hw_p : w ∈ pFormSubmodule k n U (p' : ℤ))
    (hdw_closed : partialExtDeriv k n U ℓ w = 0)
    (hμtilde_p : μtilde ∈ pFormSubmodule k n U (p' : ℤ))
    (hNd_ω : formOpApply k n U Nd ω =
      w * dx k n U ⟨ℓ, hℓ_lt⟩ + partialExtDeriv k n U (ℓ + 1) μtilde)
    (hLbar_mem : Lbar ∈ weylSubalg k n (insert (Sum.inr (some ⟨ℓ, hℓ_lt⟩)) S_base))
    (hLbar_ne : Lbar ≠ 0)
    (hμbar_p : μbar ∈ pFormSubmodule k n U ((p' : ℤ) - 1))
    (hLbar_w : formOpApply k n U Lbar w = partialExtDeriv k n U ℓ μbar) :
    ∃ (L : DiffOpRing k n) (μ : DiffForm k n U),
      L ∈ weylSubalg k n S_base ∧ L ≠ 0 ∧
      μ ∈ pFormSubmodule k n U (p' : ℤ) ∧
      formOpApply k n U L ω = partialExtDeriv k n U (ℓ + 1) μ := by
  let j₀ : Fin n := ⟨ℓ, hℓ_lt⟩
  let S_both : Set (WeylGen n) := insert (Sum.inl (some j₀)) (insert (Sum.inr (some j₀)) S_base)
  have hS_both_free : ∀ j : Fin n, j.val < ℓ → Sum.inl (some j) ∉ S_both := by
    intro j hj hmem
    rcases hmem with h1 | h2 | h3
    · have : j = j₀ := Option.some_injective _ (Sum.inl.inj h1)
      have : j.val = ℓ := congrArg Fin.val this
      omega
    · exact Sum.inl_ne_inr h2
    · exact hS_base_free j (Nat.lt_succ_of_lt hj) h3
  have hcomm_dx : ∀ P ∈ weylSubalg k n S_base,
      weylGenOp k n (Sum.inr (some j₀)) * P = P * weylGenOp k n (Sum.inr (some j₀)) := by
    intro P hP
    rw [weylGenOp_inr]
    exact commute_opD_of_mem_weylSubalg k n hS_base_free_j₀ hP
  obtain ⟨cM, hcM_mem, hcM_eq⟩ := exists_poly_in_comm_gen k n hcomm_dx hLbar_mem
  have hcM_ne : cM.support.Nonempty := by
    rw [Finsupp.support_nonempty_iff]
    intro h0; rw [h0, Finsupp.sum_zero_index] at hcM_eq; exact hLbar_ne hcM_eq
  let e₁ := cM.support.min' hcM_ne
  have he₁_mem : e₁ ∈ cM.support := Finset.min'_mem cM.support hcM_ne
  let Me₁ : DiffOpRing k n := cM e₁
  have hMe₁_mem : Me₁ ∈ weylSubalg k n S_base := hcM_mem e₁
  have hMe₁_ne : Me₁ ≠ 0 := Finsupp.mem_support_iff.mp he₁_mem
  let β : k := (-1 : k) ^ e₁ * (e₁.factorial : k)
  have hβ_ne : β ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero e₁))
  have hred2 : ∃ Mtilde ∈ weylSubalg k n S_both,
      opX k n j₀ ^ e₁ * Lbar = β • Me₁ + opDX k n j₀ * Mtilde := by
    have hterm : ∀ r ∈ cM.support, ∃ R_r ∈ weylSubalg k n S_both,
        opX k n j₀ ^ e₁ * (weylGenOp k n (Sum.inr (some j₀)) ^ r * cM r) =
          (if r = e₁ then β • Me₁ else 0) + opDX k n j₀ * R_r := by
      intro r hr
      obtain ⟨R₀, hR₀, hform⟩ := weyl_formula2 k n (some j₀) e₁ r
      have hR₀_both : R₀ ∈ weylSubalg k n S_both := by
        refine weylSubalg_mono k n ?_ hR₀
        rintro g (rfl | rfl)
        · exact Set.mem_insert _ _
        · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
      have hcM_both : cM r ∈ weylSubalg k n S_both :=
        weylSubalg_mono k n (fun g hg ↦ Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hg))
          (hcM_mem r)
      refine ⟨R₀ * cM r, (weylSubalg k n S_both).mul_mem hR₀_both hcM_both, ?_⟩
      rw [← mul_assoc, ← opVar_some, weylGenOp_inr, hform, add_mul, mul_assoc, ← opDX_eq]
      have hrge : e₁ ≤ r := Finset.min'_le cM.support r hr
      by_cases hre : r = e₁
      · subst hre
        simp only [le_rfl, ↓reduceIte, tsub_self, pow_zero, Nat.descFactorial_self,
          smul_mul_assoc, one_mul, β, Me₁]
      · have hnot : ¬ r ≤ e₁ := by omega
        simp only [hnot, hre, ↓reduceIte, zero_mul]
    choose Rr hRr_mem hRr_eq using hterm
    refine ⟨∑ r ∈ cM.support.attach, Rr r.val r.prop,
      (weylSubalg k n S_both).sum_mem fun r _ ↦ hRr_mem r.val r.prop, ?_⟩
    conv_lhs => rw [hcM_eq]
    rw [Finsupp.sum, Finset.mul_sum, ← Finset.sum_attach]
    have hsum : ∑ r ∈ cM.support.attach,
        opX k n j₀ ^ e₁ * (weylGenOp k n (Sum.inr (some j₀)) ^ r.val * cM r.val) =
        ∑ r ∈ cM.support.attach,
          ((if r.val = e₁ then β • Me₁ else 0) + opDX k n j₀ * Rr r.val r.prop) :=
      Finset.sum_congr rfl fun r _ ↦ hRr_eq r.val r.prop
    rw [hsum, Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_attach cM.support (fun r ↦ if r = e₁ then β • Me₁ else 0),
      Finset.sum_ite_eq' cM.support e₁]
    simp [he₁_mem]
  obtain ⟨Mtilde, hMtilde_mem, hred2_eq⟩ := hred2
  have hxpow_mem : opX k n j₀ ^ e₁ ∈ weylSubalg k n S_both := by
    refine (weylSubalg k n S_both).pow_mem ?_ e₁
    rw [← opVar_some, ← weylGenOp_inl]
    exact weylGenOp_mem_weylSubalg k n (Set.mem_insert _ _)
  have hβMe₁_w : formOpApply k n U (β • Me₁) w =
      partialExtDeriv k n U ℓ (formOpApply k n U (opX k n j₀ ^ e₁) μbar) -
        formOpApply k n U (opDX k n j₀) (formOpApply k n U Mtilde w) := by
    have happ := congrArg (fun P ↦ formOpApply k n U P w) hred2_eq
    rw [formOpApply_mul, hLbar_w,
      formOpApply_partialExtDeriv_comm k n U ℓ hS_both_free hxpow_mem μbar,
      formOpApply_add_left, formOpApply_mul] at happ
    exact eq_sub_of_add_eq happ.symm
  have hMtilde_w_d : partialExtDeriv k n U (ℓ + 1) (formOpApply k n U Mtilde w) =
      (-1 : ℤ) ^ p' • (formOpApply k n U (opDX k n j₀) (formOpApply k n U Mtilde w) *
        dx k n U j₀) := by
    rw [partialExtDeriv_succ k n U hℓ_lt,
      ← formOpApply_partialExtDeriv_comm k n U ℓ hS_both_free hMtilde_mem w,
      hdw_closed, formOpApply_zero_right, zero_add,
      dx_mul_of_mem_pForm k n U j₀ (formOpApply_mem_pForm k n U _
        (formOpApply_mem_pForm k n U Mtilde hw_p))]
  have hneg_dx_Mtilde : -(formOpApply k n U (opDX k n j₀) (formOpApply k n U Mtilde w) *
        dx k n U j₀) =
      partialExtDeriv k n U (ℓ + 1) ((-1 : ℤ) ^ (p' + 1) • formOpApply k n U Mtilde w) := by
    rw [partialExtDeriv_zsmul, hMtilde_w_d, smul_smul, pow_succ', neg_one_mul, neg_mul,
      ← pow_add, show p' + p' = 2 * p' by omega, pow_mul, neg_one_sq, one_pow, neg_smul,
      one_zsmul]
  let L : DiffOpRing k n := (β • Me₁) * Nd
  let μ : DiffForm k n U :=
    formOpApply k n U (opX k n j₀ ^ e₁) μbar * dx k n U j₀ +
      (-1 : ℤ) ^ (p' + 1) • formOpApply k n U Mtilde w +
      formOpApply k n U (β • Me₁) μtilde
  refine ⟨L, μ,
    (weylSubalg k n S_base).mul_mem ((weylSubalg k n S_base).smul_mem hMe₁_mem β) hNd_mem,
    mul_ne_zero (smul_ne_zero hβ_ne hMe₁_ne) hNd_ne, ?_, ?_⟩
  · refine (pFormSubmodule k n U (p' : ℤ)).add_mem
      ((pFormSubmodule k n U (p' : ℤ)).add_mem ?_ ?_) ?_
    · have hbar := mul_dx_mem_pForm k n U j₀
        (formOpApply_mem_pForm k n U (opX k n j₀ ^ e₁) hμbar_p)
      simpa [sub_add_cancel] using hbar
    · exact (pFormSubmodule k n U (p' : ℤ)).smul_mem _ (formOpApply_mem_pForm k n U Mtilde hw_p)
    · exact formOpApply_mem_pForm k n U (β • Me₁) hμtilde_p
  · dsimp only [L, μ]
    rw [formOpApply_mul, hNd_ω, formOpApply_add_right, formOpApply_mul_dx,
      formOpApply_partialExtDeriv_comm k n U (ℓ + 1) hS_base_free
        ((weylSubalg k n S_base).smul_mem hMe₁_mem β) μtilde,
      hβMe₁_w, sub_mul, ← partialExtDeriv_mul_dx k n U hℓ_lt, sub_eq_add_neg,
      hneg_dx_Mtilde, partialExtDeriv_add, partialExtDeriv_add]

section PoincareTheorem

variable (k : Type*) [Field k] [CharZero k] (n : ℕ)
variable (U : Type*) [Field U] [Algebra k U] [Algebra (ParamRatFunc k n) U]
  [IsScalarTower k (ParamRatFunc k n) U] [DiffExtension k n U]

/-- **Theorem (`THM:ppl`, `main.tex:336-426`)** (and constructive step justification of
**Algorithm 1 `ALG:telescopers`**, `main.tex:449-466`):
For `0 ≤ s ≤ n`, `V ⊆ {x_{s+1}, …, x_n, ∂_{x_{s+1}}, …, ∂_{x_n}}` with `|V| = n - s`, and a
homogeneous `p`-form `ω ∈ ⋀^p(ℳ)` satisfying `d_s(ω) = 0`, there exist a nonzero operator
`L ∈ k⟨{t, ∂_t} ∪ V⟩` and a `(p - 1)`-form `μ ∈ ⋀^{p-1}(ℳ)` such that `L(ω) = d_s(μ)`. -/
theorem parameterized_poincare_theorem {s : ℕ} (hs : s ≤ n) (V : Finset (WeylGen n))
    (hV_sub : ∀ g ∈ V, ∃ i : Fin n, s ≤ i.val ∧ (g = Sum.inl (some i) ∨ g = Sum.inr (some i)))
    (hV_card : V.card = n - s) {p : ℕ} {ω : DiffForm k n U}
    (hωp : ω ∈ pFormSubmodule k n U (p : ℤ))
    (hclosed : partialExtDeriv k n U s ω = 0) :
    ∃ (L : DiffOpRing k n) (μ : DiffForm k n U),
      L ∈ weylSubalg k n ({Sum.inl none, Sum.inr none} ∪ (V : Set (WeylGen n))) ∧
      L ≠ 0 ∧ μ ∈ pFormSubmodule k n U ((p : ℤ) - 1) ∧
      formOpApply k n U L ω = partialExtDeriv k n U s μ := by
  classical
  induction s generalizing p ω V with
  | zero =>
    let eqv := (Fintype.equivFin (Finset (Fin n))).symm
    let f : Fin (Fintype.card (Finset (Fin n))) → U :=
      fun idx ↦ (formCoeff k n U ω (eqv idx)).val
    have hf : ∀ idx, IsDFinite k n U (f idx) := fun idx ↦
      (mem_dfiniteSubalgebra_iff k n U (f idx)).mp (formCoeff k n U ω (eqv idx)).prop
    have hV_sub' : ∀ g ∈ V, ∃ r : Fin n, r ∉ (∅ : Finset (Fin n)) ∧
        (g = Sum.inl (some r) ∨ g = Sum.inr (some r)) := by
      intro g hg
      obtain ⟨r, _, h⟩ := hV_sub g hg
      exact ⟨r, Finset.notMem_empty r, h⟩
    obtain ⟨L, hLV, hLne, hLkill⟩ :=
      compatible_systems_corollary k n U f hf ∅ V hV_sub' (by simpa using hV_card)
        (fun _ h ↦ (Finset.notMem_empty _ h).elim)
    refine ⟨L, 0, hLV, hLne, (pFormSubmodule k n U ((p : ℤ) - 1)).zero_mem, ?_⟩
    rw [partialExtDeriv_zero]
    apply diffForm_ext k n U
    intro t
    rw [formCoeff_formOpApply, formCoeff_zero]
    apply Subtype.ext
    have hkill := hLkill (eqv.symm t)
    simpa [f, eqv] using hkill
  | succ ℓ ih =>
    have hℓ_lt : ℓ < n := Nat.lt_of_succ_le hs
    let j₀ : Fin n := ⟨ℓ, hℓ_lt⟩
    let S_base : Set (WeylGen n) := {Sum.inl none, Sum.inr none} ∪ (V : Set (WeylGen n))
    have hS_base_free : ∀ j : Fin n, j.val < ℓ + 1 → Sum.inl (some j) ∉ S_base := by
      intro j hj hmem
      rcases hmem with (h | h) | hV
      · cases h
      · cases h
      · obtain ⟨i, hi, h | h⟩ := hV_sub _ hV
        · have hij : j = i := Option.some_injective _ (Sum.inl.inj h)
          omega
        · cases h
    have hS_base_free_j₀ : Sum.inl (some j₀) ∉ S_base := hS_base_free j₀ (Nat.lt_succ_self ℓ)
    have hS_base_free_dj₀ : Sum.inr (some j₀) ∉ S_base := by
      intro hmem
      rcases hmem with (h | h) | hV
      · cases h
      · cases h
      · obtain ⟨i, hi, h | h⟩ := hV_sub _ hV
        · cases h
        · have hij : j₀ = i := Option.some_injective _ (Sum.inr.inj h)
          have : ℓ = i.val := congrArg Fin.val hij
          omega
    -- Step 1: Decompose `ω = u * dx j₀ + v` with `u, v` free of `dx j₀`.
    obtain ⟨u, v, hu_free, hv_free, hup, hvp, hω_eq⟩ := exists_decomp_dx k n U j₀ hωp
    -- Extract `d_ℓ(v) = 0` and `d_ℓ(u) + (-1)^p • ∂_{x_{j₀}}(v) = 0` from `d_{ℓ+1}(ω) = 0`:
    have hdecomp_closed :
        (partialExtDeriv k n U ℓ u + (-1 : ℤ) ^ p • formOpApply k n U (opDX k n j₀) v) *
          dx k n U j₀ + partialExtDeriv k n U ℓ v = 0 := by
      have h1 := hclosed
      rw [hω_eq, partialExtDeriv_add, partialExtDeriv_mul_dx k n U hℓ_lt u,
        partialExtDeriv_succ k n U hℓ_lt v,
        dx_mul_of_mem_pForm k n U j₀ (formOpApply_mem_pForm k n U (opDX k n j₀) hvp)] at h1
      rw [add_mul, smul_mul_assoc]
      calc
        partialExtDeriv k n U ℓ u * dx k n U j₀ +
            (-1 : ℤ) ^ p • (formOpApply k n U (opDX k n j₀) v * dx k n U j₀) +
            partialExtDeriv k n U ℓ v
          = partialExtDeriv k n U ℓ u * dx k n U j₀ +
              (partialExtDeriv k n U ℓ v +
                (-1 : ℤ) ^ p • (formOpApply k n U (opDX k n j₀) v * dx k n U j₀)) := by abel
        _ = 0 := h1
    have hfree1 : IsFreeOfDx k n U j₀
        (partialExtDeriv k n U ℓ u + (-1 : ℤ) ^ p • formOpApply k n U (opDX k n j₀) v) :=
      isFreeOfDx_add k n U (isFreeOfDx_partialExtDeriv k n U le_rfl hu_free)
        (isFreeOfDx_zsmul k n U _ (isFreeOfDx_formOpApply k n U _ hv_free))
    have hfree2 : IsFreeOfDx k n U j₀ (partialExtDeriv k n U ℓ v) :=
      isFreeOfDx_partialExtDeriv k n U le_rfl hv_free
    obtain ⟨hdu_dv, hdv_closed⟩ := eq_zero_of_mul_dx_add_eq_zero k n U hfree1 hfree2 hdecomp_closed
    have hdx_v_eq : formOpApply k n U (opDX k n j₀) v =
        (-1 : ℤ) ^ (p + 1) • partialExtDeriv k n U ℓ u := by
      have hneg : (-1 : ℤ) ^ p • formOpApply k n U (opDX k n j₀) v =
          -partialExtDeriv k n U ℓ u := eq_neg_of_add_eq_zero_right hdu_dv
      have hmul := congrArg (fun η : DiffForm k n U ↦ (-1 : ℤ) ^ p • η) hneg
      rw [smul_smul, ← pow_add, show p + p = 2 * p by omega, pow_mul, neg_one_sq, one_pow,
        one_zsmul, smul_neg] at hmul
      rw [hmul, pow_succ', neg_one_mul, neg_smul]
    -- Step 2: Apply IH to `v` with `V₁ = insert (Sum.inl (some j₀)) V`.
    let V₁ : Finset (WeylGen n) := insert (Sum.inl (some j₀)) V
    have hj₀_ni_V : Sum.inl (some j₀) ∉ V := fun h ↦ hS_base_free_j₀ (Or.inr h)
    have hV₁_sub : ∀ g ∈ V₁, ∃ i : Fin n, ℓ ≤ i.val ∧
        (g = Sum.inl (some i) ∨ g = Sum.inr (some i)) := by
      intro g hg
      rcases Finset.mem_insert.mp hg with rfl | hgV
      · exact ⟨j₀, le_rfl, Or.inl rfl⟩
      · obtain ⟨i, hi, h⟩ := hV_sub g hgV
        exact ⟨i, by omega, h⟩
    have hV₁_card : V₁.card = n - ℓ := by
      rw [Finset.card_insert_of_notMem hj₀_ni_V, hV_card]; omega
    obtain ⟨Ltilde, μ₀, hLtilde_mem, hLtilde_ne, hμ₀_p, hLtilde_v⟩ :=
      ih (Nat.le_of_succ_le hs) V₁ hV₁_sub hV₁_card hvp hdv_closed
    -- Step 3: Eliminate `x_{j₀}` from `Ltilde` using Formula (1).
    have hS₁_eq : ({Sum.inl none, Sum.inr none} ∪ (V₁ : Set (WeylGen n))) =
        insert (Sum.inl (some j₀)) S_base := by
      ext g
      simp only [V₁, S_base, Finset.coe_insert, Set.mem_union, Set.mem_insert_iff,
        Set.mem_singleton_iff, Finset.mem_coe]
      tauto
    rw [hS₁_eq] at hLtilde_mem
    obtain ⟨Nd, μtilde, hNd_mem, hNd_ne, hμtilde_free, hμtilde_p, hNd_v⟩ :=
      poincare_elim_x k n U j₀ rfl hS_base_free hS_base_free_j₀ hS_base_free_dj₀ hv_free
        hup hμ₀_p hdx_v_eq hLtilde_mem hLtilde_ne hLtilde_v
    -- Handle `p = 0` directly: `u = 0` and `μtilde = 0`, so `Nd(ω) = 0 = d_{ℓ+1}(0)`!
    cases p with
    | zero =>
      have hu0 : u = 0 := by
        rw [mem_pFormSubmodule_iff] at hup
        apply diffForm_ext k n U; intro t; rw [formCoeff_zero]
        by_contra ht; have := hup t ht; omega
      have hμ0 : μtilde = 0 := by
        rw [mem_pFormSubmodule_iff] at hμtilde_p
        apply diffForm_ext k n U; intro t; rw [formCoeff_zero]
        by_contra ht; have := hμtilde_p t ht; omega
      refine ⟨Nd, 0, hNd_mem, hNd_ne, (pFormSubmodule k n U _).zero_mem, ?_⟩
      rw [hω_eq, hu0, zero_mul, zero_add, hNd_v, hμ0, partialExtDeriv_zero_arg,
        partialExtDeriv_zero_arg]
    | succ p' =>
      -- Step 4: `Nd(ω) = w * dx j₀ + d_{ℓ+1}(μtilde)`, `w = Nd(u) - (-1)^p' • ∂_{x_{j₀}}(μtilde)`.
      have hp'_eq : ((p' + 1 : ℕ) : ℤ) - 1 = (p' : ℤ) := by omega
      rw [hp'_eq] at hup hμtilde_p
      obtain ⟨w, hw_def⟩ : ∃ w : DiffForm k n U,
          w = formOpApply k n U Nd u -
            (-1 : ℤ) ^ p' • formOpApply k n U (opDX k n j₀) μtilde := ⟨_, rfl⟩
      have hw_free : IsFreeOfDx k n U j₀ w := by
        rw [hw_def]
        exact isFreeOfDx_sub k n U (isFreeOfDx_formOpApply k n U Nd hu_free)
          (isFreeOfDx_zsmul k n U _ (isFreeOfDx_formOpApply k n U _ hμtilde_free))
      have hw_p : w ∈ pFormSubmodule k n U (p' : ℤ) := by
        rw [hw_def]
        exact (pFormSubmodule k n U (p' : ℤ)).sub_mem (formOpApply_mem_pForm k n U Nd hup)
          ((pFormSubmodule k n U (p' : ℤ)).smul_mem _
            (formOpApply_mem_pForm k n U (opDX k n j₀) hμtilde_p))
      have hNd_ω : formOpApply k n U Nd ω =
          w * dx k n U j₀ + partialExtDeriv k n U (ℓ + 1) μtilde := by
        rw [hω_eq, formOpApply_add_right, formOpApply_mul_dx, hNd_v,
          partialExtDeriv_succ k n U hℓ_lt μtilde,
          dx_mul_of_mem_pForm k n U j₀ (formOpApply_mem_pForm k n U (opDX k n j₀) hμtilde_p),
          hw_def]
        exact ring_sub_zsmul_mul_add ((-1 : ℤ) ^ p') (formOpApply k n U Nd u)
          (formOpApply k n U (opDX k n j₀) μtilde) (partialExtDeriv k n U ℓ μtilde) (dx k n U j₀)
      -- Step 5: Show `d_ℓ(w) = 0`.
      have hdw_closed : partialExtDeriv k n U ℓ w = 0 := by
        have h0 : partialExtDeriv k n U (ℓ + 1) (formOpApply k n U Nd ω) = 0 := by
          rw [← formOpApply_partialExtDeriv_comm k n U (ℓ + 1) hS_base_free hNd_mem ω,
            hclosed, formOpApply_zero_right]
        rw [hNd_ω, partialExtDeriv_add, partialExtDeriv_mul_dx k n U hℓ_lt w,
          partialExtDeriv_comp_self, add_zero] at h0
        have h0' : partialExtDeriv k n U ℓ w * dx k n U j₀ + 0 = 0 := by
          rw [add_zero]; exact h0
        exact (eq_zero_of_mul_dx_add_eq_zero k n U
          (isFreeOfDx_partialExtDeriv k n U le_rfl hw_free) (isFreeOfDx_zero k n U j₀) h0').1
      -- Step 6: Apply IH to `w ∈ ⋀^{p'}(ℳ)` with `V₂ = insert (Sum.inr (some j₀)) V`.
      let V₂ : Finset (WeylGen n) := insert (Sum.inr (some j₀)) V
      have hdj₀_ni_V : Sum.inr (some j₀) ∉ V := fun h ↦ hS_base_free_dj₀ (Or.inr h)
      have hV₂_sub : ∀ g ∈ V₂, ∃ i : Fin n, ℓ ≤ i.val ∧
          (g = Sum.inl (some i) ∨ g = Sum.inr (some i)) := by
        intro g hg
        rcases Finset.mem_insert.mp hg with rfl | hgV
        · exact ⟨j₀, le_rfl, Or.inr rfl⟩
        · obtain ⟨i, hi, h⟩ := hV_sub g hgV
          exact ⟨i, by omega, h⟩
      have hV₂_card : V₂.card = n - ℓ := by
        rw [Finset.card_insert_of_notMem hdj₀_ni_V, hV_card]; omega
      obtain ⟨Lbar, μbar, hLbar_mem, hLbar_ne, hμbar_p, hLbar_w⟩ :=
        ih (Nat.le_of_succ_le hs) V₂ hV₂_sub hV₂_card hw_p hdw_closed
      -- Steps 7–8: Eliminate `∂_{x_{j₀}}` from `Lbar` using Formula (2) and assemble `L, μ`.
      have hS₂_eq : ({Sum.inl none, Sum.inr none} ∪ (V₂ : Set (WeylGen n))) =
          insert (Sum.inr (some j₀)) S_base := by
        ext g
        simp only [V₂, S_base, Finset.coe_insert, Set.mem_union, Set.mem_insert_iff,
          Set.mem_singleton_iff, Finset.mem_coe]
        constructor
        · rintro ((rfl | rfl) | (rfl | hg))
          · exact Or.inr (Or.inl (Or.inl rfl))
          · exact Or.inr (Or.inl (Or.inr rfl))
          · exact Or.inl rfl
          · exact Or.inr (Or.inr hg)
        · rintro (rfl | ((rfl | rfl) | hg))
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl (Or.inl rfl)
          · exact Or.inl (Or.inr rfl)
          · exact Or.inr (Or.inr hg)
      rw [hS₂_eq] at hLbar_mem
      obtain ⟨L, μ, hL_mem, hL_ne, hμ_p, hL_ω⟩ :=
        poincare_elim_dx k n U hℓ_lt hS_base_free hS_base_free_j₀ hNd_mem hNd_ne hw_p hdw_closed
          hμtilde_p hNd_ω hLbar_mem hLbar_ne hμbar_p hLbar_w
      exact ⟨L, μ, hL_mem, hL_ne, by rw [hp'_eq]; exact hμ_p, hL_ω⟩

/-- **Remark 1 (1)** (`rem:form`, `main.tex:345-346`):
For a `0`-form `ω = f ∈ R`, `d_s(f) = 0` iff `∂_{x_j}(f) = 0` for all `j < s`. -/
theorem partialExtDeriv_zeroForm_eq_zero_iff (s : ℕ) (f : dfiniteSubalgebra k n U) :
    partialExtDeriv k n U s (f • (1 : DiffForm k n U)) = 0 ↔
      ∀ j : Fin n, j.val < s → extDerivX k n U j f.val = 0 := by
  have hform : partialExtDeriv k n U s (f • (1 : DiffForm k n U)) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < s),
        dfiniteOpApply k n U (opDX k n j) f • formBasis k n U {j} := by
    rw [partialExtDeriv_eq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← formBasis_empty, formOpApply_smul_formBasis, mul_smul_comm, formBasis_empty, mul_one,
      formBasis_singleton]
  rw [hform]
  constructor
  · intro h j hj
    have hc := congrArg (fun η ↦ (formCoeff k n U η {j}).val) h
    rw [formCoeff_sum, formCoeff_zero] at hc
    have hterm : ∀ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < s),
        formCoeff k n U (dfiniteOpApply k n U (opDX k n i) f • formBasis k n U {i}) {j} =
          if i = j then dfiniteOpApply k n U (opDX k n j) f else 0 := by
      intro i _
      rw [formCoeff_smul, formCoeff_formBasis]
      by_cases hij : i = j
      · subst hij; simp
      · have hne : ({i} : Finset (Fin n)) ≠ {j} := fun h' ↦ hij (Finset.singleton_injective h')
        simp [hij, hne]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq'] at hc
    have hj_mem : j ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < s) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
    simp only [hj_mem, ↓reduceIte, dfiniteOpApply_val, opDX_eq, opApply_opD] at hc
    simpa [extDerivX_eq] using hc
  · intro h
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjlt : j.val < s := (Finset.mem_filter.mp hj).2
    have h0 : dfiniteOpApply k n U (opDX k n j) f = 0 := by
      apply Subtype.ext
      simp only [dfiniteOpApply_val, opDX_eq, opApply_opD, ZeroMemClass.coe_zero]
      simpa [extDerivX_eq] using h j hjlt
    rw [h0, zero_smul]

/-- **Parameterized Poincaré Lemma (`LM:ppl`, `main.tex:268-271`)**:
If a homogeneous `p`-form `ω ∈ ⋀^p(ℳ)` is `∂_t`-closed, then it is `∂_t`-exact (i.e. admits a
telescoper `L ∈ k(t)⟨∂_t⟩ \ {0}`). -/
theorem parameterized_poincare_lemma {p : ℕ} {ω : DiffForm k n U}
    (hωp : ω ∈ pFormSubmodule k n U (p : ℤ)) (hclosed : IsDtClosed k n U ω) :
    IsDtExact k n U ω := by
  obtain ⟨L₁, hL₁, hL₁_ne, hL₁_closed⟩ := (isDtClosed_iff k n U ω).mp hclosed
  rw [isClosedForm_iff, extDeriv_eq] at hL₁_closed
  obtain ⟨L₂, μ, hL₂_mem, hL₂_ne, _, hL₂_eq⟩ :=
    parameterized_poincare_theorem k n U (le_refl n) ∅ (fun _ h ↦ (Finset.notMem_empty _ h).elim)
      (by simp) (formOpApply_mem_pForm k n U L₁ hωp) hL₁_closed
  have hL₂_T : L₂ ∈ diffOpTSubalg k n :=
    weylT_le_diffOpTSubalg k n (by simpa using hL₂_mem)
  rw [isDtExact_iff]
  refine ⟨L₂ * L₁, (diffOpTSubalg k n).mul_mem hL₂_T hL₁, mul_ne_zero hL₂_ne hL₁_ne, ?_⟩
  rw [isExactForm_iff]
  refine ⟨μ, ?_⟩
  rw [formOpApply_mul, extDeriv_eq]
  exact hL₂_eq

/-- **Reduction to Problem 1 (`main.tex:476-486`)**:
A homogeneous `p`-form `ω ∈ ⋀^p(ℳ)` has a telescoper iff there exists a nonzero operator
`L ∈ k⟨t, ∂_t⟩` annihilating every coefficient of `d(ω)`. -/
theorem has_telescoper_iff_exists_ann_extDeriv {p : ℕ} {ω : DiffForm k n U}
    (hωp : ω ∈ pFormSubmodule k n U (p : ℤ)) :
    (∃ L : DiffOpRing k n, IsTelescoper k n U L ω) ↔
      ∃ L ∈ weylSubalg k n {Sum.inl none, Sum.inr none}, L ≠ 0 ∧
        ∀ s : Finset (Fin n), opApply k n U L (formCoeff k n U (extDeriv k n U ω) s).val = 0 := by
  constructor
  · rintro ⟨L, htel⟩
    obtain ⟨hL, hLne, hEx⟩ := (isTelescoper_iff k n U L ω).mp htel
    obtain ⟨η, hη⟩ := (isExactForm_iff k n U _).mp hEx
    obtain ⟨q, hq_ne, hqL_mem⟩ := exists_clear_denom_diffOpT k n hL
    let qOp : DiffOpRing k n :=
      opC k n (ratFuncToParam k n (algebraMap (Polynomial k) (RatFunc k) q))
    have hqOp_ne : qOp ≠ 0 := by
      intro h0
      have h1 : ratFuncToParam k n (algebraMap (Polynomial k) (RatFunc k) q) = 0 :=
        opC_injective k n (by simpa [qOp] using h0)
      have h2 : algebraMap (Polynomial k) (RatFunc k) q = 0 :=
        ratFuncToParam_injective k n (by simpa using h1)
      exact hq_ne (FaithfulSMul.algebraMap_injective (Polynomial k) (RatFunc k) (by simpa using h2))
    refine ⟨qOp * L, hqL_mem, mul_ne_zero hqOp_ne hLne, fun s ↦ ?_⟩
    have hkill : formOpApply k n U (qOp * L) (extDeriv k n U ω) = 0 := by
      rw [formOpApply_mul, formOpApply_extDeriv_comm_of_mem_diffOpT k n U hL ω, hη,
        extDeriv_comp_self, formOpApply_zero_right]
    have hc := congrArg (fun θ ↦ (formCoeff k n U θ s).val) hkill
    simpa using hc
  · rintro ⟨L, hL, hLne, hkill⟩
    have hL_T : L ∈ diffOpTSubalg k n := weylT_le_diffOpTSubalg k n hL
    have hclosed : IsDtClosed k n U ω := by
      rw [isDtClosed_iff]
      refine ⟨L, hL_T, hLne, ?_⟩
      rw [isClosedForm_iff, ← formOpApply_extDeriv_comm_of_mem_diffOpT k n U hL_T ω]
      apply diffForm_ext k n U
      intro s
      rw [formCoeff_formOpApply, formCoeff_zero]
      apply Subtype.ext
      rw [dfiniteOpApply_val, ZeroMemClass.coe_zero]
      exact hkill s
    exact (isDtExact_iff_exists_telescoper k n U ω).mp
      (parameterized_poincare_lemma k n U hωp hclosed)

end PoincareTheorem

section CalabiYauExample

variable (k : Type*) [Field k] [CharZero k]

/-- The mirror-quintic polynomial `W(t) = ∑_{i=1}^5 x_i^5 - 5 t ∏_{i=1}^5 x_i`
in `K = k(t, x₁, …, x₅)` (**Example 1 `EX:calabi-yau`**, `main.tex:188-194`). -/
def calabiYauPoly : ParamPoly k 5 :=
  (∑ i : Fin 5, polyX k 5 i ^ 5) -
    (5 : k) • (polyT k 5 * ∏ i : Fin 5, polyX k 5 i)

/-- The denominator `W(t)` viewed in `K = k(t, x₁, …, x₅)`. -/
def calabiYauW : ParamRatFunc k 5 :=
  algebraMap (ParamPoly k 5) (ParamRatFunc k 5) (calabiYauPoly k)

omit [CharZero k] in
theorem calabiYauPoly_ne_zero : calabiYauPoly k ≠ 0 := by
  intro h0
  let m : Option (Fin 5) →₀ ℕ := Finsupp.single (some (0 : Fin 5)) 5
  have hc := congrArg (fun p : ParamPoly k 5 ↦ MvPolynomial.lcoeff k m p) h0
  simp only [map_zero, calabiYauPoly, map_sub, map_sum, map_smul, MvPolynomial.lcoeff_apply] at hc
  have h1 : ∀ i : Fin 5, (polyX k 5 i ^ 5).coeff m = if i = 0 then 1 else 0 := by
    intro i
    rw [polyX_eq, MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]
    by_cases hi : i = 0
    · subst hi; simp [m]
    · have hne : Finsupp.single (some i : Option (Fin 5)) 5 ≠ m := by
        intro heq
        have := congrArg (fun f : Option (Fin 5) →₀ ℕ ↦ f (some i)) heq
        simp only [m, Finsupp.single_eq_same, Finsupp.single_apply, Option.some.injEq,
          Ne.symm hi, ↓reduceIte] at this
        omega
      simp [hi, hne]
  have h2 : (polyT k 5 * ∏ i : Fin 5, polyX k 5 i).coeff m = 0 := by
    have hprod : polyT k 5 * ∏ i : Fin 5, polyX k 5 i =
        MvPolynomial.monomial (∑ v : Option (Fin 5), Finsupp.single v 1) (1 : k) := by
      have hXprod : ∀ s : Finset (Option (Fin 5)),
          (∏ v ∈ s, (MvPolynomial.X v : ParamPoly k 5)) =
            MvPolynomial.monomial (∑ v ∈ s, Finsupp.single v 1) (1 : k) := by
        intro s
        classical
        induction s using Finset.induction with
        | empty => simp [MvPolynomial.monomial_zero']
        | insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, MvPolynomial.X,
            MvPolynomial.monomial_mul_monomial, one_mul]
      rw [← hXprod Finset.univ, Fintype.prod_option, polyT_eq]
      congr 1
      refine Finset.prod_congr rfl fun i _ ↦ polyX_eq k 5 i
    rw [hprod, MvPolynomial.coeff_monomial]
    have hne : (∑ v : Option (Fin 5), Finsupp.single v 1) ≠ m := by
      intro heq
      have := congrArg (fun f : Option (Fin 5) →₀ ℕ ↦ f none) heq
      have hsum_app : ∀ (s : Finset (Option (Fin 5)))
          (fn : Option (Fin 5) → Option (Fin 5) →₀ ℕ),
          (∑ v ∈ s, fn v) none = ∑ v ∈ s, fn v none := by
        intro s fn
        classical
        induction s using Finset.induction with
        | empty => simp
        | insert a s ha ih => rw [Finset.sum_insert ha, Finsupp.add_apply, ih, Finset.sum_insert ha]
      rw [hsum_app] at this
      simp only [Finsupp.single_apply, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, m] at this
      simp at this
    simp only [hne, ↓reduceIte]
  rw [Finset.sum_congr rfl (fun i _ ↦ h1 i), h2] at hc
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, smul_zero, sub_zero] at hc
  exact one_ne_zero hc

omit [CharZero k] in
theorem calabiYauW_ne_zero : calabiYauW k ≠ 0 := fun h ↦
  calabiYauPoly_ne_zero k
    (FaithfulSMul.algebraMap_injective (ParamPoly k 5) (ParamRatFunc k 5)
      (by simpa [calabiYauW] using h))

omit [CharZero k] in
/-- Euler's homogeneous identity `∑_{i=0}^4 x_i ∂_{x_i}(W) = 5 W` for the mirror-quintic `W(t)`. -/
theorem calabiYau_euler :
    ∑ i : Fin 5, varX k 5 i * derivX k 5 i (calabiYauW k) =
      (5 : ParamRatFunc k 5) * calabiYauW k := by
  have hpoly : ∑ i : Fin 5, polyX k 5 i * MvPolynomial.pderiv (some i) (calabiYauPoly k) =
      (5 : ParamPoly k 5) * calabiYauPoly k := by
    have hderiv_i : ∀ i : Fin 5,
        MvPolynomial.pderiv (some i) (calabiYauPoly k) =
          (5 : ParamPoly k 5) * polyX k 5 i ^ 4 -
            (5 : k) • (polyT k 5 * ∏ j ∈ Finset.univ.erase i, polyX k 5 j) := by
      intro i
      unfold calabiYauPoly
      rw [map_sub, map_sum, (MvPolynomial.pderiv (some i)).map_smul, Derivation.leibniz,
        smul_eq_mul, smul_eq_mul]
      have hsum_pow : ∑ j : Fin 5, MvPolynomial.pderiv (some i) (polyX k 5 j ^ 5) =
          (5 : ParamPoly k 5) * polyX k 5 i ^ 4 := by
        have hterm : ∀ j ∈ (Finset.univ : Finset (Fin 5)),
            MvPolynomial.pderiv (some i) (polyX k 5 j ^ 5) =
              if j = i then (5 : ParamPoly k 5) * polyX k 5 i ^ 4 else 0 := by
          intro j _
          rw [polyX_eq, MvPolynomial.pderiv_pow]
          by_cases hji : j = i
          · subst hji; simp [polyX_eq]
          · have hne : (some j : Option (Fin 5)) ≠ some i := fun h ↦ hji (Option.some.inj h)
            simp [hji, MvPolynomial.pderiv_X_of_ne hne]
        rw [Finset.sum_congr rfl hterm]
        simp
      have hpT : MvPolynomial.pderiv (some i) (polyT k 5) = 0 := by
        rw [polyT_eq]; exact MvPolynomial.pderiv_X_of_ne (by simp)
      have hprod_split : (∏ j : Fin 5, polyX k 5 j) =
          polyX k 5 i * ∏ j ∈ Finset.univ.erase i, polyX k 5 j :=
        (Finset.mul_prod_erase Finset.univ (fun j ↦ polyX k 5 j) (Finset.mem_univ i)).symm
      have hprod_rest :
          MvPolynomial.pderiv (some i) (∏ j ∈ Finset.univ.erase i, polyX k 5 j) = 0 := by
        have hgen : ∀ s : Finset (Fin 5), i ∉ s →
            MvPolynomial.pderiv (some i) (∏ j ∈ s, polyX k 5 j) = 0 := by
          intro s
          classical
          induction s using Finset.induction with
          | empty => intro _; simp
          | insert a s ha ih =>
            intro hni
            have hai : a ≠ i := fun h ↦ hni (h ▸ Finset.mem_insert_self a s)
            have hnis : i ∉ s := fun h ↦ hni (Finset.mem_insert_of_mem h)
            rw [Finset.prod_insert ha, Derivation.leibniz, smul_eq_mul, smul_eq_mul, ih hnis,
              polyX_eq, MvPolynomial.pderiv_X_of_ne (fun h ↦ hai (Option.some.inj h))]
            ring
        exact hgen _ (Finset.notMem_erase i Finset.univ)
      rw [hsum_pow, hpT, mul_zero, add_zero, hprod_split, Derivation.leibniz, smul_eq_mul,
        smul_eq_mul, hprod_rest, mul_zero, zero_add, polyX_eq, MvPolynomial.pderiv_X_self,
        mul_one, ← polyX_eq]
    have hterm : ∀ i ∈ (Finset.univ : Finset (Fin 5)),
        polyX k 5 i * MvPolynomial.pderiv (some i) (calabiYauPoly k) =
          (5 : ParamPoly k 5) * polyX k 5 i ^ 5 -
            (5 : k) • (polyT k 5 * ∏ j : Fin 5, polyX k 5 j) := by
      intro i _
      rw [hderiv_i i, mul_sub, mul_smul_comm]
      have h1 : polyX k 5 i * ((5 : ParamPoly k 5) * polyX k 5 i ^ 4) =
          (5 : ParamPoly k 5) * polyX k 5 i ^ 5 := by ring
      have h2 : polyX k 5 i * (polyT k 5 * ∏ j ∈ Finset.univ.erase i, polyX k 5 j) =
          polyT k 5 * ∏ j : Fin 5, polyX k 5 j := by
        rw [mul_left_comm,
          Finset.mul_prod_erase Finset.univ (fun j ↦ polyX k 5 j) (Finset.mem_univ i)]
      rw [h1, h2]
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin]
    unfold calabiYauPoly
    rw [mul_sub, nsmul_eq_mul, Algebra.smul_def, Nat.cast_ofNat]
  have hmap := congrArg (algebraMap (ParamPoly k 5) (ParamRatFunc k 5)) hpoly
  rw [map_sum, map_mul, map_ofNat] at hmap
  refine Eq.trans ?_ hmap
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_mul, ← varX_eq, calabiYauW, derivX_algebraMap]

private def calabiYauCoeff (i : Fin 5) : dfiniteSubalgebra k 5 (ParamRatFunc k 5) :=
  ⟨varX k 5 i / calabiYauW k,
    (mem_dfiniteSubalgebra_iff k 5 (ParamRatFunc k 5) _).mpr
      (isDFinite_algebraMap k 5 (ParamRatFunc k 5) (varX k 5 i / calabiYauW k))⟩

/-- The Calabi–Yau / mirror-quintic 4-form (**Example 1 `EX:calabi-yau`**, `main.tex:190-192`):
`ω = (1 / W(t)) ∑_{i=1}^5 (-1)^{i-1} x_i dx_1 ∧ ⋯ ∧ \widehat{dx_i} ∧ ⋯ ∧ dx_5`. -/
def calabiYauForm : DiffForm k 5 (ParamRatFunc k 5) :=
  ∑ i : Fin 5, (-1 : ℤ) ^ i.val •
    (calabiYauCoeff k i • formBasis k 5 (ParamRatFunc k 5) (Finset.univ.erase i))

theorem calabiYauForm_mem_pForm :
    calabiYauForm k ∈ pFormSubmodule k 5 (ParamRatFunc k 5) 4 := by
  unfold calabiYauForm
  refine (pFormSubmodule k 5 (ParamRatFunc k 5) 4).sum_mem fun i _ ↦ ?_
  refine (pFormSubmodule k 5 (ParamRatFunc k 5) 4).smul_mem _ ?_
  refine (pFormSubmodule k 5 (ParamRatFunc k 5) 4).smul_mem _ ?_
  have hcard : ((Finset.univ.erase i : Finset (Fin 5)).card : ℤ) = 4 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    rfl
  rw [← hcard]
  exact formBasis_mem_pForm k 5 (ParamRatFunc k 5) (Finset.univ.erase i)

private lemma fin5_univ_ofFn :
    (List.ofFn fun i : Fin 5 ↦
      Set.powersetCard.ofFinEmbEquiv.symm
        (Set.powersetCard.ofCard (by decide : (Finset.univ : Finset (Fin 5)).card = 5)) i) =
      [0, 1, 2, 3, 4] := by
  let f : Fin 5 ↪o Fin 5 := Set.powersetCard.ofFinEmbEquiv.symm
    (Set.powersetCard.ofCard (by decide : (Finset.univ : Finset (Fin 5)).card = 5))
  have h01 : (f 0).val < (f 1).val := f.strictMono (by decide : (0 : Fin 5) < 1)
  have h12 : (f 1).val < (f 2).val := f.strictMono (by decide : (1 : Fin 5) < 2)
  have h23 : (f 2).val < (f 3).val := f.strictMono (by decide : (2 : Fin 5) < 3)
  have h34 : (f 3).val < (f 4).val := f.strictMono (by decide : (3 : Fin 5) < 4)
  have h4 : (f 4).val < 5 := (f 4).isLt
  have hf0 : f 0 = 0 := Fin.ext (by omega)
  have hf1 : f 1 = 1 := Fin.ext (by omega)
  have hf2 : f 2 = 2 := Fin.ext (by omega)
  have hf3 : f 3 = 3 := Fin.ext (by omega)
  have hf4 : f 4 = 4 := Fin.ext (by omega)
  change List.ofFn f = [0, 1, 2, 3, 4]
  simp only [List.ofFn_succ, List.ofFn_zero, Fin.succ_zero_eq_one]
  exact congrArg₂ List.cons hf0 (congrArg₂ List.cons hf1
    (congrArg₂ List.cons hf2 (congrArg₂ List.cons hf3 (congrArg₂ List.cons hf4 rfl))))

private lemma fin5_erase_card (j : Fin 5) :
    (Finset.univ.erase j : Finset (Fin 5)).card = 4 := by
  fin_cases j <;> decide

private lemma fin5_erase_ofFn (j : Fin 5) :
    (List.ofFn fun i : Fin 4 ↦
      Set.powersetCard.ofFinEmbEquiv.symm
        (Set.powersetCard.ofCard (fin5_erase_card j)) i) =
      (List.finRange 5).erase j := by
  let f : Fin 4 ↪o Fin 5 := Set.powersetCard.ofFinEmbEquiv.symm
    (Set.powersetCard.ofCard (fin5_erase_card j))
  have hne : ∀ r : Fin 4, (f r).val ≠ j.val := by
    intro r hr
    have hmem : f r ∈ Set.powersetCard.ofCard (fin5_erase_card j) :=
      (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem _ (f r)).mp ⟨r, rfl⟩
    have her : f r ∈ Finset.univ.erase j := hmem
    exact (Finset.mem_erase.mp her).1 (Fin.ext hr)
  have h01 : (f 0).val < (f 1).val := f.strictMono (by decide : (0 : Fin 4) < 1)
  have h12 : (f 1).val < (f 2).val := f.strictMono (by decide : (1 : Fin 4) < 2)
  have h23 : (f 2).val < (f 3).val := f.strictMono (by decide : (2 : Fin 4) < 3)
  have h3 : (f 3).val < 5 := (f 3).isLt
  have hne0 := hne 0
  have hne1 := hne 1
  have hne2 := hne 2
  have hne3 := hne 3
  change List.ofFn f = (List.finRange 5).erase j
  have hof : List.ofFn f = [f 0, f 1, f 2, f 3] := by
    simp [List.ofFn_succ]
  rw [hof]
  fin_cases j
  · have hl : (List.finRange 5).erase (0 : Fin 5) = [1, 2, 3, 4] := by decide
    change [f 0, f 1, f 2, f 3] = (List.finRange 5).erase (0 : Fin 5)
    rw [hl]
    change (f 0).val ≠ 0 at hne0
    change (f 1).val ≠ 0 at hne1
    change (f 2).val ≠ 0 at hne2
    change (f 3).val ≠ 0 at hne3
    exact congrArg₂ List.cons (Fin.ext (by omega)) (congrArg₂ List.cons (Fin.ext (by omega))
      (congrArg₂ List.cons (Fin.ext (by omega)) (congrArg₂ List.cons (Fin.ext (by omega)) rfl)))
  · have hl : (List.finRange 5).erase (1 : Fin 5) = [0, 2, 3, 4] := by decide
    change [f 0, f 1, f 2, f 3] = (List.finRange 5).erase (1 : Fin 5)
    rw [hl]
    change (f 0).val ≠ 1 at hne0
    change (f 1).val ≠ 1 at hne1
    change (f 2).val ≠ 1 at hne2
    change (f 3).val ≠ 1 at hne3
    exact congrArg₂ List.cons (Fin.ext (by omega)) (congrArg₂ List.cons (Fin.ext (by omega))
      (congrArg₂ List.cons (Fin.ext (by omega)) (congrArg₂ List.cons (Fin.ext (by omega)) rfl)))
  · have hl : (List.finRange 5).erase (2 : Fin 5) = [0, 1, 3, 4] := by decide
    change [f 0, f 1, f 2, f 3] = (List.finRange 5).erase (2 : Fin 5)
    rw [hl]
    change (f 0).val ≠ 2 at hne0
    change (f 1).val ≠ 2 at hne1
    change (f 2).val ≠ 2 at hne2
    change (f 3).val ≠ 2 at hne3
    exact congrArg₂ List.cons (Fin.ext (by omega)) (congrArg₂ List.cons (Fin.ext (by omega))
      (congrArg₂ List.cons (Fin.ext (by omega)) (congrArg₂ List.cons (Fin.ext (by omega)) rfl)))
  · have hl : (List.finRange 5).erase (3 : Fin 5) = [0, 1, 2, 4] := by decide
    change [f 0, f 1, f 2, f 3] = (List.finRange 5).erase (3 : Fin 5)
    rw [hl]
    change (f 0).val ≠ 3 at hne0
    change (f 1).val ≠ 3 at hne1
    change (f 2).val ≠ 3 at hne2
    change (f 3).val ≠ 3 at hne3
    exact congrArg₂ List.cons (Fin.ext (by omega)) (congrArg₂ List.cons (Fin.ext (by omega))
      (congrArg₂ List.cons (Fin.ext (by omega)) (congrArg₂ List.cons (Fin.ext (by omega)) rfl)))
  · have hl : (List.finRange 5).erase (4 : Fin 5) = [0, 1, 2, 3] := by decide
    change [f 0, f 1, f 2, f 3] = (List.finRange 5).erase (4 : Fin 5)
    rw [hl]
    change (f 0).val ≠ 4 at hne0
    change (f 1).val ≠ 4 at hne1
    change (f 2).val ≠ 4 at hne2
    change (f 3).val ≠ 4 at hne3
    exact congrArg₂ List.cons (Fin.ext (by omega)) (congrArg₂ List.cons (Fin.ext (by omega))
      (congrArg₂ List.cons (Fin.ext (by omega)) (congrArg₂ List.cons (Fin.ext (by omega)) rfl)))

private lemma anticom_fin5 {A : Type*} [Ring A] (d : Fin 5 → A)
    (hanti : ∀ i j, d i * d j = -(d j * d i)) (i : Fin 5) :
    d i * (((List.finRange 5).erase i).map d).prod =
      (-1 : ℤ) ^ i.val • (d 0 * d 1 * d 2 * d 3 * d 4) := by
  fin_cases i
  · have hl : (List.finRange 5).erase (0 : Fin 5) = [1, 2, 3, 4] := by decide
    change d 0 * (((List.finRange 5).erase (0 : Fin 5)).map d).prod =
      (-1 : ℤ) ^ (0 : ℕ) • (d 0 * d 1 * d 2 * d 3 * d 4)
    rw [hl]
    simp [mul_assoc]
  · have hl : (List.finRange 5).erase (1 : Fin 5) = [0, 2, 3, 4] := by decide
    change d 1 * (((List.finRange 5).erase (1 : Fin 5)).map d).prod =
      (-1 : ℤ) ^ (1 : ℕ) • (d 0 * d 1 * d 2 * d 3 * d 4)
    rw [hl]
    simp only [pow_one, neg_smul, one_zsmul, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one]
    rw [← mul_assoc (d 1), hanti 1 0]
    simp [mul_assoc]
  · have hl : (List.finRange 5).erase (2 : Fin 5) = [0, 1, 3, 4] := by decide
    change d 2 * (((List.finRange 5).erase (2 : Fin 5)).map d).prod =
      (-1 : ℤ) ^ (2 : ℕ) • (d 0 * d 1 * d 2 * d 3 * d 4)
    have hpow : (-1 : ℤ) ^ (2 : ℕ) = 1 := by norm_num
    rw [hl, hpow]
    simp only [one_zsmul, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    rw [← mul_assoc (d 2), hanti 2 0, neg_mul, mul_assoc (d 0) (d 2), ← mul_assoc (d 2),
      hanti 2 1]
    simp [mul_assoc]
  · have hl : (List.finRange 5).erase (3 : Fin 5) = [0, 1, 2, 4] := by decide
    change d 3 * (((List.finRange 5).erase (3 : Fin 5)).map d).prod =
      (-1 : ℤ) ^ (3 : ℕ) • (d 0 * d 1 * d 2 * d 3 * d 4)
    have hpow : (-1 : ℤ) ^ (3 : ℕ) = -1 := by norm_num
    rw [hl, hpow]
    simp only [neg_smul, one_zsmul, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      mul_one]
    rw [← mul_assoc (d 3), hanti 3 0, neg_mul, mul_assoc (d 0) (d 3), ← mul_assoc (d 3),
      hanti 3 1, neg_mul, mul_neg, neg_neg, mul_assoc (d 1) (d 3), ← mul_assoc (d 3), hanti 3 2]
    simp [mul_assoc]
  · have hl : (List.finRange 5).erase (4 : Fin 5) = [0, 1, 2, 3] := by decide
    change d 4 * (((List.finRange 5).erase (4 : Fin 5)).map d).prod =
      (-1 : ℤ) ^ (4 : ℕ) • (d 0 * d 1 * d 2 * d 3 * d 4)
    have hpow : (-1 : ℤ) ^ (4 : ℕ) = 1 := by norm_num
    rw [hl, hpow]
    simp only [one_zsmul, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    rw [← mul_assoc (d 4), hanti 4 0, neg_mul, mul_assoc (d 0) (d 4), ← mul_assoc (d 4),
      hanti 4 1, neg_mul, mul_neg, neg_neg, mul_assoc (d 1) (d 4), ← mul_assoc (d 4), hanti 4 2,
      neg_mul, mul_neg, mul_assoc (d 2) (d 4), hanti 4 3]
    simp [mul_assoc]

private lemma dx_mul_formBasis_erase (i : Fin 5) :
    dx k 5 (ParamRatFunc k 5) i *
        formBasis k 5 (ParamRatFunc k 5) (Finset.univ.erase i) =
      (-1 : ℤ) ^ i.val • formBasis k 5 (ParamRatFunc k 5) Finset.univ := by
  have huniv : formBasis k 5 (ParamRatFunc k 5) Finset.univ =
      dx k 5 (ParamRatFunc k 5) 0 * dx k 5 (ParamRatFunc k 5) 1 *
        dx k 5 (ParamRatFunc k 5) 2 * dx k 5 (ParamRatFunc k 5) 3 *
        dx k 5 (ParamRatFunc k 5) 4 := by
    rw [formBasis_apply_ofCard k 5 (ParamRatFunc k 5)
      (by decide : (Finset.univ : Finset (Fin 5)).card = 5)]
    have hmap : (List.ofFn fun j : Fin 5 ↦ dx k 5 (ParamRatFunc k 5)
        (Set.powersetCard.ofFinEmbEquiv.symm
          (Set.powersetCard.ofCard (by decide : (Finset.univ : Finset (Fin 5)).card = 5)) j)) =
        (List.ofFn fun j : Fin 5 ↦
          Set.powersetCard.ofFinEmbEquiv.symm
            (Set.powersetCard.ofCard (by decide : (Finset.univ : Finset (Fin 5)).card = 5)) j).map
          (dx k 5 (ParamRatFunc k 5)) := (List.map_ofFn).symm
    rw [hmap, fin5_univ_ofFn]
    simp [mul_assoc]
  have herase : formBasis k 5 (ParamRatFunc k 5) (Finset.univ.erase i) =
      ((List.finRange 5).erase i |>.map (dx k 5 (ParamRatFunc k 5))).prod := by
    rw [formBasis_apply_ofCard k 5 (ParamRatFunc k 5) (fin5_erase_card i)]
    have hmap : (List.ofFn fun r : Fin 4 ↦ dx k 5 (ParamRatFunc k 5)
        (Set.powersetCard.ofFinEmbEquiv.symm
          (Set.powersetCard.ofCard (fin5_erase_card i)) r)) =
        (List.ofFn fun r : Fin 4 ↦
          Set.powersetCard.ofFinEmbEquiv.symm
            (Set.powersetCard.ofCard (fin5_erase_card i)) r).map
          (dx k 5 (ParamRatFunc k 5)) := (List.map_ofFn).symm
    rw [hmap, fin5_erase_ofFn i]
  rw [huniv, herase]
  exact anticom_fin5 (dx k 5 (ParamRatFunc k 5)) (dx_mul_dx_anticomm k 5 (ParamRatFunc k 5)) i

/-- The Calabi–Yau 4-form of Example 1 (`EX:calabi-yau`, `main.tex:188-207`) is closed:
`d(ω) = 0`. -/
theorem calabiYauForm_closed : IsClosedForm k 5 (ParamRatFunc k 5) (calabiYauForm k) := by
  rw [isClosedForm_iff, extDeriv_eq, partialExtDeriv_eq]
  have hfilt : Finset.univ.filter (fun j : Fin 5 ↦ j.val < 5) = Finset.univ := by
    ext j; simp
  rw [hfilt]
  unfold calabiYauForm
  have hterm : ∀ j ∈ (Finset.univ : Finset (Fin 5)),
      dx k 5 (ParamRatFunc k 5) j *
          formOpApply k 5 (ParamRatFunc k 5) (opDX k 5 j)
            (∑ i : Fin 5, (-1 : ℤ) ^ i.val •
              (calabiYauCoeff k i • formBasis k 5 (ParamRatFunc k 5) (Finset.univ.erase i))) =
        dfiniteOpApply k 5 (ParamRatFunc k 5) (opDX k 5 j) (calabiYauCoeff k j) •
          formBasis k 5 (ParamRatFunc k 5) Finset.univ := by
    intro j _
    rw [formOpApply_sum_right, Finset.mul_sum, Finset.sum_eq_single j]
    · rw [formOpApply_zsmul_right]
      have hstep := congrArg
        (fun ω : DiffForm k 5 (ParamRatFunc k 5) ↦
          dx k 5 (ParamRatFunc k 5) j * ((-1 : ℤ) ^ j.val • ω))
        (formOpApply_smul_formBasis k 5 (ParamRatFunc k 5) (opDX k 5 j)
          (calabiYauCoeff k j) (Finset.univ.erase j))
      refine hstep.trans ?_
      have hone : (-1 : ℤ) ^ j.val * (-1 : ℤ) ^ j.val = 1 := by
        rw [← mul_pow]; norm_num
      exact mul_zsmul_alg_smul_eq (R := dfiniteSubalgebra k 5 (ParamRatFunc k 5))
        (A := DiffForm k 5 (ParamRatFunc k 5))
        (dx k 5 (ParamRatFunc k 5) j) (formBasis k 5 (ParamRatFunc k 5) (Finset.univ.erase j))
        (formBasis k 5 (ParamRatFunc k 5) Finset.univ) ((-1 : ℤ) ^ j.val)
        (dfiniteOpApply k 5 (ParamRatFunc k 5) (opDX k 5 j) (calabiYauCoeff k j))
        (dx_mul_formBasis_erase k j) hone
    · intro i _ hij
      rw [formOpApply_zsmul_right]
      have hstep := congrArg
        (fun ω : DiffForm k 5 (ParamRatFunc k 5) ↦
          dx k 5 (ParamRatFunc k 5) j * ((-1 : ℤ) ^ i.val • ω))
        (formOpApply_smul_formBasis k 5 (ParamRatFunc k 5) (opDX k 5 j)
          (calabiYauCoeff k i) (Finset.univ.erase i))
      refine hstep.trans ?_
      exact mul_zsmul_alg_smul_eq_zero (R := dfiniteSubalgebra k 5 (ParamRatFunc k 5))
        (A := DiffForm k 5 (ParamRatFunc k 5))
        (dx k 5 (ParamRatFunc k 5) j) (formBasis k 5 (ParamRatFunc k 5) (Finset.univ.erase i))
        ((-1 : ℤ) ^ i.val)
        (dfiniteOpApply k 5 (ParamRatFunc k 5) (opDX k 5 j) (calabiYauCoeff k i))
        (dx_mul_formBasis_of_mem k 5 (ParamRatFunc k 5)
          (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩))
    · intro hj; exact absurd (Finset.mem_univ j) hj
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_smul]
  have hcoeff0 :
      (∑ j : Fin 5,
        dfiniteOpApply k 5 (ParamRatFunc k 5) (opDX k 5 j) (calabiYauCoeff k j)) = 0 := by
    apply Subtype.ext
    have hcoe_sum : ∀ (s : Finset (Fin 5)) (f : Fin 5 → dfiniteSubalgebra k 5 (ParamRatFunc k 5)),
        (↑(∑ j ∈ s, f j) : ParamRatFunc k 5) = ∑ j ∈ s, (f j).val := by
      intro s f
      induction s using Finset.induction with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, Subalgebra.coe_add, ih]
    rw [hcoe_sum, ZeroMemClass.coe_zero]
    have hj : ∀ j ∈ (Finset.univ : Finset (Fin 5)),
        (dfiniteOpApply k 5 (ParamRatFunc k 5) (opDX k 5 j) (calabiYauCoeff k j)).val =
          (calabiYauW k - varX k 5 j * derivX k 5 j (calabiYauW k)) / calabiYauW k ^ 2 := by
      intro j _
      rw [dfiniteOpApply_val, opDX_eq, opApply_opD]
      have hD : DiffExtension.deriv (k := k) (n := 5) (U := ParamRatFunc k 5) (some j) =
          derivX k 5 j := by
        ext x
        have h1 := DiffExtension.deriv_algebraMap (k := k) (n := 5) (U := ParamRatFunc k 5)
          (some j) x
        simpa [derivX_eq] using h1
      rw [hD, calabiYauCoeff, derivation_div (derivX k 5 j), derivX_varX_self, mul_one]
    rw [Finset.sum_congr rfl hj]
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, calabiYau_euler k,
      Nat.cast_ofNat, sub_self, zero_mul]
  rw [hcoeff0, zero_smul]

/-- The Calabi–Yau 4-form of Example 1 (`EX:calabi-yau`, `main.tex:188-207`) is nonzero. -/
theorem calabiYauForm_ne_zero : calabiYauForm k ≠ 0 := by
  intro h0
  have hc := congrArg (fun ω ↦ (formCoeff k 5 (ParamRatFunc k 5) ω
    (Finset.univ.erase (0 : Fin 5))).val) h0
  rw [formCoeff_zero, ZeroMemClass.coe_zero] at hc
  have hcoeff0 : (formCoeff k 5 (ParamRatFunc k 5) (calabiYauForm k)
      (Finset.univ.erase (0 : Fin 5))).val = varX k 5 0 / calabiYauW k := by
    unfold calabiYauForm
    rw [formCoeff_sum]
    have hterm : ∀ i : Fin 5,
        formCoeff k 5 (ParamRatFunc k 5)
          ((-1 : ℤ) ^ i.val • (calabiYauCoeff k i •
            formBasis k 5 (ParamRatFunc k 5) (Finset.univ.erase i)))
          (Finset.univ.erase (0 : Fin 5)) =
        if i = 0 then calabiYauCoeff k 0 else 0 := by
      intro i
      rw [formCoeff_zsmul,
        show formCoeff k 5 (ParamRatFunc k 5)
            (calabiYauCoeff k i • formBasis k 5 (ParamRatFunc k 5) (Finset.univ.erase i))
            (Finset.univ.erase (0 : Fin 5)) =
          calabiYauCoeff k i * formCoeff k 5 (ParamRatFunc k 5)
            (formBasis k 5 (ParamRatFunc k 5) (Finset.univ.erase i))
            (Finset.univ.erase (0 : Fin 5)) from
          formCoeff_smul k 5 (ParamRatFunc k 5) _ _ _,
        formCoeff_formBasis]
      by_cases hi : i = 0
      · subst hi; simp
      · have hne : (Finset.univ.erase i : Finset (Fin 5)) ≠ Finset.univ.erase 0 := by
          intro heq
          have hmem : (0 : Fin 5) ∈ Finset.univ.erase i :=
            Finset.mem_erase.mpr ⟨Ne.symm hi, Finset.mem_univ 0⟩
          rw [heq] at hmem
          exact (Finset.mem_erase.mp hmem).1 rfl
        simp [hi, hne]
    have hsum : (∑ i : Fin 5,
        formCoeff k 5 (ParamRatFunc k 5)
          ((-1 : ℤ) ^ i.val • (calabiYauCoeff k i •
            formBasis k 5 (ParamRatFunc k 5) (Finset.univ.erase i)))
          (Finset.univ.erase (0 : Fin 5))) = calabiYauCoeff k 0 := by
      rw [Finset.sum_congr rfl fun i _ ↦ hterm i]
      simp
    exact congrArg Subtype.val hsum
  rw [hcoeff0] at hc
  have hx0_ne : varX k 5 0 ≠ 0 := by
    intro hx0
    have hd := congrArg (derivX k 5 0) hx0
    rw [derivX_varX_self, map_zero] at hd
    exact one_ne_zero hd
  exact div_ne_zero hx0_ne (calabiYauW_ne_zero k) hc

/-- The Calabi–Yau 4-form of Example 1 (`EX:calabi-yau`, `main.tex:188-207`) admits a telescoper
in `k(t)⟨∂_t⟩ \ {0}` by the Parameterized Poincaré Lemma. -/
theorem calabiYauForm_has_telescoper :
    ∃ L : DiffOpRing k 5, IsTelescoper k 5 (ParamRatFunc k 5) L (calabiYauForm k) := by
  have hclosed : IsDtClosed k 5 (ParamRatFunc k 5) (calabiYauForm k) := by
    rw [isDtClosed_iff]
    exact ⟨1, (diffOpTSubalg k 5).one_mem, one_ne_zero, by
      rw [formOpApply_one]; exact calabiYauForm_closed k⟩
  exact (isDtExact_iff_exists_telescoper k 5 (ParamRatFunc k 5) (calabiYauForm k)).mp
    (parameterized_poincare_lemma k 5 (ParamRatFunc k 5) (calabiYauForm_mem_pForm k) hclosed)

end CalabiYauExample

section GradedLeibnizCounterexample

variable (k : Type*) [Field k] [CharZero k]
variable (U : Type*) [Field U] [Algebra k U] [Algebra (ParamRatFunc k 2) U]
  [IsScalarTower k (ParamRatFunc k 2) U] [DiffExtension k 2 U]

private def signExCoeff : dfiniteSubalgebra k 2 U :=
  ⟨algebraMap (ParamRatFunc k 2) U (varX k 2 1),
    (mem_dfiniteSubalgebra_iff k 2 U _).mpr
      (isDFinite_algebraMap k 2 U (varX k 2 1))⟩

private lemma dfiniteOpApply_signExCoeff_zero :
    dfiniteOpApply k 2 U (opDX k 2 0) (signExCoeff k U) = 0 := by
  apply Subtype.ext
  rw [dfiniteOpApply_val, opDX_eq, opApply_opD]
  change DiffExtension.deriv (k := k) (n := 2) (U := U) (some (0 : Fin 2))
      (algebraMap (ParamRatFunc k 2) U (varX k 2 1)) = 0
  rw [DiffExtension.deriv_algebraMap, ← derivX_eq,
    derivX_varX_of_ne k 2 (by decide : (1 : Fin 2) ≠ 0), map_zero]

private lemma dfiniteOpApply_signExCoeff_one :
    dfiniteOpApply k 2 U (opDX k 2 1) (signExCoeff k U) = 1 := by
  apply Subtype.ext
  rw [dfiniteOpApply_val, opDX_eq, opApply_opD]
  change DiffExtension.deriv (k := k) (n := 2) (U := U) (some (1 : Fin 2))
      (algebraMap (ParamRatFunc k 2) U (varX k 2 1)) = 1
  rw [DiffExtension.deriv_algebraMap, ← derivX_eq, derivX_varX_self k 2 1, map_one]

private lemma extDeriv_signEx_form :
    extDeriv k 2 U (signExCoeff k U • formBasis k 2 U ∅) = dx k 2 U 1 := by
  rw [extDeriv_eq, partialExtDeriv_eq]
  have hfilt : Finset.univ.filter (fun j : Fin 2 ↦ j.val < 2) = Finset.univ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact j.isLt
  rw [hfilt, Fin.sum_univ_two,
    formOpApply_smul_formBasis k 2 U (opDX k 2 0) (signExCoeff k U) ∅,
    formOpApply_smul_formBasis k 2 U (opDX k 2 1) (signExCoeff k U) ∅,
    dfiniteOpApply_signExCoeff_zero k U, dfiniteOpApply_signExCoeff_one k U,
    zero_smul, mul_zero, zero_add, one_smul, formBasis_empty, mul_one]

private lemma extDeriv_signEx_dx0 :
    extDeriv k 2 U (dx k 2 U 0) = 0 := by
  rw [extDeriv_eq, partialExtDeriv_eq]
  have hfilt : Finset.univ.filter (fun j : Fin 2 ↦ j.val < 2) = Finset.univ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact j.isLt
  rw [hfilt, Fin.sum_univ_two]
  have h0 : ∀ j : Fin 2, formOpApply k 2 U (opDX k 2 j) (dx k 2 U 0) = 0 := fun j ↦ by
    have h1 : dx k 2 U 0 = (1 : dfiniteSubalgebra k 2 U) • formBasis k 2 U {(0 : Fin 2)} := by
      rw [one_smul, formBasis_singleton]
    rw [h1, formOpApply_smul_formBasis k 2 U (opDX k 2 j) (1 : dfiniteSubalgebra k 2 U)
      {(0 : Fin 2)}]
    have hc : dfiniteOpApply k 2 U (opDX k 2 j) 1 = 0 := by
      apply Subtype.ext
      rw [dfiniteOpApply_val, opDX_eq, opApply_opD, OneMemClass.coe_one,
        Derivation.map_one_eq_zero, ZeroMemClass.coe_zero]
    rw [hc, zero_smul]
  rw [h0 0, h0 1, mul_zero, mul_zero, add_zero]

private lemma extDeriv_signEx_prod :
    extDeriv k 2 U (dx k 2 U 0 * (signExCoeff k U • formBasis k 2 U ∅)) =
      -(dx k 2 U 0 * dx k 2 U 1) := by
  have hprod : dx k 2 U 0 * (signExCoeff k U • formBasis k 2 U ∅) =
      signExCoeff k U • formBasis k 2 U {(0 : Fin 2)} := by
    rw [mul_smul_comm, formBasis_empty, mul_one, formBasis_singleton]
  rw [hprod, extDeriv_eq, partialExtDeriv_eq]
  have hfilt : Finset.univ.filter (fun j : Fin 2 ↦ j.val < 2) = Finset.univ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact j.isLt
  rw [hfilt, Fin.sum_univ_two,
    formOpApply_smul_formBasis k 2 U (opDX k 2 0) (signExCoeff k U) {(0 : Fin 2)},
    formOpApply_smul_formBasis k 2 U (opDX k 2 1) (signExCoeff k U) {(0 : Fin 2)},
    dfiniteOpApply_signExCoeff_zero k U, dfiniteOpApply_signExCoeff_one k U,
    zero_smul, mul_zero, zero_add, one_smul, formBasis_singleton,
    dx_mul_dx_anticomm k 2 U 1 0]

/-- **Formalization Note counterexample (`main.tex:249`)**:
the printed graded Leibniz sign `(-1)^{i-1}` at `main.tex:249` yields `+1` for `i = 1`, which fails
in every differential extension `U` of `K = k(t, x₁, x₂)` for `ω₁ = dx₁ ∈ ⋀^1(M)` and
`ω₂ = x₂ ∈ ⋀^0(M)`:
`d(ω₁ ∧ ω₂) = -(dx₁ ∧ dx₂) ≠ +(dx₁ ∧ dx₂) = dω₁ ∧ ω₂ + ω₁ ∧ dω₂`. -/
theorem extDeriv_graded_leibniz_sign_counterexample :
    ∃ (ω₁ ω₂ : DiffForm k 2 U),
      ω₁ ∈ pFormSubmodule k 2 U 1 ∧
        ω₂ ∈ pFormSubmodule k 2 U 0 ∧
        extDeriv k 2 U (ω₁ * ω₂) = extDeriv k 2 U ω₁ * ω₂ - ω₁ * extDeriv k 2 U ω₂ ∧
        extDeriv k 2 U (ω₁ * ω₂) ≠ extDeriv k 2 U ω₁ * ω₂ + ω₁ * extDeriv k 2 U ω₂ := by
  let ω₁ : DiffForm k 2 U := dx k 2 U 0
  let ω₂ : DiffForm k 2 U := signExCoeff k U • formBasis k 2 U ∅
  have hω₁ : ω₁ ∈ pFormSubmodule k 2 U 1 := by
    dsimp only [ω₁]
    rw [← formBasis_singleton,
      show (1 : ℤ) = (({(0 : Fin 2)} : Finset (Fin 2)).card : ℤ) by rw [Finset.card_singleton]; rfl]
    exact formBasis_mem_pForm k 2 U {0}
  have hω₂ : ω₂ ∈ pFormSubmodule k 2 U 0 := by
    refine (pFormSubmodule k 2 U 0).smul_mem (signExCoeff k U) ?_
    rw [show (0 : ℤ) = ((∅ : Finset (Fin 2)).card : ℤ) by rw [Finset.card_empty]; rfl]
    exact formBasis_mem_pForm k 2 U ∅
  have hd1 : extDeriv k 2 U ω₁ = 0 := extDeriv_signEx_dx0 k U
  have hd2 : extDeriv k 2 U ω₂ = dx k 2 U 1 := extDeriv_signEx_form k U
  have hd12 : extDeriv k 2 U (ω₁ * ω₂) = -(dx k 2 U 0 * dx k 2 U 1) := extDeriv_signEx_prod k U
  refine ⟨ω₁, ω₂, hω₁, hω₂, ?_, ?_⟩
  · rw [hd12, hd1, hd2, zero_mul, zero_sub]
  · intro heq
    rw [hd12, hd1, hd2, zero_mul, zero_add] at heq
    obtain ⟨ε, hε⟩ := formBasis_mul_dx_of_notMem k 2 U (j := (1 : Fin 2))
      (s := {(0 : Fin 2)}) (Finset.notMem_singleton.mpr (by decide))
    rw [formBasis_singleton] at hε
    have hcoef := congrArg (fun ω ↦ formCoeff k 2 U ω (insert (1 : Fin 2) {(0 : Fin 2)})) heq
    rw [formCoeff_neg, hε, formCoeff_zsmul, formCoeff_formBasis] at hcoef
    simp only [↓reduceIte] at hcoef
    have h2ne : (2 : U) ≠ 0 := by
      rw [← map_ofNat (algebraMap k U) 2]
      exact (map_ne_zero_iff _ (algebraMap k U).injective).mpr two_ne_zero
    rcases Int.units_eq_one_or ε with h1 | hm1
    · rw [h1, Units.val_one, one_zsmul] at hcoef
      have hval := congrArg Subtype.val hcoef
      rw [NegMemClass.coe_neg, OneMemClass.coe_one] at hval
      exact h2ne (by linear_combination -hval)
    · rw [hm1, Units.val_neg, Units.val_one, neg_smul, one_zsmul, neg_neg] at hcoef
      have hval := congrArg Subtype.val hcoef
      rw [NegMemClass.coe_neg, OneMemClass.coe_one] at hval
      exact h2ne (by linear_combination hval)

end GradedLeibnizCounterexample

end Papers.arxiv_2101_06576
