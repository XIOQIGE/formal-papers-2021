/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Maciążek, Uzy Smilansky, "Can one
   hear a matrix? Recovering a real symmetric matrix from its spectral data", arXiv:2106.01819,
   https://arxiv.org/abs/2106.01819, DOI: https://doi.org/10.1007/s00023-021-01135-z. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_01819.DegenerateFoundations

import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Theorem 6: Regular Subspace Reduction of Degenerate Bordered Matrices

This module formalizes Theorem 6 and its proof in Appendix C of Maciążek–Smilansky
(`arXiv:2106.01819`), reducing all four single-block
degeneracy cases `I–IV` to regular one-step bordered inverse problems on genuine orthogonal
complements in `EuclideanSpace ℝ (Fin n)` and `EuclideanSpace ℝ (Fin (n + 1))`:

1. **Cases II and III (`thm_degenerate_case_II_III`)**:
   `|a^{(n)}⟩ ∈ V^{(n)}(λ)ᗮ`, every degenerate eigenvector of `A^{(n+1)}` embeds from
   `V^{(n)}(λ)`, every non-degenerate eigenvector lies in `(arrowEmb  V^{(n)}(λ))ᗮ`, and
   compressing onto `V^{(n)}(λ)ᗮ` yields the `(n - m - 1) → (n - m)` regular nodal weights.
2. **Case I (`thm_degenerate_case_I_repaired`)**:
   non-vanishing of `w_k (Fin.last n)` for some `k ∈ D_I^{(n+1)}(l, m)`, `|a^{(n)}⟩ ∈ V^{(n)}(λ)ᗮ`,
   non-degenerate eigenvector orthogonality, reduced `(n - m - 1) → (n - m)` nodal weights, and
   the repaired iff parametrization of the `λ`-eigenspace fixing `b_{k, r}` for `r ∉ D^{(n)}(l, m)`
   while leaving `b_{k, n+1}` and `{b_{k, r} | r ∈ D^{(n)}(l, m)}` as free orthonormal parameters.
3. **Case IV (`thm_degenerate_case_IV`)**:
   for `1 ≤ m`, nonemptiness of `D_{IV}^{(n+1)}(l, m)`, vanishing final coordinate and codimension-1
   inclusion `V^{(n+1)}(λ) ≤ arrowEmb  V^{(n)}(λ)`, orthogonality of `arrowVec a` and the
   non-degenerate eigenvectors to `V^{(n+1)}(λ)`, and existence of a unit complement vector
   `u₀ ∈ V^{(n)}(λ)` realizing the `(n - m) → (n - m + 1)` reduced regular system and Eq (1057).

## Main declarations

* `thm_degenerate_case_II_III`
* `thm_degenerate_case_I_repaired`
* `thm_degenerate_case_IV`

## Source correspondence

* `Inversion.tex` (`arXiv:2106.01819`):
  - Theorem 6 (`\label{thm:degenerate}`, Cases I–IV) and Appendix C (`\label{appC}`, lines
    1069–1099): `thm_degenerate_case_II_III`, `thm_degenerate_case_I_repaired`,
    `thm_degenerate_case_IV`.

## Formalization notes

* Theorem 6 Case I (lines 457, 460, 1098): the free orthonormal parameters for degenerate
  eigenvectors `k ∈ D_I^{(n+1)}(l, m)` are `b_{k, n+1}` and `b_{k, r}` for `r ∈ D^{(n)}(l, m)`
  (rather than `b_{r, k}` for `r ∉ D^{(n)}(l, m)`), while `b_{k, r}` for `r ∉ D^{(n)}(l, m)`
  is fixed by `b_{k, r} = (⟨a^{(n)} | v^{(n)}(r)⟩ / (λ - λ_r^{(n)})) b_{k, n+1}`.
-/

public section

open scoped BigOperators
open Finset Polynomial

namespace Papers.arxiv_2106_01819

open Matrix

section TheoremSix

private lemma orthonormalBasis_dotProduct_local {n : ℕ}
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (i j : Fin n) :
    (⇑(b i) : Fin n → ℝ) ⬝ᵥ ⇑(b j) = if i = j then 1 else 0 := by
  rw [← star_trivial ⇑(b j), ← EuclideanSpace.inner_eq_star_dotProduct, real_inner_comm]
  exact orthonormal_iff_ite.mp b.orthonormal i j

private lemma sum_dotProduct_smul_basis_local {n : ℕ}
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (a : Fin n → ℝ) :
    ∑ r : Fin n, (a ⬝ᵥ ⇑(b r)) • (⇑(b r) : Fin n → ℝ) = a := by
  let x : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 a
  have hsum : ∑ r : Fin n, inner ℝ (b r) x • b r = x := b.sum_repr' x
  have hrepr : ∀ r : Fin n, inner ℝ (b r) x = a ⬝ᵥ ⇑(b r) := fun r ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  have hlp := congrArg WithLp.ofLp hsum
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul] at hlp
  exact (Finset.sum_congr rfl fun r _ ↦ by rw [hrepr r]).symm.trans hlp

private lemma exists_unit_mem_and_orthogonal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (V W : Submodule ℝ E)
    (hlt : Module.finrank ℝ W < Module.finrank ℝ V) :
    ∃ u ∈ V, ‖u‖ = 1 ∧ u ∈ Wᗮ := by
  by_contra hnone
  have hinj : Function.Injective (W.orthogonalProjectionOnto.toLinearMap.comp V.subtype) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hx_perp : (x : E) ∈ Wᗮ := Submodule.orthogonalProjectionOnto_eq_zero_iff.mp hx
    by_contra hx0
    have hnorm : 0 < ‖(x : E)‖ := norm_pos_iff.mpr fun h ↦ hx0 (Subtype.ext h)
    refine hnone ⟨‖(x : E)‖⁻¹ • (x : E), V.smul_mem _ x.2, ?_, Wᗮ.smul_mem _ hx_perp⟩
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnorm.ne']
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  omega

private lemma mem_compl_span_orderIso {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))} {lam : Fin n → ℝ}
    (hb : ∀ r, A *ᵥ ⇑(b r) = lam r • ⇑(b r)) (lam₀ : ℝ) {D : Finset (Fin n)}
    (hD : ∀ r, lam r = lam₀ ↔ r ∈ D) {d : ℕ} (eD : Fin d ≃o ↥(Dᶜ : Finset (Fin n)))
    {x : Fin n → ℝ} (hx : WithLp.toLp 2 x ∈ (eigenspaceAt A lam₀)ᗮ) :
    ∃ c : Fin d → ℝ, x = ∑ i : Fin d, c i • ⇑(b (eD i).1) := by
  have hx0 := (mem_eigenspaceAt_orthogonal_iff_orthonormalBasis hb lam₀ D hD _).2.mp hx
  refine ⟨fun i ↦ x ⬝ᵥ ⇑(b (eD i).1), ?_⟩
  have hs := (sum_dotProduct_smul_basis_local b x).symm
  rw [← Finset.sum_compl_add_sum D] at hs
  have hD0 : ∑ i ∈ D, (x ⬝ᵥ ⇑(b i)) • (⇑(b i) : Fin n → ℝ) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by rw [hx0 i hi, zero_smul]
  rw [hD0, add_zero] at hs
  refine hs.trans ?_
  rw [← Finset.sum_coe_sort (Dᶜ : Finset (Fin n)) (fun i ↦ (x ⬝ᵥ ⇑(b i)) • (⇑(b i) : Fin n → ℝ)),
    ← Equiv.sum_comp eD.toEquiv]
  rfl

private lemma prod_orderIso {α : Type*} {S : Finset α} [LinearOrder α] {d : ℕ}
    (e : Fin d ≃o ↥S) (f : α → ℝ) :
    (∏ i : Fin d, f (e i).1) = ∏ x ∈ S, f x :=
  (Equiv.prod_comp e.toEquiv fun y : ↥S ↦ f y.1).trans (Finset.prod_coe_sort S f)

private lemma prod_orderIso_erase {α : Type*} [LinearOrder α] {S : Finset α} {d : ℕ}
    (e : Fin d ≃o ↥S) (i₀ : Fin d) (f : α → ℝ) :
    (∏ i ∈ Finset.univ.erase i₀, f (e i).1) = ∏ x ∈ S.erase (e i₀).1, f x := by
  let g : Fin d → α := fun i ↦ (e i).1
  have hg : Function.Injective g := fun _ _ h ↦ e.injective (Subtype.ext h)
  have himg : (Finset.univ.erase i₀).image g = S.erase (g i₀) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact ⟨fun hEq ↦ hi (hg hEq), (e i).2⟩
    · rintro ⟨hx_ne, hx_mem⟩
      refine ⟨e.symm ⟨x, hx_mem⟩, fun hEq ↦ hx_ne ?_,
        congrArg Subtype.val (e.apply_symm_apply ⟨x, hx_mem⟩)⟩
      rw [← hEq]
      exact (congrArg Subtype.val (e.apply_symm_apply ⟨x, hx_mem⟩)).symm
  rw [← himg, Finset.prod_image (fun _ _ _ _ h ↦ hg h)]

private lemma dotProduct_arrowVec_snoc_inner {n : ℕ} (v : EuclideanSpace ℝ (Fin n))
    (w : EuclideanSpace ℝ (Fin (n + 1))) :
    inner ℝ v (WithLp.toLp 2 (Fin.init ⇑w)) = inner ℝ (arrowEmb n v) w := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, star_trivial, arrowEmb_apply]
  have hsn : ⇑w = Fin.snoc (Fin.init ⇑w) (⇑w (Fin.last n)) := (Fin.snoc_init_self _).symm
  calc (Fin.init ⇑w) ⬝ᵥ ⇑v
      = Fin.snoc (Fin.init ⇑w) (⇑w (Fin.last n)) ⬝ᵥ arrowVec ⇑v :=
        (dotProduct_snoc_arrowVec _ _ _).symm
    _ = ⇑w ⬝ᵥ arrowVec ⇑v := by conv_rhs => arg 1; rw [hsn]

private lemma linearIndependent_init_of_last_zero {n : ℕ}
    {wb : OrthonormalBasis (Fin (n + 1)) ℝ (EuclideanSpace ℝ (Fin (n + 1)))}
    {D' : Finset (Fin (n + 1))} (hlast : ∀ k ∈ D', ⇑(wb k) (Fin.last n) = 0) :
    LinearIndependent ℝ (fun k : D' ↦ WithLp.toLp 2 (Fin.init ⇑(wb k.1))) := by
  have hor : Orthonormal ℝ (fun k : D' ↦ WithLp.toLp 2 (Fin.init ⇑(wb k.1))) :=
    orthonormal_iff_ite.mpr fun j k ↦ by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
      have hj : ⇑(wb j.1) = Fin.snoc (Fin.init ⇑(wb j.1)) 0 := by
        rw [← hlast j.1 j.2, Fin.snoc_init_self]
      have hk : ⇑(wb k.1) = Fin.snoc (Fin.init ⇑(wb k.1)) 0 := by
        rw [← hlast k.1 k.2, Fin.snoc_init_self]
      have hdot := orthonormalBasis_dotProduct_local wb j.1 k.1
      rw [hj, hk, dotProduct_snoc_snoc, mul_zero, add_zero] at hdot
      change Fin.init ⇑(wb j.1) ⬝ᵥ Fin.init ⇑(wb k.1) = if j = k then 1 else 0
      rw [hdot]
      by_cases hjk : j = k
      · simp [hjk]
      · have hjkv : j.1 ≠ k.1 := fun heq ↦ hjk (Subtype.ext heq)
        simp [hjk, hjkv]
  exact hor.linearIndependent

private lemma orthonormal_cons_orderIso {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {α : Type*} [LinearOrder α] {S : Finset α} {d : ℕ} (e : Fin d ≃o ↥S)
    {b : α → E} (hb : Orthonormal ℝ b) {u₀ : E} (hu₀_norm : ‖u₀‖ = 1)
    (hu₀_orth : ∀ i : Fin d, inner ℝ u₀ (b (e i).1) = 0) :
    Orthonormal ℝ (Fin.cons u₀ fun i : Fin d ↦ b (e i).1) :=
  orthonormal_iff_ite.mpr fun j k ↦ by
    refine Fin.cases ?_ (fun j' ↦ ?_) j <;> refine Fin.cases ?_ (fun k' ↦ ?_) k
    · simp [hu₀_norm]
    · exact (hu₀_orth k').trans
        (ite_eq_right_iff.mpr fun h ↦ False.elim (Fin.succ_ne_zero k' h.symm)).symm
    · rw [Fin.cons_succ, Fin.cons_zero, real_inner_comm]
      exact (hu₀_orth j').trans
        (ite_eq_right_iff.mpr fun h ↦ False.elim (Fin.succ_ne_zero j' h)).symm
    · simp only [Fin.cons_succ, Fin.succ_inj]
      have hob := orthonormal_iff_ite.mp hb (e j').1 (e k').1
      have hif : (if (e j').1 = (e k').1 then (1 : ℝ) else 0) = if j' = k' then 1 else 0 := by
        by_cases hjk : j' = k'
        · subst hjk; simp
        · have hne : (e j').1 ≠ (e k').1 := fun h ↦ hjk (e.injective (Subtype.ext h))
          simp [hjk, hne]
      exact hob.trans hif

private lemma injective_cons_orderIso {α : Type*} [LinearOrder α] {S : Finset α} {d : ℕ}
    (e : Fin d ≃o ↥S) {f : α → ℝ} (hf_inj : Set.InjOn f S) {c : ℝ}
    (hc : ∀ i : Fin d, f (e i).1 ≠ c) :
    Function.Injective (Fin.cons c fun i : Fin d ↦ f (e i).1) := by
  let g : Fin (d + 1) → ℝ := Fin.cons c fun i : Fin d ↦ f (e i).1
  intro j k
  refine Fin.cases (motive := fun j' ↦ g j' = g k → j' = k) ?_ ?_ j <;>
    refine Fin.cases ?_ ?_ k
  · intro _; rfl
  · intro k' h; exact False.elim (hc k' h.symm)
  · intro j' h; exact False.elim (hc j' h)
  · intro j' k' h
    change f (e k').1 = f (e j').1 at h
    exact congrArg Fin.succ (e.injective (Subtype.ext (hf_inj (e k').2 (e j').2 h)))

private lemma nondeg_perp_of_ha_perp {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    {b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))} {lam : Fin n → ℝ}
    (hb : ∀ r, A *ᵥ ⇑(b r) = lam r • ⇑(b r)) {a : Fin n → ℝ} {h : ℝ} (lam₀ : ℝ)
    {D : Finset (Fin n)} (hD : ∀ r, lam r = lam₀ ↔ r ∈ D)
    (ha_D0 : ∀ r ∈ D, a ⬝ᵥ ⇑(b r) = 0)
    {mu : Fin (n + 1) → ℝ} {D' : Finset (Fin (n + 1))} (hmu_ne : ∀ k ∉ D', mu k ≠ lam₀)
    {wb : OrthonormalBasis (Fin (n + 1)) ℝ (EuclideanSpace ℝ (Fin (n + 1)))}
    (hwb : ∀ k, symBorderMatrix A a h *ᵥ ⇑(wb k) = mu k • ⇑(wb k)) :
    ∀ k ∉ D', wb k ∈ (Submodule.map (arrowEmb n).toLinearMap (eigenspaceAt A lam₀))ᗮ ∧
      WithLp.toLp 2 (Fin.init ⇑(wb k)) ∈ (eigenspaceAt A lam₀)ᗮ := by
  intro k hk
  have hw_perp : WithLp.toLp 2 (Fin.init ⇑(wb k)) ∈ (eigenspaceAt A lam₀)ᗮ := by
    refine (mem_eigenspaceAt_orthogonal_iff_orthonormalBasis hb lam₀ D hD _).2.mpr fun r hr ↦ ?_
    have hp := symBorderMatrix_eigenvector_proj_init hA hb a h (mu k) (hwb k) r
    rw [(hD r).mpr hr, ha_D0 r hr, mul_zero, mul_eq_zero] at hp
    exact hp.resolve_left (sub_ne_zero.mpr (hmu_ne k hk))
  refine ⟨(Submodule.mem_orthogonal _ _).mpr ?_, hw_perp⟩
  rintro _ ⟨u, hu, rfl⟩
  change inner ℝ (arrowEmb n u) (wb k) = 0
  rw [← dotProduct_arrowVec_snoc_inner]
  exact (Submodule.mem_orthogonal _ _).mp hw_perp u hu

private lemma eval_compressed_nodal_weight {n d : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) {b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))}
    {lam : Fin n → ℝ} {D : Finset (Fin n)} (eD : Fin d ≃o ↥(Dᶜ : Finset (Fin n)))
    {a : Fin n → ℝ} {h : ℝ}
    {u : Fin d → EuclideanSpace ℝ (Fin n)} (hu_orth : Orthonormal ℝ u) {lamR : Fin d → ℝ}
    (hu_eig : ∀ i, A *ᵥ ⇑(u i) = lamR i • ⇑(u i)) (hlamR_inj : Function.Injective lamR)
    {wExt : Fin (d + 1) → EuclideanSpace ℝ (Fin (n + 1))} (hwExt_orth : Orthonormal ℝ wExt)
    {muR : Fin (d + 1) →
      ℝ} (hwExt_eig : ∀ j, symBorderMatrix A a h *ᵥ ⇑(wExt j) = muR j • ⇑(wExt j))
    (hmuR_inj : Function.Injective muR) (hdisjR : ∀ j i, muR j ≠ lamR i)
    (hw_span : ∀ j, ∃ c : Fin d → ℝ, Fin.init ⇑(wExt j) = ∑ i : Fin d, c i • ⇑(u i))
    (r : Fin n) (hr : r ∉ D) (num : ℝ) (hu_eq : ∀ i₀, (eD i₀).1 = r → u i₀ = b r)
    (hlam_eq : ∀ i₀, (eD i₀).1 = r → lamR i₀ = lam r)
    (hnod1 : nodalProd muR (lam r) = num)
    (hnod2 : ∀ i₀, (eD i₀).1 = r →
      nodalEraseProd lamR i₀ (lam r) = ∏ j ∈ Dᶜ.erase r, (lam r - lam j)) :
    (a ⬝ᵥ ⇑(b r)) ^ 2 = -(num / ∏ j ∈ Dᶜ.erase r, (lam r - lam j)) := by
  let i₀ : Fin d := eD.symm ⟨r, Finset.mem_compl.mpr hr⟩
  have hi₀ : (eD i₀).1 = r :=
    congrArg Subtype.val (eD.apply_symm_apply ⟨r, Finset.mem_compl.mpr hr⟩)
  have hwt := compressed_symBorderMatrix_weights hA hu_orth hu_eig hlamR_inj hwExt_orth hwExt_eig
    hmuR_inj hdisjR hw_span i₀
  rw [hu_eq i₀ hi₀, hlam_eq i₀ hi₀, hnod1, hnod2 i₀ hi₀] at hwt
  exact hwt

/-- **Theorem 6 (`\label{thm:degenerate}`, Cases II & III)**:
in Cases II and III, `|a^{(n)}⟩ ∈ V^{(n)}(λ)ᗮ`, every degenerate eigenvector of `A^{(n+1)}` lies
in `arrowEmb '' V^{(n)}(λ)`, every non-degenerate eigenvector lies in `(arrowEmb '' V^{(n)}(λ))ᗮ`,
and restricting to `V^{(n)}(λ)ᗮ` yields a regular bordered step `(n - m - 1) → (n - m)` whose
off-diagonal weights satisfy Eq (1086). -/
theorem thm_degenerate_case_II_III {n l m : ℕ} (hlm : l + m < n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    {b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))} {lam : Fin n → ℝ}
    (hb : ∀ r, A *ᵥ ⇑(b r) = lam r • ⇑(b r))
    (hlam_off : StrictMonoOn lam ((degenSet n l m)ᶜ : Finset (Fin n)))
    {a : Fin n → ℝ} {h : ℝ} {mu : Fin (n + 1) → ℝ}
    (lam₀ : ℝ) (hD : ∀ r : Fin n, lam r = lam₀ ↔ r ∈ degenSet n l m)
    {D' : Finset (Fin (n + 1))}
    (hD'_case : D' = degenNextSetII n l m ∨ D' = degenNextSetIII n l m)
    (hmu_off : StrictMonoOn mu (D'ᶜ : Finset (Fin (n + 1))))
    (hmu_ne_lam₀ : ∀ k ∉ D', mu k ≠ lam₀)
    (hdisj : ∀ k ∉ D', ∀ r ∉ degenSet n l m, mu k ≠ lam r)
    {wb : OrthonormalBasis (Fin (n + 1)) ℝ (EuclideanSpace ℝ (Fin (n + 1)))}
    (hwb : ∀ k, symBorderMatrix A a h *ᵥ ⇑(wb k) = mu k • ⇑(wb k))
    (hmu_D' : ∀ k ∈ D', mu k = lam₀) :
    let D := degenSet n l m
    WithLp.toLp 2 a ∈ (eigenspaceAt A lam₀)ᗮ ∧
      (∀ k ∈ D', ⇑(wb k) (Fin.last n) = 0 ∧
        WithLp.toLp 2 (Fin.init ⇑(wb k)) ∈ eigenspaceAt A lam₀) ∧
      (∀ k ∉ D', wb k ∈ (Submodule.map (arrowEmb n).toLinearMap (eigenspaceAt A lam₀))ᗮ ∧
        WithLp.toLp 2 (Fin.init ⇑(wb k)) ∈ (eigenspaceAt A lam₀)ᗮ) ∧
      (∀ r ∉ D, (a ⬝ᵥ ⇑(b r)) ^ 2 =
        -((∏ k ∈ D'ᶜ, (lam r - mu k)) / ∏ j ∈ Dᶜ.erase r, (lam r - lam j))) := by
  let D := degenSet n l m
  have heig : ∀ k, ∃ v : Fin (n + 1) → ℝ, v ≠ 0 ∧ symBorderMatrix A a h *ᵥ v = mu k • v :=
    fun k ↦ ⟨⇑(wb k), fun h0 ↦ (wb.orthonormal.ne_zero k) (WithLp.ofLp_injective 2 h0), hwb k⟩
  have hdeg_last : ∀ k ∈ D', ⇑(wb k) (Fin.last n) = 0 := fun k hk ↦
    lemma_b_last_eq_zero hlm hA hb lam₀ hD
      (hD'_case.elim Or.inl (fun h3 ↦ Or.inr (Or.inl h3))) hmu_off.injOn hmu_ne_lam₀ hdisj heig
      (by rw [hwb k, hmu_D' k hk])
  have hdeg_mem : ∀ k ∈ D', WithLp.toLp 2 (Fin.init ⇑(wb k)) ∈ eigenspaceAt A lam₀ :=
    fun k hk ↦ (mem_eigenspaceAt_orthogonal_iff_orthonormalBasis hb lam₀ D hD _).1.mpr
      fun r hr ↦ by
        have hp := symBorderMatrix_eigenvector_proj_init hA hb a h lam₀
          (by rw [hwb k, hmu_D' k hk]) r
        rw [hdeg_last k hk, zero_mul, mul_eq_zero] at hp
        exact hp.resolve_left (sub_ne_zero.mpr fun hEq ↦ hr ((hD r).mp hEq.symm))
  have horth_wb := orthonormalBasis_dotProduct_local wb
  have hspan_deg : eigenspaceAt A lam₀ =
      Submodule.span ℝ (Set.image (fun k ↦ WithLp.toLp 2 (Fin.init ⇑(wb k))) D') := by
    have hsub : Submodule.span ℝ (Set.image (fun k ↦ WithLp.toLp 2 (Fin.init ⇑(wb k))) D') ≤
        eigenspaceAt A lam₀ := by
      rw [Submodule.span_le]; rintro _ ⟨k, hk, rfl⟩; exact hdeg_mem k hk
    refine (Submodule.eq_of_le_of_finrank_eq hsub ?_).symm
    have hD'_card : D'.card = m + 1 :=
      hD'_case.elim (fun h2 ↦ h2 ▸ card_degenNextSetII hlm)
        (fun h3 ↦ h3 ▸ card_degenNextSetIII hlm)
    have himg : Set.image (fun k ↦ WithLp.toLp 2 (Fin.init ⇑(wb k))) D' =
        Set.range (fun k : D' ↦ WithLp.toLp 2 (Fin.init ⇑(wb k.1))) := by ext x; simp
    rw [himg, finrank_span_eq_card (linearIndependent_init_of_last_zero hdeg_last),
      Fintype.card_coe, finrank_eigenspaceAt hb lam₀ D hD, card_degenSet hlm, hD'_card]
  have hnondeg_perp : ∀ k ∉ D',
      wb k ∈ (Submodule.map (arrowEmb n).toLinearMap (eigenspaceAt A lam₀))ᗮ ∧
        WithLp.toLp 2 (Fin.init ⇑(wb k)) ∈ (eigenspaceAt A lam₀)ᗮ := fun k hk ↦ by
    have hperp_map : wb k ∈ (Submodule.map (arrowEmb n).toLinearMap (eigenspaceAt A lam₀))ᗮ := by
      rw [Submodule.mem_orthogonal]
      rintro _ ⟨u, hu, rfl⟩
      rw [hspan_deg] at hu
      refine Submodule.span_induction
        (p := fun y _ ↦ inner ℝ (arrowEmb n y) (wb k) = 0) ?_ ?_ ?_ ?_ hu
      · rintro _ ⟨j, hj, rfl⟩
        rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
        have hj_eq : arrowVec (Fin.init ⇑(wb j)) = ⇑(wb j) := by
          rw [arrowVec_def, ← hdeg_last j hj, Fin.snoc_init_self]
        rw [arrowEmb_apply, hj_eq, dotProduct_comm, horth_wb k j]
        exact ite_eq_right_iff.mpr fun heq ↦ False.elim (hk (heq ▸ hj))
      · simp
      · intro y₁ y₂ _ _ h1 h2; rw [map_add, inner_add_left, h1, h2, add_zero]
      · intro c y _ hy; rw [map_smul, inner_smul_left, hy, mul_zero]
    refine ⟨hperp_map, (Submodule.mem_orthogonal _ _).mpr fun u hu ↦ ?_⟩
    rw [dotProduct_arrowVec_snoc_inner]
    exact (Submodule.mem_orthogonal _ _).mp hperp_map (arrowEmb n u) ⟨u, hu, rfl⟩
  have ha_perp : WithLp.toLp 2 a ∈ (eigenspaceAt A lam₀)ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro u hu
    rw [hspan_deg] at hu
    refine Submodule.span_induction
      (p := fun y _ ↦ inner ℝ y (WithLp.toLp 2 a) = 0) ?_ ?_ ?_ ?_ hu
    · rintro _ ⟨k, hk, rfl⟩
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
      have hlast := congrFun (by rw [hwb k, hmu_D' k hk] :
        symBorderMatrix A a h *ᵥ ⇑(wb k) = lam₀ • ⇑(wb k)) (Fin.last n)
      rw [symBorderMatrix_mulVec_init_last, Fin.snoc_last, Pi.smul_apply, smul_eq_mul,
        hdeg_last k hk, mul_zero, add_zero, mul_zero] at hlast
      change (Fin.init ⇑(wb k)) ⬝ᵥ a = 0
      rw [dotProduct_comm]
      exact hlast
    · simp
    · intro y₁ y₂ _ _ h1 h2; rw [inner_add_left, h1, h2, add_zero]
    · intro c y _ hy; rw [inner_smul_left, hy, mul_zero]
  refine ⟨ha_perp, fun k hk ↦ ⟨hdeg_last k hk, hdeg_mem k hk⟩, hnondeg_perp, fun r hr ↦ ?_⟩
  let d := (Dᶜ : Finset (Fin n)).card
  let eD : Fin d ≃o ↥(Dᶜ : Finset (Fin n)) := (Dᶜ : Finset (Fin n)).orderIsoOfFin rfl
  have hcard : (D'ᶜ : Finset (Fin (n + 1))).card = d + 1 := by
    rw [Finset.card_compl, Fintype.card_fin]
    have hDc : d = n - (m + 1) := by
      rw [show d = (Dᶜ : Finset (Fin n)).card from rfl, Finset.card_compl, Fintype.card_fin,
        card_degenSet hlm]
    rcases hD'_case with rfl | rfl
    · rw [card_degenNextSetII hlm]; omega
    · rw [card_degenNextSetIII hlm]; omega
  let eD' : Fin (d + 1) ≃o ↥(D'ᶜ : Finset (Fin (n + 1))) :=
    (D'ᶜ : Finset (Fin (n + 1))).orderIsoOfFin hcard
  exact eval_compressed_nodal_weight hA eD
    (b.orthonormal.comp _ fun _ _ hij ↦ eD.injective (Subtype.ext hij))
    (fun i ↦ hb (eD i).1)
    (fun _ _ hij ↦ eD.injective (Subtype.ext (hlam_off.injOn (eD _).2 (eD _).2 hij)))
    (wb.orthonormal.comp _ fun _ _ hij ↦ eD'.injective (Subtype.ext hij))
    (fun j ↦ hwb (eD' j).1)
    (fun _ _ hij ↦ eD'.injective (Subtype.ext (hmu_off.injOn (eD' _).2 (eD' _).2 hij)))
    (fun j i ↦ hdisj (eD' j).1 (Finset.mem_compl.mp (eD' j).2)
      (eD i).1 (Finset.mem_compl.mp (eD i).2))
    (fun j ↦ mem_compl_span_orderIso hb lam₀ hD eD
      (hnondeg_perp (eD' j).1 (Finset.mem_compl.mp (eD' j).2)).2)
    r hr _ (fun _ hi ↦ by simp [hi]) (fun _ hi ↦ by simp [hi])
    (by rw [nodalProd_def]; exact prod_orderIso eD' (fun k ↦ lam r - mu k))
    (fun i₀ hi₀ ↦ by
      rw [nodalEraseProd_def]
      simpa only [hi₀] using prod_orderIso_erase eD i₀ (fun j ↦ lam r - lam j))

/-- **Theorem 6 (`\label{thm:degenerate}`, repaired Case I)**:
in Case I (`|D_I^{(n+1)}| = m + 2`), `|a^{(n)}⟩ ∈ V^{(n)}(λ)ᗮ`, every non-degenerate
eigenvector lies in `(arrowEmb '' V^{(n)}(λ))ᗮ`, the reduced `(n - m - 1) → (n - m)` system on
`V^{(n)}(λ)ᗮ` recovers `(a ⬝ᵥ b r)^2` for `r ∉ D`, and `w` is a `lam₀`-eigenvector iff
`b_r = ((a ⬝ᵥ b r) / (λ - λ_r)) * b_last` for all `r ∉ D` while `b_last` and `{b_r | r ∈ D}`
are free orthonormal parameters. -/
theorem thm_degenerate_case_I_repaired {n l m : ℕ} (hlm : l + m < n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    {b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))} {lam : Fin n → ℝ}
    (hb : ∀ r, A *ᵥ ⇑(b r) = lam r • ⇑(b r))
    (hlam_off : StrictMonoOn lam ((degenSet n l m)ᶜ : Finset (Fin n)))
    {a : Fin n → ℝ} {h : ℝ} {mu : Fin (n + 1) → ℝ}
    (lam₀ : ℝ) (hD : ∀ r : Fin n, lam r = lam₀ ↔ r ∈ degenSet n l m)
    (hmu_off : StrictMonoOn mu ((degenNextSetI n l m)ᶜ : Finset (Fin (n + 1))))
    (hmu_ne_lam₀ : ∀ k ∉ degenNextSetI n l m, mu k ≠ lam₀)
    (hdisj : ∀ k ∉ degenNextSetI n l m, ∀ r ∉ degenSet n l m, mu k ≠ lam r)
    {wb : OrthonormalBasis (Fin (n + 1)) ℝ (EuclideanSpace ℝ (Fin (n + 1)))}
    (hwb : ∀ k, symBorderMatrix A a h *ᵥ ⇑(wb k) = mu k • ⇑(wb k))
    (hmu_D' : ∀ k ∈ degenNextSetI n l m, mu k = lam₀) :
    let D := degenSet n l m
    let D' := degenNextSetI n l m
    (∃ k ∈ D', ⇑(wb k) (Fin.last n) ≠ 0) ∧
      WithLp.toLp 2 a ∈ (eigenspaceAt A lam₀)ᗮ ∧
      (∀ k ∉ D', wb k ∈ (Submodule.map (arrowEmb n).toLinearMap (eigenspaceAt A lam₀))ᗮ ∧
        WithLp.toLp 2 (Fin.init ⇑(wb k)) ∈ (eigenspaceAt A lam₀)ᗮ) ∧
      (∀ r ∉ D, (a ⬝ᵥ ⇑(b r)) ^ 2 =
        -(((lam r - lam₀) * ∏ k ∈ D'ᶜ, (lam r - mu k)) /
          ∏ j ∈ Dᶜ.erase r, (lam r - lam j))) ∧
      (∀ w : Fin (n + 1) → ℝ, symBorderMatrix A a h *ᵥ w = lam₀ • w ↔
        ∀ r ∉ D, Fin.init w ⬝ᵥ ⇑(b r) = ((a ⬝ᵥ ⇑(b r)) / (lam₀ - lam r)) * w (Fin.last n)) := by
  let D := degenSet n l m
  let D' := degenNextSetI n l m
  have horth_wb := orthonormalBasis_dotProduct_local wb
  have hex_last : ∃ k ∈ D', ⇑(wb k) (Fin.last n) ≠ 0 := by
    by_contra hnone
    push Not at hnone
    have hmem_V : ∀ k ∈ D', WithLp.toLp 2 (Fin.init ⇑(wb k)) ∈ eigenspaceAt A lam₀ := fun k hk ↦
      (mem_eigenspaceAt_orthogonal_iff_orthonormalBasis hb lam₀ D hD _).1.mpr fun r hr ↦ by
        have hp := symBorderMatrix_eigenvector_proj_init hA hb a h lam₀
          (by rw [hwb k, hmu_D' k hk]) r
        rw [hnone k hk, zero_mul, mul_eq_zero] at hp
        exact hp.resolve_left (sub_ne_zero.mpr fun hEq ↦ hr ((hD r).mp hEq.symm))
    have hle_fr : D'.card ≤ Module.finrank ℝ (eigenspaceAt A lam₀) := by
      have hsub : Submodule.span ℝ (Set.range (fun k : D' ↦ WithLp.toLp 2 (Fin.init ⇑(wb k.1)))) ≤
          eigenspaceAt A lam₀ := by
        rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩; exact hmem_V k.1 k.2
      have hfr := Submodule.finrank_mono hsub
      rwa [finrank_span_eq_card (linearIndependent_init_of_last_zero hnone),
        Fintype.card_coe] at hfr
    rw [finrank_eigenspaceAt hb lam₀ D hD, card_degenSet hlm, card_degenNextSetI hlm] at hle_fr
    omega
  obtain ⟨k₀, hk₀, hk₀_last⟩ := hex_last
  have ha_D0 : ∀ r ∈ D, a ⬝ᵥ ⇑(b r) = 0 := fun r hr ↦ by
    have hp := symBorderMatrix_eigenvector_proj_init hA hb a h lam₀
      (by rw [hwb k₀, hmu_D' k₀ hk₀]) r
    rw [(hD r).mpr hr, sub_self, zero_mul] at hp
    exact (mul_eq_zero.mp hp.symm).resolve_left hk₀_last
  have ha_perp : WithLp.toLp 2 a ∈ (eigenspaceAt A lam₀)ᗮ :=
    (mem_eigenspaceAt_orthogonal_iff_orthonormalBasis hb lam₀ D hD _).2.mpr ha_D0
  have hnondeg_perp := nondeg_perp_of_ha_perp hA hb lam₀ hD ha_D0 hmu_ne_lam₀ hwb
  have hwt : ∀ r ∉ D, (a ⬝ᵥ ⇑(b r)) ^ 2 =
      -(((lam r - lam₀) * ∏ k ∈ D'ᶜ, (lam r - mu k)) /
        ∏ j ∈ Dᶜ.erase r, (lam r - lam j)) := by
    let d := (Dᶜ : Finset (Fin n)).card
    let eD : Fin d ≃o ↥(Dᶜ : Finset (Fin n)) := (Dᶜ : Finset (Fin n)).orderIsoOfFin rfl
    have hcard : (D'ᶜ : Finset (Fin (n + 1))).card = d := by
      rw [Finset.card_compl, Fintype.card_fin, card_degenNextSetI hlm,
        show d = (Dᶜ : Finset (Fin n)).card from rfl, Finset.card_compl, Fintype.card_fin,
        card_degenSet hlm]
      omega
    let eD' : Fin d ≃o ↥(D'ᶜ : Finset (Fin (n + 1))) :=
      (D'ᶜ : Finset (Fin (n + 1))).orderIsoOfFin hcard
    let Wdeg : Submodule ℝ (EuclideanSpace ℝ (Fin (n + 1))) :=
      Submodule.span ℝ (Set.range fun j : D' ↦ wb j.1)
    let Vemb : Submodule ℝ (EuclideanSpace ℝ (Fin (n + 1))) :=
      Submodule.map (arrowEmb n).toLinearMap (eigenspaceAt A lam₀)
    have hfr_Wdeg : Module.finrank ℝ Wdeg = m + 2 := by
      have hind := wb.orthonormal.linearIndependent.comp (fun j : D' ↦ j.1) Subtype.val_injective
      change Module.finrank ℝ (Submodule.span ℝ (Set.range (⇑wb ∘ fun j : D' ↦ j.1))) = m + 2
      rw [finrank_span_eq_card hind, Fintype.card_coe, card_degenNextSetI hlm]
    have hfr_Vemb : Module.finrank ℝ Vemb ≤ m + 1 :=
      (Submodule.finrank_map_le (arrowEmb n).toLinearMap (eigenspaceAt A lam₀)).trans_eq
        (by rw [finrank_eigenspaceAt hb lam₀ D hD, card_degenSet hlm])
    obtain ⟨w₀, hw₀_Wdeg, hw₀_norm, hw₀_perp⟩ :=
      exists_unit_mem_and_orthogonal Wdeg Vemb (by omega)
    have hw₀_eig : symBorderMatrix A a h *ᵥ ⇑w₀ = lam₀ • ⇑w₀ := by
      have hsub : Wdeg ≤ eigenspaceAt (symBorderMatrix A a h) lam₀ := by
        rw [Submodule.span_le]
        rintro _ ⟨j, rfl⟩
        exact mem_eigenspaceAt_iff.mpr ((hwb j.1).trans (by rw [hmu_D' j.1 j.2]))
      exact mem_eigenspaceAt_iff.mp (hsub hw₀_Wdeg)
    have hw₀_orth_nondeg : ∀ k ∉ D', inner ℝ w₀ (wb k) = 0 := fun k hk ↦ by
      refine Submodule.span_induction (p := fun z _ ↦ inner ℝ z (wb k) = 0) ?_ ?_ ?_ ?_ hw₀_Wdeg
      · rintro _ ⟨j, rfl⟩
        rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm, horth_wb j.1 k]
        exact ite_eq_right_iff.mpr fun heq ↦ False.elim (hk (heq ▸ j.2))
      · simp
      · intro x₁ x₂ _ _ h1 h2; rw [inner_add_left, h1, h2, add_zero]
      · intro c x _ hx; rw [inner_smul_left, hx, mul_zero]
    intro r hr
    exact eval_compressed_nodal_weight hA eD
      (b.orthonormal.comp _ fun _ _ hij ↦ eD.injective (Subtype.ext hij))
      (fun i ↦ hb (eD i).1)
      (fun _ _ hij ↦ eD.injective (Subtype.ext (hlam_off.injOn (eD _).2 (eD _).2 hij)))
      (orthonormal_cons_orderIso eD' wb.orthonormal hw₀_norm
        fun k ↦ hw₀_orth_nondeg (eD' k).1 (Finset.mem_compl.mp (eD' k).2))
      (Fin.cases hw₀_eig fun j ↦ hwb (eD' j).1)
      (injective_cons_orderIso eD' hmu_off.injOn
        fun k ↦ hmu_ne_lam₀ (eD' k).1 (Finset.mem_compl.mp (eD' k).2))
      (fun j i ↦ Fin.cases
        (fun heq ↦ Finset.mem_compl.mp (eD i).2 ((hD (eD i).1).mp heq.symm))
        (fun j' ↦ hdisj (eD' j').1 (Finset.mem_compl.mp (eD' j').2)
          (eD i).1 (Finset.mem_compl.mp (eD i).2)) j)
      (fun j ↦ mem_compl_span_orderIso hb lam₀ hD eD <|
        (Submodule.mem_orthogonal _ _).mpr fun v hv ↦ by
          rw [dotProduct_arrowVec_snoc_inner]
          refine Fin.cases ((Submodule.mem_orthogonal _ _).mp hw₀_perp (arrowEmb n v)
            ⟨v, hv, rfl⟩) (fun j' ↦ ?_) j
          exact (Submodule.mem_orthogonal _ _).mp
            (hnondeg_perp (eD' j').1 (Finset.mem_compl.mp (eD' j').2)).1
            (arrowEmb n v) ⟨v, hv, rfl⟩)
      r hr _ (fun _ hi ↦ by simp [hi]) (fun _ hi ↦ by simp [hi])
      (by rw [nodalProd_def, Fin.prod_univ_succ]
          simp only [Fin.cons_zero, Fin.cons_succ]
          exact congrArg ((lam r - lam₀) * ·) (prod_orderIso eD' (fun k ↦ lam r - mu k)))
      (fun i₀ hi₀ ↦ by
        rw [nodalEraseProd_def]
        simpa only [hi₀] using prod_orderIso_erase eD i₀ (fun j ↦ lam r - lam j))
  have hsec_lam₀ : lam₀ - h = ∑ r ∈ Dᶜ, (a ⬝ᵥ ⇑(b r)) ^ 2 / (lam₀ - lam r) :=
    (secular_eq_on_compl hA hb ha_D0 (by rw [hwb k₀, hmu_D' k₀ hk₀]) hk₀_last
      fun r hr heq ↦ hr ((hD r).mp heq.symm)).2
  refine ⟨⟨k₀, hk₀, hk₀_last⟩, ha_perp, hnondeg_perp, hwt, fun w ↦ ⟨fun hw r hr ↦ ?_, fun hc ↦ ?_⟩⟩
  · have hp := symBorderMatrix_eigenvector_proj_init hA hb a h lam₀ hw r
    have hne : lam₀ - lam r ≠ 0 := sub_ne_zero.mpr fun hEq ↦ hr ((hD r).mp hEq.symm)
    calc Fin.init w ⬝ᵥ ⇑(b r)
        = ((lam₀ - lam r) * (Fin.init w ⬝ᵥ ⇑(b r))) / (lam₀ - lam r) := by
          rw [mul_div_cancel_left₀ _ hne]
      _ = (w (Fin.last n) * (a ⬝ᵥ ⇑(b r))) / (lam₀ - lam r) := by rw [hp]
      _ = ((a ⬝ᵥ ⇑(b r)) / (lam₀ - lam r)) * w (Fin.last n) := by ring
  · rw [← Fin.snoc_init_self w, symBorderMatrix_mulVec]
    have htop : A *ᵥ Fin.init w + w (Fin.last n) • a = lam₀ • Fin.init w := by
      conv_lhs => arg 1; arg 2; rw [← sum_dotProduct_smul_basis_local b (Fin.init w)]
      conv_lhs => arg 2; arg 2; rw [← sum_dotProduct_smul_basis_local b a]
      conv_rhs => arg 2; rw [← sum_dotProduct_smul_basis_local b (Fin.init w)]
      rw [mulVec_sum, Finset.smul_sum, ← Finset.sum_add_distrib, Finset.smul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [mulVec_smul, hb r, smul_smul, smul_smul, smul_smul, ← add_smul]
      congr 1
      by_cases hr : r ∈ D
      · rw [(hD r).mpr hr, ha_D0 r hr]; ring
      · have hne : lam₀ - lam r ≠ 0 := sub_ne_zero.mpr fun hEq ↦ hr ((hD r).mp hEq.symm)
        have hm : (lam₀ - lam r) * (Fin.init w ⬝ᵥ ⇑(b r)) = w (Fin.last n) * (a ⬝ᵥ ⇑(b r)) := by
          rw [hc r hr]; field_simp [hne]
        linarith
    have hbot : a ⬝ᵥ Fin.init w + h * w (Fin.last n) = lam₀ * w (Fin.last n) := by
      have ha_dot : a ⬝ᵥ Fin.init w =
          (∑ r ∈ Dᶜ, (a ⬝ᵥ ⇑(b r)) ^ 2 / (lam₀ - lam r)) * w (Fin.last n) := by
        conv_lhs => arg 1; rw [← sum_dotProduct_smul_basis_local b a]
        rw [sum_dotProduct, ← Finset.sum_compl_add_sum D]
        have hz : ∑ r ∈ D, ((a ⬝ᵥ ⇑(b r)) • ⇑(b r)) ⬝ᵥ Fin.init w = 0 :=
          Finset.sum_eq_zero fun r hr ↦ by rw [ha_D0 r hr, zero_smul, zero_dotProduct]
        rw [hz, add_zero, Finset.sum_mul]
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        rw [smul_dotProduct, smul_eq_mul, dotProduct_comm ⇑(b r),
          hc r (Finset.mem_compl.mp hr)]
        ring
      rw [ha_dot, ← hsec_lam₀]; ring
    rw [htop, hbot]
    ext i
    induction i using Fin.lastCases with
    | last => simp only [Fin.snoc_last, Pi.smul_apply, smul_eq_mul]
    | cast j => simp only [Fin.snoc_castSucc, Pi.smul_apply, smul_eq_mul]

/-- **Theorem 6 (`\label{thm:degenerate}`, Case IV)**:
when `1 ≤ m` and `σ^{(n+1)}` has degeneracy `D_{IV}^{(n+1)}(l, m)` at `lam₀`, `D'` is nonempty,
every degenerate eigenvector of `A^{(n+1)}` satisfies `w (Fin.last n) = 0` and embeds into
`V^{(n)}(λ)`, `eigenspaceAt M lam₀ ≤ arrowEmb '' eigenspaceAt A lam₀` has codimension 1
(`finrank = m` inside `m + 1`), `WithLp.toLp 2 (arrowVec a) ∈ (eigenspaceAt M lam₀)ᗮ`, every
non-degenerate eigenvector lies in `(eigenspaceAt M lam₀)ᗮ`, and complementing the `m`-dim
embedded degenerate subspace inside `V^{(n)}(λ)` produces an `(n - m) → (n - m + 1)` regular
bordered system realizing Eq (1057) and the reduced nodal weights. -/
theorem thm_degenerate_case_IV {n l m : ℕ} (hm : 1 ≤ m) (hlm : l + m < n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    {b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))} {lam : Fin n → ℝ}
    (hb : ∀ r, A *ᵥ ⇑(b r) = lam r • ⇑(b r))
    (hlam_off : StrictMonoOn lam ((degenSet n l m)ᶜ : Finset (Fin n)))
    {a : Fin n → ℝ} {h : ℝ} {mu : Fin (n + 1) → ℝ}
    (lam₀ : ℝ) (hD : ∀ r : Fin n, lam r = lam₀ ↔ r ∈ degenSet n l m)
    (hmu_off : StrictMonoOn mu ((degenNextSetIV n l m)ᶜ : Finset (Fin (n + 1))))
    (hmu_ne_lam₀ : ∀ k ∉ degenNextSetIV n l m, mu k ≠ lam₀)
    (hdisj : ∀ k ∉ degenNextSetIV n l m, ∀ r ∉ degenSet n l m, mu k ≠ lam r)
    {wb : OrthonormalBasis (Fin (n + 1)) ℝ (EuclideanSpace ℝ (Fin (n + 1)))}
    (hwb : ∀ k, symBorderMatrix A a h *ᵥ ⇑(wb k) = mu k • ⇑(wb k))
    (hmu_D' : ∀ k ∈ degenNextSetIV n l m, mu k = lam₀) :
    let M := symBorderMatrix A a h
    let D := degenSet n l m
    let D' := degenNextSetIV n l m
    D'.Nonempty ∧
      (∀ k ∈ D', ⇑(wb k) (Fin.last n) = 0 ∧
        WithLp.toLp 2 (Fin.init ⇑(wb k)) ∈ eigenspaceAt A lam₀) ∧
      eigenspaceAt M lam₀ ≤ Submodule.map (arrowEmb n).toLinearMap (eigenspaceAt A lam₀) ∧
      Module.finrank ℝ (eigenspaceAt M lam₀) = m ∧
      Module.finrank ℝ (eigenspaceAt A lam₀) = m + 1 ∧
      WithLp.toLp 2 (arrowVec a) ∈ (eigenspaceAt M lam₀)ᗮ ∧
      (∀ k ∉ D', wb k ∈ (eigenspaceAt M lam₀)ᗮ) ∧
      ∃ u₀ ∈ eigenspaceAt A lam₀, ‖u₀‖ = 1 ∧
        arrowEmb n u₀ ∈ (eigenspaceAt M lam₀)ᗮ ∧
        (a ⬝ᵥ ⇑u₀) ^ 2 = -((∏ k ∈ D'ᶜ, (lam₀ - mu k)) / ∏ j ∈ Dᶜ, (lam₀ - lam j)) ∧
        (∀ r ∉ D, (a ⬝ᵥ ⇑(b r)) ^ 2 =
          -((∏ k ∈ D'ᶜ, (lam r - mu k)) /
            ((lam r - lam₀) * ∏ j ∈ Dᶜ.erase r, (lam r - lam j)))) := by
  let M := symBorderMatrix A a h
  let D := degenSet n l m
  let D' := degenNextSetIV n l m
  have hD'_nonempty : D'.Nonempty :=
    ⟨⟨l + 1, by omega⟩, mem_degenNextSetIV_iff.mpr ⟨hm, le_rfl, by dsimp; omega⟩⟩
  have heig : ∀ k, ∃ v : Fin (n + 1) → ℝ, v ≠ 0 ∧ M *ᵥ v = mu k • v :=
    fun k ↦ ⟨⇑(wb k), fun h0 ↦ (wb.orthonormal.ne_zero k) (WithLp.ofLp_injective 2 h0), hwb k⟩
  have hdeg_last_any : ∀ {w : Fin (n + 1) → ℝ}, M *ᵥ w = lam₀ • w → w (Fin.last n) = 0 :=
    fun {w} hw ↦ lemma_b_last_eq_zero hlm hA hb lam₀ hD (Or.inr (Or.inr rfl))
      hmu_off.injOn hmu_ne_lam₀ hdisj heig hw
  have hdeg_mem_any : ∀ {w : Fin (n + 1) → ℝ}, M *ᵥ w = lam₀ • w →
      WithLp.toLp 2 (Fin.init w) ∈ eigenspaceAt A lam₀ := fun {w} hw ↦
    (mem_eigenspaceAt_orthogonal_iff_orthonormalBasis hb lam₀ D hD _).1.mpr fun r hr ↦ by
      have hp := symBorderMatrix_eigenvector_proj_init hA hb a h lam₀ hw r
      rw [hdeg_last_any hw, zero_mul, mul_eq_zero] at hp
      exact hp.resolve_left (sub_ne_zero.mpr fun hEq ↦ hr ((hD r).mp hEq.symm))
  have hsub_map : eigenspaceAt M lam₀ ≤
      Submodule.map (arrowEmb n).toLinearMap (eigenspaceAt A lam₀) := fun w hw ↦ by
    have hmw := mem_eigenspaceAt_iff.mp hw
    refine ⟨WithLp.toLp 2 (Fin.init ⇑w), hdeg_mem_any hmw, WithLp.ofLp_injective 2 ?_⟩
    change arrowVec (Fin.init ⇑w) = ⇑w
    rw [arrowVec_def, ← hdeg_last_any hmw, Fin.snoc_init_self]
  have hD'_eq : ∀ k : Fin (n + 1), mu k = lam₀ ↔ k ∈ D' := fun k ↦
    ⟨fun heq ↦ by_contra fun hk ↦ hmu_ne_lam₀ k hk heq, fun hk ↦ hmu_D' k hk⟩
  have hfr_M : Module.finrank ℝ (eigenspaceAt M lam₀) = m := by
    rw [finrank_eigenspaceAt hwb lam₀ D' hD'_eq, card_degenNextSetIV hlm]
  have hfr_A : Module.finrank ℝ (eigenspaceAt A lam₀) = m + 1 := by
    rw [finrank_eigenspaceAt hb lam₀ D hD, card_degenSet hlm]
  have ha_perp : WithLp.toLp 2 (arrowVec a) ∈ (eigenspaceAt M lam₀)ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro w hw
    have hmw := mem_eigenspaceAt_iff.mp hw
    have hbot := congrFun hmw (Fin.last n)
    rw [symBorderMatrix_mulVec_init_last, Fin.snoc_last, Pi.smul_apply, smul_eq_mul,
      hdeg_last_any hmw, mul_zero, add_zero, mul_zero] at hbot
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    change arrowVec a ⬝ᵥ ⇑w = 0
    conv_lhs => arg 2; rw [← Fin.snoc_init_self ⇑w]
    rw [dotProduct_arrowVec_snoc]
    exact hbot
  have hnondeg_perp : ∀ k ∉ D', wb k ∈ (eigenspaceAt M lam₀)ᗮ := fun k hk ↦
    (mem_eigenspaceAt_orthogonal_iff_orthonormalBasis hwb lam₀ D' hD'_eq _).2.mpr fun j hj ↦ by
      rw [orthonormalBasis_dotProduct_local wb k j]
      exact ite_eq_right_iff.mpr fun heq ↦ False.elim (hk (heq ▸ hj))
  let VMpre : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
    Submodule.comap (arrowEmb n).toLinearMap (eigenspaceAt M lam₀)
  have hVMpre_le : VMpre ≤ eigenspaceAt A lam₀ := fun x hx ↦ by
    obtain ⟨u, hu, heq⟩ := hsub_map hx
    rwa [← (arrowEmb n).injective heq]
  have hfr_VMpre : Module.finrank ℝ VMpre = m := by
    let f : VMpre →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
      (arrowEmb n).toLinearMap.comp VMpre.subtype
    have hrange : LinearMap.range f = eigenspaceAt M lam₀ := by
      ext z
      simp only [f, LinearMap.mem_range, Subtype.exists, VMpre, Submodule.mem_comap]
      exact ⟨fun ⟨x, hx, heq⟩ ↦ heq ▸ hx, fun hz ↦ by
        obtain ⟨u, _, heq⟩ := hsub_map hz; exact ⟨u, by rwa [heq], heq⟩⟩
    have hf_inj : Function.Injective f := fun _ _ hxy ↦
      Subtype.ext ((arrowEmb n).injective hxy)
    have hfr := LinearMap.finrank_range_of_inj hf_inj
    rw [hrange, hfr_M] at hfr
    exact hfr.symm
  obtain ⟨u₀, hu₀_eig, hu₀_norm, hu₀_perp_pre⟩ :=
    exists_unit_mem_and_orthogonal (eigenspaceAt A lam₀) VMpre (by omega)
  have hu₀_perp : arrowEmb n u₀ ∈ (eigenspaceAt M lam₀)ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro w hw
    obtain ⟨v, _, rfl⟩ := hsub_map hw
    change inner ℝ (arrowEmb n v) (arrowEmb n u₀) = 0
    rw [(arrowEmb n).inner_map_map]
    exact (Submodule.mem_orthogonal _ _).mp hu₀_perp_pre v hw
  let d := (Dᶜ : Finset (Fin n)).card
  let eD : Fin d ≃o ↥(Dᶜ : Finset (Fin n)) := (Dᶜ : Finset (Fin n)).orderIsoOfFin rfl
  have hcard : (D'ᶜ : Finset (Fin (n + 1))).card = d + 2 := by
    rw [Finset.card_compl, Fintype.card_fin, card_degenNextSetIV hlm,
      show d = (Dᶜ : Finset (Fin n)).card from rfl, Finset.card_compl, Fintype.card_fin,
      card_degenSet hlm]
    omega
  let eD' : Fin (d + 2) ≃o ↥(D'ᶜ : Finset (Fin (n + 1))) :=
    (D'ᶜ : Finset (Fin (n + 1))).orderIsoOfFin hcard
  let uExt : Fin (d + 1) → EuclideanSpace ℝ (Fin n) := Fin.cons u₀ fun i ↦ b (eD i).1
  let lamR : Fin (d + 1) → ℝ := Fin.cons lam₀ fun i ↦ lam (eD i).1
  have hu₀_orth_b : ∀ i : Fin d, inner ℝ u₀ (b (eD i).1) = 0 := fun i ↦ by
    have hz := (mem_eigenspaceAt_orthogonal_iff_orthonormalBasis hb lam₀ D hD u₀).1.mp hu₀_eig
      (eD i).1 (Finset.mem_compl.mp (eD i).2)
    rwa [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  have huExt_orth := orthonormal_cons_orderIso eD b.orthonormal hu₀_norm hu₀_orth_b
  have hlamR_inj := injective_cons_orderIso eD hlam_off.injOn
    fun i heq ↦ Finset.mem_compl.mp (eD i).2 ((hD (eD i).1).mp heq)
  have huExt_eig : ∀ i, A *ᵥ ⇑(uExt i) = lamR i • ⇑(uExt i) :=
    Fin.cases (mem_eigenspaceAt_iff.mp hu₀_eig) fun i ↦ hb (eD i).1
  have hwExt_orth : Orthonormal ℝ (fun j : Fin (d + 2) ↦ wb (eD' j).1) :=
    wb.orthonormal.comp _ fun _ _ hij ↦ eD'.injective (Subtype.ext hij)
  have hmuR_inj : Function.Injective (fun j : Fin (d + 2) ↦ mu (eD' j).1) :=
    fun _ _ hij ↦ eD'.injective (Subtype.ext (hmu_off.injOn (eD' _).2 (eD' _).2 hij))
  have hdisjR : ∀ (j : Fin (d + 2)) (i : Fin (d + 1)), mu (eD' j).1 ≠ lamR i := fun j i ↦
    Fin.cases (hmu_ne_lam₀ (eD' j).1 (Finset.mem_compl.mp (eD' j).2))
      (fun i' ↦ hdisj (eD' j).1 (Finset.mem_compl.mp (eD' j).2)
        (eD i').1 (Finset.mem_compl.mp (eD i').2)) i
  have hw_span : ∀ j : Fin (d + 2),
      ∃ c : Fin (d + 1) → ℝ, Fin.init ⇑(wb (eD' j).1) = ∑ i : Fin (d + 1), c i • ⇑(uExt i) := by
    intro j
    let y : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Fin.init ⇑(wb (eD' j).1))
    let yTail : EuclideanSpace ℝ (Fin n) := ∑ i : Fin d, (⇑y ⬝ᵥ ⇑(b (eD i).1)) • b (eD i).1
    have hyV_eig : y - yTail ∈ eigenspaceAt A lam₀ :=
      (mem_eigenspaceAt_orthogonal_iff_orthonormalBasis hb lam₀ D hD _).1.mpr fun r hr ↦ by
        let i₀ : Fin d := eD.symm ⟨r, Finset.mem_compl.mpr hr⟩
        have hi₀ : (eD i₀).1 = r :=
          congrArg Subtype.val (eD.apply_symm_apply ⟨r, Finset.mem_compl.mpr hr⟩)
        have hdot_yTail : ⇑yTail ⬝ᵥ ⇑(b r) = ⇑y ⬝ᵥ ⇑(b r) := by
          simp only [yTail, WithLp.ofLp_sum, WithLp.ofLp_smul, sum_dotProduct, smul_dotProduct,
            smul_eq_mul, orthonormalBasis_dotProduct_local b]
          have hif : ∀ i : Fin d, ((eD i).1 = r) ↔ (i = i₀) := fun i ↦ by
            rw [← hi₀]; exact ⟨fun h ↦ eD.injective (Subtype.ext h), fun h ↦ h ▸ rfl⟩
          simp only [hif, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
            ↓reduceIte, hi₀]
        change (⇑y - ⇑yTail) ⬝ᵥ ⇑(b r) = 0
        rw [sub_dotProduct, hdot_yTail, sub_self]
    have hdisj_sub : Disjoint VMpre (Submodule.span ℝ {u₀}) := by
      rw [Submodule.disjoint_def]
      rintro _ hz1 hz2
      rcases Submodule.mem_span_singleton.mp hz2 with ⟨t, rfl⟩
      have hi := (Submodule.mem_orthogonal _ _).mp hu₀_perp_pre (t • u₀) hz1
      rw [inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, hu₀_norm,
        one_pow, mul_one] at hi
      rw [hi, zero_smul]
    have hsup_eq : VMpre ⊔ Submodule.span ℝ {u₀} = eigenspaceAt A lam₀ := by
      refine Submodule.eq_of_le_of_finrank_eq
        (sup_le hVMpre_le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hu₀_eig))) ?_
      have hsum := Submodule.finrank_sup_add_finrank_inf_eq VMpre (Submodule.span ℝ {u₀})
      rw [hdisj_sub.eq_bot, finrank_bot, add_zero, hfr_VMpre,
        finrank_span_singleton (fun h0 ↦ by simp [h0] at hu₀_norm)] at hsum
      exact hsum.trans hfr_A.symm
    obtain ⟨vM, hvM, wU, hwU, hyV_eq⟩ := Submodule.mem_sup.mp (hsup_eq ▸ hyV_eig)
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hwU
    have hvM_zero : vM = 0 := by
      have hy_inner : inner ℝ vM y = 0 := by
        rw [dotProduct_arrowVec_snoc_inner]
        exact (Submodule.mem_orthogonal _ _).mp
          (hnondeg_perp (eD' j).1 (Finset.mem_compl.mp (eD' j).2)) (arrowEmb n vM) hvM
      have hyTail_inner : inner ℝ vM yTail = 0 := by
        simp only [yTail, inner_sum, inner_smul_right]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hz := (mem_eigenspaceAt_orthogonal_iff_orthonormalBasis hb lam₀ D hD vM).1.mp
          (hVMpre_le hvM) (eD i).1 (Finset.mem_compl.mp (eD i).2)
        have hbi : inner ℝ vM (b (eD i).1) = 0 := by
          rwa [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
        rw [hbi, mul_zero]
      have hself : inner ℝ vM vM = 0 := by
        have heq := congrArg (inner ℝ vM) hyV_eq
        rw [inner_sub_right, hy_inner, hyTail_inner, sub_zero, inner_add_right, inner_smul_right,
          (Submodule.mem_orthogonal _ _).mp hu₀_perp_pre vM hvM, mul_zero, add_zero] at heq
        exact heq
      rwa [real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at hself
    refine ⟨Fin.cons t (fun i ↦ ⇑y ⬝ᵥ ⇑(b (eD i).1)), ?_⟩
    have hlp := congrArg WithLp.ofLp (eq_add_of_sub_eq (by simpa [hvM_zero] using hyV_eq.symm))
    simpa only [Fin.sum_univ_succ, uExt, Fin.cons_zero, Fin.cons_succ, WithLp.ofLp_add,
      WithLp.ofLp_smul, WithLp.ofLp_sum, yTail] using hlp
  let muR : Fin (d + 2) → ℝ := fun j ↦ mu (eD' j).1
  have hwt := compressed_symBorderMatrix_weights hA huExt_orth huExt_eig hlamR_inj hwExt_orth
    (fun j ↦ hwb (eD' j).1) hmuR_inj hdisjR hw_span
  have hnod1_fn : ∀ x : ℝ, nodalProd muR x = ∏ k ∈ D'ᶜ, (x - mu k) := fun x ↦ by
    rw [nodalProd_def]; exact prod_orderIso eD' (fun k ↦ x - mu k)
  have hu₀_wt : (a ⬝ᵥ ⇑u₀) ^ 2 = -((∏ k ∈ D'ᶜ, (lam₀ - mu k)) / ∏ j ∈ Dᶜ, (lam₀ - lam j)) := by
    have h0 := hwt 0
    have herase0 : (Finset.univ : Finset (Fin (d + 1))).erase 0 = Finset.univ.image Fin.succ := by
      ext j; refine Fin.cases (by simp) (fun j' ↦ by simp) j
    have hnod2 : nodalEraseProd lamR 0 (lamR 0) = ∏ j ∈ Dᶜ, (lam₀ - lam j) := by
      rw [nodalEraseProd_def, herase0, Finset.prod_image (fun _ _ _ _ h ↦ Fin.succ_injective _ h)]
      simp only [lamR, Fin.cons_zero, Fin.cons_succ]
      exact prod_orderIso eD (fun j ↦ lam₀ - lam j)
    change (a ⬝ᵥ ⇑(uExt 0)) ^ 2 =
      -(nodalProd muR (lamR 0) / nodalEraseProd lamR 0 (lamR 0)) at h0
    rw [hnod2] at h0
    simpa only [uExt, Fin.cons_zero, lamR, hnod1_fn] using h0
  have hr_wt : ∀ r ∉ D, (a ⬝ᵥ ⇑(b r)) ^ 2 =
      -((∏ k ∈ D'ᶜ, (lam r - mu k)) /
        ((lam r - lam₀) * ∏ j ∈ Dᶜ.erase r, (lam r - lam j))) := fun r hr ↦ by
    let i₀ : Fin d := eD.symm ⟨r, Finset.mem_compl.mpr hr⟩
    have hi₀ : (eD i₀).1 = r :=
      congrArg Subtype.val (eD.apply_symm_apply ⟨r, Finset.mem_compl.mpr hr⟩)
    have h_i := hwt i₀.succ
    have herase_i : (Finset.univ : Finset (Fin (d + 1))).erase i₀.succ =
        insert 0 ((Finset.univ.erase i₀).image Fin.succ) := by
      ext j; refine Fin.cases (by simp [(Fin.succ_ne_zero i₀).symm]) (fun j' ↦ by simp) j
    have hnot : (0 : Fin (d + 1)) ∉ (Finset.univ.erase i₀).image Fin.succ := by
      simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
      rintro ⟨j, _, h0⟩; exact Fin.succ_ne_zero j h0
    have hnod2 : nodalEraseProd lamR i₀.succ (lamR i₀.succ) =
        (lam r - lam₀) * ∏ j ∈ Dᶜ.erase r, (lam r - lam j) := by
      rw [nodalEraseProd_def, herase_i, Finset.prod_insert hnot,
        Finset.prod_image (fun _ _ _ _ h ↦ Fin.succ_injective _ h)]
      simp only [lamR, Fin.cons_zero, Fin.cons_succ, hi₀]
      exact congrArg ((lam r - lam₀) * ·)
        (by simpa only [hi₀] using prod_orderIso_erase eD i₀ (fun j ↦ lam r - lam j))
    change (a ⬝ᵥ ⇑(uExt i₀.succ)) ^ 2 =
      -(nodalProd muR (lamR i₀.succ) / nodalEraseProd lamR i₀.succ (lamR i₀.succ)) at h_i
    rw [hnod2] at h_i
    simpa only [uExt, Fin.cons_succ, lamR, hi₀, hnod1_fn] using h_i
  refine ⟨hD'_nonempty,
    fun k hk ↦ ⟨hdeg_last_any (by rw [hwb k, hmu_D' k hk]),
      hdeg_mem_any (by rw [hwb k, hmu_D' k hk])⟩, hsub_map, hfr_M, hfr_A, ha_perp, hnondeg_perp,
    u₀, hu₀_eig, hu₀_norm, hu₀_perp, hu₀_wt, hr_wt⟩

end TheoremSix

end Papers.arxiv_2106_01819
