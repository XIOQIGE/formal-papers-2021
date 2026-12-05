module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charlotte Aten, Alex Iosevich, "A
   multi-linear geometric estimate", arXiv:2112.00810, https://arxiv.org/abs/2112.00810.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_00810.Defs
public import TauCeti.InformationTheory.Coding.EuclideanDual

import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Generalized Row Spaces and Relation Forms

Formalizes Section 3 (`main.tex:308-416`, `arXiv:2112.00810v1`):
$(k, A)$-row spaces `rowSpace`, coordinate $k$-rows `kRow` (`span_kRow_eq_rowSpace`),
four-way TFAE for $(A, B)$-non-degeneracy (`isABNonDegenerateAt_tfae`), corollaries,
`relationForm`, converse failure on $[d]^n$, and counterexamples/repairs for
`prop:relation_form_surjection` (`main.tex:386-393`) and `prop:relation_form_bijection`
(`main.tex:399-406`).
-/

namespace Papers.arxiv_2112_00810

open scoped TensorProduct

public section

/-! ### 1. Generalized $(k, A)$-row space and coordinate $k$-rows -/

section RowSpace

private lemma pi_eq_sum_single {F : Type*} [CommSemiring F] {d : ℕ} (y : Fin d → F) :
    y = ∑ i : Fin d, y i • Pi.single i (1 : F) := by
  classical
  ext j
  simp [Finset.sum_apply, Pi.single_apply]

/-- Linear map sending $x \in (F^d)^{\otimes(n - 1)}$ to
$(\mathrm{eval}_k(\varpi, e_0)(x), \dots, \mathrm{eval}_k(\varpi, e_{d-1})(x)) \in F^d$. -/
noncomputable def rowMap (F : Type*) [CommSemiring F] (d : ℕ) {n : ℕ} (k : Fin n)
    (ϖ : Form F (Fin d → F) n) : (⨂[F]^(n - 1) (Fin d → F)) →ₗ[F] (Fin d → F) where
  toFun x i := ϖ (insertSlot F (Fin d → F) k (Pi.single i (1 : F)) x)
  map_add' _ _ := by ext i; simp
  map_smul' _ _ := by ext i; simp

@[simp]
lemma rowMap_apply (F : Type*) [CommSemiring F] (d : ℕ) {n : ℕ} (k : Fin n)
    (ϖ : Form F (Fin d → F) n) (x : ⨂[F]^(n - 1) (Fin d → F)) (i : Fin d) :
    rowMap F d k ϖ x i = ϖ (insertSlot F (Fin d → F) k (Pi.single i (1 : F)) x) := by
  rfl

/-- Dot product of `rowMap F d k ϖ x` with `y` equals $\varpi$ with `y` inserted at slot `k`. -/
theorem rowMap_dotProduct {F : Type*} [CommSemiring F] {d n : ℕ} (k : Fin n)
    (ϖ : Form F (Fin d → F) n) (x : ⨂[F]^(n - 1) (Fin d → F)) (y : Fin d → F) :
    rowMap F d k ϖ x ⬝ᵥ y = ϖ (insertSlot F (Fin d → F) k y x) := by
  classical
  conv_rhs => rw [pi_eq_sum_single y]
  simp only [map_sum, map_smul, LinearMap.coe_sum, LinearMap.coe_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, dotProduct]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- The $(k, A)$-row space $\mathrm{Row}_{k, A}(\varpi) \le F^d$ (`main.tex:311-316`). -/
noncomputable def rowSpace {F : Type*} [CommSemiring F] {d n : ℕ} (ϖ : Form F (Fin d → F) n)
    (k : Fin n) (A : Submodule F (⨂[F]^(n - 1) (Fin d → F))) : Submodule F (Fin d → F) :=
  A.map (rowMap F d k ϖ)

lemma rowSpace_def {F : Type*} [CommSemiring F] {d n : ℕ} (ϖ : Form F (Fin d → F) n)
    (k : Fin n) (A : Submodule F (⨂[F]^(n - 1) (Fin d → F))) :
    rowSpace ϖ k A = A.map (rowMap F d k ϖ) := by
  rfl

@[simp]
lemma mem_rowSpace_iff {F : Type*} [CommSemiring F] {d n : ℕ} {ϖ : Form F (Fin d → F) n}
    {k : Fin n} {A : Submodule F (⨂[F]^(n - 1) (Fin d → F))} {y : Fin d → F} :
    y ∈ rowSpace ϖ k A ↔ ∃ x ∈ A, rowMap F d k ϖ x = y := by
  rw [rowSpace_def, Submodule.mem_map]

lemma rowMap_mem_rowSpace {F : Type*} [CommSemiring F] {d n : ℕ} {ϖ : Form F (Fin d → F) n}
    {k : Fin n} {A : Submodule F (⨂[F]^(n - 1) (Fin d → F))} {x : ⨂[F]^(n - 1) (Fin d → F)}
    (hx : x ∈ A) : rowMap F d k ϖ x ∈ rowSpace ϖ k A :=
  mem_rowSpace_iff.mpr ⟨x, hx, rfl⟩

/-- The $k$-row space $\mathrm{Row}_k(\varpi) = \mathrm{Row}_{k, \top}(\varpi)$ is the range of
`rowMap F d k ϖ` (`main.tex:318`). -/
theorem rowSpace_top {F : Type*} [CommSemiring F] {d n : ℕ} (ϖ : Form F (Fin d → F) n)
    (k : Fin n) : rowSpace ϖ k ⊤ = LinearMap.range (rowMap F d k ϖ) := by
  rw [rowSpace_def, Submodule.map_top]

/-- Coordinate $k$-row vector $u_\sigma \in F^d$ for $\sigma : \mathrm{Fin}\,(n - 1) \to
\mathrm{Fin}\,d$ (`main.tex:318-323`). -/
noncomputable def kRow (F : Type*) [CommSemiring F] (d : ℕ) {n : ℕ} (k : Fin n)
    (ϖ : Form F (Fin d → F) n) (σ : Fin (n - 1) → Fin d) : Fin d → F :=
  rowMap F d k ϖ (PiTensorProduct.tprod F fun j ↦ Pi.single (σ j) (1 : F))

lemma kRow_def (F : Type*) [CommSemiring F] (d : ℕ) {n : ℕ} (k : Fin n)
    (ϖ : Form F (Fin d → F) n) (σ : Fin (n - 1) → Fin d) :
    kRow F d k ϖ σ =
      rowMap F d k ϖ (PiTensorProduct.tprod F fun j ↦ Pi.single (σ j) (1 : F)) := by
  rfl

@[simp]
lemma kRow_apply (F : Type*) [CommSemiring F] (d : ℕ) {n : ℕ} (k : Fin n)
    (ϖ : Form F (Fin d → F) n) (σ : Fin (n - 1) → Fin d) (α : Fin d) :
    kRow F d k ϖ σ α =
      ϖ (insertSlot F (Fin d → F) k (Pi.single α (1 : F))
        (PiTensorProduct.tprod F fun j ↦ Pi.single (σ j) (1 : F))) := by
  rfl

/-- The span of the coordinate $k$-row vectors equals $\mathrm{Row}_k(\varpi)$
(`main.tex:323`). -/
theorem span_kRow_eq_rowSpace (F : Type*) [CommSemiring F] {d n : ℕ} (k : Fin n)
    (ϖ : Form F (Fin d → F) n) :
    Submodule.span F (Set.range (kRow F d k ϖ)) = rowSpace ϖ k ⊤ := by
  classical
  let b := Basis.piTensorProduct (fun _ : Fin (n - 1) ↦ Pi.basisFun F (Fin d))
  have hb : ∀ σ, rowMap F d k ϖ (b σ) = kRow F d k ϖ σ := fun σ ↦ by
    rw [Basis.piTensorProduct_apply, kRow_def]; simp only [Pi.basisFun_apply]
  rw [rowSpace_def, ← b.span_eq, Submodule.map_span, ← Set.range_comp]
  congr 1; ext v; simp [hb]

/-- Coordinate expansion of $\varpi$ on a pure tensor with `y` at slot `k` via $k$-rows
(`main.tex:319-322`). -/
theorem eval_tprod_eq_sum_kRow {F : Type*} [CommSemiring F] {d n : ℕ} (k : Fin n)
    (ϖ : Form F (Fin d → F) n) (y : Fin d → F) (x : Fin (n - 1) → (Fin d → F)) :
    ϖ (insertSlot F (Fin d → F) k y (PiTensorProduct.tprod F x)) =
      ∑ σ : Fin (n - 1) → Fin d,
        (∏ j : Fin (n - 1), x j (σ j)) * (kRow F d k ϖ σ ⬝ᵥ y) := by
  classical
  let b := Basis.piTensorProduct (fun _ : Fin (n - 1) ↦ Pi.basisFun F (Fin d))
  have hrep : PiTensorProduct.tprod F x = ∑ σ, b.repr (PiTensorProduct.tprod F x) σ • b σ :=
    (b.sum_repr (PiTensorProduct.tprod F x)).symm
  rw [← rowMap_dotProduct, hrep, map_sum]
  simp only [map_smul, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have hc : b.repr (PiTensorProduct.tprod F x) σ = ∏ j : Fin (n - 1), x j (σ j) := by
    rw [Basis.piTensorProduct_repr_tprod_apply]
    exact Finset.prod_congr rfl fun j _ ↦ by simp [Pi.basisFun_repr]
  have hrow : rowMap F d k ϖ (b σ) = kRow F d k ϖ σ := by
    rw [Basis.piTensorProduct_apply, kRow_def]; simp only [Pi.basisFun_apply]
  simp only [hc, hrow, Finset.mul_sum, mul_assoc]

end RowSpace

/-! ### 2. Four-way characterization of $(A, B)$-non-degeneracy and corollaries -/

section NonDegeneracyTFAE

/-- $(A, B)$-non-degeneracy in coordinate $k$ is equivalent to
$B \cap (\mathrm{Row}_{k, A}(\varpi))^\perp = 0$. -/
theorem isABNonDegenerateAt_iff_inf_euclideanDual_eq_bot {F : Type*} [CommSemiring F] {d n : ℕ}
    (ϖ : Form F (Fin d → F) n) (A : Submodule F (⨂[F]^(n - 1) (Fin d → F)))
    (B : Submodule F (Fin d → F)) (k : Fin n) :
    IsABNonDegenerateAt ϖ A B k ↔
      B ⊓ Submodule.euclideanDual (rowSpace ϖ k A) = ⊥ := by
  rw [isABNonDegenerateAt_iff, eq_bot_iff]
  constructor
  · intro h y ⟨hyB, hyD⟩
    rw [Submodule.mem_bot]; by_contra hy0
    obtain ⟨z, hzA, hnz⟩ := h y hyB hy0
    have hdot := Submodule.mem_euclideanDual.mp hyD _ (rowMap_mem_rowSpace hzA)
    rw [rowMap_dotProduct] at hdot; exact hnz hdot
  · intro h y hyB hy0
    have hyD : y ∉ Submodule.euclideanDual (rowSpace ϖ k A) := fun hmem ↦
      hy0 ((Submodule.mem_bot F).mp (h ⟨hyB, hmem⟩))
    rw [Submodule.mem_euclideanDual] at hyD; push Not at hyD
    obtain ⟨u, hu, _⟩ := hyD
    obtain ⟨z, hzA, rfl⟩ := mem_rowSpace_iff.mp hu
    exact ⟨z, hzA, by rwa [← rowMap_dotProduct]⟩

/-- Four-way characterization of $(A, B)$-non-degeneracy in coordinate $k$
(`main.tex:327-339`). -/
theorem isABNonDegenerateAt_tfae {F : Type*} [Field F] {d n : ℕ}
    (ϖ : Form F (Fin d → F) n) (A : Submodule F (⨂[F]^(n - 1) (Fin d → F)))
    (B : Submodule F (Fin d → F)) (k : Fin n) :
    List.TFAE [
      IsABNonDegenerateAt ϖ A B k,
      ∀ (y : Fin d → F) (hy : y ∈ B), y ≠ 0 → evalForm F (Fin d → F) k A B ϖ ⟨y, hy⟩ ≠ 0,
      ∀ y ∈ B, y ≠ 0 →
        ∃ m : ℕ, ∃ x : Fin m → Fin (n - 1) → (Fin d → F),
          (∀ i j, x i j ≠ 0) ∧
          (∑ i, ϖ (insertSlot F (Fin d → F) k y (PiTensorProduct.tprod F (x i)))) ≠ 0 ∧
          (∑ i, PiTensorProduct.tprod F (x i)) ∈ A ∧
          (∑ i, PiTensorProduct.tprod F (x i)) ≠ 0,
      B ⊓ Submodule.euclideanDual (rowSpace ϖ k A) = ⊥
    ] := by
  classical
  tfae_have 1 → 2 := fun h y hy hy0 hev ↦ by
    obtain ⟨z, hzA, hnz⟩ := isABNonDegenerateAt_iff.mp h y hy hy0
    have hz0 := DFunLike.congr_fun hev ⟨z, hzA⟩
    rw [evalForm_apply, LinearMap.zero_apply] at hz0; exact hnz hz0
  tfae_have 2 → 1 := fun h ↦ isABNonDegenerateAt_iff.mpr fun y hy hy0 ↦ by
    by_contra! hall; apply h y hy hy0; ext ⟨z, hz⟩
    rw [evalForm_apply, LinearMap.zero_apply]; exact hall z hz
  tfae_have 2 → 3 := fun h y hy hy0 ↦ by
    obtain ⟨z_sub, hz_ne⟩ := DFunLike.ne_iff.mp (h y hy hy0)
    have hnz : ϖ (insertSlot F (Fin d → F) k y z_sub.1) ≠ 0 := by
      simpa [evalForm_apply] using hz_ne
    have hz0 : z_sub.1 ≠ 0 := fun h0 ↦ hnz (by rw [h0, map_zero, map_zero])
    let b := Basis.piTensorProduct (fun _ : Fin (n - 1) ↦ Pi.basisFun F (Fin d))
    by_cases hn : n = 1
    · let σ₀ : Fin (n - 1) → Fin d := fun j ↦ absurd j.isLt (by omega)
      have huniq : ∀ σ : Fin (n - 1) → Fin d, σ = σ₀ := fun _ ↦
        funext fun j ↦ absurd j.isLt (by omega)
      let c : F := b.repr z_sub.1 σ₀
      have hz_eq : z_sub.1 = c • b σ₀ := by
        have hsum := (b.sum_repr z_sub.1).symm
        rwa [Finset.sum_eq_single_of_mem σ₀ (Finset.mem_univ σ₀)
          (fun σ _ hne ↦ absurd (huniq σ) hne)] at hsum
      have hc0 : c ≠ 0 := fun hc ↦ hz0 (by rw [hz_eq, hc, zero_smul])
      have hb_mem : b σ₀ ∈ A :=
        (by rw [hz_eq, smul_smul, inv_mul_cancel₀ hc0, one_smul] : c⁻¹ • z_sub.1 = b σ₀) ▸
          A.smul_mem _ z_sub.2
      have hb_eval : ϖ (insertSlot F (Fin d → F) k y (b σ₀)) ≠ 0 := fun h0 ↦
        hnz (by rw [hz_eq, map_smul, map_smul, h0, smul_zero])
      have hb_tprod : b σ₀ = PiTensorProduct.tprod F (fun j ↦ Pi.single (σ₀ j) (1 : F)) := by
        rw [Basis.piTensorProduct_apply]; simp only [Pi.basisFun_apply]
      refine ⟨1, fun _ j ↦ Pi.single (σ₀ j) (1 : F), fun _ j ↦ absurd j.isLt (by omega),
        ?_, ?_, ?_⟩
      · simpa [← hb_tprod] using hb_eval
      · simpa [← hb_tprod] using hb_mem
      · simpa [← hb_tprod] using b.ne_zero σ₀
    · have hpos : 0 < n - 1 := by have := k.pos; omega
      let i0 : Fin (n - 1) := ⟨0, hpos⟩
      let s : Finset (Fin (n - 1) → Fin d) := Finset.univ.filter fun σ ↦ b.repr z_sub.1 σ ≠ 0
      let u : (Fin (n - 1) → Fin d) → Fin (n - 1) → (Fin d → F) := fun σ j ↦
        if j = i0 then b.repr z_sub.1 σ • Pi.single (σ j) (1 : F) else Pi.single (σ j) (1 : F)
      have hu_tprod : ∀ σ, PiTensorProduct.tprod F (u σ) = b.repr z_sub.1 σ • b σ := fun σ ↦ by
        let base : Fin (n - 1) → (Fin d → F) := fun j ↦ Pi.single (σ j) (1 : F)
        have hu_eq : u σ = Function.update base i0 (b.repr z_sub.1 σ • base i0) := by
          ext j; dsimp [u, base]; split_ifs with hj
          · subst hj; simp
          · simp [Function.update_of_ne hj]
        rw [hu_eq, (PiTensorProduct.tprod F).map_update_smul, Function.update_eq_self]
        congr 1; rw [Basis.piTensorProduct_apply]; simp only [Pi.basisFun_apply]; rfl
      have hz_sum : (∑ σ ∈ s, PiTensorProduct.tprod F (u σ)) = z_sub.1 := calc
        (∑ σ ∈ s, PiTensorProduct.tprod F (u σ))
            = ∑ σ ∈ s, b.repr z_sub.1 σ • b σ := Finset.sum_congr rfl fun σ _ ↦ hu_tprod σ
        _ = ∑ σ : Fin (n - 1) → Fin d, b.repr z_sub.1 σ • b σ := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun σ _ ↦ ?_
            by_cases hne : b.repr z_sub.1 σ = 0 <;> simp [hne]
        _ = z_sub.1 := b.sum_repr z_sub.1
      let e : Fin s.card ≃ s := (Finset.equivFin s).symm
      have hsum_tprod : (∑ i : Fin s.card, PiTensorProduct.tprod F (u (e i).1)) = z_sub.1 := by
        rw [Fintype.sum_equiv e _ (fun x : s ↦ PiTensorProduct.tprod F (u x.1)) (fun _ ↦ rfl),
          Finset.sum_coe_sort s (fun σ ↦ PiTensorProduct.tprod F (u σ)), hz_sum]
      refine ⟨s.card, fun i ↦ u (e i).1, ?_, ?_, hsum_tprod ▸ z_sub.2, hsum_tprod ▸ hz0⟩
      · intro i j
        have hsingle : (Pi.single ((e i).1 j) (1 : F) : Fin d → F) ≠ 0 := fun hs0 ↦ by
          have := congrFun hs0 ((e i).1 j); simp at this
        dsimp [u]; split_ifs
        · exact smul_ne_zero (Finset.mem_filter.mp (e i).2).2 hsingle
        · exact hsingle
      · rw [← map_sum, ← map_sum, hsum_tprod]; exact hnz
  tfae_have 3 → 2 := fun h y hy hy0 hev ↦ by
    obtain ⟨m, x, _, hsum_ne, hzA, _⟩ := h y hy hy0
    have hz0 := DFunLike.congr_fun hev ⟨∑ i, PiTensorProduct.tprod F (x i), hzA⟩
    rw [evalForm_apply, LinearMap.zero_apply, map_sum, map_sum] at hz0; exact hsum_ne hz0
  tfae_have 1 ↔ 4 := isABNonDegenerateAt_iff_inf_euclideanDual_eq_bot ϖ A B k
  tfae_finish

/-- Corollary (`main.tex:366-368`): $\varpi$ is non-degenerate in coordinate $k$ iff
$\mathrm{Row}_k(\varpi) = F^d$. -/
theorem isNonDegenerateAt_iff_rowSpace_eq_top {F : Type*} [Field F] {d n : ℕ}
    (ϖ : Form F (Fin d → F) n) (k : Fin n) :
    IsNonDegenerateAt ϖ k ↔ rowSpace ϖ k ⊤ = ⊤ := by
  have hnd : IsNonDegenerateAt ϖ k ↔ IsABNonDegenerateAt ϖ ⊤ ⊤ k := by
    simp [isNonDegenerateAt_iff, isABNonDegenerateAt_iff]
  rw [hnd, isABNonDegenerateAt_iff_inf_euclideanDual_eq_bot, top_inf_eq,
    ← Submodule.euclideanDual_injective.eq_iff, Submodule.euclideanDual_euclideanDual,
    Submodule.euclideanDual_bot_eq_top]

/-- Corollary (`main.tex:370-372`): $\varpi$ is $(A, \mathrm{Row}_{k, A}(\varpi))$-non-degenerate
in coordinate $k$ iff the dot product is non-degenerate on $\mathrm{Row}_{k, A}(\varpi)$. -/
theorem isABNonDegenerateAt_rowSpace_iff {F : Type*} [CommSemiring F] {d n : ℕ}
    (ϖ : Form F (Fin d → F) n) (A : Submodule F (⨂[F]^(n - 1) (Fin d → F))) (k : Fin n) :
    IsABNonDegenerateAt ϖ A (rowSpace ϖ k A) k ↔
      ∀ x ∈ rowSpace ϖ k A, x ≠ 0 → ∃ y ∈ rowSpace ϖ k A, x ⬝ᵥ y ≠ 0 := by
  rw [isABNonDegenerateAt_iff_inf_euclideanDual_eq_bot, eq_bot_iff]
  constructor
  · intro h x hx hx0
    have hxD : x ∉ Submodule.euclideanDual (rowSpace ϖ k A) := fun hmem ↦
      hx0 ((Submodule.mem_bot F).mp (h ⟨hx, hmem⟩))
    rw [Submodule.mem_euclideanDual'] at hxD; push Not at hxD; exact hxD
  · intro h x ⟨hxR, hxD⟩
    rw [Submodule.mem_bot]; by_contra hx0
    obtain ⟨y, hy, hne⟩ := h x hxR hx0
    exact hne (Submodule.mem_euclideanDual'.mp hxD y hy)

end NonDegeneracyTFAE

/-! ### 3. Forms of finite relations and projection/degeneracy results -/

section RelationForms

private lemma prod_update_split {F S : Type*} [CommSemiring F] {n : ℕ}
    (x : Fin n → (S → F)) (j : Fin n) (v : S → F) (s : Fin n → S) :
    (∏ r : Fin n, Function.update x j v r (s r)) =
      (∏ r ∈ Finset.univ.erase j, x r (s r)) * v (s j) := by
  rw [← Finset.mul_prod_erase Finset.univ (fun r ↦ Function.update x j v r (s r))
    (Finset.mem_univ j), Function.update_self, mul_comm]
  congr 1
  exact Finset.prod_congr rfl fun r hr ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hr)]

/-- The $F$-form $\theta_F \in \mathrm{Form}(F^S, n)$ of a finite relation $\theta \subseteq S^n$
(`main.tex:376-382`). -/
noncomputable def relationForm (F : Type*) [CommSemiring F] {S : Type*} [Fintype S]
    [DecidableEq S] {n : ℕ} (θ : Finset (Fin n → S)) : Form F (S → F) n :=
  ofMultilinearEquiv F (S → F) n
    { toFun := fun x ↦ ∑ s : Fin n → S, (if s ∈ θ then (1 : F) else 0) * ∏ j : Fin n, x j (s j)
      map_update_add' := fun {inst} x j v₁ v₂ ↦ by
        have hinst : inst = instDecidableEqFin n := Subsingleton.elim _ _; subst hinst
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [prod_update_split, prod_update_split, prod_update_split, Pi.add_apply]; ring
      map_update_smul' := fun {inst} x j c v ↦ by
        have hinst : inst = instDecidableEqFin n := Subsingleton.elim _ _; subst hinst
        rw [smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [prod_update_split, prod_update_split, Pi.smul_apply, smul_eq_mul]
        simp only [RingHom.id_apply]
        ring }

@[simp]
lemma relationForm_tprod (F : Type*) [CommSemiring F] {S : Type*} [Fintype S] [DecidableEq S]
    {n : ℕ} (θ : Finset (Fin n → S)) (x : Fin n → (S → F)) :
    relationForm F θ (PiTensorProduct.tprod F x) = ∑ s ∈ θ, ∏ j : Fin n, x j (s j) := by
  dsimp only [relationForm]; rw [ofMultilinearEquiv_tprod]
  simp only [MultilinearMap.coe_mk, ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
  congr 1; ext s; simp

lemma relationForm_tprod_single (F : Type*) [CommSemiring F] {S : Type*} [Fintype S]
    [DecidableEq S] {n : ℕ} (θ : Finset (Fin n → S)) (τ : Fin n → S) :
    relationForm F θ (PiTensorProduct.tprod F fun j ↦ Pi.single (τ j) (1 : F)) =
      if τ ∈ θ then 1 else 0 := by
  rw [relationForm_tprod]
  have hprod : ∀ s : Fin n → S,
      (∏ j : Fin n, (Pi.single (M := fun _ : S ↦ F) (τ j) (1 : F)) (s j)) =
        if s = τ then 1 else 0 := fun s ↦ by
    by_cases h : s = τ
    · subst h; simp
    · obtain ⟨j, hj⟩ := Function.ne_iff.mp h
      rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc h]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (Pi.single_eq_of_ne hj 1)
  rw [Finset.sum_congr rfl fun s _ ↦ hprod s, Finset.sum_ite_eq']

private lemma exists_succAbove_cast_eq {n : ℕ} {k r : Fin n} (hr : r ≠ k) :
    ∃ i : Fin (n - 1), r = ((k.cast (Nat.succ_pred_eq_of_pos k.pos).symm).succAbove i).cast
      (Nat.succ_pred_eq_of_pos k.pos) := by
  have h : (n - 1) + 1 = n := Nat.succ_pred_eq_of_pos k.pos
  have hr' : r.cast h.symm ≠ k.cast h.symm := fun eq ↦
    hr (Fin.ext (by simpa using congrArg (fun t : Fin ((n - 1) + 1) ↦ t.val) eq))
  obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq hr'
  exact ⟨i, Fin.ext (by simpa using congrArg (fun t : Fin ((n - 1) + 1) ↦ t.val) hi.symm)⟩

private lemma insertVec_comp {α β : Type*} {n : ℕ} (k : Fin n) (f : α → β) (y : α)
    (x : Fin (n - 1) → α) :
    insertVec k (f y) (fun j ↦ f (x j)) = fun r ↦ f (insertVec k y x r) := by
  ext r; by_cases hr : r = k
  · subst hr; simp
  · obtain ⟨i, rfl⟩ := exists_succAbove_cast_eq hr; rw [insertVec_succAbove, insertVec_succAbove]

/-- Counterexample to the literal statement of `prop:relation_form_surjection`
(`main.tex:388`). -/
theorem relationForm_surjection_counterexample (F : Type*) [Field F] :
    let θ : Finset (Fin 2 → Fin 2) := {fun _ ↦ 0}
    let B : Submodule F (Fin 2 → F) := Submodule.span F {Pi.single (0 : Fin 2) (1 : F)}
    IsABNonDegenerateAt (relationForm F θ) ⊤ B 0 ∧
      Pi.single (0 : Fin 2) (1 : F) ∈ B ∧
      ¬ Function.Surjective (fun t : θ ↦ t.1 0) := by
  intro θ B
  refine ⟨?_, Submodule.subset_span (Set.mem_singleton _), ?_⟩
  · rw [isABNonDegenerateAt_iff]
    intro y hy hy0
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
    have hc0 : c ≠ 0 := fun hc ↦ hy0 (by simp [hc])
    refine ⟨PiTensorProduct.tprod F (fun _ : Fin 1 ↦ Pi.single (0 : Fin 2) (1 : F)),
      Submodule.mem_top, ?_⟩
    rw [insertSlot_tprod, relationForm_tprod]
    have h1 : insertVec (0 : Fin 2) (c • Pi.single (0 : Fin 2) (1 : F))
        (fun _ : Fin 1 ↦ Pi.single (0 : Fin 2) (1 : F)) 1 = Pi.single (0 : Fin 2) (1 : F) := by
      simpa using insertVec_succAbove (0 : Fin 2) (c • Pi.single (0 : Fin 2) (1 : F))
        (fun _ : Fin 1 ↦ Pi.single (0 : Fin 2) (1 : F)) 0
    simpa [θ, Finset.sum_singleton, Fin.prod_univ_two, insertVec_self, h1] using hc0
  · intro hsurj
    obtain ⟨⟨t, ht⟩, htk⟩ := hsurj 1
    simp only [θ, Finset.mem_singleton] at ht
    have h0 : t 0 = 1 := htk
    rw [ht] at h0
    exact absurd h0 (by decide)

/-- Repaired form of `prop:relation_form_surjection` (`main.tex:386-393`): if $\theta_F$ is
$(A, B)$-non-degenerate in coordinate $k$ and $\forall \alpha, e_\alpha \in B$, then
$\pi_k : \theta \to \mathrm{Fin}\,d$ is surjective. -/
theorem relationForm_surjective_of_isABNonDegenerateAt {F : Type*} [Field F] {d n : ℕ}
    (θ : Finset (Fin n → Fin d)) (A : Submodule F (⨂[F]^(n - 1) (Fin d → F)))
    (B : Submodule F (Fin d → F)) (k : Fin n)
    (hnd : IsABNonDegenerateAt (relationForm F θ) A B k)
    (hB : ∀ α : Fin d, Pi.single α (1 : F) ∈ B) :
    Function.Surjective (fun t : θ ↦ t.1 k) := by
  classical
  by_contra hnsurj
  obtain ⟨α, hα⟩ := not_forall.mp hnsurj
  have hnot : ∀ s ∈ θ, s k ≠ α := fun s hs hsk ↦ hα ⟨⟨s, hs⟩, hsk⟩
  have heα_dual : Pi.single α (1 : F) ∈
      Submodule.euclideanDual (rowSpace (relationForm F θ) k A) := by
    rw [Submodule.mem_euclideanDual]; rintro _ ⟨z, -, rfl⟩; rw [rowMap_dotProduct]
    induction z using PiTensorProduct.induction_on with
    | smul_tprod c x =>
        rw [map_smul, map_smul, insertSlot_tprod, relationForm_tprod]
        suffices h0 : (∑ s ∈ θ, ∏ j : Fin n,
            insertVec k (Pi.single α (1 : F)) x j (s j)) = 0 by rw [h0, smul_zero]
        refine Finset.sum_eq_zero fun s hs ↦ Finset.prod_eq_zero (Finset.mem_univ k) ?_
        rw [insertVec_self]
        exact Pi.single_eq_of_ne (M := fun _ : Fin d ↦ F) (hnot s hs) (1 : F)
    | add z₁ z₂ hz₁ hz₂ => rw [map_add, map_add, hz₁, hz₂, add_zero]
  have hbot := (isABNonDegenerateAt_iff_inf_euclideanDual_eq_bot (relationForm F θ) A B k).mp hnd
  have heα0 : (Pi.single α (1 : F) : Fin d → F) = 0 :=
    (Submodule.mem_bot F).mp (hbot ▸ ⟨hB α, heα_dual⟩)
  have h10 := congrFun heα0 α; simp at h10

/-- For $\theta = (\mathrm{Fin}\,n \to \mathrm{Fin}\,d)$, $\pi_k : \theta \to \mathrm{Fin}\,d$ is
surjective (`main.tex:397`). -/
theorem relationForm_univ_proj_surjective {d n : ℕ} (k : Fin n) :
    Function.Surjective (fun t : (Finset.univ : Finset (Fin n → Fin d)) ↦ t.1 k) :=
  fun α ↦ ⟨⟨fun _ ↦ α, Finset.mem_univ _⟩, rfl⟩

/-- For $\theta = (\mathrm{Fin}\,n \to \mathrm{Fin}\,d)$, $\mathrm{Row}_{k, A}(\theta_F) \le
\mathrm{span}\{(1, \dots, 1)\}$ (`main.tex:397`). -/
theorem rowSpace_relationForm_univ_le {F : Type*} [CommSemiring F] {d n : ℕ}
    (A : Submodule F (⨂[F]^(n - 1) (Fin d → F))) (k : Fin n) :
    rowSpace (relationForm F (Finset.univ : Finset (Fin n → Fin d))) k A ≤
      Submodule.span F {fun _ : Fin d ↦ (1 : F)} := by
  classical
  rintro _ ⟨z, -, rfl⟩
  induction z using PiTensorProduct.induction_on with
  | smul_tprod c x =>
      rw [map_smul]; refine Submodule.smul_mem _ c ?_
      let tprod_sum : F := ∏ i : Fin (n - 1), ∑ β : Fin d, x i β
      suffices hvec : rowMap F d k (relationForm F (Finset.univ : Finset (Fin n → Fin d)))
          (PiTensorProduct.tprod F x) = tprod_sum • (fun _ : Fin d ↦ (1 : F)) by
        rw [hvec]
        exact Submodule.smul_mem _ tprod_sum (Submodule.subset_span (Set.mem_singleton _))
      ext α
      rw [rowMap_apply, insertSlot_tprod, relationForm_tprod,
        ← Fintype.prod_sum (fun j β ↦ insertVec k (Pi.single α (1 : F)) x j β)]
      have h : (n - 1) + 1 = n := Nat.succ_pred_eq_of_pos k.pos
      let k' : Fin ((n - 1) + 1) := k.cast h.symm
      rw [(Fintype.prod_equiv (finCongr h)
        (fun j ↦ ∑ β : Fin d, insertVec k (Pi.single α (1 : F)) x (j.cast h) β)
        (fun j ↦ ∑ β : Fin d, insertVec k (Pi.single α (1 : F)) x j β) fun _ ↦ rfl).symm,
        Fin.prod_univ_succAbove _ k']
      have hk : (∑ β : Fin d, insertVec k (Pi.single α (1 : F)) x (k'.cast h) β) = 1 := by
        have hcast : k'.cast h = k := Fin.ext rfl
        rw [hcast, insertVec_self, Finset.sum_pi_single']; simp
      have hrest : (∏ i : Fin (n - 1), ∑ β : Fin d,
          insertVec k (Pi.single α (1 : F)) x ((k'.succAbove i).cast h) β) = tprod_sum :=
        Finset.prod_congr rfl fun i _ ↦ by rw [insertVec_succAbove]
      rw [hk, one_mul, hrest]; simp
  | add z₁ z₂ hz₁ hz₂ => rw [map_add]; exact Submodule.add_mem _ hz₁ hz₂

/-- Converse failure remark (`main.tex:397`): for $\theta = [d]^n$, if
$B \cap \langle(1, \dots, 1)\rangle^\perp \neq 0$, then $\theta_F$ is not
$(A, B)$-non-degenerate in coordinate $k$. -/
theorem not_isABNonDegenerateAt_relationForm_univ {F : Type*} [CommSemiring F] {d n : ℕ}
    (A : Submodule F (⨂[F]^(n - 1) (Fin d → F))) (B : Submodule F (Fin d → F)) (k : Fin n)
    (hB : B ⊓ Submodule.euclideanDual (Submodule.span F {fun _ : Fin d ↦ (1 : F)}) ≠ ⊥) :
    ¬ IsABNonDegenerateAt (relationForm F (Finset.univ : Finset (Fin n → Fin d))) A B k := by
  rw [isABNonDegenerateAt_iff_inf_euclideanDual_eq_bot]; intro hbot
  exact hB (le_bot_iff.mp (hbot ▸
    inf_le_inf_left B (Submodule.euclideanDual_antitone (rowSpace_relationForm_univ_le A k))))

/-- Remove coordinate `k : Fin n` from an `n`-tuple `s : Fin n → α`. -/
def dropVec {α : Type*} {n : ℕ} (k : Fin n) (s : Fin n → α) : Fin (n - 1) → α :=
  fun j ↦ s (((k.cast (Nat.succ_pred_eq_of_pos k.pos).symm).succAbove j).cast
    (Nat.succ_pred_eq_of_pos k.pos))

lemma dropVec_def {α : Type*} {n : ℕ} (k : Fin n) (s : Fin n → α) :
    dropVec k s = fun j ↦
      s (((k.cast (Nat.succ_pred_eq_of_pos k.pos).symm).succAbove j).cast
        (Nat.succ_pred_eq_of_pos k.pos)) := by
  rfl

@[simp]
lemma dropVec_insertVec {α : Type*} {n : ℕ} (k : Fin n) (y : α) (x : Fin (n - 1) → α) :
    dropVec k (insertVec k y x) = x := by
  ext j; exact insertVec_succAbove k y x j

@[simp]
lemma insertVec_self_dropVec {α : Type*} {n : ℕ} (k : Fin n) (s : Fin n → α) :
    insertVec k (s k) (dropVec k s) = s := by
  ext r; by_cases hr : r = k
  · subst hr; simp
  · obtain ⟨i, rfl⟩ := exists_succAbove_cast_eq hr; rw [insertVec_succAbove, dropVec_def]

/-- Counterexample to the literal statement of `prop:relation_form_bijection`
(`main.tex:399-406`). -/
theorem relationForm_bijection_counterexample (F : Type*) [Field F] :
    let θ : Finset (Fin 2 → Fin 2) := {fun _ ↦ 0, fun j ↦ if j = 0 then 1 else 0}
    let A : Submodule F (⨂[F]^(2 - 1) (Fin 2 → F)) := ⊤
    let B : Submodule F (Fin 2 → F) := ⊤
    Function.Bijective (fun t : θ ↦ t.1 0) ∧
      (∀ t ∈ θ,
        PiTensorProduct.tprod F (fun j : Fin (2 - 1) ↦ Pi.single (dropVec 0 t j) (1 : F)) ∈ A) ∧
      ¬ IsABNonDegenerateAt (relationForm F θ) A B 0 := by
  intro θ A B
  refine ⟨⟨?_, ?_⟩, fun _ _ ↦ Submodule.mem_top, ?_⟩
  · rintro ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩ h0
    simp only [θ, Finset.mem_insert, Finset.mem_singleton] at ht₁ ht₂
    rcases ht₁ with rfl | rfl <;> rcases ht₂ with rfl | rfl <;> dsimp at h0
    · rfl
    · exact absurd h0 (by decide)
    · exact absurd h0 (by decide)
    · rfl
  · intro α; fin_cases α
    · exact ⟨⟨fun _ ↦ 0, Finset.mem_insert_self _ _⟩, rfl⟩
    · exact ⟨⟨fun j ↦ if j = 0 then 1 else 0,
        Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self _))⟩, rfl⟩
  · rw [isABNonDegenerateAt_iff]; push Not
    let y : Fin 2 → F := fun i ↦ if i = 0 then 1 else -1
    refine ⟨y, Submodule.mem_top, fun hy0 ↦ by have h0 := congrFun hy0 0; simp [y] at h0, ?_⟩
    suffices hall : ∀ z : ⨂[F]^(2 - 1) (Fin 2 → F),
        relationForm F θ (insertSlot F (Fin 2 → F) 0 y z) = 0 from fun z _ ↦ hall z
    intro z
    induction z using PiTensorProduct.induction_on with
    | smul_tprod c x =>
        rw [map_smul, map_smul, insertSlot_tprod, relationForm_tprod]
        suffices h0 : (∑ s ∈ θ, ∏ j : Fin 2, insertVec 0 y x j (s j)) = 0 by rw [h0, smul_zero]
        have ht0 : (fun _ : Fin 2 ↦ (0 : Fin 2)) ≠ (fun j : Fin 2 ↦ if j = 0 then 1 else 0) :=
          fun h ↦ absurd (congrFun h 0) (by decide)
        have h1 : insertVec (0 : Fin 2) y x 1 = x 0 := by
          simpa using insertVec_succAbove (0 : Fin 2) y x 0
        rw [Finset.sum_insert (Finset.notMem_singleton.mpr ht0), Finset.sum_singleton,
          Fin.prod_univ_two, Fin.prod_univ_two, insertVec_self, h1]
        simp [y]
    | add z₁ z₂ hz₁ hz₂ => rw [map_add, map_add, hz₁, hz₂, add_zero]

/-- Repaired form of `prop:relation_form_bijection` (`main.tex:399-406`): if $\pi_k$ is bijective,
`dropVec k` is injective on $\theta$, and $e_{\mathrm{dropVec}\,k\,t} \in A$ for all
$t \in \theta$, then $\theta_F$ is $(A, B)$-non-degenerate in coordinate $k$ for all $B$. -/
theorem isABNonDegenerateAt_relationForm_of_bijective {F : Type*} [CommSemiring F] {d n : ℕ}
    (θ : Finset (Fin n → Fin d)) (A : Submodule F (⨂[F]^(n - 1) (Fin d → F)))
    (B : Submodule F (Fin d → F)) (k : Fin n)
    (hbij : Function.Bijective (fun t : θ ↦ t.1 k))
    (hinj : Function.Injective (fun t : θ ↦ dropVec k t.1))
    (hA : ∀ t ∈ θ,
      PiTensorProduct.tprod F
        (fun j : Fin (n - 1) ↦ Pi.single (dropVec k t j) (1 : F)) ∈ A) :
    IsABNonDegenerateAt (relationForm F θ) A B k := by
  classical
  have hrow_top : rowSpace (relationForm F θ) k A = ⊤ := by
    rw [eq_top_iff]; intro y _; rw [pi_eq_sum_single y]
    refine Submodule.sum_mem _ fun α _ ↦ Submodule.smul_mem _ (y α) ?_
    obtain ⟨⟨t, ht⟩, htk⟩ := hbij.surjective α
    refine ⟨PiTensorProduct.tprod F (fun j ↦ Pi.single (dropVec k t j) (1 : F)), hA t ht, ?_⟩
    ext β
    rw [rowMap_apply, insertSlot_tprod,
      insertVec_comp k (fun γ : Fin d ↦ Pi.single γ (1 : F)) β (dropVec k t),
      relationForm_tprod_single]
    have hmem : insertVec k β (dropVec k t) ∈ θ ↔ β = α := by
      constructor
      · intro hs
        have hdrop : dropVec k (insertVec k β (dropVec k t)) = dropVec k t :=
          dropVec_insertVec k β (dropVec k t)
        have heq := congrArg (fun u : θ ↦ u.1 k) (hinj (a₁ := ⟨_, hs⟩) (a₂ := ⟨t, ht⟩) hdrop)
        dsimp only at heq htk; rw [insertVec_self] at heq; exact heq.trans htk
      · rintro rfl; rw [← htk, insertVec_self_dropVec]; exact ht
    by_cases hβα : β = α
    · subst hβα; rw [ite_eq_left_iff.mpr fun h ↦ absurd (hmem.mpr rfl) h, Pi.single_eq_same]
    · rw [ite_eq_right_iff.mpr fun hs ↦ absurd (hmem.mp hs) hβα, Pi.single_eq_of_ne hβα]
  rw [isABNonDegenerateAt_iff_inf_euclideanDual_eq_bot, hrow_top,
    Submodule.euclideanDual_top_eq_bot, inf_bot_eq]

end RelationForms

end

end Papers.arxiv_2112_00810
