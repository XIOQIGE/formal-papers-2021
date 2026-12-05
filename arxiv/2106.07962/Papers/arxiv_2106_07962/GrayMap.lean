module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Habibul Islam, Edgar Martínez-Moro, and Om Prakash, "Cyclic codes over a non-chain ring
R_{e,q} and their application to LCD codes", arXiv:2106.07962 (v1),
https://arxiv.org/abs/2106.07962. Original paper copyright (c) 2021 Habibul Islam, Edgar
Martínez-Moro, and Om Prakash, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.InformationTheory.Coding.SingletonBound
public import Papers.arxiv_2106_07962.RingCRT

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Gray Map $\varphi$, Component Codes, and Euclidean Duality over $R_{e,q}$

Gray map $\varphi : R_{e,q}^n \to \mathbb{F}_q^{en}$, existence of orthogonal-type scaling matrices
$M \in GL_e(\mathbb{F}_q)$ with $M M^T = \gamma I_e$, component code decomposition
$\mathcal{C} = \bigoplus_{i=1}^e \mu_i \mathcal{C}_i$, generator matrices of $\varphi(\mathcal{C})$,
Lemma 2, Theorem 1 (with repaired Gray-image dimension $ek$), and Theorem 2 of Islam,
Martínez-Moro, and Prakash (`arXiv:2106.07962v1`, Section 2).

## Main declarations

- `Papers.arxiv_2106_07962.isUnit_of_mul_transpose_eq_smul`,
  `Papers.arxiv_2106_07962.exists_mul_transpose_eq_scalar_iff`: invertibility and exact
  existence criterion for $M \in GL_e(\mathbb{F}_q)$ satisfying $M M^T = \gamma I_e$ over an odd
  finite field $\mathbb{F}_q$ ($\gamma^e$ is a square in $\mathbb{F}_q^\times$).
- `Papers.arxiv_2106_07962.grayMapSingle`, `Papers.arxiv_2106_07962.grayMap`,
  `Papers.arxiv_2106_07962.grayImage`, `Papers.arxiv_2106_07962.grayWeight`,
  `Papers.arxiv_2106_07962.grayWordWeight`, `Papers.arxiv_2106_07962.grayDist`,
  `Papers.arxiv_2106_07962.grayMinDist`, `Papers.arxiv_2106_07962.lemma_2_grayMap_isometry`:
  the Gray map $\varphi$ and its $\mathbb{F}_q$-linearity and isometry from $(R_{e,q}^n, d_G)$ to
  $(\mathbb{F}_q^{en}, d_H)$.
- `Papers.arxiv_2106_07962.componentCode`, `Papers.arxiv_2106_07962.directSumRingCode`,
  `Papers.arxiv_2106_07962.directSumRingCode_componentCode`,
  `Papers.arxiv_2106_07962.componentCode_directSumRingCode`,
  `Papers.arxiv_2106_07962.card_eq_prod_card_componentCode`,
  `Papers.arxiv_2106_07962.grayGeneratorMatrix`: CRT component decomposition
  $\mathcal{C} = \bigoplus_{i=1}^e \mu_i \mathcal{C}_i$, cardinality product formula, and
  generator matrix $\begin{pmatrix}\varphi(\mu_1 M_1) \\ \vdots \\
  \varphi(\mu_e M_e)\end{pmatrix}$ for $\varphi(\mathcal{C})$.
- `Papers.arxiv_2106_07962.theorem_1_grayImage_parameters`,
  `Papers.arxiv_2106_07962.euclideanDual_grayImage`,
  `Papers.arxiv_2106_07962.isSelfOrthogonal_grayImage`,
  `Papers.arxiv_2106_07962.isSelfDual_grayImage`, `Papers.arxiv_2106_07962.theorem_1_grayImage`:
  all four parts of Theorem 1 (including the repaired dimension $ek$ for $|\mathcal{C}| = q^{ek}$).
- `Papers.arxiv_2106_07962.euclideanDual_eq_directSumRingCode`,
  `Papers.arxiv_2106_07962.componentCode_euclideanDual`,
  `Papers.arxiv_2106_07962.isSelfDual_iff_forall_component`,
  `Papers.arxiv_2106_07962.theorem_2_dual_and_selfDual`: both parts of Theorem 2 on Euclidean
  duals and self-duality of $\mathcal{C} = \bigoplus_{i=1}^e \mu_i \mathcal{C}_i$.

## Source correspondence

Anchored to `main.tex` (`arXiv:2106.07962v1`):
- Matrix existence criterion (`main.tex:168-169`): `isUnit_of_mul_transpose_eq_smul`,
  `exists_mul_transpose_eq_scalar_iff`.
- Gray map `` and weights (`main.tex:169-185`): `grayMapSingle`, `grayMap`,
  `grayWeight`, `grayWordWeight`, `grayDist`, `grayMinDist`.
- Component codes and generator matrix (`main.tex:217-225`): `componentCode`,
  `directSumRingCode`, `directSumRingCode_componentCode`, `card_eq_prod_card_componentCode`,
  `grayGeneratorMatrix`.
- Lemma 2 (`main.tex:226-228`): `lemma_2_grayMap_isometry`.
- Theorem 1 (``, `main.tex:234-242`):
  `theorem_1_grayImage_parameters`, `euclideanDual_grayImage`, `isSelfOrthogonal_grayImage`,
  `isSelfDual_grayImage`, `theorem_1_grayImage`.
- Theorem 2 (``, `main.tex:268-274`):
  `euclideanDual_eq_directSumRingCode`, `isSelfDual_iff_forall_component`,
  `theorem_2_dual_and_selfDual`.

## Formalization Notes

In Theorem 1(1) (``, `main.tex:235, 237`), the source states that a linear
code $\mathcal{C}$ of length $n$ over $R_{e,q}$ with $|\mathcal{C}| = q^{ek}$ has Gray image
$\varphi(\mathcal{C})$ of parameters $[en, k, d_H]$. Because $\varphi$ is an $\mathbb{F}_q$-linear
bijection, $|\varphi(\mathcal{C})| = |\mathcal{C}| = q^{ek}$, so $\dim_{\mathbb{F}_q}
\varphi(\mathcal{C}) = ek$ (not $k$ when $e \ge 2$ and $k \ge 1$). `theorem_1_grayImage_parameters`
and `theorem_1_grayImage` formalize the repaired parameters $[en, ek, d_H]$, and `Errata.lean`
provides an explicit counterexample at $e = 2, q = 5, n = 1$.
-/

@[expose] public section

open Finset Matrix

namespace Papers.arxiv_2106_07962

/-! ### Orthogonal-type scaling matrices $M \in GL_e(\mathbb{F}_q)$ -/

section ScalingMatrix

/-- Any square matrix $M$ over a field $F$ satisfying $M M^T = \gamma I_e$ with $\gamma \neq 0$
is invertible ($M \in GL_e(F)$). -/
theorem isUnit_of_mul_transpose_eq_smul {F : Type*} [Field F] {e : ℕ}
    {M : Matrix (Fin e) (Fin e) F} {γ : F} (hγ : γ ≠ 0) (hM : M * Mᵀ = γ • (1 : Matrix _ _ F)) :
    IsUnit M := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet
  have h1 : (M * Mᵀ).det = (γ • (1 : Matrix (Fin e) (Fin e) F)).det := congrArg Matrix.det hM
  rw [Matrix.det_mul, Matrix.det_transpose, hdet, mul_zero, Matrix.det_smul, Matrix.det_one,
    mul_one, Fintype.card_fin] at h1
  exact pow_ne_zero e hγ h1.symm

private lemma sq_eq_sq_iff_eq_or_eq_neg {F : Type*} [Field F] (a b : F) :
    a ^ 2 = b ^ 2 ↔ a = b ∨ a = -b := by
  rw [← sub_eq_zero, sq_sub_sq, mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg, or_comm]

private lemma exists_sum_sq_eq_of_odd {F : Type*} [Field F] [Finite F]
    (h2 : (2 : F) ≠ 0) (γ : F) : ∃ a b : F, a ^ 2 + b ^ 2 = γ := by
  classical
  let _ := Fintype.ofFinite F
  let S : Finset F := Finset.univ.image (fun x : F ↦ x ^ 2)
  have h0mem : (0 : F) ∈ S := Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, by simp⟩
  have hfib0 : (Finset.univ.filter (fun x : F ↦ x ^ 2 = 0)).card = 1 := by
    have heq : Finset.univ.filter (fun x : F ↦ x ^ 2 = 0) = {0} := by
      ext x
      simp
    rw [heq, Finset.card_singleton]
  have hfib_ne : ∀ s ∈ S.erase 0,
      (Finset.univ.filter (fun x : F ↦ x ^ 2 = s)).card = 2 := by
    intro s hs
    obtain ⟨hs0, hsS⟩ := Finset.mem_erase.mp hs
    obtain ⟨x₀, _, rfl⟩ := Finset.mem_image.mp hsS
    have hx₀ : x₀ ≠ 0 := fun h ↦ hs0 (by simp [h])
    have hne : x₀ ≠ -x₀ := fun h ↦ hx₀ (by
      have hsum : x₀ + x₀ = 0 := add_eq_zero_iff_eq_neg.mpr h
      rw [← two_mul, mul_eq_zero] at hsum
      exact hsum.resolve_left h2)
    have heq : Finset.univ.filter (fun x : F ↦ x ^ 2 = x₀ ^ 2) = {x₀, -x₀} := by
      ext x
      simp [sq_eq_sq_iff_eq_or_eq_neg]
    rw [heq, Finset.card_pair hne]
  have hcardF : Fintype.card F + 1 = 2 * S.card := by
    have hsum := Finset.card_eq_sum_card_fiberwise
      (f := fun x : F ↦ x ^ 2) (s := Finset.univ) (t := S)
      (fun x _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ x))
    rw [Finset.card_univ, ← Finset.add_sum_erase S _ h0mem, hfib0,
      Finset.sum_congr rfl hfib_ne, Finset.sum_const, smul_eq_mul,
      Finset.card_erase_of_mem h0mem] at hsum
    have hSpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨0, h0mem⟩
    omega
  let T : Finset F := S.image (fun s ↦ γ - s)
  have hTcard : T.card = S.card :=
    Finset.card_image_of_injective S fun x y hxy ↦ sub_right_inj.mp hxy
  have hnot_disj : ¬ Disjoint S T := by
    intro hdisj
    have hle : (S ∪ T).card ≤ Fintype.card F := Finset.card_le_univ _
    rw [Finset.card_union_of_disjoint hdisj, hTcard] at hle
    omega
  obtain ⟨y, hyS, hyT⟩ := Finset.not_disjoint_iff.mp hnot_disj
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hyS
  obtain ⟨s, hsS, hys⟩ := Finset.mem_image.mp hyT
  obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hsS
  exact ⟨a, b, by linear_combination -hys⟩

private lemma exists_two_by_two_orth_of_odd {F : Type*} [Field F] [Finite F]
    (h2 : (2 : F) ≠ 0) (γ : F) :
    ∃ B : Matrix (Fin 2) (Fin 2) F, B * Bᵀ = γ • (1 : Matrix (Fin 2) (Fin 2) F) := by
  obtain ⟨a, b, hab⟩ := exists_sum_sq_eq_of_odd h2 γ
  refine ⟨Matrix.of ![![a, b], ![b, -a]], ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination hab
  · ring
  · ring
  · linear_combination hab

/-- **Existence criterion for orthogonal-type Gray matrices** (`main.tex:168-169`): over a finite
field $\mathbb{F}_q$ of odd characteristic and for $\gamma \in \mathbb{F}_q^\times$, there exists
$M \in GL_e(\mathbb{F}_q)$ with $M M^T = \gamma I_e$ if and only if $\gamma^e$ is a square in
$\mathbb{F}_q^\times$. -/
theorem exists_mul_transpose_eq_scalar_iff {F : Type*} [Field F] [Finite F]
    (h2 : (2 : F) ≠ 0) (e : ℕ) {γ : F} (hγ : γ ≠ 0) :
    (∃ M : Matrix (Fin e) (Fin e) F,
      IsUnit M ∧ M * Mᵀ = γ • (1 : Matrix (Fin e) (Fin e) F)) ↔
      ∃ c : F, c ≠ 0 ∧ γ ^ e = c ^ 2 := by
  classical
  constructor
  · rintro ⟨M, -, hM⟩
    have hdet : (M * Mᵀ).det = (γ • (1 : Matrix (Fin e) (Fin e) F)).det := congrArg Matrix.det hM
    rw [Matrix.det_mul, Matrix.det_transpose, ← sq, Matrix.det_smul, Matrix.det_one,
      mul_one, Fintype.card_fin] at hdet
    refine ⟨M.det, fun h0 ↦ pow_ne_zero e hγ (by simpa [h0] using hdet.symm), hdet.symm⟩
  · rintro ⟨c, -, hc⟩
    suffices h : ∃ M : Matrix (Fin e) (Fin e) F, M * Mᵀ = γ • (1 : Matrix (Fin e) (Fin e) F) by
      obtain ⟨M, hM⟩ := h
      exact ⟨M, isUnit_of_mul_transpose_eq_smul hγ hM, hM⟩
    rcases Nat.even_or_odd e with ⟨k, hk⟩ | ⟨k, hk⟩
    · obtain ⟨B, hB⟩ := exists_two_by_two_orth_of_odd h2 γ
      let σ : Fin e ≃ Fin 2 × Fin k :=
        (finCongr (by omega : e = 2 * k)).trans finProdFinEquiv.symm
      let M : Matrix (Fin e) (Fin e) F :=
        Matrix.of fun i j ↦ if (σ i).2 = (σ j).2 then B (σ i).1 (σ j).1 else 0
      refine ⟨M, ?_⟩
      ext i j
      rw [Matrix.mul_apply, ← Equiv.sum_comp σ.symm, Fintype.sum_prod_type]
      simp only [M, Matrix.transpose_apply, Matrix.of_apply, Equiv.apply_symm_apply]
      have hinner : ∀ a : Fin 2, (∑ b : Fin k,
          (if (σ i).2 = b then B (σ i).1 a else 0) *
          (if (σ j).2 = b then B (σ j).1 a else 0)) =
          if (σ i).2 = (σ j).2 then B (σ i).1 a * B (σ j).1 a else 0 := by
        intro a
        rw [Finset.sum_eq_single (σ i).2]
        · by_cases hij : (σ i).2 = (σ j).2
          · rw [hij]
            simp
          · have hij' : (σ j).2 ≠ (σ i).2 := fun h ↦ hij h.symm
            simp [hij, hij']
        · intro b _ hbi
          simp [Ne.symm hbi]
        · exact fun hi ↦ absurd (Finset.mem_univ (σ i).2) hi
      simp_rw [hinner]
      by_cases hij2 : (σ i).2 = (σ j).2
      · simp only [hij2, ↓reduceIte]
        have hBBT : (∑ a : Fin 2, B (σ i).1 a * B (σ j).1 a) =
            (γ • (1 : Matrix (Fin 2) (Fin 2) F)) (σ i).1 (σ j).1 := by
          rw [← hB, Matrix.mul_apply]
          rfl
        rw [hBBT]
        by_cases hij1 : (σ i).1 = (σ j).1
        · have hij : i = j := σ.injective (Prod.ext hij1 hij2)
          subst hij
          simp
        · have hij : i ≠ j := fun h ↦ hij1 (congrArg Prod.fst (congrArg σ h))
          simp [hij1, hij]
      · have hij : i ≠ j := fun h ↦ hij2 (congrArg Prod.snd (congrArg σ h))
        simp [hij2, hij]
    · let d : F := c * (γ ^ k)⁻¹
      have hd : d ^ 2 = γ := by
        have hpow : γ ^ e = γ * (γ ^ k) ^ 2 := by
          rw [hk, pow_add, pow_one, mul_comm 2 k, pow_mul, mul_comm]
        have hcsq : c ^ 2 = γ * (γ ^ k) ^ 2 := hc.symm.trans hpow
        calc d ^ 2 = c ^ 2 * ((γ ^ k) ^ 2)⁻¹ := by ring
          _ = (γ * (γ ^ k) ^ 2) * ((γ ^ k) ^ 2)⁻¹ := by rw [hcsq]
          _ = γ := mul_inv_cancel_right₀ (pow_ne_zero 2 (pow_ne_zero k hγ)) γ
      refine ⟨d • (1 : Matrix (Fin e) (Fin e) F), ?_⟩
      rw [Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, smul_smul, ← sq, hd]

end ScalingMatrix

/-! ### Gray map $\varphi$ and Lemma 2 -/

section GrayMapDef

variable {F : Type*} [Field F] {e : ℕ}

/-- Canonical coordinate equivalence `Fin n × Fin e ≃ Fin (e * n)` flattening $n$ blocks of
length $e$ into $\mathbb{F}_q^{en}$ in block order. -/
def grayIndexEquiv (e n : ℕ) : (Fin n × Fin e) ≃ Fin (e * n) :=
  finProdFinEquiv.trans (finCongr (Nat.mul_comm n e))

/-- Single-symbol Gray map $\varphi : R_{e,q} \to_{\mathbb{F}_q} \mathbb{F}_q^e$ sending
$r = \sum_{i=1}^e s_i \mu_i$ to $(s_1, \dots, s_e) M$. -/
noncomputable def grayMapSingle [NeZero e] (α : Fin e → F) (hα : Function.Injective α)
    (hroots : ∀ i : Fin e, α i ^ e = 1) (M : Matrix (Fin e) (Fin e) F) :
    RingR F e →ₗ[F] (Fin e → F) where
  toFun r := (ringRCrtEquiv α hα hroots r) ᵥ* M
  map_add' x y := by rw [map_add, Matrix.add_vecMul]
  map_smul' a x := by
    have hsmul : ringRCrtEquiv α hα hroots (a • x) = a • ringRCrtEquiv α hα hroots x := by
      ext i
      rw [Algebra.smul_def, map_mul, Pi.mul_apply, ringRCrtEquiv_algebraMap, Pi.smul_apply,
        smul_eq_mul]
    rw [hsmul, Matrix.smul_vecMul, RingHom.id_apply]

/-- Defining equation for `grayMapSingle`. -/
theorem grayMapSingle_def [NeZero e] (α : Fin e → F) (hα : Function.Injective α)
    (hroots : ∀ i : Fin e, α i ^ e = 1) (M : Matrix (Fin e) (Fin e) F) (r : RingR F e) :
    grayMapSingle α hα hroots M r = (ringRCrtEquiv α hα hroots r) ᵥ* M := rfl

/-- `grayMapSingle` is bijective whenever $M$ is invertible. -/
theorem grayMapSingle_bijective [NeZero e] (α : Fin e → F) (hα : Function.Injective α)
    (hroots : ∀ i : Fin e, α i ^ e = 1) {M : Matrix (Fin e) (Fin e) F} (hM : IsUnit M) :
    Function.Bijective (grayMapSingle α hα hroots M) := by
  have hinj : Function.Injective (grayMapSingle α hα hroots M) :=
    (Matrix.vecMul_injective_of_isUnit hM).comp (ringRCrtEquiv α hα hroots).injective
  have hsurj : Function.Surjective (grayMapSingle α hα hroots M) := by
    intro w
    obtain ⟨u, hu⟩ := hM
    refine ⟨(ringRCrtEquiv α hα hroots).symm (w ᵥ* (↑u⁻¹ : Matrix (Fin e) (Fin e) F)), ?_⟩
    rw [grayMapSingle_def, (ringRCrtEquiv α hα hroots).apply_symm_apply, Matrix.vecMul_vecMul,
      ← hu, Units.inv_mul, Matrix.vecMul_one]
  exact ⟨hinj, hsurj⟩

/-- Word-level Gray map $\varphi : R_{e,q}^n \to_{\mathbb{F}_q} \mathbb{F}_q^{en}$ (``)
applying `grayMapSingle` blockwise across $n$ coordinates. -/
noncomputable def grayMap [NeZero e] (α : Fin e → F) (hα : Function.Injective α)
    (hroots : ∀ i : Fin e, α i ^ e = 1) (M : Matrix (Fin e) (Fin e) F) (n : ℕ) :
    (Fin n → RingR F e) →ₗ[F] (Fin (e * n) → F) where
  toFun v k :=
    let ij := (grayIndexEquiv e n).symm k
    grayMapSingle α hα hroots M (v ij.1) ij.2
  map_add' u v := by
    ext k
    simp [map_add]
  map_smul' a u := by
    ext k
    simp [map_smul]

/-- Block-coordinate evaluation of `grayMap`. -/
@[simp]
theorem grayMap_apply_grayIndexEquiv [NeZero e] (α : Fin e → F) (hα : Function.Injective α)
    (hroots : ∀ i : Fin e, α i ^ e = 1) (M : Matrix (Fin e) (Fin e) F) (n : ℕ)
    (v : Fin n → RingR F e) (i : Fin n) (j : Fin e) :
    grayMap α hα hroots M n v (grayIndexEquiv e n (i, j)) =
      grayMapSingle α hα hroots M (v i) j := by
  change grayMapSingle α hα hroots M (v ((grayIndexEquiv e n).symm (grayIndexEquiv e n (i, j))).1)
      ((grayIndexEquiv e n).symm (grayIndexEquiv e n (i, j))).2 = _
  rw [(grayIndexEquiv e n).symm_apply_apply]

/-- `grayMap` is bijective whenever $M$ is invertible. -/
theorem grayMap_bijective [NeZero e] (α : Fin e → F) (hα : Function.Injective α)
    (hroots : ∀ i : Fin e, α i ^ e = 1) {M : Matrix (Fin e) (Fin e) F} (hM : IsUnit M) (n : ℕ) :
    Function.Bijective (grayMap α hα hroots M n) := by
  obtain ⟨hinj1, hsurj1⟩ := grayMapSingle_bijective α hα hroots hM
  constructor
  · intro u v huv
    ext i
    apply hinj1
    ext j
    have hij := congrFun huv (grayIndexEquiv e n (i, j))
    rwa [grayMap_apply_grayIndexEquiv, grayMap_apply_grayIndexEquiv] at hij
  · intro w
    have hex : ∀ i : Fin n, ∃ r : RingR F e,
        grayMapSingle α hα hroots M r = fun j : Fin e ↦ w (grayIndexEquiv e n (i, j)) :=
      fun i ↦ hsurj1 _
    choose v hv using hex
    refine ⟨v, ?_⟩
    ext k
    obtain ⟨⟨i, j⟩, rfl⟩ := (grayIndexEquiv e n).surjective k
    rw [grayMap_apply_grayIndexEquiv, hv i]

/-- Linear equivalence $\varphi : R_{e,q}^n \simeq_{\mathbb{F}_q} \mathbb{F}_q^{en}$ for an
invertible Gray matrix $M$. -/
noncomputable def grayMapEquiv [NeZero e] (α : Fin e → F) (hα : Function.Injective α)
    (hroots : ∀ i : Fin e, α i ^ e = 1) {M : Matrix (Fin e) (Fin e) F} (hM : IsUnit M) (n : ℕ) :
    (Fin n → RingR F e) ≃ₗ[F] (Fin (e * n) → F) :=
  LinearEquiv.ofBijective (grayMap α hα hroots M n) (grayMap_bijective α hα hroots hM n)

/-- The $\mathbb{F}_q$-linear Gray image $\varphi(\mathcal{C})$ of a linear code $\mathcal{C}$
over $R_{e,q}$. -/
noncomputable def grayImage [NeZero e] (α : Fin e → F) (hα : Function.Injective α)
    (hroots : ∀ i : Fin e, α i ^ e = 1) (M : Matrix (Fin e) (Fin e) F) {n : ℕ}
    (C : TauCeti.LinearCode (RingR F e) (Fin n)) : TauCeti.LinearCode F (Fin (e * n)) :=
  (C.restrictScalars F).map (grayMap α hα hroots M n)

/-- Membership in `grayImage`. -/
@[simp]
theorem mem_grayImage [NeZero e] (α : Fin e → F) (hα : Function.Injective α)
    (hroots : ∀ i : Fin e, α i ^ e = 1) (M : Matrix (Fin e) (Fin e) F) {n : ℕ}
    (C : TauCeti.LinearCode (RingR F e) (Fin n)) (w : Fin (e * n) → F) :
    w ∈ grayImage α hα hroots M C ↔ ∃ v ∈ C, grayMap α hα hroots M n v = w := Iff.rfl

/-- Gray weight $w_G(r) = w_H(\varphi(r))$ of an element $r \in R_{e,q}$. -/
noncomputable def grayWeight [DecidableEq F] [NeZero e] (α : Fin e → F)
    (hα : Function.Injective α) (hroots : ∀ i : Fin e, α i ^ e = 1)
    (M : Matrix (Fin e) (Fin e) F) (r : RingR F e) : ℕ :=
  hammingNorm (grayMapSingle α hα hroots M r)

/-- Gray weight $w_G(\overline{r}) = \sum_{i=0}^{n-1} w_G(r_i)$ of a codeword
$\overline{r} \in R_{e,q}^n$. -/
noncomputable def grayWordWeight [DecidableEq F] [NeZero e] (α : Fin e → F)
    (hα : Function.Injective α) (hroots : ∀ i : Fin e, α i ^ e = 1)
    (M : Matrix (Fin e) (Fin e) F) {n : ℕ} (v : Fin n → RingR F e) : ℕ :=
  ∑ i : Fin n, grayWeight α hα hroots M (v i)

/-- Gray distance $d_G(x, y) = w_G(x - y)$ on $R_{e,q}^n$. -/
noncomputable def grayDist [DecidableEq F] [NeZero e] (α : Fin e → F)
    (hα : Function.Injective α) (hroots : ∀ i : Fin e, α i ^ e = 1)
    (M : Matrix (Fin e) (Fin e) F) {n : ℕ} (x y : Fin n → RingR F e) : ℕ :=
  grayWordWeight α hα hroots M (x - y)

/-- Minimum Gray distance $d_G(\mathcal{C})$ of a linear code $\mathcal{C}$ over $R_{e,q}$. -/
noncomputable def grayMinDist [DecidableEq F] [NeZero e] (α : Fin e → F)
    (hα : Function.Injective α) (hroots : ∀ i : Fin e, α i ^ e = 1)
    (M : Matrix (Fin e) (Fin e) F) {n : ℕ}
    (C : TauCeti.LinearCode (RingR F e) (Fin n)) : ℕ :=
  sInf {d : ℕ | ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧ grayDist α hα hroots M x y = d}

/-- Defining equation for `grayWeight`. -/
theorem grayWeight_def [DecidableEq F] [NeZero e] (α : Fin e → F)
    (hα : Function.Injective α) (hroots : ∀ i : Fin e, α i ^ e = 1)
    (M : Matrix (Fin e) (Fin e) F) (r : RingR F e) :
    grayWeight α hα hroots M r = hammingNorm (grayMapSingle α hα hroots M r) := rfl

/-- `grayWeight` of `0` is `0`. -/
@[simp]
theorem grayWeight_zero [DecidableEq F] [NeZero e] (α : Fin e → F)
    (hα : Function.Injective α) (hroots : ∀ i : Fin e, α i ^ e = 1)
    (M : Matrix (Fin e) (Fin e) F) :
    grayWeight α hα hroots M 0 = 0 := by
  rw [grayWeight_def, map_zero, hammingNorm_zero]

/-- Defining equation for `grayWordWeight`. -/
theorem grayWordWeight_def [DecidableEq F] [NeZero e] (α : Fin e → F)
    (hα : Function.Injective α) (hroots : ∀ i : Fin e, α i ^ e = 1)
    (M : Matrix (Fin e) (Fin e) F) {n : ℕ} (v : Fin n → RingR F e) :
    grayWordWeight α hα hroots M v = ∑ i : Fin n, grayWeight α hα hroots M (v i) := rfl

/-- Defining equation for `grayDist`. -/
theorem grayDist_def [DecidableEq F] [NeZero e] (α : Fin e → F)
    (hα : Function.Injective α) (hroots : ∀ i : Fin e, α i ^ e = 1)
    (M : Matrix (Fin e) (Fin e) F) {n : ℕ} (x y : Fin n → RingR F e) :
    grayDist α hα hroots M x y = grayWordWeight α hα hroots M (x - y) := rfl

/-- Defining equation for `grayMinDist`. -/
theorem grayMinDist_def [DecidableEq F] [NeZero e] (α : Fin e → F)
    (hα : Function.Injective α) (hroots : ∀ i : Fin e, α i ^ e = 1)
    (M : Matrix (Fin e) (Fin e) F) {n : ℕ}
    (C : TauCeti.LinearCode (RingR F e) (Fin n)) :
    grayMinDist α hα hroots M C =
      sInf {d : ℕ | ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧ grayDist α hα hroots M x y = d} := rfl

private lemma hammingNorm_eq_sum_ite {ι R : Type*} [Fintype ι] [DecidableEq R] [Zero R]
    (v : ι → R) : hammingNorm v = ∑ i : ι, if v i ≠ 0 then 1 else 0 := by
  change (Finset.univ.filter (fun i ↦ v i ≠ 0)).card = _
  rw [Finset.card_filter]

/-- `grayMap` preserves Hamming/Gray weight: $w_H(\varphi(v)) = w_G(v)$. -/
theorem hammingNorm_grayMap [DecidableEq F] [NeZero e] (α : Fin e → F)
    (hα : Function.Injective α) (hroots : ∀ i : Fin e, α i ^ e = 1)
    (M : Matrix (Fin e) (Fin e) F) (n : ℕ) (v : Fin n → RingR F e) :
    hammingNorm (grayMap α hα hroots M n v) = grayWordWeight α hα hroots M v := by
  have hcomp : hammingNorm (grayMap α hα hroots M n v) =
      hammingNorm (fun ij : Fin n × Fin e ↦ grayMapSingle α hα hroots M (v ij.1) ij.2) := by
    rw [← Equiv.hammingNorm_comp (grayIndexEquiv e n)]
    refine congrArg hammingNorm (funext fun ⟨i, j⟩ ↦ ?_)
    exact grayMap_apply_grayIndexEquiv α hα hroots M n v i j
  rw [hcomp, hammingNorm_eq_sum_ite, Fintype.sum_prod_type, grayWordWeight_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [grayWeight_def, hammingNorm_eq_sum_ite]

/-- Symmetry of Gray distance: $d_G(x, y) = d_G(y, x)$. -/
theorem grayDist_comm [DecidableEq F] [NeZero e] (α : Fin e → F)
    (hα : Function.Injective α) (hroots : ∀ i : Fin e, α i ^ e = 1)
    (M : Matrix (Fin e) (Fin e) F) {n : ℕ} (x y : Fin n → RingR F e) :
    grayDist α hα hroots M x y = grayDist α hα hroots M y x := by
  rw [grayDist_def, grayDist_def, grayWordWeight_def, grayWordWeight_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [grayWeight_def, grayWeight_def, Pi.sub_apply, Pi.sub_apply, ← neg_sub (y i) (x i),
    map_neg, ← hammingDist_zero_right, ← hammingDist_zero_right]
  change (Finset.univ.filter (fun j ↦ -grayMapSingle α hα hroots M (y i - x i) j ≠ 0)).card =
    (Finset.univ.filter (fun j ↦ grayMapSingle α hα hroots M (y i - x i) j ≠ 0)).card
  simp only [ne_eq, neg_eq_zero]

/-- **Lemma 2 (`main.tex:226-228`)**: the Gray map $\varphi : R_{e,q}^n \to \mathbb{F}_q^{en}$ is
$\mathbb{F}_q$-linear and isometric from $(R_{e,q}^n, d_G)$ to $(\mathbb{F}_q^{en}, d_H)$, and when
$M$ is invertible it preserves the minimum distance of every linear code:
$d_H(\varphi(\mathcal{C})) = d_G(\mathcal{C})$. -/
theorem lemma_2_grayMap_isometry [DecidableEq F] [NeZero e] (α : Fin e → F)
    (hα : Function.Injective α) (hroots : ∀ i : Fin e, α i ^ e = 1)
    (M : Matrix (Fin e) (Fin e) F) (n : ℕ) :
    (∀ u v : Fin n → RingR F e,
      hammingDist (grayMap α hα hroots M n u) (grayMap α hα hroots M n v) =
        grayDist α hα hroots M u v) ∧
    (IsUnit M → ∀ C : TauCeti.LinearCode (RingR F e) (Fin n),
      (grayImage α hα hroots M C : Set (Fin (e * n) → F)).hammingMinDist =
        grayMinDist α hα hroots M C) := by
  have hdist : ∀ u v : Fin n → RingR F e,
      hammingDist (grayMap α hα hroots M n u) (grayMap α hα hroots M n v) =
        grayDist α hα hroots M u v := fun u v ↦ by
    rw [hammingDist_comm, hammingDist_eq_hammingNorm, neg_add_eq_sub, ← map_sub,
      hammingNorm_grayMap, grayDist]
  refine ⟨hdist, fun hM C ↦ ?_⟩
  rw [Set.hammingMinDist_def, grayMinDist]
  congr 1
  ext d
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, hxy, hd⟩
    refine ⟨x, hx, y, hy, fun h ↦ hxy (congrArg _ h), ?_⟩
    rw [← hd, hdist]
  · rintro ⟨x, hx, y, hy, hxy, hd⟩
    refine ⟨grayMap α hα hroots M n x, ⟨x, hx, rfl⟩,
      grayMap α hα hroots M n y, ⟨y, hy, rfl⟩,
      (grayMap_bijective α hα hroots hM n).injective.ne hxy, ?_⟩
    rw [← hd, hdist]

end GrayMapDef

/-! ### Component codes $\mathcal{C}_i$, direct-sum decomposition, and generator matrices -/

section ComponentDecomposition

variable {F : Type*} [Field F] {e : ℕ}

/-- The $i$-th $\mathbb{F}_q$-linear component code $\mathcal{C}_i$ (`main.tex:218-219`) of a
linear code $\mathcal{C}$ over $R_{e,q}$. -/
def componentCode (α : Fin e → F) {n : ℕ}
    (C : TauCeti.LinearCode (RingR F e) (Fin n)) (i : Fin e) : TauCeti.LinearCode F (Fin n) where
  carrier := {s : Fin n → F |
    (fun j ↦ algebraMap F (RingR F e) (s j) * crtIdempotent α i) ∈ C}
  zero_mem' := by
    rw [Set.mem_ofPred_eq]
    have h0 : (fun j : Fin n ↦ algebraMap F (RingR F e) ((0 : Fin n → F) j) *
        crtIdempotent α i) = 0 := by
      ext j
      simp
    rw [h0]
    exact C.zero_mem
  add_mem' {x y} hx hy := by
    rw [Set.mem_ofPred_eq] at hx hy ⊢
    have hadd : (fun j ↦ algebraMap F (RingR F e) ((x + y) j) * crtIdempotent α i) =
        (fun j ↦ algebraMap F (RingR F e) (x j) * crtIdempotent α i) +
        (fun j ↦ algebraMap F (RingR F e) (y j) * crtIdempotent α i) := by
      ext j
      simp [add_mul]
    rw [hadd]
    exact C.add_mem hx hy
  smul_mem' a {x} hx := by
    rw [Set.mem_ofPred_eq] at hx ⊢
    have hsmul : (fun j ↦ algebraMap F (RingR F e) ((a • x) j) * crtIdempotent α i) =
        algebraMap F (RingR F e) a •
          (fun j ↦ algebraMap F (RingR F e) (x j) * crtIdempotent α i) := by
      ext j
      simp [mul_assoc]
    rw [hsmul]
    exact C.smul_mem _ hx

/-- Membership in `componentCode` via idempotent scaling $\mu_i s \in \mathcal{C}$. -/
@[simp]
theorem mem_componentCode (α : Fin e → F) {n : ℕ}
    (C : TauCeti.LinearCode (RingR F e) (Fin n)) (i : Fin e) (s : Fin n → F) :
    s ∈ componentCode α C i ↔
      (fun j ↦ algebraMap F (RingR F e) (s j) * crtIdempotent α i) ∈ C :=
  Iff.rfl

/-- Equivalent CRT-projection characterization of `componentCode` (`main.tex:219`). -/
theorem mem_componentCode_iff_exists [NeZero e] (α : Fin e → F) (hα : Function.Injective α)
    (hroots : ∀ i : Fin e, α i ^ e = 1) {n : ℕ}
    (C : TauCeti.LinearCode (RingR F e) (Fin n)) (i : Fin e) (s : Fin n → F) :
    s ∈ componentCode α C i ↔
      ∃ f : Fin e → Fin n → F, f i = s ∧
        (fun j ↦ ∑ k : Fin e, algebraMap F (RingR F e) (f k j) * crtIdempotent α k) ∈ C := by
  classical
  constructor
  · intro hs
    refine ⟨fun k ↦ if k = i then s else 0, by simp, ?_⟩
    have heq : (fun j ↦ ∑ k : Fin e, algebraMap F (RingR F e) ((if k = i then s else 0) j) *
        crtIdempotent α k) =
        (fun j ↦ algebraMap F (RingR F e) (s j) * crtIdempotent α i) := by
      ext j
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hki
        simp [hki]
      · exact fun hi ↦ absurd (Finset.mem_univ i) hi
    rw [heq]
    exact (mem_componentCode α C i s).mp hs
  · rintro ⟨f, rfl, hf⟩
    rw [mem_componentCode]
    have hsmul : (fun j ↦ algebraMap F (RingR F e) (f i j) * crtIdempotent α i) =
        crtIdempotent α i •
          (fun j ↦ ∑ k : Fin e, algebraMap F (RingR F e) (f k j) * crtIdempotent α k) := by
      ext j
      rw [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_eq_single i]
      · rw [mul_left_comm, crtIdempotent_mul_self α hα hroots i]
      · intro k _ hki
        rw [mul_left_comm, crtIdempotent_mul_ne α hα hroots hki.symm, mul_zero]
      · exact fun hi ↦ absurd (Finset.mem_univ i) hi
    rw [hsmul]
    exact C.smul_mem _ hf

/-- Direct-sum code $\bigoplus_{i=1}^e \mu_i A_i \subseteq R_{e,q}^n$ constructed from component
linear codes $A_1, \dots, A_e$ over $\mathbb{F}_q$. -/
def directSumRingCode [NeZero e] (α : Fin e → F) (hα : Function.Injective α)
    (hroots : ∀ i : Fin e, α i ^ e = 1) {n : ℕ}
    (comp : Fin e → TauCeti.LinearCode F (Fin n)) :
    TauCeti.LinearCode (RingR F e) (Fin n) where
  carrier := {v : Fin n → RingR F e |
    ∀ i : Fin e, (fun j ↦ ringRCrtEquiv α hα hroots (v j) i) ∈ comp i}
  zero_mem' i := by
    simp only [Pi.zero_apply, map_zero]
    exact (comp i).zero_mem
  add_mem' {u v} hu hv i := by
    simp only [Pi.add_apply, map_add]
    exact (comp i).add_mem (hu i) (hv i)
  smul_mem' r {v} hv i := by
    simp only [Pi.smul_apply, smul_eq_mul, map_mul]
    exact (comp i).smul_mem (ringRCrtEquiv α hα hroots r i) (hv i)

/-- Membership in `directSumRingCode` via CRT coordinates. -/
@[simp]
theorem mem_directSumRingCode [NeZero e] (α : Fin e → F) (hα : Function.Injective α)
    (hroots : ∀ i : Fin e, α i ^ e = 1) {n : ℕ}
    (comp : Fin e → TauCeti.LinearCode F (Fin n)) (v : Fin n → RingR F e) :
    v ∈ directSumRingCode α hα hroots comp ↔
      ∀ i : Fin e, (fun j ↦ ringRCrtEquiv α hα hroots (v j) i) ∈ comp i :=
  Iff.rfl

/-- Explicit sum characterization of `directSumRingCode`:
$v \in \bigoplus_{i=1}^e \mu_i A_i \iff \exists a_i \in A_i,\; v = \sum_{i=1}^e \mu_i a_i$. -/
theorem mem_directSumRingCode_iff_exists [NeZero e] (α : Fin e → F) (hα : Function.Injective α)
    (hroots : ∀ i : Fin e, α i ^ e = 1) {n : ℕ}
    (comp : Fin e → TauCeti.LinearCode F (Fin n)) (v : Fin n → RingR F e) :
    v ∈ directSumRingCode α hα hroots comp ↔
      ∃ a : Fin e → Fin n → F, (∀ i, a i ∈ comp i) ∧
        v = fun j ↦ ∑ i : Fin e, algebraMap F (RingR F e) (a i j) * crtIdempotent α i := by
  rw [mem_directSumRingCode]
  constructor
  · intro hv
    refine ⟨fun i j ↦ ringRCrtEquiv α hα hroots (v j) i, hv, funext fun j ↦ ?_⟩
    have hs := (ringRCrtEquiv α hα hroots).symm_apply_apply (v j)
    rw [ringRCrtEquiv_symm_apply] at hs
    exact hs.symm
  · rintro ⟨a, ha, rfl⟩ i
    have heq : (fun j ↦ ringRCrtEquiv α hα hroots
        (∑ k : Fin e, algebraMap F (RingR F e) (a k j) * crtIdempotent α k) i) = a i := by
      ext j
      rw [map_sum, Finset.sum_apply, Finset.sum_eq_single i]
      · simp
      · intro k _ hki
        simp [hki]
      · exact fun hi ↦ absurd (Finset.mem_univ i) hi
    rw [heq]
    exact ha i

/-- Every linear code $\mathcal{C}$ over $R_{e,q}$ decomposes as
$\mathcal{C} = \bigoplus_{i=1}^e \mu_i \mathcal{C}_i$ (`main.tex:219`). -/
@[simp]
theorem directSumRingCode_componentCode [NeZero e] (α : Fin e → F) (hα : Function.Injective α)
    (hroots : ∀ i : Fin e, α i ^ e = 1) {n : ℕ}
    (C : TauCeti.LinearCode (RingR F e) (Fin n)) :
    directSumRingCode α hα hroots (componentCode α C) = C := by
  ext v
  rw [mem_directSumRingCode_iff_exists]
  constructor
  · rintro ⟨a, ha, rfl⟩
    have hsum : (fun j ↦ ∑ i : Fin e, algebraMap F (RingR F e) (a i j) * crtIdempotent α i) =
        ∑ i : Fin e, (fun j ↦ algebraMap F (RingR F e) (a i j) * crtIdempotent α i) := by
      ext j
      simp
    rw [hsum]
    exact C.sum_mem fun i _ ↦ (mem_componentCode α C i (a i)).mp (ha i)
  · intro hv
    refine ⟨fun i j ↦ ringRCrtEquiv α hα hroots (v j) i, fun i ↦ ?_, funext fun j ↦ ?_⟩
    · rw [mem_componentCode]
      have hsmul : (fun j ↦ algebraMap F (RingR F e) (ringRCrtEquiv α hα hroots (v j) i) *
          crtIdempotent α i) = crtIdempotent α i • v := by
        ext j
        rw [Pi.smul_apply, smul_eq_mul]
        have hs := (ringRCrtEquiv α hα hroots).symm_apply_apply (v j)
        rw [ringRCrtEquiv_symm_apply] at hs
        nth_rw 2 [← hs]
        rw [Finset.mul_sum, Finset.sum_eq_single i]
        · rw [mul_left_comm, crtIdempotent_mul_self α hα hroots i]
        · intro k _ hki
          rw [mul_left_comm, crtIdempotent_mul_ne α hα hroots hki.symm, mul_zero]
        · exact fun hi ↦ absurd (Finset.mem_univ i) hi
      rw [hsmul]
      exact C.smul_mem _ hv
    · have hs := (ringRCrtEquiv α hα hroots).symm_apply_apply (v j)
      rw [ringRCrtEquiv_symm_apply] at hs
      exact hs.symm

/-- Recovering the $i$-th component code from $\bigoplus_{j=1}^e \mu_j A_j$. -/
@[simp]
theorem componentCode_directSumRingCode [NeZero e] (α : Fin e → F) (hα : Function.Injective α)
    (hroots : ∀ i : Fin e, α i ^ e = 1) {n : ℕ}
    (comp : Fin e → TauCeti.LinearCode F (Fin n)) (i : Fin e) :
    componentCode α (directSumRingCode α hα hroots comp) i = comp i := by
  ext s
  rw [mem_componentCode, mem_directSumRingCode]
  constructor
  · intro h
    have hi := h i
    have heq : (fun j ↦ ringRCrtEquiv α hα hroots
        (algebraMap F (RingR F e) (s j) * crtIdempotent α i) i) = s := by
      ext j
      simp
    rwa [heq] at hi
  · intro hs k
    by_cases hki : i = k
    · subst hki
      have heq : (fun j ↦ ringRCrtEquiv α hα hroots
          (algebraMap F (RingR F e) (s j) * crtIdempotent α i) i) = s := by
        ext j
        simp
      rwa [heq]
    · have heq : (fun j ↦ ringRCrtEquiv α hα hroots
          (algebraMap F (RingR F e) (s j) * crtIdempotent α i) k) = 0 := by
        ext j
        simp [hki]
      rw [heq]
      exact (comp k).zero_mem

/-- $\mathbb{F}_q$-linear equivalence between a linear code $\mathcal{C}$ over $R_{e,q}$ and
the Cartesian product $\prod_{i=1}^e \mathcal{C}_i$ of its component codes. -/
noncomputable def codeComponentEquiv [NeZero e] (α : Fin e → F) (hα : Function.Injective α)
    (hroots : ∀ i : Fin e, α i ^ e = 1) {n : ℕ}
    (C : TauCeti.LinearCode (RingR F e) (Fin n)) :
    C ≃ₗ[F] (Π i : Fin e, componentCode α C i) where
  toFun c i :=
    ⟨fun j ↦ ringRCrtEquiv α hα hroots (c.1 j) i, by
      have hc : c.1 ∈ directSumRingCode α hα hroots (componentCode α C) := by
        rw [directSumRingCode_componentCode]
        exact c.2
      exact (mem_directSumRingCode α hα hroots (componentCode α C) c.1).mp hc i⟩
  invFun s :=
    ⟨fun j ↦ ∑ i : Fin e, algebraMap F (RingR F e) ((s i).1 j) * crtIdempotent α i, by
      have hsum : (fun j ↦ ∑ i : Fin e, algebraMap F (RingR F e) ((s i).1 j) *
          crtIdempotent α i) =
          ∑ i : Fin e, (fun j ↦ algebraMap F (RingR F e) ((s i).1 j) * crtIdempotent α i) := by
        ext j
        simp
      rw [hsum]
      exact C.sum_mem fun i _ ↦ (mem_componentCode α C i (s i).1).mp (s i).2⟩
  left_inv c := by
    ext j
    have hs := (ringRCrtEquiv α hα hroots).symm_apply_apply (c.1 j)
    rw [ringRCrtEquiv_symm_apply] at hs
    exact hs
  right_inv s := by
    ext i j
    simp only [map_sum, Finset.sum_apply]
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hki
      simp [hki]
    · exact fun hi ↦ absurd (Finset.mem_univ i) hi
  map_add' c₁ c₂ := by
    ext i j
    simp
  map_smul' a c := by
    ext i j
    simp [Algebra.smul_def]

/-- Cardinality formula $|\mathcal{C}| = \prod_{i=1}^e |\mathcal{C}_i|$ (`main.tex:219`). -/
theorem card_eq_prod_card_componentCode [NeZero e] (α : Fin e → F)
    (hα : Function.Injective α) (hroots : ∀ i : Fin e, α i ^ e = 1) {n : ℕ}
    (C : TauCeti.LinearCode (RingR F e) (Fin n)) :
    Nat.card C = ∏ i : Fin e, Nat.card (componentCode α C i) := by
  rw [Nat.card_congr (codeComponentEquiv α hα hroots C).toEquiv, Nat.card_pi]

/-- Stacked generator matrix $\begin{pmatrix} \varphi(\mu_1 M_1) \\ \vdots \\ \varphi(\mu_e M_e)
\end{pmatrix}$ (`main.tex:220-225`) constructed from generator matrices $M_i$ of $\mathcal{C}_i$. -/
noncomputable def grayGeneratorMatrix [NeZero e] (α : Fin e → F) (hα : Function.Injective α)
    (hroots : ∀ i : Fin e, α i ^ e = 1) (M : Matrix (Fin e) (Fin e) F) {n : ℕ}
    {κ : Fin e → Type*} (G : ∀ i : Fin e, Matrix (κ i) (Fin n) F) :
    Matrix ((i : Fin e) × κ i) (Fin (e * n)) F :=
  Matrix.of fun ⟨i, r⟩ ↦
    grayMap α hα hroots M n (fun j ↦ algebraMap F (RingR F e) (G i r j) * crtIdempotent α i)

/-- The stacked matrix `grayGeneratorMatrix` generates $\varphi(\mathcal{C})$ (`main.tex:220-225`),
and when $M$ is invertible and each $M_i$ has linearly independent rows, its rows are linearly
independent over $\mathbb{F}_q$. -/
theorem grayGeneratorMatrix_isGeneratorMatrix [NeZero e] (α : Fin e → F)
    (hα : Function.Injective α) (hroots : ∀ i : Fin e, α i ^ e = 1)
    (M : Matrix (Fin e) (Fin e) F) {n : ℕ} {κ : Fin e → Type*} [∀ i, Fintype (κ i)]
    (C : TauCeti.LinearCode (RingR F e) (Fin n))
    (G : ∀ i : Fin e, Matrix (κ i) (Fin n) F)
    (hG : ∀ i : Fin e, (componentCode α C i).IsGeneratorMatrix (G i)) :
    (grayImage α hα hroots M C).IsGeneratorMatrix (grayGeneratorMatrix α hα hroots M G) ∧
      (IsUnit M → (∀ i : Fin e, LinearIndependent F (G i).row) →
        LinearIndependent F (grayGeneratorMatrix α hα hroots M G).row) := by
  simp_rw [TauCeti.LinearCode.isGeneratorMatrix_def] at hG ⊢
  have hgen : (grayGeneratorMatrix α hα hroots M G).generatedBy = grayImage α hα hroots M C := by
    ext w
    rw [Matrix.mem_generatedBy_iff, mem_grayImage]
    constructor
    · rintro ⟨c, rfl⟩
      refine ⟨∑ i : Fin e, fun j ↦
          algebraMap F (RingR F e) (∑ r : κ i, c ⟨i, r⟩ * G i r j) * crtIdempotent α i, ?_, ?_⟩
      · refine Submodule.sum_mem _ fun i _ ↦ ?_
        have hmem_comp : (fun j ↦ ∑ r : κ i, c ⟨i, r⟩ * G i r j) ∈
            componentCode α C i := by
          rw [← hG i, Matrix.mem_generatedBy_iff]
          refine ⟨fun r ↦ c ⟨i, r⟩, funext fun j ↦ ?_⟩
          simp [Matrix.vecMul, dotProduct]
        exact (mem_componentCode α C i _).mp hmem_comp
      · ext k
        rw [map_sum, Finset.sum_apply, Matrix.vecMul_apply, dotProduct,
          ← Finset.univ_sigma_univ, Finset.sum_sigma]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hrow : (fun j ↦ algebraMap F (RingR F e) (∑ r : κ i, c ⟨i, r⟩ * G i r j) *
            crtIdempotent α i) =
            ∑ r : κ i, c ⟨i, r⟩ •
              (fun j ↦ algebraMap F (RingR F e) (G i r j) * crtIdempotent α i) := by
          ext j
          rw [Finset.sum_apply, map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [Pi.smul_apply, Algebra.smul_def, map_mul, mul_assoc]
        rw [hrow, map_sum, Finset.sum_apply]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [map_smul, Pi.smul_apply, smul_eq_mul]
        rfl
    · rintro ⟨v, hv, rfl⟩
      have hv' : v ∈ directSumRingCode α hα hroots (componentCode α C) := by
        rw [directSumRingCode_componentCode]
        exact hv
      rw [mem_directSumRingCode_iff_exists] at hv'
      obtain ⟨a, ha, rfl⟩ := hv'
      have hex : ∀ i : Fin e, ∃ c : κ i → F, c ᵥ* G i = a i := fun i ↦
        Matrix.mem_generatedBy_iff.mp (hG i ▸ ha i)
      choose c hc using hex
      refine ⟨fun ⟨i, r⟩ ↦ c i r, ?_⟩
      ext k
      rw [Matrix.vecMul_apply, dotProduct, ← Finset.univ_sigma_univ, Finset.sum_sigma]
      have hsum : (fun j ↦ ∑ i : Fin e, algebraMap F (RingR F e) (a i j) * crtIdempotent α i) =
          ∑ i : Fin e, fun j ↦ algebraMap F (RingR F e) (a i j) * crtIdempotent α i := by
        ext j; simp
      rw [hsum, map_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hrow : (fun j ↦ algebraMap F (RingR F e) (a i j) * crtIdempotent α i) =
          ∑ r : κ i, c i r •
            (fun j ↦ algebraMap F (RingR F e) (G i r j) * crtIdempotent α i) := by
        ext j
        rw [← hc i, Matrix.vecMul_apply, dotProduct, Finset.sum_apply, map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Pi.smul_apply, Algebra.smul_def, map_mul, mul_assoc]
        rfl
      rw [hrow, map_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [map_smul, Pi.smul_apply, smul_eq_mul]
      rfl
  refine ⟨hgen, fun hM hli ↦ ?_⟩
  rw [Fintype.linearIndependent_iff]
  intro c hc ⟨i₀, r₀⟩
  have hzero : grayMap α hα hroots M n (∑ i : Fin e, fun j ↦
      algebraMap F (RingR F e) (((fun r ↦ c ⟨i, r⟩) ᵥ* G i) j) * crtIdempotent α i) = 0 := by
    rw [← hc]
    ext k
    rw [Finset.sum_apply, ← Finset.univ_sigma_univ, Finset.sum_sigma, map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hrow : (fun j ↦ algebraMap F (RingR F e) (((fun r ↦ c ⟨i, r⟩) ᵥ* G i) j) *
        crtIdempotent α i) =
        ∑ r : κ i, c ⟨i, r⟩ •
          (fun j ↦ algebraMap F (RingR F e) (G i r j) * crtIdempotent α i) := by
      ext j
      rw [Matrix.vecMul_apply, dotProduct, Finset.sum_apply, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Pi.smul_apply, Algebra.smul_def, map_mul, mul_assoc]
      rfl
    rw [hrow, map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Pi.smul_apply, map_smul, Pi.smul_apply, smul_eq_mul]
    rfl
  have hinj := (grayMap_bijective α hα hroots hM n).injective
  have hv0 : (∑ i : Fin e, fun j ↦
      algebraMap F (RingR F e) (((fun r ↦ c ⟨i, r⟩) ᵥ* G i) j) * crtIdempotent α i) = 0 :=
    hinj (hzero.trans (map_zero _).symm)
  have hci0 : (fun r ↦ c ⟨i₀, r⟩) ᵥ* G i₀ = 0 := by
    ext j
    have hj := congrArg (fun z ↦ ringRCrtEquiv α hα hroots z i₀) (congrFun hv0 j)
    rw [Finset.sum_apply, map_sum, Finset.sum_apply, Finset.sum_eq_single i₀] at hj
    · simpa using hj
    · intro k _ hki
      simp [hki]
    · exact fun hi ↦ absurd (Finset.mem_univ i₀) hi
  have hli0 := (Fintype.linearIndependent_iff.mp (hli i₀)) (fun r ↦ c ⟨i₀, r⟩) (by
    ext j
    simpa [Matrix.vecMul, dotProduct, mul_comm] using congrFun hci0 j)
  exact hli0 r₀

end ComponentDecomposition

/-! ### Theorem 1 (``) and Theorem 2 (``) -/

section GrayImageTheorems

variable {F : Type*} [Field F] {e : ℕ}

private lemma dotProduct_grayMapSingle_eq [NeZero e] (α : Fin e → F) (hα : Function.Injective α)
    (hroots : ∀ i : Fin e, α i ^ e = 1) {M : Matrix (Fin e) (Fin e) F} {γ : F}
    (hM : M * Mᵀ = γ • (1 : Matrix (Fin e) (Fin e) F)) (x y : RingR F e) :
    grayMapSingle α hα hroots M x ⬝ᵥ grayMapSingle α hα hroots M y =
      γ * ringRFrobeniusBilin α hα hroots x y := by
  rw [grayMapSingle_def, grayMapSingle_def, ringRFrobeniusBilin_apply]
  set u := ringRCrtEquiv α hα hroots x
  set v := ringRCrtEquiv α hα hroots y
  calc (u ᵥ* M) ⬝ᵥ (v ᵥ* M)
      = (u ᵥ* M) ⬝ᵥ (Mᵀ *ᵥ v) := by rw [Matrix.mulVec_transpose]
    _ = u ⬝ᵥ (M *ᵥ (Mᵀ *ᵥ v)) := by rw [← Matrix.dotProduct_mulVec]
    _ = u ⬝ᵥ ((M * Mᵀ) *ᵥ v) := by rw [Matrix.mulVec_mulVec]
    _ = u ⬝ᵥ ((γ • (1 : Matrix (Fin e) (Fin e) F)) *ᵥ v) := by rw [hM]
    _ = u ⬝ᵥ (γ • v) := by rw [Matrix.smul_mulVec, Matrix.one_mulVec]
    _ = γ * (u ⬝ᵥ v) := by rw [dotProduct_smul, smul_eq_mul]
    _ = γ * ∑ i : Fin e, u i * v i := rfl

/-- Fundamental dot-product identity for the Gray map (`main.tex:258`): when $M M^T = \gamma I_e$,
$\varphi(u) \cdot \varphi(v) = \gamma \sum_{i=1}^e (u \cdot v)_i$. -/
theorem dotProduct_grayMap_eq [NeZero e] (α : Fin e → F) (hα : Function.Injective α)
    (hroots : ∀ i : Fin e, α i ^ e = 1) {M : Matrix (Fin e) (Fin e) F} {γ : F}
    (hM : M * Mᵀ = γ • (1 : Matrix (Fin e) (Fin e) F)) {n : ℕ}
    (u v : Fin n → RingR F e) :
    grayMap α hα hroots M n u ⬝ᵥ grayMap α hα hroots M n v =
      γ * ∑ i : Fin e, ringRCrtEquiv α hα hroots (u ⬝ᵥ v) i := by
  have hcomp : grayMap α hα hroots M n u ⬝ᵥ grayMap α hα hroots M n v =
      (fun ij : Fin n × Fin e ↦ grayMapSingle α hα hroots M (u ij.1) ij.2) ⬝ᵥ
        (fun ij : Fin n × Fin e ↦ grayMapSingle α hα hroots M (v ij.1) ij.2) := by
    simp only [dotProduct]
    rw [← Equiv.sum_comp (grayIndexEquiv e n)]
    refine Finset.sum_congr rfl fun ⟨j, i⟩ _ ↦ ?_
    rw [grayMap_apply_grayIndexEquiv, grayMap_apply_grayIndexEquiv]
  rw [hcomp]
  simp only [dotProduct, Fintype.sum_prod_type]
  have hsum : (∑ j : Fin n, ∑ i : Fin e,
      grayMapSingle α hα hroots M (u j) i * grayMapSingle α hα hroots M (v j) i) =
      ∑ j : Fin n, γ * ringRFrobeniusBilin α hα hroots (u j) (v j) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact dotProduct_grayMapSingle_eq α hα hroots hM (u j) (v j)
  rw [hsum, ← Finset.mul_sum]
  congr 1
  simp only [ringRFrobeniusBilin_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_mul, Pi.mul_apply]

/-- **Theorem 1(1), repaired (``, `main.tex:235, 237`)**: if $\mathcal{C}$
is a linear code of length $n$ over $R_{e,q}$ with $|\mathcal{C}| = q^K$ and
$M \in GL_e(\mathbb{F}_q)$, then $\varphi(\mathcal{C})$ is an $[en, K, d_H]$ linear code over
$\mathbb{F}_q$ with $d_H = d_G$. In particular, if $|\mathcal{C}| = q^{ek}$, then
$\varphi(\mathcal{C})$ is an $[en, ek, d_H]$ linear code (correcting $k$ to $ek$ in the source). -/
theorem theorem_1_grayImage_parameters [Fintype F] [DecidableEq F] [NeZero e]
    (α : Fin e → F) (hα : Function.Injective α) (hroots : ∀ i : Fin e, α i ^ e = 1)
    {M : Matrix (Fin e) (Fin e) F} (hM : IsUnit M) {n : ℕ}
    (C : TauCeti.LinearCode (RingR F e) (Fin n)) :
    (Module.finrank F (grayImage α hα hroots M C) =
      ∑ i : Fin e, Module.finrank F (componentCode α C i)) ∧
    ((grayImage α hα hroots M C : Set (Fin (e * n) → F)).hammingMinDist =
      grayMinDist α hα hroots M C) ∧
    (∀ K : ℕ, Nat.card C = Fintype.card F ^ K →
      Module.finrank F (grayImage α hα hroots M C) = K) ∧
    (∀ k : ℕ, Nat.card C = Fintype.card F ^ (e * k) →
      Module.finrank F (grayImage α hα hroots M C) = e * k) := by
  have hinj : Function.Injective (grayMap α hα hroots M n) :=
    (grayMap_bijective α hα hroots hM n).injective
  have heq_img : (C.restrictScalars F) ≃ₗ[F] grayImage α hα hroots M C :=
    (LinearEquiv.ofEq _ _
      (by rw [LinearMap.range_comp, Submodule.range_subtype]; rfl)).trans
      (LinearEquiv.ofInjective
        ((grayMap α hα hroots M n).comp (C.restrictScalars F).subtype)
        (hinj.comp Subtype.val_injective)).symm |>.symm
  have heq_sub : C ≃ₗ[F] (C.restrictScalars F) :=
    { toFun := fun x ↦ ⟨x.1, x.2⟩
      invFun := fun x ↦ ⟨x.1, x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hfinrank_pi : Module.finrank F (grayImage α hα hroots M C) =
      ∑ i : Fin e, Module.finrank F (componentCode α C i) := by
    rw [← heq_img.finrank_eq, ← heq_sub.finrank_eq,
      (codeComponentEquiv α hα hroots C).finrank_eq, Module.finrank_pi_fintype]
  let _ : Module.Finite F (grayImage α hα hroots M C) :=
    Module.Finite.of_injective (grayImage α hα hroots M C).subtype Subtype.val_injective
  have hcard_eq : Nat.card C = Fintype.card F ^ Module.finrank F (grayImage α hα hroots M C) := by
    have h1 : Nat.card C = Nat.card (grayImage α hα hroots M C) :=
      Nat.card_congr (heq_sub.trans heq_img).toEquiv
    rw [h1, Module.natCard_eq_pow_finrank (K := F), Nat.card_eq_fintype_card]
  have hpow_inj : ∀ a b : ℕ, Fintype.card F ^ a = Fintype.card F ^ b → a = b :=
    fun a b hab ↦ Nat.pow_right_injective Fintype.one_lt_card hab
  refine ⟨hfinrank_pi, (lemma_2_grayMap_isometry α hα hroots M n).2 hM C,
    fun K hK ↦ hpow_inj _ _ (hcard_eq.symm.trans hK),
    fun k hk ↦ hpow_inj _ _ (hcard_eq.symm.trans hk)⟩

/-- **Theorem 1(2) (``, `main.tex:238`)**:
$\varphi(\mathcal{C}^\perp) = (\varphi(\mathcal{C}))^\perp$ whenever $M M^T = \gamma I_e$ with
$\gamma \in \mathbb{F}_q^\times$. -/
theorem euclideanDual_grayImage [NeZero e] (α : Fin e → F) (hα : Function.Injective α)
    (hroots : ∀ i : Fin e, α i ^ e = 1) {M : Matrix (Fin e) (Fin e) F} {γ : F}
    (hγ : γ ≠ 0) (hM : M * Mᵀ = γ • (1 : Matrix (Fin e) (Fin e) F)) {n : ℕ}
    (C : TauCeti.LinearCode (RingR F e) (Fin n)) :
    grayImage α hα hroots M C.euclideanDual = (grayImage α hα hroots M C).euclideanDual := by
  have hunit : IsUnit M := isUnit_of_mul_transpose_eq_smul hγ hM
  ext w
  rw [mem_grayImage, Submodule.mem_euclideanDual]
  constructor
  · rintro ⟨d, hd, rfl⟩ u hu
    rw [mem_grayImage] at hu
    obtain ⟨c, hc, rfl⟩ := hu
    rw [dotProduct_grayMap_eq α hα hroots hM]
    have hdot : c ⬝ᵥ d = 0 := Submodule.mem_euclideanDual.mp hd c hc
    simp [hdot]
  · intro hw
    obtain ⟨d, rfl⟩ := (grayMap_bijective α hα hroots hunit n).surjective w
    refine ⟨d, Submodule.mem_euclideanDual.mpr fun c hc ↦ ?_, rfl⟩
    apply (ringRCrtEquiv α hα hroots).injective
    ext i
    rw [map_zero, Pi.zero_apply]
    have hci : crtIdempotent α i • c ∈ C := C.smul_mem _ hc
    have hdot0 : grayMap α hα hroots M n (crtIdempotent α i • c) ⬝ᵥ
        grayMap α hα hroots M n d = 0 := hw _ ⟨crtIdempotent α i • c, hci, rfl⟩
    rw [dotProduct_grayMap_eq α hα hroots hM] at hdot0
    have hsum_eq : (∑ k : Fin e, ringRCrtEquiv α hα hroots ((crtIdempotent α i • c) ⬝ᵥ d) k) =
        ringRCrtEquiv α hα hroots (c ⬝ᵥ d) i := by
      rw [smul_dotProduct, smul_eq_mul, Finset.sum_eq_single i]
      · simp
      · intro k _ hki
        simp [hki.symm]
      · exact fun hi ↦ absurd (Finset.mem_univ i) hi
    rw [hsum_eq, mul_eq_zero] at hdot0
    exact hdot0.resolve_left hγ

/-- **Theorem 1(3) (``, `main.tex:239`)**: $\varphi(\mathcal{C})$ is
self-orthogonal over $\mathbb{F}_q$ if (and only if) $\mathcal{C}$ is self-orthogonal over
$R_{e,q}$. -/
theorem isSelfOrthogonal_grayImage [NeZero e] (α : Fin e → F) (hα : Function.Injective α)
    (hroots : ∀ i : Fin e, α i ^ e = 1) {M : Matrix (Fin e) (Fin e) F} {γ : F}
    (hγ : γ ≠ 0) (hM : M * Mᵀ = γ • (1 : Matrix (Fin e) (Fin e) F)) {n : ℕ}
    (C : TauCeti.LinearCode (RingR F e) (Fin n)) :
    (grayImage α hα hroots M C).IsSelfOrthogonal ↔ C.IsSelfOrthogonal := by
  have hunit : IsUnit M := isUnit_of_mul_transpose_eq_smul hγ hM
  rw [Submodule.isSelfOrthogonal_iff_le, Submodule.isSelfOrthogonal_iff_le,
    ← euclideanDual_grayImage α hα hroots hγ hM C]
  constructor
  · intro hle v hv
    have hv' : grayMap α hα hroots M n v ∈ grayImage α hα hroots M C.euclideanDual :=
      hle ⟨v, hv, rfl⟩
    obtain ⟨w, hw, hvw⟩ := (mem_grayImage α hα hroots M C.euclideanDual _).mp hv'
    exact ((grayMap_bijective α hα hroots hunit n).injective hvw) ▸ hw
  · rintro hle _ ⟨v, hv, rfl⟩
    exact ⟨v, hle hv, rfl⟩

/-- **Theorem 1(4) (``, `main.tex:240`)**: $\varphi(\mathcal{C})$ is
self-dual over $\mathbb{F}_q$ if and only if $\mathcal{C}$ is self-dual over $R_{e,q}$. -/
theorem isSelfDual_grayImage [NeZero e] (α : Fin e → F) (hα : Function.Injective α)
    (hroots : ∀ i : Fin e, α i ^ e = 1) {M : Matrix (Fin e) (Fin e) F} {γ : F}
    (hγ : γ ≠ 0) (hM : M * Mᵀ = γ • (1 : Matrix (Fin e) (Fin e) F)) {n : ℕ}
    (C : TauCeti.LinearCode (RingR F e) (Fin n)) :
    (grayImage α hα hroots M C).IsSelfDual ↔ C.IsSelfDual := by
  have hunit : IsUnit M := isUnit_of_mul_transpose_eq_smul hγ hM
  rw [Submodule.isSelfDual_iff, Submodule.isSelfDual_iff,
    ← euclideanDual_grayImage α hα hroots hγ hM C]
  constructor
  · intro heq
    ext v
    have hmem : grayMap α hα hroots M n v ∈ grayImage α hα hroots M C ↔
        grayMap α hα hroots M n v ∈ grayImage α hα hroots M C.euclideanDual := by rw [heq]
    simp only [mem_grayImage, (grayMap_bijective α hα hroots hunit n).injective.eq_iff,
      exists_eq_right] at hmem
    exact hmem
  · intro heq
    rw [← heq]

/-- **Theorem 1 (``, `main.tex:234-242`)**: combined Gray-image parameter,
dual, self-orthogonality, and self-duality theorem (with repaired dimension $ek$ when
$|\mathcal{C}| = q^{ek}$). -/
theorem theorem_1_grayImage [Fintype F] [DecidableEq F] [NeZero e]
    (α : Fin e → F) (hα : Function.Injective α) (hroots : ∀ i : Fin e, α i ^ e = 1)
    {M : Matrix (Fin e) (Fin e) F} {γ : F}
    (hγ : γ ≠ 0) (hM : M * Mᵀ = γ • (1 : Matrix (Fin e) (Fin e) F)) {n : ℕ}
    (C : TauCeti.LinearCode (RingR F e) (Fin n)) :
    ((grayImage α hα hroots M C : Set (Fin (e * n) → F)).hammingMinDist =
      grayMinDist α hα hroots M C ∧
      ∀ k : ℕ, Nat.card C = Fintype.card F ^ (e * k) →
        Module.finrank F (grayImage α hα hroots M C) = e * k) ∧
    (grayImage α hα hroots M C.euclideanDual = (grayImage α hα hroots M C).euclideanDual) ∧
    (C.IsSelfOrthogonal → (grayImage α hα hroots M C).IsSelfOrthogonal) ∧
    ((grayImage α hα hroots M C).IsSelfDual ↔ C.IsSelfDual) := by
  have hunit : IsUnit M := isUnit_of_mul_transpose_eq_smul hγ hM
  have hp := theorem_1_grayImage_parameters α hα hroots hunit C
  exact ⟨⟨hp.2.1, hp.2.2.2⟩,
    euclideanDual_grayImage α hα hroots hγ hM C,
    (isSelfOrthogonal_grayImage α hα hroots hγ hM C).mpr,
    isSelfDual_grayImage α hα hroots hγ hM C⟩

/-- Componentwise Euclidean dual identity:
$(\mathcal{C}^\perp)_i = (\mathcal{C}_i)^\perp$ for every $1 \le i \le e$. -/
@[simp]
theorem componentCode_euclideanDual [NeZero e] (α : Fin e → F) (hα : Function.Injective α)
    (hroots : ∀ i : Fin e, α i ^ e = 1) {n : ℕ}
    (C : TauCeti.LinearCode (RingR F e) (Fin n)) (i : Fin e) :
    componentCode α C.euclideanDual i = (componentCode α C i).euclideanDual := by
  ext r
  rw [mem_componentCode, Submodule.mem_euclideanDual, Submodule.mem_euclideanDual]
  constructor
  · intro hr a ha
    rw [mem_componentCode] at ha
    have hdot := hr _ ha
    have h1 := congrArg (fun z ↦ ringRCrtEquiv α hα hroots z i) hdot
    rw [map_zero, Pi.zero_apply] at h1
    have hsum : ringRCrtEquiv α hα hroots
        ((fun j ↦ algebraMap F (RingR F e) (a j) * crtIdempotent α i) ⬝ᵥ
          (fun j ↦ algebraMap F (RingR F e) (r j) * crtIdempotent α i)) i = a ⬝ᵥ r := by
      simp only [dotProduct, map_sum, Finset.sum_apply, map_mul, Pi.mul_apply,
        ringRCrtEquiv_algebraMap, ringRCrtEquiv_crtIdempotent, ↓reduceIte, mul_one]
    rwa [hsum] at h1
  · intro hr c hc
    have hci : (fun j ↦ ringRCrtEquiv α hα hroots (c j) i) ∈ componentCode α C i := by
      have hc' : c ∈ directSumRingCode α hα hroots (componentCode α C) := by
        rw [directSumRingCode_componentCode]
        exact hc
      exact (mem_directSumRingCode α hα hroots (componentCode α C) c).mp hc' i
    have hdot : (fun j ↦ ringRCrtEquiv α hα hroots (c j) i) ⬝ᵥ r = 0 := hr _ hci
    apply (ringRCrtEquiv α hα hroots).injective
    ext k
    rw [map_zero, Pi.zero_apply]
    simp only [dotProduct, map_sum, Finset.sum_apply, map_mul, Pi.mul_apply,
      ringRCrtEquiv_algebraMap, ringRCrtEquiv_crtIdempotent]
    split_ifs with h
    · subst h
      simpa [dotProduct] using hdot
    · simp

/-- **Theorem 2(1) (``, `main.tex:271`)**:
$\mathcal{C}^\perp = \bigoplus_{i=1}^e \mu_i \mathcal{C}_i^\perp$. -/
theorem euclideanDual_eq_directSumRingCode [NeZero e] (α : Fin e → F) (hα : Function.Injective α)
    (hroots : ∀ i : Fin e, α i ^ e = 1) {n : ℕ}
    (C : TauCeti.LinearCode (RingR F e) (Fin n)) :
    C.euclideanDual =
      directSumRingCode α hα hroots (fun i ↦ (componentCode α C i).euclideanDual) := by
  have hcomp : componentCode α C.euclideanDual = fun i ↦ (componentCode α C i).euclideanDual :=
    funext (componentCode_euclideanDual α hα hroots C)
  have h1 : directSumRingCode α hα hroots (componentCode α C.euclideanDual) =
      C.euclideanDual := directSumRingCode_componentCode α hα hroots C.euclideanDual
  rw [hcomp] at h1
  exact h1.symm

/-- Direct-sum form of Theorem 2(1):
$\left(\bigoplus_{i=1}^e \mu_i \mathcal{C}_i\right)^\perp =
\bigoplus_{i=1}^e \mu_i \mathcal{C}_i^\perp$. -/
theorem euclideanDual_directSumRingCode [NeZero e] (α : Fin e → F) (hα : Function.Injective α)
    (hroots : ∀ i : Fin e, α i ^ e = 1) {n : ℕ}
    (comp : Fin e → TauCeti.LinearCode F (Fin n)) :
    (directSumRingCode α hα hroots comp).euclideanDual =
      directSumRingCode α hα hroots (fun i ↦ (comp i).euclideanDual) := by
  rw [euclideanDual_eq_directSumRingCode α hα hroots]
  have hcomp : componentCode α (directSumRingCode α hα hroots comp) = comp :=
    funext (componentCode_directSumRingCode α hα hroots comp)
  rw [hcomp]

/-- **Theorem 2(2) (``, `main.tex:272`)**: $\mathcal{C}$ is self-dual over $R_{e,q}$
if and only if $\mathcal{C}_i$ is self-dual over $\mathbb{F}_q$ for all $1 \le i \le e$. -/
theorem isSelfDual_iff_forall_component [NeZero e] (α : Fin e → F) (hα : Function.Injective α)
    (hroots : ∀ i : Fin e, α i ^ e = 1) {n : ℕ}
    (C : TauCeti.LinearCode (RingR F e) (Fin n)) :
    C.IsSelfDual ↔ ∀ i : Fin e, (componentCode α C i).IsSelfDual := by
  simp only [Submodule.isSelfDual_iff]
  constructor
  · intro heq i
    have h1 := congrArg (componentCode α · i) heq
    rwa [componentCode_euclideanDual α hα hroots C] at h1
  · intro hcomp
    nth_rw 1 [← directSumRingCode_componentCode α hα hroots C]
    rw [euclideanDual_eq_directSumRingCode α hα hroots]
    refine congrArg (directSumRingCode α hα hroots) (funext fun i ↦ ?_)
    exact hcomp i

/-- **Theorem 2 (``, `main.tex:268-274`)**: combined Euclidean-dual and self-duality
decomposition for $\mathcal{C} = \bigoplus_{i=1}^e \mu_i \mathcal{C}_i$. -/
theorem theorem_2_dual_and_selfDual [NeZero e] (α : Fin e → F) (hα : Function.Injective α)
    (hroots : ∀ i : Fin e, α i ^ e = 1) {n : ℕ}
    (comp : Fin e → TauCeti.LinearCode F (Fin n)) :
    ((directSumRingCode α hα hroots comp).euclideanDual =
      directSumRingCode α hα hroots (fun i ↦ (comp i).euclideanDual)) ∧
    ((directSumRingCode α hα hroots comp).IsSelfDual ↔ ∀ i : Fin e, (comp i).IsSelfDual) := by
  refine ⟨euclideanDual_directSumRingCode α hα hroots comp, ?_⟩
  rw [isSelfDual_iff_forall_component α hα hroots]
  have hcomp : componentCode α (directSumRingCode α hα hroots comp) = comp :=
    funext (componentCode_directSumRingCode α hα hroots comp)
  rw [hcomp]

end GrayImageTheorems

end Papers.arxiv_2106_07962
