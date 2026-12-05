module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongwei Zhu, Minjia Shi, "The b-symbol
   weight hierarchy of the Kasami codes", arXiv:2112.04019 (v1),
   https://arxiv.org/abs/2112.04019, DOI: https://doi.org/10.1016/j.disc.2023.113774.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.Minpoly.Field
public import Papers.arxiv_2112_04019.Defs

/-!
# Kasami Codes: Section 3 Auxiliary Invariants and Binary Monic Root Counting

Defines the Section 3 auxiliary quantities $\Theta_j(u)$, $\Omega_j(u)$, $\Gamma_1(j)$,
$\Gamma_2(j)$, $\mathcal{T}_1(j; \alpha, \beta)$, $\mathcal{T}_2(j; \alpha, \beta)$,
$\mathcal{T}_3(j; \alpha, \beta)$, and the ratio sets $\mathcal{A}_1(j)$, $\mathcal{A}_2(j)$,
$\mathcal{A}_3(j)$, together with the monic constant-one binary polynomial `kasamiMonicPoly`,
primitive-element minimal polynomial degree (`natDegree_minpoly_of_isPrimitiveRoot`), and the
root-counting theorem (`card_filter_monic_const_one_aeval_eq_zero`) underlying Lemmas 10 and 13.

## Main declarations

* `Papers.arxiv_2112_04019.kasamiTheta`, `Papers.arxiv_2112_04019.kasamiOmega`,
  `Papers.arxiv_2112_04019.kasamiGamma1`, `Papers.arxiv_2112_04019.kasamiGamma2`,
  `Papers.arxiv_2112_04019.kasamiT1`, `Papers.arxiv_2112_04019.kasamiT2`,
  `Papers.arxiv_2112_04019.kasamiT3`, `Papers.arxiv_2112_04019.kasamiA1`,
  `Papers.arxiv_2112_04019.kasamiA2`, `Papers.arxiv_2112_04019.kasamiA3`.
* `Papers.arxiv_2112_04019.kasamiMonicPoly`,
  `Papers.arxiv_2112_04019.aeval_kasamiMonicPoly`,
  `Papers.arxiv_2112_04019.monic_and_natDegree_kasamiMonicPoly`,
  `Papers.arxiv_2112_04019.natDegree_minpoly_of_isPrimitiveRoot`,
  `Papers.arxiv_2112_04019.card_filter_monic_const_one_aeval_eq_zero`.

## Source correspondence

* `main.tex` (`arXiv:2112.04019v1`):
  * Section 3 (`main.tex:327-341, 450-454, 728-757, 1063-1066, 1151-1183, 1471-1474`):
    `kasamiTheta`, `kasamiOmega`, `kasamiGamma1`, `kasamiGamma2`, `kasamiT1`, `kasamiT2`,
    `kasamiT3`, `kasamiA1`, `kasamiA2`, `kasamiA3`, `kasamiMonicPoly`,
    `natDegree_minpoly_of_isPrimitiveRoot`, `card_filter_monic_const_one_aeval_eq_zero`.
-/

public section

namespace Papers.arxiv_2112_04019

open Finset Polynomial

/-! ### Section 3 invariant carriers (`Θ_j`, `Ω_j`, `Γ_1`, `Γ_2`, `T_1..T_3`, `A_1..A_3`) -/

section ThetaGamma2

variable {K : Type*} [Field K] [Algebra (ZMod 2) K]

/-- The element $\Theta_j(u) = 1 + \sum_{i=1}^{j-1} u_i \theta^i + \theta^j \in K$
(`main.tex:329`), indexed by `u : Fin (j - 1) → ZMod 2`. -/
def kasamiTheta (θ : K) (j : ℕ) (u : Fin (j - 1) → ZMod 2) : K :=
  1 + (∑ k : Fin (j - 1), algebraMap (ZMod 2) K (u k) * θ ^ ((k : ℕ) + 1)) + θ ^ j

/-- Definitional expansion of `kasamiTheta`. -/
theorem kasamiTheta_def (θ : K) (j : ℕ) (u : Fin (j - 1) → ZMod 2) :
    kasamiTheta θ j u =
      1 + (∑ k : Fin (j - 1), algebraMap (ZMod 2) K (u k) * θ ^ ((k : ℕ) + 1)) + θ ^ j := by
  rfl

/-- At `j = 1`, $\Theta_1(u) = 1 + \theta$ (`main.tex:331`). -/
@[simp]
theorem kasamiTheta_one (θ : K) (u : Fin (1 - 1) → ZMod 2) :
    kasamiTheta θ 1 u = 1 + θ := by
  simp [kasamiTheta_def]

/-- The zero locus $\Gamma_2(j) = \{u \in \mathbb{F}_2^{j-1} \mid \Theta_j(u) = 0\}$
(`main.tex:1153`). -/
def kasamiGamma2 [DecidableEq K] (θ : K) (j : ℕ) : Finset (Fin (j - 1) → ZMod 2) :=
  Finset.univ.filter fun u ↦ kasamiTheta θ j u = 0

/-- Definitional expansion of `kasamiGamma2`. -/
theorem kasamiGamma2_def [DecidableEq K] (θ : K) (j : ℕ) :
    kasamiGamma2 θ j = Finset.univ.filter fun u ↦ kasamiTheta θ j u = 0 := by
  rfl

/-- Membership characterization of `kasamiGamma2`. -/
@[simp, grind =]
theorem mem_kasamiGamma2_iff [DecidableEq K] {θ : K} {j : ℕ} {u : Fin (j - 1) → ZMod 2} :
    u ∈ kasamiGamma2 θ j ↔ kasamiTheta θ j u = 0 := by
  simp [kasamiGamma2_def]

end ThetaGamma2

section OmegaGamma1

variable (F : Type*) {K : Type*} [Field F] [Field K] [Algebra (ZMod 2) F] [Algebra F K]

/-- The element $\Omega_j(u) = 1 + \sum_{i=1}^{j-1} u_i \eta^i + \eta^j \in F$
(`main.tex:329`), indexed by `u : Fin (j - 1) → ZMod 2`. -/
noncomputable def kasamiOmega (θ : K) (j : ℕ) (u : Fin (j - 1) → ZMod 2) : F :=
  1 + (∑ k : Fin (j - 1), algebraMap (ZMod 2) F (u k) * (kasamiEta F θ) ^ ((k : ℕ) + 1)) +
    (kasamiEta F θ) ^ j

/-- Definitional expansion of `kasamiOmega`. -/
theorem kasamiOmega_def (θ : K) (j : ℕ) (u : Fin (j - 1) → ZMod 2) :
    kasamiOmega F θ j u =
      1 + (∑ k : Fin (j - 1), algebraMap (ZMod 2) F (u k) * (kasamiEta F θ) ^ ((k : ℕ) + 1)) +
        (kasamiEta F θ) ^ j := by
  rfl

/-- At `j = 1`, $\Omega_1(u) = 1 + \eta$ (`main.tex:331`). -/
@[simp]
theorem kasamiOmega_one (θ : K) (u : Fin (1 - 1) → ZMod 2) :
    kasamiOmega F θ 1 u = 1 + kasamiEta F θ := by
  simp [kasamiOmega_def]

/-- The zero locus $\Gamma_1(j) = \{u \in \mathbb{F}_2^{j-1} \mid \Omega_j(u) = 0\}$
(`main.tex:730`). -/
noncomputable def kasamiGamma1 [DecidableEq F] (θ : K) (j : ℕ) : Finset (Fin (j - 1) → ZMod 2) :=
  Finset.univ.filter fun u ↦ kasamiOmega F θ j u = 0

/-- Definitional expansion of `kasamiGamma1`. -/
theorem kasamiGamma1_def [DecidableEq F] (θ : K) (j : ℕ) :
    kasamiGamma1 F θ j = Finset.univ.filter fun u ↦ kasamiOmega F θ j u = 0 := by
  rfl

/-- Membership characterization of `kasamiGamma1`. -/
@[simp, grind =]
theorem mem_kasamiGamma1_iff [DecidableEq F] {θ : K} {j : ℕ} {u : Fin (j - 1) → ZMod 2} :
    u ∈ kasamiGamma1 F θ j ↔ kasamiOmega F θ j u = 0 := by
  simp [kasamiGamma1_def]

end OmegaGamma1

section Section3Sets

variable (F : Type*) {K : Type*} [Field F] [Field K] [Algebra (ZMod 2) F] [Algebra (ZMod 2) K]
  [Algebra F K]

/-- The set $\mathcal{T}_1(j; \alpha, \beta)$ (`main.tex:336-340`). -/
noncomputable def kasamiT1 (θ : K) (j : ℕ) (α : K) (β : F) :
    Finset (Fin (j - 1) → ZMod 2) :=
  Finset.univ.filter fun u ↦
    Algebra.trace (ZMod 2) F
      ((Algebra.norm F α / β) * (Algebra.norm F (kasamiTheta θ j u) / kasamiOmega F θ j u)) = 1

/-- Definitional expansion of `kasamiT1`. -/
theorem kasamiT1_def (θ : K) (j : ℕ) (α : K) (β : F) :
    kasamiT1 F θ j α β = Finset.univ.filter fun u ↦
      Algebra.trace (ZMod 2) F
        ((Algebra.norm F α / β) *
          (Algebra.norm F (kasamiTheta θ j u) / kasamiOmega F θ j u)) = 1 := by
  rfl

/-- Membership characterization of `kasamiT1`. -/
@[simp, grind =]
theorem mem_kasamiT1_iff {θ : K} {j : ℕ} {α : K} {β : F} {u : Fin (j - 1) → ZMod 2} :
    u ∈ kasamiT1 F θ j α β ↔
      Algebra.trace (ZMod 2) F
        ((Algebra.norm F α / β) *
          (Algebra.norm F (kasamiTheta θ j u) / kasamiOmega F θ j u)) = 1 := by
  simp [kasamiT1_def]

/-- The set $\mathcal{T}_2(j; \alpha, \beta)$ (`main.tex:753-756`). -/
noncomputable def kasamiT2 [DecidableEq F] (θ : K) (j : ℕ) (α : K) (β : F) :
    Finset (Fin (j - 1) → ZMod 2) :=
  (Finset.univ \ kasamiGamma1 F θ j).filter fun u ↦
    Algebra.trace (ZMod 2) F
      ((Algebra.norm F α / β) * (Algebra.norm F (kasamiTheta θ j u) / kasamiOmega F θ j u)) = 1

/-- Definitional expansion of `kasamiT2`. -/
theorem kasamiT2_def [DecidableEq F] (θ : K) (j : ℕ) (α : K) (β : F) :
    kasamiT2 F θ j α β = (Finset.univ \ kasamiGamma1 F θ j).filter fun u ↦
      Algebra.trace (ZMod 2) F
        ((Algebra.norm F α / β) *
          (Algebra.norm F (kasamiTheta θ j u) / kasamiOmega F θ j u)) = 1 := by
  rfl

/-- Membership characterization of `kasamiT2`. -/
@[simp, grind =]
theorem mem_kasamiT2_iff [DecidableEq F] {θ : K} {j : ℕ} {α : K} {β : F}
    {u : Fin (j - 1) → ZMod 2} :
    u ∈ kasamiT2 F θ j α β ↔
      kasamiOmega F θ j u ≠ 0 ∧
        Algebra.trace (ZMod 2) F
          ((Algebra.norm F α / β) *
            (Algebra.norm F (kasamiTheta θ j u) / kasamiOmega F θ j u)) = 1 := by
  simp [kasamiT2_def]

/-- The set $\mathcal{T}_3(j; \alpha, \beta)$ (`main.tex:1179-1182`). -/
noncomputable def kasamiT3 [DecidableEq F] [DecidableEq K] (θ : K) (j : ℕ)
    (α : K) (β : F) : Finset (Fin (j - 1) → ZMod 2) :=
  (Finset.univ \ (kasamiGamma1 F θ j ∪ kasamiGamma2 θ j)).filter fun u ↦
    Algebra.trace (ZMod 2) F
      ((Algebra.norm F α / β) * (Algebra.norm F (kasamiTheta θ j u) / kasamiOmega F θ j u)) = 1

/-- Definitional expansion of `kasamiT3`. -/
theorem kasamiT3_def [DecidableEq F] [DecidableEq K] (θ : K) (j : ℕ) (α : K) (β : F) :
    kasamiT3 F θ j α β =
      (Finset.univ \ (kasamiGamma1 F θ j ∪ kasamiGamma2 θ j)).filter fun u ↦
        Algebra.trace (ZMod 2) F
          ((Algebra.norm F α / β) *
            (Algebra.norm F (kasamiTheta θ j u) / kasamiOmega F θ j u)) = 1 := by
  rfl

/-- Membership characterization of `kasamiT3`. -/
@[simp, grind =]
theorem mem_kasamiT3_iff [DecidableEq F] [DecidableEq K] {θ : K} {j : ℕ} {α : K}
    {β : F} {u : Fin (j - 1) → ZMod 2} :
    u ∈ kasamiT3 F θ j α β ↔
      kasamiOmega F θ j u ≠ 0 ∧ kasamiTheta θ j u ≠ 0 ∧
        Algebra.trace (ZMod 2) F
          ((Algebra.norm F α / β) *
            (Algebra.norm F (kasamiTheta θ j u) / kasamiOmega F θ j u)) = 1 := by
  simp [kasamiT3_def, not_or, and_assoc]

/-- The ratio set
$\mathcal{A}_1(j) = \{\Theta_j(u)^{q+1} / \Omega_j(u) \mid u \in \mathbb{F}_2^{j-1}\}$
(`main.tex:451-453`). -/
noncomputable def kasamiA1 [DecidableEq F] (θ : K) (j : ℕ) : Finset F :=
  Finset.univ.image fun u : Fin (j - 1) → ZMod 2 ↦
    Algebra.norm F (kasamiTheta θ j u) / kasamiOmega F θ j u

/-- Definitional expansion of `kasamiA1`. -/
theorem kasamiA1_def [DecidableEq F] (θ : K) (j : ℕ) :
    kasamiA1 F θ j = Finset.univ.image fun u : Fin (j - 1) → ZMod 2 ↦
      Algebra.norm F (kasamiTheta θ j u) / kasamiOmega F θ j u := by
  rfl

/-- The ratio set $\mathcal{A}_2(j) = \{\Theta_j(u)^{q+1} / \Omega_j(u) \mid
u \in \mathbb{F}_2^{j-1} \setminus \Gamma_1(j)\}$ (`main.tex:1064-1065`). -/
noncomputable def kasamiA2 [DecidableEq F] (θ : K) (j : ℕ) : Finset F :=
  (Finset.univ \ kasamiGamma1 F θ j).image fun u ↦
    Algebra.norm F (kasamiTheta θ j u) / kasamiOmega F θ j u

/-- Definitional expansion of `kasamiA2`. -/
theorem kasamiA2_def [DecidableEq F] (θ : K) (j : ℕ) :
    kasamiA2 F θ j = (Finset.univ \ kasamiGamma1 F θ j).image fun u ↦
      Algebra.norm F (kasamiTheta θ j u) / kasamiOmega F θ j u := by
  rfl

/-- The ratio set $\mathcal{A}_3(j) = \{\Theta_j(u)^{q+1} / \Omega_j(u) \mid
u \in \mathbb{F}_2^{j-1} \setminus (\Gamma_1(j) \cup \Gamma_2(j))\}$ (`main.tex:1472-1473`). -/
noncomputable def kasamiA3 [DecidableEq F] [DecidableEq K] (θ : K) (j : ℕ) : Finset F :=
  (Finset.univ \ (kasamiGamma1 F θ j ∪ kasamiGamma2 θ j)).image fun u ↦
    Algebra.norm F (kasamiTheta θ j u) / kasamiOmega F θ j u

/-- Definitional expansion of `kasamiA3`. -/
theorem kasamiA3_def [DecidableEq F] [DecidableEq K] (θ : K) (j : ℕ) :
    kasamiA3 F θ j = (Finset.univ \ (kasamiGamma1 F θ j ∪ kasamiGamma2 θ j)).image fun u ↦
      Algebra.norm F (kasamiTheta θ j u) / kasamiOmega F θ j u := by
  rfl

end Section3Sets

/-! ### Minimal polynomial degree and binary monic constant-one root counting -/

section MinpolyCounting

/-- Over a finite field `E` of cardinality `2 ^ d` (`1 ≤ d`), any primitive `(2 ^ d - 1)`-th root
of unity `γ : E` generates `E` over `ZMod 2` and has minimal polynomial of degree `d`. -/
theorem natDegree_minpoly_of_isPrimitiveRoot {E : Type*} [Field E] [Fintype E]
    [Algebra (ZMod 2) E] {d : ℕ} (hd : 1 ≤ d) (hE : Fintype.card E = 2 ^ d) {γ : E}
    (hγ : IsPrimitiveRoot γ (2 ^ d - 1)) :
    IsIntegral (ZMod 2) γ ∧ (minpoly (ZMod 2) γ).natDegree = d := by
  classical
  have hint : IsIntegral (ZMod 2) γ := Algebra.IsIntegral.isIntegral γ
  refine ⟨hint, ?_⟩
  have h2d : 2 ≤ 2 ^ d := by
    calc
      2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ d := Nat.pow_le_pow_right (by omega) hd
  have hγ0 : γ ≠ 0 := hγ.ne_zero (by omega)
  let L : IntermediateField (ZMod 2) E := IntermediateField.adjoin (ZMod 2) {γ}
  have hγL : γ ∈ L := IntermediateField.mem_adjoin_simple_self (ZMod 2) γ
  let g : Fin (2 ^ d - 1) → E := fun i ↦ γ ^ (i : ℕ)
  have hg_inj : Function.Injective g := fun i j hij ↦ Fin.ext (hγ.pow_inj i.2 j.2 hij)
  have h0_not : (0 : E) ∉ Finset.univ.image g := by
    rw [Finset.mem_image]
    rintro ⟨i, -, hi0⟩
    exact pow_ne_zero (i : ℕ) hγ0 hi0
  have hsub : insert (0 : E) (Finset.univ.image g) ⊆
      Finset.univ.filter (fun x : E ↦ x ∈ (L : Set E)) := by
    intro x hx
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ x, ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | hximg
    · exact L.zero_mem
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hximg
      dsimp only [g]
      exact pow_mem hγL (i : ℕ)
  have hcard_ins : (insert (0 : E) (Finset.univ.image g)).card = 2 ^ d := by
    rw [Finset.card_insert_of_notMem h0_not, Finset.card_image_of_injective _ hg_inj,
      Finset.card_univ, Fintype.card_fin]
    omega
  have hL_univ : Finset.univ.filter (fun x : E ↦ x ∈ (L : Set E)) = Finset.univ := by
    refine Finset.eq_univ_of_card _ (le_antisymm (Finset.card_le_univ _) ?_)
    rw [hE, ← hcard_ins]
    exact Finset.card_le_card hsub
  have hL_equiv : L ≃ₗ[ZMod 2] E :=
    { toFun := Subtype.val
      invFun := fun x ↦ ⟨x, by
        have hmem : x ∈ Finset.univ.filter (fun y : E ↦ y ∈ (L : Set E)) :=
          hL_univ.symm ▸ Finset.mem_univ x
        exact (Finset.mem_filter.mp hmem).2⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hfr := IntermediateField.adjoin.finrank hint
  change Module.finrank (ZMod 2) L = (minpoly (ZMod 2) γ).natDegree at hfr
  rw [← hfr, hL_equiv.finrank_eq, finrank_zmod_two_eq hE]

/-- The monic binary polynomial $1 + \sum_{k=0}^{j-2} u_k X^{k+1} + X^j \in \mathbb{F}_2[X]$ whose
specializations at $\theta$ and $\eta$ yield $\Theta_j(u)$ and $\Omega_j(u)$. -/
noncomputable def kasamiMonicPoly (j : ℕ) (u : Fin (j - 1) → ZMod 2) : Polynomial (ZMod 2) :=
  1 + (∑ k : Fin (j - 1), Polynomial.C (u k) * Polynomial.X ^ ((k : ℕ) + 1)) + Polynomial.X ^ j

/-- Definitional expansion of `kasamiMonicPoly`. -/
theorem kasamiMonicPoly_def (j : ℕ) (u : Fin (j - 1) → ZMod 2) :
    kasamiMonicPoly j u =
      1 + (∑ k : Fin (j - 1), Polynomial.C (u k) * Polynomial.X ^ ((k : ℕ) + 1)) +
        Polynomial.X ^ j := by
  rfl

/-- Evaluating `kasamiMonicPoly j u` at `γ` produces `1 + ∑ u_k γ^{k+1} + γ^j`. -/
theorem aeval_kasamiMonicPoly {E : Type*} [Field E] [Algebra (ZMod 2) E]
    (γ : E) (j : ℕ) (u : Fin (j - 1) → ZMod 2) :
    Polynomial.aeval γ (kasamiMonicPoly j u) =
      1 + (∑ k : Fin (j - 1), algebraMap (ZMod 2) E (u k) * γ ^ ((k : ℕ) + 1)) + γ ^ j := by
  simp [kasamiMonicPoly_def, map_add, map_sum, Polynomial.aeval_C]

private lemma coeff_kasamiMonicPoly {j : ℕ} (hj : 1 ≤ j) (u : Fin (j - 1) → ZMod 2) (r : ℕ) :
    (kasamiMonicPoly j u).coeff r =
      if hr0 : r = 0 then 1
      else if hr : r < j then u ⟨r - 1, by omega⟩
      else if r = j then 1
      else 0 := by
  have hsum_coeff :
      (∑ k : Fin (j - 1), Polynomial.C (u k) * Polynomial.X ^ ((k : ℕ) + 1)).coeff r =
        ∑ k : Fin (j - 1), (Polynomial.C (u k) * Polynomial.X ^ ((k : ℕ) + 1)).coeff r := by
    have hmap := map_sum (Polynomial.lcoeff (ZMod 2) r)
      (fun k : Fin (j - 1) ↦ Polynomial.C (u k) * Polynomial.X ^ ((k : ℕ) + 1)) Finset.univ
    simp only [Polynomial.lcoeff_apply] at hmap
    exact hmap
  rw [kasamiMonicPoly_def, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_one,
    Polynomial.coeff_X_pow, hsum_coeff]
  simp_rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_boole]
  rcases eq_or_ne r 0 with rfl | hr0
  · have hsum0 : (∑ k : Fin (j - 1), if 0 = (k : ℕ) + 1 then u k else 0) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by simp
    rw [hsum0]
    have h0j : (0 : ℕ) ≠ j := by omega
    simp [h0j]
  · simp only [hr0, ↓reduceDIte, ↓reduceIte, zero_add]
    by_cases hrlt : r < j
    · have hrne : r ≠ j := hrlt.ne
      simp only [hrlt, ↓reduceDIte, hrne, ↓reduceIte, add_zero]
      let k₀ : Fin (j - 1) := ⟨r - 1, by omega⟩
      rw [Finset.sum_eq_single k₀]
      · have hk₀ : r = (k₀ : ℕ) + 1 := by simp [k₀]; omega
        simp [hk₀]
      · intro k _ hkk₀
        have hne : r ≠ (k : ℕ) + 1 := fun h ↦ hkk₀ (Fin.ext (by simp [k₀]; omega))
        simp [hne]
      · intro hmem
        exact absurd (Finset.mem_univ k₀) hmem
    · simp only [hrlt, ↓reduceDIte]
      have hsum0 : (∑ k : Fin (j - 1), if r = (k : ℕ) + 1 then u k else 0) = 0 := by
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        have hne : r ≠ (k : ℕ) + 1 := by have := k.2; omega
        simp [hne]
      rw [hsum0, zero_add]

/-- For `1 ≤ j`, `kasamiMonicPoly j u` is monic of degree `j` with constant term `1`. -/
theorem monic_and_natDegree_kasamiMonicPoly {j : ℕ} (hj : 1 ≤ j) (u : Fin (j - 1) → ZMod 2) :
    (kasamiMonicPoly j u).Monic ∧ (kasamiMonicPoly j u).natDegree = j ∧
      (kasamiMonicPoly j u).coeff 0 = 1 := by
  have hdeg_le : (kasamiMonicPoly j u).natDegree ≤ j := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro r hr
    rw [coeff_kasamiMonicPoly hj]
    have hr0 : r ≠ 0 := by omega
    have hrlt : ¬ r < j := by omega
    have hrne : r ≠ j := by omega
    simp [hr0, hrlt, hrne]
  have hcj : (kasamiMonicPoly j u).coeff j = 1 := by
    rw [coeff_kasamiMonicPoly hj]
    have hj0 : j ≠ 0 := by omega
    simp [hj0]
  have hdeg : (kasamiMonicPoly j u).natDegree = j :=
    le_antisymm hdeg_le (Polynomial.le_natDegree_of_ne_zero (by rw [hcj]; exact one_ne_zero))
  refine ⟨?_, hdeg, ?_⟩
  · rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg, hcj]
  · rw [coeff_kasamiMonicPoly hj]
    simp

private lemma eq_kasamiMonicPoly_of_monic {j : ℕ} (hj : 1 ≤ j) {q : Polynomial (ZMod 2)}
    (hqm : q.Monic) (hqd : q.natDegree = j) (hq0 : q.coeff 0 = 1) :
    q = kasamiMonicPoly j (fun k ↦ q.coeff ((k : ℕ) + 1)) := by
  ext r
  rw [coeff_kasamiMonicPoly hj]
  rcases eq_or_ne r 0 with rfl | hr0
  · simp [hq0]
  · simp only [hr0, ↓reduceDIte]
    by_cases hrlt : r < j
    · simp only [hrlt, ↓reduceDIte]
      congr 1
      omega
    · simp only [hrlt, ↓reduceDIte]
      rcases eq_or_ne r j with rfl | hrne
      · simp only [↓reduceIte]
        rw [← hqd]
        exact hqm.leadingCoeff
      · simp only [hrne, ↓reduceIte]
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

private lemma kasamiMonicPoly_injective {j : ℕ} (hj : 1 ≤ j) :
    Function.Injective (kasamiMonicPoly j) := by
  intro u v huv
  funext k
  have hc := congrArg (fun p ↦ p.coeff ((k : ℕ) + 1)) huv
  have hk0 : (k : ℕ) + 1 ≠ 0 := by omega
  have hklt : (k : ℕ) + 1 < j := by have := k.2; omega
  simpa [coeff_kasamiMonicPoly hj, hk0, hklt] using hc

private lemma zmod_two_eq_one_of_ne_zero' {z : ZMod 2} (hz : z ≠ 0) : z = 1 := by
  fin_cases z
  · exact absurd rfl hz
  · rfl

/-- **Binary monic constant-one root counting**: for a nonzero element `γ` in a `ZMod 2`-algebra
field `E`, the number of tuples `u : Fin (j - 1) → ZMod 2` (`1 ≤ j`) satisfying
`1 + (∑ k, u_k γ^{k+1}) + γ^j = 0` is `0` when `j < d`, `1` when `j = d`, and `2 ^ (j - d - 1)`
when `d < j`, where `d = (minpoly (ZMod 2) γ).natDegree`. -/
theorem card_filter_monic_const_one_aeval_eq_zero {E : Type*} [Field E] [DecidableEq E]
    [Algebra (ZMod 2) E] {γ : E} (hγ0 : γ ≠ 0) (hint : IsIntegral (ZMod 2) γ) {j : ℕ}
    (hj : 1 ≤ j) :
    (Finset.univ.filter fun u : Fin (j - 1) → ZMod 2 ↦
        1 + (∑ k : Fin (j - 1), algebraMap (ZMod 2) E (u k) * γ ^ ((k : ℕ) + 1)) + γ ^ j = 0).card =
      if j < (minpoly (ZMod 2) γ).natDegree then 0
      else if j = (minpoly (ZMod 2) γ).natDegree then 1
      else 2 ^ (j - (minpoly (ZMod 2) γ).natDegree - 1) := by
  classical
  let f : Polynomial (ZMod 2) := minpoly (ZMod 2) γ
  let d : ℕ := f.natDegree
  change _ = if j < d then 0 else if j = d then 1 else 2 ^ (j - d - 1)
  have hfm : f.Monic := minpoly.monic hint
  have hf_ne : f ≠ 0 := hfm.ne_zero
  have hf0 : f.coeff 0 = 1 := by
    apply zmod_two_eq_one_of_ne_zero'
    intro hc0
    obtain ⟨g, hfg⟩ := Polynomial.X_dvd_iff.mpr hc0
    have haev : Polynomial.aeval γ f = 0 := minpoly.aeval (ZMod 2) γ
    rw [hfg, map_mul, Polynomial.aeval_X] at haev
    have hgaev : Polynomial.aeval γ g = 0 := (mul_eq_zero.mp haev).resolve_left hγ0
    have hdvd : f ∣ g := minpoly.dvd (ZMod 2) γ hgaev
    have hg_ne : g ≠ 0 := fun hg0 ↦ hf_ne (by simp [hfg, hg0])
    have hdeg_f : d = g.natDegree + 1 := by
      change f.natDegree = _
      rw [hfg, Polynomial.natDegree_mul Polynomial.X_ne_zero hg_ne, Polynomial.natDegree_X,
        add_comm]
    have hle : d ≤ g.natDegree := Polynomial.natDegree_le_of_dvd hdvd hg_ne
    omega
  have hfilt : (Finset.univ.filter fun u : Fin (j - 1) → ZMod 2 ↦
      1 + (∑ k : Fin (j - 1), algebraMap (ZMod 2) E (u k) * γ ^ ((k : ℕ) + 1)) + γ ^ j = 0) =
      Finset.univ.filter (fun u : Fin (j - 1) → ZMod 2 ↦ f ∣ kasamiMonicPoly j u) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← aeval_kasamiMonicPoly,
      minpoly.dvd_iff, f]
  rw [hfilt]
  split_ifs with hjlt hjeq
  · refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun u _ hdvd ↦ ?_)
    obtain ⟨hpm, hpd, -⟩ := monic_and_natDegree_kasamiMonicPoly hj u
    have hle : d ≤ j := hpd ▸ Polynomial.natDegree_le_of_dvd hdvd hpm.ne_zero
    omega
  · subst hjeq
    let u₀ : Fin (d - 1) → ZMod 2 := fun k ↦ f.coeff ((k : ℕ) + 1)
    have hfu₀ : f = kasamiMonicPoly d u₀ := eq_kasamiMonicPoly_of_monic hj hfm rfl hf0
    have hset : (Finset.univ.filter fun u : Fin (d - 1) → ZMod 2 ↦ f ∣ kasamiMonicPoly d u) =
        {u₀} := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨g, hfg⟩
        obtain ⟨hpm, hpd, -⟩ := monic_and_natDegree_kasamiMonicPoly hj u
        have hg_ne : g ≠ 0 := fun hg0 ↦ hpm.ne_zero (by simp [hfg, hg0])
        have hdeg_sum : d = d + g.natDegree := by
          calc
            d = (kasamiMonicPoly d u).natDegree := hpd.symm
            _ = f.natDegree + g.natDegree := by rw [hfg, Polynomial.natDegree_mul hf_ne hg_ne]
            _ = d + g.natDegree := rfl
        have hg_deg : g.natDegree = 0 := by omega
        have hgm : g.Monic := by
          have hlc : (kasamiMonicPoly d u).leadingCoeff = f.leadingCoeff * g.leadingCoeff := by
            rw [hfg, Polynomial.leadingCoeff_mul]
          rw [hpm.leadingCoeff, hfm.leadingCoeff, one_mul] at hlc
          exact hlc.symm
        have hg1 : g = 1 := Polynomial.eq_one_of_monic_natDegree_zero hgm hg_deg
        rw [hg1, mul_one, hfu₀] at hfg
        exact kasamiMonicPoly_injective hj hfg
      · rintro rfl
        exact ⟨1, by rw [mul_one, hfu₀]⟩
    rw [hset, Finset.card_singleton]
  · have hjd : 1 ≤ j - d := by omega
    let mkU : (Fin (j - d - 1) → ZMod 2) → (Fin (j - 1) → ZMod 2) :=
      fun v k ↦ (f * kasamiMonicPoly (j - d) v).coeff ((k : ℕ) + 1)
    have hmkU_eq : ∀ v : Fin (j - d - 1) → ZMod 2,
        kasamiMonicPoly j (mkU v) = f * kasamiMonicPoly (j - d) v := by
      intro v
      obtain ⟨hgm, hgd, hg0⟩ := monic_and_natDegree_kasamiMonicPoly hjd v
      have hqm : (f * kasamiMonicPoly (j - d) v).Monic := hfm.mul hgm
      have hqd : (f * kasamiMonicPoly (j - d) v).natDegree = j := by
        rw [Polynomial.natDegree_mul hf_ne hgm.ne_zero, hgd]
        change d + (j - d) = j
        omega
      have hq0 : (f * kasamiMonicPoly (j - d) v).coeff 0 = 1 := by
        rw [Polynomial.mul_coeff_zero, hf0, hg0, mul_one]
      exact (eq_kasamiMonicPoly_of_monic hj hqm hqd hq0).symm
    have hcard_dom : (Finset.univ : Finset (Fin (j - d - 1) → ZMod 2)).card =
        2 ^ (j - d - 1) := by
      rw [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    rw [← hcard_dom]
    refine (Finset.card_bij (fun v _ ↦ mkU v) (fun v _ ↦ ?_) (fun v₁ _ v₂ _ hv ↦ ?_)
      fun u hu ↦ ?_).symm
    · rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, kasamiMonicPoly (j - d) v, hmkU_eq v⟩
    · have hmul_eq : f * kasamiMonicPoly (j - d) v₁ = f * kasamiMonicPoly (j - d) v₂ := by
        rw [← hmkU_eq v₁, ← hmkU_eq v₂, hv]
      exact kasamiMonicPoly_injective hjd (mul_left_cancel₀ hf_ne hmul_eq)
    · obtain ⟨g, hfg⟩ := (Finset.mem_filter.mp hu).2
      obtain ⟨hpm, hpd, hp0⟩ := monic_and_natDegree_kasamiMonicPoly hj u
      have hg_ne : g ≠ 0 := fun hg0 ↦ hpm.ne_zero (by simp [hfg, hg0])
      have hgd : g.natDegree = j - d := by
        have hsum : j = d + g.natDegree := by
          rw [← hpd, hfg, Polynomial.natDegree_mul hf_ne hg_ne]
        omega
      have hgm : g.Monic := by
        have hlc : (kasamiMonicPoly j u).leadingCoeff = f.leadingCoeff * g.leadingCoeff := by
          rw [hfg, Polynomial.leadingCoeff_mul]
        rw [hpm.leadingCoeff, hfm.leadingCoeff, one_mul] at hlc
        exact hlc.symm
      have hg0 : g.coeff 0 = 1 := by
        have h0 := hp0
        rw [hfg, Polynomial.mul_coeff_zero, hf0, one_mul] at h0
        exact h0
      let v : Fin (j - d - 1) → ZMod 2 := fun k ↦ g.coeff ((k : ℕ) + 1)
      have hgv : g = kasamiMonicPoly (j - d) v := eq_kasamiMonicPoly_of_monic hjd hgm hgd hg0
      refine ⟨v, Finset.mem_univ v, ?_⟩
      apply kasamiMonicPoly_injective hj
      rw [hmkU_eq v, ← hgv, ← hfg]

end MinpolyCounting

end Papers.arxiv_2112_04019
