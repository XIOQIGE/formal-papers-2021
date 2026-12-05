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

public import PaperLib.InformationTheory.Coding.LCD
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Papers.arxiv_2106_07962.CyclicCodes

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition

/-!
# LCD Codes, Gray Preservation, and Free vs. Non-Free Criteria over $R_{e,q}$

Linear complementary dual (LCD) cyclic codes of length $n$ over
$R_{e,q} = \mathbb{F}_q[u]/\langle u^e - 1\rangle$, covering Definition 4.1, Lemma 3
(Yang–Massey over $\mathbb{F}_q$), Theorem 7, Corollary 4.1, Theorem 8, Corollary 4.2, Lemma 4,
Theorem 9 (Gray preservation of the LCD property), Lemma 5, Theorem 10 (exact degree criterion
for freeness vs. non-freeness via `Submodule.spanFinrank`), and the existence of free and
nontrivial non-free LCD cyclic codes over $R_{e,q}$ of Islam, Martínez-Moro, and Prakash
(`arXiv:2106.07962v1`, Section 4).

## Main declarations & source correspondence (`main.tex`, `arXiv:2106.07962v1`)

- Definition 4.1 (`main.tex:412-414`): `isReversibleCyclicCode_ringR_iff`,
  `isReversibleCyclicCode_ringR_iff_coord`.
- Lemma 3 (``, `main.tex:417-425`): `lemma_3_part1_lcd_cyclic_field`,
  `lemma_3_part2_lcd_cyclic_field`.
- Theorem 7 (``, `main.tex:428-433`): `isLCD_ringR_iff_forall_component`,
  `isLCD_directSumRingCode_iff`, `theorem_7_isLCD_cyclic_ringR`,
  `theorem_7_isLCD_cyclic_directSumRingCode`.
- Corollary 4.1 (``, `main.tex:435-440`): `corollary_4_1_lcd_cyclic_ringR`.
- Theorem 8 (``, `main.tex:443-448`) & Corollary 4.2 (``,
  `main.tex:449-451`): `theorem_8_lcd_reversible_of_coprime`,
  `theorem_8_lcd_reversibleCyclic_of_coprime`, `corollary_4_2_lcd_selfReciprocal_of_coprime`.
- Lemma 4 (``, `main.tex:455-461`) & Theorem 9 (``,
  `main.tex:463-471`): `lemma_4_grayMap_inter_dual`, `lemma_4_grayMap_image_inter_dual`,
  `theorem_9_isLCD_grayImage_iff`.
- Lemma 5 (``, `main.tex:474-479`), Theorem 10 (``,
  `main.tex:481-487`), and existence (`main.tex:488`):
  `lemma_5_sum_crtIdempotent_isZeroDivisor`, `cyclicCodeFreeEquiv`, `theorem_10_part1_free`,
  `theorem_10_part2_nonfree`, `exists_free_and_nonfree_isLCD_cyclic_ringR`.

## Formalization Notes

None for the general theorems of Section 4 (errata in Example 6 and Table 3 are formalized in
`Errata.lean` and `CodeParameters.lean`).
-/

public section

open Finset Matrix Polynomial

namespace Papers.arxiv_2106_07962

open scoped Papers.arxiv_2106_07962

/-! ### Definition 4.1 (`main.tex:412-414`) and Lemma 3 (``) -/

section DefinitionAndFieldLemma

/-- **Definition 4.1 (`main.tex:412-414`)**: a linear code $\mathcal{C}$ of length $n$ over
$R_{e,q}$ is a reversible cyclic code iff it is both cyclic and reversible. -/
theorem isReversibleCyclicCode_ringR_iff {F : Type*} [Field F] {e n : ℕ}
    (C : TauCeti.LinearCode (RingR F e) (Fin n)) :
    TauCeti.LinearCode.IsReversibleCyclicCode C ↔
      TauCeti.IsCyclicCode C ∧ TauCeti.LinearCode.IsReversibleCode C :=
  TauCeti.LinearCode.isReversibleCyclicCode_iff

/-- Explicit coordinate-reversal form of Definition 4.1 (`main.tex:412-414`): $\mathcal{C}$ is a
reversible cyclic code iff it is cyclic and closed under
$(c_0, \dots, c_{n-1}) \mapsto (c_{n-1}, \dots, c_0)$. -/
theorem isReversibleCyclicCode_ringR_iff_coord {F : Type*} [Field F] {e n : ℕ}
    (C : TauCeti.LinearCode (RingR F e) (Fin n)) :
    TauCeti.LinearCode.IsReversibleCyclicCode C ↔
      TauCeti.IsCyclicCode C ∧
        ∀ c ∈ C, (fun i : Fin n ↦
          c ⟨n - 1 - (i : ℕ),
            Nat.lt_of_le_of_lt (Nat.sub_le _ _)
              (Nat.sub_lt (Nat.zero_lt_of_lt i.2) Nat.one_pos)⟩) ∈ C := by
  rw [isReversibleCyclicCode_ringR_iff, TauCeti.LinearCode.isReversibleCode_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun c _ ↦ ?_
  have heq : CodingTheory.wordReverse (RingR F e) n c = (fun i : Fin n ↦
      c ⟨n - 1 - (i : ℕ),
        Nat.lt_of_le_of_lt (Nat.sub_le _ _)
          (Nat.sub_lt (Nat.zero_lt_of_lt i.2) Nat.one_pos)⟩) := by
    ext i
    rw [CodingTheory.wordReverse_apply]
    congr 1
    refine Fin.ext ?_
    simp only [Fin.val_rev]
    omega
  rw [heq]

/-- **Lemma 3(1) (``, Yang–Massey, `main.tex:417-421`)**: over any field
$F$ ($n \neq 0$), a cyclic code $\mathcal{C} = \langle g(x)\rangle$ with $g \mid x^n - 1$ is LCD
if and only if $g(x)$ is self-reciprocal and every monic irreducible factor $p(x)$ of $g(x)$ has
the same multiplicity in $g(x)$ and in $x^n - 1$ (in particular when $\gcd(n, q) \neq 1$). -/
theorem lemma_3_part1_lcd_cyclic_field {F : Type*} [Field F] {n : ℕ} [NeZero n]
    {g : F[X]} (hg : g ∣ X ^ n - 1) :
    Submodule.IsLCD (TauCeti.cyclicCodeOfGenPoly n g) ↔
      g.IsSelfReciprocalPoly ∧
        ∀ p : F[X], p.Monic → Irreducible p → p ∣ g →
          multiplicity p g = multiplicity p (X ^ n - 1) :=
  InformationTheory.isLCD_cyclicCodeOfGenPoly_iff_monic hg

/-- **Lemma 3(2) (``, Yang–Massey, `main.tex:422-424`)**: over a finite
field $\mathbb{F}_q$ with $\gcd(n, q) = 1$, a cyclic code $\mathcal{C}$ of length $n$ is LCD if
and only if it is reversible. -/
theorem lemma_3_part2_lcd_cyclic_field {F : Type*} [Field F] [Fintype F] {n : ℕ} [NeZero n]
    (hnq : Nat.Coprime n (Fintype.card F)) {C : TauCeti.LinearCode F (Fin n)}
    (hC : TauCeti.IsCyclicCode C) :
    Submodule.IsLCD C ↔ TauCeti.LinearCode.IsReversibleCode C :=
  TauCeti.LinearCode.isLCD_iff_isReversibleCode_of_isCyclicCode hnq hC

end DefinitionAndFieldLemma

/-! ### Theorem 7, Corollary 4.1, Theorem 8, and Corollary 4.2 (`main.tex:428-451`) -/

section RingLCDCriteria

variable {F : Type*} [Field F] {e : ℕ}

private lemma eq_bot_iff_forall_componentCode_eq_bot [NeZero e] (α : Fin e → F)
    (hα : Function.Injective α) (hroots : ∀ i : Fin e, α i ^ e = 1) {n : ℕ}
    (A : TauCeti.LinearCode (RingR F e) (Fin n)) :
    A = ⊥ ↔ ∀ i : Fin e, componentCode α A i = ⊥ := by
  constructor
  · rintro rfl i
    ext s
    rw [mem_componentCode, Submodule.mem_bot, Submodule.mem_bot]
    constructor
    · intro hs
      ext j
      have hj := congrArg (fun z ↦ ringRCrtEquiv α hα hroots z i) (congrFun hs j)
      simpa using hj
    · rintro rfl
      ext j
      simp
  · intro hcomp
    rw [← directSumRingCode_componentCode α hα hroots A]
    ext v
    rw [mem_directSumRingCode, Submodule.mem_bot]
    constructor
    · intro hv
      ext j
      apply (ringRCrtEquiv α hα hroots).injective
      ext i
      have hi := hv i
      rw [hcomp i, Submodule.mem_bot] at hi
      simpa using congrFun hi j
    · rintro rfl i
      rw [mem_componentCode]
      simp only [Pi.zero_apply, map_zero, zero_mul]
      exact A.zero_mem

private lemma componentCode_inf (α : Fin e → F) {n : ℕ}
    (A B : TauCeti.LinearCode (RingR F e) (Fin n)) (i : Fin e) :
    componentCode α (A ⊓ B) i = componentCode α A i ⊓ componentCode α B i := by
  ext s
  simp [mem_componentCode, Submodule.mem_inf]

/-- Any linear code $\mathcal{C}$ of length $n$ over $R_{e,q}$ is LCD if and only if each
component code $\mathcal{C}_i$ ($1 \le i \le e$) is LCD over $\mathbb{F}_q$. -/
theorem isLCD_ringR_iff_forall_component [NeZero e] (α : Fin e → F) (hα : Function.Injective α)
    (hroots : ∀ i : Fin e, α i ^ e = 1) {n : ℕ}
    (C : TauCeti.LinearCode (RingR F e) (Fin n)) :
    Submodule.IsLCD C ↔ ∀ i : Fin e, Submodule.IsLCD (componentCode α C i) := by
  simp only [Submodule.isLCD_iff_inf_eq_bot]
  rw [eq_bot_iff_forall_componentCode_eq_bot α hα hroots (C ⊓ C.euclideanDual)]
  refine forall_congr' fun i ↦ ?_
  rw [componentCode_inf, componentCode_euclideanDual α hα hroots C i]

/-- Direct-sum form of Theorem 7: $\bigoplus_{i=1}^e \mu_i A_i$ is LCD iff every $A_i$ is LCD. -/
theorem isLCD_directSumRingCode_iff [NeZero e] (α : Fin e → F) (hα : Function.Injective α)
    (hroots : ∀ i : Fin e, α i ^ e = 1) {n : ℕ}
    (comp : Fin e → TauCeti.LinearCode F (Fin n)) :
    Submodule.IsLCD (directSumRingCode α hα hroots comp) ↔
      ∀ i : Fin e, Submodule.IsLCD (comp i) := by
  rw [isLCD_ringR_iff_forall_component α hα hroots]
  refine forall_congr' fun i ↦ ?_
  rw [componentCode_directSumRingCode]

/-- **Theorem 7 (``, `main.tex:428-433`)**: a cyclic code
$\mathcal{C} = \bigoplus_{i=1}^e \mu_i \mathcal{C}_i$ of length $n$ over $R_{e,q}$ is LCD if and
only if each $\mathcal{C}_i$ is an LCD cyclic code of length $n$ over $\mathbb{F}_q$. -/
theorem theorem_7_isLCD_cyclic_ringR [NeZero e] (α : Fin e → F) (hα : Function.Injective α)
    (hroots : ∀ i : Fin e, α i ^ e = 1) {n : ℕ}
    {C : TauCeti.LinearCode (RingR F e) (Fin n)} (hC : TauCeti.IsCyclicCode C) :
    Submodule.IsLCD C ↔
      ∀ i : Fin e,
        Submodule.IsLCD (componentCode α C i) ∧ TauCeti.IsCyclicCode (componentCode α C i) := by
  have hcomp := (isCyclicCode_iff_forall_component α hα hroots C).mp hC
  rw [isLCD_ringR_iff_forall_component α hα hroots]
  exact forall_congr' fun i ↦ (and_iff_left (hcomp i)).symm

/-- Direct-sum form of Theorem 7 for a cyclic direct-sum code
$\mathcal{C} = \bigoplus_{i=1}^e \mu_i \mathcal{C}_i$. -/
theorem theorem_7_isLCD_cyclic_directSumRingCode [NeZero e] (α : Fin e → F)
    (hα : Function.Injective α) (hroots : ∀ i : Fin e, α i ^ e = 1) {n : ℕ}
    {comp : Fin e → TauCeti.LinearCode F (Fin n)}
    (hcomp : TauCeti.IsCyclicCode (directSumRingCode α hα hroots comp)) :
    Submodule.IsLCD (directSumRingCode α hα hroots comp) ↔
      ∀ i : Fin e, Submodule.IsLCD (comp i) ∧ TauCeti.IsCyclicCode (comp i) := by
  have hcyc := (isCyclicCode_directSumRingCode_iff α hα hroots comp).mp hcomp
  rw [isLCD_directSumRingCode_iff α hα hroots]
  exact forall_congr' fun i ↦ (and_iff_left (hcyc i)).symm

/-- **Corollary 4.1 (``, `main.tex:435-440`)**: a cyclic code
$\mathcal{C} = \langle \sum_{i=1}^e \mu_i g_i(x)\rangle$ of length $n$ over $R_{e,q}$ with
$g_i(x) \mid x^n - 1$ is LCD if and only if each $g_i(x)$ is self-reciprocal and every monic
irreducible factor of $g_i(x)$ has the same multiplicity in $g_i(x)$ and in $x^n - 1$ (applied in
particular when $\gcd(n, q) \neq 1$). -/
theorem corollary_4_1_lcd_cyclic_ringR [NeZero e] (α : Fin e → F) (hα : Function.Injective α)
    (hroots : ∀ i : Fin e, α i ^ e = 1) {n : ℕ} [NeZero n] (g_i : Fin e → F[X])
    (hg_dvd : ∀ i : Fin e, g_i i ∣ X ^ n - 1) :
    Submodule.IsLCD (TauCeti.cyclicCodeOfGenPoly n ((polyRingRCrtEquiv α hα hroots).symm g_i)) ↔
      ∀ i : Fin e, (g_i i).IsSelfReciprocalPoly ∧
        ∀ p : F[X], p.Monic → Irreducible p → p ∣ g_i i →
          multiplicity p (g_i i) = multiplicity p (X ^ n - 1) := by
  rw [isLCD_ringR_iff_forall_component α hα hroots]
  refine forall_congr' fun i ↦ ?_
  rw [componentCode_cyclicCodeOfGenPoly α hα hroots,
    (polyRingRCrtEquiv α hα hroots).apply_symm_apply]
  exact lemma_3_part1_lcd_cyclic_field (hg_dvd i)

/-- **Theorem 8 (``, `main.tex:443-448`)**: when $\gcd(n, q) = 1$, a cyclic
code $\mathcal{C} = \bigoplus_{i=1}^e \mu_i \mathcal{C}_i$ of length $n$ over $R_{e,q}$ is LCD if
and only if each component $\mathcal{C}_i$ is reversible over $\mathbb{F}_q$. -/
theorem theorem_8_lcd_reversible_of_coprime [Fintype F] [NeZero e] (α : Fin e → F)
    (hα : Function.Injective α) (hroots : ∀ i : Fin e, α i ^ e = 1) {n : ℕ} [NeZero n]
    (hnq : Nat.Coprime n (Fintype.card F)) {C : TauCeti.LinearCode (RingR F e) (Fin n)}
    (hC : TauCeti.IsCyclicCode C) :
    Submodule.IsLCD C ↔
      ∀ i : Fin e, TauCeti.LinearCode.IsReversibleCode (componentCode α C i) := by
  have hcomp := (isCyclicCode_iff_forall_component α hα hroots C).mp hC
  rw [isLCD_ringR_iff_forall_component α hα hroots]
  exact forall_congr' fun i ↦ lemma_3_part2_lcd_cyclic_field hnq (hcomp i)

/-- Reversible-cyclic variant of Theorem 8 (`main.tex:443-448`). -/
theorem theorem_8_lcd_reversibleCyclic_of_coprime [Fintype F] [NeZero e] (α : Fin e → F)
    (hα : Function.Injective α) (hroots : ∀ i : Fin e, α i ^ e = 1) {n : ℕ} [NeZero n]
    (hnq : Nat.Coprime n (Fintype.card F)) {C : TauCeti.LinearCode (RingR F e) (Fin n)}
    (hC : TauCeti.IsCyclicCode C) :
    Submodule.IsLCD C ↔
      ∀ i : Fin e, TauCeti.LinearCode.IsReversibleCyclicCode (componentCode α C i) := by
  have hcomp := (isCyclicCode_iff_forall_component α hα hroots C).mp hC
  rw [theorem_8_lcd_reversible_of_coprime α hα hroots hnq hC]
  refine forall_congr' fun i ↦ ?_
  rw [TauCeti.LinearCode.isReversibleCyclicCode_iff, and_iff_right (hcomp i)]

/-- **Corollary 4.2 (``, `main.tex:449-451`)**: when $\gcd(n, q) = 1$, a cyclic
code $\mathcal{C} = \bigoplus_{i=1}^e \mu_i \mathcal{C}_i$ with $\mathcal{C}_i = \langle g_i(x)
\rangle$ ($g_i \mid x^n - 1$) is LCD if and only if each $g_i(x)$ is self-reciprocal. -/
theorem corollary_4_2_lcd_selfReciprocal_of_coprime [Fintype F] [NeZero e] (α : Fin e → F)
    (hα : Function.Injective α) (hroots : ∀ i : Fin e, α i ^ e = 1) {n : ℕ} [NeZero n]
    (hnq : Nat.Coprime n (Fintype.card F)) (C : TauCeti.LinearCode (RingR F e) (Fin n))
    {g_i : Fin e → F[X]} (hg_dvd : ∀ i : Fin e, g_i i ∣ X ^ n - 1)
    (hg : ∀ i : Fin e, componentCode α C i = TauCeti.cyclicCodeOfGenPoly n (g_i i)) :
    Submodule.IsLCD C ↔ ∀ i : Fin e, (g_i i).IsSelfReciprocalPoly := by
  have hC : TauCeti.IsCyclicCode C := by
    rw [isCyclicCode_iff_forall_component α hα hroots]
    intro i
    rw [hg i]
    exact TauCeti.isCyclicCode_cyclicCodeOfGenPoly (hg_dvd i)
  rw [theorem_8_lcd_reversible_of_coprime α hα hroots hnq hC]
  refine forall_congr' fun i ↦ ?_
  rw [hg i]
  exact InformationTheory.isReversibleCode_cyclicCodeOfGenPoly_iff (hg_dvd i)

end RingLCDCriteria

/-! ### Lemma 4 (``) and Theorem 9 (``) -/

section GrayLCD

variable {F : Type*} [Field F] {e : ℕ}

/-- **Lemma 4 (``, `main.tex:455-461`)**: when $M M^T = \gamma I_e$ with
$\gamma \neq 0$, the Gray map satisfies
$\varphi(\mathcal{C} \cap \mathcal{C}^\perp) =
  \varphi(\mathcal{C}) \cap \varphi(\mathcal{C})^\perp$. -/
theorem lemma_4_grayMap_inter_dual [NeZero e] (α : Fin e → F) (hα : Function.Injective α)
    (hroots : ∀ i : Fin e, α i ^ e = 1) {M : Matrix (Fin e) (Fin e) F} {γ : F} (hγ : γ ≠ 0)
    (hM : M * Mᵀ = γ • (1 : Matrix (Fin e) (Fin e) F)) {n : ℕ}
    (C : TauCeti.LinearCode (RingR F e) (Fin n)) :
    ((C ⊓ C.euclideanDual : Submodule (RingR F e) (Fin n → RingR F e)).restrictScalars
        F).map (grayMap α hα hroots M n) =
      grayImage α hα hroots M C ⊓ (grayImage α hα hroots M C).euclideanDual := by
  have hinj : Function.Injective (grayMap α hα hroots M n) :=
    (grayMap_bijective α hα hroots (isUnit_of_mul_transpose_eq_smul hγ hM) n).injective
  rw [← euclideanDual_grayImage α hα hroots hγ hM C]
  ext a
  simp only [Submodule.mem_map, Submodule.restrictScalars_mem, Submodule.mem_inf,
    mem_grayImage]
  constructor
  · rintro ⟨c, ⟨hc, hc'⟩, rfl⟩
    exact ⟨⟨c, hc, rfl⟩, ⟨c, hc', rfl⟩⟩
  · rintro ⟨⟨c, hc, hca⟩, ⟨c', hc', hc'a⟩⟩
    have hcc' : c = c' := hinj (hca.trans hc'a.symm)
    subst hcc'
    exact ⟨c, ⟨hc, hc'⟩, hca⟩

/-- Set-image form of Lemma 4 (`main.tex:455-461`). -/
theorem lemma_4_grayMap_image_inter_dual [NeZero e] (α : Fin e → F) (hα : Function.Injective α)
    (hroots : ∀ i : Fin e, α i ^ e = 1) {M : Matrix (Fin e) (Fin e) F} {γ : F} (hγ : γ ≠ 0)
    (hM : M * Mᵀ = γ • (1 : Matrix (Fin e) (Fin e) F)) {n : ℕ}
    (C : TauCeti.LinearCode (RingR F e) (Fin n)) :
    grayMap α hα hroots M n ''
        ((C ⊓ C.euclideanDual : Submodule (RingR F e) (Fin n → RingR F e)) :
          Set (Fin n → RingR F e)) =
      ((grayImage α hα hroots M C ⊓ (grayImage α hα hroots M C).euclideanDual :
          Submodule F (Fin (e * n) → F)) :
        Set (Fin (e * n) → F)) := by
  rw [← lemma_4_grayMap_inter_dual α hα hroots hγ hM C]
  ext a
  simp

/-- **Theorem 9 (``, `main.tex:463-471`)**: when $M M^T = \gamma I_e$ with
$\gamma \neq 0$, a linear code $\mathcal{C}$ of length $n$ over $R_{e,q}$ is LCD if and only if
its Gray image $\varphi(\mathcal{C})$ is LCD of length $en$ over $\mathbb{F}_q$. -/
theorem theorem_9_isLCD_grayImage_iff [NeZero e] (α : Fin e → F) (hα : Function.Injective α)
    (hroots : ∀ i : Fin e, α i ^ e = 1) {M : Matrix (Fin e) (Fin e) F} {γ : F} (hγ : γ ≠ 0)
    (hM : M * Mᵀ = γ • (1 : Matrix (Fin e) (Fin e) F)) {n : ℕ}
    (C : TauCeti.LinearCode (RingR F e) (Fin n)) :
    Submodule.IsLCD C ↔ Submodule.IsLCD (grayImage α hα hroots M C) := by
  have hinj : Function.Injective (grayMap α hα hroots M n) :=
    (grayMap_bijective α hα hroots (isUnit_of_mul_transpose_eq_smul hγ hM) n).injective
  rw [Submodule.isLCD_iff_inf_eq_bot, Submodule.isLCD_iff_inf_eq_bot,
    ← lemma_4_grayMap_inter_dual α hα hroots hγ hM C]
  constructor
  · intro hbot
    rw [hbot, Submodule.restrictScalars_bot, Submodule.map_bot]
  · intro hmap
    rw [Submodule.eq_bot_iff]
    intro c hc
    have hmem : grayMap α hα hroots M n c ∈
        ((C ⊓ C.euclideanDual : Submodule (RingR F e) (Fin n → RingR F e)).restrictScalars
          F).map (grayMap α hα hroots M n) :=
      Submodule.mem_map_of_mem hc
    rw [hmap, Submodule.mem_bot] at hmem
    exact hinj (hmem.trans (map_zero _).symm)

end GrayLCD

/-! ### Lemma 5, Theorem 10, and existence of free & non-free LCD codes (`main.tex:474-488`) -/

section FreeAndNonFreeLCD

variable {F : Type*} [Field F] {e : ℕ}

/-- **Lemma 5 (``, `main.tex:474-479`)**: for any nontrivial subset
$T \subsetneq \{0, \dots, e-1\}$, the sum $s = \sum_{i \in T} \mu_i$ is a nonzero zero divisor in
$R_{e,q}$, annihilated by $y = \prod_{i \in T} (1 - \mu_i) = 1 - s \neq 0$. -/
theorem lemma_5_sum_crtIdempotent_isZeroDivisor [NeZero e] (α : Fin e → F)
    (hα : Function.Injective α) (hroots : ∀ i : Fin e, α i ^ e = 1) (T : Finset (Fin e))
    (hTne : T.Nonempty) (hTuniv : T ≠ Finset.univ) :
    let s := ∑ i ∈ T, crtIdempotent α i
    let y := ∏ i ∈ T, (1 - crtIdempotent α i)
    s ≠ 0 ∧ y = 1 - s ∧ y ≠ 0 ∧ s * y = 0 ∧ ∃ z : RingR F e, z ≠ 0 ∧ s * z = 0 := by
  dsimp only
  have hy_all : ∀ U : Finset (Fin e),
      ∏ i ∈ U, (1 - crtIdempotent α i) = 1 - ∑ i ∈ U, crtIdempotent α i := by
    intro U
    induction U using Finset.induction_on with
    | empty => simp
    | insert a S ha ih =>
      rw [Finset.prod_insert ha, ih, Finset.sum_insert ha]
      rw [sub_mul, one_mul, mul_sub, mul_one, Finset.mul_sum]
      have h0 : ∑ i ∈ S, crtIdempotent α a * crtIdempotent α i = 0 :=
        Finset.sum_eq_zero fun i hi ↦
          crtIdempotent_mul_ne α hα hroots (ne_of_mem_of_not_mem hi ha).symm
      rw [h0, sub_zero]
      ring
  have hy_eq : ∏ i ∈ T, (1 - crtIdempotent α i) = 1 - ∑ i ∈ T, crtIdempotent α i := hy_all T
  have hs_ne : ∑ i ∈ T, crtIdempotent α i ≠ 0 := by
    obtain ⟨i₀, hi₀⟩ := hTne
    intro hs0
    have hval := congrArg (fun z ↦ ringRCrtEquiv α hα hroots z i₀) hs0
    rw [map_sum, Finset.sum_apply, map_zero, Pi.zero_apply] at hval
    have hsum : ∑ i ∈ T, ringRCrtEquiv α hα hroots (crtIdempotent α i) i₀ = 1 := by
      rw [Finset.sum_eq_single i₀]
      · simp
      · intro i _ hii₀
        simp [hii₀]
      · exact fun h ↦ absurd hi₀ h
    rw [hsum] at hval
    exact one_ne_zero hval
  have hy_ne : ∏ i ∈ T, (1 - crtIdempotent α i) ≠ 0 := by
    rw [hy_eq]
    have hex : ∃ j : Fin e, j ∉ T := by
      by_contra hall
      push Not at hall
      exact hTuniv (Finset.eq_univ_iff_forall.mpr hall)
    obtain ⟨j, hjT⟩ := hex
    intro h0
    have hval := congrArg (fun z ↦ ringRCrtEquiv α hα hroots z j) h0
    rw [map_sub, map_one, Pi.sub_apply, Pi.one_apply, map_sum, Finset.sum_apply, map_zero,
      Pi.zero_apply] at hval
    have hsum : ∑ i ∈ T, ringRCrtEquiv α hα hroots (crtIdempotent α i) j = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        rw [ringRCrtEquiv_crtIdempotent]
        exact ite_eq_right_iff.mpr fun h ↦ absurd (h ▸ hi) hjT
    rw [hsum, sub_zero] at hval
    exact one_ne_zero hval
  have hsy : (∑ i ∈ T, crtIdempotent α i) * ∏ j ∈ T, (1 - crtIdempotent α j) = 0 := by
    rw [Finset.sum_mul]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [← Finset.mul_prod_erase T (fun j ↦ 1 - crtIdempotent α j) hi, ← mul_assoc,
      mul_sub, mul_one, crtIdempotent_mul_self α hα hroots i, sub_self, zero_mul]
  exact ⟨hs_ne, hy_eq, hy_ne, hsy,
    ⟨∏ j ∈ T, (1 - crtIdempotent α j), hy_ne, hsy⟩⟩

private noncomputable def cyclicCodeGenEquiv {n d : ℕ} [NeZero n] {g : F[X]}
    (hg : g ∣ X ^ n - 1) (hdeg : g.natDegree = d) :
    (Fin (n - d) → F) ≃ₗ[F] TauCeti.cyclicCodeOfGenPoly n g := by
  have hg0 : g ≠ 0 := TauCeti.ne_zero_of_dvd_X_pow_sub_one hg
  have hgn : g.natDegree ≤ n := TauCeti.natDegree_le_of_dvd_X_pow_sub_one hg
  have hdeg_mul : ∀ q : Polynomial.degreeLT F (n - d), (q.1 * g).degree < (n : WithBot ℕ) :=
    fun q ↦ by
      by_cases hq0 : q.1 = 0
      · rw [hq0, zero_mul, Polynomial.degree_zero]
        exact WithBot.bot_lt_coe n
      · have hqdeg :=
          (Polynomial.natDegree_lt_iff_degree_lt hq0).mpr (Polynomial.mem_degreeLT.mp q.2)
        rw [Polynomial.degree_eq_natDegree (mul_ne_zero hq0 hg0),
          Polynomial.natDegree_mul hq0 hg0]
        exact Nat.cast_lt.mpr (by omega)
  let φ : Polynomial.degreeLT F (n - d) →ₗ[F] TauCeti.cyclicCodeOfGenPoly n g :=
    { toFun := fun q ↦ ⟨TauCeti.polyToCodeword n (q.1 * g),
        TauCeti.polyToCodeword_mem_cyclicCodeOfGenPoly_of_degree_lt (hdeg_mul q)
          (dvd_mul_left g q.1)⟩
      map_add' := fun _ _ ↦ Subtype.ext (by simp [add_mul])
      map_smul' := fun _ _ ↦ Subtype.ext (by simp) }
  have hbij : Function.Bijective φ := by
    refine ⟨fun q₁ q₂ hq ↦ Subtype.ext (mul_right_cancel₀ hg0 ?_), fun ⟨v, hv⟩ ↦ ?_⟩
    · rw [← TauCeti.codewordToPoly_polyToCodeword_of_degree_lt (hdeg_mul q₁),
        ← TauCeti.codewordToPoly_polyToCodeword_of_degree_lt (hdeg_mul q₂)]
      exact congrArg TauCeti.codewordToPoly (congrArg Subtype.val hq)
    · obtain ⟨q, hq⟩ := TauCeti.mem_cyclicCodeOfGenPoly.mp hv
      have hq_mem : q ∈ Polynomial.degreeLT F (n - d) := by
        rw [Polynomial.mem_degreeLT]
        by_cases hq0 : q = 0
        · rw [hq0, Polynomial.degree_zero]
          exact WithBot.bot_lt_coe _
        · have hvdeg := TauCeti.degree_codewordToPoly_lt v
          rw [hq, Polynomial.degree_eq_natDegree (mul_ne_zero hg0 hq0),
            Polynomial.natDegree_mul hg0 hq0, Nat.cast_lt] at hvdeg
          rw [Polynomial.degree_eq_natDegree hq0, Nat.cast_lt]
          omega
      refine ⟨⟨q, hq_mem⟩, Subtype.ext ?_⟩
      change TauCeti.polyToCodeword n (q * g) = v
      rw [mul_comm, ← hq, TauCeti.polyToCodeword_codewordToPoly]
  exact (Polynomial.degreeLTEquiv F (n - d)).symm.trans (LinearEquiv.ofBijective φ hbij)

/-- Explicit $R_{e,q}$-linear isomorphism
$\mathcal{C} \simeq_{R_{e,q}} R_{e,q}^{n - d}$ for a cyclic code
$\mathcal{C} = \langle \sum_{i=1}^e \mu_i g_i(x)\rangle$ whose CRT generator polynomials $g_i$
all have degree $d$. -/
noncomputable def cyclicCodeFreeEquiv [NeZero e] (α : Fin e → F) (hα : Function.Injective α)
    (hroots : ∀ i : Fin e, α i ^ e = 1) {n d : ℕ} [NeZero n] (g_i : Fin e → F[X])
    (hg_dvd : ∀ i : Fin e, g_i i ∣ X ^ n - 1) (hdeg : ∀ i : Fin e, (g_i i).natDegree = d) :
    TauCeti.cyclicCodeOfGenPoly n ((polyRingRCrtEquiv α hα hroots).symm g_i) ≃ₗ[RingR F e]
      (Fin (n - d) → RingR F e) :=
  let C := TauCeti.cyclicCodeOfGenPoly n ((polyRingRCrtEquiv α hα hroots).symm g_i)
  let hcomp : ∀ i : Fin e, componentCode α C i = TauCeti.cyclicCodeOfGenPoly n (g_i i) :=
    fun i ↦ by
      rw [componentCode_cyclicCodeOfGenPoly α hα hroots,
        (polyRingRCrtEquiv α hα hroots).apply_symm_apply]
  let ψ : ∀ i : Fin e, (Fin (n - d) → F) ≃ₗ[F] componentCode α C i := fun i ↦
    (cyclicCodeGenEquiv (hg_dvd i) (hdeg i)).trans
      (LinearEquiv.ofEq _ _ (hcomp i).symm)
  { toFun := fun c j ↦
      (ringRCrtEquiv α hα hroots).symm fun i ↦
        (ψ i).symm (codeComponentEquiv α hα hroots C c i) j
    invFun := fun w ↦
      (codeComponentEquiv α hα hroots C).symm fun i ↦
        ψ i (fun j ↦ ringRCrtEquiv α hα hroots (w j) i)
    left_inv := fun c ↦ by
      have harg : (fun i ↦ ψ i (fun j ↦ ringRCrtEquiv α hα hroots
          ((ringRCrtEquiv α hα hroots).symm fun i' ↦
            (ψ i').symm (codeComponentEquiv α hα hroots C c i') j) i)) =
          codeComponentEquiv α hα hroots C c := by
        ext1 i
        have hfun : (fun j ↦ ringRCrtEquiv α hα hroots
            ((ringRCrtEquiv α hα hroots).symm fun i' ↦
              (ψ i').symm (codeComponentEquiv α hα hroots C c i') j) i) =
            (ψ i).symm (codeComponentEquiv α hα hroots C c i) := by
          ext j
          rw [(ringRCrtEquiv α hα hroots).apply_symm_apply]
        rw [hfun, (ψ i).apply_symm_apply]
      dsimp only
      rw [harg, (codeComponentEquiv α hα hroots C).symm_apply_apply]
    right_inv := fun w ↦ by
      ext j
      have harg : (fun i ↦ (ψ i).symm (codeComponentEquiv α hα hroots C
          ((codeComponentEquiv α hα hroots C).symm fun i' ↦
            ψ i' (fun j' ↦ ringRCrtEquiv α hα hroots (w j') i')) i) j) =
          ringRCrtEquiv α hα hroots (w j) := by
        ext i
        rw [(codeComponentEquiv α hα hroots C).apply_symm_apply, (ψ i).symm_apply_apply]
      dsimp only
      rw [harg, (ringRCrtEquiv α hα hroots).symm_apply_apply]
    map_add' := fun c₁ c₂ ↦ by
      ext j
      rw [Pi.add_apply, ← map_add]
      congr 1
      ext i
      rw [map_add, Pi.add_apply, map_add, Pi.add_apply, Pi.add_apply]
    map_smul' := fun r c ↦ by
      have hsmul_comp : ∀ i : Fin e,
          codeComponentEquiv α hα hroots C (r • c) i =
            ringRCrtEquiv α hα hroots r i • codeComponentEquiv α hα hroots C c i := by
        intro i
        ext j
        change ringRCrtEquiv α hα hroots (r * c.1 j) i =
          ringRCrtEquiv α hα hroots r i * ringRCrtEquiv α hα hroots (c.1 j) i
        rw [map_mul, Pi.mul_apply]
      ext j
      simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
      apply (ringRCrtEquiv α hα hroots).injective
      ext i
      rw [map_mul, Pi.mul_apply, (ringRCrtEquiv α hα hroots).apply_symm_apply,
        (ringRCrtEquiv α hα hroots).apply_symm_apply, hsmul_comp i, map_smul,
        Pi.smul_apply, smul_eq_mul] }

private lemma spanFinrank_eq_of_free_equiv {R : Type*} [CommRing R] [StrongRankCondition R]
    {n k : ℕ} {C : TauCeti.LinearCode R (Fin n)} (e : C ≃ₗ[R] (Fin k → R)) :
    C.spanFinrank = k := by
  have _ : Module.Free R C := Module.Free.of_equiv e.symm
  rw [← Submodule.spanFinrank_top C, ← Module.finrank_eq_spanFinrank_of_free, e.finrank_eq,
    Module.finrank_fin_fun]

/-- **Theorem 10(1) (``, `main.tex:481-484`)**: if all CRT generator polynomials
$g_i(x)$ ($g_i \mid x^n - 1$) have the same degree $d$, then
$\mathcal{C} = \langle \sum_{i=1}^e \mu_i g_i(x)\rangle$ is free over $R_{e,q}$ of rank
$n - d$. -/
theorem theorem_10_part1_free [NeZero e] (α : Fin e → F) (hα : Function.Injective α)
    (hroots : ∀ i : Fin e, α i ^ e = 1) {n d : ℕ} [NeZero n] (g_i : Fin e → F[X])
    (hg_dvd : ∀ i : Fin e, g_i i ∣ X ^ n - 1) (hdeg : ∀ i : Fin e, (g_i i).natDegree = d) :
    let C := TauCeti.cyclicCodeOfGenPoly n ((polyRingRCrtEquiv α hα hroots).symm g_i)
    Module.Free (RingR F e) C ∧
      Nonempty (C ≃ₗ[RingR F e] (Fin (n - d) → RingR F e)) ∧
      C.spanFinrank = n - d := by
  let efree := cyclicCodeFreeEquiv α hα hroots g_i hg_dvd hdeg
  exact ⟨Module.Free.of_equiv efree.symm, ⟨efree⟩, spanFinrank_eq_of_free_equiv efree⟩

private noncomputable def crtIdempotentFixedSubmodule (α : Fin e → F) {n : ℕ}
    (C : TauCeti.LinearCode (RingR F e) (Fin n)) (k : Fin e) : Submodule F C where
  carrier := {c : C | crtIdempotent α k • c = c}
  zero_mem' := smul_zero _
  add_mem' {x y} hx hy := by
    change crtIdempotent α k • (x + y) = x + y
    rw [smul_add, hx, hy]
  smul_mem' a {x} hx := by
    change crtIdempotent α k • (a • x) = a • x
    rw [smul_comm, hx]

private noncomputable def crtIdempotentFixedEquivComponent [NeZero e] (α : Fin e → F)
    (hα : Function.Injective α) (hroots : ∀ i : Fin e, α i ^ e = 1) {n : ℕ}
    (C : TauCeti.LinearCode (RingR F e) (Fin n)) (k : Fin e) :
    crtIdempotentFixedSubmodule α C k ≃ₗ[F] componentCode α C k where
  toFun c := ⟨fun j ↦ ringRCrtEquiv α hα hroots (c.1.1 j) k, by
    have hc : c.1.1 ∈ directSumRingCode α hα hroots (componentCode α C) := by
      rw [directSumRingCode_componentCode]
      exact c.1.2
    exact (mem_directSumRingCode α hα hroots (componentCode α C) c.1.1).mp hc k⟩
  invFun s :=
    ⟨⟨fun j ↦ algebraMap F (RingR F e) (s.1 j) * crtIdempotent α k,
      (mem_componentCode α C k s.1).mp s.2⟩, by
      ext j
      change crtIdempotent α k * (algebraMap F (RingR F e) (s.1 j) * crtIdempotent α k) =
        algebraMap F (RingR F e) (s.1 j) * crtIdempotent α k
      rw [mul_left_comm, crtIdempotent_mul_self α hα hroots k]⟩
  left_inv c := by
    ext j
    have hc : crtIdempotent α k • c.1 = c.1 := c.2
    apply (ringRCrtEquiv α hα hroots).injective
    ext m
    by_cases hmk : k = m
    · subst hmk
      simp
    · have hj : crtIdempotent α k * c.1.1 j = c.1.1 j := congrFun (congrArg Subtype.val hc) j
      have h0 := congrArg (fun z ↦ ringRCrtEquiv α hα hroots z m) hj
      rw [map_mul, Pi.mul_apply, ringRCrtEquiv_crtIdempotent,
        ite_eq_right_iff.mpr fun h ↦ absurd h hmk, zero_mul] at h0
      simp [hmk, h0.symm]
  right_inv s := by ext j; simp
  map_add' _ _ := by ext j; simp
  map_smul' a _ := by ext j; simp [Algebra.smul_def]

private noncomputable def crtIdempotentFixedEquivFinsupp [NeZero e] (α : Fin e → F)
    (hα : Function.Injective α) (hroots : ∀ i : Fin e, α i ^ e = 1) {n : ℕ}
    (C : TauCeti.LinearCode (RingR F e) (Fin n)) {ι : Type*}
    (b : Module.Basis ι (RingR F e) C) (k : Fin e) :
    crtIdempotentFixedSubmodule α C k ≃ₗ[F] (ι →₀ F) where
  toFun c := Finsupp.mapRange (fun r ↦ ringRCrtEquiv α hα hroots r k) (by simp) (b.repr c.1)
  invFun u :=
    ⟨b.repr.symm (Finsupp.mapRange
        (fun a ↦ algebraMap F (RingR F e) a * crtIdempotent α k) (by simp) u), by
      change crtIdempotent α k • b.repr.symm _ = b.repr.symm _
      rw [← map_smul]
      congr 1
      ext t
      rw [Finsupp.smul_apply, smul_eq_mul, Finsupp.mapRange_apply, mul_left_comm,
        crtIdempotent_mul_self α hα hroots k]⟩
  left_inv c := by
    ext1
    apply b.repr.injective
    rw [b.repr.apply_symm_apply]
    ext t
    simp only [Finsupp.mapRange_apply]
    have hc : crtIdempotent α k • b.repr c.1 = b.repr c.1 := by
      rw [← map_smul, c.2]
    have ht : crtIdempotent α k * b.repr c.1 t = b.repr c.1 t := by
      simpa [Finsupp.smul_apply, smul_eq_mul] using DFunLike.congr_fun hc t
    apply (ringRCrtEquiv α hα hroots).injective
    ext m
    by_cases hmk : k = m
    · subst hmk
      simp
    · have h0 := congrArg (fun z ↦ ringRCrtEquiv α hα hroots z m) ht
      rw [map_mul, Pi.mul_apply, ringRCrtEquiv_crtIdempotent,
        ite_eq_right_iff.mpr fun h ↦ absurd h hmk, zero_mul] at h0
      simp [hmk, h0.symm]
  right_inv u := by
    ext t
    dsimp only
    rw [b.repr.apply_symm_apply]
    simp [Finsupp.mapRange_apply]
  map_add' c₁ c₂ := by
    ext t
    simp [Finsupp.mapRange_apply, map_add]
  map_smul' a c := by
    ext t
    have hsmul : b.repr (a • c.1) = algebraMap F (RingR F e) a • b.repr c.1 := by
      rw [← algebraMap_smul (RingR F e) a c.1, map_smul]
    simp [Finsupp.mapRange_apply, hsmul, Algebra.smul_def]

/-- **Theorem 10(2) (``, `main.tex:481-486`)**: if two CRT generator
polynomials $g_i(x), g_j(x)$ ($g_k \mid x^n - 1$) have distinct degrees, then
$\mathcal{C} = \langle \sum_{k=1}^e \mu_k g_k(x)\rangle$ is not a free $R_{e,q}$-module. -/
theorem theorem_10_part2_nonfree [NeZero e] (α : Fin e → F) (hα : Function.Injective α)
    (hroots : ∀ i : Fin e, α i ^ e = 1) {n : ℕ} [NeZero n] (g_i : Fin e → F[X])
    (hg_dvd : ∀ i : Fin e, g_i i ∣ X ^ n - 1)
    (hdeg_ne : ∃ i j : Fin e, (g_i i).natDegree ≠ (g_i j).natDegree) :
    ¬ Module.Free (RingR F e)
      (TauCeti.cyclicCodeOfGenPoly n ((polyRingRCrtEquiv α hα hroots).symm g_i)) := by
  intro hfree
  set C := TauCeti.cyclicCodeOfGenPoly n ((polyRingRCrtEquiv α hα hroots).symm g_i)
  let ι := Module.Free.ChooseBasisIndex (RingR F e) C
  let b : Module.Basis ι (RingR F e) C := Module.Free.chooseBasis (RingR F e) C
  have hfin : ∀ k : Fin e,
      n - (g_i k).natDegree = Module.finrank F (ι →₀ F) := fun k ↦ by
    have hcomp : componentCode α C k = TauCeti.cyclicCodeOfGenPoly n (g_i k) := by
      rw [componentCode_cyclicCodeOfGenPoly α hα hroots,
        (polyRingRCrtEquiv α hα hroots).apply_symm_apply]
    have h1 : Module.finrank F (crtIdempotentFixedSubmodule α C k) =
        Module.finrank F (componentCode α C k) :=
      (crtIdempotentFixedEquivComponent α hα hroots C k).finrank_eq
    have h2 : Module.finrank F (crtIdempotentFixedSubmodule α C k) =
        Module.finrank F (ι →₀ F) :=
      (crtIdempotentFixedEquivFinsupp α hα hroots C b k).finrank_eq
    rw [hcomp, TauCeti.finrank_cyclicCodeOfGenPoly (hg_dvd k)] at h1
    exact h1.symm.trans h2
  obtain ⟨i, j, hij⟩ := hdeg_ne
  have hi_le : (g_i i).natDegree ≤ n := TauCeti.natDegree_le_of_dvd_X_pow_sub_one (hg_dvd i)
  have hj_le : (g_i j).natDegree ≤ n := TauCeti.natDegree_le_of_dvd_X_pow_sub_one (hg_dvd j)
  have heq : n - (g_i i).natDegree = n - (g_i j).natDegree := (hfin i).trans (hfin j).symm
  omega

/-- **Existence of free and nontrivial non-free LCD cyclic codes over $R_{e,q}$
(`main.tex:488`)**: whenever $e \ge 2$, $n \ge 1$, and $u^e - 1$ splits into $e$ distinct roots in
$\mathbb{F}_q$, there exist both a free LCD cyclic code of rank $n$ and a nontrivial non-free LCD
cyclic code of length $n$ over $R_{e,q}$. -/
theorem exists_free_and_nonfree_isLCD_cyclic_ringR [Fintype F] {e n : ℕ} (he2 : 2 ≤ e)
    [NeZero e] (hn : 1 ≤ n) [NeZero n] (α : Fin e → F) (hα : Function.Injective α)
    (hroots : ∀ i : Fin e, α i ^ e = 1) :
    (∃ C_free : TauCeti.LinearCode (RingR F e) (Fin n),
      TauCeti.IsCyclicCode C_free ∧ Submodule.IsLCD C_free ∧
        Module.Free (RingR F e) C_free ∧ C_free.spanFinrank = n ∧
        Nat.card C_free = Fintype.card F ^ (e * n)) ∧
    (∃ C_nonfree : TauCeti.LinearCode (RingR F e) (Fin n),
      ⊥ < C_nonfree ∧ C_nonfree < ⊤ ∧ TauCeti.IsCyclicCode C_nonfree ∧
        Submodule.IsLCD C_nonfree ∧ ¬ Module.Free (RingR F e) C_nonfree ∧
        Nat.card C_nonfree = Fintype.card F ^ n) := by
  let g_free : Fin e → F[X] := fun _ ↦ 1
  let C_free := TauCeti.cyclicCodeOfGenPoly n ((polyRingRCrtEquiv α hα hroots).symm g_free)
  have hgf_dvd : ∀ i : Fin e, g_free i ∣ X ^ n - 1 := fun _ ↦ one_dvd _
  have hgf_deg : ∀ i : Fin e, (g_free i).natDegree = 0 := fun _ ↦ natDegree_one
  have hgf_cyc : TauCeti.IsCyclicCode C_free := by
    rw [isCyclicCode_iff_forall_component α hα hroots]
    intro i
    rw [componentCode_cyclicCodeOfGenPoly α hα hroots,
      (polyRingRCrtEquiv α hα hroots).apply_symm_apply]
    exact TauCeti.isCyclicCode_cyclicCodeOfGenPoly (hgf_dvd i)
  have hgf_lcd : Submodule.IsLCD C_free := by
    rw [corollary_4_1_lcd_cyclic_ringR α hα hroots g_free hgf_dvd]
    intro i
    refine ⟨Polynomial.isSelfReciprocalPoly_one, fun p _ hp hpd ↦ ?_⟩
    exact absurd (isUnit_of_dvd_one hpd) hp.not_isUnit
  have hgf_free := theorem_10_part1_free α hα hroots g_free hgf_dvd hgf_deg
  have hgf_card : Nat.card C_free = Fintype.card F ^ (e * n) := by
    rw [card_cyclic_ringR_eq α hα hroots C_free hgf_dvd fun i ↦ by
      rw [componentCode_cyclicCodeOfGenPoly α hα hroots,
        (polyRingRCrtEquiv α hα hroots).apply_symm_apply]]
    simp [g_free, Finset.sum_const, smul_eq_mul]
  let g_nf : Fin e → F[X] := fun i ↦ if i = 0 then 1 else X ^ n - 1
  let C_nf := TauCeti.cyclicCodeOfGenPoly n ((polyRingRCrtEquiv α hα hroots).symm g_nf)
  have hgnf_dvd : ∀ i : Fin e, g_nf i ∣ X ^ n - 1 := fun i ↦ by
    dsimp only [g_nf]
    split_ifs
    · exact one_dvd _
    · exact dvd_rfl
  have hgnf_cyc : TauCeti.IsCyclicCode C_nf := by
    rw [isCyclicCode_iff_forall_component α hα hroots]
    intro i
    rw [componentCode_cyclicCodeOfGenPoly α hα hroots,
      (polyRingRCrtEquiv α hα hroots).apply_symm_apply]
    exact TauCeti.isCyclicCode_cyclicCodeOfGenPoly (hgnf_dvd i)
  have hgnf_lcd : Submodule.IsLCD C_nf := by
    rw [corollary_4_1_lcd_cyclic_ringR α hα hroots g_nf hgnf_dvd]
    intro i
    dsimp only [g_nf]
    split_ifs
    · refine ⟨Polynomial.isSelfReciprocalPoly_one, fun p _ hp hpd ↦ ?_⟩
      exact absurd (isUnit_of_dvd_one hpd) hp.not_isUnit
    · exact ⟨Polynomial.isSelfReciprocalPoly_X_pow_sub_one n, fun _ _ _ _ ↦ rfl⟩
  let i0 : Fin e := 0
  let i1 : Fin e := ⟨1, by omega⟩
  have hi1_ne : i1 ≠ 0 := by
    intro h
    have hv := congrArg Fin.val h
    simp [i1] at hv
  have hdeg0 : (g_nf i0).natDegree = 0 := by
    dsimp only [g_nf, i0]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, natDegree_one]
  have hdeg1 : (g_nf i1).natDegree = n := by
    dsimp only [g_nf]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi1_ne, ← C_1,
      Polynomial.natDegree_X_pow_sub_C (1 : F)]
  have hgnf_nonfree : ¬ Module.Free (RingR F e) C_nf :=
    theorem_10_part2_nonfree α hα hroots g_nf hgnf_dvd ⟨i0, i1, by omega⟩
  have hcomp_nf : ∀ i : Fin e,
      componentCode α C_nf i = TauCeti.cyclicCodeOfGenPoly n (g_nf i) := fun i ↦ by
    rw [componentCode_cyclicCodeOfGenPoly α hα hroots,
      (polyRingRCrtEquiv α hα hroots).apply_symm_apply]
  have hbot_lt : ⊥ < C_nf := by
    refine bot_lt_iff_ne_bot.mpr fun h0 ↦ ?_
    have hc0 := congrArg (fun D ↦ Module.finrank F (componentCode α D i0)) h0
    have hbot_comp : componentCode α (⊥ : TauCeti.LinearCode (RingR F e) (Fin n)) i0 = ⊥ :=
      (eq_bot_iff_forall_componentCode_eq_bot α hα hroots ⊥).mp rfl i0
    rw [hcomp_nf i0, hbot_comp, TauCeti.finrank_cyclicCodeOfGenPoly (hgnf_dvd i0), hdeg0,
      Nat.sub_zero, finrank_bot] at hc0
    exact Nat.ne_of_gt hn hc0
  have hlt_top : C_nf < ⊤ := by
    refine lt_top_iff_ne_top.mpr fun htop ↦ ?_
    have hc1 := congrArg (fun D ↦ Module.finrank F (componentCode α D i1)) htop
    have htop_comp : componentCode α (⊤ : TauCeti.LinearCode (RingR F e) (Fin n)) i1 = ⊤ := by
      ext s
      simp [mem_componentCode]
    rw [hcomp_nf i1, htop_comp, TauCeti.finrank_cyclicCodeOfGenPoly (hgnf_dvd i1), hdeg1,
      Nat.sub_self, finrank_top, Module.finrank_fin_fun] at hc1
    exact Nat.ne_of_gt hn hc1.symm
  have hgnf_card : Nat.card C_nf = Fintype.card F ^ n := by
    rw [card_cyclic_ringR_eq α hα hroots C_nf hgnf_dvd hcomp_nf]
    have hsum : ∑ i : Fin e, (n - (g_nf i).natDegree) = n := by
      rw [Finset.sum_eq_single i0]
      · rw [hdeg0, Nat.sub_zero]
      · intro i _ hii0
        dsimp only [g_nf]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hii0, ← C_1,
          Polynomial.natDegree_X_pow_sub_C (1 : F), Nat.sub_self]
      · exact fun h ↦ absurd (Finset.mem_univ i0) h
    rw [hsum]
  exact ⟨⟨C_free, hgf_cyc, hgf_lcd, hgf_free.1, hgf_free.2.2, hgf_card⟩,
    ⟨C_nf, hbot_lt, hlt_top, hgnf_cyc, hgnf_lcd, hgnf_nonfree, hgnf_card⟩⟩

end FreeAndNonFreeLCD

end Papers.arxiv_2106_07962
