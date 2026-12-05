module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steven T. Dougherty, Joe Gildea, Adrian
   Korban, Adam M. Roberts, "Group LCD and Group Reversible LCD Codes", arXiv:2108.05056 (v1),
   https://arxiv.org/abs/2108.05056. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.Hull
public import PaperLib.InformationTheory.Coding.LCD
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Papers.arxiv_2108_05056.Defs
public import Papers.arxiv_2108_05056.GrayAndHull
public import TauCeti.InformationTheory.Coding.MinimumDistance.Basic
public import TauCeti.InformationTheory.Coding.Reindex

import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.Ring

/-!
# Reversible Group Codes, Reversible Group LCD Codes, and Concrete Realizations

This module formalizes Sections 5 and 6 of Dougherty, Gildea, Korban, and Roberts
(`arXiv:2108.05056v1`):

1. **Reversible group listing and left $G$-code reversibility (Theorem 5.1)**:
   given a subgroup $H \le G$ of index $2$, an enumeration $h : \mathrm{Fin}\,\ell \simeq H$, and
   an element $\beta \notin H$ with $\beta^2 = 1$, `reversibleGroupListing` orders $G$ as
   $\{h_0, \dots, h_{\ell-1}, \beta h_{\ell-1}, \dots, \beta h_0\}$ (`Fin (2 * ℓ) ≃ G`), satisfying
   $\beta^{-1} L(i) = L(i.\mathrm{rev})$. Consequently, reindexing any left $G$-code (and in
   particular any group code $C(v)$) along `reversibleGroupListing` yields a reversible code
   (`isReversible_reindex_of_isLeftGCode`, `isReversible_reindex_groupCode`).
2. **Reversible group LCD codes (Theorem 5.2 counterexample and sharp repair)**:
   `theorem5_2_counterexample` constructs an explicit counterexample over $\mathbb{F}_2 D_4$,
   and `reversibleLCD_map_funCongrLeft_of_isLCD` / `reversibleLCD_of_isLCD` prove the sharp
   corrected statement: whenever $C(v)$ is LCD, reindexing $C(v)$ along `reversibleGroupListing`
   produces a reversible LCD code.
3. **Gray images of reversible codes over $R_k$ (Theorem 5.3)**:
   `grayCodeImage_isReversibleOfIndex`, `grayCodeImage_isReversibleOfIndex_and_isLCD`, and
   `grayCodeImage_groupCode_isReversibleOfIndex_and_isLCD` prove that the coordinatewise Gray
   image $\phi_k(C)$ of any reversible (resp. reversible LCD) linear code
   $C \le (\mathrm{Fin}\,s \to R_k)$ is a binary reversible (resp. reversible LCD) code of index
   $2^k$.
4. **Dihedral reversible listing and concrete binary realizations (Section 6, Equation (13),
   Tables 1, 14, and 15)**:
   `dihedralReversibleListing` specializes `reversibleGroupListing` to $D_{2n}$ (`DihedralGroup n`)
   with rotation subgroup $\{r(i)\}$ and reflection $\beta = \mathrm{sr}(0)$, matching
   Equation (13). Over $\mathbb{F}_2$, `isLCD_groupCode_subgroupSum_zmod2` shows that every
   odd-order subgroup $K \le G$ produces complementary symmetric idempotents $e_K$ and $1 + e_K$
   generating group LCD codes, yielding the concrete codes in Table 1 ($C_{28}$: $[28, 4, 7]$ and
   $[28, 24, 2]$), Table 14 ($D_{22}$: $[22, 2, 11]$ and $[22, 20, 2]$), and Table 15 ($D_{24}$:
   $[24, 8, 3]$ and $[24, 16, 2]$).

## Main declarations

* `reversibleGroupListing`, `reversibleGroupListing_lt`, `reversibleGroupListing_ge`,
  `reversibleGroupListing_rev`.
* `isReversible_map_funCongrLeft_of_isLeftGCode`, `isReversible_reindex_of_isLeftGCode`,
  `isReversible_map_funCongrLeft_groupCode`, `isReversible_reindex_groupCode`.
* `kleinFourAllOnes`, `theorem5_2_counterexample`, `reversibleLCD_map_funCongrLeft_of_isLCD`,
  `reversibleLCD_of_isLCD`.
* `grayCodeImage_isReversibleOfIndex`, `grayCodeImage_isReversibleOfIndex_and_isLCD`,
  `grayCodeImage_groupCode_isReversibleOfIndex_and_isLCD`.
* `dihedralRotationSubgroup`, `dihedralReversibleListing`,
  `dihedralReversibleListing_eq_reversibleGroupListing`, `isReversible_reindex_dihedralGroupCode`.
* `isLCD_groupCode_of_isSymmetricIdempotent`, `subgroupSum`, `isLCD_groupCode_subgroupSum_zmod2`,
  `finrank_groupCode_subgroupSum`, `hammingMinDist_groupCode_subgroupSum`,
  `finrank_groupCode_one_add_subgroupSum`, `hammingMinDist_groupCode_one_add_subgroupSum`.
* Concrete realizations: `table1_c28_code1_params`, `table1_c28_code2_params`,
  `table14_d22_code1_params`, `table14_d22_code2_params`, `table15_d24_code1_params`,
  `table15_d24_code2_params`.

## Source correspondence

* `main.tex` (`arXiv:2108.05056v1`):
  * Section 5, Theorem 5.1 (``, L480–484):
    `reversibleGroupListing`, `isReversible_reindex_of_isLeftGCode`,
    `isReversible_reindex_groupCode`.
  * Section 5, Theorem 5.2 (``, L488–495):
    `theorem5_2_counterexample`, `reversibleLCD_of_isLCD`.
  * Section 5, Theorem 5.3 (L499–510):
    `grayCodeImage_isReversibleOfIndex`, `grayCodeImage_isReversibleOfIndex_and_isLCD`.
  * Section 6.2, Equation (13) (``, L733–736):
    `dihedralReversibleListing`, `isReversible_reindex_dihedralGroupCode`.
  * Section 6.1, Table 1 (``, L523–533) and Section 6.2, Tables 14–15
    (``, ``, L741–766):
    `isLCD_groupCode_subgroupSum_zmod2` and `table{1,14,15}_*_params`.

## Formalization Notes

* **Section 5, Theorem 5.2 (``, `main.tex` L488–495)**:
  The paper states that if $v \in RG$ satisfies $v = v^T$ and $G$ is listed in the reversible
  order of Theorem 5.1, then $C(v)$ is automatically a non-trivial reversible LCD code of
  index $1$, citing Theorem 3.1 (``) for reversibility and Theorem 5.1
  (``) for the LCD property. In fact, Theorem 5.1 gives reversibility,
  while Theorem 3.1 establishes only the one-way implication "$C(v)$ non-trivial LCD $\implies
  v = v^T$" (which Section 3 itself notes is not a biconditional). Over $\mathbb{F}_2 D_4$
  (`DihedralGroup 2`), the all-ones element $v = \sum_{g \in D_4} g$ satisfies $v = v^T$ and
  $C(v) \neq \{0\}$, yet $C(v) = \mathrm{span}_{\mathbb{F}_2}\{(1,1,1,1)\}$ is
  self-orthogonal and hence not LCD (`theorem5_2_counterexample`). Adding the hypothesis that
  $C(v)$ is LCD gives the true statement (`reversibleLCD_of_isLCD`).
* **Section 5, Theorem 5.3 (`main.tex` L499–510)**:
  Because Theorem 5.3 invokes Theorem 5.2 (``), its LCD and non-triviality
  conclusions inherit the same missing LCD hypothesis on $C(v)$ (for instance, $v = \sum_{g \in D_4}
  g \in R_k D_4$ has $v = v^T$ and $C(v) \neq \{0\}$, while $\phi_k(C(v))$ is not LCD). The
  reversibility of index $2^k$ holds unconditionally whenever $C(v)$ is reversible
  (`grayCodeImage_isReversibleOfIndex`).
-/

public section

open scoped Matrix

namespace Papers.arxiv_2108_05056

/-! ### 1. Reversible group listing and Theorem 5.1 (`ReversibleGcode`) -/

section ReversibleListing

private lemma index_two_coset_dichotomy {G : Type*} [Group G] {H : Subgroup G}
    (hIndex : H.index = 2) {β : G} (hβH : β ∉ H) (g : G) :
    g ∈ H ∨ β⁻¹ * g ∈ H := by
  have hcard : Nat.card (G ⧸ H) = 2 := by
    rw [← Subgroup.index_eq_card]
    exact hIndex
  have : Finite (G ⧸ H) := Nat.finite_of_card_ne_zero (by omega)
  let : Fintype (G ⧸ H) := Fintype.ofFinite (G ⧸ H)
  let : DecidableEq (G ⧸ H) := Classical.decEq _
  have hne : (QuotientGroup.mk β : G ⧸ H) ≠ QuotientGroup.mk 1 := by
    intro heq
    apply hβH
    exact H.inv_mem_iff.mp (by simpa only [mul_one] using QuotientGroup.eq.mp heq)
  have huniv : ({(QuotientGroup.mk 1 : G ⧸ H), QuotientGroup.mk β} : Finset (G ⧸ H)) =
      Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_pair hne.symm, Fintype.card_eq_nat_card, hcard]
  have hmem : (QuotientGroup.mk g : G ⧸ H) ∈
      ({(QuotientGroup.mk 1 : G ⧸ H), QuotientGroup.mk β} : Finset (G ⧸ H)) := by
    rw [huniv]
    exact Finset.mem_univ _
  rcases Finset.mem_insert.mp hmem with h1 | h2
  · left
    exact H.inv_mem_iff.mp (by simpa only [mul_one] using QuotientGroup.eq.mp h1)
  · right
    rw [Finset.mem_singleton] at h2
    exact QuotientGroup.eq.mp h2.symm

private lemma beta_mul_notMem_of_mem {G : Type*} [Group G] {H : Subgroup G}
    {β : G} (hβH : β ∉ H) {h : G} (hh : h ∈ H) :
    β * h ∉ H := by
  intro hmem
  exact hβH ((H.mul_mem_cancel_right hh).mp hmem)

/-- The reversible listing `Fin (2 * ℓ) ≃ G` associated to a subgroup `H ≤ G` of index `2`,
an enumeration `hH : Fin ℓ ≃ H`, and an element `β ∉ H`.
Indices `i < ℓ` enumerate `H` as `hH ⟨i, _⟩`, and indices `ℓ ≤ i` enumerate the coset `β H` in
reverse order as `β * hH ⟨2 * ℓ - 1 - i, _⟩`. -/
noncomputable def reversibleGroupListing {G : Type*} [Group G] {ℓ : ℕ}
    (H : Subgroup G) (hIndex : H.index = 2) (hH : Fin ℓ ≃ H)
    (β : G) (hβH : β ∉ H) :
    Fin (2 * ℓ) ≃ G where
  toFun i :=
    if hi : i.val < ℓ then
      (hH ⟨i.val, hi⟩ : G)
    else
      β * (hH ⟨2 * ℓ - 1 - i.val, by omega⟩ : G)
  invFun g :=
    let : DecidablePred (· ∈ H) := Classical.decPred _
    if hg : g ∈ H then
      ⟨(hH.symm ⟨g, hg⟩).val, by omega⟩
    else
      have hβg : β⁻¹ * g ∈ H := (index_two_coset_dichotomy hIndex hβH g).resolve_left hg
      ⟨2 * ℓ - 1 - (hH.symm ⟨β⁻¹ * g, hβg⟩).val, by omega⟩
  left_inv i := by
    let : DecidablePred (· ∈ H) := Classical.decPred _
    dsimp only
    split_ifs with hi hg hg2
    · ext
      simp
    · exact absurd (hH ⟨i.val, hi⟩).2 hg
    · exact absurd hg2 (beta_mul_notMem_of_mem hβH (hH ⟨2 * ℓ - 1 - i.val, by omega⟩).2)
    · have hcancel : β⁻¹ * (β * (hH ⟨2 * ℓ - 1 - i.val, by omega⟩ : G)) =
          (hH ⟨2 * ℓ - 1 - i.val, by omega⟩ : G) :=
        inv_mul_cancel_left β _
      have hsub : (⟨β⁻¹ * (β * (hH ⟨2 * ℓ - 1 - i.val, by omega⟩ : G)),
          (index_two_coset_dichotomy hIndex hβH _).resolve_left hg2⟩ : H) =
          hH ⟨2 * ℓ - 1 - i.val, by omega⟩ :=
        Subtype.ext hcancel
      ext
      simp only [hsub, Equiv.symm_apply_apply]
      omega
  right_inv g := by
    let : DecidablePred (· ∈ H) := Classical.decPred _
    dsimp only
    split_ifs with hg hlt hlt2
    · have hj : (⟨(hH.symm ⟨g, hg⟩).val, hlt⟩ : Fin ℓ) = hH.symm ⟨g, hg⟩ := rfl
      simp [hj]
    · exact absurd (hH.symm ⟨g, hg⟩).2 hlt
    · dsimp only at hlt2
      omega
    · have hidx : (⟨2 * ℓ - 1 - (2 * ℓ - 1 - (hH.symm ⟨β⁻¹ * g,
          (index_two_coset_dichotomy hIndex hβH g).resolve_left hg⟩).val),
          by omega⟩ : Fin ℓ) =
          hH.symm ⟨β⁻¹ * g, (index_two_coset_dichotomy hIndex hβH g).resolve_left hg⟩ := by
        ext
        dsimp only
        omega
      rw [hidx, Equiv.apply_symm_apply]
      exact mul_inv_cancel_left β g

/-- Evaluation of `reversibleGroupListing` on the first half `i < ℓ`. -/
@[simp]
theorem reversibleGroupListing_lt {G : Type*} [Group G] {ℓ : ℕ}
    (H : Subgroup G) (hIndex : H.index = 2) (hH : Fin ℓ ≃ H)
    (β : G) (hβH : β ∉ H) (i : Fin (2 * ℓ)) (hi : i.val < ℓ) :
    reversibleGroupListing H hIndex hH β hβH i = (hH ⟨i.val, hi⟩ : G) := by
  simp [reversibleGroupListing, hi]

/-- Evaluation of `reversibleGroupListing` on the second half `ℓ ≤ i`. -/
@[simp]
theorem reversibleGroupListing_ge {G : Type*} [Group G] {ℓ : ℕ}
    (H : Subgroup G) (hIndex : H.index = 2) (hH : Fin ℓ ≃ H)
    (β : G) (hβH : β ∉ H) (i : Fin (2 * ℓ)) (hi : ℓ ≤ i.val) :
    reversibleGroupListing H hIndex hH β hβH i =
      β * (hH ⟨2 * ℓ - 1 - i.val, by omega⟩ : G) := by
  have hnot : ¬ (i.val < ℓ) := by omega
  simp [reversibleGroupListing, hnot]

/-- Key reversal involution property of `reversibleGroupListing`: left multiplication by `β⁻¹`
reverses the index `i ↦ i.rev`. -/
theorem reversibleGroupListing_rev {G : Type*} [Group G] {ℓ : ℕ}
    (H : Subgroup G) (hIndex : H.index = 2) (hH : Fin ℓ ≃ H)
    (β : G) (hβH : β ∉ H) (hβ2 : β * β = 1) (i : Fin (2 * ℓ)) :
    β⁻¹ * reversibleGroupListing H hIndex hH β hβH i =
      reversibleGroupListing H hIndex hH β hβH i.rev := by
  have hβinv : β⁻¹ = β := inv_eq_of_mul_eq_one_right hβ2
  by_cases hi : i.val < ℓ
  · have hrev : ℓ ≤ i.rev.val := by
      rw [Fin.val_rev]
      omega
    rw [reversibleGroupListing_lt H hIndex hH β hβH i hi,
      reversibleGroupListing_ge H hIndex hH β hβH i.rev hrev, hβinv]
    have hfin : (⟨2 * ℓ - 1 - i.rev.val, by omega⟩ : Fin ℓ) = ⟨i.val, hi⟩ := by
      ext
      dsimp only
      rw [Fin.val_rev]
      omega
    rw [hfin]
  · have hge : ℓ ≤ i.val := by omega
    have hrev : i.rev.val < ℓ := by
      rw [Fin.val_rev]
      omega
    rw [reversibleGroupListing_ge H hIndex hH β hβH i hge,
      reversibleGroupListing_lt H hIndex hH β hβH i.rev hrev,
      inv_mul_cancel_left]
    have hfin : (⟨i.rev.val, hrev⟩ : Fin ℓ) = ⟨2 * ℓ - 1 - i.val, by omega⟩ := by
      ext
      dsimp only
      rw [Fin.val_rev]
      omega
    rw [hfin]

/-- **Theorem 5.1 (`ReversibleGcode`, general commutative ring)**: reindexing any left `G`-code
over a commutative ring `R` along `reversibleGroupListing` yields a reversible linear code of
index `1`. -/
theorem isReversible_map_funCongrLeft_of_isLeftGCode {R G : Type*} [CommRing R] [Group G]
    {ℓ : ℕ} (H : Subgroup G) (hIndex : H.index = 2) (hH : Fin ℓ ≃ H)
    (β : G) (hβH : β ∉ H) (hβ2 : β * β = 1)
    {C : TauCeti.LinearCode R G} (hC : IsLeftGCode C) :
    IsReversible
      (C.map (LinearEquiv.funCongrLeft R R
        (reversibleGroupListing H hIndex hH β hβH)).toLinearMap) := by
  rw [isLeftGCode_iff] at hC
  rw [isReversible_iff]
  intro c hc
  rw [Submodule.mem_map] at hc ⊢
  rcases hc with ⟨w, hwC, rfl⟩
  have hw' : (fun h ↦ w (β⁻¹ * h)) ∈ C := hC β w hwC
  refine ⟨fun h ↦ w (β⁻¹ * h), hw', ?_⟩
  ext i
  simp only [LinearEquiv.coe_coe, LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply,
    reversibleGroupListing_rev H hIndex hH β hβH hβ2]

/-- **Theorem 5.1 (`ReversibleGcode`, over a field)**: reindexing any left `G`-code `C` along
`reversibleGroupListing` yields a reversible linear code `TauCeti.reindex C (...)`. -/
theorem isReversible_reindex_of_isLeftGCode {F G : Type*} [Field F] [Group G]
    {ℓ : ℕ} (H : Subgroup G) (hIndex : H.index = 2) (hH : Fin ℓ ≃ H)
    (β : G) (hβH : β ∉ H) (hβ2 : β * β = 1)
    {C : TauCeti.LinearCode F G} (hC : IsLeftGCode C) :
    IsReversible (TauCeti.reindex C (reversibleGroupListing H hIndex hH β hβH)) := by
  rw [TauCeti.reindex_def]
  exact isReversible_map_funCongrLeft_of_isLeftGCode H hIndex hH β hβH hβ2 hC

/-- Corollary of Theorem 5.1 for `groupCode v` over any commutative ring `R`. -/
theorem isReversible_map_funCongrLeft_groupCode {R G : Type*} [CommRing R] [Group G]
    {ℓ : ℕ} (H : Subgroup G) (hIndex : H.index = 2) (hH : Fin ℓ ≃ H)
    (β : G) (hβH : β ∉ H) (hβ2 : β * β = 1) (v : MonoidAlgebra R G) :
    IsReversible
      ((groupCode v).map (LinearEquiv.funCongrLeft R R
        (reversibleGroupListing H hIndex hH β hβH)).toLinearMap) :=
  isReversible_map_funCongrLeft_of_isLeftGCode H hIndex hH β hβH hβ2
    (isLeftGCode_groupCode v)

/-- Corollary of Theorem 5.1 for `groupCode v` over any field `F`. -/
theorem isReversible_reindex_groupCode {F G : Type*} [Field F] [Group G]
    {ℓ : ℕ} (H : Subgroup G) (hIndex : H.index = 2) (hH : Fin ℓ ≃ H)
    (β : G) (hβH : β ∉ H) (hβ2 : β * β = 1) (v : MonoidAlgebra F G) :
    IsReversible
      (TauCeti.reindex (groupCode v) (reversibleGroupListing H hIndex hH β hβH)) :=
  isReversible_reindex_of_isLeftGCode H hIndex hH β hβH hβ2
    (isLeftGCode_groupCode v)

end ReversibleListing

/-! ### 2. Theorem 5.2 (`RevLCDThm1`): counterexample and sharp repair -/

section Theorem52

/-- The all-ones element $v = \sum_{g \in D_4} g \in \mathbb{F}_2 D_4$ (`DihedralGroup 2`). -/
noncomputable def kleinFourAllOnes : MonoidAlgebra (ZMod 2) (DihedralGroup 2) :=
  ∑ g : DihedralGroup 2, MonoidAlgebra.single g (1 : ZMod 2)

private lemma kleinFour_inv_eq_self (g : DihedralGroup 2) : g⁻¹ = g := by
  rcases g with i | i
  · fin_cases i <;> rfl
  · rfl

private lemma coeff_finset_sum {R G ι : Type*} [Semiring R] (s : Finset ι)
    (f : ι → MonoidAlgebra R G) (g : G) :
    (∑ i ∈ s, f i).coeff g = ∑ i ∈ s, (f i).coeff g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, MonoidAlgebra.coeff_add,
      Finsupp.add_apply, ih]

private lemma kleinFourAllOnes_coeff (g : DihedralGroup 2) :
    kleinFourAllOnes.coeff g = 1 := by
  classical
  rw [kleinFourAllOnes, coeff_finset_sum]
  simp only [MonoidAlgebra.coeff_single, Finsupp.single_apply, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]

private lemma orderOf_kleinFour_r1 :
    orderOf (DihedralGroup.r (1 : ZMod 2)) = 2 := by
  rw [orderOf_eq_iff (by omega)]
  refine ⟨by rw [DihedralGroup.r_pow]; decide, fun m hm2 hm0 ↦ ?_⟩
  interval_cases m
  intro h
  injection h with h1
  exact absurd h1 (by decide)

private lemma kleinFour_rotSubgroup_index :
    (Subgroup.zpowers (DihedralGroup.r (1 : ZMod 2))).index = 2 := by
  have hcard : Fintype.card (Subgroup.zpowers (DihedralGroup.r (1 : ZMod 2))) = 2 := by
    rw [Fintype.card_zpowers, orderOf_kleinFour_r1]
  have hidx := Subgroup.index_mul_card (Subgroup.zpowers (DihedralGroup.r (1 : ZMod 2)))
  rw [Subgroup.index_eq_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, DihedralGroup.card, hcard] at hidx
  rw [Subgroup.index_eq_card, Nat.card_eq_fintype_card]
  omega

private noncomputable def kleinFour_rotEquiv :
    Fin 2 ≃ Subgroup.zpowers (DihedralGroup.r (1 : ZMod 2)) :=
  (Fintype.equivFinOfCardEq (by rw [Fintype.card_zpowers, orderOf_kleinFour_r1])).symm

private lemma kleinFour_sr0_notMem :
    DihedralGroup.sr (0 : ZMod 2) ∉ Subgroup.zpowers (DihedralGroup.r (1 : ZMod 2)) := by
  rw [Subgroup.mem_zpowers_iff]
  rintro ⟨k, hk⟩
  rw [DihedralGroup.r_one_zpow] at hk
  cases hk

/-- **Counterexample to Theorem 5.2 (``)**:
over $\mathbb{F}_2$ and $D_4 = \mathrm{DihedralGroup}\,2$ (order $4 = 2 \cdot 2$), the element
$v = \sum_{g \in D_4} g$ satisfies $v = v^T$ and $C(v) \neq \{0\}$, yet neither $C(v)$ nor its
reindexing along `reversibleGroupListing` is an LCD code. -/
theorem theorem5_2_counterexample :
    ∃ (hIndex : (Subgroup.zpowers (DihedralGroup.r (1 : ZMod 2))).index = 2)
      (hH : Fin 2 ≃ Subgroup.zpowers (DihedralGroup.r (1 : ZMod 2)))
      (hβH : DihedralGroup.sr (0 : ZMod 2) ∉ Subgroup.zpowers (DihedralGroup.r (1 : ZMod 2))),
      DihedralGroup.sr (0 : ZMod 2) * DihedralGroup.sr (0 : ZMod 2) = 1 ∧
        groupRingTranspose kleinFourAllOnes = kleinFourAllOnes ∧
        groupCode kleinFourAllOnes ≠ ⊥ ∧
        ¬ (groupCode kleinFourAllOnes).IsLCD ∧
        ¬ (TauCeti.reindex (groupCode kleinFourAllOnes)
          (reversibleGroupListing (Subgroup.zpowers (DihedralGroup.r (1 : ZMod 2)))
            hIndex hH (DihedralGroup.sr 0) hβH)).IsLCD := by
  refine ⟨kleinFour_rotSubgroup_index, kleinFour_rotEquiv, kleinFour_sr0_notMem,
    DihedralGroup.sr_mul_self 0, ?_⟩
  let L := reversibleGroupListing (Subgroup.zpowers (DihedralGroup.r (1 : ZMod 2)))
    kleinFour_rotSubgroup_index kleinFour_rotEquiv (DihedralGroup.sr 0)
    kleinFour_sr0_notMem
  have hsymm : groupRingTranspose kleinFourAllOnes = kleinFourAllOnes := by
    ext g
    rw [groupRingTranspose_coeff, kleinFour_inv_eq_self]
  have hrow1 : sigmaMatrix kleinFourAllOnes 1 = fun _ ↦ (1 : ZMod 2) := by
    ext h
    rw [sigmaMatrix_apply, kleinFourAllOnes_coeff]
  have hmem1 : (fun _ : DihedralGroup 2 ↦ (1 : ZMod 2)) ∈ groupCode kleinFourAllOnes := by
    rw [← hrow1, groupCode_def]
    exact Submodule.subset_span ⟨1, rfl⟩
  have hne : groupCode kleinFourAllOnes ≠ ⊥ := by
    intro hbot
    rw [hbot, Submodule.mem_bot] at hmem1
    exact one_ne_zero (congrFun hmem1 1)
  have horth : (fun _ : DihedralGroup 2 ↦ (1 : ZMod 2)) ∈
      (groupCode kleinFourAllOnes).euclideanDual := by
    rw [Submodule.mem_euclideanDual]
    intro x hx
    rw [groupCode_def] at hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      rcases hy with ⟨g, rfl⟩
      have hrowg : sigmaMatrix kleinFourAllOnes g = fun _ ↦ (1 : ZMod 2) := by
        ext h
        rw [sigmaMatrix_apply, kleinFourAllOnes_coeff]
      rw [hrowg, dotProduct]
      simp only [mul_one, Finset.sum_const, Finset.card_univ, DihedralGroup.card, nsmul_eq_mul]
      decide
    | zero =>
      simp only [zero_dotProduct]
    | add x₁ x₂ _ _ ih₁ ih₂ =>
      rw [add_dotProduct, ih₁, ih₂, add_zero]
    | smul r x₁ _ ih =>
      rw [smul_dotProduct, ih, smul_zero]
  have hnotLCD : ¬ (groupCode kleinFourAllOnes).IsLCD := by
    intro hLCD
    have hzero := hLCD.eq_zero_of_mem_of_mem_euclideanDual hmem1 horth
    exact one_ne_zero (congrFun hzero 1)
  have hnotLCD_reindex : ¬ (TauCeti.reindex (groupCode kleinFourAllOnes) L).IsLCD := by
    rwa [TauCeti.isLCD_reindex_iff]
  exact ⟨hsymm, hne, hnotLCD, hnotLCD_reindex⟩

/-- **Sharp repair of Theorem 5.2 (``, over any commutative ring `R`)**:
when `groupCode v` is an LCD code over a commutative ring `R` (such as $R_k$), reindexing
`groupCode v` along `reversibleGroupListing` produces a code that is both reversible
(`IsReversible`) and LCD (`.IsLCD`). -/
theorem reversibleLCD_map_funCongrLeft_of_isLCD {R G : Type*} [CommRing R] [Group G]
    [Fintype G] {ℓ : ℕ} (H : Subgroup G) (hIndex : H.index = 2) (hH : Fin ℓ ≃ H)
    (β : G) (hβH : β ∉ H) (hβ2 : β * β = 1)
    {v : MonoidAlgebra R G} (hLCD : (groupCode v).IsLCD) :
    let L := reversibleGroupListing H hIndex hH β hβH
    let C := (groupCode v).map (LinearEquiv.funCongrLeft R R L).toLinearMap
    IsReversible C ∧ C.IsLCD := by
  intro L C
  refine ⟨isReversible_map_funCongrLeft_groupCode H hIndex hH β hβH hβ2 v, ?_⟩
  have heq : LinearEquiv.funCongrLeft R R L = LinearEquiv.funCongrLeft R R L.symm.symm := rfl
  dsimp only [C]
  rw [heq]
  exact (Submodule.isLCD_map_funCongrLeft_iff (groupCode v) L.symm).mpr hLCD

/-- **Sharp repair of Theorem 5.2 (``)**:
when `groupCode v` is an LCD code over a field `F`, reindexing `groupCode v` along
`reversibleGroupListing` produces a code that is both reversible (`IsReversible`) and LCD
(`.IsLCD`). -/
theorem reversibleLCD_of_isLCD {F G : Type*} [Field F] [Group G] [Fintype G]
    {ℓ : ℕ} (H : Subgroup G) (hIndex : H.index = 2) (hH : Fin ℓ ≃ H)
    (β : G) (hβH : β ∉ H) (hβ2 : β * β = 1)
    {v : MonoidAlgebra F G} (hLCD : (groupCode v).IsLCD) :
    IsReversible (TauCeti.reindex (groupCode v) (reversibleGroupListing H hIndex hH β hβH)) ∧
      (TauCeti.reindex (groupCode v) (reversibleGroupListing H hIndex hH β hβH)).IsLCD :=
  ⟨isReversible_reindex_groupCode H hIndex hH β hβH hβ2 v,
    (TauCeti.isLCD_reindex_iff (groupCode v) _).mpr hLCD⟩

end Theorem52

/-! ### 3. Theorem 5.3: Gray image reversibility of index $2^k$ -/

section Theorem53

/-- **Theorem 5.3 (reversibility of Gray image)**: for any $k, s \in \mathbb{N}$ and any
reversible linear code $C \le (\mathrm{Fin}\,s \to R_k)$, its coordinatewise binary Gray image
`grayCodeImage k C` is reversible of index $2^k$. -/
theorem grayCodeImage_isReversibleOfIndex (k s : ℕ)
    {C : TauCeti.LinearCode (RingRk k) (Fin s)} (hC : IsReversible C) :
    IsReversibleOfIndex (2 ^ k) (grayCodeImage k C) := by
  rw [isReversible_iff] at hC
  rw [isReversibleOfIndex_iff]
  intro w hw
  rw [mem_grayCodeImage_iff] at hw ⊢
  rcases hw with ⟨c, hcC, hcw⟩
  have hc' : (fun i ↦ c i.rev) ∈ C := hC c hcC
  refine ⟨fun i ↦ c i.rev, hc', fun i j ↦ ?_⟩
  exact hcw i.rev j

/-- Combined reversibility of index $2^k$ and LCD property for `grayCodeImage k C` whenever
$C \le (\mathrm{Fin}\,s \to R_k)$ is reversible and LCD. -/
theorem grayCodeImage_isReversibleOfIndex_and_isLCD (k s : ℕ)
    {C : TauCeti.LinearCode (RingRk k) (Fin s)} (hC : IsReversible C) (hLCD : C.IsLCD) :
    IsReversibleOfIndex (2 ^ k) (grayCodeImage k C) ∧ (grayCodeImage k C).IsLCD :=
  ⟨grayCodeImage_isReversibleOfIndex k s hC, (isLCD_grayCodeImage_iff k C).mpr hLCD⟩

/-- **Sharp repair of Theorem 5.3 (`main.tex` L499–510)**:
given $v \in R_k G$ such that $C(v)$ is LCD and $G$ is ordered by `reversibleGroupListing`,
the binary Gray image $\phi_k(C(v))$ of the reindexed group code is a reversible LCD code of
index $2^k$. -/
theorem grayCodeImage_groupCode_isReversibleOfIndex_and_isLCD (k : ℕ)
    {G : Type*} [Group G] [Fintype G] {ℓ : ℕ}
    (H : Subgroup G) (hIndex : H.index = 2) (hH : Fin ℓ ≃ H)
    (β : G) (hβH : β ∉ H) (hβ2 : β * β = 1)
    {v : MonoidAlgebra (RingRk k) G} (hLCD : (groupCode v).IsLCD) :
    let L := reversibleGroupListing H hIndex hH β hβH
    let C := (groupCode v).map (LinearEquiv.funCongrLeft (RingRk k) (RingRk k) L).toLinearMap
    IsReversibleOfIndex (2 ^ k) (grayCodeImage k C) ∧ (grayCodeImage k C).IsLCD := by
  intro L C
  have ⟨hrev, hLCD'⟩ := reversibleLCD_map_funCongrLeft_of_isLCD H hIndex hH β hβH hβ2 hLCD
  exact grayCodeImage_isReversibleOfIndex_and_isLCD k (2 * ℓ) hrev hLCD'

end Theorem53

/-! ### 4. Section 6: Dihedral reversible listing (Equation (13)) -/

section DihedralListing

/-- The rotation subgroup $\{r(i) \mid i \in \mathrm{ZMod}\,n\} \le \mathrm{DihedralGroup}\,n$. -/
def dihedralRotationSubgroup (n : ℕ) : Subgroup (DihedralGroup n) where
  carrier := Set.range DihedralGroup.r
  mul_mem' := by
    rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩
    exact ⟨i + j, rfl⟩
  one_mem' := ⟨0, rfl⟩
  inv_mem' := by
    rintro _ ⟨i, rfl⟩
    exact ⟨-i, rfl⟩

@[simp]
theorem mem_dihedralRotationSubgroup_iff {n : ℕ} {g : DihedralGroup n} :
    g ∈ dihedralRotationSubgroup n ↔ ∃ i : ZMod n, DihedralGroup.r i = g :=
  Iff.rfl

private noncomputable def dihedralRotationEquiv (n : ℕ) [NeZero n] :
    Fin n ≃ dihedralRotationSubgroup n where
  toFun i := ⟨DihedralGroup.r (i.val : ZMod n), ⟨(i.val : ZMod n), rfl⟩⟩
  invFun h :=
    ⟨(ZMod.val (Classical.choose h.2)), ZMod.val_lt _⟩
  left_inv i := by
    ext
    dsimp only
    have hspec : DihedralGroup.r (Classical.choose (⟨DihedralGroup.r (i.val : ZMod n),
        ⟨(i.val : ZMod n), rfl⟩⟩ : dihedralRotationSubgroup n).2) =
        DihedralGroup.r (i.val : ZMod n) :=
      Classical.choose_spec (⟨DihedralGroup.r (i.val : ZMod n),
        ⟨(i.val : ZMod n), rfl⟩⟩ : dihedralRotationSubgroup n).2
    injection hspec with hval
    rw [hval, ZMod.val_natCast_of_lt i.isLt]
  right_inv h := by
    ext
    dsimp only
    rw [ZMod.natCast_zmod_val]
    exact Classical.choose_spec h.2

private lemma dihedralRotationSubgroup_natCard (n : ℕ) [NeZero n] :
    Nat.card (dihedralRotationSubgroup n) = n :=
  (Nat.card_congr (dihedralRotationEquiv n)).symm.trans
    (Nat.card_eq_fintype_card.trans (Fintype.card_fin n))

private lemma dihedralRotationSubgroup_index (n : ℕ) [NeZero n] :
    (dihedralRotationSubgroup n).index = 2 := by
  have hidx := Subgroup.index_mul_card (dihedralRotationSubgroup n)
  rw [DihedralGroup.nat_card, dihedralRotationSubgroup_natCard] at hidx
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  exact Nat.eq_of_mul_eq_mul_right hn hidx

private lemma dihedral_sr0_notMem_rotations (n : ℕ) :
    DihedralGroup.sr (0 : ZMod n) ∉ dihedralRotationSubgroup n := by
  rintro ⟨i, hi⟩
  cases hi

/-- **Equation (13) (``)**: the explicit reversible listing
`{e, a, a², ..., aⁿ⁻¹, baⁿ⁻¹, baⁿ⁻², ..., ba, b}` of `DihedralGroup n` (`n ≥ 1`), sending
`i < n` to `r i` and `n ≤ i` (`i = n + j`) to `sr (n - 1 - j) = b * a^(n - 1 - j)`. -/
def dihedralReversibleListing (n : ℕ) [NeZero n] : Fin (2 * n) ≃ DihedralGroup n where
  toFun i :=
    if i.val < n then
      DihedralGroup.r (i.val : ZMod n)
    else
      DihedralGroup.sr ((2 * n - 1 - i.val : ℕ) : ZMod n)
  invFun
    | DihedralGroup.r x => ⟨x.val, by have := ZMod.val_lt x; omega⟩
    | DihedralGroup.sr x => ⟨2 * n - 1 - x.val, by have := ZMod.val_lt x; omega⟩
  left_inv i := by
    dsimp only
    split_ifs with hi
    · ext
      simp [ZMod.val_natCast_of_lt hi]
    · have hlt : 2 * n - 1 - i.val < n := by omega
      ext
      simp only [ZMod.val_natCast_of_lt hlt]
      omega
  right_inv g := by
    rcases g with x | x
    · have hlt : x.val < n := ZMod.val_lt x
      dsimp only
      split_ifs
      rw [ZMod.natCast_zmod_val]
    · have hlt : x.val < n := ZMod.val_lt x
      dsimp only
      split_ifs
      · omega
      · congr 1
        have hsub : 2 * n - 1 - (2 * n - 1 - x.val) = x.val := by omega
        rw [hsub, ZMod.natCast_zmod_val]

/-- `dihedralReversibleListing n` coincides with `reversibleGroupListing` for the rotation
subgroup of `DihedralGroup n` and reflection `β = sr 0`. -/
theorem dihedralReversibleListing_eq_reversibleGroupListing (n : ℕ) [NeZero n] :
    ∃ (hIndex : (dihedralRotationSubgroup n).index = 2)
      (hH : Fin n ≃ dihedralRotationSubgroup n)
      (hβH : DihedralGroup.sr (0 : ZMod n) ∉ dihedralRotationSubgroup n),
      dihedralReversibleListing n =
        reversibleGroupListing (dihedralRotationSubgroup n) hIndex hH
          (DihedralGroup.sr 0) hβH := by
  refine ⟨dihedralRotationSubgroup_index n, dihedralRotationEquiv n,
    dihedral_sr0_notMem_rotations n, ?_⟩
  ext i
  change (if i.val < n then DihedralGroup.r (i.val : ZMod n)
    else DihedralGroup.sr ((2 * n - 1 - i.val : ℕ) : ZMod n)) = _
  split_ifs with hi
  · rw [reversibleGroupListing_lt _ _ _ _ _ i hi]
    rfl
  · have hge : n ≤ i.val := by omega
    rw [reversibleGroupListing_ge _ _ _ _ _ i hge]
    simp [dihedralRotationEquiv]

/-- Every dihedral group code `groupCode v` (`v : MonoidAlgebra F (DihedralGroup n)`) reindexed
along `dihedralReversibleListing n` is reversible. -/
theorem isReversible_reindex_dihedralGroupCode {F : Type*} [Field F] (n : ℕ) [NeZero n]
    (v : MonoidAlgebra F (DihedralGroup n)) :
    IsReversible (TauCeti.reindex (groupCode v) (dihedralReversibleListing n)) := by
  rcases dihedralReversibleListing_eq_reversibleGroupListing n with ⟨hIndex, hH, hβH, heq⟩
  rw [heq]
  exact isReversible_reindex_groupCode _ hIndex hH _ hβH (DihedralGroup.sr_mul_self 0) v

end DihedralListing

/-! ### 5. Symmetric idempotents, odd-order subgroup sums, and Tables 1, 14, 15 -/

section ConcreteBinaryLCD

private lemma groupCodeIdeal_mul_idempotent {F G : Type*} [Field F] [Group G] [Fintype G]
    {e : MonoidAlgebra F G} (hidem : e * e = e) {u : MonoidAlgebra F G}
    (hu : u ∈ groupCodeIdeal e) :
    u * e = u := by
  rw [groupCodeIdeal_eq_span_single] at hu
  induction hu using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨g, rfl⟩
    rw [mul_assoc, hidem]
  | zero =>
    rw [zero_mul]
  | add x y _ _ ihx ihy =>
    rw [add_mul, ihx, ihy]
  | smul r x _ ih =>
    rw [smul_mul_assoc, ih]

private lemma coeff_mul_eq_dotProduct_sigmaMatrix {F G : Type*} [Field F] [Group G] [Fintype G]
    (u e : MonoidAlgebra F G) (hsymm : groupRingTranspose e = e) (g : G) :
    (u * e).coeff g = sigmaMatrix e g ⬝ᵥ psiEquiv u := by
  classical
  rw [MonoidAlgebra.coeff_mul, dotProduct, Finsupp.sum_fintype]
  · refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [Finsupp.sum_fintype]
    · rw [Finset.sum_eq_single (h⁻¹ * g)]
      · simp only [mul_inv_cancel_left, ↓reduceIte, sigmaMatrix_apply, psiEquiv_apply, mul_comm]
        congr 1
        have hcoeff : (groupRingTranspose e).coeff (h⁻¹ * g) = e.coeff (h⁻¹ * g) := by
          rw [hsymm]
        rw [groupRingTranspose_coeff, mul_inv_rev, inv_inv] at hcoeff
        exact hcoeff.symm
      · intro k _ hk
        have hne : h * k ≠ g := fun heq ↦ hk (eq_inv_mul_of_mul_eq heq)
        simp [hne]
      · intro hnot
        exact absurd (Finset.mem_univ _) hnot
    · intro k
      simp
  · intro h
    simp

/-- Any symmetric idempotent $e \in FG$ ($e^T = e$ and $e^2 = e$) over a field $F$ and finite
group $G$ generates a group LCD code `groupCode e`. -/
theorem isLCD_groupCode_of_isSymmetricIdempotent {F G : Type*} [Field F] [Group G] [Fintype G]
    {e : MonoidAlgebra F G} (hsymm : groupRingTranspose e = e) (hidem : e * e = e) :
    (groupCode e).IsLCD := by
  rw [Submodule.isLCD_iff_forall]
  intro x hx horth
  have hu : psiEquiv.symm x ∈ groupCodeIdeal e := by
    rw [mem_groupCodeIdeal_iff, LinearEquiv.apply_symm_apply]
    exact hx
  have hue : psiEquiv.symm x * e = psiEquiv.symm x :=
    groupCodeIdeal_mul_idempotent hidem hu
  ext g
  have h1 : x g = (psiEquiv.symm x * e).coeff g := by
    rw [hue, psiEquiv_symm_apply]
  rw [h1, coeff_mul_eq_dotProduct_sigmaMatrix _ _ hsymm, LinearEquiv.apply_symm_apply]
  exact horth (sigmaMatrix e g) (Submodule.subset_span ⟨g, rfl⟩)

/-- The subgroup sum $e_K = \sum_{k \in K} k \in \mathbb{F}_2 G$ for a finite subgroup $K \le G$. -/
noncomputable def subgroupSum {G : Type*} [Group G] (K : Subgroup G) [Fintype K] :
    MonoidAlgebra (ZMod 2) G :=
  ∑ k : K, MonoidAlgebra.single (k : G) (1 : ZMod 2)

private lemma subgroupSum_coeff {G : Type*} [Group G] (K : Subgroup G) [Fintype K]
    [DecidablePred (· ∈ K)] (g : G) :
    (subgroupSum K).coeff g = if g ∈ K then 1 else 0 := by
  classical
  rw [subgroupSum, coeff_finset_sum]
  split_ifs with hg
  · rw [Finset.sum_eq_single (⟨g, hg⟩ : K)]
    · simp
    · intro k _ hk
      have hne : (k : G) ≠ g := fun h ↦ hk (Subtype.ext h)
      simp [hne]
    · intro hnot
      exact absurd (Finset.mem_univ _) hnot
  · refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hne : (k : G) ≠ g := fun h ↦ hg (h ▸ k.2)
    simp [hne]

private lemma subgroupSum_symm {G : Type*} [Group G] (K : Subgroup G) [Fintype K] :
    groupRingTranspose (subgroupSum K) = subgroupSum K := by
  classical
  ext g
  rw [groupRingTranspose_coeff, subgroupSum_coeff, subgroupSum_coeff, Subgroup.inv_mem_iff]

private lemma single_mul_subgroupSum_of_mem {G : Type*} [Group G] (K : Subgroup G) [Fintype K]
    {g : G} (hg : g ∈ K) :
    MonoidAlgebra.single g (1 : ZMod 2) * subgroupSum K = subgroupSum K := by
  rw [subgroupSum, Finset.mul_sum]
  simp only [MonoidAlgebra.single_mul_single, mul_one]
  refine Fintype.sum_bijective (fun k : K ↦ (⟨g, hg⟩ : K) * k)
    (Group.mulLeft_bijective (⟨g, hg⟩ : K)) _ _ fun k ↦ rfl

private lemma subgroupSum_mul_subgroupSum {G : Type*} [Group G] (K : Subgroup G) [Fintype K] :
    subgroupSum K * subgroupSum K = (Fintype.card K : ZMod 2) • subgroupSum K := by
  calc
    subgroupSum K * subgroupSum K
        = ∑ k : K, (MonoidAlgebra.single (k : G) (1 : ZMod 2) * subgroupSum K) := by
          rw [subgroupSum, Finset.sum_mul]
    _ = ∑ _k : K, subgroupSum K := by
          refine Finset.sum_congr rfl fun k _ ↦ single_mul_subgroupSum_of_mem K k.2
    _ = (Fintype.card K : ZMod 2) • subgroupSum K := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          simp [Algebra.smul_def]

private lemma natCast_zmod2_eq_one_of_odd {n : ℕ} (hodd : Odd n) : (n : ZMod 2) = 1 := by
  rcases hodd with ⟨m, rfl⟩
  push_cast
  rw [show (2 : ZMod 2) = 0 from rfl]
  ring

private lemma monoidAlgebra_zmod2_add_self {G : Type*} [Group G]
    (u : MonoidAlgebra (ZMod 2) G) : u + u = 0 := by
  ext g
  simp [CharTwo.add_self_eq_zero]

/-- Over $\mathbb{F}_2$, if $K \le G$ is a subgroup of odd order, then $e_K = \sum_{k \in K} k$
and $1 + e_K$ are symmetric idempotents in $\mathbb{F}_2 G$ and both generate group LCD codes. -/
theorem isLCD_groupCode_subgroupSum_zmod2 {G : Type*} [Group G] [Fintype G]
    (K : Subgroup G) [Fintype K] (hodd : Odd (Fintype.card K)) :
    groupRingTranspose (subgroupSum K) = subgroupSum K ∧
      subgroupSum K * subgroupSum K = subgroupSum K ∧
      (groupCode (subgroupSum K)).IsLCD ∧
      groupRingTranspose (1 + subgroupSum K) = 1 + subgroupSum K ∧
      (1 + subgroupSum K) * (1 + subgroupSum K) = 1 + subgroupSum K ∧
      (groupCode (1 + subgroupSum K)).IsLCD := by
  have hcard1 : (Fintype.card K : ZMod 2) = 1 := natCast_zmod2_eq_one_of_odd hodd
  have hsymm : groupRingTranspose (subgroupSum K) = subgroupSum K := subgroupSum_symm K
  have hidem : subgroupSum K * subgroupSum K = subgroupSum K := by
    rw [subgroupSum_mul_subgroupSum, hcard1, one_smul]
  have hsymm1 : groupRingTranspose (1 + subgroupSum K) = 1 + subgroupSum K := by
    rw [map_add, groupRingTranspose_one, hsymm]
  have hidem1 : (1 + subgroupSum K) * (1 + subgroupSum K) = 1 + subgroupSum K := by
    calc
      (1 + subgroupSum K) * (1 + subgroupSum K)
          = 1 * 1 + (1 * subgroupSum K + subgroupSum K * 1) + subgroupSum K * subgroupSum K := by
              rw [add_mul, mul_add, mul_add, ← add_assoc, add_assoc (1 * 1)]
      _ = 1 + (subgroupSum K + subgroupSum K) + subgroupSum K := by
              rw [one_mul, one_mul, mul_one, hidem]
      _ = 1 + subgroupSum K := by
              rw [monoidAlgebra_zmod2_add_self, add_zero]
  exact ⟨hsymm, hidem, isLCD_groupCode_of_isSymmetricIdempotent hsymm hidem,
    hsymm1, hidem1, isLCD_groupCode_of_isSymmetricIdempotent hsymm1 hidem1⟩

private noncomputable def cosetIndicator {G : Type*} [Group G] (K : Subgroup G)
    (q : G ⧸ K) (h : G) : ZMod 2 :=
  let : DecidableEq (G ⧸ K) := Classical.decEq _
  if QuotientGroup.mk h = q then 1 else 0

private lemma sigmaMatrix_subgroupSum_eq_cosetIndicator {G : Type*} [Group G]
    (K : Subgroup G) [Fintype K] (g : G) :
    sigmaMatrix (subgroupSum K) g = cosetIndicator K (QuotientGroup.mk g) := by
  classical
  ext h
  rw [sigmaMatrix_apply, subgroupSum_coeff, cosetIndicator]
  have hiff : g⁻¹ * h ∈ K ↔ QuotientGroup.mk h = QuotientGroup.mk (s := K) g := by
    rw [eq_comm, QuotientGroup.eq]
  by_cases hmem : g⁻¹ * h ∈ K
  · have hmk : QuotientGroup.mk h = QuotientGroup.mk (s := K) g := hiff.mp hmem
    simp only [hmem, hmk, ↓reduceIte]
  · have hmk : QuotientGroup.mk h ≠ QuotientGroup.mk (s := K) g := mt hiff.mpr hmem
    simp only [hmem, hmk, ↓reduceIte]

private lemma linearIndependent_cosetIndicator {G : Type*} [Group G] [Finite G]
    (K : Subgroup G) :
    LinearIndependent (ZMod 2) (cosetIndicator K) := by
  let : DecidableEq (G ⧸ K) := Classical.decEq _
  let : Fintype (G ⧸ K) := Fintype.ofFinite (G ⧸ K)
  rw [Fintype.linearIndependent_iff]
  intro c hc q
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  have hg := congrFun hc g
  rw [Finset.sum_apply, Pi.zero_apply, Finset.sum_eq_single (QuotientGroup.mk g)] at hg
  · simp only [Pi.smul_apply, smul_eq_mul, cosetIndicator, ↓reduceIte, mul_one] at hg
    exact hg
  · intro q' _ hne
    simp only [Pi.smul_apply, smul_eq_mul, cosetIndicator,
      ite_eq_right_iff.mpr (fun hy ↦ absurd hy hne.symm), mul_zero]
  · intro hnot
    exact absurd (Finset.mem_univ _) hnot

private lemma groupCode_subgroupSum_eq_span_cosetIndicator {G : Type*} [Group G]
    (K : Subgroup G) [Fintype K] :
    groupCode (subgroupSum K) =
      Submodule.span (ZMod 2) (Set.range (cosetIndicator K)) := by
  rw [groupCode_def]
  congr 1
  ext w
  simp only [Set.mem_range]
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨QuotientGroup.mk g, (sigmaMatrix_subgroupSum_eq_cosetIndicator K g).symm⟩
  · rintro ⟨q, rfl⟩
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    exact ⟨g, sigmaMatrix_subgroupSum_eq_cosetIndicator K g⟩

/-- Dimension of `groupCode (subgroupSum K)`: `Fintype.card G / Fintype.card K`. -/
theorem finrank_groupCode_subgroupSum {G : Type*} [Group G] [Fintype G]
    (K : Subgroup G) [Fintype K] :
    Module.finrank (ZMod 2) (groupCode (subgroupSum K)) =
      Fintype.card G / Fintype.card K := by
  let : Fintype (G ⧸ K) := Fintype.ofFinite (G ⧸ K)
  rw [groupCode_subgroupSum_eq_span_cosetIndicator,
    finrank_span_eq_card (linearIndependent_cosetIndicator K)]
  have hlag := Subgroup.index_mul_card K
  rw [Subgroup.index_eq_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card] at hlag
  exact Nat.eq_div_of_mul_eq_left Fintype.card_ne_zero hlag

/-- Minimum Hamming distance of `groupCode (subgroupSum K)`: `Fintype.card K`. -/
theorem hammingMinDist_groupCode_subgroupSum {G : Type*} [Group G] [Fintype G]
    (K : Subgroup G) [Fintype K] :
    (groupCode (subgroupSum K) : Set (G → ZMod 2)).hammingMinDist = Fintype.card K := by
  let : DecidableEq (G ⧸ K) := Classical.decEq _
  have hne : groupCode (subgroupSum K) ≠ ⊥ := by
    intro hbot
    have hmem : cosetIndicator K (QuotientGroup.mk 1) ∈ groupCode (subgroupSum K) := by
      rw [groupCode_subgroupSum_eq_span_cosetIndicator]
      exact Submodule.subset_span ⟨QuotientGroup.mk 1, rfl⟩
    rw [hbot, Submodule.mem_bot] at hmem
    have h1 := congrFun hmem 1
    simp [cosetIndicator] at h1
  apply le_antisymm
  · have hmem : cosetIndicator K (QuotientGroup.mk 1) ∈ groupCode (subgroupSum K) := by
      rw [groupCode_subgroupSum_eq_span_cosetIndicator]
      exact Submodule.subset_span ⟨QuotientGroup.mk 1, rfl⟩
    have hnz : cosetIndicator K (QuotientGroup.mk 1) ≠ 0 := by
      intro h0
      have h1 := congrFun h0 1
      simp [cosetIndicator] at h1
    have hle := Set.hammingMinDist_le_hammingNorm
      (groupCode (subgroupSum K)).zero_mem hmem hnz
    have hsupp : Function.support (cosetIndicator K (QuotientGroup.mk 1)) = (K : Set G) := by
      ext h
      simp [cosetIndicator, QuotientGroup.eq]
    rw [TauCeti.hammingNorm_eq_ncard_support, hsupp, ← Nat.card_coe_set_eq,
      Nat.card_eq_fintype_card] at hle
    exact hle
  · have hneAdd : (groupCode (subgroupSum K)).toAddSubgroup ≠ ⊥ := by
      intro h
      apply hne
      ext x
      exact SetLike.ext_iff.mp h x
    rw [show (groupCode (subgroupSum K) : Set (G → ZMod 2)) =
        ((groupCode (subgroupSum K)).toAddSubgroup : Set (G → ZMod 2)) from rfl,
      Set.le_hammingMinDist_iff_hammingNorm hneAdd]
    intro x hx hxz
    change x ∈ groupCode (subgroupSum K) at hx
    rw [groupCode_subgroupSum_eq_span_cosetIndicator, Finsupp.mem_span_range_iff_exists_finsupp]
      at hx
    rcases hx with ⟨c, rfl⟩
    have hex : ∃ q : G ⧸ K, c q ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hxz
      ext h
      simp [Finsupp.sum, hall]
    rcases hex with ⟨q₀, hcq₀⟩
    obtain ⟨g₀, rfl⟩ := QuotientGroup.mk_surjective q₀
    have hsub : Set.range (fun k : K ↦ g₀ * (k : G)) ⊆
        Function.support (c.sum fun q a ↦ a • cosetIndicator K q) := by
      rintro _ ⟨k, rfl⟩
      dsimp only
      rw [Function.mem_support, Finsupp.sum, Finset.sum_apply]
      rw [Finset.sum_eq_single (QuotientGroup.mk g₀)]
      · have hmk : QuotientGroup.mk (s := K) (g₀ * (k : G)) = QuotientGroup.mk g₀ :=
          QuotientGroup.mk_mul_of_mem g₀ k.2
        simp [cosetIndicator, hmk, hcq₀]
      · intro q _ hq
        have hmk : QuotientGroup.mk (s := K) (g₀ * (k : G)) = QuotientGroup.mk g₀ :=
          QuotientGroup.mk_mul_of_mem g₀ k.2
        simp [cosetIndicator, hmk, Ne.symm hq]
      · intro hnot
        rw [Finsupp.notMem_support_iff.mp hnot, zero_smul, Pi.zero_apply]
    have hinj : Function.Injective (fun k : K ↦ g₀ * (k : G)) :=
      fun k₁ k₂ h ↦ Subtype.ext (mul_left_cancel h)
    calc
      Fintype.card K = Nat.card K := Nat.card_eq_fintype_card.symm
      _ = (Set.range (fun k : K ↦ g₀ * (k : G))).ncard :=
        (Set.ncard_range_of_injective hinj).symm
      _ ≤ (Function.support (c.sum fun q a ↦ a • cosetIndicator K q)).ncard :=
        Set.ncard_le_ncard hsub (Set.toFinite _)
      _ = hammingNorm (c.sum fun q a ↦ a • cosetIndicator K q) :=
        (TauCeti.hammingNorm_eq_ncard_support _).symm

/-- Dimension of `groupCode (1 + subgroupSum K)` over `ZMod 2`:
`Fintype.card G - Fintype.card G / Fintype.card K`. -/
theorem finrank_groupCode_one_add_subgroupSum {G : Type*} [Group G] [Fintype G]
    (K : Subgroup G) [Fintype K] (hodd : Odd (Fintype.card K)) :
    Module.finrank (ZMod 2) (groupCode (1 + subgroupSum K)) =
      Fintype.card G - Fintype.card G / Fintype.card K := by
  have ⟨_, hidem, _, _, hidem1, _⟩ := isLCD_groupCode_subgroupSum_zmod2 K hodd
  have hsup : groupCode (subgroupSum K) ⊔ groupCode (1 + subgroupSum K) = ⊤ := by
    rw [eq_top_iff]
    intro w _
    let u := psiEquiv.symm w
    have hu : u = u * subgroupSum K + u * (1 + subgroupSum K) := by
      calc
        u = u * 1 := (mul_one u).symm
        _ = u * (subgroupSum K + (1 + subgroupSum K)) := by
              rw [← add_assoc, add_comm (subgroupSum K) 1, add_assoc,
                monoidAlgebra_zmod2_add_self, add_zero]
        _ = u * subgroupSum K + u * (1 + subgroupSum K) := mul_add u _ _
    have h1 : psiEquiv (u * subgroupSum K) ∈ groupCode (subgroupSum K) := by
      rw [← mem_groupCodeIdeal_iff]
      exact mul_left_mem_groupCodeIdeal _ u (by
        rw [mem_groupCodeIdeal_iff, groupCode_def]
        have hrow : psiEquiv (subgroupSum K) = sigmaMatrix (subgroupSum K) 1 := by
          ext g; simp
        rw [hrow]
        exact Submodule.subset_span ⟨1, rfl⟩)
    have h2 : psiEquiv (u * (1 + subgroupSum K)) ∈ groupCode (1 + subgroupSum K) := by
      rw [← mem_groupCodeIdeal_iff]
      exact mul_left_mem_groupCodeIdeal _ u (by
        rw [mem_groupCodeIdeal_iff, groupCode_def]
        have hrow : psiEquiv (1 + subgroupSum K) = sigmaMatrix (1 + subgroupSum K) 1 := by
          ext g; simp
        rw [hrow]
        exact Submodule.subset_span ⟨1, rfl⟩)
    have hw : w = psiEquiv (u * subgroupSum K) + psiEquiv (u * (1 + subgroupSum K)) := by
      rw [← map_add, ← hu, LinearEquiv.apply_symm_apply]
    rw [hw]
    exact Submodule.add_mem_sup h1 h2
  have hinf : groupCode (subgroupSum K) ⊓ groupCode (1 + subgroupSum K) = ⊥ := by
    rw [eq_bot_iff]
    intro w hw
    rw [Submodule.mem_inf] at hw
    have hw1 : psiEquiv.symm w ∈ groupCodeIdeal (subgroupSum K) := by
      rw [mem_groupCodeIdeal_iff, LinearEquiv.apply_symm_apply]
      exact hw.1
    have hw2 : psiEquiv.symm w ∈ groupCodeIdeal (1 + subgroupSum K) := by
      rw [mem_groupCodeIdeal_iff, LinearEquiv.apply_symm_apply]
      exact hw.2
    let u := psiEquiv.symm w
    have hu1 : u * subgroupSum K = u := groupCodeIdeal_mul_idempotent hidem hw1
    have hu2 : u * (1 + subgroupSum K) = u := groupCodeIdeal_mul_idempotent hidem1 hw2
    have hu0 : u = 0 := by
      calc
        u = u * 1 := (mul_one u).symm
        _ = u * (subgroupSum K + (1 + subgroupSum K)) := by
              rw [← add_assoc, add_comm (subgroupSum K) 1, add_assoc,
                monoidAlgebra_zmod2_add_self, add_zero]
        _ = u * subgroupSum K + u * (1 + subgroupSum K) := mul_add u _ _
        _ = u + u := by rw [hu1, hu2]
        _ = 0 := monoidAlgebra_zmod2_add_self u
    rw [Submodule.mem_bot]
    calc
      w = psiEquiv u := (LinearEquiv.apply_symm_apply psiEquiv w).symm
      _ = 0 := by rw [hu0, map_zero]
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq
    (groupCode (subgroupSum K)) (groupCode (1 + subgroupSum K))
  rw [hsup, hinf, finrank_top, Module.finrank_fintype_fun_eq_card, finrank_bot, add_zero,
    finrank_groupCode_subgroupSum] at hdim
  omega

/-- Minimum Hamming distance of `groupCode (1 + subgroupSum K)` when `1 < Fintype.card K`: `2`. -/
theorem hammingMinDist_groupCode_one_add_subgroupSum {G : Type*} [Group G] [Fintype G]
    (K : Subgroup G) [Fintype K] (hodd : Odd (Fintype.card K)) (hgt : 1 < Fintype.card K) :
    (groupCode (1 + subgroupSum K) : Set (G → ZMod 2)).hammingMinDist = 2 := by
  have ⟨_, _, _, _, hidem1, _⟩ := isLCD_groupCode_subgroupSum_zmod2 K hodd
  have hnontriv : Nontrivial K := Fintype.one_lt_card_iff_nontrivial.mp hgt
  obtain ⟨k, hk1⟩ := exists_ne (1 : K)
  have hkG : (k : G) ≠ 1 := fun h ↦ hk1 (Subtype.ext h)
  let u₀ : MonoidAlgebra (ZMod 2) G :=
    MonoidAlgebra.single (1 : G) (1 : ZMod 2) + MonoidAlgebra.single (k : G) (1 : ZMod 2)
  have hu₀_mem : psiEquiv u₀ ∈ groupCode (1 + subgroupSum K) := by
    have hidem_u₀ : u₀ * (1 + subgroupSum K) = u₀ := by
      calc
        u₀ * (1 + subgroupSum K)
            = u₀ + (MonoidAlgebra.single (1 : G) 1 * subgroupSum K +
                MonoidAlgebra.single (k : G) 1 * subgroupSum K) := by
              dsimp only [u₀]
              rw [mul_add, mul_one, add_mul]
        _ = u₀ + (subgroupSum K + subgroupSum K) := by
              rw [single_mul_subgroupSum_of_mem K K.one_mem,
                single_mul_subgroupSum_of_mem K k.2]
        _ = u₀ := by rw [monoidAlgebra_zmod2_add_self, add_zero]
    rw [← mem_groupCodeIdeal_iff, ← hidem_u₀]
    exact mul_left_mem_groupCodeIdeal _ u₀ (by
      rw [mem_groupCodeIdeal_iff, groupCode_def]
      have hrow : psiEquiv (1 + subgroupSum K) = sigmaMatrix (1 + subgroupSum K) 1 := by
        ext g; simp
      rw [hrow]
      exact Submodule.subset_span ⟨1, rfl⟩)
  have hu₀_supp : Function.support (psiEquiv u₀) = ({(1 : G), (k : G)} : Set G) := by
    classical
    ext g
    simp only [Function.mem_support, psiEquiv_apply, u₀, MonoidAlgebra.coeff_add,
      MonoidAlgebra.coeff_single, Set.mem_insert_iff, Set.mem_singleton_iff]
    by_cases hg1 : g = 1
    · subst hg1
      simp [Ne.symm hkG]
    · by_cases hgk : g = (k : G)
      · subst hgk
        simp [hg1]
      · simp [hg1, hgk]
  have hu₀_wt : hammingNorm (psiEquiv u₀) = 2 := by
    rw [TauCeti.hammingNorm_eq_ncard_support, hu₀_supp, Set.ncard_pair hkG.symm]
  have hu₀_nz : psiEquiv u₀ ≠ 0 := by
    intro h0
    rw [h0, hammingNorm_zero] at hu₀_wt
    omega
  have hne : groupCode (1 + subgroupSum K) ≠ ⊥ := by
    intro hbot
    rw [hbot, Submodule.mem_bot] at hu₀_mem
    exact hu₀_nz hu₀_mem
  apply le_antisymm
  · have hle := Set.hammingMinDist_le_hammingNorm
      (groupCode (1 + subgroupSum K)).zero_mem hu₀_mem hu₀_nz
    rwa [hu₀_wt] at hle
  · have hneAdd : (groupCode (1 + subgroupSum K)).toAddSubgroup ≠ ⊥ := by
      intro h
      apply hne
      ext x
      exact SetLike.ext_iff.mp h x
    rw [show (groupCode (1 + subgroupSum K) : Set (G → ZMod 2)) =
        ((groupCode (1 + subgroupSum K)).toAddSubgroup : Set (G → ZMod 2)) from rfl,
      Set.le_hammingMinDist_iff_hammingNorm hneAdd]
    intro w hw hwz
    change w ∈ groupCode (1 + subgroupSum K) at hw
    have heven_sum : ∑ g : G, w g = 0 := by
      let allOnesG : MonoidAlgebra (ZMod 2) G :=
        ∑ g : G, MonoidAlgebra.single g (1 : ZMod 2)
      have hallOnes_coeff : ∀ g : G, allOnesG.coeff g = 1 := by
        intro g
        classical
        dsimp only [allOnesG]
        rw [coeff_finset_sum]
        simp only [MonoidAlgebra.coeff_single, Finsupp.single_apply, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte]
      have hallOnes_symm : groupRingTranspose allOnesG = allOnesG := by
        ext g
        rw [groupRingTranspose_coeff, hallOnes_coeff, hallOnes_coeff]
      have hsingle_allOnes : ∀ x : G,
          MonoidAlgebra.single x (1 : ZMod 2) * allOnesG = allOnesG := by
        intro x
        dsimp only [allOnesG]
        rw [Finset.mul_sum]
        simp only [MonoidAlgebra.single_mul_single, mul_one]
        exact Fintype.sum_bijective (fun g : G ↦ x * g) (Group.mulLeft_bijective x) _ _
          fun _ ↦ rfl
      have h1sum : (1 + subgroupSum K) * allOnesG = 0 := by
        calc
          (1 + subgroupSum K) * allOnesG
              = allOnesG + ∑ k' : K, (MonoidAlgebra.single (k' : G) 1 * allOnesG) := by
                rw [add_mul, one_mul, subgroupSum, Finset.sum_mul]
          _ = allOnesG + (Fintype.card K : ZMod 2) • allOnesG := by
                congr 1
                calc
                  ∑ k' : K, (MonoidAlgebra.single (k' : G) 1 * allOnesG)
                      = ∑ _k' : K, allOnesG :=
                        Finset.sum_congr rfl fun k' _ ↦ hsingle_allOnes (k' : G)
                  _ = (Fintype.card K : ZMod 2) • allOnesG := by
                        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
                        simp [Algebra.smul_def]
          _ = 0 := by
                rw [natCast_zmod2_eq_one_of_odd hodd, one_smul, monoidAlgebra_zmod2_add_self]
      have hu_top : psiEquiv.symm w * allOnesG = 0 := by
        have hmem := mem_groupCodeIdeal_iff.mpr (by rwa [LinearEquiv.apply_symm_apply psiEquiv w])
        rw [← groupCodeIdeal_mul_idempotent hidem1 hmem, mul_assoc, h1sum, mul_zero]
      have hcoeff1 : (psiEquiv.symm w * allOnesG).coeff 1 =
          (0 : MonoidAlgebra (ZMod 2) G).coeff 1 :=
        congrArg (fun v ↦ v.coeff 1) hu_top
      have hzero1 : (0 : MonoidAlgebra (ZMod 2) G).coeff 1 = 0 := by simp
      rw [coeff_mul_eq_dotProduct_sigmaMatrix (F := ZMod 2) _ _ hallOnes_symm 1,
        LinearEquiv.apply_symm_apply psiEquiv w, dotProduct, hzero1] at hcoeff1
      simpa only [sigmaMatrix_apply, inv_one, one_mul, hallOnes_coeff, mul_one] using hcoeff1
    have hwt_mod2 : (hammingNorm w : ZMod 2) = 0 := by
      classical
      have hsupp_sum : ∑ g ∈ Finset.univ.filter (fun g : G ↦ w g ≠ 0), (1 : ZMod 2) =
          ∑ g : G, w g := by
        rw [← Finset.sum_subset (Finset.filter_subset (fun g : G ↦ w g ≠ 0) Finset.univ)]
        · refine Finset.sum_congr rfl fun g hg ↦ ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
          have hval_lt : (w g).val < 2 := ZMod.val_lt (w g)
          have hval_eq : ((w g).val : ZMod 2) = w g := ZMod.natCast_zmod_val (w g)
          interval_cases (w g).val
          · rw [← hval_eq, Nat.cast_zero] at hg
            exact absurd rfl hg
          · rw [← hval_eq, Nat.cast_one]
        · intro g _ hg
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
          by_contra hne0
          exact hg (by simpa using hne0)
      rw [heven_sum, Finset.sum_const, nsmul_eq_mul, mul_one] at hsupp_sum
      have hcard_eq : (Finset.univ.filter (fun g : G ↦ w g ≠ 0)).card = hammingNorm w := by
        rw [TauCeti.hammingNorm_eq_ncard_support, ← Set.ncard_coe_finset]
        congr 1
        ext g
        simp
      rw [hcard_eq] at hsupp_sum
      exact hsupp_sum
    have hdvd : 2 ∣ hammingNorm w := (ZMod.natCast_eq_zero_iff (hammingNorm w) 2).mp hwt_mod2
    have hpos : 0 < hammingNorm w := hammingNorm_pos_iff.mpr hwz
    obtain ⟨m, hm⟩ := hdvd
    omega

/-! #### Concrete code realizations from Tables 1, 14, and 15 -/

private lemma orderOf_c28_gen4 :
    orderOf (Multiplicative.ofAdd (4 : ZMod 28)) = 7 := by
  rw [orderOf_ofAdd_eq_addOrderOf, show (4 : ZMod 28) = ((4 : ℕ) : ZMod 28) from rfl,
    ZMod.addOrderOf_coe 4 (by omega)]
  decide

/-- **Table 1 (`[28, 4, 7]`)**: binary group LCD code over $C_{28} = \mathrm{Multiplicative}
(\mathrm{ZMod}\,28)$ generated by the order-$7$ subgroup sum. -/
theorem table1_c28_code1_params :
    let K := Subgroup.zpowers (Multiplicative.ofAdd (4 : ZMod 28))
    let e₁ := subgroupSum K
    groupRingTranspose e₁ = e₁ ∧
      (groupCode e₁).IsLCD ∧
      Module.finrank (ZMod 2) (groupCode e₁) = 4 ∧
      (groupCode e₁ : Set (Multiplicative (ZMod 28) → ZMod 2)).hammingMinDist = 7 := by
  intro K e₁
  have hcardK : Fintype.card K = 7 := by
    rw [Fintype.card_zpowers, orderOf_c28_gen4]
  have hodd : Odd (Fintype.card K) := by rw [hcardK]; decide
  have ⟨hsymm, _, hLCD, _, _, _⟩ := isLCD_groupCode_subgroupSum_zmod2 K hodd
  have hdim := finrank_groupCode_subgroupSum K
  rw [Fintype.card_multiplicative, ZMod.card, hcardK] at hdim
  have hdist := hammingMinDist_groupCode_subgroupSum K
  rw [hcardK] at hdist
  exact ⟨hsymm, hLCD, hdim, hdist⟩

/-- **Table 1 (`[28, 24, 2]`)**: complementary binary group LCD code over $C_{28}$ generated by
$1 + e_K$. -/
theorem table1_c28_code2_params :
    let K := Subgroup.zpowers (Multiplicative.ofAdd (4 : ZMod 28))
    let e₂ := 1 + subgroupSum K
    groupRingTranspose e₂ = e₂ ∧
      (groupCode e₂).IsLCD ∧
      Module.finrank (ZMod 2) (groupCode e₂) = 24 ∧
      (groupCode e₂ : Set (Multiplicative (ZMod 28) → ZMod 2)).hammingMinDist = 2 := by
  intro K e₂
  have hcardK : Fintype.card K = 7 := by
    rw [Fintype.card_zpowers, orderOf_c28_gen4]
  have hodd : Odd (Fintype.card K) := by rw [hcardK]; decide
  have ⟨_, _, _, hsymm2, _, hLCD2⟩ := isLCD_groupCode_subgroupSum_zmod2 K hodd
  have hdim := finrank_groupCode_one_add_subgroupSum K hodd
  rw [Fintype.card_multiplicative, ZMod.card, hcardK] at hdim
  have hdist := hammingMinDist_groupCode_one_add_subgroupSum K hodd (by omega)
  exact ⟨hsymm2, hLCD2, hdim, hdist⟩

private lemma orderOf_d22_r1 :
    orderOf (DihedralGroup.r (1 : ZMod 11)) = 11 := by
  rw [orderOf_eq_iff (by omega)]
  refine ⟨by rw [DihedralGroup.r_one_pow]; decide, fun m hm11 hm0 h ↦ ?_⟩
  rw [DihedralGroup.r_one_pow, ← DihedralGroup.r_zero] at h
  injection h with hval
  have hdvd : 11 ∣ m := (ZMod.natCast_eq_zero_iff m 11).mp hval
  have hle := Nat.le_of_dvd hm0 hdvd
  omega

/-- **Table 14 (`[22, 2, 11]`)**: binary group reversible LCD code over $D_{22} =
\mathrm{DihedralGroup}\,11$ under `dihedralReversibleListing 11`, generated by the rotation
subgroup sum. -/
theorem table14_d22_code1_params :
    let K := Subgroup.zpowers (DihedralGroup.r (1 : ZMod 11))
    let e₁ := subgroupSum K
    let C₁ : TauCeti.LinearCode (ZMod 2) (Fin 22) :=
      TauCeti.reindex (groupCode e₁) (dihedralReversibleListing 11)
    groupRingTranspose e₁ = e₁ ∧
      IsReversible C₁ ∧
      C₁.IsLCD ∧
      Module.finrank (ZMod 2) C₁ = 2 ∧
      (C₁ : Set (Fin 22 → ZMod 2)).hammingMinDist = 11 := by
  intro K e₁ C₁
  have hcardK : Fintype.card K = 11 := by
    rw [Fintype.card_zpowers, orderOf_d22_r1]
  have hodd : Odd (Fintype.card K) := by rw [hcardK]; decide
  have ⟨hsymm, _, hLCD, _, _, _⟩ := isLCD_groupCode_subgroupSum_zmod2 K hodd
  have hrev : IsReversible C₁ := isReversible_reindex_dihedralGroupCode 11 e₁
  have hLCD' : C₁.IsLCD := (TauCeti.isLCD_reindex_iff _ _).mpr hLCD
  have hdim : Module.finrank (ZMod 2) C₁ = 2 := by
    rw [TauCeti.finrank_reindex, finrank_groupCode_subgroupSum, DihedralGroup.card, hcardK]
  have hdist : (C₁ : Set (Fin 22 → ZMod 2)).hammingMinDist = 11 := by
    rw [TauCeti.hammingMinDist_reindex, hammingMinDist_groupCode_subgroupSum, hcardK]
  exact ⟨hsymm, hrev, hLCD', hdim, hdist⟩

/-- **Table 14 (`[22, 20, 2]`)**: complementary binary group reversible LCD code over $D_{22}$
under `dihedralReversibleListing 11`, generated by $1 + e_K$. -/
theorem table14_d22_code2_params :
    let K := Subgroup.zpowers (DihedralGroup.r (1 : ZMod 11))
    let e₂ := 1 + subgroupSum K
    let C₂ : TauCeti.LinearCode (ZMod 2) (Fin 22) :=
      TauCeti.reindex (groupCode e₂) (dihedralReversibleListing 11)
    groupRingTranspose e₂ = e₂ ∧
      IsReversible C₂ ∧
      C₂.IsLCD ∧
      Module.finrank (ZMod 2) C₂ = 20 ∧
      (C₂ : Set (Fin 22 → ZMod 2)).hammingMinDist = 2 := by
  intro K e₂ C₂
  have hcardK : Fintype.card K = 11 := by
    rw [Fintype.card_zpowers, orderOf_d22_r1]
  have hodd : Odd (Fintype.card K) := by rw [hcardK]; decide
  have ⟨_, _, _, hsymm2, _, hLCD2⟩ := isLCD_groupCode_subgroupSum_zmod2 K hodd
  have hrev : IsReversible C₂ := isReversible_reindex_dihedralGroupCode 11 e₂
  have hLCD' : C₂.IsLCD := (TauCeti.isLCD_reindex_iff _ _).mpr hLCD2
  have hdim : Module.finrank (ZMod 2) C₂ = 20 := by
    rw [TauCeti.finrank_reindex, finrank_groupCode_one_add_subgroupSum K hodd,
      DihedralGroup.card, hcardK]
  have hdist : (C₂ : Set (Fin 22 → ZMod 2)).hammingMinDist = 2 := by
    rw [TauCeti.hammingMinDist_reindex,
      hammingMinDist_groupCode_one_add_subgroupSum K hodd (by omega)]
  exact ⟨hsymm2, hrev, hLCD', hdim, hdist⟩

private lemma orderOf_d24_r4 :
    orderOf (DihedralGroup.r (4 : ZMod 12)) = 3 := by
  rw [orderOf_eq_iff (by omega)]
  refine ⟨by rw [DihedralGroup.r_pow]; decide, fun m hm3 hm0 h ↦ ?_⟩
  rw [DihedralGroup.r_pow, ← DihedralGroup.r_zero] at h
  injection h with hval
  have hcast : ((4 * m : ℕ) : ZMod 12) = 0 := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using hval
  have hdvd : 12 ∣ 4 * m := (ZMod.natCast_eq_zero_iff (4 * m) 12).mp hcast
  omega

/-- **Table 15 (`[24, 8, 3]`)**: binary group reversible LCD code over $D_{24} =
\mathrm{DihedralGroup}\,12$ under `dihedralReversibleListing 12`, generated by the order-$3$
rotation subgroup $\{r(0), r(4), r(8)\}$. -/
theorem table15_d24_code1_params :
    let K := Subgroup.zpowers (DihedralGroup.r (4 : ZMod 12))
    let e₁ := subgroupSum K
    let C₁ : TauCeti.LinearCode (ZMod 2) (Fin 24) :=
      TauCeti.reindex (groupCode e₁) (dihedralReversibleListing 12)
    groupRingTranspose e₁ = e₁ ∧
      IsReversible C₁ ∧
      C₁.IsLCD ∧
      Module.finrank (ZMod 2) C₁ = 8 ∧
      (C₁ : Set (Fin 24 → ZMod 2)).hammingMinDist = 3 := by
  intro K e₁ C₁
  have hcardK : Fintype.card K = 3 := by
    rw [Fintype.card_zpowers, orderOf_d24_r4]
  have hodd : Odd (Fintype.card K) := by rw [hcardK]; decide
  have ⟨hsymm, _, hLCD, _, _, _⟩ := isLCD_groupCode_subgroupSum_zmod2 K hodd
  have hrev : IsReversible C₁ := isReversible_reindex_dihedralGroupCode 12 e₁
  have hLCD' : C₁.IsLCD := (TauCeti.isLCD_reindex_iff _ _).mpr hLCD
  have hdim : Module.finrank (ZMod 2) C₁ = 8 := by
    rw [TauCeti.finrank_reindex, finrank_groupCode_subgroupSum, DihedralGroup.card, hcardK]
  have hdist : (C₁ : Set (Fin 24 → ZMod 2)).hammingMinDist = 3 := by
    rw [TauCeti.hammingMinDist_reindex, hammingMinDist_groupCode_subgroupSum, hcardK]
  exact ⟨hsymm, hrev, hLCD', hdim, hdist⟩

/-- **Table 15 (`[24, 16, 2]`)**: complementary binary group reversible LCD code over $D_{24}$
under `dihedralReversibleListing 12`, generated by $1 + e_K$. -/
theorem table15_d24_code2_params :
    let K := Subgroup.zpowers (DihedralGroup.r (4 : ZMod 12))
    let e₂ := 1 + subgroupSum K
    let C₂ : TauCeti.LinearCode (ZMod 2) (Fin 24) :=
      TauCeti.reindex (groupCode e₂) (dihedralReversibleListing 12)
    groupRingTranspose e₂ = e₂ ∧
      IsReversible C₂ ∧
      C₂.IsLCD ∧
      Module.finrank (ZMod 2) C₂ = 16 ∧
      (C₂ : Set (Fin 24 → ZMod 2)).hammingMinDist = 2 := by
  intro K e₂ C₂
  have hcardK : Fintype.card K = 3 := by
    rw [Fintype.card_zpowers, orderOf_d24_r4]
  have hodd : Odd (Fintype.card K) := by rw [hcardK]; decide
  have ⟨_, _, _, hsymm2, _, hLCD2⟩ := isLCD_groupCode_subgroupSum_zmod2 K hodd
  have hrev : IsReversible C₂ := isReversible_reindex_dihedralGroupCode 12 e₂
  have hLCD' : C₂.IsLCD := (TauCeti.isLCD_reindex_iff _ _).mpr hLCD2
  have hdim : Module.finrank (ZMod 2) C₂ = 16 := by
    rw [TauCeti.finrank_reindex, finrank_groupCode_one_add_subgroupSum K hodd,
      DihedralGroup.card, hcardK]
  have hdist : (C₂ : Set (Fin 24 → ZMod 2)).hammingMinDist = 2 := by
    rw [TauCeti.hammingMinDist_reindex,
      hammingMinDist_groupCode_one_add_subgroupSum K hodd (by omega)]
  exact ⟨hsymm2, hrev, hLCD', hdim, hdist⟩

end ConcreteBinaryLCD

end Papers.arxiv_2108_05056
