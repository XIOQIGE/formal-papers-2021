module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Rosen, Adnan M. Abu-Mahfouz, Ling
   Cheng, "A Note on Slepian-Wolf Bounds for Several Node Grouping Configurations",
   arXiv:2104.09925 (v1), https://arxiv.org/abs/2104.09925. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_09925.RateRegion

/-!
# Prefix Conditioning Admissibility and Base-2 Bit-Rate Scaling

Prefix subset-conditioning sufficiency for Slepian–Wolf admissibility (`coordBlock` over `Fin N`),
corner-rate total-rate achievability for general prefix neighborhoods $S_i \subseteq \{0, \dots,
i - 1\}$, and base-2 (bits/symbol) entropy and Slepian–Wolf admissibility scaling.

## Main declarations

- `Papers.arxiv_2104_09925.condEntropyRVReal_subset_compl_le_sum_Iio`,
  `Papers.arxiv_2104_09925.condEntropyRVReal_coordBlock_Iio_zero`,
  `Papers.arxiv_2104_09925.shannonEntropyRVReal_eq_add_sum_erase_zero`,
  `Papers.arxiv_2104_09925.isSlepianWolfAdmissible_of_subset_prefix_le`,
  `Papers.arxiv_2104_09925.exists_isSlepianWolfAdmissible_of_subset_prefix_bound_le`.
- `Papers.arxiv_2104_09925.shannonEntropyRVBits`,
  `Papers.arxiv_2104_09925.condEntropyRVBits`,
  `Papers.arxiv_2104_09925.shannonEntropyRVBits_nonneg`,
  `Papers.arxiv_2104_09925.condEntropyRVBits_nonneg`,
  `Papers.arxiv_2104_09925.isSlepianWolfAdmissible_bits_iff`,
  `Papers.arxiv_2104_09925.shannonEntropyRVBits_le_totalRate_of_isSlepianWolfAdmissible`,
  `Papers.arxiv_2104_09925.exists_isSlepianWolfAdmissible_bits_of_subset_prefix_bound_le`.

## Source correspondence

In `bounds_paper.tex` (`arXiv:2104.09925v1`):
- Section III (``) & Section IV (``):
  `condEntropyRVReal_subset_compl_le_sum_Iio`, `condEntropyRVReal_coordBlock_Iio_zero`,
  `shannonEntropyRVReal_eq_add_sum_erase_zero`, `isSlepianWolfAdmissible_of_subset_prefix_le`,
  `exists_isSlepianWolfAdmissible_of_subset_prefix_bound_le`.
- Section IV (bits/symbol rates): `shannonEntropyRVBits`, `condEntropyRVBits`,
  `shannonEntropyRVBits_nonneg`, `condEntropyRVBits_nonneg`, `isSlepianWolfAdmissible_bits_iff`,
  `shannonEntropyRVBits_le_totalRate_of_isSlepianWolfAdmissible`,
  `exists_isSlepianWolfAdmissible_bits_of_subset_prefix_bound_le`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators
open MeasureTheory ProbabilityTheory InformationTheory

namespace Papers.arxiv_2104_09925

/-! ### Prefix subset-conditioning admissibility and achievability -/

private lemma finset_Iio_castSucc_eq {m : ℕ} (j : Fin m) :
    Finset.Iio j.castSucc = (Finset.Iio j).image Fin.castSucc := by
  ext i
  simp only [Finset.mem_Iio, Finset.mem_image]
  constructor
  · intro hi
    exact ⟨⟨i.val, Nat.lt_of_lt_of_le hi (Nat.le_of_lt j.isLt)⟩, hi, Fin.ext rfl⟩
  · rintro ⟨k, hk, rfl⟩
    exact hk

private lemma finset_Iio_last_eq (m : ℕ) :
    Finset.Iio (Fin.last m) = (Finset.univ : Finset (Fin m)).image Fin.castSucc := by
  ext i
  simp only [Finset.mem_Iio, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · intro hi
    exact ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
  · rintro ⟨k, rfl⟩
    exact k.isLt

private def coordBlockCongrEquivLocal {I : Type*} (α : I → Type*)
    [∀ i, MeasurableSpace (α i)] {S T : Finset I} (hST : S = T) :
    (∀ i : ↥S, α i.1) ≃ᵐ (∀ i : ↥T, α i.1) where
  toEquiv :=
    { toFun := fun f i ↦ f ⟨i.1, hST ▸ i.2⟩
      invFun := fun g i ↦ g ⟨i.1, hST.symm ▸ i.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  measurable_toFun := measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
  measurable_invFun := measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _

private def coordBlockUnionEquiv {I : Type*} [DecidableEq I] (α : I → Type*)
    [∀ i, MeasurableSpace (α i)] {S T : Finset I} (hST : Disjoint S T) :
    (∀ i : ↥S, α i.1) × (∀ i : ↥T, α i.1) ≃ᵐ (∀ i : ↥(S ∪ T), α i.1) where
  toEquiv :=
    { toFun := fun p i ↦ if h : i.1 ∈ S then p.1 ⟨i.1, h⟩
        else p.2 ⟨i.1, (Finset.mem_union.mp i.2).resolve_left h⟩
      invFun := fun f ↦ (fun i ↦ f ⟨i.1, Finset.mem_union_left T i.2⟩,
        fun i ↦ f ⟨i.1, Finset.mem_union_right S i.2⟩)
      left_inv := fun p ↦ by
        ext1 <;> ext ⟨i, hi⟩
        · simp [hi]
        · simp [Finset.disjoint_right.mp hST hi]
      right_inv := fun f ↦ by
        ext ⟨i, hi⟩
        by_cases h : i ∈ S <;> simp [h] }
  measurable_toFun := by
    simp only [Equiv.coe_fn_mk]
    refine measurable_pi_iff.mpr fun i ↦ ?_
    rcases i with ⟨i, hi⟩
    by_cases h : i ∈ S
    · simp only [h, ↓reduceDIte]
      exact (measurable_pi_apply _).comp measurable_fst
    · simp only [h, ↓reduceDIte]
      exact (measurable_pi_apply _).comp measurable_snd
  measurable_invFun := (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _).prodMk
    (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _)

private def coordBlockCastSuccEquiv {m : ℕ} (α : Fin (m + 1) → Type*)
    [∀ i, MeasurableSpace (α i)] (B : Finset (Fin m)) :
    (∀ i : ↥(B.image Fin.castSucc), α i.1) ≃ᵐ (∀ j : ↥B, α j.1.castSucc) where
  toEquiv :=
    { toFun := fun f j ↦ f ⟨j.1.castSucc, Finset.mem_image_of_mem Fin.castSucc j.2⟩
      invFun := fun g i ↦
        have hx : i.1.val < m := by
          obtain ⟨j, _, hj⟩ := Finset.mem_image.mp i.2
          rw [← hj]
          exact j.isLt
        have hjB : (⟨i.1.val, hx⟩ : Fin m) ∈ B := by
          obtain ⟨j, hj, hj_eq⟩ := Finset.mem_image.mp i.2
          have hjeq : j = ⟨i.1.val, hx⟩ := Fin.ext (Fin.val_castSucc j ▸ congrArg Fin.val hj_eq)
          exact hjeq ▸ hj
        g ⟨⟨i.1.val, hx⟩, hjB⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  measurable_toFun := measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
  measurable_invFun := measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _

private def singletonCoordEquivLocal {I : Type*} (α : I → Type*)
    [∀ i, MeasurableSpace (α i)] (i₀ : I) :
    (∀ i : ({i₀} : Finset I), α i.1) ≃ᵐ α i₀ where
  toEquiv :=
    { toFun := fun f ↦ f ⟨i₀, Finset.mem_singleton_self i₀⟩
      invFun := fun x i ↦ cast (congrArg α (Finset.mem_singleton.mp i.2).symm) x
      left_inv := fun f ↦ by
        ext i; rcases i with ⟨i, hi⟩; obtain rfl := Finset.mem_singleton.mp hi; rfl
      right_inv := fun _ ↦ rfl }
  measurable_toFun := measurable_pi_apply _
  measurable_invFun := by
    simp only [Equiv.coe_fn_symm_mk]
    refine measurable_pi_iff.mpr fun i ↦ ?_
    rcases i with ⟨i, hi⟩
    obtain rfl := Finset.mem_singleton.mp hi
    exact measurable_id

private lemma condEntropyRVReal_castSucc_Iio {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    {α : Fin (m + 1) → Type*} [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)]
    [∀ i, MeasurableSingletonClass (α i)] (X : ∀ i : Fin (m + 1), Ω → α i) (P : Measure Ω)
    (hX : ∀ i, AEMeasurable (X i) P) (j : Fin m) :
    condEntropyRVReal (X j.castSucc) (coordBlock X (Finset.Iio j.castSucc)) P =
      condEntropyRVReal (X j.castSucc)
        (coordBlock (fun k : Fin m ↦ X k.castSucc) (Finset.Iio j)) P := by
  rw [finset_Iio_castSucc_eq j]
  have hcomp : (coordBlockCastSuccEquiv α (Finset.Iio j)) ∘
      coordBlock X ((Finset.Iio j).image Fin.castSucc) =
      coordBlock (fun k : Fin m ↦ X k.castSucc) (Finset.Iio j) := by
    funext ω k; simp [coordBlockCastSuccEquiv, coordBlock_apply]
  rw [← hcomp]
  exact (condEntropyRVReal_comp_equiv_right (coordBlockCastSuccEquiv α (Finset.Iio j))
    (hX j.castSucc) (aemeasurable_coordBlock hX ((Finset.Iio j).image Fin.castSucc))).symm

/-- For any subset `A : Finset (Fin N)`, the Slepian–Wolf conditional entropy
$H_{P,\mathbb{R}}(X_A \mid X_{A^c})$ is bounded above by the prefix conditional entropy sum
$\sum_{i \in A} H_{P,\mathbb{R}}(X_i \mid X_{< i})$. -/
theorem condEntropyRVReal_subset_compl_le_sum_Iio {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {α : Fin N → Type*} [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)]
    [∀ i, MeasurableSingletonClass (α i)] (X : ∀ i : Fin N, Ω → α i) (P : Measure Ω)
    [IsProbabilityMeasure P] (hX : ∀ i, AEMeasurable (X i) P) (A : Finset (Fin N)) :
    condEntropyRVReal (coordBlock X A) (coordBlock X Aᶜ) P ≤
      ∑ i ∈ A, condEntropyRVReal (X i) (coordBlock X (Finset.Iio i)) P := by
  induction N with
  | zero =>
    have hA : A = ∅ := Subsingleton.elim A ∅
    subst hA
    let x₀ : ∀ i : (∅ : Finset (Fin 0)), α i.1 :=
      fun i ↦ False.elim (Finset.notMem_empty _ i.2)
    have hconst : coordBlock X (∅ : Finset (Fin 0)) = fun _ : Ω ↦ x₀ := by
      funext ω; exact Subsingleton.elim _ _
    rw [hconst, condEntropyRVReal_const_left x₀ (aemeasurable_coordBlock hX _),
      Finset.sum_empty]
  | succ m ih =>
    let X' : ∀ j : Fin m, Ω → α j.castSucc := fun j ↦ X j.castSucc
    have hX' : ∀ j, AEMeasurable (X' j) P := fun j ↦ hX j.castSucc
    let A' : Finset (Fin m) := Finset.univ.filter fun j : Fin m ↦ j.castSucc ∈ A
    have hA'_mem : ∀ j : Fin m, j ∈ A' ↔ j.castSucc ∈ A := fun j ↦ by simp [A']
    have hA'_compl : ∀ j : Fin m, j ∈ A'ᶜ ↔ j.castSucc ∈ Aᶜ := fun j ↦ by simp [A']
    have hA'c_sub : A'ᶜ.image Fin.castSucc ⊆ Aᶜ := by
      intro i hi
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
      exact (hA'_compl j).1 hj
    have hstep_ih :
        condEntropyRVReal (coordBlock X (A'.image Fin.castSucc))
          (coordBlock X (A'ᶜ.image Fin.castSucc)) P ≤
          ∑ j ∈ A', condEntropyRVReal (X j.castSucc)
            (coordBlock X (Finset.Iio j.castSucc)) P := by
      have hL : (coordBlockCastSuccEquiv α A') ∘ coordBlock X (A'.image Fin.castSucc) =
          coordBlock X' A' := by
        funext ω j; simp [coordBlockCastSuccEquiv, coordBlock_apply, X']
      have hR : (coordBlockCastSuccEquiv α A'ᶜ) ∘ coordBlock X (A'ᶜ.image Fin.castSucc) =
          coordBlock X' A'ᶜ := by
        funext ω j; simp [coordBlockCastSuccEquiv, coordBlock_apply, X']
      calc
        condEntropyRVReal (coordBlock X (A'.image Fin.castSucc))
            (coordBlock X (A'ᶜ.image Fin.castSucc)) P
          = condEntropyRVReal
              ((coordBlockCastSuccEquiv α A') ∘ coordBlock X (A'.image Fin.castSucc))
              (coordBlock X (A'ᶜ.image Fin.castSucc)) P :=
              (condEntropyRVReal_comp_equiv_left (coordBlockCastSuccEquiv α A')
                (aemeasurable_coordBlock hX _) (aemeasurable_coordBlock hX _)).symm
        _ = condEntropyRVReal (coordBlock X' A')
              ((coordBlockCastSuccEquiv α A'ᶜ) ∘ coordBlock X (A'ᶜ.image Fin.castSucc)) P := by
              rw [hL]
              exact (condEntropyRVReal_comp_equiv_right (coordBlockCastSuccEquiv α A'ᶜ)
                (aemeasurable_coordBlock hX' A') (aemeasurable_coordBlock hX _)).symm
        _ = condEntropyRVReal (coordBlock X' A') (coordBlock X' A'ᶜ) P := by rw [hR]
        _ ≤ ∑ j ∈ A', condEntropyRVReal (X' j) (coordBlock X' (Finset.Iio j)) P := ih X' hX' A'
        _ = ∑ j ∈ A', condEntropyRVReal (X j.castSucc)
              (coordBlock X (Finset.Iio j.castSucc)) P :=
              Finset.sum_congr rfl fun j _ ↦ (condEntropyRVReal_castSucc_Iio X P hX j).symm
    have hsum_cast :
        (∑ j ∈ A', condEntropyRVReal (X j.castSucc)
          (coordBlock X (Finset.Iio j.castSucc)) P) =
          ∑ i ∈ A'.image Fin.castSucc,
            condEntropyRVReal (X i) (coordBlock X (Finset.Iio i)) P :=
      (Finset.sum_image
        (f := fun i : Fin (m + 1) ↦ condEntropyRVReal (X i) (coordBlock X (Finset.Iio i)) P)
        fun _ _ _ _ h ↦ Fin.castSucc_injective m h).symm
    by_cases hlast : Fin.last m ∈ A
    · have hA_eq : A = {Fin.last m} ∪ A'.image Fin.castSucc := by
        ext i
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · simp [hlast]
        · simp [hA'_mem j]
      have hdisj1 : Disjoint ({Fin.last m} : Finset (Fin (m + 1))) (A'.image Fin.castSucc) :=
        Finset.disjoint_singleton_left.mpr fun h ↦ by
          obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h
          exact Fin.castSucc_ne_last j hj
      have hAc_eq : Aᶜ = A'ᶜ.image Fin.castSucc := by
        ext i
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · simp [hlast]
        · simp [hA'_mem j]
      have hdisj2 : Disjoint (A'.image Fin.castSucc) Aᶜ :=
        Finset.disjoint_left.mpr fun i hiA hiAc ↦ by
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hiA
          exact Finset.mem_compl.mp hiAc ((hA'_mem j).1 hj)
      have hunion_Iio : A'.image Fin.castSucc ∪ Aᶜ = Finset.Iio (Fin.last m) := by
        rw [hAc_eq, ← Finset.image_union, Finset.union_compl, finset_Iio_last_eq]
      have hsplit_left :
          condEntropyRVReal (coordBlock X A) (coordBlock X Aᶜ) P =
            condEntropyRVReal
              (fun ω ↦ (X (Fin.last m) ω, coordBlock X (A'.image Fin.castSucc) ω))
              (coordBlock X Aᶜ) P := by
        have hcomp :
            ((singletonCoordEquivLocal α (Fin.last m)).prodCongr (MeasurableEquiv.refl _)) ∘
              (coordBlockUnionEquiv α hdisj1).symm ∘
              (coordBlockCongrEquivLocal α hA_eq) ∘ coordBlock X A =
              fun ω ↦ (X (Fin.last m) ω, coordBlock X (A'.image Fin.castSucc) ω) := by
          funext ω
          ext1
          · rfl
          · ext ⟨i, hi⟩; rfl
        rw [← hcomp]
        exact (condEntropyRVReal_comp_equiv_left
          (((coordBlockCongrEquivLocal α hA_eq).trans (coordBlockUnionEquiv α hdisj1).symm).trans
            ((singletonCoordEquivLocal α (Fin.last m)).prodCongr (MeasurableEquiv.refl _)))
          (aemeasurable_coordBlock hX A) (aemeasurable_coordBlock hX Aᶜ)).symm
      have hcond_last :
          condEntropyRVReal (X (Fin.last m))
            (fun ω ↦ (coordBlock X (A'.image Fin.castSucc) ω, coordBlock X Aᶜ ω)) P =
            condEntropyRVReal (X (Fin.last m)) (coordBlock X (Finset.Iio (Fin.last m))) P := by
        have hcomp :
            (coordBlockCongrEquivLocal α hunion_Iio) ∘ (coordBlockUnionEquiv α hdisj2) ∘
              (fun ω ↦ (coordBlock X (A'.image Fin.castSucc) ω, coordBlock X Aᶜ ω)) =
              coordBlock X (Finset.Iio (Fin.last m)) := by
          funext ω
          ext i
          rcases i with ⟨i, hi⟩
          dsimp only [Function.comp_apply, coordBlockCongrEquivLocal, coordBlockUnionEquiv,
            MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, coordBlock_apply]
          by_cases h : i ∈ A'.image Fin.castSucc <;> simp [h]
        rw [← hcomp]
        exact (condEntropyRVReal_comp_equiv_right
          ((coordBlockUnionEquiv α hdisj2).trans (coordBlockCongrEquivLocal α hunion_Iio))
          (hX (Fin.last m))
          ((aemeasurable_coordBlock hX _).prodMk (aemeasurable_coordBlock hX _))).symm
      have hchain :
          condEntropyRVReal (coordBlock X A) (coordBlock X Aᶜ) P =
            condEntropyRVReal (coordBlock X (A'.image Fin.castSucc)) (coordBlock X Aᶜ) P +
              condEntropyRVReal (X (Fin.last m))
                (coordBlock X (Finset.Iio (Fin.last m))) P := by
        rw [hsplit_left, condEntropyRVReal_prod_left (hX (Fin.last m))
          (aemeasurable_coordBlock hX _) (aemeasurable_coordBlock hX _), hcond_last]
      have hsum_A :
          (∑ i ∈ A, condEntropyRVReal (X i) (coordBlock X (Finset.Iio i)) P) =
            (∑ i ∈ A'.image Fin.castSucc,
              condEntropyRVReal (X i) (coordBlock X (Finset.Iio i)) P) +
            condEntropyRVReal (X (Fin.last m)) (coordBlock X (Finset.Iio (Fin.last m))) P := by
        rw [hA_eq, Finset.sum_union hdisj1, Finset.sum_singleton, add_comm]
      have hAc_ent :
          condEntropyRVReal (coordBlock X (A'.image Fin.castSucc)) (coordBlock X Aᶜ) P =
            condEntropyRVReal (coordBlock X (A'.image Fin.castSucc))
              (coordBlock X (A'ᶜ.image Fin.castSucc)) P :=
        condEntropyRVReal_coordBlock_congr X P (aemeasurable_coordBlock hX _) hX hAc_eq
      rw [hchain, hsum_A, hAc_ent, ← hsum_cast]
      exact add_le_add hstep_ih le_rfl
    · have hA_eq : A = A'.image Fin.castSucc := by
        ext i
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · simp [hlast]
        · simp [hA'_mem j]
      have hcomp_A : (coordBlockCongrEquivLocal α hA_eq) ∘ coordBlock X A =
          coordBlock X (A'.image Fin.castSucc) := by
        funext ω i; simp [coordBlockCongrEquivLocal, coordBlock_apply]
      calc
        condEntropyRVReal (coordBlock X A) (coordBlock X Aᶜ) P
          ≤ condEntropyRVReal (coordBlock X A) (coordBlock X (A'ᶜ.image Fin.castSucc)) P :=
              condEntropyRVReal_coordBlock_mono_right (aemeasurable_coordBlock hX A) hX hA'c_sub
        _ = condEntropyRVReal (coordBlock X (A'.image Fin.castSucc))
              (coordBlock X (A'ᶜ.image Fin.castSucc)) P := by
              rw [← hcomp_A]
              exact (condEntropyRVReal_comp_equiv_left (coordBlockCongrEquivLocal α hA_eq)
                (aemeasurable_coordBlock hX A) (aemeasurable_coordBlock hX _)).symm
        _ ≤ ∑ j ∈ A', condEntropyRVReal (X j.castSucc)
              (coordBlock X (Finset.Iio j.castSucc)) P := hstep_ih
        _ = ∑ i ∈ A, condEntropyRVReal (X i) (coordBlock X (Finset.Iio i)) P := by
              rw [hsum_cast, ← hA_eq]

/-- Any rate vector dominating the prefix-conditioned entropies $H_{P,\mathbb{R}}(X_i \mid X_{S_i})$
for subsets $S_i \subseteq \{0, \dots, i - 1\}$ is Slepian–Wolf admissible. -/
theorem isSlepianWolfAdmissible_of_subset_prefix_le {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {α : Fin N → Type*} [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)]
    [∀ i, MeasurableSingletonClass (α i)] (X : ∀ i : Fin N, Ω → α i) (P : Measure Ω)
    [IsProbabilityMeasure P] (hX : ∀ i, AEMeasurable (X i) P)
    (S : Fin N → Finset (Fin N)) (hS : ∀ i, S i ⊆ Finset.Iio i) (R : Fin N → ℝ)
    (hR : ∀ i, condEntropyRVReal (X i) (coordBlock X (S i)) P ≤ R i) :
    IsSlepianWolfAdmissible X P R := by
  rw [isSlepianWolfAdmissible_iff]
  intro A _
  calc
    condEntropyRVReal (coordBlock X A) (coordBlock X Aᶜ) P
      ≤ ∑ i ∈ A, condEntropyRVReal (X i) (coordBlock X (Finset.Iio i)) P :=
          condEntropyRVReal_subset_compl_le_sum_Iio X P hX A
    _ ≤ ∑ i ∈ A, condEntropyRVReal (X i) (coordBlock X (S i)) P :=
          Finset.sum_le_sum fun i _ ↦ condEntropyRVReal_coordBlock_mono_right (hX i) hX (hS i)
    _ ≤ ∑ i ∈ A, R i :=
          Finset.sum_le_sum fun i _ ↦ hR i

/-- **Existence of an admissible rate allocation achieving a prefix total rate bound**:
for `[NeZero N]`, whenever $S_i \subseteq \{0, \dots, i - 1\}$ for every $i$ and
$H_{P,\mathbb{R}}(X_0) + \sum_{i \ne 0} H_{P,\mathbb{R}}(X_i \mid X_{S_i}) \le R_T$, there exists
a Slepian–Wolf admissible rate vector `R` with total rate `totalRate R = R_T`. -/
theorem exists_isSlepianWolfAdmissible_of_subset_prefix_bound_le {Ω : Type*} [MeasurableSpace Ω]
    {N : ℕ} [NeZero N] {α : Fin N → Type*} [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)]
    [∀ i, MeasurableSingletonClass (α i)] (X : ∀ i : Fin N, Ω → α i) (P : Measure Ω)
    [IsProbabilityMeasure P] (hX : ∀ i, AEMeasurable (X i) P)
    (S : Fin N → Finset (Fin N)) (hS : ∀ i, S i ⊆ Finset.Iio i) (R_T : ℝ)
    (hRT : shannonEntropyRVReal (X 0) P +
      ∑ i ∈ Finset.univ.erase (0 : Fin N), condEntropyRVReal (X i) (coordBlock X (S i)) P ≤ R_T) :
    ∃ R : Fin N → ℝ, IsSlepianWolfAdmissible X P R ∧ totalRate R = R_T := by
  let B : ℝ := shannonEntropyRVReal (X 0) P +
    ∑ i ∈ Finset.univ.erase (0 : Fin N), condEntropyRVReal (X i) (coordBlock X (S i)) P
  let R : Fin N → ℝ := fun i ↦
    if i = 0 then shannonEntropyRVReal (X 0) P + (R_T - B)
    else condEntropyRVReal (X i) (coordBlock X (S i)) P
  have hS0 : S 0 = ∅ := by
    have hIio0 : Finset.Iio (0 : Fin N) = ∅ := by ext j; simp
    exact Finset.subset_empty.mp (hIio0 ▸ hS 0)
  have hcond0 : condEntropyRVReal (X 0) (coordBlock X (S 0)) P = shannonEntropyRVReal (X 0) P := by
    rw [condEntropyRVReal_coordBlock_congr X P (hX 0) hX hS0,
      condEntropyRVReal_coordBlock_empty X (hX 0)]
  refine ⟨R, isSlepianWolfAdmissible_of_subset_prefix_le X P hX S hS R fun i ↦ ?_, ?_⟩
  · by_cases hi : i = 0
    · subst hi
      simp only [R, ↓reduceIte, hcond0]
      linarith
    · simp only [R, hi, ↓reduceIte, le_rfl]
  · rw [totalRate_apply, ← Finset.add_sum_erase Finset.univ R (Finset.mem_univ (0 : Fin N))]
    have hsum_erase :
        (∑ i ∈ Finset.univ.erase (0 : Fin N), R i) =
          ∑ i ∈ Finset.univ.erase (0 : Fin N),
            condEntropyRVReal (X i) (coordBlock X (S i)) P := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      simp [R, Finset.ne_of_mem_erase hi]
    simp only [R, ↓reduceIte, hsum_erase]
    dsimp only [B]
    ring

/-- Conditioning on the empty prefix `coordBlock X (Finset.Iio 0)` recovers the unconditional
Shannon entropy `shannonEntropyRVReal (X 0) P`. -/
theorem condEntropyRVReal_coordBlock_Iio_zero {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    [NeZero N] {α : Fin N → Type*} [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)]
    [∀ i, MeasurableSingletonClass (α i)] (X : ∀ i : Fin N, Ω → α i) (P : Measure Ω)
    [IsProbabilityMeasure P] (hX0 : AEMeasurable (X 0) P) :
    condEntropyRVReal (X 0) (coordBlock X (Finset.Iio (0 : Fin N))) P =
      shannonEntropyRVReal (X 0) P := by
  have hiio : Finset.Iio (0 : Fin N) = ∅ := by ext j; simp
  rw [hiio, condEntropyRVReal_coordBlock_empty X hX0]

/-- Chain-rule decomposition of joint Shannon entropy on `Fin n` in `coordBlock` form:
$H_{P,\mathbb{R}}(U_0, \dots, U_{n-1}) = H_{P,\mathbb{R}}(U_0) + \sum_{i \ne 0}
H_{P,\mathbb{R}}(U_i \mid U_{< i})$. -/
theorem shannonEntropyRVReal_eq_add_sum_erase_zero {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} [NeZero n] {α : Fin n → Type*} [∀ i, Fintype (α i)]
    [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSingletonClass (α i)]
    (U : ∀ i : Fin n, Ω → α i) (P : Measure Ω) [IsProbabilityMeasure P]
    (hU : ∀ i, AEMeasurable (U i) P) :
    shannonEntropyRVReal (fun ω i ↦ U i ω) P =
      shannonEntropyRVReal (U 0) P +
        ∑ i ∈ Finset.univ.erase (0 : Fin n),
          condEntropyRVReal (U i) (coordBlock U (Finset.Iio i)) P := by
  rw [shannonEntropyRVReal_pi_fin hU]
  have hterm : ∀ k : Fin n,
      condEntropyRVReal (U k)
          (fun ω (j : Fin k.val) ↦ U ⟨j.val, j.isLt.trans k.isLt⟩ ω) P =
        condEntropyRVReal (U k) (coordBlock U (Finset.Iio k)) P := fun k ↦ by
    let e : (∀ j : Fin k.val, α ⟨j.val, j.isLt.trans k.isLt⟩) ≃ᵐ
        (∀ j : ↥(Finset.Iio k), α j.1) :=
      { toEquiv :=
          { toFun := fun f j ↦ f ⟨j.1.val, Fin.lt_def.mp (Finset.mem_Iio.mp j.2)⟩
            invFun := fun g j ↦ g ⟨⟨j.val, j.isLt.trans k.isLt⟩, Finset.mem_Iio.mpr j.isLt⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
        measurable_toFun := Measurable.of_discrete
        measurable_invFun := Measurable.of_discrete }
    have hcomp : e ∘ (fun ω (j : Fin k.val) ↦ U ⟨j.val, j.isLt.trans k.isLt⟩ ω) =
        coordBlock U (Finset.Iio k) := rfl
    rw [← hcomp]
    exact (condEntropyRVReal_comp_equiv_right e (hU k)
      (AEMeasurable.of_eval fun j : Fin k.val ↦ hU ⟨j.val, j.isLt.trans k.isLt⟩)).symm
  simp_rw [hterm]
  rw [← Finset.add_sum_erase Finset.univ
    (fun k : Fin n ↦ condEntropyRVReal (U k) (coordBlock U (Finset.Iio k)) P)
    (Finset.mem_univ (0 : Fin n)),
    condEntropyRVReal_coordBlock_Iio_zero U P (hU 0)]

/-! ### Base-2 (bits/symbol) entropy and Slepian–Wolf rate scaling -/

/-- Base-2 (bits) discrete Shannon entropy $H_{P,2}(U) = (\log 2)^{-1} H_{P,\mathbb{R}}(U)$. -/
def shannonEntropyRVBits {Ω Y : Type*} [MeasurableSpace Ω] [Fintype Y] [MeasurableSpace Y]
    (U : Ω → Y) (P : Measure Ω) : ℝ :=
  (Real.log 2)⁻¹ * shannonEntropyRVReal U P

/-- Definitional unfolding of `shannonEntropyRVBits`. -/
lemma shannonEntropyRVBits_def {Ω Y : Type*} [MeasurableSpace Ω] [Fintype Y] [MeasurableSpace Y]
    (U : Ω → Y) (P : Measure Ω) :
    shannonEntropyRVBits U P = (Real.log 2)⁻¹ * shannonEntropyRVReal U P := by rfl

/-- Evaluation of `shannonEntropyRVBits` in terms of natural-logarithm `shannonEntropyRVReal`. -/
@[simp, grind =] theorem shannonEntropyRVBits_apply {Ω Y : Type*} [MeasurableSpace Ω]
    [Fintype Y] [MeasurableSpace Y] (U : Ω → Y) (P : Measure Ω) :
    shannonEntropyRVBits U P = (Real.log 2)⁻¹ * shannonEntropyRVReal U P := by rfl

/-- Base-2 (bits) conditional Shannon entropy
$H_{P,2}(U \mid V) = (\log 2)^{-1} H_{P,\mathbb{R}}(U \mid V)$. -/
def condEntropyRVBits {Ω X Y : Type*} [MeasurableSpace Ω] [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSpace Y] (U : Ω → X) (V : Ω → Y) (P : Measure Ω) : ℝ :=
  (Real.log 2)⁻¹ * condEntropyRVReal U V P

/-- Definitional unfolding of `condEntropyRVBits`. -/
lemma condEntropyRVBits_def {Ω X Y : Type*} [MeasurableSpace Ω] [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSpace Y] (U : Ω → X) (V : Ω → Y) (P : Measure Ω) :
    condEntropyRVBits U V P = (Real.log 2)⁻¹ * condEntropyRVReal U V P := by rfl

/-- Evaluation of `condEntropyRVBits` in terms of natural-logarithm `condEntropyRVReal`. -/
@[simp, grind =] theorem condEntropyRVBits_apply {Ω X Y : Type*} [MeasurableSpace Ω]
    [Fintype X] [Fintype Y] [MeasurableSpace X] [MeasurableSpace Y]
    (U : Ω → X) (V : Ω → Y) (P : Measure Ω) :
    condEntropyRVBits U V P = (Real.log 2)⁻¹ * condEntropyRVReal U V P := by rfl

/-- Base-2 Shannon entropy of an a.e.-measurable random variable is nonnegative. -/
theorem shannonEntropyRVBits_nonneg {Ω Y : Type*} [MeasurableSpace Ω] [Fintype Y]
    [MeasurableSpace Y] {U : Ω → Y} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : AEMeasurable U P) :
    0 ≤ shannonEntropyRVBits U P := by
  have : IsProbabilityMeasure (P.map U) :=
    (Measure.isProbabilityMeasure_map_iff hU).mpr inferInstance
  rw [shannonEntropyRVBits_apply]
  exact mul_nonneg (inv_nonneg.mpr (Real.log_pos one_lt_two).le)
    (shannonEntropyReal_nonneg (P.map U))

/-- Base-2 conditional Shannon entropy is nonnegative. -/
theorem condEntropyRVBits_nonneg {Ω X Y : Type*} [MeasurableSpace Ω] [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSingletonClass X]
    [MeasurableSingletonClass Y] (U : Ω → X) (V : Ω → Y) (P : Measure Ω)
    [IsProbabilityMeasure P] :
    0 ≤ condEntropyRVBits U V P := by
  rw [condEntropyRVBits_apply]
  exact mul_nonneg (inv_nonneg.mpr (Real.log_pos one_lt_two).le)
    (condEntropyRVReal_nonneg U V P)

/-- A bit-rate vector `R : Fin N → ℝ` corresponds to a Slepian–Wolf admissible nat-rate vector
`Real.log 2 • R` if and only if every nonempty subset `A` satisfies the base-2 conditional
entropy bound $H_{P,2}(X_A \mid X_{A^c}) \le \sum_{i \in A} R_i$. -/
theorem isSlepianWolfAdmissible_bits_iff {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {α : Fin N → Type*} [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)]
    (X : ∀ i : Fin N, Ω → α i) (P : Measure Ω) (R : Fin N → ℝ) :
    IsSlepianWolfAdmissible X P (Real.log 2 • R) ↔
      ∀ A : Finset (Fin N), A.Nonempty →
        condEntropyRVBits (coordBlock X A) (coordBlock X Aᶜ) P ≤ ∑ i ∈ A, R i := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [isSlepianWolfAdmissible_iff]
  refine forall₂_congr fun A _ ↦ ?_
  simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, condEntropyRVBits_apply]
  exact ⟨fun h ↦ (inv_mul_le_iff₀ hlog2).2 h, fun h ↦ (inv_mul_le_iff₀ hlog2).1 h⟩

/-- Multi-node total bit-rate lower bound: if `R : Fin N → ℝ` is Slepian–Wolf admissible in
bits/symbol (`IsSlepianWolfAdmissible X P (Real.log 2 • R)`), then
$H_{P,2}(X_0, \dots, X_{N-1}) \le \sum_{i=0}^{N-1} R_i$. -/
theorem shannonEntropyRVBits_le_totalRate_of_isSlepianWolfAdmissible {Ω : Type*} [MeasurableSpace Ω]
    {N : ℕ} [NeZero N] {α : Fin N → Type*} [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)]
    [∀ i, MeasurableSingletonClass (α i)] (X : ∀ i : Fin N, Ω → α i) (P : Measure Ω)
    [IsProbabilityMeasure P] (hX : ∀ i, AEMeasurable (X i) P) (R : Fin N → ℝ)
    (hR : IsSlepianWolfAdmissible X P (Real.log 2 • R)) :
    shannonEntropyRVBits (fun ω i ↦ X i ω) P ≤ totalRate R := by
  have h := shannonEntropyRVReal_le_totalRate_of_isSlepianWolfAdmissible X P hX
    (Real.log 2 • R) hR
  rw [totalRate_smul] at h
  rw [shannonEntropyRVBits_apply, inv_mul_le_iff₀ (Real.log_pos one_lt_two)]
  exact h

/-- **Existence of an admissible bit-rate allocation achieving a prefix total rate bound**:
for `[NeZero N]`, whenever $S_i \subseteq \{0, \dots, i - 1\}$ for every $i$ and
$H_{P,2}(X_0) + \sum_{i \ne 0} H_{P,2}(X_i \mid X_{S_i}) \le R_T$, there exists a base-2
Slepian–Wolf admissible rate vector `R` with total rate `totalRate R = R_T`. -/
theorem exists_isSlepianWolfAdmissible_bits_of_subset_prefix_bound_le {Ω : Type*}
    [MeasurableSpace Ω] {N : ℕ} [NeZero N] {α : Fin N → Type*} [∀ i, Fintype (α i)]
    [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSingletonClass (α i)]
    (X : ∀ i : Fin N, Ω → α i) (P : Measure Ω) [IsProbabilityMeasure P]
    (hX : ∀ i, AEMeasurable (X i) P) (S : Fin N → Finset (Fin N)) (hS : ∀ i, S i ⊆ Finset.Iio i)
    (R_T : ℝ)
    (hRT : shannonEntropyRVBits (X 0) P +
      ∑ i ∈ Finset.univ.erase (0 : Fin N), condEntropyRVBits (X i) (coordBlock X (S i)) P ≤ R_T) :
    ∃ R : Fin N → ℝ, IsSlepianWolfAdmissible X P (Real.log 2 • R) ∧ totalRate R = R_T := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hRT' : shannonEntropyRVReal (X 0) P +
      ∑ i ∈ Finset.univ.erase (0 : Fin N), condEntropyRVReal (X i) (coordBlock X (S i)) P ≤
        Real.log 2 * R_T := by
    rw [shannonEntropyRVBits_apply] at hRT
    simp_rw [condEntropyRVBits_apply, ← Finset.mul_sum, ← mul_add] at hRT
    exact (inv_mul_le_iff₀ hlog2).mp hRT
  obtain ⟨R', hR', htot'⟩ := exists_isSlepianWolfAdmissible_of_subset_prefix_bound_le X P hX S hS
    (Real.log 2 * R_T) hRT'
  refine ⟨(Real.log 2)⁻¹ • R', ?_, ?_⟩
  · have hsmul : Real.log 2 • ((Real.log 2)⁻¹ • R') = R' := by
      ext i; simp [smul_eq_mul, mul_inv_cancel_left₀ hlog2.ne']
    rwa [hsmul]
  · rw [totalRate_smul, htot', inv_mul_cancel_left₀ hlog2.ne']

end Papers.arxiv_2104_09925

end
