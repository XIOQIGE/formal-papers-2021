module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ghurumuruhan Ganesan, "A Schwartz-Zippel
   Type Estimate for Homogenous Finite Field Polynomials", arXiv:2112.05618v1,
   https://arxiv.org/abs/2112.05618. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_05618.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Zero-Probability Recursion and Zero-Set Cardinality Bounds

Probabilistic recursion and affine zero-set cardinality bounds for nonzero multilinear homogeneous
polynomials over finite fields from `arXiv:2112.05618v1`, proved under standard Lean axioms.

## Source correspondence

* `ICMC_134_AAM_template.tex`, `\label{thm1}`, `\label{z_est}`: `zeroSet_ncard_ge`,
  `zeroSet_ncard_le`, `zeroSet_ncard_bounds`, `ncard_zeroSet_subsetMonomial`,
  `one_add_pow_sub_pow_le`, `zeroSet_ncard_order_bounds`, `zeroProb_le_schwartz_zippel`,
  `zeroSet_ncard_le_schwartz_zippel`.
* `ICMC_134_AAM_template.tex`, `\label{pf_thm1}`, `\label{pm_est}`, `\label{q_eq}`,
  `\label{rec_eq}`, `\label{gen_3}`, `\label{q_0_est}`, `\label{gen_zz}`: `zeroProb_deg_one`,
  `maxZeroProb_one`, `exists_var_decomp`, `zeroProb_decomp_eq`, `condEventProb`,
  `condZeroProb_decomp_of_ne_zero`, `eventProb_ne_zero_and_decomp_eq_sum`,
  `eventProb_ne_zero_and_decomp_eq_zero`, `eventProb_eval_comp_succ_eq_zeroProb`.
* `ICMC_134_AAM_template.tex`, `\label{gen_one2}`, `\label{gen_three}`, `\label{pk_est_gen}`,
  `\label{gne_uu}`: `maxZeroProb_le_rec`, `maxZeroProb_le_iter_geom`, `maxZeroProb_le_iter`,
  `maxZeroProb_le`, `zeroProb_le`, `zeroProb_decomp_ge`, `zeroProb_ge`.
-/

public section

namespace Papers.arxiv_2112_05618

/-! ### Finite-field cardinality and coordinate-conditioning helpers -/

private lemma two_le_card (F : Type*) [Field F] [Fintype F] : 2 ≤ Fintype.card F :=
  Fintype.one_lt_card

private lemma card_pos_real (F : Type*) [Field F] [Fintype F] : 0 < (Fintype.card F : ℝ) := by
  exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) (two_le_card F))

private lemma one_sub_inv_card_nonneg (F : Type*) [Field F] [Fintype F] :
    0 ≤ 1 - (Fintype.card F : ℝ)⁻¹ := by
  have h1 : (1 : ℝ) ≤ Fintype.card F := by
    exact_mod_cast (le_trans (by decide : 1 ≤ 2) (two_le_card F))
  linarith [inv_le_one_of_one_le₀ h1]

private lemma one_sub_inv_card_eq_div (F : Type*) [Field F] [Fintype F] :
    1 - (Fintype.card F : ℝ)⁻¹ = ((Fintype.card F - 1 : ℕ) : ℝ) / (Fintype.card F : ℝ) := by
  rw [Nat.cast_sub (le_trans (by decide : 1 ≤ 2) (two_le_card F)), Nat.cast_one, sub_div,
    div_self (card_pos_real F).ne', one_div]

private lemma ncard_eq_ncard_inter_coord_mul_card {ι F : Type*} [DecidableEq ι] [Fintype F]
    {B : Set (ι → F)} (i₀ : ι) (c : F)
    (hB_indep : ∀ r : ι → F, ∀ x : F, Function.update r i₀ x ∈ B ↔ r ∈ B) :
    B.ncard = ({r : ι → F | r i₀ = c} ∩ B).ncard * Fintype.card F := by
  let E₀ : Set (ι → F) := {r : ι → F | r i₀ = c} ∩ B
  let f : E₀ × F → (ι → F) := fun p ↦ Function.update p.1.1 i₀ p.2
  have hinj : Function.Injective f := by
    rintro ⟨⟨r₁, hr₁⟩, x₁⟩ ⟨⟨r₂, hr₂⟩, x₂⟩ hEq
    refine Prod.ext (Subtype.ext (funext fun j ↦ ?_)) (by simpa [f] using congrFun hEq i₀)
    by_cases hj : j = i₀
    · subst hj; exact hr₁.1.trans hr₂.1.symm
    · simpa [f, Function.update_of_ne hj] using congrFun hEq j
  have himg : f '' Set.univ = B := by
    ext r; simp only [Set.mem_image, Set.mem_univ, true_and, Prod.exists, Subtype.exists]
    refine ⟨fun ⟨r', ⟨_, hr'B⟩, x, h⟩ ↦ h ▸ (hB_indep r' x).mpr hr'B, fun hrB ↦
      ⟨Function.update r i₀ c, ⟨Function.update_self i₀ c r, (hB_indep r c).mpr hrB⟩, r i₀, ?_⟩⟩
    simp [f, Function.update_idem, Function.update_eq_self]
  conv_lhs => rw [← himg]
  rw [Set.ncard_image_of_injective _ hinj, Set.ncard_univ, Nat.card_prod, Nat.card_coe_set_eq,
    Nat.card_eq_fintype_card]

private lemma eventProb_filter_eq_inv_card_of_coord {ι F : Type*} [DecidableEq ι] [Fintype ι]
    [Field F] [Fintype F] {B E : Set (ι → F)} (hB : ∃ r ∈ B, r ∈ (iidUniformPMF ι F).support)
    (i₀ : ι) (c : F) (hB_indep : ∀ r : ι → F, ∀ x : F, Function.update r i₀ x ∈ B ↔ r ∈ B)
    (hEB : ∀ r ∈ B, r ∈ E ↔ r i₀ = c) :
    eventProb ((iidUniformPMF ι F).filter B hB) E = (Fintype.card F : ℝ)⁻¹ := by
  let μ := iidUniformPMF ι F
  have hinter : E ∩ B = {r : ι → F | r i₀ = c} ∩ B :=
    Set.ext fun r ↦ ⟨fun ⟨hrE, hrB⟩ ↦ ⟨(hEB r hrB).mp hrE, hrB⟩,
      fun ⟨hrc, hrB⟩ ↦ ⟨(hEB r hrB).mpr hrc, hrB⟩⟩
  have ⟨r₀, hr₀, _⟩ := hB
  have hBne : eventProb μ B ≠ 0 := by
    rw [eventProb_iidUniformPMF_eq_ncard_div]
    exact div_ne_zero (Nat.cast_ne_zero.mpr ((Set.ncard_pos B.toFinite).mpr ⟨r₀, hr₀⟩).ne')
      (pow_ne_zero _ (card_pos_real F).ne')
  have hmul : eventProb (μ.filter B hB) E * eventProb μ B * (Fintype.card F : ℝ) =
      eventProb μ B := by
    rw [eventProb_filter_mul μ hB E, hinter, eventProb_iidUniformPMF_eq_ncard_div,
      eventProb_iidUniformPMF_eq_ncard_div, ncard_eq_ncard_inter_coord_mul_card i₀ c hB_indep,
      Nat.cast_mul, div_mul_eq_mul_div, mul_comm]
  exact eq_inv_of_mul_eq_one_left (mul_left_cancel₀ hBne (by linarith))

/-! ### Base case `k = 1` -/

/-- Every nonzero multilinear homogeneous polynomial of degree `1` over a finite field vanishes
with probability `(card F)⁻¹` under independent uniformly random inputs. -/
theorem zeroProb_deg_one {σ F : Type*} [Fintype σ] [Field F] [Fintype F]
    {Q : MvPolynomial σ F} (hQ : IsMultilinearHomogeneous 1 Q) :
    zeroProb Q = (Fintype.card F : ℝ)⁻¹ := by
  classical
  obtain ⟨δ, ⟨I₀, hI₀card, hδI₀⟩, rfl⟩ := isMultilinearHomogeneous_iff_exists_subsetPoly.mp hQ
  obtain ⟨i₀, rfl⟩ := Finset.card_eq_one.mp hI₀card
  let α : σ → F := fun i ↦ δ {i}
  have heval : ∀ r : σ → F, MvPolynomial.eval r (subsetPoly 1 δ) = ∑ i : σ, α i * r i :=
    fun r ↦ by
    rw [eval_subsetPoly]; symm
    refine Finset.sum_bij (fun i _ ↦ ({i} : Finset σ))
      (fun i _ ↦ Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_singleton i⟩)
      (fun _ _ _ _ h ↦ Finset.singleton_injective h) (fun I hI ↦ ?_) (fun i _ ↦ by simp [α])
    obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp (Finset.mem_powersetCard.mp hI).2
    exact ⟨i, Finset.mem_univ i, rfl⟩
  let μ : PMF (σ → F) := iidUniformPMF σ F
  let B : ({j : σ // j ≠ i₀} → F) → Set (σ → F) :=
    fun a ↦ {r | ∀ j : {j : σ // j ≠ i₀}, r j.1 = a j}
  have hBsupp : ∀ a, ∃ r ∈ B a, r ∈ μ.support := fun a ↦
    ⟨fun k ↦ if hk : k = i₀ then 0 else a ⟨k, hk⟩, fun j ↦ by simp [j.2], by simp [μ]⟩
  have hcond : ∀ a, eventProb (μ.filter (B a) (hBsupp a)) (zeroSet (subsetPoly 1 δ)) =
      (Fintype.card F : ℝ)⁻¹ := fun a ↦ by
    let c : F := -(α i₀)⁻¹ * ∑ j : {j : σ // j ≠ i₀}, α j.1 * a j
    refine eventProb_filter_eq_inv_card_of_coord (hBsupp a) i₀ c
      (fun r x ↦ ⟨fun hr j ↦ by simpa [Function.update_of_ne j.2] using hr j,
        fun hr j ↦ by simpa [Function.update_of_ne j.2] using hr j⟩) fun r hrB ↦ ?_
    rw [mem_zeroSet_iff, heval r, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    have hrest : ∑ j ∈ Finset.univ.erase i₀, α j * r j = ∑ j : {j : σ // j ≠ i₀}, α j.1 * a j :=
      Finset.sum_bij (fun j hj ↦ ⟨j, Finset.ne_of_mem_erase hj⟩) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Subtype.ext_iff.mp h)
        (fun ⟨j, hj⟩ _ ↦ ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩, rfl⟩)
        fun j hj ↦ by rw [hrB ⟨j, Finset.ne_of_mem_erase hj⟩]
    rw [hrest]
    refine ⟨fun h0 ↦ ?_, fun hri₀ ↦ ?_⟩
    · calc r i₀ = (α i₀)⁻¹ * (α i₀ * r i₀) := by rw [inv_mul_cancel_left₀ hδI₀]
        _ = c := by rw [eq_neg_of_add_eq_zero_left h0]; ring
    · rw [hri₀]; dsimp only [c]
      rw [← mul_assoc, mul_neg, mul_inv_cancel₀ hδI₀, neg_one_mul, neg_add_cancel]
  have hdisjB : ((Finset.univ : Finset ({j : σ // j ≠ i₀} → F)) :
      Set ({j : σ // j ≠ i₀} → F)).PairwiseDisjoint B := fun _ _ _ _ hne ↦
    Set.disjoint_left.mpr fun _ hr₁ hr₂ ↦ hne (funext fun j ↦ (hr₁ j).symm.trans (hr₂ j))
  have hunivB : (⋃ a ∈ (Finset.univ : Finset ({j : σ // j ≠ i₀} → F)), B a) = Set.univ := by
    ext r; simp only [Set.mem_iUnion, Finset.mem_univ, Set.mem_univ, iff_true]
    exact ⟨fun j ↦ r j.1, trivial, fun _ ↦ rfl⟩
  have hterm : ∀ a, eventProb μ (zeroSet (subsetPoly 1 δ) ∩ B a) =
      (Fintype.card F : ℝ)⁻¹ * eventProb μ (B a) := fun a ↦ by
    rw [← eventProb_filter_mul μ (hBsupp a), hcond a]
  rw [zeroProb_def]
  change eventProb μ (zeroSet (subsetPoly 1 δ)) = (Fintype.card F : ℝ)⁻¹
  rw [← Set.inter_univ (zeroSet (subsetPoly 1 δ)), ← hunivB, Set.inter_iUnion₂,
    eventProb_biUnion μ (fun _ ha₁ _ ha₂ hne ↦
      (hdisjB ha₁ ha₂ hne).mono Set.inter_subset_right Set.inter_subset_right)]
  simp_rw [hterm, ← Finset.mul_sum, ← eventProb_biUnion μ hdisjB, hunivB, eventProb_univ, mul_one]

/-- For `1 ≤ m`, `maxZeroProb F 1 m = (card F)⁻¹`. -/
theorem maxZeroProb_one (F : Type*) [Field F] [Fintype F] {m : ℕ} (hm : 1 ≤ m) :
    maxZeroProb F 1 m = (Fintype.card F : ℝ)⁻¹ := by
  refine le_antisymm ((maxZeroProb_le_iff hm).mpr fun Q hQ ↦ (zeroProb_deg_one hQ).le) ?_
  obtain ⟨Q, hQ, hQeq⟩ := exists_isMultilinearHomogeneous_zeroProb_eq_maxZeroProb F hm
  rw [← hQeq, zeroProb_deg_one hQ]

/-! ### Variable decomposition -/

private lemma rename_subsetMonomial_emb {σ τ R : Type*} [CommSemiring R]
    (f : σ ↪ τ) (I : Finset σ) :
    MvPolynomial.rename f (subsetMonomial R I) = subsetMonomial R (I.map f) := by
  rw [subsetMonomial_def, subsetMonomial_def, map_prod, Finset.prod_map]
  simp [MvPolynomial.rename_X]

private lemma rename_equiv_subsetPoly {σ τ R : Type*} [Fintype σ] [Fintype τ] [CommSemiring R]
    (e : σ ≃ τ) (k : ℕ) (δ : Finset σ → R) :
    MvPolynomial.rename e (subsetPoly k δ) =
      subsetPoly k (fun J ↦ δ (J.map e.symm.toEmbedding)) := by
  classical
  rw [subsetPoly_def, subsetPoly_def, map_sum]
  refine Finset.sum_bij (fun I _ ↦ I.map e.toEmbedding)
    (fun I hI ↦ Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, (Finset.card_map _).trans (Finset.mem_powersetCard.mp hI).2⟩)
    (fun _ _ _ _ h ↦ Finset.map_injective e.toEmbedding h)
    (fun J hJ ↦ ⟨J.map e.symm.toEmbedding, Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, (Finset.card_map _).trans (Finset.mem_powersetCard.mp hJ).2⟩,
      by ext x; simp⟩) fun I _ ↦ ?_
  rw [map_mul, MvPolynomial.rename_C]
  change MvPolynomial.C (δ I) * MvPolynomial.rename (⇑e.toEmbedding) (subsetMonomial R I) = _
  have hmap : (I.map e.toEmbedding).map e.symm.toEmbedding = I := by ext x; simp
  rw [rename_subsetMonomial_emb, hmap]

/-- Up to coordinate permutation, any nonzero multilinear homogeneous polynomial of degree `k ≥ 1`
in `m + 1` variables decomposes as `X 0 * rename Fin.succ P + rename Fin.succ S` with `P` nonzero
multilinear homogeneous of degree `k - 1` and `S = 0` or multilinear homogeneous of degree `k`. -/
theorem exists_var_decomp {R : Type*} [CommSemiring R] {k m : ℕ} (hk : 1 ≤ k)
    {Q : MvPolynomial (Fin (m + 1)) R} (hQ : IsMultilinearHomogeneous k Q) :
    ∃ (e : Fin (m + 1) ≃ Fin (m + 1)) (P S : MvPolynomial (Fin m) R),
      IsMultilinearHomogeneous (k - 1) P ∧ (S = 0 ∨ IsMultilinearHomogeneous k S) ∧
      MvPolynomial.rename e Q =
        MvPolynomial.X 0 * MvPolynomial.rename Fin.succ P + MvPolynomial.rename Fin.succ S := by
  classical
  obtain ⟨δ, ⟨I₀, hI₀card, hδI₀⟩, rfl⟩ := isMultilinearHomogeneous_iff_exists_subsetPoly.mp hQ
  obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (by omega : 0 < I₀.card)
  let e : Fin (m + 1) ≃ Fin (m + 1) := Equiv.swap i₀ 0
  let δ' : Finset (Fin (m + 1)) → R := fun J ↦ δ (J.map e.symm.toEmbedding)
  let J₀ : Finset (Fin (m + 1)) := I₀.map e.toEmbedding
  have h0J₀ : (0 : Fin (m + 1)) ∈ J₀ := Finset.mem_map.mpr ⟨i₀, hi₀, Equiv.swap_apply_left i₀ 0⟩
  have hδ'J₀ : δ' J₀ ≠ 0 := by
    have hmap : J₀.map e.symm.toEmbedding = I₀ := by ext x; simp [J₀]
    simpa [δ', hmap] using hδI₀
  let emb : Fin m ↪ Fin (m + 1) := ⟨Fin.succ, Fin.succ_injective m⟩
  let pre : Finset (Fin (m + 1)) → Finset (Fin m) := fun J ↦ Finset.univ.filter (Fin.succ · ∈ J)
  have hpre_mem : ∀ {J}, (0 : Fin (m + 1)) ∈ J → insert 0 ((pre J).map emb) = J := fun {J} h0 ↦ by
    ext x; refine Fin.cases (by simp [h0]) (fun j ↦ by simp [pre, emb, Fin.succ_ne_zero]) x
  have hpre_card : ∀ {J}, J.card = k → (0 : Fin (m + 1)) ∈ J → (pre J).card = k - 1 :=
    fun {J} hJc h0 ↦ by
      have hc : (insert 0 ((pre J).map emb)).card = (pre J).card + 1 := by
        rw [Finset.card_insert_of_notMem (by simp [emb]), Finset.card_map]
      rw [hpre_mem h0, hJc] at hc; omega
  let δP : Finset (Fin m) → R := fun A ↦ δ' (insert 0 (A.map emb))
  let δS : Finset (Fin m) → R := fun B ↦ δ' (B.map emb)
  refine ⟨e, subsetPoly (k - 1) δP, subsetPoly k δS,
    isMultilinearHomogeneous_iff_exists_subsetPoly.mpr ⟨δP,
      ⟨pre J₀, hpre_card ((Finset.card_map _).trans hI₀card) h0J₀,
        by simpa [δP, hpre_mem h0J₀] using hδ'J₀⟩, rfl⟩, ?_, ?_⟩
  · by_cases hS : ∃ B : Finset (Fin m), B.card = k ∧ δS B ≠ 0
    · exact Or.inr (isMultilinearHomogeneous_iff_exists_subsetPoly.mpr ⟨δS, hS, rfl⟩)
    · push Not at hS; left; rw [subsetPoly_def]
      exact Finset.sum_eq_zero fun B hB ↦ by
        rw [hS B (Finset.mem_powersetCard.mp hB).2, map_zero, zero_mul]
  · rw [rename_equiv_subsetPoly e k δ]
    change subsetPoly k δ' = _
    rw [subsetPoly_def, ← Finset.sum_filter_add_sum_filter_not _
      (fun J : Finset (Fin (m + 1)) ↦ (0 : Fin (m + 1)) ∈ J)]
    congr 1
    · rw [subsetPoly_def, map_sum, Finset.mul_sum]; symm
      refine Finset.sum_bij (fun A _ ↦ insert 0 (A.map emb)) (fun A hA ↦ ?_)
        (fun A₁ _ A₂ _ hEq ↦ ?_) (fun J hJ ↦ ?_) (fun A _ ↦ ?_)
      · rw [Finset.mem_filter, Finset.mem_powersetCard]
        refine ⟨⟨Finset.subset_univ _, ?_⟩, Finset.mem_insert_self _ _⟩
        rw [Finset.card_insert_of_notMem (by simp [emb]), Finset.card_map,
          (Finset.mem_powersetCard.mp hA).2]; omega
      · have her := congrArg (fun s ↦ Finset.erase s 0) hEq
        rw [Finset.erase_insert (by simp [emb]), Finset.erase_insert (by simp [emb])] at her
        exact Finset.map_injective emb her
      · rcases Finset.mem_filter.mp hJ with ⟨hJc, h0J⟩
        exact ⟨pre J, Finset.mem_powersetCard.mpr
          ⟨Finset.subset_univ _, hpre_card (Finset.mem_powersetCard.mp hJc).2 h0J⟩, hpre_mem h0J⟩
      · rw [map_mul, MvPolynomial.rename_C]
        change MvPolynomial.X 0 *
          (MvPolynomial.C (δP A) * MvPolynomial.rename (⇑emb) (subsetMonomial R A)) = _
        rw [rename_subsetMonomial_emb, mul_left_comm, subsetMonomial_def, subsetMonomial_def,
          Finset.prod_insert (by simp [emb])]
    · rw [subsetPoly_def, map_sum]; symm
      refine Finset.sum_bij (fun B _ ↦ B.map emb)
        (fun B hB ↦ Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
          (Finset.card_map _).trans (Finset.mem_powersetCard.mp hB).2⟩, by simp [emb]⟩)
        (fun _ _ _ _ hEq ↦ Finset.map_injective emb hEq) (fun J hJ ↦ ?_) (fun B _ ↦ ?_)
      · rcases Finset.mem_filter.mp hJ with ⟨hJc, h0notJ⟩
        have hBeq : (pre J).map emb = J := by
          ext x; refine Fin.cases (by simp [emb, h0notJ]) (fun j ↦ by simp [pre, emb]) x
        refine ⟨pre J, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, hBeq⟩
        rw [← Finset.card_map emb, hBeq, (Finset.mem_powersetCard.mp hJc).2]
      · rw [map_mul, MvPolynomial.rename_C]
        change MvPolynomial.C (δS B) * MvPolynomial.rename (⇑emb) (subsetMonomial R B) = _
        rw [rename_subsetMonomial_emb]

/-! ### Partition and conditional zero-probability identities -/

private lemma eval_decomp_eq {R : Type*} [CommSemiring R] {m : ℕ}
    (P S : MvPolynomial (Fin m) R) (r : Fin (m + 1) → R) :
    MvPolynomial.eval r (MvPolynomial.X (0 : Fin (m + 1)) * MvPolynomial.rename Fin.succ P +
        MvPolynomial.rename Fin.succ S) =
      r 0 * MvPolynomial.eval (r ∘ Fin.succ) P + MvPolynomial.eval (r ∘ Fin.succ) S := by
  simp [MvPolynomial.eval_rename]

/-- Real-valued conditional probability `ℙ(E ∣ B)` under `μ : PMF Ω`, equal to
`eventProb (μ.filter B hB) E` when `B` meets `μ.support` and `0` otherwise. -/
noncomputable def condEventProb {Ω : Type*} (μ : PMF Ω) (B E : Set Ω) : ℝ := by
  classical
  exact if hB : ∃ ω ∈ B, ω ∈ μ.support then eventProb (μ.filter B hB) E else 0

lemma condEventProb_of_exists {Ω : Type*} (μ : PMF Ω) {B : Set Ω}
    (hB : ∃ ω ∈ B, ω ∈ μ.support) (E : Set Ω) :
    condEventProb μ B E = eventProb (μ.filter B hB) E := by dsimp [condEventProb]; split_ifs; rfl

lemma condEventProb_of_not_exists {Ω : Type*} (μ : PMF Ω) {B : Set Ω}
    (hB : ¬ ∃ ω ∈ B, ω ∈ μ.support) (E : Set Ω) :
    condEventProb μ B E = 0 := by dsimp [condEventProb]; split_ifs; rfl

lemma condEventProb_mul_eventProb {Ω : Type*} (μ : PMF Ω) (B E : Set Ω) :
    condEventProb μ B E * eventProb μ B = eventProb μ (E ∩ B) := by
  by_cases hB : ∃ ω ∈ B, ω ∈ μ.support
  · rw [condEventProb_of_exists μ hB, eventProb_filter_mul μ hB E]
  · rw [condEventProb_of_not_exists μ hB, zero_mul, eq_comm, eventProb_def]
    simp [(PMF.toOuterMeasure_apply_eq_zero_iff μ (E ∩ B)).mpr
      (Set.disjoint_left.mpr fun ω hωSupp hωEB ↦ hB ⟨ω, hωEB.2, hωSupp⟩)]

/-- Partition of the zero probability of `X 0 * rename Fin.succ R + rename Fin.succ S` according
to whether `R` vanishes on `r ∘ Fin.succ`. -/
theorem zeroProb_decomp_eq {F : Type*} [Field F] [Fintype F] {m : ℕ}
    (R S : MvPolynomial (Fin m) F) :
    zeroProb (MvPolynomial.X (0 : Fin (m + 1)) * MvPolynomial.rename Fin.succ R +
        MvPolynomial.rename Fin.succ S) =
      eventProb (iidUniformPMF (Fin (m + 1)) F)
        {r | MvPolynomial.eval (r ∘ Fin.succ) R = 0 ∧ MvPolynomial.eval (r ∘ Fin.succ) S = 0} +
      eventProb (iidUniformPMF (Fin (m + 1)) F)
        {r | MvPolynomial.eval (r ∘ Fin.succ) R ≠ 0 ∧ MvPolynomial.eval r
          (MvPolynomial.X (0 : Fin (m + 1)) * MvPolynomial.rename Fin.succ R +
            MvPolynomial.rename Fin.succ S) = 0} := by
  let Q := MvPolynomial.X (0 : Fin (m + 1)) * MvPolynomial.rename Fin.succ R +
    MvPolynomial.rename Fin.succ S
  let E₁ := {r : Fin (m + 1) → F |
    MvPolynomial.eval (r ∘ Fin.succ) R = 0 ∧ MvPolynomial.eval (r ∘ Fin.succ) S = 0}
  let E₂ := {r : Fin (m + 1) → F |
    MvPolynomial.eval (r ∘ Fin.succ) R ≠ 0 ∧ MvPolynomial.eval r Q = 0}
  have hunion : zeroSet Q = E₁ ∪ E₂ := by
    ext r; simp only [mem_zeroSet_iff, Set.mem_union, E₁, E₂, Set.mem_ofPred]
    refine ⟨fun hQ0 ↦ ?_, fun h ↦ h.elim (fun ⟨hR, hS⟩ ↦ by
      rw [eval_decomp_eq, hR, hS, mul_zero, add_zero]) And.right⟩
    by_cases hR0 : MvPolynomial.eval (r ∘ Fin.succ) R = 0
    · have h := eval_decomp_eq R S r; rw [hQ0, hR0, mul_zero, zero_add] at h
      exact Or.inl ⟨hR0, h.symm⟩
    · exact Or.inr ⟨hR0, hQ0⟩
  have hdisj : Disjoint E₁ E₂ := Set.disjoint_left.mpr fun _ hr₁ hr₂ ↦ hr₂.1 hr₁.1
  rw [zeroProb_def, hunion, eventProb_disjoint_union _ hdisj]

/-- Conditioned on `eval (r ∘ Fin.succ) R = a` (`a ≠ 0`) and `eval (r ∘ Fin.succ) S = b`,
`X 0 * rename Fin.succ R + rename Fin.succ S` vanishes with conditional probability
`(card F)⁻¹`. -/
theorem condZeroProb_decomp_of_ne_zero {F : Type*} [Field F] [Fintype F] {m : ℕ}
    (R S : MvPolynomial (Fin m) F) {a b : F} (ha : a ≠ 0)
    (hB : ∃ r ∈ {r : Fin (m + 1) → F |
        MvPolynomial.eval (r ∘ Fin.succ) R = a ∧ MvPolynomial.eval (r ∘ Fin.succ) S = b},
      r ∈ (iidUniformPMF (Fin (m + 1)) F).support) :
    eventProb ((iidUniformPMF (Fin (m + 1)) F).filter
        {r : Fin (m + 1) → F |
          MvPolynomial.eval (r ∘ Fin.succ) R = a ∧ MvPolynomial.eval (r ∘ Fin.succ) S = b} hB)
      (zeroSet (MvPolynomial.X (0 : Fin (m + 1)) * MvPolynomial.rename Fin.succ R +
        MvPolynomial.rename Fin.succ S)) = (Fintype.card F : ℝ)⁻¹ := by
  refine eventProb_filter_eq_inv_card_of_coord hB 0 (-b / a)
    (fun r x ↦ ?_) (fun r ⟨hrR, hrS⟩ ↦ ?_)
  · have hcomp : Function.update r 0 x ∘ Fin.succ = r ∘ Fin.succ := by
      ext j; simp [Fin.succ_ne_zero]
    change (MvPolynomial.eval (Function.update r 0 x ∘ Fin.succ) R = a ∧
      MvPolynomial.eval (Function.update r 0 x ∘ Fin.succ) S = b) ↔
      (MvPolynomial.eval (r ∘ Fin.succ) R = a ∧ MvPolynomial.eval (r ∘ Fin.succ) S = b)
    rw [hcomp]
  · rw [mem_zeroSet_iff, eval_decomp_eq, hrR, hrS]
    exact ⟨fun h0 ↦ eq_div_of_mul_eq ha (eq_neg_of_add_eq_zero_left h0),
      fun hr0 ↦ by rw [hr0, div_mul_cancel₀ _ ha, neg_add_cancel]⟩

private lemma eventProb_ne_zero_inter_eq_sum {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m : ℕ} (R S : MvPolynomial (Fin m) F) (E : Set (Fin (m + 1) → F)) :
    eventProb (iidUniformPMF (Fin (m + 1)) F)
        {r | MvPolynomial.eval (r ∘ Fin.succ) R ≠ 0 ∧ r ∈ E} =
      ∑ a ∈ (Finset.univ : Finset F).erase 0, ∑ b : F,
        eventProb (iidUniformPMF (Fin (m + 1)) F)
          (E ∩ {r | MvPolynomial.eval (r ∘ Fin.succ) R = a ∧
            MvPolynomial.eval (r ∘ Fin.succ) S = b}) := by
  let B : F → F → Set (Fin (m + 1) → F) := fun a b ↦
    {r | MvPolynomial.eval (r ∘ Fin.succ) R = a ∧ MvPolynomial.eval (r ∘ Fin.succ) S = b}
  let idx : Finset (F × F) := ((Finset.univ : Finset F).erase 0) ×ˢ (Finset.univ : Finset F)
  have hdisj : (idx : Set (F × F)).PairwiseDisjoint (fun p ↦ E ∩ B p.1 p.2) :=
    fun ⟨_, _⟩ _ ⟨_, _⟩ _ hne ↦ Set.disjoint_left.mpr fun _ ⟨_, ha₁, hb₁⟩ ⟨_, ha₂, hb₂⟩ ↦
      hne (Prod.ext (ha₁.symm.trans ha₂) (hb₁.symm.trans hb₂))
  have hunion : {r | MvPolynomial.eval (r ∘ Fin.succ) R ≠ 0 ∧ r ∈ E} =
      ⋃ p ∈ idx, (E ∩ B p.1 p.2) := by
    ext r; simp only [Set.mem_ofPred, Set.mem_iUnion, Set.mem_inter_iff,
      Finset.mem_product, Finset.mem_erase, Finset.mem_univ, and_true, Prod.exists, B, idx]
    exact ⟨fun ⟨hR, hE⟩ ↦ ⟨_, _, hR, hE, rfl, rfl⟩, fun ⟨_, _, ha0, hE, rfl, _⟩ ↦ ⟨ha0, hE⟩⟩
  rw [hunion, eventProb_biUnion _ hdisj, Finset.sum_product]

/-- Law of total probability decomposing `ℙ(R_0 ≠ 0, Q_0 = 0)` over `a ∈ F \ {0}` and `b ∈ F`. -/
theorem eventProb_ne_zero_and_decomp_eq_sum {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m : ℕ} (R S : MvPolynomial (Fin m) F) :
    eventProb (iidUniformPMF (Fin (m + 1)) F)
        {r | MvPolynomial.eval (r ∘ Fin.succ) R ≠ 0 ∧ MvPolynomial.eval r
          (MvPolynomial.X (0 : Fin (m + 1)) * MvPolynomial.rename Fin.succ R +
            MvPolynomial.rename Fin.succ S) = 0} =
      ∑ a ∈ (Finset.univ : Finset F).erase 0, ∑ b : F,
        condEventProb (iidUniformPMF (Fin (m + 1)) F)
          {r | MvPolynomial.eval (r ∘ Fin.succ) R = a ∧ MvPolynomial.eval (r ∘ Fin.succ) S = b}
          (zeroSet (MvPolynomial.X (0 : Fin (m + 1)) * MvPolynomial.rename Fin.succ R +
            MvPolynomial.rename Fin.succ S)) *
        eventProb (iidUniformPMF (Fin (m + 1)) F)
          {r | MvPolynomial.eval (r ∘ Fin.succ) R = a ∧
            MvPolynomial.eval (r ∘ Fin.succ) S = b} := by
  simpa only [mem_zeroSet_iff, ← condEventProb_mul_eventProb] using
    eventProb_ne_zero_inter_eq_sum R S
      (zeroSet (MvPolynomial.X (0 : Fin (m + 1)) * MvPolynomial.rename Fin.succ R +
        MvPolynomial.rename Fin.succ S))

/-- Joint probability identity `ℙ(R_0 ≠ 0, Q_0 = 0) = (card F)⁻¹ * ℙ(R_0 ≠ 0)`. -/
theorem eventProb_ne_zero_and_decomp_eq_zero {F : Type*} [Field F] [Fintype F] {m : ℕ}
    (R S : MvPolynomial (Fin m) F) :
    eventProb (iidUniformPMF (Fin (m + 1)) F)
        {r | MvPolynomial.eval (r ∘ Fin.succ) R ≠ 0 ∧ MvPolynomial.eval r
          (MvPolynomial.X (0 : Fin (m + 1)) * MvPolynomial.rename Fin.succ R +
            MvPolynomial.rename Fin.succ S) = 0} =
      (Fintype.card F : ℝ)⁻¹ *
        eventProb (iidUniformPMF (Fin (m + 1)) F)
          {r | MvPolynomial.eval (r ∘ Fin.succ) R ≠ 0} := by
  classical
  let μ := iidUniformPMF (Fin (m + 1)) F
  let B : F → F → Set (Fin (m + 1) → F) := fun a b ↦
    {r | MvPolynomial.eval (r ∘ Fin.succ) R = a ∧ MvPolynomial.eval (r ∘ Fin.succ) S = b}
  have huniv : eventProb μ {r | MvPolynomial.eval (r ∘ Fin.succ) R ≠ 0} =
      ∑ a ∈ (Finset.univ : Finset F).erase 0, ∑ b : F, eventProb μ (B a b) := by
    simpa [Set.univ_inter] using eventProb_ne_zero_inter_eq_sum R S Set.univ
  rw [eventProb_ne_zero_and_decomp_eq_sum R S, huniv]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  by_cases hB : ∃ r ∈ B a b, r ∈ μ.support
  · rw [condEventProb_of_exists μ hB,
      condZeroProb_decomp_of_ne_zero R S (Finset.ne_of_mem_erase ha) hB]
  · have hBe : B a b = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun r hr ↦ hB ⟨r, hr, by simp [μ]⟩
    simp [B, hBe]

/-- Marginalization: under `iidUniformPMF (Fin (m + 1)) F`, `ℙ(R_0 = 0) = zeroProb R`. -/
theorem eventProb_eval_comp_succ_eq_zeroProb {F : Type*} [Field F] [Fintype F] {m : ℕ}
    (R : MvPolynomial (Fin m) F) :
    eventProb (iidUniformPMF (Fin (m + 1)) F)
      {r | MvPolynomial.eval (r ∘ Fin.succ) R = 0} = zeroProb R := by
  let e : F × (Fin m → F) ≃ (Fin (m + 1) → F) := Fin.consEquiv (fun _ ↦ F)
  have himg : e '' ((Set.univ : Set F) ×ˢ zeroSet R) =
      {r : Fin (m + 1) → F | MvPolynomial.eval (r ∘ Fin.succ) R = 0} := by
    ext r; simp only [Set.mem_image, Set.mem_prod, Set.mem_univ, true_and, mem_zeroSet_iff,
      Set.mem_ofPred, Prod.exists]
    refine ⟨?_, fun hr ↦ ⟨r 0, r ∘ Fin.succ, hr,
      funext fun i ↦ Fin.cases (by simp [e]) (fun j ↦ by simp [e]) i⟩⟩
    rintro ⟨x, y, hy, rfl⟩
    have hsucc : e (x, y) ∘ Fin.succ = y := by ext j; simp [e]
    rwa [hsucc]
  rw [eventProb_iidUniformPMF_eq_ncard_div, zeroProb_eq_ncard_div, ← himg,
    Set.ncard_image_of_injective _ e.injective, Set.ncard_prod, Set.ncard_univ,
    Nat.card_eq_fintype_card, Fintype.card_fin, Fintype.card_fin, Nat.cast_mul, pow_succ',
    mul_div_mul_left _ _ (card_pos_real F).ne']

/-! ### Probabilistic recursion and closed-form zero-probability bounds -/

private lemma zeroProb_decomp_le {F : Type*} [Field F] [Fintype F] {m : ℕ}
    (R S : MvPolynomial (Fin m) F) :
    zeroProb (MvPolynomial.X (0 : Fin (m + 1)) * MvPolynomial.rename Fin.succ R +
        MvPolynomial.rename Fin.succ S) ≤
      (Fintype.card F : ℝ)⁻¹ + (1 - (Fintype.card F : ℝ)⁻¹) * zeroProb R := by
  let μ := iidUniformPMF (Fin (m + 1)) F
  let ER : Set (Fin (m + 1) → F) := {r | MvPolynomial.eval (r ∘ Fin.succ) R = 0}
  have hsub : {r : Fin (m + 1) → F | MvPolynomial.eval (r ∘ Fin.succ) R = 0 ∧
      MvPolynomial.eval (r ∘ Fin.succ) S = 0} ⊆ ER := fun _ hr ↦ hr.1
  have hmono := (eventProb_mono μ hsub).trans_eq (eventProb_eval_comp_succ_eq_zeroProb R)
  have hcompl : eventProb μ {r | MvPolynomial.eval (r ∘ Fin.succ) R ≠ 0} = 1 - zeroProb R := by
    change eventProb μ ERᶜ = 1 - zeroProb R
    rw [eventProb_compl, eventProb_eval_comp_succ_eq_zeroProb]
  rw [zeroProb_decomp_eq R S, eventProb_ne_zero_and_decomp_eq_zero R S, hcompl]
  linarith

/-- One-step recursive inequality `p_{k,m} ≤ 1 / q + (1 - 1 / q) * p_{k-1, m-1}` for
`2 ≤ k ≤ m`. -/
theorem maxZeroProb_le_rec (F : Type*) [Field F] [Fintype F] {k m : ℕ}
    (hk : 2 ≤ k) (hkm : k ≤ m) :
    maxZeroProb F k m ≤
      (Fintype.card F : ℝ)⁻¹ + (1 - (Fintype.card F : ℝ)⁻¹) * maxZeroProb F (k - 1) (m - 1) := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  rw [Nat.succ_sub_one, maxZeroProb_le_iff hkm]
  intro Q hQ
  obtain ⟨e, R, S, hR, _, heq⟩ := exists_var_decomp (by omega : 1 ≤ k) hQ
  calc zeroProb Q = zeroProb (MvPolynomial.rename e Q) := (zeroProb_rename_equiv e Q).symm
    _ = zeroProb (MvPolynomial.X 0 * MvPolynomial.rename Fin.succ R +
          MvPolynomial.rename Fin.succ S) := by rw [heq]
    _ ≤ (Fintype.card F : ℝ)⁻¹ + (1 - (Fintype.card F : ℝ)⁻¹) * zeroProb R :=
        zeroProb_decomp_le R S
    _ ≤ (Fintype.card F : ℝ)⁻¹ + (1 - (Fintype.card F : ℝ)⁻¹) * maxZeroProb F (k - 1) m' := by
        gcongr
        · exact one_sub_inv_card_nonneg F
        · exact zeroProb_le_maxZeroProb hR

/-- Iterated recursive bound in geometric-series form for `i + 2 ≤ k ≤ m` and `β = 1 - 1 / q`. -/
theorem maxZeroProb_le_iter_geom (F : Type*) [Field F] [Fintype F] {i k m : ℕ}
    (hi : i + 2 ≤ k) (hkm : k ≤ m) :
    let β : ℝ := 1 - (Fintype.card F : ℝ)⁻¹
    maxZeroProb F k m ≤
      (1 - β) * (∑ j ∈ Finset.range (i + 1), β ^ j) +
        β ^ (i + 1) * maxZeroProb F (k - 1 - i) (m - 1 - i) := by
  intro β
  have h1β : 1 - β = (Fintype.card F : ℝ)⁻¹ := by dsimp [β]; ring
  induction i with
  | zero => simpa [h1β] using maxZeroProb_le_rec F hi hkm
  | succ i ih =>
    have hrec := maxZeroProb_le_rec F (by omega : 2 ≤ k - 1 - i)
      (by omega : k - 1 - i ≤ m - 1 - i)
    have hksub : k - 1 - i - 1 = k - 1 - (i + 1) := by omega
    have hmsub : m - 1 - i - 1 = m - 1 - (i + 1) := by omega
    rw [hksub, hmsub] at hrec
    have hrec' : maxZeroProb F (k - 1 - i) (m - 1 - i) ≤
        (1 - β) + β * maxZeroProb F (k - 1 - (i + 1)) (m - 1 - (i + 1)) := by
      simpa [h1β] using hrec
    have hβnn : 0 ≤ β ^ (i + 1) := pow_nonneg (one_sub_inv_card_nonneg F) _
    calc maxZeroProb F k m
        ≤ (1 - β) * (∑ j ∈ Finset.range (i + 1), β ^ j) +
            β ^ (i + 1) * maxZeroProb F (k - 1 - i) (m - 1 - i) := ih (by omega)
      _ ≤ (1 - β) * (∑ j ∈ Finset.range (i + 1), β ^ j) +
            β ^ (i + 1) * ((1 - β) + β * maxZeroProb F (k - 1 - (i + 1)) (m - 1 - (i + 1))) := by
          gcongr
      _ = (1 - β) * (∑ j ∈ Finset.range (i + 1 + 1), β ^ j) +
            β ^ (i + 1 + 1) * maxZeroProb F (k - 1 - (i + 1)) (m - 1 - (i + 1)) := by
          conv_rhs => rw [Finset.sum_range_succ, pow_succ]
          ring

private lemma one_sub_mul_geom_sum (β : ℝ) (n : ℕ) :
    (1 - β) * (∑ j ∈ Finset.range n, β ^ j) = 1 - β ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring

/-- Iterated recursive bound in closed form for `i + 2 ≤ k ≤ m` and `β = 1 - 1 / q`. -/
theorem maxZeroProb_le_iter (F : Type*) [Field F] [Fintype F] {i k m : ℕ}
    (hi : i + 2 ≤ k) (hkm : k ≤ m) :
    let β : ℝ := 1 - (Fintype.card F : ℝ)⁻¹
    maxZeroProb F k m ≤
      (1 - β ^ (i + 1)) + β ^ (i + 1) * maxZeroProb F (k - 1 - i) (m - 1 - i) := by
  intro β
  have h := maxZeroProb_le_iter_geom F hi hkm
  dsimp only at h; rwa [one_sub_mul_geom_sum] at h

/-- Closed-form upper bound `maxZeroProb F k m ≤ 1 - (1 - 1 / q) ^ k` for all `k ≤ m`. -/
theorem maxZeroProb_le (F : Type*) [Field F] [Fintype F] {k m : ℕ} (hkm : k ≤ m) :
    maxZeroProb F k m ≤ 1 - (1 - (Fintype.card F : ℝ)⁻¹) ^ k := by
  rcases k with _ | _ | k
  · rw [pow_zero, sub_self, maxZeroProb_le_iff hkm]
    intro Q hQ; rw [zeroProb_def, zeroSet_eq_empty_of_deg_zero hQ, eventProb_empty]
  · rw [pow_one, sub_sub_cancel, maxZeroProb_one F hkm]
  · let β : ℝ := 1 - (Fintype.card F : ℝ)⁻¹
    have hiter := maxZeroProb_le_iter F (i := k) (by omega : k + 2 ≤ k + 2) hkm
    dsimp only at hiter
    have hk1 : k + 2 - 1 - k = 1 := by omega
    rw [hk1, maxZeroProb_one F (by omega : 1 ≤ m - 1 - k)] at hiter
    calc maxZeroProb F (k + 2) m
        ≤ 1 - β ^ (k + 1) + β ^ (k + 1) * (Fintype.card F : ℝ)⁻¹ := hiter
      _ = 1 - β ^ (k + 2) := by dsimp [β]; rw [pow_succ]; ring

/-- Every nonzero multilinear homogeneous polynomial of degree `k` vanishes with probability at
most `1 - (1 - 1 / q) ^ k`. -/
theorem zeroProb_le {σ F : Type*} [Fintype σ] [Field F] [Fintype F] {k : ℕ}
    {Q : MvPolynomial σ F} (hQ : IsMultilinearHomogeneous k Q) :
    zeroProb Q ≤ 1 - (1 - (Fintype.card F : ℝ)⁻¹) ^ k := by
  let e : σ ≃ Fin (Fintype.card σ) := Fintype.equivFin σ
  rw [← zeroProb_rename_equiv e Q]
  exact (zeroProb_le_maxZeroProb (hQ.rename_equiv e)).trans (maxZeroProb_le F hQ.le_card)

/-- Lower bound `ℙ(Q_0 = 0) ≥ (1 / q) * ℙ(R_0 ≠ 0)` on decomposed polynomials. -/
theorem zeroProb_decomp_ge {F : Type*} [Field F] [Fintype F] {m : ℕ}
    (R S : MvPolynomial (Fin m) F) :
    (Fintype.card F : ℝ)⁻¹ *
        eventProb (iidUniformPMF (Fin (m + 1)) F) {r | MvPolynomial.eval (r ∘ Fin.succ) R ≠ 0} ≤
      zeroProb (MvPolynomial.X (0 : Fin (m + 1)) * MvPolynomial.rename Fin.succ R +
        MvPolynomial.rename Fin.succ S) := by
  rw [zeroProb_decomp_eq R S, eventProb_ne_zero_and_decomp_eq_zero R S]
  linarith [eventProb_nonneg (iidUniformPMF (Fin (m + 1)) F)
    {r | MvPolynomial.eval (r ∘ Fin.succ) R = 0 ∧ MvPolynomial.eval (r ∘ Fin.succ) S = 0}]

/-- Every nonzero multilinear homogeneous polynomial of degree `k ≥ 1` vanishes with probability
at least `(1 / q) * (1 - 1 / q) ^ (k - 1)`. -/
theorem zeroProb_ge {σ F : Type*} [Fintype σ] [Field F] [Fintype F] {k : ℕ} (hk : 1 ≤ k)
    {Q : MvPolynomial σ F} (hQ : IsMultilinearHomogeneous k Q) :
    (Fintype.card F : ℝ)⁻¹ * (1 - (Fintype.card F : ℝ)⁻¹) ^ (k - 1) ≤ zeroProb Q := by
  have hkm : k ≤ Fintype.card σ := hQ.le_card
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : Fintype.card σ ≠ 0)
  let e₁ : σ ≃ Fin (m + 1) := (Fintype.equivFin σ).trans (finCongr hm)
  obtain ⟨e₂, R, S, hR, _, heq⟩ := exists_var_decomp hk (hQ.rename_equiv e₁)
  have hprobR := (zeroProb_le_maxZeroProb hR).trans (maxZeroProb_le F (by simpa using hR.le_card))
  have hcompl : eventProb (iidUniformPMF (Fin (m + 1)) F)
      {r | MvPolynomial.eval (r ∘ Fin.succ) R ≠ 0} = 1 - zeroProb R := by
    change eventProb (iidUniformPMF (Fin (m + 1)) F)
      {r | MvPolynomial.eval (r ∘ Fin.succ) R = 0}ᶜ = 1 - zeroProb R
    rw [eventProb_compl, eventProb_eval_comp_succ_eq_zeroProb]
  calc (Fintype.card F : ℝ)⁻¹ * (1 - (Fintype.card F : ℝ)⁻¹) ^ (k - 1)
      ≤ (Fintype.card F : ℝ)⁻¹ * (1 - zeroProb R) :=
        mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr (card_pos_real F).le)
    _ = (Fintype.card F : ℝ)⁻¹ * eventProb (iidUniformPMF (Fin (m + 1)) F)
          {r | MvPolynomial.eval (r ∘ Fin.succ) R ≠ 0} := by rw [hcompl]
    _ ≤ zeroProb (MvPolynomial.X (0 : Fin (m + 1)) * MvPolynomial.rename Fin.succ R +
          MvPolynomial.rename Fin.succ S) := zeroProb_decomp_ge R S
    _ = zeroProb Q := by rw [← heq, zeroProb_rename_equiv, zeroProb_rename_equiv]

/-! ### Zero-set cardinality bounds, sharpness, and Schwartz–Zippel recovery -/

/-- Upper bound `#Z(Q) ≤ q^(m - k) * (q^k - (q - 1)^k)` for multilinear homogeneous `Q`. -/
theorem zeroSet_ncard_le {σ F : Type*} [Fintype σ] [Field F] [Fintype F] {k : ℕ}
    {Q : MvPolynomial σ F} (hQ : IsMultilinearHomogeneous k Q) :
    (zeroSet Q).ncard ≤
      (Fintype.card F) ^ (Fintype.card σ - k) *
        ((Fintype.card F) ^ k - (Fintype.card F - 1) ^ k) := by
  let q := Fintype.card F
  have hqpos : 0 < (q : ℝ) := card_pos_real F
  have hprob := zeroProb_le hQ
  rw [zeroProb_eq_ncard_div, div_le_iff₀ (pow_pos hqpos (Fintype.card σ))] at hprob
  have hpow_split : (q : ℝ) ^ Fintype.card σ = (q : ℝ) ^ (Fintype.card σ - k) * (q : ℝ) ^ k := by
    rw [← pow_add, Nat.sub_add_cancel hQ.le_card]
  refine Nat.cast_le.mp (hprob.trans_eq ?_)
  rw [one_sub_inv_card_eq_div, div_pow, hpow_split, mul_comm ((q : ℝ) ^ (Fintype.card σ - k)),
    ← mul_assoc, sub_mul, one_mul, div_mul_cancel₀ _ (pow_ne_zero k hqpos.ne'), mul_comm,
    Nat.cast_mul, Nat.cast_sub (Nat.pow_le_pow_left (Nat.sub_le q 1) k)]
  push_cast; rfl

/-- Lower bound `q^(m - k) * (q - 1)^(k - 1) ≤ #Z(Q)` for `k ≥ 1`. -/
theorem zeroSet_ncard_ge {σ F : Type*} [Fintype σ] [Field F] [Fintype F] {k : ℕ}
    (hk : 1 ≤ k) {Q : MvPolynomial σ F} (hQ : IsMultilinearHomogeneous k Q) :
    (Fintype.card F) ^ (Fintype.card σ - k) * (Fintype.card F - 1) ^ (k - 1) ≤
      (zeroSet Q).ncard := by
  let q := Fintype.card F
  let m := Fintype.card σ
  have hkm : k ≤ m := hQ.le_card
  have hqpos : 0 < (q : ℝ) := card_pos_real F
  have hqne : (q : ℝ) ≠ 0 := hqpos.ne'
  have hqk1_ne : (q : ℝ) ^ (k - 1) ≠ 0 := pow_ne_zero (k - 1) hqne
  have hprob := zeroProb_ge hk hQ
  rw [zeroProb_eq_ncard_div, le_div_iff₀ (pow_pos hqpos m)] at hprob
  have hpow_split : (q : ℝ) ^ m = (q : ℝ) ^ (m - k) * (q : ℝ) * (q : ℝ) ^ (k - 1) := by
    have hm_eq : m = m - k + 1 + (k - 1) := by omega
    conv_lhs => rw [hm_eq]
    rw [pow_add, pow_add, pow_one]
  refine Nat.cast_le.mp (le_of_eq_of_le ?_ hprob)
  calc ((q ^ (m - k) * (q - 1) ^ (k - 1) : ℕ) : ℝ)
      = (q : ℝ) ^ (m - k) * ((q - 1 : ℕ) : ℝ) ^ (k - 1) := by push_cast; rfl
    _ = (q : ℝ)⁻¹ * (((q - 1 : ℕ) : ℝ) ^ (k - 1) / (q : ℝ) ^ (k - 1)) *
          ((q : ℝ) ^ (m - k) * (q : ℝ) * (q : ℝ) ^ (k - 1)) := by field_simp
    _ = (Fintype.card F : ℝ)⁻¹ * (1 - (Fintype.card F : ℝ)⁻¹) ^ (k - 1) * (q : ℝ) ^ m := by
        dsimp only [q]; rw [one_sub_inv_card_eq_div, div_pow, hpow_split]

/-- Two-sided affine zero-set cardinality estimate
`q^(m - k) * (q - 1)^(k - 1) ≤ #Z(Q) ≤ q^(m - k) * (q^k - (q - 1)^k)` for `1 ≤ k`. -/
theorem zeroSet_ncard_bounds {σ F : Type*} [Fintype σ] [Field F] [Fintype F] {k : ℕ}
    (hk : 1 ≤ k) {Q : MvPolynomial σ F} (hQ : IsMultilinearHomogeneous k Q) :
    (Fintype.card F) ^ (Fintype.card σ - k) * (Fintype.card F - 1) ^ (k - 1) ≤
        (zeroSet Q).ncard ∧
      (zeroSet Q).ncard ≤
        (Fintype.card F) ^ (Fintype.card σ - k) *
          ((Fintype.card F) ^ k - (Fintype.card F - 1) ^ k) :=
  ⟨zeroSet_ncard_ge hk hQ, zeroSet_ncard_le hQ⟩

/-- Exact affine zero-set cardinality of `subsetMonomial F I`, proving upper-bound sharpness. -/
theorem ncard_zeroSet_subsetMonomial {σ F : Type*} [Fintype σ] [Field F] [Fintype F]
    (I : Finset σ) :
    (zeroSet (subsetMonomial F I)).ncard =
      (Fintype.card F) ^ (Fintype.card σ - I.card) *
        ((Fintype.card F) ^ I.card - (Fintype.card F - 1) ^ I.card) := by
  classical
  let Z := zeroSet (subsetMonomial F I)
  let nz : Finset F := (Finset.univ : Finset F).erase 0
  let rest : Finset σ := (Finset.univ : Finset σ) \ I
  let Φ : (rest → F) × (I → nz) → (σ → F) := fun p i ↦
    if hi : i ∈ I then (p.2 ⟨i, hi⟩).1 else p.1 ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩
  have hΦinj : Function.Injective Φ := fun ⟨_, _⟩ ⟨_, _⟩ hEq ↦
    Prod.ext (funext fun ⟨i, hi⟩ ↦ by simpa [Φ, (Finset.mem_sdiff.mp hi).2] using congrFun hEq i)
      (funext fun ⟨i, hi⟩ ↦ Subtype.ext (by simpa [Φ, hi] using congrFun hEq i))
  have hΦimg : Φ '' Set.univ = Zᶜ := by
    ext y; simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_compl_iff, mem_zeroSet_iff,
      eval_subsetMonomial, Finset.prod_eq_zero_iff, not_exists, not_and, Prod.exists, Z]
    refine ⟨?_, fun hy ↦ ⟨fun ⟨i, _⟩ ↦ y i,
      fun ⟨i, hi⟩ ↦ ⟨y i, Finset.mem_erase.mpr ⟨hy i hi, Finset.mem_univ _⟩⟩, ?_⟩⟩
    · rintro ⟨f, g, rfl⟩ i hi; simpa [Φ, hi] using Finset.ne_of_mem_erase (g ⟨i, hi⟩).2
    · ext i; by_cases hi : i ∈ I <;> simp [Φ, hi]
  have hcompl : Zᶜ.ncard =
      (Fintype.card F) ^ (Fintype.card σ - I.card) * (Fintype.card F - 1) ^ I.card := by
    rw [← hΦimg, Set.ncard_image_of_injective _ hΦinj, Set.ncard_univ, Nat.card_eq_fintype_card,
      Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_coe, Fintype.card_coe,
      Fintype.card_coe, Finset.card_sdiff_of_subset (Finset.subset_univ I),
      Finset.card_erase_of_mem (Finset.mem_univ (0 : F)), Finset.card_univ, Finset.card_univ]
  have htot : Z.ncard + Zᶜ.ncard =
      (Fintype.card F) ^ (Fintype.card σ - I.card) * (Fintype.card F) ^ I.card := by
    rw [Set.ncard_add_ncard_compl, Nat.card_eq_fintype_card, Fintype.card_fun,
      ← pow_add, Nat.sub_add_cancel I.card_le_univ]
  rw [hcompl] at htot; rw [Nat.mul_sub_left_distrib]
  exact Nat.eq_sub_of_add_eq htot

/-- Binomial upper bound `(1 + t)^k - t^k ≤ t^(k - 1) * (2^k - 1)` for `1 ≤ t` and `1 ≤ k`. -/
theorem one_add_pow_sub_pow_le {t k : ℕ} (ht : 1 ≤ t) (hk : 1 ≤ k) :
    (1 + t) ^ k - t ^ k ≤ t ^ (k - 1) * (2 ^ k - 1) := by
  have hexp : (1 + t) ^ k - t ^ k = ∑ l ∈ Finset.range k, k.choose l * t ^ l := by
    have hpow : (1 + t) ^ k = (∑ l ∈ Finset.range k, k.choose l * t ^ l) + t ^ k := by
      rw [Nat.add_comm 1 t, add_pow, Finset.sum_range_succ]
      simp only [Nat.cast_id, Nat.sub_self, pow_zero, one_pow, mul_one, Nat.choose_self]
      exact congrArg (· + t ^ k) (Finset.sum_congr rfl fun l _ ↦ Nat.mul_comm _ _)
    rw [hpow, Nat.add_sub_cancel]
  have hchoose : ∑ l ∈ Finset.range k, k.choose l = 2 ^ k - 1 := by
    have hsum := Nat.sum_range_choose k
    rw [Finset.sum_range_succ, Nat.choose_self] at hsum; omega
  rw [hexp, mul_comm (t ^ (k - 1)), ← hchoose, Finset.sum_mul]
  exact Finset.sum_le_sum fun l hl ↦ by
    have hlt := Finset.mem_range.mp hl
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right ht (by omega))

/-- Order-of-magnitude zero-set cardinality bounds
`q^(m - k) * (q - 1)^(k - 1) ≤ #Z(Q) ≤ q^(m - k) * (q - 1)^(k - 1) * (2^k - 1)` for `1 ≤ k`. -/
theorem zeroSet_ncard_order_bounds {σ F : Type*} [Fintype σ] [Field F] [Fintype F] {k : ℕ}
    (hk : 1 ≤ k) {Q : MvPolynomial σ F} (hQ : IsMultilinearHomogeneous k Q) :
    (Fintype.card F) ^ (Fintype.card σ - k) * (Fintype.card F - 1) ^ (k - 1) ≤
        (zeroSet Q).ncard ∧
      (zeroSet Q).ncard ≤
        (Fintype.card F) ^ (Fintype.card σ - k) *
          (Fintype.card F - 1) ^ (k - 1) * (2 ^ k - 1) := by
  refine ⟨zeroSet_ncard_ge hk hQ, (zeroSet_ncard_le hQ).trans ?_⟩
  have hq2 : 2 ≤ Fintype.card F := two_le_card F
  have hbin := one_add_pow_sub_pow_le (by omega : 1 ≤ Fintype.card F - 1) hk
  have h1t : 1 + (Fintype.card F - 1) = Fintype.card F := by omega
  rw [h1t] at hbin; rw [mul_assoc]
  exact Nat.mul_le_mul_left _ hbin

private lemma one_sub_mul_le_one_sub_pow {x : ℝ} (hx1 : x ≤ 1) (k : ℕ) :
    1 - (k : ℝ) * x ≤ (1 - x) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.cast_add, Nat.cast_one]
    linarith [mul_le_mul_of_nonneg_right ih (by linarith : 0 ≤ 1 - x),
      show 0 ≤ (k : ℝ) * x ^ 2 by positivity]

/-- Recovery of the probabilistic Schwartz–Zippel bound `zeroProb Q ≤ k / q`. -/
theorem zeroProb_le_schwartz_zippel {σ F : Type*} [Fintype σ] [Field F] [Fintype F] {k : ℕ}
    {Q : MvPolynomial σ F} (hQ : IsMultilinearHomogeneous k Q) :
    zeroProb Q ≤ (k : ℝ) / (Fintype.card F : ℝ) := by
  have hx1 : (Fintype.card F : ℝ)⁻¹ ≤ 1 := by linarith [one_sub_inv_card_nonneg F]
  rw [div_eq_mul_inv]
  linarith [one_sub_mul_le_one_sub_pow hx1 k, zeroProb_le hQ]

/-- Recovery of the Schwartz–Zippel zero-set cardinality bound `#Z(Q) ≤ k * q^(m - 1)`. -/
theorem zeroSet_ncard_le_schwartz_zippel {σ F : Type*} [Fintype σ] [Field F] [Fintype F] {k : ℕ}
    {Q : MvPolynomial σ F} (hQ : IsMultilinearHomogeneous k Q) :
    (zeroSet Q).ncard ≤ k * (Fintype.card F) ^ (Fintype.card σ - 1) := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp [zeroSet_eq_empty_of_deg_zero hQ]
  · have hm1 : 1 ≤ Fintype.card σ := (Nat.succ_le_of_lt (Nat.pos_of_ne_zero hk0)).trans hQ.le_card
    let q := Fintype.card F
    have hqpos : 0 < (q : ℝ) := card_pos_real F
    have hsz := zeroProb_le_schwartz_zippel hQ
    rw [zeroProb_eq_ncard_div, div_le_iff₀ (pow_pos hqpos _)] at hsz
    have hsplit : (q : ℝ) ^ Fintype.card σ = (q : ℝ) * (q : ℝ) ^ (Fintype.card σ - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hm1, pow_succ']
    rw [hsplit, ← mul_assoc, div_mul_cancel₀ _ hqpos.ne', ← Nat.cast_pow, ← Nat.cast_mul] at hsz
    exact Nat.cast_le.mp hsz

end Papers.arxiv_2112_05618
