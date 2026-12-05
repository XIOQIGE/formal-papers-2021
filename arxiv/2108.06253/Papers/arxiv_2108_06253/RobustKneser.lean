module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcelo Campos, Matthew Coulson, Oriol
   Serra, Maximilian Wötzel, "The Typical Approximate Structure of Sets with Bounded Sumset",
   arXiv:2108.06253, https://arxiv.org/abs/2108.06253, DOI: https://doi.org/10.1137/22m1511801.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2108_06253.Defs
import PaperLib.Combinatorics.Additive.Kneser
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Int.GCD
import Mathlib.GroupTheory.Coset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Asymmetric Robust Kneser Theorem and Modular Restricted Sumset Bounds

This module formalizes the asymmetric robust Kneser theorem in arbitrary abelian groups and the
modular projection lower bound for `(K, s)`-regular restricted sumsets of integers from Section 3
of Campos, Coulson, Serra, and Wötzel (`arXiv:2108.06253`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2108.06253».robust_kneser`: asymmetric robust Kneser lower bound
  `|U +_Γ V| ≥ |V| + |U|/2 - K - 2s` when `|U| ≤ |V|`, `Γ` is `(K, s)`-regular, and
  `U +_Γ V ≠ U + V`.
* `Papers.«arxiv-2108.06253».intConvexHull_eq_Icc_iff`: equivalence between
  `intConvexHull U = Icc a b` (`a ≤ b`) and `a ∈ U ∧ b ∈ U ∧ U ⊆ Icc a b`.
* `Papers.«arxiv-2108.06253».mod_gamma_isRegularRestricted`: `(2K, s)`-regularity of the canonical
  projection of `(U, V, Γ)` modulo `ℓ`.
* `Papers.«arxiv-2108.06253».prop_almost1`, `Papers.«arxiv-2108.06253».prop_almost1_ite`,
  `Papers.«arxiv-2108.06253».prop_almost1_endpoints`: integer restricted sumset lower bounds in
  terms of `ℓ = max U` and `min(|U|, |V|)`.

## Source correspondence

* `main.tex:441-515` — Theorem 3.6 (`\label{prop:robustkneser}`): `robust_kneser`.
* `main.tex:538-546` — Claim inside the proof of Proposition 3.7:
  `mod_gamma_isRegularRestricted`.
* `main.tex:526-663` — Proposition 3.7 (`\label{prop:almost1}`): `prop_almost1`,
  `prop_almost1_ite`, `prop_almost1_endpoints`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2108_06253

open Finset
open scoped Pointwise

/-! ### Asymmetric robust Kneser theorem in abelian groups -/

section RobustKneser

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

private lemma sum_addConvolution_eq_card_filter_rk (U V S : Finset G) :
    ∑ x ∈ S, U.addConvolution V x = #((U ×ˢ V).filter (fun p ↦ p.1 + p.2 ∈ S)) := by
  simp_rw [← card_add_eq]
  exact sum_card_fiberwise_eq_card_filter (U ×ˢ V) S (fun p ↦ p.1 + p.2)

private lemma addConvolution_comm_rk (U V : Finset G) (x : G) :
    U.addConvolution V x = V.addConvolution U x := by
  simp only [← card_add_eq]
  refine card_nbij' Prod.swap Prod.swap ?_ ?_ (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) <;>
    · intro p hp
      simp only [mem_coe, mem_filter, mem_product] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, by rw [add_comm]; exact hp.2⟩

private lemma addConvolution_mono_right {U V' V : Finset G} (h : V' ⊆ V) (x : G) :
    U.addConvolution V' x ≤ U.addConvolution V x := by
  simp only [← card_add_eq]
  exact card_le_card (filter_subset_filter _ (product_subset_product_right h))

lemma restrictedSumset_swap (Γ : Finset (G × G)) :
    restrictedSumset (Γ.image Prod.swap) = restrictedSumset Γ := by
  ext c
  simp only [mem_restrictedSumset_iff, mem_image, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
  exact ⟨fun ⟨_, _, ⟨u, v, huv, rfl, rfl⟩, hsum⟩ ↦ ⟨u, v, huv, (add_comm u v).trans hsum⟩,
    fun ⟨u, v, huv, hsum⟩ ↦ ⟨v, u, ⟨u, v, huv, rfl, rfl⟩, (add_comm v u).trans hsum⟩⟩

lemma isRegularRestricted_swap {U V : Finset G} {K s : ℕ} {Γ : Finset (G × G)}
    (h : IsRegularRestricted U V K s Γ) :
    IsRegularRestricted V U K s (Γ.image Prod.swap) := by
  rw [isRegularRestricted_iff] at h ⊢
  rcases h with ⟨hsub, hleft, hright, hpop⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hp
    exact mem_product.mpr ⟨(mem_product.mp (hsub hq)).2, (mem_product.mp (hsub hq)).1⟩
  · intro v hv
    have heq : leftNbh (Γ.image Prod.swap) v = rightNbh Γ v := by
      ext u; simp [mem_leftNbh_iff, mem_rightNbh_iff]
    rw [leftDeg_def, heq, ← rightDeg_def]
    exact hright v hv
  · intro u hu
    have heq : rightNbh (Γ.image Prod.swap) u = leftNbh Γ u := by
      ext v; simp [mem_leftNbh_iff, mem_rightNbh_iff]
    rw [rightDeg_def, heq, ← leftDeg_def]
    exact hleft u hu
  · intro c hc hconv
    rw [restrictedSumset_swap]
    rw [add_comm] at hc
    rw [addConvolution_comm_rk] at hconv
    exact hpop c hc hconv

private lemma saturate_properties {U V : Finset G} {K s : ℕ} {Γ : Finset (G × G)}
    (hreg : IsRegularRestricted U V K s Γ) :
    let Γ_sat := (U ×ˢ V).filter (fun p ↦ p.1 + p.2 ∈ restrictedSumset Γ)
    restrictedSumset Γ_sat = restrictedSumset Γ ∧ IsRegularRestricted U V K s Γ_sat := by
  intro Γ_sat
  have hΓ_sub_sat : Γ ⊆ Γ_sat := fun p hp ↦
    mem_filter.mpr ⟨(isRegularRestricted_iff.mp hreg).1 hp,
      mem_restrictedSumset_iff.mpr ⟨p, hp, rfl⟩⟩
  have hsum_eq : restrictedSumset Γ_sat = restrictedSumset Γ := by
    refine Subset.antisymm (fun c hc ↦ ?_) (restrictedSumset_mono hΓ_sub_sat)
    obtain ⟨p, hp, rfl⟩ := mem_restrictedSumset_iff.mp hc
    exact (mem_filter.mp hp).2
  refine ⟨hsum_eq, ?_⟩
  rw [isRegularRestricted_iff] at hreg ⊢
  rcases hreg with ⟨_, hleft, hright, hpop⟩
  refine ⟨filter_subset _ _, ?_, ?_, fun c hc hconv ↦ hsum_eq ▸ hpop c hc hconv⟩
  · intro u hu
    refine (hleft u hu).trans (Nat.cast_le.mpr ?_)
    rw [leftDeg_def, leftDeg_def]
    exact card_le_card fun v hv ↦ mem_leftNbh_iff.mpr (hΓ_sub_sat (mem_leftNbh_iff.mp hv))
  · intro v hv
    refine (hright v hv).trans (Nat.cast_le.mpr ?_)
    rw [rightDeg_def, rightDeg_def]
    exact card_le_card fun u hu ↦ mem_rightNbh_iff.mpr (hΓ_sub_sat (mem_rightNbh_iff.mp hu))

private lemma card_vadd_sdiff_restrictedSumset_le {U V : Finset G} {K s : ℕ}
    {Γ : Finset (G × G)} (hreg : IsRegularRestricted U V K s Γ) {u : G} (hu : u ∈ U) :
    #((u +ᵥ V) \ restrictedSumset Γ) ≤ s := by
  have hdeg := hreg.card_left_le hu
  have hsub_V : leftNbh Γ u ⊆ V :=
    leftNbh_subset_of_subset_product (isRegularRestricted_iff.mp hreg).1 u
  have himg_sub : u +ᵥ leftNbh Γ u ⊆ (u +ᵥ V) ∩ restrictedSumset Γ := by
    intro x hx
    obtain ⟨v, hv, rfl⟩ := mem_vadd_finset.mp hx
    exact mem_inter.mpr ⟨vadd_mem_vadd_finset (hsub_V hv),
      mem_restrictedSumset_iff.mpr ⟨(u, v), mem_leftNbh_iff.mp hv, rfl⟩⟩
  have hinter : leftDeg Γ u ≤ #((u +ᵥ V) ∩ restrictedSumset Γ) := by
    rw [leftDeg_def, ← card_vadd_finset u (leftNbh Γ u)]
    exact card_le_card himg_sub
  have hpart := card_inter_add_card_sdiff (u +ᵥ V) (restrictedSumset Γ)
  rw [card_vadd_finset] at hpart
  omega

/-- Asymmetric robust Kneser theorem: for finite subsets `U, V` of an additive commutative group
`G` with `#U ≤ #V` and a `(K, s)`-regular pair set `Γ ⊆ U ×ˢ V`, if `restrictedSumset Γ ≠ U + V`
then `|U +_Γ V| ≥ |V| + |U|/2 - K - 2s`. -/
theorem robust_kneser {U V : Finset G} (hUV : #U ≤ #V) {K s : ℕ} {Γ : Finset (G × G)}
    (hreg : IsRegularRestricted U V K s Γ) (hne : restrictedSumset Γ ≠ U + V) :
    (#V : ℝ) + (#U : ℝ) / 2 - (K : ℝ) - 2 * (s : ℝ) ≤ (#(restrictedSumset Γ) : ℝ) := by
  have hmain : ∀ n : ℕ, ∀ (U V : Finset G) (K s : ℕ) (Γ : Finset (G × G)),
      #U = n → #U ≤ #V → IsRegularRestricted U V K s Γ → restrictedSumset Γ ≠ U + V →
      (#V : ℝ) + (#U : ℝ) / 2 - (K : ℝ) - 2 * (s : ℝ) ≤ (#(restrictedSumset Γ) : ℝ) := by
    intro n
    refine Nat.strong_induction_on n fun n ih U V K s Γ_orig hUn hUV hreg_orig hne_orig ↦ ?_
    have hU_ne : U.Nonempty := by
      by_contra h_emp
      rw [not_nonempty_iff_eq_empty] at h_emp
      have hsub := (isRegularRestricted_iff.mp hreg_orig).1
      rw [h_emp, empty_product, subset_empty] at hsub
      exact hne_orig (by rw [hsub, h_emp, restrictedSumset_empty, empty_add])
    by_contra hlt_r
    push Not at hlt_r
    set S := restrictedSumset Γ_orig
    set Γ := (U ×ˢ V).filter (fun p ↦ p.1 + p.2 ∈ S)
    obtain ⟨hS_eq, hreg⟩ : restrictedSumset Γ = S ∧ IsRegularRestricted U V K s Γ :=
      saturate_properties hreg_orig
    have hlt : 2 * (#S : ℤ) < 2 * (#V : ℤ) + (#U : ℤ) - 2 * (K : ℤ) - 4 * (s : ℤ) := by
      have hr : 2 * (#S : ℝ) < 2 * (#V : ℝ) + (#U : ℝ) - 2 * (K : ℝ) - 4 * (s : ℝ) := by linarith
      exact_mod_cast hr
    -- Equation (eq:kneser_smallsetdists)
    have hdist : ∀ u₀ ∈ U, ∀ u ∈ U,
        2 * (#V : ℤ) - (#U : ℤ) + 2 * (K : ℤ) < 2 * (#((u +ᵥ V) ∩ (u₀ +ᵥ V)) : ℤ) := by
      intro u₀ hu₀ u hu
      have hs₀ := hS_eq ▸ card_vadd_sdiff_restrictedSumset_le hreg hu₀
      have hs₁ := hS_eq ▸ card_vadd_sdiff_restrictedSumset_le hreg hu
      have hunion_sub : (u +ᵥ V) ∪ (u₀ +ᵥ V) ⊆ (S ∪ ((u +ᵥ V) \ S)) ∪ ((u₀ +ᵥ V) \ S) := by
        intro x hx
        rcases mem_union.mp hx with hx₁ | hx₀ <;> by_cases hxS : x ∈ S
        · exact mem_union_left _ (mem_union_left _ hxS)
        · exact mem_union_left _ (mem_union_right _ (mem_sdiff.mpr ⟨hx₁, hxS⟩))
        · exact mem_union_left _ (mem_union_left _ hxS)
        · exact mem_union_right _ (mem_sdiff.mpr ⟨hx₀, hxS⟩)
      have hunion_le : #((u +ᵥ V) ∪ (u₀ +ᵥ V)) ≤ #S + 2 * s :=
        (card_le_card hunion_sub).trans ((card_union_le _ _).trans
          ((Nat.add_le_add_right (card_union_le _ _) _).trans (by omega)))
      have hie := card_union_add_card_inter (u +ᵥ V) (u₀ +ᵥ V)
      rw [card_vadd_finset, card_vadd_finset] at hie
      omega
    -- Equation (eq:kneser_manypopdist)
    set P := S.filter (fun σ ↦ #U ≤ 2 * U.addConvolution V σ)
    have hP_sub_S : P ⊆ S := filter_subset _ S
    have hP_lb : 2 * (#V : ℤ) - (#U : ℤ) + 2 * (K : ℤ) < 2 * (#P : ℤ) := by
      have hΓ_lb : (#U : ℤ) * ((#V : ℤ) - (s : ℤ)) ≤ (#Γ : ℤ) := by
        have hsum_deg := sum_leftDeg_eq_card (isRegularRestricted_iff.mp hreg).1
        calc (#U : ℤ) * ((#V : ℤ) - (s : ℤ))
            = ∑ _ ∈ U, ((#V : ℤ) - (s : ℤ)) := by rw [sum_const, nsmul_eq_mul]
          _ ≤ ∑ u ∈ U, (leftDeg Γ u : ℤ) :=
              sum_le_sum fun u hu ↦ (isRegularRestricted_iff.mp hreg).2.1 u hu
          _ = (#Γ : ℤ) := by exact_mod_cast hsum_deg
      have hΓ_eq : #Γ = ∑ σ ∈ S, U.addConvolution V σ :=
        (sum_addConvolution_eq_card_filter_rk U V S).symm
      have hsplit : 2 * (#Γ : ℤ) ≤ ((#P : ℤ) + (#S : ℤ)) * (#U : ℤ) := by
        have hpart : #(S \ P) + #P = #S := card_sdiff_add_card_eq_card hP_sub_S
        have hsum_split : ∑ σ ∈ S, U.addConvolution V σ =
            (∑ σ ∈ P, U.addConvolution V σ) + ∑ σ ∈ S \ P, U.addConvolution V σ := by
          rw [← sum_union disjoint_sdiff_self_right, union_sdiff_of_subset hP_sub_S]
        have hP_ub : ∑ σ ∈ P, 2 * U.addConvolution V σ ≤ #P * (2 * #U) := by
          calc ∑ σ ∈ P, 2 * U.addConvolution V σ
              ≤ ∑ _ ∈ P, 2 * #U :=
                sum_le_sum fun _ _ ↦ Nat.mul_le_mul_left 2 addConvolution_le_card_left
            _ = #P * (2 * #U) := by rw [sum_const, smul_eq_mul]
        have hNP_ub : ∑ σ ∈ S \ P, 2 * U.addConvolution V σ ≤ #(S \ P) * #U := by
          calc ∑ σ ∈ S \ P, 2 * U.addConvolution V σ
              ≤ ∑ _ ∈ S \ P, #U := by
                refine sum_le_sum fun σ hσ ↦ ?_
                have hnot : ¬ (#U ≤ 2 * U.addConvolution V σ) := fun hle ↦
                  (mem_sdiff.mp hσ).2 (mem_filter.mpr ⟨(mem_sdiff.mp hσ).1, hle⟩)
                omega
            _ = #(S \ P) * #U := by rw [sum_const, smul_eq_mul]
        have hnat : 2 * #Γ ≤ (#P + #S) * #U := by
          rw [hΓ_eq, hsum_split, mul_add, mul_sum, mul_sum]
          have hlin : #P * (2 * #U) + #(S \ P) * #U = (#P + (#(S \ P) + #P)) * #U := by ring
          rw [hpart] at hlin
          omega
        exact_mod_cast hnat
      have hU_pos : (0 : ℤ) < (#U : ℤ) := Nat.cast_pos.mpr hU_ne.card_pos
      have hVS_le : 2 * ((#V : ℤ) - (s : ℤ)) ≤ (#P : ℤ) + (#S : ℤ) := by nlinarith
      omega
    -- Equation (eq:kneser_popcolornborhood)
    have hpop_nbh : ∀ v ∈ V, (∃ u₀ ∈ U, u₀ + v ∈ P) → ∀ u ∈ U, u + v ∈ S := by
      rintro v hv ⟨u₀, hu₀, hmemP⟩ u hu
      have hconv_u₀ : #U ≤ 2 * U.addConvolution V (u₀ + v) := (mem_filter.mp hmemP).2
      let V₀ := V.filter (fun v' ↦ u₀ + v - v' ∈ U)
      have hV₀_card : #V₀ = U.addConvolution V (u₀ + v) := by
        rw [← card_add_eq]
        refine card_nbij' (fun v' ↦ (u₀ + v - v', v')) Prod.snd ?_ ?_ (fun _ _ ↦ rfl) ?_
        · intro v' hv'
          simp only [V₀, mem_coe, mem_filter, mem_product] at hv' ⊢
          exact ⟨⟨hv'.2, hv'.1⟩, sub_add_cancel _ _⟩
        · intro p hp
          simp only [V₀, mem_coe, mem_filter, mem_product] at hp ⊢
          have heq : u₀ + v - p.2 = p.1 := by rw [← hp.2]; abel
          exact ⟨hp.1.2, heq ▸ hp.1.1⟩
        · intro p hp
          simp only [mem_coe, mem_filter] at hp
          exact Prod.ext (by dsimp; rw [← hp.2]; abel) rfl
      let V₁ := V.filter (fun v' ↦ v' + u - u₀ ∈ V)
      have hV₁_card : #V₁ = #((u +ᵥ V) ∩ (u₀ +ᵥ V)) := by
        refine card_nbij' (fun v' ↦ u + v') (fun w ↦ w - u) ?_ ?_
          (fun v' _ ↦ add_sub_cancel_left u v') (fun w _ ↦ by dsimp; abel)
        · intro v' hv'
          simp only [V₁, mem_coe, mem_filter, mem_inter, mem_vadd_finset, vadd_eq_add] at hv' ⊢
          exact ⟨⟨v', hv'.1, rfl⟩, ⟨v' + u - u₀, hv'.2, by abel⟩⟩
        · intro w hw
          simp only [V₁, mem_coe, mem_filter, mem_inter, mem_vadd_finset, vadd_eq_add] at hw ⊢
          rcases hw with ⟨⟨v', hv', rfl⟩, ⟨v'', hv'', hv''_eq⟩⟩
          have h1 : u + v' - u = v' := by abel
          have h2 : v' + u - u₀ = v'' := by rw [add_comm v' u, ← hv''_eq]; abel
          rw [h1, h2]
          exact ⟨hv', hv''⟩
      have hunion_le : #(V₀ ∪ V₁) ≤ #V :=
        card_le_card (union_subset (filter_subset _ V) (filter_subset _ V))
      have hie := card_union_add_card_inter V₀ V₁
      have hd := hdist u₀ hu₀ u hu
      have hinter_gt : K ≤ #(V₀ ∩ V₁) := by omega
      have hinter_le_conv : #(V₀ ∩ V₁) ≤ U.addConvolution V (u + v) := by
        rw [← card_add_eq]
        refine card_le_card_of_injOn (fun v' ↦ (u₀ + v - v', v' + u - u₀)) ?_ ?_
        · intro v' hv'
          simp only [V₀, V₁, mem_coe, mem_inter, mem_filter, mem_product] at hv' ⊢
          exact ⟨⟨hv'.1.2, hv'.2.2⟩, by abel⟩
        · intro v₁ _ v₂ _ heq
          exact add_right_cancel (sub_left_inj.mp (Prod.mk.inj heq).2)
      rw [← hS_eq]
      exact (isRegularRestricted_iff.mp hreg).2.2.2 (u + v) (add_mem_add hu hv)
        (hinter_gt.trans hinter_le_conv)
    -- Induced subgraph on U × V'
    set V' := V.filter (fun v ↦ ∀ u ∈ U, u + v ∉ P)
    set Γ' := Γ.filter (fun p ↦ p.2 ∈ V')
    have hS'_sub : restrictedSumset Γ' ⊆ S \ P := by
      intro c hc
      obtain ⟨⟨u, v⟩, hp, rfl⟩ := mem_restrictedSumset_iff.mp hc
      obtain ⟨hpΓ, hvV'⟩ := mem_filter.mp hp
      have huU : u ∈ U := (mem_product.mp ((filter_subset _ _) hpΓ)).1
      exact mem_sdiff.mpr ⟨(mem_filter.mp hpΓ).2, (mem_filter.mp hvV').2 u huU⟩
    have hne' : restrictedSumset Γ' ≠ U + V' := by
      intro heq'
      apply hne_orig
      apply Subset.antisymm (restrictedSumset_subset_add (isRegularRestricted_iff.mp hreg_orig).1)
      intro c hc
      obtain ⟨u, hu, v, hv, rfl⟩ := mem_add.mp hc
      by_cases hv' : v ∈ V'
      · have : u + v ∈ U + V' := add_mem_add hu hv'
        rw [← heq'] at this
        exact (mem_sdiff.mp (hS'_sub this)).1
      · have hnot : ¬ (∀ u₀ ∈ U, u₀ + v ∉ P) := fun h ↦ hv' (mem_filter.mpr ⟨hv, h⟩)
        push Not at hnot
        exact hpop_nbh v hv hnot u hu
    have hreg' : IsRegularRestricted U V' K s Γ' := by
      rw [isRegularRestricted_iff]
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro p hp
        obtain ⟨hpΓ, hv'⟩ := mem_filter.mp hp
        exact mem_product.mpr ⟨(mem_product.mp ((filter_subset _ _) hpΓ)).1, hv'⟩
      · intro u hu
        have hsdiff_sub : V' \ leftNbh Γ' u ⊆ V \ leftNbh Γ u := by
          intro v hv
          obtain ⟨hvV', hv_not⟩ := mem_sdiff.mp hv
          refine mem_sdiff.mpr ⟨(filter_subset _ V) hvV', fun hvΓ ↦ hv_not ?_⟩
          exact mem_leftNbh_iff.mpr (mem_filter.mpr ⟨mem_leftNbh_iff.mp hvΓ, hvV'⟩)
        have hnbh_sub' : leftNbh Γ' u ⊆ V' := fun v hv ↦ (mem_filter.mp (mem_leftNbh_iff.mp hv)).2
        have hnbh_sub : leftNbh Γ u ⊆ V :=
          leftNbh_subset_of_subset_product (filter_subset _ _) u
        have hc₁ : #(V' \ leftNbh Γ' u) ≤ #(V \ leftNbh Γ u) := card_le_card hsdiff_sub
        have hp₁ := card_sdiff_add_card_eq_card hnbh_sub'
        have hp₂ := card_sdiff_add_card_eq_card hnbh_sub
        have hdeg_u := hreg.card_left_le hu
        rw [leftDeg_def] at hdeg_u ⊢
        omega
      · intro v hv
        have heq_nbh : rightNbh Γ' v = rightNbh Γ v := by ext u; simp [Γ', mem_rightNbh_iff, hv]
        rw [rightDeg_def, heq_nbh, ← rightDeg_def]
        exact (isRegularRestricted_iff.mp hreg).2.2.1 v ((filter_subset _ V) hv)
      · intro c hc hconv
        have hV'_sub : V' ⊆ V := filter_subset _ V
        have hc_S : c ∈ S := hS_eq ▸ (isRegularRestricted_iff.mp hreg).2.2.2 c
          (add_subset_add Subset.rfl hV'_sub hc) (hconv.trans (addConvolution_mono_right hV'_sub c))
        obtain ⟨u, hu, v, hv', rfl⟩ := mem_add.mp hc
        exact mem_restrictedSumset_iff.mpr
          ⟨(u, v), mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hu, hV'_sub hv'⟩, hc_S⟩, hv'⟩,
            rfl⟩
    -- Bound #V' < #U and apply IH to (V', U, Γ'.image Prod.swap)
    obtain ⟨u₁, hu₁⟩ := hU_ne
    have htriv_lb : #V' ≤ #(restrictedSumset Γ') + s := by
      have hdeg := hreg'.card_left_le hu₁
      have hle_sum : leftDeg Γ' u₁ ≤ #(restrictedSumset Γ') := by
        rw [leftDeg_def, ← card_vadd_finset u₁ (leftNbh Γ' u₁)]
        refine card_le_card fun x hx ↦ ?_
        obtain ⟨v, hv, rfl⟩ := mem_vadd_finset.mp hx
        exact mem_restrictedSumset_iff.mpr ⟨(u₁, v), mem_leftNbh_iff.mp hv, rfl⟩
      omega
    have hS'_add_P : #(restrictedSumset Γ') + #P ≤ #S :=
      (Nat.add_le_add_right (card_le_card hS'_sub) #P).trans_eq
        (card_sdiff_add_card_eq_card hP_sub_S)
    have hV'_lt_U : #V' < #U := by omega
    have hne_swap : restrictedSumset (Γ'.image Prod.swap) ≠ V' + U := by
      rwa [restrictedSumset_swap, add_comm]
    have hih := ih #V' (hUn ▸ hV'_lt_U) V' U K s (Γ'.image Prod.swap) rfl hV'_lt_U.le
      (isRegularRestricted_swap hreg') hne_swap
    rw [restrictedSumset_swap] at hih
    have hih_int : 2 * (#U : ℤ) + (#V' : ℤ) - 2 * (K : ℤ) - 4 * (s : ℤ) ≤
        2 * (#(restrictedSumset Γ') : ℤ) := by
      have hr : 2 * (#U : ℝ) + (#V' : ℝ) - 2 * (K : ℝ) - 4 * (s : ℝ) ≤
          2 * (#(restrictedSumset Γ') : ℝ) := by linarith
      exact_mod_cast hr
    omega
  exact hmain #U U V K s Γ rfl hUV hreg hne

end RobustKneser

/-! ### Convex hull endpoint equivalence and modular restricted sumset bounds in `ℤ` -/

section ModularProjection

/-- For integers `a ≤ b`, the discrete convex hull `intConvexHull U` equals `Icc a b` if and only
if `a ∈ U`, `b ∈ U`, and `U ⊆ Icc a b`. -/
lemma intConvexHull_eq_Icc_iff {U : Finset ℤ} {a b : ℤ} (hab : a ≤ b) :
    intConvexHull U = Icc a b ↔ a ∈ U ∧ b ∈ U ∧ U ⊆ Icc a b := by
  constructor
  · intro heq
    have hU : U.Nonempty := by
      by_contra hemp
      rw [not_nonempty_iff_eq_empty] at hemp
      rw [hemp, intConvexHull_empty] at heq
      exact notMem_empty a (heq ▸ mem_Icc.mpr ⟨le_rfl, hab⟩)
    have hsub : U ⊆ Icc a b := heq ▸ subset_intConvexHull U
    rw [intConvexHull_of_nonempty hU] at heq
    have ha_mem : a ∈ Icc (U.min' hU) (U.max' hU) := heq ▸ mem_Icc.mpr ⟨le_rfl, hab⟩
    have hb_mem : b ∈ Icc (U.min' hU) (U.max' hU) := heq ▸ mem_Icc.mpr ⟨hab, le_rfl⟩
    have hmin_eq : U.min' hU = a :=
      le_antisymm (mem_Icc.mp ha_mem).1 (mem_Icc.mp (hsub (min'_mem U hU))).1
    have hmax_eq : U.max' hU = b :=
      le_antisymm (mem_Icc.mp (hsub (max'_mem U hU))).2 (mem_Icc.mp hb_mem).2
    exact ⟨hmin_eq ▸ min'_mem U hU, hmax_eq ▸ max'_mem U hU, hsub⟩
  · rintro ⟨ha, hb, hsub⟩
    have hU : U.Nonempty := ⟨a, ha⟩
    rw [intConvexHull_of_nonempty hU]
    have hmin_eq : U.min' hU = a :=
      le_antisymm (min'_le U a ha) (le_min' U hU a fun x hx ↦ (mem_Icc.mp (hsub hx)).1)
    have hmax_eq : U.max' hU = b :=
      le_antisymm (max'_le U hU b fun x hx ↦ (mem_Icc.mp (hsub hx)).2) (le_max' U b hb)
    rw [hmin_eq, hmax_eq]

private lemma gcd_natAbs_mem_closure (S : Finset ℤ) :
    ((S.gcd Int.natAbs : ℕ) : ℤ) ∈ AddSubgroup.closure (S : Set ℤ) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S _ ih =>
    rw [Finset.gcd_insert]
    let g := S.gcd Int.natAbs
    have hg_eq : ((GCDMonoid.gcd a.natAbs g : ℕ) : ℤ) = (Int.gcd a (g : ℤ) : ℤ) := by
      change (Nat.gcd a.natAbs g : ℤ) = (Nat.gcd a.natAbs (g : ℤ).natAbs : ℤ)
      rw [Int.natAbs_natCast]
    rw [hg_eq, Int.gcd_eq_gcd_ab a (g : ℤ)]
    let H := AddSubgroup.closure ((insert a S : Finset ℤ) : Set ℤ)
    have haH : a ∈ H := AddSubgroup.subset_closure (by simp)
    have hgH : (g : ℤ) ∈ H := AddSubgroup.closure_mono (by simp) ih
    have hm₁ : Int.gcdA a (g : ℤ) • a ∈ H := H.zsmul_mem haH _
    have hm₂ : Int.gcdB a (g : ℤ) • (g : ℤ) ∈ H := H.zsmul_mem hgH _
    rw [zsmul_eq_mul, mul_comm] at hm₁ hm₂
    exact H.add_mem hm₁ hm₂

private lemma pos_of_gcd_one_subset_Icc {U V : Finset ℤ} {ℓ : ℕ}
    (hgcd : intSetGcd (U ∪ V) = 1) (h0U : (0 : ℤ) ∈ U)
    (hU : U ⊆ Icc 0 (ℓ : ℤ)) (hV : V ⊆ Icc 0 (ℓ : ℤ)) : 1 ≤ ℓ := by
  by_contra hℓ0
  have h0 : ℓ = 0 := by omega
  subst h0
  have hsub : U ∪ V = {0} := by
    refine Subset.antisymm (fun x hx ↦ ?_) (singleton_subset_iff.mpr (mem_union_left V h0U))
    rcases mem_union.mp hx with hxU | hxV
    · simpa using hU hxU
    · simpa using hV hxV
  rw [intSetGcd_def, hsub, gcd_singleton] at hgcd
  simp at hgcd

private lemma zmod_cast_injOn_Ico {ℓ : ℕ} :
    Set.InjOn (Int.castAddHom (ZMod ℓ)) (Ico 0 (ℓ : ℤ) : Set ℤ) := by
  intro x hx y hy hxy
  simp only [mem_coe, mem_Ico] at hx hy
  have hsub : ((y - x : ℤ) : ZMod ℓ) = 0 := by
    push_cast
    exact sub_eq_zero.mpr (by simpa using hxy.symm)
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (y - x) ℓ).mp hsub
  have hk0 : k = 0 := by nlinarith
  rw [hk0, mul_zero] at hk
  linarith

private lemma card_sub_one_le_card_image_zmod {ℓ : ℕ} {S : Finset ℤ}
    (hS : S ⊆ Icc 0 (ℓ : ℤ)) :
    #S - 1 ≤ #(S.image (Int.castAddHom (ZMod ℓ))) := by
  have hsdiff_sub : S \ {(ℓ : ℤ)} ⊆ Ico 0 (ℓ : ℤ) := by
    intro x hx
    obtain ⟨hxS, hx_ne⟩ := mem_sdiff.mp hx
    have hxI := mem_Icc.mp (hS hxS)
    exact mem_Ico.mpr ⟨hxI.1, lt_of_le_of_ne hxI.2 (mem_singleton.not.mp hx_ne)⟩
  have hinj : Set.InjOn (Int.castAddHom (ZMod ℓ)) ((S \ {(ℓ : ℤ)} : Finset ℤ) : Set ℤ) :=
    zmod_cast_injOn_Ico.mono (coe_subset.mpr hsdiff_sub)
  calc #S - 1
      ≤ #(S \ {(ℓ : ℤ)}) := by simpa using le_card_sdiff {(ℓ : ℤ)} S
    _ = #((S \ {(ℓ : ℤ)}).image (Int.castAddHom (ZMod ℓ))) := (card_image_of_injOn hinj).symm
    _ ≤ #(S.image (Int.castAddHom (ZMod ℓ))) := card_le_card (image_subset_image sdiff_subset)

private lemma zmod_val_mem_of_mem_image {ℓ : ℕ} [NeZero ℓ] {S : Finset ℤ}
    (h0S : (0 : ℤ) ∈ S) (hS : S ⊆ Icc 0 (ℓ : ℤ)) {xm : ZMod ℓ}
    (hxm : xm ∈ S.image (Int.castAddHom (ZMod ℓ))) :
    (xm.val : ℤ) ∈ S := by
  obtain ⟨x, hxS, rfl⟩ := mem_image.mp hxm
  have hxI := mem_Icc.mp (hS hxS)
  by_cases hxℓ : x = (ℓ : ℤ)
  · subst hxℓ
    have hcast : (Int.castAddHom (ZMod ℓ)) (ℓ : ℤ) = 0 := by
      change ((ℓ : ℤ) : ZMod ℓ) = 0
      exact_mod_cast ZMod.natCast_self ℓ
    rw [hcast, ZMod.val_zero]
    exact h0S
  · have hcast_eq : (Int.castAddHom (ZMod ℓ)) ((Int.castAddHom (ZMod ℓ) x).val : ℤ) =
        Int.castAddHom (ZMod ℓ) x := by
      simp
    have hval_mem : (((Int.castAddHom (ZMod ℓ) x).val : ℕ) : ℤ) ∈ Ico 0 (ℓ : ℤ) :=
      mem_Ico.mpr ⟨Nat.cast_nonneg _, Nat.cast_lt.mpr (ZMod.val_lt _)⟩
    have hx_mem : x ∈ Ico 0 (ℓ : ℤ) := mem_Ico.mpr ⟨hxI.1, lt_of_le_of_ne hxI.2 hxℓ⟩
    exact (zmod_cast_injOn_Ico hval_mem hx_mem hcast_eq).symm ▸ hxS

private lemma restrictedSumset_image_hom {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    [DecidableEq G] [DecidableEq H] (f : G →+ H) (Γ : Finset (G × G)) :
    restrictedSumset (Γ.image (Prod.map f f)) = (restrictedSumset Γ).image f := by
  ext y
  simp only [mem_restrictedSumset_iff, mem_image, Prod.exists, Prod.map_apply, Prod.mk.injEq]
  exact ⟨fun ⟨_, _, ⟨u, v, huv, rfl, rfl⟩, hy⟩ ↦
      ⟨u + v, ⟨u, v, huv, rfl⟩, (map_add f u v).trans hy⟩,
    fun ⟨_, ⟨u, v, huv, rfl⟩, hy⟩ ↦
      ⟨f u, f v, ⟨u, v, huv, rfl, rfl⟩, (map_add f u v).symm.trans hy⟩⟩

/-- Modular projection regularity: for `1 ≤ ℓ`, finite subsets `U, V ⊆ [0, ℓ]` containing `0`
with `(ℓ : ℤ) ∈ U`, and a `(K, s)`-regular set `Γ ⊆ U ×ˢ V` with `K ≥ 1`, the canonical
projection `(Um, Vm, Γm)` in `ZMod ℓ` is `(2K, s)`-regular. -/
theorem mod_gamma_isRegularRestricted {U V : Finset ℤ} {ℓ : ℕ} [NeZero ℓ]
    (h0U : (0 : ℤ) ∈ U) (hℓU : (ℓ : ℤ) ∈ U) (hU : U ⊆ Icc 0 (ℓ : ℤ))
    (h0V : (0 : ℤ) ∈ V) (hV : V ⊆ Icc 0 (ℓ : ℤ))
    {K s : ℕ} (hK : 1 ≤ K) {Γ : Finset (ℤ × ℤ)}
    (hreg : IsRegularRestricted U V K s Γ) :
    let f := Int.castAddHom (ZMod ℓ)
    IsRegularRestricted (U.image f) (V.image f) (2 * K) s (Γ.image (Prod.map f f)) := by
  intro f
  set Um := U.image f
  set Vm := V.image f
  set Γm := Γ.image (Prod.map f f)
  rw [isRegularRestricted_iff]
  have hΓ_sub := (isRegularRestricted_iff.mp hreg).1
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro pm hpm
    obtain ⟨⟨u, v⟩, hp, rfl⟩ := mem_image.mp hpm
    obtain ⟨hu, hv⟩ := mem_product.mp (hΓ_sub hp)
    exact mem_product.mpr ⟨mem_image_of_mem f hu, mem_image_of_mem f hv⟩
  · intro um hum
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hum
    have hsdiff_sub : Vm \ leftNbh Γm (f u) ⊆ (V \ leftNbh Γ u).image f := by
      intro vm hvm
      obtain ⟨hvmV, hvm_not⟩ := mem_sdiff.mp hvm
      obtain ⟨v, hv, rfl⟩ := mem_image.mp hvmV
      refine mem_image_of_mem f (mem_sdiff.mpr ⟨hv, fun hv_nbh ↦ hvm_not ?_⟩)
      exact mem_leftNbh_iff.mpr (mem_image.mpr ⟨(u, v), mem_leftNbh_iff.mp hv_nbh, rfl⟩)
    have hnbh_Vm : leftNbh Γm (f u) ⊆ Vm := by
      intro vm hvm
      obtain ⟨⟨u', v'⟩, hp, heq⟩ := mem_image.mp (mem_leftNbh_iff.mp hvm)
      exact (Prod.mk.inj heq).2 ▸ mem_image_of_mem f (mem_product.mp (hΓ_sub hp)).2
    have hc₁ : #(Vm \ leftNbh Γm (f u)) ≤ #(V \ leftNbh Γ u) :=
      (card_le_card hsdiff_sub).trans card_image_le
    have hp₁ := card_sdiff_add_card_eq_card hnbh_Vm
    have hp₂ := card_sdiff_add_card_eq_card (leftNbh_subset_of_subset_product hΓ_sub u)
    have hdeg := hreg.card_left_le hu
    rw [leftDeg_def] at hdeg ⊢
    omega
  · intro vm hvm
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hvm
    have hsdiff_sub : Um \ rightNbh Γm (f v) ⊆ (U \ rightNbh Γ v).image f := by
      intro um hum
      obtain ⟨humU, hum_not⟩ := mem_sdiff.mp hum
      obtain ⟨u, hu, rfl⟩ := mem_image.mp humU
      refine mem_image_of_mem f (mem_sdiff.mpr ⟨hu, fun hu_nbh ↦ hum_not ?_⟩)
      exact mem_rightNbh_iff.mpr (mem_image.mpr ⟨(u, v), mem_rightNbh_iff.mp hu_nbh, rfl⟩)
    have hnbh_Um : rightNbh Γm (f v) ⊆ Um := by
      intro um hum
      obtain ⟨⟨u', v'⟩, hp, heq⟩ := mem_image.mp (mem_rightNbh_iff.mp hum)
      exact (Prod.mk.inj heq).1 ▸ mem_image_of_mem f (mem_product.mp (hΓ_sub hp)).1
    have hc₁ : #(Um \ rightNbh Γm (f v)) ≤ #(U \ rightNbh Γ v) :=
      (card_le_card hsdiff_sub).trans card_image_le
    have hp₁ := card_sdiff_add_card_eq_card hnbh_Um
    have hp₂ := card_sdiff_add_card_eq_card (rightNbh_subset_of_subset_product hΓ_sub v)
    have hdeg := hreg.card_right_le hv
    rw [rightDeg_def] at hdeg ⊢
    omega
  · intro cm _ hconv
    rw [restrictedSumset_image_hom, mem_image]
    let liftPair : ZMod ℓ × ZMod ℓ → ℤ × ℤ := fun p ↦ ((p.1.val : ℤ), (p.2.val : ℤ))
    have hinj_lift : Function.Injective liftPair := fun p₁ p₂ h ↦
      Prod.ext (ZMod.val_injective ℓ (Int.ofNat.inj (Prod.mk.inj h).1))
        (ZMod.val_injective ℓ (Int.ofNat.inj (Prod.mk.inj h).2))
    by_cases hcm0 : cm = 0
    · subst hcm0
      let F₀ := ((Um ×ˢ Vm).filter (fun p ↦ p.1 + p.2 = 0)) \ {(0, 0)}
      have hF₀_card : 2 * K - 1 ≤ #F₀ := by
        have h := le_card_sdiff {(0, 0)} ((Um ×ˢ Vm).filter (fun p ↦ p.1 + p.2 = 0))
        rw [card_add_eq] at h
        simpa [F₀] using (Nat.sub_le_sub_right hconv 1).trans h
      have hmap_ℓ : F₀.image liftPair ⊆ (U ×ˢ V).filter (fun q ↦ q.1 + q.2 = (ℓ : ℤ)) := by
        intro q hq
        obtain ⟨⟨am, bm⟩, hp, rfl⟩ := mem_image.mp hq
        obtain ⟨hp_filt, hp_ne0⟩ := mem_sdiff.mp hp
        obtain ⟨hab_prod, hab_sum⟩ := mem_filter.mp hp_filt
        obtain ⟨ham, hbm⟩ := mem_product.mp hab_prod
        have haU : (am.val : ℤ) ∈ U := zmod_val_mem_of_mem_image h0U hU ham
        have hbV : (bm.val : ℤ) ∈ V := zmod_val_mem_of_mem_image h0V hV hbm
        have ha_lt : am.val < ℓ := ZMod.val_lt am
        have hb_lt : bm.val < ℓ := ZMod.val_lt bm
        have hdvd : (ℓ : ℤ) ∣ ((am.val : ℤ) + (bm.val : ℤ)) := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
          push_cast
          simpa [ZMod.natCast_zmod_val] using hab_sum
        have hpos_sum : 0 < am.val + bm.val := by
          by_contra h0
          have ha0 : am = 0 := ZMod.val_injective ℓ (by rw [ZMod.val_zero]; omega)
          have hb0 : bm = 0 := ZMod.val_injective ℓ (by rw [ZMod.val_zero]; omega)
          exact hp_ne0 (mem_singleton.mpr (Prod.ext ha0 hb0))
        obtain ⟨k, hk⟩ := hdvd
        have hk1 : k = 1 := by nlinarith
        rw [hk1, mul_one] at hk
        exact mem_filter.mpr ⟨mem_product.mpr ⟨haU, hbV⟩, hk⟩
      have hconv_ℓ : K ≤ U.addConvolution V (ℓ : ℤ) := by
        rw [← card_add_eq]
        have h1 : #F₀ ≤ #((U ×ˢ V).filter (fun q ↦ q.1 + q.2 = (ℓ : ℤ))) :=
          (card_image_of_injective F₀ hinj_lift).symm.trans_le (card_le_card hmap_ℓ)
        omega
      have hℓ_mem : (ℓ : ℤ) ∈ restrictedSumset Γ :=
        (isRegularRestricted_iff.mp hreg).2.2.2 (ℓ : ℤ)
          (mem_add.mpr ⟨(ℓ : ℤ), hℓU, 0, h0V, add_zero _⟩) hconv_ℓ
      refine ⟨(ℓ : ℤ), hℓ_mem, ?_⟩
      change ((ℓ : ℤ) : ZMod ℓ) = 0
      exact_mod_cast ZMod.natCast_self ℓ
    · let c : ℤ := (cm.val : ℤ)
      have hc_pos : 1 ≤ c := by
        have hne0 : cm.val ≠ 0 := fun h ↦ hcm0 (ZMod.val_injective ℓ (h.trans ZMod.val_zero.symm))
        omega
      have hc_lt : c < (ℓ : ℤ) := Nat.cast_lt.mpr (ZMod.val_lt cm)
      let Fc := (Um ×ˢ Vm).filter (fun p ↦ p.1 + p.2 = cm)
      let G₁ := (U ×ˢ V).filter (fun q ↦ q.1 + q.2 = c)
      let G₂ := (U ×ˢ V).filter (fun q ↦ q.1 + q.2 = c + (ℓ : ℤ))
      have hmap_c : Fc.image liftPair ⊆ G₁ ∪ G₂ := by
        intro q hq
        obtain ⟨⟨am, bm⟩, hp, rfl⟩ := mem_image.mp hq
        obtain ⟨hab_prod, hab_sum⟩ := mem_filter.mp hp
        obtain ⟨ham, hbm⟩ := mem_product.mp hab_prod
        have haU : (am.val : ℤ) ∈ U := zmod_val_mem_of_mem_image h0U hU ham
        have hbV : (bm.val : ℤ) ∈ V := zmod_val_mem_of_mem_image h0V hV hbm
        have ha_lt : am.val < ℓ := ZMod.val_lt am
        have hb_lt : bm.val < ℓ := ZMod.val_lt bm
        have hdvd : (ℓ : ℤ) ∣ ((am.val : ℤ) + (bm.val : ℤ) - c) := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
          push_cast [c]
          rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
          exact sub_eq_zero.mpr hab_sum
        obtain ⟨k, hk⟩ := hdvd
        have hk01 : k = 0 ∨ k = 1 := by
          have hlo : -1 < k := by nlinarith
          have hhi : k < 2 := by nlinarith
          omega
        rcases hk01 with rfl | rfl
        · rw [mul_zero, sub_eq_zero] at hk
          exact mem_union_left _ (mem_filter.mpr ⟨mem_product.mpr ⟨haU, hbV⟩, hk⟩)
        · rw [mul_one, sub_eq_iff_eq_add'] at hk
          exact mem_union_right _ (mem_filter.mpr ⟨mem_product.mpr ⟨haU, hbV⟩, hk⟩)
      have hsum_conv : 2 * K ≤ U.addConvolution V c + U.addConvolution V (c + (ℓ : ℤ)) := by
        rw [← card_add_eq U V c, ← card_add_eq U V (c + (ℓ : ℤ))]
        calc 2 * K ≤ #Fc := by rwa [card_add_eq]
          _ = #(Fc.image liftPair) := (card_image_of_injective Fc hinj_lift).symm
          _ ≤ #(G₁ ∪ G₂) := card_le_card hmap_c
          _ ≤ #G₁ + #G₂ := card_union_le G₁ G₂
      have hsplit_K : K ≤ U.addConvolution V c ∨ K ≤ U.addConvolution V (c + (ℓ : ℤ)) := by omega
      rcases hsplit_K with hK₁ | hK₂
      · have hc_UV : c ∈ U + V := addConvolution_pos.mp (lt_of_lt_of_le (by omega) hK₁)
        refine ⟨c, (isRegularRestricted_iff.mp hreg).2.2.2 c hc_UV hK₁, ?_⟩
        change ((cm.val : ℤ) : ZMod ℓ) = cm
        exact_mod_cast ZMod.natCast_zmod_val cm
      · have hc_UV : c + (ℓ : ℤ) ∈ U + V := addConvolution_pos.mp (lt_of_lt_of_le (by omega) hK₂)
        refine ⟨c + (ℓ : ℤ), (isRegularRestricted_iff.mp hreg).2.2.2 _ hc_UV hK₂, ?_⟩
        rw [map_add]
        have h1 : f c = cm := by
          change ((cm.val : ℤ) : ZMod ℓ) = cm
          exact_mod_cast ZMod.natCast_zmod_val cm
        have h2 : f (ℓ : ℤ) = 0 := by
          change ((ℓ : ℤ) : ZMod ℓ) = 0
          exact_mod_cast ZMod.natCast_self ℓ
        rw [h1, h2, add_zero]

private lemma card_filter_preimage_ge_add_card_sub_two_s
    {U V : Finset ℤ} {ℓ : ℕ} [NeZero ℓ]
    (h0U : (0 : ℤ) ∈ U) (hℓU : (ℓ : ℤ) ∈ U)
    {K s : ℕ} {Γ : Finset (ℤ × ℤ)} (hreg : IsRegularRestricted U V K s Γ)
    {T : Finset (ZMod ℓ)}
    (hT_sub : T ⊆ restrictedSumset (Γ.image (Prod.map (Int.castAddHom (ZMod ℓ))
      (Int.castAddHom (ZMod ℓ)))))
    (hI_sub : (leftNbh Γ 0 ∩ leftNbh Γ (ℓ : ℤ)).image (Int.castAddHom (ZMod ℓ)) ⊆ T) :
    (#T : ℤ) + (#V : ℤ) - 2 * (s : ℤ) ≤
      (#((restrictedSumset Γ).filter (fun w ↦ Int.castAddHom (ZMod ℓ) w ∈ T)) : ℤ) := by
  set f := Int.castAddHom (ZMod ℓ)
  set S := restrictedSumset Γ
  set I := leftNbh Γ 0 ∩ leftNbh Γ (ℓ : ℤ)
  have hℓ_pos : 1 ≤ (ℓ : ℤ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero (NeZero.ne ℓ))
  have hT_img : T ⊆ S.image f := by rwa [← restrictedSumset_image_hom]
  have hfib : ∀ xm ∈ T, (S.filter (fun w ↦ f w = xm)).Nonempty := by
    intro xm hxm
    obtain ⟨w, hwS, hwf⟩ := mem_image.mp (hT_img hxm)
    exact ⟨w, mem_filter.mpr ⟨hwS, hwf⟩⟩
  let m : {xm // xm ∈ T} → ℤ := fun xm ↦ (S.filter (fun w ↦ f w = xm.1)).min' (hfib xm.1 xm.2)
  have hm_mem : ∀ xm : {xm // xm ∈ T}, m xm ∈ S ∧ f (m xm) = xm.1 :=
    fun xm ↦ mem_filter.mp (min'_mem _ (hfib xm.1 xm.2))
  have hm_inj : Function.Injective m := fun x₁ x₂ h ↦
    Subtype.ext ((hm_mem x₁).2.symm.trans ((congrArg f h).trans (hm_mem x₂).2))
  let M := T.attach.image m
  let J := I.image (fun v ↦ v + (ℓ : ℤ))
  have hM_card : #M = #T := (card_image_of_injective _ hm_inj).trans card_attach
  have hJ_card : #J = #I := card_image_of_injective I (add_left_injective (ℓ : ℤ))
  have hfℓ : f (ℓ : ℤ) = 0 := by
    change ((ℓ : ℤ) : ZMod ℓ) = 0
    exact_mod_cast ZMod.natCast_self ℓ
  have hMJ_sub : M ∪ J ⊆ S.filter (fun w ↦ f w ∈ T) := by
    refine union_subset ?_ ?_
    · intro w hw
      obtain ⟨xm, _, rfl⟩ := mem_image.mp hw
      exact mem_filter.mpr ⟨(hm_mem xm).1, (hm_mem xm).2.symm ▸ xm.2⟩
    · intro w hw
      obtain ⟨v, hvI, rfl⟩ := mem_image.mp hw
      have hvS : v + (ℓ : ℤ) ∈ S := mem_restrictedSumset_iff.mpr
        ⟨((ℓ : ℤ), v), mem_leftNbh_iff.mp (mem_inter.mp hvI).2, add_comm _ _⟩
      have hfv : f (v + (ℓ : ℤ)) = f v := by rw [map_add, hfℓ, add_zero]
      exact mem_filter.mpr ⟨hvS, hfv ▸ hI_sub (mem_image_of_mem f hvI)⟩
  have hMJ_disj : Disjoint M J := by
    rw [disjoint_left]
    intro w hwM hwJ
    obtain ⟨xm, _, hmx⟩ := mem_image.mp hwM
    obtain ⟨v, hvI, hv_eq⟩ := mem_image.mp hwJ
    have hv0 : v ∈ S :=
      mem_restrictedSumset_iff.mpr ⟨(0, v), mem_leftNbh_iff.mp (mem_inter.mp hvI).1, zero_add v⟩
    have hfv : f v = xm.1 := by
      calc f v = f (v + (ℓ : ℤ)) := by rw [map_add, hfℓ, add_zero]
        _ = f (m xm) := by rw [hv_eq, hmx]
        _ = xm.1 := (hm_mem xm).2
    have hle : m xm ≤ v := min'_le _ v (mem_filter.mpr ⟨hv0, hfv⟩)
    omega
  have hTI_le : #T + #I ≤ #(S.filter (fun w ↦ f w ∈ T)) := by
    rw [← hM_card, ← hJ_card, ← card_union_of_disjoint hMJ_disj]
    exact card_le_card hMJ_sub
  have hΓ_sub := (isRegularRestricted_iff.mp hreg).1
  have hunion_V : #(leftNbh Γ 0 ∪ leftNbh Γ (ℓ : ℤ)) ≤ #V :=
    card_le_card (union_subset (leftNbh_subset_of_subset_product hΓ_sub 0)
      (leftNbh_subset_of_subset_product hΓ_sub (ℓ : ℤ)))
  have hie : #(leftNbh Γ 0 ∪ leftNbh Γ (ℓ : ℤ)) + #I =
      #(leftNbh Γ 0) + #(leftNbh Γ (ℓ : ℤ)) :=
    card_union_add_card_inter (leftNbh Γ 0) (leftNbh Γ (ℓ : ℤ))
  have hd0 := hreg.card_left_le h0U
  have hdℓ := hreg.card_left_le hℓU
  rw [leftDeg_def] at hd0 hdℓ
  omega

private lemma coset_preimage_card_lb
    {U V : Finset ℤ} {ℓ : ℕ} {K s : ℕ} {Γ : Finset (ℤ × ℤ)}
    (hreg : IsRegularRestricted U V K s Γ)
    (hU_ne : (U.image (Int.castAddHom (ZMod ℓ))).Nonempty)
    (hV_ne : (V.image (Int.castAddHom (ZMod ℓ))).Nonempty)
    {um vm : ZMod ℓ}
    (hum : um ∈ U.image (Int.castAddHom (ZMod ℓ)))
    (hvm : vm ∈ V.image (Int.castAddHom (ZMod ℓ))) :
    let f := Int.castAddHom (ZMod ℓ)
    let Um := U.image f
    let Vm := V.image f
    let H_set := (Um + Vm).addStabilizer
    let H_sub := AddAction.stabilizer (ZMod ℓ) (Um + Vm)
    let π := QuotientAddGroup.mk' H_sub
    (#H_set : ℤ) + (#Um : ℤ) + (#Vm : ℤ) - (#(Um + Vm) : ℤ) - 2 * (s : ℤ) - 1 ≤
      (#((restrictedSumset Γ).filter (fun c ↦ π (f c) = π (um + vm))) : ℤ) := by
  intro f Um Vm H_set H_sub π
  have hUVm : (Um + Vm).Nonempty := hU_ne.add hV_ne
  set U' := U.filter (fun u ↦ π (f u) = π um)
  set V' := V.filter (fun v ↦ π (f v) = π vm)
  have hU'_ne : U'.Nonempty := by
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hum
    exact ⟨u, mem_filter.mpr ⟨hu, rfl⟩⟩
  have hV'_ne : V'.Nonempty := by
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hvm
    exact ⟨v, mem_filter.mpr ⟨hv, rfl⟩⟩
  set u_min := U'.min' hU'_ne
  set v_max := V'.max' hV'_ne
  have hu_min : u_min ∈ U' := min'_mem U' hU'_ne
  have hv_max : v_max ∈ V' := max'_mem V' hV'_ne
  let A := V'.image (fun v ↦ u_min + v)
  let B := U'.image (fun u ↦ u + v_max)
  have hAB_inter : A ∩ B = {u_min + v_max} := by
    ext x
    simp only [A, B, mem_inter, mem_image, mem_singleton]
    constructor
    · rintro ⟨⟨v, hv, rfl⟩, ⟨u, hu, heq⟩⟩
      have humin : u_min ≤ u := min'_le U' u hu
      have hvmax : v ≤ v_max := le_max' V' v hv
      omega
    · rintro rfl
      exact ⟨⟨v_max, hv_max, rfl⟩, ⟨u_min, hu_min, rfl⟩⟩
  have hAB_card : #(A ∪ B) + 1 = #U' + #V' := by
    have hie := card_union_add_card_inter A B
    rw [hAB_inter, card_singleton, card_image_of_injective V' (add_right_injective u_min),
      card_image_of_injective U' (add_left_injective v_max)] at hie
    omega
  set Fq := (restrictedSumset Γ).filter (fun c ↦ π (f c) = π (um + vm))
  have hAB_sdiff : (A ∪ B) \ Fq ⊆
      ((V \ leftNbh Γ u_min).image (fun v ↦ u_min + v)) ∪
        ((U \ rightNbh Γ v_max).image (fun u ↦ u + v_max)) := by
    intro c hc
    obtain ⟨hcAB, hc_not⟩ := mem_sdiff.mp hc
    rcases mem_union.mp hcAB with hcA | hcB
    · obtain ⟨v, hvV', rfl⟩ := mem_image.mp hcA
      refine mem_union_left _ (mem_image_of_mem _ (mem_sdiff.mpr ⟨(mem_filter.mp hvV').1, ?_⟩))
      intro hv_nbh
      refine hc_not (mem_filter.mpr ⟨mem_restrictedSumset_iff.mpr
        ⟨(u_min, v), mem_leftNbh_iff.mp hv_nbh, rfl⟩, ?_⟩)
      rw [map_add, map_add, (mem_filter.mp hu_min).2, (mem_filter.mp hvV').2, ← map_add]
    · obtain ⟨u, huU', rfl⟩ := mem_image.mp hcB
      refine mem_union_right _ (mem_image_of_mem _ (mem_sdiff.mpr ⟨(mem_filter.mp huU').1, ?_⟩))
      intro hu_nbh
      refine hc_not (mem_filter.mpr ⟨mem_restrictedSumset_iff.mpr
        ⟨(u, v_max), mem_rightNbh_iff.mp hu_nbh, rfl⟩, ?_⟩)
      rw [map_add, map_add, (mem_filter.mp huU').2, (mem_filter.mp hv_max).2, ← map_add]
  have hΓ_sub := (isRegularRestricted_iff.mp hreg).1
  have hs_left : #(V \ leftNbh Γ u_min) ≤ s := by
    have hp := card_sdiff_add_card_eq_card (leftNbh_subset_of_subset_product hΓ_sub u_min)
    have hd := hreg.card_left_le (mem_filter.mp hu_min).1
    rw [leftDeg_def] at hd; omega
  have hs_right : #(U \ rightNbh Γ v_max) ≤ s := by
    have hp := card_sdiff_add_card_eq_card (rightNbh_subset_of_subset_product hΓ_sub v_max)
    have hd := hreg.card_right_le (mem_filter.mp hv_max).1
    rw [rightDeg_def] at hd; omega
  have hFq_lb1 : (#U' : ℤ) + (#V' : ℤ) - 2 * (s : ℤ) - 1 ≤ (#Fq : ℤ) := by
    have hsdiff_le : #((A ∪ B) \ Fq) ≤ 2 * s :=
      (card_le_card hAB_sdiff).trans ((card_union_le _ _).trans
        ((Nat.add_le_add card_image_le card_image_le).trans (by omega)))
    have hp := card_inter_add_card_sdiff (A ∪ B) Fq
    have hc_le : #((A ∪ B) ∩ Fq) ≤ #Fq := card_le_card inter_subset_right
    omega
  have hcoset_est : ∀ (S : Finset ℤ) (xm : ZMod ℓ), xm ∈ S.image f →
      (#H_set : ℤ) + (#(S.image f) : ℤ) - (#(S.image f + H_set) : ℤ) ≤
        (#(S.filter (fun x ↦ π (f x) = π xm)) : ℤ) := by
    intro S xm hxm
    set Sm := S.image f
    set S' := S.filter (fun x ↦ π (f x) = π xm)
    have hcos_sub : xm +ᵥ H_set ⊆ Sm + H_set := by
      intro z hz
      obtain ⟨h, hh, rfl⟩ := mem_vadd_finset.mp hz
      exact add_mem_add hxm hh
    have hinter_img : (xm +ᵥ H_set) ∩ Sm ⊆ S'.image f := by
      intro z hz
      obtain ⟨hz_cos, hzSm⟩ := mem_inter.mp hz
      obtain ⟨h, hh, rfl⟩ := mem_vadd_finset.mp hz_cos
      obtain ⟨x, hxS, hfx⟩ := mem_image.mp hzSm
      refine mem_image.mpr ⟨x, mem_filter.mpr ⟨hxS, ?_⟩, hfx⟩
      rw [hfx, vadd_eq_add, map_add]
      have hh0 : π h = 0 := (QuotientAddGroup.eq_zero_iff h).mpr
        ((Finset.mem_addStabilizer_iff_mem_stabilizer hUVm).mp hh)
      rw [hh0, add_zero]
    have hSm_sub : Sm ⊆ Sm + H_set :=
      fun z hz ↦ mem_add.mpr ⟨z, hz, 0, Finset.zero_mem_addStabilizer hUVm, add_zero z⟩
    have hc1 : #((xm +ᵥ H_set) ∩ Sm) ≤ #S' := (card_le_card hinter_img).trans card_image_le
    have hc2 : #((xm +ᵥ H_set) \ Sm) + #Sm ≤ #(Sm + H_set) := by
      have hp := card_sdiff_add_card_eq_card hSm_sub
      have hle := card_le_card (sdiff_subset_sdiff hcos_sub (Subset.refl Sm))
      omega
    have hp0 := card_inter_add_card_sdiff (xm +ᵥ H_set) Sm
    rw [card_vadd_finset] at hp0
    omega
  have hU'_est : (#H_set : ℤ) + (#Um : ℤ) - (#(Um + H_set) : ℤ) ≤ (#U' : ℤ) := hcoset_est U um hum
  have hV'_est : (#H_set : ℤ) + (#Vm : ℤ) - (#(Vm + H_set) : ℤ) ≤ (#V' : ℤ) := hcoset_est V vm hvm
  have hkneser : #(Um + H_set) + #(Vm + H_set) ≤ #(Um + Vm) + #H_set :=
    Finset.card_add_stabilizer_add_le hU_ne hV_ne
  omega

private lemma two_mul_le_of_lt_mul {h m : ℕ} (hlt : h < m * h) : 2 * h ≤ m * h := by
  have hm : 2 ≤ m := by
    by_contra hm_lt
    have hm_le : m ≤ 1 := by omega
    have : m * h ≤ 1 * h := Nat.mul_le_mul_right h hm_le
    omega
  exact Nat.mul_le_mul_right h hm

private lemma int_mul_add_ge {q h d : ℤ} (hq : 1 ≤ q) (hd : 0 ≤ d) :
    q * h + d ≤ q * (h + d) := by
  nlinarith

/-- Endpoint formulation of the integer modular restricted sumset bound: for finite subsets
`U, V ⊆ [0, ℓ]` with `intSetGcd (U ∪ V) = 1`, `0 ∈ U`, `(ℓ : ℤ) ∈ U`, `0 ∈ V`, `K ≥ 2`, and
`(K, s)`-regular `Γ ⊆ U ×ˢ V`:
- if `ℓ ≤ |U| + |V| - 2K - 2`, then `|U +_Γ V| ≥ ℓ + |V| - 2s`;
- if `ℓ > |U| + |V| - 2K - 2`, then `|U +_Γ V| ≥ |U| + |V| + min(|U|, |V|)/2 - 4s - 2K - 2`. -/
theorem prop_almost1_endpoints {U V : Finset ℤ} {ℓ : ℕ}
    (hgcd : intSetGcd (U ∪ V) = 1)
    (h0U : (0 : ℤ) ∈ U) (hℓU : (ℓ : ℤ) ∈ U) (hU : U ⊆ Icc 0 (ℓ : ℤ))
    (h0V : (0 : ℤ) ∈ V) (hV : V ⊆ Icc 0 (ℓ : ℤ))
    {K s : ℕ} (hK : 2 ≤ K) {Γ : Finset (ℤ × ℤ)}
    (hreg : IsRegularRestricted U V K s Γ) :
    ((ℓ : ℤ) ≤ (#U : ℤ) + (#V : ℤ) - 2 * (K : ℤ) - 2 →
      (ℓ : ℝ) + (#V : ℝ) - 2 * (s : ℝ) ≤ (#(restrictedSumset Γ) : ℝ)) ∧
    ((#U : ℤ) + (#V : ℤ) - 2 * (K : ℤ) - 2 < (ℓ : ℤ) →
      (#U : ℝ) + (#V : ℝ) + (min #U #V : ℝ) / 2 - 4 * (s : ℝ) - 2 * (K : ℝ) - 2 ≤
        (#(restrictedSumset Γ) : ℝ)) := by
  have hℓ_pos : 1 ≤ ℓ := pos_of_gcd_one_subset_Icc hgcd h0U hU hV
  have : NeZero ℓ := ⟨by omega⟩
  let f := Int.castAddHom (ZMod ℓ)
  let Um := U.image f
  let Vm := V.image f
  let Γm := Γ.image (Prod.map f f)
  let S := restrictedSumset Γ
  have hregm : IsRegularRestricted Um Vm (2 * K) s Γm :=
    mod_gamma_isRegularRestricted h0U hℓU hU h0V hV (by omega) hreg
  have hU_pos : 1 ≤ #U := card_pos.mpr ⟨0, h0U⟩
  have hV_pos : 1 ≤ #V := card_pos.mpr ⟨0, h0V⟩
  have hUm_card : #U - 1 ≤ #Um := card_sub_one_le_card_image_zmod hU
  have hVm_card : #V - 1 ≤ #Vm := card_sub_one_le_card_image_zmod hV
  have h0Um : (0 : ZMod ℓ) ∈ Um := by simpa [Um, f] using mem_image_of_mem f h0U
  have h0Vm : (0 : ZMod ℓ) ∈ Vm := by simpa [Vm, f] using mem_image_of_mem f h0V
  have hUm_ne : Um.Nonempty := ⟨0, h0Um⟩
  have hVm_ne : Vm.Nonempty := ⟨0, h0Vm⟩
  have hmod : (#(restrictedSumset Γm) : ℤ) + (#V : ℤ) - 2 * (s : ℤ) ≤ (#S : ℤ) := by
    have hI_sub : (leftNbh Γ 0 ∩ leftNbh Γ (ℓ : ℤ)).image f ⊆ restrictedSumset Γm := by
      rw [restrictedSumset_image_hom]
      intro y hy
      obtain ⟨v, hvI, rfl⟩ := mem_image.mp hy
      exact mem_image_of_mem f
        (mem_restrictedSumset_iff.mpr ⟨(0, v), mem_leftNbh_iff.mp (mem_inter.mp hvI).1,
          zero_add v⟩)
    have hfilt_eq : S.filter (fun w ↦ f w ∈ restrictedSumset Γm) = S :=
      filter_true_of_mem fun w hw ↦ by
        rw [restrictedSumset_image_hom]
        exact mem_image_of_mem f hw
    have h := card_filter_preimage_ge_add_card_sub_two_s h0U hℓU hreg Subset.rfl hI_sub
    rwa [hfilt_eq] at h
  refine ⟨fun hcase1 ↦ ?_, fun hcase23 ↦ ?_⟩
  · -- Case 1: ℓ ≤ |U| + |V| - 2K - 2
    have hfull : restrictedSumset Γm = univ := by
      apply eq_univ_iff_forall.mpr
      intro xm
      let W := Vm.image (fun vm ↦ xm - vm)
      have hW_card : #W = #Vm :=
        card_image_of_injective Vm (Function.Involutive.injective fun vm ↦ by abel)
      have hunion_le : #(Um ∪ W) ≤ ℓ := (card_le_univ _).trans_eq (ZMod.card ℓ)
      have hie := card_union_add_card_inter Um W
      have hinter_ge : 2 * K ≤ #(Um ∩ W) := by omega
      have hinter_conv : #(Um ∩ W) ≤ Um.addConvolution Vm xm := by
        rw [← card_add_eq]
        refine card_le_card_of_injOn (fun um ↦ (um, xm - um)) ?_ fun a _ b _ h ↦ (Prod.mk.inj h).1
        intro um hum
        simp only [W, mem_coe, mem_inter, mem_image, mem_filter, mem_product] at hum ⊢
        obtain ⟨humU, vm, hvmV, rfl⟩ := hum
        have hv_eq : xm - (xm - vm) = vm := by abel
        exact ⟨⟨humU, by rwa [hv_eq]⟩, by abel⟩
      have hconv : 2 * K ≤ Um.addConvolution Vm xm := hinter_ge.trans hinter_conv
      have hxm_add : xm ∈ Um + Vm := addConvolution_pos.mp (lt_of_lt_of_le (by omega) hconv)
      exact (isRegularRestricted_iff.mp hregm).2.2.2 xm hxm_add hconv
    have hcard_Γm : #(restrictedSumset Γm) = ℓ := by rw [hfull, card_univ, ZMod.card]
    have h_int : (ℓ : ℤ) + (#V : ℤ) - 2 * (s : ℤ) ≤ (#S : ℤ) := by omega
    have h_real : ((ℓ : ℤ) + (#V : ℤ) - 2 * (s : ℤ) : ℝ) ≤ (#S : ℝ) := by exact_mod_cast h_int
    push_cast at h_real
    linarith
  · -- Cases 2 & 3: ℓ > |U| + |V| - 2K - 2
    let n := min #U #V
    suffices h_int : 2 * (#U : ℤ) + 2 * (#V : ℤ) + (n : ℤ) - 8 * (s : ℤ) - 4 * (K : ℤ) - 4 ≤
        2 * (#S : ℤ) by
      have hr : (2 * (#U : ℤ) + 2 * (#V : ℤ) + (n : ℤ) - 8 * (s : ℤ) - 4 * (K : ℤ) - 4 : ℝ) ≤
          (2 * (#S : ℤ) : ℝ) := by exact_mod_cast h_int
      have hn_cast : ((n : ℕ) : ℝ) = (min #U #V : ℝ) := by push_cast [n]; rfl
      push_cast at hr
      linarith
    have hnU : n ≤ #U := Nat.min_le_left #U #V
    have hnV : n ≤ #V := Nat.min_le_right #U #V
    by_cases hnem : restrictedSumset Γm ≠ Um + Vm
    · -- Case 2: restrictedSumset Γm ≠ Um + Vm
      rcases le_total #Um #Vm with hle | hle
      · have hrk := robust_kneser hle hregm hnem
        have hrk_int : 2 * (#Vm : ℤ) + (#Um : ℤ) - 4 * (K : ℤ) - 4 * (s : ℤ) ≤
            2 * (#(restrictedSumset Γm) : ℤ) := by
          push_cast at hrk
          have hr : 2 * (#Vm : ℝ) + (#Um : ℝ) - 4 * (K : ℝ) - 4 * (s : ℝ) ≤
              2 * (#(restrictedSumset Γm) : ℝ) := by linarith
          exact_mod_cast hr
        omega
      · have hne_sw : restrictedSumset (Γm.image Prod.swap) ≠ Vm + Um := by
          rwa [restrictedSumset_swap, add_comm]
        have hrk := robust_kneser hle (isRegularRestricted_swap hregm) hne_sw
        rw [restrictedSumset_swap] at hrk
        have hrk_int : 2 * (#Um : ℤ) + (#Vm : ℤ) - 4 * (K : ℤ) - 4 * (s : ℤ) ≤
            2 * (#(restrictedSumset Γm) : ℤ) := by
          push_cast at hrk
          have hr : 2 * (#Um : ℝ) + (#Vm : ℝ) - 4 * (K : ℝ) - 4 * (s : ℝ) ≤
              2 * (#(restrictedSumset Γm) : ℝ) := by linarith
          exact_mod_cast hr
        omega
    · -- Case 3: restrictedSumset Γm = Um + Vm
      push Not at hnem
      have hUm_le_UVm : #Um ≤ #(Um + Vm) :=
        card_le_card fun um hum ↦ mem_add.mpr ⟨um, hum, 0, h0Vm, add_zero um⟩
      by_cases hlarge : 2 * (#Um : ℤ) + (n : ℤ) - 1 ≤ 2 * (#(Um + Vm) : ℤ)
      · rw [hnem] at hmod; omega
      · push Not at hlarge
        by_cases hn_small : n ≤ 4 * K + 2
        · rw [hnem] at hmod; omega
        · push Not at hn_small
          have hUVm : (Um + Vm).Nonempty := hUm_ne.add hVm_ne
          let H_set := (Um + Vm).addStabilizer
          let H_sub := AddAction.stabilizer (ZMod ℓ) (Um + Vm)
          have h0H : (0 : ZMod ℓ) ∈ H_set := Finset.zero_mem_addStabilizer hUVm
          have hH_sub_UH : H_set ⊆ Um + H_set :=
            fun h hh ↦ mem_add.mpr ⟨0, h0Um, h, hh, zero_add h⟩
          have hH_sub_VH : H_set ⊆ Vm + H_set :=
            fun h hh ↦ mem_add.mpr ⟨0, h0Vm, h, hh, zero_add h⟩
          have hVm_sub_VH : Vm ⊆ Vm + H_set :=
            fun vm hvm ↦ mem_add.mpr ⟨vm, hvm, 0, h0H, add_zero vm⟩
          have hVH_sub_UVm : Vm + H_set ⊆ Um + Vm := by
            calc Vm + H_set
                ⊆ Um + Vm + H_set := by
                  intro x hx
                  obtain ⟨vm, hvm, h, hh, rfl⟩ := mem_add.mp hx
                  exact mem_add.mpr ⟨0 + vm, add_mem_add h0Um hvm, h, hh, by abel⟩
              _ = Um + Vm := Finset.add_addStabilizer_eq_self hUVm
          by_cases hH_univ : H_set = univ
          · have hUVm_univ : Um + Vm = univ :=
              eq_univ_iff_forall.mpr fun z ↦ hVH_sub_UVm (hH_sub_VH (hH_univ ▸ mem_univ z))
            have hc_univ : #(Um + Vm) = ℓ := by rw [hUVm_univ, card_univ, ZMod.card]
            rw [hnem, hc_univ] at hmod; omega
          · let R := (Um + Vm) \ (Vm + H_set)
            have hR_part : #R + #(Vm + H_set) = #(Um + Vm) :=
              card_sdiff_add_card_eq_card hVH_sub_UVm
            let C₁ := S.filter (fun c ↦ f c ∈ Vm)
            let C₂ := S.filter (fun c ↦ f c ∈ (Vm + H_set) \ Vm)
            let C₃ := S.filter (fun c ↦ f c ∈ R)
            have hC_disj12 : Disjoint C₁ C₂ :=
              disjoint_left.mpr fun c hc₁ hc₂ ↦
                (mem_sdiff.mp (mem_filter.mp hc₂).2).2 (mem_filter.mp hc₁).2
            have hC_disj12_3 : Disjoint (C₁ ∪ C₂) C₃ := by
              rw [disjoint_left]
              intro c hc12 hc3
              have hnotVH := (mem_sdiff.mp (mem_filter.mp hc3).2).2
              rcases mem_union.mp hc12 with hc1 | hc2
              · exact hnotVH (hVm_sub_VH (mem_filter.mp hc1).2)
              · exact hnotVH (mem_sdiff.mp (mem_filter.mp hc2).2).1
            have hC12_le : #C₁ + #C₂ ≤ #S := by
              rw [← card_union_of_disjoint hC_disj12]
              exact card_le_card (union_subset (filter_subset _ S) (filter_subset _ S))
            have hC123_le : #C₁ + #C₂ + #C₃ ≤ #S := by
              rw [← card_union_of_disjoint hC_disj12, ← card_union_of_disjoint hC_disj12_3]
              exact card_le_card (union_subset
                (union_subset (filter_subset _ S) (filter_subset _ S)) (filter_subset _ S))
            have hC₁_lb : (#Vm : ℤ) + (#V : ℤ) - 2 * (s : ℤ) ≤ (#C₁ : ℤ) := by
              have hΓ_sub := (isRegularRestricted_iff.mp hreg).1
              have hI_Vm : (leftNbh Γ 0 ∩ leftNbh Γ (ℓ : ℤ)).image f ⊆ Vm :=
                image_subset_image (inter_subset_left.trans
                  (leftNbh_subset_of_subset_product hΓ_sub 0))
              exact card_filter_preimage_ge_add_card_sub_two_s h0U hℓU hreg
                (hnem ▸ hVm_sub_VH.trans hVH_sub_UVm) hI_Vm
            have hC₂_lb : #(Vm + H_set) - #Vm ≤ #C₂ := by
              rw [← card_sdiff_of_subset hVm_sub_VH]
              have hsub_img : (Vm + H_set) \ Vm ⊆ C₂.image f := by
                intro y hy
                have hy_im : y ∈ S.image f := by
                  rw [← restrictedSumset_image_hom]
                  exact hnem ▸ hVH_sub_UVm (mem_sdiff.mp hy).1
                obtain ⟨c, hcS, rfl⟩ := mem_image.mp hy_im
                exact mem_image_of_mem f (mem_filter.mpr ⟨hcS, hy⟩)
              exact (card_le_card hsub_img).trans card_image_le
            by_cases hUH_eq : Um + H_set = H_set
            · have hVH_ne : Vm + H_set ≠ H_set := by
                intro hVH_eq
                apply hH_univ
                have hUV_in : ∀ x ∈ U ∪ V, x ∈ H_sub.comap f := by
                  intro x hx
                  change f x ∈ H_sub
                  rw [← Finset.mem_addStabilizer_iff_mem_stabilizer hUVm]
                  rcases mem_union.mp hx with hxU | hxV
                  · have : f x ∈ Um + H_set :=
                      mem_add.mpr ⟨f x, mem_image_of_mem f hxU, 0, h0H, add_zero _⟩
                    rwa [hUH_eq] at this
                  · have : f x ∈ Vm + H_set :=
                      mem_add.mpr ⟨f x, mem_image_of_mem f hxV, 0, h0H, add_zero _⟩
                    rwa [hVH_eq] at this
                have hcl : AddSubgroup.closure ((U ∪ V : Finset ℤ) : Set ℤ) ≤ H_sub.comap f :=
                  (AddSubgroup.closure_le (H_sub.comap f)).mpr fun x hx ↦ hUV_in x hx
                have hone_mem : (1 : ℤ) ∈ AddSubgroup.closure ((U ∪ V : Finset ℤ) : Set ℤ) := by
                  have hg := gcd_natAbs_mem_closure (U ∪ V)
                  rw [← intSetGcd_def, hgcd] at hg
                  simpa using hg
                have hone_H : (1 : ZMod ℓ) ∈ H_sub := by simpa [f] using hcl hone_mem
                apply eq_univ_iff_forall.mpr
                intro z
                have hz_H : z ∈ H_sub := by
                  have hz_nsmul := H_sub.nsmul_mem hone_H z.val
                  rwa [nsmul_one, ZMod.natCast_zmod_val] at hz_nsmul
                exact (Finset.mem_addStabilizer_iff_mem_stabilizer hUVm).mpr hz_H
              have hlt_VH : #H_set < #(Vm + H_set) :=
                card_lt_card ⟨hH_sub_VH, fun h ↦ hVH_ne (Subset.antisymm h hH_sub_VH)⟩
              have hUm_le_H : #Um ≤ #H_set := by
                rw [← hUH_eq]
                exact card_le_card fun um hum ↦ mem_add.mpr ⟨um, hum, 0, h0H, add_zero um⟩
              have h2H : 2 * #H_set ≤ #(Vm + H_set) := by
                classical
                let π := QuotientAddGroup.mk' H_sub
                let m_cos := #(Vm.image π)
                have hmk_zero : ∀ h ∈ H_set, π h = 0 := fun h hh ↦
                  (QuotientAddGroup.eq_zero_iff h).mpr
                    ((Finset.mem_addStabilizer_iff_mem_stabilizer hUVm).mp hh)
                have h_eq : Vm + H_set = (Vm.image π).biUnion
                    (fun q ↦ (Vm + H_set).filter fun x ↦ π x = q) := by
                  ext x
                  simp only [mem_biUnion, mem_filter, mem_image]
                  refine ⟨fun hx ↦ ?_, fun ⟨_, _, hx, _⟩ ↦ hx⟩
                  obtain ⟨vm, hvm, h, hh, rfl⟩ := mem_add.mp hx
                  exact ⟨π vm, ⟨vm, hvm, rfl⟩, hx, by rw [map_add, hmk_zero h hh, add_zero]⟩
                have hdiv : #(Vm + H_set) = m_cos * #H_set := by
                  conv_lhs => rw [h_eq]
                  rw [card_biUnion]
                  · have hfib : ∀ q ∈ Vm.image π,
                        #((Vm + H_set).filter fun x ↦ π x = q) = #H_set := by
                      intro q hq
                      obtain ⟨vm, hvm, rfl⟩ := mem_image.mp hq
                      have hsub : (Vm + H_set).filter (fun x ↦ π x = π vm) = vm +ᵥ H_set := by
                        ext x
                        simp only [mem_filter, mem_vadd_finset, vadd_eq_add]
                        constructor
                        · rintro ⟨_, hx⟩
                          have h0 : π (-vm + x) = 0 := by rw [map_add, map_neg, hx, neg_add_cancel]
                          exact ⟨-vm + x, (Finset.mem_addStabilizer_iff_mem_stabilizer hUVm).mpr
                            ((QuotientAddGroup.eq_zero_iff _).mp h0), add_neg_cancel_left vm x⟩
                        · rintro ⟨h, hh, rfl⟩
                          exact ⟨add_mem_add hvm hh, by rw [map_add, hmk_zero h hh, add_zero]⟩
                      rw [hsub, card_vadd_finset]
                    rw [sum_congr rfl hfib, sum_const, smul_eq_mul]
                  · intro q₁ _ q₂ _ hne_q
                    exact disjoint_left.mpr fun x hx₁ hx₂ ↦
                      hne_q ((mem_filter.mp hx₁).2.symm.trans (mem_filter.mp hx₂).2)
                exact hdiv ▸ two_mul_le_of_lt_mul (hdiv ▸ hlt_VH)
              have hC12_int : (#C₁ : ℤ) + (#C₂ : ℤ) ≤ (#S : ℤ) := by exact_mod_cast hC12_le
              have hC2_int : (#(Vm + H_set) : ℤ) - (#Vm : ℤ) ≤ (#C₂ : ℤ) := by
                have hsub_le : #Vm ≤ #(Vm + H_set) := card_le_card hVm_sub_VH
                omega
              have h2H_int : 2 * (#H_set : ℤ) ≤ (#(Vm + H_set) : ℤ) := by exact_mod_cast h2H
              have hUm_H_int : (#Um : ℤ) ≤ (#H_set : ℤ) := Nat.cast_le.mpr hUm_le_H
              have hUm_int : (#U : ℤ) - 1 ≤ (#Um : ℤ) := by omega
              have hn_le_U : (n : ℤ) ≤ (#U : ℤ) := Nat.cast_le.mpr hnU
              have hn_nonneg : (0 : ℤ) ≤ (n : ℤ) := Nat.cast_nonneg n
              have hs_nonneg : (0 : ℤ) ≤ (s : ℤ) := Nat.cast_nonneg s
              have hK_nonneg : (0 : ℤ) ≤ (K : ℤ) := Nat.cast_nonneg K
              linarith only [hC12_int, hC₁_lb, hC2_int, h2H_int, hUm_H_int, hUm_int, hn_le_U,
                hn_nonneg, hs_nonneg, hK_nonneg]
            · let D : ℤ := (#Um : ℤ) + (#Vm : ℤ) - (#(Um + Vm) : ℤ) - 2 * (s : ℤ) - 1
              have hD_def : D = (#Um : ℤ) + (#Vm : ℤ) - (#(Um + Vm) : ℤ) - 2 * (s : ℤ) - 1 := rfl
              by_cases hD : D < 0
              · rw [hnem] at hmod; omega
              · push Not at hD
                have hR_ne : R.Nonempty := by
                  by_contra hR_emp
                  rw [not_nonempty_iff_eq_empty, sdiff_eq_empty_iff_subset] at hR_emp
                  have hUV_eq : Um + Vm = Vm + H_set := Subset.antisymm hR_emp hVH_sub_UVm
                  have hk : #(Um + H_set) + #(Vm + H_set) ≤ #(Um + Vm) + #H_set :=
                    Finset.card_add_stabilizer_add_le hUm_ne hVm_ne
                  rw [hUV_eq] at hk
                  exact hUH_eq (eq_of_subset_of_card_le hH_sub_UH (by omega)).symm
                classical
                let π := QuotientAddGroup.mk' H_sub
                let Q := R.image π
                have hQ_pos : 1 ≤ #Q := (hR_ne.image π).card_pos
                have hR_inv : ∀ z ∈ R, ∀ w : ZMod ℓ, π w = π z → w ∈ R := by
                  intro z hz w hπ
                  obtain ⟨hz_UV, hz_notVH⟩ := mem_sdiff.mp hz
                  have hsub_zero : π (w - z) = 0 := by rw [map_sub, hπ, sub_self]
                  have hmem_H : w - z ∈ H_set :=
                    (Finset.mem_addStabilizer_iff_mem_stabilizer hUVm).mpr
                      ((QuotientAddGroup.eq_zero_iff _).mp hsub_zero)
                  have hw_UV : w ∈ Um + Vm := by
                    rw [← Finset.add_addStabilizer_eq_self hUVm]
                    exact mem_add.mpr ⟨z, hz_UV, w - z, hmem_H, add_sub_cancel z w⟩
                  refine mem_sdiff.mpr ⟨hw_UV, fun hw_VH ↦ hz_notVH ?_⟩
                  have hneg_H : -(w - z) ∈ H_set := Finset.neg_mem_addStabilizer hUVm hmem_H
                  have hz_mem : w + -(w - z) ∈ (Vm + H_set) + H_set := add_mem_add hw_VH hneg_H
                  rw [add_assoc, Finset.addStabilizer_add_self hUVm] at hz_mem
                  have h_eq : w + -(w - z) = z := by abel
                  exact h_eq ▸ hz_mem
                have hmem_Q : ∀ w : ZMod ℓ, w ∈ R ↔ π w ∈ Q := fun w ↦
                  ⟨mem_image_of_mem π, fun hq ↦ by
                    obtain ⟨z, hz, hπ⟩ := mem_image.mp hq
                    exact hR_inv z hz w hπ.symm⟩
                have hR_card : #R = #Q * #H_set := by
                  have hbi : R = Q.biUnion (fun q ↦ R.filter (fun w ↦ π w = q)) := by
                    ext w; simp only [mem_biUnion, mem_filter]
                    exact ⟨fun hw ↦ ⟨π w, (hmem_Q w).mp hw, hw, rfl⟩, fun ⟨_, _, hw, _⟩ ↦ hw⟩
                  conv_lhs => rw [hbi]
                  rw [card_biUnion]
                  · have hfib_card : ∀ q ∈ Q, #(R.filter (fun w ↦ π w = q)) = #H_set := by
                      intro q hq
                      obtain ⟨z, hz, rfl⟩ := mem_image.mp hq
                      have hfib_eq : R.filter (fun w ↦ π w = π z) = z +ᵥ H_set := by
                        ext w; simp only [mem_filter, mem_vadd_finset, vadd_eq_add]
                        constructor
                        · rintro ⟨_, hπ⟩
                          have h0 : π (-z + w) = 0 := by rw [map_add, map_neg, hπ, neg_add_cancel]
                          exact ⟨-z + w, (Finset.mem_addStabilizer_iff_mem_stabilizer hUVm).mpr
                            ((QuotientAddGroup.eq_zero_iff _).mp h0), add_neg_cancel_left z w⟩
                        · rintro ⟨h, hh, rfl⟩
                          have hh0 : π h = 0 := (QuotientAddGroup.eq_zero_iff h).mpr
                            ((Finset.mem_addStabilizer_iff_mem_stabilizer hUVm).mp hh)
                          have hπ : π (z + h) = π z := by rw [map_add, hh0, add_zero]
                          exact ⟨hR_inv z hz (z + h) hπ, hπ⟩
                      rw [hfib_eq, card_vadd_finset]
                    rw [sum_congr rfl hfib_card, sum_const, smul_eq_mul]
                  · intro q₁ _ q₂ _ hne_q
                    exact disjoint_left.mpr fun w hw₁ hw₂ ↦
                      hne_q ((mem_filter.mp hw₁).2.symm.trans (mem_filter.mp hw₂).2)
                have hC₃_sum : #C₃ = ∑ q ∈ Q, #(S.filter (fun c ↦ π (f c) = q)) := by
                  have hbi : C₃ = Q.biUnion (fun q ↦ S.filter (fun c ↦ π (f c) = q)) := by
                    ext c
                    simp only [C₃, mem_filter, mem_biUnion]
                    rw [hmem_Q (f c)]
                    exact ⟨fun ⟨hcS, hq⟩ ↦ ⟨π (f c), hq, hcS, rfl⟩,
                      fun ⟨_, hq, hcS, h_eq⟩ ↦ ⟨hcS, h_eq ▸ hq⟩⟩
                  rw [hbi, card_biUnion]
                  intro q₁ _ q₂ _ hne_q
                  exact disjoint_left.mpr fun c hc₁ hc₂ ↦
                    hne_q ((mem_filter.mp hc₁).2.symm.trans (mem_filter.mp hc₂).2)
                have hC₃_lb : (#Q : ℤ) * ((#H_set : ℤ) + D) ≤ (#C₃ : ℤ) := by
                  have hq_lb : ∀ q ∈ Q,
                      (#H_set : ℤ) + D ≤ (#(S.filter (fun c ↦ π (f c) = q)) : ℤ) := by
                    intro q hq
                    obtain ⟨z, hz, rfl⟩ := mem_image.mp hq
                    obtain ⟨um, hum, vm, hvm, rfl⟩ := mem_add.mp (mem_sdiff.mp hz).1
                    have hlb :
                        (#H_set : ℤ) + (#Um : ℤ) + (#Vm : ℤ) - (#(Um + Vm) : ℤ) -
                          2 * (s : ℤ) - 1 ≤
                          (#(S.filter (fun c ↦ π (f c) = π (um + vm))) : ℤ) :=
                      coset_preimage_card_lb hreg hUm_ne hVm_ne hum hvm
                    have hD_eq : (#H_set : ℤ) + D =
                        (#H_set : ℤ) + (#Um : ℤ) + (#Vm : ℤ) - (#(Um + Vm) : ℤ) -
                          2 * (s : ℤ) - 1 := by
                      rw [hD_def]; ring
                    exact hD_eq.trans_le hlb
                  calc (#Q : ℤ) * ((#H_set : ℤ) + D)
                      = ∑ _ ∈ Q, ((#H_set : ℤ) + D) := by rw [sum_const, nsmul_eq_mul]
                    _ ≤ ∑ q ∈ Q, (#(S.filter (fun c ↦ π (f c) = q)) : ℤ) := sum_le_sum hq_lb
                    _ = (#C₃ : ℤ) := by exact_mod_cast hC₃_sum.symm
                have hQD : (#Q : ℤ) * (#H_set : ℤ) + D ≤ (#Q : ℤ) * ((#H_set : ℤ) + D) :=
                  int_mul_add_ge (Nat.one_le_cast.mpr hQ_pos) hD
                have hR_card_int : (#R : ℤ) = (#Q : ℤ) * (#H_set : ℤ) := by exact_mod_cast hR_card
                have hR_part_int : (#R : ℤ) + (#(Vm + H_set) : ℤ) = (#(Um + Vm) : ℤ) := by
                  exact_mod_cast hR_part
                have hC2_int : (#(Vm + H_set) : ℤ) - (#Vm : ℤ) ≤ (#C₂ : ℤ) := by
                  have hsub_le : #Vm ≤ #(Vm + H_set) := card_le_card hVm_sub_VH
                  omega
                have hC123_int : (#C₁ : ℤ) + (#C₂ : ℤ) + (#C₃ : ℤ) ≤ (#S : ℤ) := by
                  exact_mod_cast hC123_le
                have hUm_int : (#U : ℤ) - 1 ≤ (#Um : ℤ) := by omega
                have hVm_int : (#V : ℤ) - 1 ≤ (#Vm : ℤ) := by omega
                have hn_le_V : (n : ℤ) ≤ (#V : ℤ) := Nat.cast_le.mpr hnV
                have hn_nonneg : (0 : ℤ) ≤ (n : ℤ) := Nat.cast_nonneg n
                have hK_int : (2 : ℤ) ≤ (K : ℤ) := Nat.cast_le.mpr hK
                linarith only [hD_def, hC₁_lb, hC2_int, hC₃_lb, hQD, hR_card_int, hR_part_int,
                  hC123_int, hUm_int, hVm_int, hn_le_V, hn_nonneg, hK_int]

/-- Integer modular restricted sumset bound: for finite subsets `U, V ⊆ ℤ` with
`intSetGcd (U ∪ V) = 1`, `intConvexHull U = [0, ℓ]`, `intConvexHull V = [0, ℓ']` (`ℓ' ≤ ℓ`),
`K ≥ 2`, and `(K, s)`-regular `Γ ⊆ U ×ˢ V`:
- if `ℓ ≤ |U| + |V| - 2K - 2`, then `|U +_Γ V| ≥ ℓ + |V| - 2s`;
- if `ℓ > |U| + |V| - 2K - 2`, then `|U +_Γ V| ≥ |U| + |V| + min(|U|, |V|)/2 - 4s - 2K - 2`. -/
theorem prop_almost1 {U V : Finset ℤ} {ℓ ℓ' : ℕ} (hℓ' : ℓ' ≤ ℓ)
    (hgcd : intSetGcd (U ∪ V) = 1)
    (hU : intConvexHull U = Icc 0 (ℓ : ℤ))
    (hV : intConvexHull V = Icc 0 (ℓ' : ℤ))
    {K s : ℕ} (hK : 2 ≤ K) {Γ : Finset (ℤ × ℤ)}
    (hreg : IsRegularRestricted U V K s Γ) :
    ((ℓ : ℤ) ≤ (#U : ℤ) + (#V : ℤ) - 2 * (K : ℤ) - 2 →
      (ℓ : ℝ) + (#V : ℝ) - 2 * (s : ℝ) ≤ (#(restrictedSumset Γ) : ℝ)) ∧
    ((#U : ℤ) + (#V : ℤ) - 2 * (K : ℤ) - 2 < (ℓ : ℤ) →
      (#U : ℝ) + (#V : ℝ) + (min #U #V : ℝ) / 2 - 4 * (s : ℝ) - 2 * (K : ℝ) - 2 ≤
        (#(restrictedSumset Γ) : ℝ)) := by
  obtain ⟨h0U, hℓU, hU_sub⟩ := (intConvexHull_eq_Icc_iff (Nat.cast_nonneg ℓ)).mp hU
  obtain ⟨h0V, _, hV_sub⟩ := (intConvexHull_eq_Icc_iff (Nat.cast_nonneg ℓ')).mp hV
  exact prop_almost1_endpoints hgcd h0U hℓU hU_sub h0V
    (hV_sub.trans (Icc_subset_Icc_right (Nat.cast_le.mpr hℓ'))) hK hreg

/-- Piecewise `if`-expression form of the integer modular restricted sumset bound. -/
theorem prop_almost1_ite {U V : Finset ℤ} {ℓ ℓ' : ℕ} (hℓ' : ℓ' ≤ ℓ)
    (hgcd : intSetGcd (U ∪ V) = 1)
    (hU : intConvexHull U = Icc 0 (ℓ : ℤ))
    (hV : intConvexHull V = Icc 0 (ℓ' : ℤ))
    {K s : ℕ} (hK : 2 ≤ K) {Γ : Finset (ℤ × ℤ)}
    (hreg : IsRegularRestricted U V K s Γ) :
    (if (ℓ : ℤ) ≤ (#U : ℤ) + (#V : ℤ) - 2 * (K : ℤ) - 2 then
      (ℓ : ℝ) + (#V : ℝ) - 2 * (s : ℝ)
    else
      (#U : ℝ) + (#V : ℝ) + (min #U #V : ℝ) / 2 - 4 * (s : ℝ) - 2 * (K : ℝ) - 2) ≤
      (#(restrictedSumset Γ) : ℝ) := by
  have h := prop_almost1 hℓ' hgcd hU hV hK hreg
  split_ifs with hcond
  · exact h.1 hcond
  · exact h.2 (lt_of_not_ge hcond)

private lemma isRegularRestricted_erase_zero {U V : Finset ℤ}
    (hconv0 : U.addConvolution V 0 = 1) :
    IsRegularRestricted U V 2 1 ((U ×ˢ V).erase (0, 0)) := by
  rw [isRegularRestricted_iff]
  refine ⟨erase_subset _ _, ?_, ?_, ?_⟩
  · intro u hu
    rw [leftDeg_def]
    have hsub : V.erase 0 ⊆ leftNbh ((U ×ˢ V).erase (0, 0)) u := by
      intro v hv
      rw [mem_leftNbh_iff, mem_erase]
      exact ⟨fun heq ↦ (mem_erase.mp hv).1 (Prod.mk.inj heq).2,
        mem_product.mpr ⟨hu, (mem_erase.mp hv).2⟩⟩
    have hcard := card_le_card hsub
    have hpred : #V - 1 ≤ #(V.erase 0) := by
      by_cases h0 : (0 : ℤ) ∈ V
      · rw [card_erase_of_mem h0]
      · rw [erase_eq_of_notMem h0]; omega
    omega
  · intro v hv
    rw [rightDeg_def]
    have hsub : U.erase 0 ⊆ rightNbh ((U ×ˢ V).erase (0, 0)) v := by
      intro u hu
      rw [mem_rightNbh_iff, mem_erase]
      exact ⟨fun heq ↦ (mem_erase.mp hu).1 (Prod.mk.inj heq).1,
        mem_product.mpr ⟨(mem_erase.mp hu).2, hv⟩⟩
    have hcard := card_le_card hsub
    have hpred : #U - 1 ≤ #(U.erase 0) := by
      by_cases h0 : (0 : ℤ) ∈ U
      · rw [card_erase_of_mem h0]
      · rw [erase_eq_of_notMem h0]; omega
    omega
  · intro c hc hconv
    rw [mem_restrictedSumset_iff]
    rcases mem_add.mp hc with ⟨u, hu, v, hv, rfl⟩
    by_cases h0 : (u, v) = (0, 0)
    · rcases Prod.mk.inj h0 with ⟨rfl, rfl⟩
      simp only [add_zero] at hconv
      omega
    · exact ⟨(u, v), mem_erase.mpr ⟨h0, mem_product.mpr ⟨hu, hv⟩⟩, rfl⟩

/-- Unconditional non-degenerate joint-hypothesis witness for `robust_kneser` (Theorem 3.6):
`U = {0, 1, 2, 3}`, `V = {0, 1, 2, 3, 4}`, `K = 2`, `s = 1`, and `Γ = (U ×ˢ V).erase (0, 0)`
satisfy `IsRegularRestricted U V K s Γ` and `restrictedSumset Γ ≠ U + V`. -/
theorem nonvacuity_robust_kneser :
    ∃ (U V : Finset ℤ) (K s : ℕ) (Γ : Finset (ℤ × ℤ)),
      2 ≤ #U ∧ #U ≤ #V ∧ 1 ≤ K ∧ 1 ≤ s ∧
        IsRegularRestricted U V K s Γ ∧ restrictedSumset Γ ≠ U + V := by
  let U : Finset ℤ := {0, 1, 2, 3}
  let V : Finset ℤ := {0, 1, 2, 3, 4}
  let Γ : Finset (ℤ × ℤ) := (U ×ˢ V).erase (0, 0)
  refine ⟨U, V, 2, 1, Γ, by decide, by decide, by decide, by decide, ?_, ?_⟩
  · refine isRegularRestricted_erase_zero ?_
    have hs := sum_addConvolution_eq_card_filter_rk U V {0}
    simp only [sum_singleton] at hs
    rw [hs]
    decide
  · intro heq
    have h0 : (0 : ℤ) ∈ U + V :=
      add_mem_add (by decide : (0 : ℤ) ∈ U) (by decide : (0 : ℤ) ∈ V)
    rw [← heq, mem_restrictedSumset_iff] at h0
    rcases h0 with ⟨⟨a, b⟩, hab, hsum⟩
    have hmem := mem_erase.mp hab
    have ha : a ∈ U := (mem_product.mp hmem.2).1
    have hb : b ∈ V := (mem_product.mp hmem.2).2
    fin_cases ha <;> fin_cases hb <;> simp_all

/-- Unconditional non-degenerate joint-hypothesis witness for the first branch
(`ℓ ≤ #U + #V - 2K - 2`) of `prop_almost1` and `prop_almost1_ite` (Proposition 3.7). -/
theorem nonvacuity_prop_almost1_branch1 :
    ∃ (U V : Finset ℤ) (ℓ ℓ' K s : ℕ) (Γ : Finset (ℤ × ℤ)),
      2 ≤ #U ∧ 2 ≤ #V ∧ ℓ' ≤ ℓ ∧ intSetGcd (U ∪ V) = 1 ∧
        intConvexHull U = Icc 0 (ℓ : ℤ) ∧ intConvexHull V = Icc 0 (ℓ' : ℤ) ∧
        2 ≤ K ∧ 1 ≤ s ∧ IsRegularRestricted U V K s Γ ∧
        (ℓ : ℤ) ≤ (#U : ℤ) + (#V : ℤ) - 2 * (K : ℤ) - 2 := by
  let U : Finset ℤ := {0, 1, 2, 3, 4}
  let Γ : Finset (ℤ × ℤ) := (U ×ˢ U).erase (0, 0)
  refine ⟨U, U, 4, 4, 2, 1, Γ, by decide, by decide, by decide, ?_, ?_, ?_,
    by decide, by decide, ?_, by decide⟩
  · rw [intSetGcd_def]
    decide
  · rw [intConvexHull_eq_Icc_iff (by decide)]
    decide
  · rw [intConvexHull_eq_Icc_iff (by decide)]
    decide
  · refine isRegularRestricted_erase_zero ?_
    have hs := sum_addConvolution_eq_card_filter_rk U U {0}
    simp only [sum_singleton] at hs
    rw [hs]
    decide

/-- Unconditional non-degenerate joint-hypothesis witness for the second branch
(`#U + #V - 2K - 2 < ℓ`) of `prop_almost1` and `prop_almost1_ite` (Proposition 3.7). -/
theorem nonvacuity_prop_almost1_branch2 :
    ∃ (U V : Finset ℤ) (ℓ ℓ' K s : ℕ) (Γ : Finset (ℤ × ℤ)),
      2 ≤ #U ∧ 2 ≤ #V ∧ ℓ' ≤ ℓ ∧ intSetGcd (U ∪ V) = 1 ∧
        intConvexHull U = Icc 0 (ℓ : ℤ) ∧ intConvexHull V = Icc 0 (ℓ' : ℤ) ∧
        2 ≤ K ∧ 1 ≤ s ∧ IsRegularRestricted U V K s Γ ∧
        (#U : ℤ) + (#V : ℤ) - 2 * (K : ℤ) - 2 < (ℓ : ℤ) := by
  let U : Finset ℤ := {0, 2, 10}
  let V : Finset ℤ := {0, 1, 5}
  let Γ : Finset (ℤ × ℤ) := (U ×ˢ V).erase (0, 0)
  refine ⟨U, V, 10, 5, 2, 1, Γ, by decide, by decide, by decide, ?_, ?_, ?_,
    by decide, by decide, ?_, by decide⟩
  · rw [intSetGcd_def]
    decide
  · rw [intConvexHull_eq_Icc_iff (by decide)]
    decide
  · rw [intConvexHull_eq_Icc_iff (by decide)]
    decide
  · refine isRegularRestricted_erase_zero ?_
    have hs := sum_addConvolution_eq_card_filter_rk U V {0}
    simp only [sum_singleton] at hs
    rw [hs]
    decide

end ModularProjection

end Papers.arxiv_2108_06253
