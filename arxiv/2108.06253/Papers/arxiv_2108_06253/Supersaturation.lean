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

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Papers.arxiv_2108_06253.Defs
import PaperLib.Combinatorics.Additive.PollardDenseConvolution
import Mathlib.Combinatorics.Additive.ETransform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pollard–Campos Representation Bounds and Sumset Supersaturation

This module formalizes the Pollard–Campos lower bound on truncated additive representation counts
and its sumset supersaturation corollary for sets of distinct sizes from Section 3 of Campos,
Coulson, Serra, and Wötzel (`arXiv:2108.06253`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2108.06253».pollard_campos_real`: real-threshold generalization of Campos's
  variant of the Hamidoune–Serra / Pollard inequality via Dyson's `e`-transform.
* `Papers.«arxiv-2108.06253».prop_thm3_2`: integer-threshold representation lower bound in terms
  of `alphaParam U V`.
* `Papers.«arxiv-2108.06253».cor_supersat`: sumset supersaturation lower bound `ε² |A₁| |A₂|` on
  pairs `(a₁, a₂) ∈ A₁ × A₂` with `a₁ + a₂ ∉ B` when `|A₁| + |A₂| ≥ (1 + 2ε)(|B| + β)`.

## Source correspondence

* `main.tex:304-311` — Proposition 3.1 (`\label{prop:thm3_2}`): `prop_thm3_2`,
  `pollard_campos_real`.
* `main.tex:316-345` — Corollary 3.2 (`\label{cor:supersat}`): `cor_supersat`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2108_06253

open Finset
open scoped Pointwise

section Helpers

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

private lemma sum_addConvolution_eq_card_filter (U V S : Finset G) :
    ∑ x ∈ S, U.addConvolution V x = #((U ×ˢ V).filter (fun p ↦ p.1 + p.2 ∈ S)) := by
  simp_rw [← card_add_eq]
  exact sum_card_fiberwise_eq_card_filter (U ×ˢ V) S (fun p ↦ p.1 + p.2)

private lemma sum_addConvolution_of_add_subset {U V S : Finset G} (h : U + V ⊆ S) :
    ∑ x ∈ S, U.addConvolution V x = #U * #V := by
  rw [sum_addConvolution_eq_card_filter, filter_true_of_mem, card_product]
  intro p hp
  rw [mem_product] at hp
  exact h (add_mem_add hp.1 hp.2)

private lemma sum_min_addConvolution_subset {U V S : Finset G} {t : ℝ} (ht : 0 ≤ t)
    (h : U + V ⊆ S) :
    ∑ x ∈ U + V, min (U.addConvolution V x : ℝ) t =
      ∑ x ∈ S, min (U.addConvolution V x : ℝ) t := by
  refine sum_subset h fun x _ hx ↦ ?_
  rw [addConvolution_eq_zero.mpr hx, Nat.cast_zero, min_eq_left ht]

private lemma addConvolution_vadd_right (U V : Finset G) (v₀ x : G) :
    U.addConvolution ((-v₀) +ᵥ V) (x - v₀) = U.addConvolution V x := by
  simp only [← card_add_eq]
  refine card_nbij' (fun p ↦ (p.1, p.2 + v₀)) (fun p ↦ (p.1, -v₀ + p.2)) ?_ ?_
    (fun p _ ↦ Prod.ext rfl (by dsimp; abel)) (fun p _ ↦ Prod.ext rfl (by dsimp; abel))
  · intro p hp
    simp only [mem_coe, mem_filter, mem_product, mem_vadd_finset, vadd_eq_add] at hp ⊢
    rcases hp with ⟨⟨hu, v, hv, hv_eq⟩, hsum⟩
    have hv' : p.2 + v₀ = v := by rw [← hv_eq]; abel
    exact ⟨⟨hu, hv' ▸ hv⟩, by rw [← add_assoc, hsum, sub_add_cancel]⟩
  · intro p hp
    simp only [mem_coe, mem_filter, mem_product, mem_vadd_finset, vadd_eq_add] at hp ⊢
    rcases hp with ⟨⟨hu, hv⟩, hsum⟩
    exact ⟨⟨hu, p.2, hv, rfl⟩, by rw [← hsum]; abel⟩

private lemma sum_min_addConvolution_vadd_right (U V : Finset G) (v₀ : G) (t : ℝ) :
    ∑ x ∈ U + ((-v₀) +ᵥ V), min (U.addConvolution ((-v₀) +ᵥ V) x : ℝ) t =
      ∑ y ∈ U + V, min (U.addConvolution V y : ℝ) t := by
  refine sum_nbij' (fun x ↦ x + v₀) (fun y ↦ y - v₀) ?_ ?_
    (fun x _ ↦ by abel) (fun y _ ↦ by abel) ?_
  · intro x hx
    simp only [mem_add, mem_vadd_finset, vadd_eq_add] at hx ⊢
    rcases hx with ⟨u, hu, _, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨u, hu, v, hv, by abel⟩
  · intro y hy
    simp only [mem_add, mem_vadd_finset, vadd_eq_add] at hy ⊢
    rcases hy with ⟨u, hu, v, hv, rfl⟩
    exact ⟨u, hu, -v₀ + v, ⟨v, hv, rfl⟩, by abel⟩
  · intro x _
    have hconv := addConvolution_vadd_right U V v₀ (x + v₀)
    have hsub : x + v₀ - v₀ = x := by abel
    rw [hsub] at hconv
    rw [hconv]

private lemma closure_vadd_eq_self_of_add_eq {U V : Finset G} (hUV : U + V = U)
    {h : G} (hh : h ∈ AddSubgroup.closure (V : Set G)) : h +ᵥ U = U := by
  induction hh using AddSubgroup.closure_induction with
  | mem v hv =>
    have hsub : v +ᵥ U ⊆ U := by
      intro x hx
      obtain ⟨u, hu, rfl⟩ := mem_vadd_finset.mp hx
      rw [vadd_eq_add, add_comm, ← hUV]
      exact add_mem_add hu hv
    exact eq_of_subset_of_card_le hsub (by rw [card_vadd_finset])
  | zero => exact zero_vadd G U
  | add x y _ _ ihx ihy => rw [add_vadd, ihy, ihx]
  | neg x _ ihx =>
    calc (-x) +ᵥ U = (-x) +ᵥ (x +ᵥ U) := by rw [ihx]
      _ = U := neg_vadd_vadd x U

private lemma pollard_campos_stabilizer_case {U V : Finset G} {t : ℝ}
    (ht_pos : 0 < t) (htV : t ≤ #V) (hVU : #V ≤ #U) (hUV : U + V = U) :
    t * ((#U : ℝ) + (#V : ℝ) - t - (alphaParam U V : ℝ)) ≤
      ∑ x ∈ U + V, min (U.addConvolution V x : ℝ) t := by
  have hU_pos : 0 < #U := by
    have : (0 : ℝ) < (#U : ℝ) := ht_pos.trans_le (htV.trans (Nat.cast_le.mpr hVU))
    exact_mod_cast this
  obtain ⟨u₀, hu₀⟩ := card_pos.mp hU_pos
  let H := AddSubgroup.closure (V : Set G)
  have hmap : Set.MapsTo (fun h : G ↦ h + u₀) (H : Set G) (U : Set G) := by
    intro h hh
    have hstab := closure_vadd_eq_self_of_add_eq hUV hh
    have hmem : h +ᵥ u₀ ∈ h +ᵥ U := vadd_mem_vadd_finset hu₀
    rw [hstab, vadd_eq_add] at hmem
    exact hmem
  have hinj : Function.Injective (fun h : G ↦ h + u₀) := add_left_injective u₀
  have hfin : (H : Set G).Finite :=
    (U.finite_toSet.subset hmap.image_subset).of_finite_image hinj.injOn
  have hncard : (H : Set G).ncard ≤ #U + #V - #V := by
    rw [Nat.add_sub_cancel, ← Set.ncard_coe_finset U,
      ← Set.ncard_image_of_injective (H : Set G) hinj]
    exact Set.ncard_le_ncard hmap.image_subset U.finite_toSet
  have halpha : #V ≤ alphaParam U V := le_alphaParam le_rfl hfin hncard
  have hconv : ∀ x ∈ U, #V ≤ U.addConvolution V x := by
    intro x hx
    rw [← card_add_eq]
    have hsub : V.image (fun v ↦ (x - v, v)) ⊆ (U ×ˢ V).filter (fun p ↦ p.1 + p.2 = x) := by
      intro p hp
      obtain ⟨v, hv, rfl⟩ := mem_image.mp hp
      rw [mem_filter, mem_product]
      have hnv : -v ∈ H := neg_mem (AddSubgroup.subset_closure hv)
      have hstab := closure_vadd_eq_self_of_add_eq hUV hnv
      have hmem : (-v) +ᵥ x ∈ (-v) +ᵥ U := vadd_mem_vadd_finset hx
      rw [hstab, vadd_eq_add] at hmem
      have hxv : x - v = -v + x := by abel
      exact ⟨⟨hxv ▸ hmem, hv⟩, sub_add_cancel x v⟩
    calc #V = #(V.image (fun v ↦ (x - v, v))) :=
          (card_image_of_injective V fun a b h ↦ (Prod.mk.inj h).2).symm
      _ ≤ _ := card_le_card hsub
  have hsum : ∑ x ∈ U + V, min (U.addConvolution V x : ℝ) t = (#U : ℝ) * t := by
    rw [hUV]
    have hpt : ∀ x ∈ U, min (U.addConvolution V x : ℝ) t = t := fun x hx ↦
      min_eq_right (htV.trans (Nat.cast_le.mpr (hconv x hx)))
    rw [sum_congr rfl hpt, sum_const, nsmul_eq_mul]
  rw [hsum]
  have halpha_r : (#V : ℝ) ≤ (alphaParam U V : ℝ) := Nat.cast_le.mpr halpha
  nlinarith

end Helpers

/-- Real-threshold generalization of Campos's representation lower bound: for finite subsets
`U, V` of an additive commutative group `G` with `#V ≤ #U` and a real threshold `0 < t ≤ #V`,
`∑ x ∈ U + V, min (r_{U,V}(x), t) ≥ t * (|U| + |V| - t - α(U, V))`. -/
theorem pollard_campos_real {G : Type*} [AddCommGroup G] [DecidableEq G]
    (U V : Finset G) {t : ℝ} (ht_pos : 0 < t) (htV : t ≤ #V) (hVU : #V ≤ #U) :
    t * ((#U : ℝ) + (#V : ℝ) - t - (alphaParam U V : ℝ)) ≤
      ∑ x ∈ U + V, min (U.addConvolution V x : ℝ) t := by
  have hmain : ∀ n : ℕ, ∀ (U V : Finset G) (t : ℝ),
      #V = n → 0 < t → t ≤ #V → #V ≤ #U →
      t * ((#U : ℝ) + (#V : ℝ) - t - (alphaParam U V : ℝ)) ≤
        ∑ x ∈ U + V, min (U.addConvolution V x : ℝ) t := by
    intro n
    refine Nat.strong_induction_on n fun n ih U₀ V_orig t hVn ht_pos htV hVU ↦ ?_
    have hV_pos : 0 < #V_orig := by
      have : (0 : ℝ) < (#V_orig : ℝ) := ht_pos.trans_le htV
      exact_mod_cast this
    obtain ⟨v₀, hv₀⟩ := card_pos.mp hV_pos
    let V := (-v₀) +ᵥ V_orig
    have hV_card : #V = #V_orig := card_vadd_finset (-v₀) V_orig
    have h0V : (0 : G) ∈ V := by
      have hm : (-v₀) +ᵥ v₀ ∈ (-v₀) +ᵥ V_orig := vadd_mem_vadd_finset hv₀
      rwa [vadd_eq_add, neg_add_cancel] at hm
    have halpha_eq : alphaParam U₀ V = alphaParam U₀ V_orig :=
      le_antisymm (alphaParam_mono_cards (by omega) (by omega))
        (alphaParam_mono_cards (by omega) (by omega))
    rw [← sum_min_addConvolution_vadd_right U₀ V_orig v₀ t, ← hV_card, ← halpha_eq]
    rw [← hV_card] at hVn htV hVU
    by_cases hstab : U₀ + V = U₀
    · exact pollard_campos_stabilizer_case ht_pos htV hVU hstab
    · have hU_sub : U₀ ⊆ U₀ + V := fun u hu ↦ mem_add.mpr ⟨u, hu, 0, h0V, add_zero u⟩
      have hnot_sub : ¬ (U₀ + V ⊆ U₀) := fun h ↦ hstab (Subset.antisymm h hU_sub)
      obtain ⟨x, hx_add, hx_notU⟩ := not_subset.mp hnot_sub
      obtain ⟨u₀, hu₀, v₁, hv₁, rfl⟩ := mem_add.mp hx_add
      let U' := (addDysonETransform u₀ (U₀, V)).1
      let V' := (addDysonETransform u₀ (U₀, V)).2
      let r' := #V'
      have h0V' : (0 : G) ∈ V' := by
        simp only [V', addDysonETransform_snd, mem_inter, mem_vadd_finset, vadd_eq_add]
        exact ⟨h0V, u₀, hu₀, neg_add_cancel u₀⟩
      have hv₁_not : v₁ ∉ V' := by
        simp only [V', addDysonETransform_snd, mem_inter, mem_vadd_finset, vadd_eq_add]
        rintro ⟨_, u', hu', hu'_eq⟩
        have hsum_eq : u₀ + v₁ = u' := by rw [← hu'_eq]; abel
        exact hx_notU (hsum_eq ▸ hu')
      have hr'_lt : r' < #V := card_lt_card ⟨inter_subset_left, fun h ↦ hv₁_not (h hv₁)⟩
      have hr'_pos : 1 ≤ r' := card_pos.mpr ⟨0, h0V'⟩
      have hcard_sum : #U' + r' = #U₀ + #V := addDysonETransform.card u₀ (U₀, V)
      have hU_le_U' : #U₀ ≤ #U' := card_le_card subset_union_left
      have hUV'_sub : U' + V' ⊆ U₀ + V := addDysonETransform.subset u₀ (U₀, V)
      by_cases htr' : t ≤ (r' : ℝ)
      · have hih := ih r' (hVn ▸ hr'_lt) U' V' t rfl ht_pos htr' (by omega)
        have halpha' : (alphaParam U' V' : ℝ) ≤ (alphaParam U₀ V : ℝ) :=
          Nat.cast_le.mpr (alphaParam_mono_cards hr'_lt.le (by omega))
        have hcard_r : (#U' : ℝ) + (r' : ℝ) = (#U₀ : ℝ) + (#V : ℝ) := by exact_mod_cast hcard_sum
        calc t * ((#U₀ : ℝ) + (#V : ℝ) - t - (alphaParam U₀ V : ℝ))
            ≤ t * ((#U' : ℝ) + (r' : ℝ) - t - (alphaParam U' V' : ℝ)) := by nlinarith
          _ ≤ ∑ x ∈ U' + V', min (U'.addConvolution V' x : ℝ) t := hih
          _ = ∑ x ∈ U₀ + V, min (U'.addConvolution V' x : ℝ) t :=
              sum_min_addConvolution_subset ht_pos.le hUV'_sub
          _ ≤ ∑ x ∈ U₀ + V, min (U₀.addConvolution V x : ℝ) t :=
              sum_le_sum fun x _ ↦ min_le_min_right t
                (Nat.cast_le.mpr (addConvolution_dysonETransform_le U₀ V u₀ x))
      · push Not at htr'
        let U₁ := U₀ \ (u₀ +ᵥ V)
        let V₁ := V \ ((-u₀) +ᵥ U₀)
        have hU₀_inter : #(U₀ ∩ (u₀ +ᵥ V)) = r' := by
          have heq : U₀ ∩ (u₀ +ᵥ V) = u₀ +ᵥ V' := by
            ext y
            simp only [V', addDysonETransform_snd, mem_inter, mem_vadd_finset, vadd_eq_add]
            constructor
            · rintro ⟨hy, v, hv, rfl⟩
              exact ⟨v, ⟨hv, u₀ + v, hy, by abel⟩, rfl⟩
            · rintro ⟨v, ⟨hv, u', hu', hv_eq⟩, rfl⟩
              have h_eq : u₀ + v = u' := by rw [← hv_eq]; abel
              exact ⟨h_eq ▸ hu', v, hv, rfl⟩
          rw [heq, card_vadd_finset]
        have hU₁_card : #U₁ + r' = #U₀ := by
          rw [← hU₀_inter, add_comm]
          exact card_inter_add_card_sdiff U₀ (u₀ +ᵥ V)
        have hV₁_card : #V₁ + r' = #V := by
          rw [show r' = #(V ∩ ((-u₀) +ᵥ U₀)) from rfl, add_comm]
          exact card_inter_add_card_sdiff V ((-u₀) +ᵥ U₀)
        have hV₁_lt : #V₁ < #V := by omega
        have hsub_pos : 0 < t - (r' : ℝ) := sub_pos.mpr htr'
        have hsub_le : t - (r' : ℝ) ≤ (#V₁ : ℝ) := by
          have hVr : (#V₁ : ℝ) + (r' : ℝ) = (#V : ℝ) := by exact_mod_cast hV₁_card
          linarith
        have hih := ih #V₁ (hVn ▸ hV₁_lt) U₁ V₁ (t - (r' : ℝ)) rfl hsub_pos hsub_le (by omega)
        have hUV₁_sub : U₁ + V₁ ⊆ U₀ + V := add_subset_add sdiff_subset sdiff_subset
        have halpha₁ : (alphaParam U₁ V₁ : ℝ) ≤ (alphaParam U₀ V : ℝ) :=
          Nat.cast_le.mpr (alphaParam_mono_cards (by omega) (by omega))
        have hsum_U' : ∑ x ∈ U₀ + V, (U'.addConvolution V' x : ℝ) = (#U' : ℝ) * (r' : ℝ) := by
          have h1 := sum_addConvolution_of_add_subset hUV'_sub
          exact_mod_cast h1
        have hpt : ∀ x ∈ U₀ + V,
            (U'.addConvolution V' x : ℝ) + min (U₁.addConvolution V₁ x : ℝ) (t - (r' : ℝ)) ≤
              min (U₀.addConvolution V x : ℝ) t := by
          intro x _
          have hdecomp := addConvolution_dysonETransform_add U₀ V u₀ x
          have hle_r' : (U'.addConvolution V' x : ℝ) ≤ (r' : ℝ) :=
            Nat.cast_le.mpr addConvolution_le_card_right
          have hdecomp_r : (U₀.addConvolution V x : ℝ) =
              (U'.addConvolution V' x : ℝ) + (U₁.addConvolution V₁ x : ℝ) := by
            exact_mod_cast hdecomp
          rw [hdecomp_r]
          refine le_min ?_ ?_
          · linarith [min_le_left (U₁.addConvolution V₁ x : ℝ) (t - (r' : ℝ))]
          · linarith [min_le_right (U₁.addConvolution V₁ x : ℝ) (t - (r' : ℝ))]
        have hcard_r : (#U' : ℝ) = (#U₀ : ℝ) + (#V : ℝ) - (r' : ℝ) := by
          have : (#U' : ℝ) + (r' : ℝ) = (#U₀ : ℝ) + (#V : ℝ) := by exact_mod_cast hcard_sum
          linarith
        have hU₁_r : (#U₁ : ℝ) = (#U₀ : ℝ) - (r' : ℝ) := by
          have : (#U₁ : ℝ) + (r' : ℝ) = (#U₀ : ℝ) := by exact_mod_cast hU₁_card
          linarith
        have hV₁_r : (#V₁ : ℝ) = (#V : ℝ) - (r' : ℝ) := by
          have : (#V₁ : ℝ) + (r' : ℝ) = (#V : ℝ) := by exact_mod_cast hV₁_card
          linarith
        have hr'_nn : (0 : ℝ) ≤ (r' : ℝ) := Nat.cast_nonneg r'
        have halpha_nn : (0 : ℝ) ≤ (alphaParam U₁ V₁ : ℝ) := Nat.cast_nonneg _
        have halg : t * ((#U₀ : ℝ) + (#V : ℝ) - t - (alphaParam U₀ V : ℝ)) ≤
            (#U' : ℝ) * (r' : ℝ) +
              (t - (r' : ℝ)) *
                ((#U₁ : ℝ) + (#V₁ : ℝ) - (t - (r' : ℝ)) - (alphaParam U₁ V₁ : ℝ)) := by
          have hid : (#U' : ℝ) * (r' : ℝ) +
              (t - (r' : ℝ)) * ((#U₁ : ℝ) + (#V₁ : ℝ) - (t - (r' : ℝ))) =
              t * ((#U₀ : ℝ) + (#V : ℝ) - t) := by
            rw [hcard_r, hU₁_r, hV₁_r]
            ring
          nlinarith
        calc t * ((#U₀ : ℝ) + (#V : ℝ) - t - (alphaParam U₀ V : ℝ))
            ≤ (#U' : ℝ) * (r' : ℝ) +
                (t - (r' : ℝ)) *
                  ((#U₁ : ℝ) + (#V₁ : ℝ) - (t - (r' : ℝ)) - (alphaParam U₁ V₁ : ℝ)) := halg
          _ ≤ (∑ x ∈ U₀ + V, (U'.addConvolution V' x : ℝ)) +
                ∑ x ∈ U₁ + V₁, min (U₁.addConvolution V₁ x : ℝ) (t - (r' : ℝ)) := by
              rw [hsum_U']
              linarith
          _ = (∑ x ∈ U₀ + V, (U'.addConvolution V' x : ℝ)) +
                ∑ x ∈ U₀ + V, min (U₁.addConvolution V₁ x : ℝ) (t - (r' : ℝ)) := by
              rw [sum_min_addConvolution_subset hsub_pos.le hUV₁_sub]
          _ = ∑ x ∈ U₀ + V, ((U'.addConvolution V' x : ℝ) +
                min (U₁.addConvolution V₁ x : ℝ) (t - (r' : ℝ))) := by
              rw [← sum_add_distrib]
          _ ≤ ∑ x ∈ U₀ + V, min (U₀.addConvolution V x : ℝ) t := sum_le_sum hpt
  exact hmain #V U V t rfl ht_pos htV hVU

/-- Campos's variant of the Hamidoune–Serra / Pollard representation bound: for finite subsets
`U, V` of an additive commutative group `G` and a positive integer `t` with `t ≤ #V ≤ #U`,
`∑ x ∈ U + V, min (r_{U,V}(x), t) ≥ t * (|U| + |V| - t - α(U, V))`. -/
theorem prop_thm3_2 {G : Type*} [AddCommGroup G] [DecidableEq G]
    (U V : Finset G) {t : ℕ} (ht_pos : 1 ≤ t) (htV : t ≤ #V) (hVU : #V ≤ #U) :
    (t : ℤ) * ((#U : ℤ) + (#V : ℤ) - (t : ℤ) - (alphaParam U V : ℤ)) ≤
      ∑ x ∈ U + V, min (U.addConvolution V x : ℤ) (t : ℤ) := by
  have ht_r : (0 : ℝ) < (t : ℝ) := by positivity
  have hreal := pollard_campos_real U V ht_r (Nat.cast_le.mpr htV) hVU
  have hsum_cast : (∑ x ∈ U + V, min (U.addConvolution V x : ℝ) (t : ℝ)) =
      ((∑ x ∈ U + V, min (U.addConvolution V x : ℤ) (t : ℤ) : ℤ) : ℝ) := by
    push_cast
    rfl
  rw [hsum_cast] at hreal
  exact_mod_cast hreal

private lemma alphaParam_le_max_beta {G : Type*} [AddCommGroup G]
    (A₁ A₂ B : Finset G) (hA₂ : A₂.Nonempty) (ε : ℝ) :
    (alphaParam A₂ A₁ : ℝ) ≤
      max (maxBoundedSubgroupCard G ((1 + 4 * ε) * (#B : ℝ)) : ℝ)
        ((#A₁ : ℝ) + (#A₂ : ℝ) - (1 + 4 * ε) * (#B : ℝ)) := by
  have hpos : 1 ≤ #A₂ + #A₁ := by
    have := hA₂.card_pos
    omega
  obtain ⟨V', hV'_eq, hV'_le, hfin, hncard⟩ := exists_mem_alphaParam_of_pos hpos
  let H := AddSubgroup.closure (V' : Set G)
  by_cases hH_le : ((H : Set G).ncard : ℝ) ≤ (1 + 4 * ε) * (#B : ℝ)
  · have hV'_H : #V' ≤ (H : Set G).ncard := by
      rw [← Set.ncard_coe_finset V']
      exact Set.ncard_le_ncard AddSubgroup.subset_closure hfin
    have hbeta : (H : Set G).ncard ≤ maxBoundedSubgroupCard G ((1 + 4 * ε) * (#B : ℝ)) :=
      le_maxBoundedSubgroupCard H hfin hH_le
    have hle : (alphaParam A₂ A₁ : ℝ) ≤
        (maxBoundedSubgroupCard G ((1 + 4 * ε) * (#B : ℝ)) : ℝ) := by
      rw [← hV'_eq]
      exact Nat.cast_le.mpr (hV'_H.trans hbeta)
    exact hle.trans (le_max_left _ _)
  · push Not at hH_le
    have hnat : #V' + (H : Set G).ncard ≤ #A₂ + #A₁ := by
      change #V' + (AddSubgroup.closure (V' : Set G) : Set G).ncard ≤ #A₂ + #A₁
      omega
    have hreal : (#V' : ℝ) + ((H : Set G).ncard : ℝ) ≤ (#A₂ : ℝ) + (#A₁ : ℝ) := by
      exact_mod_cast hnat
    have hle : (alphaParam A₂ A₁ : ℝ) ≤
        (#A₁ : ℝ) + (#A₂ : ℝ) - (1 + 4 * ε) * (#B : ℝ) := by
      rw [← hV'_eq]
      linarith
    exact hle.trans (le_max_right _ _)

private lemma cor_supersat_le {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A₁ A₂ B : Finset G} (hA₁ : A₁.Nonempty) (hA₂ : A₂.Nonempty) (hB : B.Nonempty)
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2)
    (hsum : (1 + 2 * ε) * ((#B : ℝ) + (maxBoundedSubgroupCard G ((1 + 4 * ε) * (#B : ℝ)) : ℝ)) ≤
      (#A₁ : ℝ) + (#A₂ : ℝ))
    (hle : #A₁ ≤ #A₂) :
    ε ^ 2 * (#A₁ : ℝ) * (#A₂ : ℝ) ≤
      (#((A₁ ×ˢ A₂).filter (fun p ↦ p.1 + p.2 ∉ B)) : ℝ) := by
  let S_bad := (A₁ ×ˢ A₂).filter (fun p ↦ p.1 + p.2 ∉ B)
  let S_good := (A₁ ×ˢ A₂).filter (fun p ↦ p.1 + p.2 ∈ B)
  have hpart : #S_good + #S_bad = #A₁ * #A₂ := by
    rw [← card_product]
    exact card_filter_add_card_filter_not (fun p : G × G ↦ p.1 + p.2 ∈ B)
  have hA₁_pos : (0 : ℝ) < (#A₁ : ℝ) := Nat.cast_pos.mpr hA₁.card_pos
  have hA₂_pos : (0 : ℝ) < (#A₂ : ℝ) := Nat.cast_pos.mpr hA₂.card_pos
  have hB_one : (1 : ℝ) ≤ (#B : ℝ) := Nat.one_le_cast.mpr hB.card_pos
  have h12ε : 0 < 1 - 2 * ε := by linarith
  have hle_r : (#A₁ : ℝ) ≤ (#A₂ : ℝ) := Nat.cast_le.mpr hle
  by_cases hB_small : (#B : ℝ) ≤ (1 - ε ^ 2) * (#A₂ : ℝ)
  · have hgood_le : #S_good ≤ #B * #A₁ := by
      rw [← sum_addConvolution_eq_card_filter A₁ A₂ B]
      calc ∑ b ∈ B, A₁.addConvolution A₂ b
          ≤ ∑ _ ∈ B, #A₁ := sum_le_sum fun _ _ ↦ addConvolution_le_card_left
        _ = #B * #A₁ := by rw [sum_const, smul_eq_mul]
    have hgood_r : (#S_good : ℝ) ≤ (#B : ℝ) * (#A₁ : ℝ) := by exact_mod_cast hgood_le
    have hpart_r : (#S_good : ℝ) + (#S_bad : ℝ) = (#A₁ : ℝ) * (#A₂ : ℝ) := by
      exact_mod_cast hpart
    nlinarith
  · push Not at hB_small
    let β := maxBoundedSubgroupCard G ((1 + 4 * ε) * (#B : ℝ))
    have hβ_one : (1 : ℝ) ≤ (β : ℝ) :=
      Nat.one_le_cast.mpr (one_le_maxBoundedSubgroupCard G (by nlinarith))
    have ht_le_A₁ : ε * (#A₂ : ℝ) ≤ (#A₁ : ℝ) := by
      have h1 : (1 + 2 * ε) * ((1 - ε ^ 2) * (#A₂ : ℝ)) < (#A₁ : ℝ) + (#A₂ : ℝ) := by
        calc (1 + 2 * ε) * ((1 - ε ^ 2) * (#A₂ : ℝ))
            < (1 + 2 * ε) * (#B : ℝ) := by nlinarith
          _ ≤ (1 + 2 * ε) * ((#B : ℝ) + (β : ℝ)) := by nlinarith
          _ ≤ (#A₁ : ℝ) + (#A₂ : ℝ) := hsum
      have hpoly : 0 < ε * (1 - 2 * ε) * (1 + ε) * (#A₂ : ℝ) := by positivity
      have hid : (1 + 2 * ε) * ((1 - ε ^ 2) * (#A₂ : ℝ)) - (1 + ε) * (#A₂ : ℝ) =
          ε * (1 - 2 * ε) * (1 + ε) * (#A₂ : ℝ) := by ring
      linarith
    let t := ε * (#A₂ : ℝ)
    have ht_pos : 0 < t := by positivity
    have hpc := pollard_campos_real A₂ A₁ ht_pos ht_le_A₁ hle
    have hsplit_sum :
        ∑ x ∈ A₂ + A₁, min (A₂.addConvolution A₁ x : ℝ) t =
          (∑ x ∈ (A₂ + A₁) \ B, min (A₂.addConvolution A₁ x : ℝ) t) +
            ∑ x ∈ (A₂ + A₁) ∩ B, min (A₂.addConvolution A₁ x : ℝ) t := by
      conv_lhs => rw [← sdiff_union_inter (A₂ + A₁) B]
      rw [sum_union (disjoint_sdiff_inter (A₂ + A₁) B)]
    have hcap_B : ∑ x ∈ (A₂ + A₁) ∩ B, min (A₂.addConvolution A₁ x : ℝ) t ≤ (#B : ℝ) * t := by
      calc ∑ x ∈ (A₂ + A₁) ∩ B, min (A₂.addConvolution A₁ x : ℝ) t
          ≤ ∑ _ ∈ (A₂ + A₁) ∩ B, t := sum_le_sum fun _ _ ↦ min_le_right _ _
        _ = (#((A₂ + A₁) ∩ B) : ℝ) * t := by rw [sum_const, nsmul_eq_mul]
        _ ≤ (#B : ℝ) * t :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card inter_subset_right)) ht_pos.le
    have hsdiff_bad : ∑ x ∈ (A₂ + A₁) \ B, (A₂.addConvolution A₁ x : ℝ) = (#S_bad : ℝ) := by
      have hnat : ∑ x ∈ (A₂ + A₁) \ B, A₂.addConvolution A₁ x = #S_bad := by
        rw [sum_addConvolution_eq_card_filter]
        refine card_nbij' Prod.swap Prod.swap ?_ ?_ (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
        · intro p hp
          simp only [S_bad, mem_coe, mem_filter, mem_product, mem_sdiff] at hp ⊢
          exact ⟨⟨hp.1.2, hp.1.1⟩, by rw [add_comm]; exact hp.2.2⟩
        · intro p hp
          simp only [S_bad, mem_coe, mem_filter, mem_product, mem_sdiff] at hp ⊢
          exact ⟨⟨hp.1.2, hp.1.1⟩, add_mem_add hp.1.2 hp.1.1, by rw [add_comm]; exact hp.2⟩
      exact_mod_cast hnat
    have hsdiff_le : ∑ x ∈ (A₂ + A₁) \ B, min (A₂.addConvolution A₁ x : ℝ) t ≤ (#S_bad : ℝ) := by
      rw [← hsdiff_bad]
      exact sum_le_sum fun _ _ ↦ min_le_left _ _
    have hlb : t * ((#A₁ : ℝ) + (1 - ε) * (#A₂ : ℝ) - (#B : ℝ) - (alphaParam A₂ A₁ : ℝ)) ≤
        (#S_bad : ℝ) := by
      have ht_def : t = ε * (#A₂ : ℝ) := rfl
      nlinarith [hpc, hsplit_sum, hcap_B, hsdiff_le]
    have halpha := alphaParam_le_max_beta A₁ A₂ B hA₂ ε
    have hfactor : ε * (#A₁ : ℝ) ≤
        (#A₁ : ℝ) + (1 - ε) * (#A₂ : ℝ) - (#B : ℝ) - (alphaParam A₂ A₁ : ℝ) := by
      rcases max_cases (β : ℝ) ((#A₁ : ℝ) + (#A₂ : ℝ) - (1 + 4 * ε) * (#B : ℝ)) with
          ⟨hmax, _⟩ | ⟨hmax, _⟩
      · rw [hmax] at halpha
        have hprod : (#B : ℝ) + (β : ℝ) < (1 - ε) * ((#A₁ : ℝ) + (#A₂ : ℝ)) := by
          have h1 : 0 < ε * (1 - 2 * ε) * ((#A₁ : ℝ) + (#A₂ : ℝ)) := by positivity
          have h2 : (1 + 2 * ε) * ((1 - ε) * ((#A₁ : ℝ) + (#A₂ : ℝ))) -
              ((#A₁ : ℝ) + (#A₂ : ℝ)) = ε * (1 - 2 * ε) * ((#A₁ : ℝ) + (#A₂ : ℝ)) := by ring
          have hpos_den : 0 < 1 + 2 * ε := by linarith
          nlinarith
        linarith
      · rw [hmax] at halpha
        have h4B : 3 * (#A₂ : ℝ) < 4 * (#B : ℝ) := by
          have hsq : 3 / 4 < 1 - ε ^ 2 := by nlinarith
          nlinarith [hB_small, hsq, hA₂_pos]
        have h4εB : ε * (3 * (#A₂ : ℝ)) < ε * (4 * (#B : ℝ)) :=
          mul_lt_mul_of_pos_left h4B hε₀
        have hεle : ε * (#A₁ : ℝ) ≤ ε * (#A₂ : ℝ) := mul_le_mul_of_nonneg_left hle_r hε₀.le
        linarith [halpha, h4εB, hεle]
    calc ε ^ 2 * (#A₁ : ℝ) * (#A₂ : ℝ)
        = t * (ε * (#A₁ : ℝ)) := by ring
      _ ≤ t * ((#A₁ : ℝ) + (1 - ε) * (#A₂ : ℝ) - (#B : ℝ) - (alphaParam A₂ A₁ : ℝ)) :=
          mul_le_mul_of_nonneg_left hfactor ht_pos.le
      _ ≤ (#S_bad : ℝ) := hlb

/-- Sumset supersaturation for finite nonempty subsets of an additive commutative group:
if `0 < ε < 1/2`, `β = maxBoundedSubgroupCard G ((1 + 4ε)|B|)`, and
`|A₁| + |A₂| ≥ (1 + 2ε)(|B| + β)`, then at least `ε² |A₁| |A₂|` pairs `(a₁, a₂) ∈ A₁ × A₂`
satisfy `a₁ + a₂ ∉ B`. -/
theorem cor_supersat {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A₁ A₂ B : Finset G} (hA₁ : A₁.Nonempty) (hA₂ : A₂.Nonempty) (hB : B.Nonempty)
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2)
    (hsum : (1 + 2 * ε) * ((#B : ℝ) + (maxBoundedSubgroupCard G ((1 + 4 * ε) * (#B : ℝ)) : ℝ)) ≤
      (#A₁ : ℝ) + (#A₂ : ℝ)) :
    ε ^ 2 * (#A₁ : ℝ) * (#A₂ : ℝ) ≤
      (#((A₁ ×ˢ A₂).filter (fun p ↦ p.1 + p.2 ∉ B)) : ℝ) := by
  rcases le_total #A₁ #A₂ with hle | hle
  · exact cor_supersat_le hA₁ hA₂ hB hε₀ hε₁ hsum hle
  · have hsum' :
        (1 + 2 * ε) * ((#B : ℝ) + (maxBoundedSubgroupCard G ((1 + 4 * ε) * (#B : ℝ)) : ℝ)) ≤
          (#A₂ : ℝ) + (#A₁ : ℝ) := by
      linarith
    have hswap := cor_supersat_le hA₂ hA₁ hB hε₀ hε₁ hsum' hle
    have hcard_eq : #((A₂ ×ˢ A₁).filter (fun p ↦ p.1 + p.2 ∉ B)) =
        #((A₁ ×ˢ A₂).filter (fun p ↦ p.1 + p.2 ∉ B)) := by
      refine card_nbij' Prod.swap Prod.swap ?_ ?_ (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) <;>
        · intro p hp
          simp only [mem_coe, mem_filter, mem_product] at hp ⊢
          exact ⟨⟨hp.1.2, hp.1.1⟩, by rw [add_comm]; exact hp.2⟩
    rw [hcard_eq] at hswap
    linarith

end Papers.arxiv_2108_06253
