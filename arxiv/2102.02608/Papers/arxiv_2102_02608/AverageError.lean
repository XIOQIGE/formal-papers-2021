module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mira Gonen, Michael Langberg, Alex
   Sprintson, "Minimizing the alphabet size in codes with restricted error sets",
   arXiv:2102.02608 (v1), https://arxiv.org/abs/2102.02608, DOI:
   https://doi.org/10.1109/tit.2024.3352052. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_02608.ErrorErasureReduction

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Average-Error Erasure, Error-Correction, and Detection Bounds

This module formalizes the average-error chromatic reduction theorem and the
$O(k^2/\varepsilon)$ upper bounds on $q_{\varepsilon,k}(\kappa_{n,k})$,
$p_{\varepsilon,k}(G^{\mathrm{err}})$, and $r_{\varepsilon,k}(\kappa_{n,n-k})$ from Gonen,
Langberg, and Sprintson, *Minimizing the alphabet size in codes with restricted error sets*.

## Main declarations

* `Papers.«arxiv-2102.02608».avgErasureMinAlphabet_le_enextPrimePowSubOne`: chromatic-to-prime-power
  upper bound $q_{\varepsilon,k}(G) \leq [\chi_{\varepsilon,k}(G) - 1]_{pp}$.
* `Papers.«arxiv-2102.02608».approxKChromaticNumber_completeUniformFin_le`: balanced modular
  coloring bound $\chi_{\varepsilon,k}(\kappa_{n,k}) \leq \lceil k^2/\varepsilon \rceil$.
* `Papers.«arxiv-2102.02608».avgErasureMinAlphabet_completeUniformFin_le`: average-error erasure
  upper bound $q_{\varepsilon,k}(\kappa_{n,k}) \leq 2\lceil k^2/\varepsilon \rceil$.
* `Papers.«arxiv-2102.02608».avgDetectMinAlphabet_le_enextPrimePowSubOne_edgeComplement`,
  `Papers.«arxiv-2102.02608».avgDetectMinAlphabet_completeUniformFin_le`: average-error detection
  upper bounds via edge complements.
* `Papers.«arxiv-2102.02608».avgErrorMinAlphabet_errorLiftHypergraph_le_enextPrimePowSubOne`,
  `Papers.«arxiv-2102.02608».avgErrorMinAlphabet_errorLiftHypergraph_completeUniformFin_le`:
  average-error error-correction upper bounds via `errorLiftHypergraph`.

## Source correspondence

* `CodedCooperative31.tex`:
  `\label{the:reduction_new_avr_eps}` (`avgErasureMinAlphabet_le_enextPrimePowSubOne`),
  `\label{the:average}` (`approxKChromaticNumber_completeUniformFin_le`,
  `avgErasureMinAlphabet_completeUniformFin_le`),
  `\label{prop:era-detecting}` and Section `sec:average` line 1091
  (`avgDetectMinAlphabet_le_enextPrimePowSubOne_edgeComplement`,
  `avgDetectMinAlphabet_completeUniformFin_le`),
  `\label{thm:errors}` and Section `sec:average` line 1091
  (`avgErrorMinAlphabet_errorLiftHypergraph_le_enextPrimePowSubOne`,
  `avgErrorMinAlphabet_errorLiftHypergraph_completeUniformFin_le`).
-/

public section

noncomputable section

namespace Papers.arxiv_2102_02608

open Hypergraph

section AverageErasureReduction

variable {V : Type*}

private lemma exists_goodErasureEncoder_completeUniformFin_le_nextPrimePow (χ k : ℕ) :
    ∃ q' ≤ nextPrimePow ((χ : ℤ) - 1), 2 ≤ q' ∧
      ∃ (C₀ : (Fin k → Fin q') → (V(completeUniformFin χ k) → Fin q'))
        (D₀ : (V(completeUniformFin χ k) → Option (Fin q')) → (Fin k → Fin q')),
        IsErasureCodeScheme (completeUniformFin χ k) k C₀ D₀ := by
  have hle : erasureMinAlphabet (completeUniformFin χ k) k ≤ nextPrimePow ((χ : ℤ) - 1) :=
    (erasureMinAlphabet_le_linearErasureMinAlphabet _ k).trans
      (linearErasureMinAlphabet_completeUniformFin_le_nextPrimePow χ k)
  exact erasureMinAlphabet_le_natCast_iff.mp hle

private lemma exists_approxKColoring_and_erasureCode_of_lt_top (G : Hypergraph V)
    (ε : ℝ) (k : ℕ) (hχ : approxKChromaticNumber G ε k < ⊤) :
    ∃ χ : ℕ, (χ : ℕ∞) = approxKChromaticNumber G ε k ∧
      (∃ g : V(G) → Fin χ, IsApproxKColoring G ε k g) ∧
      ∃ q' ≤ nextPrimePow ((χ : ℤ) - 1), 2 ≤ q' ∧
        ∃ (C₀ : (Fin k → Fin q') → (V(completeUniformFin χ k) → Fin q'))
          (D₀ : (V(completeUniformFin χ k) → Option (Fin q')) → (Fin k → Fin q')),
          IsErasureCodeScheme (completeUniformFin χ k) k C₀ D₀ := by
  set χ := (approxKChromaticNumber G ε k).toNat
  have hχ_eq : (χ : ℕ∞) = approxKChromaticNumber G ε k :=
    ENat.natCast_toNat_eq_self.mpr hχ.ne
  exact ⟨χ, hχ_eq, approxKChromaticNumber_le_natCast_iff.mp hχ_eq.symm.le,
    exists_goodErasureEncoder_completeUniformFin_le_nextPrimePow χ k⟩

private lemma ncard_sep_edgeSet_eq {G : Hypergraph V} (P : Set V → Prop) :
    {e : E(G) | P e.1}.ncard = {e ∈ E(G) | P e}.ncard := by
  have himg : (Subtype.val : E(G) → Set V) '' {e : E(G) | P e.1} = {e ∈ E(G) | P e} := by
    ext e
    simp only [Set.mem_image, Set.mem_ofPred_eq, Subtype.exists]
    exact ⟨fun ⟨_, he, hP, rfl⟩ ↦ ⟨he, hP⟩, fun ⟨he, hP⟩ ↦ ⟨e, he, hP, rfl⟩⟩
  rw [← himg, Set.ncard_image_of_injective _ Subtype.val_injective]

/-- **Average-error chromatic reduction**:
$q_{\varepsilon,k}(G) \leq [\chi_{\varepsilon,k}(G) - 1]_{pp}$. -/
theorem avgErasureMinAlphabet_le_enextPrimePowSubOne (G : Hypergraph V) [Finite V(G)]
    (ε : ℝ) (k : ℕ) :
    avgErasureMinAlphabet G ε k ≤ enextPrimePowSubOne (approxKChromaticNumber G ε k) := by
  classical
  by_cases hχ : approxKChromaticNumber G ε k < ⊤
  swap
  · rw [not_lt, top_le_iff] at hχ
    rw [hχ, enextPrimePowSubOne_top]
    exact le_top
  obtain ⟨χ, hχ_eq, ⟨g, hg⟩, q, hq_le, hq2, C₀, D₀, hD₀⟩ :=
    exists_approxKColoring_and_erasureCode_of_lt_top G ε k hχ
  rw [← hχ_eq, enextPrimePowSubOne_natCast]
  let uEq := completeUniformVertexEquiv k (Fin χ)
  let C : (Fin k → Fin q) → (V(G) → Fin q) := fun m v ↦ C₀ m (uEq.symm (g v))
  let D : (V(G) → Option (Fin q)) → (Fin k → Fin q) := fun y ↦
    let S : Set (Fin χ) := {c : Fin χ | ∃ v : V(G), g v = c ∧ y v ≠ none}
    if hkS : k ≤ S.ncard then
      let f : Set (Fin χ) := Classical.choose (Set.exists_subset_card_eq hkS)
      have hf_sub : f ⊆ S := (Classical.choose_spec (Set.exists_subset_card_eq hkS)).1
      let z : V(completeUniformFin χ k) → Option (Fin q) := fun u ↦
        if hu : (u : Fin χ) ∈ f then
          y (Classical.choose (hf_sub hu))
        else
          none
      D₀ z
    else
      fun _ ↦ ⟨0, by omega⟩
  refine avgErasureMinAlphabet_le_natCast_iff.mpr ⟨q, hq_le, hq2, C, D, ?_⟩
  let GoodE : Set E(G) :=
    {e : E(G) | (g '' {v : V(G) | (v : V) ∈ e.1}).Finite ∧
      k ≤ (g '' {v : V(G) | (v : V) ∈ e.1}).ncard}
  have hsub : GoodE ×ˢ (Set.univ : Set (Fin k → Fin q)) ⊆
      {p : E(G) × (Fin k → Fin q) | D (erasureWord G p.1.1 (C p.2)) = p.2} := by
    rintro ⟨e, m⟩ ⟨he_good, -⟩
    change D (erasureWord G e.1 (C m)) = m
    set y := erasureWord G e.1 (C m)
    have hy_ne : ∀ v : V(G), y v ≠ none ↔ (v : V) ∈ e.1 := fun v ↦ by
      by_cases hv : (v : V) ∈ e.1 <;> simp [y, hv]
    have hS_eq : {c : Fin χ | ∃ v : V(G), g v = c ∧ y v ≠ none} =
        g '' {v : V(G) | (v : V) ∈ e.1} := by
      ext c
      simp only [Set.mem_ofPred_eq, Set.mem_image, hy_ne]
      exact ⟨fun ⟨v, hgv, hve⟩ ↦ ⟨v, hve, hgv⟩, fun ⟨v, hve, hgv⟩ ↦ ⟨v, hgv, hve⟩⟩
    have hkS : k ≤ {c : Fin χ | ∃ v : V(G), g v = c ∧ y v ≠ none}.ncard := by
      rw [hS_eq]; exact he_good.2
    dsimp only [D]
    split_ifs
    set f := Classical.choose (Set.exists_subset_card_eq hkS)
    have hf_spec := Classical.choose_spec (Set.exists_subset_card_eq hkS)
    have hf_edge : f ∈ E(completeUniformFin χ k) := mem_completeUniformFin_edgeSet.mpr hf_spec.2
    have hz_eq : (fun u : V(completeUniformFin χ k) ↦
        if hu : (u : Fin χ) ∈ f then y (Classical.choose (hf_spec.1 hu)) else none) =
        erasureWord (completeUniformFin χ k) f (C₀ m) := by
      ext u
      by_cases hu : (u : Fin χ) ∈ f
      · simp only [hu, ↓reduceDIte, erasureWord_of_mem (C₀ m) hu]
        have hv₀ := Classical.choose_spec (hf_spec.1 hu)
        have hv₀_mem : ((Classical.choose (hf_spec.1 hu) : V(G)) : V) ∈ e.1 :=
          (hy_ne _).mp hv₀.2
        have hu_eq : uEq.symm (g (Classical.choose (hf_spec.1 hu))) = u :=
          Subtype.ext hv₀.1
        simp [y, erasureWord_of_mem (C m) hv₀_mem, C, hu_eq]
      · simp only [hu, ↓reduceDIte, erasureWord_of_notMem (C₀ m) hu]
    rw [hz_eq, hD₀ f hf_edge m]
  have hE_fin : E(G).Finite := G.finite_edgeSet_of_finite_vertexSet (Set.toFinite V(G))
  have : Finite E(G) := hE_fin.to_subtype
  have hcard_le : (GoodE ×ˢ (Set.univ : Set (Fin k → Fin q))).ncard ≤
      ({p : E(G) × (Fin k → Fin q) | D (erasureWord G p.1.1 (C p.2)) = p.2}).ncard :=
    Set.ncard_le_ncard hsub (Set.toFinite _)
  have hprod : (GoodE ×ˢ (Set.univ : Set (Fin k → Fin q))).ncard =
      {e ∈ E(G) | (g '' {v : V(G) | (v : V) ∈ e}).Finite ∧
        k ≤ (g '' {v : V(G) | (v : V) ∈ e}).ncard}.ncard * q ^ k := by
    rw [Set.ncard_prod, Set.ncard_univ, Nat.card_fun]
    simp only [Nat.card_fin]
    rw [ncard_sep_edgeSet_eq (fun e ↦ (g '' {v : V(G) | (v : V) ∈ e}).Finite ∧
      k ≤ (g '' {v : V(G) | (v : V) ∈ e}).ncard)]
  rw [hprod] at hcard_le
  have hreal : ((1 - ε) * (E(G).ncard : ℝ)) * (q ^ k : ℝ) ≤
      (({e ∈ E(G) | (g '' {v : V(G) | (v : V) ∈ e}).Finite ∧
        k ≤ (g '' {v : V(G) | (v : V) ∈ e}).ncard}.ncard * q ^ k : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_pow]
    exact mul_le_mul_of_nonneg_right hg (by positivity)
  rw [isAvgErasureCodeScheme_def, Fintype.card_fin, Nat.cast_mul, Nat.cast_pow, ← mul_assoc]
  exact hreal.trans (Nat.cast_le.mpr hcard_le)

end AverageErasureReduction

section CompleteUniformAverageBound

private lemma ncard_completeUniformFin_edgeSet (n k : ℕ) :
    E(completeUniformFin n k).ncard = n.choose k := by
  have himg : (fun s : Finset (Fin n) ↦ (s : Set (Fin n))) ''
      ((Finset.univ.powersetCard k : Finset (Finset (Fin n))) : Set (Finset (Fin n))) =
      E(completeUniformFin n k) := by
    ext e
    simp only [Set.mem_image, Finset.mem_coe, Finset.mem_powersetCard, Finset.subset_univ,
      true_and, mem_completeUniformFin_edgeSet]
    refine ⟨fun ⟨s, hs, hse⟩ ↦ hse ▸ by rw [Set.ncard_coe_finset]; exact hs, fun he ↦ ?_⟩
    have hef : e.Finite := Set.toFinite e
    refine ⟨hef.toFinset, ?_, hef.coe_toFinset⟩
    rw [← Set.ncard_coe_finset, hef.coe_toFinset]
    exact he
  rw [← himg, Set.ncard_image_of_injective _ Finset.coe_injective, Set.ncard_coe_finset,
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private lemma card_pair_offDiag {α : Type*} {p : Finset α} (hp : p.card = 2) :
    p.offDiag.card = 2 := by
  classical
  rw [Finset.offDiag_card, hp]

private lemma two_mul_collidingPairs_le {n m : ℕ} (hm : 1 ≤ m) :
    2 * m * ((Finset.univ.powersetCard 2).filter fun p : Finset (Fin n) ↦
        (p.image (fun i : Fin n ↦ i.1 % m)).card ≤ 1).card ≤ n * (n - 1) := by
  classical
  set CollPairs := (Finset.univ.powersetCard 2).filter fun p : Finset (Fin n) ↦
    (p.image (fun i : Fin n ↦ i.1 % m)).card ≤ 1
  set OrdColl := (Finset.univ.offDiag).filter fun ab : Fin n × Fin n ↦ ab.1.1 % m = ab.2.1 % m
  have hdisj_pairs : (CollPairs : Set (Finset (Fin n))).PairwiseDisjoint Finset.offDiag := by
    intro p₁ hp₁ p₂ hp₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    rintro ⟨a, b⟩ hab₁ hab₂
    simp only [Finset.mem_offDiag] at hab₁ hab₂
    simp only [Finset.mem_coe, CollPairs, Finset.mem_filter, Finset.mem_powersetCard] at hp₁ hp₂
    have hsub₁ : ({a, b} : Finset (Fin n)) ⊆ p₁ :=
      Finset.insert_subset_iff.mpr ⟨hab₁.1, Finset.singleton_subset_iff.mpr hab₁.2.1⟩
    have hsub₂ : ({a, b} : Finset (Fin n)) ⊆ p₂ :=
      Finset.insert_subset_iff.mpr ⟨hab₂.1, Finset.singleton_subset_iff.mpr hab₂.2.1⟩
    have hpair_card : ({a, b} : Finset (Fin n)).card = 2 := Finset.card_pair hab₁.2.2
    have heq₁ : ({a, b} : Finset (Fin n)) = p₁ :=
      Finset.eq_of_subset_of_card_le hsub₁ (by omega)
    have heq₂ : ({a, b} : Finset (Fin n)) = p₂ :=
      Finset.eq_of_subset_of_card_le hsub₂ (by omega)
    exact hne (heq₁.symm.trans heq₂)
  have hsub_ord : CollPairs.biUnion Finset.offDiag ⊆ OrdColl := by
    rintro ⟨a, b⟩ hab
    obtain ⟨p, hp, habp⟩ := Finset.mem_biUnion.mp hab
    simp only [Finset.mem_offDiag] at habp
    simp only [CollPairs, Finset.mem_filter, Finset.mem_powersetCard] at hp
    simp only [OrdColl, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and]
    refine ⟨habp.2.2, Finset.card_le_one.mp hp.2 (a.1 % m) ?_ (b.1 % m) ?_⟩
    · exact Finset.mem_image.mpr ⟨a, habp.1, rfl⟩
    · exact Finset.mem_image.mpr ⟨b, habp.2.1, rfl⟩
  have h2_le_ord : 2 * CollPairs.card ≤ OrdColl.card := by
    have hcard_bi : (CollPairs.biUnion Finset.offDiag).card =
        ∑ p ∈ CollPairs, p.offDiag.card := Finset.card_biUnion hdisj_pairs
    have hsum : ∑ p ∈ CollPairs, p.offDiag.card = 2 * CollPairs.card := by
      have hcongr : ∑ p ∈ CollPairs, p.offDiag.card = ∑ _ ∈ CollPairs, 2 :=
        Finset.sum_congr rfl fun p hp ↦ by
          simp only [CollPairs, Finset.mem_filter, Finset.mem_powersetCard] at hp
          exact card_pair_offDiag hp.1.2
      rw [hcongr, Finset.sum_const, smul_eq_mul, mul_comm]
    linarith [Finset.card_le_card hsub_ord]
  let fiber : ℕ → Finset (Fin n) := fun r ↦ Finset.univ.filter fun i : Fin n ↦ i.1 % m = r
  have hdisj_fib :
      ((Finset.range m : Finset ℕ) : Set ℕ).PairwiseDisjoint fun r ↦ (fiber r).offDiag := by
    intro r₁ _ r₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    rintro ⟨a, _⟩ ha₁ ha₂
    simp only [Finset.mem_offDiag, fiber, Finset.mem_filter] at ha₁ ha₂
    exact hne (ha₁.1.2.symm.trans ha₂.1.2)
  have hord_eq : OrdColl = (Finset.range m).biUnion fun r ↦ (fiber r).offDiag := by
    ext ⟨a, b⟩
    simp only [OrdColl, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and,
      Finset.mem_biUnion, Finset.mem_range, fiber]
    refine ⟨fun ⟨hne, hmod⟩ ↦ ⟨a.1 % m, Nat.mod_lt _ (by omega), rfl, hmod.symm, hne⟩, ?_⟩
    rintro ⟨r, _, ha, hb, hne⟩
    exact ⟨hne, ha.trans hb.symm⟩
  have hord_card : OrdColl.card = ∑ r ∈ Finset.range m, (fiber r).card * ((fiber r).card - 1) := by
    rw [hord_eq, Finset.card_biUnion hdisj_fib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.offDiag_card, Nat.mul_sub_one]
  have hsum_fib : ∑ r ∈ Finset.range m, (fiber r).card = n := by
    have hpart : (Finset.range m).biUnion fiber = Finset.univ := by
      ext i
      simp only [Finset.mem_biUnion, Finset.mem_range, fiber, Finset.mem_filter, Finset.mem_univ,
        true_and]
      exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨i.1 % m, Nat.mod_lt _ (by omega), rfl⟩⟩
    have hdisj_f : ((Finset.range m : Finset ℕ) : Set ℕ).PairwiseDisjoint fiber := by
      intro r₁ _ r₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro i hi₁ hi₂
      simp only [fiber, Finset.mem_filter] at hi₁ hi₂
      exact hne (hi₁.2.symm.trans hi₂.2)
    rw [← Finset.card_biUnion hdisj_f, hpart, Finset.card_univ, Fintype.card_fin]
  set q₀ := n / m
  set r₀ := n % m
  have hdiv : q₀ * m + r₀ = n := Nat.div_add_mod' n m
  have hr₀ : r₀ < m := Nat.mod_lt n (by omega)
  have hfib_bounds : ∀ r ∈ Finset.range m, q₀ ≤ (fiber r).card ∧ (fiber r).card ≤ q₀ + 1 := by
    intro r hr
    rw [Finset.mem_range] at hr
    have hlt_n : ∀ q ∈ Finset.range q₀, q * m + r < n := fun q hq ↦ by
      have hmul := Nat.mul_le_mul_right m (show q + 1 ≤ q₀ by
        have := Finset.mem_range.mp hq; omega)
      have hadd : (q + 1) * m = q * m + m := by ring
      omega
    refine ⟨?_, ?_⟩
    · have hmap : (Finset.range q₀).attach.image
          (fun q ↦ (⟨q.1 * m + r, hlt_n q.1 q.2⟩ : Fin n)) ⊆ fiber r := by
        intro i hi
        obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hi
        simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [Nat.mul_add_mod_of_lt hr]
      have hinj_att : Function.Injective
          (fun q : {q // q ∈ Finset.range q₀} ↦ (⟨q.1 * m + r, hlt_n q.1 q.2⟩ : Fin n)) := by
        intro q₁ q₂ hq
        have hval := congrArg Fin.val hq
        dsimp only at hval
        ext
        nlinarith
      have hcard_att := Finset.card_image_of_injective (Finset.range q₀).attach hinj_att
      rw [Finset.card_attach, Finset.card_range] at hcard_att
      exact hcard_att.symm.trans_le (Finset.card_le_card hmap)
    · have hinj : Set.InjOn (fun i : Fin n ↦ i.1 / m) (fiber r) := by
        intro i₁ hi₁ i₂ hi₂ hq
        simp only [Finset.mem_coe, fiber, Finset.mem_filter] at hi₁ hi₂
        have hm_eq : i₁.1 / m * m = i₂.1 / m * m := congrArg (· * m) hq
        have h1 := Nat.div_add_mod' i₁.1 m
        have h2 := Nat.div_add_mod' i₂.1 m
        ext
        omega
      have hmap : (fiber r).image (fun i : Fin n ↦ i.1 / m) ⊆ Finset.range (q₀ + 1) := by
        intro q hq
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hq
        simp only [Finset.mem_range]
        have hi_lt : i.1 < n := i.2
        have h1 := Nat.div_add_mod' i.1 m
        by_contra hge
        have hmul := Nat.mul_le_mul_right m (show q₀ + 1 ≤ i.1 / m by omega)
        have hadd : (q₀ + 1) * m = q₀ * m + m := by ring
        omega
      simpa using (Finset.card_image_of_injOn hinj).symm.trans_le (Finset.card_le_card hmap)
  have hquad_sum :
      OrdColl.card + m * (q₀ * (q₀ + 1)) = 2 * q₀ * n := by
    have hconst : m * (q₀ * (q₀ + 1)) = ∑ _ ∈ Finset.range m, q₀ * (q₀ + 1) := by
      rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    calc OrdColl.card + m * (q₀ * (q₀ + 1))
        = ∑ r ∈ Finset.range m, ((fiber r).card * ((fiber r).card - 1) + q₀ * (q₀ + 1)) := by
          rw [hord_card, hconst, ← Finset.sum_add_distrib]
      _ = ∑ r ∈ Finset.range m, 2 * q₀ * (fiber r).card := by
          refine Finset.sum_congr rfl fun r hr ↦ ?_
          obtain ⟨hlo, hhi⟩ := hfib_bounds r hr
          have hcases : (fiber r).card = q₀ ∨ (fiber r).card = q₀ + 1 := by omega
          rcases hcases with h | h
          · rw [h]
            rcases q₀ with _ | q₀ <;> simp; ring
          · rw [h]
            simp
            ring
      _ = 2 * q₀ * ∑ r ∈ Finset.range m, (fiber r).card := (Finset.mul_sum _ _ _).symm
      _ = 2 * q₀ * n := by rw [hsum_fib]
  have hm_ord : m * OrdColl.card ≤ n * (n - 1) := by
    rcases Nat.eq_zero_or_pos q₀ with hq₀0 | hq₀_pos
    · have hord0 : OrdColl.card = 0 := by
        rw [hq₀0] at hquad_sum
        omega
      simp [hord0]
    · have h1 : m * OrdColl.card + (m * q₀) * (m * q₀ + m) = 2 * (m * q₀) * n := by
        nlinarith [hquad_sum]
      have hmq₀ : m * q₀ + r₀ = n := by linarith
      have hn_pos : 0 < n := by nlinarith
      have hn1 : n - 1 + 1 = n := Nat.sub_add_cancel hn_pos
      have hcast_ord : ((m * OrdColl.card : ℕ) : ℤ) ≤ ((n * (n - 1) : ℕ) : ℤ) := by
        have h1z : ((m * OrdColl.card : ℕ) : ℤ) +
            ((m * q₀ : ℕ) : ℤ) * (((m * q₀ : ℕ) : ℤ) + (m : ℤ)) =
            2 * ((m * q₀ : ℕ) : ℤ) * (n : ℤ) := by exact_mod_cast h1
        push_cast at h1z ⊢
        have hmqz : (m : ℤ) * (q₀ : ℤ) + (r₀ : ℤ) = (n : ℤ) := by exact_mod_cast hmq₀
        have hn1z : ((n - 1 : ℕ) : ℤ) + 1 = (n : ℤ) := by exact_mod_cast hn1
        have hn2z : (n : ℤ) * ((n - 1 : ℕ) : ℤ) + (n : ℤ) = (n : ℤ) * (n : ℤ) := by
          linear_combination (n : ℤ) * hn1z
        have hid : (m : ℤ) * (OrdColl.card : ℤ) - (r₀ : ℤ) * ((m : ℤ) - (r₀ : ℤ)) +
            (n : ℤ) * ((m : ℤ) - 1) = (n : ℤ) * ((n - 1 : ℕ) : ℤ) := by
          linear_combination h1z - ((m : ℤ) * (q₀ : ℤ) + (m : ℤ) - (n : ℤ) - (r₀ : ℤ)) * hmqz - hn2z
        have hr₀z : (0 : ℤ) ≤ (r₀ : ℤ) ∧ (r₀ : ℤ) ≤ (m : ℤ) - 1 :=
          ⟨by positivity, by omega⟩
        have hmnz : (m : ℤ) ≤ (n : ℤ) := by
          have : m ≤ n := by nlinarith
          exact_mod_cast this
        have hnz : (0 : ℤ) ≤ (n : ℤ) := by positivity
        nlinarith
      exact Nat.cast_le.mp hcast_ord
  nlinarith

private lemma badEdges_card_le {n m k : ℕ} (hk2 : 2 ≤ k) :
    ((Finset.univ.powersetCard k).filter fun s : Finset (Fin n) ↦
        (s.image (fun i : Fin n ↦ i.1 % m)).card ≠ k).card ≤
      ((Finset.univ.powersetCard 2).filter fun p : Finset (Fin n) ↦
        (p.image (fun i : Fin n ↦ i.1 % m)).card ≤ 1).card * (n - 2).choose (k - 2) := by
  classical
  set BadF := (Finset.univ.powersetCard k).filter fun s : Finset (Fin n) ↦
    (s.image (fun i : Fin n ↦ i.1 % m)).card ≠ k
  set CollPairs := (Finset.univ.powersetCard 2).filter fun p : Finset (Fin n) ↦
    (p.image (fun i : Fin n ↦ i.1 % m)).card ≤ 1
  have hcover : BadF ⊆ CollPairs.biUnion fun p ↦ (Finset.univ.powersetCard k).filter (p ⊆ ·) := by
    intro s hs
    simp only [BadF, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
      true_and] at hs
    have hlt : (s.image (fun i : Fin n ↦ i.1 % m)).card < s.card := by
      have hle := Finset.card_image_le (s := s) (f := fun i : Fin n ↦ i.1 % m)
      omega
    have hnotinj : ¬ Set.InjOn (fun i : Fin n ↦ i.1 % m) (s : Set (Fin n)) := fun hinj ↦ by
      have := Finset.card_image_of_injOn hinj
      omega
    simp only [Set.InjOn, Finset.mem_coe, not_forall] at hnotinj
    obtain ⟨a, ha, b, hb, hmod, hne⟩ := hnotinj
    refine Finset.mem_biUnion.mpr ⟨{a, b}, ?_, ?_⟩
    · simp only [CollPairs, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
        true_and]
      refine ⟨Finset.card_pair hne, ?_⟩
      have himg_eq : ({a, b} : Finset (Fin n)).image (fun i : Fin n ↦ i.1 % m) = {a.1 % m} := by
        ext x
        simp [hmod]
      rw [himg_eq, Finset.card_singleton]
    · simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
      exact ⟨hs.1, Finset.insert_subset_iff.mpr ⟨ha, Finset.singleton_subset_iff.mpr hb⟩⟩
  have hfiber_card : ∀ p ∈ CollPairs,
      ((Finset.univ.powersetCard k).filter (p ⊆ ·)).card = (n - 2).choose (k - 2) := by
    intro p hp
    simp only [CollPairs, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
      true_and] at hp
    have hbij : ((Finset.univ \ p).powersetCard (k - 2)).image (fun t ↦ p ∪ t) =
        (Finset.univ.powersetCard k).filter (p ⊆ ·) := by
      ext s
      simp only [Finset.mem_image, Finset.mem_powersetCard, Finset.subset_sdiff,
        Finset.subset_univ, true_and, Finset.mem_filter]
      refine ⟨?_, ?_⟩
      · rintro ⟨t, ⟨hdisj, htcard⟩, rfl⟩
        refine ⟨?_, Finset.subset_union_left⟩
        rw [Finset.card_union_of_disjoint hdisj.symm, hp.1]
        omega
      · rintro ⟨hsk, hps⟩
        refine ⟨s \ p, ⟨Finset.disjoint_sdiff.symm, ?_⟩, Finset.union_sdiff_of_subset hps⟩
        rw [Finset.card_sdiff_of_subset hps, hsk, hp.1]
    have hinj : Set.InjOn (fun t : Finset (Fin n) ↦ p ∪ t)
        ((Finset.univ \ p).powersetCard (k - 2)) := by
      intro t₁ ht₁ t₂ ht₂ heq
      dsimp only at heq
      simp only [Finset.mem_coe, Finset.mem_powersetCard, Finset.subset_sdiff] at ht₁ ht₂
      calc t₁ = (p ∪ t₁) \ p := (Finset.union_sdiff_cancel_left ht₁.1.2.symm).symm
        _ = (p ∪ t₂) \ p := by rw [heq]
        _ = t₂ := Finset.union_sdiff_cancel_left ht₂.1.2.symm
    rw [← hbij, Finset.card_image_of_injOn hinj, Finset.card_powersetCard,
      Finset.card_sdiff_of_subset (Finset.subset_univ p), Finset.card_univ, Fintype.card_fin, hp.1]
  calc BadF.card
      ≤ (CollPairs.biUnion fun p ↦ (Finset.univ.powersetCard k).filter (p ⊆ ·)).card :=
        Finset.card_le_card hcover
    _ ≤ ∑ p ∈ CollPairs, ((Finset.univ.powersetCard k).filter (p ⊆ ·)).card :=
        Finset.card_biUnion_le
    _ = ∑ _ ∈ CollPairs, (n - 2).choose (k - 2) := Finset.sum_congr rfl hfiber_card
    _ = CollPairs.card * (n - 2).choose (k - 2) := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]

private lemma choose_two_mul_choose_sub_two {n k : ℕ} (hk2 : 2 ≤ k) :
    n * (n - 1) * (n - 2).choose (k - 2) = k * (k - 1) * n.choose k := by
  have h1 : n.choose k * k.choose 2 = n.choose 2 * (n - 2).choose (k - 2) :=
    Nat.choose_mul (n := n) hk2
  have h2n : 2 * n.choose 2 = n * (n - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
  have h2k : 2 * k.choose 2 = k * (k - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_cancel' (Nat.even_mul_pred_self k).two_dvd
  calc n * (n - 1) * (n - 2).choose (k - 2)
      = 2 * (n.choose 2 * (n - 2).choose (k - 2)) := by rw [← h2n]; ring
    _ = 2 * (n.choose k * k.choose 2) := by rw [← h1]
    _ = (2 * k.choose 2) * n.choose k := by ring
    _ = k * (k - 1) * n.choose k := by rw [h2k]

/-- **Approximate chromatic upper bound for complete uniform hypergraphs**:
$\chi_{\varepsilon,k}(\kappa_{n,k}) \leq \lceil k^2 / \varepsilon \rceil$ for all $n, k$ with
$2 \leq k$ and $0 < \varepsilon \leq 1$. -/
theorem approxKChromaticNumber_completeUniformFin_le (n k : ℕ) (hk2 : 2 ≤ k)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    approxKChromaticNumber (completeUniformFin n k) ε k ≤ Nat.ceil ((k : ℝ) ^ 2 / ε) := by
  set m := Nat.ceil ((k : ℝ) ^ 2 / ε)
  have hk_real : (2 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk2
  have hceil : (k : ℝ) ^ 2 ≤ ε * (m : ℝ) :=
    ((div_le_iff₀ hε0).mp (Nat.le_ceil _)).trans_eq (mul_comm _ _)
  have hm_real : (4 : ℝ) ≤ (m : ℝ) := by nlinarith
  have hm1 : 1 ≤ m := (Nat.one_le_cast (α := ℝ)).mp (by linarith)
  rw [approxKChromaticNumber_le_natCast_iff]
  by_cases hnm : n ≤ m
  · let g : V(completeUniformFin n k) → Fin m := fun v ↦ Fin.castLE hnm v.1
    have hinj : Function.Injective g := (Fin.castLE_injective hnm).comp Subtype.val_injective
    refine ⟨g, ?_⟩
    have hset : {e ∈ E(completeUniformFin n k) |
        (g '' {v : V(completeUniformFin n k) | (v : Fin n) ∈ e}).Finite ∧
          k ≤ (g '' {v : V(completeUniformFin n k) | (v : Fin n) ∈ e}).ncard} =
        E(completeUniformFin n k) := by
      ext e
      simp only [Set.mem_ofPred_eq, mem_completeUniformFin_edgeSet]
      refine ⟨fun h ↦ h.1, fun he ↦ ⟨he, Set.toFinite _, ?_⟩⟩
      rw [Set.ncard_image_of_injective _ hinj]
      have himg : Subtype.val '' {v : V(completeUniformFin n k) | (v : Fin n) ∈ e} = e := by
        ext x; simp [completeUniformFin_vertexSet]
      have hnc := congrArg Set.ncard himg
      rw [Set.ncard_image_of_injective _ Subtype.val_injective] at hnc
      omega
    rw [isApproxKColoring_def, hset]
    nlinarith [show (0 : ℝ) ≤ (E(completeUniformFin n k).ncard : ℝ) by positivity]
  · by_cases hkn : k ≤ n
    · let g : V(completeUniformFin n k) → Fin m :=
        fun v ↦ ⟨v.1.1 % m, Nat.mod_lt _ (by omega)⟩
      refine ⟨g, ?_⟩
      rw [isApproxKColoring_def, ncard_completeUniformFin_edgeSet]
      set GoodF := (Finset.univ.powersetCard k).filter fun s : Finset (Fin n) ↦
        (s.image (fun i : Fin n ↦ i.1 % m)).card = k
      set BadF := (Finset.univ.powersetCard k).filter fun s : Finset (Fin n) ↦
        (s.image (fun i : Fin n ↦ i.1 % m)).card ≠ k
      have hsplit : GoodF.card + BadF.card = n.choose k := by
        have hdisj : Disjoint GoodF BadF := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
        have hunion : GoodF ∪ BadF = Finset.univ.powersetCard k := by
          ext s
          by_cases h : (s.image (fun i : Fin n ↦ i.1 % m)).card = k <;> simp [GoodF, BadF, h]
        rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_powersetCard,
          Finset.card_univ, Fintype.card_fin]
      have hgood_sub :
          (fun s : Finset (Fin n) ↦ (s : Set (Fin n))) '' (GoodF : Set (Finset (Fin n))) ⊆
            {e ∈ E(completeUniformFin n k) |
              (g '' {v : V(completeUniformFin n k) | (v : Fin n) ∈ e}).Finite ∧
                k ≤ (g '' {v : V(completeUniformFin n k) | (v : Fin n) ∈ e}).ncard} := by
        rintro _ ⟨s, hs, rfl⟩
        simp only [Finset.mem_coe, GoodF, Finset.mem_filter, Finset.mem_powersetCard,
          Finset.subset_univ, true_and] at hs
        simp only [Set.mem_ofPred_eq, mem_completeUniformFin_edgeSet, Set.ncard_coe_finset]
        refine ⟨hs.1, Set.toFinite _, ?_⟩
        have himg_val :
            Fin.val '' (g '' {v : V(completeUniformFin n k) | (v : Fin n) ∈ (s : Set (Fin n))}) =
              ((s.image (fun i : Fin n ↦ i.1 % m) : Finset ℕ) : Set ℕ) := by
          ext x
          constructor
          · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
            exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨v.1, hv, rfl⟩)
          · intro hx
            obtain ⟨i, his, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
            have hiv : i ∈ V(completeUniformFin n k) := by simp [completeUniformFin_vertexSet]
            exact ⟨g ⟨i, hiv⟩, ⟨⟨i, hiv⟩, his, rfl⟩, rfl⟩
        have hnc := congrArg Set.ncard himg_val
        rw [Set.ncard_image_of_injective _ Fin.val_injective, Set.ncard_coe_finset, hs.2] at hnc
        exact hnc.ge
      have hgood_card : GoodF.card ≤
          {e ∈ E(completeUniformFin n k) |
            (g '' {v : V(completeUniformFin n k) | (v : Fin n) ∈ e}).Finite ∧
              k ≤ (g '' {v : V(completeUniformFin n k) | (v : Fin n) ∈ e}).ncard}.ncard := by
        have h := Set.ncard_le_ncard hgood_sub (Set.toFinite _)
        rwa [Set.ncard_image_of_injective _ Finset.coe_injective, Set.ncard_coe_finset] at h
      have hbad_nat : 2 * m * BadF.card ≤ k ^ 2 * n.choose k := by
        calc 2 * m * BadF.card
            ≤ 2 * m * (((Finset.univ.powersetCard 2).filter fun p : Finset (Fin n) ↦
                (p.image (fun i : Fin n ↦ i.1 % m)).card ≤ 1).card * (n - 2).choose (k - 2)) :=
              Nat.mul_le_mul_left _ (badEdges_card_le hk2)
          _ = (2 * m * ((Finset.univ.powersetCard 2).filter fun p : Finset (Fin n) ↦
                (p.image (fun i : Fin n ↦ i.1 % m)).card ≤ 1).card) * (n - 2).choose (k - 2) := by
              ring
          _ ≤ n * (n - 1) * (n - 2).choose (k - 2) :=
              Nat.mul_le_mul_right _ (two_mul_collidingPairs_le hm1)
          _ = k * (k - 1) * n.choose k := choose_two_mul_choose_sub_two hk2
          _ ≤ k ^ 2 * n.choose k :=
              Nat.mul_le_mul_right _ (by nlinarith [Nat.sub_le k 1])
      have hbad_real : (BadF.card : ℝ) ≤ ε * (n.choose k : ℝ) := by
        have hcast : 2 * (m : ℝ) * (BadF.card : ℝ) ≤ (k : ℝ) ^ 2 * (n.choose k : ℝ) := by
          exact_mod_cast hbad_nat
        have h1 : (k : ℝ) ^ 2 * (n.choose k : ℝ) ≤ (ε * (m : ℝ)) * (n.choose k : ℝ) :=
          mul_le_mul_of_nonneg_right hceil (by positivity)
        have h2 : (ε * (m : ℝ)) * (n.choose k : ℝ) ≤ 2 * (m : ℝ) * (ε * (n.choose k : ℝ)) := by
          nlinarith [show (0 : ℝ) ≤ ε * (m : ℝ) * (n.choose k : ℝ) by positivity]
        nlinarith
      have hsplit_real : (GoodF.card : ℝ) + (BadF.card : ℝ) = (n.choose k : ℝ) := by
        exact_mod_cast hsplit
      have hgood_real : (GoodF.card : ℝ) ≤
          ({e ∈ E(completeUniformFin n k) |
            (g '' {v : V(completeUniformFin n k) | (v : Fin n) ∈ e}).Finite ∧
              k ≤ (g '' {v : V(completeUniformFin n k) | (v : Fin n) ∈ e}).ncard}.ncard : ℝ) :=
        Nat.cast_le.mpr hgood_card
      linarith
    · refine ⟨fun _ ↦ ⟨0, by omega⟩, ?_⟩
      rw [isApproxKColoring_def, ncard_completeUniformFin_edgeSet,
        Nat.choose_eq_zero_of_lt (by omega)]
      simp

private lemma one_le_ceil_sq_div {k : ℕ} (hk2 : 2 ≤ k) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    1 ≤ Nat.ceil ((k : ℝ) ^ 2 / ε) := by
  have hk_real : (2 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk2
  have hceil : (k : ℝ) ^ 2 ≤ ε * (Nat.ceil ((k : ℝ) ^ 2 / ε) : ℝ) :=
    ((div_le_iff₀ hε0).mp (Nat.le_ceil _)).trans_eq (mul_comm _ _)
  exact (Nat.one_le_cast (α := ℝ)).mp (by nlinarith)

private lemma enextPrimePowSubOne_le_two_mul_of_le {x : ℕ∞} {m : ℕ} (hm1 : 1 ≤ m)
    (hx : x ≤ m) : enextPrimePowSubOne x ≤ 2 * m := by
  have hlt : x < ⊤ := hx.trans_lt (ENat.natCast_lt_top m)
  set χ := x.toNat
  have hχ_eq : (χ : ℕ∞) = x := ENat.natCast_toNat_eq_self.mpr hlt.ne
  have hχm : χ ≤ m := Nat.cast_le.mp (hχ_eq.le.trans hx)
  rw [← hχ_eq, enextPrimePowSubOne_natCast]
  exact Nat.cast_le.mpr
    ((nextPrimePow_mono (by omega : (χ : ℤ) - 1 ≤ (m : ℤ))).trans (nextPrimePow_le_two_mul hm1))

/-- **Average-error erasure upper bound for complete uniform hypergraphs**:
$q_{\varepsilon,k}(\kappa_{n,k}) \leq 2 \lceil k^2 / \varepsilon \rceil = O(k^2 / \varepsilon)$ for
all $n, k$ with $2 \leq k$ and $0 < \varepsilon \leq 1$. -/
theorem avgErasureMinAlphabet_completeUniformFin_le (n k : ℕ) (hk2 : 2 ≤ k)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    avgErasureMinAlphabet (completeUniformFin n k) ε k ≤ 2 * Nat.ceil ((k : ℝ) ^ 2 / ε) := by
  have hχ_le := approxKChromaticNumber_completeUniformFin_le n k hk2 hε0 hε1
  exact (avgErasureMinAlphabet_le_enextPrimePowSubOne _ ε k).trans
    (enextPrimePowSubOne_le_two_mul_of_le (one_le_ceil_sq_div hk2 hε0 hε1) hχ_le)

end CompleteUniformAverageBound

section AverageDetectionBounds

variable {V : Type*}

private lemma edgeComplement_ncard_edgeSet (G : Hypergraph V) :
    E(edgeComplement G).ncard = E(G).ncard := by
  rw [edgeComplement_edgeSet, Set.InjOn.ncard_image]
  intro e₁ he₁ e₂ he₂ heq
  dsimp only at heq
  have hs₁ := G.subset_vertexSet_of_mem_edgeSet he₁
  have hs₂ := G.subset_vertexSet_of_mem_edgeSet he₂
  calc e₁ = V(G) \ (V(G) \ e₁) := (Set.sdiff_sdiff_cancel_left hs₁).symm
    _ = V(G) \ (V(G) \ e₂) := by rw [heq]
    _ = e₂ := Set.sdiff_sdiff_cancel_left hs₂

/-- **Average-error detection chromatic reduction via edge complements**:
$r_{\varepsilon,k}(G) \leq [\chi_{\varepsilon,k}(\bar{G}) - 1]_{pp}$ for every nonempty finite
hypergraph $G$ and $\varepsilon < 1$. -/
theorem avgDetectMinAlphabet_le_enextPrimePowSubOne_edgeComplement (G : Hypergraph V) [Finite V(G)]
    (hne : E(G).Nonempty) {ε : ℝ} (hε : ε < 1) (k : ℕ) :
    avgDetectMinAlphabet G ε k ≤
      enextPrimePowSubOne (approxKChromaticNumber (edgeComplement G) ε k) := by
  classical
  by_cases hχ : approxKChromaticNumber (edgeComplement G) ε k < ⊤
  swap
  · rw [not_lt, top_le_iff] at hχ
    rw [hχ, enextPrimePowSubOne_top]
    exact le_top
  obtain ⟨χ, hχ_eq, ⟨g, hg⟩, q, hq_le, hq2, C₀, D₀, hD₀⟩ :=
    exists_approxKColoring_and_erasureCode_of_lt_top (edgeComplement G) ε k hχ
  rw [← hχ_eq, enextPrimePowSubOne_natCast]
  let uEq := completeUniformVertexEquiv k (Fin χ)
  let C : (Fin k → Fin q) → (V(G) → Fin q) := fun m v ↦ C₀ m (uEq.symm (g v))
  let D : (V(G) → Fin q) → Bool := fun y ↦ decide (y ∉ Set.range C)
  have hinj_on_good : ∀ ec ∈ E(edgeComplement G),
      k ≤ (g '' {v : V(edgeComplement G) | (v : V) ∈ ec}).ncard →
      ∀ m₁ m₂ : Fin k → Fin q,
        (∀ v : V(G), (v : V) ∈ ec → C m₁ v = C m₂ v) → m₁ = m₂ := by
    intro ec _ hk_col m₁ m₂ hagree
    obtain ⟨f, hf_sub, hf_card⟩ := Set.exists_subset_card_eq hk_col
    have hf_edge : f ∈ E(completeUniformFin χ k) := mem_completeUniformFin_edgeSet.mpr hf_card
    have hw : erasureWord (completeUniformFin χ k) f (C₀ m₁) =
        erasureWord (completeUniformFin χ k) f (C₀ m₂) := by
      rw [erasureWord_eq_iff]
      intro u hu
      obtain ⟨v, hv_ec, hgv⟩ := hf_sub hu
      have hu_eq : uEq.symm (g v) = u := Subtype.ext hgv
      simpa [C, hu_eq] using hagree v hv_ec
    rw [← hD₀ f hf_edge m₁, hw, hD₀ f hf_edge m₂]
  have hE_fin : E(G).Finite := G.finite_edgeSet_of_finite_vertexSet (Set.toFinite V(G))
  have hE_pos : (0 : ℝ) < (E(G).ncard : ℝ) :=
    Nat.cast_pos.mpr ((Set.ncard_pos hE_fin).mpr hne)
  have hgood_comp_pos : (0 : ℝ) <
      ({ec ∈ E(edgeComplement G) |
        (g '' {v : V(edgeComplement G) | (v : V) ∈ ec}).Finite ∧
          k ≤ (g '' {v : V(edgeComplement G) | (v : V) ∈ ec}).ncard}.ncard : ℝ) := by
    have h1 : (0 : ℝ) < (1 - ε) * (E(edgeComplement G).ncard : ℝ) := by
      rw [edgeComplement_ncard_edgeSet]
      exact mul_pos (sub_pos.mpr hε) hE_pos
    exact h1.trans_le hg
  have hgood_comp_ne :
      {ec ∈ E(edgeComplement G) |
        (g '' {v : V(edgeComplement G) | (v : V) ∈ ec}).Finite ∧
          k ≤ (g '' {v : V(edgeComplement G) | (v : V) ∈ ec}).ncard}.Nonempty :=
    Set.nonempty_of_ncard_ne_zero (Nat.cast_pos.mp hgood_comp_pos).ne'
  obtain ⟨ec₀, hec₀_edge, -, hec₀_col⟩ := hgood_comp_ne
  have hC_inj : Function.Injective C := fun m₁ m₂ hm ↦
    hinj_on_good ec₀ hec₀_edge hec₀_col m₁ m₂ fun v _ ↦ congrFun hm v
  refine avgDetectMinAlphabet_le_natCast_iff.mpr ⟨q, hq_le, hq2, C, D, hC_inj, ?_⟩
  let GoodG : Set E(G) :=
    {e : E(G) |
      (g '' {v : V(edgeComplement G) | (v : V) ∈ V(G) \ e.1}).Finite ∧
        k ≤ (g '' {v : V(edgeComplement G) | (v : V) ∈ V(G) \ e.1}).ncard}
  have hsub : GoodG ×ˢ (Set.univ : Set (Fin k → Fin q)) ⊆
      {p : E(G) × (Fin k → Fin q) | ∀ v : V(G) → Fin q,
        D (overwriteWord G p.1.1 (C p.2) v) = true ↔
          C p.2 ≠ overwriteWord G p.1.1 (C p.2) v} := by
    rintro ⟨e, m⟩ ⟨he_good, -⟩ v
    change D (overwriteWord G e.1 (C m) v) = true ↔ C m ≠ overwriteWord G e.1 (C m) v
    simp only [D, decide_eq_true_eq, ne_eq, not_iff_not]
    refine ⟨fun ⟨m', hm'⟩ ↦ ?_, fun heq ↦ ⟨m, heq⟩⟩
    have hm'_eq : m' = m := hinj_on_good (V(G) \ e.1) ⟨e.1, e.2, rfl⟩ he_good.2 m' m fun u hu ↦ by
      have hu' : (u : V) ∉ e.1 := hu.2
      have hval := congrFun hm' u
      rw [overwriteWord_of_notMem (C m) v hu'] at hval
      exact hval
    subst hm'_eq
    exact hm'
  have : Finite E(G) := hE_fin.to_subtype
  have hcard_le : (GoodG ×ˢ (Set.univ : Set (Fin k → Fin q))).ncard ≤
      ({p : E(G) × (Fin k → Fin q) | ∀ v : V(G) → Fin q,
        D (overwriteWord G p.1.1 (C p.2) v) = true ↔
          C p.2 ≠ overwriteWord G p.1.1 (C p.2) v}).ncard :=
    Set.ncard_le_ncard hsub (Set.toFinite _)
  have himg_good : (fun e : Set V ↦ V(G) \ e) ''
      {e ∈ E(G) |
        (g '' {v : V(edgeComplement G) | (v : V) ∈ V(G) \ e}).Finite ∧
          k ≤ (g '' {v : V(edgeComplement G) | (v : V) ∈ V(G) \ e}).ncard} =
      {ec ∈ E(edgeComplement G) |
        (g '' {v : V(edgeComplement G) | (v : V) ∈ ec}).Finite ∧
          k ≤ (g '' {v : V(edgeComplement G) | (v : V) ∈ ec}).ncard} := by
    ext ec
    simp only [Set.mem_image, Set.mem_sep_iff, mem_edgeComplement_edgeSet]
    refine ⟨?_, ?_⟩
    · rintro ⟨e, ⟨he, hfin, hcol⟩, rfl⟩
      exact ⟨⟨e, he, rfl⟩, hfin, hcol⟩
    · rintro ⟨⟨e, he, rfl⟩, hfin, hcol⟩
      exact ⟨e, ⟨he, hfin, hcol⟩, rfl⟩
  have hGoodG_ncard : GoodG.ncard =
      {ec ∈ E(edgeComplement G) |
        (g '' {v : V(edgeComplement G) | (v : V) ∈ ec}).Finite ∧
          k ≤ (g '' {v : V(edgeComplement G) | (v : V) ∈ ec}).ncard}.ncard := by
    rw [ncard_sep_edgeSet_eq (fun e ↦
      (g '' {v : V(edgeComplement G) | (v : V) ∈ V(G) \ e}).Finite ∧
        k ≤ (g '' {v : V(edgeComplement G) | (v : V) ∈ V(G) \ e}).ncard),
      ← himg_good, Set.InjOn.ncard_image]
    intro e₁ he₁ e₂ he₂ heq
    dsimp only at heq
    have hs₁ := G.subset_vertexSet_of_mem_edgeSet he₁.1
    have hs₂ := G.subset_vertexSet_of_mem_edgeSet he₂.1
    calc e₁ = V(G) \ (V(G) \ e₁) := (Set.sdiff_sdiff_cancel_left hs₁).symm
      _ = V(G) \ (V(G) \ e₂) := by rw [heq]
      _ = e₂ := Set.sdiff_sdiff_cancel_left hs₂
  have hprod : (GoodG ×ˢ (Set.univ : Set (Fin k → Fin q))).ncard = GoodG.ncard * q ^ k := by
    rw [Set.ncard_prod, Set.ncard_univ, Nat.card_fun]
    simp only [Nat.card_fin]
  rw [hprod, hGoodG_ncard] at hcard_le
  have hreal : ((1 - ε) * (E(G).ncard : ℝ)) * (q ^ k : ℝ) ≤
      (({ec ∈ E(edgeComplement G) |
        (g '' {v : V(edgeComplement G) | (v : V) ∈ ec}).Finite ∧
          k ≤ (g '' {v : V(edgeComplement G) | (v : V) ∈ ec}).ncard}.ncard * q ^ k : ℕ) : ℝ) := by
    rw [← edgeComplement_ncard_edgeSet G, Nat.cast_mul, Nat.cast_pow]
    exact mul_le_mul_of_nonneg_right hg (by positivity)
  rw [Fintype.card_fin, Nat.cast_mul, Nat.cast_pow, ← mul_assoc]
  exact hreal.trans (Nat.cast_le.mpr hcard_le)

/-- The edge complement of $\kappa_{n, n - k}$ is $\kappa_{n, k}$ for $k \leq n$. -/
theorem edgeComplement_completeUniformFin {n k : ℕ} (hkn : k ≤ n) :
    edgeComplement (completeUniformFin n (n - k)) = completeUniformFin n k := by
  ext x
  · simp
  · simp only [mem_edgeComplement_edgeSet, completeUniformFin_vertexSet,
      mem_completeUniformFin_edgeSet]
    refine ⟨?_, fun hx ↦ ?_⟩
    · rintro ⟨e, he, rfl⟩
      rw [Set.ncard_sdiff (Set.subset_univ e) (Set.toFinite _), Set.ncard_univ, Nat.card_fin, he]
      omega
    · refine ⟨Set.univ \ x, ?_, Set.sdiff_sdiff_cancel_left (Set.subset_univ x)⟩
      rw [Set.ncard_sdiff (Set.subset_univ x) (Set.toFinite _), Set.ncard_univ, Nat.card_fin, hx]

/-- **Average-error detection upper bound for complete uniform hypergraphs**:
$r_{\varepsilon,k}(\kappa_{n,n-k}) \leq 2 \lceil k^2 / \varepsilon \rceil = O(k^2 / \varepsilon)$
for all $k \leq n$ with $2 \leq k$ and $0 < \varepsilon < 1$. -/
theorem avgDetectMinAlphabet_completeUniformFin_le {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    avgDetectMinAlphabet (completeUniformFin n (n - k)) ε k ≤
      2 * Nat.ceil ((k : ℝ) ^ 2 / ε) := by
  have hne : E(completeUniformFin n (n - k)).Nonempty := by
    obtain ⟨e, -, he⟩ := Set.exists_subset_card_eq
      (show n - k ≤ (Set.univ : Set (Fin n)).ncard by
        rw [Set.ncard_univ, Nat.card_fin]; omega)
    exact ⟨e, mem_completeUniformFin_edgeSet.mpr he⟩
  have hχ_le : approxKChromaticNumber (edgeComplement (completeUniformFin n (n - k))) ε k ≤
      Nat.ceil ((k : ℝ) ^ 2 / ε) := by
    rw [edgeComplement_completeUniformFin hkn]
    exact approxKChromaticNumber_completeUniformFin_le n k hk2 hε0 hε1.le
  exact (avgDetectMinAlphabet_le_enextPrimePowSubOne_edgeComplement _ hne hε1 k).trans
    (enextPrimePowSubOne_le_two_mul_of_le (one_le_ceil_sq_div hk2 hε0 hε1.le) hχ_le)

end AverageDetectionBounds

section AverageErrorBounds

/-- **Average-error error-correction reduction via `errorLiftHypergraph`**:
$p_{\varepsilon,k}(G^{\mathrm{err}}) \leq [\chi_{\varepsilon,k}(G_0) - 1]_{pp}$ for every nonempty
hypergraph $G_0$ on `Fin n` with $k \geq 1$, $k + k \leq n$, and $0 \leq \varepsilon < 1$. -/
theorem avgErrorMinAlphabet_errorLiftHypergraph_le_enextPrimePowSubOne {n k : ℕ}
    (hkn : k + k ≤ n) (hk1 : 1 ≤ k) (G₀ : Hypergraph (Fin n)) (hne : E(G₀).Nonempty)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    avgErrorMinAlphabet (errorLiftHypergraph n k G₀) ε k ≤
      enextPrimePowSubOne (approxKChromaticNumber G₀ ε k) := by
  classical
  by_cases hχ : approxKChromaticNumber G₀ ε k < ⊤
  swap
  · rw [not_lt, top_le_iff] at hχ
    rw [hχ, enextPrimePowSubOne_top]
    exact le_top
  obtain ⟨χ, hχ_eq, ⟨g, hg⟩, q, hq_le, hq2, C₀, D₀, hD₀⟩ :=
    exists_approxKColoring_and_erasureCode_of_lt_top G₀ ε k hχ
  rw [← hχ_eq, enextPrimePowSubOne_natCast]
  have : Nonempty (Fin q) := ⟨⟨0, by omega⟩⟩
  let a₀ : Fin q := ⟨0, by omega⟩
  let uEq := completeUniformVertexEquiv k (Fin χ)
  let G := errorLiftHypergraph n k G₀
  let C₀' : (Fin k → Fin q) → (V(G₀) → Fin q) := fun m v ↦ C₀ m (uEq.symm (g v))
  let C : (Fin k → Fin q) → (V(G) → Fin q) := fun m x ↦
    Sum.elim
      (fun i : Fin n ↦ if hi : i ∈ V(G₀) then C₀' m ⟨i, hi⟩ else a₀)
      (fun j : Fin (n - k) ↦ if hj : j.1 < k then m ⟨j.1, hj⟩ else a₀)
      x.1
  let GoodE₀ : Set (Set (Fin n)) :=
    {e₀ ∈ E(G₀) | (g '' {v : V(G₀) | (v : Fin n) ∈ e₀}).Finite ∧
      k ≤ (g '' {v : V(G₀) | (v : Fin n) ∈ e₀}).ncard}
  have hE₀_fin : E(G₀).Finite := G₀.finite_edgeSet_of_finite_vertexSet (Set.toFinite V(G₀))
  have hE₀_pos : (0 : ℝ) < (E(G₀).ncard : ℝ) :=
    Nat.cast_pos.mpr ((Set.ncard_pos hE₀_fin).mpr hne)
  have hgood₀_pos : (0 : ℝ) < (GoodE₀.ncard : ℝ) :=
    (mul_pos (sub_pos.mpr hε1) hE₀_pos).trans_le hg
  have hgood₀_ne : GoodE₀.Nonempty :=
    Set.nonempty_of_ncard_ne_zero (Nat.cast_pos.mp hgood₀_pos).ne'
  obtain ⟨e_base, he_base⟩ := hgood₀_ne
  let S_good : Set (Set (Fin n ⊕ Fin (n - k))) :=
    insert (Set.range Sum.inr) ((fun e₀ ↦ Sum.inl '' (Set.univ \ e₀)) '' GoodE₀)
  have hS_sub : S_good ⊆ E(G) := by
    rintro e (rfl | ⟨e₀, he₀, rfl⟩)
    · rw [mem_errorLiftHypergraph_edgeSet]; exact Or.inl rfl
    · rw [mem_errorLiftHypergraph_edgeSet]; exact Or.inr ⟨e₀, he₀.1, rfl⟩
  have hinj_e₀ : ∀ e₀ ∈ GoodE₀, ∀ m₁ m₂ : Fin k → Fin q,
      (∀ i ∈ e₀, C m₁ ⟨Sum.inl i, trivial⟩ = C m₂ ⟨Sum.inl i, trivial⟩) → m₁ = m₂ := by
    intro e₀ he₀ m₁ m₂ hagree
    obtain ⟨f, hf_sub, hf_card⟩ := Set.exists_subset_card_eq he₀.2.2
    have hf_edge : f ∈ E(completeUniformFin χ k) := mem_completeUniformFin_edgeSet.mpr hf_card
    have hw : erasureWord (completeUniformFin χ k) f (C₀ m₁) =
        erasureWord (completeUniformFin χ k) f (C₀ m₂) := by
      rw [erasureWord_eq_iff]
      intro u hu
      obtain ⟨v, hv_e₀, hgv⟩ := hf_sub hu
      have hu_eq : uEq.symm (g v) = u := Subtype.ext hgv
      have hC_eq := hagree (v : Fin n) hv_e₀
      dsimp only [C, Sum.elim_inl] at hC_eq
      split_ifs at hC_eq with h_ok
      · dsimp only [C₀'] at hC_eq
        rwa [hu_eq] at hC_eq
      · exact absurd v.2 h_ok
    rw [← hD₀ f hf_edge m₁, hw, hD₀ f hf_edge m₂]
  have hdisj : ∀ e₁ ∈ S_good, ∀ e₂ ∈ S_good, ∀ (m₁ m₂ : Fin k → Fin q) (v₁ v₂ : V(G) → Fin q),
      overwriteWord G e₁ (C m₁) v₁ = overwriteWord G e₂ (C m₂) v₂ → m₁ = m₂ := by
    intro e₁ he₁ e₂ he₂ m₁ m₂ v₁ v₂ heq
    have h_inl_agree : ∀ e₀ : Set (Fin n),
        (∀ i ∈ e₀, Sum.inl i ∉ e₁ ∧ Sum.inl i ∉ e₂) →
        ∀ i ∈ e₀, C m₁ ⟨Sum.inl i, trivial⟩ = C m₂ ⟨Sum.inl i, trivial⟩ := by
      intro e₀ hnot i hi
      have h1 := overwriteWord_of_notMem (G := G) (C m₁) v₁ (i := ⟨Sum.inl i, trivial⟩)
        (hnot i hi).1
      have h2 := overwriteWord_of_notMem (G := G) (C m₂) v₂ (i := ⟨Sum.inl i, trivial⟩)
        (hnot i hi).2
      exact h1.symm.trans ((congrFun heq ⟨Sum.inl i, trivial⟩).trans h2)
    rcases he₁ with rfl | ⟨e₀₁, he₀₁, rfl⟩ <;> rcases he₂ with rfl | ⟨e₀₂, he₀₂, rfl⟩
    · refine hinj_e₀ e_base he_base m₁ m₂ (h_inl_agree e_base fun i _ ↦ ?_)
      constructor <;> rintro ⟨j, hj⟩ <;> cases hj
    · refine hinj_e₀ e₀₂ he₀₂ m₁ m₂ (h_inl_agree e₀₂ fun i hi ↦ ?_)
      refine ⟨?_, ?_⟩
      · rintro ⟨j, hj⟩; cases hj
      · rintro ⟨i', hi', h_eq⟩; cases h_eq; exact hi'.2 hi
    · refine hinj_e₀ e₀₁ he₀₁ m₁ m₂ (h_inl_agree e₀₁ fun i hi ↦ ?_)
      refine ⟨?_, ?_⟩
      · rintro ⟨i', hi', h_eq⟩; cases h_eq; exact hi'.2 hi
      · rintro ⟨j, hj⟩; cases hj
    · ext r
      let j : Fin (n - k) := ⟨r.1, by omega⟩
      have hj₁ : (Sum.inr j : Fin n ⊕ Fin (n - k)) ∉ Sum.inl '' (Set.univ \ e₀₁) := by
        rintro ⟨i, _, h_eq⟩; cases h_eq
      have hj₂ : (Sum.inr j : Fin n ⊕ Fin (n - k)) ∉ Sum.inl '' (Set.univ \ e₀₂) := by
        rintro ⟨i, _, h_eq⟩; cases h_eq
      have hcongr := congrFun heq ⟨Sum.inr j, trivial⟩
      rw [overwriteWord_of_notMem (G := G) (C m₁) v₁ (i := ⟨Sum.inr j, trivial⟩) hj₁,
        overwriteWord_of_notMem (G := G) (C m₂) v₂ (i := ⟨Sum.inr j, trivial⟩) hj₂] at hcongr
      dsimp only [C, Sum.elim_inr] at hcongr
      split_ifs at hcongr with h_ok
      · exact congrArg Fin.val hcongr
      · exact absurd r.2 h_ok
  let D : (V(G) → Fin q) → (Fin k → Fin q) := fun y ↦
    Classical.epsilon (fun m : Fin k → Fin q ↦
      ∃ e ∈ S_good, ∃ v : V(G) → Fin q, y = overwriteWord G e (C m) v)
  have hdec : ∀ e ∈ S_good, ∀ (m : Fin k → Fin q) (v : V(G) → Fin q),
      D (overwriteWord G e (C m) v) = m := by
    intro e he m v
    obtain ⟨e', he', v', heq⟩ := Classical.epsilon_spec
      (p := fun m' : Fin k → Fin q ↦ ∃ e' ∈ S_good, ∃ v' : V(G) → Fin q,
        overwriteWord G e (C m) v = overwriteWord G e' (C m') v')
      ⟨m, e, he, v, rfl⟩
    exact (hdisj e he e' he' m _ v v' heq).symm
  refine avgErrorMinAlphabet_le_natCast_iff.mpr ⟨q, hq_le, hq2, C, D, ?_⟩
  let S_sub : Set E(G) := {e : E(G) | e.1 ∈ S_good}
  have hsub : S_sub ×ˢ (Set.univ : Set (Fin k → Fin q)) ⊆
      {p : E(G) × (Fin k → Fin q) |
        ∀ v : V(G) → Fin q, D (overwriteWord G p.1.1 (C p.2) v) = p.2} := by
    rintro ⟨e, m⟩ ⟨he_good, -⟩ v
    exact hdec e.1 he_good m v
  have hE_fin : E(G).Finite := G.finite_edgeSet_of_finite_vertexSet (Set.toFinite V(G))
  have : Finite E(G) := hE_fin.to_subtype
  have hcard_le : (S_sub ×ˢ (Set.univ : Set (Fin k → Fin q))).ncard ≤
      ({p : E(G) × (Fin k → Fin q) |
        ∀ v : V(G) → Fin q, D (overwriteWord G p.1.1 (C p.2) v) = p.2}).ncard :=
    Set.ncard_le_ncard hsub (Set.toFinite _)
  have himg_S : (Subtype.val : E(G) → Set (Fin n ⊕ Fin (n - k))) '' S_sub = S_good := by
    ext e
    simp only [Set.mem_image, Set.mem_ofPred_eq, Subtype.exists, S_sub]
    exact ⟨fun ⟨_, _, heS, rfl⟩ ↦ heS, fun heS ↦ ⟨e, hS_sub heS, heS, rfl⟩⟩
  have hS_sub_ncard : S_sub.ncard = S_good.ncard := by
    rw [← himg_S, Set.ncard_image_of_injective _ Subtype.val_injective]
  have hprod : (S_sub ×ˢ (Set.univ : Set (Fin k → Fin q))).ncard = S_good.ncard * q ^ k := by
    rw [Set.ncard_prod, hS_sub_ncard, Set.ncard_univ, Nat.card_fun]
    simp only [Nat.card_fin]
  rw [hprod] at hcard_le
  have hinj_map : Function.Injective
      (fun e₀ : Set (Fin n) ↦ (Sum.inl '' (Set.univ \ e₀) : Set (Fin n ⊕ Fin (n - k)))) := by
    intro e₁ e₂ heq
    have hdiff : Set.univ \ e₁ = Set.univ \ e₂ :=
      Set.image_injective.mpr Sum.inl_injective heq
    calc e₁ = Set.univ \ (Set.univ \ e₁) :=
          (Set.sdiff_sdiff_cancel_left (Set.subset_univ _)).symm
      _ = Set.univ \ (Set.univ \ e₂) := by rw [hdiff]
      _ = e₂ := Set.sdiff_sdiff_cancel_left (Set.subset_univ _)
  have hnot_mem : ∀ T : Set (Set (Fin n)),
      (Set.range (Sum.inr : Fin (n - k) → Fin n ⊕ Fin (n - k))) ∉
        (fun e₀ : Set (Fin n) ↦
          (Sum.inl '' (Set.univ \ e₀) : Set (Fin n ⊕ Fin (n - k)))) '' T := by
    rintro T ⟨e₀, -, heq⟩
    have hmem : (Sum.inr ⟨0, by omega⟩ : Fin n ⊕ Fin (n - k)) ∈ Set.range Sum.inr :=
      ⟨⟨0, by omega⟩, rfl⟩
    rw [← heq] at hmem
    obtain ⟨i, -, hi⟩ := hmem
    cases hi
  have hE_eq : E(G) =
      insert (Set.range Sum.inr)
        ((fun e₀ : Set (Fin n) ↦ Sum.inl '' (Set.univ \ e₀)) '' E(G₀)) := by
    ext e
    dsimp only [G]
    rw [mem_errorLiftHypergraph_edgeSet]
    simp only [Set.mem_insert_iff, Set.mem_image]
    exact or_congr_right (exists_congr fun _ ↦ and_congr_right fun _ ↦ eq_comm)
  have hE_ncard : E(G).ncard = E(G₀).ncard + 1 := by
    rw [hE_eq, Set.ncard_insert_of_notMem (hnot_mem E(G₀)) (hE₀_fin.image _),
      Set.ncard_image_of_injective _ hinj_map]
  have hGoodE₀_fin : GoodE₀.Finite := hE₀_fin.subset fun _ h ↦ h.1
  have hS_good_ncard : S_good.ncard = GoodE₀.ncard + 1 := by
    rw [Set.ncard_insert_of_notMem (hnot_mem GoodE₀) (hGoodE₀_fin.image _),
      Set.ncard_image_of_injective _ hinj_map]
  have hreal : ((1 - ε) * (E(G).ncard : ℝ)) * (q ^ k : ℝ) ≤
      ((S_good.ncard * q ^ k : ℕ) : ℝ) := by
    rw [hE_ncard, hS_good_ncard]
    push_cast
    have h1 : (1 - ε) * ((E(G₀).ncard : ℝ) + 1) ≤ (GoodE₀.ncard : ℝ) + 1 := by
      have hg' : (1 - ε) * (E(G₀).ncard : ℝ) ≤ (GoodE₀.ncard : ℝ) := hg
      rw [mul_add, mul_one]
      linarith [hg', hε0]
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  rw [isAvgErrorCodeScheme_def, Fintype.card_fin, Nat.cast_mul, Nat.cast_pow, ← mul_assoc]
  exact hreal.trans (Nat.cast_le.mpr hcard_le)

/-- **Average-error error-correction upper bound for lifted complete uniform hypergraphs**:
$p_{\varepsilon,k}(G^{\mathrm{err}}) \leq 2 \lceil k^2 / \varepsilon \rceil$
(i.e. $O(k^2 / \varepsilon)$) for $G_0 = \kappa_{n,k}$ (`2 ≤ k`, `k + k ≤ n`, `0 < ε ≤ 1`). -/
theorem avgErrorMinAlphabet_errorLiftHypergraph_completeUniformFin_le {n k : ℕ}
    (hk2 : 2 ≤ k) (hkn : k + k ≤ n) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    avgErrorMinAlphabet (errorLiftHypergraph n k (completeUniformFin n k)) ε k ≤
      2 * Nat.ceil ((k : ℝ) ^ 2 / ε) := by
  have hm1 : 1 ≤ Nat.ceil ((k : ℝ) ^ 2 / ε) := one_le_ceil_sq_div hk2 hε0 hε1
  rcases eq_or_lt_of_le hε1 with hε_eq | hε_lt
  · have hcast : (2 : ℕ∞) * (Nat.ceil ((k : ℝ) ^ 2 / ε) : ℕ∞) =
        ((2 * Nat.ceil ((k : ℝ) ^ 2 / ε) : ℕ) : ℕ∞) := by norm_cast
    change avgErrorMinAlphabet (errorLiftHypergraph n k (completeUniformFin n k)) ε k ≤
      (2 : ℕ∞) * (Nat.ceil ((k : ℝ) ^ 2 / ε) : ℕ∞)
    rw [hcast]
    refine avgErrorMinAlphabet_le_natCast_iff.mpr
      ⟨2, by omega, le_rfl, fun _ _ ↦ (0 : Fin 2), fun _ _ ↦ (0 : Fin 2), ?_⟩
    rw [isAvgErrorCodeScheme_def, hε_eq, sub_self, zero_mul]
    exact Nat.cast_nonneg _
  · have hne : E(completeUniformFin n k).Nonempty := by
      obtain ⟨e, -, he⟩ := Set.exists_subset_card_eq
        (show k ≤ (Set.univ : Set (Fin n)).ncard by
          rw [Set.ncard_univ, Nat.card_fin]; omega)
      exact ⟨e, mem_completeUniformFin_edgeSet.mpr he⟩
    have hχ_le := approxKChromaticNumber_completeUniformFin_le n k hk2 hε0 hε1
    exact (avgErrorMinAlphabet_errorLiftHypergraph_le_enextPrimePowSubOne
      hkn (by omega) _ hne hε0.le hε_lt).trans
      (enextPrimePowSubOne_le_two_mul_of_le hm1 hχ_le)

end AverageErrorBounds

end Papers.arxiv_2102_02608
