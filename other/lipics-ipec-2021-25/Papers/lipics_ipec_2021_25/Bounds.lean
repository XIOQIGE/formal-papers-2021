module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Razgon, "Classification of OBDD Size for
   Monotone 2-CNFs", lipics-ipec-2021-25, DOI: https://doi.org/10.4230/LIPIcs.IPEC.2021.25.
   Original paper copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.lipics_ipec_2021_25.Width

import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith

/-!
# Combinatorial Trace Bound and OBDD Size Bounds in Terms of `lu(G)`

This module formalizes Section 4 of the source paper:

* **Claim 12** (`exists_ssubset_enables_of_not_enables`): individual-trace reduction for
  independent subsets `S ⊆ U` when `V \ U` is independent.
* **Claim 13** (`exists_subset_enables_eq_trace`): every independent subset `S ⊆ U` has a subset
  `S' ⊆ S` enabling an induced `(U, V \ U)`-matching with the same trace.
* **Theorem 11** (`card_traces_le_pow`): if `V \ U` is independent and `V` is nonempty, then
  `|TRACES_G(U)| ≤ |V|^(r + 1)` where `r` is the maximum induced `(U, V \ U)`-matching size.
* **Theorem 14** (`obddSize_bounds_of_luMimWidth`): for every finite graph `G`,
  `2 ^ lu(G) ≤ obddSize (φ(G)) ≤ |V| ^ (4 * lu(G))`.

## Main results

* `Papers.«lipics-ipec-2021-25».exists_ssubset_enables_of_not_enables`: Claim 12.
* `Papers.«lipics-ipec-2021-25».exists_subset_enables_eq_trace`: Claim 13.
* `Papers.«lipics-ipec-2021-25».card_traces_le_pow`: Theorem 11.
* `Papers.«lipics-ipec-2021-25».two_pow_luMimWidth_le_obddSize`: Theorem 14 (lower bound).
* `Papers.«lipics-ipec-2021-25».obddSize_le_card_pow_four_mul_luMimWidth`: Theorem 14 (upper bound).
* `Papers.«lipics-ipec-2021-25».obddSize_bounds_of_luMimWidth`: Theorem 14 (combined).
-/

public section

namespace Papers.lipics_ipec_2021_25

section Claims12And13

variable {V : Type*} [Fintype V]

/-- Individual-trace step: if `V \ U` is independent and `S ∈ ISET_G(U)` does not enable an
induced `(U, V \ U)`-matching, then some vertex `u' ∈ S` has empty individual trace, so
`trace G U (S.erase u') = trace G U S`. -/
private theorem exists_erase_trace_eq_of_not_enables [DecidableEq V] {G : SimpleGraph V}
    {U S : Finset V} (hV : ∀ u v : V, u ∉ U → v ∉ U → ¬ G.Adj u v)
    (hS : S ∈ isets G U) (hnot : ¬ EnablesInducedMatching G U S) :
    ∃ u' ∈ S, trace G U (S.erase u') = trace G U S := by
  classical
  by_contra hall
  push Not at hall
  have hpriv : ∀ u' ∈ S, ∃ v : V, v ∈ trace G U S ∧ v ∉ trace G U (S.erase u') := by
    intro u' hu'
    have hsub : trace G U (S.erase u') ⊆ trace G U S := trace_mono (Finset.erase_subset u' S)
    have hssub : trace G U (S.erase u') ⊂ trace G U S :=
      Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hall u' hu'⟩
    exact Finset.exists_of_ssubset hssub
  let mate : V → V := fun u' =>
    if h : u' ∈ S then (hpriv u' h).choose else u'
  have hmate_mem : ∀ u' (h : u' ∈ S), mate u' ∈ trace G U S := fun u' h => by
    rw [show mate u' = (hpriv u' h).choose from dite_eq_left h]
    exact (hpriv u' h).choose_spec.1
  have hmate_not : ∀ u' (h : u' ∈ S), mate u' ∉ trace G U (S.erase u') := fun u' h => by
    rw [show mate u' = (hpriv u' h).choose from dite_eq_left h]
    exact (hpriv u' h).choose_spec.2
  have hmate_out : ∀ u' ∈ S, mate u' ∉ U := fun u' hu' =>
    (mem_trace.mp (hmate_mem u' hu')).1
  have hmate_adj : ∀ u' ∈ S, G.Adj u' (mate u') := by
    intro u' hu'
    obtain ⟨hvU, w, hwS, hwv⟩ := mem_trace.mp (hmate_mem u' hu')
    by_cases hwu : w = u'
    · exact hwu ▸ hwv
    · exfalso
      exact hmate_not u' hu' (mem_trace.mpr ⟨hvU, w, Finset.mem_erase.mpr ⟨hwu, hwS⟩, hwv⟩)
  have hmate_nadj : ∀ u₁ ∈ S, ∀ u₂ ∈ S, u₁ ≠ u₂ → ¬ G.Adj u₁ (mate u₂) := by
    intro u₁ hu₁ u₂ hu₂ hne hadj
    exact hmate_not u₂ hu₂
      (mem_trace.mpr ⟨hmate_out u₂ hu₂, u₁, Finset.mem_erase.mpr ⟨hne, hu₁⟩, hadj⟩)
  have hmate_inj : ∀ u₁ ∈ S, ∀ u₂ ∈ S, mate u₁ = mate u₂ → u₁ = u₂ := by
    intro u₁ hu₁ u₂ hu₂ heq
    by_contra hne
    have hadj : G.Adj u₁ (mate u₂) := heq ▸ hmate_adj u₁ hu₁
    exact hmate_nadj u₁ hu₁ u₂ hu₂ hne hadj
  let M : Finset (Sym2 V) := S.image fun u' => s(u', mate u')
  have hM : IsCutInducedMatching G U M := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro e he
      obtain ⟨u', hu', rfl⟩ := Finset.mem_image.mp he
      exact hmate_adj u' hu'
    · intro e₁ he₁ e₂ he₂ hne x hx y hy
      obtain ⟨u₁, hu₁, rfl⟩ := Finset.mem_image.mp he₁
      obtain ⟨u₂, hu₂, rfl⟩ := Finset.mem_image.mp he₂
      have hu_ne : u₁ ≠ u₂ := fun h => hne (by subst h; rfl)
      have hSsub := (mem_isets.mp hS).1
      have hSind := (mem_isets.mp hS).2
      rcases Sym2.mem_iff.mp hx with hx | hx <;> rcases Sym2.mem_iff.mp hy with hy | hy
      · rw [hx, hy]
        exact ⟨hu_ne, hSind u₁ hu₁ u₂ hu₂⟩
      · rw [hx, hy]
        exact ⟨fun h => hmate_out u₂ hu₂ (h ▸ hSsub hu₁), hmate_nadj u₁ hu₁ u₂ hu₂ hu_ne⟩
      · rw [hx, hy]
        exact ⟨fun h => hmate_out u₁ hu₁ (h.symm ▸ hSsub hu₂),
          fun hadj => hmate_nadj u₂ hu₂ u₁ hu₁ hu_ne.symm hadj.symm⟩
      · rw [hx, hy]
        exact ⟨fun h => hu_ne (hmate_inj u₁ hu₁ u₂ hu₂ h),
          hV _ _ (hmate_out u₁ hu₁) (hmate_out u₂ hu₂)⟩
    · intro e he
      obtain ⟨u', hu', rfl⟩ := Finset.mem_image.mp he
      exact ⟨u', (mem_isets.mp hS).1 hu', mate u', hmate_out u' hu', rfl⟩
  have hleft : matchingLeftEnds U M = S := by
    ext x
    rw [mem_matchingLeftEnds]
    constructor
    · rintro ⟨hxU, e, he, hxe⟩
      obtain ⟨u', hu', rfl⟩ := Finset.mem_image.mp he
      rcases Sym2.mem_iff.mp hxe with rfl | rfl
      · exact hu'
      · exact absurd hxU (hmate_out u' hu')
    · intro hxS
      exact ⟨(mem_isets.mp hS).1 hxS, s(x, mate x),
        Finset.mem_image_of_mem _ hxS, by simp⟩
  exact hnot ⟨hS, M, hM, hleft⟩

/-- **Claim 12**: Suppose `V \ U` is independent in `G`, `S ⊆ U` is independent, `u ∈ S`,
`S \ {u}` enables an induced `(U, V \ U)`-matching, and `S` does not. Then there exists a strict
subset `S' ⊂ S` enabling an induced `(U, V \ U)`-matching with the same trace as `S`. -/
theorem exists_ssubset_enables_of_not_enables [DecidableEq V] {G : SimpleGraph V}
    {U S : Finset V} {u : V}
    (hV : ∀ x y : V, x ∉ U → y ∉ U → ¬ G.Adj x y)
    (hS : S ∈ isets G U) (hu : u ∈ S)
    (hSu : EnablesInducedMatching G U (S.erase u))
    (hnot : ¬ EnablesInducedMatching G U S) :
    ∃ S' : Finset V, S' ⊂ S ∧ EnablesInducedMatching G U S' ∧
      trace G U S' = trace G U S := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | _ n ih =>
    obtain ⟨u', hu', htr⟩ := exists_erase_trace_eq_of_not_enables hV hS hnot
    have hssub : S.erase u' ⊂ S := Finset.erase_ssubset hu'
    by_cases hen : EnablesInducedMatching G U (S.erase u')
    · exact ⟨S.erase u', hssub, hen, htr⟩
    · have hne : u ≠ u' := by
        rintro rfl
        exact hen hSu
      have hS' : S.erase u' ∈ isets G U := by
        rw [mem_isets] at hS ⊢
        exact ⟨(Finset.erase_subset u' S).trans hS.1,
          fun a ha b hb => hS.2 a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb)⟩
      have hu'mem : u ∈ S.erase u' := Finset.mem_erase.mpr ⟨hne, hu⟩
      have hsub_en : EnablesInducedMatching G U ((S.erase u').erase u) := by
        refine hSu.subset ?_
        intro x hx
        rw [Finset.mem_erase] at hx ⊢
        exact ⟨hx.1, Finset.mem_of_mem_erase hx.2⟩
      have hcard : (S.erase u').card < n := hn ▸ Finset.card_lt_card hssub
      obtain ⟨S'', hS''sub, hS''en, hS''tr⟩ := ih _ hcard hS' hu'mem hsub_en hen rfl
      exact ⟨S'', hS''sub.trans hssub, hS''en, hS''tr.trans htr⟩

/-- **Claim 13**: Suppose `V \ U` is independent in `G`. For every independent subset `S ⊆ U`,
there exists a subset `S' ⊆ S` enabling an induced `(U, V \ U)`-matching with
`trace G U S' = trace G U S`. -/
theorem exists_subset_enables_eq_trace {G : SimpleGraph V} {U S : Finset V}
    (hV : ∀ x y : V, x ∉ U → y ∉ U → ¬ G.Adj x y)
    (hS : S ∈ isets G U) :
    ∃ S' : Finset V, S' ⊆ S ∧ EnablesInducedMatching G U S' ∧
      trace G U S' = trace G U S := by
  classical
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | _ n ih =>
    by_cases hen : EnablesInducedMatching G U S
    · exact ⟨S, Finset.Subset.refl S, hen, rfl⟩
    · obtain ⟨u', hu', htr⟩ := exists_erase_trace_eq_of_not_enables hV hS hen
      have hssub : S.erase u' ⊂ S := Finset.erase_ssubset hu'
      have hS' : S.erase u' ∈ isets G U := by
        rw [mem_isets] at hS ⊢
        exact ⟨(Finset.erase_subset u' S).trans hS.1,
          fun a ha b hb => hS.2 a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb)⟩
      obtain ⟨S', hS'sub, hS'en, hS'tr⟩ := ih _ (hn ▸ Finset.card_lt_card hssub) hS' rfl
      exact ⟨S', hS'sub.trans (Finset.erase_subset u' S), hS'en, hS'tr.trans htr⟩

end Claims12And13

section Theorem11AndTheorem14

private theorem descFactorial_le_pow (n k : ℕ) : n.descFactorial k ≤ n ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.descFactorial_succ, pow_succ']
    exact Nat.mul_le_mul (Nat.sub_le n k) ih

private theorem choose_le_pow (n k : ℕ) : n.choose k ≤ n ^ k := by
  have h1 : n.choose k ≤ k.factorial * n.choose k :=
    Nat.le_mul_of_pos_left _ (Nat.factorial_pos k)
  rw [← Nat.descFactorial_eq_factorial_mul_choose] at h1
  exact h1.trans (descFactorial_le_pow n k)

private theorem sum_choose_le_pow {n : ℕ} (hn : 2 ≤ n) (r : ℕ) :
    ∑ k ∈ Finset.range (r + 1), n.choose k ≤ n ^ (r + 1) := by
  induction r with
  | zero =>
    simp
    omega
  | succ r ih =>
    rw [Finset.sum_range_succ]
    have hch : n.choose (r + 1) ≤ n ^ (r + 1) := choose_le_pow n (r + 1)
    calc
      ∑ k ∈ Finset.range (r + 1), n.choose k + n.choose (r + 1)
          ≤ n ^ (r + 1) + n ^ (r + 1) := Nat.add_le_add ih hch
      _ = 2 * n ^ (r + 1) := by ring
      _ ≤ n * n ^ (r + 1) := Nat.mul_le_mul_right _ hn
      _ = n ^ (r + 2) := by ring

variable {V : Type*} [Fintype V]

/-- **Theorem 11**: Let `U ⊆ V(G)` such that `V(G) \ U` is independent in `G`, and assume `V` is
nonempty. Then `|TRACES_G(U)| ≤ |V| ^ (r + 1)` where `r` is the maximum size of an induced
`(U, V \ U)`-matching of `G`. -/
theorem card_traces_le_pow [Nonempty V] (G : SimpleGraph V) (U : Finset V)
    (hV : ∀ x y : V, x ∉ U → y ∉ U → ¬ G.Adj x y) :
    (traces G U).card ≤ (Fintype.card V) ^ (maxCutInducedMatching G U + 1) := by
  classical
  set r := maxCutInducedMatching G U
  set n := Fintype.card V
  have hn1 : 1 ≤ n := Fintype.card_pos
  have hsub : traces G U ⊆
      ((Finset.univ : Finset V).powerset.filter fun S => S.card ≤ r).image (trace G U) := by
    intro T hT
    obtain ⟨S, hS, rfl⟩ := mem_traces.mp hT
    obtain ⟨S', _, hS'en, hS'tr⟩ := exists_subset_enables_eq_trace hV hS
    obtain ⟨_, M, hM, rfl⟩ := hS'en
    refine Finset.mem_image.mpr ⟨matchingLeftEnds U M, ?_, hS'tr⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
    rw [card_matchingLeftEnds hM]
    exact le_maxCutInducedMatching_of_matching hM
  have hcard_le : (traces G U).card ≤
      ((Finset.univ : Finset V).powerset.filter fun S => S.card ≤ r).card :=
    (Finset.card_le_card hsub).trans Finset.card_image_le
  have hfilter_eq :
      ((Finset.univ : Finset V).powerset.filter fun S => S.card ≤ r).card =
        ∑ k ∈ Finset.range (r + 1), n.choose k := by
    have hbi : (Finset.univ : Finset V).powerset.filter (fun S => S.card ≤ r) =
        (Finset.range (r + 1)).biUnion (fun k => (Finset.univ : Finset V).powersetCard k) := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
        Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard, Nat.lt_succ_iff]
      exact ⟨fun h => ⟨S.card, h, rfl⟩, fun ⟨k, hk, hcard⟩ => hcard ▸ hk⟩
    rw [hbi, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.card_powersetCard, Finset.card_univ]
    · intro i _ j _ hij
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro S hi hj
      rw [Finset.mem_powersetCard] at hi hj
      exact hij (hi.2.symm.trans hj.2)
  rcases Nat.eq_or_lt_of_le hn1 with hn_eq | hn_gt
  · have hr0 : r = 0 := by
      rw [← Nat.le_zero, maxCutInducedMatching_le_iff]
      intro M hM
      rw [Nat.le_zero, Finset.card_eq_zero]
      ext e
      simp only [Finset.notMem_empty, iff_false]
      intro he
      obtain ⟨u, hu, v, hv, _⟩ := hM.2 e he
      have huv : u ≠ v := fun h => hv (h ▸ hu)
      have hcard2 : 2 ≤ Fintype.card V := by
        have hpair : ({u, v} : Finset V).card = 2 := Finset.card_pair huv
        exact hpair ▸ Finset.card_le_univ _
      omega
    rw [hr0, ← hn_eq]
    calc
      (traces G U).card ≤ ∑ k ∈ Finset.range 1, (1 : ℕ).choose k := by
        rw [hfilter_eq, hr0, ← hn_eq] at hcard_le
        exact hcard_le
      _ = 1 ^ (0 + 1) := by simp
  · exact hcard_le.trans (hfilter_eq ▸ sum_choose_le_pow hn_gt r)

/-- Any induced `(U, V \ U)`-matching of `G^U` of size `k` yields at least `2 ^ k` distinct traces
in `TRACES_G(U)`. -/
theorem two_pow_card_le_card_traces_of_matching {G : SimpleGraph V} {U : Finset V}
    {M : Finset (Sym2 V)} (hM : IsCutInducedMatching (upperSubgraph G U) U M) :
    2 ^ M.card ≤ (traces G U).card := by
  classical
  set S₀ := matchingLeftEnds U M
  have hS₀_isets : S₀ ∈ isets G U := by
    have h := matchingLeftEnds_mem_isets hM
    rw [mem_isets] at h ⊢
    exact ⟨h.1, fun u hu v hv hadj => h.2 u hu v hv ⟨hadj, Or.inl (h.1 hu)⟩⟩
  have hpow_sub : S₀.powerset.image (trace G U) ⊆ traces G U := by
    intro T hT
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hT
    rw [Finset.mem_powerset] at hS
    refine mem_traces.mpr ⟨S, ?_, rfl⟩
    rw [mem_isets] at hS₀_isets ⊢
    exact ⟨hS.trans hS₀_isets.1, fun u hu v hv => hS₀_isets.2 u (hS hu) v (hS hv)⟩
  have hinj : Set.InjOn (trace G U) (S₀.powerset : Set (Finset V)) := by
    intro S₁ hS₁ S₂ hS₂ htr
    rw [Finset.mem_coe, Finset.mem_powerset] at hS₁ hS₂
    ext u
    have hmem_iff : ∀ S ⊆ S₀, u ∈ S₀ →
        (∃ v, v ∉ U ∧ G.Adj u v ∧ ∀ u' ∈ S₀, u' ≠ u → ¬ G.Adj u' v) →
        (u ∈ S ↔ ∃ v, v ∉ U ∧ G.Adj u v ∧ (∀ u' ∈ S₀, u' ≠ u → ¬ G.Adj u' v) ∧
          v ∈ trace G U S) := by
      intro S hSS₀ _ ⟨v, hvU, huv, huniq⟩
      constructor
      · intro huS
        exact ⟨v, hvU, huv, huniq, mem_trace.mpr ⟨hvU, u, huS, huv⟩⟩
      · rintro ⟨w, _, _, huniq', hw⟩
        obtain ⟨_, u', hu'S, hu'w⟩ := mem_trace.mp hw
        by_cases h : u' = u
        · exact h ▸ hu'S
        · exfalso
          exact huniq' u' (hSS₀ hu'S) h hu'w
    by_cases hu : u ∈ S₀
    · obtain ⟨huU, e, heM, hue⟩ := mem_matchingLeftEnds.mp hu
      obtain ⟨a, haU, b, hbU, rfl⟩ := hM.2 e heM
      have hua : u = a := by
        rcases Sym2.mem_iff.mp hue with rfl | rfl
        · rfl
        · exact absurd huU hbU
      subst hua
      have hab : G.Adj u b := (hM.1.1 s(u, b) heM).1
      have huniq : ∀ u' ∈ S₀, u' ≠ u → ¬ G.Adj u' b := by
        intro u' hu' hne hadj
        obtain ⟨hu'U, e', he'M, hu'e'⟩ := mem_matchingLeftEnds.mp hu'
        have hee' : e' ≠ s(u, b) := by
          rintro rfl
          rcases Sym2.mem_iff.mp hu'e' with rfl | rfl
          · exact hne rfl
          · exact hbU hu'U
        exact (hM.1.2 he'M heM hee' hu'e' (by simp)).2 ⟨hadj, Or.inl hu'U⟩
      have hex : ∃ v, v ∉ U ∧ G.Adj u v ∧ ∀ u' ∈ S₀, u' ≠ u → ¬ G.Adj u' v :=
        ⟨b, hbU, hab, huniq⟩
      rw [hmem_iff S₁ hS₁ hu hex, hmem_iff S₂ hS₂ hu hex, htr]
    · exact ⟨fun h => absurd (hS₁ h) hu, fun h => absurd (hS₂ h) hu⟩
  calc
    2 ^ M.card = 2 ^ S₀.card := by rw [card_matchingLeftEnds hM]
    _ = S₀.powerset.card := (Finset.card_powerset S₀).symm
    _ = (S₀.powerset.image (trace G U)).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (traces G U).card := Finset.card_le_card hpow_sub

/-- **Theorem 14 (lower bound)**: `2 ^ lu(G) ≤ obddSize (φ(G))`. -/
theorem two_pow_luMimWidth_le_obddSize (G : SimpleGraph V) :
    2 ^ luMimWidth G ≤ obddSize (monotoneTwoCNFFn G) := by
  classical
  refine obddSize_ge_of_forall_perm fun π => ?_
  obtain ⟨k, hk, hpk⟩ := exists_prefix_le_permWidth (upperSubgraph G) π
  refine ⟨k, hk, ?_⟩
  rw [card_satResiduals_eq_card_traces]
  obtain ⟨M, hM, hMcard⟩ := exists_maxCutInducedMatching (upperSubgraph G (prefixSet π k))
    (prefixSet π k)
  have hle : luMimWidth G ≤ M.card := by
    rw [hMcard, ← hpk]
    exact luMimWidth_le_permWidth G π
  exact (Nat.pow_le_pow_right (by omega) hle).trans (two_pow_card_le_card_traces_of_matching hM)

/-- **Theorem 14 (upper bound)**: `obddSize (φ(G)) ≤ |V| ^ (4 * lu(G))`. -/
theorem obddSize_le_card_pow_four_mul_luMimWidth (G : SimpleGraph V) :
    obddSize (monotoneTwoCNFFn G) ≤ (Fintype.card V) ^ (4 * luMimWidth G) := by
  classical
  by_cases hbot : G = ⊥
  · have hfn : monotoneTwoCNFFn G = fun _ => true := by
      funext x
      rw [monotoneTwoCNFFn_eq_true_iff]
      intro u v huv
      rw [hbot] at huv
      exact False.elim huv
    have hlu0 : luMimWidth G = 0 := by
      rw [← Nat.le_zero]
      refine (luMimWidth_le_permWidth G (Fintype.equivFin V).symm).trans ?_
      rw [permWidth_le_iff]
      intro i _
      rw [maxCutInducedMatching_le_iff]
      intro M hM
      rw [Nat.le_zero, Finset.card_eq_zero]
      ext e
      simp only [Finset.notMem_empty, iff_false]
      intro he
      obtain ⟨u, _, v, _, rfl⟩ := hM.2 e he
      have hadj : (upperSubgraph G (prefixSet (Fintype.equivFin V).symm i)).Adj u v :=
        hM.1.1 s(u, v) he
      rw [hbot] at hadj
      exact hadj.1
    rw [hfn, hlu0, Nat.mul_zero, pow_zero]
    exact obddSize_const_le_one true
  · have hadj : ∃ u v : V, G.Adj u v := by
      by_contra h
      push Not at h
      exact hbot (SimpleGraph.ext (funext fun u => funext fun v => propext ⟨h u v, False.elim⟩))
    obtain ⟨u₀, v₀, huv₀⟩ := hadj
    have _ : Nonempty V := ⟨u₀⟩
    have hn2 : 2 ≤ Fintype.card V := by
      have hpair : ({u₀, v₀} : Finset V).card = 2 := Finset.card_pair huv₀.ne
      exact hpair ▸ Finset.card_le_univ _
    have hlu1 : 1 ≤ luMimWidth G := one_le_luMimWidth_of_adj huv₀
    obtain ⟨π, hπ⟩ := exists_perm_luMimWidth G
    have hbound : obddSize (monotoneTwoCNFFn G) ≤
        Fintype.card V * (Fintype.card V) ^ (luMimWidth G + 1) + 2 := by
      refine obddSize_le_of_exists_perm ⟨π, fun k hk => ?_⟩
      rw [card_satResiduals_eq_card_traces, ← traces_upperSubgraph G (prefixSet π k)]
      have h1 := card_traces_le_pow (upperSubgraph G (prefixSet π k)) (prefixSet π k)
        (upperSubgraph_compl_indep G (prefixSet π k))
      have hr : maxCutInducedMatching (upperSubgraph G (prefixSet π k)) (prefixSet π k) ≤
          luMimWidth G := by
        rw [← hπ]
        exact permWidth_le_iff.mp (le_refl (permWidth (upperSubgraph G) π)) k hk
      exact h1.trans (Nat.pow_le_pow_right Fintype.card_pos (Nat.add_le_add_right hr 1))
    set n := Fintype.card V
    set w := luMimWidth G
    have hpow2 : 2 ≤ n ^ (w + 2) := by
      calc
        2 ≤ n := hn2
        _ = n ^ 1 := (pow_one n).symm
        _ ≤ n ^ (w + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    calc
      obddSize (monotoneTwoCNFFn G)
          ≤ n * n ^ (w + 1) + 2 := hbound
      _ = n ^ (w + 2) + 2 := by rw [← pow_succ']
      _ ≤ n ^ (w + 2) + n ^ (w + 2) := Nat.add_le_add_left hpow2 _
      _ = 2 * n ^ (w + 2) := by ring
      _ ≤ n * n ^ (w + 2) := Nat.mul_le_mul_right _ hn2
      _ = n ^ (w + 3) := by rw [← pow_succ']
      _ ≤ n ^ (4 * w) := Nat.pow_le_pow_right (by omega) (by omega)

/-- **Theorem 14 (OBDD bounds)**: for every finite graph `G` with `n = |V(G)|`,
`2 ^ lu(G) ≤ obddSize (φ(G)) ≤ n ^ (4 * lu(G))`. -/
theorem obddSize_bounds_of_luMimWidth (G : SimpleGraph V) :
    2 ^ luMimWidth G ≤ obddSize (monotoneTwoCNFFn G) ∧
      obddSize (monotoneTwoCNFFn G) ≤ (Fintype.card V) ^ (4 * luMimWidth G) :=
  ⟨two_pow_luMimWidth_le_obddSize G, obddSize_le_card_pow_four_mul_luMimWidth G⟩

end Theorem11AndTheorem14

end Papers.lipics_ipec_2021_25
