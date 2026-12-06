module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Albert Atserias, Víctor Dalmau, "Promise
   Constraint Satisfaction and Width", arXiv:2107.05886, https://arxiv.org/abs/2107.05886.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_05886.Defs
public import Papers.arxiv_2107_05886.MainTheorem
public import Papers.arxiv_2107_05886.Minions
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Approximate Graph Coloring and Width Upper Bounds

Formalizes Section 5.1 and Theorem 6 Part 1 of Section 5.2 (plus the Introductory Corollary at
`main.tex:366`) of Albert Atserias and Víctor Dalmau, *Promise Constraint Satisfaction and Width*
(`arXiv:2107.05886`, `main.tex:1831–2133`):

* **Theorem 4 (`thm:charactcoloring`) & Intro Corollary (`main.tex:366`)**: for `1 ≤ p ≤ q`,
  `PCSP(K_p, K_q)` has width `3` iff it has bounded width iff it has sublinear width iff
  `p = 1 ∨ p = 2`.
* **Theorem 5 (`th:ubapproxcoloring`)**: Wigderson's width-4 theorem — every `n`-vertex graph `G`
  with `G ≤_4 K_3` is `3 ⌈√n⌉`-colorable.
* **Theorem 6 (`thm:genericbounds`), Part 1**: for every `ε ∈ (0, 1/2)` and `q(n) = Θ(n^ε)` with
  `q(n) ≥ 3`, there exists `k(n) = O(n^{1 - 2ε})` such that `G ≤_{k(n)} K_3 → G → K_{q(n)}`.
-/

public section

namespace Papers.arxiv_2107_05886

/-! ### Theorem 4 (`thm:charactcoloring`): Constant Approximate Coloring Dichotomy -/

/-- For `p ≥ 3`, the complete graph `K_p` satisfies Assumption A1 (`U ∘ V = [p]^2` for all binary
projections `U, V ∈ 𝒢(K_p)`). -/
theorem completeGraph_satisfies_A1 {p : ℕ} (hp : 3 ≤ p) :
    ∀ U ∈ binaryProjs ((completeGraphStruct p).rel ()),
      ∀ V ∈ binaryProjs ((completeGraphStruct p).rel ()), relComp U V = Set.univ := by
  have hproj : ∀ (i j : Fin 2), i ≠ j →
      binaryProj ((completeGraphStruct p).rel ()) i j = {x : Fin p × Fin p | x.1 ≠ x.2} := by
    intro i j hij
    ext ⟨a, b⟩
    rw [mem_binaryProj]
    constructor
    · rintro ⟨t, ht, rfl, rfl⟩
      rw [mem_completeGraphStruct_rel] at ht
      fin_cases i <;> fin_cases j <;> simp_all [ne_comm]
    · intro hab
      refine ⟨fun k ↦ if k = i then a else b, ?_, by simp, by simp [hij.symm]⟩
      rw [mem_completeGraphStruct_rel]
      fin_cases i <;> fin_cases j <;> simp_all [ne_comm]
  rintro U ⟨i₁, j₁, h1, rfl⟩ V ⟨i₂, j₂, h2, rfl⟩
  rw [hproj i₁ j₁ h1, hproj i₂ j₂ h2]
  ext ⟨a, b⟩
  rw [mem_relComp]
  simp only [Set.mem_univ, iff_true]
  have hcard : 0 < ((Finset.univ : Finset (Fin p)) \ {a, b}).card := by
    have hle : ({a, b} : Finset (Fin p)).card ≤ 2 := Finset.card_le_two
    have hsub : ({a, b} : Finset (Fin p)) ⊆ Finset.univ := Finset.subset_univ _
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨c, hc⟩ := Finset.card_pos.mp hcard
  have hnot : c ∉ ({a, b} : Finset (Fin p)) := (Finset.mem_sdiff.mp hc).2
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
  exact ⟨c, Ne.symm hnot.1, hnot.2⟩

/-- `K_q` is never reflexive. -/
theorem not_isReflexive_completeGraph (q : ℕ) : ¬ (completeGraphStruct q).IsReflexive := by
  rintro ⟨a, ha⟩
  have h := ha ()
  rw [mem_completeGraphStruct_rel] at h
  exact h rfl

/-- **Theorem 4 (`thm:charactcoloring`, `main.tex:1880–1906`)**: For any integers `1 ≤ p ≤ q`,
the following four conditions are equivalent:
(a) `PCSP(K_p, K_q)` has width `3`;
(b) `PCSP(K_p, K_q)` has bounded width;
(c) `PCSP(K_p, K_q)` has sublinear width;
(d) `p = 1 ∨ p = 2`. -/
theorem approxColoring_width_tfae {p q : ℕ} (hp1 : 1 ≤ p) (hpq : p ≤ q) :
    List.TFAE
      [ HasWidth (completeGraphStruct p) (completeGraphStruct q) (fun _ ↦ 3),
        HasBoundedWidth (completeGraphStruct p) (completeGraphStruct q),
        HasSublinearWidth (completeGraphStruct p) (completeGraphStruct q),
        p = 1 ∨ p = 2 ] := by
  tfae_have 1 → 2 := fun h ↦ ⟨3, h⟩
  tfae_have 2 → 3 := fun h ↦ h.hasSublinearWidth
  tfae_have 3 → 4 := by
    intro hsub
    by_contra hnot
    have hp3 : 3 ≤ p := by omega
    have _ : Nonempty (Fin p) := ⟨⟨0, by omega⟩⟩
    have hA1 : ∀ U ∈ structBinaryProjs (completeGraphStruct p),
        ∀ V ∈ structBinaryProjs (completeGraphStruct p), relComp U V = Set.univ := by
      rw [structBinaryProjs_singleRel]
      exact completeGraph_satisfies_A1 hp3
    exact not_isReflexive_completeGraph q
      (reflexive_of_sublinearWidth_arity_ge_two (completeGraph_hasHom_of_le hpq)
        (by rw [totalArity_graphSig]) hsub hA1)
  tfae_have 4 → 1 := by
    rintro (rfl | rfl)
    · -- `p = 1`: any `3`-consistent instance is edgeless, hence trivially maps to `K_q`.
      intro n I hcons
      refine ⟨⟨fun _ ↦ ⟨0, by omega⟩, fun ⟨⟩ t ht ↦ ?_⟩⟩
      exfalso
      rcases hcons with ⟨H, hH⟩
      have hcard : (partialDom (fun _ : Fin n ↦ (none : Option (Fin 1))) ∪
          Finset.univ.image t).card ≤ 3 := by
        rw [partialDom_none, Finset.empty_union]
        calc
          (Finset.univ.image t).card ≤ (Finset.univ : Finset (Fin 2)).card := Finset.card_image_le
          _ = 2 := by simp
          _ ≤ 3 := by omega
      obtain ⟨h, hh, _, hdom⟩ := hH.extend_finset hH.empty_mem (Finset.univ.image t) hcard
      have htot : ∀ i : Fin 2, ∃ a : Fin 1, h (t i) = some a := fun i ↦
        Option.isSome_iff_exists.mp (mem_partialDom.mp (by rw [hdom]; simp))
      choose s hs using htot
      have hsK1 := hH.isPartialHom h hh () t s ht hs
      rw [mem_completeGraphStruct_rel] at hsK1
      exact hsK1 (Subsingleton.elim _ _)
    · -- `p = 2`: `K_2` has width `3` (Example 2), and `K_2 → K_q`.
      intro n I hcons
      exact (completeGraphTwo_hasWidth_three n I hcons).trans (completeGraph_hasHom_of_le hpq)
  tfae_finish

/-- **Introductory Corollary (`main.tex:366`)**: For every `3 ≤ p ≤ q`, `PCSP(K_p, K_q)` does
not have sublinear (or bounded) width. -/
theorem not_hasSublinearWidth_completeGraph {p q : ℕ} (hp : 3 ≤ p) (hpq : p ≤ q) :
    ¬ HasSublinearWidth (completeGraphStruct p) (completeGraphStruct q) ∧
    ¬ HasBoundedWidth (completeGraphStruct p) (completeGraphStruct q) := by
  have htfae := approxColoring_width_tfae (by omega : 1 ≤ p) hpq
  have hno : ¬ HasSublinearWidth (completeGraphStruct p) (completeGraphStruct q) := fun hsub ↦ by
    have hp12 : p = 1 ∨ p = 2 := (htfae.out 3 4 (by rfl) (by rfl)).mp hsub
    omega
  exact ⟨hno, fun hb ↦ hno hb.hasSublinearWidth⟩

/-! ### Theorem 5 (`th:ubapproxcoloring`): Wigderson's Width-4 Upper Bound -/

/-- Greedy coloring helper: if every vertex `v ∈ Y` has strictly fewer than `t` neighbors in `Y`,
then `G|_Y` admits a homomorphism to `K_t`. -/
private theorem greedy_coloring_of_deg_lt {V : Type*}
    (G : SimpleGraph V) [DecidableRel G.Adj] (Y : Finset V) (t : ℕ) (ht : 1 ≤ t)
    (hdeg : ∀ v ∈ Y, (Y.filter fun u ↦ G.Adj v u).card < t) :
    HasHom ((RelStructure.ofSimpleGraph G).induce (↑Y : Set V)) (completeGraphStruct t) := by
  classical
  suffices h : ∀ S : Finset V, S ⊆ Y →
      ∃ c : V → Fin t, ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → c u ≠ c v by
    obtain ⟨c, hc⟩ := h Y Finset.Subset.rfl
    refine ⟨⟨fun x ↦ c x.1, fun ⟨⟩ e he ↦ ?_⟩⟩
    rw [mem_completeGraphStruct_rel]
    exact hc (e 0).1 (e 0).2 (e 1).1 (e 1).2 he
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro _
    exact ⟨fun _ ↦ ⟨0, ht⟩, by simp⟩
  | @insert v S hvS ih =>
    intro hsub
    have hvY : v ∈ Y := hsub (Finset.mem_insert_self _ _)
    have hSsub : S ⊆ Y := (Finset.subset_insert _ _).trans hsub
    obtain ⟨c, hc⟩ := ih hSsub
    let used : Finset (Fin t) := (S.filter fun u ↦ G.Adj v u).image c
    have hused_lt : used.card < t := by
      calc
        used.card ≤ (S.filter fun u ↦ G.Adj v u).card := Finset.card_image_le
        _ ≤ (Y.filter fun u ↦ G.Adj v u).card :=
              Finset.card_le_card (Finset.filter_subset_filter _ hSsub)
        _ < t := hdeg v hvY
    have hfree : ((Finset.univ : Finset (Fin t)) \ used).Nonempty := by
      refine Finset.card_pos.mp ?_
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨col, hcol⟩ := hfree
    have hcol_not : col ∉ used := (Finset.mem_sdiff.mp hcol).2
    refine ⟨Function.update c v col, fun x hx y hy hxy ↦ ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | hxS <;>
      rcases Finset.mem_insert.mp hy with rfl | hyS
    · exact False.elim (G.loopless.irrefl _ hxy)
    · have hyne : y ≠ x := fun h ↦ hvS (h ▸ hyS)
      rw [Function.update_self, Function.update_of_ne hyne]
      intro heq
      exact hcol_not (Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨hyS, hxy⟩, heq.symm⟩)
    · have hxne : x ≠ y := fun h ↦ hvS (h ▸ hxS)
      rw [Function.update_of_ne hxne, Function.update_self]
      intro heq
      exact hcol_not (Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hxS, hxy.symm⟩, heq⟩)
    · have hxne : x ≠ v := fun h ↦ hvS (h ▸ hxS)
      have hyne : y ≠ v := fun h ↦ hvS (h ▸ hyS)
      rw [Function.update_of_ne hxne, Function.update_of_ne hyne]
      exact hc x hxS y hyS hxy

/-- Neighborhood 2-colorability under 4-consistency (`main.tex:1937–1941`): if `G ≤_4 K_3` and `N`
is the neighborhood of `v` in `G|_Y`, then `G|_N → K_2`. -/
private theorem neighborhood_two_colorable_of_four_consistent {V : Type*} [Fintype V]
    (G : SimpleGraph V)
    (hcons : KConsistent (RelStructure.ofSimpleGraph G) (completeGraphStruct 3) 4)
    (v : V) (N : Finset V) (hN : ∀ u ∈ N, G.Adj v u) :
    HasHom ((RelStructure.ofSimpleGraph G).induce (↑N : Set V)) (completeGraphStruct 2) := by
  classical
  rcases hcons with ⟨H, hH⟩
  obtain ⟨hv, hhv, _, hdomv⟩ := hH.extend_finset hH.empty_mem {v} (by simp)
  have hv_mem : v ∈ partialDom hv := by rw [hdomv]; simp
  obtain ⟨c₀, hc₀⟩ := Option.isSome_iff_exists.mp (mem_partialDom.mp hv_mem)
  have hcard_c : Fintype.card {c : Fin 3 // c ≠ c₀} = 2 := by
    have h1 : Fintype.card {c : Fin 3 // c ≠ c₀} =
        ((Finset.univ : Finset (Fin 3)).erase c₀).card := by
      rw [← Fintype.card_coe]
      exact Fintype.card_congr
        { toFun := fun x ↦ ⟨x.1, Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ _⟩⟩
          invFun := fun x ↦ ⟨x.1, (Finset.mem_erase.mp x.2).1⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    rw [h1, Finset.card_erase_of_mem (Finset.mem_univ c₀), Finset.card_univ, Fintype.card_fin]
  let eC : {c : Fin 3 // c ≠ c₀} ≃ Fin 2 := Fintype.equivFinOfCardEq hcard_c
  have hvNotN : v ∉ N := fun h ↦ G.loopless.irrefl v (hN v h)
  let lift : (N → Option (Fin 2)) → (V → Option (Fin 3)) := fun f x ↦
    if x = v then some c₀
    else if hx : x ∈ N then (f ⟨x, hx⟩).map fun c ↦ (eC.symm c).1
    else none
  have hdom_lift : ∀ f : N → Option (Fin 2),
      (partialDom (lift f)).card = (partialDom f).card + 1 := fun f ↦ by
    have hset : partialDom (lift f) =
        insert v ((partialDom f).image Subtype.val) := by
      ext x
      simp only [mem_partialDom, Finset.mem_insert, Finset.mem_image, lift]
      by_cases hxv : x = v
      · subst hxv; simp
      · simp only [hxv, ite_false, false_or]
        by_cases hxN : x ∈ N
        · simp only [hxN, dite_true, Option.isSome_map]
          constructor
          · intro h; exact ⟨⟨x, hxN⟩, h, rfl⟩
          · rintro ⟨⟨y, hyN⟩, hy, rfl⟩; exact hy
        · simp only [hxN, dite_false, Option.isSome_none, Bool.false_eq_true, false_iff]
          rintro ⟨⟨y, hyN⟩, _, rfl⟩; exact hxN hyN
    rw [hset, Finset.card_insert_of_notMem, Finset.card_image_of_injective _ Subtype.val_injective]
    · simp only [Finset.mem_image]
      rintro ⟨⟨y, hyN⟩, _, rfl⟩
      exact hvNotN hyN
  have hconsN : KConsistent ((RelStructure.ofSimpleGraph G).induce (↑N : Set V))
      (completeGraphStruct 2) 3 := by
    refine ⟨{f | lift f ∈ H}, ?_, ?_, ?_, ?_⟩
    · refine ⟨fun _ ↦ none, ?_⟩
      have heq : lift (fun _ ↦ none) = hv := by
        ext x
        simp only [lift]
        by_cases hxv : x = v
        · subst hxv; simp [hc₀]
        · have hxNotDom : x ∉ partialDom hv := by rw [hdomv]; simp [hxv]
          have hvx : hv x = none := by
            rw [mem_partialDom] at hxNotDom
            cases hx : hv x with
            | none => rfl
            | some a => simp [hx] at hxNotDom
          split_ifs <;> simp [hvx]
      rw [Set.mem_ofPred_eq, heq]
      exact hhv
    · intro f hf ⟨⟩ t s ht hts
      rw [mem_completeGraphStruct_rel]
      have hne3 : (eC.symm (s 0)).1 ≠ (eC.symm (s 1)).1 := by
        have hrel := hH.isPartialHom (lift f) hf () (Subtype.val ∘ t)
          (fun i ↦ (eC.symm (s i)).1) ht fun i ↦ by
            have hne : (t i).1 ≠ v := fun h ↦ hvNotN (h ▸ (t i).2)
            simp [lift, hne, hts i]
        rwa [mem_completeGraphStruct_rel] at hrel
      intro heq
      exact hne3 (by rw [heq])
    · intro f hf X
      have heq : lift (restrictPartial f X) =
          restrictPartial (lift f) (insert v (Subtype.val '' X)) := by
        funext x
        by_cases hxv : x = v
        · subst hxv
          rw [restrictPartial_of_mem _ (Set.mem_insert _ _)]
          simp [lift]
        · by_cases hxN : x ∈ N
          · by_cases hxX : (⟨x, hxN⟩ : N) ∈ X
            · have hmem : x ∈ insert v (Subtype.val '' X) :=
                Set.mem_insert_of_mem v ⟨⟨x, hxN⟩, hxX, rfl⟩
              rw [restrictPartial_of_mem _ hmem]
              simp only [lift, hxv, hxN, ite_false, dite_true, restrictPartial_of_mem _ hxX]
            · have hnot : x ∉ insert v (Subtype.val '' X) := by
                rintro (rfl | ⟨⟨y, hyN⟩, hyX, rfl⟩)
                · exact hxv rfl
                · exact hxX hyX
              rw [restrictPartial_of_notMem _ hnot]
              simp only [lift, hxv, hxN, ite_false, dite_true, restrictPartial_of_notMem _ hxX,
                Option.map_none]
          · by_cases hmem : x ∈ insert v (Subtype.val '' X)
            · rw [restrictPartial_of_mem _ hmem]; simp [lift, hxv, hxN]
            · rw [restrictPartial_of_notMem _ hmem]; simp [lift, hxv, hxN]
      rw [Set.mem_ofPred_eq, heq]
      exact hH.restrict_mem (lift f) hf _
    · intro f hf hlt u hu
      have hlt4 : (partialDom (lift f)).card < 4 := by rw [hdom_lift]; omega
      have hune : u.1 ≠ v := fun h ↦ hvNotN (h ▸ u.2)
      have hnone : lift f u.1 = none := by simp [lift, hune, hu]
      obtain ⟨c, hc⟩ := hH.extend_mem (lift f) hf hlt4 u.1 hnone
      have hcne : c ≠ c₀ := by
        have hrel := hH.isPartialHom (updatePartial (lift f) u.1 c) hc () ![v, u.1] ![c₀, c]
          (hN u.1 u.2) fun i ↦ by
            fin_cases i
            · simp [updatePartial_of_ne _ hune.symm, lift]
            · simp
        rw [mem_completeGraphStruct_rel] at hrel
        exact hrel.symm
      refine ⟨eC ⟨c, hcne⟩, ?_⟩
      have heq : lift (updatePartial f u (eC ⟨c, hcne⟩)) = updatePartial (lift f) u.1 c := by
        ext x
        by_cases hxu : x = u.1
        · subst hxu
          simp [lift, hune]
        · rw [updatePartial_of_ne _ hxu]
          simp only [lift]
          by_cases hxv : x = v
          · simp [hxv]
          · simp only [hxv, ite_false]
            by_cases hxN : x ∈ N
            · have hneU : (⟨x, hxN⟩ : N) ≠ u := fun h ↦ hxu (congrArg Subtype.val h)
              simp [hxN, updatePartial_of_ne f hneU]
            · simp [hxN]
      rw [Set.mem_ofPred_eq, heq]
      exact hc
  exact completeGraphTwo_hasWidth_three.hasHom_of_fintype _ hconsN

/-- **Theorem 5 (`th:ubapproxcoloring`, `main.tex:1916–1954`)**: For every finite graph `G` on `n`
vertices, if `G ≤_4 K_3`, then `G → K_{3 ⌈√n⌉}` (equivalently, `G` is `3 ⌈√n⌉`-colorable). -/
theorem wigderson_width_four_upper_bound {V : Type*} [Fintype V]
    (G : SimpleGraph V)
    (hcons : KConsistent (RelStructure.ofSimpleGraph G) (completeGraphStruct 3) 4) :
    HasHom (RelStructure.ofSimpleGraph G)
      (completeGraphStruct (3 * ⌈Real.sqrt (Fintype.card V : ℝ)⌉₊)) := by
  classical
  let n := Fintype.card V
  rcases Nat.eq_zero_or_pos n with hn0 | hnpos
  · have hEmpty : IsEmpty V := Fintype.card_eq_zero_iff.mp hn0
    exact ⟨⟨fun x ↦ hEmpty.elim x, fun ⟨⟩ t _ ↦ hEmpty.elim (t 0)⟩⟩
  let t : ℕ := ⌈Real.sqrt (n : ℝ)⌉₊
  have htpos : 1 ≤ t := Nat.ceil_pos.mpr (Real.sqrt_pos.mpr (by exact_mod_cast hnpos))
  have hn_le_tt : n ≤ t * t := by
    have hle : Real.sqrt (n : ℝ) ≤ (t : ℝ) := Nat.le_ceil _
    have hsq : (n : ℝ) ≤ (t : ℝ) * (t : ℝ) := by
      have h1 := mul_self_le_mul_self (Real.sqrt_nonneg _) hle
      rwa [Real.mul_self_sqrt (Nat.cast_nonneg n)] at h1
    exact_mod_cast hsq
  -- Induction on `m`: every `Y : Finset V` with `|Y| ≤ m * t` satisfies `G|_Y → K_{t + 2 * m}`.
  have hind : ∀ (m : ℕ) (Y : Finset V), Y.card ≤ m * t →
      HasHom ((RelStructure.ofSimpleGraph G).induce (↑Y : Set V))
        (completeGraphStruct (t + 2 * m)) := by
    intro m
    induction m with
    | zero =>
      intro Y hY
      have hY0 : Y = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (by simpa using hY))
      subst hY0
      exact ⟨⟨fun x ↦ False.elim (by simpa using x.2),
        fun ⟨⟩ e _ ↦ False.elim (by simpa using (e 0).2)⟩⟩
    | succ m ih =>
      intro Y hY
      by_cases hdeg : ∀ v ∈ Y, (Y.filter fun u ↦ G.Adj v u).card < t
      · exact (greedy_coloring_of_deg_lt G Y t htpos hdeg).trans
          (completeGraph_hasHom_of_le (by omega))
      · push Not at hdeg
        rcases hdeg with ⟨v, hvY, hvdeg⟩
        let N : Finset V := Y.filter fun u ↦ G.Adj v u
        have hNsub : N ⊆ Y := Finset.filter_subset _ _
        have hvNotN : v ∉ N := fun h ↦ G.loopless.irrefl v (Finset.mem_filter.mp h).2
        obtain ⟨gN⟩ := neighborhood_two_colorable_of_four_consistent G hcons v N
          (fun u hu ↦ (Finset.mem_filter.mp hu).2)
        let X : Finset V := Y \ insert v N
        have hins_sub : insert v N ⊆ Y := Finset.insert_subset hvY hNsub
        have hXcard : X.card ≤ m * t := by
          have h1 : X.card + (insert v N).card = Y.card :=
            Finset.card_sdiff_add_card_eq_card hins_sub
          rw [Finset.card_insert_of_notMem hvNotN] at h1
          have : t ≤ N.card := hvdeg
          nlinarith
        obtain ⟨gX⟩ := ih X hXcard
        let φ : Y → Fin (t + 2 * (m + 1)) := fun x ↦
          if hxX : x.1 ∈ X then ⟨(gX ⟨x.1, hxX⟩).1, by omega⟩
          else if hxN : x.1 ∈ N then ⟨t + 2 * m + (gN ⟨x.1, hxN⟩).1, by omega⟩
          else ⟨0, by omega⟩
        refine ⟨⟨φ, fun ⟨⟩ e he ↦ ?_⟩⟩
        rw [mem_completeGraphStruct_rel]
        have hadj : G.Adj (e 0).1 (e 1).1 := he
        have he0Y : (e 0).1 ∈ Y := (e 0).2
        have he1Y : (e 1).1 ∈ Y := (e 1).2
        have hnotX_eq_v : ∀ x ∈ Y, x ∉ X → x ∉ N → x = v := fun x hxY hxX hxN ↦ by
          by_contra hxv
          exact hxX (Finset.mem_sdiff.mpr ⟨hxY, by simp [hxv, hxN]⟩)
        simp only [Function.comp_apply]
        dsimp only [φ]
        by_cases h0X : (e 0).1 ∈ X <;> by_cases h1X : (e 1).1 ∈ X
        · simp only [h0X, h1X, dite_true, ne_eq, Fin.mk.injEq]
          have hrel := gX.map_rel () ![⟨(e 0).1, h0X⟩, ⟨(e 1).1, h1X⟩] hadj
          rw [mem_completeGraphStruct_rel] at hrel
          exact fun h ↦ hrel (Fin.ext h)
        · by_cases h1N : (e 1).1 ∈ N
          · simp only [h0X, h1X, h1N, dite_true, dite_false, ne_eq, Fin.mk.injEq]
            have := (gX ⟨(e 0).1, h0X⟩).2
            omega
          · exfalso
            have h1v : (e 1).1 = v := hnotX_eq_v _ he1Y h1X h1N
            have h0N : (e 0).1 ∈ N := Finset.mem_filter.mpr ⟨he0Y, h1v ▸ hadj.symm⟩
            exact (Finset.mem_sdiff.mp h0X).2 (Finset.mem_insert_of_mem h0N)
        · by_cases h0N : (e 0).1 ∈ N
          · simp only [h0X, h1X, h0N, dite_true, dite_false, ne_eq, Fin.mk.injEq]
            have := (gX ⟨(e 1).1, h1X⟩).2
            omega
          · exfalso
            have h0v : (e 0).1 = v := hnotX_eq_v _ he0Y h0X h0N
            have h1N : (e 1).1 ∈ N := Finset.mem_filter.mpr ⟨he1Y, h0v ▸ hadj⟩
            exact (Finset.mem_sdiff.mp h1X).2 (Finset.mem_insert_of_mem h1N)
        · by_cases h0N : (e 0).1 ∈ N <;> by_cases h1N : (e 1).1 ∈ N
          · simp only [h0X, h1X, h0N, h1N, dite_true, dite_false, ne_eq, Fin.mk.injEq]
            have hrel := gN.map_rel () ![⟨(e 0).1, h0N⟩, ⟨(e 1).1, h1N⟩] hadj
            rw [mem_completeGraphStruct_rel] at hrel
            simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hrel
            intro h
            exact hrel (Fin.ext (by
              change (gN ⟨(e 0).1, h0N⟩ : ℕ) = (gN ⟨(e 1).1, h1N⟩ : ℕ); omega))
          · simp only [h0X, h1X, h0N, h1N, dite_true, dite_false, ne_eq, Fin.mk.injEq]
            omega
          · simp only [h0X, h1X, h0N, h1N, dite_true, dite_false, ne_eq, Fin.mk.injEq]
            omega
          · exfalso
            have h0v : (e 0).1 = v := hnotX_eq_v _ he0Y h0X h0N
            have h1v : (e 1).1 = v := hnotX_eq_v _ he1Y h1X h1N
            rw [h0v, h1v] at hadj
            exact G.loopless.irrefl v hadj
  obtain ⟨f⟩ := hind t Finset.univ (by simpa [n] using hn_le_tt)
  have h3t : t + 2 * t = 3 * t := by omega
  refine ⟨⟨fun x ↦ Fin.cast h3t (f ⟨x, Finset.mem_univ x⟩), fun ⟨⟩ e he ↦ ?_⟩⟩
  rw [mem_completeGraphStruct_rel]
  have hrel := f.map_rel () (fun i ↦ ⟨e i, Finset.mem_univ _⟩) he
  rw [mem_completeGraphStruct_rel] at hrel
  intro h
  exact hrel (Fin.cast_injective h3t h)

/-! ### Theorem 6 (`thm:genericbounds`), Part 1: Sublinear Width Upper Bound `O(n^{1 - 2ε})` -/

/-- Case (a) of Theorem 6 Part 1 (`main.tex:2029–2069`): if `G ≤_k K_3` and `S ⊆ Y` has size
`|S| + 3 ≤ k`, then `G|_{S ∪ N_Y(S)}` is `3`-colorable via majority width-3 list-2-coloring. -/
theorem three_colorable_closed_neighborhood {V : Type*} [Fintype V]
    (G : SimpleGraph V) {k : ℕ}
    (hcons : KConsistent (RelStructure.ofSimpleGraph G) (completeGraphStruct 3) k)
    (Y S : Finset V) (hSk : S.card + 3 ≤ k) :
    HasHom ((RelStructure.ofSimpleGraph G).induce
      ((↑S : Set V) ∪ {v ∈ (↑Y : Set V) | v ∉ S ∧ ∃ u ∈ S, G.Adj u v}))
      (completeGraphStruct 3) := by
  classical
  rcases hcons with ⟨H, hH⟩
  obtain ⟨hS, hhS, _, hdomS⟩ := hH.extend_finset hH.empty_mem S (by simp; omega)
  rw [partialDom_none, Finset.empty_union] at hdomS
  have hSval : ∀ u ∈ S, ∃ c : Fin 3, hS u = some c := fun u hu ↦
    Option.isSome_iff_exists.mp (mem_partialDom.mp (by rw [hdomS]; exact hu))
  choose cS hcS using hSval
  let N : Finset V := Y.filter fun v ↦ v ∉ S ∧ ∃ u ∈ S, G.Adj u v
  let L : N → Finset (Fin 3) := fun v ↦
    Finset.univ.filter fun c : Fin 3 ↦ ∀ u (hu : u ∈ S), G.Adj u v.1 → c ≠ cS u hu
  have hLcard : ∀ v : N, (L v).card ≤ 2 := fun v ↦ by
    obtain ⟨u, huS, huv⟩ := (Finset.mem_filter.mp v.2).2.2
    have hnot : cS u huS ∉ L v := by
      simp only [L, Finset.mem_filter, Finset.mem_univ, true_and, not_forall]
      exact ⟨u, huS, huv, fun h ↦ h rfl⟩
    have hsub : L v ⊆ (Finset.univ : Finset (Fin 3)).erase (cS u huS) :=
      fun c hc ↦ Finset.mem_erase.mpr ⟨fun h ↦ hnot (h ▸ hc), Finset.mem_univ c⟩
    calc
      (L v).card ≤ ((Finset.univ : Finset (Fin 3)).erase (cS u huS)).card :=
        Finset.card_le_card hsub
      _ = 2 := by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
            Fintype.card_fin]
  -- Define the list-2-coloring CSP `(A, B)` over binary signature on `Fin N.card × Fin N.card`.
  let eN : N ≃ Fin N.card :=
    (Fintype.equivFin N).trans (Fin.castOrderIso (Fintype.card_coe N)).toEquiv
  let σL : RelSignature :=
    { Sym := Fin N.card × Fin N.card
      fintypeSym := inferInstance
      arity := fun _ ↦ 2 }
  let A : RelStructure σL N :=
    { rel := fun p ↦ {![eN.symm p.1, eN.symm p.2]} }
  let B : RelStructure σL (Fin 3) :=
    { rel := fun p ↦ {t : Fin 2 → Fin 3 | t 0 ∈ L (eN.symm p.1) ∧ t 1 ∈ L (eN.symm p.2) ∧
        (G.Adj (eN.symm p.1).1 (eN.symm p.2).1 → t 0 ≠ t 1)} }
  -- Majority polymorphism `φ(x, y, z) = if x = y then x else z` preserves `B`.
  let φ : (Fin 3 → Fin 3) → Fin 3 := fun a ↦ if a 0 = a 1 then a 0 else a 2
  have hmaj : IsMajority φ := fun x y ↦ by
    refine ⟨?_, ?_, ?_⟩
    · simp only [φ, Matrix.cons_val_zero, Matrix.cons_val_one]
      split_ifs with h <;> simp [h]
    · simp only [φ, Matrix.cons_val_zero, Matrix.cons_val_one]
      split_ifs with h <;> simp [h]
    · simp [φ]
  have hpol : IsPCSPPolymorphism B B φ := by
    intro ⟨iu, iv⟩ a ha
    let u := eN.symm iu
    let v := eN.symm iv
    have hmem_L : ∀ (w : N) (x : Fin 3 → Fin 3), (∀ j, x j ∈ L w) → φ x ∈ L w := fun w x hx ↦ by
      dsimp only [φ]
      split_ifs
      · exact hx 0
      · exact hx 2
    refine ⟨hmem_L u _ (fun j ↦ (ha j).1), hmem_L v _ (fun j ↦ (ha j).2.1), fun huv heq ↦ ?_⟩
    have htwice : ∀ (w : N) (x : Fin 3 → Fin 3), (∀ j, x j ∈ L w) →
        2 ≤ (Finset.univ.filter fun j : Fin 3 ↦ x j = φ x).card := fun w x hx ↦ by
      have hdup : x 0 = x 1 ∨ x 0 = x 2 ∨ x 1 = x 2 := by
        by_contra hno
        push Not at hno
        have h3 : ({x 0, x 1, x 2} : Finset (Fin 3)).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_pair hno.2.2]
          simp [hno.1, hno.2.1]
        have hsub : ({x 0, x 1, x 2} : Finset (Fin 3)) ⊆ L w := by
          intro c hc
          simp only [Finset.mem_insert, Finset.mem_singleton] at hc
          rcases hc with rfl | rfl | rfl <;> exact hx _
        have hle := (Finset.card_le_card hsub).trans (hLcard w)
        omega
      by_cases h01 : x 0 = x 1
      · have hval : φ x = x 0 := by simp [φ, h01]
        have hsub : ({0, 1} : Finset (Fin 3)) ⊆ Finset.univ.filter fun j ↦ x j = φ x := by
          intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
          rcases hj with rfl | rfl <;> simp [hval, h01]
        exact (by decide : 2 ≤ ({0, 1} : Finset (Fin 3)).card).trans (Finset.card_le_card hsub)
      · have hval : φ x = x 2 := by simp [φ, h01]
        rcases hdup with h | h02 | h12
        · exact False.elim (h01 h)
        · have hsub : ({0, 2} : Finset (Fin 3)) ⊆ Finset.univ.filter fun j ↦ x j = φ x := by
            intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
            rcases hj with rfl | rfl <;> simp [hval, h02]
          exact (by decide : 2 ≤ ({0, 2} : Finset (Fin 3)).card).trans (Finset.card_le_card hsub)
        · have hsub : ({1, 2} : Finset (Fin 3)) ⊆ Finset.univ.filter fun j ↦ x j = φ x := by
            intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
            rcases hj with rfl | rfl <;> simp [hval, h12]
          exact (by decide : 2 ≤ ({1, 2} : Finset (Fin 3)).card).trans (Finset.card_le_card hsub)
    let J0 := Finset.univ.filter fun j : Fin 3 ↦ a j 0 = φ (fun j ↦ a j 0)
    let J1 := Finset.univ.filter fun j : Fin 3 ↦ a j 1 = φ (fun j ↦ a j 1)
    have h0 := htwice u (fun j ↦ a j 0) (fun j ↦ (ha j).1)
    have h1 := htwice v (fun j ↦ a j 1) (fun j ↦ (ha j).2.1)
    have hinter : (J0 ∩ J1).Nonempty := by
      refine Finset.card_pos.mp ?_
      have hu := Finset.card_union_add_card_inter J0 J1
      have hle3 : (J0 ∪ J1).card ≤ 3 := by
        simpa using Finset.card_le_card (Finset.subset_univ (J0 ∪ J1))
      change 2 ≤ J0.card at h0
      change 2 ≤ J1.card at h1
      omega
    obtain ⟨j, hj⟩ := hinter
    have hj0 : a j 0 = φ (fun l ↦ a l 0) := (Finset.mem_filter.mp (Finset.mem_inter.mp hj).1).2
    have hj1 : a j 1 = φ (fun l ↦ a l 1) := (Finset.mem_filter.mp (Finset.mem_inter.mp hj).2).2
    exact (ha j).2.2 huv (hj0.trans (heq.trans hj1.symm))
  -- Show `A ≤_3 B` by lifting partial maps `f : N → Option (Fin 3)` via `hS ∪ f`.
  let lift : (N → Option (Fin 3)) → (V → Option (Fin 3)) := fun f x ↦
    if hxS : x ∈ S then hS x
    else if hxN : x ∈ N then f ⟨x, hxN⟩
    else none
  have hdom_lift : ∀ f : N → Option (Fin 3),
      (partialDom (lift f)).card = S.card + (partialDom f).card := fun f ↦ by
    have hset : partialDom (lift f) = S ∪ (partialDom f).image Subtype.val := by
      ext x
      simp only [mem_partialDom, Finset.mem_union, Finset.mem_image, lift]
      by_cases hxS : x ∈ S
      · simp only [hxS, dite_true, true_or, iff_true]
        exact mem_partialDom.mp (by rw [hdomS]; exact hxS)
      · simp only [hxS, dite_false, false_or]
        by_cases hxN : x ∈ N
        · simp only [hxN, dite_true]
          constructor
          · intro h; exact ⟨⟨x, hxN⟩, h, rfl⟩
          · rintro ⟨⟨y, hyN⟩, hy, rfl⟩; exact hy
        · simp only [hxN, dite_false, Option.isSome_none, Bool.false_eq_true, false_iff]
          rintro ⟨⟨y, hyN⟩, _, rfl⟩; exact hxN hyN
    have hdisj : Disjoint S ((partialDom f).image Subtype.val) := by
      rw [Finset.disjoint_left]
      intro x hxS hxI
      rcases Finset.mem_image.mp hxI with ⟨⟨y, hyN⟩, _, rfl⟩
      exact (Finset.mem_filter.mp hyN).2.1 hxS
    rw [hset, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ Subtype.val_injective]
  have hconsAB : KConsistent A B 3 := by
    refine ⟨{f | lift f ∈ H}, ?_, ?_, ?_, ?_⟩
    · refine ⟨fun _ ↦ none, ?_⟩
      have heq : lift (fun _ ↦ none) = hS := by
        ext x
        simp only [lift]
        by_cases hxS : x ∈ S
        · simp [hxS]
        · have hxNot : x ∉ partialDom hS := by rw [hdomS]; exact hxS
          have hnone : hS x = none := by
            rw [mem_partialDom] at hxNot
            cases hx : hS x with
            | none => rfl
            | some a => simp [hx] at hxNot
          split_ifs <;> simp [hnone]
      rw [Set.mem_ofPred_eq, heq]
      exact hhS
    · intro f hf ⟨iu, iv⟩ t s ht hts
      let u := eN.symm iu
      let v := eN.symm iv
      have hteq : t = ![u, v] := Set.mem_singleton_iff.mp ht
      subst hteq
      have hu : f u = some (s 0) := hts 0
      have hv : f v = some (s 1) := hts 1
      have hlu : s 0 ∈ L u := by
        simp only [L, Finset.mem_filter, Finset.mem_univ, true_and]
        intro w hwS hwu
        have hrel := hH.isPartialHom (lift f) hf () ![w, u.1] ![cS w hwS, s 0] hwu fun i ↦ by
          fin_cases i
          · simp [lift, hwS, hcS w hwS]
          · simp [lift, (Finset.mem_filter.mp u.2).2.1, hu]
        rw [mem_completeGraphStruct_rel] at hrel
        exact hrel.symm
      have hlv : s 1 ∈ L v := by
        simp only [L, Finset.mem_filter, Finset.mem_univ, true_and]
        intro w hwS hwv
        have hrel := hH.isPartialHom (lift f) hf () ![w, v.1] ![cS w hwS, s 1] hwv fun i ↦ by
          fin_cases i
          · simp [lift, hwS, hcS w hwS]
          · simp [lift, (Finset.mem_filter.mp v.2).2.1, hv]
        rw [mem_completeGraphStruct_rel] at hrel
        exact hrel.symm
      refine ⟨hlu, hlv, fun huv ↦ ?_⟩
      have hrel := hH.isPartialHom (lift f) hf () ![u.1, v.1] ![s 0, s 1] huv fun i ↦ by
        fin_cases i
        · simp [lift, (Finset.mem_filter.mp u.2).2.1, hu]
        · simp [lift, (Finset.mem_filter.mp v.2).2.1, hv]
      rwa [mem_completeGraphStruct_rel] at hrel
    · intro f hf X
      have heq : lift (restrictPartial f X) =
          restrictPartial (lift f) ((↑S : Set V) ∪ Subtype.val '' X) := by
        funext x
        by_cases hxS : x ∈ S
        · rw [restrictPartial_of_mem _ (Set.mem_union_left _ (Finset.mem_coe.mpr hxS))]
          simp [lift, hxS]
        · by_cases hxN : x ∈ N
          · by_cases hxX : (⟨x, hxN⟩ : N) ∈ X
            · have hmem : x ∈ (↑S : Set V) ∪ Subtype.val '' X :=
                Set.mem_union_right _ ⟨⟨x, hxN⟩, hxX, rfl⟩
              rw [restrictPartial_of_mem _ hmem]
              simp only [lift, hxS, hxN, dite_false, dite_true, restrictPartial_of_mem _ hxX]
            · have hnot : x ∉ (↑S : Set V) ∪ Subtype.val '' X := by
                rintro (h1 | ⟨⟨y, hyN⟩, hyX, rfl⟩)
                · exact hxS (Finset.mem_coe.mp h1)
                · exact hxX hyX
              rw [restrictPartial_of_notMem _ hnot]
              simp only [lift, hxS, hxN, dite_false, dite_true, restrictPartial_of_notMem _ hxX]
          · by_cases hmem : x ∈ (↑S : Set V) ∪ Subtype.val '' X
            · rw [restrictPartial_of_mem _ hmem]; simp [lift, hxS, hxN]
            · rw [restrictPartial_of_notMem _ hmem]; simp [lift, hxS, hxN]
      rw [Set.mem_ofPred_eq, heq]
      exact hH.restrict_mem (lift f) hf _
    · intro f hf hlt u hu
      have hlt_k : (partialDom (lift f)).card < k := by rw [hdom_lift]; omega
      have huNotS : u.1 ∉ S := (Finset.mem_filter.mp u.2).2.1
      have hnone : lift f u.1 = none := by simp [lift, huNotS, hu]
      obtain ⟨c, hc⟩ := hH.extend_mem (lift f) hf hlt_k u.1 hnone
      refine ⟨c, ?_⟩
      have heq : lift (updatePartial f u c) = updatePartial (lift f) u.1 c := by
        ext x
        by_cases hxu : x = u.1
        · subst hxu; simp [lift, huNotS]
        · rw [updatePartial_of_ne _ hxu]
          simp only [lift]
          by_cases hxS : x ∈ S
          · simp [hxS]
          · simp only [hxS, dite_false]
            by_cases hxN : x ∈ N
            · have hne : (⟨x, hxN⟩ : N) ≠ u := fun h ↦ hxu (congrArg Subtype.val h)
              simp [hxN, updatePartial_of_ne f hne]
            · simp [hxN]
      rw [Set.mem_ofPred_eq, heq]
      exact hc
  obtain ⟨gN⟩ :=
    (hasWidth_three_of_majority B (fun _ ↦ le_rfl) φ hmaj hpol).hasHom_of_fintype A hconsAB
  -- Combine `cS` on `S` and `gN` on `N` into a proper `3`-coloring of `S ∪ N`.
  have hmemN : ∀ x : V, x ∈ (↑S : Set V) ∪ {v ∈ (↑Y : Set V) | v ∉ S ∧ ∃ u ∈ S, G.Adj u v} →
      x ∉ S → x ∈ N := fun x hx hxS ↦ by
    rcases hx with hx1 | ⟨hxY, hnotS, hex⟩
    · exact False.elim (hxS (Finset.mem_coe.mp hx1))
    · exact Finset.mem_filter.mpr ⟨Finset.mem_coe.mp hxY, hnotS, hex⟩
  let ψ : ↥((↑S : Set V) ∪ {v ∈ (↑Y : Set V) | v ∉ S ∧ ∃ u ∈ S, G.Adj u v}) → Fin 3 := fun x ↦
    if hxS : x.1 ∈ S then cS x.1 hxS
    else gN ⟨x.1, hmemN x.1 x.2 hxS⟩
  refine ⟨⟨ψ, fun ⟨⟩ e he ↦ ?_⟩⟩
  rw [mem_completeGraphStruct_rel]
  have hadj : G.Adj (e 0).1 (e 1).1 := he
  simp only [Function.comp_apply]
  dsimp only [ψ]
  by_cases h0S : (e 0).1 ∈ S <;> by_cases h1S : (e 1).1 ∈ S
  · simp only [h0S, h1S, dite_true]
    have hrel := hH.isPartialHom hS hhS () ![(e 0).1, (e 1).1] ![cS _ h0S, cS _ h1S] hadj fun i ↦ by
      fin_cases i
      · exact hcS _ h0S
      · exact hcS _ h1S
    rwa [mem_completeGraphStruct_rel] at hrel
  · simp only [h0S, h1S, dite_true, dite_false]
    have h1N : (e 1).1 ∈ N := hmemN (e 1).1 (e 1).2 h1S
    let v1 : N := ⟨(e 1).1, h1N⟩
    have hrel := gN.map_rel (eN v1, eN v1) ![v1, v1] (by simp [A])
    simp only [B, Equiv.symm_apply_apply] at hrel
    exact ((Finset.mem_filter.mp hrel.1).2 (e 0).1 h0S hadj).symm
  · simp only [h0S, h1S, dite_true, dite_false]
    have h0N : (e 0).1 ∈ N := hmemN (e 0).1 (e 0).2 h0S
    let v0 : N := ⟨(e 0).1, h0N⟩
    have hrel := gN.map_rel (eN v0, eN v0) ![v0, v0] (by simp [A])
    simp only [B, Equiv.symm_apply_apply] at hrel
    exact (Finset.mem_filter.mp hrel.1).2 (e 1).1 h1S hadj.symm
  · simp only [h0S, h1S, dite_false]
    have h0N : (e 0).1 ∈ N := hmemN (e 0).1 (e 0).2 h0S
    have h1N : (e 1).1 ∈ N := hmemN (e 1).1 (e 1).2 h1S
    let v0 : N := ⟨(e 0).1, h0N⟩
    let v1 : N := ⟨(e 1).1, h1N⟩
    have hrel := gN.map_rel (eN v0, eN v1) ![v0, v1] (by simp [A])
    simp only [B, Equiv.symm_apply_apply] at hrel
    exact hrel.2.2 hadj

/-- Core extraction lemma for Theorem 6 Part 1 (`main.tex:2009–2083`, with the greedy Case (b)
construction): given `G ≤_{k} K_3` on `n` vertices where `k ≥ 3 + ⌈2 C² n^{1-2ε}⌉₊` and
`k ≥ ⌈(2 C)^{1/ε}⌉₊`, every subset `Y ⊆ V` contains a `3`-colorable subset `X ⊆ Y` of size
`|X| ≥ min(|Y|, C |Y|^{1-ε})`. -/
private theorem exists_large_three_colorable_subset {V : Type*} [Fintype V]
    (G : SimpleGraph V) {ε : ℝ} (hε0 : 0 < ε) (hεhalf : ε < 1 / 2)
    {C : ℕ} (hC1 : 1 ≤ C) {k : ℕ}
    (hk1 : 3 + ⌈2 * (C : ℝ) ^ 2 * (Fintype.card V : ℝ) ^ (1 - 2 * ε)⌉₊ ≤ k)
    (hk2 : ⌈(2 * (C : ℝ)) ^ (1 / ε)⌉₊ ≤ k)
    (hcons : KConsistent (RelStructure.ofSimpleGraph G) (completeGraphStruct 3) k)
    (Y : Finset V) :
    ∃ X : Finset V, X ⊆ Y ∧
      HasHom ((RelStructure.ofSimpleGraph G).induce (↑X : Set V)) (completeGraphStruct 3) ∧
      min (Y.card : ℝ) ((C : ℝ) * (Y.card : ℝ) ^ (1 - ε)) ≤ (X.card : ℝ) := by
  classical
  let m := Y.card
  let n := Fintype.card V
  have hmn : m ≤ n := Finset.card_le_univ Y
  have hCpos : (0 : ℝ) < (C : ℝ) := by exact_mod_cast hC1
  by_cases hmk : m ≤ k
  · -- Small `Y`: `G|_Y ≤_k K_3` and `|Y| ≤ k` implies `G|_Y → K_3`.
    refine ⟨Y, Finset.Subset.rfl, ?_, min_le_left _ _⟩
    exact (hcons.induce (↑Y : Set V)).hasHom_of_card_le (by simpa [m] using hmk)
  · push Not at hmk
    have hm_gt_k : k < m := hmk
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hm_ge_2C : (2 * (C : ℝ)) ^ (1 / ε) < (m : ℝ) := by
      have hceil : (2 * (C : ℝ)) ^ (1 / ε) ≤ (k : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast hk2)
      have hkm : (k : ℝ) < (m : ℝ) := by exact_mod_cast hm_gt_k
      linarith
    have hCm_lt_half : (C : ℝ) * (m : ℝ) ^ (1 - ε) < (m : ℝ) / 2 := by
      have hpow : 2 * (C : ℝ) < (m : ℝ) ^ ε := by
        have h1 := Real.rpow_lt_rpow (by positivity) hm_ge_2C hε0
        rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hε0.ne', Real.rpow_one] at h1
      have hsplit : (m : ℝ) = (m : ℝ) ^ (1 - ε) * (m : ℝ) ^ ε := by
        rw [← Real.rpow_add hm_pos, sub_add_cancel, Real.rpow_one]
      have hpos1 : 0 < (m : ℝ) ^ (1 - ε) := Real.rpow_pos_of_pos hm_pos _
      nlinarith
    let s : ℕ := k - 3
    have hs3 : s + 3 = k := by omega
    by_cases hsmall : m ≤ 2 * s
    · -- Intermediate regime `k < m ≤ 2 * (k - 3)`: any subset `X ⊆ Y` of size `s` works!
      obtain ⟨X, hXY, hXcard⟩ := Finset.exists_subset_card_eq (by omega : s ≤ Y.card)
      refine ⟨X, hXY, ?_, le_trans (min_le_right _ _) ?_⟩
      · exact (hcons.induce (↑X : Set V)).hasHom_of_card_le (by simp [hXcard]; omega)
      · have hs_half : (m : ℝ) / 2 ≤ (s : ℝ) := by
          have : (m : ℝ) ≤ 2 * (s : ℝ) := by exact_mod_cast hsmall
          linarith
        rw [hXcard]
        linarith
    · -- Main regime `2 * s < m`.
      push Not at hsmall
      let closedN (S : Finset V) : Finset V :=
        S ∪ Y.filter fun v ↦ v ∉ S ∧ ∃ u ∈ S, G.Adj u v
      by_cases hcaseA : ∃ S : Finset V, S ⊆ Y ∧ S.card = s ∧
          (C : ℝ) * (m : ℝ) ^ (1 - ε) < ((closedN S).card : ℝ)
      · -- Case (a): take `X = S ∪ N_Y(S)` and apply majority list-2-coloring.
        rcases hcaseA with ⟨S, hSY, hScard, hbig⟩
        have hXsub : closedN S ⊆ Y :=
          Finset.union_subset hSY (Finset.filter_subset _ _)
        have hsetEq : (↑(closedN S) : Set V) =
            (↑S : Set V) ∪ {v ∈ (↑Y : Set V) | v ∉ S ∧ ∃ u ∈ S, G.Adj u v} := by
          ext v; simp [closedN]
        refine ⟨closedN S, hXsub, ?_, le_trans (min_le_right _ _) hbig.le⟩
        rw [hsetEq]
        exact three_colorable_closed_neighborhood G hcons Y S (by omega)
      · -- Case (b): greedily pack disjoint `s`-sets `S₁, ..., S_t` with no cross-edges!
        push Not at hcaseA
        have hgreedy : ∀ (W : Finset V), W ⊆ Y →
            ∃ (X : Finset V) (t : ℕ),
              X ⊆ W ∧
              X.card = t * s ∧
              (W.card : ℝ) < (s : ℝ) + (t : ℝ) * ((C : ℝ) * (m : ℝ) ^ (1 - ε)) ∧
              HasHom ((RelStructure.ofSimpleGraph G).induce (↑X : Set V))
                (completeGraphStruct 3) := by
          intro W
          induction W using Finset.strongInduction with
          | H W ih =>
            intro hWY
            by_cases hWs : W.card < s
            · refine ⟨∅, 0, Finset.empty_subset _, by simp, ?_,
                ⟨⟨fun x ↦ False.elim (by simpa using x.2),
                  fun ⟨⟩ e _ ↦ False.elim (by simpa using (e 0).2)⟩⟩⟩
              have : (W.card : ℝ) < (s : ℝ) := by exact_mod_cast hWs
              simp [this]
            · push Not at hWs
              obtain ⟨S, hSW, hScard⟩ := Finset.exists_subset_card_eq hWs
              have hSY : S ⊆ Y := hSW.trans hWY
              have hS_bound : ((closedN S).card : ℝ) ≤ (C : ℝ) * (m : ℝ) ^ (1 - ε) :=
                hcaseA S hSY hScard
              let W' : Finset V := W \ closedN S
              have hW'ss : W' ⊂ W := by
                refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, ?_⟩
                intro heq
                have hspos : 0 < s := by
                  have hceil_pos :
                      0 < ⌈2 * (C : ℝ) ^ 2 * (Fintype.card V : ℝ) ^ (1 - 2 * ε)⌉₊ :=
                    Nat.ceil_pos.mpr (by positivity)
                  omega
                obtain ⟨v, hvS⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
                have hvW : v ∈ W := hSW hvS
                rw [← heq] at hvW
                exact (Finset.mem_sdiff.mp hvW).2 (Finset.mem_union_left _ hvS)
              obtain ⟨X', t', hX'W', hX'card, hW'card, ⟨fX'⟩⟩ :=
                ih W' hW'ss (Finset.sdiff_subset.trans hWY)
              obtain ⟨fS⟩ := (hcons.induce (↑S : Set V)).hasHom_of_card_le (by simp [hScard]; omega)
              have hdisjSX' : Disjoint S X' := by
                rw [Finset.disjoint_left]
                intro x hxS hxX'
                exact (Finset.mem_sdiff.mp (hX'W' hxX')).2 (Finset.mem_union_left _ hxS)
              have hnoEdge : ∀ u ∈ S, ∀ v ∈ X', ¬ G.Adj u v := by
                intro u huS v hvX' huv
                have hvW' : v ∈ W' := hX'W' hvX'
                have hvY : v ∈ Y := hWY (Finset.sdiff_subset hvW')
                have hvNotS : v ∉ S := fun h ↦ Finset.disjoint_left.mp hdisjSX' h hvX'
                have hvCN : v ∈ closedN S :=
                  Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hvY, hvNotS, u, huS, huv⟩)
                exact (Finset.mem_sdiff.mp hvW').2 hvCN
              refine ⟨S ∪ X', t' + 1, Finset.union_subset hSW (hX'W'.trans Finset.sdiff_subset),
                ?_, ?_, ?_⟩
              · rw [Finset.card_union_of_disjoint hdisjSX', hScard, hX'card]
                ring
              · have hWle : W.card ≤ W'.card + (closedN S).card := by
                  have hsub : W ⊆ W' ∪ closedN S := fun x hx ↦ by
                    by_cases h : x ∈ closedN S
                    · exact Finset.mem_union_right _ h
                    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, h⟩)
                  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
                have hWleR : (W.card : ℝ) ≤ (W'.card : ℝ) + ((closedN S).card : ℝ) := by
                  exact_mod_cast hWle
                push_cast
                linarith
              · let ψ : ↥(↑(S ∪ X') : Set V) → Fin 3 := fun x ↦
                  if hxS : x.1 ∈ S then fS ⟨x.1, hxS⟩
                  else fX' ⟨x.1, (Finset.mem_union.mp (Finset.mem_coe.mp x.2)).resolve_left hxS⟩
                refine ⟨⟨ψ, fun ⟨⟩ e he ↦ ?_⟩⟩
                rw [mem_completeGraphStruct_rel]
                simp only [Function.comp_apply]
                dsimp only [ψ]
                by_cases h0S : (e 0).1 ∈ S <;> by_cases h1S : (e 1).1 ∈ S
                · simp only [h0S, h1S, dite_true]
                  have hrel := fS.map_rel () ![⟨(e 0).1, h0S⟩, ⟨(e 1).1, h1S⟩] he
                  rwa [mem_completeGraphStruct_rel] at hrel
                · exfalso
                  have h1X' : (e 1).1 ∈ X' :=
                    (Finset.mem_union.mp (Finset.mem_coe.mp (e 1).2)).resolve_left h1S
                  exact hnoEdge _ h0S _ h1X' he
                · exfalso
                  have h0X' : (e 0).1 ∈ X' :=
                    (Finset.mem_union.mp (Finset.mem_coe.mp (e 0).2)).resolve_left h0S
                  exact hnoEdge _ h1S _ h0X' he.symm
                · simp only [h0S, h1S, dite_false]
                  have h0X' : (e 0).1 ∈ X' :=
                    (Finset.mem_union.mp (Finset.mem_coe.mp (e 0).2)).resolve_left h0S
                  have h1X' : (e 1).1 ∈ X' :=
                    (Finset.mem_union.mp (Finset.mem_coe.mp (e 1).2)).resolve_left h1S
                  have hrel := fX'.map_rel () ![⟨(e 0).1, h0X'⟩, ⟨(e 1).1, h1X'⟩] he
                  rwa [mem_completeGraphStruct_rel] at hrel
        obtain ⟨X, t, hXY, hXcard, ht_bound, hXhom⟩ := hgreedy Y Finset.Subset.rfl
        refine ⟨X, hXY, hXhom, le_trans (min_le_right _ _) ?_⟩
        -- Deduce `|X| = t * s > C * m^{1 - ε}`.
        have hs_lt_half : (s : ℝ) < (m : ℝ) / 2 := by
          have : 2 * (s : ℝ) < (m : ℝ) := by exact_mod_cast hsmall
          linarith
        have ht_ge : (m : ℝ) / 2 < (t : ℝ) * ((C : ℝ) * (m : ℝ) ^ (1 - ε)) := by linarith
        have hs_ge : 2 * (C : ℝ) ^ 2 * (m : ℝ) ^ (1 - 2 * ε) ≤ (s : ℝ) := by
          have h1 : 2 * (C : ℝ) ^ 2 * (n : ℝ) ^ (1 - 2 * ε) ≤ (s : ℝ) := by
            have hceil : ⌈2 * (C : ℝ) ^ 2 * (n : ℝ) ^ (1 - 2 * ε)⌉₊ ≤ s := by
              dsimp only [n]
              omega
            exact (Nat.le_ceil _).trans (by exact_mod_cast hceil)
          have h2 : (m : ℝ) ^ (1 - 2 * ε) ≤ (n : ℝ) ^ (1 - 2 * ε) :=
            Real.rpow_le_rpow hm_pos.le (by exact_mod_cast hmn) (by linarith)
          calc
            2 * (C : ℝ) ^ 2 * (m : ℝ) ^ (1 - 2 * ε)
                ≤ 2 * (C : ℝ) ^ 2 * (n : ℝ) ^ (1 - 2 * ε) := by gcongr
            _ ≤ (s : ℝ) := h1
        have hX_R : (X.card : ℝ) = (t : ℝ) * (s : ℝ) := by exact_mod_cast hXcard
        rw [hX_R]
        have hdenom_pos : 0 < (C : ℝ) * (m : ℝ) ^ (1 - ε) := by positivity
        have ht_lower : (m : ℝ) ^ ε / (2 * (C : ℝ)) < (t : ℝ) := by
          have hdiv := (div_lt_iff₀ hdenom_pos).mpr ht_ge
          have heq : (m : ℝ) / 2 / ((C : ℝ) * (m : ℝ) ^ (1 - ε)) = (m : ℝ) ^ ε / (2 * (C : ℝ)) := by
            have hm_split : (m : ℝ) = (m : ℝ) ^ ε * (m : ℝ) ^ (1 - ε) := by
              rw [← Real.rpow_add hm_pos, add_sub_cancel, Real.rpow_one]
            have hpow_ne : (m : ℝ) ^ (1 - ε) ≠ 0 := (Real.rpow_pos_of_pos hm_pos _).ne'
            calc
              (m : ℝ) / 2 / ((C : ℝ) * (m : ℝ) ^ (1 - ε))
                  = ((m : ℝ) ^ ε * (m : ℝ) ^ (1 - ε)) / 2 / ((C : ℝ) * (m : ℝ) ^ (1 - ε)) := by
                    rw [← hm_split]
              _ = (m : ℝ) ^ ε / (2 * (C : ℝ)) := by field_simp [hCpos.ne', hpow_ne]
          linarith
        have hprod_eq : (m : ℝ) ^ ε / (2 * (C : ℝ)) * (2 * (C : ℝ) ^ 2 * (m : ℝ) ^ (1 - 2 * ε)) =
            (C : ℝ) * (m : ℝ) ^ (1 - ε) := by
          have hrpow : (m : ℝ) ^ ε * (m : ℝ) ^ (1 - 2 * ε) = (m : ℝ) ^ (1 - ε) := by
            rw [← Real.rpow_add hm_pos]
            congr 1; ring
          calc
            (m : ℝ) ^ ε / (2 * (C : ℝ)) * (2 * (C : ℝ) ^ 2 * (m : ℝ) ^ (1 - 2 * ε))
                = (C : ℝ) * ((m : ℝ) ^ ε * (m : ℝ) ^ (1 - 2 * ε)) := by
                  field_simp [hCpos.ne']
            _ = (C : ℝ) * (m : ℝ) ^ (1 - ε) := by rw [hrpow]
        have hmul := mul_le_mul ht_lower.le hs_ge (by positivity) (by positivity)
        linarith

/-- Elementary logarithm bound: for any `η > 0` and `x > 0`, `Real.log x ≤ x ^ η / η`. -/
theorem log_le_rpow_div {x η : ℝ} (hx : 0 < x) (hη : 0 < η) :
    Real.log x ≤ x ^ η / η := by
  have h1 : Real.log (x ^ η) ≤ x ^ η - 1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx η)
  rw [Real.log_rpow hx] at h1
  rw [le_div_iff₀ hη]
  linarith

/-- **Theorem 6, Part 1 (`thm:genericbounds`, `main.tex:1984–2133`)**: Fix `ε ∈ (0, 1/2)` and a
function `q : ℕ → ℕ` with `q(n) ≥ 3` for all `n ≥ 1` and `q(n) = Ω(n^ε)` (in particular
`q(n) = Θ(n^ε)`). Then there exists an integer function `k(n) = O(n^{1 - 2ε})` such that for every
finite graph `G` on `n` vertices, `G ≤_{k(n)} K_3` implies `G → K_{q(n)}`. -/
theorem approxColoring_width_upper_bound {ε : ℝ} (hε0 : 0 < ε) (hεhalf : ε < 1 / 2)
    (q : ℕ → ℕ) (hq3 : ∀ n, 1 ≤ n → 3 ≤ q n)
    (hq_lb : ∃ c₁ : ℝ, 0 < c₁ ∧ ∃ N₀ : ℕ, ∀ n ≥ N₀, c₁ * (n : ℝ) ^ ε ≤ (q n : ℝ)) :
    ∃ (k : ℕ → ℕ),
      (∃ C_k : ℝ, 0 < C_k ∧ ∀ n, 1 ≤ n → (k n : ℝ) ≤ C_k * (n : ℝ) ^ (1 - 2 * ε)) ∧
      ∀ (V : Type*) [Fintype V] (G : SimpleGraph V),
        KConsistent (RelStructure.ofSimpleGraph G) (completeGraphStruct 3) (k (Fintype.card V)) →
          HasHom (RelStructure.ofSimpleGraph G) (completeGraphStruct (q (Fintype.card V))) := by
  rcases hq_lb with ⟨c₁, hc₁, N_q, hNq⟩
  have h2ε_gt : (1 : ℝ) < (2 : ℝ) ^ ε := Real.one_lt_rpow (by norm_num) hε0
  have hden_pos : 0 < (2 : ℝ) ^ ε - 1 := sub_pos.mpr h2ε_gt
  let C : ℕ := max 1 (⌈6 / (c₁ * ((2 : ℝ) ^ ε - 1))⌉₊ + 1)
  have hC1 : 1 ≤ C := le_max_left _ _
  have hCpos : (0 : ℝ) < (C : ℝ) := by exact_mod_cast hC1
  have hC_bound : 3 / ((C : ℝ) * ((2 : ℝ) ^ ε - 1)) ≤ c₁ / 2 := by
    have hCge : 6 / (c₁ * ((2 : ℝ) ^ ε - 1)) ≤ (C : ℝ) := by
      have h1 : ⌈6 / (c₁ * ((2 : ℝ) ^ ε - 1))⌉₊ ≤ C := by omega
      exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
    rw [div_le_iff₀ (mul_pos hCpos hden_pos)]
    have hmul := (div_le_iff₀ (mul_pos hc₁ hden_pos)).mp hCge
    linarith
  -- Choose `n₀` large enough so `3 * (Nat.log 2 n + 2) ≤ (c₁ / 2) * n^ε`, `n ≥ N_q`, and
  -- `n ≥ ⌈(2 C)^{1/ε}⌉₊`.
  have hlog_bound : ∃ N₁ : ℕ, ∀ n ≥ N₁,
      3 * ((Nat.log 2 n : ℝ) + 2) ≤ (c₁ / 2) * (n : ℝ) ^ ε := by
    let η : ℝ := ε / 2
    have hη0 : 0 < η := by positivity
    let A : ℝ := 3 / (Real.log 2 * η) + 6
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hApos : 0 < A := by positivity
    obtain ⟨N₁, hN₁⟩ := exists_nat_gt ((2 * A / c₁) ^ (1 / η))
    refine ⟨max N₁ 2, fun n hn ↦ ?_⟩
    have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
    have hn1 : 1 ≤ n := by omega
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hnatlog : (Nat.log 2 n : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 := by
      have hpow : (2 : ℝ) ^ (Nat.log 2 n) ≤ (n : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 (by omega)
      have h1 := Real.log_le_log (by positivity) hpow
      rw [Real.log_pow] at h1
      exact (le_div_iff₀ hlog2).mpr h1
    have hlog_rpow : Real.log (n : ℝ) ≤ (n : ℝ) ^ η / η := log_le_rpow_div hnpos hη0
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ η := Real.one_le_rpow (by exact_mod_cast hn1) hη0.le
    have h3log : 3 * ((Nat.log 2 n : ℝ) + 2) ≤ A * (n : ℝ) ^ η := by
      have h1 : (Nat.log 2 n : ℝ) ≤ (n : ℝ) ^ η / (Real.log 2 * η) := by
        calc
          (Nat.log 2 n : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 := hnatlog
          _ ≤ ((n : ℝ) ^ η / η) / Real.log 2 := div_le_div_of_nonneg_right hlog_rpow hlog2.le
          _ = (n : ℝ) ^ η / (Real.log 2 * η) := by rw [div_div, mul_comm]
      dsimp only [A]
      have h2 : 3 * ((n : ℝ) ^ η / (Real.log 2 * η)) =
          3 / (Real.log 2 * η) * (n : ℝ) ^ η := by ring
      nlinarith
    have hA_le : A ≤ (c₁ / 2) * (n : ℝ) ^ η := by
      have hN₁le : (2 * A / c₁) ^ (1 / η) < (n : ℝ) :=
        lt_of_lt_of_le hN₁ (by exact_mod_cast le_trans (le_max_left _ _) hn)
      have hpow := Real.rpow_lt_rpow (by positivity) hN₁le hη0
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hη0.ne', Real.rpow_one] at hpow
      have hmul := (div_lt_iff₀ hc₁).mp hpow
      linarith
    have hmul_η : (n : ℝ) ^ η * (n : ℝ) ^ η = (n : ℝ) ^ ε := by
      rw [← Real.rpow_add hnpos]
      congr 1; dsimp only [η]; ring
    calc
      3 * ((Nat.log 2 n : ℝ) + 2) ≤ A * (n : ℝ) ^ η := h3log
      _ ≤ ((c₁ / 2) * (n : ℝ) ^ η) * (n : ℝ) ^ η :=
            mul_le_mul_of_nonneg_right hA_le (by positivity)
      _ = (c₁ / 2) * ((n : ℝ) ^ η * (n : ℝ) ^ η) := by ring
      _ = (c₁ / 2) * (n : ℝ) ^ ε := by rw [hmul_η]
  rcases hlog_bound with ⟨N₁, hN₁⟩
  let n₀ : ℕ := max (max N_q N₁) (max 2 ⌈(2 * (C : ℝ)) ^ (1 / ε)⌉₊)
  let k : ℕ → ℕ := fun n ↦ max (3 + ⌈2 * (C : ℝ) ^ 2 * (n : ℝ) ^ (1 - 2 * ε)⌉₊) n₀
  refine ⟨k, ?_, ?_⟩
  · -- `k(n) = O(n^{1 - 2ε})`.
    refine ⟨(4 + 2 * (C : ℝ) ^ 2 + (n₀ : ℝ)), by positivity, fun n hn1 ↦ ?_⟩
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ (1 - 2 * ε) :=
      Real.one_le_rpow (by exact_mod_cast hn1) (by linarith)
    have hceil_le : (⌈2 * (C : ℝ) ^ 2 * (n : ℝ) ^ (1 - 2 * ε)⌉₊ : ℝ) ≤
        2 * (C : ℝ) ^ 2 * (n : ℝ) ^ (1 - 2 * ε) + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have hmax_le : (k n : ℝ) ≤
        ((3 + ⌈2 * (C : ℝ) ^ 2 * (n : ℝ) ^ (1 - 2 * ε)⌉₊ : ℕ) : ℝ) + (n₀ : ℝ) := by
      have hnat : k n ≤ 3 + ⌈2 * (C : ℝ) ^ 2 * (n : ℝ) ^ (1 - 2 * ε)⌉₊ + n₀ := by
        dsimp only [k]; omega
      exact_mod_cast hnat
    push_cast at hmax_le
    nlinarith
  · -- Prove `G ≤_{k n} K_3 → G → K_{q n}` for every finite graph `G` on `V`.
    intro V _ G hcons
    classical
    let n := Fintype.card V
    rcases Nat.eq_zero_or_pos n with hn0 | hnpos
    · have hEmpty : IsEmpty V := Fintype.card_eq_zero_iff.mp hn0
      exact ⟨⟨fun x ↦ hEmpty.elim x, fun ⟨⟩ e _ ↦ hEmpty.elim (e 0)⟩⟩
    by_cases hn_small : n < n₀
    · -- `n < n₀ ≤ k n`: `G` is `3`-colorable, and `3 ≤ q n`.
      have h3 : HasHom (RelStructure.ofSimpleGraph G) (completeGraphStruct 3) :=
        hcons.hasHom_of_card_le (by dsimp only [k, n]; omega)
      exact h3.trans (completeGraph_hasHom_of_le (hq3 n hnpos))
    · push Not at hn_small
      have hk1 : 3 + ⌈2 * (C : ℝ) ^ 2 * (n : ℝ) ^ (1 - 2 * ε)⌉₊ ≤ k n := le_max_left _ _
      have hk2 : ⌈(2 * (C : ℝ)) ^ (1 / ε)⌉₊ ≤ k n :=
        (le_max_right 2 _).trans ((le_max_right _ _).trans (le_max_right _ _))
      -- Helper: combine two proper colorings on disjoint subsets `A, B` using `c₁ + c₂` colors.
      have hcombine : ∀ {A B : Finset V} {cA cB : ℕ},
          HasHom ((RelStructure.ofSimpleGraph G).induce (↑A : Set V)) (completeGraphStruct cA) →
          HasHom ((RelStructure.ofSimpleGraph G).induce (↑B : Set V)) (completeGraphStruct cB) →
          HasHom ((RelStructure.ofSimpleGraph G).induce (↑(A ∪ B) : Set V))
            (completeGraphStruct (cA + cB)) := by
        rintro A B cA cB ⟨fA⟩ ⟨fB⟩
        let ψ : ↥(↑(A ∪ B) : Set V) → Fin (cA + cB) := fun x ↦
          if hxA : x.1 ∈ A then ⟨(fA ⟨x.1, hxA⟩).1, by omega⟩
          else ⟨cA + (fB ⟨x.1, (Finset.mem_union.mp (Finset.mem_coe.mp x.2)).resolve_left hxA⟩).1,
            by omega⟩
        refine ⟨⟨ψ, fun ⟨⟩ e he ↦ ?_⟩⟩
        rw [mem_completeGraphStruct_rel]
        simp only [Function.comp_apply]
        dsimp only [ψ]
        by_cases h0A : (e 0).1 ∈ A <;> by_cases h1A : (e 1).1 ∈ A
        · simp only [h0A, h1A, dite_true, ne_eq, Fin.mk.injEq]
          have hrel := fA.map_rel () ![⟨(e 0).1, h0A⟩, ⟨(e 1).1, h1A⟩] he
          rw [mem_completeGraphStruct_rel] at hrel
          exact fun h ↦ hrel (Fin.ext h)
        · simp only [h0A, h1A, dite_true, dite_false, ne_eq, Fin.mk.injEq]
          have := (fA ⟨(e 0).1, h0A⟩).2; omega
        · simp only [h0A, h1A, dite_true, dite_false, ne_eq, Fin.mk.injEq]
          have := (fA ⟨(e 1).1, h1A⟩).2; omega
        · simp only [h0A, h1A, dite_false, ne_eq, Fin.mk.injEq]
          have h0B : (e 0).1 ∈ B :=
            (Finset.mem_union.mp (Finset.mem_coe.mp (e 0).2)).resolve_left h0A
          have h1B : (e 1).1 ∈ B :=
            (Finset.mem_union.mp (Finset.mem_coe.mp (e 1).2)).resolve_left h1A
          have hrel := fB.map_rel () ![⟨(e 0).1, h0B⟩, ⟨(e 1).1, h1B⟩] he
          rw [mem_completeGraphStruct_rel] at hrel
          simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hrel
          intro h
          exact hrel (Fin.ext (by
            change (fB ⟨(e 0).1, h0B⟩ : ℕ) = (fB ⟨(e 1).1, h1B⟩ : ℕ); omega))
      -- Halving lemma: peel `3`-colorable subsets until `|W| ≤ m0 / 2`, using at most
      -- `3 * max 0 (|W| - m0/2) / (C * (m0/2)^{1 - ε}) + (if |W| ≤ m0/2 then 0 else 3)` colors.
      have hhalve : ∀ (m0 : ℕ), 1 ≤ m0 → ∀ (W : Finset V), W.card ≤ m0 →
          ∃ (W' : Finset V) (c : ℕ),
            W' ⊆ W ∧ W'.card ≤ m0 / 2 ∧
            (c : ℝ) ≤ 3 * (max 0 ((W.card : ℝ) - (m0 : ℝ) / 2) /
              ((C : ℝ) * ((m0 : ℝ) / 2) ^ (1 - ε))) +
              (if W.card ≤ m0 / 2 then (0 : ℝ) else 3) ∧
            HasHom ((RelStructure.ofSimpleGraph G).induce (↑(W \ W') : Set V))
              (completeGraphStruct c) := by
        intro m0 hm0 W
        induction W using Finset.strongInduction with
        | H W ih =>
          intro hWm0
          have hm0pos : (0 : ℝ) < (m0 : ℝ) := by exact_mod_cast hm0
          let step : ℝ := (C : ℝ) * ((m0 : ℝ) / 2) ^ (1 - ε)
          have hstep_pos : 0 < step := by dsimp only [step]; positivity
          by_cases hhalf : W.card ≤ m0 / 2
          · refine ⟨W, 0, Finset.Subset.rfl, hhalf, ?_, ?_⟩
            · simp only [Nat.cast_zero, hhalf, ite_true, add_zero]
              have hnonneg : 0 ≤ max 0 ((W.card : ℝ) - (m0 : ℝ) / 2) / step :=
                div_nonneg (le_max_left _ _) hstep_pos.le
              linarith
            · rw [Finset.sdiff_self]
              exact ⟨⟨fun x ↦ False.elim (by simpa using x.2),
                fun ⟨⟩ e _ ↦ False.elim (by simpa using (e 0).2)⟩⟩
          · push Not at hhalf
            obtain ⟨X, hXW, hX3, hXcard⟩ :=
              exists_large_three_colorable_subset G hε0 hεhalf hC1 hk1 hk2 hcons W
            have hWpos : 1 ≤ W.card := by omega
            have hXpos : 1 ≤ X.card := by
              have hmin_pos : 0 < min (W.card : ℝ) ((C : ℝ) * (W.card : ℝ) ^ (1 - ε)) :=
                lt_min (by exact_mod_cast hWpos) (by positivity)
              have : (0 : ℝ) < (X.card : ℝ) := lt_of_lt_of_le hmin_pos hXcard
              exact_mod_cast this
            let W1 := W \ X
            have hW1ss : W1 ⊂ W := Finset.sdiff_ssubset hXW (Finset.card_pos.mp hXpos)
            have hW1_le : W1.card ≤ m0 := (Finset.card_le_card Finset.sdiff_subset).trans hWm0
            obtain ⟨W', c', hW'W1, hW'half, hc', hW1hom⟩ := ih W1 hW1ss hW1_le
            have hW'W : W' ⊆ W := hW'W1.trans Finset.sdiff_subset
            have hunion : W \ W' = X ∪ (W1 \ W') := by
              ext x
              simp only [W1, Finset.mem_sdiff, Finset.mem_union]
              constructor
              · rintro ⟨hxW, hxW'⟩
                by_cases hxX : x ∈ X
                · exact Or.inl hxX
                · exact Or.inr ⟨⟨hxW, hxX⟩, hxW'⟩
              · rintro (hxX | ⟨⟨hxW, _⟩, hxW'⟩)
                · refine ⟨hXW hxX, fun hxW' ↦ (Finset.mem_sdiff.mp (hW'W1 hxW')).2 hxX⟩
                · exact ⟨hxW, hxW'⟩
            refine ⟨W', 3 + c', hW'W, hW'half, ?_, ?_⟩
            · have hnotW : ¬ W.card ≤ m0 / 2 := by omega
              simp only [hnotW, ite_false]
              push_cast
              by_cases hW1half : W1.card ≤ m0 / 2
              · simp only [hW1half, ite_true, add_zero] at hc'
                have hW1R : (W1.card : ℝ) ≤ (m0 : ℝ) / 2 := by
                  have hnat : 2 * W1.card ≤ m0 := by omega
                  have hR : (2 : ℝ) * (W1.card : ℝ) ≤ (m0 : ℝ) := by exact_mod_cast hnat
                  linarith
                have hmax0 : max (0 : ℝ) ((W1.card : ℝ) - (m0 : ℝ) / 2) = 0 :=
                  max_eq_left (by linarith)
                rw [hmax0, zero_div, mul_zero] at hc'
                have hnonneg : 0 ≤ max 0 ((W.card : ℝ) - (m0 : ℝ) / 2) / step :=
                  div_nonneg (le_max_left _ _) hstep_pos.le
                linarith
              · simp only [hW1half, ite_false] at hc'
                have hW1_gt : m0 / 2 < W1.card := by omega
                have hcard_add : W1.card + X.card = W.card :=
                  Finset.card_sdiff_add_card_eq_card hXW
                have hXltW : X.card < W.card := by omega
                have hXgeC : (C : ℝ) * (W.card : ℝ) ^ (1 - ε) ≤ (X.card : ℝ) := by
                  rcases min_cases (W.card : ℝ) ((C : ℝ) * (W.card : ℝ) ^ (1 - ε)) with
                    ⟨heq, _⟩ | ⟨heq, _⟩
                  · rw [heq] at hXcard
                    have : (X.card : ℝ) < (W.card : ℝ) := by exact_mod_cast hXltW
                    linarith
                  · rwa [heq] at hXcard
                have hWR : (m0 : ℝ) / 2 < (W.card : ℝ) := by
                  have hnat : m0 < 2 * W.card := by omega
                  have hR : (m0 : ℝ) < 2 * (W.card : ℝ) := by exact_mod_cast hnat
                  linarith
                have hW1R : (m0 : ℝ) / 2 < (W1.card : ℝ) := by
                  have hnat : m0 < 2 * W1.card := by omega
                  have hR : (m0 : ℝ) < 2 * (W1.card : ℝ) := by exact_mod_cast hnat
                  linarith
                have hstep_le_X : step ≤ (X.card : ℝ) := by
                  have hpow : ((m0 : ℝ) / 2) ^ (1 - ε) ≤ (W.card : ℝ) ^ (1 - ε) :=
                    Real.rpow_le_rpow (by positivity) hWR.le (by linarith)
                  have hmul : step ≤ (C : ℝ) * (W.card : ℝ) ^ (1 - ε) :=
                    mul_le_mul_of_nonneg_left hpow hCpos.le
                  exact hmul.trans hXgeC
                have hW1_sub : (W1.card : ℝ) ≤ (W.card : ℝ) - step := by
                  have hR : (W1.card : ℝ) + (X.card : ℝ) = (W.card : ℝ) := by
                    exact_mod_cast hcard_add
                  linarith
                have hmaxW : max (0 : ℝ) ((W.card : ℝ) - (m0 : ℝ) / 2) =
                    (W.card : ℝ) - (m0 : ℝ) / 2 := max_eq_right (by linarith)
                have hmaxW1 : max (0 : ℝ) ((W1.card : ℝ) - (m0 : ℝ) / 2) =
                    (W1.card : ℝ) - (m0 : ℝ) / 2 := max_eq_right (by linarith)
                rw [hmaxW]
                rw [hmaxW1] at hc'
                have hdiv_le : ((W1.card : ℝ) - (m0 : ℝ) / 2) / step ≤
                    ((W.card : ℝ) - (m0 : ℝ) / 2) / step - 1 := by
                  rw [show ((W.card : ℝ) - (m0 : ℝ) / 2) / step - 1 =
                    ((W.card : ℝ) - (m0 : ℝ) / 2 - step) / step by
                      field_simp [hstep_pos.ne']]
                  exact div_le_div_of_nonneg_right (by linarith) hstep_pos.le
                linarith
            · rw [hunion]
              exact hcombine hX3 hW1hom
      -- Strong induction on `Y.card`: every nonempty `Y` is colorable with at most
      -- `3 / (C * (2^ε - 1)) * |Y|^ε + 3 * (Nat.log 2 |Y| + 2)` colors.
      have hcolor : ∀ (m : ℕ), 1 ≤ m → ∀ (Y : Finset V), Y.card = m →
          ∃ c : ℕ,
            (c : ℝ) ≤ 3 / ((C : ℝ) * ((2 : ℝ) ^ ε - 1)) * (m : ℝ) ^ ε +
              3 * ((Nat.log 2 m : ℝ) + 2) ∧
            HasHom ((RelStructure.ofSimpleGraph G).induce (↑Y : Set V))
              (completeGraphStruct c) := by
        intro m
        induction m using Nat.strongRecOn with
        | ind m ih =>
          intro hm1 Y hYm
          have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
          obtain ⟨W', c₁, hW'Y, hW'half, hc₁_raw, hhom1⟩ := hhalve m hm1 Y (le_of_eq hYm)
          rw [hYm] at hc₁_raw
          have hnotm : ¬ m ≤ m / 2 := by omega
          simp only [hnotm, ite_false] at hc₁_raw
          have hmax_m : max (0 : ℝ) ((m : ℝ) - (m : ℝ) / 2) = (m : ℝ) / 2 := by
            rw [show (m : ℝ) - (m : ℝ) / 2 = (m : ℝ) / 2 by ring]
            exact max_eq_right (by positivity)
          rw [hmax_m] at hc₁_raw
          have hstep_simp : ((m : ℝ) / 2) / ((C : ℝ) * ((m : ℝ) / 2) ^ (1 - ε)) =
              (m : ℝ) ^ ε / ((C : ℝ) * (2 : ℝ) ^ ε) := by
            have hhalf_pos : (0 : ℝ) < (m : ℝ) / 2 := by positivity
            have hsplit : (m : ℝ) / 2 = ((m : ℝ) / 2) ^ ε * ((m : ℝ) / 2) ^ (1 - ε) := by
              rw [← Real.rpow_add hhalf_pos, add_sub_cancel, Real.rpow_one]
            have hdiv : ((m : ℝ) / 2) ^ ε = (m : ℝ) ^ ε / (2 : ℝ) ^ ε :=
              Real.div_rpow hmpos.le (by norm_num) ε
            have hpow_ne : ((m : ℝ) / 2) ^ (1 - ε) ≠ 0 :=
              (Real.rpow_pos_of_pos hhalf_pos (1 - ε)).ne'
            calc
              ((m : ℝ) / 2) / ((C : ℝ) * ((m : ℝ) / 2) ^ (1 - ε))
                  = (((m : ℝ) / 2) ^ ε * ((m : ℝ) / 2) ^ (1 - ε)) /
                      ((C : ℝ) * ((m : ℝ) / 2) ^ (1 - ε)) := by rw [← hsplit]
              _ = ((m : ℝ) / 2) ^ ε / (C : ℝ) := mul_div_mul_right _ _ hpow_ne
              _ = ((m : ℝ) ^ ε / (2 : ℝ) ^ ε) / (C : ℝ) := by rw [hdiv]
              _ = (m : ℝ) ^ ε / ((C : ℝ) * (2 : ℝ) ^ ε) := by
                    rw [div_div, mul_comm ((2 : ℝ) ^ ε)]
          rw [hstep_simp] at hc₁_raw
          rcases Nat.eq_zero_or_pos W'.card with hW'0 | hW'pos
          · have hW'empty : W' = ∅ := Finset.card_eq_zero.mp hW'0
            rw [hW'empty, Finset.sdiff_empty] at hhom1
            refine ⟨c₁, ?_, hhom1⟩
            have hfrac_le : 3 * ((m : ℝ) ^ ε / ((C : ℝ) * (2 : ℝ) ^ ε)) ≤
                3 / ((C : ℝ) * ((2 : ℝ) ^ ε - 1)) * (m : ℝ) ^ ε := by
              rw [show 3 * ((m : ℝ) ^ ε / ((C : ℝ) * (2 : ℝ) ^ ε)) =
                3 / ((C : ℝ) * (2 : ℝ) ^ ε) * (m : ℝ) ^ ε by ring]
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              refine div_le_div_of_nonneg_left (by norm_num) (mul_pos hCpos hden_pos) ?_
              exact mul_le_mul_of_nonneg_left (by linarith) hCpos.le
            have hlog_nn : (0 : ℝ) ≤ (Nat.log 2 m : ℝ) := Nat.cast_nonneg _
            linarith
          · have hW'lt : W'.card < m := by omega
            obtain ⟨c₂, hc₂_bound, hhom2⟩ := ih W'.card hW'lt hW'pos W' rfl
            have hunionY : Y = (Y \ W') ∪ W' := (Finset.sdiff_union_of_subset hW'Y).symm
            refine ⟨c₁ + c₂, ?_, ?_⟩
            · push_cast
              have hW'R : (W'.card : ℝ) ≤ (m : ℝ) / 2 := by
                have hnat : 2 * W'.card ≤ m := by omega
                have hR : (2 : ℝ) * (W'.card : ℝ) ≤ (m : ℝ) := by exact_mod_cast hnat
                linarith
              have hW'pow : (W'.card : ℝ) ^ ε ≤ (m : ℝ) ^ ε / (2 : ℝ) ^ ε := by
                calc
                  (W'.card : ℝ) ^ ε ≤ ((m : ℝ) / 2) ^ ε :=
                    Real.rpow_le_rpow (Nat.cast_nonneg _) hW'R hε0.le
                  _ = (m : ℝ) ^ ε / (2 : ℝ) ^ ε := Real.div_rpow hmpos.le (by norm_num) ε
              have hlog_step : Nat.log 2 W'.card + 1 ≤ Nat.log 2 m := by
                refine Nat.le_log_of_pow_le (by norm_num) ?_
                calc
                  2 ^ (Nat.log 2 W'.card + 1) = 2 * 2 ^ (Nat.log 2 W'.card) := by
                    rw [pow_succ']
                  _ ≤ 2 * W'.card := Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))
                  _ ≤ m := by omega
              have hlog_R : (Nat.log 2 W'.card : ℝ) + 1 ≤ (Nat.log 2 m : ℝ) := by
                exact_mod_cast hlog_step
              have hcoeff : 3 * ((m : ℝ) ^ ε / ((C : ℝ) * (2 : ℝ) ^ ε)) +
                  3 / ((C : ℝ) * ((2 : ℝ) ^ ε - 1)) * ((m : ℝ) ^ ε / (2 : ℝ) ^ ε) =
                  3 / ((C : ℝ) * ((2 : ℝ) ^ ε - 1)) * (m : ℝ) ^ ε := by
                have h2ε_ne : (2 : ℝ) ^ ε ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) ε).ne'
                field_simp [hCpos.ne', hden_pos.ne', h2ε_ne]
                ring
              have hc₂_le : (c₂ : ℝ) ≤
                  3 / ((C : ℝ) * ((2 : ℝ) ^ ε - 1)) * ((m : ℝ) ^ ε / (2 : ℝ) ^ ε) +
                  3 * ((Nat.log 2 W'.card : ℝ) + 2) := by
                have hmul := mul_le_mul_of_nonneg_left hW'pow
                  (by positivity : (0 : ℝ) ≤ 3 / ((C : ℝ) * ((2 : ℝ) ^ ε - 1)))
                linarith
              linarith
            · rw [hunionY]
              exact hcombine hhom1 hhom2
      obtain ⟨c, hc_bound, hhom_univ⟩ := hcolor n hnpos Finset.univ (by simp [n])
      have hnNq : N_q ≤ n := by omega
      have hnN1 : N₁ ≤ n := by omega
      have hterm1 : 3 / ((C : ℝ) * ((2 : ℝ) ^ ε - 1)) * (n : ℝ) ^ ε ≤ (c₁ / 2) * (n : ℝ) ^ ε :=
        mul_le_mul_of_nonneg_right hC_bound (by positivity)
      have hterm2 : 3 * ((Nat.log 2 n : ℝ) + 2) ≤ (c₁ / 2) * (n : ℝ) ^ ε := hN₁ n hnN1
      have hqn_ge : c₁ * (n : ℝ) ^ ε ≤ (q n : ℝ) := hNq n hnNq
      have hc_le_q : c ≤ q n := by
        have hR : (c : ℝ) ≤ (q n : ℝ) := by linarith
        exact_mod_cast hR
      obtain ⟨f⟩ := hhom_univ
      have hhom_G : HasHom (RelStructure.ofSimpleGraph G) (completeGraphStruct c) := by
        refine ⟨⟨fun x ↦ f ⟨x, Finset.mem_univ x⟩, fun ⟨⟩ e he ↦ ?_⟩⟩
        exact f.map_rel () (fun i ↦ ⟨e i, Finset.mem_univ _⟩) he
      exact hhom_G.trans (completeGraph_hasHom_of_le hc_le_q)

end Papers.arxiv_2107_05886
