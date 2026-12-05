module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrzej Dudek, Jarosław Grytczuk, Andrzej
   Ruciński, "Tight multiple twins in permutations", arXiv:2105.02591,
   https://arxiv.org/abs/2105.02591. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2105_02591.TwinEvent

/-!
# Independence and Conditional Probabilities of Twin Occurrences

Formalization of Section 2 (``) of Dudek, Grytczuk, and Ruciński (*Tight multiple
twins in permutations*, `arXiv:2105.02591`), establishing:

1. **Single-occurrence probability (`\eqref{1|k!}`)**: for pairwise disjoint $k$-element position
   sets $A_1, \dots, A_r \subseteq [n]$, the event $\mathcal{E}(A_1, \dots, A_r)$ that a uniform
   random permutation $\Pi_n$ spans $r$-twins on $(A_1, \dots, A_r)$ has probability
   $(k!)^{-(r-1)}$.
2. **Conditional and independence lemma (`\ref{ABCD}`)**: if the first $s$ sets
   $A_1^{(1)}, \dots, A_s^{(1)}$ of the first $r$-tuple are disjoint from all position sets of
   the remaining $t - 1$ tuples, then
   - for $1 \le s \le r - 2$,
     $\mathbb{P}(\mathcal{E}^{(1)} \cap \cdots \cap \mathcal{E}^{(t)}) \le (k!)^{-s}
      \mathbb{P}(\mathcal{E}^{(2)} \cap \cdots \cap \mathcal{E}^{(t)})$, and
   - for $s \ge r - 1$, $\mathcal{E}^{(1)}$ is independent of
     $\bigcap_{i=2}^t \mathcal{E}^{(i)}$ and
     $\mathbb{P}(\mathcal{E}^{(1)} \cap \cdots \cap \mathcal{E}^{(t)}) = (k!)^{-(r-1)}
      \mathbb{P}(\mathcal{E}^{(2)} \cap \cdots \cap \mathcal{E}^{(t)})$.

## Main declarations

- `prob_twinEvent_eq` (`\eqref{1|k!}`)
- `prob_twinEvent_inter_le_of_le` (`\ref{ABCD}`, case $1 \le s \le r - 2$)
- `prob_twinEvent_inter_eq`, `twinEvent_indepSet_iInter` (`\ref{ABCD}`, case $s \ge r - 1$)

## Source correspondence

- `main.tex` (`arXiv:2105.02591`): Section 2 (``),
  Equation `(2.1)` (`\eqref{1|k!}`), and Lemma `2.1` (``).

## Formalization Notes

None.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2105_02591

/-- Discrete measurable space on `Equiv.Perm (Fin n)` for finite probability calculations. -/
local instance instMeasurableSpacePermTwinIndep (n : ℕ) : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤

/-! ### 1. Unified Prefix-Comparison Ratio Identity -/

section PrefixRatio

/-- **Unified prefix-comparison identity**: for `s ≤ r - 1` (`r ≥ 1`), let `E_tail` be the event
`⋂ i ≠ 0, twinEvent (A i)` and `E_prefix` be the event that `A 0` has its first `s` blocks
similar to block `s` of `A 0` alongside `E_tail`. When the first `s` blocks of `A 0` are
disjoint from all blocks of `A 1, ..., A t`,
`#E_prefix * (k!)^s = #E_tail`. -/
private lemma card_prefix_twinEvent_mul_eq {n r t k s : ℕ}
    (hr : 1 ≤ r) (hsr : s ≤ r - 1)
    (A : Fin (t + 1) → DisjointKFamily n r k)
    (hdisj : ∀ (j : Fin s) (i : Fin t) (l : Fin r),
      Disjoint ((A 0).sets ⟨j.1, by omega⟩) ((A i.succ).sets l)) :
    #((Finset.univ : Finset (Equiv.Perm (Fin n))).filter fun π : Equiv.Perm (Fin n) ↦
      @Decidable.decide
        ((∀ j : Fin s,
          Similar (fun m : Fin k ↦ π (finsetOrderEmb ((A 0).sets ⟨j.1, by omega⟩)
            ((A 0).card_eq ⟨j.1, by omega⟩) m))
            (fun m : Fin k ↦ π (finsetOrderEmb ((A 0).sets ⟨s, by omega⟩)
              ((A 0).card_eq ⟨s, by omega⟩) m))) ∧
         (∀ i : Fin t, π ∈ twinEvent (A i.succ)))
        (Classical.propDecidable _)) * (k.factorial ^ s) =
    #((Finset.univ : Finset (Equiv.Perm (Fin n))).filter fun π : Equiv.Perm (Fin n) ↦
      @Decidable.decide (∀ i : Fin t, π ∈ twinEvent (A i.succ)) (Classical.propDecidable _)) := by
  classical
  let A_pref : Fin s → Finset (Fin n) := fun j ↦ (A 0).sets ⟨j.1, by omega⟩
  have hA_pref_card : ∀ j : Fin s, #(A_pref j) = k := fun j ↦ (A 0).card_eq _
  have hA_pref_disj : ∀ j₁ j₂ : Fin s, j₁ ≠ j₂ → Disjoint (A_pref j₁) (A_pref j₂) :=
    fun j₁ j₂ hne ↦ (A 0).pairwise_disjoint _ _ (fun h ↦ hne (Fin.ext (Fin.mk.inj h)))
  let U : Finset (Fin n) := Finset.univ.biUnion A_pref
  let Uc : Finset (Fin n) := Finset.univ \ U
  let refIdx : Fin r := ⟨s, by omega⟩
  have href_sub_Uc : (A 0).sets refIdx ⊆ Uc := by
    intro x hx
    rw [Finset.mem_sdiff]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [Finset.mem_biUnion]
    rintro ⟨j, _, hxA⟩
    have hne : (⟨j.1, by omega⟩ : Fin r) ≠ refIdx := by
      intro h; have := congrArg Fin.val h; dsimp only [refIdx] at this; omega
    exact Finset.disjoint_left.mp ((A 0).pairwise_disjoint _ _ hne) hxA hx
  have hrest_sub_Uc : ∀ (i : Fin t) (l : Fin r), (A i.succ).sets l ⊆ Uc := by
    intro i l x hx
    rw [Finset.mem_sdiff]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [Finset.mem_biUnion]
    rintro ⟨j, _, hxA⟩
    exact Finset.disjoint_left.mp (hdisj j i l) hxA hx
  let AllPerm := (Finset.univ : Finset (Equiv.Perm (Fin n)))
  let E_tail := AllPerm.filter fun π : Equiv.Perm (Fin n) ↦
    @Decidable.decide (∀ i : Fin t, π ∈ twinEvent (A i.succ)) (Classical.propDecidable _)
  let E_weak := AllPerm.filter fun π : Equiv.Perm (Fin n) ↦
    @Decidable.decide
      ((∀ j : Fin s,
        Similar (fun m : Fin k ↦ π (finsetOrderEmb (A_pref j) (hA_pref_card j) m))
          (fun m : Fin k ↦ π (finsetOrderEmb ((A 0).sets refIdx) ((A 0).card_eq refIdx) m))) ∧
       (∀ i : Fin t, π ∈ twinEvent (A i.succ)))
      (Classical.propDecidable _)
  let Restr := {g : Uc → Fin n // Function.Injective g}
  let restrMap : Equiv.Perm (Fin n) → Restr := fun π ↦
    ⟨fun x ↦ π x.1, fun x y hxy ↦ Subtype.ext (π.injective hxy)⟩
  let Img := (Finset.univ : Finset Restr).filter fun g ↦ ∃ π ∈ E_tail, restrMap π = g
  have hcard_tail : #E_tail = ∑ g ∈ Img, #(E_tail.filter fun π ↦ restrMap π = g) := by
    rw [← Finset.card_eq_sum_card_fiberwise (f := restrMap) (t := Img)]
    intro π hπ
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, π, hπ, rfl⟩
  have hcard_weak : #E_weak = ∑ g ∈ Img, #(E_weak.filter fun π ↦ restrMap π = g) := by
    rw [← Finset.card_eq_sum_card_fiberwise (f := restrMap) (t := Img)]
    intro π hπ
    have hπ' := Finset.mem_filter.mp hπ
    rw [@decide_eq_true_eq _ (Classical.propDecidable _)] at hπ'
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, π,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (@decide_eq_true_eq _ (Classical.propDecidable _)).mpr hπ'.2.2⟩, rfl⟩
  have hfib_rel : ∀ g ∈ Img,
      #(E_weak.filter fun π ↦ restrMap π = g) * (k.factorial ^ s) =
        #(E_tail.filter fun π ↦ restrMap π = g) := by
    intro g hg
    obtain ⟨π₀, hπ₀_mem, hπ₀_g⟩ := (Finset.mem_filter.mp hg).2
    have hπ₀_tail := (@decide_eq_true_eq _ (Classical.propDecidable _)).mp
      (Finset.mem_filter.mp hπ₀_mem).2
    let g_ext : Fin n → Fin n := fun x ↦ if hx : x ∈ Uc then g.1 ⟨x, hx⟩ else x
    have hg_ext_inj : Set.InjOn g_ext Uc := by
      intro x hx y hy hxy
      dsimp only [g_ext] at hxy
      rw [dite_eq_left_of_eq_true (eq_true (Finset.mem_coe.mp hx)),
        dite_eq_left_of_eq_true (eq_true (Finset.mem_coe.mp hy))] at hxy
      exact congrArg Subtype.val (g.2 hxy)
    have hπ₀_agree : ∀ x ∈ Uc, π₀ x = g_ext x := by
      intro x hx
      have h1 : (restrMap π₀).1 ⟨x, hx⟩ = g.1 ⟨x, hx⟩ :=
        congrFun (congrArg Subtype.val hπ₀_g) ⟨x, hx⟩
      dsimp only [g_ext]
      rw [dite_eq_left_of_eq_true (eq_true hx)]
      exact h1
    have htail_fib : #(E_tail.filter fun π ↦ restrMap π = g) = (s * k).factorial := by
      have heq_set : (E_tail.filter fun π ↦ restrMap π = g) =
          AllPerm.filter fun π ↦ ∀ x ∈ Uc, π x = g_ext x := by
        ext π
        simp only [E_tail, AllPerm, Finset.mem_filter, Finset.mem_univ, true_and,
          @decide_eq_true_eq _ (Classical.propDecidable _)]
        refine ⟨fun ⟨_, hrg⟩ x hx ↦ ?_, fun hagree ↦ ⟨fun i j₁ j₂ ↦ ?_, ?_⟩⟩
        · have h1 : (restrMap π).1 ⟨x, hx⟩ = g.1 ⟨x, hx⟩ :=
            congrFun (congrArg Subtype.val hrg) ⟨x, hx⟩
          dsimp only [g_ext]
          rw [dite_eq_left_of_eq_true (eq_true hx)]
          exact h1
        · have heq1 :
              (fun m : Fin k ↦ π (finsetOrderEmb ((A i.succ).sets j₁) ((A i.succ).card_eq j₁) m)) =
              fun m : Fin k ↦
                π₀ (finsetOrderEmb ((A i.succ).sets j₁) ((A i.succ).card_eq j₁) m) := by
            refine funext fun m ↦ ?_
            have hm := hrest_sub_Uc i j₁
              (finsetOrderEmb_mem ((A i.succ).sets j₁) ((A i.succ).card_eq j₁) m)
            rw [hagree _ hm, hπ₀_agree _ hm]
          have heq2 :
              (fun m : Fin k ↦ π (finsetOrderEmb ((A i.succ).sets j₂) ((A i.succ).card_eq j₂) m)) =
              fun m : Fin k ↦
                π₀ (finsetOrderEmb ((A i.succ).sets j₂) ((A i.succ).card_eq j₂) m) := by
            refine funext fun m ↦ ?_
            have hm := hrest_sub_Uc i j₂
              (finsetOrderEmb_mem ((A i.succ).sets j₂) ((A i.succ).card_eq j₂) m)
            rw [hagree _ hm, hπ₀_agree _ hm]
          rw [heq1, heq2]
          exact hπ₀_tail i j₁ j₂
        · refine Subtype.ext (funext fun ⟨x, hx⟩ ↦ ?_)
          have h1 := hagree x hx
          dsimp only [g_ext] at h1
          rw [dite_eq_left_of_eq_true (eq_true hx)] at h1
          exact h1
      rw [heq_set]
      have hU_card : #U = s * k := by
        rw [Finset.card_biUnion (fun j₁ _ j₂ _ hne ↦ hA_pref_disj j₁ j₂ hne)]
        simp [hA_pref_card]
      have hU_le : s * k ≤ n := by
        calc
          s * k = #U := hU_card.symm
          _ ≤ #(Finset.univ : Finset (Fin n)) := Finset.card_le_univ _
          _ = n := Fintype.card_fin n
      have hUc_card : #Uc = n - s * k := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
          Fintype.card_fin, hU_card]
      have hsub : Fintype.card (Fin n) - #Uc = s * k := by
        rw [Fintype.card_fin, hUc_card]
        omega
      have hcard_eq := Equiv.Perm.card_filter_eqOn_finset Uc g_ext hg_ext_inj
      rw [hsub] at hcard_eq
      dsimp only [AllPerm]
      convert hcard_eq
    have hweak_fib : #(E_weak.filter fun π ↦ restrMap π = g) * (k.factorial ^ s) =
        (s * k).factorial := by
      let ref : Fin k → Fin n :=
        fun m ↦ g_ext (finsetOrderEmb ((A 0).sets refIdx) ((A 0).card_eq refIdx) m)
      have href : Function.Injective ref := by
        intro m₁ m₂ hm
        have hm₁ := href_sub_Uc (finsetOrderEmb_mem ((A 0).sets refIdx) ((A 0).card_eq refIdx) m₁)
        have hm₂ := href_sub_Uc (finsetOrderEmb_mem ((A 0).sets refIdx) ((A 0).card_eq refIdx) m₂)
        exact (finsetOrderEmb _ _).injective (hg_ext_inj hm₁ hm₂ hm)
      have heq_set : (E_weak.filter fun π ↦ restrMap π = g) =
          AllPerm.filter fun π ↦
            @Decidable.decide
              ((∀ x ∈ (Finset.univ \ Finset.univ.biUnion A_pref : Finset (Fin n)), π x = g_ext x) ∧
               (∀ j : Fin s,
                 Similar (fun m : Fin k ↦ π (finsetOrderEmb (A_pref j) (hA_pref_card j) m)) ref))
              (Classical.propDecidable _) := by
        ext π
        simp only [E_weak, AllPerm, Finset.mem_filter, Finset.mem_univ, true_and,
          @decide_eq_true_eq _ (Classical.propDecidable _)]
        refine ⟨?_, ?_⟩
        · rintro ⟨⟨hsim, _⟩, hrg⟩
          refine ⟨fun x hx ↦ ?_, fun j ↦ ?_⟩
          · have h1 : (restrMap π).1 ⟨x, hx⟩ = g.1 ⟨x, hx⟩ :=
              congrFun (congrArg Subtype.val hrg) ⟨x, hx⟩
            dsimp only [g_ext]
            rw [dite_eq_left_of_eq_true (eq_true hx)]
            exact h1
          · have heq_ref :
                (fun m : Fin k ↦ π (finsetOrderEmb ((A 0).sets refIdx) ((A 0).card_eq refIdx) m)) =
                  ref := by
              refine funext fun m ↦ ?_
              have hm := href_sub_Uc
                (finsetOrderEmb_mem ((A 0).sets refIdx) ((A 0).card_eq refIdx) m)
              let z : Uc := ⟨finsetOrderEmb ((A 0).sets refIdx) ((A 0).card_eq refIdx) m, hm⟩
              have h1 : (restrMap π).1 z = g.1 z :=
                congrFun (congrArg Subtype.val hrg) z
              dsimp only [restrMap, ref, g_ext, z] at h1 ⊢
              rw [dite_eq_left_of_eq_true (eq_true hm)]
              exact h1
            simpa only [heq_ref] using hsim j
        · rintro ⟨hagree, hsim⟩
          refine ⟨?_, ?_⟩
          · refine ⟨fun j ↦ ?_, fun i j₁ j₂ ↦ ?_⟩
            · have heq_ref :
                  (fun m : Fin k ↦
                    π (finsetOrderEmb ((A 0).sets refIdx) ((A 0).card_eq refIdx) m)) = ref := by
                refine funext fun m ↦ ?_
                exact hagree _
                  (href_sub_Uc (finsetOrderEmb_mem ((A 0).sets refIdx) ((A 0).card_eq refIdx) m))
              rw [heq_ref]
              exact hsim j
            · have heq1 :
                  (fun m : Fin k ↦
                    π (finsetOrderEmb ((A i.succ).sets j₁) ((A i.succ).card_eq j₁) m)) =
                  fun m : Fin k ↦
                    π₀ (finsetOrderEmb ((A i.succ).sets j₁) ((A i.succ).card_eq j₁) m) := by
                refine funext fun m ↦ ?_
                have hm := hrest_sub_Uc i j₁
                  (finsetOrderEmb_mem ((A i.succ).sets j₁) ((A i.succ).card_eq j₁) m)
                rw [hagree _ hm, hπ₀_agree _ hm]
              have heq2 :
                  (fun m : Fin k ↦
                    π (finsetOrderEmb ((A i.succ).sets j₂) ((A i.succ).card_eq j₂) m)) =
                  fun m : Fin k ↦
                    π₀ (finsetOrderEmb ((A i.succ).sets j₂) ((A i.succ).card_eq j₂) m) := by
                refine funext fun m ↦ ?_
                have hm := hrest_sub_Uc i j₂
                  (finsetOrderEmb_mem ((A i.succ).sets j₂) ((A i.succ).card_eq j₂) m)
                rw [hagree _ hm, hπ₀_agree _ hm]
              rw [heq1, heq2]
              exact hπ₀_tail i j₁ j₂
          · refine Subtype.ext (funext fun ⟨x, hx⟩ ↦ ?_)
            have h1 := hagree x hx
            dsimp only [g_ext] at h1
            rw [dite_eq_left_of_eq_true (eq_true hx)] at h1
            exact h1
      rw [heq_set]
      exact card_fiber_similar_prefix A_pref hA_pref_card hA_pref_disj href g_ext hg_ext_inj
    rw [htail_fib, hweak_fib]
  rw [hcard_weak, Finset.sum_mul, hcard_tail]
  exact Finset.sum_congr rfl hfib_rel

end PrefixRatio

/-! ### 2. Main Results of Section 2 (`\eqref{1|k!}` and Lemma `\ref{ABCD}`) -/

section Section2Theorems

/-- **Lemma `\ref{ABCD}` (Inequality Case, `s ≤ r - 1`)**: if the union of the first `s`
blocks of `A 0` is disjoint from all blocks of `A 1, ..., A t`, then
`P(⋂ i, twinEvent (A i)) ≤ (k!)⁻¹ ^ s * P(⋂ i ≠ 0, twinEvent (A i))`. -/
theorem prob_twinEvent_inter_le_of_le {n r t k s : ℕ}
    (hr : 1 ≤ r) (hsr : s ≤ r - 1)
    (A : Fin (t + 1) → DisjointKFamily n r k)
    (hdisj : ∀ (j : Fin s) (i : Fin t) (l : Fin r),
      Disjoint ((A 0).sets ⟨j.1, by omega⟩) ((A i.succ).sets l)) :
    (Equiv.Perm.uniformMeasure (Fin n)).real (⋂ i : Fin (t + 1), twinEvent (A i)) ≤
      ((k.factorial : ℝ) ^ s)⁻¹ *
        (Equiv.Perm.uniformMeasure (Fin n)).real (⋂ i : Fin t, twinEvent (A i.succ)) := by
  classical
  let E_tail := (Finset.univ : Finset (Equiv.Perm (Fin n))).filter fun π : Equiv.Perm (Fin n) ↦
    @Decidable.decide (∀ i : Fin t, π ∈ twinEvent (A i.succ)) (Classical.propDecidable _)
  let E_weak := (Finset.univ : Finset (Equiv.Perm (Fin n))).filter fun π : Equiv.Perm (Fin n) ↦
    @Decidable.decide
      ((∀ j : Fin s,
        Similar (fun m : Fin k ↦ π (finsetOrderEmb ((A 0).sets ⟨j.1, by omega⟩)
          ((A 0).card_eq ⟨j.1, by omega⟩) m))
          (fun m : Fin k ↦ π (finsetOrderEmb ((A 0).sets ⟨s, by omega⟩)
            ((A 0).card_eq ⟨s, by omega⟩) m))) ∧
       (∀ i : Fin t, π ∈ twinEvent (A i.succ)))
      (Classical.propDecidable _)
  let E_all := (Finset.univ : Finset (Equiv.Perm (Fin n))).filter fun π : Equiv.Perm (Fin n) ↦
    @Decidable.decide (∀ i : Fin (t + 1), π ∈ twinEvent (A i)) (Classical.propDecidable _)
  have hE_all_sub : E_all ⊆ E_weak := by
    intro π hπ
    rw [Finset.mem_filter, @decide_eq_true_eq _ (Classical.propDecidable _)] at hπ ⊢
    refine ⟨Finset.mem_univ _, fun j ↦ hπ.2 0 ⟨j.1, by omega⟩ ⟨s, by omega⟩, fun i ↦ hπ.2 i.succ⟩
  have hcount_le : #E_all * (k.factorial ^ s) ≤ #E_tail :=
    (Nat.mul_le_mul_right _ (Finset.card_le_card hE_all_sub)).trans_eq
      (card_prefix_twinEvent_mul_eq hr hsr A hdisj)
  have hev_all : (⋂ i : Fin (t + 1), twinEvent (A i)) = (E_all : Set (Equiv.Perm (Fin n))) := by
    ext π; simp [E_all, @decide_eq_true_eq _ (Classical.propDecidable _)]
  have hev_tail : (⋂ i : Fin t, twinEvent (A i.succ)) = (E_tail : Set (Equiv.Perm (Fin n))) := by
    ext π; simp [E_tail, @decide_eq_true_eq _ (Classical.propDecidable _)]
  rw [hev_all, hev_tail, Equiv.Perm.uniformMeasure_real_finset,
    Equiv.Perm.uniformMeasure_real_finset, Fintype.card_fin]
  have hcast : (#E_all : ℝ) * ((k.factorial : ℝ) ^ s) ≤ (#E_tail : ℝ) := by
    exact_mod_cast hcount_le
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hk_pos : (0 : ℝ) < (k.factorial : ℝ) ^ s :=
    pow_pos (Nat.cast_pos.mpr (Nat.factorial_pos k)) s
  have hdenom_eq : (k.factorial : ℝ) ^ s * (n.factorial : ℝ) =
      (n.factorial : ℝ) * (k.factorial : ℝ) ^ s := mul_comm _ _
  rw [inv_mul_eq_div, div_div, ← hdenom_eq, div_le_div_iff₀ hfac_pos (mul_pos hk_pos hfac_pos)]
  nlinarith

/-- **Lemma `\ref{ABCD}` (Equality Case, `s ≥ r - 1`, `r ≥ 2`)**: if the union of the first `s`
blocks of `A 0` is disjoint from all blocks of `A 1, ..., A t`, then
`P(⋂ i, twinEvent (A i)) = (k!)⁻¹ ^ (r - 1) * P(⋂ i ≠ 0, twinEvent (A i))`. -/
theorem prob_twinEvent_inter_eq {n r t k s : ℕ}
    (hr : 2 ≤ r) (hsr : r - 1 ≤ s) (hs_le : s ≤ r)
    (A : Fin (t + 1) → DisjointKFamily n r k)
    (hdisj : ∀ (j : Fin s) (i : Fin t) (l : Fin r),
      Disjoint ((A 0).sets ⟨j.1, by omega⟩) ((A i.succ).sets l)) :
    (Equiv.Perm.uniformMeasure (Fin n)).real (⋂ i : Fin (t + 1), twinEvent (A i)) =
      ((k.factorial : ℝ) ^ (r - 1))⁻¹ *
        (Equiv.Perm.uniformMeasure (Fin n)).real (⋂ i : Fin t, twinEvent (A i.succ)) := by
  classical
  let s₀ : ℕ := r - 1
  have hdisj₀ : ∀ (j : Fin s₀) (i : Fin t) (l : Fin r),
      Disjoint ((A 0).sets ⟨j.1, by omega⟩) ((A i.succ).sets l) :=
    fun j i l ↦ hdisj ⟨j.1, by omega⟩ i l
  let E_tail := (Finset.univ : Finset (Equiv.Perm (Fin n))).filter fun π : Equiv.Perm (Fin n) ↦
    @Decidable.decide (∀ i : Fin t, π ∈ twinEvent (A i.succ)) (Classical.propDecidable _)
  let E_weak := (Finset.univ : Finset (Equiv.Perm (Fin n))).filter fun π : Equiv.Perm (Fin n) ↦
    @Decidable.decide
      ((∀ j : Fin s₀,
        Similar (fun m : Fin k ↦ π (finsetOrderEmb ((A 0).sets ⟨j.1, by omega⟩)
          ((A 0).card_eq ⟨j.1, by omega⟩) m))
          (fun m : Fin k ↦ π (finsetOrderEmb ((A 0).sets ⟨s₀, by omega⟩)
            ((A 0).card_eq ⟨s₀, by omega⟩) m))) ∧
       (∀ i : Fin t, π ∈ twinEvent (A i.succ)))
      (Classical.propDecidable _)
  let E_all := (Finset.univ : Finset (Equiv.Perm (Fin n))).filter fun π : Equiv.Perm (Fin n) ↦
    @Decidable.decide (∀ i : Fin (t + 1), π ∈ twinEvent (A i)) (Classical.propDecidable _)
  have hE_eq : E_all = E_weak := by
    ext π
    simp only [E_all, E_weak, Finset.mem_filter, Finset.mem_univ, true_and,
      @decide_eq_true_eq _ (Classical.propDecidable _)]
    refine ⟨fun hall ↦ ⟨fun j ↦ hall 0 ⟨j.1, by omega⟩ ⟨s₀, by omega⟩, fun i ↦ hall i.succ⟩, ?_⟩
    rintro ⟨hsim, htail⟩ i
    cases i using Fin.cases with
    | zero =>
      intro j₁ j₂
      let refIdx : Fin r := ⟨s₀, by omega⟩
      have h1 : Similar (fun m : Fin k ↦ π (finsetOrderEmb ((A 0).sets j₁) ((A 0).card_eq j₁) m))
          (fun m : Fin k ↦ π (finsetOrderEmb ((A 0).sets refIdx) ((A 0).card_eq refIdx) m)) := by
        by_cases hj₁ : j₁.1 < s₀
        · exact hsim ⟨j₁.1, hj₁⟩
        · have hjeq : j₁ = refIdx := Fin.ext (by dsimp only [refIdx, s₀]; omega)
          subst hjeq
          exact Similar.refl _
      have h2 : Similar (fun m : Fin k ↦ π (finsetOrderEmb ((A 0).sets j₂) ((A 0).card_eq j₂) m))
          (fun m : Fin k ↦ π (finsetOrderEmb ((A 0).sets refIdx) ((A 0).card_eq refIdx) m)) := by
        by_cases hj₂ : j₂.1 < s₀
        · exact hsim ⟨j₂.1, hj₂⟩
        · have hjeq : j₂ = refIdx := Fin.ext (by dsimp only [refIdx, s₀]; omega)
          subst hjeq
          exact Similar.refl _
      exact h1.trans h2.symm
    | succ i => exact htail i
  have hcount_eq : #E_all * (k.factorial ^ s₀) = #E_tail := by
    rw [hE_eq]
    exact card_prefix_twinEvent_mul_eq (by omega : 1 ≤ r) (le_rfl : s₀ ≤ r - 1) A hdisj₀
  have hev_all : (⋂ i : Fin (t + 1), twinEvent (A i)) = (E_all : Set (Equiv.Perm (Fin n))) := by
    ext π; simp [E_all, @decide_eq_true_eq _ (Classical.propDecidable _)]
  have hev_tail : (⋂ i : Fin t, twinEvent (A i.succ)) = (E_tail : Set (Equiv.Perm (Fin n))) := by
    ext π; simp [E_tail, @decide_eq_true_eq _ (Classical.propDecidable _)]
  rw [hev_all, hev_tail, Equiv.Perm.uniformMeasure_real_finset,
    Equiv.Perm.uniformMeasure_real_finset, Fintype.card_fin]
  have hcast : (#E_all : ℝ) * ((k.factorial : ℝ) ^ (r - 1)) = (#E_tail : ℝ) := by
    exact_mod_cast hcount_eq
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hk_pos : (0 : ℝ) < (k.factorial : ℝ) ^ (r - 1) :=
    pow_pos (Nat.cast_pos.mpr (Nat.factorial_pos k)) (r - 1)
  have hdenom_eq : (k.factorial : ℝ) ^ (r - 1) * (n.factorial : ℝ) =
      (n.factorial : ℝ) * (k.factorial : ℝ) ^ (r - 1) := mul_comm _ _
  rw [inv_mul_eq_div, div_div, ← hdenom_eq,
    div_eq_div_iff hfac_pos.ne' (mul_pos hk_pos hfac_pos).ne']
  nlinarith

/-- **Equation `(2.1)` (`\eqref{1|k!}`)**: for `r ≥ 2` and any family `A` of `r` pairwise
disjoint `k`-element subsets of `Fin n`,
`P(twinEvent A) = 1 / (k!) ^ (r - 1)`. -/
theorem prob_twinEvent_eq {n r k : ℕ} (hr : 2 ≤ r) (A : DisjointKFamily n r k) :
    (Equiv.Perm.uniformMeasure (Fin n)).real (twinEvent A) =
      1 / ((k.factorial : ℝ) ^ (r - 1)) := by
  have heq := prob_twinEvent_inter_eq (n := n) (r := r) (t := 0) (k := k) (s := r - 1)
    hr le_rfl (by omega) (fun _ ↦ A) (fun _ i _ ↦ Fin.elim0 i)
  have h1 : (⋂ i : Fin 1, twinEvent ((fun _ : Fin 1 ↦ A) i)) = twinEvent A := by
    ext π; simp
  have h2 : (⋂ i : Fin 0, twinEvent ((fun _ : Fin 1 ↦ A) i.succ)) = Set.univ := by
    ext π; simp
  rw [h1, h2, probReal_univ, mul_one] at heq
  rw [one_div]
  exact heq

/-- **Lemma `\ref{ABCD}` (Mutual Independence Case, `s ≥ r - 1`, `r ≥ 2`)**: if the first `s`
blocks of `A 0` are disjoint from all blocks of `A 1, ..., A t`, then `twinEvent (A 0)`
is independent of `⋂ i ≠ 0, twinEvent (A i)` under `Equiv.Perm.uniformMeasure (Fin n)`. -/
theorem twinEvent_indepSet_iInter {n r t k s : ℕ}
    (hr : 2 ≤ r) (hsr : r - 1 ≤ s) (hs_le : s ≤ r)
    (A : Fin (t + 1) → DisjointKFamily n r k)
    (hdisj : ∀ (j : Fin s) (i : Fin t) (l : Fin r),
      Disjoint ((A 0).sets ⟨j.1, by omega⟩) ((A i.succ).sets l)) :
    IndepSet (twinEvent (A 0)) (⋂ i : Fin t, twinEvent (A i.succ))
      (Equiv.Perm.uniformMeasure (Fin n)) := by
  have hmeas0 : MeasurableSet (twinEvent (A 0)) := MeasurableSpace.measurableSet_top
  have hmeast : MeasurableSet (⋂ i : Fin t, twinEvent (A i.succ)) :=
    MeasurableSpace.measurableSet_top
  rw [indepSet_iff_measure_inter_eq_mul hmeas0 hmeast (Equiv.Perm.uniformMeasure (Fin n)),
    ← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
      (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)),
    ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def, ← measureReal_def]
  have hinter : twinEvent (A 0) ∩ (⋂ i : Fin t, twinEvent (A i.succ)) =
      ⋂ i : Fin (t + 1), twinEvent (A i) := by
    ext π
    simp only [Set.mem_inter_iff, Set.mem_iInter]
    refine ⟨fun ⟨h0, htail⟩ i ↦ Fin.cases h0 htail i, fun hall ↦ ⟨hall 0, fun i ↦ hall i.succ⟩⟩
  have h1 := prob_twinEvent_inter_eq hr hsr hs_le A hdisj
  have h2 := prob_twinEvent_eq hr (A 0)
  rw [hinter, h1, h2, one_div]

end Section2Theorems

end Papers.arxiv_2105_02591
