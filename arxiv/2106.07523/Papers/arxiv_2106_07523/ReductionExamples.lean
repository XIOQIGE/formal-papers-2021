module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robin J. Evans, "Dependency in DAG models
   with Hidden Variables", arXiv:2106.07523v1, https://arxiv.org/abs/2106.07523. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_07523.LinearMinimality
public import Papers.arxiv_2106_07523.MainTheorem

/-!
# Worked Reduction, Minimality, and XOR Realization Examples

Formalizes the three reduction and realization examples of Sections 5 and 7 of
`arXiv:2106.07523v1` under standard Lean axioms:

1. **Seven-vertex minimality counterexample**: `figCounterExADMG`, `figCounterExDistrict`,
   `figCounterExDistrict_properties`, and `figCounterExADMG_properties`, verifying that no
   singleton ancestor deletion applies on the district of `v`, that `ancestors {c, e}` is the
   unique nonempty almost-encapsulated ancestral hull on `district v \ {v}`, and that `algMini1`
   recovers the minimal two-vertex subgraph `{v, w}` (``, ``).
2. **Six-vertex directed MArG reduction and clamped XOR realization**: `figExm0ADMG`,
   `figExm0Spanning`, `figExm0DistrictSpan`, `figExm0Reduced`, `figExm0XorVec`, and
   `figExm0_properties`, verifying `w → v` in the arid projection, spanning-tree and
   almost-encapsulated vertex reduction, `RealizesEqualIndep`, and the clamped binary XOR gate
   equations forcing `X_v = x_w` with mutually independent `(X_a, X_b, X_c)` (``).
3. **Five-vertex bidirected MArG reduction and XOR realization**: `figExm1ADMG`,
   `figExm1SpanningB`, `figExm1AltTree`, `figExm1XorVec`, and `figExm1_properties`, verifying
   `v ↔ w` in the arid projection, simultaneous leaf deletion of `c`, `RealizesEqualIndep`,
   explicit XOR equations `X_v = X_w = H_1 ⊕ H_2 ⊕ H_3` with mutually independent
   `(X_v, X_a, X_b)`, the alternative spanning tree reducing `{a, c}` (``),
   and Algorithm 7.1 (`algMini1If` on bridge `a ↔ w`, `algMini1`, and `algMiniStepCount`).

## Main declarations

- `Papers.arxiv_2106_07523.figCounterExADMG`
- `Papers.arxiv_2106_07523.figCounterExDistrict`
- `Papers.arxiv_2106_07523.figCounterExDistrict_properties`
- `Papers.arxiv_2106_07523.figCounterExADMG_properties`
- `Papers.arxiv_2106_07523.figExm0ADMG`
- `Papers.arxiv_2106_07523.figExm0Spanning`
- `Papers.arxiv_2106_07523.figExm0DistrictSpan`
- `Papers.arxiv_2106_07523.figExm0Reduced`
- `Papers.arxiv_2106_07523.figExm0XorVec`
- `Papers.arxiv_2106_07523.figExm0_properties`
- `Papers.arxiv_2106_07523.figExm1ADMG`
- `Papers.arxiv_2106_07523.figExm1SpanningB`
- `Papers.arxiv_2106_07523.figExm1AltTree`
- `Papers.arxiv_2106_07523.figExm1XorVec`
- `Papers.arxiv_2106_07523.figExm1_properties`

## Source correspondence

- `` and `` (Section 5, lines 991–1041),
  `` (lines 1458–1677 and Section 7, lines 1912–1943), and
  `` (lines 1679–1798 and Section 7, lines 1947–1970) of `arXiv:2106.07523v1`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2106_07523

open Finset Function MeasureTheory ProbabilityTheory ProbabilityTheory.MixedGraph Relation Set
  SimpleGraph
open scoped ENNReal ProbabilityTheory

/-! ### Internal helpers for finite DAGs, finite trees, and binary bijections -/

private lemma isAcyclic_of_rank {n : ℕ} {D : Digraph (Fin n)} (rk : Fin n → ℕ)
    (hlt : ∀ ⦃u v : Fin n⦄, D.Adj u v → rk u < rk v) : D.IsAcyclic := by
  rw [Digraph.isAcyclic_iff]
  have htr : ∀ {u v : Fin n}, TransGen D.Adj u v → rk u < rk v := fun h ↦ by
    induction h with
    | single hadj => exact hlt hadj
    | tail _ hadj ih => exact ih.trans (hlt hadj)
  exact fun v hvv ↦ Nat.lt_irrefl (rk v) (htr hvv)

private lemma isTree_of_connected_sum_degrees {n : ℕ} (hn : 1 ≤ n) {T : SimpleGraph (Fin n)}
    [DecidableRel T.Adj] (hreach : ∀ u : Fin n, T.Reachable ⟨0, by omega⟩ u)
    (hdeg : ∑ v : Fin n, T.degree v = 2 * (n - 1)) : T.IsTree := by
  have hconn : T.Connected :=
    { nonempty := ⟨⟨0, by omega⟩⟩
      preconnected := fun u w ↦ (hreach u).symm.trans (hreach w) }
  refine SimpleGraph.isTree_iff_connected_and_card.mpr ⟨hconn, ?_⟩
  rw [Nat.card_eq_fintype_card, T.card_edgeSet, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hsum := T.sum_degrees_eq_twice_card_edges
  omega

private lemma eq_of_reachable_isolated {V : Type*} {B : SimpleGraph V} {u₀ v : V}
    (hiso : ∀ w, ¬ B.Adj u₀ w) (h : B.Reachable u₀ v) : u₀ = v := by
  rcases h with ⟨p⟩
  cases p with
  | nil => rfl
  | @cons _ w _ hadj _ => exact False.elim (hiso w hadj)

private lemma arcCount_eq_sum_card_filter {U : Type*} [Fintype U] (D : Digraph U)
    [DecidableRel D.Adj] :
    D.arcCount = ∑ u : U, (Finset.univ.filter (fun w ↦ D.Adj u w)).card := by
  rw [← D.sum_outDegree_eq_arcCount]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [D.outDegree_eq_ncard, ← Set.ncard_coe_finset]
  congr 1; ext w; simp [Digraph.mem_outNeighborSet_iff]

private lemma map_pi_fairCoinBit_equiv {n : ℕ} (ψ : (Fin n → Bool) ≃ (Fin n → Bool)) :
    (Measure.pi fun _ : Fin n ↦ fairCoinBit).map ψ = Measure.pi fun _ : Fin n ↦ fairCoinBit := by
  classical
  have hm : Measurable ψ := Measurable.of_discrete
  ext A _
  have hdecomp : ∀ ν : Measure (Fin n → Bool),
      ν A = ∑ y ∈ Finset.univ.filter (· ∈ A), ν {y} := fun ν ↦ by
    conv_lhs =>
      rw [show A = ⋃ y ∈ Finset.univ.filter (· ∈ A), ({y} : Set (Fin n → Bool)) by ext; simp]
    exact measure_biUnion_finset (fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne)
      (fun y _ ↦ measurableSet_singleton y)
  rw [hdecomp ((Measure.pi fun _ : Fin n ↦ fairCoinBit).map ψ),
    hdecomp (Measure.pi fun _ : Fin n ↦ fairCoinBit)]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Measure.map_apply hm (measurableSet_singleton y),
    show ψ ⁻¹' ({y} : Set (Fin n → Bool)) = {ψ.symm y} by ext; simp [ψ.eq_symm_apply],
    ← Measure.infinitePi_eq_pi,
    Measure.infinitePi_singleton_of_fintype, Measure.infinitePi_singleton_of_fintype]
  simp [fairCoinBit_singleton]

/-! ### 1. Seven-vertex minimality counterexample (``, ``) -/

/-- Seven-vertex ADMG on `Fin 7` (`0 = w`, `1 = v`, `2 = c`, `3 = b`, `4 = a`, `5 = d`, `6 = e`),
with directed arcs `4 → 3 → 2 → 1`, `0 → 1`, `5 → 6 → 1` and bidirected edges
`2 ↔ 6`, `4 ↔ 5`, `3 ↔ 5`, `4 ↔ 2`, `1 ↔ 5`.

Source correspondence: `` and `` (lines 991–1041) of
`arXiv:2106.07523v1`. -/
def figCounterExADMG : MixedGraph (Fin 7) where
  dir := ⟨fun u v ↦
    (u = 4 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
      (u = 0 ∧ v = 1) ∨ (u = 6 ∧ v = 1) ∨ (u = 5 ∧ v = 6)⟩
  bidir :=
    { Adj := fun u v ↦
        (u = 2 ∧ v = 6) ∨ (u = 6 ∧ v = 2) ∨
          (u = 4 ∧ v = 5) ∨ (u = 5 ∧ v = 4) ∨
          (u = 3 ∧ v = 5) ∨ (u = 5 ∧ v = 3) ∨
          (u = 4 ∧ v = 2) ∨ (u = 2 ∧ v = 4) ∨
          (u = 1 ∧ v = 5) ∨ (u = 5 ∧ v = 1)
      symm := ⟨fun u v h ↦ by fin_cases u <;> fin_cases v <;> simp_all⟩
      loopless := ⟨fun u h ↦ by fin_cases u <;> simp_all⟩ }

/-- Induced six-vertex district ADMG on `Fin 6` (`0 = v`, `1 = c`, `2 = b`, `3 = a`, `4 = d`,
`5 = e`) representing `figCounterExADMG.district 1`, with directed converging forest
`3 → 2 → 1 → 0`, `4 → 5 → 0` onto `{0}` and bidirected spanning tree
`1 ↔ 5`, `3 ↔ 4`, `2 ↔ 4`, `3 ↔ 1`, `0 ↔ 4`.

Source correspondence: `` and `` (lines 991–1041) of
`arXiv:2106.07523v1`. -/
def figCounterExDistrict : MixedGraph (Fin 6) where
  dir := ⟨fun u v ↦
    (u = 3 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨
      (u = 4 ∧ v = 5) ∨ (u = 5 ∧ v = 0)⟩
  bidir :=
    { Adj := fun u v ↦
        (u = 1 ∧ v = 5) ∨ (u = 5 ∧ v = 1) ∨
          (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 3) ∨
          (u = 2 ∧ v = 4) ∨ (u = 4 ∧ v = 2) ∨
          (u = 3 ∧ v = 1) ∨ (u = 1 ∧ v = 3) ∨
          (u = 0 ∧ v = 4) ∨ (u = 4 ∧ v = 0)
      symm := ⟨fun u v h ↦ by fin_cases u <;> fin_cases v <;> simp_all⟩
      loopless := ⟨fun u h ↦ by fin_cases u <;> simp_all⟩ }

/-- Decidable directed adjacency on `figCounterExADMG`. -/
instance instDecidableDirFigCounterExADMG : DecidableRel figCounterExADMG.dir.Adj :=
  fun u v ↦ decidable_of_iff
    ((u = 4 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
      (u = 0 ∧ v = 1) ∨ (u = 6 ∧ v = 1) ∨ (u = 5 ∧ v = 6))
    (by simp [figCounterExADMG])

/-- Decidable bidirected adjacency on `figCounterExADMG`. -/
instance instDecidableBidirFigCounterExADMG : DecidableRel figCounterExADMG.bidir.Adj :=
  fun u v ↦ decidable_of_iff
    ((u = 2 ∧ v = 6) ∨ (u = 6 ∧ v = 2) ∨
      (u = 4 ∧ v = 5) ∨ (u = 5 ∧ v = 4) ∨
      (u = 3 ∧ v = 5) ∨ (u = 5 ∧ v = 3) ∨
      (u = 4 ∧ v = 2) ∨ (u = 2 ∧ v = 4) ∨
      (u = 1 ∧ v = 5) ∨ (u = 5 ∧ v = 1))
    (by simp [figCounterExADMG])

private instance instDecidableBidirFigCounterExDistrict :
    DecidableRel figCounterExDistrict.bidir.Adj :=
  fun u v ↦ by unfold figCounterExDistrict; dsimp only; infer_instance

private lemma figCounterEx_bidir_map_iff :
    ∀ av ∈ ({1, 2, 3, 4, 5, 6} : Finset (Fin 7)),
    ∀ bv ∈ ({1, 2, 3, 4, 5, 6} : Finset (Fin 7)),
      (figCounterExDistrict.bidir.Adj ⟨av.1 - 1, by omega⟩ ⟨bv.1 - 1, by omega⟩ ↔
        figCounterExADMG.bidir.Adj av bv) := by
  decide

private lemma figCounterExDistrict_reflTransGen_iff {x y : Fin 6} :
    ReflTransGen figCounterExDistrict.dir.Adj x y ↔
      x = y ∨ (x = 3 ∧ (y = 2 ∨ y = 1 ∨ y = 0)) ∨ (x = 2 ∧ (y = 1 ∨ y = 0)) ∨
        (x = 1 ∧ y = 0) ∨ (x = 4 ∧ (y = 5 ∨ y = 0)) ∨ (x = 5 ∧ y = 0) := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · induction h with
    | refl => exact .inl rfl
    | @tail b c _ hbc ih =>
      fin_cases x <;> fin_cases b <;> fin_cases c <;> simp [figCounterExDistrict] at hbc ih ⊢
  · rintro (rfl | ⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩)
    · exact .refl
    · exact .single (by simp [figCounterExDistrict])
    · exact (ReflTransGen.single
        (by simp [figCounterExDistrict] : figCounterExDistrict.dir.Adj 3 2)).tail
        (by simp [figCounterExDistrict])
    · exact ((ReflTransGen.single
        (by simp [figCounterExDistrict] : figCounterExDistrict.dir.Adj 3 2)).tail
        (by simp [figCounterExDistrict] : figCounterExDistrict.dir.Adj 2 1)).tail
        (by simp [figCounterExDistrict])
    · exact .single (by simp [figCounterExDistrict])
    · exact (ReflTransGen.single
        (by simp [figCounterExDistrict] : figCounterExDistrict.dir.Adj 2 1)).tail
        (by simp [figCounterExDistrict])
    · exact .single (by simp [figCounterExDistrict])
    · exact .single (by simp [figCounterExDistrict])
    · exact (ReflTransGen.single
        (by simp [figCounterExDistrict] : figCounterExDistrict.dir.Adj 4 5)).tail
        (by simp [figCounterExDistrict])
    · exact .single (by simp [figCounterExDistrict])

private lemma figCounterExDistrict_ancestors_15 :
    figCounterExDistrict.ancestors ({1, 5} : Set (Fin 6)) = ({1, 2, 3, 4, 5} : Set (Fin 6)) := by
  ext x
  simp only [MixedGraph.mem_ancestors_iff, figCounterExDistrict_reflTransGen_iff]
  fin_cases x <;> simp

/-- Verification of `` on `figCounterExDistrict`: `bidir` is a spanning tree,
`dir` is a converging forest onto `{0}` (`{v}`), no non-`v` singleton ancestor set `ancestors {u}`
is almost encapsulated, and `ancestors {1, 5}` (`= {c, b, a, d, e}`) is the unique nonempty
ancestral subset of `{v}ᶜ` that is almost encapsulated.

Source correspondence: `` and `` (lines 991–1041) of
`arXiv:2106.07523v1`. -/
theorem figCounterExDistrict_properties :
    let H := figCounterExDistrict
    H.IsADMG ∧
      H.bidir.IsTree ∧
      IsConvergingForest H.dir ({0} : Set (Fin 6)) ∧
      (∀ u : Fin 6, u ≠ 0 → ¬ IsAlmostEncapsulated H (H.ancestors {u})) ∧
      IsAlmostEncapsulated H (H.ancestors ({1, 5} : Set (Fin 6))) ∧
      (∀ A : Set (Fin 6), A.Nonempty → A ⊆ ({0}ᶜ : Set (Fin 6)) →
        (IsAlmostEncapsulated H (H.ancestors A) ↔
          H.ancestors A = H.ancestors ({1, 5} : Set (Fin 6)))) := by
  intro H
  let rk : Fin 6 → ℕ
    | 0 => 5
    | 1 => 3
    | 2 => 2
    | 3 => 1
    | 4 => 0
    | 5 => 4
  have hacyc : H.dir.IsAcyclic := isAcyclic_of_rank rk fun u v h ↦ by
    fin_cases u <;> fin_cases v <;> simp [H, figCounterExDistrict, rk] at h ⊢
  have hadmg : H.IsADMG := isADMG_iff.mpr hacyc
  have h04 : H.bidir.Reachable 0 4 := SimpleGraph.Adj.reachable (by simp [H, figCounterExDistrict])
  have h42 : H.bidir.Reachable 4 2 := SimpleGraph.Adj.reachable (by simp [H, figCounterExDistrict])
  have h43 : H.bidir.Reachable 4 3 := SimpleGraph.Adj.reachable (by simp [H, figCounterExDistrict])
  have h31 : H.bidir.Reachable 3 1 := SimpleGraph.Adj.reachable (by simp [H, figCounterExDistrict])
  have h15 : H.bidir.Reachable 1 5 := SimpleGraph.Adj.reachable (by simp [H, figCounterExDistrict])
  have htree : H.bidir.IsTree := by
    refine isTree_of_connected_sum_degrees (by omega) (fun u ↦ ?_) (by decide)
    fin_cases u
    · exact .refl 0
    · exact h04.trans (h43.trans h31)
    · exact h04.trans h42
    · exact h04.trans h43
    · exact h04
    · exact h04.trans (h43.trans (h31.trans h15))
  have hF : IsConvergingForest H.dir ({0} : Set (Fin 6)) := by
    refine isConvergingForest_iff_of_finite.mpr ⟨hacyc, fun b hb ↦ ?_, fun u hu ↦ ?_⟩
    · rcases Set.mem_singleton_iff.mp hb with rfl
      ext w; simp [Digraph.mem_outNeighborSet_iff, H, figCounterExDistrict]
    · fin_cases u
      · exact (hu rfl).elim
      · exact ⟨0, by simp [H, figCounterExDistrict],
          fun w hw ↦ by fin_cases w <;> simp [H, figCounterExDistrict] at hw ⊢⟩
      · exact ⟨1, by simp [H, figCounterExDistrict],
          fun w hw ↦ by fin_cases w <;> simp [H, figCounterExDistrict] at hw ⊢⟩
      · exact ⟨2, by simp [H, figCounterExDistrict],
          fun w hw ↦ by fin_cases w <;> simp [H, figCounterExDistrict] at hw ⊢⟩
      · exact ⟨5, by simp [H, figCounterExDistrict],
          fun w hw ↦ by fin_cases w <;> simp [H, figCounterExDistrict] at hw ⊢⟩
      · exact ⟨0, by simp [H, figCounterExDistrict],
          fun w hw ↦ by fin_cases w <;> simp [H, figCounterExDistrict] at hw ⊢⟩
  have henc15 : IsAlmostEncapsulated H (H.ancestors ({1, 5} : Set (Fin 6))) := by
    have hconn0 : (H.induce ({0} : Set (Fin 6))).bidir.Connected :=
      { nonempty := ⟨⟨0, rfl⟩⟩
        preconnected := fun a b ↦ Subsingleton.elim a b ▸ .refl a }
    have h := isAlmostEncapsulated_compl_of_isTree_induce htree ⟨0, rfl⟩ hconn0
    have hcompl : (({0} : Set (Fin 6))ᶜ) = H.ancestors ({1, 5} : Set (Fin 6)) := by
      rw [figCounterExDistrict_ancestors_15]; ext x; fin_cases x <;> simp
    rwa [hcompl] at h
  have huniq_all : ∀ A : Set (Fin 6), A.Nonempty → A ⊆ ({0}ᶜ : Set (Fin 6)) →
      IsAlmostEncapsulated H (H.ancestors A) →
      H.ancestors A = H.ancestors ({1, 5} : Set (Fin 6)) := by
    intro A hAne hAsub hencA
    let D := H.ancestors A
    have hDB : D ⊆ Set.univ \ ({0} : Set (Fin 6)) :=
      ancestors_subset_sdiff_of_isConvergingForest hF fun x hx ↦ ⟨trivial, hAsub hx⟩
    have h0Dc : (0 : Fin 6) ∈ Dᶜ := fun h0D ↦ (hDB h0D).2 rfl
    have hconnDc : (H.bidir.induce Dᶜ).Connected := by
      have htrDc := isTree_bidir_induce_compl_of_isAlmostEncapsulated htree ⟨0, h0Dc⟩ hencA
      rw [H.bidir_induce] at htrDc
      exact htrDc.connected
    have hancD : H.dir.IsAncestralSet D := by
      change H.dir.IsAncestralSet (H.ancestors A)
      rw [H.ancestors_def]; exact H.dir.isAncestralSet_ancestorSet A
    by_cases h4D : (4 : Fin 6) ∈ D
    · have hiso0 : ∀ w : ↥(Dᶜ), ¬ (H.bidir.induce Dᶜ).Adj ⟨0, h0Dc⟩ w := fun ⟨w, hwDc⟩ hadj ↦ by
        have hadj' : H.bidir.Adj 0 w := hadj
        have hw4 : w = 4 := by fin_cases w <;> simp [H, figCounterExDistrict] at hadj' ⊢
        exact hwDc (hw4 ▸ h4D)
      have hDc_eq0 : ∀ x : Fin 6, x ∈ Dᶜ → x = 0 := fun x hxDc ↦
        (congrArg Subtype.val
          (eq_of_reachable_isolated hiso0 (hconnDc.preconnected ⟨0, h0Dc⟩ ⟨x, hxDc⟩))).symm
      rw [figCounterExDistrict_ancestors_15]
      ext x
      fin_cases x
      · exact iff_of_false h0Dc (by simp)
      · exact iff_of_true (by_contra fun hxDc ↦ absurd (hDc_eq0 1 hxDc) (by decide)) (by simp)
      · exact iff_of_true (by_contra fun hxDc ↦ absurd (hDc_eq0 2 hxDc) (by decide)) (by simp)
      · exact iff_of_true (by_contra fun hxDc ↦ absurd (hDc_eq0 3 hxDc) (by decide)) (by simp)
      · exact iff_of_true h4D (by simp)
      · exact iff_of_true (by_contra fun hxDc ↦ absurd (hDc_eq0 5 hxDc) (by decide)) (by simp)
    · have h5Dc : (5 : Fin 6) ∈ Dᶜ := fun h5D ↦
        h4D (hancD (by simp [H, figCounterExDistrict] : H.dir.Adj 4 5) h5D)
      obtain ⟨a₀, ha₀A⟩ := hAne
      have ha₀D : a₀ ∈ D := H.subset_ancestors A ha₀A
      have h3D : (3 : Fin 6) ∈ D := by
        fin_cases a₀
        · exact (h0Dc ha₀D).elim
        · exact hancD (by simp [H, figCounterExDistrict] : H.dir.Adj 3 2)
            (hancD (by simp [H, figCounterExDistrict] : H.dir.Adj 2 1) ha₀D)
        · exact hancD (by simp [H, figCounterExDistrict] : H.dir.Adj 3 2) ha₀D
        · exact ha₀D
        · exact (h4D ha₀D).elim
        · exact (h5Dc ha₀D).elim
      obtain ⟨p⟩ := hconnDc.preconnected ⟨5, h5Dc⟩ ⟨0, h0Dc⟩
      have htrap : ∀ {x y : ↥(Dᶜ)}, (H.bidir.induce Dᶜ).Walk x y →
          (x.1 = 1 ∨ x.1 = 5) → (y.1 = 1 ∨ y.1 = 5) := by
        intro x y q
        induction q with
        | nil => exact id
        | @cons x z y hadj _ ih =>
          intro hx15
          apply ih
          have hadj' : H.bidir.Adj x.1 z.1 := hadj
          have hz_ne3 : z.1 ≠ 3 := fun h3 ↦ z.2 (h3 ▸ h3D)
          rcases hx15 with hx1 | hx5
          · rw [hx1] at hadj'
            rcases z with ⟨zv, hzv⟩
            fin_cases zv <;> simp [H, figCounterExDistrict] at hadj' hz_ne3 ⊢
          · rw [hx5] at hadj'
            rcases z with ⟨zv, hzv⟩
            fin_cases zv <;> simp [H, figCounterExDistrict] at hadj' ⊢
      have h0_15 := htrap p (.inr rfl)
      simp at h0_15
  have hno_single : ∀ u : Fin 6, u ≠ 0 → ¬ IsAlmostEncapsulated H (H.ancestors {u}) := by
    intro u hu0 henc_u
    have heq := huniq_all {u} ⟨u, rfl⟩
      (fun x hx ↦ by rw [Set.mem_singleton_iff.mp hx]; exact hu0) henc_u
    rw [figCounterExDistrict_ancestors_15] at heq
    fin_cases u
    · exact hu0 rfl
    · have hm : (5 : Fin 6) ∈ ({1, 2, 3, 4, 5} : Set (Fin 6)) := by simp
      rw [← heq, MixedGraph.mem_ancestors_iff] at hm
      rcases hm with ⟨z, rfl : z = 1, h51⟩
      rw [figCounterExDistrict_reflTransGen_iff] at h51; simp at h51
    · have hm : (5 : Fin 6) ∈ ({1, 2, 3, 4, 5} : Set (Fin 6)) := by simp
      rw [← heq, MixedGraph.mem_ancestors_iff] at hm
      rcases hm with ⟨z, rfl : z = 2, h52⟩
      rw [figCounterExDistrict_reflTransGen_iff] at h52; simp at h52
    · have hm : (5 : Fin 6) ∈ ({1, 2, 3, 4, 5} : Set (Fin 6)) := by simp
      rw [← heq, MixedGraph.mem_ancestors_iff] at hm
      rcases hm with ⟨z, rfl : z = 3, h53⟩
      rw [figCounterExDistrict_reflTransGen_iff] at h53; simp at h53
    · have hm : (3 : Fin 6) ∈ ({1, 2, 3, 4, 5} : Set (Fin 6)) := by simp
      rw [← heq, MixedGraph.mem_ancestors_iff] at hm
      rcases hm with ⟨z, rfl : z = 4, h34⟩
      rw [figCounterExDistrict_reflTransGen_iff] at h34; simp at h34
    · have hm : (3 : Fin 6) ∈ ({1, 2, 3, 4, 5} : Set (Fin 6)) := by simp
      rw [← heq, MixedGraph.mem_ancestors_iff] at hm
      rcases hm with ⟨z, rfl : z = 5, h35⟩
      rw [figCounterExDistrict_reflTransGen_iff] at h35; simp at h35
  exact ⟨hadmg, htree, hF, hno_single, henc15, fun A hne hsub ↦
    ⟨huniq_all A hne hsub, fun heq ↦ heq ▸ henc15⟩⟩

/-- Verification of `algMini1` and binary equal-variable realizability on `figCounterExADMG`:
`0 = w` lies outside `district 1` (`district v = {1, 2, 3, 4, 5, 6}`), `algMini1` (`else` branch)
immediately returns `{1, 0}` (`{v, w}`) in linear step count `≤ 10 * 7 + 2`, and `figCounterExADMG`
realizes `X_v = X_w` independently of all remaining observed variables.

Source correspondence: ``, ``, and ``
(lines 991–1041 and 1126–1154) of `arXiv:2106.07523v1`. -/
theorem figCounterExADMG_properties :
    figCounterExADMG.IsADMG ∧
      figCounterExADMG.district 1 = ({1, 2, 3, 4, 5, 6} : Set (Fin 7)) ∧
      (0 : Fin 7) ∉ figCounterExADMG.district 1 ∧
      (∃ hTv : (figCounterExADMG.induce (figCounterExADMG.district 1)).bidir.IsTree,
        algMini1 hTv 0 = ({1, 0} : Set (Fin 7)) ∧
          algMiniStepCount hTv 0 ≤ 10 * Fintype.card (Fin 7) + 2) ∧
      RealizesEqualIndep figCounterExADMG Bool fairCoinBit 1 0 := by
  let rk : Fin 7 → ℕ
    | 0 => 0
    | 1 => 6
    | 2 => 3
    | 3 => 2
    | 4 => 1
    | 5 => 4
    | 6 => 5
  have hacyc : figCounterExADMG.dir.IsAcyclic := isAcyclic_of_rank rk fun u v h ↦ by
    fin_cases u <;> fin_cases v <;> simp [figCounterExADMG, rk] at h ⊢
  have hadmg : figCounterExADMG.IsADMG := isADMG_iff.mpr hacyc
  have hiso0 : ∀ w : Fin 7, ¬ figCounterExADMG.bidir.Adj 0 w := fun w hw ↦ by
    fin_cases w <;> simp [figCounterExADMG] at hw
  have h0_not_dist : (0 : Fin 7) ∉ figCounterExADMG.district 1 := fun h0 ↦ by
    have heq := eq_of_reachable_isolated hiso0 (figCounterExADMG.mem_district_iff.mp h0).symm
    exact absurd heq (by decide)
  have h15 : figCounterExADMG.bidir.Reachable 1 5 :=
    SimpleGraph.Adj.reachable (by simp [figCounterExADMG])
  have h53 : figCounterExADMG.bidir.Reachable 5 3 :=
    SimpleGraph.Adj.reachable (by simp [figCounterExADMG])
  have h54 : figCounterExADMG.bidir.Reachable 5 4 :=
    SimpleGraph.Adj.reachable (by simp [figCounterExADMG])
  have h42 : figCounterExADMG.bidir.Reachable 4 2 :=
    SimpleGraph.Adj.reachable (by simp [figCounterExADMG])
  have h26 : figCounterExADMG.bidir.Reachable 2 6 :=
    SimpleGraph.Adj.reachable (by simp [figCounterExADMG])
  have hdist1 : figCounterExADMG.district 1 = ({1, 2, 3, 4, 5, 6} : Set (Fin 7)) := by
    ext x; rw [figCounterExADMG.mem_district_iff]
    fin_cases x
    · exact iff_of_false (fun h ↦ h0_not_dist (figCounterExADMG.mem_district_iff.mpr h)) (by simp)
    · exact iff_of_true (.refl 1) (by simp)
    · exact iff_of_true (h15.trans (h54.trans h42)) (by simp)
    · exact iff_of_true (h15.trans h53) (by simp)
    · exact iff_of_true (h15.trans h54) (by simp)
    · exact iff_of_true h15 (by simp)
    · exact iff_of_true (h15.trans (h54.trans (h42.trans h26))) (by simp)
  have hTv : (figCounterExADMG.induce (figCounterExADMG.district 1)).bidir.IsTree := by
    let toDist : Fin 6 → figCounterExADMG.district 1 := fun i ↦
      ⟨⟨i.1 + 1, by omega⟩, by rw [hdist1]; fin_cases i <;> simp⟩
    let fromDist : figCounterExADMG.district 1 → Fin 6 := fun u ↦ ⟨u.1.1 - 1, by omega⟩
    let iso : (figCounterExADMG.induce (figCounterExADMG.district 1)).bidir ≃g
        figCounterExDistrict.bidir :=
      { toFun := fromDist
        invFun := toDist
        left_inv := fun u ↦ by
          rcases u with ⟨uv, huv⟩
          have hm : uv ∈ ({1, 2, 3, 4, 5, 6} : Set (Fin 7)) := hdist1 ▸ huv
          apply Subtype.ext; apply Fin.ext
          fin_cases uv <;> simp [fromDist, toDist] at hm ⊢
        right_inv := fun i ↦ by fin_cases i <;> rfl
        map_rel_iff' := by
          rintro ⟨av, hav⟩ ⟨bv, hbv⟩
          rw [figCounterExADMG.bidir_induce]
          have ha : av ∈ ({1, 2, 3, 4, 5, 6} : Finset (Fin 7)) := by
            have : av ∈ ({1, 2, 3, 4, 5, 6} : Set (Fin 7)) := hdist1 ▸ hav
            simpa using this
          have hb : bv ∈ ({1, 2, 3, 4, 5, 6} : Finset (Fin 7)) := by
            have : bv ∈ ({1, 2, 3, 4, 5, 6} : Set (Fin 7)) := hdist1 ▸ hbv
            simpa using this
          exact figCounterEx_bidir_map_iff av ha bv hb }
    exact iso.isTree_iff.mpr figCounterExDistrict_properties.2.1
  have hdesc10 : figCounterExADMG.descendants ({1, 0} : Set (Fin 7)) =
      ({1, 0} : Set (Fin 7)) := by
    refine Subset.antisymm (fun x hx ↦ ?_) (figCounterExADMG.subset_descendants _)
    obtain ⟨u, hu, hux⟩ := figCounterExADMG.mem_descendants_iff.mp hx
    have hstep : ∀ {a b : Fin 7}, ReflTransGen figCounterExADMG.dir.Adj a b →
        (a = 1 ∨ a = 0) → (b = 1 ∨ b = 0) := by
      intro a b h
      induction h with
      | refl => exact id
      | @tail m c _ hmc ih =>
        intro ha
        rcases ih ha with rfl | rfl <;>
          (fin_cases c <;> simp [figCounterExADMG] at hmc ⊢)
    exact Set.mem_insert_iff.mpr (hstep hux (by simpa using hu))
  have halg : algMini1 hTv 0 = ({1, 0} : Set (Fin 7)) := by
    rw [algMini1_of_notMem_district hTv h0_not_dist]
    have hpath₀ : ∀ x ∈ ({1, 0} : Set (Fin 7)),
        districtPathVertices hTv x ⊆ ({1, 0} : Set (Fin 7)) := by
      intro x hx
      rcases Set.mem_insert_iff.mp hx with rfl | hx0
      · rw [districtPathVertices_of_mem hTv (figCounterExADMG.self_mem_district 1)]
        simp [treePathVertices_self]
      · rcases Set.mem_singleton_iff.mp hx0 with rfl
        rw [districtPathVertices_of_notMem hTv h0_not_dist]; exact Set.empty_subset _
    obtain ⟨hsub, -, -, hmin⟩ := algMiniLoop_properties hTv hpath₀
    exact Subset.antisymm (hmin ({1, 0} : Set (Fin 7)) Subset.rfl hdesc10 hpath₀) hsub
  have hsteps : algMiniStepCount hTv 0 ≤ 10 * Fintype.card (Fin 7) + 2 := by
    have harc : figCounterExADMG.dir.arcCount ≤ Fintype.card (Fin 7) - 1 := by
      rw [arcCount_eq_sum_card_filter]; decide
    refine algMiniStepCount_le hTv harc (by decide) fun h0 ↦ (h0_not_dist h0).elim
  have hadj01 : figCounterExADMG.Adj 0 1 :=
    MixedGraph.adj_iff.mpr ⟨by decide, .inl (by simp [figCounterExADMG])⟩
  have hreal : RealizesEqualIndep figCounterExADMG Bool fairCoinBit 1 0 :=
    (realizesEqualIndep_bool_of_denselyConnected hadmg hadj01.denselyConnected).symm
  exact ⟨hadmg, hdist1, h0_not_dist, ⟨hTv, halg, hsteps⟩, hreal⟩

/-! ### 2. Six-vertex directed MArG reduction and clamped XOR realization (``) -/

/-- Six-vertex ADMG on `Fin 6` (`0 = a`, `1 = b`, `2 = c`, `3 = d`, `4 = v`, `5 = w`) with
directed arcs `0 → 4`, `2 → 4`, `3 → 4`, `0 → 5`, `1 → 2`, `5 → 2` and bidirected edges
`1 ↔ 2`, `1 ↔ 3`, `2 ↔ 3`, `1 ↔ 0`, `0 ↔ 4`.

Source correspondence: ``(a) (lines 1458–1497 and 1912–1943) of
`arXiv:2106.07523v1`. -/
def figExm0ADMG : MixedGraph (Fin 6) where
  dir := ⟨fun u v ↦
    (u = 0 ∧ v = 4) ∨ (u = 2 ∧ v = 4) ∨ (u = 3 ∧ v = 4) ∨
      (u = 0 ∧ v = 5) ∨ (u = 1 ∧ v = 2) ∨ (u = 5 ∧ v = 2)⟩
  bidir :=
    { Adj := fun u v ↦
        (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
          (u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 1) ∨
          (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨
          (u = 1 ∧ v = 0) ∨ (u = 0 ∧ v = 1) ∨
          (u = 0 ∧ v = 4) ∨ (u = 4 ∧ v = 0)
      symm := ⟨fun u v h ↦ by fin_cases u <;> fin_cases v <;> simp_all⟩
      loopless := ⟨fun u h ↦ by fin_cases u <;> simp_all⟩ }

/-- Spanning-tree subgraph of `figExm0ADMG` on `Fin 6` (`0 = a`, `1 = b`, `2 = c`, `3 = d`,
`4 = v`, `5 = w`) obtained by dropping `0 → 5` (`a → w`) and `1 ↔ 3` (`b ↔ d`).

Source correspondence: ``(d) (lines 1582–1605) of `arXiv:2106.07523v1`. -/
def figExm0Spanning : MixedGraph (Fin 6) where
  dir := ⟨fun u v ↦
    (u = 0 ∧ v = 4) ∨ (u = 2 ∧ v = 4) ∨ (u = 3 ∧ v = 4) ∨
      (u = 1 ∧ v = 2) ∨ (u = 5 ∧ v = 2)⟩
  bidir :=
    { Adj := fun u v ↦
        (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
          (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨
          (u = 1 ∧ v = 0) ∨ (u = 0 ∧ v = 1) ∨
          (u = 0 ∧ v = 4) ∨ (u = 4 ∧ v = 0)
      symm := ⟨fun u v h ↦ by fin_cases u <;> fin_cases v <;> simp_all⟩
      loopless := ⟨fun u h ↦ by fin_cases u <;> simp_all⟩ }

/-- Five-vertex district spanning-tree ADMG on `Fin 5` (`0 = a`, `1 = b`, `2 = c`, `3 = d`,
`4 = v`), representing the `{a, b, c, d, v}` induced subgraph of `figExm0Spanning`.

Source correspondence: ``(d) (lines 1582–1605) of `arXiv:2106.07523v1`. -/
def figExm0DistrictSpan : MixedGraph (Fin 5) where
  dir := ⟨fun u v ↦
    (u = 0 ∧ v = 4) ∨ (u = 2 ∧ v = 4) ∨ (u = 3 ∧ v = 4) ∨ (u = 1 ∧ v = 2)⟩
  bidir :=
    { Adj := fun u v ↦
        (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
          (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨
          (u = 1 ∧ v = 0) ∨ (u = 0 ∧ v = 1) ∨
          (u = 0 ∧ v = 4) ∨ (u = 4 ∧ v = 0)
      symm := ⟨fun u v h ↦ by fin_cases u <;> fin_cases v <;> simp_all⟩
      loopless := ⟨fun u h ↦ by fin_cases u <;> simp_all⟩ }

/-- Five-vertex reduced ADMG on `Fin 5` (`0 = a`, `1 = b`, `2 = c`, `3 = v`, `4 = w`) obtained
from `figExm0Spanning` after deleting the almost-encapsulated vertex `d`.

Source correspondence: ``(e) (lines 1606–1629) of `arXiv:2106.07523v1`. -/
def figExm0Reduced : MixedGraph (Fin 5) where
  dir := ⟨fun u v ↦
    (u = 0 ∧ v = 3) ∨ (u = 2 ∧ v = 3) ∨ (u = 1 ∧ v = 2) ∨ (u = 4 ∧ v = 2)⟩
  bidir :=
    { Adj := fun u v ↦
        (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
          (u = 1 ∧ v = 0) ∨ (u = 0 ∧ v = 1) ∨
          (u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 0)
      symm := ⟨fun u v h ↦ by fin_cases u <;> fin_cases v <;> simp_all⟩
      loopless := ⟨fun u h ↦ by fin_cases u <;> simp_all⟩ }

private instance instDecidableBidirFigExm0DistrictSpan :
    DecidableRel figExm0DistrictSpan.bidir.Adj :=
  fun u v ↦ by unfold figExm0DistrictSpan; dsimp only; infer_instance

private instance instDecidableDirFigExm0DistrictSpan :
    DecidableRel figExm0DistrictSpan.dir.Adj :=
  fun u v ↦ by unfold figExm0DistrictSpan; dsimp only; infer_instance

private instance instDecidableBidirFigExm0Spanning :
    DecidableRel figExm0Spanning.bidir.Adj :=
  fun u v ↦ by unfold figExm0Spanning; dsimp only; infer_instance

private instance instDecidableDirFigExm0Spanning :
    DecidableRel figExm0Spanning.dir.Adj :=
  fun u v ↦ by unfold figExm0Spanning; dsimp only; infer_instance

private lemma figExm0_bidir_map_iff :
    ∀ av ∈ ({0, 1, 2, 3, 4} : Finset (Fin 6)),
    ∀ bv ∈ ({0, 1, 2, 3, 4} : Finset (Fin 6)),
      (figExm0DistrictSpan.bidir.Adj ⟨min av.1 4, by omega⟩ ⟨min bv.1 4, by omega⟩ ↔
        figExm0Spanning.bidir.Adj av bv) := by
  decide

private lemma figExm0_dir_map_iff :
    ∀ av ∈ ({0, 1, 2, 3, 4} : Finset (Fin 6)),
    ∀ bv ∈ ({0, 1, 2, 3, 4} : Finset (Fin 6)),
      (figExm0Spanning.dir.Adj av bv ↔
        figExm0DistrictSpan.dir.Adj ⟨min av.1 4, by omega⟩ ⟨min bv.1 4, by omega⟩) := by
  decide

/-- Clamped binary XOR structural equations on `figExm0Reduced` (`0 = a`, `1 = b`, `2 = c`,
`3 = v`, `4 = w`) at fixed parent value `xw : Bool` and latent Bernoulli realization
`h : Fin 3 → Bool` (`h 0 = H_1`, `h 1 = H_2`, `h 2 = H_3`).

Source correspondence: ``(f) and Section 7 (lines 1922–1937) of
`arXiv:2106.07523v1`. -/
def figExm0XorVec (xw : Bool) (h : Fin 3 → Bool) : Fin 5 → Bool :=
  let xa := xor (h 0) (h 1)
  let xb := xor (h 0) (h 2)
  let xc := xor (h 2) (xor xb xw)
  let xv := xor (h 1) (xor xa xc)
  fun i ↦ match i with
    | 0 => xa
    | 1 => xb
    | 2 => xc
    | 3 => xv
    | 4 => xw

/-- Verification of ``: `figExm0ADMG` is an ADMG whose arid projection contains the
directed arc `5 → 4` (`w → v`), `figExm0DistrictSpan` is a spanning-tree / converging-forest
subgraph on `{a, b, c, d, v}` in which `d` (`3`) is a simultaneous leaf (`ancestors {3} = {3}` is
almost encapsulated), `figExm0ADMG` satisfies `RealizesEqualIndep` at `(4, 5)` (`(v, w)`), and for
every clamped `xw : Bool` the XOR gate equations force `X_v = xw` while `(X_a, X_b, X_c)` are
mutually independent fair-coin bits.

Source correspondence: `` (lines 1458–1677) and Section 7 (lines 1912–1943) of
`arXiv:2106.07523v1`. -/
theorem figExm0_properties :
    let G := figExm0ADMG
    G.IsADMG ∧
      figExm0Spanning ≤ G ∧
      figExm0DistrictSpan.bidir.IsTree ∧
      IsConvergingForest figExm0DistrictSpan.dir ({4} : Set (Fin 5)) ∧
      IsAlmostEncapsulated figExm0DistrictSpan (figExm0DistrictSpan.ancestors {3}) ∧
      G.vertexClosure 4 = ({0, 1, 2, 3, 4} : Set (Fin 6)) ∧
      G.aridProjection.dir.Adj 5 4 ∧
      RealizesEqualIndep G Bool fairCoinBit 4 5 ∧
      (∀ (xw : Bool) (h : Fin 3 → Bool),
        figExm0XorVec xw h 2 = xor (h 0) xw ∧ figExm0XorVec xw h 3 = xw) ∧
      (∀ xw : Bool,
        (Measure.pi fun _ : Fin 3 ↦ fairCoinBit).map
          (fun h (j : Fin 3) ↦ figExm0XorVec xw h j.castSucc.castSucc) =
          Measure.pi fun _ : Fin 3 ↦ fairCoinBit) := by
  intro G
  let rk6 : Fin 6 → ℕ
    | 0 => 0
    | 1 => 1
    | 2 => 3
    | 3 => 2
    | 4 => 4
    | 5 => 2
  have hacyc : G.dir.IsAcyclic := isAcyclic_of_rank rk6 fun u v h ↦ by
    fin_cases u <;> fin_cases v <;> simp [G, figExm0ADMG, rk6] at h ⊢
  have hadmg : G.IsADMG := isADMG_iff.mpr hacyc
  have hle_span : figExm0Spanning ≤ G := by
    rw [MixedGraph.le_iff]
    refine ⟨fun u v h ↦ ?_, fun u v h ↦ ?_⟩ <;>
      (fin_cases u <;> fin_cases v <;> simp [figExm0Spanning, G, figExm0ADMG] at h ⊢)
  have h01 : figExm0DistrictSpan.bidir.Reachable 0 1 :=
    SimpleGraph.Adj.reachable (by simp [figExm0DistrictSpan])
  have h12 : figExm0DistrictSpan.bidir.Reachable 1 2 :=
    SimpleGraph.Adj.reachable (by simp [figExm0DistrictSpan])
  have h23 : figExm0DistrictSpan.bidir.Reachable 2 3 :=
    SimpleGraph.Adj.reachable (by simp [figExm0DistrictSpan])
  have h04 : figExm0DistrictSpan.bidir.Reachable 0 4 :=
    SimpleGraph.Adj.reachable (by simp [figExm0DistrictSpan])
  have htreeD : figExm0DistrictSpan.bidir.IsTree := by
    refine isTree_of_connected_sum_degrees (by omega) (fun u ↦ ?_) (by decide)
    fin_cases u
    · exact .refl 0
    · exact h01
    · exact h01.trans h12
    · exact h01.trans (h12.trans h23)
    · exact h04
  let rk5 : Fin 5 → ℕ
    | 0 => 0
    | 1 => 1
    | 2 => 2
    | 3 => 0
    | 4 => 3
  have hacycD : figExm0DistrictSpan.dir.IsAcyclic := isAcyclic_of_rank rk5 fun u v h ↦ by
    fin_cases u <;> fin_cases v <;> simp [figExm0DistrictSpan, rk5] at h ⊢
  have hFD : IsConvergingForest figExm0DistrictSpan.dir ({4} : Set (Fin 5)) := by
    refine isConvergingForest_iff_of_finite.mpr ⟨hacycD, fun b hb ↦ ?_, fun u hu ↦ ?_⟩
    · rcases Set.mem_singleton_iff.mp hb with rfl
      ext w; simp [Digraph.mem_outNeighborSet_iff, figExm0DistrictSpan]
    · fin_cases u
      · exact ⟨4, by simp [figExm0DistrictSpan],
          fun w hw ↦ by fin_cases w <;> simp [figExm0DistrictSpan] at hw ⊢⟩
      · exact ⟨2, by simp [figExm0DistrictSpan],
          fun w hw ↦ by fin_cases w <;> simp [figExm0DistrictSpan] at hw ⊢⟩
      · exact ⟨4, by simp [figExm0DistrictSpan],
          fun w hw ↦ by fin_cases w <;> simp [figExm0DistrictSpan] at hw ⊢⟩
      · exact ⟨4, by simp [figExm0DistrictSpan],
          fun w hw ↦ by fin_cases w <;> simp [figExm0DistrictSpan] at hw ⊢⟩
      · exact (hu rfl).elim
  have hanc3 : figExm0DistrictSpan.ancestors {3} = ({3} : Set (Fin 5)) := by
    refine Subset.antisymm (fun u hu ↦ ?_) (figExm0DistrictSpan.subset_ancestors {3})
    obtain ⟨z, rfl : z = 3, huz⟩ := figExm0DistrictSpan.mem_ancestors_iff.mp hu
    rcases ReflTransGen.cases_tail huz with rfl | ⟨m, -, hm3⟩
    · rfl
    · fin_cases m <;> simp [figExm0DistrictSpan] at hm3
  have hleaf3 : figExm0DistrictSpan.bidir.IsTerminalVertex 3 :=
    ⟨2, by simp [figExm0DistrictSpan],
      fun w hw ↦ by fin_cases w <;> simp [figExm0DistrictSpan] at hw ⊢⟩
  have henc3 : IsAlmostEncapsulated figExm0DistrictSpan (figExm0DistrictSpan.ancestors {3}) := by
    rw [hanc3]; exact isAlmostEncapsulated_singleton_of_isTerminalVertex hleaf3
  let S₅ : Set (Fin 6) := {0, 1, 2, 3, 4}
  have hiso5 : ∀ w : Fin 6, ¬ G.bidir.Adj 5 w := fun w hw ↦ by
    fin_cases w <;> simp [G, figExm0ADMG] at hw
  have hfix5 : G.IsFixable 5 :=
    G.isFixable_iff_forall.mpr fun u hbi _ ↦ (eq_of_reachable_isolated hiso5 hbi).symm
  have hreachS₅ : G.IsReachableSet S₅ := by
    have h := G.isReachableSet_univ.sdiff_singleton (G.isFixableIn_univ_iff.mpr hfix5)
    rwa [show (Set.univ : Set (Fin 6)) \ {5} = S₅ by ext x; fin_cases x <;> simp [S₅]] at h
  have hvc4_sub : G.vertexClosure 4 ⊆ S₅ :=
    G.vertexClosure_subset_of_isReachableSet hreachS₅ (by simp [S₅])
  have hS₅_sub_vc4 : S₅ ⊆ G.vertexClosure 4 := by
    let H_sub : MixedGraph S₅ := figExm0Spanning.induce S₅
    let eS₅ : S₅ ≃ Fin 5 :=
      { toFun := fun a ↦ ⟨min a.1.1 4, by omega⟩
        invFun := fun i ↦ ⟨i.castSucc, by fin_cases i <;> simp [S₅]⟩
        left_inv := fun a ↦ by
          rcases a with ⟨av, ha⟩
          apply Subtype.ext; apply Fin.ext; fin_cases av <;> simp [S₅] at ha ⊢
        right_inv := fun i ↦ by fin_cases i <;> decide }
    let isoH : H_sub.bidir ≃g figExm0DistrictSpan.bidir :=
      { toFun := eS₅
        invFun := eS₅.symm
        left_inv := eS₅.left_inv
        right_inv := eS₅.right_inv
        map_rel_iff' := by
          rintro ⟨av, ha⟩ ⟨bv, hb⟩
          rw [figExm0Spanning.bidir_induce]
          have ha' : av ∈ ({0, 1, 2, 3, 4} : Finset (Fin 6)) := by simpa [S₅] using ha
          have hb' : bv ∈ ({0, 1, 2, 3, 4} : Finset (Fin 6)) := by simpa [S₅] using hb
          exact figExm0_bidir_map_iff av ha' bv hb' }
    have htreeH : H_sub.bidir.IsTree := isoH.isTree_iff.mpr htreeD
    have hdirH_iff : ∀ a b : S₅,
        H_sub.dir.Adj a b ↔ figExm0DistrictSpan.dir.Adj (eS₅ a) (eS₅ b) := by
      rintro ⟨av, ha⟩ ⟨bv, hb⟩
      rw [figExm0Spanning.dir_induce, Digraph.induce_adj]
      have ha' : av ∈ ({0, 1, 2, 3, 4} : Finset (Fin 6)) := by simpa [S₅] using ha
      have hb' : bv ∈ ({0, 1, 2, 3, 4} : Finset (Fin 6)) := by simpa [S₅] using hb
      exact figExm0_dir_map_iff av ha' bv hb'
    have hFD' := isConvergingForest_iff.mp hFD
    have hFH : IsConvergingForest H_sub.dir (Subtype.val ⁻¹' ({4} : Set (Fin 6))) := by
      refine isConvergingForest_iff_of_finite.mpr ⟨?_, fun b hb ↦ ?_, fun u hu ↦ ?_⟩
      · intro x hxx
        have liftD : ∀ {a b : S₅}, TransGen H_sub.dir.Adj a b →
            TransGen figExm0DistrictSpan.dir.Adj (eS₅ a) (eS₅ b) := fun h ↦ by
          induction h with
          | single h1 => exact .single ((hdirH_iff _ _).mp h1)
          | tail _ h1 ih => exact ih.tail ((hdirH_iff _ _).mp h1)
        exact hacycD (eS₅ x) (liftD hxx)
      · have hb4 : eS₅ b = 4 := by
          have hb' : b.1.1 = 4 := congrArg Fin.val (hb : b.1 = 4)
          apply Fin.ext; dsimp [eS₅]; rw [hb']; decide
        ext w; simp only [Digraph.mem_outNeighborSet_iff, Set.mem_empty_iff_false, iff_false]
        intro hbw
        have h' : eS₅ w ∈ figExm0DistrictSpan.dir.outNeighborSet 4 :=
          hb4 ▸ (hdirH_iff b w).mp hbw
        rw [hFD'.2.1 4 rfl] at h'; exact h'
      · have hu4 : eS₅ u ≠ 4 := fun h4 ↦ hu (by
          have := congrArg eS₅.symm h4; rw [eS₅.symm_apply_apply] at this; rw [this]; rfl)
        obtain ⟨w, huw, huniq⟩ := hFD'.2.2.1 (eS₅ u) hu4
        refine ⟨eS₅.symm w, ?_, fun w' hw' ↦ eS₅.injective ?_⟩
        · dsimp only; rw [hdirH_iff, eS₅.apply_symm_apply]; exact huw
        · rw [eS₅.apply_symm_apply]; exact huniq (eS₅ w') ((hdirH_iff u w').mp hw')
    have hle_emb : embedSubgraph H_sub ≤ G :=
      (embedSubgraph_le_iff.mpr le_rfl).trans hle_span
    have h1 := closure_embedSubgraph_eq (B := ({4} : Set (Fin 6))) (by simp [S₅])
      (closure_eq_univ_of_isConvergingForest_of_isTree hFH htreeH)
    rw [G.vertexClosure_def, ← h1]
    exact MixedGraph.closure_mono_graph hle_emb _
  have hvc4 : G.vertexClosure 4 = S₅ := Subset.antisymm hvc4_sub hS₅_sub_vc4
  have h54_marg : G.aridProjection.dir.Adj 5 4 := by
    rw [G.aridProjection_dir_adj, hvc4]
    exact G.mem_parentSet_iff.mpr ⟨2, by simp [S₅], by simp [G, figExm0ADMG]⟩
  have hreal : RealizesEqualIndep G Bool fairCoinBit 4 5 :=
    (realizesEqualIndep_bool_iff_aridProjection_adj hadmg (by decide)).mpr
      (MixedGraph.adj_iff.mpr ⟨by decide, .inr (.inl h54_marg)⟩)
  have hxor_eq : ∀ (xw : Bool) (h : Fin 3 → Bool),
      figExm0XorVec xw h 2 = xor (h 0) xw ∧ figExm0XorVec xw h 3 = xw := by
    intro xw h
    simp only [figExm0XorVec]
    cases h 0 <;> cases h 1 <;> cases h 2 <;> cases xw <;> decide
  have hxor_indep : ∀ xw : Bool,
      (Measure.pi fun _ : Fin 3 ↦ fairCoinBit).map
        (fun h (j : Fin 3) ↦ figExm0XorVec xw h j.castSucc.castSucc) =
        Measure.pi fun _ : Fin 3 ↦ fairCoinBit := by
    intro xw
    let ψ : (Fin 3 → Bool) ≃ (Fin 3 → Bool) :=
      { toFun := fun h j ↦ figExm0XorVec xw h j.castSucc.castSucc
        invFun := fun y i ↦ match i with
          | 0 => xor (y 2) xw
          | 1 => xor (xor (y 2) xw) (y 0)
          | 2 => xor (xor (y 2) xw) (y 1)
        left_inv := fun h ↦ by
          funext i
          fin_cases i <;>
            (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.castSucc_zero,
              Fin.castSucc_one, figExm0XorVec];
              cases h 0 <;> cases h 1 <;> cases h 2 <;> cases xw <;> decide)
        right_inv := fun y ↦ by
          funext j
          fin_cases j <;>
            (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.castSucc_zero,
              Fin.castSucc_one, figExm0XorVec];
              cases y 0 <;> cases y 1 <;> cases y 2 <;> cases xw <;> decide) }
    exact map_pi_fairCoinBit_equiv ψ
  exact ⟨hadmg, hle_span, htreeD, hFD, henc3, hvc4, h54_marg, hreal, hxor_eq, hxor_indep⟩

/-! ### 3. Five-vertex bidirected MArG reduction and XOR realization (``) -/

/-- Five-vertex ADMG on `Fin 5` (`0 = v`, `1 = w`, `2 = a`, `3 = b`, `4 = c`), with directed arcs
`2 → 0`, `4 → 0`, `3 → 1` and bidirected edges `4 ↔ 1`, `2 ↔ 3`, `0 ↔ 3`, `2 ↔ 1`, `3 ↔ 1`.

Source correspondence: ``(a) (lines 1679–1715 and 1947–1970) of
`arXiv:2106.07523v1`. -/
def figExm1ADMG : MixedGraph (Fin 5) where
  dir := ⟨fun u v ↦ (u = 2 ∧ v = 0) ∨ (u = 4 ∧ v = 0) ∨ (u = 3 ∧ v = 1)⟩
  bidir :=
    { Adj := fun u v ↦
        (u = 4 ∧ v = 1) ∨ (u = 1 ∧ v = 4) ∨
          (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨
          (u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 0) ∨
          (u = 2 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨
          (u = 3 ∧ v = 1) ∨ (u = 1 ∧ v = 3)
      symm := ⟨fun u v h ↦ by fin_cases u <;> fin_cases v <;> simp_all⟩
      loopless := ⟨fun u h ↦ by fin_cases u <;> simp_all⟩ }

/-- Spanning-tree subgraph of `figExm1ADMG` on `Fin 5` (`0 = v`, `1 = w`, `2 = a`, `3 = b`,
`4 = c`) obtained by dropping `3 ↔ 1` (`b ↔ w`).

Source correspondence: ``(b) (lines 1716–1736) of `arXiv:2106.07523v1`. -/
def figExm1SpanningB : MixedGraph (Fin 5) where
  dir := ⟨fun u v ↦ (u = 2 ∧ v = 0) ∨ (u = 4 ∧ v = 0) ∨ (u = 3 ∧ v = 1)⟩
  bidir :=
    { Adj := fun u v ↦
        (u = 4 ∧ v = 1) ∨ (u = 1 ∧ v = 4) ∨
          (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨
          (u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 0) ∨
          (u = 2 ∧ v = 1) ∨ (u = 1 ∧ v = 2)
      symm := ⟨fun u v h ↦ by fin_cases u <;> fin_cases v <;> simp_all⟩
      loopless := ⟨fun u h ↦ by fin_cases u <;> simp_all⟩ }

/-- Alternative spanning-tree subgraph of `figExm1ADMG` on `Fin 5` obtained by dropping `2 ↔ 1`
(`a ↔ w`), under which `{a, c}` (`{2, 4}`) is almost encapsulated and reduces the graph to the
three-vertex instrumental-variable bow model on `{v, w, b}`.

Source correspondence: Section 7 (lines 1961–1970) of `arXiv:2106.07523v1`. -/
def figExm1AltTree : MixedGraph (Fin 5) where
  dir := ⟨fun u v ↦ (u = 2 ∧ v = 0) ∨ (u = 4 ∧ v = 0) ∨ (u = 3 ∧ v = 1)⟩
  bidir :=
    { Adj := fun u v ↦
        (u = 4 ∧ v = 1) ∨ (u = 1 ∧ v = 4) ∨
          (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨
          (u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 0) ∨
          (u = 3 ∧ v = 1) ∨ (u = 1 ∧ v = 3)
      symm := ⟨fun u v h ↦ by fin_cases u <;> fin_cases v <;> simp_all⟩
      loopless := ⟨fun u h ↦ by fin_cases u <;> simp_all⟩ }

private instance instDecidableBidirFigExm1SpanningB : DecidableRel figExm1SpanningB.bidir.Adj :=
  fun u v ↦ by unfold figExm1SpanningB; dsimp only; infer_instance

private instance instDecidableDirFigExm1SpanningB : DecidableRel figExm1SpanningB.dir.Adj :=
  fun u v ↦ by unfold figExm1SpanningB; dsimp only; infer_instance

private instance instDecidableBidirFigExm1AltTree : DecidableRel figExm1AltTree.bidir.Adj :=
  fun u v ↦ by unfold figExm1AltTree; dsimp only; infer_instance

/-- Explicit XOR structural equations on the reduced four-vertex canonical DAG of ``
(`0 = v`, `1 = w`, `2 = a`, `3 = b`) driven by three latent Bernoulli variables
`h : Fin 3 → Bool` (`h 0 = H_1`, `h 1 = H_2`, `h 2 = H_3`).

Source correspondence: ``(c) and Section 7 (lines 1737–1789 and 1950–1959) of
`arXiv:2106.07523v1`. -/
def figExm1XorVec (h : Fin 3 → Bool) : Fin 4 → Bool :=
  let xa := xor (h 0) (h 1)
  let xb := xor (h 0) (h 2)
  let xv := xor xa (h 2)
  let xw := xor (h 1) xb
  fun i ↦ match i with
    | 0 => xv
    | 1 => xw
    | 2 => xa
    | 3 => xb

/-- Verification of ``: `figExm1ADMG` is an ADMG with `0 ↔ 1` (`v ↔ w`) in its
maximal arid projection, `figExm1SpanningB` is a spanning-tree / converging-forest subgraph onto
`{v, w}` in which `4` (`c`) is a simultaneous directed and bidirected leaf, `figExm1ADMG` satisfies
`RealizesEqualIndep` at `(0, 1)`, the XOR mechanism satisfies `X_v = X_w = H_1 ⊕ H_2 ⊕ H_3` with
`(X_v, X_a, X_b)` mutually independent fair-coin bits, the alternative spanning tree
`figExm1AltTree` makes `ancestors {a, c} = {a, c}` almost encapsulated, and Algorithm 7.1
(`algMini1If` on bridge `a ↔ w`, `algMini1`, and `algMiniStepCount ≤ 10 * 5 + 2`) reduces
`figExm1SpanningB` to `{0, 1, 2, 3}` (`{v, w, a, b}`).

Source correspondence: `` (lines 1679–1798) and Section 7 (lines 1947–1970) of
`arXiv:2106.07523v1`. -/
theorem figExm1_properties :
    let G := figExm1ADMG
    G.IsADMG ∧
      figExm1SpanningB ≤ G ∧
      figExm1SpanningB.bidir.IsTree ∧
      IsConvergingForest figExm1SpanningB.dir ({0, 1} : Set (Fin 5)) ∧
      figExm1SpanningB.dir.toSimpleGraphInclusive.IsTerminalVertex 4 ∧
      figExm1SpanningB.bidir.IsTerminalVertex 4 ∧
      G.aridProjection.bidir.Adj 0 1 ∧
      RealizesEqualIndep G Bool fairCoinBit 0 1 ∧
      (∀ h : Fin 3 → Bool,
        figExm1XorVec h 0 = xor (xor (h 0) (h 1)) (h 2) ∧
          figExm1XorVec h 1 = figExm1XorVec h 0) ∧
      ((Measure.pi fun _ : Fin 3 ↦ fairCoinBit).map
          (fun h (j : Fin 3) ↦ match j with
            | 0 => figExm1XorVec h 0
            | 1 => figExm1XorVec h 2
            | 2 => figExm1XorVec h 3) =
        Measure.pi fun _ : Fin 3 ↦ fairCoinBit) ∧
      figExm1AltTree ≤ G ∧
      figExm1AltTree.bidir.IsTree ∧
      IsAlmostEncapsulated figExm1AltTree (figExm1AltTree.ancestors ({2, 4} : Set (Fin 5))) ∧
      (∀ hT : figExm1SpanningB.bidir.IsTree,
        algMini1If hT 0 1 2 1 = ({0, 1, 2, 3} : Set (Fin 5))) ∧
      (∃ hTv : (figExm1SpanningB.induce (figExm1SpanningB.district 0)).bidir.IsTree,
        ({0, 1} : Set (Fin 5)) ⊆ algMini1 hTv 1 ∧
          IsAlmostEncapsulated figExm1SpanningB (algMini1 hTv 1)ᶜ ∧
          ∀ [DecidableRel figExm1SpanningB.dir.Adj] [DecidableRel figExm1SpanningB.bidir.Adj],
            algMiniStepCount hTv 1 ≤ 10 * Fintype.card (Fin 5) + 2) := by
  intro G
  let rk : Fin 5 → ℕ
    | 0 => 2
    | 1 => 2
    | 2 => 0
    | 3 => 0
    | 4 => 0
  have hacyc : G.dir.IsAcyclic := isAcyclic_of_rank rk fun u v h ↦ by
    fin_cases u <;> fin_cases v <;> simp [G, figExm1ADMG, rk] at h ⊢
  have hadmg : G.IsADMG := isADMG_iff.mpr hacyc
  have hleB : figExm1SpanningB ≤ G := by
    rw [MixedGraph.le_iff]
    refine ⟨fun u v h ↦ h, fun u v h ↦ ?_⟩
    fin_cases u <;> fin_cases v <;> simp [figExm1SpanningB, G, figExm1ADMG] at h ⊢
  have h03 : figExm1SpanningB.bidir.Reachable 0 3 :=
    SimpleGraph.Adj.reachable (by simp [figExm1SpanningB])
  have h32 : figExm1SpanningB.bidir.Reachable 3 2 :=
    SimpleGraph.Adj.reachable (by simp [figExm1SpanningB])
  have h21 : figExm1SpanningB.bidir.Reachable 2 1 :=
    SimpleGraph.Adj.reachable (by simp [figExm1SpanningB])
  have h14 : figExm1SpanningB.bidir.Reachable 1 4 :=
    SimpleGraph.Adj.reachable (by simp [figExm1SpanningB])
  have htreeB : figExm1SpanningB.bidir.IsTree := by
    refine isTree_of_connected_sum_degrees (by omega) (fun u ↦ ?_) (by decide)
    fin_cases u
    · exact .refl 0
    · exact h03.trans (h32.trans h21)
    · exact h03.trans h32
    · exact h03
    · exact h03.trans (h32.trans (h21.trans h14))
  have hFB : IsConvergingForest figExm1SpanningB.dir ({0, 1} : Set (Fin 5)) := by
    refine isConvergingForest_iff_of_finite.mpr ⟨hacyc, fun b hb ↦ ?_, fun u hu ↦ ?_⟩
    · rcases hb with rfl | hb1
      · ext w; simp [Digraph.mem_outNeighborSet_iff, figExm1SpanningB]
      · rcases Set.mem_singleton_iff.mp hb1 with rfl
        ext w; simp [Digraph.mem_outNeighborSet_iff, figExm1SpanningB]
    · fin_cases u
      · exact (hu (by simp)).elim
      · exact (hu (by simp)).elim
      · exact ⟨0, by simp [figExm1SpanningB],
          fun w hw ↦ by fin_cases w <;> simp [figExm1SpanningB] at hw ⊢⟩
      · exact ⟨1, by simp [figExm1SpanningB],
          fun w hw ↦ by fin_cases w <;> simp [figExm1SpanningB] at hw ⊢⟩
      · exact ⟨0, by simp [figExm1SpanningB],
          fun w hw ↦ by fin_cases w <;> simp [figExm1SpanningB] at hw ⊢⟩
  have hleaf4_dir : figExm1SpanningB.dir.toSimpleGraphInclusive.IsTerminalVertex 4 :=
    ⟨0, ⟨by decide, .inl (by simp [figExm1SpanningB])⟩,
      fun w ⟨_, hw⟩ ↦ by fin_cases w <;> simp [figExm1SpanningB] at hw ⊢⟩
  have hleaf4_bi : figExm1SpanningB.bidir.IsTerminalVertex 4 :=
    ⟨1, by simp [figExm1SpanningB],
      fun w hw ↦ by fin_cases w <;> simp [figExm1SpanningB] at hw ⊢⟩
  have hclG : G.closure ({0, 1} : Set (Fin 5)) = Set.univ := by
    refine Set.eq_univ_of_univ_subset ?_
    rw [← closure_eq_univ_of_isConvergingForest_of_isTree hFB htreeB]
    exact MixedGraph.closure_mono_graph hleB _
  have hconnG : G.IsBidirectedConnected (G.closure ({0, 1} : Set (Fin 5))) := by
    rw [hclG]
    refine G.isBidirectedConnected_iff.mpr ⟨⟨0, trivial⟩, fun u _ v _ ↦ ?_⟩
    let isoU : figExm1SpanningB.bidir ≃g figExm1SpanningB.bidir.induce Set.univ :=
      { toFun := fun x ↦ ⟨x, trivial⟩
        invFun := Subtype.val
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := .rfl }
    have hr := (isoU.connected_iff.mp htreeB.connected).preconnected ⟨u, trivial⟩ ⟨v, trivial⟩
    exact hr.mono fun a b hab ↦ (MixedGraph.le_iff.mp hleB).2 hab
  have h01_marg : G.aridProjection.bidir.Adj 0 1 := by
    refine (G.aridProjection_bidir_adj 0 1).mpr ⟨by decide, hconnG, ?_, ?_⟩
    · rw [G.mem_parentSet_iff]; rintro ⟨z, -, hz⟩; fin_cases z <;> simp [G, figExm1ADMG] at hz
    · rw [G.mem_parentSet_iff]; rintro ⟨z, -, hz⟩; fin_cases z <;> simp [G, figExm1ADMG] at hz
  have hreal : RealizesEqualIndep G Bool fairCoinBit 0 1 :=
    (realizesEqualIndep_bool_iff_aridProjection_adj hadmg (by decide)).mpr
      (MixedGraph.adj_iff.mpr ⟨by decide, .inr (.inr h01_marg)⟩)
  have hxor_eq : ∀ h : Fin 3 → Bool,
      figExm1XorVec h 0 = xor (xor (h 0) (h 1)) (h 2) ∧
        figExm1XorVec h 1 = figExm1XorVec h 0 := by
    intro h
    simp only [figExm1XorVec]
    cases h 0 <;> cases h 1 <;> cases h 2 <;> decide
  have hxor_indep : (Measure.pi fun _ : Fin 3 ↦ fairCoinBit).map
      (fun h (j : Fin 3) ↦ match j with
        | 0 => figExm1XorVec h 0
        | 1 => figExm1XorVec h 2
        | 2 => figExm1XorVec h 3) =
      Measure.pi fun _ : Fin 3 ↦ fairCoinBit := by
    let ψ : (Fin 3 → Bool) ≃ (Fin 3 → Bool) :=
      { toFun := fun h j ↦ match j with
          | 0 => figExm1XorVec h 0
          | 1 => figExm1XorVec h 2
          | 2 => figExm1XorVec h 3
        invFun := fun y i ↦ match i with
          | 0 => xor (xor (y 1) (y 2)) (y 0)
          | 1 => xor (y 0) (y 2)
          | 2 => xor (y 0) (y 1)
        left_inv := fun h ↦ by
          funext i
          fin_cases i <;>
            (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, figExm1XorVec];
              cases h 0 <;> cases h 1 <;> cases h 2 <;> decide)
        right_inv := fun y ↦ by
          funext j
          fin_cases j <;>
            (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, figExm1XorVec];
              cases y 0 <;> cases y 1 <;> cases y 2 <;> decide) }
    exact map_pi_fairCoinBit_equiv ψ
  have hleAlt : figExm1AltTree ≤ G := by
    rw [MixedGraph.le_iff]
    refine ⟨fun u v h ↦ h, fun u v h ↦ ?_⟩
    fin_cases u <;> fin_cases v <;> simp [figExm1AltTree, G, figExm1ADMG] at h ⊢
  have ha03 : figExm1AltTree.bidir.Reachable 0 3 :=
    SimpleGraph.Adj.reachable (by simp [figExm1AltTree])
  have ha32 : figExm1AltTree.bidir.Reachable 3 2 :=
    SimpleGraph.Adj.reachable (by simp [figExm1AltTree])
  have ha31 : figExm1AltTree.bidir.Reachable 3 1 :=
    SimpleGraph.Adj.reachable (by simp [figExm1AltTree])
  have ha14 : figExm1AltTree.bidir.Reachable 1 4 :=
    SimpleGraph.Adj.reachable (by simp [figExm1AltTree])
  have htreeAlt : figExm1AltTree.bidir.IsTree := by
    refine isTree_of_connected_sum_degrees (by omega) (fun u ↦ ?_) (by decide)
    fin_cases u
    · exact .refl 0
    · exact ha03.trans ha31
    · exact ha03.trans ha32
    · exact ha03
    · exact ha03.trans (ha31.trans ha14)
  have hanc24 : figExm1AltTree.ancestors ({2, 4} : Set (Fin 5)) = ({2, 4} : Set (Fin 5)) := by
    refine Subset.antisymm (fun u hu ↦ ?_) (figExm1AltTree.subset_ancestors _)
    obtain ⟨z, hz, huz⟩ := figExm1AltTree.mem_ancestors_iff.mp hu
    rcases ReflTransGen.cases_tail huz with rfl | ⟨m, -, hmz⟩
    · exact hz
    · rcases hz with rfl | hz4
      · fin_cases m <;> simp [figExm1AltTree] at hmz
      · rcases Set.mem_singleton_iff.mp hz4 with rfl
        fin_cases m <;> simp [figExm1AltTree] at hmz
  have hencAlt : IsAlmostEncapsulated figExm1AltTree
      (figExm1AltTree.ancestors ({2, 4} : Set (Fin 5))) := by
    let W : Set (Fin 5) := {0, 1, 3}
    have hconnW : (figExm1AltTree.induce W).bidir.Connected := by
      rw [figExm1AltTree.bidir_induce]
      have hw30 : (figExm1AltTree.bidir.induce W).Reachable ⟨3, by simp [W]⟩ ⟨0, by simp [W]⟩ :=
        SimpleGraph.Adj.reachable (by simp [figExm1AltTree])
      have hw31 : (figExm1AltTree.bidir.induce W).Reachable ⟨3, by simp [W]⟩ ⟨1, by simp [W]⟩ :=
        SimpleGraph.Adj.reachable (by simp [figExm1AltTree])
      have hreach3 : ∀ x : W, (figExm1AltTree.bidir.induce W).Reachable ⟨3, by simp [W]⟩ x := by
        rintro ⟨xv, hxv⟩
        fin_cases xv <;> simp [W] at hxv
        · exact hw30
        · exact hw31
        · exact .refl _
      exact { nonempty := ⟨⟨3, by simp [W]⟩⟩
              preconnected := fun a b ↦ (hreach3 a).symm.trans (hreach3 b) }
    have h := isAlmostEncapsulated_compl_of_isTree_induce htreeAlt ⟨3, by simp [W]⟩ hconnW
    have hcompl : Wᶜ = figExm1AltTree.ancestors ({2, 4} : Set (Fin 5)) := by
      rw [hanc24]; ext x; fin_cases x <;> simp [W]
    rwa [hcompl] at h
  have halg1If : ∀ hT : figExm1SpanningB.bidir.IsTree,
      algMini1If hT 0 1 2 1 = ({0, 1, 2, 3} : Set (Fin 5)) := by
    intro hT
    have hbr21 : IsBridgeEdge figExm1SpanningB 0 1 2 1 :=
      isBridgeEdge_iff.mpr
        ⟨by simp [figExm1SpanningB],
          figExm1SpanningB.mem_ancestors_iff.mpr ⟨0, rfl, .single (by simp [figExm1SpanningB])⟩,
          figExm1SpanningB.mem_ancestors_iff.mpr ⟨1, rfl, .refl⟩,
          figExm1SpanningB.mem_district_iff.mpr (hT.connected 0 2)⟩
    have hspec := algMini1If_spec hT hFB hbr21
    dsimp only at hspec
    let W₀ : Set (Fin 5) := {0, 1, 2, 3}
    have hdescW₀ : figExm1SpanningB.descendants W₀ = W₀ := by
      refine Subset.antisymm (fun x hx ↦ ?_) (figExm1SpanningB.subset_descendants W₀)
      obtain ⟨u, hu, hux⟩ := figExm1SpanningB.mem_descendants_iff.mp hx
      have hstep : ∀ {a b : Fin 5}, ReflTransGen figExm1SpanningB.dir.Adj a b →
          a ∈ W₀ → b ∈ W₀ := by
        intro a b h
        induction h with
        | refl => exact id
        | @tail m c _ hmc ih =>
          intro hm
          rcases ih hm with rfl | rfl | rfl | (rfl : m = 3) <;>
            (fin_cases c <;> simp [figExm1SpanningB, W₀] at hmc ⊢)
      exact hstep hux hu
    have hconnW₀ : (figExm1SpanningB.induce W₀).bidir.Connected := by
      rw [figExm1SpanningB.bidir_induce]
      have h03' : (figExm1SpanningB.bidir.induce W₀).Reachable
          ⟨0, by simp [W₀]⟩ ⟨3, by simp [W₀]⟩ :=
        SimpleGraph.Adj.reachable (by simp [figExm1SpanningB])
      have h32' : (figExm1SpanningB.bidir.induce W₀).Reachable
          ⟨3, by simp [W₀]⟩ ⟨2, by simp [W₀]⟩ :=
        SimpleGraph.Adj.reachable (by simp [figExm1SpanningB])
      have h21' : (figExm1SpanningB.bidir.induce W₀).Reachable
          ⟨2, by simp [W₀]⟩ ⟨1, by simp [W₀]⟩ :=
        SimpleGraph.Adj.reachable (by simp [figExm1SpanningB])
      have hr0 : ∀ x : W₀, (figExm1SpanningB.bidir.induce W₀).Reachable ⟨0, by simp [W₀]⟩ x := by
        rintro ⟨xv, hxv⟩
        fin_cases xv <;> simp [W₀] at hxv
        · exact .refl _
        · exact h03'.trans (h32'.trans h21')
        · exact h03'.trans h32'
        · exact h03'
      exact { nonempty := ⟨⟨0, by simp [W₀]⟩⟩
              preconnected := fun a b ↦ (hr0 a).symm.trans (hr0 b) }
    have hW_sub_W₀ : algMini1If hT 0 1 2 1 ⊆ W₀ :=
      hspec.2.2.2.2.2.2.2.2 W₀ (by intro u hu; rcases hu with rfl | rfl <;> simp [W₀])
        hdescW₀ hconnW₀
    have hW₀_sub_W : W₀ ⊆ algMini1If hT 0 1 2 1 := by
      have h01W : ({(0 : Fin 5), 1} : Set (Fin 5)) ⊆ algMini1If hT 0 1 2 1 := hspec.1
      have hconnW : (figExm1SpanningB.bidir.induce (algMini1If hT 0 1 2 1)).Connected := by
        rw [← figExm1SpanningB.bidir_induce]; exact hspec.2.2.2.2.1.connected
      obtain ⟨q, hq⟩ := (hconnW.preconnected ⟨0, h01W (by simp)⟩ ⟨1, h01W (by simp)⟩).exists_isPath
      let homW : figExm1SpanningB.bidir.induce (algMini1If hT 0 1 2 1) →g figExm1SpanningB.bidir :=
        { toFun := Subtype.val, map_rel' := id }
      have hp_eq : q.map homW = hT.uniquePath 0 1 :=
        hT.uniquePath_eq_of_isPath (hq.map Subtype.val_injective)
      have hpath01 : ∀ z ∈ (hT.uniquePath 0 1).support, z ∈ algMini1If hT 0 1 2 1 := fun z hz ↦ by
        rw [← hp_eq, SimpleGraph.Walk.support_map] at hz
        obtain ⟨u, -, rfl⟩ := List.mem_map.mp hz; exact u.2
      have h03_adj : figExm1SpanningB.bidir.Adj 0 3 := by simp [figExm1SpanningB]
      have h32_adj : figExm1SpanningB.bidir.Adj 3 2 := by simp [figExm1SpanningB]
      have h21_adj : figExm1SpanningB.bidir.Adj 2 1 := by simp [figExm1SpanningB]
      have hp01 : hT.uniquePath 0 1 =
          SimpleGraph.Walk.cons h03_adj
            (SimpleGraph.Walk.cons h32_adj
              (SimpleGraph.Walk.cons h21_adj SimpleGraph.Walk.nil)) := by
        refine (hT.uniquePath_eq_of_isPath ?_).symm
        rw [SimpleGraph.Walk.isPath_def]
        simp [SimpleGraph.Walk.support]
      intro x hx
      rcases hx with rfl | rfl | rfl | (rfl : x = 3)
      · exact h01W (by simp)
      · exact h01W (by simp)
      · exact hpath01 2 (by rw [hp01]; simp)
      · exact hpath01 3 (by rw [hp01]; simp)
    exact Subset.antisymm hW_sub_W₀ hW₀_sub_W
  have halg1 : ∃ hTv : (figExm1SpanningB.induce (figExm1SpanningB.district 0)).bidir.IsTree,
      ({0, 1} : Set (Fin 5)) ⊆ algMini1 hTv 1 ∧
        IsAlmostEncapsulated figExm1SpanningB (algMini1 hTv 1)ᶜ ∧
        ∀ [DecidableRel figExm1SpanningB.dir.Adj] [DecidableRel figExm1SpanningB.bidir.Adj],
          algMiniStepCount hTv 1 ≤ 10 * Fintype.card (Fin 5) + 2 := by
    let hTv := isTree_induce_district_of_isTree htreeB (0 : Fin 5)
    have hif := algMini1_if_spec htreeB (v := (0 : Fin 5)) (w := 1) (by decide) hFB
    dsimp only at hif
    have hsteps : ∀ [DecidableRel figExm1SpanningB.dir.Adj]
        [DecidableRel figExm1SpanningB.bidir.Adj],
        algMiniStepCount hTv 1 ≤ 10 * Fintype.card (Fin 5) + 2 :=
      fun [ _ ] [ _ ] ↦ algMiniStepCount_le_of_isTree htreeB (by decide) hFB
    exact ⟨hTv, hif.2.1, hif.2.2.2.2.1, hsteps⟩
  exact ⟨hadmg, hleB, htreeB, hFB, hleaf4_dir, hleaf4_bi, h01_marg, hreal, hxor_eq, hxor_indep,
    hleAlt, htreeAlt, hencAlt, halg1If, halg1⟩

end Papers.arxiv_2106_07523
