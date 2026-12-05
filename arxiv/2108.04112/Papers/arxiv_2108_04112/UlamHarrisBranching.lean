module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Kryven, Rik Versendaal, "Giant
   component in the configuration model under geometric constraints", arXiv:2108.04112,
   https://arxiv.org/abs/2108.04112. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.BranchingProcess.TreeMeasure
public import PaperLib.Probability.RandomWalk.TorusWalk
public import Papers.arxiv_2108_04112.BranchingProcess

import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration

/-!
# Canonical Ulam–Harris Lazy Branching Process and Many-to-One Moment Identity

This module constructs the canonical Ulam–Harris lazy multitype branching process, proves its
root-subtree disintegration law, and establishes the Many-to-One first-moment identity and uniform
Gaussian supremum upper bound for `d`-dimensional lazy simple random walks, under standard Lean
axioms:

1. **Canonical Ulam–Harris lazy branching process**: `LazyBranchingSample`, `lazyBranchingMeasure`,
   `lazyNodePos`, `lazyBranchingCount`, `measurable_lazyBranchingCount`, `lazyTorusBranchingCount`,
   `lazyBranchingCount_le_lazyTorusBranchingCount`, and `lazyBranchingRootSplit`.
2. **Many-to-One and uniform Gaussian bound**: `hasFiniteOffspringMean_of_Ioi_eq_zero`,
   `integral_lazyBranchingCount`, and `exists_lazyLatticePositionMeasure_real_le`, plus public
   disintegration/integrability API for `Papers.arxiv_2108_04112.BranchingSpreading`.

## Source correspondence

`Compartments_Higher_dimensions_ArXiv_15_12_2021.tex`
(`arXiv:2108.04112`, Section 3 ``, L559–646):
- Canonical Ulam–Harris branching-walk space and Many-to-One identity supporting the repair of
  Proposition 3.3 (``).

## Formalization Notes

- Proposition 3.3 (``) fails as stated for every `δ > 0`
  (see `Papers.arxiv_2108_04112.BranchingConcentration`); repaired in
  `Papers.arxiv_2108_04112.BranchingSpreading`.
-/

public section

namespace Papers.arxiv_2108_04112

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Finset NNReal Topology

/-! ### 1. Canonical Ulam–Harris Lazy Branching Process and Root-Subtree Disintegration -/

section UlamHarrisLazyBranching

/-- Sample space `(List ℕ → ℕ) × (List ℕ → Fin d → ℤ)` for a Galton–Watson tree with lazy walk
steps on every Ulam–Harris node. -/
abbrev LazyBranchingSample (d : ℕ) : Type := (List ℕ → ℕ) × (List ℕ → Fin d → ℤ)

/-- Canonical product measure on `LazyBranchingSample d`. -/
noncomputable def lazyBranchingMeasure (d : ℕ) (ν : Measure ℕ) :
    Measure (LazyBranchingSample d) :=
  (ProbabilityTheory.gwTreeMeasure ν).prod
    (Measure.infinitePi fun _ : List ℕ ↦ ProbabilityTheory.lazyLatticeStepMeasure d)

theorem lazyBranchingMeasure_def (d : ℕ) (ν : Measure ℕ) :
    lazyBranchingMeasure d ν = (ProbabilityTheory.gwTreeMeasure ν).prod
      (Measure.infinitePi fun _ : List ℕ ↦ ProbabilityTheory.lazyLatticeStepMeasure d) := by rfl

/-- Probability measure instance for `lazyBranchingMeasure d ν`. -/
instance instIsProbabilityMeasureLazyBranchingMeasure (d : ℕ) (ν : Measure ℕ)
    [IsProbabilityMeasure ν] : IsProbabilityMeasure (lazyBranchingMeasure d ν) := by
  rw [lazyBranchingMeasure_def]; infer_instance

/-- Lattice position in `Fin d → ℤ` of Ulam–Harris node `u`. -/
def lazyNodePos {d : ℕ} (s : LazyBranchingSample d) (u : List ℕ) : Fin d → ℤ :=
  ∑ k ∈ Finset.range u.length, s.2 (u.take (k + 1))

theorem lazyNodePos_def {d : ℕ} (s : LazyBranchingSample d) (u : List ℕ) :
    lazyNodePos s u = ∑ k ∈ Finset.range u.length, s.2 (u.take (k + 1)) := by rfl

@[simp, grind =]
theorem lazyNodePos_nil {d : ℕ} (s : LazyBranchingSample d) : lazyNodePos s [] = 0 := by
  simp [lazyNodePos_def]

theorem lazyNodePos_snoc {d : ℕ} (s : LazyBranchingSample d) (u : List ℕ) (i : ℕ) :
    lazyNodePos s (u ++ [i]) = lazyNodePos s u + s.2 (u ++ [i]) := by
  rw [lazyNodePos_def, lazyNodePos_def, List.length_append, List.length_singleton,
    Finset.sum_range_succ]
  exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun k hk ↦ by
    rw [List.take_append_of_le_length (Nat.succ_le_of_lt (Finset.mem_range.mp hk))])
    (by rw [List.take_of_length_le (by simp)])

private lemma take_succ_ne_nil (u : List ℕ) {k : ℕ} (hk : k < u.length) : u.take (k + 1) ≠ [] := by
  intro h; have hlen := congrArg List.length h
  rw [List.length_take, min_eq_left (Nat.succ_le_of_lt hk), List.length_nil] at hlen; omega

/-- Measurability of a countably-indexed measurable family composed with a measurable selector. -/
theorem measurable_countable_index {ι α β : Type*} [Countable ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] [MeasurableSpace α] [MeasurableSpace β]
    {g : α → ι} (hg : Measurable g) {f : ι → α → β} (hf : ∀ i, Measurable (f i)) :
    Measurable fun a ↦ f (g a) a := fun s hs ↦ by
  rw [show (fun a ↦ f (g a) a) ⁻¹' s = ⋃ i : ι, (g ⁻¹' {i}) ∩ ((f i) ⁻¹' s) by ext a; simp]
  exact MeasurableSet.iUnion fun i ↦ (hg (measurableSet_singleton i)).inter (hf i hs)

private def zeroRootWalk {d : ℕ} (η : List ℕ → Fin d → ℤ) : List ℕ → Fin d → ℤ :=
  fun w ↦ if w = [] then 0 else η w

/-- Replaces the root walk increment at `[]` with `0` in a `LazyBranchingSample d`. -/
def zeroRootSample {d : ℕ} (s : LazyBranchingSample d) : LazyBranchingSample d :=
  (s.1, zeroRootWalk s.2)

/-- Subtree branching sample rooted at child `i`, with root walk increment zeroed. -/
def subSampleZeroRoot {d : ℕ} (i : ℕ) (s : LazyBranchingSample d) : LazyBranchingSample d :=
  (ProbabilityTheory.ulamHarrisShift [i] s.1, zeroRootWalk fun w ↦ s.2 (i :: w))

private lemma measurable_zeroRootWalk (d : ℕ) : Measurable (zeroRootWalk (d := d)) :=
  Measurable.of_eval fun w ↦ by
    by_cases hw : w = [] <;> simp only [zeroRootWalk, hw, ↓reduceIte]
    · exact measurable_const
    · exact measurable_pi_apply w

/-- Measurability of `zeroRootSample`. -/
theorem measurable_zeroRootSample (d : ℕ) : Measurable (zeroRootSample (d := d)) :=
  measurable_fst.prodMk ((measurable_zeroRootWalk d).comp measurable_snd)

private lemma measurable_subSampleZeroRoot (d i : ℕ) :
    Measurable (subSampleZeroRoot (d := d) i) :=
  ((ProbabilityTheory.measurable_ulamHarrisShift [i]).comp measurable_fst).prodMk
    ((measurable_zeroRootWalk d).comp
      ((Measurable.of_eval fun w ↦ measurable_pi_apply (i :: w)).comp measurable_snd))

private lemma lazyNodePos_zeroRootSample {d : ℕ} (s : LazyBranchingSample d) (u : List ℕ) :
    lazyNodePos (zeroRootSample s) u = lazyNodePos s u :=
  Finset.sum_congr rfl fun k hk ↦ by
    simp [zeroRootSample, zeroRootWalk, take_succ_ne_nil u (Finset.mem_range.mp hk)]

private lemma lazyNodePos_cons {d : ℕ} (s : LazyBranchingSample d) (i : ℕ) (u : List ℕ) :
    lazyNodePos s (i :: u) = s.2 [i] + lazyNodePos (subSampleZeroRoot i s) u := by
  rw [lazyNodePos_def, lazyNodePos_def, List.length_cons, Finset.sum_range_succ', add_comm]
  simp only [List.take_succ_cons, List.take_zero]
  exact congrArg (s.2 [i] + ·) (Finset.sum_congr rfl fun k hk ↦ by
    simp [subSampleZeroRoot, zeroRootWalk, take_succ_ne_nil u (Finset.mem_range.mp hk)])

/-- Number of generation-`n` alive particles at lattice position `v : Fin d → ℤ`. -/
def lazyBranchingCount (d n : ℕ) (v : Fin d → ℤ) (s : LazyBranchingSample d) : ℕ :=
  #((ProbabilityTheory.ulamHarrisGenFinset s.1 n).filter (fun u ↦ lazyNodePos s u = v))

theorem lazyBranchingCount_def (d n : ℕ) (v : Fin d → ℤ) (s : LazyBranchingSample d) :
    lazyBranchingCount d n v s =
      #((ProbabilityTheory.ulamHarrisGenFinset s.1 n).filter
        (fun u ↦ lazyNodePos s u = v)) := by rfl

@[simp, grind =]
theorem lazyBranchingCount_zero (d : ℕ) (v : Fin d → ℤ) (s : LazyBranchingSample d) :
    lazyBranchingCount d 0 v s = if (0 : Fin d → ℤ) = v then 1 else 0 := by
  rw [lazyBranchingCount_def, ProbabilityTheory.ulamHarrisGenFinset_zero]
  split_ifs with h <;> simp [Finset.filter_singleton, h]

theorem lazyBranchingCount_le_ulamHarrisGenSize (d n : ℕ) (v : Fin d → ℤ)
    (s : LazyBranchingSample d) :
    lazyBranchingCount d n v s ≤ ProbabilityTheory.ulamHarrisGenSize s.1 n :=
  Finset.card_filter_le _ _

/-- Zeroing the root walk increment does not change `lazyBranchingCount`. -/
theorem lazyBranchingCount_zeroRootSample (d n : ℕ) (v : Fin d → ℤ)
    (s : LazyBranchingSample d) :
    lazyBranchingCount d n v (zeroRootSample s) = lazyBranchingCount d n v s := by
  rw [lazyBranchingCount_def, lazyBranchingCount_def, show (zeroRootSample s).1 = s.1 from rfl]
  congr 1; ext u; simp [lazyNodePos_zeroRootSample]

/-- Recursive decomposition of `lazyBranchingCount` at generation `n + 1` over root children. -/
theorem lazyBranchingCount_succ (d n : ℕ) (v : Fin d → ℤ) (s : LazyBranchingSample d) :
    lazyBranchingCount d (n + 1) v s =
      ∑ i ∈ Finset.range (s.1 []),
        lazyBranchingCount d n (v - s.2 [i]) (subSampleZeroRoot i s) := by
  let S := ProbabilityTheory.ulamHarrisGenFinset
  rw [lazyBranchingCount_def, ProbabilityTheory.ulamHarrisGenFinset_succ_eq_biUnion_ulamHarrisShift,
    Finset.filter_biUnion, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hmap : ((S (ProbabilityTheory.ulamHarrisShift [i] s.1) n).map
          ⟨fun u ↦ i :: u, List.cons_injective⟩).filter (fun w ↦ lazyNodePos s w = v) =
        ((S (ProbabilityTheory.ulamHarrisShift [i] s.1) n).filter
          (fun u ↦ lazyNodePos (subSampleZeroRoot i s) u = v - s.2 [i])).map
          ⟨fun u ↦ i :: u, List.cons_injective⟩ := by
      ext w; simp only [Finset.mem_filter, Finset.mem_map, Function.Embedding.coeFn_mk]
      exact ⟨fun ⟨⟨u, hu, hwu⟩, hp⟩ ↦ by
          subst hwu; rw [lazyNodePos_cons] at hp
          exact ⟨u, ⟨hu, eq_sub_iff_add_eq'.mpr hp⟩, rfl⟩,
        fun ⟨u, ⟨hu, hp⟩, hwu⟩ ↦ hwu ▸ ⟨⟨u, hu, rfl⟩, by
          rw [lazyNodePos_cons]; exact eq_sub_iff_add_eq'.mp hp⟩⟩
    rw [hmap, Finset.card_map, lazyBranchingCount_def]; rfl
  · intro i _ j _ hij; refine Finset.disjoint_left.mpr fun w hwi hwj ↦ hij ?_
    simp only [Finset.mem_filter, Finset.mem_map, Function.Embedding.coeFn_mk] at hwi hwj
    rcases hwi with ⟨⟨u, _, rfl⟩, _⟩; rcases hwj with ⟨⟨u', _, heq⟩, _⟩
    exact (List.cons.inj heq).1.symm

/-- Measurability of `lazyBranchingCount d n v` on `LazyBranchingSample d`. -/
@[fun_prop]
theorem measurable_lazyBranchingCount (d n : ℕ) (v : Fin d → ℤ) :
    Measurable (lazyBranchingCount d n v) := by
  induction n generalizing v with
  | zero =>
    rw [show lazyBranchingCount d 0 v = fun _ ↦ if (0 : Fin d → ℤ) = v then 1 else 0 from
      funext (lazyBranchingCount_zero d v)]; exact measurable_const
  | succ n ih =>
    rw [show lazyBranchingCount d (n + 1) v = fun s ↦ ∑ i ∈ Finset.range (s.1 []),
        lazyBranchingCount d n (v - s.2 [i]) (subSampleZeroRoot i s) from
      funext (lazyBranchingCount_succ d n v)]
    exact measurable_countable_index (g := fun s : LazyBranchingSample d ↦ s.1 [])
      ((measurable_pi_apply []).comp measurable_fst)
      (f := fun k s ↦ ∑ i ∈ Finset.range k,
        lazyBranchingCount d n (v - s.2 [i]) (subSampleZeroRoot i s))
      fun k ↦ Finset.measurable_sum (Finset.range k) fun i _ ↦
        measurable_countable_index (g := fun s : LazyBranchingSample d ↦ s.2 [i])
          ((measurable_pi_apply [i]).comp measurable_snd)
          (f := fun w s ↦ lazyBranchingCount d n (v - w) (subSampleZeroRoot i s))
          fun w ↦ (ih (v - w)).comp (measurable_subSampleZeroRoot d i)

/-- Number of generation-`n` alive particles projecting to torus compartment `j`. -/
def lazyTorusBranchingCount {d k : ℕ} (i₀ : CompartmentIdx d k) (n : ℕ)
    (j : CompartmentIdx d k) (s : LazyBranchingSample d) : ℕ :=
  #((ProbabilityTheory.ulamHarrisGenFinset s.1 n).filter
    (fun u ↦ i₀ + ProbabilityTheory.intToTorus (lazyNodePos s u) = j))

theorem lazyTorusBranchingCount_def {d k : ℕ} (i₀ : CompartmentIdx d k) (n : ℕ)
    (j : CompartmentIdx d k) (s : LazyBranchingSample d) :
    lazyTorusBranchingCount i₀ n j s =
      #((ProbabilityTheory.ulamHarrisGenFinset s.1 n).filter
        (fun u ↦ i₀ + ProbabilityTheory.intToTorus (lazyNodePos s u) = j)) := by rfl

theorem lazyBranchingCount_le_lazyTorusBranchingCount {d k : ℕ} (i₀ : CompartmentIdx d k)
    (n : ℕ) (v : Fin d → ℤ) (s : LazyBranchingSample d) :
    lazyBranchingCount d n v s ≤
      lazyTorusBranchingCount i₀ n (i₀ + ProbabilityTheory.intToTorus v) s := by
  rw [lazyBranchingCount_def, lazyTorusBranchingCount_def]
  exact Finset.card_le_card (Finset.subset_iff.mpr fun u hu ↦ by
    simp only [Finset.mem_filter] at hu ⊢; exact ⟨hu.1, by rw [hu.2]⟩)

private lemma infinitePi_prod_map_zip {ι α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : ι → Measure α) (ν : ι → Measure β) [∀ i, IsProbabilityMeasure (μ i)]
    [∀ i, IsProbabilityMeasure (ν i)] :
    ((Measure.infinitePi μ).prod (Measure.infinitePi ν)).map (fun p i ↦ (p.1 i, p.2 i)) =
      Measure.infinitePi fun i ↦ (μ i).prod (ν i) := by
  refine Measure.eq_infinitePi (fun i ↦ (μ i).prod (ν i)) fun s t ht ↦ ?_
  let Φ : (ι → α) × (ι → β) → (s → α × β) := fun p i ↦ (p.1 i, p.2 i)
  have hΦ : Φ = (MeasurableEquiv.arrowProdEquivProdArrow α β s).symm ∘
      Prod.map s.restrict s.restrict := by ext p i <;> rfl
  have hΦ_meas : Measurable Φ := hΦ ▸
    (MeasurableEquiv.arrowProdEquivProdArrow α β s).symm.measurable.comp
      ((Finset.measurable_restrict s).prodMap (Finset.measurable_restrict s))
  have hzip_meas : Measurable (fun (p : (ι → α) × (ι → β)) i ↦ (p.1 i, p.2 i)) :=
    Measurable.of_eval fun i ↦
      ((measurable_pi_apply i).comp measurable_fst).prodMk
        ((measurable_pi_apply i).comp measurable_snd)
  have hmap : ((Measure.infinitePi μ).prod (Measure.infinitePi ν)).map Φ =
      Measure.pi fun i : s ↦ (μ i).prod (ν i) := by
    rw [hΦ, ← Measure.map_map (MeasurableEquiv.arrowProdEquivProdArrow α β s).symm.measurable
        ((Finset.measurable_restrict s).prodMap (Finset.measurable_restrict s)),
      ← Measure.map_prod_map _ _ (Finset.measurable_restrict s) (Finset.measurable_restrict s),
      Measure.infinitePi_map_restrict, Measure.infinitePi_map_restrict]
    exact (measurePreserving_arrowProdEquivProdArrow α β s _ _).symm.map_eq
  rw [Measure.map_apply hzip_meas (MeasurableSet.pi s.countable_toSet fun i _ ↦ ht i),
    show (fun p : (ι → α) × (ι → β) ↦ fun i ↦ (p.1 i, p.2 i)) ⁻¹' (s : Set ι).pi t =
      Φ ⁻¹' (Set.univ.pi fun i : s ↦ t i) by ext p; simp [Φ],
    ← Measure.map_apply hΦ_meas (.univ_pi fun i : s ↦ ht i), hmap, Measure.pi_pi]
  exact s.prod_coe_sort (fun i ↦ ((μ i).prod (ν i)) (t i))

/-- Splits a `LazyBranchingSample d` into root offspring count and child `(step, subtree)` pairs. -/
def lazyBranchingRootSplit {d : ℕ} (s : LazyBranchingSample d) :
    ℕ × (ℕ → (Fin d → ℤ) × LazyBranchingSample d) :=
  (s.1 [], fun i ↦ (s.2 [i], subSampleZeroRoot i s))

theorem lazyBranchingRootSplit_def {d : ℕ} (s : LazyBranchingSample d) :
    lazyBranchingRootSplit s = (s.1 [], fun i ↦ (s.2 [i], subSampleZeroRoot i s)) := by rfl

private lemma measurable_lazyBranchingRootSplit (d : ℕ) :
    Measurable (lazyBranchingRootSplit (d := d)) :=
  ((measurable_pi_apply []).comp measurable_fst).prodMk (Measurable.of_eval fun i ↦
    ((measurable_pi_apply [i]).comp measurable_snd).prodMk (measurable_subSampleZeroRoot d i))

private lemma lazyBranchingMeasure_map_rootSplit (d : ℕ) (ν : Measure ℕ)
    [IsProbabilityMeasure ν] :
    (lazyBranchingMeasure d ν).map (lazyBranchingRootSplit (d := d)) =
      ν.prod (Measure.infinitePi fun _ : ℕ ↦
        (ProbabilityTheory.lazyLatticeStepMeasure d).prod
          ((lazyBranchingMeasure d ν).map zeroRootSample)) := by
  let step := ProbabilityTheory.lazyLatticeStepMeasure d
  let Q : Measure (List ℕ → Fin d → ℤ) := Measure.infinitePi fun _ : List ℕ ↦ step
  have hsplit_zero : Q.map (fun η ↦ (η [], zeroRootWalk η)) = step.prod (Q.map zeroRootWalk) := by
    have hset := (iIndepFun_infinitePi (P := fun _ : List ℕ ↦ step) (X := fun _ x ↦ x)
      (fun _ ↦ measurable_id)).indepFun_set {[]} {w : List ℕ | w ≠ []}
      (Set.disjoint_singleton_left.mpr (by simp)) (fun _ ↦ measurable_pi_apply _)
    let ψ : (({w : List ℕ | w ≠ []} : Set (List ℕ)) → Fin d → ℤ) → (List ℕ → Fin d → ℤ) :=
      fun z w ↦ if hw : w = [] then 0 else z ⟨w, hw⟩
    have hψ : Measurable ψ := Measurable.of_eval fun w ↦ by
      by_cases hw : w = [] <;> simp only [ψ, hw, ↓reduceDIte]
      · exact measurable_const
      · exact measurable_pi_apply (⟨w, hw⟩ : ↥{w : List ℕ | w ≠ []})
    have hind_pair : (fun η ↦ η []) ⟂ᵢ[Q] (zeroRootWalk (d := d)) := by
      change ((fun (z : ({[]} : Set (List ℕ)) → Fin d → ℤ) ↦ z ⟨[], rfl⟩) ∘
        fun η (i : ↥({[]} : Set (List ℕ))) ↦ η i.1) ⟂ᵢ[Q] (zeroRootWalk (d := d))
      rw [show zeroRootWalk (d := d) = ψ ∘ fun η (i : ↥{w : List ℕ | w ≠ []}) ↦ η i.1 by
        ext η w; by_cases hw : w = [] <;> simp [ψ, zeroRootWalk, hw]]
      exact hset.comp (measurable_pi_apply _) hψ
    rw [(indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply []).aemeasurable
      (measurable_zeroRootWalk d).aemeasurable).mp hind_pair, Measure.infinitePi_map_eval]
  have hwalk : Q.map (fun η (i : ℕ) ↦ (η [i], zeroRootWalk fun w ↦ η (i :: w))) =
      Measure.infinitePi fun _ : ℕ ↦ step.prod (Q.map zeroRootWalk) := by
    have hf₁ : Measurable (fun (f : ℕ → List ℕ → Fin d → ℤ) i ↦
        (f i [], zeroRootWalk (f i))) :=
      Measurable.of_eval fun i ↦
        ((measurable_pi_apply []).comp (measurable_pi_apply i)).prodMk
          ((measurable_zeroRootWalk d).comp (measurable_pi_apply i))
    have hf₂ : Measurable (fun (η : List ℕ → Fin d → ℤ) (i : ℕ) (w : List ℕ) ↦ η (i :: w)) :=
      Measurable.of_eval fun i ↦ Measurable.of_eval fun w ↦ measurable_pi_apply (i :: w)
    have hshift : Q.map (fun η (i : ℕ) (w : List ℕ) ↦ η (i :: w)) =
        Measure.infinitePi fun _ : ℕ ↦ Q := by
      rw [show (fun η (i : ℕ) (w : List ℕ) ↦ η (i :: w)) =
          (MeasurableEquiv.curry ℕ (List ℕ) (Fin d → ℤ)) ∘
            (fun (η : List ℕ → Fin d → ℤ) (p : ℕ × List ℕ) ↦ η (p.1 :: p.2)) from rfl,
        ← Measure.map_map (MeasurableEquiv.curry ℕ (List ℕ) (Fin d → ℤ)).measurable
          (Measurable.of_eval fun p ↦ measurable_pi_apply (p.1 :: p.2)),
        Measure.map_infinitePi_infinitePi_of_inj (fun ⟨_, _⟩ ⟨_, _⟩ h ↦
          Prod.ext (List.cons.inj h).1 (List.cons.inj h).2),
        Measure.infinitePi_map_curry (μ := fun _ _ ↦ step)]
    rw [show (fun (η : List ℕ → Fin d → ℤ) i ↦ (η [i], zeroRootWalk fun w ↦ η (i :: w))) =
        (fun (f : ℕ → List ℕ → Fin d → ℤ) i ↦ (f i [], zeroRootWalk (f i))) ∘
          (fun η (i : ℕ) (w : List ℕ) ↦ η (i :: w)) from rfl,
      ← Measure.map_map hf₁ hf₂, hshift, Measure.infinitePi_map_pi (fun _ : ℕ ↦ Q)
        (fun _ ↦ (measurable_pi_apply []).prodMk (measurable_zeroRootWalk d))]
    simp_rw [hsplit_zero]
  let splitTree : (List ℕ → ℕ) → ℕ × (ℕ → List ℕ → ℕ) :=
    fun ω ↦ (ω [], fun i ↦ ProbabilityTheory.ulamHarrisShift [i] ω)
  let splitWalk : (List ℕ → Fin d → ℤ) → ℕ → (Fin d → ℤ) × (List ℕ → Fin d → ℤ) :=
    fun η i ↦ (η [i], zeroRootWalk fun w ↦ η (i :: w))
  have hsplitTree_meas : Measurable splitTree := (measurable_pi_apply []).prodMk
    (Measurable.of_eval fun i ↦ ProbabilityTheory.measurable_ulamHarrisShift [i])
  have hsplitWalk_meas : Measurable splitWalk := Measurable.of_eval fun i ↦
    (measurable_pi_apply [i]).prodMk ((measurable_zeroRootWalk d).comp
      (Measurable.of_eval fun w ↦ measurable_pi_apply (i :: w)))
  let swapAssoc : (List ℕ → ℕ) × ((Fin d → ℤ) × (List ℕ → Fin d → ℤ)) →
      (Fin d → ℤ) × LazyBranchingSample d := fun q ↦ (q.2.1, (q.1, q.2.2))
  have hswapAssoc_meas : Measurable swapAssoc := (measurable_fst.comp measurable_snd).prodMk
    (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  have hswapAssoc_mp :
      ((ProbabilityTheory.gwTreeMeasure ν).prod (step.prod (Q.map zeroRootWalk))).map swapAssoc =
        step.prod ((lazyBranchingMeasure d ν).map zeroRootSample) := by
    rw [show swapAssoc = (MeasurableEquiv.prodAssoc : ((Fin d → ℤ) × (List ℕ → ℕ)) ×
          (List ℕ → Fin d → ℤ) → _) ∘ (Prod.map Prod.swap id) ∘
          (MeasurableEquiv.prodAssoc).symm from rfl,
      ← Measure.map_map (MeasurableEquiv.prodAssoc).measurable ((measurable_swap.prodMap
        measurable_id).comp (MeasurableEquiv.prodAssoc).symm.measurable),
      ← Measure.map_map (measurable_swap.prodMap measurable_id)
        (MeasurableEquiv.prodAssoc).symm.measurable,
      (MeasureTheory.measurePreserving_prodAssoc _ _ _).symm.map_eq,
      ← Measure.map_prod_map _ _ measurable_swap measurable_id,
      Measure.measurePreserving_swap.map_eq, Measure.map_id,
      (MeasureTheory.measurePreserving_prodAssoc _ _ _).map_eq, lazyBranchingMeasure_def,
      show zeroRootSample (d := d) = Prod.map id (zeroRootWalk (d := d)) from rfl,
      ← Measure.map_prod_map _ _ measurable_id (measurable_zeroRootWalk d), Measure.map_id]
  let zipPair : (ℕ → List ℕ → ℕ) × (ℕ → (Fin d → ℤ) × (List ℕ → Fin d → ℤ)) →
      (ℕ → (List ℕ → ℕ) × ((Fin d → ℤ) × (List ℕ → Fin d → ℤ))) := fun q i ↦ (q.1 i, q.2 i)
  have hzip_meas : Measurable zipPair := Measurable.of_eval fun i ↦
    ((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd)
  let applySwap : (ℕ → (List ℕ → ℕ) × ((Fin d → ℤ) × (List ℕ → Fin d → ℤ))) →
      ℕ → (Fin d → ℤ) × LazyBranchingSample d := fun f i ↦ swapAssoc (f i)
  have happlySwap_meas : Measurable applySwap :=
    Measurable.of_eval fun i ↦ hswapAssoc_meas.comp (measurable_pi_apply i)
  let reassoc : (ℕ × (ℕ → List ℕ → ℕ)) × (ℕ → (Fin d → ℤ) × (List ℕ → Fin d → ℤ)) →
      ℕ × (ℕ → (Fin d → ℤ) × LazyBranchingSample d) :=
    fun p ↦ (p.1.1, fun i ↦ ((p.2 i).1, (p.1.2 i, (p.2 i).2)))
  have hreassoc_eq : reassoc =
      (Prod.map id applySwap) ∘ (Prod.map id zipPair) ∘ MeasurableEquiv.prodAssoc := rfl
  have hreassoc_meas : Measurable reassoc := hreassoc_eq ▸
    (measurable_id.prodMap happlySwap_meas).comp
      ((measurable_id.prodMap hzip_meas).comp (MeasurableEquiv.prodAssoc).measurable)
  rw [show lazyBranchingRootSplit (d := d) = reassoc ∘ Prod.map splitTree splitWalk from rfl,
    ← Measure.map_map hreassoc_meas (hsplitTree_meas.prodMap hsplitWalk_meas),
    lazyBranchingMeasure_def, ← Measure.map_prod_map _ _ hsplitTree_meas hsplitWalk_meas,
    ProbabilityTheory.gwTreeMeasure_map_root_shift ν, hwalk, hreassoc_eq,
    ← Measure.map_map (measurable_id.prodMap happlySwap_meas)
      ((measurable_id.prodMap hzip_meas).comp (MeasurableEquiv.prodAssoc).measurable),
    ← Measure.map_map (measurable_id.prodMap hzip_meas) (MeasurableEquiv.prodAssoc).measurable,
    (MeasureTheory.measurePreserving_prodAssoc _ _ _).map_eq,
    ← Measure.map_prod_map _ _ measurable_id hzip_meas, Measure.map_id,
    infinitePi_prod_map_zip, ← Measure.map_prod_map ν _ measurable_id happlySwap_meas,
    Measure.map_id, Measure.infinitePi_map_pi
      (fun _ : ℕ ↦ (ProbabilityTheory.gwTreeMeasure ν).prod (step.prod (Q.map zeroRootWalk)))
      (fun _ ↦ hswapAssoc_meas)]
  simp_rw [hswapAssoc_mp, lazyBranchingMeasure_def]; rfl

end UlamHarrisLazyBranching

/-! ### 2. Many-to-One First-Moment Identity and Uniform Gaussian Walk Bound -/

section ManyToOne

/-- Any function `ℕ → ℝ` is integrable under a probability measure supported on `[0, B]`. -/
theorem integrable_natCast_of_Ioi_eq_zero {ν : Measure ℕ} [IsProbabilityMeasure ν]
    {B : ℕ} (hB : ν (Set.Ioi B) = 0) (f : ℕ → ℝ) : Integrable f ν := by
  let M : ℝ :=
    (Finset.range (B + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos B)⟩ fun k ↦ ‖f k‖
  refine (integrable_const M).mono' (measurable_of_countable f).aestronglyMeasurable ?_
  have hae : ∀ᵐ k : ℕ ∂ν, k ≤ B := by
    rw [ae_iff, show {k : ℕ | ¬ k ≤ B} = Set.Ioi B by ext k; simp]; exact hB
  filter_upwards [hae] with k hk
  exact Finset.le_sup' (f := fun j ↦ ‖f j‖) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))

/-- A probability measure on `ℕ` supported on `[0, B]` has finite offspring mean. -/
theorem hasFiniteOffspringMean_of_Ioi_eq_zero (ν : Measure ℕ) [IsProbabilityMeasure ν]
    {B : ℕ} (hB : ν (Set.Ioi B) = 0) : ProbabilityTheory.HasFiniteOffspringMean ν :=
  ⟨inferInstance, integrable_natCast_of_Ioi_eq_zero hB _⟩

private lemma ae_ulamHarrisGenSize_le {ν : Measure ℕ} [IsProbabilityMeasure ν] {B : ℕ}
    (hB : ν (Set.Ioi B) = 0) (n : ℕ) :
    ∀ᵐ ω ∂ProbabilityTheory.gwTreeMeasure ν,
      ProbabilityTheory.ulamHarrisGenSize ω n ≤ B ^ n := by
  have hdesc0 := ProbabilityTheory.gwDescendantMeasure_Ioi_pow_eq_zero ν hB n
  rw [← ProbabilityTheory.gwTreeMeasure_map_ulamHarrisGenSize ν n,
    Measure.map_apply (ProbabilityTheory.measurable_ulamHarrisGenSize n)
      measurableSet_Ioi] at hdesc0
  rwa [ae_iff, show {ω : List ℕ → ℕ | ¬ ProbabilityTheory.ulamHarrisGenSize ω n ≤ B ^ n} =
    (fun ω ↦ ProbabilityTheory.ulamHarrisGenSize ω n) ⁻¹' Set.Ioi (B ^ n) by ext ω; simp]

private lemma ae_lazyBranchingCount_le {d : ℕ} (ν : Measure ℕ) [IsProbabilityMeasure ν]
    {B : ℕ} (hB : ν (Set.Ioi B) = 0) (n : ℕ) (v : Fin d → ℤ) :
    ∀ᵐ s ∂lazyBranchingMeasure d ν, (lazyBranchingCount d n v s : ℝ) ≤ (B : ℝ) ^ n := by
  have hae_gw := ae_ulamHarrisGenSize_le hB n; rw [ae_iff] at hae_gw
  have hae_fst : ∀ᵐ s ∂lazyBranchingMeasure d ν,
      ProbabilityTheory.ulamHarrisGenSize s.1 n ≤ B ^ n := by
    rw [ae_iff, lazyBranchingMeasure_def,
      show {s : LazyBranchingSample d | ¬ ProbabilityTheory.ulamHarrisGenSize s.1 n ≤ B ^ n} =
        {ω | ¬ ProbabilityTheory.ulamHarrisGenSize ω n ≤ B ^ n} ×ˢ Set.univ by ext s; simp,
      Measure.prod_prod, hae_gw, zero_mul]
  filter_upwards [hae_fst] with s hs
  exact_mod_cast (lazyBranchingCount_le_ulamHarrisGenSize d n v s).trans hs

/-- Square-integrability of `lazyBranchingCount d n v` under bounded offspring. -/
theorem memLp_two_lazyBranchingCount {d : ℕ} (ν : Measure ℕ) [IsProbabilityMeasure ν]
    {B : ℕ} (hB : ν (Set.Ioi B) = 0) (n : ℕ) (v : Fin d → ℤ) :
    MemLp (fun s ↦ (lazyBranchingCount d n v s : ℝ)) 2 (lazyBranchingMeasure d ν) :=
  MemLp.of_bound
    (measurable_from_nat.comp (measurable_lazyBranchingCount d n v)).aestronglyMeasurable
    ((B : ℝ) ^ n) (by
      filter_upwards [ae_lazyBranchingCount_le ν hB n v] with s hs
      rwa [Real.norm_of_nonneg (Nat.cast_nonneg _)])

/-- Measurability of the shifted child branching count. -/
theorem measurable_sub_lazyBranchingCount (d n : ℕ) (v : Fin d → ℤ) :
    Measurable (fun q : (Fin d → ℤ) × LazyBranchingSample d ↦
      (lazyBranchingCount d n (v - q.1) q.2 : ℝ)) :=
  measurable_from_nat.comp (measurable_countable_index (g := Prod.fst) measurable_fst
    (f := fun w (q : (Fin d → ℤ) × LazyBranchingSample d) ↦ lazyBranchingCount d n (v - w) q.2)
    fun w ↦ (measurable_lazyBranchingCount d n (v - w)).comp measurable_snd)

/-- Square-integrability of the shifted child branching count under the product child law. -/
theorem memLp_two_sub_lazyBranchingCount {d : ℕ} (ν : Measure ℕ) [IsProbabilityMeasure ν]
    {B : ℕ} (hB : ν (Set.Ioi B) = 0) (n : ℕ) (v : Fin d → ℤ) :
    MemLp (fun q : (Fin d → ℤ) × LazyBranchingSample d ↦
        (lazyBranchingCount d n (v - q.1) q.2 : ℝ)) 2
      ((ProbabilityTheory.lazyLatticeStepMeasure d).prod
        ((lazyBranchingMeasure d ν).map (zeroRootSample (d := d)))) := by
  let E : Set (LazyBranchingSample d) :=
    {s' | ¬ ProbabilityTheory.ulamHarrisGenSize s'.1 n ≤ B ^ n}
  have hms : MeasurableSet E := by
    convert ((ProbabilityTheory.measurable_ulamHarrisGenSize n).comp measurable_fst)
      (measurableSet_Ioi (a := B ^ n)) using 1; ext s'; simp [E]
  have hae_gw := ae_ulamHarrisGenSize_le hB n; rw [ae_iff] at hae_gw
  have hae_gen : ((lazyBranchingMeasure d ν).map (zeroRootSample (d := d))) E = 0 := by
    rw [Measure.map_apply (measurable_zeroRootSample d) hms,
      show zeroRootSample ⁻¹' E =
        {ω | ¬ ProbabilityTheory.ulamHarrisGenSize ω n ≤ B ^ n} ×ˢ Set.univ by
          ext s'; simp [E, zeroRootSample],
      lazyBranchingMeasure_def, Measure.prod_prod, hae_gw, zero_mul]
  refine MemLp.of_bound (measurable_sub_lazyBranchingCount d n v).aestronglyMeasurable
    ((B : ℝ) ^ n) ?_
  rw [ae_iff]
  refine measure_mono_null (t := Set.univ ×ˢ E)
    (fun q hq ↦ ⟨trivial, fun hle ↦ hq (by
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast (lazyBranchingCount_le_ulamHarrisGenSize d n (v - q.1) q.2).trans hle)⟩)
    (by rw [Measure.prod_prod, hae_gen, mul_zero])

/-- Root-subtree disintegration formula for expectations under `lazyBranchingMeasure d ν`. -/
theorem integral_comp_lazyBranchingRootSplit {d : ℕ} (ν : Measure ℕ)
    [IsProbabilityMeasure ν]
    {Φ : ℕ × (ℕ → (Fin d → ℤ) × LazyBranchingSample d) → ℝ} (hΦ_meas : Measurable Φ)
    (hΦ_int : Integrable (Φ ∘ lazyBranchingRootSplit (d := d)) (lazyBranchingMeasure d ν)) :
    ∫ s, Φ (lazyBranchingRootSplit s) ∂lazyBranchingMeasure d ν =
      ∫ k : ℕ, ∫ f : ℕ → (Fin d → ℤ) × LazyBranchingSample d, Φ (k, f)
        ∂(Measure.infinitePi fun _ : ℕ ↦ (ProbabilityTheory.lazyLatticeStepMeasure d).prod
          ((lazyBranchingMeasure d ν).map (zeroRootSample (d := d)))) ∂ν := by
  let M := Measure.infinitePi fun _ : ℕ ↦ (ProbabilityTheory.lazyLatticeStepMeasure d).prod
    ((lazyBranchingMeasure d ν).map (zeroRootSample (d := d)))
  have hP₀ : IsProbabilityMeasure ((lazyBranchingMeasure d ν).map (zeroRootSample (d := d))) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_zeroRootSample d).aemeasurable).mpr
      inferInstance
  have hint_prod : Integrable Φ (ν.prod M) := by
    rw [← lazyBranchingMeasure_map_rootSplit d ν]
    exact (integrable_map_measure hΦ_meas.aestronglyMeasurable
      (measurable_lazyBranchingRootSplit d).aemeasurable).mpr hΦ_int
  rw [← MeasureTheory.integral_map (measurable_lazyBranchingRootSplit d).aemeasurable
      (by rw [lazyBranchingMeasure_map_rootSplit d ν]; exact hint_prod.aestronglyMeasurable),
    lazyBranchingMeasure_map_rootSplit d ν, MeasureTheory.integral_prod Φ hint_prod]

private lemma lazyLatticePositionMeasure_add (d a b : ℕ) :
    ((ProbabilityTheory.lazyLatticePositionMeasure d a).prod
      (ProbabilityTheory.lazyLatticePositionMeasure d b)).map (fun p ↦ p.1 + p.2) =
      ProbabilityTheory.lazyLatticePositionMeasure d (a + b) := by
  let step := ProbabilityTheory.lazyLatticeStepMeasure d
  let P : Measure (ℕ → Fin d → ℤ) := Measure.infinitePi fun _ : ℕ ↦ step
  let X : ℕ → (ℕ → Fin d → ℤ) → Fin d → ℤ := fun t ω ↦ ω t
  have hind : iIndepFun X P :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ step) (X := fun _ x ↦ x) (fun _ ↦ measurable_id)
  have hlaw : ∀ t : ℕ, HasLaw (X t) step P := fun t ↦
    ⟨(measurable_pi_apply t).aemeasurable, Measure.infinitePi_map_eval (fun _ : ℕ ↦ step) t⟩
  let S₁ : (ℕ → Fin d → ℤ) → Fin d → ℤ := fun ω ↦ ∑ t ∈ Finset.range a, X t ω
  let S₂ : (ℕ → Fin d → ℤ) → Fin d → ℤ := fun ω ↦ ∑ t ∈ Finset.range b, X (a + t) ω
  have hS₁ : Measurable S₁ := Finset.measurable_sum (Finset.range a) fun t _ ↦ measurable_pi_apply t
  have hS₂ : Measurable S₂ :=
    Finset.measurable_sum (Finset.range b) fun t _ ↦ measurable_pi_apply (a + t)
  have hlaw1 := ProbabilityTheory.hasLaw_sum_range_lazyLatticePositionMeasure hind hlaw a
  have hlaw2 := ProbabilityTheory.hasLaw_sum_range_lazyLatticePositionMeasure
    (hind.precomp fun i j h ↦ by omega) (fun t ↦ hlaw (a + t)) b
  have hlaw_sum : HasLaw (fun ω ↦ S₁ ω + S₂ ω)
      (ProbabilityTheory.lazyLatticePositionMeasure d (a + b)) P := by
    rw [show (fun ω ↦ S₁ ω + S₂ ω) = fun ω ↦ ∑ t ∈ Finset.range (a + b), X t ω by
      ext ω; simp [S₁, S₂, Finset.sum_range_add]]
    exact ProbabilityTheory.hasLaw_sum_range_lazyLatticePositionMeasure hind hlaw (a + b)
  have hind_pair : S₁ ⟂ᵢ[P] S₂ := by
    have hset := hind.indepFun_set (Set.Iio a) (Set.Ici a)
      (Set.Iio_disjoint_Ici le_rfl) (fun _ ↦ measurable_pi_apply _)
    let φ : (↥(Set.Iio a) → Fin d → ℤ) → Fin d → ℤ := fun z ↦ ∑ i ∈ (Finset.range a).attach,
      z ⟨i.1, Set.mem_Iio.mpr (Finset.mem_range.mp i.2)⟩
    let ψ : (↥(Set.Ici a) → Fin d → ℤ) → Fin d → ℤ := fun z ↦ ∑ i ∈ (Finset.range b).attach,
      z ⟨a + i.1, Set.mem_Ici.mpr (Nat.le_add_right a i.1)⟩
    rw [show S₁ = φ ∘ fun ω (i : ↥(Set.Iio a)) ↦ X i.1 ω by
        funext ω; dsimp only [Function.comp_apply, φ, S₁]
        exact (Finset.sum_attach (Finset.range a) (fun t ↦ X t ω)).symm,
      show S₂ = ψ ∘ fun ω (i : ↥(Set.Ici a)) ↦ X i.1 ω by
        funext ω; dsimp only [Function.comp_apply, ψ, S₂]
        exact (Finset.sum_attach (Finset.range b) (fun t ↦ X (a + t) ω)).symm]
    exact hset.comp (Finset.measurable_sum _ fun _ _ ↦ measurable_pi_apply _)
      (Finset.measurable_sum _ fun _ _ ↦ measurable_pi_apply _)
  have hmap_pair := (indepFun_iff_map_prod_eq_prod_map_map
    hlaw1.aemeasurable hlaw2.aemeasurable).mp hind_pair
  rw [hlaw1.map_eq, hlaw2.map_eq] at hmap_pair
  rw [← hmap_pair, Measure.map_map (measurable_of_countable _) (hS₁.prodMk hS₂)]
  exact hlaw_sum.map_eq

/-- Chapman–Kolmogorov integral identity for `lazyLatticePositionMeasure d (a + b)`. -/
theorem integral_lazyLatticePositionMeasure_add {d : ℕ} (a b : ℕ)
    (f : (Fin d → ℤ) → ℝ) {C : ℝ} (hf : ∀ x, ‖f x‖ ≤ C) :
    ∫ z, f z ∂ProbabilityTheory.lazyLatticePositionMeasure d (a + b) =
      ∫ x, (∫ y, f (x + y) ∂ProbabilityTheory.lazyLatticePositionMeasure d b)
        ∂ProbabilityTheory.lazyLatticePositionMeasure d a := by
  have hint : Integrable (fun p : (Fin d → ℤ) × (Fin d → ℤ) ↦ f (p.1 + p.2))
      ((ProbabilityTheory.lazyLatticePositionMeasure d a).prod
        (ProbabilityTheory.lazyLatticePositionMeasure d b)) :=
    (integrable_const C).mono' (measurable_of_countable _).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p ↦ hf (p.1 + p.2))
  rw [← lazyLatticePositionMeasure_add d a b,
    MeasureTheory.integral_map (measurable_of_countable _).aemeasurable
      (measurable_of_countable f).aestronglyMeasurable,
    MeasureTheory.integral_prod _ hint]

private lemma lazyLatticePositionMeasure_real_add_singleton {d : ℕ} (a b : ℕ) (v : Fin d → ℤ) :
    (ProbabilityTheory.lazyLatticePositionMeasure d (a + b)).real {v} =
      ∫ x, (ProbabilityTheory.lazyLatticePositionMeasure d b).real {v - x}
        ∂ProbabilityTheory.lazyLatticePositionMeasure d a := by
  let f : (Fin d → ℤ) → ℝ := ({v} : Set (Fin d → ℤ)).indicator 1
  rw [← integral_indicator_one (measurableSet_singleton v)]
  change ∫ z, f z ∂ProbabilityTheory.lazyLatticePositionMeasure d (a + b) = _
  rw [integral_lazyLatticePositionMeasure_add a b f (C := 1) fun x ↦ by
    rw [Real.norm_eq_abs]; dsimp [f]; rw [Set.indicator_apply]; split_ifs <;> norm_num]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  have hset : (fun y : Fin d → ℤ ↦ f (x + y)) = ({v - x} : Set (Fin d → ℤ)).indicator 1 := by
    ext y; simp only [f, Set.indicator_apply, Set.mem_singleton_iff, Pi.one_apply,
      eq_sub_iff_add_eq']
  simp_rw [hset, integral_indicator_one (measurableSet_singleton (v - x))]

/-- One-step recurrence for singleton probabilities of `lazyLatticePositionMeasure d (n + 1)`. -/
theorem lazyLatticePositionMeasure_real_succ_singleton {d : ℕ} (n : ℕ) (v : Fin d → ℤ) :
    (ProbabilityTheory.lazyLatticePositionMeasure d (n + 1)).real {v} =
      ∫ x, (ProbabilityTheory.lazyLatticePositionMeasure d n).real {v - x}
        ∂ProbabilityTheory.lazyLatticeStepMeasure d := by
  rw [Nat.add_comm n 1, lazyLatticePositionMeasure_real_add_singleton 1 n v,
    ProbabilityTheory.lazyLatticePositionMeasure_one_step]

/-- Upper bound `≤ 1` on expected squared singleton walk mass. -/
theorem integral_sq_lazyLatticePositionMeasure_le_one {d a b : ℕ} (v : Fin d → ℤ) :
    ∫ x, ((ProbabilityTheory.lazyLatticePositionMeasure d a).real {v - x}) ^ 2
      ∂ProbabilityTheory.lazyLatticePositionMeasure d b ≤ 1 :=
  (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
    (integrable_const (1 : ℝ)) (Filter.Eventually.of_forall fun y ↦ by
      have hm1 : (ProbabilityTheory.lazyLatticePositionMeasure d a).real {v - y} ≤ 1 :=
        measureReal_le_one
      nlinarith [measureReal_nonneg (μ := ProbabilityTheory.lazyLatticePositionMeasure d a)
        (s := {v - y})])).trans_eq (by simp)

/-- Expectation of the shifted child branching count under the single-step child product law. -/
theorem integral_sub_lazyBranchingCount {d : ℕ} (ν : Measure ℕ) [IsProbabilityMeasure ν]
    {B : ℕ} (hB : ν (Set.Ioi B) = 0) (n : ℕ) (v : Fin d → ℤ)
    (ih : ∀ w : Fin d → ℤ, ∫ s, (lazyBranchingCount d n w s : ℝ) ∂lazyBranchingMeasure d ν =
      (ProbabilityTheory.offspringMean ν) ^ n *
        (ProbabilityTheory.lazyLatticePositionMeasure d n).real {w}) :
    ∫ q : (Fin d → ℤ) × LazyBranchingSample d, (lazyBranchingCount d n (v - q.1) q.2 : ℝ)
      ∂((ProbabilityTheory.lazyLatticeStepMeasure d).prod
        ((lazyBranchingMeasure d ν).map (zeroRootSample (d := d)))) =
      (ProbabilityTheory.offspringMean ν) ^ n *
        (ProbabilityTheory.lazyLatticePositionMeasure d (n + 1)).real {v} := by
  have hP₀ : IsProbabilityMeasure ((lazyBranchingMeasure d ν).map (zeroRootSample (d := d))) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_zeroRootSample d).aemeasurable).mpr
      inferInstance
  have hsub (x : Fin d → ℤ) :
      ∫ y : LazyBranchingSample d, (lazyBranchingCount d n (v - x) y : ℝ)
          ∂((lazyBranchingMeasure d ν).map (zeroRootSample (d := d))) =
        (ProbabilityTheory.offspringMean ν) ^ n *
          (ProbabilityTheory.lazyLatticePositionMeasure d n).real {v - x} := by
    rw [MeasureTheory.integral_map (f := fun s' : LazyBranchingSample d ↦
        (lazyBranchingCount d n (v - x) s' : ℝ)) (measurable_zeroRootSample d).aemeasurable
      (measurable_from_nat.comp (measurable_lazyBranchingCount d n (v - x))).aestronglyMeasurable]
    simp_rw [lazyBranchingCount_zeroRootSample]; exact ih (v - x)
  rw [MeasureTheory.integral_prod _
    ((memLp_two_sub_lazyBranchingCount ν hB n v).integrable one_le_two)]
  simp_rw [hsub]
  rw [integral_const_mul, ← lazyLatticePositionMeasure_real_succ_singleton n v]

/-- **Many-to-One first-moment identity**: on the canonical Ulam–Harris lazy multitype branching
process with bounded offspring `ν (Set.Ioi B) = 0`, the expected generation-`n` particle count at
lattice site `v` equals `(offspringMean ν) ^ n * (lazyLatticePositionMeasure d n).real {v}`. -/
theorem integral_lazyBranchingCount {d : ℕ} (ν : Measure ℕ) [IsProbabilityMeasure ν]
    {B : ℕ} (hB : ν (Set.Ioi B) = 0) (n : ℕ) (v : Fin d → ℤ) :
    ∫ s, (lazyBranchingCount d n v s : ℝ) ∂lazyBranchingMeasure d ν =
      (ProbabilityTheory.offspringMean ν) ^ n *
        (ProbabilityTheory.lazyLatticePositionMeasure d n).real {v} := by
  let P := lazyBranchingMeasure d ν; let P₀ := P.map (zeroRootSample (d := d))
  let M := Measure.infinitePi fun _ : ℕ ↦ (ProbabilityTheory.lazyLatticeStepMeasure d).prod P₀
  have hP₀ : IsProbabilityMeasure P₀ :=
    (Measure.isProbabilityMeasure_map_iff (measurable_zeroRootSample d).aemeasurable).mpr
      inferInstance
  induction n generalizing v with
  | zero =>
    simp_rw [lazyBranchingCount_zero]
    rw [integral_const, probReal_univ, one_smul, pow_zero, one_mul,
      ProbabilityTheory.lazyLatticePositionMeasure_zero_steps,
      Measure.real, Measure.dirac_apply' _ (measurableSet_singleton v)]
    split_ifs with h <;> simp [h]
  | succ n ih =>
    let g : (Fin d → ℤ) × LazyBranchingSample d → ℝ :=
      fun q ↦ (lazyBranchingCount d n (v - q.1) q.2 : ℝ)
    have hg_meas : Measurable g := measurable_sub_lazyBranchingCount d n v
    let Φ : ℕ × (ℕ → (Fin d → ℤ) × LazyBranchingSample d) → ℝ :=
      fun p ↦ ∑ i ∈ Finset.range p.1, g (p.2 i)
    have hΦ_meas : Measurable Φ := measurable_countable_index (g := Prod.fst) measurable_fst
      (f := fun k (p : ℕ × (ℕ → (Fin d → ℤ) × LazyBranchingSample d)) ↦
        ∑ i ∈ Finset.range k, g (p.2 i))
      fun k ↦ Finset.measurable_sum (Finset.range k) fun i _ ↦
        hg_meas.comp ((measurable_pi_apply i).comp measurable_snd)
    have hsplit : (fun s : LazyBranchingSample d ↦ (lazyBranchingCount d (n + 1) v s : ℝ)) =
        Φ ∘ lazyBranchingRootSplit := by
      ext s
      rw [Function.comp_apply, lazyBranchingRootSplit_def, lazyBranchingCount_succ, Nat.cast_sum]
    have hq_val := integral_sub_lazyBranchingCount ν hB n v ih
    have hM_eval (i : ℕ) : M.map (fun f ↦ f i) =
        (ProbabilityTheory.lazyLatticeStepMeasure d).prod P₀ :=
      Measure.infinitePi_map_eval
        (fun _ : ℕ ↦ (ProbabilityTheory.lazyLatticeStepMeasure d).prod P₀) i
    have hterm_M (i : ℕ) : ∫ f : ℕ → (Fin d → ℤ) × LazyBranchingSample d, g (f i) ∂M =
        (ProbabilityTheory.offspringMean ν) ^ n *
          (ProbabilityTheory.lazyLatticePositionMeasure d (n + 1)).real {v} := by
      rw [← hq_val, ← hM_eval i, MeasureTheory.integral_map
        (measurable_pi_apply i).aemeasurable hg_meas.aestronglyMeasurable]
    have hterm_int_M (i : ℕ) : Integrable (fun f ↦ g (f i)) M := by
      change Integrable (g ∘ fun f : ℕ → (Fin d → ℤ) × LazyBranchingSample d ↦ f i) M
      rw [← integrable_map_measure hg_meas.aestronglyMeasurable
        (measurable_pi_apply i).aemeasurable, hM_eval i]
      exact (memLp_two_sub_lazyBranchingCount ν hB n v).integrable one_le_two
    have hinner_eq (k : ℕ) :
        ∫ f : ℕ → (Fin d → ℤ) × LazyBranchingSample d, Φ (k, f)
            ∂(Measure.infinitePi fun _ : ℕ ↦ (ProbabilityTheory.lazyLatticeStepMeasure d).prod
              ((lazyBranchingMeasure d ν).map (zeroRootSample (d := d)))) =
          (k : ℝ) * ((ProbabilityTheory.offspringMean ν) ^ n *
            (ProbabilityTheory.lazyLatticePositionMeasure d (n + 1)).real {v}) := by
      change ∫ f : ℕ → (Fin d → ℤ) × LazyBranchingSample d, Φ (k, f) ∂M = _
      dsimp only [Φ]; rw [integral_finsetSum _ fun i _ ↦ hterm_int_M i]
      simp_rw [hterm_M, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [show ∫ s, (lazyBranchingCount d (n + 1) v s : ℝ) ∂P =
        ∫ s, Φ (lazyBranchingRootSplit s) ∂P from by rw [hsplit]; rfl,
      integral_comp_lazyBranchingRootSplit ν hΦ_meas
        (hsplit ▸ (memLp_two_lazyBranchingCount ν hB (n + 1) v).integrable one_le_two),
      integral_congr_ae (Filter.Eventually.of_forall hinner_eq), integral_mul_const,
      ← ProbabilityTheory.offspringMean_def, pow_succ']; ring

/-- Uniform Gaussian supremum upper bound for the `d`-dimensional lazy simple random walk. -/
theorem exists_lazyLatticePositionMeasure_real_le {d : ℕ} (hd : 1 ≤ d) :
    ∃ C_sup > 0, ∀ (n : ℕ), 1 ≤ n → ∀ y : Fin d → ℤ,
      (ProbabilityTheory.lazyLatticePositionMeasure d n).real {y} ≤
        C_sup * (n : ℝ) ^ (-(d : ℝ) / 2) := by
  let γ : ℝ := ((2 * (d : ℝ) + 1) / (4 * Real.pi)) ^ ((d : ℝ) / 2)
  have hγ_pos : 0 < γ := by dsimp only [γ]; positivity
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp
    (ProbabilityTheory.tendsto_sup_lazyLatticeWalk_sub_gaussian hd)) γ hγ_pos
  let N₀ := max N 1; let C_sup : ℝ := max (2 * γ) ((N₀ : ℝ) ^ ((d : ℝ) / 2))
  refine ⟨C_sup, lt_max_of_lt_left (by positivity), fun n hn y ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hinv_cancel : (n : ℝ) ^ (-(d : ℝ) / 2) * (n : ℝ) ^ ((d : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add hn_pos, show -(d : ℝ) / 2 + (d : ℝ) / 2 = 0 by ring, Real.rpow_zero]
  have hrpow_pos : 0 < (n : ℝ) ^ (-(d : ℝ) / 2) := Real.rpow_pos_of_pos hn_pos _
  by_cases hn_ge : N₀ ≤ n
  · have hdist := hN n ((le_max_left N 1).trans hn_ge); rw [Real.dist_eq, sub_zero] at hdist
    have hsup_lt : |((n : ℝ) ^ ((d : ℝ) / 2) *
        (ProbabilityTheory.lazyLatticePositionMeasure d n).real {y} -
          ProbabilityTheory.lazyLatticeGaussianDensity d n y)| < γ :=
      (le_ciSup (ProbabilityTheory.bddAbove_range_abs_lazyLatticeWalk_sub_gaussian d n) y).trans_lt
        ((le_abs_self _).trans_lt hdist)
    have hgauss_le : ProbabilityTheory.lazyLatticeGaussianDensity d n y ≤ γ := by
      rw [ProbabilityTheory.lazyLatticeGaussianDensity_def]
      refine mul_le_of_le_one_right hγ_pos.le (Real.exp_le_one_iff.mpr ?_)
      have : 0 ≤ ((2 * (d : ℝ) + 1) / (4 * (n : ℝ))) * ∑ j : Fin d, (y j : ℝ) ^ 2 := by
        positivity
      linarith
    have h1 : (ProbabilityTheory.lazyLatticePositionMeasure d n).real {y} ≤
        (2 * γ) * (n : ℝ) ^ (-(d : ℝ) / 2) := by
      have hsc : (n : ℝ) ^ ((d : ℝ) / 2) *
          (ProbabilityTheory.lazyLatticePositionMeasure d n).real {y} ≤ 2 * γ := by
        linarith [(abs_lt.mp hsup_lt).2, hgauss_le]
      have := mul_le_mul_of_nonneg_left hsc hrpow_pos.le
      rw [← mul_assoc, hinv_cancel, one_mul] at this; linarith
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hrpow_pos.le)
  · have hrpow_le : (n : ℝ) ^ ((d : ℝ) / 2) ≤ (N₀ : ℝ) ^ ((d : ℝ) / 2) :=
      Real.rpow_le_rpow hn_pos.le (Nat.cast_le.mpr (by omega)) (by positivity)
    have h2 : 1 ≤ (N₀ : ℝ) ^ ((d : ℝ) / 2) * (n : ℝ) ^ (-(d : ℝ) / 2) := by
      have := mul_le_mul_of_nonneg_left hrpow_le hrpow_pos.le; rw [hinv_cancel] at this; linarith
    exact (measureReal_le_one (μ := ProbabilityTheory.lazyLatticePositionMeasure d n)).trans
      (h2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hrpow_pos.le))

end ManyToOne

end Papers.arxiv_2108_04112
