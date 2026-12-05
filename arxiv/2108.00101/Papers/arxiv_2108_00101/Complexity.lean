module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Margaret-Ellen Messinger, Spencer Yarnell,
   "The Pyro game: a slow intelligent fire", arXiv:2108.00101, https://arxiv.org/abs/2108.00101.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.StructuralDecomposition.StringGraph
public import PaperLib.Computability.Complexity.ExactThreeCover.Defs
public import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Papers.arxiv_2108_00101.Defs

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring

/-!
# Complexity of the Pyro Game: Decision Language and X3C Reduction

Formalizes the decision problem `PYRO` on finite simple graphs (`pyroLanguage`,
`bipartitePyroLanguage`), non-vacuity witnesses, and the bipartite graph reduction `x3cToPyro`
from canonical Exact Cover by 3-Sets (`Computability.canonicalExactThreeCoverLanguage`), together
with exact soundness and completeness (`x3cToPyro_mem_iff`, `x3cToPyro_mem_pyro_iff`).
Polynomial-time computability of `x3cToPyro` and $\mathrm{NP}$-hardness of
`bipartitePyroLanguage` and `pyroLanguage` are proved in
`Papers.arxiv_2108_00101.ComplexityNP`.

## Main declarations

- **Instances, encodings, languages & witnesses**: `PyroInstance`, `encodePyroInstance`,
  `pyroLanguage`, `bipartitePyroLanguage`, `yesWitnessBipartitePyro`, `noWitnessBipartitePyro`,
  `exists_mem_and_not_mem_bipartitePyroLanguage`, `exists_mem_and_not_mem_pyroLanguage`.
- **X3C-to-PYRO reduction**: `x3cPairDisjBool`, `x3cDisjPairPred`, `x3cDisjPairs`, `x3cNumVerts`,
  `x3cDirAdjBool`, `x3cAdjBool`, `x3cGraph`, `x3cToPyro`, `x3cToPyro_isBipartite`,
  `x3cToPyro_mem_iff`, `x3cToPyro_mem_pyro_iff`.

## Source correspondence

- `NewFFandPyro.tex` (`arXiv:2108.00101`): decision problem `PYRO` and Theorem
  `\ref{thm:complexity}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2108_00101

open Computability

/-! ### Section 1: Decision Problem PYRO and Non-Vacuity Witnesses -/

/-- Instance `((⟨n, G⟩, r), k)` for the `PYRO` decision problem: a finite simple graph `G` on
`Fin n`, a candidate root index `r : ℕ`, and a target saved-vertex threshold `k : ℕ`. -/
abbrev PyroInstance : Type := (SimpleGraph.FinGraph × ℕ) × ℕ

/-- Canonical bit/unary encoding of a `PyroInstance`, pairing `SimpleGraph.encodeFinGraph` with
unary `unaryUnit` encodings of the root index and saved-vertex threshold. -/
noncomputable def encodePyroInstance (I : PyroInstance) : List ((Bool ⊕ Unit) ⊕ Unit) :=
  encodeProdList (encodeProdList SimpleGraph.encodeFinGraph unaryUnit) unaryUnit I

/-- Definitional unfolding of `encodePyroInstance`. -/
lemma encodePyroInstance_def (I : PyroInstance) :
    encodePyroInstance I =
      encodeProdList (encodeProdList SimpleGraph.encodeFinGraph unaryUnit) unaryUnit I := by rfl

/-- The `PYRO` decision language: rooted finite graphs `(G, r)` with `r < n` and threshold
`k ≥ 1` such that `k ≤ msvPyro G ⟨r, hr⟩`. -/
def pyroLanguage : Set PyroInstance :=
  {I | ∃ hr : I.1.2 < I.1.1.1, 1 ≤ I.2 ∧ I.2 ≤ msvPyro I.1.1.2 ⟨I.1.2, hr⟩}

/-- Definitional unfolding of `pyroLanguage`. -/
lemma pyroLanguage_def :
    pyroLanguage =
      {I : PyroInstance | ∃ hr : I.1.2 < I.1.1.1, 1 ≤ I.2 ∧ I.2 ≤ msvPyro I.1.1.2 ⟨I.1.2, hr⟩} :=
  by rfl

@[simp, grind =] lemma mem_pyroLanguage_iff {I : PyroInstance} :
    I ∈ pyroLanguage ↔
      ∃ hr : I.1.2 < I.1.1.1, 1 ≤ I.2 ∧ I.2 ≤ msvPyro I.1.1.2 ⟨I.1.2, hr⟩ := by rfl

/-- The `PYRO` decision language restricted to bipartite graphs. -/
def bipartitePyroLanguage : Set PyroInstance :=
  {I | I.1.1.2.IsBipartite ∧ I ∈ pyroLanguage}

/-- Definitional unfolding of `bipartitePyroLanguage`. -/
lemma bipartitePyroLanguage_def :
    bipartitePyroLanguage = {I : PyroInstance | I.1.1.2.IsBipartite ∧ I ∈ pyroLanguage} := by rfl

@[simp, grind =] lemma mem_bipartitePyroLanguage_iff {I : PyroInstance} :
    I ∈ bipartitePyroLanguage ↔ I.1.1.2.IsBipartite ∧ I ∈ pyroLanguage := by rfl

/-- Inclusion of `bipartitePyroLanguage` in `pyroLanguage`. -/
lemma bipartitePyroLanguage_subset : bipartitePyroLanguage ⊆ pyroLanguage :=
  fun _ h ↦ h.2

/-- Concrete positive witness in `bipartitePyroLanguage`: `K₂` on `Fin 2` rooted at `0` with
target `k = 1`. -/
def yesWitnessBipartitePyro : PyroInstance := ((⟨2, ⊤⟩, 0), 1)

/-- Concrete negative witness outside `pyroLanguage` (and hence outside `bipartitePyroLanguage`):
the edgeless 1-vertex graph `K₁` rooted at `0` with target `k = 1`. -/
def noWitnessBipartitePyro : PyroInstance := ((⟨1, ⊥⟩, 0), 1)

private lemma top_fin2_isBipartite : (⊤ : SimpleGraph (Fin 2)).IsBipartite :=
  ⟨SimpleGraph.Coloring.mk id fun h ↦ h⟩

/-- `yesWitnessBipartitePyro` belongs to `bipartitePyroLanguage`. -/
theorem yesWitnessBipartitePyro_mem : yesWitnessBipartitePyro ∈ bipartitePyroLanguage := by
  change (⊤ : SimpleGraph (Fin 2)).IsBipartite ∧
    ∃ hr : 0 < 2, 1 ≤ 1 ∧ 1 ≤ msvPyro (⊤ : SimpleGraph (Fin 2)) ⟨0, hr⟩
  refine ⟨top_fin2_isBipartite, Nat.zero_lt_two, le_rfl, le_msvPyro_iff.mpr ?_⟩
  classical
  let σ : PyroFFStrategy (⊤ : SimpleGraph (Fin 2)) 1 :=
    { protect := fun s ↦ if (1 : Fin 2) ∈ s.burned then ∅ else {1}
      card_le := fun s ↦ by split_ifs <;> simp
      unburned := fun s v hv ↦ by
        split_ifs at hv with hb
        · simp at hv
        · simp only [Finset.mem_singleton] at hv; subst hv; exact hb }
  refine ⟨σ, fun τ ↦ ?_⟩
  have h1 : (1 : Fin 2) ∈
      (playPyro (⊤ : SimpleGraph (Fin 2)) 1 ⟨0, Nat.zero_lt_two⟩ σ τ 1).prot := by
    rw [playPyro_succ, stepPyro_prot]
    right
    simp [σ]
  have hs := prot_subset_pyroSavedVertices (⊤ : SimpleGraph (Fin 2)) 1 ⟨0, Nat.zero_lt_two⟩ σ τ 1 h1
  simpa using Set.ncard_le_ncard (Set.singleton_subset_iff.mpr hs) (Set.toFinite _)

/-- `noWitnessBipartitePyro` does not belong to `pyroLanguage`. -/
theorem noWitnessBipartitePyro_not_mem_pyro : noWitnessBipartitePyro ∉ pyroLanguage := by
  change ¬ ∃ hr : 0 < 1, 1 ≤ 1 ∧ 1 ≤ msvPyro (⊥ : SimpleGraph (Fin 1)) ⟨0, hr⟩
  rintro ⟨hr, _, hmsv⟩
  obtain ⟨σ, hσ⟩ := le_msvPyro_iff.mp hmsv
  let τ₀ : PyroAdvStrategy (⊥ : SimpleGraph (Fin 1)) :=
    { igniteFrom := fun _ _ h ↦ Classical.choose (canSpread_iff.mp h)
      mem_burned := fun _ _ h ↦ (Classical.choose_spec (canSpread_iff.mp h)).1
      has_unprotected_nbr := fun _ _ h ↦ (Classical.choose_spec (canSpread_iff.mp h)).2 }
  have h1 := hσ τ₀
  have hemp : pyroSavedVertices (⊥ : SimpleGraph (Fin 1)) 1 ⟨0, hr⟩ σ τ₀ = ∅ := by
    ext v; have hv0 : v = ⟨0, hr⟩ := Subsingleton.elim v ⟨0, hr⟩; subst hv0
    simp only [mem_pyroSavedVertices_iff, Set.mem_empty_iff_false, iff_false, not_forall, not_not]
    exact ⟨0, mem_playPyro_burned_self _ 1 ⟨0, hr⟩ σ τ₀ 0⟩
  rw [hemp, Set.ncard_empty] at h1; omega

/-- `noWitnessBipartitePyro` is bipartite yet lies outside `bipartitePyroLanguage`. -/
theorem noWitnessBipartitePyro_not_mem : noWitnessBipartitePyro ∉ bipartitePyroLanguage :=
  fun h ↦ noWitnessBipartitePyro_not_mem_pyro (bipartitePyroLanguage_subset h)

/-- Non-vacuity: `bipartitePyroLanguage` contains both yes- and no-instances. -/
theorem exists_mem_and_not_mem_bipartitePyroLanguage :
    ∃ I₁ I₂ : PyroInstance, I₁ ∈ bipartitePyroLanguage ∧ I₂ ∉ bipartitePyroLanguage :=
  ⟨yesWitnessBipartitePyro, noWitnessBipartitePyro, yesWitnessBipartitePyro_mem,
    noWitnessBipartitePyro_not_mem⟩

/-- Non-vacuity: `pyroLanguage` contains both yes- and no-instances. -/
theorem exists_mem_and_not_mem_pyroLanguage :
    ∃ I₁ I₂ : PyroInstance, I₁ ∈ pyroLanguage ∧ I₂ ∉ pyroLanguage :=
  ⟨yesWitnessBipartitePyro, noWitnessBipartitePyro,
    bipartitePyroLanguage_subset yesWitnessBipartitePyro_mem, noWitnessBipartitePyro_not_mem_pyro⟩

/-! ### Section 2: Bipartite Graph Construction `x3cToPyro` -/

/-- Boolean test checking whether the `a`-th and `b`-th triples of an X3C instance `I` have
disjoint coordinate sets. -/
def x3cPairDisjBool (I : ExactThreeCoverInstance) (a b : ℕ) : Bool :=
  decide (tripleA1 I a ≠ tripleA1 I b ∧ tripleA1 I a ≠ tripleA2 I b ∧
    tripleA1 I a ≠ tripleA3 I b ∧ tripleA2 I a ≠ tripleA1 I b ∧
    tripleA2 I a ≠ tripleA2 I b ∧ tripleA2 I a ≠ tripleA3 I b ∧
    tripleA3 I a ≠ tripleA1 I b ∧ tripleA3 I a ≠ tripleA2 I b ∧
    tripleA3 I a ≠ tripleA3 I b)

/-- Definitional unfolding of `x3cPairDisjBool`. -/
lemma x3cPairDisjBool_def (I : ExactThreeCoverInstance) (a b : ℕ) :
    x3cPairDisjBool I a b =
      decide (tripleA1 I a ≠ tripleA1 I b ∧ tripleA1 I a ≠ tripleA2 I b ∧
        tripleA1 I a ≠ tripleA3 I b ∧ tripleA2 I a ≠ tripleA1 I b ∧
        tripleA2 I a ≠ tripleA2 I b ∧ tripleA2 I a ≠ tripleA3 I b ∧
        tripleA3 I a ≠ tripleA1 I b ∧ tripleA3 I a ≠ tripleA2 I b ∧
        tripleA3 I a ≠ tripleA3 I b) := by rfl

/-- Boolean predicate on flattened pair indices `p = a * m + b` testing `a < b` and disjointness
of triples `a` and `b`. -/
def x3cDisjPairPred (I : ExactThreeCoverInstance) (p : ℕ) : Bool :=
  let m := I.triples.length
  decide (p / m < p % m) && x3cPairDisjBool I (p / m) (p % m)

/-- Definitional unfolding of `x3cDisjPairPred`. -/
lemma x3cDisjPairPred_def (I : ExactThreeCoverInstance) (p : ℕ) :
    x3cDisjPairPred I p =
      (decide (p / I.triples.length < p % I.triples.length) &&
        x3cPairDisjBool I (p / I.triples.length) (p % I.triples.length)) := by rfl

/-- Ordered list of flattened indices `a * m + b` (`a < b`) of disjoint triple pairs in `I`. -/
def x3cDisjPairs (I : ExactThreeCoverInstance) : List ℕ :=
  (List.range (I.triples.length * I.triples.length)).filter (x3cDisjPairPred I)

/-- Definitional unfolding of `x3cDisjPairs`. -/
lemma x3cDisjPairs_def (I : ExactThreeCoverInstance) :
    x3cDisjPairs I =
      (List.range (I.triples.length * I.triples.length)).filter (x3cDisjPairPred I) := by rfl

private lemma x3cDisjPairs_nodup (I : ExactThreeCoverInstance) : (x3cDisjPairs I).Nodup :=
  List.nodup_range.filter _

/-- Number of vertices in the bipartite `PYRO` reduction graph associated with `I`. -/
def x3cNumVerts (I : ExactThreeCoverInstance) : ℕ :=
  1 + (I.numElts / 3) * I.triples.length + (x3cDisjPairs I).length * (9 * (I.numElts / 3) ^ 4)

/-- Definitional unfolding of `x3cNumVerts`. -/
lemma x3cNumVerts_def (I : ExactThreeCoverInstance) :
    x3cNumVerts I =
      1 + (I.numElts / 3) * I.triples.length +
        (x3cDisjPairs I).length * (9 * (I.numElts / 3) ^ 4) := by rfl

/-- Directed adjacency test from level `t` to level `t + 1` in `x3cGraph I`. -/
def x3cDirAdjBool (I : ExactThreeCoverInstance) (u v : ℕ) : Bool :=
  let q := I.numElts / 3
  let m := I.triples.length
  let base := 1 + q * m
  let block := 9 * q ^ 4
  if u = 0 then
    decide (1 ≤ v ∧ v < 1 + m)
  else if u < base then
    decide (1 ≤ v ∧ v < base ∧ (u - 1) / m + 1 = (v - 1) / m) ||
    (decide (1 + (q - 1) * m ≤ u ∧ base ≤ v) &&
      match (x3cDisjPairs I)[(v - base) / block]? with
      | none => false
      | some p => decide (u - (1 + (q - 1) * m) = p / m ∨ u - (1 + (q - 1) * m) = p % m))
  else
    false

/-- Definitional unfolding of `x3cDirAdjBool`. -/
lemma x3cDirAdjBool_def (I : ExactThreeCoverInstance) (u v : ℕ) :
    x3cDirAdjBool I u v =
      (let q := I.numElts / 3
       let m := I.triples.length
       let base := 1 + q * m
       let block := 9 * q ^ 4
       if u = 0 then
         decide (1 ≤ v ∧ v < 1 + m)
       else if u < base then
         decide (1 ≤ v ∧ v < base ∧ (u - 1) / m + 1 = (v - 1) / m) ||
         (decide (1 + (q - 1) * m ≤ u ∧ base ≤ v) &&
           match (x3cDisjPairs I)[(v - base) / block]? with
           | none => false
           | some p =>
               decide (u - (1 + (q - 1) * m) = p / m ∨ u - (1 + (q - 1) * m) = p % m))
       else
         false) := by rfl

/-- Symmetric Boolean adjacency predicate of `x3cGraph I`. -/
def x3cAdjBool (I : ExactThreeCoverInstance) (u v : ℕ) : Bool :=
  x3cDirAdjBool I u v || x3cDirAdjBool I v u

/-- Definitional unfolding of `x3cAdjBool`. -/
lemma x3cAdjBool_def (I : ExactThreeCoverInstance) (u v : ℕ) :
    x3cAdjBool I u v = (x3cDirAdjBool I u v || x3cDirAdjBool I v u) := by rfl

private def x3cLevel (q m base u : ℕ) : ℕ :=
  if u = 0 then 0
  else if u < base then (u - 1) / m + 1
  else q + 1

private lemma q_pred_mul_add {q m : ℕ} (hq : 1 ≤ q) : (q - 1) * m + m = q * m := by
  rw [← Nat.succ_mul]
  congr 1
  omega

private lemma x3cLevel_cVert {q m : ℕ} (hq : 1 ≤ q) (hm : q ≤ m) {j : ℕ} (hj : j < m) :
    x3cLevel q m (1 + q * m) (1 + (q - 1) * m + j) = q := by
  have hqm := q_pred_mul_add (m := m) hq
  have hb : 1 + (q - 1) * m + j < 1 + q * m := by omega
  have hdiv : (1 + (q - 1) * m + j - 1) / m = q - 1 := by
    rw [show 1 + (q - 1) * m + j - 1 = m * (q - 1) + j by rw [Nat.mul_comm]; omega,
      Nat.mul_add_div (hq.trans hm), Nat.div_eq_of_lt hj, Nat.add_zero]
  simp [x3cLevel, hb, hdiv]; omega

private lemma x3cDirAdjBool_level {I : ExactThreeCoverInstance} (hq : 1 ≤ I.numElts / 3)
    (hm : I.numElts / 3 ≤ I.triples.length) {u v : ℕ} (h : x3cDirAdjBool I u v = true) :
    x3cLevel (I.numElts / 3) I.triples.length (1 + (I.numElts / 3) * I.triples.length) u + 1 =
      x3cLevel (I.numElts / 3) I.triples.length (1 + (I.numElts / 3) * I.triples.length) v := by
  dsimp only [x3cDirAdjBool] at h
  set q := I.numElts / 3
  set m := I.triples.length
  set base := 1 + q * m
  have hm1 : 1 ≤ m := hq.trans hm
  split_ifs at h with hu0 hub
  · subst hu0
    simp only [decide_eq_true_eq] at h
    have hv_base : v < base := by
      have : m ≤ q * m := Nat.le_mul_of_pos_left m hq
      omega
    have hdiv : (v - 1) / m = 0 := Nat.div_eq_of_lt (by omega)
    simp [x3cLevel, hv_base, hdiv]; omega
  · simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨hv1, hvbase, hstep⟩ | ⟨⟨hu_low, hv_ge⟩, _⟩
    · have hv0 : v ≠ 0 := by omega
      simp [x3cLevel, hu0, hv0, hub, hvbase, hstep]
    · have hvb : ¬ v < base := by omega
      have hqm := q_pred_mul_add (m := m) hq
      have hdiv_u : (u - 1) / m = q - 1 := by
        have h1 : (q - 1) * m ≤ u - 1 := by omega
        have h2 : u - 1 < (q - 1) * m + m := by omega
        rw [show u - 1 = m * (q - 1) + (u - 1 - (q - 1) * m) by rw [Nat.mul_comm]; omega,
          Nat.mul_add_div hm1, Nat.div_eq_of_lt (by omega), Nat.add_zero]
      have hv0 : v ≠ 0 := by omega
      simp only [x3cLevel, hu0, ↓reduceIte, hub, hv0, hvb, hdiv_u]
      omega

private lemma x3cAdjBool_ne {I : ExactThreeCoverInstance} (hq : 1 ≤ I.numElts / 3)
    (hm : I.numElts / 3 ≤ I.triples.length) {u v : ℕ} (h : x3cAdjBool I u v = true) :
    u ≠ v := by
  intro heq
  subst heq
  simp only [x3cAdjBool, Bool.or_eq_true, or_self] at h
  have := x3cDirAdjBool_level hq hm h
  omega

/-- Bipartite graph `G` constructed from a canonical X3C instance `I` (with `q ≥ 1` and
`m ≥ q`). -/
def x3cGraph (I : ExactThreeCoverInstance) : SimpleGraph (Fin (x3cNumVerts I)) where
  Adj u v :=
    if 1 ≤ I.numElts / 3 ∧ I.numElts / 3 ≤ I.triples.length then
      x3cAdjBool I u.1 v.1 = true
    else
      False
  symm := ⟨fun u v h ↦ by
    split_ifs at h ⊢
    simp only [x3cAdjBool, Bool.or_eq_true] at h ⊢; exact h.symm⟩
  loopless := ⟨fun u h ↦ by
    split_ifs at h with hcond
    exact x3cAdjBool_ne hcond.1 hcond.2 h rfl⟩

/-- Adjacency characterization of `x3cGraph I` in the non-degenerate regime `1 ≤ q ≤ m`. -/
lemma x3cGraph_adj_iff {I : ExactThreeCoverInstance} (hq : 1 ≤ I.numElts / 3)
    (hm : I.numElts / 3 ≤ I.triples.length) {u v : Fin (x3cNumVerts I)} :
    (x3cGraph I).Adj u v ↔ x3cAdjBool I u.1 v.1 = true := by
  change (if 1 ≤ I.numElts / 3 ∧ I.numElts / 3 ≤ I.triples.length then
    x3cAdjBool I u.1 v.1 = true else False) ↔ _
  simp [hq, hm]

/-- Polynomial-time many-one reduction from `canonicalExactThreeCoverLanguage` to
`bipartitePyroLanguage` (and `pyroLanguage`). -/
def x3cToPyro (I : ExactThreeCoverInstance) : PyroInstance :=
  if ¬ I.IsCanonical then ((⟨1, ⊥⟩, 0), 1)
  else if I.numElts = 0 then ((⟨2, ⊤⟩, 0), 1)
  else if I.triples.length < I.numElts / 3 then ((⟨1, ⊥⟩, 0), 1)
  else
    let q := I.numElts / 3
    ((⟨x3cNumVerts I, x3cGraph I⟩, 0), q + Nat.choose q 2 * (9 * q ^ 4))

/-- Definitional unfolding of `x3cToPyro`. -/
lemma x3cToPyro_def (I : ExactThreeCoverInstance) :
    x3cToPyro I =
      (if ¬ I.IsCanonical then ((⟨1, ⊥⟩, 0), 1)
       else if I.numElts = 0 then ((⟨2, ⊤⟩, 0), 1)
       else if I.triples.length < I.numElts / 3 then ((⟨1, ⊥⟩, 0), 1)
       else
         let q := I.numElts / 3
         ((⟨x3cNumVerts I, x3cGraph I⟩, 0), q + Nat.choose q 2 * (9 * q ^ 4))) := by rfl

/-- The graph `(x3cToPyro I).1.1.2` is bipartite for every X3C instance `I`. -/
theorem x3cToPyro_isBipartite (I : ExactThreeCoverInstance) :
    (x3cToPyro I).1.1.2.IsBipartite := by
  by_cases hcan : I.IsCanonical
  · by_cases hn0 : I.numElts = 0
    · have heq : x3cToPyro I = ((⟨2, ⊤⟩, 0), 1) := by
        simp only [x3cToPyro_def, hcan, not_true_eq_false, ↓reduceIte, hn0]
      rw [heq]; exact top_fin2_isBipartite
    · by_cases hm : I.triples.length < I.numElts / 3
      · have heq : x3cToPyro I = ((⟨1, ⊥⟩, 0), 1) := by
          simp only [x3cToPyro_def, hcan, not_true_eq_false, ↓reduceIte, hn0, hm]
        rw [heq]; exact ⟨SimpleGraph.Coloring.mk (fun _ ↦ 0) (fun h ↦ h.elim)⟩
      · have heq : x3cToPyro I = ((⟨x3cNumVerts I, x3cGraph I⟩, 0),
            I.numElts / 3 + Nat.choose (I.numElts / 3) 2 * (9 * (I.numElts / 3) ^ 4)) := by
          simp only [x3cToPyro_def, hcan, not_true_eq_false, ↓reduceIte, hn0, hm]
        rw [heq]
        have hq : 1 ≤ I.numElts / 3 := by have hdvd : 3 ∣ I.numElts := hcan.1.1; omega
        have hmq : I.numElts / 3 ≤ I.triples.length := Nat.le_of_not_lt hm
        let q := I.numElts / 3
        let m := I.triples.length
        let base := 1 + q * m
        refine ⟨SimpleGraph.Coloring.mk
          (fun v : Fin (x3cNumVerts I) ↦ ⟨x3cLevel q m base v.1 % 2, Nat.mod_lt _ Nat.zero_lt_two⟩)
          fun {u v} hadj ↦ ?_⟩
        rw [x3cGraph_adj_iff hq hmq] at hadj
        simp only [x3cAdjBool, Bool.or_eq_true] at hadj
        have hne : x3cLevel q m base u.1 % 2 ≠ x3cLevel q m base v.1 % 2 := by
          dsimp only [q, m, base]
          rcases hadj with h | h <;> have hl := x3cDirAdjBool_level hq hmq h <;> omega
        intro heq_c
        exact hne (congrArg Fin.val heq_c)
  · have heq : x3cToPyro I = ((⟨1, ⊥⟩, 0), 1) := by
      simp only [x3cToPyro_def, hcan, not_false_eq_true, ↓reduceIte]
    rw [heq]; exact ⟨SimpleGraph.Coloring.mk (fun _ ↦ 0) (fun h ↦ h.elim)⟩

/-! ### Section 3: Exact Correctness of the X3C-to-PYRO Reduction -/

private lemma x3cPairDisjBool_iff {I : ExactThreeCoverInstance} (hI : I.IsWellFormed)
    {a b : ℕ} (ha : a < I.triples.length) (hb : b < I.triples.length) :
    x3cPairDisjBool I a b = true ↔
      Disjoint ((I.triples[a]'ha).toFinset I.numElts)
        ((I.triples[b]'hb).toFinset I.numElts) := by
  have hwa := hI.2 (I.triples[a]'ha) (List.getElem_mem ha)
  have hwb := hI.2 (I.triples[b]'hb) (List.getElem_mem hb)
  simp only [x3cPairDisjBool, tripleA1_of_lt ha, tripleA2_of_lt ha, tripleA3_of_lt ha,
    tripleA1_of_lt hb, tripleA2_of_lt hb, tripleA3_of_lt hb, decide_eq_true_eq,
    Finset.disjoint_left, ExactThreeCoverTriple.mem_toFinset_iff]
  constructor
  · rintro ⟨h11, h12, h13, h21, h22, h23, h31, h32, h33⟩ x hxa hxb
    rcases hxa with hxa | hxa | hxa <;> rcases hxb with hxb | hxb | hxb <;> omega
  · intro hdisj
    have hne (k₁ k₂ : ℕ) (hk₁ : k₁ < I.numElts)
        (h1 : k₁ = (I.triples[a]'ha).a₁ ∨ k₁ = (I.triples[a]'ha).a₂ ∨ k₁ = (I.triples[a]'ha).a₃)
        (h2 : k₂ = (I.triples[b]'hb).a₁ ∨ k₂ = (I.triples[b]'hb).a₂ ∨ k₂ = (I.triples[b]'hb).a₃) :
        k₁ ≠ k₂ := fun heq ↦ hdisj (a := ⟨k₁, hk₁⟩) h1 (heq ▸ h2)
    exact ⟨hne _ _ hwa.a₁_lt (Or.inl rfl) (Or.inl rfl),
      hne _ _ hwa.a₁_lt (Or.inl rfl) (Or.inr (Or.inl rfl)),
      hne _ _ hwa.a₁_lt (Or.inl rfl) (Or.inr (Or.inr rfl)),
      hne _ _ hwa.a₂_lt (Or.inr (Or.inl rfl)) (Or.inl rfl),
      hne _ _ hwa.a₂_lt (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl)),
      hne _ _ hwa.a₂_lt (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)),
      hne _ _ hwa.a₃_lt (Or.inr (Or.inr rfl)) (Or.inl rfl),
      hne _ _ hwa.a₃_lt (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl)),
      hne _ _ hwa.a₃_lt (Or.inr (Or.inr rfl)) (Or.inr (Or.inr rfl))⟩

private lemma mem_x3cDisjPairs_iff {I : ExactThreeCoverInstance} (hI : I.IsWellFormed)
    {a b : ℕ} (ha : a < I.triples.length) (hb : b < I.triples.length) :
    a * I.triples.length + b ∈ x3cDisjPairs I ↔
      a < b ∧ Disjoint ((I.triples[a]'ha).toFinset I.numElts)
        ((I.triples[b]'hb).toFinset I.numElts) := by
  set m := I.triples.length
  have hm0 : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le a) ha
  have hlt : a * m + b < m * m := by nlinarith
  have hdiv : (a * m + b) / m = a := by
    rw [Nat.mul_comm a m, Nat.mul_add_div hm0, Nat.div_eq_of_lt hb, Nat.add_zero]
  have hmod : (a * m + b) % m = b := by
    rw [Nat.mul_comm a m, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]
  simp only [x3cDisjPairs, List.mem_filter, List.mem_range, x3cDisjPairPred,
    Bool.and_eq_true, decide_eq_true_eq]
  change (a * m + b < m * m ∧ (a * m + b) / m < (a * m + b) % m ∧
      x3cPairDisjBool I ((a * m + b) / m) ((a * m + b) % m) = true) ↔ _
  rw [hdiv, hmod, x3cPairDisjBool_iff hI ha hb]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hlt, h⟩⟩

private lemma x3cDisjPairs_elem_spec {I : ExactThreeCoverInstance} (hI : I.IsWellFormed)
    {idx : ℕ} (hidx : idx < (x3cDisjPairs I).length) :
    let p := (x3cDisjPairs I)[idx]'hidx
    let m := I.triples.length
    ∃ (ha : p / m < m) (hb : p % m < m),
      p / m < p % m ∧
      Disjoint ((I.triples[p / m]'ha).toFinset I.numElts)
        ((I.triples[p % m]'hb).toFinset I.numElts) := by
  set p := (x3cDisjPairs I)[idx]'hidx
  set m := I.triples.length
  have hmem := List.getElem_mem hidx
  simp only [x3cDisjPairs, List.mem_filter, List.mem_range, x3cDisjPairPred, Bool.and_eq_true,
    decide_eq_true_eq] at hmem
  change p < m * m ∧ p / m < p % m ∧ x3cPairDisjBool I (p / m) (p % m) = true at hmem
  have hm0 : 0 < m := by
    by_contra hm_le
    have hm_eq : m = 0 := by omega
    simp [hm_eq] at hmem
  have hp_lt : p < m * m := hmem.1
  have ha : p / m < m := Nat.div_lt_of_lt_mul hp_lt
  have hb : p % m < m := Nat.mod_lt p hm0
  exact ⟨ha, hb, hmem.2.1, (x3cPairDisjBool_iff hI ha hb).mp hmem.2.2⟩

private lemma x3cDisjPairs_pair_inj {I : ExactThreeCoverInstance} (hI : I.IsWellFormed)
    {i₁ i₂ : Fin (x3cDisjPairs I).length}
    (heq : ({⟨((x3cDisjPairs I)[i₁.1]'i₁.2) / I.triples.length,
        (x3cDisjPairs_elem_spec hI i₁.2).1⟩,
      ⟨((x3cDisjPairs I)[i₁.1]'i₁.2) % I.triples.length,
        (x3cDisjPairs_elem_spec hI i₁.2).2.1⟩} : Finset (Fin I.triples.length)) =
      {⟨((x3cDisjPairs I)[i₂.1]'i₂.2) / I.triples.length,
        (x3cDisjPairs_elem_spec hI i₂.2).1⟩,
      ⟨((x3cDisjPairs I)[i₂.1]'i₂.2) % I.triples.length,
        (x3cDisjPairs_elem_spec hI i₂.2).2.1⟩}) : i₁ = i₂ := by
  have h1 := x3cDisjPairs_elem_spec hI i₁.2
  have h2 := x3cDisjPairs_elem_spec hI i₂.2
  set p₁ := (x3cDisjPairs I)[i₁.1]'i₁.2
  set p₂ := (x3cDisjPairs I)[i₂.1]'i₂.2
  set m := I.triples.length
  have ha1 : (⟨p₁ / m, h1.1⟩ : Fin m) ∈ ({⟨p₂ / m, h2.1⟩, ⟨p₂ % m, h2.2.1⟩} : Finset (Fin m)) :=
    heq ▸ Finset.mem_insert_self _ _
  have hb1 : (⟨p₁ % m, h1.2.1⟩ : Fin m) ∈ ({⟨p₂ / m, h2.1⟩, ⟨p₂ % m, h2.2.1⟩} : Finset (Fin m)) :=
    heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at ha1 hb1
  have hlt1 : p₁ / m < p₁ % m := h1.2.2.1
  have hlt2 : p₂ / m < p₂ % m := h2.2.2.1
  have hdiv_eq : p₁ / m = p₂ / m := by omega
  have hmod_eq : p₁ % m = p₂ % m := by omega
  have hp_eq : p₁ = p₂ := by
    calc p₁ = m * (p₁ / m) + p₁ % m := (Nat.div_add_mod p₁ m).symm
      _ = m * (p₂ / m) + p₂ % m := by rw [hdiv_eq, hmod_eq]
      _ = p₂ := Nat.div_add_mod p₂ m
  exact Fin.ext ((List.Nodup.getElem_inj_iff (x3cDisjPairs_nodup I)).mp hp_eq)

private lemma x3cLevel_le_of_walk {I : ExactThreeCoverInstance} (hq : 1 ≤ I.numElts / 3)
    (hm : I.numElts / 3 ≤ I.triples.length) {u v : Fin (x3cNumVerts I)}
    (w : (x3cGraph I).Walk u v) :
    x3cLevel (I.numElts / 3) I.triples.length (1 + (I.numElts / 3) * I.triples.length) v.1 ≤
      x3cLevel (I.numElts / 3) I.triples.length (1 + (I.numElts / 3) * I.triples.length) u.1 +
        w.length := by
  induction w with
  | nil => rfl
  | @cons a b c hadj _ ih =>
    rw [x3cGraph_adj_iff hq hm] at hadj
    simp only [x3cAdjBool, Bool.or_eq_true] at hadj
    have hstep :
        x3cLevel (I.numElts / 3) I.triples.length (1 + (I.numElts / 3) * I.triples.length) b.1 ≤
        x3cLevel (I.numElts / 3) I.triples.length
          (1 + (I.numElts / 3) * I.triples.length) a.1 + 1 := by
      rcases hadj with h | h <;> [have := x3cDirAdjBool_level hq hm h;
        have := x3cDirAdjBool_level hq hm h] <;> omega
    simp only [SimpleGraph.Walk.length_cons]
    omega

private lemma x3cLevel_le_q_plus_one {I : ExactThreeCoverInstance} (hq : 1 ≤ I.numElts / 3)
    (u : Fin (x3cNumVerts I)) :
    x3cLevel (I.numElts / 3) I.triples.length (1 + (I.numElts / 3) * I.triples.length) u.1 ≤
      I.numElts / 3 + 1 := by
  dsimp only [x3cLevel]
  split_ifs with h0 hb
  · omega
  · have : (u.1 - 1) / I.triples.length < I.numElts / 3 :=
      Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
    omega
  · rfl

private lemma x3cLevel_eq_q_iff {I : ExactThreeCoverInstance} (hq : 1 ≤ I.numElts / 3)
    (u : Fin (x3cNumVerts I)) :
    x3cLevel (I.numElts / 3) I.triples.length (1 + (I.numElts / 3) * I.triples.length) u.1 =
      I.numElts / 3 →
      1 + (I.numElts / 3 - 1) * I.triples.length ≤ u.1 ∧
        u.1 < 1 + (I.numElts / 3) * I.triples.length := by
  intro hu
  have hqm := q_pred_mul_add (m := I.triples.length) hq
  dsimp only [x3cLevel] at hu
  split_ifs at hu with h0 hb
  · omega
  · have hdiv : (u.1 - 1) / I.triples.length = I.numElts / 3 - 1 := by omega
    have hge := Nat.div_mul_le_self (u.1 - 1) I.triples.length
    rw [hdiv] at hge
    omega
  · omega

private lemma x3cGraph_p_nbr_only {I : ExactThreeCoverInstance} (hq : 1 ≤ I.numElts / 3)
    (hm : I.numElts / 3 ≤ I.triples.length) {w u : Fin (x3cNumVerts I)}
    (hw : 1 + (I.numElts / 3) * I.triples.length ≤ w.1) (hadj : (x3cGraph I).Adj u w) :
    let q := I.numElts / 3
    let m := I.triples.length
    let base := 1 + q * m
    let block := 9 * q ^ 4
    let idx := (w.1 - base) / block
    ∃ hidx : idx < (x3cDisjPairs I).length,
      let p := (x3cDisjPairs I)[idx]'hidx
      1 + (q - 1) * m ≤ u.1 ∧ u.1 < base ∧
        (u.1 - (1 + (q - 1) * m) = p / m ∨ u.1 - (1 + (q - 1) * m) = p % m) := by
  set q := I.numElts / 3 with hq_def
  set m := I.triples.length with hm_def
  set base := 1 + q * m with hbase_def
  set block := 9 * q ^ 4 with hblock_def
  have hB : 0 < block := by have : 1 ≤ q ^ 4 := Nat.one_le_pow 4 q hq; omega
  have hlt_num : w.1 < base + (x3cDisjPairs I).length * block := by
    simpa [x3cNumVerts, q, m, base, block] using w.2
  have hidx : (w.1 - base) / block < (x3cDisjPairs I).length :=
    Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
  rw [x3cGraph_adj_iff hq hm] at hadj
  simp only [x3cAdjBool, Bool.or_eq_true] at hadj
  have hdir : x3cDirAdjBool I u.1 w.1 = true := by
    rcases hadj with h | h
    · exact h
    · exfalso
      have hl := x3cDirAdjBool_level hq hm h
      have hwl : x3cLevel q m base w.1 = q + 1 := by
        simp [x3cLevel, show w.1 ≠ 0 by omega, show ¬ w.1 < base by omega]
      have hul := x3cLevel_le_q_plus_one hq u
      change x3cLevel q m base w.1 + 1 = x3cLevel q m base u.1 at hl
      change x3cLevel q m base u.1 ≤ q + 1 at hul
      omega
  dsimp only [x3cDirAdjBool] at hdir
  change (if u.1 = 0 then decide (1 ≤ w.1 ∧ w.1 < 1 + m)
    else if u.1 < base then
      decide (1 ≤ w.1 ∧ w.1 < base ∧ (u.1 - 1) / m + 1 = (w.1 - 1) / m) ||
      (decide (1 + (q - 1) * m ≤ u.1 ∧ base ≤ w.1) &&
        match (x3cDisjPairs I)[(w.1 - base) / block]? with
        | none => false
        | some p =>
            decide (u.1 - (1 + (q - 1) * m) = p / m ∨ u.1 - (1 + (q - 1) * m) = p % m))
    else false) = true at hdir
  split_ifs at hdir with hu0 hub
  · simp only [decide_eq_true_eq] at hdir
    have : m ≤ q * m := Nat.le_mul_of_pos_left m hq
    omega
  · simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hdir
    rcases hdir with ⟨_, hwlt, _⟩ | ⟨⟨hu_low, _⟩, hp⟩
    · omega
    · refine ⟨hidx, hu_low, hub, ?_⟩
      rw [List.getElem?_eq_getElem hidx] at hp
      simpa using hp

private lemma x3cGraph_p_adj_c {I : ExactThreeCoverInstance} (hq : 1 ≤ I.numElts / 3)
    (hm : I.numElts / 3 ≤ I.triples.length) {idx t : ℕ}
    (hidx : idx < (x3cDisjPairs I).length) (ht : t < 9 * (I.numElts / 3) ^ 4)
    {j : ℕ} (hj : j < I.triples.length)
    (hmem : j = ((x3cDisjPairs I)[idx]'hidx) / I.triples.length ∨
      j = ((x3cDisjPairs I)[idx]'hidx) % I.triples.length) :
    let q := I.numElts / 3
    let m := I.triples.length
    let base := 1 + q * m
    let block := 9 * q ^ 4
    have hu : 1 + (q - 1) * m + j < x3cNumVerts I := by
      have := q_pred_mul_add (m := m) hq
      dsimp only [q, m] at *; rw [x3cNumVerts_def]; omega
    have hw : base + idx * block + t < x3cNumVerts I := by
      have hmul : idx * block + t < (x3cDisjPairs I).length * block := by
        calc idx * block + t < idx * block + block := Nat.add_lt_add_left ht _
          _ = (idx + 1) * block := by rw [Nat.succ_mul]
          _ ≤ (x3cDisjPairs I).length * block := Nat.mul_le_mul_right block hidx
      dsimp only [q, m, base, block] at *; rw [x3cNumVerts_def]; omega
    (x3cGraph I).Adj ⟨1 + (q - 1) * m + j, hu⟩ ⟨base + idx * block + t, hw⟩ := by
  set q := I.numElts / 3; set m := I.triples.length; set base := 1 + q * m; set block := 9 * q ^ 4
  intro hu hw
  rw [x3cGraph_adj_iff hq hm]; simp only [x3cAdjBool, Bool.or_eq_true]; left
  have hqm := q_pred_mul_add (m := m) hq
  have hu0 : 1 + (q - 1) * m + j ≠ 0 := by omega
  have hub : 1 + (q - 1) * m + j < base := by omega
  have hB : 0 < block := by have : 1 ≤ q ^ 4 := Nat.one_le_pow 4 q hq; omega
  have hdiv : (base + idx * block + t - base) / block = idx := by
    rw [show base + idx * block + t - base = block * idx + t by rw [Nat.mul_comm]; omega,
      Nat.mul_add_div hB, Nat.div_eq_of_lt ht, Nat.add_zero]
  dsimp only [x3cDirAdjBool]
  change (if 1 + (q - 1) * m + j = 0 then _ else if 1 + (q - 1) * m + j < base then _ ||
    (decide (1 + (q - 1) * m ≤ 1 + (q - 1) * m + j ∧ base ≤ base + idx * block + t) &&
      match (x3cDisjPairs I)[(base + idx * block + t - base) / block]? with
      | none => false
      | some p => decide (1 + (q - 1) * m + j - (1 + (q - 1) * m) = p / m ∨
          1 + (q - 1) * m + j - (1 + (q - 1) * m) = p % m)) else false) = true
  simp only [hu0, ↓reduceIte, hub, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  right; refine ⟨⟨by omega, by omega⟩, ?_⟩
  rw [hdiv, List.getElem?_eq_getElem hidx]; simp only [decide_eq_true_eq]; omega

private lemma x3cGraph_c_lt_numVerts {I : ExactThreeCoverInstance} (hq : 1 ≤ I.numElts / 3)
    {j : ℕ} (hj : j < I.triples.length) :
    1 + (I.numElts / 3 - 1) * I.triples.length + j < x3cNumVerts I := by
  have := q_pred_mul_add (m := I.triples.length) hq
  dsimp only [x3cNumVerts]; omega

private def pVertsOfIdx (I : ExactThreeCoverInstance) (idx : ℕ) :
    Finset (Fin (x3cNumVerts I)) :=
  let q := I.numElts / 3
  let base := 1 + q * I.triples.length
  let block := 9 * q ^ 4
  Finset.univ.filter fun w : Fin (x3cNumVerts I) ↦
    base ≤ w.1 ∧ (w.1 - base) / block = idx

private lemma pVertsOfIdx_card_le (I : ExactThreeCoverInstance) (hq : 1 ≤ I.numElts / 3)
    (idx : ℕ) : (pVertsOfIdx I idx).card ≤ 9 * (I.numElts / 3) ^ 4 := by
  set q := I.numElts / 3 with hq_def
  set base := 1 + q * I.triples.length with hbase_def
  set block := 9 * q ^ 4 with hblock_def
  have hB : 0 < block := by have : 1 ≤ q ^ 4 := Nat.one_le_pow 4 q hq; omega
  let f : Fin (x3cNumVerts I) → Fin block := fun w ↦ ⟨(w.1 - base) % block, Nat.mod_lt _ hB⟩
  have hinj : Set.InjOn f (pVertsOfIdx I idx) := by
    intro w₁ hw₁ w₂ hw₂ heq
    simp only [pVertsOfIdx, Finset.mem_coe, Finset.mem_filter] at hw₁ hw₂
    have hw1 : base ≤ w₁.1 ∧ (w₁.1 - base) / block = idx := hw₁.2
    have hw2 : base ≤ w₂.1 ∧ (w₂.1 - base) / block = idx := hw₂.2
    have hm := congrArg Fin.val heq
    dsimp only [f] at hm
    have hs1 := Nat.div_add_mod (w₁.1 - base) block
    have hs2 := Nat.div_add_mod (w₂.1 - base) block
    rw [hw1.2] at hs1
    rw [hw2.2] at hs2
    exact Fin.ext (by omega)
  calc (pVertsOfIdx I idx).card
      = ((pVertsOfIdx I idx).image f).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.univ : Finset (Fin block)).card := Finset.card_le_card (Finset.subset_univ _)
    _ = block := Finset.card_fin block

private lemma pVertsOfIdx_card_eq (I : ExactThreeCoverInstance) (hq : 1 ≤ I.numElts / 3)
    {idx : ℕ} (hidx : idx < (x3cDisjPairs I).length) :
    (pVertsOfIdx I idx).card = 9 * (I.numElts / 3) ^ 4 := by
  set q := I.numElts / 3 with hq_def
  set base := 1 + q * I.triples.length with hbase_def
  set block := 9 * q ^ 4 with hblock_def
  have hB : 0 < block := by have : 1 ≤ q ^ 4 := Nat.one_le_pow 4 q hq; omega
  have heq : pVertsOfIdx I idx = (Finset.univ : Finset (Fin block)).image fun t : Fin block ↦
      ⟨base + idx * block + t.1, by
        have hmul : idx * block + t.1 < (x3cDisjPairs I).length * block := by
          calc idx * block + t.1 < idx * block + block := Nat.add_lt_add_left t.2 _
            _ = (idx + 1) * block := by rw [Nat.succ_mul]
            _ ≤ (x3cDisjPairs I).length * block := Nat.mul_le_mul_right block hidx
        rw [x3cNumVerts_def, ← hq_def, ← hbase_def, ← hblock_def]; omega⟩ := by
    ext w
    simp only [pVertsOfIdx, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    change (base ≤ w.1 ∧ (w.1 - base) / block = idx) ↔ _
    constructor
    · rintro ⟨hwbase, hwdiv⟩
      refine ⟨⟨(w.1 - base) % block, Nat.mod_lt _ hB⟩, Fin.ext ?_⟩
      have hsum := Nat.div_add_mod (w.1 - base) block
      rw [hwdiv, Nat.mul_comm block idx] at hsum
      dsimp only; omega
    · rintro ⟨t, rfl⟩
      refine ⟨by dsimp only; omega, ?_⟩
      rw [show base + idx * block + t.1 - base = block * idx + t.1 by rw [Nat.mul_comm]; omega,
        Nat.mul_add_div hB, Nat.div_eq_of_lt t.2, Nat.add_zero]
  rw [heq, Finset.card_image_of_injective _ (fun a b h ↦ Fin.ext (by
    have := congrArg Fin.val h; dsimp only at this; omega)), Finset.card_fin]

private lemma hasExactCover_imp_le_msvPyro {I : ExactThreeCoverInstance}
    (hcan : I.IsCanonical) (hpos : 0 < I.numElts) (hm : I.numElts / 3 ≤ I.triples.length)
    (hcov : I.HasExactCover) :
    let q := I.numElts / 3
    q + Nat.choose q 2 * (9 * q ^ 4) ≤
      msvPyro (x3cGraph I) ⟨0, by dsimp [x3cNumVerts]; omega⟩ := by
  set q := I.numElts / 3
  set m := I.triples.length
  set base := 1 + q * m
  set block := 9 * q ^ 4
  have hdvd : 3 ∣ I.numElts := hcan.1.1
  have hq : 1 ≤ q := by omega
  obtain ⟨C, hC⟩ := hcov
  have hC_card : C.card = q := by have := hcan.1.card_cover_mul_three hC; omega
  have hC_char := (ExactThreeCoverInstance.isExactCover_iff_pairwiseDisjoint_biUnion I C).mp hC
  let pickIdx : Finset (Fin I.numElts) → Fin m := fun S ↦
    if h : ∃ j : Fin m, (I.triples[j.1]'j.2).toFinset I.numElts = S then Classical.choose h
    else ⟨0, hq.trans hm⟩
  have hpick_spec : ∀ S ∈ C, (I.triples[(pickIdx S).1]'(pickIdx S).2).toFinset I.numElts = S := by
    intro S hSC
    obtain ⟨t, ht, hts⟩ := ExactThreeCoverInstance.mem_collection_iff.mp (hC_char.1 hSC)
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ht
    have hex : ∃ j' : Fin m, (I.triples[j'.1]'j'.2).toFinset I.numElts = _ := ⟨⟨j, hj⟩, hts⟩
    simpa [pickIdx, hex] using Classical.choose_spec hex
  let J : Finset (Fin m) := C.image pickIdx
  have hJ_card : J.card = q := by
    rw [← hC_card]
    refine Finset.card_image_of_injOn fun S₁ hS₁ S₂ hS₂ heq ↦ by
      rw [← hpick_spec S₁ hS₁, ← hpick_spec S₂ hS₂, heq]
  have hJ_disj : ∀ a ∈ J, ∀ b ∈ J, a ≠ b →
      Disjoint ((I.triples[a.1]'a.2).toFinset I.numElts)
        ((I.triples[b.1]'b.2).toFinset I.numElts) := by
    intro a ha b hb hab
    rcases Finset.mem_image.mp ha with ⟨S₁, hS₁, rfl⟩
    rcases Finset.mem_image.mp hb with ⟨S₂, hS₂, rfl⟩
    rw [hpick_spec S₁ hS₁, hpick_spec S₂ hS₂]
    exact hC_char.2.1 hS₁ hS₂ (fun heq ↦ hab (congrArg pickIdx heq))
  let eJ : Fin q ≃ J := (Fintype.equivFinOfCardEq (by simp [hJ_card])).symm
  let cVert : Fin m → Fin (x3cNumVerts I) :=
    fun j ↦ ⟨1 + (q - 1) * m + j.1, x3cGraph_c_lt_numVerts hq j.2⟩
  let r : Fin (x3cNumVerts I) := ⟨0, by dsimp [x3cNumVerts]; omega⟩
  rw [le_msvPyro_iff]
  classical
  let σ : PyroFFStrategy (x3cGraph I) 1 :=
    { protect := fun s ↦
        if h : s.step < q then
          let v := cVert (eJ ⟨s.step, h⟩).1
          if v ∈ s.burned then ∅ else {v}
        else ∅
      card_le := fun s ↦ by dsimp only; split_ifs <;> simp
      unburned := fun s v hv ↦ by
        dsimp only at hv
        split_ifs at hv with _ hb
        · simp at hv
        · simp only [Finset.mem_singleton] at hv; subst hv; exact hb
        · simp at hv }
  refine ⟨σ, fun τ ↦ ?_⟩
  have hburn_step : ∀ (t : ℕ) (v : Fin (x3cNumVerts I)),
      v ∈ (playPyro (x3cGraph I) 1 r σ τ t).burned → x3cLevel q m base v.1 ≤ t := by
    intro t v hv
    obtain ⟨w, hw⟩ := exists_walk_le_of_mem_playPyro_burned (x3cGraph I) 1 r σ τ hv
    have hl := x3cLevel_le_of_walk hq hm w
    have hr0 : x3cLevel q m base r.1 = 0 := by simp [r, x3cLevel]
    rw [hr0, Nat.zero_add] at hl
    exact hl.trans hw
  have hprot_c : ∀ i : Fin q,
      cVert (eJ i).1 ∈ (playPyro (x3cGraph I) 1 r σ τ q).prot := by
    intro i
    refine playPyro_prot_mono (x3cGraph I) 1 r σ τ i.2 ?_
    rw [playPyro_succ, stepPyro_prot]
    right
    have hnot : cVert (eJ i).1 ∉ (playPyro (x3cGraph I) 1 r σ τ i.1).burned := fun hb ↦ by
      have hl := hburn_step i.1 (cVert (eJ i).1) hb
      have hcl := x3cLevel_cVert hq hm (eJ i).1.2
      change x3cLevel q m base (1 + (q - 1) * m + (eJ i).1.1) = q at hcl
      dsimp [cVert] at hl; omega
    have hst : (playPyro (x3cGraph I) 1 r σ τ i.1).step = i.1 := playPyro_step_eq ..
    simp only [Finset.mem_coe, σ, hst, i.2, ↓reduceDIte, hnot, ↓reduceIte, Finset.mem_singleton]
  let savedC : Finset (Fin (x3cNumVerts I)) := J.image cVert
  have hcVert_inj : Function.Injective cVert := fun a b hab ↦ Fin.ext (by
    have := congrArg Fin.val hab; dsimp [cVert] at this; omega)
  have hsavedC_sub :
      (savedC : Set (Fin (x3cNumVerts I))) ⊆ pyroSavedVertices (x3cGraph I) 1 r σ τ := by
    intro v hv
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hv) with ⟨j, hj, rfl⟩
    obtain ⟨i, hi⟩ := eJ.surjective ⟨j, hj⟩
    have hj_eq : (eJ i).1 = j := congrArg Subtype.val hi
    rw [← hj_eq]
    exact prot_subset_pyroSavedVertices (x3cGraph I) 1 r σ τ q (hprot_c i)
  let goodIdxs : Finset (Fin (x3cDisjPairs I).length) :=
    Finset.univ.filter fun idx : Fin (x3cDisjPairs I).length ↦
      let p := (x3cDisjPairs I)[idx.1]'idx.2
      let hsp := x3cDisjPairs_elem_spec hcan.1 idx.2
      (⟨p / m, hsp.1⟩ : Fin m) ∈ J ∧ (⟨p % m, hsp.2.1⟩ : Fin m) ∈ J
  let toPair : Fin (x3cDisjPairs I).length → Finset (Fin m) := fun idx ↦
    let p := (x3cDisjPairs I)[idx.1]'idx.2
    let hsp := x3cDisjPairs_elem_spec hcan.1 idx.2
    {⟨p / m, hsp.1⟩, ⟨p % m, hsp.2.1⟩}
  have hgood_eq_pow : goodIdxs.image toPair = J.powersetCard 2 := by
    ext S
    simp only [Finset.mem_image, goodIdxs, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_powersetCard]
    constructor
    · rintro ⟨idx, ⟨ha, hb⟩, rfl⟩
      have hsp := x3cDisjPairs_elem_spec hcan.1 idx.2
      refine ⟨fun z hz ↦ ?_, Finset.card_pair (Fin.ne_of_lt hsp.2.2.1)⟩
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact ha
      · rw [Finset.mem_singleton.mp hz]; exact hb
    · rintro ⟨hSJ, hS2⟩
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hS2
      let minAB := if a.1 < b.1 then a else b
      let maxAB := if a.1 < b.1 then b else a
      have hmin_lt : minAB < maxAB := by
        dsimp only [minAB, maxAB]; split_ifs with hlt
        · exact hlt
        · exact lt_of_le_of_ne (Fin.le_def.mpr (by omega)) hab.symm
      have hpeq : ({a, b} : Finset (Fin m)) = {minAB, maxAB} := by
        dsimp only [minAB, maxAB]; split_ifs <;> [rfl; exact Finset.pair_comm a b]
      have hminJ : minAB ∈ J := hSJ (by rw [hpeq]; simp)
      have hmaxJ : maxAB ∈ J := hSJ (by rw [hpeq]; simp)
      have hmem := (mem_x3cDisjPairs_iff hcan.1 minAB.2 maxAB.2).mpr
        ⟨hmin_lt, hJ_disj minAB hminJ maxAB hmaxJ hmin_lt.ne⟩
      obtain ⟨idx, hidx, hidx_eq⟩ := List.getElem_of_mem hmem
      have hdiv : ((x3cDisjPairs I)[idx]'hidx) / m = minAB.1 := by
        rw [hidx_eq, Nat.mul_comm minAB.1 m, Nat.mul_add_div (hq.trans hm),
          Nat.div_eq_of_lt maxAB.2, Nat.add_zero]
      have hmod : ((x3cDisjPairs I)[idx]'hidx) % m = maxAB.1 := by
        rw [hidx_eq, Nat.mul_comm minAB.1 m, Nat.mul_add_mod, Nat.mod_eq_of_lt maxAB.2]
      refine ⟨⟨idx, hidx⟩, ⟨by convert hminJ using 1; exact Fin.ext hdiv,
        by convert hmaxJ using 1; exact Fin.ext hmod⟩, ?_⟩
      rw [hpeq]
      ext z; simp only [toPair, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, hdiv, hmod]
  have hgood_card : goodIdxs.card = Nat.choose q 2 := by
    have hcard_pow : (J.powersetCard 2).card = Nat.choose q 2 := by simp [hJ_card]
    rw [← hcard_pow, ← hgood_eq_pow]
    exact (Finset.card_image_of_injOn fun _ _ _ _ heq ↦ x3cDisjPairs_pair_inj hcan.1 heq).symm
  let savedP : Finset (Fin (x3cNumVerts I)) := goodIdxs.biUnion (fun idx ↦ pVertsOfIdx I idx.1)
  have hdisj_CP : Disjoint savedC savedP := by
    rw [Finset.disjoint_left]; intro v hvC hvP
    rcases Finset.mem_image.mp hvC with ⟨j, _, rfl⟩
    rcases Finset.mem_biUnion.mp hvP with ⟨idx, _, hvidx⟩
    have hvbase : base ≤ (cVert j).1 := (Finset.mem_filter.mp hvidx).2.1
    have hqm := q_pred_mul_add (m := m) hq; have hj2 := j.2
    dsimp [cVert, base] at hvbase; omega
  have hp_disj : (goodIdxs : Set (Fin (x3cDisjPairs I).length)).PairwiseDisjoint
      (fun idx ↦ pVertsOfIdx I idx.1) := fun i₁ _ i₂ _ hne ↦ by
    change Disjoint (pVertsOfIdx I i₁.1) (pVertsOfIdx I i₂.1)
    rw [Finset.disjoint_left]; intro w hw1 hw2
    exact hne (Fin.ext ((Finset.mem_filter.mp hw1).2.2.symm.trans (Finset.mem_filter.mp hw2).2.2))
  have hsavedP_card : savedP.card = Nat.choose q 2 * block := by
    rw [Finset.card_biUnion hp_disj]
    have hsum : ∑ idx ∈ goodIdxs, (pVertsOfIdx I idx.1).card = ∑ _ ∈ goodIdxs, block :=
      Finset.sum_congr rfl fun idx _ ↦ pVertsOfIdx_card_eq I hq idx.2
    rw [hsum, Finset.sum_const, smul_eq_mul, hgood_card]
  have hsavedP_sub :
      (savedP : Set (Fin (x3cNumVerts I))) ⊆ pyroSavedVertices (x3cGraph I) 1 r σ τ := by
    intro w hw
    rcases Finset.mem_biUnion.mp (Finset.mem_coe.mp hw) with ⟨idx, hidx_g, hwidx⟩
    have hwbase : base ≤ w.1 := (Finset.mem_filter.mp hwidx).2.1
    have hwdiv : (w.1 - base) / block = idx.1 := (Finset.mem_filter.mp hwidx).2.2
    have hgood := (Finset.mem_filter.mp hidx_g).2
    have hsp := x3cDisjPairs_elem_spec hcan.1 idx.2
    set p := (x3cDisjPairs I)[idx.1]'idx.2
    have ha_s := hsavedC_sub (Finset.mem_image_of_mem cVert hgood.1)
    have hb_s := hsavedC_sub (Finset.mem_image_of_mem cVert hgood.2)
    rw [mem_pyroSavedVertices_iff] at ha_s hb_s ⊢
    intro n
    induction n with
    | zero =>
      simp only [playPyro_zero, Set.mem_singleton_iff]
      intro heq; have := congrArg Fin.val heq; dsimp [r, base] at this; omega
    | succ n ih =>
      rw [playPyro_succ]
      by_cases hcs : CanSpread (x3cGraph I) (playPyro (x3cGraph I) 1 r σ τ n).burned
          ((playPyro (x3cGraph I) 1 r σ τ n).prot ∪
            ((σ.protect (playPyro (x3cGraph I) 1 r σ τ n) : Finset _) : Set _))
      · rw [stepPyro_burned_eq_of_canSpread _ _ _ _ _ hcs]
        rintro (hb | ⟨hadj, _⟩)
        · exact ih hb
        · have hu_burn := τ.mem_burned _ _ hcs
          obtain ⟨hidx', hu_ge, _, hu_ab⟩ := x3cGraph_p_nbr_only hq hm hwbase hadj
          have hp_eq : (x3cDisjPairs I)[(w.1 - base) / block]'hidx' = p := by simp [p, hwdiv]
          rw [hp_eq] at hu_ab
          change 1 + (q - 1) * m ≤ _ at hu_ge
          rcases hu_ab with hu_a | hu_b
          · change _ - (1 + (q - 1) * m) = p / m at hu_a
            have hu_eq : τ.igniteFrom _ _ hcs = cVert ⟨p / m, hsp.1⟩ :=
              Fin.ext (by dsimp [cVert]; omega)
            exact ha_s n (hu_eq ▸ hu_burn)
          · change _ - (1 + (q - 1) * m) = p % m at hu_b
            have hu_eq : τ.igniteFrom _ _ hcs = cVert ⟨p % m, hsp.2.1⟩ :=
              Fin.ext (by dsimp [cVert]; omega)
            exact hb_s n (hu_eq ▸ hu_burn)
      · rw [stepPyro_burned_eq_of_not_canSpread _ _ _ _ _ hcs]; exact ih
  have hunion_sub : ((savedC ∪ savedP : Finset (Fin (x3cNumVerts I))) :
      Set (Fin (x3cNumVerts I))) ⊆ pyroSavedVertices (x3cGraph I) 1 r σ τ := by
    rw [Finset.coe_union]; exact Set.union_subset hsavedC_sub hsavedP_sub
  calc q + Nat.choose q 2 * block
      = ((savedC ∪ savedP : Finset (Fin (x3cNumVerts I))) : Set (Fin (x3cNumVerts I))).ncard := by
        rw [Set.ncard_coe_finset, Finset.card_union_of_disjoint hdisj_CP,
          Finset.card_image_of_injective J hcVert_inj, hJ_card, hsavedP_card]
    _ ≤ (pyroSavedVertices (x3cGraph I) 1 r σ τ).ncard :=
        Set.ncard_le_ncard hunion_sub (Set.toFinite _)

private lemma card_triples_le_choose (I : ExactThreeCoverInstance) (hcan : I.IsCanonical) :
    I.triples.length ≤ Nat.choose I.numElts 3 := by
  rw [← hcan.card_collection]
  have hsub : I.collection ⊆ (Finset.univ : Finset (Fin I.numElts)).powersetCard 3 := fun S hS ↦
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hcan.1.card_eq_three hS⟩
  calc I.collection.card
      ≤ ((Finset.univ : Finset (Fin I.numElts)).powersetCard 3).card := Finset.card_le_card hsub
    _ = Nat.choose I.numElts 3 := by simp

private lemma choose_three_mul_three_lt (q : ℕ) (hq : 1 ≤ q) :
    Nat.choose (3 * q) 3 < 9 * q ^ 4 := by
  have hdesc := Nat.descFactorial_eq_factorial_mul_choose (3 * q) 3
  have h3 : Nat.factorial 3 = 6 := by decide
  have hdesc_val : (3 * q).descFactorial 3 = (3 * q - 2) * ((3 * q - 1) * (3 * q)) := by
    simp [Nat.descFactorial_succ, Nat.descFactorial_zero]
  rw [h3, hdesc_val] at hdesc
  have hmul : (3 * q - 2) * ((3 * q - 1) * (3 * q)) ≤ (3 * q) * ((3 * q) * (3 * q)) :=
    Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) le_rfl)
  have hpow : (3 * q) * ((3 * q) * (3 * q)) = 27 * q ^ 3 := by ring
  have hq3 : q ^ 3 ≤ q ^ 4 := by
    have : q ^ 3 * 1 ≤ q ^ 3 * q := Nat.mul_le_mul_left _ hq
    simpa [pow_succ] using this
  have hpos : 0 < q ^ 3 := pow_pos hq 3
  omega

private lemma x3cGraph_lvl_q_of_adj_lvl_q1 {I : ExactThreeCoverInstance}
    (hq : 1 ≤ I.numElts / 3) (hm : I.numElts / 3 ≤ I.triples.length)
    {u w : Fin (x3cNumVerts I)}
    (hw : ¬ x3cLevel (I.numElts / 3) I.triples.length
      (1 + (I.numElts / 3) * I.triples.length) w.1 ≤ I.numElts / 3)
    (huw : (x3cGraph I).Adj u w) :
    x3cLevel (I.numElts / 3) I.triples.length (1 + (I.numElts / 3) * I.triples.length) u.1 =
      I.numElts / 3 := by
  have hwl : x3cLevel (I.numElts / 3) I.triples.length
      (1 + (I.numElts / 3) * I.triples.length) w.1 = I.numElts / 3 + 1 :=
    Nat.le_antisymm (x3cLevel_le_q_plus_one hq w) (by omega)
  have hul := x3cLevel_le_q_plus_one hq u
  rw [x3cGraph_adj_iff hq hm] at huw
  simp only [x3cAdjBool, Bool.or_eq_true] at huw
  rcases huw with h | h <;> have := x3cDirAdjBool_level hq hm h <;> omega

private lemma x3cGraph_adj_lvl_lt {I : ExactThreeCoverInstance}
    (hq : 1 ≤ I.numElts / 3) (hm : I.numElts / 3 ≤ I.triples.length)
    {t : ℕ} (ht : t < I.numElts / 3) {u v : Fin (x3cNumVerts I)}
    (hu : x3cLevel (I.numElts / 3) I.triples.length (1 + (I.numElts / 3) * I.triples.length) u.1 =
      t)
    (hv : x3cLevel (I.numElts / 3) I.triples.length (1 + (I.numElts / 3) * I.triples.length) v.1 =
      t + 1) : (x3cGraph I).Adj u v := by
  set q := I.numElts / 3
  set m := I.triples.length
  set base := 1 + q * m
  rw [x3cGraph_adj_iff hq hm]
  simp only [x3cAdjBool, Bool.or_eq_true]
  left
  rcases Nat.eq_zero_or_pos t with rfl | _
  · have hu0 : u.1 = 0 := by
      by_contra h0; simp only [x3cLevel, h0, ↓reduceIte] at hu; split_ifs at hu
    have hv1 : 1 ≤ v.1 ∧ v.1 < 1 + m := by
      have hv0 : v.1 ≠ 0 := by intro h0; simp [x3cLevel, h0] at hv
      have hvb : v.1 < base := by
        by_contra hnb; simp only [x3cLevel, hv0, ↓reduceIte, hnb] at hv; omega
      simp only [x3cLevel, hv0, ↓reduceIte, hvb] at hv
      have hdiv : (v.1 - 1) / m = 0 := by omega
      have : v.1 - 1 < m := Nat.lt_of_div_eq_zero (hq.trans hm) hdiv
      omega
    simp [x3cDirAdjBool, hu0, hv1.1, show v.1 < 1 + I.triples.length from hv1.2]
  · have hu0 : u.1 ≠ 0 := by intro h0; simp [x3cLevel, h0] at hu; omega
    have hub : u.1 < base := by
      by_contra hnb; simp only [x3cLevel, hu0, ↓reduceIte, hnb] at hu; omega
    have hv0 : v.1 ≠ 0 := by intro h0; simp [x3cLevel, h0] at hv
    have hvb : v.1 < base := by
      by_contra hnb; simp only [x3cLevel, hv0, ↓reduceIte, hnb] at hv; omega
    have hstep : (u.1 - 1) / m + 1 = (v.1 - 1) / m := by
      simp only [x3cLevel, hu0, ↓reduceIte, hub] at hu
      simp only [x3cLevel, hv0, ↓reduceIte, hvb] at hv
      omega
    dsimp only [x3cDirAdjBool]
    change (if u.1 = 0 then _ else if u.1 < base then
      decide (1 ≤ v.1 ∧ v.1 < base ∧ (u.1 - 1) / m + 1 = (v.1 - 1) / m) || _ else false) = true
    simp [hu0, hub, show 1 ≤ v.1 by omega, hvb, hstep]

private lemma le_msvPyro_imp_hasExactCover {I : ExactThreeCoverInstance}
    (hcan : I.IsCanonical) (hpos : 0 < I.numElts) (hm : I.numElts / 3 ≤ I.triples.length)
    (hmsv : I.numElts / 3 + Nat.choose (I.numElts / 3) 2 * (9 * (I.numElts / 3) ^ 4) ≤
      msvPyro (x3cGraph I) ⟨0, by dsimp [x3cNumVerts]; omega⟩) :
    I.HasExactCover := by
  classical
  set q := I.numElts / 3
  set m := I.triples.length
  set base := 1 + q * m
  set block := 9 * q ^ 4
  have hdvd : 3 ∣ I.numElts := hcan.1.1
  have hq1 : 1 ≤ q := by omega
  have h3q : I.numElts = 3 * q := by omega
  by_cases hq_eq : q = 1
  · have hm1 : 0 < m := by omega
    let t := I.triples[0]'hm1
    have hwf : t.WellFormed I.numElts := hcan.1.2 t (List.getElem_mem hm1)
    have hwf3 : t.a₁ < t.a₂ ∧ t.a₂ < t.a₃ ∧ t.a₃ < 3 := by rw [h3q, hq_eq] at hwf; exact hwf
    refine ⟨{t.toFinset I.numElts}, ?_, fun x ↦ ?_⟩
    · intro S hS; rw [Finset.mem_singleton.mp hS]
      exact ExactThreeCoverInstance.mem_collection_iff.mpr ⟨t, List.getElem_mem hm1, rfl⟩
    · refine ⟨t.toFinset I.numElts, ⟨Finset.mem_singleton_self _, ?_⟩,
        fun S hS ↦ Finset.mem_singleton.mp hS.1⟩
      rw [ExactThreeCoverTriple.mem_toFinset_iff]
      have hx : x.1 < 3 := by have := x.2; omega
      omega
  have hm_lt : m < block := by
    have hle := card_triples_le_choose I hcan
    rw [h3q] at hle
    exact hle.trans_lt (choose_three_mul_three_lt q hq1)
  let r : Fin (x3cNumVerts I) := ⟨0, by dsimp [x3cNumVerts]; omega⟩
  obtain ⟨σ, hσ⟩ := le_msvPyro_iff.mp hmsv
  let τ₀ : PyroAdvStrategy (x3cGraph I) :=
    { igniteFrom := fun _ _ h ↦ Classical.choose (canSpread_iff.mp h)
      mem_burned := fun _ _ h ↦ (Classical.choose_spec (canSpread_iff.mp h)).1
      has_unprotected_nbr := fun _ _ h ↦ (Classical.choose_spec (canSpread_iff.mp h)).2 }
  have hk_le : q + Nat.choose q 2 * block ≤ (pyroSavedVertices (x3cGraph I) 1 r σ τ₀).ncard :=
    hσ τ₀
  let s (t : ℕ) := playPyro (x3cGraph I) 1 r σ τ₀ t
  have hs_succ : ∀ t, s (t + 1) = stepPyro (x3cGraph I) 1 σ τ₀ (s t) := fun t ↦ playPyro_succ ..
  have hburn_lvl : ∀ (t : ℕ) (v : Fin (x3cNumVerts I)),
      v ∈ (s t).burned → x3cLevel q m base v.1 ≤ t := by
    intro t v hv
    obtain ⟨w, hw⟩ := exists_walk_le_of_mem_playPyro_burned (x3cGraph I) 1 r σ τ₀ hv
    have hl := x3cLevel_le_of_walk hq1 hm w
    have hr0 : x3cLevel q m base r.1 = 0 := by simp [r, x3cLevel]
    rw [hr0, Nat.zero_add] at hl
    exact hl.trans hw
  have hinv : ∀ t : ℕ, t ≤ q →
      (∀ v : Fin (x3cNumVerts I), x3cLevel q m base v.1 ≤ t → v ∈ (s t).burned ∪ (s t).prot) ∧
      (t < q → ∃ v : Fin (x3cNumVerts I), x3cLevel q m base v.1 = t ∧ v ∈ (s t).burned) := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨fun v hv ↦ ?_, fun _ ↦ ⟨r, by simp [r, x3cLevel], by simp [s]⟩⟩
      left
      have hv0 : v.1 = 0 := by
        by_contra h0
        simp only [x3cLevel, h0, ↓reduceIte] at hv
        split_ifs at hv <;> exact Nat.not_succ_le_zero _ hv
      have hvr : v = r := Fin.ext hv0
      subst hvr; simp [s]
    | succ t ih =>
      intro htq
      obtain ⟨ih_cov, ih_burn⟩ := ih (Nat.le_of_succ_le htq)
      have ht_lt : t < q := htq
      let P' : Set (Fin (x3cNumVerts I)) :=
        (s t).prot ∪ ((σ.protect (s t) : Finset (Fin (x3cNumVerts I))) :
          Set (Fin (x3cNumVerts I)))
      have hP'_eq : P' = (s (t + 1)).prot := by simp [s, P', playPyro_succ, stepPyro_prot]
      have hP'_card : P'.ncard ≤ t + 1 := by
        rw [hP'_eq]
        exact (playPyro_prot_finite_and_ncard_le (x3cGraph I) 1 r σ τ₀ (t + 1)).2.trans (by simp)
      let lvlNext : Fin m → Fin (x3cNumVerts I) := fun j ↦
        ⟨1 + t * m + j.1, by
          have : t * m + j.1 < q * m := by
            calc t * m + j.1 < t * m + m := Nat.add_lt_add_left j.2 _
              _ = (t + 1) * m := by rw [Nat.succ_mul]
              _ ≤ q * m := Nat.mul_le_mul_right m htq
          change 1 + t * m + j.1 < 1 + q * m + (x3cDisjPairs I).length * block
          omega⟩
      have hlvlNext_inj : Function.Injective lvlNext := fun a b hab ↦ Fin.ext (by
        have := congrArg Fin.val hab; dsimp [lvlNext] at this; omega)
      have hlvlNext_eq : ∀ j : Fin m, x3cLevel q m base (lvlNext j).1 = t + 1 := fun j ↦ by
        have h0 : (lvlNext j).1 ≠ 0 := by dsimp [lvlNext]; omega
        have hb : (lvlNext j).1 < base := by
          have : t * m + j.1 < q * m := by
            calc t * m + j.1 < t * m + m := Nat.add_lt_add_left j.2 _
              _ = (t + 1) * m := by rw [Nat.succ_mul]
              _ ≤ q * m := Nat.mul_le_mul_right m htq
          dsimp [lvlNext, base]; omega
        have hdiv : ((lvlNext j).1 - 1) / m = t := by
          rw [show (lvlNext j).1 - 1 = m * t + j.1 by dsimp [lvlNext]; rw [Nat.mul_comm]; omega,
            Nat.mul_add_div (hq1.trans hm), Nat.div_eq_of_lt j.2, Nat.add_zero]
        simp [x3cLevel, h0, hb, hdiv]
      have hcover_succ : ∀ v : Fin (x3cNumVerts I), x3cLevel q m base v.1 ≤ t + 1 →
          v ∈ (s (t + 1)).burned ∪ (s (t + 1)).prot := by
        intro v hv
        rcases Nat.lt_or_eq_of_le hv with hlt | heq
        · rcases ih_cov v (Nat.lt_succ_iff.mp hlt) with hb | hp
          · exact Or.inl (playPyro_burned_mono (x3cGraph I) 1 r σ τ₀ (Nat.le_succ t) hb)
          · exact Or.inr (playPyro_prot_mono (x3cGraph I) 1 r σ τ₀ (Nat.le_succ t) hp)
        · by_cases hcs : CanSpread (x3cGraph I) (s t).burned P'
          · let u := τ₀.igniteFrom (s t) P' hcs
            have hu_burn : u ∈ (s t).burned := τ₀.mem_burned (s t) P' hcs
            obtain ⟨w, huw, hwB, hwP'⟩ := τ₀.has_unprotected_nbr (s t) P' hcs
            have hu_le : x3cLevel q m base u.1 ≤ t := hburn_lvl t u hu_burn
            have hu_eq : x3cLevel q m base u.1 = t := by
              by_contra hne
              have hw_le : x3cLevel q m base w.1 ≤ t := by
                have hwl := x3cLevel_le_of_walk hq1 hm
                  (SimpleGraph.Walk.cons huw SimpleGraph.Walk.nil)
                simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at hwl
                change x3cLevel q m base w.1 ≤ x3cLevel q m base u.1 + (0 + 1) at hwl
                omega
              rcases ih_cov w hw_le with hw_b | hw_p
              · exact hwB hw_b
              · exact hwP' (Set.mem_union_left _ hw_p)
            have huv := x3cGraph_adj_lvl_lt hq1 hm ht_lt hu_eq heq
            by_cases hvP' : v ∈ P'
            · exact Or.inr (hP'_eq ▸ hvP')
            · left
              rw [hs_succ, stepPyro_burned_eq_of_canSpread _ _ _ _ _ hcs]
              exact Or.inr ⟨huv, hvP'⟩
          · obtain ⟨u₀, hu₀_lvl, hu₀_burn⟩ := ih_burn ht_lt
            have hu₀v := x3cGraph_adj_lvl_lt hq1 hm ht_lt hu₀_lvl heq
            have hvB : v ∉ (s t).burned := fun hb ↦ by have := hburn_lvl t v hb; omega
            have hvP' : v ∈ P' := by
              by_contra hvnot
              exact hcs (canSpread_iff.mpr ⟨u₀, hu₀_burn, v, hu₀v, hvB, hvnot⟩)
            exact Or.inr (hP'_eq ▸ hvP')
      refine ⟨hcover_succ, fun ht1_lt ↦ ?_⟩
      let S_img : Finset (Fin (x3cNumVerts I)) := Finset.univ.image lvlNext
      have hS_img_card : S_img.card = m := by
        rw [Finset.card_image_of_injective _ hlvlNext_inj, Finset.card_fin]
      have hnot_sub : ¬ (S_img : Set (Fin (x3cNumVerts I))) ⊆ (s (t + 1)).prot := fun hsub ↦ by
        have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
        rw [Set.ncard_coe_finset, hS_img_card, ← hP'_eq] at hle
        omega
      rw [Set.not_subset] at hnot_sub
      obtain ⟨v, hv_img, hv_not_prot⟩ := hnot_sub
      simp only [S_img, Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and] at hv_img
      rcases hv_img with ⟨j, rfl⟩
      rcases hcover_succ (lvlNext j) (hlvlNext_eq j).le with hb | hp
      · exact ⟨lvlNext j, hlvlNext_eq j, hb⟩
      · exact (hv_not_prot hp).elim
  have hcov_q : ∀ v : Fin (x3cNumVerts I), x3cLevel q m base v.1 ≤ q →
      v ∈ (s q).burned ∪ (s q).prot := (hinv q le_rfl).1
  let cVert : Fin m → Fin (x3cNumVerts I) :=
    fun j ↦ ⟨1 + (q - 1) * m + j.1, x3cGraph_c_lt_numVerts hq1 j.2⟩
  have hcVert_inj : Function.Injective cVert := fun a b hab ↦ Fin.ext (by
    have := congrArg Fin.val hab; dsimp [cVert] at this; omega)
  have hcVert_lvl : ∀ j : Fin m, x3cLevel q m base (cVert j).1 = q := fun j ↦
    x3cLevel_cVert hq1 hm j.2
  let activeC (t : ℕ) : Finset (Fin m) :=
    Finset.univ.filter fun j : Fin m ↦
      cVert j ∈ (s t).burned ∧ ∃ w : Fin (x3cNumVerts I),
        (x3cGraph I).Adj (cVert j) w ∧ w ∉ (s t).burned ∧ w ∉ (s t).prot
  have hu_of_q : ∀ (t : ℕ) (ht : q ≤ t) {u w : Fin (x3cNumVerts I)},
      (x3cGraph I).Adj u w → w ∉ (s t).burned → w ∉ (s t).prot →
      ∃ j : Fin m, cVert j = u := by
    intro t ht u w huw hwB hwP
    have hwnot : ¬ x3cLevel q m base w.1 ≤ q := fun hle ↦ by
      rcases hcov_q w hle with hb | hp
      · exact hwB (playPyro_burned_mono (x3cGraph I) 1 r σ τ₀ ht hb)
      · exact hwP (playPyro_prot_mono (x3cGraph I) 1 r σ τ₀ ht hp)
    have hu_lvl := x3cGraph_lvl_q_of_adj_lvl_q1 hq1 hm hwnot huw
    obtain ⟨hu_ge, hu_lt⟩ := x3cLevel_eq_q_iff hq1 u hu_lvl
    change 1 + (q - 1) * m ≤ u.1 at hu_ge
    change u.1 < 1 + q * m at hu_lt
    have hqm := q_pred_mul_add (m := m) hq1
    exact ⟨⟨u.1 - (1 + (q - 1) * m), by omega⟩, Fin.ext (by dsimp [cVert]; omega)⟩
  have hcanSpread_iff_active : ∀ t : ℕ, q ≤ t →
      (CanSpread (x3cGraph I) (s t).burned (s t).prot ↔ (activeC t).Nonempty) := by
    intro t ht
    rw [canSpread_iff]
    constructor
    · rintro ⟨u, huB, w, huw, hwB, hwP⟩
      obtain ⟨j, rfl⟩ := hu_of_q t ht huw hwB hwP
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huB, w, huw, hwB, hwP⟩⟩
    · rintro ⟨j, hj⟩
      have hf := (Finset.mem_filter.mp hj).2
      exact ⟨cVert j, hf.1, hf.2⟩
  have hactive_mono : ∀ t : ℕ, q ≤ t → activeC (t + 1) ⊆ activeC t := by
    intro t ht j hj
    simp only [activeC, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    rcases hj with ⟨hjB, w, hjw, hwB, hwP⟩
    have hjB_t : cVert j ∈ (s t).burned := by
      rcases hcov_q (cVert j) (hcVert_lvl j).le with hqB | hqP
      · exact playPyro_burned_mono (x3cGraph I) 1 r σ τ₀ ht hqB
      · exact absurd
          (playPyro_prot_mono (x3cGraph I) 1 r σ τ₀ (Nat.le_trans ht (Nat.le_succ t)) hqP)
          (Set.disjoint_left.mp (playPyro_disjoint (x3cGraph I) 1 r σ τ₀ (t + 1)) hjB)
    exact ⟨hjB_t, w, hjw,
      fun hb ↦ hwB (playPyro_burned_mono (x3cGraph I) 1 r σ τ₀ (Nat.le_succ t) hb),
      fun hp ↦ hwP (playPyro_prot_mono (x3cGraph I) 1 r σ τ₀ (Nat.le_succ t) hp)⟩
  have hstop_inv : ∀ r_step : ℕ,
      (activeC (q + r_step)).card + r_step ≤ (activeC q).card ∨
        ¬ CanSpread (x3cGraph I) (s (q + r_step)).burned (s (q + r_step)).prot := by
    intro r_step
    induction r_step with
    | zero => left; simp
    | succ r_step ih =>
      rcases ih with _ | hnot
      · let P' := (s (q + r_step)).prot ∪
            ((σ.protect (s (q + r_step)) : Finset (Fin (x3cNumVerts I))) :
              Set (Fin (x3cNumVerts I)))
        by_cases hcs : CanSpread (x3cGraph I) (s (q + r_step)).burned P'
        · left
          let u := τ₀.igniteFrom (s (q + r_step)) P' hcs
          have hu_burn : u ∈ (s (q + r_step)).burned := τ₀.mem_burned _ _ hcs
          obtain ⟨w, huw, hwB, hwP'⟩ := τ₀.has_unprotected_nbr _ _ hcs
          obtain ⟨j₀, hj₀_eq⟩ := hu_of_q (q + r_step) (by omega) huw hwB
            (fun hp ↦ hwP' (Set.mem_union_left _ hp))
          have hj₀_in : j₀ ∈ activeC (q + r_step) := by
            simp only [activeC, Finset.mem_filter, Finset.mem_univ, true_and, hj₀_eq]
            exact ⟨hu_burn, w, huw, hwB, fun hp ↦ hwP' (Set.mem_union_left _ hp)⟩
          have hj₀_out : j₀ ∉ activeC (q + r_step + 1) := by
            simp only [activeC, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_exists]
            intro _ w' hw' hw'B hw'P
            apply hw'B
            rw [hs_succ, stepPyro_burned_eq_of_canSpread _ _ _ _ _ hcs]
            right
            refine ⟨?_, fun hp' ↦ hw'P ?_⟩
            · change (x3cGraph I).Adj (τ₀.igniteFrom _ _ hcs) w'
              rw [← hj₀_eq]; exact hw'
            · rw [hs_succ, stepPyro_prot]; exact hp'
          have hss : activeC (q + (r_step + 1)) ⊂ activeC (q + r_step) := by
            rw [← Nat.add_assoc, Finset.ssubset_iff_of_subset (hactive_mono _ (by omega))]
            exact ⟨j₀, hj₀_in, hj₀_out⟩
          have hlt_c := Finset.card_lt_card hss
          omega
        · right
          rw [← Nat.add_assoc, canSpread_iff]
          rintro ⟨u, hu, w, huw, hwB, hwP⟩
          apply hcs; rw [canSpread_iff]
          rw [hs_succ, stepPyro_burned_eq_of_not_canSpread _ _ _ _ _ hcs] at hu hwB
          exact ⟨u, hu, w, huw, hwB, fun hp ↦ hwP (by rw [hs_succ, stepPyro_prot]; exact hp)⟩
      · right
        rw [← Nat.add_assoc, canSpread_iff]
        rintro ⟨u, hu, w, huw, hwB, hwP⟩
        apply hnot
        have hstep_b : (s (q + r_step + 1)).burned = (s (q + r_step)).burned := by
          rw [hs_succ, stepPyro_burned_eq_of_not_canSpread _ _ _ _ _ ?_]
          rw [canSpread_iff]
          rintro ⟨u', hu', w', huw', hwB', hwP'⟩
          exact hnot (canSpread_iff.mpr ⟨u', hu', w', huw', hwB',
            fun hp ↦ hwP' (Set.mem_union_left _ hp)⟩)
        rw [hstep_b] at hu hwB
        exact canSpread_iff.mpr ⟨u, hu, w, huw, hwB, fun hp ↦ hwP
          (playPyro_prot_mono (x3cGraph I) 1 r σ τ₀ (Nat.le_succ _) hp)⟩
  have hstop_qm : ¬ CanSpread (x3cGraph I) (s (q + m)).burned (s (q + m)).prot := by
    rcases hstop_inv m with hcard | hnot
    · have hle_m : (activeC q).card ≤ m := by simpa using Finset.card_le_univ (activeC q)
      rw [hcanSpread_iff_active (q + m) (by omega), Finset.nonempty_iff_ne_empty, not_not]
      exact Finset.card_eq_zero.mp (by omega)
    · exact hnot
  let ProtC : Finset (Fin m) := Finset.univ.filter fun j : Fin m ↦ cVert j ∈ (s q).prot
  let pVertsProt : Finset (Fin (x3cNumVerts I)) :=
    Finset.univ.filter fun w : Fin (x3cNumVerts I) ↦
      base ≤ w.1 ∧ ∀ j : Fin m, (x3cGraph I).Adj (cVert j) w → j ∈ ProtC
  have hsaved_sub : pyroSavedVertices (x3cGraph I) 1 r σ τ₀ ⊆
      (s (q + m)).prot ∪ (pVertsProt : Set (Fin (x3cNumVerts I))) := by
    intro v hv
    rw [mem_pyroSavedVertices_iff] at hv
    have hv_notB : v ∉ (s (q + m)).burned := hv (q + m)
    by_cases hv_le : x3cLevel q m base v.1 ≤ q
    · left
      rcases hcov_q v hv_le with hb | hp
      · exact (hv_notB (playPyro_burned_mono (x3cGraph I) 1 r σ τ₀ (by omega) hb)).elim
      · exact playPyro_prot_mono (x3cGraph I) 1 r σ τ₀ (by omega) hp
    · have hv_base : base ≤ v.1 := by
        by_contra hlt_b
        have hv0 : v.1 ≠ 0 := fun h0 ↦ hv_le (by simp [x3cLevel, h0])
        have hlt_q : (v.1 - 1) / m < q := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
        apply hv_le; simp [x3cLevel, hv0, show v.1 < base by omega]; omega
      by_cases hv_prot : v ∈ pVertsProt
      · exact Or.inr hv_prot
      · left
        simp only [pVertsProt, Finset.mem_filter, Finset.mem_univ, true_and, hv_base,
          not_forall] at hv_prot
        obtain ⟨j, hjv, hj_not⟩ := hv_prot
        have hj_not_prot : cVert j ∉ (s q).prot := by simpa [ProtC] using hj_not
        have hj_burn : cVert j ∈ (s q).burned :=
          (hcov_q (cVert j) (hcVert_lvl j).le).resolve_right hj_not_prot
        by_contra hv_notP
        exact hstop_qm (canSpread_iff.mpr ⟨cVert j,
          playPyro_burned_mono (x3cGraph I) 1 r σ τ₀ (by omega) hj_burn,
          v, hjv, hv_notB, hv_notP⟩)
  let goodIdxs : Finset (Fin (x3cDisjPairs I).length) :=
    Finset.univ.filter fun idx : Fin (x3cDisjPairs I).length ↦
      let p := (x3cDisjPairs I)[idx.1]'idx.2
      let hsp := x3cDisjPairs_elem_spec hcan.1 idx.2
      (⟨p / m, hsp.1⟩ : Fin m) ∈ ProtC ∧ (⟨p % m, hsp.2.1⟩ : Fin m) ∈ ProtC
  let goodPairs : Finset (Finset (Fin m)) :=
    (ProtC.powersetCard 2).filter fun S ↦
      ∀ a ∈ S, ∀ b ∈ S, a ≠ b → x3cPairDisjBool I a.1 b.1 = true
  have hgoodIdxs_le : goodIdxs.card ≤ goodPairs.card := by
    let toPair : Fin (x3cDisjPairs I).length → Finset (Fin m) := fun idx ↦
      let p := (x3cDisjPairs I)[idx.1]'idx.2
      let hsp := x3cDisjPairs_elem_spec hcan.1 idx.2
      {⟨p / m, hsp.1⟩, ⟨p % m, hsp.2.1⟩}
    have hsub : goodIdxs.image toPair ⊆ goodPairs := by
      intro S hS
      rcases Finset.mem_image.mp hS with ⟨idx, hidx_g, rfl⟩
      have hcond := (Finset.mem_filter.mp hidx_g).2
      have hsp := x3cDisjPairs_elem_spec hcan.1 idx.2
      simp only [goodPairs, Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨fun z hz ↦ ?_, Finset.card_pair (Fin.ne_of_lt hsp.2.2.1)⟩, fun x hx y hy hxy ↦ ?_⟩
      · rcases Finset.mem_insert.mp hz with rfl | hz
        · exact hcond.1
        · rw [Finset.mem_singleton.mp hz]; exact hcond.2
      · rcases Finset.mem_insert.mp hx with rfl | hx <;>
          rcases Finset.mem_insert.mp hy with rfl | hy
        · exact (hxy rfl).elim
        · rw [Finset.mem_singleton.mp hy]
          exact (x3cPairDisjBool_iff hcan.1 hsp.1 hsp.2.1).mpr hsp.2.2.2
        · rw [Finset.mem_singleton.mp hx]
          exact (x3cPairDisjBool_iff hcan.1 hsp.2.1 hsp.1).mpr hsp.2.2.2.symm
        · rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy] at hxy; exact (hxy rfl).elim
    have hinj : Set.InjOn toPair goodIdxs := fun _ _ _ _ heq ↦ x3cDisjPairs_pair_inj hcan.1 heq
    rw [← Finset.card_image_of_injOn hinj]; exact Finset.card_le_card hsub
  have hpVertsProt_card : pVertsProt.card ≤ goodPairs.card * block := by
    have hsub : pVertsProt ⊆ goodIdxs.biUnion (fun idx ↦ pVertsOfIdx I idx.1) := by
      intro w hw
      rcases (Finset.mem_filter.mp hw).2 with ⟨hwbase, hwadj⟩
      have hB : 0 < block := by have : 1 ≤ q ^ 4 := Nat.one_le_pow 4 q hq1; omega
      have hlt_num : w.1 < base + (x3cDisjPairs I).length * block := by
        simpa [x3cNumVerts, q, m, base, block] using w.2
      have hidx : (w.1 - base) / block < (x3cDisjPairs I).length :=
        Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
      have hsp := x3cDisjPairs_elem_spec hcan.1 hidx
      have hw_val : base + ((w.1 - base) / block) * block + (w.1 - base) % block = w.1 := by
        have hs := Nat.div_add_mod (w.1 - base) block; rw [Nat.mul_comm] at hs; omega
      have ha_P : (⟨((x3cDisjPairs I)[(w.1 - base) / block]'hidx) / m, hsp.1⟩ : Fin m) ∈ ProtC := by
        have hadj := x3cGraph_p_adj_c hq1 hm hidx (Nat.mod_lt (w.1 - base) hB) hsp.1 (Or.inl rfl)
        exact hwadj _ (by convert hadj using 1; exact Fin.ext hw_val.symm)
      have hb_P :
          (⟨((x3cDisjPairs I)[(w.1 - base) / block]'hidx) % m, hsp.2.1⟩ : Fin m) ∈ ProtC := by
        have hadj := x3cGraph_p_adj_c hq1 hm hidx (Nat.mod_lt (w.1 - base) hB) hsp.2.1 (Or.inr rfl)
        exact hwadj _ (by convert hadj using 1; exact Fin.ext hw_val.symm)
      exact Finset.mem_biUnion.mpr ⟨⟨(w.1 - base) / block, hidx⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha_P, hb_P⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwbase, rfl⟩⟩
    calc pVertsProt.card
        ≤ (goodIdxs.biUnion (fun idx ↦ pVertsOfIdx I idx.1)).card := Finset.card_le_card hsub
      _ ≤ ∑ idx ∈ goodIdxs, (pVertsOfIdx I idx.1).card := Finset.card_biUnion_le
      _ ≤ ∑ _ ∈ goodIdxs, block := Finset.sum_le_sum fun idx _ ↦ pVertsOfIdx_card_le I hq1 idx.1
      _ = goodIdxs.card * block := by simp
      _ ≤ goodPairs.card * block := Nat.mul_le_mul_right block hgoodIdxs_le
  have hProtC_le_q : ProtC.card ≤ q := by
    have hsub : ((ProtC.image cVert : Finset (Fin (x3cNumVerts I))) :
        Set (Fin (x3cNumVerts I))) ⊆ (s q).prot := fun v hv ↦ by
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hv) with ⟨j, hj, rfl⟩
      exact (Finset.mem_filter.mp hj).2
    have hcard := Set.ncard_le_ncard hsub
      (playPyro_prot_finite_and_ncard_le (x3cGraph I) 1 r σ τ₀ q).1
    rw [Set.ncard_coe_finset, Finset.card_image_of_injective _ hcVert_inj] at hcard
    exact hcard.trans (by simpa using (playPyro_prot_finite_and_ncard_le (x3cGraph I) 1 r σ τ₀ q).2)
  have hsaved_le : q + Nat.choose q 2 * block ≤ (q + m) + goodPairs.card * block := by
    have hqm_fin : ((s (q + m)).prot ∪ (pVertsProt : Set (Fin (x3cNumVerts I)))).Finite :=
      (playPyro_prot_finite_and_ncard_le (x3cGraph I) 1 r σ τ₀ (q + m)).1.union (Set.toFinite _)
    have hnc := Set.ncard_le_ncard hsaved_sub hqm_fin
    have huni := Set.ncard_union_le (s (q + m)).prot (pVertsProt : Set (Fin (x3cNumVerts I)))
    rw [Set.ncard_coe_finset] at huni
    have hprot_qm : (s (q + m)).prot.ncard ≤ q + m := by
      simpa using (playPyro_prot_finite_and_ncard_le (x3cGraph I) 1 r σ τ₀ (q + m)).2
    omega
  have hgood_ge : Nat.choose q 2 ≤ goodPairs.card := by
    by_contra hlt_good
    have hmul := Nat.mul_le_mul_right block (by omega : goodPairs.card + 1 ≤ Nat.choose q 2)
    rw [Nat.add_one_mul] at hmul
    omega
  have hProtC_eq_q : ProtC.card = q := by
    by_contra hne
    have hch_le : Nat.choose ProtC.card 2 ≤ Nat.choose (q - 1) 2 :=
      Nat.choose_le_choose 2 (by omega)
    have hgood_le : goodPairs.card ≤ Nat.choose ProtC.card 2 := by
      simpa using Finset.card_le_card (Finset.filter_subset _ (ProtC.powersetCard 2))
    have hpas : Nat.choose (q - 1) 2 + (q - 1) = Nat.choose q 2 := by
      conv_rhs => rw [show q = (q - 1) + 1 by omega]
      rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.add_comm]
    omega
  have hgood_eq : goodPairs = ProtC.powersetCard 2 := by
    apply Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
    rw [Finset.card_powersetCard, hProtC_eq_q]
    exact hgood_ge
  have hProtC_disj : ∀ a ∈ ProtC, ∀ b ∈ ProtC, a ≠ b →
      Disjoint ((I.triples[a.1]'a.2).toFinset I.numElts)
        ((I.triples[b.1]'b.2).toFinset I.numElts) := by
    intro a ha b hb hab
    have hmem : ({a, b} : Finset (Fin m)) ∈ goodPairs := by
      rw [hgood_eq, Finset.mem_powersetCard]
      refine ⟨fun z hz ↦ ?_, Finset.card_pair hab⟩
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact ha
      · exact (Finset.mem_singleton.mp hz) ▸ hb
    exact (x3cPairDisjBool_iff hcan.1 a.2 b.2).mp
      ((Finset.mem_filter.mp hmem).2 a (by simp) b (by simp) hab)
  let toTripleSet : Fin m → Finset (Fin I.numElts) :=
    fun j ↦ (I.triples[j.1]'j.2).toFinset I.numElts
  have htoTriple_inj : Function.Injective toTripleSet := fun a b hab ↦ Fin.ext
    ((List.Nodup.getElem_inj_iff hcan.nodup_triples).mp
      (ExactThreeCoverTriple.toFinset_injOn_wellFormed I.numElts
        (hcan.1.2 _ (List.getElem_mem a.2)) (hcan.1.2 _ (List.getElem_mem b.2)) hab))
  let C : Finset (Finset (Fin I.numElts)) := ProtC.image toTripleSet
  have hdisj_C : (C : Set (Finset (Fin I.numElts))).PairwiseDisjoint id := by
    intro S₁ hS₁ S₂ hS₂ hne
    rcases Finset.mem_image.mp hS₁ with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp hS₂ with ⟨b, hb, rfl⟩
    exact hProtC_disj a ha b hb (fun hab ↦ hne (congrArg toTripleSet hab))
  refine ⟨C, (ExactThreeCoverInstance.isExactCover_iff_pairwiseDisjoint_biUnion I C).mpr
    ⟨fun S hS ↦ ?_, hdisj_C, Finset.eq_univ_of_card _ ?_⟩⟩
  · rcases Finset.mem_image.mp hS with ⟨j, _, rfl⟩
    exact ExactThreeCoverInstance.mem_collection_iff.mpr ⟨_, List.getElem_mem j.2, rfl⟩
  · rw [Finset.card_biUnion (fun S₁ h₁ S₂ h₂ hne ↦ hdisj_C h₁ h₂ hne)]
    simp only [id_eq]
    have hsum : ∑ S ∈ C, S.card = ∑ _ ∈ C, 3 := Finset.sum_congr rfl fun S hS ↦ by
      rcases Finset.mem_image.mp hS with ⟨j, _, rfl⟩
      exact ExactThreeCoverTriple.card_toFinset_of_wellFormed (hcan.1.2 _ (List.getElem_mem j.2))
    rw [hsum, Finset.sum_const, smul_eq_mul, Finset.card_image_of_injective _ htoTriple_inj,
      hProtC_eq_q, Fintype.card_fin]
    omega

/-- Exact soundness and completeness of the X3C-to-PYRO reduction against
`bipartitePyroLanguage`. -/
theorem x3cToPyro_mem_iff (I : ExactThreeCoverInstance) :
    x3cToPyro I ∈ bipartitePyroLanguage ↔ I ∈ canonicalExactThreeCoverLanguage := by
  rw [mem_bipartitePyroLanguage_iff, and_iff_right (x3cToPyro_isBipartite I),
    mem_canonicalExactThreeCoverLanguage_iff]
  by_cases hcan : I.IsCanonical
  · by_cases hn0 : I.numElts = 0
    · have heq : x3cToPyro I = yesWitnessBipartitePyro := by
        simp only [x3cToPyro_def, yesWitnessBipartitePyro, hcan, not_true_eq_false, ↓reduceIte, hn0]
      rw [heq]
      refine ⟨fun _ ↦ ⟨hcan, ∅, fun S hS ↦ by simp at hS, fun x ↦ ?_⟩,
        fun _ ↦ bipartitePyroLanguage_subset yesWitnessBipartitePyro_mem⟩
      have hx := x.2; omega
    · by_cases hm : I.triples.length < I.numElts / 3
      · have heq : x3cToPyro I = noWitnessBipartitePyro := by
          simp only [x3cToPyro_def, noWitnessBipartitePyro, hcan, not_true_eq_false, ↓reduceIte,
            hn0, hm]
        rw [heq]
        refine ⟨fun h ↦ (noWitnessBipartitePyro_not_mem_pyro h).elim, fun ⟨_, C, hC⟩ ↦ ?_⟩
        have hcard := hcan.1.card_cover_mul_three hC
        have hle := Finset.card_le_card hC.1
        rw [hcan.card_collection] at hle
        omega
      · have heq : x3cToPyro I = ((⟨x3cNumVerts I, x3cGraph I⟩, 0),
            I.numElts / 3 + Nat.choose (I.numElts / 3) 2 * (9 * (I.numElts / 3) ^ 4)) := by
          simp only [x3cToPyro_def, hcan, not_true_eq_false, ↓reduceIte, hn0, hm]
        rw [heq, mem_pyroLanguage_iff]
        have hpos : 0 < I.numElts := Nat.pos_of_ne_zero hn0
        have hmq : I.numElts / 3 ≤ I.triples.length := Nat.le_of_not_lt hm
        have hdvd : 3 ∣ I.numElts := hcan.1.1
        have hq1 : 1 ≤ I.numElts / 3 := by omega
        constructor
        · rintro ⟨_, _, hmsv⟩
          exact ⟨hcan, le_msvPyro_imp_hasExactCover hcan hpos hmq hmsv⟩
        · rintro ⟨_, hcov⟩
          refine ⟨by dsimp [x3cNumVerts]; omega, by omega,
            hasExactCover_imp_le_msvPyro hcan hpos hmq hcov⟩
  · have heq : x3cToPyro I = noWitnessBipartitePyro := by
      simp only [x3cToPyro_def, noWitnessBipartitePyro, hcan, not_false_eq_true, ↓reduceIte]
    rw [heq]
    exact ⟨fun h ↦ (noWitnessBipartitePyro_not_mem_pyro h).elim, fun h ↦ (hcan h.1).elim⟩

/-- Exact soundness and completeness of the X3C-to-PYRO reduction against `pyroLanguage`. -/
theorem x3cToPyro_mem_pyro_iff (I : ExactThreeCoverInstance) :
    x3cToPyro I ∈ pyroLanguage ↔ I ∈ canonicalExactThreeCoverLanguage :=
  ⟨fun hpy ↦ (x3cToPyro_mem_iff I).mp ⟨x3cToPyro_isBipartite I, hpy⟩,
    fun h ↦ ((x3cToPyro_mem_iff I).mpr h).2⟩

end Papers.arxiv_2108_00101
