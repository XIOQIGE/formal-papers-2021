module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Andreas F. Holmsen, "On a transversal theorem of Montejano and Karasev" (published as "Some New
Results on Geometric Transversals", Discrete & Computational Geometry, 2023), arXiv:2112.07907,
https://arxiv.org/abs/2112.07907, DOI https://doi.org/10.1007/s00454-023-00573-2. Original
paper copyright (c) 2021-2023 Andreas F. Holmsen, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5,
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import PaperLib.Topology.BorsukUlam.OctahedralTucker
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.AlgebraicTopology.SimplicialComplex.OrderComplex
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Map

import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Coordinates
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Finite

/-!
# Simplicial Join Complex of Proper Subset Chains and Equivariant Borsuk–Ulam Zero

This module constructs the simplicial complex $K = K_1 * \dots * K_n$ used in Section 4 of
Andreas F. Holmsen, *On a transversal theorem of Montejano and Karasev* (`arXiv:2112.07907`):
each block $K_i$ is the order complex of nonempty proper subsets of $\mathrm{Fin}\,(k_i + 2)$
with complement involution $\upsilon_i(\sigma) = \sigma^c$, and $K$ is their simplicial join with
the free involution $\upsilon\langle i, \sigma\rangle = \langle i, \sigma^c\rangle$.

Using explicit tent-threshold weights
`w ⟨i, σ⟩ z = max 0 (σ.val.inf' _ (z i) - σ.valᶜ.sup' _ (z i))` on the zero-sum space
`{z : ∀ i, Fin (k i + 2) → ℝ | ∀ i, ∑ r, z i r = 0}`
(of dimension `∑ i, (k i + 1) = n + ∑ i, k i`) together with
`exists_zero_of_continuous_odd_sphere_finrank`, we prove directly under standard Lean axioms
that every equivariant vertex map $f(\upsilon v) = -f(v)$ into a finite-dimensional real normed
space $E$ of dimension at most $n + \sum_i k_i - 1$ admits a maximal simplex $S$ of $K$ whose
affine extension image contains $0 \in \mathrm{convexHull}\,\mathbb{R}\,(f '' S)$.

## Main declarations

- `Papers.arxiv_2112_07907.ProperSubset`: nonempty proper subsets of `Fin (k + 2)` with partial
  order `⊆`, complement involution `Papers.arxiv_2112_07907.ProperSubset.complement`, and
  `blockComplex`.
- `Papers.arxiv_2112_07907.joinComplex`, `Papers.arxiv_2112_07907.joinInvolution`: the join
  complex `K` on `Σ i, ProperSubset (k i)` and its fixed-point-free order-reversing simplicial
  involution.
- `Papers.arxiv_2112_07907.affineExtension`: the continuous affine extension of a vertex map
  `f : (Σ i, ProperSubset (k i)) → E` on `Realization (joinComplex k)`.
- `Papers.arxiv_2112_07907.zeroSumSpace` and `Papers.arxiv_2112_07907.finrank_zeroSumSpace`:
  the zero-sum product Euclidean space of dimension `n + ∑ i, k i`.
- `Papers.arxiv_2112_07907.tentWeight` and `Papers.arxiv_2112_07907.tentRealization`: the
  continuous equivariant map from the unit sphere of `zeroSumSpace k` into
  `Realization (joinComplex k)`.
- `Papers.arxiv_2112_07907.exists_zero_mem_convexHull_simplex_of_equivariant`,
  `Papers.arxiv_2112_07907.exists_zero_mem_convexHull_maximalSimplex_of_equivariant`, and
  `Papers.arxiv_2112_07907.exists_zero_mem_convexHull_maximalSimplex_of_equivariant_module`:
  the Borsuk–Ulam zero claim on `joinComplex k`, yielding a face (and maximal face) whose image
  convex hull contains `0`.

## Source correspondence

Source: `main.tex`, Section 4 (`\section{Proof of Theorem ...}`,
lines 198--245):

- Lines 199--205 ($K_i$ and complement involution $\upsilon_i$):
  `Papers.arxiv_2112_07907.ProperSubset`,
  `Papers.arxiv_2112_07907.ProperSubset.complement`,
  `Papers.arxiv_2112_07907.blockComplex`.
- Lines 215--221 (join $K = K_1 * \dots * K_n$, involution $\upsilon$, affine extension $\hat{f}$,
  and Claim $0 \in \hat{f}(S)$): `Papers.arxiv_2112_07907.joinComplex`,
  `Papers.arxiv_2112_07907.joinInvolution`, `Papers.arxiv_2112_07907.affineExtension`,
  `Papers.arxiv_2112_07907.exists_zero_mem_convexHull_simplex_of_equivariant`,
  `Papers.arxiv_2112_07907.exists_zero_mem_convexHull_maximalSimplex_of_equivariant`.
- Lines 225--234 (maximal simplices as $n$ chains of cardinalities $1, \dots, k_i + 1$):
  `Papers.arxiv_2112_07907.IsMaximalSimplex`,
  `Papers.arxiv_2112_07907.exists_maximal_chain_extension`,
  `Papers.arxiv_2112_07907.maximal_chain_card`,
  `Papers.arxiv_2112_07907.maximal_chain_singletons`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2112_07907

open AbstractSimplicialComplex Finset Set

section ProperSubset

/-- A nonempty proper subset of `Fin (k + 2)`. -/
@[ext]
structure ProperSubset (k : ℕ) where
  /-- The underlying finite subset of `Fin (k + 2)`. -/
  val : Finset (Fin (k + 2))
  /-- Nonemptiness of the subset. -/
  nonempty : val.Nonempty
  /-- Properness of the subset (`val ≠ Finset.univ`). -/
  ne_univ : val ≠ Finset.univ
  deriving DecidableEq

namespace ProperSubset

variable {k : ℕ}

instance : Fintype (ProperSubset k) :=
  Fintype.ofEquiv
    {σ : Finset (Fin (k + 2)) // σ.Nonempty ∧ σ ≠ Finset.univ}
    { toFun := fun σ ↦ ⟨σ.1, σ.2.1, σ.2.2⟩
      invFun := fun σ ↦ ⟨σ.val, σ.nonempty, σ.ne_univ⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

instance : PartialOrder (ProperSubset k) where
  le σ τ := σ.val ⊆ τ.val
  le_refl _ := Finset.Subset.rfl
  le_trans _ _ _ h₁ h₂ := h₁.trans h₂
  le_antisymm _ _ h₁ h₂ := ProperSubset.ext (Finset.Subset.antisymm h₁ h₂)

/-- Definitional unfolding of `≤` on `ProperSubset k`. -/
theorem le_def (σ τ : ProperSubset k) : (σ ≤ τ) = (σ.val ⊆ τ.val) :=
  rfl

/-- Characterization of `≤` on `ProperSubset k`. -/
@[simp, grind =]
theorem le_iff (σ τ : ProperSubset k) : σ ≤ τ ↔ σ.val ⊆ τ.val :=
  Iff.rfl

/-- Characterization of `<` on `ProperSubset k`. -/
@[simp, grind =]
theorem lt_iff (σ τ : ProperSubset k) : σ < τ ↔ σ.val ⊂ τ.val := by
  rw [lt_iff_le_and_ne, le_iff, Finset.ssubset_iff_subset_ne, ne_eq, ProperSubset.ext_iff]

/-- The cardinality of `σ : ProperSubset k` satisfies `1 ≤ σ.val.card` and `σ.val.card ≤ k + 1`.
-/
theorem card_bounds (σ : ProperSubset k) : 1 ≤ σ.val.card ∧ σ.val.card ≤ k + 1 := by
  refine ⟨Finset.card_pos.mpr σ.nonempty, ?_⟩
  have hss : σ.val ⊂ Finset.univ := Finset.ssubset_univ_iff.mpr σ.ne_univ
  have hlt := Finset.card_lt_card hss
  rw [Finset.card_univ, Fintype.card_fin] at hlt
  omega

/-- The complement of a nonempty proper subset of `Fin (k + 2)` is again a nonempty proper
subset. -/
def complement (σ : ProperSubset k) : ProperSubset k where
  val := σ.valᶜ
  nonempty := by
    obtain ⟨r, hr⟩ := Finset.exists_of_ssubset (Finset.ssubset_univ_iff.mpr σ.ne_univ)
    exact ⟨r, Finset.mem_compl.mpr hr.2⟩
  ne_univ := by
    intro h
    obtain ⟨r, hr⟩ := σ.nonempty
    have hmem : r ∈ σ.valᶜ := h.symm ▸ Finset.mem_univ r
    exact (Finset.mem_compl.mp hmem) hr

/-- Definitional unfolding of `ProperSubset.complement`. -/
theorem complement_def (σ : ProperSubset k) : (complement σ).val = σ.valᶜ :=
  rfl

@[simp, grind =]
theorem val_complement (σ : ProperSubset k) : (complement σ).val = σ.valᶜ :=
  rfl

@[simp, grind =]
theorem complement_complement (σ : ProperSubset k) : complement (complement σ) = σ :=
  ProperSubset.ext (compl_compl σ.val)

/-- Every nonempty proper subset is distinct from its complement. -/
theorem complement_ne (σ : ProperSubset k) : complement σ ≠ σ := by
  intro h
  obtain ⟨r, hr⟩ := σ.nonempty
  have hmem : r ∈ (complement σ).val := by
    rw [h]
    exact hr
  exact (Finset.mem_compl.mp hmem) hr

/-- Taking complements reverses inclusion on `ProperSubset k`. -/
theorem complement_le_complement_iff (σ τ : ProperSubset k) :
    complement σ ≤ complement τ ↔ τ ≤ σ := by
  simp only [le_iff, val_complement, Finset.compl_subset_compl]

/-- A chain of `ProperSubset k` elements has cardinality at most `k + 1`. -/
theorem card_chain_le {C : Finset (ProperSubset k)}
    (hC : IsChain (· ≤ ·) (C : Set (ProperSubset k))) : C.card ≤ k + 1 := by
  have hinj : Set.InjOn (fun σ : ProperSubset k ↦ σ.val.card) (C : Set (ProperSubset k)) := by
    intro σ hσ τ hτ hcard
    apply ProperSubset.ext
    rcases hC.total hσ hτ with hle | hle
    · exact Finset.eq_of_subset_of_card_le hle hcard.ge
    · exact (Finset.eq_of_subset_of_card_le hle hcard.le).symm
  have hmaps : ∀ σ ∈ C, σ.val.card ∈ Finset.Icc 1 (k + 1) := fun σ _ ↦
    Finset.mem_Icc.mpr (card_bounds σ)
  calc
    C.card ≤ (Finset.Icc 1 (k + 1)).card := Finset.card_le_card_of_injOn _ hmaps hinj
    _ = k + 1 := by simp

end ProperSubset

/-- The order complex `K_i` of nonempty proper subsets of `Fin (k + 2)`. -/
noncomputable def blockComplex (k : ℕ) : AbstractSimplicialComplex (ProperSubset k) :=
  TauCeti.AbstractSimplicialComplex.orderComplex (ProperSubset k)

/-- Definitional unfolding of `blockComplex`. -/
theorem blockComplex_def (k : ℕ) :
    blockComplex k = TauCeti.AbstractSimplicialComplex.orderComplex (ProperSubset k) :=
  rfl

@[simp, grind =]
theorem mem_blockComplex_iff {k : ℕ} {C : Finset (ProperSubset k)} :
    C ∈ blockComplex k ↔ C.Nonempty ∧ IsChain (· ≤ ·) (C : Set (ProperSubset k)) :=
  TauCeti.AbstractSimplicialComplex.mem_orderComplex_iff

end ProperSubset

section JoinComplex

/-- The join complex `K = K_1 * ... * K_n` on vertex type `Σ i, ProperSubset (k i)`, whose faces
are nonempty finite sets `S` such that each nonempty fiber `{σ | ⟨i, σ⟩ ∈ S}` is a chain. -/
def joinComplex {n : ℕ} (k : Fin n → ℕ) :
    AbstractSimplicialComplex (Σ i, ProperSubset (k i)) where
  faces := {S | S.Nonempty ∧
    ∀ i : Fin n, IsChain (· ≤ ·) {σ : ProperSubset (k i) | (⟨i, σ⟩ : Σ j, ProperSubset (k j)) ∈ S}}
  isRelLowerSet_faces := by
    rintro S ⟨hSne, hSch⟩
    refine ⟨hSne, fun {T} hTS hTne ↦ ⟨hTne, fun i ↦ ?_⟩⟩
    exact (hSch i).mono fun σ hσ ↦ hTS hσ
  singleton_mem v := by
    refine ⟨Finset.singleton_nonempty v, fun i ↦ ?_⟩
    intro σ hσ τ hτ hne
    simp only [Set.mem_ofPred_eq, Finset.mem_singleton] at hσ hτ
    rcases v with ⟨j, ρ⟩
    have hij : i = j := congrArg Sigma.fst hσ
    subst hij
    have h1 : σ = ρ := eq_of_heq (Sigma.ext_iff.mp hσ).2
    have h2 : τ = ρ := eq_of_heq (Sigma.ext_iff.mp hτ).2
    exact absurd (h1.trans h2.symm) hne

/-- Definitional unfolding of `joinComplex`. -/
theorem joinComplex_def {n : ℕ} (k : Fin n → ℕ) :
    (joinComplex k).faces = {S | S.Nonempty ∧
      ∀ i : Fin n, IsChain (· ≤ ·) {σ : ProperSubset (k i) |
        (⟨i, σ⟩ : Σ j, ProperSubset (k j)) ∈ S}} :=
  rfl

/-- Characterization of faces of `joinComplex k`. -/
@[simp, grind =]
theorem mem_joinComplex_iff {n : ℕ} {k : Fin n → ℕ}
    {S : Finset (Σ i, ProperSubset (k i))} :
    S ∈ joinComplex k ↔ S.Nonempty ∧
      ∀ i : Fin n, IsChain (· ≤ ·) {σ : ProperSubset (k i) |
        (⟨i, σ⟩ : Σ j, ProperSubset (k j)) ∈ S} :=
  Iff.rfl

/-- The `i`-th fiber finset of a face `S` of `joinComplex k`. -/
def fiberFinset {n : ℕ} {k : Fin n → ℕ}
    (S : Finset (Σ i, ProperSubset (k i))) (i : Fin n) : Finset (ProperSubset (k i)) :=
  Finset.univ.filter fun σ ↦ (⟨i, σ⟩ : Σ j, ProperSubset (k j)) ∈ S

/-- Definitional unfolding of `fiberFinset`. -/
theorem fiberFinset_def {n : ℕ} {k : Fin n → ℕ}
    (S : Finset (Σ i, ProperSubset (k i))) (i : Fin n) :
    fiberFinset S i = Finset.univ.filter fun σ ↦ (⟨i, σ⟩ : Σ j, ProperSubset (k j)) ∈ S :=
  rfl

@[simp, grind =]
theorem mem_fiberFinset_iff {n : ℕ} {k : Fin n → ℕ}
    {S : Finset (Σ i, ProperSubset (k i))} {i : Fin n} {σ : ProperSubset (k i)} :
    σ ∈ fiberFinset S i ↔ (⟨i, σ⟩ : Σ j, ProperSubset (k j)) ∈ S := by
  simp [fiberFinset]

/-- Each `i`-th fiber finset of a face in `joinComplex k` is a chain under `⊆`. -/
theorem fiberFinset_isChain {n : ℕ} {k : Fin n → ℕ}
    {S : Finset (Σ i, ProperSubset (k i))} (hS : S ∈ joinComplex k) (i : Fin n) :
    IsChain (· ≤ ·) (fiberFinset S i : Set (ProperSubset (k i))) := by
  have hch := (mem_joinComplex_iff.mp hS).2 i
  convert hch using 1
  ext σ
  simp

/-- Each `i`-th fiber finset of a face in `joinComplex k` has cardinality at most `k i + 1`. -/
theorem fiberFinset_card_le {n : ℕ} {k : Fin n → ℕ}
    {S : Finset (Σ i, ProperSubset (k i))} (hS : S ∈ joinComplex k) (i : Fin n) :
    (fiberFinset S i).card ≤ k i + 1 :=
  ProperSubset.card_chain_le (fiberFinset_isChain hS i)

/-- Characterization of faces of `joinComplex k` in terms of `fiberFinset`. -/
theorem mem_joinComplex_iff_fiberFinset {n : ℕ} {k : Fin n → ℕ}
    {S : Finset (Σ i, ProperSubset (k i))} :
    S ∈ joinComplex k ↔
      S.Nonempty ∧ ∀ i : Fin n, IsChain (· ≤ ·) (fiberFinset S i : Set (ProperSubset (k i))) := by
  rw [mem_joinComplex_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun i ↦ ?_
  have hset : (fiberFinset S i : Set (ProperSubset (k i))) =
      {σ : ProperSubset (k i) | (⟨i, σ⟩ : Σ j, ProperSubset (k j)) ∈ S} := by
    ext σ
    simp
  rw [hset]

/-- The free simplicial involution `υ` on `joinComplex k`, taking `⟨i, σ⟩` to `⟨i, σᶜ⟩`. -/
def joinInvolution {n : ℕ} (k : Fin n → ℕ)
    (v : Σ i, ProperSubset (k i)) : Σ i, ProperSubset (k i) :=
  ⟨v.1, ProperSubset.complement v.2⟩

/-- Definitional unfolding of `joinInvolution`. -/
theorem joinInvolution_def {n : ℕ} (k : Fin n → ℕ) (v : Σ i, ProperSubset (k i)) :
    joinInvolution k v = ⟨v.1, ProperSubset.complement v.2⟩ :=
  rfl

@[simp, grind =]
theorem joinInvolution_mk {n : ℕ} (k : Fin n → ℕ) (i : Fin n) (σ : ProperSubset (k i)) :
    joinInvolution k ⟨i, σ⟩ = ⟨i, ProperSubset.complement σ⟩ :=
  rfl

@[simp, grind =]
theorem joinInvolution_involutive {n : ℕ} (k : Fin n → ℕ) (v : Σ i, ProperSubset (k i)) :
    joinInvolution k (joinInvolution k v) = v := by
  rcases v with ⟨i, σ⟩
  simp [joinInvolution]

/-- `joinInvolution k` has no fixed points. -/
theorem joinInvolution_ne {n : ℕ} (k : Fin n → ℕ) (v : Σ i, ProperSubset (k i)) :
    joinInvolution k v ≠ v := by
  rcases v with ⟨i, σ⟩
  intro h
  have hc : ProperSubset.complement σ = σ := eq_of_heq (Sigma.ext_iff.mp h).2
  exact ProperSubset.complement_ne σ hc

/-- `joinInvolution k` is injective. -/
theorem joinInvolution_injective {n : ℕ} (k : Fin n → ℕ) :
    Function.Injective (joinInvolution k) :=
  fun _ _ huv ↦ by
    have h := congrArg (joinInvolution k) huv
    simpa using h

/-- The involution `joinInvolution k` maps faces of `joinComplex k` to faces of `joinComplex k`. -/
theorem image_joinInvolution_mem {n : ℕ} {k : Fin n → ℕ}
    {S : Finset (Σ i, ProperSubset (k i))} (hS : S ∈ joinComplex k) :
    S.image (joinInvolution k) ∈ joinComplex k := by
  classical
  rw [mem_joinComplex_iff] at hS ⊢
  refine ⟨hS.1.image _, fun i σ hσ τ hτ _ ↦ ?_⟩
  simp only [Set.mem_ofPred_eq, Finset.mem_image] at hσ hτ
  obtain ⟨⟨j₁, ρ₁⟩, h₁, heq₁⟩ := hσ
  obtain ⟨⟨j₂, ρ₂⟩, h₂, heq₂⟩ := hτ
  have hj₁ : j₁ = i := congrArg Sigma.fst heq₁
  have hj₂ : j₂ = i := congrArg Sigma.fst heq₂
  subst hj₁
  subst hj₂
  have hc₁ : ProperSubset.complement ρ₁ = σ := eq_of_heq (Sigma.ext_iff.mp heq₁).2
  have hc₂ : ProperSubset.complement ρ₂ = τ := eq_of_heq (Sigma.ext_iff.mp heq₂).2
  rcases (hS.2 _).total h₁ h₂ with hle | hle
  · right
    rw [← hc₁, ← hc₂]
    exact (ProperSubset.complement_le_complement_iff _ _).mpr hle
  · left
    rw [← hc₁, ← hc₂]
    exact (ProperSubset.complement_le_complement_iff _ _).mpr hle

/-- Bundled simplicial map for `joinInvolution k`. -/
def joinInvolutionMap {n : ℕ} (k : Fin n → ℕ) :
    PreAbstractSimplicialComplex.SimplicialMap
      (joinComplex k).toPreAbstractSimplicialComplex
      (joinComplex k).toPreAbstractSimplicialComplex where
  toFun := joinInvolution k
  map_face' _ hS := image_joinInvolution_mem hS

@[simp, grind =]
theorem coe_joinInvolutionMap {n : ℕ} (k : Fin n → ℕ) :
    ⇑(joinInvolutionMap k) = joinInvolution k :=
  rfl

end JoinComplex

section MaximalSimplex

/-- A face `S ∈ joinComplex k` is **maximal** if no strictly larger finset is a face of
`joinComplex k`. -/
def IsMaximalSimplex {n : ℕ} (k : Fin n → ℕ) (S : Finset (Σ i, ProperSubset (k i))) : Prop :=
  S ∈ joinComplex k ∧ ∀ T : Finset (Σ i, ProperSubset (k i)), T ∈ joinComplex k → S ⊆ T → S = T

/-- Definitional unfolding of `IsMaximalSimplex`. -/
theorem isMaximalSimplex_def {n : ℕ} (k : Fin n → ℕ)
    (S : Finset (Σ i, ProperSubset (k i))) :
    IsMaximalSimplex k S =
      (S ∈ joinComplex k ∧ ∀ T, T ∈ joinComplex k → S ⊆ T → S = T) :=
  rfl

/-- Characterization of `IsMaximalSimplex`. -/
@[simp, grind =]
theorem isMaximalSimplex_iff {n : ℕ} {k : Fin n → ℕ}
    {S : Finset (Σ i, ProperSubset (k i))} :
    IsMaximalSimplex k S ↔ S ∈ joinComplex k ∧ ∀ T, T ∈ joinComplex k → S ⊆ T → S = T :=
  Iff.rfl

/-- Every face `S ∈ joinComplex k` is contained in a maximal face `M` of `joinComplex k`. -/
theorem exists_maximal_chain_extension {n : ℕ} {k : Fin n → ℕ}
    {S : Finset (Σ i, ProperSubset (k i))} (hS : S ∈ joinComplex k) :
    ∃ M : Finset (Σ i, ProperSubset (k i)), S ⊆ M ∧ IsMaximalSimplex k M := by
  classical
  let F : Finset (Finset (Σ i, ProperSubset (k i))) :=
    Finset.univ.filter fun T ↦ S ⊆ T ∧ T ∈ joinComplex k
  have hFne : F.Nonempty := ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ S, Finset.Subset.rfl, hS⟩⟩
  obtain ⟨M, hMF, hMmax⟩ := F.exists_max_image Finset.card hFne
  have hMF' := Finset.mem_filter.mp hMF
  refine ⟨M, hMF'.2.1, hMF'.2.2, fun T hT hMT ↦ ?_⟩
  have hTF : T ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ T, hMF'.2.1.trans hMT, hT⟩
  exact Finset.eq_of_subset_of_card_le hMT (hMmax T hTF)

private theorem insert_mem_joinComplex_of_fiber {n : ℕ} {k : Fin n → ℕ}
    {S : Finset (Σ i, ProperSubset (k i))} (hS : S ∈ joinComplex k)
    {i : Fin n} {ρ : ProperSubset (k i)}
    (hch : ∀ σ ∈ fiberFinset S i, σ ≤ ρ ∨ ρ ≤ σ) :
    insert (⟨i, ρ⟩ : Σ j, ProperSubset (k j)) S ∈ joinComplex k := by
  rw [mem_joinComplex_iff_fiberFinset]
  refine ⟨Finset.insert_nonempty _ _, fun j ↦ ?_⟩
  by_cases hj : j = i
  · subst hj
    intro σ hσ τ hτ _
    simp only [Finset.mem_coe, mem_fiberFinset_iff, Finset.mem_insert] at hσ hτ
    rcases hσ with hσ | hσ <;> rcases hτ with hτ | hτ
    · have h1 : σ = ρ := eq_of_heq (Sigma.ext_iff.mp hσ).2
      have h2 : τ = ρ := eq_of_heq (Sigma.ext_iff.mp hτ).2
      left; rw [h1, h2]
    · have h1 : σ = ρ := eq_of_heq (Sigma.ext_iff.mp hσ).2
      rw [h1]
      exact (hch τ (mem_fiberFinset_iff.mpr hτ)).symm
    · have h2 : τ = ρ := eq_of_heq (Sigma.ext_iff.mp hτ).2
      rw [h2]
      exact hch σ (mem_fiberFinset_iff.mpr hσ)
    · exact (fiberFinset_isChain hS j).total (mem_fiberFinset_iff.mpr hσ)
        (mem_fiberFinset_iff.mpr hτ)
  · intro σ hσ τ hτ _
    simp only [Finset.mem_coe, mem_fiberFinset_iff, Finset.mem_insert] at hσ hτ
    rcases hσ with hσ | hσ
    · exact absurd (congrArg Sigma.fst hσ).symm (Ne.symm hj)
    rcases hτ with hτ | hτ
    · exact absurd (congrArg Sigma.fst hτ).symm (Ne.symm hj)
    exact (fiberFinset_isChain hS j).total (mem_fiberFinset_iff.mpr hσ)
      (mem_fiberFinset_iff.mpr hτ)

private theorem exists_subset_of_missing_card_in_chain {k : ℕ}
    {C : Finset (ProperSubset k)} (hC : IsChain (· ≤ ·) (C : Set (ProperSubset k)))
    {m : ℕ} (hm₁ : 1 ≤ m) (hm₂ : m ≤ k + 1)
    (hmiss : ∀ σ ∈ C, σ.val.card ≠ m) :
    ∃ ρ : ProperSubset k, ρ.val.card = m ∧ ∀ σ ∈ C, σ ≤ ρ ∨ ρ ≤ σ := by
  classical
  let L := C.filter fun σ ↦ σ.val.card < m
  let U := C.filter fun σ ↦ m < σ.val.card
  have hLU : ∀ l ∈ L, ∀ u ∈ U, l ≤ u := by
    intro l hl u hu
    have hl' := Finset.mem_filter.mp hl
    have hu' := Finset.mem_filter.mp hu
    rcases hC.total hl'.1 hu'.1 with hle | hle
    · exact hle
    · have hc := Finset.card_le_card hle
      omega
  have hex_lt : ∃ A : Finset (Fin (k + 2)),
      (∀ l ∈ L, l.val ⊆ A) ∧ (∀ u ∈ U, A ⊆ u.val) ∧ A.card = m := by
    have hl_le : ∀ l ∈ L, ∀ l₀ ∈ L, (∀ x ∈ L, x.val.card ≤ l₀.val.card) → l.val ⊆ l₀.val := by
      intro l hl l₀ hl₀ hl₀max
      rcases hC.total (Finset.mem_filter.mp hl).1 (Finset.mem_filter.mp hl₀).1 with h | h
      · exact h
      · exact (Finset.eq_of_subset_of_card_le h (hl₀max l hl)).symm.subset
    have hu_le : ∀ u ∈ U, ∀ u₀ ∈ U, (∀ x ∈ U, u₀.val.card ≤ x.val.card) → u₀.val ⊆ u.val := by
      intro u hu u₀ hu₀ hu₀min
      rcases hC.total (Finset.mem_filter.mp hu₀).1 (Finset.mem_filter.mp hu).1 with h | h
      · exact h
      · exact (Finset.eq_of_subset_of_card_le h (hu₀min u hu)).symm.subset
    by_cases hL : L.Nonempty <;> by_cases hU : U.Nonempty
    · obtain ⟨l₀, hl₀, hl₀_max⟩ := L.exists_max_image (fun σ ↦ σ.val.card) hL
      obtain ⟨u₀, hu₀, hu₀_min⟩ := U.exists_min_image (fun σ ↦ σ.val.card) hU
      have hlu : l₀.val ⊆ u₀.val := hLU l₀ hl₀ u₀ hu₀
      have hl₀c : l₀.val.card < m := (Finset.mem_filter.mp hl₀).2
      have hu₀c : m < u₀.val.card := (Finset.mem_filter.mp hu₀).2
      obtain ⟨D, hDu, hDcard⟩ := Finset.exists_subset_card_eq (s := u₀.val \ l₀.val)
        (n := m - l₀.val.card) (by rw [Finset.card_sdiff_of_subset hlu]; omega)
      have hdisj : Disjoint l₀.val D := Finset.disjoint_left.mpr fun x hxl hxD ↦
        (Finset.mem_sdiff.mp (hDu hxD)).2 hxl
      refine ⟨l₀.val ∪ D, fun l hl ↦ (hl_le l hl l₀ hl₀ hl₀_max).trans Finset.subset_union_left,
        fun u hu ↦ (Finset.union_subset hlu (hDu.trans Finset.sdiff_subset)).trans
          (hu_le u hu u₀ hu₀ hu₀_min),
        by rw [Finset.card_union_of_disjoint hdisj, hDcard]; omega⟩
    · obtain ⟨l₀, hl₀, hl₀_max⟩ := L.exists_max_image (fun σ ↦ σ.val.card) hL
      have hl₀c : l₀.val.card < m := (Finset.mem_filter.mp hl₀).2
      obtain ⟨D, hDu, hDcard⟩ := Finset.exists_subset_card_eq (s := Finset.univ \ l₀.val)
        (n := m - l₀.val.card) (by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
            Fintype.card_fin]
          omega)
      have hdisj : Disjoint l₀.val D := Finset.disjoint_left.mpr fun x hxl hxD ↦
        (Finset.mem_sdiff.mp (hDu hxD)).2 hxl
      refine ⟨l₀.val ∪ D, fun l hl ↦ (hl_le l hl l₀ hl₀ hl₀_max).trans Finset.subset_union_left,
        fun u hu ↦ absurd ⟨u, hu⟩ hU,
        by rw [Finset.card_union_of_disjoint hdisj, hDcard]; omega⟩
    · obtain ⟨u₀, hu₀, hu₀_min⟩ := U.exists_min_image (fun σ ↦ σ.val.card) hU
      have hu₀c : m < u₀.val.card := (Finset.mem_filter.mp hu₀).2
      obtain ⟨A, hAu₀, hAcard⟩ := Finset.exists_subset_card_eq (s := u₀.val) (n := m) hu₀c.le
      exact ⟨A, fun l hl ↦ absurd ⟨l, hl⟩ hL, fun u hu ↦ hAu₀.trans (hu_le u hu u₀ hu₀ hu₀_min),
        hAcard⟩
    · obtain ⟨A, _, hAcard⟩ := Finset.exists_subset_card_eq
        (s := (Finset.univ : Finset (Fin (k + 2))))
        (n := m) (by rw [Finset.card_univ, Fintype.card_fin]; omega)
      exact ⟨A, fun l hl ↦ absurd ⟨l, hl⟩ hL, fun u hu ↦ absurd ⟨u, hu⟩ hU, hAcard⟩
  obtain ⟨A, hLA, hAU, hAcard⟩ := hex_lt
  have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
  have hAnu : A ≠ Finset.univ := fun h ↦ by
    have := congrArg Finset.card h
    rw [hAcard, Finset.card_univ, Fintype.card_fin] at this
    omega
  refine ⟨⟨A, hAne, hAnu⟩, hAcard, fun σ hσ ↦ ?_⟩
  rcases lt_trichotomy σ.val.card m with hlt | heq | hgt
  · exact Or.inl (hLA σ (Finset.mem_filter.mpr ⟨hσ, hlt⟩))
  · exact absurd heq (hmiss σ hσ)
  · exact Or.inr (hAU σ (Finset.mem_filter.mpr ⟨hσ, hgt⟩))

/-- In any maximal simplex `M` of `joinComplex k`, every `i`-th fiber has cardinality `k i + 1`,
and every size `1 ≤ m ≤ k i + 1` is realized by a unique element of `fiberFinset M i`. -/
theorem maximal_chain_card {n : ℕ} {k : Fin n → ℕ}
    {M : Finset (Σ i, ProperSubset (k i))} (hM : IsMaximalSimplex k M) (i : Fin n) :
    (fiberFinset M i).card = k i + 1 ∧
      ∀ m : ℕ, 1 ≤ m → m ≤ k i + 1 → ∃ σ ∈ fiberFinset M i, σ.val.card = m := by
  have hex : ∀ m : ℕ, 1 ≤ m → m ≤ k i + 1 → ∃ σ ∈ fiberFinset M i, σ.val.card = m := by
    intro m hm₁ hm₂
    by_contra hmiss
    push Not at hmiss
    obtain ⟨ρ, hρcard, hρch⟩ :=
      exists_subset_of_missing_card_in_chain (fiberFinset_isChain hM.1 i) hm₁ hm₂ hmiss
    have hT := insert_mem_joinComplex_of_fiber hM.1 hρch
    have heq := hM.2 _ hT (Finset.subset_insert _ M)
    have hmem : (⟨i, ρ⟩ : Σ j, ProperSubset (k j)) ∈ M := by
      rw [heq]
      exact Finset.mem_insert_self _ M
    exact hmiss ρ (mem_fiberFinset_iff.mpr hmem) hρcard
  refine ⟨le_antisymm (fiberFinset_card_le hM.1 i) ?_, hex⟩
  choose g hgmem hgcard using hex
  let g' : ℕ → ProperSubset (k i) := fun m ↦
    if hm : 1 ≤ m ∧ m ≤ k i + 1 then g m hm.1 hm.2 else
      ⟨{0}, Finset.singleton_nonempty _, fun h ↦ by
        have hc := congrArg Finset.card h; simp at hc⟩
  calc
    k i + 1 = (Finset.Icc 1 (k i + 1)).card := by simp
    _ ≤ (fiberFinset M i).card := by
      refine Finset.card_le_card_of_injOn g' (fun m hm ↦ ?_) (fun m₁ hm₁ m₂ hm₂ h ↦ ?_)
      · obtain ⟨hm₁, hm₂⟩ := Finset.mem_Icc.mp hm
        simp only [g', dite_eq_left (And.intro hm₁ hm₂)]
        exact hgmem m hm₁ hm₂
      · obtain ⟨hm₁₁, hm₁₂⟩ := Finset.mem_Icc.mp hm₁
        obtain ⟨hm₂₁, hm₂₂⟩ := Finset.mem_Icc.mp hm₂
        simp only [g', dite_eq_left (And.intro hm₁₁ hm₁₂),
          dite_eq_left (And.intro hm₂₁ hm₂₂)] at h
        rw [← hgcard m₁ hm₁₁ hm₁₂, ← hgcard m₂ hm₂₁ hm₂₂, h]

/-- In any maximal simplex `M` of `joinComplex k`, every `i`-th fiber has a minimum element
`σ_min` of cardinality `1` (hence `{c i}`) and a maximum element `σ_max` of cardinality `k i + 1`
(whose complement is `{d i}`), with `σ_min ≤ σ ≤ σ_max` for all `σ ∈ fiberFinset M i` and
`c i ≠ d i`. -/
theorem maximal_chain_singletons {n : ℕ} {k : Fin n → ℕ}
    {M : Finset (Σ i, ProperSubset (k i))} (hM : IsMaximalSimplex k M) (i : Fin n) :
    ∃ (c d : Fin (k i + 2)) (σ_min σ_max : ProperSubset (k i)),
      σ_min ∈ fiberFinset M i ∧ σ_max ∈ fiberFinset M i ∧
      σ_min.val = {c} ∧ (ProperSubset.complement σ_max).val = {d} ∧ c ≠ d ∧
      ∀ σ ∈ fiberFinset M i, σ_min ≤ σ ∧ σ ≤ σ_max := by
  have hm := (maximal_chain_card hM i).2
  obtain ⟨σ_min, hmin_mem, hmin_card⟩ := hm 1 le_rfl (by omega)
  obtain ⟨σ_max, hmax_mem, hmax_card⟩ := hm (k i + 1) (by omega) le_rfl
  obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hmin_card
  have hcomp_card : (ProperSubset.complement σ_max).val.card = 1 := by
    rw [ProperSubset.val_complement, Finset.card_compl, Fintype.card_fin, hmax_card]
    omega
  obtain ⟨d, hd⟩ := Finset.card_eq_one.mp hcomp_card
  have hbound : ∀ σ ∈ fiberFinset M i, σ_min ≤ σ ∧ σ ≤ σ_max := fun σ hσ ↦ by
    refine ⟨?_, ?_⟩
    · rcases (fiberFinset_isChain hM.1 i).total hmin_mem hσ with h | h
      · exact h
      · have hle := Finset.card_le_card h
        have hpos : 1 ≤ σ.val.card := σ.nonempty.card_pos
        rw [hmin_card] at hle
        exact ProperSubset.ext (Finset.eq_of_subset_of_card_le h (by omega)) |>.ge
    · rcases (fiberFinset_isChain hM.1 i).total hσ hmax_mem with h | h
      · exact h
      · have hle := Finset.card_le_card h
        rw [hmax_card] at hle
        have hle' := (σ.card_bounds).2
        exact (ProperSubset.ext (Finset.eq_of_subset_of_card_le h (by omega)).symm).le
  have hcd : c ≠ d := by
    intro heq
    have hc_mem : c ∈ σ_max.val := (hbound σ_max hmax_mem).1 (by rw [hc]; simp)
    have hd_mem : d ∈ (ProperSubset.complement σ_max).val := by rw [hd]; simp
    rw [← heq, ProperSubset.val_complement, Finset.mem_compl] at hd_mem
    exact hd_mem hc_mem
  exact ⟨c, d, σ_min, σ_max, hmin_mem, hmax_mem, hc, hd, hcd, hbound⟩

end MaximalSimplex

section AffineExtension

/-- The affine extension `f̂ : Realization (joinComplex k) → E` of a vertex map
`f : (Σ i, ProperSubset (k i)) → E`, defined by `x ↦ ∑ v ∈ x.1.support, x.1 v • f v`. -/
noncomputable def affineExtension {n : ℕ} {k : Fin n → ℕ} {E : Type*}
    [AddCommGroup E] [Module ℝ E]
    (f : (Σ i, ProperSubset (k i)) → E) (x : Realization (joinComplex k)) : E :=
  ∑ v ∈ x.1.support, x.1 v • f v

/-- Definitional unfolding of `affineExtension`. -/
theorem affineExtension_def {n : ℕ} {k : Fin n → ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : (Σ i, ProperSubset (k i)) → E) (x : Realization (joinComplex k)) :
    affineExtension f x = ∑ v ∈ x.1.support, x.1 v • f v :=
  rfl

/-- `affineExtension f x` written as a sum over all vertices (using `Fintype`). -/
theorem affineExtension_eq_sum_univ {n : ℕ} {k : Fin n → ℕ} {E : Type*}
    [AddCommGroup E] [Module ℝ E]
    (f : (Σ i, ProperSubset (k i)) → E) (x : Realization (joinComplex k)) :
    affineExtension f x = ∑ v : Σ i, ProperSubset (k i), x.1 v • f v := by
  rw [affineExtension_def]
  exact Finset.sum_subset (Finset.subset_univ _) fun v _ hv ↦ by
    simp [Finsupp.notMem_support_iff.mp hv]

/-- `affineExtension f x` belongs to `convexHull ℝ (f '' (x.1.support : Set _))`. -/
theorem affineExtension_mem_convexHull_support {n : ℕ} {k : Fin n → ℕ} {E : Type*}
    [AddCommGroup E] [Module ℝ E]
    (f : (Σ i, ProperSubset (k i)) → E) (x : Realization (joinComplex k)) :
    affineExtension f x ∈
      convexHull ℝ (f '' (x.1.support : Set (Σ i, ProperSubset (k i)))) := by
  rw [affineExtension_def]
  refine (convex_convexHull ℝ _).sum_mem ?_ ?_ ?_
  · intro v _
    exact Realization.nonneg (joinComplex k) x v
  · exact Realization.sum_eq_one (joinComplex k) x
  · intro v hv
    exact subset_convexHull ℝ _ (Set.mem_image_of_mem f (Finset.mem_coe.mpr hv))

/-- The affine extension `affineExtension f` is continuous on `Realization (joinComplex k)`. -/
theorem continuous_affineExtension {n : ℕ} {k : Fin n → ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : (Σ i, ProperSubset (k i)) → E) :
    Continuous (affineExtension f) := by
  rw [continuous_iff_faceInclusion]
  intro σ
  have hfun : (affineExtension f ∘ faceInclusion (joinComplex k) σ) =
      fun y : StandardSimplex σ.1 ↦ ∑ v : Σ i, ProperSubset (k i), y.1 v • f v := by
    funext y
    rw [Function.comp_apply, affineExtension_eq_sum_univ]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [faceInclusion_val]
  rw [hfun]
  refine continuous_finsetSum Finset.univ fun v _ ↦ ?_
  have hc : Continuous (fun y : StandardSimplex σ.1 ↦ (y.1 v : ℝ)) :=
    (continuous_apply v).comp (continuous_induced_dom : Continuous fun y : StandardSimplex σ.1 ↦
      (y.1 : (Σ i, ProperSubset (k i)) → ℝ))
  exact hc.smul continuous_const

/-- On a vertex map satisfying `f (joinInvolution k v) = -f v`, `affineExtension f` is
equivariant with respect to `joinInvolutionMap k`. -/
theorem affineExtension_joinInvolution {n : ℕ} {k : Fin n → ℕ} {E : Type*}
    [AddCommGroup E] [Module ℝ E]
    {f : (Σ i, ProperSubset (k i)) → E}
    (hf : ∀ v, f (joinInvolution k v) = -f v)
    (x : Realization (joinComplex k)) :
    affineExtension f ((joinInvolutionMap k).realizationMap x) = -affineExtension f x := by
  classical
  rw [affineExtension_eq_sum_univ, affineExtension_eq_sum_univ, ← Finset.sum_neg_distrib]
  let e : (Σ i, ProperSubset (k i)) ≃ (Σ i, ProperSubset (k i)) :=
    { toFun := joinInvolution k
      invFun := joinInvolution k
      left_inv := joinInvolution_involutive k
      right_inv := joinInvolution_involutive k }
  calc
    ∑ v : Σ i, ProperSubset (k i),
        ((joinInvolutionMap k).realizationMap x).1 v • f v
      = ∑ v : Σ i, ProperSubset (k i),
          ((joinInvolutionMap k).realizationMap x).1 (e v) • f (e v) :=
        (Fintype.sum_equiv e _ _ (fun _ ↦ rfl)).symm
    _ = ∑ v : Σ i, ProperSubset (k i), -(x.1 v • f v) := by
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        have hev : e v = joinInvolution k v := rfl
        rw [hev, PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val]
        have hmap : (Finsupp.mapDomain (joinInvolutionMap k) x.1) (joinInvolution k v) = x.1 v := by
          rw [coe_joinInvolutionMap]
          exact Finsupp.mapDomain_apply_of_injective (joinInvolution_injective k) x.1 v
        rw [hmap, hf v, smul_neg]

end AffineExtension

section BorsukUlamZero

/-- The product Euclidean space `EuclideanSpace ℝ (Σ i : Fin n, Fin (k i + 2))`. -/
abbrev AmbientCoordSpace {n : ℕ} (k : Fin n → ℕ) :=
  EuclideanSpace ℝ (Σ i : Fin n, Fin (k i + 2))

/-- The zero-sum subspace `H(k) = {z | ∀ i, ∑ r, z ⟨i, r⟩ = 0}` inside `AmbientCoordSpace k`. -/
def zeroSumSubmodule {n : ℕ} (k : Fin n → ℕ) : Submodule ℝ (AmbientCoordSpace k) where
  carrier := {z | ∀ i : Fin n, ∑ r : Fin (k i + 2), z ⟨i, r⟩ = 0}
  zero_mem' i := by simp
  add_mem' hz₁ hz₂ i := by
    simp only [PiLp.add_apply, Finset.sum_add_distrib, hz₁ i, hz₂ i, add_zero]
  smul_mem' c z hz i := by
    simp only [PiLp.smul_apply, smul_eq_mul, ← Finset.mul_sum, hz i, mul_zero]

/-- Definitional unfolding of `zeroSumSubmodule`. -/
theorem mem_zeroSumSubmodule_iff {n : ℕ} {k : Fin n → ℕ} {z : AmbientCoordSpace k} :
    z ∈ zeroSumSubmodule k ↔ ∀ i : Fin n, ∑ r : Fin (k i + 2), z ⟨i, r⟩ = 0 :=
  Iff.rfl

/-- The zero-sum Euclidean space `zeroSumSpace k` as the subtype of `zeroSumSubmodule k`. -/
abbrev zeroSumSpace {n : ℕ} (k : Fin n → ℕ) := zeroSumSubmodule k

/-- The complementary sum-coordinate map `z ↦ (fun i ↦ ∑ r, z ⟨i, r⟩)`. -/
private def blockSumLinearMap {n : ℕ} (k : Fin n → ℕ) :
    AmbientCoordSpace k →ₗ[ℝ] (Fin n → ℝ) where
  toFun z i := ∑ r : Fin (k i + 2), z ⟨i, r⟩
  map_add' z₁ z₂ := by
    ext i
    simp [Finset.sum_add_distrib]
  map_smul' c z := by
    ext i
    simp [Finset.mul_sum]

private theorem ker_blockSumLinearMap {n : ℕ} (k : Fin n → ℕ) :
    LinearMap.ker (blockSumLinearMap k) = zeroSumSubmodule k := by
  ext z
  simp [LinearMap.mem_ker, blockSumLinearMap, funext_iff, mem_zeroSumSubmodule_iff]

private theorem range_blockSumLinearMap {n : ℕ} (k : Fin n → ℕ) :
    LinearMap.range (blockSumLinearMap k) = ⊤ := by
  rw [eq_top_iff]
  intro y _
  let z : AmbientCoordSpace k := WithLp.toLp 2 (fun p : Σ i, Fin (k i + 2) ↦
    if p.2 = 0 then y p.1 else 0)
  refine ⟨z, ?_⟩
  ext i
  simp only [blockSumLinearMap, LinearMap.coe_mk, AddHom.coe_mk, z]
  rw [Finset.sum_eq_single (0 : Fin (k i + 2))]
  · simp
  · intro r _ hr
    simp [hr]
  · simp

/-- The dimension of `zeroSumSpace k` is `n + ∑ i, k i`. -/
theorem finrank_zeroSumSpace {n : ℕ} (k : Fin n → ℕ) :
    Module.finrank ℝ (zeroSumSpace k) = n + ∑ i : Fin n, k i := by
  have hrank := LinearMap.finrank_range_add_finrank_ker (blockSumLinearMap k)
  rw [range_blockSumLinearMap, ker_blockSumLinearMap, finrank_top,
    Module.finrank_pi, Fintype.card_fin] at hrank
  have hamb : Module.finrank ℝ (EuclideanSpace ℝ (Σ i : Fin n, Fin (k i + 2))) =
      n + n + ∑ i : Fin n, k i := by
    rw [finrank_euclideanSpace, Fintype.card_sigma]
    calc
      ∑ i : Fin n, Fintype.card (Fin (k i + 2)) = ∑ i : Fin n, (k i + 2) := by
        refine Finset.sum_congr rfl fun i _ ↦ Fintype.card_fin _
      _ = (∑ i : Fin n, k i) + ∑ _ : Fin n, 2 := Finset.sum_add_distrib
      _ = (∑ i : Fin n, k i) + n * 2 := by simp
      _ = n + n + ∑ i : Fin n, k i := by omega
  change Module.finrank ℝ ↥(zeroSumSubmodule k) = n + ∑ i : Fin n, k i
  change n + Module.finrank ℝ ↥(zeroSumSubmodule k) =
    Module.finrank ℝ (EuclideanSpace ℝ (Σ i : Fin n, Fin (k i + 2))) at hrank
  omega

/-- The continuous tent-threshold weight for a vertex `⟨i, σ⟩` at `z : zeroSumSpace k`:
`max 0 (inf'_{r ∈ σ} z i r - sup'_{r ∈ σᶜ} z i r)`. -/
def tentWeight {n : ℕ} {k : Fin n → ℕ}
    (v : Σ i, ProperSubset (k i)) (z : zeroSumSpace k) : ℝ :=
  max 0
    (v.2.val.inf' v.2.nonempty (fun r ↦ z.1 ⟨v.1, r⟩) -
      (ProperSubset.complement v.2).val.sup' (ProperSubset.complement v.2).nonempty
        (fun r ↦ z.1 ⟨v.1, r⟩))

/-- Definitional unfolding of `tentWeight`. -/
theorem tentWeight_def {n : ℕ} {k : Fin n → ℕ}
    (v : Σ i, ProperSubset (k i)) (z : zeroSumSpace k) :
    tentWeight v z = max 0
      (v.2.val.inf' v.2.nonempty (fun r ↦ z.1 ⟨v.1, r⟩) -
        (ProperSubset.complement v.2).val.sup' (ProperSubset.complement v.2).nonempty
          (fun r ↦ z.1 ⟨v.1, r⟩)) :=
  rfl

/-- Every tent-threshold weight is nonnegative. -/
theorem tentWeight_nonneg {n : ℕ} {k : Fin n → ℕ}
    (v : Σ i, ProperSubset (k i)) (z : zeroSumSpace k) :
    0 ≤ tentWeight v z :=
  le_max_left 0 _

/-- Continuity of `tentWeight v`. -/
theorem continuous_tentWeight {n : ℕ} {k : Fin n → ℕ}
    (v : Σ i, ProperSubset (k i)) : Continuous (tentWeight v) := by
  have hcoord : ∀ r : Fin (k v.1 + 2),
      Continuous (fun z : zeroSumSpace k ↦ z.1 ⟨v.1, r⟩) := fun r ↦
    (PiLp.continuous_apply 2 (fun _ : Σ i : Fin n, Fin (k i + 2) ↦ ℝ) ⟨v.1, r⟩).comp
      continuous_subtype_val
  exact continuous_const.max
    ((Continuous.finset_inf'_apply v.2.nonempty fun r _ ↦ hcoord r).sub
      (Continuous.finset_sup'_apply (ProperSubset.complement v.2).nonempty fun r _ ↦ hcoord r))

/-- Equivariance of `tentWeight` under `joinInvolution` and negation `-z`. -/
theorem tentWeight_joinInvolution_neg {n : ℕ} {k : Fin n → ℕ}
    (v : Σ i, ProperSubset (k i)) (z : zeroSumSpace k) :
    tentWeight (joinInvolution k v) (-z) = tentWeight v z := by
  rcases v with ⟨i, σ⟩
  simp only [tentWeight_def, joinInvolution_mk, ProperSubset.complement_complement]
  have h1 : (ProperSubset.complement σ).val.inf' (ProperSubset.complement σ).nonempty
      (fun r ↦ (-z).1 ⟨i, r⟩) =
      - ((ProperSubset.complement σ).val.sup' (ProperSubset.complement σ).nonempty
        (fun r ↦ z.1 ⟨i, r⟩)) := by
    have hcoord : ∀ r, (-z).1 ⟨i, r⟩ = -z.1 ⟨i, r⟩ := fun _ ↦ rfl
    apply le_antisymm
    · rw [le_neg, Finset.sup'_le_iff]
      intro r hr
      rw [le_neg, ← hcoord r]
      exact Finset.inf'_le (fun r ↦ (-z).1 ⟨i, r⟩) hr
    · rw [Finset.le_inf'_iff]
      intro r hr
      rw [hcoord r, neg_le, neg_neg]
      exact Finset.le_sup' (fun r ↦ z.1 ⟨i, r⟩) hr
  have h2 : σ.val.sup' σ.nonempty (fun r ↦ (-z).1 ⟨i, r⟩) =
      - (σ.val.inf' σ.nonempty (fun r ↦ z.1 ⟨i, r⟩)) := by
    have hcoord : ∀ r, (-z).1 ⟨i, r⟩ = -z.1 ⟨i, r⟩ := fun _ ↦ rfl
    apply le_antisymm
    · rw [Finset.sup'_le_iff]
      intro r hr
      rw [hcoord r, le_neg, neg_neg]
      exact Finset.inf'_le (fun r ↦ z.1 ⟨i, r⟩) hr
    · rw [neg_le, Finset.le_inf'_iff]
      intro r hr
      rw [neg_le, ← hcoord r]
      exact Finset.le_sup' (fun r ↦ (-z).1 ⟨i, r⟩) hr
  rw [h1, h2]
  ring_nf

/-- Positivity of `tentWeight ⟨i, σ⟩ z` means every value on `σ` strictly exceeds every value on
`σᶜ`. -/
theorem tentWeight_pos_iff {n : ℕ} {k : Fin n → ℕ}
    {i : Fin n} {σ : ProperSubset (k i)} {z : zeroSumSpace k} :
    0 < tentWeight ⟨i, σ⟩ z ↔
      (ProperSubset.complement σ).val.sup' (ProperSubset.complement σ).nonempty
        (fun r ↦ z.1 ⟨i, r⟩) <
      σ.val.inf' σ.nonempty (fun r ↦ z.1 ⟨i, r⟩) := by
  simp only [tentWeight_def, lt_max_iff, lt_self_iff_false, false_or, sub_pos]

/-- Two vertices `⟨i, σ⟩` and `⟨i, τ⟩` with positive `tentWeight` at the same `z` are comparable:
`σ ≤ τ ∨ τ ≤ σ`. -/
theorem comparable_of_tentWeight_pos {n : ℕ} {k : Fin n → ℕ}
    {i : Fin n} {σ τ : ProperSubset (k i)} {z : zeroSumSpace k}
    (hσ : 0 < tentWeight ⟨i, σ⟩ z) (hτ : 0 < tentWeight ⟨i, τ⟩ z) :
    σ ≤ τ ∨ τ ≤ σ := by
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨hnστ, hnτσ⟩
  obtain ⟨a, haσ, haτ⟩ := Finset.not_subset.mp hnστ
  obtain ⟨b, hbτ, hbσ⟩ := Finset.not_subset.mp hnτσ
  have haτc : a ∈ (ProperSubset.complement τ).val := by simp [haτ]
  have hbσc : b ∈ (ProperSubset.complement σ).val := by simp [hbσ]
  have h1 : z.1 ⟨i, b⟩ < z.1 ⟨i, a⟩ := calc
    z.1 ⟨i, b⟩ ≤ (ProperSubset.complement σ).val.sup' _ (fun r ↦ z.1 ⟨i, r⟩) :=
      Finset.le_sup' (fun r ↦ z.1 ⟨i, r⟩) hbσc
    _ < σ.val.inf' σ.nonempty (fun r ↦ z.1 ⟨i, r⟩) := tentWeight_pos_iff.mp hσ
    _ ≤ z.1 ⟨i, a⟩ := Finset.inf'_le (fun r ↦ z.1 ⟨i, r⟩) haσ
  have h2 : z.1 ⟨i, a⟩ < z.1 ⟨i, b⟩ := calc
    z.1 ⟨i, a⟩ ≤ (ProperSubset.complement τ).val.sup' _ (fun r ↦ z.1 ⟨i, r⟩) :=
      Finset.le_sup' (fun r ↦ z.1 ⟨i, r⟩) haτc
    _ < τ.val.inf' τ.nonempty (fun r ↦ z.1 ⟨i, r⟩) := tentWeight_pos_iff.mp hτ
    _ ≤ z.1 ⟨i, b⟩ := Finset.inf'_le (fun r ↦ z.1 ⟨i, r⟩) hbτ
  linarith

/-- If `z : zeroSumSpace k` is nonzero, at least one vertex `v` has `0 < tentWeight v z`. -/
theorem exists_tentWeight_pos {n : ℕ} {k : Fin n → ℕ}
    {z : zeroSumSpace k} (hz : z ≠ 0) :
    ∃ v : Σ i, ProperSubset (k i), 0 < tentWeight v z := by
  have hex_ne : ∃ p : Σ i : Fin n, Fin (k i + 2), z.1 p ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hz
    ext p
    exact hall p
  obtain ⟨⟨i, r₀⟩, hr₀⟩ := hex_ne
  let f : Fin (k i + 2) → ℝ := fun r ↦ z.1 ⟨i, r⟩
  have hsum : ∑ r : Fin (k i + 2), f r = 0 := z.2 i
  obtain ⟨rmax, _, hrmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin (k i + 2))) f
    Finset.univ_nonempty
  obtain ⟨rmin, _, hrmin⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin (k i + 2))) f
    Finset.univ_nonempty
  have hlt : f rmin < f rmax := by
    by_contra hle
    have hle' : f rmax ≤ f rmin := not_lt.mp hle
    have hconst : ∀ r : Fin (k i + 2), f r = f rmax := fun r ↦
      le_antisymm (hrmax r (Finset.mem_univ r))
        (hle'.trans (hrmin r (Finset.mem_univ r)))
    have hsum' : ∑ _ : Fin (k i + 2), f rmax = 0 := by
      rw [← hsum]
      exact Finset.sum_congr rfl fun r _ ↦ (hconst r).symm
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum'
    have hzero : f rmax = 0 := (mul_eq_zero.mp hsum').resolve_left (by positivity)
    exact hr₀ (by rw [← hzero]; exact hconst r₀)
  let σ₀ : ProperSubset (k i) :=
    ⟨Finset.univ.filter (fun r ↦ f r = f rmax),
      ⟨rmax, Finset.mem_filter.mpr ⟨Finset.mem_univ rmax, rfl⟩⟩,
      fun h ↦ by
        have hrmin_mem : rmin ∈ Finset.univ.filter (fun r ↦ f r = f rmax) := by
          rw [h]
          exact Finset.mem_univ rmin
        have heq := (Finset.mem_filter.mp hrmin_mem).2
        linarith⟩
  refine ⟨⟨i, σ₀⟩, tentWeight_pos_iff.mpr ?_⟩
  have hinf : f rmax ≤ σ₀.val.inf' σ₀.nonempty f := by
    apply Finset.le_inf' σ₀.nonempty f
    intro r hr
    exact (Finset.mem_filter.mp hr).2.ge
  have hsup : (ProperSubset.complement σ₀).val.sup' (ProperSubset.complement σ₀).nonempty f <
      f rmax := by
    rw [Finset.sup'_lt_iff]
    intro r hr
    have hr' : r ∉ σ₀.val := by simpa using hr
    have hne : f r ≠ f rmax := fun heq ↦
      hr' (Finset.mem_filter.mpr ⟨Finset.mem_univ r, heq⟩)
    exact (hrmax r (Finset.mem_univ r)).lt_of_ne hne
  exact hsup.trans_le hinf

/-- Total sum of tent weights on `zeroSumSpace k`. -/
def tentWeightSum {n : ℕ} (k : Fin n → ℕ) (z : zeroSumSpace k) : ℝ :=
  ∑ v : Σ i, ProperSubset (k i), tentWeight v z

/-- For any nonzero `z : zeroSumSpace k`, the sum of all tent weights is strictly positive. -/
theorem tentWeightSum_pos {n : ℕ} {k : Fin n → ℕ} {z : zeroSumSpace k} (hz : z ≠ 0) :
    0 < tentWeightSum k z := by
  obtain ⟨v₀, hv₀⟩ := exists_tentWeight_pos hz
  exact Finset.sum_pos' (fun v _ ↦ tentWeight_nonneg v z) ⟨v₀, Finset.mem_univ v₀, hv₀⟩

/-- Continuity of the total tent-weight sum `tentWeightSum k`. -/
theorem continuous_tentWeightSum {n : ℕ} (k : Fin n → ℕ) : Continuous (tentWeightSum k) :=
  continuous_finsetSum Finset.univ fun v _ ↦ continuous_tentWeight v

/-- The total tent-weight sum is even under negation `-z`. -/
theorem tentWeightSum_neg {n : ℕ} (k : Fin n → ℕ) (z : zeroSumSpace k) :
    tentWeightSum k (-z) = tentWeightSum k z := by
  let e : (Σ i, ProperSubset (k i)) ≃ (Σ i, ProperSubset (k i)) :=
    { toFun := joinInvolution k
      invFun := joinInvolution k
      left_inv := joinInvolution_involutive k
      right_inv := joinInvolution_involutive k }
  rw [tentWeightSum, tentWeightSum]
  refine Fintype.sum_equiv e (fun v ↦ tentWeight v (-z)) (fun v ↦ tentWeight v z) fun v ↦ ?_
  have hev : e v = joinInvolution k v := rfl
  rw [hev]
  simpa using (tentWeight_joinInvolution_neg (joinInvolution k v) z)

/-- Continuous equivariant map from the unit sphere of `zeroSumSpace k` into
`Realization (joinComplex k)` built from normalized tent weights. -/
noncomputable def tentRealization {n : ℕ} (k : Fin n → ℕ)
    (z : Metric.sphere (0 : zeroSumSpace k) 1) :
    Realization (joinComplex k) :=
  ⟨Finsupp.equivFunOnFinite.symm (fun v ↦ tentWeight v z.1 / tentWeightSum k z.1), by
    classical
    have hz_ne : z.1 ≠ 0 := by
      intro h0
      have hnorm : ‖z.1‖ = 1 := mem_sphere_zero_iff_norm.mp z.2
      simp [h0] at hnorm
    have hsum_pos : 0 < tentWeightSum k z.1 := tentWeightSum_pos hz_ne
    rw [mem_realization_iff]
    let f : (Σ i, ProperSubset (k i)) →₀ ℝ :=
      Finsupp.equivFunOnFinite.symm (fun v ↦ tentWeight v z.1 / tentWeightSum k z.1)
    have hf_coord : ∀ v, f v = tentWeight v z.1 / tentWeightSum k z.1 :=
      congrFun (Finsupp.coe_equivFunOnFinite_symm _)
    have hf_supp : f.support ∈ joinComplex k := by
      rw [mem_joinComplex_iff]
      refine ⟨?_, fun i σ hσ τ hτ _ ↦ ?_⟩
      · obtain ⟨v₀, hv₀⟩ := exists_tentWeight_pos hz_ne
        refine ⟨v₀, Finsupp.mem_support_iff.mpr ?_⟩
        rw [hf_coord v₀]
        exact (div_pos hv₀ hsum_pos).ne'
      · simp only [Set.mem_ofPred_eq, Finsupp.mem_support_iff, ne_eq, hf_coord] at hσ hτ
        have hσpos : 0 < tentWeight ⟨i, σ⟩ z.1 :=
          (tentWeight_nonneg ⟨i, σ⟩ z.1).lt_of_ne' (fun h0 ↦ hσ (by simp [h0]))
        have hτpos : 0 < tentWeight ⟨i, τ⟩ z.1 :=
          (tentWeight_nonneg ⟨i, τ⟩ z.1).lt_of_ne' (fun h0 ↦ hτ (by simp [h0]))
        exact comparable_of_tentWeight_pos hσpos hτpos
    refine ⟨f.support, hf_supp, ?_⟩
    have hf_sum : ∑ v ∈ f.support, f v = 1 := by
      have hsub := Finset.sum_subset (Finset.subset_univ f.support) fun v _ hv ↦
        Finsupp.notMem_support_iff.mp hv
      rw [hsub]
      simp_rw [hf_coord]
      rw [← Finset.sum_div]
      exact div_self hsum_pos.ne'
    have hcm : f.support.centerMass (fun v ↦ f v) (fun v ↦ Finsupp.single v (1 : ℝ)) = f := by
      rw [Finset.centerMass_eq_of_sum_1 _ _ hf_sum]
      ext w
      rw [Finset.sum_apply']
      by_cases hw : w ∈ f.support
      · rw [Finset.sum_eq_single w]
        · simp
        · intro v _ hvw
          simp [Ne.symm hvw]
        · exact fun h ↦ absurd hw h
      · rw [Finsupp.notMem_support_iff.mp hw]
        refine Finset.sum_eq_zero fun v hv ↦ ?_
        have hvw : v ≠ w := fun h ↦ hw (h ▸ hv)
        simp [hvw.symm]
    have hmem : f ∈ convexHull ℝ ((fun v ↦ Finsupp.single v (1 : ℝ)) '' (f.support : Set _)) := by
      have hmem1 := f.support.centerMass_mem_convexHull
        (w := fun v ↦ f v) (z := fun v ↦ Finsupp.single v (1 : ℝ))
        (fun v _ ↦ by rw [hf_coord v]; exact div_nonneg (tentWeight_nonneg v z.1) hsum_pos.le)
        (by linarith [hf_sum]) (fun v hv ↦ Set.mem_image_of_mem _ (Finset.mem_coe.mpr hv))
      exact Eq.subst (motive := fun g ↦ g ∈
        convexHull ℝ ((fun v ↦ Finsupp.single v (1 : ℝ)) '' (f.support : Set _))) hcm hmem1
    simpa only [Finset.coe_image] using hmem⟩

/-- Barycentric coordinate evaluation of `tentRealization k z` at vertex `v`. -/
theorem tentRealization_val {n : ℕ} (k : Fin n → ℕ)
    (z : Metric.sphere (0 : zeroSumSpace k) 1) (v : Σ i, ProperSubset (k i)) :
    (tentRealization k z).1 v = tentWeight v z.1 / tentWeightSum k z.1 :=
  congrFun (Finsupp.coe_equivFunOnFinite_symm
    (fun v ↦ tentWeight v z.1 / tentWeightSum k z.1)) v

/-- Equivariance of `tentRealization k` under antipodal negation `-z` and `joinInvolutionMap k`. -/
theorem tentRealization_neg {n : ℕ} (k : Fin n → ℕ)
    (z : Metric.sphere (0 : zeroSumSpace k) 1) :
    tentRealization k (-z) = (joinInvolutionMap k).realizationMap (tentRealization k z) := by
  classical
  apply Subtype.ext
  ext v
  rw [PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val]
  have hmap : (Finsupp.mapDomain (joinInvolutionMap k) (tentRealization k z).1) v =
      (tentRealization k z).1 (joinInvolution k v) := by
    have hv : v = joinInvolution k (joinInvolution k v) := (joinInvolution_involutive k v).symm
    conv_lhs => rw [hv, ← coe_joinInvolutionMap]
    exact Finsupp.mapDomain_apply_of_injective (joinInvolution_injective k) _ _
  rw [hmap, tentRealization_val, tentRealization_val]
  have hneg : (-z).1 = -z.1 := rfl
  rw [hneg, tentWeightSum_neg]
  congr 1
  simpa using tentWeight_joinInvolution_neg (joinInvolution k v) z.1

/-- Continuity of the composite `affineExtension f ∘ tentRealization k` on the unit sphere of
`zeroSumSpace k`. -/
theorem continuous_affineExtension_tentRealization {n : ℕ} {k : Fin n → ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : (Σ i, ProperSubset (k i)) → E) :
    Continuous (fun z : Metric.sphere (0 : zeroSumSpace k) 1 ↦
      affineExtension f (tentRealization k z)) := by
  have hfun : (fun z : Metric.sphere (0 : zeroSumSpace k) 1 ↦
      affineExtension f (tentRealization k z)) =
      fun z ↦ ∑ v : Σ i, ProperSubset (k i),
        (tentWeight v z.1 / tentWeightSum k z.1) • f v := by
    funext z
    rw [affineExtension_eq_sum_univ]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [tentRealization_val]
  rw [hfun]
  refine continuous_finsetSum Finset.univ fun v _ ↦ ?_
  have hden : ∀ z : Metric.sphere (0 : zeroSumSpace k) 1, tentWeightSum k z.1 ≠ 0 := fun z ↦ by
    have hz_ne : z.1 ≠ 0 := fun h0 ↦ by
      have hnorm : ‖z.1‖ = 1 := mem_sphere_zero_iff_norm.mp z.2
      simp [h0] at hnorm
    exact (tentWeightSum_pos hz_ne).ne'
  exact (((continuous_tentWeight v).comp continuous_subtype_val).div
    ((continuous_tentWeightSum k).comp continuous_subtype_val) hden).smul continuous_const

/-- Continuity of `tentRealization k` into `Realization (joinComplex k)` (equipped with the weak
topology over its finitely many closed simplices). -/
theorem continuous_tentRealization {n : ℕ} (k : Fin n → ℕ) :
    Continuous (tentRealization k) := by
  have hfin : (joinComplex k).faces.Finite := Set.toFinite _
  have hind := (isClosedEmbedding_realization_coe (joinComplex k) hfin).isEmbedding.isInducing
  rw [hind.continuous_iff]
  refine continuous_pi fun v ↦ ?_
  have hden : ∀ z : Metric.sphere (0 : zeroSumSpace k) 1, tentWeightSum k z.1 ≠ 0 := fun z ↦ by
    have hz_ne : z.1 ≠ 0 := fun h0 ↦ by
      have hnorm : ‖z.1‖ = 1 := mem_sphere_zero_iff_norm.mp z.2
      simp [h0] at hnorm
    exact (tentWeightSum_pos hz_ne).ne'
  have hfun : (fun z : Metric.sphere (0 : zeroSumSpace k) 1 ↦
      ((tentRealization k z).1 : (Σ i, ProperSubset (k i)) → ℝ) v) =
      fun z ↦ tentWeight v z.1 / tentWeightSum k z.1 := by
    funext z
    exact tentRealization_val k z v
  rw [Function.comp_def, hfun]
  exact (((continuous_tentWeight v).comp continuous_subtype_val).div
    ((continuous_tentWeightSum k).comp continuous_subtype_val) hden)

/-- **Borsuk–Ulam zero theorem on `joinComplex k`**: for `1 ≤ n` and a finite-dimensional real
normed space `E` with `Module.finrank ℝ E ≤ n + ∑ i, k i - 1`, any equivariant vertex map
`f : (Σ i, ProperSubset (k i)) → E` (`f (joinInvolution k v) = -f v`) has a face `S ∈ joinComplex k`
such that `0 ∈ convexHull ℝ (f '' (S : Set _))`. -/
theorem exists_zero_mem_convexHull_simplex_of_equivariant
    {n : ℕ} (hn : 1 ≤ n) (k : Fin n → ℕ) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E ≤ n + ∑ i : Fin n, k i - 1)
    {f : (Σ i, ProperSubset (k i)) → E}
    (hf : ∀ v, f (joinInvolution k v) = -f v) :
    ∃ S : Finset (Σ i, ProperSubset (k i)),
      S ∈ joinComplex k ∧ (0 : E) ∈ convexHull ℝ (f '' (S : Set (Σ i, ProperSubset (k i)))) := by
  let r : ℕ := n + ∑ i : Fin n, k i - 1
  have hdimH : Module.finrank ℝ (zeroSumSpace k) = r + 1 := by
    rw [finrank_zeroSumSpace]
    omega
  let bH := stdOrthonormalBasis ℝ (zeroSumSpace k)
  let e : zeroSumSpace k ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (r + 1)) :=
    (bH.reindex (finCongr hdimH)).repr
  let ψ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (r + 1))) 1 → E :=
    fun y ↦ affineExtension f (tentRealization k ⟨e.symm y.1, by
      rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map]
      exact mem_sphere_zero_iff_norm.mp y.2⟩)
  have hψ_cont : Continuous ψ := by
    have hmap : Continuous (fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (r + 1))) 1 ↦
        (⟨e.symm y.1, by
          rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map]
          exact mem_sphere_zero_iff_norm.mp y.2⟩ : Metric.sphere (0 : zeroSumSpace k) 1)) :=
      Continuous.subtype_mk (e.symm.continuous.comp continuous_subtype_val) _
    exact (continuous_affineExtension_tentRealization f).comp hmap
  have hψ_odd : ∀ y, ψ (-y) = -ψ y := by
    intro y
    have hsph : (⟨e.symm (-y).1, by
        rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map]
        exact mem_sphere_zero_iff_norm.mp (-y).2⟩ : Metric.sphere (0 : zeroSumSpace k) 1) =
        -⟨e.symm y.1, by
          rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map]
          exact mem_sphere_zero_iff_norm.mp y.2⟩ := by
      apply Subtype.ext
      simp [map_neg]
    dsimp only [ψ]
    rw [hsph, tentRealization_neg, affineExtension_joinInvolution hf]
  obtain ⟨y₀, hy₀⟩ := exists_zero_of_continuous_odd_sphere_finrank hdim hψ_cont hψ_odd
  let z₀ : Metric.sphere (0 : zeroSumSpace k) 1 :=
    ⟨e.symm y₀.1, by
      rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map]
      exact mem_sphere_zero_iff_norm.mp y₀.2⟩
  let x₀ := tentRealization k z₀
  refine ⟨x₀.1.support, (joinComplex k).support_mem x₀, ?_⟩
  rw [← hy₀]
  exact affineExtension_mem_convexHull_support f x₀

/-- **Maximal-simplex Borsuk–Ulam zero theorem on `joinComplex k`**: under the hypotheses of
`exists_zero_mem_convexHull_simplex_of_equivariant`, there exists a maximal simplex `M` of
`joinComplex k` such that `0 ∈ convexHull ℝ (f '' (M : Set _))`. -/
theorem exists_zero_mem_convexHull_maximalSimplex_of_equivariant
    {n : ℕ} (hn : 1 ≤ n) (k : Fin n → ℕ) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E ≤ n + ∑ i : Fin n, k i - 1)
    {f : (Σ i, ProperSubset (k i)) → E}
    (hf : ∀ v, f (joinInvolution k v) = -f v) :
    ∃ M : Finset (Σ i, ProperSubset (k i)),
      IsMaximalSimplex k M ∧ (0 : E) ∈ convexHull ℝ (f '' (M : Set (Σ i, ProperSubset (k i)))) := by
  obtain ⟨S, hS, h0S⟩ := exists_zero_mem_convexHull_simplex_of_equivariant hn k hdim hf
  obtain ⟨M, hSM, hM⟩ := exists_maximal_chain_extension hS
  refine ⟨M, hM, convexHull_mono (Set.image_mono (Finset.coe_subset.mpr hSM)) h0S⟩

/-- **Maximal-simplex Borsuk–Ulam zero theorem on `joinComplex k` (unnormed vector space
version)**: for any finite-dimensional real vector space `E` with
`Module.finrank ℝ E ≤ n + ∑ i, k i - 1` and equivariant `f`, there exists a maximal simplex `M`
with `0 ∈ convexHull ℝ (f '' (M : Set _))`. -/
theorem exists_zero_mem_convexHull_maximalSimplex_of_equivariant_module
    {n : ℕ} (hn : 1 ≤ n) (k : Fin n → ℕ) {E : Type*}
    [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E ≤ n + ∑ i : Fin n, k i - 1)
    {f : (Σ i, ProperSubset (k i)) → E}
    (hf : ∀ v, f (joinInvolution k v) = -f v) :
    ∃ M : Finset (Σ i, ProperSubset (k i)),
      IsMaximalSimplex k M ∧ (0 : E) ∈ convexHull ℝ (f '' (M : Set (Σ i, ProperSubset (k i)))) := by
  have hfin : Module.finrank ℝ E = Module.finrank ℝ (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :=
    (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm
  let e : E ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) := LinearEquiv.ofFinrankEq E _ hfin
  have hdim' : Module.finrank ℝ (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ≤
      n + ∑ i : Fin n, k i - 1 := by
    rw [finrank_euclideanSpace_fin]
    exact hdim
  obtain ⟨M, hM, h0M⟩ := exists_zero_mem_convexHull_maximalSimplex_of_equivariant hn k hdim'
    (f := fun v ↦ e (f v)) (fun v ↦ by rw [hf v, map_neg])
  refine ⟨M, hM, ?_⟩
  have himg : ((fun v ↦ e (f v)) '' (M : Set (Σ i, ProperSubset (k i)))) =
      e.toLinearMap '' (f '' (M : Set (Σ i, ProperSubset (k i)))) := by
    ext y
    simp
  rw [himg, ← LinearMap.image_convexHull] at h0M
  obtain ⟨x, hx, hxe⟩ := h0M
  have hx0 : x = 0 := e.injective (hxe.trans (map_zero e).symm)
  simpa [hx0] using hx

end BorsukUlamZero

end Papers.arxiv_2112_07907
