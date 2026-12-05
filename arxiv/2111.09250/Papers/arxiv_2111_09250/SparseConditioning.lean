module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Jones, Aaron Potechin, Goutham
   Rajendran, Madhur Tulsiani, Jeff Xu, "Sum-of-Squares Lower Bounds for Sparse Independent
   Set", arXiv:2111.09250, https://arxiv.org/abs/2111.09250. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_09250.AugmentedDecomposition
public import Papers.arxiv_2111_09250.ChargingAndReservation
public import Papers.arxiv_2111_09250.LeftReservation

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Equivariant Sparse Conditioning (`psdness.tex` §6.4)

Formalizes Section 6.4 (`psdness.tex:780-879`) of `arXiv:2111.09250`:

- `Equiv.Perm (Fin n)` actions `Ribbon.mapPerm` and `AugRibbon.mapPerm` preserving all ribbon
  parameters, permissibility, left/middle/mid-skeleton/middle-intersection predicates, `mFactor`,
  and `ribbonCoeff`.
- `AugRibbon.withEdges` and the subribbon relation `AugRibbon.IsSubRibbon` (`psdness.tex:806-811`).
- Equivariant averaged recursive conditioning (`avgCondCoeff`, `condWeight`) on any reservation
  family (`condition_family_eq`, `condWeight_sub_abs_le`, `condWeight_trivial`,
  `condWeight_mapPerm`).
- Concrete reservation existence for permissible left (`s_res = 2`, `9`-sparse), middle-intersection
  (`s_res = 3`, `10`-sparse), and middle (`s_res = 4`, `11`-sparse) ribbons.
- `sparse_ribbon_decomposition` (`lem:ribbon-decomposition-sparse`, `psdness.tex:830-852`).
-/

public section

namespace Papers.arxiv_2111_09250

open Finset SimpleGraph Matrix Real
open scoped BigOperators

/-! ### Edge embedding and `Equiv.Perm (Fin n)` actions on ribbons and augmented ribbons -/

/-- Embedding of `NonDiagEdge n` induced by `σ : Equiv.Perm (Fin n)`. -/
@[expose, simps]
def permEdgeEmb {n : ℕ} (σ : Equiv.Perm (Fin n)) : NonDiagEdge n ↪ NonDiagEdge n :=
  ⟨mapNonDiagEdge σ.toEmbedding, mapNonDiagEdge_injective σ.toEmbedding⟩

/-- Helper: `v ∈ (permEdgeEmb σ e).1 ↔ σ.symm v ∈ e.1`. -/
theorem mem_permEdgeEmb_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) (e : NonDiagEdge n) (v : Fin n) :
    v ∈ (permEdgeEmb σ e).1 ↔ σ.symm v ∈ e.1 := by
  simp only [permEdgeEmb, Function.Embedding.coeFn_mk, mem_mapNonDiagEdge_iff]
  exact ⟨fun ⟨u, hu, h⟩ ↦ by simpa [← h] using hu, fun h ↦ ⟨σ.symm v, h, by simp⟩⟩

/-- Explicit action of `permEdgeEmb σ` on `s(u, v)`. -/
theorem permEdgeEmb_mk {n : ℕ} (σ : Equiv.Perm (Fin n)) {u v : Fin n} (h : u ≠ v) :
    permEdgeEmb σ ⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr h⟩ =
      ⟨s(σ u, σ v), Sym2.mk_isDiag_iff.not.mpr (fun hEq ↦ h (σ.injective hEq))⟩ := by
  apply Subtype.ext
  ext w
  rw [mem_permEdgeEmb_iff, Sym2.mem_iff, Sym2.mem_iff]
  exact ⟨fun hw ↦ hw.imp (fun h1 ↦ σ.symm_apply_eq.mp h1) (fun h1 ↦ σ.symm_apply_eq.mp h1),
    fun hw ↦ hw.imp (fun h1 ↦ by simp [h1]) (fun h1 ↦ by simp [h1])⟩

/-- `permEdgeEmb 1 = refl`. -/
theorem permEdgeEmb_one {n : ℕ} :
    permEdgeEmb (1 : Equiv.Perm (Fin n)) = Function.Embedding.refl _ := by
  ext e
  have hone : (1 : Equiv.Perm (Fin n)).toEmbedding = Function.Embedding.refl _ := by ext x; rfl
  simp [permEdgeEmb, hone, mapNonDiagEdge_refl]

/-- Composition of `permEdgeEmb`. -/
theorem permEdgeEmb_mul {n : ℕ} (σ τ : Equiv.Perm (Fin n)) (e : NonDiagEdge n) :
    permEdgeEmb (σ * τ) e = permEdgeEmb σ (permEdgeEmb τ e) := by
  simp only [permEdgeEmb, Function.Embedding.coeFn_mk, ← mapNonDiagEdge_trans]
  congr 1

/-- Action of `Equiv.Perm (Fin n)` on `Ribbon n`. -/
@[expose, simps]
def Ribbon.mapPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) (R : Ribbon n) : Ribbon n where
  V := R.V.map σ.toEmbedding
  E := R.E.map (permEdgeEmb σ)
  A := R.A.map σ.toEmbedding
  B := R.B.map σ.toEmbedding
  hA := Finset.map_subset_map.mpr R.hA
  hB := Finset.map_subset_map.mpr R.hB
  hE := fun e he v hv ↦ by
    obtain ⟨e₀, he₀, rfl⟩ := Multiset.mem_map.mp he
    rw [Finset.mem_map]
    exact ⟨σ.symm v, R.hE e₀ he₀ (σ.symm v) ((mem_permEdgeEmb_iff σ e₀ v).mp hv), by simp⟩

/-- `Ribbon.mapPerm` preserves `edgeSupport`. -/
theorem Ribbon.mapPerm_edgeSupport {n : ℕ} (σ : Equiv.Perm (Fin n)) (R : Ribbon n) :
    (R.mapPerm σ).edgeSupport = R.edgeSupport.map (permEdgeEmb σ) := by
  ext e
  simp only [Ribbon.edgeSupport_eq, Ribbon.mapPerm, Multiset.mem_toFinset, Multiset.mem_map,
    Finset.mem_map]

/-- `Ribbon.mapPerm` preserves `IsProper`. -/
theorem Ribbon.mapPerm_isProper {n : ℕ} (σ : Equiv.Perm (Fin n)) (R : Ribbon n) :
    (R.mapPerm σ).IsProper ↔ R.IsProper := by
  simp only [Ribbon.isProper_iff, Ribbon.mapPerm]
  exact ⟨fun h ↦ Multiset.Nodup.of_map _ h, fun h ↦ h.map (permEdgeEmb σ).injective⟩

/-- `Ribbon.mapPerm` preserves `mFactor` and `ribbonCoeff`. -/
theorem Ribbon.mapPerm_weights {n : ℕ} (σ : Equiv.Perm (Fin n)) (k p : ℝ) (R : Ribbon n) :
    AugRibbon.mFactor p (R.mapPerm σ) = AugRibbon.mFactor p R ∧
    ribbonCoeff k p (R.mapPerm σ) = ribbonCoeff k p R := by
  have hV : (R.mapPerm σ).V.card = R.V.card := Finset.card_map _
  have hA : (R.mapPerm σ).A.card = R.A.card := Finset.card_map _
  have hB : (R.mapPerm σ).B.card = R.B.card := Finset.card_map _
  have hE : (R.mapPerm σ).E.card = R.E.card := Multiset.card_map _ _
  have hAB : ((R.mapPerm σ).A ∩ (R.mapPerm σ).B).card = (R.A ∩ R.B).card := by
    rw [show (R.mapPerm σ).A ∩ (R.mapPerm σ).B = (R.A ∩ R.B).map σ.toEmbedding from
      (Finset.map_inter R.A R.B).symm, Finset.card_map]
  have hW : ((R.mapPerm σ).V \ ((R.mapPerm σ).A ∪ (R.mapPerm σ).B)).card =
      (R.V \ (R.A ∪ R.B)).card := by
    rw [show (R.mapPerm σ).A ∪ (R.mapPerm σ).B = (R.A ∪ R.B).map σ.toEmbedding from
      (Finset.map_union R.A R.B).symm,
      show (R.mapPerm σ).V \ (R.A ∪ R.B).map σ.toEmbedding =
        (R.V \ (R.A ∪ R.B)).map σ.toEmbedding from (Finset.map_sdiff R.V (R.A ∪ R.B)).symm,
      Finset.card_map]
  exact ⟨by simp only [AugRibbon.mFactor_eq, hA, hB, hAB, hW],
    by simp only [ribbonCoeff_eq, hV, hA, hB, hE]⟩

/-- Action of `Equiv.Perm (Fin n)` on `AugRibbon n`. -/
@[expose, simps]
def AugRibbon.mapPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) (R : AugRibbon n) : AugRibbon n where
  V := R.V.map σ.toEmbedding
  A := R.A.map σ.toEmbedding
  B := R.B.map σ.toEmbedding
  E := R.E.map (permEdgeEmb σ)
  F_miss := R.F_miss.map (permEdgeEmb σ)
  Q_quasi := R.Q_quasi.map fun S ↦ S.map (permEdgeEmb σ)
  hA := Finset.map_subset_map.mpr R.hA
  hB := Finset.map_subset_map.mpr R.hB
  hE := fun e he v hv ↦ by
    obtain ⟨e₀, he₀, rfl⟩ := Multiset.mem_map.mp he
    rw [Finset.mem_map]
    exact ⟨σ.symm v, R.hE e₀ he₀ (σ.symm v) ((mem_permEdgeEmb_iff σ e₀ v).mp hv), by simp⟩
  hF := fun e he v hv ↦ by
    obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_map.mp he
    rw [Finset.mem_map]
    exact ⟨σ.symm v, R.hF e₀ he₀ (σ.symm v) ((mem_permEdgeEmb_iff σ e₀ v).mp hv), by simp⟩
  hQ := fun S hS e he v hv ↦ by
    obtain ⟨S₀, hS₀, rfl⟩ := Multiset.mem_map.mp hS
    obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_map.mp he
    rw [Finset.mem_map]
    exact ⟨σ.symm v, R.hQ S₀ hS₀ e₀ he₀ (σ.symm v) ((mem_permEdgeEmb_iff σ e₀ v).mp hv), by simp⟩

/-- `AugRibbon.mapPerm` commutes with `toRibbon`. -/
theorem AugRibbon.mapPerm_toRibbon {n : ℕ} (σ : Equiv.Perm (Fin n)) (R : AugRibbon n) :
    (R.mapPerm σ).toRibbon = R.toRibbon.mapPerm σ := rfl

/-- `AugRibbon.mapPerm` is a group action (`1` and `*`). -/
theorem AugRibbon.mapPerm_one {n : ℕ} (R : AugRibbon n) :
    R.mapPerm 1 = R := by
  have hone : (1 : Equiv.Perm (Fin n)).toEmbedding = Function.Embedding.refl _ := by ext x; rfl
  ext x <;> simp [AugRibbon.mapPerm, hone, permEdgeEmb_one]

/-- Multiplicativity of `AugRibbon.mapPerm`. -/
theorem AugRibbon.mapPerm_mul {n : ℕ} (σ τ : Equiv.Perm (Fin n)) (R : AugRibbon n) :
    R.mapPerm (σ * τ) = (R.mapPerm τ).mapPerm σ := by
  have hcomp : (σ * τ).toEmbedding = τ.toEmbedding.trans σ.toEmbedding := by ext x; rfl
  have hecomp : permEdgeEmb (σ * τ) = (permEdgeEmb τ).trans (permEdgeEmb σ) :=
    Function.Embedding.ext fun e ↦ permEdgeEmb_mul σ τ e
  apply AugRibbon.ext
  · simp [AugRibbon.mapPerm, hcomp, Finset.map_map]
  · simp [AugRibbon.mapPerm, hcomp, Finset.map_map]
  · simp [AugRibbon.mapPerm, hcomp, Finset.map_map]
  · simp only [AugRibbon.mapPerm, Multiset.map_map]
    exact Multiset.map_congr rfl fun e _ ↦ permEdgeEmb_mul σ τ e
  · simp [AugRibbon.mapPerm, hecomp, Finset.map_map]
  · simp only [AugRibbon.mapPerm, Multiset.map_map]
    exact Multiset.map_congr rfl fun S _ ↦ by
      change S.map (permEdgeEmb (σ * τ)) = (S.map (permEdgeEmb τ)).map (permEdgeEmb σ)
      rw [hecomp, Finset.map_map]

/-- `AugRibbon.mapPerm σ` is injective. -/
theorem AugRibbon.mapPerm_injective {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Function.Injective (AugRibbon.mapPerm σ) := fun R₁ R₂ h ↦ by
  have h' := congrArg (AugRibbon.mapPerm σ⁻¹) h
  simpa [← AugRibbon.mapPerm_mul, AugRibbon.mapPerm_one] using h'

/-! ### Subribbons and `AugRibbon.withEdges` (`psdness.tex:806-811`) -/

/-- Replace the Fourier edge multiset of `R : AugRibbon n` with a simple subset `E' ⊆ R.edgeSupport`
while keeping `V, A, B, F_miss, Q_quasi` unchanged. -/
@[expose, simps]
def AugRibbon.withEdges {n : ℕ} (R : AugRibbon n) (E' : Finset (NonDiagEdge n))
    (hE' : E' ⊆ R.toRibbon.edgeSupport) : AugRibbon n where
  V := R.V
  A := R.A
  B := R.B
  E := E'.val
  F_miss := R.F_miss
  Q_quasi := R.Q_quasi
  hA := R.hA
  hB := R.hB
  hE := fun e he v hv ↦ R.hE e (Multiset.mem_toFinset.mp (hE' (Finset.mem_def.mpr he))) v hv
  hF := R.hF
  hQ := R.hQ

/-- **Definition (`psdness.tex:806-811`)**: `U` is a subribbon of `R` iff `U` and `R` are proper
augmented ribbons with identical `V, A, B, F_miss, Q_quasi` and `E(U) ⊆ E(R)`. -/
@[expose]
def AugRibbon.IsSubRibbon {n : ℕ} (U R : AugRibbon n) : Prop :=
  U.V = R.V ∧ U.A = R.A ∧ U.B = R.B ∧ U.F_miss = R.F_miss ∧ U.Q_quasi = R.Q_quasi ∧
  U.toRibbon.IsProper ∧ R.toRibbon.IsProper ∧ U.toRibbon.edgeSupport ⊆ R.toRibbon.edgeSupport

/-- `R.withEdges E' hE'` is a subribbon of `R` whenever `R.toRibbon.IsProper`. -/
theorem AugRibbon.withEdges_isSubRibbon {n : ℕ} {R : AugRibbon n} (hRp : R.toRibbon.IsProper)
    (E' : Finset (NonDiagEdge n)) (hE' : E' ⊆ R.toRibbon.edgeSupport) :
    (R.withEdges E' hE').IsSubRibbon R := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, Ribbon.isProper_iff.mpr E'.nodup, hRp, ?_⟩
  intro e he
  exact hE' (by simpa [AugRibbon.withEdges, Ribbon.edgeSupport_eq] using he)

/-- `R.withEdges R.toRibbon.edgeSupport Subset.rfl = R` when `R.toRibbon.IsProper`. -/
theorem AugRibbon.withEdges_self {n : ℕ} {R : AugRibbon n} (hRp : R.toRibbon.IsProper) :
    R.withEdges R.toRibbon.edgeSupport (Finset.Subset.refl _) = R := by
  apply AugRibbon.ext
  · rfl
  · rfl
  · rfl
  · simp only [AugRibbon.withEdges, Ribbon.edgeSupport_eq,
    AugRibbon.toRibbon_E, Multiset.toFinset_val]
    exact Multiset.dedup_eq_self.mpr (Ribbon.isProper_iff.mp hRp)
  · rfl
  · rfl

/-- If `U.IsSubRibbon R`, then `R.withEdges U.toRibbon.edgeSupport hsub = U`. -/
theorem AugRibbon.withEdges_eq_of_isSubRibbon {n : ℕ} {U R : AugRibbon n} (h : U.IsSubRibbon R) :
    R.withEdges U.toRibbon.edgeSupport h.2.2.2.2.2.2.2 = U := by
  rcases h with ⟨hV, hA, hB, hF, hQ, hUp, _, _⟩
  apply AugRibbon.ext
  · exact hV.symm
  · exact hA.symm
  · exact hB.symm
  · simp only [AugRibbon.withEdges, Ribbon.edgeSupport_eq,
    AugRibbon.toRibbon_E, Multiset.toFinset_val]
    exact Multiset.dedup_eq_self.mpr (Ribbon.isProper_iff.mp hUp)
  · exact hF.symm
  · exact hQ.symm

/-- `AugRibbon.mapPerm` preserves `IsSubRibbon`. -/
theorem AugRibbon.mapPerm_isSubRibbon {n : ℕ} (σ : Equiv.Perm (Fin n)) (U R : AugRibbon n) :
    (U.mapPerm σ).IsSubRibbon (R.mapPerm σ) ↔ U.IsSubRibbon R := by
  have hmap_eq : ∀ {α : Type} (f : α ↪ α) (s t : Finset α), s.map f = t.map f ↔ s = t :=
    fun f s t ↦ ⟨fun h ↦ by
      ext a; have := Finset.ext_iff.mp h (f a); simpa [f.injective.eq_iff] using this,
      fun h ↦ h ▸ rfl⟩
  have hQ_eq : (U.mapPerm σ).Q_quasi = (R.mapPerm σ).Q_quasi ↔ U.Q_quasi = R.Q_quasi := by
    simp only [AugRibbon.mapPerm]
    have hinj : Function.Injective (fun S : Finset (NonDiagEdge n) ↦ S.map (permEdgeEmb σ)) :=
      fun s t hst ↦ (hmap_eq (permEdgeEmb σ) s t).mp hst
    exact ⟨fun h ↦ Multiset.map_injective hinj h, fun h ↦ h ▸ rfl⟩
  simp only [AugRibbon.IsSubRibbon, AugRibbon.mapPerm_toRibbon, Ribbon.mapPerm_isProper,
    Ribbon.mapPerm_edgeSupport, Finset.map_subset_map, hQ_eq]
  simp only [AugRibbon.mapPerm, hmap_eq]

/-- `AugRibbon.mapPerm` commutes with `withEdges`. -/
theorem AugRibbon.mapPerm_withEdges {n : ℕ} (σ : Equiv.Perm (Fin n)) (R : AugRibbon n)
    (E' : Finset (NonDiagEdge n)) (hE' : E' ⊆ R.toRibbon.edgeSupport) :
    (R.withEdges E' hE').mapPerm σ =
      (R.mapPerm σ).withEdges (E'.map (permEdgeEmb σ))
        (by rw [AugRibbon.mapPerm_toRibbon, Ribbon.mapPerm_edgeSupport]
            exact Finset.map_subset_map.mpr hE') := by
  apply AugRibbon.ext <;> simp [AugRibbon.mapPerm, AugRibbon.withEdges]

/-- `IsSubRibbon` determines `mFactor` and relates `ribbonCoeff` by
`√(p/(1-p))^{|E(R)| - |E(U)|}`. -/
theorem AugRibbon.weights_of_isSubRibbon {n : ℕ} {U R : AugRibbon n} (h : U.IsSubRibbon R)
    (k p : ℝ) :
    AugRibbon.mFactor p R.toRibbon = AugRibbon.mFactor p U.toRibbon ∧
    ribbonCoeff k p R.toRibbon =
      (Real.sqrt (p / (1 - p))) ^
        (R.toRibbon.edgeSupport.card - U.toRibbon.edgeSupport.card) *
        ribbonCoeff k p U.toRibbon := by
  rcases h with ⟨hV, hA, hB, _, _, hUp, hRp, hsub⟩
  have hUE : U.E.card = U.toRibbon.edgeSupport.card :=
    (Multiset.toFinset_card_of_nodup (Ribbon.isProper_iff.mp hUp)).symm
  have hRE : R.E.card = R.toRibbon.edgeSupport.card :=
    (Multiset.toFinset_card_of_nodup (Ribbon.isProper_iff.mp hRp)).symm
  have hle : U.toRibbon.edgeSupport.card ≤ R.toRibbon.edgeSupport.card := Finset.card_le_card hsub
  refine ⟨by simp only [AugRibbon.mFactor_eq, AugRibbon.toRibbon_V,
    AugRibbon.toRibbon_A, AugRibbon.toRibbon_B, hV, hA, hB], ?_⟩
  simp only [ribbonCoeff_eq]
  rw [show R.toRibbon.V = U.toRibbon.V from hV.symm,
    show R.toRibbon.A = U.toRibbon.A from hA.symm,
    show R.toRibbon.B = U.toRibbon.B from hB.symm,
    show R.toRibbon.E.card = R.toRibbon.edgeSupport.card from hRE,
    show U.toRibbon.E.card = U.toRibbon.edgeSupport.card from hUE]
  conv_lhs =>
    rw [show R.toRibbon.edgeSupport.card =
      (R.toRibbon.edgeSupport.card - U.toRibbon.edgeSupport.card) + U.toRibbon.edgeSupport.card by
        omega, pow_add]
  ring

/-! ### Equivariant averaged conditioning on a reserved ribbon family (`psdness.tex:814-879`) -/

/-- Non-`(A ∩ B)` vertex set `V(R) \ (A_R ∩ B_R)` of an augmented ribbon. -/
@[expose]
def AugRibbon.nonABVerts {n : ℕ} (R : AugRibbon n) : Finset (Fin n) :=
  R.V \ (R.A ∩ R.B)

/-- Set-difference formula for `AugRibbon.nonABVerts`. -/
theorem AugRibbon.nonABVerts_eq {n : ℕ} (R : AugRibbon n) :
    R.nonABVerts = R.V \ (R.A ∩ R.B) := rfl

/-- Edges of `R` with neither endpoint in `A_R ∩ B_R` (`psdness.tex:1172, 1663`). -/
@[expose]
def AugRibbon.nonABEdges {n : ℕ} (R : AugRibbon n) : Finset (NonDiagEdge n) :=
  R.toRibbon.edgeSupport ∩ edgesInside R.nonABVerts

/-- Intersection formula for `AugRibbon.nonABEdges`. -/
theorem AugRibbon.nonABEdges_eq {n : ℕ} (R : AugRibbon n) :
    R.nonABEdges = R.toRibbon.edgeSupport ∩ edgesInside R.nonABVerts := rfl

/-- `AugRibbon.mapPerm` commutes with `nonABVerts`. -/
theorem AugRibbon.mapPerm_nonABVerts {n : ℕ} (σ : Equiv.Perm (Fin n)) (R : AugRibbon n) :
    (R.mapPerm σ).nonABVerts = R.nonABVerts.map σ.toEmbedding := by
  simp only [AugRibbon.nonABVerts, AugRibbon.mapPerm]
  rw [← Finset.map_inter, ← Finset.map_sdiff]

/-- `AugRibbon.mapPerm` commutes with `nonABEdges`. -/
theorem AugRibbon.mapPerm_nonABEdges {n : ℕ} (σ : Equiv.Perm (Fin n)) (R : AugRibbon n) :
    (R.mapPerm σ).nonABEdges = R.nonABEdges.map (permEdgeEmb σ) := by
  have hedges : ∀ S : Finset (Fin n),
      edgesInside (S.map σ.toEmbedding) = (edgesInside S).map (permEdgeEmb σ) := by
    intro S; ext e
    simp only [mem_edgesInside, Finset.mem_map]
    constructor
    · intro h
      refine ⟨permEdgeEmb σ⁻¹ e, fun v hv ↦ ?_, by
        rw [← permEdgeEmb_mul, mul_inv_cancel, permEdgeEmb_one]; rfl⟩
      have hσv : σ v ∈ e.1 := by
        have := (mem_permEdgeEmb_iff σ⁻¹ e v).mp hv
        simpa [Equiv.Perm.inv_def] using this
      obtain ⟨w, hwS, hwEq⟩ := h (σ v) hσv
      exact (σ.injective hwEq) ▸ hwS
    · rintro ⟨e₀, he₀, rfl⟩ v hv
      exact ⟨σ.symm v, he₀ _ ((mem_permEdgeEmb_iff σ e₀ v).mp hv), σ.apply_symm_apply v⟩
  rw [AugRibbon.nonABEdges, AugRibbon.nonABEdges, AugRibbon.mapPerm_toRibbon,
    Ribbon.mapPerm_edgeSupport, AugRibbon.mapPerm_nonABVerts, hedges, ← Finset.map_inter]

/-- An augmented ribbon is `s`-sparse if its non-`(A ∩ B)` edge support has at most
`s * |V(R) \ (A_R ∩ B_R)|` edges (`def:sparse`, `psdness.tex:780-782, 1172, 1663`). -/
@[expose]
def AugRibbon.IsSparse {n : ℕ} (s : ℕ) (R : AugRibbon n) : Prop :=
  R.nonABEdges.card ≤ s * R.nonABVerts.card

/-- Characterization of `AugRibbon.IsSparse`. -/
theorem AugRibbon.isSparse_iff {n : ℕ} (s : ℕ) (R : AugRibbon n) :
    R.IsSparse s ↔ R.nonABEdges.card ≤ s * R.nonABVerts.card := Iff.rfl

/-- Single-reservation recursive conditioning coefficient `c_F(U, R)` (`cor:conditioning-recursive`,
`psdness.tex:814-817`) when `R` is conditioned down to sparsity `s_base + s_res` preserving `F`. -/
noncomputable def singleCondCoeff {n : ℕ} (s_base s_res : ℕ) (p : ℝ)
    (F : Finset (NonDiagEdge n)) (U R : AugRibbon n) : ℝ := by
  classical
  exact
    if R.IsSparse (s_base + s_res) then
      if U = R then 1 else 0
    else
      if U.IsSubRibbon R ∧ F ⊆ U.toRibbon.edgeSupport ∧
          (U.toRibbon.edgeSupport \ F).card ≤ s_base * R.nonABVerts.card then
        let m := (R.toRibbon.edgeSupport \ F).card
        let k := s_base * R.nonABVerts.card
        let r := (U.toRibbon.edgeSupport \ F).card
        (-1 : ℝ) ^ (m - k) * ((Nat.choose (m - 1 - r) (m - 1 - k) : ℕ) : ℝ) *
          (-Real.sqrt (p / (1 - p))) ^ (m - r)
      else 0

private lemma pBiasedCharMultiset_val {ι : Type*} (p : ℝ) (S : Finset ι) (ω : ι → Bool) :
    pBiasedCharMultiset p S.val ω = pBiasedCharSet p S ω := by
  classical
  rw [pBiasedCharSet_eq_prod]
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.insert_val_of_notMem ha, pBiasedCharMultiset_cons, Finset.prod_insert ha, ih]

private lemma pBiasedCharSet_union {ι : Type*} [DecidableEq ι] (p : ℝ) {S T : Finset ι}
    (h : Disjoint S T) (ω : ι → Bool) :
    pBiasedCharSet p (S ∪ T) ω = pBiasedCharSet p S ω * pBiasedCharSet p T ω := by
  simp only [pBiasedCharSet_eq_prod, Finset.prod_union h]

/-- Exact matrix conditioning identity for a single ribbon `R` and valid reservation `F` on a
locally `s_base`-sparse graph `ω`. -/
theorem singleCondCoeff_subMatrix_eq {n d D_V s_base s_res : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {ω : NonDiagEdge n → Bool} (hsparse : IsLocallySparse D_V s_base ω)
    {𝒮 : Finset (AugRibbon n)} {R : AugRibbon n} (hR𝒮 : R ∈ 𝒮)
    (hRp : R.toRibbon.IsProper) (hRV : R.V.card ≤ D_V)
    {F : Finset (NonDiagEdge n)} (hFsub : F ⊆ R.toRibbon.edgeSupport)
    (hFcard : F.card ≤ s_res * R.nonABVerts.card ∧
      R.toRibbon.edgeSupport \ F ⊆ edgesInside R.nonABVerts)
    (hclosed : ∀ (E' : Finset (NonDiagEdge n)) (hE' : E' ⊆ R.toRibbon.edgeSupport),
      F ⊆ E' → R.withEdges E' hE' ∈ 𝒮) :
    R.subMatrix d p ω =
      ∑ U ∈ @Finset.filter _ (AugRibbon.IsSparse (s_base + s_res)) (Classical.decPred _) 𝒮,
        singleCondCoeff s_base s_res p F U R • U.subMatrix d p ω := by
  classical
  by_cases hRsp : R.IsSparse (s_base + s_res)
  · rw [Finset.sum_eq_single R]
    · simp [singleCondCoeff, hRsp]
    · intro U _ hne; simp [singleCondCoeff, hRsp, hne]
    · intro hnot; exact (hnot (Finset.mem_filter.mpr ⟨hR𝒮, hRsp⟩)).elim
  · set E_unres := R.toRibbon.edgeSupport \ F
    have hnonAB_eq : R.nonABEdges = (F ∩ edgesInside R.nonABVerts) ∪ E_unres := by
      ext e
      simp only [AugRibbon.nonABEdges, E_unres, Finset.mem_inter, Finset.mem_union,
        Finset.mem_sdiff]
      constructor
      · rintro ⟨heR, heW⟩
        by_cases heF : e ∈ F
        · exact Or.inl ⟨heF, heW⟩
        · exact Or.inr ⟨heR, heF⟩
      · rintro (⟨heF, heW⟩ | ⟨heR, henotF⟩)
        · exact ⟨hFsub heF, heW⟩
        · exact ⟨heR, hFcard.2 (Finset.mem_sdiff.mpr ⟨heR, henotF⟩)⟩
    have hdisj_FW : Disjoint (F ∩ edgesInside R.nonABVerts) E_unres :=
      Finset.disjoint_of_subset_left Finset.inter_subset_left Finset.disjoint_sdiff
    have hEcard : R.nonABEdges.card = (F ∩ edgesInside R.nonABVerts).card + E_unres.card := by
      rw [hnonAB_eq, Finset.card_union_of_disjoint hdisj_FW]
    have hFW_card : (F ∩ edgesInside R.nonABVerts).card ≤ s_res * R.nonABVerts.card :=
      (Finset.card_le_card Finset.inter_subset_left).trans hFcard.1
    have hlt : s_base * R.nonABVerts.card < E_unres.card := by
      have : (s_base + s_res) * R.nonABVerts.card < R.nonABEdges.card :=
        Nat.lt_of_not_ge hRsp
      rw [Nat.add_mul] at this; omega
    have hWle : R.nonABVerts.card ≤ D_V := (Finset.card_le_card Finset.sdiff_subset).trans hRV
    have htrue_le : (E_unres.filter fun e ↦ ω e = true).card ≤ s_base * R.nonABVerts.card :=
      (Finset.card_le_card (Finset.filter_subset_filter _ hFcard.2)).trans
        (hsparse R.nonABVerts hWle)
    have hrec := conditioning_recursive hp0 hp1 E_unres (s_base * R.nonABVerts.card) hlt ω htrue_le
    -- Entrywise proof using `Finset.sum_bij` between `E'' ∈ candE` and subribbons `U`.
    let candE := E_unres.powerset.filter fun E'' ↦ E''.card ≤ s_base * R.nonABVerts.card
    let 𝒮_sp := 𝒮.filter (AugRibbon.IsSparse (s_base + s_res))
    let 𝒮_hit := 𝒮_sp.filter fun U ↦
      U.IsSubRibbon R ∧ F ⊆ U.toRibbon.edgeSupport ∧
      (U.toRibbon.edgeSupport \ F).card ≤ s_base * R.nonABVerts.card
    have hE_val : pBiasedCharMultiset p R.E ω =
        pBiasedCharSet p F ω * pBiasedCharSet p E_unres ω := by
      have h1 : R.E = R.toRibbon.edgeSupport.val := by
        simp only [Ribbon.edgeSupport_eq, AugRibbon.toRibbon_E,
          Multiset.toFinset_val]
        exact (Multiset.dedup_eq_self.mpr (Ribbon.isProper_iff.mp hRp)).symm
      have h2 : R.toRibbon.edgeSupport = F ∪ E_unres :=
        (Finset.union_sdiff_of_subset hFsub).symm
      rw [h1, h2, pBiasedCharMultiset_val, pBiasedCharSet_union p Finset.disjoint_sdiff]
    ext I J
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    by_cases hIJ : I.1 = R.A ∧ J.1 = R.B
    · have hLHS : R.subMatrix d p ω I J =
          pBiasedCharSet p F ω * pBiasedCharSet p E_unres ω *
            indSetIndicator R.F_miss ω *
            (R.Q_quasi.map fun S ↦ quasiIndicator p S ω).prod := by
        simp only [AugRibbon.subMatrix_apply, ite_eq_left hIJ, hE_val]
      have hfilt : ∑ U ∈ 𝒮_sp, singleCondCoeff s_base s_res p F U R * U.subMatrix d p ω I J =
          ∑ U ∈ 𝒮_hit, singleCondCoeff s_base s_res p F U R * U.subMatrix d p ω I J := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun U hU hnot ↦ ?_
        have hnc : ¬ (U.IsSubRibbon R ∧ F ⊆ U.toRibbon.edgeSupport ∧
            (U.toRibbon.edgeSupport \ F).card ≤ s_base * R.nonABVerts.card) := fun hc ↦
          hnot (Finset.mem_filter.mpr ⟨hU, hc⟩)
        simp [singleCondCoeff, hRsp, hnc]
      have hLHS2 :
          R.subMatrix d p ω I J =
            ∑ E'' ∈ candE,
              ((-1 : ℝ) ^ (E_unres.card - s_base * R.nonABVerts.card) *
                ((Nat.choose (E_unres.card - 1 - E''.card)
                  (E_unres.card - 1 - s_base * R.nonABVerts.card) : ℕ) : ℝ) *
                (-Real.sqrt (p / (1 - p))) ^ (E_unres.card - E''.card)) *
              (pBiasedCharSet p (F ∪ E'') ω * indSetIndicator R.F_miss ω *
                (R.Q_quasi.map fun S ↦ quasiIndicator p S ω).prod) := by
        rw [hLHS, hrec, ← mul_assoc, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun E'' hE'' ↦ ?_
        have hdisj : Disjoint F E'' :=
          Finset.disjoint_of_subset_right
            (Finset.mem_powerset.mp (Finset.mem_filter.mp hE'').1) Finset.disjoint_sdiff
        have hFE'' : pBiasedCharSet p (F ∪ E'') ω =
            pBiasedCharSet p F ω * pBiasedCharSet p E'' ω :=
          pBiasedCharSet_union p hdisj ω
        rw [hFE'']; ring
      rw [hLHS2, hfilt]
      refine Finset.sum_bij
        (fun E'' hE'' ↦ R.withEdges (F ∪ E'') (Finset.union_subset hFsub
          ((Finset.mem_powerset.mp (Finset.mem_filter.mp hE'').1).trans Finset.sdiff_subset)))
        ?_ ?_ ?_ ?_
      · intro E'' hE''
        obtain ⟨hE''p, hE''c⟩ := Finset.mem_filter.mp hE''
        have hE''sub : E'' ⊆ E_unres := Finset.mem_powerset.mp hE''p
        have hsubR : F ∪ E'' ⊆ R.toRibbon.edgeSupport :=
          Finset.union_subset hFsub (hE''sub.trans Finset.sdiff_subset)
        have hdisj : Disjoint F E'' :=
          Finset.disjoint_of_subset_right hE''sub Finset.disjoint_sdiff
        have hEsupp : (R.withEdges (F ∪ E'') hsubR).toRibbon.edgeSupport = F ∪ E'' := by
          ext e; simp [AugRibbon.withEdges, Ribbon.edgeSupport_eq]
        have hsdiff : (R.withEdges (F ∪ E'') hsubR).toRibbon.edgeSupport \ F = E'' := by
          rw [hEsupp, Finset.union_sdiff_cancel_left hdisj]
        have hsp : (R.withEdges (F ∪ E'') hsubR).IsSparse (s_base + s_res) := by
          unfold AugRibbon.IsSparse AugRibbon.nonABEdges
          have hW_eq : (R.withEdges (F ∪ E'') hsubR).nonABVerts = R.nonABVerts := rfl
          rw [hW_eq, hEsupp, Finset.union_inter_distrib_right,
            Finset.inter_eq_left.mpr (hE''sub.trans hFcard.2),
            Finset.card_union_of_disjoint
              (Finset.disjoint_of_subset_left Finset.inter_subset_left hdisj), Nat.add_mul]
          omega
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨hclosed (F ∪ E'') hsubR Finset.subset_union_left, hsp⟩,
          R.withEdges_isSubRibbon hRp (F ∪ E'') hsubR,
          by rw [hEsupp]; exact Finset.subset_union_left,
          by rw [hsdiff]; exact hE''c⟩
      · intro E₁ hE₁ E₂ hE₂ hEq
        have h1 : Disjoint F E₁ := Finset.disjoint_of_subset_right
          (Finset.mem_powerset.mp (Finset.mem_filter.mp hE₁).1) Finset.disjoint_sdiff
        have h2 : Disjoint F E₂ := Finset.disjoint_of_subset_right
          (Finset.mem_powerset.mp (Finset.mem_filter.mp hE₂).1) Finset.disjoint_sdiff
        have hsupp : F ∪ E₁ = F ∪ E₂ := by
          have := congrArg (fun X : AugRibbon n ↦ X.toRibbon.edgeSupport) hEq
          simpa [AugRibbon.withEdges, Ribbon.edgeSupport_eq] using this
        have := congrArg (fun S ↦ S \ F) hsupp
        simpa [Finset.union_sdiff_cancel_left h1, Finset.union_sdiff_cancel_left h2] using this
      · intro U hU
        obtain ⟨_, hUsub, hFU, hUcard⟩ := Finset.mem_filter.mp hU
        refine ⟨U.toRibbon.edgeSupport \ F, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
          (Finset.sdiff_subset_sdiff hUsub.2.2.2.2.2.2.2 (Finset.Subset.refl _)), hUcard⟩, ?_⟩
        have hFE : F ∪ (U.toRibbon.edgeSupport \ F) = U.toRibbon.edgeSupport :=
          Finset.union_sdiff_of_subset hFU
        have hEq : R.withEdges (F ∪ (U.toRibbon.edgeSupport \ F))
              (hFE.symm ▸ hUsub.2.2.2.2.2.2.2) =
            R.withEdges U.toRibbon.edgeSupport hUsub.2.2.2.2.2.2.2 := by
          apply AugRibbon.ext <;> simp [AugRibbon.withEdges, hFE]
        exact hEq.trans (AugRibbon.withEdges_eq_of_isSubRibbon hUsub)
      · intro E'' hE''
        obtain ⟨hE''p, hE''c⟩ := Finset.mem_filter.mp hE''
        have hE''sub : E'' ⊆ E_unres := Finset.mem_powerset.mp hE''p
        have hsubR : F ∪ E'' ⊆ R.toRibbon.edgeSupport :=
          Finset.union_subset hFsub (hE''sub.trans Finset.sdiff_subset)
        have hdisj : Disjoint F E'' :=
          Finset.disjoint_of_subset_right hE''sub Finset.disjoint_sdiff
        have hEsupp : (R.withEdges (F ∪ E'') hsubR).toRibbon.edgeSupport = F ∪ E'' := by
          ext e; simp [AugRibbon.withEdges, Ribbon.edgeSupport_eq]
        have hsdiff : (R.withEdges (F ∪ E'') hsubR).toRibbon.edgeSupport \ F = E'' := by
          rw [hEsupp, Finset.union_sdiff_cancel_left hdisj]
        have hcond : (R.withEdges (F ∪ E'') hsubR).IsSubRibbon R ∧
            F ⊆ (R.withEdges (F ∪ E'') hsubR).toRibbon.edgeSupport ∧
            ((R.withEdges (F ∪ E'') hsubR).toRibbon.edgeSupport \ F).card ≤
              s_base * R.nonABVerts.card :=
          ⟨R.withEdges_isSubRibbon hRp (F ∪ E'') hsubR,
            by rw [hEsupp]; exact Finset.subset_union_left,
            by rw [hsdiff]; exact hE''c⟩
        simp only [singleCondCoeff, hRsp, ↓reduceIte, hcond, hsdiff, hE''c, and_self]
        have hmat : (R.withEdges (F ∪ E'') hsubR).subMatrix d p ω I J =
            pBiasedCharSet p (F ∪ E'') ω * indSetIndicator R.F_miss ω *
              (R.Q_quasi.map fun S ↦ quasiIndicator p S ω).prod := by
          simp only [AugRibbon.subMatrix_apply, AugRibbon.withEdges,
            ite_eq_left hIJ,
            pBiasedCharMultiset_val]
        rw [hmat]
    · simp only [AugRibbon.subMatrix_apply, ite_eq_right hIJ]
      symm
      refine Finset.sum_eq_zero fun U _ ↦ ?_
      by_cases hU : U.IsSubRibbon R ∧ F ⊆ U.toRibbon.edgeSupport ∧
          (U.toRibbon.edgeSupport \ F).card ≤ s_base * R.nonABVerts.card
      · have hIJ' : ¬ (I.1 = U.A ∧ J.1 = U.B) := by
          rw [hU.1.2.1, hU.1.2.2.1]; exact hIJ
        simp [hIJ']
      · simp [singleCondCoeff, hRsp, hU]

/-- `singleCondCoeff` vanishes unless `U.IsSubRibbon R` (for proper `R`). -/
theorem singleCondCoeff_eq_zero_of_not_sub {n : ℕ} (s_base s_res : ℕ) (p : ℝ)
    (F : Finset (NonDiagEdge n)) {U R : AugRibbon n} (hRp : R.toRibbon.IsProper)
    (hnot : ¬ U.IsSubRibbon R) :
    singleCondCoeff s_base s_res p F U R = 0 := by
  classical
  unfold singleCondCoeff
  split_ifs with hsp hEq hcond
  · subst hEq
    exact (hnot ⟨rfl, rfl, rfl, rfl, rfl, hRp, hRp, Finset.Subset.refl _⟩).elim
  · rfl
  · exact (hnot hcond.1).elim
  · rfl

/-- Coefficient magnitude bound for `singleCondCoeff` when `R` is non-sparse (`0 < p ≤ 1/2`). -/
theorem singleCondCoeff_abs_le {n : ℕ} {s_base s_res : ℕ} {p : ℝ} (hp0 : 0 < p) (hp12 : p ≤ 1 / 2)
    {F : Finset (NonDiagEdge n)} {U R : AugRibbon n}
    (hFsub : F ⊆ R.toRibbon.edgeSupport)
    (hFcard : F.card ≤ s_res * R.nonABVerts.card ∧
      R.toRibbon.edgeSupport \ F ⊆ edgesInside R.nonABVerts)
    (hnotsp : ¬ R.IsSparse (s_base + s_res)) :
    |singleCondCoeff s_base s_res p F U R| ≤
      (2 * (R.V.card : ℝ) ^ 2 * Real.sqrt p) ^
        (R.toRibbon.edgeSupport.card - U.toRibbon.edgeSupport.card) := by
  classical
  unfold singleCondCoeff
  rw [ite_eq_right hnotsp]
  split_ifs with hcond
  · set m := (R.toRibbon.edgeSupport \ F).card
    set k := s_base * R.nonABVerts.card
    set r := (U.toRibbon.edgeSupport \ F).card
    have hEcard : R.toRibbon.edgeSupport.card = F.card + m := by
      rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff,
        Finset.union_sdiff_of_subset hFsub]
    have hUcard : U.toRibbon.edgeSupport.card = F.card + r := by
      rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff,
        Finset.union_sdiff_of_subset hcond.2.1]
    have hmr : m - r = R.toRibbon.edgeSupport.card - U.toRibbon.edgeSupport.card := by omega
    have hnonAB_le : R.nonABEdges.card ≤ F.card + m := by
      calc R.nonABEdges.card ≤ R.toRibbon.edgeSupport.card :=
            Finset.card_le_card Finset.inter_subset_left
        _ = F.card + m := hEcard
    have hlt : k < m := by
      have : (s_base + s_res) * R.nonABVerts.card < R.nonABEdges.card := Nat.lt_of_not_ge hnotsp
      rw [Nat.add_mul] at this; have := hFcard.1; omega
    have hb := (conditioning_recursive_coeff_bound hp0 hp12 hlt hcond.2.2).2
    have hm_le : (m : ℝ) ≤ (R.V.card : ℝ) ^ 2 := by
      have h1 : m ≤ R.toRibbon.edgeSupport.card := Finset.card_le_card Finset.sdiff_subset
      have h2 : R.toRibbon.edgeSupport.card ≤ (edgesInside R.V).card :=
        Finset.card_le_card fun e he ↦ mem_edgesInside.mpr fun v hv ↦
          R.hE e (Multiset.mem_toFinset.mp he) v hv
      have h3 : (edgesInside R.V).card = R.V.card.choose 2 := card_edgesInside R.V
      have h4 : R.V.card.choose 2 ≤ R.V.card ^ 2 := by
        rw [Nat.choose_two_right]
        calc R.V.card * (R.V.card - 1) / 2 ≤ R.V.card * (R.V.card - 1) := Nat.div_le_self _ _
          _ ≤ R.V.card * R.V.card := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
          _ = R.V.card ^ 2 := (sq _).symm
      exact_mod_cast h1.trans (h2.trans (h3.trans_le h4))
    have hbase : 2 * (m : ℝ) * Real.sqrt p ≤ 2 * (R.V.card : ℝ) ^ 2 * Real.sqrt p := by gcongr
    dsimp only
    rw [hmr]
    rw [hmr] at hb
    exact hb.trans (pow_le_pow_left₀ (by positivity) hbase _)
  · rw [abs_zero]; positivity

/-- `singleCondCoeff` is `Equiv.Perm (Fin n)`-equivariant. -/
theorem singleCondCoeff_mapPerm {n : ℕ} (s_base s_res : ℕ) (p : ℝ) (σ : Equiv.Perm (Fin n))
    (F : Finset (NonDiagEdge n)) (U R : AugRibbon n) :
    singleCondCoeff s_base s_res p (F.map (permEdgeEmb σ)) (U.mapPerm σ) (R.mapPerm σ) =
      singleCondCoeff s_base s_res p F U R := by
  classical
  have hVR : (R.mapPerm σ).nonABVerts.card = R.nonABVerts.card := by
    rw [AugRibbon.mapPerm_nonABVerts, Finset.card_map]
  have hsp : (R.mapPerm σ).IsSparse (s_base + s_res) ↔ R.IsSparse (s_base + s_res) := by
    simp only [AugRibbon.IsSparse, AugRibbon.mapPerm_nonABEdges, Finset.card_map, hVR]
  have hUeq : U.mapPerm σ = R.mapPerm σ ↔ U = R :=
    ⟨fun h ↦ AugRibbon.mapPerm_injective σ h, fun h ↦ h ▸ rfl⟩
  have hsub : (U.mapPerm σ).IsSubRibbon (R.mapPerm σ) ↔ U.IsSubRibbon R :=
    AugRibbon.mapPerm_isSubRibbon σ U R
  have hFU : F.map (permEdgeEmb σ) ⊆ (U.mapPerm σ).toRibbon.edgeSupport ↔
      F ⊆ U.toRibbon.edgeSupport := by
    rw [AugRibbon.mapPerm_toRibbon, Ribbon.mapPerm_edgeSupport, Finset.map_subset_map]
  have hcardR : ((R.mapPerm σ).toRibbon.edgeSupport \ F.map (permEdgeEmb σ)).card =
      (R.toRibbon.edgeSupport \ F).card := by
    rw [AugRibbon.mapPerm_toRibbon, Ribbon.mapPerm_edgeSupport,
      ← Finset.map_sdiff, Finset.card_map]
  have hcardU : ((U.mapPerm σ).toRibbon.edgeSupport \ F.map (permEdgeEmb σ)).card =
      (U.toRibbon.edgeSupport \ F).card := by
    rw [AugRibbon.mapPerm_toRibbon, Ribbon.mapPerm_edgeSupport,
      ← Finset.map_sdiff, Finset.card_map]
  simp only [singleCondCoeff, hsp, hUeq, hsub, hFU, hcardR, hcardU, hVR]

/-- Finite set of all valid reservations `F ⊆ R.edgeSupport` for a predicate `Keep`. -/
@[expose]
noncomputable def validResFinset {n : ℕ} (Keep : AugRibbon n → Finset (NonDiagEdge n) → Prop)
    (R : AugRibbon n) : Finset (Finset (NonDiagEdge n)) := by
  classical
  exact R.toRibbon.edgeSupport.powerset.filter fun F ↦ Keep R F

/-- Equivariant averaged conditioning coefficient `c(U, R)` obtained by averaging `singleCondCoeff`
over all valid reservations `F ∈ validResFinset Keep R`. -/
noncomputable def avgCondCoeff {n : ℕ} (s_base s_res : ℕ)
    (Keep : AugRibbon n → Finset (NonDiagEdge n) → Prop) (p : ℝ) (U R : AugRibbon n) : ℝ :=
  ((validResFinset Keep R).card : ℝ)⁻¹ *
    ∑ F ∈ validResFinset Keep R, singleCondCoeff s_base s_res p F U R

/-- Conditioned weight `w'(U) = ∑_{R ∈ 𝒮} avgCondCoeff(U, R) * w(R)` for sparse `U ∈ 𝒮`. -/
noncomputable def condWeight {n : ℕ} (s_base s_res : ℕ)
    (Keep : AugRibbon n → Finset (NonDiagEdge n) → Prop) (p : ℝ)
    (𝒮 : Finset (AugRibbon n)) (w : AugRibbon n → ℝ) (U : AugRibbon n) : ℝ :=
  ∑ R ∈ 𝒮, avgCondCoeff s_base s_res Keep p U R * w R

/-- Sum expansion of `condWeight`. -/
theorem condWeight_eq_sum {n : ℕ} (s_base s_res : ℕ)
    (Keep : AugRibbon n → Finset (NonDiagEdge n) → Prop) (p : ℝ)
    (𝒮 : Finset (AugRibbon n)) (w : AugRibbon n → ℝ) (U : AugRibbon n) :
    condWeight s_base s_res Keep p 𝒮 w U =
      ∑ R ∈ 𝒮, avgCondCoeff s_base s_res Keep p U R * w R := by
  unfold condWeight; rfl

/-- `avgCondCoeff` vanishes unless `U.IsSubRibbon R` (for proper `R`). -/
theorem avgCondCoeff_eq_zero_of_not_sub {n : ℕ} (s_base s_res : ℕ)
    (Keep : AugRibbon n → Finset (NonDiagEdge n) → Prop) (p : ℝ) {U R : AugRibbon n}
    (hRp : R.toRibbon.IsProper) (hnot : ¬ U.IsSubRibbon R) :
    avgCondCoeff s_base s_res Keep p U R = 0 := by
  unfold avgCondCoeff
  rw [Finset.sum_eq_zero fun F _ ↦ singleCondCoeff_eq_zero_of_not_sub s_base s_res p F hRp hnot,
    mul_zero]

/-- Averaged matrix conditioning identity for a single ribbon `R`. -/
theorem avgCondCoeff_subMatrix_eq {n d D_V s_base s_res : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {ω : NonDiagEdge n → Bool} (hsparse : IsLocallySparse D_V s_base ω)
    {Keep : AugRibbon n → Finset (NonDiagEdge n) → Prop}
    {𝒮 : Finset (AugRibbon n)} {R : AugRibbon n} (hR𝒮 : R ∈ 𝒮)
    (hRp : R.toRibbon.IsProper) (hRV : R.V.card ≤ D_V)
    (hne : (validResFinset Keep R).Nonempty)
    (hres : ∀ F ∈ validResFinset Keep R,
      (F.card ≤ s_res * R.nonABVerts.card ∧
        R.toRibbon.edgeSupport \ F ⊆ edgesInside R.nonABVerts) ∧
      ∀ (E' : Finset (NonDiagEdge n)) (hE' : E' ⊆ R.toRibbon.edgeSupport),
        F ⊆ E' → R.withEdges E' hE' ∈ 𝒮) :
    R.subMatrix d p ω =
      ∑ U ∈ @Finset.filter _ (AugRibbon.IsSparse (s_base + s_res)) (Classical.decPred _) 𝒮,
        avgCondCoeff s_base s_res Keep p U R • U.subMatrix d p ω := by
  classical
  have hpos : ((validResFinset Keep R).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hne).ne'
  have hsum : ∑ _F ∈ validResFinset Keep R, R.subMatrix d p ω =
      ∑ F ∈ validResFinset Keep R,
        ∑ U ∈ 𝒮.filter (AugRibbon.IsSparse (s_base + s_res)),
          singleCondCoeff s_base s_res p F U R • U.subMatrix d p ω := by
    refine Finset.sum_congr rfl fun F hF ↦ ?_
    have hFsub : F ⊆ R.toRibbon.edgeSupport :=
      Finset.mem_powerset.mp (Finset.mem_filter.mp hF).1
    exact singleCondCoeff_subMatrix_eq hp0 hp1 hsparse hR𝒮 hRp hRV hFsub (hres F hF).1
      (hres F hF).2
  rw [Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ] at hsum
  have hswap := Finset.sum_comm (s := validResFinset Keep R)
    (t := 𝒮.filter (AugRibbon.IsSparse (s_base + s_res)))
    (f := fun F U ↦ singleCondCoeff s_base s_res p F U R • U.subMatrix d p ω)
  rw [hswap] at hsum
  calc R.subMatrix d p ω
      = ((validResFinset Keep R).card : ℝ)⁻¹ •
          (((validResFinset Keep R).card : ℝ) • R.subMatrix d p ω) := by
          rw [smul_smul, inv_mul_cancel₀ hpos, one_smul]
    _ = ((validResFinset Keep R).card : ℝ)⁻¹ •
          ∑ U ∈ 𝒮.filter (AugRibbon.IsSparse (s_base + s_res)),
            ∑ F ∈ validResFinset Keep R,
              singleCondCoeff s_base s_res p F U R • U.subMatrix d p ω := by
          rw [hsum]
    _ = ∑ U ∈ 𝒮.filter (AugRibbon.IsSparse (s_base + s_res)),
          avgCondCoeff s_base s_res Keep p U R • U.subMatrix d p ω := by
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun U _ ↦ ?_
          rw [← Finset.sum_smul, smul_smul]; rfl

/-- Conditioning a weighted family `∑_{R ∈ 𝒮} w(R) M_R` reduces it identically to the sparse
subfamily `𝒮.filter (IsSparse (s_base + s_res))` with weights `condWeight`. -/
theorem condition_family_eq {n d D_V s_base s_res : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {ω : NonDiagEdge n → Bool} (hsparse : IsLocallySparse D_V s_base ω)
    {Keep : AugRibbon n → Finset (NonDiagEdge n) → Prop}
    {𝒮 : Finset (AugRibbon n)} (w : AugRibbon n → ℝ)
    (hvalid : ∀ R ∈ 𝒮, R.toRibbon.IsProper ∧ R.V.card ≤ D_V ∧
      (validResFinset Keep R).Nonempty ∧
      ∀ F ∈ validResFinset Keep R,
        (F.card ≤ s_res * R.nonABVerts.card ∧
          R.toRibbon.edgeSupport \ F ⊆ edgesInside R.nonABVerts) ∧
        ∀ (E' : Finset (NonDiagEdge n)) (hE' : E' ⊆ R.toRibbon.edgeSupport),
          F ⊆ E' → R.withEdges E' hE' ∈ 𝒮) :
    ∑ R ∈ 𝒮, w R • R.subMatrix d p ω =
      ∑ U ∈ @Finset.filter _ (AugRibbon.IsSparse (s_base + s_res)) (Classical.decPred _) 𝒮,
        condWeight s_base s_res Keep p 𝒮 w U • U.subMatrix d p ω := by
  classical
  calc ∑ R ∈ 𝒮, w R • R.subMatrix d p ω
      = ∑ R ∈ 𝒮, w R •
          ∑ U ∈ 𝒮.filter (AugRibbon.IsSparse (s_base + s_res)),
            avgCondCoeff s_base s_res Keep p U R • U.subMatrix d p ω := by
        refine Finset.sum_congr rfl fun R hR ↦ ?_
        obtain ⟨hRp, hRV, hne, hres⟩ := hvalid R hR
        rw [avgCondCoeff_subMatrix_eq hp0 hp1 hsparse hR hRp hRV hne hres]
    _ = ∑ R ∈ 𝒮, ∑ U ∈ 𝒮.filter (AugRibbon.IsSparse (s_base + s_res)),
          (avgCondCoeff s_base s_res Keep p U R * w R) • U.subMatrix d p ω := by
        refine Finset.sum_congr rfl fun R _ ↦ ?_
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun U _ ↦ ?_
        rw [smul_smul, mul_comm]
    _ = ∑ U ∈ 𝒮.filter (AugRibbon.IsSparse (s_base + s_res)),
          ∑ R ∈ 𝒮, (avgCondCoeff s_base s_res Keep p U R * w R) • U.subMatrix d p ω :=
        Finset.sum_comm
    _ = ∑ U ∈ 𝒮.filter (AugRibbon.IsSparse (s_base + s_res)),
          condWeight s_base s_res Keep p 𝒮 w U • U.subMatrix d p ω := by
        refine Finset.sum_congr rfl fun U _ ↦ ?_
        rw [← Finset.sum_smul]; rfl

/-- On a sparse ribbon `R`, `avgCondCoeff` is the Kronecker delta `if U = R then 1 else 0`. -/
theorem avgCondCoeff_of_sparse {n : ℕ} {s_base s_res : ℕ}
    {Keep : AugRibbon n → Finset (NonDiagEdge n) → Prop} {p : ℝ} {U R : AugRibbon n}
    (hsp : R.IsSparse (s_base + s_res)) (hne : (validResFinset Keep R).Nonempty) :
    avgCondCoeff s_base s_res Keep p U R = @ite ℝ (U = R) (Classical.propDecidable _) 1 0 := by
  classical
  have hpos : ((validResFinset Keep R).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hne).ne'
  unfold avgCondCoeff
  have hconst : ∀ F ∈ validResFinset Keep R,
      singleCondCoeff s_base s_res p F U R = if U = R then 1 else 0 := fun _ _ ↦ by
    simp [singleCondCoeff, hsp]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ hpos, one_mul]

/-- Magnitude bound for `avgCondCoeff` on a non-sparse ribbon `R`. -/
theorem avgCondCoeff_abs_le {n : ℕ} {s_base s_res : ℕ}
    {Keep : AugRibbon n → Finset (NonDiagEdge n) → Prop} {p : ℝ}
    (hp0 : 0 < p) (hp12 : p ≤ 1 / 2) {U R : AugRibbon n}
    (hnotsp : ¬ R.IsSparse (s_base + s_res))
    (hne : (validResFinset Keep R).Nonempty)
    (hcard : ∀ F ∈ validResFinset Keep R,
      F.card ≤ s_res * R.nonABVerts.card ∧
        R.toRibbon.edgeSupport \ F ⊆ edgesInside R.nonABVerts) :
    |avgCondCoeff s_base s_res Keep p U R| ≤
      (2 * (R.V.card : ℝ) ^ 2 * Real.sqrt p) ^
        (R.toRibbon.edgeSupport.card - U.toRibbon.edgeSupport.card) := by
  classical
  have hpos : (0 : ℝ) < (validResFinset Keep R).card := Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
  unfold avgCondCoeff
  rw [abs_mul, abs_of_pos (inv_pos.mpr hpos)]
  calc ((validResFinset Keep R).card : ℝ)⁻¹ *
        |∑ F ∈ validResFinset Keep R, singleCondCoeff s_base s_res p F U R|
      ≤ ((validResFinset Keep R).card : ℝ)⁻¹ *
        ∑ F ∈ validResFinset Keep R, |singleCondCoeff s_base s_res p F U R| := by
        gcongr; exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ((validResFinset Keep R).card : ℝ)⁻¹ *
        ∑ _F ∈ validResFinset Keep R,
          (2 * (R.V.card : ℝ) ^ 2 * Real.sqrt p) ^
            (R.toRibbon.edgeSupport.card - U.toRibbon.edgeSupport.card) := by
        gcongr with F hF
        exact singleCondCoeff_abs_le hp0 hp12
          (Finset.mem_powerset.mp (Finset.mem_filter.mp hF).1) (hcard F hF) hnotsp
    _ = _ := by
        rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]

/-- **Conditioning perturbation bound (`lem:conditioning-is-negligible`, `psdness.tex:854-879`)**:
for any sparse `U ∈ 𝒮` with `|V(U)| ≤ D_V` and standard weight `w R = m(R) * λ(R)`,
`|condWeight U - w U| ≤ 8 * D_V^4 * p * |w U|`. -/
theorem condWeight_sub_abs_le {n D_V s_base s_res : ℕ} {k p : ℝ}
    (hp0 : 0 < p) (hp12 : p ≤ 1 / 2) (hsmall : 8 * (D_V : ℝ) ^ 4 * p ≤ 1)
    {Keep : AugRibbon n → Finset (NonDiagEdge n) → Prop}
    {𝒮 : Finset (AugRibbon n)} {U : AugRibbon n}
    (hU𝒮 : U ∈ 𝒮) (hUsp : U.IsSparse (s_base + s_res))
    (hUV : U.V.card ≤ D_V)
    (h𝒮 : ∀ R ∈ 𝒮, R.toRibbon.IsProper ∧ (validResFinset Keep R).Nonempty ∧
      ∀ F ∈ validResFinset Keep R,
        F.card ≤ s_res * R.nonABVerts.card ∧
          R.toRibbon.edgeSupport \ F ⊆ edgesInside R.nonABVerts) :
    let w : AugRibbon n → ℝ := fun R ↦ AugRibbon.mFactor p R.toRibbon * ribbonCoeff k p R.toRibbon
    |condWeight s_base s_res Keep p 𝒮 w U - w U| ≤ 8 * (D_V : ℝ) ^ 4 * p * |w U| := by
  classical
  intro w
  set 𝒮_super := 𝒮.filter fun R ↦ U.IsSubRibbon R ∧ ¬ R.IsSparse (s_base + s_res)
  have hdiff : condWeight s_base s_res Keep p 𝒮 w U - w U =
      ∑ R ∈ 𝒮_super, avgCondCoeff s_base s_res Keep p U R * w R := by
    unfold condWeight
    rw [← Finset.add_sum_erase _ _ hU𝒮, avgCondCoeff_of_sparse hUsp (h𝒮 U hU𝒮).2.1,
      ite_eq_left rfl, one_mul, add_sub_cancel_left]
    symm
    refine Finset.sum_subset ?_ fun R hR hnot ↦ ?_
    · intro R hR
      obtain ⟨hR𝒮, _, hnotsp⟩ := Finset.mem_filter.mp hR
      exact Finset.mem_erase.mpr ⟨fun hEq ↦ hnotsp (hEq ▸ hUsp), hR𝒮⟩
    · obtain ⟨hne, hR𝒮⟩ := Finset.mem_erase.mp hR
      by_cases hRsp : R.IsSparse (s_base + s_res)
      · rw [avgCondCoeff_of_sparse hRsp (h𝒮 R hR𝒮).2.1, ite_eq_right hne.symm, zero_mul]
      · have hnotSub : ¬ U.IsSubRibbon R := fun hsub ↦
          hnot (Finset.mem_filter.mpr ⟨hR𝒮, hsub, hRsp⟩)
        have hzero : avgCondCoeff s_base s_res Keep p U R = 0 := by
          unfold avgCondCoeff
          have : ∑ F ∈ validResFinset Keep R, singleCondCoeff s_base s_res p F U R = 0 :=
            Finset.sum_eq_zero fun F _ ↦
              singleCondCoeff_eq_zero_of_not_sub s_base s_res p F (h𝒮 R hR𝒮).1 hnotSub
          rw [this, mul_zero]
        rw [hzero, zero_mul]
  rw [hdiff]
  -- Express `w R = (√(p/(1-p)))^{|E(R) \ E(U)|} * w U` and map `R ↦ E(R) \ E(U)` into `A.powerset`!
  set A := edgesInside U.V \ U.toRibbon.edgeSupport
  let c : Finset (NonDiagEdge n) → ℝ := fun E_extra ↦
    if h : ∃ R ∈ 𝒮_super, R.toRibbon.edgeSupport \ U.toRibbon.edgeSupport = E_extra then
      avgCondCoeff s_base s_res Keep p U (Classical.choose h)
    else 0
  have hsuper_extra : ∀ R ∈ 𝒮_super,
      R.toRibbon.edgeSupport \ U.toRibbon.edgeSupport ∈ A.powerset.filter Finset.Nonempty := by
    intro R hR
    obtain ⟨_, hsub, hnotsp⟩ := Finset.mem_filter.mp hR
    have hEsub : R.toRibbon.edgeSupport \ U.toRibbon.edgeSupport ⊆ A := by
      intro e he
      obtain ⟨heR, henotU⟩ := Finset.mem_sdiff.mp he
      exact Finset.mem_sdiff.mpr ⟨mem_edgesInside.mpr fun v hv ↦
        hsub.1 ▸ R.hE e (Multiset.mem_toFinset.mp heR) v hv, henotU⟩
    have hne_extra : (R.toRibbon.edgeSupport \ U.toRibbon.edgeSupport).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
      have hEqE : R.toRibbon.edgeSupport = U.toRibbon.edgeSupport :=
        Finset.Subset.antisymm hempty hsub.2.2.2.2.2.2.2
      have hRsp : R.IsSparse (s_base + s_res) := by
        unfold AugRibbon.IsSparse AugRibbon.nonABEdges AugRibbon.nonABVerts at hUsp ⊢
        rw [hEqE, ← hsub.1, ← hsub.2.1, ← hsub.2.2.1]; exact hUsp
      exact hnotsp hRsp
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hEsub, hne_extra⟩
  have hsuper_inj : ∀ R₁ ∈ 𝒮_super, ∀ R₂ ∈ 𝒮_super,
      R₁.toRibbon.edgeSupport \ U.toRibbon.edgeSupport =
        R₂.toRibbon.edgeSupport \ U.toRibbon.edgeSupport → R₁ = R₂ := by
    intro R₁ hR₁ R₂ hR₂ hEq
    have hsub₁ := (Finset.mem_filter.mp hR₁).2.1
    have hsub₂ := (Finset.mem_filter.mp hR₂).2.1
    have hEeq : R₁.toRibbon.edgeSupport = R₂.toRibbon.edgeSupport := by
      rw [← Finset.union_sdiff_of_subset hsub₁.2.2.2.2.2.2.2,
        ← Finset.union_sdiff_of_subset hsub₂.2.2.2.2.2.2.2, hEq]
    apply AugRibbon.ext
    · exact hsub₁.1.symm.trans hsub₂.1
    · exact hsub₁.2.1.symm.trans hsub₂.2.1
    · exact hsub₁.2.2.1.symm.trans hsub₂.2.2.1
    · have h1 : R₁.E = R₁.toRibbon.edgeSupport.val := by
        simp only [Ribbon.edgeSupport_eq, AugRibbon.toRibbon_E,
          Multiset.toFinset_val]
        exact (Multiset.dedup_eq_self.mpr (Ribbon.isProper_iff.mp hsub₁.2.2.2.2.2.2.1)).symm
      have h2 : R₂.E = R₂.toRibbon.edgeSupport.val := by
        simp only [Ribbon.edgeSupport_eq, AugRibbon.toRibbon_E,
          Multiset.toFinset_val]
        exact (Multiset.dedup_eq_self.mpr (Ribbon.isProper_iff.mp hsub₂.2.2.2.2.2.2.1)).symm
      rw [h1, h2, hEeq]
    · exact hsub₁.2.2.2.1.symm.trans hsub₂.2.2.2.1
    · exact hsub₁.2.2.2.2.1.symm.trans hsub₂.2.2.2.2.1
  have hc_bound : ∀ E_extra : Finset (NonDiagEdge n),
      |c E_extra| ≤ (2 * (U.toRibbon.V.card : ℝ) ^ 2 * Real.sqrt p) ^ E_extra.card := by
    intro E_extra
    dsimp only [c]
    split_ifs with h
    · set R := Classical.choose h
      have hspec := Classical.choose_spec h
      have hR𝒮 := (Finset.mem_filter.mp hspec.1).1
      have hsub := (Finset.mem_filter.mp hspec.1).2.1
      have hnotsp := (Finset.mem_filter.mp hspec.1).2.2
      have hcard_eq : E_extra.card = R.toRibbon.edgeSupport.card - U.toRibbon.edgeSupport.card := by
        rw [← hspec.2, Finset.card_sdiff_of_subset hsub.2.2.2.2.2.2.2]
      rw [hcard_eq, show U.toRibbon.V.card = R.V.card from congrArg Finset.card hsub.1]
      exact avgCondCoeff_abs_le hp0 hp12 hnotsp (h𝒮 R hR𝒮).2.1 (h𝒮 R hR𝒮).2.2
    · rw [abs_zero]; positivity
  have hneg := conditioning_is_negligible hp0 hp12 U.toRibbon hUV hsmall c hc_bound
  calc |∑ R ∈ 𝒮_super, avgCondCoeff s_base s_res Keep p U R * w R|
      ≤ ∑ R ∈ 𝒮_super, |avgCondCoeff s_base s_res Keep p U R * w R| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = (∑ R ∈ 𝒮_super,
          (Real.sqrt (p / (1 - p))) ^
            (R.toRibbon.edgeSupport \ U.toRibbon.edgeSupport).card *
            |avgCondCoeff s_base s_res Keep p U R|) * |w U| := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun R hR ↦ ?_
        have hsub := (Finset.mem_filter.mp hR).2.1
        have hw := AugRibbon.weights_of_isSubRibbon hsub k p
        have hcard_s : (R.toRibbon.edgeSupport \ U.toRibbon.edgeSupport).card =
            R.toRibbon.edgeSupport.card - U.toRibbon.edgeSupport.card :=
          Finset.card_sdiff_of_subset hsub.2.2.2.2.2.2.2
        have hwR : w R = (Real.sqrt (p / (1 - p))) ^
            (R.toRibbon.edgeSupport \ U.toRibbon.edgeSupport).card * w U := by
          simp only [w, hw.1, hw.2, hcard_s]; ring
        rw [hwR, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg (Real.sqrt_nonneg _) _)]
        ring
    _ ≤ (∑ E_extra ∈ A.powerset.filter Finset.Nonempty,
          (Real.sqrt (p / (1 - p))) ^ E_extra.card * |c E_extra|) * |w U| := by
        gcongr
        have hsum_img : ∑ R ∈ 𝒮_super,
              (Real.sqrt (p / (1 - p))) ^
                (R.toRibbon.edgeSupport \ U.toRibbon.edgeSupport).card *
                |avgCondCoeff s_base s_res Keep p U R| =
            ∑ E_extra ∈ 𝒮_super.image (fun R ↦ R.toRibbon.edgeSupport \ U.toRibbon.edgeSupport),
              (Real.sqrt (p / (1 - p))) ^ E_extra.card * |c E_extra| := by
          symm
          rw [Finset.sum_image (fun R₁ h₁ R₂ h₂ hEq ↦ hsuper_inj R₁ h₁ R₂ h₂ hEq)]
          refine Finset.sum_congr rfl fun R hR ↦ ?_
          congr 2
          have hex : ∃ R' ∈ 𝒮_super,
              R'.toRibbon.edgeSupport \ U.toRibbon.edgeSupport =
                R.toRibbon.edgeSupport \ U.toRibbon.edgeSupport := ⟨R, hR, rfl⟩
          simp only [c, dite_eq_left hex]
          have hchoose_eq : Classical.choose hex = R :=
            hsuper_inj _ (Classical.choose_spec hex).1 R hR (Classical.choose_spec hex).2
          rw [hchoose_eq]
        rw [hsum_img]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ by positivity)
        intro E_extra hE
        obtain ⟨R, hR, rfl⟩ := Finset.mem_image.mp hE
        exact hsuper_extra R hR
    _ ≤ 8 * (D_V : ℝ) ^ 4 * p * |w U| := by
        exact mul_le_mul_of_nonneg_right hneg (abs_nonneg _)

/-- If `U ∈ 𝒮` is sparse and has no strict superribbons in `𝒮`, then `condWeight U = w U`. -/
theorem condWeight_eq_self_of_no_proper_super {n : ℕ} {s_base s_res : ℕ}
    {Keep : AugRibbon n → Finset (NonDiagEdge n) → Prop} {p : ℝ}
    {𝒮 : Finset (AugRibbon n)} (w : AugRibbon n → ℝ) {U : AugRibbon n}
    (hU𝒮 : U ∈ 𝒮) (hUsp : U.IsSparse (s_base + s_res))
    (hneU : (validResFinset Keep U).Nonempty)
    (hprop : ∀ R ∈ 𝒮, R.toRibbon.IsProper)
    (hnosup : ∀ R ∈ 𝒮, U.IsSubRibbon R → R = U) :
    condWeight s_base s_res Keep p 𝒮 w U = w U := by
  classical
  unfold condWeight
  rw [Finset.sum_eq_single U]
  · rw [avgCondCoeff_of_sparse hUsp hneU, ite_eq_left rfl, one_mul]
  · intro R hR hne
    have hnotSub : ¬ U.IsSubRibbon R := fun hsub ↦ hne (hnosup R hR hsub)
    have hzero : avgCondCoeff s_base s_res Keep p U R = 0 := by
      unfold avgCondCoeff
      have : ∑ F ∈ validResFinset Keep R, singleCondCoeff s_base s_res p F U R = 0 :=
        Finset.sum_eq_zero fun F _ ↦
          singleCondCoeff_eq_zero_of_not_sub s_base s_res p F (hprop R hR) hnotSub
      rw [this, mul_zero]
    rw [hzero, zero_mul]
  · intro hnot; exact (hnot hU𝒮).elim

/-- **General `Equiv.Perm (Fin n)` equivariance of `condWeight`**: handles both unparameterized
families (`Keep₁ = Keep₂`, `𝒮₁ = 𝒮₂`) and `I_L`-parameterized middle-intersection families! -/
theorem condWeight_mapPerm {n : ℕ} (s_base s_res : ℕ) (p : ℝ) (σ : Equiv.Perm (Fin n))
    {Keep₁ Keep₂ : AugRibbon n → Finset (NonDiagEdge n) → Prop}
    {𝒮₁ 𝒮₂ : Finset (AugRibbon n)} {w₁ w₂ : AugRibbon n → ℝ}
    (hKeep : ∀ R F, Keep₂ (R.mapPerm σ) (F.map (permEdgeEmb σ)) ↔ Keep₁ R F)
    (h𝒮 : ∀ R, R.mapPerm σ ∈ 𝒮₂ ↔ R ∈ 𝒮₁)
    (hw : ∀ R ∈ 𝒮₁, w₂ (R.mapPerm σ) = w₁ R) (U : AugRibbon n) :
    condWeight s_base s_res Keep₂ p 𝒮₂ w₂ (U.mapPerm σ) =
      condWeight s_base s_res Keep₁ p 𝒮₁ w₁ U := by
  classical
  have hres_eq : ∀ R : AugRibbon n,
      validResFinset Keep₂ (R.mapPerm σ) =
        (validResFinset Keep₁ R).image (fun F ↦ F.map (permEdgeEmb σ)) := by
    intro R
    ext F'
    simp only [validResFinset, Finset.mem_filter, Finset.mem_powerset, Finset.mem_image,
      AugRibbon.mapPerm_toRibbon, Ribbon.mapPerm_edgeSupport]
    constructor
    · rintro ⟨hsub, hK⟩
      let F := F'.map (permEdgeEmb σ⁻¹)
      have hFmap : F.map (permEdgeEmb σ) = F' := by
        ext e
        simp only [F, Finset.mem_map]
        constructor
        · rintro ⟨_, ⟨e₀, he₀, rfl⟩, rfl⟩
          rw [← permEdgeEmb_mul, mul_inv_cancel, permEdgeEmb_one]; exact he₀
        · intro he
          exact ⟨permEdgeEmb σ⁻¹ e, ⟨e, he, rfl⟩, by
            rw [← permEdgeEmb_mul, mul_inv_cancel, permEdgeEmb_one]; rfl⟩
      have hFsub : F ⊆ R.toRibbon.edgeSupport := by
        rw [← Finset.map_subset_map (f := permEdgeEmb σ), hFmap]
        exact hsub
      exact ⟨F, ⟨hFsub, (hKeep R F).mp (hFmap.symm ▸ hK)⟩, hFmap⟩
    · rintro ⟨F, ⟨hFsub, hK⟩, rfl⟩
      exact ⟨Finset.map_subset_map.mpr hFsub, (hKeep R F).mpr hK⟩
  have havg : ∀ R : AugRibbon n,
      avgCondCoeff s_base s_res Keep₂ p (U.mapPerm σ) (R.mapPerm σ) =
        avgCondCoeff s_base s_res Keep₁ p U R := by
    intro R
    unfold avgCondCoeff
    have hinj : Function.Injective (fun F : Finset (NonDiagEdge n) ↦ F.map (permEdgeEmb σ)) :=
      fun _ _ h ↦ Finset.map_inj.mp h
    rw [hres_eq R, Finset.card_image_of_injective _ hinj,
      Finset.sum_image (fun a _ b _ h ↦ hinj h)]
    congr 1
    exact Finset.sum_congr rfl fun F _ ↦ singleCondCoeff_mapPerm s_base s_res p σ F U R
  unfold condWeight
  symm
  refine Finset.sum_bij (fun R _ ↦ R.mapPerm σ) (fun R hR ↦ (h𝒮 R).mpr hR)
    (fun R₁ _ R₂ _ h ↦ AugRibbon.mapPerm_injective σ h) ?_ ?_
  · intro R' hR'
    refine ⟨R'.mapPerm σ⁻¹, (h𝒮 _).mp ?_, ?_⟩
    · simpa [← AugRibbon.mapPerm_mul, AugRibbon.mapPerm_one] using hR'
    · simp [← AugRibbon.mapPerm_mul, AugRibbon.mapPerm_one]
  · intro R hR
    rw [havg R, hw R hR]

/-! ### Permutation invariance of graph-theoretic ribbon predicates -/

/-- `Ribbon.mapPerm` acts by graph isomorphism `σ` on `simpleGraph`. -/
theorem Ribbon.mapPerm_simpleGraph_adj {n : ℕ} (σ : Equiv.Perm (Fin n)) (R : Ribbon n)
    (u v : Fin n) :
    (R.mapPerm σ).simpleGraph.Adj u v ↔ R.simpleGraph.Adj (σ.symm u) (σ.symm v) := by
  simp only [Ribbon.simpleGraph_adj, Ribbon.mapPerm, Multiset.mem_map]
  constructor
  · rintro ⟨hne, e₀, he₀, hEq⟩
    have hne' : σ.symm u ≠ σ.symm v := fun h ↦ hne (σ.symm.injective h)
    refine ⟨hne', ?_⟩
    have heq : (⟨s(σ.symm u, σ.symm v), Sym2.mk_isDiag_iff.not.mpr hne'⟩ : NonDiagEdge n) = e₀ := by
      apply (permEdgeEmb σ).injective
      rw [hEq, permEdgeEmb_mk σ hne']
      apply Subtype.ext; simp
    exact heq ▸ he₀
  · rintro ⟨hne', hmem⟩
    have hne : u ≠ v := fun h ↦ hne' (by rw [h])
    refine ⟨hne, ⟨s(σ.symm u, σ.symm v), Sym2.mk_isDiag_iff.not.mpr hne'⟩, hmem, ?_⟩
    rw [permEdgeEmb_mk σ hne']; apply Subtype.ext; simp

/-- `Ribbon.mapPerm σ` preserves `Reachable`. -/
theorem Ribbon.mapPerm_reachable {n : ℕ} (σ : Equiv.Perm (Fin n)) (R : Ribbon n) (u v : Fin n) :
    (R.mapPerm σ).simpleGraph.Reachable u v ↔ R.simpleGraph.Reachable (σ.symm u) (σ.symm v) := by
  constructor
  · rintro ⟨w⟩
    exact ⟨w.map ⟨σ.symm, fun h ↦ (Ribbon.mapPerm_simpleGraph_adj σ R _ _).mp h⟩⟩
  · rintro ⟨w⟩
    have hw : (R.mapPerm σ).simpleGraph.Walk (σ (σ.symm u)) (σ (σ.symm v)) :=
      w.map ⟨σ, fun h ↦ (Ribbon.mapPerm_simpleGraph_adj σ R _ _).mpr (by simpa using h)⟩
    simpa using hw.reachable

/-- `Ribbon.mapPerm σ` preserves `IsVertexSep`. -/
theorem Ribbon.mapPerm_isVertexSep {n : ℕ} (σ : Equiv.Perm (Fin n)) (R : Ribbon n)
    (X Y S : Finset (Fin n)) :
    IsVertexSep (R.mapPerm σ).simpleGraph (X.map σ.toEmbedding) (Y.map σ.toEmbedding)
      (S.map σ.toEmbedding) ↔ IsVertexSep R.simpleGraph X Y S := by
  constructor
  · intro hsep a ha b hb w
    let hw : (R.mapPerm σ).simpleGraph.Walk (σ a) (σ b) :=
      w.map ⟨σ, fun h ↦ (Ribbon.mapPerm_simpleGraph_adj σ R _ _).mpr (by simpa using h)⟩
    obtain ⟨z, hz, hzS⟩ := hsep (σ a) (Finset.mem_map_of_mem _ ha)
      (σ b) (Finset.mem_map_of_mem _ hb) hw
    rw [SimpleGraph.Walk.support_map, List.mem_map] at hz
    obtain ⟨x, hx, rfl⟩ := hz
    exact ⟨x, hx, by simpa using hzS⟩
  · intro hsep a ha b hb w
    obtain ⟨a₀, ha₀, rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨b₀, hb₀, rfl⟩ := Finset.mem_map.mp hb
    let hw0 : R.simpleGraph.Walk (σ.symm (σ a₀)) (σ.symm (σ b₀)) :=
      w.map ⟨σ.symm, fun h ↦ (Ribbon.mapPerm_simpleGraph_adj σ R _ _).mp h⟩
    let hw1 : R.simpleGraph.Walk a₀ b₀ := hw0.copy (σ.symm_apply_apply a₀) (σ.symm_apply_apply b₀)
    obtain ⟨z, hz, hzS⟩ := hsep a₀ ha₀ b₀ hb₀ hw1
    have hsup : z ∈ w.support.map σ.symm := by
      have h1 : hw1.support = hw0.support := SimpleGraph.Walk.support_copy ..
      rw [h1, SimpleGraph.Walk.support_map] at hz; exact hz
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hsup
    refine ⟨y, hy, Finset.mem_map.mpr ⟨σ.symm y, hzS, by simp⟩⟩

/-- `Ribbon.mapPerm σ` preserves `mvsCard`. -/
theorem Ribbon.mapPerm_mvsCard {n : ℕ} (σ : Equiv.Perm (Fin n)) (R : Ribbon n)
    (X Y : Finset (Fin n)) :
    mvsCard (R.mapPerm σ).simpleGraph (X.map σ.toEmbedding) (Y.map σ.toEmbedding) =
      mvsCard R.simpleGraph X Y := by
  apply le_antisymm
  · obtain ⟨S, hSsep, hScard⟩ := exists_mvs R.simpleGraph X Y
    have hS' := (Ribbon.mapPerm_isVertexSep σ R X Y S).mpr hSsep
    exact (mvsCard_le_card hS').trans (by rw [Finset.card_map, hScard])
  · obtain ⟨S', hS'sep, hS'card⟩ :=
      exists_mvs (R.mapPerm σ).simpleGraph (X.map σ.toEmbedding) (Y.map σ.toEmbedding)
    let S := S'.map σ.symm.toEmbedding
    have hSm : S.map σ.toEmbedding = S' := by ext x; simp [S]
    have hSsep := (Ribbon.mapPerm_isVertexSep σ R X Y S).mp (hSm.symm ▸ hS'sep)
    exact (mvsCard_le_card hSsep).trans (by rw [Finset.card_map, hS'card])

/-- `Ribbon.mapPerm σ` preserves `IsMinVertexSep`. -/
theorem Ribbon.mapPerm_isMinVertexSep {n : ℕ} (σ : Equiv.Perm (Fin n)) (R : Ribbon n)
    (X Y S : Finset (Fin n)) :
    IsMinVertexSep (R.mapPerm σ).simpleGraph (X.map σ.toEmbedding) (Y.map σ.toEmbedding)
      (S.map σ.toEmbedding) ↔ IsMinVertexSep R.simpleGraph X Y S := by
  simp only [isMinVertexSep_iff, Ribbon.mapPerm_isVertexSep, Ribbon.mapPerm_mvsCard,
    Finset.card_map]

/-- `Ribbon.mapPerm σ` preserves `IsLeft`, `IsMiddle`, and `IsMidSkeleton`. -/
theorem Ribbon.mapPerm_isLeft {n : ℕ} (σ : Equiv.Perm (Fin n)) (R : Ribbon n) :
    (R.mapPerm σ).IsLeft ↔ R.IsLeft := by
  have h1 : (R.mapPerm σ).IsProper ↔ R.IsProper := Ribbon.mapPerm_isProper σ R
  have h2 : (∀ S ⊆ (R.mapPerm σ).V,
        IsMinVertexSep (R.mapPerm σ).simpleGraph (R.mapPerm σ).A (R.mapPerm σ).B S ↔
          S = (R.mapPerm σ).B) ↔
      (∀ S ⊆ R.V, IsMinVertexSep R.simpleGraph R.A R.B S ↔ S = R.B) := by
    constructor
    · intro h S hSV
      have h' := h (S.map σ.toEmbedding) (Finset.map_subset_map.mpr hSV)
      rw [show (R.mapPerm σ).A = R.A.map σ.toEmbedding from rfl,
        show (R.mapPerm σ).B = R.B.map σ.toEmbedding from rfl,
        Ribbon.mapPerm_isMinVertexSep, Finset.map_inj] at h'
      exact h'
    · intro h S' hS'V
      let S := S'.map σ.symm.toEmbedding
      have hSm : S.map σ.toEmbedding = S' := by ext x; simp [S]
      have hSV : S ⊆ R.V := by
        rw [← Finset.map_subset_map (f := σ.toEmbedding), hSm]; exact hS'V
      have h' := h S hSV
      rw [← hSm, show (R.mapPerm σ).A = R.A.map σ.toEmbedding from rfl,
        show (R.mapPerm σ).B = R.B.map σ.toEmbedding from rfl,
        Ribbon.mapPerm_isMinVertexSep, Finset.map_inj]
      exact h'
  have h3 : (∀ e ∈ (R.mapPerm σ).E, ¬ ∀ v ∈ e.1, v ∈ (R.mapPerm σ).B) ↔
      (∀ e ∈ R.E, ¬ ∀ v ∈ e.1, v ∈ R.B) := by
    constructor
    · intro h e he hall
      refine h (permEdgeEmb σ e) (Multiset.mem_map_of_mem _ he) fun v hv ↦ ?_
      exact Finset.mem_map.mpr ⟨σ.symm v, hall _ ((mem_permEdgeEmb_iff σ e v).mp hv), by simp⟩
    · intro h e' he' hall
      obtain ⟨e, he, rfl⟩ := Multiset.mem_map.mp he'
      refine h e he fun v hv ↦ ?_
      have h1 := hall (σ v) ((mem_permEdgeEmb_iff σ e (σ v)).mpr (by simpa using hv))
      simpa [Ribbon.mapPerm] using h1
  have h4 : (∀ v ∈ (R.mapPerm σ).V, v ∉ (R.mapPerm σ).B →
        v ∈ reachableAvoiding (R.mapPerm σ).simpleGraph (R.mapPerm σ).A (R.mapPerm σ).B) ↔
      (∀ v ∈ R.V, v ∉ R.B → v ∈ reachableAvoiding R.simpleGraph R.A R.B) := by
    have hreach : ∀ v : Fin n,
        σ v ∈ reachableAvoiding (R.mapPerm σ).simpleGraph (R.mapPerm σ).A (R.mapPerm σ).B ↔
          v ∈ reachableAvoiding R.simpleGraph R.A R.B := by
      intro v
      simp only [mem_reachableAvoiding]
      constructor
      · rintro ⟨a', ha', w, hno⟩
        obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp ha'
        let hw0 : R.simpleGraph.Walk (σ.symm (σ a)) (σ.symm (σ v)) :=
          w.map ⟨σ.symm, fun h ↦ (Ribbon.mapPerm_simpleGraph_adj σ R _ _).mp h⟩
        let hw : R.simpleGraph.Walk a v :=
          hw0.copy (σ.symm_apply_apply a) (σ.symm_apply_apply v)
        refine ⟨a, ha, hw, fun z hz hzB ↦ ?_⟩
        have hsup : z ∈ w.support.map σ.symm := by
          have h1 : hw.support = hw0.support := SimpleGraph.Walk.support_copy ..
          rw [h1, SimpleGraph.Walk.support_map] at hz; exact hz
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hsup
        exact hno y hy (Finset.mem_map.mpr ⟨σ.symm y, hzB, by simp⟩)
      · rintro ⟨a, ha, w, hno⟩
        let hw : (R.mapPerm σ).simpleGraph.Walk (σ a) (σ v) :=
          w.map ⟨σ, fun h ↦ (Ribbon.mapPerm_simpleGraph_adj σ R _ _).mpr (by simpa using h)⟩
        refine ⟨σ a, Finset.mem_map_of_mem _ ha, hw, fun z hz hzB ↦ ?_⟩
        rw [SimpleGraph.Walk.support_map, List.mem_map] at hz
        obtain ⟨x, hx, rfl⟩ := hz
        change σ x ∈ (R.mapPerm σ).B at hzB
        exact hno x hx (by simpa [Ribbon.mapPerm] using hzB)
    constructor
    · intro h v hv hvB
      exact (hreach v).mp
        (h (σ v) (Finset.mem_map_of_mem _ hv) (by simpa [Ribbon.mapPerm] using hvB))
    · intro h v' hv' hv'B
      obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hv'
      exact (hreach v).mpr (h v hv fun hvB ↦ hv'B (Finset.mem_map_of_mem _ hvB))
  simp only [Ribbon.isLeft_iff]
  exact ⟨fun ⟨a, b, c, d⟩ ↦ ⟨h1.mp a, h2.mp b, h3.mp c, h4.mp d⟩,
    fun ⟨a, b, c, d⟩ ↦ ⟨h1.mpr a, h2.mpr b, h3.mpr c, h4.mpr d⟩⟩

/-- `Ribbon.mapPerm σ` preserves `IsMiddle`. -/
theorem Ribbon.mapPerm_isMiddle {n : ℕ} (σ : Equiv.Perm (Fin n)) (R : Ribbon n) :
    (R.mapPerm σ).IsMiddle ↔ R.IsMiddle := by
  have hlm : ∀ X Y : Finset (Fin n),
      IsLeftmostMVS (R.mapPerm σ).simpleGraph (X.map σ.toEmbedding) (Y.map σ.toEmbedding)
        (X.map σ.toEmbedding) ↔ IsLeftmostMVS R.simpleGraph X Y X := by
    intro X Y
    simp only [isLeftmostMVS_iff]
    rw [Ribbon.mapPerm_isMinVertexSep]
    constructor
    · intro ⟨h1, h2⟩; refine ⟨h1, fun S hS ↦ ?_⟩
      exact (Ribbon.mapPerm_isVertexSep σ R X S X).mp
        (h2 (S.map σ.toEmbedding) ((Ribbon.mapPerm_isMinVertexSep σ R X Y S).mpr hS))
    · intro ⟨h1, h2⟩; refine ⟨h1, fun S' hS' ↦ ?_⟩
      let S := S'.map σ.symm.toEmbedding
      have hSm : S.map σ.toEmbedding = S' := by ext x; simp [S]
      rw [← hSm] at hS' ⊢
      exact (Ribbon.mapPerm_isVertexSep σ R X S X).mpr
        (h2 S ((Ribbon.mapPerm_isMinVertexSep σ R X Y S).mp hS'))
  simp only [Ribbon.isMiddle_iff]
  exact ⟨fun ⟨a, b⟩ ↦ ⟨(hlm R.A R.B).mp a, (hlm R.B R.A).mp b⟩,
    fun ⟨a, b⟩ ↦ ⟨(hlm R.A R.B).mpr a, (hlm R.B R.A).mpr b⟩⟩

/-- `Ribbon.mapPerm σ` commutes with `midEdges`, `midSkeleton`, `connFromOuter`, and `disconnComps`.
-/
theorem Ribbon.mapPerm_midEdges {n : ℕ} (σ : Equiv.Perm (Fin n)) (R : Ribbon n) :
    (R.mapPerm σ).midEdges = R.midEdges.map (permEdgeEmb σ) := by
  ext e'
  simp only [Ribbon.midEdges_eq, Ribbon.mapPerm_edgeSupport, Finset.mem_filter, Finset.mem_map]
  constructor
  · rintro ⟨⟨e, he, rfl⟩, hA, hB, hAB⟩
    refine ⟨e, ⟨he, ?_, ?_, ?_⟩, rfl⟩
    · intro hall; exact hA fun v hv ↦ Finset.mem_map.mpr
        ⟨σ.symm v, hall _ ((mem_permEdgeEmb_iff σ e v).mp hv), by simp⟩
    · intro hall; exact hB fun v hv ↦ Finset.mem_map.mpr
        ⟨σ.symm v, hall _ ((mem_permEdgeEmb_iff σ e v).mp hv), by simp⟩
    · intro v hv hvAB
      exact hAB (σ v) ((mem_permEdgeEmb_iff σ e (σ v)).mpr (by simpa using hv))
        (Finset.mem_inter.mpr ⟨Finset.mem_map_of_mem _ (Finset.mem_inter.mp hvAB).1,
          Finset.mem_map_of_mem _ (Finset.mem_inter.mp hvAB).2⟩)
  · rintro ⟨e, ⟨he, hA, hB, hAB⟩, rfl⟩
    refine ⟨⟨e, he, rfl⟩, ?_, ?_, ?_⟩
    · intro hall; exact hA fun v hv ↦ by
        have := hall (σ v) ((mem_permEdgeEmb_iff σ e (σ v)).mpr (by simpa using hv))
        simpa [Ribbon.mapPerm] using this
    · intro hall; exact hB fun v hv ↦ by
        have := hall (σ v) ((mem_permEdgeEmb_iff σ e (σ v)).mpr (by simpa using hv))
        simpa [Ribbon.mapPerm] using this
    · intro v hv hvAB
      have hv1 : σ.symm v ∈ R.A := by
        have := (Finset.mem_inter.mp hvAB).1
        obtain ⟨a, ha, hEq⟩ := Finset.mem_map.mp this
        have : σ.symm v = a := σ.symm_apply_eq.mpr hEq.symm
        exact this ▸ ha
      have hv2 : σ.symm v ∈ R.B := by
        have := (Finset.mem_inter.mp hvAB).2
        obtain ⟨b, hb, hEq⟩ := Finset.mem_map.mp this
        have : σ.symm v = b := σ.symm_apply_eq.mpr hEq.symm
        exact this ▸ hb
      exact hAB (σ.symm v) ((mem_permEdgeEmb_iff σ e v).mp hv) (Finset.mem_inter.mpr ⟨hv1, hv2⟩)

/-- `Ribbon.mapPerm σ` commutes with `midSkeleton`. -/
theorem Ribbon.mapPerm_midSkeleton {n : ℕ} (σ : Equiv.Perm (Fin n)) (R : Ribbon n) :
    (R.mapPerm σ).midSkeleton = R.midSkeleton.mapPerm σ := by
  apply Ribbon.ext
  · rfl
  · change (R.mapPerm σ).midEdges.val = R.midEdges.val.map (permEdgeEmb σ)
    rw [Ribbon.mapPerm_midEdges]; rfl
  · rfl
  · rfl

/-- `Ribbon.mapPerm σ` preserves `IsMidSkeleton`. -/
theorem Ribbon.mapPerm_isMidSkeleton {n : ℕ} (σ : Equiv.Perm (Fin n)) (R : Ribbon n) :
    (R.mapPerm σ).IsMidSkeleton ↔ R.IsMidSkeleton := by
  simp only [Ribbon.isMidSkeleton_iff, Ribbon.mapPerm_isProper, Ribbon.mapPerm_edgeSupport,
    Ribbon.mapPerm_midEdges, Finset.map_inj]

/-- `Ribbon.mapPerm σ` commutes with `connFromOuter`. -/
theorem Ribbon.mapPerm_connFromOuter {n : ℕ} (σ : Equiv.Perm (Fin n)) (R : Ribbon n) :
    (R.mapPerm σ).connFromOuter = R.connFromOuter.map σ.toEmbedding := by
  classical
  ext v'
  simp only [Ribbon.connFromOuter_eq, Finset.mem_filter, Finset.mem_map]
  constructor
  · rintro ⟨hv'W, u', hu', hreach⟩
    have hvW : σ.symm v' ∈ R.V \ (R.A ∪ R.B) := by
      have h1 : (R.mapPerm σ).V \ ((R.mapPerm σ).A ∪ (R.mapPerm σ).B) =
          (R.V \ (R.A ∪ R.B)).map σ.toEmbedding := by
        simp [Ribbon.mapPerm, Finset.map_union, Finset.map_sdiff]
      rw [h1] at hv'W
      obtain ⟨v, hv, hEq⟩ := Finset.mem_map.mp hv'W
      have : σ.symm v' = v := σ.symm_apply_eq.mpr hEq.symm
      exact this ▸ hv
    have hu : σ.symm u' ∈ (R.A ∪ R.B) \ (R.A ∩ R.B) := by
      have h2 : ((R.mapPerm σ).A ∪ (R.mapPerm σ).B) \ ((R.mapPerm σ).A ∩ (R.mapPerm σ).B) =
          ((R.A ∪ R.B) \ (R.A ∩ R.B)).map σ.toEmbedding := by
        simp [Ribbon.mapPerm, Finset.map_union, Finset.map_inter, Finset.map_sdiff]
      rw [h2] at hu'
      obtain ⟨u, hu, hEq⟩ := Finset.mem_map.mp hu'
      have : σ.symm u' = u := σ.symm_apply_eq.mpr hEq.symm
      exact this ▸ hu
    rw [Ribbon.mapPerm_midSkeleton, Ribbon.mapPerm_reachable] at hreach
    exact ⟨σ.symm v', ⟨hvW, σ.symm u', hu, hreach⟩, by simp⟩
  · rintro ⟨v, ⟨hvW, u, hu, hreach⟩, rfl⟩
    have hv'W : σ v ∈ (R.mapPerm σ).V \ ((R.mapPerm σ).A ∪ (R.mapPerm σ).B) := by
      have h1 : (R.mapPerm σ).V \ ((R.mapPerm σ).A ∪ (R.mapPerm σ).B) =
          (R.V \ (R.A ∪ R.B)).map σ.toEmbedding := by
        simp [Ribbon.mapPerm, Finset.map_union, Finset.map_sdiff]
      rw [h1]; exact Finset.mem_map_of_mem _ hvW
    have hu' : σ u ∈ ((R.mapPerm σ).A ∪ (R.mapPerm σ).B) \ ((R.mapPerm σ).A ∩ (R.mapPerm σ).B) := by
      have h2 : ((R.mapPerm σ).A ∪ (R.mapPerm σ).B) \ ((R.mapPerm σ).A ∩ (R.mapPerm σ).B) =
          ((R.A ∪ R.B) \ (R.A ∩ R.B)).map σ.toEmbedding := by
        simp [Ribbon.mapPerm, Finset.map_union, Finset.map_inter, Finset.map_sdiff]
      rw [h2]; exact Finset.mem_map_of_mem _ hu
    refine ⟨hv'W, σ u, hu', ?_⟩
    rw [Ribbon.mapPerm_midSkeleton, Ribbon.mapPerm_reachable]
    simpa using hreach

/-- `Ribbon.mapPerm σ` commutes with `disconnComps`. -/
theorem Ribbon.mapPerm_disconnComps {n : ℕ} (σ : Equiv.Perm (Fin n)) (R : Ribbon n) :
    (R.mapPerm σ).disconnComps = R.disconnComps.image (fun C ↦ C.map σ.toEmbedding) := by
  classical
  have hdv : (R.mapPerm σ).disconnVerts = R.disconnVerts.map σ.toEmbedding := by
    rw [Ribbon.disconnVerts_eq, Ribbon.disconnVerts_eq, Ribbon.mapPerm_connFromOuter]
    simp [Ribbon.mapPerm, Finset.map_union, Finset.map_sdiff]
  ext C'
  simp only [Ribbon.disconnComps_eq, hdv, Finset.mem_image]
  constructor
  · rintro ⟨v', hv', rfl⟩
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hv'
    refine ⟨R.disconnVerts.filter (fun w ↦ R.midSkeleton.simpleGraph.Reachable v w),
      ⟨v, hv, rfl⟩, ?_⟩
    ext w'
    simp only [Finset.mem_map, Finset.mem_filter, Ribbon.mapPerm_midSkeleton,
      Ribbon.mapPerm_reachable]
    constructor
    · rintro ⟨w, ⟨hw, hr⟩, rfl⟩; exact ⟨⟨w, hw, rfl⟩, by simpa using hr⟩
    · rintro ⟨⟨w, hw, rfl⟩, hr⟩; exact ⟨w, ⟨hw, by simpa using hr⟩, rfl⟩
  · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    refine ⟨σ v, Finset.mem_map_of_mem _ hv, ?_⟩
    ext w'
    simp only [Finset.mem_map, Finset.mem_filter, Ribbon.mapPerm_midSkeleton,
      Ribbon.mapPerm_reachable]
    constructor
    · rintro ⟨⟨w, hw, rfl⟩, hr⟩; exact ⟨w, ⟨hw, by simpa using hr⟩, rfl⟩
    · rintro ⟨w, ⟨hw, hr⟩, rfl⟩; exact ⟨⟨w, hw, rfl⟩, by simpa using hr⟩

/-- `Ribbon.mapPerm σ` commutes with `augLeftOfMid`. -/
theorem augLeftOfMid_mapPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) (L₀ : Ribbon n) :
    augLeftOfMid (L₀.mapPerm σ) = (augLeftOfMid L₀).mapPerm σ := by
  have hedges : ∀ S : Finset (Fin n),
      edgesInside (S.map σ.toEmbedding) = (edgesInside S).map (permEdgeEmb σ) := fun S ↦ by
    ext e'
    simp only [Finset.mem_map, mem_edgesInside]
    constructor
    · intro h
      refine ⟨permEdgeEmb σ⁻¹ e', fun v hv ↦ ?_,
        by rw [← permEdgeEmb_mul, mul_inv_cancel, permEdgeEmb_one]; rfl⟩
      have hv' : σ v ∈ e'.1 := by
        have := (mem_permEdgeEmb_iff σ⁻¹ e' v).mp hv
        simpa [Equiv.Perm.inv_def] using this
      obtain ⟨x, hx, hEq⟩ := h (σ v) hv'
      have : x = v := σ.injective hEq
      exact this ▸ hx
    · rintro ⟨e, he, rfl⟩ v hv
      exact ⟨σ.symm v, he _ ((mem_permEdgeEmb_iff σ e v).mp hv), by simp⟩
  have hbd : (L₀.mapPerm σ).bdEdges = L₀.bdEdges.map (permEdgeEmb σ) := by
    simp [Ribbon.bdEdges_eq, Ribbon.mapPerm, hedges, Finset.map_union]
  have hab : (L₀.mapPerm σ).abEdges = L₀.abEdges.map (permEdgeEmb σ) := by
    have hcross : ∀ X Y : Finset (Fin n),
        crossEdges (X.map σ.toEmbedding) (Y.map σ.toEmbedding) =
          (crossEdges X Y).map (permEdgeEmb σ) := fun X Y ↦ by
      ext e'
      simp only [Finset.mem_map, mem_crossEdges]
      constructor
      · rintro ⟨⟨_, ⟨u, hu, rfl⟩, hu'e⟩, ⟨_, ⟨v, hv, rfl⟩, hv'e⟩⟩
        refine ⟨permEdgeEmb σ⁻¹ e', ⟨⟨u, hu, ?_⟩, ⟨v, hv, ?_⟩⟩,
          by rw [← permEdgeEmb_mul, mul_inv_cancel, permEdgeEmb_one]; rfl⟩
        · exact (mem_permEdgeEmb_iff σ⁻¹ e' u).mpr (by simpa [Equiv.Perm.inv_def] using hu'e)
        · exact (mem_permEdgeEmb_iff σ⁻¹ e' v).mpr (by simpa [Equiv.Perm.inv_def] using hv'e)
      · rintro ⟨e, ⟨⟨u, hu, hue⟩, ⟨v, hv, hve⟩⟩, rfl⟩
        exact ⟨⟨σ u, ⟨u, hu, rfl⟩, (mem_permEdgeEmb_iff σ e (σ u)).mpr (by simpa using hue)⟩,
          ⟨σ v, ⟨v, hv, rfl⟩, (mem_permEdgeEmb_iff σ e (σ v)).mpr (by simpa using hve)⟩⟩
    simp only [Ribbon.abEdges_eq, Ribbon.mapPerm]
    rw [← Finset.map_inter, ← Finset.map_union, ← Finset.map_sdiff, hcross]
  apply AugRibbon.ext
  · rfl
  · rfl
  · rfl
  · rfl
  · simp [AugRibbon.mapPerm, hbd, hab, Finset.map_union]
  · simp [AugRibbon.mapPerm]

end Papers.arxiv_2111_09250
