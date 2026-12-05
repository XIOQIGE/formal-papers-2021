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

public import Papers.arxiv_2111_09250.SparseDecomposition
public import Papers.arxiv_2111_09250.TailBound
public import Papers.arxiv_2111_09250.TraceMethod

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Ribbon-to-Shape Transport Bridges and Projection Helpers

Shared transport infrastructure bridging concrete augmented ribbons (`AugRibbon n`) to canonical
augmented shapes (`AugShape.ofRibbon R`), used across `MiddleBounds`, `IntersectionBounds`, and
`TruncationAndL`:

- `quadForm_abs_le_opNorm_proj`: non-symmetric projection quadratic-form bound.
- `bernoulliAverage_exists_le_sum` and `bernoulliAverage_or_le_add`: finite/binary union bounds.
- `ofRibbonEmbed` and universal transport lemmas (`ofRibbon_map_fields`, `ofRibbon_U_card`,
  `ofRibbon_V_card`, `ofRibbon_nonABVerts_card`, `ofRibbon_nonABEdges_card`, `ofRibbon_E_card`,
  `ofRibbon_E_nodup`, `ofRibbon_isSparse`, `ofRibbon_vertexExcess`, `ofRibbon_disj_F_Q`,
  `ofRibbon_simpleGraph_adj`, `ofRibbon_isolatedVerts_empty`, `ofRibbon_isConnectedToBoundary`,
  `ofRibbon_mvsCard_eq`, `ofRibbon_middle_sep_ge`, `ofRibbon_middle_edge_lb`,
  `ofRibbon_isPermissibleShape_of_left`, `ofRibbon_isPermissibleShape_of_middle`,
  `ofRibbon_noniso_of_orbit_ne`).
- `sepCombExp_eq_vertexExcess_add`: exact separator combinatorial exponent identity.
-/

public section

namespace Papers.arxiv_2111_09250

open Finset SimpleGraph Matrix Real
open scoped BigOperators

/-! ### Projection quadratic-form bound & Bernoulli union-bound helpers -/

/-- For any matrix `A` projected on both sides by an orthogonal projection `P`
(`Pᵀ = P`, `P * P = P`, `P * A = A`, `A * P = A`), `|x ⬝ᵥ (A *ᵥ x)| ≤ ‖A‖ * (x ⬝ᵥ (P *ᵥ x))`
for every vector `x` (without requiring `A` to be symmetric). -/
theorem quadForm_abs_le_opNorm_proj {m : Type*} [Fintype m] [DecidableEq m]
    (A P : Matrix m m ℝ) (hPsym : Pᵀ = P) (hPidem : P * P = P)
    (hPA : P * A = A) (hAP : A * P = A) (x : m → ℝ) :
    |x ⬝ᵥ (A *ᵥ x)| ≤ matOpNorm A * (x ⬝ᵥ (P *ᵥ x)) := by
  let y : EuclideanSpace ℝ m := WithLp.toLp 2 (P *ᵥ x)
  have hPx : P *ᵥ (P *ᵥ x) = P *ᵥ x := by rw [Matrix.mulVec_mulVec, hPidem]
  have hquadP : x ⬝ᵥ (P *ᵥ x) = ‖y‖ ^ 2 := by
    calc x ⬝ᵥ (P *ᵥ x) = x ⬝ᵥ (P *ᵥ (P *ᵥ x)) := by rw [hPx]
      _ = (x ᵥ* P) ⬝ᵥ (P *ᵥ x) := Matrix.dotProduct_mulVec _ _ _
      _ = (Pᵀ *ᵥ x) ⬝ᵥ (P *ᵥ x) := by rw [Matrix.mulVec_transpose]
      _ = (P *ᵥ x) ⬝ᵥ (P *ᵥ x) := by rw [hPsym]
      _ = ‖y‖ ^ 2 := by rw [EuclideanSpace.norm_sq_eq]; simp [y, dotProduct, sq]
  have hquadA : x ⬝ᵥ (A *ᵥ x) = inner ℝ y (Matrix.toEuclideanLin A y) := by
    have h1 : x ⬝ᵥ (A *ᵥ x) = (P *ᵥ x) ⬝ᵥ (A *ᵥ (P *ᵥ x)) := by
      calc x ⬝ᵥ (A *ᵥ x) = x ⬝ᵥ ((P * A * P) *ᵥ x) := by rw [hPA, hAP]
        _ = x ⬝ᵥ ((P * (A * P)) *ᵥ x) := by rw [Matrix.mul_assoc]
        _ = x ⬝ᵥ (P *ᵥ (A *ᵥ (P *ᵥ x))) := by
            rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        _ = (x ᵥ* P) ⬝ᵥ (A *ᵥ (P *ᵥ x)) := Matrix.dotProduct_mulVec _ _ _
        _ = (Pᵀ *ᵥ x) ⬝ᵥ (A *ᵥ (P *ᵥ x)) := by rw [Matrix.mulVec_transpose]
        _ = (P *ᵥ x) ⬝ᵥ (A *ᵥ (P *ᵥ x)) := by rw [hPsym]
    rw [h1, inner_toEuclideanLin_eq_dotProduct]
  rw [hquadA, hquadP]
  calc |inner ℝ y (Matrix.toEuclideanLin A y)|
      ≤ ‖y‖ * ‖Matrix.toEuclideanLin A y‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖y‖ * (matOpNorm A * ‖y‖) :=
        mul_le_mul_of_nonneg_left (norm_toEuclideanLin_le A y) (norm_nonneg y)
    _ = matOpNorm A * ‖y‖ ^ 2 := by ring

/-- Finite union bound under `Cslib.BitString.bernoulliAverage`. -/
theorem bernoulliAverage_exists_le_sum {ι α : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (s : Finset α)
    (E : α → (ι → Bool) → Prop) :
    Cslib.BitString.bernoulliAverage p
        (fun ω ↦ @ite ℝ (∃ a ∈ s, E a ω) (Classical.propDecidable _) (1 : ℝ) 0) ≤
      ∑ a ∈ s, Cslib.BitString.bernoulliAverage p
        (fun ω ↦ @ite ℝ (E a ω) (Classical.propDecidable _) (1 : ℝ) 0) := by
  classical
  have hpt : ∀ ω : ι → Bool,
      (if ∃ a ∈ s, E a ω then (1 : ℝ) else 0) ≤ ∑ a ∈ s, if E a ω then (1 : ℝ) else 0 := by
    intro ω
    by_cases hex : ∃ a ∈ s, E a ω
    · obtain ⟨a₀, ha₀, hE₀⟩ := hex
      rw [ite_eq_left ⟨a₀, ha₀, hE₀⟩]
      calc (1 : ℝ) = if E a₀ ω then (1 : ℝ) else 0 := (ite_eq_left hE₀).symm
        _ ≤ ∑ a ∈ s, if E a ω then (1 : ℝ) else 0 :=
            Finset.single_le_sum (f := fun a ↦ if E a ω then (1 : ℝ) else 0)
              (fun a _ ↦ by split_ifs <;> norm_num) ha₀
    · rw [ite_eq_right hex]
      exact Finset.sum_nonneg fun a _ ↦ by split_ifs <;> norm_num
  calc Cslib.BitString.bernoulliAverage p
        (fun ω ↦ @ite ℝ (∃ a ∈ s, E a ω) (Classical.propDecidable _) (1 : ℝ) 0)
      = Cslib.BitString.bernoulliAverage p (fun ω ↦ if ∃ a ∈ s, E a ω then (1 : ℝ) else 0) := by
        congr 1; funext ω; by_cases h : ∃ a ∈ s, E a ω <;> simp [h]
    _ ≤ Cslib.BitString.bernoulliAverage p (fun ω ↦ ∑ a ∈ s, if E a ω then (1 : ℝ) else 0) :=
        Cslib.BitString.bernoulliAverage_mono hp0 hp1 hpt
    _ = ∑ a ∈ s, Cslib.BitString.bernoulliAverage p (fun ω ↦ if E a ω then (1 : ℝ) else 0) := by
        unfold Cslib.BitString.bernoulliAverage
        simp_rw [Finset.mul_sum]
        exact Finset.sum_comm

/-- Binary union bound under `Cslib.BitString.bernoulliAverage`. -/
theorem bernoulliAverage_or_le_add {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (E₁ E₂ : (ι → Bool) → Prop) :
    Cslib.BitString.bernoulliAverage p
        (fun ω ↦ @ite ℝ (E₁ ω ∨ E₂ ω) (Classical.propDecidable _) (1 : ℝ) 0) ≤
      Cslib.BitString.bernoulliAverage p
        (fun ω ↦ @ite ℝ (E₁ ω) (Classical.propDecidable _) (1 : ℝ) 0) +
      Cslib.BitString.bernoulliAverage p
        (fun ω ↦ @ite ℝ (E₂ ω) (Classical.propDecidable _) (1 : ℝ) 0) := by
  classical
  have hpt : ∀ ω : ι → Bool,
      (if E₁ ω ∨ E₂ ω then (1 : ℝ) else 0) ≤
        (if E₁ ω then (1 : ℝ) else 0) + (if E₂ ω then (1 : ℝ) else 0) := fun ω ↦ by
    by_cases h1 : E₁ ω <;> by_cases h2 : E₂ ω <;> simp [h1, h2]
  calc Cslib.BitString.bernoulliAverage p
        (fun ω ↦ @ite ℝ (E₁ ω ∨ E₂ ω) (Classical.propDecidable _) (1 : ℝ) 0)
      = Cslib.BitString.bernoulliAverage p (fun ω ↦ if E₁ ω ∨ E₂ ω then (1 : ℝ) else 0) := by
        congr 1; funext ω; by_cases h : E₁ ω ∨ E₂ ω <;> simp [h]
    _ ≤ Cslib.BitString.bernoulliAverage p
          (fun ω ↦ (if E₁ ω then (1 : ℝ) else 0) + (if E₂ ω then (1 : ℝ) else 0)) :=
        Cslib.BitString.bernoulliAverage_mono hp0 hp1 hpt
    _ = Cslib.BitString.bernoulliAverage p (fun ω ↦ if E₁ ω then (1 : ℝ) else 0) +
          Cslib.BitString.bernoulliAverage p (fun ω ↦ if E₂ ω then (1 : ℝ) else 0) := by
        unfold Cslib.BitString.bernoulliAverage
        simp_rw [mul_add, Finset.sum_add_distrib]

/-! ### Universal Ribbon ↔ Shape (`AugShape.ofRibbon`) Transport Bridges -/

/-- Canonical embedding typed explicitly on `Fin (AugShape.ofRibbon R).v ↪ Fin n`. -/
@[expose]
noncomputable def ofRibbonEmbed {n : ℕ} (R : AugRibbon n) :
    Fin (AugShape.ofRibbon R).v ↪ Fin n :=
  AugShape.canonEmbed R

/-- Image of `Finset.univ` under `ofRibbonEmbed R` is `R.V`. -/
theorem ofRibbon_map_univ {n : ℕ} (R : AugRibbon n) :
    Finset.univ.map (ofRibbonEmbed R) = R.V :=
  AugShape.map_univ_canonEmbed R

/-- Embedding `ofRibbon R` along `ofRibbonEmbed R` recovers `R`. -/
theorem ofRibbon_embed_eq {n : ℕ} (R : AugRibbon n) :
    (AugShape.ofRibbon R).embed (ofRibbonEmbed R) = R :=
  AugShape.ofRibbon_embed R

/-- Helper: mapping `edgesInside S` under an embedding `φ` equals `edgesInside (S.map φ)`. -/
private lemma map_edgesInside_emb {m n : ℕ} (φ : Fin m ↪ Fin n) (S : Finset (Fin m)) :
    (edgesInside S).map (mapNonDiagEdgeEmb φ) = edgesInside (S.map φ) := by
  ext ed
  simp only [Finset.mem_map, mem_edgesInside]
  constructor
  · rintro ⟨e₀, he₀, rfl⟩ y hy
    obtain ⟨x, hx, rfl⟩ := (mem_mapNonDiagEdge_iff φ e₀ y).mp hy
    exact ⟨x, he₀ x hx, rfl⟩
  · intro hed
    have hsub : ∀ y ∈ ed.1, y ∈ Finset.univ.map φ := fun y hy ↦ by
      obtain ⟨x, _, rfl⟩ := hed y hy; exact Finset.mem_map_of_mem _ (Finset.mem_univ x)
    obtain ⟨e₀, he₀⟩ := AugShape.exists_preimage_mapNonDiagEdge φ ed hsub
    refine ⟨e₀, fun x hx ↦ ?_, he₀⟩
    have hmem : φ x ∈ ed.1 := by
      rw [← he₀]; exact (mem_mapNonDiagEdge_iff φ e₀ (φ x)).mpr ⟨x, hx, rfl⟩
    obtain ⟨x', hx', hEq⟩ := hed (φ x) hmem
    exact (φ.injective hEq) ▸ hx'

/-- Helper: mapping `crossEdges S T` under an embedding `φ` for disjoint `S, T` equals
`crossEdges (S.map φ) (T.map φ)`. -/
private lemma map_crossEdges_emb {m n : ℕ} (φ : Fin m ↪ Fin n) {S T : Finset (Fin m)}
    (hdisj : Disjoint S T) :
    (crossEdges S T).map (mapNonDiagEdgeEmb φ) = crossEdges (S.map φ) (T.map φ) := by
  ext ed
  simp only [Finset.mem_map, mem_crossEdges]
  constructor
  · rintro ⟨e₀, ⟨⟨a, ha, hae⟩, ⟨b, hb, hbe⟩⟩, rfl⟩
    exact ⟨⟨φ a, ⟨a, ha, rfl⟩, (mem_mapNonDiagEdge_iff φ e₀ (φ a)).mpr ⟨a, hae, rfl⟩⟩,
      ⟨φ b, ⟨b, hb, rfl⟩, (mem_mapNonDiagEdge_iff φ e₀ (φ b)).mpr ⟨b, hbe, rfl⟩⟩⟩
  · rintro ⟨⟨_, ⟨a, ha, rfl⟩, hae⟩, ⟨_, ⟨b, hb, rfl⟩, hbe⟩⟩
    have hab : a ≠ b := fun h ↦ Finset.disjoint_left.mp hdisj ha (h ▸ hb)
    have hφab : φ a ≠ φ b := fun h ↦ hab (φ.injective h)
    let e₀ : NonDiagEdge m := ⟨s(a, b), Sym2.mk_isDiag_iff.not.mpr hab⟩
    have hed_eq : mapNonDiagEdge φ e₀ = ed := by
      rw [mapNonDiagEdge_mk φ hab]
      apply Subtype.ext
      rcases ed with ⟨e, _⟩
      change s(φ a, φ b) = e
      induction e using Sym2.ind with
      | _ u v =>
        simp only [Sym2.mem_iff] at hae hbe
        rcases hae with h1 | h1 <;> rcases hbe with h2 | h2
        · exact (hφab (h1.trans h2.symm)).elim
        · rw [h1, h2]
        · rw [h1, h2]; exact Sym2.eq_swap
        · exact (hφab (h1.trans h2.symm)).elim
    exact ⟨e₀, ⟨⟨a, ha, Sym2.mem_mk_left a b⟩, ⟨b, hb, Sym2.mem_mk_right a b⟩⟩, hed_eq⟩

/-- Boundary and edge images of `AugShape.ofRibbon R` under `ofRibbonEmbed R`. -/
theorem ofRibbon_map_fields {n : ℕ} (R : AugRibbon n) :
    (AugShape.ofRibbon R).v = R.V.card ∧
    (AugShape.ofRibbon R).U.map (ofRibbonEmbed R) = R.A ∧
    (AugShape.ofRibbon R).V.map (ofRibbonEmbed R) = R.B ∧
    (AugShape.ofRibbon R).E.map (mapNonDiagEdge (ofRibbonEmbed R)) = R.E ∧
    (AugShape.ofRibbon R).F_miss.map (mapNonDiagEdgeEmb (ofRibbonEmbed R)) = R.F_miss ∧
    (AugShape.ofRibbon R).Q_quasi.map
      (fun S ↦ S.map (mapNonDiagEdgeEmb (ofRibbonEmbed R))) = R.Q_quasi := by
  have h := ofRibbon_embed_eq R
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · exact congrArg AugRibbon.A h
  · exact congrArg AugRibbon.B h
  · exact congrArg AugRibbon.E h
  · exact congrArg AugRibbon.F_miss h
  · exact congrArg AugRibbon.Q_quasi h

/-- Left boundary cardinality of `AugShape.ofRibbon R`. -/
theorem ofRibbon_U_card {n : ℕ} (R : AugRibbon n) : (AugShape.ofRibbon R).U.card = R.A.card := by
  rw [← (ofRibbon_map_fields R).2.1, Finset.card_map]

/-- Right boundary cardinality of `AugShape.ofRibbon R`. -/
theorem ofRibbon_V_card {n : ℕ} (R : AugRibbon n) : (AugShape.ofRibbon R).V.card = R.B.card := by
  rw [← (ofRibbon_map_fields R).2.2.1, Finset.card_map]

/-- Boundary intersection transport for `AugShape.ofRibbon R`. -/
theorem ofRibbon_map_inter {n : ℕ} (R : AugRibbon n) :
    ((AugShape.ofRibbon R).U ∩ (AugShape.ofRibbon R).V).map (ofRibbonEmbed R) = R.A ∩ R.B := by
  rw [Finset.map_inter, (ofRibbon_map_fields R).2.1, (ofRibbon_map_fields R).2.2.1]

/-- Boundary union transport for `AugShape.ofRibbon R`. -/
theorem ofRibbon_map_union {n : ℕ} (R : AugRibbon n) :
    ((AugShape.ofRibbon R).U ∪ (AugShape.ofRibbon R).V).map (ofRibbonEmbed R) = R.A ∪ R.B := by
  rw [Finset.map_union, (ofRibbon_map_fields R).2.1, (ofRibbon_map_fields R).2.2.1]

/-- Non-`(A ∩ B)` vertex transport for `AugShape.ofRibbon R`. -/
theorem ofRibbon_map_nonABVerts {n : ℕ} (R : AugRibbon n) :
    (AugShape.ofRibbon R).nonABVerts.map (ofRibbonEmbed R) = R.nonABVerts := by
  simp only [AugShape.nonABVerts_eq, AugRibbon.nonABVerts_eq]
  rw [Finset.map_sdiff, ofRibbon_map_univ, ofRibbon_map_inter]

/-- Cardinality of `nonABVerts` for `AugShape.ofRibbon R`. -/
theorem ofRibbon_nonABVerts_card {n : ℕ} (R : AugRibbon n) :
    (AugShape.ofRibbon R).nonABVerts.card = R.nonABVerts.card := by
  rw [← ofRibbon_map_nonABVerts R, Finset.card_map]

/-- Fourier edge multiset cardinality of `AugShape.ofRibbon R`. -/
theorem ofRibbon_E_card {n : ℕ} (R : AugRibbon n) : (AugShape.ofRibbon R).E.card = R.E.card := by
  rw [← (ofRibbon_map_fields R).2.2.2.1, Multiset.card_map]

/-- Properness equivalence for `AugShape.ofRibbon R`. -/
theorem ofRibbon_E_nodup {n : ℕ} (R : AugRibbon n) :
    (AugShape.ofRibbon R).E.Nodup ↔ R.toRibbon.IsProper := by
  rw [Ribbon.isProper_iff, show R.toRibbon.E = R.E from rfl, ← (ofRibbon_map_fields R).2.2.2.1]
  exact (Multiset.nodup_map_iff_of_injective (mapNonDiagEdge_injective _)).symm

/-- Edge support transport for `AugShape.ofRibbon R`. -/
theorem ofRibbon_map_edgeSupport {n : ℕ} (R : AugRibbon n) :
    (AugShape.ofRibbon R).edgeSupport.map (mapNonDiagEdgeEmb (ofRibbonEmbed R)) =
      R.toRibbon.edgeSupport := by
  ext ed
  rw [Finset.mem_map]
  simp only [AugShape.edgeSupport_eq, Ribbon.edgeSupport_eq,
    AugRibbon.toRibbon_E, Multiset.mem_toFinset,
    ← (ofRibbon_map_fields R).2.2.2.1, Multiset.mem_map]
  rfl

/-- Non-`(A ∩ B)` edge transport for `AugShape.ofRibbon R`. -/
theorem ofRibbon_map_nonABEdges {n : ℕ} (R : AugRibbon n) :
    (AugShape.ofRibbon R).nonABEdges.map (mapNonDiagEdgeEmb (ofRibbonEmbed R)) = R.nonABEdges := by
  simp only [AugShape.nonABEdges_eq, AugRibbon.nonABEdges_eq]
  rw [Finset.map_inter, ofRibbon_map_edgeSupport, map_edgesInside_emb, ofRibbon_map_nonABVerts]

/-- Cardinality of `nonABEdges` for `AugShape.ofRibbon R`. -/
theorem ofRibbon_nonABEdges_card {n : ℕ} (R : AugRibbon n) :
    (AugShape.ofRibbon R).nonABEdges.card = R.nonABEdges.card := by
  rw [← ofRibbon_map_nonABEdges R, Finset.card_map]

/-- Sparsity equivalence for `AugShape.ofRibbon R`. -/
theorem ofRibbon_isSparse {n s : ℕ} (R : AugRibbon n) :
    (AugShape.ofRibbon R).IsSparse s ↔ R.IsSparse s := by
  simp only [AugShape.isSparse_iff, AugRibbon.isSparse_iff]
  rw [ofRibbon_nonABEdges_card, ofRibbon_nonABVerts_card]

/-- Vertex excess identity for `AugShape.ofRibbon R`. -/
theorem ofRibbon_vertexExcess {n : ℕ} (R : AugRibbon n) :
    (AugShape.ofRibbon R).vertexExcess =
      (R.V.card : ℝ) - ((R.A.card + R.B.card : ℕ) : ℝ) / 2 := by
  simp only [AugShape.vertexExcess_eq]
  rw [ofRibbon_U_card, ofRibbon_V_card, (ofRibbon_map_fields R).1]

/-- Disjointness of `E` from `F_miss` and `Q_quasi` for `AugShape.ofRibbon R`. -/
theorem ofRibbon_disj_F_Q {n : ℕ} {R : AugRibbon n} (hperm : R.IsPermissible) :
    (∀ e ∈ (AugShape.ofRibbon R).E, e ∉ (AugShape.ofRibbon R).F_miss) ∧
    (∀ T ∈ (AugShape.ofRibbon R).Q_quasi, ∀ e ∈ (AugShape.ofRibbon R).E, e ∉ T) := by
  have hf := ofRibbon_map_fields R
  constructor
  · intro e he heF
    have heE' : mapNonDiagEdge (ofRibbonEmbed R) e ∈ R.E := by
      rw [← hf.2.2.2.1]; exact Multiset.mem_map_of_mem _ he
    have heF' : mapNonDiagEdge (ofRibbonEmbed R) e ∈ R.F_miss := by
      rw [← hf.2.2.2.2.1]; exact Finset.mem_map_of_mem _ heF
    exact hperm.2.2.2.1 _ heF' heE'
  · intro T hT e he heT
    have hT' : T.map (mapNonDiagEdgeEmb (ofRibbonEmbed R)) ∈ R.Q_quasi := by
      rw [← hf.2.2.2.2.2]; exact Multiset.mem_map_of_mem _ hT
    have heE' : mapNonDiagEdge (ofRibbonEmbed R) e ∈ R.E := by
      rw [← hf.2.2.2.1]; exact Multiset.mem_map_of_mem _ he
    have heT' : mapNonDiagEdge (ofRibbonEmbed R) e ∈
        T.map (mapNonDiagEdgeEmb (ofRibbonEmbed R)) := Finset.mem_map_of_mem _ heT
    exact hperm.2.2.2.2 _ hT' _ heT' heE'

/-- Graph adjacency transport between `(ofRibbon R).toShape.simpleGraph` and
`R.toRibbon.simpleGraph`. -/
theorem ofRibbon_simpleGraph_adj {n : ℕ} (R : AugRibbon n)
    (i j : Fin (AugShape.ofRibbon R).v) :
    (AugShape.ofRibbon R).toShape.simpleGraph.Adj i j ↔
      R.toRibbon.simpleGraph.Adj (ofRibbonEmbed R i) (ofRibbonEmbed R j) := by
  let φ := ofRibbonEmbed R
  have hf := ofRibbon_map_fields R
  let i' : Fin (AugShape.ofRibbon R).toShape.v := i
  let j' : Fin (AugShape.ofRibbon R).toShape.v := j
  change (AugShape.ofRibbon R).toShape.simpleGraph.Adj i' j' ↔ _
  rw [Shape.simpleGraph_adj, Ribbon.simpleGraph_adj]
  constructor
  · rintro ⟨hne, hmem⟩
    have hφne : φ i ≠ φ j := fun h ↦ hne (φ.injective h)
    refine ⟨hφne, ?_⟩
    rw [show R.toRibbon.E = R.E from rfl, ← hf.2.2.2.1, Multiset.mem_map]
    exact ⟨⟨s(i, j), Sym2.mk_isDiag_iff.not.mpr hne⟩, hmem, mapNonDiagEdge_mk φ hne⟩
  · rintro ⟨hφne, hmem⟩
    have hne : i ≠ j := fun h ↦ hφne (congrArg φ h)
    refine ⟨hne, ?_⟩
    rw [show R.toRibbon.E = R.E from rfl, ← hf.2.2.2.1, Multiset.mem_map] at hmem
    obtain ⟨e₀, he₀, hEq⟩ := hmem
    have h1 := mapNonDiagEdge_mk φ hne
    have h2 : e₀ = ⟨s(i, j), Sym2.mk_isDiag_iff.not.mpr hne⟩ :=
      mapNonDiagEdge_injective φ (hEq.trans h1.symm)
    exact h2 ▸ he₀

/-- Walk/reachability transport from `R.toRibbon.simpleGraph` to `(ofRibbon R).toShape.simpleGraph`.
-/
private lemma ofRibbon_walk_lift {n : ℕ} (R : AugRibbon n) :
    ∀ {u v : Fin n} (_w : R.toRibbon.simpleGraph.Walk u v)
      {i j : Fin (AugShape.ofRibbon R).v},
      ofRibbonEmbed R i = u → ofRibbonEmbed R j = v →
      (AugShape.ofRibbon R).toShape.simpleGraph.Reachable i j := by
  intro u v w
  induction w with
  | @nil a =>
    intro i j hi hj
    have : i = j := (ofRibbonEmbed R).injective (hi.trans hj.symm)
    subst this; exact SimpleGraph.Reachable.refl i
  | @cons a b c hab w' ih =>
    intro i j hi hj
    have hbV : b ∈ R.V := R.hE _ (Ribbon.simpleGraph_adj.mp hab).2 b (Sym2.mem_mk_right a b)
    obtain ⟨k, _, hk⟩ := Finset.mem_map.mp ((ofRibbon_map_univ R).symm ▸ hbV)
    have hadj : (AugShape.ofRibbon R).toShape.simpleGraph.Adj i k :=
      (ofRibbon_simpleGraph_adj R i k).mpr (by rw [hi, hk]; exact hab)
    exact hadj.reachable.trans (ih hk hj)

/-- `isolatedVerts` of `AugShape.ofRibbon R` is empty for every permissible ribbon `R`. -/
theorem ofRibbon_isolatedVerts_empty {n : ℕ} {R : AugRibbon n} (hperm : R.IsPermissible) :
    (AugShape.ofRibbon R).isolatedVerts = ∅ := by
  classical
  ext i
  simp only [AugShape.isolatedVerts_eq, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.notMem_empty, iff_false, not_and]
  intro hnotU hnotV hiso
  have hiV : ofRibbonEmbed R i ∈ R.V := by
    rw [← ofRibbon_map_univ R]; exact Finset.mem_map_of_mem _ (Finset.mem_univ i)
  obtain ⟨u, huAB, ⟨w⟩⟩ := hperm.1 _ hiV
  obtain ⟨j, _, hj⟩ := Finset.mem_map.mp ((ofRibbon_map_univ R).symm ▸
    (Finset.mem_union.mp huAB).elim (fun h ↦ R.hA h) (fun h ↦ R.hB h))
  have hjUV : j ∈ (AugShape.ofRibbon R).U ∪ (AugShape.ofRibbon R).V := by
    rw [← Finset.mem_map' (ofRibbonEmbed R), ofRibbon_map_union, hj]; exact huAB
  obtain ⟨p⟩ := ofRibbon_walk_lift R w rfl hj
  cases p with
  | nil =>
    rcases Finset.mem_union.mp hjUV with h | h
    · exact hnotU h
    · exact hnotV h
  | @cons _ k _ hik _ =>
    obtain ⟨hne, hmem⟩ := Shape.simpleGraph_adj.mp hik
    exact hiso ⟨s(i, k), Sym2.mk_isDiag_iff.not.mpr hne⟩ hmem (Sym2.mem_mk_left i k)

/-- `IsConnectedToBoundary` transport for `ofRibbon`. -/
theorem ofRibbon_isConnectedToBoundary {n : ℕ} {R : AugRibbon n}
    (hconn : ∀ v ∈ R.V, ∃ u ∈ R.A ∪ R.B, R.toRibbon.simpleGraph.Reachable v u) :
    (AugShape.ofRibbon R).toShape.IsConnectedToBoundary := by
  rw [Shape.isConnectedToBoundary_iff]
  intro i
  have hiV : ofRibbonEmbed R i ∈ R.V := by
    rw [← ofRibbon_map_univ R]; exact Finset.mem_map_of_mem _ (Finset.mem_univ i)
  obtain ⟨u, huAB, ⟨w⟩⟩ := hconn _ hiV
  obtain ⟨j, _, hj⟩ := Finset.mem_map.mp ((ofRibbon_map_univ R).symm ▸
    (Finset.mem_union.mp huAB).elim (fun h ↦ R.hA h) (fun h ↦ R.hB h))
  have hjUV : j ∈ (AugShape.ofRibbon R).toShape.U ∪ (AugShape.ofRibbon R).toShape.V := by
    change j ∈ (AugShape.ofRibbon R).U ∪ (AugShape.ofRibbon R).V
    rw [← Finset.mem_map' (ofRibbonEmbed R), ofRibbon_map_union, hj]; exact huAB
  exact ⟨j, hjUV, ofRibbon_walk_lift R w rfl hj⟩

/-- Vertex-separator transport between `(ofRibbon R).toShape.simpleGraph` and
`R.toRibbon.simpleGraph`. -/
theorem ofRibbon_isVertexSep_iff {n : ℕ} (R : AugRibbon n)
    (S : Finset (Fin (AugShape.ofRibbon R).v)) :
    IsVertexSep (AugShape.ofRibbon R).toShape.simpleGraph
      (AugShape.ofRibbon R).U (AugShape.ofRibbon R).V S ↔
    IsVertexSep R.toRibbon.simpleGraph R.A R.B (S.map (ofRibbonEmbed R)) := by
  let φ := ofRibbonEmbed R
  have hf := ofRibbon_map_fields R
  constructor
  · intro hS a ha b hb w
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp (hf.2.1.symm ▸ ha)
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp (hf.2.2.1.symm ▸ hb)
    have hlift : ∀ {u v : Fin n} (p : R.toRibbon.simpleGraph.Walk u v)
        {x y : Fin (AugShape.ofRibbon R).v},
        φ x = u → φ y = v →
        ∃ q : (AugShape.ofRibbon R).toShape.simpleGraph.Walk x y,
          ∀ z ∈ q.support, φ z ∈ p.support := by
      intro u v p
      induction p with
      | @nil a₀ =>
        intro x y hx hy
        have : x = y := φ.injective (hx.trans hy.symm)
        subst this
        exact ⟨SimpleGraph.Walk.nil, fun z hz ↦ by
          have hzx : z = x := by
            cases hz with
            | head => rfl
            | tail _ h => exact nomatch h
          rw [hzx, hx]; exact SimpleGraph.Walk.start_mem_support _⟩
      | @cons a₀ b₀ c₀ hab p' ih =>
        intro x y hx hy
        have hbV : b₀ ∈ R.V := R.hE _ (Ribbon.simpleGraph_adj.mp hab).2 b₀ (Sym2.mem_mk_right _ _)
        obtain ⟨k, _, hk⟩ := Finset.mem_map.mp ((ofRibbon_map_univ R).symm ▸ hbV)
        have hxk : (AugShape.ofRibbon R).toShape.simpleGraph.Adj x k :=
          (ofRibbon_simpleGraph_adj R x k).mpr (by rw [hx, hk]; exact hab)
        obtain ⟨q', hq'⟩ := ih hk hy
        refine ⟨SimpleGraph.Walk.cons hxk q', fun z hz ↦ ?_⟩
        rcases List.mem_cons.mp hz with rfl | hz'
        · rw [hx]; exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (hq' z hz')
    obtain ⟨q, hq⟩ := hlift w rfl rfl
    obtain ⟨z, hz, hzS⟩ := hS i hi j hj q
    exact ⟨φ z, hq z hz, Finset.mem_map_of_mem _ hzS⟩
  · intro hS i hi j hj q
    let φ' : Fin (AugShape.ofRibbon R).toShape.v ↪ Fin n := φ
    let w : R.toRibbon.simpleGraph.Walk (φ' i) (φ' j) :=
      q.map ⟨φ', fun {x y} h ↦ (ofRibbon_simpleGraph_adj R x y).mp h⟩
    obtain ⟨v, hv, hvS⟩ := hS (φ' i) (hf.2.1 ▸ Finset.mem_map_of_mem _ hi)
      (φ' j) (hf.2.2.1 ▸ Finset.mem_map_of_mem _ hj) w
    obtain ⟨z, hzS, rfl⟩ := Finset.mem_map.mp hvS
    have hz : z ∈ q.support := by
      have hv' : φ' z ∈ q.support.map φ' := by
        have hv0 : φ' z ∈ w.support := hv
        rwa [SimpleGraph.Walk.support_map] at hv0
      obtain ⟨z', hz', hEq⟩ := List.mem_map.mp hv'
      exact (φ'.injective hEq) ▸ hz'
    exact ⟨z, hz, hzS⟩

/-- `mvsCard` transport for `ofRibbon`. -/
theorem ofRibbon_mvsCard_eq {n : ℕ} (R : AugRibbon n) :
    mvsCard (AugShape.ofRibbon R).toShape.simpleGraph
      (AugShape.ofRibbon R).U (AugShape.ofRibbon R).V =
    mvsCard R.toRibbon.simpleGraph R.A R.B := by
  classical
  let φ := ofRibbonEmbed R
  apply le_antisymm
  · obtain ⟨S, hSsep, hScard⟩ := exists_mvs R.toRibbon.simpleGraph R.A R.B
    let S₀ : Finset (Fin (AugShape.ofRibbon R).v) := Finset.univ.filter fun i ↦ φ i ∈ S
    have hsep₀ : IsVertexSep (AugShape.ofRibbon R).toShape.simpleGraph
        (AugShape.ofRibbon R).U (AugShape.ofRibbon R).V S₀ := by
      rw [ofRibbon_isVertexSep_iff]
      intro a ha b hb w
      obtain ⟨z, hz, hzS⟩ := hSsep a ha b hb w
      have hzV : z ∈ R.V := Ribbon.walk_mem_V R.toRibbon (R.hA ha) w z hz
      obtain ⟨k, _, rfl⟩ := Finset.mem_map.mp ((ofRibbon_map_univ R).symm ▸ hzV)
      exact ⟨φ k, hz, Finset.mem_map_of_mem φ
        (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hzS⟩)⟩
    calc mvsCard (AugShape.ofRibbon R).toShape.simpleGraph _ _ ≤ S₀.card := mvsCard_le_card hsep₀
      _ = (S₀.map φ).card := (Finset.card_map φ).symm
      _ ≤ S.card := Finset.card_le_card fun x hx ↦ by
            obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hx
            exact (Finset.mem_filter.mp hi).2
      _ = mvsCard R.toRibbon.simpleGraph R.A R.B := hScard
  · obtain ⟨S, hSsep, hScard⟩ := exists_mvs (AugShape.ofRibbon R).toShape.simpleGraph
      (AugShape.ofRibbon R).U (AugShape.ofRibbon R).V
    have hSsep' := (ofRibbon_isVertexSep_iff R S).mp hSsep
    calc mvsCard R.toRibbon.simpleGraph R.A R.B ≤ (S.map φ).card := mvsCard_le_card hSsep'
      _ = S.card := Finset.card_map φ
      _ = _ := hScard

/-- Any vertex separator `T` of `AugShape.ofRibbon R` for a middle ribbon `R` satisfies
`|U| ≤ |T|` and `|V| ≤ |T|`. -/
theorem ofRibbon_middle_sep_ge {n : ℕ} {R : AugRibbon n} (hmid : R.toRibbon.IsMiddle)
    {T : Finset (Fin (AugShape.ofRibbon R).v)}
    (hTsep : IsVertexSep (AugShape.ofRibbon R).toShape.simpleGraph
      (AugShape.ofRibbon R).U (AugShape.ofRibbon R).V T) :
    (AugShape.ofRibbon R).U.card ≤ T.card ∧ (AugShape.ofRibbon R).V.card ≤ T.card := by
  have hmvs := ofRibbon_mvsCard_eq R
  have h1 : mvsCard R.toRibbon.simpleGraph R.toRibbon.A R.toRibbon.B ≤ T.card := by
    have h0 := mvsCard_le_card hTsep
    change mvsCard (AugShape.ofRibbon R).toShape.simpleGraph
      (AugShape.ofRibbon R).U (AugShape.ofRibbon R).V ≤ T.card at h0
    rw [hmvs] at h0; exact h0
  constructor
  · rw [ofRibbon_U_card R]; exact hmid.1.1.2.trans_le h1
  · rw [ofRibbon_V_card R]
    change R.toRibbon.B.card ≤ T.card
    rw [hmid.2.1.2, mvsCard_comm]
    exact h1

/-- Edge lower bound for middle ribbons on `AugShape.ofRibbon R`:
`α.v - |T| ≤ α.E.card - |(α.sepEdges T)|` for any proper connected middle ribbon `R` and any
vertex separator `T` between `U_α` and `V_α`. -/
theorem ofRibbon_middle_edge_lb {n : ℕ} {R : AugRibbon n}
    (hprop : R.toRibbon.IsProper) (hmid : R.toRibbon.IsMiddle)
    (hconn : ∀ v ∈ R.V, ∃ u ∈ R.A ∪ R.B, R.toRibbon.simpleGraph.Reachable v u)
    {T : Finset (Fin (AugShape.ofRibbon R).v)}
    (hTsep : IsVertexSep (AugShape.ofRibbon R).toShape.simpleGraph
      (AugShape.ofRibbon R).U (AugShape.ofRibbon R).V T) :
    (AugShape.ofRibbon R).v - T.card ≤
      (AugShape.ofRibbon R).E.card - ((AugShape.ofRibbon R).sepEdges T).card := by
  classical
  -- Step 1: Every vertex of a connected middle ribbon reaches BOTH `R.A` and `R.B`!
  have hreachA_B : ∀ a ∈ R.A, ∃ b ∈ R.B, R.toRibbon.simpleGraph.Reachable a b := by
    intro a ha
    by_contra hno; push Not at hno
    have hsep : IsVertexSep R.toRibbon.simpleGraph R.A R.B (R.A.erase a) := by
      intro x hx y hy w
      by_cases hxa : x = a
      · exact (hno y hy ⟨hxa ▸ w⟩).elim
      · exact ⟨x, SimpleGraph.Walk.start_mem_support w, Finset.mem_erase.mpr ⟨hxa, hx⟩⟩
    have hcard : mvsCard R.toRibbon.simpleGraph R.toRibbon.A R.toRibbon.B ≤ (R.A.erase a).card :=
      mvsCard_le_card hsep
    rw [← hmid.1.1.2, Finset.card_erase_of_mem ha] at hcard
    have hpos : 0 < R.A.card := Finset.card_pos.mpr ⟨a, ha⟩
    change R.A.card - 1 ≥ R.A.card at hcard
    omega
  have hreachB_A : ∀ b ∈ R.B, ∃ a ∈ R.A, R.toRibbon.simpleGraph.Reachable b a := by
    intro b hb
    by_contra hno; push Not at hno
    have hsep : IsVertexSep R.toRibbon.simpleGraph R.B R.A (R.B.erase b) := by
      intro x hx y hy w
      by_cases hxb : x = b
      · exact (hno y hy ⟨hxb ▸ w⟩).elim
      · exact ⟨x, SimpleGraph.Walk.start_mem_support w, Finset.mem_erase.mpr ⟨hxb, hx⟩⟩
    have hcard : mvsCard R.toRibbon.simpleGraph R.toRibbon.B R.toRibbon.A ≤ (R.B.erase b).card :=
      mvsCard_le_card hsep
    rw [← hmid.2.1.2, Finset.card_erase_of_mem hb] at hcard
    have hpos : 0 < R.B.card := Finset.card_pos.mpr ⟨b, hb⟩
    change R.B.card - 1 ≥ R.B.card at hcard
    omega
  have hboth : ∀ v ∈ R.V,
      (∃ a ∈ R.A, R.toRibbon.simpleGraph.Reachable v a) ∧
      (∃ b ∈ R.B, R.toRibbon.simpleGraph.Reachable v b) := fun v hv ↦ by
    obtain ⟨u, hu, hvu⟩ := hconn v hv
    rcases Finset.mem_union.mp hu with huA | huB
    · obtain ⟨b, hb, hub⟩ := hreachA_B u huA
      exact ⟨⟨u, huA, hvu⟩, ⟨b, hb, hvu.trans hub⟩⟩
    · obtain ⟨a, ha, hua⟩ := hreachB_A u huB
      exact ⟨⟨a, ha, hvu.trans hua⟩, ⟨u, huB, hvu⟩⟩
  -- Step 2: Apply `intersection_charging_lemma` with `E_β = R.toRibbon.edgeSupport`!
  let φ := ofRibbonEmbed R
  let S := T.map φ
  have hSV : S ⊆ R.V := by
    rw [← ofRibbon_map_univ R]; exact Finset.map_subset_map.mpr (Finset.subset_univ T)
  have hSsep : IsVertexSep R.toRibbon.simpleGraph R.A R.B S :=
    (ofRibbon_isVertexSep_iff R T).mp hTsep
  have hwith_self : R.toRibbon.withEdges R.toRibbon.edgeSupport (Finset.Subset.refl _) =
      R.toRibbon := by
    apply Ribbon.ext <;> try rfl
    simp only [Ribbon.withEdges_E,
      Ribbon.edgeSupport_eq, Multiset.toFinset_val]
    exact Multiset.dedup_eq_self.mpr (Ribbon.isProper_iff.mp hprop)
  have hchg := intersection_charging_lemma R.toRibbon hboth (Finset.Subset.refl _) hSV
    (by rw [hwith_self]; exact hSsep)
  dsimp only at hchg
  rw [Finset.sdiff_self, Finset.card_empty, mul_zero, add_zero] at hchg
  -- Step 3: Translate cardinalities back to `AugShape.ofRibbon R`!
  have hVS : (R.toRibbon.V \ S).card = (AugShape.ofRibbon R).v - T.card := by
    change (R.V \ S).card = R.V.card - T.card
    rw [Finset.card_sdiff_of_subset hSV, Finset.card_map]
  have hEcard : (AugShape.ofRibbon R).E.card = (AugShape.ofRibbon R).edgeSupport.card :=
    (Multiset.toFinset_card_of_nodup ((ofRibbon_E_nodup R).mpr hprop)).symm
  have hmap_nonsep :
      ((AugShape.ofRibbon R).edgeSupport.filter fun e ↦ ¬ ∀ x ∈ e.1, x ∈ T).map
          (mapNonDiagEdgeEmb φ) =
        R.toRibbon.edgeSupport.filter fun e ↦ ¬ ∀ x ∈ e.1, x ∈ S := by
    ext ed
    simp only [Finset.mem_map, Finset.mem_filter, ← ofRibbon_map_edgeSupport R]
    constructor
    · rintro ⟨e₀, ⟨he₀, hnot⟩, rfl⟩
      refine ⟨⟨e₀, he₀, rfl⟩, fun hall ↦ hnot fun x hx ↦ ?_⟩
      have hmemS : φ x ∈ S := hall (φ x) ((mem_mapNonDiagEdge_iff φ e₀ (φ x)).mpr ⟨x, hx, rfl⟩)
      obtain ⟨y, hyT, hEq⟩ := Finset.mem_map.mp hmemS
      exact (φ.injective hEq) ▸ hyT
    · rintro ⟨⟨e₀, he₀, rfl⟩, hnot⟩
      refine ⟨e₀, ⟨he₀, fun hall ↦ hnot fun y hy ↦ ?_⟩, rfl⟩
      obtain ⟨x, hx, rfl⟩ := (mem_mapNonDiagEdge_iff φ e₀ y).mp hy
      exact Finset.mem_map_of_mem φ (hall x hx)
  have hsplit : ((AugShape.ofRibbon R).edgeSupport.filter fun e ↦ ¬ ∀ x ∈ e.1, x ∈ T).card +
      ((AugShape.ofRibbon R).sepEdges T).card = (AugShape.ofRibbon R).edgeSupport.card := by
    have := Finset.card_filter_add_card_filter_not
      (s := (AugShape.ofRibbon R).edgeSupport) (p := fun e ↦ ∀ x ∈ e.1, x ∈ T)
    have hsep_card : ((AugShape.ofRibbon R).sepEdges T).card =
        ((AugShape.ofRibbon R).edgeSupport.filter fun e ↦ ∀ x ∈ e.1, x ∈ T).card := by
      rw [AugShape.sepEdges_eq]; congr 1; ext e; simp
    omega
  have hnonsep_eq : (R.toRibbon.edgeSupport.filter fun e ↦ ¬ ∀ x ∈ e.1, x ∈ S).card =
      ((AugShape.ofRibbon R).edgeSupport.filter fun e ↦ ¬ ∀ x ∈ e.1, x ∈ T).card := by
    rw [← hmap_nonsep, Finset.card_map]
  omega

/-- Every permissible augmented left ribbon `augLeftOfMid L₀` (`L₀ ∈ validLeftMidSkeletons`) yields
an `AugShape.IsPermissibleShape d`. -/
theorem ofRibbon_isPermissibleShape_of_left {n d D_V : ℕ} {L₀ : Ribbon n}
    (hL₀ : L₀ ∈ validLeftMidSkeletons n d D_V) :
    (AugShape.ofRibbon (augLeftOfMid L₀)).IsPermissibleShape d := by
  classical
  obtain ⟨hL₀v, hL₀sk⟩ := Finset.mem_filter.mp hL₀
  obtain ⟨hL₀p, hL₀left⟩ := Finset.mem_filter.mp hL₀v
  obtain ⟨_, hAd, hBd, _⟩ := mem_properRibbonsLe.mp hL₀p
  let R := augLeftOfMid L₀
  let α := AugShape.ofRibbon R
  let φ := ofRibbonEmbed R
  have hf := ofRibbon_map_fields R
  have hnoAB : α.edgeSupport = α.nonABEdges := by
    apply Finset.Subset.antisymm _ Finset.inter_subset_left
    intro e he
    refine Finset.mem_inter.mpr ⟨he, mem_edgesInside.mpr fun x hx ↦ ?_⟩
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hxAB ↦ ?_⟩
    have heM : mapNonDiagEdge φ e ∈ L₀.midEdges := by
      rw [← hL₀sk.2]
      change mapNonDiagEdgeEmb φ e ∈ R.toRibbon.edgeSupport
      rw [← ofRibbon_map_edgeSupport R]; exact Finset.mem_map_of_mem _ he
    have hφx : φ x ∈ R.A ∩ R.B := ofRibbon_map_inter R ▸ Finset.mem_map_of_mem _ hxAB
    exact (Finset.mem_filter.mp heM).2.2.2 (φ x)
      ((mem_mapNonDiagEdge_iff φ e (φ x)).mpr ⟨x, hx, rfl⟩) hφx
  have hconn_all : α.connFromOuter = α.nonABVerts := by
    apply Finset.Subset.antisymm (Finset.filter_subset _ _)
    intro x hx
    refine Finset.mem_filter.mpr ⟨hx, ?_⟩
    by_cases hxUV : x ∈ α.U ∪ α.V
    · exact ⟨x, Finset.mem_sdiff.mpr ⟨hxUV, (Finset.mem_sdiff.mp hx).2⟩,
        SimpleGraph.Reachable.refl x⟩
    · have hφxV : φ x ∈ L₀.V := by
        change φ x ∈ R.V
        rw [← ofRibbon_map_univ R]; exact Finset.mem_map_of_mem φ (Finset.mem_univ x)
      have hφxnotB : φ x ∉ L₀.B := fun h ↦ hxUV (Finset.mem_union_right _ (by
        have h' : φ x ∈ R.B := h
        rw [← hf.2.2.1] at h'
        obtain ⟨y, hy, hEq⟩ := Finset.mem_map.mp h'
        exact (φ.injective hEq) ▸ hy))
      obtain ⟨a, haA, w, hwav⟩ := mem_reachableAvoiding.mp (hL₀left.2.2.2 (φ x) hφxV hφxnotB)
      have haR : a ∈ R.A := haA
      rw [← hf.2.1] at haR
      obtain ⟨u, huU, rfl⟩ := Finset.mem_map.mp haR
      have hunotV : u ∉ α.V := fun h ↦ by
        have hφuB : φ u ∈ L₀.B := by
          change φ u ∈ R.B; rw [← hf.2.2.1]; exact Finset.mem_map_of_mem φ h
        exact hwav (φ u) w.start_mem_support hφuB
      have huO : u ∈ (α.U ∪ α.V) \ (α.U ∩ α.V) :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ huU, fun h ↦ hunotV (Finset.mem_inter.mp h).2⟩
      obtain ⟨p⟩ := ofRibbon_walk_lift R w rfl rfl
      refine ⟨u, huO, ⟨p.map ⟨id, fun {a b} hab ↦ ?_⟩⟩⟩
      obtain ⟨hne, hmem⟩ := Shape.simpleGraph_adj.mp hab
      exact ⟨hne, hnoAB ▸ Multiset.mem_toFinset.mpr hmem⟩
  have hdisc0 : α.disconnComps = ∅ := by
    have hdv0 : α.disconnVerts = ∅ := by simp [AugShape.disconnVerts_eq, hconn_all]
    simp [AugShape.disconnComps_eq, hdv0]
  refine ⟨(ofRibbon_E_nodup R).mpr hL₀sk.1, by rw [ofRibbon_U_card]; exact hAd,
    by rw [ofRibbon_V_card]; exact hBd, ?_, ?_, ?_, ?_⟩
  · intro e he
    change e ∈ α.edgeSupport \ α.nonABEdges at he
    rw [hnoAB, Finset.sdiff_self] at he
    exact (Finset.notMem_empty _ he).elim
  · intro K hK
    change K ∈ α.disconnComps at hK
    rw [hdisc0] at hK
    exact (Finset.notMem_empty _ hK).elim
  · change α.F_miss = _
    apply Finset.map_injective (mapNonDiagEdgeEmb φ)
    rw [hf.2.2.2.2.1, Finset.map_union, Finset.map_union, map_edgesInside_emb, map_edgesInside_emb,
      map_crossEdges_emb φ (by rw [hconn_all]; exact Finset.disjoint_sdiff),
      hf.2.1, hf.2.2.1, ofRibbon_map_inter, hconn_all, ofRibbon_map_nonABVerts]
    change L₀.bdEdges ∪ L₀.abEdges =
      (edgesInside L₀.A ∪ edgesInside L₀.B) ∪ crossEdges (L₀.A ∩ L₀.B) (L₀.V \ (L₀.A ∩ L₀.B))
    ext e
    simp only [Ribbon.bdEdges_eq, Ribbon.abEdges_eq, Finset.mem_union, mem_crossEdges,
      mem_edgesInside,
      Finset.mem_sdiff, Finset.mem_inter]
    constructor
    · rintro ((hA | hB) | ⟨⟨u, hu, hue⟩, ⟨v, ⟨hvV, _⟩, hve⟩⟩)
      · exact Or.inl (Or.inl hA)
      · exact Or.inl (Or.inr hB)
      · exact Or.inr ⟨⟨u, hu, hue⟩, ⟨v, ⟨hvV, fun h ↦ by simp [h.1] at *⟩, hve⟩⟩
    · rintro ((hA | hB) | ⟨⟨u, ⟨huA, huB⟩, hue⟩, ⟨v, ⟨hvV, hvnotAB⟩, hve⟩⟩)
      · exact Or.inl (Or.inl hA)
      · exact Or.inl (Or.inr hB)
      · by_cases hvA : v ∈ L₀.A
        · left; left; intro w hw
          have hne : u ≠ v := fun h ↦ hvnotAB ⟨hvA, h ▸ huB⟩
          rcases e with ⟨⟨a, b⟩, _⟩
          simp only [Sym2.mem_iff] at hue hve hw
          rcases hue with rfl | rfl <;> rcases hve with rfl | rfl
          · exact (hne rfl).elim
          · rcases hw with rfl | rfl <;> assumption
          · rcases hw with rfl | rfl <;> assumption
          · exact (hne rfl).elim
        · by_cases hvB : v ∈ L₀.B
          · left; right; intro w hw
            have hne : u ≠ v := fun h ↦ hvnotAB ⟨h ▸ huA, hvB⟩
            rcases e with ⟨⟨a, b⟩, _⟩
            simp only [Sym2.mem_iff] at hue hve hw
            rcases hue with rfl | rfl <;> rcases hve with rfl | rfl
            · exact (hne rfl).elim
            · rcases hw with rfl | rfl <;> assumption
            · rcases hw with rfl | rfl <;> assumption
            · exact (hne rfl).elim
          · right
            exact ⟨⟨u, ⟨huA, huB⟩, hue⟩, ⟨v, ⟨hvV, by simp [hvA, hvB]⟩, hve⟩⟩
  · change α.Q_quasi = α.disconnComps.val.map _
    rw [hdisc0, Finset.empty_val, Multiset.map_zero]
    have hQ0 : α.Q_quasi.map (fun S ↦ S.map (mapNonDiagEdgeEmb φ)) = 0 := hf.2.2.2.2.2
    exact Multiset.map_eq_zero.mp hQ0

/-- Every permissible augmented middle ribbon `U ∈ permMiddleOfMidSet T₀`
(`T₀ ∈ validMiddleMidSkeletons`) yields an `AugShape.IsPermissibleShape d`. -/
theorem ofRibbon_isPermissibleShape_of_middle {n d D_V : ℕ} {T₀ : Ribbon n}
    (hT₀ : T₀ ∈ validMiddleMidSkeletons n d D_V) {U : AugRibbon n}
    (hU : U ∈ permMiddleOfMidSet T₀) :
    (AugShape.ofRibbon U).IsPermissibleShape d := by
  classical
  obtain ⟨hT₀p, _, hT₀sk⟩ := Finset.mem_filter.mp hT₀
  obtain ⟨_, hAd, hBd, _⟩ := mem_properRibbonsLe.mp hT₀p
  obtain ⟨hUp, hsk_eq, _⟩ := mem_permMiddleOfMidSet_props hT₀sk hU
  simp only [permMiddleOfMidSet_eq] at hU
  obtain ⟨⟨f, hf_mem⟩, _, rfl⟩ := Finset.mem_image.mp hU
  let R := augMiddleOfMid T₀ (fun C hC ↦ f ⟨C, hC⟩)
    (fun C hC ↦ Fintype.mem_piFinset.mp hf_mem ⟨C, hC⟩)
  let α := AugShape.ofRibbon R
  let φ := ofRibbonEmbed R
  have hf := ofRibbon_map_fields R
  have hRV : R.V = T₀.V := rfl
  have hRA : R.A = T₀.A := rfl
  have hRB : R.B = T₀.B := rfl
  have hR_nonAB : R.nonABEdges = T₀.midEdges := by
    ext e
    simp only [R, AugRibbon.nonABEdges_eq, AugRibbon.nonABVerts_eq, augMiddleOfMid_V,
      augMiddleOfMid_A, augMiddleOfMid_B, augMiddleOfMid_E,
      AugRibbon.toRibbon_E,
      Ribbon.edgeSupport_eq, Finset.mem_inter, Multiset.mem_toFinset, Finset.mem_val,
        Finset.mem_union,
      Finset.mem_image, Finset.mem_attach, true_and, mem_edgesInside, Finset.mem_sdiff]
    constructor
    · rintro ⟨heM | ⟨⟨C, hC⟩, rfl⟩, hnotAB⟩
      · exact heM
      · obtain ⟨⟨u, hu, hue⟩, _⟩ := mem_crossEdges.mp (Fintype.mem_piFinset.mp hf_mem ⟨C, hC⟩)
        exact ((hnotAB u hue).2 (Finset.mem_inter.mp hu)).elim
    · intro heM
      refine ⟨Or.inl heM, fun u hu ↦
        ⟨T₀.hE e (Multiset.mem_toFinset.mp (Finset.filter_subset _ _ heM)) u hu,
          fun h ↦ (Finset.mem_filter.mp heM).2.2.2 u hu (Finset.mem_inter.mpr h)⟩⟩
  have hT₀sk_self : T₀.midSkeleton = T₀ := by
    apply Ribbon.ext <;> try rfl
    simp only [Ribbon.midSkeleton_E
      ]
    rw [← hT₀sk.2, Ribbon.edgeSupport_eq, Multiset.toFinset_val]
    exact Multiset.dedup_eq_self.mpr (Ribbon.isProper_iff.mp hT₀sk.1)
  have hnonAB_adj : ∀ x y : Fin α.v, α.nonABGraph.Adj x y ↔ T₀.simpleGraph.Adj (φ x) (φ y) := by
    intro x y
    simp only [AugShape.nonABGraph_adj, Ribbon.simpleGraph_adj]
    constructor
    · rintro ⟨hne, he⟩
      have hφne : φ x ≠ φ y := fun h ↦ hne (φ.injective h)
      refine ⟨hφne, ?_⟩
      have he' : mapNonDiagEdge φ ⟨s(x, y), Sym2.mk_isDiag_iff.not.mpr hne⟩ ∈ T₀.midEdges := by
        rw [← hR_nonAB, ← ofRibbon_map_nonABEdges R]; exact Finset.mem_map_of_mem _ he
      rw [mapNonDiagEdge_mk φ hne, ← hT₀sk.2] at he'
      exact Multiset.mem_toFinset.mp he'
    · rintro ⟨hφne, he⟩
      have hne : x ≠ y := fun h ↦ hφne (congrArg φ h)
      refine ⟨hne, ?_⟩
      have heM : (⟨s(φ x, φ y), Sym2.mk_isDiag_iff.not.mpr hφne⟩ : NonDiagEdge n) ∈
          α.nonABEdges.map (mapNonDiagEdgeEmb φ) := by
        rw [ofRibbon_map_nonABEdges R, hR_nonAB, ← hT₀sk.2]; exact Multiset.mem_toFinset.mpr he
      obtain ⟨e₀, he₀, hEq⟩ := Finset.mem_map.mp heM
      have h1 := mapNonDiagEdge_mk φ hne
      exact (mapNonDiagEdge_injective φ (hEq.trans h1.symm)) ▸ he₀
  have hnonAB_reach : ∀ x y : Fin α.v,
      α.nonABGraph.Reachable x y ↔ T₀.simpleGraph.Reachable (φ x) (φ y) := by
    intro x y
    constructor
    · intro ⟨p⟩
      exact ⟨p.map ⟨φ, fun {a b} h ↦ (hnonAB_adj a b).mp h⟩⟩
    · intro ⟨p⟩
      have hlift : ∀ {u v : Fin n} (w : T₀.simpleGraph.Walk u v) {a b : Fin α.v},
          φ a = u → φ b = v → α.nonABGraph.Reachable a b := by
        intro u v w
        induction w with
        | @nil a₀ =>
          intro a b ha hb; rw [φ.injective (ha.trans hb.symm)]
        | @cons a₀ b₀ c₀ hab w' ih =>
          intro a b ha hb
          have hbV : b₀ ∈ R.V :=
            T₀.hE _ (Ribbon.simpleGraph_adj.mp hab).2 b₀ (Sym2.mem_mk_right _ _)
          obtain ⟨k, _, hk⟩ := Finset.mem_map.mp ((ofRibbon_map_univ R).symm ▸ hbV)
          exact ((hnonAB_adj a k).mpr (by rw [ha, hk]; exact hab)).reachable.trans (ih hk hb)
      exact hlift p rfl rfl
  have hconn_map : α.connFromOuter.map φ =
      ((T₀.A ∪ T₀.B) \ (T₀.A ∩ T₀.B)) ∪ T₀.connFromOuter := by
    ext v
    rw [Finset.mem_map, Finset.mem_union]
    simp only [AugShape.connFromOuter_eq, Ribbon.connFromOuter_eq, hT₀sk_self, Finset.mem_filter]
    constructor
    · rintro ⟨x, ⟨hxnab, u, huO, hru⟩, rfl⟩
      have hφxV : φ x ∈ T₀.V := by
        change φ x ∈ R.V
        rw [← ofRibbon_map_univ R]; exact Finset.mem_map_of_mem φ (Finset.mem_univ x)
      have hφx_notAB : φ x ∉ T₀.A ∩ T₀.B := fun h ↦
        (Finset.mem_sdiff.mp hxnab).2 (by
          obtain ⟨y, hy, hEq⟩ := Finset.mem_map.mp ((ofRibbon_map_inter R).symm ▸ h)
          exact (φ.injective hEq) ▸ hy)
      by_cases hU : φ x ∈ T₀.A ∪ T₀.B
      · exact Or.inl (Finset.mem_sdiff.mpr ⟨hU, hφx_notAB⟩)
      · right
        have hφuO : φ u ∈ (T₀.A ∪ T₀.B) \ (T₀.A ∩ T₀.B) := by
          rw [← hRA, ← hRB, ← ofRibbon_map_union R, ← ofRibbon_map_inter R, ← Finset.map_sdiff]
          exact Finset.mem_map_of_mem φ huO
        exact ⟨Finset.mem_sdiff.mpr ⟨hφxV, hU⟩, φ u, hφuO, ((hnonAB_reach u x).mp hru).symm⟩
    · rintro (hO | ⟨hvS, u, huO, hru⟩)
      · obtain ⟨hvU, hvnotAB⟩ := Finset.mem_sdiff.mp hO
        have hvV : v ∈ R.V :=
          (Finset.mem_union.mp hvU).elim (fun h ↦ T₀.hA h) (fun h ↦ T₀.hB h)
        obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp ((ofRibbon_map_univ R).symm ▸ hvV)
        have hxnab : x ∈ α.nonABVerts := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h ↦
          hvnotAB (ofRibbon_map_inter R ▸ Finset.mem_map_of_mem φ h)⟩
        have hxO : x ∈ (α.U ∪ α.V) \ (α.U ∩ α.V) := by
          rw [← Finset.mem_map' φ, Finset.map_sdiff, ofRibbon_map_union R, ofRibbon_map_inter R]
          exact Finset.mem_sdiff.mpr ⟨hvU, hvnotAB⟩
        exact ⟨x, ⟨hxnab, x, hxO, SimpleGraph.Reachable.refl x⟩, rfl⟩
      · obtain ⟨hvV, hvnotU⟩ := Finset.mem_sdiff.mp hvS
        have hvR : v ∈ R.V := hvV
        obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp ((ofRibbon_map_univ R).symm ▸ hvR)
        have huV : u ∈ R.V :=
          (Finset.mem_union.mp (Finset.mem_sdiff.mp huO).1).elim (fun h ↦ T₀.hA h) (fun h ↦ T₀.hB h)
        obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp ((ofRibbon_map_univ R).symm ▸ huV)
        have hxnab : x ∈ α.nonABVerts := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h ↦
          hvnotU (Finset.mem_union_left _ (Finset.mem_inter.mp
            (ofRibbon_map_inter R ▸ Finset.mem_map_of_mem φ h)).1)⟩
        have hyO : y ∈ (α.U ∪ α.V) \ (α.U ∩ α.V) := by
          rw [← Finset.mem_map' φ, Finset.map_sdiff, ofRibbon_map_union R, ofRibbon_map_inter R]
          exact huO
        exact ⟨x, ⟨hxnab, y, hyO, (hnonAB_reach y x).mpr hru.symm⟩, rfl⟩
  have hdv_map : α.disconnVerts.map φ = T₀.disconnVerts := by
    simp only [AugShape.disconnVerts_eq, Ribbon.disconnVerts_eq]
    rw [Finset.map_sdiff, ofRibbon_map_nonABVerts R, hconn_map]
    ext v; simp only [R, AugRibbon.nonABVerts_eq, augMiddleOfMid_V, augMiddleOfMid_A,
      augMiddleOfMid_B,
      Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨⟨hvV, hvnotAB⟩, hnot⟩
      exact ⟨⟨hvV, fun hvU ↦ hnot (Or.inl ⟨hvU, hvnotAB⟩)⟩, fun hc ↦ hnot (Or.inr hc)⟩
    · rintro ⟨⟨hvV, hvnotU⟩, hnotc⟩
      exact ⟨⟨hvV, fun hvAB ↦ hvnotU (Or.inl (Finset.mem_inter.mp hvAB).1)⟩,
        fun h ↦ h.elim (fun h1 ↦ hvnotU h1.1) hnotc⟩
  have hdc_map : α.disconnComps.image (fun K ↦ K.map φ) = T₀.disconnComps := by
    ext C
    simp only [AugShape.disconnComps_eq, Ribbon.disconnComps_eq, hT₀sk_self, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      have hφx : φ x ∈ T₀.disconnVerts := hdv_map ▸ Finset.mem_map_of_mem φ hx
      refine ⟨φ x, hφx, ?_⟩
      ext v
      simp only [Finset.mem_map, Finset.mem_filter]
      constructor
      · rintro ⟨hvD, hr⟩
        obtain ⟨y, hyD, rfl⟩ := Finset.mem_map.mp (hdv_map.symm ▸ hvD)
        exact ⟨y, ⟨(Finset.mem_sdiff.mp hyD).1, (hnonAB_reach x y).mpr hr⟩, rfl⟩
      · rintro ⟨y, ⟨hynab, hxy⟩, rfl⟩
        have hyD : y ∈ α.disconnVerts := Finset.mem_sdiff.mpr ⟨hynab, fun hyc ↦
          (Finset.mem_sdiff.mp hx).2 (by
            obtain ⟨_, u, hu, huy⟩ := Finset.mem_filter.mp hyc
            exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hx).1, u, hu, huy.trans hxy.symm⟩)⟩
        exact ⟨hdv_map ▸ Finset.mem_map_of_mem φ hyD, (hnonAB_reach x y).mp hxy⟩
    · rintro ⟨v, hvD, rfl⟩
      obtain ⟨x, hxD, rfl⟩ := Finset.mem_map.mp (hdv_map.symm ▸ hvD)
      refine ⟨α.nonABVerts.filter (fun y ↦ α.nonABGraph.Reachable x y), ⟨x, hxD, rfl⟩, ?_⟩
      ext w
      simp only [Finset.mem_map, Finset.mem_filter]
      constructor
      · rintro ⟨y, ⟨hynab, hxy⟩, rfl⟩
        have hyD : y ∈ α.disconnVerts := Finset.mem_sdiff.mpr ⟨hynab, fun hyc ↦
          (Finset.mem_sdiff.mp hxD).2 (by
            obtain ⟨_, u, hu, huy⟩ := Finset.mem_filter.mp hyc
            exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hxD).1, u, hu, huy.trans hxy.symm⟩)⟩
        exact ⟨hdv_map ▸ Finset.mem_map_of_mem φ hyD, (hnonAB_reach x y).mp hxy⟩
      · rintro ⟨hwD, hr⟩
        obtain ⟨y, hyD, rfl⟩ := Finset.mem_map.mp (hdv_map.symm ▸ hwD)
        exact ⟨y, ⟨(Finset.mem_sdiff.mp hyD).1, (hnonAB_reach x y).mpr hr⟩, rfl⟩
  refine ⟨(ofRibbon_E_nodup R).mpr hUp, by rw [ofRibbon_U_card R]; exact hAd,
    by rw [ofRibbon_V_card R]; exact hBd, ?_, ?_, ?_, ?_⟩
  · intro e he
    have he' : mapNonDiagEdge φ e ∈ R.toRibbon.edgeSupport \ T₀.midEdges := by
      rw [← ofRibbon_map_edgeSupport R, ← hR_nonAB, ← ofRibbon_map_nonABEdges R, ← Finset.map_sdiff]
      exact Finset.mem_map_of_mem (mapNonDiagEdgeEmb φ) he
    obtain ⟨heE, henotM⟩ := Finset.mem_sdiff.mp he'
    simp only [R, augMiddleOfMid_E,
      AugRibbon.toRibbon_E,
      Ribbon.edgeSupport_eq, Multiset.mem_toFinset,
      Finset.mem_val, Finset.mem_union, Finset.mem_image, Finset.mem_attach, true_and] at heE
    rcases heE with heM | ⟨⟨C, hC⟩, hfe⟩
    · exact (henotM heM).elim
    · obtain ⟨K, hK, hKC⟩ := Finset.mem_image.mp (hdc_map.symm ▸ hC)
      refine ⟨K, hK, ?_⟩
      have hdisj : Disjoint (α.U ∩ α.V) K := Finset.disjoint_left.mpr fun x hxAB hxK ↦
        (Finset.mem_sdiff.mp ((α.disconnComps_props.1 K hK).2.2 hxK)).2
          (Finset.mem_union_left _ (Finset.mem_inter.mp hxAB).1)
      rw [← Finset.mem_map' (mapNonDiagEdgeEmb φ), map_crossEdges_emb φ hdisj,
        ofRibbon_map_inter R, hKC]
      have hfe' : mapNonDiagEdgeEmb φ e = f ⟨C, hC⟩ := hfe.symm
      rw [hfe']
      exact Fintype.mem_piFinset.mp hf_mem ⟨C, hC⟩
  · intro K hK
    have hdisj : Disjoint (α.U ∩ α.V) K := Finset.disjoint_left.mpr fun x hxAB hxK ↦
      (Finset.mem_sdiff.mp ((α.disconnComps_props.1 K hK).2.2 hxK)).2
        (Finset.mem_union_left _ (Finset.mem_inter.mp hxAB).1)
    have hC : K.map φ ∈ T₀.disconnComps := by
      rw [← hdc_map]; exact Finset.mem_image_of_mem _ hK
    have hmap_eq : (α.edgeSupport ∩ crossEdges (α.U ∩ α.V) K).map (mapNonDiagEdgeEmb φ) =
        {f ⟨K.map φ, hC⟩} := by
      rw [Finset.map_inter, ofRibbon_map_edgeSupport R, map_crossEdges_emb φ hdisj,
        ofRibbon_map_inter R]
      ext ed
      simp only [R, augMiddleOfMid_A, augMiddleOfMid_B, augMiddleOfMid_E,
        AugRibbon.toRibbon_E,
        Ribbon.edgeSupport_eq, Finset.mem_inter,
        Multiset.mem_toFinset, Finset.mem_val, Finset.mem_union, Finset.mem_image,
        Finset.mem_attach, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨heM | ⟨⟨C', hC'⟩, rfl⟩, hed⟩
        · obtain ⟨⟨u, hu, hue⟩, _⟩ := mem_crossEdges.mp hed
          exact ((Finset.mem_filter.mp heM).2.2.2 u hue hu).elim
        · have hCeq : C' = K.map φ := by
            by_contra hne
            have hdisjC := (Ribbon.disconnComps_partition T₀).1 hC' hC hne
            obtain ⟨⟨u₁, hu₁, hu₁e⟩, ⟨v₁, hv₁, hv₁e⟩⟩ :=
              mem_crossEdges.mp (Fintype.mem_piFinset.mp hf_mem ⟨C', hC'⟩)
            obtain ⟨_, ⟨v₂, hv₂, hv₂e⟩⟩ := mem_crossEdges.mp hed
            have hne1 : u₁ ≠ v₁ := fun h ↦
              (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp
                ((Ribbon.disconnComps_nonempty_and_subset T₀ hC').2 hv₁)).1).2
                (Finset.mem_union_left _ (Finset.mem_inter.mp (h ▸ hu₁)).1)
            have hv₂_ne_u₁ : v₂ ≠ u₁ := fun h ↦
              (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp
                ((Ribbon.disconnComps_nonempty_and_subset T₀ hC).2 hv₂)).1).2
                (Finset.mem_union_left _ (Finset.mem_inter.mp (h ▸ hu₁)).1)
            have hv_eq : v₁ = v₂ := by
              set ef := f ⟨C', hC'⟩
              rcases ef with ⟨sf, _⟩
              induction sf using Sym2.ind with
              | _ a b =>
                simp only [Sym2.mem_iff] at hu₁e hv₁e hv₂e
                rcases hu₁e with h1 | h1 <;> rcases hv₁e with h2 | h2 <;>
                  rcases hv₂e with h3 | h3
                · exact (hne1 (h1.trans h2.symm)).elim
                · exact (hne1 (h1.trans h2.symm)).elim
                · exact (hv₂_ne_u₁ (h3.trans h1.symm)).elim
                · exact h2.trans h3.symm
                · exact h2.trans h3.symm
                · exact (hv₂_ne_u₁ (h3.trans h1.symm)).elim
                · exact (hne1 (h1.trans h2.symm)).elim
                · exact (hne1 (h1.trans h2.symm)).elim
            exact Finset.disjoint_left.mp hdisjC hv₁ (hv_eq ▸ hv₂)
          subst hCeq; rfl
      · rintro rfl
        exact ⟨Or.inr ⟨⟨K.map φ, hC⟩, rfl⟩, Fintype.mem_piFinset.mp hf_mem ⟨K.map φ, hC⟩⟩
    change (α.edgeSupport ∩ crossEdges (α.U ∩ α.V) K).card = 1
    rw [← Finset.card_map (mapNonDiagEdgeEmb φ), hmap_eq, Finset.card_singleton]
  · change α.F_miss =
      (edgesInside α.U ∪ edgesInside α.V) ∪ crossEdges (α.U ∩ α.V) α.connFromOuter
    have hdisjC : Disjoint (α.U ∩ α.V) α.connFromOuter := Finset.disjoint_left.mpr fun x hxAB hxC ↦
      (Finset.mem_sdiff.mp (Finset.mem_filter.mp hxC).1).2 hxAB
    apply Finset.map_injective (mapNonDiagEdgeEmb φ)
    rw [hf.2.2.2.2.1, Finset.map_union, Finset.map_union, map_edgesInside_emb, map_edgesInside_emb,
      map_crossEdges_emb φ hdisjC, hf.2.1, hf.2.2.1, ofRibbon_map_inter R, hconn_map]
    change T₀.bdEdges ∪ crossEdges (T₀.A ∩ T₀.B) T₀.connFromOuter =
      (edgesInside T₀.A ∪ edgesInside T₀.B) ∪
        crossEdges (T₀.A ∩ T₀.B) (((T₀.A ∪ T₀.B) \ (T₀.A ∩ T₀.B)) ∪ T₀.connFromOuter)
    ext e
    simp only [Ribbon.bdEdges_eq, Finset.mem_union, mem_crossEdges, mem_edgesInside,
      Finset.mem_sdiff,
      Finset.mem_inter]
    constructor
    · rintro ((hA | hB) | ⟨⟨u, hu, hue⟩, ⟨v, hv, hve⟩⟩)
      · exact Or.inl (Or.inl hA)
      · exact Or.inl (Or.inr hB)
      · exact Or.inr ⟨⟨u, hu, hue⟩, ⟨v, Or.inr hv, hve⟩⟩
    · rintro ((hA | hB) | ⟨⟨u, ⟨huA, huB⟩, hue⟩, ⟨v, (⟨hvA | hvB, hvnotAB⟩ | hvC), hve⟩⟩)
      · exact Or.inl (Or.inl hA)
      · exact Or.inl (Or.inr hB)
      · left; left; intro w hw
        have hne : u ≠ v := fun h ↦ hvnotAB ⟨hvA, h ▸ huB⟩
        rcases e with ⟨⟨a, b⟩, _⟩
        simp only [Sym2.mem_iff] at hue hve hw
        rcases hue with rfl | rfl <;> rcases hve with rfl | rfl
        · exact (hne rfl).elim
        · rcases hw with rfl | rfl <;> assumption
        · rcases hw with rfl | rfl <;> assumption
        · exact (hne rfl).elim
      · left; right; intro w hw
        have hne : u ≠ v := fun h ↦ hvnotAB ⟨h ▸ huA, hvB⟩
        rcases e with ⟨⟨a, b⟩, _⟩
        simp only [Sym2.mem_iff] at hue hve hw
        rcases hue with rfl | rfl <;> rcases hve with rfl | rfl
        · exact (hne rfl).elim
        · rcases hw with rfl | rfl <;> assumption
        · rcases hw with rfl | rfl <;> assumption
        · exact (hne rfl).elim
      · exact Or.inr ⟨⟨u, ⟨huA, huB⟩, hue⟩, ⟨v, hvC, hve⟩⟩
  · change α.Q_quasi = _
    have hinjQ : Function.Injective (fun S : Finset (NonDiagEdge α.v) ↦
        S.map (mapNonDiagEdgeEmb φ)) := fun _ _ h ↦ Finset.map_injective _ h
    apply Multiset.map_injective hinjQ
    rw [hf.2.2.2.2.2, Multiset.map_map]
    change T₀.disconnComps.attach.val.map _ = α.disconnComps.val.map _
    have hbij : T₀.disconnComps.attach = α.disconnComps.attach.image fun ⟨K, hK⟩ ↦
        ⟨K.map φ, by rw [← hdc_map]; exact Finset.mem_image_of_mem _ hK⟩ := by
      ext ⟨C, hC⟩
      simp only [Finset.mem_attach, Finset.mem_image, true_iff, Subtype.mk.injEq, true_and]
      obtain ⟨K, hK, rfl⟩ := Finset.mem_image.mp (hdc_map.symm ▸ hC)
      exact ⟨⟨K, hK⟩, rfl⟩
    have hinjC : Function.Injective (fun x : {K // K ∈ α.disconnComps} ↦
        (⟨x.1.map φ, by rw [← hdc_map]; exact Finset.mem_image_of_mem _ x.2⟩ :
          {C // C ∈ T₀.disconnComps})) :=
      fun ⟨_, _⟩ ⟨_, _⟩ h ↦ Subtype.ext (Finset.map_injective φ (congrArg Subtype.val h))
    rw [hbij, Finset.image_val_of_injOn (fun _ _ _ _ h ↦ hinjC h), Multiset.map_map]
    conv_rhs =>
      rw [← Finset.attach_map_val (s := α.disconnComps), Finset.map_val, Multiset.map_map]
    refine Multiset.map_congr rfl fun ⟨K, hK⟩ _ ↦ ?_
    dsimp only [Function.comp_def]
    have hdisj : Disjoint (α.U ∩ α.V) K := Finset.disjoint_left.mpr fun x hxAB hxK ↦
      (Finset.mem_sdiff.mp ((α.disconnComps_props.1 K hK).2.2 hxK)).2
        (Finset.mem_union_left _ (Finset.mem_inter.mp hxAB).1)
    have hC : K.map φ ∈ T₀.disconnComps := by
      rw [← hdc_map]; exact Finset.mem_image_of_mem _ hK
    change (crossEdges (T₀.A ∩ T₀.B) (K.map φ)).erase (f ⟨K.map φ, hC⟩) =
      (crossEdges (α.U ∩ α.V) K \ α.edgeSupport).map (mapNonDiagEdgeEmb φ)
    rw [Finset.map_sdiff, map_crossEdges_emb φ hdisj, ofRibbon_map_inter R,
      ofRibbon_map_edgeSupport R]
    ext ed
    simp only [Finset.mem_erase, Finset.mem_sdiff, R, augMiddleOfMid_A,
      augMiddleOfMid_B, augMiddleOfMid_E,
      AugRibbon.toRibbon_E,
      Ribbon.edgeSupport_eq, Multiset.mem_toFinset, Finset.mem_val, Finset.mem_union,
      Finset.mem_image, Finset.mem_attach, true_and]
    constructor
    · rintro ⟨hne, hed⟩
      refine ⟨hed, fun h ↦ ?_⟩
      rcases h with heM | ⟨⟨C', hC'⟩, rfl⟩
      · obtain ⟨⟨u, hu, hue⟩, _⟩ := mem_crossEdges.mp hed
        exact (Finset.mem_filter.mp heM).2.2.2 u hue hu
      · apply hne
        have hCeq : C' = K.map φ := by
          by_contra hneC
          have hdisjC := (Ribbon.disconnComps_partition T₀).1 hC' hC hneC
          obtain ⟨⟨u₁, hu₁, hu₁e⟩, ⟨v₁, hv₁, hv₁e⟩⟩ :=
            mem_crossEdges.mp (Fintype.mem_piFinset.mp hf_mem ⟨C', hC'⟩)
          obtain ⟨_, ⟨v₂, hv₂, hv₂e⟩⟩ := mem_crossEdges.mp hed
          have hne1 : u₁ ≠ v₁ := fun h ↦
            (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp
              ((Ribbon.disconnComps_nonempty_and_subset T₀ hC').2 hv₁)).1).2
              (Finset.mem_union_left _ (Finset.mem_inter.mp (h ▸ hu₁)).1)
          have hv₂_ne_u₁ : v₂ ≠ u₁ := fun h ↦
            (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp
              ((Ribbon.disconnComps_nonempty_and_subset T₀ hC).2 hv₂)).1).2
              (Finset.mem_union_left _ (Finset.mem_inter.mp (h ▸ hu₁)).1)
          have hv_eq : v₁ = v₂ := by
            set ef := f ⟨C', hC'⟩
            rcases ef with ⟨sf, _⟩
            induction sf using Sym2.ind with
            | _ a b =>
              simp only [Sym2.mem_iff] at hu₁e hv₁e hv₂e
              rcases hu₁e with h1 | h1 <;> rcases hv₁e with h2 | h2 <;>
                rcases hv₂e with h3 | h3
              · exact (hne1 (h1.trans h2.symm)).elim
              · exact (hne1 (h1.trans h2.symm)).elim
              · exact (hv₂_ne_u₁ (h3.trans h1.symm)).elim
              · exact h2.trans h3.symm
              · exact h2.trans h3.symm
              · exact (hv₂_ne_u₁ (h3.trans h1.symm)).elim
              · exact (hne1 (h1.trans h2.symm)).elim
              · exact (hne1 (h1.trans h2.symm)).elim
          exact Finset.disjoint_left.mp hdisjC hv₁ (hv_eq ▸ hv₂)
        subst hCeq; rfl
    · rintro ⟨hed, hnot⟩
      exact ⟨fun hEq ↦ hnot (Or.inr ⟨⟨K.map φ, hC⟩, hEq.symm⟩), hed⟩

/-- Distinct ribbon orbits produce pairwise non-isomorphic shapes under `AugShape.ofRibbon`. -/
theorem ofRibbon_noniso_of_orbit_ne {n : ℕ} {R₁ R₂ : AugRibbon n}
    (hne : (AugShape.ofRibbon R₁).ribbons n ≠ (AugShape.ofRibbon R₂).ribbons n) :
    ¬ (AugShape.ofRibbon R₁).IsIso (AugShape.ofRibbon R₂) := by
  classical
  rintro ⟨e⟩
  have hcardV : R₁.V.card = R₂.V.card := by
    change (AugShape.ofRibbon R₁).v = (AugShape.ofRibbon R₂).v
    simpa using Fintype.card_congr e.toEquiv
  let φ₁ := ofRibbonEmbed R₁
  let φ₂ := ofRibbonEmbed R₂
  let mkE : ∀ R : AugRibbon n, Fin (AugShape.ofRibbon R).v ≃ ↥R.V := fun R ↦
    Equiv.ofBijective
      (fun i ↦ ⟨ofRibbonEmbed R i,
        ofRibbon_map_univ R ▸ Finset.mem_map_of_mem _ (Finset.mem_univ i)⟩)
      ((Fintype.bijective_iff_injective_and_card _).mpr
        ⟨fun i j h ↦ (ofRibbonEmbed R).injective (congrArg Subtype.val h),
          by simp [Fintype.card_coe, (ofRibbon_map_fields R).1]⟩)
  let e₁ := mkE R₁
  let e₂ := mkE R₂
  let eV : ↥R₁.V ≃ ↥R₂.V := e₁.symm.trans (e.toEquiv.trans e₂)
  have hcompl_card : Fintype.card ↥(Finset.univ \ R₁.V) = Fintype.card ↥(Finset.univ \ R₂.V) := by
    simp only [Fintype.card_coe, Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ, Fintype.card_fin, hcardV]
  let eC : ↥(Finset.univ \ R₁.V) ≃ ↥(Finset.univ \ R₂.V) := Fintype.equivOfCardEq hcompl_card
  let σ : Equiv.Perm (Fin n) :=
    { toFun := fun x ↦ if hx : x ∈ R₁.V then (eV ⟨x, hx⟩).1
        else (eC ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩⟩).1
      invFun := fun y ↦ if hy : y ∈ R₂.V then (eV.symm ⟨y, hy⟩).1
        else (eC.symm ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hy⟩⟩).1
      left_inv := fun x ↦ by
        dsimp only
        by_cases hx : x ∈ R₁.V
        · rw [dite_eq_left hx, dite_eq_left (eV ⟨x, hx⟩).2]
          exact congrArg Subtype.val (eV.symm_apply_apply ⟨x, hx⟩)
        · have hy : (eC ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩⟩).1 ∉ R₂.V :=
            (Finset.mem_sdiff.mp (eC ⟨x, _⟩).2).2
          rw [dite_eq_right hx, dite_eq_right hy]
          exact congrArg Subtype.val
            (eC.symm_apply_apply ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩⟩)
      right_inv := fun y ↦ by
        dsimp only
        by_cases hy : y ∈ R₂.V
        · rw [dite_eq_left hy, dite_eq_left (eV.symm ⟨y, hy⟩).2]
          exact congrArg Subtype.val (eV.apply_symm_apply ⟨y, hy⟩)
        · have hx : (eC.symm ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hy⟩⟩).1 ∉ R₁.V :=
            (Finset.mem_sdiff.mp (eC.symm ⟨y, _⟩).2).2
          rw [dite_eq_right hy, dite_eq_right hx]
          exact congrArg Subtype.val
            (eC.apply_symm_apply ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hy⟩⟩) }
  have hσ_eq : ∀ i : Fin (AugShape.ofRibbon R₁).v, σ (φ₁ i) = φ₂ (e.toEquiv i) := fun i ↦ by
    have hmem : φ₁ i ∈ R₁.V := (e₁ i).2
    have h1 : σ (φ₁ i) = (eV (e₁ i)).1 := by
      change (if hx : φ₁ i ∈ R₁.V then (eV ⟨φ₁ i, hx⟩).1 else _) = _
      rw [dite_eq_left hmem]; rfl
    rw [h1]
    simp only [eV, Equiv.trans_apply, Equiv.symm_apply_apply]
    rfl
  have hcomp : φ₁.trans σ.toEmbedding = e.toEquiv.toEmbedding.trans φ₂ :=
    Function.Embedding.ext fun i ↦ hσ_eq i
  have hRmap : R₁.mapPerm σ = R₂ := by
    rw [← ofRibbon_embed_eq R₁, AugShape.embed_mapPerm, hcomp]
    conv_rhs => rw [← ofRibbon_embed_eq R₂]
    apply AugRibbon.ext
    · change Finset.univ.map (e.toEquiv.toEmbedding.trans φ₂) = Finset.univ.map φ₂
      rw [← Finset.map_map]; congr 1
      ext y; simp only [Finset.mem_map, Finset.mem_univ, true_and, iff_true]
      exact ⟨e.toEquiv.symm y, by simp⟩
    · change (AugShape.ofRibbon R₁).U.map (e.toEquiv.toEmbedding.trans φ₂) =
        (AugShape.ofRibbon R₂).U.map φ₂
      rw [← Finset.map_map, e.map_U]
    · change (AugShape.ofRibbon R₁).V.map (e.toEquiv.toEmbedding.trans φ₂) =
        (AugShape.ofRibbon R₂).V.map φ₂
      rw [← Finset.map_map, e.map_V]
    · change (AugShape.ofRibbon R₁).E.map (mapNonDiagEdge (e.toEquiv.toEmbedding.trans φ₂)) =
        (AugShape.ofRibbon R₂).E.map (mapNonDiagEdge φ₂)
      have hfn : mapNonDiagEdge (e.toEquiv.toEmbedding.trans φ₂) =
          mapNonDiagEdge φ₂ ∘ mapNonDiagEdge e.toEquiv.toEmbedding := by
        funext ed; exact mapNonDiagEdge_trans _ _ ed
      rw [hfn, ← Multiset.map_map, e.map_E]
    · change (AugShape.ofRibbon R₁).F_miss.map
          (mapNonDiagEdgeEmb (e.toEquiv.toEmbedding.trans φ₂)) =
        (AugShape.ofRibbon R₂).F_miss.map (mapNonDiagEdgeEmb φ₂)
      rw [← mapNonDiagEdgeEmb_trans, ← Finset.map_map, e.map_F]
    · change (AugShape.ofRibbon R₁).Q_quasi.map (fun S ↦ S.map
          (mapNonDiagEdgeEmb (e.toEquiv.toEmbedding.trans φ₂))) =
        (AugShape.ofRibbon R₂).Q_quasi.map (fun S ↦ S.map (mapNonDiagEdgeEmb φ₂))
      have hfn : (fun S : Finset (NonDiagEdge (AugShape.ofRibbon R₁).v) ↦
            S.map (mapNonDiagEdgeEmb (e.toEquiv.toEmbedding.trans φ₂))) =
          (fun S : Finset (NonDiagEdge (AugShape.ofRibbon R₂).v) ↦
            S.map (mapNonDiagEdgeEmb φ₂)) ∘
          (fun S : Finset (NonDiagEdge (AugShape.ofRibbon R₁).v) ↦
            S.map (mapNonDiagEdgeEmb e.toEquiv.toEmbedding)) := by
        funext S; simp only [Function.comp_apply, ← mapNonDiagEdgeEmb_trans, Finset.map_map]
      rw [hfn, ← Multiset.map_map, e.map_Q]
  exact hne ((AugShape.ofRibbon_ribbons_eq_iff R₁ R₂).mpr ⟨σ, hRmap⟩)

/-- Exact identity relating `sepCombExp` and `vertexExcess` for any vertex separator `S` of `α`. -/
theorem sepCombExp_eq_vertexExcess_add (α : AugShape) {S : Finset (Fin α.v)}
    (hS : IsVertexSep α.toShape.simpleGraph α.U α.V S) :
    (α.sepCombExp S : ℝ) =
      α.vertexExcess + ((S.card : ℝ) - ((α.U.card + α.V.card : ℕ) : ℝ) / 2) := by
  have hinter : α.U ∩ α.V ⊆ S := inter_subset_of_isVertexSep hS
  have h1 : (Finset.univ \ (α.U ∪ α.V)).card + (α.U ∪ α.V).card = α.v := by
    have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (α.U ∪ α.V))
    simpa [Fintype.card_fin] using this
  have h2 : (S \ (α.U ∩ α.V)).card + (α.U ∩ α.V).card = S.card :=
    Finset.card_sdiff_add_card_eq_card hinter
  have h3 := Finset.card_union_add_card_inter α.U α.V
  have hnat : α.sepCombExp S + (α.U.card + α.V.card) = α.v + S.card := by
    simp only [AugShape.sepCombExp_eq]; omega
  have hR : (α.sepCombExp S : ℝ) + ((α.U.card + α.V.card : ℕ) : ℝ) =
      (α.v : ℝ) + (S.card : ℝ) := by
    exact_mod_cast hnat
  simp only [AugShape.vertexExcess_eq]
  linarith

end Papers.arxiv_2111_09250
