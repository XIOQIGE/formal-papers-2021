module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sajal Kumar Mukherjee and Sanjay Mukherjee,
   "Generalized Larcombe-Fenessey invariants of matrix powers", arXiv:2109.10343,
   https://arxiv.org/abs/2109.10343 (DOI 10.1080/03081087.2022.2036087). Original paper copyright
   (c) 2021 Sajal Kumar Mukherjee and Sanjay Mukherjee, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.GroupTheory.Perm.Sign
public import TauCeti.AlgebraicTopology.SimplicialComplex.ChainComplex

import Mathlib.GroupTheory.Perm.Fin
import TauCeti.Data.Fin.Tuple.Sort

/-!
# Signed Simplices and Oriented Boundary Formulas

Formalization of oriented simplices, oriented edges, and their ordered simplicial boundary
formulas on abstract simplicial complexes.

## Main declarations

* `Papers.arxiv_2109_10343.SignedCell`: a realization `q`-cell paired with an orientation sign
  in `ℤˣ`, together with negation and its embedding `toChain` into
  `TauCeti.OrderedSimplicialChain`.
* `Papers.arxiv_2109_10343.orientedSimplex`, `Papers.arxiv_2109_10343.orientedEdge`:
  oriented `q`-simplices from injective vertex tuples and oriented `1`-cells from distinct
  adjacent vertices, together with permutation equivariance and explicit boundary formulas.

## Source correspondence

* `main.tex` (`arXiv:2109.10343`):
  - Section 2 (lines 93–117): `SignedCell`, `orientedSimplex`, `orientedSimplex_comp_perm`,
    `boundary_orientedSimplex_toChain`, `orientedEdge`, `orientedEdge_swap`,
    `boundary_orientedEdge_toChain`.
-/

namespace Papers.arxiv_2109_10343

open AbstractSimplicialComplex TauCeti

/-! ### Signed simplices -/

public section

section SignedCell

variable {ι : Type*}

/-- A `q`-dimensional realization cell of an abstract simplicial complex `K` equipped with an
orientation sign in `ℤˣ`. -/
@[ext]
structure SignedCell (K : AbstractSimplicialComplex ι) (q : ℕ) where
  /-- The underlying `q`-dimensional cell of `K`. -/
  cell : K.RealizationCell q
  /-- The orientation sign in `ℤˣ`. -/
  sign : ℤˣ

namespace SignedCell

variable {K : AbstractSimplicialComplex ι} {q : ℕ}

/-- Negating a signed cell negates its orientation sign while fixing its underlying cell. -/
instance instInvolutiveNeg : InvolutiveNeg (SignedCell K q) where
  neg s := ⟨s.cell, -s.sign⟩
  neg_neg s := by
    ext
    · rfl
    · simp

/-- Negating a signed cell preserves its underlying realization cell. -/
@[simp, grind =]
theorem neg_cell (s : SignedCell K q) : (-s).cell = s.cell := by
  rfl

/-- Negating a signed cell negates its orientation sign. -/
@[simp, grind =]
theorem neg_sign (s : SignedCell K q) : (-s).sign = -s.sign := by
  rfl

/-- Double negation of a signed cell is the identity. -/
theorem neg_neg (s : SignedCell K q) : -(-s) = s :=
  _root_.neg_neg s

/-- Negating a signed cell never produces the same signed cell. -/
theorem neg_ne_self (s : SignedCell K q) : -s ≠ s := by
  intro h
  have hs : -s.sign = s.sign := congrArg SignedCell.sign h
  rcases Int.units_eq_one_or s.sign with h1 | h1 <;> simp [h1] at hs

/-- The ordered integral `q`-chain associated to a signed `q`-cell `s`. -/
noncomputable def toChain (s : SignedCell K q) : OrderedSimplicialChain K ℤ q :=
  (s.sign : ℤ) • Finsupp.single s.cell 1

/-- Definitional formula for `SignedCell.toChain`. -/
theorem toChain_def (s : SignedCell K q) :
    s.toChain = (s.sign : ℤ) • Finsupp.single s.cell 1 := by
  rfl

/-- Coefficient evaluation of `SignedCell.toChain` on any `q`-cell `σ`. -/
@[simp, grind =]
theorem toChain_apply (s : SignedCell K q) (σ : RealizationCell K q)
    [Decidable (s.cell = σ)] :
    s.toChain σ = if s.cell = σ then (s.sign : ℤ) else 0 := by
  simp [toChain, Finsupp.single_apply]

/-- Negating a signed cell negates its associated ordered chain. -/
@[simp, grind =]
theorem toChain_neg (s : SignedCell K q) : (-s).toChain = -s.toChain := by
  simp [toChain, neg_smul]

/-- The map `SignedCell.toChain` into ordered integral chains is injective. -/
theorem toChain_injective : Function.Injective (toChain (K := K) (q := q)) := by
  classical
  intro s₁ s₂ h
  have hval := DFunLike.congr_fun h s₁.cell
  simp only [toChain_apply, ↓reduceIte] at hval
  split_ifs at hval with hcell
  · exact SignedCell.ext hcell.symm (Units.ext hval)
  · exact absurd hval (Units.ne_zero _)

end SignedCell

end SignedCell

/-! ### Oriented simplices and oriented edges -/

section OrientedSimplex

variable {ι : Type*} [LinearOrder ι]

/-- The signed `q`-cell induced by an injective tuple of vertices `v : Fin (q + 1) → ι` whose
range is a face of `K`, with sign given by the sign of the sorting permutation `Tuple.sort v`. -/
def orientedSimplex {K : AbstractSimplicialComplex ι} {q : ℕ} (v : Fin (q + 1) → ι)
    (hv : Function.Injective v) (hmem : Finset.univ.image v ∈ K) : SignedCell K q where
  cell := ⟨⟨Finset.univ.image v, hmem⟩, by simp [Finset.card_image_of_injective _ hv]⟩
  sign := Equiv.Perm.sign (Tuple.sort v)

/-- Definitional formula for `orientedSimplex`. -/
theorem orientedSimplex_def {K : AbstractSimplicialComplex ι} {q : ℕ} (v : Fin (q + 1) → ι)
    (hv : Function.Injective v) (hmem : Finset.univ.image v ∈ K) :
    orientedSimplex v hv hmem =
      ⟨⟨⟨Finset.univ.image v, hmem⟩, by simp [Finset.card_image_of_injective _ hv]⟩,
        Equiv.Perm.sign (Tuple.sort v)⟩ := by
  rfl

/-- The underlying cell of `orientedSimplex v hv hmem` has vertex set `Finset.univ.image v`. -/
@[simp, grind =]
theorem orientedSimplex_cell {K : AbstractSimplicialComplex ι} {q : ℕ} (v : Fin (q + 1) → ι)
    (hv : Function.Injective v) (hmem : Finset.univ.image v ∈ K) :
    (orientedSimplex v hv hmem).cell =
      ⟨⟨Finset.univ.image v, hmem⟩, by simp [Finset.card_image_of_injective _ hv]⟩ := by
  rfl

/-- The orientation sign of `orientedSimplex v hv hmem` is `Equiv.Perm.sign (Tuple.sort v)`. -/
@[simp, grind =]
theorem orientedSimplex_sign {K : AbstractSimplicialComplex ι} {q : ℕ} (v : Fin (q + 1) → ι)
    (hv : Function.Injective v) (hmem : Finset.univ.image v ∈ K) :
    (orientedSimplex v hv hmem).sign = Equiv.Perm.sign (Tuple.sort v) := by
  rfl

/-- Permuting the vertex ordering of an oriented `q`-simplex by `π` preserves its underlying cell
and multiplies its orientation sign by `Equiv.Perm.sign π`. -/
theorem orientedSimplex_comp_perm {K : AbstractSimplicialComplex ι} {q : ℕ}
    (v : Fin (q + 1) → ι) (hv : Function.Injective v) (hmem : Finset.univ.image v ∈ K)
    (π : Equiv.Perm (Fin (q + 1))) :
    orientedSimplex (v ∘ π) (hv.comp π.injective)
        (by simpa [← Finset.image_image, Finset.image_univ_of_surjective π.surjective] using hmem) =
      ⟨(orientedSimplex v hv hmem).cell,
        Equiv.Perm.sign π * (orientedSimplex v hv hmem).sign⟩ := by
  ext : 1
  · apply RealizationCell.ext
    simp [← Finset.image_image, Finset.image_univ_of_surjective π.surjective]
  · have hcomp : (v ∘ π) ∘ Tuple.sort (v ∘ π) = v ∘ Tuple.sort v :=
      Tuple.comp_perm_comp_sort_eq_comp_sort
    have hperm : π * Tuple.sort (v ∘ π) = Tuple.sort v := by
      ext i : 1
      rw [Equiv.Perm.mul_apply]
      exact hv (congrFun hcomp i)
    have hsort : Tuple.sort (v ∘ π) = π⁻¹ * Tuple.sort v := by
      rw [← hperm, inv_mul_cancel_left]
    simp only [orientedSimplex_sign, hsort, map_mul, Equiv.Perm.sign_inv]

/-- The oriented simplex associated to the canonical increasing vertex enumeration
`c.vertexEmbedding` of a cell `c` is `c` with sign `1`. -/
theorem orientedSimplex_vertexEmbedding {K : AbstractSimplicialComplex ι} {q : ℕ}
    (c : K.RealizationCell q) :
    orientedSimplex c.vertexEmbedding c.vertexEmbedding.injective (by simp [c.1.2]) =
      ⟨c, 1⟩ := by
  ext : 1
  · apply RealizationCell.ext
    simp
  · have hmono : Monotone c.vertexEmbedding := c.strictMono_vertexEmbedding.monotone
    have hsort : Tuple.sort c.vertexEmbedding = Equiv.refl _ :=
      Tuple.sort_eq_refl_iff_monotone.mpr hmono
    simp [hsort]

/-- The ordered simplicial boundary of the chain of an oriented `(m + 1)`-simplex equals the
alternating sum of the chains of its codimension-one faces obtained by omitting one vertex at a
time. -/
theorem boundary_orientedSimplex_toChain {K : AbstractSimplicialComplex ι} {m : ℕ}
    (v : Fin (m + 2) → ι) (hv : Function.Injective v) (hmem : Finset.univ.image v ∈ K) :
    OrderedSimplicialChain.boundary ℤ m (orientedSimplex v hv hmem).toChain =
      ∑ i : Fin (m + 2), (-1 : ℤ) ^ (i : ℕ) •
        (orientedSimplex (v ∘ i.succAbove) (hv.comp Fin.succAbove_right_injective)
          (K.isRelLowerSet_faces.mem_of_le hmem
            (Finset.image_subset_iff.mpr fun _ _ ↦ Finset.mem_image_of_mem v (Finset.mem_univ _))
            ⟨v (i.succAbove 0), Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩)).toChain := by
  let c : K.RealizationCell (m + 1) := (orientedSimplex v hv hmem).cell
  let σ : Equiv.Perm (Fin (m + 2)) := Tuple.sort v
  have hv_sort : ⇑c.vertexEmbedding = v ∘ σ := by
    have hmono1 : StrictMono c.vertexEmbedding := c.strictMono_vertexEmbedding
    have hmono2 : StrictMono (v ∘ σ) := Tuple.strictMono_comp_sort hv
    have hrange : Set.range c.vertexEmbedding = Set.range (v ∘ σ) := by
      have h1 : Set.range c.vertexEmbedding = (c.1.1 : Set ι) := by
        rw [← c.image_vertexEmbedding, Finset.coe_image, Finset.coe_univ, Set.image_univ]
      have h2 : Set.range (v ∘ σ) = (c.1.1 : Set ι) := by
        rw [Tuple.range_comp_sort v, ← Set.image_univ, ← Finset.coe_univ, ← Finset.coe_image]
        rfl
      exact h1.trans h2.symm
    exact (hmono1.range_inj_of_wellFoundedLT hmono2).mp hrange
  have hlhs :
      OrderedSimplicialChain.boundary ℤ m (orientedSimplex v hv hmem).toChain =
        ∑ j : Fin (m + 2), ((Equiv.Perm.sign σ : ℤ) * (-1 : ℤ) ^ (j : ℕ)) •
          Finsupp.single (c.face j) (1 : ℤ) := by
    rw [SignedCell.toChain_def, orientedSimplex_sign, map_zsmul,
      OrderedSimplicialChain.boundary_single_one,
      OrderedSimplicialChain.boundaryCell_def, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_smul]
  rw [hlhs]
  conv_rhs => rw [← Equiv.sum_comp σ]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  let τ : Equiv.Perm (Fin (m + 1)) := Tuple.sort (v ∘ (σ j).succAbove)
  have hcell :
      (orientedSimplex (v ∘ (σ j).succAbove) (hv.comp Fin.succAbove_right_injective)
        (K.isRelLowerSet_faces.mem_of_le hmem
          (Finset.image_subset_iff.mpr fun _ _ ↦ Finset.mem_image_of_mem v (Finset.mem_univ _))
          ⟨v ((σ j).succAbove 0), Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩)).cell =
        c.face j := by
    apply RealizationCell.ext
    rw [orientedSimplex_cell]
    have hsub : (c.face j).1.1 = Finset.univ.image (c.face j).vertexEmbedding :=
      (c.face j).image_vertexEmbedding.symm
    rw [hsub, RealizationCell.vertexEmbedding_face, hv_sort]
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
    have hcs :
        v ∘ (σ j).succAbove ∘ τ = v ∘ σ ∘ (σ.symm (σ j)).succAbove :=
      Tuple.comp_succAbove_comp_sort (σ j)
    rw [Equiv.symm_apply_apply] at hcs
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨τ.symm k, by simpa [τ] using (congrFun hcs (τ.symm k)).symm⟩
    · rintro ⟨k, rfl⟩
      exact ⟨τ k, by simpa [τ] using congrFun hcs k⟩
  have hperm_eq :
      Equiv.Perm.decomposeFin'Symm (σ j) τ = σ * Equiv.Perm.decomposeFin'Symm j 1 := by
    ext k : 1
    induction k using Fin.cases with
    | zero => simp
    | succ k =>
      have hcs :
          v ∘ (σ j).succAbove ∘ τ = v ∘ σ ∘ (σ.symm (σ j)).succAbove :=
        Tuple.comp_succAbove_comp_sort (σ j)
      rw [Equiv.symm_apply_apply] at hcs
      have hk := hv (congrFun hcs k)
      simpa [σ, τ] using hk
  have hsign_eq :
      (-1 : ℤˣ) ^ ((σ j : ℕ)) * Equiv.Perm.sign τ =
        Equiv.Perm.sign σ * (-1 : ℤˣ) ^ (j : ℕ) := by
    have hs := congrArg Equiv.Perm.sign hperm_eq
    simp only [Equiv.Perm.sign_decomposeFin'Symm, map_mul, map_one, mul_one] at hs
    exact hs
  have hsign_int :
      (-1 : ℤ) ^ (σ j : ℕ) * (Equiv.Perm.sign τ : ℤ) =
        (Equiv.Perm.sign σ : ℤ) * (-1 : ℤ) ^ (j : ℕ) := by
    have hunit := congrArg (fun u : ℤˣ ↦ (u : ℤ)) hsign_eq
    simpa [Units.val_mul, Units.val_pow_eq_pow_val] using hunit
  rw [SignedCell.toChain_def, hcell, orientedSimplex_sign, smul_smul, hsign_int]

/-- The oriented `1`-simplex connecting distinct vertices `u` and `v` of an edge `{u, v} ∈ K`,
oriented positively when `u < v` and negatively when `v < u`. -/
def orientedEdge (K : AbstractSimplicialComplex ι) {u v : ι} (huv : u ≠ v)
    (hmem : ({u, v} : Finset ι) ∈ K) : SignedCell K 1 :=
  ⟨⟨⟨{u, v}, hmem⟩, Finset.card_pair huv⟩, if u < v then 1 else -1⟩

/-- Definitional formula for `orientedEdge`. -/
theorem orientedEdge_def (K : AbstractSimplicialComplex ι) {u v : ι} (huv : u ≠ v)
    (hmem : ({u, v} : Finset ι) ∈ K) :
    orientedEdge K huv hmem =
      ⟨⟨⟨{u, v}, hmem⟩, Finset.card_pair huv⟩, if u < v then 1 else -1⟩ := by
  rfl

/-- The underlying `1`-cell of `orientedEdge K huv hmem` has vertex set `{u, v}`. -/
@[simp, grind =]
theorem orientedEdge_cell (K : AbstractSimplicialComplex ι) {u v : ι} (huv : u ≠ v)
    (hmem : ({u, v} : Finset ι) ∈ K) :
    (orientedEdge K huv hmem).cell = ⟨⟨{u, v}, hmem⟩, Finset.card_pair huv⟩ := by
  rfl

/-- The orientation sign of `orientedEdge K huv hmem` is `1` if `u < v` and `-1` otherwise. -/
@[simp, grind =]
theorem orientedEdge_sign (K : AbstractSimplicialComplex ι) {u v : ι} (huv : u ≠ v)
    (hmem : ({u, v} : Finset ι) ∈ K) :
    (orientedEdge K huv hmem).sign = if u < v then 1 else -1 := by
  rfl

/-- Swapping the endpoints of an oriented edge negates the signed `1`-cell. -/
theorem orientedEdge_swap (K : AbstractSimplicialComplex ι) {u v : ι} (huv : u ≠ v)
    (hmem : ({u, v} : Finset ι) ∈ K) :
    orientedEdge K huv.symm (by simpa [Finset.pair_comm] using hmem) =
      -(orientedEdge K huv hmem) := by
  ext : 1
  · apply RealizationCell.ext
    simp [Finset.pair_comm]
  · simp only [orientedEdge_sign, SignedCell.neg_sign]
    rcases lt_trichotomy u v with h | h | h
    · simp [h, h.not_gt]
    · exact absurd h huv
    · simp [h, h.not_gt]

omit [LinearOrder ι] in
private lemma pair_inj {u v : ι} (huv : u ≠ v) : Function.Injective ![u, v] := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

private lemma image_pair {u v : ι} : Finset.univ.image ![u, v] = ({u, v} : Finset ι) := by
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  tauto

/-- Every oriented edge coincides with the oriented `1`-simplex of the two-element tuple
`![u, v]`. -/
theorem orientedEdge_eq_orientedSimplex (K : AbstractSimplicialComplex ι) {u v : ι}
    (huv : u ≠ v) (hmem : ({u, v} : Finset ι) ∈ K) :
    orientedEdge K huv hmem =
      orientedSimplex ![u, v]
        (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all)
        (by
          have himg : Finset.univ.image ![u, v] = ({u, v} : Finset ι) := by
            ext x
            simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_singleton, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val_fin_one]
            tauto
          simpa [himg] using hmem) := by
  ext : 1
  · apply RealizationCell.ext
    change ({u, v} : Finset ι) = Finset.univ.image ![u, v]
    exact image_pair.symm
  · change (if u < v then (1 : ℤˣ) else -1) = Equiv.Perm.sign (Tuple.sort ![u, v])
    split_ifs with hlt
    · have hmono : Monotone ![u, v] := by
        intro i j hij
        fin_cases i <;> fin_cases j <;> simp_all [hlt.le]
      rw [Tuple.sort_eq_refl_iff_monotone.mpr hmono]
      rfl
    · have hgt : v < u := lt_of_le_of_ne (not_lt.mp hlt) huv.symm
      have hsort : Equiv.swap (0 : Fin 2) 1 = Tuple.sort ![u, v] := by
        rw [Tuple.eq_sort_iff]
        refine ⟨?_, ?_⟩
        · intro i j hij
          fin_cases i <;> fin_cases j <;> simp_all [hgt.le]
        · intro i j hij heq
          have heq' := (pair_inj huv) heq
          have hij' : i = j := (Equiv.swap (0 : Fin 2) 1).injective heq'
          subst hij'
          exact le_rfl
      rw [← hsort, Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1)]

/-- The `0`-boundary of the chain of an oriented edge from `u` to `v` is the `0`-chain
`[v] - [u]`. -/
theorem boundary_orientedEdge_toChain (K : AbstractSimplicialComplex ι) {u v : ι}
    (huv : u ≠ v) (hmem : ({u, v} : Finset ι) ∈ K) :
    OrderedSimplicialChain.boundary ℤ 0 (orientedEdge K huv hmem).toChain =
      Finsupp.single (RealizationCell.vertex K v) 1 -
        Finsupp.single (RealizationCell.vertex K u) 1 := by
  have hb := boundary_orientedSimplex_toChain (K := K) (m := 0) ![u, v]
    (pair_inj huv) (by simpa [image_pair] using hmem)
  erw [orientedEdge_eq_orientedSimplex K huv hmem, hb, Fin.sum_univ_two]
  have hv_mem : Finset.univ.image (![u, v] ∘ (0 : Fin 2).succAbove) ∈ K := by
    simpa [Finset.univ_unique] using (show ({v} : Finset ι) ∈ K from K.singleton_mem v)
  have hu_mem : Finset.univ.image (![u, v] ∘ (1 : Fin 2).succAbove) ∈ K := by
    simpa [Finset.univ_unique] using (show ({u} : Finset ι) ∈ K from K.singleton_mem u)
  have h0 :
      (orientedSimplex (![u, v] ∘ (0 : Fin 2).succAbove)
        ((pair_inj huv).comp Fin.succAbove_right_injective) hv_mem).toChain =
      Finsupp.single (RealizationCell.vertex K v) 1 := by
    have hs :
        orientedSimplex (![u, v] ∘ (0 : Fin 2).succAbove)
          ((pair_inj huv).comp Fin.succAbove_right_injective) hv_mem =
        ⟨RealizationCell.vertex K v, 1⟩ := by
      ext : 1
      · apply RealizationCell.ext
        simp [Finset.univ_unique]
      · simp [Subsingleton.elim (Tuple.sort _) 1]
    rw [hs, SignedCell.toChain_def]
    simp
  have h1 :
      (orientedSimplex (![u, v] ∘ (1 : Fin 2).succAbove)
        ((pair_inj huv).comp Fin.succAbove_right_injective) hu_mem).toChain =
      Finsupp.single (RealizationCell.vertex K u) 1 := by
    have hs :
        orientedSimplex (![u, v] ∘ (1 : Fin 2).succAbove)
          ((pair_inj huv).comp Fin.succAbove_right_injective) hu_mem =
        ⟨RealizationCell.vertex K u, 1⟩ := by
      ext : 1
      · apply RealizationCell.ext
        simp [Finset.univ_unique]
      · simp [Subsingleton.elim (Tuple.sort _) 1]
    rw [hs, SignedCell.toChain_def]
    simp
  erw [h0, h1]
  simp [sub_eq_add_neg]

end OrientedSimplex

end

end Papers.arxiv_2109_10343
