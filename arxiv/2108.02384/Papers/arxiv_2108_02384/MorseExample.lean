module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Shiquan Ren, Chong Wang, Chengyuan Wu, and
Jie Wu, "On The Discrete Morse Functions for Hypergraphs", arXiv:2108.02384 (v1),
https://arxiv.org/abs/2108.02384. Original paper copyright (c) 2021 Shiquan Ren, Chong Wang,
Chengyuan Wu, and Jie Wu, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2108_02384.EmbeddedHomology
public import Papers.arxiv_2108_02384.CriticalCharacterization

/-!
# Worked Hypergraph Example: Chain Complexes, Embedded Homology, and Discrete Morse Restrictions

Section 6 (`\label{ex-6.8}` and Figure 2, `lines 2200–2367`) of Ren, Wang, Wu, and Wu
(`arXiv:2108.02384v1`) on
$\mathcal{H} = \{\{0\}, \{1\}, \{2\}, \{3\}, \{0, 1\}, \{0, 3\}, \{1, 3\}, \{0, 1, 2\}\}$ over
`Fin 4`: associated complexes $\Delta\mathcal{H}$ and $\delta\mathcal{H}$, chain complexes
$\mathrm{Inf}_*(\mathcal{H})$ and $\mathrm{Sup}_*(\mathcal{H})$, embedded homology
$H_*(\mathcal{H}; R)$ over any ring $R$, and the discrete Morse function $\overline{f}$ on
$\Delta\mathcal{H}$ with restrictions $f = \overline{f}|_{\mathcal{H}}$ and
$\underline{f} = f|_{\delta\mathcal{H}}$ (items (i)–(vii)).

## Main declarations

- `FinHypergraph.example61Hypergraph`, `FinHypergraph.example61_upperComplex_eq`,
  `FinHypergraph.example61_lowerComplex_eq`, `FinHypergraph.example61_infChain_one`,
  `FinHypergraph.example61_infChain_two`, `FinHypergraph.example61_supChain_one`.
- `FinHypergraph.example61EmbeddedHomologyZeroEquiv`,
  `FinHypergraph.example61EmbeddedHomologyOneEquiv`,
  `FinHypergraph.example61_embeddedHomology_ge_two_subsingleton`.
- `FinHypergraph.example61UpperFun`, `FinHypergraph.example61Fun`,
  `FinHypergraph.example61_v012_criticalSet_diff_case3`, `FinHypergraph.example61LowerFun`,
  `FinHypergraph.example61VertexComplex_morse_summary`.

## Formalization Notes

1. In `arXiv:2108.02384v1` (`\label{ex-6.8}`(vi), `main.tex` lines 2277–2279), the formula for
   $\mathbb{V} = \mathrm{grad}\,f$ retains $\mathbb{V}(\{v_0, v_2\}) = \{v_0, v_1, v_2\}$ from
   item (v). Since $\{v_0, v_2\} \notin \mathcal{H}$
   (`FinHypergraph.notMem_example61Hypergraph_v02`),
   $(\{v_0, v_2\}, \{v_0, v_1, v_2\}) \notin \mathrm{grad}\,f$
   (`FinHypergraph.notMem_gradField_example61Fun_v02_v012`); instead $\mathrm{grad}\,f =
   \{(\{v_0\}, \{v_0, v_1\})\}$ (`FinHypergraph.gradField_example61Fun`), $R(\mathbb{V})(c) = 0$ for
   $c \ne \{v_0\}$ (`FinHypergraph.gradientLinearMap_example61Fun_eq_zero_of_ne`), and
   $\{v_0, v_1, v_2\}$ witnesses Case 3 of `\label{co-4.a}`
   (`FinHypergraph.example61_v012_criticalSet_diff_case3`).
2. In `arXiv:2108.02384v1` (`\label{ex-6.8}`(iv) and (vii), `main.tex` lines 2238–2240 and
   2283–2295), $\delta\mathcal{H}$ is listed as $\{\{v_0\}, \{v_1\}, \{v_2\}, \{v_3\}\}$, giving
   $M(\underline{f}, \delta\mathcal{H}) = \{\{v_0\}, \{v_1\}, \{v_2\}, \{v_3\}\}$ and
   $\underline{\mathbb{V}} = 0$. Since $\{v_0\}, \{v_1\}, \{v_3\} \in \mathcal{H}$,
   $\delta\mathcal{H} = \{\{v_0\}, \{v_1\}, \{v_2\}, \{v_3\}, \{v_0, v_1\}, \{v_0, v_3\},
   \{v_1, v_3\}\}$ (`FinHypergraph.example61_lowerComplex_eq`,
   `FinHypergraph.example61_lowerComplex_ne_vertices`), $M(\underline{f}, \delta\mathcal{H}) =
   \{\{v_1\}, \{v_2\}, \{v_3\}, \{v_0, v_3\}, \{v_1, v_3\}\}$
   (`FinHypergraph.criticalSimplices_example61LowerFun`), and $\mathrm{grad}\,\underline{f} =
   \{(\{v_0\}, \{v_0, v_1\})\}$ (`FinHypergraph.gradField_example61LowerFun`), while restricting to
   `FinHypergraph.example61VertexComplex` gives the vertex-only formulas
   (`FinHypergraph.example61VertexComplex_morse_summary`).
-/

public section
noncomputable section

namespace Papers.arxiv_2108_02384
namespace FinHypergraph

open PreAbstractSimplicialComplex (OrderedChain)

section Helpers

private def subchainHomologyEquivCyclesOfBoundariesEqBot {V : Type*} [LinearOrder V]
    {K : PreAbstractSimplicialComplex V} (R : Type*) [Ring R]
    {C : ∀ n : ℕ, Submodule R (K.OrderedChain R n)} {n : ℕ} (h : K.SubchainBoundaries C n = ⊥) :
    K.SubchainHomology C n ≃ₗ[R] K.SubchainCycles C n :=
  Submodule.quotEquivOfEqBot ((K.SubchainBoundaries C n).comap (K.SubchainCycles C n).subtype)
    (by rw [h, Submodule.comap_bot]; exact LinearMap.ker_eq_bot.mpr Subtype.coe_injective)

private theorem orderedChain_eq_sum {K : PreAbstractSimplicialComplex (Fin 4)} {R : Type*}
    [Semiring R] {m n : ℕ} (cells : Fin m → K.OrderedCell n) (sets : Fin m → Finset (Fin 4))
    (hsets : Function.Injective sets) (hval : ∀ i, (cells i).1.1 = sets i)
    (hsurj : Function.Surjective cells) (x : K.OrderedChain R n) :
    x = ∑ i : Fin m, Finsupp.single (cells i) (x (cells i)) := by
  classical
  have hinj : Function.Injective cells := fun i j hij ↦
    hsets ((hval i).symm.trans ((congrArg (fun c ↦ c.1.1) hij).trans (hval j)))
  ext c; obtain ⟨i₀, rfl⟩ := hsurj c
  rw [Finsupp.finsetSum_apply, Finset.sum_eq_single i₀, Finsupp.single_eq_same]
  · exact fun i _ hi ↦ by rw [Finsupp.single_apply, ite_eq_right (fun hEq ↦ hi (hinj hEq))]
  · exact fun hmem ↦ (hmem (Finset.mem_univ i₀)).elim

private theorem single_apply_of_val_ne {K : PreAbstractSimplicialComplex (Fin 4)} {R : Type*}
    [Zero R] {n : ℕ} (c d : K.OrderedCell n) (h : c.1.1 ≠ d.1.1) (r : R) :
    Finsupp.single c r d = 0 := by
  rw [Finsupp.single_apply, ite_eq_right (fun hcd ↦ h (congrArg (fun x ↦ x.1.1) hcd))]

private theorem single_cell_apply {K : PreAbstractSimplicialComplex (Fin 4)} {R : Type*}
    [Zero R] {n : ℕ} (c d : K.OrderedCell n) (r : R) :
    Finsupp.single c r d = if c.1.1 = d.1.1 then r else 0 := by
  rw [Finsupp.single_apply]; exact if_congr
    ⟨fun h ↦ congrArg (fun x : K.OrderedCell n ↦ x.1.1) h,
      PreAbstractSimplicialComplex.OrderedCell.ext⟩ rfl rfl

private theorem single_eq_of_val_eq {K : PreAbstractSimplicialComplex (Fin 4)} {R : Type*}
    [Zero R] {n : ℕ} {c : K.OrderedCell n} (d : K.OrderedCell n) (h : c.1.1 = d.1.1) (r : R) :
    Finsupp.single c r = Finsupp.single d r :=
  congrArg (Finsupp.single · r) (PreAbstractSimplicialComplex.OrderedCell.ext h)

private theorem cell_face_eq {K : PreAbstractSimplicialComplex (Fin 4)} {n : ℕ}
    (c : K.OrderedCell (n + 1)) (v : Fin (n + 2) → Fin 4) (hmono : StrictMono v)
    (hmem : ∀ i, v i ∈ c.1.1) (j : Fin (n + 2)) (d : K.OrderedCell n)
    (herase : c.1.1.erase (v j) = d.1.1) : c.face j = d :=
  PreAbstractSimplicialComplex.OrderedCell.ext (by
    have hvj := (congrFun (Finset.orderEmbOfFin_unique c.toTopCell.2
      (fun i ↦ c.toTopCell.vertexEmbedding_mem i) c.toTopCell.strictMono_vertexEmbedding) j).trans
      (congrFun (Finset.orderEmbOfFin_unique c.toTopCell.2 hmem hmono) j).symm
    rw [PreAbstractSimplicialComplex.OrderedCell.face_val, hvj, herase])

private theorem edgeCell_boundary {K : PreAbstractSimplicialComplex (Fin 4)} {R : Type*} [Ring R]
    {a b : Fin 4} (hab : a < b) (va vb : K.OrderedCell 0) (hva : va.1.1 = {a})
    (hvb : vb.1.1 = {b}) (e : K.OrderedCell 1) (he : e.1.1 = {a, b}) (r : R) :
    OrderedChain.boundary K R 0 (Finsupp.single e r) =
      Finsupp.single vb r - Finsupp.single va r := by
  have hm : StrictMono ![a, b] := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all
  have hmem : ∀ i, (![a, b] i) ∈ e.1.1 := fun i ↦ by rw [he]; fin_cases i <;> simp
  rw [OrderedChain.boundary_single, Fin.sum_univ_two,
    cell_face_eq e ![a, b] hm hmem 0 vb (by rw [he, hvb]; clear * - hab; revert a b hab; decide),
    cell_face_eq e ![a, b] hm hmem 1 va (by rw [he, hva]; clear * - hab; revert a b hab; decide)]
  simp [sub_eq_add_neg]

private theorem gradientLinearMap_single_of_erase_one {H : FinHypergraph (Fin 4)}
    {f : Finset (Fin 4) → ℝ} (hf : H.IsDiscreteMorse f) (R : Type*) [Ring R] {n : ℕ}
    (α : H.OrderedCell n) (β : H.OrderedCell (n + 1)) (hmem : (α.1.1, β.1.1) ∈ H.gradField f)
    (v : Fin (n + 2) → Fin 4) (hmono : StrictMono v) (hv : ∀ i, v i ∈ β.1.1)
    (herase : β.1.1.erase (v 1) = α.1.1) :
    H.gradientLinearMap R (H.gradField f) n (Finsupp.single α 1) = Finsupp.single β 1 := by
  have hv1 := (congrFun (Finset.orderEmbOfFin_unique β.toTopCell.2
    (fun i ↦ β.toTopCell.vertexEmbedding_mem i) β.toTopCell.strictMono_vertexEmbedding) 1).trans
    (congrFun (Finset.orderEmbOfFin_unique β.toTopCell.2 hv hmono) 1).symm
  have hface : β.toTopCell.face 1 = α.toTopCell := AbstractSimplicialComplex.RealizationCell.ext
    (by rw [AbstractSimplicialComplex.RealizationCell.face_val, OrderedCell.toTopCell_val,
          OrderedCell.toTopCell_val, hv1, herase])
  rw [hf.gradientLinearMap_gradField_single_of_mem R hmem, incidence_def, ← hface,
    TauCeti.OrderedSimplicialChain.boundaryCell_apply_face]; simp

private theorem gradientLinearMap_single_v0 {H : FinHypergraph (Fin 4)} {f : Finset (Fin 4) → ℝ}
    (hf : H.IsDiscreteMorse f) (R : Type*) [Ring R] (α : H.OrderedCell 0) (β : H.OrderedCell 1)
    (hα : α.1.1 = {0}) (hβ : β.1.1 = {0, 1}) (hmem : (α.1.1, β.1.1) ∈ H.gradField f) :
    H.gradientLinearMap R (H.gradField f) 0 (Finsupp.single α 1) = Finsupp.single β 1 :=
  gradientLinearMap_single_of_erase_one hf R α β hmem ![0, 1]
    (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all)
    (fun i ↦ by rw [hβ]; fin_cases i <;> decide) (by rw [hβ, hα]; decide)

end Helpers

/-! ### 1. The $4$-vertex hypergraph and its associated simplicial complexes -/

/-- The $4$-vertex hypergraph
$\mathcal{H} = \{\{0\}, \{1\}, \{2\}, \{3\}, \{0, 1\}, \{0, 3\}, \{1, 3\}, \{0, 1, 2\}\}$. -/
@[expose] def example61Hypergraph : FinHypergraph (Fin 4) :=
  ofFinset {{0}, {1}, {2}, {3}, {0, 1}, {0, 3}, {1, 3}, {0, 1, 2}} (by decide)

theorem example61Hypergraph_def : example61Hypergraph =
    ofFinset {{0}, {1}, {2}, {3}, {0, 1}, {0, 3}, {1, 3}, {0, 1, 2}} (by decide) := rfl

@[simp, grind =] theorem mem_example61Hypergraph_iff {σ : Finset (Fin 4)} :
    σ ∈ example61Hypergraph ↔ σ = {0} ∨ σ = {1} ∨ σ = {2} ∨ σ = {3} ∨ σ = {0, 1} ∨
      σ = {0, 3} ∨ σ = {1, 3} ∨ σ = {0, 1, 2} := by
  rw [example61Hypergraph_def, mem_ofFinset_iff]; simp

/-- $\{0, 2\}$ is not a hyperedge of `example61Hypergraph`. -/
theorem notMem_example61Hypergraph_v02 : ({0, 2} : Finset (Fin 4)) ∉ example61Hypergraph := by
  rw [mem_example61Hypergraph_iff]; decide

private theorem notMem_example61Hypergraph_v12 :
    ({1, 2} : Finset (Fin 4)) ∉ example61Hypergraph := by rw [mem_example61Hypergraph_iff]; decide

theorem mem_example61_upperComplex_iff {σ : Finset (Fin 4)} :
    σ ∈ example61Hypergraph.upperComplex ↔ σ = {0} ∨ σ = {1} ∨ σ = {2} ∨ σ = {3} ∨
      σ = {0, 1} ∨ σ = {0, 2} ∨ σ = {0, 3} ∨ σ = {1, 2} ∨ σ = {1, 3} ∨ σ = {0, 1, 2} := by
  rw [mem_upperComplex_iff]
  change (∃ τ ∈ example61Hypergraph, τ ∈ {ρ : Finset (Fin 4) | σ ∈ simplexComplex ρ}) ↔ _
  simp only [mem_example61Hypergraph_iff, Set.mem_ofPred_eq, mem_simplexComplex_iff]
  revert σ; decide

/-- $\Delta\mathcal{H} = \mathcal{H} \cup \{\{0, 2\}, \{1, 2\}\}$. -/
theorem example61_upperComplex_eq :
    (example61Hypergraph.upperComplex : Set (Finset (Fin 4))) =
      (example61Hypergraph : Set (Finset (Fin 4))) ∪ {{0, 2}, {1, 2}} := by
  ext σ; simp only [SetLike.mem_coe, mem_example61_upperComplex_iff, Set.mem_union,
    mem_example61Hypergraph_iff, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto

/-- Explicit $10$-simplex enumeration of `example61Hypergraph.upperComplex`. -/
theorem example61_upperComplex_faces_eq :
    (example61Hypergraph.upperComplex : Set (Finset (Fin 4))) =
      {{0}, {1}, {2}, {3}, {0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {0, 1, 2}} := by
  ext σ; simp only [SetLike.mem_coe, mem_example61_upperComplex_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff]

theorem mem_example61_lowerComplex_iff {σ : Finset (Fin 4)} :
    σ ∈ example61Hypergraph.lowerComplex ↔ σ = {0} ∨ σ = {1} ∨ σ = {2} ∨ σ = {3} ∨
      σ = {0, 1} ∨ σ = {0, 3} ∨ σ = {1, 3} := by
  rw [mem_lowerComplex_iff, le_def]
  simp only [mem_example61Hypergraph_iff, mem_ofPreComplex, mem_simplexComplex_iff]
  revert σ; decide

/-- $\delta\mathcal{H} = \{\{0\}, \{1\}, \{2\}, \{3\}, \{0, 1\}, \{0, 3\}, \{1, 3\}\}$. -/
theorem example61_lowerComplex_eq :
    (example61Hypergraph.lowerComplex : Set (Finset (Fin 4))) =
      {{0}, {1}, {2}, {3}, {0, 1}, {0, 3}, {1, 3}} := by
  ext σ; simp only [SetLike.mem_coe, mem_example61_lowerComplex_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff]

/-- $\{0, 1\}, \{0, 3\}, \{1, 3\} \in \delta\mathcal{H}$, so $\delta\mathcal{H} \ne
\{\{0\}, \{1\}, \{2\}, \{3\}\}$. -/
theorem example61_lowerComplex_ne_vertices :
    ({0, 1} : Finset (Fin 4)) ∈ example61Hypergraph.lowerComplex ∧
    ({0, 3} : Finset (Fin 4)) ∈ example61Hypergraph.lowerComplex ∧
    ({1, 3} : Finset (Fin 4)) ∈ example61Hypergraph.lowerComplex ∧
    (example61Hypergraph.lowerComplex : Set (Finset (Fin 4))) ≠ {{0}, {1}, {2}, {3}} := by
  refine ⟨mem_example61_lowerComplex_iff.mpr (by simp),
    mem_example61_lowerComplex_iff.mpr (by simp),
    mem_example61_lowerComplex_iff.mpr (by simp), fun h ↦ ?_⟩
  have hmem : ({0, 1} : Finset (Fin 4)) ∈ (example61Hypergraph.lowerComplex : Set _) :=
    mem_example61_lowerComplex_iff.mpr (by simp)
  rw [h] at hmem; revert hmem; decide

/-! ### 2. Ordered cells, infimum chain complex, and supremum chain complex -/

/-- The $0$-cell $\{0\}$ of `example61Hypergraph.upperComplex`. -/
@[expose] def example61CellV0 : example61Hypergraph.upperComplex.OrderedCell 0 :=
  ⟨⟨{0}, mem_example61_upperComplex_iff.mpr (by simp)⟩, by decide⟩
/-- The $0$-cell $\{1\}$ of `example61Hypergraph.upperComplex`. -/
@[expose] def example61CellV1 : example61Hypergraph.upperComplex.OrderedCell 0 :=
  ⟨⟨{1}, mem_example61_upperComplex_iff.mpr (by simp)⟩, by decide⟩
/-- The $0$-cell $\{2\}$ of `example61Hypergraph.upperComplex`. -/
@[expose] def example61CellV2 : example61Hypergraph.upperComplex.OrderedCell 0 :=
  ⟨⟨{2}, mem_example61_upperComplex_iff.mpr (by simp)⟩, by decide⟩
/-- The $0$-cell $\{3\}$ of `example61Hypergraph.upperComplex`. -/
@[expose] def example61CellV3 : example61Hypergraph.upperComplex.OrderedCell 0 :=
  ⟨⟨{3}, mem_example61_upperComplex_iff.mpr (by simp)⟩, by decide⟩
/-- The $1$-cell $\{0, 1\}$ of `example61Hypergraph.upperComplex`. -/
@[expose] def example61Cell01 : example61Hypergraph.upperComplex.OrderedCell 1 :=
  ⟨⟨{0, 1}, mem_example61_upperComplex_iff.mpr (by simp)⟩, by decide⟩
/-- The $1$-cell $\{0, 2\}$ of `example61Hypergraph.upperComplex`. -/
@[expose] def example61Cell02 : example61Hypergraph.upperComplex.OrderedCell 1 :=
  ⟨⟨{0, 2}, mem_example61_upperComplex_iff.mpr (by simp)⟩, by decide⟩
/-- The $1$-cell $\{0, 3\}$ of `example61Hypergraph.upperComplex`. -/
@[expose] def example61Cell03 : example61Hypergraph.upperComplex.OrderedCell 1 :=
  ⟨⟨{0, 3}, mem_example61_upperComplex_iff.mpr (by simp)⟩, by decide⟩
/-- The $1$-cell $\{1, 2\}$ of `example61Hypergraph.upperComplex`. -/
@[expose] def example61Cell12 : example61Hypergraph.upperComplex.OrderedCell 1 :=
  ⟨⟨{1, 2}, mem_example61_upperComplex_iff.mpr (by simp)⟩, by decide⟩
/-- The $1$-cell $\{1, 3\}$ of `example61Hypergraph.upperComplex`. -/
@[expose] def example61Cell13 : example61Hypergraph.upperComplex.OrderedCell 1 :=
  ⟨⟨{1, 3}, mem_example61_upperComplex_iff.mpr (by simp)⟩, by decide⟩
/-- The $2$-cell $\{0, 1, 2\}$ of `example61Hypergraph.upperComplex`. -/
@[expose] def example61Cell012 : example61Hypergraph.upperComplex.OrderedCell 2 :=
  ⟨⟨{0, 1, 2}, mem_example61_upperComplex_iff.mpr (by simp)⟩, by decide⟩

@[simp] private theorem example61CellV0_val : example61CellV0.1.1 = {0} := rfl
@[simp] private theorem example61CellV1_val : example61CellV1.1.1 = {1} := rfl
@[simp] private theorem example61CellV2_val : example61CellV2.1.1 = {2} := rfl
@[simp] private theorem example61CellV3_val : example61CellV3.1.1 = {3} := rfl
@[simp] private theorem example61Cell01_val : example61Cell01.1.1 = {0, 1} := rfl
@[simp] private theorem example61Cell02_val : example61Cell02.1.1 = {0, 2} := rfl
@[simp] private theorem example61Cell03_val : example61Cell03.1.1 = {0, 3} := rfl
@[simp] private theorem example61Cell12_val : example61Cell12.1.1 = {1, 2} := rfl
@[simp] private theorem example61Cell13_val : example61Cell13.1.1 = {1, 3} := rfl
@[simp] private theorem example61Cell012_val : example61Cell012.1.1 = {0, 1, 2} := rfl

private theorem boundary_example61Cell012 (R : Type*) [Ring R] (r : R) :
    OrderedChain.boundary example61Hypergraph.upperComplex R 1
      (Finsupp.single example61Cell012 r) =
      Finsupp.single example61Cell12 r - Finsupp.single example61Cell02 r +
        Finsupp.single example61Cell01 r := by
  have hm : StrictMono (![0, 1, 2] : Fin 3 → Fin 4) := fun i j h ↦ by
    fin_cases i <;> fin_cases j <;> simp_all
  have hmem : ∀ i, (![0, 1, 2] i) ∈ example61Cell012.1.1 := fun i ↦ by fin_cases i <;> decide
  rw [OrderedChain.boundary_single, Fin.sum_univ_three,
    cell_face_eq example61Cell012 ![0, 1, 2] hm hmem 0 example61Cell12 (by decide),
    cell_face_eq example61Cell012 ![0, 1, 2] hm hmem 1 example61Cell02 (by decide),
    cell_face_eq example61Cell012 ![0, 1, 2] hm hmem 2 example61Cell01 (by decide)]
  simp [sub_eq_add_neg, add_assoc]

private theorem eq_example61Cell012 (c : example61Hypergraph.upperComplex.OrderedCell 2) :
    c = example61Cell012 := PreAbstractSimplicialComplex.OrderedCell.ext (by
  have hmem := mem_example61_upperComplex_iff.mp c.1.2; have hcard : c.1.1.card = 3 := c.2
  change c.1.1 = {0, 1, 2}; generalize c.1.1 = s at hmem hcard; revert s hmem hcard; decide)

private theorem example61_upperChainSubmodule_zero_eq_top (R : Type*) [Semiring R] :
    example61Hypergraph.upperChainSubmodule R 0 = ⊤ := by
  rw [eq_top_iff]; intro x _; rw [mem_upperChainSubmodule_iff]; intro c _
  have hcard : c.1.1.card = 1 := c.2
  rw [mem_example61Hypergraph_iff]; generalize c.1.1 = s at hcard; revert s hcard; decide

private theorem example61_upperChainSubmodule_one_eq_span (R : Type*) [Semiring R] :
    example61Hypergraph.upperChainSubmodule R 1 = Submodule.span R
      {Finsupp.single example61Cell01 1, Finsupp.single example61Cell03 1,
        Finsupp.single example61Cell13 1} := by
  rw [upperChainSubmodule_def]; congr 1; ext x
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨c, hcH, h⟩ ↦ ?_, fun hx ↦ by
    rcases hx with rfl | rfl | rfl <;> (refine ⟨_, ?_, rfl⟩; simp)⟩
  subst h; have hcard : c.1.1.card = 2 := c.2; rw [mem_example61Hypergraph_iff] at hcH
  have hc : c.1.1 = {0, 1} ∨ c.1.1 = {0, 3} ∨ c.1.1 = {1, 3} := by
    generalize c.1.1 = s at hcH hcard; revert s hcH hcard; decide
  rcases hc with h | h | h
  exacts [Or.inl (single_eq_of_val_eq example61Cell01 h 1),
    Or.inr (Or.inl (single_eq_of_val_eq example61Cell03 h 1)),
    Or.inr (Or.inr (single_eq_of_val_eq example61Cell13 h 1))]

private theorem example61_upperChainSubmodule_two_eq_span (R : Type*) [Semiring R] :
    example61Hypergraph.upperChainSubmodule R 2 =
      Submodule.span R {Finsupp.single example61Cell012 1} := by
  rw [upperChainSubmodule_def]; congr 1; ext x
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  exact ⟨fun ⟨c, _, h⟩ ↦ h ▸ congrArg (Finsupp.single · 1) (eq_example61Cell012 c),
    fun h ↦ h ▸ ⟨example61Cell012, by simp, rfl⟩⟩

private theorem isEmpty_example61_orderedCell_ge_three {n : ℕ} (hn : 3 ≤ n) :
    IsEmpty (example61Hypergraph.upperComplex.OrderedCell n) := ⟨fun c ↦ by
  have hmem := mem_example61_upperComplex_iff.mp c.1.2
  have hle : c.1.1.card ≤ 3 := by generalize c.1.1 = s at hmem; revert s hmem; decide
  have hc := c.2; omega⟩

/-- Over any ring $R$, $\mathrm{Inf}_0(\mathcal{H})$ is spanned by $\{0\}, \{1\}, \{2\}, \{3\}$. -/
theorem example61_infChain_zero (R : Type*) [Ring R] :
    example61Hypergraph.infChain R 0 = Submodule.span R
      {Finsupp.single example61CellV0 1, Finsupp.single example61CellV1 1,
        Finsupp.single example61CellV2 1, Finsupp.single example61CellV3 1} := by
  rw [infChain_zero, upperChainSubmodule_def]; congr 1; ext x
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨c, _, h⟩ ↦ ?_, fun hx ↦ by
    rcases hx with rfl | rfl | rfl | rfl <;> (refine ⟨_, ?_, rfl⟩; simp)⟩
  subst h; have hcard : c.1.1.card = 1 := c.2
  have hc : c.1.1 = {0} ∨ c.1.1 = {1} ∨ c.1.1 = {2} ∨ c.1.1 = {3} := by
    generalize c.1.1 = s at hcard; revert s hcard; decide
  rcases hc with h | h | h | h
  exacts [Or.inl (single_eq_of_val_eq example61CellV0 h 1),
    Or.inr (Or.inl (single_eq_of_val_eq example61CellV1 h 1)),
    Or.inr (Or.inr (Or.inl (single_eq_of_val_eq example61CellV2 h 1))),
    Or.inr (Or.inr (Or.inr (single_eq_of_val_eq example61CellV3 h 1)))]

theorem example61_infChain_zero_eq_top (R : Type*) [Ring R] :
    example61Hypergraph.infChain R 0 = ⊤ := by
  rw [infChain_zero, example61_upperChainSubmodule_zero_eq_top]

/-- Over any ring $R$, $\mathrm{Inf}_1(\mathcal{H})$ is spanned by
$\{0, 1\}, \{0, 3\}, \{1, 3\}$. -/
theorem example61_infChain_one (R : Type*) [Ring R] :
    example61Hypergraph.infChain R 1 = Submodule.span R
      {Finsupp.single example61Cell01 1, Finsupp.single example61Cell03 1,
        Finsupp.single example61Cell13 1} := by
  rw [infChain_succ, example61_upperChainSubmodule_zero_eq_top, Submodule.comap_top, inf_top_eq,
    example61_upperChainSubmodule_one_eq_span]

/-- Over any ring $R$, $\mathrm{Inf}_2(\mathcal{H}) = \bot$. -/
theorem example61_infChain_two (R : Type*) [Ring R] :
    example61Hypergraph.infChain R 2 = ⊥ := by
  rw [eq_bot_iff]; intro x hx
  rw [infChain_succ, Submodule.mem_inf, Submodule.mem_comap, mem_upperChainSubmodule_iff,
    mem_upperChainSubmodule_iff] at hx
  have hx_eq : x = Finsupp.single example61Cell012 (x example61Cell012) := by
    ext c; rw [eq_example61Cell012 c, Finsupp.single_eq_same]
  have hr0 : x example61Cell012 = 0 := by
    by_contra hne
    have hb : (OrderedChain.boundary example61Hypergraph.upperComplex R 1 x) example61Cell12 =
        x example61Cell012 := by
      conv_lhs => rw [hx_eq, boundary_example61Cell012]
      rw [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.single_eq_same,
        single_apply_of_val_ne example61Cell02 example61Cell12 (by decide),
        single_apply_of_val_ne example61Cell01 example61Cell12 (by decide)]; simp
    exact notMem_example61Hypergraph_v12
      (hx.2 example61Cell12 (Finsupp.mem_support_iff.mpr (hb.symm ▸ hne)))
  rw [Submodule.mem_bot, hx_eq, hr0, Finsupp.single_zero]

/-- Over any ring $R$, $\mathrm{Inf}_n(\mathcal{H}) = \bot$ for every $n \ge 2$. -/
theorem example61_infChain_ge_two (R : Type*) [Ring R] {n : ℕ} (hn : 2 ≤ n) :
    example61Hypergraph.infChain R n = ⊥ := by
  rcases eq_or_lt_of_le hn with rfl | hlt
  · exact example61_infChain_two R
  · rw [eq_bot_iff]; intro x _; rw [Submodule.mem_bot]; ext c
    exact (isEmpty_example61_orderedCell_ge_three hlt).elim c

/-- Over any ring $R$, $\mathrm{Sup}_0(\mathcal{H})$ is spanned by $\{0\}, \{1\}, \{2\}, \{3\}$. -/
theorem example61_supChain_zero (R : Type*) [Ring R] :
    example61Hypergraph.supChain R 0 = Submodule.span R
      {Finsupp.single example61CellV0 1, Finsupp.single example61CellV1 1,
        Finsupp.single example61CellV2 1, Finsupp.single example61CellV3 1} := by
  rw [← example61_infChain_zero R]
  exact le_antisymm (by rw [example61_infChain_zero_eq_top]; exact le_top)
    (example61Hypergraph.infChain_le_supChain R 0)

theorem example61_supChain_zero_eq_top (R : Type*) [Ring R] :
    example61Hypergraph.supChain R 0 = ⊤ := by
  rw [example61_supChain_zero, ← example61_infChain_zero, example61_infChain_zero_eq_top]

/-- Over any ring $R$, $\mathrm{Sup}_2(\mathcal{H})$ is spanned by $\{0, 1, 2\}$. -/
theorem example61_supChain_two (R : Type*) [Ring R] :
    example61Hypergraph.supChain R 2 = Submodule.span R {Finsupp.single example61Cell012 1} := by
  have hD3 : example61Hypergraph.upperChainSubmodule R 3 = ⊥ := by
    rw [eq_bot_iff]; intro x _; rw [Submodule.mem_bot]; ext c
    exact (isEmpty_example61_orderedCell_ge_three le_rfl).elim c
  rw [supChain_eq, hD3, Submodule.map_bot, sup_bot_eq, example61_upperChainSubmodule_two_eq_span]

theorem example61_supChain_two_eq_top (R : Type*) [Ring R] :
    example61Hypergraph.supChain R 2 = ⊤ := by
  rw [eq_top_iff]; intro x _; rw [supChain_eq]; refine Submodule.mem_sup_left ?_
  rw [mem_upperChainSubmodule_iff]; intro c _; rw [eq_example61Cell012 c]; simp

/-- Over any ring $R$, $\mathrm{Sup}_1(\mathcal{H})$ is spanned by
$\{0, 1\}, \{0, 3\}, \{1, 3\}, \{1, 2\} - \{0, 2\}$. -/
theorem example61_supChain_one (R : Type*) [Ring R] :
    example61Hypergraph.supChain R 1 = Submodule.span R
      {Finsupp.single example61Cell01 1, Finsupp.single example61Cell03 1,
        Finsupp.single example61Cell13 1,
        Finsupp.single example61Cell12 1 - Finsupp.single example61Cell02 1} := by
  rw [supChain_eq, example61_upperChainSubmodule_one_eq_span,
    example61_upperChainSubmodule_two_eq_span, Submodule.map_span, Set.image_singleton,
    boundary_example61Cell012, ← Submodule.span_union]
  let S : Set (example61Hypergraph.upperComplex.OrderedChain R 1) :=
    {Finsupp.single example61Cell01 1, Finsupp.single example61Cell03 1,
      Finsupp.single example61Cell13 1} ∪
    {Finsupp.single example61Cell12 1 - Finsupp.single example61Cell02 1 +
      Finsupp.single example61Cell01 1}
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro x ((rfl | rfl | rfl) | rfl)
    exacts [Submodule.subset_span (Or.inl rfl), Submodule.subset_span (Or.inr (Or.inl rfl)),
      Submodule.subset_span (Or.inr (Or.inr (Or.inl rfl))),
      add_mem (Submodule.subset_span (Or.inr (Or.inr (Or.inr rfl))))
        (Submodule.subset_span (Or.inl rfl))]
  · rintro x (rfl | rfl | rfl | rfl)
    exacts [Submodule.subset_span (Or.inl (Or.inl rfl)),
      Submodule.subset_span (Or.inl (Or.inr (Or.inl rfl))),
      Submodule.subset_span (Or.inl (Or.inr (Or.inr rfl))), by
        rw [SetLike.mem_coe]
        have hsub := sub_mem (Submodule.subset_span (R := R) (s := S) (Or.inr rfl))
          (Submodule.subset_span (R := R) (s := S) (Or.inl (Or.inl rfl)))
        rwa [add_sub_cancel_right] at hsub]

/-! ### 3. Embedded homology over an arbitrary ring -/

private def example61ZeroPhi (R : Type*) [Ring R] :
    example61Hypergraph.upperComplex.OrderedChain R 0 →ₗ[R] R × R where
  toFun z := (z example61CellV0 + z example61CellV1 + z example61CellV3, z example61CellV2)
  map_add' _ _ := Prod.ext (by simp only [Finsupp.add_apply, Prod.fst_add]; abel) rfl
  map_smul' _ _ := Prod.ext
    (by simp only [Finsupp.smul_apply, smul_eq_mul, RingHom.id_apply, Prod.smul_fst, mul_add]) rfl

private def example61ZeroPsi (R : Type*) [Ring R] :
    R × R →ₗ[R] example61Hypergraph.upperComplex.OrderedChain R 0 where
  toFun p := Finsupp.single example61CellV0 p.1 + Finsupp.single example61CellV2 p.2
  map_add' _ _ := by simp only [Prod.fst_add, Prod.snd_add, Finsupp.single_add]; abel
  map_smul' _ _ := by
    simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, smul_add, Finsupp.smul_single]

private theorem example61ZeroB0_le_ker (R : Type*) [Ring R] :
    (example61Hypergraph.upperComplex.SubchainBoundaries
      (example61Hypergraph.infChain R) 0).comap
      (example61Hypergraph.upperComplex.SubchainCycles (example61Hypergraph.infChain R) 0).subtype ≤
    LinearMap.ker ((example61ZeroPhi R).comp
      (example61Hypergraph.upperComplex.SubchainCycles
        (example61Hypergraph.infChain R) 0).subtype) := by
  rintro ⟨z, hz⟩ ⟨w, hw, rfl⟩
  refine (show example61Hypergraph.infChain R 1 ≤ LinearMap.ker ((example61ZeroPhi R).comp
      (OrderedChain.boundary example61Hypergraph.upperComplex R 0)) from ?_) hw
  rw [example61_infChain_one R, Submodule.span_le]
  rintro _ (rfl | rfl | rfl) <;> rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.comp_apply]
  · rw [edgeCell_boundary (by decide) example61CellV0 example61CellV1 rfl rfl example61Cell01 rfl]
    ext <;> simp [example61ZeroPhi, single_cell_apply]
  · rw [edgeCell_boundary (by decide) example61CellV0 example61CellV3 rfl rfl example61Cell03 rfl]
    ext <;> simp [example61ZeroPhi, single_cell_apply]
  · rw [edgeCell_boundary (by decide) example61CellV1 example61CellV3 rfl rfl example61Cell13 rfl]
    ext <;> simp [example61ZeroPhi, single_cell_apply]

private theorem example61Zero_mem_cycles (R : Type*) [Ring R]
    (x : example61Hypergraph.upperComplex.OrderedChain R 0) :
    x ∈ example61Hypergraph.upperComplex.SubchainCycles (example61Hypergraph.infChain R) 0 := by
  rw [mem_subchainCycles_infChain_zero_iff, example61_upperChainSubmodule_zero_eq_top]
  exact Submodule.mem_top

/-- Explicit $R$-linear isomorphism $H_0(\mathcal{H}; R) \simeq_R R \times R$ sending $[z]$ to
$(z(\{0\}) + z(\{1\}) + z(\{3\}),\, z(\{2\}))$. -/
def example61EmbeddedHomologyZeroEquiv (R : Type*) [Ring R] :
    example61Hypergraph.EmbeddedHomology R 0 ≃ₗ[R] R × R :=
  LinearEquiv.ofLinearMap
    (Submodule.liftQ _ ((example61ZeroPhi R).comp _) (example61ZeroB0_le_ker R))
    ((Submodule.mkQ _).comp ((example61ZeroPsi R).codRestrict _
      fun p ↦ example61Zero_mem_cycles R (example61ZeroPsi R p)))
    (LinearMap.ext fun p ↦ by
      change example61ZeroPhi R (example61ZeroPsi R p) = p
      ext <;> simp [example61ZeroPhi, example61ZeroPsi, single_cell_apply])
    (LinearMap.ext fun q ↦ Quotient.inductionOn' q fun z ↦ by
      change Submodule.Quotient.mk ⟨example61ZeroPsi R (example61ZeroPhi R z.1),
        example61Zero_mem_cycles R _⟩ = Submodule.Quotient.mk z
      rw [Submodule.Quotient.eq]
      change example61ZeroPsi R (example61ZeroPhi R z.1) - z.1 ∈
        example61Hypergraph.upperComplex.SubchainBoundaries (example61Hypergraph.infChain R) 0
      let cells0 : Fin 4 → example61Hypergraph.upperComplex.OrderedCell 0 :=
        ![example61CellV0, example61CellV1, example61CellV2, example61CellV3]
      have hsurj0 : Function.Surjective cells0 := fun c ↦ by
        obtain ⟨i, hi⟩ := Finset.card_eq_one.mp c.2
        exact ⟨i, PreAbstractSimplicialComplex.OrderedCell.ext (by fin_cases i <;> exact hi.symm)⟩
      refine ⟨-(Finsupp.single example61Cell01 (z.1 example61CellV1) +
        Finsupp.single example61Cell03 (z.1 example61CellV3)), ?_, ?_⟩
      · rw [infChain_succ, example61_upperChainSubmodule_zero_eq_top, Submodule.comap_top,
          inf_top_eq]
        exact neg_mem (add_mem (single_mem_upperChainSubmodule (by simp) _)
          (single_mem_upperChainSubmodule (by simp) _))
      · have hz_sum := orderedChain_eq_sum cells0 ![{0}, {1}, {2}, {3}] (by decide)
          (fun i ↦ by fin_cases i <;> rfl) hsurj0 z.1
        rw [Fin.sum_univ_four] at hz_sum
        dsimp only [cells0, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hz_sum
        dsimp only [example61ZeroPsi, example61ZeroPhi, LinearMap.coe_mk, AddHom.coe_mk]
        rw [map_neg, map_add,
          edgeCell_boundary (by decide) example61CellV0 example61CellV1 rfl rfl example61Cell01 rfl,
          edgeCell_boundary (by decide) example61CellV0 example61CellV3 rfl rfl example61Cell03 rfl,
          Finsupp.single_add, Finsupp.single_add]
        conv_rhs => enter [2]; rw [hz_sum]
        abel)

@[simp] theorem example61EmbeddedHomologyZeroEquiv_mk (R : Type*) [Ring R]
    (z : example61Hypergraph.upperComplex.SubchainCycles (example61Hypergraph.infChain R) 0) :
    example61EmbeddedHomologyZeroEquiv R (Submodule.Quotient.mk z) =
      (z.1 example61CellV0 + z.1 example61CellV1 + z.1 example61CellV3, z.1 example61CellV2) := by
  rfl

theorem example61_embeddedHomology_zero_equiv (R : Type*) [Ring R] :
    Nonempty (example61Hypergraph.EmbeddedHomology R 0 ≃ₗ[R] R × R) :=
  ⟨example61EmbeddedHomologyZeroEquiv R⟩

private def example61CycleGen (R : Type*) [Ring R] :
    example61Hypergraph.upperComplex.OrderedChain R 1 :=
  Finsupp.single example61Cell01 1 - Finsupp.single example61Cell03 1 +
    Finsupp.single example61Cell13 1

private theorem example61CycleGen_mem_cycles (R : Type*) [Ring R] (r : R) :
    r • example61CycleGen R ∈
      example61Hypergraph.upperComplex.SubchainCycles (example61Hypergraph.infChain R) 1 := by
  refine mem_subchainCycles_infChain_succ_iff.mpr ⟨Submodule.smul_mem _ r
    (add_mem (sub_mem (single_mem_upperChainSubmodule (by simp) 1)
      (single_mem_upperChainSubmodule (by simp) 1))
      (single_mem_upperChainSubmodule (by simp) 1)), ?_⟩
  rw [map_smul]; convert smul_zero r; dsimp only [example61CycleGen]
  rw [map_add, map_sub,
    edgeCell_boundary (by decide) example61CellV0 example61CellV1 rfl rfl example61Cell01 rfl,
    edgeCell_boundary (by decide) example61CellV0 example61CellV3 rfl rfl example61Cell03 rfl,
    edgeCell_boundary (by decide) example61CellV1 example61CellV3 rfl rfl example61Cell13 rfl]
  abel

private def example61OneToR (R : Type*) [Ring R] :
    example61Hypergraph.upperComplex.SubchainCycles (example61Hypergraph.infChain R) 1 →ₗ[R] R where
  toFun z := z.1 example61Cell01
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def example61OneFromR (R : Type*) [Ring R] :
    R →ₗ[R] example61Hypergraph.upperComplex.SubchainCycles (example61Hypergraph.infChain R) 1 where
  toFun r := ⟨r • example61CycleGen R, example61CycleGen_mem_cycles R r⟩
  map_add' a b := Subtype.ext (add_smul a b _)
  map_smul' r a := Subtype.ext (mul_smul r a _)

private theorem example61One_right_inv (R : Type*) [Ring R] :
    (example61OneToR R).comp (example61OneFromR R) = LinearMap.id :=
  LinearMap.ext fun r ↦ by
    change (r • example61CycleGen R) example61Cell01 = r; dsimp only [example61CycleGen]
    rw [Finsupp.smul_apply, Finsupp.add_apply, Finsupp.sub_apply, Finsupp.single_eq_same,
      single_apply_of_val_ne example61Cell03 example61Cell01 (by decide),
      single_apply_of_val_ne example61Cell13 example61Cell01 (by decide)]; simp

private theorem example61One_left_inv (R : Type*) [Ring R] :
    (example61OneFromR R).comp (example61OneToR R) = LinearMap.id := by
  let cells1 : Fin 5 → example61Hypergraph.upperComplex.OrderedCell 1 :=
    ![example61Cell01, example61Cell02, example61Cell03, example61Cell12, example61Cell13]
  have hsurj1 : Function.Surjective cells1 := fun c ↦ by
    have hmem := mem_example61_upperComplex_iff.mp c.1.2; have hcard : c.1.1.card = 2 := c.2
    have hc : c.1.1 = {0, 1} ∨ c.1.1 = {0, 2} ∨ c.1.1 = {0, 3} ∨
        c.1.1 = {1, 2} ∨ c.1.1 = {1, 3} := by
      generalize c.1.1 = s at hmem hcard; revert s hmem hcard; decide
    rcases hc with h | h | h | h | h
    exacts [⟨0, PreAbstractSimplicialComplex.OrderedCell.ext h.symm⟩,
      ⟨1, PreAbstractSimplicialComplex.OrderedCell.ext h.symm⟩,
      ⟨2, PreAbstractSimplicialComplex.OrderedCell.ext h.symm⟩,
      ⟨3, PreAbstractSimplicialComplex.OrderedCell.ext h.symm⟩,
      ⟨4, PreAbstractSimplicialComplex.OrderedCell.ext h.symm⟩]
  refine LinearMap.ext fun z ↦ Subtype.ext ?_
  let u := z.1 - (z.1 example61Cell01) • example61CycleGen R
  obtain ⟨huD, hubdy⟩ := mem_subchainCycles_infChain_succ_iff.mp
    (sub_mem z.2 (example61CycleGen_mem_cycles R (z.1 example61Cell01)))
  change OrderedChain.boundary example61Hypergraph.upperComplex R 0 u = 0 at hubdy
  have hu01 : u example61Cell01 = 0 :=
    sub_eq_zero.mpr (congrArg (fun f ↦ f (z.1 example61Cell01)) (example61One_right_inv R)).symm
  have hu02 : u example61Cell02 = 0 := by
    by_contra hne; exact notMem_example61Hypergraph_v02
      ((mem_upperChainSubmodule_iff.mp huD) example61Cell02 (Finsupp.mem_support_iff.mpr hne))
  have hu12 : u example61Cell12 = 0 := by
    by_contra hne; exact notMem_example61Hypergraph_v12
      ((mem_upperChainSubmodule_iff.mp huD) example61Cell12 (Finsupp.mem_support_iff.mpr hne))
  have hu_sum := orderedChain_eq_sum cells1 ![{0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}]
    (by decide) (fun i ↦ by fin_cases i <;> rfl) hsurj1 u
  rw [Fin.sum_univ_five] at hu_sum
  simp only [cells1, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    hu01, hu02, hu12, Finsupp.single_zero, zero_add, add_zero] at hu_sum
  rw [hu_sum, map_add,
    edgeCell_boundary (by decide) example61CellV0 example61CellV3 rfl rfl example61Cell03 rfl,
    edgeCell_boundary (by decide) example61CellV1 example61CellV3 rfl rfl example61Cell13 rfl]
    at hubdy
  have hu03 : u example61Cell03 = 0 := by
    simpa [single_cell_apply] using congrArg (fun g ↦ g example61CellV0) hubdy
  have hu13 : u example61Cell13 = 0 := by
    simpa [single_cell_apply] using congrArg (fun g ↦ g example61CellV1) hubdy
  have hu0 : u = 0 := by rw [hu_sum, hu03, hu13]; simp
  exact (sub_eq_zero.mp hu0).symm

/-- Explicit $R$-linear isomorphism $H_1(\mathcal{H}; R) \simeq_R R$ evaluating a $1$-cycle at
$\{0, 1\}$. -/
def example61EmbeddedHomologyOneEquiv (R : Type*) [Ring R] :
    example61Hypergraph.EmbeddedHomology R 1 ≃ₗ[R] R :=
  (subchainHomologyEquivCyclesOfBoundariesEqBot R (C := example61Hypergraph.infChain R) (by
    rw [PreAbstractSimplicialComplex.subchainBoundaries_def, example61_infChain_two,
      Submodule.map_bot])).trans
    (LinearEquiv.ofLinearMap (example61OneToR R) (example61OneFromR R)
      (example61One_right_inv R) (example61One_left_inv R) : _ ≃ₗ[R] R)

@[simp] theorem example61EmbeddedHomologyOneEquiv_mk (R : Type*) [Ring R]
    (z : example61Hypergraph.upperComplex.SubchainCycles (example61Hypergraph.infChain R) 1) :
    example61EmbeddedHomologyOneEquiv R (Submodule.Quotient.mk z) = z.1 example61Cell01 := by
  rfl

/-- Over any ring $R$, $H_n(\mathcal{H}; R) = 0$ for every $n \ge 2$ on `example61Hypergraph`. -/
theorem example61_embeddedHomology_ge_two_subsingleton (R : Type*) [Ring R] {n : ℕ} (hn : 2 ≤ n) :
    Subsingleton (example61Hypergraph.EmbeddedHomology R n) := by
  refine Submodule.Quotient.subsingleton_iff.mpr (eq_top_iff.mpr fun z _ ↦ ?_)
  have hz : z.1 ∈ example61Hypergraph.infChain R n := z.2.1
  rw [example61_infChain_ge_two R hn, Submodule.mem_bot] at hz
  rw [Submodule.mem_comap, Submodule.coe_subtype, hz]; exact zero_mem _

theorem example61_embeddedHomology_two_subsingleton (R : Type*) [Ring R] :
    Subsingleton (example61Hypergraph.EmbeddedHomology R 2) :=
  example61_embeddedHomology_ge_two_subsingleton R le_rfl

/-! ### 4. Discrete Morse function $\overline{f}$ on $\Delta\mathcal{H}$ -/

private def example61UpperNat (σ : Finset (Fin 4)) : ℕ :=
  if σ = {0} ∨ σ = {0, 1} ∨ σ = {1, 2} ∨ σ = {1, 3} then 1
  else if σ = {0, 2} ∨ σ = {0, 3} ∨ σ = {0, 1, 2} then 2 else 0

/-- Discrete Morse function $\overline{f}$ on $\Delta\mathcal{H}$ (`\label{ex-6.8}`(v)). -/
@[expose] def example61UpperFun (σ : Finset (Fin 4)) : ℝ :=
  if σ = {0} ∨ σ = {0, 1} ∨ σ = {1, 2} ∨ σ = {1, 3} then 1
  else if σ = {0, 2} ∨ σ = {0, 3} ∨ σ = {0, 1, 2} then 2 else 0

theorem example61UpperFun_def (σ : Finset (Fin 4)) : example61UpperFun σ =
    if σ = {0} ∨ σ = {0, 1} ∨ σ = {1, 2} ∨ σ = {1, 3} then 1
    else if σ = {0, 2} ∨ σ = {0, 3} ∨ σ = {0, 1, 2} then 2 else 0 := rfl

private theorem example61UpperFun_eq_natCast (σ : Finset (Fin 4)) :
    example61UpperFun σ = (example61UpperNat σ : ℝ) := by
  dsimp only [example61UpperFun, example61UpperNat]; split_ifs <;> norm_num

/-- $\mathrm{grad}\,\overline{f} = \{(\{0\}, \{0, 1\}), (\{0, 2\}, \{0, 1, 2\})\}$. -/
theorem gradField_example61UpperFun :
    example61Hypergraph.upperComplex.gradField example61UpperFun =
      {({0}, {0, 1}), ({0, 2}, {0, 1, 2})} := by
  ext ⟨α, β⟩; simp only [PreAbstractSimplicialComplex.mem_gradField_iff,
    mem_example61_upperComplex_iff, example61UpperFun_eq_natCast, Nat.cast_le, Set.mem_insert_iff,
    Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨hα, hβ, hsub, hcard, hle⟩
    rcases hα with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      revert β hβ hsub hcard hle <;> decide
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide

/-- `example61UpperFun` is a discrete Morse function on `example61Hypergraph.upperComplex`. -/
theorem isDiscreteMorse_example61UpperFun :
    example61Hypergraph.upperComplex.IsDiscreteMorse example61UpperFun := by
  rw [PreAbstractSimplicialComplex.isDiscreteMorse_iff_subsingleton]; intro α hα
  refine ⟨fun β₁ hβ₁ β₂ hβ₂ ↦ ?_, fun γ₁ hγ₁ γ₂ hγ₂ ↦ ?_⟩
  · have hp₁ : (α, β₁) ∈ example61Hypergraph.upperComplex.gradField example61UpperFun :=
      ⟨hα, hβ₁.1, hβ₁.2⟩
    have hp₂ : (α, β₂) ∈ example61Hypergraph.upperComplex.gradField example61UpperFun :=
      ⟨hα, hβ₂.1, hβ₂.2⟩
    rw [gradField_example61UpperFun] at hp₁ hp₂; clear * - hp₁ hp₂; revert α β₁ β₂ hp₁ hp₂; decide
  · have hp₁ : (γ₁, α) ∈ example61Hypergraph.upperComplex.gradField example61UpperFun :=
      ⟨hγ₁.1, hα, hγ₁.2.1, hγ₁.2.2.1.symm, hγ₁.2.2.2⟩
    have hp₂ : (γ₂, α) ∈ example61Hypergraph.upperComplex.gradField example61UpperFun :=
      ⟨hγ₂.1, hα, hγ₂.2.1, hγ₂.2.2.1.symm, hγ₂.2.2.2⟩
    rw [gradField_example61UpperFun] at hp₁ hp₂; clear * - hp₁ hp₂; revert α γ₁ γ₂ hp₁ hp₂; decide

/-- $M(\overline{f}, \Delta\mathcal{H}) = \{\{1\}, \{2\}, \{3\}, \{0, 3\}, \{1, 2\}, \{1, 3\}\}$. -/
theorem criticalSimplices_example61UpperFun :
    example61Hypergraph.upperComplex.criticalSimplices example61UpperFun =
      {{1}, {2}, {3}, {0, 3}, {1, 2}, {1, 3}} := by
  ext α; rw [PreAbstractSimplicialComplex.mem_criticalSimplices_iff_forall_notMem_gradField]
  simp only [gradField_example61UpperFun, mem_example61_upperComplex_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff, Prod.mk.injEq, not_or, not_and]; revert α; decide

/-- View `c : K.OrderedCell n` as a cell of `(K : FinHypergraph V)`. -/
@[expose] def toUpperHypergraphCell {n : ℕ}
    (c : example61Hypergraph.upperComplex.OrderedCell n) :
    (example61Hypergraph.upperComplex : FinHypergraph (Fin 4)).OrderedCell n :=
  ⟨⟨c.1.1, c.1.2⟩, c.2⟩

/-- On $\Delta\mathcal{H}$, $R(\mathrm{grad}\,\overline{f})(\{0\}) = \{0, 1\}$. -/
theorem gradientLinearMap_example61UpperFun_v0 (R : Type*) [Ring R] :
    (example61Hypergraph.upperComplex : FinHypergraph (Fin 4)).gradientLinearMap R
      (example61Hypergraph.upperComplex.gradField example61UpperFun) 0
      (Finsupp.single (toUpperHypergraphCell example61CellV0) 1) =
      Finsupp.single (toUpperHypergraphCell example61Cell01) 1 := by
  rw [← gradField_toFinHypergraph]
  exact gradientLinearMap_single_v0
    (isDiscreteMorse_toFinHypergraph_iff.mpr isDiscreteMorse_example61UpperFun) R _ _ rfl rfl
    (by rw [gradField_toFinHypergraph, gradField_example61UpperFun]; left; rfl)

/-- On $\Delta\mathcal{H}$, $R(\mathrm{grad}\,\overline{f})(\{0, 2\}) = \{0, 1, 2\}$. -/
theorem gradientLinearMap_example61UpperFun_v02 (R : Type*) [Ring R] :
    (example61Hypergraph.upperComplex : FinHypergraph (Fin 4)).gradientLinearMap R
      (example61Hypergraph.upperComplex.gradField example61UpperFun) 1
      (Finsupp.single (toUpperHypergraphCell example61Cell02) 1) =
      Finsupp.single (toUpperHypergraphCell example61Cell012) 1 := by
  rw [← gradField_toFinHypergraph]
  exact gradientLinearMap_single_of_erase_one
    (isDiscreteMorse_toFinHypergraph_iff.mpr isDiscreteMorse_example61UpperFun) R _ _
    (by rw [gradField_toFinHypergraph, gradField_example61UpperFun]; right; rfl) ![0, 1, 2]
    (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all)
    (fun i ↦ by fin_cases i <;> decide) (by decide)

/-- On $\Delta\mathcal{H}$, $R(\mathrm{grad}\,\overline{f})(c) = 0$ for $c \ne \{0\}, \{0, 2\}$. -/
theorem gradientLinearMap_example61UpperFun_eq_zero_of_ne (R : Type*) [Ring R] {n : ℕ}
    (c : (example61Hypergraph.upperComplex : FinHypergraph (Fin 4)).OrderedCell n)
    (hc0 : c.1.1 ≠ {0}) (hc02 : c.1.1 ≠ {0, 2}) :
    (example61Hypergraph.upperComplex : FinHypergraph (Fin 4)).gradientLinearMap R
      (example61Hypergraph.upperComplex.gradField example61UpperFun) n
      (Finsupp.single c 1) = 0 := by
  refine gradientLinearMap_single_eq_zero_of_forall_notMem R (fun β hβ ↦ ?_) 1
  rw [gradField_example61UpperFun, Set.mem_insert_iff, Set.mem_singleton_iff,
    Prod.mk.injEq, Prod.mk.injEq] at hβ
  rcases hβ with ⟨h, -⟩ | ⟨h, -⟩ <;> [exact hc0 h; exact hc02 h]

/-! ### 5. Restriction $f = \overline{f}|_{\mathcal{H}}$ and critical-set difference -/

private def example61MidNat (σ : Finset (Fin 4)) : ℕ :=
  if σ = {0} ∨ σ = {0, 1} ∨ σ = {1, 3} then 1 else if σ = {0, 3} ∨ σ = {0, 1, 2} then 2 else 0

/-- Restriction $f$ of `example61UpperFun` to `example61Hypergraph` (`\label{ex-6.8}`(vi)). -/
@[expose] def example61Fun (σ : Finset (Fin 4)) : ℝ :=
  if σ = {0} ∨ σ = {0, 1} ∨ σ = {1, 3} then 1 else if σ = {0, 3} ∨ σ = {0, 1, 2} then 2 else 0

theorem example61Fun_def (σ : Finset (Fin 4)) : example61Fun σ =
    if σ = {0} ∨ σ = {0, 1} ∨ σ = {1, 3} then 1
    else if σ = {0, 3} ∨ σ = {0, 1, 2} then 2 else 0 := rfl

private theorem example61Fun_eq_natCast (σ : Finset (Fin 4)) :
    example61Fun σ = (example61MidNat σ : ℝ) := by
  dsimp only [example61Fun, example61MidNat]; split_ifs <;> norm_num

theorem example61Fun_eqOn_upperFun :
    ∀ σ ∈ example61Hypergraph, example61Fun σ = example61UpperFun σ := by
  intro σ hσ; rw [mem_example61Hypergraph_iff] at hσ
  rw [example61Fun_eq_natCast, example61UpperFun_eq_natCast]; congr 1
  dsimp only [example61MidNat, example61UpperNat]; revert σ hσ; decide

theorem isDiscreteMorse_example61Fun : example61Hypergraph.IsDiscreteMorse example61Fun :=
  isDiscreteMorse_of_upperComplex_eqOn isDiscreteMorse_example61UpperFun
    fun _ hσ ↦ example61Fun_eqOn_upperFun _ hσ

/-- $\mathrm{grad}\,f = \{(\{0\}, \{0, 1\})\}$ on `example61Hypergraph`. -/
theorem gradField_example61Fun :
    example61Hypergraph.gradField example61Fun = {({0}, {0, 1})} := by
  rw [gradField_congr fun _ hσ ↦ example61Fun_eqOn_upperFun _ hσ,
    ← gradField_inter_of_le example61Hypergraph.self_le_upperComplex, gradField_toFinHypergraph,
    gradField_example61UpperFun]
  ext ⟨α, β⟩; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_prod,
    SetLike.mem_coe, mem_example61Hypergraph_iff, Prod.mk.injEq]; revert α β; decide

theorem notMem_gradField_example61Fun_v02_v012 :
    (({0, 2} : Finset (Fin 4)), ({0, 1, 2} : Finset (Fin 4))) ∉
      example61Hypergraph.gradField example61Fun := by rw [gradField_example61Fun]; decide

/-- $M(f, \mathcal{H}) = \{\{1\}, \{2\}, \{3\}, \{0, 3\}, \{1, 3\}, \{0, 1, 2\}\}$. -/
theorem criticalSet_example61Fun :
    example61Hypergraph.criticalSet example61Fun =
      {{1}, {2}, {3}, {0, 3}, {1, 3}, {0, 1, 2}} := by
  ext α; rw [mem_criticalSet_iff_forall_notMem_gradField]
  simp only [gradField_example61Fun, mem_example61Hypergraph_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff, Prod.mk.injEq, not_and]; revert α; decide

/-- The $0$-hyperedge cell $\{0\}$ of `example61Hypergraph`. -/
@[expose] def example61HCellV0 : example61Hypergraph.OrderedCell 0 := ⟨⟨{0}, by simp⟩, by decide⟩
/-- The $1$-hyperedge cell $\{0, 1\}$ of `example61Hypergraph`. -/
@[expose] def example61HCell01 : example61Hypergraph.OrderedCell 1 := ⟨⟨{0, 1}, by simp⟩, by decide⟩

/-- On `example61Hypergraph`, $R(\mathrm{grad}\,f)(\{0\}) = \{0, 1\}$. -/
theorem gradientLinearMap_example61Fun_v0 (R : Type*) [Ring R] :
    example61Hypergraph.gradientLinearMap R (example61Hypergraph.gradField example61Fun) 0
      (Finsupp.single example61HCellV0 1) = Finsupp.single example61HCell01 1 :=
  gradientLinearMap_single_v0 isDiscreteMorse_example61Fun R _ _ rfl rfl
    (by rw [gradField_example61Fun]; rfl)

/-- On `example61Hypergraph`, $R(\mathrm{grad}\,f)(c) = 0$ for every cell $c$ with $c \ne \{0\}$. -/
theorem gradientLinearMap_example61Fun_eq_zero_of_ne (R : Type*) [Ring R] {n : ℕ}
    (c : example61Hypergraph.OrderedCell n) (hc : c.1.1 ≠ {0}) :
    example61Hypergraph.gradientLinearMap R (example61Hypergraph.gradField example61Fun) n
      (Finsupp.single c 1) = 0 := by
  refine gradientLinearMap_single_eq_zero_of_forall_notMem R (fun β hβ ↦ ?_) 1
  rw [gradField_example61Fun, Set.mem_singleton_iff, Prod.mk.injEq] at hβ; exact hc hβ.1

theorem gradientLinearMap_example61Fun_succ_eq_zero (R : Type*) [Ring R] (n : ℕ) :
    example61Hypergraph.gradientLinearMap R (example61Hypergraph.gradField example61Fun) (n + 1) =
      0 := by
  refine Finsupp.lhom_ext' fun c ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply, LinearMap.zero_apply]
  exact gradientLinearMap_example61Fun_eq_zero_of_ne R c fun h ↦ by
    have hc := c.2; rw [h, Finset.card_singleton] at hc; omega

theorem example61_criticalSet_diff_eq_singleton_v012 :
    example61Hypergraph.criticalSet example61Fun \
      (example61Hypergraph.upperComplex.criticalSimplices example61UpperFun ∩
        (example61Hypergraph : Set (Finset (Fin 4)))) = {{0, 1, 2}} := by
  ext σ; simp only [criticalSet_example61Fun, criticalSimplices_example61UpperFun, Set.mem_sdiff,
    Set.mem_inter_iff, SetLike.mem_coe, mem_example61Hypergraph_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff]; revert σ; decide

/-- Over `ℤ`, $\{0, 1, 2\} \in M(f, \mathcal{H}) \setminus (M(\overline{f}, \Delta\mathcal{H}) \cap
\mathcal{H})$ witnesses Case 3 of `mem_criticalSet_diff_upperComplex_iff` via $\tau = \{0, 2\}$. -/
theorem example61_v012_criticalSet_diff_case3 :
    ({0, 1, 2} : Finset (Fin 4)) ∈ example61Hypergraph.criticalSet example61Fun \
      (example61Hypergraph.upperComplex.criticalSimplices example61UpperFun ∩
        (example61Hypergraph : Set (Finset (Fin 4)))) ∧
    (example61Hypergraph.upperComplex : FinHypergraph (Fin 4)).GradientVanishesAt ℤ
      ((example61Hypergraph.upperComplex : FinHypergraph (Fin 4)).gradField example61UpperFun)
      {0, 1, 2} ∧
    ({0, 2} : Finset (Fin 4)) ∈ (example61Hypergraph.upperComplex : Set (Finset (Fin 4))) \
      (example61Hypergraph : Set (Finset (Fin 4))) ∧
    (example61Hypergraph.upperComplex : FinHypergraph (Fin 4)).MapsCellToPlusMinus ℤ
      ((example61Hypergraph.upperComplex : FinHypergraph (Fin 4)).gradField example61UpperFun)
      {0, 2} {0, 1, 2} := by
  let ΔH : FinHypergraph (Fin 4) := example61Hypergraph.upperComplex
  have hvan : ΔH.GradientVanishesAt ℤ (ΔH.gradField example61UpperFun) {0, 1, 2} :=
    fun _ cσ hcσ ↦ by
      rw [gradField_toFinHypergraph]
      exact gradientLinearMap_example61UpperFun_eq_zero_of_ne ℤ cσ
        (hcσ.trans_ne (by decide)) (hcσ.trans_ne (by decide))
  have h02 : ({0, 2} : Finset (Fin 4)) ∈
      (example61Hypergraph.upperComplex : Set _) \ (example61Hypergraph : Set _) :=
    ⟨mem_example61_upperComplex_iff.mpr (by simp), notMem_example61Hypergraph_v02⟩
  have hmaps : ΔH.MapsCellToPlusMinus ℤ (ΔH.gradField example61UpperFun) {0, 2} {0, 1, 2} :=
    ⟨1, toUpperHypergraphCell example61Cell02, toUpperHypergraphCell example61Cell012, rfl, rfl,
      Or.inl (by rw [gradField_toFinHypergraph]; exact gradientLinearMap_example61UpperFun_v02 ℤ)⟩
  refine ⟨(mem_criticalSet_diff_upperComplex_iff isDiscreteMorse_example61UpperFun
    (fun _ hρ ↦ example61Fun_eqOn_upperFun _ hρ) ℤ (σ := {0, 1, 2}) (by simp)).mpr
    (Or.inr (Or.inr ⟨hvan, ⟨{0, 2}, h02, hmaps⟩⟩)), hvan, h02, hmaps⟩

/-! ### 6. Restriction $\underline{f} = f|_{\delta\mathcal{H}}$ and discrete $0$-skeleton -/

private def example61LowerNat (σ : Finset (Fin 4)) : ℕ :=
  if σ = {0} ∨ σ = {0, 1} ∨ σ = {1, 3} then 1 else if σ = {0, 3} then 2 else 0

/-- Restriction $\underline{f}$ of `example61Fun` to `example61Hypergraph.lowerComplex`. -/
@[expose] def example61LowerFun (σ : Finset (Fin 4)) : ℝ :=
  if σ = {0} ∨ σ = {0, 1} ∨ σ = {1, 3} then 1 else if σ = {0, 3} then 2 else 0

theorem example61LowerFun_def (σ : Finset (Fin 4)) : example61LowerFun σ =
    if σ = {0} ∨ σ = {0, 1} ∨ σ = {1, 3} then 1 else if σ = {0, 3} then 2 else 0 := rfl

private theorem example61LowerFun_eq_natCast (σ : Finset (Fin 4)) :
    example61LowerFun σ = (example61LowerNat σ : ℝ) := by
  dsimp only [example61LowerFun, example61LowerNat]; split_ifs <;> norm_num

theorem example61LowerFun_eqOn_fun :
    ∀ σ ∈ example61Hypergraph.lowerComplex, example61LowerFun σ = example61Fun σ := by
  intro σ hσ; rw [mem_example61_lowerComplex_iff] at hσ
  rw [example61LowerFun_eq_natCast, example61Fun_eq_natCast]; congr 1
  dsimp only [example61LowerNat, example61MidNat]; revert σ hσ; decide

theorem isDiscreteMorse_example61LowerFun :
    example61Hypergraph.lowerComplex.IsDiscreteMorse example61LowerFun :=
  isDiscreteMorse_example61Fun.lowerComplex_eqOn fun _ hσ ↦ example61LowerFun_eqOn_fun _ hσ

/-- $\mathrm{grad}\,\underline{f} = \{(\{0\}, \{0, 1\})\}$ on `example61Hypergraph.lowerComplex`. -/
theorem gradField_example61LowerFun :
    example61Hypergraph.lowerComplex.gradField example61LowerFun = {({0}, {0, 1})} := by
  rw [← gradField_toFinHypergraph, gradField_congr fun _ hσ ↦ example61LowerFun_eqOn_fun _ hσ,
    ← gradField_inter_of_le example61Hypergraph.lowerComplex_le_self, gradField_example61Fun]
  ext ⟨α, β⟩; simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_prod, SetLike.mem_coe,
    mem_ofPreComplex, mem_example61_lowerComplex_iff, Prod.mk.injEq]; revert α β; decide

/-- $M(\underline{f}, \delta\mathcal{H}) = \{\{1\}, \{2\}, \{3\}, \{0, 3\}, \{1, 3\}\}$. -/
theorem criticalSimplices_example61LowerFun :
    example61Hypergraph.lowerComplex.criticalSimplices example61LowerFun =
      {{1}, {2}, {3}, {0, 3}, {1, 3}} := by
  ext α; rw [PreAbstractSimplicialComplex.mem_criticalSimplices_iff_forall_notMem_gradField]
  simp only [gradField_example61LowerFun, mem_example61_lowerComplex_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff, Prod.mk.injEq, not_and]; revert α; decide

theorem criticalSimplices_and_gradField_example61LowerFun_ne :
    example61Hypergraph.lowerComplex.criticalSimplices example61LowerFun ≠
      {{0}, {1}, {2}, {3}} ∧
    example61Hypergraph.lowerComplex.gradField example61LowerFun ≠ ∅ := by
  rw [criticalSimplices_example61LowerFun, gradField_example61LowerFun]
  refine ⟨fun h ↦ ?_, Set.singleton_ne_empty _⟩
  have hmem : ({0} : Finset (Fin 4)) ∈ ({{1}, {2}, {3}, {0, 3}, {1, 3}} : Set _) := by rw [h]; simp
  revert hmem; decide

/-- The $0$-cell $\{0\}$ of `(example61Hypergraph.lowerComplex : FinHypergraph (Fin 4))`. -/
@[expose] def example61LowCellV0 :
    (example61Hypergraph.lowerComplex : FinHypergraph (Fin 4)).OrderedCell 0 :=
  ⟨⟨{0}, mem_example61_lowerComplex_iff.mpr (by simp)⟩, by decide⟩
/-- The $1$-cell $\{0, 1\}$ of `(example61Hypergraph.lowerComplex : FinHypergraph (Fin 4))`. -/
@[expose] def example61LowCell01 :
    (example61Hypergraph.lowerComplex : FinHypergraph (Fin 4)).OrderedCell 1 :=
  ⟨⟨{0, 1}, mem_example61_lowerComplex_iff.mpr (by simp)⟩, by decide⟩

theorem gradientLinearMap_example61LowerFun_v0 (R : Type*) [Ring R] :
    (example61Hypergraph.lowerComplex : FinHypergraph (Fin 4)).gradientLinearMap R
      (example61Hypergraph.lowerComplex.gradField example61LowerFun) 0
      (Finsupp.single example61LowCellV0 1) = Finsupp.single example61LowCell01 1 := by
  rw [← gradField_toFinHypergraph]
  exact gradientLinearMap_single_v0
    (isDiscreteMorse_toFinHypergraph_iff.mpr isDiscreteMorse_example61LowerFun) R _ _ rfl rfl
    (by rw [gradField_toFinHypergraph, gradField_example61LowerFun]; rfl)

theorem gradientLinearMap_example61LowerFun_eq_zero_of_ne (R : Type*) [Ring R] {n : ℕ}
    (c : (example61Hypergraph.lowerComplex : FinHypergraph (Fin 4)).OrderedCell n)
    (hc : c.1.1 ≠ {0}) :
    (example61Hypergraph.lowerComplex : FinHypergraph (Fin 4)).gradientLinearMap R
      (example61Hypergraph.lowerComplex.gradField example61LowerFun) n
      (Finsupp.single c 1) = 0 := by
  refine gradientLinearMap_single_eq_zero_of_forall_notMem R (fun β hβ ↦ ?_) 1
  rw [gradField_example61LowerFun, Set.mem_singleton_iff, Prod.mk.injEq] at hβ; exact hc hβ.1

/-- The discrete $0$-skeleton precomplex $\{\{0\}, \{1\}, \{2\}, \{3\}\}$ on `Fin 4`. -/
@[expose] def example61VertexComplex : PreAbstractSimplicialComplex (Fin 4) where
  faces := {{0}, {1}, {2}, {3}}
  isRelLowerSet_faces := by
    rintro σ (rfl | rfl | rfl | rfl) <;>
      exact ⟨by decide, fun τ hsub hne ↦ by revert τ hsub hne; decide⟩

@[simp] theorem mem_example61VertexComplex_iff {σ : Finset (Fin 4)} :
    σ ∈ example61VertexComplex ↔ σ = {0} ∨ σ = {1} ∨ σ = {2} ∨ σ = {3} := Iff.rfl

/-- On the discrete $0$-skeleton `example61VertexComplex`, restricting `example61Fun` yields
critical simplices $\{\{0\}, \{1\}, \{2\}, \{3\}\}$, empty gradient field, and zero linear map. -/
theorem example61VertexComplex_morse_summary (R : Type*) [Ring R] :
    example61VertexComplex < example61Hypergraph.lowerComplex ∧
    example61VertexComplex.IsDiscreteMorse example61Fun ∧
    example61VertexComplex.criticalSimplices example61Fun = {{0}, {1}, {2}, {3}} ∧
    example61VertexComplex.gradField example61Fun = ∅ ∧
    ∀ n : ℕ, (example61VertexComplex : FinHypergraph (Fin 4)).gradientLinearMap R
      (example61VertexComplex.gradField example61Fun) n = 0 := by
  have hle : example61VertexComplex ≤ example61Hypergraph.lowerComplex := by
    rintro σ (rfl | rfl | rfl | rfl) <;> exact mem_example61_lowerComplex_iff.mpr (by simp)
  have hgrad : example61VertexComplex.gradField example61Fun = ∅ := by
    ext ⟨α, β⟩; simp only [PreAbstractSimplicialComplex.mem_gradField_iff,
      mem_example61VertexComplex_iff, Set.mem_empty_iff_false, iff_false]
    rintro ⟨hα, hβ, -, hcard, -⟩; revert α β hα hβ hcard; decide
  refine ⟨lt_of_le_of_ne hle fun h ↦ by
      have h01 : ({0, 1} : Finset (Fin 4)) ∈ example61VertexComplex := by
        rw [h]; exact mem_example61_lowerComplex_iff.mpr (by simp)
      rw [mem_example61VertexComplex_iff] at h01; revert h01; decide,
    (isDiscreteMorse_example61Fun.lowerComplex).mono hle, ?_, hgrad, fun n ↦ ?_⟩
  · ext α; rw [PreAbstractSimplicialComplex.mem_criticalSimplices_iff_forall_notMem_gradField,
      hgrad]
    simp only [mem_example61VertexComplex_iff, Set.mem_empty_iff_false, not_false_eq_true,
      implies_true, and_true, Set.mem_insert_iff, Set.mem_singleton_iff]
  · rw [hgrad]; refine Finsupp.lhom_ext' fun c ↦ LinearMap.ext_ring ?_
    simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply, LinearMap.zero_apply]
    exact gradientLinearMap_single_eq_zero_of_forall_notMem R (fun _ h ↦ h) 1

end FinHypergraph
end Papers.arxiv_2108_02384
