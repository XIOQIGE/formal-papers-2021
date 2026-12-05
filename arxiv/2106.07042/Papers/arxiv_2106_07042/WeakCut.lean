module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kauê Cardoso, Renata Del-Vecchio, Lucas
   Portugal, Vilmar Trevisan, "Adjacency energy of hypergraphs", arXiv:2106.07042v1,
   https://arxiv.org/abs/2106.07042, DOI: https://doi.org/10.1016/j.laa.2022.04.018. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_07042.Division

/-!
# Partitioned Matrix Energy Equality, Weak Cuts, and Vertex-Split Strict Decrease

Formalizes Section 6 Part 2 ("Edge division": weak cuts, hypertrees, and degree-one vertex splits)
of Cardoso, Del-Vecchio, Portugal, and Trevisan, *Adjacency energy of hypergraphs*
(`arXiv:2106.07042v1`), under standard Lean axioms:
1. The Day–So nuclear-norm and symmetric eigenvalue-sum equality characterizations for partitioned
   matrices, together with the zero-diagonal row/column vanishing characterization for positive
   semidefinite matrices.
2. Weak cuts on `MultiHypergraph` (`MultiHypergraph.IsWeakCut`) and finite `Hypergraph`
   (`Hypergraph.IsWeakCut`), proving energy monotonicity `E(H ◁ F) ≤ E(H)` and verifying the
   benchmark weak cut on `Hypergraph.figEx3Hypergraph`.
3. Strict energy decrease `E(H ◁ (e, e \ {v}, {v})) < E(H)` under weak-cut vertex splits, with
   corollaries for hypertrees and degree-one vertices (including `2 ≤ e.ncard` to match Section 2's
   hyperedge cardinality convention `|e| ≥ 2`).

## Main declarations

- **Day–So partitioned matrix theorem & PSD zero-diagonal lemma (`Matrix`)**:
  `Matrix.nuclearNorm_add_eq_nuclearNorm_fromBlocks_iff`,
  `Matrix.IsSymm.sum_abs_eigenvalues_fromBlocks_le`,
  `Matrix.IsSymm.sum_abs_eigenvalues_add_eq_fromBlocks_iff`,
  `Matrix.PosSemidef.diag_eq_zero_iff`.
- **Weak cuts & energy monotonicity (`MultiHypergraph` & `Hypergraph`)**:
  `MultiHypergraph.IsWeakCut`, `MultiHypergraph.isWeakCut_iff`,
  `MultiHypergraph.IsWeakCut.divideEdges_energy_le`,
  `Hypergraph.IsWeakCut`, `Hypergraph.isWeakCut_iff`,
  `Hypergraph.IsWeakCut.divideEdges_energy_le`,
  `Hypergraph.isWeakCut_figEx3Hypergraph`.
- **Strict energy decrease under vertex splits, hypertrees & degree-one vertices (`Hypergraph`)**:
  `Hypergraph.IsWeakCut.divideEdge_singleton_energy_lt`,
  `Hypergraph.IsHypertree.isWeakCut_singleton_split`,
  `Hypergraph.IsHypertree.divideEdge_singleton_energy_lt`,
  `Hypergraph.isWeakCut_singleton_split_of_degree_eq_one`,
  `Hypergraph.divideEdge_singleton_energy_lt_of_degree_eq_one`.

## Source correspondence

`Energia_hipergrafos.tex`, `\label{division}` (ll. 614–684) and
`\label{fig:ex3}` (ll. 504–549):
- Weak-cut definition (ll. 614–615) & `\label{fig:ex3}` benchmark: `MultiHypergraph.IsWeakCut`,
  `Hypergraph.IsWeakCut`, `Hypergraph.isWeakCut_figEx3Hypergraph`.
- `\label{TeoX}` (ll. 619–624, with inequality also in
  `Matrix.nuclearNorm_add_le_nuclearNorm_fromBlocks`):
  `Matrix.IsSymm.sum_abs_eigenvalues_fromBlocks_le`,
  `Matrix.IsSymm.sum_abs_eigenvalues_add_eq_fromBlocks_iff`,
  `Matrix.nuclearNorm_add_eq_nuclearNorm_fromBlocks_iff`.
- Weak-cut energy monotonicity (ll. 628–639):
  `MultiHypergraph.IsWeakCut.divideEdges_energy_le`,
  `Hypergraph.IsWeakCut.divideEdges_energy_le`.
- `\label{LemSemiDef}` (ll. 641–644): `Matrix.PosSemidef.diag_eq_zero_iff`.
- Weak-cut vertex-split strict decrease (ll. 646–660):
  `Hypergraph.IsWeakCut.divideEdge_singleton_energy_lt`.
- Hypertree definition, linearity, weak cuts & vertex-split corollary (ll. 662–676):
  `Hypergraph.IsHypertree` and `Hypergraph.IsHypertree.isLinear` (in
  `PaperLib.Combinatorics.Hypergraph.Wiener`),
  `Hypergraph.IsHypertree.isWeakCut_singleton_split`,
  `Hypergraph.IsHypertree.divideEdge_singleton_energy_lt`.
- Degree-one vertex weak cuts & vertex-split corollary (ll. 678–684):
  `Hypergraph.isWeakCut_singleton_split_of_degree_eq_one`,
  `Hypergraph.divideEdge_singleton_energy_lt_of_degree_eq_one`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2106_07042

open scoped _root_.Hypergraph Finset Polynomial _root_.Matrix

/-! ### 1. Day–So Partitioned Matrix Theorem & PSD Zero-Diagonal Lemma -/

namespace Matrix

open _root_.Matrix

private lemma trace_fromBlocks_eq {m₁ m₂ : Type*} [Fintype m₁] [Fintype m₂]
    (A : Matrix m₁ m₁ ℝ) (B : Matrix m₁ m₂ ℝ) (C : Matrix m₂ m₁ ℝ) (D : Matrix m₂ m₂ ℝ) :
    (Matrix.fromBlocks A B C D).trace = A.trace + D.trace := by
  simp [Matrix.trace, Fintype.sum_sum_type]

section DaySo

variable {m₁ m₂ : Type*} [Fintype m₁] [DecidableEq m₁] [Fintype m₂] [DecidableEq m₂]

/-- **Day–So partitioned matrix nuclear-norm equality characterization**:
`nuclearNorm M + nuclearNorm B = nuclearNorm (fromBlocks M X Y B)` holds if and only if there exist
real orthogonal matrices `U ∈ unitaryGroup m₁ ℝ` and `V ∈ unitaryGroup m₂ ℝ` such that
`fromBlocks (U * M) (U * X) (V * Y) (V * B)` is positive semidefinite. -/
theorem nuclearNorm_add_eq_nuclearNorm_fromBlocks_iff
    (M : Matrix m₁ m₁ ℝ) (X : Matrix m₁ m₂ ℝ) (Y : Matrix m₂ m₁ ℝ) (B : Matrix m₂ m₂ ℝ) :
    nuclearNorm M + nuclearNorm B = nuclearNorm (Matrix.fromBlocks M X Y B) ↔
      ∃ U ∈ unitaryGroup m₁ ℝ, ∃ V ∈ unitaryGroup m₂ ℝ,
        (Matrix.fromBlocks (U * M) (U * X) (V * Y) (V * B)).PosSemidef := by
  let C := Matrix.fromBlocks M X Y B
  constructor
  · intro heq
    obtain ⟨U, hU_orth, hU_max⟩ := exists_orthogonal_mem_traceMaximizerSet M
    obtain ⟨V, hV_orth, hV_max⟩ := exists_orthogonal_mem_traceMaximizerSet B
    have hU_mem : U ∈ unitaryGroup m₁ ℝ := mem_unitaryGroup_iff'.mpr (by
      simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using hU_orth)
    have hV_mem : V ∈ unitaryGroup m₂ ℝ := mem_unitaryGroup_iff'.mpr (by
      simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using hV_orth)
    let W : Matrix (m₁ ⊕ m₂) (m₁ ⊕ m₂) ℝ := Matrix.fromBlocks U 0 0 V
    have hW_orth : Wᵀ * W = 1 := by
      simp [W, fromBlocks_transpose, fromBlocks_multiply, hU_orth, hV_orth, fromBlocks_one]
    have hWC : W * C = Matrix.fromBlocks (U * M) (U * X) (V * Y) (V * B) := by
      simp [W, C, fromBlocks_multiply]
    refine ⟨U, hU_mem, V, hV_mem, (trace_eq_nuclearNorm_iff _).mp ?_⟩
    rw [← hWC, nuclearNorm_mul_left_of_transpose_mul_self hW_orth C, ← heq, hWC,
      trace_fromBlocks_eq, trace_mul_comm U M, trace_mul_comm V B,
      (mem_traceMaximizerSet_iff.mp hU_max).2, (mem_traceMaximizerSet_iff.mp hV_max).2]
  · rintro ⟨U, hU_mem, V, hV_mem, hP⟩
    have hU_orth : Uᵀ * U = 1 := by
      simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
        mem_unitaryGroup_iff'.mp hU_mem
    have hV_orth : Vᵀ * V = 1 := by
      simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
        mem_unitaryGroup_iff'.mp hV_mem
    let W : Matrix (m₁ ⊕ m₂) (m₁ ⊕ m₂) ℝ := Matrix.fromBlocks U 0 0 V
    have hW_orth : Wᵀ * W = 1 := by
      simp [W, fromBlocks_transpose, fromBlocks_multiply, hU_orth, hV_orth, fromBlocks_one]
    have hWC : W * C = Matrix.fromBlocks (U * M) (U * X) (V * Y) (V * B) := by
      simp [W, C, fromBlocks_multiply]
    have hsub₁ : (Matrix.fromBlocks (U * M) (U * X) (V * Y) (V * B)).submatrix
        Sum.inl Sum.inl = U * M := by ext; rfl
    have hsub₂ : (Matrix.fromBlocks (U * M) (U * X) (V * Y) (V * B)).submatrix
        Sum.inr Sum.inr = V * B := by ext; rfl
    have hUM_psd : (U * M).PosSemidef := hsub₁ ▸ hP.submatrix Sum.inl
    have hVB_psd : (V * B).PosSemidef := hsub₂ ▸ hP.submatrix Sum.inr
    calc nuclearNorm M + nuclearNorm B
        = nuclearNorm (U * M) + nuclearNorm (V * B) := by
          rw [nuclearNorm_mul_left_of_transpose_mul_self hU_orth M,
            nuclearNorm_mul_left_of_transpose_mul_self hV_orth B]
      _ = (U * M).trace + (V * B).trace := by
          rw [nuclearNorm_of_posSemidef hUM_psd, nuclearNorm_of_posSemidef hVB_psd]
      _ = (Matrix.fromBlocks (U * M) (U * X) (V * Y) (V * B)).trace :=
          (trace_fromBlocks_eq _ _ _ _).symm
      _ = nuclearNorm (Matrix.fromBlocks (U * M) (U * X) (V * Y) (V * B)) :=
          (nuclearNorm_of_posSemidef hP).symm
      _ = nuclearNorm C := by rw [← hWC, nuclearNorm_mul_left_of_transpose_mul_self hW_orth C]

/-- Symmetric eigenvalue-sum form of the Day–So partitioned matrix inequality. -/
theorem IsSymm.sum_abs_eigenvalues_fromBlocks_le {M : Matrix m₁ m₁ ℝ} {X : Matrix m₁ m₂ ℝ}
    {Y : Matrix m₂ m₁ ℝ} {B : Matrix m₂ m₂ ℝ} (hM : M.IsSymm) (hB : B.IsSymm)
    (hC : (Matrix.fromBlocks M X Y B).IsSymm) :
    (∑ i : m₁, |(isHermitian_iff_isSymm.mpr hM).eigenvalues i|) +
        (∑ j : m₂, |(isHermitian_iff_isSymm.mpr hB).eigenvalues j|) ≤
      ∑ k : m₁ ⊕ m₂, |(isHermitian_iff_isSymm.mpr hC).eigenvalues k| := by
  rw [← hM.nuclearNorm_eq_sum_abs_eigenvalues, ← hB.nuclearNorm_eq_sum_abs_eigenvalues,
    ← hC.nuclearNorm_eq_sum_abs_eigenvalues]
  exact nuclearNorm_add_le_nuclearNorm_fromBlocks M X Y B

/-- Symmetric eigenvalue-sum equality characterization in Day–So's partitioned matrix theorem. -/
theorem IsSymm.sum_abs_eigenvalues_add_eq_fromBlocks_iff {M : Matrix m₁ m₁ ℝ} {X : Matrix m₁ m₂ ℝ}
    {Y : Matrix m₂ m₁ ℝ} {B : Matrix m₂ m₂ ℝ} (hM : M.IsSymm) (hB : B.IsSymm)
    (hC : (Matrix.fromBlocks M X Y B).IsSymm) :
    (∑ i : m₁, |(isHermitian_iff_isSymm.mpr hM).eigenvalues i|) +
          (∑ j : m₂, |(isHermitian_iff_isSymm.mpr hB).eigenvalues j|) =
        ∑ k : m₁ ⊕ m₂, |(isHermitian_iff_isSymm.mpr hC).eigenvalues k| ↔
      ∃ U ∈ unitaryGroup m₁ ℝ, ∃ V ∈ unitaryGroup m₂ ℝ,
        (Matrix.fromBlocks (U * M) (U * X) (V * Y) (V * B)).PosSemidef := by
  rw [← hM.nuclearNorm_eq_sum_abs_eigenvalues, ← hB.nuclearNorm_eq_sum_abs_eigenvalues,
    ← hC.nuclearNorm_eq_sum_abs_eigenvalues]
  exact nuclearNorm_add_eq_nuclearNorm_fromBlocks_iff M X Y B

end DaySo

section PsdZeroDiag

/-- **Zero-diagonal characterization for positive semidefinite matrices**: for any real positive
semidefinite matrix `P : Matrix n n ℝ`, `P i i = 0` if and only if the entire `i`-th row and `i`-th
column of `P` vanish. -/
theorem PosSemidef.diag_eq_zero_iff {n : Type*} {P : Matrix n n ℝ} (hP : P.PosSemidef) (i : n) :
    P i i = 0 ↔ (∀ j, P i j = 0) ∧ (∀ j, P j i = 0) := by
  refine ⟨fun hii ↦ ?_, fun h ↦ h.1 i⟩
  have hcol_j : ∀ j, P j i = 0 := fun j ↦ by
    let Q : Matrix (Fin 2) (Fin 2) ℝ := P.submatrix ![i, j] ![i, j]
    have hQ : Q.PosSemidef := hP.submatrix ![i, j]
    have hdot : star (Pi.single (0 : Fin 2) (1 : ℝ)) ⬝ᵥ (Q *ᵥ Pi.single 0 1) = 0 := by
      rw [star_trivial, single_dotProduct, one_mul, mulVec_single_one]
      exact hii
    have hmv := congrFun (hQ.dotProduct_mulVec_zero_iff.mp hdot) 1
    rwa [mulVec_single_one, Pi.zero_apply] at hmv
  have hsym : P.IsSymm := isHermitian_iff_isSymm.mp hP.isHermitian
  exact ⟨fun j ↦ (hsym.apply i j).symm.trans (hcol_j j), hcol_j⟩

end PsdZeroDiag

end Matrix

/-! ### 2. Weak Cuts, Monotonicity, Vertex Splits, Hypertrees & Degree-1 Vertices -/

section WeakCuts

namespace MultiHypergraph

open _root_.MultiHypergraph

variable {V E : Type*}

/-- `(F, p₁, p₂)` is a *weak cut* of `M` if `M` is connected, `IsEdgeDivision M F p₁ p₂`,
`divideEdges M F p₁ p₂` is disconnected, and dividing any proper subset `P ⊊ F` leaves a connected
multi-hypergraph under every valid edge division on `P`. -/
def IsWeakCut (M : MultiHypergraph V E) (F : Finset E) (p₁ p₂ : E → Finset V) : Prop :=
  M.IsConnected ∧ IsEdgeDivision M F p₁ p₂ ∧ ¬ (divideEdges M F p₁ p₂).IsConnected ∧
    ∀ P ⊆ F, P ≠ F → ∀ q₁ q₂ : E → Finset V,
      IsEdgeDivision M P q₁ q₂ → (divideEdges M P q₁ q₂).IsConnected
lemma isWeakCut_def (M : MultiHypergraph V E) (F : Finset E) (p₁ p₂ : E → Finset V) :
    IsWeakCut M F p₁ p₂ ↔ M.IsConnected ∧ IsEdgeDivision M F p₁ p₂ ∧
      ¬ (divideEdges M F p₁ p₂).IsConnected ∧ ∀ P ⊆ F, P ≠ F → ∀ q₁ q₂ : E → Finset V,
        IsEdgeDivision M P q₁ q₂ → (divideEdges M P q₁ q₂).IsConnected := Iff.rfl
@[grind =] theorem isWeakCut_iff {M : MultiHypergraph V E} {F : Finset E}
    {p₁ p₂ : E → Finset V} :
    IsWeakCut M F p₁ p₂ ↔ M.IsConnected ∧ IsEdgeDivision M F p₁ p₂ ∧
      ¬ (divideEdges M F p₁ p₂).IsConnected ∧ ∀ P ⊆ F, P ≠ F → ∀ q₁ q₂ : E → Finset V,
        IsEdgeDivision M P q₁ q₂ → (divideEdges M P q₁ q₂).IsConnected := Iff.rfl

private lemma isEdgeDivision_mono {M : MultiHypergraph V E} {P F : Finset E}
    {p₁ p₂ : E → Finset V} (hPF : P ⊆ F) (hdiv : IsEdgeDivision M F p₁ p₂) :
    IsEdgeDivision M P p₁ p₂ := ⟨hPF.trans hdiv.1, fun e he ↦ hdiv.2 e (hPF he)⟩

private lemma adj_divideEdges_erase_of_same_side {M : MultiHypergraph V E} {F : Finset E}
    {p₁ p₂ : E → Finset V} (hdiv : IsEdgeDivision M F p₁ p₂) (S : Finset V)
    (hclosed : ∀ ⦃u v⦄, (divideEdges M F p₁ p₂).Adj u v → u ∈ S → v ∈ S)
    {e₀ : E} (he₀ : e₀ ∈ F)
    (hsame : ((p₁ e₀ : Set V) ⊆ (S : Set V) ∧ (p₂ e₀ : Set V) ⊆ (S : Set V)) ∨
      (Disjoint (p₁ e₀) S ∧ Disjoint (p₂ e₀) S))
    {u v : V} (huS : u ∈ S)
    (huv : (divideEdges M (@Finset.erase E (Classical.decEq E) F e₀) p₁ p₂).Adj u v) :
    v ∈ S := by
  classical
  rw [Subsingleton.elim (Classical.decEq E) inferInstance] at huv
  obtain ⟨x, hxE, hu, hv⟩ := huv
  rcases x with e | e
  · by_cases hee₀ : e = e₀
    · subst hee₀
      rw [divideEdges_inc_inl_of_notMem (Finset.notMem_erase e F)] at hu hv
      have hu_coe : u ∈ (M.inc e : Set V) := Finset.mem_coe.mpr hu
      have hv_coe : v ∈ (M.inc e : Set V) := Finset.mem_coe.mpr hv
      rw [← (hdiv.2 e he₀).2.2.2] at hu_coe hv_coe
      rcases hsame with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Finset.mem_coe.mp (hv_coe.elim (fun h ↦ h1 h) (fun h ↦ h2 h))
      · exact False.elim (hu_coe.elim (fun h ↦ Finset.disjoint_left.mp h1 (Finset.mem_coe.mp h) huS)
          (fun h ↦ Finset.disjoint_left.mp h2 (Finset.mem_coe.mp h) huS))
    · have hex : Sum.inl e ∈ (divideEdges M F p₁ p₂).edges :=
        mem_divideEdges_edges_inl_iff.mpr (mem_divideEdges_edges_inl_iff.mp hxE)
      have hinc : (divideEdges M (F.erase e₀) p₁ p₂).inc (Sum.inl e) =
          (divideEdges M F p₁ p₂).inc (Sum.inl e) := by
        by_cases heF : e ∈ F
        · rw [divideEdges_inc_inl_of_mem (hdiv.1 heF) (Finset.mem_erase.mpr ⟨hee₀, heF⟩),
            divideEdges_inc_inl_of_mem (hdiv.1 heF) heF]
        · rw [divideEdges_inc_inl_of_notMem (fun h ↦ heF (Finset.erase_subset e₀ F h)),
            divideEdges_inc_inl_of_notMem heF]
      exact hclosed ⟨Sum.inl e, hex, hinc ▸ hu, hinc ▸ hv⟩ huS
  · obtain ⟨heM, heEr⟩ := mem_divideEdges_edges_inr_iff.mp hxE
    obtain ⟨hne, heF⟩ := Finset.mem_erase.mp heEr
    rw [divideEdges_inc_inr_of_mem heM (Finset.mem_erase.mpr ⟨hne, heF⟩)] at hu hv
    have hinc := divideEdges_inc_inr_of_mem (M := M) (F := F) (p₁ := p₁) (p₂ := p₂) heM heF
    exact hclosed ⟨Sum.inr e, mem_divideEdges_edges_inr_iff.mpr ⟨heM, heF⟩,
      hinc ▸ hu, hinc ▸ hv⟩ huS

/-- Weak-cut energy monotonicity: for any weak cut `(F, p₁, p₂)` of `M`,
`energy (divideEdges M F p₁ p₂) ≤ energy M`. -/
theorem IsWeakCut.divideEdges_energy_le {M : MultiHypergraph V E} {F : Finset E}
    {p₁ p₂ : E → Finset V} (hw : IsWeakCut M F p₁ p₂) :
    energy (divideEdges M F p₁ p₂) ≤ energy M := by
  classical
  let M' := divideEdges M F p₁ p₂
  obtain ⟨⟨u₀, hu₀⟩, _⟩ := hw.1
  have hu₀' : u₀ ∈ M'.verts := hu₀
  have hnot : ¬ ∀ ⦃u⦄, u ∈ M'.verts → ∀ ⦃v⦄, v ∈ M'.verts → M'.VertReachable u v :=
    fun h ↦ hw.2.2.1 ⟨⟨u₀, hu₀'⟩, h⟩
  push Not at hnot
  obtain ⟨a, haV, b, hbV, hab⟩ := hnot
  let S := M'.componentOf a
  have haS : a ∈ S := M'.mem_componentOf_self haV
  have hbS : b ∉ S := fun hb ↦ hab (mem_componentOf_iff.mp hb)
  have hclosed : ∀ ⦃u v⦄, M'.Adj u v → u ∈ S → v ∈ S := fun u v huv huS ↦
    mem_componentOf_iff.mpr ((mem_componentOf_iff.mp huS).trans (VertReachable.of_adj huv))
  have hpart : ∀ e ∈ F, ((p₁ e : Set V) ⊆ (S : Set V) ∧ Disjoint (p₂ e) S) ∨
      (Disjoint (p₁ e) S ∧ (p₂ e : Set V) ⊆ (S : Set V)) := by
    intro e heF
    obtain ⟨⟨v₁, hv₁⟩, ⟨v₂, hv₂⟩, -, -⟩ := hw.2.1.2 e heF
    have hinc1 : M'.inc (Sum.inl e) = p₁ e := hw.2.1.divideEdges_inc_inl_of_mem heF
    have hinc2 : M'.inc (Sum.inr e) = p₂ e := hw.2.1.divideEdges_inc_inr_of_mem heF
    have hsub₁ : p₁ e ⊆ M'.componentOf v₁ := by
      rw [← hinc1]
      exact M'.inc_subset_componentOf (mem_divideEdges_edges_inl_iff.mpr (hw.2.1.1 heF))
        (hinc1 ▸ hv₁)
    have hsub₂ : p₂ e ⊆ M'.componentOf v₂ := by
      rw [← hinc2]
      exact M'.inc_subset_componentOf (mem_divideEdges_edges_inr_iff.mpr ⟨hw.2.1.1 heF, heF⟩)
        (hinc2 ▸ hv₂)
    have hs₁ : (p₁ e : Set V) ⊆ (S : Set V) ∨ Disjoint (p₁ e) S := by
      rcases M'.disjoint_or_eq_componentOf v₁ a with hd | heq
      · exact Or.inr (hd.mono_left hsub₁)
      · exact Or.inl (fun x hx ↦ Finset.mem_coe.mpr (show x ∈ M'.componentOf a by
          rw [← heq]; exact hsub₁ hx))
    have hs₂ : (p₂ e : Set V) ⊆ (S : Set V) ∨ Disjoint (p₂ e) S := by
      rcases M'.disjoint_or_eq_componentOf v₂ a with hd | heq
      · exact Or.inr (hd.mono_left hsub₂)
      · exact Or.inl (fun x hx ↦ Finset.mem_coe.mpr (show x ∈ M'.componentOf a by
          rw [← heq]; exact hsub₂ hx))
    have hnot_same : ¬ (((p₁ e : Set V) ⊆ (S : Set V) ∧ (p₂ e : Set V) ⊆ (S : Set V)) ∨
        (Disjoint (p₁ e) S ∧ Disjoint (p₂ e) S)) := by
      intro hsame
      have hconn := hw.2.2.2 (F.erase e) (Finset.erase_subset e F) (Finset.erase_ne_self.mpr heF)
        p₁ p₂ (isEdgeDivision_mono (Finset.erase_subset e F) hw.2.1)
      have hstay : ∀ ⦃x y : V⦄, (divideEdges M (F.erase e) p₁ p₂).VertReachable x y →
          x ∈ S → y ∈ S := fun {x y} hxy hxS ↦ by
        have hrel := hxy.2.2; clear hxy
        induction hrel with
        | refl => exact hxS
        | tail _ hadj ih =>
          exact adj_divideEdges_erase_of_same_side hw.2.1 S hclosed heF hsame ih hadj
      exact hbS (hstay (hconn.2 haV hbV) haS)
    rcases hs₁ with h1 | h1 <;> rcases hs₂ with h2 | h2
    · exact False.elim (hnot_same (Or.inl ⟨h1, h2⟩))
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
    · exact False.elim (hnot_same (Or.inr ⟨h1, h2⟩))
  have hno_same_side : ∀ {u v : V}, ((u ∈ S ∧ v ∈ S) ∨ (u ∉ S ∧ v ∉ S)) →
      setDegree M' {u, v} = setDegree M {u, v} := fun {u v} huv ↦ by
    have h := hw.2.1.setDegree_eq_divideEdges_add u v
    have h0 : @Finset.filter E (fun e ↦ (u ∈ p₁ e ∧ v ∈ p₂ e) ∨ (u ∈ p₂ e ∧ v ∈ p₁ e))
        (Classical.decPred _) F = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun e he ↦ by
      obtain ⟨heF, hmem⟩ := (@Finset.mem_filter E _ (Classical.decPred _) F e).mp he
      rcases hpart e heF with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hmem with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;>
        rcases huv with ⟨huS, hvS⟩ | ⟨huS, hvS⟩
      · exact Finset.disjoint_left.mp h2 hv hvS
      · exact huS (Finset.mem_coe.mp (h1 hu))
      · exact Finset.disjoint_left.mp h2 hu huS
      · exact hvS (Finset.mem_coe.mp (h1 hv))
      · exact Finset.disjoint_left.mp h1 hu huS
      · exact hvS (Finset.mem_coe.mp (h2 hv))
      · exact Finset.disjoint_left.mp h1 hv hvS
      · exact huS (Finset.mem_coe.mp (h2 hu))
    change setDegree M {u, v} = setDegree M' {u, v} + _ at h
    rw [h0, Finset.card_empty, add_zero] at h
    exact h.symm
  have hzero_cross : ∀ {u v : V}, u ∈ S → v ∉ S → setDegree M' {u, v} = 0 :=
      fun {u v} huS hvS ↦ by
    rw [setDegree_def, Subsingleton.elim (Classical.decPred _) inferInstance,
      Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro x hx; obtain ⟨hxE, hsub⟩ := Finset.mem_filter.mp hx
    exact hvS (hclosed ⟨x, hxE, Finset.mem_coe.mp (hsub (Set.mem_insert u {v})),
      Finset.mem_coe.mp (hsub (Set.mem_insert_of_mem u rfl))⟩ huS)
  let eqM : M'.verts ≃ M.verts := ⟨fun x ↦ ⟨x.1, x.2⟩, fun x ↦ ⟨x.1, x.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let A' : Matrix M.verts M.verts ℝ := (adjMatrix M').submatrix eqM.symm eqM.symm
  have hA'_nuc : energy M' = Matrix.nuclearNorm A' := by
    have hre := Matrix.nuclearNorm_submatrix_equiv eqM.symm eqM.symm (adjMatrix M')
    rw [energy_eq_nuclearNorm_adjMatrix M', ← hre]
  have hp_sub (p : M.verts → Prop)
      (hp : ∀ i j : Subtype p, setDegree M' {(i.1 : V), (j.1 : V)} =
        setDegree M {(i.1 : V), (j.1 : V)}) :
      A'.submatrix (Subtype.val : Subtype p → M.verts) (Subtype.val : Subtype p → M.verts) =
        (adjMatrix M).submatrix (Subtype.val : Subtype p → M.verts)
          (Subtype.val : Subtype p → M.verts) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      change adjMatrix M' ⟨i.1.1, i.1.2⟩ ⟨i.1.1, i.1.2⟩ = adjMatrix M i.1 i.1; simp
    · have hij' : (⟨i.1.1, i.1.2⟩ : M'.verts) ≠ ⟨j.1.1, j.1.2⟩ :=
        fun h ↦ hij (Subtype.ext (Subtype.ext (Subtype.mk.inj h)))
      change adjMatrix M' ⟨i.1.1, i.1.2⟩ ⟨j.1.1, j.1.2⟩ = adjMatrix M i.1 j.1
      rw [adjMatrix_apply_of_ne M' hij', adjMatrix_apply_of_ne M (fun h ↦ hij (Subtype.ext h)),
        hp i j]
  let eqS : {v : M.verts // (v : V) ∈ S} ⊕ {v : M.verts // ¬ (v : V) ∈ S} ≃ M.verts :=
    Equiv.sumCompl (fun v : M.verts ↦ (v : V) ∈ S)
  have hA'_blk : A'.submatrix eqS eqS = Matrix.fromBlocks
      (A'.submatrix (Subtype.val : {v : M.verts // (v : V) ∈ S} → M.verts) Subtype.val)
      0 0 (A'.submatrix (Subtype.val : {v : M.verts // ¬ (v : V) ∈ S} → M.verts) Subtype.val) := by
    ext (i | i) (j | j)
    · rfl
    · have hij' : (⟨i.1.1, i.1.2⟩ : M'.verts) ≠ ⟨j.1.1, j.1.2⟩ :=
        fun h ↦ j.2 (Subtype.mk.inj h ▸ i.2)
      change adjMatrix M' ⟨i.1.1, i.1.2⟩ ⟨j.1.1, j.1.2⟩ = 0
      rw [adjMatrix_apply_of_ne M' hij', hzero_cross i.2 j.2]; norm_num
    · have hij' : (⟨i.1.1, i.1.2⟩ : M'.verts) ≠ ⟨j.1.1, j.1.2⟩ :=
        fun h ↦ i.2 (Subtype.mk.inj h ▸ j.2)
      change adjMatrix M' ⟨i.1.1, i.1.2⟩ ⟨j.1.1, j.1.2⟩ = 0
      rw [adjMatrix_apply_of_ne M' hij', setDegree_pair_comm M', hzero_cross j.2 i.2]; norm_num
    · rfl
  have hreS := Matrix.nuclearNorm_submatrix_equiv eqS eqS A'
  change energy M' ≤ energy M
  rw [hA'_nuc, energy_eq_nuclearNorm_adjMatrix M, ← hreS, hA'_blk,
    Matrix.nuclearNorm_fromBlocks_zero,
    hp_sub _ (fun i j ↦ hno_same_side (Or.inl ⟨i.2, j.2⟩)),
    hp_sub _ (fun i j ↦ hno_same_side (Or.inr ⟨i.2, j.2⟩))]
  exact Matrix.nuclearNorm_submatrix_add_submatrix_le (fun v : M.verts ↦ (v : V) ∈ S)
    (adjMatrix M)

end MultiHypergraph

namespace Hypergraph

open _root_.Hypergraph

variable {V : Type*}

/-- `(F, p₁, p₂)` is a *weak cut* of a finite hypergraph `H` (`hV : V(H).Finite`) if `H` is
connected, `IsEdgeSetDivision H F p₁ p₂`, `divideEdges H hV F p₁ p₂` is disconnected, and
dividing any proper subset `P ⊊ F` leaves a connected multi-hypergraph under every valid edge-set
division on `P`. -/
def IsWeakCut (H : Hypergraph V) (hV : V(H).Finite) (F : Set (Set V))
    (p₁ p₂ : Set V → Set V) : Prop :=
  H.IsConnected ∧ IsEdgeSetDivision H F p₁ p₂ ∧ ¬ (divideEdges H hV F p₁ p₂).IsConnected ∧
    ∀ P ⊆ F, P ≠ F → ∀ q₁ q₂ : Set V → Set V,
      IsEdgeSetDivision H P q₁ q₂ → (divideEdges H hV P q₁ q₂).IsConnected
lemma isWeakCut_def (H : Hypergraph V) (hV : V(H).Finite) (F : Set (Set V))
    (p₁ p₂ : Set V → Set V) :
    IsWeakCut H hV F p₁ p₂ ↔ H.IsConnected ∧ IsEdgeSetDivision H F p₁ p₂ ∧
      ¬ (divideEdges H hV F p₁ p₂).IsConnected ∧ ∀ P ⊆ F, P ≠ F → ∀ q₁ q₂ : Set V → Set V,
        IsEdgeSetDivision H P q₁ q₂ → (divideEdges H hV P q₁ q₂).IsConnected := Iff.rfl
@[grind =] theorem isWeakCut_iff {H : Hypergraph V} {hV : V(H).Finite} {F : Set (Set V)}
    {p₁ p₂ : Set V → Set V} :
    IsWeakCut H hV F p₁ p₂ ↔ H.IsConnected ∧ IsEdgeSetDivision H F p₁ p₂ ∧
      ¬ (divideEdges H hV F p₁ p₂).IsConnected ∧ ∀ P ⊆ F, P ≠ F → ∀ q₁ q₂ : Set V → Set V,
        IsEdgeSetDivision H P q₁ q₂ → (divideEdges H hV P q₁ q₂).IsConnected := Iff.rfl

private lemma isWeakCut_toMultiHypergraph {H : Hypergraph V} (hV : V(H).Finite)
    {F : Set (Set V)} {p₁ p₂ : Set V → Set V} (hw : IsWeakCut H hV F p₁ p₂) :
    MultiHypergraph.IsWeakCut (toMultiHypergraph H hV)
      (@Finset.filter (Set V) (· ∈ F) (Classical.decPred _) (toMultiHypergraph H hV).edges)
      (fun e ↦ @Finset.filter V (· ∈ p₁ e) (Classical.decPred _) hV.toFinset)
      (fun e ↦ @Finset.filter V (· ∈ p₂ e) (Classical.decPred _) hV.toFinset) := by
  let FF := @Finset.filter (Set V) (· ∈ F) (Classical.decPred _) (toMultiHypergraph H hV).edges
  have hFF_coe : (FF : Set (Set V)) = F := by
    ext e; rw [Finset.mem_coe, @Finset.mem_filter (Set V) _ (Classical.decPred _) _,
      mem_toMultiHypergraph_edges_iff H hV]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hw.2.1.1 h, h⟩⟩
  refine ⟨(toMultiHypergraph H hV).isConnected_def.mpr
      ((toMultiHypergraph_isConnected_iff H hV).mpr hw.1),
    hw.2.1.toMultiHypergraph_isEdgeDivision hV, hw.2.2.1, fun P hPF hPne q₁ q₂ hqdiv ↦ ?_⟩
  have hP_sub : (P : Set (Set V)) ⊆ F := fun e he ↦ hFF_coe ▸ Finset.mem_coe.mpr (hPF he)
  have hP_ne : (P : Set (Set V)) ≠ F := fun h ↦ hPne (Finset.coe_inj.mp (h.trans hFF_coe.symm))
  have hqdivH : IsEdgeSetDivision H (P : Set (Set V)) (fun e ↦ (q₁ e : Set V))
      (fun e ↦ (q₂ e : Set V)) := by
    refine ⟨hP_sub.trans hw.2.1.1, fun e he ↦ ?_⟩
    obtain ⟨hq1, hq2, hd, hu⟩ := hqdiv.2 e he
    have heE : e ∈ E(H) := (mem_toMultiHypergraph_edges_iff H hV).mp (hqdiv.1 he)
    exact ⟨Finset.coe_nonempty.mpr hq1, Finset.coe_nonempty.mpr hq2,
      Finset.disjoint_coe.mpr hd, by rw [hu, coe_toMultiHypergraph_inc_of_mem H hV heE]⟩
  have hconn := hw.2.2.2 (P : Set (Set V)) hP_sub hP_ne _ _ hqdivH
  have hfltP : @Finset.filter (Set V) (· ∈ (P : Set (Set V))) (Classical.decPred _)
      (toMultiHypergraph H hV).edges = P := by
    ext e; rw [@Finset.mem_filter (Set V) _ (Classical.decPred _) _, Finset.mem_coe]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hqdiv.1 h, h⟩⟩
  have heq : divideEdges H hV (P : Set (Set V)) (fun e ↦ (q₁ e : Set V))
      (fun e ↦ (q₂ e : Set V)) = MultiHypergraph.divideEdges (toMultiHypergraph H hV) P q₁ q₂ := by
    rw [divideEdges_def, hfltP]
    refine _root_.MultiHypergraph.ext rfl (by ext (e | e) <;> simp) ?_
    ext (e | e) v
    · by_cases he : e ∈ (toMultiHypergraph H hV).edges ∧ e ∈ P
      · rw [MultiHypergraph.divideEdges_inc_inl_of_mem he.1 he.2,
          MultiHypergraph.divideEdges_inc_inl_of_mem he.1 he.2]
        have hsub : q₁ e ⊆ (toMultiHypergraph H hV).verts := hqdiv.subset_verts_left he.2
        simp only [@Finset.mem_filter V _ (Classical.decPred _), Finset.mem_coe]
        exact ⟨fun h ↦ ⟨h.1.2, h.2⟩, fun h ↦ ⟨⟨hsub h.1, h.1⟩, h.2⟩⟩
      · have heP : e ∉ P := fun h ↦ he ⟨hqdiv.1 h, h⟩
        rw [MultiHypergraph.divideEdges_inc_inl_of_notMem heP,
          MultiHypergraph.divideEdges_inc_inl_of_notMem heP]
    · by_cases he : e ∈ (toMultiHypergraph H hV).edges ∧ e ∈ P
      · rw [MultiHypergraph.divideEdges_inc_inr_of_mem he.1 he.2,
          MultiHypergraph.divideEdges_inc_inr_of_mem he.1 he.2]
        have hsub : q₂ e ⊆ (toMultiHypergraph H hV).verts := hqdiv.subset_verts_right he.2
        simp only [@Finset.mem_filter V _ (Classical.decPred _), Finset.mem_coe]
        exact ⟨fun h ↦ ⟨h.1.2, h.2⟩, fun h ↦ ⟨⟨hsub h.1, h.1⟩, h.2⟩⟩
      · rw [MultiHypergraph.divideEdges_inc_inr_of_notMem he,
          MultiHypergraph.divideEdges_inc_inr_of_notMem he]
  exact heq ▸ hconn

/-- If `(F, p₁, p₂)` is a weak cut of a finite hypergraph `H`, then
`MultiHypergraph.energy (divideEdges H hV F p₁ p₂) ≤ energy H`. -/
theorem IsWeakCut.divideEdges_energy_le {H : Hypergraph V} (hV : V(H).Finite)
    {F : Set (Set V)} {p₁ p₂ : Set V → Set V} (hw : IsWeakCut H hV F p₁ p₂) :
    MultiHypergraph.energy (divideEdges H hV F p₁ p₂) ≤ energy H := by
  rw [← toMultiHypergraph_energy H hV, divideEdges_def]
  exact (isWeakCut_toMultiHypergraph hV hw).divideEdges_energy_le

private lemma isWeakCut_singleton_iff_not_isConnected {H : Hypergraph V} (hV : V(H).Finite)
    (hc : H.IsConnected) {e : Set V} (he : e ∈ E(H)) {v : V} (hv : v ∈ e)
    (hne : (e \ {v}).Nonempty) :
    IsWeakCut H hV {e} (fun _ ↦ e \ {v}) (fun _ ↦ {v}) ↔
      ¬ (divideEdge H hV e (e \ {v}) {v}).IsConnected := by
  refine ⟨fun hw ↦ hw.2.2.1, fun hnot ↦ ?_⟩
  have hdiv : IsEdgeSetDivision H {e} (fun _ ↦ e \ {v}) (fun _ ↦ {v}) := by
    refine ⟨Set.singleton_subset_iff.mpr he, fun f hf ↦ ?_⟩
    rw [Set.mem_singleton_iff.mp hf]
    exact ⟨hne, Set.singleton_nonempty v, Set.disjoint_left.mpr (fun _ hx ↦ hx.2),
      Set.sdiff_union_of_subset (Set.singleton_subset_iff.mpr hv)⟩
  refine ⟨hc, hdiv, hnot, fun P hPF hPne q₁ q₂ _ ↦ ?_⟩
  have hP0 : P = ∅ := (Set.subset_singleton_iff_eq.mp hPF).resolve_right hPne
  subst hP0; exact (divideEdges_empty_isConnected_iff H hV q₁ q₂).mpr hc

private lemma disjoint_sdiff_componentOf_of_isWeakCut_singleton {H : Hypergraph V}
    (hV : V(H).Finite) {e : Set V} {v : V}
    (hw : IsWeakCut H hV {e} (fun _ ↦ e \ {v}) (fun _ ↦ {v})) :
    Disjoint (e \ {v}) ((divideEdge H hV e (e \ {v}) {v}).componentOf v : Set V) := by
  have hdiv : IsSingleEdgeDivision H e (e \ {v}) {v} :=
    isSingleEdgeDivision_iff_isEdgeSetDivision_singleton.mpr hw.2.1
  have hv_mem : v ∈ e := hdiv.2.2.2.2 ▸ Set.mem_union_right _ (Set.mem_singleton v)
  have hvV : v ∈ V(H) := H.mem_vertexSet_of_mem_edgeSet hdiv.1 hv_mem
  let M := divideEdge H hV e (e \ {v}) {v}
  have hvM : v ∈ M.verts := hV.mem_toFinset.mpr hvV
  have hinc_inl : (M.inc (Sum.inl e) : Set V) = e \ {v} := by
    change ((divideEdges H hV {e} (fun _ ↦ e \ {v}) (fun _ ↦ {v})).inc (Sum.inl e) : Set V) = _
    exact hw.2.1.coe_divideEdges_inc_inl_of_mem hV (Set.mem_singleton e)
  have hinc_other : ∀ {f : Set V}, f ∈ E(H) → f ≠ e → (M.inc (Sum.inl f) : Set V) = f :=
    fun {f} hfE hfe ↦ by
      change ((divideEdges H hV {e} (fun _ ↦ e \ {v}) (fun _ ↦ {v})).inc (Sum.inl f) : Set V) = _
      exact coe_divideEdges_inc_inl_of_notMem hV hfE hfe
  obtain ⟨w₀, hw₀⟩ := hdiv.2.1
  have hnot_reach : ¬ M.VertReachable v w₀ := by
    intro hr
    have hsub_sdiff : e \ {v} ⊆ (M.componentOf w₀ : Set V) := fun w hw ↦
      M.inc_subset_componentOf ((mem_divideEdge_edges_inl_iff hV).mpr hdiv.1)
        (Finset.mem_coe.mp (hinc_inl.symm ▸ hw₀)) (Finset.mem_coe.mp (hinc_inl.symm ▸ hw))
    have he_conn : ∀ x ∈ e, M.VertReachable v x := fun x hx ↦ by
      rcases eq_or_ne x v with rfl | hxv
      · exact _root_.MultiHypergraph.VertReachable.refl hvM
      · exact hr.trans (_root_.MultiHypergraph.mem_componentOf_iff.mp (hsub_sdiff ⟨hx, hxv⟩))
    apply hw.2.2.1
    rw [← divideEdge_def]
    refine ⟨⟨v, hvM⟩, fun a ha b hb ↦ ?_⟩
    have hlift : ∀ ⦃x y : V⦄, (H.deleteEdge e).VertReachable x y → M.VertReachable x y := by
      intro x y hxy
      refine ⟨hV.mem_toFinset.mpr hxy.1, hV.mem_toFinset.mpr hxy.2.1, ?_⟩
      have hrel := hxy.2.2; clear hxy
      induction hrel with
      | refl => exact .refl
      | tail _ hadj ih =>
        obtain ⟨f, ⟨hfE, hfe⟩, hfx, hfy⟩ := hadj
        exact ih.tail ⟨Sum.inl f, (mem_divideEdge_edges_inl_iff hV).mpr hfE,
          Finset.mem_coe.mp ((hinc_other hfE hfe).symm ▸ hfx),
          Finset.mem_coe.mp ((hinc_other hfE hfe).symm ▸ hfy)⟩
    have walk_del : ∀ ⦃s t : V⦄ (q : H.Walk s t), e ∉ q.edges →
        Relation.ReflTransGen (H.deleteEdge e).Adj s t := by
      intro s t q hqe
      induction q with
      | nil _ => exact .refl
      | cons g hg hu hv _ q' ih' =>
        have hge : g ≠ e := fun hg' ↦ hqe (hg' ▸ List.mem_cons_self)
        exact Relation.ReflTransGen.head ⟨g, ⟨hg, hge⟩, hu, hv⟩
          (ih' fun h ↦ hqe (List.mem_cons_of_mem _ h))
    have hreach_or : ∀ z ∈ V(H), M.VertReachable v z := fun z hz ↦ by
      obtain ⟨p, -, -⟩ := hw.1.exists_isPath_length_eq_dist hvV hz
      by_cases hep : e ∈ p.edges
      · suffices key : ∀ ⦃s t : V⦄ (q : H.Walk s t), e ∈ q.edges →
            ∃ a ∈ e, (H.deleteEdge e).VertReachable a t by
          obtain ⟨a, hae, haz⟩ := key p hep
          exact (he_conn a hae).trans (hlift haz)
        intro s t q hq
        induction q with
        | nil _ => simp at hq
        | cons f hf hx hy _ r ih =>
          by_cases hrf : e ∈ r.edges
          · exact ih hrf
          · have hfe : e = f := (List.mem_cons.mp hq).resolve_right hrf
            subst hfe
            exact ⟨_, hy, ⟨H.mem_vertexSet_of_mem_edgeSet hf hy, r.end_mem, walk_del r hrf⟩⟩
      · exact hlift ⟨hvV, hz, walk_del p hep⟩
    exact (hreach_or a (hV.mem_toFinset.mp ha)).symm.trans (hreach_or b (hV.mem_toFinset.mp hb))
  refine Set.disjoint_left.mpr fun x hx hxS ↦ hnot_reach ?_
  have hcomp : x ∈ M.componentOf w₀ := M.inc_subset_componentOf
    ((mem_divideEdge_edges_inl_iff hV).mpr hdiv.1)
    (Finset.mem_coe.mp (hinc_inl.symm ▸ hw₀)) (Finset.mem_coe.mp (hinc_inl.symm ▸ hx))
  exact (_root_.MultiHypergraph.mem_componentOf_iff.mp hxS).trans
    ((_root_.MultiHypergraph.mem_componentOf_iff.mp hcomp).symm)

private lemma not_exists_unitary_posSemidef_fromBlocks_of_col
    {T Ssub : Type*} [Fintype T] [DecidableEq T] [Fintype Ssub] [DecidableEq Ssub]
    (A₁ : Matrix T T ℝ) (X : Matrix T Ssub ℝ) (A₂ : Matrix Ssub Ssub ℝ)
    (u₀ : T) (v₀ : Ssub) (p : T → Prop) [DecidablePred p]
    (hu₀ : p u₀) (hA₂ : A₂ v₀ v₀ = 0)
    (hX : ∀ i j, X i j = if j = v₀ then (if p i then 1 else 0) else 0) :
    ¬ ∃ U ∈ Matrix.unitaryGroup T ℝ, ∃ W ∈ Matrix.unitaryGroup Ssub ℝ,
      (Matrix.fromBlocks (U * A₁) (U * X) (W * Xᵀ) (W * A₂)).PosSemidef := by
  rintro ⟨U, hU_mem, W, hW_mem, hP⟩
  let P := Matrix.fromBlocks (U * A₁) (U * X) (W * Xᵀ) (W * A₂)
  have hP_symm : P.IsSymm := Matrix.isHermitian_iff_isSymm.mp hP.isHermitian
  have hUX_tr : W * Xᵀ = (U * X)ᵀ := by
    ext i j; exact (hP_symm.apply (Sum.inr i) (Sum.inl j)).symm
  have hWXt : ∀ (j : Ssub) (i : T), (W * Xᵀ) j i = W j v₀ * X i v₀ := fun j i ↦ by
    rw [Matrix.mul_apply, Finset.sum_eq_single v₀]
    · rfl
    · intro k _ hkv; simp [Matrix.transpose_apply, hX i k, hkv]
    · intro h; exact absurd (Finset.mem_univ v₀) h
  have hUX_zero : ∀ (i : T) (j : Ssub), j ≠ v₀ → (U * X) i j = 0 := fun i j hj ↦ by
    rw [Matrix.mul_apply]; exact Finset.sum_eq_zero fun k _ ↦ by simp [hX k j, hj]
  have hW_col : ∀ j : Ssub, j ≠ v₀ → W j v₀ = 0 := fun j hj ↦ by
    have heq0 : W j v₀ * X u₀ v₀ = 0 := by
      rw [← hWXt j u₀, hUX_tr, Matrix.transpose_apply, hUX_zero u₀ j hj]
    have hX1 : X u₀ v₀ = 1 := by simp [hX u₀ v₀, hu₀]
    rwa [hX1, mul_one] at heq0
  have hW_orth : Wᵀ * W = 1 := by
    simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.mem_unitaryGroup_iff'.mp hW_mem
  have hW_sq : W v₀ v₀ ^ 2 = 1 := by
    have h1 := congrFun (congrFun hW_orth v₀) v₀
    rw [Matrix.mul_apply, Matrix.one_apply_eq, Finset.sum_eq_single v₀] at h1
    · simpa [sq] using h1
    · intro k _ hkv; simp [hW_col k hkv]
    · intro h; exact absurd (Finset.mem_univ v₀) h
  have hW_row : ∀ k : Ssub, k ≠ v₀ → W v₀ k = 0 := fun k hk ↦ by
    have hWWt : W * Wᵀ = 1 := mul_eq_one_comm.mp hW_orth
    have hsum : ∑ j : Ssub, W v₀ j ^ 2 = 1 := by
      have h1 := congrFun (congrFun hWWt v₀) v₀
      rw [Matrix.mul_apply, Matrix.one_apply_eq] at h1
      simpa [sq] using h1
    have hle : W v₀ v₀ ^ 2 + W v₀ k ^ 2 ≤ ∑ j : Ssub, W v₀ j ^ 2 := by
      have hpair := Finset.sum_le_sum_of_subset_of_nonneg (s := ({v₀, k} : Finset Ssub))
        (Finset.subset_univ _) fun j _ _ ↦ sq_nonneg (W v₀ j)
      rwa [Finset.sum_pair hk.symm] at hpair
    rw [hsum, hW_sq] at hle
    exact sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
  have hP_diag : P (Sum.inr v₀) (Sum.inr v₀) = 0 := by
    change (W * A₂) v₀ v₀ = 0
    rw [Matrix.mul_apply, Finset.sum_eq_single v₀]
    · rw [hA₂, mul_zero]
    · intro k _ hk; rw [hW_row k hk, zero_mul]
    · intro h; exact absurd (Finset.mem_univ v₀) h
  have hcol0 := ((Matrix.PosSemidef.diag_eq_zero_iff hP (Sum.inr v₀)).mp hP_diag).2
  have hUX_v0 : ∀ i : T, (U * X) i v₀ = 0 := fun i ↦ hcol0 (Sum.inl i)
  have hU_orth : Uᵀ * U = 1 := by
    simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.mem_unitaryGroup_iff'.mp hU_mem
  have hX_zero : X u₀ v₀ = 0 := by
    have hmul : (Uᵀ * (U * X)) u₀ v₀ = X u₀ v₀ := by
      rw [← Matrix.mul_assoc, hU_orth, Matrix.one_mul]
    rw [← hmul, Matrix.mul_apply]
    exact Finset.sum_eq_zero fun k _ ↦ by rw [hUX_v0 k, mul_zero]
  have hX_one : X u₀ v₀ = 1 := by simp [hX u₀ v₀, hu₀]
  linarith

/-- Strict energy decrease under a weak-cut vertex split: if `({e}, e \ {v}, {v})` is a weak cut
of a finite connected hypergraph `H`, then
`MultiHypergraph.energy (divideEdge H hV e (e \ {v}) {v}) < energy H`. -/
theorem IsWeakCut.divideEdge_singleton_energy_lt {H : Hypergraph V} (hV : V(H).Finite)
    {e : Set V} {v : V}
    (hw : IsWeakCut H hV {e} (fun _ ↦ e \ {v}) (fun _ ↦ {v})) :
    MultiHypergraph.energy (divideEdge H hV e (e \ {v}) {v}) < energy H := by
  classical
  have hdiv : IsSingleEdgeDivision H e (e \ {v}) {v} :=
    isSingleEdgeDivision_iff_isEdgeSetDivision_singleton.mpr hw.2.1
  have hv_mem : v ∈ e := hdiv.2.2.2.2 ▸ Set.mem_union_right _ (Set.mem_singleton v)
  have hvV : v ∈ V(H) := H.mem_vertexSet_of_mem_edgeSet hdiv.1 hv_mem
  let M := divideEdge H hV e (e \ {v}) {v}
  have hvM : v ∈ M.verts := hV.mem_toFinset.mpr hvV
  let S := M.componentOf v
  have hvS : v ∈ S := M.mem_componentOf_self hvM
  have hclosed : ∀ ⦃x y : V⦄, M.Adj x y → x ∈ S → y ∈ S := fun x y hxy hxS ↦
    _root_.MultiHypergraph.mem_componentOf_iff.mpr
      ((_root_.MultiHypergraph.mem_componentOf_iff.mp hxS).trans
        (_root_.MultiHypergraph.VertReachable.of_adj hxy))
  have hpart_disj : Disjoint (e \ {v}) (S : Set V) :=
    disjoint_sdiff_componentOf_of_isWeakCut_singleton hV hw
  refine lt_of_le_of_ne (by simpa only [← divideEdge_def] using hw.divideEdges_energy_le hV) ?_
  intro heq
  let T := {x : V(H) // ¬ (x : V) ∈ S}
  let Ssub := {x : V(H) // ¬ ¬ (x : V) ∈ S}
  let _ : Fintype V(H) := hV.fintype
  let _ : Fintype T := Subtype.fintype _
  let _ : Fintype Ssub := Subtype.fintype _
  let eqTS : T ⊕ Ssub ≃ V(H) := Equiv.sumCompl (fun x : V(H) ↦ ¬ (x : V) ∈ S)
  let A := (adjMatrix H).submatrix eqTS eqTS
  let A₁ := A.toBlocks₁₁
  let X := A.toBlocks₁₂
  let A₂ := A.toBlocks₂₂
  have hA_symm : A.IsSymm := (isSymm_adjMatrix H).submatrix eqTS
  have hX_tr : A.toBlocks₂₁ = Xᵀ := by
    ext i j; exact (hA_symm.apply (Sum.inr i) (Sum.inl j)).symm
  have hA_blk : A = Matrix.fromBlocks A₁ X Xᵀ A₂ := by
    simpa only [A₁, X, A₂, hX_tr] using (Matrix.fromBlocks_toBlocks A).symm
  have hzero_cross : ∀ {x y : V}, x ∈ S → y ∉ S → MultiHypergraph.setDegree M {x, y} = 0 :=
      fun {x y} hxS hyS ↦ by
    rw [MultiHypergraph.setDegree_def, Subsingleton.elim (Classical.decPred _) inferInstance,
      Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro f hf; obtain ⟨hfE, hsub⟩ := Finset.mem_filter.mp hf
    exact hyS (hclosed ⟨f, hfE, Finset.mem_coe.mp (hsub (Set.mem_insert x {y})),
      Finset.mem_coe.mp (hsub (Set.mem_insert_of_mem x rfl))⟩ hxS)
  have hsame_side : ∀ {x y : V}, ((x ∈ S ∧ y ∈ S) ∨ (x ∉ S ∧ y ∉ S)) →
      MultiHypergraph.setDegree M {x, y} = setDegree H {x, y} := fun {x y} hxy ↦ by
    have h := hdiv.setDegree_eq_divideEdge_add hV x y
    have hnot : ¬ ((x ∈ e \ {v} ∧ y ∈ ({v} : Set V)) ∨ (x ∈ ({v} : Set V) ∧ y ∈ e \ {v})) := by
      rintro (⟨hx, rfl⟩ | ⟨rfl, hy⟩)
      · rcases hxy with ⟨hxS, _⟩ | ⟨_, hvnot⟩
        · exact Set.disjoint_left.mp hpart_disj hx hxS
        · exact hvnot hvS
      · rcases hxy with ⟨_, hyS⟩ | ⟨hvnot, _⟩
        · exact Set.disjoint_left.mp hpart_disj hy hyS
        · exact hvnot hvS
    simp only [hnot, ↓reduceIte, add_zero] at h
    exact h.symm
  let eqMV : M.verts ≃ V(H) := ⟨fun x ↦ ⟨x.1, hV.mem_toFinset.mp x.2⟩,
    fun x ↦ ⟨x.1, hV.mem_toFinset.mpr x.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let eqMTS : T ⊕ Ssub ≃ M.verts := eqTS.trans eqMV.symm
  have hsub_eq (p : V(H) → Prop)
      (hp : ∀ a b : Subtype p, MultiHypergraph.setDegree M {(a.1 : V), (b.1 : V)} =
        setDegree H {(a.1 : V), (b.1 : V)}) (a b : Subtype p) :
      MultiHypergraph.adjMatrix M (eqMV.symm a.1) (eqMV.symm b.1) = adjMatrix H a.1 b.1 := by
    by_cases hab : a = b
    · subst hab; rw [MultiHypergraph.adjMatrix_apply_self M, adjMatrix_apply_self H]
    · have hab' : a.1 ≠ b.1 := fun h ↦ hab (Subtype.ext h)
      rw [MultiHypergraph.adjMatrix_apply_of_ne M (fun h ↦ hab' (eqMV.symm.injective h)),
        adjMatrix_apply_of_ne H hab']
      exact_mod_cast hp a b
  have hM_blk : (MultiHypergraph.adjMatrix M).submatrix eqMTS eqMTS =
      Matrix.fromBlocks A₁ 0 0 A₂ := by
    ext (i | i) (j | j)
    · exact hsub_eq _ (fun a b ↦ hsame_side (Or.inr ⟨a.2, b.2⟩)) i j
    · have hijM : eqMTS (Sum.inl i) ≠ eqMTS (Sum.inr j) :=
        fun h ↦ Sum.inl_ne_inr (eqMTS.injective h)
      rw [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply,
        MultiHypergraph.adjMatrix_apply_of_ne M hijM, MultiHypergraph.setDegree_pair_comm M]
      exact_mod_cast hzero_cross (not_not.mp j.2) i.2
    · have hijM : eqMTS (Sum.inr i) ≠ eqMTS (Sum.inl j) :=
        fun h ↦ Sum.inr_ne_inl (eqMTS.injective h)
      rw [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply,
        MultiHypergraph.adjMatrix_apply_of_ne M hijM]
      exact_mod_cast hzero_cross (not_not.mp i.2) j.2
    · exact hsub_eq _ (fun a b ↦ hsame_side (Or.inl ⟨not_not.mp a.2, not_not.mp b.2⟩)) i j
  have heq_nuc : Matrix.nuclearNorm A₁ + Matrix.nuclearNorm A₂ =
      Matrix.nuclearNorm (Matrix.fromBlocks A₁ X Xᵀ A₂) := by
    have hre1 := Matrix.nuclearNorm_submatrix_equiv eqTS eqTS (adjMatrix H)
    have hre2 := Matrix.nuclearNorm_submatrix_equiv eqMTS eqMTS (MultiHypergraph.adjMatrix M)
    rw [← hA_blk, hre1, ← energy_eq_nuclearNorm_adjMatrix H, ← heq,
      MultiHypergraph.energy_eq_nuclearNorm_adjMatrix M, ← hre2, hM_blk,
      Matrix.nuclearNorm_fromBlocks_zero]
  obtain ⟨u₀, hu₀⟩ := hdiv.2.1
  have hu₀V : u₀ ∈ V(H) := H.mem_vertexSet_of_mem_edgeSet hdiv.1
    (hdiv.2.2.2.2 ▸ Set.mem_union_left _ hu₀)
  let u₀T : T := ⟨⟨u₀, hu₀V⟩, Set.disjoint_left.mp hpart_disj hu₀⟩
  let v₀S : Ssub := ⟨⟨v, hvV⟩, not_not.mpr hvS⟩
  have hX_col : ∀ (i : T) (j : Ssub),
      X i j = if j = v₀S then (if (i.1 : V) ∈ e \ {v} then 1 else 0) else 0 := fun i j ↦ by
    have hij : eqTS (Sum.inl i) ≠ eqTS (Sum.inr j) := fun h ↦ Sum.inl_ne_inr (eqTS.injective h)
    change adjMatrix H (eqTS (Sum.inl i)) (eqTS (Sum.inr j)) = _
    rw [adjMatrix_apply_of_ne H hij]
    have hdeg := hdiv.setDegree_eq_divideEdge_add hV (i.1 : V) (j.1 : V)
    rw [MultiHypergraph.setDegree_pair_comm M, hzero_cross (not_not.mp j.2) i.2, zero_add] at hdeg
    change setDegree H {((eqTS (Sum.inl i) : V(H)) : V), ((eqTS (Sum.inr j) : V(H)) : V)} = _
      at hdeg
    have hiff : (((i.1 : V) ∈ e \ {v} ∧ (j.1 : V) ∈ ({v} : Set V)) ∨
        ((i.1 : V) ∈ ({v} : Set V) ∧ (j.1 : V) ∈ e \ {v})) ↔
        j = v₀S ∧ (i.1 : V) ∈ e \ {v} :=
      ⟨fun h ↦ h.elim (fun ⟨hi, hj⟩ ↦ ⟨Subtype.ext (Subtype.ext hj), hi⟩)
        (fun ⟨hi, _⟩ ↦ False.elim (i.2 ((Set.mem_singleton_iff.mp hi).symm ▸ hvS))),
        fun ⟨hj, hi⟩ ↦ Or.inl ⟨hi, hj ▸ Set.mem_singleton v⟩⟩
    simp only [hiff] at hdeg; rw [hdeg]
    by_cases hj : j = v₀S <;> by_cases hi : (i.1 : V) ∈ e \ {v} <;> simp [hj, hi]
  exact not_exists_unitary_posSemidef_fromBlocks_of_col A₁ X A₂ u₀T v₀S
    (fun i : T ↦ (i.1 : V) ∈ e \ {v}) hu₀ (adjMatrix_apply_self H _) hX_col
    ((Matrix.nuclearNorm_add_eq_nuclearNorm_fromBlocks_iff A₁ X Xᵀ A₂).mp heq_nuc)

private lemma not_isConnected_divideEdge_singleton_of_deleteEdge {H : Hypergraph V}
    (hV : V(H).Finite) {e : Set V} (he : e ∈ E(H)) {v w : V} (hv : v ∈ e)
    (hne : (e \ {v}).Nonempty) (hw : w ∈ e \ {v})
    (hdel : ∀ u ∈ e \ {v}, ¬ (H.deleteEdge e).VertReachable u v) :
    ¬ (divideEdge H hV e (e \ {v}) {v}).IsConnected := by
  let M := divideEdge H hV e (e \ {v}) {v}
  have hdiv : IsEdgeSetDivision H {e} (fun _ ↦ e \ {v}) (fun _ ↦ {v}) :=
    ⟨Set.singleton_subset_iff.mpr he, fun f hf ↦ by
      rw [Set.mem_singleton_iff.mp hf]
      exact ⟨hne, Set.singleton_nonempty v, Set.disjoint_left.mpr (fun _ hx ↦ hx.2),
        Set.sdiff_union_of_subset (Set.singleton_subset_iff.mpr hv)⟩⟩
  have hinc_inl : (M.inc (Sum.inl e) : Set V) = e \ {v} := by
    change ((divideEdges H hV {e} (fun _ ↦ e \ {v}) (fun _ ↦ {v})).inc (Sum.inl e) : Set V) = _
    exact hdiv.coe_divideEdges_inc_inl_of_mem hV (Set.mem_singleton e)
  have hinc_inr : (M.inc (Sum.inr e) : Set V) = {v} := by
    change ((divideEdges H hV {e} (fun _ ↦ e \ {v}) (fun _ ↦ {v})).inc (Sum.inr e) : Set V) = _
    exact hdiv.coe_divideEdges_inc_inr_of_mem hV (Set.mem_singleton e)
  have hinc_other : ∀ {f : Set V}, f ∈ E(H) → f ≠ e → (M.inc (Sum.inl f) : Set V) = f :=
    fun {f} hfE hfe ↦ by
      change ((divideEdges H hV {e} (fun _ ↦ e \ {v}) (fun _ ↦ {v})).inc (Sum.inl f) : Set V) = _
      exact coe_divideEdges_inc_inl_of_notMem hV hfE hfe
  have hdrop : ∀ ⦃x y : V⦄, M.VertReachable x y → x ∈ e \ {v} →
      ∃ u ∈ e \ {v}, (H.deleteEdge e).VertReachable u y ∧ y ≠ v := by
    intro x y hxy hx
    have hrel := hxy.2.2
    have hxV : x ∈ V(H) := H.mem_vertexSet_of_mem_edgeSet he hx.1
    clear hxy
    induction hrel with
    | refl => exact ⟨x, hx, VertReachable.refl hxV, hx.2⟩
    | @tail b c _ hadj ih =>
      obtain ⟨u, hu, ihr, hbv⟩ := ih
      obtain ⟨xE, hxE, hxb, hxc⟩ := hadj
      rcases xE with f | f
      · by_cases hfe : f = e
        · subst hfe
          have hc_mem : c ∈ f \ {v} := hinc_inl ▸ Finset.mem_coe.mpr hxc
          exact ⟨c, hc_mem, VertReachable.refl (H.mem_vertexSet_of_mem_edgeSet he hc_mem.1),
            hc_mem.2⟩
        · have hfE : f ∈ E(H) := (mem_divideEdge_edges_inl_iff hV).mp hxE
          have hbf : b ∈ f := hinc_other hfE hfe ▸ Finset.mem_coe.mpr hxb
          have hcf : c ∈ f := hinc_other hfE hfe ▸ Finset.mem_coe.mpr hxc
          refine ⟨u, hu, ihr.trans (VertReachable.of_mem_edgeSet (H := H.deleteEdge e)
            ⟨hfE, hfe⟩ hbf hcf), fun hcv ↦ hdel u hu (ihr.trans (VertReachable.of_mem_edgeSet
              (H := H.deleteEdge e) ⟨hfE, hfe⟩ hbf (hcv ▸ hcf)))⟩
      · obtain ⟨_, hfe⟩ := (mem_divideEdge_edges_inr_iff hV).mp hxE
        subst hfe
        exact False.elim (hbv (Set.mem_singleton_iff.mp (hinc_inr ▸ Finset.mem_coe.mpr hxb)))
  intro hconn
  have hwV : w ∈ M.verts := hV.mem_toFinset.mpr (H.mem_vertexSet_of_mem_edgeSet he hw.1)
  have hvV : v ∈ M.verts := hV.mem_toFinset.mpr (H.mem_vertexSet_of_mem_edgeSet he hv)
  obtain ⟨_, -, -, hne'⟩ := hdrop (hconn.2 hwV hvV) hw
  exact hne' rfl

/-- In a finite hypertree `H`, splitting any hyperedge `e ∈ E(H)` with `2 ≤ e.ncard` at any
vertex `v ∈ e` yields a weak cut `({e}, e \ {v}, {v})`. -/
theorem IsHypertree.isWeakCut_singleton_split {H : Hypergraph V} (hT : H.IsHypertree)
    (hV : V(H).Finite) {e : Set V} (he : e ∈ E(H)) {v : V} (hv : v ∈ e) (he2 : 2 ≤ e.ncard) :
    IsWeakCut H hV {e} (fun _ ↦ e \ {v}) (fun _ ↦ {v}) := by
  have he_fin : e.Finite := H.finite_of_mem_edgeSet hV he
  have h1 : 1 < e.ncard := by omega
  obtain ⟨u₀, w₀, hu₀, hw₀, huw⟩ := (Set.one_lt_ncard_iff he_fin).mp h1
  have hne : (e \ {v}).Nonempty := by
    by_cases huv : u₀ = v
    · exact ⟨w₀, hw₀, fun h ↦ huw (huv.trans h.symm)⟩
    · exact ⟨u₀, hu₀, huv⟩
  obtain ⟨w, hw⟩ := hne
  refine (isWeakCut_singleton_iff_not_isConnected hV hT.isConnected he hv ⟨w, hw⟩).mpr ?_
  refine not_isConnected_divideEdge_singleton_of_deleteEdge hV he hv ⟨w, hw⟩ hw fun u hu ↦ ?_
  exact hT.isAcyclic.not_vertReachable_deleteEdge_of_mem he hu.1 hv hu.2

/-- **Hypertree vertex-split strict energy drop**: in a finite hypertree `H`,
`MultiHypergraph.energy (divideEdge H hV e (e \ {v}) {v}) < energy H` for every `e ∈ E(H)` with
`2 ≤ e.ncard` and `v ∈ e`. -/
theorem IsHypertree.divideEdge_singleton_energy_lt {H : Hypergraph V} (hT : H.IsHypertree)
    (hV : V(H).Finite) {e : Set V} (he : e ∈ E(H)) {v : V} (hv : v ∈ e) (he2 : 2 ≤ e.ncard) :
    MultiHypergraph.energy (divideEdge H hV e (e \ {v}) {v}) < energy H :=
  (IsHypertree.isWeakCut_singleton_split hT hV he hv he2).divideEdge_singleton_energy_lt hV

/-- Splitting any hyperedge `e ∈ E(H)` (`2 ≤ e.ncard`) at a degree-one vertex `v ∈ e` in a finite
connected hypergraph `H` yields a weak cut `({e}, e \ {v}, {v})`. -/
theorem isWeakCut_singleton_split_of_degree_eq_one {H : Hypergraph V} (hV : V(H).Finite)
    (hc : H.IsConnected) {e : Set V} (he : e ∈ E(H)) {v : V} (hv : v ∈ e) (he2 : 2 ≤ e.ncard)
    (hdeg : H.degree v = 1) :
    IsWeakCut H hV {e} (fun _ ↦ e \ {v}) (fun _ ↦ {v}) := by
  have he_fin : e.Finite := H.finite_of_mem_edgeSet hV he
  have h1 : 1 < e.ncard := by omega
  obtain ⟨u₀, w₀, hu₀, hw₀, huw⟩ := (Set.one_lt_ncard_iff he_fin).mp h1
  have hne : (e \ {v}).Nonempty := by
    by_cases huv : u₀ = v
    · exact ⟨w₀, hw₀, fun h ↦ huw (huv.trans h.symm)⟩
    · exact ⟨u₀, hu₀, huv⟩
  obtain ⟨w, hw⟩ := hne
  have hinc_eq : H.incEdges v = {e} := by
    rw [degree_def, Set.ncard_eq_one] at hdeg
    obtain ⟨f, hf⟩ := hdeg
    have hef : e = f := Set.mem_singleton_iff.mp (hf ▸ ⟨he, hv⟩)
    exact hf.trans (hef ▸ rfl)
  refine (isWeakCut_singleton_iff_not_isConnected hV hc he hv ⟨w, hw⟩).mpr ?_
  refine not_isConnected_divideEdge_singleton_of_deleteEdge hV he hv ⟨w, hw⟩ hw fun u hu hr ↦ ?_
  have hrel := hr.2.2
  rcases hrel.cases_tail with rfl | ⟨x, -, hadj⟩
  · exact hu.2 rfl
  · obtain ⟨f, ⟨hfE, hfe⟩, -, hvf⟩ := hadj
    have hfv : f ∈ H.incEdges v := ⟨hfE, hvf⟩
    rw [hinc_eq, Set.mem_singleton_iff] at hfv
    exact hfe hfv

/-- **Degree-one vertex-split strict energy drop**: if `H` is finite and connected, `e ∈ E(H)` has
`2 ≤ e.ncard`, and `v ∈ e` has degree `1`, then
`MultiHypergraph.energy (divideEdge H hV e (e \ {v}) {v}) < energy H`. -/
theorem divideEdge_singleton_energy_lt_of_degree_eq_one {H : Hypergraph V} (hV : V(H).Finite)
    (hc : H.IsConnected) {e : Set V} (he : e ∈ E(H)) {v : V} (hv : v ∈ e) (he2 : 2 ≤ e.ncard)
    (hdeg : H.degree v = 1) :
    MultiHypergraph.energy (divideEdge H hV e (e \ {v}) {v}) < energy H :=
  (isWeakCut_singleton_split_of_degree_eq_one hV hc he hv he2 hdeg).divideEdge_singleton_energy_lt
    hV

/-- In `figEx3Hypergraph`, dividing `{2, 3, 4, 5, 6, 7}` into `{2, 3, 4, 5}` and `{6, 7}` forms a
weak cut. -/
theorem isWeakCut_figEx3Hypergraph (hV : V(figEx3Hypergraph).Finite := Set.toFinite _) :
    IsWeakCut figEx3Hypergraph hV {{2, 3, 4, 5, 6, 7}}
      (fun _ ↦ {2, 3, 4, 5}) (fun _ ↦ {6, 7}) := by
  have hconn : figEx3Hypergraph.IsConnected := by
    refine ⟨⟨0, Set.mem_univ _⟩, fun u _ v _ ↦ ?_⟩
    have hto0 : ∀ x : Fin 10, figEx3Hypergraph.VertReachable x 0 := fun x ↦ by
      have ha : ∀ {a b : Fin 10} {f : Set (Fin 10)}, f ∈ E(figEx3Hypergraph) → a ∈ f → b ∈ f →
          figEx3Hypergraph.VertReachable a b := fun hf ha hb ↦ VertReachable.of_mem_edgeSet hf ha hb
      have h02 : figEx3Hypergraph.VertReachable 2 0 :=
        ha (by simp : ({0, 1, 2} : Set (Fin 10)) ∈ E(figEx3Hypergraph)) (by simp) (by simp)
      have h72 : figEx3Hypergraph.VertReachable 7 2 :=
        ha (by simp : ({2, 3, 4, 5, 6, 7} : Set (Fin 10)) ∈ E(figEx3Hypergraph)) (by simp) (by simp)
      fin_cases x
      · exact VertReachable.refl (Set.mem_univ _)
      · exact ha (by simp : ({0, 1, 2} : Set (Fin 10)) ∈ E(figEx3Hypergraph)) (by simp) (by simp)
      · exact h02
      · exact (ha (by simp : ({2, 3, 4, 5, 6, 7} : Set (Fin 10)) ∈ E(figEx3Hypergraph))
          (by simp) (by simp)).trans h02
      · exact (ha (by simp : ({2, 3, 4, 5, 6, 7} : Set (Fin 10)) ∈ E(figEx3Hypergraph))
          (by simp) (by simp)).trans h02
      · exact (ha (by simp : ({2, 3, 4, 5, 6, 7} : Set (Fin 10)) ∈ E(figEx3Hypergraph))
          (by simp) (by simp)).trans h02
      · exact (ha (by simp : ({2, 3, 4, 5, 6, 7} : Set (Fin 10)) ∈ E(figEx3Hypergraph))
          (by simp) (by simp)).trans h02
      · exact h72.trans h02
      · exact (ha (by simp : ({7, 8, 9} : Set (Fin 10)) ∈ E(figEx3Hypergraph))
          (by simp) (by simp)).trans (h72.trans h02)
      · exact (ha (by simp : ({7, 8, 9} : Set (Fin 10)) ∈ E(figEx3Hypergraph))
          (by simp) (by simp)).trans (h72.trans h02)
    exact (hto0 u).trans (hto0 v).symm
  have hdiv : IsEdgeSetDivision figEx3Hypergraph {{2, 3, 4, 5, 6, 7}}
      (fun _ ↦ {2, 3, 4, 5}) (fun _ ↦ {6, 7}) := by
    refine ⟨by simp, fun f hf ↦ ?_⟩
    rw [Set.mem_singleton_iff.mp hf]
    exact ⟨isSingleEdgeDivision_figEx3Hypergraph.2.1,
      isSingleEdgeDivision_figEx3Hypergraph.2.2.1,
      isSingleEdgeDivision_figEx3Hypergraph.2.2.2.1,
      isSingleEdgeDivision_figEx3Hypergraph.2.2.2.2⟩
  have hnot_conn : ¬ (divideEdges figEx3Hypergraph hV {{2, 3, 4, 5, 6, 7}}
      (fun _ ↦ {2, 3, 4, 5}) (fun _ ↦ {6, 7})).IsConnected := by
    let M := divideEdges figEx3Hypergraph hV {{2, 3, 4, 5, 6, 7}}
      (fun _ ↦ {2, 3, 4, 5}) (fun _ ↦ {6, 7})
    let S : Set (Fin 10) := {0, 1, 2, 3, 4, 5}
    have hclosed : ∀ ⦃x y : Fin 10⦄, M.Adj x y → x ∈ S → y ∈ S := by
      rintro x y ⟨z | z, hz, hx, hy⟩ hxS
      · have hzE : z ∈ E(figEx3Hypergraph) := (mem_divideEdges_edges_inl_iff hV).mp hz
        rcases hzE with rfl | rfl | rfl
        · have hy' : y ∈ ({0, 1, 2} : Set (Fin 10)) := by
            have h0 : ((M.inc (Sum.inl {0, 1, 2})) : Set (Fin 10)) = {0, 1, 2} :=
              coe_divideEdges_inc_inl_of_notMem hV (by simp) fun h ↦ by
                have := Set.ext_iff.mp (Set.mem_singleton_iff.mp h) 0; simp at this
            exact h0 ▸ Finset.mem_coe.mpr hy
          rcases hy' with rfl | rfl | rfl <;> simp [S]
        · have hy' : y ∈ ({2, 3, 4, 5} : Set (Fin 10)) := by
            have h0 : ((M.inc (Sum.inl {2, 3, 4, 5, 6, 7})) : Set (Fin 10)) = {2, 3, 4, 5} :=
              hdiv.coe_divideEdges_inc_inl_of_mem hV (Set.mem_singleton _)
            exact h0 ▸ Finset.mem_coe.mpr hy
          rcases hy' with rfl | rfl | rfl | rfl <;> simp [S]
        · have hx' : x ∈ ({7, 8, 9} : Set (Fin 10)) := by
            have h0 : ((M.inc (Sum.inl {7, 8, 9})) : Set (Fin 10)) = {7, 8, 9} :=
              coe_divideEdges_inc_inl_of_notMem hV (by simp) fun h ↦ by
                have := Set.ext_iff.mp (Set.mem_singleton_iff.mp h) 2; simp at this
            exact h0 ▸ Finset.mem_coe.mpr hx
          exfalso; rcases hx' with rfl | rfl | rfl <;> simp [S] at hxS
      · obtain ⟨-, hze⟩ := (mem_divideEdges_edges_inr_iff hV).mp hz
        rw [Set.mem_singleton_iff.mp hze] at hx
        have hx' : x ∈ ({6, 7} : Set (Fin 10)) := by
          have h0 : ((M.inc (Sum.inr {2, 3, 4, 5, 6, 7})) : Set (Fin 10)) = {6, 7} :=
            hdiv.coe_divideEdges_inc_inr_of_mem hV (Set.mem_singleton _)
          exact h0 ▸ Finset.mem_coe.mpr hx
        exfalso; rcases hx' with rfl | rfl <;> simp [S] at hxS
    intro hmc
    have hreach := hmc.2 (hV.mem_toFinset.mpr (Set.mem_univ (0 : Fin 10)))
      (hV.mem_toFinset.mpr (Set.mem_univ (6 : Fin 10)))
    have hstay : ∀ ⦃a b : Fin 10⦄, Relation.ReflTransGen M.Adj a b → a ∈ S → b ∈ S := by
      intro a b hr haS; induction hr with
      | refl => exact haS
      | tail _ hadj ih => exact hclosed hadj ih
    have h6S : (6 : Fin 10) ∈ S := hstay hreach.2.2 (by simp [S])
    simp [S] at h6S
  refine ⟨hconn, hdiv, hnot_conn, fun P hPF hPne q₁ q₂ _ ↦ ?_⟩
  have hP0 : P = ∅ := (Set.subset_singleton_iff_eq.mp hPF).resolve_right hPne
  subst hP0
  exact (divideEdges_empty_isConnected_iff figEx3Hypergraph hV q₁ q₂).mpr hconn

end Hypergraph

end WeakCuts

end Papers.arxiv_2106_07042
