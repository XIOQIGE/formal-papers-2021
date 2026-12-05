module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Denys Bulavka, Martin Tancer, Mykhaylo
   Tyomkyn, "Weak Saturation of Multipartite Hypergraphs", arXiv:2109.03703v1,
   https://arxiv.org/abs/2109.03703v1, DOI: https://doi.org/10.1007/s00493-023-00049-0. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_03703.ColorfulExterior
public import Mathlib.LinearAlgebra.Projection

import Papers.arxiv_2109_03703.UpperBound
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Algebraic Rank Bound, Interior-Product Element `g`, and Orthogonal Projection `Γ`

Formalization of Section 4 (`sec:lower`, lines 763–878) of `arXiv:2109.03703` under standard Lean
axioms: the edge span `spanKqn`, exterior support `extSupp`, rank lower bound (Lemma `l:rlboundd`),
contraction element `gElem` (Lemma `l:gsfZ`), full transversals `fullTransversals`, subspace `U`,
orthogonal complement `Y`, orthogonal projection `Γ`, and rank bound `e:rankGamma`.

## Main declarations

- `Papers.arxiv_2109_03703.spanKqn`, `spanKqn_le_exteriorPower`,
  `stdBasis_exteriorAlgebra_mem_spanKqn`, `finrank_spanKqn`,
  `exteriorAlgebra_mem_spanKqn_of_isColorfulBasis`
- `Papers.arxiv_2109_03703.extSupp`, `mem_extSupp_iff`, `extSupp_subset_of_mem_spanKqn`,
  `eq_sum_extSupp_of_mem_exteriorPower`
- `Papers.arxiv_2109_03703.finrank_range_le_wsatDirected`
- `Papers.arxiv_2109_03703.gElem`, `gElem_mem_exteriorPower`,
  `leftInteriorProduct_gElem_basis_eq_zero`, `euclidBilin_gElem_basis`
- `Papers.arxiv_2109_03703.fullTransversals`, `card_fullTransversals`,
  `leftInteriorProduct_gElem_mem_spanKqn`, `subspaceUAmbient`, `subspaceU`, `orthoComplU`,
  `isCompl_subspaceU_orthoComplU`, `orthoProjGamma`, `ker_orthoProjGamma`,
  `finrank_range_orthoProjGamma_ge`

## Source correspondence

- `main.tex` (`arXiv:2109.03703`, Section 4, lines 763–878):
  - `SPAN K^q_n` and `supp(m)` (lines 768–776): `spanKqn`, `finrank_spanKqn`, `extSupp`.
  - Lemma `l:rlboundd` (lines 778–799): `finrank_range_le_wsatDirected`.
  - Equation `e:defgs` and Lemma `l:gsfZ` (lines 808–844): `gElem`,
    `leftInteriorProduct_gElem_basis_eq_zero`, `euclidBilin_gElem_basis`.
  - Equation `e:defU`, projection `Γ`, and `e:rankGamma` (lines 847–877): `fullTransversals`,
    `card_fullTransversals`, `leftInteriorProduct_gElem_mem_spanKqn`, `subspaceU`, `orthoComplU`,
    `orthoProjGamma`, `finrank_range_orthoProjGamma_ge`.
-/

@[expose] public section

namespace Papers.arxiv_2109_03703

open Finset TauCeti TauCeti.UniformHypergraph

private lemma card_ofLexFinset {d : ℕ} {n : Fin d → ℕ} (S : Finset (LexPartiteVertex n)) :
    #(ofLexFinset S) = #S := by
  rw [← card_toLexFinset, toLexFinset_ofLexFinset]

/-! ### 1. The Edge Span `SPAN K^q_n` -/

section SpanKqn

/-- The subspace `SPAN K^q_n = span {e_T | T ∈ E(K^q_n)} ⊆ ⋀^q V` (`arXiv:2109.03703`,
Section 4, line 768). -/
noncomputable def spanKqn (q : ℕ) {d : ℕ} (n : Fin d → ℕ) :
    Submodule ℝ (_root_.ExteriorAlgebra ℝ (LexPartiteVertex n → ℝ)) :=
  Submodule.span ℝ {x | ∃ T ∈ (partiteComplete q n).edges,
    x = (stdBasis n).ExteriorAlgebra (toLexFinset T)}

/-- Definitional unfolding of `spanKqn`. -/
lemma spanKqn_def (q : ℕ) {d : ℕ} (n : Fin d → ℕ) :
    spanKqn q n = Submodule.span ℝ {x | ∃ T ∈ (partiteComplete q n).edges,
      x = (stdBasis n).ExteriorAlgebra (toLexFinset T)} := rfl

/-- `spanKqn q n` is contained in the `q`-th exterior power `⋀[ℝ]^q`. -/
theorem spanKqn_le_exteriorPower (q : ℕ) {d : ℕ} (n : Fin d → ℕ) :
    spanKqn q n ≤ ⋀[ℝ]^q (LexPartiteVertex n → ℝ) :=
  Submodule.span_le.mpr fun _ ⟨T, hT, h⟩ ↦ by
    have hcard : #(toLexFinset T) = q := by
      rw [card_toLexFinset, (partiteComplete q n).edge_card T hT]
    exact h ▸ hcard ▸ (stdBasis n).exteriorAlgebra_mem_exteriorPower (toLexFinset T)

/-- Every standard exterior basis element indexed by a hyperedge of `partiteComplete q n` belongs
to `spanKqn q n`. -/
theorem stdBasis_exteriorAlgebra_mem_spanKqn {q d : ℕ} {n : Fin d → ℕ}
    {T : Finset (PartiteVertex n)} (hT : T ∈ (partiteComplete q n).edges) :
    (stdBasis n).ExteriorAlgebra (toLexFinset T) ∈ spanKqn q n :=
  Submodule.subset_span ⟨T, hT, rfl⟩

/-- `spanKqn q n` is finite-dimensional over `ℝ`. -/
lemma finite_spanKqn (q : ℕ) {d : ℕ} (n : Fin d → ℕ) : Module.Finite ℝ (spanKqn q n) :=
  Module.Finite.span_of_finite ℝ <|
    (Set.finite_range fun T : (partiteComplete q n).edges ↦
      (stdBasis n).ExteriorAlgebra (toLexFinset T.1)).subset fun _ ⟨T, hT, h⟩ ↦ ⟨⟨T, hT⟩, h.symm⟩

/-- The dimension of `spanKqn q n` equals `elemSymSum q n`. -/
theorem finrank_spanKqn (q : ℕ) {d : ℕ} (n : Fin d → ℕ) :
    Module.finrank ℝ (spanKqn q n) = elemSymSum q n := by
  let v : {T // T ∈ (partiteComplete q n).edges} →
      _root_.ExteriorAlgebra ℝ (LexPartiteVertex n → ℝ) :=
    fun T ↦ (stdBasis n).ExteriorAlgebra (toLexFinset T.1)
  have hv_lin : LinearIndependent ℝ v :=
    (stdBasis n).ExteriorAlgebra.linearIndependent.comp
      (fun T : {T // T ∈ (partiteComplete q n).edges} ↦ toLexFinset T.1)
      (toLexFinset_injective.comp Subtype.val_injective)
  have hrange : Set.range v =
      {x | ∃ T ∈ (partiteComplete q n).edges,
        x = (stdBasis n).ExteriorAlgebra (toLexFinset T)} := by
    ext x; simp only [Set.mem_range, Set.mem_ofPred_eq, Subtype.exists, v]
    exact ⟨fun ⟨T, hT, hx⟩ ↦ ⟨T, hT, hx.symm⟩, fun ⟨T, hT, hx⟩ ↦ ⟨T, hT, hx.symm⟩⟩
  rw [spanKqn_def, ← hrange, finrank_span_eq_card hv_lin, Fintype.card_coe,
    card_edges_partiteComplete_eq_elemSymSum]

private lemma unit_zsmul_mem {M : Type*} [AddCommGroup M] [Module ℝ M] (S : Submodule ℝ M)
    (ε : ℤˣ) {x : M} (hx : x ∈ S) : (ε : ℤ) • x ∈ S := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · simpa using hx
  · simpa using S.neg_mem hx

private lemma mul_mem_span_of_mem_span {A : Type*} [Ring A] [Algebra ℝ A] {S₁ S₂ : Set A}
    {T : Submodule ℝ A} (h : ∀ a ∈ S₁, ∀ b ∈ S₂, a * b ∈ T) {x y : A}
    (hx : x ∈ Submodule.span ℝ S₁) (hy : y ∈ Submodule.span ℝ S₂) : x * y ∈ T := by
  refine Submodule.span_induction (p := fun u _ ↦ u * y ∈ T) (fun a ha ↦ ?_)
    (by rw [zero_mul]; exact T.zero_mem)
    (fun _ _ _ _ h1 h2 ↦ by rw [add_mul]; exact T.add_mem h1 h2)
    (fun c _ _ h1 ↦ by rw [smul_mul_assoc]; exact T.smul_mem c h1) hx
  exact Submodule.span_induction (p := fun v _ ↦ a * v ∈ T) (fun b hb ↦ h a ha b hb)
    (by rw [mul_zero]; exact T.zero_mem)
    (fun _ _ _ _ h1 h2 ↦ by rw [mul_add]; exact T.add_mem h1 h2)
    (fun c _ _ h1 ↦ by rw [mul_smul_comm]; exact T.smul_mem c h1) hy

private lemma exteriorAlgebra_mem_blockSpan_of_isColorfulBasis {d : ℕ} {n : Fin d → ℕ}
    {f : Module.Basis (LexPartiteVertex n) ℝ (LexPartiteVertex n → ℝ)}
    (hf : IsColorfulBasis n f) :
    ∀ S : Finset (LexPartiteVertex n),
      Set.InjOn (fun v : LexPartiteVertex n ↦ (ofLex v).1) (S : Set (LexPartiteVertex n)) →
      f.ExteriorAlgebra S ∈ Submodule.span ℝ
        {x | ∃ U : Finset (LexPartiteVertex n),
          U.image (fun v ↦ (ofLex v).1) = S.image (fun v ↦ (ofLex v).1) ∧
          Set.InjOn (fun v ↦ (ofLex v).1) (U : Set (LexPartiteVertex n)) ∧
          x = (stdBasis n).ExteriorAlgebra U} := by
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro _; rw [f.exteriorAlgebra_empty]
    exact Submodule.subset_span ⟨∅, rfl, by simp, (stdBasis n).exteriorAlgebra_empty.symm⟩
  | @insert a S' ha ih =>
    intro hinj
    have ha_part : (ofLex a).1 ∉ S'.image (fun v ↦ (ofLex v).1) := fun hmem ↦ by
      rcases mem_image.mp hmem with ⟨b, hb, hba⟩
      exact ha (hinj (by simp) (by simp [hb]) hba.symm ▸ hb)
    have hfa : f.ExteriorAlgebra (insert a S') =
        (Finset.crossSign {a} S' : ℤ) • (f.ExteriorAlgebra {a} * f.ExteriorAlgebra S') := by
      rw [f.exteriorAlgebra_mul_exteriorAlgebra_of_disjoint (by simp [ha]), singleton_union,
        smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul]; rfl
    rw [hfa]
    have h1 : f.ExteriorAlgebra {a} ∈ colorfulPower n (ofLex a).1 1 := by
      simpa using exteriorAlgebra_mem_colorfulPower_of_isColorfulBasis hf
        (singleton_subset_iff.mpr (mem_blockSet_iff.mpr rfl : a ∈ blockSet n (ofLex a).1))
    refine unit_zsmul_mem _ _ (mul_mem_span_of_mem_span ?_ h1 (ih (hinj.mono (by simp))))
    rintro _ ⟨W, hWsub, hWcard, rfl⟩ _ ⟨U, hUimg, hUinj, rfl⟩
    rcases card_eq_one.mp hWcard with ⟨w, rfl⟩
    have hw_part : (ofLex w).1 = (ofLex a).1 := mem_blockSet_iff.mp (hWsub (mem_singleton_self w))
    have hwU : w ∉ U := fun hw ↦ ha_part (hUimg ▸ mem_image.mpr ⟨w, hw, hw_part⟩)
    rw [(stdBasis n).exteriorAlgebra_mul_exteriorAlgebra_of_disjoint (by simp [hwU]),
      singleton_union]
    refine unit_zsmul_mem _ _ (Submodule.subset_span ⟨insert w U,
      by rw [image_insert, image_insert, hw_part, hUimg], fun u hu v hv huv ↦ ?_, rfl⟩)
    rcases mem_insert.mp hu with rfl | huU <;> rcases mem_insert.mp hv with rfl | hvU
    · rfl
    · exact absurd (hUimg ▸ mem_image.mpr ⟨v, hvU, huv.symm.trans hw_part⟩) ha_part
    · exact absurd (hUimg ▸ mem_image.mpr ⟨u, huU, huv.trans hw_part⟩) ha_part
    · exact hUinj huU hvU huv

/-- Every colorful exterior basis element `f.ExteriorAlgebra (toLexFinset T)` indexed by a
hyperedge `T ∈ (partiteComplete q n).edges` lies in `spanKqn q n`. -/
theorem exteriorAlgebra_mem_spanKqn_of_isColorfulBasis {q d : ℕ} {n : Fin d → ℕ}
    {f : Module.Basis (LexPartiteVertex n) ℝ (LexPartiteVertex n → ℝ)}
    (hf : IsColorfulBasis n f) {T : Finset (PartiteVertex n)}
    (hT : T ∈ (partiteComplete q n).edges) :
    f.ExteriorAlgebra (toLexFinset T) ∈ spanKqn q n := by
  rcases mem_edges_partiteComplete_iff_injOn.mp hT with ⟨hTcard, hTinj⟩
  have hSinj : Set.InjOn (fun v : LexPartiteVertex n ↦ (ofLex v).1)
      ((toLexFinset T : Finset (LexPartiteVertex n)) : Set (LexPartiteVertex n)) :=
    fun _ hu _ hv huv ↦ ofLex.injective (hTinj (mem_toLexFinset.mp hu) (mem_toLexFinset.mp hv) huv)
  refine Submodule.span_le.mpr ?_ (exteriorAlgebra_mem_blockSpan_of_isColorfulBasis hf _ hSinj)
  rintro _ ⟨U, hUimg, hUinj, rfl⟩
  have hUcard : #U = q := by
    rw [← card_image_of_injOn hUinj, hUimg, card_image_of_injOn hSinj, card_toLexFinset, hTcard]
  have hE : ofLexFinset U ∈ (partiteComplete q n).edges :=
    mem_edges_partiteComplete_iff_injOn.mpr ⟨by rw [card_ofLexFinset, hUcard],
      fun _ hu _ hv huv ↦ toLex.injective
        (hUinj (mem_ofLexFinset.mp hu) (mem_ofLexFinset.mp hv) huv)⟩
  simpa [toLexFinset_ofLexFinset] using stdBasis_exteriorAlgebra_mem_spanKqn hE

end SpanKqn

/-! ### 2. Exterior Support `supp(m)` -/

section ExtSupp

/-- The **support** `supp(m) = {S ∈ binom(N, k) | ⟨e_S, m⟩ ≠ 0}` of a multivector `m` in degree `k`
(`arXiv:2109.03703`, Section 4, line 775). -/
noncomputable def extSupp {d : ℕ} (n : Fin d → ℕ) (k : ℕ)
    (m : _root_.ExteriorAlgebra ℝ (LexPartiteVertex n → ℝ)) :
    Finset (Finset (PartiteVertex n)) :=
  @Finset.filter _ (fun S ↦
    (euclidBilin n).exteriorAlgebra ((stdBasis n).ExteriorAlgebra (toLexFinset S)) m ≠ 0)
    (Classical.decPred _) ((univ : Finset (PartiteVertex n)).powersetCard k)

/-- Definitional unfolding of `extSupp`. -/
lemma extSupp_def {d : ℕ} (n : Fin d → ℕ) (k : ℕ)
    (m : _root_.ExteriorAlgebra ℝ (LexPartiteVertex n → ℝ)) :
    extSupp n k m = @Finset.filter _ (fun S ↦
      (euclidBilin n).exteriorAlgebra ((stdBasis n).ExteriorAlgebra (toLexFinset S)) m ≠ 0)
      (Classical.decPred _) ((univ : Finset (PartiteVertex n)).powersetCard k) := rfl

/-- Membership characterization of `extSupp n k m`. -/
@[simp, grind =]
lemma mem_extSupp_iff {d : ℕ} {n : Fin d → ℕ} {k : ℕ}
    {m : _root_.ExteriorAlgebra ℝ (LexPartiteVertex n → ℝ)} {S : Finset (PartiteVertex n)} :
    S ∈ extSupp n k m ↔
      #S = k ∧
        (euclidBilin n).exteriorAlgebra ((stdBasis n).ExteriorAlgebra (toLexFinset S)) m ≠ 0 := by
  simp [extSupp_def]

/-- Every element of `spanKqn q n` has degree-`q` support contained in
`(partiteComplete q n).edges`. -/
theorem extSupp_subset_of_mem_spanKqn {q d : ℕ} {n : Fin d → ℕ}
    {m : _root_.ExteriorAlgebra ℝ (LexPartiteVertex n → ℝ)} (hm : m ∈ spanKqn q n) :
    extSupp n q m ⊆ (partiteComplete q n).edges := by
  intro S hS; by_contra hSnot
  have hzero : (euclidBilin n).exteriorAlgebra ((stdBasis n).ExteriorAlgebra (toLexFinset S)) m =
      0 := by
    refine Submodule.span_induction
      (p := fun y _ ↦
        (euclidBilin n).exteriorAlgebra ((stdBasis n).ExteriorAlgebra (toLexFinset S)) y = 0)
      ?_ (by simp) (fun _ _ _ _ ha hb ↦ by simp [ha, hb]) (fun _ _ _ ha ↦ by simp [ha]) hm
    rintro _ ⟨T, hT, rfl⟩
    rw [(euclidBilin n).exteriorAlgebra_basis_of_orthonormal (stdBasis n) (euclidBilin_stdBasis n)]
    exact ite_eq_right fun hEq ↦ hSnot ((toLexFinset_injective hEq : S = T) ▸ hT)
  exact (mem_extSupp_iff.mp hS).2 hzero

/-- Support-restricted standard exterior basis expansion of a homogeneous element `m ∈ ⋀[ℝ]^k`. -/
theorem eq_sum_extSupp_of_mem_exteriorPower {d : ℕ} {n : Fin d → ℕ} {k : ℕ}
    {m : _root_.ExteriorAlgebra ℝ (LexPartiteVertex n → ℝ)}
    (hm : m ∈ ⋀[ℝ]^k (LexPartiteVertex n → ℝ)) :
    m = ∑ S ∈ extSupp n k m,
      (euclidBilin n).exteriorAlgebra ((stdBasis n).ExteriorAlgebra (toLexFinset S)) m •
        (stdBasis n).ExteriorAlgebra (toLexFinset S) := by
  conv_lhs =>
    rw [(euclidBilin n).eq_sum_exteriorAlgebra_basis_of_orthonormal_powersetCard (stdBasis n)
      (euclidBilin_stdBasis n) hm]
  have hbij : ∑ T ∈ (univ : Finset (LexPartiteVertex n)).powersetCard k,
        (euclidBilin n).exteriorAlgebra ((stdBasis n).ExteriorAlgebra T) m •
          (stdBasis n).ExteriorAlgebra T =
      ∑ S ∈ (univ : Finset (PartiteVertex n)).powersetCard k,
        (euclidBilin n).exteriorAlgebra ((stdBasis n).ExteriorAlgebra (toLexFinset S)) m •
          (stdBasis n).ExteriorAlgebra (toLexFinset S) :=
    (Finset.sum_bij (fun S _ ↦ toLexFinset S)
      (fun S hS ↦ mem_powersetCard.mpr ⟨subset_univ _,
        by rw [card_toLexFinset, (mem_powersetCard.mp hS).2]⟩)
      (fun _ _ _ _ h ↦ toLexFinset_injective h)
      (fun T hT ↦ ⟨ofLexFinset T, mem_powersetCard.mpr ⟨subset_univ _,
        by rw [card_ofLexFinset, (mem_powersetCard.mp hT).2]⟩, toLexFinset_ofLexFinset T⟩)
      (fun _ _ ↦ rfl)).symm
  rw [hbij]; symm
  refine Finset.sum_subset (fun S hS ↦ mem_powersetCard.mpr ⟨subset_univ _,
      (mem_extSupp_iff.mp hS).1⟩) fun S hS hSnot ↦ ?_
  rw [show (euclidBilin n).exteriorAlgebra ((stdBasis n).ExteriorAlgebra (toLexFinset S)) m = 0 from
    by_contra fun hne ↦ hSnot (mem_extSupp_iff.mpr ⟨(mem_powersetCard.mp hS).2, hne⟩), zero_smul]

end ExtSupp

/-! ### 3. Algebraic Rank Lower Bound (Lemma `l:rlboundd`) -/

section RankLowerBound

private lemma finrank_span_setOf_le {α M : Type*} [AddCommGroup M] [Module ℝ M]
    (t : Finset α) (g : ∀ a ∈ t, M) :
    Module.Finite ℝ (Submodule.span ℝ {y : M | ∃ a, ∃ ha : a ∈ t, y = g a ha}) ∧
      Module.finrank ℝ (Submodule.span ℝ {y : M | ∃ a, ∃ ha : a ∈ t, y = g a ha}) ≤ #t := by
  classical
  let s : Finset M := t.attach.image fun a ↦ g a.1 a.2
  have hs : (s : Set M) = {y : M | ∃ a, ∃ ha : a ∈ t, y = g a ha} := by
    ext y
    simp only [s, mem_coe, mem_image, mem_attach, true_and, Subtype.exists, Set.mem_ofPred_eq]
    exact ⟨fun ⟨a, ha, h⟩ ↦ ⟨a, ha, h.symm⟩, fun ⟨a, ha, h⟩ ↦ ⟨a, ha, h.symm⟩⟩
  rw [← hs]
  refine ⟨Module.Finite.span_of_finite ℝ s.finite_toSet, ?_⟩
  calc Module.finrank ℝ (Submodule.span ℝ (s : Set M))
      ≤ (s : Set M).toFinset.card := finrank_span_le_card (s : Set M)
    _ = #s := by simp
    _ ≤ #t.attach := card_image_le
    _ = #t := card_attach

private noncomputable def edgeSpanImg {q d : ℕ} {n : Fin d → ℕ} {Y : Type*} [AddCommGroup Y]
    [Module ℝ Y] (Γ : spanKqn q n →ₗ[ℝ] Y) (G : UniformHypergraph q (PartiteVertex n))
    (hG : G.edges ⊆ (partiteComplete q n).edges) : Submodule ℝ Y :=
  Submodule.span ℝ {y | ∃ T, ∃ hT : T ∈ G.edges,
    y = Γ ⟨(stdBasis n).ExteriorAlgebra (toLexFinset T),
      stdBasis_exteriorAlgebra_mem_spanKqn (hG hT)⟩}

private lemma spanKqn_eq_sum_extSupp {q d : ℕ} {n : Fin d → ℕ} (x : spanKqn q n) :
    x = ∑ S ∈ (extSupp n q x.1).attach,
      (euclidBilin n).exteriorAlgebra ((stdBasis n).ExteriorAlgebra (toLexFinset S.1)) x.1 •
        (⟨(stdBasis n).ExteriorAlgebra (toLexFinset S.1),
          stdBasis_exteriorAlgebra_mem_spanKqn (extSupp_subset_of_mem_spanKqn x.2 S.2)⟩ :
          spanKqn q n) := by
  apply Subtype.ext; rw [Submodule.coe_sum]; simp_rw [Submodule.coe_smul_of_tower]
  rw [Finset.sum_attach (extSupp n q x.1) fun S ↦
    (euclidBilin n).exteriorAlgebra ((stdBasis n).ExteriorAlgebra (toLexFinset S)) x.1 •
      (stdBasis n).ExteriorAlgebra (toLexFinset S)]
  exact eq_sum_extSupp_of_mem_exteriorPower (spanKqn_le_exteriorPower q n x.2)

private lemma edgeSpanImg_le_of_directedSaturatingList {q d : ℕ} {n r : Fin d → ℕ} {Y : Type*}
    [AddCommGroup Y] [Module ℝ Y] (Γ : spanKqn q n →ₗ[ℝ] Y)
    (hker : ∀ R : Finset (PartiteVertex n), HasFiberSizes n R r →
      ∃ m : spanKqn q n, Γ m = 0 ∧ extSupp n q m.1 = ((partiteComplete q n).induce R).edges)
    {seq : List (Finset (PartiteVertex n))} :
    ∀ {G : UniformHypergraph q (PartiteVertex n)} (hG : G.edges ⊆ (partiteComplete q n).edges),
      (∀ e ∈ seq, e ∈ (partiteComplete q n).edges) →
      DirectedSaturatingList q n r G seq →
      ∀ T ∈ G.edges ∪ seq.toFinset, ∀ hTK : T ∈ (partiteComplete q n).edges,
        Γ ⟨(stdBasis n).ExteriorAlgebra (toLexFinset T),
          stdBasis_exteriorAlgebra_mem_spanKqn hTK⟩ ∈ edgeSpanImg Γ G hG := by
  induction seq with
  | nil => exact fun hG _ _ T hT _ ↦ Submodule.subset_span ⟨T, by simpa using hT, rfl⟩
  | cons e tail ih =>
    intro G hG hseqK hseq
    rcases directedSaturatingList_cons_iff.mp hseq with
      ⟨he_card, ⟨f, hf, ⟨e₀, he₀, hfe₀⟩, hfib⟩, htail⟩
    have heK : e ∈ (partiteComplete q n).edges := hseqK e (by simp)
    let G' := directedAddEdge G e he_card
    have hG' : G'.edges ⊆ (partiteComplete q n).edges := insert_subset heK hG
    obtain ⟨m, hm_ker, hm_supp⟩ := hker (univ.image f) hfib
    have hind_eq := (induced_edges_eq_image_of_isEmbed_hasFiberSizes hG' hf hfib).symm
    have he_ind : e ∈ ((partiteComplete q n).induce (univ.image f)).edges :=
      hind_eq ▸ mem_image.mpr ⟨e₀, he₀, hfe₀⟩
    have hind_sub : ((partiteComplete q n).induce (univ.image f)).edges ⊆ insert e G.edges :=
      fun _ hT ↦ by
        rcases mem_image.mp (hind_eq ▸ hT) with ⟨e', he', rfl⟩
        exact (isEmbed_iff.mp hf).2.image_mem he'
    let c : Finset (PartiteVertex n) → ℝ := fun T ↦
      (euclidBilin n).exteriorAlgebra ((stdBasis n).ExteriorAlgebra (toLexFinset T)) m.1
    let term : {T // T ∈ extSupp n q m.1} → Y := fun T ↦
      c T.1 • Γ ⟨(stdBasis n).ExteriorAlgebra (toLexFinset T.1),
        stdBasis_exteriorAlgebra_mem_spanKqn (extSupp_subset_of_mem_spanKqn m.2 T.2)⟩
    let eSub : {T // T ∈ extSupp n q m.1} := ⟨e, hm_supp ▸ he_ind⟩
    have hsum_zero : ∑ T ∈ (extSupp n q m.1).attach, term T = 0 := by
      have h := congrArg Γ (spanKqn_eq_sum_extSupp m)
      rw [hm_ker, map_sum] at h; simp_rw [map_smul] at h; exact h.symm
    have hsplit : term eSub + ∑ T ∈ (extSupp n q m.1).attach.erase eSub, term T = 0 :=
      (Finset.add_sum_erase _ _ (mem_attach _ eSub)).trans hsum_zero
    have hrest_mem : ∑ T ∈ (extSupp n q m.1).attach.erase eSub, term T ∈ edgeSpanImg Γ G hG :=
      Submodule.sum_mem _ fun T hT ↦ Submodule.smul_mem _ _ <| Submodule.subset_span
        ⟨T.1, (mem_insert.mp (hind_sub (hm_supp ▸ T.2))).resolve_left
          fun hEq ↦ (mem_erase.mp hT).1 (Subtype.ext hEq), rfl⟩
    have he_mem : Γ ⟨(stdBasis n).ExteriorAlgebra (toLexFinset e),
        stdBasis_exteriorAlgebra_mem_spanKqn heK⟩ ∈ edgeSpanImg Γ G hG := by
      have hce_ne : c e ≠ 0 := (mem_extSupp_iff.mp (hm_supp ▸ he_ind)).2
      have hinv : Γ ⟨(stdBasis n).ExteriorAlgebra (toLexFinset e),
            stdBasis_exteriorAlgebra_mem_spanKqn heK⟩ =
          (c e)⁻¹ • -(∑ T ∈ (extSupp n q m.1).attach.erase eSub, term T) := by
        rw [← eq_neg_of_add_eq_zero_left hsplit]; change _ = (c e)⁻¹ • (c e • _)
        rw [smul_smul, inv_mul_cancel₀ hce_ne, one_smul]
      rw [hinv]; exact Submodule.smul_mem _ _ (Submodule.neg_mem _ hrest_mem)
    have hspan_le : edgeSpanImg Γ G' hG' ≤ edgeSpanImg Γ G hG :=
      Submodule.span_le.mpr fun _ ⟨T, hT, hEq⟩ ↦ hEq ▸ (mem_insert.mp hT).elim
        (fun h ↦ h ▸ he_mem) (fun h ↦ Submodule.subset_span ⟨T, h, rfl⟩)
    intro T hT hTK
    exact hspan_le (ih hG' (fun x hx ↦ hseqK x (by simp [hx])) htail T
      (by simpa [G', List.toFinset_cons, insert_union, union_insert] using hT) hTK)

/-- **Lemma `l:rlboundd`** (`arXiv:2109.03703`, Section 4, lines 778–799): if a linear map
`Γ : spanKqn q n →ₗ[ℝ] Y` admits for every vertex subset `R` with fiber sizes `r` a kernel element
`m ∈ ker Γ` whose support equals `((partiteComplete q n).induce R).edges`, then
`Module.finrank ℝ (LinearMap.range Γ) ≤ wsatDirected q n r`. -/
theorem finrank_range_le_wsatDirected {q d : ℕ} {n r : Fin d → ℕ} {Y : Type*}
    [AddCommGroup Y] [Module ℝ Y] (Γ : spanKqn q n →ₗ[ℝ] Y)
    (hker : ∀ R : Finset (PartiteVertex n), HasFiberSizes n R r →
      ∃ m : spanKqn q n, Γ m = 0 ∧ extSupp n q m.1 = ((partiteComplete q n).induce R).edges) :
    Module.finrank ℝ (LinearMap.range Γ) ≤ wsatDirected q n r := by
  rw [le_wsatDirected_iff]
  intro G ⟨hGF, seq, _, htoFin, hseq⟩
  have hseqK : ∀ e ∈ seq, e ∈ (partiteComplete q n).edges := fun e he ↦
    (mem_sdiff.mp (htoFin ▸ List.mem_toFinset.mpr he)).1
  have hunion : G.edges ∪ seq.toFinset = (partiteComplete q n).edges := by
    rw [htoFin, union_sdiff_of_subset hGF]
  have hle : LinearMap.range Γ ≤ edgeSpanImg Γ G hGF := by
    rintro _ ⟨x, rfl⟩
    rw [spanKqn_eq_sum_extSupp x, map_sum]
    exact Submodule.sum_mem _ fun S _ ↦ by
      rw [map_smul]
      exact Submodule.smul_mem _ _ (edgeSpanImg_le_of_directedSaturatingList Γ hker hGF hseqK hseq
        S.1 (hunion ▸ extSupp_subset_of_mem_spanKqn x.2 S.2)
        (extSupp_subset_of_mem_spanKqn x.2 S.2))
  have ⟨hfin, hcard⟩ := finrank_span_setOf_le G.edges fun T hT ↦
    Γ ⟨(stdBasis n).ExteriorAlgebra (toLexFinset T),
      stdBasis_exteriorAlgebra_mem_spanKqn (hGF hT)⟩
  have : Module.Finite ℝ (edgeSpanImg Γ G hGF) := hfin
  exact (Submodule.finrank_mono hle).trans hcard

end RankLowerBound

/-! ### 4. Contraction Element `g` and Lemma `l:gsfZ` -/

section ElementG

/-- The homogeneous degree-`s` multivector `g = ∑_{T ∈ binom(W, s)} f_T` (`arXiv:2109.03703`,
Equation `e:defgs`, lines 808–811). -/
noncomputable def gElem {d : ℕ} {n : Fin d → ℕ}
    (f : Module.Basis (LexPartiteVertex n) ℝ (LexPartiteVertex n → ℝ))
    (W : Finset (LexPartiteVertex n)) (s : ℕ) :
    _root_.ExteriorAlgebra ℝ (LexPartiteVertex n → ℝ) :=
  ∑ T ∈ W.powersetCard s, f.ExteriorAlgebra T

/-- Definitional unfolding of `gElem`. -/
lemma gElem_def {d : ℕ} {n : Fin d → ℕ}
    (f : Module.Basis (LexPartiteVertex n) ℝ (LexPartiteVertex n → ℝ))
    (W : Finset (LexPartiteVertex n)) (s : ℕ) :
    gElem f W s = ∑ T ∈ W.powersetCard s, f.ExteriorAlgebra T := rfl

/-- `gElem f W s` lies in the `s`-th exterior power `⋀[ℝ]^s`. -/
theorem gElem_mem_exteriorPower {d : ℕ} {n : Fin d → ℕ}
    (f : Module.Basis (LexPartiteVertex n) ℝ (LexPartiteVertex n → ℝ))
    (W : Finset (LexPartiteVertex n)) (s : ℕ) :
    gElem f W s ∈ ⋀[ℝ]^s (LexPartiteVertex n → ℝ) :=
  Submodule.sum_mem _ fun T hT ↦ (mem_powersetCard.mp hT).2 ▸ f.exteriorAlgebra_mem_exteriorPower T

/-- **Lemma `l:gsfZ` (i)** (`arXiv:2109.03703`, Section 4, line 818): if `f` is orthonormal with
respect to `euclidBilin n` and `#(Z ∩ W) < s`, then `g ⨼ f_Z = 0`. -/
theorem leftInteriorProduct_gElem_basis_eq_zero {d : ℕ} {n : Fin d → ℕ}
    {f : Module.Basis (LexPartiteVertex n) ℝ (LexPartiteVertex n → ℝ)}
    (hf_orth : ∀ u v, euclidBilin n (f u) (f v) = if u = v then 1 else 0)
    {W Z : Finset (LexPartiteVertex n)} {s : ℕ} (hZW : #(Z ∩ W) < s) :
    (euclidBilin n).leftInteriorProduct (bijective_euclidBilin n) (isSymm_euclidBilin n)
      (gElem f W s) (f.ExteriorAlgebra Z) = 0 := by
  rw [gElem_def, map_sum, LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun T hT ↦ ?_
  rw [(euclidBilin n).leftInteriorProduct_basis_basis (bijective_euclidBilin n)
    (isSymm_euclidBilin n) f hf_orth]
  refine ite_eq_right fun hTZ ↦ ?_
  rcases mem_powersetCard.mp hT with ⟨hTW, hTcard⟩
  have hle : s ≤ #(Z ∩ W) := hTcard ▸ card_le_card (subset_inter hTZ hTW)
  omega

/-- **Lemma `l:gsfZ` (ii)** (`arXiv:2109.03703`, Section 4, lines 819–820): if `f` is orthonormal
with respect to `euclidBilin n` and `#Z = s`, then `⟨g, f_Z⟩` equals `1` if `Z ⊆ W` and `0`
otherwise. -/
theorem euclidBilin_gElem_basis {d : ℕ} {n : Fin d → ℕ}
    {f : Module.Basis (LexPartiteVertex n) ℝ (LexPartiteVertex n → ℝ)}
    (hf_orth : ∀ u v, euclidBilin n (f u) (f v) = if u = v then 1 else 0)
    {W Z : Finset (LexPartiteVertex n)} {s : ℕ} (hZs : #Z = s) :
    (euclidBilin n).exteriorAlgebra (gElem f W s) (f.ExteriorAlgebra Z) =
      if Z ⊆ W then 1 else 0 := by
  rw [gElem_def, map_sum, LinearMap.sum_apply]
  simp_rw [(euclidBilin n).exteriorAlgebra_basis_of_orthonormal f hf_orth]
  split_ifs with hZW
  · rw [Finset.sum_eq_single Z (fun _ _ hTZ ↦ by simp [hTZ])
      (fun h ↦ (h (mem_powersetCard.mpr ⟨hZW, hZs⟩)).elim)]
    simp
  · refine Finset.sum_eq_zero fun T hT ↦ ?_
    have hTZ : T ≠ Z := fun h ↦ hZW (h ▸ (mem_powersetCard.mp hT).1)
    simp [hTZ]

end ElementG

/-! ### 5. Full Transversals, Subspace `U`, Projection `Γ`, and Rank Bound (`e:rankGamma`) -/

section SubspaceUAndProjection

/-- The family `{T ∈ E(K^d[N \ J]) | |T ∩ W| ≥ s}` of full `d`-transversals disjoint from `J`
meeting `W` in at least `s` vertices (`arXiv:2109.03703`, Equation `e:defU`, line 849). -/
def fullTransversals {d : ℕ} (n : Fin d → ℕ) (J W : Finset (LexPartiteVertex n)) (s : ℕ) :
    Finset (Finset (LexPartiteVertex n)) :=
  ((partiteComplete d n).edges.image toLexFinset).filter fun T ↦ Disjoint T J ∧ s ≤ #(T ∩ W)

/-- Definitional unfolding of `fullTransversals`. -/
lemma fullTransversals_def {d : ℕ} (n : Fin d → ℕ) (J W : Finset (LexPartiteVertex n)) (s : ℕ) :
    fullTransversals n J W s =
      ((partiteComplete d n).edges.image toLexFinset).filter fun T ↦
        Disjoint T J ∧ s ≤ #(T ∩ W) := rfl

/-- Characterization of full `d`-transversals in `LexPartiteVertex n`: `T` is the image of an edge
of `partiteComplete d n` iff `T` meets every block `blockSet n i` in exactly one vertex. -/
theorem mem_image_toLexFinset_partiteComplete_d_iff {d : ℕ} {n : Fin d → ℕ}
    {T : Finset (LexPartiteVertex n)} :
    T ∈ (partiteComplete d n).edges.image toLexFinset ↔ ∀ i : Fin d, #(T ∩ blockSet n i) = 1 := by
  have hcard_inter : ∀ (E : Finset (PartiteVertex n)) (i : Fin d),
      #(toLexFinset E ∩ blockSet n i) = #(E.filter fun v ↦ v.1 = i) := fun E i ↦ by
    rw [show toLexFinset E ∩ blockSet n i = toLexFinset (E.filter fun v ↦ v.1 = i) by
      ext v; simp [mem_blockSet_iff], card_toLexFinset]
  constructor
  · intro hT
    rcases mem_image.mp hT with ⟨E, hE, rfl⟩
    rcases mem_edges_partiteComplete_iff.mp hE with ⟨hEcard, hEfib⟩
    have hsum : ∑ i ∈ (univ : Finset (Fin d)), #(E.filter fun v ↦ v.1 = i) =
        ∑ _i ∈ (univ : Finset (Fin d)), 1 := by
      rw [← card_eq_sum_card_fiberwise (f := Sigma.fst) (t := univ) (fun _ _ ↦ mem_univ _),
        hEcard, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    intro i; rw [hcard_inter]; by_contra hne
    exact ne_of_lt (sum_lt_sum (fun j _ ↦ hEfib j) ⟨i, mem_univ i, lt_of_le_of_ne (hEfib i) hne⟩)
      hsum
  · intro hT
    refine mem_image.mpr ⟨ofLexFinset T, mem_edges_partiteComplete_iff.mpr ?_,
      toLexFinset_ofLexFinset T⟩
    have hfib : ∀ i : Fin d, #((ofLexFinset T).filter fun v ↦ v.1 = i) = 1 := fun i ↦ by
      rw [← hcard_inter, toLexFinset_ofLexFinset, hT i]
    refine ⟨?_, fun i ↦ (hfib i).le⟩
    rw [card_eq_sum_card_fiberwise (f := Sigma.fst) (t := univ) (fun _ _ ↦ mem_univ _)]
    simp [hfib]

/-- Membership characterization of `fullTransversals`. -/
@[simp, grind =]
lemma mem_fullTransversals_iff {d : ℕ} {n : Fin d → ℕ} {J W T : Finset (LexPartiteVertex n)}
    {s : ℕ} :
    T ∈ fullTransversals n J W s ↔
      (∀ i : Fin d, #(T ∩ blockSet n i) = 1) ∧ Disjoint T J ∧ s ≤ #(T ∩ W) := by
  rw [fullTransversals_def, mem_filter, mem_image_toLexFinset_partiteComplete_d_iff]

/-- Every full `d`-transversal has cardinality `d`. -/
lemma card_eq_of_forall_inter_blockSet {d : ℕ} {n : Fin d → ℕ} {T : Finset (LexPartiteVertex n)}
    (hT : ∀ i : Fin d, #(T ∩ blockSet n i) = 1) : #T = d := by
  have hpw : ((univ : Finset (Fin d)) : Set (Fin d)).PairwiseDisjoint
      (fun i ↦ T ∩ blockSet n i) := fun _ _ _ _ hij ↦
    (pairwise_disjoint_blockSet n hij).mono inter_subset_right inter_subset_right
  rw [← biUnion_inter_blockSet T, card_biUnion hpw]
  simp [hT]

/-- **Bijective transversal count** (`arXiv:2109.03703`, Section 4, lines 868–870): under
`|J ∩ N_i| = r_i - 1`, `|W ∩ N_i| = 1`, `Disjoint J W`, and `1 ≤ r_i`, the map `T ↦ T \ W`
identifies `fullTransversals n J W (d - q)` with `rainbowMissing q n (ofLexFinset (J ∪ W))`,
giving `#(fullTransversals n J W (d - q)) = powersetCardLeSum q fun i ↦ n i - r i`. -/
theorem card_fullTransversals {q d : ℕ} {n r : Fin d → ℕ} {J W : Finset (LexPartiteVertex n)}
    (hr : ∀ i, 1 ≤ r i) (hJ : ∀ i, #(J ∩ blockSet n i) = r i - 1)
    (hW : ∀ i, #(W ∩ blockSet n i) = 1) (hJW : Disjoint J W) :
    #(fullTransversals n J W (d - q)) = powersetCardLeSum q fun i ↦ n i - r i := by
  let R : Finset (PartiteVertex n) := ofLexFinset (J ∪ W)
  have hR : HasFiberSizes n R r := fun i ↦ by
    have hEq : R.filter (fun v ↦ v.1 = i) =
        ofLexFinset ((J ∩ blockSet n i) ∪ (W ∩ blockSet n i)) := by
      ext v; simp [R, mem_blockSet_iff, or_and_right]
    rw [hEq, card_ofLexFinset,
      card_union_of_disjoint (hJW.mono inter_subset_left inter_subset_left), hJ i, hW i,
      Nat.sub_add_cancel (hr i)]
  rw [← card_rainbowMissing (q := q) hR]
  let g : Finset (PartiteVertex n) → Finset (LexPartiteVertex n) := fun S ↦
    toLexFinset S ∪ ((univ \ S.image Sigma.fst).biUnion fun i ↦ W ∩ blockSet n i)
  have hgsdiff : ∀ S ∈ rainbowMissing q n R, g S \ W = toLexFinset S := fun S hS ↦ by
    have hSR := (mem_rainbowMissing_iff.mp hS).1
    ext v; simp only [g, mem_sdiff, mem_union, mem_toLexFinset, mem_biUnion, mem_inter]
    exact ⟨fun ⟨h, hvW⟩ ↦ h.elim id fun ⟨_, _, hW', _⟩ ↦ (hvW hW').elim, fun hvS ↦ ⟨Or.inl hvS,
      fun hvW ↦ disjoint_left.mp hSR hvS (mem_ofLexFinset.mpr (mem_union_right J hvW))⟩⟩
  refine card_bij' (fun T _ ↦ ofLexFinset (T \ W)) (fun S _ ↦ g S) ?_ ?_ ?_ ?_
  · intro T hT
    rcases mem_fullTransversals_iff.mp hT with ⟨hTblk, hTJ, hTW⟩
    have hadd : #(T \ W) + #(T ∩ W) = d := by
      rw [card_sdiff_add_card_inter, card_eq_of_forall_inter_blockSet hTblk]
    refine mem_rainbowMissing_iff.mpr ⟨Finset.disjoint_left.mpr fun v hv hvR ↦ ?_,
      by rw [card_ofLexFinset]; omega, fun i ↦ ?_⟩
    · rcases mem_sdiff.mp (mem_ofLexFinset.mp hv) with ⟨hvT, hvnotW⟩
      exact (mem_union.mp (mem_ofLexFinset.mp hvR)).elim (disjoint_left.mp hTJ hvT) hvnotW
    · have hsub : (ofLexFinset (T \ W)).filter (fun v ↦ v.1 = i) =
          ofLexFinset ((T \ W) ∩ blockSet n i) := by ext v; simp [mem_blockSet_iff]
      rw [hsub, card_ofLexFinset]
      exact (card_le_card (inter_subset_inter sdiff_subset Subset.rfl)).trans (hTblk i).le
  · intro S hS
    rcases mem_rainbowMissing_iff.mp hS with ⟨hSR, hScard, hSfib⟩
    have hgblk : ∀ i : Fin d, #(g S ∩ blockSet n i) = 1 := fun i ↦ by
      by_cases hi : i ∈ S.image Sigma.fst
      · rcases mem_image.mp hi with ⟨u, huS, hui⟩
        have hEq : g S ∩ blockSet n i = {toLex u} := by
          ext v; simp only [g, mem_inter, mem_union, mem_toLexFinset, mem_biUnion, mem_sdiff,
            mem_singleton, mem_blockSet_iff, mem_univ, true_and]
          refine ⟨fun ⟨hv, hvi⟩ ↦ hv.elim (fun hvS ↦ ofLex.injective <| card_le_one.mp (hSfib i)
              (ofLex v) (mem_filter.mpr ⟨hvS, hvi⟩) u (mem_filter.mpr ⟨huS, hui⟩))
            (fun ⟨_, hjI, _, hvj⟩ ↦ absurd (hvj.symm.trans hvi ▸ hi) hjI),
            fun h ↦ h ▸ ⟨Or.inl huS, hui⟩⟩
        rw [hEq, card_singleton]
      · have hEq : g S ∩ blockSet n i = W ∩ blockSet n i := by
          ext v; simp only [g, mem_inter, mem_union, mem_toLexFinset, mem_biUnion, mem_sdiff,
            mem_univ, true_and]
          exact ⟨fun ⟨hv, hvi⟩ ↦ hv.elim (fun hvS ↦ absurd (mem_image.mpr
              ⟨ofLex v, hvS, mem_blockSet_iff.mp hvi⟩) hi) fun ⟨_, _, hvW, _⟩ ↦ ⟨hvW, hvi⟩,
            fun ⟨hvW, hvi⟩ ↦ ⟨Or.inr ⟨i, hi, hvW, hvi⟩, hvi⟩⟩
        rw [hEq, hW i]
    refine mem_fullTransversals_iff.mpr ⟨hgblk, Finset.disjoint_left.mpr fun v hv hvJ ↦ ?_, ?_⟩
    · rcases mem_union.mp hv with hvS | hvW
      · exact disjoint_left.mp hSR (mem_toLexFinset.mp hvS)
          (mem_ofLexFinset.mpr (mem_union_left W hvJ))
      · rcases mem_biUnion.mp hvW with ⟨_, _, hvWi⟩
        exact disjoint_left.mp hJW hvJ (mem_inter.mp hvWi).1
    · have hadd := card_sdiff_add_card_inter (g S) W
      rw [card_eq_of_forall_inter_blockSet hgblk, hgsdiff S hS, card_toLexFinset] at hadd; omega
  · intro T hT
    have hTblk := (mem_fullTransversals_iff.mp hT).1
    ext v; simp only [g, toLexFinset_ofLexFinset, mem_union, mem_sdiff, mem_biUnion, mem_inter,
      mem_univ, true_and, mem_image, mem_ofLexFinset, mem_blockSet_iff]
    constructor
    · rintro (⟨hvT, _⟩ | ⟨i, hi, hvW, hvi⟩)
      · exact hvT
      · obtain ⟨u, hu⟩ := card_eq_one.mp (hTblk i)
        have hu_mem : u ∈ T ∩ blockSet n i := hu.symm ▸ mem_singleton_self u
        have huW : u ∈ W := by_contra fun hu_notW ↦
          hi ⟨ofLex u, ⟨(mem_inter.mp hu_mem).1, hu_notW⟩,
            mem_blockSet_iff.mp (mem_inter.mp hu_mem).2⟩
        exact (card_le_one.mp (hW i).le v (mem_inter.mpr ⟨hvW, mem_blockSet_iff.mpr hvi⟩)
          u (mem_inter.mpr ⟨huW, (mem_inter.mp hu_mem).2⟩)) ▸ (mem_inter.mp hu_mem).1
    · intro hvT
      by_cases hvW : v ∈ W
      · refine Or.inr ⟨(ofLex v).1, fun ⟨u, ⟨huT, huW⟩, huv⟩ ↦ huW ?_, hvW, rfl⟩
        have hEq := card_le_one.mp (hTblk (ofLex v).1).le (toLex u)
          (mem_inter.mpr ⟨huT, mem_blockSet_iff.mpr huv⟩) v
          (mem_inter.mpr ⟨hvT, mem_blockSet_iff.mpr rfl⟩)
        exact hEq ▸ hvW
      · exact Or.inl ⟨hvT, hvW⟩
  · intro S hS
    rw [hgsdiff S hS, ofLexFinset_toLexFinset]

/-- For a colorful orthonormal basis `f`, `q ≤ d`, and `T ∈ fullTransversals n J W (d - q)`, the
contraction `g ⨼ f_T` lies in `spanKqn q n` (`arXiv:2109.03703`, Section 4, lines 852–853). -/
theorem leftInteriorProduct_gElem_mem_spanKqn {q d : ℕ} {n : Fin d → ℕ}
    {f : Module.Basis (LexPartiteVertex n) ℝ (LexPartiteVertex n → ℝ)}
    (hf_orth : ∀ u v, euclidBilin n (f u) (f v) = if u = v then 1 else 0)
    (hf_col : IsColorfulBasis n f) (hq : q ≤ d) {J W T : Finset (LexPartiteVertex n)}
    (hT : T ∈ fullTransversals n J W (d - q)) :
    (euclidBilin n).leftInteriorProduct (bijective_euclidBilin n) (isSymm_euclidBilin n)
      (gElem f W (d - q)) (f.ExteriorAlgebra T) ∈ spanKqn q n := by
  have hTblk : ∀ i : Fin d, #(T ∩ blockSet n i) = 1 := (mem_fullTransversals_iff.mp hT).1
  have hTd : #T = d := card_eq_of_forall_inter_blockSet hTblk
  rw [gElem_def, map_sum, LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun W' hW' ↦ ?_
  rw [(euclidBilin n).leftInteriorProduct_basis_basis (bijective_euclidBilin n)
    (isSymm_euclidBilin n) f hf_orth]
  split_ifs with hW'T
  · refine unit_zsmul_mem _ _ ?_
    have hE : ofLexFinset (T \ W') ∈ (partiteComplete q n).edges := by
      rw [mem_edges_partiteComplete_iff]
      refine ⟨?_, fun i ↦ ?_⟩
      · have hcard : #(T \ W') = q := by
          rw [card_sdiff_of_subset hW'T, hTd, (mem_powersetCard.mp hW').2]; omega
        rw [card_ofLexFinset, hcard]
      · have hsub : (ofLexFinset (T \ W')).filter (fun v ↦ v.1 = i) =
            ofLexFinset ((T \ W') ∩ blockSet n i) := by ext v; simp [mem_blockSet_iff]
        rw [hsub, card_ofLexFinset]
        exact (card_le_card (inter_subset_inter sdiff_subset Subset.rfl)).trans (hTblk i).le
    convert exteriorAlgebra_mem_spanKqn_of_isColorfulBasis hf_col hE
    exact (toLexFinset_ofLexFinset _).symm
  · exact Submodule.zero_mem _

/-- The ambient subspace `U = span {g ⨼ f_T | T ∈ fullTransversals n J W (d - q)}` inside
`ExteriorAlgebra ℝ (LexPartiteVertex n → ℝ)` (`arXiv:2109.03703`, Equation `e:defU`, line 849). -/
noncomputable def subspaceUAmbient (q : ℕ) {d : ℕ} (n : Fin d → ℕ)
    (f : Module.Basis (LexPartiteVertex n) ℝ (LexPartiteVertex n → ℝ))
    (J W : Finset (LexPartiteVertex n)) :
    Submodule ℝ (_root_.ExteriorAlgebra ℝ (LexPartiteVertex n → ℝ)) :=
  Submodule.span ℝ {x | ∃ T ∈ fullTransversals n J W (d - q),
    x = (euclidBilin n).leftInteriorProduct (bijective_euclidBilin n) (isSymm_euclidBilin n)
      (gElem f W (d - q)) (f.ExteriorAlgebra T)}

/-- `subspaceUAmbient q n f J W` is contained in `spanKqn q n` when `f` is colorful orthonormal
and `q ≤ d`. -/
theorem subspaceUAmbient_le_spanKqn {q d : ℕ} {n : Fin d → ℕ}
    {f : Module.Basis (LexPartiteVertex n) ℝ (LexPartiteVertex n → ℝ)}
    (hf_orth : ∀ u v, euclidBilin n (f u) (f v) = if u = v then 1 else 0)
    (hf_col : IsColorfulBasis n f) (hq : q ≤ d) (J W : Finset (LexPartiteVertex n)) :
    subspaceUAmbient q n f J W ≤ spanKqn q n :=
  Submodule.span_le.mpr fun _ ⟨_, hT, h⟩ ↦
    h ▸ leftInteriorProduct_gElem_mem_spanKqn hf_orth hf_col hq hT

/-- The subspace `U` viewed as a submodule of `spanKqn q n`. -/
noncomputable def subspaceU (q : ℕ) {d : ℕ} (n : Fin d → ℕ)
    (f : Module.Basis (LexPartiteVertex n) ℝ (LexPartiteVertex n → ℝ))
    (J W : Finset (LexPartiteVertex n)) : Submodule ℝ (spanKqn q n) :=
  (subspaceUAmbient q n f J W).comap (spanKqn q n).subtype

/-- Membership in `subspaceU q n f J W` is equivalent to membership of the underlying vector in
`subspaceUAmbient q n f J W`. -/
@[simp, grind =]
lemma mem_subspaceU_iff {q d : ℕ} {n : Fin d → ℕ}
    {f : Module.Basis (LexPartiteVertex n) ℝ (LexPartiteVertex n → ℝ)}
    {J W : Finset (LexPartiteVertex n)} {x : spanKqn q n} :
    x ∈ subspaceU q n f J W ↔ x.1 ∈ subspaceUAmbient q n f J W := Iff.rfl

/-- Dimension upper bound `dim U ≤ #(fullTransversals n J W (d - q))`. -/
theorem finrank_subspaceU_le (q : ℕ) {d : ℕ} (n : Fin d → ℕ)
    (f : Module.Basis (LexPartiteVertex n) ℝ (LexPartiteVertex n → ℝ))
    (J W : Finset (LexPartiteVertex n)) :
    Module.finrank ℝ (subspaceU q n f J W) ≤ #(fullTransversals n J W (d - q)) := by
  have ⟨hfin, hcard⟩ := finrank_span_setOf_le (fullTransversals n J W (d - q)) fun T _ ↦
    (euclidBilin n).leftInteriorProduct (bijective_euclidBilin n) (isSymm_euclidBilin n)
      (gElem f W (d - q)) (f.ExteriorAlgebra T)
  have hEq : subspaceUAmbient q n f J W = Submodule.span ℝ {y | ∃ T, ∃ _ : T ∈
      fullTransversals n J W (d - q), y = (euclidBilin n).leftInteriorProduct
        (bijective_euclidBilin n) (isSymm_euclidBilin n)
        (gElem f W (d - q)) (f.ExteriorAlgebra T)} := by
    refine congrArg (Submodule.span ℝ) (Set.ext fun x ↦ ?_)
    simp only [Set.mem_ofPred_eq, exists_prop]
  have : Module.Finite ℝ (subspaceUAmbient q n f J W) := hEq ▸ hfin
  let ι : subspaceU q n f J W →ₗ[ℝ] subspaceUAmbient q n f J W :=
    ⟨⟨fun x ↦ ⟨x.1.1, x.2⟩, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  have hι_inj : Function.Injective ι := fun _ _ hxy ↦
    Subtype.ext (Subtype.ext (congrArg (fun z : subspaceUAmbient q n f J W ↦ z.1) hxy))
  exact (LinearMap.finrank_le_finrank_of_injective hι_inj).trans (hEq ▸ hcard)

/-- The orthogonal complement `Y = U^⊥` of `subspaceU q n f J W` in `spanKqn q n` with respect to
`(euclidBilin n).exteriorAlgebra` (`arXiv:2109.03703`, Section 4, line 854). -/
noncomputable def orthoComplU (q : ℕ) {d : ℕ} (n : Fin d → ℕ)
    (f : Module.Basis (LexPartiteVertex n) ℝ (LexPartiteVertex n → ℝ))
    (J W : Finset (LexPartiteVertex n)) : Submodule ℝ (spanKqn q n) where
  carrier := {y : spanKqn q n | ∀ u ∈ subspaceU q n f J W,
    (euclidBilin n).exteriorAlgebra u.1 y.1 = 0}
  zero_mem' := fun _ _ ↦ by simp
  add_mem' := fun hy₁ hy₂ u hu ↦ by simp [hy₁ u hu, hy₂ u hu]
  smul_mem' := fun _ _ hy u hu ↦ by simp [hy u hu]

/-- Orthogonal complement decomposition `spanKqn q n = U ⊕ U^⊥`. -/
theorem isCompl_subspaceU_orthoComplU (q : ℕ) {d : ℕ} (n : Fin d → ℕ)
    (f : Module.Basis (LexPartiteVertex n) ℝ (LexPartiteVertex n → ℝ))
    (J W : Finset (LexPartiteVertex n)) :
    IsCompl (subspaceU q n f J W) (orthoComplU q n f J W) := by
  have : Module.Finite ℝ (spanKqn q n) := finite_spanKqn q n
  have hdisj : Disjoint (subspaceU q n f J W) (orthoComplU q n f J W) :=
    Submodule.disjoint_def.mpr fun x hxU hxY ↦
      Subtype.ext ((euclidBilin_exteriorAlgebra_self_eq_zero_iff n).mp (hxY x hxU))
  let Φ : spanKqn q n →ₗ[ℝ] Module.Dual ℝ (subspaceU q n f J W) :=
    ⟨⟨fun y ↦ ⟨⟨fun u ↦ (euclidBilin n).exteriorAlgebra u.1.1 y.1, fun _ _ ↦ by simp⟩,
        fun _ _ ↦ by simp⟩,
      fun _ _ ↦ LinearMap.ext fun _ ↦ by simp⟩, fun _ _ ↦ LinearMap.ext fun _ ↦ by simp⟩
  have hker : LinearMap.ker Φ = orthoComplU q n f J W := by
    ext y; simp only [LinearMap.mem_ker, LinearMap.ext_iff, LinearMap.zero_apply]
    exact ⟨fun h u hu ↦ h ⟨u, hu⟩, fun h u ↦ h u.1 u.2⟩
  have hrank : Module.finrank ℝ (LinearMap.range Φ) + Module.finrank ℝ (orthoComplU q n f J W) =
      Module.finrank ℝ (spanKqn q n) := hker ▸ LinearMap.finrank_range_add_finrank_ker Φ
  have hrange_le : Module.finrank ℝ (LinearMap.range Φ) ≤
      Module.finrank ℝ (subspaceU q n f J W) :=
    (Submodule.finrank_le _).trans Subspace.dual_finrank_eq.le
  have hsup_eq := Submodule.finrank_sup_add_finrank_inf_eq
    (subspaceU q n f J W) (orthoComplU q n f J W)
  rw [disjoint_iff.mp hdisj, finrank_bot, add_zero] at hsup_eq
  exact ⟨hdisj, codisjoint_iff.mpr <| Submodule.eq_top_of_finrank_eq <|
    le_antisymm (Submodule.finrank_le _) (by omega)⟩

/-- The orthogonal projection `Γ : spanKqn q n →ₗ[ℝ] spanKqn q n` onto `orthoComplU q n f J W`
along `subspaceU q n f J W` (`arXiv:2109.03703`, Section 4, lines 854–855). -/
noncomputable def orthoProjGamma (q : ℕ) {d : ℕ} (n : Fin d → ℕ)
    (f : Module.Basis (LexPartiteVertex n) ℝ (LexPartiteVertex n → ℝ))
    (J W : Finset (LexPartiteVertex n)) : spanKqn q n →ₗ[ℝ] spanKqn q n :=
  (orthoComplU q n f J W).subtype.comp <|
    LinearMap.linearProjOfIsCompl (subspaceU q n f J W) (orthoComplU q n f J W).subtype
      (Submodule.injective_subtype _)
      (by rw [Submodule.range_subtype]; exact (isCompl_subspaceU_orthoComplU q n f J W).symm)

/-- The kernel of `orthoProjGamma q n f J W` equals `subspaceU q n f J W`. -/
theorem ker_orthoProjGamma (q : ℕ) {d : ℕ} (n : Fin d → ℕ)
    (f : Module.Basis (LexPartiteVertex n) ℝ (LexPartiteVertex n → ℝ))
    (J W : Finset (LexPartiteVertex n)) :
    LinearMap.ker (orthoProjGamma q n f J W) = subspaceU q n f J W := by
  unfold orthoProjGamma
  rw [LinearMap.ker_comp, Submodule.ker_subtype, Submodule.comap_bot,
    LinearMap.ker_linearProjOfIsCompl]

/-- **Equation `e:rankGamma`** (`arXiv:2109.03703`, Section 4, lines 872–877):
`elemSymSum q n - powersetCardLeSum q (fun i ↦ n i - r i) ≤ finrank (range orthoProjGamma)`. -/
theorem finrank_range_orthoProjGamma_ge {q d : ℕ} {n r : Fin d → ℕ}
    (f : Module.Basis (LexPartiteVertex n) ℝ (LexPartiteVertex n → ℝ))
    {J W : Finset (LexPartiteVertex n)} (hr : ∀ i, 1 ≤ r i)
    (hJ : ∀ i, #(J ∩ blockSet n i) = r i - 1) (hW : ∀ i, #(W ∩ blockSet n i) = 1)
    (hJW : Disjoint J W) :
    elemSymSum q n - powersetCardLeSum q (fun i ↦ n i - r i) ≤
      Module.finrank ℝ (LinearMap.range (orthoProjGamma q n f J W)) := by
  have : Module.Finite ℝ (spanKqn q n) := finite_spanKqn q n
  have hrank := LinearMap.finrank_range_add_finrank_ker (orthoProjGamma q n f J W)
  rw [ker_orthoProjGamma, finrank_spanKqn] at hrank
  have hU : Module.finrank ℝ (subspaceU q n f J W) ≤ powersetCardLeSum q fun i ↦ n i - r i :=
    (finrank_subspaceU_le q n f J W).trans (card_fullTransversals hr hJ hW hJW).le
  omega

end SubspaceUAndProjection

end Papers.arxiv_2109_03703
