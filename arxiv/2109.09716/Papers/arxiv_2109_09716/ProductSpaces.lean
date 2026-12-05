module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evgenii Reznichenko, "Functions on products
   of pseudocompact spaces", arXiv:2109.09716, https://arxiv.org/abs/2109.09716, DOI:
   https://doi.org/10.1016/j.topol.2021.107935. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Topology.Compactification.StoneCechChar
public import PaperLib.Topology.Compactness.Eberlein.Basic
public import PaperLib.Topology.Compactness.Pseudocompact
public import Mathlib.Topology.Compactness.CountablyCompact
public import Papers.arxiv_2109_09716.Defs

/-!
# Stone–Čech Hulls, Product Permanence, and Proposition 1 Implications

Formalizes the Stone–Čech compactification homeomorphisms, countable-closure hull $Y_2$,
compact-factor product permanence theorems, Novák–Terasaka sharpness counterexample, and
unconditional implications of Proposition 1 from Evgenii Reznichenko, *Functions on products of
pseudocompact spaces* (`arXiv:2109.09716`):

1. **Stone–Čech idempotence and intermediate dense-subspace compactifications**:
   $\beta(\beta Z) \simeq_t \beta Z$ (`stoneCechStoneCechHomeomorph`) and
   $\beta Y \simeq_t \beta Z$ whenever $\eta_Z(Z) \subseteq Y \subseteq \beta Z$
   (`stoneCechIntermediateHomeomorph`).
2. **Countable-closure hull $Y_2$** (Section 3, Assertion 1, lines 256 & 408):
   `countableClosureHull X` is countably compact (`countablyCompactSpace_countableClosureHull`) and
   has Stone–Čech compactification homeomorphic to $\beta X$
   (`stoneCechCountableClosureHullHomeomorph`).
3. **Product permanence and sharpness witness** (Section 1, lines 123, 127, 133):
   products of compact spaces with pseudocompact or countably compact spaces inherit the
   respective compactness property, and the Novák–Terasaka counterexample of two countably compact
   Tychonoff spaces whose product admits a continuous real-valued function failing to extend
   continuously to $\beta X_1 \times \beta X_2$
   (`exists_countablyCompact_continuous_not_extendsContinuously₂`).
4. **Unconditional implications of Proposition 1** (Section 2, lines 195–207):
   `(c) → (a)`, `(c) → (b)`, `(b) ↔ (d)`, `(e) → (d)`, `(f) → (e)`, `(e) → (b)`, `(f) → (b)`,
   and compact subsets of $C_p(\beta X_2)$ being Eberlein compact.

## Main declarations

- `Papers.arxiv_2109_09716.stoneCechStoneCechHomeomorph`,
  `Papers.arxiv_2109_09716.stoneCechIntermediateHomeomorph`: universal-property Stone–Čech
  homeomorphisms.
- `Papers.arxiv_2109_09716.countableClosureHull`,
  `Papers.arxiv_2109_09716.countablyCompactSpace_countableClosureHull`,
  `Papers.arxiv_2109_09716.stoneCechCountableClosureHullHomeomorph`: countable-closure hull $Y_2$
  in $\beta X$.
- `Papers.arxiv_2109_09716.isPseudocompact_prod_compact_left`,
  `Papers.arxiv_2109_09716.isPseudocompact_prod_compact_right`,
  `Papers.arxiv_2109_09716.countablyCompactSpace_prod_compact_left`,
  `Papers.arxiv_2109_09716.countablyCompactSpace_prod_compact_right`,
  `Papers.arxiv_2109_09716.exists_countablyCompact_not_isPseudocompact_prod`,
  `Papers.arxiv_2109_09716.exists_countablyCompact_continuous_not_extendsContinuously₂`:
  product permanence and Section 1 Remark (a) sharpness witness.
- `Papers.arxiv_2109_09716.extends_right_of_extends_both`,
  `Papers.arxiv_2109_09716.extends_left_of_extends_both`,
  `Papers.arxiv_2109_09716.isCompact_closure_range_of_extends_left`,
  `Papers.arxiv_2109_09716.extends_left_of_isCompact_closure_range`,
  `Papers.arxiv_2109_09716.extends_left_iff_isCompact_closure_range`,
  `Papers.arxiv_2109_09716.isCompact_closure_of_isCompact`,
  `Papers.arxiv_2109_09716.extends_left_of_isCompact_range`,
  `Papers.arxiv_2109_09716.isCompact_of_eberleinCompactSpace`,
  `Papers.arxiv_2109_09716.extends_left_of_eberleinCompactSpace_range`,
  `Papers.arxiv_2109_09716.eberleinCompactSpace_of_isCompact_stoneCech`: unconditional
  implications of Proposition 1.

## Source correspondence

- `scfps.tex`:
  - Section 1 product permanence and Remark (a) (lines 123, 127, 133–134):
    `isPseudocompact_prod_compact_left`, `isPseudocompact_prod_compact_right`,
    `countablyCompactSpace_prod_compact_left`, `countablyCompactSpace_prod_compact_right`,
    `exists_countablyCompact_not_isPseudocompact_prod`,
    `exists_countablyCompact_continuous_not_extendsContinuously₂`.
  - Section 2 Proposition 1 (``, lines 195–207): `extends_right_of_extends_both`,
    `extends_left_of_extends_both`, `isCompact_closure_range_of_extends_left`,
    `extends_left_of_isCompact_closure_range`, `extends_left_iff_isCompact_closure_range`,
    `isCompact_closure_of_isCompact`, `extends_left_of_isCompact_range`,
    `isCompact_of_eberleinCompactSpace`, `extends_left_of_eberleinCompactSpace_range`,
    `eberleinCompactSpace_of_isCompact_stoneCech`.
  - Section 3 Assertion 1 (``, lines 256, 408): `countableClosureHull`,
    `countablyCompactSpace_countableClosureHull`, `stoneCechCountableClosureHullHomeomorph`.

## Formalization Notes

None.
-/

public section

open Filter Function Set Topology
open scoped Topology

namespace Papers.arxiv_2109_09716

/-! ### Stone–Čech idempotence and intermediate dense-subspace homeomorphisms -/

section StoneCechHomeomorphs

/-- The Stone–Čech compactification of `StoneCech Z` is homeomorphic to `StoneCech Z`. -/
@[expose] noncomputable def stoneCechStoneCechHomeomorph (Z : Type*) [TopologicalSpace Z] :
    StoneCech (StoneCech Z) ≃ₜ StoneCech Z where
  toFun := stoneCechExtend continuous_id
  invFun := stoneCechUnit
  left_inv := congrFun <|
    stoneCech_hom_ext (continuous_stoneCechUnit.comp (continuous_stoneCechExtend continuous_id))
      continuous_id <| by
      ext z
      simp
  right_inv z := stoneCechExtend_stoneCechUnit continuous_id z
  continuous_toFun := continuous_stoneCechExtend continuous_id
  continuous_invFun := continuous_stoneCechUnit

/-- Evaluation of `stoneCechStoneCechHomeomorph` on `stoneCechUnit z`. -/
@[simp, grind =]
theorem stoneCechStoneCechHomeomorph_stoneCechUnit {Z : Type*} [TopologicalSpace Z]
    (z : StoneCech Z) :
    stoneCechStoneCechHomeomorph Z (stoneCechUnit z) = z :=
  stoneCechExtend_stoneCechUnit continuous_id z

/-- Evaluation of `(stoneCechStoneCechHomeomorph Z).symm`. -/
@[simp, grind =]
theorem stoneCechStoneCechHomeomorph_symm_apply {Z : Type*} [TopologicalSpace Z]
    (z : StoneCech Z) :
    (stoneCechStoneCechHomeomorph Z).symm z = stoneCechUnit z :=
  rfl

/-- Any intermediate subspace `Y` with `Set.range stoneCechUnit ⊆ Y ⊆ StoneCech Z` has Stone–Čech
compactification homeomorphic to `StoneCech Z`. -/
noncomputable def stoneCechIntermediateHomeomorph {Z : Type*} [TopologicalSpace Z]
    {Y : Set (StoneCech Z)}
    (hsub : Set.range (stoneCechUnit : Z → StoneCech Z) ⊆ Y) :
    StoneCech Y ≃ₜ StoneCech Z := by
  let ι : Z → Y := fun z ↦ ⟨stoneCechUnit z, hsub ⟨z, rfl⟩⟩
  have hι_cont : Continuous ι := continuous_stoneCechUnit.subtype_mk _
  have hι_dense : DenseRange ι := by
    rw [denseRange_iff_closure_range]
    ext ⟨y, hy⟩
    simp only [Set.mem_univ, iff_true, mem_closure_iff]
    intro V hVo hyV
    rw [IsInducing.subtypeVal.isOpen_iff] at hVo
    obtain ⟨U, hUo, rfl⟩ := hVo
    obtain ⟨w, hwU, z, rfl⟩ := denseRange_stoneCechUnit.inter_open_nonempty U hUo ⟨y, hyV⟩
    refine ⟨⟨stoneCechUnit z, hsub ⟨z, rfl⟩⟩, hwU, ⟨z, rfl⟩⟩
  refine
    { toFun := stoneCechExtend continuous_subtype_val
      invFun := stoneCechExtend (continuous_stoneCechUnit.comp hι_cont)
      left_inv := congrFun <|
        stoneCech_hom_ext
          ((continuous_stoneCechExtend (continuous_stoneCechUnit.comp hι_cont)).comp
            (continuous_stoneCechExtend continuous_subtype_val))
          continuous_id <| by
          ext y
          simp only [Function.comp_apply, stoneCechExtend_stoneCechUnit]
          have h1 : Continuous (fun w : Y ↦
              stoneCechExtend (continuous_stoneCechUnit.comp hι_cont) w.1) :=
            (continuous_stoneCechExtend (continuous_stoneCechUnit.comp hι_cont)).comp
              continuous_subtype_val
          exact congrFun (h1.ext_on hι_dense
            (continuous_stoneCechUnit : Continuous (stoneCechUnit : Y → StoneCech Y))
            fun _ ⟨z, hz⟩ ↦ by
              subst hz
              simp [ι]) y
      right_inv := congrFun <|
        stoneCech_hom_ext
          ((continuous_stoneCechExtend continuous_subtype_val).comp
            (continuous_stoneCechExtend (continuous_stoneCechUnit.comp hι_cont)))
          continuous_id <| by
          ext z
          simp [ι]
      continuous_toFun := continuous_stoneCechExtend continuous_subtype_val
      continuous_invFun := continuous_stoneCechExtend (continuous_stoneCechUnit.comp hι_cont) }

/-- `stoneCechIntermediateHomeomorph` sends `stoneCechUnit y` to `y.1`. -/
@[simp, grind =]
theorem stoneCechIntermediateHomeomorph_stoneCechUnit {Z : Type*} [TopologicalSpace Z]
    {Y : Set (StoneCech Z)}
    (hsub : Set.range (stoneCechUnit : Z → StoneCech Z) ⊆ Y) (y : Y) :
    stoneCechIntermediateHomeomorph hsub (stoneCechUnit y) = y.1 :=
  stoneCechExtend_stoneCechUnit continuous_subtype_val y

end StoneCechHomeomorphs

/-! ### Countable-closure hull $Y_2$ in $\beta X$ -/

section CountableClosureHull

/-- The countable-closure hull
$Y_2 = \bigcup \{ \overline{\eta_X(M)}^{\beta X} \mid M \subseteq X,\, M\text{ countable} \}$
inside `StoneCech X`. -/
def countableClosureHull (X : Type*) [TopologicalSpace X] : Set (StoneCech X) :=
  ⋃ (M : Set X) (_ : M.Countable), closure (stoneCechUnit '' M)

/-- Characterization of membership in `countableClosureHull`. -/
@[simp, grind =]
theorem mem_countableClosureHull_iff {X : Type*} [TopologicalSpace X] {y : StoneCech X} :
    y ∈ countableClosureHull X ↔ ∃ M : Set X, M.Countable ∧ y ∈ closure (stoneCechUnit '' M) := by
  simp [countableClosureHull]

/-- Every embedded point `stoneCechUnit x` lies in `countableClosureHull X`. -/
theorem stoneCechUnit_mem_countableClosureHull {X : Type*} [TopologicalSpace X] (x : X) :
    stoneCechUnit x ∈ countableClosureHull X := by
  refine Set.mem_iUnion.mpr ⟨{x}, Set.mem_iUnion.mpr ⟨Set.countable_singleton x, ?_⟩⟩
  exact subset_closure ⟨x, Set.mem_singleton x, rfl⟩

/-- `Set.range stoneCechUnit` is contained in `countableClosureHull X`. -/
theorem range_stoneCechUnit_subset_countableClosureHull (X : Type*) [TopologicalSpace X] :
    Set.range (stoneCechUnit : X → StoneCech X) ⊆ countableClosureHull X := by
  rintro _ ⟨x, rfl⟩
  exact stoneCechUnit_mem_countableClosureHull x

/-- `countableClosureHull X` is countably compact (`CountablyCompactSpace`). -/
theorem countablyCompactSpace_countableClosureHull (X : Type*) [TopologicalSpace X] :
    CountablyCompactSpace (countableClosureHull X) := by
  classical
  refine ⟨isCountablyCompact_iff_seq_clusterPt.mpr fun x _ ↦ ?_⟩
  have hM : ∀ n : ℕ, ∃ M : Set X, M.Countable ∧ (x n).1 ∈ closure (stoneCechUnit '' M) :=
    fun n ↦ by
    obtain ⟨M, hM⟩ := Set.mem_iUnion.mp (x n).2
    obtain ⟨hMcnt, hMcl⟩ := Set.mem_iUnion.mp hM
    exact ⟨M, hMcnt, hMcl⟩
  choose M hMcnt hMcl using hM
  let M_all : Set X := ⋃ n : ℕ, M n
  have hM_all_cnt : M_all.Countable := Set.countable_iUnion hMcnt
  let K : Set (StoneCech X) := closure (stoneCechUnit '' M_all)
  have hK_sub : K ⊆ countableClosureHull X := fun z hz ↦
    Set.mem_iUnion.mpr ⟨M_all, Set.mem_iUnion.mpr ⟨hM_all_cnt, hz⟩⟩
  have hK_cpt : IsCompact K := isClosed_closure.isCompact
  have hxK : ∀ n : ℕ, (x n).1 ∈ K := fun n ↦
    closure_mono (Set.image_mono (Set.subset_iUnion M n)) (hMcl n)
  obtain ⟨a, haK, hac⟩ :=
    hK_cpt.isCountablyCompact.seq_clusterPt (fun n ↦ (x n).1) (Eventually.of_forall hxK)
  refine ⟨⟨a, hK_sub haK⟩, Set.mem_univ _, ?_⟩
  rw [MapClusterPt, ClusterPt, Filter.inf_neBot_iff]
  intro U hU V hV
  rw [IsInducing.subtypeVal.nhds_eq_comap, Filter.mem_comap] at hU
  obtain ⟨W, hWa, hWU⟩ := hU
  rw [Filter.mem_map] at hV
  rw [MapClusterPt, ClusterPt, Filter.inf_neBot_iff] at hac
  have hV' : (Subtype.val '' V) ∈ Filter.map (fun n ↦ (x n).1) Filter.atTop :=
    Filter.mem_map.mpr (Filter.mem_of_superset hV fun n hn ↦ ⟨x n, hn, rfl⟩)
  obtain ⟨z, hzW, y, hyV, rfl⟩ := hac hWa hV'
  exact ⟨y, hWU hzW, hyV⟩

/-- `StoneCech (countableClosureHull X)` is homeomorphic to `StoneCech X`. -/
noncomputable def stoneCechCountableClosureHullHomeomorph (X : Type*) [TopologicalSpace X] :
    StoneCech (countableClosureHull X) ≃ₜ StoneCech X :=
  stoneCechIntermediateHomeomorph (range_stoneCechUnit_subset_countableClosureHull X)

/-- `stoneCechCountableClosureHullHomeomorph` sends `stoneCechUnit y` to `y.1`. -/
@[simp, grind =]
theorem stoneCechCountableClosureHullHomeomorph_stoneCechUnit {X : Type*} [TopologicalSpace X]
    (y : countableClosureHull X) :
    stoneCechCountableClosureHullHomeomorph X (stoneCechUnit y) = y.1 :=
  stoneCechIntermediateHomeomorph_stoneCechUnit
    (range_stoneCechUnit_subset_countableClosureHull X) y

end CountableClosureHull

/-! ### Product permanence and Novák–Terasaka sharpness witness -/

section ProductPermanenceAndWitness

/-- The product `K × X` of a compact space `K` and a Tychonoff pseudocompact space `X` is
pseudocompact (cited in Section 1, line 123). -/
theorem isPseudocompact_prod_compact_left {K X : Type*} [TopologicalSpace K]
    [TopologicalSpace X] [CompactSpace K] [T35Space X] [TopologicalSpace.IsPseudocompact X] :
    TopologicalSpace.IsPseudocompact (K × X) := by
  classical
  refine TopologicalSpace.isPseudocompact_of_forall_not_isDiscreteFamily_nat
    fun U hUo hUne hdisc ↦ ?_
  have hUlf : LocallyFinite U := hdisc.locallyFinite
  choose p hpU using fun n : ℕ ↦ hUne n
  have hrect : ∀ n : ℕ, ∃ (V : Set K) (W : Set X),
      IsOpen V ∧ IsOpen W ∧ (p n).1 ∈ V ∧ (p n).2 ∈ W ∧ V ×ˢ W ⊆ U n := fun n ↦
    isOpen_prod_iff.mp (hUo n) (p n).1 (p n).2 (hpU n)
  choose V W hVo hWo hpV hpW hVW_sub using hrect
  have hW_lf : LocallyFinite W := fun x ↦ by
    have hex_nbhd : ∀ k : K, ∃ (A : Set K) (B : Set X),
        IsOpen A ∧ IsOpen B ∧ k ∈ A ∧ x ∈ B ∧
          {n : ℕ | ((A ×ˢ B) ∩ U n).Nonempty}.Finite := by
      intro k
      obtain ⟨G, hGnhds, hGfin⟩ := hUlf (k, x)
      obtain ⟨G', hG'G, hG'o, hkxG'⟩ := mem_nhds_iff.mp hGnhds
      obtain ⟨A, B, hAo, hBo, hkA, hxB, hAB_sub⟩ := isOpen_prod_iff.mp hG'o k x hkxG'
      exact ⟨A, B, hAo, hBo, hkA, hxB,
        hGfin.subset fun n ⟨z, hzAB, hzU⟩ ↦ ⟨z, ⟨hzU, hG'G (hAB_sub hzAB)⟩⟩⟩
    choose A B hAo hBo hkA hxB hABfin using hex_nbhd
    have hK_cov : (Set.univ : Set K) ⊆ ⋃ k : K, A k :=
      fun k _ ↦ Set.mem_iUnion.mpr ⟨k, hkA k⟩
    obtain ⟨F, hFcov⟩ := isCompact_univ.elim_finite_subcover A hAo hK_cov
    let O : Set X := ⋂ k ∈ F, B k
    have hOo : IsOpen O := isOpen_biInter_finset fun k _ ↦ hBo k
    have hxO : x ∈ O := Set.mem_iInter₂.mpr fun k _ ↦ hxB k
    refine ⟨O, hOo.mem_nhds hxO,
      (F.biUnion fun k ↦ (hABfin k).toFinset).finite_toSet.subset ?_⟩
    rintro n ⟨y, hyW, hyO⟩
    obtain ⟨k, hkF, hpkA⟩ := Set.mem_iUnion₂.mp (hFcov (Set.mem_univ (p n).1))
    have hyBk : y ∈ B k := Set.mem_iInter₂.mp hyO k hkF
    rw [Finset.coe_biUnion, Set.mem_iUnion]
    refine ⟨k, Set.mem_iUnion.mpr ⟨hkF, (hABfin k).mem_toFinset.mpr ?_⟩⟩
    exact ⟨((p n).1, y), ⟨hpkA, hyBk⟩, hVW_sub n ⟨hpV n, hyW⟩⟩
  have hfc : FeeblyCompactSpace X := FeeblyCompactSpace.of_isPseudocompact
  have hfin := hfc.finite_nonempty_of_locallyFinite_nat W hWo hW_lf
  exact Set.infinite_univ (hfin.subset fun n _ ↦ ⟨(p n).2, hpW n⟩)

/-- The product `X × K` of a Tychonoff pseudocompact space `X` and a compact space `K` is
pseudocompact. -/
theorem isPseudocompact_prod_compact_right {X K : Type*} [TopologicalSpace X]
    [TopologicalSpace K] [T35Space X] [TopologicalSpace.IsPseudocompact X] [CompactSpace K] :
    TopologicalSpace.IsPseudocompact (X × K) :=
  (Homeomorph.prodComm X K).isPseudocompact_iff.mpr
    (isPseudocompact_prod_compact_left (K := K) (X := X))

/-- The product `K × X` of a compact space `K` and a countably compact space `X` is countably
compact (cited in Section 1, line 127). -/
theorem countablyCompactSpace_prod_compact_left {K X : Type*} [TopologicalSpace K]
    [TopologicalSpace X] [CompactSpace K] [CountablyCompactSpace X] :
    CountablyCompactSpace (K × X) := by
  classical
  refine ⟨isCountablyCompact_iff_countable_open_cover.mpr fun U hUo hUcov ↦ ?_⟩
  have htube : ∀ x : X, ∃ (F : Finset ℕ) (W : Set X),
      IsOpen W ∧ x ∈ W ∧ (Set.univ : Set K) ×ˢ W ⊆ ⋃ n ∈ F, U n := by
    intro x
    have hkx_cpt : IsCompact ((Set.univ : Set K) ×ˢ ({x} : Set X)) :=
      isCompact_univ.prod (isCompact_singleton (x := x))
    obtain ⟨F, hFcov⟩ := hkx_cpt.elim_finite_subcover U hUo fun p _ ↦ hUcov (Set.mem_univ p)
    have hopen : IsOpen (⋃ n ∈ F, U n) := isOpen_biUnion fun n _ ↦ hUo n
    obtain ⟨A, W, hAo, hWo, hKA, hxW, hAW_sub⟩ :=
      generalized_tube_lemma isCompact_univ (isCompact_singleton (x := x)) hopen hFcov
    refine ⟨F, W, hWo, Set.singleton_subset_iff.mp hxW, fun p ⟨hpK, hpW⟩ ↦ ?_⟩
    exact hAW_sub ⟨hKA hpK, hpW⟩
  choose F W hWo hxW hKW_sub using htube
  let V : Finset ℕ → Set X := fun S ↦ ⋃ (x : X) (_ : F x = S), W x
  have hVo : ∀ S : Finset ℕ, IsOpen (V S) := fun S ↦
    isOpen_iUnion fun x ↦ isOpen_iUnion fun _ ↦ hWo x
  have hXcov : (Set.univ : Set X) ⊆ ⋃ S : Finset ℕ, V S := fun x _ ↦
    Set.mem_iUnion.mpr ⟨F x, Set.mem_iUnion.mpr ⟨x, Set.mem_iUnion.mpr ⟨rfl, hxW x⟩⟩⟩
  obtain ⟨𝒯, h𝒯cov⟩ := CountablyCompactSpace.isCountablyCompact_univ.elim_finite_subcover
    hVo hXcov
  refine ⟨𝒯.biUnion id, fun p _ ↦ ?_⟩
  obtain ⟨S, hS𝒯, hpVS⟩ := Set.mem_iUnion₂.mp (h𝒯cov (Set.mem_univ p.2))
  obtain ⟨x, hFx, hpWx⟩ := Set.mem_iUnion₂.mp hpVS
  obtain ⟨n, hnF, hpUn⟩ := Set.mem_iUnion₂.mp (hKW_sub x ⟨Set.mem_univ p.1, hpWx⟩)
  refine Set.mem_iUnion₂.mpr ⟨n, Finset.mem_biUnion.mpr ⟨S, hS𝒯, ?_⟩, hpUn⟩
  simpa [hFx] using hnF

/-- The product `X × K` of a countably compact space `X` and a compact space `K` is countably
compact. -/
theorem countablyCompactSpace_prod_compact_right {X K : Type*} [TopologicalSpace X]
    [TopologicalSpace K] [CountablyCompactSpace X] [CompactSpace K] :
    CountablyCompactSpace (X × K) := by
  have : CountablyCompactSpace (K × X) := countablyCompactSpace_prod_compact_left
  refine ⟨?_⟩
  rw [← Set.image_univ_of_surjective (Homeomorph.prodComm K X).surjective]
  exact CountablyCompactSpace.isCountablyCompact_univ.image
    (Homeomorph.prodComm K X).continuous

/-- Novák–Terasaka sharpness witness (cited in Section 1, Remark (a), line 134): there exist
two nonempty countably compact Tychonoff spaces whose product is not pseudocompact. -/
theorem exists_countablyCompact_not_isPseudocompact_prod :
    ∃ (X Y : Type) (tX : TopologicalSpace X) (tY : TopologicalSpace Y),
      @T35Space X tX ∧ @T35Space Y tY ∧ Nonempty X ∧ Nonempty Y ∧
      @CountablyCompactSpace X tX ∧ @CountablyCompactSpace Y tY ∧
      ¬ @TopologicalSpace.IsPseudocompact (X × Y) (@instTopologicalSpaceProd X Y tX tY) :=
  TopologicalSpace.exists_countablyCompactSpace_not_isPseudocompact_prod

/-- On any product failing to be pseudocompact, there exists a continuous real-valued function
failing to extend continuously to $\beta X_1 \times \beta X_2$. -/
theorem exists_continuous_not_extendsContinuously₂_of_not_isPseudocompact
    {X₁ X₂ : Type*} [TopologicalSpace X₁] [TopologicalSpace X₂]
    (hnot : ¬ TopologicalSpace.IsPseudocompact (X₁ × X₂)) :
    ∃ Φ : X₁ × X₂ → ℝ, Continuous Φ ∧ ¬ ExtendsContinuously₂ Φ := by
  rw [TopologicalSpace.isPseudocompact_iff, not_forall] at hnot
  obtain ⟨Φ, hΦ_unbdd⟩ := hnot
  refine ⟨Φ, Φ.continuous, ?_⟩
  rintro ⟨g, hg_cont, hg_ext⟩
  have hsub : Set.range Φ ⊆ Set.range g := by
    rintro _ ⟨⟨x₁, x₂⟩, rfl⟩
    exact ⟨(stoneCechUnit x₁, stoneCechUnit x₂), hg_ext x₁ x₂⟩
  exact hΦ_unbdd ((isCompact_range hg_cont).isBounded.subset hsub)

/-- **Section 1, Remark (a)** (`scfps.tex`, lines 133–134): there exist two nonempty countably
compact Tychonoff spaces $X_1$ and $X_2$ and a continuous function
$\Phi : X_1 \times X_2 \to \mathbb{R}$ that does not extend to a continuous function on
$\beta X_1 \times \beta X_2$. -/
theorem exists_countablyCompact_continuous_not_extendsContinuously₂ :
    ∃ (X₁ X₂ : Type) (tX₁ : TopologicalSpace X₁) (tX₂ : TopologicalSpace X₂),
      @T35Space X₁ tX₁ ∧ @T35Space X₂ tX₂ ∧ Nonempty X₁ ∧ Nonempty X₂ ∧
      @CountablyCompactSpace X₁ tX₁ ∧ @CountablyCompactSpace X₂ tX₂ ∧
      ∃ Φ : X₁ × X₂ → ℝ,
        @Continuous (X₁ × X₂) ℝ (@instTopologicalSpaceProd X₁ X₂ tX₁ tX₂) _ Φ ∧
        ¬ @ExtendsContinuously₂ X₁ X₂ tX₁ tX₂ Φ := by
  obtain ⟨X₁, X₂, tX₁, tX₂, hT1, hT2, hne1, hne2, hcc1, hcc2, hnotpc⟩ :=
    exists_countablyCompact_not_isPseudocompact_prod
  let _ := tX₁
  let _ := tX₂
  exact ⟨X₁, X₂, tX₁, tX₂, hT1, hT2, hne1, hne2, hcc1, hcc2,
    exists_continuous_not_extendsContinuously₂_of_not_isPseudocompact hnotpc⟩

end ProductPermanenceAndWitness

/-! ### Unconditional implications of Proposition 1 (``) -/

section PropositionP1Partial

/-- Currying $\varphi : X_1 \to C_p(X_2)$ of a separately continuous function
$\Phi : X_1 \times X_2 \to \mathbb{R}$, as in Proposition 1 (``, line 197). -/
def curryPointwise₂ {X₁ X₂ : Type*} [TopologicalSpace X₁] [TopologicalSpace X₂]
    {Φ : X₁ × X₂ → ℝ} (hΦ : TopologicalSpace.SeparatelyContinuous Φ) (x₁ : X₁) :
    PointwiseContinuousMap X₂ ℝ :=
  PointwiseContinuousMap.ofContinuousMap ⟨fun x₂ ↦ Φ (x₁, x₂), hΦ.2 x₁⟩

/-- Evaluation of `curryPointwise₂`. -/
@[simp, grind =]
theorem curryPointwise₂_apply {X₁ X₂ : Type*} [TopologicalSpace X₁] [TopologicalSpace X₂]
    {Φ : X₁ × X₂ → ℝ} (hΦ : TopologicalSpace.SeparatelyContinuous Φ) (x₁ : X₁) (x₂ : X₂) :
    curryPointwise₂ hΦ x₁ x₂ = Φ (x₁, x₂) := by
  unfold curryPointwise₂
  rfl

/-- `curryPointwise₂ hΦ` is continuous into `PointwiseContinuousMap X₂ ℝ`. -/
theorem continuous_curryPointwise₂ {X₁ X₂ : Type*} [TopologicalSpace X₁] [TopologicalSpace X₂]
    {Φ : X₁ × X₂ → ℝ} (hΦ : TopologicalSpace.SeparatelyContinuous Φ) :
    Continuous (curryPointwise₂ hΦ) :=
  PointwiseContinuousMap.continuous_iff_forall_eval.mpr fun x₂ ↦ hΦ.1 x₂

/-- Proposition 1 `(c) → (a)` (lines 200, 202): any separately continuous extension to
$\beta X_1 \times \beta X_2$ restricts to a separately continuous extension on
$X_1 \times \beta X_2$. -/
theorem extends_right_of_extends_both {X₁ X₂ : Type*} [TopologicalSpace X₁] [TopologicalSpace X₂]
    {Φ : X₁ × X₂ → ℝ} (h : ExtendsSeparatelyContinuous₂ Φ) :
    ∃ g : X₁ × StoneCech X₂ → ℝ,
      TopologicalSpace.SeparatelyContinuous g ∧
        ∀ (x₁ : X₁) (x₂ : X₂), g (x₁, stoneCechUnit x₂) = Φ (x₁, x₂) := by
  obtain ⟨g, hg_sc, hg_ext⟩ := h
  refine ⟨fun p ↦ g (stoneCechUnit p.1, p.2), ⟨fun y₂ ↦ ?_, fun x₁ ↦ ?_⟩, hg_ext⟩
  · exact (hg_sc.1 y₂).comp continuous_stoneCechUnit
  · exact hg_sc.2 (stoneCechUnit x₁)

/-- Proposition 1 `(c) → (b)` (lines 201, 202): any separately continuous extension to
$\beta X_1 \times \beta X_2$ restricts to a separately continuous extension on
$\beta X_1 \times X_2$. -/
theorem extends_left_of_extends_both {X₁ X₂ : Type*} [TopologicalSpace X₁] [TopologicalSpace X₂]
    {Φ : X₁ × X₂ → ℝ} (h : ExtendsSeparatelyContinuous₂ Φ) :
    ∃ g : StoneCech X₁ × X₂ → ℝ,
      TopologicalSpace.SeparatelyContinuous g ∧
        ∀ (x₁ : X₁) (x₂ : X₂), g (stoneCechUnit x₁, x₂) = Φ (x₁, x₂) := by
  obtain ⟨g, hg_sc, hg_ext⟩ := h
  refine ⟨fun p ↦ g (p.1, stoneCechUnit p.2), ⟨fun x₂ ↦ ?_, fun y₁ ↦ ?_⟩, hg_ext⟩
  · exact hg_sc.1 (stoneCechUnit x₂)
  · exact (hg_sc.2 y₁).comp continuous_stoneCechUnit

/-- Proposition 1 `(b) → (d)` (lines 201, 203): if $\Phi : X_1 \times X_2 \to \mathbb{R}$
extends to a separately continuous function on $\beta X_1 \times X_2$, then the closure of
$\varphi(X_1)$ in $C_p(X_2)$ is compact. -/
theorem isCompact_closure_range_of_extends_left {X₁ X₂ : Type*} [TopologicalSpace X₁]
    [TopologicalSpace X₂] {Φ : X₁ × X₂ → ℝ} (hΦ : TopologicalSpace.SeparatelyContinuous Φ)
    (hb : ∃ g : StoneCech X₁ × X₂ → ℝ,
      TopologicalSpace.SeparatelyContinuous g ∧
        ∀ (x₁ : X₁) (x₂ : X₂), g (stoneCechUnit x₁, x₂) = Φ (x₁, x₂)) :
    IsCompact (closure (Set.range (curryPointwise₂ hΦ))) := by
  obtain ⟨g, hg_sc, hg_ext⟩ := hb
  let ψ : StoneCech X₁ → PointwiseContinuousMap X₂ ℝ := fun y₁ ↦
    PointwiseContinuousMap.ofContinuousMap ⟨fun x₂ ↦ g (y₁, x₂), hg_sc.2 y₁⟩
  have hψ_cont : Continuous ψ :=
    PointwiseContinuousMap.continuous_iff_forall_eval.mpr fun x₂ ↦ hg_sc.1 x₂
  have hrange_cpt : IsCompact (Set.range ψ) := isCompact_range hψ_cont
  have hsub : Set.range (curryPointwise₂ hΦ) ⊆ Set.range ψ := by
    rintro _ ⟨x₁, rfl⟩
    refine ⟨stoneCechUnit x₁, ?_⟩
    ext x₂
    exact hg_ext x₁ x₂
  have hcl_sub : closure (Set.range (curryPointwise₂ hΦ)) ⊆ Set.range ψ :=
    closure_minimal hsub hrange_cpt.isClosed
  exact hrange_cpt.of_isClosed_subset isClosed_closure hcl_sub

/-- Proposition 1 `(d) → (b)` (lines 201, 203): if the closure of $\varphi(X_1)$ in $C_p(X_2)$
is compact, then $\Phi : X_1 \times X_2 \to \mathbb{R}$ extends to a separately continuous
function on $\beta X_1 \times X_2$. -/
theorem extends_left_of_isCompact_closure_range {X₁ X₂ : Type*} [TopologicalSpace X₁]
    [TopologicalSpace X₂] {Φ : X₁ × X₂ → ℝ} (hΦ : TopologicalSpace.SeparatelyContinuous Φ)
    (hd : IsCompact (closure (Set.range (curryPointwise₂ hΦ)))) :
    ∃ g : StoneCech X₁ × X₂ → ℝ,
      TopologicalSpace.SeparatelyContinuous g ∧
        ∀ (x₁ : X₁) (x₂ : X₂), g (stoneCechUnit x₁, x₂) = Φ (x₁, x₂) := by
  let K : Set (PointwiseContinuousMap X₂ ℝ) := closure (Set.range (curryPointwise₂ hΦ))
  have : CompactSpace K := isCompact_iff_compactSpace.mp hd
  have : T2Space K := inferInstance
  let φ_sub : X₁ → K := fun x₁ ↦ ⟨curryPointwise₂ hΦ x₁, subset_closure ⟨x₁, rfl⟩⟩
  have hφ_sub_cont : Continuous φ_sub := (continuous_curryPointwise₂ hΦ).subtype_mk _
  let hat_φ : StoneCech X₁ → K := stoneCechExtend hφ_sub_cont
  have hhat_φ_cont : Continuous hat_φ := continuous_stoneCechExtend hφ_sub_cont
  refine ⟨fun p ↦ (hat_φ p.1).1 p.2, ⟨fun x₂ ↦ ?_, fun y₁ ↦ ?_⟩, fun x₁ x₂ ↦ ?_⟩
  · exact ((PointwiseContinuousMap.continuous_eval_const x₂).comp continuous_subtype_val).comp
      hhat_φ_cont
  · exact (hat_φ y₁).1.continuous
  · have hext : hat_φ (stoneCechUnit x₁) = φ_sub x₁ :=
      stoneCechExtend_stoneCechUnit hφ_sub_cont x₁
    dsimp only
    rw [hext]
    rfl

/-- Proposition 1 `(b) ↔ (d)` (lines 201, 203): $\Phi : X_1 \times X_2 \to \mathbb{R}$ extends
to a separately continuous function on $\beta X_1 \times X_2$ if and only if the closure of
$\varphi(X_1)$ in $C_p(X_2)$ is compact. -/
theorem extends_left_iff_isCompact_closure_range {X₁ X₂ : Type*} [TopologicalSpace X₁]
    [TopologicalSpace X₂] {Φ : X₁ × X₂ → ℝ} (hΦ : TopologicalSpace.SeparatelyContinuous Φ) :
    (∃ g : StoneCech X₁ × X₂ → ℝ,
      TopologicalSpace.SeparatelyContinuous g ∧
        ∀ (x₁ : X₁) (x₂ : X₂), g (stoneCechUnit x₁, x₂) = Φ (x₁, x₂)) ↔
      IsCompact (closure (Set.range (curryPointwise₂ hΦ))) :=
  ⟨isCompact_closure_range_of_extends_left hΦ, extends_left_of_isCompact_closure_range hΦ⟩

/-- Proposition 1 `(e) → (d)` (lines 203, 204): if $K \subseteq C_p(X_2)$ is compact, then its
closure in $C_p(X_2)$ is compact. -/
theorem isCompact_closure_of_isCompact {X₂ : Type*} [TopologicalSpace X₂]
    {K : Set (PointwiseContinuousMap X₂ ℝ)} (hK : IsCompact K) :
    IsCompact (closure K) := by
  rw [hK.isClosed.closure_eq]
  exact hK

/-- Proposition 1 `(e) → (b)` (lines 201, 204): if $\varphi(X_1) \subseteq C_p(X_2)$ is compact,
then $\Phi : X_1 \times X_2 \to \mathbb{R}$ extends to a separately continuous function on
$\beta X_1 \times X_2$. -/
theorem extends_left_of_isCompact_range {X₁ X₂ : Type*} [TopologicalSpace X₁]
    [TopologicalSpace X₂] {Φ : X₁ × X₂ → ℝ} (hΦ : TopologicalSpace.SeparatelyContinuous Φ)
    (he : IsCompact (Set.range (curryPointwise₂ hΦ))) :
    ∃ g : StoneCech X₁ × X₂ → ℝ,
      TopologicalSpace.SeparatelyContinuous g ∧
        ∀ (x₁ : X₁) (x₂ : X₂), g (stoneCechUnit x₁, x₂) = Φ (x₁, x₂) :=
  extends_left_of_isCompact_closure_range hΦ (isCompact_closure_of_isCompact he)

/-- Proposition 1 `(f) → (e)` (lines 204, 205): every Eberlein compact subspace
$K \subseteq C_p(X_2)$ is compact. -/
theorem isCompact_of_eberleinCompactSpace {X₂ : Type*} [TopologicalSpace X₂]
    (K : Set (PointwiseContinuousMap X₂ ℝ)) [TopologicalSpace.EberleinCompactSpace K] :
    IsCompact K :=
  isCompact_iff_compactSpace.mpr inferInstance

/-- Proposition 1 `(f) → (b)` (lines 201, 205): if $\varphi(X_1) \subseteq C_p(X_2)$ is Eberlein
compact, then $\Phi : X_1 \times X_2 \to \mathbb{R}$ extends to a separately continuous function
on $\beta X_1 \times X_2$. -/
theorem extends_left_of_eberleinCompactSpace_range {X₁ X₂ : Type*} [TopologicalSpace X₁]
    [TopologicalSpace X₂] {Φ : X₁ × X₂ → ℝ} (hΦ : TopologicalSpace.SeparatelyContinuous Φ)
    (hf : TopologicalSpace.EberleinCompactSpace (Set.range (curryPointwise₂ hΦ))) :
    ∃ g : StoneCech X₁ × X₂ → ℝ,
      TopologicalSpace.SeparatelyContinuous g ∧
        ∀ (x₁ : X₁) (x₂ : X₂), g (stoneCechUnit x₁, x₂) = Φ (x₁, x₂) :=
  extends_left_of_isCompact_range hΦ
    (@isCompact_of_eberleinCompactSpace _ _ (Set.range (curryPointwise₂ hΦ)) hf)

/-- Any compact subset `K ⊆ PointwiseContinuousMap (StoneCech X₂) ℝ` is an Eberlein compact
space (`EberleinCompactSpace ↥K`), used in Proposition 1 `(e) → (f)` (lines 204–205). -/
theorem eberleinCompactSpace_of_isCompact_stoneCech {X₂ : Type*} [TopologicalSpace X₂]
    {K : Set (PointwiseContinuousMap (StoneCech X₂) ℝ)} (hK : IsCompact K) :
    TopologicalSpace.EberleinCompactSpace K := by
  have hK_cpt : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hK_t2 : T2Space K := inferInstance
  exact TopologicalSpace.EberleinCompactSpace.of_isEmbedding_pointwiseContinuousMap
    Topology.IsEmbedding.subtypeVal

end PropositionP1Partial

end Papers.arxiv_2109_09716
