module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastián Donoso, Lei Jin, Alejandro Maass,
   Yixiao Qiao, "Directional mean dimension and continuum-wise expansive ℤ^{𝕜}-actions",
   arXiv:2108.06308v2, https://arxiv.org/abs/2108.06308, DOI: https://doi.org/10.1090/proc/16027.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_06308.OnePointShift
import Mathlib.Topology.Metrizable.Urysohn

/-!
# Directional Mean Dimension Along Axis and Off-Axis Lines on `OnePoint (Z × ℤ)`

Evaluates the directional mean dimension of the repaired one-point compactification
$\mathbb{Z}^2$-system `(OnePoint (Z × ℤ), onePointProdAction Z)` along every line
$\langle \vec{v} \rangle^\perp \subseteq \mathbb{R}^2$ ($\vec{v} \in \mathbb{S}$):

1. **Axis directions (`CaseVerticalAxis`)**: for $\vec{v} \in \{(-1, 0), (1, 0)\}$, the orthogonal
   complement $\langle \vec{v} \rangle^\perp = \langle e_0 \rangle^\perp$ reduces via coordinate
   hyperplane restriction and clopen slice decomposition to
   `MulAction.meanDim (Multiplicative ℤ) Z`.
2. **Off-axis directions (`CaseOffAxis`)**: for
   $\vec{v} \in \mathbb{S} \setminus \{(-1, 0), (1, 0)\}$, the nonvanishing second coordinate
   $v_1 \neq 0$ bounds vertical column heights in `tubeCube 2 1 ⟨v⟩^⊥ N` uniformly by
   $\lceil 2 / |v_1| \rceil + 1$; partitioning into $(2M + 1)$-separated residue classes bounds
   cover degrees uniformly in $N$, yielding directional mean dimension $0$.

## Main declarations

- `Papers.arxiv_2108_06308.meanDim_restrict_zero_onePoint`,
  `Papers.arxiv_2108_06308.directionalMeanDim_onePoint_eq_mulAction_meanDim`.
- `Papers.arxiv_2108_06308.coverDeg_dynCoverJoin_onePoint_le_of_gap`,
  `Papers.arxiv_2108_06308.coverDeg_dynCoverJoin_tubeCube_le_const`,
  `Papers.arxiv_2108_06308.directionalMeanDim_onePoint_eq_zero_of_ne`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2108.06308v2`, Section 3,
lines 244–295):
- Off-axis vanishing (`Case 1`, lines 244–279): `coverDeg_dynCoverJoin_onePoint_le_of_gap`,
  `coverDeg_dynCoverJoin_tubeCube_le_const`, `directionalMeanDim_onePoint_eq_zero_of_ne`.
- Axis evaluation (`Case 2`, lines 281–295): `meanDim_restrict_zero_onePoint`,
  `directionalMeanDim_onePoint_eq_mulAction_meanDim`.

## Formalization notes

Evaluates directional mean dimension on the coordinate-transposed action `onePointProdAction`
repairing Equation `(3.3)` (line 236) of `arXiv:2108.06308v2`; see
`README.md#formalization-notes` and `Papers.arxiv_2108_06308.Discontinuity`.
-/

@[expose] public section

open Filter Set Topology TopologicalSpace
open scoped BigOperators ENNReal Pointwise

namespace Papers.arxiv_2108_06308

section CaseVerticalAxis

private lemma span_orth_eq_orth_single_zero {v : EuclideanSpace ℝ (Fin 2)}
    (hv : v ∈ ({WithLp.toLp 2 ![(-1 : ℝ), 0], WithLp.toLp 2 ![(1 : ℝ), 0]} :
      Set (EuclideanSpace ℝ (Fin 2)))) :
    (Submodule.span ℝ ({v} : Set (EuclideanSpace ℝ (Fin 2))))ᗮ =
      (Submodule.span ℝ ({EuclideanSpace.single (0 : Fin 2) (1 : ℝ)} :
        Set (EuclideanSpace ℝ (Fin 2))))ᗮ := by
  have hsingle : WithLp.toLp 2 ![(1 : ℝ), 0] = EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
    ext i; fin_cases i <;> simp
  have hneg : WithLp.toLp 2 ![(-1 : ℝ), 0] =
      (-1 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
    ext i; fin_cases i <;> simp
  rcases hv with rfl | rfl
  · rw [hneg, Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr (by norm_num))]
  · rw [hsingle]

private lemma restrictCoordHyperplane_zero_vadd_some {Z : Type*} [MulAction (Multiplicative ℤ) Z]
    (n : Fin 1 → ℤ) (z : Z) (i : ℤ) :
    @VAdd.vadd (Fin 1 → ℤ) (OnePoint (Z × ℤ))
        (@restrictCoordHyperplane 2 (OnePoint (Z × ℤ)) (onePointProdAction Z) 0).toVAdd
        n (OnePoint.some (z, i)) =
      OnePoint.some (Multiplicative.ofAdd (n 0) • z, i) := by
  change OnePoint.some (Multiplicative.ofAdd (coordHyperplaneIncl (0 : Fin 2) n 1) • z,
    coordHyperplaneIncl (0 : Fin 2) n 0 + i) = _
  rw [coordHyperplaneIncl_apply_self, zero_add]
  have h1 : coordHyperplaneIncl (0 : Fin 2) n 1 = n 0 := by
    simpa using coordHyperplaneIncl_apply_succAbove (0 : Fin 2) n 0
  rw [h1]

private lemma restrictCoordHyperplane_zero_vadd_tail {Z : Type*} [MulAction (Multiplicative ℤ) Z]
    (M : ℕ) (v : Fin 1 → ℤ) :
    (@VAdd.vadd (Fin 1 → ℤ) (OnePoint (Z × ℤ))
        (@restrictCoordHyperplane 2 (OnePoint (Z × ℤ)) (onePointProdAction Z) 0).toVAdd v ·) ''
        onePointTail Z M =
      onePointTail Z M := by
  let _ : AddAction (Fin 2 → ℤ) (OnePoint (Z × ℤ)) := onePointProdAction Z
  let _ : AddAction (Fin 1 → ℤ) (OnePoint (Z × ℤ)) := restrictCoordHyperplane (k := 2) 0
  let I : Finset ℤ := Finset.Icc (-(M : ℤ)) M
  rw [onePointTail_def]
  change (v +ᵥ ·) '' (OnePoint.some '' (Set.univ ×ˢ (I : Set ℤ)))ᶜ =
    (OnePoint.some '' (Set.univ ×ˢ (I : Set ℤ)))ᶜ
  rw [vadd_image_compl v]; congr 1
  ext y; simp only [Set.mem_image]
  constructor
  · rintro ⟨_, ⟨⟨z, i⟩, ⟨_, hi⟩, rfl⟩, hy⟩
    exact ⟨(Multiplicative.ofAdd (v 0) • z, i), ⟨Set.mem_univ _, hi⟩,
      hy ▸ (restrictCoordHyperplane_zero_vadd_some v z i).symm⟩
  · rintro ⟨⟨z, i⟩, ⟨_, hi⟩, rfl⟩
    refine ⟨OnePoint.some (Multiplicative.ofAdd (-v 0) • z, i),
      ⟨(Multiplicative.ofAdd (-v 0) • z, i), ⟨Set.mem_univ _, hi⟩, rfl⟩, ?_⟩
    change @VAdd.vadd (Fin 1 → ℤ) (OnePoint (Z × ℤ)) (restrictCoordHyperplane (k := 2) 0).toVAdd v
      (OnePoint.some (Multiplicative.ofAdd (-v 0) • z, i)) = OnePoint.some (z, i)
    rw [restrictCoordHyperplane_zero_vadd_some, ← mul_smul, ← ofAdd_add]; simp

private lemma meanDim_restrict_zero_onePoint_le {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
    [MulAction (Multiplicative ℤ) Z] [ContinuousConstSMul (Multiplicative ℤ) Z] :
    @meanDim 1 (OnePoint (Z × ℤ)) _
        (@restrictCoordHyperplane 2 (OnePoint (Z × ℤ)) (onePointProdAction Z) 0) ≤
      @meanDim 1 Z _ (addActionFinOneOfMulAction Z) := by
  classical
  let _ : AddAction (Fin 2 → ℤ) (OnePoint (Z × ℤ)) := onePointProdAction Z
  let instR : AddAction (Fin 1 → ℤ) (OnePoint (Z × ℤ)) := restrictCoordHyperplane (k := 2) 0
  let instZ : AddAction (Fin 1 → ℤ) Z := addActionFinOneOfMulAction Z
  have hccX := continuousConstVAdd_onePointProdAction Z
  have hccR := continuousConstVAdd_restrictCoordHyperplane (X := OnePoint (Z × ℤ)) (0 : Fin 2)
  have hccZ := continuousConstVAdd_finOne_of_mulAction Z
  rw [@meanDim_def 1 (OnePoint (Z × ℤ)) _ instR]; refine iSup₂_le fun 𝒰 ⟨h𝒰o, h𝒰c⟩ ↦ ?_
  obtain ⟨M, α, hαo, hαc, href⟩ := exists_onePointCover_refines h𝒰o h𝒰c
  let 𝒱 := onePointCover M α
  have h𝒱o : ∀ V ∈ 𝒱, IsOpen V := fun _ hV ↦ isOpen_mem_onePointCover M hαo hV
  have h𝒱c : (⋃ V ∈ 𝒱, V) = Set.univ := biUnion_onePointCover_eq_univ M hαc
  let I : Finset ℤ := Finset.Icc (-(M : ℤ)) M
  let D : Option I → Set (OnePoint (Z × ℤ)) := fun d ↦ match d with
    | none => onePointTail Z M | some i => OnePoint.some '' (Set.univ ×ˢ ({i.1} : Set ℤ))
  obtain ⟨hDo, hDdisj, hDcov⟩ := onePoint_slice_partition (Z := Z) M
  have hdeg_le : ∀ N : ℕ, TopologicalSpace.coverDeg (@dynCoverJoin 1 (OnePoint (Z × ℤ))
      instR.toVAdd (Dynamics.intCube 1 N) 𝒰) ≤
      TopologicalSpace.coverDeg (@dynCoverJoin 1 Z instZ.toVAdd (Dynamics.intCube 1 N) α) :=
    fun N ↦ by
    let 𝒲 := @dynCoverJoin 1 (OnePoint (Z × ℤ)) instR.toVAdd (Dynamics.intCube 1 N) 𝒱
    have h𝒲o : ∀ W ∈ 𝒲, IsOpen W := @isOpen_mem_dynCoverJoin 1 (OnePoint (Z × ℤ)) _ instR
      hccR (Dynamics.intCube 1 N) 𝒱 h𝒱o
    have h𝒲c : (⋃ W ∈ 𝒲, W) = Set.univ := @biUnion_dynCoverJoin_eq_univ 1 (OnePoint (Z × ℤ))
      instR (Dynamics.intCube 1 N) 𝒱 h𝒱c
    refine (TopologicalSpace.coverDeg_mono_refinement h𝒲o h𝒲c
      (@dynCoverJoin_refines_of_refines 1 (OnePoint (Z × ℤ)) instR.toVAdd
        (Dynamics.intCube 1 N) 𝒱 𝒰 href)).trans ?_
    rw [TopologicalSpace.coverDeg_eq_sup_of_pairwiseDisjoint_isOpen Finset.univ hDo hDdisj hDcov
      h𝒲o h𝒲c]
    refine Finset.sup_le fun d _ ↦ ?_
    cases d with
    | none =>
      have htail : ∀ v : Fin 1 → ℤ, (@VAdd.vadd (Fin 1 → ℤ) (OnePoint (Z × ℤ)) instR.toVAdd v ·)
          '' onePointTail Z M = onePointTail Z M := restrictCoordHyperplane_zero_vadd_tail M
      have hmem_onePointTail : (⋂ n : ↥(Dynamics.intCube 1 N),
          (@VAdd.vadd (Fin 1 → ℤ) (OnePoint (Z × ℤ)) instR.toVAdd n.1 ·) '' onePointTail Z M) =
          onePointTail Z M := by
        ext x; simp only [Set.mem_iInter, Subtype.forall, Dynamics.mem_intCube_iff]
        exact ⟨fun h ↦ by have h0 := h 0 (fun j ↦ by fin_cases j; simp); rwa [htail 0] at h0,
          fun hx a _ ↦ by rw [htail a]; exact hx⟩
      have huniv_mem : Set.univ ∈ TopologicalSpace.coverPreimage (Subtype.val : D none → _) 𝒲 :=
        TopologicalSpace.mem_coverPreimage_iff.mpr ⟨onePointTail Z M,
          (@mem_dynCoverJoin_iff 1 (OnePoint (Z × ℤ)) instR.toVAdd).mpr
            ⟨fun _ ↦ onePointTail Z M, fun _ ↦ mem_onePointCover_iff.mpr (Or.inl rfl),
              hmem_onePointTail⟩, by ext x; exact iff_of_true x.2 trivial⟩
      exact (@TopologicalSpace.coverDeg_mono_refinement (D none) _
        ({Set.univ} : Finset (Set (D none))) _
        (fun _ hV ↦ by rw [Finset.mem_singleton.mp hV]; exact isOpen_univ) (by simp)
        fun _ hV ↦ ⟨Set.univ, huniv_mem, by rw [Finset.mem_singleton.mp hV]⟩).trans (by simp)
    | some i =>
      let π_i : D (some i) → Z := fun x ↦ (Classical.choose x.2).1
      have hπ_val : ∀ x : D (some i), OnePoint.some (π_i x, i.1) = x.1 := fun x ↦ by
        have hspec := Classical.choose_spec x.2
        have hhj : (Classical.choose x.2).2 = i.1 := Set.mem_singleton_iff.mp hspec.1.2
        exact (congrArg (fun k : ℤ ↦ OnePoint.some (π_i x, k)) hhj.symm).trans hspec.2
      have hπ_cont : Continuous π_i := continuous_def.mpr fun U hU ↦ by
        have hpre : π_i ⁻¹' U = (Subtype.val : D (some i) → _) ⁻¹'
            (OnePoint.some '' (U ×ˢ ({i.1} : Set ℤ))) := by
          ext x; simp only [Set.mem_preimage, Set.mem_image, Set.mem_prod, Set.mem_singleton_iff]
          exact ⟨fun hx ↦ ⟨(π_i x, i.1), ⟨hx, rfl⟩, hπ_val x⟩,
            fun ⟨⟨z, j⟩, ⟨hzU, hj⟩, hEq⟩ ↦ by
              subst hj
              have h1 := congrArg Prod.fst (OnePoint.coe_eq_coe.mp
                (show ((π_i x, i.1) : OnePoint (Z × ℤ)) = ((z, i.1) : OnePoint (Z × ℤ)) from
                  (hπ_val x).trans hEq.symm))
              dsimp at h1 hzU; rw [h1]; exact hzU⟩
        rw [hpre]
        exact (OnePoint.isOpen_image_coe.mpr (hU.prod (isOpen_discrete _))).preimage
          continuous_subtype_val
      let 𝒲_Z := @dynCoverJoin 1 Z instZ.toVAdd (Dynamics.intCube 1 N) α
      have h𝒲Z_o : ∀ W ∈ 𝒲_Z, IsOpen W := @isOpen_mem_dynCoverJoin 1 Z _ instZ hccZ _ _ hαo
      have h𝒲Z_c : (⋃ W ∈ 𝒲_Z, W) = Set.univ := @biUnion_dynCoverJoin_eq_univ 1 Z instZ _ _ hαc
      refine (TopologicalSpace.coverDeg_mono_refinement
        (TopologicalSpace.isOpen_mem_coverPreimage hπ_cont h𝒲Z_o)
        (TopologicalSpace.biUnion_coverPreimage_eq_univ h𝒲Z_c) fun V hV ↦ ?_).trans
        (TopologicalSpace.coverDeg_coverPreimage_le hπ_cont h𝒲Z_o h𝒲Z_c)
      obtain ⟨W, hW, rfl⟩ := TopologicalSpace.mem_coverPreimage_iff.mp hV
      obtain ⟨f, hf, rfl⟩ := (@mem_dynCoverJoin_iff 1 Z instZ.toVAdd).mp hW
      let g : ↥(Dynamics.intCube 1 N) → Set (OnePoint (Z × ℤ)) := fun n ↦
        OnePoint.some '' (f n ×ˢ ({i.1} : Set ℤ))
      refine ⟨(Subtype.val : D (some i) → _) ⁻¹' (⋂ n : ↥(Dynamics.intCube 1 N),
          (@VAdd.vadd (Fin 1 → ℤ) (OnePoint (Z × ℤ)) instR.toVAdd n.1 ·) '' g n),
        TopologicalSpace.mem_coverPreimage_iff.mpr ⟨_, (@mem_dynCoverJoin_iff 1 (OnePoint (Z × ℤ))
          instR.toVAdd).mpr ⟨g, fun n ↦ mem_onePointCover_iff.mpr
            (Or.inr ⟨f n, hf n, i.1, i.2, rfl⟩), rfl⟩, rfl⟩,
        fun x hx ↦ Set.mem_iInter.mpr fun n ↦ ?_⟩
      obtain ⟨z, hz, hz_eq⟩ := Set.mem_iInter.mp hx n
      refine ⟨OnePoint.some (z, i.1), ⟨(z, i.1), ⟨hz, rfl⟩, rfl⟩, ?_⟩
      change @VAdd.vadd (Fin 1 → ℤ) (OnePoint (Z × ℤ)) instR.toVAdd n.1 (OnePoint.some (z, i.1)) =
        x.1
      rw [restrictCoordHyperplane_zero_vadd_some]
      exact (congrArg (fun u ↦ OnePoint.some (u, i.1)) hz_eq).trans (hπ_val x)
  refine le_trans ?_ (le_iSup₂ (f := fun A (_ : (∀ U ∈ A, IsOpen U) ∧ (⋃ U ∈ A, U) = Set.univ) ↦
    @meanDimCover 1 Z _ instZ A) α ⟨hαo, hαc⟩)
  rw [@meanDimCover_def 1 (OnePoint (Z × ℤ)) _ instR, @meanDimCover_def 1 Z _ instZ]
  exact Filter.liminf_le_liminf (Filter.Eventually.of_forall fun N ↦
    ENNReal.div_le_div_right (Nat.cast_le.mpr (hdeg_le N)) _)

private lemma meanDim_restrict_zero_onePoint_ge {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
    [Nonempty Z] [MulAction (Multiplicative ℤ) Z] [ContinuousConstSMul (Multiplicative ℤ) Z] :
    @meanDim 1 Z _ (addActionFinOneOfMulAction Z) ≤
      @meanDim 1 (OnePoint (Z × ℤ)) _
        (@restrictCoordHyperplane 2 (OnePoint (Z × ℤ)) (onePointProdAction Z) 0) := by
  classical
  let _ : AddAction (Fin 2 → ℤ) (OnePoint (Z × ℤ)) := onePointProdAction Z
  let instR : AddAction (Fin 1 → ℤ) (OnePoint (Z × ℤ)) := restrictCoordHyperplane (k := 2) 0
  let instZ : AddAction (Fin 1 → ℤ) Z := addActionFinOneOfMulAction Z
  have hccX := continuousConstVAdd_onePointProdAction Z
  have hccR := continuousConstVAdd_restrictCoordHyperplane (X := OnePoint (Z × ℤ)) (0 : Fin 2)
  rw [@meanDim_def 1 Z _ instZ]; refine iSup₂_le fun α ⟨hαo, hαc⟩ ↦ ?_
  let D₀ : Set (OnePoint (Z × ℤ)) := OnePoint.some '' (Set.univ ×ˢ ({(0 : ℤ)} : Set ℤ))
  have hD₀_closed : IsClosed D₀ := OnePoint.isClosed_image_coe.mpr
    ⟨isClosed_univ.prod isClosed_singleton, isCompact_univ.prod isCompact_singleton⟩
  let 𝒰_α : Finset (Set (OnePoint (Z × ℤ))) :=
    insert D₀ᶜ (α.image fun A ↦ OnePoint.some '' (A ×ˢ ({(0 : ℤ)} : Set ℤ)))
  have h𝒰o : ∀ U ∈ 𝒰_α, IsOpen U := fun U hU ↦ (Finset.mem_insert.mp hU).elim
    (fun h ↦ h ▸ hD₀_closed.isOpen_compl) fun h ↦ by
      obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp h
      exact OnePoint.isOpen_image_coe.mpr ((hαo A hA).prod (isOpen_discrete _))
  have h𝒰c : (⋃ U ∈ 𝒰_α, U) = Set.univ := Set.eq_univ_of_forall fun x ↦ by
    by_cases hx : x ∈ D₀
    · rcases hx with ⟨⟨z, i⟩, ⟨_, hi⟩, rfl⟩; rw [Set.mem_singleton_iff] at hi; subst hi
      obtain ⟨A, hA, hzA⟩ := Set.mem_iUnion₂.mp (hαc ▸ Set.mem_univ z)
      exact Set.mem_iUnion₂.mpr ⟨OnePoint.some '' (A ×ˢ ({(0 : ℤ)} : Set ℤ)),
        Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hA), ⟨(z, 0), ⟨hzA, rfl⟩, rfl⟩⟩
    · exact Set.mem_iUnion₂.mpr ⟨D₀ᶜ, Finset.mem_insert_self _ _, hx⟩
  let ι₀ : Z → OnePoint (Z × ℤ) := fun z ↦ OnePoint.some (z, 0)
  have hι₀_cont : Continuous ι₀ :=
    OnePoint.continuous_coe.comp (continuous_id.prodMk continuous_const)
  have hdeg_le : ∀ N : ℕ,
      TopologicalSpace.coverDeg (@dynCoverJoin 1 Z instZ.toVAdd (Dynamics.intCube 1 N) α) ≤
        TopologicalSpace.coverDeg (@dynCoverJoin 1 (OnePoint (Z × ℤ)) instR.toVAdd
          (Dynamics.intCube 1 N) 𝒰_α) := fun N ↦ by
    let 𝒲 := @dynCoverJoin 1 (OnePoint (Z × ℤ)) instR.toVAdd (Dynamics.intCube 1 N) 𝒰_α
    have h𝒲o : ∀ W ∈ 𝒲, IsOpen W := @isOpen_mem_dynCoverJoin 1 (OnePoint (Z × ℤ)) _ instR
      hccR (Dynamics.intCube 1 N) 𝒰_α h𝒰o
    have h𝒲c : (⋃ W ∈ 𝒲, W) = Set.univ := @biUnion_dynCoverJoin_eq_univ 1 (OnePoint (Z × ℤ))
      instR (Dynamics.intCube 1 N) 𝒰_α h𝒰c
    obtain ⟨z₀⟩ := ‹Nonempty Z›
    obtain ⟨A₀, hA₀, -⟩ := Set.mem_iUnion₂.mp (hαc ▸ Set.mem_univ z₀)
    refine (TopologicalSpace.coverDeg_mono_refinement
      (TopologicalSpace.isOpen_mem_coverPreimage hι₀_cont h𝒲o)
      (TopologicalSpace.biUnion_coverPreimage_eq_univ h𝒲c) fun V hV ↦ ?_).trans
      (TopologicalSpace.coverDeg_coverPreimage_le hι₀_cont h𝒲o h𝒲c)
    obtain ⟨W, hW, rfl⟩ := TopologicalSpace.mem_coverPreimage_iff.mp hV
    obtain ⟨f, hf, rfl⟩ := (@mem_dynCoverJoin_iff 1 (OnePoint (Z × ℤ)) instR.toVAdd).mp hW
    by_cases hcompl : ∃ n : ↥(Dynamics.intCube 1 N), f n = D₀ᶜ
    · obtain ⟨n₀, hn₀⟩ := hcompl
      refine ⟨_, (@mem_dynCoverJoin_iff 1 Z instZ.toVAdd).mpr ⟨fun _ ↦ A₀, fun _ ↦ hA₀, rfl⟩,
        fun z hz ↦ ?_⟩
      obtain ⟨y, hy, hyz⟩ := Set.mem_iInter.mp hz n₀; rw [hn₀] at hy; exfalso; apply hy
      rw [show y = @VAdd.vadd (Fin 1 → ℤ) (OnePoint (Z × ℤ)) instR.toVAdd (-n₀.1) (ι₀ z) by
        rw [← hyz]; exact (@neg_vadd_vadd (Fin 1 → ℤ) (OnePoint (Z × ℤ)) _ instR n₀.1 y).symm,
        restrictCoordHyperplane_zero_vadd_some]
      exact ⟨(Multiplicative.ofAdd (-n₀.1 0) • z, 0), ⟨Set.mem_univ _, rfl⟩, rfl⟩
    · push Not at hcompl
      have hpick : ∀ n : ↥(Dynamics.intCube 1 N),
          ∃ A ∈ α, OnePoint.some '' (A ×ˢ ({(0 : ℤ)} : Set ℤ)) = f n := fun n ↦
        (Finset.mem_insert.mp (hf n)).elim (fun hc ↦ (hcompl n hc).elim) Finset.mem_image.mp
      choose g hgα hgeq using hpick
      refine ⟨⋂ n : ↥(Dynamics.intCube 1 N), (@VAdd.vadd (Fin 1 → ℤ) Z instZ.toVAdd n.1 ·) '' g n,
        (@mem_dynCoverJoin_iff 1 Z instZ.toVAdd).mpr ⟨g, hgα, rfl⟩,
        fun z hz ↦ Set.mem_iInter.mpr fun n ↦ ?_⟩
      obtain ⟨y, hy, hyz⟩ := Set.mem_iInter.mp hz n; rw [← hgeq n] at hy
      obtain ⟨⟨w, j⟩, ⟨hw, hj⟩, rfl⟩ := hy; rw [Set.mem_singleton_iff] at hj; subst hj
      change @VAdd.vadd (Fin 1 → ℤ) (OnePoint (Z × ℤ)) instR.toVAdd n.1 (OnePoint.some (w, 0)) =
        ι₀ z at hyz
      rw [restrictCoordHyperplane_zero_vadd_some] at hyz
      exact ⟨w, hw, by
        change Multiplicative.ofAdd (n.1 0) • w = z; dsimp [ι₀] at hyz
        exact congrArg Prod.fst (OnePoint.coe_eq_coe.mp
          (show ((Multiplicative.ofAdd (n.1 0) • w, (0 : ℤ)) : OnePoint (Z × ℤ)) =
            ((z, (0 : ℤ)) : OnePoint (Z × ℤ)) from hyz))⟩
  refine le_trans ?_ (le_iSup₂ (f := fun U (_ : (∀ W ∈ U, IsOpen W) ∧ (⋃ W ∈ U, W) = Set.univ) ↦
    @meanDimCover 1 (OnePoint (Z × ℤ)) _ instR U) 𝒰_α ⟨h𝒰o, h𝒰c⟩)
  rw [@meanDimCover_def 1 Z _ instZ, @meanDimCover_def 1 (OnePoint (Z × ℤ)) _ instR]
  exact Filter.liminf_le_liminf (Filter.Eventually.of_forall fun N ↦
    ENNReal.div_le_div_right (Nat.cast_le.mpr (hdeg_le N)) _)

/-- The 1D mean dimension of `OnePoint (Z × ℤ)` restricted to `{0} × ℤ`
(`restrictCoordHyperplane 0`) equals the 1D mean dimension of `Z` under
`addActionFinOneOfMulAction Z`. -/
theorem meanDim_restrict_zero_onePoint {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
    [Nonempty Z] [MulAction (Multiplicative ℤ) Z] [ContinuousConstSMul (Multiplicative ℤ) Z] :
    @meanDim 1 (OnePoint (Z × ℤ)) _
        (@restrictCoordHyperplane 2 (OnePoint (Z × ℤ)) (onePointProdAction Z) 0) =
      @meanDim 1 Z _ (addActionFinOneOfMulAction Z) :=
  le_antisymm meanDim_restrict_zero_onePoint_le meanDim_restrict_zero_onePoint_ge

/-- **Axis directional mean dimension of `onePointProdAction Z`**: for $\vec{v} \in
\{(-1, 0), (1, 0)\}$ and any compatible metric `mX` on `OnePoint (Z × ℤ)`, the directional mean
dimension along $\langle \vec{v} \rangle^\perp$ equals `MulAction.meanDim (Multiplicative ℤ) Z`. -/
theorem directionalMeanDim_onePoint_eq_mulAction_meanDim {Z : Type*} [TopologicalSpace Z]
    [CompactSpace Z] [T2Space Z] [SecondCountableTopology Z] [Nonempty Z]
    [MulAction (Multiplicative ℤ) Z] [ContinuousConstSMul (Multiplicative ℤ) Z]
    (mX : MetricSpace (OnePoint (Z × ℤ)))
    (hmX : mX.toUniformSpace.toTopologicalSpace = OnePoint.instTopologicalSpace)
    (hcv : @ContinuousConstVAdd (Fin 2 → ℤ) (OnePoint (Z × ℤ))
      mX.toUniformSpace.toTopologicalSpace (onePointProdAction Z).toVAdd)
    {v : EuclideanSpace ℝ (Fin 2)}
    (hv : v ∈ ({WithLp.toLp 2 ![(-1 : ℝ), 0], WithLp.toLp 2 ![(1 : ℝ), 0]} :
      Set (EuclideanSpace ℝ (Fin 2)))) :
    @directionalMeanDim 2 (OnePoint (Z × ℤ)) mX (onePointProdAction Z) hcv
      (Submodule.span ℝ ({v} : Set (EuclideanSpace ℝ (Fin 2))))ᗮ =
        MulAction.meanDim (Multiplicative ℤ) Z := by
  let _ : MetricSpace Z := TopologicalSpace.metrizableSpaceMetric Z
  have hC : @CompactSpace (OnePoint (Z × ℤ)) mX.toUniformSpace.toTopologicalSpace :=
    hmX.symm ▸ inferInstance
  rw [span_orth_eq_orth_single_zero hv,
    @directionalMeanDim_orth_single_eq_meanDim 2 (OnePoint (Z × ℤ)) mX hC (onePointProdAction Z)
      hcv (0 : Fin 2), hmX, meanDim_restrict_zero_onePoint, meanDim_one_eq_mulAction_meanDim]

end CaseVerticalAxis

section CaseOffAxis

private lemma coord_one_ne_zero_of_mem_sphere_diff {v : EuclideanSpace ℝ (Fin 2)}
    (hv : v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 \
      ({WithLp.toLp 2 ![(-1 : ℝ), 0], WithLp.toLp 2 ![(1 : ℝ), 0]} :
        Set (EuclideanSpace ℝ (Fin 2)))) :
    v 1 ≠ 0 ∧ ‖v‖ = 1 := by
  have hnorm : ‖v‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hv.1
  refine ⟨fun hv1 ↦ hv.2 ?_, hnorm⟩
  have hsq : (v 0) ^ 2 + (v 1) ^ 2 = 1 := by
    have h := congrArg (· ^ 2) hnorm
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at h; simpa using h
  rw [hv1, zero_pow two_ne_zero, add_zero] at hsq
  rcases sq_eq_one_iff.mp hsq with hv0 | hv0
  · exact Or.inr (by ext i; fin_cases i <;> simp [hv0, hv1])
  · exact Or.inl (by ext i; fin_cases i <;> simp [hv0, hv1])

private lemma abs_inner_lt_of_mem_tubeCube {v : EuclideanSpace ℝ (Fin 2)} (hv_norm : ‖v‖ = 1)
    {N : ℕ} {u : Fin 2 → ℤ}
    (hu : u ∈ tubeCube 2 1 (Submodule.span ℝ ({v} : Set (EuclideanSpace ℝ (Fin 2))))ᗮ N) :
    |(u 0 : ℝ) * v 0 + (u 1 : ℝ) * v 1| < 1 := by
  obtain ⟨w, hw, hdist⟩ := (Dynamics.mem_latticeTube_iff).mp (mem_tubeCube_iff.mp hu).2
  have hw_inn : inner ℝ w v = 0 := (Submodule.mem_orthogonal_singleton_iff_inner_left).mp hw
  have hcs : |inner ℝ (Dynamics.intVecToEuclidean u - w) v| ≤
      ‖Dynamics.intVecToEuclidean u - w‖ * ‖v‖ := abs_real_inner_le_norm _ _
  rw [inner_sub_left, hw_inn, sub_zero, hv_norm, mul_one, ← dist_eq_norm] at hcs
  have hinner : inner ℝ (Dynamics.intVecToEuclidean u) v =
      (u 0 : ℝ) * v 0 + (u 1 : ℝ) * v 1 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [Dynamics.intVecToEuclidean_apply, mul_comm]
  rw [hinner] at hcs; exact hcs.trans_lt hdist

private lemma onePoint_vadd_tail_eq {Z : Type*} [MulAction (Multiplicative ℤ) Z] (M : ℕ)
    (p : Fin 2 → ℤ) :
    (@VAdd.vadd (Fin 2 → ℤ) (OnePoint (Z × ℤ)) (onePointProdAction Z).toVAdd p ·) ''
        onePointTail Z M =
      (OnePoint.some '' (Set.univ ×ˢ (Finset.Icc (p 0 - M) (p 0 + M) : Set ℤ)))ᶜ := by
  let _ : AddAction (Fin 2 → ℤ) (OnePoint (Z × ℤ)) := onePointProdAction Z
  rw [onePointTail_def]
  change (p +ᵥ ·) ''
      (OnePoint.some '' (Set.univ ×ˢ (Finset.Icc (-(M : ℤ)) M : Set ℤ)) :
        Set (OnePoint (Z × ℤ)))ᶜ = _
  rw [vadd_image_compl p]; congr 1
  ext y; simp only [Set.mem_image]
  constructor
  · rintro ⟨_, ⟨⟨z, i⟩, ⟨_, hi⟩, rfl⟩, hy⟩
    rw [Finset.mem_coe, Finset.mem_Icc] at hi
    exact ⟨(Multiplicative.ofAdd (p 1) • z, p 0 + i),
      ⟨Set.mem_univ _, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩, hy ▸ rfl⟩
  · rintro ⟨⟨z, j⟩, ⟨_, hj⟩, rfl⟩
    rw [Finset.mem_coe, Finset.mem_Icc] at hj
    refine ⟨OnePoint.some (Multiplicative.ofAdd (-p 1) • z, j - p 0),
      ⟨(Multiplicative.ofAdd (-p 1) • z, j - p 0),
        ⟨Set.mem_univ _, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩, rfl⟩, ?_⟩
    change OnePoint.some (Multiplicative.ofAdd (p 1) • (Multiplicative.ofAdd (-p 1) • z),
      p 0 + (j - p 0)) = OnePoint.some (z, j)
    rw [← mul_smul, ← ofAdd_add]; simp

/-- Cover-degree bound for `dynCoverJoin F (onePointCover M α)` whenever distinct lattice vectors
in `F` have first coordinates separated by at least $2M + 1$. -/
theorem coverDeg_dynCoverJoin_onePoint_le_of_gap {Z : Type*} [TopologicalSpace Z]
    [CompactSpace Z] [MulAction (Multiplicative ℤ) Z] [ContinuousConstSMul (Multiplicative ℤ) Z]
    (M : ℕ) {α : Finset (Set Z)} (hαo : ∀ A ∈ α, IsOpen A) (hαc : (⋃ A ∈ α, A) = Set.univ)
    {F : Finset (Fin 2 → ℤ)}
    (hgap : ∀ p ∈ F, ∀ q ∈ F, p ≠ q → (2 * (M : ℤ) + 1) ≤ |p 0 - q 0|) :
    @TopologicalSpace.coverDeg (OnePoint (Z × ℤ)) _
      (@dynCoverJoin 2 (OnePoint (Z × ℤ)) (onePointProdAction Z).toVAdd F (onePointCover M α)) ≤
      α.card := by
  classical
  let _ : AddAction (Fin 2 → ℤ) (OnePoint (Z × ℤ)) := onePointProdAction Z
  let 𝒱 := onePointCover M α
  let activeRange : (Fin 2 → ℤ) → Finset ℤ := fun p ↦ Finset.Icc (p 0 - M) (p 0 + M)
  have hdisj_range : ∀ p ∈ F, ∀ q ∈ F, p ≠ q → Disjoint (activeRange p) (activeRange q) :=
    fun p hp q hq hne ↦ Finset.disjoint_left.mpr fun j hjp hjq ↦ by
      rw [Finset.mem_Icc] at hjp hjq
      have hgap_pq := hgap p hp q hq hne
      have habs : |p 0 - q 0| ≤ 2 * (M : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
      omega
  let U_tail_F : Set (OnePoint (Z × ℤ)) :=
    (OnePoint.some '' (Set.univ ×ˢ (F.biUnion activeRange : Set ℤ)))ᶜ
  have hU_tail_open : IsOpen U_tail_F := by
    dsimp [U_tail_F]; rw [OnePoint.isOpen_compl_image_coe]
    exact ⟨isClosed_univ.prod (Finset.finite_toSet _).isClosed,
      isCompact_univ.prod (Finset.finite_toSet _).isCompact⟩
  let slice : (Fin 2 → ℤ) → Set Z → ℤ → Set (OnePoint (Z × ℤ)) := fun p A i ↦
    OnePoint.some '' (((Multiplicative.ofAdd (p 1) • A) ×ˢ {p 0 + i}))
  let 𝒲 : Finset (Set (OnePoint (Z × ℤ))) :=
    insert U_tail_F ((F ×ˢ α ×ˢ Finset.Icc (-(M : ℤ)) M).image fun t ↦ slice t.1 t.2.1 t.2.2)
  have h𝒲o : ∀ W ∈ 𝒲, IsOpen W := fun W hW ↦ by
    rcases Finset.mem_insert.mp hW with rfl | hW'
    · exact hU_tail_open
    · obtain ⟨⟨p, A, i⟩, hpAi, rfl⟩ := Finset.mem_image.mp hW'
      have hA : A ∈ α := (Finset.mem_product.mp (Finset.mem_product.mp hpAi).2).1
      exact OnePoint.isOpen_image_coe.mpr
        (((hαo A hA).smul (Multiplicative.ofAdd (p 1))).prod (isOpen_discrete _))
  have h𝒲c : (⋃ W ∈ 𝒲, W) = Set.univ := Set.eq_univ_of_forall fun x ↦ by
    induction x using OnePoint.rec with
    | infty => exact Set.mem_iUnion₂.mpr ⟨U_tail_F, Finset.mem_insert_self _ _,
        Set.mem_compl OnePoint.infty_notMem_image_coe⟩
    | coe q =>
      rcases q with ⟨z, j⟩
      by_cases hj : j ∈ F.biUnion activeRange
      · obtain ⟨p, hpF, hjp⟩ := Finset.mem_biUnion.mp hj; rw [Finset.mem_Icc] at hjp
        obtain ⟨A, hA, hzA⟩ :=
          Set.mem_iUnion₂.mp (hαc ▸ Set.mem_univ ((Multiplicative.ofAdd (-p 1)) • z))
        refine Set.mem_iUnion₂.mpr ⟨slice p A (j - p 0),
          Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(p, A, j - p 0),
            Finset.mem_product.mpr ⟨hpF, Finset.mem_product.mpr
              ⟨hA, Finset.mem_Icc.mpr ⟨by dsimp; omega, by dsimp; omega⟩⟩⟩, rfl⟩),
          ⟨(z, j), ⟨⟨(Multiplicative.ofAdd (-p 1)) • z, hzA, by
            change Multiplicative.ofAdd (p 1) • (Multiplicative.ofAdd (-p 1) • z) = z
            rw [← mul_smul, ← ofAdd_add]; simp⟩, by rw [Set.mem_singleton_iff]; omega⟩, rfl⟩⟩
      · refine Set.mem_iUnion₂.mpr ⟨U_tail_F, Finset.mem_insert_self _ _, ?_⟩
        rintro ⟨⟨z', j'⟩, ⟨_, hj'⟩, hEq⟩
        obtain ⟨rfl, rfl⟩ := Option.some.inj hEq; exact hj hj'
  have hv_tail := onePoint_vadd_tail_eq (Z := Z) M
  have href : TopologicalSpace.Refines 𝒲 (dynCoverJoin F 𝒱) := fun W hW ↦ by
    rcases Finset.mem_insert.mp hW with rfl | hW'
    · refine ⟨_, mem_dynCoverJoin_iff.mpr ⟨fun _ ↦ onePointTail Z M,
        fun _ ↦ mem_onePointCover_iff.mpr (Or.inl rfl), rfl⟩,
        fun x hx ↦ Set.mem_iInter.mpr fun q ↦ ?_⟩
      change x ∈ (@VAdd.vadd (Fin 2 → ℤ) (OnePoint (Z × ℤ))
        (onePointProdAction Z).toVAdd q.1 ·) '' onePointTail Z M
      rw [hv_tail q.1]
      rintro ⟨⟨z, j⟩, ⟨_, hj⟩, rfl⟩
      exact hx ⟨(z, j), ⟨Set.mem_univ _,
        Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨q.1, q.2, hj⟩)⟩, rfl⟩
    · obtain ⟨⟨p, A, i⟩, hpAi, rfl⟩ := Finset.mem_image.mp hW'
      have hpF : p ∈ F := (Finset.mem_product.mp hpAi).1
      have hA : A ∈ α := (Finset.mem_product.mp (Finset.mem_product.mp hpAi).2).1
      have hi : i ∈ Finset.Icc (-(M : ℤ)) M :=
        (Finset.mem_product.mp (Finset.mem_product.mp hpAi).2).2
      let f : F → Set (OnePoint (Z × ℤ)) := fun q ↦
        if q.1 = p then OnePoint.some '' (A ×ˢ {i}) else onePointTail Z M
      refine ⟨_, mem_dynCoverJoin_iff.mpr ⟨f, fun q ↦ by
          dsimp [f]; split_ifs
          · exact mem_onePointCover_iff.mpr (Or.inr ⟨A, hA, i, hi, rfl⟩)
          · exact mem_onePointCover_iff.mpr (Or.inl rfl), rfl⟩,
        fun x hx ↦ Set.mem_iInter.mpr fun q ↦ ?_⟩
      dsimp [f]; split_ifs with hqp
      · change x ∈ (q.1 +ᵥ ·) '' (OnePoint.some '' (A ×ˢ {i})); subst hqp
        obtain ⟨⟨z, j⟩, ⟨hzA, hj⟩, rfl⟩ := hx; rw [Set.mem_singleton_iff] at hj; subst hj
        obtain ⟨a, haA, rfl⟩ := hzA
        exact ⟨OnePoint.some (a, i), ⟨(a, i), ⟨haA, rfl⟩, rfl⟩, rfl⟩
      · change x ∈ (@VAdd.vadd (Fin 2 → ℤ) (OnePoint (Z × ℤ))
          (onePointProdAction Z).toVAdd q.1 ·) '' onePointTail Z M
        rw [hv_tail q.1]
        obtain ⟨⟨z, j⟩, ⟨_, hj⟩, rfl⟩ := hx; rw [Set.mem_singleton_iff] at hj; subst hj
        rintro ⟨⟨z', j'⟩, ⟨_, hj'⟩, hEq⟩
        have hj_eq : p 0 + i = j' := (congrArg Prod.snd ((OnePoint.some_eq_iff _ _).mp hEq)).symm
        have hjp : p 0 + i ∈ activeRange p := by rw [Finset.mem_Icc] at hi ⊢; omega
        exact Finset.disjoint_left.mp (hdisj_range p hpF q.1 q.2 (Ne.symm hqp)) hjp (hj_eq ▸ hj')
  have hord : TopologicalSpace.coverOrd 𝒲 ≤ α.card := by
    rw [TopologicalSpace.coverOrd_le_iff]; intro x
    have hmem_slice : ∀ {p : Fin 2 → ℤ} {A : Set Z} {i : ℤ} {z : Z} {j : ℤ},
        i ∈ Finset.Icc (-(M : ℤ)) M → OnePoint.some (z, j) ∈ slice p A i →
        j ∈ activeRange p ∧ i = j - p 0 := fun {p A i z j} hi hxW ↦ by
      obtain ⟨⟨w, k⟩, ⟨_, hk⟩, hEq⟩ := hxW; rw [Set.mem_singleton_iff] at hk; subst hk
      have hj_eq : p 0 + i = j := congrArg Prod.snd ((OnePoint.some_eq_iff _ _).mp hEq)
      exact ⟨by rw [← hj_eq, Finset.mem_Icc]; rw [Finset.mem_Icc] at hi; omega, by omega⟩
    induction x using OnePoint.rec with
    | infty =>
      have hsub : {W : Set (OnePoint (Z × ℤ)) | W ∈ 𝒲 ∧ OnePoint.infty ∈ W} ⊆ {U_tail_F} :=
        fun W ⟨hW, hinf⟩ ↦ (Finset.mem_insert.mp hW).elim id fun hW' ↦ by
          obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hW'
          exact False.elim (OnePoint.infty_notMem_image_coe hinf)
      exact (Set.ncard_le_ncard hsub (Set.finite_singleton _)).trans (by simp)
    | coe r =>
      rcases r with ⟨z, j⟩
      by_cases hj : j ∈ F.biUnion activeRange
      · obtain ⟨p₀, hp₀F, hjp₀⟩ := Finset.mem_biUnion.mp hj
        have hsub : {W : Set (OnePoint (Z × ℤ)) | W ∈ 𝒲 ∧ OnePoint.some (z, j) ∈ W} ⊆
            (fun A : Set Z ↦ slice p₀ A (j - p₀ 0)) '' (α : Set (Set Z)) := by
          intro W ⟨hW, hxW⟩
          rcases Finset.mem_insert.mp hW with rfl | hW'
          · exact False.elim (hxW ⟨(z, j), ⟨Set.mem_univ _, Finset.mem_coe.mpr hj⟩, rfl⟩)
          · obtain ⟨⟨p, A, i⟩, hpAi, rfl⟩ := Finset.mem_image.mp hW'
            have hpF : p ∈ F := (Finset.mem_product.mp hpAi).1
            have hA : A ∈ α := (Finset.mem_product.mp (Finset.mem_product.mp hpAi).2).1
            have hi : i ∈ Finset.Icc (-(M : ℤ)) M :=
              (Finset.mem_product.mp (Finset.mem_product.mp hpAi).2).2
            obtain ⟨hjp, hij⟩ := hmem_slice hi hxW
            have hp_eq : p = p₀ := by
              by_contra hne
              exact Finset.disjoint_left.mp (hdisj_range p hpF p₀ hp₀F hne) hjp hjp₀
            subst hp_eq; rw [hij]; exact ⟨A, hA, rfl⟩
        exact (Set.ncard_le_ncard hsub (α.finite_toSet.image _)).trans
          ((Set.ncard_image_le α.finite_toSet).trans (by simp))
      · have hsub : {W : Set (OnePoint (Z × ℤ)) | W ∈ 𝒲 ∧ OnePoint.some (z, j) ∈ W} ⊆
            {U_tail_F} := fun W ⟨hW, hxW⟩ ↦ (Finset.mem_insert.mp hW).elim id fun hW' ↦ by
          obtain ⟨⟨p, A, i⟩, hpAi, rfl⟩ := Finset.mem_image.mp hW'
          have hpF : p ∈ F := (Finset.mem_product.mp hpAi).1
          have hi : i ∈ Finset.Icc (-(M : ℤ)) M :=
            (Finset.mem_product.mp (Finset.mem_product.mp hpAi).2).2
          exact False.elim (hj (Finset.mem_biUnion.mpr ⟨p, hpF, (hmem_slice hi hxW).1⟩))
        exact (Set.ncard_le_ncard hsub (Set.finite_singleton _)).trans (by simp)
  exact (TopologicalSpace.coverDeg_mono_refinement h𝒲o h𝒲c href).trans
    ((TopologicalSpace.coverDeg_le_coverOrd h𝒲o h𝒲c).trans hord)

/-- Uniform $N$-independent upper bound on the cover degree of `dynCoverJoin (tubeCube 2 1 ⟨v⟩^⊥ N)
(onePointCover M α)` whenever $v_1 \neq 0$ and $\|\vec{v}\| = 1$. -/
theorem coverDeg_dynCoverJoin_tubeCube_le_const {Z : Type*} [TopologicalSpace Z]
    [CompactSpace Z] [T2Space Z] [SecondCountableTopology Z] [MulAction (Multiplicative ℤ) Z]
    [ContinuousConstSMul (Multiplicative ℤ) Z]
    {v : EuclideanSpace ℝ (Fin 2)} (hv1 : v 1 ≠ 0) (hv_norm : ‖v‖ = 1)
    (M : ℕ) {α : Finset (Set Z)} (hαo : ∀ A ∈ α, IsOpen A) (hαc : (⋃ A ∈ α, A) = Set.univ) :
    ∃ K : ℕ, ∀ N : ℕ,
      @TopologicalSpace.coverDeg (OnePoint (Z × ℤ)) _
        (@dynCoverJoin 2 (OnePoint (Z × ℤ)) (onePointProdAction Z).toVAdd
          (tubeCube 2 1 (Submodule.span ℝ ({v} : Set (EuclideanSpace ℝ (Fin 2))))ᗮ N)
          (onePointCover M α)) ≤ K := by
  classical
  have := secondCountable_onePoint_prod_int Z
  let _ : MetricSpace (OnePoint (Z × ℤ)) :=
    TopologicalSpace.metrizableSpaceMetric (OnePoint (Z × ℤ))
  let _ : AddAction (Fin 2 → ℤ) (OnePoint (Z × ℤ)) := onePointProdAction Z
  have hccX := continuousConstVAdd_onePointProdAction Z
  let V : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) :=
    (Submodule.span ℝ ({v} : Set (EuclideanSpace ℝ (Fin 2))))ᗮ
  let L : ℕ := Nat.ceil (2 / |v 1|) + 1
  let W_M : ℕ := 2 * M + 1
  have hW_pos : 0 < W_M := by dsimp [W_M]; omega
  refine ⟨L * W_M * α.card, fun N ↦ ?_⟩
  let col (m : ℤ) : Finset ℤ := ((tubeCube 2 1 V N).filter fun q ↦ q 0 = m).image fun q ↦ q 1
  let n₀ (m : ℤ) : ℤ := if h : (col m).Nonempty then (col m).min' h else 0
  let F_N : Fin L × Fin W_M → Finset (Fin 2 → ℤ) := fun kr ↦
    (tubeCube 2 1 V N).filter fun p ↦
      (p 1 - n₀ (p 0)).toNat = kr.1.1 ∧ p 0 % (W_M : ℤ) = (kr.2.1 : ℤ)
  have hsub : tubeCube 2 1 V N ⊆ (Finset.univ : Finset (Fin L × Fin W_M)).biUnion F_N := by
    intro p hp
    have hp1_col : p 1 ∈ col (p 0) := Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, rfl⟩, rfl⟩
    have hcol_ne : (col (p 0)).Nonempty := ⟨p 1, hp1_col⟩
    have hn₀_def : n₀ (p 0) = (col (p 0)).min' hcol_ne := by simp only [n₀, hcol_ne, ↓reduceDIte]
    have hn₀_mem : n₀ (p 0) ∈ col (p 0) := hn₀_def ▸ Finset.min'_mem (col (p 0)) hcol_ne
    have hn₀_le : n₀ (p 0) ≤ p 1 := hn₀_def ▸ Finset.min'_le (col (p 0)) (p 1) hp1_col
    obtain ⟨q, hq_filt, hq1⟩ := Finset.mem_image.mp hn₀_mem
    obtain ⟨hq_tube, hq0⟩ := Finset.mem_filter.mp hq_filt
    have hp_ineq := abs_inner_lt_of_mem_tubeCube hv_norm hp
    have hq_ineq := abs_inner_lt_of_mem_tubeCube hv_norm hq_tube
    rw [hq0, hq1] at hq_ineq
    have hdiff_abs : |((p 1 : ℝ) - (n₀ (p 0) : ℝ)) * v 1| < 2 := by
      rw [show ((p 1 : ℝ) - (n₀ (p 0) : ℝ)) * v 1 =
          ((p 0 : ℝ) * v 0 + (p 1 : ℝ) * v 1) - ((p 0 : ℝ) * v 0 + (n₀ (p 0) : ℝ) * v 1) by ring]
      exact (abs_sub _ _).trans_lt (by linarith [hp_ineq, hq_ineq])
    have hdiff_lt : ((p 1 - n₀ (p 0) : ℤ) : ℝ) < 2 / |v 1| := by
      rw [abs_mul, abs_of_nonneg (by exact_mod_cast (sub_nonneg.mpr hn₀_le : 0 ≤ p 1 - n₀ (p 0)))]
        at hdiff_abs
      rw [lt_div_iff₀ (abs_pos.mpr hv1)]; simpa using hdiff_abs
    have hj_lt : (p 1 - n₀ (p 0)).toNat < L := by
      have hceil := Nat.le_ceil (2 / |v 1|)
      have hcast : ((p 1 - n₀ (p 0)).toNat : ℝ) = ((p 1 - n₀ (p 0) : ℤ) : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg (sub_nonneg.mpr hn₀_le)
      exact_mod_cast (by dsimp [L]; push_cast; linarith : ((p 1 - n₀ (p 0)).toNat : ℝ) < (L : ℝ))
    have hmod_nonneg : 0 ≤ p 0 % (W_M : ℤ) :=
      Int.emod_nonneg (p 0) (Int.natCast_ne_zero.mpr hW_pos.ne')
    have hmod_lt : (p 0 % (W_M : ℤ)).toNat < W_M := by
      have hlt := Int.emod_lt_of_pos (p 0) (Int.natCast_pos.mpr hW_pos); omega
    refine Finset.mem_biUnion.mpr ⟨(⟨(p 1 - n₀ (p 0)).toNat, hj_lt⟩,
        ⟨(p 0 % (W_M : ℤ)).toNat, hmod_lt⟩), Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨hp, rfl, (Int.toNat_of_nonneg hmod_nonneg).symm⟩⟩
  have hgap : ∀ kr : Fin L × Fin W_M, ∀ p ∈ F_N kr, ∀ q ∈ F_N kr, p ≠ q →
      (2 * (M : ℤ) + 1) ≤ |p 0 - q 0| := fun kr p hp q hq hne ↦ by
    obtain ⟨hp_tube, hp1_eq, hp0_mod⟩ := Finset.mem_filter.mp hp
    obtain ⟨hq_tube, hq1_eq, hq0_mod⟩ := Finset.mem_filter.mp hq
    have hp0_ne : p 0 ≠ q 0 := fun h0 ↦ hne <| by
      have hp1_col : p 1 ∈ col (p 0) :=
        Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hp_tube, rfl⟩, rfl⟩
      have hq1_col : q 1 ∈ col (q 0) :=
        Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨hq_tube, rfl⟩, rfl⟩
      have hp_le : n₀ (p 0) ≤ p 1 := by
        have hne1 : (col (p 0)).Nonempty := ⟨p 1, hp1_col⟩
        simp only [n₀, hne1, ↓reduceDIte]; exact Finset.min'_le _ _ hp1_col
      have hq_le : n₀ (q 0) ≤ q 1 := by
        have hne2 : (col (q 0)).Nonempty := ⟨q 1, hq1_col⟩
        simp only [n₀, hne2, ↓reduceDIte]; exact Finset.min'_le _ _ hq1_col
      have h1 : p 1 - n₀ (p 0) = q 1 - n₀ (q 0) := by
        rw [← Int.toNat_of_nonneg (sub_nonneg.mpr hp_le),
          ← Int.toNat_of_nonneg (sub_nonneg.mpr hq_le), hp1_eq, hq1_eq]
      rw [h0] at h1; ext i; fin_cases i <;> [exact h0; (change p 1 = q 1; omega)]
    have hdvd : (W_M : ℤ) ∣ (p 0 - q 0) :=
      Int.dvd_iff_emod_eq_zero.mpr (by rw [Int.sub_emod, hp0_mod, hq0_mod, sub_self, Int.zero_emod])
    have hdvd_abs : (W_M : ℤ) ∣ |p 0 - q 0| := by
      rcases abs_choice (p 0 - q 0) with h | h <;> rw [h]; exacts [hdvd, hdvd.neg_right]
    have hle := Int.le_of_dvd (abs_pos.mpr (sub_ne_zero.mpr hp0_ne)) hdvd_abs
    dsimp [W_M] at hle; exact hle
  have h𝒱o : ∀ U ∈ onePointCover M α, IsOpen U := fun _ hU ↦ isOpen_mem_onePointCover M hαo hU
  have h𝒱c : (⋃ U ∈ onePointCover M α, U) = Set.univ := biUnion_onePointCover_eq_univ M hαc
  calc TopologicalSpace.coverDeg (dynCoverJoin (tubeCube 2 1 V N) (onePointCover M α))
      ≤ TopologicalSpace.coverDeg (dynCoverJoin
          ((Finset.univ : Finset (Fin L × Fin W_M)).biUnion F_N) (onePointCover M α)) :=
        coverDeg_dynCoverJoin_subset_le hsub h𝒱o h𝒱c
    _ ≤ ∑ kr : Fin L × Fin W_M,
          TopologicalSpace.coverDeg (dynCoverJoin (F_N kr) (onePointCover M α)) :=
        coverDeg_dynCoverJoin_biUnion_le Finset.univ F_N h𝒱o h𝒱c
    _ ≤ ∑ _kr : Fin L × Fin W_M, α.card :=
        Finset.sum_le_sum fun kr _ ↦ coverDeg_dynCoverJoin_onePoint_le_of_gap M hαo hαc (hgap kr)
    _ = L * W_M * α.card := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          Fintype.card_fin, smul_eq_mul]

/-- **Off-axis vanishing of directional mean dimension on `OnePoint (Z × ℤ)`**: for every
$\vec{v} \in \mathbb{S} \setminus \{(-1, 0), (1, 0)\}$ and any compatible metric `mX` on
`OnePoint (Z × ℤ)`, the directional mean dimension along $\langle \vec{v} \rangle^\perp$ is $0$. -/
theorem directionalMeanDim_onePoint_eq_zero_of_ne {Z : Type*} [TopologicalSpace Z]
    [CompactSpace Z] [T2Space Z] [SecondCountableTopology Z] [MulAction (Multiplicative ℤ) Z]
    [ContinuousConstSMul (Multiplicative ℤ) Z]
    (mX : MetricSpace (OnePoint (Z × ℤ)))
    (hmX : mX.toUniformSpace.toTopologicalSpace = OnePoint.instTopologicalSpace)
    (hcv : @ContinuousConstVAdd (Fin 2 → ℤ) (OnePoint (Z × ℤ))
      mX.toUniformSpace.toTopologicalSpace (onePointProdAction Z).toVAdd)
    {v : EuclideanSpace ℝ (Fin 2)}
    (hv : v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 \
      ({WithLp.toLp 2 ![(-1 : ℝ), 0], WithLp.toLp 2 ![(1 : ℝ), 0]} :
        Set (EuclideanSpace ℝ (Fin 2)))) :
    @directionalMeanDim 2 (OnePoint (Z × ℤ)) mX (onePointProdAction Z) hcv
      (Submodule.span ℝ ({v} : Set (EuclideanSpace ℝ (Fin 2))))ᗮ = 0 := by
  let _ : AddAction (Fin 2 → ℤ) (OnePoint (Z × ℤ)) := onePointProdAction Z
  have hC : @CompactSpace (OnePoint (Z × ℤ)) mX.toUniformSpace.toTopologicalSpace :=
    hmX.symm ▸ inferInstance
  obtain ⟨hv1, hv_norm⟩ := coord_one_ne_zero_of_mem_sphere_diff hv
  have hr : Real.sqrt 2 / 2 < (1 : ℝ) := by
    rw [div_lt_one zero_lt_two]
    calc Real.sqrt 2 < Real.sqrt (2 ^ 2) := Real.sqrt_lt_sqrt zero_le_two (by norm_num)
      _ = 2 := Real.sqrt_sq zero_le_two
  rw [@directionalMeanDim_eq_directionalMeanDimCover 2 (OnePoint (Z × ℤ)) mX hC _ hcv _ _ hr,
    @directionalMeanDimCover_def 2 (OnePoint (Z × ℤ)) mX.toUniformSpace.toTopologicalSpace _ _ _,
    hmX]
  have hcc_top := continuousConstVAdd_onePointProdAction Z
  refine iSup₂_eq_bot.mpr fun 𝒰 ⟨h𝒰o, h𝒰c⟩ ↦ ?_; rw [← le_bot_iff]
  obtain ⟨M, α, hαo, hαc, href⟩ := exists_onePointCover_refines h𝒰o h𝒰c
  obtain ⟨K, hK⟩ := coverDeg_dynCoverJoin_tubeCube_le_const hv1 hv_norm M hαo hαc
  let V : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) :=
    (Submodule.span ℝ ({v} : Set (EuclideanSpace ℝ (Fin 2))))ᗮ
  have hv_ne : v ≠ 0 := by intro h0; rw [h0, norm_zero] at hv_norm; norm_num at hv_norm
  have hfinrank : Module.finrank ℝ V = 1 := by
    have hsum := Submodule.finrank_add_finrank_orthogonal
      (Submodule.span ℝ ({v} : Set (EuclideanSpace ℝ (Fin 2))))
    rw [finrank_span_singleton hv_ne, finrank_euclideanSpace_fin] at hsum
    change 1 + Module.finrank ℝ V = 2 at hsum; omega
  obtain ⟨C₁, _, hC₁_pos, _, hvol_bds⟩ := EuclideanSpace.exists_subspaceCubeVol_bounds (k := 2)
    (by omega)
  have hle_seq : ∀ᶠ N in Filter.atTop,
      (TopologicalSpace.coverDeg (dynCoverJoin (tubeCube 2 1 V N) 𝒰) : ℝ≥0∞) /
          ENNReal.ofReal (EuclideanSpace.subspaceCubeVol V (N : ℝ)) ≤
        (K : ℝ≥0∞) / ENNReal.ofReal (C₁ * (N : ℝ)) :=
    Filter.eventually_atTop.mpr ⟨1, fun N _ ↦ ENNReal.div_le_div
      (Nat.cast_le.mpr <| (@TopologicalSpace.coverDeg_mono_refinement (OnePoint (Z × ℤ)) _ _ _
        (@isOpen_mem_dynCoverJoin 2 (OnePoint (Z × ℤ)) _ _ hcc_top _ _
          fun _ hU ↦ isOpen_mem_onePointCover M hαo hU)
        (biUnion_dynCoverJoin_eq_univ _ (biUnion_onePointCover_eq_univ M hαc))
        (dynCoverJoin_refines_of_refines _ href)).trans (hK N))
      (ENNReal.ofReal_le_ofReal (by simpa [hfinrank] using (hvol_bds V (Nat.cast_nonneg N)).1))⟩
  have htend_zero : Filter.Tendsto (fun N : ℕ ↦ (K : ℝ≥0∞) / ENNReal.ofReal (C₁ * (N : ℝ)))
      Filter.atTop (𝓝 0) := by
    have hreal : Filter.Tendsto (fun N : ℕ ↦ (C₁ * (N : ℝ))⁻¹) Filter.atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hC₁_pos)
    have henn_inv : Filter.Tendsto (fun N : ℕ ↦ (ENNReal.ofReal (C₁ * (N : ℝ)))⁻¹)
        Filter.atTop (𝓝 0) := by
      have ht := (ENNReal.continuous_ofReal.tendsto 0).comp hreal; rw [ENNReal.ofReal_zero] at ht
      refine ht.congr' (Filter.eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩)
      have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
      dsimp [Function.comp_apply]; rw [ENNReal.ofReal_inv_of_pos (mul_pos hC₁_pos hN_pos)]
    simpa [div_eq_mul_inv, mul_zero] using
      ENNReal.Tendsto.const_mul henn_inv (Or.inr (ENNReal.natCast_ne_top K))
  exact (Filter.liminf_le_liminf hle_seq).trans_eq htend_zero.liminf_eq

end CaseOffAxis

end Papers.arxiv_2108_06308
