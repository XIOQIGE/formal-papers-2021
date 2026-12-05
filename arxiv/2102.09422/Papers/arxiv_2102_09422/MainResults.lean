module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steven R. Lippold, Mihai D. Staic, Alin
   Stancu, "Edge partitions of the complete graph and a determinant like function",
   arXiv:2102.09422v1, https://arxiv.org/abs/2102.09422, DOI:
   https://doi.org/10.1007/s00605-022-01721-1. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_09422.BorderReduction
public import Papers.arxiv_2102_09422.SixVerticesOrbits
public import Papers.arxiv_2102_09422.SignAndLowDim
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

/-!
# Dimension-1 Theorem and Determinant-Like Function for $d = 3$ in $\Lambda^{S^2}_{V_3}(7)$

Complete formalization of Proposition 4.1 (`dimless1`), Definition 5.4 (`detS2d3`), Lemma 5.5
(`lemmadet3`), and Theorem 5.6 (`th1B`) for three-dimensional spaces $V_3$, proving
$\dim_K \Lambda^{S^2}_{V_3}(7) = 1$ with canonical basis $\{E_3\}$ when $\mathrm{char}\, K \neq 2$,
constructing the 66,240-term alternating determinant-like linear form $\mathrm{Det}^{S^2}_3$ and
its quotient descent $\det^{S^2}_3$ over arbitrary commutative rings, and verifying joint
non-vacuity on $\mathbb{Q}^3$, under standard Lean axioms.

## Main declarations

- `span_distinguished_three_eq_top`, `finrank_lambdaS2_six_le_one`,
  `exists_blockBorderLambda_eq_self_six`.
- `detS2ThreeMultilinear`, `detS2Three`, `detS2Three_distinguishedTensor`,
  `detS2ThreeMultilinear_eq_zero_of_triangle_eq`, `idealS2_six_le_ker_detS2Three`,
  `detS2Three_mem_ker_idealS2`.
- `LambdaS2.detS2Three`, `LambdaS2.detS2Three_mkQ`, `LambdaS2.detS2Three_partitionGen`,
  `LambdaS2.detS2Three_distinguished`, `LambdaS2.distinguished_three_ne_zero`.
- `one_le_finrank_lambdaS2_six`, `finrank_lambdaS2_six`,
  `basisDistinguishedThree`, `basisDistinguishedThree_apply`, `rat_three_nonvacuity`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2102.09422v1`):
- Section 4, Proposition 4.1 (`dimless1`, `main.tex:1651-1990`, Figures `4easy`, `easy123`, `hard`).
- Section 5.2, Definition 5.4 (`detS2d3`, `main.tex:2050-2055`), Lemma 5.5 (`lemmadet3`,
  `main.tex:2057-2157`), and Theorem 5.6 (`th1B`, `main.tex:2161-2165`).
-/

public section

namespace Papers.arxiv_2102_09422

open SimpleGraph Finset
open scoped TensorProduct

section Proposition41

private lemma permVertex_distinguished_three {K V : Type*} [Field K] (hchar2 : ringChar K ≠ 2)
    [AddCommGroup V] [Module K V] (b : Module.Basis (Fin 3) K V) (σ : Equiv.Perm (Fin 6)) :
    LambdaS2.permVertex (k := K) (V := V) σ (LambdaS2.distinguished b) =
      LambdaS2.distinguished b := by
  rw [LambdaS2.permVertex_distinguished_of_ringChar_ne_two hchar2 b σ]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

private lemma permVertex_mem_span_distinguished_iff {K V : Type*} [Field K]
    (hchar2 : ringChar K ≠ 2) [AddCommGroup V] [Module K V] (b : Module.Basis (Fin 3) K V)
    (σ : Equiv.Perm (Fin 6)) (x : LambdaS2 K V 6) :
    LambdaS2.permVertex (k := K) (V := V) σ x ∈
        Submodule.span K ({LambdaS2.distinguished b} : Set (LambdaS2 K V 6)) ↔
      x ∈ Submodule.span K ({LambdaS2.distinguished b} : Set (LambdaS2 K V 6)) := by
  have hmap (π : Equiv.Perm (Fin 6)) {y : LambdaS2 K V 6}
      (hy : y ∈ Submodule.span K ({LambdaS2.distinguished b} : Set (LambdaS2 K V 6))) :
      LambdaS2.permVertex (k := K) (V := V) π y ∈
        Submodule.span K ({LambdaS2.distinguished b} : Set (LambdaS2 K V 6)) := by
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hy
    rw [map_smul, permVertex_distinguished_three hchar2 b π]
    exact Submodule.smul_mem _ r (Submodule.subset_span rfl)
  refine ⟨fun hx ↦ ?_, hmap σ⟩
  have hinv := hmap σ⁻¹ hx
  have hback : LambdaS2.permVertex (k := K) (V := V) σ⁻¹
      (LambdaS2.permVertex (k := K) (V := V) σ x) = x := by
    have hmul := LinearEquiv.congr_fun
      (LambdaS2.permVertex_mul (k := K) (V := V) σ⁻¹ σ) x
    rw [inv_mul_cancel, LambdaS2.permVertex_one] at hmul
    simpa using hmul.symm
  rwa [hback] at hinv

private lemma permColor_mem_span_distinguished_iff {K V : Type*} [Field K]
    (hchar2 : ringChar K ≠ 2) [AddCommGroup V] [Module K V] (b : Module.Basis (Fin 3) K V)
    (τ : Equiv.Perm (Fin 3)) (P : EdgePartition (⊤ : SimpleGraph (Fin 6)) 3) :
    LambdaS2.partitionGen b (P.permColor τ) ∈
        Submodule.span K ({LambdaS2.distinguished b} : Set (LambdaS2 K V 6)) ↔
      LambdaS2.partitionGen b P ∈
        Submodule.span K ({LambdaS2.distinguished b} : Set (LambdaS2 K V 6)) := by
  have hact (π : Equiv.Perm (Fin 3)) {y : LambdaS2 K V 6}
      (hy : y ∈ Submodule.span K ({LambdaS2.distinguished b} : Set (LambdaS2 K V 6))) :
      LambdaS2.actGL (permBasis b π) y ∈
        Submodule.span K ({LambdaS2.distinguished b} : Set (LambdaS2 K V 6)) := by
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hy
    rw [map_smul, LambdaS2.permBasis_distinguished hchar2 b π, smul_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  refine ⟨fun hτ ↦ ?_, fun hP ↦ by
    rw [← LambdaS2.permBasis_partitionGen]; exact hact τ hP⟩
  rw [← LambdaS2.permBasis_partitionGen] at hτ
  have hback : LambdaS2.actGL (permBasis b τ⁻¹)
      (LambdaS2.actGL (permBasis b τ) (LambdaS2.partitionGen b P)) =
      LambdaS2.partitionGen b P := by
    rw [LambdaS2.permBasis_partitionGen, LambdaS2.permBasis_partitionGen,
      ← EdgePartition.permColor_mul, inv_mul_cancel, EdgePartition.permColor_one]
  simpa only [hback] using hact τ⁻¹ hτ

private noncomputable def spanTwoVec {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (b : Module.Basis (Fin 3) K V) (i : Fin 2) : Submodule.span K ({b 0, b 1} : Set V) :=
  ⟨b i.castSucc, Submodule.subset_span (by fin_cases i <;> simp)⟩

private noncomputable def spanTwoBasis {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (b : Module.Basis (Fin 3) K V) :
    Module.Basis (Fin 2) K (Submodule.span K ({b 0, b 1} : Set V)) := by
  let W := Submodule.span K ({b 0, b 1} : Set V)
  have hli : LinearIndependent K (spanTwoVec b) :=
    (b.linearIndependent.comp Fin.castSucc (Fin.castSucc_injective 2)).of_comp W.subtype
  have hsp : ⊤ ≤ Submodule.span K (Set.range (spanTwoVec b)) := by
    intro w _
    have hw : (w : V) ∈ Submodule.span K ({b 0, b 1} : Set V) := w.2
    rw [Submodule.mem_span_pair] at hw
    obtain ⟨c₀, c₁, hc⟩ := hw
    have hw_eq : w = c₀ • spanTwoVec b 0 + c₁ • spanTwoVec b 1 :=
      Subtype.ext (by simp [spanTwoVec, hc.symm])
    rw [hw_eq]
    exact Submodule.add_mem _ (Submodule.smul_mem _ c₀ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ c₁ (Submodule.subset_span ⟨1, rfl⟩))
  exact Module.Basis.mk hli hsp

private lemma spanTwoBasis_coe {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (b : Module.Basis (Fin 3) K V) (i : Fin 2) :
    ((spanTwoBasis b i : Submodule.span K ({b 0, b 1} : Set V)) : V) = b i.castSucc := by
  rw [spanTwoBasis, Module.Basis.mk_apply]; rfl

private lemma mem_span_distinguished_of_border {K V : Type*} [Field K] (hchar2 : ringChar K ≠ 2)
    [AddCommGroup V] [Module K V] (b : Module.Basis (Fin 3) K V)
    (Q : EdgePartition (⊤ : SimpleGraph (Fin 6)) 3)
    (h45 : Q.toEdgeLabeling ⟨s(4, 5), by decide⟩ = 2)
    (hnot : ∀ (i j : Fin 6) (hij : i < j), j < 4 →
      Q.toEdgeLabeling ⟨s(i, j), ne_of_lt hij⟩ ≠ 2) :
    LambdaS2.partitionGen b Q ∈
      Submodule.span K ({LambdaS2.distinguished b} : Set (LambdaS2 K V 6)) := by
  let W := Submodule.span K ({b 0, b 1} : Set V)
  let L : W →ₗ[K] V := W.subtype
  let bSub := spanTwoBasis b
  have hL : ∀ i : Fin 2, L (bSub i) = b i.castSucc := spanTwoBasis_coe b
  let cTop (p : sym2LT 4) : Fin 2 :=
    let c := Q.toEdgeLabeling ⟨s(p.1.1.castAdd 2, p.1.2.castAdd 2),
      ne_of_lt (Fin.lt_def.mpr p.2)⟩
    ⟨c.val, by
      have hj4 : p.1.2.castAdd 2 < (4 : Fin 6) := by
        rw [Fin.lt_def, Fin.val_castAdd]
        exact p.1.2.isLt
      have hne : c ≠ 2 := hnot _ _ (Fin.lt_def.mpr p.2) hj4
      have hc : c.val < 3 := c.isLt
      have hne' : c.val ≠ 2 := fun h ↦ hne (Fin.ext h)
      omega⟩
  let y : LambdaS2 K W 4 := LambdaS2.mkQ K W 4 (⨂ₜ[K] p : sym2LT 4, bSub (cTop p))
  have : MulAction.IsPretransitive (faceInvolutionGroup 2)
      (HomCycleFreePartition (⊤ : SimpleGraph (Fin (2 * 2))) 2) :=
    isPretransitive_faceInvolutionGroup_two
  have hy_span : y ∈ Submodule.span K ({LambdaS2.distinguished bSub} : Set (LambdaS2 K W 4)) := by
    rw [LambdaS2.span_distinguished_eq_top_of_isPretransitive
      (isUnit_two_of_ringChar_ne hchar2) bSub]
    exact Submodule.mem_top
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hy_span
  let B₀ : BorderTensor K V 4 := ⨂ₜ[K] q : Fin 4 × Fin 2,
    b (Q.toEdgeLabeling ⟨s(q.1.castAdd 2, ⟨4 + q.2.val, by omega⟩),
      ne_of_lt (Fin.lt_def.mpr (by dsimp; omega))⟩)
  have hQ_eq : LambdaS2.partitionGen b Q = LambdaS2.blockBorderLambda (k := K) (V := V)
      (LambdaS2.mapLinear L y) B₀ (b (Fin.last 2)) := by
    rw [LambdaS2.partitionGen_def, partitionTensor_def]
    dsimp only [y, B₀]
    rw [LambdaS2.mapLinear_mkQ, TensorS2.mapLinear_tprod, LambdaS2.blockBorderLambda_mkQ,
      blockBorderTensor_tprod]
    congr 1; congr 1; ext s
    rcases s with ⟨⟨i, j⟩, hij⟩
    have hij' : i.val < j.val := hij
    rw [edgeEquivSym2LT_symm_apply]
    by_cases hj : j.val < 4
    · rw [borderEntry_of_lt _ _ _ hj, hL]
      apply congrArg b; apply congrArg Q.toEdgeLabeling
      exact Subtype.ext (Sym2.eq_iff.mpr (Or.inl ⟨Fin.ext rfl, Fin.ext rfl⟩))
    · by_cases hi : i.val < 4
      · rw [borderEntry_of_col _ _ _ (show i.val < 4 from hi) (show 4 ≤ j.val by omega)]
        apply congrArg b; apply congrArg Q.toEdgeLabeling
        exact Subtype.ext (Sym2.eq_iff.mpr (Or.inl ⟨Fin.ext rfl, Fin.ext (by dsimp; omega)⟩))
      · rw [borderEntry_of_corner _ _ _ (show 4 ≤ i.val by omega)]
        have hi4 : i = 4 := Fin.ext (by omega)
        have hj5 : j = 5 := Fin.ext (by omega)
        subst hi4 hj5
        rw [h45]; rfl
  rw [hQ_eq, ← hr, map_smul, map_smul, LinearMap.smul_apply]
  exact Submodule.smul_mem _ r
    (blockBorderLambda_mapLinear_distinguished_mem_span hchar2 bSub b L hL B₀)

private def isBorderMask (m : Nat) : Bool :=
  ((m / 2 ^ K6Tables.pairEdgeIdx 4 5) % 2 == 1) &&
    ((List.finRange 4).all fun i ↦ (List.finRange 4).all fun j ↦
      !(i.val < j.val) || ((m / 2 ^ K6Tables.pairEdgeIdx (i.castAdd 2) (j.castAdd 2)) % 2 == 0))

private lemma mem_span_distinguished_of_comp2_border {K V : Type*} [Field K]
    (hchar2 : ringChar K ≠ 2) [AddCommGroup V] [Module K V] (b : Module.Basis (Fin 3) K V)
    {Q : EdgePartition (⊤ : SimpleGraph (Fin 6)) 3} {m : Nat} (hQ : Q.comp 2 = graphOfMask m)
    (hm : isBorderMask m = true) :
    LambdaS2.partitionGen b Q ∈
      Submodule.span K ({LambdaS2.distinguished b} : Set (LambdaS2 K V 6)) := by
  have hbit (u v : Fin 6) (huv : u ≠ v) :
      Q.toEdgeLabeling ⟨s(u, v), huv⟩ = 2 ↔ (m / 2 ^ K6Tables.pairEdgeIdx u v) % 2 = 1 := by
    rw [Q.toEdgeLabeling_eq_iff, mem_edgeSet, hQ, graphOfMask_adj]
    exact ⟨And.right, fun h ↦ ⟨huv, h⟩⟩
  simp only [isBorderMask, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    List.mem_finRange, true_implies, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not] at hm
  refine mem_span_distinguished_of_border hchar2 b Q ((hbit 4 5 (by decide)).mpr hm.1)
    fun i j hij hj ↦ ?_
  let i' : Fin 4 := ⟨i.val, by omega⟩
  let j' : Fin 4 := ⟨j.val, hj⟩
  have h0 := (hm.2 i' j').resolve_left (not_not.mpr (Fin.lt_def.mp hij))
  intro h2
  have h1 := (hbit i j hij.ne).mp h2
  change (m / 2 ^ K6Tables.pairEdgeIdx (i'.castAdd 2) (j'.castAdd 2)) % 2 = 0 at h0
  rw [show i'.castAdd 2 = i from Fin.ext rfl, show j'.castAdd 2 = j from Fin.ext rfl] at h0
  omega

private lemma triangleUpdate_comp2_eq_graphOfMask
    {R : EdgePartition (⊤ : SimpleGraph (Fin 6)) 3} {m₀ m₁ : Nat} (hR : R.comp 2 = graphOfMask m₀)
    {x y z : Fin 6} (hxy : x < y) (hyz : y < z) (c₁ c₂ c₃ : Fin 3) (b₁ b₂ b₃ : Bool)
    (hb₁ : (c₁ == 2) = b₁) (hb₂ : (c₂ == 2) = b₂) (hb₃ : (c₃ == 2) = b₃)
    (hcheck : ∀ u v : Fin 6, u ≠ v →
      ((if s(u, v) = s(x, y) then b₁
        else if s(u, v) = s(x, z) then b₂
        else if s(u, v) = s(y, z) then b₃
        else (m₀ / 2 ^ K6Tables.pairEdgeIdx u v) % 2 == 1) =
          ((m₁ / 2 ^ K6Tables.pairEdgeIdx u v) % 2 == 1))) :
    (R.triangleUpdate hxy hyz c₁ c₂ c₃).comp 2 = graphOfMask m₁ := by
  ext u v
  rw [graphOfMask_adj]
  by_cases huv : u = v
  · subst huv; simp
  rw [← mem_edgeSet (G := (R.triangleUpdate hxy hyz c₁ c₂ c₃).comp 2),
    ← EdgePartition.toEdgeLabeling_eq_iff _ ⟨s(u, v), huv⟩ 2]
  have hbit (t : Nat) :
      ((t / 2 ^ K6Tables.pairEdgeIdx u v) % 2 == 1) = true ↔
        (t / 2 ^ K6Tables.pairEdgeIdx u v) % 2 = 1 := beq_iff_eq
  have hsub := hcheck u v huv
  have hlhs :
      ((if s(u, v) = s(x, y) then b₁
        else if s(u, v) = s(x, z) then b₂
        else if s(u, v) = s(y, z) then b₃
        else (m₀ / 2 ^ K6Tables.pairEdgeIdx u v) % 2 == 1) = true) ↔
        (R.triangleUpdate hxy hyz c₁ c₂ c₃).toEdgeLabeling ⟨s(u, v), huv⟩ = 2 := by
    split_ifs with h1 h2 h3
    · have hsub1 : (⟨s(u, v), huv⟩ : (⊤ : SimpleGraph (Fin 6)).edgeSet) =
          ⟨s(x, y), hxy.ne⟩ := Subtype.ext h1
      rw [hsub1, EdgePartition.triangleUpdate_toEdgeLabeling_xy, ← hb₁, beq_iff_eq]
    · have hsub2 : (⟨s(u, v), huv⟩ : (⊤ : SimpleGraph (Fin 6)).edgeSet) =
          ⟨s(x, z), (hxy.trans hyz).ne⟩ := Subtype.ext h2
      rw [hsub2, EdgePartition.triangleUpdate_toEdgeLabeling_xz, ← hb₂, beq_iff_eq]
    · have hsub3 : (⟨s(u, v), huv⟩ : (⊤ : SimpleGraph (Fin 6)).edgeSet) =
          ⟨s(y, z), hyz.ne⟩ := Subtype.ext h3
      rw [hsub3, EdgePartition.triangleUpdate_toEdgeLabeling_yz, ← hb₃, beq_iff_eq]
    · rw [R.triangleUpdate_toEdgeLabeling_of_ne hxy hyz c₁ c₂ c₃ h1 h2 h3,
        hbit m₀, R.toEdgeLabeling_eq_iff, mem_edgeSet, hR, graphOfMask_adj]
      exact ⟨fun h ↦ ⟨huv, h⟩, And.right⟩
  rw [← hlhs, hsub, hbit m₁]
  exact ⟨fun h ↦ ⟨huv, h⟩, And.right⟩

private lemma map_map_inv (G : SimpleGraph (Fin 6)) (σ : Equiv.Perm (Fin 6)) :
    (G.map σ.toEmbedding).map σ⁻¹.toEmbedding = G := by
  rw [SimpleGraph.map_map]
  have hid : (⇑σ⁻¹.toEmbedding ∘ ⇑σ.toEmbedding) = id := by ext x; simp
  rw [hid, SimpleGraph.map_id]

private lemma mem_span_distinguished_of_permMask_eq {K V : Type*} [Field K]
    (hchar2 : ringChar K ≠ 2) [AddCommGroup V] [Module K V] (b : Module.Basis (Fin 3) K V)
    {t : Fin 4}
    (hcanon : ∀ R : EdgePartition (⊤ : SimpleGraph (Fin 6)) 3,
      R.comp 2 = graphOfMask (K6Tables.canonMask t) →
      LambdaS2.partitionGen b R ∈
        Submodule.span K ({LambdaS2.distinguished b} : Set (LambdaS2 K V 6)))
    {Q : EdgePartition (⊤ : SimpleGraph (Fin 6)) 3} {m : Nat} (hQ : Q.comp 2 = graphOfMask m)
    {p : K6Tables.Perm6Code} (hp : K6Tables.isPerm6 p = true)
    (hm : K6Tables.permMask p (K6Tables.canonMask t) = m) :
    LambdaS2.partitionGen b Q ∈
      Submodule.span K ({LambdaS2.distinguished b} : Set (LambdaS2 K V 6)) := by
  let σ := perm6OfCode hp
  have hgm : graphOfMask m = (graphOfMask (K6Tables.canonMask t)).map σ.toEmbedding := by
    have hc : codeOfPerm6 σ = p := codeOfPerm6_perm6OfCode hp
    rw [← hm, ← graphOfMask_permMask σ (K6Tables.canonMask t), hc]
  rw [← permVertex_mem_span_distinguished_iff hchar2 b σ⁻¹ (LambdaS2.partitionGen b Q),
    LambdaS2.permVertex_partitionGen]
  refine hcanon (Q.permVertexTop σ⁻¹) ?_
  rw [EdgePartition.comp_permVertexTop, hQ, hgm, map_map_inv]

private lemma mem_span_distinguished_of_canon3 {K V : Type*} [Field K] (hchar2 : ringChar K ≠ 2)
    [AddCommGroup V] [Module K V] (b : Module.Basis (Fin 3) K V)
    (Q : EdgePartition (⊤ : SimpleGraph (Fin 6)) 3)
    (hQ : Q.comp 2 = graphOfMask (K6Tables.canonMask 3)) :
    LambdaS2.partitionGen b Q ∈
      Submodule.span K ({LambdaS2.distinguished b} : Set (LambdaS2 K V 6)) := by
  let pH : K6Tables.Perm6Code := (4, 5, 0, 1, 2, 3)
  have hpH : K6Tables.isPerm6 pH = true := by decide
  let σ := perm6OfCode hpH
  rw [← permVertex_mem_span_distinguished_iff hchar2 b σ (LambdaS2.partitionGen b Q),
    LambdaS2.permVertex_partitionGen]
  have hcomp : (Q.permVertexTop σ).comp 2 =
      graphOfMask (K6Tables.permMask pH (K6Tables.canonMask 3)) := by
    have hc : codeOfPerm6 σ = pH := codeOfPerm6_perm6OfCode hpH
    rw [EdgePartition.comp_permVertexTop, hQ, ← graphOfMask_permMask σ, hc]
  exact mem_span_distinguished_of_comp2_border hchar2 b hcomp (by decide)

private lemma mem_span_distinguished_of_canon2 {K V : Type*} [Field K] (hchar2 : ringChar K ≠ 2)
    [AddCommGroup V] [Module K V] (b : Module.Basis (Fin 3) K V)
    (R : EdgePartition (⊤ : SimpleGraph (Fin 6)) 3)
    (hR : R.comp 2 = graphOfMask (K6Tables.canonMask 2)) :
    LambdaS2.partitionGen b R ∈
      Submodule.span K ({LambdaS2.distinguished b} : Set (LambdaS2 K V 6)) := by
  let pY : K6Tables.Perm6Code := (2, 5, 3, 4, 0, 1)
  have hpY : K6Tables.isPerm6 pY = true := by decide
  let σ := perm6OfCode hpY
  rw [← permVertex_mem_span_distinguished_iff hchar2 b σ (LambdaS2.partitionGen b R),
    LambdaS2.permVertex_partitionGen]
  let Q := R.permVertexTop σ
  let mY := K6Tables.permMask pY (K6Tables.canonMask 2)
  have hQ : Q.comp 2 = graphOfMask mY := by
    have hc : codeOfPerm6 σ = pY := codeOfPerm6_perm6OfCode hpY
    rw [EdgePartition.comp_permVertexTop, hR, ← graphOfMask_permMask σ, hc]
  let c := Q.toEdgeLabeling ⟨s(4, 5), by decide⟩
  have h34 : Q.toEdgeLabeling ⟨s(3, 4), by decide⟩ = 2 := by
    rw [Q.toEdgeLabeling_eq_iff, mem_edgeSet, hQ, graphOfMask_adj]; decide
  have h35 : Q.toEdgeLabeling ⟨s(3, 5), by decide⟩ = 2 := by
    rw [Q.toEdgeLabeling_eq_iff, mem_edgeSet, hQ, graphOfMask_adj]; decide
  have hc : c ≠ 2 := by
    intro hc2
    have hadj := (Q.toEdgeLabeling_eq_iff ⟨s(4, 5), by decide⟩ 2).mp hc2
    rw [mem_edgeSet, hQ, graphOfMask_adj] at hadj
    exact absurd hadj.2 (by decide)
  have hcb : (c == 2) = false := beq_false_of_ne hc
  have hsum := LambdaS2.triangle_three_sum_eq_zero (isUnit_two_of_ringChar_ne hchar2) b Q
    (by decide : (3 : Fin 6) < 4) (by decide : (4 : Fin 6) < 5) 2 c
  have hself : Q.triangleUpdate (by decide : (3 : Fin 6) < 4) (by decide : (4 : Fin 6) < 5)
      2 2 c = Q := by
    conv_rhs => rw [← Q.triangleUpdate_self (by decide : (3 : Fin 6) < 4)
      (by decide : (4 : Fin 6) < 5)]
    rw [h34, h35]
  rw [hself] at hsum
  have hQ2 := mem_span_distinguished_of_comp2_border hchar2 b
    (triangleUpdate_comp2_eq_graphOfMask hQ (by decide : (3 : Fin 6) < 4)
      (by decide : (4 : Fin 6) < 5) 2 c 2 true false true rfl hcb rfl
      (m₁ := K6Tables.edgesMask [(0, 4), (1, 4), (3, 4), (2, 5), (4, 5)]) (by decide))
    (by decide)
  have hQ3 := mem_span_distinguished_of_comp2_border hchar2 b
    (triangleUpdate_comp2_eq_graphOfMask hQ (by decide : (3 : Fin 6) < 4)
      (by decide : (4 : Fin 6) < 5) c 2 2 false true true hcb rfl rfl
      (m₁ := K6Tables.edgesMask [(0, 4), (1, 4), (2, 5), (3, 5), (4, 5)]) (by decide))
    (by decide)
  rw [add_assoc] at hsum
  rw [eq_neg_of_add_eq_zero_left hsum]
  exact Submodule.neg_mem _ (Submodule.add_mem _ hQ2 hQ3)

private lemma partitionGen_eq_zero_of_adj3 {K V : Type*} [Field K] (hchar2 : ringChar K ≠ 2)
    [AddCommGroup V] [Module K V] (b : Module.Basis (Fin 3) K V)
    {Q : EdgePartition (⊤ : SimpleGraph (Fin 6)) 3} {u v w : Fin 6}
    (huv : (Q.comp 2).Adj u v) (hvw : (Q.comp 2).Adj v w) (hwu : (Q.comp 2).Adj w u) :
    LambdaS2.partitionGen b Q = 0 := by
  refine LambdaS2.partitionGen_eq_zero_of_not_isCycleFree
    (isUnit_two_of_ringChar_ne hchar2) b fun hcf ↦ ?_
  let p : (Q.comp 2).Walk u u := Walk.cons huv (Walk.cons hvw (Walk.cons hwu Walk.nil))
  have htr : p.IsTrail := ⟨by
    simp [p, Walk.edges, huv.ne, huv.ne.symm, hvw.ne, hwu.ne, hwu.ne.symm]⟩
  have hnd : p.support.tail.Nodup := by simp [p, Walk.support, huv.ne.symm, hvw.ne, hwu.ne]
  exact (EdgePartition.isCycleFree_iff Q).mp hcf 2 p ⟨⟨htr, by simp [p]⟩, hnd⟩

private lemma sym2_ne_of_four_distinct {a b c d : Fin 6}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    s(a, b) ≠ s(b, c) ∧ s(a, b) ≠ s(c, d) ∧ s(a, b) ≠ s(d, a) ∧
      s(b, c) ≠ s(c, d) ∧ s(b, c) ≠ s(d, a) ∧ s(c, d) ≠ s(d, a) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (intro h; rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp_all)

private lemma partitionGen_eq_zero_of_adj4 {K V : Type*} [Field K] (hchar2 : ringChar K ≠ 2)
    [AddCommGroup V] [Module K V] (b : Module.Basis (Fin 3) K V)
    {Q : EdgePartition (⊤ : SimpleGraph (Fin 6)) 3} {u v w z : Fin 6}
    (huv : (Q.comp 2).Adj u v) (hvw : (Q.comp 2).Adj v w) (hwz : (Q.comp 2).Adj w z)
    (hzu : (Q.comp 2).Adj z u) (huw : u ≠ w) (hvz : v ≠ z) :
    LambdaS2.partitionGen b Q = 0 := by
  refine LambdaS2.partitionGen_eq_zero_of_not_isCycleFree
    (isUnit_two_of_ringChar_ne hchar2) b fun hcf ↦ ?_
  let p : (Q.comp 2).Walk u u :=
    Walk.cons huv (Walk.cons hvw (Walk.cons hwz (Walk.cons hzu Walk.nil)))
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ :=
    sym2_ne_of_four_distinct huv.ne huw hzu.ne.symm hvw.ne hvz
  have htr : p.IsTrail := ⟨by simp [p, Walk.edges, h1, h2, h3, h4, h5, h6]⟩
  have hnd : p.support.tail.Nodup := by
    simp [p, Walk.support, hvw.ne, hvz, huv.ne.symm, hwz.ne, huw.symm, hzu.ne]
  exact (EdgePartition.isCycleFree_iff Q).mp hcf 2 p ⟨⟨htr, by simp [p]⟩, hnd⟩

private lemma mem_span_distinguished_of_canon1_aux {K V : Type*} [Field K]
    (hchar2 : ringChar K ≠ 2) [AddCommGroup V] [Module K V] (b : Module.Basis (Fin 3) K V)
    (Q : EdgePartition (⊤ : SimpleGraph (Fin 6)) 3)
    (hQ : Q.comp 2 = graphOfMask (K6Tables.edgesMask [(0, 1), (0, 2), (0, 3), (2, 4), (3, 5)]))
    (h23 : Q.toEdgeLabeling ⟨s(2, 3), by decide⟩ = 1) :
    LambdaS2.partitionGen b Q ∈
      Submodule.span K ({LambdaS2.distinguished b} : Set (LambdaS2 K V 6)) := by
  let S := Submodule.span K ({LambdaS2.distinguished b} : Set (LambdaS2 K V 6))
  have hnot2 {u v : Fin 6} (huv : u ≠ v)
      (hzero : (K6Tables.edgesMask [(0, 1), (0, 2), (0, 3), (2, 4), (3, 5)] /
        2 ^ K6Tables.pairEdgeIdx u v) % 2 = 0) :
      Q.toEdgeLabeling ⟨s(u, v), huv⟩ = 0 ∨ Q.toEdgeLabeling ⟨s(u, v), huv⟩ = 1 := by
    have hne : Q.toEdgeLabeling ⟨s(u, v), huv⟩ ≠ 2 := by
      intro h2
      have hadj := (Q.toEdgeLabeling_eq_iff ⟨s(u, v), huv⟩ 2).mp h2
      rw [mem_edgeSet, hQ, graphOfMask_adj] at hadj
      omega
    generalize Q.toEdgeLabeling ⟨s(u, v), huv⟩ = c at hne
    fin_cases c <;> simp_all
  have hcol2 {u v : Fin 6} (huv : u ≠ v)
      (hone : (K6Tables.edgesMask [(0, 1), (0, 2), (0, 3), (2, 4), (3, 5)] /
        2 ^ K6Tables.pairEdgeIdx u v) % 2 = 1) :
      Q.toEdgeLabeling ⟨s(u, v), huv⟩ = 2 := by
    rw [Q.toEdgeLabeling_eq_iff, mem_edgeSet, hQ, graphOfMask_adj]
    exact ⟨huv, hone⟩
  have h24 : Q.toEdgeLabeling ⟨s(2, 4), by decide⟩ = 2 := hcol2 (by decide) (by decide)
  have h35 : Q.toEdgeLabeling ⟨s(3, 5), by decide⟩ = 2 := hcol2 (by decide) (by decide)
  have hH_A (R : EdgePartition (⊤ : SimpleGraph (Fin 6)) 3)
      (hR : R.comp 2 = graphOfMask (K6Tables.edgesMask [(0, 1), (0, 2), (0, 3), (3, 4), (3, 5)])) :
      LambdaS2.partitionGen b R ∈ S :=
    mem_span_distinguished_of_permMask_eq hchar2 b (mem_span_distinguished_of_canon3 hchar2 b) hR
      (p := (0, 3, 1, 2, 4, 5)) (by decide) (by decide)
  have hH_B (R : EdgePartition (⊤ : SimpleGraph (Fin 6)) 3)
      (hR : R.comp 2 = graphOfMask (K6Tables.edgesMask [(0, 1), (0, 2), (0, 3), (2, 4), (2, 5)])) :
      LambdaS2.partitionGen b R ∈ S :=
    mem_span_distinguished_of_permMask_eq hchar2 b (mem_span_distinguished_of_canon3 hchar2 b) hR
      (p := (0, 2, 1, 3, 4, 5)) (by decide) (by decide)
  have hY_A (R : EdgePartition (⊤ : SimpleGraph (Fin 6)) 3)
      (hR : R.comp 2 = graphOfMask (K6Tables.edgesMask [(0, 1), (0, 2), (0, 3), (2, 4), (4, 5)])) :
      LambdaS2.partitionGen b R ∈ S :=
    mem_span_distinguished_of_permMask_eq hchar2 b (mem_span_distinguished_of_canon2 hchar2 b) hR
      (p := (5, 4, 2, 0, 1, 3)) (by decide) (by decide)
  have htri023 (R : EdgePartition (⊤ : SimpleGraph (Fin 6)) 3)
      (hR : R.comp 2 = graphOfMask (K6Tables.edgesMask [(0, 1), (0, 2), (0, 3), (2, 3), (3, 5)])) :
      LambdaS2.partitionGen b R = 0 :=
    partitionGen_eq_zero_of_adj3 hchar2 b (u := 0) (v := 2) (w := 3)
      (by rw [hR, graphOfMask_adj]; decide)
      (by rw [hR, graphOfMask_adj]; decide)
      (by rw [hR, graphOfMask_adj]; decide)
  have htri023' (R : EdgePartition (⊤ : SimpleGraph (Fin 6)) 3)
      (hR : R.comp 2 = graphOfMask (K6Tables.edgesMask [(0, 1), (0, 2), (0, 3), (2, 3), (2, 4)])) :
      LambdaS2.partitionGen b R = 0 :=
    partitionGen_eq_zero_of_adj3 hchar2 b (u := 0) (v := 2) (w := 3)
      (by rw [hR, graphOfMask_adj]; decide)
      (by rw [hR, graphOfMask_adj]; decide)
      (by rw [hR, graphOfMask_adj]; decide)
  have hcyc0243 (R : EdgePartition (⊤ : SimpleGraph (Fin 6)) 3)
      (hR : R.comp 2 = graphOfMask (K6Tables.edgesMask [(0, 1), (0, 2), (0, 3), (2, 4), (3, 4)])) :
      LambdaS2.partitionGen b R = 0 :=
    partitionGen_eq_zero_of_adj4 hchar2 b (u := 0) (v := 2) (w := 4) (z := 3)
      (by rw [hR, graphOfMask_adj]; decide)
      (by rw [hR, graphOfMask_adj]; decide)
      (by rw [hR, graphOfMask_adj]; decide)
      (by rw [hR, graphOfMask_adj]; decide)
      (by decide) (by decide)
  rcases hnot2 (u := 3) (v := 4) (by decide) (by decide) with h34 | h34
  · rcases hnot2 (u := 2) (v := 5) (by decide) (by decide) with h25 | h25
    · rcases hnot2 (u := 4) (v := 5) (by decide) (by decide) with h45 | h45
      · have hsum := LambdaS2.triangle_three_sum_eq_zero (isUnit_two_of_ringChar_ne hchar2) b Q
          (by decide : (3 : Fin 6) < 4) (by decide : (4 : Fin 6) < 5) 0 2
        have hself : Q.triangleUpdate (by decide : (3 : Fin 6) < 4) (by decide : (4 : Fin 6) < 5)
            0 2 0 = Q := by
          conv_rhs => rw [← Q.triangleUpdate_self (by decide : (3 : Fin 6) < 4)
            (by decide : (4 : Fin 6) < 5)]
          rw [h34, h35, h45]
        rw [hself] at hsum
        have h1 := hY_A _ (triangleUpdate_comp2_eq_graphOfMask hQ (by decide : (3 : Fin 6) < 4)
          (by decide : (4 : Fin 6) < 5) 0 0 2 false false true rfl rfl rfl (by decide))
        have h2 := hcyc0243 _ (triangleUpdate_comp2_eq_graphOfMask hQ (by decide : (3 : Fin 6) < 4)
          (by decide : (4 : Fin 6) < 5) 2 0 0 true false false rfl rfl rfl (by decide))
        rw [h2, add_zero] at hsum
        rw [eq_neg_of_add_eq_zero_right hsum]
        exact Submodule.neg_mem _ h1
      · have hsum := LambdaS2.triangle_six_sum_eq_zero b Q
          (by decide : (2 : Fin 6) < 3) (by decide : (3 : Fin 6) < 4) 1 2 0
        have hself : Q.triangleUpdate (by decide : (2 : Fin 6) < 3) (by decide : (3 : Fin 6) < 4)
            1 2 0 = Q := by
          conv_rhs => rw [← Q.triangleUpdate_self (by decide : (2 : Fin 6) < 3)
            (by decide : (3 : Fin 6) < 4)]
          rw [h23, h24, h34]
        rw [hself] at hsum
        have ht1 := hH_A _ (triangleUpdate_comp2_eq_graphOfMask hQ (by decide : (2 : Fin 6) < 3)
          (by decide : (3 : Fin 6) < 4) 1 0 2 false false true rfl rfl rfl (by decide))
        have ht2 := htri023 _ (triangleUpdate_comp2_eq_graphOfMask hQ (by decide : (2 : Fin 6) < 3)
          (by decide : (3 : Fin 6) < 4) 2 1 0 true false false rfl rfl rfl (by decide))
        have ht3 := hH_A _ (triangleUpdate_comp2_eq_graphOfMask hQ (by decide : (2 : Fin 6) < 3)
          (by decide : (3 : Fin 6) < 4) 0 1 2 false false true rfl rfl rfl (by decide))
        have ht4 := htri023 _ (triangleUpdate_comp2_eq_graphOfMask hQ (by decide : (2 : Fin 6) < 3)
          (by decide : (3 : Fin 6) < 4) 2 0 1 true false false rfl rfl rfl (by decide))
        let Q5 := Q.triangleUpdate (by decide : (2 : Fin 6) < 3) (by decide : (3 : Fin 6) < 4) 0 2 1
        have hQ5 : Q5.comp 2 =
            graphOfMask (K6Tables.edgesMask [(0, 1), (0, 2), (0, 3), (2, 4), (3, 5)]) :=
          triangleUpdate_comp2_eq_graphOfMask hQ (by decide : (2 : Fin 6) < 3)
            (by decide : (3 : Fin 6) < 4) 0 2 1 false true false rfl rfl rfl (by decide)
        have hQ5_34 : Q5.toEdgeLabeling ⟨s(3, 4), by decide⟩ = 1 :=
          EdgePartition.triangleUpdate_toEdgeLabeling_yz Q _ _ 0 2 1
        have hQ5_35 : Q5.toEdgeLabeling ⟨s(3, 5), by decide⟩ = 2 := by
          rw [EdgePartition.triangleUpdate_toEdgeLabeling_of_ne Q _ _ 0 2 1
            (by decide) (by decide) (by decide), h35]
        have hQ5_45 : Q5.toEdgeLabeling ⟨s(4, 5), by decide⟩ = 1 := by
          rw [EdgePartition.triangleUpdate_toEdgeLabeling_of_ne Q _ _ 0 2 1
            (by decide) (by decide) (by decide), h45]
        have hsum5 := LambdaS2.triangle_three_sum_eq_zero (isUnit_two_of_ringChar_ne hchar2) b Q5
          (by decide : (3 : Fin 6) < 4) (by decide : (4 : Fin 6) < 5) 1 2
        have hself5 : Q5.triangleUpdate (by decide : (3 : Fin 6) < 4)
            (by decide : (4 : Fin 6) < 5) 1 2 1 = Q5 := by
          conv_rhs => rw [← Q5.triangleUpdate_self (by decide : (3 : Fin 6) < 4)
            (by decide : (4 : Fin 6) < 5)]
          rw [hQ5_34, hQ5_35, hQ5_45]
        rw [hself5] at hsum5
        have ht5_1 := hY_A _ (triangleUpdate_comp2_eq_graphOfMask hQ5 (by decide : (3 : Fin 6) < 4)
          (by decide : (4 : Fin 6) < 5) 1 1 2 false false true rfl rfl rfl (by decide))
        have ht5_2 := hcyc0243 _ (triangleUpdate_comp2_eq_graphOfMask hQ5
          (by decide : (3 : Fin 6) < 4) (by decide : (4 : Fin 6) < 5) 2 1 1 true false false
          rfl rfl rfl (by decide))
        rw [ht5_2, add_zero] at hsum5
        have ht5 : LambdaS2.partitionGen b Q5 ∈ S := by
          rw [eq_neg_of_add_eq_zero_right hsum5]; exact Submodule.neg_mem _ ht5_1
        rw [ht2, ht4, add_zero, add_zero, add_assoc, add_assoc] at hsum
        rw [eq_neg_of_add_eq_zero_left hsum]
        exact Submodule.neg_mem _ (Submodule.add_mem _ ht1 (Submodule.add_mem _ ht3 ht5))
    · have hsum := LambdaS2.triangle_three_sum_eq_zero (isUnit_two_of_ringChar_ne hchar2) b Q
        (by decide : (2 : Fin 6) < 3) (by decide : (3 : Fin 6) < 5) 1 2
      have hself : Q.triangleUpdate (by decide : (2 : Fin 6) < 3) (by decide : (3 : Fin 6) < 5)
          1 1 2 = Q := by
        conv_rhs => rw [← Q.triangleUpdate_self (by decide : (2 : Fin 6) < 3)
          (by decide : (3 : Fin 6) < 5)]
        rw [h23, h25, h35]
      rw [hself] at hsum
      have h1 := hH_B _ (triangleUpdate_comp2_eq_graphOfMask hQ (by decide : (2 : Fin 6) < 3)
        (by decide : (3 : Fin 6) < 5) 1 2 1 false true false rfl rfl rfl (by decide))
      have h2 := htri023' _ (triangleUpdate_comp2_eq_graphOfMask hQ (by decide : (2 : Fin 6) < 3)
        (by decide : (3 : Fin 6) < 5) 2 1 1 true false false rfl rfl rfl (by decide))
      rw [h2, add_zero] at hsum
      rw [eq_neg_of_add_eq_zero_left hsum]
      exact Submodule.neg_mem _ h1
  · have hsum := LambdaS2.triangle_three_sum_eq_zero (isUnit_two_of_ringChar_ne hchar2) b Q
      (by decide : (2 : Fin 6) < 3) (by decide : (3 : Fin 6) < 4) 1 2
    have hself : Q.triangleUpdate (by decide : (2 : Fin 6) < 3) (by decide : (3 : Fin 6) < 4)
        1 2 1 = Q := by
      conv_rhs => rw [← Q.triangleUpdate_self (by decide : (2 : Fin 6) < 3)
        (by decide : (3 : Fin 6) < 4)]
      rw [h23, h24, h34]
    rw [hself] at hsum
    have h1 := hH_A _ (triangleUpdate_comp2_eq_graphOfMask hQ (by decide : (2 : Fin 6) < 3)
      (by decide : (3 : Fin 6) < 4) 1 1 2 false false true rfl rfl rfl (by decide))
    have h2 := htri023 _ (triangleUpdate_comp2_eq_graphOfMask hQ (by decide : (2 : Fin 6) < 3)
      (by decide : (3 : Fin 6) < 4) 2 1 1 true false false rfl rfl rfl (by decide))
    rw [h2, add_zero] at hsum
    rw [eq_neg_of_add_eq_zero_right hsum]
    exact Submodule.neg_mem _ h1

private lemma mem_span_distinguished_of_canon1 {K V : Type*} [Field K] (hchar2 : ringChar K ≠ 2)
    [AddCommGroup V] [Module K V] (b : Module.Basis (Fin 3) K V)
    (R : EdgePartition (⊤ : SimpleGraph (Fin 6)) 3)
    (hR : R.comp 2 = graphOfMask (K6Tables.canonMask 1)) :
    LambdaS2.partitionGen b R ∈
      Submodule.span K ({LambdaS2.distinguished b} : Set (LambdaS2 K V 6)) := by
  let pE : K6Tables.Perm6Code := (4, 2, 0, 3, 5, 1)
  have hpE : K6Tables.isPerm6 pE = true := by decide
  let σ := perm6OfCode hpE
  rw [← permVertex_mem_span_distinguished_iff hchar2 b σ (LambdaS2.partitionGen b R),
    LambdaS2.permVertex_partitionGen]
  let Q := R.permVertexTop σ
  let mE := K6Tables.edgesMask [(0, 1), (0, 2), (0, 3), (2, 4), (3, 5)]
  have hmE : K6Tables.permMask pE (K6Tables.canonMask 1) = mE := by decide
  have hQ : Q.comp 2 = graphOfMask mE := by
    have hc : codeOfPerm6 σ = pE := codeOfPerm6_perm6OfCode hpE
    rw [EdgePartition.comp_permVertexTop, hR, ← graphOfMask_permMask σ, hc, hmE]
  have hne2 : Q.toEdgeLabeling ⟨s(2, 3), by decide⟩ ≠ 2 := by
    intro h2
    have hadj := (Q.toEdgeLabeling_eq_iff ⟨s(2, 3), by decide⟩ 2).mp h2
    rw [mem_edgeSet, hQ, graphOfMask_adj] at hadj
    exact absurd hadj.2 (by decide)
  generalize h23 : Q.toEdgeLabeling ⟨s(2, 3), by decide⟩ = c at *
  fin_cases c
  · let τ := Equiv.swap (0 : Fin 3) 1
    rw [← permColor_mem_span_distinguished_iff hchar2 b τ Q]
    refine mem_span_distinguished_of_canon1_aux hchar2 b (Q.permColor τ) ?_ ?_
    · rw [EdgePartition.comp_permColor, show τ⁻¹ 2 = 2 by decide, hQ]
    · rw [EdgePartition.permColor_toEdgeLabeling, h23]; decide
  · exact mem_span_distinguished_of_canon1_aux hchar2 b Q hQ h23
  · exact absurd rfl hne2

private lemma mem_span_distinguished_of_canon0 {K V : Type*} [Field K] (hchar2 : ringChar K ≠ 2)
    [AddCommGroup V] [Module K V] (b : Module.Basis (Fin 3) K V)
    (Q : EdgePartition (⊤ : SimpleGraph (Fin 6)) 3)
    (hQ : Q.comp 2 = graphOfMask (K6Tables.canonMask 0)) :
    LambdaS2.partitionGen b Q ∈
      Submodule.span K ({LambdaS2.distinguished b} : Set (LambdaS2 K V 6)) := by
  let c := Q.toEdgeLabeling ⟨s(2, 4), by decide⟩
  have h23 : Q.toEdgeLabeling ⟨s(2, 3), by decide⟩ = 2 := by
    rw [Q.toEdgeLabeling_eq_iff, mem_edgeSet, hQ, graphOfMask_adj]; decide
  have h34 : Q.toEdgeLabeling ⟨s(3, 4), by decide⟩ = 2 := by
    rw [Q.toEdgeLabeling_eq_iff, mem_edgeSet, hQ, graphOfMask_adj]; decide
  have hc : c ≠ 2 := by
    intro hc2
    have hadj := (Q.toEdgeLabeling_eq_iff ⟨s(2, 4), by decide⟩ 2).mp hc2
    rw [mem_edgeSet, hQ, graphOfMask_adj] at hadj
    exact absurd hadj.2 (by decide)
  have hcb : (c == 2) = false := beq_false_of_ne hc
  have hsum := LambdaS2.triangle_three_sum_eq_zero (isUnit_two_of_ringChar_ne hchar2) b Q
    (by decide : (2 : Fin 6) < 3) (by decide : (3 : Fin 6) < 4) 2 c
  have hself : Q.triangleUpdate (by decide : (2 : Fin 6) < 3) (by decide : (3 : Fin 6) < 4)
      2 c 2 = Q := by
    conv_rhs => rw [← Q.triangleUpdate_self (by decide : (2 : Fin 6) < 3)
      (by decide : (3 : Fin 6) < 4)]
    rw [h23, h34]
  rw [hself] at hsum
  have hQ1 := mem_span_distinguished_of_permMask_eq hchar2 b
    (mem_span_distinguished_of_canon1 hchar2 b)
    (triangleUpdate_comp2_eq_graphOfMask hQ (by decide : (2 : Fin 6) < 3)
      (by decide : (3 : Fin 6) < 4) 2 2 c true true false rfl rfl hcb
      (m₁ := K6Tables.edgesMask [(0, 1), (1, 2), (2, 3), (2, 4), (4, 5)]) (by decide))
    (p := (0, 1, 2, 4, 5, 3)) (by decide) (by decide)
  have hQ3 := mem_span_distinguished_of_permMask_eq hchar2 b
    (mem_span_distinguished_of_canon2 hchar2 b)
    (triangleUpdate_comp2_eq_graphOfMask hQ (by decide : (2 : Fin 6) < 3)
      (by decide : (3 : Fin 6) < 4) c 2 2 false true true hcb rfl rfl
      (m₁ := K6Tables.edgesMask [(0, 1), (1, 2), (2, 4), (3, 4), (4, 5)]) (by decide))
    (p := (0, 1, 2, 4, 3, 5)) (by decide) (by decide)
  rw [add_right_comm] at hsum
  rw [eq_neg_of_add_eq_zero_right hsum]
  exact Submodule.neg_mem _ (Submodule.add_mem _ hQ1 hQ3)

/-- Spanning part of Proposition 4.1 (`dimless1`, `main.tex:1651-1990`): over any field `K` with
`ringChar K ≠ 2`, `{LambdaS2.distinguished b}` spans `LambdaS2 K V 6` for every basis `b` of a
3-dimensional space `V`. -/
theorem span_distinguished_three_eq_top {K V : Type*} [Field K] (hchar2 : ringChar K ≠ 2)
    [AddCommGroup V] [Module K V] (b : Module.Basis (Fin 3) K V) :
    Submodule.span K ({LambdaS2.distinguished b} : Set (LambdaS2 K V 6)) = ⊤ := by
  rw [eq_top_iff, ← LambdaS2.span_homCycleFree_partitionGen_of_ringChar_ne_two hchar2 b,
    Submodule.span_le]
  rintro _ ⟨P, rfl⟩
  rw [SetLike.mem_coe]
  obtain ⟨t, σ, ht⟩ := P.exists_canonMask_perm 2
  rw [← permVertex_mem_span_distinguished_iff hchar2 b σ⁻¹ (LambdaS2.partitionGen b P.1),
    LambdaS2.permVertex_partitionGen]
  have hcomp : (P.1.permVertexTop σ⁻¹).comp 2 = graphOfMask (K6Tables.canonMask t) := by
    rw [EdgePartition.comp_permVertexTop, ht, map_map_inv]
  fin_cases t
  · exact mem_span_distinguished_of_canon0 hchar2 b _ hcomp
  · exact mem_span_distinguished_of_canon1 hchar2 b _ hcomp
  · exact mem_span_distinguished_of_canon2 hchar2 b _ hcomp
  · exact mem_span_distinguished_of_canon3 hchar2 b _ hcomp

/-- Dimension upper bound in Proposition 4.1 (`dimless1`, `main.tex:1651-1659`): if
`ringChar K ≠ 2` and `Module.finrank K V = 3`, then `Module.finrank K (LambdaS2 K V 6) ≤ 1`. -/
theorem finrank_lambdaS2_six_le_one {K V : Type*} [Field K] (hchar2 : ringChar K ≠ 2)
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] (hdim : Module.finrank K V = 3) :
    Module.finrank K (LambdaS2 K V 6) ≤ 1 := by
  let b : Module.Basis (Fin 3) K V := Module.finBasisOfFinrankEq K V hdim
  have hsp := span_distinguished_three_eq_top hchar2 b
  exact finrank_le_one (LambdaS2.distinguished b) fun w ↦
    Submodule.mem_span_singleton.mp (hsp.symm ▸ Submodule.mem_top)

/-- Border representation in Proposition 4.1 (`dimless1`, `main.tex:1651-1659`): every element
`x : LambdaS2 K V 6` can be written as a block-border extension of an element of
`LambdaS2 K (Submodule.span K {b 0, b 1}) 4` with corner `b 2`, and lies in
`Submodule.span K {LambdaS2.distinguished b}`. -/
theorem exists_blockBorderLambda_eq_self_six {K V : Type*} [Field K] (hchar2 : ringChar K ≠ 2)
    [AddCommGroup V] [Module K V] (b : Module.Basis (Fin 3) K V) (x : LambdaS2 K V 6) :
    (∃ (y : LambdaS2 K (Submodule.span K ({b 0, b 1} : Set V)) 4) (B : BorderTensor K V 4),
      LambdaS2.blockBorderLambda (k := K) (V := V)
        (LambdaS2.mapLinear (Submodule.span K ({b 0, b 1} : Set V)).subtype y) B (b 2) = x) ∧
      x ∈ Submodule.span K ({LambdaS2.distinguished b} : Set (LambdaS2 K V 6)) := by
  have hx : x ∈ Submodule.span K ({LambdaS2.distinguished b} : Set (LambdaS2 K V 6)) :=
    (span_distinguished_three_eq_top hchar2 b).symm ▸ Submodule.mem_top
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hx
  refine ⟨⟨r • LambdaS2.distinguished (spanTwoBasis b), ⨂ₜ[K] q, b (distinguishedBorder 2 q), ?_⟩,
    hx⟩
  rw [map_smul, map_smul, LinearMap.smul_apply,
    mapLinear_distinguished_eq_topLeftDistinguished (spanTwoBasis b) b _ (spanTwoBasis_coe b)]
  simpa using congrArg (r • ·)
    (blockBorderLambda_topLeftDistinguished_distinguishedBorder (k := K) (V := V) (d := 2) b)

end Proposition41

section DeterminantThreeAndTheorem56

/-- Definition 5.4 (`detS2d3`, `main.tex:2050-2055`): multilinear determinant-like form
$\mathrm{Det}^{S^2} : V^{15} \to k$ for $d = 3$ summed over all 66,240 homogeneous cycle-free
`3`-partitions of $K_6$ with signs $\varepsilon^{S^2}_3$. -/
noncomputable def detS2ThreeMultilinear {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    (b : Module.Basis (Fin 3) k V) : MultilinearMap (RingHom.id k) (fun _ : sym2LT 6 ↦ V) k :=
  detS2MultilinearOfSign b epsilonS2Three

theorem detS2ThreeMultilinear_def {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    (b : Module.Basis (Fin 3) k V) :
    detS2ThreeMultilinear b = detS2MultilinearOfSign b epsilonS2Three := by rfl

@[simp] theorem detS2ThreeMultilinear_apply {k V : Type*} [CommRing k] [AddCommGroup V]
    [Module k V] (b : Module.Basis (Fin 3) k V) (v : sym2LT 6 → V) :
    detS2ThreeMultilinear b v =
      ∑ P : HomCycleFreePartition (⊤ : SimpleGraph (Fin 6)) 3,
        (epsilonS2Three P : k) * monomialMultilinearMap b P.1 v :=
  detS2MultilinearOfSign_apply b epsilonS2Three v

/-- Definition 5.4 (`detS2d3`, `main.tex:2050-2055`): linear determinant-like functional
$\mathrm{Det}^{S^2} : \mathcal{T}^{S^2}_V(7) \to k$ for $d = 3$ over any commutative ring `k`. -/
noncomputable def detS2Three {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    (b : Module.Basis (Fin 3) k V) : TensorS2 k V 6 →ₗ[k] k :=
  detS2OfSign b epsilonS2Three

theorem detS2Three_def {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    (b : Module.Basis (Fin 3) k V) :
    detS2Three b = detS2OfSign b epsilonS2Three := by rfl

@[simp] theorem lift_detS2ThreeMultilinear {k V : Type*} [CommRing k] [AddCommGroup V]
    [Module k V] (b : Module.Basis (Fin 3) k V) :
    PiTensorProduct.lift (detS2ThreeMultilinear b) = detS2Three b :=
  lift_detS2MultilinearOfSign b epsilonS2Three

@[simp] theorem detS2Three_partitionTensor {k V : Type*} [CommRing k] [AddCommGroup V]
    [Module k V] (b : Module.Basis (Fin 3) k V)
    (P : HomCycleFreePartition (⊤ : SimpleGraph (Fin 6)) 3) :
    detS2Three b (partitionTensor b P.1) = (epsilonS2Three P : k) :=
  detS2OfSign_partitionTensor b epsilonS2Three P

@[simp] theorem detS2Three_distinguishedTensor {k V : Type*} [CommRing k] [AddCommGroup V]
    [Module k V] (b : Module.Basis (Fin 3) k V) :
    detS2Three b (distinguishedTensor b) = 1 := by
  rw [distinguishedTensor_eq_partitionTensor, detS2Three_partitionTensor,
    epsilonS2Three_distinguishedPartition]
  simp

/-- Lemma 5.5 (`lemmadet3`, `main.tex:2057-2157`): `detS2ThreeMultilinear b` vanishes whenever
`v` takes equal values on the three edges of a triangle `x < y < z` in `Fin 6`. -/
theorem detS2ThreeMultilinear_eq_zero_of_triangle_eq {k V : Type*} [CommRing k] [AddCommGroup V]
    [Module k V] (b : Module.Basis (Fin 3) k V) {v : sym2LT 6 → V} {x y z : Fin 6}
    (hxy : x < y) (hyz : y < z) (h₁ : v ⟨(x, y), hxy⟩ = v ⟨(x, z), hxy.trans hyz⟩)
    (h₂ : v ⟨(x, z), hxy.trans hyz⟩ = v ⟨(y, z), hyz⟩) :
    detS2ThreeMultilinear b v = 0 :=
  detS2MultilinearOfSign_eq_zero_of_triangle_eq b epsilonS2Three
    (fun P _ _ _ hxy' hyz' hxz' ↦ epsilonS2Three_faceInvolution P hxy' hyz' hxz') hxy hyz h₁ h₂

/-- Lemma 5.5 (`lemmadet3`, `main.tex:2057-2157`): `IdealS2 k V 6` lies in
`LinearMap.ker (detS2Three b)` over any commutative ring `k`. -/
theorem idealS2_six_le_ker_detS2Three {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    (b : Module.Basis (Fin 3) k V) : IdealS2 k V 6 ≤ LinearMap.ker (detS2Three b) :=
  idealS2_le_ker_detS2OfSign b epsilonS2Three
    (fun P _ _ _ hxy hyz hxz ↦ epsilonS2Three_faceInvolution P hxy hyz hxz)

theorem detS2Three_mem_ker_idealS2 {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    (b : Module.Basis (Fin 3) k V) {x : TensorS2 k V 6} (hx : x ∈ IdealS2 k V 6) :
    detS2Three b x = 0 :=
  LinearMap.mem_ker.mp (idealS2_six_le_ker_detS2Three b hx)

namespace LambdaS2

/-- Quotient descent of `detS2Three b` to $\det^{S^2} : \Lambda^{S^2}_V(7) \to k$. -/
noncomputable def detS2Three {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    (b : Module.Basis (Fin 3) k V) : LambdaS2 k V 6 →ₗ[k] k :=
  detS2OfSign b epsilonS2Three
    (fun P _ _ _ hxy hyz hxz ↦ epsilonS2Three_faceInvolution P hxy hyz hxz)

theorem detS2Three_def {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    (b : Module.Basis (Fin 3) k V) :
    detS2Three b = detS2OfSign b epsilonS2Three
      (fun P _ _ _ hxy hyz hxz ↦ epsilonS2Three_faceInvolution P hxy hyz hxz) := by rfl

@[simp] theorem detS2Three_mkQ {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    (b : Module.Basis (Fin 3) k V) (x : TensorS2 k V 6) :
    detS2Three b (mkQ k V 6 x) = Papers.arxiv_2102_09422.detS2Three b x := by
  rw [detS2Three_def, Papers.arxiv_2102_09422.detS2Three_def]
  exact detS2OfSign_mkQ b epsilonS2Three
    (fun P _ _ _ hxy hyz hxz ↦ epsilonS2Three_faceInvolution P hxy hyz hxz) x

@[simp] theorem detS2Three_partitionGen {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    (b : Module.Basis (Fin 3) k V) (P : HomCycleFreePartition (⊤ : SimpleGraph (Fin 6)) 3) :
    detS2Three b (partitionGen b P.1) = (epsilonS2Three P : k) := by
  rw [partitionGen_def, detS2Three_mkQ, Papers.arxiv_2102_09422.detS2Three_partitionTensor]

@[simp] theorem detS2Three_distinguished {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    (b : Module.Basis (Fin 3) k V) : detS2Three b (distinguished b) = 1 := by
  rw [distinguished_def, detS2Three_mkQ, detS2Three_distinguishedTensor]

/-- Over any nontrivial commutative ring `k`, `LambdaS2.distinguished b ≠ 0` for a 3-element
basis `b` of `V`. -/
theorem distinguished_three_ne_zero {k V : Type*} [CommRing k] [Nontrivial k] [AddCommGroup V]
    [Module k V] (b : Module.Basis (Fin 3) k V) : distinguished b ≠ 0 := by
  intro hzero
  have hev := congrArg (detS2Three b) hzero
  rw [detS2Three_distinguished, map_zero] at hev
  exact one_ne_zero hev

end LambdaS2

/-- Dimension lower bound for $d = 3$ over an arbitrary field `K` (including characteristic 2): if
`Module.finrank K V = 3`, then `1 ≤ Module.finrank K (LambdaS2 K V 6)`. -/
theorem one_le_finrank_lambdaS2_six {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (hdim : Module.finrank K V = 3) :
    1 ≤ Module.finrank K (LambdaS2 K V 6) := by
  let b : Module.Basis (Fin 3) K V := Module.finBasisOfFinrankEq K V hdim
  exact one_le_finrank_lambdaS2_of_sgn b epsilonS2Three
    (fun P _ _ _ hxy hyz hxz ↦ epsilonS2Three_faceInvolution P hxy hyz hxz) (by simp)

/-- Theorem 5.6 (`th1B`, `main.tex:2161-2165`): over any field `K` with `ringChar K ≠ 2`, if
`Module.finrank K V = 3`, then `Module.finrank K (LambdaS2 K V 6) = 1`. -/
theorem finrank_lambdaS2_six {K V : Type*} [Field K] (hchar2 : ringChar K ≠ 2)
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] (hdim : Module.finrank K V = 3) :
    Module.finrank K (LambdaS2 K V 6) = 1 :=
  le_antisymm (finrank_lambdaS2_six_le_one hchar2 hdim) (one_le_finrank_lambdaS2_six hdim)

/-- Canonical basis `{E_3}` of `LambdaS2 K V 6` induced by a 3-element basis `b` of `V` when
`ringChar K ≠ 2`. -/
noncomputable def basisDistinguishedThree {K V : Type*} [Field K] (hchar2 : ringChar K ≠ 2)
    [AddCommGroup V] [Module K V] (b : Module.Basis (Fin 3) K V) :
    Module.Basis Unit K (LambdaS2 K V 6) :=
  Module.Basis.mk (linearIndependent_unique_iff.mpr (LambdaS2.distinguished_three_ne_zero b))
    (by rw [Set.range_const]; exact (span_distinguished_three_eq_top hchar2 b).ge)

@[simp] theorem basisDistinguishedThree_apply {K V : Type*} [Field K] (hchar2 : ringChar K ≠ 2)
    [AddCommGroup V] [Module K V] (b : Module.Basis (Fin 3) K V) :
    basisDistinguishedThree hchar2 b () = LambdaS2.distinguished b := by
  simp [basisDistinguishedThree]

/-- Intended-domain joint non-vacuity check on `ℚ³`: the standing characteristic hypotheses,
`finrank ℚ (Fin 3 → ℚ) = 3`, `finrank ℚ (LambdaS2 ℚ (Fin 3 → ℚ) 6) = 1`, nonvanishing of `E_3`,
and `detS2Three (Pi.basisFun ℚ (Fin 3)) (LambdaS2.distinguished (Pi.basisFun ℚ (Fin 3))) = 1`
hold simultaneously. -/
theorem rat_three_nonvacuity :
    let b : Module.Basis (Fin 3) ℚ (Fin 3 → ℚ) := Pi.basisFun ℚ (Fin 3)
    ringChar ℚ ≠ 2 ∧ ringChar ℚ ≠ 3 ∧ Module.finrank ℚ (Fin 3 → ℚ) = 3 ∧
      Module.finrank ℚ (LambdaS2 ℚ (Fin 3 → ℚ) 6) = 1 ∧
      LambdaS2.distinguished b ≠ 0 ∧ LambdaS2.detS2Three b (LambdaS2.distinguished b) = 1 := by
  intro b
  have h2 : ringChar ℚ ≠ 2 := by simp
  have h3 : ringChar ℚ ≠ 3 := by simp
  have hdim : Module.finrank ℚ (Fin 3 → ℚ) = 3 := Module.finrank_fin_fun ℚ
  exact ⟨h2, h3, hdim, finrank_lambdaS2_six h2 hdim, LambdaS2.distinguished_three_ne_zero b,
    LambdaS2.detS2Three_distinguished b⟩

end DeterminantThreeAndTheorem56

end Papers.arxiv_2102_09422
