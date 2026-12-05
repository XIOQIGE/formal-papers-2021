module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Hieu Ha Van, Vu Le Anh, and Hoa Duong Quang,
"Classification of a Class of Solvable Real Lie Algebras by using Techniques in Matrix Theory",
arXiv:2108.08159 (staged source HieuVuHoa_Ver10.tex), https://arxiv.org/abs/2108.08159.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md.
-/

public import Papers.arxiv_2108_08159.Decomposable
public import TauCeti.Algebra.Lie.SemiDirect.Basic

import Papers.arxiv_2108_08159.CommutingPencils

/-!
# Semidirect Sum Structure of 1-Step Solvable $\mathrm{MD}_k(n)$-Algebras

This module establishes the dual restriction surjectivity, the restricted adjoint span
$\langle \mathcal{S} \rangle$, and the semidirect-sum decomposition theorem for $1$-step solvable
real $\mathrm{MD}_k(n)$-algebras with $\dim_{\mathbb{R}} L^1 > n - k$ of Hieu Ha Van, Vu Le Anh,
and Hoa Duong Quang, *Classification of a Class of Solvable Real Lie Algebras by using Techniques
in Matrix Theory* (`arXiv:2108.08159`, staged source `HieuVuHoa_Ver10.tex`), proved under standard
Lean axioms.

## Main declarations

- **Dual extension and derived-ideal adjoint linear map**:
  `Papers.arxiv_2108_08159.restrictDerivedOne_surjective`,
  `Papers.arxiv_2108_08159.adDerivedOneHom`,
  `Papers.arxiv_2108_08159.adDerivedOneHom_def`,
  `Papers.arxiv_2108_08159.adDerivedOneHom_apply`,
  `Papers.arxiv_2108_08159.coe_ad_derivedSeries_one_apply`,
  `Papers.arxiv_2108_08159.span_range_adDerivedOne`,
  `Papers.arxiv_2108_08159.mem_range_adDerivedOneHom_iff`,
  `Papers.arxiv_2108_08159.commute_of_mem_range_adDerivedOneHom`.
- **Semidirect sum structure (Theorem 3.2, `\label{theorem1}`)**:
  `Papers.arxiv_2108_08159.IsMDkNAlgebra.iSup_range_adDerivedOne_eq_top`,
  `Papers.arxiv_2108_08159.exists_isCompl_abelian_lieSubalgebra_of_bijective_adDerivedOne`,
  `Papers.arxiv_2108_08159.exists_bijective_adDerivedOne_of_isStepSolvable_one`,
  `Papers.arxiv_2108_08159.exists_isCompl_abelian_lieSubalgebra_of_isStepSolvable_one`,
  `Papers.arxiv_2108_08159.exists_semiDirectSum_abelian_of_isStepSolvable_one`,
  `Papers.arxiv_2108_08159.IsMDkNAlgebra.semiDirectSum_of_isStepSolvable_one`.
-/

@[expose] public section

namespace Papers.arxiv_2108_08159

open LieAlgebra Module.Dual TauCeti

/-! ### 1. Dual Extension and Adjoint Action Span on `derivedSeries R L 1` -/

section ExtendDerivedOne
variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]

/-- Every linear functional on `LieAlgebra.derivedSeries K L 1` extends to a linear functional on
`L`. -/
theorem restrictDerivedOne_surjective :
    Function.Surjective (restrictDerivedOne (R := K) (L := L)) := by
  intro φ
  obtain ⟨U, hU⟩ := Submodule.exists_isCompl (LieAlgebra.derivedSeries K L 1).toSubmodule
  refine ⟨φ.comp ((LieAlgebra.derivedSeries K L 1).toSubmodule.projectionOnto U hU), ?_⟩
  ext z
  rw [restrictDerivedOne_apply, LinearMap.comp_apply, Submodule.projectionOnto_apply_left hU z]

end ExtendDerivedOne

section AdDerivedOneSpan
variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

private theorem lie_mem_derivedSeries_one (x y : L) : ⁅x, y⁆ ∈ derivedSeries R L 1 := by
  rw [derivedSeries_def, derivedSeriesOfIdeal_succ, derivedSeriesOfIdeal_zero]
  exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top x) (LieSubmodule.mem_top y)

variable (R L) in
/-- The restricted adjoint action $x \mapsto \mathrm{ad}^1_x$ bundled as an $R$-linear map
`L →ₗ[R] Module.End R (derivedSeries R L 1)`. Its range `LinearMap.range (adDerivedOneHom R L)` is
the subspace $\langle \mathcal{S} \rangle$ spanned by $\{\mathrm{ad}^1_x : x \in L\}$. -/
def adDerivedOneHom : L →ₗ[R] Module.End R (derivedSeries R L 1) where
  toFun := adDerivedOne R L
  map_add' := adDerivedOne_add R L
  map_smul' := adDerivedOne_smul R L

theorem adDerivedOneHom_def :
    (adDerivedOneHom R L : L → Module.End R (derivedSeries R L 1)) = adDerivedOne R L := rfl

@[simp, grind =] theorem adDerivedOneHom_apply (x : L) :
    adDerivedOneHom R L x = adDerivedOne R L x := rfl

/-- Coercing the ideal derivation `LieIdeal.ad (derivedSeries R L 1) x` to a linear endomorphism
recovers `adDerivedOne R L x`. -/
@[simp, grind =] theorem coe_ad_derivedSeries_one_apply (x : L) :
    (LieIdeal.ad (derivedSeries R L 1) x : Module.End R (derivedSeries R L 1)) =
      adDerivedOne R L x := by
  ext z
  simp

variable (R L) in
/-- Since `x ↦ adDerivedOne R L x` is `R`-linear, the `R`-linear span of
`{adDerivedOne R L x | x : L}` coincides with `LinearMap.range (adDerivedOneHom R L)`. -/
@[simp, grind =] theorem span_range_adDerivedOne :
    Submodule.span R (Set.range (adDerivedOne R L)) = LinearMap.range (adDerivedOneHom R L) := by
  have hset : Set.range (adDerivedOne R L) =
      (LinearMap.range (adDerivedOneHom R L) : Set (Module.End R (derivedSeries R L 1))) := by
    ext f
    simp
  rw [hset, Submodule.span_coe_eq_restrictScalars, Submodule.restrictScalars_self]

theorem mem_range_adDerivedOneHom_iff
    {f : Module.End R (derivedSeries R L 1)} :
    f ∈ LinearMap.range (adDerivedOneHom R L) ↔ ∃ x : L, adDerivedOne R L x = f :=
  Iff.rfl

/-- In a $1$-step solvable Lie algebra, all operators in the adjoint action subspace
`LinearMap.range (adDerivedOneHom R L)` commute pairwise under composition. -/
theorem commute_of_mem_range_adDerivedOneHom (h : IsStepSolvable R L 1)
    {f g : Module.End R (derivedSeries R L 1)}
    (hf : f ∈ LinearMap.range (adDerivedOneHom R L))
    (hg : g ∈ LinearMap.range (adDerivedOneHom R L)) :
    f ∘ₗ g = g ∘ₗ f := by
  obtain ⟨x, rfl⟩ := mem_range_adDerivedOneHom_iff.mp hf
  obtain ⟨y, rfl⟩ := mem_range_adDerivedOneHom_iff.mp hg
  exact commute_adDerivedOne_of_isStepSolvable_one h x y

theorem adDerivedOne_eq_zero_of_mem [IsLieAbelian (derivedSeries R L 1)]
    {z : L} (hz : z ∈ derivedSeries R L 1) :
    adDerivedOne R L z = 0 := by
  ext w
  change (adDerivedOne R L z w : L) = 0
  rw [coe_adDerivedOne_apply]
  exact LieIdeal.lie_eq_zero_of_mem hz w.2

theorem range_adDerivedOneHom_eq_range_comp_of_isCompl
    [IsLieAbelian (derivedSeries R L 1)] {A : LieSubalgebra R L}
    (hCompl : IsCompl (derivedSeries R L 1).toSubmodule A.toSubmodule) :
    LinearMap.range (adDerivedOneHom R L) =
      LinearMap.range ((adDerivedOneHom R L).comp A.toSubmodule.subtype) := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x, rfl⟩
    have hx : x ∈ (derivedSeries R L 1).toSubmodule ⊔ A.toSubmodule :=
      hCompl.sup_eq_top.symm ▸ Submodule.mem_top
    obtain ⟨z, hz, a, ha, rfl⟩ := Submodule.mem_sup.mp hx
    refine ⟨⟨a, ha⟩, ?_⟩
    change adDerivedOne R L a = adDerivedOne R L (z + a)
    rw [adDerivedOne_add, adDerivedOne_eq_zero_of_mem hz, zero_add]
  · rintro _ ⟨a, rfl⟩
    exact ⟨(a : L), rfl⟩

end AdDerivedOneSpan

/-! ### 2. Semidirect Sum Structure of 1-Step Solvable $\mathrm{MD}_k(n)$-Algebras -/

section StructureTheoremOne

/-- In any $\mathrm{MD}_k(n)$-algebra $L$ over a field $K$ satisfying
$n - k < \dim_K L^1$, the images of the restricted adjoint operators $\mathrm{ad}^1_y$ ($y \in L$)
span the entire first derived ideal $L^1$. -/
theorem IsMDkNAlgebra.iSup_range_adDerivedOne_eq_top {K L : Type*} [Field K] [LieRing L]
    [LieAlgebra K L] {k n : ℕ} (hMDn : IsMDkNAlgebra K L k n)
    (hdim : n - k < Module.finrank K (derivedSeries K L 1)) :
    (⨆ y : L, LinearMap.range (adDerivedOne K L y)) = ⊤ := by
  obtain ⟨hMDk, hn⟩ := (isMDkNAlgebra_iff K L).mp hMDn
  have : FiniteDimensional K L := ((isMDkAlgebra_iff K L).mp hMDk).1
  have hkn : k ≤ n := hn ▸ hMDk.le_finrank
  let W : Submodule K (derivedSeries K L 1) := ⨆ y : L, LinearMap.range (adDerivedOne K L y)
  by_contra hne
  have hlt : W < ⊤ := lt_top_iff_ne_top.mpr hne
  obtain ⟨w₀, -, hw₀⟩ := IsConcreteLE.exists_of_lt hlt
  obtain ⟨F₀, hF₀w₀, hF₀map⟩ := W.exists_dual_map_eq_bot_of_notMem hw₀ inferInstance
  obtain ⟨F, hFres⟩ := restrictDerivedOne_surjective F₀
  have hF_ne : restrictDerivedOne F ≠ 0 := by
    rw [hFres]
    exact fun h0 ↦ hF₀w₀ (LinearMap.congr_fun h0 w₀)
  have hFk : coadjointOrbitDim F = k :=
    hMDk.coadjointOrbitDim_eq_of_restrictDerivedOne_ne_zero hF_ne
  have hle : (derivedSeries K L 1).toSubmodule ≤ (lieAnnihilator K L F).toSubmodule := by
    rw [← ker_kirillovForm F]
    intro z hz
    rw [LinearMap.mem_ker]
    ext y
    rw [kirillovForm_apply, LinearMap.zero_apply, ← lie_skew z y, map_neg, neg_eq_zero]
    have hmemW : adDerivedOne K L y ⟨z, hz⟩ ∈ W :=
      Submodule.mem_iSup_of_mem y ⟨⟨z, hz⟩, rfl⟩
    have hzero : F₀ (adDerivedOne K L y ⟨z, hz⟩) = 0 :=
      (Submodule.mem_bot K).mp (hF₀map ▸ Submodule.mem_map_of_mem hmemW)
    calc F ⁅y, z⁆ = restrictDerivedOne F (adDerivedOne K L y ⟨z, hz⟩) := by
          rw [restrictDerivedOne_apply, coe_adDerivedOne_apply]
      _ = F₀ (adDerivedOne K L y ⟨z, hz⟩) := by rw [hFres]
      _ = 0 := hzero
  have hmono : Module.finrank K (derivedSeries K L 1) ≤
      Module.finrank K (lieAnnihilator K L F).toSubmodule :=
    Submodule.finrank_mono hle
  have hsum := Submodule.finrank_quotient_add_finrank (lieAnnihilator K L F).toSubmodule
  rw [← coadjointOrbitDim_def, hFk, hn] at hsum
  omega

/-- If a Lie algebra $L$ over a commutative ring $R$ admits $x \in L$ whose restricted adjoint
operator $\mathrm{ad}^1_x$ on $L^1$ is bijective, then the centralizer $\{y \in L \mid [x, y] = 0\}$
is an abelian Lie subalgebra $A \le L$ complementary to $L^1$, exhibiting $L$ as the semidirect sum
$L^1 \rtimes A$ under the adjoint action. -/
theorem exists_isCompl_abelian_lieSubalgebra_of_bijective_adDerivedOne
    {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] {x : L}
    (hx : Function.Bijective (adDerivedOne R L x)) :
    ∃ A : LieSubalgebra R L,
      IsLieAbelian ↥A ∧
      IsCompl (derivedSeries R L 1).toSubmodule A.toSubmodule ∧
      Nonempty
        (L ≃ₗ⁅R⁆ ↥(derivedSeries R L 1) ⋊⁅(LieIdeal.ad (derivedSeries R L 1)).comp A.incl⁆ ↥A) := by
  let A : LieSubalgebra R L :=
    { carrier := {y : L | ⁅x, y⁆ = 0}
      add_mem' := fun {y z} hy hz ↦ by
        simp only [Set.mem_ofPred_eq] at hy hz ⊢
        rw [lie_add, hy, hz, add_zero]
      zero_mem' := lie_zero x
      smul_mem' := fun c {y} hy ↦ by
        simp only [Set.mem_ofPred_eq] at hy ⊢
        rw [lie_smul, hy, smul_zero]
      lie_mem' := fun {y z} hy hz ↦ by
        simp only [Set.mem_ofPred_eq] at hy hz ⊢
        rw [leibniz_lie, hy, hz, zero_lie, lie_zero, add_zero] }
  have habA : IsLieAbelian ↥A := by
    refine ⟨fun y z ↦ Subtype.ext ?_⟩
    have hmem1 : ⁅(y : L), (z : L)⁆ ∈ derivedSeries R L 1 := lie_mem_derivedSeries_one _ _
    have hmemA : ⁅x, ⁅(y : L), (z : L)⁆⁆ = 0 := (⁅y, z⁆ : ↥A).2
    have had0 : adDerivedOne R L x ⟨⁅(y : L), (z : L)⁆, hmem1⟩ = adDerivedOne R L x 0 := by
      rw [map_zero]
      exact Subtype.ext hmemA
    change ⁅(y : L), (z : L)⁆ = 0
    exact congrArg Subtype.val (hx.1 had0)
  have hCompl : IsCompl (derivedSeries R L 1).toSubmodule A.toSubmodule := by
    refine ⟨Submodule.disjoint_def.mpr fun y hy1 hyA ↦ ?_,
      codisjoint_iff.mpr (eq_top_iff.mpr fun y _ ↦ ?_)⟩
    · have had0 : adDerivedOne R L x ⟨y, hy1⟩ = adDerivedOne R L x 0 := by
        rw [map_zero]
        exact Subtype.ext hyA
      exact congrArg Subtype.val (hx.1 had0)
    · obtain ⟨z, hz⟩ := hx.2 ⟨⁅x, y⁆, lie_mem_derivedSeries_one x y⟩
      have hyz : y - (z : L) ∈ A.toSubmodule := by
        change ⁅x, y - (z : L)⁆ = 0
        rw [lie_sub, ← coe_adDerivedOne_apply, hz, sub_self]
      have hdecomp : y = (z : L) + (y - (z : L)) := (add_sub_cancel (z : L) y).symm
      rw [hdecomp]
      exact Submodule.add_mem_sup z.2 hyz
  exact ⟨A, habA, hCompl, LieIdeal.nonempty_lieEquiv_semiDirectSum (derivedSeries R L 1) A hCompl⟩

/-- In any $1$-step solvable real $\mathrm{MD}_k(n)$-algebra $L$ with
$n - k < \dim_{\mathbb{R}} L^1$, there exists $x \in L$ whose restricted adjoint operator
$\mathrm{ad}^1_x$ is a linear automorphism of $L^1$. -/
theorem exists_bijective_adDerivedOne_of_isStepSolvable_one
    {L : Type*} [LieRing L] [LieAlgebra ℝ L] {k n : ℕ}
    (hstep : IsStepSolvable ℝ L 1) (hMDn : IsMDkNAlgebra ℝ L k n)
    (hdim : n - k < Module.finrank ℝ (derivedSeries ℝ L 1)) :
    ∃ x : L, Function.Bijective (adDerivedOne ℝ L x) := by
  have : FiniteDimensional ℝ L := ((isMDkAlgebra_iff ℝ L).mp ((isMDkNAlgebra_iff ℝ L).mp hMDn).1).1
  let b := Module.finBasis ℝ L
  let f : Fin (Module.finrank ℝ L) → Module.End ℝ (derivedSeries ℝ L 1) :=
    fun i ↦ adDerivedOne ℝ L (b i)
  have hcomm : ∀ i j, f i ∘ₗ f j = f j ∘ₗ f i :=
    fun i j ↦ commute_adDerivedOne_of_isStepSolvable_one hstep (b i) (b j)
  have hspan : (⨆ i, LinearMap.range (f i)) = ⊤ := by
    rw [eq_top_iff, ← hMDn.iSup_range_adDerivedOne_eq_top hdim, iSup_le_iff]
    rintro y _ ⟨z, rfl⟩
    have hy : adDerivedOne ℝ L y = ∑ i, b.repr y i • f i := by
      conv_lhs => rw [← b.sum_repr y]
      simp only [← adDerivedOneHom_apply, map_sum, map_smul, f]
    rw [hy, LinearMap.sum_apply]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [LinearMap.smul_apply, ← map_smul (f i)]
    exact Submodule.mem_iSup_of_mem i ⟨b.repr y i • z, rfl⟩
  obtain ⟨α, hα⟩ := exists_bijective_sum_smul_of_commute_iSup_range_eq_top f hcomm hspan
  refine ⟨∑ i, α i • b i, ?_⟩
  have hsum : adDerivedOne ℝ L (∑ i, α i • b i) = ∑ i, α i • f i := by
    simp only [← adDerivedOneHom_apply, map_sum, map_smul, f]
  rwa [hsum]

/-- Every $1$-step solvable real $\mathrm{MD}_k(n)$-algebra $L$ with $n - k < \dim_{\mathbb{R}} L^1$
admits an abelian Lie subalgebra $A \le L$ complementary to $L^1$, so that $L$ is isomorphic to the
semidirect sum $L^1 \rtimes A$ under the adjoint action. -/
theorem exists_isCompl_abelian_lieSubalgebra_of_isStepSolvable_one
    {L : Type*} [LieRing L] [LieAlgebra ℝ L] {k n : ℕ}
    (hstep : IsStepSolvable ℝ L 1) (hMDn : IsMDkNAlgebra ℝ L k n)
    (hdim : n - k < Module.finrank ℝ (derivedSeries ℝ L 1)) :
    ∃ A : LieSubalgebra ℝ L,
      IsLieAbelian ↥A ∧
      IsCompl (derivedSeries ℝ L 1).toSubmodule A.toSubmodule ∧
      Nonempty
        (L ≃ₗ⁅ℝ⁆ ↥(derivedSeries ℝ L 1) ⋊⁅(LieIdeal.ad (derivedSeries ℝ L 1)).comp A.incl⁆ ↥A) := by
  obtain ⟨x, hx⟩ := exists_bijective_adDerivedOne_of_isStepSolvable_one hstep hMDn hdim
  exact exists_isCompl_abelian_lieSubalgebra_of_bijective_adDerivedOne hx

/-- Semidirect-sum decomposition of a $1$-step solvable real $\mathrm{MD}_k(n)$-algebra $L$ with
$n - k < \dim_{\mathbb{R}} L^1$, recording the dimension $n - \dim_{\mathbb{R}} L^1$ of the abelian
subalgebra $A \le L$ and the representation $\rho(x) = \mathrm{ad}^1_x$ on $L^1$. -/
theorem exists_semiDirectSum_abelian_of_isStepSolvable_one
    {L : Type*} [LieRing L] [LieAlgebra ℝ L] {k n : ℕ}
    (hstep : IsStepSolvable ℝ L 1) (hMDn : IsMDkNAlgebra ℝ L k n)
    (hdim : n - k < Module.finrank ℝ (derivedSeries ℝ L 1)) :
    ∃ (A : LieSubalgebra ℝ L)
      (ρ : ↥A →ₗ⁅ℝ⁆ LieDerivation ℝ (derivedSeries ℝ L 1) (derivedSeries ℝ L 1)),
      IsLieAbelian ↥A ∧
      Module.finrank ℝ ↥A = n - Module.finrank ℝ (derivedSeries ℝ L 1) ∧
      (∀ x : ↥A, (ρ x : Module.End ℝ (derivedSeries ℝ L 1)) = adDerivedOne ℝ L x.1) ∧
      Nonempty (L ≃ₗ⁅ℝ⁆ ↥(derivedSeries ℝ L 1) ⋊⁅ρ⁆ ↥A) := by
  obtain ⟨hMDk, hn⟩ := (isMDkNAlgebra_iff ℝ L).mp hMDn
  have : FiniteDimensional ℝ L := ((isMDkAlgebra_iff ℝ L).mp hMDk).1
  obtain ⟨A, habA, hCompl, hEquiv⟩ :=
    exists_isCompl_abelian_lieSubalgebra_of_isStepSolvable_one hstep hMDn hdim
  have hsum : Module.finrank ℝ (derivedSeries ℝ L 1) + Module.finrank ℝ ↥A = n := by
    rw [← hn, ← (Submodule.prodEquivOfIsCompl (derivedSeries ℝ L 1).toSubmodule A.toSubmodule
      hCompl).finrank_eq, Module.finrank_prod]
    rfl
  refine ⟨A, (LieIdeal.ad (derivedSeries ℝ L 1)).comp A.incl, habA, by omega, fun x ↦ ?_, hEquiv⟩
  simp

/-- Combined structure theorem for a $1$-step solvable real $\mathrm{MD}_k(n)$-algebra $L$ with
$n - k < \dim_{\mathbb{R}} L^1$: the ranges of $\mathrm{ad}^1_y$ span $L^1$, some $\mathrm{ad}^1_x$
is bijective on $L^1$, and $L$ splits as the semidirect sum $L^1 \rtimes A$ for a complementary
abelian Lie subalgebra $A \le L$. -/
theorem IsMDkNAlgebra.semiDirectSum_of_isStepSolvable_one
    {L : Type*} [LieRing L] [LieAlgebra ℝ L] {k n : ℕ}
    (hMDn : IsMDkNAlgebra ℝ L k n) (hstep : IsStepSolvable ℝ L 1)
    (hdim : n - k < Module.finrank ℝ (derivedSeries ℝ L 1)) :
    (⨆ y : L, LinearMap.range (adDerivedOne ℝ L y)) = ⊤ ∧
      (∃ x : L, Function.Bijective (adDerivedOne ℝ L x)) ∧
      ∃ A : LieSubalgebra ℝ L,
        IsLieAbelian ↥A ∧
        IsCompl (derivedSeries ℝ L 1).toSubmodule A.toSubmodule ∧
        Nonempty
          (L ≃ₗ⁅ℝ⁆
            ↥(derivedSeries ℝ L 1) ⋊⁅(LieIdeal.ad (derivedSeries ℝ L 1)).comp A.incl⁆ ↥A) :=
  ⟨hMDn.iSup_range_adDerivedOne_eq_top hdim,
    exists_bijective_adDerivedOne_of_isStepSolvable_one hstep hMDn hdim,
    exists_isCompl_abelian_lieSubalgebra_of_isStepSolvable_one hstep hMDn hdim⟩

end StructureTheoremOne

end Papers.arxiv_2108_08159
