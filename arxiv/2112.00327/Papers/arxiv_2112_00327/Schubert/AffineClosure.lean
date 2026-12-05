module

/- Source paper attribution (adapted work):
   Adapted from: Nathaniel Gallup, "Well-Ordered Flag Spaces as Functors of Points",
   arXiv:2112.00327 (v1), https://arxiv.org/abs/2112.00327. Copyright (c) 2021
   Nathaniel Gallup, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
     https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5). Modifications: AI-generated Lean 4 formalization; no endorsement by the
   original author is implied.
-/

public import Papers.arxiv_2112_00327.Schubert.Defs
public import Papers.arxiv_2112_00327.Schubert.Minors
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Flat.Stability

/-!
# Affine Representability, $B$-Stability, and Bruhat Containment of Schubert Cell Closures

Formalizes Section 10 (`AG_Paper.tex`, lines 2442--2651) of Nathaniel Gallup, *Well-Ordered Flag
Spaces as Functors of Points* (`arXiv:2112.00327v1`), under standard Lean axioms. Errata: None.
-/

@[expose] public section
namespace Papers.arxiv_2112_00327
open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite _root_.AlgebraicGeometry

/-! ### 1. Support Bounds Adapted to Permutations and Affine Closure of Schubert Cells -/
namespace AlgebraicGeometry
universe u
/-- Column support bound sending $j$ to $\{ i \mid i \le n(j) \}$ under `natIdxOrderIso`. -/
def initialIntervalBound (n : ℕ → ℕ) : ColSupportBound NatIdx.{u} NatIdx.{u} := fun j ↦ (Finset.Iic
    (n (natIdxOrderIso.{u} j))).map natIdxOrderIso.{u}.symm.toEmbedding
@[simp, grind =] theorem mem_initialIntervalBound_iff {n : ℕ → ℕ} {i j : NatIdx.{u}} : i ∈
    initialIntervalBound.{u} n j ↔ natIdxOrderIso.{u} i ≤ n (natIdxOrderIso.{u} j) := by
  simp only [initialIntervalBound, Finset.mem_map, Finset.mem_Iic]
  exact ⟨fun ⟨m, hm, hmi⟩ ↦ hmi ▸ by simpa using hm,
    fun h ↦ ⟨natIdxOrderIso.{u} i, h, natIdxOrderIso.{u}.symm_apply_apply i⟩⟩
/-- Support bounds $(X, Y)$ adapted to $\sigma \in \mathrm{Perm}(\mathbb{N})$ (`AG_Paper.tex`). -/
def IsAdaptedSupportPair (k : Type u) [CommRing k] (σ : _root_.Equiv.Perm ℕ) (X Y : ColSupportBound
    NatIdx.{u} NatIdx.{u}) : Prop := (∃ n : ℕ → ℕ, Monotone n ∧ X = initialIntervalBound.{u} n) ∧ (∃
    m : ℕ → ℕ, Monotone m ∧ Y = initialIntervalBound.{u} m) ∧ bruhatCellNat k σ ≤ glSuppSubfunctor k
    NatIdx.{u} X Y
@[simp, grind =] theorem isAdaptedSupportPair_iff {k : Type u} [CommRing k] {σ : _root_.Equiv.Perm
    ℕ} {X Y : ColSupportBound NatIdx.{u} NatIdx.{u}} : IsAdaptedSupportPair k σ X Y ↔ (∃ n : ℕ → ℕ,
    Monotone n ∧ X = initialIntervalBound.{u} n) ∧ (∃ m : ℕ → ℕ, Monotone m ∧ Y =
    initialIntervalBound.{u} m) ∧ bruhatCellNat k σ ≤ glSuppSubfunctor k NatIdx.{u} X Y := Iff.rfl
private theorem upper_mul_mem_initialIntervalBound {R : Type u} [CommRing R] {n : ℕ → ℕ} {u x :
    ColFiniteMatrix NatIdx.{u} NatIdx.{u} R} (hu : u.IsUpperTriangular) (hx : ∀ i j, i ∉
    initialIntervalBound.{u} n j → x i j = 0) {i j : NatIdx.{u}} (hij : i ∉ initialIntervalBound.{u}
    n j) : (u * x) i j = 0 := by
  rw [ColFiniteMatrix.mul_eq_mul, ColFiniteMatrix.mul_apply]
  refine finsum_eq_zero_of_forall_eq_zero fun l ↦ ?_
  rcases lt_or_ge l i with hli | hil; · rw [hu i l hli, zero_mul]
  rw [hx l j fun hlj ↦ hij (mem_initialIntervalBound_iff.mpr
    ((natIdxOrderIso.{u}.monotone hil).trans (mem_initialIntervalBound_iff.mp hlj))), mul_zero]
private theorem mul_upper_mem_initialIntervalBound {R : Type u} [CommRing R] {n : ℕ → ℕ} (hn :
    Monotone n) {x u : ColFiniteMatrix NatIdx.{u} NatIdx.{u} R} (hx : ∀ i j, i ∉
    initialIntervalBound.{u} n j → x i j = 0) (hu : u.IsUpperTriangular) {i j : NatIdx.{u}} (hij : i
    ∉ initialIntervalBound.{u} n j) : (x * u) i j = 0 := by
  rw [ColFiniteMatrix.mul_eq_mul, ColFiniteMatrix.mul_apply]
  refine finsum_eq_zero_of_forall_eq_zero fun l ↦ ?_
  rcases lt_or_ge j l with hjl | hlj; · rw [hu l j hjl, mul_zero]
  rw [hx i l fun hil ↦ hij (mem_initialIntervalBound_iff.mpr
    ((mem_initialIntervalBound_iff.mp hil).trans (hn (natIdxOrderIso.{u}.monotone hlj)))), zero_mul]
section AdaptedSupport
variable {k : Type u} [CommRing k] {R : CommAlgCat.{u} k}
/-- Left $B$-stability of $\mathrm{GL}_{X, Y}$ for initial-interval bounds ($m$ monotone). -/
theorem mul_mem_glSuppSubfunctor_initialIntervalBound_left (n : ℕ → ℕ) {m : ℕ → ℕ} (hm : Monotone m)
    (b : upperTriangularSubgroup NatIdx.{u} R) {g : (ColFiniteMatrix NatIdx.{u} NatIdx.{u} R)ˣ} (hg
    : g ∈ (glSuppSubfunctor k NatIdx.{u} (initialIntervalBound.{u} n) (initialIntervalBound.{u}
    m)).obj R) : (b.1 * g : (ColFiniteMatrix NatIdx.{u} NatIdx.{u} R)ˣ) ∈ (glSuppSubfunctor k
    NatIdx.{u} (initialIntervalBound.{u} n) (initialIntervalBound.{u} m)).obj R := ⟨fun _ _ ↦
    upper_mul_mem_initialIntervalBound b.2 hg.1, fun _ _ ↦ mul_upper_mem_initialIntervalBound hm
    hg.2 b.2.units_inv⟩
/-- Right $B$-stability of $\mathrm{GL}_{X, Y}$ for initial-interval bounds ($n$ monotone). -/
theorem mul_mem_glSuppSubfunctor_initialIntervalBound_right {n : ℕ → ℕ} (hn : Monotone n) (m : ℕ →
    ℕ) {g : (ColFiniteMatrix NatIdx.{u} NatIdx.{u} R)ˣ} (hg : g ∈ (glSuppSubfunctor k NatIdx.{u}
    (initialIntervalBound.{u} n) (initialIntervalBound.{u} m)).obj R) (b : upperTriangularSubgroup
    NatIdx.{u} R) : (g * b.1 : (ColFiniteMatrix NatIdx.{u} NatIdx.{u} R)ˣ) ∈ (glSuppSubfunctor k
    NatIdx.{u} (initialIntervalBound.{u} n) (initialIntervalBound.{u} m)).obj R := ⟨fun _ _ ↦
    mul_upper_mem_initialIntervalBound hn hg.1 b.2, fun _ _ ↦ upper_mul_mem_initialIntervalBound
    b.2.units_inv hg.2⟩
theorem IsAdaptedSupportPair.mul_mem_glSuppSubfunctor_left {σ : _root_.Equiv.Perm ℕ} {X Y :
    ColSupportBound NatIdx.{u} NatIdx.{u}} (hXY : IsAdaptedSupportPair k σ X Y) (b :
    upperTriangularSubgroup NatIdx.{u} R) {g : (ColFiniteMatrix NatIdx.{u} NatIdx.{u} R)ˣ} (hg : g ∈
    (glSuppSubfunctor k NatIdx.{u} X Y).obj R) : (b.1 * g : (ColFiniteMatrix NatIdx.{u} NatIdx.{u}
    R)ˣ) ∈ (glSuppSubfunctor k NatIdx.{u} X Y).obj R := by
  obtain ⟨⟨n, _, rfl⟩, ⟨m, hm, rfl⟩, _⟩ := hXY
  exact mul_mem_glSuppSubfunctor_initialIntervalBound_left n hm b hg
theorem IsAdaptedSupportPair.mul_mem_glSuppSubfunctor_right {σ : _root_.Equiv.Perm ℕ} {X Y :
    ColSupportBound NatIdx.{u} NatIdx.{u}} (hXY : IsAdaptedSupportPair k σ X Y) {g :
    (ColFiniteMatrix NatIdx.{u} NatIdx.{u} R)ˣ} (hg : g ∈ (glSuppSubfunctor k NatIdx.{u} X Y).obj R)
    (b : upperTriangularSubgroup NatIdx.{u} R) : (g * b.1 : (ColFiniteMatrix NatIdx.{u} NatIdx.{u}
    R)ˣ) ∈ (glSuppSubfunctor k NatIdx.{u} X Y).obj R := by
  obtain ⟨⟨n, hn, rfl⟩, ⟨m, _, rfl⟩, _⟩ := hXY
  exact mul_mem_glSuppSubfunctor_initialIntervalBound_right hn m hg b
theorem IsAdaptedSupportPair.bruhatClosureNat_le {σ : _root_.Equiv.Perm ℕ} {X Y : ColSupportBound
    NatIdx.{u} NatIdx.{u}} (hXY : IsAdaptedSupportPair k σ X Y) : bruhatClosureNat k σ ≤
    glSuppSubfunctor k NatIdx.{u} X Y := subfunctorClosure_minimal hXY.2.2
    (isClosedSubfunctor_glSuppSubfunctor k NatIdx.{u} X Y)
/-- Natural isomorphism `(U.preimage Z.ι).toFunctor ≅ U.toFunctor` when $U \subseteq Z$. -/
def subfunctorPreimageInclIso {F : KFunctor k} {U Z : Subfunctor F} (hUZ : U ≤ Z) : (U.preimage
    Z.ι).toFunctor ≅ U.toFunctor := NatIso.ofComponents (fun R ↦ Equiv.toIso ⟨fun z ↦ ⟨z.1.1, z.2⟩,
    fun u ↦ ⟨⟨u.1, hUZ R u.2⟩, u.2⟩, fun _ ↦ Subtype.ext (Subtype.ext rfl), fun _ ↦ Subtype.ext
    rfl⟩) (fun {_ _} _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ Subtype.ext rfl)
/-- Closure of $U \subseteq Z$ in closed $Z$ equals `(subfunctorClosure U).preimage Z.ι`. -/
theorem subfunctorClosure_preimage_ι {F : KFunctor k} {U Z : Subfunctor F} (hUZ : U ≤ Z) (hZ :
    IsClosedSubfunctor Z) : subfunctorClosure (U.preimage Z.ι) = (subfunctorClosure U).preimage Z.ι
    := by
  refine le_antisymm (subfunctorClosure_minimal (fun R _ hz ↦ le_subfunctorClosure U R hz)
    ((isClosedSubfunctor_subfunctorClosure U).preimage Z.ι)) fun R z hz ↦ ?_
  have hle : subfunctorClosure U ≤ (subfunctorClosure (U.preimage Z.ι)).image Z.ι :=
    subfunctorClosure_minimal (fun R x hx ↦ ⟨⟨x, hUZ R hx⟩, le_subfunctorClosure _ R hx, rfl⟩)
      (hZ.image_ι (isClosedSubfunctor_subfunctorClosure _))
  obtain ⟨z', hz', heq⟩ := hle R hz; exact Subtype.ext heq ▸ hz'
end AdaptedSupport
/-- Prefix maximum $n \mapsto \max \{ \sigma(0), \dots, \sigma(n) \}$ (`AG_Paper.tex`, l. 2447). -/
def permBoundFun (σ : _root_.Equiv.Perm ℕ) (n : ℕ) : ℕ := ((Finset.Iic n).image σ).sup id
theorem monotone_permBoundFun (σ : _root_.Equiv.Perm ℕ) : Monotone (permBoundFun σ) := fun _ _ hab ↦
    Finset.sup_mono (Finset.image_subset_image (Finset.Iic_subset_Iic.mpr hab))
theorem apply_le_permBoundFun (σ : _root_.Equiv.Perm ℕ) {i j : ℕ} (hij : i ≤ j) : σ i ≤ permBoundFun
    σ j := Finset.le_sup (f := id) (Finset.mem_image.mpr ⟨i, Finset.mem_Iic.mpr hij, rfl⟩)
theorem le_permBoundFun (σ : _root_.Equiv.Perm ℕ) (n : ℕ) : n ≤ permBoundFun σ n := by
  have hcard := Finset.card_le_card (s := (Finset.Iic n).image σ)
    (t := Finset.Iic (permBoundFun σ n)) fun _ hx ↦ Finset.mem_Iic.mpr (Finset.le_sup (f := id) hx)
  rw [Finset.card_image_of_injective _ σ.injective, Nat.card_Iic, Nat.card_Iic] at hcard; omega
section AffineClosureCorollaries
variable (k : Type u) [CommRing k]
theorem permMatrix_mem_glSuppSubfunctor_permBound (σ : _root_.Equiv.Perm ℕ) (R : CommAlgCat.{u} k) :
    ColFiniteMatrix.permMatrix (R := R) (permNatIdxEquiv.{u} σ) ∈ (glSuppSubfunctor k NatIdx.{u}
    (initialIntervalBound.{u} (permBoundFun σ)) (initialIntervalBound.{u} (permBoundFun σ⁻¹))).obj R
    := by
  classical refine ⟨fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
  · rw [ColFiniteMatrix.permMatrix_val_apply, ite_eq_right_iff]; rintro rfl
    exact absurd (mem_initialIntervalBound_iff.mpr <| by
      rw [natIdxOrderIso_permNatIdxEquiv_apply]; exact apply_le_permBoundFun σ le_rfl) hij
  · rw [ColFiniteMatrix.permMatrix_inv_apply, ← map_inv, ite_eq_right_iff]; rintro rfl
    exact absurd (mem_initialIntervalBound_iff.mpr <| by
      rw [natIdxOrderIso_permNatIdxEquiv_apply]; exact apply_le_permBoundFun σ⁻¹ le_rfl) hij
theorem bruhatCellNat_le_glSuppSubfunctor_permBound (σ : _root_.Equiv.Perm ℕ) : bruhatCellNat k σ ≤
    glSuppSubfunctor k NatIdx.{u} (initialIntervalBound.{u} (permBoundFun σ))
    (initialIntervalBound.{u} (permBoundFun σ⁻¹)) := fun R _ ⟨b, c, h⟩ ↦ h ▸
    mul_mem_glSuppSubfunctor_initialIntervalBound_right (monotone_permBoundFun σ) _
    (mul_mem_glSuppSubfunctor_initialIntervalBound_left _ (monotone_permBoundFun σ⁻¹) b
      (permMatrix_mem_glSuppSubfunctor_permBound k σ R)) c
/-- Explicit witness for `\label{lem: schubert cells contained in affine subfunctors}`. -/
theorem isAdaptedSupportPair_permBound (σ : _root_.Equiv.Perm ℕ) : IsAdaptedSupportPair k σ
    (initialIntervalBound.{u} (permBoundFun σ)) (initialIntervalBound.{u} (permBoundFun σ⁻¹)) :=
    ⟨⟨permBoundFun σ, monotone_permBoundFun σ, rfl⟩, ⟨permBoundFun σ⁻¹, monotone_permBoundFun σ⁻¹,
      rfl⟩, bruhatCellNat_le_glSuppSubfunctor_permBound k σ⟩
/-- **Lemma**: adapted pair. -/
theorem exists_isAdaptedSupportPair (σ : _root_.Equiv.Perm ℕ) : ∃ X Y : ColSupportBound NatIdx.{u}
    NatIdx.{u}, IsAdaptedSupportPair k σ X Y := ⟨_, _, isAdaptedSupportPair_permBound k σ⟩
/-- **Corollary (1) (l. 2462)**: $\overline{B\sigma B} \subseteq \mathrm{GL}_{X,Y}$. -/
theorem exists_bruhatClosureNat_le_glSuppSubfunctor (σ : _root_.Equiv.Perm ℕ) : ∃ X Y :
    ColSupportBound NatIdx.{u} NatIdx.{u}, bruhatClosureNat k σ ≤ glSuppSubfunctor k NatIdx.{u} X Y
    := ⟨_, _, (isAdaptedSupportPair_permBound k σ).bruhatClosureNat_le⟩
/-- **Corollary (2a) (`AG_Paper.tex`, l. 2464)**: $\overline{B \sigma B}$ is affine. -/
theorem isAffineRepresentable_bruhatClosureNat (σ : _root_.Equiv.Perm ℕ) : IsAffineRepresentable
    (bruhatClosureNat k σ).toFunctor := let ⟨X, Y, hle⟩ :=
    exists_bruhatClosureNat_le_glSuppSubfunctor k σ; (IsClosedSubfunctor.isAffineRepresentable
    (isAffineRepresentable_glSuppFunctor k NatIdx.{u} X Y)
    ((isClosedSubfunctor_subfunctorClosure _).preimage _)).of_iso (subfunctorPreimageInclIso hle)
/-- **Corollary (2b) (`AG_Paper.tex`, l. 2464)**: $\overline{B \sigma B}$ is an fppf-sheaf. -/
theorem isFppfSheaf_bruhatClosureNat (σ : _root_.Equiv.Perm ℕ) : IsFppfSheaf
    (bruhatClosureNat k σ).toFunctor := (isAffineRepresentable_bruhatClosureNat k σ).isFppfSheaf
theorem fppfBruhatCellNat_le_bruhatClosureNat (σ : _root_.Equiv.Perm ℕ) : fppfBruhatCellNat k σ ≤
    bruhatClosureNat k σ := fppfSheafifySubfunctor_le (isFppfSheaf_generalLinearGroupFunctor k
    NatIdx.{u}) (isFppfSheaf_bruhatClosureNat k σ) (le_subfunctorClosure _)
/-- **Corollary (3) (`AG_Paper.tex`, l. 2466)**: $\overline{B\sigma B}$ equals fppf-cell closure. -/
theorem bruhatClosureNat_eq_subfunctorClosure_fppf (σ : _root_.Equiv.Perm ℕ) : bruhatClosureNat k σ
    = subfunctorClosure (fppfBruhatCellNat k σ) := le_antisymm (subfunctorClosure_mono
    (bruhatDoubleCosetSubfunctor_le_fppfBruhatDoubleCosetSubfunctor k OmegaPlusOne.{u}
    (permNatIdxEquiv.{u} σ))) (subfunctorClosure_minimal (fppfBruhatCellNat_le_bruhatClosureNat k σ)
    (isClosedSubfunctor_subfunctorClosure _))
end AffineClosureCorollaries
end AlgebraicGeometry

/-! ### 2. Invertible Upper-Triangular Matrices and Flatness of $B$ -/
namespace ColFiniteMatrix
universe u
/-- Ring isomorphism $\mathrm{End}_I(R) \simeq_{+\ast} \mathrm{End}_J(R)$ along $e : I \simeq J$. -/
noncomputable def reindexRingEquiv {I J R : Type*} [Semiring R] (e : I ≃ J) : ColFiniteMatrix I I R
    ≃+* ColFiniteMatrix J J R where
  toFun x := ⟨fun i j ↦ x (e.symm i) (e.symm j), fun j ↦ ((x.finite_col_support (e.symm j)).image
    e).subset fun i hi ↦ ⟨e.symm i, hi, e.apply_symm_apply i⟩⟩
  invFun y := ⟨fun i j ↦ y (e i) (e j), fun j ↦ ((y.finite_col_support (e j)).image e.symm).subset
    fun i hi ↦ ⟨e i, hi, e.symm_apply_apply i⟩⟩
  left_inv _ := ext fun _ _ ↦ by simp
  right_inv _ := ext fun _ _ ↦ by simp
  map_add' _ _ := ext fun _ _ ↦ rfl
  map_mul' x y := ext fun i j ↦ by
    classical rw [mk_apply, mul_eq_mul, mul_eq_mul, mul_apply_col_support,
      mul_apply_eq_sum _ _ i j (s := ((y.col (e.symm j)).support).map e.toEmbedding) fun n hn ↦
        Finset.mem_map.mpr ⟨e.symm n, (mem_col_support_iff y (e.symm j) (e.symm n)).mpr hn,
          e.apply_symm_apply n⟩, Finset.sum_map]; exact Finset.sum_congr rfl fun _ _ ↦ by simp
@[simp, grind =] theorem reindexRingEquiv_apply {I J R : Type*} [Semiring R] (e : I ≃ J) (x :
    ColFiniteMatrix I I R) (i j : J) : reindexRingEquiv e x i j = x (e.symm i) (e.symm j) := rfl
private noncomputable def upperTriRightInvEntry {R : Type*} [CommRing R]
    (b : ColFiniteMatrix ℕ ℕ R) (invDiag : ℕ → R) (i n : ℕ) : R :=
  if n < i then 0 else if i = n then invDiag n
  else -invDiag i * ∑ k ∈ (Finset.Ioc i n).attach, b i k.1 * upperTriRightInvEntry b invDiag k.1 n
termination_by n + 1 - i
decreasing_by have := Finset.mem_Ioc.mp k.2; omega
/-- **Proposition (`\label{prop: invertible upper triangulars}`, l. 2486)** on `ℕ`. -/
theorem IsUpperTriangular.isUnit_iff_forall_isUnit_diag_nat {R : Type*} [CommRing R] {b :
    ColFiniteMatrix ℕ ℕ R} (hb : b.IsUpperTriangular) : IsUnit b ↔ ∀ i : ℕ, IsUnit (b i i) := by
  refine ⟨fun ⟨g, hg⟩ i ↦ hg ▸ (hg.symm ▸ hb).isUnit_diag i, fun hdiag ↦ ?_⟩
  choose u hu using hdiag; let invD : ℕ → R := fun i ↦ ↑(u i)⁻¹
  have hmul_inv (i : ℕ) : b i i * invD i = 1 := hu i ▸ (u i).mul_inv
  have hc_gt {i n : ℕ} (h : n < i) : upperTriRightInvEntry b invD i n = 0 := by
    rw [upperTriRightInvEntry]; simp [h]
  let c : ColFiniteMatrix ℕ ℕ R := ⟨upperTriRightInvEntry b invD, fun n ↦ (Finset.Iic
    n).finite_toSet.subset fun i hi ↦ Finset.mem_Iic.mpr (le_of_not_gt fun hni ↦ hi (hc_gt hni))⟩
  have hbc : b * c = 1 := ext fun i n ↦ by
    rw [mul_eq_mul, mul_apply_eq_sum b c i n (s := Finset.Iic n) fun k hk ↦
      Finset.mem_Iic.mpr (le_of_not_gt fun hnk ↦ hk (hc_gt hnk)), ← Finset.sum_subset
      (s₁ := Finset.Icc i n) (fun _ hk ↦ Finset.mem_Iic.mpr (Finset.mem_Icc.mp hk).2) fun k hkn hk ↦
        by rw [hb i k (lt_of_not_ge fun hik ↦ hk (Finset.mem_Icc.mpr ⟨hik, Finset.mem_Iic.mp hkn⟩)),
            zero_mul]]
    rcases lt_trichotomy i n with hin | rfl | hni
    · rw [show Finset.Icc i n = insert i (Finset.Ioc i n) by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]; omega,
        Finset.sum_insert (by simp), one_apply_ne hin.ne]
      change b i i * upperTriRightInvEntry b invD i n +
        ∑ k ∈ Finset.Ioc i n, b i k * upperTriRightInvEntry b invD k n = 0
      have hc_lt : upperTriRightInvEntry b invD i n =
          -invD i * ∑ k ∈ Finset.Ioc i n, b i k * upperTriRightInvEntry b invD k n := by
        rw [upperTriRightInvEntry]; simp only [not_lt_of_gt hin, ↓reduceIte, hin.ne]
        exact congrArg (-invD i * ·) (Finset.sum_attach (Finset.Ioc i n) fun k ↦ b i k *
          upperTriRightInvEntry b invD k n)
      rw [hc_lt, ← mul_assoc, mul_neg, hmul_inv i, neg_one_mul, neg_add_cancel]
    · simp only [Finset.Icc_self, Finset.sum_singleton, one_apply_same]; change b i i *
        upperTriRightInvEntry b invD i i = 1; rw [upperTriRightInvEntry]; simp [hmul_inv]
    · rw [Finset.Icc_eq_empty (not_le_of_gt hni), Finset.sum_empty, one_apply_ne hni.ne']
  have hcb : c * b = 1 := sub_eq_zero.mp <| ext fun i₀ j ↦ by
    classical let z : ColFiniteMatrix ℕ ℕ R := c * b - 1
    have hbz : b * z = 0 := by rw [mul_sub, ← mul_assoc, hbc, one_mul, mul_one, sub_self]
    by_contra hne; let S := (z.col j).support
    have hi₀ : i₀ ∈ S := (mem_col_support_iff z j i₀).mpr hne
    let m := S.max' ⟨i₀, hi₀⟩; have hmS : m ∈ S := Finset.max'_mem S ⟨i₀, hi₀⟩
    have h0 : (b * z) m j = 0 := hbz ▸ rfl
    rw [mul_eq_mul, mul_apply_col_support, Finset.sum_eq_single m
      (fun k hk hkm ↦ by rw [hb m k (lt_of_le_of_ne (Finset.le_max' S k hk) hkm), zero_mul])
      (fun hm ↦ (hm hmS).elim)] at h0
    exact (mem_col_support_iff z j m).mp hmS (by
      rw [← one_mul (z m j), ← (mul_comm _ _).trans (hmul_inv m), mul_assoc, h0, mul_zero])
  exact ⟨⟨b, c, hbc, hcb⟩, rfl⟩
/-- Order-isomorphic transport of `isUnit_iff_forall_isUnit_diag_nat` along `e : J ≃o ℕ`. -/
theorem IsUpperTriangular.isUnit_iff_forall_isUnit_diag_of_orderIso {J R : Type*} [LinearOrder J]
    [CommRing R] (e : J ≃o ℕ) {b : ColFiniteMatrix J J R} (hb : b.IsUpperTriangular) : IsUnit b ↔ ∀
    i : J, IsUnit (b i i) := by
  have hb' : (reindexRingEquiv e.toEquiv b).IsUpperTriangular := fun i j hji ↦
    hb (e.symm i) (e.symm j) (e.symm.strictMono hji)
  rw [show IsUnit b ↔ IsUnit (reindexRingEquiv e.toEquiv b) from
    ⟨fun h ↦ h.map (reindexRingEquiv e.toEquiv).toMonoidHom,
      fun h ↦ by simpa using h.map (reindexRingEquiv e.toEquiv).symm.toMonoidHom⟩,
    hb'.isUnit_iff_forall_isUnit_diag_nat]
  exact ⟨fun h i ↦ by simpa using h (e i), fun h n ↦ h (e.symm n)⟩
/-- **Proposition** on `NatIdx`. -/
theorem IsUpperTriangular.isUnit_iff_forall_isUnit_diag {R : Type*} [CommRing R] {b :
    ColFiniteMatrix AlgebraicGeometry.NatIdx.{u} AlgebraicGeometry.NatIdx.{u} R} (hb :
    b.IsUpperTriangular) : IsUnit b ↔ ∀ i : AlgebraicGeometry.NatIdx.{u}, IsUnit (b i i) :=
    hb.isUnit_iff_forall_isUnit_diag_of_orderIso AlgebraicGeometry.natIdxOrderIso.{u}
end ColFiniteMatrix

namespace AlgebraicGeometry
universe u
/-- Upper-triangular variable subtype $\{ (i, j) \mid i \le j \}$. -/
abbrev BorelNatVar : Type u := { p : NatIdx.{u} × NatIdx.{u} // p.1 ≤ p.2 }
/-- Multiplicative submonoid $T \subseteq k[x_{i, j} \mid i \le j]$ generated by $x_{i, i}$. -/
noncomputable def borelNatDiagSubmonoid (k : Type u) [CommRing k] : Submonoid (MvPolynomial
    BorelNatVar.{u} k) := Submonoid.closure (Set.range fun i : NatIdx.{u} ↦ .X (⟨(i, i), le_rfl⟩ :
    BorelNatVar.{u}))
/-- Coordinate $k$-algebra $T^{-1} k[x_{i, j} \mid i \le j]$ representing $B := B_{\mathbb{N}}$. -/
noncomputable abbrev borelNatCoordAlg (k : Type u) [CommRing k] : Type u := Localization
    (borelNatDiagSubmonoid.{u} k)
/-- **Corollary (`\label{cor: B represented by a flat algebra}`, l. 2509)**: flat $k$-module. -/
instance instModuleFlatBorelNatCoordAlg (k : Type u) [CommRing k] :
    Module.Flat k (borelNatCoordAlg.{u} k) :=
  have : Module.Flat (MvPolynomial BorelNatVar.{u} k) (borelNatCoordAlg.{u} k) :=
    IsLocalization.flat (borelNatCoordAlg.{u} k) (borelNatDiagSubmonoid.{u} k);
  Module.Flat.trans k (MvPolynomial BorelNatVar.{u} k) (borelNatCoordAlg.{u} k)
/-- **Corollary**, ring-homomorphism form. -/
theorem flat_algebraMap_borelNatCoordAlg (k : Type u) [CommRing k] : (algebraMap k
    (borelNatCoordAlg.{u} k)).Flat := (RingHom.flat_algebraMap_iff (R := k) (S :=
    borelNatCoordAlg.{u} k)).mpr inferInstance
section BorelRepresentability
variable (k : Type u) [CommRing k]
/-- `borelNatCoordAlg k` packaged as an object of `CommAlgCat.{u} k`. -/
noncomputable abbrev borelNatCoordAlgObj := CommAlgCat.of k (borelNatCoordAlg.{u} k)
/-- Upper-triangular column-finite matrix evaluated along `ψ : borelNatCoordAlgObj k ⟶ R`. -/
noncomputable def borelNatEvalMat {R : CommAlgCat.{u} k} (ψ : borelNatCoordAlgObj k ⟶ R) :
    ColFiniteMatrix NatIdx.{u} NatIdx.{u} R where
  toFun i j := @dite _ (i ≤ j) (Classical.propDecidable _) (fun h ↦ ψ.hom (algebraMap
    (MvPolynomial BorelNatVar.{u} k) (borelNatCoordAlg.{u} k) (.X ⟨(i, j), h⟩))) fun _ ↦ 0
  finite_col_support' j := (initialIntervalBound.{u} id j).finite_toSet.subset fun i hi ↦ by
    rw [Finset.mem_coe, mem_initialIntervalBound_iff]; by_contra! hji
    exact hi (by simp [not_le_of_gt (natIdxOrderIso.{u}.lt_iff_lt.mp hji)])
theorem borelNatEvalMat_isUpperTriangular {R : CommAlgCat.{u} k} (ψ : borelNatCoordAlgObj k ⟶ R) :
    (borelNatEvalMat k ψ).IsUpperTriangular := fun i j hji ↦ by
  change @dite _ (i ≤ j) (Classical.propDecidable _) _ _ = 0; simp [not_le_of_gt hji]
theorem borelNatEvalMat_isUnit {R : CommAlgCat.{u} k} (ψ : borelNatCoordAlgObj k ⟶ R) : IsUnit
    (borelNatEvalMat k ψ) :=
  (borelNatEvalMat_isUpperTriangular k ψ).isUnit_iff_forall_isUnit_diag.mpr fun i ↦ by
    change IsUnit (@dite _ (i ≤ i) (Classical.propDecidable _) _ _)
    simp only [le_refl, ↓reduceDIte]
    exact (IsLocalization.map_units (borelNatCoordAlg.{u} k)
      (⟨_, Submonoid.subset_closure ⟨i, rfl⟩⟩ : borelNatDiagSubmonoid.{u} k)).map ψ.hom
/-- Evaluation of an algebra morphism `borelNatCoordAlgObj k ⟶ R` as an element of $B(R)$. -/
noncomputable def borelNatEval {R : CommAlgCat.{u} k} (ψ : borelNatCoordAlgObj k ⟶ R) :
    upperTriangularSubgroup NatIdx.{u} R := ⟨(borelNatEvalMat_isUnit k ψ).unit, by
  change (borelNatEvalMat_isUnit k ψ).unit.val.IsUpperTriangular
  rw [IsUnit.unit_spec]; exact borelNatEvalMat_isUpperTriangular k ψ⟩
theorem borelNatLift_units {R : CommAlgCat.{u} k} (b : upperTriangularSubgroup NatIdx.{u} R) (y :
    borelNatDiagSubmonoid.{u} k) : IsUnit (MvPolynomial.aeval (R := k) (fun p : BorelNatVar.{u} ↦
    b.1.val p.1.1 p.1.2) y.1) := by
  let ev := MvPolynomial.aeval (R := k) (fun p : BorelNatVar.{u} ↦ b.1.val p.1.1 p.1.2)
  let U : Submonoid (MvPolynomial BorelNatVar.{u} k) :=
    { carrier := { f | IsUnit (ev f) }, one_mem' := by change IsUnit (ev 1); rw [map_one]; simp
      mul_mem' := fun {f g} hf hg ↦ by change IsUnit (ev (f * g)); rw [map_mul]; exact hf.mul hg }
  have hle : borelNatDiagSubmonoid.{u} k ≤ U := Submonoid.closure_le.mpr fun _ ⟨i, h⟩ ↦ by
    subst h; change IsUnit (ev _); rw [MvPolynomial.aeval_X]; exact b.2.isUnit_diag i
  exact hle y.2
/-- Universal algebra morphism `borelNatCoordAlgObj k ⟶ R` classifying $b \in B(R)$. -/
noncomputable def borelNatLift {R : CommAlgCat.{u} k} (b : upperTriangularSubgroup NatIdx.{u} R) :
    borelNatCoordAlgObj k ⟶ R :=
  let P := MvPolynomial BorelNatVar.{u} k
  let ev : P →ₐ[k] R := MvPolynomial.aeval fun p : BorelNatVar.{u} ↦ b.1.val p.1.1 p.1.2
  let _ : Algebra P R := ev.toRingHom.toAlgebra
  let _ : IsScalarTower k P R := .of_algHom ev
  CommAlgCat.ofHom <| (IsLocalization.liftAlgHom (M := borelNatDiagSubmonoid.{u} k)
    (S := borelNatCoordAlg.{u} k) (f := Algebra.ofId P R)
    (borelNatLift_units k b)).restrictScalars k
private theorem borelNatLift_algebraMap_X {R : CommAlgCat.{u} k} (b : upperTriangularSubgroup
    NatIdx.{u} R) (p : BorelNatVar.{u}) : (borelNatLift k b).hom (algebraMap (MvPolynomial
    BorelNatVar.{u} k) (borelNatCoordAlg.{u} k) (.X p)) = b.1.val p.1.1 p.1.2 := by
  let _ : Algebra (MvPolynomial BorelNatVar.{u} k) R :=
    (MvPolynomial.aeval (R := k) fun q : BorelNatVar.{u} ↦ b.1.val q.1.1 q.1.2).toRingHom.toAlgebra
  exact (IsLocalization.lift_eq (S := borelNatCoordAlg.{u} k) (borelNatLift_units k b)
    (.X p)).trans (MvPolynomial.aeval_X _ p)
/-- Natural isomorphism $h^{T^{-1} k[x_{i, j} \mid i \le j]} \cong B_{\mathbb{N}}$ (l. 2513). -/
noncomputable def coyonedaAlgIsoBorelNat : coyonedaAlg (CommAlgCat.of k (borelNatCoordAlg.{u} k)) ≅
    (borelNatGroupFunctor k).toKFunctor := NatIso.ofComponents (fun R ↦ Equiv.toIso
    { toFun := borelNatEval k, invFun := borelNatLift k
      left_inv := fun ψ ↦ by
        let P := MvPolynomial BorelNatVar.{u} k
        have halg : (borelNatLift k (borelNatEval k ψ)).hom.comp
            (IsScalarTower.toAlgHom k P (borelNatCoordAlg.{u} k)) =
            ψ.hom.comp (IsScalarTower.toAlgHom k P (borelNatCoordAlg.{u} k)) :=
          MvPolynomial.algHom_ext fun p ↦ by
            rw [AlgHom.comp_apply, AlgHom.comp_apply, IsScalarTower.toAlgHom_apply,
              borelNatLift_algebraMap_X]; change (borelNatEvalMat_isUnit k ψ).unit.val _ _ = _
            rw [IsUnit.unit_spec]
            change @dite _ (p.1.1 ≤ p.1.2) (Classical.propDecidable _) _ _ = _; simp [p.2]
        exact CommAlgCat.hom_ext <| AlgHom.ext <| RingHom.congr_fun <| IsLocalization.ringHom_ext
          (borelNatDiagSubmonoid.{u} k) <| RingHom.ext fun z ↦ AlgHom.congr_fun halg z
      right_inv := fun b ↦ Subtype.ext <| Units.ext <| ColFiniteMatrix.ext fun i j ↦ by
        change (borelNatEvalMat_isUnit k (borelNatLift k b)).unit.val i j = b.1.val i j
        rw [IsUnit.unit_spec]; change @dite _ (i ≤ j) (Classical.propDecidable _) _ _ = b.1.val i j
        split_ifs with hij
        exacts [borelNatLift_algebraMap_X k b ⟨(i, j), hij⟩, (b.2 i j (lt_of_not_ge hij)).symm] })
    (fun {_ _} φ ↦ ConcreteCategory.hom_ext _ _ fun ψ ↦ Subtype.ext <| Units.ext <|
      ColFiniteMatrix.ext fun i j ↦ by
        change (borelNatEvalMat_isUnit k (ψ ≫ φ)).unit.val i j =
          φ.hom ((borelNatEvalMat_isUnit k ψ).unit.val i j); rw [IsUnit.unit_spec, IsUnit.unit_spec]
        change @dite _ (i ≤ j) (Classical.propDecidable _) _ _ =
          φ.hom (@dite _ (i ≤ j) (Classical.propDecidable _) _ _)
        split_ifs with hij; exacts [rfl, (map_zero φ.hom).symm])
theorem isAffineRepresentable_borelNatGroupFunctor : (borelNatGroupFunctor k).IsAffineRepresentable
    := ⟨CommAlgCat.of k (borelNatCoordAlg.{u} k), ⟨coyonedaAlgIsoBorelNat k⟩⟩

/-! ### 3. Left and Right $B$-Stability of $\overline{B \sigma B}$ -/
private abbrev GLUnitNat (R : Type u) [CommRing R] := (ColFiniteMatrix NatIdx.{u} NatIdx.{u} R)ˣ
private noncomputable abbrev BorelSubNat := upperTriangularSubgroup NatIdx.{u}
private noncomputable abbrev cellSuppSubfunctor (σ : _root_.Equiv.Perm ℕ) := glSuppSubfunctor k
    NatIdx.{u} (initialIntervalBound.{u} (permBoundFun σ)) (initialIntervalBound.{u} (permBoundFun
    σ⁻¹))
private noncomputable def mapUnitsNat {A B : CommAlgCat.{u} k} (φ : A ⟶ B) : GLUnitNat A →*
    GLUnitNat B := Units.map (ColFiniteMatrix.mapRingHom NatIdx.{u} φ.hom.toRingHom)
private noncomputable def borelBaseHom : CommAlgCat.of k k ⟶ borelNatCoordAlgObj k :=
  CommAlgCat.ofHom (Algebra.ofId k (borelNatCoordAlgObj k))
private noncomputable def coyonedaAlgIsoProdBorelNat :
    coyonedaAlg (pushoutAlg (borelBaseHom k) (borelBaseHom k)) ≅
      prodKFunctor (borelNatGroupFunctor k).toKFunctor (borelNatGroupFunctor k).toKFunctor :=
  let ιT := borelBaseHom k; let eB := coyonedaAlgIsoBorelNat k
  let inlB := pushoutInl ιT ιT; let inrB := pushoutInr ιT ιT
  have hinit {A : CommAlgCat.{u} k} (α β : borelNatCoordAlgObj k ⟶ A) : ιT ≫ α = ιT ≫ β :=
    CommAlgCat.hom_ext (AlgHom.ext fun c ↦
      ((ιT ≫ α).hom.commutes c).trans ((ιT ≫ β).hom.commutes c).symm)
  NatIso.ofComponents (fun A ↦ Equiv.toIso
    { toFun := fun ψ ↦ (eB.hom.app A (inlB ≫ ψ), eB.hom.app A (inrB ≫ ψ))
      invFun := fun p ↦ pushoutDesc (eB.inv.app A p.1) (eB.inv.app A p.2) (hinit _ _)
      left_inv := fun _ ↦ pushout_hom_ext
        ((pushoutInl_desc _ _ (hinit _ _)).trans (types_congr_hom (eB.hom_inv_id_app A) _))
        ((pushoutInr_desc _ _ (hinit _ _)).trans (types_congr_hom (eB.hom_inv_id_app A) _))
      right_inv := fun p ↦ Prod.ext
        ((congrArg (eB.hom.app A) (pushoutInl_desc _ _ _)).trans
          (types_congr_hom (eB.inv_hom_id_app A) p.1))
        ((congrArg (eB.hom.app A) (pushoutInr_desc _ _ _)).trans
          (types_congr_hom (eB.inv_hom_id_app A) p.2)) })
    (fun {_ B} φ ↦ TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun ψ ↦ Prod.ext
      ((congrArg (eB.hom.app B) (Category.assoc inlB ψ φ).symm).trans
        (types_congr_hom (eB.hom.naturality φ) (inlB ≫ ψ)))
      ((congrArg (eB.hom.app B) (Category.assoc inrB ψ φ).symm).trans
        (types_congr_hom (eB.hom.naturality φ) (inrB ≫ ψ))))
private noncomputable def bruhatDoubleCosetToGLSupp (σ : _root_.Equiv.Perm ℕ) : prodKFunctor
    (borelNatGroupFunctor k).toKFunctor (borelNatGroupFunctor k).toKFunctor ⟶ (cellSuppSubfunctor k
      σ).toFunctor where
  app R := ↾fun (bc : BorelSubNat R × BorelSubNat R) ↦
    ⟨bc.1.1 * ColFiniteMatrix.permMatrix (permNatIdxEquiv.{u} σ) * bc.2.1,
      bruhatCellNat_le_glSuppSubfunctor_permBound k σ R ⟨bc.1, bc.2, rfl⟩⟩
  naturality {R _} φ := TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext
    fun (bc : BorelSubNat R × BorelSubNat R) ↦ Subtype.ext <| by
      change mapUnitsNat k φ bc.1.1 * ColFiniteMatrix.permMatrix (permNatIdxEquiv.{u} σ) *
        mapUnitsNat k φ bc.2.1 = mapUnitsNat k φ (bc.1.1 * _ * bc.2.1); rw [map_mul, map_mul]
      exact congrArg₂ (· * ·) (congrArg₂ (· * ·) rfl (ColFiniteMatrix.unitsMap_mapRingHom_permMatrix
        _ _).symm) rfl
private theorem range_bruhatDoubleCosetToGLSupp (σ : _root_.Equiv.Perm ℕ) : Subfunctor.range
    (bruhatDoubleCosetToGLSupp k σ) = (bruhatCellNat k σ).preimage (cellSuppSubfunctor k σ).ι :=
  Subfunctor.ext <| funext fun _R ↦ Set.ext fun _ ↦
    ⟨fun ⟨(bc : BorelSubNat _R × BorelSubNat _R), hbc⟩ ↦
      ⟨bc.1, bc.2, (congrArg Subtype.val hbc).symm⟩,
     fun ⟨b, c, hg⟩ ↦ ⟨(b, c), Subtype.ext hg.symm⟩⟩
private theorem closure_range_bruhatDoubleCosetToGLSupp (σ : _root_.Equiv.Perm ℕ) :
    subfunctorClosure (Subfunctor.range (bruhatDoubleCosetToGLSupp k σ)) = (bruhatClosureNat k
    σ).preimage (cellSuppSubfunctor k σ).ι := by
  rw [range_bruhatDoubleCosetToGLSupp, subfunctorClosure_preimage_ι
    (bruhatCellNat_le_glSuppSubfunctor_permBound k σ) (isClosedSubfunctor_glSuppSubfunctor k
      NatIdx.{u} _ _)]; rfl
/-- **Proposition (`AG_Paper.tex`, l. 2523)**, right $B$-stability of $\overline{B \sigma B}$. -/
theorem mul_mem_bruhatClosureNat_right {σ : _root_.Equiv.Perm ℕ} {R : CommAlgCat.{u} k} {z :
    (ColFiniteMatrix NatIdx.{u} NatIdx.{u} R)ˣ} (hz : z ∈ (bruhatClosureNat k σ).obj R) (b :
    upperTriangularSubgroup NatIdx.{u} R) : (z * b.1 : (ColFiniteMatrix NatIdx.{u} NatIdx.{u} R)ˣ) ∈
    (bruhatClosureNat k σ).obj R := by
  let G₀ := cellSuppSubfunctor k σ
  let actR : prodKFunctor G₀.toFunctor (borelNatGroupFunctor k).toKFunctor ⟶ G₀.toFunctor :=
    { app := fun A ↦ ↾fun (p : G₀.toFunctor.obj A × BorelSubNat A) ↦ ⟨(show GLUnitNat A from p.1.1)
        * p.2.1, (isAdaptedSupportPair_permBound k σ).mul_mem_glSuppSubfunctor_right p.1.2 p.2⟩
      naturality := fun {A _} φ ↦ TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun (p :
        G₀.toFunctor.obj A × BorelSubNat A) ↦ Subtype.ext <| (map_mul (mapUnitsNat k φ)
          (show GLUnitNat A from p.1.1) p.2.1).symm }
  have hres := subfunctorClosure_range_stable_of_prod_right (coyonedaAlgIsoGLSupp k NatIdx.{u} _ _)
    (coyonedaAlgIsoBorelNat k) (coyonedaAlgIsoProdBorelNat k) (bruhatDoubleCosetToGLSupp k σ) actR
    (fun _ {_} hx h ↦ by rw [range_bruhatDoubleCosetToGLSupp] at hx ⊢
                         exact mul_mem_bruhatDoubleCosetSubfunctor_right k OmegaPlusOne.{u} hx h) R
    (x := (⟨z, (isAdaptedSupportPair_permBound k σ).bruhatClosureNat_le R hz⟩ : G₀.toFunctor.obj R))
    (by rw [closure_range_bruhatDoubleCosetToGLSupp]; exact hz) b
  rwa [closure_range_bruhatDoubleCosetToGLSupp] at hres
/-- **Proposition (`AG_Paper.tex`, l. 2523)**, left $B$-stability of $\overline{B \sigma B}$. -/
theorem mul_mem_bruhatClosureNat_left {σ : _root_.Equiv.Perm ℕ} {R : CommAlgCat.{u} k} (b :
    upperTriangularSubgroup NatIdx.{u} R) {z : (ColFiniteMatrix NatIdx.{u} NatIdx.{u} R)ˣ} (hz : z ∈
    (bruhatClosureNat k σ).obj R) : (b.1 * z : (ColFiniteMatrix NatIdx.{u} NatIdx.{u} R)ˣ) ∈
    (bruhatClosureNat k σ).obj R := by
  let G₀ := cellSuppSubfunctor k σ
  let actL : prodKFunctor (borelNatGroupFunctor k).toKFunctor G₀.toFunctor ⟶ G₀.toFunctor :=
    { app := fun A ↦ ↾fun (p : BorelSubNat A × G₀.toFunctor.obj A) ↦ ⟨p.1.1 * (show GLUnitNat A from
        p.2.1), (isAdaptedSupportPair_permBound k σ).mul_mem_glSuppSubfunctor_left p.1 p.2.2⟩
      naturality := fun {A _} φ ↦ TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun (p :
        BorelSubNat A × G₀.toFunctor.obj A) ↦ Subtype.ext <| (map_mul (mapUnitsNat k φ) p.1.1
          (show GLUnitNat A from p.2.1)).symm }
  have hres := subfunctorClosure_range_stable_of_prod_left (coyonedaAlgIsoGLSupp k NatIdx.{u} _ _)
    (coyonedaAlgIsoBorelNat k) (coyonedaAlgIsoProdBorelNat k) (bruhatDoubleCosetToGLSupp k σ) actL
    (fun _ h {_} hx ↦ by rw [range_bruhatDoubleCosetToGLSupp] at hx ⊢
                         exact mul_mem_bruhatDoubleCosetSubfunctor_left k OmegaPlusOne.{u} h hx) R b
    (x := (⟨z, (isAdaptedSupportPair_permBound k σ).bruhatClosureNat_le R hz⟩ : G₀.toFunctor.obj R))
    (by rw [closure_range_bruhatDoubleCosetToGLSupp]; exact hz)
  rwa [closure_range_bruhatDoubleCosetToGLSupp] at hres
theorem isRightStabInvariant_bruhatClosureNat (σ : _root_.Equiv.Perm ℕ) : (glFlagAction k
    OmegaPlusOne.{u}).IsRightStabInvariant (standardFlagBasePoint k OmegaPlusOne.{u})
    (bruhatClosureNat k σ) := fun R {_} h hz ↦ mul_mem_bruhatClosureNat_right k hz ⟨h.1,
    stabilizerSubgroup_standardFlagBasePoint k OmegaPlusOne.{u} R ▸ h.2⟩
theorem isInvariant_upperTriangularRightAction_bruhatClosureNat (σ : _root_.Equiv.Perm ℕ) :
    (upperTriangularRightAction k NatIdx.{u}).IsInvariant (bruhatClosureNat k σ) := fun _ (b :
    upperTriangularSubgroup NatIdx.{u} _) {_} hz ↦ mul_mem_bruhatClosureNat_right k hz b⁻¹
end BorelRepresentability
end AlgebraicGeometry

/-! ### 4. Elementary Matrices and Bruhat Containment of Schubert Cell Closures -/
namespace ColFiniteMatrix
section ElementaryMatrices
variable {I R : Type*}
/-- Single-entry column-finite matrix $r E_{a, b}$ with $r$ at $(a, b)$ and $0$ elsewhere. -/
noncomputable def singleEntry [Zero R] (a b : I) (r : R) : ColFiniteMatrix I I R where
  toFun i j := @ite _ (i = a ∧ j = b) (Classical.propDecidable _) r 0
  finite_col_support' _ := (Set.finite_singleton a).subset fun i hi ↦ by
    classical rw [Set.mem_singleton_iff]; by_contra hia; exact hi (by simp [hia])
@[simp, grind =] theorem singleEntry_apply [Zero R] [DecidableEq I] (a b : I) (r : R) (i j : I) :
    singleEntry a b r i j = if i = a ∧ j = b then r else 0 := by
  change @ite _ (i = a ∧ j = b) (Classical.propDecidable _) r 0 = _; split_ifs <;> rfl
@[simp] theorem singleEntry_mul_apply [NonUnitalNonAssocSemiring R] [DecidableEq I] (a b : I) (r :
  R) (x : ColFiniteMatrix I I R) (i j : I) : (singleEntry a b r * x) i j = if i = a then r * x b j
    else 0 := by
  rw [mul_eq_mul, mul_apply, finsum_eq_single _ b fun k hkb ↦ by simp [singleEntry_apply, hkb]]
  by_cases hia : i = a <;> simp [singleEntry_apply, hia]
@[simp] theorem mul_singleEntry_apply [NonUnitalNonAssocSemiring R] [DecidableEq I] (x :
  ColFiniteMatrix I I R) (a b : I) (r : R) (i j : I) : (x * singleEntry a b r) i j = if j = b then
    x i a * r else 0 := by
  rw [mul_eq_mul, mul_apply, finsum_eq_single _ a fun k hka ↦ by simp [singleEntry_apply, hka]]
  by_cases hjb : j = b <;> simp [singleEntry_apply, hjb]
/-- Elementary transvection matrix $L_{a, b}(r) = 1 + r E_{a, b}$ (`AG_Paper.tex`, l. 2559). -/
noncomputable def transvectionVal [Semiring R] (a b : I) (r : R) : ColFiniteMatrix I I R := 1 +
    singleEntry a b r
@[simp] theorem transvectionVal_mul_apply [Semiring R] [DecidableEq I] (a b : I) (r : R) (x :
  ColFiniteMatrix I I R) (i j : I) : (transvectionVal a b r * x) i j = x i j + if i = a then r * x
    b j else 0 := by
  rw [transvectionVal, add_mul, one_mul, add_apply, singleEntry_mul_apply]
@[simp] theorem mul_transvectionVal_apply [Semiring R] [DecidableEq I] (x : ColFiniteMatrix I I R)
    (a b : I) (r : R) (i j : I) : (x * transvectionVal a b r) i j = x i j + if j = b then x i a * r
    else 0 := by
  rw [transvectionVal, mul_add, mul_one, add_apply, mul_singleEntry_apply]
theorem transvectionVal_mul_neg [Ring R] {a b : I} (hab : a ≠ b) (r : R) : transvectionVal a b r *
    transvectionVal a b (-r) = 1 := by
  have := Classical.decEq I; ext i j; rw [transvectionVal_mul_apply, transvectionVal]
  rcases eq_or_ne i a with rfl | hia
  · rcases eq_or_ne j b with rfl | hjb
    · simp [add_apply, one_apply, singleEntry_apply, hab, hab.symm]
    · simp [add_apply, one_apply, singleEntry_apply, hjb, hjb.symm]
  · simp [add_apply, singleEntry_apply, hia]
/-- Elementary transvection unit $L_{a, b}(r) \in \mathrm{GL}_I(R)$ for $a \neq b$. -/
noncomputable def transvectionUnit [Ring R] (a b : I) (hab : a ≠ b) (r : R) : (ColFiniteMatrix I I
    R)ˣ := ⟨transvectionVal a b r, transvectionVal a b (-r), transvectionVal_mul_neg hab r,
    by simpa only [neg_neg] using transvectionVal_mul_neg hab (-r)⟩
@[simp] theorem transvectionUnit_val [Ring R] (a b : I) (hab : a ≠ b) (r : R) : (transvectionUnit a
  b hab r).val = transvectionVal a b r := rfl
@[simp] theorem transvectionUnit_zero [Ring R] (a b : I) (hab : a ≠ b) : transvectionUnit a b hab (0
    : R) = 1 := by
  have := Classical.decEq I
  exact Units.ext (ext fun _ _ ↦ by simp [transvectionVal, add_apply, singleEntry_apply])
@[simp] theorem unitsMap_mapRingHom_transvectionUnit {S : Type*} [Ring R] [Ring S] (φ : R →+* S) (a
    b : I) (hab : a ≠ b) (r : R) : Units.map (mapRingHom I φ : ColFiniteMatrix I I R →*
    ColFiniteMatrix I I S) (transvectionUnit a b hab r) = transvectionUnit a b hab (φ r) := by
  have := Classical.decEq I; refine Units.ext (ext fun i j ↦ ?_)
  change φ ((1 + singleEntry a b r : ColFiniteMatrix I I R) i j) =
    (1 + singleEntry a b (φ r) : ColFiniteMatrix I I S) i j
  rw [add_apply, add_apply, map_add]; congr 1
  · rcases eq_or_ne i j with rfl | hij <;> simp [one_apply, *]
  · by_cases h : i = a ∧ j = b <;> simp [singleEntry_apply, h]
theorem transvectionUnit_mem_upperTriangularSubgroup [LinearOrder I] [WellFoundedLT I] [CommRing R]
    {a b : I} (hab : a < b) (r : R) :
    transvectionUnit a b hab.ne r ∈ upperTriangularSubgroup I R := by
  have := Classical.decEq I; rw [mem_upperTriangularSubgroup_iff]
  refine IsUpperTriangular.one.add fun i j hji ↦ ?_
  rw [singleEntry_apply, ite_eq_right_iff]; rintro ⟨rfl, rfl⟩; exact (not_lt_of_gt hab hji).elim
/-- Elementary diagonal matrix $D_a(r) = 1 + (r - 1) E_{a, a}$ (`AG_Paper.tex`, l. 2573). -/
noncomputable def diagElemVal [Ring R] (a : I) (r : R) : ColFiniteMatrix I I R := 1 + singleEntry a
    a (r - 1)
@[simp] theorem diagElemVal_mul_apply [Ring R] [DecidableEq I] (a : I) (r : R) (x : ColFiniteMatrix
    I I R) (i j : I) : (diagElemVal a r * x) i j = if i = a then r * x a j else x i j := by
  rw [diagElemVal, add_mul, one_mul, add_apply, singleEntry_mul_apply]
  rcases eq_or_ne i a with rfl | hia <;> simp [sub_mul, *]
theorem diagElemVal_mul_inv [CommRing R] (a : I) (u : Rˣ) : diagElemVal a u.val * diagElemVal a (u⁻¹
    : Rˣ).val = 1 := by
  have := Classical.decEq I; ext i j; rw [diagElemVal_mul_apply, diagElemVal]
  rcases eq_or_ne i a with rfl | hia
  · rcases eq_or_ne i j with rfl | hij
    · simp [add_apply, one_apply, singleEntry_apply, add_sub_cancel, u.mul_inv]
    · simp [add_apply, one_apply, singleEntry_apply, hij, hij.symm]
  · simp [add_apply, singleEntry_apply, hia]
/-- Elementary diagonal unit $D_a(u) \in \mathrm{GL}_I(R)$ for $u \in R^\times$. -/
noncomputable def diagElemUnit [CommRing R] (a : I) (u : Rˣ) : (ColFiniteMatrix I I R)ˣ :=
    ⟨diagElemVal a u.val, diagElemVal a (u⁻¹ : Rˣ).val, diagElemVal_mul_inv a u,
    by simpa using diagElemVal_mul_inv a u⁻¹⟩
@[simp] theorem diagElemUnit_val [CommRing R] (a : I) (u : Rˣ) : (diagElemUnit a u).val =
    diagElemVal a u.val := rfl
theorem diagElemUnit_mem_upperTriangularSubgroup [LinearOrder I] [WellFoundedLT I] [CommRing R] (a :
    I) (u : Rˣ) : diagElemUnit a u ∈ upperTriangularSubgroup I R := by
  have := Classical.decEq I; rw [mem_upperTriangularSubgroup_iff]
  refine IsUpperTriangular.one.add fun i j hji ↦ ?_
  rw [singleEntry_apply, ite_eq_right_iff]; rintro ⟨rfl, rfl⟩; exact hji.false.elim
/-- **Four-step elementary Bruhat reduction (`AG_Paper.tex`, l. 2573)**. -/
theorem permMatrix_mul_transvectionUnit_eq_doubleCoset [LinearOrder I] [DecidableEq I]
    [WellFoundedLT I] [CommRing R] {τ : Equiv.Perm I} {p q : I} (hpq : p < q) (hστ : (τ * Equiv.swap
    p q) p < (τ * Equiv.swap p q) q) (u : Rˣ) : ∃ b c : upperTriangularSubgroup I R, permMatrix (τ *
    Equiv.swap p q) * transvectionUnit q p hpq.ne' u.val = b.1 * permMatrix τ * c.1 := by
  let σ : Equiv.Perm I := τ * Equiv.swap p q; let a : I := σ p; let b₀ : I := σ q
  have hab : a < b₀ := hστ; let L₁ := transvectionUnit a b₀ hab.ne u.val
  let D₁ := diagElemUnit a (-u); let D₂ := diagElemUnit b₀ u⁻¹
  let R₁ := transvectionUnit p q hpq.ne (-(u⁻¹ : Rˣ).val); have hτp : τ p = b₀ := by simp [b₀, σ]
  have hτq : τ q = a := by simp [a, σ]
  have hprod : (L₁ * (D₁ * D₂)) * ((permMatrix σ * transvectionUnit q p hpq.ne' u.val) * R₁) =
      permMatrix τ := Units.ext <| ext fun i j ↦ by
    change ((L₁.val * (D₁.val * D₂.val)) * ((permMatrixVal R σ * transvectionVal q p u.val) *
      R₁.val)) i j = permMatrixVal R τ i j
    rw [mul_assoc L₁.val, mul_assoc D₁.val]
    dsimp only [L₁, D₁, D₂, R₁, transvectionUnit_val, diagElemUnit_val]
    simp only [transvectionVal_mul_apply, mul_transvectionVal_apply, diagElemVal_mul_apply,
      permMatrixVal_apply, hab.ne, hab.ne', ↓reduceIte, Units.val_neg]
    have hσp : σ p = a := rfl; have hσq : σ q = b₀ := rfl; rcases eq_or_ne j p with rfl | hjp
    · rcases eq_or_ne i a with rfl | hia; · simp [hpq.ne, hσp, hσq, hτp, hab.ne, hab.ne']
      rcases eq_or_ne i b₀ with rfl | hib; · simp [hpq.ne, hσp, hσq, hτp, hab.ne', u.inv_mul]
      simp [hpq.ne, hia, hib, hσp, hσq, hτp]
    rcases eq_or_ne j q with rfl | hjq
    · rcases eq_or_ne i a with rfl | hia
      · simp [hjp, hσp, hσq, hτq, hab.ne, hab.ne', neg_mul, mul_neg, u.mul_inv]
      rcases eq_or_ne i b₀ with rfl | hib; · simp [hjp, hσp, hσq, hτq, hab.ne', mul_neg, u.mul_inv]
      simp [hia, hib, hjp, hσp, hσq, hτq]
    have hσj : σ j = τ j := by simp [σ, Equiv.swap_apply_of_ne_of_ne hjp hjq]
    have ha : a ≠ τ j := fun h ↦ hjq (τ.injective (hτq.trans h)).symm
    have hb : b₀ ≠ τ j := fun h ↦ hjp (τ.injective (hτp.trans h)).symm
    rcases eq_or_ne i a with rfl | hia; · simp [hjp, hjq, hσj, ha, hb]
    rcases eq_or_ne i b₀ with rfl | hib; · simp [hia, hjp, hjq, hσj, hb]
    simp [hia, hib, hjp, hjq, hσj]
  refine ⟨⟨(L₁ * (D₁ * D₂))⁻¹, Subgroup.inv_mem _ (Subgroup.mul_mem _
    (transvectionUnit_mem_upperTriangularSubgroup hab u.val) (Subgroup.mul_mem _
    (diagElemUnit_mem_upperTriangularSubgroup a (-u)) (diagElemUnit_mem_upperTriangularSubgroup b₀
    u⁻¹)))⟩, ⟨R₁⁻¹, Subgroup.inv_mem _ (transvectionUnit_mem_upperTriangularSubgroup hpq _)⟩, ?_⟩
  calc permMatrix σ * transvectionUnit q p hpq.ne' u.val
    _ = (L₁ * (D₁ * D₂))⁻¹ * ((L₁ * (D₁ * D₂)) *
          ((permMatrix σ * transvectionUnit q p hpq.ne' u.val) * R₁)) * R₁⁻¹ := by group
    _ = (L₁ * (D₁ * D₂))⁻¹ * permMatrix τ * R₁⁻¹ := by rw [hprod]
end ElementaryMatrices
end ColFiniteMatrix

namespace AlgebraicGeometry
universe u
section BruhatContainment
variable {k : Type u} [CommRing k]
theorem permMatrix_mem_subfunctor_forall_iff (Z : Subfunctor (glNatFunctor k)) (τ :
    _root_.Equiv.Perm ℕ) : (∀ R : CommAlgCat.{u} k, ColFiniteMatrix.permMatrix (permNatIdxEquiv.{u}
    τ) ∈ Z.obj R) ↔ ColFiniteMatrix.permMatrix (permNatIdxEquiv.{u} τ) ∈ Z.obj (CommAlgCat.of k k)
    := ⟨fun h ↦ h _, fun h R ↦ by
    let ιR : CommAlgCat.of k k ⟶ R := CommAlgCat.ofHom (Algebra.ofId k R)
    let x₀ : (glNatFunctor k).obj (CommAlgCat.of k k) :=
      ColFiniteMatrix.permMatrix (permNatIdxEquiv.{u} τ)
    have hmap : (glNatFunctor k).map ιR x₀ ∈ Z.obj R := Z.map ιR h
    have heq : (glNatFunctor k).map ιR x₀ = (show (glNatFunctor k).obj R from
        ColFiniteMatrix.permMatrix (permNatIdxEquiv.{u} τ)) := by
      change mapUnitsNat k ιR x₀ = _; dsimp [mapUnitsNat, x₀]
      rw [ColFiniteMatrix.unitsMap_mapRingHom_permMatrix]
    rwa [heq] at hmap⟩
private theorem permMatrix_mem_of_bruhatLT_mul_swap [IsDomain k] {Z : Subfunctor (glNatFunctor k)}
    (hZ : IsClosedSubfunctor Z) (hB : ∀ (R : CommAlgCat.{u} k) {z : GLUnitNat R}, z ∈ Z.obj R → ∀ b
    : BorelSubNat R, b.1 * z ∈ Z.obj R ∧ z * b.1 ∈ Z.obj R) {τ : _root_.Equiv.Perm ℕ} (hτ : ∀ R :
    CommAlgCat.{u} k, ColFiniteMatrix.permMatrix (permNatIdxEquiv.{u} τ) ∈ Z.obj R) {p q : ℕ} (hpq :
    p < q) (hlt : Equiv.Perm.BruhatLT (τ * Equiv.swap p q) τ) : ∀ R : CommAlgCat.{u} k,
    ColFiniteMatrix.permMatrix (permNatIdxEquiv.{u} (τ * Equiv.swap p q)) ∈ Z.obj R := by
  let σ := τ * Equiv.swap p q
  have hτqp : τ q < τ p := (Equiv.Perm.bruhatLT_mul_swap_iff hpq).mp hlt
  let p' := natIdxOrderIso.{u}.symm p; let q' := natIdxOrderIso.{u}.symm q
  have hpq' : p' < q' := natIdxOrderIso.{u}.symm.strictMono hpq
  have hswap_eq : permNatIdxEquiv.{u} (Equiv.swap p q) = Equiv.swap p' q' := Equiv.ext fun i ↦
    natIdxOrderIso.{u}.injective <| by
      rw [natIdxOrderIso_permNatIdxEquiv_apply]
      rcases eq_or_ne i p' with rfl | hip; · simp [p', q']
      rcases eq_or_ne i q' with rfl | hiq; · simp [p', q']
      rw [Equiv.swap_apply_of_ne_of_ne (fun h ↦ hip (natIdxOrderIso.{u}.symm_apply_eq.mpr
        h.symm).symm) (fun h ↦ hiq (natIdxOrderIso.{u}.symm_apply_eq.mpr h.symm).symm),
        Equiv.swap_apply_of_ne_of_ne hip hiq]
  have hσ_eq : permNatIdxEquiv.{u} σ = permNatIdxEquiv.{u} τ * Equiv.swap p' q' := by
    rw [← hswap_eq, ← map_mul]
  have hστ' : (permNatIdxEquiv.{u} τ * Equiv.swap p' q') p' <
      (permNatIdxEquiv.{u} τ * Equiv.swap p' q') q' := by
    rw [← hσ_eq, ← natIdxOrderIso.{u}.lt_iff_lt, natIdxOrderIso_permNatIdxEquiv_apply,
      natIdxOrderIso_permNatIdxEquiv_apply]; simpa [p', q', σ] using hτqp
  let P1 : CommAlgCat.{u} k := CommAlgCat.of k (Polynomial k)
  have : Nontrivial P1 := inferInstanceAs (Nontrivial (Polynomial k))
  have : NoZeroDivisors P1 := inferInstanceAs (NoZeroDivisors (Polynomial k))
  have : IsDomain P1 := NoZeroDivisors.to_isDomain P1; let xP : P1 := (Polynomial.X : Polynomial k)
  let g : (glNatFunctor k).obj P1 := ColFiniteMatrix.permMatrix (permNatIdxEquiv.{u} σ) *
    ColFiniteMatrix.transvectionUnit q' p' hpq'.ne' xP
  let η : coyonedaAlg P1 ⟶ glNatFunctor k := (coyonedaAlgEquiv P1 (glNatFunctor k)).symm g
  have hη_eq (A : CommAlgCat.{u} k) (φ : P1 ⟶ A) : η.app A φ = (show (glNatFunctor k).obj A from
      ColFiniteMatrix.permMatrix (permNatIdxEquiv.{u} σ) *
        ColFiniteMatrix.transvectionUnit q' p' hpq'.ne' (φ.hom xP)) := by
    change mapUnitsNat k φ (ColFiniteMatrix.permMatrix (permNatIdxEquiv.{u} σ) *
      ColFiniteMatrix.transvectionUnit q' p' hpq'.ne' xP) = _; rw [map_mul]; dsimp [mapUnitsNat]
    rw [ColFiniteMatrix.unitsMap_mapRingHom_permMatrix,
      ColFiniteMatrix.unitsMap_mapRingHom_transvectionUnit]; rfl
  have htop : Z.preimage η = ⊤ :=
    hZ.preimage_eq_top_of_basicOpenSubfunctor_le P1 Polynomial.X_ne_zero fun A φ hφ ↦ by
      have hu : IsUnit (φ.hom xP) := (mem_basicOpenSubfunctor_span_singleton_iff xP φ).mp hφ
      obtain ⟨b, c, hbc⟩ :=
        ColFiniteMatrix.permMatrix_mul_transvectionUnit_eq_doubleCoset hpq' hστ' hu.unit
      change η.app A φ ∈ Z.obj A; rw [hη_eq A φ]
      have hmul : ColFiniteMatrix.permMatrix (permNatIdxEquiv.{u} σ) *
          ColFiniteMatrix.transvectionUnit q' p' hpq'.ne' (φ.hom xP) =
          b.1 * ColFiniteMatrix.permMatrix (permNatIdxEquiv.{u} τ) * c.1 := by
        rw [hσ_eq, ← hu.unit_spec]; exact hbc
      change (ColFiniteMatrix.permMatrix (permNatIdxEquiv.{u} σ) *
        ColFiniteMatrix.transvectionUnit q' p' hpq'.ne' (φ.hom xP) : GLUnitNat A) ∈ Z.obj A
      rw [hmul]; exact (hB A (hB A (hτ A) b).1 c).2
  intro R; let ψ : P1 ⟶ R := CommAlgCat.ofHom (Polynomial.aeval (0 : R))
  have hmem : η.app R ψ ∈ Z.obj R := by change ψ ∈ (Z.preimage η).obj R; rw [htop]; trivial
  have h0 : ColFiniteMatrix.permMatrix (permNatIdxEquiv.{u} σ) * ColFiniteMatrix.transvectionUnit
      q' p' hpq'.ne' (ψ.hom xP) = (ColFiniteMatrix.permMatrix (permNatIdxEquiv.{u} σ) : GLUnitNat R)
      := by rw [show ψ.hom xP = 0 from Polynomial.aeval_X (R := k) (0 : R),
              ColFiniteMatrix.transvectionUnit_zero, mul_one]
  rw [hη_eq R ψ] at hmem; exact h0 ▸ hmem
private theorem aeval_eq_of_eq_on_support {V R : Type*} [CommSemiring R] [Algebra k R] (ev₁ ev₂ : V
    → R) (f : MvPolynomial V k) (h : ∀ d ∈ f.support, ∀ v ∈ d.support, ev₁ v = ev₂ v) :
    MvPolynomial.aeval (R := k) ev₁ f = MvPolynomial.aeval (R := k) ev₂ f := by
  rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq, MvPolynomial.eval₂_eq]
  exact Finset.sum_congr rfl fun d hd ↦
    congrArg _ (Finset.prod_congr rfl fun v hv ↦ by rw [h d hd v hv])
/-- **Proposition (`AG_Paper.tex`, l. 2554)**: Bruhat downward closure for $Z$. -/
theorem permMatrix_mem_of_bruhatLT [IsDomain k] {σ τ : _root_.Equiv.Perm ℕ} (hστ :
    Equiv.Perm.BruhatLT σ τ) {Z : Subfunctor (glNatFunctor k)} (hZ : IsClosedSubfunctor Z) (hB : ∀
    (R : CommAlgCat.{u} k) {z : (ColFiniteMatrix NatIdx.{u} NatIdx.{u} R)ˣ}, z ∈ Z.obj R → ∀ b :
    upperTriangularSubgroup NatIdx.{u} R, b.1 * z ∈ Z.obj R ∧ z * b.1 ∈ Z.obj R) (hτ :
    ColFiniteMatrix.permMatrix (permNatIdxEquiv.{u} τ) ∈ Z.obj (CommAlgCat.of k k)) (hsupp : ∃ X Y :
    ColSupportBound NatIdx.{u} NatIdx.{u}, Z ≤ glSuppSubfunctor k NatIdx.{u} X Y) : ∀ R :
    CommAlgCat.{u} k, ColFiniteMatrix.permMatrix (permNatIdxEquiv.{u} σ) ∈ Z.obj R := by
  have hτ_all := (permMatrix_mem_subfunctor_forall_iff Z τ).mpr hτ
  rcases Equiv.Perm.exists_mulSwapFin_or_mulSwapSeq_of_bruhatLT hστ with
    ⟨n, p, q, hpq, hdesc, hlast⟩ | ⟨p, q, hpq, hdesc, _, htend⟩
  · exact hlast ▸ Fin.induction (motive := fun j ↦ ∀ R : CommAlgCat.{u} k,
      ColFiniteMatrix.permMatrix (permNatIdxEquiv.{u} (Equiv.Perm.mulSwapFin τ p q j)) ∈ Z.obj R)
      hτ_all (fun i ih ↦ by
        have hstep := hdesc i; rw [Equiv.Perm.mulSwapFin_succ] at hstep ⊢
        exact permMatrix_mem_of_bruhatLT_mul_swap hZ hB ih (hpq i) hstep) (Fin.last n)
  · classical
    have hun : ∀ n : ℕ, ∀ R : CommAlgCat.{u} k, ColFiniteMatrix.permMatrix (permNatIdxEquiv.{u}
        (Equiv.Perm.mulSwapSeq τ p q n)) ∈ Z.obj R := Nat.rec hτ_all fun i ih ↦ by
      have hstep := hdesc i; rw [Equiv.Perm.mulSwapSeq_succ] at hstep ⊢
      exact permMatrix_mem_of_bruhatLT_mul_swap hZ hB ih (hpq i) hstep
    obtain ⟨X, Y, hZ_XY⟩ := hsupp; let σ' := permNatIdxEquiv.{u} σ
    let X' : ColSupportBound NatIdx.{u} NatIdx.{u} := fun j ↦ X j ∪ {σ' j}
    let Y' : ColSupportBound NatIdx.{u} NatIdx.{u} := fun j ↦ Y j ∪ {σ'⁻¹ j}
    have hZ_X'Y' : Z ≤ glSuppSubfunctor k NatIdx.{u} X' Y' := fun R g hg ↦
      ⟨fun i j hij ↦ (hZ_XY R hg).1 i j fun h ↦ hij (Finset.mem_union_left _ h), fun i j hij ↦
        (hZ_XY R hg).2 i j fun h ↦ hij (Finset.mem_union_left _ h)⟩
    let K₀ : CommAlgCat.{u} k := CommAlgCat.of k k
    have hσ₀ := permMatrix_mem_glSuppSubfunctor k NatIdx.{u} K₀ σ'
    let gσ : (glSuppFunctor k NatIdx.{u} X' Y').obj K₀ := ⟨ColFiniteMatrix.permMatrix σ',
      ⟨fun i j hij ↦ hσ₀.1 i j fun h ↦ hij (Finset.mem_union_right _ h), fun i j hij ↦ hσ₀.2 i j
        fun h ↦ hij (Finset.mem_union_right _ h)⟩⟩
    let A := pairedGLSuppCoordAlg k NatIdx.{u} X' Y'
    let e := coyonedaAlgIsoGLSupp k NatIdx.{u} X' Y'
    let η : coyonedaAlg A ⟶ glNatFunctor k := e.hom ≫ (glSuppSubfunctor k NatIdx.{u} X' Y').ι
    obtain ⟨𝔟, h𝔟⟩ := hZ A η; let φ : A ⟶ K₀ := e.inv.app K₀ gσ
    have he_inv_hom (g : (glSuppFunctor k NatIdx.{u} X' Y').obj K₀) : e.hom.app K₀ (e.inv.app K₀ g)
        = g := types_congr_hom (e.inv_hom_id_app K₀) g
    have hφ_mem : φ ∈ (zeroLocusSubfunctor A 𝔟).obj K₀ := fun a ha ↦ by
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a; let colIdx : PairedGLSuppVar X' Y' → ℕ :=
        Sum.elim (fun v ↦ natIdxOrderIso.{u} v.1.2) (fun v ↦ natIdxOrderIso.{u} v.1.2)
      let m : ℕ := (f.support.biUnion Finsupp.support).sup colIdx; obtain ⟨N, hN⟩ :=
        Equiv.Perm.eventually_apply_and_inv_apply_eq_of_tendsto_pointwiseTopology htend m
      let τN := Equiv.Perm.mulSwapSeq τ p q N; let gN : (glSuppFunctor k NatIdx.{u} X' Y').obj K₀ :=
        ⟨ColFiniteMatrix.permMatrix (permNatIdxEquiv.{u} τN), hZ_X'Y' K₀ (hun N K₀)⟩
      have hψN_Z : e.inv.app K₀ gN ∈ (Z.preimage η).obj K₀ := by
        change (e.hom.app K₀ (e.inv.app K₀ gN)).1 ∈ Z.obj K₀; rw [he_inv_hom gN]; exact hun N K₀
      rw [h𝔟] at hψN_Z; have hψN_zero : (e.inv.app K₀ gN).hom (Ideal.Quotient.mk
        (pairedGLSuppIdeal k X' Y') f) = 0 := hψN_Z ha
      rw [RingHom.mem_ker]; change φ.hom (Ideal.Quotient.mk (pairedGLSuppIdeal k X' Y') f) = 0
      rw [coyonedaAlgIsoGLSupp_inv_mk_apply] at hψN_zero ⊢
      refine (aeval_eq_of_eq_on_support _ _ f fun d hd v hv ↦ ?_).trans hψN_zero
      have hvm : colIdx v ≤ m := Finset.le_sup (f := colIdx) (Finset.mem_biUnion.mpr ⟨d, hd, hv⟩)
      rcases v with u | w
      · have hp_eq : permNatIdxEquiv.{u} σ u.1.2 = permNatIdxEquiv.{u} τN u.1.2 :=
          natIdxOrderIso.{u}.injective (by
            rw [natIdxOrderIso_permNatIdxEquiv_apply, natIdxOrderIso_permNatIdxEquiv_apply]
            exact (hN N le_rfl _ hvm).1.symm)
        change ColFiniteMatrix.permMatrixVal K₀ σ' _ _ = ColFiniteMatrix.permMatrixVal K₀ _ _ _
        simp only [ColFiniteMatrix.permMatrixVal_apply, σ', hp_eq]
      · have hp_eq : (permNatIdxEquiv.{u} σ)⁻¹ w.1.2 = (permNatIdxEquiv.{u} τN)⁻¹ w.1.2 :=
          natIdxOrderIso.{u}.injective (by
            rw [← map_inv, ← map_inv, natIdxOrderIso_permNatIdxEquiv_apply,
              natIdxOrderIso_permNatIdxEquiv_apply]; exact (hN N le_rfl _ hvm).2.symm)
        change ColFiniteMatrix.permMatrixVal K₀ σ'⁻¹ _ _ = ColFiniteMatrix.permMatrixVal K₀ _ _ _
        simp only [ColFiniteMatrix.permMatrixVal_apply, σ', hp_eq]
    rw [← h𝔟] at hφ_mem; have hmem : (e.hom.app K₀ (e.inv.app K₀ gσ)).1 ∈ Z.obj K₀ := hφ_mem
    rw [he_inv_hom gσ] at hmem; exact (permMatrix_mem_subfunctor_forall_iff Z σ).mpr hmem
/-- Double-coset form of the Bruhat downward closure proposition (`AG_Paper.tex`, l. 2554). -/
theorem bruhatCellNat_le_of_bruhatLT [IsDomain k] {σ τ : _root_.Equiv.Perm ℕ} (hστ :
    Equiv.Perm.BruhatLT σ τ) {Z : Subfunctor (glNatFunctor k)} (hZ : IsClosedSubfunctor Z) (hB : ∀
    (R : CommAlgCat.{u} k) {z : (ColFiniteMatrix NatIdx.{u} NatIdx.{u} R)ˣ}, z ∈ Z.obj R → ∀ b :
    upperTriangularSubgroup NatIdx.{u} R, b.1 * z ∈ Z.obj R ∧ z * b.1 ∈ Z.obj R) (hτ :
    ColFiniteMatrix.permMatrix (permNatIdxEquiv.{u} τ) ∈ Z.obj (CommAlgCat.of k k)) (hsupp : ∃ X Y :
    ColSupportBound NatIdx.{u} NatIdx.{u}, Z ≤ glSuppSubfunctor k NatIdx.{u} X Y) : bruhatCellNat k
    σ ≤ Z := by
  rintro R _ ⟨b, c, rfl⟩
  exact (hB R (hB R (permMatrix_mem_of_bruhatLT hστ hZ hB hτ hsupp R) b).1 c).2
section DomainCorollaries
variable (k) [IsDomain k]
/-- **Corollary (`\label{cor: containment of the closure of schubert cells}`, l. 2649)**. -/
theorem bruhatClosureNat_le_of_bruhatLT {τ σ : _root_.Equiv.Perm ℕ} (hτσ : Equiv.Perm.BruhatLT τ σ)
    : bruhatClosureNat k τ ≤ bruhatClosureNat k σ := subfunctorClosure_minimal
    (bruhatCellNat_le_of_bruhatLT hτσ (isClosedSubfunctor_subfunctorClosure _) (fun _ {_} hz b ↦
    ⟨mul_mem_bruhatClosureNat_left k b hz, mul_mem_bruhatClosureNat_right k hz b⟩)
    (le_subfunctorClosure (bruhatCellNat k σ) (CommAlgCat.of k k)
    (permMatrix_mem_bruhatMatrixDoubleCoset k OmegaPlusOne.{u} (permNatIdxEquiv.{u} σ)))
    (exists_bruhatClosureNat_le_glSuppSubfunctor k σ)) (isClosedSubfunctor_subfunctorClosure _)
/-- Monotonicity of $\sigma \mapsto \overline{B \sigma B}$ under `Equiv.Perm.BruhatLE`. -/
theorem bruhatClosureNat_mono {τ σ : _root_.Equiv.Perm ℕ} (hτσ : Equiv.Perm.BruhatLE τ σ) :
    bruhatClosureNat k τ ≤ bruhatClosureNat k σ := by
  rcases eq_or_ne τ σ with rfl | heq; exacts [le_rfl, bruhatClosureNat_le_of_bruhatLT k ⟨hτσ, heq⟩]
theorem bruhatCellNat_le_bruhatClosureNat_of_bruhatLE {τ σ : _root_.Equiv.Perm ℕ} (hτσ :
    Equiv.Perm.BruhatLE τ σ) : bruhatCellNat k τ ≤ bruhatClosureNat k σ := (le_subfunctorClosure
    _).trans (bruhatClosureNat_mono k hτσ)
theorem fppfBruhatCellNat_le_bruhatClosureNat_of_bruhatLE {τ σ : _root_.Equiv.Perm ℕ} (hτσ :
    Equiv.Perm.BruhatLE τ σ) : fppfBruhatCellNat k τ ≤ bruhatClosureNat k σ :=
    (fppfBruhatCellNat_le_bruhatClosureNat k τ).trans (bruhatClosureNat_mono k hτσ)
/-- Witness for the infinite-chain branch: $\overline{B} \subseteq \overline{B\rho B}$. -/
theorem bruhatClosureNat_one_le_infiniteSupportPerm : bruhatClosureNat k 1 ≤ bruhatClosureNat k
    Equiv.Perm.infiniteSupportPerm := bruhatClosureNat_le_of_bruhatLT k
    Equiv.Perm.one_bruhatLT_infiniteSupportPerm
end DomainCorollaries
end BruhatContainment
end AlgebraicGeometry
end Papers.arxiv_2112_00327
