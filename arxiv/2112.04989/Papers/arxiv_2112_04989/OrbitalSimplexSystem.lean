module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Neri, Paolo Santonastaso,
   Ferdinando Zullo, "The geometry of one-weight codes in the sum-rank metric",
   arXiv:2112.04989, https://arxiv.org/abs/2112.04989, DOI:
   https://doi.org/10.1016/j.jcta.2022.105703. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_04989.OrbitalConstruction

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.Tactic.FinCases

/-!
# Sum-Rank Simplex Systems and Associated Rank-Metric Codes

Formalization of the first half of Section 6.2 (`def:simplex` and Theorem 6.8) of Alessandro Neri,
Paolo Santonastaso, and Ferdinando Zullo, "The geometry of one-weight codes in the sum-rank metric"
(`arXiv:2112.04989`, JCTA 2023), under standard Lean axioms. Continued in `OrbitalSimplex.lean`
with Proposition 6.9, Corollary `cor:number_inequivalent_simplex`, and Example `ex:simplex`.

## Main declarations

* `simplexBlockCount`, `simplexQuotientEquivFin`, `simplexSystem`, `IsSimplexSumRankCode`,
  `IsStandardSimplexSumRankCode`, `exists_isSumRankSystem_simplexSystem`,
  `IsSimplexSumRankCode.isConstantRankProfile`, `IsSimplexSumRankCode.isOneWeight` (`def:simplex`)
* `blockHammingSupport`, `canonicalSimplexGenMat`, `canonicalSimplexCode`,
  `canonicalAssociatedRankCode`, `isSimplexSumRankCode_canonicalSimplexCode`,
  `finrank_ker_basisMat_add_finrank_span`,
  `canonicalSimplex_projMap_and_zero_card`, `canonicalSimplex_vecSumRankSupport_rearrangement`,
  `sum_vecRank_submodule_eq_mul_proj`, `dvd_sum_vecRank_submodule` (Theorem 6.8(1)–(2))

## Source correspondence

* `main.tex` (Section 6.2, Definitions 6.5–6.6 / `def:simplex`
  and Theorem 6.8).

## Formalization Notes

None.
-/

@[expose] public section

open Polynomial in
abbrev _root_.Polynomial.IsPrimitiveIrreducible {F : Type*} [Field F] (P : F[X]) : Prop :=
  PaperLib.Polynomial.IsPrimitiveIrreducible P

namespace Papers.arxiv_2112_04989

open Matrix Polynomial
open scoped LinearAlgebra.Projectivization

/-! ### 1. Simplex orbital systems and sum-rank `n`-simplex codes (Definition 6.6) -/

section SimplexDefinition

/-- Number of blocks $t = \sum_{i=0}^{k-1} |E|^i = (|E|^k - 1)/(|E| - 1)$ of a sum-rank
$n$-simplex code over $E^k$. -/
noncomputable def simplexBlockCount (E : Type*) (k : ℕ) : ℕ :=
  Projectivization.qSum (Nat.card E) k

theorem simplexBlockCount_def (E : Type*) (k : ℕ) :
    simplexBlockCount E k = Projectivization.qSum (Nat.card E) k := rfl

theorem simplexBlockCount_eq_div (E : Type*) [Field E] [Finite E] (k : ℕ) :
    simplexBlockCount E k = (Nat.card E ^ k - 1) / (Nat.card E - 1) := by
  have hq : 2 ≤ Nat.card E := Finite.one_lt_card
  rw [simplexBlockCount_def, ← Projectivization.mul_sub_one_qSum (Nat.card E) k (by omega),
    Nat.mul_div_right _ (by omega)]

/-- Canonical bijection between `Fin (simplexBlockCount E k)` and the projective Singer quotient
$\overline{\mathcal{G}} = \mathcal{G} / (\mathcal{G} \cap \mathcal{D}_E)$. -/
noncomputable def simplexQuotientEquivFin {k : ℕ} {E : Type*} [Field E] [Finite E]
    {G : Subgroup (GL (Fin k) E)} (hG : SingerCycle.IsSingerSubgroup G) :
    Fin (simplexBlockCount E k) ≃ (G ⧸ (SingerCycle.scalarGLSubgroup k E).subgroupOf G) := by
  let _ : Fintype (G ⧸ (SingerCycle.scalarGLSubgroup k E).subgroupOf G) := Fintype.ofFinite _
  refine (Fintype.equivFinOfCardEq ?_).symm
  rw [← Nat.card_eq_fintype_card, hG.natCard_quotient_scalarGLSubgroup, simplexBlockCount_def]

/-- Representative orbital tuple $\mathcal{O} = (\phi_{\mathcal{G}}(A_i, \mathcal{U}))_{i=1}^t$
indexed by $\overline{\mathcal{G}}$ (reindexed by `Fin (simplexBlockCount E k)`). -/
noncomputable def simplexSystem {F E : Type*} [Field F] [Field E] [Finite E] [Algebra F E]
    {k : ℕ} {G : Subgroup (GL (Fin k) E)} (hG : SingerCycle.IsSingerSubgroup G)
    (U : Submodule F (Fin k → E)) :
    Fin (simplexBlockCount E k) → Submodule F (Fin k → E) :=
  fun i ↦ phiSubspace ((Quotient.out (simplexQuotientEquivFin hG i) : G) : GL (Fin k) E) U

theorem simplexSystem_apply {F E : Type*} [Field F] [Field E] [Finite E] [Algebra F E]
    {k : ℕ} {G : Subgroup (GL (Fin k) E)} (hG : SingerCycle.IsSingerSubgroup G)
    (U : Submodule F (Fin k → E)) (i : Fin (simplexBlockCount E k)) :
    simplexSystem hG U i =
      phiSubspace ((Quotient.out (simplexQuotientEquivFin hG i) : G) : GL (Fin k) E) U := rfl

@[simp] theorem finrank_simplexSystem {F E : Type*} [Field F] [Field E] [Finite E] [Algebra F E]
    {k : ℕ} {G : Subgroup (GL (Fin k) E)} (hG : SingerCycle.IsSingerSubgroup G)
    (U : Submodule F (Fin k → E)) (i : Fin (simplexBlockCount E k)) :
    Module.finrank F (simplexSystem hG U i) = Module.finrank F U :=
  finrank_phiSubspace _ U

theorem phiVec_scalarGL {E : Type*} [CommRing E] {k : ℕ} (a : Eˣ) (v : Fin k → E) :
    phiVec (Matrix.GeneralLinearGroup.scalar (Fin k) a) v = (a : E) • v := by
  ext j; simp [phiVec_apply, vecMul, dotProduct, Matrix.GeneralLinearGroup.coe_scalar,
    Matrix.scalar_apply, Matrix.diagonal_apply, mul_comm]

theorem phiSubspace_scalarGL {R E : Type*} [CommSemiring R] [Field E] [Algebra R E]
    {k : ℕ} (c : Eˣ) (W : Submodule R (Fin k → E)) :
    phiSubspace (Matrix.GeneralLinearGroup.scalar (Fin k) c) W =
      W.map (((c : E) • (LinearMap.id : (Fin k → E) →ₗ[E] (Fin k → E))).restrictScalars R) := by
  ext x; simp only [mem_phiSubspace_iff, Submodule.mem_map, LinearMap.restrictScalars_apply,
    LinearMap.smul_apply, LinearMap.id_apply, ← map_inv, phiVec_scalarGL]
  refine ⟨fun hx ↦ ⟨(c⁻¹ : Eˣ).1 • x, hx, by simp [smul_smul]⟩, ?_⟩
  rintro ⟨u, hu, rfl⟩; simpa [smul_smul] using hu

/-- Right multiplication by any $A \in \mathcal{G}$ permutes the blocks of `simplexSystem hG U` up
to $E^\times$-scalars. -/
theorem simplexSystem_exists_perm_phiSubspace {F E : Type*} [Field F] [Field E] [Finite E]
    [Algebra F E] {k : ℕ} {G : Subgroup (GL (Fin k) E)} (hG : SingerCycle.IsSingerSubgroup G)
    (U : Submodule F (Fin k → E)) {A : GL (Fin k) E} (hA : A ∈ G) :
    ∃ (σ : Equiv.Perm (Fin (simplexBlockCount E k))) (a : Fin (simplexBlockCount E k) → Eˣ),
      ∀ i : Fin (simplexBlockCount E k),
        phiSubspace A (simplexSystem hG U i) =
          (simplexSystem hG U (σ i)).map
            (((a i : E) • (LinearMap.id : (Fin k → E) →ₗ[E] (Fin k → E))).restrictScalars F) := by
  let N : Subgroup G := (SingerCycle.scalarGLSubgroup k E).subgroupOf G
  have hN_norm : N.Normal := ⟨fun z ⟨c, hc⟩ g ↦ ⟨c, by
    have hc' : Matrix.GeneralLinearGroup.scalar (Fin k) c = z.1 := hc
    change Matrix.GeneralLinearGroup.scalar (Fin k) c = (g * z * g⁻¹ : G).1
    rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, ← hc',
      (Matrix.GeneralLinearGroup.scalar_commute c g.1).symm, mul_inv_cancel_right]⟩⟩
  let gA : G := ⟨A, hA⟩
  let mulR : Equiv.Perm (G ⧸ N) :=
    { toFun := fun q ↦ Quotient.map' (· * gA) (fun x y hxy ↦ by
        rw [QuotientGroup.leftRel_apply] at hxy ⊢
        rw [show (x * gA)⁻¹ * (y * gA) = gA⁻¹ * (x⁻¹ * y) * gA by group]
        simpa [mul_assoc] using hN_norm.conj_mem _ hxy gA⁻¹) q
      invFun := fun q ↦ Quotient.map' (· * gA⁻¹) (fun x y hxy ↦ by
        rw [QuotientGroup.leftRel_apply] at hxy ⊢
        rw [show (x * gA⁻¹)⁻¹ * (y * gA⁻¹) = gA * (x⁻¹ * y) * gA⁻¹ by group]
        exact hN_norm.conj_mem _ hxy gA) q
      left_inv := fun q ↦ Quotient.inductionOn' q fun _ ↦ Quotient.sound' (by simp [mul_assoc])
      right_inv := fun q ↦ Quotient.inductionOn' q fun _ ↦ Quotient.sound' (by simp [mul_assoc]) }
  let e := simplexQuotientEquivFin hG
  let σ : Equiv.Perm (Fin (simplexBlockCount E k)) := e.trans (mulR.trans e.symm)
  have hrel (i : Fin (simplexBlockCount E k)) : ∃ c : Eˣ, ((Quotient.out (e i) : G).1 * A) =
      Matrix.GeneralLinearGroup.scalar (Fin k) c * (Quotient.out (e (σ i)) : G).1 := by
    have hmk : QuotientGroup.mk (s := N) ((Quotient.out (e i) : G) * gA) =
        QuotientGroup.mk (s := N) (Quotient.out (e (σ i))) := by
      change mulR (QuotientGroup.mk (Quotient.out (e i))) = _
      rw [show QuotientGroup.mk (s := N) (Quotient.out (e i)) = e i from Quotient.out_eq (e i),
        show QuotientGroup.mk (s := N) (Quotient.out (e (σ i))) = e (σ i) from
          Quotient.out_eq (e (σ i))]; simp [σ]
    obtain ⟨c, hc⟩ := QuotientGroup.eq.mp hmk.symm
    have hc' : ((Quotient.out (e (σ i)) : G).1)⁻¹ * ((Quotient.out (e i) : G).1 * A) =
        Matrix.GeneralLinearGroup.scalar (Fin k) c := hc.symm
    refine ⟨c, ?_⟩
    calc (Quotient.out (e i) : G).1 * A
      _ = (Quotient.out (e (σ i)) : G).1 *
            (((Quotient.out (e (σ i)) : G).1)⁻¹ * ((Quotient.out (e i) : G).1 * A)) := by group
      _ = _ := by rw [hc', (Matrix.GeneralLinearGroup.scalar_commute c _).symm]
  choose a ha using hrel; refine ⟨σ, a, fun i ↦ ?_⟩
  rw [simplexSystem_apply, ← phiSubspace_mul, ha i, phiSubspace_mul, phiSubspace_scalarGL]
  have hcomm : (phiVecLinearEquiv F ((Quotient.out (e (σ i)) : G) : GL (Fin k) E)).toLinearMap.comp
      (((a i : E) • (LinearMap.id : (Fin k → E) →ₗ[E] (Fin k → E))).restrictScalars F) =
      (((a i : E) • (LinearMap.id : (Fin k → E) →ₗ[E] (Fin k → E))).restrictScalars F).comp
        (phiVecLinearEquiv F ((Quotient.out (e (σ i)) : G) : GL (Fin k) E)).toLinearMap := by
    ext x r; simp [phiVec_apply, Matrix.smul_vecMul]
  rw [phiSubspace_def, ← Submodule.map_comp, hcomm, Submodule.map_comp, ← phiSubspace_def,
    ← simplexSystem_apply]

/-- For every Singer subgroup $\mathcal{G} \le \mathrm{GL}_k(E)$ and $n$-dimensional $F$-subspace
$\mathcal{U} \le E^k$ with $1 \le n$, `simplexSystem hG U` is a genuine
$[(n, \dots, n), k, d]_{E/F}$ sum-rank system for a unique minimum distance $d$. -/
theorem exists_isSumRankSystem_simplexSystem {F E : Type*} [Field F] [Field E] [Finite E]
    [Algebra F E] {k n : ℕ} {G : Subgroup (GL (Fin k) E)} (hG : SingerCycle.IsSingerSubgroup G)
    {U : Submodule F (Fin k → E)} (hdim : Module.finrank F U = n) (hn : 1 ≤ n) :
    ∃ d : ℕ, IsSumRankSystem F E (fun _ : Fin (simplexBlockCount E k) ↦ n) k d
      (simplexSystem hG U) := by
  classical
  have hk1 : 1 ≤ k := hG.one_le
  have hUne : U ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hdim; omega
  have hspan_top : (⨆ i : Fin (simplexBlockCount E k),
      Submodule.span E (simplexSystem hG U i : Set (Fin k → E))) = ⊤ := by
    rw [eq_top_iff, ← iSup_span_phiSubspace_eq_top (isProjectivelyTransitive_of_isSingerSubgroup hG)
      hUne, iSup_le_iff]; intro g
    let i := (simplexQuotientEquivFin hG).symm
      (QuotientGroup.mk (s := (SingerCycle.scalarGLSubgroup k E).subgroupOf G) g)
    have hq : QuotientGroup.mk (s := (SingerCycle.scalarGLSubgroup k E).subgroupOf G)
        (Quotient.out (simplexQuotientEquivFin hG i)) = QuotientGroup.mk g := by
      simp [i, Quotient.out_eq]
    obtain ⟨c, hc⟩ := QuotientGroup.eq.mp hq
    have hc' : ((Quotient.out (simplexQuotientEquivFin hG i) : G).1)⁻¹ * g.1 =
        Matrix.GeneralLinearGroup.scalar (Fin k) c := hc.symm
    have hg_eq : g.1 = (Quotient.out (simplexQuotientEquivFin hG i) : G).1 *
        Matrix.GeneralLinearGroup.scalar (Fin k) c := by
      rw [← hc']; group
    have hspan_eq : Submodule.span E (phiSubspace g.1 U : Set (Fin k → E)) =
        Submodule.span E (simplexSystem hG U i : Set (Fin k → E)) := by
      rw [span_phiSubspace, hg_eq, phiSubspace_mul, phiSubspace_scalarGL,
        simplexSystem_apply, span_phiSubspace]
      ext x; simp only [Submodule.mem_map, LinearMap.restrictScalars_apply, LinearMap.smul_apply,
        LinearMap.id_apply]
      refine ⟨fun ⟨_, hy, h⟩ ↦ h ▸ Submodule.smul_mem _ _ hy, fun hx ↦
        ⟨(c⁻¹ : Eˣ).1 • x, Submodule.smul_mem _ _ hx, by simp [smul_smul]⟩⟩
    exact hspan_eq ▸ le_iSup (fun j ↦ Submodule.span E (simplexSystem hG U j : Set (Fin k → E))) i
  let hypSet : Set (Submodule E (Fin k → E)) := {H | Module.finrank E H + 1 = k}
  let v₀ : Fin k → E := Pi.single (⟨0, hk1⟩ : Fin k) 1
  have hv₀ : v₀ ≠ 0 := fun h ↦
    one_ne_zero (α := E) (by simpa [v₀] using congrFun h (⟨0, hk1⟩ : Fin k))
  have hne : hypSet.Nonempty :=
    ⟨TauCeti.orthHyperplane v₀, TauCeti.finrank_orthHyperplane_add_one hv₀⟩
  let f : Submodule E (Fin k → E) → ℕ := fun H ↦
    ∑ i, Module.finrank F ↥(simplexSystem hG U i ⊓ H.restrictScalars F)
  have hfin_img : (f '' hypSet).Finite := (Set.toFinite hypSet).image f
  have himg_ne : (f '' hypSet).Nonempty := hne.image f
  let M : ℕ := hfin_img.toFinset.max' (by simpa using himg_ne)
  obtain ⟨H₀, hH₀, hMH₀⟩ : ∃ H₀ ∈ hypSet, f H₀ = M := (Set.Finite.mem_toFinset hfin_img).mp
    (Finset.max'_mem hfin_img.toFinset (by simpa using himg_ne))
  let tot : ℕ := ∑ _ : Fin (simplexBlockCount E k), n
  have _ : Module.Finite F (Fin k → E) :=
    Module.Finite.of_basis (Module.Basis.ofVectorSpace F (Fin k → E))
  have hle_tot (H : Submodule E (Fin k → E)) : f H ≤ tot :=
    Finset.sum_le_sum fun i _ ↦ (Submodule.finrank_mono inf_le_left).trans_eq
      ((finrank_simplexSystem hG U i).trans hdim)
  have hle₀ : M ≤ tot := hMH₀ ▸ hle_tot H₀
  refine ⟨tot - M, hk1, fun i ↦ (finrank_simplexSystem hG U i).trans hdim, hspan_top,
    ⟨H₀, hH₀, by change (tot - M) + f H₀ = tot; omega⟩, fun H hH ↦ ?_⟩
  have hle_M : f H ≤ M := Finset.le_max' hfin_img.toFinset (f H)
    ((Set.Finite.mem_toFinset hfin_img).mpr ⟨H, hH, rfl⟩)
  change (tot - M) + f H ≤ tot; omega

/-- **Definition 6.6 (`def:simplex`)**: a vector sum-rank code
$C \le \mathrm{VecSumRank}\,E\,(n, \dots, n)$ is an *$n$-simplex code* associated with a Singer
subgroup $\mathcal{G} \le \mathrm{GL}_k(E)$ and an $n$-dimensional $F$-subspace
$\mathcal{U} \le E^k$ if $1 \le n$, $\dim_F(\mathcal{U}) = n$, $C$ is sum-rank nondegenerate of
$E$-dimension $k$, and the system of $C$ is equivalent to `simplexSystem hG U` (`C ∈ Φ([O])`). -/
def IsSimplexSumRankCode (F : Type*) {E : Type*} [Field F] [Field E] [Finite E] [Algebra F E]
    {k n : ℕ} {G : Subgroup (GL (Fin k) E)} (hG : SingerCycle.IsSingerSubgroup G)
    (U : Submodule F (Fin k → E))
    (C : Submodule E (VecSumRank E (fun _ : Fin (simplexBlockCount E k) ↦ n))) : Prop :=
  1 ≤ n ∧ Module.finrank F U = n ∧ IsVecSumRankNondegenerate F C ∧
    ∃ hk : Module.finrank E C = k,
      AreEquivalentSystems F E (systemOfGeneratorMatrix F (chooseBlockGenMatrix hk))
        (simplexSystem hG U)

theorem isSimplexSumRankCode_def (F : Type*) {E : Type*} [Field F] [Field E] [Finite E]
    [Algebra F E] {k n : ℕ} {G : Subgroup (GL (Fin k) E)} (hG : SingerCycle.IsSingerSubgroup G)
    (U : Submodule F (Fin k → E))
    (C : Submodule E (VecSumRank E (fun _ : Fin (simplexBlockCount E k) ↦ n))) :
    IsSimplexSumRankCode F hG U C ↔
      1 ≤ n ∧ Module.finrank F U = n ∧ IsVecSumRankNondegenerate F C ∧
        ∃ hk : Module.finrank E C = k,
          AreEquivalentSystems F E (systemOfGeneratorMatrix F (chooseBlockGenMatrix hk))
            (simplexSystem hG U) := Iff.rfl

/-- **Definition 6.6 (`def:simplex`, standard case)**: an $n$-simplex code is *standard* with
respect to a primitive irreducible polynomial $P \in E[X]$ of degree $d + 1$ when its Singer
subgroup is $\mathcal{H}_P = \langle M_P \rangle$. -/
def IsStandardSimplexSumRankCode (F : Type*) {E : Type*} [Field F] [Field E] [Finite E]
    [Algebra F E] {d n : ℕ} {P : E[X]} (hP : P.IsPrimitiveIrreducible)
    (hd : P.natDegree = d + 1) (h0 : IsUnit (P.coeff 0)) (U : Submodule F (Fin (d + 1) → E))
    (C : Submodule E (VecSumRank E (fun _ : Fin (simplexBlockCount E (d + 1)) ↦ n))) : Prop :=
  IsSimplexSumRankCode F (SingerCycle.isSingerSubgroup_zpowers_companionGL hP hd h0) U C

/-- Every sum-rank $n$-simplex code has constant rank-profile (by Theorem 6.2). -/
theorem IsSimplexSumRankCode.isConstantRankProfile {F E : Type*} [Field F] [Field E] [Finite E]
    [Algebra F E] {k n : ℕ} {G : Subgroup (GL (Fin k) E)} {hG : SingerCycle.IsSingerSubgroup G}
    {U : Submodule F (Fin k → E)}
    {C : Submodule E (VecSumRank E (fun _ : Fin (simplexBlockCount E k) ↦ n))}
    (hC : IsSimplexSumRankCode F hG U C) :
    ∃ μ : Fin (simplexBlockCount E k) → ℕ, IsConstantRankProfile F C μ :=
  let ⟨_, _, hnd, hk, hsys⟩ := hC
  isConstantRankProfile_of_equivariant_subspaces F E
    (isProjectivelyTransitive_of_isSingerSubgroup hG)
    (fun hA ↦ simplexSystem_exists_perm_phiSubspace hG U hA) hnd hk hG.one_le hsys

/-- Every sum-rank $n$-simplex code is a one-weight sum-rank code. -/
theorem IsSimplexSumRankCode.isOneWeight {F E : Type*} [Field F] [Field E] [Finite E]
    [Algebra F E] {k n : ℕ} {G : Subgroup (GL (Fin k) E)} {hG : SingerCycle.IsSingerSubgroup G}
    {U : Submodule F (Fin k → E)}
    {C : Submodule E (VecSumRank E (fun _ : Fin (simplexBlockCount E k) ↦ n))}
    (hC : IsSimplexSumRankCode F hG U C) : ∃ w : ℕ, IsOneWeight F C w :=
  let ⟨μ, hμ⟩ := hC.isConstantRankProfile; ⟨∑ i, μ i, hμ.isOneWeight⟩

end SimplexDefinition

/-! ### 2. Canonical simplex generator matrix, block-Hamming support, and Theorem 6.8 -/

section Theorem68

/-- **Block-Hamming support** $\mathrm{supp}_{\mathbf{n}}^{\mathrm{H}}(v) = \{i \mid v_i \ne 0\}$
of $v \in \mathrm{VecSumRank}\,E\,n$ (Section 6.2). -/
def blockHammingSupport {t : ℕ} {n : Fin t → ℕ} {E : Type*} [Zero E]
    (v : VecSumRank E n) : Set (Fin t) := {i : Fin t | v i ≠ 0}

theorem blockHammingSupport_def {t : ℕ} {n : Fin t → ℕ} {E : Type*} [Zero E]
    (v : VecSumRank E n) : blockHammingSupport v = {i : Fin t | v i ≠ 0} := rfl

@[simp, grind =] theorem mem_blockHammingSupport_iff {t : ℕ} {n : Fin t → ℕ} {E : Type*} [Zero E]
    {v : VecSumRank E n} {i : Fin t} : i ∈ blockHammingSupport v ↔ v i ≠ 0 := Iff.rfl

/-- Canonical block generator matrix $(A_1^\top G_0 \mid \dots \mid A_t^\top G_0)$ constructed from
an $F$-basis $b$ of $\mathcal{U}$ (proof of Theorem 6.8). -/
noncomputable def canonicalSimplexGenMat {F E : Type*} [Field F] [Field E] [Finite E] [Algebra F E]
    {k n : ℕ} {G : Subgroup (GL (Fin k) E)} (hG : SingerCycle.IsSingerSubgroup G)
    {U : Submodule F (Fin k → E)} (b : Module.Basis (Fin n) F U) :
    (i : Fin (simplexBlockCount E k)) → Matrix (Fin k) (Fin n) E := fun i ↦
  (((Quotient.out (simplexQuotientEquivFin hG i) : G) : GL (Fin k) E) :
    Matrix (Fin k) (Fin k) E)ᵀ * Matrix.of (fun r j ↦ (b j).1 r)

/-- Canonical sum-rank $n$-simplex code generated by the rows of `canonicalSimplexGenMat hG b`. -/
noncomputable def canonicalSimplexCode {F E : Type*} [Field F] [Field E] [Finite E] [Algebra F E]
    {k n : ℕ} {G : Subgroup (GL (Fin k) E)} (hG : SingerCycle.IsSingerSubgroup G)
    {U : Submodule F (Fin k → E)} (b : Module.Basis (Fin n) F U) :
    Submodule E (VecSumRank E (fun _ : Fin (simplexBlockCount E k) ↦ n)) :=
  (blockMatrix (canonicalSimplexGenMat hG b)).generatedBy.comap vecFlatEquiv.toLinearMap

/-- Canonical single-block rank-metric code $\widetilde{\mathcal{C}} \le E^n$ generated by the
rows of $G_0 \in E^{k \times n}$ whose columns are $b$ (proof of Theorem 6.8). -/
noncomputable def canonicalAssociatedRankCode {F E : Type*} [Field F] [Field E] [Algebra F E]
    {k n : ℕ} {U : Submodule F (Fin k → E)} (b : Module.Basis (Fin n) F U) :
    Submodule E (Fin n → E) := (Matrix.of (fun r (j : Fin n) ↦ (b j).1 r)).generatedBy

private lemma canonicalSimplexGenMat_vecMul {F E : Type*} [Field F] [Field E] [Finite E]
    [Algebra F E] {k n : ℕ} {G : Subgroup (GL (Fin k) E)} (hG : SingerCycle.IsSingerSubgroup G)
    {U : Submodule F (Fin k → E)} (b : Module.Basis (Fin n) F U)
    (v : Fin k → E) (i : Fin (simplexBlockCount E k)) :
    v ᵥ* canonicalSimplexGenMat hG b i =
      phiVec (glTranspose ((Quotient.out (simplexQuotientEquivFin hG i) : G) : GL (Fin k) E)) v ᵥ*
        Matrix.of (fun r j ↦ (b j).1 r) := by
  rw [canonicalSimplexGenMat, ← Matrix.vecMul_vecMul, ← coe_glTranspose, ← phiVec_apply]

private noncomputable def basisSimplexSystem {F E : Type*} [Field F] [Field E] [Finite E]
    [Algebra F E] {k n : ℕ} {G : Subgroup (GL (Fin k) E)} (hG : SingerCycle.IsSingerSubgroup G)
    {U : Submodule F (Fin k → E)} (b : Module.Basis (Fin n) F U)
    (i : Fin (simplexBlockCount E k)) : Module.Basis (Fin n) F (simplexSystem hG U i) :=
  let Ai : GL (Fin k) E := ((Quotient.out (simplexQuotientEquivFin hG i) : G) : GL (Fin k) E)
  b.map
    { toFun := fun u ↦ ⟨phiVec Ai u.1, by
        rw [simplexSystem_apply, mem_phiSubspace_iff, ← phiVec_mul, mul_inv_cancel, phiVec_one]
        exact u.2⟩
      invFun := fun w ↦ ⟨phiVec Ai⁻¹ w.1, mem_phiSubspace_iff.mp w.2⟩
      left_inv := fun u ↦ Subtype.ext (by
        change phiVec Ai⁻¹ (phiVec Ai u.1) = u.1; rw [← phiVec_mul, mul_inv_cancel, phiVec_one])
      right_inv := fun w ↦ Subtype.ext (by
        change phiVec Ai (phiVec Ai⁻¹ w.1) = w.1; rw [← phiVec_mul, inv_mul_cancel, phiVec_one])
      map_add' := fun u v ↦ Subtype.ext ((phiVecLinearEquiv F Ai).map_add u.1 v.1)
      map_smul' := fun r u ↦ Subtype.ext ((phiVecLinearEquiv F Ai).map_smul r u.1) }

private lemma genMatOfSystemBasis_basisSimplexSystem {F E : Type*} [Field F] [Field E] [Finite E]
    [Algebra F E] {k n : ℕ} {G : Subgroup (GL (Fin k) E)} (hG : SingerCycle.IsSingerSubgroup G)
    {U : Submodule F (Fin k → E)} (b : Module.Basis (Fin n) F U) :
    genMatOfSystemBasis (simplexSystem hG U) (basisSimplexSystem hG b) =
      canonicalSimplexGenMat hG b := by
  ext i r j; simp [genMatOfSystemBasis_apply, basisSimplexSystem, canonicalSimplexGenMat,
    Matrix.mul_apply, phiVec_apply, vecMul, dotProduct, mul_comm]

/-- `canonicalSimplexCode hG b` is a genuine $n$-simplex code for $1 \le n$, with generator matrix
`blockMatrix (canonicalSimplexGenMat hG b)` and exact system `simplexSystem hG U`. -/
theorem isSimplexSumRankCode_canonicalSimplexCode {F E : Type*} [Field F] [Field E] [Finite E]
    [Algebra F E] {k n : ℕ} {G : Subgroup (GL (Fin k) E)} (hG : SingerCycle.IsSingerSubgroup G)
    {U : Submodule F (Fin k → E)} (b : Module.Basis (Fin n) F U) (hn : 1 ≤ n) :
    (flatCode (canonicalSimplexCode hG b)).IsGeneratorMatrix
        (blockMatrix (canonicalSimplexGenMat hG b)) ∧
      systemOfGeneratorMatrix F (canonicalSimplexGenMat hG b) = simplexSystem hG U ∧
      IsSimplexSumRankCode F hG U (canonicalSimplexCode hG b) := by
  have hdimU : Module.finrank F U = n := by rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  obtain ⟨d, hsys_d⟩ := exists_isSumRankSystem_simplexSystem hG hdimU hn
  have hsp := codeOfSystemBasis_spec hsys_d (basisSimplexSystem hG b)
  have hgen_eq := genMatOfSystemBasis_basisSimplexSystem hG b
  have hC_eq : canonicalSimplexCode hG b =
      codeOfSystemBasis (simplexSystem hG U) (basisSimplexSystem hG b) := by
    apply flatCode_injective
    rw [show flatCode (canonicalSimplexCode hG b) =
        (blockMatrix (canonicalSimplexGenMat hG b)).generatedBy from by
      ext y; simp [canonicalSimplexCode, mem_flatCode_iff]]
    rw [← hgen_eq, ← (TauCeti.LinearCode.isGeneratorMatrix_def _ _).mp hsp.1]
  have hGmat : (flatCode (canonicalSimplexCode hG b)).IsGeneratorMatrix
      (blockMatrix (canonicalSimplexGenMat hG b)) := by rw [hC_eq, ← hgen_eq]; exact hsp.1
  have hsys_eq : systemOfGeneratorMatrix F (canonicalSimplexGenMat hG b) = simplexSystem hG U := by
    rw [← hgen_eq]; exact hsp.2.2.2.2
  have hfin : Module.finrank E (canonicalSimplexCode hG b) = k := by rw [hC_eq]; exact hsp.2.1
  have hnd : IsVecSumRankNondegenerate F (canonicalSimplexCode hG b) := by
    rw [hC_eq]; exact hsp.2.2.1
  have hchoose_equiv : AreEquivalentSystems F E
      (systemOfGeneratorMatrix F (chooseBlockGenMatrix hfin)) (simplexSystem hG U) := by
    have hrefl : AreSumRankEquivalent F (canonicalSimplexCode hG b)
        (canonicalSimplexCode hG b) := AreSumRankEquivalent.refl _
    rw [areSumRankEquivalent_iff_areEquivalentSystems (fun _ ↦ hn) hnd hnd hfin
      (chooseBlockGenMatrix_spec hfin) hGmat, hsys_eq] at hrefl
    exact hrefl
  exact ⟨hGmat, hsys_eq, hn, hdimU, hnd, hfin, hchoose_equiv⟩

/-- Kernel-nullity and $E$-dimension identity for the basis matrix $G_0 \in E^{k \times n}$ whose
columns are an $F$-basis $b$ of $\mathcal{U} \le E^k$. -/
theorem finrank_ker_basisMat_add_finrank_span {F E : Type*} [Field F] [Field E] [Algebra F E]
    {k n : ℕ} {U : Submodule F (Fin k → E)} (b : Module.Basis (Fin n) F U) :
    Module.finrank E (LinearMap.ker (Matrix.vecMulLinear
        (Matrix.of fun (r : Fin k) (j : Fin n) ↦ (b j).1 r))) +
      Module.finrank E (Submodule.span E (U : Set (Fin k → E))) = k ∧
    Module.finrank E (canonicalAssociatedRankCode b) =
      Module.finrank E (Submodule.span E (U : Set (Fin k → E))) := by
  let G₀ : Matrix (Fin k) (Fin n) E := Matrix.of fun r j ↦ (b j).1 r
  let S : Submodule E (Fin k → E) := Submodule.span E (U : Set (Fin k → E))
  have hker_dual : LinearMap.ker (Matrix.vecMulLinear G₀) = S.euclideanDual := by
    ext x; rw [LinearMap.mem_ker, Matrix.vecMulLinear_apply, Submodule.mem_euclideanDual]
    constructor
    · intro hx u hu
      induction hu using Submodule.span_induction with
      | mem y hy =>
        have hy_sub : (∑ j : Fin n, b.repr ⟨y, hy⟩ j • b j) = ⟨y, hy⟩ := b.sum_repr ⟨y, hy⟩
        have hy_val : ∀ r : Fin k, y r = ∑ j : Fin n, algebraMap F E (b.repr ⟨y, hy⟩ j) *
            (b j).1 r := fun r ↦ by
          have hs := congrFun (congrArg Subtype.val hy_sub.symm) r
          rw [Submodule.coe_sum, Finset.sum_apply] at hs
          exact hs.trans (Finset.sum_congr rfl fun j _ ↦ by
            change ((b.repr ⟨y, hy⟩ j) • (b j).1) r = _
            rw [Pi.smul_apply, Algebra.smul_def])
        simp only [dotProduct, hy_val]
        have hswap : (∑ r : Fin k, (∑ j : Fin n, algebraMap F E (b.repr ⟨y, hy⟩ j) *
            (b j).1 r) * x r) =
            ∑ j : Fin n, algebraMap F E (b.repr ⟨y, hy⟩ j) * ∑ r : Fin k, x r * (b j).1 r := by
          simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ ↦ by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ ↦ by ring
        rw [hswap]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hj : ∑ r : Fin k, x r * (b j).1 r = 0 := by
          simpa [vecMul, dotProduct, G₀, Matrix.of_apply] using congrFun hx j
        rw [hj, mul_zero]
      | zero => simp
      | add y z _ _ hy hz => rw [add_dotProduct, hy, hz, add_zero]
      | smul a y _ hy => rw [smul_dotProduct, smul_eq_mul, hy, mul_zero]
    · intro h; ext j
      have hj := h (b j).1 (Submodule.subset_span (b j).2); rw [dotProduct_comm] at hj
      simpa [vecMul, dotProduct, G₀, Matrix.of_apply] using hj
  have hdual := Submodule.finrank_add_finrank_euclideanDual S
  rw [Fintype.card_fin, ← hker_dual] at hdual
  have hrn := (Matrix.vecMulLinear G₀).finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hrn
  have hrange : LinearMap.range (Matrix.vecMulLinear G₀) = canonicalAssociatedRankCode b := by
    ext y; simp [canonicalAssociatedRankCode, G₀, Matrix.mem_generatedBy_iff]
  rw [hrange] at hrn
  exact ⟨by rw [add_comm]; exact hdual, Nat.add_right_cancel (hrn.trans hdual.symm)⟩

/-- Bijection $i \mapsto [v A_i^\top]$ from `Fin (simplexBlockCount E k)` onto $\mathbb{P}(E^k)$
for any nonzero message vector $v \in E^k \setminus \{0\}$. -/
private noncomputable def blockIndexProjEquiv {k : ℕ} {E : Type*} [Field E] [Finite E]
    {G : Subgroup (GL (Fin k) E)} (hG : SingerCycle.IsSingerSubgroup G)
    {v : Fin k → E} (hv : v ≠ 0) :
    Fin (simplexBlockCount E k) ≃ ℙ E (Fin k → E) := by
  let f : Fin (simplexBlockCount E k) → ℙ E (Fin k → E) := fun i ↦
    phiProj (glTranspose ((Quotient.out (simplexQuotientEquivFin hG i) : G) : GL (Fin k) E))
      (Projectivization.mk E v hv)
  have hsurj : Function.Surjective f := fun Q ↦ by
    obtain ⟨B, hB, hBQ⟩ := (isProjectivelyTransitive_transposeSubgroup
      (isProjectivelyTransitive_of_isSingerSubgroup hG)) (Projectivization.mk E v hv) Q
    obtain ⟨A, hA, rfl⟩ := mem_transposeSubgroup_iff.mp hB
    let i := (simplexQuotientEquivFin hG).symm
      (QuotientGroup.mk (s := (SingerCycle.scalarGLSubgroup k E).subgroupOf G) ⟨A, hA⟩)
    have hq : QuotientGroup.mk (s := (SingerCycle.scalarGLSubgroup k E).subgroupOf G)
        (Quotient.out (simplexQuotientEquivFin hG i)) = QuotientGroup.mk ⟨A, hA⟩ := by
      simp [i, Quotient.out_eq]
    obtain ⟨c, hc⟩ := QuotientGroup.eq.mp hq
    have hc' : ((Quotient.out (simplexQuotientEquivFin hG i) : G).1)⁻¹ * A =
        Matrix.GeneralLinearGroup.scalar (Fin k) c := hc.symm
    have hA_eq : A = (Quotient.out (simplexQuotientEquivFin hG i) : G).1 *
        Matrix.GeneralLinearGroup.scalar (Fin k) c := by rw [← hc']; group
    have htr_eq : glTranspose A = Matrix.GeneralLinearGroup.scalar (Fin k) c *
        glTranspose ((Quotient.out (simplexQuotientEquivFin hG i) : G) : GL (Fin k) E) := by
      ext r s; simp [coe_glTranspose, hA_eq, Matrix.GeneralLinearGroup.coe_scalar,
        Matrix.scalar_apply, mul_comm]
    dsimp [f] at hBQ ⊢; rw [htr_eq, phiProj_mul, phiProj_mk] at hBQ
    have hmk_sc : Projectivization.mk E (phiVec (Matrix.GeneralLinearGroup.scalar (Fin k) c) v)
        (phiVec_ne_zero _ hv) = Projectivization.mk E v hv :=
      (Projectivization.mk_eq_mk_iff E _ _ _ _).mpr ⟨c, by rw [Units.smul_def, ← phiVec_scalarGL]⟩
    exact ⟨i, hmk_sc ▸ hBQ⟩
  have hcard : Nat.card (Fin (simplexBlockCount E k)) = Nat.card (ℙ E (Fin k → E)) := by
    rw [Nat.card_fin, simplexBlockCount_def, ← Set.ncard_univ (α := ℙ E (Fin k → E)),
      Projectivization.ncard_univ_eq_qSum, Module.finrank_fin_fun]
  let _ : Fintype (ℙ E (Fin k → E)) := Fintype.ofFinite _
  exact Equiv.ofBijective f ((Fintype.bijective_iff_surjective_and_card f).mpr
    ⟨hsurj, by simpa [Nat.card_eq_fintype_card] using hcard⟩)

/-- Every block $c_i$ of a codeword $c \in \mathrm{canonicalSimplexCode}\ hG\ b$ belongs to
`canonicalAssociatedRankCode b`. -/
theorem mem_canonicalAssociatedRankCode_of_mem_canonicalSimplexCode
    {F E : Type*} [Field F] [Field E] [Finite E] [Algebra F E] {k n : ℕ}
    {G : Subgroup (GL (Fin k) E)} (hG : SingerCycle.IsSingerSubgroup G)
    {U : Submodule F (Fin k → E)} (b : Module.Basis (Fin n) F U)
    {c : VecSumRank E (fun _ : Fin (simplexBlockCount E k) ↦ n)}
    (hc : c ∈ canonicalSimplexCode hG b) (i : Fin (simplexBlockCount E k)) :
    c i ∈ canonicalAssociatedRankCode b := by
  obtain ⟨v, hv⟩ := Matrix.mem_generatedBy_iff.mp hc
  have hci : c i = v ᵥ* canonicalSimplexGenMat hG b i :=
    funext fun j ↦ by simpa [vecMul, dotProduct] using (congrFun hv ⟨i, j⟩).symm
  rw [hci, canonicalSimplexGenMat_vecMul]; exact Matrix.mem_generatedBy_iff.mpr ⟨_, rfl⟩

/-- Well-defined projective block map $\iota : \mathrm{supp}_{\mathbf{n}}^{\mathrm{H}}(c) \to
\mathbb{P}(\widetilde{\mathcal{C}})$ sending $i \mapsto [c_i]_E$ from Theorem 6.8. -/
noncomputable def canonicalSimplexProjMap
    {F E : Type*} [Field F] [Field E] [Finite E] [Algebra F E] {k n : ℕ}
    {G : Subgroup (GL (Fin k) E)} (hG : SingerCycle.IsSingerSubgroup G)
    {U : Submodule F (Fin k → E)} (b : Module.Basis (Fin n) F U)
    {c : VecSumRank E (fun _ : Fin (simplexBlockCount E k) ↦ n)}
    (hc : c ∈ canonicalSimplexCode hG b) :
    blockHammingSupport c → ℙ E (canonicalAssociatedRankCode b) := fun i ↦
  Projectivization.mk E
    ⟨c i.1, mem_canonicalAssociatedRankCode_of_mem_canonicalSimplexCode hG b hc i.1⟩
    (fun h ↦ i.2 (congrArg Subtype.val h))

/-- **Theorem 6.8(1) (zero-block count & `|E|^(k - s)`-to-`1` projective map)**: for any nonzero
codeword $c \in \mathrm{canonicalSimplexCode}\ hG\ b$ with $s = \dim_E\langle\mathcal{U}\rangle_E$,
the number of zero blocks of $c$ equals $\mathrm{qSum}\,|E|\,(k - s)$, and every
$Q \in \mathbb{P}(\widetilde{\mathcal{C}})$ has preimage under `canonicalSimplexProjMap` of
cardinality $|E|^{k - s}$. -/
theorem canonicalSimplex_projMap_and_zero_card
    {F E : Type*} [Field F] [Field E] [Finite E] [Algebra F E] {k n : ℕ}
    {G : Subgroup (GL (Fin k) E)} (hG : SingerCycle.IsSingerSubgroup G)
    {U : Submodule F (Fin k → E)} (b : Module.Basis (Fin n) F U)
    {c : VecSumRank E (fun _ : Fin (simplexBlockCount E k) ↦ n)}
    (hc : c ∈ canonicalSimplexCode hG b) (hc0 : c ≠ 0) :
    let s := Module.finrank E (Submodule.span E (U : Set (Fin k → E)))
    {i : Fin (simplexBlockCount E k) | c i = 0}.ncard =
      Projectivization.qSum (Nat.card E) (k - s) ∧
    ∀ Q : ℙ E (canonicalAssociatedRankCode b),
      {i : blockHammingSupport c | canonicalSimplexProjMap hG b hc i = Q}.ncard =
        Nat.card E ^ (k - s) := by
  intro s
  let G₀ : Matrix (Fin k) (Fin n) E := Matrix.of fun r j ↦ (b j).1 r
  let T : (Fin k → E) →ₗ[E] canonicalAssociatedRankCode b :=
    (Matrix.vecMulLinear G₀).codRestrict (canonicalAssociatedRankCode b) fun x ↦
      Matrix.mem_generatedBy_iff.mpr ⟨x, rfl⟩
  have hT_surj : Function.Surjective T := fun ⟨y, hy⟩ ↦ by
    obtain ⟨x, rfl⟩ := Matrix.mem_generatedBy_iff.mp hy; exact ⟨x, Subtype.ext rfl⟩
  have hT_ker : LinearMap.ker T = LinearMap.ker (Matrix.vecMulLinear G₀) := by
    ext x; rw [LinearMap.mem_ker, LinearMap.mem_ker, Subtype.ext_iff]; rfl
  have hker_dim : Module.finrank E (LinearMap.ker T) = k - s := by
    rw [hT_ker]
    have h1 : Module.finrank E (LinearMap.ker (Matrix.vecMulLinear G₀)) + s = k :=
      (finrank_ker_basisMat_add_finrank_span b).1
    omega
  obtain ⟨v, hv⟩ := Matrix.mem_generatedBy_iff.mp hc
  have hv0 : v ≠ 0 := fun h0 ↦ hc0 (vecFlatEquiv.injective (by
    have hv' : v ᵥ* blockMatrix (canonicalSimplexGenMat hG b) = vecFlatEquiv c := hv
    rw [map_zero, ← hv', h0, Matrix.zero_vecMul]))
  let eP := blockIndexProjEquiv hG hv0
  let vAt (i : Fin (simplexBlockCount E k)) : Fin k → E :=
    phiVec (glTranspose ((Quotient.out (simplexQuotientEquivFin hG i) : G) : GL (Fin k) E)) v
  have hci_eq (i : Fin (simplexBlockCount E k)) :
      (⟨c i, mem_canonicalAssociatedRankCode_of_mem_canonicalSimplexCode hG b hc i⟩ :
        canonicalAssociatedRankCode b) = T (vAt i) := by
    apply Subtype.ext; change c i = _ ᵥ* G₀; rw [← canonicalSimplexGenMat_vecMul]
    ext j; simpa [vecMul, dotProduct] using (congrFun hv ⟨i, j⟩).symm
  have heP_mk (i : Fin (simplexBlockCount E k)) :
      eP i = Projectivization.mk E (vAt i) (phiVec_ne_zero _ hv0) := by
    change phiProj _ (Projectivization.mk E v hv0) = _; rw [phiProj_mk]
  let Kproj : Projectivization.Subspace E (Fin k → E) :=
    (Projectivization.Subspace.submodule (K := E) (V := Fin k → E)).symm (LinearMap.ker T)
  have hK_sub : Kproj.submodule = LinearMap.ker T :=
    (Projectivization.Subspace.submodule (K := E) (V := Fin k → E)).apply_symm_apply _
  constructor
  · have himg : eP '' {i | c i = 0} = (Kproj : Set (ℙ E (Fin k → E))) := by
      ext P; constructor
      · rintro ⟨i, hi0, rfl⟩
        rw [heP_mk i, SetLike.mem_coe,
          ← Projectivization.Subspace.mem_submodule_iff Kproj (phiVec_ne_zero _ hv0), hK_sub,
          LinearMap.mem_ker, ← hci_eq i]
        exact Subtype.ext hi0
      · intro hP; refine ⟨eP.symm P, ?_, eP.apply_symm_apply P⟩
        have hmemP : eP (eP.symm P) ∈ (Kproj : Set (ℙ E (Fin k → E))) :=
          (eP.apply_symm_apply P).symm ▸ hP
        rw [heP_mk (eP.symm P), SetLike.mem_coe,
          ← Projectivization.Subspace.mem_submodule_iff Kproj (phiVec_ne_zero _ hv0), hK_sub,
          LinearMap.mem_ker, ← hci_eq] at hmemP
        exact congrArg Subtype.val hmemP
    rw [← Set.ncard_image_of_injective _ eP.injective, himg,
      Projectivization.ncard_subspace_eq_qSum, hK_sub, hker_dim]
  · intro Q; induction Q using Projectivization.ind with | h y hy =>
    obtain ⟨w₀, hw₀⟩ := hT_surj y
    have hw₀_not_ker : w₀ ∉ LinearMap.ker T := fun hk ↦ hy (by rw [← hw₀, hk])
    let W := LinearMap.ker T ⊔ Submodule.span E {w₀}
    have hdisj : Disjoint (LinearMap.ker T) (Submodule.span E {w₀}) := by
      rw [disjoint_iff_inf_le]; intro x ⟨hxK, hxw⟩
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hxw
      by_cases ha : a = 0
      · simp [ha]
      · exact False.elim (hw₀_not_ker (by
          simpa [smul_smul, inv_mul_cancel₀ ha] using (LinearMap.ker T).smul_mem a⁻¹ hxK))
    have hW_dim : Module.finrank E W = (k - s) + 1 := by
      have hsup :=
        Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker T) (Submodule.span E {w₀})
      have hw₀0 : w₀ ≠ 0 := fun h0 ↦ hw₀_not_ker (by rw [h0]; exact (LinearMap.ker T).zero_mem)
      rwa [disjoint_iff.mp hdisj, finrank_bot, add_zero, hker_dim, finrank_span_singleton hw₀0]
        at hsup
    let Wproj : Projectivization.Subspace E (Fin k → E) :=
      (Projectivization.Subspace.submodule (K := E) (V := Fin k → E)).symm W
    have hW_sub : Wproj.submodule = W :=
      (Projectivization.Subspace.submodule (K := E) (V := Fin k → E)).apply_symm_apply _
    have hKW_le : (Kproj : Set (ℙ E (Fin k → E))) ⊆ (Wproj : Set (ℙ E (Fin k → E))) := fun P hP ↦ by
      induction P using Projectivization.ind with | h z hz =>
      rw [SetLike.mem_coe, ← Projectivization.Subspace.mem_submodule_iff Kproj hz, hK_sub] at hP
      rw [SetLike.mem_coe, ← Projectivization.Subspace.mem_submodule_iff Wproj hz, hW_sub]
      exact Submodule.mem_sup_left hP
    let fEmb : blockHammingSupport c → ℙ E (Fin k → E) := fun i ↦ eP i.1
    have hfEmb_inj : Function.Injective fEmb := fun i₁ i₂ h ↦ Subtype.ext (eP.injective h)
    have himg_Q : fEmb '' {i : blockHammingSupport c | canonicalSimplexProjMap hG b hc i =
        Projectivization.mk E y hy} =
        (Wproj : Set (ℙ E (Fin k → E))) \ (Kproj : Set (ℙ E (Fin k → E))) := by
      ext P; constructor
      · rintro ⟨⟨i, hi_mem⟩, hiQ, rfl⟩
        have hi_ne : c i ≠ 0 := hi_mem
        dsimp [fEmb]; rw [heP_mk i]
        have hiQ' : Projectivization.mk E (T (vAt i))
            (by rw [← hci_eq i]; exact fun h ↦ hi_ne (congrArg Subtype.val h)) =
            Projectivization.mk E y hy := by
          have h1 : canonicalSimplexProjMap hG b hc ⟨i, hi_mem⟩ = Projectivization.mk E y hy := hiQ
          rw [← h1, canonicalSimplexProjMap]; congr 1; exact (hci_eq i).symm
        obtain ⟨u, hu⟩ := (Projectivization.mk_eq_mk_iff E _ _ _ _).mp hiQ'
        have hdiff_ker : vAt i - (u : E) • w₀ ∈ LinearMap.ker T := by
          rw [LinearMap.mem_ker, map_sub, map_smul, hw₀, ← Units.smul_def, hu, sub_self]
        refine ⟨?_, fun hmemK ↦ hi_ne ?_⟩
        · rw [SetLike.mem_coe,
            ← Projectivization.Subspace.mem_submodule_iff Wproj (phiVec_ne_zero _ hv0), hW_sub]
          have hmemW := W.add_mem (Submodule.mem_sup_left hdiff_ker)
            (Submodule.mem_sup_right (Submodule.mem_span_singleton.mpr ⟨(u : E), rfl⟩))
          rwa [sub_add_cancel] at hmemW
        · rw [SetLike.mem_coe,
            ← Projectivization.Subspace.mem_submodule_iff Kproj (phiVec_ne_zero _ hv0), hK_sub,
            LinearMap.mem_ker, ← hci_eq i] at hmemK
          exact congrArg Subtype.val hmemK
      · rintro ⟨hPW, hPK⟩
        let i := eP.symm P
        have hePi : eP i = P := eP.apply_symm_apply P
        rw [← hePi, heP_mk i] at hPW hPK
        rw [SetLike.mem_coe,
          ← Projectivization.Subspace.mem_submodule_iff Kproj (phiVec_ne_zero _ hv0), hK_sub,
          LinearMap.mem_ker, ← hci_eq i] at hPK
        have hi_mem : i ∈ blockHammingSupport c :=
          mem_blockHammingSupport_iff.mpr fun h0 ↦ hPK (Subtype.ext h0)
        refine ⟨⟨i, hi_mem⟩, ?_, hePi⟩
        rw [SetLike.mem_coe,
          ← Projectivization.Subspace.mem_submodule_iff Wproj (phiVec_ne_zero _ hv0), hW_sub,
          Submodule.mem_sup] at hPW
        obtain ⟨k_vec, hk_ker, s_vec, hs_span, hsum_eq⟩ := hPW
        change k_vec + s_vec = vAt i at hsum_eq
        obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hs_span
        have ha0 : a ≠ 0 := fun ha0 ↦ by
          rw [ha0, zero_smul, add_zero] at hsum_eq
          exact hPK (by rw [hci_eq i, ← hsum_eq, LinearMap.mem_ker.mp hk_ker])
        have hT_val : T (vAt i) = a • y := by
          rw [← hsum_eq, map_add, LinearMap.mem_ker.mp hk_ker, zero_add, map_smul, hw₀]
        change canonicalSimplexProjMap hG b hc ⟨i, hi_mem⟩ = Projectivization.mk E y hy
        rw [canonicalSimplexProjMap, Projectivization.mk_eq_mk_iff]
        exact ⟨Units.mk0 a ha0, by rw [Units.smul_def, Units.val_mk0, ← hT_val, ← hci_eq i]⟩
    rw [← Set.ncard_image_of_injective _ hfEmb_inj, himg_Q,
      Set.ncard_sdiff hKW_le (Set.toFinite _), Projectivization.ncard_subspace_eq_qSum,
      Projectivization.ncard_subspace_eq_qSum, hW_sub, hK_sub, hW_dim, hker_dim,
      Projectivization.qSum_succ_sub]

/-- **Theorem 6.8(2) (block-support rearrangement)**: for any nonzero codeword
$c \in \mathrm{canonicalSimplexCode}\ hG\ b$, there is a bijection partitioning
`Fin (simplexBlockCount E k)` into $\mathrm{qSum}\,|E|\,(k - s)$ zero blocks (where
$\mathrm{supp}(c_i) = \perp$) and $|E|^{k - s}$ copies of $\mathbb{P}(\widetilde{\mathcal{C}})$
(where $\mathrm{supp}(c_i) = \mathrm{supp}(\tilde{c})$). -/
theorem canonicalSimplex_vecSumRankSupport_rearrangement
    {F E : Type*} [Field F] [Field E] [Finite E] [Algebra F E] {k n : ℕ}
    {G : Subgroup (GL (Fin k) E)} (hG : SingerCycle.IsSingerSubgroup G)
    {U : Submodule F (Fin k → E)} (b : Module.Basis (Fin n) F U)
    {c : VecSumRank E (fun _ : Fin (simplexBlockCount E k) ↦ n)}
    (hc : c ∈ canonicalSimplexCode hG b) (hc0 : c ≠ 0) :
    let s := Module.finrank E (Submodule.span E (U : Set (Fin k → E)))
    ∃ e : Fin (Projectivization.qSum (Nat.card E) (k - s)) ⊕
        (Fin (Nat.card E ^ (k - s)) × ℙ E (canonicalAssociatedRankCode b)) ≃
        Fin (simplexBlockCount E k),
      (∀ z, vecSumRankSupport F c (e (Sum.inl z)) = ⊥) ∧
      (∀ m Q, vecSumRankSupport F c (e (Sum.inr (m, Q))) = vecBlockSupport F Q.rep.1) := by
  classical
  intro s
  have hcards := canonicalSimplex_projMap_and_zero_card hG b hc hc0
  let Z : Type _ := {i : Fin (simplexBlockCount E k) // c i = 0}
  let _ : Fintype Z := Fintype.ofFinite Z
  have hZ_card : Fintype.card Z = Projectivization.qSum (Nat.card E) (k - s) := by
    rw [← Nat.card_eq_fintype_card, ← Set.ncard_univ,
      ← Set.ncard_image_of_injective _ (Subtype.val_injective (p := fun i ↦ c i = 0))]
    have himg : Subtype.val '' (Set.univ : Set Z) = {i | c i = 0} := by ext i; simp [Z]
    rw [himg, hcards.1]
  let eZ : Fin (Projectivization.qSum (Nat.card E) (k - s)) ≃ Z :=
    (Fintype.equivFinOfCardEq hZ_card).symm
  let Fib (Q : ℙ E (canonicalAssociatedRankCode b)) :=
    {x : blockHammingSupport c // canonicalSimplexProjMap hG b hc x = Q}
  have eFib (Q : ℙ E (canonicalAssociatedRankCode b)) :
      Fin (Nat.card E ^ (k - s)) ≃ Fib Q := by
    let _ : Fintype (Fib Q) := Fintype.ofFinite _
    refine (Fintype.equivFinOfCardEq ?_).symm
    rw [← Nat.card_eq_fintype_card, ← Set.ncard_univ,
      ← Set.ncard_image_of_injective _
        (Subtype.val_injective (p := fun x ↦ canonicalSimplexProjMap hG b hc x = Q))]
    have himg : Subtype.val '' (Set.univ : Set (Fib Q)) =
        {x : blockHammingSupport c | canonicalSimplexProjMap hG b hc x = Q} := by ext x; simp [Fib]
    rw [himg, hcards.2 Q]
  let eSupp : (Fin (Nat.card E ^ (k - s)) × ℙ E (canonicalAssociatedRankCode b)) ≃
      blockHammingSupport c :=
    (Equiv.prodComm _ _).trans ((Equiv.sigmaEquivProd _ _).symm.trans
      ((Equiv.sigmaCongrRight eFib).trans
        (Equiv.sigmaFiberEquiv (canonicalSimplexProjMap hG b hc))))
  let eSplit : Z ⊕ blockHammingSupport c ≃ Fin (simplexBlockCount E k) :=
    { toFun := Sum.elim Subtype.val Subtype.val
      invFun := fun i ↦ if hi : c i = 0 then Sum.inl ⟨i, hi⟩ else Sum.inr ⟨i, hi⟩
      left_inv := by
        rintro (⟨i, hi⟩ | ⟨i, hi⟩); · simp [hi]
        · have hne : ¬ c i = 0 := hi; simp [hne]
      right_inv := fun i ↦ by by_cases hi : c i = 0 <;> simp [hi] }
  refine ⟨(Equiv.sumCongr eZ eSupp).trans eSplit, fun z ↦ ?_, fun m Q ↦ ?_⟩
  · change vecBlockSupport F (c (eZ z).1) = ⊥
    exact (Submodule.finrank_eq_zero (R := F)).mp
      (by rw [finrank_vecBlockSupport, (eZ z).2, vecRank_zero])
  · let x : Fib Q := eFib Q m
    change vecBlockSupport F (c x.1.1) = vecBlockSupport F Q.rep.1
    obtain ⟨u, hu⟩ := (Projectivization.mk_eq_mk_iff E _ _ _ _).mp
      (x.2.trans (Projectivization.mk_rep Q).symm)
    have hval : c x.1.1 = (u : E) • Q.rep.1 := by
      simpa [Units.smul_def] using congrArg Subtype.val hu.symm
    rw [hval, vecBlockSupport_smul u.ne_zero]

/-- Grouping nonzero vectors of any $E$-subspace $D \le E^n$ into $E^\times$-lines yields
$\sum_{x \in D} \mathrm{rk}_F(x) = (|E| - 1) \sum_{[x] \in \mathbb{P}(D)} \mathrm{rk}_F(x)$. -/
theorem sum_vecRank_submodule_eq_mul_proj (F : Type*) {E : Type*} [Field F] [Field E] [Finite E]
    [Algebra F E] {n : ℕ} (D : Submodule E (Fin n → E)) [Fintype D] [Fintype (ℙ E D)] :
    ∑ x : D, vecRank F x.1 = (Nat.card E - 1) * ∑ P : ℙ E D, vecRank F P.rep.1 := by
  classical
  cases nonempty_fintype E
  let nz : Finset D := Finset.univ.filter fun x : D ↦ x ≠ 0
  have hsum_nz : ∑ x : D, vecRank F x.1 = ∑ x ∈ nz, vecRank F x.1 := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : D ↦ x ≠ 0)]
    have h0 : ∑ x ∈ Finset.univ.filter (fun x : D ↦ ¬ x ≠ 0), vecRank F x.1 = 0 :=
      Finset.sum_eq_zero fun x hx ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hx
        rw [hx, Submodule.coe_zero, vecRank_zero]
    rw [h0, add_zero]
  rw [hsum_nz]
  let lineFib (P : ℙ E D) : Finset D :=
    nz.filter fun x : D ↦ ∃ h : x ≠ 0, Projectivization.mk E x h = P
  have hdisj : ∀ P₁ ∈ (Finset.univ : Finset (ℙ E D)), ∀ P₂ ∈ (Finset.univ : Finset (ℙ E D)),
      P₁ ≠ P₂ → Disjoint (lineFib P₁) (lineFib P₂) := fun P₁ _ P₂ _ hne ↦
    Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
      simp only [lineFib, Finset.mem_filter] at hx1 hx2; exact hne (hx1.2.2.symm.trans hx2.2.2)
  have hunion : nz = Finset.univ.biUnion lineFib := by
    ext x; simp only [nz, lineFib, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
    exact ⟨fun hx ↦ ⟨Projectivization.mk E x hx, hx, hx, rfl⟩, fun ⟨_, hx, _⟩ ↦ hx⟩
  rw [hunion, Finset.sum_biUnion hdisj, Finset.mul_sum]
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  have hconst : ∀ x ∈ lineFib P, vecRank F x.1 = vecRank F P.rep.1 := fun x hx ↦ by
    simp only [lineFib, Finset.mem_filter] at hx; obtain ⟨_, _, hmk⟩ := hx
    obtain ⟨u, hu⟩ := (Projectivization.mk_eq_mk_iff E _ _ _ _).mp
      (hmk.trans (Projectivization.mk_rep P).symm)
    have hval : x.1 = (u : E) • P.rep.1 := by
      simpa [Units.smul_def] using congrArg Subtype.val hu.symm
    rw [hval, vecRank_smul u.ne_zero]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]; congr 1
  have hmem_fib (u : Eˣ) : u • P.rep ∈ lineFib P := by
    have hne : u • P.rep ≠ 0 := fun h ↦ P.rep_ne_zero ((smul_eq_zero.mp
      (Units.smul_def u P.rep ▸ h)).resolve_left u.ne_zero)
    simp only [lineFib, nz, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hne, hne, ((Projectivization.mk_eq_mk_iff E (u • P.rep) P.rep hne P.rep_ne_zero).mpr
      ⟨u, rfl⟩).trans (Projectivization.mk_rep P)⟩
  let eU : Eˣ ≃ {x : D // x ∈ lineFib P} :=
    { toFun := fun u ↦ ⟨u • P.rep, hmem_fib u⟩
      invFun := fun ⟨x, hx⟩ ↦ by
        simp only [lineFib, Finset.mem_filter] at hx
        exact ((Projectivization.mk_eq_mk_iff E x P.rep hx.2.1 P.rep_ne_zero).mp
          (hx.2.2.trans (Projectivization.mk_rep P).symm)).choose
      left_inv := fun u ↦ by
        dsimp only
        set hpr := ((Projectivization.mk_eq_mk_iff E (u • P.rep) P.rep _ P.rep_ne_zero).mp
          ((hmem_fib u |> Finset.mem_filter.mp).2.2.trans (Projectivization.mk_rep P).symm))
        have hdiff : ((hpr.choose : E) - (u : E)) • P.rep = 0 := by
          rw [sub_smul, ← Units.smul_def, ← Units.smul_def, hpr.choose_spec, sub_self]
        exact Units.ext (sub_eq_zero.mp ((smul_eq_zero.mp hdiff).resolve_right P.rep_ne_zero))
      right_inv := fun ⟨x, hx⟩ ↦ Subtype.ext (by
        simp only [lineFib, Finset.mem_filter] at hx
        exact ((Projectivization.mk_eq_mk_iff E x P.rep hx.2.1 P.rep_ne_zero).mp
          (hx.2.2.trans (Projectivization.mk_rep P).symm)).choose_spec) }
  rw [← Fintype.card_coe, ← Fintype.card_congr eU, ← Nat.card_eq_fintype_card, Nat.card_units]

/-- Exact divisibility $(|E| - 1) \mid \sum_{x \in D} \mathrm{rk}_F(x)$ for any $E$-subspace
$D \le E^n$. -/
theorem dvd_sum_vecRank_submodule (F : Type*) {E : Type*} [Field F] [Field E] [Finite E]
    [Algebra F E] {n : ℕ} (D : Submodule E (Fin n → E)) [Fintype D] :
    (Nat.card E - 1) ∣ ∑ x : D, vecRank F x.1 := by
  let _ : Fintype (ℙ E D) := Fintype.ofFinite _
  rw [sum_vecRank_submodule_eq_mul_proj F D]; exact dvd_mul_right _ _

end Theorem68
end Papers.arxiv_2112_04989
