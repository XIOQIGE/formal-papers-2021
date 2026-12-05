module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claudemir Fidelis, Plamen Koshlukov,
   "Z-graded identities of the Lie algebras U_1 in characteristic 2", arXiv:2112.15048,
   https://arxiv.org/abs/2112.15048, DOI: https://doi.org/10.1017/s0305004122000123. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2112_15048.BasisDefs
public import Papers.arxiv_2112_15048.WittDerivations
public import TauCeti.Algebra.Lie.Heisenberg.Basic

/-!
# Independence of $\mathbb{Z}$-Graded Identities and Non-Existence of Finite Bases

This module formalizes the independence arguments and non-finite-basis results for the
$\mathbb{Z}$-graded polynomial identities of the Witt Lie algebras
$U_1 = \mathrm{Der}(K[t, t^{-1}])$ and $W_1 = \mathrm{Der}(K[t])$ over any field $K$ of
characteristic $2$:

1. **$\mathbb{Z}$-graded Heisenberg Lie algebras (`heisenbergPairGrade`)**: For arbitrary integers
   $r, s \in \mathbb{Z}$, we equip the 3-dimensional strictly upper triangular matrix Lie algebra
   $H = UT(3, R)$ (`TauCeti.heisenberg R`) with the internal $\mathbb{Z}$-grading assigning
   $\deg(E_{12}) = r$, $\deg(E_{23}) = s$, and $\deg(E_{13}) = r + s$. Whenever $r \le s$, this
   algebra satisfies every ordered commutator identity $[x_1^u, x_2^v]$ with $u \le v$ and
   $(r, s) \neq (u, v)$, as well as every single-variable identity $x_k^c$ with
   $c \notin \{r, s, r + s\}$, while violating $[x_1^r, x_2^s]$.
2. **1-dimensional $\mathbb{Z}$-graded abelian Lie algebras (`oneDimAbelianGrade`)**: Realizing
   the 1-dimensional abelian Lie algebra over $R$ as `LieAlgebra.center R (TauCeti.heisenberg R)`
   concentrated in a single degree $d \in \mathbb{Z}$ yields an internal $\mathbb{Z}$-graded Lie
   algebra satisfying all commutator identities and all $x_k^c$ with $c \neq d$, while violating
   $x_k^d$.
3. **Independence of minimal basis families**: Using these two families of test algebras, we
   establish the independence of `u1MinimalBasisSet R`, `w1DegLeNegTwoSet R`, and the repaired
   minimal basis `w1MinimalBasisSet R` over every nontrivial commutative ring `R`.
4. **Counterexample to the literal $W_1$ basis and non-finite-basis theorems**: We prove that
   $[x_1^{-1}, x_2^1] \notin \langle \text{w1PaperMinimalBasisSet} \rangle_{\mathbb{Z}}$, so the
   literal $0 \le a \le b$ set is neither a basis nor a minimal basis for $T_{\mathbb{Z}}(W_1)$
   over any characteristic-$2$ field $K$. Finally, we prove unconditionally over every field $K$
   of characteristic $2$ (finite or infinite) that neither $T_{\mathbb{Z}}(U_1)$ nor
   $T_{\mathbb{Z}}(W_1)$ admits a finite basis.

## Main declarations

All declarations live in `namespace Papers.arxiv_2112_15048`:

* `heisenbergPairGrade`, `heisenbergPairGrade_def`, `mem_heisenbergPairGrade_iff`,
  `isInternal_heisenbergPairGrade`, `instGradedLieAlgebraHeisenbergPairGrade`: unified
  $\mathbb{Z}$-grading on `TauCeti.heisenberg R` and its identity separation lemmas.
* `oneDimAbelianGrade`, `oneDimAbelianGrade_def`, `isInternal_oneDimAbelianGrade`,
  `instGradedLieAlgebraOneDimAbelianGrade`: 1-dimensional abelian $\mathbb{Z}$-graded Lie algebra
  concentrated in degree $d$.
* `sameParityComm_not_mem_tzIdealClosure_other`, `isIndependentZGradedSet_u1MinimalBasisSet`:
  non-consequence of $f_{r,s}$ from other ordered commutators and independence of
  `u1MinimalBasisSet R`.
* `xGen_not_mem_tzIdealClosure_u1BasisSet_union_other`,
  `isIndependentZGradedSet_w1DegLeNegTwoSet`, `isIndependentZGradedSet_w1MinimalBasisSet`:
  separation of single-variable identities and independence of `w1DegLeNegTwoSet R` and
  `w1MinimalBasisSet R`.
* `sameParityComm_mem_zGradedIdentities_polyWitt`: characteristic-$2$ vanishing of same-parity
  commutators on $W_1$.
* `sameParityComm_neg_one_one_not_mem_tzIdealClosure_w1PaperMinimalBasisSet`,
  `not_isBasisOfTZIdeal_w1PaperMinimalBasisSet_polyWitt`,
  `not_isMinimalBasisOfTZIdeal_w1PaperMinimalBasisSet_polyWitt`: counterexample showing that the
  literal $0 \le a \le b$ set omits $[x_1^{-1}, x_2^1] \in T_{\mathbb{Z}}(W_1)$.
* `not_finite_basis_zGradedIdentities_laurentWitt`,
  `not_finite_basis_zGradedIdentities_polyWitt`: neither $T_{\mathbb{Z}}(U_1)$ nor
  $T_{\mathbb{Z}}(W_1)$ admits a finite basis over any field of characteristic $2$.

## Source correspondence

In Section 4 (`Independence of graded identities`) of `arXiv:2112.15048`:

* Lines 248–261 (first lemma and $UT(3, K)$ construction): `heisenbergPairGrade`,
  `isInternal_heisenbergPairGrade`, `instGradedLieAlgebraHeisenbergPairGrade`, and
  `sameParityComm_not_mem_tzIdealClosure_other` (generalized to arbitrary $r \le s$ over any
  nontrivial commutative ring).
* Lines 265–267 (first corollary): `isIndependentZGradedSet_u1MinimalBasisSet`.
* Lines 281–290 (second lemma, 1-dimensional abelian Lie algebra, and second corollary):
  `oneDimAbelianGrade`, `xGen_not_mem_tzIdealClosure_u1BasisSet_union_other`, and
  `isIndependentZGradedSet_w1DegLeNegTwoSet`.
* Lines 292–295 (second theorem): repaired independence `isIndependentZGradedSet_w1MinimalBasisSet`
  and counterexamples `sameParityComm_neg_one_one_not_mem_tzIdealClosure_w1PaperMinimalBasisSet`,
  `not_isBasisOfTZIdeal_w1PaperMinimalBasisSet_polyWitt`,
  `not_isMinimalBasisOfTZIdeal_w1PaperMinimalBasisSet_polyWitt`.
* Lines 298–300 (final corollary): `not_finite_basis_zGradedIdentities_laurentWitt` and
  `not_finite_basis_zGradedIdentities_polyWitt`.

## Formalization Notes

The literal $0 \le a \le b$ generating set `w1PaperMinimalBasisSet` in Section 4 omits the odd
commutators $[x_1^{-1}, x_2^{2k+1}]$ ($k \ge 0$); in particular $[x_1^{-1}, x_2^1]$ belongs to
$T_{\mathbb{Z}}(W_1)$ over every characteristic-$2$ field yet does not lie in
`tzIdealClosure K (w1PaperMinimalBasisSet K)`. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2112_15048

/-! ### 1. The $\mathbb{Z}$-graded Heisenberg Lie algebra $UT(3, R)$ -/

section HeisenbergGrading

/-- Unified $\mathbb{Z}$-grading on the 3-dimensional Heisenberg Lie algebra `TauCeti.heisenberg R`
assigning degrees `r`, `s`, and `r + s` to the standard matrix units `E_{12}`, `E_{23}`, and
`E_{13}` respectively. -/
noncomputable def heisenbergPairGrade (R : Type*) [CommRing R] (r s k : ℤ) :
    Submodule R (TauCeti.heisenberg R) :=
  (if k = r then R ∙ TauCeti.heisenbergX R else ⊥) ⊔
    (if k = s then R ∙ TauCeti.heisenbergY R else ⊥) ⊔
    (if k = r + s then R ∙ TauCeti.heisenbergZ R else ⊥)

/-- Definitional unfolding of `heisenbergPairGrade R r s k`. -/
theorem heisenbergPairGrade_def (R : Type*) [CommRing R] (r s k : ℤ) :
    heisenbergPairGrade R r s k =
      (if k = r then R ∙ TauCeti.heisenbergX R else ⊥) ⊔
        (if k = s then R ∙ TauCeti.heisenbergY R else ⊥) ⊔
        (if k = r + s then R ∙ TauCeti.heisenbergZ R else ⊥) := by
  rw [heisenbergPairGrade]

/-- Coordinate characterization of membership in `heisenbergPairGrade R r s k`: a strictly upper
triangular matrix `A` lies in degree `k` if and only if each superdiagonal entry vanishes whenever
its assigned degree differs from `k`. -/
@[simp, grind =]
theorem mem_heisenbergPairGrade_iff {R : Type*} [CommRing R] {r s k : ℤ}
    {A : TauCeti.heisenberg R} :
    A ∈ heisenbergPairGrade R r s k ↔
      (k ≠ r → (A : Matrix (Fin 3) (Fin 3) R) 0 1 = 0) ∧
      (k ≠ s → (A : Matrix (Fin 3) (Fin 3) R) 1 2 = 0) ∧
      (k ≠ r + s → (A : Matrix (Fin 3) (Fin 3) R) 0 2 = 0) := by
  rw [heisenbergPairGrade_def]
  constructor
  · intro hA
    rw [Submodule.mem_sup] at hA
    rcases hA with ⟨u, hu, z, hz, rfl⟩
    rw [Submodule.mem_sup] at hu
    rcases hu with ⟨x, hx, y, hy, rfl⟩
    have hx_entry : (k ≠ r → (x : Matrix (Fin 3) (Fin 3) R) 0 1 = 0) ∧
        (x : Matrix (Fin 3) (Fin 3) R) 1 2 = 0 ∧ (x : Matrix (Fin 3) (Fin 3) R) 0 2 = 0 := by
      split_ifs at hx with hkr
      · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
        simp [TauCeti.coe_heisenbergX, Matrix.single, hkr]
      · rw [Submodule.mem_bot] at hx
        subst hx
        simp
    have hy_entry : (y : Matrix (Fin 3) (Fin 3) R) 0 1 = 0 ∧
        (k ≠ s → (y : Matrix (Fin 3) (Fin 3) R) 1 2 = 0) ∧
        (y : Matrix (Fin 3) (Fin 3) R) 0 2 = 0 := by
      split_ifs at hy with hks
      · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
        simp [TauCeti.coe_heisenbergY, Matrix.single, hks]
      · rw [Submodule.mem_bot] at hy
        subst hy
        simp
    have hz_entry : (z : Matrix (Fin 3) (Fin 3) R) 0 1 = 0 ∧
        (z : Matrix (Fin 3) (Fin 3) R) 1 2 = 0 ∧
        (k ≠ r + s → (z : Matrix (Fin 3) (Fin 3) R) 0 2 = 0) := by
      split_ifs at hz with hkrs
      · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
        simp [TauCeti.coe_heisenbergZ, Matrix.single, hkrs]
      · rw [Submodule.mem_bot] at hz
        subst hz
        simp
    refine ⟨fun hkr ↦ ?_, fun hks ↦ ?_, fun hkrs ↦ ?_⟩
    · simp [hx_entry.1 hkr, hy_entry.1, hz_entry.1]
    · simp [hx_entry.2.1, hy_entry.2.1 hks, hz_entry.2.1]
    · simp [hx_entry.2.2, hy_entry.2.2, hz_entry.2.2 hkrs]
  · rintro ⟨h01, h12, h02⟩
    rw [TauCeti.eq_smul_heisenbergX_add_smul_heisenbergY_add_smul_heisenbergZ A]
    have hx : (A : Matrix (Fin 3) (Fin 3) R) 0 1 • TauCeti.heisenbergX R ∈
        if k = r then R ∙ TauCeti.heisenbergX R else ⊥ := by
      split_ifs with hkr
      · exact Submodule.mem_span_singleton.mpr ⟨_, rfl⟩
      · simp [h01 hkr]
    have hy : (A : Matrix (Fin 3) (Fin 3) R) 1 2 • TauCeti.heisenbergY R ∈
        if k = s then R ∙ TauCeti.heisenbergY R else ⊥ := by
      split_ifs with hks
      · exact Submodule.mem_span_singleton.mpr ⟨_, rfl⟩
      · simp [h12 hks]
    have hz : (A : Matrix (Fin 3) (Fin 3) R) 0 2 • TauCeti.heisenbergZ R ∈
        if k = r + s then R ∙ TauCeti.heisenbergZ R else ⊥ := by
      split_ifs with hkrs
      · exact Submodule.mem_span_singleton.mpr ⟨_, rfl⟩
      · simp [h02 hkrs]
    exact Submodule.add_mem_sup (Submodule.add_mem_sup hx hy) hz

/-- The generator `TauCeti.heisenbergX R` lies in `heisenbergPairGrade R r s r`. -/
theorem heisenbergX_mem_heisenbergPairGrade (R : Type*) [CommRing R] (r s : ℤ) :
    TauCeti.heisenbergX R ∈ heisenbergPairGrade R r s r := by
  simp [TauCeti.coe_heisenbergX, Matrix.single]

/-- The generator `TauCeti.heisenbergY R` lies in `heisenbergPairGrade R r s s`. -/
theorem heisenbergY_mem_heisenbergPairGrade (R : Type*) [CommRing R] (r s : ℤ) :
    TauCeti.heisenbergY R ∈ heisenbergPairGrade R r s s := by
  simp [TauCeti.coe_heisenbergY, Matrix.single]

/-- The central generator `TauCeti.heisenbergZ R` lies in `heisenbergPairGrade R r s (r + s)`. -/
theorem heisenbergZ_mem_heisenbergPairGrade (R : Type*) [CommRing R] (r s : ℤ) :
    TauCeti.heisenbergZ R ∈ heisenbergPairGrade R r s (r + s) := by
  simp [TauCeti.coe_heisenbergZ, Matrix.single]

/-- Outside `{r, s, r + s}`, every homogeneous component `heisenbergPairGrade R r s k` is `⊥`. -/
theorem heisenbergPairGrade_eq_bot_of_ne {R : Type*} [CommRing R] {r s k : ℤ}
    (hr : k ≠ r) (hs : k ≠ s) (hrs : k ≠ r + s) :
    heisenbergPairGrade R r s k = ⊥ := by
  simp [heisenbergPairGrade_def, hr, hs, hrs]

/-- The $\mathbb{Z}$-indexed family `heisenbergPairGrade R r s` forms an internal direct sum
decomposition of `TauCeti.heisenberg R`. -/
theorem isInternal_heisenbergPairGrade (R : Type*) [CommRing R] (r s : ℤ) :
    DirectSum.IsInternal (heisenbergPairGrade R r s) := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  refine ⟨?_, ?_⟩
  · rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
    intro t v hv hsum i hi
    have hcoeff : ∀ (a b : Fin 3) (d : ℤ),
        (∀ j ∈ t, j ≠ d → (v j : Matrix (Fin 3) (Fin 3) R) a b = 0) →
        (v i : Matrix (Fin 3) (Fin 3) R) a b = 0 := by
      intro a b d hd
      by_cases hid : i = d
      · subst hid
        have hsum_ab := congrArg (fun A : TauCeti.heisenberg R ↦
          (A : Matrix (Fin 3) (Fin 3) R) a b) hsum
        rw [ZeroMemClass.coe_zero, Matrix.zero_apply, AddSubmonoidClass.coe_finsetSum,
          Matrix.sum_apply, Finset.sum_eq_single i] at hsum_ab
        · exact hsum_ab
        · intro j hj hji
          exact hd j hj hji
        · intro hnot
          exact absurd hi hnot
      · exact hd i hi hid
    have h01 : (v i : Matrix (Fin 3) (Fin 3) R) 0 1 = 0 :=
      hcoeff 0 1 r fun j hj hne ↦ (mem_heisenbergPairGrade_iff.mp (hv j hj)).1 hne
    have h12 : (v i : Matrix (Fin 3) (Fin 3) R) 1 2 = 0 :=
      hcoeff 1 2 s fun j hj hne ↦ (mem_heisenbergPairGrade_iff.mp (hv j hj)).2.1 hne
    have h02 : (v i : Matrix (Fin 3) (Fin 3) R) 0 2 = 0 :=
      hcoeff 0 2 (r + s) fun j hj hne ↦ (mem_heisenbergPairGrade_iff.mp (hv j hj)).2.2 hne
    rw [TauCeti.eq_smul_heisenbergX_add_smul_heisenbergY_add_smul_heisenbergZ (v i), h01, h12, h02]
    simp
  · rw [eq_top_iff]
    intro A _
    rw [TauCeti.eq_smul_heisenbergX_add_smul_heisenbergY_add_smul_heisenbergZ A]
    refine add_mem (add_mem ?_ ?_) ?_
    · exact Submodule.mem_iSup_of_mem r
        (Submodule.smul_mem _ _ (heisenbergX_mem_heisenbergPairGrade R r s))
    · exact Submodule.mem_iSup_of_mem s
        (Submodule.smul_mem _ _ (heisenbergY_mem_heisenbergPairGrade R r s))
    · exact Submodule.mem_iSup_of_mem (r + s)
        (Submodule.smul_mem _ _ (heisenbergZ_mem_heisenbergPairGrade R r s))

/-- In `heisenbergPairGrade R r s`, the Lie bracket of homogeneous elements of degrees `u` and `v`
vanishes unless `{u, v} = {r, s}` as an unordered pair. -/
theorem lie_eq_zero_of_mem_heisenbergPairGrade {R : Type*} [CommRing R] {r s u v : ℤ}
    {A B : TauCeti.heisenberg R}
    (hA : A ∈ heisenbergPairGrade R r s u) (hB : B ∈ heisenbergPairGrade R r s v)
    (h1 : ¬ (u = r ∧ v = s)) (h2 : ¬ (u = s ∧ v = r)) :
    ⁅A, B⁆ = 0 := by
  rw [TauCeti.lie_eq_smul_heisenbergZ]
  have hA' := mem_heisenbergPairGrade_iff.mp hA
  have hB' := mem_heisenbergPairGrade_iff.mp hB
  have hAB : (A : Matrix (Fin 3) (Fin 3) R) 0 1 * (B : Matrix (Fin 3) (Fin 3) R) 1 2 = 0 := by
    by_cases hur : u = r
    · have hvs : v ≠ s := fun hvs ↦ h1 ⟨hur, hvs⟩
      rw [hB'.2.1 hvs, mul_zero]
    · rw [hA'.1 hur, zero_mul]
  have hBA : (B : Matrix (Fin 3) (Fin 3) R) 0 1 * (A : Matrix (Fin 3) (Fin 3) R) 1 2 = 0 := by
    by_cases hvr : v = r
    · have hus : u ≠ s := fun hus ↦ h2 ⟨hus, hvr⟩
      rw [hA'.2.1 hus, mul_zero]
    · rw [hB'.1 hvr, zero_mul]
  rw [hAB, hBA, sub_self, zero_smul]

/-- Internal $\mathbb{Z}$-graded Lie algebra instance on `TauCeti.heisenberg R` via
`heisenbergPairGrade R r s`. -/
noncomputable scoped instance instGradedLieAlgebraHeisenbergPairGrade {R : Type*} [CommRing R]
    (r s : ℤ) : GradedLieAlgebra (heisenbergPairGrade R r s) :=
  { (isInternal_heisenbergPairGrade R r s).chooseDecomposition with
    bracket_mem := by
      intro u v A B hA hB
      rw [vadd_eq_add]
      by_cases h1 : u = r ∧ v = s
      · rcases h1 with ⟨rfl, rfl⟩
        rw [TauCeti.lie_eq_smul_heisenbergZ]
        exact Submodule.smul_mem _ _ (heisenbergZ_mem_heisenbergPairGrade R u v)
      · by_cases h2 : u = s ∧ v = r
        · rcases h2 with ⟨rfl, rfl⟩
          rw [TauCeti.lie_eq_smul_heisenbergZ, add_comm]
          exact Submodule.smul_mem _ _ (heisenbergZ_mem_heisenbergPairGrade R v u)
        · rw [lie_eq_zero_of_mem_heisenbergPairGrade hA hB h1 h2]
          exact Submodule.zero_mem _ }

/-- Whenever `r ≤ s`, `u ≤ v`, and `(r, s) ≠ (u, v)`, the commutator `[x_1^u, x_2^v]` is a
$\mathbb{Z}$-graded identity of `heisenbergPairGrade R r s`. -/
theorem sameParityComm_mem_zGradedIdentities_heisenbergPairGrade {R : Type*} [CommRing R]
    {r s u v : ℤ} (hrs : r ≤ s) (huv : u ≤ v) (hne : (r, s) ≠ (u, v)) :
    sameParityComm R u v ∈ zGradedIdentities R (heisenbergPairGrade R r s) := by
  intro ψ hψ
  rw [sameParityComm_def, LieHom.map_lie, evalGradedSubst_xGen, evalGradedSubst_xGen]
  have h1 : ¬ (u = r ∧ v = s) := fun ⟨hu, hv⟩ ↦ hne (Prod.ext hu.symm hv.symm)
  have h2 : ¬ (u = s ∧ v = r) := fun ⟨hu, hv⟩ ↦ by
    have hr_eq : r = s := by omega
    exact hne (Prod.ext (by omega) (by omega))
  exact lie_eq_zero_of_mem_heisenbergPairGrade (hψ (1, u)) (hψ (2, v)) h1 h2

/-- Over any nontrivial commutative ring, `[x_1^r, x_2^s]` is not a $\mathbb{Z}$-graded identity
of `heisenbergPairGrade R r s`. -/
theorem sameParityComm_not_mem_zGradedIdentities_heisenbergPairGrade {R : Type*} [CommRing R]
    [Nontrivial R] (r s : ℤ) :
    sameParityComm R r s ∉ zGradedIdentities R (heisenbergPairGrade R r s) := by
  classical
  intro hmem
  let ψ : GradedVar → TauCeti.heisenberg R := fun v ↦
    if v = (1, r) then TauCeti.heisenbergX R
    else if v = (2, s) then TauCeti.heisenbergY R
    else 0
  have hψ : IsAdmissibleSubst (heisenbergPairGrade R r s) ψ := fun v ↦ by
    by_cases hv1 : v = (1, r)
    · subst hv1
      simp [ψ]
    · by_cases hv2 : v = (2, s)
      · subst hv2
        simp [ψ, hv1]
      · simp [ψ, hv1, hv2]
  have heval := hmem ψ hψ
  have hne : ((2 : ℕ), s) ≠ ((1 : ℕ), r) := by simp
  rw [sameParityComm_def, LieHom.map_lie, evalGradedSubst_xGen, evalGradedSubst_xGen] at heval
  simp only [ψ, ite_true, hne, ite_false, TauCeti.lie_heisenbergX_heisenbergY] at heval
  exact TauCeti.heisenbergZ_ne_zero heval

/-- Every single-variable polynomial `x_k^c` with `c ∉ {r, s, r + s}` is a $\mathbb{Z}$-graded
identity of `heisenbergPairGrade R r s`. -/
theorem xGen_mem_zGradedIdentities_heisenbergPairGrade {R : Type*} [CommRing R] {r s c : ℤ}
    (k : ℕ) (hr : c ≠ r) (hs : c ≠ s) (hrs : c ≠ r + s) :
    xGen R k c ∈ zGradedIdentities R (heisenbergPairGrade R r s) := by
  intro ψ hψ
  rw [evalGradedSubst_xGen]
  have hmem : ψ (k, c) ∈ (⊥ : Submodule R (TauCeti.heisenberg R)) := by
    rw [← heisenbergPairGrade_eq_bot_of_ne hr hs hrs]
    exact hψ (k, c)
  exact (Submodule.mem_bot R).mp hmem

end HeisenbergGrading

/-! ### 2. The 1-dimensional $\mathbb{Z}$-graded abelian Lie algebra -/

section OneDimAbelianGrading

/-- The 1-dimensional $\mathbb{Z}$-graded abelian Lie algebra over `R` concentrated in degree `d`,
realized on the canonical center `LieAlgebra.center R (TauCeti.heisenberg R)`. -/
def oneDimAbelianGrade (R : Type*) [CommRing R] (d k : ℤ) :
    Submodule R (LieAlgebra.center R (TauCeti.heisenberg R)) :=
  if k = d then ⊤ else ⊥

/-- Definitional unfolding of `oneDimAbelianGrade R d k`. -/
theorem oneDimAbelianGrade_def (R : Type*) [CommRing R] (d k : ℤ) :
    oneDimAbelianGrade R d k = if k = d then ⊤ else ⊥ := by
  rw [oneDimAbelianGrade]

/-- In degree `d`, `oneDimAbelianGrade R d d` is the full 1-dimensional abelian Lie algebra. -/
@[simp, grind =]
theorem oneDimAbelianGrade_self (R : Type*) [CommRing R] (d : ℤ) :
    oneDimAbelianGrade R d d = ⊤ := by
  rw [oneDimAbelianGrade_def, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]

/-- Outside degree `d`, `oneDimAbelianGrade R d k` is trivial. -/
@[simp, grind =]
theorem oneDimAbelianGrade_of_ne {R : Type*} [CommRing R] {d k : ℤ} (hk : k ≠ d) :
    oneDimAbelianGrade R d k = ⊥ := by
  rw [oneDimAbelianGrade_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hk)]

private lemma lie_eq_zero_center_heisenberg {R : Type*} [CommRing R]
    (x y : LieAlgebra.center R (TauCeti.heisenberg R)) : ⁅x, y⁆ = 0 :=
  Subtype.ext
    ((LieModule.mem_maxTrivSubmodule R (TauCeti.heisenberg R) (TauCeti.heisenberg R) y.1).mp
      y.2 x.1)

/-- `oneDimAbelianGrade R d` forms an internal direct sum decomposition of
`LieAlgebra.center R (TauCeti.heisenberg R)`. -/
theorem isInternal_oneDimAbelianGrade (R : Type*) [CommRing R] (d : ℤ) :
    DirectSum.IsInternal (oneDimAbelianGrade R d) := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  refine ⟨fun k ↦ ?_, top_unique (le_iSup_of_le d (by simp))⟩
  by_cases hkd : k = d
  · subst hkd
    have hsup : (⨆ (j : ℤ) (_ : j ≠ k), oneDimAbelianGrade R k j) = ⊥ := by
      refine le_antisymm (iSup_le fun j ↦ iSup_le fun hjk ↦ ?_) bot_le
      rw [oneDimAbelianGrade_of_ne hjk]
    rw [hsup]
    exact disjoint_bot_right
  · rw [oneDimAbelianGrade_of_ne hkd]
    exact disjoint_bot_left

/-- Internal $\mathbb{Z}$-graded Lie algebra instance on
`LieAlgebra.center R (TauCeti.heisenberg R)` via `oneDimAbelianGrade R d`. -/
noncomputable scoped instance instGradedLieAlgebraOneDimAbelianGrade {R : Type*} [CommRing R]
    (d : ℤ) : GradedLieAlgebra (oneDimAbelianGrade R d) :=
  { (isInternal_oneDimAbelianGrade R d).chooseDecomposition with
    bracket_mem := by
      intro i j x y _ _
      rw [lie_eq_zero_center_heisenberg]
      exact Submodule.zero_mem _ }

/-- Every commutator `[x_1^a, x_2^b]` vanishes identically on `oneDimAbelianGrade R d`. -/
theorem sameParityComm_mem_zGradedIdentities_oneDimAbelianGrade (R : Type*) [CommRing R]
    (d a b : ℤ) :
    sameParityComm R a b ∈ zGradedIdentities R (oneDimAbelianGrade R d) := by
  intro ψ _
  rw [sameParityComm_def, LieHom.map_lie, evalGradedSubst_xGen, evalGradedSubst_xGen,
    lie_eq_zero_center_heisenberg]

/-- Every generator in `u1BasisSet R` is a $\mathbb{Z}$-graded identity of
`oneDimAbelianGrade R d`. -/
theorem u1BasisSet_subset_zGradedIdentities_oneDimAbelianGrade (R : Type*) [CommRing R] (d : ℤ) :
    u1BasisSet R ⊆ (zGradedIdentities R (oneDimAbelianGrade R d) : Set (FreeZGradedLie R)) := by
  intro f hf
  rcases mem_u1BasisSet_iff.mp hf with ⟨a, b, _, rfl⟩
  exact sameParityComm_mem_zGradedIdentities_oneDimAbelianGrade R d a b

/-- Every variable `x_k^c` with `c ≠ d` is a $\mathbb{Z}$-graded identity of
`oneDimAbelianGrade R d`. -/
theorem xGen_mem_zGradedIdentities_oneDimAbelianGrade_of_ne {R : Type*} [CommRing R] {d c : ℤ}
    (k : ℕ) (hcd : c ≠ d) :
    xGen R k c ∈ zGradedIdentities R (oneDimAbelianGrade R d) := by
  intro ψ hψ
  rw [evalGradedSubst_xGen]
  have hmem : ψ (k, c) ∈ (⊥ : Submodule R (LieAlgebra.center R (TauCeti.heisenberg R))) := by
    rw [← oneDimAbelianGrade_of_ne hcd]
    exact hψ (k, c)
  exact (Submodule.mem_bot R).mp hmem

/-- Over any nontrivial commutative ring, `x_k^d` is not a $\mathbb{Z}$-graded identity of
`oneDimAbelianGrade R d`. -/
theorem xGen_not_mem_zGradedIdentities_oneDimAbelianGrade {R : Type*} [CommRing R] [Nontrivial R]
    (k : ℕ) (d : ℤ) :
    xGen R k d ∉ zGradedIdentities R (oneDimAbelianGrade R d) := by
  intro hmem
  let z₀ : LieAlgebra.center R (TauCeti.heisenberg R) :=
    ⟨TauCeti.heisenbergZ R,
      (LieModule.mem_maxTrivSubmodule R (TauCeti.heisenberg R) (TauCeti.heisenberg R) _).mpr
        fun A ↦ TauCeti.lie_heisenbergZ A⟩
  let ψ : GradedVar → LieAlgebra.center R (TauCeti.heisenberg R) :=
    fun v ↦ if v.2 = d then z₀ else 0
  have hψ : IsAdmissibleSubst (oneDimAbelianGrade R d) ψ := fun v ↦ by
    by_cases hvd : v.2 = d
    · rw [hvd, oneDimAbelianGrade_self]
      trivial
    · simp [ψ, hvd]
  have heval := hmem ψ hψ
  rw [evalGradedSubst_xGen] at heval
  simp only [ψ, ite_true] at heval
  exact TauCeti.heisenbergZ_ne_zero (congrArg Subtype.val heval)

end OneDimAbelianGrading

/-! ### 3. Independence of the generating families for $U_1$ and $W_1$ -/

section Independence

/-- For any integers `r ≤ s`, the graded commutator `[x_1^r, x_2^s]` does not lie in the
$T_{\mathbb{Z}}$-ideal generated by all other ordered commutators `[x_1^u, x_2^v]` (`u ≤ v`,
`(r, s) ≠ (u, v)`). -/
theorem sameParityComm_not_mem_tzIdealClosure_other {R : Type*} [CommRing R] [Nontrivial R]
    {r s : ℤ} (hrs : r ≤ s) :
    sameParityComm R r s ∉
      tzIdealClosure R {f | ∃ u v : ℤ, u ≤ v ∧ (r, s) ≠ (u, v) ∧ f = sameParityComm R u v} := by
  intro hmem
  have hle :
      tzIdealClosure R {f | ∃ u v : ℤ, u ≤ v ∧ (r, s) ≠ (u, v) ∧ f = sameParityComm R u v} ≤
        zGradedIdentities R (heisenbergPairGrade R r s) := by
    rw [tzIdealClosure_le_iff (isTZIdeal_zGradedIdentities R (heisenbergPairGrade R r s))]
    rintro _ ⟨u, v, huv, hne, rfl⟩
    exact sameParityComm_mem_zGradedIdentities_heisenbergPairGrade hrs huv hne
  exact sameParityComm_not_mem_zGradedIdentities_heisenbergPairGrade r s (hle hmem)

/-- The ordered same-parity commutator set `u1MinimalBasisSet R` is an independent set of
$\mathbb{Z}$-graded Lie identities. -/
theorem isIndependentZGradedSet_u1MinimalBasisSet {R : Type*} [CommRing R] [Nontrivial R] :
    IsIndependentZGradedSet R (u1MinimalBasisSet R) := by
  intro f hf hmem
  rcases mem_u1MinimalBasisSet_iff.mp hf with ⟨r, s, hrs, _, rfl⟩
  have hsub :
      u1MinimalBasisSet R \ {sameParityComm R r s} ⊆
        {g | ∃ u v : ℤ, u ≤ v ∧ (r, s) ≠ (u, v) ∧ g = sameParityComm R u v} := by
    rintro g ⟨hg, hne⟩
    rcases mem_u1MinimalBasisSet_iff.mp hg with ⟨u, v, huv, _, rfl⟩
    refine ⟨u, v, huv, ?_, rfl⟩
    intro hp
    rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
    exact hne rfl
  exact sameParityComm_not_mem_tzIdealClosure_other hrs (tzIdealClosure_mono hsub hmem)

/-- For every integer `d`, the single-variable identity `x_1^d` is not a consequence of
`u1BasisSet R` together with all single-variable identities `x_1^c` (`c ≠ d`). -/
theorem xGen_not_mem_tzIdealClosure_u1BasisSet_union_other {R : Type*} [CommRing R] [Nontrivial R]
    (d : ℤ) :
    xGen R 1 d ∉ tzIdealClosure R (u1BasisSet R ∪ {f | ∃ c : ℤ, c ≠ d ∧ f = xGen R 1 c}) := by
  intro hmem
  have hle :
      tzIdealClosure R (u1BasisSet R ∪ {f | ∃ c : ℤ, c ≠ d ∧ f = xGen R 1 c}) ≤
        zGradedIdentities R (oneDimAbelianGrade R d) := by
    rw [tzIdealClosure_le_iff (isTZIdeal_zGradedIdentities R (oneDimAbelianGrade R d))]
    rintro f (hf | ⟨c, hcd, rfl⟩)
    · exact u1BasisSet_subset_zGradedIdentities_oneDimAbelianGrade R d hf
    · exact xGen_mem_zGradedIdentities_oneDimAbelianGrade_of_ne 1 hcd
  exact xGen_not_mem_zGradedIdentities_oneDimAbelianGrade 1 d (hle hmem)

/-- The set `w1DegLeNegTwoSet R = {x_1^d | d ≤ -2}` is an independent set of $\mathbb{Z}$-graded
Lie identities. -/
theorem isIndependentZGradedSet_w1DegLeNegTwoSet {R : Type*} [CommRing R] [Nontrivial R] :
    IsIndependentZGradedSet R (w1DegLeNegTwoSet R) := by
  intro f hf hmem
  rcases mem_w1DegLeNegTwoSet_iff.mp hf with ⟨d, _, rfl⟩
  have hsub :
      w1DegLeNegTwoSet R \ {xGen R 1 d} ⊆
        u1BasisSet R ∪ {g | ∃ c : ℤ, c ≠ d ∧ g = xGen R 1 c} := by
    rintro g ⟨hg, hne⟩
    rcases mem_w1DegLeNegTwoSet_iff.mp hg with ⟨c, _, rfl⟩
    refine Or.inr ⟨c, ?_, rfl⟩
    intro hcd
    subst hcd
    exact hne rfl
  exact xGen_not_mem_tzIdealClosure_u1BasisSet_union_other d (tzIdealClosure_mono hsub hmem)

/-- The repaired minimal basis set `w1MinimalBasisSet R` for $T_{\mathbb{Z}}(W_1)$ is an
independent set of $\mathbb{Z}$-graded Lie identities. -/
theorem isIndependentZGradedSet_w1MinimalBasisSet {R : Type*} [CommRing R] [Nontrivial R] :
    IsIndependentZGradedSet R (w1MinimalBasisSet R) := by
  intro f hf hmem
  rcases mem_w1MinimalBasisSet_iff.mp hf with
      ⟨d, _, rfl⟩ | ⟨r, s, hr, hrs, _, hneg, rfl⟩
  · have hsub :
        w1MinimalBasisSet R \ {xGen R 1 d} ⊆
          u1BasisSet R ∪ {g | ∃ c : ℤ, c ≠ d ∧ g = xGen R 1 c} := by
      rintro g ⟨hg, hne⟩
      rcases mem_w1MinimalBasisSet_iff.mp hg with
          ⟨c, _, rfl⟩ | ⟨u, v, _, _, huv, _, rfl⟩
      · refine Or.inr ⟨c, ?_, rfl⟩
        intro hcd
        subst hcd
        exact hne rfl
      · exact Or.inl (mem_u1BasisSet_iff.mpr ⟨u, v, huv, rfl⟩)
    exact xGen_not_mem_tzIdealClosure_u1BasisSet_union_other d (tzIdealClosure_mono hsub hmem)
  · have hle :
        tzIdealClosure R (w1MinimalBasisSet R \ {sameParityComm R r s}) ≤
          zGradedIdentities R (heisenbergPairGrade R r s) := by
      rw [tzIdealClosure_le_iff (isTZIdeal_zGradedIdentities R (heisenbergPairGrade R r s))]
      rintro g ⟨hg, hne⟩
      rcases mem_w1MinimalBasisSet_iff.mp hg with
          ⟨c, hc, rfl⟩ | ⟨u, v, _, huv, _, _, rfl⟩
      · have hcr : c ≠ r := by omega
        have hcs : c ≠ s := by omega
        have hcrs : c ≠ r + s := by omega
        exact xGen_mem_zGradedIdentities_heisenbergPairGrade 1 hcr hcs hcrs
      · have hpair : (r, s) ≠ (u, v) := by
          intro hp
          rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
          exact hne rfl
        exact sameParityComm_mem_zGradedIdentities_heisenbergPairGrade hrs huv hpair
    exact sameParityComm_not_mem_zGradedIdentities_heisenbergPairGrade r s (hle hmem)

end Independence

/-! ### 4. Counterexample for the literal $W_1$ basis and non-finite-basis theorems -/

section CounterexampleAndNonFiniteBasis

private lemma sameParityComm_mem_zGradedIdentities_laurentWitt_aux {R : Type*} [CommRing R]
    [CharP R 2] {a b : ℤ} (hab : a ≡ b [ZMOD 2]) :
    sameParityComm R a b ∈ zGradedIdentities R (laurentWittGrade R) := by
  intro ψ hψ
  obtain ⟨c₁, hc₁⟩ := mem_laurentWittGrade_iff.mp (hψ (1, a))
  obtain ⟨c₂, hc₂⟩ := mem_laurentWittGrade_iff.mp (hψ (2, b))
  rw [sameParityComm_def, LieHom.map_lie, evalGradedSubst_xGen, evalGradedSubst_xGen, ← hc₁,
    ← hc₂, smul_lie, lie_smul, lie_laurentWittBasisElem_eq_zero_of_modEq hab, smul_zero, smul_zero]

/-- Over any commutative ring of characteristic `2`, every same-parity commutator
`[x_1^a, x_2^b]` (`a ≡ b [ZMOD 2]`) is a $\mathbb{Z}$-graded identity of `PolyWitt R`. -/
theorem sameParityComm_mem_zGradedIdentities_polyWitt {R : Type*} [CommRing R] [CharP R 2]
    {a b : ℤ} (hab : a ≡ b [ZMOD 2]) :
    sameParityComm R a b ∈ zGradedIdentities R (polyWittGrade R) := by
  intro ψ hψ
  obtain ⟨c₁, hc₁⟩ := mem_polyWittGrade_iff.mp (hψ (1, a))
  obtain ⟨c₂, hc₂⟩ := mem_polyWittGrade_iff.mp (hψ (2, b))
  rw [sameParityComm_def, LieHom.map_lie, evalGradedSubst_xGen, evalGradedSubst_xGen, ← hc₁,
    ← hc₂, smul_lie, lie_smul, lie_polyWittBasisElem_eq_zero_of_modEq hab, smul_zero, smul_zero]

/-- The commutator `[x_1^{-1}, x_2^1]` does not lie in the $T_{\mathbb{Z}}$-ideal generated by
`w1PaperMinimalBasisSet R`, as witnessed by the $\mathbb{Z}$-graded Heisenberg algebra
`heisenbergPairGrade R (-1) 1`. -/
theorem sameParityComm_neg_one_one_not_mem_tzIdealClosure_w1PaperMinimalBasisSet {R : Type*}
    [CommRing R] [Nontrivial R] :
    sameParityComm R (-1) 1 ∉ tzIdealClosure R (w1PaperMinimalBasisSet R) := by
  intro hmem
  have hle :
      tzIdealClosure R (w1PaperMinimalBasisSet R) ≤
        zGradedIdentities R (heisenbergPairGrade R (-1) 1) := by
    rw [tzIdealClosure_le_iff (isTZIdeal_zGradedIdentities R (heisenbergPairGrade R (-1) 1))]
    intro g hg
    rcases mem_w1PaperMinimalBasisSet_iff.mp hg with ⟨c, hc, rfl⟩ | ⟨u, v, hu, huv, _, rfl⟩
    · exact xGen_mem_zGradedIdentities_heisenbergPairGrade 1 (by omega) (by omega) (by omega)
    · have hpair : ((-1 : ℤ), (1 : ℤ)) ≠ (u, v) := fun hp ↦ by
        rcases Prod.mk.inj hp with ⟨h1, _⟩
        omega
      exact sameParityComm_mem_zGradedIdentities_heisenbergPairGrade (by omega) huv hpair
  exact sameParityComm_not_mem_zGradedIdentities_heisenbergPairGrade (-1) 1 (hle hmem)

/-- Over any field `K` of characteristic `2`, the set `w1PaperMinimalBasisSet K` (restricting
commutators to `0 ≤ a ≤ b`) is not a basis for `zGradedIdentities K (polyWittGrade K)`. -/
theorem not_isBasisOfTZIdeal_w1PaperMinimalBasisSet_polyWitt {K : Type*} [Field K] [CharP K 2] :
    ¬ IsBasisOfTZIdeal K (w1PaperMinimalBasisSet K)
      (zGradedIdentities K (polyWittGrade K)) := by
  intro hbasis
  have hmem : sameParityComm K (-1) 1 ∈ zGradedIdentities K (polyWittGrade K) :=
    sameParityComm_mem_zGradedIdentities_polyWitt (by decide : (-1 : ℤ) ≡ 1 [ZMOD 2])
  rw [← isBasisOfTZIdeal_iff.mp hbasis] at hmem
  exact sameParityComm_neg_one_one_not_mem_tzIdealClosure_w1PaperMinimalBasisSet hmem

/-- Over any field `K` of characteristic `2`, the set `w1PaperMinimalBasisSet K` is not a minimal
basis for `zGradedIdentities K (polyWittGrade K)`. -/
theorem not_isMinimalBasisOfTZIdeal_w1PaperMinimalBasisSet_polyWitt {K : Type*} [Field K]
    [CharP K 2] :
    ¬ IsMinimalBasisOfTZIdeal K (w1PaperMinimalBasisSet K)
      (zGradedIdentities K (polyWittGrade K)) :=
  fun hmin ↦ not_isBasisOfTZIdeal_w1PaperMinimalBasisSet_polyWitt hmin.1

private lemma evalGradedSubst_zero {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    (f : FreeZGradedLie R) :
    evalGradedSubst R (0 : GradedVar → L) f = 0 := by
  have hzero : evalGradedSubst R (0 : GradedVar → L) = 0 := by
    apply hom_ext_xGen
    intro k d
    simp
  simp [hzero]

private lemma not_finite_basis_of_sameParityComm_mem {K : Type*} [Field K]
    {I : LieIdeal K (FreeZGradedLie K)}
    (hcomm : ∀ r s : ℤ, 0 < r → r < s → r ≡ s [ZMOD 2] → sameParityComm K r s ∈ I)
    {F : Set (FreeZGradedLie K)} (hF : IsBasisOfTZIdeal K F I) :
    ¬ F.Finite := by
  classical
  intro hFfin
  let M : ℤ := ((hFfin.toFinset.biUnion (varSupport K)).sup (fun v ↦ v.2.natAbs) : ℕ) + 1
  let r : ℤ := 2 * M
  let s : ℤ := 2 * M + 2
  have hM : 1 ≤ M := by omega
  have hF_sub :
      F ⊆ (zGradedIdentities K (heisenbergPairGrade K r s) : Set (FreeZGradedLie K)) := by
    intro f hf ψ hψ
    have hvan : ∀ v ∈ varSupport K f, ψ v = (0 : GradedVar → TauCeti.heisenberg K) v := by
      intro v hv
      have hv_mem : v ∈ hFfin.toFinset.biUnion (varSupport K) :=
        Finset.mem_biUnion.mpr ⟨f, hFfin.mem_toFinset.mpr hf, hv⟩
      have hv_le : (v.2.natAbs : ℤ) < M := by
        have hnat : v.2.natAbs ≤
            (hFfin.toFinset.biUnion (varSupport K)).sup (fun w ↦ w.2.natAbs) :=
          Finset.le_sup (f := fun w : GradedVar ↦ w.2.natAbs) hv_mem
        omega
      have hv_deg : v.2 < M := lt_of_le_of_lt Int.le_natAbs hv_le
      have hbot : heisenbergPairGrade K r s v.2 = ⊥ :=
        heisenbergPairGrade_eq_bot_of_ne (by omega) (by omega) (by omega)
      have hmem_bot : ψ v ∈ (⊥ : Submodule K (TauCeti.heisenberg K)) := hbot ▸ hψ v
      exact (Submodule.mem_bot K).mp hmem_bot
    rw [evalGradedSubst_eq_of_eqOn_varSupport hvan, evalGradedSubst_zero]
  have hle : I ≤ zGradedIdentities K (heisenbergPairGrade K r s) := by
    rw [← isBasisOfTZIdeal_iff.mp hF,
      tzIdealClosure_le_iff (isTZIdeal_zGradedIdentities K (heisenbergPairGrade K r s))]
    exact hF_sub
  have hpar : r ≡ s [ZMOD 2] := Int.modEq_iff_dvd.mpr ⟨1, by omega⟩
  exact sameParityComm_not_mem_zGradedIdentities_heisenbergPairGrade r s
    (hle (hcomm r s (by omega) (by omega) hpar))

/-- Over any field `K` of characteristic `2` (finite or infinite), the $T_{\mathbb{Z}}$-ideal of
$\mathbb{Z}$-graded identities of `LaurentWitt K` does not admit a finite basis. -/
theorem not_finite_basis_zGradedIdentities_laurentWitt {K : Type*} [Field K] [CharP K 2]
    {F : Set (FreeZGradedLie K)}
    (hF : IsBasisOfTZIdeal K F (zGradedIdentities K (laurentWittGrade K))) :
    ¬ F.Finite :=
  not_finite_basis_of_sameParityComm_mem
    (fun _ _ _ _ hpar ↦ sameParityComm_mem_zGradedIdentities_laurentWitt_aux hpar) hF

/-- Over any field `K` of characteristic `2` (finite or infinite), the $T_{\mathbb{Z}}$-ideal of
$\mathbb{Z}$-graded identities of `PolyWitt K` does not admit a finite basis. -/
theorem not_finite_basis_zGradedIdentities_polyWitt {K : Type*} [Field K] [CharP K 2]
    {F : Set (FreeZGradedLie K)}
    (hF : IsBasisOfTZIdeal K F (zGradedIdentities K (polyWittGrade K))) :
    ¬ F.Finite :=
  not_finite_basis_of_sameParityComm_mem
    (fun _ _ _ _ hpar ↦ sameParityComm_mem_zGradedIdentities_polyWitt hpar) hF

end CounterexampleAndNonFiniteBasis

end Papers.arxiv_2112_15048
