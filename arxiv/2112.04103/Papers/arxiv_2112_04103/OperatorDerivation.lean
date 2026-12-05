module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dongfang Zhang and Changjing Li, "Nonlinear mixed Jordan triple *-derivations on *-algebras",
arXiv:2112.04103, https://arxiv.org/abs/2112.04103. Original paper copyright (c) 2021 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import PaperLib.RingTheory.TwoSidedIdeal.Prime
public import Mathlib.Algebra.Module.LinearMap.FiniteRange
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Papers.arxiv_2112_04103.Defs

/-!
# Standard Operator Algebras and Inner $*$-Derivations on Infinite-Dimensional Hilbert Spaces

This module formalizes standard operator $*$-algebras on complex Hilbert spaces, proves their
primality and existence of nontrivial orthogonal projections in infinite dimension, establishes
Šemrl's theorem that every additive derivation on a unital standard operator $*$-algebra over an
infinite-dimensional complex Hilbert space is inner (and hence $\mathbb{C}$-linear), and deduces
that every additive $*$-derivation is implemented by a skew-adjoint bounded linear operator
$T \in \mathcal{B}(H)$ satisfying $T + T^* = 0$. Concrete infinite-dimensional Hilbert-space
witnesses are provided on $\ell^2(\mathbb{N}, \mathbb{C})$.

## Main declarations

* `ContinuousLinearMap.IsStandardOperatorAlgebra`: predicate for unital $*$-subalgebras of
  $\mathcal{B}(H)$ containing all bounded finite-rank operators, with
  `ContinuousLinearMap.isStandardOperatorAlgebra_def`,
  `ContinuousLinearMap.isStandardOperatorAlgebra_iff`,
  `ContinuousLinearMap.IsStandardOperatorAlgebra.mem_of_hasFiniteRange`,
  `ContinuousLinearMap.IsStandardOperatorAlgebra.rankOne_mem`, and
  `ContinuousLinearMap.isStandardOperatorAlgebra_top`.
* `ContinuousLinearMap.isPrimeRing_of_isStandardOperatorAlgebra`: every standard operator algebra
  on a nontrivial complex Hilbert space is a prime ring.
* `ContinuousLinearMap.exists_nontrivial_starProjection_of_isStandardOperatorAlgebra`: every
  standard operator algebra on an infinite-dimensional complex Hilbert space contains a
  self-adjoint idempotent projection distinct from $0$ and $1$.
* `ContinuousLinearMap.exists_inner_of_isAdditiveDerivation_of_isStandardOperatorAlgebra`: Šemrl's
  theorem realizing every additive derivation on a standard operator $*$-algebra over an
  infinite-dimensional complex Hilbert space as $a \mapsto a S - S a$ for some
  $S \in \mathcal{B}(H)$.
* `ContinuousLinearMap.isLinear_of_isAdditiveDerivation_of_isStandardOperatorAlgebra`: automatic
  $\mathbb{C}$-linearity of additive derivations on infinite-dimensional standard operator
  $*$-algebras.
* `exists_skewAdjoint_inner_of_isAdditiveStarDerivation_of_isStandardOperatorAlgebra`
  (in `ContinuousLinearMap`): every additive $*$-derivation on an infinite-dimensional standard
  operator $*$-algebra is a $\mathbb{C}$-linear $*$-derivation implemented by $T \in \mathcal{B}(H)$
  with $T + T^* = 0$.
* `ContinuousLinearMap.not_finiteDimensional_lp_nat_complex`,
  `ContinuousLinearMap.isStandardOperatorAlgebra_top_lp_nat_complex`: concrete infinite-dimensional
  witnesses on $\ell^2(\mathbb{N}, \mathbb{C})$.

## Source correspondence

* `main.tex`, Section 3 (lines 462--490): definition of standard
  operator algebras containing $\mathcal{F}(H)$, primality, cited innerness of additive derivations
  on standard operator algebras (Šemrl, *Illinois J. Math.* 35 (1991), 234--240, `\bibitem{p}`),
  automatic $\mathbb{C}$-linearity, and skew-adjoint inner generator $T = S - \frac{1}{2}\lambda I$
  satisfying $T + T^* = 0$ and $\Phi(A) = A T - T A$.

## Formalization Notes

None.
-/

@[expose] public section

open Filter InnerProductSpace
open scoped InnerProduct Topology

namespace ContinuousLinearMap

/-! ### Standard operator algebras and rank-one operators -/

private lemma eq_smul_one_of_comm_rankOne {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {K : H →L[ℂ] H} {e : H} (he : ‖e‖ = 1)
    (hcomm : ∀ x : H, rankOne ℂ x e * K = K * rankOne ℂ x e) :
    K = ⟪e, K e⟫_ℂ • (1 : H →L[ℂ] H) := by
  ext x
  have heval := congrArg (fun T : H →L[ℂ] H ↦ T e) (hcomm x).symm
  simpa [mul_apply, rankOne_apply, he] using heval

section StandardOperatorAlgebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A unital $*$-subalgebra $A$ of $\mathcal{B}(H)$ on a complex Hilbert space $H$ is a standard
operator algebra if it contains every bounded linear operator on $H$ with finitely generated
range. -/
def IsStandardOperatorAlgebra (A : StarSubalgebra ℂ (H →L[ℂ] H)) : Prop :=
  ∀ F : H →L[ℂ] H, LinearMap.HasFiniteRange (F : H →ₗ[ℂ] H) → F ∈ A

/-- Definitional unfolding of `ContinuousLinearMap.IsStandardOperatorAlgebra`. -/
lemma isStandardOperatorAlgebra_def (A : StarSubalgebra ℂ (H →L[ℂ] H)) :
    IsStandardOperatorAlgebra A =
      ∀ F : H →L[ℂ] H, LinearMap.HasFiniteRange (F : H →ₗ[ℂ] H) → F ∈ A :=
  rfl

@[simp, grind =]
lemma isStandardOperatorAlgebra_iff {A : StarSubalgebra ℂ (H →L[ℂ] H)} :
    IsStandardOperatorAlgebra A ↔
      ∀ F : H →L[ℂ] H, LinearMap.HasFiniteRange (F : H →ₗ[ℂ] H) → F ∈ A :=
  Iff.rfl

/-- Every bounded linear operator with finitely generated range belongs to a standard operator
algebra. -/
lemma IsStandardOperatorAlgebra.mem_of_hasFiniteRange {A : StarSubalgebra ℂ (H →L[ℂ] H)}
    (hA : IsStandardOperatorAlgebra A) {F : H →L[ℂ] H}
    (hF : LinearMap.HasFiniteRange (F : H →ₗ[ℂ] H)) : F ∈ A :=
  hA F hF

/-- Every rank-one operator `InnerProductSpace.rankOne ℂ x y` belongs to a standard operator
algebra. -/
lemma IsStandardOperatorAlgebra.rankOne_mem {A : StarSubalgebra ℂ (H →L[ℂ] H)}
    (hA : IsStandardOperatorAlgebra A) (x y : H) :
    InnerProductSpace.rankOne ℂ x y ∈ A := by
  refine hA.mem_of_hasFiniteRange ?_
  rw [InnerProductSpace.rankOne_def']
  exact (LinearMap.HasFiniteRange.of_finite_dom (f := (toSpanSingleton ℂ x).toLinearMap)).comp_right
    (innerSL ℂ y).toLinearMap

/-- The full algebra $\mathcal{B}(H)$ of bounded linear operators on $H$ is a standard operator
algebra. -/
theorem isStandardOperatorAlgebra_top :
    IsStandardOperatorAlgebra (⊤ : StarSubalgebra ℂ (H →L[ℂ] H)) :=
  fun _ _ ↦ trivial

/-- Every standard operator algebra on a nontrivial complex Hilbert space is a prime ring. -/
theorem isPrimeRing_of_isStandardOperatorAlgebra [Nontrivial H]
    {A : StarSubalgebra ℂ (H →L[ℂ] H)} (hA : IsStandardOperatorAlgebra A) :
    IsPrimeRing A := by
  rw [isPrimeRing_iff_forall_mul_mul_eq_zero]
  refine ⟨inferInstance, fun a b hab ↦ ?_⟩
  by_contra! hne
  rcases hne with ⟨ha, hb⟩
  have ha' : (a : H →L[ℂ] H) ≠ 0 := fun h ↦ ha (Subtype.ext h)
  have hb' : (b : H →L[ℂ] H) ≠ 0 := fun h ↦ hb (Subtype.ext h)
  obtain ⟨v, hv⟩ : ∃ v : H, a.1 v ≠ 0 := by
    by_contra! hall
    exact ha' (ContinuousLinearMap.ext hall)
  obtain ⟨u, hu⟩ : ∃ u : H, b.1 u ≠ 0 := by
    by_contra! hall
    exact hb' (ContinuousLinearMap.ext hall)
  let r : A := ⟨rankOne ℂ v (b.1 u), hA.rankOne_mem v (b.1 u)⟩
  have hzero : ((a * r * b : A) : H →L[ℂ] H) u = 0 := by
    rw [hab r]
    rfl
  change a.1 (rankOne ℂ v (b.1 u) (b.1 u)) = 0 at hzero
  rw [rankOne_apply, map_smul] at hzero
  rcases smul_eq_zero.mp hzero with hinner | hav
  · exact hu (inner_self_eq_zero.mp hinner)
  · exact hv hav

/-! ### Infinite-dimensional orthonormal sequences and nontrivial projections -/

private lemma exists_orthonormal_nat (hinf : ¬ FiniteDimensional ℂ H) :
    ∃ u : ℕ → H, Orthonormal ℂ u := by
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℂ H
  have hwinf : Infinite w := by
    rw [← not_finite_iff_infinite]
    intro hfin
    let _ : Fintype w := Fintype.ofFinite w
    exact hinf (Module.Finite.of_basis b.toOrthonormalBasis.toBasis)
  let f : ℕ ↪ w := Infinite.natEmbedding w
  exact ⟨fun n ↦ b (f n), b.orthonormal.comp f f.injective⟩

/-- Every standard operator algebra on an infinite-dimensional complex Hilbert space contains a
self-adjoint idempotent projection distinct from $0$ and $1$. -/
theorem exists_nontrivial_starProjection_of_isStandardOperatorAlgebra
    (hinf : ¬ FiniteDimensional ℂ H) {A : StarSubalgebra ℂ (H →L[ℂ] H)}
    (hA : IsStandardOperatorAlgebra A) :
    ∃ p : A, IsStarProjection p ∧ p ≠ 0 ∧ p ≠ 1 := by
  obtain ⟨u, hu⟩ := exists_orthonormal_nat hinf
  let e₀ : H := u 0
  let e₁ : H := u 1
  have he₀ : ‖e₀‖ = 1 := hu.1 0
  have he₁ : ‖e₁‖ = 1 := hu.1 1
  have he₀₁ : ⟪e₀, e₁⟫_ℂ = 0 := hu.2 (by decide : (0 : ℕ) ≠ 1)
  have he₀_ne : e₀ ≠ 0 := fun h ↦ by simp [h] at he₀
  have he₁_ne : e₁ ≠ 0 := fun h ↦ by simp [h] at he₁
  let p : A := ⟨rankOne ℂ e₀ e₀, hA.rankOne_mem e₀ e₀⟩
  have hp_val : IsStarProjection (p : H →L[ℂ] H) :=
    InnerProductSpace.isStarProjection_rankOne_self he₀
  have hp : IsStarProjection p := by
    rw [isStarProjection_iff, IsIdempotentElem, IsSelfAdjoint]
    exact ⟨Subtype.ext hp_val.isIdempotentElem, Subtype.ext hp_val.isSelfAdjoint⟩
  have hp0 : p ≠ 0 := by
    intro h
    have happ : (p : H →L[ℂ] H) e₀ = ((0 : A) : H →L[ℂ] H) e₀ := by rw [h]
    exact he₀_ne (by simpa [p, rankOne_apply, he₀] using happ)
  have hp1 : p ≠ 1 := by
    intro h
    have happ : (p : H →L[ℂ] H) e₁ = ((1 : A) : H →L[ℂ] H) e₁ := by rw [h]
    have hsymm : e₁ = 0 := by
      simpa [p, rankOne_apply, he₀₁] using happ.symm
    exact he₁_ne hsymm
  exact ⟨p, hp, hp0, hp1⟩

/-! ### Šemrl's theorem on additive derivations of standard operator algebras -/

private lemma map_rat_add_rat_mul_I_eq_zero {φ : ℂ → ℂ}
    (hφ : StarAlgebra.IsAdditiveDerivation φ) (q₁ q₂ : ℚ) :
    φ ((q₁ : ℂ) + (q₂ : ℂ) * Complex.I) = 0 := by
  have hnat : ∀ n : ℕ, φ (n : ℂ) = 0 := fun n ↦ by
    simpa [hφ.map_one] using hφ.map_nsmul n (1 : ℂ)
  have hint : ∀ m : ℤ, φ (m : ℂ) = 0 := fun m ↦ by
    simpa [hφ.map_one] using hφ.map_zsmul m (1 : ℂ)
  have hrat : ∀ q : ℚ, φ (q : ℂ) = 0 := fun q ↦ by
    have hmul : (q : ℂ) * (q.den : ℂ) = (q.num : ℂ) := by
      exact_mod_cast Rat.mul_den_eq_num q
    have happ := congrArg φ hmul
    rw [hint q.num, hφ.map_mul, hnat q.den, mul_zero, add_zero] at happ
    have hden : (q.den : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr q.pos.ne'
    exact (mul_eq_zero.mp happ).resolve_right hden
  have hI : φ Complex.I = 0 := by
    have happ := congrArg φ Complex.I_mul_I
    rw [hφ.map_mul, hφ.map_neg, hφ.map_one, neg_zero] at happ
    have htwoI : (2 * Complex.I) * φ Complex.I = 0 := by
      linear_combination happ
    have hne : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
    exact (mul_eq_zero.mp htwoI).resolve_left hne
  rw [hφ.map_add, hφ.map_mul, hrat q₁, hrat q₂, hI]
  simp

private lemma ringDerivation_eq_zero_of_inner_identity
    (hinf : ¬ FiniteDimensional ℂ H) {φ : ℂ → ℂ} (hφ : StarAlgebra.IsAdditiveDerivation φ)
    {L M : H → H} (hinner : ∀ x y : H, φ ⟪y, x⟫_ℂ = ⟪M y, x⟫_ℂ + ⟪y, L x⟫_ℂ) :
    ∀ α : ℂ, φ α = 0 := by
  obtain ⟨u, hu⟩ := exists_orthonormal_nat hinf
  intro α
  by_contra hα
  have hφα : 0 < ‖φ α‖ := norm_pos_iff.mpr hα
  have hN_ex : ∀ n : ℕ, ∃ N : ℕ, ‖L (u n)‖ + (n + 1 : ℝ) < (N : ℝ) * ‖φ α‖ := fun n ↦ by
    obtain ⟨N, hN⟩ := exists_nat_gt ((‖L (u n)‖ + (n + 1 : ℝ)) / ‖φ α‖)
    exact ⟨N, (div_lt_iff₀ hφα).mp hN⟩
  choose N hN using hN_ex
  let δ : ℕ → ℝ := fun n ↦ (1 / 2 : ℝ) ^ (n + 2)
  have hδ : ∀ n : ℕ, 0 < δ n := fun n ↦ by positivity
  have hq₁_ex : ∀ n : ℕ, ∃ q : ℚ, |(N n : ℝ) * α.re - (q : ℝ)| < δ n := fun n ↦ by
    obtain ⟨q, hq_lo, hq_hi⟩ :=
      exists_rat_btwn (lt_add_of_pos_right ((N n : ℝ) * α.re) (hδ n))
    refine ⟨q, abs_sub_lt_iff.mpr ⟨?_, ?_⟩⟩ <;> linarith [hδ n]
  have hq₂_ex : ∀ n : ℕ, ∃ q : ℚ, |(N n : ℝ) * α.im - (q : ℝ)| < δ n := fun n ↦ by
    obtain ⟨q, hq_lo, hq_hi⟩ :=
      exists_rat_btwn (lt_add_of_pos_right ((N n : ℝ) * α.im) (hδ n))
    refine ⟨q, abs_sub_lt_iff.mpr ⟨?_, ?_⟩⟩ <;> linarith [hδ n]
  choose q₁ hq₁ using hq₁_ex
  choose q₂ hq₂ using hq₂_ex
  let c : ℕ → ℂ := fun n ↦ (N n : ℂ) * α - ((q₁ n : ℂ) + (q₂ n : ℂ) * Complex.I)
  have hφc : ∀ n : ℕ, φ (c n) = (N n : ℂ) * φ α := fun n ↦ by
    have hnsmul : (N n : ℂ) * α = N n • α := by simp
    rw [hφ.map_sub, hnsmul, hφ.map_nsmul, map_rat_add_rat_mul_I_eq_zero hφ (q₁ n) (q₂ n),
      sub_zero]
    simp
  have hcn : ∀ n : ℕ, ‖c n‖ < (1 / 2 : ℝ) ^ (n + 1) := fun n ↦ by
    have hdecomp : c n = (((N n : ℝ) * α.re - (q₁ n : ℝ) : ℝ) : ℂ) +
        (((N n : ℝ) * α.im - (q₂ n : ℝ) : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [c]
    rw [hdecomp]
    calc
      ‖(((N n : ℝ) * α.re - (q₁ n : ℝ) : ℝ) : ℂ) +
          (((N n : ℝ) * α.im - (q₂ n : ℝ) : ℝ) : ℂ) * Complex.I‖ ≤
          ‖(((N n : ℝ) * α.re - (q₁ n : ℝ) : ℝ) : ℂ)‖ +
            ‖(((N n : ℝ) * α.im - (q₂ n : ℝ) : ℝ) : ℂ) * Complex.I‖ := norm_add_le _ _
      _ = |(N n : ℝ) * α.re - (q₁ n : ℝ)| + |(N n : ℝ) * α.im - (q₂ n : ℝ)| := by
        simp only [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
      _ < δ n + δ n := add_lt_add (hq₁ n) (hq₂ n)
      _ = (1 / 2 : ℝ) ^ (n + 1) := by
        dsimp only [δ]
        ring
  let g : ℕ → H := fun n ↦ starRingEnd ℂ (c n) • u n
  have hgeom : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) := by
    have h1 : (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) =
        fun n ↦ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ n) := by
      ext n
      ring
    rw [h1]
    exact summable_geometric_two.mul_left (1 / 2 : ℝ)
  have hg_bound : ∀ n : ℕ, ‖g n‖ ≤ (1 / 2 : ℝ) ^ (n + 1) := fun n ↦ by
    rw [norm_smul, RCLike.norm_conj, hu.1 n, mul_one]
    exact (hcn n).le
  have hg_sum : Summable g := Summable.of_norm_bounded hgeom hg_bound
  have hg_norm_sum : Summable (fun n : ℕ ↦ ‖g n‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hg_bound hgeom
  let y : H := ∑' n, g n
  have hy_norm : ‖y‖ ≤ 1 := by
    have htsum_geom : ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) = 1 := by
      have h1 : (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) =
          fun n ↦ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ n) := by
        ext n
        ring
      rw [h1, tsum_mul_left, tsum_geometric_two]
      norm_num
    calc
      ‖y‖ ≤ ∑' n, ‖g n‖ := norm_tsum_le_tsum_norm hg_norm_sum
      _ ≤ ∑' n, (1 / 2 : ℝ) ^ (n + 1) := hg_norm_sum.tsum_le_tsum hg_bound hgeom
      _ = 1 := htsum_geom
  have hy_inner : ∀ k : ℕ, ⟪y, u k⟫_ℂ = c k := fun k ↦ by
    have huk : ⟪u k, y⟫_ℂ = starRingEnd ℂ (c k) := by
      have hmap : ⟪u k, y⟫_ℂ = ∑' n, ⟪u k, g n⟫_ℂ := (innerSL ℂ (u k)).map_tsum hg_sum
      rw [hmap, tsum_eq_single k]
      · simp [g, inner_smul_right, hu.1 k]
      · intro n hnk
        simp [g, inner_smul_right, hu.2 hnk.symm]
    calc
      ⟪y, u k⟫_ℂ = starRingEnd ℂ ⟪u k, y⟫_ℂ := (inner_conj_symm y (u k)).symm
      _ = c k := by rw [huk, RingHomCompTriple.comp_apply, RingHom.id_apply]
  obtain ⟨k, hk⟩ := exists_nat_gt ‖M y‖
  have hMy : ‖M y‖ < (k + 1 : ℝ) := by linarith
  have hid := hinner (u k) y
  rw [hy_inner k, hφc k] at hid
  have hnorm_eq : (N k : ℝ) * ‖φ α‖ = ‖⟪M y, u k⟫_ℂ + ⟪y, L (u k)⟫_ℂ‖ := by
    rw [← hid, norm_mul, Complex.norm_natCast]
  have hbound : ‖⟪M y, u k⟫_ℂ + ⟪y, L (u k)⟫_ℂ‖ < (N k : ℝ) * ‖φ α‖ := by
    calc
      ‖⟪M y, u k⟫_ℂ + ⟪y, L (u k)⟫_ℂ‖ ≤ ‖⟪M y, u k⟫_ℂ‖ + ‖⟪y, L (u k)⟫_ℂ‖ := norm_add_le _ _
      _ ≤ ‖M y‖ * ‖u k‖ + ‖y‖ * ‖L (u k)‖ :=
        add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)
      _ = ‖M y‖ + ‖y‖ * ‖L (u k)‖ := by rw [hu.1 k, mul_one]
      _ ≤ ‖M y‖ + 1 * ‖L (u k)‖ := by gcongr
      _ < (k + 1 : ℝ) + ‖L (u k)‖ := by linarith
      _ = ‖L (u k)‖ + (k + 1 : ℝ) := add_comm _ _
      _ < (N k : ℝ) * ‖φ α‖ := hN k
  linarith

private lemma exists_clm_of_inner_adjoint_identity
    {L M : H → H} (hadd : ∀ x₁ x₂ : H, L (x₁ + x₂) = L x₁ + L x₂)
    (hsmul : ∀ (c : ℂ) (x : H), L (c • x) = c • L x)
    (hinner : ∀ x y : H, ⟪M y, x⟫_ℂ + ⟪y, L x⟫_ℂ = 0) :
    ∃ L_op : H →L[ℂ] H, ∀ x : H, L_op x = L x := by
  let L_lin : H →ₗ[ℂ] H :=
    { toFun := L
      map_add' := hadd
      map_smul' := hsmul }
  have hclosed : ∀ (v : ℕ → H) (x w : H),
      Tendsto v atTop (𝓝 x) → Tendsto (L_lin ∘ v) atTop (𝓝 w) → w = L_lin x := by
    intro v x w hv hLv
    refine ext_inner_left ℂ fun z ↦ ?_
    have h1 : Tendsto (fun n ↦ ⟪z, L_lin (v n)⟫_ℂ) atTop (𝓝 ⟪z, w⟫_ℂ) :=
      ((innerSL ℂ z).continuous.tendsto w).comp hLv
    have h2 : Tendsto (fun n ↦ -⟪M z, v n⟫_ℂ) atTop (𝓝 (-⟪M z, x⟫_ℂ)) :=
      (((innerSL ℂ (M z)).continuous.tendsto x).comp hv).neg
    have hfun : (fun n ↦ ⟪z, L_lin (v n)⟫_ℂ) = fun n ↦ -⟪M z, v n⟫_ℂ := by
      ext n
      exact eq_neg_of_add_eq_zero_right (hinner (v n) z)
    rw [hfun] at h1
    have hlim : ⟪z, w⟫_ℂ = -⟪M z, x⟫_ℂ := tendsto_nhds_unique h1 h2
    exact hlim.trans (eq_neg_of_add_eq_zero_right (hinner x z)).symm
  exact ⟨ContinuousLinearMap.ofSeqClosedGraph hclosed, fun _ ↦ rfl⟩

/-- **Šemrl's theorem**: every additive derivation on a unital standard $*$-algebra of bounded
linear operators on an infinite-dimensional complex Hilbert space $H$ is inner in $\mathcal{B}(H)$,
implemented as $a \mapsto a S - S a$ for some bounded linear operator $S \in \mathcal{B}(H)$. -/
theorem exists_inner_of_isAdditiveDerivation_of_isStandardOperatorAlgebra
    (hinf : ¬ FiniteDimensional ℂ H) {A : StarSubalgebra ℂ (H →L[ℂ] H)}
    (hA : IsStandardOperatorAlgebra A) {Φ : A → A}
    (hΦ : StarAlgebra.IsAdditiveDerivation Φ) :
    ∃ S : H →L[ℂ] H, ∀ a : A, (Φ a : H →L[ℂ] H) = a.1 * S - S * a.1 := by
  obtain ⟨u, hu⟩ := exists_orthonormal_nat hinf
  let e : H := u 0
  have he : ‖e‖ = 1 := hu.1 0
  have he_ne : e ≠ 0 := fun h ↦ by simp [h] at he
  have hee : ⟪e, e⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, he]
    norm_num
  let rk : H → H → A := fun x y ↦ ⟨rankOne ℂ x y, hA.rankOne_mem x y⟩
  let p : A := rk e e
  have hp : p * p = p := Subtype.ext (InnerProductSpace.isIdempotentElem_rankOne_self he)
  let T₀ : A := Φ p * p - p * Φ p
  let Ψ : A → A := fun a ↦ Φ a + (a * T₀ - T₀ * a)
  have hΨ : StarAlgebra.IsAdditiveDerivation Ψ :=
    hΦ.add (StarAlgebra.innerDerivation_isAdditiveDerivation T₀)
  have hΦp : Φ p = Φ p * p + p * Φ p := by
    simpa [hp] using hΦ.map_mul p p
  have hpΦpp : p * Φ p * p = 0 := by
    have h1 : p * Φ p * p = p * (Φ p * p + p * Φ p) * p := by rw [← hΦp]
    have h2 : p * (Φ p * p + p * Φ p) * p = p * Φ p * p + p * Φ p * p := by
      simp only [mul_add, add_mul, mul_assoc]
      have hp' : p * (Φ p * (p * p)) = p * (Φ p * p) := by rw [hp]
      have hp'' : p * (p * (Φ p * p)) = p * (Φ p * p) := by rw [← mul_assoc p p, hp]
      rw [hp', hp'']
    have hcancel : p * Φ p * p + 0 = p * Φ p * p + p * Φ p * p := by
      rw [add_zero]
      exact h1.trans h2
    exact (add_left_cancel hcancel).symm
  have hΨp : Ψ p = 0 := by
    have hpT₀ : p * T₀ = -(p * Φ p) := by
      simp only [T₀, mul_sub]
      have h1 : p * (Φ p * p) = p * Φ p * p := (mul_assoc _ _ _).symm
      have h2 : p * (p * Φ p) = p * Φ p := by rw [← mul_assoc, hp]
      rw [h1, hpΦpp, h2, zero_sub]
    have hT₀p : T₀ * p = Φ p * p := by
      simp only [T₀, sub_mul]
      have h1 : Φ p * p * p = Φ p * p := by rw [mul_assoc, hp]
      rw [h1, hpΦpp, sub_zero]
    dsimp only [Ψ]
    rw [hpT₀, hT₀p]
    nth_rw 1 [hΦp]
    abel
  let L : H → H := fun x ↦ (Ψ (rk x e)).1 e
  let M : H → H := fun y ↦ ((Ψ (rk e y)).1†) e
  have hΨ_rk_left : ∀ x : H, (Ψ (rk x e)).1 = rankOne ℂ (L x) e := fun x ↦ by
    have hrkp : rk x e * p = rk x e := by
      apply Subtype.ext
      change rankOne ℂ x e ∘L rankOne ℂ e e = rankOne ℂ x e
      rw [rankOne_comp_rankOne, hee, one_smul]
    have h1 := congrArg Ψ hrkp
    rw [hΨ.map_mul, hΨp, mul_zero, add_zero] at h1
    rw [← h1]
    exact comp_rankOne e e (Ψ (rk x e)).1
  have hΨ_rk_right : ∀ y : H, (Ψ (rk e y)).1 = rankOne ℂ e (M y) := fun y ↦ by
    have hprk : p * rk e y = rk e y := by
      apply Subtype.ext
      change rankOne ℂ e e ∘L rankOne ℂ e y = rankOne ℂ e y
      rw [rankOne_comp_rankOne, hee, one_smul]
    have h1 := congrArg Ψ hprk
    rw [hΨ.map_mul, hΨp, zero_mul, zero_add] at h1
    rw [← h1]
    exact rankOne_comp e e (Ψ (rk e y)).1
  let φ : ℂ → ℂ := fun c ↦ ⟪e, (Ψ (c • (1 : A))).1 e⟫_ℂ
  have hΨ_scalar : ∀ c : ℂ, Ψ (c • (1 : A)) = φ c • (1 : A) := fun c ↦ by
    apply Subtype.ext
    ext x
    have hcomm_in : (c • (1 : A)) * rk x e = rk x e * (c • (1 : A)) := by
      rw [smul_mul_assoc, one_mul, mul_smul_comm, mul_one]
    have h1 := congrArg Ψ hcomm_in
    rw [hΨ.map_mul, hΨ.map_mul] at h1
    have hmid : (c • (1 : A)) * Ψ (rk x e) = Ψ (rk x e) * (c • (1 : A)) := by
      rw [smul_mul_assoc, one_mul, mul_smul_comm, mul_one]
    rw [hmid] at h1
    have hcomm_out : Ψ (c • (1 : A)) * rk x e = rk x e * Ψ (c • (1 : A)) := by
      have h2 := congrArg (· - Ψ (rk x e) * (c • (1 : A))) h1
      simpa [add_sub_cancel_right] using h2
    have heval := congrArg (fun b : A ↦ b.1 e) hcomm_out
    simpa [rk, mul_apply, rankOne_apply, he, φ] using heval
  have hφ : StarAlgebra.IsAdditiveDerivation φ := by
    rw [StarAlgebra.isAdditiveDerivation_iff]
    refine ⟨fun c₁ c₂ ↦ ?_, fun c₁ c₂ ↦ ?_⟩
    · have h1 : Ψ ((c₁ + c₂) • (1 : A)) = Ψ (c₁ • 1) + Ψ (c₂ • 1) := by
        rw [add_smul, hΨ.map_add]
      rw [hΨ_scalar, hΨ_scalar, hΨ_scalar, ← add_smul] at h1
      have heval := congrArg (fun b : A ↦ b.1 e) h1
      exact smul_left_injective ℂ he_ne (by simpa using heval)
    · have hmul_one : (c₁ * c₂) • (1 : A) = (c₁ • 1) * (c₂ • 1) := by
        rw [smul_mul_smul_comm, mul_one]
      have h1 := congrArg Ψ hmul_one
      rw [hΨ.map_mul, hΨ_scalar, hΨ_scalar, hΨ_scalar] at h1
      simp only [smul_mul_smul_comm, mul_one, ← add_smul] at h1
      have heval := congrArg (fun b : A ↦ b.1 e) h1
      exact smul_left_injective ℂ he_ne (by simpa using heval)
  have hL_smul_raw : ∀ (c : ℂ) (x : H), L (c • x) = φ c • x + c • L x := fun c x ↦ by
    have hrk_smul : (c • (1 : A)) * rk x e = rk (c • x) e := by
      apply Subtype.ext
      ext z
      change c • (⟪e, z⟫_ℂ • x) = ⟪e, z⟫_ℂ • (c • x)
      exact smul_comm c ⟪e, z⟫_ℂ x
    have h1 := congrArg (fun b : A ↦ (Ψ b).1 e) hrk_smul
    rw [hΨ.map_mul, hΨ_scalar] at h1
    simpa [L, rk, mul_apply, rankOne_apply, he] using h1.symm
  have hinner_φ : ∀ x y : H, φ ⟪y, x⟫_ℂ = ⟪M y, x⟫_ℂ + ⟪y, L x⟫_ℂ := fun x y ↦ by
    have hrk_mul : rk e y * rk x e = ⟪y, x⟫_ℂ • p := by
      apply Subtype.ext
      exact rankOne_comp_rankOne e y x e
    have hΨ_smul_p : Ψ (⟪y, x⟫_ℂ • p) = φ ⟪y, x⟫_ℂ • p := by
      have hsp : ⟪y, x⟫_ℂ • p = (⟪y, x⟫_ℂ • (1 : A)) * p := by simp
      rw [hsp, hΨ.map_mul, hΨ_scalar, hΨp, mul_zero, add_zero, smul_mul_assoc, one_mul]
    have h1 := congrArg Ψ hrk_mul
    rw [hΨ.map_mul, hΨ_smul_p] at h1
    have hval := congrArg (fun b : A ↦ b.1 e) h1
    have hlhs : ((Ψ (rk e y) * rk x e + rk e y * Ψ (rk x e) : A) : H →L[ℂ] H) e =
        (⟪M y, x⟫_ℂ + ⟪y, L x⟫_ℂ) • e := by
      change ((Ψ (rk e y)).1 ∘L rankOne ℂ x e + rankOne ℂ e y ∘L (Ψ (rk x e)).1) e = _
      rw [hΨ_rk_right y, hΨ_rk_left x, rankOne_comp_rankOne, rankOne_comp_rankOne, add_apply,
        smul_apply, smul_apply, rankOne_apply, hee, one_smul, add_smul]
    have hrhs : ((φ ⟪y, x⟫_ℂ • p : A) : H →L[ℂ] H) e = φ ⟪y, x⟫_ℂ • e := by
      simp [p, rk, rankOne_apply, he]
    rw [hlhs, hrhs] at hval
    exact smul_left_injective ℂ he_ne hval.symm
  have hφ_zero : ∀ c : ℂ, φ c = 0 :=
    ringDerivation_eq_zero_of_inner_identity hinf hφ hinner_φ
  have hL_add : ∀ x₁ x₂ : H, L (x₁ + x₂) = L x₁ + L x₂ := fun x₁ x₂ ↦ by
    have hrk_add : rk (x₁ + x₂) e = rk x₁ e + rk x₂ e := by
      apply Subtype.ext
      simp [rk, map_add]
    simp [L, hrk_add, hΨ.map_add]
  have hL_smul : ∀ (c : ℂ) (x : H), L (c • x) = c • L x := fun c x ↦ by
    rw [hL_smul_raw, hφ_zero c, zero_smul, zero_add]
  have hinner_zero : ∀ x y : H, ⟪M y, x⟫_ℂ + ⟪y, L x⟫_ℂ = 0 := fun x y ↦ by
    rw [← hinner_φ x y, hφ_zero]
  obtain ⟨L_op, hL_op⟩ := exists_clm_of_inner_adjoint_identity hL_add hL_smul hinner_zero
  have hΨ_inner : ∀ a : A, (Ψ a).1 = L_op * a.1 - a.1 * L_op := fun a ↦ by
    ext x
    have har : a * rk x e = rk (a.1 x) e :=
      Subtype.ext (comp_rankOne x e a.1)
    have h1 := congrArg (fun b : A ↦ (Ψ b).1 e) har
    rw [hΨ.map_mul] at h1
    have hlhs : ((Ψ a * rk x e + a * Ψ (rk x e) : A) : H →L[ℂ] H) e =
        (Ψ a).1 x + a.1 (L_op x) := by
      change (Ψ a).1 (rankOne ℂ x e e) + a.1 (L x) = _
      rw [rankOne_apply, hee, one_smul, ← hL_op x]
    have hrhs : (Ψ (rk (a.1 x) e)).1 e = L_op (a.1 x) := (hL_op (a.1 x)).symm
    rw [hlhs, hrhs] at h1
    change (Ψ a).1 x = L_op (a.1 x) - a.1 (L_op x)
    exact eq_sub_of_add_eq h1
  refine ⟨-(T₀.1 + L_op), fun a ↦ ?_⟩
  have hΨ_def : (Φ a).1 = (Ψ a).1 - (a.1 * T₀.1 - T₀.1 * a.1) := by
    change (Φ a).1 = (Φ a).1 + (a.1 * T₀.1 - T₀.1 * a.1) - (a.1 * T₀.1 - T₀.1 * a.1)
    abel
  rw [hΨ_def, hΨ_inner a]
  simp only [mul_neg, neg_mul, mul_add, add_mul]
  abel

/-- Every additive derivation on a unital standard $*$-algebra of bounded linear operators on an
infinite-dimensional complex Hilbert space is $\mathbb{C}$-linear. -/
theorem isLinear_of_isAdditiveDerivation_of_isStandardOperatorAlgebra
    (hinf : ¬ FiniteDimensional ℂ H) {A : StarSubalgebra ℂ (H →L[ℂ] H)}
    (hA : IsStandardOperatorAlgebra A) {Φ : A → A}
    (hΦ : StarAlgebra.IsAdditiveDerivation Φ) (c : ℂ) (a : A) :
    Φ (c • a) = c • Φ a := by
  obtain ⟨S, hS⟩ := exists_inner_of_isAdditiveDerivation_of_isStandardOperatorAlgebra hinf hA hΦ
  apply Subtype.ext
  change (Φ (c • a) : H →L[ℂ] H) = c • (Φ a : H →L[ℂ] H)
  rw [hS (c • a), hS a]
  simp [smul_sub]

/-! ### Skew-adjoint inner generator for additive $*$-derivations -/

/-- Every additive $*$-derivation on a unital standard $*$-algebra of bounded linear operators on
an infinite-dimensional complex Hilbert space $H$ is a $\mathbb{C}$-linear $*$-derivation and is
implemented by a skew-adjoint bounded linear operator $T \in \mathcal{B}(H)$ ($T + T^* = 0$) via
$\Phi(a) = a T - T a$. -/
theorem exists_skewAdjoint_inner_of_isAdditiveStarDerivation_of_isStandardOperatorAlgebra
    (hinf : ¬ FiniteDimensional ℂ H) {A : StarSubalgebra ℂ (H →L[ℂ] H)}
    (hA : IsStandardOperatorAlgebra A) {Φ : A → A}
    (hΦ : StarAlgebra.IsAdditiveStarDerivation Φ) :
    StarAlgebra.IsLinearStarDerivation ℂ Φ ∧
      ∃ T : H →L[ℂ] H, T + star T = 0 ∧ ∀ a : A, (Φ a : H →L[ℂ] H) = a.1 * T - T * a.1 := by
  have hlin : StarAlgebra.IsLinearStarDerivation ℂ Φ := by
    rw [StarAlgebra.isLinearStarDerivation_iff]
    exact ⟨hΦ, isLinear_of_isAdditiveDerivation_of_isStandardOperatorAlgebra
      hinf hA hΦ.isAdditiveDerivation⟩
  obtain ⟨S, hS⟩ := exists_inner_of_isAdditiveDerivation_of_isStandardOperatorAlgebra
    hinf hA hΦ.isAdditiveDerivation
  obtain ⟨u, hu⟩ := exists_orthonormal_nat hinf
  let e : H := u 0
  have he : ‖e‖ = 1 := hu.1 0
  have he_ne : e ≠ 0 := fun h ↦ by simp [h] at he
  let K : H →L[ℂ] H := S + star S
  have hK_comm : ∀ b : A, b.1 * K = K * b.1 := fun b ↦ by
    have hstar_eq : (Φ b : H →L[ℂ] H) = star (Φ (star b) : H →L[ℂ] H) := by
      have hm := congrArg Subtype.val (hΦ.map_star (star b))
      simpa using hm
    rw [hS b, hS (star b)] at hstar_eq
    change b.1 * S - S * b.1 = star (star b.1 * S - S * star b.1) at hstar_eq
    simp only [star_sub, star_mul, star_star] at hstar_eq
    dsimp only [K]
    rw [mul_add, add_mul]
    exact sub_eq_zero.mp (by
      have hsub := sub_eq_zero.mpr hstar_eq
      abel_nf at hsub ⊢
      exact hsub)
  have hK_scalar : K = ⟪e, K e⟫_ℂ • (1 : H →L[ℂ] H) :=
    eq_smul_one_of_comm_rankOne he fun x ↦ hK_comm ⟨rankOne ℂ x e, hA.rankOne_mem x e⟩
  let μ : ℂ := ⟪e, K e⟫_ℂ
  have hK_self : star K = K := by
    dsimp only [K]
    rw [star_add, star_star, add_comm]
  have hμ_self : star μ = μ := by
    have h1 : star K = star μ • (1 : H →L[ℂ] H) := by
      rw [hK_scalar, star_smul, star_one]
    rw [hK_self, hK_scalar] at h1
    have heval := congrArg (fun T : H →L[ℂ] H ↦ T e) h1
    exact (smul_left_injective ℂ he_ne (by simpa using heval)).symm
  let c₀ : ℂ := (2 : ℂ)⁻¹ * μ
  have hc₀_self : star c₀ = c₀ := by
    dsimp only [c₀]
    rw [star_mul, hμ_self, Complex.star_def, map_inv₀, map_ofNat, mul_comm]
  let T : H →L[ℂ] H := S - c₀ • (1 : H →L[ℂ] H)
  refine ⟨hlin, T, ?_, fun a ↦ ?_⟩
  · have hstarT : star T = star S - c₀ • (1 : H →L[ℂ] H) := by
      dsimp only [T]
      rw [star_sub, star_smul, hc₀_self, star_one]
    have htwo_c₀ : c₀ + c₀ = μ := by
      dsimp only [c₀]
      ring
    calc
      T + star T = (S - c₀ • (1 : H →L[ℂ] H)) + (star S - c₀ • (1 : H →L[ℂ] H)) := by
        rw [hstarT]
      _ = K - (c₀ + c₀) • (1 : H →L[ℂ] H) := by
        dsimp only [K]
        rw [add_smul]
        abel
      _ = 0 := by
        rw [htwo_c₀, hK_scalar]
        exact sub_self _
  · dsimp only [T]
    rw [mul_sub, sub_mul, mul_smul_comm, mul_one, smul_mul_assoc, one_mul,
      sub_sub_sub_cancel_right, hS a]

end StandardOperatorAlgebra

/-! ### Concrete infinite-dimensional Hilbert-space witnesses on $\ell^2(\mathbb{N}, \mathbb{C})$ -/

section LpWitness

/-- The complex sequence space $\ell^2(\mathbb{N}, \mathbb{C})$ is not finite-dimensional over
$\mathbb{C}$. -/
theorem not_finiteDimensional_lp_nat_complex :
    ¬ FiniteDimensional ℂ (lp (fun _ : ℕ ↦ ℂ) 2) := by
  intro hfin
  let v : ℕ → lp (fun _ : ℕ ↦ ℂ) 2 := fun n ↦ lp.single 2 n (1 : ℂ)
  have hv : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]
    intro i j
    dsimp only [v]
    rw [lp.inner_single_left, lp.single_apply]
    split_ifs with hij
    · subst hij
      simp
    · simp [Pi.single_eq_of_ne hij]
  have : Finite ℕ := hv.linearIndependent.finite
  exact not_finite ℕ

/-- The full $*$-algebra $\mathcal{B}(\ell^2(\mathbb{N}, \mathbb{C}))$ of bounded linear operators
on $\ell^2(\mathbb{N}, \mathbb{C})$ is a standard operator algebra. -/
theorem isStandardOperatorAlgebra_top_lp_nat_complex :
    IsStandardOperatorAlgebra
      (⊤ : StarSubalgebra ℂ (lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)) :=
  isStandardOperatorAlgebra_top

end LpWitness

end ContinuousLinearMap
