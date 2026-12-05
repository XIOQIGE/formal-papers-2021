module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mustapha Raïs, "Discriminants et sommes de
   carr\'es", arXiv:2107.08081, https://arxiv.org/abs/2107.08081. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic
public import TauCeti.RingTheory.MvPolynomial.Finrank
public import TauCeti.RingTheory.MvPolynomial.LinearSubst

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import TauCeti.Analysis.InnerProductSpace.Euclidean.Complex
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Quadratic Forms, Motzkin's Polynomial, Alexander's Map, and Sphere Monomials (§1.4–1.5)

This file formalizes §1.4 and the $L^2(\Sigma)$ sphere-monomial foundations of §1.5 of Mustapha
Raïs's preprint *Discriminants et sommes de carrés* (`arXiv:2107.08081v1`):

1. Positive semidefinite real symmetric quadratic forms as finite sums of squares of linear forms,
   and the Motzkin polynomial as an explicit nonnegative real polynomial that is not a sum of
   squares (§1.4).
2. Alexander's proper polynomial map `(z₀, z₁) ↦ (z₀², √2 z₀ z₁, z₁²)` from `ℂ²` to `ℂ³` and its
   norm identity `(|z₀|² + |z₁|²)² = |z₀²|² + |√2 z₀ z₁|² + |z₁²|²` (§1.5).
3. The $U(n)$-invariant $L^2(\Sigma)$ Hermitian inner product on the space $P(k, n)$ of complex
   homogeneous polynomials of degree $k$ in $n$ variables, exact monomial orthogonality, and exact
   monomial $L^2(\Sigma)$ norms on the unit sphere $\Sigma \subset \mathbb{C}^n$ (§1.5).

Rudin's theorem characterizing $W(k, n, p)$ and the irreducibility of the unitary action on
$P(k, n)$ are formalized in `Papers/arxiv_2107_08081/Rudin.lean`, while Remarks (a)–(c) are in
`Papers/arxiv_2107_08081/RudinReal.lean`. All proofs use only standard Lean axioms.
-/

public section

namespace Papers.arxiv_2107_08081

open MeasureTheory Metric Set BigOperators
open scoped ComplexOrder InnerProductSpace Matrix

/-! ### §1.4: Positive Semidefinite Quadratic Forms and the Motzkin Polynomial -/

section Section1_4

/-- A positive semidefinite real symmetric quadratic form `x ↦ x ⬝ᵥ (A *ᵥ x)` is a finite sum of
squares of linear forms. -/
theorem quadForm_eq_sum_sq_linear {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) (hpos : ∀ x : Fin n → ℝ, 0 ≤ dotProduct x (A *ᵥ x)) :
    ∃ (L : Fin n → (Fin n → ℝ) →ₗ[ℝ] ℝ),
      ∀ x : Fin n → ℝ, dotProduct x (A *ᵥ x) = ∑ i : Fin n, (L i x) ^ 2 := by
  have hH : A.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hA.eq
  let b := hH.eigenvectorBasis
  let ev := hH.eigenvalues
  have hev (i : Fin n) : 0 ≤ ev i := by
    have hi : ev i = dotProduct (b i).ofLp (A *ᵥ (b i).ofLp) := by
      simpa [ev, b, RCLike.re_to_real, star_trivial] using hH.eigenvalues_eq i
    rw [hi]; exact hpos (b i).ofLp
  refine ⟨fun i ↦ Real.sqrt (ev i) •
    { toFun := fun x ↦ ⟪b i, WithLp.toLp 2 x⟫_ℝ
      map_add' := fun x y ↦ by rw [WithLp.toLp_add, inner_add_right]
      map_smul' := fun r x ↦ by
        rw [WithLp.toLp_smul, inner_smul_right, RingHom.id_apply, smul_eq_mul] },
    fun x ↦ ?_⟩
  set v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 x
  have hv : v = ∑ i : Fin n, ⟪b i, v⟫_ℝ • b i := (b.sum_repr' v).symm
  have hAv : A.toEuclideanLin v = ∑ i : Fin n, (ev i * ⟪b i, v⟫_ℝ) • b i := by
    conv_lhs => rw [hv]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul]
    have hmul : A.toEuclideanLin (b i) = ev i • b i := by
      ext j; simpa [Matrix.toLpLin_apply] using congrFun (hH.mulVec_eigenvectorBasis i) j
    rw [hmul, smul_smul, mul_comm]
  have hinner : dotProduct x (A *ᵥ x) = ⟪v, A.toEuclideanLin v⟫_ℝ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]; rfl
  rw [hinner, hAv, inner_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_smul_right, real_inner_comm v (b i)]
  simp only [LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul, mul_pow,
    Real.sq_sqrt (hev i), v]
  rw [real_inner_comm (WithLp.toLp 2 x) (b i)]; ring

/-- The Motzkin polynomial $M(x, y) = x^4 y^2 + x^2 y^4 + 1 - 3 x^2 y^2$ in two real variables. -/
noncomputable def motzkinPoly : MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.X 0 ^ 4 * MvPolynomial.X 1 ^ 2 +
  MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 4 + 1 -
  3 * (MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2)

theorem motzkinPoly_def :
    motzkinPoly =
      MvPolynomial.X 0 ^ 4 * MvPolynomial.X 1 ^ 2 +
      MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 4 + 1 -
      3 * (MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2) := by
  rw [motzkinPoly]

@[simp]
theorem eval_motzkinPoly (x y : ℝ) :
    MvPolynomial.eval ![x, y] motzkinPoly =
      x ^ 4 * y ^ 2 + x ^ 2 * y ^ 4 + 1 - 3 * (x ^ 2 * y ^ 2) := by
  simp [motzkinPoly]

/-- The Motzkin polynomial is everywhere nonnegative on $\mathbb{R}^2$. -/
theorem motzkinPoly_nonneg (x y : ℝ) :
    0 ≤ MvPolynomial.eval ![x, y] motzkinPoly := by
  rw [eval_motzkinPoly]
  have h1 : 0 ≤ x ^ 4 * y ^ 2 := by positivity
  have h2 : 0 ≤ x ^ 2 * y ^ 4 := by positivity
  have hamgm : (x ^ 4 * y ^ 2) ^ (1 / 3 : ℝ) * (x ^ 2 * y ^ 4) ^ (1 / 3 : ℝ) *
      (1 : ℝ) ^ (1 / 3 : ℝ) ≤
      (1 / 3 : ℝ) * (x ^ 4 * y ^ 2) + (1 / 3 : ℝ) * (x ^ 2 * y ^ 4) + (1 / 3 : ℝ) * 1 := by
    simpa [mul_assoc] using Real.geom_mean_le_arith_mean3_weighted
      (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num : (0 : ℝ) ≤ 1 / 3)
      (by norm_num : (0 : ℝ) ≤ 1 / 3) h1 h2 zero_le_one (by norm_num)
  have hprod : (x ^ 4 * y ^ 2) ^ (1 / 3 : ℝ) * (x ^ 2 * y ^ 4) ^ (1 / 3 : ℝ) *
      (1 : ℝ) ^ (1 / 3 : ℝ) = x ^ 2 * y ^ 2 := by
    rw [Real.one_rpow, mul_one, ← Real.mul_rpow h1 h2,
      show x ^ 4 * y ^ 2 * (x ^ 2 * y ^ 4) = (x ^ 2 * y ^ 2) ^ (3 : ℕ) by ring,
      ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  linarith [hprod ▸ hamgm]

private lemma fin2_finsupp_eq (s : Fin 2 →₀ ℕ) :
    s = Finsupp.single 0 (s 0) + Finsupp.single 1 (s 1) := by
  ext i; fin_cases i <;> simp

private lemma coeff_sub_eq {σ R : Type*} [CommRing R] (p q : MvPolynomial σ R) (s : σ →₀ ℕ) :
    (p - q).coeff s = p.coeff s - q.coeff s := by
  rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply]

private lemma coeff_add_eq {σ R : Type*} [CommRing R] (p q : MvPolynomial σ R) (s : σ →₀ ℕ) :
    (p + q).coeff s = p.coeff s + q.coeff s := by
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]

private lemma motzkinPoly_coeff (a b : ℕ) :
    motzkinPoly.coeff (Finsupp.single 0 a + Finsupp.single 1 b) =
      (if a = 4 ∧ b = 2 then 1 else 0) + (if a = 2 ∧ b = 4 then 1 else 0) +
      (if a = 0 ∧ b = 0 then 1 else 0) - 3 * (if a = 2 ∧ b = 2 then 1 else 0) := by
  have hX (p q : ℕ) :
      (MvPolynomial.X (0 : Fin 2) ^ p * MvPolynomial.X (1 : Fin 2) ^ q :
        MvPolynomial (Fin 2) ℝ) =
      MvPolynomial.monomial (Finsupp.single 0 p + Finsupp.single 1 q) 1 := by
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.monomial_mul_monomial, one_mul]
  have h1 : (1 : MvPolynomial (Fin 2) ℝ) =
      MvPolynomial.monomial (Finsupp.single (0 : Fin 2) 0 + Finsupp.single 1 0) 1 := by
    simp [MvPolynomial.monomial_zero']
  have h3 : (3 : MvPolynomial (Fin 2) ℝ) *
      MvPolynomial.monomial (Finsupp.single 0 2 + Finsupp.single 1 2) 1 =
      MvPolynomial.monomial (Finsupp.single 0 2 + Finsupp.single 1 2) (3 : ℝ) := by
    rw [show (3 : MvPolynomial (Fin 2) ℝ) = MvPolynomial.C (3 : ℝ) by rw [map_ofNat],
      MvPolynomial.C_mul_monomial, mul_one]
  have heq (p q : ℕ) :
      (Finsupp.single (0 : Fin 2) p + Finsupp.single 1 q =
        Finsupp.single (0 : Fin 2) a + Finsupp.single 1 b) ↔ (a = p ∧ b = q) := by
    constructor
    · intro h
      have h0 := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h
      have h1' := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) h
      simp at h0 h1'; exact ⟨h0.symm, h1'.symm⟩
    · rintro ⟨rfl, rfl⟩; rfl
  rw [motzkinPoly_def, hX 4 2, hX 2 4, hX 2 2, h1, h3, coeff_sub_eq, coeff_add_eq, coeff_add_eq,
    MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial,
    MvPolynomial.coeff_monomial]
  simp only [heq]
  split_ifs <;> ring

private lemma coeff_sq_sum_zero {m : ℕ} {g : Fin m → MvPolynomial (Fin 2) ℝ}
    {s : Fin 2 →₀ ℕ} (hs : ∑ j : Fin m, (g j).coeff s ^ 2 = 0) (j : Fin m) :
    (g j).coeff s = 0 :=
  sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hs j
    (Finset.mem_univ j))

/-- The Motzkin polynomial cannot be expressed as a finite sum of squares of real polynomials. -/
theorem motzkinPoly_not_sum_of_squares :
    ¬ ∃ (m : ℕ) (g : Fin m → MvPolynomial (Fin 2) ℝ),
      motzkinPoly = ∑ j : Fin m, g j ^ 2 := by
  rintro ⟨m, g, hg⟩
  have hmax (ϕ ψ : (Fin 2 →₀ ℕ) → ℕ)
      (hϕ : ∀ a b, ϕ (a + b) = ϕ a + ϕ b) (hψ : ∀ a b, ψ (a + b) = ψ a + ψ b)
      (hinj : ∀ a b : Fin 2 →₀ ℕ, ϕ a = ϕ b → ψ a = ψ b → a = b)
      (M : ℕ) (hM : ∀ t : Fin 2 →₀ ℕ, motzkinPoly.coeff t ≠ 0 → ϕ t ≤ 2 * M)
      (j : Fin m) (s : Fin 2 →₀ ℕ) (hbig : M < ϕ s) : (g j).coeff s = 0 := by
    by_contra hne
    let S : Finset (Fin 2 →₀ ℕ) := Finset.univ.biUnion fun i ↦ (g i).support
    have hsS : s ∈ S :=
      Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, MvPolynomial.mem_support_iff.mpr hne⟩
    obtain ⟨t, htS, htmax⟩ := S.exists_max_image ϕ ⟨s, hsS⟩
    have ht_gt : M < ϕ t := lt_of_lt_of_le hbig (htmax s hsS)
    let T : Finset (Fin 2 →₀ ℕ) := S.filter fun u ↦ ϕ u = ϕ t
    obtain ⟨u, huT, humax⟩ := T.exists_max_image ψ ⟨t, Finset.mem_filter.mpr ⟨htS, rfl⟩⟩
    have huS : u ∈ S := (Finset.mem_filter.mp huT).1
    have huϕ : ϕ u = ϕ t := (Finset.mem_filter.mp huT).2
    have hcoeff_zero : motzkinPoly.coeff (u + u) = 0 := by
      by_contra hcz; have hle := hM (u + u) hcz; rw [hϕ] at hle; omega
    have hsum_coeff : (∑ i : Fin m, (g i ^ 2).coeff (u + u)) = 0 := by
      rw [← MvPolynomial.coeff_sum, ← hg, hcoeff_zero]
    have hterm (i : Fin m) : (g i ^ 2).coeff (u + u) = (g i).coeff u ^ 2 := by
      rw [sq, MvPolynomial.coeff_mul, Finset.sum_eq_single (u, u)]
      · ring
      · rintro ⟨a, b⟩ hab hne_ab
        rw [Finset.mem_antidiagonal] at hab
        by_cases ha : (g i).coeff a = 0
        · simp [ha]
        · by_cases hb : (g i).coeff b = 0
          · simp [hb]
          · exfalso
            have haS : a ∈ S := Finset.mem_biUnion.mpr
              ⟨i, Finset.mem_univ i, MvPolynomial.mem_support_iff.mpr ha⟩
            have hbS : b ∈ S := Finset.mem_biUnion.mpr
              ⟨i, Finset.mem_univ i, MvPolynomial.mem_support_iff.mpr hb⟩
            have hwa := htmax a haS; have hwb := htmax b hbS
            have hϕab : ϕ a + ϕ b = ϕ u + ϕ u := by rw [← hϕ, ← hϕ, hab]
            have haT : a ∈ T := Finset.mem_filter.mpr ⟨haS, by omega⟩
            have hbT : b ∈ T := Finset.mem_filter.mpr ⟨hbS, by omega⟩
            have haψ := humax a haT; have hbψ := humax b hbT
            have hψab : ψ a + ψ b = ψ u + ψ u := by rw [← hψ, ← hψ, hab]
            exact hne_ab (Prod.ext (hinj a u (by omega) (by omega))
              (hinj b u (by omega) (by omega)))
      · intro h; exfalso; exact h (Finset.mem_antidiagonal.mpr rfl)
    simp_rw [hterm] at hsum_coeff
    rcases Finset.mem_biUnion.mp huS with ⟨i, _, hi⟩
    exact MvPolynomial.mem_support_iff.mp hi (coeff_sq_sum_zero hsum_coeff i)
  have hM_supp (t : Fin 2 →₀ ℕ) (ht : motzkinPoly.coeff t ≠ 0) :
      (t 0 = 4 ∧ t 1 = 2) ∨ (t 0 = 2 ∧ t 1 = 4) ∨ (t 0 = 0 ∧ t 1 = 0) ∨ (t 0 = 2 ∧ t 1 = 2) := by
    rw [fin2_finsupp_eq t, motzkinPoly_coeff] at ht
    by_contra hnot
    rw [not_or, not_or, not_or] at hnot
    rcases hnot with ⟨h1, h2, h3, h4⟩
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1, ite_eq_right_iff.mpr fun h ↦ absurd h h2,
      ite_eq_right_iff.mpr fun h ↦ absurd h h3, ite_eq_right_iff.mpr fun h ↦ absurd h h4] at ht
    norm_num at ht
  have hbound (j : Fin m) (s : Fin 2 →₀ ℕ) (hgt : 2 < s 0 ∨ 2 < s 1 ∨ 3 < s 0 + s 1) :
      (g j).coeff s = 0 := by
    rcases hgt with h0 | h1 | h01
    · exact hmax (fun u ↦ u 0) (fun u ↦ u 1) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
        (fun a b h0' h1' ↦ by rw [fin2_finsupp_eq a, fin2_finsupp_eq b, h0', h1']) 2
        (fun t ht ↦ by rcases hM_supp t ht with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega)
        j s h0
    · exact hmax (fun u ↦ u 1) (fun u ↦ u 0) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
        (fun a b h1' h0' ↦ by rw [fin2_finsupp_eq a, fin2_finsupp_eq b, h0', h1']) 2
        (fun t ht ↦ by rcases hM_supp t ht with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> omega)
        j s h1
    · exact hmax (fun u ↦ u 0 + u 1) (fun u ↦ u 0)
        (fun a b ↦ by simp only [Finsupp.coe_add, Pi.add_apply]; omega) (fun _ _ ↦ rfl)
        (fun a b hsum h0' ↦ by
          rw [fin2_finsupp_eq a, fin2_finsupp_eq b, h0', show a 1 = b 1 by omega]) 3
        (fun t ht ↦ by rcases hM_supp t ht with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ <;> omega)
        j s h01
  let e (a b : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 a + Finsupp.single 1 b
  have he_add (a b c d : ℕ) : e a b + e c d = e (a + c) (b + d) := by
    ext i; fin_cases i <;> simp [e]
  have hdiag (p q : ℕ)
      (hkill : ∀ (j : Fin m) (a b : Fin 2 →₀ ℕ), a + b = e (2 * p) (2 * q) →
        (a, b) ≠ (e p q, e p q) → (g j).coeff a * (g j).coeff b = 0) :
      motzkinPoly.coeff (e (2 * p) (2 * q)) = ∑ j : Fin m, (g j).coeff (e p q) ^ 2 := by
    rw [hg, MvPolynomial.coeff_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [sq, MvPolynomial.coeff_mul, Finset.sum_eq_single (e p q, e p q)]
    · ring
    · rintro ⟨a, b⟩ hab hne; exact hkill j a b (Finset.mem_antidiagonal.mp hab) hne
    · intro hmem; exfalso
      exact hmem (Finset.mem_antidiagonal.mpr (by rw [he_add, two_mul, two_mul]))
  have hcoords (a b : Fin 2 →₀ ℕ) (p q : ℕ) (hab : a + b = e p q) :
      a 0 + b 0 = p ∧ a 1 + b 1 = q :=
    ⟨by simpa [e] using congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) hab,
     by simpa [e] using congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) hab⟩
  have h20 : ∀ j : Fin m, (g j).coeff (e 2 0) = 0 := by
    have h40 := hdiag 2 0 fun j a b hab hne ↦ by
      obtain ⟨h0, h1⟩ := hcoords a b 4 0 hab
      by_cases ha : 2 < a 0
      · rw [hbound j a (Or.inl ha), zero_mul]
      · by_cases hb : 2 < b 0
        · rw [hbound j b (Or.inl hb), mul_zero]
        · exfalso; exact hne (Prod.ext
            (by rw [fin2_finsupp_eq a, show a 0 = 2 by omega, show a 1 = 0 by omega])
            (by rw [fin2_finsupp_eq b, show b 0 = 2 by omega, show b 1 = 0 by omega]))
    exact coeff_sq_sum_zero ((show motzkinPoly.coeff (e 4 0) = 0 by
      dsimp only [e]; rw [motzkinPoly_coeff]; norm_num) ▸ h40).symm
  have h02 : ∀ j : Fin m, (g j).coeff (e 0 2) = 0 := by
    have h04 := hdiag 0 2 fun j a b hab hne ↦ by
      obtain ⟨h0, h1⟩ := hcoords a b 0 4 hab
      by_cases ha : 2 < a 1
      · rw [hbound j a (Or.inr (Or.inl ha)), zero_mul]
      · by_cases hb : 2 < b 1
        · rw [hbound j b (Or.inr (Or.inl hb)), mul_zero]
        · exfalso; exact hne (Prod.ext
            (by rw [fin2_finsupp_eq a, show a 0 = 0 by omega, show a 1 = 2 by omega])
            (by rw [fin2_finsupp_eq b, show b 0 = 0 by omega, show b 1 = 2 by omega]))
    exact coeff_sq_sum_zero ((show motzkinPoly.coeff (e 0 4) = 0 by
      dsimp only [e]; rw [motzkinPoly_coeff]; norm_num) ▸ h04).symm
  have h10 : ∀ j : Fin m, (g j).coeff (e 1 0) = 0 := by
    have h20' := hdiag 1 0 fun j a b hab hne ↦ by
      obtain ⟨h0, h1⟩ := hcoords a b 2 0 hab
      by_cases ha : a 0 = 2
      · rw [show a = e 2 0 by rw [fin2_finsupp_eq a, ha, show a 1 = 0 by omega], h20 j, zero_mul]
      · by_cases hb : b 0 = 2
        · rw [show b = e 2 0 by rw [fin2_finsupp_eq b, hb, show b 1 = 0 by omega], h20 j, mul_zero]
        · exfalso; exact hne (Prod.ext
            (by rw [fin2_finsupp_eq a, show a 0 = 1 by omega, show a 1 = 0 by omega])
            (by rw [fin2_finsupp_eq b, show b 0 = 1 by omega, show b 1 = 0 by omega]))
    exact coeff_sq_sum_zero ((show motzkinPoly.coeff (e 2 0) = 0 by
      dsimp only [e]; rw [motzkinPoly_coeff]; norm_num) ▸ h20').symm
  have h01 : ∀ j : Fin m, (g j).coeff (e 0 1) = 0 := by
    have h02' := hdiag 0 1 fun j a b hab hne ↦ by
      obtain ⟨h0, h1⟩ := hcoords a b 0 2 hab
      by_cases ha : a 1 = 2
      · rw [show a = e 0 2 by rw [fin2_finsupp_eq a, show a 0 = 0 by omega, ha], h02 j, zero_mul]
      · by_cases hb : b 1 = 2
        · rw [show b = e 0 2 by rw [fin2_finsupp_eq b, show b 0 = 0 by omega, hb], h02 j, mul_zero]
        · exfalso; exact hne (Prod.ext
            (by rw [fin2_finsupp_eq a, show a 0 = 0 by omega, show a 1 = 1 by omega])
            (by rw [fin2_finsupp_eq b, show b 0 = 0 by omega, show b 1 = 1 by omega]))
    exact coeff_sq_sum_zero ((show motzkinPoly.coeff (e 0 2) = 0 by
      dsimp only [e]; rw [motzkinPoly_coeff]; norm_num) ▸ h02').symm
  have h22 := hdiag 1 1 fun j a b hab hne ↦ by
    obtain ⟨h0, h1⟩ := hcoords a b 2 2 hab
    by_cases ha : (a 0 = 2 ∧ a 1 = 0) ∨ (a 0 = 0 ∧ a 1 = 2) ∨ (a 0 = 1 ∧ a 1 = 0) ∨
        (a 0 = 0 ∧ a 1 = 1) ∨ (a 0 = 2 ∧ a 1 = 2)
    · rcases ha with ⟨r, s⟩ | ⟨r, s⟩ | ⟨r, s⟩ | ⟨r, s⟩ | ⟨r, s⟩
      · rw [fin2_finsupp_eq a, r, s, h20 j, zero_mul]
      · rw [fin2_finsupp_eq a, r, s, h02 j, zero_mul]
      · rw [fin2_finsupp_eq a, r, s, h10 j, zero_mul]
      · rw [fin2_finsupp_eq a, r, s, h01 j, zero_mul]
      · rw [hbound j a (Or.inr (Or.inr (by omega))), zero_mul]
    · by_cases hb : (b 0 = 2 ∧ b 1 = 0) ∨ (b 0 = 0 ∧ b 1 = 2) ∨ (b 0 = 1 ∧ b 1 = 0) ∨
          (b 0 = 0 ∧ b 1 = 1) ∨ (b 0 = 2 ∧ b 1 = 2)
      · rcases hb with ⟨r, s⟩ | ⟨r, s⟩ | ⟨r, s⟩ | ⟨r, s⟩ | ⟨r, s⟩
        · rw [fin2_finsupp_eq b, r, s, h20 j, mul_zero]
        · rw [fin2_finsupp_eq b, r, s, h02 j, mul_zero]
        · rw [fin2_finsupp_eq b, r, s, h10 j, mul_zero]
        · rw [fin2_finsupp_eq b, r, s, h01 j, mul_zero]
        · rw [hbound j b (Or.inr (Or.inr (by omega))), mul_zero]
      · exfalso; exact hne (Prod.ext
          (by rw [fin2_finsupp_eq a, show a 0 = 1 by omega, show a 1 = 1 by omega])
          (by rw [fin2_finsupp_eq b, show b 0 = 1 by omega, show b 1 = 1 by omega]))
  have hm22 : motzkinPoly.coeff (e 2 2) = -3 := by
    dsimp only [e]; rw [motzkinPoly_coeff]; norm_num
  have hnonneg : (0 : ℝ) ≤ ∑ j : Fin m, (g j).coeff (e 1 1) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  linarith [hm22 ▸ h22]

end Section1_4

/-! ### §1.5: Alexander's Example, $L^2(\Sigma)$ Inner Product, and Rudin's Theorem -/

section Alexander

/-- Alexander's example (§1.5):
`(|z₀|² + |z₁|²)² = |z₀²|² + |√2 z₀ z₁|² + |z₁²|²`. -/
theorem alexander_example (z : Fin 2 → ℂ) :
    (‖z 0‖ ^ 2 + ‖z 1‖ ^ 2) ^ 2 =
      ‖z 0 ^ 2‖ ^ 2 + ‖(Real.sqrt 2 : ℂ) * z 0 * z 1‖ ^ 2 + ‖z 1 ^ 2‖ ^ 2 := by
  rw [norm_pow, norm_pow, norm_mul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg 2)]
  have hsq : (Real.sqrt 2 * ‖z 0‖ * ‖z 1‖) ^ 2 = 2 * ‖z 0‖ ^ 2 * ‖z 1‖ ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rw [hsq]; ring

/-- Alexander's polynomial map `ℂ² → ℂ³`, `(z₀, z₁) ↦ (z₀², √2 z₀ z₁, z₁²)` (§1.5). -/
noncomputable def alexanderMap (z : EuclideanSpace ℂ (Fin 2)) : EuclideanSpace ℂ (Fin 3) :=
  WithLp.toLp 2 ![z.ofLp 0 ^ 2, (Real.sqrt 2 : ℂ) * z.ofLp 0 * z.ofLp 1, z.ofLp 1 ^ 2]

/-- Norm identity `‖alexanderMap z‖ = ‖z‖ ^ 2` on `EuclideanSpace ℂ (Fin 2)`. -/
theorem norm_alexanderMap (z : EuclideanSpace ℂ (Fin 2)) :
    ‖alexanderMap z‖ = ‖z‖ ^ 2 := by
  have hsq : ‖alexanderMap z‖ ^ 2 = (‖z‖ ^ 2) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_two]
    simpa [alexanderMap] using (alexander_example z.ofLp).symm
  nlinarith [norm_nonneg (alexanderMap z), sq_nonneg ‖z‖]

/-- Continuity of `alexanderMap`. -/
theorem continuous_alexanderMap : Continuous alexanderMap := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  have h0 : Continuous fun z : EuclideanSpace ℂ (Fin 2) ↦ z.ofLp 0 :=
    (continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)
  have h1 : Continuous fun z : EuclideanSpace ℂ (Fin 2) ↦ z.ofLp 1 :=
    (continuous_apply 1).comp (PiLp.continuous_ofLp 2 _)
  fin_cases i
  · dsimp [alexanderMap]; exact h0.pow 2
  · dsimp [alexanderMap]; exact (continuous_const.mul h0).mul h1
  · dsimp [alexanderMap]; exact h1.pow 2

/-- Alexander's polynomial map `alexanderMap : ℂ² → ℂ³` is a proper map (§1.5, line 350). -/
theorem isProperMap_alexanderMap : IsProperMap alexanderMap := by
  rw [isProperMap_iff_isCompact_preimage]
  refine ⟨continuous_alexanderMap, fun K hK ↦ ?_⟩
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : EuclideanSpace ℂ (Fin 3))
  refine Metric.isCompact_of_isClosed_isBounded
    (hK.isClosed.preimage continuous_alexanderMap)
    (Bornology.IsBounded.subset (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℂ (Fin 2)))
      (r := max 1 R)) fun z hz ↦ ?_)
  rw [Metric.mem_closedBall, dist_zero_right]
  have hle : ‖z‖ ^ 2 ≤ R := by
    have hzK : alexanderMap z ∈ Metric.closedBall (0 : EuclideanSpace ℂ (Fin 3)) R := hR hz
    rw [Metric.mem_closedBall, dist_zero_right, norm_alexanderMap] at hzK
    exact hzK
  by_cases h1 : ‖z‖ ≤ 1
  · exact h1.trans (le_max_left 1 R)
  · push Not at h1
    have hzR : ‖z‖ ≤ R := by nlinarith
    exact hzR.trans (le_max_right 1 R)

end Alexander

section SphereInnerProduct

/-- The finite type of degree-`k` exponent vectors in `Fin n →₀ ℕ`. -/
abbrev HomogIdx (n k : ℕ) := {s : Fin n →₀ ℕ // s.degree = k}

/-- Equivalence between `HomogIdx n k` and `Finset.univ.finsuppAntidiag k`. -/
noncomputable def homogIdxEquivAntidiag (n k : ℕ) :
    HomogIdx n k ≃ (Finset.univ : Finset (Fin n)).finsuppAntidiag k :=
  Equiv.subtypeEquiv (Equiv.refl _) fun s ↦ by
    simp [Finset.mem_finsuppAntidiag, Finsupp.degree_eq_sum]

/-- `Fintype` instance on degree-`k` exponent vectors in `n` variables. -/
noncomputable scoped instance instFintypeHomogIdx (n k : ℕ) : Fintype (HomogIdx n k) :=
  Fintype.ofEquiv _ (homogIdxEquivAntidiag n k).symm

theorem card_homogIdx (n k : ℕ) :
    Fintype.card (HomogIdx n k) =
      Module.finrank ℂ (MvPolynomial.homogeneousSubmodule (Fin n) ℂ k) := by
  rw [TauCeti.finrank_homogeneousSubmodule, ← Nat.card_eq_fintype_card]
  rfl

/-- The $L^2(\Sigma)$ Hermitian inner product on the space $P(k, n)$ of complex homogeneous
polynomials of degree $k$ in $n$ variables, integrated against the $U(n)$-invariant probability
measure `uniformSphereMeasure` on the unit sphere $\Sigma \subset \mathbb{C}^n$. -/
noncomputable def sphereL2Inner {n k : ℕ}
    (P Q : MvPolynomial.homogeneousSubmodule (Fin n) ℂ k) : ℂ :=
  ∫ z : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
    star (MvPolynomial.eval (z : EuclideanSpace ℂ (Fin n)).ofLp P.1) *
      MvPolynomial.eval (z : EuclideanSpace ℂ (Fin n)).ofLp Q.1
    ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℂ (Fin n))

theorem sphereL2Inner_def {n k : ℕ}
    (P Q : MvPolynomial.homogeneousSubmodule (Fin n) ℂ k) :
    sphereL2Inner P Q =
      ∫ z : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
        star (MvPolynomial.eval (z : EuclideanSpace ℂ (Fin n)).ofLp P.1) *
          MvPolynomial.eval (z : EuclideanSpace ℂ (Fin n)).ofLp Q.1
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) := by
  rw [sphereL2Inner]

private lemma continuous_eval_mvPolynomial_sphere {n : ℕ} (p : MvPolynomial (Fin n) ℂ) :
    Continuous (fun z : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦
      MvPolynomial.eval (z : EuclideanSpace ℂ (Fin n)).ofLp p) := by
  have h1 : Continuous (fun z : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦
      (z : EuclideanSpace ℂ (Fin n)).ofLp) :=
    (PiLp.continuous_ofLp 2 _).comp continuous_subtype_val
  induction p using MvPolynomial.induction_on with
  | C a => simpa only [MvPolynomial.eval_C] using continuous_const
  | add p q hp hq =>
    have : (fun z : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦
        MvPolynomial.eval (z : EuclideanSpace ℂ (Fin n)).ofLp (p + q)) =
        fun z : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦
          MvPolynomial.eval (z : EuclideanSpace ℂ (Fin n)).ofLp p +
            MvPolynomial.eval (z : EuclideanSpace ℂ (Fin n)).ofLp q := by
      ext z; simp
    rw [this]; exact hp.add hq
  | mul_X p i hp =>
    have : (fun z : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦
        MvPolynomial.eval (z : EuclideanSpace ℂ (Fin n)).ofLp (p * MvPolynomial.X i)) =
        fun z : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦
          MvPolynomial.eval (z : EuclideanSpace ℂ (Fin n)).ofLp p *
            (z : EuclideanSpace ℂ (Fin n)).ofLp i := by
      ext z; simp
    rw [this]; exact hp.mul ((continuous_apply i).comp h1)

private lemma integrable_star_eval_mul_eval_sphere {n : ℕ} (p q : MvPolynomial (Fin n) ℂ) :
    Integrable (fun z : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦
      star (MvPolynomial.eval (z : EuclideanSpace ℂ (Fin n)).ofLp p) *
        MvPolynomial.eval (z : EuclideanSpace ℂ (Fin n)).ofLp q)
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℂ (Fin n))) :=
  ((continuous_eval_mvPolynomial_sphere p).star.mul
    (continuous_eval_mvPolynomial_sphere q)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

private noncomputable def unitaryToRealLinearIsometryEquiv {n : ℕ}
    (U : Matrix.unitaryGroup (Fin n) ℂ) :
    EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin n) :=
  let eℂ := Matrix.UnitaryGroup.toLinearIsometryEquiv U
  { toLinearEquiv := eℂ.toLinearEquiv.restrictScalars ℝ
    norm_map' := eℂ.norm_map' }

/-- $U(n)$-invariance of the $L^2(\Sigma)$ inner product: for any unitary matrix $U \in U(n)$,
substituting $z \mapsto U z$ preserves `sphereL2Inner`. -/
theorem sphereL2Inner_linearSubst_unitary {n k : ℕ}
    (U : Matrix.unitaryGroup (Fin n) ℂ)
    (P Q : MvPolynomial.homogeneousSubmodule (Fin n) ℂ k) :
    sphereL2Inner
      ⟨MvPolynomial.linearSubst (U : Matrix (Fin n) (Fin n) ℂ) P.1, P.2.linearSubst _⟩
      ⟨MvPolynomial.linearSubst (U : Matrix (Fin n) (Fin n) ℂ) Q.1, Q.2.linearSubst _⟩ =
      sphereL2Inner P Q := by
  let eℝ := unitaryToRealLinearIsometryEquiv U
  let g : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 →
      Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 :=
    Subtype.map eℝ fun x hx ↦ by simpa using hx
  have hmap : (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℂ (Fin n))).map g =
      TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) :=
    eℝ.map_uniformSphereMeasure
  have hg_meas : Measurable g := eℝ.continuous.measurable.subtype_map _
  have hcont : Continuous (fun z : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦
      star (MvPolynomial.eval (z : EuclideanSpace ℂ (Fin n)).ofLp P.1) *
        MvPolynomial.eval (z : EuclideanSpace ℂ (Fin n)).ofLp Q.1) :=
    (continuous_eval_mvPolynomial_sphere P.1).star.mul (continuous_eval_mvPolynomial_sphere Q.1)
  have hm := integral_map
    (μ := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℂ (Fin n)))
    hg_meas.aemeasurable hcont.aestronglyMeasurable
  rw [hmap] at hm
  rw [sphereL2Inner_def, sphereL2Inner_def, hm]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  dsimp only
  have hgz : (g z : EuclideanSpace ℂ (Fin n)).ofLp =
      (U : Matrix (Fin n) (Fin n) ℂ) *ᵥ (z : EuclideanSpace ℂ (Fin n)).ofLp := by
    change (Matrix.UnitaryGroup.toLinearIsometryEquiv U z.1).ofLp = _
    rw [Matrix.UnitaryGroup.toLinearIsometryEquiv_apply]
  rw [MvPolynomial.eval_linearSubst, MvPolynomial.eval_linearSubst, hgz]

theorem sphereL2Inner_conj_symm {n k : ℕ}
    (P Q : MvPolynomial.homogeneousSubmodule (Fin n) ℂ k) :
    starRingEnd ℂ (sphereL2Inner P Q) = sphereL2Inner Q P := by
  rw [sphereL2Inner_def, sphereL2Inner_def, ← integral_conj]
  exact integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by simp [mul_comm])

theorem sphereL2Inner_add_right {n k : ℕ}
    (P Q R : MvPolynomial.homogeneousSubmodule (Fin n) ℂ k) :
    sphereL2Inner P (Q + R) = sphereL2Inner P Q + sphereL2Inner P R := by
  simp only [sphereL2Inner_def, Submodule.coe_add, map_add, mul_add]
  exact integral_add (integrable_star_eval_mul_eval_sphere P.1 Q.1)
    (integrable_star_eval_mul_eval_sphere P.1 R.1)

theorem sphereL2Inner_smul_right {n k : ℕ} (c : ℂ)
    (P Q : MvPolynomial.homogeneousSubmodule (Fin n) ℂ k) :
    sphereL2Inner P (c • Q) = c * sphereL2Inner P Q := by
  simp only [sphereL2Inner_def, SetLike.val_smul]
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  dsimp only
  rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C]; ring

theorem sphereL2Inner_add_left {n k : ℕ}
    (P Q R : MvPolynomial.homogeneousSubmodule (Fin n) ℂ k) :
    sphereL2Inner (P + Q) R = sphereL2Inner P R + sphereL2Inner Q R := by
  apply starRingEnd ℂ |>.injective
  rw [map_add, sphereL2Inner_conj_symm, sphereL2Inner_conj_symm, sphereL2Inner_conj_symm,
    sphereL2Inner_add_right]

theorem sphereL2Inner_smul_left {n k : ℕ} (c : ℂ)
    (P Q : MvPolynomial.homogeneousSubmodule (Fin n) ℂ k) :
    sphereL2Inner (c • P) Q = starRingEnd ℂ c * sphereL2Inner P Q := by
  apply starRingEnd ℂ |>.injective
  rw [map_mul, Complex.conj_conj, sphereL2Inner_conj_symm, sphereL2Inner_conj_symm,
    sphereL2Inner_smul_right]

theorem sphereL2Inner_self_eq_integral_norm_sq {n k : ℕ}
    (P : MvPolynomial.homogeneousSubmodule (Fin n) ℂ k) :
    sphereL2Inner P P =
      ((∫ z : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
        ‖MvPolynomial.eval (z : EuclideanSpace ℂ (Fin n)).ofLp P.1‖ ^ 2
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) : ℝ) : ℂ) := by
  rw [sphereL2Inner_def, ← integral_complex_ofReal]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  dsimp only
  rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]

/-- Exact monomial $L^2(\Sigma)$ orthogonality for distinct multi-indices `α ≠ β`. -/
private lemma sphereL2Inner_monomial_ne {n : ℕ} {α β : Fin n →₀ ℕ} (hne : α ≠ β) :
    ∫ z : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
      star (MvPolynomial.eval (z : EuclideanSpace ℂ (Fin n)).ofLp
        (MvPolynomial.monomial α (1 : ℂ))) *
      MvPolynomial.eval (z : EuclideanSpace ℂ (Fin n)).ofLp
        (MvPolynomial.monomial β (1 : ℂ))
      ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) = 0 := by
  have hex : ∃ j : Fin n, α j ≠ β j := by by_contra h; push Not at h; exact hne (Finsupp.ext h)
  obtain ⟨j, hj⟩ := hex
  set d : ℤ := (β j : ℤ) - (α j : ℤ)
  have hd : d ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hj.symm)
  set θ : ℝ := Real.pi / (d : ℝ)
  set ζ : ℂ := Complex.exp (θ * Complex.I)
  have hζ_norm : ‖ζ‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have hζ_star : starRingEnd ℂ ζ * ζ = 1 := by rw [Complex.conj_mul', hζ_norm]; norm_num
  let diagEntry : Fin n → ℂ := fun i ↦ if i = j then ζ else 1
  let Umat : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal diagEntry
  have hUmem : Umat ∈ Matrix.unitaryGroup (Fin n) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    ext a b
    rw [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.one_apply]
    dsimp only [Umat]
    by_cases hab : a = b
    · subst hab
      rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, Finset.sum_eq_single a]
      · rw [Matrix.diagonal_apply_eq, Matrix.conjTranspose_apply, Matrix.diagonal_apply_eq]
        by_cases haj : a = j
        · simp only [diagEntry, haj, ↓reduceIte, Complex.star_def]; rw [mul_comm, hζ_star]
        · simp [diagEntry, haj]
      · intro c _ hca; rw [Matrix.diagonal_apply_ne _ (Ne.symm hca), zero_mul]
      · exact fun h ↦ absurd (Finset.mem_univ a) h
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hab]
      refine Finset.sum_eq_zero fun c _ ↦ ?_
      by_cases hac : a = c
      · subst hac; rw [Matrix.conjTranspose_apply, Matrix.diagonal_apply_ne _ (Ne.symm hab),
          star_zero, mul_zero]
      · rw [Matrix.diagonal_apply_ne _ hac, zero_mul]
  let U : Matrix.unitaryGroup (Fin n) ℂ := ⟨Umat, hUmem⟩
  let eℝ := unitaryToRealLinearIsometryEquiv U
  let g : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 →
      Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 :=
    Subtype.map eℝ fun x hx ↦ by simpa using hx
  have hmap : (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℂ (Fin n))).map g =
      TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) :=
    eℝ.map_uniformSphereMeasure
  have hcont : Continuous (fun z : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦
      star (MvPolynomial.eval (z : EuclideanSpace ℂ (Fin n)).ofLp
        (MvPolynomial.monomial α (1 : ℂ))) *
      MvPolynomial.eval (z : EuclideanSpace ℂ (Fin n)).ofLp
        (MvPolynomial.monomial β (1 : ℂ))) :=
    (continuous_eval_mvPolynomial_sphere _).star.mul (continuous_eval_mvPolynomial_sphere _)
  set I : ℂ := ∫ z : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
      star (MvPolynomial.eval (z : EuclideanSpace ℂ (Fin n)).ofLp
        (MvPolynomial.monomial α (1 : ℂ))) *
      MvPolynomial.eval (z : EuclideanSpace ℂ (Fin n)).ofLp
        (MvPolynomial.monomial β (1 : ℂ))
      ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) with hI_def
  have hI_eq : I = (star ζ ^ α j * ζ ^ β j) * I := by
    calc I = ∫ z : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
        star (MvPolynomial.eval (g z : EuclideanSpace ℂ (Fin n)).ofLp
          (MvPolynomial.monomial α (1 : ℂ))) *
        MvPolynomial.eval (g z : EuclideanSpace ℂ (Fin n)).ofLp
          (MvPolynomial.monomial β (1 : ℂ))
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) := by
          have hg_meas : Measurable g := eℝ.continuous.measurable.subtype_map _
          have hm := integral_map
            (μ := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℂ (Fin n)))
            hg_meas.aemeasurable hcont.aestronglyMeasurable
          rw [hmap] at hm
          rw [hI_def]
          exact hm
      _ = ∫ z : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
        (star ζ ^ α j * ζ ^ β j) *
        (star (MvPolynomial.eval (z : EuclideanSpace ℂ (Fin n)).ofLp
          (MvPolynomial.monomial α (1 : ℂ))) *
        MvPolynomial.eval (z : EuclideanSpace ℂ (Fin n)).ofLp
          (MvPolynomial.monomial β (1 : ℂ)))
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
          dsimp only
          have hgz (i : Fin n) : (g z : EuclideanSpace ℂ (Fin n)).ofLp i =
              diagEntry i * (z : EuclideanSpace ℂ (Fin n)).ofLp i := by
            change (Matrix.UnitaryGroup.toLinearIsometryEquiv U z.1).ofLp i = _
            rw [Matrix.UnitaryGroup.toLinearIsometryEquiv_apply]
            simp [U, Umat, Matrix.mulVec_diagonal]
          have hmon (γ : Fin n →₀ ℕ) :
              MvPolynomial.eval (g z : EuclideanSpace ℂ (Fin n)).ofLp
                (MvPolynomial.monomial γ (1 : ℂ)) =
              ζ ^ γ j * MvPolynomial.eval (z : EuclideanSpace ℂ (Fin n)).ofLp
                (MvPolynomial.monomial γ (1 : ℂ)) := by
            rw [MvPolynomial.eval_monomial, MvPolynomial.eval_monomial, one_mul, one_mul,
              Finsupp.prod_of_support_subset γ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _),
              Finsupp.prod_of_support_subset γ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _)]
            simp_rw [hgz, mul_pow, Finset.prod_mul_distrib]
            congr 1
            rw [Finset.prod_eq_single j]
            · simp [diagEntry]
            · intro i _ hij; simp [diagEntry, hij]
            · exact fun h ↦ absurd (Finset.mem_univ j) h
          rw [hmon α, hmon β, star_mul, star_pow]; ring
      _ = (star ζ ^ α j * ζ ^ β j) * I := integral_const_mul _ _
  have hphase : star ζ ^ α j * ζ ^ β j = -1 := by
    have hstarζ : star ζ = Complex.exp (-(θ * Complex.I)) := by
      rw [Complex.star_def, ← Complex.exp_conj]; simp
    rw [hstarζ, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
    have hexp : (α j : ℂ) * -(θ * Complex.I) + (β j : ℂ) * (θ * Complex.I) =
        Real.pi * Complex.I := by
      have hd_ne : (d : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hd
      have hsub : (β j : ℂ) - (α j : ℂ) = (d : ℂ) := by simp [d]
      calc (α j : ℂ) * -(θ * Complex.I) + (β j : ℂ) * (θ * Complex.I)
          = ((β j : ℂ) - (α j : ℂ)) * (θ * Complex.I) := by ring
        _ = (d : ℂ) * (((Real.pi : ℂ) / (d : ℂ)) * Complex.I) := by simp [hsub, θ]
        _ = Real.pi * Complex.I := by field_simp [hd_ne]
    rw [hexp, Complex.exp_pi_mul_I]
  rw [hphase] at hI_eq
  exact (mul_eq_zero.mp (show (2 : ℂ) * I = 0 by linear_combination hI_eq)).resolve_left two_ne_zero

private lemma integral_Ioi_pow_mul_exp_neg_sq (m : ℕ) :
    ∫ r in Ioi (0 : ℝ), r ^ (2 * m + 1) * Real.exp (-r ^ 2) = (m.factorial : ℝ) / 2 := by
  have h := integral_rpow_mul_exp_neg_rpow (p := 2) (q := (2 * m + 1 : ℝ))
    (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) m])
  have hcongr : ∫ r in Ioi (0 : ℝ), r ^ (2 * m + 1) * Real.exp (-r ^ 2) =
      ∫ r in Ioi (0 : ℝ), r ^ (2 * m + 1 : ℝ) * Real.exp (-r ^ (2 : ℝ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
    rw [Real.rpow_two, show (2 * m + 1 : ℝ) = ((2 * m + 1 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast]
  rw [hcongr, h, show ((2 * (m : ℝ) + 1 + 1) / 2) = (m : ℝ) + 1 by ring,
    Real.Gamma_nat_eq_factorial]
  ring

private lemma integral_complex_norm_pow_mul_exp_neg_norm_sq (a : ℕ) :
    ∫ w : ℂ, ‖w‖ ^ (2 * a) * Real.exp (-‖w‖ ^ 2) = Real.pi * (a.factorial : ℝ) := by
  have h := Complex.integral_rpow_mul_exp_neg_rpow (p := 2) (q := (2 * a : ℝ))
    (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) a])
  have hcongr : ∫ w : ℂ, ‖w‖ ^ (2 * a) * Real.exp (-‖w‖ ^ 2) =
      ∫ w : ℂ, ‖w‖ ^ (2 * a : ℝ) * Real.exp (-‖w‖ ^ (2 : ℝ)) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
    dsimp only
    rw [Real.rpow_two, show (2 * (a : ℝ)) = ((2 * a : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast]
  rw [hcongr, h, show ((2 * (a : ℝ) + 2) / 2) = (a : ℝ) + 1 by ring,
    Real.Gamma_nat_eq_factorial]
  ring

private lemma integrable_complex_norm_pow_mul_exp_neg_norm_sq (a : ℕ) :
    Integrable (fun w : ℂ ↦ ‖w‖ ^ (2 * a) * Real.exp (-‖w‖ ^ 2)) := by
  have h1 (k : ℕ) : Integrable (fun x : ℝ ↦ x ^ (2 * k) * Real.exp (-x ^ 2)) := by
    have hi := integrable_rpow_mul_exp_neg_mul_sq (b := 1) one_pos (s := (2 * k : ℝ))
      (by linarith [Nat.cast_nonneg (α := ℝ) k])
    refine hi.congr (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    simp only [neg_mul, one_mul]
    rw [show (2 * (k : ℝ)) = ((2 * k : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
  have h0 : Integrable (fun x : ℝ ↦ Real.exp (-x ^ 2)) := by simpa using h1 0
  have h2 : Integrable (fun p : ℝ × ℝ ↦
      (2 : ℝ) ^ a * (p.1 ^ (2 * a) * Real.exp (-p.1 ^ 2) * Real.exp (-p.2 ^ 2) +
        Real.exp (-p.1 ^ 2) * (p.2 ^ (2 * a) * Real.exp (-p.2 ^ 2)))) :=
    (((h1 a).mul_prod h0).add (h0.mul_prod (h1 a))).const_mul _
  have hmp : MeasurePreserving Complex.measurableEquivRealProd :=
    Complex.volume_preserving_equiv_real_prod
  rw [← hmp.integrable_comp_emb Complex.measurableEquivRealProd.measurableEmbedding] at h2
  refine h2.mono' (by fun_prop) (Filter.Eventually.of_forall fun w ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have hnsq : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hle : (w.re ^ 2 + w.im ^ 2) ^ a ≤ 2 ^ a * (w.re ^ (2 * a) + w.im ^ (2 * a)) := by
    have hmax : w.re ^ 2 + w.im ^ 2 ≤ 2 * max (w.re ^ 2) (w.im ^ 2) := by
      linarith [le_max_left (w.re ^ 2) (w.im ^ 2), le_max_right (w.re ^ 2) (w.im ^ 2)]
    calc (w.re ^ 2 + w.im ^ 2) ^ a
        ≤ (2 * max (w.re ^ 2) (w.im ^ 2)) ^ a := pow_le_pow_left₀ (by positivity) hmax a
      _ = 2 ^ a * max (w.re ^ 2) (w.im ^ 2) ^ a := mul_pow _ _ _
      _ ≤ 2 ^ a * (w.re ^ (2 * a) + w.im ^ (2 * a)) := by
          gcongr
          rcases le_total (w.re ^ 2) (w.im ^ 2) with h | h
          · rw [max_eq_right h, ← pow_mul]
            exact le_add_of_nonneg_left (by rw [pow_mul]; positivity)
          · rw [max_eq_left h, ← pow_mul]
            exact le_add_of_nonneg_right (by rw [pow_mul]; positivity)
  have hexp : Real.exp (-‖w‖ ^ 2) = Real.exp (-w.re ^ 2) * Real.exp (-w.im ^ 2) := by
    rw [hnsq, neg_add, Real.exp_add]
  dsimp only [Function.comp_apply]
  rw [Complex.measurableEquivRealProd_apply]
  calc ‖w‖ ^ (2 * a) * Real.exp (-‖w‖ ^ 2)
      = (w.re ^ 2 + w.im ^ 2) ^ a * (Real.exp (-w.re ^ 2) * Real.exp (-w.im ^ 2)) := by
          rw [pow_mul, hexp, hnsq]
    _ ≤ (2 ^ a * (w.re ^ (2 * a) + w.im ^ (2 * a))) *
          (Real.exp (-w.re ^ 2) * Real.exp (-w.im ^ 2)) :=
          mul_le_mul_of_nonneg_right hle (by positivity)
    _ = 2 ^ a * (w.re ^ (2 * a) * Real.exp (-w.re ^ 2) * Real.exp (-w.im ^ 2) +
          Real.exp (-w.re ^ 2) * (w.im ^ (2 * a) * Real.exp (-w.im ^ 2))) := by ring

/-- Exact monomial $L^2(\Sigma)$ squared norm on the unit sphere of $\mathbb{C}^n$ ($1 \le n$). -/
private lemma integral_norm_sq_monomial_sphere {n : ℕ} (hn : 1 ≤ n) (α : Fin n →₀ ℕ) :
    ∫ z : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
      ‖MvPolynomial.eval (z : EuclideanSpace ℂ (Fin n)).ofLp
        (MvPolynomial.monomial α (1 : ℂ))‖ ^ 2
      ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) =
    ((n - 1).factorial * ∏ i : Fin n, (α i).factorial : ℝ) /
      ((n - 1 + α.degree).factorial : ℝ) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  let f : EuclideanSpace ℂ (Fin n) → ℝ := fun z ↦
    ‖MvPolynomial.eval z.ofLp (MvPolynomial.monomial α (1 : ℂ))‖ ^ 2 * Real.exp (-‖z‖ ^ 2)
  have hf_eq (z : EuclideanSpace ℂ (Fin n)) :
      f z = ∏ i : Fin n, (‖z.ofLp i‖ ^ (2 * α i) * Real.exp (-‖z.ofLp i‖ ^ 2)) := by
    have hmon : ‖MvPolynomial.eval z.ofLp (MvPolynomial.monomial α (1 : ℂ))‖ ^ 2 =
        ∏ i : Fin n, ‖z.ofLp i‖ ^ (2 * α i) := by
      rw [MvPolynomial.eval_monomial, one_mul,
        Finsupp.prod_of_support_subset α (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _),
        norm_prod, ← Finset.prod_pow]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [norm_pow, ← pow_mul, mul_comm (α i) 2]
    change ‖MvPolynomial.eval z.ofLp (MvPolynomial.monomial α (1 : ℂ))‖ ^ 2 *
      Real.exp (-‖z‖ ^ 2) = _
    rw [hmon, EuclideanSpace.norm_sq_eq, ← Finset.sum_neg_distrib, Real.exp_sum,
      Finset.prod_mul_distrib]
  have hmp : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin n → ℂ)).symm :=
    PiLp.volume_preserving_symm_measurableEquiv_toLp (fun _ : Fin n ↦ ℂ)
  have hf_int_pi : Integrable (fun z : Fin n → ℂ ↦
      ∏ i : Fin n, (‖z i‖ ^ (2 * α i) * Real.exp (-‖z i‖ ^ 2))) :=
    Integrable.fintype_prod fun i ↦ integrable_complex_norm_pow_mul_exp_neg_norm_sq (α i)
  have hf_int : Integrable f :=
    ((hmp.integrable_comp_emb
      (MeasurableEquiv.toLp 2 (Fin n → ℂ)).symm.measurableEmbedding).mpr hf_int_pi).congr
      (Filter.Eventually.of_forall fun z ↦ (hf_eq z).symm)
  have hint_prod : ∫ z : EuclideanSpace ℂ (Fin n), f z =
      Real.pi ^ n * ∏ i : Fin n, ((α i).factorial : ℝ) := by
    calc ∫ z : EuclideanSpace ℂ (Fin n), f z
        = ∫ z : EuclideanSpace ℂ (Fin n),
            ∏ i : Fin n, (‖z.ofLp i‖ ^ (2 * α i) * Real.exp (-‖z.ofLp i‖ ^ 2)) :=
          integral_congr_ae (Filter.Eventually.of_forall hf_eq)
      _ = ∫ z : Fin n → ℂ, ∏ i : Fin n, (‖z i‖ ^ (2 * α i) * Real.exp (-‖z i‖ ^ 2)) :=
          hmp.integral_comp' (g := fun z : Fin n → ℂ ↦
            ∏ i : Fin n, (‖z i‖ ^ (2 * α i) * Real.exp (-‖z i‖ ^ 2)))
      _ = ∏ i : Fin n, ∫ w : ℂ, ‖w‖ ^ (2 * α i) * Real.exp (-‖w‖ ^ 2) :=
          integral_fintype_prod_volume_eq_prod (𝕜 := ℝ)
            (fun (i : Fin n) (w : ℂ) ↦ ‖w‖ ^ (2 * α i) * Real.exp (-‖w‖ ^ 2))
      _ = ∏ i : Fin n, (Real.pi * ((α i).factorial : ℝ)) :=
          Finset.prod_congr rfl fun i _ ↦ integral_complex_norm_pow_mul_exp_neg_norm_sq (α i)
      _ = Real.pi ^ n * ∏ i : Fin n, ((α i).factorial : ℝ) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hdim : Module.finrank ℝ (EuclideanSpace ℂ (Fin n)) = 2 * n := by
    rw [(TauCeti.complexEuclideanRealLinearIsometryEquiv n).toLinearEquiv.finrank_eq,
      finrank_euclideanSpace_fin]
  have hpolar : ∫ z : EuclideanSpace ℂ (Fin n), f z =
      (((n - 1 + α.degree).factorial : ℝ) / 2) *
      (∫ u : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
        ‖MvPolynomial.eval (u : EuclideanSpace ℂ (Fin n)).ofLp
          (MvPolynomial.monomial α (1 : ℂ))‖ ^ 2 ∂(volume : Measure _).toSphere) := by
    rw [TauCeti.integral_eq_integral_toSphere_integral_Ioi f hf_int, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
    dsimp only
    have hsmul (r : ℝ) (hr : 0 < r) :
        r ^ (Module.finrank ℝ (EuclideanSpace ℂ (Fin n)) - 1) •
          f (r • (u : EuclideanSpace ℂ (Fin n))) =
        (r ^ (2 * (n - 1 + α.degree) + 1) * Real.exp (-r ^ 2)) *
          ‖MvPolynomial.eval (u : EuclideanSpace ℂ (Fin n)).ofLp
            (MvPolynomial.monomial α (1 : ℂ))‖ ^ 2 := by
      have hru_norm : ‖r • (u : EuclideanSpace ℂ (Fin n))‖ ^ 2 = r ^ 2 := by
        rw [norm_smul, Real.norm_of_nonneg hr.le, mem_sphere_zero_iff_norm.mp u.2, mul_one]
      have hmon_scale :
          ‖MvPolynomial.eval (r • (u : EuclideanSpace ℂ (Fin n))).ofLp
            (MvPolynomial.monomial α (1 : ℂ))‖ ^ 2 =
          r ^ (2 * α.degree) *
            ‖MvPolynomial.eval (u : EuclideanSpace ℂ (Fin n)).ofLp
              (MvPolynomial.monomial α (1 : ℂ))‖ ^ 2 := by
        have heval : MvPolynomial.eval (r • (u : EuclideanSpace ℂ (Fin n))).ofLp
            (MvPolynomial.monomial α (1 : ℂ)) =
            (r : ℂ) ^ α.degree *
              MvPolynomial.eval (u : EuclideanSpace ℂ (Fin n)).ofLp
                (MvPolynomial.monomial α (1 : ℂ)) := by
          rw [MvPolynomial.eval_monomial, MvPolynomial.eval_monomial, one_mul, one_mul]
          have hcoord (i : Fin n) :
              (r • (u : EuclideanSpace ℂ (Fin n))).ofLp i =
                (r : ℂ) * (u : EuclideanSpace ℂ (Fin n)).ofLp i := by
            simp [Complex.real_smul]
          simp_rw [hcoord, Finsupp.prod, mul_pow, Finset.prod_mul_distrib,
            Finset.prod_pow_eq_pow_sum]
          rfl
        rw [heval, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr.le,
          mul_pow, ← pow_mul, mul_comm α.degree 2]
      simp only [f, smul_eq_mul, hru_norm, hmon_scale]
      have hexp_eq : Module.finrank ℝ (EuclideanSpace ℂ (Fin n)) - 1 + 2 * α.degree =
          2 * (n - 1 + α.degree) + 1 := by rw [hdim]; omega
      calc r ^ (Module.finrank ℝ (EuclideanSpace ℂ (Fin n)) - 1) *
            (r ^ (2 * α.degree) *
              ‖MvPolynomial.eval (u : EuclideanSpace ℂ (Fin n)).ofLp
                (MvPolynomial.monomial α (1 : ℂ))‖ ^ 2 * Real.exp (-r ^ 2))
          = (r ^ (Module.finrank ℝ (EuclideanSpace ℂ (Fin n)) - 1) * r ^ (2 * α.degree)) *
              Real.exp (-r ^ 2) *
              ‖MvPolynomial.eval (u : EuclideanSpace ℂ (Fin n)).ofLp
                (MvPolynomial.monomial α (1 : ℂ))‖ ^ 2 := by ring
        _ = (r ^ (2 * (n - 1 + α.degree) + 1) * Real.exp (-r ^ 2)) *
              ‖MvPolynomial.eval (u : EuclideanSpace ℂ (Fin n)).ofLp
                (MvPolynomial.monomial α (1 : ℂ))‖ ^ 2 := by rw [← pow_add, hexp_eq]
    rw [setIntegral_congr_fun measurableSet_Ioi hsmul, integral_mul_const,
      integral_Ioi_pow_mul_exp_neg_sq, mul_comm]
  have hsurf : ((volume : Measure (EuclideanSpace ℂ (Fin n))).toSphere univ).toReal =
      2 * Real.pi ^ n / ((n - 1).factorial : ℝ) := by
    rw [TauCeti.toSphere_volume_apply_univ, hdim,
      show ((2 * n : ℕ) : ℝ) / 2 = (n : ℝ) by push_cast; ring,
      show (n : ℝ) = ((n - 1 : ℕ) : ℝ) + 1 by exact_mod_cast (Nat.sub_add_cancel hn).symm,
      Real.Gamma_nat_eq_factorial, ← show (n : ℝ) = ((n - 1 : ℕ) : ℝ) + 1 by
        exact_mod_cast (Nat.sub_add_cancel hn).symm,
      Real.rpow_natCast, ENNReal.toReal_ofReal (by positivity)]
  have hunif : ∫ u : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
      ‖MvPolynomial.eval (u : EuclideanSpace ℂ (Fin n)).ofLp
        (MvPolynomial.monomial α (1 : ℂ))‖ ^ 2
      ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) =
      (((volume : Measure (EuclideanSpace ℂ (Fin n))).toSphere univ).toReal)⁻¹ *
      ∫ u : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
        ‖MvPolynomial.eval (u : EuclideanSpace ℂ (Fin n)).ofLp
          (MvPolynomial.monomial α (1 : ℂ))‖ ^ 2
        ∂(volume : Measure (EuclideanSpace ℂ (Fin n))).toSphere := by
    rw [TauCeti.Probability.uniformSphereMeasure_def, integral_smul_measure, ENNReal.toReal_inv,
      smul_eq_mul]
  have hfac_ne : ((n - 1 + α.degree).factorial : ℝ) ≠ 0 := by positivity
  have hpi_ne : Real.pi ^ n ≠ 0 := by positivity
  have htoSphere : ∫ u : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
      ‖MvPolynomial.eval (u : EuclideanSpace ℂ (Fin n)).ofLp
        (MvPolynomial.monomial α (1 : ℂ))‖ ^ 2
      ∂(volume : Measure (EuclideanSpace ℂ (Fin n))).toSphere =
      (2 * Real.pi ^ n * ∏ i : Fin n, ((α i).factorial : ℝ)) /
        ((n - 1 + α.degree).factorial : ℝ) := by
    have heq := hint_prod.symm.trans hpolar
    field_simp [hfac_ne] at heq ⊢
    linarith
  rw [hunif, hsurf, htoSphere]
  push_cast
  field_simp [hfac_ne, hpi_ne]

/-- Exact monomial $L^2(\Sigma)$ inner product formula for `1 ≤ n` and homogeneous monomials
`α, β` of degree `k`:
`⟪z^α, z^β⟫_{L^2(Σ)} = if α = β then (n - 1)! (∏ α_i!) / (n - 1 + k)! else 0`. -/
theorem sphereL2Inner_monomial {n k : ℕ} (hn : 1 ≤ n) (α β : HomogIdx n k) :
    sphereL2Inner (TauCeti.homogeneousMonomialBasis (R := ℂ) k α)
      (TauCeti.homogeneousMonomialBasis (R := ℂ) k β) =
      if α = β then
        (((n - 1).factorial * ∏ i : Fin n, (α.1 i).factorial : ℕ) : ℂ) /
          ((n - 1 + k).factorial : ℂ)
      else 0 := by
  by_cases h : α = β
  · subst h
    rw [ite_eq_left_iff.mpr fun hn' ↦ absurd rfl hn', sphereL2Inner_self_eq_integral_norm_sq]
    simp only [TauCeti.coe_homogeneousMonomialBasis]
    rw [integral_norm_sq_monomial_sphere hn α.1, α.2]
    push_cast; rfl
  · rw [ite_eq_right_iff.mpr fun heq ↦ absurd heq h, sphereL2Inner_def]
    simp only [TauCeti.coe_homogeneousMonomialBasis]
    exact sphereL2Inner_monomial_ne (fun heq ↦ h (Subtype.ext heq))

/-- Explicit positive $L^2(\Sigma)$ normalization constant `c_α` for a multi-index `α` of degree `k`
in `n` variables, satisfying `‖c_α z^α‖_{L^2(Σ)} = 1`. -/
noncomputable def monomialSphereNormConst (n k : ℕ) (α : HomogIdx n k) : ℝ :=
  Real.sqrt (((n - 1 + k).factorial : ℝ) /
    (((n - 1).factorial * ∏ i : Fin n, (α.1 i).factorial : ℕ) : ℝ))

theorem monomialSphereNormConst_def (n k : ℕ) (α : HomogIdx n k) :
    monomialSphereNormConst n k α =
      Real.sqrt (((n - 1 + k).factorial : ℝ) /
        (((n - 1).factorial * ∏ i : Fin n, (α.1 i).factorial : ℕ) : ℝ)) := by
  rw [monomialSphereNormConst]

theorem monomialSphereNormConst_pos (n k : ℕ) (α : HomogIdx n k) :
    0 < monomialSphereNormConst n k α := by
  rw [monomialSphereNormConst_def]
  exact Real.sqrt_pos.mpr (div_pos (Nat.cast_pos.mpr (Nat.factorial_pos _))
    (Nat.cast_pos.mpr (Nat.mul_pos (Nat.factorial_pos _)
      (Finset.prod_pos fun _ _ ↦ Nat.factorial_pos _))))

theorem monomialSphereNormConst_sq (n k : ℕ) (α : HomogIdx n k) :
    monomialSphereNormConst n k α ^ 2 =
      ((n - 1 + k).factorial : ℝ) /
        (((n - 1).factorial * ∏ i : Fin n, (α.1 i).factorial : ℕ) : ℝ) := by
  rw [monomialSphereNormConst_def, Real.sq_sqrt (by positivity)]

theorem sphereL2Inner_sum_left {n k : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial.homogeneousSubmodule (Fin n) ℂ k)
    (R : MvPolynomial.homogeneousSubmodule (Fin n) ℂ k) :
    sphereL2Inner (∑ α ∈ s, f α) R = ∑ α ∈ s, sphereL2Inner (f α) R := by
  classical
  induction s using Finset.induction with
  | empty => simp [sphereL2Inner_def]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, sphereL2Inner_add_left, ih]

theorem sphereL2Inner_sum_right {n k : ℕ} {ι : Type*} (s : Finset ι)
    (R : MvPolynomial.homogeneousSubmodule (Fin n) ℂ k)
    (f : ι → MvPolynomial.homogeneousSubmodule (Fin n) ℂ k) :
    sphereL2Inner R (∑ β ∈ s, f β) = ∑ β ∈ s, sphereL2Inner R (f β) := by
  classical
  induction s using Finset.induction with
  | empty => simp [sphereL2Inner_def]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, sphereL2Inner_add_right, ih]

/-- Expansion of `sphereL2Inner P Q` in the monomial basis of `P(k, n)`. -/
theorem sphereL2Inner_eq_sum_coeff {n k : ℕ} (hn : 1 ≤ n)
    (P Q : MvPolynomial.homogeneousSubmodule (Fin n) ℂ k) :
    sphereL2Inner P Q =
      ∑ α : HomogIdx n k,
        starRingEnd ℂ (P.1.coeff α.1) * Q.1.coeff α.1 *
          ((((n - 1).factorial * ∏ i : Fin n, (α.1 i).factorial : ℕ) : ℂ) /
            ((n - 1 + k).factorial : ℂ)) := by
  let b := TauCeti.homogeneousMonomialBasis (σ := Fin n) (R := ℂ) k
  have hP : P = ∑ α : HomogIdx n k, P.1.coeff α.1 • b α := by
    conv_lhs => rw [← b.sum_repr P]
    exact Finset.sum_congr rfl fun α _ ↦ by rw [TauCeti.homogeneousMonomialBasis_repr_apply]
  have hQ : Q = ∑ β : HomogIdx n k, Q.1.coeff β.1 • b β := by
    conv_lhs => rw [← b.sum_repr Q]
    exact Finset.sum_congr rfl fun β _ ↦ by rw [TauCeti.homogeneousMonomialBasis_repr_apply]
  conv_lhs => rw [hP, hQ]
  rw [sphereL2Inner_sum_left]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [sphereL2Inner_sum_right, Finset.sum_eq_single α]
  · rw [sphereL2Inner_smul_left, sphereL2Inner_smul_right, sphereL2Inner_monomial hn α α,
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h]; ring
  · intro β _ hβα
    rw [sphereL2Inner_smul_left, sphereL2Inner_smul_right, sphereL2Inner_monomial hn α β,
      ite_eq_right_iff.mpr fun h ↦ absurd h hβα.symm, mul_zero, mul_zero]
  · exact fun h ↦ absurd (Finset.mem_univ α) h

/-- Positive definiteness of `sphereL2Inner` for `1 ≤ n`: `sphereL2Inner P P = 0 ↔ P = 0`. -/
theorem sphereL2Inner_self_eq_zero_iff {n k : ℕ} (hn : 1 ≤ n)
    (P : MvPolynomial.homogeneousSubmodule (Fin n) ℂ k) :
    sphereL2Inner P P = 0 ↔ P = 0 := by
  constructor
  · intro h0
    rw [sphereL2Inner_eq_sum_coeff hn P P] at h0
    have hre := congrArg Complex.re h0
    simp only [Complex.zero_re, Complex.re_sum] at hre
    have hterm (α : HomogIdx n k) :
        (starRingEnd ℂ (P.1.coeff α.1) * P.1.coeff α.1 *
          ((((n - 1).factorial * ∏ i : Fin n, (α.1 i).factorial : ℕ) : ℂ) /
            ((n - 1 + k).factorial : ℂ))).re =
        ‖P.1.coeff α.1‖ ^ 2 *
          ((((n - 1).factorial * ∏ i : Fin n, (α.1 i).factorial : ℕ) : ℝ) /
            ((n - 1 + k).factorial : ℝ)) := by
      rw [Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_natCast,
        ← Complex.ofReal_natCast, ← Complex.ofReal_div, ← Complex.ofReal_mul, Complex.ofReal_re]
    simp_rw [hterm] at hre
    have hall (α : HomogIdx n k) : P.1.coeff α.1 = 0 := by
      have hα := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ by positivity).mp hre α
        (Finset.mem_univ α)
      have hpos : (0 : ℝ) <
          (((n - 1).factorial * ∏ i : Fin n, (α.1 i).factorial : ℕ) : ℝ) /
            ((n - 1 + k).factorial : ℝ) :=
        div_pos (Nat.cast_pos.mpr (Nat.mul_pos (Nat.factorial_pos _)
          (Finset.prod_pos fun _ _ ↦ Nat.factorial_pos _)))
          (Nat.cast_pos.mpr (Nat.factorial_pos _))
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hα).resolve_right hpos.ne'))
    apply Subtype.ext; ext s
    by_cases hs : s.degree = k
    · exact hall ⟨s, hs⟩
    · exact P.2.coeff_eq_zero (by simpa [Finsupp.degree] using hs)
  · rintro rfl; simp [sphereL2Inner_def]

/-- Orthonormality of a family of complex homogeneous polynomials for `sphereL2Inner`. -/
def IsSphereOrthonormal {n k : ℕ} {ι : Type*}
    (f : ι → MvPolynomial.homogeneousSubmodule (Fin n) ℂ k) : Prop :=
  ∀ i j : ι, (i = j → sphereL2Inner (f i) (f j) = 1) ∧ (i ≠ j → sphereL2Inner (f i) (f j) = 0)

theorem isSphereOrthonormal_iff {n k : ℕ} {ι : Type*}
    (f : ι → MvPolynomial.homogeneousSubmodule (Fin n) ℂ k) :
    IsSphereOrthonormal f ↔
      ∀ i j : ι, (i = j → sphereL2Inner (f i) (f j) = 1) ∧
        (i ≠ j → sphereL2Inner (f i) (f j) = 0) :=
  Iff.rfl

/-- The normalized monomials `(c_α z^α)_{|α|=k}` form an orthonormal basis of `P(k, n)` with
respect to `sphereL2Inner`. -/
theorem isSphereOrthonormal_normalizedMonomials {n k : ℕ} (hn : 1 ≤ n) :
    IsSphereOrthonormal
      (fun α : HomogIdx n k ↦
        (monomialSphereNormConst n k α : ℂ) •
          TauCeti.homogeneousMonomialBasis (R := ℂ) k α) := by
  intro α β
  rw [sphereL2Inner_smul_left, sphereL2Inner_smul_right, sphereL2Inner_monomial hn α β]
  constructor
  · rintro rfl
    rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, Complex.conj_ofReal, ← mul_assoc,
      ← Complex.ofReal_mul, ← sq, monomialSphereNormConst_sq]
    have hden : ((((n - 1).factorial * ∏ i : Fin n, (α.1 i).factorial : ℕ) : ℝ)) ≠ 0 :=
      ne_of_gt (Nat.cast_pos.mpr (Nat.mul_pos (Nat.factorial_pos _)
        (Finset.prod_pos fun _ _ ↦ Nat.factorial_pos _)))
    have hnum : ((n - 1 + k).factorial : ℝ) ≠ 0 := by positivity
    push_cast; field_simp [hden, hnum]
  · intro hne
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, mul_zero, mul_zero]

end SphereInnerProduct

end Papers.arxiv_2107_08081
