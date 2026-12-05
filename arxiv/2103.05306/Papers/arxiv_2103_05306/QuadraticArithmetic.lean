module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josep M. Brunat, Joan-Carles Lario, "A
   problem on concatenated integers", arXiv:2103.05306 (v1), https://arxiv.org/abs/2103.05306v1.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_05306.Concatenation
public import Mathlib.NumberTheory.Zsqrtd.Basic
public import Mathlib.RingTheory.DedekindDomain.Basic
public import Mathlib.RingTheory.DedekindDomain.Ideal.Basic
public import PaperLib.NumberTheory.Zsqrtd.SignedPell

import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Arithmetic of $\mathbb{Z}[\sqrt{10}]$: Units, Dedekind Structure, and Factorization of $3$

This module formalizes the first part of Section 2 of Josep M. Brunat and Joan-Carles Lario,
*A problem on concatenated integers* (`arXiv:2103.05306v1`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2103.05306».mem_solSet_iff_pell`: completing-the-square equivalence
  $(x, y) \in \mathcal{S} \iff 1 \le y < x \land (2x + 1)^2 - 10(2y + 1)^2 = -9$.
- `Papers.«arxiv-2103.05306».eps`, `Papers.«arxiv-2103.05306».phi`,
  `Papers.«arxiv-2103.05306».fundZsqrtd_ten`, `Papers.«arxiv-2103.05306».isUnit_zsqrtd_ten_iff`:
  the fundamental unit $\varepsilon = 3 + \sqrt{10}$, $\varphi = \varepsilon^2 = 19 + 6\sqrt{10}$,
  identification with `Pell.fundZsqrtd 10`, and characterization of
  $(\mathbb{Z}[\sqrt{10}])^\times$.
- `Papers.«arxiv-2103.05306».isDedekindDomain_zsqrtd_ten`: Dedekind domain structure on
  $\mathbb{Z}[\sqrt{10}]$.
- `Papers.«arxiv-2103.05306».primeIdeal1`, `Papers.«arxiv-2103.05306».primeIdeal2`,
  `Papers.«arxiv-2103.05306».span_three_eq_primeIdeal1_mul_primeIdeal2`,
  `Papers.«arxiv-2103.05306».primeIdeal1_sq`, `Papers.«arxiv-2103.05306».primeIdeal2_sq`:
  Lemma 2 (i)–(iii) (`\label{factor}`) on the prime ideal factorization of $\langle 3 \rangle$
  in $\mathbb{Z}[\sqrt{10}]$.

## Source correspondence

- `main.tex`, Section 2 (`\label{sPell}`, `\label{ab}`,
  `\label{factor}` (i)–(iii)), lines 219–304.
-/

@[expose] public section

namespace Papers.arxiv_2103_05306

/-! ### Completing the square and norm equation in $\mathbb{Z}[\sqrt{10}]$ -/

/-- Completing the square (`\label{ab}`): $(x, y) \in \mathcal{S}$ if and only if
$1 \le y < x$ and $(2x + 1)^2 - 10(2y + 1)^2 = -9$. -/
theorem mem_solSet_iff_pell (x y : ℤ) :
    (x, y) ∈ solSet ↔ 1 ≤ y ∧ y < x ∧ (2 * x + 1) ^ 2 - 10 * (2 * y + 1) ^ 2 = -9 := by
  rw [mem_solSet_iff]
  refine ⟨fun ⟨hy, hxy, heq⟩ ↦ ⟨hy, hxy, ?_⟩, fun ⟨hy, hxy, heq⟩ ↦ ⟨hy, hxy, ?_⟩⟩
  · linear_combination 4 * heq
  · have h4 : 4 * (x * (x + 1)) = 4 * (10 * y * (y + 1)) := by linear_combination heq
    linarith

/-- Norm correspondence in $\mathbb{Z}[\sqrt{10}]$: $\mathrm{N}(a + b\sqrt{10}) = a^2 - 10b^2$. -/
theorem norm_mk_zsqrtd_ten_iff (a b : ℤ) :
    (⟨a, b⟩ : Zsqrtd 10).norm = -9 ↔ a ^ 2 - 10 * b ^ 2 = -9 := by
  rw [Zsqrtd.norm_def]
  constructor <;> intro h <;> linear_combination h

/-- Reformulation of `mem_solSet_iff_pell` in terms of the $\mathbb{Z}[\sqrt{10}]$-norm. -/
theorem mem_solSet_iff_norm (x y : ℤ) :
    (x, y) ∈ solSet ↔ 1 ≤ y ∧ y < x ∧ (⟨2 * x + 1, 2 * y + 1⟩ : Zsqrtd 10).norm = -9 := by
  rw [mem_solSet_iff_pell, norm_mk_zsqrtd_ten_iff]

/-! ### Fundamental unit $\varepsilon = 3 + \sqrt{10}$ and unit group of $\mathbb{Z}[\sqrt{10}]$ -/

/-- The fundamental unit $\varepsilon = 3 + \sqrt{10} \in \mathbb{Z}[\sqrt{10}]$. -/
def eps : Zsqrtd 10 := ⟨3, 1⟩

/-- The square $\varphi = \varepsilon^2 = 19 + 6\sqrt{10} \in \mathbb{Z}[\sqrt{10}]$. -/
def phi : Zsqrtd 10 := ⟨19, 6⟩

/-- Definitional unfolding of `eps`. -/
lemma eps_def : eps = ⟨3, 1⟩ := rfl

/-- Definitional unfolding of `phi`. -/
lemma phi_def : phi = ⟨19, 6⟩ := rfl

/-- The norm of $\varepsilon = 3 + \sqrt{10}$ equals $-1$. -/
theorem eps_norm : eps.norm = -1 := by decide

/-- $\varepsilon = 3 + \sqrt{10}$ is a unit in $\mathbb{Z}[\sqrt{10}]$. -/
theorem isUnit_eps : IsUnit eps :=
  Zsqrtd.isUnit_iff_isSignedPellSolution.mpr (Or.inr (by decide))

/-- $\varepsilon^2 = \varphi = 19 + 6\sqrt{10}$. -/
theorem eps_sq : eps ^ 2 = phi := by decide

/-- The norm of $\varphi = 19 + 6\sqrt{10}$ equals $1$. -/
theorem phi_norm : phi.norm = 1 := by decide

/-- `Pell.fundZsqrtd 10` equals $\varepsilon = 3 + \sqrt{10}$. -/
theorem fundZsqrtd_ten : Pell.fundZsqrtd 10 = eps := by
  have hxy := Pell.fundX_and_fundY_eq_of_isSignedPellSolution_one
    (by decide : (2 : ℤ) ≤ 10) (Or.inr (by decide) : Pell.IsSignedPellSolution 10 3 1)
    (by decide : (1 : ℤ) ≤ 3)
  ext
  · exact hxy.1
  · exact hxy.2

private lemma not_isSquare_ten : ¬ IsSquare (10 : ℤ) :=
  Pell.not_isSquare_of_pos_isSignedPellSolution (by decide : (2 : ℤ) ≤ 10)
    (by decide : (1 : ℤ) ≤ 1) (Or.inr (by decide) : Pell.IsSignedPellSolution 10 3 1)

private lemma zsqrtd_ten_nonsquare : ∀ n : ℤ, (10 : ℤ) ≠ n * n := by
  intro n hn
  exact not_isSquare_ten ⟨n, hn⟩

private lemma star_eps_eq_neg_inv :
    star eps = -((isUnit_eps.unit⁻¹ : (Zsqrtd 10)ˣ) : Zsqrtd 10) := by
  have hinv : ((isUnit_eps.unit⁻¹ : (Zsqrtd 10)ˣ) : Zsqrtd 10) = -star eps := by
    calc ((isUnit_eps.unit⁻¹ : (Zsqrtd 10)ˣ) : Zsqrtd 10)
        = 1 * ((isUnit_eps.unit⁻¹ : (Zsqrtd 10)ˣ) : Zsqrtd 10) := (one_mul _).symm
      _ = (-star eps * eps) * ((isUnit_eps.unit⁻¹ : (Zsqrtd 10)ˣ) : Zsqrtd 10) := by
          rw [show (-star eps : Zsqrtd 10) * eps = 1 by decide]
      _ = -star eps * ((isUnit_eps.unit * isUnit_eps.unit⁻¹ : (Zsqrtd 10)ˣ) : Zsqrtd 10) := by
          rw [mul_assoc]; rfl
      _ = -star eps := by simp
  rw [hinv, neg_neg]

private lemma star_eps_pow (k : ℕ) :
    ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
      star (eps ^ k) = s • ((isUnit_eps.unit ^ (-(k : ℤ)) : (Zsqrtd 10)ˣ) : Zsqrtd 10) := by
  have hpow : star (eps ^ k) =
      (-1 : ℤ) ^ k • ((isUnit_eps.unit ^ (-(k : ℤ)) : (Zsqrtd 10)ˣ) : Zsqrtd 10) := by
    rw [star_pow, star_eps_eq_neg_inv, neg_pow, zpow_neg, zpow_natCast, ← inv_pow,
      Units.val_pow_eq_pow_val, zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
  rcases neg_one_pow_eq_or ℤ k with h | h
  · exact ⟨1, Or.inl rfl, by rw [h] at hpow; exact hpow⟩
  · exact ⟨-1, Or.inr rfl, by rw [h] at hpow; exact hpow⟩

/-- Characterization of the unit group $(\mathbb{Z}[\sqrt{10}])^\times = \{\pm 1\} \times
\langle \varepsilon \rangle$. -/
theorem isUnit_zsqrtd_ten_iff (z : Zsqrtd 10) :
    IsUnit z ↔
      ∃ (s : ℤ) (n : ℤ), (s = 1 ∨ s = -1) ∧
        z = s • ((isUnit_eps.unit ^ n : (Zsqrtd 10)ˣ) : Zsqrtd 10) := by
  refine ⟨fun hz ↦ ?_, ?_⟩
  · have hsol : Pell.IsSignedPellSolution 10 z.re z.im :=
      Zsqrtd.isUnit_iff_isSignedPellSolution.mp hz
    by_cases him : z.im = 0
    · have hre : z.re ^ 2 = 1 := by
        rcases hsol with h1 | h1
        · rw [him] at h1; linarith
        · rw [him] at h1; nlinarith [sq_nonneg z.re]
      rcases sq_eq_one_iff.mp hre with h1 | hm1
      · refine ⟨1, 0, Or.inl rfl, ?_⟩
        ext <;> simp [h1, him]
      · refine ⟨-1, 0, Or.inr rfl, ?_⟩
        ext <;> simp [hm1, him]
    · have hre0 : z.re ≠ 0 := by
        intro h0
        have him_sq : 1 ≤ z.im ^ 2 := sq_pos_of_ne_zero him
        rcases hsol with h1 | h1 <;> rw [h0] at h1 <;> linarith
      obtain ⟨k, _, hxk, hyk⟩ :=
        (Pell.isSignedPellSolution_pos_iff_exists_pell (by decide : (2 : ℤ) ≤ 10)
          not_isSquare_ten).mp ⟨Int.one_le_abs hre0, Int.one_le_abs him, hsol.abs⟩
      have hek : (⟨Pell.pellX 10 k, Pell.pellY 10 k⟩ : Zsqrtd 10) = eps ^ k := by
        rw [Pell.pellX_def, Pell.pellY_def, fundZsqrtd_ten]
      have hre_abs : |z.re| = (eps ^ k).re := by rw [hxk, ← hek]
      have him_abs : |z.im| = (eps ^ k).im := by rw [hyk, ← hek]
      have hval_k : ((isUnit_eps.unit ^ k : (Zsqrtd 10)ˣ) : Zsqrtd 10) = eps ^ k := rfl
      rcases abs_cases z.re with ⟨hre_eq, _⟩ | ⟨hre_eq, _⟩ <;>
        rcases abs_cases z.im with ⟨him_eq, _⟩ | ⟨him_eq, _⟩
      · refine ⟨1, k, Or.inl rfl, ?_⟩
        rw [one_zsmul, zpow_natCast, hval_k]
        ext <;> omega
      · obtain ⟨s, hs, hstar⟩ := star_eps_pow k
        refine ⟨s, -(k : ℤ), hs, ?_⟩
        rw [← hstar]
        ext
        · change z.re = (eps ^ k).re; omega
        · change z.im = -(eps ^ k).im; omega
      · obtain ⟨s, hs, hstar⟩ := star_eps_pow k
        refine ⟨-s, -(k : ℤ), ?_, ?_⟩
        · rcases hs with rfl | rfl <;> simp
        · rw [neg_smul, ← hstar]
          ext
          · change z.re = -(eps ^ k).re; omega
          · change z.im = -(-(eps ^ k).im); omega
      · refine ⟨-1, k, Or.inr rfl, ?_⟩
        rw [neg_one_zsmul, zpow_natCast, hval_k]
        ext
        · change z.re = -(eps ^ k).re; omega
        · change z.im = -(eps ^ k).im; omega
  · rintro ⟨s, n, hs, rfl⟩
    have hu : IsUnit ((isUnit_eps.unit ^ n : (Zsqrtd 10)ˣ) : Zsqrtd 10) := Units.isUnit _
    rcases hs with rfl | rfl
    · simp [hu]
    · simp [hu]

/-! ### Dedekind domain structure of $\mathbb{Z}[\sqrt{10}]$ -/

private theorem isIntegral_zsqrtd_ten (z : Zsqrtd 10) : IsIntegral ℤ z := by
  refine ⟨Polynomial.X ^ 2 - Polynomial.C (2 * z.re) * Polynomial.X + Polynomial.C z.norm, ?_, ?_⟩
  · have hdeg1 : (Polynomial.C (2 * z.re) * Polynomial.X).degree <
        (Polynomial.X ^ 2 : Polynomial ℤ).degree := by
      calc (Polynomial.C (2 * z.re) * Polynomial.X).degree
          ≤ (Polynomial.C (2 * z.re)).degree + Polynomial.X.degree :=
            Polynomial.degree_mul_le _ _
        _ ≤ 0 + 1 := add_le_add Polynomial.degree_C_le Polynomial.degree_X_le
        _ < (Polynomial.X ^ 2 : Polynomial ℤ).degree := by simp
    have hmon1 : (Polynomial.X ^ 2 - Polynomial.C (2 * z.re) * Polynomial.X : Polynomial ℤ).Monic :=
      (Polynomial.monic_X_pow 2).sub_of_left hdeg1
    refine hmon1.add_of_left ?_
    calc (Polynomial.C z.norm).degree ≤ 0 := Polynomial.degree_C_le
      _ < (Polynomial.X ^ 2 - Polynomial.C (2 * z.re) * Polynomial.X : Polynomial ℤ).degree := by
          rw [Polynomial.degree_sub_eq_left_of_degree_lt hdeg1]
          simp
  · simp only [Polynomial.eval₂_add, Polynomial.eval₂_sub,
      Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X, sq]
    ext
    · simp [Zsqrtd.norm_def]; ring
    · simp; ring

private lemma algebra_isIntegral_zsqrtd_ten : Algebra.IsIntegral ℤ (Zsqrtd 10) :=
  ⟨isIntegral_zsqrtd_ten⟩

private lemma algebra_finiteType_zsqrtd_ten : Algebra.FiniteType ℤ (Zsqrtd 10) := by
  refine ⟨⟨{Zsqrtd.sqrtd}, eq_top_iff.mpr fun z _ ↦ ?_⟩⟩
  rw [show z = algebraMap ℤ (Zsqrtd 10) z.re +
      algebraMap ℤ (Zsqrtd 10) z.im * Zsqrtd.sqrtd by ext <;> simp]
  exact Subalgebra.add_mem _ (Subalgebra.algebraMap_mem _ _)
    (Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _)
      (Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_singleton_self Zsqrtd.sqrtd))))

private lemma isNoetherianRing_zsqrtd_ten : IsNoetherianRing (Zsqrtd 10) :=
  let _ := algebra_finiteType_zsqrtd_ten
  Algebra.FiniteType.isNoetherianRing ℤ (Zsqrtd 10)

/-- $\mathbb{Z}[\sqrt{10}]$ is an integral domain. -/
theorem isDomain_zsqrtd_ten : IsDomain (Zsqrtd 10) := by
  have hnz : NoZeroDivisors (Zsqrtd 10) := ⟨fun {a b} hab ↦ by
    have hn : (a * b).norm = 0 := by rw [hab]; simp
    rw [Zsqrtd.norm_mul, mul_eq_zero] at hn
    rcases hn with ha | hb
    · exact Or.inl ((Zsqrtd.norm_eq_zero zsqrtd_ten_nonsquare a).mp ha)
    · exact Or.inr ((Zsqrtd.norm_eq_zero zsqrtd_ten_nonsquare b).mp hb)⟩
  exact NoZeroDivisors.to_isDomain _

private lemma dimensionLEOne_zsqrtd_ten : Ring.DimensionLEOne (Zsqrtd 10) :=
  let _ := isDomain_zsqrtd_ten
  let _ := algebra_isIntegral_zsqrtd_ten
  Ring.DimensionLEOne.of_isIntegral ℤ (Zsqrtd 10)

private lemma integrallyClosed_fractionRing_zsqrtd_ten
    {x : FractionRing (Zsqrtd 10)} (hx : IsIntegral (Zsqrtd 10) x) :
    ∃ y : Zsqrtd 10, algebraMap (Zsqrtd 10) (FractionRing (Zsqrtd 10)) y = x := by
  let _ : IsDomain (Zsqrtd 10) := isDomain_zsqrtd_ten
  have hxZ : IsIntegral ℤ x :=
    let _ := algebra_isIntegral_zsqrtd_ten
    isIntegral_trans x hx
  let K := FractionRing (Zsqrtd 10)
  let ι : Zsqrtd 10 →+* K := algebraMap (Zsqrtd 10) K
  have hι_inj : Function.Injective ι := IsFractionRing.injective (Zsqrtd 10) K
  obtain ⟨⟨z, s⟩, hmk⟩ := IsLocalization.mk'_surjective (nonZeroDivisors (Zsqrtd 10)) x
  dsimp only at hmk
  have hs_ne : s.1 ≠ 0 := nonZeroDivisors.ne_zero s.2
  set n : ℤ := (s.1).norm
  have hn_ne : n ≠ 0 := mt (Zsqrtd.norm_eq_zero zsqrtd_ten_nonsquare s.1).mp hs_ne
  have hs_mul : s.1 * star s.1 = (n : Zsqrtd 10) := by
    ext
    · simp [n, Zsqrtd.norm_def]; ring
    · simp; ring
  set w : Zsqrtd 10 := z * star s.1
  set u : ℚ := (w.re : ℚ) / (n : ℚ)
  set v : ℚ := (w.im : ℚ) / (n : ℚ)
  have hιn_ne : ι (n : Zsqrtd 10) ≠ 0 :=
    mt (map_eq_zero_iff ι hι_inj).mp (by
      intro h
      apply hn_ne
      exact_mod_cast congrArg Zsqrtd.re h)
  have hcast_int (m : ℤ) : algebraMap ℚ K (m : ℚ) = ι (m : Zsqrtd 10) := by
    rw [map_intCast, map_intCast]
  have hcast_nat (m : ℕ) : algebraMap ℚ K (m : ℚ) = ι (m : Zsqrtd 10) := by
    rw [map_natCast, map_natCast]
  have hx_coord : x = algebraMap ℚ K u + algebraMap ℚ K v * ι Zsqrtd.sqrtd := by
    apply mul_right_cancel₀ hιn_ne
    have h1 : x * ι (n : Zsqrtd 10) = ι w := by
      rw [← hs_mul, map_mul, ← mul_assoc, ← hmk]
      have hspec : IsLocalization.mk' (FractionRing (Zsqrtd 10)) z s * ι s.1 = ι z := by
        rw [mul_comm]; exact IsLocalization.mk'_spec' (FractionRing (Zsqrtd 10)) z s
      rw [hspec, ← map_mul]
    have h2 : (algebraMap ℚ K u + algebraMap ℚ K v * ι Zsqrtd.sqrtd) * ι (n : Zsqrtd 10) = ι w := by
      have hu_eq : algebraMap ℚ K u * ι (n : Zsqrtd 10) = ι (w.re : Zsqrtd 10) := by
        rw [← hcast_int n, ← hcast_int w.re, ← map_mul,
          div_mul_cancel₀ _ (Int.cast_ne_zero.mpr hn_ne)]
      have hv_eq : algebraMap ℚ K v * ι (n : Zsqrtd 10) = ι (w.im : Zsqrtd 10) := by
        rw [← hcast_int n, ← hcast_int w.im, ← map_mul,
          div_mul_cancel₀ _ (Int.cast_ne_zero.mpr hn_ne)]
      calc (algebraMap ℚ K u + algebraMap ℚ K v * ι Zsqrtd.sqrtd) * ι (n : Zsqrtd 10)
          = algebraMap ℚ K u * ι (n : Zsqrtd 10) +
              (algebraMap ℚ K v * ι (n : Zsqrtd 10)) * ι Zsqrtd.sqrtd := by ring
        _ = ι (w.re : Zsqrtd 10) + ι (w.im : Zsqrtd 10) * ι Zsqrtd.sqrtd := by rw [hu_eq, hv_eq]
        _ = ι ((w.re : Zsqrtd 10) + (w.im : Zsqrtd 10) * Zsqrtd.sqrtd) := by simp
        _ = ι w := by congr 1; ext <;> simp
    rw [h1, h2]
  let g : Zsqrtd 10 →+* K := ι.comp (starRingEnd (Zsqrtd 10))
  have hg_inj : Function.Injective g :=
    hι_inj.comp (star_involutive (R := Zsqrtd 10)).injective
  let σ : K →+* K := IsFractionRing.lift hg_inj
  have hσ_rat (q : ℚ) : σ (algebraMap ℚ K q) = algebraMap ℚ K q := by
    have hq : (q.num : ℚ) / (q.den : ℚ) = q := Rat.num_div_den q
    have hnum_map : σ (algebraMap ℚ K (q.num : ℚ)) = algebraMap ℚ K (q.num : ℚ) := by
      rw [hcast_int q.num, IsFractionRing.lift_algebraMap]; simp [g]
    have hden_map : σ (algebraMap ℚ K (q.den : ℚ)) = algebraMap ℚ K (q.den : ℚ) := by
      rw [hcast_nat q.den, IsFractionRing.lift_algebraMap]; simp [g]
    rw [← hq, map_div₀, map_div₀, hnum_map, hden_map]
  have hσx : σ x = algebraMap ℚ K u - algebraMap ℚ K v * ι Zsqrtd.sqrtd := by
    rw [hx_coord, map_add, map_mul, hσ_rat u, hσ_rat v, IsFractionRing.lift_algebraMap]
    have hst : g Zsqrtd.sqrtd = -ι Zsqrtd.sqrtd := by
      change ι (star Zsqrtd.sqrtd) = -ι Zsqrtd.sqrtd
      rw [show star (Zsqrtd.sqrtd : Zsqrtd 10) = -Zsqrtd.sqrtd by decide, map_neg]
    rw [hst]; ring
  have hσxZ : IsIntegral ℤ (σ x) := by
    obtain ⟨p, hp_monic, hp_eval⟩ := hxZ
    refine ⟨p, hp_monic, ?_⟩
    have hcongr := congrArg σ hp_eval
    rw [map_zero, Polynomial.hom_eval₂] at hcongr
    have hcomp : σ.comp (algebraMap ℤ K) = algebraMap ℤ K := by
      ext m; simp
    rwa [hcomp] at hcongr
  have hsum : IsIntegral ℤ (algebraMap ℚ K (2 * u)) := by
    have hsum_eq : algebraMap ℚ K (2 * u) = x + σ x := by
      rw [hσx, hx_coord, map_mul, map_ofNat]; ring
    rw [hsum_eq]; exact hxZ.add hσxZ
  have hprod : IsIntegral ℤ (algebraMap ℚ K (u ^ 2 - 10 * v ^ 2)) := by
    have hsq10 : ι Zsqrtd.sqrtd ^ 2 = 10 := by
      have h1 : (Zsqrtd.sqrtd : Zsqrtd 10) ^ 2 = (10 : Zsqrtd 10) := by decide
      rw [← map_pow, h1]; exact map_ofNat ι 10
    have hprod_eq : algebraMap ℚ K (u ^ 2 - 10 * v ^ 2) = x * σ x := by
      rw [hσx, hx_coord, map_sub, map_pow, map_mul, map_pow, map_ofNat]
      linear_combination (algebraMap ℚ K v) ^ 2 * hsq10
    rw [hprod_eq]; exact hxZ.mul hσxZ
  have hpull {r : ℚ} (hr : IsIntegral ℤ (algebraMap ℚ K r)) : IsIntegral ℤ r := by
    obtain ⟨p, hp_monic, hp_eval⟩ := hr
    refine ⟨p, hp_monic, (RingHom.injective (algebraMap ℚ K)) ?_⟩
    rw [map_zero, ← hp_eval, Polynomial.hom_eval₂]
    have hcomp : (algebraMap ℚ K).comp (algebraMap ℤ ℚ) = algebraMap ℤ K := by
      ext m; simp
    rw [hcomp]
  have hu2_int : IsIntegral ℤ (2 * u) := hpull hsum
  have hnorm_int : IsIntegral ℤ (u ^ 2 - 10 * v ^ 2) := hpull hprod
  obtain ⟨a₀, ha₀⟩ := (isIntegrallyClosed_iff ℚ).mp inferInstance hu2_int
  obtain ⟨c₀, hc₀⟩ := (isIntegrallyClosed_iff ℚ).mp inferInstance hnorm_int
  change (a₀ : ℚ) = 2 * u at ha₀
  change (c₀ : ℚ) = u ^ 2 - 10 * v ^ 2 at hc₀
  have h10v_sq : (10 * (2 * v)) ^ 2 = ((10 * (a₀ ^ 2 - 4 * c₀) : ℤ) : ℚ) := by
    push_cast; rw [ha₀, hc₀]; ring
  have h10v_int : IsIntegral ℤ (10 * (2 * v)) := by
    refine ⟨Polynomial.X ^ 2 - Polynomial.C (10 * (a₀ ^ 2 - 4 * c₀)),
      Polynomial.monic_X_pow_sub_C _ (by decide), ?_⟩
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]
    change (10 * (2 * v)) ^ 2 - ((10 * (a₀ ^ 2 - 4 * c₀) : ℤ) : ℚ) = 0
    rw [h10v_sq, sub_self]
  obtain ⟨k, hk⟩ := (isIntegrallyClosed_iff ℚ).mp inferInstance h10v_int
  change (k : ℚ) = 10 * (2 * v) at hk
  have hk_sq : k ^ 2 = 10 * (a₀ ^ 2 - 4 * c₀) := by
    exact_mod_cast (show ((k ^ 2 : ℤ) : ℚ) = ((10 * (a₀ ^ 2 - 4 * c₀) : ℤ) : ℚ) by
      rw [Int.cast_pow, hk, h10v_sq])
  have h2_dvd_k : (2 : ℤ) ∣ k := by
    have hd : 2 ∣ k.natAbs ^ 2 := by
      zify; rw [sq_abs]; exact ⟨5 * (a₀ ^ 2 - 4 * c₀), by linarith⟩
    exact Int.ofNat_dvd_left.mpr (Nat.Prime.dvd_of_dvd_pow (by decide : Nat.Prime 2) hd)
  have h5_dvd_k : (5 : ℤ) ∣ k := by
    have hd : 5 ∣ k.natAbs ^ 2 := by
      zify; rw [sq_abs]; exact ⟨2 * (a₀ ^ 2 - 4 * c₀), by linarith⟩
    exact Int.ofNat_dvd_left.mpr (Nat.Prime.dvd_of_dvd_pow (by decide : Nat.Prime 5) hd)
  obtain ⟨b₀, rfl⟩ : (10 : ℤ) ∣ k := by
    obtain ⟨w2, hw2⟩ := h2_dvd_k
    obtain ⟨w5, hw5⟩ := h5_dvd_k
    exact ⟨w2 - 2 * w5, by linarith⟩
  have hb₀ : (b₀ : ℚ) = 2 * v := by
    have h1 : (10 : ℚ) * (b₀ : ℚ) = 10 * (2 * v) := by
      have : ((10 * b₀ : ℤ) : ℚ) = 10 * (2 * v) := hk
      push_cast at this; exact this
    linarith
  have hab_mod : a₀ ^ 2 - 10 * b₀ ^ 2 = 4 * c₀ := by
    exact_mod_cast (show ((a₀ ^ 2 - 10 * b₀ ^ 2 : ℤ) : ℚ) = ((4 * c₀ : ℤ) : ℚ) by
      push_cast; rw [ha₀, hb₀, hc₀]; ring)
  have ha₀_even : 2 ∣ a₀ := by
    have hd : 2 ∣ a₀.natAbs ^ 2 := by
      zify; rw [sq_abs]; exact ⟨5 * b₀ ^ 2 + 2 * c₀, by linarith⟩
    exact Int.ofNat_dvd_left.mpr (Nat.Prime.dvd_of_dvd_pow (by decide : Nat.Prime 2) hd)
  have hb₀_even : 2 ∣ b₀ := by
    obtain ⟨qa, rfl⟩ := ha₀_even
    have hd : 2 ∣ b₀.natAbs ^ 2 := by
      zify; rw [sq_abs]
      have h5b : 5 * b₀ ^ 2 = 2 * (qa ^ 2 - c₀) := by linarith
      have hd2 : 2 ∣ 5 * b₀ ^ 2 := ⟨qa ^ 2 - c₀, h5b⟩
      omega
    exact Int.ofNat_dvd_left.mpr (Nat.Prime.dvd_of_dvd_pow (by decide : Nat.Prime 2) hd)
  obtain ⟨uZ, rfl⟩ := ha₀_even
  obtain ⟨vZ, rfl⟩ := hb₀_even
  refine ⟨⟨uZ, vZ⟩, ?_⟩
  have hu_eq : u = (uZ : ℚ) := by push_cast at ha₀; linarith
  have hv_eq : v = (vZ : ℚ) := by push_cast at hb₀; linarith
  rw [hx_coord, hu_eq, hv_eq, hcast_int uZ, hcast_int vZ, ← map_mul, ← map_add]
  congr 1; ext <;> simp

/-- $\mathbb{Z}[\sqrt{10}]$ is a Dedekind domain. -/
theorem isDedekindDomain_zsqrtd_ten : IsDedekindDomain (Zsqrtd 10) :=
  let _ : IsDomain (Zsqrtd 10) := isDomain_zsqrtd_ten
  (isDedekindDomain_iff (A := Zsqrtd 10) (K := FractionRing (Zsqrtd 10))).mpr
    ⟨isDomain_zsqrtd_ten, isNoetherianRing_zsqrtd_ten, dimensionLEOne_zsqrtd_ten,
      integrallyClosed_fractionRing_zsqrtd_ten⟩

local instance instIsDedekindDomainZsqrtdTen : IsDedekindDomain (Zsqrtd 10) :=
  isDedekindDomain_zsqrtd_ten

/-! ### Prime ideal factorization of $\langle 3 \rangle$ (Lemma 2 (i)–(iii)) -/

/-- The ideal $\mathfrak{P}_1 = \langle 3, 1 + \sqrt{10} \rangle$ in $\mathbb{Z}[\sqrt{10}]$. -/
def primeIdeal1 : Ideal (Zsqrtd 10) := Ideal.span {(3 : Zsqrtd 10), ⟨1, 1⟩}

/-- The ideal $\mathfrak{P}_2 = \langle 3, 1 - \sqrt{10} \rangle$ in $\mathbb{Z}[\sqrt{10}]$. -/
def primeIdeal2 : Ideal (Zsqrtd 10) := Ideal.span {(3 : Zsqrtd 10), ⟨1, -1⟩}

/-- Definitional unfolding of `primeIdeal1`. -/
lemma primeIdeal1_def : primeIdeal1 = Ideal.span {(3 : Zsqrtd 10), ⟨1, 1⟩} := rfl

/-- Definitional unfolding of `primeIdeal2`. -/
lemma primeIdeal2_def : primeIdeal2 = Ideal.span {(3 : Zsqrtd 10), ⟨1, -1⟩} := rfl

/-- **Lemma 2 (i)** (`\label{factor}`): $\langle 3 \rangle = \mathfrak{P}_1 \cdot \mathfrak{P}_2$
in $\mathbb{Z}[\sqrt{10}]$. -/
theorem span_three_eq_primeIdeal1_mul_primeIdeal2 :
    Ideal.span {(3 : Zsqrtd 10)} = primeIdeal1 * primeIdeal2 := by
  refine le_antisymm ?_ ?_
  · rw [Ideal.span_singleton_le_iff_mem]
    have h3_1 : (3 : Zsqrtd 10) ∈ primeIdeal1 := Ideal.subset_span (Set.mem_insert _ _)
    have hp1 : (⟨1, 1⟩ : Zsqrtd 10) ∈ primeIdeal1 :=
      Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
    have h3_2 : (3 : Zsqrtd 10) ∈ primeIdeal2 := Ideal.subset_span (Set.mem_insert _ _)
    have hm1 : (⟨1, -1⟩ : Zsqrtd 10) ∈ primeIdeal2 :=
      Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
    rw [show (3 : Zsqrtd 10) = 3 * 3 - 3 * ⟨1, -1⟩ - ⟨1, 1⟩ * 3 by decide]
    exact Ideal.sub_mem _ (Ideal.sub_mem _ (Ideal.mul_mem_mul h3_1 h3_2)
      (Ideal.mul_mem_mul h3_1 hm1)) (Ideal.mul_mem_mul hp1 h3_2)
  · rw [primeIdeal1_def, primeIdeal2_def, Ideal.span_mul_span, Ideal.span_le]
    rintro _ ⟨x, hx, y, hy, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_span_singleton]
    rcases Set.mem_insert_iff.mp hx with rfl | hx' <;>
      rcases Set.mem_insert_iff.mp hy with rfl | hy'
    · exact ⟨3, rfl⟩
    · rw [Set.mem_singleton_iff.mp hy']; exact ⟨⟨1, -1⟩, rfl⟩
    · rw [Set.mem_singleton_iff.mp hx']; exact ⟨⟨1, 1⟩, mul_comm _ _⟩
    · rw [Set.mem_singleton_iff.mp hx', Set.mem_singleton_iff.mp hy']
      exact ⟨-3, by decide⟩

private def modThreeHom1 : Zsqrtd 10 →+* ZMod 3 :=
  Zsqrtd.lift ⟨(-1 : ZMod 3), by decide⟩

private def modThreeHom2 : Zsqrtd 10 →+* ZMod 3 :=
  Zsqrtd.lift ⟨(1 : ZMod 3), by decide⟩

private lemma modThreeHom1_surjective : Function.Surjective modThreeHom1 := by
  intro c
  refine ⟨⟨(c.val : ℤ), 0⟩, ?_⟩
  simp [modThreeHom1]

private lemma modThreeHom2_surjective : Function.Surjective modThreeHom2 := by
  intro c
  refine ⟨⟨(c.val : ℤ), 0⟩, ?_⟩
  simp [modThreeHom2]

private lemma ker_modThreeHom1 : RingHom.ker modThreeHom1 = primeIdeal1 := by
  refine le_antisymm ?_ ?_
  · intro z hz
    rw [RingHom.mem_ker] at hz
    have h0 : ((z.re - z.im : ℤ) : ZMod 3) = 0 := by
      simpa [modThreeHom1, sub_eq_add_neg] using hz
    obtain ⟨c, hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (z.re - z.im) 3).mp h0
    have hz_eq : z = (c : Zsqrtd 10) * 3 + (z.im : Zsqrtd 10) * ⟨1, 1⟩ := by
      ext
      · simp; omega
      · simp
    rw [hz_eq]
    exact Ideal.add_mem _
      (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _)))
      (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))
  · rw [primeIdeal1_def, Ideal.span_le]
    rintro _ (rfl | hx)
    · rw [SetLike.mem_coe, RingHom.mem_ker]; decide
    · rw [Set.mem_singleton_iff.mp hx, SetLike.mem_coe, RingHom.mem_ker]; decide

private lemma ker_modThreeHom2 : RingHom.ker modThreeHom2 = primeIdeal2 := by
  refine le_antisymm ?_ ?_
  · intro z hz
    rw [RingHom.mem_ker] at hz
    have h0 : ((z.re + z.im : ℤ) : ZMod 3) = 0 := by
      simpa [modThreeHom2] using hz
    obtain ⟨c, hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (z.re + z.im) 3).mp h0
    have hz_eq : z = (c : Zsqrtd 10) * 3 + ((-z.im : ℤ) : Zsqrtd 10) * ⟨1, -1⟩ := by
      ext
      · simp; omega
      · simp
    rw [hz_eq]
    exact Ideal.add_mem _
      (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _)))
      (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))
  · rw [primeIdeal2_def, Ideal.span_le]
    rintro _ (rfl | hx)
    · rw [SetLike.mem_coe, RingHom.mem_ker]; decide
    · rw [Set.mem_singleton_iff.mp hx, SetLike.mem_coe, RingHom.mem_ker]; decide

/-- $\mathfrak{P}_1 = \langle 3, 1 + \sqrt{10} \rangle$ is a maximal ideal of
$\mathbb{Z}[\sqrt{10}]$. -/
theorem isMaximal_primeIdeal1 : primeIdeal1.IsMaximal := by
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  rw [← ker_modThreeHom1]
  exact RingHom.ker_isMaximal_of_surjective modThreeHom1 modThreeHom1_surjective

/-- $\mathfrak{P}_2 = \langle 3, 1 - \sqrt{10} \rangle$ is a maximal ideal of
$\mathbb{Z}[\sqrt{10}]$. -/
theorem isMaximal_primeIdeal2 : primeIdeal2.IsMaximal := by
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  rw [← ker_modThreeHom2]
  exact RingHom.ker_isMaximal_of_surjective modThreeHom2 modThreeHom2_surjective

/-- **Lemma 2 (ii)** (`\label{factor}`): $\mathfrak{P}_1$ is a prime ideal of
$\mathbb{Z}[\sqrt{10}]$. -/
theorem isPrime_primeIdeal1 : primeIdeal1.IsPrime :=
  isMaximal_primeIdeal1.isPrime

/-- **Lemma 2 (ii)** (`\label{factor}`): $\mathfrak{P}_2$ is a prime ideal of
$\mathbb{Z}[\sqrt{10}]$. -/
theorem isPrime_primeIdeal2 : primeIdeal2.IsPrime :=
  isMaximal_primeIdeal2.isPrime

/-- **Lemma 2 (iii)** (`\label{factor}`): $\mathfrak{P}_1^2 = \langle 1 + \sqrt{10} \rangle$. -/
theorem primeIdeal1_sq : primeIdeal1 ^ 2 = Ideal.span {(⟨1, 1⟩ : Zsqrtd 10)} := by
  rw [sq]
  refine le_antisymm ?_ ?_
  · rw [primeIdeal1_def, Ideal.span_mul_span, Ideal.span_le]
    rintro _ ⟨x, hx, y, hy, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_span_singleton]
    rcases Set.mem_insert_iff.mp hx with rfl | hx' <;>
      rcases Set.mem_insert_iff.mp hy with rfl | hy'
    · exact ⟨⟨-1, 1⟩, by decide⟩
    · rw [Set.mem_singleton_iff.mp hy']; exact ⟨3, mul_comm _ _⟩
    · rw [Set.mem_singleton_iff.mp hx']; exact ⟨3, rfl⟩
    · rw [Set.mem_singleton_iff.mp hx', Set.mem_singleton_iff.mp hy']; exact ⟨⟨1, 1⟩, rfl⟩
  · rw [Ideal.span_singleton_le_iff_mem]
    have h3 : (3 : Zsqrtd 10) ∈ primeIdeal1 := Ideal.subset_span (Set.mem_insert _ _)
    have hp : (⟨1, 1⟩ : Zsqrtd 10) ∈ primeIdeal1 :=
      Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
    rw [show (⟨1, 1⟩ : Zsqrtd 10) = (-2) * (3 * 3) - 3 * ⟨1, 1⟩ + 2 * (⟨1, 1⟩ * ⟨1, 1⟩) by decide]
    exact Ideal.add_mem _ (Ideal.sub_mem _
      (Ideal.mul_mem_left _ _ (Ideal.mul_mem_mul h3 h3))
      (Ideal.mul_mem_mul h3 hp))
      (Ideal.mul_mem_left _ _ (Ideal.mul_mem_mul hp hp))

/-- **Lemma 2 (iii)** (`\label{factor}`): $\mathfrak{P}_2^2 = \langle 1 - \sqrt{10} \rangle$. -/
theorem primeIdeal2_sq : primeIdeal2 ^ 2 = Ideal.span {(⟨1, -1⟩ : Zsqrtd 10)} := by
  rw [sq]
  refine le_antisymm ?_ ?_
  · rw [primeIdeal2_def, Ideal.span_mul_span, Ideal.span_le]
    rintro _ ⟨x, hx, y, hy, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_span_singleton]
    rcases Set.mem_insert_iff.mp hx with rfl | hx' <;>
      rcases Set.mem_insert_iff.mp hy with rfl | hy'
    · exact ⟨⟨-1, -1⟩, by decide⟩
    · rw [Set.mem_singleton_iff.mp hy']; exact ⟨3, mul_comm _ _⟩
    · rw [Set.mem_singleton_iff.mp hx']; exact ⟨3, rfl⟩
    · rw [Set.mem_singleton_iff.mp hx', Set.mem_singleton_iff.mp hy']; exact ⟨⟨1, -1⟩, rfl⟩
  · rw [Ideal.span_singleton_le_iff_mem]
    have h3 : (3 : Zsqrtd 10) ∈ primeIdeal2 := Ideal.subset_span (Set.mem_insert _ _)
    have hm : (⟨1, -1⟩ : Zsqrtd 10) ∈ primeIdeal2 :=
      Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
    rw [show (⟨1, -1⟩ : Zsqrtd 10) =
      (-2) * (3 * 3) - 3 * ⟨1, -1⟩ + 2 * (⟨1, -1⟩ * ⟨1, -1⟩) by decide]
    exact Ideal.add_mem _ (Ideal.sub_mem _
      (Ideal.mul_mem_left _ _ (Ideal.mul_mem_mul h3 h3))
      (Ideal.mul_mem_mul h3 hm))
      (Ideal.mul_mem_left _ _ (Ideal.mul_mem_mul hm hm))

end Papers.arxiv_2103_05306
