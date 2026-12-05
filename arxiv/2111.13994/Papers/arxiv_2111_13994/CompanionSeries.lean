module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Berkovich, "Bressoud's identities
   for even moduli. New companions and related positivity results", arXiv:2111.13994,
   https://arxiv.org/abs/2111.13994, DOI: https://doi.org/10.1016/j.disc.2022.113104. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.QSeries.BressoudLimits
public import PaperLib.RingTheory.HabiroRing.PositivityTransforms
public import Papers.arxiv_2111_13994.Defs

import Papers.arxiv_2111_13994.AnalyticTransforms
import Papers.arxiv_2111_13994.DoublyBounded
import Papers.arxiv_2111_13994.EvenModuliCompanions
import Papers.arxiv_2111_13994.Transformations

/-!
# Companion $C$-Transformation Identities and Base Positivity Inequalities

This module formalizes the Berkovich $C$-transformation companion polynomial identity
`\eqref{4.21}`, its analytic $L \to \infty$ modulo-$2 v (2 v + 1)$ limit `\eqref{4.22}`, the
first two bilateral positivity inequalities `\eqref{4.15o}` and `\eqref{4.16w}`, and the shared
$W$-transformation affine-induction step from Section 5 of Alexander Berkovich, *Bressoud's
identities for even moduli. New companions and related positivity results*, `arXiv:2111.13994`
(`main.tex`, `lines 741–771`) under standard Lean axioms.

## Main declarations

- **Shared $W$-transformation step**:
  `Papers.arxiv_2111_13994.polyWTransform_affine_step`.
- **Companion `\eqref{4.21}` and limit `\eqref{4.22}`**:
  `Papers.arxiv_2111_13994.finite_support_companion_4_21_term`,
  `Papers.arxiv_2111_13994.companion_4_21_sum_range`,
  `Papers.arxiv_2111_13994.companion_4_21_identity`,
  `Papers.arxiv_2111_13994.summable_companion_4_22`,
  `Papers.arxiv_2111_13994.companion_4_22`.
- **First family base inequalities (`\eqref{4.15o}`, `\eqref{4.16w}`)**:
  `Papers.arxiv_2111_13994.hasNonnegCoeffs_positivity_4_15o`,
  `Papers.arxiv_2111_13994.hasNonnegCoeffs_positivity_4_16w`.

## Source correspondence

Coverage of `main.tex` (`arXiv:2111.13994`):
- `\eqref{4.21}`–`\eqref{4.22}` (`lines 741–760`): `finite_support_companion_4_21_term`,
  `companion_4_21_sum_range`, `companion_4_21_identity`, `summable_companion_4_22`,
  `companion_4_22`.
- `\eqref{4.15o}` (`lines 762–766`): `hasNonnegCoeffs_positivity_4_15o`.
- `\eqref{4.16w}` (`lines 767–771`): `hasNonnegCoeffs_positivity_4_16w`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2111_13994

open QAnalogue QSeries
open scoped Polynomial

/-! ### Shared affine reindexing and $W$-transformation induction step -/

section SharedHelpers

private def affineExtend {M : Type*} [Zero M] (c d : ℤ) (β : ℤ → M) (r : ℤ) : M :=
  if (r - d) % c = 0 then β ((r - d) / c) else 0

private lemma affineExtend_apply {M : Type*} [Zero M] {c : ℤ} (hc : c ≠ 0) (d : ℤ)
    (β : ℤ → M) (j : ℤ) : affineExtend c d β (c * j + d) = β j := by
  dsimp [affineExtend]
  rw [show c * j + d - d = c * j by ring, Int.mul_emod_right]
  simp [Int.mul_ediv_cancel_left _ hc]

private lemma finsum_affineExtend_mul {A : Type*} [Semiring A] {c : ℤ} (hc : c ≠ 0) (d : ℤ)
    (β G : ℤ → A) :
    (∑ᶠ r : ℤ, affineExtend c d β r * G r) = ∑ᶠ j : ℤ, β j * G (c * j + d) := by
  let f : ℤ → A := fun r ↦ affineExtend c d β r * G r
  let g : ℤ → A := fun j ↦ β j * G (c * j + d)
  let φ : ℤ → ℤ := fun j ↦ c * j + d
  have hφ : Function.Injective φ := fun j₁ j₂ h ↦ mul_left_cancel₀ hc (by dsimp [φ] at h; linarith)
  have hfg : ∀ j : ℤ, f (φ j) = g j := fun j ↦ by dsimp [f, g, φ]; rw [affineExtend_apply hc]
  have hsupp : Function.support f = φ '' Function.support g := by
    ext r; simp only [Function.mem_support, Set.mem_image]; constructor
    · intro hr; dsimp [f, affineExtend] at hr; split_ifs at hr with hmod
      · have heq : c * ((r - d) / c) + d = r := by
          linarith [Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hmod)]
        exact ⟨(r - d) / c, by dsimp [g]; rwa [heq], by dsimp [φ]; exact heq⟩
      · exact False.elim (hr (zero_mul _))
    · rintro ⟨j, hj, rfl⟩; rwa [hfg]
  by_cases hg : (Function.support g).Finite
  · have hf : (Function.support f).Finite := by rw [hsupp]; exact hg.image φ
    rw [finsum_eq_sum f hf, finsum_eq_sum g hg]
    refine (Finset.sum_bij (fun j _ ↦ φ j) ?_ (fun _ _ _ _ h ↦ hφ h) ?_
      fun j _ ↦ (hfg j).symm).symm
    · intro j hj; rw [Set.Finite.mem_toFinset] at hj ⊢; rw [hsupp]; exact ⟨j, hj, rfl⟩
    · intro r hr; rw [Set.Finite.mem_toFinset, hsupp] at hr
      rcases hr with ⟨j, hj, rfl⟩; exact ⟨j, hg.mem_toFinset.mpr hj, rfl⟩
  · have hf : ¬ (Function.support f).Finite := by
      rw [hsupp, Set.finite_image_iff hφ.injOn]; exact hg
    rw [finsum_of_infinite_support hf, finsum_of_infinite_support hg]

private lemma finite_support_mul_qBinomZ_sub {A : Type*} [Semiring A] (q : A) (g : ℤ → A)
    (L d : ℕ) {K : ℕ} (hK : 0 < K) :
    (Function.support fun j : ℤ ↦
      g j * qBinomZ q (2 * (L : ℤ)) ((L : ℤ) - (d : ℤ) - (K : ℤ) * j)).Finite := by
  let B : ℤ := ((L + d + 1 : ℕ) : ℤ)
  refine (Finset.Icc (-B) B).finite_toSet.subset fun j hj ↦ ?_
  rw [Function.mem_support] at hj; by_contra hnot
  have hnot' : ¬ (-B ≤ j ∧ j ≤ B) := by simpa [Finset.mem_Icc] using hnot
  have hK1 : (1 : ℤ) ≤ (K : ℤ) := by omega
  rcases (by omega : j < -B ∨ B < j) with hjl | hjr
  · have hj0 : j < 0 := by dsimp [B] at hjl; omega
    have hmul : (K : ℤ) * j ≤ j := by nlinarith
    exact hj (by rw [qBinomZ_of_lt q (by dsimp [B] at hjl; omega), mul_zero])
  · have hj0 : 0 < j := by dsimp [B] at hjr; omega
    have hmul : j ≤ (K : ℤ) * j := by nlinarith
    exact hj (by rw [qBinomZ_of_neg_right q _ (by dsimp [B] at hjr; omega), mul_zero])

private lemma finsum_const_mul_of_finite_support {A : Type*} [Semiring A] (c : A) (f : ℤ → A)
    (hf : (Function.support f).Finite) : (∑ᶠ j : ℤ, c * f j) = c * ∑ᶠ j : ℤ, f j := by
  have hcf : Function.support (fun j ↦ c * f j) ⊆ (hf.toFinset : Set ℤ) := fun j hj ↦ by
    rw [Function.mem_support] at hj
    exact hf.mem_toFinset.mpr fun h0 ↦ hj (by rw [h0, mul_zero])
  rw [finsum_eq_sum_of_support_subset _ hcf, finsum_eq_sum f hf, Finset.mul_sum]

private lemma hasNonnegCoeffs_of_X_pow_mul {R : Type*} [Semiring R] [PartialOrder R]
    (c : ℕ) {P : R[X]} (h : ((Polynomial.X : R[X]) ^ c * P).HasNonnegCoeffs) :
    P.HasNonnegCoeffs := fun i ↦ by
  simpa only [Polynomial.coeff_X_pow_mul] using h (i + c)

private lemma natAbs_add_eq {x y z : ℤ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x + y = z) :
    x.natAbs + y.natAbs = z.natAbs := by omega

private lemma quad_lin_nonneg {A B : ℤ} (hBA : -A ≤ B ∧ B ≤ A) (j : ℤ) :
    0 ≤ A * j * j + B * j := by
  rcases lt_trichotomy j 0 with hj | rfl | hj
  · have hpos : 0 ≤ (-j) * (A * (-j) - B) := mul_nonneg (by omega) (by nlinarith)
    linarith [show (-j) * (A * (-j) - B) = A * j * j + B * j by ring]
  · simp
  · have hpos : 0 ≤ j * (A * j + B) := mul_nonneg (by omega) (by nlinarith)
    linarith [show j * (A * j + B) = A * j * j + B * j by ring]

private lemma quad_v_S_nonneg {v S : ℕ} (hv : 1 ≤ v) (j : ℤ) :
    0 ≤ (v : ℤ) * (2 * (S : ℤ) * (v : ℤ) + 1) * j * j + (S : ℤ) * (v : ℤ) * j := by
  have h1 : (S : ℤ) ≤ 2 * (S : ℤ) * (v : ℤ) + 1 := by
    nlinarith [show (1 : ℤ) ≤ (v : ℤ) by exact_mod_cast hv,
      show (0 : ℤ) ≤ (S : ℤ) from Nat.cast_nonneg S]
  have h2 : (v : ℤ) * (S : ℤ) ≤ (v : ℤ) * (2 * (S : ℤ) * (v : ℤ) + 1) :=
    mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg v)
  have hvs : (0 : ℤ) ≤ (v : ℤ) * (S : ℤ) := mul_nonneg (Nat.cast_nonneg v) (Nat.cast_nonneg S)
  exact quad_lin_nonneg ⟨by linarith, by linarith⟩ j

private lemma triInt_two_mul (x : ℤ) : triInt (2 * x) = 2 * x * x + x := by
  linarith [two_mul_triInt (2 * x), show (2 * x) * (2 * x + 1) = 2 * (2 * x * x + x) by ring]

private lemma prod_le_pow_const' {m : ℕ} (f : Fin m → ℝ) (hf0 : ∀ j, 0 ≤ f j) {B : ℝ}
    (hB : ∀ j, f j ≤ B) : (∏ j : Fin m, f j) ≤ B ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.prod_univ_succ, pow_succ']
    exact mul_le_mul (hB 0) (ih (fun j ↦ f j.succ) (fun j ↦ hf0 j.succ) (fun j ↦ hB j.succ))
      (Finset.prod_nonneg fun _ _ ↦ hf0 _) ((hf0 0).trans (hB 0))

private lemma le_choose_two_succ (t : ℕ) : t ≤ (t + 1).choose 2 := by
  rw [Nat.choose_two_right, Nat.add_sub_cancel]
  cases t with
  | zero => simp
  | succ m =>
    have hmul : 2 * (m + 1) ≤ (m + 1 + 1) * (m + 1) := by nlinarith
    omega

private lemma sum_le_quadTailExp' {d : ℕ} (hd : 0 < d) (n : Fin d → ℕ) :
    ∑ r : Fin d, n r ≤ quadTailExp n := by
  have h0 : ∑ r : Fin d, n r ≤ (tailSum n ⟨0, hd⟩) ^ 2 := by
    rw [tailSum_zero_eq_sum hd n]; exact Nat.le_self_pow (by decide) _
  rw [quadTailExp_def]
  exact h0.trans (Finset.single_le_sum (f := fun j : Fin d ↦ (tailSum n j) ^ 2)
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (⟨0, hd⟩ : Fin d)))

/-- Affine $W$-transformation induction step: if $\sum_{j \in \mathbb{Z}} (-1)^{|j|} X^{e_0(j)}
\binom{2 k}{k - d - K j}_X$ has nonnegative coefficients for every $k \in \mathbb{N}$ and
$e_0(j) + 2(K j + d)^2 = 2 d^2 + e_1(j)$, then $\sum_{j \in \mathbb{Z}} (-1)^{|j|} X^{e_1(j)}
\binom{2 L}{L - 2 d - 2 K j}_X$ has nonnegative coefficients for every $L \in \mathbb{N}$. -/
theorem polyWTransform_affine_step (R : Type*) [CommRing R] [PartialOrder R]
    [IsOrderedRing R] {K d : ℕ} (hK : 0 < K) (L : ℕ) {e₀ e₁ : ℤ → ℤ}
    (he₀ : ∀ j, 0 ≤ e₀ j) (he₁ : ∀ j, 0 ≤ e₁ j)
    (hstep : ∀ j : ℤ, e₀ j + 2 * ((K : ℤ) * j + (d : ℤ)) * ((K : ℤ) * j + (d : ℤ)) =
      ((2 * d ^ 2 : ℕ) : ℤ) + e₁ j)
    (hih : ∀ k : ℕ, (∑ᶠ j : ℤ, (-1 : R[X]) ^ j.natAbs *
        (Polynomial.X : R[X]) ^ (e₀ j).natAbs *
        qBinomZ (Polynomial.X : R[X]) (2 * (k : ℤ))
          ((k : ℤ) - (d : ℤ) - (K : ℤ) * j)).HasNonnegCoeffs) :
    (∑ᶠ j : ℤ, (-1 : R[X]) ^ j.natAbs *
        (Polynomial.X : R[X]) ^ (e₁ j).natAbs *
        qBinomZ (Polynomial.X : R[X]) (2 * (L : ℤ))
          ((L : ℤ) - ((2 * d : ℕ) : ℤ) - ((2 * K : ℕ) : ℤ) * j)).HasNonnegCoeffs := by
  set X : R[X] := Polynomial.X
  have hc : (K : ℤ) ≠ 0 := by omega
  let β : ℤ → R[X] := fun j ↦ (-1 : R[X]) ^ j.natAbs * X ^ (e₀ j).natAbs
  let α : ℤ → R[X] := affineExtend (K : ℤ) (d : ℤ) β
  let F : ℕ → R[X] := fun k ↦
    ∑ᶠ j : ℤ, β j * qBinomZ X (2 * (k : ℤ)) ((k : ℤ) - (d : ℤ) - (K : ℤ) * j)
  have hF : ∀ k : ℕ, F k = ∑ᶠ r : ℤ, α r * polyQBinomZ R (2 * (k : ℤ)) ((k : ℤ) - r) :=
    fun k ↦ by
      simp only [polyQBinomZ_def, F, α, X]; rw [finsum_affineExtend_mul hc]
      exact finsum_congr fun j ↦ by congr 2; ring
  have hnn := hasNonnegCoeffs_finsum_polyWTransform R L α F hF fun k ↦ hih k
  simp only [polyQBinomZ_def, α] at hnn
  let target : ℤ → R[X] := fun j ↦
    (-1 : R[X]) ^ j.natAbs * X ^ (e₁ j).natAbs *
      qBinomZ X (2 * (L : ℤ)) ((L : ℤ) - ((2 * d : ℕ) : ℤ) - ((2 * K : ℕ) : ℤ) * j)
  have hfin_target : (Function.support target).Finite := by
    simpa only [target, mul_assoc] using finite_support_mul_qBinomZ_sub X
      (fun j ↦ (-1 : R[X]) ^ j.natAbs * X ^ (e₁ j).natAbs) L (2 * d) (by omega : 0 < 2 * K)
  have heq :
      (∑ᶠ r : ℤ, affineExtend (K : ℤ) (d : ℤ) β r * X ^ (2 * r * r).natAbs *
          qBinomZ X (2 * (L : ℤ)) ((L : ℤ) - 2 * r)) =
        X ^ (2 * d ^ 2) * ∑ᶠ j : ℤ, target j := by
    rw [show (∑ᶠ r : ℤ, affineExtend (K : ℤ) (d : ℤ) β r * X ^ (2 * r * r).natAbs *
          qBinomZ X (2 * (L : ℤ)) ((L : ℤ) - 2 * r)) =
        ∑ᶠ r : ℤ, affineExtend (K : ℤ) (d : ℤ) β r *
          (X ^ (2 * r * r).natAbs * qBinomZ X (2 * (L : ℤ)) ((L : ℤ) - 2 * r)) from
        finsum_congr fun _ ↦ mul_assoc _ _ _,
      finsum_affineExtend_mul hc, ← finsum_const_mul_of_finite_support _ _ hfin_target]
    refine finsum_congr fun j ↦ ?_
    dsimp only [β, target]
    have h2 : 0 ≤ 2 * ((K : ℤ) * j + (d : ℤ)) * ((K : ℤ) * j + (d : ℤ)) := by
      nlinarith [mul_self_nonneg ((K : ℤ) * j + (d : ℤ))]
    have hZ := hstep j; have he1 := he₁ j; have he0 := he₀ j
    have hexp : (e₀ j).natAbs + (2 * ((K : ℤ) * j + (d : ℤ)) * ((K : ℤ) * j + (d : ℤ))).natAbs =
        2 * d ^ 2 + (e₁ j).natAbs := by omega
    have hidx : (L : ℤ) - 2 * ((K : ℤ) * j + (d : ℤ)) =
        (L : ℤ) - ((2 * d : ℕ) : ℤ) - ((2 * K : ℕ) : ℤ) * j := by push_cast; ring
    rw [← mul_assoc, mul_assoc ((-1 : R[X]) ^ j.natAbs), ← pow_add, hexp, pow_add, hidx]; ring
  rw [heq] at hnn
  exact hasNonnegCoeffs_of_X_pow_mul (2 * d ^ 2) hnn

end SharedHelpers

/-! ### Berkovich $C$-transformation companion `\eqref{4.21}` and limit `\eqref{4.22}` -/

section Companion421And422

private abbrev cCompanionBox (v L : ℕ) : Finset (ℕ × ℕ × (Fin (v - 1) → ℕ)) :=
  (Finset.range (L + 1)).product
    ((Finset.range (L + 1)).product
      (Fintype.piFinset fun _ : Fin (v - 1) ↦ Finset.range (L + 1)))

private lemma combinedBressoudProd_eq_zero_of_lt_sum {A : Type*} [CommSemiring A] {d : ℕ}
    (hd : 0 < d) (q : A) (k : ℕ) (n : Fin d → ℕ) (hgt : k < ∑ s : Fin d, n s) :
    combinedBressoudProd q (k : ℤ) n = 0 := by
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [show ((m + m : ℕ) : ℤ) = 2 * (m : ℤ) by omega, combinedBressoudProd_even]
    exact fodaQuanoProd_eq_zero_of_lt_sum hd q 0 (m : ℤ) n (by omega)
  · rw [show ((2 * m + 1 : ℕ) : ℤ) = 2 * (m : ℤ) + 1 by omega, combinedBressoudProd_odd]
    exact fodaQuanoProd_eq_zero_of_lt_sum hd q 1 (m : ℤ) n (by omega)

private lemma finsum_mul_combinedBressoudProd_eq_sum {A : Type*} [CommSemiring A] {d : ℕ}
    (hd : 0 < d) (q : A) (k : ℕ) {B : ℕ} (hB : k ≤ B) (g : (Fin d → ℕ) → A) :
    (∑ᶠ n : Fin d → ℕ, g n * combinedBressoudProd q (k : ℤ) n) =
      ∑ n ∈ Fintype.piFinset (fun _ : Fin d ↦ Finset.range (B + 1)),
        g n * combinedBressoudProd q (k : ℤ) n := by
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · simp only [show ((m + m : ℕ) : ℤ) = 2 * (m : ℤ) by omega, combinedBressoudProd_even]
    exact finsum_mul_fodaQuanoProd_eq_sum hd q 0 m (by omega) g
  · simp only [show ((2 * m + 1 : ℕ) : ℤ) = 2 * (m : ℤ) + 1 by omega, combinedBressoudProd_odd]
    exact finsum_mul_fodaQuanoProd_eq_sum hd q 1 m (by omega) g

private lemma support_companion_4_21_subset {A : Type*} [CommRing A] (q : A) {v : ℕ} (hv : 2 ≤ v)
    (L : ℕ) :
    Function.support
        (fun p : ℕ × ℕ × (Fin (v - 1) → ℕ) ↦
          q ^ ((p.1 + 1).choose 2 + (p.1 + p.2.1 + 1).choose 2 + quadTailExp p.2.2) *
            qTrinomPair q L p.1 p.2.1 * combinedBressoudProd q (p.2.1 : ℤ) p.2.2) ⊆
      (cCompanionBox v L : Set (ℕ × ℕ × (Fin (v - 1) → ℕ))) := by
  have hd : 0 < v - 1 := by omega
  rintro ⟨m, k, n⟩ hp; rw [Function.mem_support] at hp; dsimp only at hp; by_contra hnot
  simp only [cCompanionBox, Finset.mem_coe, Finset.product_eq_sprod, Finset.mem_product,
    Finset.mem_range, Fintype.mem_piFinset] at hnot
  by_cases hm : m < L + 1
  · by_cases hk : k < L + 1
    · push Not at hnot; obtain ⟨r, hr⟩ := hnot hm hk
      have hsum : k < ∑ s : Fin (v - 1), n s :=
        lt_of_lt_of_le (by omega : k < L + 1)
          (hr.trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ r)))
      exact hp (by rw [combinedBressoudProd_eq_zero_of_lt_sum hd q k n hsum, mul_zero])
    · exact hp (by
        rw [qTrinomPair_def, qBinomZ_of_lt q (by omega : (L : ℤ) - (m : ℤ) < (k : ℤ)),
          mul_zero, mul_zero, zero_mul])
  · exact hp (by
      rw [qTrinomPair_def, qBinomZ_of_lt q (by omega : (L : ℤ) < (m : ℤ)),
        zero_mul, mul_zero, zero_mul])

/-- Finite support of the joint `(m, k, n)` summand of `\eqref{4.21}` on
`ℕ × ℕ × (Fin (v - 1) → ℕ)` over any commutative ring `A` when $2 \le v$. -/
theorem finite_support_companion_4_21_term {A : Type*} [CommRing A] (q : A) {v : ℕ} (hv : 2 ≤ v)
    (L : ℕ) :
    (Function.support fun p : ℕ × ℕ × (Fin (v - 1) → ℕ) ↦
      q ^ ((p.1 + 1).choose 2 + (p.1 + p.2.1 + 1).choose 2 + quadTailExp p.2.2) *
        qTrinomPair q L p.1 p.2.1 * combinedBressoudProd q (p.2.1 : ℤ) p.2.2).Finite :=
  (cCompanionBox v L).finite_toSet.subset (support_companion_4_21_subset q hv L)

/-- Bounded-outer / `finsum`-inner form of the Berkovich $C$-transformation companion polynomial
identity `\eqref{4.21}` (`lines 741–749`) over any commutative ring `A` for $2 \le v$ and
$L \in \mathbb{N}$. -/
theorem companion_4_21_sum_range {A : Type*} [CommRing A] (q : A) {v : ℕ} (hv : 2 ≤ v) (L : ℕ) :
    (∑ m ∈ Finset.range (L + 1), ∑ k ∈ Finset.range (L + 1),
        ∑ᶠ n : Fin (v - 1) → ℕ,
          q ^ ((m + 1).choose 2 + (m + k + 1).choose 2 + quadTailExp n) *
            qTrinomPair q L m k * combinedBressoudProd q (k : ℤ) n) =
      ∑ᶠ j : ℤ,
        (-1 : A) ^ j.natAbs *
          q ^ ((v : ℤ) * (2 * (v : ℤ) + 1) * j * j + (v : ℤ) * j).natAbs *
          qBinomZ q (2 * (L : ℤ) + 1) ((L : ℤ) - 2 * (v : ℤ) * j) := by
  have hd : 0 < v - 1 := by omega
  have hc : (2 * (v : ℤ)) ≠ 0 := by omega
  let F : ℕ → A := fun k ↦ ∑ᶠ n : Fin (v - 1) → ℕ, q ^ quadTailExp n * combinedBressoudProd q k n
  have hfactor :
      (∑ m ∈ Finset.range (L + 1), ∑ k ∈ Finset.range (L + 1),
          ∑ᶠ n : Fin (v - 1) → ℕ,
            q ^ ((m + 1).choose 2 + (m + k + 1).choose 2 + quadTailExp n) *
              qTrinomPair q L m k * combinedBressoudProd q (k : ℤ) n) =
        ∑ k ∈ Finset.range (L + 1), cTransform q L k * F k := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [cTransform_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    dsimp only [F]
    rw [finsum_mul_combinedBressoudProd_eq_sum hd q k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)),
      finsum_mul_combinedBressoudProd_eq_sum hd q k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)),
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ ↦ by rw [pow_add]; ring
  rw [hfactor]
  let β : ℤ → A := fun j ↦ (-1 : A) ^ j.natAbs * q ^ ((v : ℤ) * j * j).natAbs
  let α : ℤ → A := affineExtend (2 * (v : ℤ)) 0 β
  have hF : ∀ k : ℕ, F k = ∑ᶠ r : ℤ, α r * qBinomZ q (k : ℤ) (((k : ℤ) - r) / 2) := fun k ↦ by
    dsimp only [F, α]
    rw [combined_refinement_4_14c q hv k, finsum_affineExtend_mul hc]
    exact finsum_congr fun j ↦ by rw [add_zero]
  rw [sum_cTransform_mul_finsum q L α F hF]
  dsimp only [α]
  rw [show (∑ᶠ r : ℤ, affineExtend (2 * (v : ℤ)) 0 β r * q ^ (triInt r).natAbs *
        qBinomZ q (2 * (L : ℤ) + 1) ((L : ℤ) - r)) =
      ∑ᶠ r : ℤ, affineExtend (2 * (v : ℤ)) 0 β r *
        (q ^ (triInt r).natAbs * qBinomZ q (2 * (L : ℤ) + 1) ((L : ℤ) - r)) from
      finsum_congr fun _ ↦ mul_assoc _ _ _,
    finsum_affineExtend_mul hc]
  refine finsum_congr fun j ↦ ?_
  dsimp only [β]; rw [add_zero]
  have h1 : 0 ≤ (v : ℤ) * j * j := by nlinarith [mul_self_nonneg j]
  have htr : triInt (2 * (v : ℤ) * j) = 2 * ((v : ℤ) * j) * ((v : ℤ) * j) + (v : ℤ) * j := by
    simpa only [mul_assoc] using triInt_two_mul ((v : ℤ) * j)
  have hexp :
      ((v : ℤ) * j * j).natAbs + (triInt (2 * (v : ℤ) * j)).natAbs =
        ((v : ℤ) * (2 * (v : ℤ) + 1) * j * j + (v : ℤ) * j).natAbs :=
    natAbs_add_eq h1 (triInt_nonneg _) (by rw [htr]; ring)
  rw [← mul_assoc, mul_assoc ((-1 : A) ^ j.natAbs), ← pow_add, hexp]

/-- Berkovich $C$-transformation companion polynomial identity `\eqref{4.21}` (`lines 741–749`) in
unrestricted joint `finsum` form over any commutative ring `A` for $2 \le v$ and
$L \in \mathbb{N}$. -/
theorem companion_4_21_identity {A : Type*} [CommRing A] (q : A) {v : ℕ} (hv : 2 ≤ v) (L : ℕ) :
    (∑ᶠ p : ℕ × ℕ × (Fin (v - 1) → ℕ),
        q ^ ((p.1 + 1).choose 2 + (p.1 + p.2.1 + 1).choose 2 + quadTailExp p.2.2) *
          qTrinomPair q L p.1 p.2.1 * combinedBressoudProd q (p.2.1 : ℤ) p.2.2) =
      ∑ᶠ j : ℤ,
        (-1 : A) ^ j.natAbs *
          q ^ ((v : ℤ) * (2 * (v : ℤ) + 1) * j * j + (v : ℤ) * j).natAbs *
          qBinomZ q (2 * (L : ℤ) + 1) ((L : ℤ) - 2 * (v : ℤ) * j) := by
  have hd : 0 < v - 1 := by omega
  rw [finsum_eq_sum_of_support_subset _ (support_companion_4_21_subset q hv L)]
  simp only [cCompanionBox, Finset.product_eq_sprod, Finset.sum_product]
  refine (Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun k hk ↦ ?_).trans
    (companion_4_21_sum_range q hv L)
  exact (finsum_mul_combinedBressoudProd_eq_sum hd q k
    (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) _).symm

private lemma exists_norm_combinedBressoudProd_le {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) {d : ℕ} (hd : 0 < d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k : ℤ) (n : Fin d → ℕ), ‖combinedBressoudProd q k n‖ ≤ C := by
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  obtain ⟨B₁, hB₁_pos, hB₁⟩ := exists_norm_qBinomZ_le hq
  obtain ⟨B₂, hB₂_pos, hB₂⟩ := exists_norm_qBinomZ_le hq2
  refine ⟨B₂ * B₁ ^ (d - 1), by positivity, fun k n ↦ ?_⟩
  rw [combinedBressoudProd_of_pos hd, norm_mul, norm_prod]
  exact mul_le_mul (hB₂ _ _)
    (prod_le_pow_const' _ (fun _ ↦ norm_nonneg _) fun _ ↦ hB₁ _ _)
    (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) hB₂_pos.le

/-- Summability of the joint series `\eqref{4.22}` on `ℕ × ℕ × (Fin (v - 1) → ℕ)` over any
complete normed field `𝕜` when $\lVert q \rVert < 1$ and $2 \le v$. -/
theorem summable_companion_4_22 {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {q : 𝕜}
    (hq : ‖q‖ < 1) {v : ℕ} (hv : 2 ≤ v) :
    Summable fun p : ℕ × ℕ × (Fin (v - 1) → ℕ) ↦
      q ^ ((p.1 + 1).choose 2 + (p.1 + p.2.1 + 1).choose 2 + quadTailExp p.2.2) *
        (TauCeti.qPochhammer q q p.1 * TauCeti.qPochhammer q q p.2.1)⁻¹ *
        combinedBressoudProd q (p.2.1 : ℤ) p.2.2 := by
  have hd : 0 < v - 1 := by omega
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := exists_norm_inv_qPochhammer_le hq
  obtain ⟨C₂, _, hC₂⟩ := exists_norm_combinedBressoudProd_le hq hd
  refine (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ ?_)
    ((summable_pow_prod_fin_sum (norm_nonneg q) hq (v - 1)).mul_left (C₁ * C₁ * C₂))).of_norm
  rw [norm_mul, norm_mul, norm_pow, mul_inv, norm_mul]
  have h1 := le_choose_two_succ (p.1 + p.2.1)
  have h2 := sum_le_quadTailExp' hd p.2.2
  have hexp : p.1 + p.2.1 + ∑ r : Fin (v - 1), p.2.2 r ≤
      (p.1 + 1).choose 2 + (p.1 + p.2.1 + 1).choose 2 + quadTailExp p.2.2 := by omega
  exact (mul_le_mul (mul_le_mul (pow_le_pow_of_le_one (norm_nonneg q) hq.le hexp)
    (mul_le_mul (hC₁ p.1) (hC₁ p.2.1) (norm_nonneg _) hC₁_pos.le) (by positivity) (by positivity))
    (hC₂ (p.2.1 : ℤ) p.2.2) (norm_nonneg _) (by positivity)).trans_eq (by ring)

/-- Modulus-$2 v (2 v + 1)$ companion identity `\eqref{4.22}` (`lines 750–760`) over any complete
normed field `𝕜`: for $\lVert q \rVert < 1$ and $2 \le v$, the $L \to \infty$ limit of
`\eqref{4.21}` evaluates to
$$\frac{(q^{2 v (2 v + 1)}, q^{2 v^2}, q^{2 v (v + 1)}; q^{2 v (2 v + 1)})_\infty}{(q)_\infty}.$$ -/
theorem companion_4_22 {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {q : 𝕜} (hq : ‖q‖ < 1)
    {v : ℕ} (hv : 2 ≤ v) :
    (∑' p : ℕ × ℕ × (Fin (v - 1) → ℕ),
        q ^ ((p.1 + 1).choose 2 + (p.1 + p.2.1 + 1).choose 2 + quadTailExp p.2.2) *
          (TauCeti.qPochhammer q q p.1 * TauCeti.qPochhammer q q p.2.1)⁻¹ *
          combinedBressoudProd q (p.2.1 : ℤ) p.2.2) =
      (TauCeti.qPochhammerInf (q ^ (2 * v * (2 * v + 1))) (q ^ (2 * v * (2 * v + 1))) *
          TauCeti.qPochhammerInf (q ^ (2 * v ^ 2)) (q ^ (2 * v * (2 * v + 1))) *
          TauCeti.qPochhammerInf (q ^ (2 * v * (v + 1))) (q ^ (2 * v * (2 * v + 1)))) /
        TauCeti.qPochhammerInf q q := by
  have hd : 0 < v - 1 := by omega
  have hc : (2 * (v : ℤ)) ≠ 0 := by omega
  let F : ℕ → 𝕜 := fun k ↦ ∑ᶠ n : Fin (v - 1) → ℕ, q ^ quadTailExp n * combinedBressoudProd q k n
  have hiter :
      (∑' p : ℕ × ℕ × (Fin (v - 1) → ℕ),
          q ^ ((p.1 + 1).choose 2 + (p.1 + p.2.1 + 1).choose 2 + quadTailExp p.2.2) *
            (TauCeti.qPochhammer q q p.1 * TauCeti.qPochhammer q q p.2.1)⁻¹ *
            combinedBressoudProd q (p.2.1 : ℤ) p.2.2) =
        ∑' m : ℕ, ∑' k : ℕ, q ^ ((m + 1).choose 2 + (m + k + 1).choose 2) *
          (TauCeti.qPochhammer q q m * TauCeti.qPochhammer q q k)⁻¹ * F k := by
    have hsumm := summable_companion_4_22 hq hv
    rw [hsumm.tsum_prod]
    refine tsum_congr fun m ↦ ?_
    have hsumm_m := hsumm.comp_injective (i := fun c : ℕ × (Fin (v - 1) → ℕ) ↦ (m, c))
      fun _ _ h ↦ (Prod.mk.inj h).2
    dsimp only [Function.comp_def] at hsumm_m
    rw [hsumm_m.tsum_prod]
    refine tsum_congr fun k ↦ ?_
    have hfin := finite_support_mul_combinedBressoudProd hd q k (fun n ↦ q ^ quadTailExp n)
    rw [show F k = ∑ n ∈ hfin.toFinset, q ^ quadTailExp n * combinedBressoudProd q k n from
        finsum_eq_sum _ hfin,
      tsum_eq_sum (s := hfin.toFinset)]
    · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ ↦ by rw [pow_add]; ring
    · intro n hn
      have h0 : q ^ quadTailExp n * combinedBressoudProd q (k : ℤ) n = 0 := by
        by_contra hnz; exact hn (hfin.mem_toFinset.mpr (Function.mem_support.mpr hnz))
      have hterm :
          q ^ ((m + 1).choose 2 + (m + k + 1).choose 2 + quadTailExp n) *
              (TauCeti.qPochhammer q q m * TauCeti.qPochhammer q q k)⁻¹ *
              combinedBressoudProd q (k : ℤ) n =
            q ^ ((m + 1).choose 2 + (m + k + 1).choose 2) *
              (TauCeti.qPochhammer q q m * TauCeti.qPochhammer q q k)⁻¹ *
              (q ^ quadTailExp n * combinedBressoudProd q (k : ℤ) n) := by
        rw [pow_add]; ring
      rw [hterm, h0, mul_zero]
  rw [hiter]
  let A₀ : ℕ := v * (2 * v + 1)
  have hA₀ : 0 < A₀ := mul_pos (by omega) (by omega)
  have hB₀ : -(A₀ : ℤ) < (v : ℤ) ∧ (v : ℤ) < (A₀ : ℤ) := by
    dsimp [A₀]; exact ⟨by nlinarith, by nlinarith⟩
  let β : ℤ → 𝕜 := fun j ↦ (-1 : 𝕜) ^ j.natAbs * q ^ ((v : ℤ) * j * j).natAbs
  let α : ℤ → 𝕜 := affineExtend (2 * (v : ℤ)) 0 β
  let φ : ℤ → ℤ := fun j ↦ 2 * (v : ℤ) * j
  have hφ : Function.Injective φ := fun _ _ h ↦ mul_left_cancel₀ hc h
  have hexp : ∀ j : ℤ,
      ((v : ℤ) * j * j).natAbs + (triInt (2 * (v : ℤ) * j)).natAbs =
        ((A₀ : ℤ) * j ^ 2 + (v : ℤ) * j).natAbs := fun j ↦ by
    have h1 : 0 ≤ (v : ℤ) * j * j := by nlinarith [mul_self_nonneg j]
    have htr : triInt (2 * (v : ℤ) * j) = 2 * ((v : ℤ) * j) * ((v : ℤ) * j) + (v : ℤ) * j := by
      simpa only [mul_assoc] using triInt_two_mul ((v : ℤ) * j)
    exact natAbs_add_eq h1 (triInt_nonneg _) (by dsimp [A₀]; rw [htr]; ring)
  have hterm_eq : ∀ j : ℤ,
      (-1 : 𝕜) ^ j.natAbs * q ^ ((A₀ : ℤ) * j ^ 2 + (v : ℤ) * j).natAbs =
        (-1 : 𝕜) ^ j * q ^ ((A₀ : ℤ) * j ^ 2 + (v : ℤ) * j) := fun j ↦ by
    have hnn : 0 ≤ (A₀ : ℤ) * j ^ 2 + (v : ℤ) * j := by
      simpa only [sq, mul_assoc] using quad_lin_nonneg ⟨hB₀.1.le, hB₀.2.le⟩ j
    rw [neg_one_pow_natAbs_eq_zpow, ← zpow_natCast q, Int.natAbs_of_nonneg hnn]
  have hα_vanish : ∀ r ∉ Set.range φ, α r = 0 := fun r hr ↦ by
    dsimp [α, affineExtend]; rw [sub_zero]; split_ifs with hmod
    · exact False.elim (hr ⟨r / (2 * (v : ℤ)), Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hmod)⟩)
    · rfl
  have hα : Summable fun r : ℤ ↦ ‖α r‖ * ‖q‖ ^ (triInt r).natAbs := by
    rw [← hφ.summable_iff fun r hr ↦ by rw [hα_vanish r hr, norm_zero, zero_mul]]
    refine (summable_norm_pow_quad_add_linear hq hA₀ (v : ℤ)).congr fun j ↦ ?_
    have hap := affineExtend_apply hc 0 β j; rw [add_zero] at hap
    dsimp [Function.comp_def, α, φ]; rw [hap, ← hterm_eq j]; dsimp [β]
    rw [← hexp j, pow_add, ← mul_assoc, norm_mul, norm_pow]
  have hF : ∀ k : ℕ, F k = ∑ᶠ r : ℤ, α r * qBinomZ q (k : ℤ) (((k : ℤ) - r) / 2) := fun k ↦ by
    dsimp only [F, α]
    rw [combined_refinement_4_14c q hv k, finsum_affineExtend_mul hc]
    exact finsum_congr fun j ↦ by rw [add_zero]
  rw [tsum_cTransform_finsum_iter_eq hq α F hα hF]
  have htsum_eq :
      (∑' r : ℤ, α r * q ^ (triInt r).natAbs) =
        ∑' j : ℤ, (-1 : 𝕜) ^ j * q ^ ((A₀ : ℤ) * j ^ 2 + (v : ℤ) * j) := by
    rw [← hφ.tsum_eq fun r hr ↦ by by_contra h0; exact hr (by simp [hα_vanish r h0])]
    refine tsum_congr fun j ↦ ?_
    have hap := affineExtend_apply hc 0 β j; rw [add_zero] at hap
    dsimp [φ, α]; rw [hap, ← hterm_eq j]; dsimp [β]; rw [mul_assoc, ← pow_add, hexp j]
  rw [htsum_eq, tsum_neg_one_pow_pow_quad_eq_qPochhammerInf hq hA₀ (v : ℤ) hB₀,
    show 2 * A₀ = 2 * v * (2 * v + 1) by dsimp [A₀]; ring,
    show ((A₀ : ℤ) - (v : ℤ)).toNat = 2 * v ^ 2 by
      rw [show (A₀ : ℤ) - (v : ℤ) = ((2 * v ^ 2 : ℕ) : ℤ) by dsimp [A₀]; ring,
        Int.toNat_natCast],
    show ((A₀ : ℤ) + (v : ℤ)).toNat = 2 * v * (v + 1) by
      rw [show (A₀ : ℤ) + (v : ℤ) = ((2 * v * (v + 1) : ℕ) : ℤ) by dsimp [A₀]; ring,
        Int.toNat_natCast],
    mul_comm (TauCeti.qPochhammerInf q q)⁻¹, ← div_eq_mul_inv]

end Companion421And422

/-! ### Base bilateral polynomial positivity `\eqref{4.15o}` and `\eqref{4.16w}` -/

section BaseFirstPositivityFamily

/-- Bilateral polynomial positivity `\eqref{4.15o}` (`lines 762–766`): for $2 \le v$ and
$L \in \mathbb{N}$,
$\sum_{j \in \mathbb{Z}} (-1)^{|j|} X^{|v (2 v + 1) j^2 + v j|} \binom{2 L + 1}{L - 2 v j}_X$
has nonnegative coefficients over any ordered commutative ring `R`. -/
theorem hasNonnegCoeffs_positivity_4_15o (R : Type*) [CommRing R] [PartialOrder R] [IsOrderedRing R]
    {v : ℕ} (hv : 2 ≤ v) (L : ℕ) :
    (∑ᶠ j : ℤ,
      (-1 : R[X]) ^ j.natAbs *
        (Polynomial.X : R[X]) ^ ((v : ℤ) * (2 * (v : ℤ) + 1) * j * j + (v : ℤ) * j).natAbs *
        qBinomZ (Polynomial.X : R[X]) (2 * (L : ℤ) + 1)
          ((L : ℤ) - 2 * (v : ℤ) * j)).HasNonnegCoeffs := by
  have hd : 0 < v - 1 := by omega
  rw [← companion_4_21_sum_range (Polynomial.X : R[X]) hv L]
  refine Polynomial.HasNonnegCoeffs.sum _ fun m _ ↦ Polynomial.HasNonnegCoeffs.sum _ fun k hk ↦ ?_
  rw [finsum_mul_combinedBressoudProd_eq_sum hd (Polynomial.X : R[X]) k
    (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
  exact Polynomial.HasNonnegCoeffs.sum _ fun n _ ↦
    ((Polynomial.hasNonnegCoeffs_X_pow _).mul
      (hasNonnegCoeffs_qTrinom_1_3 R L m k)).mul
      (hasNonnegCoeffs_combinedBressoudProd R (k : ℤ) n)

/-- Bilateral polynomial positivity `\eqref{4.16w}` (`lines 767–771`): applying the odd
$O$-transformation (`\eqref{2.i6e4i}`) to `\eqref{4.15o}` yields coefficient nonnegativity of
$\sum_{j \in \mathbb{Z}} (-1)^{|j|} X^{|v (1 + 10 v) j^2 + 5 v j|}
  \binom{2 L}{L - 1 - 4 v j}_X$ for $2 \le v$ and $L \in \mathbb{N}$. -/
theorem hasNonnegCoeffs_positivity_4_16w (R : Type*) [CommRing R] [PartialOrder R] [IsOrderedRing R]
    {v : ℕ} (hv : 2 ≤ v) (L : ℕ) :
    (∑ᶠ j : ℤ,
      (-1 : R[X]) ^ j.natAbs *
        (Polynomial.X : R[X]) ^ ((v : ℤ) * (1 + 10 * (v : ℤ)) * j * j + 5 * (v : ℤ) * j).natAbs *
        qBinomZ (Polynomial.X : R[X]) (2 * (L : ℤ))
          ((L : ℤ) - 1 - 4 * (v : ℤ) * j)).HasNonnegCoeffs := by
  have hc : (2 * (v : ℤ)) ≠ 0 := by omega
  set X : R[X] := Polynomial.X
  let β : ℤ → R[X] := fun j ↦
    (-1 : R[X]) ^ j.natAbs * X ^ ((v : ℤ) * (2 * (v : ℤ) + 1) * j * j + (v : ℤ) * j).natAbs
  let α : ℤ → R[X] := affineExtend (2 * (v : ℤ)) 0 β
  let F : ℕ → R[X] := fun k ↦
    ∑ᶠ j : ℤ, β j * qBinomZ X (2 * (k : ℤ) + 1) ((k : ℤ) - 2 * (v : ℤ) * j)
  have hF : ∀ k : ℕ, F k = ∑ᶠ r : ℤ, α r * polyQBinomZ R (2 * (k : ℤ) + 1) ((k : ℤ) - r) :=
    fun k ↦ by
      simp only [polyQBinomZ_def, F, α, X]
      rw [finsum_affineExtend_mul hc]
      exact finsum_congr fun _ ↦ by rw [add_zero]
  have hnn := hasNonnegCoeffs_finsum_polyOTransform R L α F hF fun k ↦
    hasNonnegCoeffs_positivity_4_15o R hv k
  simp only [polyQBinomZ_def, α] at hnn
  have heq :
      (∑ᶠ r : ℤ, affineExtend (2 * (v : ℤ)) 0 β r * X ^ (4 * (triInt r).natAbs) *
          qBinomZ X (2 * (L : ℤ)) ((L : ℤ) - 2 * r - 1)) =
        ∑ᶠ j : ℤ,
          (-1 : R[X]) ^ j.natAbs *
            X ^ ((v : ℤ) * (1 + 10 * (v : ℤ)) * j * j + 5 * (v : ℤ) * j).natAbs *
            qBinomZ X (2 * (L : ℤ)) ((L : ℤ) - 1 - 4 * (v : ℤ) * j) := by
    rw [show (∑ᶠ r : ℤ, affineExtend (2 * (v : ℤ)) 0 β r * X ^ (4 * (triInt r).natAbs) *
          qBinomZ X (2 * (L : ℤ)) ((L : ℤ) - 2 * r - 1)) =
        ∑ᶠ r : ℤ, affineExtend (2 * (v : ℤ)) 0 β r *
          (X ^ (4 * (triInt r).natAbs) * qBinomZ X (2 * (L : ℤ)) ((L : ℤ) - 2 * r - 1)) from
        finsum_congr fun _ ↦ mul_assoc _ _ _,
      finsum_affineExtend_mul hc]
    refine finsum_congr fun j ↦ ?_
    dsimp only [β]; rw [add_zero]
    have h1 := quad_v_S_nonneg (S := 1) (by omega : 1 ≤ v) j
    have h2 : 0 ≤ 4 * triInt (2 * (v : ℤ) * j) := mul_nonneg (by decide) (triInt_nonneg _)
    have htr : triInt (2 * (v : ℤ) * j) = 2 * ((v : ℤ) * j) * ((v : ℤ) * j) + (v : ℤ) * j := by
      simpa only [mul_assoc] using triInt_two_mul ((v : ℤ) * j)
    have h4abs : 4 * (triInt (2 * (v : ℤ) * j)).natAbs = (4 * triInt (2 * (v : ℤ) * j)).natAbs := by
      omega
    have hexp :
        ((v : ℤ) * (2 * (v : ℤ) + 1) * j * j + (v : ℤ) * j).natAbs +
            4 * (triInt (2 * (v : ℤ) * j)).natAbs =
          ((v : ℤ) * (1 + 10 * (v : ℤ)) * j * j + 5 * (v : ℤ) * j).natAbs := by
      rw [h4abs]
      exact natAbs_add_eq (by simpa using h1) h2 (by rw [htr]; ring)
    rw [← mul_assoc, mul_assoc ((-1 : R[X]) ^ j.natAbs), ← pow_add, hexp,
      show (L : ℤ) - 2 * (2 * (v : ℤ) * j) - 1 = (L : ℤ) - 1 - 4 * (v : ℤ) * j by ring]
  rwa [heq] at hnn

end BaseFirstPositivityFamily

end Papers.arxiv_2111_13994
