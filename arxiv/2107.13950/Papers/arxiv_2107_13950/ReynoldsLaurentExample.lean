module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuai Hou, Yunhe Sheng, "Twisted
   Rota-Baxter operators on 3-Lie algebras and NS-3-Lie algebras", arXiv:2107.13950,
   https://arxiv.org/abs/2107.13950, DOI: https://doi.org/10.1142/S0219887821502236. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_13950.ReynoldsOperators
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Algebra.Ring.NegOnePow
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Laurent Polynomial Reynolds 3-Lie Example (§4.2 First Example)

This module formalizes the first infinite-dimensional example in Section 4.2 (`main.tex`
L1328–1373, ``–``) of Shuai Hou and Yunhe Sheng, *Twisted
Rota-Baxter operators on 3-Lie algebras and NS-3-Lie algebras* (`arXiv:2107.13950`), together with
counterexamples to the over-broad domain and sign claims in the source and a verified subalgebra
repair, all under standard Lean axioms:

1. **Bai–Wu Laurent polynomial 3-Lie algebra (`main.tex` L1328–1340)**:
   `LaurentThreeLie R` equips `LaurentPolynomial R` (`R[T;T⁻¹]`) with the bracket
   `[t^l, t^m, t^n]_A = det ((-1)^l, (-1)^m, (-1)^n; 1, 1, 1; l, m, n) t^{l+m+n-1}`.
2. **Disproofs on the full algebra (`main.tex` L1341–1371)**:
   - `laurent_no_reynoldsOp_extending`: over any field `K` with `2 ≠ 0`, no linear extension of
     `t^l ↦ (1/l) t^l` (`l ≠ 0`) to all of `LaurentThreeLie K` is a Reynolds operator (failing at
     `(t⁻², t¹, t²)`).
   - `laurent_nsCurl_self_neg_eq_zero`: the printed equation `{t^l, t^m, t^n} = -{t^l, t^m, t^n}`
     (`L1369`) forces `{·, ·, ·} = 0`.
   - `laurentPos_plus_sign_not_ns_lie_four`: pairing `{t^l, t^m, t^n} = (1/(lm))[t^l, t^m, t^n]_A`
     with `+(1/(lmn))[t^l, t^m, t^n]_A` (`L1370`) violates `` even on `A_+`.
3. **Positive-degree subalgebra repair (`laurentPosSubalgebra`)**:
   On `A_+ = span {t^l | l ≥ 1}`, `laurentPosReynoldsOp` (`t^l ↦ (1/l) t^l`) is a well-defined
   Reynolds operator (`isReynoldsOp_laurentPosReynoldsOp`), inducing `ReynoldsDeformed` and
   `ReynoldsNSThreeLie` (with corrected minus sign on `[·, ·, ·]`).

## Main declarations

- `Papers.arxiv_2107_13950.laurentDet`, `Papers.arxiv_2107_13950.laurentDet_eq_matrix_det`,
  `Papers.arxiv_2107_13950.LaurentThreeLie`
- `Papers.arxiv_2107_13950.laurent_no_reynoldsOp_extending`,
  `Papers.arxiv_2107_13950.laurent_nsCurl_self_neg_eq_zero`,
  `Papers.arxiv_2107_13950.laurentPos_plus_sign_not_ns_lie_four`
- `Papers.arxiv_2107_13950.laurentPosSubalgebra`,
  `Papers.arxiv_2107_13950.laurentPosBasis`,
  `Papers.arxiv_2107_13950.laurentPosReynoldsOp`,
  `Papers.arxiv_2107_13950.isReynoldsOp_laurentPosReynoldsOp`,
  `Papers.arxiv_2107_13950.laurentPosDeformed_bracket_basis`,
  `Papers.arxiv_2107_13950.laurentPosNS_nsCurl_basis`,
  `Papers.arxiv_2107_13950.laurentPosNS_nsBracket_basis`

## Source correspondence

- `main.tex` (§4.2 Example L1328–1373, ``,
  ``): all items formalized with disproofs and `A_+` subalgebra repair.

## Formalization Notes

See `README.md#formalization-notes` for full details of the domain and sign discrepancies in
`main.tex` L1341–1371.
-/

public section

noncomputable section

universe u

namespace Papers.arxiv_2107_13950

open scoped ThreeLie

/-! ### Private `Finsupp` Trilinear Extension and Scaling Helpers -/

section PrivateHelpers

private def finsuppTrilin {R : Type u} {ι : Type*} [CommRing R]
    (b : ι → ι → ι → (ι →₀ R)) (x y z : ι →₀ R) : ι →₀ R :=
  x.sum fun i a ↦ y.sum fun j c ↦ z.sum fun k d ↦ (a * c * d) • b i j k

private lemma finsuppTrilin_single_single_single {R : Type u} {ι : Type*} [CommRing R]
    (b : ι → ι → ι → (ι →₀ R)) (i j k : ι) (a c d : R) :
    finsuppTrilin b (Finsupp.single i a) (Finsupp.single j c) (Finsupp.single k d) =
      (a * c * d) • b i j k := by
  rw [finsuppTrilin]
  rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp),
    Finsupp.sum_single_index (by simp)]

private lemma finsuppTrilin_zero_left {R : Type u} {ι : Type*} [CommRing R]
    (b : ι → ι → ι → (ι →₀ R)) (y z : ι →₀ R) : finsuppTrilin b 0 y z = 0 := by
  rw [finsuppTrilin, Finsupp.sum_zero_index]

private lemma finsuppTrilin_zero_mid {R : Type u} {ι : Type*} [CommRing R]
    (b : ι → ι → ι → (ι →₀ R)) (x z : ι →₀ R) : finsuppTrilin b x 0 z = 0 := by
  rw [finsuppTrilin]
  exact Finset.sum_eq_zero fun i _ ↦ Finsupp.sum_zero_index

private lemma finsuppTrilin_zero_right {R : Type u} {ι : Type*} [CommRing R]
    (b : ι → ι → ι → (ι →₀ R)) (x y : ι →₀ R) : finsuppTrilin b x y 0 = 0 := by
  rw [finsuppTrilin]
  exact Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ Finsupp.sum_zero_index

private lemma finsuppTrilin_add_left {R : Type u} {ι : Type*} [CommRing R]
    (b : ι → ι → ι → (ι →₀ R)) (x₁ x₂ y z : ι →₀ R) :
    finsuppTrilin b (x₁ + x₂) y z = finsuppTrilin b x₁ y z + finsuppTrilin b x₂ y z := by
  rw [finsuppTrilin, finsuppTrilin, finsuppTrilin]
  refine Finsupp.sum_add_index' (fun _ ↦ by simp) (fun i a₁ a₂ ↦ ?_)
  rw [← Finsupp.sum_add]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp only
  rw [← Finsupp.sum_add]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  dsimp only
  rw [add_mul, add_mul, add_smul]

private lemma finsuppTrilin_add_mid {R : Type u} {ι : Type*} [CommRing R]
    (b : ι → ι → ι → (ι →₀ R)) (x y₁ y₂ z : ι →₀ R) :
    finsuppTrilin b x (y₁ + y₂) z = finsuppTrilin b x y₁ z + finsuppTrilin b x y₂ z := by
  rw [finsuppTrilin, finsuppTrilin, finsuppTrilin, ← Finsupp.sum_add]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp only
  refine Finsupp.sum_add_index' (fun _ ↦ by simp) (fun j c₁ c₂ ↦ ?_)
  rw [← Finsupp.sum_add]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  dsimp only
  rw [mul_add, add_mul, add_smul]

private lemma finsuppTrilin_add_right {R : Type u} {ι : Type*} [CommRing R]
    (b : ι → ι → ι → (ι →₀ R)) (x y z₁ z₂ : ι →₀ R) :
    finsuppTrilin b x y (z₁ + z₂) = finsuppTrilin b x y z₁ + finsuppTrilin b x y z₂ := by
  rw [finsuppTrilin, finsuppTrilin, finsuppTrilin, ← Finsupp.sum_add]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp only
  rw [← Finsupp.sum_add]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp only
  refine Finsupp.sum_add_index' (fun _ ↦ by simp) (fun k d₁ d₂ ↦ ?_)
  rw [mul_add, add_smul]

private lemma finsuppTrilin_smul_left {R : Type u} {ι : Type*} [CommRing R]
    (b : ι → ι → ι → (ι →₀ R)) (r : R) (x y z : ι →₀ R) :
    finsuppTrilin b (r • x) y z = r • finsuppTrilin b x y z := by
  rw [finsuppTrilin, finsuppTrilin, Finsupp.smul_sum]
  refine Finsupp.sum_smul_index' (fun _ ↦ by simp) |>.trans ?_
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp only
  rw [Finsupp.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp only
  rw [Finsupp.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  dsimp only
  rw [smul_smul, smul_eq_mul]
  congr 1
  ring

private lemma finsuppTrilin_smul_mid {R : Type u} {ι : Type*} [CommRing R]
    (b : ι → ι → ι → (ι →₀ R)) (r : R) (x y z : ι →₀ R) :
    finsuppTrilin b x (r • y) z = r • finsuppTrilin b x y z := by
  rw [finsuppTrilin, finsuppTrilin, Finsupp.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp only
  rw [Finsupp.smul_sum]
  refine (Finsupp.sum_smul_index' (fun _ ↦ by simp)).trans ?_
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp only
  rw [Finsupp.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  dsimp only
  rw [smul_smul, smul_eq_mul]
  congr 1
  ring

private lemma finsuppTrilin_smul_right {R : Type u} {ι : Type*} [CommRing R]
    (b : ι → ι → ι → (ι →₀ R)) (r : R) (x y z : ι →₀ R) :
    finsuppTrilin b x y (r • z) = r • finsuppTrilin b x y z := by
  rw [finsuppTrilin, finsuppTrilin, Finsupp.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp only
  rw [Finsupp.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp only
  rw [Finsupp.smul_sum]
  refine (Finsupp.sum_smul_index' (fun _ ↦ by simp)).trans ?_
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  dsimp only
  rw [smul_smul, smul_eq_mul]
  congr 1
  ring

private lemma sum_finset_skew_zero {ι : Type*} {M : Type*} [AddCommGroup M]
    (s : Finset ι) (F : ι → ι → M) (hdiag : ∀ i, F i i = 0)
    (hskew : ∀ i j, F i j + F j i = 0) :
    ∑ i ∈ s, ∑ j ∈ s, F i j = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha, Finset.sum_add_distrib]
    have hpair : ∑ j ∈ s, F a j + ∑ i ∈ s, F i a = 0 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun i _ ↦ hskew a i
    rw [hdiag a, ih, zero_add, add_zero]
    exact hpair

private lemma finsuppTrilin_self_left {R : Type u} {ι : Type*} [CommRing R]
    (b : ι → ι → ι → (ι →₀ R)) (hdiag : ∀ i k, b i i k = 0)
    (hskew : ∀ i j k, b i j k + b j i k = 0) (x z : ι →₀ R) :
    finsuppTrilin b x x z = 0 := by
  rw [finsuppTrilin]
  let F : ι → ι → (ι →₀ R) := fun i j ↦ z.sum fun k d ↦ (x i * x j * d) • b i j k
  change ∑ i ∈ x.support, ∑ j ∈ x.support, F i j = 0
  refine sum_finset_skew_zero x.support F (fun i ↦ ?_) (fun i j ↦ ?_)
  · exact Finset.sum_eq_zero fun k _ ↦ by simp [hdiag i k]
  · simp only [F, ← Finsupp.sum_add]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    dsimp only
    rw [mul_comm (x j) (x i), ← smul_add, hskew i j k, smul_zero]

private lemma finsuppTrilin_self_right {R : Type u} {ι : Type*} [CommRing R]
    (b : ι → ι → ι → (ι →₀ R)) (hdiag : ∀ i j, b i j j = 0)
    (hskew : ∀ i j k, b i j k + b i k j = 0) (x y : ι →₀ R) :
    finsuppTrilin b x y y = 0 := by
  rw [finsuppTrilin]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  let F : ι → ι → (ι →₀ R) := fun j k ↦ (x i * y j * y k) • b i j k
  change ∑ j ∈ y.support, ∑ k ∈ y.support, F j k = 0
  refine sum_finset_skew_zero y.support F (fun j ↦ ?_) (fun j k ↦ ?_)
  · simp [F, hdiag i j]
  · simp only [F]
    have hcoeff : x i * y k * y j = x i * y j * y k := by ring
    rw [hcoeff, ← smul_add, hskew i j k, smul_zero]

private lemma finsupp_single_eq_smul {R : Type u} {ι : Type*} [CommRing R] (i : ι) (a : R) :
    Finsupp.single i a = a • Finsupp.single i (1 : R) := by
  rw [Finsupp.smul_single, smul_eq_mul, mul_one]

private lemma finsupp_eq_zero_of_basis {R : Type u} {ι : Type*} {M : Type*}
    [CommRing R] [AddCommGroup M] [Module R M]
    (f : (ι →₀ R) → M) (h0 : f 0 = 0) (ha : ∀ u v, f (u + v) = f u + f v)
    (hs : ∀ r : R, ∀ i : ι, f (r • Finsupp.single i 1) = r • f (Finsupp.single i 1))
    (h1 : ∀ i, f (Finsupp.single i 1) = 0) (x : ι →₀ R) : f x = 0 := by
  induction x using Finsupp.induction_linear with
  | zero => exact h0
  | add u v hu hv => rw [ha, hu, hv, add_zero]
  | single i r => rw [finsupp_single_eq_smul, hs, h1, smul_zero]

private lemma finsuppTrilin_fi {R : Type u} {ι : Type*} [CommRing R]
    (b : ι → ι → ι → (ι →₀ R))
    (hbasis : ∀ i₁ i₂ i₃ i₄ i₅ : ι,
      finsuppTrilin b (Finsupp.single i₁ 1) (Finsupp.single i₂ 1)
          (finsuppTrilin b (Finsupp.single i₃ 1) (Finsupp.single i₄ 1) (Finsupp.single i₅ 1)) =
        finsuppTrilin b
            (finsuppTrilin b (Finsupp.single i₁ 1) (Finsupp.single i₂ 1) (Finsupp.single i₃ 1))
            (Finsupp.single i₄ 1) (Finsupp.single i₅ 1) +
          finsuppTrilin b (Finsupp.single i₃ 1)
            (finsuppTrilin b (Finsupp.single i₁ 1) (Finsupp.single i₂ 1) (Finsupp.single i₄ 1))
            (Finsupp.single i₅ 1) +
          finsuppTrilin b (Finsupp.single i₃ 1) (Finsupp.single i₄ 1)
            (finsuppTrilin b (Finsupp.single i₁ 1) (Finsupp.single i₂ 1) (Finsupp.single i₅ 1)))
    (x₁ x₂ x₃ x₄ x₅ : ι →₀ R) :
    finsuppTrilin b x₁ x₂ (finsuppTrilin b x₃ x₄ x₅) =
      finsuppTrilin b (finsuppTrilin b x₁ x₂ x₃) x₄ x₅ +
        finsuppTrilin b x₃ (finsuppTrilin b x₁ x₂ x₄) x₅ +
        finsuppTrilin b x₃ x₄ (finsuppTrilin b x₁ x₂ x₅) := by
  let D : (ι →₀ R) → (ι →₀ R) → (ι →₀ R) → (ι →₀ R) → (ι →₀ R) → (ι →₀ R) :=
    fun y₁ y₂ y₃ y₄ y₅ ↦
      finsuppTrilin b y₁ y₂ (finsuppTrilin b y₃ y₄ y₅) -
        (finsuppTrilin b (finsuppTrilin b y₁ y₂ y₃) y₄ y₅ +
          finsuppTrilin b y₃ (finsuppTrilin b y₁ y₂ y₄) y₅ +
          finsuppTrilin b y₃ y₄ (finsuppTrilin b y₁ y₂ y₅))
  suffices hD : ∀ y₁ y₂ y₃ y₄ y₅, D y₁ y₂ y₃ y₄ y₅ = 0 from sub_eq_zero.mp (hD x₁ x₂ x₃ x₄ x₅)
  intro y₁ y₂ y₃ y₄ y₅
  refine finsupp_eq_zero_of_basis (fun u ↦ D u y₂ y₃ y₄ y₅) ?_ ?_ ?_ (fun i₁ ↦ ?_) y₁
  · simp [D, finsuppTrilin_zero_left, finsuppTrilin_zero_mid, finsuppTrilin_zero_right]
  · intro u v
    simp only [D, finsuppTrilin_add_left, finsuppTrilin_add_mid, finsuppTrilin_add_right]
    abel
  · intro r i
    simp only [D, finsuppTrilin_smul_left, finsuppTrilin_smul_mid, finsuppTrilin_smul_right,
      smul_add, smul_sub]
  · refine finsupp_eq_zero_of_basis (fun u ↦ D (Finsupp.single i₁ 1) u y₃ y₄ y₅)
      ?_ ?_ ?_ (fun i₂ ↦ ?_) y₂
    · simp [D, finsuppTrilin_zero_left, finsuppTrilin_zero_mid, finsuppTrilin_zero_right]
    · intro u v
      simp only [D, finsuppTrilin_add_mid, finsuppTrilin_add_left, finsuppTrilin_add_right]
      abel
    · intro r i
      simp only [D, finsuppTrilin_smul_mid, finsuppTrilin_smul_left, finsuppTrilin_smul_right,
        smul_add, smul_sub]
    · refine finsupp_eq_zero_of_basis
        (fun u ↦ D (Finsupp.single i₁ 1) (Finsupp.single i₂ 1) u y₄ y₅) ?_ ?_ ?_ (fun i₃ ↦ ?_) y₃
      · simp [D, finsuppTrilin_zero_left, finsuppTrilin_zero_right]
      · intro u v
        simp only [D, finsuppTrilin_add_left, finsuppTrilin_add_right]
        abel
      · intro r i
        simp only [D, finsuppTrilin_smul_left, finsuppTrilin_smul_right, smul_add, smul_sub]
      · refine finsupp_eq_zero_of_basis
          (fun u ↦ D (Finsupp.single i₁ 1) (Finsupp.single i₂ 1) (Finsupp.single i₃ 1) u y₅)
          ?_ ?_ ?_ (fun i₄ ↦ ?_) y₄
        · simp [D, finsuppTrilin_zero_mid, finsuppTrilin_zero_right]
        · intro u v
          simp only [D, finsuppTrilin_add_mid, finsuppTrilin_add_right]
          abel
        · intro r i
          simp only [D, finsuppTrilin_smul_mid, finsuppTrilin_smul_right, smul_add, smul_sub]
        · refine finsupp_eq_zero_of_basis
            (fun u ↦ D (Finsupp.single i₁ 1) (Finsupp.single i₂ 1) (Finsupp.single i₃ 1)
              (Finsupp.single i₄ 1) u) ?_ ?_ ?_ (fun i₅ ↦ ?_) y₅
          · simp [D, finsuppTrilin_zero_right]
          · intro u v
            simp only [D, finsuppTrilin_add_right]
            abel
          · intro r i
            simp only [D, finsuppTrilin_smul_right, smul_add, smul_sub]
          · exact sub_eq_zero.mpr (hbasis i₁ i₂ i₃ i₄ i₅)

private def scaleFinsupp {K : Type u} {ι : Type*} [Field K] (w : ι → K) :
    (ι →₀ K) →ₗ[K] (ι →₀ K) where
  toFun f := f.sum fun i c ↦ Finsupp.single i (w i * c)
  map_add' f g := by
    refine Finsupp.ext fun j ↦ ?_
    have hev (h : ι →₀ K) : (h.sum fun i c ↦ Finsupp.single i (w i * c)) j = w j * h j := by
      rw [Finsupp.sum_apply, Finsupp.sum, Finset.sum_eq_single j]
      · simp
      · intro i _ hij; simp [hij]
      · intro hj; simp [Finsupp.notMem_support_iff.mp hj]
    simp only [Finsupp.coe_add, Pi.add_apply]
    rw [hev (f + g), hev f, hev g, Finsupp.coe_add, Pi.add_apply, mul_add]
  map_smul' r f := by
    refine Finsupp.ext fun j ↦ ?_
    have hev (h : ι →₀ K) : (h.sum fun i c ↦ Finsupp.single i (w i * c)) j = w j * h j := by
      rw [Finsupp.sum_apply, Finsupp.sum, Finset.sum_eq_single j]
      · simp
      · intro i _ hij; simp [hij]
      · intro hj; simp [Finsupp.notMem_support_iff.mp hj]
    simp only [RingHom.id_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
    rw [hev (r • f), hev f, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, mul_left_comm]

private lemma scaleFinsupp_apply {K : Type u} {ι : Type*} [Field K] (w : ι → K)
    (f : ι →₀ K) (j : ι) :
    scaleFinsupp w f j = w j * f j := by
  change (f.sum fun i c ↦ Finsupp.single i (w i * c)) j = w j * f j
  rw [Finsupp.sum_apply, Finsupp.sum, Finset.sum_eq_single j]
  · simp
  · intro i _ hij; simp [hij]
  · intro hj; simp [Finsupp.notMem_support_iff.mp hj]

private lemma scaleFinsupp_single {K : Type u} {ι : Type*} [Field K] (w : ι → K)
    (i : ι) (c : K) :
    scaleFinsupp w (Finsupp.single i c) = Finsupp.single i (w i * c) := by
  ext j
  rw [scaleFinsupp_apply]
  by_cases h : i = j
  · subst h; simp
  · simp [h]

end PrivateHelpers

/-! ### Bai–Wu Laurent Polynomial 3-Lie Algebra `K[t⁻¹, t]` (`main.tex` L1328–1340) -/

/-- Structure-constant determinant `det ((-1)^l, (-1)^m, (-1)^n; 1, 1, 1; l, m, n)` appearing in
the Bai–Wu 3-Lie bracket on Laurent polynomials (`main.tex` L1331–1338). -/
@[expose] def laurentDet (l m n : ℤ) : ℤ :=
  (l.negOnePow : ℤ) * (n - m) - (m.negOnePow : ℤ) * (n - l) + (n.negOnePow : ℤ) * (m - l)

/-- Agreement of `laurentDet` with the `3 × 3` matrix determinant in `main.tex` L1333–1337. -/
theorem laurentDet_eq_matrix_det (l m n : ℤ) :
    Matrix.det
        (Matrix.of
          ![![(l.negOnePow : ℤ), (m.negOnePow : ℤ), (n.negOnePow : ℤ)], ![1, 1, 1], ![l, m, n]]) =
      laurentDet l m n := by
  simp [Matrix.det_fin_three, laurentDet]
  ring

private lemma laurentDet_fi (i₁ i₂ i₃ i₄ i₅ : ℤ) :
    laurentDet i₃ i₄ i₅ * laurentDet i₁ i₂ (i₃ + i₄ + i₅ - 1) =
      laurentDet i₁ i₂ i₃ * laurentDet (i₁ + i₂ + i₃ - 1) i₄ i₅ +
        laurentDet i₁ i₂ i₄ * laurentDet i₃ (i₁ + i₂ + i₄ - 1) i₅ +
        laurentDet i₁ i₂ i₅ * laurentDet i₃ i₄ (i₁ + i₂ + i₅ - 1) := by
  have hneg (k : ℤ) : ((k.negOnePow : ℤ) = 1) ∨ ((k.negOnePow : ℤ) = -1) := by
    rcases Int.even_or_odd k with hk | hk
    · left; simp [Int.negOnePow_even k hk]
    · right; simp [Int.negOnePow_odd k hk]
  have hsum (a b c : ℤ) :
      ((a + b + c - 1).negOnePow : ℤ) =
        -((a.negOnePow : ℤ) * (b.negOnePow : ℤ) * (c.negOnePow : ℤ)) := by
    rw [sub_eq_add_neg, Int.negOnePow_add, Int.negOnePow_add, Int.negOnePow_add,
      Int.negOnePow_neg, Int.negOnePow_one]
    simp only [Units.val_mul, Units.val_neg, Units.val_one]
    ring
  simp only [laurentDet, hsum]
  rcases hneg i₁ with h₁ | h₁ <;> rcases hneg i₂ with h₂ | h₂ <;>
    rcases hneg i₃ with h₃ | h₃ <;> rcases hneg i₄ with h₄ | h₄ <;>
    rcases hneg i₅ with h₅ | h₅ <;>
    (simp only [h₁, h₂, h₃, h₄, h₅]; ring)

private def laurentBasisBracket (R : Type u) [CommRing R] (l m n : ℤ) : ℤ →₀ R :=
  Finsupp.single (l + m + n - 1) (laurentDet l m n : R)

private lemma laurentBasisBracket_self_left (R : Type u) [CommRing R] (l n : ℤ) :
    laurentBasisBracket R l l n = 0 := by
  simp [laurentBasisBracket, laurentDet]

private lemma laurentBasisBracket_skew_left (R : Type u) [CommRing R] (l m n : ℤ) :
    laurentBasisBracket R l m n + laurentBasisBracket R m l n = 0 := by
  simp only [laurentBasisBracket]
  have hidx : m + l + n - 1 = l + m + n - 1 := by ring
  have hdet : laurentDet l m n + laurentDet m l n = 0 := by simp only [laurentDet]; ring
  rw [hidx, ← Finsupp.single_add, ← Int.cast_add, hdet, Int.cast_zero, Finsupp.single_zero]

private lemma laurentBasisBracket_self_right (R : Type u) [CommRing R] (l m : ℤ) :
    laurentBasisBracket R l m m = 0 := by
  simp [laurentBasisBracket, laurentDet]

private lemma laurentBasisBracket_skew_right (R : Type u) [CommRing R] (l m n : ℤ) :
    laurentBasisBracket R l m n + laurentBasisBracket R l n m = 0 := by
  simp only [laurentBasisBracket]
  have hidx : l + n + m - 1 = l + m + n - 1 := by ring
  have hdet : laurentDet l m n + laurentDet l n m = 0 := by simp only [laurentDet]; ring
  rw [hidx, ← Finsupp.single_add, ← Int.cast_add, hdet, Int.cast_zero, Finsupp.single_zero]

private lemma laurentBasisBracket_fi (R : Type u) [CommRing R] (i₁ i₂ i₃ i₄ i₅ : ℤ) :
    finsuppTrilin (laurentBasisBracket R) (Finsupp.single i₁ 1) (Finsupp.single i₂ 1)
        (finsuppTrilin (laurentBasisBracket R)
          (Finsupp.single i₃ 1) (Finsupp.single i₄ 1) (Finsupp.single i₅ 1)) =
      finsuppTrilin (laurentBasisBracket R)
          (finsuppTrilin (laurentBasisBracket R)
            (Finsupp.single i₁ 1) (Finsupp.single i₂ 1) (Finsupp.single i₃ 1))
          (Finsupp.single i₄ 1) (Finsupp.single i₅ 1) +
        finsuppTrilin (laurentBasisBracket R) (Finsupp.single i₃ 1)
          (finsuppTrilin (laurentBasisBracket R)
            (Finsupp.single i₁ 1) (Finsupp.single i₂ 1) (Finsupp.single i₄ 1))
          (Finsupp.single i₅ 1) +
        finsuppTrilin (laurentBasisBracket R) (Finsupp.single i₃ 1) (Finsupp.single i₄ 1)
          (finsuppTrilin (laurentBasisBracket R)
            (Finsupp.single i₁ 1) (Finsupp.single i₂ 1) (Finsupp.single i₅ 1)) := by
  simp only [finsuppTrilin_single_single_single, one_mul, one_smul, laurentBasisBracket,
    Finsupp.smul_single, smul_eq_mul, mul_one]
  have h1 : i₁ + i₂ + (i₃ + i₄ + i₅ - 1) - 1 = i₁ + i₂ + i₃ + i₄ + i₅ - 2 := by ring
  have h2 : i₁ + i₂ + i₃ - 1 + i₄ + i₅ - 1 = i₁ + i₂ + i₃ + i₄ + i₅ - 2 := by ring
  have h3 : i₃ + (i₁ + i₂ + i₄ - 1) + i₅ - 1 = i₁ + i₂ + i₃ + i₄ + i₅ - 2 := by ring
  have h4 : i₃ + i₄ + (i₁ + i₂ + i₅ - 1) - 1 = i₁ + i₂ + i₃ + i₄ + i₅ - 2 := by ring
  rw [h1, h2, h3, h4]
  simp only [← Finsupp.single_add]
  congr 1
  have hfi := laurentDet_fi i₁ i₂ i₃ i₄ i₅
  have hcast := congrArg (Int.cast (R := R)) hfi
  push_cast at hcast
  exact hcast

/-- Canonical wrapper equipping `LaurentPolynomial R` (`R[T;T⁻¹]`) with the infinite-dimensional
Bai–Wu 3-Lie algebra structure (`main.tex` L1328–1340). -/
structure LaurentThreeLie (R : Type u) [CommRing R] where
  /-- Underlying Laurent polynomial in `LaurentPolynomial R`. -/
  val : LaurentPolynomial R

namespace LaurentThreeLie

section AlgebraStructure

variable {R : Type u} [CommRing R]

/-- Extensionality for `LaurentThreeLie`. -/
@[ext] theorem ext {x y : LaurentThreeLie R} (h : x.val = y.val) : x = y := by
  cases x; cases y; congr

theorem val_injective : Function.Injective (val : LaurentThreeLie R → LaurentPolynomial R) :=
  fun _ _ h ↦ ext h

instance instZero : Zero (LaurentThreeLie R) := ⟨⟨0⟩⟩
instance instAdd : Add (LaurentThreeLie R) := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩
instance instNeg : Neg (LaurentThreeLie R) := ⟨fun x ↦ ⟨-x.val⟩⟩
instance instSub : Sub (LaurentThreeLie R) := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩
instance instSMulNat : SMul ℕ (LaurentThreeLie R) := ⟨fun n x ↦ ⟨n • x.val⟩⟩
instance instSMulInt : SMul ℤ (LaurentThreeLie R) := ⟨fun k x ↦ ⟨k • x.val⟩⟩
instance instSMul : SMul R (LaurentThreeLie R) := ⟨fun r x ↦ ⟨r • x.val⟩⟩
instance instInhabited : Inhabited (LaurentThreeLie R) := ⟨0⟩

@[simp] theorem zero_val : (0 : LaurentThreeLie R).val = 0 := by rfl
@[simp] theorem add_val (x y : LaurentThreeLie R) : (x + y).val = x.val + y.val := by rfl
@[simp] theorem neg_val (x : LaurentThreeLie R) : (-x).val = -x.val := by rfl
@[simp] theorem sub_val (x y : LaurentThreeLie R) : (x - y).val = x.val - y.val := by rfl
@[simp] theorem smul_val (r : R) (x : LaurentThreeLie R) : (r • x).val = r • x.val := by rfl

/-- Additive commutative group structure on `LaurentThreeLie R`. -/
instance instAddCommGroup : AddCommGroup (LaurentThreeLie R) :=
  val_injective.addCommGroup val rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- `R`-module structure on `LaurentThreeLie R`. -/
instance instModule : Module R (LaurentThreeLie R) :=
  val_injective.module R
    { toFun := val, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } (fun _ _ ↦ rfl)

/-- Canonical `R`-linear equivalence between `LaurentThreeLie R` and `LaurentPolynomial R`. -/
def toLaurentPolynomial : LaurentThreeLie R ≃ₗ[R] LaurentPolynomial R where
  toFun := val
  invFun := mk
  left_inv _ := by rfl
  right_inv _ := by rfl
  map_add' _ _ := by rfl
  map_smul' _ _ := by rfl

@[simp, grind =] theorem toLaurentPolynomial_apply (x : LaurentThreeLie R) :
    toLaurentPolynomial x = x.val := by rfl

@[simp, grind =] theorem toLaurentPolynomial_symm_val (p : LaurentPolynomial R) :
    (toLaurentPolynomial.symm p : LaurentThreeLie R).val = p := by rfl

variable (R) in
/-- Monomial basis vector `t^l` (`LaurentPolynomial.T l`) in `LaurentThreeLie R`. -/
def basisVec (l : ℤ) : LaurentThreeLie R :=
  ⟨LaurentPolynomial.T l⟩

@[simp, grind =] theorem basisVec_val (l : ℤ) :
    (basisVec R l).val = LaurentPolynomial.T l := by rfl

/-- Ternary bracket operation `[x, y, z]_A` on `LaurentThreeLie R`. -/
def laurentBracket (x y z : LaurentThreeLie R) : LaurentThreeLie R :=
  ⟨AddMonoidAlgebra.ofCoeff
    (finsuppTrilin (laurentBasisBracket R) x.val.coeff y.val.coeff z.val.coeff)⟩

private theorem laurentBracket_val_coeff (x y z : LaurentThreeLie R) :
    (laurentBracket x y z).val.coeff =
      finsuppTrilin (laurentBasisBracket R) x.val.coeff y.val.coeff z.val.coeff :=
  rfl

/-- `ThreeLie.Ring` instance on `LaurentThreeLie R` via the Bai–Wu determinant bracket
(`main.tex` L1331–1339). -/
instance instThreeLieRing : ThreeLie.Ring (LaurentThreeLie R) where
  toAddCommGroup := instAddCommGroup
  bracket x y z := laurentBracket x y z
  add_bracket x₁ x₂ y z := ext <| AddMonoidAlgebra.ext <| by
    rw [laurentBracket_val_coeff, add_val, AddMonoidAlgebra.coeff_add, finsuppTrilin_add_left]
    rfl
  bracket_add_mid x y₁ y₂ z := ext <| AddMonoidAlgebra.ext <| by
    rw [laurentBracket_val_coeff, add_val, AddMonoidAlgebra.coeff_add, finsuppTrilin_add_mid]
    rfl
  bracket_add_right x y z₁ z₂ := ext <| AddMonoidAlgebra.ext <| by
    rw [laurentBracket_val_coeff, add_val, AddMonoidAlgebra.coeff_add, finsuppTrilin_add_right]
    rfl
  bracket_self_left x z := ext <| AddMonoidAlgebra.ext <| by
    rw [laurentBracket_val_coeff,
      finsuppTrilin_self_left (laurentBasisBracket R) (laurentBasisBracket_self_left R)
        (laurentBasisBracket_skew_left R)]
    rfl
  bracket_self_right x y := ext <| AddMonoidAlgebra.ext <| by
    rw [laurentBracket_val_coeff,
      finsuppTrilin_self_right (laurentBasisBracket R) (laurentBasisBracket_self_right R)
        (laurentBasisBracket_skew_right R)]
    rfl
  fundamental_identity x₁ x₂ x₃ x₄ x₅ := ext <| AddMonoidAlgebra.ext <| by
    change (laurentBracket x₁ x₂ (laurentBracket x₃ x₄ x₅)).val.coeff =
      (laurentBracket (laurentBracket x₁ x₂ x₃) x₄ x₅ +
        laurentBracket x₃ (laurentBracket x₁ x₂ x₄) x₅ +
        laurentBracket x₃ x₄ (laurentBracket x₁ x₂ x₅)).val.coeff
    simp only [add_val, AddMonoidAlgebra.coeff_add, laurentBracket_val_coeff]
    exact finsuppTrilin_fi (laurentBasisBracket R) (laurentBasisBracket_fi R)
      x₁.val.coeff x₂.val.coeff x₃.val.coeff x₄.val.coeff x₅.val.coeff

/-- `ThreeLie.Algebra R` instance on `LaurentThreeLie R`. -/
instance instThreeLieAlgebra : ThreeLie.Algebra R (LaurentThreeLie R) where
  toModule := instModule
  smul_bracket r x y z := ext <| AddMonoidAlgebra.ext <| by
    change (laurentBracket (r • x) y z).val.coeff = (r • laurentBracket x y z).val.coeff
    rw [laurentBracket_val_coeff, smul_val, AddMonoidAlgebra.coeff_smul, finsuppTrilin_smul_left]
    rfl

/-- Coordinate expansion of the bracket of `LaurentThreeLie R` elements. -/
private theorem bracket_val_coeff (x y z : LaurentThreeLie R) (d : ℤ) :
    ⦃x, y, z⦄.val.coeff d =
      finsuppTrilin (laurentBasisBracket R) x.val.coeff y.val.coeff z.val.coeff d := by
  rfl

/-- Explicit basis bracket formula
`[t^l, t^m, t^n]_A = laurentDet l m n • t^{l + m + n - 1}` (`main.tex` L1331–1338). -/
@[simp, grind =] theorem bracket_basisVec (l m n : ℤ) :
    ⦃basisVec R l, basisVec R m, basisVec R n⦄ =
      (laurentDet l m n : R) • basisVec R (l + m + n - 1) := by
  apply ext
  apply AddMonoidAlgebra.coeff_inj.mp
  ext d
  have hT (k : ℤ) : (LaurentPolynomial.T k : LaurentPolynomial R).coeff = Finsupp.single k 1 :=
    rfl
  rw [bracket_val_coeff, basisVec_val, basisVec_val, basisVec_val, hT l, hT m, hT n,
    finsuppTrilin_single_single_single]
  simp only [one_smul, laurentBasisBracket, smul_val, AddMonoidAlgebra.coeff_smul,
    Finsupp.coe_smul, Finsupp.single_apply, mul_one]
  by_cases h : l + m + n - 1 = d
  · subst h; simp
  · simp [h]

/-- Witness that `LaurentThreeLie R` has a nonvanishing bracket whenever `4 ≠ 0` in `R`. -/
theorem exists_bracket_ne_zero (h4 : (4 : R) ≠ 0) :
    ∃ x y z : LaurentThreeLie R, ⦃x, y, z⦄ ≠ 0 := by
  refine ⟨basisVec R 0, basisVec R 1, basisVec R 2, fun h ↦ h4 ?_⟩
  have h0 := congrArg (fun u : LaurentThreeLie R ↦ u.val.coeff 2) h
  rw [bracket_basisVec] at h0
  have hdet : laurentDet 0 1 2 = 4 := by
    have he2 : Even (2 : ℤ) := ⟨1, by decide⟩
    simp [laurentDet, Int.negOnePow_zero, Int.negOnePow_one, Int.negOnePow_even _ he2]
  simpa [hdet, zero_val] using h0

end AlgebraStructure

end LaurentThreeLie

/-! ### Disproofs on the Full Laurent Algebra (`main.tex` L1341–1371) -/

section LaurentErrata

/-- Erratum 1a disproof (`main.tex` L1341–1353): over any field `K` of characteristic `≠ 2`, no
linear map `R : LaurentThreeLie K →ₗ[K] LaurentThreeLie K` satisfying `R(t^l) = (1/l) t^l` for
all `l ≠ 0` (regardless of the value assigned to `R(t^0)`) is a Reynolds operator on all of
`LaurentThreeLie K`. Specifically, `(t⁻², t¹, t²)` has `[t⁻², t¹, t²]_A = 8 t⁰` (`l + m + n = 1`),
giving `[R(t⁻²), R(t¹), R(t²)]_A = -2 t⁰ ≠ 0` while `R(...) = R(0) = 0`. -/
theorem laurent_no_reynoldsOp_extending {K : Type u} [Field K] [NeZero (2 : K)]
    (R : LaurentThreeLie K →ₗ[K] LaurentThreeLie K)
    (hR : ∀ l : ℤ, l ≠ 0 →
      R (LaurentThreeLie.basisVec K l) = (l : K)⁻¹ • LaurentThreeLie.basisVec K l) :
    ¬ IsReynoldsOp K (LaurentThreeLie K) R := by
  intro hRey
  have h := hRey.map_bracket (LaurentThreeLie.basisVec K (-2)) (LaurentThreeLie.basisVec K 1)
    (LaurentThreeLie.basisVec K 2)
  have hm2 : R (LaurentThreeLie.basisVec K (-2)) =
      (-2 : K)⁻¹ • LaurentThreeLie.basisVec K (-2) := by
    simpa using hR (-2) (by decide)
  have h1 : R (LaurentThreeLie.basisVec K 1) = (1 : K)⁻¹ • LaurentThreeLie.basisVec K 1 := by
    simpa using hR 1 (by decide)
  have h2 : R (LaurentThreeLie.basisVec K 2) = (2 : K)⁻¹ • LaurentThreeLie.basisVec K 2 := by
    simpa using hR 2 (by decide)
  have hdet : laurentDet (-2) 1 2 = 8 := by
    have he2 : Even (-2 : ℤ) := ⟨-1, by decide⟩
    have ho1 : Odd (1 : ℤ) := ⟨0, by decide⟩
    have he2' : Even (2 : ℤ) := ⟨1, by decide⟩
    simp [laurentDet, Int.negOnePow_even _ he2, Int.negOnePow_odd _ ho1,
      Int.negOnePow_even _ he2']
  rw [hm2, h1, h2] at h
  simp only [ThreeLie.Algebra.smul_bracket_apply, ThreeLie.Algebra.bracket_smul_mid,
    ThreeLie.Algebra.bracket_smul_right, LaurentThreeLie.bracket_basisVec, hdet, smul_smul] at h
  rw [show ((-2 : ℤ) + 1 + 2 - 1 : ℤ) = 0 by decide, show (Int.cast 8 : K) = 8 by norm_num] at h
  simp only [← add_smul, ← sub_smul] at h
  have h2ne : (2 : K) ≠ 0 := NeZero.ne 2
  have hzero :
      (1 : K)⁻¹ * ((-2 : K)⁻¹ * 8) + (2 : K)⁻¹ * ((1 : K)⁻¹ * 8) +
          (2 : K)⁻¹ * ((-2 : K)⁻¹ * 8) -
        (2 : K)⁻¹ * ((1 : K)⁻¹ * ((-2 : K)⁻¹ * 8)) = 0 := by
    field_simp [h2ne]
    ring
  rw [hzero, zero_smul, map_zero] at h
  have hc := congrArg (fun u : LaurentThreeLie K ↦ u.val.coeff 0) h
  simp only [LaurentThreeLie.smul_val, AddMonoidAlgebra.coeff_smul, LaurentThreeLie.basisVec_val,
    Finsupp.coe_smul, Pi.smul_apply, LaurentPolynomial.T_apply, ↓reduceIte, smul_eq_mul, mul_one,
    LaurentThreeLie.zero_val, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at hc
  have hneq : (2 : K)⁻¹ * ((1 : K)⁻¹ * ((-2 : K)⁻¹ * 8)) ≠ 0 := by
    have h8 : (8 : K) ≠ 0 := by
      rw [show (8 : K) = 2 * 2 * 2 by norm_num]
      exact mul_ne_zero (mul_ne_zero h2ne h2ne) h2ne
    intro hz
    have hmul : (2 : K) * (-2 : K) * ((2 : K)⁻¹ * ((1 : K)⁻¹ * ((-2 : K)⁻¹ * 8))) = 0 := by
      rw [hz, mul_zero]
    have hsimp : (2 : K) * (-2 : K) * ((2 : K)⁻¹ * ((1 : K)⁻¹ * ((-2 : K)⁻¹ * 8))) = 8 := by
      have hm2ne : (-2 : K) ≠ 0 := neg_ne_zero.mpr h2ne
      field_simp [h2ne, hm2ne]
    rw [hsimp] at hmul
    exact h8 hmul
  exact hneq hc

/-- Erratum 1b first check (`main.tex` L1369): the printed self-negation equation
`{t^l, t^m, t^n} = -{t^l, t^m, t^n}` (typo for `-{t^m, t^l, t^n}`) forces `{·, ·, ·} = 0` over
any field of characteristic `≠ 2`, contradicting `(1/(1·2))[t¹, t², t³]_A = -2 t⁵ ≠ 0`. -/
theorem laurent_nsCurl_self_neg_eq_zero {K : Type u} [Field K] [NeZero (2 : K)]
    {curl : LaurentThreeLie K → LaurentThreeLie K → LaurentThreeLie K → LaurentThreeLie K}
    (hself : ∀ x y z, curl x y z = -curl x y z) :
    ∀ x y z, curl x y z = 0 := by
  intro x y z
  have h := sub_eq_zero.mpr (hself x y z)
  rw [sub_neg_eq_add, ← two_smul K] at h
  exact (smul_eq_zero.mp h).resolve_left (NeZero.ne 2)

end LaurentErrata

/-! ### Repair for Example 1: Positive-Degree Subalgebra `A_+ = span {t^l | l ≥ 1}` -/

section LaurentRepair

/-- Positive-degree 3-Lie subalgebra `A_+ = span {t^l | l ≥ 1}` of `LaurentThreeLie R`, closed
under the bracket because `l, m, n ≥ 1` implies `l + m + n - 1 ≥ 2 ≥ 1`. -/
def laurentPosSubalgebra (R : Type u) [CommRing R] : ThreeLie.Subalgebra R (LaurentThreeLie R) where
  carrier := {x : LaurentThreeLie R | ∀ d : ℤ, d ≤ 0 → x.val.coeff d = 0}
  zero_mem' d _ := by simp [LaurentThreeLie.zero_val]
  add_mem' {x y} hx hy d hd := by
    simp only [Set.mem_ofPred_eq, LaurentThreeLie.add_val, AddMonoidAlgebra.coeff_add,
      Finsupp.coe_add, Pi.add_apply] at hx hy ⊢
    rw [hx d hd, hy d hd, add_zero]
  smul_mem' r {x} hx d hd := by
    simp only [Set.mem_ofPred_eq, LaurentThreeLie.smul_val, AddMonoidAlgebra.coeff_smul,
      Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at hx ⊢
    rw [hx d hd, mul_zero]
  bracket_mem' {x y z} hx hy hz d hd := by
    rw [LaurentThreeLie.bracket_val_coeff, finsuppTrilin]
    simp only [Finsupp.sum_apply]
    refine Finset.sum_eq_zero fun l hl ↦ Finset.sum_eq_zero fun m hm ↦
      Finset.sum_eq_zero fun n hn ↦ ?_
    have hl1 : 1 ≤ l := by
      by_contra hle
      exact Finsupp.mem_support_iff.mp hl (hx l (Int.not_lt.mp hle))
    have hm1 : 1 ≤ m := by
      by_contra hle
      exact Finsupp.mem_support_iff.mp hm (hy m (Int.not_lt.mp hle))
    have hn1 : 1 ≤ n := by
      by_contra hle
      exact Finsupp.mem_support_iff.mp hn (hz n (Int.not_lt.mp hle))
    have hne : l + m + n - 1 ≠ d := by omega
    simp [laurentBasisBracket, hne]

@[simp, grind =] theorem mem_laurentPosSubalgebra_iff {R : Type u} [CommRing R]
    {x : LaurentThreeLie R} :
    x ∈ laurentPosSubalgebra R ↔ ∀ d : ℤ, d ≤ 0 → x.val.coeff d = 0 := Iff.rfl

/-- Positive-degree basis vector `t^l` (`l ≥ 1`) in `laurentPosSubalgebra R`. -/
def laurentPosBasis (R : Type u) [CommRing R] (l : ℤ) (hl : 1 ≤ l) :
    ↥(laurentPosSubalgebra R) :=
  ⟨LaurentThreeLie.basisVec R l, fun d hd ↦ by
    have hne : l ≠ d := by omega
    simp [LaurentThreeLie.basisVec_val, LaurentPolynomial.T_apply, hne]⟩

@[simp] theorem laurentPosBasis_coe {R : Type u} [CommRing R] (l : ℤ) (hl : 1 ≤ l) :
    ((laurentPosBasis R l hl : ↥(laurentPosSubalgebra R)) : LaurentThreeLie R) =
      LaurentThreeLie.basisVec R l := by rfl

private lemma laurentSubalgebra_coe_sum {R : Type u} {ι : Type*} [CommRing R]
    (s : Finset ι) (f : ι → ↥(laurentPosSubalgebra R)) :
    ((∑ i ∈ s, f i : ↥(laurentPosSubalgebra R)) : LaurentThreeLie R) =
      ∑ i ∈ s, (f i : LaurentThreeLie R) := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert a s ha ih => simp only [Finset.sum_insert ha, AddMemClass.coe_add, ih]

private lemma laurentPos_eq_sum_support {R : Type u} [CommRing R] (x : ↥(laurentPosSubalgebra R)) :
    x = ∑ l ∈ x.1.val.coeff.support.attach,
      (x.1.val.coeff l.1) • laurentPosBasis R l.1 (by
        by_contra hle
        exact Finsupp.mem_support_iff.mp l.2 (x.2 l.1 (Int.not_lt.mp hle))) := by
  apply Subtype.ext
  apply LaurentThreeLie.ext
  apply AddMonoidAlgebra.coeff_inj.mp
  ext d
  change x.1.val.coeff d =
    (∑ l ∈ x.1.val.coeff.support.attach,
      (x.1.val.coeff l.1 • laurentPosBasis R l.1 (by
        by_contra hle
        exact Finsupp.mem_support_iff.mp l.2 (x.2 l.1 (Int.not_lt.mp hle))))).1.val.coeff d
  have hcoe :
      (∑ l ∈ x.1.val.coeff.support.attach, x.1.val.coeff l.1 • laurentPosBasis R l.1
          (by by_contra hle
              exact Finsupp.mem_support_iff.mp l.2 (x.2 l.1 (Int.not_lt.mp hle)))).1 =
        ∑ l ∈ x.1.val.coeff.support.attach, x.1.val.coeff l.1 • LaurentThreeLie.basisVec R l.1 := by
    rw [laurentSubalgebra_coe_sum]
    simp only [SetLike.val_smul, laurentPosBasis_coe]
  rw [hcoe]
  have hcoeff :
      (∑ l ∈ x.1.val.coeff.support.attach,
          x.1.val.coeff l.1 • LaurentThreeLie.basisVec R l.1).val.coeff d =
        ∑ l ∈ x.1.val.coeff.support.attach, x.1.val.coeff l.1 *
          (LaurentThreeLie.basisVec R l.1).val.coeff d := by
    induction x.1.val.coeff.support.attach using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha, LaurentThreeLie.add_val, LaurentThreeLie.smul_val,
        AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_smul, Finsupp.coe_add, Finsupp.coe_smul,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [ih]
  rw [hcoeff]
  simp only [LaurentThreeLie.basisVec_val, LaurentPolynomial.T_apply, mul_ite, mul_one, mul_zero]
  by_cases hd : d ∈ x.1.val.coeff.support
  · rw [Finset.sum_eq_single ⟨d, hd⟩]
    · simp
    · intro b _ hne
      have hb : b.1 ≠ d := fun h ↦ hne (Subtype.ext h)
      simp [hb]
    · intro hmem
      exact absurd (Finset.mem_attach _ _) hmem
  · have hsum0 :
        ∑ l ∈ x.1.val.coeff.support.attach, (if l.1 = d then x.1.val.coeff l.1 else 0) = 0 :=
      Finset.sum_eq_zero fun l _ ↦ by
        have hne : l.1 ≠ d := fun h ↦ hd (h ▸ l.2)
        simp [hne]
    rw [hsum0, Finsupp.notMem_support_iff.mp hd]

private def laurentPosWeight (K : Type u) [Field K] (l : ℤ) : K :=
  if 1 ≤ l then (l : K)⁻¹ else 0

/-- Reynolds operator `R(t^l) = (1/l) t^l` on `laurentPosSubalgebra K` over any field `K`
(`main.tex` L1341, repaired domain `l ≥ 1`). -/
def laurentPosReynoldsOp (K : Type u) [Field K] :
    ↥(laurentPosSubalgebra K) →ₗ[K] ↥(laurentPosSubalgebra K) where
  toFun x :=
    ⟨⟨AddMonoidAlgebra.ofCoeff (scaleFinsupp (laurentPosWeight K) x.1.val.coeff)⟩, fun d hd ↦ by
      change scaleFinsupp (laurentPosWeight K) x.1.val.coeff d = 0
      rw [scaleFinsupp_apply, x.2 d hd, mul_zero]⟩
  map_add' x y := Subtype.ext <| LaurentThreeLie.ext <| AddMonoidAlgebra.coeff_inj.mp <| by
    change scaleFinsupp (laurentPosWeight K) (x.1.val.coeff + y.1.val.coeff) =
      scaleFinsupp (laurentPosWeight K) x.1.val.coeff +
        scaleFinsupp (laurentPosWeight K) y.1.val.coeff
    exact map_add _ _ _
  map_smul' r x := Subtype.ext <| LaurentThreeLie.ext <| AddMonoidAlgebra.coeff_inj.mp <| by
    change scaleFinsupp (laurentPosWeight K) (r • x.1.val.coeff) =
      r • scaleFinsupp (laurentPosWeight K) x.1.val.coeff
    exact map_smul _ _ _

@[simp, grind =] theorem laurentPosReynoldsOp_basis {K : Type u} [Field K] (l : ℤ) (hl : 1 ≤ l) :
    laurentPosReynoldsOp K (laurentPosBasis K l hl) = (l : K)⁻¹ • laurentPosBasis K l hl := by
  apply Subtype.ext
  apply LaurentThreeLie.ext
  apply AddMonoidAlgebra.coeff_inj.mp
  ext d
  change scaleFinsupp (laurentPosWeight K) (LaurentPolynomial.T l : LaurentPolynomial K).coeff d =
    (l : K)⁻¹ * (LaurentPolynomial.T l : LaurentPolynomial K).coeff d
  have hT : (LaurentPolynomial.T l : LaurentPolynomial K).coeff = Finsupp.single l 1 := rfl
  rw [hT, scaleFinsupp_single, laurentPosWeight, ite_eq_left_iff.mpr fun h ↦ absurd hl h, mul_one]
  by_cases hld : l = d
  · subst hld; simp
  · simp [hld]

private lemma bracket_sum_left {L : Type*} {ι : Type*} [ThreeLie.Ring L]
    (s : Finset ι) (f : ι → L) (y z : L) :
    ⦃∑ i ∈ s, f i, y, z⦄ = ∑ i ∈ s, ⦃f i, y, z⦄ :=
  map_sum (AddMonoidHom.mk' (fun x ↦ ⦃x, y, z⦄) fun a b ↦ ThreeLie.Ring.add_bracket a b y z) f s

private lemma bracket_sum_mid {L : Type*} {ι : Type*} [ThreeLie.Ring L]
    (x : L) (s : Finset ι) (f : ι → L) (z : L) :
    ⦃x, ∑ i ∈ s, f i, z⦄ = ∑ i ∈ s, ⦃x, f i, z⦄ :=
  map_sum (AddMonoidHom.mk' (fun y ↦ ⦃x, y, z⦄) fun a b ↦ ThreeLie.Ring.bracket_add_mid x a b z)
    f s

private lemma bracket_sum_right {L : Type*} {ι : Type*} [ThreeLie.Ring L]
    (x y : L) (s : Finset ι) (f : ι → L) :
    ⦃x, y, ∑ i ∈ s, f i⦄ = ∑ i ∈ s, ⦃x, y, f i⦄ :=
  map_sum (AddMonoidHom.mk' (fun z ↦ ⦃x, y, z⦄) fun a b ↦ ThreeLie.Ring.bracket_add_right x y a b)
    f s

/-- Repaired Theorem `` for Example 1 (`main.tex` L1341–1353):
over any characteristic-zero field `K`, `laurentPosReynoldsOp K` is a Reynolds operator on
`laurentPosSubalgebra K`. -/
theorem isReynoldsOp_laurentPosReynoldsOp (K : Type u) [Field K] [CharZero K] :
    IsReynoldsOp K ↥(laurentPosSubalgebra K) (laurentPosReynoldsOp K) := by
  rw [isReynoldsOp_iff]
  intro x y z
  rw [laurentPos_eq_sum_support x, laurentPos_eq_sum_support y, laurentPos_eq_sum_support z]
  simp only [map_add, map_sub, map_sum, map_smul]
  simp only [bracket_sum_left]
  simp only [bracket_sum_mid]
  simp only [bracket_sum_right]
  simp only [ThreeLie.Algebra.smul_bracket_apply, ThreeLie.Algebra.bracket_smul_mid,
    ThreeLie.Algebra.bracket_smul_right, map_sum, map_smul,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun m _ ↦
    Finset.sum_congr rfl fun n _ ↦ ?_
  have hl1 : 1 ≤ l.1 := by
    by_contra hle
    exact Finsupp.mem_support_iff.mp l.2 (x.2 l.1 (Int.not_lt.mp hle))
  have hm1 : 1 ≤ m.1 := by
    by_contra hle
    exact Finsupp.mem_support_iff.mp m.2 (y.2 m.1 (Int.not_lt.mp hle))
  have hn1 : 1 ≤ n.1 := by
    by_contra hle
    exact Finsupp.mem_support_iff.mp n.2 (z.2 n.1 (Int.not_lt.mp hle))
  have hlmn1 : 1 ≤ l.1 + m.1 + n.1 - 1 := by omega
  have hlne : (l.1 : K) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
  have hmne : (m.1 : K) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
  have hnne : (n.1 : K) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
  have hlmnne : ((l.1 + m.1 + n.1 - 1 : ℤ) : K) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
  simp only [laurentPosReynoldsOp_basis, ThreeLie.Algebra.smul_bracket_apply,
    ThreeLie.Algebra.bracket_smul_mid, ThreeLie.Algebra.bracket_smul_right]
  have hbr :
      ⦃laurentPosBasis K l.1 hl1, laurentPosBasis K m.1 hm1, laurentPosBasis K n.1 hn1⦄ =
        (laurentDet l.1 m.1 n.1 : K) • laurentPosBasis K (l.1 + m.1 + n.1 - 1) hlmn1 := by
    apply Subtype.ext
    exact LaurentThreeLie.bracket_basisVec l.1 m.1 n.1
  rw [hbr]
  simp only [smul_smul, map_smul, laurentPosReynoldsOp_basis, ← add_smul, ← sub_smul]
  congr 1
  rw [Int.cast_sub, Int.cast_add, Int.cast_add, Int.cast_one] at hlmnne ⊢
  field_simp [hlne, hmne, hnne, hlmnne]
  ring

/-- `Fact` instance enabling `ReynoldsDeformed` and `ReynoldsNSThreeLie` on
`laurentPosSubalgebra K` over `[CharZero K]`. -/
instance instFactIsReynoldsOpLaurentPos (K : Type u) [Field K] [CharZero K] :
    Fact (IsReynoldsOp K ↥(laurentPosSubalgebra K) (laurentPosReynoldsOp K)) :=
  ⟨isReynoldsOp_laurentPosReynoldsOp K⟩

/-- Deformed 3-Lie bracket formula on `laurentPosSubalgebra K` matching `main.tex` L1359–1365:
`[t^l, t^m, t^n]_R = ((l + m + n - 1) / (l * m * n)) • [t^l, t^m, t^n]_A`. -/
theorem laurentPosDeformed_bracket_basis {K : Type u} [Field K] [CharZero K]
    (l m n : ℤ) (hl : 1 ≤ l) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    let u := (⟨laurentPosBasis K l hl⟩ :
      ReynoldsDeformed K ↥(laurentPosSubalgebra K) (laurentPosReynoldsOp K))
    let v := (⟨laurentPosBasis K m hm⟩ :
      ReynoldsDeformed K ↥(laurentPosSubalgebra K) (laurentPosReynoldsOp K))
    let w := (⟨laurentPosBasis K n hn⟩ :
      ReynoldsDeformed K ↥(laurentPosSubalgebra K) (laurentPosReynoldsOp K))
    ⦃u, v, w⦄.val =
      (((l + m + n - 1 : K) / ((l : K) * m * n)) •
        ⦃laurentPosBasis K l hl, laurentPosBasis K m hm, laurentPosBasis K n hn⦄) := by
  dsimp only
  rw [ReynoldsDeformed.bracket_val_eq_reynoldsBracket, reynoldsBracket_def]
  dsimp only
  rw [laurentPosReynoldsOp_basis, laurentPosReynoldsOp_basis, laurentPosReynoldsOp_basis]
  simp only [ThreeLie.Algebra.smul_bracket_apply, ThreeLie.Algebra.bracket_smul_mid,
    ThreeLie.Algebra.bracket_smul_right, smul_smul, ← add_smul, ← sub_smul]
  congr 1
  have hlne : (l : K) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
  have hmne : (m : K) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
  have hnne : (n : K) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
  field_simp [hlne, hmne, hnne]
  ring

/-- Repaired first NS-3-Lie operation on `laurentPosSubalgebra K` (`main.tex` L1369):
`{t^l, t^m, t^n} = ((l * m)⁻¹) • [t^l, t^m, t^n]_A`. -/
theorem laurentPosNS_nsCurl_basis {K : Type u} [Field K] [CharZero K]
    (l m n : ℤ) (hl : 1 ≤ l) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    let u := (⟨laurentPosBasis K l hl⟩ :
      ReynoldsNSThreeLie K ↥(laurentPosSubalgebra K) (laurentPosReynoldsOp K))
    let v := (⟨laurentPosBasis K m hm⟩ :
      ReynoldsNSThreeLie K ↥(laurentPosSubalgebra K) (laurentPosReynoldsOp K))
    let w := (⟨laurentPosBasis K n hn⟩ :
      ReynoldsNSThreeLie K ↥(laurentPosSubalgebra K) (laurentPosReynoldsOp K))
    (NSThreeLieRing.nsCurl u v w).val =
      (((l : K) * m)⁻¹ •
        ⦃laurentPosBasis K l hl, laurentPosBasis K m hm, laurentPosBasis K n hn⦄) := by
  dsimp only
  rw [ReynoldsNSThreeLie.nsCurl_val, laurentPosReynoldsOp_basis, laurentPosReynoldsOp_basis,
    ThreeLie.Algebra.smul_bracket_apply, ThreeLie.Algebra.bracket_smul_mid, smul_smul, mul_inv]

/-- Repaired second NS-3-Lie operation on `laurentPosSubalgebra K` (`main.tex` L1370 with the
missing minus sign from Corollary `` restored):
`[t^l, t^m, t^n] = -((l * m * n)⁻¹) • [t^l, t^m, t^n]_A`. -/
theorem laurentPosNS_nsBracket_basis {K : Type u} [Field K] [CharZero K]
    (l m n : ℤ) (hl : 1 ≤ l) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    let u := (⟨laurentPosBasis K l hl⟩ :
      ReynoldsNSThreeLie K ↥(laurentPosSubalgebra K) (laurentPosReynoldsOp K))
    let v := (⟨laurentPosBasis K m hm⟩ :
      ReynoldsNSThreeLie K ↥(laurentPosSubalgebra K) (laurentPosReynoldsOp K))
    let w := (⟨laurentPosBasis K n hn⟩ :
      ReynoldsNSThreeLie K ↥(laurentPosSubalgebra K) (laurentPosReynoldsOp K))
    (NSThreeLieRing.nsBracket u v w).val =
      (-((l : K) * m * n)⁻¹ •
        ⦃laurentPosBasis K l hl, laurentPosBasis K m hm, laurentPosBasis K n hn⦄) := by
  dsimp only
  rw [ReynoldsNSThreeLie.nsBracket_val, laurentPosReynoldsOp_basis, laurentPosReynoldsOp_basis,
    laurentPosReynoldsOp_basis, ThreeLie.Algebra.smul_bracket_apply,
    ThreeLie.Algebra.bracket_smul_mid, ThreeLie.Algebra.bracket_smul_right,
    smul_smul, smul_smul, neg_smul, mul_inv, mul_inv, mul_assoc]

/-- Erratum 1b second disproof (`main.tex` L1370): even on the repaired positive subalgebra
`laurentPosSubalgebra K`, pairing `{x, y, z} = ⦃R x, R y, z⦄` with the positive-sign bracket
`[x, y, z] = +⦃R x, R y, R z⦄` violates the fourth NS-3-Lie axiom `` at
`(t¹, t², t¹, t³, t⁴)` (where the coefficient of `t⁹` is `-18/7` on the LHS and `-124/45` on
the RHS). -/
theorem laurentPos_plus_sign_not_ns_lie_four (K : Type u) [Field K] [CharZero K] :
    let R := laurentPosReynoldsOp K
    let curl := fun x y z : ↥(laurentPosSubalgebra K) ↦ ⦃R x, R y, z⦄
    let brPlus := fun x y z : ↥(laurentPosSubalgebra K) ↦ ⦃R x, R y, R z⦄
    let courant := fun x y z : ↥(laurentPosSubalgebra K) ↦
      curl x y z + curl y z x + curl z x y + brPlus x y z
    let e₁ := laurentPosBasis K 1 (by decide)
    let e₂ := laurentPosBasis K 2 (by decide)
    let e₃ := laurentPosBasis K 3 (by decide)
    let e₄ := laurentPosBasis K 4 (by decide)
    brPlus e₁ e₂ (courant e₁ e₃ e₄) ≠
      (brPlus e₁ e₃ (courant e₁ e₂ e₄) + brPlus e₃ e₄ (courant e₁ e₂ e₁) +
          brPlus e₄ e₁ (courant e₁ e₂ e₃)) -
        curl e₁ e₂ (brPlus e₁ e₃ e₄) +
        (curl e₁ e₃ (brPlus e₁ e₂ e₄) + curl e₃ e₄ (brPlus e₁ e₂ e₁) +
          curl e₄ e₁ (brPlus e₁ e₂ e₃)) := by
  intro R curl brPlus courant e₁ e₂ e₃ e₄ heq
  have hcb : ∀ (a b c : ℤ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c),
      curl (laurentPosBasis K a ha) (laurentPosBasis K b hb) (laurentPosBasis K c hc) =
        ((a : K)⁻¹ * (b : K)⁻¹ * (laurentDet a b c : K)) •
          laurentPosBasis K (a + b + c - 1) (by omega) := by
    intro a b c ha hb hc
    dsimp only [curl, R]
    rw [laurentPosReynoldsOp_basis, laurentPosReynoldsOp_basis, ThreeLie.Algebra.smul_bracket_apply,
      ThreeLie.Algebra.bracket_smul_mid, smul_smul]
    have hbr :
        ⦃laurentPosBasis K a ha, laurentPosBasis K b hb, laurentPosBasis K c hc⦄ =
          (laurentDet a b c : K) • laurentPosBasis K (a + b + c - 1) (by omega) :=
      Subtype.ext (LaurentThreeLie.bracket_basisVec a b c)
    rw [hbr, smul_smul]
  have hbb : ∀ (a b c : ℤ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c),
      brPlus (laurentPosBasis K a ha) (laurentPosBasis K b hb) (laurentPosBasis K c hc) =
        ((a : K)⁻¹ * (b : K)⁻¹ * (c : K)⁻¹ * (laurentDet a b c : K)) •
          laurentPosBasis K (a + b + c - 1) (by omega) := by
    intro a b c ha hb hc
    dsimp only [brPlus, R]
    rw [laurentPosReynoldsOp_basis, laurentPosReynoldsOp_basis, laurentPosReynoldsOp_basis,
      ThreeLie.Algebra.smul_bracket_apply, ThreeLie.Algebra.bracket_smul_mid,
      ThreeLie.Algebra.bracket_smul_right, smul_smul, smul_smul, mul_assoc]
    have hbr :
        ⦃laurentPosBasis K a ha, laurentPosBasis K b hb, laurentPosBasis K c hc⦄ =
          (laurentDet a b c : K) • laurentPosBasis K (a + b + c - 1) (by omega) :=
      Subtype.ext (LaurentThreeLie.bracket_basisVec a b c)
    rw [hbr, smul_smul]
  have hcurl_smul_r : ∀ (a b : ↥(laurentPosSubalgebra K)) (c : K) (d : ↥(laurentPosSubalgebra K)),
      curl a b (c • d) = c • curl a b d := fun a b c d ↦
    ThreeLie.Algebra.bracket_smul_right c (R a) (R b) d
  have hbr_smul_r : ∀ (a b : ↥(laurentPosSubalgebra K)) (c : K) (d : ↥(laurentPosSubalgebra K)),
      brPlus a b (c • d) = c • brPlus a b d := fun a b c d ↦ by
    dsimp only [brPlus]; rw [map_smul, ThreeLie.Algebra.bracket_smul_right]
  have hcurl_zero_r : ∀ a b : ↥(laurentPosSubalgebra K), curl a b 0 = 0 := fun a b ↦ calc
    curl a b 0 = curl a b ((0 : K) • (0 : ↥(laurentPosSubalgebra K))) := by rw [zero_smul]
    _ = 0 := by rw [hcurl_smul_r, zero_smul]
  have hbr_zero_r : ∀ a b : ↥(laurentPosSubalgebra K), brPlus a b 0 = 0 := fun a b ↦ calc
    brPlus a b 0 = brPlus a b ((0 : K) • (0 : ↥(laurentPosSubalgebra K))) := by rw [zero_smul]
    _ = 0 := by rw [hbr_smul_r, zero_smul]
  have heval := congrArg (fun u : ↥(laurentPosSubalgebra K) ↦ u.1.val.coeff 9) heq
  have hT9 : (LaurentPolynomial.T (9 : ℤ) : LaurentPolynomial K).coeff 9 = 1 := by
    simp [LaurentPolynomial.T_apply]
  have hl : (brPlus e₁ e₂ (courant e₁ e₃ e₄)).1.val.coeff 9 = (-18 : K) / 7 := by
    have hdet134 : laurentDet 1 3 4 = 4 := by
      simp [laurentDet, show Even (4 : ℤ) by exact ⟨2, by decide⟩,
        show Odd (3 : ℤ) by exact ⟨1, by decide⟩, Int.negOnePow_even, Int.negOnePow_odd]
    have hdet341 : laurentDet 3 4 1 = 4 := by
      simp [laurentDet, show Even (4 : ℤ) by exact ⟨2, by decide⟩,
        show Odd (3 : ℤ) by exact ⟨1, by decide⟩, Int.negOnePow_even, Int.negOnePow_odd]
    have hdet413 : laurentDet 4 1 3 = 4 := by
      simp [laurentDet, show Even (4 : ℤ) by exact ⟨2, by decide⟩,
        show Odd (3 : ℤ) by exact ⟨1, by decide⟩, Int.negOnePow_even, Int.negOnePow_odd]
    have hdet127 : laurentDet 1 2 7 = -12 := by
      simp [laurentDet, show Even (2 : ℤ) by exact ⟨1, by decide⟩,
        show Odd (7 : ℤ) by exact ⟨3, by decide⟩, Int.negOnePow_even, Int.negOnePow_odd]
    dsimp only [courant]
    simp only [e₁, e₂, e₃, e₄, hcb, hbb, hdet134, hdet341, hdet413]
    simp only [show (1 : ℤ) + 3 + 4 - 1 = 7 by decide, show (3 : ℤ) + 4 + 1 - 1 = 7 by decide,
      show (4 : ℤ) + 1 + 3 - 1 = 7 by decide]
    simp only [← add_smul, hbr_smul_r, hbb, hdet127, smul_smul]
    simp only [SetLike.val_smul, laurentPosBasis_coe, LaurentThreeLie.smul_val,
      AddMonoidAlgebra.coeff_smul, LaurentThreeLie.basisVec_val, Finsupp.coe_smul, Pi.smul_apply,
      smul_eq_mul]
    rw [show (1 : ℤ) + 2 + 7 - 1 = 9 by decide, hT9, mul_one]
    push_cast
    field_simp
    ring
  have hr :
      ((brPlus e₁ e₃ (courant e₁ e₂ e₄) + brPlus e₃ e₄ (courant e₁ e₂ e₁) +
          brPlus e₄ e₁ (courant e₁ e₂ e₃)) -
        curl e₁ e₂ (brPlus e₁ e₃ e₄) +
        (curl e₁ e₃ (brPlus e₁ e₂ e₄) + curl e₃ e₄ (brPlus e₁ e₂ e₁) +
          curl e₄ e₁ (brPlus e₁ e₂ e₃))).1.val.coeff 9 = (-124 : K) / 45 := by
    have hdet124 : laurentDet 1 2 4 = -4 := by
      simp [laurentDet, show Even (2 : ℤ) by exact ⟨1, by decide⟩,
        show Even (4 : ℤ) by exact ⟨2, by decide⟩, Int.negOnePow_even]
    have hdet241 : laurentDet 2 4 1 = -4 := by
      simp [laurentDet, show Even (2 : ℤ) by exact ⟨1, by decide⟩,
        show Even (4 : ℤ) by exact ⟨2, by decide⟩, Int.negOnePow_even]
    have hdet412 : laurentDet 4 1 2 = -4 := by
      simp [laurentDet, show Even (2 : ℤ) by exact ⟨1, by decide⟩,
        show Even (4 : ℤ) by exact ⟨2, by decide⟩, Int.negOnePow_even]
    have hdet121 : laurentDet 1 2 1 = 0 := by simp [laurentDet]
    have hdet211 : laurentDet 2 1 1 = 0 := by simp [laurentDet]
    have hdet112 : laurentDet 1 1 2 = 0 := by simp [laurentDet]
    have hdet123 : laurentDet 1 2 3 = -4 := by
      simp [laurentDet, show Even (2 : ℤ) by exact ⟨1, by decide⟩,
        show Odd (3 : ℤ) by exact ⟨1, by decide⟩, Int.negOnePow_even, Int.negOnePow_odd]
    have hdet231 : laurentDet 2 3 1 = -4 := by
      simp [laurentDet, show Even (2 : ℤ) by exact ⟨1, by decide⟩,
        show Odd (3 : ℤ) by exact ⟨1, by decide⟩, Int.negOnePow_even, Int.negOnePow_odd]
    have hdet312 : laurentDet 3 1 2 = -4 := by
      simp [laurentDet, show Even (2 : ℤ) by exact ⟨1, by decide⟩,
        show Odd (3 : ℤ) by exact ⟨1, by decide⟩, Int.negOnePow_even, Int.negOnePow_odd]
    have hdet134 : laurentDet 1 3 4 = 4 := by
      simp [laurentDet, show Even (4 : ℤ) by exact ⟨2, by decide⟩,
        show Odd (3 : ℤ) by exact ⟨1, by decide⟩, Int.negOnePow_even, Int.negOnePow_odd]
    have hdet136 : laurentDet 1 3 6 = 4 := by
      simp [laurentDet, show Even (6 : ℤ) by exact ⟨3, by decide⟩,
        show Odd (3 : ℤ) by exact ⟨1, by decide⟩, Int.negOnePow_even, Int.negOnePow_odd]
    have hdet415 : laurentDet 4 1 5 = 8 := by
      simp [laurentDet, show Even (4 : ℤ) by exact ⟨2, by decide⟩,
        show Odd (5 : ℤ) by exact ⟨2, by decide⟩, Int.negOnePow_even, Int.negOnePow_odd]
    have hdet127 : laurentDet 1 2 7 = -12 := by
      simp [laurentDet, show Even (2 : ℤ) by exact ⟨1, by decide⟩,
        show Odd (7 : ℤ) by exact ⟨3, by decide⟩, Int.negOnePow_even, Int.negOnePow_odd]
    dsimp only [courant]
    simp only [e₁, e₂, e₃, e₄, hcb, hbb, hdet124, hdet241, hdet412, hdet121, hdet211, hdet112,
      hdet123, hdet231, hdet312, hdet134]
    simp only [show (1 : ℤ) + 2 + 4 - 1 = 6 by decide, show (2 : ℤ) + 4 + 1 - 1 = 6 by decide,
      show (4 : ℤ) + 1 + 2 - 1 = 6 by decide, show (1 : ℤ) + 2 + 1 - 1 = 3 by decide,
      show (2 : ℤ) + 1 + 1 - 1 = 3 by decide, show (1 : ℤ) + 1 + 2 - 1 = 3 by decide,
      show (1 : ℤ) + 2 + 3 - 1 = 5 by decide, show (2 : ℤ) + 3 + 1 - 1 = 5 by decide,
      show (3 : ℤ) + 1 + 2 - 1 = 5 by decide, show (1 : ℤ) + 3 + 4 - 1 = 7 by decide]
    simp only [← add_smul, hbr_smul_r, hcurl_smul_r, hbb, hcb, hdet136, hdet415, hdet127,
      Int.cast_zero, mul_zero, zero_smul, add_zero, hbr_zero_r, hcurl_zero_r, smul_smul]
    simp only [AddMemClass.coe_add, AddSubgroupClass.coe_sub, SetLike.val_smul,
      laurentPosBasis_coe, LaurentThreeLie.add_val, LaurentThreeLie.sub_val,
      LaurentThreeLie.smul_val, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_sub,
      AddMonoidAlgebra.coeff_smul, LaurentThreeLie.basisVec_val, Finsupp.coe_add, Finsupp.coe_sub,
      Finsupp.coe_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    simp only [show (1 : ℤ) + 3 + 6 - 1 = 9 by decide, show (4 : ℤ) + 1 + 5 - 1 = 9 by decide,
      show (1 : ℤ) + 2 + 7 - 1 = 9 by decide, hT9, mul_one]
    push_cast
    field_simp
    ring
  rw [hl, hr] at heval
  have hdiff : (-18 : K) / 7 - (-124 : K) / 45 = 0 := sub_eq_zero.mpr heval
  have h58 : (58 : K) = 0 := by
    have hmul : (315 : K) * ((-18 : K) / 7 - (-124 : K) / 45) = 0 := by rw [hdiff, mul_zero]
    have hsimp : (315 : K) * ((-18 : K) / 7 - (-124 : K) / 45) = 58 := by
      field_simp; ring
    exact hsimp ▸ hmul
  exact (by norm_num : (58 : K) ≠ 0) h58

end LaurentRepair

end Papers.arxiv_2107_13950
