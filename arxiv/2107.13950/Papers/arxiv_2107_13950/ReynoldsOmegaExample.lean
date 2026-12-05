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
public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Algebra.Group.Finsupp
public import Mathlib.Data.Finsupp.SMul
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# `ω_∞` Reynolds 3-Lie Algebra Example (§4.2 Second Example)

This module formalizes the second infinite-dimensional example in Section 4.2 (`main.tex`
L1375–1439, ``–``) of Shuai Hou and Yunhe Sheng, *Twisted
Rota-Baxter operators on 3-Lie algebras and NS-3-Lie algebras* (`arXiv:2107.13950`), together with
a disproof of the unguarded full-algebra Reynolds-operator claim and a verified subalgebra repair,
all under standard Lean axioms:

1. **Chakrabortty–Kumar–Jain `ω_∞` 3-Lie algebra (`main.tex` L1375–1388)**:
   `OmegaInfty R` equips `(ℤ × ℤ) →₀ R` (with basis `ω^a_m` indexed by `(a, m) : ℤ × ℤ`) with the
   bracket `[ω^a_m, ω^b_n, ω^c_p] = det (1, 1, 1; m, n, p; a, b, c) ω^{a + b + c + 1}_{m + n + p}`.
2. **Disproof on the full `ω_∞` algebra (`main.tex` L1389–1404)**:
   - `omegaInfty_no_reynoldsOp_extending`: over any field `K` with `2 ≠ 0`, `m + a + 1` vanishes
     when `m + a + 1 = 0`, and no linear extension of `ω^a_m ↦ (m + a + 1)⁻¹ ω^a_m`
     (`m + a + 1 ≠ 0`) to all of `OmegaInfty K` is a Reynolds operator (failing at
     `(ω⁰₋₃, ω¹₋₁, ω⁰₁)`).
3. **Positive-weight subalgebra repair (`omegaPosSubalgebra`)**:
   On `W_+ = span {ω^a_m | m + a + 1 ≥ 1}`, `omegaPosReynoldsOp` (`ω^a_m ↦ (m + a + 1)⁻¹ ω^a_m`)
   is a well-defined Reynolds operator (`isReynoldsOp_omegaPosReynoldsOp`), inducing
   `ReynoldsDeformed` (`main.tex` L1406–1416) and `ReynoldsNSThreeLie` (note that `main.tex`
   L1417–1437 lies inside `\emptycomment{...}` and is outside the compiled scope).

## Main declarations

- `Papers.arxiv_2107_13950.omegaDet`, `Papers.arxiv_2107_13950.omegaDet_eq_matrix_det`,
  `Papers.arxiv_2107_13950.OmegaInfty`
- `Papers.arxiv_2107_13950.omegaInfty_no_reynoldsOp_extending`
- `Papers.arxiv_2107_13950.omegaPosSubalgebra`, `Papers.arxiv_2107_13950.omegaPosBasis`,
  `Papers.arxiv_2107_13950.omegaPosReynoldsOp`,
  `Papers.arxiv_2107_13950.isReynoldsOp_omegaPosReynoldsOp`,
  `Papers.arxiv_2107_13950.omegaPosDeformed_bracket_basis`,
  `Papers.arxiv_2107_13950.omegaPosNS_nsCurl_basis`,
  `Papers.arxiv_2107_13950.omegaPosNS_nsBracket_basis`

## Source correspondence

- `main.tex` (§4.2 Example L1375–1439, ``,
  ``): `OmegaInfty` structure, disproof on the full algebra, and `W_+`
  subalgebra repair together with deformed 3-Lie and NS-3-Lie basis formulas.

## Formalization Notes

See `README.md#formalization-notes` for details of the unguarded zero-divisor domain issue at
`m + a + 1 = 0` in `main.tex` L1389–1404.
-/

public section

noncomputable section

universe u

namespace Papers.arxiv_2107_13950

open scoped ThreeLie

/-! ### Private `Finsupp` Trilinear Extension and Scaling Helpers -/

section PrivateHelpers

private def finsuppTrilinOmega {R : Type u} {ι : Type*} [CommRing R]
    (b : ι → ι → ι → (ι →₀ R)) (x y z : ι →₀ R) : ι →₀ R :=
  x.sum fun i a ↦ y.sum fun j c ↦ z.sum fun k d ↦ (a * c * d) • b i j k

private lemma finsuppTrilinOmega_single3 {R : Type u} {ι : Type*} [CommRing R]
    (b : ι → ι → ι → (ι →₀ R)) (i j k : ι) (a c d : R) :
    finsuppTrilinOmega b (Finsupp.single i a) (Finsupp.single j c) (Finsupp.single k d) =
      (a * c * d) • b i j k := by
  rw [finsuppTrilinOmega]
  rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp),
    Finsupp.sum_single_index (by simp)]

private lemma finsuppTrilinOmega_zero_left {R : Type u} {ι : Type*} [CommRing R]
    (b : ι → ι → ι → (ι →₀ R)) (y z : ι →₀ R) : finsuppTrilinOmega b 0 y z = 0 := by
  rw [finsuppTrilinOmega, Finsupp.sum_zero_index]

private lemma finsuppTrilinOmega_zero_mid {R : Type u} {ι : Type*} [CommRing R]
    (b : ι → ι → ι → (ι →₀ R)) (x z : ι →₀ R) : finsuppTrilinOmega b x 0 z = 0 := by
  rw [finsuppTrilinOmega]
  exact Finset.sum_eq_zero fun i _ ↦ Finsupp.sum_zero_index

private lemma finsuppTrilinOmega_zero_right {R : Type u} {ι : Type*} [CommRing R]
    (b : ι → ι → ι → (ι →₀ R)) (x y : ι →₀ R) : finsuppTrilinOmega b x y 0 = 0 := by
  rw [finsuppTrilinOmega]
  exact Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ Finsupp.sum_zero_index

private lemma finsuppTrilinOmega_add_left {R : Type u} {ι : Type*} [CommRing R]
    (b : ι → ι → ι → (ι →₀ R)) (x₁ x₂ y z : ι →₀ R) :
    finsuppTrilinOmega b (x₁ + x₂) y z =
      finsuppTrilinOmega b x₁ y z + finsuppTrilinOmega b x₂ y z := by
  rw [finsuppTrilinOmega, finsuppTrilinOmega, finsuppTrilinOmega]
  refine Finsupp.sum_add_index' (fun _ ↦ by simp) (fun i a₁ a₂ ↦ ?_)
  rw [← Finsupp.sum_add]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp only
  rw [← Finsupp.sum_add]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  dsimp only
  rw [add_mul, add_mul, add_smul]

private lemma finsuppTrilinOmega_add_mid {R : Type u} {ι : Type*} [CommRing R]
    (b : ι → ι → ι → (ι →₀ R)) (x y₁ y₂ z : ι →₀ R) :
    finsuppTrilinOmega b x (y₁ + y₂) z =
      finsuppTrilinOmega b x y₁ z + finsuppTrilinOmega b x y₂ z := by
  rw [finsuppTrilinOmega, finsuppTrilinOmega, finsuppTrilinOmega, ← Finsupp.sum_add]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp only
  refine Finsupp.sum_add_index' (fun _ ↦ by simp) (fun j c₁ c₂ ↦ ?_)
  rw [← Finsupp.sum_add]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  dsimp only
  rw [mul_add, add_mul, add_smul]

private lemma finsuppTrilinOmega_add_right {R : Type u} {ι : Type*} [CommRing R]
    (b : ι → ι → ι → (ι →₀ R)) (x y z₁ z₂ : ι →₀ R) :
    finsuppTrilinOmega b x y (z₁ + z₂) =
      finsuppTrilinOmega b x y z₁ + finsuppTrilinOmega b x y z₂ := by
  rw [finsuppTrilinOmega, finsuppTrilinOmega, finsuppTrilinOmega, ← Finsupp.sum_add]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp only
  rw [← Finsupp.sum_add]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp only
  refine Finsupp.sum_add_index' (fun _ ↦ by simp) (fun k d₁ d₂ ↦ ?_)
  rw [mul_add, add_smul]

private lemma finsuppTrilinOmega_smul_left {R : Type u} {ι : Type*} [CommRing R]
    (b : ι → ι → ι → (ι →₀ R)) (r : R) (x y z : ι →₀ R) :
    finsuppTrilinOmega b (r • x) y z = r • finsuppTrilinOmega b x y z := by
  rw [finsuppTrilinOmega, finsuppTrilinOmega, Finsupp.smul_sum]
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

private lemma finsuppTrilinOmega_smul_mid {R : Type u} {ι : Type*} [CommRing R]
    (b : ι → ι → ι → (ι →₀ R)) (r : R) (x y z : ι →₀ R) :
    finsuppTrilinOmega b x (r • y) z = r • finsuppTrilinOmega b x y z := by
  rw [finsuppTrilinOmega, finsuppTrilinOmega, Finsupp.smul_sum]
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

private lemma finsuppTrilinOmega_smul_right {R : Type u} {ι : Type*} [CommRing R]
    (b : ι → ι → ι → (ι →₀ R)) (r : R) (x y z : ι →₀ R) :
    finsuppTrilinOmega b x y (r • z) = r • finsuppTrilinOmega b x y z := by
  rw [finsuppTrilinOmega, finsuppTrilinOmega, Finsupp.smul_sum]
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

private lemma sum_finset_skew_zero_omega {ι : Type*} {M : Type*} [AddCommGroup M]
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

private lemma finsuppTrilinOmega_self_left {R : Type u} {ι : Type*} [CommRing R]
    (b : ι → ι → ι → (ι →₀ R)) (hdiag : ∀ i k, b i i k = 0)
    (hskew : ∀ i j k, b i j k + b j i k = 0) (x z : ι →₀ R) :
    finsuppTrilinOmega b x x z = 0 := by
  rw [finsuppTrilinOmega]
  let F : ι → ι → (ι →₀ R) := fun i j ↦ z.sum fun k d ↦ (x i * x j * d) • b i j k
  change ∑ i ∈ x.support, ∑ j ∈ x.support, F i j = 0
  refine sum_finset_skew_zero_omega x.support F (fun i ↦ ?_) (fun i j ↦ ?_)
  · exact Finset.sum_eq_zero fun k _ ↦ by simp [hdiag i k]
  · simp only [F, ← Finsupp.sum_add]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    dsimp only
    rw [mul_comm (x j) (x i), ← smul_add, hskew i j k, smul_zero]

private lemma finsuppTrilinOmega_self_right {R : Type u} {ι : Type*} [CommRing R]
    (b : ι → ι → ι → (ι →₀ R)) (hdiag : ∀ i j, b i j j = 0)
    (hskew : ∀ i j k, b i j k + b i k j = 0) (x y : ι →₀ R) :
    finsuppTrilinOmega b x y y = 0 := by
  rw [finsuppTrilinOmega]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  let F : ι → ι → (ι →₀ R) := fun j k ↦ (x i * y j * y k) • b i j k
  change ∑ j ∈ y.support, ∑ k ∈ y.support, F j k = 0
  refine sum_finset_skew_zero_omega y.support F (fun j ↦ ?_) (fun j k ↦ ?_)
  · simp [F, hdiag i j]
  · simp only [F]
    have hcoeff : x i * y k * y j = x i * y j * y k := by ring
    rw [hcoeff, ← smul_add, hskew i j k, smul_zero]

private lemma omega_single_eq_smul {R : Type u} {ι : Type*} [CommRing R] (i : ι) (a : R) :
    Finsupp.single i a = a • Finsupp.single i (1 : R) := by
  rw [Finsupp.smul_single, smul_eq_mul, mul_one]

private lemma omega_finsupp_eq_zero_of_basis {R : Type u} {ι : Type*} {M : Type*}
    [CommRing R] [AddCommGroup M] [Module R M]
    (f : (ι →₀ R) → M) (h0 : f 0 = 0) (ha : ∀ u v, f (u + v) = f u + f v)
    (hs : ∀ r : R, ∀ i : ι, f (r • Finsupp.single i 1) = r • f (Finsupp.single i 1))
    (h1 : ∀ i, f (Finsupp.single i 1) = 0) (x : ι →₀ R) : f x = 0 := by
  induction x using Finsupp.induction_linear with
  | zero => exact h0
  | add u v hu hv => rw [ha, hu, hv, add_zero]
  | single i r => rw [omega_single_eq_smul, hs, h1, smul_zero]

private lemma finsuppTrilinOmega_fi {R : Type u} {ι : Type*} [CommRing R]
    (b : ι → ι → ι → (ι →₀ R))
    (hbasis : ∀ i₁ i₂ i₃ i₄ i₅ : ι,
      finsuppTrilinOmega b (Finsupp.single i₁ 1) (Finsupp.single i₂ 1)
          (finsuppTrilinOmega b
            (Finsupp.single i₃ 1) (Finsupp.single i₄ 1) (Finsupp.single i₅ 1)) =
        finsuppTrilinOmega b
            (finsuppTrilinOmega b
              (Finsupp.single i₁ 1) (Finsupp.single i₂ 1) (Finsupp.single i₃ 1))
            (Finsupp.single i₄ 1) (Finsupp.single i₅ 1) +
          finsuppTrilinOmega b (Finsupp.single i₃ 1)
            (finsuppTrilinOmega b
              (Finsupp.single i₁ 1) (Finsupp.single i₂ 1) (Finsupp.single i₄ 1))
            (Finsupp.single i₅ 1) +
          finsuppTrilinOmega b (Finsupp.single i₃ 1) (Finsupp.single i₄ 1)
            (finsuppTrilinOmega b
              (Finsupp.single i₁ 1) (Finsupp.single i₂ 1) (Finsupp.single i₅ 1)))
    (x₁ x₂ x₃ x₄ x₅ : ι →₀ R) :
    finsuppTrilinOmega b x₁ x₂ (finsuppTrilinOmega b x₃ x₄ x₅) =
      finsuppTrilinOmega b (finsuppTrilinOmega b x₁ x₂ x₃) x₄ x₅ +
        finsuppTrilinOmega b x₃ (finsuppTrilinOmega b x₁ x₂ x₄) x₅ +
        finsuppTrilinOmega b x₃ x₄ (finsuppTrilinOmega b x₁ x₂ x₅) := by
  let D : (ι →₀ R) → (ι →₀ R) → (ι →₀ R) → (ι →₀ R) → (ι →₀ R) → (ι →₀ R) :=
    fun y₁ y₂ y₃ y₄ y₅ ↦
      finsuppTrilinOmega b y₁ y₂ (finsuppTrilinOmega b y₃ y₄ y₅) -
        (finsuppTrilinOmega b (finsuppTrilinOmega b y₁ y₂ y₃) y₄ y₅ +
          finsuppTrilinOmega b y₃ (finsuppTrilinOmega b y₁ y₂ y₄) y₅ +
          finsuppTrilinOmega b y₃ y₄ (finsuppTrilinOmega b y₁ y₂ y₅))
  suffices hD : ∀ y₁ y₂ y₃ y₄ y₅, D y₁ y₂ y₃ y₄ y₅ = 0 from sub_eq_zero.mp (hD x₁ x₂ x₃ x₄ x₅)
  intro y₁ y₂ y₃ y₄ y₅
  refine omega_finsupp_eq_zero_of_basis (fun u ↦ D u y₂ y₃ y₄ y₅) ?_ ?_ ?_ (fun i₁ ↦ ?_) y₁
  · simp [D, finsuppTrilinOmega_zero_left, finsuppTrilinOmega_zero_mid,
      finsuppTrilinOmega_zero_right]
  · intro u v
    simp only [D, finsuppTrilinOmega_add_left, finsuppTrilinOmega_add_mid,
      finsuppTrilinOmega_add_right]
    abel
  · intro r i
    simp only [D, finsuppTrilinOmega_smul_left, finsuppTrilinOmega_smul_mid,
      finsuppTrilinOmega_smul_right, smul_add, smul_sub]
  · refine omega_finsupp_eq_zero_of_basis (fun u ↦ D (Finsupp.single i₁ 1) u y₃ y₄ y₅)
      ?_ ?_ ?_ (fun i₂ ↦ ?_) y₂
    · simp [D, finsuppTrilinOmega_zero_left, finsuppTrilinOmega_zero_mid,
        finsuppTrilinOmega_zero_right]
    · intro u v
      simp only [D, finsuppTrilinOmega_add_mid, finsuppTrilinOmega_add_left,
        finsuppTrilinOmega_add_right]
      abel
    · intro r i
      simp only [D, finsuppTrilinOmega_smul_mid, finsuppTrilinOmega_smul_left,
        finsuppTrilinOmega_smul_right, smul_add, smul_sub]
    · refine omega_finsupp_eq_zero_of_basis
        (fun u ↦ D (Finsupp.single i₁ 1) (Finsupp.single i₂ 1) u y₄ y₅) ?_ ?_ ?_
        (fun i₃ ↦ ?_) y₃
      · simp [D, finsuppTrilinOmega_zero_left, finsuppTrilinOmega_zero_right]
      · intro u v
        simp only [D, finsuppTrilinOmega_add_left, finsuppTrilinOmega_add_right]
        abel
      · intro r i
        simp only [D, finsuppTrilinOmega_smul_left, finsuppTrilinOmega_smul_right,
          smul_add, smul_sub]
      · refine omega_finsupp_eq_zero_of_basis
          (fun u ↦ D (Finsupp.single i₁ 1) (Finsupp.single i₂ 1) (Finsupp.single i₃ 1) u y₅)
          ?_ ?_ ?_ (fun i₄ ↦ ?_) y₄
        · simp [D, finsuppTrilinOmega_zero_mid, finsuppTrilinOmega_zero_right]
        · intro u v
          simp only [D, finsuppTrilinOmega_add_mid, finsuppTrilinOmega_add_right]
          abel
        · intro r i
          simp only [D, finsuppTrilinOmega_smul_mid, finsuppTrilinOmega_smul_right,
            smul_add, smul_sub]
        · refine omega_finsupp_eq_zero_of_basis
            (fun u ↦ D (Finsupp.single i₁ 1) (Finsupp.single i₂ 1) (Finsupp.single i₃ 1)
              (Finsupp.single i₄ 1) u) ?_ ?_ ?_ (fun i₅ ↦ ?_) y₅
          · simp [D, finsuppTrilinOmega_zero_right]
          · intro u v
            simp only [D, finsuppTrilinOmega_add_right]
            abel
          · intro r i
            simp only [D, finsuppTrilinOmega_smul_right, smul_add, smul_sub]
          · exact sub_eq_zero.mpr (hbasis i₁ i₂ i₃ i₄ i₅)

private def scaleFinsuppOmega {K : Type u} {ι : Type*} [Field K] (w : ι → K) :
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

private lemma scaleFinsuppOmega_apply {K : Type u} {ι : Type*} [Field K] (w : ι → K)
    (f : ι →₀ K) (j : ι) :
    scaleFinsuppOmega w f j = w j * f j := by
  change (f.sum fun i c ↦ Finsupp.single i (w i * c)) j = w j * f j
  rw [Finsupp.sum_apply, Finsupp.sum, Finset.sum_eq_single j]
  · simp
  · intro i _ hij; simp [hij]
  · intro hj; simp [Finsupp.notMem_support_iff.mp hj]

private lemma scaleFinsuppOmega_single {K : Type u} {ι : Type*} [Field K] (w : ι → K)
    (i : ι) (c : K) :
    scaleFinsuppOmega w (Finsupp.single i c) = Finsupp.single i (w i * c) := by
  ext j
  rw [scaleFinsuppOmega_apply]
  by_cases h : i = j
  · subst h; simp
  · simp [h]

end PrivateHelpers

/-! ### Chakrabortty–Kumar–Jain `ω_∞` 3-Lie Algebra (`main.tex` L1375–1388) -/

/-- Structure-constant determinant `det (1, 1, 1; m, n, p; a, b, c)` appearing in the `ω_∞`
3-Lie bracket (`main.tex` L1379–1385). -/
@[expose] def omegaDet (a m b n c p : ℤ) : ℤ :=
  (n * c - p * b) - (m * c - p * a) + (m * b - n * a)

/-- Agreement of `omegaDet` with the `3 × 3` matrix determinant in `main.tex` L1380–1384. -/
theorem omegaDet_eq_matrix_det (a m b n c p : ℤ) :
    Matrix.det (Matrix.of ![![(1 : ℤ), 1, 1], ![m, n, p], ![a, b, c]]) = omegaDet a m b n c p := by
  simp [Matrix.det_fin_three, omegaDet]
  ring

private lemma omegaDet_fi (q₁ q₂ q₃ q₄ q₅ : ℤ × ℤ) :
    omegaDet q₃.1 q₃.2 q₄.1 q₄.2 q₅.1 q₅.2 *
        omegaDet q₁.1 q₁.2 q₂.1 q₂.2 (q₃.1 + q₄.1 + q₅.1 + 1) (q₃.2 + q₄.2 + q₅.2) =
      omegaDet q₁.1 q₁.2 q₂.1 q₂.2 q₃.1 q₃.2 *
          omegaDet (q₁.1 + q₂.1 + q₃.1 + 1) (q₁.2 + q₂.2 + q₃.2) q₄.1 q₄.2 q₅.1 q₅.2 +
        omegaDet q₁.1 q₁.2 q₂.1 q₂.2 q₄.1 q₄.2 *
          omegaDet q₃.1 q₃.2 (q₁.1 + q₂.1 + q₄.1 + 1) (q₁.2 + q₂.2 + q₄.2) q₅.1 q₅.2 +
        omegaDet q₁.1 q₁.2 q₂.1 q₂.2 q₅.1 q₅.2 *
          omegaDet q₃.1 q₃.2 q₄.1 q₄.2 (q₁.1 + q₂.1 + q₅.1 + 1) (q₁.2 + q₂.2 + q₅.2) := by
  simp only [omegaDet]
  ring

private def omegaBasisBracket (R : Type u) [CommRing R] (u v w : ℤ × ℤ) : (ℤ × ℤ) →₀ R :=
  Finsupp.single (u.1 + v.1 + w.1 + 1, u.2 + v.2 + w.2)
    (omegaDet u.1 u.2 v.1 v.2 w.1 w.2 : R)

private lemma omegaBasisBracket_self_left (R : Type u) [CommRing R] (u w : ℤ × ℤ) :
    omegaBasisBracket R u u w = 0 := by
  simp [omegaBasisBracket, omegaDet]

private lemma omegaBasisBracket_skew_left (R : Type u) [CommRing R] (u v w : ℤ × ℤ) :
    omegaBasisBracket R u v w + omegaBasisBracket R v u w = 0 := by
  simp only [omegaBasisBracket]
  have hidx : (v.1 + u.1 + w.1 + 1, v.2 + u.2 + w.2) =
      (u.1 + v.1 + w.1 + 1, u.2 + v.2 + w.2) := by
    ext <;> ring
  have hdet :
      omegaDet u.1 u.2 v.1 v.2 w.1 w.2 + omegaDet v.1 v.2 u.1 u.2 w.1 w.2 = 0 := by
    simp only [omegaDet]; ring
  rw [hidx, ← Finsupp.single_add, ← Int.cast_add, hdet, Int.cast_zero, Finsupp.single_zero]

private lemma omegaBasisBracket_self_right (R : Type u) [CommRing R] (u v : ℤ × ℤ) :
    omegaBasisBracket R u v v = 0 := by
  simp [omegaBasisBracket, omegaDet]

private lemma omegaBasisBracket_skew_right (R : Type u) [CommRing R] (u v w : ℤ × ℤ) :
    omegaBasisBracket R u v w + omegaBasisBracket R u w v = 0 := by
  simp only [omegaBasisBracket]
  have hidx : (u.1 + w.1 + v.1 + 1, u.2 + w.2 + v.2) =
      (u.1 + v.1 + w.1 + 1, u.2 + v.2 + w.2) := by
    ext <;> ring
  have hdet :
      omegaDet u.1 u.2 v.1 v.2 w.1 w.2 + omegaDet u.1 u.2 w.1 w.2 v.1 v.2 = 0 := by
    simp only [omegaDet]; ring
  rw [hidx, ← Finsupp.single_add, ← Int.cast_add, hdet, Int.cast_zero, Finsupp.single_zero]

private lemma omegaBasisBracket_fi (R : Type u) [CommRing R] (q₁ q₂ q₃ q₄ q₅ : ℤ × ℤ) :
    finsuppTrilinOmega (omegaBasisBracket R) (Finsupp.single q₁ 1) (Finsupp.single q₂ 1)
        (finsuppTrilinOmega (omegaBasisBracket R)
          (Finsupp.single q₃ 1) (Finsupp.single q₄ 1) (Finsupp.single q₅ 1)) =
      finsuppTrilinOmega (omegaBasisBracket R)
          (finsuppTrilinOmega (omegaBasisBracket R)
            (Finsupp.single q₁ 1) (Finsupp.single q₂ 1) (Finsupp.single q₃ 1))
          (Finsupp.single q₄ 1) (Finsupp.single q₅ 1) +
        finsuppTrilinOmega (omegaBasisBracket R) (Finsupp.single q₃ 1)
          (finsuppTrilinOmega (omegaBasisBracket R)
            (Finsupp.single q₁ 1) (Finsupp.single q₂ 1) (Finsupp.single q₄ 1))
          (Finsupp.single q₅ 1) +
        finsuppTrilinOmega (omegaBasisBracket R) (Finsupp.single q₃ 1) (Finsupp.single q₄ 1)
          (finsuppTrilinOmega (omegaBasisBracket R)
            (Finsupp.single q₁ 1) (Finsupp.single q₂ 1) (Finsupp.single q₅ 1)) := by
  simp only [finsuppTrilinOmega_single3, one_mul, one_smul, omegaBasisBracket, Finsupp.smul_single,
    smul_eq_mul, mul_one]
  have h1 : (q₁.1 + q₂.1 + (q₃.1 + q₄.1 + q₅.1 + 1) + 1, q₁.2 + q₂.2 + (q₃.2 + q₄.2 + q₅.2)) =
      (q₁.1 + q₂.1 + q₃.1 + q₄.1 + q₅.1 + 2, q₁.2 + q₂.2 + q₃.2 + q₄.2 + q₅.2) := by
    ext <;> ring
  have h2 : (q₁.1 + q₂.1 + q₃.1 + 1 + q₄.1 + q₅.1 + 1, q₁.2 + q₂.2 + q₃.2 + q₄.2 + q₅.2) =
      (q₁.1 + q₂.1 + q₃.1 + q₄.1 + q₅.1 + 2, q₁.2 + q₂.2 + q₃.2 + q₄.2 + q₅.2) := by
    ext <;> ring
  have h3 : (q₃.1 + (q₁.1 + q₂.1 + q₄.1 + 1) + q₅.1 + 1, q₃.2 + (q₁.2 + q₂.2 + q₄.2) + q₅.2) =
      (q₁.1 + q₂.1 + q₃.1 + q₄.1 + q₅.1 + 2, q₁.2 + q₂.2 + q₃.2 + q₄.2 + q₅.2) := by
    ext <;> ring
  have h4 : (q₃.1 + q₄.1 + (q₁.1 + q₂.1 + q₅.1 + 1) + 1, q₃.2 + q₄.2 + (q₁.2 + q₂.2 + q₅.2)) =
      (q₁.1 + q₂.1 + q₃.1 + q₄.1 + q₅.1 + 2, q₁.2 + q₂.2 + q₃.2 + q₄.2 + q₅.2) := by
    ext <;> ring
  rw [h1, h2, h3, h4]
  simp only [← Finsupp.single_add]
  congr 1
  have hfi := omegaDet_fi q₁ q₂ q₃ q₄ q₅
  have hcast := congrArg (Int.cast (R := R)) hfi
  push_cast at hcast
  exact hcast

/-- Canonical wrapper equipping `(ℤ × ℤ) →₀ R` with the infinite-dimensional `ω_∞` 3-Lie
algebra structure (`main.tex` L1375–1388), where `q = (a, m)` indexes generator `ω^a_m`. -/
structure OmegaInfty (R : Type u) [CommRing R] where
  /-- Coordinate representation in `(ℤ × ℤ) →₀ R`. -/
  val : (ℤ × ℤ) →₀ R

namespace OmegaInfty

section AlgebraStructure

variable {R : Type u} [CommRing R]

/-- Extensionality for `OmegaInfty`. -/
@[ext] theorem ext {x y : OmegaInfty R} (h : x.val = y.val) : x = y := by
  cases x; cases y; congr

theorem val_injective : Function.Injective (val : OmegaInfty R → ((ℤ × ℤ) →₀ R)) :=
  fun _ _ h ↦ ext h

instance instZero : Zero (OmegaInfty R) := ⟨⟨0⟩⟩
instance instAdd : Add (OmegaInfty R) := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩
instance instNeg : Neg (OmegaInfty R) := ⟨fun x ↦ ⟨-x.val⟩⟩
instance instSub : Sub (OmegaInfty R) := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩
instance instSMulNat : SMul ℕ (OmegaInfty R) := ⟨fun n x ↦ ⟨n • x.val⟩⟩
instance instSMulInt : SMul ℤ (OmegaInfty R) := ⟨fun k x ↦ ⟨k • x.val⟩⟩
instance instSMul : SMul R (OmegaInfty R) := ⟨fun r x ↦ ⟨r • x.val⟩⟩
instance instInhabited : Inhabited (OmegaInfty R) := ⟨0⟩

@[simp] theorem zero_val : (0 : OmegaInfty R).val = 0 := by rfl
@[simp] theorem add_val (x y : OmegaInfty R) : (x + y).val = x.val + y.val := by rfl
@[simp] theorem neg_val (x : OmegaInfty R) : (-x).val = -x.val := by rfl
@[simp] theorem sub_val (x y : OmegaInfty R) : (x - y).val = x.val - y.val := by rfl
@[simp] theorem smul_val (r : R) (x : OmegaInfty R) : (r • x).val = r • x.val := by rfl

/-- Additive commutative group structure on `OmegaInfty R`. -/
instance instAddCommGroup : AddCommGroup (OmegaInfty R) :=
  val_injective.addCommGroup val rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- `R`-module structure on `OmegaInfty R`. -/
instance instModule : Module R (OmegaInfty R) :=
  val_injective.module R
    { toFun := val, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } (fun _ _ ↦ rfl)

/-- Canonical `R`-linear equivalence between `OmegaInfty R` and `(ℤ × ℤ) →₀ R`. -/
def toFinsupp : OmegaInfty R ≃ₗ[R] ((ℤ × ℤ) →₀ R) where
  toFun := val
  invFun := mk
  left_inv _ := by rfl
  right_inv _ := by rfl
  map_add' _ _ := by rfl
  map_smul' _ _ := by rfl

@[simp, grind =] theorem toFinsupp_apply (x : OmegaInfty R) : toFinsupp x = x.val := by rfl

@[simp, grind =] theorem toFinsupp_symm_val (f : (ℤ × ℤ) →₀ R) :
    (toFinsupp.symm f : OmegaInfty R).val = f := by rfl

variable (R) in
/-- Generator `ω^a_m` (`Finsupp.single (a, m) 1`) in `OmegaInfty R`. -/
def basisVec (a m : ℤ) : OmegaInfty R :=
  ⟨Finsupp.single (a, m) 1⟩

@[simp, grind =] theorem basisVec_val (a m : ℤ) :
    (basisVec R a m).val = Finsupp.single (a, m) 1 := by rfl

/-- Ternary bracket operation `[x, y, z]` on `OmegaInfty R`. -/
def omegaBracket (x y z : OmegaInfty R) : OmegaInfty R :=
  ⟨finsuppTrilinOmega (omegaBasisBracket R) x.val y.val z.val⟩

private theorem omegaBracket_val (x y z : OmegaInfty R) :
    (omegaBracket x y z).val = finsuppTrilinOmega (omegaBasisBracket R) x.val y.val z.val :=
  rfl

/-- `ThreeLie.Ring` instance on `OmegaInfty R` (`main.tex` L1378–1387). -/
instance instThreeLieRing : ThreeLie.Ring (OmegaInfty R) where
  toAddCommGroup := instAddCommGroup
  bracket x y z := omegaBracket x y z
  add_bracket x₁ x₂ y z := ext <| by
    rw [omegaBracket_val, add_val, finsuppTrilinOmega_add_left]; rfl
  bracket_add_mid x y₁ y₂ z := ext <| by
    rw [omegaBracket_val, add_val, finsuppTrilinOmega_add_mid]; rfl
  bracket_add_right x y z₁ z₂ := ext <| by
    rw [omegaBracket_val, add_val, finsuppTrilinOmega_add_right]; rfl
  bracket_self_left x z := ext <| by
    rw [omegaBracket_val,
      finsuppTrilinOmega_self_left (omegaBasisBracket R) (omegaBasisBracket_self_left R)
        (omegaBasisBracket_skew_left R)]
    rfl
  bracket_self_right x y := ext <| by
    rw [omegaBracket_val,
      finsuppTrilinOmega_self_right (omegaBasisBracket R) (omegaBasisBracket_self_right R)
        (omegaBasisBracket_skew_right R)]
    rfl
  fundamental_identity x₁ x₂ x₃ x₄ x₅ := ext <| by
    change (omegaBracket x₁ x₂ (omegaBracket x₃ x₄ x₅)).val =
      (omegaBracket (omegaBracket x₁ x₂ x₃) x₄ x₅ +
        omegaBracket x₃ (omegaBracket x₁ x₂ x₄) x₅ +
        omegaBracket x₃ x₄ (omegaBracket x₁ x₂ x₅)).val
    simp only [add_val, omegaBracket_val]
    exact finsuppTrilinOmega_fi (omegaBasisBracket R) (omegaBasisBracket_fi R)
      x₁.val x₂.val x₃.val x₄.val x₅.val

/-- `ThreeLie.Algebra R` instance on `OmegaInfty R`. -/
instance instThreeLieAlgebra : ThreeLie.Algebra R (OmegaInfty R) where
  toModule := instModule
  smul_bracket r x y z := ext <| by
    change (omegaBracket (r • x) y z).val = (r • omegaBracket x y z).val
    rw [omegaBracket_val, smul_val, finsuppTrilinOmega_smul_left]
    rfl

private theorem bracket_val_eq (x y z : OmegaInfty R) :
    ⦃x, y, z⦄.val = finsuppTrilinOmega (omegaBasisBracket R) x.val y.val z.val :=
  rfl

/-- Explicit basis bracket formula
`[ω^a_m, ω^b_n, ω^c_p] = omegaDet a m b n c p • ω^{a + b + c + 1}_{m + n + p}`
(`main.tex` L1379–1385). -/
@[simp, grind =] theorem bracket_basisVec (a m b n c p : ℤ) :
    ⦃basisVec R a m, basisVec R b n, basisVec R c p⦄ =
      (omegaDet a m b n c p : R) • basisVec R (a + b + c + 1) (m + n + p) := by
  apply ext
  ext q
  rw [bracket_val_eq, basisVec_val, basisVec_val, basisVec_val, finsuppTrilinOmega_single3]
  simp only [one_smul, omegaBasisBracket, smul_val, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
    Finsupp.single_apply, mul_one]
  by_cases h : (a + b + c + 1, m + n + p) = q
  · subst h; simp
  · simp [h]

/-- Witness that `OmegaInfty R` has a nonvanishing bracket over every nontrivial ring `R`. -/
theorem exists_bracket_ne_zero [Nontrivial R] :
    ∃ x y z : OmegaInfty R, ⦃x, y, z⦄ ≠ 0 := by
  refine ⟨basisVec R 0 0, basisVec R 0 1, basisVec R 1 0, fun h ↦ one_ne_zero (α := R) ?_⟩
  have h0 := congrArg (fun u : OmegaInfty R ↦ u.val (2, 1)) h
  rw [bracket_basisVec] at h0
  have hdet : omegaDet 0 0 0 1 1 0 = 1 := by simp [omegaDet]
  simp [hdet, zero_val] at h0

end AlgebraStructure

end OmegaInfty

/-! ### Disproof on the Full `ω_∞` Algebra (`main.tex` L1389–1404) -/

section OmegaErrata

/-- Erratum 2 disproof (`main.tex` L1389–1404): over any field `K` of characteristic `≠ 2`, no
linear map `R : OmegaInfty K →ₗ[K] OmegaInfty K` satisfying
`R(ω^a_m) = (m + a + 1)⁻¹ ω^a_m` whenever `m + a + 1 ≠ 0` (regardless of the values assigned where
`m + a + 1 = 0`) is a Reynolds operator on all of `OmegaInfty K`. Specifically,
`(ω⁰₋₃, ω¹₋₁, ω⁰₁)` (with weights `-2, 1, 2`) satisfies
`[ω⁰₋₃, ω¹₋₁, ω⁰₁] = -4 ω²₋₃`, giving LHS `+1 • ω²₋₃ ≠ 0` and RHS `R(0) = 0`. -/
theorem omegaInfty_no_reynoldsOp_extending {K : Type u} [Field K] [NeZero (2 : K)]
    (R : OmegaInfty K →ₗ[K] OmegaInfty K)
    (hR : ∀ a m : ℤ, m + a + 1 ≠ 0 →
      R (OmegaInfty.basisVec K a m) =
        ((m + a + 1 : ℤ) : K)⁻¹ • OmegaInfty.basisVec K a m) :
    ¬ IsReynoldsOp K (OmegaInfty K) R := by
  intro hRey
  have h := hRey.map_bracket (OmegaInfty.basisVec K 0 (-3)) (OmegaInfty.basisVec K 1 (-1))
    (OmegaInfty.basisVec K 0 1)
  have hu : R (OmegaInfty.basisVec K 0 (-3)) =
      (-2 : K)⁻¹ • OmegaInfty.basisVec K 0 (-3) := by
    simpa using hR 0 (-3) (by decide)
  have hv : R (OmegaInfty.basisVec K 1 (-1)) = (1 : K)⁻¹ • OmegaInfty.basisVec K 1 (-1) := by
    simpa using hR 1 (-1) (by decide)
  have hw : R (OmegaInfty.basisVec K 0 1) = (2 : K)⁻¹ • OmegaInfty.basisVec K 0 1 := by
    simpa using hR 0 1 (by decide)
  have hdet : omegaDet 0 (-3) 1 (-1) 0 1 = -4 := by simp [omegaDet]
  rw [hu, hv, hw] at h
  simp only [ThreeLie.Algebra.smul_bracket_apply, ThreeLie.Algebra.bracket_smul_mid,
    ThreeLie.Algebra.bracket_smul_right, OmegaInfty.bracket_basisVec, hdet, smul_smul] at h
  rw [show (0 + 1 + 0 + 1 : ℤ) = 2 by decide, show ((-3 : ℤ) + (-1) + 1 : ℤ) = -3 by decide,
    show (Int.cast (-4) : K) = -4 by norm_num] at h
  simp only [← add_smul, ← sub_smul] at h
  have h2ne : (2 : K) ≠ 0 := NeZero.ne 2
  have hzero :
      (1 : K)⁻¹ * ((-2 : K)⁻¹ * (-4)) + (2 : K)⁻¹ * ((1 : K)⁻¹ * (-4)) +
          (2 : K)⁻¹ * ((-2 : K)⁻¹ * (-4)) -
        (2 : K)⁻¹ * ((1 : K)⁻¹ * ((-2 : K)⁻¹ * (-4))) = 0 := by
    field_simp [h2ne]
    ring
  rw [hzero, zero_smul, map_zero] at h
  have hc := congrArg (fun u : OmegaInfty K ↦ u.val (2, -3)) h
  simp only [OmegaInfty.smul_val, OmegaInfty.basisVec_val, Finsupp.coe_smul, Pi.smul_apply,
    Finsupp.single_apply, ↓reduceIte, smul_eq_mul, mul_one, OmegaInfty.zero_val, Finsupp.coe_zero,
    Pi.zero_apply] at hc
  have hneq : (2 : K)⁻¹ * ((1 : K)⁻¹ * ((-2 : K)⁻¹ * (-4))) ≠ 0 := by
    have h4 : (4 : K) ≠ 0 := by
      rw [show (4 : K) = 2 * 2 by norm_num]
      exact mul_ne_zero h2ne h2ne
    intro hz
    have hmul : (2 : K) * (-2 : K) * ((2 : K)⁻¹ * ((1 : K)⁻¹ * ((-2 : K)⁻¹ * (-4)))) = 0 := by
      rw [hz, mul_zero]
    have hsimp : (2 : K) * (-2 : K) * ((2 : K)⁻¹ * ((1 : K)⁻¹ * ((-2 : K)⁻¹ * (-4)))) = -4 := by
      have hm2ne : (-2 : K) ≠ 0 := neg_ne_zero.mpr h2ne
      field_simp [h2ne, hm2ne]
    rw [hsimp] at hmul
    exact h4 (neg_eq_zero.mp hmul)
  exact hneq hc

end OmegaErrata

/-! ### Repair for Example 2: Positive-Weight Subalgebra `W_+ = span {ω^a_m | m + a + 1 ≥ 1}` -/

section OmegaRepair

/-- Positive-weight 3-Lie subalgebra `W_+ = span {ω^a_m | m + a + 1 ≥ 1}` of `OmegaInfty R`,
closed under `[·, ·, ·]` because `(m + a + 1) + (n + b + 1) + (p + c + 1) - 1 ≥ 2 ≥ 1`. -/
def omegaPosSubalgebra (R : Type u) [CommRing R] : ThreeLie.Subalgebra R (OmegaInfty R) where
  carrier := {x : OmegaInfty R | ∀ q : ℤ × ℤ, q.2 + q.1 + 1 ≤ 0 → x.val q = 0}
  zero_mem' q _ := by simp [OmegaInfty.zero_val]
  add_mem' {x y} hx hy q hq := by
    simp only [Set.mem_ofPred_eq, OmegaInfty.add_val, Finsupp.coe_add, Pi.add_apply] at hx hy ⊢
    rw [hx q hq, hy q hq, add_zero]
  smul_mem' r {x} hx q hq := by
    simp only [Set.mem_ofPred_eq, OmegaInfty.smul_val, Finsupp.coe_smul, Pi.smul_apply,
      smul_eq_mul] at hx ⊢
    rw [hx q hq, mul_zero]
  bracket_mem' {x y z} hx hy hz q hq := by
    rw [OmegaInfty.bracket_val_eq, finsuppTrilinOmega]
    simp only [Finsupp.sum_apply]
    refine Finset.sum_eq_zero fun u hu ↦ Finset.sum_eq_zero fun v hv ↦
      Finset.sum_eq_zero fun w hw ↦ ?_
    have hu1 : 1 ≤ u.2 + u.1 + 1 := by
      by_contra hle
      exact Finsupp.mem_support_iff.mp hu (hx u (Int.not_lt.mp hle))
    have hv1 : 1 ≤ v.2 + v.1 + 1 := by
      by_contra hle
      exact Finsupp.mem_support_iff.mp hv (hy v (Int.not_lt.mp hle))
    have hw1 : 1 ≤ w.2 + w.1 + 1 := by
      by_contra hle
      exact Finsupp.mem_support_iff.mp hw (hz w (Int.not_lt.mp hle))
    have hne : (u.1 + v.1 + w.1 + 1, u.2 + v.2 + w.2) ≠ q := by
      intro heq
      have h1 : u.1 + v.1 + w.1 + 1 = q.1 := congrArg Prod.fst heq
      have h2 : u.2 + v.2 + w.2 = q.2 := congrArg Prod.snd heq
      omega
    simp [omegaBasisBracket, hne]

@[simp, grind =] theorem mem_omegaPosSubalgebra_iff {R : Type u} [CommRing R]
    {x : OmegaInfty R} :
    x ∈ omegaPosSubalgebra R ↔ ∀ q : ℤ × ℤ, q.2 + q.1 + 1 ≤ 0 → x.val q = 0 := Iff.rfl

/-- Positive-weight generator `ω^a_m` (`m + a + 1 ≥ 1`) in `omegaPosSubalgebra R`. -/
def omegaPosBasis (R : Type u) [CommRing R] (a m : ℤ) (hm : 1 ≤ m + a + 1) :
    ↥(omegaPosSubalgebra R) :=
  ⟨OmegaInfty.basisVec R a m, fun q hq ↦ by
    have hne : (a, m) ≠ q := by
      intro heq
      have h1 : a = q.1 := congrArg Prod.fst heq
      have h2 : m = q.2 := congrArg Prod.snd heq
      omega
    simp [OmegaInfty.basisVec_val, hne]⟩

@[simp] theorem omegaPosBasis_coe {R : Type u} [CommRing R] (a m : ℤ) (hm : 1 ≤ m + a + 1) :
    ((omegaPosBasis R a m hm : ↥(omegaPosSubalgebra R)) : OmegaInfty R) =
      OmegaInfty.basisVec R a m := by rfl

private lemma omegaSubalgebra_coe_sum {R : Type u} {ι : Type*} [CommRing R]
    (s : Finset ι) (f : ι → ↥(omegaPosSubalgebra R)) :
    ((∑ i ∈ s, f i : ↥(omegaPosSubalgebra R)) : OmegaInfty R) =
      ∑ i ∈ s, (f i : OmegaInfty R) := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert a s ha ih => simp only [Finset.sum_insert ha, AddMemClass.coe_add, ih]

private lemma omegaPos_eq_sum_support {R : Type u} [CommRing R] (x : ↥(omegaPosSubalgebra R)) :
    x = ∑ q ∈ x.1.val.support.attach,
      (x.1.val q.1) • omegaPosBasis R q.1.1 q.1.2 (by
        by_contra hle
        exact Finsupp.mem_support_iff.mp q.2 (x.2 q.1 (Int.not_lt.mp hle))) := by
  apply Subtype.ext
  apply OmegaInfty.ext
  ext r
  change x.1.val r =
    (∑ q ∈ x.1.val.support.attach,
      (x.1.val q.1 • omegaPosBasis R q.1.1 q.1.2 (by
        by_contra hle
        exact Finsupp.mem_support_iff.mp q.2 (x.2 q.1 (Int.not_lt.mp hle))))).1.val r
  have hcoe :
      (∑ q ∈ x.1.val.support.attach, x.1.val q.1 • omegaPosBasis R q.1.1 q.1.2
          (by by_contra hle
              exact Finsupp.mem_support_iff.mp q.2 (x.2 q.1 (Int.not_lt.mp hle)))).1 =
        ∑ q ∈ x.1.val.support.attach,
          x.1.val q.1 • OmegaInfty.basisVec R q.1.1 q.1.2 := by
    rw [omegaSubalgebra_coe_sum]
    simp only [SetLike.val_smul, omegaPosBasis_coe]
  rw [hcoe]
  have hcoeff :
      (∑ q ∈ x.1.val.support.attach, x.1.val q.1 • OmegaInfty.basisVec R q.1.1 q.1.2).val r =
        ∑ q ∈ x.1.val.support.attach,
          x.1.val q.1 * (OmegaInfty.basisVec R q.1.1 q.1.2).val r := by
    induction x.1.val.support.attach using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha, OmegaInfty.add_val, OmegaInfty.smul_val,
        Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [ih]
  rw [hcoeff]
  simp only [OmegaInfty.basisVec_val, Finsupp.single_apply, mul_ite, mul_one, mul_zero]
  by_cases hr : r ∈ x.1.val.support
  · rw [Finset.sum_eq_single ⟨r, hr⟩]
    · simp
    · intro b _ hne
      have hb : (b.1.1, b.1.2) ≠ r := fun h ↦ hne (Subtype.ext (by ext <;> simp [← h]))
      simp [hb]
    · intro hmem
      exact absurd (Finset.mem_attach _ _) hmem
  · have hsum0 :
        ∑ q ∈ x.1.val.support.attach,
          (if (q.1.1, q.1.2) = r then x.1.val q.1 else 0) = 0 :=
      Finset.sum_eq_zero fun q _ ↦ by
        have hne : (q.1.1, q.1.2) ≠ r := fun h ↦ hr (h ▸ q.2)
        simp [hne]
    rw [hsum0, Finsupp.notMem_support_iff.mp hr]

private def omegaPosWeight (K : Type u) [Field K] (q : ℤ × ℤ) : K :=
  if 1 ≤ q.2 + q.1 + 1 then ((q.2 + q.1 + 1 : ℤ) : K)⁻¹ else 0

/-- Reynolds operator `R(ω^a_m) = (m + a + 1)⁻¹ ω^a_m` on `omegaPosSubalgebra K` over any field
`K` (`main.tex` L1389–1404, repaired positive-weight domain `m + a + 1 ≥ 1`). -/
def omegaPosReynoldsOp (K : Type u) [Field K] :
    ↥(omegaPosSubalgebra K) →ₗ[K] ↥(omegaPosSubalgebra K) where
  toFun x :=
    ⟨⟨scaleFinsuppOmega (omegaPosWeight K) x.1.val⟩, fun q hq ↦ by
      change scaleFinsuppOmega (omegaPosWeight K) x.1.val q = 0
      rw [scaleFinsuppOmega_apply, x.2 q hq, mul_zero]⟩
  map_add' x y := Subtype.ext <| OmegaInfty.ext <| by
    change scaleFinsuppOmega (omegaPosWeight K) (x.1.val + y.1.val) =
      scaleFinsuppOmega (omegaPosWeight K) x.1.val +
        scaleFinsuppOmega (omegaPosWeight K) y.1.val
    exact map_add _ _ _
  map_smul' r x := Subtype.ext <| OmegaInfty.ext <| by
    change scaleFinsuppOmega (omegaPosWeight K) (r • x.1.val) =
      r • scaleFinsuppOmega (omegaPosWeight K) x.1.val
    exact map_smul _ _ _

@[simp, grind =] theorem omegaPosReynoldsOp_basis {K : Type u} [Field K] (a m : ℤ)
    (hm : 1 ≤ m + a + 1) :
    omegaPosReynoldsOp K (omegaPosBasis K a m hm) =
      ((m + a + 1 : ℤ) : K)⁻¹ • omegaPosBasis K a m hm := by
  apply Subtype.ext
  apply OmegaInfty.ext
  ext q
  change scaleFinsuppOmega (omegaPosWeight K) (Finsupp.single (a, m) (1 : K)) q =
    ((m + a + 1 : ℤ) : K)⁻¹ * (Finsupp.single (a, m) (1 : K)) q
  rw [scaleFinsuppOmega_single, omegaPosWeight, ite_eq_left_iff.mpr fun h ↦ absurd hm h, mul_one]
  by_cases haq : (a, m) = q
  · subst haq; simp
  · simp [haq]

private lemma omega_bracket_sum_left {L : Type*} {ι : Type*} [ThreeLie.Ring L]
    (s : Finset ι) (f : ι → L) (y z : L) :
    ⦃∑ i ∈ s, f i, y, z⦄ = ∑ i ∈ s, ⦃f i, y, z⦄ :=
  map_sum (AddMonoidHom.mk' (fun x ↦ ⦃x, y, z⦄) fun a b ↦ ThreeLie.Ring.add_bracket a b y z) f s

private lemma omega_bracket_sum_mid {L : Type*} {ι : Type*} [ThreeLie.Ring L]
    (x : L) (s : Finset ι) (f : ι → L) (z : L) :
    ⦃x, ∑ i ∈ s, f i, z⦄ = ∑ i ∈ s, ⦃x, f i, z⦄ :=
  map_sum (AddMonoidHom.mk' (fun y ↦ ⦃x, y, z⦄) fun a b ↦ ThreeLie.Ring.bracket_add_mid x a b z)
    f s

private lemma omega_bracket_sum_right {L : Type*} {ι : Type*} [ThreeLie.Ring L]
    (x y : L) (s : Finset ι) (f : ι → L) :
    ⦃x, y, ∑ i ∈ s, f i⦄ = ∑ i ∈ s, ⦃x, y, f i⦄ :=
  map_sum (AddMonoidHom.mk' (fun z ↦ ⦃x, y, z⦄) fun a b ↦ ThreeLie.Ring.bracket_add_right x y a b)
    f s

/-- Repaired Theorem for Example 2 (`main.tex` L1389–1404, ``–``):
over any characteristic-zero field `K`, `omegaPosReynoldsOp K` is a Reynolds operator on
`omegaPosSubalgebra K`. -/
theorem isReynoldsOp_omegaPosReynoldsOp (K : Type u) [Field K] [CharZero K] :
    IsReynoldsOp K ↥(omegaPosSubalgebra K) (omegaPosReynoldsOp K) := by
  rw [isReynoldsOp_iff]
  intro x y z
  rw [omegaPos_eq_sum_support x, omegaPos_eq_sum_support y, omegaPos_eq_sum_support z]
  simp only [map_add, map_sub, map_sum, map_smul]
  simp only [omega_bracket_sum_left]
  simp only [omega_bracket_sum_mid]
  simp only [omega_bracket_sum_right]
  simp only [ThreeLie.Algebra.smul_bracket_apply, ThreeLie.Algebra.bracket_smul_mid,
    ThreeLie.Algebra.bracket_smul_right, map_sum, map_smul,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦
    Finset.sum_congr rfl fun w _ ↦ ?_
  have hu1 : 1 ≤ u.1.2 + u.1.1 + 1 := by
    by_contra hle
    exact Finsupp.mem_support_iff.mp u.2 (x.2 u.1 (Int.not_lt.mp hle))
  have hv1 : 1 ≤ v.1.2 + v.1.1 + 1 := by
    by_contra hle
    exact Finsupp.mem_support_iff.mp v.2 (y.2 v.1 (Int.not_lt.mp hle))
  have hw1 : 1 ≤ w.1.2 + w.1.1 + 1 := by
    by_contra hle
    exact Finsupp.mem_support_iff.mp w.2 (z.2 w.1 (Int.not_lt.mp hle))
  have huvw1 : 1 ≤ (u.1.2 + v.1.2 + w.1.2) + (u.1.1 + v.1.1 + w.1.1 + 1) + 1 := by omega
  have hune : ((u.1.2 + u.1.1 + 1 : ℤ) : K) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
  have hvne : ((v.1.2 + v.1.1 + 1 : ℤ) : K) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
  have hwne : ((w.1.2 + w.1.1 + 1 : ℤ) : K) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
  have huvwne :
      (((u.1.2 + v.1.2 + w.1.2) + (u.1.1 + v.1.1 + w.1.1 + 1) + 1 : ℤ) : K) ≠ 0 :=
    Int.cast_ne_zero.mpr (by omega)
  simp only [omegaPosReynoldsOp_basis, ThreeLie.Algebra.smul_bracket_apply,
    ThreeLie.Algebra.bracket_smul_mid, ThreeLie.Algebra.bracket_smul_right]
  have hbr :
      ⦃omegaPosBasis K u.1.1 u.1.2 hu1, omegaPosBasis K v.1.1 v.1.2 hv1,
          omegaPosBasis K w.1.1 w.1.2 hw1⦄ =
        (omegaDet u.1.1 u.1.2 v.1.1 v.1.2 w.1.1 w.1.2 : K) •
          omegaPosBasis K (u.1.1 + v.1.1 + w.1.1 + 1) (u.1.2 + v.1.2 + w.1.2) huvw1 := by
    apply Subtype.ext
    exact OmegaInfty.bracket_basisVec u.1.1 u.1.2 v.1.1 v.1.2 w.1.1 w.1.2
  rw [hbr]
  simp only [smul_smul, map_smul, omegaPosReynoldsOp_basis, ← add_smul, ← sub_smul]
  congr 1
  rw [Int.cast_add, Int.cast_add, Int.cast_one] at hune hvne hwne
  simp only [Int.cast_add, Int.cast_one] at huvwne ⊢
  field_simp [hune, hvne, hwne, huvwne]
  ring

/-- `Fact` instance enabling `ReynoldsDeformed` and `ReynoldsNSThreeLie` on
`omegaPosSubalgebra K` over `[CharZero K]`. -/
instance instFactIsReynoldsOpOmegaPos (K : Type u) [Field K] [CharZero K] :
    Fact (IsReynoldsOp K ↥(omegaPosSubalgebra K) (omegaPosReynoldsOp K)) :=
  ⟨isReynoldsOp_omegaPosReynoldsOp K⟩

/-- Deformed 3-Lie bracket formula on `omegaPosSubalgebra K` matching `main.tex` L1407–1415:
`[ω^a_m, ω^b_n, ω^c_p]_R = ((m+n+p+a+b+c+2)/((m+a+1)*(n+b+1)*(p+c+1))) • [ω^a_m, ω^b_n, ω^c_p]`.
-/
theorem omegaPosDeformed_bracket_basis {K : Type u} [Field K] [CharZero K]
    (a m b n c p : ℤ) (ha : 1 ≤ m + a + 1) (hb : 1 ≤ n + b + 1) (hc : 1 ≤ p + c + 1) :
    let u := (⟨omegaPosBasis K a m ha⟩ :
      ReynoldsDeformed K ↥(omegaPosSubalgebra K) (omegaPosReynoldsOp K))
    let v := (⟨omegaPosBasis K b n hb⟩ :
      ReynoldsDeformed K ↥(omegaPosSubalgebra K) (omegaPosReynoldsOp K))
    let w := (⟨omegaPosBasis K c p hc⟩ :
      ReynoldsDeformed K ↥(omegaPosSubalgebra K) (omegaPosReynoldsOp K))
    ⦃u, v, w⦄.val =
      (((m + n + p + a + b + c + 2 : K) /
          (((m + a + 1 : ℤ) : K) * ((n + b + 1 : ℤ) : K) * ((p + c + 1 : ℤ) : K))) •
        ⦃omegaPosBasis K a m ha, omegaPosBasis K b n hb, omegaPosBasis K c p hc⦄) := by
  dsimp only
  rw [ReynoldsDeformed.bracket_val_eq_reynoldsBracket, reynoldsBracket_def]
  dsimp only
  rw [omegaPosReynoldsOp_basis, omegaPosReynoldsOp_basis, omegaPosReynoldsOp_basis]
  simp only [ThreeLie.Algebra.smul_bracket_apply, ThreeLie.Algebra.bracket_smul_mid,
    ThreeLie.Algebra.bracket_smul_right, smul_smul, ← add_smul, ← sub_smul]
  congr 1
  have hune : ((m + a + 1 : ℤ) : K) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
  have hvne : ((n + b + 1 : ℤ) : K) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
  have hwne : ((p + c + 1 : ℤ) : K) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
  simp only [Int.cast_add, Int.cast_one] at hune hvne hwne ⊢
  field_simp [hune, hvne, hwne]
  ring

/-- Induced first NS-3-Lie operation on `omegaPosSubalgebra K` from Corollary
``:
`{ω^a_m, ω^b_n, ω^c_p} = (((m + a + 1) * (n + b + 1))⁻¹) • [ω^a_m, ω^b_n, ω^c_p]`
(noting that `main.tex` L1417–1437 lies inside `\emptycomment{...}`). -/
theorem omegaPosNS_nsCurl_basis {K : Type u} [Field K] [CharZero K]
    (a m b n c p : ℤ) (ha : 1 ≤ m + a + 1) (hb : 1 ≤ n + b + 1) (hc : 1 ≤ p + c + 1) :
    let u := (⟨omegaPosBasis K a m ha⟩ :
      ReynoldsNSThreeLie K ↥(omegaPosSubalgebra K) (omegaPosReynoldsOp K))
    let v := (⟨omegaPosBasis K b n hb⟩ :
      ReynoldsNSThreeLie K ↥(omegaPosSubalgebra K) (omegaPosReynoldsOp K))
    let w := (⟨omegaPosBasis K c p hc⟩ :
      ReynoldsNSThreeLie K ↥(omegaPosSubalgebra K) (omegaPosReynoldsOp K))
    (NSThreeLieRing.nsCurl u v w).val =
      ((((m + a + 1 : ℤ) : K) * ((n + b + 1 : ℤ) : K))⁻¹ •
        ⦃omegaPosBasis K a m ha, omegaPosBasis K b n hb, omegaPosBasis K c p hc⦄) := by
  dsimp only
  rw [ReynoldsNSThreeLie.nsCurl_val, omegaPosReynoldsOp_basis, omegaPosReynoldsOp_basis,
    ThreeLie.Algebra.smul_bracket_apply, ThreeLie.Algebra.bracket_smul_mid, smul_smul, mul_inv]

/-- Induced second NS-3-Lie operation on `omegaPosSubalgebra K` from Corollary
``:
`[ω^a_m, ω^b_n, ω^c_p] = -(((m + a + 1) * (n + b + 1) * (p + c + 1))⁻¹) • [ω^a_m, ω^b_n, ω^c_p]`.
-/
theorem omegaPosNS_nsBracket_basis {K : Type u} [Field K] [CharZero K]
    (a m b n c p : ℤ) (ha : 1 ≤ m + a + 1) (hb : 1 ≤ n + b + 1) (hc : 1 ≤ p + c + 1) :
    let u := (⟨omegaPosBasis K a m ha⟩ :
      ReynoldsNSThreeLie K ↥(omegaPosSubalgebra K) (omegaPosReynoldsOp K))
    let v := (⟨omegaPosBasis K b n hb⟩ :
      ReynoldsNSThreeLie K ↥(omegaPosSubalgebra K) (omegaPosReynoldsOp K))
    let w := (⟨omegaPosBasis K c p hc⟩ :
      ReynoldsNSThreeLie K ↥(omegaPosSubalgebra K) (omegaPosReynoldsOp K))
    (NSThreeLieRing.nsBracket u v w).val =
      (-(((m + a + 1 : ℤ) : K) * ((n + b + 1 : ℤ) : K) * ((p + c + 1 : ℤ) : K))⁻¹ •
        ⦃omegaPosBasis K a m ha, omegaPosBasis K b n hb, omegaPosBasis K c p hc⦄) := by
  dsimp only
  rw [ReynoldsNSThreeLie.nsBracket_val, omegaPosReynoldsOp_basis, omegaPosReynoldsOp_basis,
    omegaPosReynoldsOp_basis, ThreeLie.Algebra.smul_bracket_apply,
    ThreeLie.Algebra.bracket_smul_mid, ThreeLie.Algebra.bracket_smul_right,
    smul_smul, smul_smul, neg_smul, mul_inv, mul_inv, mul_assoc]

end OmegaRepair

end Papers.arxiv_2107_13950
