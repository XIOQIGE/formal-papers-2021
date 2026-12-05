module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hoang-An Nguyen, "The
   $\mathfrak{gl}_2$-Skein Module of Lens Spaces via the Torus and Solid Torus",
   arXiv:2110.14618, https://arxiv.org/abs/2110.14618. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.KnotTheory.TorusSkein.GL2Algebra
public import PaperLib.KnotTheory.TorusSkein.GL2SolidTorus
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.Basic
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.Basic.Complex.Basic

/-!
# Shared Notation and Carriers for the $\mathfrak{gl}_2$-Skein Module of Lens Spaces

This module introduces the paper-level abbreviations and shared algebraic carriers for
Hoang-An Nguyen, *The $\mathfrak{gl}_2$-Skein Module of Lens Spaces via the Torus and Solid Torus*
(`arXiv:2110.14618`):

- the torus-to-solid-torus projection elements $x_{m,n} = \pi((m,n)_T)$ (`projX`) and
  $y_{r,s} = \pi(\wedge^{(r,s)})$ (`projY`),
- the orientation-reversing lens-space gluing matrix $\begin{pmatrix} a & p \\ b & q \end{pmatrix}$
  (`gluingMatrix`),
- the lens-space skein module
  $G_t(S^1 \times \mathbb{D}) \otimes_{G_t(\mathbb{T})} G_t(S^1 \times \mathbb{D})$
  (`GL2LensSkein`) built on `TauCeti.BalancedTensorProduct`, together with the pure-tensor helper
  `lensTmul` and its balancing law,
- the target spanning submodules $\tilde{V}$ (`spanTildeV`) and $V$ (`spanV`), and
- the canonical rational-function parameter $t \in \mathbb{C}(t)^\times$ (`ratFuncT`).

## Main declarations

- `Papers.arxiv_2110_14618.projX`, `Papers.arxiv_2110_14618.projY`
- `Papers.arxiv_2110_14618.gluingMatrix`, `Papers.arxiv_2110_14618.gluingMatrix_det`
- `Papers.arxiv_2110_14618.GL2LensSkein`, `Papers.arxiv_2110_14618.lensTmul`,
  `Papers.arxiv_2110_14618.lensTmul_balance`
- `Papers.arxiv_2110_14618.spanTildeV`, `Papers.arxiv_2110_14618.spanV`
- `Papers.arxiv_2110_14618.ratFuncT`, `Papers.arxiv_2110_14618.ratFuncT_ne_one`,
  `Papers.arxiv_2110_14618.ratFuncT_zpow_add_inv_ne_zero`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2110.14618`):
- Section `` (`main.tex:840-845`): `projX`, `projY`.
- Equation `` (`main.tex:1430-1437`): `gluingMatrix`, `GL2LensSkein`, `lensTmul`.
- Theorem `` (`main.tex:323-330`) and Lemma ``
  (`main.tex:1482-1487`): `spanV`, `spanTildeV`, `ratFuncT`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2110_14618

open KnotTheory

/-! ### 1. Projection Elements $x_{m,n}$ and $y_{r,s}$ -/

section Projections

variable (R : Type*) [CommRing R] (t : Rˣ)

/-- Image $x_{m,n} = \pi((m,n)_T) \in G_t(S^1 \times \mathbb{D})$ of the $T$-basis curve
$(m,n)_T \in G_t(\mathbb{T})$ under the solid-torus projection map $\pi$. -/
noncomputable def projX (m n : ℤ) : GL2SolidTorusSkein R :=
  GL2SolidTorusSkein.proj R t (GL2TorusSkein.curve R t m n)

/-- Definitional formula for `projX`. -/
theorem projX_def (m n : ℤ) :
    projX R t m n = GL2SolidTorusSkein.proj R t (GL2TorusSkein.curve R t m n) := by rfl

/-- Image $y_{r,s} = \pi(\wedge^{(r,s)}) \in G_t(S^1 \times \mathbb{D})$ of the 2-labeled torus
generator $\wedge^{(r,s)} \in G_t(\mathbb{T})$ under the solid-torus projection map $\pi$. -/
noncomputable def projY (r s : ℤ) : GL2SolidTorusSkein R :=
  GL2SolidTorusSkein.proj R t (GL2TorusSkein.wedge R t r s)

/-- Definitional formula for `projY`. -/
theorem projY_def (r s : ℤ) :
    projY R t r s = GL2SolidTorusSkein.proj R t (GL2TorusSkein.wedge R t r s) := by rfl

end Projections

/-! ### 2. Lens-Space Gluing Matrix and Balanced Tensor Product -/

section LensSpaceSkein

/-- The $2 \times 2$ integer gluing matrix $\begin{pmatrix} a & p \\ b & q \end{pmatrix}$ of a
genus-1 Heegaard splitting of the lens space $L(p, q)$ in longitude-meridian coordinates. -/
def gluingMatrix (a p b q : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => a
    | 0, 1 => p
    | 1, 0 => b
    | 1, 1 => q

/-- Definitional formula for `gluingMatrix`. -/
theorem gluingMatrix_def (a p b q : ℤ) :
    gluingMatrix a p b q = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => a
      | 0, 1 => p
      | 1, 0 => b
      | 1, 1 => q := by rfl

@[simp] theorem gluingMatrix_00 (a p b q : ℤ) : gluingMatrix a p b q 0 0 = a := by rfl
@[simp] theorem gluingMatrix_01 (a p b q : ℤ) : gluingMatrix a p b q 0 1 = p := by rfl
@[simp] theorem gluingMatrix_10 (a p b q : ℤ) : gluingMatrix a p b q 1 0 = b := by rfl
@[simp] theorem gluingMatrix_11 (a p b q : ℤ) : gluingMatrix a p b q 1 1 = q := by rfl

/-- Determinant formula for `gluingMatrix`: $\det \begin{pmatrix} a & p \\ b & q \end{pmatrix} =
aq - pb$. -/
theorem gluingMatrix_det (a p b q : ℤ) :
    (gluingMatrix a p b q).det = a * q - p * b := by
  rw [Matrix.det_fin_two]
  rfl

variable (R : Type*) [CommRing R] (t : Rˣ)
variable (γ : Matrix (Fin 2) (Fin 2) ℤ) (hdet : γ.det = -1)

/-- The $\mathfrak{gl}_2$-skein module of the lens space with orientation-reversing gluing matrix
$\gamma$ ($\det \gamma = -1$), realized as the balanced tensor product
$G_t(S^1 \times \mathbb{D}) \otimes_{G_t(\mathbb{T})} G_t(S^1 \times \mathbb{D})$. -/
abbrev GL2LensSkein : Type _ :=
  TauCeti.BalancedTensorProduct R (GL2TorusSkein R t)
    (GL2SolidTorusRight R t γ hdet) (GL2SolidTorusSkein R)

/-- Pure tensor $u \otimes v$ in `GL2LensSkein R t γ hdet` for elements
$u, v \in G_t(S^1 \times \mathbb{D})$. -/
noncomputable def lensTmul (u v : GL2SolidTorusSkein R) : GL2LensSkein R t γ hdet :=
  TauCeti.BalancedTensorProduct.tmul R (GL2TorusSkein R t)
    (GL2SolidTorusRight.ofSkein R t γ hdet u) v

/-- Definitional formula for `lensTmul`. -/
theorem lensTmul_def (u v : GL2SolidTorusSkein R) :
    lensTmul R t γ hdet u v =
      TauCeti.BalancedTensorProduct.tmul R (GL2TorusSkein R t)
        (GL2SolidTorusRight.ofSkein R t γ hdet u) v := by rfl

@[simp] theorem lensTmul_zero_left (v : GL2SolidTorusSkein R) :
    lensTmul R t γ hdet 0 v = 0 := by
  rw [lensTmul_def]
  have h0 : GL2SolidTorusRight.ofSkein R t γ hdet 0 = 0 := by
    ext; simp [GL2SolidTorusRight.toSkein_ofSkein]
  rw [h0, TauCeti.BalancedTensorProduct.zero_tmul]

@[simp] theorem lensTmul_zero_right (u : GL2SolidTorusSkein R) :
    lensTmul R t γ hdet u 0 = 0 := by
  rw [lensTmul_def, TauCeti.BalancedTensorProduct.tmul_zero]

theorem lensTmul_add_left (u₁ u₂ v : GL2SolidTorusSkein R) :
    lensTmul R t γ hdet (u₁ + u₂) v =
      lensTmul R t γ hdet u₁ v + lensTmul R t γ hdet u₂ v := by
  rw [lensTmul_def, lensTmul_def, lensTmul_def]
  have hadd : GL2SolidTorusRight.ofSkein R t γ hdet (u₁ + u₂) =
      GL2SolidTorusRight.ofSkein R t γ hdet u₁ + GL2SolidTorusRight.ofSkein R t γ hdet u₂ := by
    ext; simp [GL2SolidTorusRight.toSkein_ofSkein]
  rw [hadd, TauCeti.BalancedTensorProduct.add_tmul]

theorem lensTmul_add_right (u v₁ v₂ : GL2SolidTorusSkein R) :
    lensTmul R t γ hdet u (v₁ + v₂) =
      lensTmul R t γ hdet u v₁ + lensTmul R t γ hdet u v₂ := by
  rw [lensTmul_def, lensTmul_def, lensTmul_def, TauCeti.BalancedTensorProduct.tmul_add]

theorem lensTmul_smul_left (c : R) (u v : GL2SolidTorusSkein R) :
    lensTmul R t γ hdet (c • u) v = c • lensTmul R t γ hdet u v := by
  rw [lensTmul_def, lensTmul_def]
  have hsmul : GL2SolidTorusRight.ofSkein R t γ hdet (c • u) =
      c • GL2SolidTorusRight.ofSkein R t γ hdet u := by
    ext; simp [GL2SolidTorusRight.toSkein_ofSkein]
  rw [hsmul, TauCeti.BalancedTensorProduct.smul_tmul]

theorem lensTmul_smul_right (c : R) (u v : GL2SolidTorusSkein R) :
    lensTmul R t γ hdet u (c • v) = c • lensTmul R t γ hdet u v := by
  rw [lensTmul_def, lensTmul_def, TauCeti.BalancedTensorProduct.tmul_smul]

theorem lensTmul_neg_left (u v : GL2SolidTorusSkein R) :
    lensTmul R t γ hdet (-u) v = -lensTmul R t γ hdet u v := by
  rw [← neg_one_smul R u, lensTmul_smul_left, neg_one_smul]

theorem lensTmul_neg_right (u v : GL2SolidTorusSkein R) :
    lensTmul R t γ hdet u (-v) = -lensTmul R t γ hdet u v := by
  rw [← neg_one_smul R v, lensTmul_smul_right, neg_one_smul]

theorem lensTmul_sub_left (u₁ u₂ v : GL2SolidTorusSkein R) :
    lensTmul R t γ hdet (u₁ - u₂) v =
      lensTmul R t γ hdet u₁ v - lensTmul R t γ hdet u₂ v := by
  rw [sub_eq_add_neg, lensTmul_add_left, lensTmul_neg_left, ← sub_eq_add_neg]

theorem lensTmul_sub_right (u v₁ v₂ : GL2SolidTorusSkein R) :
    lensTmul R t γ hdet u (v₁ - v₂) =
      lensTmul R t γ hdet u v₁ - lensTmul R t γ hdet u v₂ := by
  rw [sub_eq_add_neg, lensTmul_add_right, lensTmul_neg_right, ← sub_eq_add_neg]

/-- Fundamental balancing identity in `GL2LensSkein R t γ hdet`:
$(f(A) \cdot u) \otimes v = u \otimes (A \cdot v)$, where $f = \mathrm{antiMap}_\gamma$. -/
theorem lensTmul_balance (A : GL2TorusSkein R t) (u v : GL2SolidTorusSkein R) :
    lensTmul R t γ hdet (GL2TorusSkein.antiMap R t γ hdet A • u) v =
      lensTmul R t γ hdet u (A • v) := by
  rw [lensTmul_def, lensTmul_def]
  have hop : GL2SolidTorusRight.ofSkein R t γ hdet (GL2TorusSkein.antiMap R t γ hdet A • u) =
      MulOpposite.op A • GL2SolidTorusRight.ofSkein R t γ hdet u := by
    ext
    simp [GL2SolidTorusRight.toSkein_ofSkein, GL2SolidTorusRight.toSkein_op_smul]
  rw [hop, TauCeti.BalancedTensorProduct.balance]

/-- Symmetrically bounded spanning submodule
$\tilde{V} = \mathrm{span}_R \{(i) * \wedge^{(j)} \otimes 1 \mid -\lfloor p/2 \rfloor \le i, j \le
\lfloor p/2 \rfloor\}$. -/
noncomputable def spanTildeV (p : ℕ) : Submodule R (GL2LensSkein R t γ hdet) :=
  Submodule.span R
    {z | ∃ i j : ℤ,
      -((p / 2 : ℕ) : ℤ) ≤ i ∧ i ≤ ((p / 2 : ℕ) : ℤ) ∧
      -((p / 2 : ℕ) : ℤ) ≤ j ∧ j ≤ ((p / 2 : ℕ) : ℤ) ∧
      z = lensTmul R t γ hdet (GL2SolidTorusSkein.core R i * GL2SolidTorusSkein.wedge R j) 1}

/-- Definitional formula for `spanTildeV`. -/
theorem spanTildeV_def (p : ℕ) :
    spanTildeV R t γ hdet p =
      Submodule.span R
        {z | ∃ i j : ℤ,
          -((p / 2 : ℕ) : ℤ) ≤ i ∧ i ≤ ((p / 2 : ℕ) : ℤ) ∧
          -((p / 2 : ℕ) : ℤ) ≤ j ∧ j ≤ ((p / 2 : ℕ) : ℤ) ∧
          z = lensTmul R t γ hdet
            (GL2SolidTorusSkein.core R i * GL2SolidTorusSkein.wedge R j) 1} := by rfl

/-- Generator membership in `spanTildeV`. -/
theorem mem_spanTildeV_of_bounds {p : ℕ} {i j : ℤ}
    (hi₁ : -((p / 2 : ℕ) : ℤ) ≤ i) (hi₂ : i ≤ ((p / 2 : ℕ) : ℤ))
    (hj₁ : -((p / 2 : ℕ) : ℤ) ≤ j) (hj₂ : j ≤ ((p / 2 : ℕ) : ℤ)) :
    lensTmul R t γ hdet (GL2SolidTorusSkein.core R i * GL2SolidTorusSkein.wedge R j) 1 ∈
      spanTildeV R t γ hdet p :=
  Submodule.subset_span ⟨i, j, hi₁, hi₂, hj₁, hj₂, rfl⟩

/-- Nonnegative-core spanning submodule
$V = \mathrm{span}_R \{(n) * \wedge^{(m)} \otimes 1 \mid 0 \le n \le \lfloor p/2 \rfloor,\;
-\lfloor p/2 \rfloor \le m \le \lfloor p/2 \rfloor\}$. -/
noncomputable def spanV (p : ℕ) : Submodule R (GL2LensSkein R t γ hdet) :=
  Submodule.span R
    {z | ∃ n m : ℤ,
      0 ≤ n ∧ n ≤ ((p / 2 : ℕ) : ℤ) ∧
      -((p / 2 : ℕ) : ℤ) ≤ m ∧ m ≤ ((p / 2 : ℕ) : ℤ) ∧
      z = lensTmul R t γ hdet (GL2SolidTorusSkein.core R n * GL2SolidTorusSkein.wedge R m) 1}

/-- Definitional formula for `spanV`. -/
theorem spanV_def (p : ℕ) :
    spanV R t γ hdet p =
      Submodule.span R
        {z | ∃ n m : ℤ,
          0 ≤ n ∧ n ≤ ((p / 2 : ℕ) : ℤ) ∧
          -((p / 2 : ℕ) : ℤ) ≤ m ∧ m ≤ ((p / 2 : ℕ) : ℤ) ∧
          z = lensTmul R t γ hdet
            (GL2SolidTorusSkein.core R n * GL2SolidTorusSkein.wedge R m) 1} := by rfl

/-- Generator membership in `spanV`. -/
theorem mem_spanV_of_bounds {p : ℕ} {n m : ℤ}
    (hn₁ : 0 ≤ n) (hn₂ : n ≤ ((p / 2 : ℕ) : ℤ))
    (hm₁ : -((p / 2 : ℕ) : ℤ) ≤ m) (hm₂ : m ≤ ((p / 2 : ℕ) : ℤ)) :
    lensTmul R t γ hdet (GL2SolidTorusSkein.core R n * GL2SolidTorusSkein.wedge R m) 1 ∈
      spanV R t γ hdet p :=
  Submodule.subset_span ⟨n, m, hn₁, hn₂, hm₁, hm₂, rfl⟩

end LensSpaceSkein

/-! ### 3. The Rational-Function Parameter $t \in \mathbb{C}(t)^\times$ -/

section RatFuncParam

/-- The canonical indeterminate $t = X \in \mathbb{C}(t)^\times$ in `RatFunc ℂ`. -/
noncomputable def ratFuncT : (RatFunc ℂ)ˣ :=
  Units.mk0 (RatFunc.X : RatFunc ℂ) RatFunc.X_ne_zero

/-- Underlying rational function value of `ratFuncT`. -/
@[simp] theorem ratFuncT_val : (ratFuncT : RatFunc ℂ) = RatFunc.X := by rfl

/-- The indeterminate $t \in \mathbb{C}(t)$ is not equal to $1$. -/
theorem ratFuncT_ne_one : (ratFuncT : RatFunc ℂ) ≠ 1 := by
  intro h
  have h' : algebraMap (Polynomial ℂ) (RatFunc ℂ) Polynomial.X =
      algebraMap (Polynomial ℂ) (RatFunc ℂ) 1 := by
    simpa [ratFuncT_val, RatFunc.algebraMap_X] using h
  have hpoly : (Polynomial.X : Polynomial ℂ) = 1 := RatFunc.algebraMap_injective ℂ h'
  have heval := congrArg (Polynomial.eval (0 : ℂ)) hpoly
  simp at heval

/-- For every integer $n \in \mathbb{Z}$, the Laurent element $t^n + t^{-n}$ is nonzero in
$\mathbb{C}(t)$. -/
theorem ratFuncT_zpow_add_inv_ne_zero (n : ℤ) :
    ((ratFuncT ^ n : (RatFunc ℂ)ˣ) : RatFunc ℂ) +
      ((ratFuncT ^ (-n) : (RatFunc ℂ)ˣ) : RatFunc ℂ) ≠ 0 := by
  intro h
  have hmul : ((ratFuncT ^ n : (RatFunc ℂ)ˣ) : RatFunc ℂ) *
      (((ratFuncT ^ n : (RatFunc ℂ)ˣ) : RatFunc ℂ) +
        ((ratFuncT ^ (-n) : (RatFunc ℂ)ˣ) : RatFunc ℂ)) = 0 := by
    rw [h, mul_zero]
  have hsq : ((ratFuncT ^ (2 * n) : (RatFunc ℂ)ˣ) : RatFunc ℂ) + 1 = 0 := by
    rw [mul_add] at hmul
    have h1 : ((ratFuncT ^ n : (RatFunc ℂ)ˣ) : RatFunc ℂ) *
        ((ratFuncT ^ n : (RatFunc ℂ)ˣ) : RatFunc ℂ) =
        ((ratFuncT ^ (2 * n) : (RatFunc ℂ)ˣ) : RatFunc ℂ) := by
      rw [← Units.val_mul, ← zpow_add, two_mul]
    have h2 : ((ratFuncT ^ n : (RatFunc ℂ)ˣ) : RatFunc ℂ) *
        ((ratFuncT ^ (-n) : (RatFunc ℂ)ˣ) : RatFunc ℂ) = 1 := by
      rw [← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one]
    rw [h1, h2] at hmul
    exact hmul
  have hnat : ∀ k : ℕ, ((ratFuncT ^ (k : ℤ) : (RatFunc ℂ)ˣ) : RatFunc ℂ) + 1 ≠ 0 := by
    intro k hk
    have halg : algebraMap (Polynomial ℂ) (RatFunc ℂ) (Polynomial.X ^ k + 1) = 0 := by
      rw [map_add, map_pow, map_one, RatFunc.algebraMap_X]
      simpa [Units.val_zpow_eq_zpow_val, ratFuncT_val] using hk
    have hpoly : (Polynomial.X : Polynomial ℂ) ^ k + 1 = 0 :=
      (RatFunc.algebraMap_injective ℂ) (by simpa using halg)
    have heval := congrArg (Polynomial.eval (0 : ℂ)) hpoly
    rcases eq_or_ne k 0 with rfl | hk0
    · norm_num at heval
    · simp [zero_pow hk0] at heval
  rcases le_or_gt 0 n with hn | hn
  · lift n to ℕ using hn
    exact hnat (2 * n) (by simpa [Nat.cast_mul, Nat.cast_ofNat] using hsq)
  · have hneg : 0 ≤ -n := by omega
    lift -n to ℕ using hneg with m hm
    have hinv : ((ratFuncT ^ (2 * (m : ℤ)) : (RatFunc ℂ)ˣ) : RatFunc ℂ) *
        (((ratFuncT ^ (2 * n) : (RatFunc ℂ)ˣ) : RatFunc ℂ) + 1) = 0 := by
      rw [hsq, mul_zero]
    rw [mul_add, mul_one, ← Units.val_mul, ← zpow_add,
      show 2 * (m : ℤ) + 2 * n = 0 by omega, zpow_zero, Units.val_one, add_comm] at hinv
    exact hnat (2 * m) (by simpa [Nat.cast_mul, Nat.cast_ofNat] using hinv)

end RatFuncParam

end Papers.arxiv_2110_14618
