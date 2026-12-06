module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir N. Potapov, "An Upper Bound on the
   Number of Bent Functions", arXiv:2107.14583 (v1), https://arxiv.org/abs/2107.14583, DOI:
   https://doi.org/10.1109/REDUNDANCY52534.2021.9606445. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.BooleanFunction.BentDegree
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Tactic

/-!
# Preliminaries on the Boolean Hypercube, Fourier Analysis, and Bent Functions

This module formalizes the foundational definitions and preliminary results from Sections 1 and 2
of Vladimir N. Potapov, *"An Upper Bound on the Number of Bent Functions"* (arXiv:2107.14583v1),
under standard Lean axioms:

1. **Boolean hypercube characters and Fourier transform**:
   Sign encodings `zmod2Sign` and `zmod2SignInt` on `ZMod 2`, inner-product characters
   `hypercubeChar` $\phi_x(y) = (-1)^{\langle x, y \rangle}$ on `Fin n → ZMod 2`, character
   orthogonality on the full hypercube and on linear subspaces `Γ : Submodule (ZMod 2) (Fin n →
   ZMod 2)`, and the real Fourier transform `fourierTransform` with its Plancherel and inversion
   identities.
2. **Walsh–Hadamard transform and bent functions**:
   The Walsh–Hadamard transform `walshHadamard` and its integer counterpart `walshHadamardInt`,
   the predicate `IsBent` characterizing Boolean functions with $W_b(y) = \pm 2^{n/2}$, the
   necessary even-dimension parity theorem `even_of_isBent`, the autocorrelation characterization
   `sum_zmod2Sign_add_of_isBent`, and the concrete existence witness `stdQuadBent` in every even
   dimension $n = 2m$.
3. **Convolution, dual subspaces, and coset-sum determination**:
   Hypercube convolution `hypercubeConv`, the convolution theorem
   `fourierTransform_hypercubeConv`, the scaled inversion identity `two_pow_mul_hypercubeConv`,
   the orthogonal dual subspace `dualSubspace` $\Gamma^\perp$ with double duality
   `dualSubspace_dualSubspace`, the Fourier transform of subspace indicators
   `fourierTransform_setIndicator_dualSubspace`, the convolution-indicator identity
   `hypercubeConv_setIndicator_dualSubspace`, and the coset-sum determination criterion
   `sum_coset_dualSubspace_eq_of_walshHadamard_eqOn` together with its equivalence
   `walshHadamard_eqOn_iff_forall_sum_coset_dualSubspace_eq`.
4. **Extended affine invariance and equivalence classes of bent functions**:
   Non-degenerate affine transformations `IsNondegenerateAffine`, affine Boolean functions
   `IsAffineBoolFun`, closure of bent functions under extended affine transformations
   `isBent_comp_affine_add`, the extended affine equivalence relation `IsBentEquivalent`, and the
   finite equivalence class `bentEquivClass` with the explicit cardinality bound
   `card_bentEquivClass_le`.

## Main declarations

* `Papers.arxiv_2107_14583.zmod2Sign`: real sign encoding $(-1)^a \in \mathbb{R}$ for
  $a \in \mathbb{Z}/2\mathbb{Z}$.
* `Papers.arxiv_2107_14583.zmod2SignInt`: integer sign encoding $(-1)^a \in \mathbb{Z}$ for
  $a \in \mathbb{Z}/2\mathbb{Z}$.
* `Papers.arxiv_2107_14583.hypercubeChar`: character $\phi_x(y) = (-1)^{\langle x, y \rangle}$
  on $(\mathbb{Z}/2\mathbb{Z})^n$.
* `Papers.arxiv_2107_14583.dualSubspace`: dual subspace
  $\Gamma^\perp = \{y \in F^n \mid \forall x \in \Gamma,\, \langle x, y \rangle = 0\}$.
* `Papers.arxiv_2107_14583.fourierTransform`: Fourier transform
  $\widehat{g}(y) = \sum_{x \in F^n} g(x)\phi_y(x)$.
* `Papers.arxiv_2107_14583.walshHadamard`: Walsh–Hadamard transform
  $W_f(y) = \widehat{(-1)^f}(y)$.
* `Papers.arxiv_2107_14583.IsBent`: bent function predicate $W_b(y) = \pm 2^{n/2}$ for all $y$.
* `Papers.arxiv_2107_14583.even_of_isBent`: bent functions on $F^n$ exist only when $n$ is even.
* `Papers.arxiv_2107_14583.stdQuadBent` and `Papers.arxiv_2107_14583.isBent_stdQuadBent`:
  standard quadratic bent function on $F^{2m}$.
* `Papers.arxiv_2107_14583.hypercubeConv`: convolution
  $(f * g)(z) = \sum_{x \in F^n} f(x)g(z \oplus x)$.
* `Papers.arxiv_2107_14583.two_pow_mul_hypercubeConv`: identity
  $2^n (f * g) = \widehat{\widehat{f} \cdot \widehat{g}}$.
* `Papers.arxiv_2107_14583.hypercubeConv_setIndicator_dualSubspace`: identity
  $f * \mathbf{1}_{\Gamma^\perp} = 2^{-\dim \Gamma} \widehat{\widehat{f} \cdot \mathbf{1}_\Gamma}$.
* `Papers.arxiv_2107_14583.sum_coset_dualSubspace_eq_of_walshHadamard_eqOn`: equality of
  Walsh–Hadamard transforms on $\Gamma$ implies equality of signed sums on all cosets
  $z \oplus \Gamma^\perp$.
* `Papers.arxiv_2107_14583.isBent_comp_affine_add`: invariance of bent functions under
  non-degenerate affine coordinate transformations and addition of affine Boolean functions.
* `Papers.arxiv_2107_14583.card_bentEquivClass_le`: upper bound $2^{n^2 + 2n + 1}$ on the
  cardinality of any extended affine equivalence class of Boolean functions.

## Source correspondence

* Section 1, lines 78–89: `zmod2Sign`, `hypercubeChar`, `fourierTransform`,
  `fourierTransform_fourierTransform`.
* Section 1, lines 90–96: `walshHadamard`, `IsBent`, `even_of_isBent`, `stdQuadBent`.
* Section 2, lines 133–149, Eq. (2) and Eq. (3): `hypercubeConv`,
  `fourierTransform_hypercubeConv`, `two_pow_mul_hypercubeConv`, `dualSubspace`,
  `fourierTransform_setIndicator_dualSubspace`, `hypercubeConv_setIndicator_dualSubspace`.
* Section 2, lines 150–162, Lemma 1: `sum_coset_dualSubspace_eq_of_walshHadamard_eqOn`,
  `walshHadamard_eqOn_iff_forall_sum_coset_dualSubspace_eq`.
* Section 2, lines 191–200, Proposition 1: `IsNondegenerateAffine`, `IsAffineBoolFun`,
  `isBent_comp_affine_add`, `IsBentEquivalent`, `bentEquivClass`, `card_bentEquivClass_le`.
-/

@[expose] public section

namespace Papers.arxiv_2107_14583

/-! ### Basic arithmetic and finiteness on `ZMod 2` and `Fin n → ZMod 2` -/

/-- Classical decidability of membership in a linear subspace of the Boolean hypercube. -/
noncomputable scoped instance instDecidablePredMemSubmodule {n : ℕ}
    (Γ : Submodule (ZMod 2) (Fin n → ZMod 2)) : DecidablePred (· ∈ Γ) :=
  Classical.decPred _

/-- Classical decidability of membership in the carrier set of a linear subspace of the Boolean
hypercube. -/
noncomputable scoped instance instDecidablePredMemSubmoduleSet {n : ℕ}
    (Γ : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    DecidablePred (· ∈ (Γ : Set (Fin n → ZMod 2))) :=
  Classical.decPred _

/-- Fintype instance on a linear subspace of the Boolean hypercube. -/
noncomputable scoped instance instFintypeSubmodule {n : ℕ}
    (Γ : Submodule (ZMod 2) (Fin n → ZMod 2)) : Fintype Γ :=
  Subtype.fintype (· ∈ Γ)

private theorem zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem zmod2_neg_eq_self (a : ZMod 2) : -a = a := by fin_cases a <;> rfl

private theorem zmod2_sub_eq_add (a b : ZMod 2) : a - b = a + b := by
  rw [sub_eq_add_neg, zmod2_neg_eq_self]

private theorem zmod2_add_self (a : ZMod 2) : a + a = 0 := by fin_cases a <;> rfl

private theorem zmod2_vec_sub_eq_add {n : ℕ} (x y : Fin n → ZMod 2) : x - y = x + y := by
  ext i; exact zmod2_sub_eq_add (x i) (y i)

private theorem zmod2_vec_add_self {n : ℕ} (x : Fin n → ZMod 2) : x + x = 0 := by
  ext i; exact zmod2_add_self (x i)

private theorem zmod2_vec_add_cancel_right {n : ℕ} (x y : Fin n → ZMod 2) : x + y + y = x := by
  rw [add_assoc, zmod2_vec_add_self, add_zero]

private theorem zmod2_vec_add_cancel_left {n : ℕ} (x y : Fin n → ZMod 2) : x + (x + y) = y := by
  rw [← add_assoc, zmod2_vec_add_self, zero_add]

private theorem zmod2_vec_add_eq_zero_iff {n : ℕ} (x y : Fin n → ZMod 2) : x + y = 0 ↔ x = y := by
  rw [← zmod2_vec_sub_eq_add, sub_eq_zero]

private def addLeftEquiv {n : ℕ} (z : Fin n → ZMod 2) :
    (Fin n → ZMod 2) ≃ (Fin n → ZMod 2) where
  toFun x := z + x
  invFun x := z + x
  left_inv x := zmod2_vec_add_cancel_left z x
  right_inv x := zmod2_vec_add_cancel_left z x

/-! ### Section 1: Sign encoding, inner product, characters, and Fourier transform -/

/-- The real sign encoding $(-1)^a \in \mathbb{R}$ of an element $a \in \mathbb{Z}/2\mathbb{Z}$,
mapping $0 \mapsto 1$ and $1 \mapsto -1$. -/
def zmod2Sign (a : ZMod 2) : ℝ := if a = 0 then 1 else -1

/-- The integer sign encoding $(-1)^a \in \mathbb{Z}$ of an element $a \in \mathbb{Z}/2\mathbb{Z}$,
mapping $0 \mapsto 1$ and $1 \mapsto -1$. -/
def zmod2SignInt (a : ZMod 2) : ℤ := if a = 0 then 1 else -1

/-- Definitional unfolding of `zmod2Sign`. -/
theorem zmod2Sign_def (a : ZMod 2) : zmod2Sign a = if a = 0 then 1 else -1 := rfl

/-- Definitional unfolding of `zmod2SignInt`. -/
theorem zmod2SignInt_def (a : ZMod 2) : zmod2SignInt a = if a = 0 then 1 else -1 := rfl

/-- The real sign encoding maps $0 \in \mathbb{Z}/2\mathbb{Z}$ to $1$. -/
@[simp, grind =] theorem zmod2Sign_zero : zmod2Sign 0 = 1 := rfl

/-- The real sign encoding maps $1 \in \mathbb{Z}/2\mathbb{Z}$ to $-1$. -/
@[simp, grind =] theorem zmod2Sign_one : zmod2Sign 1 = -1 := rfl

/-- The integer sign encoding maps $0 \in \mathbb{Z}/2\mathbb{Z}$ to $1$. -/
@[simp, grind =] theorem zmod2SignInt_zero : zmod2SignInt 0 = 1 := rfl

/-- The integer sign encoding maps $1 \in \mathbb{Z}/2\mathbb{Z}$ to $-1$. -/
@[simp, grind =] theorem zmod2SignInt_one : zmod2SignInt 1 = -1 := rfl

/-- The sign encoding converts modulo-2 addition into real multiplication:
$(-1)^{a \oplus b} = (-1)^a (-1)^b$. -/
@[simp]
theorem zmod2Sign_add (a b : ZMod 2) : zmod2Sign (a + b) = zmod2Sign a * zmod2Sign b := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl <;> simp [zmod2_add_self]

/-- The integer sign encoding converts modulo-2 addition into integer multiplication. -/
@[simp]
theorem zmod2SignInt_add (a b : ZMod 2) :
    zmod2SignInt (a + b) = zmod2SignInt a * zmod2SignInt b := by
  fin_cases a <;> fin_cases b <;> decide

/-- The product of `zmod2Sign a` with itself is $1$. -/
@[simp]
theorem zmod2Sign_mul_self (a : ZMod 2) : zmod2Sign a * zmod2Sign a = 1 := by
  rw [← zmod2Sign_add, zmod2_add_self, zmod2Sign_zero]

/-- The square of `zmod2Sign a` is $1$. -/
@[simp]
theorem zmod2Sign_sq (a : ZMod 2) : zmod2Sign a ^ 2 = 1 := by rw [sq, zmod2Sign_mul_self]

/-- The absolute value of `zmod2Sign a` is $1$. -/
@[simp]
theorem abs_zmod2Sign (a : ZMod 2) : |zmod2Sign a| = 1 := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;> norm_num

/-- `zmod2Sign a` is never zero. -/
theorem zmod2Sign_ne_zero (a : ZMod 2) : zmod2Sign a ≠ 0 := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;> norm_num

/-- `zmod2Sign a` equals $(-1)^{\mathrm{val}(a)}$ in $\mathbb{R}$. -/
theorem zmod2Sign_eq_neg_one_pow (a : ZMod 2) : zmod2Sign a = (-1 : ℝ) ^ a.val := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;> simp [ZMod.val_one]

/-- Casting `zmod2SignInt a` to $\mathbb{R}$ recovers `zmod2Sign a`. -/
@[simp]
theorem cast_zmod2SignInt (a : ZMod 2) : ((zmod2SignInt a : ℤ) : ℝ) = zmod2Sign a := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;> norm_num

/-- Explicit affine formula $1 - 2 \mathrm{val}(a)$ for `zmod2SignInt a`. -/
theorem zmod2SignInt_eq (a : ZMod 2) : zmod2SignInt a = 1 - 2 * (a.val : ℤ) := by
  fin_cases a <;> decide

/-- The character $\phi_x(y) = (-1)^{\langle x, y \rangle}$ on the $n$-dimensional Boolean
hypercube $(\mathbb{Z}/2\mathbb{Z})^n$. -/
def hypercubeChar {n : ℕ} (x y : Fin n → ZMod 2) : ℝ := zmod2Sign (dotProduct x y)

/-- Definitional unfolding of `hypercubeChar`. -/
theorem hypercubeChar_def {n : ℕ} (x y : Fin n → ZMod 2) :
    hypercubeChar x y = zmod2Sign (dotProduct x y) := rfl

/-- Symmetry of the Boolean hypercube character: $\phi_x(y) = \phi_y(x)$. -/
theorem hypercubeChar_comm {n : ℕ} (x y : Fin n → ZMod 2) :
    hypercubeChar x y = hypercubeChar y x := by
  rw [hypercubeChar_def, hypercubeChar_def, dotProduct_comm]

/-- Evaluating the character at $x = 0$ yields $1$. -/
@[simp, grind =]
theorem hypercubeChar_zero_left {n : ℕ} (y : Fin n → ZMod 2) : hypercubeChar 0 y = 1 := by
  simp [hypercubeChar]

/-- Evaluating the character at $y = 0$ yields $1$. -/
@[simp, grind =]
theorem hypercubeChar_zero_right {n : ℕ} (x : Fin n → ZMod 2) : hypercubeChar x 0 = 1 := by
  simp [hypercubeChar]

/-- The character converts vector addition in the first argument into multiplication:
$\phi_{x + z}(y) = \phi_x(y)\phi_z(y)$. -/
@[simp]
theorem hypercubeChar_add_left {n : ℕ} (x z y : Fin n → ZMod 2) :
    hypercubeChar (x + z) y = hypercubeChar x y * hypercubeChar z y := by
  simp [hypercubeChar, add_dotProduct]

/-- The character converts vector addition in the second argument into multiplication:
$\phi_x(y + z) = \phi_x(y)\phi_x(z)$. -/
@[simp]
theorem hypercubeChar_add_right {n : ℕ} (x y z : Fin n → ZMod 2) :
    hypercubeChar x (y + z) = hypercubeChar x y * hypercubeChar x z := by
  simp [hypercubeChar, dotProduct_add]

/-- Every character value is an involution under multiplication: $\phi_x(y)\phi_x(y) = 1$. -/
@[simp]
theorem hypercubeChar_self_mul {n : ℕ} (x y : Fin n → ZMod 2) :
    hypercubeChar x y * hypercubeChar x y = 1 := by
  simp [hypercubeChar]

/-- The square of any character value is $1$. -/
@[simp]
theorem hypercubeChar_sq {n : ℕ} (x y : Fin n → ZMod 2) : hypercubeChar x y ^ 2 = 1 := by
  simp [hypercubeChar]

/-- The orthogonal dual subspace
$\Gamma^\perp = \{y \in F^n \mid \forall x \in \Gamma,\, \langle x, y \rangle = 0\}$ of a linear
subspace $\Gamma \subseteq (\mathbb{Z}/2\mathbb{Z})^n$. -/
def dualSubspace {n : ℕ} (Γ : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    Submodule (ZMod 2) (Fin n → ZMod 2) where
  carrier := {y : Fin n → ZMod 2 | ∀ x ∈ Γ, dotProduct x y = 0}
  zero_mem' x _ := dotProduct_zero x
  add_mem' {y z} hy hz x hx := by rw [dotProduct_add, hy x hx, hz x hx, add_zero]
  smul_mem' c {y} hy x hx := by rw [dotProduct_smul, hy x hx, smul_zero]

/-- Membership characterization for `dualSubspace Γ`. -/
@[simp, grind =]
theorem mem_dualSubspace {n : ℕ} {Γ : Submodule (ZMod 2) (Fin n → ZMod 2)}
    {y : Fin n → ZMod 2} : y ∈ dualSubspace Γ ↔ ∀ x ∈ Γ, dotProduct x y = 0 := Iff.rfl

/-- Character sum over a linear subspace $\Gamma \subseteq F^n$:
$\sum_{x \in \Gamma} \phi_y(x)$ equals $|\Gamma|$ if $y \in \Gamma^\perp$ and $0$ otherwise. -/
theorem sum_subspace_hypercubeChar {n : ℕ} (Γ : Submodule (ZMod 2) (Fin n → ZMod 2))
    (y : Fin n → ZMod 2) :
    (∑ x : Fin n → ZMod 2 with x ∈ Γ, hypercubeChar y x) =
      if y ∈ dualSubspace Γ then ((Fintype.card Γ : ℕ) : ℝ) else 0 := by
  split_ifs with hy
  · have h_one : ∀ x ∈ Finset.univ.filter (· ∈ Γ), hypercubeChar y x = 1 := by
      intro x hx
      rw [Finset.mem_filter] at hx
      rw [hypercubeChar_comm, hypercubeChar_def, hy x hx.2, zmod2Sign_zero]
    rw [Finset.sum_congr rfl h_one, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 1
    exact (Fintype.card_subtype (· ∈ Γ)).symm
  · rw [mem_dualSubspace] at hy
    push Not at hy
    rcases hy with ⟨x₀, hx₀, hdot⟩
    have hdot_one : dotProduct x₀ y = 1 :=
      (zmod2_eq_zero_or_one (dotProduct x₀ y)).resolve_left hdot
    have hchar_x₀ : hypercubeChar y x₀ = -1 := by
      rw [hypercubeChar_comm, hypercubeChar_def, hdot_one, zmod2Sign_one]
    have h_bij : (∑ x : Fin n → ZMod 2 with x ∈ Γ, hypercubeChar y (x + x₀)) =
        ∑ x : Fin n → ZMod 2 with x ∈ Γ, hypercubeChar y x := by
      refine Finset.sum_bij (fun x _ ↦ x + x₀) ?_ ?_ ?_ ?_
      · intro x hx
        rw [Finset.mem_filter] at hx ⊢
        exact ⟨Finset.mem_univ _, Γ.add_mem hx.2 hx₀⟩
      · intro x₁ _ x₂ _ h
        simpa [zmod2_vec_add_cancel_right] using congrArg (· + x₀) h
      · intro x hx
        rw [Finset.mem_filter] at hx
        refine ⟨x + x₀, ?_, zmod2_vec_add_cancel_right x x₀⟩
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, Γ.add_mem hx.2 hx₀⟩
      · intro _ _; rfl
    have h_neg : (∑ x : Fin n → ZMod 2 with x ∈ Γ, hypercubeChar y (x + x₀)) =
        -(∑ x : Fin n → ZMod 2 with x ∈ Γ, hypercubeChar y x) := by
      simp_rw [hypercubeChar_add_right, hchar_x₀, mul_neg, mul_one, Finset.sum_neg_distrib]
    linarith

/-- Character orthogonality on the full Boolean hypercube:
$\sum_{y \in F^n} \phi_x(y) = 2^n$ if $x = 0$ and $0$ otherwise. -/
theorem sum_hypercubeChar {n : ℕ} (x : Fin n → ZMod 2) :
    (∑ y : Fin n → ZMod 2, hypercubeChar x y) = if x = 0 then (2 : ℝ) ^ n else 0 := by
  have htop := sum_subspace_hypercubeChar (⊤ : Submodule (ZMod 2) (Fin n → ZMod 2)) x
  have hfilter : (Finset.univ.filter (fun y : Fin n → ZMod 2 ↦
      y ∈ (⊤ : Submodule (ZMod 2) (Fin n → ZMod 2)))) = Finset.univ := by ext y; simp
  rw [hfilter] at htop
  have hdual : x ∈ dualSubspace (⊤ : Submodule (ZMod 2) (Fin n → ZMod 2)) ↔ x = 0 := by
    rw [mem_dualSubspace]
    refine ⟨fun h ↦ ?_, ?_⟩
    · ext i
      simpa [dotProduct_comm] using h (Pi.single i 1) Submodule.mem_top
    · rintro rfl y _
      exact dotProduct_zero y
  have hcard : Fintype.card (⊤ : Submodule (ZMod 2) (Fin n → ZMod 2)) = 2 ^ n := by
    rw [Fintype.card_subtype, hfilter, Finset.card_univ, Fintype.card_pi]
    simp [ZMod.card]
  rw [htop, hcard]
  by_cases hx : x = 0 <;> simp [hx, hdual]

/-- Orthogonality of distinct characters on the Boolean hypercube:
$\sum_{y \in F^n} \phi_x(y)\phi_z(y) = 2^n \delta_{x, z}$. -/
theorem sum_hypercubeChar_mul {n : ℕ} (x z : Fin n → ZMod 2) :
    (∑ y : Fin n → ZMod 2, hypercubeChar x y * hypercubeChar z y) =
      if x = z then (2 : ℝ) ^ n else 0 := by
  simp_rw [← hypercubeChar_add_left, sum_hypercubeChar, zmod2_vec_add_eq_zero_iff]

/-- The real Fourier transform $\widehat{g}(y) = \sum_{x \in F^n} g(x)\phi_y(x)$ of a function
$g : F^n \to \mathbb{R}$ on the Boolean hypercube. -/
def fourierTransform {n : ℕ} (g : (Fin n → ZMod 2) → ℝ) (y : Fin n → ZMod 2) : ℝ :=
  ∑ x : Fin n → ZMod 2, g x * hypercubeChar y x

/-- Definitional unfolding of `fourierTransform`. -/
theorem fourierTransform_def {n : ℕ} (g : (Fin n → ZMod 2) → ℝ) (y : Fin n → ZMod 2) :
    fourierTransform g y = ∑ x : Fin n → ZMod 2, g x * hypercubeChar y x := rfl

/-- Additivity of the Boolean Fourier transform. -/
theorem fourierTransform_add {n : ℕ} (f g : (Fin n → ZMod 2) → ℝ) (y : Fin n → ZMod 2) :
    fourierTransform (fun x ↦ f x + g x) y = fourierTransform f y + fourierTransform g y := by
  simp only [fourierTransform_def, add_mul, Finset.sum_add_distrib]

/-- Scalar-multiplication linearity of the Boolean Fourier transform. -/
theorem fourierTransform_smul {n : ℕ} (c : ℝ) (g : (Fin n → ZMod 2) → ℝ)
    (y : Fin n → ZMod 2) :
    fourierTransform (fun x ↦ c * g x) y = c * fourierTransform g y := by
  simp only [fourierTransform_def, mul_assoc, ← Finset.mul_sum]

/-- Plancherel identity on the Boolean hypercube:
$\sum_{y \in F^n} \widehat{f}(y)\widehat{g}(y) = 2^n \sum_{x \in F^n} f(x)g(x)$. -/
theorem sum_fourierTransform_mul {n : ℕ} (f g : (Fin n → ZMod 2) → ℝ) :
    (∑ y : Fin n → ZMod 2, fourierTransform f y * fourierTransform g y) =
      (2 : ℝ) ^ n * ∑ x : Fin n → ZMod 2, f x * g x := by
  simp only [fourierTransform_def]
  calc
    (∑ y : Fin n → ZMod 2,
        (∑ x : Fin n → ZMod 2, f x * hypercubeChar y x) *
          (∑ z : Fin n → ZMod 2, g z * hypercubeChar y z))
      = ∑ y : Fin n → ZMod 2, ∑ x : Fin n → ZMod 2, ∑ z : Fin n → ZMod 2,
          f x * g z * (hypercubeChar x y * hypercubeChar z y) := by
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        rw [hypercubeChar_comm y x, hypercubeChar_comm y z]; ring
    _ = ∑ x : Fin n → ZMod 2, ∑ z : Fin n → ZMod 2,
          f x * g z * (∑ y : Fin n → ZMod 2, hypercubeChar x y * hypercubeChar z y) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ ↦ by rw [← Finset.mul_sum]
    _ = (2 : ℝ) ^ n * ∑ x : Fin n → ZMod 2, f x * g x := by
        simp_rw [sum_hypercubeChar_mul]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ by simp [mul_comm]

/-- Fourier inversion on the Boolean hypercube:
$\widehat{\widehat{g}}(x) = 2^n g(x)$. -/
@[simp]
theorem fourierTransform_fourierTransform {n : ℕ} (g : (Fin n → ZMod 2) → ℝ)
    (x : Fin n → ZMod 2) :
    fourierTransform (fourierTransform g) x = (2 : ℝ) ^ n * g x := by
  simp only [fourierTransform_def]
  calc
    (∑ y : Fin n → ZMod 2,
        (∑ z : Fin n → ZMod 2, g z * hypercubeChar y z) * hypercubeChar x y)
      = ∑ z : Fin n → ZMod 2,
          g z * (∑ y : Fin n → ZMod 2, hypercubeChar z y * hypercubeChar x y) := by
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ ↦ by rw [hypercubeChar_comm y z]; ring
    _ = (2 : ℝ) ^ n * g x := by
        simp_rw [sum_hypercubeChar_mul]
        simp [mul_comm]

/-! ### Section 1: Walsh–Hadamard transform and bent functions -/

/-- The Walsh–Hadamard transform $W_f(y) = \widehat{(-1)^f}(y)$ of a Boolean function
$f : F^n \to F$. -/
def walshHadamard {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) (y : Fin n → ZMod 2) : ℝ :=
  fourierTransform (fun x ↦ zmod2Sign (f x)) y

/-- The integer-valued Walsh–Hadamard transform
$W_f^{\mathbb{Z}}(y) = \sum_{x \in F^n} (-1)^{f(x) \oplus \langle x, y \rangle} \in \mathbb{Z}$. -/
def walshHadamardInt {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) (y : Fin n → ZMod 2) : ℤ :=
  ∑ x : Fin n → ZMod 2, zmod2SignInt (f x + dotProduct x y)

/-- Definitional unfolding of `walshHadamard`. -/
theorem walshHadamard_def {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) (y : Fin n → ZMod 2) :
    walshHadamard f y = fourierTransform (fun x ↦ zmod2Sign (f x)) y := rfl

/-- Definitional unfolding of `walshHadamardInt`. -/
theorem walshHadamardInt_def {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) (y : Fin n → ZMod 2) :
    walshHadamardInt f y = ∑ x : Fin n → ZMod 2, zmod2SignInt (f x + dotProduct x y) := rfl

/-- Explicit character-exponent expansion
$W_f(y) = \sum_{x \in F^n} (-1)^{f(x) \oplus \langle x, y \rangle}$. -/
theorem walshHadamard_eq_sum {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) (y : Fin n → ZMod 2) :
    walshHadamard f y = ∑ x : Fin n → ZMod 2, zmod2Sign (f x + dotProduct x y) := by
  rw [walshHadamard_def, fourierTransform_def]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [hypercubeChar_comm, hypercubeChar_def, ← zmod2Sign_add]

/-- Casting `walshHadamardInt f y` to $\mathbb{R}$ gives `walshHadamard f y`. -/
@[simp]
theorem cast_walshHadamardInt {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) (y : Fin n → ZMod 2) :
    ((walshHadamardInt f y : ℤ) : ℝ) = walshHadamard f y := by
  rw [walshHadamardInt_def, walshHadamard_eq_sum, Int.cast_sum]
  exact Finset.sum_congr rfl fun x _ ↦ cast_zmod2SignInt (f x + dotProduct x y)

/-- Parseval's identity for the Walsh–Hadamard transform of any Boolean function:
$\sum_{y \in F^n} W_f(y)^2 = 2^{2n}$. -/
theorem sum_walshHadamard_sq {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) :
    (∑ y : Fin n → ZMod 2, walshHadamard f y ^ 2) = (2 : ℝ) ^ (2 * n) := by
  simp_rw [sq, walshHadamard_def]
  rw [sum_fourierTransform_mul]
  simp_rw [zmod2Sign_mul_self]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Finset.prod_const, Finset.card_fin,
    ZMod.card, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat, two_mul, pow_add]

/-- Identification of `walshHadamard` with `BooleanFunction.walshHadamardZMod2`. -/
theorem walshHadamard_eq_walshHadamardZMod2 {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2)
    (y : Fin n → ZMod 2) :
    walshHadamard f y = BooleanFunction.walshHadamardZMod2 f y := by
  rw [walshHadamard_eq_sum, BooleanFunction.walshHadamardZMod2_def]
  rfl

/-- A Boolean function $b : F^n \to F$ is a *bent function* if its canonical Boolean encoding
`BooleanFunction.zmod2FunEquivBoolFun n b` satisfies `BooleanFunction.IsBentFunction` (equivalently
$W_b(y) = \pm 2^{n/2}$ for all $y \in F^n$). -/
abbrev IsBent {n : ℕ} (b : (Fin n → ZMod 2) → ZMod 2) : Prop :=
  BooleanFunction.IsBentFunction (BooleanFunction.zmod2FunEquivBoolFun n b)

/-- Characterization of bent functions by the absolute value of their Walsh–Hadamard transform:
$|W_b(y)| = 2^{n/2}$ for all $y \in F^n$. -/
theorem isBent_iff_abs_eq {n : ℕ} (b : (Fin n → ZMod 2) → ZMod 2) :
    IsBent b ↔ ∀ y : Fin n → ZMod 2, |walshHadamard b y| = (2 : ℝ) ^ ((n : ℝ) / 2) := by
  dsimp only [IsBent]
  rw [BooleanFunction.isBentFunction_zmod2FunEquivBoolFun_iff]
  simp_rw [walshHadamard_eq_walshHadamardZMod2]

/-- Logical equivalence unfolding `IsBent` into Potapov's sign-value condition
$W_b(y) = \pm 2^{n/2}$ for all $y \in F^n$. -/
theorem isBent_iff {n : ℕ} (b : (Fin n → ZMod 2) → ZMod 2) :
    IsBent b ↔
      ∀ y : Fin n → ZMod 2,
        walshHadamard b y = (2 : ℝ) ^ ((n : ℝ) / 2) ∨
          walshHadamard b y = -(2 : ℝ) ^ ((n : ℝ) / 2) := by
  rw [isBent_iff_abs_eq]
  refine forall_congr' fun y ↦ ?_
  have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) / 2) := by positivity
  exact abs_eq hpos

private theorem two_rpow_half_sq (n : ℕ) :
    ((2 : ℝ) ^ ((n : ℝ) / 2)) ^ 2 = (2 : ℝ) ^ n := by
  have h2 : (0 : ℝ) ≤ 2 := by positivity
  rw [← Real.rpow_natCast ((2 : ℝ) ^ ((n : ℝ) / 2)) 2, ← Real.rpow_mul h2]
  push_cast
  rw [div_mul_cancel₀ _ two_ne_zero, Real.rpow_natCast]

/-- Characterization of bent functions by the squared Walsh–Hadamard transform:
$W_b(y)^2 = 2^n$ for all $y \in F^n$. -/
theorem isBent_iff_sq_eq {n : ℕ} (b : (Fin n → ZMod 2) → ZMod 2) :
    IsBent b ↔ ∀ y : Fin n → ZMod 2, walshHadamard b y ^ 2 = (2 : ℝ) ^ n := by
  rw [isBent_iff]
  refine forall_congr' fun y ↦ ?_
  rw [← two_rpow_half_sq n, sq_eq_sq_iff_eq_or_eq_neg]

/-- Necessary parity condition for bent functions: bent functions $b : F^n \to F$ exist only if
$n$ is even. -/
theorem even_of_isBent {n : ℕ} {b : (Fin n → ZMod 2) → ZMod 2} (hb : IsBent b) : Even n :=
  BooleanFunction.even_of_isBentFunction hb

/-! ### Section 2: Convolution, dual subspaces, and Lemma 1 -/

/-- Convolution $(f * g)(z) = \sum_{x \in F^n} f(x)g(z \oplus x)$ of two real-valued functions on
the Boolean hypercube. -/
def hypercubeConv {n : ℕ} (f g : (Fin n → ZMod 2) → ℝ) (z : Fin n → ZMod 2) : ℝ :=
  ∑ x : Fin n → ZMod 2, f x * g (z + x)

/-- Definitional unfolding of `hypercubeConv`. -/
theorem hypercubeConv_def {n : ℕ} (f g : (Fin n → ZMod 2) → ℝ) (z : Fin n → ZMod 2) :
    hypercubeConv f g z = ∑ x : Fin n → ZMod 2, f x * g (z + x) := rfl

/-- Commutativity of convolution on the Boolean hypercube. -/
theorem hypercubeConv_comm {n : ℕ} (f g : (Fin n → ZMod 2) → ℝ) (z : Fin n → ZMod 2) :
    hypercubeConv f g z = hypercubeConv g f z := by
  simp only [hypercubeConv_def]
  rw [← Equiv.sum_comp (addLeftEquiv z)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  dsimp [addLeftEquiv]
  rw [zmod2_vec_add_cancel_left, mul_comm]

/-- The convolution theorem on the Boolean hypercube:
$\widehat{f * g}(y) = \widehat{f}(y)\widehat{g}(y)$. -/
theorem fourierTransform_hypercubeConv {n : ℕ} (f g : (Fin n → ZMod 2) → ℝ)
    (y : Fin n → ZMod 2) :
    fourierTransform (hypercubeConv f g) y = fourierTransform f y * fourierTransform g y := by
  simp only [fourierTransform_def, hypercubeConv_def]
  calc
    (∑ z : Fin n → ZMod 2,
        (∑ x : Fin n → ZMod 2, f x * g (z + x)) * hypercubeChar y z)
      = ∑ x : Fin n → ZMod 2,
          f x * hypercubeChar y x *
            (∑ z : Fin n → ZMod 2, g (z + x) * hypercubeChar y (z + x)) := by
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        have hz : hypercubeChar y z = hypercubeChar y (z + x) * hypercubeChar y x := by
          rw [← hypercubeChar_add_right, zmod2_vec_add_cancel_right]
        rw [hz]; ring
    _ = ∑ x : Fin n → ZMod 2,
          f x * hypercubeChar y x *
            (∑ u : Fin n → ZMod 2, g u * hypercubeChar y u) := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        congr 1
        exact Equiv.sum_comp (Equiv.addRight x) (fun u ↦ g u * hypercubeChar y u)
    _ = (∑ x : Fin n → ZMod 2, f x * hypercubeChar y x) *
          (∑ u : Fin n → ZMod 2, g u * hypercubeChar y u) := by
        rw [← Finset.sum_mul]

/-- Consequence of the convolution and Fourier inversion theorems:
$2^n (f * g)(z) = \widehat{\widehat{f} \cdot \widehat{g}}(z)$. -/
theorem two_pow_mul_hypercubeConv {n : ℕ} (f g : (Fin n → ZMod 2) → ℝ)
    (z : Fin n → ZMod 2) :
    (2 : ℝ) ^ n * hypercubeConv f g z =
      fourierTransform (fun y ↦ fourierTransform f y * fourierTransform g y) z := by
  simp_rw [← fourierTransform_hypercubeConv, fourierTransform_fourierTransform]

/-- Autocorrelation characterization of a bent function: $b : F^n \to F$ is bent if and only if
$\sum_{x \in F^n} (-1)^{b(x) \oplus b(x \oplus u)} = 2^n \delta_{u, 0}$ for all $u \in F^n$. -/
theorem isBent_iff_sum_zmod2Sign_add {n : ℕ} (b : (Fin n → ZMod 2) → ZMod 2) :
    IsBent b ↔
      ∀ u : Fin n → ZMod 2,
        (∑ x : Fin n → ZMod 2, zmod2Sign (b x + b (x + u))) =
          if u = 0 then (2 : ℝ) ^ n else 0 := by
  rw [isBent_iff_sq_eq]
  have hconv : ∀ u : Fin n → ZMod 2,
      (∑ x : Fin n → ZMod 2, zmod2Sign (b x + b (x + u))) =
        hypercubeConv (fun x ↦ zmod2Sign (b x)) (fun x ↦ zmod2Sign (b x)) u := by
    intro u
    rw [hypercubeConv_def]
    refine Finset.sum_congr rfl fun x _ ↦ by rw [add_comm u x, zmod2Sign_add]
  simp_rw [hconv]
  have hpow_ne : (2 : ℝ) ^ n ≠ 0 := by positivity
  constructor
  · intro hb u
    have h2 := two_pow_mul_hypercubeConv (fun x ↦ zmod2Sign (b x)) (fun x ↦ zmod2Sign (b x)) u
    have hW : (fun y ↦ fourierTransform (fun x ↦ zmod2Sign (b x)) y *
        fourierTransform (fun x ↦ zmod2Sign (b x)) y) = fun _ ↦ (2 : ℝ) ^ n := by
      ext y; rw [← sq, ← walshHadamard_def, hb y]
    rw [hW, fourierTransform_def] at h2
    have hsum : (∑ x : Fin n → ZMod 2, (2 : ℝ) ^ n * hypercubeChar u x) =
        (2 : ℝ) ^ n * (if u = 0 then (2 : ℝ) ^ n else 0) := by
      rw [← Finset.mul_sum, sum_hypercubeChar]
    rw [hsum] at h2
    exact mul_left_cancel₀ hpow_ne h2
  · intro hcorr y
    let F : (Fin n → ZMod 2) → ℝ :=
      fun z ↦ fourierTransform (fun x ↦ zmod2Sign (b x)) z *
        fourierTransform (fun x ↦ zmod2Sign (b x)) z
    have hFF : fourierTransform (fourierTransform F) y = (2 : ℝ) ^ n * (walshHadamard b y ^ 2) := by
      rw [fourierTransform_fourierTransform]; dsimp [F]; rw [walshHadamard_def, sq]
    have hF_eq : fourierTransform F =
        fun u ↦ (2 : ℝ) ^ n * (if u = 0 then (2 : ℝ) ^ n else 0) := by
      ext u; dsimp [F]; rw [← two_pow_mul_hypercubeConv, hcorr u]
    rw [hF_eq, fourierTransform_def] at hFF
    have hRHS : (∑ x : Fin n → ZMod 2,
        (2 : ℝ) ^ n * (if x = 0 then (2 : ℝ) ^ n else 0) * hypercubeChar y x) =
          (2 : ℝ) ^ n * (2 : ℝ) ^ n := by simp
    rw [hRHS] at hFF
    exact mul_left_cancel₀ hpow_ne hFF.symm

/-- Every bent function has vanishing non-trivial autocorrelation sums:
$\sum_{x \in F^n} (-1)^{b(x) \oplus b(x \oplus u)} = 2^n \delta_{u, 0}$. -/
theorem sum_zmod2Sign_add_of_isBent {n : ℕ} {b : (Fin n → ZMod 2) → ZMod 2}
    (hb : IsBent b) (u : Fin n → ZMod 2) :
    (∑ x : Fin n → ZMod 2, zmod2Sign (b x + b (x + u))) =
      if u = 0 then (2 : ℝ) ^ n else 0 :=
  (isBent_iff_sum_zmod2Sign_add b).mp hb u

/-! ### Standard quadratic bent function in every even dimension `2 * m` -/

/-- The standard quadratic bent function
$b(x_0, \dots, x_{2m-1}) = \bigoplus_{i=0}^{m-1} x_{2i} x_{2i+1}$ on $F^{2m}$. -/
def stdQuadBent (m : ℕ) (x : Fin (2 * m) → ZMod 2) : ZMod 2 :=
  ∑ i : Fin m, x ⟨2 * i.val, by omega⟩ * x ⟨2 * i.val + 1, by omega⟩

private def finMulTwoEquiv (m : ℕ) : Fin m × Fin 2 ≃ Fin (2 * m) where
  toFun p := ⟨2 * p.1.val + p.2.val, by omega⟩
  invFun k := (⟨k.val / 2, by omega⟩, ⟨k.val % 2, by omega⟩)
  left_inv p := by ext <;> dsimp <;> omega
  right_inv k := by ext; dsimp; omega

private theorem sum_fin_two_mul {M : Type*} [AddCommMonoid M] (m : ℕ)
    (F : Fin (2 * m) → M) :
    (∑ k : Fin (2 * m), F k) =
      ∑ i : Fin m, (F ⟨2 * i.val, by omega⟩ + F ⟨2 * i.val + 1, by omega⟩) := by
  rw [← Equiv.sum_comp (finMulTwoEquiv m), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ by rw [Fin.sum_univ_two]; rfl

private def pairSwap (m : ℕ) (k : Fin (2 * m)) : Fin (2 * m) :=
  ⟨if k.val % 2 = 0 then k.val + 1 else k.val - 1, by split_ifs <;> omega⟩

private theorem pairSwap_involutive (m : ℕ) (k : Fin (2 * m)) :
    pairSwap m (pairSwap m k) = k := by
  ext; dsimp [pairSwap]; split_ifs <;> omega

private theorem pairSwap_even (m : ℕ) (i : Fin m) :
    pairSwap m ⟨2 * i.val, by omega⟩ = ⟨2 * i.val + 1, by omega⟩ := by
  ext; dsimp [pairSwap]; split_ifs <;> omega

private theorem pairSwap_odd (m : ℕ) (i : Fin m) :
    pairSwap m ⟨2 * i.val + 1, by omega⟩ = ⟨2 * i.val, by omega⟩ := by
  ext; dsimp [pairSwap]; split_ifs <;> omega

private theorem zmod2_quad_diff (x₀ x₁ u₀ u₁ : ZMod 2) :
    x₀ * x₁ + (x₀ + u₀) * (x₁ + u₁) = u₀ * u₁ + (u₁ * x₀ + u₀ * x₁) := by
  fin_cases x₀ <;> fin_cases x₁ <;> fin_cases u₀ <;> fin_cases u₁ <;> rfl

private theorem stdQuadBent_add_translate (m : ℕ) (x u : Fin (2 * m) → ZMod 2) :
    stdQuadBent m x + stdQuadBent m (x + u) =
      stdQuadBent m u + dotProduct (u ∘ pairSwap m) x := by
  rw [dotProduct, sum_fin_two_mul, stdQuadBent, stdQuadBent, stdQuadBent,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp [Function.comp]
  rw [pairSwap_even, pairSwap_odd]
  exact zmod2_quad_diff _ _ _ _

/-- The standard quadratic Boolean function `stdQuadBent m` on $F^{2m}$ is bent for every
$m \in \mathbb{N}$. -/
theorem isBent_stdQuadBent (m : ℕ) : IsBent (stdQuadBent m) := by
  rw [isBent_iff_sum_zmod2Sign_add]
  intro u
  simp_rw [stdQuadBent_add_translate, zmod2Sign_add, ← hypercubeChar_def, ← Finset.mul_sum,
    sum_hypercubeChar]
  by_cases hu : u = 0
  · subst hu
    have hcomp : ((0 : Fin (2 * m) → ZMod 2) ∘ pairSwap m) = 0 := rfl
    have hquad0 : stdQuadBent m 0 = 0 := by simp [stdQuadBent]
    rw [hcomp, hquad0, zmod2Sign_zero, one_mul]
  · have hcomp : u ∘ pairSwap m ≠ 0 := by
      intro h0
      apply hu
      ext k
      simpa [Function.comp, pairSwap_involutive] using congrFun h0 (pairSwap m k)
    simp [hcomp, hu]

/-! ### Section 2: Set indicators, dual subspaces, Eq. (3), and Lemma 1 -/

/-- The real indicator function $\mathbf{1}_S : F^n \to \mathbb{R}$ of a subset
$S \subseteq F^n$. -/
def setIndicator {n : ℕ} (S : Set (Fin n → ZMod 2)) [DecidablePred (· ∈ S)]
    (x : Fin n → ZMod 2) : ℝ :=
  if x ∈ S then 1 else 0

/-- Definitional unfolding of `setIndicator`. -/
theorem setIndicator_def {n : ℕ} (S : Set (Fin n → ZMod 2)) [DecidablePred (· ∈ S)]
    (x : Fin n → ZMod 2) : setIndicator S x = if x ∈ S then 1 else 0 := rfl

/-- `setIndicator S x` evaluates to $1$ when $x \in S$. -/
@[simp]
theorem setIndicator_of_mem {n : ℕ} {S : Set (Fin n → ZMod 2)} [DecidablePred (· ∈ S)]
    {x : Fin n → ZMod 2} (hx : x ∈ S) : setIndicator S x = 1 := by
  rw [setIndicator_def]; split_ifs; rfl

/-- `setIndicator S x` evaluates to $0$ when $x \notin S$. -/
@[simp]
theorem setIndicator_of_notMem {n : ℕ} {S : Set (Fin n → ZMod 2)} [DecidablePred (· ∈ S)]
    {x : Fin n → ZMod 2} (hx : x ∉ S) : setIndicator S x = 0 := by
  rw [setIndicator_def]; split_ifs; rfl

/-- The Fourier transform of the indicator of a linear subspace $\Gamma \subseteq F^n$ is
$|\Gamma| \mathbf{1}_{\Gamma^\perp}$. -/
theorem fourierTransform_setIndicator_subspace {n : ℕ}
    (Γ : Submodule (ZMod 2) (Fin n → ZMod 2)) (y : Fin n → ZMod 2) :
    fourierTransform (setIndicator (Γ : Set (Fin n → ZMod 2))) y =
      ((Fintype.card Γ : ℕ) : ℝ) *
        setIndicator (dualSubspace Γ : Set (Fin n → ZMod 2)) y := by
  have hsum := sum_subspace_hypercubeChar Γ y
  rw [fourierTransform_def]
  have hfilter : (∑ x : Fin n → ZMod 2,
      setIndicator (Γ : Set (Fin n → ZMod 2)) x * hypercubeChar y x) =
        ∑ x : Fin n → ZMod 2 with x ∈ Γ, hypercubeChar y x := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ ↦ by by_cases hx : x ∈ Γ <;> simp [setIndicator, hx]
  rw [hfilter, hsum]
  by_cases hy : y ∈ dualSubspace Γ
  · have hy' : y ∈ (dualSubspace Γ : Set (Fin n → ZMod 2)) := hy
    rw [setIndicator_of_mem hy']; simp [hy]
  · have hy' : y ∉ (dualSubspace Γ : Set (Fin n → ZMod 2)) := hy
    rw [setIndicator_of_notMem hy']; simp [hy]

/-- Lagrange-duality cardinality relation $|\Gamma| \cdot |\Gamma^\perp| = 2^n$ for any linear
subspace $\Gamma \subseteq F^n$. -/
theorem card_mul_card_dualSubspace {n : ℕ} (Γ : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    Fintype.card Γ * Fintype.card (dualSubspace Γ) = 2 ^ n := by
  have h1 := fourierTransform_fourierTransform (setIndicator (Γ : Set (Fin n → ZMod 2))) 0
  have h2 : fourierTransform (fourierTransform (setIndicator (Γ : Set (Fin n → ZMod 2)))) 0 =
      ((Fintype.card Γ : ℕ) : ℝ) *
        (((Fintype.card (dualSubspace Γ) : ℕ) : ℝ) *
          setIndicator (dualSubspace (dualSubspace Γ) : Set (Fin n → ZMod 2)) 0) := by
    have hfun : fourierTransform (setIndicator (Γ : Set (Fin n → ZMod 2))) =
        fun y ↦ ((Fintype.card Γ : ℕ) : ℝ) *
          setIndicator (dualSubspace Γ : Set (Fin n → ZMod 2)) y := by
      ext y; exact fourierTransform_setIndicator_subspace Γ y
    rw [hfun, fourierTransform_smul, fourierTransform_setIndicator_subspace (dualSubspace Γ) 0]
  have h0_Γ : (0 : Fin n → ZMod 2) ∈ (Γ : Set (Fin n → ZMod 2)) := Γ.zero_mem
  have h0_dd : (0 : Fin n → ZMod 2) ∈
      (dualSubspace (dualSubspace Γ) : Set (Fin n → ZMod 2)) :=
    (dualSubspace (dualSubspace Γ)).zero_mem
  rw [setIndicator_of_mem h0_Γ, mul_one] at h1
  rw [setIndicator_of_mem h0_dd, mul_one, h1] at h2
  exact_mod_cast h2.symm

/-- Double-duality theorem $(\Gamma^\perp)^\perp = \Gamma$ for any linear subspace
$\Gamma \subseteq F^n$. -/
@[simp]
theorem dualSubspace_dualSubspace {n : ℕ} (Γ : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    dualSubspace (dualSubspace Γ) = Γ := by
  ext x
  have h1 := fourierTransform_fourierTransform (setIndicator (Γ : Set (Fin n → ZMod 2))) x
  have h2 : fourierTransform (fourierTransform (setIndicator (Γ : Set (Fin n → ZMod 2)))) x =
      ((Fintype.card Γ : ℕ) : ℝ) *
        (((Fintype.card (dualSubspace Γ) : ℕ) : ℝ) *
          setIndicator (dualSubspace (dualSubspace Γ) : Set (Fin n → ZMod 2)) x) := by
    have hfun : fourierTransform (setIndicator (Γ : Set (Fin n → ZMod 2))) =
        fun y ↦ ((Fintype.card Γ : ℕ) : ℝ) *
          setIndicator (dualSubspace Γ : Set (Fin n → ZMod 2)) y := by
      ext y; exact fourierTransform_setIndicator_subspace Γ y
    rw [hfun, fourierTransform_smul, fourierTransform_setIndicator_subspace (dualSubspace Γ) x]
  have hcard : ((Fintype.card Γ : ℕ) : ℝ) * ((Fintype.card (dualSubspace Γ) : ℕ) : ℝ) =
      (2 : ℝ) ^ n := by exact_mod_cast card_mul_card_dualSubspace Γ
  rw [h1, ← mul_assoc, hcard] at h2
  have hpow_ne : (2 : ℝ) ^ n ≠ 0 := by positivity
  have hind := mul_left_cancel₀ hpow_ne h2.symm
  constructor
  · intro hx
    by_contra hxΓ
    have hL : setIndicator (Γ : Set (Fin n → ZMod 2)) x = 0 := setIndicator_of_notMem hxΓ
    have hR : setIndicator (dualSubspace (dualSubspace Γ) : Set (Fin n → ZMod 2)) x = 1 :=
      setIndicator_of_mem hx
    linarith
  · intro hxΓ
    by_contra hx
    have hL : setIndicator (Γ : Set (Fin n → ZMod 2)) x = 1 := setIndicator_of_mem hxΓ
    have hR : setIndicator (dualSubspace (dualSubspace Γ) : Set (Fin n → ZMod 2)) x = 0 :=
      setIndicator_of_notMem hx
    linarith

/-- The Fourier transform of the indicator of the dual subspace $\Gamma^\perp$ is
$|\Gamma^\perp| \mathbf{1}_\Gamma$. -/
theorem fourierTransform_setIndicator_dualSubspace {n : ℕ}
    (Γ : Submodule (ZMod 2) (Fin n → ZMod 2)) (y : Fin n → ZMod 2) :
    fourierTransform (setIndicator (dualSubspace Γ : Set (Fin n → ZMod 2))) y =
      ((Fintype.card (dualSubspace Γ) : ℕ) : ℝ) *
        setIndicator (Γ : Set (Fin n → ZMod 2)) y := by
  have h := fourierTransform_setIndicator_subspace (dualSubspace Γ) y
  have hdd : setIndicator (dualSubspace (dualSubspace Γ) : Set (Fin n → ZMod 2)) y =
      setIndicator (Γ : Set (Fin n → ZMod 2)) y := by
    by_cases hy : y ∈ Γ
    · have hy_dd : y ∈ (dualSubspace (dualSubspace Γ) : Set (Fin n → ZMod 2)) := by
        simpa [dualSubspace_dualSubspace] using hy
      rw [setIndicator_of_mem hy_dd, setIndicator_of_mem hy]
    · have hy_dd : y ∉ (dualSubspace (dualSubspace Γ) : Set (Fin n → ZMod 2)) := by
        simpa [dualSubspace_dualSubspace] using hy
      rw [setIndicator_of_notMem hy_dd, setIndicator_of_notMem hy]
  rw [h, hdd]

/-- The cardinality of a linear subspace $\Gamma \subseteq (\mathbb{Z}/2\mathbb{Z})^n$ equals
$2^{\dim \Gamma}$. -/
theorem card_subspace_eq_two_pow_finrank {n : ℕ}
    (Γ : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    Fintype.card Γ = 2 ^ Module.finrank (ZMod 2) Γ := by
  simpa [Nat.card_eq_fintype_card, ZMod.card] using
    Module.card_eq_pow_finrank (K := ZMod 2) (V := Γ)

/-- Convolution of a real function $f$ with the dual-subspace indicator $\mathbf{1}_{\Gamma^\perp}$:
$(f * \mathbf{1}_{\Gamma^\perp})(z) = |\Gamma|^{-1} \widehat{\widehat{f} \cdot
\mathbf{1}_\Gamma}(z)$. -/
theorem hypercubeConv_setIndicator_dualSubspace {n : ℕ}
    (Γ : Submodule (ZMod 2) (Fin n → ZMod 2))
    (f : (Fin n → ZMod 2) → ℝ) (z : Fin n → ZMod 2) :
    hypercubeConv f (setIndicator (dualSubspace Γ : Set (Fin n → ZMod 2))) z =
      ((Fintype.card Γ : ℕ) : ℝ)⁻¹ *
        fourierTransform (fun y ↦ fourierTransform f y *
          setIndicator (Γ : Set (Fin n → ZMod 2)) y) z := by
  have h2 := two_pow_mul_hypercubeConv f
    (setIndicator (dualSubspace Γ : Set (Fin n → ZMod 2))) z
  have hF : (fun y ↦ fourierTransform f y *
      fourierTransform (setIndicator (dualSubspace Γ : Set (Fin n → ZMod 2))) y) =
        fun y ↦ ((Fintype.card (dualSubspace Γ) : ℕ) : ℝ) *
          (fourierTransform f y * setIndicator (Γ : Set (Fin n → ZMod 2)) y) := by
    ext y; rw [fourierTransform_setIndicator_dualSubspace Γ y]; ring
  rw [hF, fourierTransform_smul] at h2
  have hcard : (2 : ℝ) ^ n =
      ((Fintype.card Γ : ℕ) : ℝ) * ((Fintype.card (dualSubspace Γ) : ℕ) : ℝ) := by
    exact_mod_cast (card_mul_card_dualSubspace Γ).symm
  have hcard_dual_ne : ((Fintype.card (dualSubspace Γ) : ℕ) : ℝ) ≠ 0 := by positivity
  have hcard_Γ_ne : ((Fintype.card Γ : ℕ) : ℝ) ≠ 0 := by positivity
  have hcancel : ((Fintype.card Γ : ℕ) : ℝ) *
      hypercubeConv f (setIndicator (dualSubspace Γ : Set (Fin n → ZMod 2))) z =
        fourierTransform (fun y ↦ fourierTransform f y *
          setIndicator (Γ : Set (Fin n → ZMod 2)) y) z := by
    refine mul_right_cancel₀ hcard_dual_ne ?_
    calc
      ((Fintype.card Γ : ℕ) : ℝ) *
          hypercubeConv f (setIndicator (dualSubspace Γ : Set (Fin n → ZMod 2))) z *
            ((Fintype.card (dualSubspace Γ) : ℕ) : ℝ)
        = (2 : ℝ) ^ n *
            hypercubeConv f (setIndicator (dualSubspace Γ : Set (Fin n → ZMod 2))) z := by
          rw [hcard]; ring
      _ = fourierTransform (fun y ↦ fourierTransform f y *
            setIndicator (Γ : Set (Fin n → ZMod 2)) y) z *
              ((Fintype.card (dualSubspace Γ) : ℕ) : ℝ) := by
          rw [h2, mul_comm]
  rw [← hcancel, inv_mul_cancel_left₀ hcard_Γ_ne]

/-- Dimension-power form of the convolution-indicator identity:
$f * \mathbf{1}_{\Gamma^\perp} = 2^{-\dim \Gamma} \widehat{\widehat{f} \cdot \mathbf{1}_\Gamma}$. -/
theorem hypercubeConv_setIndicator_dualSubspace_finrank {n : ℕ}
    (Γ : Submodule (ZMod 2) (Fin n → ZMod 2))
    (f : (Fin n → ZMod 2) → ℝ) (z : Fin n → ZMod 2) :
    hypercubeConv f (setIndicator (dualSubspace Γ : Set (Fin n → ZMod 2))) z =
      (2 : ℝ) ^ (-(Module.finrank (ZMod 2) Γ : ℝ)) *
        fourierTransform (fun y ↦ fourierTransform f y *
          setIndicator (Γ : Set (Fin n → ZMod 2)) y) z := by
  rw [hypercubeConv_setIndicator_dualSubspace Γ f z, card_subspace_eq_two_pow_finrank]
  congr 1
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.rpow_neg (by positivity), Real.rpow_natCast]

/-- Convolving $(-1)^f$ with $\mathbf{1}_{\Gamma^\perp}$ at $z$ computes the signed sum over the
coset $z \oplus \Gamma^\perp$ indexed by $x \in F^n$ with $x \oplus z \in \Gamma^\perp$. -/
theorem hypercubeConv_zmod2Sign_setIndicator_dualSubspace {n : ℕ}
    (Γ : Submodule (ZMod 2) (Fin n → ZMod 2))
    (f : (Fin n → ZMod 2) → ZMod 2) (z : Fin n → ZMod 2) :
    hypercubeConv (fun x ↦ zmod2Sign (f x))
        (setIndicator (dualSubspace Γ : Set (Fin n → ZMod 2))) z =
      ∑ x : Fin n → ZMod 2 with x + z ∈ dualSubspace Γ, zmod2Sign (f x) := by
  rw [hypercubeConv_def, Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [add_comm z x]
  by_cases hx : x + z ∈ dualSubspace Γ
  · have hx' : x + z ∈ (dualSubspace Γ : Set (Fin n → ZMod 2)) := hx
    rw [setIndicator_of_mem hx', mul_one]; simp [hx]
  · have hx' : x + z ∉ (dualSubspace Γ : Set (Fin n → ZMod 2)) := hx
    rw [setIndicator_of_notMem hx', mul_zero]; simp [hx]

/-- Convolving $(-1)^f$ with $\mathbf{1}_{\Gamma^\perp}$ at $z$ equals the coset sum
$\sum_{u \in \Gamma^\perp} (-1)^{f(z \oplus u)}$. -/
theorem hypercubeConv_zmod2Sign_eq_sum_coset_dualSubspace {n : ℕ}
    (Γ : Submodule (ZMod 2) (Fin n → ZMod 2))
    (f : (Fin n → ZMod 2) → ZMod 2) (z : Fin n → ZMod 2) :
    hypercubeConv (fun x ↦ zmod2Sign (f x))
        (setIndicator (dualSubspace Γ : Set (Fin n → ZMod 2))) z =
      ∑ u : Fin n → ZMod 2 with u ∈ dualSubspace Γ, zmod2Sign (f (z + u)) := by
  rw [hypercubeConv_def, Finset.sum_filter, ← Equiv.sum_comp (addLeftEquiv z)]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  dsimp [addLeftEquiv]
  rw [zmod2_vec_add_cancel_left]
  by_cases hu : u ∈ dualSubspace Γ
  · have hu' : u ∈ (dualSubspace Γ : Set (Fin n → ZMod 2)) := hu
    rw [setIndicator_of_mem hu', mul_one]; simp [hu]
  · have hu' : u ∉ (dualSubspace Γ : Set (Fin n → ZMod 2)) := hu
    rw [setIndicator_of_notMem hu', mul_zero]; simp [hu]

/-- For any Boolean functions $f, g : F^n \to F$ and any linear subspace $\Gamma \subseteq F^n$,
if the Walsh–Hadamard transforms $W_f$ and $W_g$ agree on $\Gamma$, then the signed coset sums
$\sum_{x \in z \oplus \Gamma^\perp} (-1)^{f(x)}$ and
$\sum_{x \in z \oplus \Gamma^\perp} (-1)^{g(x)}$ are equal for every $z \in F^n$. -/
theorem sum_coset_dualSubspace_eq_of_walshHadamard_eqOn {n : ℕ}
    (Γ : Submodule (ZMod 2) (Fin n → ZMod 2))
    {f g : (Fin n → ZMod 2) → ZMod 2}
    (hW : ∀ y ∈ Γ, walshHadamard f y = walshHadamard g y) (z : Fin n → ZMod 2) :
    (∑ u : Fin n → ZMod 2 with u ∈ dualSubspace Γ, zmod2Sign (f (z + u))) =
      ∑ u : Fin n → ZMod 2 with u ∈ dualSubspace Γ, zmod2Sign (g (z + u)) := by
  rw [← hypercubeConv_zmod2Sign_eq_sum_coset_dualSubspace Γ f z,
    ← hypercubeConv_zmod2Sign_eq_sum_coset_dualSubspace Γ g z,
    hypercubeConv_setIndicator_dualSubspace Γ (fun x ↦ zmod2Sign (f x)) z,
    hypercubeConv_setIndicator_dualSubspace Γ (fun x ↦ zmod2Sign (g x)) z]
  congr 2
  ext y
  by_cases hy : y ∈ Γ
  · have hWy := hW y hy
    rw [walshHadamard_def, walshHadamard_def] at hWy
    rw [hWy]
  · rw [setIndicator_of_notMem hy, mul_zero, mul_zero]

/-- Two Boolean functions $f, g : F^n \to F$ have the same Walsh–Hadamard transform on a linear
subspace $\Gamma \subseteq F^n$ if and only if their signed sums over every coset
$z \oplus \Gamma^\perp$ agree. -/
theorem walshHadamard_eqOn_iff_forall_sum_coset_dualSubspace_eq {n : ℕ}
    (Γ : Submodule (ZMod 2) (Fin n → ZMod 2))
    (f g : (Fin n → ZMod 2) → ZMod 2) :
    (∀ y ∈ Γ, walshHadamard f y = walshHadamard g y) ↔
      ∀ z : Fin n → ZMod 2,
        (∑ u : Fin n → ZMod 2 with u ∈ dualSubspace Γ, zmod2Sign (f (z + u))) =
          ∑ u : Fin n → ZMod 2 with u ∈ dualSubspace Γ, zmod2Sign (g (z + u)) := by
  refine ⟨fun hW z ↦ sum_coset_dualSubspace_eq_of_walshHadamard_eqOn Γ hW z, fun hcoset y hy ↦ ?_⟩
  have hconv : hypercubeConv (fun x ↦ zmod2Sign (f x))
      (setIndicator (dualSubspace Γ : Set (Fin n → ZMod 2))) =
        hypercubeConv (fun x ↦ zmod2Sign (g x))
          (setIndicator (dualSubspace Γ : Set (Fin n → ZMod 2))) := by
    ext z
    rw [hypercubeConv_zmod2Sign_eq_sum_coset_dualSubspace Γ f z,
      hypercubeConv_zmod2Sign_eq_sum_coset_dualSubspace Γ g z, hcoset z]
  have hFT := congrFun (congrArg fourierTransform hconv) y
  rw [fourierTransform_hypercubeConv, fourierTransform_hypercubeConv,
    fourierTransform_setIndicator_dualSubspace Γ y, setIndicator_of_mem hy, mul_one,
    ← walshHadamard_def, ← walshHadamard_def] at hFT
  have hcard_ne : ((Fintype.card (dualSubspace Γ) : ℕ) : ℝ) ≠ 0 := by positivity
  exact mul_right_cancel₀ hcard_ne hFT

/-! ### Section 2: Extended affine invariance (Proposition 1) and equivalence classes -/

/-- A map $A : F^n \to F^n$ is a *non-degenerate affine transformation* if $A(x) = L(x) \oplus c$
for a linear equivalence $L : F^n \simeq_{F} F^n$ and a translation vector $c \in F^n$. -/
def IsNondegenerateAffine {n : ℕ} (A : (Fin n → ZMod 2) → (Fin n → ZMod 2)) : Prop :=
  ∃ (L : (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2)) (c : Fin n → ZMod 2),
    ∀ x, A x = L x + c

/-- Definitional unfolding of `IsNondegenerateAffine`. -/
theorem isNondegenerateAffine_def {n : ℕ} (A : (Fin n → ZMod 2) → (Fin n → ZMod 2)) :
    IsNondegenerateAffine A =
      (∃ (L : (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2)) (c : Fin n → ZMod 2),
        ∀ x, A x = L x + c) := rfl

/-- Logical equivalence unfolding `IsNondegenerateAffine`. -/
@[simp, grind =]
theorem isNondegenerateAffine_iff {n : ℕ} (A : (Fin n → ZMod 2) → (Fin n → ZMod 2)) :
    IsNondegenerateAffine A ↔
      ∃ (L : (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2)) (c : Fin n → ZMod 2),
        ∀ x, A x = L x + c := Iff.rfl

/-- A Boolean function $\ell : F^n \to F$ is an *affine Boolean function* if
$\ell(x) = \langle a, x \rangle \oplus d$ for some $a \in F^n$ and $d \in F$. -/
def IsAffineBoolFun {n : ℕ} (ℓ : (Fin n → ZMod 2) → ZMod 2) : Prop :=
  ∃ (a : Fin n → ZMod 2) (d : ZMod 2), ∀ x, ℓ x = dotProduct a x + d

/-- Definitional unfolding of `IsAffineBoolFun`. -/
theorem isAffineBoolFun_def {n : ℕ} (ℓ : (Fin n → ZMod 2) → ZMod 2) :
    IsAffineBoolFun ℓ =
      (∃ (a : Fin n → ZMod 2) (d : ZMod 2), ∀ x, ℓ x = dotProduct a x + d) := rfl

/-- Logical equivalence unfolding `IsAffineBoolFun`. -/
@[simp, grind =]
theorem isAffineBoolFun_iff {n : ℕ} (ℓ : (Fin n → ZMod 2) → ZMod 2) :
    IsAffineBoolFun ℓ ↔
      ∃ (a : Fin n → ZMod 2) (d : ZMod 2), ∀ x, ℓ x = dotProduct a x + d := Iff.rfl

private theorem dotProduct_linearEquiv_eq {n : ℕ}
    (L : (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2))
    (a x : Fin n → ZMod 2) :
    dotProduct a (L x) = dotProduct (fun i ↦ dotProduct a (L (Pi.single i 1))) x := by
  have hx : x = ∑ i : Fin n, x i • Pi.single i (1 : ZMod 2) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hx]
  rw [map_sum, dotProduct_sum]
  simp only [dotProduct, map_smul, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private theorem isNondegenerateAffine_id (n : ℕ) :
    IsNondegenerateAffine (id : (Fin n → ZMod 2) → (Fin n → ZMod 2)) :=
  ⟨LinearEquiv.refl (ZMod 2) (Fin n → ZMod 2), 0, fun x ↦ (add_zero x).symm⟩

private theorem isNondegenerateAffine_comp {n : ℕ}
    {A₁ A₂ : (Fin n → ZMod 2) → (Fin n → ZMod 2)}
    (hA₁ : IsNondegenerateAffine A₁) (hA₂ : IsNondegenerateAffine A₂) :
    IsNondegenerateAffine (fun x ↦ A₁ (A₂ x)) := by
  rcases hA₁ with ⟨L₁, c₁, hA₁⟩
  rcases hA₂ with ⟨L₂, c₂, hA₂⟩
  refine ⟨L₂.trans L₁, L₁ c₂ + c₁, fun x ↦ ?_⟩
  dsimp only
  rw [hA₁, hA₂, map_add, LinearEquiv.trans_apply, add_assoc]

private theorem isAffineBoolFun_zero (n : ℕ) :
    IsAffineBoolFun (fun _ : Fin n → ZMod 2 ↦ (0 : ZMod 2)) :=
  ⟨0, 0, fun x ↦ by simp⟩

private theorem isAffineBoolFun_add {n : ℕ}
    {ℓ₁ ℓ₂ : (Fin n → ZMod 2) → ZMod 2}
    (h₁ : IsAffineBoolFun ℓ₁) (h₂ : IsAffineBoolFun ℓ₂) :
    IsAffineBoolFun (fun x ↦ ℓ₁ x + ℓ₂ x) := by
  rcases h₁ with ⟨a₁, d₁, h₁⟩
  rcases h₂ with ⟨a₂, d₂, h₂⟩
  refine ⟨a₁ + a₂, d₁ + d₂, fun x ↦ ?_⟩
  dsimp only
  rw [h₁, h₂, add_dotProduct]; ring

private theorem isAffineBoolFun_comp_affine {n : ℕ}
    {ℓ : (Fin n → ZMod 2) → ZMod 2} {A : (Fin n → ZMod 2) → (Fin n → ZMod 2)}
    (hℓ : IsAffineBoolFun ℓ) (hA : IsNondegenerateAffine A) :
    IsAffineBoolFun (fun x ↦ ℓ (A x)) := by
  rcases hℓ with ⟨a, d, hℓ⟩
  rcases hA with ⟨L, c, hA⟩
  refine ⟨fun i ↦ dotProduct a (L (Pi.single i 1)), dotProduct a c + d, fun x ↦ ?_⟩
  dsimp only
  rw [hℓ, hA, dotProduct_add, dotProduct_linearEquiv_eq, add_assoc]

/-- If $f : F^n \to F$ is a bent function, $A : F^n \to F^n$ is a non-degenerate affine
transformation, and $\ell : F^n \to F$ is an affine Boolean function, then
$g(x) = f(A(x)) \oplus \ell(x)$ is a bent function. -/
theorem isBent_comp_affine_add {n : ℕ}
    {f : (Fin n → ZMod 2) → ZMod 2}
    {A : (Fin n → ZMod 2) → (Fin n → ZMod 2)}
    {ℓ : (Fin n → ZMod 2) → ZMod 2}
    (hf : IsBent f) (hA : IsNondegenerateAffine A) (hℓ : IsAffineBoolFun ℓ) :
    IsBent (fun x ↦ f (A x) + ℓ x) := by
  rcases hA with ⟨L, c, hA⟩
  rcases hℓ with ⟨a, d, hℓ⟩
  rw [isBent_iff_sum_zmod2Sign_add]
  intro u
  have h_diff : ∀ x : Fin n → ZMod 2,
      (f (A x) + ℓ x) + (f (A (x + u)) + ℓ (x + u)) =
        dotProduct a u + (f (L x + c) + f ((L x + c) + L u)) := by
    intro x
    have h1 : A (x + u) = (L x + c) + L u := by rw [hA (x + u), map_add]; abel
    have h2 : ℓ x + ℓ (x + u) = dotProduct a u := by
      rw [hℓ x, hℓ (x + u), dotProduct_add]
      have h_rearrangement :
          (dotProduct a x + d) + (dotProduct a x + dotProduct a u + d) =
            (dotProduct a x + dotProduct a x) + (d + d) + dotProduct a u := by abel
      rw [h_rearrangement, zmod2_add_self, zmod2_add_self, add_zero, zero_add]
    have h3 : (f (A x) + ℓ x) + (f (A (x + u)) + ℓ (x + u)) =
        (ℓ x + ℓ (x + u)) + (f (A x) + f (A (x + u))) := by abel
    rw [h3, h2, hA x, h1]
  simp_rw [h_diff, zmod2Sign_add, ← Finset.mul_sum]
  let e : (Fin n → ZMod 2) ≃ (Fin n → ZMod 2) := L.toEquiv.trans (Equiv.addRight c)
  have he : (∑ x : Fin n → ZMod 2, zmod2Sign (f (L x + c)) * zmod2Sign (f (L x + c + L u))) =
      ∑ w : Fin n → ZMod 2, zmod2Sign (f w + f (w + L u)) := by
    simp_rw [zmod2Sign_add]
    exact Equiv.sum_comp e (fun w ↦ zmod2Sign (f w) * zmod2Sign (f (w + L u)))
  rw [he, sum_zmod2Sign_add_of_isBent hf (L u)]
  by_cases hu : u = 0
  · subst hu; simp
  · have hLu : L u ≠ 0 := fun h0 ↦ hu (L.injective (by simpa using h0))
    simp [hLu, hu]

/-- Extended affine equivalence of Boolean functions: $f$ and $g$ are equivalent if
$g(x) = f(A(x)) \oplus \ell(x)$ for some non-degenerate affine transformation $A : F^n \to F^n$
and some affine Boolean function $\ell : F^n \to F$. -/
def IsBentEquivalent {n : ℕ} (f g : (Fin n → ZMod 2) → ZMod 2) : Prop :=
  ∃ A ℓ, IsNondegenerateAffine A ∧ IsAffineBoolFun ℓ ∧ g = fun x ↦ f (A x) + ℓ x

/-- Definitional unfolding of `IsBentEquivalent`. -/
theorem isBentEquivalent_def {n : ℕ} (f g : (Fin n → ZMod 2) → ZMod 2) :
    IsBentEquivalent f g =
      (∃ A ℓ, IsNondegenerateAffine A ∧ IsAffineBoolFun ℓ ∧ g = fun x ↦ f (A x) + ℓ x) := rfl

/-- Logical equivalence unfolding `IsBentEquivalent`. -/
@[simp, grind =]
theorem isBentEquivalent_iff {n : ℕ} (f g : (Fin n → ZMod 2) → ZMod 2) :
    IsBentEquivalent f g ↔
      ∃ A ℓ, IsNondegenerateAffine A ∧ IsAffineBoolFun ℓ ∧ g = fun x ↦ f (A x) + ℓ x := Iff.rfl

/-- Reflexivity of extended affine equivalence `IsBentEquivalent`. -/
theorem isBentEquivalent_refl {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) :
    IsBentEquivalent f f :=
  ⟨id, fun _ ↦ 0, isNondegenerateAffine_id n, isAffineBoolFun_zero n, by ext x; simp⟩

/-- Symmetry of extended affine equivalence `IsBentEquivalent`. -/
theorem isBentEquivalent_symm {n : ℕ} {f g : (Fin n → ZMod 2) → ZMod 2}
    (h : IsBentEquivalent f g) : IsBentEquivalent g f := by
  rcases h with ⟨A, ℓ, ⟨L, c, hA⟩, hℓ, rfl⟩
  let A_inv : (Fin n → ZMod 2) → (Fin n → ZMod 2) := fun x ↦ L.symm x + L.symm c
  have hA_inv : IsNondegenerateAffine A_inv := ⟨L.symm, L.symm c, fun _ ↦ rfl⟩
  refine ⟨A_inv, fun x ↦ ℓ (A_inv x), hA_inv, isAffineBoolFun_comp_affine hℓ hA_inv, ?_⟩
  ext x
  dsimp [A_inv]
  have hAA : A (L.symm x + L.symm c) = x := by
    rw [hA, map_add, L.apply_symm_apply, L.apply_symm_apply, zmod2_vec_add_cancel_right]
  rw [hAA, add_assoc, zmod2_add_self, add_zero]

/-- Transitivity of extended affine equivalence `IsBentEquivalent`. -/
theorem isBentEquivalent_trans {n : ℕ} {f g h : (Fin n → ZMod 2) → ZMod 2}
    (hfg : IsBentEquivalent f g) (hgh : IsBentEquivalent g h) :
    IsBentEquivalent f h := by
  rcases hfg with ⟨A₁, ℓ₁, hA₁, hℓ₁, rfl⟩
  rcases hgh with ⟨A₂, ℓ₂, hA₂, hℓ₂, rfl⟩
  refine ⟨fun x ↦ A₁ (A₂ x), fun x ↦ ℓ₁ (A₂ x) + ℓ₂ x,
    isNondegenerateAffine_comp hA₁ hA₂,
    isAffineBoolFun_add (isAffineBoolFun_comp_affine hℓ₁ hA₂) hℓ₂, by ext x; simp [add_assoc]⟩

/-- Extended affine equivalence preserves the bent property. -/
theorem isBent_of_isBentEquivalent {n : ℕ} {f g : (Fin n → ZMod 2) → ZMod 2}
    (hf : IsBent f) (hfg : IsBentEquivalent f g) : IsBent g := by
  rcases hfg with ⟨A, ℓ, hA, hℓ, rfl⟩
  exact isBent_comp_affine_add hf hA hℓ

/-- The finite equivalence class of a Boolean function $f : F^n \to F$ under extended affine
equivalence `IsBentEquivalent`. -/
noncomputable def bentEquivClass {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) :
    Finset ((Fin n → ZMod 2) → ZMod 2) :=
  have := Classical.decPred (IsBentEquivalent f)
  Finset.univ.filter (IsBentEquivalent f)

/-- Membership in `bentEquivClass f` is equivalent to `IsBentEquivalent f g`. -/
@[simp, grind =]
theorem mem_bentEquivClass {n : ℕ} {f g : (Fin n → ZMod 2) → ZMod 2} :
    g ∈ bentEquivClass f ↔ IsBentEquivalent f g := by simp [bentEquivClass]

/-- The cardinality of the extended affine equivalence class of any $n$-ary Boolean function is at
most $2^{n^2 + 2n + 1}$. -/
theorem card_bentEquivClass_le {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) :
    (bentEquivClass f).card ≤ 2 ^ (n ^ 2 + 2 * n + 1) := by
  classical
  let Param := (Fin n → Fin n → ZMod 2) × (Fin n → ZMod 2) × (Fin n → ZMod 2) × ZMod 2
  let Φ : Param → ((Fin n → ZMod 2) → ZMod 2) :=
    fun p x ↦ f ((fun i ↦ ∑ j : Fin n, p.1 i j * x j) + p.2.1) + (dotProduct p.2.2.1 x + p.2.2.2)
  have hsub : bentEquivClass f ⊆ Finset.univ.image Φ := by
    intro g hg
    rw [mem_bentEquivClass] at hg
    rcases hg with ⟨A, ℓ, ⟨L, c, hA⟩, ⟨a, d, hℓ⟩, rfl⟩
    rw [Finset.mem_image]
    refine ⟨(fun i j ↦ L (Pi.single j 1) i, c, a, d), Finset.mem_univ _, ?_⟩
    ext x
    dsimp [Φ]
    rw [hA, hℓ]
    have hL_eq : (fun i ↦ ∑ j : Fin n, L (Pi.single j 1) i * x j) = L x := by
      have hx : x = ∑ j : Fin n, x j • Pi.single j (1 : ZMod 2) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      ext i
      conv_rhs => rw [hx, map_sum, Finset.sum_apply]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [mul_comm]
    rw [hL_eq]
  have hcard_param : Fintype.card Param = 2 ^ (n ^ 2 + 2 * n + 1) := by
    dsimp [Param]
    simp only [Fintype.card_prod, Fintype.card_pi, Finset.prod_const, Finset.card_fin, ZMod.card]
    calc
      (2 ^ n) ^ n * (2 ^ n * (2 ^ n * 2))
        = 2 ^ (n ^ 2) * 2 ^ n * 2 ^ n * 2 ^ 1 := by rw [← pow_mul, ← sq]; ring
      _ = 2 ^ (n ^ 2 + 2 * n + 1) := by rw [← pow_add, ← pow_add, ← pow_add]; congr 1; ring
  calc
    (bentEquivClass f).card ≤ (Finset.univ.image Φ).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset Param).card := Finset.card_image_le
    _ = 2 ^ (n ^ 2 + 2 * n + 1) := by rw [Finset.card_univ, hcard_param]

end Papers.arxiv_2107_14583
