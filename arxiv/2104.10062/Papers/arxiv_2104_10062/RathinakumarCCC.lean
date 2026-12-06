module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Palash Sarkar, Sudhan Majhi, Zilong Liu,
   "Pseudo-Boolean Functions for Optimal Z-Complementary Code Sets with Flexible Lengths",
   arXiv:2104.10062 (v1), https://arxiv.org/abs/2104.10062. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_10062.Correlation
public import Papers.arxiv_2104_10062.GeneralizedBoolean
public import PaperLib.InformationTheory.Coding.ComplementaryCode.MultivariablePhase
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sum

/-!
# Complex Sequences of Generalized Boolean Functions and Lemma 1 (CCC Construction)

Formalizes the complex root-of-unity sequence map $\psi(f)$ on generalized Boolean functions,
the complementary code families $C_t$ (Equation (6)) and $\bar{C}_t$ (Equation (7)), the
path-after-vertex-deletion condition on the graph $G(f)$, and Lemma 1 (the Rathinakumar–Chaturvedi
$(2^{k+1}, 2^{k+1}, 2^m)\text{-CCC}$ construction) from Section II-A of Palash Sarkar,
Sudhan Majhi, and Zilong Liu, *"Pseudo-Boolean Functions for Optimal Z-Complementary Code Sets
with Flexible Lengths"* (`arXiv:2104.10062v1`).

## Main declarations

- `Papers.arxiv_2104_10062.omegaReal`, `Papers.arxiv_2104_10062.omegaZMod`: complex
  root-of-unity phase map $\omega_q^x = \exp(2\pi i x / q)$ for real and $\mathbb{Z}_q$ exponents,
  agreeing with `PaperLib.InformationTheory.rootOfUnity` for $q > 0$ (`omegaZMod_eq_rootOfUnity`).
- `Papers.arxiv_2104_10062.psiGBF`, `Papers.arxiv_2104_10062.psiGBFCode`: complex sequence
  $\psi(f) = (\omega_q^{f_0}, \dots, \omega_q^{f_{2^m-1}})$ and code map $\psi(\mathcal{C})$
  (Section II-A, lines 334–342).
- `Papers.arxiv_2104_10062.gbfCtFunc`, `Papers.arxiv_2104_10062.gbfCtBarFunc`,
  `Papers.arxiv_2104_10062.codeCt`, `Papers.arxiv_2104_10062.codeCtBar`: constituent GBFs
  $f^{\mathbf{d}, \mathbf{t}, d}$ and $g^{\mathbf{d}, \mathbf{t}, d}$ and codes $C_t$ (Equation (6))
  and $\bar{C}_t$ (Equation (7)).
- `Papers.arxiv_2104_10062.PathAfterDeletionData`: Lemma 1 hypothesis structure certifying that
  $f : \mathbb{Z}_2^m \to \mathbb{Z}_q$ is a second-order GBF whose graph $G(f)$, after deleting
  $k$ vertices $x_{j_0}, \dots, x_{j_{k-1}}$, reduces to a path with edge weights $q/2$ and end
  vertex $\gamma$.
- `Papers.arxiv_2104_10062.codeCrossCorr_psiGBFCode_codeCt_zero`,
  `Papers.arxiv_2104_10062.codeCrossCorr_psiGBFCode_codeCt_ne_zero`,
  `Papers.arxiv_2104_10062.codeCrossCorr_conj_psiGBFCode_codeCtBar`,
  `Papers.arxiv_2104_10062.codeCrossCorr_psiGBFCode_codeCt_conj_codeCtBar`: auto- and
  cross-correlation evaluations of $\psi(C_t)$ and $\psi^*(\bar{C}_t)$ (including Equations (19)
  and (24) used in Theorem 1).
- `Papers.arxiv_2104_10062.lemma1_ccc`: Lemma 1 showing that
  $\{\psi(C_t), \psi^*(\bar{C}_t) : 0 \le t < 2^k\}$ forms a $(2^{k+1}, 2^{k+1}, 2^m)\text{-CCC}$.
-/

public section

namespace Papers.arxiv_2104_10062

open scoped BigOperators

/-! ### Complex Roots of Unity $\omega_q^x = \exp(2\pi i x / q)$ -/

/-- Complex exponential phase $\omega_q^x = \exp(2\pi i x / q)$ for real exponent $x \in \mathbb{R}$
and modulus $q \in \mathbb{N}$ (Section II-A, line 335; Section III, Equation (11)). -/
noncomputable def omegaReal (q : ℕ) (x : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) / (q : ℂ))

lemma omegaReal_def (q : ℕ) (x : ℝ) :
    omegaReal q x = Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) / (q : ℂ)) := by
  rw [omegaReal]

/-- Complex root of unity $\omega_q^a = \exp(2\pi i a / q)$ for $a \in \mathbb{Z}_q$ (Section II-A,
line 335). -/
noncomputable def omegaZMod (q : ℕ) (a : ZMod q) : ℂ :=
  omegaReal q (a.val : ℝ)

lemma omegaZMod_def (q : ℕ) (a : ZMod q) :
    omegaZMod q a = omegaReal q (a.val : ℝ) := by
  rw [omegaZMod]

/-- For $q > 0$, `omegaZMod q` agrees with `PaperLib.InformationTheory.rootOfUnity q`. -/
theorem omegaZMod_eq_rootOfUnity {q : ℕ} (hq : 0 < q) (a : ZMod q) :
    omegaZMod q a = PaperLib.InformationTheory.rootOfUnity q hq a := by
  have : NeZero q := ⟨Nat.ne_of_gt hq⟩
  have hcast : ((a.val : ℤ) : ZMod q) = a := by simp
  conv_rhs => rw [← hcast, PaperLib.InformationTheory.rootOfUnity_intCast hq (a.val : ℤ)]
  rw [omegaZMod, omegaReal]
  simp only [Complex.ofReal_natCast, Int.cast_natCast]

@[simp]
lemma omegaReal_zero (q : ℕ) : omegaReal q 0 = 1 := by simp [omegaReal]

lemma omegaReal_add (q : ℕ) (x y : ℝ) :
    omegaReal q (x + y) = omegaReal q x * omegaReal q y := by
  unfold omegaReal; rw [← Complex.exp_add]; congr 1; push_cast; ring

lemma omegaReal_sub (q : ℕ) (x y : ℝ) :
    omegaReal q (x - y) = omegaReal q x * omegaReal q (-y) := by
  rw [sub_eq_add_neg, omegaReal_add]

lemma star_omegaReal (q : ℕ) (x : ℝ) :
    star (omegaReal q x) = omegaReal q (-x) := by
  unfold omegaReal
  change (starRingEnd ℂ) (Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) / (q : ℂ))) = _
  rw [← Complex.exp_conj]; congr 1
  simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
    Complex.conj_natCast, Complex.ofReal_neg]
  ring

lemma omegaReal_mul_star (q : ℕ) (x y : ℝ) :
    omegaReal q x * star (omegaReal q y) = omegaReal q (x - y) := by
  rw [star_omegaReal, ← omegaReal_sub]

lemma omegaReal_mul_star_self (q : ℕ) (x : ℝ) :
    omegaReal q x * star (omegaReal q x) = 1 := by
  rw [omegaReal_mul_star, sub_self, omegaReal_zero]

lemma omegaReal_add_int_mul {q : ℕ} (hq : 0 < q) (x : ℝ) (k : ℤ) :
    omegaReal q (x + (k : ℝ) * (q : ℝ)) = omegaReal q x := by
  unfold omegaReal
  have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hq)
  have hsplit :
      2 * Real.pi * Complex.I * ((x + (k : ℝ) * (q : ℝ) : ℝ) : ℂ) / (q : ℂ) =
        2 * Real.pi * Complex.I * (x : ℂ) / (q : ℂ) + (k : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; field_simp [hqC]
  rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma omegaZMod_natCast {q : ℕ} (hq : 0 < q) (n : ℕ) :
    omegaZMod q (n : ZMod q) = omegaReal q (n : ℝ) := by
  unfold omegaZMod; rw [ZMod.val_natCast]
  let d : ℕ := n / q
  have hdiv : ((n % q : ℕ) : ℝ) = (n : ℝ) + ((-(d : ℤ) : ℤ) : ℝ) * (q : ℝ) := by
    have h1 : d * q + n % q = n := by dsimp [d]; linarith [Nat.div_add_mod n q]
    have hcast : (d : ℝ) * (q : ℝ) + ((n % q : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast h1
    push_cast; linarith
  rw [hdiv, omegaReal_add_int_mul hq]

@[simp]
lemma omegaZMod_zero (q : ℕ) : omegaZMod q 0 = 1 := by simp [omegaZMod]

lemma omegaZMod_add {q : ℕ} (hq : 0 < q) (a b : ZMod q) :
    omegaZMod q (a + b) = omegaZMod q a * omegaZMod q b := by
  have : NeZero q := ⟨Nat.ne_of_gt hq⟩
  have hab : a + b = ((a.val + b.val : ℕ) : ZMod q) := by
    rw [Nat.cast_add, ZMod.natCast_zmod_val a, ZMod.natCast_zmod_val b]
  rw [hab, omegaZMod_natCast hq, Nat.cast_add, omegaReal_add]; rfl

lemma star_omegaZMod {q : ℕ} (hq : 0 < q) (a : ZMod q) :
    star (omegaZMod q a) = omegaZMod q (-a) := by
  have h1 : omegaZMod q a * star (omegaZMod q a) = 1 := omegaReal_mul_star_self q (a.val : ℝ)
  have h2 : omegaZMod q a * omegaZMod q (-a) = 1 := by
    rw [← omegaZMod_add hq, add_neg_cancel, omegaZMod_zero]
  have hne : omegaZMod q a ≠ 0 := by intro h0; rw [h0, zero_mul] at h1; exact zero_ne_one h1
  exact mul_left_cancel₀ hne (h1.trans h2.symm)

lemma omegaZMod_mul_star {q : ℕ} (hq : 0 < q) (a b : ZMod q) :
    omegaZMod q a * star (omegaZMod q b) = omegaZMod q (a - b) := by
  rw [star_omegaZMod hq, ← omegaZMod_add hq, sub_eq_add_neg]

lemma omegaZMod_half {q : ℕ} (hq2 : 2 ≤ q) (hq_even : Even q) :
    omegaZMod q ((q / 2 : ℕ) : ZMod q) = -1 := by
  have hq : 0 < q := by omega
  rw [omegaZMod_natCast hq]; unfold omegaReal
  rcases hq_even with ⟨m, rfl⟩
  have hm : 0 < m := by omega
  have hdiv : (m + m) / 2 = m := by omega
  rw [hdiv]
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
  have harg :
      2 * Real.pi * Complex.I * ((m : ℝ) : ℂ) / ((m + m : ℕ) : ℂ) = Real.pi * Complex.I := by
    push_cast; have h2m : (m : ℂ) + (m : ℂ) = 2 * (m : ℂ) := by ring
    rw [h2m]; field_simp [hmC]
  rw [harg, Complex.exp_pi_mul_I]

lemma zmod_half_add_self {q : ℕ} (hq_even : Even q) :
    ((q / 2 : ℕ) : ZMod q) + ((q / 2 : ℕ) : ZMod q) = 0 := by
  rcases hq_even with ⟨m, rfl⟩
  have hdiv : (m + m) / 2 = m := by omega
  rw [hdiv, ← Nat.cast_add, ZMod.natCast_self]

lemma zmod_half_neg {q : ℕ} (hq_even : Even q) :
    -((q / 2 : ℕ) : ZMod q) = ((q / 2 : ℕ) : ZMod q) :=
  neg_eq_iff_add_eq_zero.mpr (zmod_half_add_self hq_even)

lemma omegaZMod_half_mul_nat {q : ℕ} (hq2 : 2 ≤ q) (hq_even : Even q) (n : ℕ) :
    omegaZMod q (((q / 2 : ℕ) : ZMod q) * (n : ZMod q)) = (-1 : ℂ) ^ n := by
  have hq : 0 < q := by omega
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, mul_add, mul_one, omegaZMod_add hq, ih, omegaZMod_half hq2 hq_even,
      pow_succ]

/-! ### Complex Sequence Map $\psi(f)$ and Codes $C_t$ (Eq. (6)) and $\bar{C}_t$ (Eq. (7)) -/

/-- Complex sequence $\psi(f) = (\omega_q^{f_0}, \dots, \omega_q^{f_{2^m-1}})$ of length $2^m$
associated to a GBF $f : \mathbb{Z}_2^m \to \mathbb{Z}_q$ (Section II-A, line 335). -/
noncomputable def psiGBF {m q : ℕ} (f : GeneralizedBooleanFunction m q) : Fin (2 ^ m) → ℂ :=
  fun r ↦ omegaZMod q (f (binaryVec r))

@[simp]
lemma psiGBF_apply {m q : ℕ} (f : GeneralizedBooleanFunction m q) (r : Fin (2 ^ m)) :
    psiGBF f r = omegaZMod q (f (binaryVec r)) := by
  rw [psiGBF]

/-- Code $\psi(\mathcal{C}) = (\psi(g_1), \dots, \psi(g_M))$ associated to an indexed family of GBFs
(Section II-A, line 341). -/
noncomputable def psiGBFCode {ι : Type*} {m q : ℕ}
    (C : ι → GeneralizedBooleanFunction m q) : ι → Fin (2 ^ m) → ℂ :=
  fun ν ↦ psiGBF (C ν)

@[simp]
lemma psiGBFCode_apply {ι : Type*} {m q : ℕ}
    (C : ι → GeneralizedBooleanFunction m q) (ν : ι) (r : Fin (2 ^ m)) :
    psiGBFCode C ν r = psiGBF (C ν) r := by
  rw [psiGBFCode]

/-- Natural-number dot-product expression $(\mathbf{d} + \mathbf{t}) \cdot \mathbf{x} + d x_\gamma$
for $C_t$ (Equation (6)). -/
def ctDotNat {m k : ℕ} (j : Fin k → Fin m) (γ : Fin m)
    (t d : Fin k → ZMod 2) (d₀ : ZMod 2) (x : Fin m → ZMod 2) : ℕ :=
  (∑ α : Fin k, ((d α).val + (t α).val) * (x (j α)).val) + d₀.val * (x γ).val

lemma ctDotNat_def {m k : ℕ} (j : Fin k → Fin m) (γ : Fin m)
    (t d : Fin k → ZMod 2) (d₀ : ZMod 2) (x : Fin m → ZMod 2) :
    ctDotNat j γ t d d₀ x =
      (∑ α : Fin k, ((d α).val + (t α).val) * (x (j α)).val) + d₀.val * (x γ).val := by
  rw [ctDotNat]

/-- Natural-number dot-product expression $(\mathbf{d} + \mathbf{t}) \cdot \bar{\mathbf{x}} +
\bar{d} x_\gamma$ for $\bar{C}_t$ (Equation (7)). -/
def ctBarDotNat {m k : ℕ} (j : Fin k → Fin m) (γ : Fin m)
    (t d : Fin k → ZMod 2) (d₀ : ZMod 2) (x : Fin m → ZMod 2) : ℕ :=
  (∑ α : Fin k, ((d α).val + (t α).val) * (vecCompl x (j α)).val) +
    (bitCompl d₀).val * (x γ).val

/-- Constituent GBF $f^{\mathbf{d}, \mathbf{t}, d} = f + \frac{q}{2}\big((\mathbf{d} + \mathbf{t})
\cdot \mathbf{x} + d x_\gamma\big)$ of code $C_t$ in Lemma 1 (Equation (6), line 354;
Section III, line 418). -/
def gbfCtFunc {m q k : ℕ} (f : GeneralizedBooleanFunction m q) (j : Fin k → Fin m) (γ : Fin m)
    (t d : Fin k → ZMod 2) (d₀ : ZMod 2) : GeneralizedBooleanFunction m q :=
  fun x ↦ f x + ((q / 2 : ℕ) : ZMod q) * (ctDotNat j γ t d d₀ x : ZMod q)

@[simp]
lemma gbfCtFunc_apply {m q k : ℕ} (f : GeneralizedBooleanFunction m q) (j : Fin k → Fin m)
    (γ : Fin m) (t d : Fin k → ZMod 2) (d₀ : ZMod 2) (x : Fin m → ZMod 2) :
    gbfCtFunc f j γ t d d₀ x =
      f x + ((q / 2 : ℕ) : ZMod q) * (ctDotNat j γ t d d₀ x : ZMod q) := by
  rw [gbfCtFunc]

/-- Constituent GBF $g^{\mathbf{d}, \mathbf{t}, d} = \tilde{f} + \frac{q}{2}\big((\mathbf{d} +
\mathbf{t}) \cdot \bar{\mathbf{x}} + \bar{d} x_\gamma\big)$ of code $\bar{C}_t$ in Lemma 1
(Equation (7), line 364; Section III, line 420). -/
def gbfCtBarFunc {m q k : ℕ} (f : GeneralizedBooleanFunction m q) (j : Fin k → Fin m) (γ : Fin m)
    (t d : Fin k → ZMod 2) (d₀ : ZMod 2) : GeneralizedBooleanFunction m q :=
  fun x ↦ gbfReversal f x + ((q / 2 : ℕ) : ZMod q) * (ctBarDotNat j γ t d d₀ x : ZMod q)

@[simp]
lemma gbfCtBarFunc_apply {m q k : ℕ} (f : GeneralizedBooleanFunction m q) (j : Fin k → Fin m)
    (γ : Fin m) (t d : Fin k → ZMod 2) (d₀ : ZMod 2) (x : Fin m → ZMod 2) :
    gbfCtBarFunc f j γ t d d₀ x =
      gbfReversal f x + ((q / 2 : ℕ) : ZMod q) * (ctBarDotNat j γ t d d₀ x : ZMod q) := by
  rw [gbfCtBarFunc]

/-- Complementary code $C_t$ of $2^{k+1}$ constituent GBFs indexed by
$(\mathbf{d}, d) \in \mathbb{Z}_2^k \times \mathbb{Z}_2$ for $0 \le t < 2^k$ (Equation (6)). -/
def codeCt {m q k : ℕ} (f : GeneralizedBooleanFunction m q) (j : Fin k → Fin m) (γ : Fin m)
    (t : Fin (2 ^ k)) : ((Fin k → ZMod 2) × ZMod 2) → GeneralizedBooleanFunction m q :=
  fun pair ↦ gbfCtFunc f j γ (binaryVec t) pair.1 pair.2

@[simp]
lemma codeCt_apply {m q k : ℕ} (f : GeneralizedBooleanFunction m q) (j : Fin k → Fin m)
    (γ : Fin m) (t : Fin (2 ^ k)) (pair : (Fin k → ZMod 2) × ZMod 2) :
    codeCt f j γ t pair = gbfCtFunc f j γ (binaryVec t) pair.1 pair.2 := by
  rw [codeCt]

/-- Complementary code $\bar{C}_t$ of $2^{k+1}$ constituent GBFs indexed by
$(\mathbf{d}, d) \in \mathbb{Z}_2^k \times \mathbb{Z}_2$ for $0 \le t < 2^k$ (Equation (7)). -/
def codeCtBar {m q k : ℕ} (f : GeneralizedBooleanFunction m q) (j : Fin k → Fin m) (γ : Fin m)
    (t : Fin (2 ^ k)) : ((Fin k → ZMod 2) × ZMod 2) → GeneralizedBooleanFunction m q :=
  fun pair ↦ gbfCtBarFunc f j γ (binaryVec t) pair.1 pair.2

@[simp]
lemma codeCtBar_apply {m q k : ℕ} (f : GeneralizedBooleanFunction m q) (j : Fin k → Fin m)
    (γ : Fin m) (t : Fin (2 ^ k)) (pair : (Fin k → ZMod 2) × ZMod 2) :
    codeCtBar f j γ t pair = gbfCtBarFunc f j γ (binaryVec t) pair.1 pair.2 := by
  rw [codeCtBar]

/-! ### Character Orthogonality on $\mathbb{Z}_2$ and $\mathbb{Z}_2^k$ -/

private lemma sum_zmod2_pow_neg_one (a b : ZMod 2) :
    (∑ d : ZMod 2, (-1 : ℂ) ^ (d.val * a.val + d.val * b.val)) =
      if a = b then (2 : ℂ) else 0 := by
  have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  rw [huniv, Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)]
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl <;> norm_num [zmod2_val_zero, zmod2_val_one]

private lemma sum_zmod2_compl_pow_neg_one (a b : ZMod 2) :
    (∑ d : ZMod 2, (-1 : ℂ) ^ (d.val * a.val + (bitCompl d).val * b.val)) =
      if a = b then (-1 : ℂ) ^ b.val * (2 : ℂ) else 0 := by
  have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  rw [huniv, Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)]
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl <;>
    norm_num [bitCompl_val, zmod2_val_zero, zmod2_val_one]

/-- Equivalence splitting `(Fin (k + 1) → ZMod 2)` into `(Fin k → ZMod 2) × ZMod 2` via
`Fin.snoc`. -/
def splitFinFunEquiv (k : ℕ) :
    ((Fin k → ZMod 2) × ZMod 2) ≃ (Fin (k + 1) → ZMod 2) where
  toFun p := Fin.snoc p.1 p.2
  invFun d := (fun i ↦ d i.castSucc, d (Fin.last k))
  left_inv p := by rcases p with ⟨f, b⟩; ext i <;> simp
  right_inv d := by ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp

private lemma sum_vec_zmod2_pow_neg_one :
    ∀ {k : ℕ} (u v : Fin k → ZMod 2),
      (∑ d : Fin k → ZMod 2,
        (-1 : ℂ) ^ (∑ α : Fin k, ((d α).val * (u α).val + (d α).val * (v α).val))) =
        if u = v then (2 : ℂ) ^ k else 0
  | 0, u, v => by have huv : u = v := Subsingleton.elim u v; simp [huv]
  | k + 1, u, v => by
    rw [← (splitFinFunEquiv k).sum_comp, Fintype.sum_prod_type]
    have hfactor :
        (∑ d : Fin k → ZMod 2, ∑ b : ZMod 2,
          (-1 : ℂ) ^ (∑ α : Fin (k + 1),
            ((splitFinFunEquiv k (d, b) α).val * (u α).val +
              (splitFinFunEquiv k (d, b) α).val * (v α).val))) =
        (∑ d : Fin k → ZMod 2,
          (-1 : ℂ) ^ (∑ α : Fin k,
            ((d α).val * (u α.castSucc).val + (d α).val * (v α.castSucc).val))) *
        (∑ b : ZMod 2,
          (-1 : ℂ) ^ (b.val * (u (Fin.last k)).val + b.val * (v (Fin.last k)).val)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun d _ ↦ ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun b _ ↦ ?_)
      rw [Fin.sum_univ_castSucc]; dsimp [splitFinFunEquiv]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, pow_add]
    rw [hfactor,
      sum_vec_zmod2_pow_neg_one (fun α : Fin k ↦ u α.castSucc) (fun α : Fin k ↦ v α.castSucc),
      sum_zmod2_pow_neg_one (u (Fin.last k)) (v (Fin.last k))]
    have hiff :
        u = v ↔
          (fun α : Fin k ↦ u α.castSucc) = (fun α : Fin k ↦ v α.castSucc) ∧
            u (Fin.last k) = v (Fin.last k) := by
      refine ⟨by rintro rfl; exact ⟨rfl, rfl⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
      ext i; exact Fin.lastCases h2 (fun j ↦ congrFun h1 j) i
    by_cases h1 : (fun α : Fin k ↦ u α.castSucc) = (fun α : Fin k ↦ v α.castSucc) <;>
      by_cases h2 : u (Fin.last k) = v (Fin.last k) <;> simp [hiff, h1, h2, pow_succ]

private lemma sum_eq_zero_of_involution_neg {α : Type*} (S : Finset α) (Φ : α → α) (g : α → ℂ)
    (hmem : ∀ p ∈ S, Φ p ∈ S) (hinv : ∀ p ∈ S, Φ (Φ p) = p)
    (hneg : ∀ p ∈ S, g (Φ p) = -g p) :
    ∑ p ∈ S, g p = 0 := by
  have hbij : ∑ p ∈ S, g p = ∑ p ∈ S, g (Φ p) :=
    (Finset.sum_bij (fun p _ ↦ Φ p) hmem
      (fun p₁ hp₁ p₂ hp₂ h ↦ by rw [← hinv p₁ hp₁, ← hinv p₂ hp₂, h])
      (fun p hp ↦ ⟨Φ p, hmem p hp, hinv p hp⟩) (fun _ _ ↦ rfl)).symm
  have hsum_neg : ∑ p ∈ S, g (Φ p) = -(∑ p ∈ S, g p) := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl hneg
  have h2 : (2 : ℂ) * ∑ p ∈ S, g p = 0 := by
    rw [two_mul]; nth_rw 2 [hbij]; rw [hsum_neg, add_neg_cancel]
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

/-! ### Inner Sum Over Constituent Sequences $(\mathbf{d}, d)$ -/

private lemma sum_codeCt_pair {m q k : ℕ} (hq2 : 2 ≤ q) (hq_even : Even q)
    (f : GeneralizedBooleanFunction m q) (j : Fin k → Fin m) (γ : Fin m)
    (t t' : Fin (2 ^ k)) (r₁ r₂ : Fin (2 ^ m)) :
    (∑ pair : (Fin k → ZMod 2) × ZMod 2,
      psiGBFCode (codeCt f j γ t) pair r₁ *
        star (psiGBFCode (codeCt f j γ t') pair r₂)) =
      if (fun α ↦ binaryVec r₁ (j α)) = (fun α ↦ binaryVec r₂ (j α)) ∧
          binaryVec r₁ γ = binaryVec r₂ γ then
        (2 : ℂ) ^ (k + 1) * omegaZMod q (f (binaryVec r₁) - f (binaryVec r₂)) *
          (-1 : ℂ) ^ (∑ α : Fin k,
            ((binaryVec t α).val * (binaryVec r₁ (j α)).val +
              (binaryVec t' α).val * (binaryVec r₂ (j α)).val))
      else 0 := by
  have hq : 0 < q := by omega
  let x := binaryVec r₁; let y := binaryVec r₂
  have hterm :
      ∀ (d : Fin k → ZMod 2) (d₀ : ZMod 2),
        psiGBFCode (codeCt f j γ t) (d, d₀) r₁ *
          star (psiGBFCode (codeCt f j γ t') (d, d₀) r₂) =
        (omegaZMod q (f x - f y) *
          (-1 : ℂ) ^ (∑ α : Fin k,
            ((binaryVec t α).val * (x (j α)).val + (binaryVec t' α).val * (y (j α)).val))) *
        (-1 : ℂ) ^ (∑ α : Fin k, ((d α).val * (x (j α)).val + (d α).val * (y (j α)).val)) *
        (-1 : ℂ) ^ (d₀.val * (x γ).val + d₀.val * (y γ).val) := by
    intro d d₀
    simp only [psiGBFCode_apply, codeCt, psiGBF_apply, gbfCtFunc, omegaZMod_add hq,
      omegaZMod_half_mul_nat hq2 hq_even]
    have hstar :
        star (omegaZMod q (f y) * (-1 : ℂ) ^ ctDotNat j γ (binaryVec t') d d₀ y) =
          star (omegaZMod q (f y)) * (-1 : ℂ) ^ ctDotNat j γ (binaryVec t') d d₀ y := by simp
    rw [hstar]
    have hcomm :
        omegaZMod q (f x) * (-1 : ℂ) ^ ctDotNat j γ (binaryVec t) d d₀ x *
          (star (omegaZMod q (f y)) * (-1 : ℂ) ^ ctDotNat j γ (binaryVec t') d d₀ y) =
        (omegaZMod q (f x) * star (omegaZMod q (f y))) *
          ((-1 : ℂ) ^ (ctDotNat j γ (binaryVec t) d d₀ x +
            ctDotNat j γ (binaryVec t') d d₀ y)) := by rw [pow_add]; ring
    rw [hcomm, omegaZMod_mul_star hq]
    have hexp :
        ctDotNat j γ (binaryVec t) d d₀ x + ctDotNat j γ (binaryVec t') d d₀ y =
          (∑ α : Fin k,
            ((binaryVec t α).val * (x (j α)).val + (binaryVec t' α).val * (y (j α)).val)) +
          (∑ α : Fin k, ((d α).val * (x (j α)).val + (d α).val * (y (j α)).val)) +
          (d₀.val * (x γ).val + d₀.val * (y γ).val) := by
      unfold ctDotNat
      have hsum :
          (∑ α : Fin k, ((d α).val + (binaryVec t α).val) * (x (j α)).val) +
            (∑ α : Fin k, ((d α).val + (binaryVec t' α).val) * (y (j α)).val) =
          (∑ α : Fin k,
            ((binaryVec t α).val * (x (j α)).val + (binaryVec t' α).val * (y (j α)).val)) +
            (∑ α : Fin k, ((d α).val * (x (j α)).val + (d α).val * (y (j α)).val)) := by
        simp_rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl (fun α _ ↦ by ring)
      linarith
    rw [hexp, pow_add, pow_add]; ring
  rw [Fintype.sum_prod_type]
  simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
  rw [sum_vec_zmod2_pow_neg_one (fun α ↦ x (j α)) (fun α ↦ y (j α)),
    sum_zmod2_pow_neg_one (x γ) (y γ)]
  dsimp only [x, y]
  by_cases h1 : (fun α ↦ binaryVec r₁ (j α)) = (fun α ↦ binaryVec r₂ (j α)) <;>
    by_cases h2 : binaryVec r₁ γ = binaryVec r₂ γ <;>
    simp only [h1, h2, and_self, and_false, false_and, ite_true, ite_false, pow_succ] <;> ring

private lemma sum_codeCt_conj_codeCtBar_pair {m q k : ℕ} (hq2 : 2 ≤ q) (hq_even : Even q)
    (f : GeneralizedBooleanFunction m q) (j : Fin k → Fin m) (γ : Fin m)
    (t t' : Fin (2 ^ k)) (r₁ r₂ : Fin (2 ^ m)) :
    (∑ pair : (Fin k → ZMod 2) × ZMod 2,
      psiGBFCode (codeCt f j γ t) pair r₁ *
        star (conjCode (psiGBFCode (codeCtBar f j γ t')) pair r₂)) =
      if (fun α ↦ binaryVec r₁ (j α)) = (fun α ↦ vecCompl (binaryVec r₂) (j α)) ∧
          binaryVec r₁ γ = binaryVec r₂ γ then
        (2 : ℂ) ^ (k + 1) *
          omegaZMod q (f (binaryVec r₁) + f (vecCompl (binaryVec r₂))) *
          (-1 : ℂ) ^ (∑ α : Fin k,
            ((binaryVec t α).val * (binaryVec r₁ (j α)).val +
              (binaryVec t' α).val * (vecCompl (binaryVec r₂) (j α)).val)) *
          (-1 : ℂ) ^ (binaryVec r₂ γ).val
      else 0 := by
  have hq : 0 < q := by omega
  let x := binaryVec r₁; let y := binaryVec r₂
  have hterm :
      ∀ (d : Fin k → ZMod 2) (d₀ : ZMod 2),
        psiGBFCode (codeCt f j γ t) (d, d₀) r₁ *
          star (conjCode (psiGBFCode (codeCtBar f j γ t')) (d, d₀) r₂) =
        (omegaZMod q (f x + f (vecCompl y)) *
          (-1 : ℂ) ^ (∑ α : Fin k,
            ((binaryVec t α).val * (x (j α)).val +
              (binaryVec t' α).val * (vecCompl y (j α)).val))) *
        (-1 : ℂ) ^ (∑ α : Fin k,
          ((d α).val * (x (j α)).val + (d α).val * (vecCompl y (j α)).val)) *
        (-1 : ℂ) ^ (d₀.val * (x γ).val + (bitCompl d₀).val * (y γ).val) := by
    intro d d₀
    simp only [conjCode_apply, star_star, psiGBFCode_apply, codeCt, codeCtBar, psiGBF_apply,
      gbfCtFunc, gbfCtBarFunc, gbfReversal_apply, omegaZMod_add hq,
      omegaZMod_half_mul_nat hq2 hq_even]
    have hcomm :
        omegaZMod q (f x) * (-1 : ℂ) ^ ctDotNat j γ (binaryVec t) d d₀ x *
          (omegaZMod q (f (vecCompl y)) * (-1 : ℂ) ^ ctBarDotNat j γ (binaryVec t') d d₀ y) =
        (omegaZMod q (f x) * omegaZMod q (f (vecCompl y))) *
          ((-1 : ℂ) ^ (ctDotNat j γ (binaryVec t) d d₀ x +
            ctBarDotNat j γ (binaryVec t') d d₀ y)) := by rw [pow_add]; ring
    rw [hcomm, ← omegaZMod_add hq]
    have hexp :
        ctDotNat j γ (binaryVec t) d d₀ x + ctBarDotNat j γ (binaryVec t') d d₀ y =
          (∑ α : Fin k,
            ((binaryVec t α).val * (x (j α)).val +
              (binaryVec t' α).val * (vecCompl y (j α)).val)) +
          (∑ α : Fin k, ((d α).val * (x (j α)).val + (d α).val * (vecCompl y (j α)).val)) +
          (d₀.val * (x γ).val + (bitCompl d₀).val * (y γ).val) := by
      unfold ctDotNat ctBarDotNat
      have hsum :
          (∑ α : Fin k, ((d α).val + (binaryVec t α).val) * (x (j α)).val) +
            (∑ α : Fin k, ((d α).val + (binaryVec t' α).val) * (vecCompl y (j α)).val) =
          (∑ α : Fin k,
            ((binaryVec t α).val * (x (j α)).val +
              (binaryVec t' α).val * (vecCompl y (j α)).val)) +
            (∑ α : Fin k, ((d α).val * (x (j α)).val + (d α).val * (vecCompl y (j α)).val)) := by
        simp_rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl (fun α _ ↦ by ring)
      linarith
    rw [hexp, pow_add, pow_add]; ring
  rw [Fintype.sum_prod_type]
  simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
  rw [sum_vec_zmod2_pow_neg_one (fun α ↦ x (j α)) (fun α ↦ vecCompl y (j α)),
    sum_zmod2_compl_pow_neg_one (x γ) (y γ)]
  dsimp only [x, y]
  by_cases h1 : (fun α ↦ binaryVec r₁ (j α)) = (fun α ↦ vecCompl (binaryVec r₂) (j α)) <;>
    by_cases h2 : binaryVec r₁ γ = binaryVec r₂ γ <;>
    simp only [h1, h2, and_self, and_false, false_and, ite_true, ite_false, pow_succ] <;> ring

/-! ### Cross-Correlation $\theta(\psi(C_t), \psi^*(\bar{C}_{t'}))(\tau) = 0$ -/

/-- For any GBF $f : \mathbb{Z}_2^m \to \mathbb{Z}_q$ with $q \ge 2$ even, the cross-correlation
between $\psi(C_t)$ and $\psi^*(\bar{C}_{t'})$ vanishes at every shift $\tau \in \mathbb{Z}$
(including Equation (24) at $\tau = 0$). -/
theorem codeCrossCorr_psiGBFCode_codeCt_conj_codeCtBar {m q k : ℕ}
    (hq2 : 2 ≤ q) (hq_even : Even q)
    (f : GeneralizedBooleanFunction m q) (j : Fin k → Fin m) (γ : Fin m)
    (t t' : Fin (2 ^ k)) (τ : ℤ) :
    codeCrossCorr (psiGBFCode (codeCt f j γ t))
      (conjCode (psiGBFCode (codeCtBar f j γ t'))) τ = 0 := by
  rw [codeCrossCorr_def]; simp_rw [aperiodicCrossCorr_eq_sum_filter]
  rw [Finset.sum_comm]; simp_rw [sum_codeCt_conj_codeCtBar_pair hq2 hq_even]
  let S := Finset.univ.filter
    (fun p : Fin (2 ^ m) × Fin (2 ^ m) ↦ (p.1.val : ℤ) - (p.2.val : ℤ) = τ)
  let Φ : Fin (2 ^ m) × Fin (2 ^ m) → Fin (2 ^ m) × Fin (2 ^ m) :=
    fun p ↦ (revFin p.2, revFin p.1)
  refine sum_eq_zero_of_involution_neg S Φ _ (fun p hp ↦ ?_) (fun p _ ↦ ?_) (fun p _ ↦ ?_)
  · simp only [S, Φ, Finset.mem_filter, Finset.mem_univ, true_and, revFin_val] at hp ⊢
    have h1 := p.1.isLt; have h2 := p.2.isLt; omega
  · rcases p with ⟨r₁, r₂⟩; dsimp only [Φ]; rw [revFin_revFin, revFin_revFin]
  · rcases p with ⟨r₁, r₂⟩; dsimp only [Φ]
    simp only [binaryVec_revFin, vecCompl_vecCompl]
    have hcond :
        ((fun α ↦ vecCompl (binaryVec r₂) (j α)) = (fun α ↦ binaryVec r₁ (j α)) ∧
          vecCompl (binaryVec r₂) γ = vecCompl (binaryVec r₁) γ) ↔
        ((fun α ↦ binaryVec r₁ (j α)) = (fun α ↦ vecCompl (binaryVec r₂) (j α)) ∧
          binaryVec r₁ γ = binaryVec r₂ γ) := by
      refine and_congr eq_comm ⟨fun h ↦ ?_, fun h ↦ by simp only [vecCompl_apply, h]⟩
      have h1 := congrArg (1 - ·) h
      simp only [vecCompl_apply, sub_sub_cancel] at h1; exact h1.symm
    split_ifs with hc' hc hc2
    · have hcomm_f :
          f (vecCompl (binaryVec r₂)) + f (binaryVec r₁) =
            f (binaryVec r₁) + f (vecCompl (binaryVec r₂)) := add_comm _ _
      have hsum_t :
          (∑ α : Fin k,
            ((binaryVec t α).val * (vecCompl (binaryVec r₂) (j α)).val +
              (binaryVec t' α).val * (binaryVec r₁ (j α)).val)) =
          (∑ α : Fin k,
            ((binaryVec t α).val * (binaryVec r₁ (j α)).val +
              (binaryVec t' α).val * (vecCompl (binaryVec r₂) (j α)).val)) := by
        refine Finset.sum_congr rfl (fun α _ ↦ ?_)
        have hα := congrFun hc.1 α; rw [hα]
      have hsign :
          (-1 : ℂ) ^ (vecCompl (binaryVec r₁) γ).val = -((-1 : ℂ) ^ (binaryVec r₂ γ).val) := by
        rw [vecCompl_apply, hc.2]
        rcases zmod2_eq_zero_or_one (binaryVec r₂ γ) with h0 | h0 <;> simp [h0]
      rw [hcomm_f, hsum_t, hsign]; ring
    · exact False.elim (hc (hcond.mp hc'))
    · exact False.elim (hc' (hcond.mpr hc2))
    · ring

private lemma psiGBF_gbfCtBarFunc_eq {m q k : ℕ} (hq2 : 2 ≤ q) (hq_even : Even q)
    (f : GeneralizedBooleanFunction m q) (j : Fin k → Fin m) (γ : Fin m)
    (t d : Fin k → ZMod 2) (d₀ : ZMod 2) (r : Fin (2 ^ m)) :
    psiGBF (gbfCtBarFunc f j γ t d d₀) r =
      (-1 : ℂ) ^ (bitCompl d₀).val *
        psiGBF (gbfCtFunc f j γ t d (bitCompl d₀)) (revFin r) := by
  have hq : 0 < q := by omega
  simp only [psiGBF_apply, gbfCtBarFunc, gbfCtFunc, gbfReversal_apply, binaryVec_revFin,
    omegaZMod_add hq, omegaZMod_half_mul_nat hq2 hq_even]
  unfold ctBarDotNat ctDotNat; rw [pow_add, pow_add]
  have hbit :
      (-1 : ℂ) ^ ((bitCompl d₀).val * (binaryVec r γ).val) =
        (-1 : ℂ) ^ (bitCompl d₀).val *
          (-1 : ℂ) ^ ((bitCompl d₀).val * (vecCompl (binaryVec r) γ).val) := by
    rcases zmod2_eq_zero_or_one (bitCompl d₀) with h1 | h1 <;>
      rcases zmod2_eq_zero_or_one (binaryVec r γ) with h2 | h2 <;> simp [vecCompl_apply, h1, h2]
  rw [hbit]; ring

/-- Relation between the correlations of $\psi^*(\bar{C}_t)$ and $\psi(C_t)$:
$\theta(\psi^*(\bar{C}_t), \psi^*(\bar{C}_{t'}))(\tau) = \theta(\psi(C_{t'}), \psi(C_t))(\tau)$. -/
theorem codeCrossCorr_conj_psiGBFCode_codeCtBar {m q k : ℕ}
    (hq2 : 2 ≤ q) (hq_even : Even q)
    (f : GeneralizedBooleanFunction m q) (j : Fin k → Fin m) (γ : Fin m)
    (t t' : Fin (2 ^ k)) (τ : ℤ) :
    codeCrossCorr (conjCode (psiGBFCode (codeCtBar f j γ t)))
      (conjCode (psiGBFCode (codeCtBar f j γ t'))) τ =
    codeCrossCorr (psiGBFCode (codeCt f j γ t'))
      (psiGBFCode (codeCt f j γ t)) τ := by
  rw [codeCrossCorr_conjCode, ← codeCrossCorr_neg]
  rw [codeCrossCorr_def, codeCrossCorr_def]; simp_rw [aperiodicCrossCorr_eq_sum_filter]
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ)]
  let e : ((Fin k → ZMod 2) × ZMod 2) ≃ ((Fin k → ZMod 2) × ZMod 2) :=
    { toFun := fun p ↦ (p.1, bitCompl p.2)
      invFun := fun p ↦ (p.1, bitCompl p.2)
      left_inv := fun p ↦ by ext <;> simp
      right_inv := fun p ↦ by ext <;> simp }
  refine Finset.sum_bij (fun p _ ↦ (revFin p.1, revFin p.2))
    (fun p hp ↦ ?_) (fun p₁ _ p₂ _ h ↦ ?_) (fun p hp ↦ ?_) (fun p _ ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, revFin_val] at hp ⊢
    have h1 := p.1.isLt; have h2 := p.2.isLt; omega
  · rcases p₁ with ⟨a₁, b₁⟩; rcases p₂ with ⟨a₂, b₂⟩; dsimp at h; injection h with h1 h2
    have ha : a₁ = a₂ := by rw [← revFin_revFin a₁, ← revFin_revFin a₂, h1]
    have hb : b₁ = b₂ := by rw [← revFin_revFin b₁, ← revFin_revFin b₂, h2]
    subst ha hb; rfl
  · rcases p with ⟨a, b⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    refine ⟨(revFin a, revFin b), ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, revFin_val]
    have h1 := a.isLt; have h2 := b.isLt; omega
  · rcases p with ⟨r₁, r₂⟩; rw [← e.sum_comp]
    refine Finset.sum_congr rfl (fun pair _ ↦ ?_)
    rcases pair with ⟨d, d₀⟩
    simp only [e, Equiv.coe_fn_mk, codeCtBar, codeCt, psiGBFCode_apply,
      psiGBF_gbfCtBarFunc_eq hq2 hq_even, bitCompl_bitCompl]
    have hstar :
        star ((-1 : ℂ) ^ d₀.val *
          psiGBF (gbfCtFunc f j γ (binaryVec t) d d₀) (revFin r₂)) =
        (-1 : ℂ) ^ d₀.val *
          star (psiGBF (gbfCtFunc f j γ (binaryVec t) d d₀) (revFin r₂)) := by simp
    have hsq : (-1 : ℂ) ^ d₀.val * (-1 : ℂ) ^ d₀.val = 1 := by
      rcases zmod2_eq_zero_or_one d₀ with rfl | rfl <;> simp
    rw [hstar]
    calc (-1 : ℂ) ^ d₀.val *
          psiGBF (gbfCtFunc f j γ (binaryVec t') d d₀) (revFin r₁) *
          ((-1 : ℂ) ^ d₀.val *
            star (psiGBF (gbfCtFunc f j γ (binaryVec t) d d₀) (revFin r₂)))
      _ = ((-1 : ℂ) ^ d₀.val * (-1 : ℂ) ^ d₀.val) *
          (psiGBF (gbfCtFunc f j γ (binaryVec t') d d₀) (revFin r₁) *
            star (psiGBF (gbfCtFunc f j γ (binaryVec t) d d₀) (revFin r₂))) := by ring
      _ = _ := by rw [hsq, one_mul]

/-! ### Path-After-Deletion Structure and Auto- and Cross-Correlation of $\psi(C_t)$ (Lemma 1) -/

/-- Hypothesis bundle for Lemma 1 (Section II-A, lines 345–349):
$f : \mathbb{Z}_2^m \to \mathbb{Z}_q$ is a second-order GBF whose graph $G(f)$ contains $k$ deleted
vertices $j : \mathrm{Fin} k \to \mathrm{Fin} m$ and $l \ge 1$ remaining vertices
ordered along a path $\pi : \mathrm{Fin} l \to \mathrm{Fin} m$ (partitioning
$\mathrm{Fin} m$ via $\mathrm{Sum.elim} j \pi : \mathrm{Fin} k \oplus
\mathrm{Fin} l \simeq \mathrm{Fin} m$) such that all edges along the path have weight
$q/2 \in \mathbb{Z}_q$, non-consecutive path vertices have weight $0$, and $\gamma$ is the end
vertex $\pi(l - 1)$ of the path. -/
structure PathAfterDeletionData {m q k l : ℕ}
    (f : GeneralizedBooleanFunction m q) (j : Fin k → Fin m) (γ : Fin m) where
  /-- Alphabet modulus $q \ge 2$. -/
  hq2 : 2 ≤ q
  /-- Alphabet modulus $q$ is even. -/
  hq_even : Even q
  /-- Number of remaining path vertices $l \ge 1$. -/
  hl : 0 < l
  /-- $f$ is a second-order GBF. -/
  secondOrder : IsSecondOrderGBF f
  /-- Ordered enumeration of the $l$ remaining path vertices after deleting $j$. -/
  π : Fin l → Fin m
  /-- Bijection partitioning the $m$ vertices into $k$ deleted and $l$ path vertices. -/
  partitionEquiv : Fin k ⊕ Fin l ≃ Fin m
  /-- The left summand of `partitionEquiv` enumerates the deleted vertices $j$. -/
  partitionEquiv_inl : ∀ α : Fin k, partitionEquiv (Sum.inl α) = j α
  /-- The right summand of `partitionEquiv` enumerates the remaining path vertices $\pi$. -/
  partitionEquiv_inr : ∀ r : Fin l, partitionEquiv (Sum.inr r) = π r
  /-- $\gamma$ is an end vertex $\pi(l - 1)$ of the remaining path. -/
  endVertex : γ = π ⟨l - 1, Nat.sub_lt hl Nat.one_pos⟩
  /-- Consecutive path edges have weight $q/2$ and non-consecutive pairs have weight $0$. -/
  pathWeights :
    ∀ a b : Fin l, a ≠ b →
      anfCoeff f {π a, π b} =
        if a.val + 1 = b.val ∨ b.val + 1 = a.val then ((q / 2 : ℕ) : ZMod q) else 0

/-- Equivalence `(Fin m → ZMod 2) ≃ (Fin k → ZMod 2) × (Fin l → ZMod 2)` induced by the vertex
partition `Fin k ⊕ Fin l ≃ Fin m`. -/
def PathAfterDeletionData.vecSplitEquiv {m q k l : ℕ}
    {f : GeneralizedBooleanFunction m q} {j : Fin k → Fin m} {γ : Fin m}
    (hP : PathAfterDeletionData (l := l) f j γ) :
    (Fin m → ZMod 2) ≃ (Fin k → ZMod 2) × (Fin l → ZMod 2) :=
  (Equiv.arrowCongr hP.partitionEquiv (Equiv.refl (ZMod 2))).symm.trans
    (Equiv.sumArrowEquivProdArrow (Fin k) (Fin l) (ZMod 2))

lemma PathAfterDeletionData.vecSplitEquiv_fst {m q k l : ℕ}
    {f : GeneralizedBooleanFunction m q} {j : Fin k → Fin m} {γ : Fin m}
    (hP : PathAfterDeletionData (l := l) f j γ) (x : Fin m → ZMod 2) :
    (hP.vecSplitEquiv x).1 = fun α ↦ x (j α) := by
  ext α; simp [PathAfterDeletionData.vecSplitEquiv, hP.partitionEquiv_inl]

lemma PathAfterDeletionData.card_pow_eq {m q k l : ℕ}
    {f : GeneralizedBooleanFunction m q} {j : Fin k → Fin m} {γ : Fin m}
    (hP : PathAfterDeletionData (l := l) f j γ) :
    k + l = m := by simpa using Fintype.card_congr hP.partitionEquiv

/-- Zero-shift code ACCF $\theta(\psi(C_t), \psi(C_{t'}))(0)$ (Lemma 1): equals $2^{k+1} 2^m$ if
$t = t'$ and $0$ if $t \neq t'$. -/
theorem codeCrossCorr_psiGBFCode_codeCt_zero {m q k l : ℕ}
    {f : GeneralizedBooleanFunction m q} {j : Fin k → Fin m} {γ : Fin m}
    (hP : PathAfterDeletionData (l := l) f j γ) (t t' : Fin (2 ^ k)) :
    codeCrossCorr (psiGBFCode (codeCt f j γ t)) (psiGBFCode (codeCt f j γ t')) 0 =
      if t = t' then ((2 ^ (k + 1) : ℕ) : ℂ) * ((2 ^ m : ℕ) : ℂ) else 0 := by
  rw [codeCrossCorr_def]; simp_rw [aperiodicCrossCorr_zero]; rw [Finset.sum_comm]
  simp_rw [sum_codeCt_pair hP.hq2 hP.hq_even, and_self, ite_true, sub_self, omegaZMod_zero,
    mul_one]
  rw [← (binaryVecEquiv m).symm.sum_comp]
  simp only [binaryVecEquiv_symm_apply, binaryVec_vecToFin]
  have hrew :
      (∑ x : Fin m → ZMod 2,
        (2 : ℂ) ^ (k + 1) *
          (-1 : ℂ) ^ (∑ α : Fin k,
            ((binaryVec t α).val * (x (j α)).val + (binaryVec t' α).val * (x (j α)).val))) =
      ∑ x : Fin m → ZMod 2,
        (2 : ℂ) ^ (k + 1) *
          (-1 : ℂ) ^ (∑ α : Fin k,
            (((hP.vecSplitEquiv x).1 α).val * (binaryVec t α).val +
              ((hP.vecSplitEquiv x).1 α).val * (binaryVec t' α).val)) := by
    refine Finset.sum_congr rfl (fun x _ ↦ ?_)
    rw [hP.vecSplitEquiv_fst]; congr 2; exact Finset.sum_congr rfl (fun α _ ↦ by ring)
  rw [hrew, ← hP.vecSplitEquiv.symm.sum_comp, Fintype.sum_prod_type]
  simp only [Equiv.apply_symm_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    ZMod.card, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← Finset.mul_sum]
  rw [sum_vec_zmod2_pow_neg_one (binaryVec t) (binaryVec t')]
  have hiff : binaryVec t = binaryVec t' ↔ t = t' := by
    simp only [← binaryVecEquiv_apply]
    exact (binaryVecEquiv k).injective.eq_iff
  by_cases h : t = t'
  · subst h; simp only [ite_true]
    have hkl : (2 : ℂ) ^ l * (2 : ℂ) ^ k = (2 : ℂ) ^ m := by
      rw [← pow_add, add_comm, hP.card_pow_eq]
    calc (2 : ℂ) ^ l * ((2 : ℂ) ^ (k + 1) * (2 : ℂ) ^ k)
      _ = (2 : ℂ) ^ (k + 1) * ((2 : ℂ) ^ l * (2 : ℂ) ^ k) := by ring
      _ = (2 : ℂ) ^ (k + 1) * (2 : ℂ) ^ m := by rw [hkl]
  · simp [hiff, h]

/-- Non-zero shift code ACCF $\theta(\psi(C_t), \psi(C_{t'}))(\tau) = 0$ for $0 < |\tau| < 2^m$
(Lemma 1 and Equation (19)). -/
theorem codeCrossCorr_psiGBFCode_codeCt_ne_zero {m q k l : ℕ}
    {f : GeneralizedBooleanFunction m q} {j : Fin k → Fin m} {γ : Fin m}
    (hP : PathAfterDeletionData (l := l) f j γ) (t t' : Fin (2 ^ k))
    {τ : ℤ} (hτ : 0 < |τ|) :
    codeCrossCorr (psiGBFCode (codeCt f j γ t)) (psiGBFCode (codeCt f j γ t')) τ = 0 := by
  have hq : 0 < q := by have := hP.hq2; omega
  have hτ_ne : τ ≠ 0 := abs_pos.mp hτ
  rw [codeCrossCorr_def]; simp_rw [aperiodicCrossCorr_eq_sum_filter]; rw [Finset.sum_comm]
  simp_rw [sum_codeCt_pair hP.hq2 hP.hq_even]
  let S := Finset.univ.filter
    (fun p : (Fin m → ZMod 2) × (Fin m → ZMod 2) ↦
      (vecToNat p.1 : ℤ) - (vecToNat p.2 : ℤ) = τ ∧
      (fun α ↦ p.1 (j α)) = (fun α ↦ p.2 (j α)) ∧ p.1 γ = p.2 γ)
  have hreindex :
      (∑ p ∈ Finset.univ.filter
          (fun p : Fin (2 ^ m) × Fin (2 ^ m) ↦ (p.1.val : ℤ) - (p.2.val : ℤ) = τ),
        if (fun α ↦ binaryVec p.1 (j α)) = (fun α ↦ binaryVec p.2 (j α)) ∧
            binaryVec p.1 γ = binaryVec p.2 γ then
          (2 : ℂ) ^ (k + 1) * omegaZMod q (f (binaryVec p.1) - f (binaryVec p.2)) *
            (-1 : ℂ) ^ (∑ α : Fin k,
              ((binaryVec t α).val * (binaryVec p.1 (j α)).val +
                (binaryVec t' α).val * (binaryVec p.2 (j α)).val))
        else 0) =
      ∑ q_pair ∈ S,
        (2 : ℂ) ^ (k + 1) * omegaZMod q (f q_pair.1 - f q_pair.2) *
          (-1 : ℂ) ^ (∑ α : Fin k,
            ((binaryVec t α).val * (q_pair.1 (j α)).val +
              (binaryVec t' α).val * (q_pair.2 (j α)).val)) := by
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun p _ ↦ (binaryVec p.1, binaryVec p.2))
      (fun p hp ↦ ?_) (fun p₁ _ p₂ _ h ↦ ?_) (fun q_pair hq_pair ↦ ?_) (fun _ _ ↦ rfl)
    · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, vecToNat_binaryVec] at hp ⊢
      exact ⟨hp.1, hp.2⟩
    · rcases p₁ with ⟨a₁, b₁⟩; rcases p₂ with ⟨a₂, b₂⟩; injection h with h1 h2
      rw [← binaryVecEquiv_apply a₁, ← binaryVecEquiv_apply a₂] at h1
      rw [← binaryVecEquiv_apply b₁, ← binaryVecEquiv_apply b₂] at h2
      exact Prod.ext ((binaryVecEquiv m).injective h1) ((binaryVecEquiv m).injective h2)
    · rcases q_pair with ⟨x, y⟩
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hq_pair
      refine ⟨(vecToFin x, vecToFin y), ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, vecToFin_val, binaryVec_vecToFin]
      exact ⟨hq_pair.1, hq_pair.2⟩
  rw [hreindex]
  let D : (Fin m → ZMod 2) × (Fin m → ZMod 2) → Finset (Fin l) :=
    fun p ↦ Finset.univ.filter (fun r : Fin l ↦ p.1 (hP.π r) ≠ p.2 (hP.π r))
  have hD_nonempty : ∀ p ∈ S, (D p).Nonempty := by
    rintro ⟨x, y⟩ hp; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    by_contra hEmpty; rw [Finset.not_nonempty_iff_eq_empty] at hEmpty
    have hxy : x = y := by
      ext u; obtain ⟨w, rfl⟩ := hP.partitionEquiv.surjective u
      rcases w with α | r
      · rw [hP.partitionEquiv_inl]; exact congrFun hp.2.1 α
      · rw [hP.partitionEquiv_inr]; by_contra hne
        have : r ∈ D (x, y) := Finset.mem_filter.mpr ⟨Finset.mem_univ r, hne⟩
        rw [hEmpty] at this; exact Finset.notMem_empty r this
    subst hxy; exact hτ_ne (by linarith [hp.1])
  let nextVertexOfD : Finset (Fin l) → Fin m :=
    fun A ↦
      if h : A.Nonempty then
        if hs : (A.max' h).val + 1 < l then hP.π ⟨(A.max' h).val + 1, hs⟩ else γ
      else γ
  let nextVertex : (Fin m → ZMod 2) × (Fin m → ZMod 2) → Fin m := fun p ↦ nextVertexOfD (D p)
  let Φ : (Fin m → ZMod 2) × (Fin m → ZMod 2) → (Fin m → ZMod 2) × (Fin m → ZMod 2) :=
    fun p ↦ (flipBit (nextVertex p) p.1, flipBit (nextVertex p) p.2)
  have hD_flip : ∀ (v : Fin m) (p : (Fin m → ZMod 2) × (Fin m → ZMod 2)),
      D (flipBit v p.1, flipBit v p.2) = D p := by
    intro v ⟨x, y⟩; ext r; simp only [D, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hrv : hP.π r = v
    · rw [hrv, flipBit_self, flipBit_self]
      exact ⟨fun h hxy ↦ h (by rw [hxy]), fun h hxy ↦ h (by linear_combination -hxy)⟩
    · rw [flipBit_of_ne v x hrv, flipBit_of_ne v y hrv]
  have hnext_flip : ∀ p : (Fin m → ZMod 2) × (Fin m → ZMod 2),
      nextVertex (Φ p) = nextVertex p :=
    fun p ↦ congrArg nextVertexOfD (hD_flip (nextVertex p) p)
  have hs_lt : ∀ p ∈ S, ∀ (h : (D p).Nonempty), ((D p).max' h).val + 1 < l := by
    rintro ⟨x, y⟩ hp h; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    let s := (D (x, y)).max' h
    have hs_mem : s ∈ D (x, y) := Finset.max'_mem (D (x, y)) h
    simp only [D, Finset.mem_filter, Finset.mem_univ, true_and] at hs_mem
    have hs_ne : s.val ≠ l - 1 := by
      intro heq
      have hγ : γ = hP.π s := hP.endVertex.trans (congrArg hP.π (Fin.ext heq.symm))
      exact hs_mem (by rw [← hγ]; exact hp.2.2)
    have := s.isLt; omega
  have hnext_eq : ∀ (p) (hp : p ∈ S),
      nextVertex p =
        hP.π ⟨((D p).max' (hD_nonempty p hp)).val + 1, hs_lt p hp (hD_nonempty p hp)⟩ := by
    intro p hp; have hne := hD_nonempty p hp; dsimp [nextVertex, nextVertexOfD]
    split_ifs with h1
    · rfl
    · exact False.elim (h1 (hs_lt p hp hne))
  have hnext_agree : ∀ p ∈ S, p.1 (nextVertex p) = p.2 (nextVertex p) := by
    intro p hp; rw [hnext_eq p hp]
    let hne := hD_nonempty p hp; let s := (D p).max' hne
    let s1 : Fin l := ⟨s.val + 1, hs_lt p hp hne⟩
    by_contra hdiff
    have hmem : s1 ∈ D p := Finset.mem_filter.mpr ⟨Finset.mem_univ s1, hdiff⟩
    have hle : s1 ≤ s := Finset.le_max' (D p) s1 hmem
    change s.val + 1 ≤ s.val at hle; omega
  have hπ_ne_j : ∀ (r : Fin l) (α : Fin k), hP.π r ≠ j α := by
    intro r α h
    have h1 : hP.partitionEquiv (Sum.inr r) = hP.partitionEquiv (Sum.inl α) := by
      rw [hP.partitionEquiv_inr, hP.partitionEquiv_inl, h]
    exact Sum.inr_ne_inl (hP.partitionEquiv.injective h1)
  have hπ_inj : Function.Injective hP.π := by
    intro r₁ r₂ h
    have h1 : hP.partitionEquiv (Sum.inr r₁) = hP.partitionEquiv (Sum.inr r₂) := by
      rw [hP.partitionEquiv_inr, hP.partitionEquiv_inr, h]
    exact Sum.inr.inj (hP.partitionEquiv.injective h1)
  refine sum_eq_zero_of_involution_neg S Φ _ (fun p hp ↦ ?_) (fun p _ ↦ ?_) (fun p hp ↦ ?_)
  · rcases p with ⟨x, y⟩
    have hagree : x (nextVertex (x, y)) = y (nextVertex (x, y)) := hnext_agree (x, y) hp
    simp only [S, Φ, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    refine ⟨?_, ?_, ?_⟩
    · rw [vecToNat_flipBit_sub_eq (nextVertex (x, y)) hagree, hp.1]
    · ext α
      have hne : j α ≠ nextVertex (x, y) := by
        rw [hnext_eq (x, y) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩)]
        exact (hπ_ne_j _ α).symm
      rw [flipBit_of_ne _ x hne, flipBit_of_ne _ y hne]; exact congrFun hp.2.1 α
    · by_cases hγ : γ = nextVertex (x, y)
      · rw [hγ, flipBit_self, flipBit_self, hagree]
      · rw [flipBit_of_ne _ x hγ, flipBit_of_ne _ y hγ, hp.2.2]
  · dsimp only [Φ]; rw [hnext_flip p]
    rcases p with ⟨x, y⟩; exact Prod.ext (flipBit_flipBit _ x) (flipBit_flipBit _ y)
  · rcases p with ⟨x, y⟩
    have hagree : x (nextVertex (x, y)) = y (nextVertex (x, y)) := hnext_agree (x, y) hp
    have hne := hD_nonempty (x, y) hp; have hlt := hs_lt (x, y) hp hne
    let s := (D (x, y)).max' hne; let s1 : Fin l := ⟨s.val + 1, hlt⟩
    have hv_eq : nextVertex (x, y) = hP.π s1 := hnext_eq (x, y) hp
    dsimp only [Φ]
    have hj_eq :
        (∑ α : Fin k,
          ((binaryVec t α).val * (flipBit (nextVertex (x, y)) x (j α)).val +
            (binaryVec t' α).val * (flipBit (nextVertex (x, y)) y (j α)).val)) =
        (∑ α : Fin k,
          ((binaryVec t α).val * (x (j α)).val + (binaryVec t' α).val * (y (j α)).val)) := by
      refine Finset.sum_congr rfl (fun α _ ↦ ?_)
      have hne_j : j α ≠ nextVertex (x, y) := by rw [hv_eq]; exact (hπ_ne_j s1 α).symm
      rw [flipBit_of_ne _ x hne_j, flipBit_of_ne _ y hne_j]
    rw [hj_eq]
    have hdiff_f :
        f (flipBit (nextVertex (x, y)) x) - f (flipBit (nextVertex (x, y)) y) =
          (f x - f y) + ((q / 2 : ℕ) : ZMod q) := by
      have hflip := hP.secondOrder.flipBit_sub_flipBit (nextVertex (x, y)) hagree
      have hsingle :
          (∑ u ∈ Finset.univ.erase (nextVertex (x, y)),
            anfCoeff f {u, nextVertex (x, y)} *
              (((x u).val : ZMod q) - ((y u).val : ZMod q))) =
          ((q / 2 : ℕ) : ZMod q) *
            (((x (hP.π s)).val : ZMod q) - ((y (hP.π s)).val : ZMod q)) := by
        have hs_ne_s1 : s ≠ s1 := by
          intro h; have := congrArg Fin.val h; change s.val = s.val + 1 at this; omega
        have hπs_mem : hP.π s ∈ Finset.univ.erase (nextVertex (x, y)) := by
          rw [hv_eq, Finset.mem_erase]; exact ⟨fun h ↦ hs_ne_s1 (hπ_inj h), Finset.mem_univ _⟩
        rw [Finset.sum_eq_single (hP.π s)]
        · have hadj : s.val + 1 = s1.val ∨ s1.val + 1 = s.val := Or.inl rfl
          rw [hv_eq, hP.pathWeights s s1 hs_ne_s1]; simp only [hadj, ite_true]
        · intro u hu hu_ne
          obtain ⟨w, rfl⟩ := hP.partitionEquiv.surjective u
          rcases w with α | r
          · rw [hP.partitionEquiv_inl]
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp
            have hxj := congrFun hp.2.1 α; rw [hxj, sub_self, mul_zero]
          · rw [hP.partitionEquiv_inr] at hu hu_ne ⊢
            have hr_ne_s1 : r ≠ s1 := by
              rw [hv_eq, Finset.mem_erase] at hu; exact fun h ↦ hu.1 (congrArg hP.π h)
            have hr_ne_s : r ≠ s := fun h ↦ hu_ne (congrArg hP.π h)
            by_cases hgt : s < r
            · have hr_notMem : r ∉ D (x, y) := fun hmem ↦
                not_le_of_gt hgt (Finset.le_max' (D (x, y)) r hmem)
              simp only [D, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hr_notMem
              rw [hr_notMem, sub_self, mul_zero]
            · have hle : r.val < s.val := by
                have : r.val ≤ s.val := not_lt.mp hgt
                have : r.val ≠ s.val := fun h ↦ hr_ne_s (Fin.ext h)
                omega
              have hnot_adj : ¬ (r.val + 1 = s1.val ∨ s1.val + 1 = r.val) := by
                change ¬ (r.val + 1 = s.val + 1 ∨ s.val + 1 + 1 = r.val); omega
              rw [hv_eq, hP.pathWeights r s1 hr_ne_s1]; simp only [hnot_adj, ite_false, zero_mul]
        · intro hnot; exact False.elim (hnot hπs_mem)
      rw [hsingle] at hflip
      have hs_mem : s ∈ D (x, y) := Finset.max'_mem (D (x, y)) hne
      simp only [D, Finset.mem_filter, Finset.mem_univ, true_and] at hs_mem
      have hhalf_sign :
          (1 - 2 * ((x (nextVertex (x, y))).val : ZMod q)) *
            (((q / 2 : ℕ) : ZMod q) *
              (((x (hP.π s)).val : ZMod q) - ((y (hP.π s)).val : ZMod q))) =
          ((q / 2 : ℕ) : ZMod q) := by
        have h1 :
            (1 - 2 * ((x (nextVertex (x, y))).val : ZMod q)) * ((q / 2 : ℕ) : ZMod q) =
              ((q / 2 : ℕ) : ZMod q) := by
          rcases zmod2_eq_zero_or_one (x (nextVertex (x, y))) with h0 | h1
          · simp [h0]
          · simp only [h1, zmod2_val_one, Nat.cast_one, mul_one]
            calc ((1 : ZMod q) - 2) * ((q / 2 : ℕ) : ZMod q)
              _ = -((q / 2 : ℕ) : ZMod q) := by ring
              _ = ((q / 2 : ℕ) : ZMod q) := zmod_half_neg hP.hq_even
        have h2 :
            ((q / 2 : ℕ) : ZMod q) *
              (((x (hP.π s)).val : ZMod q) - ((y (hP.π s)).val : ZMod q)) =
              ((q / 2 : ℕ) : ZMod q) := by
          rcases zmod2_eq_zero_or_one (x (hP.π s)) with hx0 | hx1 <;>
            rcases zmod2_eq_zero_or_one (y (hP.π s)) with hy0 | hy1
          · exact False.elim (hs_mem (hx0.trans hy0.symm))
          · simp only [hx0, hy1, zmod2_val_zero, zmod2_val_one, Nat.cast_zero, Nat.cast_one,
              zero_sub, mul_neg, mul_one, zmod_half_neg hP.hq_even]
          · simp [hx1, hy0]
          · exact False.elim (hs_mem (hx1.trans hy1.symm))
        rw [h2, h1]
      rw [hhalf_sign] at hflip; linear_combination hflip
    rw [hdiff_f, omegaZMod_add hq, omegaZMod_half hP.hq2 hP.hq_even]; ring

/-! ### Lemma 1: The Rathinakumar–Chaturvedi $(2^{k+1}, 2^{k+1}, 2^m)\text{-CCC}$ Set -/

lemma sub_two_pow_lt {k : ℕ} (μ : Fin (2 ^ (k + 1))) :
    μ.val - 2 ^ k < 2 ^ k := by
  have hlt : μ.val < 2 ^ k * 2 := by simpa [pow_succ] using μ.isLt
  omega

/-- The combined family of $2^{k+1}$ codes $\{\psi(C_t), \psi^*(\bar{C}_t) : 0 \le t < 2^k\}$ in
Lemma 1, indexed by $\mu \in \mathrm{Fin} (2^{k+1})$ (with $0 \le \mu < 2^k$ indexing
$\psi(C_\mu)$ and $2^k \le \mu < 2^{k+1}$ indexing $\psi^*(\bar{C}_{\mu - 2^k})$) and constituent
index $\nu \in \mathrm{Fin} (2^{k+1})$ via $\mathrm{binaryVecEquiv} (k + 1)$ and
$\mathrm{splitFinFunEquiv} k$. -/
noncomputable def lemma1CodeSet {m q k : ℕ}
    (f : GeneralizedBooleanFunction m q) (j : Fin k → Fin m) (γ : Fin m) :
    Fin (2 ^ (k + 1)) → Fin (2 ^ (k + 1)) → Fin (2 ^ m) → ℂ :=
  fun μ ν ↦
    let pair := (splitFinFunEquiv k).symm (binaryVec ν)
    if h : μ.val < 2 ^ k then
      psiGBFCode (codeCt f j γ ⟨μ.val, h⟩) pair
    else
      conjCode (psiGBFCode (codeCtBar f j γ ⟨μ.val - 2 ^ k, sub_two_pow_lt μ⟩)) pair

/-- **Lemma 1** (Section II-A, lines 343–375):
If $f : \mathbb{Z}_2^m \to \mathbb{Z}_q$ is a second-order GBF satisfying the path-after-deletion
condition of Lemma 1, then $\{\psi(C_t), \psi^*(\bar{C}_t) : 0 \le t < 2^k\}$ forms a
$(2^{k+1}, 2^{k+1}, 2^m)\text{-CCC}$. -/
theorem lemma1_ccc {m q k l : ℕ}
    {f : GeneralizedBooleanFunction m q} {j : Fin k → Fin m} {γ : Fin m}
    (hP : PathAfterDeletionData (l := l) f j γ) :
    IsCCC (lemma1CodeSet f j γ) := by
  let e : Fin (2 ^ (k + 1)) ≃ ((Fin k → ZMod 2) × ZMod 2) :=
    (binaryVecEquiv (k + 1)).trans (splitFinFunEquiv k).symm
  have hcode_lt : ∀ (μ : Fin (2 ^ (k + 1))) (h : μ.val < 2 ^ k),
      lemma1CodeSet f j γ μ = fun ν ↦ psiGBFCode (codeCt f j γ ⟨μ.val, h⟩) (e ν) := by
    intro μ h; ext ν r; simp [lemma1CodeSet, h, e]
  have hcode_ge : ∀ (μ : Fin (2 ^ (k + 1))) (h : ¬ μ.val < 2 ^ k),
      lemma1CodeSet f j γ μ =
        fun ν ↦
          conjCode (psiGBFCode (codeCtBar f j γ ⟨μ.val - 2 ^ k, sub_two_pow_lt μ⟩)) (e ν) := by
    intro μ h; ext ν r; simp [lemma1CodeSet, h, e]
  rw [isCCC_iff_isZCCS, isZCCS_def]
  refine ⟨fun μ ↦ ?_, fun μ τ hτ0 _ ↦ ?_, fun μ₁ μ₂ hμ τ _ ↦ ?_⟩
  · by_cases h : μ.val < 2 ^ k
    · rw [hcode_lt μ h, codeCrossCorr_reindex e,
        codeCrossCorr_psiGBFCode_codeCt_zero hP]; simp
    · rw [hcode_ge μ h, codeCrossCorr_reindex e,
        codeCrossCorr_conj_psiGBFCode_codeCtBar hP.hq2 hP.hq_even,
        codeCrossCorr_psiGBFCode_codeCt_zero hP]; simp
  · by_cases h : μ.val < 2 ^ k
    · rw [hcode_lt μ h, codeCrossCorr_reindex e]
      exact codeCrossCorr_psiGBFCode_codeCt_ne_zero hP _ _ hτ0
    · rw [hcode_ge μ h, codeCrossCorr_reindex e,
        codeCrossCorr_conj_psiGBFCode_codeCtBar hP.hq2 hP.hq_even]
      exact codeCrossCorr_psiGBFCode_codeCt_ne_zero hP _ _ hτ0
  · by_cases h₁ : μ₁.val < 2 ^ k <;> by_cases h₂ : μ₂.val < 2 ^ k
    · rw [hcode_lt μ₁ h₁, hcode_lt μ₂ h₂, codeCrossCorr_reindex e]
      by_cases hτ0 : τ = 0
      · subst hτ0
        have hne : (⟨μ₁.val, h₁⟩ : Fin (2 ^ k)) ≠ ⟨μ₂.val, h₂⟩ :=
          fun h ↦ hμ (Fin.ext (Fin.mk.inj h))
        rw [codeCrossCorr_psiGBFCode_codeCt_zero hP]; simp only [hne, ite_false]
      · exact codeCrossCorr_psiGBFCode_codeCt_ne_zero hP _ _ (abs_pos.mpr hτ0)
    · rw [hcode_lt μ₁ h₁, hcode_ge μ₂ h₂, codeCrossCorr_reindex e]
      exact codeCrossCorr_psiGBFCode_codeCt_conj_codeCtBar hP.hq2 hP.hq_even f j γ _ _ τ
    · rw [hcode_ge μ₁ h₁, hcode_lt μ₂ h₂, codeCrossCorr_reindex e, ← neg_neg τ,
        codeCrossCorr_neg,
        codeCrossCorr_psiGBFCode_codeCt_conj_codeCtBar hP.hq2 hP.hq_even f j γ _ _ (-τ),
        star_zero]
    · rw [hcode_ge μ₁ h₁, hcode_ge μ₂ h₂, codeCrossCorr_reindex e,
        codeCrossCorr_conj_psiGBFCode_codeCtBar hP.hq2 hP.hq_even]
      by_cases hτ0 : τ = 0
      · subst hτ0
        have hne :
            (⟨μ₂.val - 2 ^ k, sub_two_pow_lt μ₂⟩ : Fin (2 ^ k)) ≠
              ⟨μ₁.val - 2 ^ k, sub_two_pow_lt μ₁⟩ := by
          intro h; have heq := Fin.mk.inj h; exact hμ (Fin.ext (by omega))
        rw [codeCrossCorr_psiGBFCode_codeCt_zero hP]; simp only [hne, ite_false]
      · exact codeCrossCorr_psiGBFCode_codeCt_ne_zero hP _ _ (abs_pos.mpr hτ0)

end Papers.arxiv_2104_10062
