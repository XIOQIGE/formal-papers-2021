module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nabiullah Khan, Saddam Husain, "Certain
   study of generalized Apostol-Bernoulli poly-daehee polynomials and its properties",
   arXiv:2104.02812 (v1), https://arxiv.org/abs/2104.02812. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.BernoulliPolynomial.ApostolPolynomial
public import Papers.arxiv_2104_02812.ApostolGABPDP

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Order-$a$ Apostol–Euler and Apostol–Genocchi Companion Families

Order-$a$ generalized Euler, Genocchi, Apostol–Euler, and Apostol–Genocchi generating series,
polynomials, and numbers from Section 1 of `arXiv:2104.02812v1`, together with the companion
order-$a$ Apostol–Euler-based and Apostol–Genocchi-based poly-Daehee and Daehee polynomial
families of Table 1 (`\label{tab:table1}`, Rows II, III, V, VI) and their bridges to canonical
`Mathlib` and `PaperLib` carriers.

## Main declarations

- `Papers.arxiv_2104_02812.apostolEulerKernelPow`,
  `Papers.arxiv_2104_02812.genApostolEulerSeries`,
  `Papers.arxiv_2104_02812.genApostolEulerPoly`,
  `Papers.arxiv_2104_02812.genApostolEulerNumber`,
  `Papers.arxiv_2104_02812.genEulerPoly`,
  `Papers.arxiv_2104_02812.genEulerNumber`: order-$a$ generalized Apostol–Euler and Euler
  polynomials and numbers (`\eqref{e1.13}`, `\eqref{e1.15}`, `\eqref{e1.18}`) for $\lambda \ne -1$,
  with bridges at $a = 1$ and $\lambda = 1$ to `Polynomial.apostolEuler`, `apostolEulerNumber`,
  `Polynomial.euler`, `PowerSeries.norlundEuler`, `Polynomial.norlundEuler`, and
  `norlundEulerNumber`.
- `Papers.arxiv_2104_02812.IsRegularGenocchiOrder`,
  `Papers.arxiv_2104_02812.apostolGenocchiKernelPow`,
  `Papers.arxiv_2104_02812.genApostolGenocchiSeries`,
  `Papers.arxiv_2104_02812.genApostolGenocchiPoly`,
  `Papers.arxiv_2104_02812.genApostolGenocchiNumber`,
  `Papers.arxiv_2104_02812.genGenocchiPoly`,
  `Papers.arxiv_2104_02812.genGenocchiNumber`: order-$a$ generalized Apostol–Genocchi and
  Genocchi polynomials and numbers (`\eqref{e1.12}`-bis line 160, `\eqref{e1.16}`,
  `\eqref{e1.19}`), handling both the integer-order regime ($\lambda \ne -1$, $a \in \mathbb{N}$)
  and the complex-order regime at $\lambda = -1$ ($\frac{2X}{-e^X + 1} = -2 \frac{X}{e^X - 1}$),
  with bridges at $\lambda = 1, a = 1$ to `PowerSeries.genocchiPoly`, `Polynomial.genocchi`,
  `genocchiNumber`, at integer orders $a = r \in \mathbb{N}$ to
  `PowerSeries.apostolGenocchiKernel`, `PowerSeries.apostolGenocchiPoly`,
  `Polynomial.apostolGenocchi`, `apostolGenocchiNumber`, and at $\lambda = -1$ to
  `PowerSeries.norlundBernoulli`.
- `Papers.arxiv_2104_02812.apostolEulerPolyDaeheeSeries`,
  `Papers.arxiv_2104_02812.apostolEulerPolyDaehee`,
  `Papers.arxiv_2104_02812.apostolGenocchiPolyDaeheeSeries`,
  `Papers.arxiv_2104_02812.apostolGenocchiPolyDaehee`: order-$a$ companion poly-Daehee and
  Daehee ($k = 1$) generating series and polynomial sequences from Table 1 Rows II, III, V, VI,
  with bridges to `PowerSeries.norlundEulerPoly`, `PowerSeries.apostolGenocchiPoly`, and
  `PowerSeries.norlundBernoulli`.

## Source correspondence

- `main.tex` (`arXiv:2104.02812v1`):
  - Section 1, `\eqref{e1.13}`, `\eqref{e1.15}`, `\eqref{e1.18}`: `apostolEulerKernelPow`,
    `genApostolEulerSeries`, `genApostolEulerPoly`, `genApostolEulerNumber`, `genEulerPoly`,
    `genEulerNumber`, and $a = 1$ bridges.
  - Section 1, `\eqref{e1.12}`-bis (line 160), `\eqref{e1.16}`, `\eqref{e1.19}`:
    `IsRegularGenocchiOrder`, `apostolGenocchiKernelPow`, `genApostolGenocchiSeries`,
    `genApostolGenocchiPoly`, `genApostolGenocchiNumber`, `genGenocchiPoly`, `genGenocchiNumber`,
    and $a = 1$ bridges.
  - Section 3, Table 1 (`\label{tab:table1}`, Rows II, III, V, VI):
    `apostolEulerPolyDaeheeSeries`, `apostolEulerPolyDaehee`,
    `apostolGenocchiPolyDaeheeSeries`, `apostolGenocchiPolyDaehee`, and $k = 1$ Daehee
    specializations.

## Source notes

See `Papers/arxiv_2104_02812/README.md` (`## Formalization Notes`):
- In `\eqref{e1.18}` and Table 1 Rows II & V, $\frac{2}{\lambda e^x + 1}$ has a pole at $x = 0$
  when $\lambda = -1$, so $\lambda \ne -1$ is required for Maclaurin expansion.
- In `\eqref{e1.12}`-bis (line 160), `\eqref{e1.16}`, `\eqref{e1.19}`, and Table 1 Rows III & VI,
  $\frac{2x}{\lambda e^x + 1}$ vanishes to first order at $x = 0$ whenever $\lambda \ne -1$, so
  Maclaurin expansion in nonnegative powers of $x$ requires nonnegative integer order $a \in
  \mathbb{N}_0$ (captured by `IsRegularGenocchiOrder`, which also covers arbitrary $a \in
  \mathbb{C}$ when $\lambda = -1$ since $\frac{2x}{-e^x + 1} = -2\frac{x}{e^x - 1}$ has nonzero
  constant term $-2$). Table 1 Row III also prints $\lambda e^x - 1$ in place of the
  Apostol–Genocchi denominator $\lambda e^x + 1$ of `\eqref{e1.19}` and Row VI.
-/

public section

open PowerSeries

namespace Papers.arxiv_2104_02812

/-! ### Order-$a$ generalized Apostol–Euler and Euler families -/

section ApostolEulerOrder

/-- Unit-normalized Apostol–Euler power series
$\frac{\lambda + 1}{2} \cdot \frac{2}{\lambda \exp(X) + 1} \in \mathbb{C}\llbracket X \rrbracket$,
which has constant coefficient `1` whenever $\lambda \ne -1$. -/
noncomputable def normApostolEulerSeries (lam : ℂ) : PowerSeries ℂ :=
  PowerSeries.C ((lam + 1) / 2) * PowerSeries.apostolEulerNumberSeries lam

/-- Definitional unfolding of `normApostolEulerSeries`. -/
theorem normApostolEulerSeries_def (lam : ℂ) :
    normApostolEulerSeries lam =
      PowerSeries.C ((lam + 1) / 2) * PowerSeries.apostolEulerNumberSeries lam := by
  rfl

/-- For $\lambda \ne -1$, `normApostolEulerSeries lam` has constant coefficient `1`. -/
theorem constantCoeff_normApostolEulerSeries {lam : ℂ} (hlam : lam ≠ -1) :
    constantCoeff (normApostolEulerSeries lam) = 1 := by
  have h1 : lam + 1 ≠ 0 := fun h ↦ hlam (eq_neg_of_add_eq_zero_left h)
  rw [normApostolEulerSeries_def, map_mul, constantCoeff_C,
    PowerSeries.constantCoeff_apostolEulerNumberSeries hlam]
  field_simp [h1]

private lemma constantCoeff_normApostolEulerSeries_sub_one {lam : ℂ} (hlam : lam ≠ -1) :
    constantCoeff (normApostolEulerSeries lam - 1) = 0 := by
  rw [map_sub, constantCoeff_normApostolEulerSeries hlam, map_one, sub_self]

/-- Formal power series for $\left(\frac{2}{\lambda e^X + 1}\right)^a \in
\mathbb{C}\llbracket X \rrbracket$ of complex order $a \in \mathbb{C}$ (for $\lambda \ne -1$, and
`0` at the singular parameter $\lambda = -1$). -/
noncomputable def apostolEulerKernelPow (a lam : ℂ) : PowerSeries ℂ := by
  classical
  exact if lam = -1 then 0
  else PowerSeries.C ((2 / (lam + 1)) ^ a) *
    PowerSeries.oneAddPow a (normApostolEulerSeries lam - 1)

/-- Evaluation of `apostolEulerKernelPow` away from $\lambda = -1$. -/
theorem apostolEulerKernelPow_of_ne_neg_one {lam : ℂ} (hlam : lam ≠ -1) (a : ℂ) :
    apostolEulerKernelPow a lam =
      PowerSeries.C ((2 / (lam + 1)) ^ a) *
        PowerSeries.oneAddPow a (normApostolEulerSeries lam - 1) := by
  dsimp only [apostolEulerKernelPow]
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlam]

/-- At order $a = 0$ and $\lambda \ne -1$, `apostolEulerKernelPow 0 lam = 1`. -/
theorem apostolEulerKernelPow_zero {lam : ℂ} (hlam : lam ≠ -1) :
    apostolEulerKernelPow 0 lam = 1 := by
  have hs : HasSubst (normApostolEulerSeries lam - 1) :=
    HasSubst.of_constantCoeff_zero' (constantCoeff_normApostolEulerSeries_sub_one hlam)
  rw [apostolEulerKernelPow_of_ne_neg_one hlam, Complex.cpow_zero, map_one,
    PowerSeries.oneAddPow_zero hs, mul_one]

/-- Constant coefficient of `apostolEulerKernelPow a lam` for $\lambda \ne -1$. -/
theorem constantCoeff_apostolEulerKernelPow {lam : ℂ} (hlam : lam ≠ -1) (a : ℂ) :
    constantCoeff (apostolEulerKernelPow a lam) = (2 / (lam + 1)) ^ a := by
  rw [apostolEulerKernelPow_of_ne_neg_one hlam, map_mul, constantCoeff_C,
    PowerSeries.constantCoeff_oneAddPow a (constantCoeff_normApostolEulerSeries_sub_one hlam),
    mul_one]

/-- At order $a = 1$ and $\lambda \ne -1$, `apostolEulerKernelPow 1 lam` coincides with the
canonical `PowerSeries.apostolEulerNumberSeries lam`. -/
theorem apostolEulerKernelPow_one {lam : ℂ} (hlam : lam ≠ -1) :
    apostolEulerKernelPow 1 lam = PowerSeries.apostolEulerNumberSeries lam := by
  have h1 : lam + 1 ≠ 0 := fun h ↦ hlam (eq_neg_of_add_eq_zero_left h)
  have hc : (2 / (lam + 1)) * ((lam + 1) / 2) = 1 := by field_simp [h1]
  have hs : HasSubst (normApostolEulerSeries lam - 1) :=
    HasSubst.of_constantCoeff_zero' (constantCoeff_normApostolEulerSeries_sub_one hlam)
  rw [apostolEulerKernelPow_of_ne_neg_one hlam, Complex.cpow_one, PowerSeries.oneAddPow_one hs,
    add_sub_cancel, normApostolEulerSeries_def, ← mul_assoc, ← map_mul, hc, map_one, one_mul]

/-- Order-addition law for `apostolEulerKernelPow` when $\lambda \ne -1$. -/
theorem apostolEulerKernelPow_add {lam : ℂ} (hlam : lam ≠ -1) (a b : ℂ) :
    apostolEulerKernelPow (a + b) lam =
      apostolEulerKernelPow a lam * apostolEulerKernelPow b lam := by
  have h1 : lam + 1 ≠ 0 := fun h ↦ hlam (eq_neg_of_add_eq_zero_left h)
  have h2 : (2 / (lam + 1) : ℂ) ≠ 0 := div_ne_zero two_ne_zero h1
  have hs : HasSubst (normApostolEulerSeries lam - 1) :=
    HasSubst.of_constantCoeff_zero' (constantCoeff_normApostolEulerSeries_sub_one hlam)
  rw [apostolEulerKernelPow_of_ne_neg_one hlam, apostolEulerKernelPow_of_ne_neg_one hlam,
    apostolEulerKernelPow_of_ne_neg_one hlam, Complex.cpow_add _ _ h2, map_mul,
    PowerSeries.oneAddPow_add a b hs]
  ring

/-- For nonnegative integer order $r \in \mathbb{N}$ and $\lambda \ne -1$,
`apostolEulerKernelPow r lam` equals `PowerSeries.apostolEulerNumberSeries lam ^ r`. -/
theorem apostolEulerKernelPow_natCast {lam : ℂ} (hlam : lam ≠ -1) (r : ℕ) :
    apostolEulerKernelPow (r : ℂ) lam = PowerSeries.apostolEulerNumberSeries lam ^ r := by
  induction r with
  | zero => simpa using apostolEulerKernelPow_zero hlam
  | succ r ih =>
    rw [Nat.cast_add, Nat.cast_one, apostolEulerKernelPow_add hlam, ih,
      apostolEulerKernelPow_one hlam, pow_succ]

/-- Defining denominator relation $(\lambda e^X + 1)^r \cdot \mathrm{apostolEulerKernelPow}(r,
\lambda) = 2^r$ for $r \in \mathbb{N}$ and $\lambda \ne -1$. -/
theorem apostolEulerKernelPow_natCast_mul {lam : ℂ} (hlam : lam ≠ -1) (r : ℕ) :
    (PowerSeries.C lam * PowerSeries.exp ℂ + 1) ^ r * apostolEulerKernelPow (r : ℂ) lam =
      (2 : PowerSeries ℂ) ^ r := by
  rw [apostolEulerKernelPow_natCast hlam, ← mul_pow, PowerSeries.mul_apostolEulerNumberSeries hlam]

/-- Formal exponential generating series $e^{\gamma X} \left(\frac{2}{\lambda e^X + 1}\right)^a$
for the generalized Apostol–Euler polynomials of order $a \in \mathbb{C}$. -/
noncomputable def genApostolEulerSeries (a γ lam : ℂ) : PowerSeries ℂ :=
  PowerSeries.rescale γ (PowerSeries.exp ℂ) * apostolEulerKernelPow a lam

/-- Definitional unfolding of `genApostolEulerSeries`. -/
theorem genApostolEulerSeries_def (a γ lam : ℂ) :
    genApostolEulerSeries a γ lam =
      PowerSeries.rescale γ (PowerSeries.exp ℂ) * apostolEulerKernelPow a lam := by
  rfl

/-- Generalized Apostol–Euler polynomial $\mathcal{E}_n^{(a)}(\gamma; \lambda)$ of complex order
$a \in \mathbb{C}$. -/
noncomputable def genApostolEulerPoly (a γ lam : ℂ) (n : ℕ) : ℂ :=
  (n.factorial : ℂ) * coeff n (genApostolEulerSeries a γ lam)

/-- Definitional unfolding of `genApostolEulerPoly`. -/
theorem genApostolEulerPoly_def (a γ lam : ℂ) (n : ℕ) :
    genApostolEulerPoly a γ lam n =
      (n.factorial : ℂ) * coeff n (genApostolEulerSeries a γ lam) := by
  rfl

/-- Generalized Apostol–Euler number
$\mathcal{E}_n^{(a)}(\lambda) := \mathcal{E}_n^{(a)}(0; \lambda)$ of order $a \in \mathbb{C}$. -/
noncomputable def genApostolEulerNumber (a lam : ℂ) (n : ℕ) : ℂ :=
  genApostolEulerPoly a 0 lam n

/-- Definitional unfolding of `genApostolEulerNumber`. -/
theorem genApostolEulerNumber_def (a lam : ℂ) (n : ℕ) :
    genApostolEulerNumber a lam n = genApostolEulerPoly a 0 lam n := by
  rfl

/-- Generalized Euler polynomial $\mathcal{E}_n^{(a)}(\gamma) := \mathcal{E}_n^{(a)}(\gamma; 1)$
of complex order $a \in \mathbb{C}$. -/
noncomputable def genEulerPoly (a γ : ℂ) (n : ℕ) : ℂ :=
  genApostolEulerPoly a γ 1 n

/-- Definitional unfolding of `genEulerPoly`. -/
theorem genEulerPoly_def (a γ : ℂ) (n : ℕ) :
    genEulerPoly a γ n = genApostolEulerPoly a γ 1 n := by
  rfl

/-- Generalized Euler number $\mathcal{E}_n^{(a)} := \mathcal{E}_n^{(a)}(0)$ of complex order
$a \in \mathbb{C}$. -/
noncomputable def genEulerNumber (a : ℂ) (n : ℕ) : ℂ :=
  genApostolEulerNumber a 1 n

/-- Definitional unfolding of `genEulerNumber`. -/
theorem genEulerNumber_def (a : ℂ) (n : ℕ) :
    genEulerNumber a n = genApostolEulerNumber a 1 n := by
  rfl

/-- At order $a = 1$ and $\lambda \ne -1$, `genApostolEulerSeries 1 γ lam` coincides with the
canonical `PowerSeries.apostolEulerPoly lam γ`. -/
theorem genApostolEulerSeries_one {lam : ℂ} (hlam : lam ≠ -1) (γ : ℂ) :
    genApostolEulerSeries 1 γ lam = PowerSeries.apostolEulerPoly lam γ := by
  rw [genApostolEulerSeries_def, apostolEulerKernelPow_one hlam, mul_comm,
    ← PowerSeries.apostolEulerPoly_eq_numberSeries_mul_rescale_exp]

/-- At order $a = 1$ and $\lambda \ne -1$, `genApostolEulerPoly 1 γ lam n` coincides with the
canonical `(Polynomial.apostolEuler lam n).eval γ`. -/
theorem genApostolEulerPoly_one {lam : ℂ} (hlam : lam ≠ -1) (γ : ℂ) (n : ℕ) :
    genApostolEulerPoly 1 γ lam n = (Polynomial.apostolEuler lam n).eval γ := by
  rw [genApostolEulerPoly_def, genApostolEulerSeries_one hlam,
    PowerSeries.coeff_apostolEulerPoly,
    mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]

/-- At order $a = 1$ and $\lambda \ne -1$, `genApostolEulerNumber 1 lam n` coincides with the
canonical `apostolEulerNumber lam n`. -/
theorem genApostolEulerNumber_one {lam : ℂ} (hlam : lam ≠ -1) (n : ℕ) :
    genApostolEulerNumber 1 lam n = apostolEulerNumber lam n := by
  rw [genApostolEulerNumber_def, genApostolEulerPoly_one hlam,
    Polynomial.eval_apostolEuler_zero]

/-- At order $a = 1$, `genEulerPoly 1 γ n` coincides with the canonical Euler polynomial
`Polynomial.aeval γ (Polynomial.euler n)`. -/
theorem genEulerPoly_one (γ : ℂ) (n : ℕ) :
    genEulerPoly 1 γ n = Polynomial.aeval γ (Polynomial.euler n) := by
  rw [genEulerPoly_def, genApostolEulerPoly_one (by norm_num : (1 : ℂ) ≠ -1),
    Polynomial.apostolEuler_one, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]

private lemma oneAddPow_eq_oneAddPow_neg {F G : PowerSeries ℂ}
    (hF0 : constantCoeff F = 0) (hG0 : constantCoeff G = 0)
    (hFG : (1 + F) * (1 + G) = 1) (a : ℂ) :
    PowerSeries.oneAddPow a F = PowerSeries.oneAddPow (-a) G := by
  have hdFG : (1 + G) * d⁄dX F + (1 + F) * d⁄dX G = 0 := by
    have hd := congrArg (PowerSeries.derivative (R := ℂ)) hFG
    simp only [Derivation.leibniz, map_add, Derivation.map_one_eq_zero, zero_add, smul_eq_mul] at hd
    linear_combination hd
  have hsF : HasSubst F := HasSubst.of_constantCoeff_zero' hF0
  have hsG : HasSubst G := HasSubst.of_constantCoeff_zero' hG0
  let P : PowerSeries ℂ := PowerSeries.oneAddPow a F * PowerSeries.oneAddPow a G
  have hP0 : d⁄dX P = 0 := by
    have hmul : (1 + F) * (1 + G) * d⁄dX P = 0 := by
      dsimp only [P]; rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      linear_combination (1 + G) * PowerSeries.oneAddPow a G *
          PowerSeries.derivative_oneAddPow a hsF +
        (1 + F) * PowerSeries.oneAddPow a F * PowerSeries.derivative_oneAddPow a hsG +
        PowerSeries.C a * PowerSeries.oneAddPow a F * PowerSeries.oneAddPow a G * hdFG
    rwa [hFG, one_mul] at hmul
  have hP1 : P = 1 := by
    simpa [P, PowerSeries.constantCoeff_oneAddPow a hF0, PowerSeries.constantCoeff_oneAddPow a hG0]
      using (derivative.ext (by rw [hP0, derivative_C]) (by simp) :
        P = PowerSeries.C (constantCoeff P))
  rw [← mul_one (PowerSeries.oneAddPow a F), ← PowerSeries.oneAddPow_mul_oneAddPow_neg a hsG,
    ← mul_assoc]
  change P * PowerSeries.oneAddPow (-a) G = _
  rw [hP1, one_mul]

/-- At $\lambda = 1$ and arbitrary complex order $a \in \mathbb{C}$, `apostolEulerKernelPow a 1`
coincides with `PowerSeries.norlundEuler a`. -/
theorem apostolEulerKernelPow_one_right (a : ℂ) :
    apostolEulerKernelPow a 1 = PowerSeries.norlundEuler a := by
  have h1 : (1 : ℂ) ≠ -1 := by norm_num
  have hnorm : normApostolEulerSeries 1 = PowerSeries.apostolEulerNumberSeries 1 := by
    rw [normApostolEulerSeries_def, show ((1 : ℂ) + 1) / 2 = 1 by norm_num, map_one, one_mul]
  have hE0 : constantCoeff (PowerSeries.apostolEulerNumberSeries (1 : ℂ)) = 1 := by
    rw [PowerSeries.constantCoeff_apostolEulerNumberSeries h1]; norm_num
  rw [apostolEulerKernelPow_of_ne_neg_one h1, show (2 : ℂ) / (1 + 1) = 1 by norm_num,
    Complex.one_cpow, map_one, one_mul, hnorm, PowerSeries.norlundEuler_def]
  let F : PowerSeries ℂ := PowerSeries.apostolEulerNumberSeries 1 - 1
  let G : PowerSeries ℂ := PowerSeries.C (algebraMap ℚ ℂ (1 / 2 : ℚ)) * (PowerSeries.exp ℂ - 1)
  have hF0 : constantCoeff F = 0 := by rw [map_sub, hE0, map_one, sub_self]
  have hG0 : constantCoeff G = 0 := by simp [G]
  have htwo : PowerSeries.C (algebraMap ℚ ℂ (1 / 2 : ℚ)) * (2 : PowerSeries ℂ) = 1 := by
    rw [← map_ofNat PowerSeries.C 2, ← map_mul, ← map_ofNat (algebraMap ℚ ℂ) 2, ← map_mul]
    norm_num
  have h2G : (2 : PowerSeries ℂ) * (1 + G) = PowerSeries.exp ℂ + 1 := by
    calc (2 : PowerSeries ℂ) * (1 + G)
        = 2 + (PowerSeries.C (algebraMap ℚ ℂ (1 / 2 : ℚ)) * 2) * (PowerSeries.exp ℂ - 1) := by
          dsimp only [G]; ring
      _ = PowerSeries.exp ℂ + 1 := by rw [htwo]; ring
  have hE : (PowerSeries.exp ℂ + 1) * (1 + F) = 2 := by
    have hm := PowerSeries.mul_apostolEulerNumberSeries h1
    rw [map_one, one_mul] at hm
    dsimp only [F]; rwa [add_sub_cancel]
  have hFG : (1 + F) * (1 + G) = 1 := by
    have hmul : PowerSeries.C (algebraMap ℚ ℂ (1 / 2 : ℚ)) * (2 * ((1 + F) * (1 + G))) =
        PowerSeries.C (algebraMap ℚ ℂ (1 / 2 : ℚ)) * 2 := by
      rw [show (2 : PowerSeries ℂ) * ((1 + F) * (1 + G)) =
        (2 * (1 + G)) * (1 + F) by ring, h2G, hE]
    rw [← mul_assoc, htwo, one_mul] at hmul
    exact hmul
  exact oneAddPow_eq_oneAddPow_neg hF0 hG0 hFG a

/-- At $\lambda = 1$ and arbitrary complex order $a \in \mathbb{C}$,
`genApostolEulerSeries a γ 1` coincides with `PowerSeries.norlundEulerPoly a γ`. -/
theorem genApostolEulerSeries_lam_one (a γ : ℂ) :
    genApostolEulerSeries a γ 1 = PowerSeries.norlundEulerPoly a γ := by
  rw [genApostolEulerSeries_def, apostolEulerKernelPow_one_right, mul_comm,
    ← PowerSeries.norlundEulerPoly_def]

/-- Bridge from `genEulerPoly a γ n` to `Polynomial.aeval γ (Polynomial.norlundEuler a n)`. -/
theorem genEulerPoly_eq_aeval_norlundEuler (a γ : ℂ) (n : ℕ) :
    genEulerPoly a γ n = Polynomial.aeval γ (Polynomial.norlundEuler a n) := by
  rw [genEulerPoly_def, genApostolEulerPoly_def, genApostolEulerSeries_lam_one,
    PowerSeries.coeff_norlundEulerPoly, Algebra.smul_def, map_inv₀, map_natCast,
    mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]

/-- Bridge from `genEulerNumber a n` to `norlundEulerNumber a n`. -/
theorem genEulerNumber_eq_norlundEulerNumber (a : ℂ) (n : ℕ) :
    genEulerNumber a n = norlundEulerNumber a n := by
  rw [genEulerNumber_def, genApostolEulerNumber_def, genApostolEulerPoly_def,
    genApostolEulerSeries_def, apostolEulerKernelPow_one_right,
    PowerSeries.rescale_zero, RingHom.coe_comp, Function.comp_apply,
    PowerSeries.constantCoeff_exp, map_one, one_mul, norlundEulerNumber_def]

end ApostolEulerOrder

/-! ### Order-$a$ generalized Apostol–Genocchi and Genocchi families -/

section ApostolGenocchiOrder

private lemma constantCoeff_bernoulliPowerSeries_complex :
    constantCoeff (bernoulliPowerSeries ℂ) = 1 := by
  rw [← PowerSeries.apostolBernoulliNumberSeries_one,
    PowerSeries.constantCoeff_apostolBernoulliNumberSeries]
  simp

private lemma constantCoeff_bernoulliPowerSeries_sub_one :
    constantCoeff (bernoulliPowerSeries ℂ - 1) = 0 := by
  rw [map_sub, constantCoeff_bernoulliPowerSeries_complex, map_one, sub_self]

/-- Regularity domain on which $\left(\frac{2X}{\lambda e^X + 1}\right)^a$ defines a Maclaurin
power series at $X = 0$: either $\lambda = -1$ (where $\frac{2X}{-e^X + 1} = -2\frac{X}{e^X - 1}$
has nonzero constant term $-2$, so arbitrary $a \in \mathbb{C}$ is analytic) or $a \in \mathbb{N}$
is a nonnegative integer order. -/
def IsRegularGenocchiOrder (a lam : ℂ) : Prop :=
  lam = -1 ∨ ∃ r : ℕ, a = r

@[simp]
theorem isRegularGenocchiOrder_iff (a lam : ℂ) :
    IsRegularGenocchiOrder a lam ↔ lam = -1 ∨ ∃ r : ℕ, a = r := Iff.rfl

/-- Formal power series for $\left(\frac{2X}{\lambda e^X + 1}\right)^a \in
\mathbb{C}\llbracket X \rrbracket$ on `IsRegularGenocchiOrder`. -/
noncomputable def apostolGenocchiKernelPow (a lam : ℂ) : PowerSeries ℂ := by
  classical
  exact if lam = -1 then
    PowerSeries.C ((-2 : ℂ) ^ a) * PowerSeries.oneAddPow a (bernoulliPowerSeries ℂ - 1)
  else if h : ∃ r : ℕ, a = r then
    (PowerSeries.X * PowerSeries.apostolEulerNumberSeries lam) ^ h.choose
  else 0

/-- At $\lambda = -1$, `apostolGenocchiKernelPow a (-1)` equals
`PowerSeries.C ((-2 : ℂ) ^ a) * PowerSeries.oneAddPow a (bernoulliPowerSeries ℂ - 1)`,
avoiding non-unit inverse totalization. -/
@[simp]
theorem apostolGenocchiKernelPow_neg_one (a : ℂ) :
    apostolGenocchiKernelPow a (-1) =
      PowerSeries.C ((-2 : ℂ) ^ a) * PowerSeries.oneAddPow a (bernoulliPowerSeries ℂ - 1) := by
  simp [apostolGenocchiKernelPow]

/-- For $\lambda \ne -1$ and nonnegative integer order $r \in \mathbb{N}$,
`apostolGenocchiKernelPow r lam` equals `(X * PowerSeries.apostolEulerNumberSeries lam) ^ r`. -/
theorem apostolGenocchiKernelPow_of_ne_neg_one_natCast {lam : ℂ} (hlam : lam ≠ -1) (r : ℕ) :
    apostolGenocchiKernelPow (r : ℂ) lam =
      (PowerSeries.X * PowerSeries.apostolEulerNumberSeries lam) ^ r := by
  classical
  have hex : ∃ s : ℕ, (r : ℂ) = s := ⟨r, rfl⟩
  have hchoose : hex.choose = r := Nat.cast_injective hex.choose_spec.symm
  dsimp only [apostolGenocchiKernelPow]
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlam, dite_eq_left_of_eq_true (eq_true hex), hchoose]

/-- At order $a = 0$, `apostolGenocchiKernelPow 0 lam = 1` for every $\lambda \in \mathbb{C}$. -/
@[simp]
theorem apostolGenocchiKernelPow_zero (lam : ℂ) :
    apostolGenocchiKernelPow 0 lam = 1 := by
  rcases eq_or_ne lam (-1) with rfl | hlam
  · have hs : HasSubst (bernoulliPowerSeries ℂ - 1) :=
      HasSubst.of_constantCoeff_zero' constantCoeff_bernoulliPowerSeries_sub_one
    rw [apostolGenocchiKernelPow_neg_one, Complex.cpow_zero, map_one,
      PowerSeries.oneAddPow_zero hs, mul_one]
  · simpa using apostolGenocchiKernelPow_of_ne_neg_one_natCast hlam 0

/-- Order-addition law for `apostolGenocchiKernelPow` on `IsRegularGenocchiOrder`. -/
theorem apostolGenocchiKernelPow_add {a b lam : ℂ}
    (ha : IsRegularGenocchiOrder a lam) (hb : IsRegularGenocchiOrder b lam) :
    apostolGenocchiKernelPow (a + b) lam =
      apostolGenocchiKernelPow a lam * apostolGenocchiKernelPow b lam := by
  rcases eq_or_ne lam (-1) with rfl | hlam
  · have hs : HasSubst (bernoulliPowerSeries ℂ - 1) :=
      HasSubst.of_constantCoeff_zero' constantCoeff_bernoulliPowerSeries_sub_one
    simp only [apostolGenocchiKernelPow_neg_one]
    rw [Complex.cpow_add _ _ (by norm_num : (-2 : ℂ) ≠ 0), map_mul,
      PowerSeries.oneAddPow_add a b hs]
    ring
  · rcases ha with rfl | ⟨r1, rfl⟩
    · exact absurd rfl hlam
    · rcases hb with rfl | ⟨r2, rfl⟩
      · exact absurd rfl hlam
      · rw [← Nat.cast_add, apostolGenocchiKernelPow_of_ne_neg_one_natCast hlam (r1 + r2),
          apostolGenocchiKernelPow_of_ne_neg_one_natCast hlam r1,
          apostolGenocchiKernelPow_of_ne_neg_one_natCast hlam r2, pow_add]

/-- Defining denominator relation $(\lambda e^X + 1)^r \cdot
\mathrm{apostolGenocchiKernelPow}(r, \lambda) = (2 X)^r$ holding unconditionally for all
$r \in \mathbb{N}$ and all $\lambda \in \mathbb{C}$ (including $\lambda = -1$). -/
theorem apostolGenocchiKernelPow_natCast_mul (r : ℕ) (lam : ℂ) :
    (PowerSeries.C lam * PowerSeries.exp ℂ + 1) ^ r * apostolGenocchiKernelPow (r : ℂ) lam =
      (2 * PowerSeries.X) ^ r := by
  rcases eq_or_ne lam (-1) with rfl | hlam
  · rw [apostolGenocchiKernelPow_neg_one, Complex.cpow_natCast,
      PowerSeries.oneAddPow_natCast r constantCoeff_bernoulliPowerSeries_sub_one,
      add_sub_cancel, map_pow, ← mul_pow, ← mul_pow]
    have hbase : (PowerSeries.C (-1 : ℂ) * PowerSeries.exp ℂ + 1) *
        (PowerSeries.C (-2 : ℂ) * bernoulliPowerSeries ℂ) = 2 * PowerSeries.X := by
      calc (PowerSeries.C (-1 : ℂ) * PowerSeries.exp ℂ + 1) *
            (PowerSeries.C (-2 : ℂ) * bernoulliPowerSeries ℂ)
          = 2 * (bernoulliPowerSeries ℂ * (PowerSeries.exp ℂ - 1)) := by
            simp only [map_neg, map_one, map_ofNat]
            ring
        _ = 2 * PowerSeries.X := by rw [bernoulliPowerSeries_mul_exp_sub_one]
    rw [hbase]
  · rw [apostolGenocchiKernelPow_of_ne_neg_one_natCast hlam r, ← mul_pow]
    have hbase : (PowerSeries.C lam * PowerSeries.exp ℂ + 1) *
        (PowerSeries.X * PowerSeries.apostolEulerNumberSeries lam) = 2 * PowerSeries.X := by
      calc (PowerSeries.C lam * PowerSeries.exp ℂ + 1) *
            (PowerSeries.X * PowerSeries.apostolEulerNumberSeries lam)
          = ((PowerSeries.C lam * PowerSeries.exp ℂ + 1) *
              PowerSeries.apostolEulerNumberSeries lam) * PowerSeries.X := by ring
        _ = 2 * PowerSeries.X := by rw [PowerSeries.mul_apostolEulerNumberSeries hlam]
    rw [hbase]

/-- At order $a = 1$ and $\lambda = 1$, `apostolGenocchiKernelPow 1 1` coincides with the
canonical Genocchi generating series `PowerSeries.genocchi ℂ`. -/
theorem apostolGenocchiKernelPow_one_one :
    apostolGenocchiKernelPow 1 1 = PowerSeries.genocchi ℂ := by
  have h1 := apostolGenocchiKernelPow_natCast_mul 1 1
  rw [Nat.cast_one, pow_one, pow_one, map_one, one_mul] at h1
  have h2 : (PowerSeries.exp ℂ + 1) * PowerSeries.genocchi ℂ = 2 * PowerSeries.X := by
    simpa [nsmul_eq_mul] using (PowerSeries.exp_add_one_mul_genocchi (A := ℂ))
  have hu : IsUnit (PowerSeries.exp ℂ + 1) := by
    rw [isUnit_iff_constantCoeff, map_add, constantCoeff_exp, map_one]
    exact IsUnit.mk0 _ (by norm_num)
  exact hu.mul_left_cancel (h1.trans h2.symm)

/-- For nonnegative integer order $r \in \mathbb{N}$ and $\lambda = 1$,
`apostolGenocchiKernelPow r 1` equals `PowerSeries.genocchi ℂ ^ r`. -/
theorem apostolGenocchiKernelPow_natCast_one (r : ℕ) :
    apostolGenocchiKernelPow (r : ℂ) 1 = PowerSeries.genocchi ℂ ^ r := by
  have h1 := apostolGenocchiKernelPow_of_ne_neg_one_natCast (by norm_num : (1 : ℂ) ≠ -1) 1
  rw [Nat.cast_one, pow_one, apostolGenocchiKernelPow_one_one] at h1
  rw [apostolGenocchiKernelPow_of_ne_neg_one_natCast (by norm_num : (1 : ℂ) ≠ -1) r, ← h1]

/-- At order $a = 1$ and arbitrary $\lambda \in \mathbb{C}$ (including $\lambda = -1$),
`apostolGenocchiKernelPow 1 lam` coincides with `PowerSeries.apostolGenocchiKernel lam`. -/
theorem apostolGenocchiKernelPow_one (lam : ℂ) :
    apostolGenocchiKernelPow 1 lam = PowerSeries.apostolGenocchiKernel lam := by
  apply PowerSeries.eq_apostolGenocchiKernel_of_mul_eq
  have h1 := apostolGenocchiKernelPow_natCast_mul 1 lam
  rwa [Nat.cast_one, pow_one, pow_one] at h1

/-- For nonnegative integer order $r \in \mathbb{N}$ and arbitrary $\lambda \in \mathbb{C}$,
`apostolGenocchiKernelPow r lam` equals `PowerSeries.apostolGenocchiKernel lam ^ r`. -/
theorem apostolGenocchiKernelPow_natCast (r : ℕ) (lam : ℂ) :
    apostolGenocchiKernelPow (r : ℂ) lam = PowerSeries.apostolGenocchiKernel lam ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.cast_add, Nat.cast_one,
      apostolGenocchiKernelPow_add (Or.inr ⟨r, rfl⟩) (Or.inr ⟨1, Nat.cast_one.symm⟩),
      ih, apostolGenocchiKernelPow_one, pow_succ]

/-- At $\lambda = -1$ and arbitrary complex order $a \in \mathbb{C}$,
`apostolGenocchiKernelPow a (-1)` coincides with
`PowerSeries.C ((-2 : ℂ) ^ a) * PowerSeries.norlundBernoulli a`. -/
theorem apostolGenocchiKernelPow_neg_one_eq_norlundBernoulli (a : ℂ) :
    apostolGenocchiKernelPow a (-1) =
      PowerSeries.C ((-2 : ℂ) ^ a) * PowerSeries.norlundBernoulli a := by
  rw [apostolGenocchiKernelPow_neg_one, ← apostolKernelPow_one_lam_one,
    apostolKernelPow_one_lam_one_eq_norlundBernoulli]

/-- Formal exponential generating series $e^{\gamma X} \left(\frac{2X}{\lambda e^X + 1}\right)^a$
for the generalized Apostol–Genocchi polynomials of order $a \in \mathbb{C}$. -/
noncomputable def genApostolGenocchiSeries (a γ lam : ℂ) : PowerSeries ℂ :=
  PowerSeries.rescale γ (PowerSeries.exp ℂ) * apostolGenocchiKernelPow a lam

/-- Definitional unfolding of `genApostolGenocchiSeries`. -/
theorem genApostolGenocchiSeries_def (a γ lam : ℂ) :
    genApostolGenocchiSeries a γ lam =
      PowerSeries.rescale γ (PowerSeries.exp ℂ) * apostolGenocchiKernelPow a lam := by
  rfl

/-- Generalized Apostol–Genocchi polynomial $\mathcal{G}_n^{(a)}(\gamma; \lambda)$ of order
$a \in \mathbb{C}$. -/
noncomputable def genApostolGenocchiPoly (a γ lam : ℂ) (n : ℕ) : ℂ :=
  (n.factorial : ℂ) * coeff n (genApostolGenocchiSeries a γ lam)

/-- Definitional unfolding of `genApostolGenocchiPoly`. -/
theorem genApostolGenocchiPoly_def (a γ lam : ℂ) (n : ℕ) :
    genApostolGenocchiPoly a γ lam n =
      (n.factorial : ℂ) * coeff n (genApostolGenocchiSeries a γ lam) := by
  rfl

/-- Generalized Apostol–Genocchi number
$\mathcal{G}_n^{(a)}(\lambda) := \mathcal{G}_n^{(a)}(0; \lambda)$ of order $a \in \mathbb{C}$. -/
noncomputable def genApostolGenocchiNumber (a lam : ℂ) (n : ℕ) : ℂ :=
  genApostolGenocchiPoly a 0 lam n

/-- Definitional unfolding of `genApostolGenocchiNumber`. -/
theorem genApostolGenocchiNumber_def (a lam : ℂ) (n : ℕ) :
    genApostolGenocchiNumber a lam n = genApostolGenocchiPoly a 0 lam n := by
  rfl

/-- Generalized Genocchi polynomial $\mathcal{G}_n^{(a)}(\gamma) := \mathcal{G}_n^{(a)}(\gamma; 1)$
of order $a \in \mathbb{C}$. -/
noncomputable def genGenocchiPoly (a γ : ℂ) (n : ℕ) : ℂ :=
  genApostolGenocchiPoly a γ 1 n

/-- Definitional unfolding of `genGenocchiPoly`. -/
theorem genGenocchiPoly_def (a γ : ℂ) (n : ℕ) :
    genGenocchiPoly a γ n = genApostolGenocchiPoly a γ 1 n := by
  rfl

/-- Generalized Genocchi number $\mathcal{G}_n^{(a)} := \mathcal{G}_n^{(a)}(0)$ of order
$a \in \mathbb{C}$. -/
noncomputable def genGenocchiNumber (a : ℂ) (n : ℕ) : ℂ :=
  genApostolGenocchiNumber a 1 n

/-- Definitional unfolding of `genGenocchiNumber`. -/
theorem genGenocchiNumber_def (a : ℂ) (n : ℕ) :
    genGenocchiNumber a n = genApostolGenocchiNumber a 1 n := by
  rfl

/-- At order $a = 1$ and $\lambda = 1$, `genApostolGenocchiSeries 1 γ 1` coincides with the
canonical `PowerSeries.genocchiPoly γ`. -/
theorem genApostolGenocchiSeries_one_one (γ : ℂ) :
    genApostolGenocchiSeries 1 γ 1 = PowerSeries.genocchiPoly γ := by
  rw [genApostolGenocchiSeries_def, apostolGenocchiKernelPow_one_one, mul_comm,
    ← PowerSeries.genocchiPoly_eq_genocchi_mul_rescale_exp]

/-- At order $a = 1$ and $\lambda = 1$, `genApostolGenocchiPoly 1 γ 1 n` coincides with the
canonical Genocchi polynomial `Polynomial.aeval γ (Polynomial.genocchi n)`. -/
theorem genApostolGenocchiPoly_one_one (γ : ℂ) (n : ℕ) :
    genApostolGenocchiPoly 1 γ 1 n = Polynomial.aeval γ (Polynomial.genocchi n) := by
  rw [genApostolGenocchiPoly_def, genApostolGenocchiSeries_one_one,
    PowerSeries.coeff_genocchiPoly, Algebra.smul_def, map_inv₀, map_natCast,
    mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]

/-- At order $a = 1$, `genGenocchiPoly 1 γ n` coincides with the canonical Genocchi polynomial
`Polynomial.aeval γ (Polynomial.genocchi n)`. -/
theorem genGenocchiPoly_one (γ : ℂ) (n : ℕ) :
    genGenocchiPoly 1 γ n = Polynomial.aeval γ (Polynomial.genocchi n) :=
  genApostolGenocchiPoly_one_one γ n

/-- At order $a = 1$ and $\lambda = 1$, `genApostolGenocchiNumber 1 1 n` coincides with the
canonical `genocchiNumber n`. -/
theorem genApostolGenocchiNumber_one_one (n : ℕ) :
    genApostolGenocchiNumber 1 1 n = algebraMap ℚ ℂ (genocchiNumber n) := by
  rw [genApostolGenocchiNumber_def, genApostolGenocchiPoly_one_one, Polynomial.aeval_genocchi_zero]

/-- At $\lambda = -1$ and $a = 1$, `genApostolGenocchiPoly 1 γ (-1) 0 = -2 ≠ 0`, confirming that
$\frac{2X}{-e^X + 1} = -2\frac{X}{e^X - 1}$ is non-vanishing at $X = 0$. -/
theorem genApostolGenocchiPoly_one_neg_one_zero (γ : ℂ) :
    genApostolGenocchiPoly 1 γ (-1) 0 = -2 := by
  rw [genApostolGenocchiPoly_def, genApostolGenocchiSeries_def, coeff_zero_eq_constantCoeff,
    map_mul, ← coeff_zero_eq_constantCoeff_apply, coeff_rescale, pow_zero, one_mul,
    coeff_zero_eq_constantCoeff, constantCoeff_exp, one_mul, apostolGenocchiKernelPow_neg_one,
    map_mul, constantCoeff_C, Complex.cpow_one,
    PowerSeries.constantCoeff_oneAddPow 1 constantCoeff_bernoulliPowerSeries_sub_one]
  norm_num

/-- For nonnegative integer order $r \in \mathbb{N}$ and arbitrary $\lambda \in \mathbb{C}$,
`genApostolGenocchiSeries r γ lam` coincides with `PowerSeries.apostolGenocchiPoly r lam γ`. -/
theorem genApostolGenocchiSeries_natCast (r : ℕ) (γ lam : ℂ) :
    genApostolGenocchiSeries (r : ℂ) γ lam = PowerSeries.apostolGenocchiPoly r lam γ := by
  rw [genApostolGenocchiSeries_def, apostolGenocchiKernelPow_natCast, mul_comm,
    ← PowerSeries.apostolGenocchiPoly_def]

/-- Bridge from `genApostolGenocchiPoly r γ lam n` to
`Polynomial.aeval γ (Polynomial.apostolGenocchi r lam n)`. -/
theorem genApostolGenocchiPoly_natCast (r : ℕ) (γ lam : ℂ) (n : ℕ) :
    genApostolGenocchiPoly (r : ℂ) γ lam n =
      Polynomial.aeval γ (Polynomial.apostolGenocchi r lam n) := by
  rw [genApostolGenocchiPoly_def, genApostolGenocchiSeries_natCast,
    PowerSeries.coeff_apostolGenocchiPoly,
    mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]

/-- Bridge from `genApostolGenocchiNumber r lam n` to `apostolGenocchiNumber r lam n`. -/
theorem genApostolGenocchiNumber_natCast (r : ℕ) (lam : ℂ) (n : ℕ) :
    genApostolGenocchiNumber (r : ℂ) lam n = apostolGenocchiNumber r lam n := by
  rw [genApostolGenocchiNumber_def, genApostolGenocchiPoly_natCast,
    Polynomial.aeval_apostolGenocchi_zero]

end ApostolGenocchiOrder

/-! ### Companion Apostol–Euler and Apostol–Genocchi poly-Daehee and Daehee families -/

section CompanionPolyDaeheeFamilies

/-- Formal exponential generating series
$(1 + X)^{\gamma} \frac{\log(1 + X)}{\mathrm{Li}_k(1 - e^{-X})} e^{\eta X}
\left(\frac{2}{\lambda e^X + 1}\right)^a$ for the Apostol–Euler-based poly-Daehee polynomials
${}_{\mathcal{E}} \mathfrak{D}_{n, a}^{(k)}(\gamma, \eta; \lambda)$ of order $a \in \mathbb{C}$. -/
noncomputable def apostolEulerPolyDaeheeSeries (k : ℤ) (a γ η lam : ℂ) : PowerSeries ℂ :=
  PowerSeries.binomialSeries ℂ γ * polyDaeheeKernel ℂ k *
    PowerSeries.rescale η (PowerSeries.exp ℂ) * apostolEulerKernelPow a lam

/-- Definitional unfolding of `apostolEulerPolyDaeheeSeries`. -/
theorem apostolEulerPolyDaeheeSeries_def (k : ℤ) (a γ η lam : ℂ) :
    apostolEulerPolyDaeheeSeries k a γ η lam =
      PowerSeries.binomialSeries ℂ γ * polyDaeheeKernel ℂ k *
        PowerSeries.rescale η (PowerSeries.exp ℂ) * apostolEulerKernelPow a lam := by
  rfl

/-- Apostol–Euler-based poly-Daehee polynomial
${}_{\mathcal{E}} \mathfrak{D}_{n, a}^{(k)}(\gamma, \eta; \lambda)$ of order $a \in \mathbb{C}$. -/
noncomputable def apostolEulerPolyDaehee (k : ℤ) (a γ η lam : ℂ) (n : ℕ) : ℂ :=
  (n.factorial : ℂ) * coeff n (apostolEulerPolyDaeheeSeries k a γ η lam)

/-- Definitional unfolding of `apostolEulerPolyDaehee`. -/
theorem apostolEulerPolyDaehee_def (k : ℤ) (a γ η lam : ℂ) (n : ℕ) :
    apostolEulerPolyDaehee k a γ η lam n =
      (n.factorial : ℂ) * coeff n (apostolEulerPolyDaeheeSeries k a γ η lam) := by
  rfl

/-- For $\lambda \ne -1$ and complex order $a \in \mathbb{C}$, `apostolEulerPolyDaeheeSeries`
expands with the unit-normalized power $\left(\frac{2}{\lambda + 1}\right)^a
\mathrm{PowerSeries.oneAddPow}(a, \mathrm{normApostolEulerSeries}(\lambda) - 1)$. -/
theorem apostolEulerPolyDaeheeSeries_of_ne_neg_one (k : ℤ) (a γ η : ℂ) {lam : ℂ}
    (hlam : lam ≠ -1) :
    apostolEulerPolyDaeheeSeries k a γ η lam =
      PowerSeries.binomialSeries ℂ γ * polyDaeheeKernel ℂ k *
        PowerSeries.rescale η (PowerSeries.exp ℂ) *
        (PowerSeries.C ((2 / (lam + 1)) ^ a) *
          PowerSeries.oneAddPow a (normApostolEulerSeries lam - 1)) := by
  rw [apostolEulerPolyDaeheeSeries_def, apostolEulerKernelPow_of_ne_neg_one hlam]

/-- For $\lambda \ne -1$ and nonnegative integer order $r \in \mathbb{N}$,
`apostolEulerPolyDaeheeSeries` factors through `PowerSeries.apostolEulerNumberSeries lam ^ r`. -/
theorem apostolEulerPolyDaeheeSeries_natCast (k : ℤ) (r : ℕ) (γ η : ℂ) {lam : ℂ}
    (hlam : lam ≠ -1) :
    apostolEulerPolyDaeheeSeries k (r : ℂ) γ η lam =
      PowerSeries.binomialSeries ℂ γ * polyDaeheeKernel ℂ k *
        PowerSeries.rescale η (PowerSeries.exp ℂ) *
        PowerSeries.apostolEulerNumberSeries lam ^ r := by
  rw [apostolEulerPolyDaeheeSeries_def, apostolEulerKernelPow_natCast hlam]

/-- At order $a = 1$ and $\lambda \ne -1$, `apostolEulerPolyDaeheeSeries` factors through the
canonical `PowerSeries.apostolEulerPoly lam η`. -/
theorem apostolEulerPolyDaeheeSeries_order_one (k : ℤ) (γ η : ℂ) {lam : ℂ} (hlam : lam ≠ -1) :
    apostolEulerPolyDaeheeSeries k 1 γ η lam =
      PowerSeries.binomialSeries ℂ γ * polyDaeheeKernel ℂ k *
        PowerSeries.apostolEulerPoly lam η := by
  rw [apostolEulerPolyDaeheeSeries_def, mul_assoc, ← genApostolEulerSeries_def,
    genApostolEulerSeries_one hlam]

/-- At $\lambda = 1$ and arbitrary complex order $a \in \mathbb{C}$,
`apostolEulerPolyDaeheeSeries` factors through `PowerSeries.norlundEulerPoly a η`. -/
theorem apostolEulerPolyDaeheeSeries_lam_one (k : ℤ) (a γ η : ℂ) :
    apostolEulerPolyDaeheeSeries k a γ η 1 =
      PowerSeries.binomialSeries ℂ γ * polyDaeheeKernel ℂ k *
        PowerSeries.norlundEulerPoly a η := by
  rw [apostolEulerPolyDaeheeSeries_def, mul_assoc, ← genApostolEulerSeries_def,
    genApostolEulerSeries_lam_one]

/-- At $k = 1$ and $\lambda \ne -1$, `apostolEulerPolyDaeheeSeries` specializes to the order-$a$
Apostol–Euler-based Daehee generating series
$(1 + X)^{\gamma} \frac{\log(1 + X)}{X} e^{\eta X} \left(\frac{2}{\lambda e^X + 1}\right)^a$. -/
theorem apostolEulerDaeheeSeries_of_ne_neg_one (a γ η : ℂ) {lam : ℂ} (hlam : lam ≠ -1) :
    apostolEulerPolyDaeheeSeries 1 a γ η lam =
      PowerSeries.binomialSeries ℂ γ * PowerSeries.daehee ℂ *
        PowerSeries.rescale η (PowerSeries.exp ℂ) *
        (PowerSeries.C ((2 / (lam + 1)) ^ a) *
          PowerSeries.oneAddPow a (normApostolEulerSeries lam - 1)) := by
  rw [apostolEulerPolyDaeheeSeries_of_ne_neg_one 1 a γ η hlam, polyDaeheeKernel_one]

/-- At $k = 1$, $\lambda \ne -1$, and nonnegative integer order $r \in \mathbb{N}$,
`apostolEulerPolyDaeheeSeries` specializes to the Apostol–Euler-based Daehee generating series
with factor `PowerSeries.apostolEulerNumberSeries lam ^ r`. -/
theorem apostolEulerDaeheeSeries_natCast (r : ℕ) (γ η : ℂ) {lam : ℂ} (hlam : lam ≠ -1) :
    apostolEulerPolyDaeheeSeries 1 (r : ℂ) γ η lam =
      PowerSeries.binomialSeries ℂ γ * PowerSeries.daehee ℂ *
        PowerSeries.rescale η (PowerSeries.exp ℂ) *
        PowerSeries.apostolEulerNumberSeries lam ^ r := by
  rw [apostolEulerPolyDaeheeSeries_natCast 1 r γ η hlam, polyDaeheeKernel_one]

/-- Degree-zero evaluation ${}_{\mathcal{E}} \mathfrak{D}_{0, a}^{(k)}(\gamma, \eta; \lambda) =
\left(\frac{2}{\lambda + 1}\right)^a$ for $\lambda \ne -1$ (nonzero for all $a \in \mathbb{C}$). -/
theorem apostolEulerPolyDaehee_zero_deg (k : ℤ) (a γ η : ℂ) {lam : ℂ} (hlam : lam ≠ -1) :
    apostolEulerPolyDaehee k a γ η lam 0 = (2 / (lam + 1)) ^ a := by
  have hc0 : constantCoeff (PowerSeries.binomialSeries ℂ γ) = 1 := by simp
  have he0 : constantCoeff (PowerSeries.rescale η (PowerSeries.exp ℂ)) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale, pow_zero, one_mul,
      coeff_zero_eq_constantCoeff, constantCoeff_exp]
  rw [apostolEulerPolyDaehee_def, apostolEulerPolyDaeheeSeries_def, Nat.factorial_zero,
    Nat.cast_one, one_mul, coeff_zero_eq_constantCoeff, map_mul, map_mul, map_mul, hc0,
    constantCoeff_polyDaeheeKernel, he0, constantCoeff_apostolEulerKernelPow hlam]
  ring

/-- Formal exponential generating series
$(1 + X)^{\gamma} \frac{\log(1 + X)}{\mathrm{Li}_k(1 - e^{-X})} e^{\eta X}
\left(\frac{2X}{\lambda e^X + 1}\right)^a$ for the Apostol–Genocchi-based poly-Daehee polynomials
${}_{\mathcal{G}} \mathfrak{D}_{n, a}^{(k)}(\gamma, \eta; \lambda)$ of order $a \in \mathbb{C}$. -/
noncomputable def apostolGenocchiPolyDaeheeSeries (k : ℤ) (a γ η lam : ℂ) : PowerSeries ℂ :=
  PowerSeries.binomialSeries ℂ γ * polyDaeheeKernel ℂ k *
    PowerSeries.rescale η (PowerSeries.exp ℂ) * apostolGenocchiKernelPow a lam

/-- Definitional unfolding of `apostolGenocchiPolyDaeheeSeries`. -/
theorem apostolGenocchiPolyDaeheeSeries_def (k : ℤ) (a γ η lam : ℂ) :
    apostolGenocchiPolyDaeheeSeries k a γ η lam =
      PowerSeries.binomialSeries ℂ γ * polyDaeheeKernel ℂ k *
        PowerSeries.rescale η (PowerSeries.exp ℂ) * apostolGenocchiKernelPow a lam := by
  rfl

/-- Apostol–Genocchi-based poly-Daehee polynomial
${}_{\mathcal{G}} \mathfrak{D}_{n, a}^{(k)}(\gamma, \eta; \lambda)$ of order $a \in \mathbb{C}$. -/
noncomputable def apostolGenocchiPolyDaehee (k : ℤ) (a γ η lam : ℂ) (n : ℕ) : ℂ :=
  (n.factorial : ℂ) * coeff n (apostolGenocchiPolyDaeheeSeries k a γ η lam)

/-- Definitional unfolding of `apostolGenocchiPolyDaehee`. -/
theorem apostolGenocchiPolyDaehee_def (k : ℤ) (a γ η lam : ℂ) (n : ℕ) :
    apostolGenocchiPolyDaehee k a γ η lam n =
      (n.factorial : ℂ) * coeff n (apostolGenocchiPolyDaeheeSeries k a γ η lam) := by
  rfl

/-- For $\lambda \ne -1$ and nonnegative integer order $r \in \mathbb{N}$,
`apostolGenocchiPolyDaeheeSeries` expands with `(X * PowerSeries.apostolEulerNumberSeries lam) ^ r`.
-/
theorem apostolGenocchiPolyDaeheeSeries_natCast_of_ne_neg_one (k : ℤ) (r : ℕ) (γ η : ℂ) {lam : ℂ}
    (hlam : lam ≠ -1) :
    apostolGenocchiPolyDaeheeSeries k (r : ℂ) γ η lam =
      PowerSeries.binomialSeries ℂ γ * polyDaeheeKernel ℂ k *
        PowerSeries.rescale η (PowerSeries.exp ℂ) *
        (PowerSeries.X * PowerSeries.apostolEulerNumberSeries lam) ^ r := by
  rw [apostolGenocchiPolyDaeheeSeries_def, apostolGenocchiKernelPow_of_ne_neg_one_natCast hlam r]

/-- At $\lambda = 1$ and nonnegative integer order $r \in \mathbb{N}$,
`apostolGenocchiPolyDaeheeSeries` factors through `PowerSeries.genocchi ℂ ^ r`. -/
theorem apostolGenocchiPolyDaeheeSeries_lam_one_natCast (k : ℤ) (r : ℕ) (γ η : ℂ) :
    apostolGenocchiPolyDaeheeSeries k (r : ℂ) γ η 1 =
      PowerSeries.binomialSeries ℂ γ * polyDaeheeKernel ℂ k *
        PowerSeries.rescale η (PowerSeries.exp ℂ) * PowerSeries.genocchi ℂ ^ r := by
  rw [apostolGenocchiPolyDaeheeSeries_def, apostolGenocchiKernelPow_natCast_one]

/-- At $\lambda = 1$ and order $a = 1$, `apostolGenocchiPolyDaeheeSeries` factors through the
canonical Genocchi polynomial generating series `PowerSeries.genocchiPoly η`. -/
theorem apostolGenocchiPolyDaeheeSeries_lam_one_order_one (k : ℤ) (γ η : ℂ) :
    apostolGenocchiPolyDaeheeSeries k 1 γ η 1 =
      PowerSeries.binomialSeries ℂ γ * polyDaeheeKernel ℂ k * PowerSeries.genocchiPoly η := by
  rw [apostolGenocchiPolyDaeheeSeries_def, mul_assoc, ← genApostolGenocchiSeries_def,
    genApostolGenocchiSeries_one_one]

/-- At $\lambda = -1$ and arbitrary complex order $a \in \mathbb{C}$,
`apostolGenocchiPolyDaeheeSeries` expands via $(-2)^a \left(\frac{X}{e^X - 1}\right)^a$,
factoring through `PowerSeries.norlundBernoulli a`. -/
theorem apostolGenocchiPolyDaeheeSeries_neg_one (k : ℤ) (a γ η : ℂ) :
    apostolGenocchiPolyDaeheeSeries k a γ η (-1) =
      PowerSeries.binomialSeries ℂ γ * polyDaeheeKernel ℂ k *
        PowerSeries.rescale η (PowerSeries.exp ℂ) *
        (PowerSeries.C ((-2 : ℂ) ^ a) * PowerSeries.norlundBernoulli a) := by
  rw [apostolGenocchiPolyDaeheeSeries_def, apostolGenocchiKernelPow_neg_one_eq_norlundBernoulli]

/-- For nonnegative integer order $r \in \mathbb{N}$ and arbitrary $\lambda \in \mathbb{C}$,
`apostolGenocchiPolyDaeheeSeries` factors through `PowerSeries.apostolGenocchiPoly r lam η`. -/
theorem apostolGenocchiPolyDaeheeSeries_natCast (k : ℤ) (r : ℕ) (γ η lam : ℂ) :
    apostolGenocchiPolyDaeheeSeries k (r : ℂ) γ η lam =
      PowerSeries.binomialSeries ℂ γ * polyDaeheeKernel ℂ k *
        PowerSeries.apostolGenocchiPoly r lam η := by
  rw [apostolGenocchiPolyDaeheeSeries_def, mul_assoc, ← genApostolGenocchiSeries_def,
    genApostolGenocchiSeries_natCast]

/-- At $k = 1$, $\lambda \ne -1$, and nonnegative integer order $r \in \mathbb{N}$,
`apostolGenocchiPolyDaeheeSeries` specializes to the Apostol–Genocchi-based Daehee generating
series $(1 + X)^{\gamma} \frac{\log(1 + X)}{X} e^{\eta X}
\left(\frac{2X}{\lambda e^X + 1}\right)^r$. -/
theorem apostolGenocchiDaeheeSeries_natCast_of_ne_neg_one (r : ℕ) (γ η : ℂ) {lam : ℂ}
    (hlam : lam ≠ -1) :
    apostolGenocchiPolyDaeheeSeries 1 (r : ℂ) γ η lam =
      PowerSeries.binomialSeries ℂ γ * PowerSeries.daehee ℂ *
        PowerSeries.rescale η (PowerSeries.exp ℂ) *
        (PowerSeries.X * PowerSeries.apostolEulerNumberSeries lam) ^ r := by
  rw [apostolGenocchiPolyDaeheeSeries_natCast_of_ne_neg_one 1 r γ η hlam, polyDaeheeKernel_one]

/-- At $k = 1, \lambda = 1, a = 1$, `apostolGenocchiPolyDaeheeSeries` specializes to the
Genocchi-based Daehee generating series
$(1 + X)^{\gamma} \frac{\log(1 + X)}{X} \mathrm{genocchiPoly}(\eta)$. -/
theorem apostolGenocchiDaeheeSeries_lam_one_order_one (γ η : ℂ) :
    apostolGenocchiPolyDaeheeSeries 1 1 γ η 1 =
      PowerSeries.binomialSeries ℂ γ * PowerSeries.daehee ℂ * PowerSeries.genocchiPoly η := by
  rw [apostolGenocchiPolyDaeheeSeries_lam_one_order_one 1 γ η, polyDaeheeKernel_one]

/-- At $k = 1, \lambda = -1$, and arbitrary complex order $a \in \mathbb{C}$,
`apostolGenocchiPolyDaeheeSeries` specializes to the Apostol–Genocchi-based Daehee generating
series with Nörlund Bernoulli factor
`PowerSeries.C ((-2 : ℂ) ^ a) * PowerSeries.norlundBernoulli a`. -/
theorem apostolGenocchiDaeheeSeries_neg_one (a γ η : ℂ) :
    apostolGenocchiPolyDaeheeSeries 1 a γ η (-1) =
      PowerSeries.binomialSeries ℂ γ * PowerSeries.daehee ℂ *
        PowerSeries.rescale η (PowerSeries.exp ℂ) *
        (PowerSeries.C ((-2 : ℂ) ^ a) * PowerSeries.norlundBernoulli a) := by
  rw [apostolGenocchiPolyDaeheeSeries_neg_one 1 a γ η, polyDaeheeKernel_one]

/-- At $\lambda = -1$, degree-zero evaluation gives
${}_{\mathcal{G}} \mathfrak{D}_{0, 1}^{(k)}(\gamma, \eta; -1) = -2 \ne 0$. -/
theorem apostolGenocchiPolyDaehee_neg_one_zero_deg (k : ℤ) (γ η : ℂ) :
    apostolGenocchiPolyDaehee k 1 γ η (-1) 0 = -2 := by
  have hc0 : constantCoeff (PowerSeries.binomialSeries ℂ γ) = 1 := by simp
  have he0 : constantCoeff (PowerSeries.rescale η (PowerSeries.exp ℂ)) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale, pow_zero, one_mul,
      coeff_zero_eq_constantCoeff, constantCoeff_exp]
  rw [apostolGenocchiPolyDaehee_def, apostolGenocchiPolyDaeheeSeries_neg_one, Nat.factorial_zero,
    Nat.cast_one, one_mul, coeff_zero_eq_constantCoeff, map_mul, map_mul, map_mul, hc0,
    constantCoeff_polyDaeheeKernel, he0, map_mul, constantCoeff_C, Complex.cpow_one,
    PowerSeries.constantCoeff_norlundBernoulli]
  norm_num

/-- Nonzero degree-one evaluation ${}_{\mathcal{G}} \mathfrak{D}_{1, 1}^{(1)}(0, 0; 1) = 1$. -/
theorem apostolGenocchiPolyDaehee_one_one_deg_one :
    apostolGenocchiPolyDaehee 1 1 0 0 1 1 = 1 := by
  rw [apostolGenocchiPolyDaehee_def, apostolGenocchiDaeheeSeries_lam_one_order_one,
    PowerSeries.binomialSeries_zero, one_mul, PowerSeries.genocchiPoly_zero,
    factorial_mul_coeff_mul, Finset.sum_range_succ, Finset.sum_range_one, Nat.sub_zero,
    Nat.sub_self, coeff_daehee, coeff_daehee, daeheeNumber_zero, daeheeNumber_one,
    PowerSeries.coeff_genocchi, PowerSeries.coeff_genocchi, genocchiNumber_zero,
    genocchiNumber_one]
  norm_num

end CompanionPolyDaeheeFamilies

end Papers.arxiv_2104_02812
