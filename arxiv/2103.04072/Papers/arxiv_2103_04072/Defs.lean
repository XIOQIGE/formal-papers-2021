module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Song-Liang Qiu, Qi Bao, Xiao-Yan Ma,
   Hong-Biao Jiang, "On a Conjecture Concerning the Approximates of Complete Elliptic Integral
   of the First Kind by Inverse Hyperbolic Tangent", arXiv:2103.04072,
   https://arxiv.org/abs/2103.04072. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.CentralBinom
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Legendre

/-!
# Definitions for Approximations of the Complete Elliptic Integral of the First Kind

This module defines the sequences, hypergeometric specializations, auxiliary real functions,
constants, and conjecture predicates appearing in Song-Liang Qiu, Qi Bao, Xiao-Yan Ma, and
Hong-Biao Jiang (`arXiv:2103.04072`), stated directly on the canonical carriers
`TauCeti.Real.legendreK`, `TauCeti.Real.legendreEc`, `Real.artanh`, `ordinaryHypergeometric`,
and `Real.centralBinomHalf`.

## Main declarations

* `Papers.«arxiv-2103.04072».seqA`, `Papers.«arxiv-2103.04072».seqATilde`: central-binomial
  squared sequence $a_n = ((1/2)_n / n!)^2$ and residual sequence $\tilde{a}_n$.
* `Papers.«arxiv-2103.04072».funF0`, `Papers.«arxiv-2103.04072».funF1`,
  `Papers.«arxiv-2103.04072».funG0`, `Papers.«arxiv-2103.04072».funG1`: Gaussian hypergeometric
  functions $F_0, F_1, G_0, G_1$.
* `Papers.«arxiv-2103.04072».funG`, `Papers.«arxiv-2103.04072».funF`,
  `Papers.«arxiv-2103.04072».funGParam`, `Papers.«arxiv-2103.04072».funG1Sec1`–`funG4Sec1`,
  `Papers.«arxiv-2103.04072».funH1`–`funH4`: main functions of Section 1.
* `Papers.«arxiv-2103.04072».funf1`–`funf25`, `Papers.«arxiv-2103.04072».seqB`,
  `Papers.«arxiv-2103.04072».seqC`, `Papers.«arxiv-2103.04072».seqCTilde`,
  `Papers.«arxiv-2103.04072».seqD`: preliminary and elliptic-integral functions and sequences of
  Sections 2 and 3.
* `Papers.«arxiv-2103.04072».funh5`–`funh13`, `Papers.«arxiv-2103.04072».Conjecture5_1`:
  comparison functions and open conjecture of Section 5.

## Source correspondence

* `main.tex` (`arXiv:2103.04072`):
  - Section 1 (`\label{Sec1}`): `\eqref{K}`–`\eqref{G0G1}`, Theorems `\ref{Th1}`–`\ref{Th3}`.
  - Section 2 (`\label{Sec2}`): Lemmas `\ref{Lem1}`–`\ref{Lem4}`.
  - Section 3 (`\label{Sec3}`): Theorems `\ref{Th4}`–`\ref{Th5}`, Corollary `\ref{Col1}`.
  - Section 5 (`\label{Sec5}`): Remarks (i)–(vii) and Conjecture `\ref{Conj}`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2103_04072

open Finset Set
open scoped Nat

/-! ### Core Sequences and Hypergeometric Functions -/

/-- Complementary modulus $r' = \sqrt{1 - r^2}$. -/
def compModulus (r : ℝ) : ℝ := √(1 - r ^ 2)

lemma compModulus_def (r : ℝ) : compModulus r = √(1 - r ^ 2) := rfl

/-- Squared normalized central binomial sequence $a_n = ((1/2)_n / n!)^2$. -/
def seqA (n : ℕ) : ℝ := (Real.centralBinomHalf n) ^ 2

lemma seqA_def (n : ℕ) : seqA n = (Real.centralBinomHalf n) ^ 2 := rfl

/-- Residual series coefficients $\tilde{a}_n = \frac{3}{4(2n+1)} - a_n$. -/
def seqATilde (n : ℕ) : ℝ := 3 / (4 * (2 * (n : ℝ) + 1)) - seqA n

lemma seqATilde_def (n : ℕ) : seqATilde n = 3 / (4 * (2 * (n : ℝ) + 1)) - seqA n := rfl

/-- Gaussian hypergeometric function $F_0(x) = {}_2F_1(1/2, 1/2; 1; x)$. -/
def funF0 (x : ℝ) : ℝ := ₂F₁ (1 / 2 : ℝ) (1 / 2) 1 x

lemma funF0_def (x : ℝ) : funF0 x = ₂F₁ (1 / 2 : ℝ) (1 / 2) 1 x := rfl

/-- Gaussian hypergeometric function $F_1(x) = {}_2F_1(1/2, 1; 3/2; x)$. -/
def funF1 (x : ℝ) : ℝ := ₂F₁ (1 / 2 : ℝ) 1 (3 / 2) x

lemma funF1_def (x : ℝ) : funF1 x = ₂F₁ (1 / 2 : ℝ) 1 (3 / 2) x := rfl

/-- Gaussian hypergeometric function $G_0(x) = {}_2F_1(1/2, 1/2; 2; x)$. -/
def funG0 (x : ℝ) : ℝ := ₂F₁ (1 / 2 : ℝ) (1 / 2) 2 x

lemma funG0_def (x : ℝ) : funG0 x = ₂F₁ (1 / 2 : ℝ) (1 / 2) 2 x := rfl

/-- Gaussian hypergeometric function $G_1(x) = {}_2F_1(1/2, 1; 5/2; x)$. -/
def funG1 (x : ℝ) : ℝ := ₂F₁ (1 / 2 : ℝ) 1 (5 / 2) x

lemma funG1_def (x : ℝ) : funG1 x = ₂F₁ (1 / 2 : ℝ) 1 (5 / 2) x := rfl

/-! ### Section 1 Functions and Constants -/

/-- Logarithmic ratio $G(r) = \frac{\log(2\mathscr{K}(r)/\pi)}{\log(\mathrm{arth}\,r / r)}$. -/
def funG (r : ℝ) : ℝ :=
  Real.log (2 * TauCeti.Real.legendreK r / Real.pi) / Real.log (Real.artanh r / r)

lemma funG_def (r : ℝ) :
    funG r = Real.log (2 * TauCeti.Real.legendreK r / Real.pi) / Real.log (Real.artanh r / r) :=
  rfl

/-- Normalized exponent excess $f(r) = r^{-2}[G(r) - 3/4]$. -/
def funF (r : ℝ) : ℝ := (funG r - 3 / 4) / r ^ 2

lemma funF_def (r : ℝ) : funF r = (funG r - 3 / 4) / r ^ 2 := rfl

/-- Parametric logarithmic discrepancy $g(r) = (3/4 + c r^2)\log(\mathrm{arth}\,r / r) -
\log(2\mathscr{K}(r)/\pi)$ from Theorem 1.1. -/
def funGParam (c r : ℝ) : ℝ :=
  (3 / 4 + c * r ^ 2) * Real.log (Real.artanh r / r) -
    Real.log (2 * TauCeti.Real.legendreK r / Real.pi)

lemma funGParam_def (c r : ℝ) :
    funGParam c r = (3 / 4 + c * r ^ 2) * Real.log (Real.artanh r / r) -
      Real.log (2 * TauCeti.Real.legendreK r / Real.pi) :=
  rfl

/-- Function $g_1(r) = r^{-2}[\frac{3+r^2}{4}\log(\mathrm{arth}\,r / r) -
\log(2\mathscr{K}(r)/\pi)]$ from Theorem 1.2(1). -/
def funG1Sec1 (r : ℝ) : ℝ :=
  ((3 + r ^ 2) / 4 * Real.log (Real.artanh r / r) -
    Real.log (2 * TauCeti.Real.legendreK r / Real.pi)) / r ^ 2

lemma funG1Sec1_def (r : ℝ) :
    funG1Sec1 r = ((3 + r ^ 2) / 4 * Real.log (Real.artanh r / r) -
      Real.log (2 * TauCeti.Real.legendreK r / Real.pi)) / r ^ 2 :=
  rfl

/-- Function $g_2(r) = g_1(r) / \log(\mathrm{arth}\,r / r)$ from Theorem 1.2(1). -/
def funG2Sec1 (r : ℝ) : ℝ := funG1Sec1 r / Real.log (Real.artanh r / r)

lemma funG2Sec1_def (r : ℝ) : funG2Sec1 r = funG1Sec1 r / Real.log (Real.artanh r / r) := rfl

/-- Function $g_3(r)$ from Theorem 1.2(2). -/
def funG3Sec1 (r : ℝ) : ℝ :=
  (Real.log (2 * TauCeti.Real.legendreK r / Real.pi) -
    (3 / 4 + r ^ 2 / 320) * Real.log (Real.artanh r / r)) /
      (r ^ 2 * Real.log (Real.artanh r / r))

lemma funG3Sec1_def (r : ℝ) :
    funG3Sec1 r = (Real.log (2 * TauCeti.Real.legendreK r / Real.pi) -
      (3 / 4 + r ^ 2 / 320) * Real.log (Real.artanh r / r)) /
        (r ^ 2 * Real.log (Real.artanh r / r)) :=
  rfl

/-- Function $g_4(r)$ from Theorem 1.2(2). -/
def funG4Sec1 (r : ℝ) : ℝ :=
  (Real.log (2 * TauCeti.Real.legendreK r / Real.pi) -
    (3 / 4 + r ^ 2 / 320) * Real.log (Real.artanh r / r)) / r ^ 4

lemma funG4Sec1_def (r : ℝ) :
    funG4Sec1 r = (Real.log (2 * TauCeti.Real.legendreK r / Real.pi) -
      (3 / 4 + r ^ 2 / 320) * Real.log (Real.artanh r / r)) / r ^ 4 :=
  rfl

/-- Function $h_1(r) = r \mathscr{K}(r) / \mathrm{arth}\,r$ from Theorem 1.3(1). -/
def funH1 (r : ℝ) : ℝ := r * TauCeti.Real.legendreK r / Real.artanh r

lemma funH1_def (r : ℝ) : funH1 r = r * TauCeti.Real.legendreK r / Real.artanh r := rfl

/-- Remainder function $h_2(n, r)$ from Theorem 1.3(2). -/
def funH2 (n : ℕ) (r : ℝ) : ℝ :=
  (3 * Real.artanh r / (4 * r) - 2 / Real.pi * TauCeti.Real.legendreK r -
    ∑ k ∈ range (n + 1), seqATilde k * r ^ (2 * k)) / r ^ (2 * (n + 1))

lemma funH2_def (n : ℕ) (r : ℝ) :
    funH2 n r = (3 * Real.artanh r / (4 * r) - 2 / Real.pi * TauCeti.Real.legendreK r -
      ∑ k ∈ range (n + 1), seqATilde k * r ^ (2 * k)) / r ^ (2 * (n + 1)) :=
  rfl

/-- Function $h_3(n, r) = r h_2(n, r) / \mathrm{arth}\,r$ from Theorem 1.3(3). -/
def funH3 (n : ℕ) (r : ℝ) : ℝ := r * funH2 n r / Real.artanh r

lemma funH3_def (n : ℕ) (r : ℝ) : funH3 n r = r * funH2 n r / Real.artanh r := rfl

/-- Function $h_4(r)$ from Theorem 1.3(4). -/
def funH4 (r : ℝ) : ℝ :=
  (Real.pi / 2 * (1 - r ^ 2 / 12 - 91 / 2880 * r ^ 4) -
    r * TauCeti.Real.legendreK r / Real.artanh r) / r ^ 6

lemma funH4_def (r : ℝ) :
    funH4 r = (Real.pi / 2 * (1 - r ^ 2 / 12 - 91 / 2880 * r ^ 4) -
      r * TauCeti.Real.legendreK r / Real.artanh r) / r ^ 6 :=
  rfl

/-- Coefficient function $P_1(n, r)$ from Theorem 1.3(5). -/
def polyP1 (n : ℕ) (r : ℝ) : ℝ :=
  (3 * Real.pi - 8) / (4 * Real.pi) * (Real.artanh r / r) - seqATilde (n + 1)

lemma polyP1_def (n : ℕ) (r : ℝ) :
    polyP1 n r = (3 * Real.pi - 8) / (4 * Real.pi) * (Real.artanh r / r) - seqATilde (n + 1) :=
  rfl

/-- Coefficient function $P_2(n, r)$ from Theorem 1.3(5). -/
def polyP2 (n : ℕ) (r : ℝ) : ℝ := seqATilde (n + 1) * (Real.artanh r / r - 1)

lemma polyP2_def (n : ℕ) (r : ℝ) :
    polyP2 n r = seqATilde (n + 1) * (Real.artanh r / r - 1) :=
  rfl

/-- Polynomial $P_3(r) = 1 - \frac{1}{12}r^2 - \frac{91}{2880}r^4$ from Theorem 1.3(5). -/
def polyP3 (r : ℝ) : ℝ := 1 - r ^ 2 / 12 - 91 / 2880 * r ^ 4

lemma polyP3_def (r : ℝ) : polyP3 r = 1 - r ^ 2 / 12 - 91 / 2880 * r ^ 4 := rfl

/-- Best-possible lower constant $\alpha = \frac{2549}{2880} - \frac{2}{\pi}$ in Theorem 1.3(5). -/
def constAlpha : ℝ := 2549 / 2880 - 2 / Real.pi

lemma constAlpha_def : constAlpha = 2549 / 2880 - 2 / Real.pi := rfl

/-- Best-possible upper constant $\beta = \frac{871}{48384}$ in Theorem 1.3(5). -/
def constBeta : ℝ := 871 / 48384

lemma constBeta_def : constBeta = 871 / 48384 := rfl

/-- Best-possible lower constant $\delta = 1 - \frac{8}{3\pi}$ in Theorem 1.3(5). -/
def constDelta : ℝ := 1 - 8 / (3 * Real.pi)

lemma constDelta_def : constDelta = 1 - 8 / (3 * Real.pi) := rfl

/-- Best-possible upper constant $\eta = \frac{1}{80}$ in Theorem 1.3(5). -/
def constEta : ℝ := 1 / 80

lemma constEta_def : constEta = 1 / 80 := rfl

/-! ### Section 2 Functions and Sequences -/

/-- Function $f_1(r) = (r - (1 - r^2)\mathrm{arth}\,r) / r^3$ from Lemma 2.1(1). -/
def funf1 (r : ℝ) : ℝ := (r - (1 - r ^ 2) * Real.artanh r) / r ^ 3

lemma funf1_def (r : ℝ) : funf1 r = (r - (1 - r ^ 2) * Real.artanh r) / r ^ 3 := rfl

/-- Function $f_2(r) = (r - (1 - r^2)\mathrm{arth}\,r) / (r^2(1 - r^2)\mathrm{arth}\,r)$
from Lemma 2.1(2). -/
def funf2 (r : ℝ) : ℝ := (r - (1 - r ^ 2) * Real.artanh r) / (r ^ 2 * (1 - r ^ 2) * Real.artanh r)

lemma funf2_def (r : ℝ) :
    funf2 r = (r - (1 - r ^ 2) * Real.artanh r) / (r ^ 2 * (1 - r ^ 2) * Real.artanh r) :=
  rfl

/-- Function $f_3(r) = (r - (1 - r^2)\mathrm{arth}\,r) / [(1 + r^2)\mathrm{arth}\,r - r]$
from Lemma 2.1(3). -/
def funf3 (r : ℝ) : ℝ := (r - (1 - r ^ 2) * Real.artanh r) / ((1 + r ^ 2) * Real.artanh r - r)

lemma funf3_def (r : ℝ) :
    funf3 r = (r - (1 - r ^ 2) * Real.artanh r) / ((1 + r ^ 2) * Real.artanh r - r) :=
  rfl

/-- Function $f_4(r) = [(1 + r^2)\mathrm{arth}\,r - r] / [r^3 \mathscr{K}(r)]$
from Lemma 2.1(4). -/
def funf4 (r : ℝ) : ℝ := ((1 + r ^ 2) * Real.artanh r - r) / (r ^ 3 * TauCeti.Real.legendreK r)

lemma funf4_def (r : ℝ) :
    funf4 r = ((1 + r ^ 2) * Real.artanh r - r) / (r ^ 3 * TauCeti.Real.legendreK r) :=
  rfl

/-- Function $f_5(r) = [1 + (1 - r^2)\mathrm{arth}\,r / r] / \sqrt{1 - r^2}$
from Lemma 2.1(5). -/
def funf5 (r : ℝ) : ℝ := (1 + (1 - r ^ 2) * Real.artanh r / r) / √(1 - r ^ 2)

lemma funf5_def (r : ℝ) :
    funf5 r = (1 + (1 - r ^ 2) * Real.artanh r / r) / √(1 - r ^ 2) :=
  rfl

/-- Function $f_6(r) = (r/\sqrt{1 - r^2} - \sqrt{1 - r^2}\mathrm{arth}\,r) /
(\mathrm{arth}\,r - r)$ from Lemma 2.1(6). -/
def funf6 (r : ℝ) : ℝ :=
  (r / √(1 - r ^ 2) - √(1 - r ^ 2) * Real.artanh r) / (Real.artanh r - r)

lemma funf6_def (r : ℝ) :
    funf6 r = (r / √(1 - r ^ 2) - √(1 - r ^ 2) * Real.artanh r) / (Real.artanh r - r) :=
  rfl

/-- Function $f_7(r) = \log(\mathrm{arth}\,r / r) / r^2$ from Lemma 2.1(7). -/
def funf7 (r : ℝ) : ℝ := Real.log (Real.artanh r / r) / r ^ 2

lemma funf7_def (r : ℝ) : funf7 r = Real.log (Real.artanh r / r) / r ^ 2 := rfl

/-- Function $f_8(r) = \frac{(1 - r^2)\mathrm{arth}\,r}{r - (1 - r^2)\mathrm{arth}\,r}
\log(\mathrm{arth}\,r / r)$ from Lemma 2.1(8). -/
def funf8 (r : ℝ) : ℝ :=
  ((1 - r ^ 2) * Real.artanh r / (r - (1 - r ^ 2) * Real.artanh r)) * Real.log (Real.artanh r / r)

lemma funf8_def (r : ℝ) :
    funf8 r = ((1 - r ^ 2) * Real.artanh r / (r - (1 - r ^ 2) * Real.artanh r)) *
      Real.log (Real.artanh r / r) :=
  rfl

/-- Function $f_9(r) = \frac{(1 - r^2)\mathscr{K}(r)}{\mathscr{E}(r) -
(1 - r^2)\mathscr{K}(r)}\log(2\mathscr{K}(r)/\pi)$ from Lemma 2.1(8). -/
def funf9 (r : ℝ) : ℝ :=
  ((1 - r ^ 2) * TauCeti.Real.legendreK r /
    (TauCeti.Real.legendreEc r - (1 - r ^ 2) * TauCeti.Real.legendreK r)) *
      Real.log (2 * TauCeti.Real.legendreK r / Real.pi)

lemma funf9_def (r : ℝ) :
    funf9 r = ((1 - r ^ 2) * TauCeti.Real.legendreK r /
      (TauCeti.Real.legendreEc r - (1 - r ^ 2) * TauCeti.Real.legendreK r)) *
        Real.log (2 * TauCeti.Real.legendreK r / Real.pi) :=
  rfl

/-- Function $f_{10}(r)$ from Lemma 2.1(9). -/
def funf10 (r : ℝ) : ℝ :=
  (72 - 126 * r ^ 2 + 19 * r ^ 4 -
    (72 - 150 * r ^ 2 - 253 * r ^ 4 + 167 * r ^ 6) * (Real.artanh r / r)) / r ^ 4

lemma funf10_def (r : ℝ) :
    funf10 r = (72 - 126 * r ^ 2 + 19 * r ^ 4 -
      (72 - 150 * r ^ 2 - 253 * r ^ 4 + 167 * r ^ 6) * (Real.artanh r / r)) / r ^ 4 :=
  rfl

/-- Function $f_{11}(r) = r^{-2}[(13 - 9r^2)\frac{\mathrm{arth}\,r}{r} - 13 + 6r^2]$
from Lemma 2.1(9). -/
def funf11 (r : ℝ) : ℝ := ((13 - 9 * r ^ 2) * (Real.artanh r / r) - 13 + 6 * r ^ 2) / r ^ 2

lemma funf11_def (r : ℝ) :
    funf11 r = ((13 - 9 * r ^ 2) * (Real.artanh r / r) - 13 + 6 * r ^ 2) / r ^ 2 :=
  rfl

/-- Function $f_{12}(r) = r^{-2}[(1 - 5r^2)\frac{\mathrm{arth}\,r}{r} - 1 + 2r^2]$
from Lemma 2.1(9). -/
def funf12 (r : ℝ) : ℝ := ((1 - 5 * r ^ 2) * (Real.artanh r / r) - 1 + 2 * r ^ 2) / r ^ 2

lemma funf12_def (r : ℝ) :
    funf12 r = ((1 - 5 * r ^ 2) * (Real.artanh r / r) - 1 + 2 * r ^ 2) / r ^ 2 :=
  rfl

/-- Function $f_{13}(r) = r^{-6}[(15 - 12r^2 + r^4)\frac{\mathrm{arth}\,r}{r} - 15 + 7r^2]$
from Lemma 2.1(10). -/
def funf13 (r : ℝ) : ℝ :=
  ((15 - 12 * r ^ 2 + r ^ 4) * (Real.artanh r / r) - 15 + 7 * r ^ 2) / r ^ 6

lemma funf13_def (r : ℝ) :
    funf13 r = ((15 - 12 * r ^ 2 + r ^ 4) * (Real.artanh r / r) - 15 + 7 * r ^ 2) / r ^ 6 :=
  rfl

/-- Function $f_{14}(r) = r^{-4}[3(1 - r^2) - (3 - 4r^2 - r^4)\frac{\mathrm{arth}\,r}{r}]$
from Lemma 2.1(10). -/
def funf14 (r : ℝ) : ℝ :=
  (3 * (1 - r ^ 2) - (3 - 4 * r ^ 2 - r ^ 4) * (Real.artanh r / r)) / r ^ 4

lemma funf14_def (r : ℝ) :
    funf14 r = (3 * (1 - r ^ 2) - (3 - 4 * r ^ 2 - r ^ 4) * (Real.artanh r / r)) / r ^ 4 :=
  rfl

/-- Function $f_{15}(x) = F_1(x) / F_0(x)$ from Lemma 2.2(1). -/
def funf15 (x : ℝ) : ℝ := funF1 x / funF0 x

lemma funf15_def (x : ℝ) : funf15 x = funF1 x / funF0 x := rfl

/-- Function $f_{16}(x) = G_1(x) / G_0(x)$ from Lemma 2.2(2). -/
def funf16 (x : ℝ) : ℝ := funG1 x / funG0 x

lemma funf16_def (x : ℝ) : funf16 x = funG1 x / funG0 x := rfl

/-- Function $f_{17}(x) = F_0(x) - F_1(x) F_0'(x) / F_1'(x)$ from Lemma 2.2(3). -/
def funf17 (x : ℝ) : ℝ := funF0 x - funF1 x * deriv funF0 x / deriv funF1 x

lemma funf17_def (x : ℝ) : funf17 x = funF0 x - funF1 x * deriv funF0 x / deriv funF1 x := rfl

/-- Maclaurin series coefficients $b_n$ of $2 f_{18}(r) / \pi$ in Lemma 2.3. -/
def seqB (n : ℕ) : ℝ :=
  (2 * (n : ℝ) + 8) / (2 * (n : ℝ) + 7) * seqA (n + 4) -
    seqA (n + 3) / 2 - seqA (n + 2) / 16 - seqA (n + 1) / 32

lemma seqB_def (n : ℕ) :
    seqB n = (2 * (n : ℝ) + 8) / (2 * (n : ℝ) + 7) * seqA (n + 4) -
      seqA (n + 3) / 2 - seqA (n + 2) / 16 - seqA (n + 1) / 32 :=
  rfl

/-- Function $f_{18}(r) = r^{-8}[(1 - \frac{1}{2}r^2 - \frac{1}{16}r^4 - \frac{1}{32}r^6)
\mathscr{K}(r) - \mathscr{E}(r)]$ from Lemma 2.3. -/
def funf18 (r : ℝ) : ℝ :=
  ((1 - r ^ 2 / 2 - r ^ 4 / 16 - r ^ 6 / 32) * TauCeti.Real.legendreK r -
    TauCeti.Real.legendreEc r) / r ^ 8

lemma funf18_def (r : ℝ) :
    funf18 r = ((1 - r ^ 2 / 2 - r ^ 4 / 16 - r ^ 6 / 32) * TauCeti.Real.legendreK r -
      TauCeti.Real.legendreEc r) / r ^ 8 :=
  rfl

/-- Sequence $c_n = (2n + 3) a_{n+1}$ from Lemma 2.4. -/
def seqC (n : ℕ) : ℝ := (2 * (n : ℝ) + 3) * seqA (n + 1)

lemma seqC_def (n : ℕ) : seqC n = (2 * (n : ℝ) + 3) * seqA (n + 1) := rfl

/-- Sequence $\tilde{c}_n$ from Lemma 2.4. -/
def seqCTilde (n : ℕ) : ℝ :=
  ((22 * (n : ℝ) + 83) * (2 * (n : ℝ) + 9) * (2 * (n : ℝ) + 7) *
    (2 * (n : ℝ) + 5) * (2 * (n : ℝ) + 3)) /
      (((n : ℝ) + 4) ^ 2 * (32276 * (n : ℝ) ^ 2 + 123808 * (n : ℝ) + 110907)) * seqA (n + 3)

lemma seqCTilde_def (n : ℕ) :
    seqCTilde n = ((22 * (n : ℝ) + 83) * (2 * (n : ℝ) + 9) * (2 * (n : ℝ) + 7) *
      (2 * (n : ℝ) + 5) * (2 * (n : ℝ) + 3)) /
        (((n : ℝ) + 4) ^ 2 * (32276 * (n : ℝ) ^ 2 + 123808 * (n : ℝ) + 110907)) * seqA (n + 3) :=
  rfl

/-- Sequence $d_n$ from Lemma 2.4. -/
def seqD (n : ℕ) : ℝ :=
  (2 * (n : ℝ) + 1) * ((10196 * (n : ℝ) ^ 2 + 39096 * (n : ℝ) + 34975) /
    ((2 * (n : ℝ) + 7) * (2 * (n : ℝ) + 5) * (2 * (n : ℝ) + 3)) - 2880 * seqA (n + 3))

lemma seqD_def (n : ℕ) :
    seqD n = (2 * (n : ℝ) + 1) * ((10196 * (n : ℝ) ^ 2 + 39096 * (n : ℝ) + 34975) /
      ((2 * (n : ℝ) + 7) * (2 * (n : ℝ) + 5) * (2 * (n : ℝ) + 3)) - 2880 * seqA (n + 3)) :=
  rfl

/-! ### Section 3 Functions and Polynomials -/

/-- Function $f_{19}(r) = f_{18}(r) / \mathscr{K}(r)$ from Theorem 3.1. -/
def funf19 (r : ℝ) : ℝ := funf18 r / TauCeti.Real.legendreK r

lemma funf19_def (r : ℝ) : funf19 r = funf18 r / TauCeti.Real.legendreK r := rfl

/-- Upper polynomial $Q(r) = 1 - \frac{1}{2}r^2 - \frac{1}{16}r^4 - \frac{1}{32}r^6 -
\frac{41}{2048}r^8$ in Theorem 3.1. -/
def polyQ (r : ℝ) : ℝ := 1 - r ^ 2 / 2 - r ^ 4 / 16 - r ^ 6 / 32 - 41 / 2048 * r ^ 8

lemma polyQ_def (r : ℝ) : polyQ r = 1 - r ^ 2 / 2 - r ^ 4 / 16 - r ^ 6 / 32 - 41 / 2048 * r ^ 8 :=
  rfl

/-- Lower polynomial $P(r) = 1 - \frac{1}{2}r^2 - \frac{1}{16}r^4 - \frac{1}{32}r^6 -
\frac{13}{32}r^8$ in Theorem 3.1. -/
def polyP (r : ℝ) : ℝ := 1 - r ^ 2 / 2 - r ^ 4 / 16 - r ^ 6 / 32 - 13 / 32 * r ^ 8

lemma polyP_def (r : ℝ) : polyP r = 1 - r ^ 2 / 2 - r ^ 4 / 16 - r ^ 6 / 32 - 13 / 32 * r ^ 8 :=
  rfl

/-- Function $f_{20}(r)$ from Theorem 3.2(1). -/
def funf20 (r : ℝ) : ℝ :=
  (3 / 4 + r ^ 2 / 4) * (r - (1 - r ^ 2) * Real.artanh r) * TauCeti.Real.legendreK r -
    (TauCeti.Real.legendreEc r - (1 - r ^ 2) * TauCeti.Real.legendreK r) * Real.artanh r

lemma funf20_def (r : ℝ) :
    funf20 r = (3 / 4 + r ^ 2 / 4) * (r - (1 - r ^ 2) * Real.artanh r) * TauCeti.Real.legendreK r -
      (TauCeti.Real.legendreEc r - (1 - r ^ 2) * TauCeti.Real.legendreK r) * Real.artanh r :=
  rfl

/-- Function $f_{21}(r)$ from Theorem 3.2(1). -/
def funf21 (r : ℝ) : ℝ :=
  (TauCeti.Real.legendreEc r - (1 - r ^ 2) * TauCeti.Real.legendreK r) * Real.artanh r -
    (3 / 4 + r ^ 2 / 160) * (r - (1 - r ^ 2) * Real.artanh r) * TauCeti.Real.legendreK r

lemma funf21_def (r : ℝ) :
    funf21 r = (TauCeti.Real.legendreEc r - (1 - r ^ 2) * TauCeti.Real.legendreK r) *
      Real.artanh r - (3 / 4 + r ^ 2 / 160) * (r - (1 - r ^ 2) * Real.artanh r) *
        TauCeti.Real.legendreK r :=
  rfl

/-- Function $f_{22}(r)$ from Theorem 3.2(2). -/
def funf22 (r : ℝ) : ℝ :=
  ((r - (1 - r ^ 2) * Real.artanh r) * TauCeti.Real.legendreEc r -
    2 * (1 - r ^ 2) * (Real.artanh r - r) * TauCeti.Real.legendreK r) / r ^ 5

lemma funf22_def (r : ℝ) :
    funf22 r = ((r - (1 - r ^ 2) * Real.artanh r) * TauCeti.Real.legendreEc r -
      2 * (1 - r ^ 2) * (Real.artanh r - r) * TauCeti.Real.legendreK r) / r ^ 5 :=
  rfl

/-- Function $f_{23}(r)$ from Theorem 3.2(3). -/
def funf23 (r : ℝ) : ℝ :=
  2 * ((1 - r ^ 2) * Real.artanh r / r) * TauCeti.Real.legendreK r +
    ((r - (1 - r ^ 2) * Real.artanh r) / r ^ 3) * TauCeti.Real.legendreEc r

lemma funf23_def (r : ℝ) :
    funf23 r = 2 * ((1 - r ^ 2) * Real.artanh r / r) * TauCeti.Real.legendreK r +
      ((r - (1 - r ^ 2) * Real.artanh r) / r ^ 3) * TauCeti.Real.legendreEc r :=
  rfl

/-- Function $f_{24}(r)$ from Theorem 3.2(4). -/
def funf24 (r : ℝ) : ℝ :=
  (4 * ((TauCeti.Real.legendreEc r - (1 - r ^ 2) * TauCeti.Real.legendreK r) * Real.artanh r /
    ((r - (1 - r ^ 2) * Real.artanh r) * TauCeti.Real.legendreK r)) - 3) / r ^ 2

lemma funf24_def (r : ℝ) :
    funf24 r = (4 * ((TauCeti.Real.legendreEc r - (1 - r ^ 2) * TauCeti.Real.legendreK r) *
      Real.artanh r / ((r - (1 - r ^ 2) * Real.artanh r) * TauCeti.Real.legendreK r)) - 3) /
        r ^ 2 :=
  rfl

/-- Lower bound function $P_4(r)$ in Theorem 3.2(4). -/
def polyP4 (r : ℝ) : ℝ :=
  max (1 / 40)
    (1 - Real.log 16 / (r * (r - (1 - r ^ 2) * Real.artanh r) * TauCeti.Real.legendreK r))

lemma polyP4_def (r : ℝ) :
    polyP4 r = max (1 / 40)
      (1 - Real.log 16 / (r * (r - (1 - r ^ 2) * Real.artanh r) * TauCeti.Real.legendreK r)) :=
  rfl

/-- Function $f_{25}(r)$ from Corollary 3.3. -/
def funf25 (r : ℝ) : ℝ :=
  (TauCeti.Real.legendreEc r - (1 - r ^ 2) * TauCeti.Real.legendreK r) * Real.artanh r /
    ((r - (1 - r ^ 2) * Real.artanh r) * TauCeti.Real.legendreK r)

lemma funf25_def (r : ℝ) :
    funf25 r = (TauCeti.Real.legendreEc r - (1 - r ^ 2) * TauCeti.Real.legendreK r) *
      Real.artanh r / ((r - (1 - r ^ 2) * Real.artanh r) * TauCeti.Real.legendreK r) :=
  rfl

/-! ### Section 5 Functions and Open Conjecture 5.1 -/

/-- Function $h_5(r) = \frac{2}{\pi}(\mathrm{arth}\,r / r)^{79/320}$ from Remark 5(ii). -/
def funh5 (r : ℝ) : ℝ := 2 / Real.pi * (Real.artanh r / r) ^ (79 / 320 : ℝ)

lemma funh5_def (r : ℝ) : funh5 r = 2 / Real.pi * (Real.artanh r / r) ^ (79 / 320 : ℝ) := rfl

/-- Function $h_6(r) = \frac{r\mathscr{K}(r)}{\mathrm{arth}\,r} + \frac{\pi}{24}r^2 +
\frac{91\pi}{5760}r^4$ from Remark 5(iii). -/
def funh6 (r : ℝ) : ℝ :=
  r * TauCeti.Real.legendreK r / Real.artanh r + Real.pi / 24 * r ^ 2 + 91 * Real.pi / 5760 * r ^ 4

lemma funh6_def (r : ℝ) :
    funh6 r = r * TauCeti.Real.legendreK r / Real.artanh r + Real.pi / 24 * r ^ 2 +
      91 * Real.pi / 5760 * r ^ 4 :=
  rfl

/-- Function $h_7(r)$ from Remark 5(iv). -/
def funh7 (r : ℝ) : ℝ :=
  ((polyP3 r - constAlpha * r ^ 6) - (1 - (1 - 2 / Real.pi) * r)) / r

lemma funh7_def (r : ℝ) :
    funh7 r = ((polyP3 r - constAlpha * r ^ 6) - (1 - (1 - 2 / Real.pi) * r)) / r :=
  rfl

/-- Function $h_8(r)$ from Remark 5(iv). -/
def funh8 (r : ℝ) : ℝ :=
  ((1 / 4 + 3 / 4 * (1 - constDelta * r ^ 4) * (Real.artanh r / r)) -
    (1 - (1 - 2 / Real.pi) * r) * (Real.artanh r / r)) / r

lemma funh8_def (r : ℝ) :
    funh8 r = ((1 / 4 + 3 / 4 * (1 - constDelta * r ^ 4) * (Real.artanh r / r)) -
      (1 - (1 - 2 / Real.pi) * r) * (Real.artanh r / r)) / r :=
  rfl

/-- Function $h_9(r)$ comparing the lower bounds of Theorem 1.3(5) in Remark 5(v). -/
def funh9 (r : ℝ) : ℝ :=
  (polyP3 r - constAlpha * r ^ 6) * (Real.artanh r / r) -
    (1 / 4 + 3 / 4 * (1 - constDelta * r ^ 4) * (Real.artanh r / r))

lemma funh9_def (r : ℝ) :
    funh9 r = (polyP3 r - constAlpha * r ^ 6) * (Real.artanh r / r) -
      (1 / 4 + 3 / 4 * (1 - constDelta * r ^ 4) * (Real.artanh r / r)) :=
  rfl

/-- Function $h_{10}(r)$ comparing the upper bounds of Theorem 1.3(5) in Remark 5(v). -/
def funh10 (r : ℝ) : ℝ :=
  (polyP3 r - constBeta * r ^ 6) * (Real.artanh r / r) -
    (1 / 4 + 3 / 4 * (1 - constEta * r ^ 4) * (Real.artanh r / r))

lemma funh10_def (r : ℝ) :
    funh10 r = (polyP3 r - constBeta * r ^ 6) * (Real.artanh r / r) -
      (1 / 4 + 3 / 4 * (1 - constEta * r ^ 4) * (Real.artanh r / r)) :=
  rfl

/-- Function $h_{11}(r) = g_1(r) / r^2$ from Remark 5(vi). -/
def funh11 (r : ℝ) : ℝ := funG1Sec1 r / r ^ 2

lemma funh11_def (r : ℝ) : funh11 r = funG1Sec1 r / r ^ 2 := rfl

/-- Function $h_{12}(r) = g_4(r) / r^2$ from Remark 5(vi). -/
def funh12 (r : ℝ) : ℝ := funG4Sec1 r / r ^ 2

lemma funh12_def (r : ℝ) : funh12 r = funG4Sec1 r / r ^ 2 := rfl

/-- Function $h_{13}(r) = r^{-2}\log(2\mathscr{K}(r)/\pi)$ from Conjecture 5.1(3). -/
def funh13 (r : ℝ) : ℝ := Real.log (2 * TauCeti.Real.legendreK r / Real.pi) / r ^ 2

lemma funh13_def (r : ℝ) : funh13 r = Real.log (2 * TauCeti.Real.legendreK r / Real.pi) / r ^ 2 :=
  rfl

/-- Predicate asserting that `h` admits a convergent even-power Maclaurin series on `(0, 1)`
with strictly positive coefficients (and hence is strictly absolutely monotone on `(0, 1)`). -/
def HasPosEvenSeriesOnUnit (h : ℝ → ℝ) : Prop :=
  ∃ c : ℕ → ℝ, (∀ k, 0 < c k) ∧
    ∀ r ∈ Ioo (0 : ℝ) 1, HasSum (fun k ↦ c k * r ^ (2 * k)) (h r)

lemma hasPosEvenSeriesOnUnit_def (h : ℝ → ℝ) :
    HasPosEvenSeriesOnUnit h ↔
      ∃ c : ℕ → ℝ, (∀ k, 0 < c k) ∧
        ∀ r ∈ Ioo (0 : ℝ) 1, HasSum (fun k ↦ c k * r ^ (2 * k)) (h r) :=
  Iff.rfl

/-- Open Conjecture 5.1 from Remark 5(vi) of Qiu, Bao, Ma, and Jiang (`arXiv:2103.04072`):
1. $f$ is convex on $(0, 1)$;
2. $h_{11}$ and $h_{12}$ are strictly increasing and convex on $(0, 1)$ with ranges
   $(79/960, \log(\pi/2))$ and $(517/604800, \infty)$;
3. $f, G, f_7, h_{11}, h_{12}, h_{13}$ admit convergent even-power Maclaurin series on $(0, 1)$
   with strictly positive coefficients (and hence are strictly absolutely monotone on $(0, 1)$). -/
def Conjecture5_1 : Prop :=
  ConvexOn ℝ (Ioo (0 : ℝ) 1) funF ∧
  StrictMonoOn funh11 (Ioo (0 : ℝ) 1) ∧ ConvexOn ℝ (Ioo (0 : ℝ) 1) funh11 ∧
  funh11 '' Ioo (0 : ℝ) 1 = Ioo (79 / 960) (Real.log (Real.pi / 2)) ∧
  StrictMonoOn funh12 (Ioo (0 : ℝ) 1) ∧ ConvexOn ℝ (Ioo (0 : ℝ) 1) funh12 ∧
  funh12 '' Ioo (0 : ℝ) 1 = Set.Ioi (517 / 604800) ∧
  HasPosEvenSeriesOnUnit funF ∧
  HasPosEvenSeriesOnUnit funG ∧
  HasPosEvenSeriesOnUnit funf7 ∧
  HasPosEvenSeriesOnUnit funh11 ∧
  HasPosEvenSeriesOnUnit funh12 ∧
  HasPosEvenSeriesOnUnit funh13

lemma conjecture5_1_def : Conjecture5_1 ↔
    ConvexOn ℝ (Ioo (0 : ℝ) 1) funF ∧
    StrictMonoOn funh11 (Ioo (0 : ℝ) 1) ∧ ConvexOn ℝ (Ioo (0 : ℝ) 1) funh11 ∧
    funh11 '' Ioo (0 : ℝ) 1 = Ioo (79 / 960) (Real.log (Real.pi / 2)) ∧
    StrictMonoOn funh12 (Ioo (0 : ℝ) 1) ∧ ConvexOn ℝ (Ioo (0 : ℝ) 1) funh12 ∧
    funh12 '' Ioo (0 : ℝ) 1 = Set.Ioi (517 / 604800) ∧
    HasPosEvenSeriesOnUnit funF ∧
    HasPosEvenSeriesOnUnit funG ∧
    HasPosEvenSeriesOnUnit funf7 ∧
    HasPosEvenSeriesOnUnit funh11 ∧
    HasPosEvenSeriesOnUnit funh12 ∧
    HasPosEvenSeriesOnUnit funh13 :=
  Iff.rfl

end Papers.arxiv_2103_04072
