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

public import Papers.arxiv_2104_10062.RathinakumarCCC
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Pseudo-Boolean Functions and Optimal Z-Complementary Code Sets (Section II-B & Section III)

Formalizes the pseudo-Boolean function (PBF) families $F^\lambda$ and $G^\lambda$ (Equation (8)),
Lemma 2 (prime root-of-unity character sum), the PBF code families $U_t^\lambda$ (Equation (9))
and $V_t^\lambda$ (Equation (10)), the complex sequence map $\psi$ and its block factorization
(Equations (11)–(13)), the $\delta = \mathrm{lcm}(p, q)$ root-of-unity property, the
truncated sequence map $\psi_{2^{m+s}-p2^m}$ (Equations (14)–(15)), Theorem 1 and its intermediate
correlation derivations (Equations (16)–(27)), optimality of the resulting
$(p 2^{k+1}, 2^m)\text{-ZCCS}_{2^{k+1}}^{p 2^m}$, Remark 1 ($p = 2$), Example 1
(optimal $(12, 8)\text{-ZCCS}_4^{24}$ with $\delta = 6$), and Remark 2 (concatenation link to
Rathinakumar–Chaturvedi CCCs) from Palash Sarkar, Sudhan Majhi, and Zilong Liu,
*"Pseudo-Boolean Functions for Optimal Z-Complementary Code Sets with Flexible Lengths"*
(`arXiv:2104.10062v1`).

## Main declarations

- `Papers.arxiv_2104_10062.pbfFLambda`, `Papers.arxiv_2104_10062.pbfGLambda`: PBFs
  $F^\lambda, G^\lambda : \mathbb{Z}_2^{m+s} \to \mathbb{R}$ (Equation (8)) and their reduction to
  $\mathbb{Z}_q$-valued GBFs when $p \mid q$ (`pbfFLambda_reduces_to_gbf_of_dvd`,
  `pbfGLambda_reduces_to_gbf_of_dvd`).
- `Papers.arxiv_2104_10062.lemma2_root_sum`: Lemma 2 showing
  $\sum_{\alpha=0}^{p-1} \omega_p^{(\lambda - \lambda')\alpha} = 0$ for
  $0 \le \lambda \neq \lambda' < p$.
- `Papers.arxiv_2104_10062.pbfUtLambdaFunc`, `Papers.arxiv_2104_10062.pbfVtLambdaFunc`,
  `Papers.arxiv_2104_10062.codeUtLambda`, `Papers.arxiv_2104_10062.codeVtLambda`: constituent
  PBFs $F^{\mathbf{d}, \mathbf{t}, d, \lambda}$ and $G^{\mathbf{d}, \mathbf{t}, d, \lambda}$ and
  PBF sets $U_t^\lambda$ (Equation (9)) and $V_t^\lambda$ (Equation (10)).
- `Papers.arxiv_2104_10062.psiPBF`, `Papers.arxiv_2104_10062.psiPBF_pbfUtLambdaFunc_factor`,
  `Papers.arxiv_2104_10062.psiPBF_pow_lcm_eq_one`: complex sequence map $\psi$ on PBFs
  (Equation (11)), its factorization into $\omega_q$ and $\omega_p$ phases (Equations (12)–(13)),
  and the $z^\delta - 1 = 0$ root-of-unity property for $\delta = \mathrm{lcm}(p, q)$.
- `Papers.arxiv_2104_10062.psiTrunc`, `Papers.arxiv_2104_10062.psiTruncCode`,
  `Papers.arxiv_2104_10062.psiTrunc_pbfUtLambdaFunc_eq_blockConcatSeq`,
  `Papers.arxiv_2104_10062.psiTrunc_pbfVtLambdaFunc_eq_blockConcatSeq`,
  `Papers.arxiv_2104_10062.remark2_concatenation`: truncated sequence map
  $\psi_{2^{m+s}-p2^m}$ (Equations (14)–(15)) and Remark 2.
- `Papers.arxiv_2104_10062.theorem1CodeSet`, `Papers.arxiv_2104_10062.theorem1_zccs`,
  `Papers.arxiv_2104_10062.theorem1_optimal_zccs`: Theorem 1 and optimality of the constructed
  $(p 2^{k+1}, 2^m)\text{-ZCCS}_{2^{k+1}}^{p 2^m}$, together with intermediate Equations (17)–(27).
- `Papers.arxiv_2104_10062.remark1_p_eq_two`: Remark 1 ($p = 2$, $\delta = q$).
- `Papers.arxiv_2104_10062.example1Gbf`, `Papers.arxiv_2104_10062.example1PathData`,
  `Papers.arxiv_2104_10062.example1_optimal_zccs`: Example 1 (optimal $(12, 8)\text{-ZCCS}_4^{24}$
  with $\delta = 6$).
-/

public section

namespace Papers.arxiv_2104_10062

open scoped BigOperators

/-! ### Variable Splitting on $\mathbb{Z}_2^{m+s}$ and Section II-B PBFs $F^\lambda, G^\lambda$ -/

/-- Projection onto the first $m$ binary variables $(x_0, \dots, x_{m-1})$ of
$x \in \mathbb{Z}_2^{m+s}$. -/
def lowerVec {m s : ℕ} (x : Fin (m + s) → ZMod 2) : Fin m → ZMod 2 :=
  fun i ↦ x (Fin.castAdd s i)

/-- Projection onto the last $s$ binary variables $(x_m, \dots, x_{m+s-1})$ of
$x \in \mathbb{Z}_2^{m+s}$. -/
def upperVec {m s : ℕ} (x : Fin (m + s) → ZMod 2) : Fin s → ZMod 2 :=
  fun i ↦ x (Fin.natAdd m i)

/-- Integer value $x_m + 2 x_{m+1} + \cdots + 2^{s-1} x_{m+s-1}$ of the upper $s$ binary variables
in Equation (8). -/
def pbfUpperNat {m s : ℕ} (x : Fin (m + s) → ZMod 2) : ℕ :=
  vecToNat (upperVec x)

@[simp]
lemma lowerVec_append {m s : ℕ} (u : Fin m → ZMod 2) (v : Fin s → ZMod 2) :
    lowerVec (Fin.append u v) = u := by
  ext i; simp [lowerVec]

@[simp]
lemma upperVec_append {m s : ℕ} (u : Fin m → ZMod 2) (v : Fin s → ZMod 2) :
    upperVec (Fin.append u v) = v := by
  ext i; simp [upperVec]

lemma vecToNat_append {m s : ℕ} (u : Fin m → ZMod 2) (v : Fin s → ZMod 2) :
    vecToNat (Fin.append u v) = vecToNat u + 2 ^ m * vecToNat v := by
  simp only [vecToNat_def]
  rw [Fin.sum_univ_add]
  have h1 :
      (∑ i : Fin m, (Fin.append u v (Fin.castAdd s i)).val * 2 ^ (Fin.castAdd s i).val) =
        ∑ i : Fin m, (u i).val * 2 ^ i.val := by
    refine Finset.sum_congr rfl (fun i _ ↦ ?_)
    simp [Fin.append_left]
  have h2 :
      (∑ j : Fin s, (Fin.append u v (Fin.natAdd m j)).val * 2 ^ (Fin.natAdd m j).val) =
        2 ^ m * ∑ j : Fin s, (v j).val * 2 ^ j.val := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ ↦ ?_)
    simp only [Fin.append_right, Fin.val_natAdd, pow_add]
    ring
  rw [h1, h2]

lemma binaryVec_split_append {m s : ℕ} (r' : Fin (2 ^ (m + s))) :
    binaryVec r' =
      Fin.append
        (binaryVec (⟨r'.val % 2 ^ m, Nat.mod_lt _ (by positivity)⟩ : Fin (2 ^ m)))
        (binaryVec (⟨r'.val / 2 ^ m, by
          have hlt : r'.val < 2 ^ m * 2 ^ s := by simpa [pow_add] using r'.isLt
          exact Nat.div_lt_of_lt_mul hlt⟩ : Fin (2 ^ s))) := by
  apply (binaryVecEquiv (m + s)).symm.injective
  rw [binaryVecEquiv_symm_apply, binaryVecEquiv_symm_apply]
  ext
  simp only [vecToFin_val, vecToNat_append, vecToNat_binaryVec, Nat.mod_add_div]

lemma lowerVec_binaryVec {m s : ℕ} (r' : Fin (2 ^ (m + s))) :
    lowerVec (binaryVec r') =
      binaryVec (⟨r'.val % 2 ^ m, Nat.mod_lt _ (by positivity)⟩ : Fin (2 ^ m)) := by
  rw [binaryVec_split_append r', lowerVec_append]

lemma pbfUpperNat_binaryVec {m s : ℕ} (r' : Fin (2 ^ (m + s))) :
    pbfUpperNat (binaryVec r') = r'.val / 2 ^ m := by
  unfold pbfUpperNat
  rw [binaryVec_split_append r', upperVec_append, vecToNat_binaryVec]

/-- Pseudo-Boolean function $F^\lambda = f + \frac{\lambda q}{p}(x_m + 2 x_{m+1} + \cdots +
2^{s-1} x_{m+s-1})$ of $m + s$ variables (Section II-B, Equation (8)). -/
noncomputable def pbfFLambda {m q : ℕ} (p s : ℕ)
    (f : GeneralizedBooleanFunction m q) (lam : Fin p) : PseudoBooleanFunction (m + s) :=
  fun x ↦ ((f (lowerVec x)).val : ℝ) + ((lam.val : ℝ) * (q : ℝ) / (p : ℝ)) * (pbfUpperNat x : ℝ)

/-- Pseudo-Boolean function $G^\lambda = \tilde{f} + \frac{\lambda q}{p}(x_m + 2 x_{m+1} + \cdots +
2^{s-1} x_{m+s-1})$ of $m + s$ variables (Section II-B, Equation (8)). -/
noncomputable def pbfGLambda {m q : ℕ} (p s : ℕ)
    (f : GeneralizedBooleanFunction m q) (lam : Fin p) : PseudoBooleanFunction (m + s) :=
  fun x ↦
    ((gbfReversal f (lowerVec x)).val : ℝ) +
      ((lam.val : ℝ) * (q : ℝ) / (p : ℝ)) * (pbfUpperNat x : ℝ)

/-- Generalized Boolean function over $\mathbb{Z}_q$ obtained from $F^\lambda$ when $p \mid q$
(Section II-B, line 392). -/
def gbfFLambdaOfDvd {m q : ℕ} (p s : ℕ)
    (f : GeneralizedBooleanFunction m q) (lam : Fin p) : GeneralizedBooleanFunction (m + s) q :=
  fun x ↦ f (lowerVec x) + ((lam.val * (q / p) * pbfUpperNat x : ℕ) : ZMod q)

/-- Generalized Boolean function over $\mathbb{Z}_q$ obtained from $G^\lambda$ when $p \mid q$
(Section II-B, line 392). -/
def gbfGLambdaOfDvd {m q : ℕ} (p s : ℕ)
    (f : GeneralizedBooleanFunction m q) (lam : Fin p) : GeneralizedBooleanFunction (m + s) q :=
  fun x ↦ gbfReversal f (lowerVec x) + ((lam.val * (q / p) * pbfUpperNat x : ℕ) : ZMod q)

/-- Section II-B observation (line 392): when $p$ divides $q$, $F^\lambda$ takes integer values
whose reduction modulo $q$ coincides with the $\mathbb{Z}_q$-valued GBF `gbfFLambdaOfDvd`. -/
theorem pbfFLambda_reduces_to_gbf_of_dvd {m q p s : ℕ} (hp : 0 < p) (hq : 0 < q) (hdvd : p ∣ q)
    (f : GeneralizedBooleanFunction m q) (lam : Fin p) (x : Fin (m + s) → ZMod 2) :
    omegaReal q (pbfFLambda p s f lam x) = omegaZMod q (gbfFLambdaOfDvd p s f lam x) := by
  have : NeZero q := ⟨Nat.ne_of_gt hq⟩
  rcases hdvd with ⟨c, rfl⟩
  have hdiv : (p * c) / p = c := Nat.mul_div_right c hp
  have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hp)
  have hval :
      pbfFLambda p s f lam x =
        (((f (lowerVec x)).val + lam.val * c * pbfUpperNat x : ℕ) : ℝ) := by
    unfold pbfFLambda
    push_cast
    field_simp [hpR]
  rw [hval, ← omegaZMod_natCast hq]
  unfold gbfFLambdaOfDvd
  rw [hdiv, Nat.cast_add, ZMod.natCast_zmod_val]

/-- Section II-B observation (line 392): when $p$ divides $q$, $G^\lambda$ reduces to the
$\mathbb{Z}_q$-valued GBF `gbfGLambdaOfDvd`. -/
theorem pbfGLambda_reduces_to_gbf_of_dvd {m q p s : ℕ} (hp : 0 < p) (hq : 0 < q) (hdvd : p ∣ q)
    (f : GeneralizedBooleanFunction m q) (lam : Fin p) (x : Fin (m + s) → ZMod 2) :
    omegaReal q (pbfGLambda p s f lam x) = omegaZMod q (gbfGLambdaOfDvd p s f lam x) :=
  pbfFLambda_reduces_to_gbf_of_dvd hp hq hdvd (gbfReversal f) lam x

/-! ### Section III, Lemma 2: Root-of-Unity Sum -/

lemma omegaReal_nat_mul (q : ℕ) (x : ℝ) (n : ℕ) :
    omegaReal q (x * (n : ℝ)) = (omegaReal q x) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    rw [mul_add, mul_one, omegaReal_add, ih, pow_succ]

lemma omegaReal_self_mul_int {p : ℕ} (hp : 0 < p) (k : ℤ) :
    omegaReal p ((k : ℝ) * (p : ℝ)) = 1 := by
  have := omegaReal_add_int_mul hp 0 k
  simpa using this

private lemma geom_sum_range_mul (ζ : ℂ) (n : ℕ) :
    (∑ i ∈ Finset.range n, ζ ^ i) * (ζ - 1) = ζ ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, add_mul, ih, pow_succ]
    ring

/-- **Lemma 2** (Section III, lines 398–402):
For any prime number $p$ (or any positive integer $p > 0$) and distinct indices
$\lambda, \lambda' \in \mathrm{Fin} p$ with $\lambda \neq \lambda'$,
$$\sum_{\alpha=0}^{p-1} \omega_p^{(\lambda - \lambda')\alpha} = 0.$$ -/
theorem lemma2_root_sum {p : ℕ} {lam lam' : Fin p} (hne : lam ≠ lam') :
    (∑ α : Fin p, omegaReal p (((lam.val : ℝ) - (lam'.val : ℝ)) * (α.val : ℝ))) = 0 := by
  have hp : 0 < p := Nat.pos_of_ne_zero (fun h0 ↦ by subst h0; exact Fin.elim0 lam)
  let ζ : ℂ := omegaReal p ((lam.val : ℝ) - (lam'.val : ℝ))
  have hpow : ∀ α : Fin p,
      omegaReal p (((lam.val : ℝ) - (lam'.val : ℝ)) * (α.val : ℝ)) = ζ ^ α.val :=
    fun α ↦ omegaReal_nat_mul p ((lam.val : ℝ) - (lam'.val : ℝ)) α.val
  simp_rw [hpow]
  rw [Fin.sum_univ_eq_sum_range (fun α : ℕ ↦ ζ ^ α)]
  have hζp : ζ ^ p = 1 := by
    dsimp [ζ]
    rw [← omegaReal_nat_mul]
    have hcast : ((lam.val : ℝ) - (lam'.val : ℝ)) * (p : ℝ) =
        ((((lam.val : ℤ) - (lam'.val : ℤ)) : ℤ) : ℝ) * (p : ℝ) := by push_cast; ring
    rw [hcast, omegaReal_self_mul_int hp]
  have hζ_ne_one : ζ ≠ 1 := by
    intro h1
    dsimp only [ζ] at h1
    rw [omegaReal_def, Complex.exp_eq_one_iff] at h1
    rcases h1 with ⟨n, hn⟩
    have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hp)
    have h2piI : (2 : ℂ) * (Real.pi : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    have hmul :
        (2 * (Real.pi : ℂ) * Complex.I) * (((lam.val : ℝ) - (lam'.val : ℝ) : ℝ) : ℂ) =
          (2 * (Real.pi : ℂ) * Complex.I) * ((n : ℂ) * (p : ℂ)) := by
      have hdiv := (div_eq_iff hpC).mp hn
      linear_combination hdiv
    have heqC : (((lam.val : ℝ) - (lam'.val : ℝ) : ℝ) : ℂ) = (n : ℂ) * (p : ℂ) :=
      mul_left_cancel₀ h2piI hmul
    have heqZ : (lam.val : ℤ) - (lam'.val : ℤ) = n * (p : ℤ) := by
      have hC : (((lam.val : ℤ) - (lam'.val : ℤ) : ℤ) : ℂ) = ((n * (p : ℤ) : ℤ) : ℂ) := by
        push_cast; simpa using heqC
      exact Int.cast_injective hC
    have hlt1 : (lam.val : ℤ) < (p : ℤ) := by exact_mod_cast lam.isLt
    have hlt2 : (lam'.val : ℤ) < (p : ℤ) := by exact_mod_cast lam'.isLt
    have hneZ : (lam.val : ℤ) - (lam'.val : ℤ) ≠ 0 := by
      intro h0
      apply hne
      ext
      omega
    rcases lt_trichotomy n 0 with hn_neg | rfl | hn_pos
    · have : n ≤ -1 := by omega
      nlinarith
    · exact hneZ (by simpa using heqZ)
    · have : 1 ≤ n := by omega
      nlinarith
  have hgeom := geom_sum_range_mul ζ p
  rw [hζp, sub_self] at hgeom
  exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hζ_ne_one)

lemma sum_omegaReal_sub_self (p : ℕ) (lam : Fin p) :
    (∑ α : Fin p, omegaReal p (((lam.val : ℝ) - (lam.val : ℝ)) * (α.val : ℝ))) = (p : ℂ) := by
  simp [sub_self]

/-! ### Section III: Sets of PBFs $U_t^\lambda, V_t^\lambda$ (Eqs. (9)–(10)) and Map $\psi$ -/

/-- Constituent PBF
$F^{\mathbf{d}, \mathbf{t}, d, \lambda} = F^\lambda + \frac{q}{2}\big((\mathbf{d} +
\mathbf{t}) \cdot \mathbf{x} + d x_\gamma\big)$ of $U_t^\lambda$ (Equation (9),
lines 404–410 and 421–422). -/
noncomputable def pbfUtLambdaFunc {m q k : ℕ} (p s : ℕ)
    (f : GeneralizedBooleanFunction m q) (j : Fin k → Fin m) (γ : Fin m)
    (t d : Fin k → ZMod 2) (d₀ : ZMod 2) (lam : Fin p) : PseudoBooleanFunction (m + s) :=
  fun x ↦
    pbfFLambda p s f lam x + ((q / 2 : ℕ) : ℝ) * (ctDotNat j γ t d d₀ (lowerVec x) : ℝ)

/-- Constituent PBF
$G^{\mathbf{d}, \mathbf{t}, d, \lambda} = G^\lambda + \frac{q}{2}\big((\mathbf{d} +
\mathbf{t}) \cdot \bar{\mathbf{x}} + \bar{d} x_\gamma\big)$ of $V_t^\lambda$ (Equation (10),
lines 413–417 and 422–424). -/
noncomputable def pbfVtLambdaFunc {m q k : ℕ} (p s : ℕ)
    (f : GeneralizedBooleanFunction m q) (j : Fin k → Fin m) (γ : Fin m)
    (t d : Fin k → ZMod 2) (d₀ : ZMod 2) (lam : Fin p) : PseudoBooleanFunction (m + s) :=
  fun x ↦
    pbfGLambda p s f lam x + ((q / 2 : ℕ) : ℝ) * (ctBarDotNat j γ t d d₀ (lowerVec x) : ℝ)

/-- Indexed PBF family $U_t^\lambda$ of $2^{k+1}$ constituent PBFs for $0 \le t < 2^k$ and
$0 \le \lambda < p$ (Equation (9)). -/
noncomputable def codeUtLambda {m q k : ℕ} (p s : ℕ)
    (f : GeneralizedBooleanFunction m q) (j : Fin k → Fin m) (γ : Fin m)
    (t : Fin (2 ^ k)) (lam : Fin p) :
    ((Fin k → ZMod 2) × ZMod 2) → PseudoBooleanFunction (m + s) :=
  fun pair ↦ pbfUtLambdaFunc p s f j γ (binaryVec t) pair.1 pair.2 lam

/-- Indexed PBF family $V_t^\lambda$ of $2^{k+1}$ constituent PBFs for $0 \le t < 2^k$ and
$0 \le \lambda < p$ (Equation (10)). -/
noncomputable def codeVtLambda {m q k : ℕ} (p s : ℕ)
    (f : GeneralizedBooleanFunction m q) (j : Fin k → Fin m) (γ : Fin m)
    (t : Fin (2 ^ k)) (lam : Fin p) :
    ((Fin k → ZMod 2) × ZMod 2) → PseudoBooleanFunction (m + s) :=
  fun pair ↦ pbfVtLambdaFunc p s f j γ (binaryVec t) pair.1 pair.2 lam

/-- Complex-valued sequence $\psi(F) = (\omega_q^{F_0}, \omega_q^{F_1}, \dots,
\omega_q^{F_{2^{m+s}-1}})$ associated to a PBF $F : \mathbb{Z}_2^{m+s} \to \mathbb{R}$
(Equation (11), lines 429–433). -/
noncomputable def psiPBF (q : ℕ) {M : ℕ} (F : PseudoBooleanFunction M) : Fin (2 ^ M) → ℂ :=
  fun r' ↦ omegaReal q (F (binaryVec r'))

@[simp]
lemma psiPBF_apply (q : ℕ) {M : ℕ} (F : PseudoBooleanFunction M) (r' : Fin (2 ^ M)) :
    psiPBF q F r' = omegaReal q (F (binaryVec r')) := by
  rw [psiPBF]

/-- Pointwise factorization of $\omega_q^{F^{\mathbf{d}, \mathbf{t}, d, \lambda}(\mathbf{x})}$ into
$\omega_q^{f^{\mathbf{d}, \mathbf{t}, d}(x_0, \dots, x_{m-1})} \cdot
\omega_p^{\lambda(x_m + 2 x_{m+1} + \cdots + 2^{s-1} x_{m+s-1})}$ (Equation (12),
lines 435–440). -/
theorem omegaReal_pbfUtLambdaFunc_factor {m q k p s : ℕ} (hq : 0 < q)
    (f : GeneralizedBooleanFunction m q) (j : Fin k → Fin m) (γ : Fin m)
    (t d : Fin k → ZMod 2) (d₀ : ZMod 2) (lam : Fin p) (x : Fin (m + s) → ZMod 2) :
    omegaReal q (pbfUtLambdaFunc p s f j γ t d d₀ lam x) =
      omegaZMod q (gbfCtFunc f j γ t d d₀ (lowerVec x)) *
        omegaReal p ((lam.val : ℝ) * (pbfUpperNat x : ℝ)) := by
  have : NeZero q := ⟨Nat.ne_of_gt hq⟩
  have hrearrange :
      pbfUtLambdaFunc p s f j γ t d d₀ lam x =
        (((f (lowerVec x)).val + (q / 2) * ctDotNat j γ t d d₀ (lowerVec x) : ℕ) : ℝ) +
          ((lam.val : ℝ) * (q : ℝ) / (p : ℝ)) * (pbfUpperNat x : ℝ) := by
    unfold pbfUtLambdaFunc pbfFLambda
    push_cast; ring
  rw [hrearrange, omegaReal_add, ← omegaZMod_natCast hq]
  have hgbf :
      (((f (lowerVec x)).val + (q / 2) * ctDotNat j γ t d d₀ (lowerVec x) : ℕ) : ZMod q) =
        gbfCtFunc f j γ t d d₀ (lowerVec x) := by
    rw [gbfCtFunc_apply, Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val]
  have homega_p :
      omegaReal q (((lam.val : ℝ) * (q : ℝ) / (p : ℝ)) * (pbfUpperNat x : ℝ)) =
        omegaReal p ((lam.val : ℝ) * (pbfUpperNat x : ℝ)) := by
    simp only [omegaReal_def]
    have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hq)
    congr 1; push_cast; field_simp [hqC]
  rw [hgbf, homega_p]

/-- Pointwise factorization of $\omega_q^{G^{\mathbf{d}, \mathbf{t}, d, \lambda}(\mathbf{x})}$ into
$\omega_q^{g^{\mathbf{d}, \mathbf{t}, d}(x_0, \dots, x_{m-1})} \cdot
\omega_p^{\lambda(x_m + 2 x_{m+1} + \cdots + 2^{s-1} x_{m+s-1})}$. -/
theorem omegaReal_pbfVtLambdaFunc_factor {m q k p s : ℕ} (hq : 0 < q)
    (f : GeneralizedBooleanFunction m q) (j : Fin k → Fin m) (γ : Fin m)
    (t d : Fin k → ZMod 2) (d₀ : ZMod 2) (lam : Fin p) (x : Fin (m + s) → ZMod 2) :
    omegaReal q (pbfVtLambdaFunc p s f j γ t d d₀ lam x) =
      omegaZMod q (gbfCtBarFunc f j γ t d d₀ (lowerVec x)) *
        omegaReal p ((lam.val : ℝ) * (pbfUpperNat x : ℝ)) := by
  have : NeZero q := ⟨Nat.ne_of_gt hq⟩
  have hrearrange :
      pbfVtLambdaFunc p s f j γ t d d₀ lam x =
        (((gbfReversal f (lowerVec x)).val +
            (q / 2) * ctBarDotNat j γ t d d₀ (lowerVec x) : ℕ) : ℝ) +
          ((lam.val : ℝ) * (q : ℝ) / (p : ℝ)) * (pbfUpperNat x : ℝ) := by
    unfold pbfVtLambdaFunc pbfGLambda
    push_cast; ring
  rw [hrearrange, omegaReal_add, ← omegaZMod_natCast hq]
  have hgbf :
      (((gbfReversal f (lowerVec x)).val +
          (q / 2) * ctBarDotNat j γ t d d₀ (lowerVec x) : ℕ) : ZMod q) =
        gbfCtBarFunc f j γ t d d₀ (lowerVec x) := by
    rw [gbfCtBarFunc_apply, Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val]
  have homega_p :
      omegaReal q (((lam.val : ℝ) * (q : ℝ) / (p : ℝ)) * (pbfUpperNat x : ℝ)) =
        omegaReal p ((lam.val : ℝ) * (pbfUpperNat x : ℝ)) := by
    simp only [omegaReal_def]
    have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hq)
    congr 1; push_cast; field_simp [hqC]
  rw [hgbf, homega_p]

/-- Componentwise factorization of $\psi(F^{\mathbf{d}, \mathbf{t}, d, \lambda})$ at index
$r' \in \mathrm{Fin} (2^{m+s})$ into $\psi(f^{\mathbf{d}, \mathbf{t}, d})_{r' \bmod 2^m}
\cdot \omega_p^{\lambda \lfloor r' / 2^m \rfloor}$ (Equations (12)–(13)). -/
theorem psiPBF_pbfUtLambdaFunc_factor {m q k p s : ℕ} (hq : 0 < q)
    (f : GeneralizedBooleanFunction m q) (j : Fin k → Fin m) (γ : Fin m)
    (t d : Fin k → ZMod 2) (d₀ : ZMod 2) (lam : Fin p) (r' : Fin (2 ^ (m + s))) :
    psiPBF q (pbfUtLambdaFunc p s f j γ t d d₀ lam) r' =
      psiGBF (gbfCtFunc f j γ t d d₀) ⟨r'.val % 2 ^ m, Nat.mod_lt _ (by positivity)⟩ *
        omegaReal p ((lam.val : ℝ) * ((r'.val / 2 ^ m : ℕ) : ℝ)) := by
  rw [psiPBF_apply, omegaReal_pbfUtLambdaFunc_factor hq, lowerVec_binaryVec, pbfUpperNat_binaryVec,
    psiGBF_apply]

/-- Componentwise factorization of $\psi(G^{\mathbf{d}, \mathbf{t}, d, \lambda})$ at index
$r' \in \mathrm{Fin} (2^{m+s})$ into $\psi(g^{\mathbf{d}, \mathbf{t}, d})_{r' \bmod 2^m}
\cdot \omega_p^{\lambda \lfloor r' / 2^m \rfloor}$. -/
theorem psiPBF_pbfVtLambdaFunc_factor {m q k p s : ℕ} (hq : 0 < q)
    (f : GeneralizedBooleanFunction m q) (j : Fin k → Fin m) (γ : Fin m)
    (t d : Fin k → ZMod 2) (d₀ : ZMod 2) (lam : Fin p) (r' : Fin (2 ^ (m + s))) :
    psiPBF q (pbfVtLambdaFunc p s f j γ t d d₀ lam) r' =
      psiGBF (gbfCtBarFunc f j γ t d d₀) ⟨r'.val % 2 ^ m, Nat.mod_lt _ (by positivity)⟩ *
        omegaReal p ((lam.val : ℝ) * ((r'.val / 2 ^ m : ℕ) : ℝ)) := by
  rw [psiPBF_apply, omegaReal_pbfVtLambdaFunc_factor hq, lowerVec_binaryVec, pbfUpperNat_binaryVec,
    psiGBF_apply]

/-! ### $\delta = \mathrm{lcm}(p, q)$ Root-of-Unity Property ($z^\delta - 1 = 0$) -/

lemma omegaReal_nat_pow_dvd {q δ : ℕ} (hq : 0 < q) (hdvd : q ∣ δ) (n : ℕ) :
    (omegaReal q (n : ℝ)) ^ δ = 1 := by
  rcases hdvd with ⟨c, rfl⟩
  rw [← omegaReal_nat_mul]
  have hcast : (n : ℝ) * ((q * c : ℕ) : ℝ) = (((n * c : ℕ) : ℤ) : ℝ) * (q : ℝ) := by
    push_cast; ring
  rw [hcast, omegaReal_self_mul_int hq]

lemma omegaZMod_pow_dvd {q δ : ℕ} (hq : 0 < q) (hdvd : q ∣ δ) (a : ZMod q) :
    (omegaZMod q a) ^ δ = 1 := by
  rw [omegaZMod_def]
  exact omegaReal_nat_pow_dvd hq hdvd a.val

/-- Section III root-of-unity property (lines 441–443): every component of
$\psi(F^{\mathbf{d}, \mathbf{t}, d, \lambda})$ is a root of the polynomial $z^\delta - 1$ where
$\delta = \mathrm{lcm}(p, q)$. -/
theorem psiPBF_pbfUtLambdaFunc_pow_lcm_eq_one {m q k p s : ℕ} (hp : 0 < p) (hq : 0 < q)
    (f : GeneralizedBooleanFunction m q) (j : Fin k → Fin m) (γ : Fin m)
    (t d : Fin k → ZMod 2) (d₀ : ZMod 2) (lam : Fin p) (r' : Fin (2 ^ (m + s))) :
    (psiPBF q (pbfUtLambdaFunc p s f j γ t d d₀ lam) r') ^ (Nat.lcm p q) = 1 := by
  rw [psiPBF_pbfUtLambdaFunc_factor hq, psiGBF_apply, mul_pow,
    omegaZMod_pow_dvd hq (Nat.dvd_lcm_right p q)]
  have hcast : ((lam.val : ℝ) * ((r'.val / 2 ^ m : ℕ) : ℝ)) =
      ((lam.val * (r'.val / 2 ^ m) : ℕ) : ℝ) := by push_cast; ring
  rw [hcast, omegaReal_nat_pow_dvd hp (Nat.dvd_lcm_left p q), mul_one]

/-- Every component of $\psi^*(G^{\mathbf{d}, \mathbf{t}, d, \lambda})$ is also a root of
$z^\delta - 1$ for $\delta = \mathrm{lcm}(p, q)$. -/
theorem star_psiPBF_pbfVtLambdaFunc_pow_lcm_eq_one {m q k p s : ℕ} (hp : 0 < p) (hq : 0 < q)
    (f : GeneralizedBooleanFunction m q) (j : Fin k → Fin m) (γ : Fin m)
    (t d : Fin k → ZMod 2) (d₀ : ZMod 2) (lam : Fin p) (r' : Fin (2 ^ (m + s))) :
    (star (psiPBF q (pbfVtLambdaFunc p s f j γ t d d₀ lam) r')) ^ (Nat.lcm p q) = 1 := by
  rw [← star_pow, psiPBF_pbfVtLambdaFunc_factor hq, psiGBF_apply, mul_pow,
    omegaZMod_pow_dvd hq (Nat.dvd_lcm_right p q)]
  have hcast : ((lam.val : ℝ) * ((r'.val / 2 ^ m : ℕ) : ℝ)) =
      ((lam.val * (r'.val / 2 ^ m) : ℕ) : ℝ) := by push_cast; ring
  rw [hcast, omegaReal_nat_pow_dvd hp (Nat.dvd_lcm_left p q), mul_one, star_one]

/-! ### Truncated Sequence Map $\psi_{2^{m+s}-p2^m}$ (Eqs. (14)–(15)) and Remark 2 -/

lemma mul_two_pow_le_two_pow_add {m p s : ℕ} (hps : p ≤ 2 ^ s) :
    p * 2 ^ m ≤ 2 ^ (m + s) := by
  rw [pow_add, mul_comm (2 ^ m)]
  exact Nat.mul_le_mul_right (2 ^ m) hps

/-- Sharp block-capacity characterization for the truncation $\psi_{2^{m+s}-p2^m}$:
$p \cdot 2^m \le 2^{m+s} \iff p \le 2^s$. -/
theorem mul_two_pow_le_two_pow_add_iff (m p s : ℕ) :
    p * 2 ^ m ≤ 2 ^ (m + s) ↔ p ≤ 2 ^ s := by
  rw [pow_add, mul_comm (2 ^ m)]
  exact Nat.mul_le_mul_right_iff (Nat.two_pow_pos m)

/-- Counterexample showing why the paper's Eq. (8) bound $2 \le p < 2^{s+1}$ must be repaired
to the block-capacity condition $p \le 2^s$: for $p = 3, s = 1$ (which is prime with $s \ge 1$ and
$2 \le 3 < 2^{1+1}$), $p \cdot 2^m > 2^{m+s}$ for every $m$, so removing $2^{m+s} - p 2^m$
components from a length-$2^{m+s}$ sequence is impossible. -/
theorem eq8_upper_bound_counterexample (m : ℕ) :
    Nat.Prime 3 ∧ 0 < (1 : ℕ) ∧ 2 ≤ (3 : ℕ) ∧ 3 < 2 ^ (1 + 1) ∧ 2 ^ (m + 1) < 3 * 2 ^ m := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  rw [pow_add, pow_one, mul_comm (2 ^ m)]
  exact Nat.mul_lt_mul_of_pos_right (by decide) (Nat.two_pow_pos m)

/-- Truncated complex sequence $\psi_{2^{m+s}-p2^m}(F)$ of length $p 2^m$ obtained from
$\psi(F)$ of length $2^{m+s}$ by removing its last $2^{m+s} - p 2^m$ components (Equations (14)
and (15), lines 453–472). -/
noncomputable def psiTrunc (q : ℕ) {m p s : ℕ} (hps : p ≤ 2 ^ s)
    (F : PseudoBooleanFunction (m + s)) : Fin (p * 2 ^ m) → ℂ :=
  fun idx ↦ psiPBF q F ⟨idx.val, lt_of_lt_of_le idx.isLt (mul_two_pow_le_two_pow_add hps)⟩

/-- Truncated complex code $\psi_{2^{m+s}-p2^m}(\mathcal{U})$ obtained by applying
$\psi_{2^{m+s}-p2^m}$ to each constituent PBF in a family $\mathcal{U}$. -/
noncomputable def psiTruncCode (q : ℕ) {ι : Type*} {m p s : ℕ} (hps : p ≤ 2 ^ s)
    (U : ι → PseudoBooleanFunction (m + s)) : ι → Fin (p * 2 ^ m) → ℂ :=
  fun ν ↦ psiTrunc q hps (U ν)

/-- **Equation (14)** (Section III, lines 455–462):
$\psi_{2^{m+s}-p2^m}(F^{\mathbf{d}, \mathbf{t}, d, \lambda})$ is the block concatenation of the
$p$ phase-modulated blocks $\omega_p^{\lambda \alpha} \psi(f^{\mathbf{d}, \mathbf{t}, d})$ for
$\alpha = 0, \dots, p - 1$. -/
theorem psiTrunc_pbfUtLambdaFunc_eq_blockConcatSeq {m q k p s : ℕ} (hq : 0 < q) (hps : p ≤ 2 ^ s)
    (f : GeneralizedBooleanFunction m q) (j : Fin k → Fin m) (γ : Fin m)
    (t d : Fin k → ZMod 2) (d₀ : ZMod 2) (lam : Fin p) :
    psiTrunc q hps (pbfUtLambdaFunc p s f j γ t d d₀ lam) =
      blockConcatSeq (Nat.two_pow_pos m)
        (fun α : Fin p ↦ omegaReal p ((lam.val : ℝ) * (α.val : ℝ)))
        (psiGBF (gbfCtFunc f j γ t d d₀)) := by
  ext idx
  rw [psiTrunc, blockConcatSeq_apply, psiPBF_pbfUtLambdaFunc_factor hq, mul_comm]

/-- **Equation (15)** (Section III, lines 465–472):
$\psi_{2^{m+s}-p2^m}(G^{\mathbf{d}, \mathbf{t}, d, \lambda})$ is the block concatenation of the
$p$ phase-modulated blocks $\omega_p^{\lambda \alpha} \psi(g^{\mathbf{d}, \mathbf{t}, d})$ for
$\alpha = 0, \dots, p - 1$. -/
theorem psiTrunc_pbfVtLambdaFunc_eq_blockConcatSeq {m q k p s : ℕ} (hq : 0 < q) (hps : p ≤ 2 ^ s)
    (f : GeneralizedBooleanFunction m q) (j : Fin k → Fin m) (γ : Fin m)
    (t d : Fin k → ZMod 2) (d₀ : ZMod 2) (lam : Fin p) :
    psiTrunc q hps (pbfVtLambdaFunc p s f j γ t d d₀ lam) =
      blockConcatSeq (Nat.two_pow_pos m)
        (fun α : Fin p ↦ omegaReal p ((lam.val : ℝ) * (α.val : ℝ)))
        (psiGBF (gbfCtBarFunc f j γ t d d₀)) := by
  ext idx
  rw [psiTrunc, blockConcatSeq_apply, psiPBF_pbfVtLambdaFunc_factor hq, mul_comm]

/-- **Remark 2** (Section III, lines 607–613):
The codes $\psi_{2^{m+s}-p2^m}(U_t^\lambda)$ and $\psi^*_{2^{m+s}-p2^m}(V_t^\lambda)$ are the
$p$-block concatenations of $\omega_p^{\lambda \alpha} \psi(C_t)$ and
$\omega_p^{-\lambda \alpha} \psi^*(\bar{C}_t)$ ($\alpha = 0, \dots, p - 1$), respectively. -/
theorem remark2_concatenation {m q k p s : ℕ} (hq : 0 < q) (hps : p ≤ 2 ^ s)
    (f : GeneralizedBooleanFunction m q) (j : Fin k → Fin m) (γ : Fin m)
    (t : Fin (2 ^ k)) (lam : Fin p) :
    psiTruncCode q hps (codeUtLambda p s f j γ t lam) =
      blockConcatCode (Nat.two_pow_pos m)
        (fun α : Fin p ↦ omegaReal p ((lam.val : ℝ) * (α.val : ℝ)))
        (psiGBFCode (codeCt f j γ t)) ∧
    conjCode (psiTruncCode q hps (codeVtLambda p s f j γ t lam)) =
      blockConcatCode (Nat.two_pow_pos m)
        (fun α : Fin p ↦ omegaReal p (-((lam.val : ℝ) * (α.val : ℝ))))
        (conjCode (psiGBFCode (codeCtBar f j γ t))) := by
  constructor
  · ext pair idx
    rw [psiTruncCode, codeUtLambda, blockConcatCode_apply,
      psiTrunc_pbfUtLambdaFunc_eq_blockConcatSeq hq hps, blockConcatSeq_apply, blockConcatSeq_apply,
      psiGBFCode_apply, codeCt_apply]
  · ext pair idx
    simp only [conjCode_apply, psiTruncCode, codeVtLambda, blockConcatCode_apply,
      psiTrunc_pbfVtLambdaFunc_eq_blockConcatSeq hq hps, blockConcatSeq_apply]
    rw [star_mul', star_omegaReal, psiGBFCode_apply, codeCtBar_apply]

/-! ### Theorem 1 Intermediate Correlation Equations (17)–(27) -/

/-- **Equation (17)** (Section III, lines 487–500):
Zero-shift correlation between $\psi_{2^{m+s}-p2^m}(U_t^\lambda)$ and
$\psi_{2^{m+s}-p2^m}(U_{t'}^{\lambda'})$ equals $p 2^{m+k+1}$ if $t = t' \land \lambda = \lambda'$
and $0$ otherwise. -/
theorem theorem1_eq17_zero_corr {m q k l p s : ℕ} (hps : p ≤ 2 ^ s)
    {f : GeneralizedBooleanFunction m q} {j : Fin k → Fin m} {γ : Fin m}
    (hP : PathAfterDeletionData (l := l) f j γ)
    (t t' : Fin (2 ^ k)) (lam lam' : Fin p) :
    codeCrossCorr
      (psiTruncCode q hps (codeUtLambda p s f j γ t lam))
      (psiTruncCode q hps (codeUtLambda p s f j γ t' lam')) 0 =
      if t = t' ∧ lam = lam' then
        (p : ℂ) * ((2 ^ (k + 1) : ℕ) : ℂ) * ((2 ^ m : ℕ) : ℂ)
      else 0 := by
  have hq : 0 < q := by have := hP.hq2; omega
  rw [(remark2_concatenation hq hps f j γ t lam).1,
    (remark2_concatenation hq hps f j γ t' lam').1,
    codeCrossCorr_blockConcatCode_zero,
    codeCrossCorr_psiGBFCode_codeCt_zero hP]
  have hphase :
      (∑ α : Fin p,
        omegaReal p ((lam.val : ℝ) * (α.val : ℝ)) *
          star (omegaReal p ((lam'.val : ℝ) * (α.val : ℝ)))) =
      ∑ α : Fin p, omegaReal p (((lam.val : ℝ) - (lam'.val : ℝ)) * (α.val : ℝ)) := by
    refine Finset.sum_congr rfl (fun α _ ↦ ?_)
    rw [omegaReal_mul_star]; congr 1; ring
  rw [hphase]
  by_cases ht : t = t' <;> by_cases hlam : lam = lam'
  · subst ht hlam
    simp only [and_self, ite_true, sum_omegaReal_sub_self]
    ring
  · simp [ht, hlam, lemma2_root_sum hlam]
  · simp [ht, hlam]
  · simp [ht, hlam]

/-- **Equation (18)** (Section III, lines 503–508):
Decomposition of $\theta(\psi_{2^{m+s}-p2^m}(U_t^\lambda),
\psi_{2^{m+s}-p2^m}(U_{t'}^{\lambda'}))(\tau)$ for $0 \le \tau < 2^m$. -/
theorem theorem1_eq18_nonneg_corr {m q k p s : ℕ} (hq : 0 < q) (hps : p ≤ 2 ^ s)
    (f : GeneralizedBooleanFunction m q) (j : Fin k → Fin m) (γ : Fin m)
    (t t' : Fin (2 ^ k)) (lam lam' : Fin p) {τ : ℤ} (hτ0 : 0 ≤ τ) (hτ : τ < (2 ^ m : ℤ)) :
    codeCrossCorr
      (psiTruncCode q hps (codeUtLambda p s f j γ t lam))
      (psiTruncCode q hps (codeUtLambda p s f j γ t' lam')) τ =
      codeCrossCorr (psiGBFCode (codeCt f j γ t)) (psiGBFCode (codeCt f j γ t')) τ *
        (∑ α : Fin p,
          omegaReal p ((lam.val : ℝ) * (α.val : ℝ)) *
            star (omegaReal p ((lam'.val : ℝ) * (α.val : ℝ)))) +
      codeCrossCorr (psiGBFCode (codeCt f j γ t)) (psiGBFCode (codeCt f j γ t')) (τ - (2 ^ m : ℤ)) *
        (∑ α : Fin (p - 1),
          omegaReal p ((lam.val : ℝ) * ((α.val + 1 : ℕ) : ℝ)) *
            star (omegaReal p ((lam'.val : ℝ) * (α.val : ℝ)))) := by
  rw [(remark2_concatenation hq hps f j γ t lam).1,
    (remark2_concatenation hq hps f j γ t' lam').1]
  exact codeCrossCorr_blockConcatCode_nonneg (Nat.two_pow_pos m) _ _ _ _ hτ0 hτ

/-- **Equation (18), negative-shift counterpart** (Section III, lines 503–508):
Decomposition of $\theta(\psi_{2^{m+s}-p2^m}(U_t^\lambda),
\psi_{2^{m+s}-p2^m}(U_{t'}^{\lambda'}))(\tau)$ for $-2^m < \tau < 0$, where the inter-block
shift is $\tau + 2^m$ and the block phase indices $(\alpha, \alpha + 1)$ are swapped relative to
`theorem1_eq18_nonneg_corr`. -/
theorem theorem1_eq18_neg_corr {m q k p s : ℕ} (hq : 0 < q) (hps : p ≤ 2 ^ s)
    (f : GeneralizedBooleanFunction m q) (j : Fin k → Fin m) (γ : Fin m)
    (t t' : Fin (2 ^ k)) (lam lam' : Fin p) {τ : ℤ}
    (hτ_neg : -(2 ^ m : ℤ) < τ) (hτ0 : τ < 0) :
    codeCrossCorr
      (psiTruncCode q hps (codeUtLambda p s f j γ t lam))
      (psiTruncCode q hps (codeUtLambda p s f j γ t' lam')) τ =
      codeCrossCorr (psiGBFCode (codeCt f j γ t)) (psiGBFCode (codeCt f j γ t')) τ *
        (∑ α : Fin p,
          omegaReal p ((lam.val : ℝ) * (α.val : ℝ)) *
            star (omegaReal p ((lam'.val : ℝ) * (α.val : ℝ)))) +
      codeCrossCorr (psiGBFCode (codeCt f j γ t)) (psiGBFCode (codeCt f j γ t')) (τ + (2 ^ m : ℤ)) *
        (∑ α : Fin (p - 1),
          omegaReal p ((lam.val : ℝ) * (α.val : ℝ)) *
            star (omegaReal p ((lam'.val : ℝ) * ((α.val + 1 : ℕ) : ℝ)))) := by
  rw [(remark2_concatenation hq hps f j γ t lam).1,
    (remark2_concatenation hq hps f j γ t' lam').1]
  exact codeCrossCorr_blockConcatCode_neg (Nat.two_pow_pos m) _ _ _ _ hτ_neg hτ0

/-- **Equation (18), full two-sided shift range $|\tau| < 2^m$** (Section III, lines 503–508):
Complete decomposition of $\theta(\psi_{2^{m+s}-p2^m}(U_t^\lambda),
\psi_{2^{m+s}-p2^m}(U_{t'}^{\lambda'}))(\tau)$ for all $|\tau| < 2^m$. -/
theorem theorem1_eq18_corr {m q k p s : ℕ} (hq : 0 < q) (hps : p ≤ 2 ^ s)
    (f : GeneralizedBooleanFunction m q) (j : Fin k → Fin m) (γ : Fin m)
    (t t' : Fin (2 ^ k)) (lam lam' : Fin p) {τ : ℤ} (hτ : |τ| < (2 ^ m : ℤ)) :
    codeCrossCorr
      (psiTruncCode q hps (codeUtLambda p s f j γ t lam))
      (psiTruncCode q hps (codeUtLambda p s f j γ t' lam')) τ =
      codeCrossCorr (psiGBFCode (codeCt f j γ t)) (psiGBFCode (codeCt f j γ t')) τ *
        (∑ α : Fin p,
          omegaReal p ((lam.val : ℝ) * (α.val : ℝ)) *
            star (omegaReal p ((lam'.val : ℝ) * (α.val : ℝ)))) +
      if 0 ≤ τ then
        codeCrossCorr (psiGBFCode (codeCt f j γ t)) (psiGBFCode (codeCt f j γ t'))
            (τ - (2 ^ m : ℤ)) *
          (∑ α : Fin (p - 1),
            omegaReal p ((lam.val : ℝ) * ((α.val + 1 : ℕ) : ℝ)) *
              star (omegaReal p ((lam'.val : ℝ) * (α.val : ℝ))))
      else
        codeCrossCorr (psiGBFCode (codeCt f j γ t)) (psiGBFCode (codeCt f j γ t'))
            (τ + (2 ^ m : ℤ)) *
          (∑ α : Fin (p - 1),
            omegaReal p ((lam.val : ℝ) * (α.val : ℝ)) *
              star (omegaReal p ((lam'.val : ℝ) * ((α.val + 1 : ℕ) : ℝ)))) := by
  rw [(remark2_concatenation hq hps f j γ t lam).1,
    (remark2_concatenation hq hps f j γ t' lam').1]
  exact codeCrossCorr_blockConcatCode_abs_lt (Nat.two_pow_pos m) _ _ _ _ hτ

/-- Counterexample showing that before applying Lemma 1, the paper's literal Eq. (18) RHS
(with inter-block shift $\tau - 2^m$ and unswapped phases) fails at negative shifts
$-2^m < \tau < 0$: for $m = 2, q = 2, k = 0, p = 2, s = 1, f = 0, \gamma = 0, t = t' = 0,
\lambda = 0, \lambda' = 1$, and $\tau = -2$, the actual correlation is $-4 \neq 0$. -/
theorem theorem1_eq18_literal_neg_counterexample :
    let f : GeneralizedBooleanFunction 2 2 := fun _ ↦ 0
    let j : Fin 0 → Fin 2 := Fin.elim0
    let γ : Fin 2 := 0
    let t : Fin (2 ^ 0) := 0
    let lam : Fin 2 := 0
    let lam' : Fin 2 := 1
    let τ : ℤ := -2
    codeCrossCorr
      (psiTruncCode 2 (by decide : 2 ≤ 2 ^ 1) (codeUtLambda 2 1 f j γ t lam))
      (psiTruncCode 2 (by decide : 2 ≤ 2 ^ 1) (codeUtLambda 2 1 f j γ t lam')) τ ≠
      codeCrossCorr (psiGBFCode (codeCt f j γ t)) (psiGBFCode (codeCt f j γ t)) τ *
        (∑ α : Fin 2,
          omegaReal 2 ((lam.val : ℝ) * (α.val : ℝ)) *
            star (omegaReal 2 ((lam'.val : ℝ) * (α.val : ℝ)))) +
      codeCrossCorr (psiGBFCode (codeCt f j γ t)) (psiGBFCode (codeCt f j γ t)) (τ - (2 ^ 2 : ℤ)) *
        (∑ α : Fin (2 - 1),
          omegaReal 2 ((lam.val : ℝ) * ((α.val + 1 : ℕ) : ℝ)) *
            star (omegaReal 2 ((lam'.val : ℝ) * (α.val : ℝ)))) := by
  dsimp only
  rw [theorem1_eq18_neg_corr (by decide) (by decide) _ _ _ _ _ _ _ (by decide) (by decide)]
  have hphase0 :
      (∑ α : Fin 2,
        omegaReal 2 (((0 : Fin 2).val : ℝ) * (α.val : ℝ)) *
          star (omegaReal 2 (((1 : Fin 2).val : ℝ) * (α.val : ℝ)))) = 0 := by
    have hsum :
        (∑ α : Fin 2,
          omegaReal 2 (((0 : Fin 2).val : ℝ) * (α.val : ℝ)) *
            star (omegaReal 2 (((1 : Fin 2).val : ℝ) * (α.val : ℝ)))) =
          ∑ α : Fin 2,
            omegaReal 2 ((((0 : Fin 2).val : ℝ) - ((1 : Fin 2).val : ℝ)) * (α.val : ℝ)) := by
      refine Finset.sum_congr rfl (fun α _ ↦ ?_)
      rw [omegaReal_mul_star]; congr 1; ring
    rw [hsum]
    exact lemma2_root_sum (by decide)
  have hneg6 :
      codeCrossCorr (psiGBFCode (codeCt (fun _ : Fin 2 → ZMod 2 ↦ (0 : ZMod 2))
          Fin.elim0 (0 : Fin 2) (0 : Fin 1)))
        (psiGBFCode (codeCt (fun _ : Fin 2 → ZMod 2 ↦ (0 : ZMod 2))
          Fin.elim0 (0 : Fin 2) (0 : Fin 1))) (-2 - (2 ^ 2 : ℤ)) = 0 := by
    rw [codeCrossCorr_def]
    refine Finset.sum_eq_zero (fun ν _ ↦ ?_)
    exact aperiodicCrossCorr_of_le_neg _ _ (by decide)
  rw [hphase0, hneg6, mul_zero, zero_mul, zero_add, zero_add]
  have homega1 : omegaReal 2 (1 : ℝ) = -1 := by
    rw [omegaReal_def]
    have hexp : (2 : ℂ) * (Real.pi : ℂ) * Complex.I * ((1 : ℝ) : ℂ) / ((2 : ℕ) : ℂ) =
        (Real.pi : ℂ) * Complex.I := by
      push_cast; ring
    rw [hexp, Complex.exp_pi_mul_I]
  have hphase1 :
      (∑ α : Fin (2 - 1),
        omegaReal 2 (((0 : Fin 2).val : ℝ) * (α.val : ℝ)) *
          star (omegaReal 2 (((1 : Fin 2).val : ℝ) * ((α.val + 1 : ℕ) : ℝ)))) = -1 := by
    simp [homega1]
  have hcorr2 :
      codeCrossCorr (psiGBFCode (codeCt (fun _ : Fin 2 → ZMod 2 ↦ (0 : ZMod 2))
          Fin.elim0 (0 : Fin 2) (0 : Fin 1)))
        (psiGBFCode (codeCt (fun _ : Fin 2 → ZMod 2 ↦ (0 : ZMod 2))
          Fin.elim0 (0 : Fin 2) (0 : Fin 1))) (-2 + (2 ^ 2 : ℤ)) = 4 := by
    have hpos2 : (-2 + (2 ^ 2 : ℤ)) = 2 := by decide
    rw [hpos2, codeCrossCorr_def]
    have hval : ∀ pair : (Fin 0 → ZMod 2) × ZMod 2,
        aperiodicCrossCorr
          (psiGBFCode (codeCt (fun _ : Fin 2 → ZMod 2 ↦ (0 : ZMod 2))
            Fin.elim0 (0 : Fin 2) (0 : Fin 1)) pair)
          (psiGBFCode (codeCt (fun _ : Fin 2 → ZMod 2 ↦ (0 : ZMod 2))
            Fin.elim0 (0 : Fin 2) (0 : Fin 1)) pair) 2 = 2 := by
      intro ⟨d, d₀⟩
      rw [aperiodicCrossCorr_of_nonneg _ _ (by decide) (by decide)]
      have hd : d = Fin.elim0 := Subsingleton.elim _ _
      subst hd
      have hb20 :
          codeCt (fun _ : Fin 2 → ZMod 2 ↦ (0 : ZMod 2)) Fin.elim0 (0 : Fin 2) (0 : Fin 1)
              (Fin.elim0, d₀) (binaryVec 2) =
            codeCt (fun _ : Fin 2 → ZMod 2 ↦ (0 : ZMod 2)) Fin.elim0 (0 : Fin 2) (0 : Fin 1)
              (Fin.elim0, d₀) (binaryVec 0) := by
        simp [codeCt_apply, gbfCtFunc_apply, ctDotNat_def, binaryVec_val]
      have hb31 :
          codeCt (fun _ : Fin 2 → ZMod 2 ↦ (0 : ZMod 2)) Fin.elim0 (0 : Fin 2) (0 : Fin 1)
              (Fin.elim0, d₀) (binaryVec 3) =
            codeCt (fun _ : Fin 2 → ZMod 2 ↦ (0 : ZMod 2)) Fin.elim0 (0 : Fin 2) (0 : Fin 1)
              (Fin.elim0, d₀) (binaryVec 1) := by
        simp [codeCt_apply, gbfCtFunc_apply, ctDotNat_def, binaryVec_val]
      simp only [psiGBFCode_apply, psiGBF_apply, Fin.sum_univ_two, Fin.val_zero, Fin.val_one,
        zero_add, Nat.reducePow, Nat.reduceSub, Int.reduceToNat]
      change omegaZMod 2
            (codeCt (fun _ : Fin 2 → ZMod 2 ↦ (0 : ZMod 2)) Fin.elim0 0 0
              (Fin.elim0, d₀) (binaryVec 2)) *
          star (omegaZMod 2
            (codeCt (fun _ : Fin 2 → ZMod 2 ↦ (0 : ZMod 2)) Fin.elim0 0 0
              (Fin.elim0, d₀) (binaryVec 0))) +
        omegaZMod 2
            (codeCt (fun _ : Fin 2 → ZMod 2 ↦ (0 : ZMod 2)) Fin.elim0 0 0
              (Fin.elim0, d₀) (binaryVec 3)) *
          star (omegaZMod 2
            (codeCt (fun _ : Fin 2 → ZMod 2 ↦ (0 : ZMod 2)) Fin.elim0 0 0
              (Fin.elim0, d₀) (binaryVec 1))) = 2
      simp only [hb20, hb31, omegaZMod_mul_star (q := 2) (by decide), sub_self, omegaZMod_zero]
      norm_num
    simp [hval]
    norm_num
  rw [hcorr2, hphase1]
  norm_num

/-- **Equations (20)–(21)** (Section III, lines 516–532):
For $0 < |\tau| < 2^m$, $\theta(\psi_{2^{m+s}-p2^m}(U_t^\lambda),
\psi_{2^{m+s}-p2^m}(U_{t'}^{\lambda'}))(\tau) = 0$. -/
theorem theorem1_eq20_ne_zero_corr {m q k l p s : ℕ} (hps : p ≤ 2 ^ s)
    {f : GeneralizedBooleanFunction m q} {j : Fin k → Fin m} {γ : Fin m}
    (hP : PathAfterDeletionData (l := l) f j γ)
    (t t' : Fin (2 ^ k)) (lam lam' : Fin p) {τ : ℤ} (hτ0 : 0 < |τ|) (hτ : |τ| < (2 ^ m : ℤ)) :
    codeCrossCorr
      (psiTruncCode q hps (codeUtLambda p s f j γ t lam))
      (psiTruncCode q hps (codeUtLambda p s f j γ t' lam')) τ = 0 := by
  have hq : 0 < q := by have := hP.hq2; omega
  rw [(remark2_concatenation hq hps f j γ t lam).1,
    (remark2_concatenation hq hps f j γ t' lam').1]
  exact codeCrossCorr_blockConcatCode_eq_zero_of_ne_zero (Nat.two_pow_pos m) _ _ _ _
    (fun δ hδ0 _ ↦ codeCrossCorr_psiGBFCode_codeCt_ne_zero hP t t' hδ0)
    hτ0 hτ

/-- **Equation (22)** (Section III, lines 534–544):
Auto- and cross-correlation of $\psi^*_{2^{m+s}-p2^m}(V_t^\lambda)$ and
$\psi^*_{2^{m+s}-p2^m}(V_{t'}^{\lambda'})$ for $|\tau| < 2^m$. -/
theorem theorem1_eq22_V_corr {m q k l p s : ℕ} (hps : p ≤ 2 ^ s)
    {f : GeneralizedBooleanFunction m q} {j : Fin k → Fin m} {γ : Fin m}
    (hP : PathAfterDeletionData (l := l) f j γ)
    (t t' : Fin (2 ^ k)) (lam lam' : Fin p) {τ : ℤ} (hτ : |τ| < (2 ^ m : ℤ)) :
    codeCrossCorr
      (conjCode (psiTruncCode q hps (codeVtLambda p s f j γ t lam)))
      (conjCode (psiTruncCode q hps (codeVtLambda p s f j γ t' lam'))) τ =
      if τ = 0 ∧ t = t' ∧ lam = lam' then
        (p : ℂ) * ((2 ^ (k + 1) : ℕ) : ℂ) * ((2 ^ m : ℕ) : ℂ)
      else 0 := by
  have hq : 0 < q := by have := hP.hq2; omega
  rw [(remark2_concatenation hq hps f j γ t lam).2,
    (remark2_concatenation hq hps f j γ t' lam').2]
  by_cases hτ0 : τ = 0
  · subst hτ0
    rw [codeCrossCorr_blockConcatCode_zero,
      codeCrossCorr_conj_psiGBFCode_codeCtBar hP.hq2 hP.hq_even,
      codeCrossCorr_psiGBFCode_codeCt_zero hP]
    have hphase :
        (∑ α : Fin p,
          omegaReal p (-((lam.val : ℝ) * (α.val : ℝ))) *
            star (omegaReal p (-((lam'.val : ℝ) * (α.val : ℝ))))) =
        ∑ α : Fin p, omegaReal p (((lam'.val : ℝ) - (lam.val : ℝ)) * (α.val : ℝ)) := by
      refine Finset.sum_congr rfl (fun α _ ↦ ?_)
      rw [omegaReal_mul_star]; congr 1; ring
    rw [hphase]
    by_cases ht : t = t' <;> by_cases hlam : lam = lam'
    · subst ht hlam
      simp only [and_self, ite_true, sum_omegaReal_sub_self]
      ring
    · have hlam' : lam' ≠ lam := Ne.symm hlam
      simp [ht, hlam, lemma2_root_sum hlam']
    · have ht' : t' ≠ t := Ne.symm ht
      simp [ht, ht', hlam]
    · have ht' : t' ≠ t := Ne.symm ht
      simp [ht, ht', hlam]
  · have hpos : 0 < |τ| := abs_pos.mpr hτ0
    have hzero :
        codeCrossCorr
          (blockConcatCode (Nat.two_pow_pos m)
            (fun α : Fin p ↦ omegaReal p (-((lam.val : ℝ) * (α.val : ℝ))))
            (conjCode (psiGBFCode (codeCtBar f j γ t))))
          (blockConcatCode (Nat.two_pow_pos m)
            (fun α : Fin p ↦ omegaReal p (-((lam'.val : ℝ) * (α.val : ℝ))))
            (conjCode (psiGBFCode (codeCtBar f j γ t')))) τ = 0 := by
      refine codeCrossCorr_blockConcatCode_eq_zero_of_ne_zero (Nat.two_pow_pos m) _ _ _ _
        (fun δ hδ0 _ ↦ ?_) hpos hτ
      rw [codeCrossCorr_conj_psiGBFCode_codeCtBar hP.hq2 hP.hq_even]
      exact codeCrossCorr_psiGBFCode_codeCt_ne_zero hP t' t hδ0
    simp [hτ0, hzero]

/-- **Equations (23)–(27)** (Section III, lines 547–572):
Cross-correlation between $\psi_{2^{m+s}-p2^m}(U_t^\lambda)$ and
$\psi^*_{2^{m+s}-p2^m}(V_{t'}^{\lambda'})$ vanishes for every shift $\tau$ with $|\tau| < 2^m$. -/
theorem theorem1_eq28_cross_corr {m q k p s : ℕ} (hq2 : 2 ≤ q) (hq_even : Even q)
    (hps : p ≤ 2 ^ s) (f : GeneralizedBooleanFunction m q) (j : Fin k → Fin m) (γ : Fin m)
    (t t' : Fin (2 ^ k)) (lam lam' : Fin p) {τ : ℤ} (hτ : |τ| < (2 ^ m : ℤ)) :
    codeCrossCorr
      (psiTruncCode q hps (codeUtLambda p s f j γ t lam))
      (conjCode (psiTruncCode q hps (codeVtLambda p s f j γ t' lam'))) τ = 0 := by
  have hq : 0 < q := by omega
  rw [(remark2_concatenation hq hps f j γ t lam).1,
    (remark2_concatenation hq hps f j γ t' lam').2]
  by_cases hτ0 : τ = 0
  · subst hτ0
    rw [codeCrossCorr_blockConcatCode_zero,
      codeCrossCorr_psiGBFCode_codeCt_conj_codeCtBar hq2 hq_even, zero_mul]
  · exact codeCrossCorr_blockConcatCode_eq_zero_of_ne_zero (Nat.two_pow_pos m) _ _ _ _
      (fun δ _ _ ↦ codeCrossCorr_psiGBFCode_codeCt_conj_codeCtBar hq2 hq_even f j γ t t' δ)
      (abs_pos.mpr hτ0) hτ

/-! ### Theorem 1: Proposed $(p 2^{k+1}, 2^m)\text{-ZCCS}_{2^{k+1}}^{p 2^m}$ and Optimality -/

/-- The family of $p 2^{k+1}$ codes
$\{\psi_{2^{m+s}-p2^m}(U_t^\lambda), \psi^*_{2^{m+s}-p2^m}(V_t^\lambda) :
0 \le t < 2^k, 0 \le \lambda < p\}$ in Theorem 1 (Equation (16), line 476), indexed by
$\mu \in \mathrm{Fin} (p \cdot 2^{k+1})$ via `finProdFinEquiv : Fin p × Fin (2 ^ (k + 1)) ≃
Fin (p * 2 ^ (k + 1))` and constituent index $\nu \in \mathrm{Fin} (2^{k+1})$. -/
noncomputable def theorem1CodeSet {m q k p s : ℕ} (hps : p ≤ 2 ^ s)
    (f : GeneralizedBooleanFunction m q) (j : Fin k → Fin m) (γ : Fin m) :
    Fin (p * 2 ^ (k + 1)) → Fin (2 ^ (k + 1)) → Fin (p * 2 ^ m) → ℂ :=
  fun μ ν ↦
    let lam : Fin p := (finProdFinEquiv.symm μ).1
    let c : Fin (2 ^ (k + 1)) := (finProdFinEquiv.symm μ).2
    let pair := (splitFinFunEquiv k).symm (binaryVec ν)
    if h : c.val < 2 ^ k then
      psiTruncCode q hps (codeUtLambda p s f j γ ⟨c.val, h⟩ lam) pair
    else
      conjCode (psiTruncCode q hps (codeVtLambda p s f j γ ⟨c.val - 2 ^ k, sub_two_pow_lt c⟩ lam))
        pair

/-- **Theorem 1** (Section III, lines 473–479):
Let $f : \mathbb{Z}_2^m \to \mathbb{Z}_q$ be a second-order GBF satisfying the path-after-deletion
condition of Lemma 1, and let $p \le 2^s$. Then the set of codes
$\{\psi_{2^{m+s}-p2^m}(U_t^\lambda), \psi^*_{2^{m+s}-p2^m}(V_t^\lambda) :
0 \le t < 2^k, 0 \le \lambda < p\}$ forms a $(p 2^{k+1}, 2^m)\text{-ZCCS}_{2^{k+1}}^{p 2^m}$. -/
theorem theorem1_zccs {m q k l p s : ℕ} (hps : p ≤ 2 ^ s)
    {f : GeneralizedBooleanFunction m q} {j : Fin k → Fin m} {γ : Fin m}
    (hP : PathAfterDeletionData (l := l) f j γ) :
    IsZCCS (2 ^ m) (theorem1CodeSet hps f j γ) := by
  let e : Fin (2 ^ (k + 1)) ≃ ((Fin k → ZMod 2) × ZMod 2) :=
    (binaryVecEquiv (k + 1)).trans (splitFinFunEquiv k).symm
  have hcode_lt :
      ∀ (μ : Fin (p * 2 ^ (k + 1))) (h : (finProdFinEquiv.symm μ).2.val < 2 ^ k),
        theorem1CodeSet hps f j γ μ =
          fun ν ↦
            psiTruncCode q hps
              (codeUtLambda p s f j γ ⟨(finProdFinEquiv.symm μ).2.val, h⟩
                (finProdFinEquiv.symm μ).1) (e ν) := by
    intro μ h; ext ν idx
    dsimp only [theorem1CodeSet, e, Equiv.trans_apply, binaryVecEquiv_apply]
    split_ifs
    simp only [binaryVecEquiv_apply]
  have hcode_ge :
      ∀ (μ : Fin (p * 2 ^ (k + 1))) (h : ¬ (finProdFinEquiv.symm μ).2.val < 2 ^ k),
        theorem1CodeSet hps f j γ μ =
          fun ν ↦
            conjCode
              (psiTruncCode q hps
                (codeVtLambda p s f j γ
                  ⟨(finProdFinEquiv.symm μ).2.val - 2 ^ k,
                    sub_two_pow_lt (finProdFinEquiv.symm μ).2⟩
                  (finProdFinEquiv.symm μ).1)) (e ν) := by
    intro μ h; ext ν idx
    dsimp only [theorem1CodeSet, e, Equiv.trans_apply, binaryVecEquiv_apply]
    split_ifs
    simp only [binaryVecEquiv_apply]
  rw [isZCCS_def]
  refine ⟨fun μ ↦ ?_, fun μ τ hτ0 hτ ↦ ?_, fun μ₁ μ₂ hμ τ hτ ↦ ?_⟩
  · by_cases h : (finProdFinEquiv.symm μ).2.val < 2 ^ k
    · rw [hcode_lt μ h, codeCrossCorr_reindex e,
        theorem1_eq17_zero_corr hps hP]
      simp only [and_self, ite_true]
      push_cast; ring
    · rw [hcode_ge μ h, codeCrossCorr_reindex e,
        theorem1_eq22_V_corr hps hP _ _ _ _ (by positivity)]
      simp only [and_self, ite_true]
      push_cast; ring
  · by_cases h : (finProdFinEquiv.symm μ).2.val < 2 ^ k
    · rw [hcode_lt μ h, codeCrossCorr_reindex e]
      exact theorem1_eq20_ne_zero_corr hps hP _ _ _ _ hτ0 hτ
    · rw [hcode_ge μ h, codeCrossCorr_reindex e,
        theorem1_eq22_V_corr hps hP _ _ _ _ hτ]
      have hτ_ne : τ ≠ 0 := abs_pos.mp hτ0
      simp [hτ_ne]
  · by_cases h₁ : (finProdFinEquiv.symm μ₁).2.val < 2 ^ k <;>
      by_cases h₂ : (finProdFinEquiv.symm μ₂).2.val < 2 ^ k
    · rw [hcode_lt μ₁ h₁, hcode_lt μ₂ h₂, codeCrossCorr_reindex e]
      by_cases hτ0 : τ = 0
      · subst hτ0
        rw [theorem1_eq17_zero_corr hps hP]
        have hnot :
            ¬ ((⟨(finProdFinEquiv.symm μ₁).2.val, h₁⟩ : Fin (2 ^ k)) =
                ⟨(finProdFinEquiv.symm μ₂).2.val, h₂⟩ ∧
              (finProdFinEquiv.symm μ₁).1 = (finProdFinEquiv.symm μ₂).1) := by
          rintro ⟨ht, hlam⟩
          apply hμ
          apply finProdFinEquiv.symm.injective
          exact Prod.ext hlam (Fin.ext (Fin.mk.inj ht))
        simp only [hnot, ite_false]
      · exact theorem1_eq20_ne_zero_corr hps hP _ _ _ _ (abs_pos.mpr hτ0) hτ
    · rw [hcode_lt μ₁ h₁, hcode_ge μ₂ h₂, codeCrossCorr_reindex e]
      exact theorem1_eq28_cross_corr hP.hq2 hP.hq_even hps f j γ _ _ _ _ hτ
    · rw [hcode_ge μ₁ h₁, hcode_lt μ₂ h₂, codeCrossCorr_reindex e,
        ← neg_neg τ, codeCrossCorr_neg]
      have hτ_neg : |-τ| < (2 ^ m : ℤ) := by simpa using hτ
      rw [theorem1_eq28_cross_corr hP.hq2 hP.hq_even hps f j γ _ _ _ _ hτ_neg, star_zero]
    · rw [hcode_ge μ₁ h₁, hcode_ge μ₂ h₂, codeCrossCorr_reindex e,
        theorem1_eq22_V_corr hps hP _ _ _ _ hτ]
      have hnot :
          ¬ (τ = 0 ∧
            (⟨(finProdFinEquiv.symm μ₁).2.val - 2 ^ k,
                sub_two_pow_lt (finProdFinEquiv.symm μ₁).2⟩ : Fin (2 ^ k)) =
              ⟨(finProdFinEquiv.symm μ₂).2.val - 2 ^ k,
                sub_two_pow_lt (finProdFinEquiv.symm μ₂).2⟩ ∧
            (finProdFinEquiv.symm μ₁).1 = (finProdFinEquiv.symm μ₂).1) := by
        rintro ⟨_, ht, hlam⟩
        apply hμ
        apply finProdFinEquiv.symm.injective
        have heq := Fin.mk.inj ht
        exact Prod.ext hlam (Fin.ext (by omega))
      simp only [hnot, ite_false]

/-- Direct bridge from Theorem 1 (`theorem1_zccs`) to `PaperLib`'s canonical
`PaperLib.InformationTheory.IsTypeIZCCS` predicate. -/
theorem theorem1_isTypeIZCCS {m q k l p s : ℕ} (hps : p ≤ 2 ^ s)
    {f : GeneralizedBooleanFunction m q} {j : Fin k → Fin m} {γ : Fin m}
    (hP : PathAfterDeletionData (l := l) f j γ) :
    PaperLib.InformationTheory.IsTypeIZCCS
      (p * 2 ^ (k + 1)) (2 ^ (k + 1)) (2 ^ m) (p * 2 ^ m)
      (fun μ ↦ _root_.Matrix.of (theorem1CodeSet hps f j γ μ)) :=
  (isZCCS_iff_isTypeIZCCS (Nat.two_pow_pos m) (theorem1CodeSet hps f j γ)).mp
    (theorem1_zccs hps hP)

/-- **Optimality of Theorem 1** (Section III, line 577):
The constructed $(p 2^{k+1}, 2^m)\text{-ZCCS}_{2^{k+1}}^{p 2^m}$ is an optimal ZCCS satisfying
$K = M \lfloor N / Z \rfloor$ with $K = p 2^{k+1}$, $M = 2^{k+1}$, $N = p 2^m$, and $Z = 2^m$. -/
theorem theorem1_optimal_zccs {m q k l p s : ℕ} (hps : p ≤ 2 ^ s)
    {f : GeneralizedBooleanFunction m q} {j : Fin k → Fin m} {γ : Fin m}
    (hP : PathAfterDeletionData (l := l) f j γ) :
    IsOptimalZCCS (2 ^ m) (theorem1CodeSet hps f j γ) := by
  rw [isOptimalZCCS_iff]
  refine ⟨theorem1_zccs hps hP, ?_⟩
  rw [Nat.mul_div_cancel _ (Nat.two_pow_pos m), mul_comm]

/-- Every codeword entry of every code in `theorem1CodeSet` is a root of $z^\delta - 1$ where
$\delta = \mathrm{lcm}(p, q)$ (Section III, lines 441–443). -/
theorem theorem1CodeSet_pow_lcm_eq_one {m q k p s : ℕ} (hp : 0 < p) (hq : 0 < q) (hps : p ≤ 2 ^ s)
    (f : GeneralizedBooleanFunction m q) (j : Fin k → Fin m) (γ : Fin m)
    (μ : Fin (p * 2 ^ (k + 1))) (ν : Fin (2 ^ (k + 1))) (idx : Fin (p * 2 ^ m)) :
    (theorem1CodeSet hps f j γ μ ν idx) ^ (Nat.lcm p q) = 1 := by
  dsimp [theorem1CodeSet]
  split_ifs with h
  · rw [psiTruncCode, codeUtLambda, psiTrunc]
    exact psiPBF_pbfUtLambdaFunc_pow_lcm_eq_one hp hq f j γ _ _ _ _ _
  · rw [conjCode_apply, psiTruncCode, codeVtLambda, psiTrunc]
    exact star_psiPBF_pbfVtLambdaFunc_pow_lcm_eq_one hp hq f j γ _ _ _ _ _

/-! ### Remark 1 ($p = 2$) and Example 1 (Optimal $(12, 8)\text{-ZCCS}_4^{24}$ with $\delta = 6$) -/

/-- **Remark 1** (Section III, lines 578–583):
For $p = 2$ and even $q \ge 2$, $\delta = \mathrm{lcm}(2, q) = q$, the PBFs $F^\lambda$ and
$G^\lambda$ reduce to $\mathbb{Z}_q$-valued GBFs of $m + s$ variables, and Theorem 1 yields an
optimal $(2 \cdot 2^{k+1}, 2^m)\text{-ZCCS}_{2^{k+1}}^{2 \cdot 2^m}$ whose codeword entries are
$q$-th roots of unity ($z^q - 1 = 0$). -/
theorem remark1_p_eq_two {m q k l s : ℕ} (hs : 0 < s)
    {f : GeneralizedBooleanFunction m q} {j : Fin k → Fin m} {γ : Fin m}
    (hP : PathAfterDeletionData (l := l) f j γ) :
    Nat.lcm 2 q = q ∧
    IsOptimalZCCS (2 ^ m)
      (theorem1CodeSet (p := 2) (s := s)
        (by
          have : 2 ^ 1 ≤ 2 ^ s := Nat.pow_le_pow_right (by decide) hs
          simpa using this) f j γ) ∧
    ∀ (μ : Fin (2 * 2 ^ (k + 1))) (ν : Fin (2 ^ (k + 1))) (idx : Fin (2 * 2 ^ m)),
      (theorem1CodeSet (p := 2) (s := s)
        (by
          have : 2 ^ 1 ≤ 2 ^ s := Nat.pow_le_pow_right (by decide) hs
          simpa using this) f j γ μ ν idx) ^ q = 1 := by
  have hdvd : 2 ∣ q := even_iff_two_dvd.mp hP.hq_even
  have hlcm : Nat.lcm 2 q = q := Nat.lcm_eq_right hdvd
  have h2s : 2 ≤ 2 ^ s := by
    have : 2 ^ 1 ≤ 2 ^ s := Nat.pow_le_pow_right (by decide) hs
    simpa using this
  have hq : 0 < q := by have := hP.hq2; omega
  refine ⟨hlcm, theorem1_optimal_zccs h2s hP, fun μ ν idx ↦ ?_⟩
  have hpow := theorem1CodeSet_pow_lcm_eq_one (by decide) hq h2s f j γ μ ν idx
  rwa [hlcm] at hpow

/-- **Example 1** GBF $f : \mathbb{Z}_2^3 \to \mathbb{Z}_2$ defined by $f(x_0, x_1, x_2) = x_1 x_2$
for $q = 2, p = 3, m = 3, k = 1, s = 2$ (Section III, lines 586–588). -/
def example1Gbf : GeneralizedBooleanFunction 3 2 :=
  fun x ↦ x 1 * x 2

/-- Vertex partition `Fin 1 ⊕ Fin 2 ≃ Fin 3` for Example 1 separating the deleted vertex
$x_0$ (`j 0 = 0`) from the remaining path $(x_1, x_2)$ (`π 0 = 1, π 1 = 2`). -/
def example1PartitionEquiv : Fin 1 ⊕ Fin 2 ≃ Fin 3 where
  toFun := Sum.elim (fun _ ↦ 0) (fun r ↦ ⟨r.val + 1, by omega⟩)
  invFun i := if h : i.val = 0 then Sum.inl 0 else Sum.inr ⟨i.val - 1, by omega⟩
  left_inv := by decide
  right_inv := by decide

/-- Path-after-deletion certificate for $f(x_0, x_1, x_2) = x_1 x_2$ in Example 1. -/
def example1PathData :
    PathAfterDeletionData (l := 2) example1Gbf (fun _ : Fin 1 ↦ (0 : Fin 3)) (2 : Fin 3) where
  hq2 := le_rfl
  hq_even := ⟨1, rfl⟩
  hl := by decide
  secondOrder := by intro S hS; revert S; decide
  π r := ⟨r.val + 1, by omega⟩
  partitionEquiv := example1PartitionEquiv
  partitionEquiv_inl := by decide
  partitionEquiv_inr := by decide
  endVertex := by decide
  pathWeights := by decide

/-- **Example 1** (Section III, lines 586–606):
For $q = 2, p = 3, m = 3, k = 1, s = 2$ and $f(x_0, x_1, x_2) = x_1 x_2$, the code set
$\{\psi_8(U_t^\lambda), \psi_8^*(V_t^\lambda) : 0 \le t \le 1, 0 \le \lambda \le 2\}$ forms an
optimal $(12, 8)\text{-ZCCS}_4^{24}$ whose codeword components satisfy $z^6 - 1 = 0$ with
$\delta = \mathrm{lcm}(3, 2) = 6$. -/
theorem example1_optimal_zccs :
    IsOptimalZCCS (2 ^ 3)
      (theorem1CodeSet (p := 3) (s := 2) (by decide : 3 ≤ 2 ^ 2)
        example1Gbf (fun _ : Fin 1 ↦ (0 : Fin 3)) (2 : Fin 3)) ∧
    Nat.lcm 3 2 = 6 ∧
    ∀ (μ : Fin (3 * 2 ^ (1 + 1))) (ν : Fin (2 ^ (1 + 1))) (idx : Fin (3 * 2 ^ 3)),
      (theorem1CodeSet (p := 3) (s := 2) (by decide : 3 ≤ 2 ^ 2)
        example1Gbf (fun _ : Fin 1 ↦ (0 : Fin 3)) (2 : Fin 3) μ ν idx) ^ 6 = 1 := by
  refine ⟨theorem1_optimal_zccs (by decide) example1PathData, by decide, fun μ ν idx ↦ ?_⟩
  exact theorem1CodeSet_pow_lcm_eq_one (by decide) (by decide) (by decide)
    example1Gbf (fun _ : Fin 1 ↦ (0 : Fin 3)) (2 : Fin 3) μ ν idx

end Papers.arxiv_2104_10062
