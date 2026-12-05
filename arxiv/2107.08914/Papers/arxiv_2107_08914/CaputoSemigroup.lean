module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: N. D. Cong, "Semigroup property of
   fractional differential operators and its applications", arXiv:2107.08914,
   https://arxiv.org/abs/2107.08914. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_08914.Defs

import Papers.arxiv_2107_08914.RiemannLiouvilleSemigroup
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff

/-!
# Partial Semigroup Property of Caputo Fractional Differential Operators

Formalizes Subsection 3.2 of N. D. Cong (`arXiv:2107.08914`), establishing the partial semigroup
properties of the Caputo fractional differential operator ${}^C D_a^\alpha$ on Banach-space-valued
functions over $[a, b]$, sharpness counterexamples outside the semigroup parameter regimes, and
the counterexample and repair for Proposition 11(iii).

## Main declarations

- `Papers.arxiv_2107_08914.prp_Cap1`: partial semigroup property for $0 < \beta < \alpha < 1$.
- `Papers.arxiv_2107_08914.thm_Cap2`: partial semigroup property for
  $\lceil \alpha \rceil - 1 \le \beta < \alpha$.
- `Papers.arxiv_2107_08914.thm_Cap3_part1`, `Papers.arxiv_2107_08914.thm_Cap3_part2`:
  direct and converse partial semigroup theorems for Caputo fractional operators.
- `Papers.arxiv_2107_08914.thm_Cap4`: semigroup property with classical derivatives $D^l f$.
- `Papers.arxiv_2107_08914.prp_Cap5_i`, `Papers.arxiv_2107_08914.prp_Cap5_ii`,
  `Papers.arxiv_2107_08914.prp_Cap5_iii_counterexample`,
  `Papers.arxiv_2107_08914.prp_Cap5_iii_sharp`: sharpness counterexamples and repair.
- `Papers.arxiv_2107_08914.rem_Cap_left_ne_zero`: non-vanishing left-endpoint witness.
- `Papers.arxiv_2107_08914.defCap_rlDiff_counterexample`: counterexample refuting the literal
  Definition 2 preamble condition ${}^{RL}D_a^\alpha f \in L_1[a, b]$ on the constant function $1$.

## Source correspondence

* `main.tex` (`arXiv:2107.08914`, Subsection 3.2):
  - Proposition 7 (`\label{prp.Cap1}`, `main.tex:369-389`): `prp_Cap1`.
  - Theorem 8 (`\label{thm.Cap2}`, `main.tex:410-504`): `thm_Cap2`.
  - Theorem 9 (`\label{thm.Cap3}`, `main.tex:508-569`): `thm_Cap3_part1`, `thm_Cap3_part2`.
  - Theorem 10 (`\label{thm.Cap4}`, `main.tex:571-594`): `thm_Cap4`.
  - Proposition 11 (`\label{prp.Cap5}`, `main.tex:597-633`): `prp_Cap5_i`, `prp_Cap5_ii`,
    `prp_Cap5_iii_counterexample`, `prp_Cap5_iii_sharp`.
  - Remark 12(i) (`\label{rem.Cap}`, `main.tex:636`): `rem_Cap_left_ne_zero`.

## Formalization notes

* In Definition 2 (`main.tex:169-170`), the preamble asks for ${}^{RL}D_a^\alpha f \in
  L_1[a, b]$ rather than ${}^{RL}D_a^\alpha(f - T_{m-1}[f; a]) \in L_1[a, b]$; for $\alpha = 3/2$
  on $[0, 1]$, the constant function $1 \in C^2([0, 1])$ is continuously Caputo
  $(3/2)$-differentiable yet fails `IsRLDiffOn (3 / 2) 0 1` (`defCap_rlDiff_counterexample`).
* In Proposition 11(iii) (`main.tex:604-605`), the claim asserts that for all non-integer
  $\beta, \gamma > 0$ there exists $h \in C^{\lceil \beta \rceil - 1}[a, b]$ with Caputo
  derivatives violating ${}^C D_a^\gamma({}^C D_a^\beta h) = {}^C D_a^{\beta + \gamma} h$.
  For $\beta = 1/2$, $\gamma = 2/3$ on $[0, 1]$, requiring the Definition 2 domain regularity
  $h \in C^{\lceil \beta + \gamma \rceil - 1}[0, 1] = C^1[0, 1]$ forces $D h(0) = 0$ and equality
  everywhere (`prp_Cap5_iii_counterexample`), while $(t - 0)^{1/2} \notin C^1[0, 1]$
  (`prp_Cap5_iii_rpow_not_contDiffOn`). Under $\beta + \gamma \le \lceil \beta \rceil$,
  $h(t) = (t - a)^\beta$ works (`prp_Cap5_iii_sharp`); for $\gamma > 1$ with
  $\{\beta\} + \{\gamma\} \le 1$, higher-power witnesses $(t - a)^{\beta + \lceil \gamma \rceil
  - 1}$
  still violate the semigroup identity.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace Papers.arxiv_2107_08914

/-! ### 1. Arithmetic, Higher-Derivative, and Shifted-Power Helpers -/

private lemma ceil_eq_one {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) : Nat.ceil x = 1 :=
  (Nat.ceil_eq_iff Nat.one_ne_zero).mpr ⟨by simpa using hx0, by simpa using hx1⟩

private lemma nat_ceil_ge_two_of_one_lt {x : ℝ} (hx : 1 < x) : 2 ≤ Nat.ceil x := by
  by_contra hle; have : (Nat.ceil x : ℝ) ≤ 1 := by exact_mod_cast (by omega : Nat.ceil x ≤ 1)
  linarith [Nat.le_ceil x]

private lemma natCast_ne_of_between {n : ℕ} {x : ℝ} (hlo : (n : ℝ) < x)
    (hhi : x < (n : ℝ) + 1) : ∀ k : ℕ, x ≠ (k : ℝ) := fun k hk ↦ by
  rw [hk] at hlo hhi; have h1 : n < k := Nat.cast_lt.mp hlo
  have h2 : k < n + 1 := Nat.cast_lt.mp (by push_cast; exact hhi); omega

private lemma nat_ceil_sub_natCast {α : ℝ} {l : ℕ} (hα : (l : ℝ) < α) :
    Nat.ceil (α - (l : ℝ)) = Nat.ceil α - l := by
  set m := Nat.ceil α
  have hlm : l < m := by
    by_contra hle; have : (m : ℝ) ≤ (l : ℝ) := Nat.cast_le.mpr (by omega)
    linarith [Nat.le_ceil α]
  refine (Nat.ceil_eq_iff (Nat.sub_pos_of_lt hlm).ne').mpr ⟨?_, ?_⟩
  · have hm1 : ((m - 1 : ℕ) : ℝ) < α := by
      by_contra hle; push Not at hle; have := Nat.ceil_le.mpr hle; omega
    rw [show m - l - 1 = (m - 1) - l by omega, Nat.cast_sub (by omega)]; linarith
  · rw [Nat.cast_sub hlm.le]; linarith [Nat.le_ceil α]

private lemma contDiffOn_and_iteratedDerivWithin_add {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {a b : ℝ} (hab : a < b) :
    ∀ (n d : ℕ) {g : ℝ → E}, ContDiffOn ℝ ((n + d : ℕ) : ℕ∞ω) g (Icc a b) →
      ContDiffOn ℝ (d : ℕ∞ω) (iteratedDerivWithin n g (Icc a b)) (Icc a b) ∧
        ∀ x ∈ Icc a b,
          iteratedDerivWithin d (iteratedDerivWithin n g (Icc a b)) (Icc a b) x =
            iteratedDerivWithin (n + d) g (Icc a b) x
  | 0, _, _, hg => by
    rw [iteratedDerivWithin_zero, zero_add]; exact ⟨by simpa [zero_add] using hg, fun _ _ ↦ rfl⟩
  | n + 1, d, g, hg => by
    have hdg : ContDiffOn ℝ ((n + d : ℕ) : ℕ∞ω) (derivWithin g (Icc a b)) (Icc a b) :=
      (by simpa [Nat.cast_add, add_assoc, add_comm, add_left_comm] using hg :
        ContDiffOn ℝ (((n + d : ℕ) : ℕ∞ω) + 1) g (Icc a b)).derivWithin
        (uniqueDiffOn_Icc hab) le_rfl
    obtain ⟨ih_cd, ih_eq⟩ := contDiffOn_and_iteratedDerivWithin_add hab n d hdg
    rw [iteratedDerivWithin_succ']
    exact ⟨ih_cd, fun x hx ↦ by
      rw [ih_eq x hx, show n + 1 + d = n + d + 1 by omega, iteratedDerivWithin_succ']⟩

private lemma not_bdd_mul_sub_rpow {a b C p : ℝ} (hab : a < b) (hC : C ≠ 0) (hp : p < 0)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Icc a b))
    (heq : ∀ t ∈ Ioo a b, g t = C * (t - a) ^ p) : False := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  set K : ℝ := max (M / |C|) 0 + 1; have hK_pos : 0 < K := by positivity
  set u : ℝ := min ((b - a) / 2) (K ^ (-1 / (-p)))
  have hu_pos : 0 < u := lt_min (half_pos (sub_pos.mpr hab)) (Real.rpow_pos_of_pos hK_pos _)
  have hu_lt : u < b - a := lt_of_le_of_lt (min_le_left _ _) (half_lt_self (sub_pos.mpr hab))
  have hmem_oo : a + u ∈ Ioo a b := ⟨by linarith, by linarith⟩
  have hnorm : ‖g (a + u)‖ ≤ M := hM (a + u) (Ioo_subset_Icc_self hmem_oo)
  rw [heq (a + u) hmem_oo, add_sub_cancel_left, Real.norm_eq_abs, abs_mul,
    abs_of_pos (Real.rpow_pos_of_pos hu_pos _)] at hnorm
  have hle_K : u ^ p ≤ M / |C| := (le_div_iff₀' (abs_pos.mpr hC)).mpr hnorm
  have hK_le : K ≤ u ^ p := by
    have hpow := Real.rpow_le_rpow_of_nonpos hu_pos (min_le_right ((b - a) / 2) _) hp.le
    rwa [← Real.rpow_mul hK_pos.le, show (-1 / (-p)) * p = 1 by field_simp [hp.ne],
      Real.rpow_one] at hpow
  linarith [lt_of_le_of_lt (le_max_left (M / |C|) 0) (lt_add_one _)]

private lemma not_contDiffOn_one_rpow_const {c C a b : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (hC : C ≠ 0) (hab : a < b) {f : ℝ → ℝ}
    (hf : EqOn f (fun t : ℝ ↦ C * (t - a) ^ c) (Icc a b)) :
    ¬ ContDiffOn ℝ 1 f (Icc a b) := fun hcd ↦ by
  refine not_bdd_mul_sub_rpow hab (mul_ne_zero hC hc0.ne') (sub_neg.mpr hc1)
    (hcd.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl) fun t ht ↦ ?_
  have hev : f =ᶠ[𝓝 t] fun s : ℝ ↦ C * (s - a) ^ c :=
    Eventually.mono (Ioo_mem_nhds ht.1 ht.2) fun _ hs ↦ hf (Ioo_subset_Icc_self hs)
  have hder : HasDerivAt (fun s : ℝ ↦ C * (s - a) ^ c) (C * (c * (t - a) ^ (c - 1))) t := by
    simpa [mul_one] using (((hasDerivAt_id' t).sub_const a).rpow_const
      (p := c) (Or.inl (sub_pos.mpr ht.1).ne')).const_mul C
  rw [derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2), hev.deriv_eq, hder.deriv, mul_assoc]

private lemma not_isContRLDiffOn_rpow_lt_one {c δ a b : ℝ} (hc0 : 0 < c) (hcδ : c < δ)
    (hδ1 : δ < 1) (hab : a < b) :
    ¬ IsContRLDiffOn δ a b (fun t : ℝ ↦ (t - a) ^ c) := fun hrl ↦ by
  have hceil : Nat.ceil δ = 1 := ceil_eq_one (hc0.trans hcδ) hδ1.le
  set G : ℝ → ℝ := rlIntegral ((Nat.ceil δ : ℝ) - δ) a (fun t : ℝ ↦ (t - a) ^ c)
  have hcd : ContDiffOn ℝ 1 G (Icc a b) := by simpa [G, hceil] using hrl.contDiffOn_rlIntegral
  have hC_ne : Real.Gamma (c + 1) / Real.Gamma (c + 1 - δ) ≠ 0 :=
    div_ne_zero (Real.Gamma_pos_of_pos (by linarith)).ne'
      (Real.Gamma_pos_of_pos (by linarith)).ne'
  refine not_bdd_mul_sub_rpow hab hC_ne (sub_neg.mpr hcδ)
    (hcd.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl) fun t ht ↦ ?_
  have hev : G =ᶠ[𝓝 t] riemannLiouvilleIntegral ((1 : ℕ) - δ) a (fun s : ℝ ↦ (s - a) ^ c) :=
    Eventually.mono (Ioi_mem_nhds ht.1) fun _ _ ↦ by
      dsimp only [G]; rw [hceil, Nat.cast_one, rlIntegral_of_pos (sub_pos.mpr hδ1)]
  rw [derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2), hev.deriv_eq, ← iteratedDeriv_one,
    ← riemannLiouvilleDerivOrder_def 1 δ a _ t]
  exact riemannLiouvilleDerivOrder_sub_rpow_of_pos ht.1 (by linarith) (by simpa using hδ1)
    (by linarith)

private lemma hasDerivWithinAt_sub_rpow {a b p t : ℝ} (hp : 1 < p) (ht : t ∈ Icc a b) :
    HasDerivWithinAt (fun s : ℝ ↦ (s - a) ^ p) (p * (t - a) ^ (p - 1)) (Icc a b) t := by
  rcases eq_or_lt_of_le ht.1 with rfl | hat
  · have hp1 : 0 < p - 1 := sub_pos.mpr hp
    rw [sub_self, Real.zero_rpow hp1.ne', mul_zero, hasDerivWithinAt_iff_tendsto_slope]
    have hcont : Continuous (fun s : ℝ ↦ (s - a) ^ (p - 1)) :=
      (continuous_id.sub continuous_const).rpow_const fun _ ↦ Or.inr hp1.le
    refine ((by simpa [sub_self, Real.zero_rpow hp1.ne'] using hcont.tendsto a :
        Tendsto (fun s : ℝ ↦ (s - a) ^ (p - 1)) (𝓝 a) (𝓝 0)).mono_left
      nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have has : 0 < s - a := sub_pos.mpr (lt_of_le_of_ne hs.1.1 (Ne.symm hs.2))
    rw [slope_def_field, sub_self, Real.zero_rpow (by linarith : p ≠ 0), sub_zero,
      Real.rpow_sub has, Real.rpow_one, div_eq_mul_inv]
  · simpa [mul_one] using (((hasDerivAt_id' t).sub_const a).rpow_const (p := p)
      (Or.inl (sub_pos.mpr hat).ne')).hasDerivWithinAt

private lemma contDiffOn_and_iteratedDerivWithin_sub_rpow :
    ∀ (n : ℕ) {a b p : ℝ}, a < b → (n : ℝ) < p →
      ContDiffOn ℝ n (fun t : ℝ ↦ (t - a) ^ p) (Icc a b) ∧
        ∀ t ∈ Icc a b,
          iteratedDerivWithin n (fun s : ℝ ↦ (s - a) ^ p) (Icc a b) t =
            (∏ j ∈ Finset.range n, (p - (j : ℝ))) * (t - a) ^ (p - (n : ℝ))
  | 0, _, _, p, _, hp =>
    ⟨contDiffOn_zero.mpr ((continuous_id.sub continuous_const).rpow_const fun _ ↦
      Or.inr (by simpa using hp.le)).continuousOn, fun _ _ ↦ by simp⟩
  | n + 1, a, b, p, hab, hp => by
    have hunique := uniqueDiffOn_Icc hab
    have hp1 : 1 < p := lt_of_le_of_lt (by exact_mod_cast Nat.succ_pos n) hp
    have hhas : ∀ t ∈ Icc a b,
        HasDerivWithinAt (fun s : ℝ ↦ (s - a) ^ p) (p * (t - a) ^ (p - 1)) (Icc a b) t :=
      fun _ ht ↦ hasDerivWithinAt_sub_rpow hp1 ht
    have hder : EqOn (derivWithin (fun s : ℝ ↦ (s - a) ^ p) (Icc a b))
        (fun t : ℝ ↦ p * (t - a) ^ (p - 1)) (Icc a b) := fun t ht ↦
      (hhas t ht).derivWithin (hunique.uniqueDiffWithinAt ht)
    obtain ⟨ih_cd, ih_der⟩ := contDiffOn_and_iteratedDerivWithin_sub_rpow n hab
      (p := p - 1) (by push_cast at hp; linarith)
    have hcd_succ : ContDiffOn ℝ ((n : ℕ∞ω) + 1) (fun t : ℝ ↦ (t - a) ^ p) (Icc a b) := by
      rw [contDiffOn_succ_iff_derivWithin hunique]
      exact ⟨fun t ht ↦ (hhas t ht).differentiableWithinAt, fun h ↦ by simp at h,
        (contDiffOn_const.mul ih_cd).congr hder⟩
    refine ⟨by simpa [Nat.cast_add] using hcd_succ, fun t ht ↦ ?_⟩
    rw [iteratedDerivWithin_succ', iteratedDerivWithin_congr hder ht,
      show (fun s : ℝ ↦ p * (s - a) ^ (p - 1)) = p • (fun s : ℝ ↦ (s - a) ^ (p - 1)) from rfl,
      iteratedDerivWithin_const_smul_field, ih_der t ht, smul_eq_mul, Finset.prod_range_succ']
    simp only [Nat.cast_zero, sub_zero, Nat.cast_add, Nat.cast_one]
    have hprod_eq : (∏ j ∈ Finset.range n, (p - ((j : ℝ) + 1))) =
        ∏ j ∈ Finset.range n, (p - 1 - (j : ℝ)) := Finset.prod_congr rfl fun _ _ ↦ by ring
    rw [show p - ((n : ℝ) + 1) = p - 1 - (n : ℝ) by ring, hprod_eq]; ring

private lemma gamma_add_nat_eq_prod_mul_gamma :
    ∀ (n : ℕ) {z : ℝ}, (∀ k < n, z + (k : ℝ) ≠ 0) →
      Real.Gamma (z + (n : ℝ)) = (∏ k ∈ Finset.range n, (z + (k : ℝ))) * Real.Gamma z
  | 0, _, _ => by simp
  | n + 1, z, hz => by
    rw [Nat.cast_add, Nat.cast_one, ← add_assoc, Real.Gamma_add_one (hz n (Nat.lt_succ_self n)),
      gamma_add_nat_eq_prod_mul_gamma n fun k hk ↦ hz k (Nat.lt_succ_of_lt hk),
      Finset.prod_range_succ]; ring

/-! ### 2. Partial Semigroup Properties for Caputo Operators -/

/-- Partial semigroup property of Caputo fractional differential operators for orders
$0 < \beta < \alpha < 1$: if $f \in C([a, b])$ is continuously Caputo $\alpha$-differentiable on
$[a, b]$, then $f$ is continuously Caputo $\beta$-differentiable with $({}^C D_a^\beta f)(a) = 0$,
and ${}^C D_a^\beta f$ is continuously Caputo $(\alpha - \beta)$-differentiable with
${}^C D_a^{\alpha - \beta}({}^C D_a^\beta f) = {}^C D_a^\alpha f$ on $[a, b]$. -/
theorem prp_Cap1 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {α β a b : ℝ} {f : ℝ → E} (hβ0 : 0 < β) (hβα : β < α) (hα1 : α < 1) (hab : a < b)
    (hf : IsContCaputoDiffOn α a b f) :
    IsContCaputoDiffOn β a b f ∧
      ContinuousOn (caputoDerivWithin β a b f) (Icc a b) ∧
      caputoDerivWithin β a b f a = 0 ∧
      IsContCaputoDiffOn (α - β) a b (caputoDerivWithin β a b f) ∧
      ∀ x ∈ Icc a b,
        caputoDerivWithin (α - β) a b (caputoDerivWithin β a b f) x =
          caputoDerivWithin α a b f x := by
  have hα0 : 0 < α := hβ0.trans hβα; have hβ1 : β < 1 := hβα.trans hα1
  have hαβ_pos : 0 < α - β := sub_pos.mpr hβα; let g : ℝ → E := fun t ↦ f t - f a
  obtain ⟨hg_β, hg_cont, hg_a, hg_αβ, hg_eq⟩ := thm_RL1_part1 hβ0.le hβα hα1 hab
    ((isContCaputoDiffOn_of_pos_lt_one_iff hα0 hα1).mp hf)
  have hf1_eq : caputoDerivWithin β a b f = rlDerivWithin β a b g :=
    funext fun t ↦ caputoDerivWithin_of_pos_lt_one hβ0 hβ1 a b f t
  have hf1_a : caputoDerivWithin β a b f a = 0 := by rw [hf1_eq, hg_a]
  have hf1_sub : (fun t ↦ caputoDerivWithin β a b f t - caputoDerivWithin β a b f a) =
      rlDerivWithin β a b g := by ext t; simp [hf1_a, hf1_eq]
  refine ⟨(isContCaputoDiffOn_of_pos_lt_one_iff hβ0 hβ1).mpr hg_β, by rwa [hf1_eq], hf1_a,
    by rw [isContCaputoDiffOn_of_pos_lt_one_iff hαβ_pos (by linarith), hf1_sub]; exact hg_αβ,
    fun x hx ↦ ?_⟩
  rw [caputoDerivWithin_of_pos_lt_one hαβ_pos (by linarith), hf1_sub, hg_eq x hx,
    caputoDerivWithin_of_pos_lt_one hα0 hα1]

/-- Partial semigroup property of Caputo fractional differential operators for general
$\alpha > 0$ and $\lceil \alpha \rceil - 1 \le \beta < \alpha$: if
$f \in C^{\lceil \alpha \rceil - 1}([a, b])$ is continuously Caputo $\alpha$-differentiable on
$[a, b]$, then $f$ is continuously Caputo $\beta$-differentiable (with
$({}^C D_a^\beta f)(a) = 0$ if $\beta \notin \mathbb{N}$), and ${}^C D_a^\beta f$ is
continuously Caputo $(\alpha - \beta)$-differentiable with
${}^C D_a^{\alpha - \beta}({}^C D_a^\beta f) = {}^C D_a^\alpha f$ on $[a, b]$. -/
theorem thm_Cap2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {α β a b : ℝ} {f : ℝ → E} (hα : 0 < α) (hβ_ge : (Nat.ceil α : ℝ) - 1 ≤ β)
    (hβα : β < α) (hab : a < b) (hf : IsContCaputoDiffOn α a b f) :
    IsContCaputoDiffOn β a b f ∧
      ContinuousOn (caputoDerivWithin β a b f) (Icc a b) ∧
      ((∀ n : ℕ, β ≠ (n : ℝ)) → caputoDerivWithin β a b f a = 0) ∧
      IsContCaputoDiffOn (α - β) a b (caputoDerivWithin β a b f) ∧
      ∀ x ∈ Icc a b,
        caputoDerivWithin (α - β) a b (caputoDerivWithin β a b f) x =
          caputoDerivWithin α a b f x := by
  have hunique := uniqueDiffOn_Icc hab; set m : ℕ := Nat.ceil α
  have hm_pos : 1 ≤ m := Nat.ceil_pos.mpr hα
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  have hk_sub : m - 1 = k := by omega
  have hm_real : (m : ℝ) = (k : ℝ) + 1 := by exact_mod_cast hk
  have hβ_ge_k : (k : ℝ) ≤ β := by linarith
  let u : ℝ → E := iteratedDerivWithin k f (Icc a b)
  have hf_cd_k : ContDiffOn ℝ k f (Icc a b) := hk_sub ▸ hf.contDiffOn
  by_cases hα_nat : ∃ n : ℕ, α = (n : ℝ)
  · obtain ⟨n, rfl⟩ := hα_nat
    have hn_eq_m : n = m := by simp [m]
    have hn_real : (n : ℝ) = (k : ℝ) + 1 := by rw [hn_eq_m, hm_real]
    have hf_cd_m : ContDiffOn ℝ m f (Icc a b) := hn_eq_m ▸ isContCaputoDiffOn_natCast_iff.mp hf
    have hu_cd1 : ContDiffOn ℝ 1 u (Icc a b) :=
      ((contDiffOn_nat_succ_iff_contDiffOn_one_iteratedDerivWithin hunique).mp
        (by simpa [hk] using hf_cd_m : ContDiffOn ℝ (k + 1 : ℕ) f (Icc a b))).2
    rcases eq_or_lt_of_le hβ_ge_k with rfl | hk_lt_β
    · have hβ_cap : IsContCaputoDiffOn (k : ℝ) a b f := isContCaputoDiffOn_natCast_iff.mpr hf_cd_k
      have hf1_eq : EqOn (caputoDerivWithin (k : ℝ) a b f) u (Icc a b) := fun x hx ↦
        caputoDerivWithin_natCast hab hx f hf_cd_k
      have hαβ_eq : (n : ℝ) - (k : ℝ) = ((1 : ℕ) : ℝ) := by rw [hn_real]; push_cast; ring
      refine ⟨hβ_cap, hβ_cap.continuousOn_caputoDerivWithin hab, fun h ↦ absurd rfl (h k),
        by rw [hαβ_eq, isContCaputoDiffOn_natCast_iff]; exact hu_cd1.congr hf1_eq, fun x hx ↦ ?_⟩
      rw [caputoDerivWithin_congr hab hx hf1_eq, hαβ_eq,
        caputoDerivWithin_natCast hab hx u (by simpa using hu_cd1), iteratedDerivWithin_one,
        ← iteratedDerivWithin_succ, show k + 1 = m by omega, ← hn_eq_m,
        caputoDerivWithin_natCast hab hx f (by rwa [hn_eq_m])]
    · have hβ_pos : 0 < β := lt_of_le_of_lt (Nat.cast_nonneg k) hk_lt_β
      have hβ_nonnat : ∀ j : ℕ, β ≠ (j : ℝ) := natCast_ne_of_between hk_lt_β (by linarith)
      have hceil_β : Nat.ceil β = m := (Nat.ceil_eq_iff (by omega : m ≠ 0)).mpr
        ⟨by rw [Nat.cast_sub hm_pos, Nat.cast_one]; linarith, by linarith⟩
      have hβ'_pos : 0 < β - (k : ℝ) := sub_pos.mpr hk_lt_β
      have hβ'_lt : β - (k : ℝ) < 1 := by linarith
      obtain ⟨hβ_cap, _, hβ_left⟩ := isContCaputoDiffOn_of_contDiffOn_ceil hβ_pos.le hab
        (by rwa [hceil_β] : ContDiffOn ℝ (Nat.ceil β) f (Icc a b))
      let v : ℝ → E := fun t ↦ u t - u a
      obtain ⟨_, _, hv_rl, hv_eq⟩ := thm_RL1_part1_iii hβ'_pos.le hβ'_lt.le hab
        (hu_cd1.sub contDiffOn_const) (sub_self (u a))
      have hceil_β_sub : Nat.ceil β - 1 = k := by rw [hceil_β, hk_sub]
      have hf1_eq : EqOn (caputoDerivWithin β a b f)
          (rlDerivWithin (β - (k : ℝ)) a b v) (Icc a b) := fun x hx ↦ by
        rw [caputoDerivWithin_eq_non_nat_reduce hβ_pos hβ_nonnat hab
          (by rwa [hceil_β_sub]) hx, hceil_β_sub, caputoDerivWithin_of_pos_lt_one hβ'_pos hβ'_lt]
      have hf1_a : caputoDerivWithin β a b f a = 0 := hβ_left hβ_nonnat
      have hαβ_eq : (n : ℝ) - β = 1 - (β - (k : ℝ)) := by linarith
      have hf1_sub_eq : EqOn (fun t ↦ caputoDerivWithin β a b f t - caputoDerivWithin β a b f a)
          (rlDerivWithin (β - (k : ℝ)) a b v) (Icc a b) := fun t ht ↦ by
        simp only [hf1_a, sub_zero]; exact hf1_eq ht
      refine ⟨hβ_cap, hβ_cap.continuousOn_caputoDerivWithin hab, fun _ ↦ hf1_a,
        (by rw [isContCaputoDiffOn_of_pos_lt_one_iff (sub_pos.mpr hβα) (by linarith), hαβ_eq]
            exact hv_rl.congr fun t ht ↦ (hf1_sub_eq ht).symm), fun x hx ↦ ?_⟩
      rw [caputoDerivWithin_of_pos_lt_one (sub_pos.mpr hβα) (by linarith),
        rlDerivWithin_congr hx hf1_sub_eq, hαβ_eq, hv_eq x hx, derivWithin_sub_const,
        ← iteratedDerivWithin_succ, show k + 1 = m by omega, ← hn_eq_m,
        caputoDerivWithin_natCast hab hx f (by rwa [hn_eq_m])]
  · push Not at hα_nat
    have hα_lt_m : α < (m : ℝ) := lt_of_le_of_ne (Nat.le_ceil α) (fun h ↦ hα_nat m h)
    have hu_cap : IsContCaputoDiffOn (α - (k : ℝ)) a b u := by
      have h := (isContCaputoDiffOn_non_nat_iff hα hα_nat hab).mp hf; rw [hk_sub] at h; exact h.2
    have hred_α : ∀ x ∈ Icc a b, caputoDerivWithin α a b f x =
        caputoDerivWithin (α - (k : ℝ)) a b u x := fun x hx ↦ by
      have h := caputoDerivWithin_eq_non_nat_reduce hα hα_nat hab (by rwa [hk_sub]) hx
      rwa [hk_sub] at h
    rcases eq_or_lt_of_le hβ_ge_k with rfl | hk_lt_β
    · have hβ_cap : IsContCaputoDiffOn (k : ℝ) a b f := isContCaputoDiffOn_natCast_iff.mpr hf_cd_k
      have hf1_eq : EqOn (caputoDerivWithin (k : ℝ) a b f) u (Icc a b) := fun x hx ↦
        caputoDerivWithin_natCast hab hx f hf_cd_k
      refine ⟨hβ_cap, hβ_cap.continuousOn_caputoDerivWithin hab, fun h ↦ absurd rfl (h k),
        hu_cap.congr hab hf1_eq.symm, fun x hx ↦ ?_⟩
      rw [caputoDerivWithin_congr hab hx hf1_eq, hred_α x hx]
    · have hβ_pos : 0 < β := lt_of_le_of_lt (Nat.cast_nonneg k) hk_lt_β
      have hβ_nonnat : ∀ n : ℕ, β ≠ (n : ℝ) := natCast_ne_of_between hk_lt_β (by linarith)
      have hceil_β_sub : Nat.ceil β - 1 = k := by
        have hcb : Nat.ceil β = m := (Nat.ceil_eq_iff (by omega : m ≠ 0)).mpr
          ⟨by rw [Nat.cast_sub hm_pos, Nat.cast_one]; linarith, (hβα.trans hα_lt_m).le⟩
        rw [hcb, hk_sub]
      obtain ⟨hu_β', _, hu1_a, hu1_cap, hu1_eq⟩ :=
        prp_Cap1 (sub_pos.mpr hk_lt_β) (by linarith) (by linarith : α - (k : ℝ) < 1) hab hu_cap
      have hβ_cap : IsContCaputoDiffOn β a b f := by
        rw [isContCaputoDiffOn_non_nat_iff hβ_pos hβ_nonnat hab, hceil_β_sub]
        exact ⟨hf_cd_k, hu_β'⟩
      have hf1_eq : EqOn (caputoDerivWithin β a b f) (caputoDerivWithin (β - (k : ℝ)) a b u)
          (Icc a b) := fun x hx ↦ by
        rw [caputoDerivWithin_eq_non_nat_reduce hβ_pos hβ_nonnat hab (by rwa [hceil_β_sub]) hx,
          hceil_β_sub]
      have hαβ_eq : α - β = (α - (k : ℝ)) - (β - (k : ℝ)) := by ring
      refine ⟨hβ_cap, hβ_cap.continuousOn_caputoDerivWithin hab,
        fun _ ↦ by rw [hf1_eq ⟨le_rfl, hab.le⟩, hu1_a],
        by rw [hαβ_eq]; exact hu1_cap.congr hab hf1_eq.symm, fun x hx ↦ ?_⟩
      rw [caputoDerivWithin_congr hab hx hf1_eq, hαβ_eq, hu1_eq x hx, hred_α x hx]

/-- Direct partial semigroup property of Caputo fractional differential operators for general
orders $\alpha > 0$:
(i) for every $0 < \beta < \alpha$, $f$ is continuously Caputo $\beta$-differentiable with
continuous derivative and $({}^C D_a^\beta f)(a) = 0$ whenever $\beta \notin \mathbb{N}$;
(ii) for every $0 < \beta$, $0 < \gamma \le 1$ with $\beta + \gamma \le \alpha$ and
$\lceil \beta + \gamma \rceil = \lfloor \beta \rfloor + 1$, ${}^C D_a^\beta f$ is continuously
Caputo $\gamma$-differentiable and
${}^C D_a^\gamma({}^C D_a^\beta f) = {}^C D_a^{\beta + \gamma} f$ on $[a, b]$. -/
theorem thm_Cap3_part1 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {α a b : ℝ} {f : ℝ → E} (hα : 0 < α) (hab : a < b) (hf : IsContCaputoDiffOn α a b f) :
    (∀ β : ℝ, 0 < β → β < α →
      IsContCaputoDiffOn β a b f ∧
        ContinuousOn (caputoDerivWithin β a b f) (Icc a b) ∧
        ((∀ n : ℕ, β ≠ (n : ℝ)) → caputoDerivWithin β a b f a = 0)) ∧
    (∀ β γ : ℝ, 0 < β → 0 < γ → γ ≤ 1 → β + γ ≤ α →
      Nat.ceil (β + γ) = Nat.floor β + 1 →
      IsContCaputoDiffOn γ a b (caputoDerivWithin β a b f) ∧
        ∀ x ∈ Icc a b,
          caputoDerivWithin γ a b (caputoDerivWithin β a b f) x =
            caputoDerivWithin (β + γ) a b f x) := by
  have hpart1 : ∀ β : ℝ, 0 < β → β < α →
      IsContCaputoDiffOn β a b f ∧
        ContinuousOn (caputoDerivWithin β a b f) (Icc a b) ∧
        ((∀ n : ℕ, β ≠ (n : ℝ)) → caputoDerivWithin β a b f a = 0) := fun β hβ0 hβα ↦ by
    rcases le_or_gt ((Nat.ceil α : ℝ) - 1) β with hge | hlt
    · obtain ⟨h1, h2, h3, _⟩ := thm_Cap2 hα hge hβα hab hf; exact ⟨h1, h2, h3⟩
    · have hfl_lt : Nat.floor β < Nat.ceil α - 1 := by
        by_contra hle
        have : ((Nat.ceil α - 1 : ℕ) : ℝ) ≤ (Nat.floor β : ℝ) := Nat.cast_le.mpr (by omega)
        rw [Nat.cast_sub (Nat.ceil_pos.mpr hα), Nat.cast_one] at this
        linarith [Nat.floor_le hβ0.le]
      set n : ℕ := Nat.floor β + 1
      have hceil_sub : (Nat.ceil (n : ℝ) : ℝ) - 1 ≤ β := by
        rw [Nat.ceil_natCast]; dsimp only [n]; push_cast; linarith [Nat.floor_le hβ0.le]
      obtain ⟨h1, h2, h3, _⟩ := thm_Cap2 (by exact_mod_cast Nat.succ_pos (Nat.floor β))
        hceil_sub (by dsimp only [n]; push_cast; exact Nat.lt_floor_add_one β) hab
        (isContCaputoDiffOn_natCast_iff.mpr (hf.contDiffOn.of_le (Nat.cast_le.mpr (by omega))))
      exact ⟨h1, h2, h3⟩
  refine ⟨hpart1, fun β γ hβ0 hγ0 _hγ1 hβγα hceil ↦ ?_⟩
  have hβγ_cap : IsContCaputoDiffOn (β + γ) a b f := by
    rcases eq_or_lt_of_le hβγα with heq | hlt
    · rwa [heq]
    · exact (hpart1 (β + γ) (add_pos hβ0 hγ0) hlt).1
  have hge : (Nat.ceil (β + γ) : ℝ) - 1 ≤ β := by
    rw [hceil]; push_cast; linarith [Nat.floor_le hβ0.le]
  obtain ⟨_, _, _, hγ_cap, hγ_eq⟩ := thm_Cap2 (add_pos hβ0 hγ0) hge (by linarith) hab hβγ_cap
  rw [show (β + γ) - β = γ by ring] at hγ_cap hγ_eq; exact ⟨hγ_cap, hγ_eq⟩

/-- Converse partial semigroup property of Caputo fractional differential operators: for
$\beta > 0$ and $0 < \gamma \le 1$ with
$\lceil \beta + \gamma \rceil = \lfloor \beta \rfloor + 1$,
if $h$ is continuously Caputo $\beta$-differentiable on $[a, b]$, ${}^C D_a^\beta h$ is
continuously Caputo $\gamma$-differentiable on $[a, b]$, and $({}^C D_a^\beta h)(a) = 0$ when
$\beta \notin \mathbb{N}$, then $h$ is continuously Caputo $(\beta + \gamma)$-differentiable
and ${}^C D_a^\gamma({}^C D_a^\beta h) = {}^C D_a^{\beta + \gamma} h$ on $[a, b]$. -/
theorem thm_Cap3_part2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {β γ a b : ℝ} {h : ℝ → E} (hβ : 0 < β) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hceil : Nat.ceil (β + γ) = Nat.floor β + 1) (hab : a < b)
    (hh : IsContCaputoDiffOn β a b h)
    (hh1 : IsContCaputoDiffOn γ a b (caputoDerivWithin β a b h))
    (hleft : (∀ n : ℕ, β ≠ (n : ℝ)) → caputoDerivWithin β a b h a = 0) :
    IsContCaputoDiffOn (β + γ) a b h ∧
      ∀ x ∈ Icc a b,
        caputoDerivWithin γ a b (caputoDerivWithin β a b h) x =
          caputoDerivWithin (β + γ) a b h x := by
  have hunique := uniqueDiffOn_Icc hab; set k : ℕ := Nat.floor β
  have hk_le_β : (k : ℝ) ≤ β := Nat.floor_le hβ.le
  have hβγ_le_k1 : β + γ ≤ (k : ℝ) + 1 := by
    have h1 := Nat.le_ceil (β + γ); rw [hceil] at h1; push_cast at h1; exact h1
  let u : ℝ → E := iteratedDerivWithin k h (Icc a b)
  by_cases hβ_nat : ∃ n : ℕ, β = (n : ℝ)
  · obtain ⟨n, rfl⟩ := hβ_nat
    have hn_eq_k : n = k := by simp [k]
    have hh_cd : ContDiffOn ℝ k h (Icc a b) := hn_eq_k ▸ isContCaputoDiffOn_natCast_iff.mp hh
    have hh1_eq : EqOn (caputoDerivWithin (n : ℝ) a b h) u (Icc a b) := fun x hx ↦ by
      rw [hn_eq_k]; exact caputoDerivWithin_natCast hab hx h hh_cd
    have hu_cap : IsContCaputoDiffOn γ a b u := hh1.congr hab hh1_eq
    rcases eq_or_lt_of_le hγ1 with rfl | hγ_lt
    · have hu_cd1 : ContDiffOn ℝ 1 u (Icc a b) :=
        isContCaputoDiffOn_natCast_iff.mp (by simpa using hu_cap)
      have hh_cd1 : ContDiffOn ℝ (k + 1 : ℕ) h (Icc a b) :=
        (contDiffOn_nat_succ_iff_contDiffOn_one_iteratedDerivWithin hunique).mpr ⟨hh_cd, hu_cd1⟩
      have hord : (n : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) := by rw [hn_eq_k]; push_cast; rfl
      refine ⟨by rw [hord, isContCaputoDiffOn_natCast_iff]; exact hh_cd1, fun x hx ↦ ?_⟩
      have hu1 := caputoDerivWithin_natCast (n := 1) hab hx u (by simpa using hu_cd1)
      rw [Nat.cast_one, iteratedDerivWithin_one] at hu1
      rw [caputoDerivWithin_congr hab hx hh1_eq, hu1, ← iteratedDerivWithin_succ, hord,
        caputoDerivWithin_natCast hab hx h hh_cd1]
    · have hkγ_pos : 0 < (n : ℝ) + γ := add_pos hβ hγ0
      have hkγ_nonnat : ∀ j : ℕ, (n : ℝ) + γ ≠ (j : ℝ) :=
        natCast_ne_of_between (n := n) (by linarith) (by linarith)
      have hceil_sub : Nat.ceil ((n : ℝ) + γ) - 1 = k := by rw [hceil]; omega
      have hsub_eq : (n : ℝ) + γ - (k : ℝ) = γ := by rw [hn_eq_k]; ring
      refine ⟨(isContCaputoDiffOn_non_nat_iff hkγ_pos hkγ_nonnat hab).mpr
        (by rw [hceil_sub, hsub_eq]; exact ⟨hh_cd, hu_cap⟩), fun x hx ↦ ?_⟩
      have hr := caputoDerivWithin_eq_non_nat_reduce hkγ_pos hkγ_nonnat hab
        (by rwa [hceil_sub]) hx
      rw [hceil_sub, hsub_eq] at hr; rw [caputoDerivWithin_congr hab hx hh1_eq, hr]
  · push Not at hβ_nat
    have hk_lt_β : (k : ℝ) < β := lt_of_le_of_ne hk_le_β (fun h ↦ hβ_nat k h.symm)
    have hceil_β_sub : Nat.ceil β - 1 = k := by
      rw [(Nat.ceil_eq_iff (Nat.succ_ne_zero k)).mpr
        ⟨by push_cast; exact hk_lt_β, by push_cast; exact (Nat.lt_floor_add_one β).le⟩]; omega
    obtain ⟨hh_cd, hu_cap⟩ : ContDiffOn ℝ k h (Icc a b) ∧
        IsContCaputoDiffOn (β - (k : ℝ)) a b u := by
      have h' := (isContCaputoDiffOn_non_nat_iff hβ hβ_nat hab).mp hh; rwa [hceil_β_sub] at h'
    have hβ'_pos : 0 < β - (k : ℝ) := sub_pos.mpr hk_lt_β
    have hβ'_lt : β - (k : ℝ) < 1 := by linarith [Nat.lt_floor_add_one β]
    have hγ_lt : γ < 1 := by linarith
    let v : ℝ → E := fun t ↦ u t - u a
    have hh1_eq : EqOn (caputoDerivWithin β a b h) (rlDerivWithin (β - (k : ℝ)) a b v)
        (Icc a b) := fun x hx ↦ by
      rw [caputoDerivWithin_eq_non_nat_reduce hβ hβ_nat hab (by rwa [hceil_β_sub]) hx,
        hceil_β_sub, caputoDerivWithin_of_pos_lt_one hβ'_pos hβ'_lt]
    have hh1_a : caputoDerivWithin β a b h a = 0 := hleft hβ_nat
    have hh1_sub_eq : EqOn (fun t ↦ caputoDerivWithin β a b h t - caputoDerivWithin β a b h a)
        (rlDerivWithin (β - (k : ℝ)) a b v) (Icc a b) := fun t ht ↦ by
      simp only [hh1_a, sub_zero]; exact hh1_eq ht
    obtain ⟨hβ'γ_rl, hβ'γ_eq⟩ := thm_RL1_part2 hβ'_pos hβ'_lt hγ0 hab
      ((isContCaputoDiffOn_of_pos_lt_one_iff hβ'_pos hβ'_lt).mp hu_cap)
      (((isContCaputoDiffOn_of_pos_lt_one_iff hγ0 hγ_lt).mp hh1).congr hh1_sub_eq)
    by_cases hβγ_nat : ∃ n : ℕ, β + γ = (n : ℝ)
    · obtain ⟨n, hn⟩ := hβγ_nat
      have hn_eq : n = k + 1 := by
        have h1 : k < n := Nat.cast_lt.mp (by linarith : (k : ℝ) < (n : ℝ))
        have h2 : n ≤ k + 1 :=
          Nat.cast_le.mp (by push_cast; linarith : (n : ℝ) ≤ ((k + 1 : ℕ) : ℝ))
        omega
      subst hn_eq
      have hβ'γ_eq_one : (β - (k : ℝ)) + γ = 1 := by push_cast at hn; linarith
      rw [hβ'γ_eq_one, isContRLDiffOn_one_iff] at hβ'γ_rl
      have hh_cd1 : ContDiffOn ℝ (k + 1 : ℕ) h (Icc a b) :=
        (contDiffOn_nat_succ_iff_contDiffOn_one_iteratedDerivWithin hunique).mpr ⟨hh_cd,
          (hβ'γ_rl.add contDiffOn_const).congr fun t _ ↦ by dsimp only [u]; abel⟩
      refine ⟨by rw [hn, isContCaputoDiffOn_natCast_iff]; exact hh_cd1, fun x hx ↦ ?_⟩
      rw [caputoDerivWithin_of_pos_lt_one hγ0 hγ_lt, rlDerivWithin_congr hx hh1_sub_eq,
        hβ'γ_eq x hx, hβ'γ_eq_one, rlDerivWithin_one, derivWithin_sub_const,
        ← iteratedDerivWithin_succ, hn, caputoDerivWithin_natCast hab hx h hh_cd1]
    · push Not at hβγ_nat
      have hβγ_pos : 0 < β + γ := add_pos hβ hγ0
      have hβ'γ_pos : 0 < (β - (k : ℝ)) + γ := add_pos hβ'_pos hγ0
      have hβ'γ_lt : (β - (k : ℝ)) + γ < 1 := by
        have := lt_of_le_of_ne hβγ_le_k1 (fun he ↦ hβγ_nat (k + 1) (by push_cast; exact he))
        linarith
      have hceil_sub : Nat.ceil (β + γ) - 1 = k := by rw [hceil]; omega
      have hu_β'γ_cap : IsContCaputoDiffOn ((β - (k : ℝ)) + γ) a b u :=
        (isContCaputoDiffOn_of_pos_lt_one_iff hβ'γ_pos hβ'γ_lt).mpr hβ'γ_rl
      refine ⟨(by rw [isContCaputoDiffOn_non_nat_iff hβγ_pos hβγ_nat hab, hceil_sub]
                  exact ⟨hh_cd, by rwa [show β + γ - (k : ℝ) = (β - (k : ℝ)) + γ by ring]⟩),
        fun x hx ↦ ?_⟩
      have hr := caputoDerivWithin_eq_non_nat_reduce hβγ_pos hβγ_nat hab (by rwa [hceil_sub]) hx
      rw [hceil_sub, show β + γ - (k : ℝ) = (β - (k : ℝ)) + γ by ring] at hr
      rw [caputoDerivWithin_of_pos_lt_one hγ0 hγ_lt, rlDerivWithin_congr hx hh1_sub_eq,
        hβ'γ_eq x hx, ← caputoDerivWithin_of_pos_lt_one hβ'γ_pos hβ'γ_lt, ← hr]

/-- Partial semigroup property with classical integer-order derivatives: if
$f \in C^{\lceil \alpha \rceil - 1}([a, b])$ is continuously Caputo $\alpha$-differentiable on
$[a, b]$ and $0 \le l \le \lceil \alpha \rceil - 1$, then $f$ is continuously Caputo
$l$-differentiable with $D^l f \in C([a, b])$, $D^l f$ is continuously Caputo
$(\alpha - l)$-differentiable, and ${}^C D_a^{\alpha - l}(D^l f) = {}^C D_a^\alpha f$ on
$[a, b]$. -/
theorem thm_Cap4 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {α a b : ℝ} {f : ℝ → E} (hα : 0 < α) (hab : a < b) (hf : IsContCaputoDiffOn α a b f)
    (l : ℕ) (hl : l ≤ Nat.ceil α - 1) :
    IsContCaputoDiffOn (l : ℝ) a b f ∧
      ContinuousOn (iteratedDerivWithin l f (Icc a b)) (Icc a b) ∧
      IsContCaputoDiffOn (α - (l : ℝ)) a b (iteratedDerivWithin l f (Icc a b)) ∧
      ∀ x ∈ Icc a b,
        caputoDerivWithin (α - (l : ℝ)) a b (iteratedDerivWithin l f (Icc a b)) x =
          caputoDerivWithin α a b f x := by
  have hunique := uniqueDiffOn_Icc hab; set m : ℕ := Nat.ceil α
  have hm_pos : 1 ≤ m := Nat.ceil_pos.mpr hα
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  have hk_sub : m - 1 = k := by omega
  have hf_cd_k : ContDiffOn ℝ k f (Icc a b) := hk_sub ▸ hf.contDiffOn
  have hf_cd_l : ContDiffOn ℝ l f (Icc a b) := hf_cd_k.of_le (Nat.cast_le.mpr (by omega))
  let f₁ : ℝ → E := iteratedDerivWithin l f (Icc a b)
  refine ⟨isContCaputoDiffOn_natCast_iff.mpr hf_cd_l,
    hf_cd_l.continuousOn_iteratedDerivWithin le_rfl hunique, ?_⟩
  by_cases hα_nat : ∃ n : ℕ, α = (n : ℝ)
  · obtain ⟨n, rfl⟩ := hα_nat
    have hn_eq_m : n = m := by simp [m]
    have hf_cd_m : ContDiffOn ℝ m f (Icc a b) := hn_eq_m ▸ isContCaputoDiffOn_natCast_iff.mp hf
    set d : ℕ := m - l; have hld : l + d = m := by omega
    obtain ⟨hf1_cd, hf1_der⟩ :=
      contDiffOn_and_iteratedDerivWithin_add hab l d (by rwa [hld] : ContDiffOn ℝ _ f (Icc a b))
    have hαl_eq : (n : ℝ) - (l : ℝ) = (d : ℝ) := by
      rw [hn_eq_m, ← Nat.cast_sub (by omega : l ≤ m)]
    refine ⟨by rw [hαl_eq, isContCaputoDiffOn_natCast_iff]; exact hf1_cd, fun x hx ↦ ?_⟩
    rw [hαl_eq, caputoDerivWithin_natCast hab hx f₁ (by simpa using hf1_cd), hf1_der x hx,
      hld, ← hn_eq_m, caputoDerivWithin_natCast hab hx f (by rwa [hn_eq_m])]
  · push Not at hα_nat
    have hα_gt_k : (k : ℝ) < α := by
      by_contra hle; push Not at hle; have := Nat.ceil_le.mpr hle; omega
    have hl_lt_α : (l : ℝ) < α := lt_of_le_of_lt (Nat.cast_le.mpr (by omega)) hα_gt_k
    have hαl_pos : 0 < α - (l : ℝ) := sub_pos.mpr hl_lt_α
    have hαl_nonnat : ∀ n : ℕ, α - (l : ℝ) ≠ (n : ℝ) := fun n hn ↦
      hα_nat (n + l) (by push_cast; linarith)
    set d : ℕ := k - l; have hld : l + d = k := by omega
    have hceil_sub : Nat.ceil (α - (l : ℝ)) - 1 = d := by rw [nat_ceil_sub_natCast hl_lt_α]; omega
    obtain ⟨hf1_cd, hf1_der⟩ :=
      contDiffOn_and_iteratedDerivWithin_add hab l d (by rwa [hld] : ContDiffOn ℝ _ f (Icc a b))
    have hu_cap : IsContCaputoDiffOn (α - (k : ℝ)) a b (iteratedDerivWithin k f (Icc a b)) := by
      have h := (isContCaputoDiffOn_non_nat_iff hα hα_nat hab).mp hf; rw [hk_sub] at h; exact h.2
    have hd_eq : EqOn (iteratedDerivWithin d f₁ (Icc a b))
        (iteratedDerivWithin k f (Icc a b)) (Icc a b) := fun x hx ↦ by rw [hf1_der x hx, hld]
    have hord : (α - (l : ℝ)) - (d : ℝ) = α - (k : ℝ) := by
      have : (k : ℝ) = (l : ℝ) + (d : ℝ) := by exact_mod_cast hld.symm
      linarith
    refine ⟨(by rw [isContCaputoDiffOn_non_nat_iff hαl_pos hαl_nonnat hab, hceil_sub, hord]
                exact ⟨hf1_cd, hu_cap.congr hab hd_eq.symm⟩), fun x hx ↦ ?_⟩
    have hr := caputoDerivWithin_eq_non_nat_reduce hα hα_nat hab (by rwa [hk_sub]) hx
    rw [hk_sub] at hr
    rw [caputoDerivWithin_eq_non_nat_reduce hαl_pos hαl_nonnat hab (by rwa [hceil_sub]) hx,
      hceil_sub, hord, caputoDerivWithin_congr hab hx hd_eq, hr]

/-! ### 3. Sharpness Counterexamples and Formalization Notes -/

private lemma caputoDerivWithin_sub_pow_ceil {β a b : ℝ} (hβ : 0 < β)
    (hβ_nonnat : ∀ n : ℕ, β ≠ (n : ℝ)) (hab : a < b) :
    let n : ℕ := Nat.ceil β
    let C : ℝ := (n.factorial : ℝ) / Real.Gamma ((n : ℝ) - β + 1)
    0 < C ∧ 0 < (n : ℝ) - β ∧ (n : ℝ) - β < 1 ∧
      IsContCaputoDiffOn β a b (fun t : ℝ ↦ (t - a) ^ n) ∧
      EqOn (caputoDerivWithin β a b (fun t : ℝ ↦ (t - a) ^ n))
        (fun t : ℝ ↦ C * (t - a) ^ ((n : ℝ) - β)) (Icc a b) := by
  intro n C
  have hn_pos : 1 ≤ n := Nat.ceil_pos.mpr hβ
  have hβ_lt_n : β < (n : ℝ) := lt_of_le_of_ne (Nat.le_ceil β) (fun h ↦ hβ_nonnat n h)
  have hn1_lt_β : (n : ℝ) - 1 < β := by
    by_contra hle; push Not at hle
    have := Nat.ceil_le.mpr (by rw [Nat.cast_sub hn_pos, Nat.cast_one]; exact hle : β ≤ _); omega
  have hc0 : 0 < (n : ℝ) - β := sub_pos.mpr hβ_lt_n
  have hs : ContDiff ℝ ∞ (fun t : ℝ ↦ (t - a) ^ n) := (contDiff_id.sub contDiff_const).pow n
  obtain ⟨hcap, hval, _⟩ :=
    isContCaputoDiffOn_of_contDiffOn_ceil hβ.le hab (hs.contDiffOn.of_le (by simp))
  have hder_n : EqOn (iteratedDerivWithin n (fun t : ℝ ↦ (t - a) ^ n) (Icc a b))
      (fun _ ↦ (n.factorial : ℝ)) (Icc a b) := fun t ht ↦ by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hab)
        (hs.contDiffAt.of_le (by simp)) ht,
      show (fun s : ℝ ↦ (s - a) ^ n) = fun s ↦ (s + (-a)) ^ n by ext s; rw [sub_eq_add_neg],
      iteratedDeriv_comp_add_const n (fun s : ℝ ↦ s ^ n) (-a)]
    dsimp only; rw [iteratedDeriv_pow, Nat.descFactorial_self, Nat.sub_self, pow_zero, mul_one]
  refine ⟨div_pos (by positivity) (Real.Gamma_pos_of_pos (by linarith)), hc0, by linarith, hcap,
    fun x hx ↦ ?_⟩
  rw [hval x hx, rlIntegral_congr (hder_n.mono (Icc_subset_Icc_right hx.2)) hx.1,
    rlIntegral_const hc0 hx.1 (n.factorial : ℝ), smul_eq_mul]
  dsimp only [C]; ring

/-- Sharpness counterexample for higher-order downward Caputo differentiability: for
$\alpha, \beta > 0$ with $\beta \notin \mathbb{N}$ and $\lceil \beta \rceil < \alpha$, the
function $f(t) = (t - a)^{\lceil \beta \rceil}$ is continuously Caputo $\alpha$- and
$\beta$-differentiable on $[a, b]$, yet ${}^C D_a^\beta f$ is not continuously Caputo
$(\alpha - \beta)$-differentiable on $[a, b]$. -/
theorem prp_Cap5_i {α β a b : ℝ} (hα : 0 < α) (hβ : 0 < β) (hβ_nonnat : ∀ n : ℕ, β ≠ (n : ℝ))
    (hβα : (Nat.ceil β : ℝ) < α) (hab : a < b) :
    ∃ f : ℝ → ℝ, IsContCaputoDiffOn α a b f ∧ IsContCaputoDiffOn β a b f ∧
      ¬ IsContCaputoDiffOn (α - β) a b (caputoDerivWithin β a b f) := by
  set n : ℕ := Nat.ceil β
  let f : ℝ → ℝ := fun t ↦ (t - a) ^ n
  obtain ⟨hC_pos, hc0, hc1, hβ_cap, hf1_eq⟩ := caputoDerivWithin_sub_pow_ceil hβ hβ_nonnat hab
  refine ⟨f, (isContCaputoDiffOn_of_contDiffOn_ceil hα.le hab
      ((contDiffOn_id.sub contDiffOn_const).pow n : ContDiffOn ℝ (Nat.ceil α) f (Icc a b))).1,
    hβ_cap, fun hαβ_cap ↦ ?_⟩
  set c : ℝ := (n : ℝ) - β; set C : ℝ := (n.factorial : ℝ) / Real.Gamma (c + 1)
  have hδ_gt_c : c < α - β := by dsimp only [c]; linarith
  rcases lt_or_ge (α - β) 1 with hδ1 | hδ1
  · have hf1_a : caputoDerivWithin β a b f a = 0 := by
      rw [hf1_eq ⟨le_rfl, hab.le⟩]; dsimp only; rw [sub_self, Real.zero_rpow hc0.ne', mul_zero]
    have hf1_rl : IsContRLDiffOn (α - β) a b (caputoDerivWithin β a b f) := by
      simpa only [hf1_a, sub_zero] using
        (isContCaputoDiffOn_of_pos_lt_one_iff (hc0.trans hδ_gt_c) hδ1).mp hαβ_cap
    exact not_isContRLDiffOn_rpow_lt_one hc0 hδ_gt_c hδ1 hab ((hf1_rl.const_smul C⁻¹).congr
      fun t ht ↦ by rw [Pi.smul_apply, smul_eq_mul, hf1_eq ht, ← mul_assoc,
        inv_mul_cancel₀ hC_pos.ne', one_mul])
  · rcases eq_or_lt_of_le hδ1 with h_eq | h_gt
    · rw [← h_eq, show (1 : ℝ) = ((1 : ℕ) : ℝ) by norm_num,
        isContCaputoDiffOn_natCast_iff] at hαβ_cap
      exact not_contDiffOn_one_rpow_const hc0 hc1 hC_pos.ne' hab hf1_eq (by simpa using hαβ_cap)
    · have := nat_ceil_ge_two_of_one_lt h_gt
      exact not_contDiffOn_one_rpow_const hc0 hc1 hC_pos.ne' hab hf1_eq
        (hαβ_cap.contDiffOn.of_le (by exact_mod_cast (by omega : 1 ≤ Nat.ceil (α - β) - 1)))

/-- Sharpness counterexample for $L^1$ Caputo differentiability: for $\alpha, \beta > 0$ with
$\beta \notin \mathbb{N}$ and $\lceil \beta \rceil + 1 < \alpha$, the function
$f(t) = (t - a)^{\lceil \beta \rceil}$ is continuously Caputo $\alpha$- and
$\beta$-differentiable on $[a, b]$, yet ${}^C D_a^\beta f$ is not Caputo
$(\alpha - \beta)$-differentiable (even in the $L^1$ sense) on $[a, b]$. -/
theorem prp_Cap5_ii {α β a b : ℝ} (hα : 0 < α) (hβ : 0 < β) (hβ_nonnat : ∀ n : ℕ, β ≠ (n : ℝ))
    (hβα : (Nat.ceil β : ℝ) + 1 < α) (hab : a < b) :
    ∃ f : ℝ → ℝ, IsContCaputoDiffOn α a b f ∧ IsContCaputoDiffOn β a b f ∧
      ¬ IsCaputoDiffOn (α - β) a b (caputoDerivWithin β a b f) := by
  set n : ℕ := Nat.ceil β
  let f : ℝ → ℝ := fun t ↦ (t - a) ^ n
  obtain ⟨hC_pos, hc0, hc1, hβ_cap, hf1_eq⟩ := caputoDerivWithin_sub_pow_ceil hβ hβ_nonnat hab
  refine ⟨f, (isContCaputoDiffOn_of_contDiffOn_ceil hα.le hab
      ((contDiffOn_id.sub contDiffOn_const).pow n : ContDiffOn ℝ (Nat.ceil α) f (Icc a b))).1,
    hβ_cap, fun hαβ_cap ↦ ?_⟩
  have := nat_ceil_ge_two_of_one_lt (by linarith [Nat.le_ceil β] : 1 < α - β)
  exact not_contDiffOn_one_rpow_const hc0 hc1 hC_pos.ne' hab hf1_eq
    ((isCaputoDiffOn_iff.mp hαβ_cap).2.1.of_le
      (by exact_mod_cast (by omega : 1 ≤ Nat.ceil (α - β) - 1)))

/-- Positive semigroup result for the concrete parameter choice $\beta = 1/2$, $\gamma = 2/3$ on
$[0, 1]$: every $h \in C^1([0, 1])$ whose Caputo $(1/2)$-derivative is continuously Caputo
$(2/3)$-differentiable is automatically continuously Caputo $(7/6)$-differentiable and satisfies
${}^C D_0^{2/3}({}^C D_0^{1/2} h) = {}^C D_0^{7/6} h$ on $[0, 1]$. -/
theorem prp_Cap5_iii_semigroup_of_one_half_two_thirds {h : ℝ → ℝ}
    (h_cd : ContDiffOn ℝ (Nat.ceil ((1 / 2 : ℝ) + 2 / 3) - 1 : ℕ) h (Icc 0 1))
    (_hh : IsContCaputoDiffOn (1 / 2) 0 1 h)
    (hh1 : IsContCaputoDiffOn (2 / 3) 0 1 (caputoDerivWithin (1 / 2) 0 1 h)) :
    IsContCaputoDiffOn ((1 / 2 : ℝ) + 2 / 3) 0 1 h ∧
      EqOn (caputoDerivWithin (2 / 3) 0 1 (caputoDerivWithin (1 / 2) 0 1 h))
        (caputoDerivWithin ((1 / 2 : ℝ) + 2 / 3) 0 1 h) (Icc 0 1) := by
  have hceil_sum : Nat.ceil ((1 / 2 : ℝ) + 2 / 3) = 2 := by
    rw [Nat.ceil_eq_iff (by norm_num)]; norm_num
  have hcd1 : ContDiffOn ℝ 1 h (Icc 0 1) := by have h' := h_cd; rw [hceil_sum] at h'; exact h'
  have hc12 : Nat.ceil (1 / 2 : ℝ) = 1 := ceil_eq_one (by norm_num) (by norm_num)
  obtain ⟨_, hval_half, hleft_half⟩ := isContCaputoDiffOn_of_contDiffOn_ceil (α := 1 / 2)
    (by norm_num) zero_lt_one (by rwa [hc12])
  let u : ℝ → ℝ := derivWithin h (Icc 0 1)
  have hu_cont : ContinuousOn u (Icc 0 1) :=
    hcd1.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
  have h₁_eq : EqOn (caputoDerivWithin (1 / 2) 0 1 h) (rlIntegral (1 / 2) 0 u) (Icc 0 1) :=
    fun t ht ↦ by
      rw [hval_half t ht, hc12, Nat.cast_one, iteratedDerivWithin_one]; norm_num [u]
  have h₁_a : caputoDerivWithin (1 / 2) 0 1 h 0 = 0 :=
    hleft_half (natCast_ne_of_between (n := 0) (by norm_num) (by norm_num))
  have hh1_rl : IsContRLDiffOn (2 / 3) 0 1 (caputoDerivWithin (1 / 2) 0 1 h) := by
    simpa only [h₁_a, sub_zero] using
      (isContCaputoDiffOn_of_pos_lt_one_iff (by norm_num) (by norm_num)).mp hh1
  have hc23 : Nat.ceil (2 / 3 : ℝ) = 1 := ceil_eq_one (by norm_num) (by norm_num)
  have hJ_eq : EqOn (rlIntegral (1 - 2 / 3) 0 (caputoDerivWithin (1 / 2) 0 1 h))
      (rlIntegral (5 / 6) 0 u) (Icc 0 1) := fun t ht ↦ by
    rw [show (1 : ℝ) - 2 / 3 = 1 / 3 by norm_num,
      rlIntegral_congr (h₁_eq.mono (Icc_subset_Icc_right ht.2)) ht.1,
      rlIntegral_rlIntegral (by norm_num) (by norm_num) hu_cont ht,
      show (1 / 3 : ℝ) + 1 / 2 = 5 / 6 by norm_num]
  have hc16 : Nat.ceil (1 / 6 : ℝ) = 1 := ceil_eq_one (by norm_num) (by norm_num)
  have hu_rl16 : IsContRLDiffOn (1 / 6) 0 1 u := by
    have hcd : ContDiffOn ℝ 1 (rlIntegral (5 / 6) 0 u) (Icc 0 1) :=
      (by simpa [hc23] using hh1_rl.contDiffOn_rlIntegral :
        ContDiffOn ℝ 1 (rlIntegral (1 - 2 / 3) 0 (caputoDerivWithin (1 / 2) 0 1 h))
          (Icc 0 1)).congr fun t ht ↦ (hJ_eq ht).symm
    rw [isContRLDiffOn_iff, hc16]
    exact ⟨by norm_num, hu_cont,
      by simpa only [Nat.cast_one, show (1 : ℝ) - 1 / 6 = 5 / 6 by norm_num] using hcd⟩
  have hu_zero : u 0 = 0 := rem_RL_left_eq_zero (by norm_num) (by norm_num) zero_lt_one hu_rl16
  have hsum_nonnat : ∀ n : ℕ, (1 / 2 : ℝ) + 2 / 3 ≠ (n : ℝ) :=
    natCast_ne_of_between (n := 1) (by norm_num) (by norm_num)
  have hceil_sub : Nat.ceil ((1 / 2 : ℝ) + 2 / 3) - 1 = 1 := by rw [hceil_sum]
  have hord : (1 / 2 : ℝ) + 2 / 3 - ((1 : ℕ) : ℝ) = 1 / 6 := by norm_num
  refine ⟨?_, fun x hx ↦ ?_⟩
  · rw [isContCaputoDiffOn_non_nat_iff (by norm_num) hsum_nonnat zero_lt_one, hceil_sub, hord]
    have hu_cap16 : IsContCaputoDiffOn (1 / 6) 0 1 u := by
      rw [isContCaputoDiffOn_of_pos_lt_one_iff (by norm_num) (by norm_num)]
      simpa only [hu_zero, sub_zero] using hu_rl16
    exact ⟨hcd1, by simpa only [iteratedDerivWithin_one] using hu_cap16⟩
  · have hred := caputoDerivWithin_eq_non_nat_reduce (f := h) (by norm_num) hsum_nonnat
      zero_lt_one (by rwa [hceil_sub]) hx
    rw [hceil_sub, hord] at hred
    rw [hred, caputoDerivWithin_of_pos_lt_one (by norm_num) (by norm_num) 0 1 _ x,
      caputoDerivWithin_of_pos_lt_one (by norm_num) (by norm_num) 0 1 _ x,
      show (fun t ↦ caputoDerivWithin (1 / 2) 0 1 h t - caputoDerivWithin (1 / 2) 0 1 h 0) =
        caputoDerivWithin (1 / 2) 0 1 h from funext fun t ↦ by rw [h₁_a, sub_zero],
      show (fun t ↦ iteratedDerivWithin 1 h (Icc 0 1) t - iteratedDerivWithin 1 h (Icc 0 1) 0) =
        u from funext fun t ↦ by simp [iteratedDerivWithin_one, u, hu_zero],
      rlDerivWithin_def, rlDerivWithin_def, hc23, hc16, Nat.cast_one,
      show (1 : ℝ) - 1 / 6 = 5 / 6 by norm_num]
    exact iteratedDerivWithin_congr hJ_eq hx

/-- Disproof of the literal `prp.Cap5`(iii) claim (`main.tex:604-605`) when $h$ satisfies the
`def.Cap` domain regularity $h \in C^{\lceil \beta + \gamma \rceil - 1}([a, b])$: there exist
$\beta, \gamma > 0$ with $\beta, \gamma \notin \mathbb{N}$ and $a < b$ (namely $\beta = 1/2$,
$\gamma = 2/3$, $[a, b] = [0, 1]$) for which no counterexample $h$ exists. -/
theorem prp_Cap5_iii_counterexample :
    ¬ ∀ β γ a b : ℝ, 0 < β → 0 < γ → (∀ n : ℕ, β ≠ (n : ℝ)) →
      (∀ n : ℕ, γ ≠ (n : ℝ)) → a < b →
        ∃ h : ℝ → ℝ,
          ContDiffOn ℝ (Nat.ceil (β + γ) - 1 : ℕ) h (Icc a b) ∧
          IsContCaputoDiffOn β a b h ∧
          IsContCaputoDiffOn γ a b (caputoDerivWithin β a b h) ∧
          ¬ EqOn (caputoDerivWithin γ a b (caputoDerivWithin β a b h))
              (caputoDerivWithin (β + γ) a b h) (Icc a b) := fun hall ↦ by
  obtain ⟨_, hcd, hh, hh1, hne⟩ := hall (1 / 2) (2 / 3) 0 1 (by norm_num) (by norm_num)
    (natCast_ne_of_between (n := 0) (by norm_num) (by norm_num))
    (natCast_ne_of_between (n := 0) (by norm_num) (by norm_num)) zero_lt_one
  exact hne (prp_Cap5_iii_semigroup_of_one_half_two_thirds hcd hh hh1).2

/-- The power function $t \mapsto (t - 0)^{1/2}$ cited in the proof of `prp.Cap5`(iii) fails
the `def.Cap` domain regularity $C^{\lceil 1/2 + 2/3 \rceil - 1}([0, 1]) = C^1([0, 1])$. -/
theorem prp_Cap5_iii_rpow_not_contDiffOn :
    ¬ ContDiffOn ℝ (Nat.ceil ((1 / 2 : ℝ) + 2 / 3) - 1 : ℕ)
        (fun t : ℝ ↦ (t - 0) ^ (1 / 2 : ℝ)) (Icc 0 1) := by
  rw [show Nat.ceil ((1 / 2 : ℝ) + 2 / 3) = 2 by rw [Nat.ceil_eq_iff (by norm_num)]; norm_num,
    show 2 - 1 = 1 by rfl, Nat.cast_one]
  exact not_contDiffOn_one_rpow_const (c := 1 / 2) (C := 1) (by norm_num) (by norm_num)
    one_ne_zero zero_lt_one fun _ _ ↦ by simp

/-- Partial repair of Proposition 11(iii) (`prp.Cap5`(iii)): for any $\beta, \gamma > 0$ with
$\beta, \gamma \notin \mathbb{N}$ and $\beta + \gamma \le \lceil \beta \rceil$ (which is sharp
for Cong's witness $h(t) = (t - a)^\beta$ and for $0 < \gamma < 1$; when $\gamma > 1$ and
$\{\beta\} + \{\gamma\} \le 1$, e.g. $\beta = 1/2, \gamma = 5/4$, higher-power witnesses
$(t - a)^{\beta + \lceil \gamma \rceil - 1}$ still violate the semigroup law), the function
$h(t) = (t - a)^\beta$ lies in $C^{\lceil \beta + \gamma \rceil - 1}([a, b])$, is continuously
Caputo $\beta$-differentiable with continuously Caputo $\gamma$-differentiable derivative
${}^C D_a^\beta h$, is ($L^1$-)Caputo $(\beta + \gamma)$-differentiable, and satisfies
${}^C D_a^\gamma({}^C D_a^\beta h)(t) \ne {}^C D_a^{\beta + \gamma} h(t)$ for all
$t \in (a, b)$. -/
theorem prp_Cap5_iii_sharp {β γ a b : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    (hβ_nonnat : ∀ n : ℕ, β ≠ (n : ℝ)) (_hγ_nonnat : ∀ n : ℕ, γ ≠ (n : ℝ))
    (hbound : β + γ ≤ (Nat.ceil β : ℝ)) (hab : a < b) :
    ∃ h : ℝ → ℝ,
      ContDiffOn ℝ (Nat.ceil (β + γ) - 1 : ℕ) h (Icc a b) ∧
      IsContCaputoDiffOn β a b h ∧
      IsContCaputoDiffOn γ a b (caputoDerivWithin β a b h) ∧
      IsCaputoDiffOn (β + γ) a b h ∧
      ∀ t ∈ Ioo a b,
        caputoDerivWithin γ a b (caputoDerivWithin β a b h) t ≠
          caputoDerivWithin (β + γ) a b h t := by
  have hunique := uniqueDiffOn_Icc hab; set m : ℕ := Nat.ceil β
  have hm_pos : 1 ≤ m := Nat.ceil_pos.mpr hβ
  have hβ_lt_m : β < (m : ℝ) := lt_of_le_of_ne (Nat.le_ceil β) (fun h ↦ hβ_nonnat m h)
  have hm1_lt_β : ((m - 1 : ℕ) : ℝ) < β := by
    by_contra hle; push Not at hle; have := Nat.ceil_le.mpr hle; omega
  have hceil_sum : Nat.ceil (β + γ) = m := (Nat.ceil_eq_iff (by omega : m ≠ 0)).mpr
    ⟨by rw [Nat.cast_sub hm_pos, Nat.cast_one] at hm1_lt_β ⊢; linarith, hbound⟩
  have hγ_lt_one : γ < 1 := by rw [Nat.cast_sub hm_pos, Nat.cast_one] at hm1_lt_β; linarith
  let h : ℝ → ℝ := fun t ↦ (t - a) ^ β
  obtain ⟨hh_cd, _⟩ := contDiffOn_and_iteratedDerivWithin_sub_rpow (m - 1) hab hm1_lt_β
  have htaylor_zero : taylorPolyWithin m h a b = 0 := by
    ext t; rw [Pi.zero_apply, taylorPolyWithin_def]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj_lt : (j : ℝ) < β :=
      lt_of_le_of_lt (Nat.cast_le.mpr (by have := Finset.mem_range.mp hj; omega)) hm1_lt_β
    rw [(contDiffOn_and_iteratedDerivWithin_sub_rpow j hab hj_lt).2 a ⟨le_rfl, hab.le⟩,
      sub_self, Real.zero_rpow (sub_pos.mpr hj_lt).ne', mul_zero, smul_zero]
  have hsub_eq : (fun t ↦ h t - taylorPolyWithin m h a b t) = h := by ext t; simp [htaylor_zero]
  have hmβ_pos : 0 < (m : ℝ) - β := sub_pos.mpr hβ_lt_m
  have hJ_eq : EqOn (rlIntegral ((m : ℝ) - β) a h)
      (fun t : ℝ ↦ (Real.Gamma (β + 1) / (m.factorial : ℝ)) * (t - a) ^ m) (Icc a b) :=
    fun t ht ↦ by
      rcases eq_or_lt_of_le ht.1 with rfl | hat
      · dsimp only; rw [rlIntegral_same hmβ_pos, sub_self, zero_pow (by omega), mul_zero]
      · rw [rlIntegral_sub_rpow hmβ_pos (by linarith) hat,
          show (m : ℝ) - β + β + 1 = m + 1 by ring, show (m : ℝ) - β + β = m by ring,
          Real.Gamma_nat_eq_factorial, Real.rpow_natCast]
  have hs_poly : ContDiff ℝ ∞ (fun t : ℝ ↦
      (Real.Gamma (β + 1) / (m.factorial : ℝ)) * (t - a) ^ m) :=
    contDiff_const.mul ((contDiff_id.sub contDiff_const).pow m)
  have hβ_cap : IsContCaputoDiffOn β a b h := by
    rw [isContCaputoDiffOn_iff, hsub_eq, isContRLDiffOn_iff]
    exact ⟨hβ.le, hh_cd, hβ.le, hh_cd.continuousOn,
      (hs_poly.contDiffOn.of_le (by simp)).congr hJ_eq⟩
  have hf1_eq : EqOn (caputoDerivWithin β a b h) (fun _ ↦ Real.Gamma (β + 1)) (Icc a b) :=
    fun x hx ↦ by
      rw [caputoDerivWithin_def, rlDerivWithin_def, hsub_eq, iteratedDerivWithin_congr hJ_eq hx,
        iteratedDerivWithin_eq_iteratedDeriv hunique (hs_poly.contDiffAt.of_le (by simp)) hx,
        iteratedDeriv_const_mul_field,
        show (fun t : ℝ ↦ (t - a) ^ m) = fun t ↦ (t + (-a)) ^ m by ext t; rw [sub_eq_add_neg],
        iteratedDeriv_comp_add_const m (fun s : ℝ ↦ s ^ m) (-a)]
      dsimp only; rw [iteratedDeriv_pow, Nat.descFactorial_self, Nat.sub_self, pow_zero, mul_one]
      field_simp [(Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m) : (m.factorial : ℝ) ≠ 0)]
  set G : ℝ → ℝ := rlIntegral ((m : ℝ) - (β + γ)) a h
  set C_G : ℝ := Real.Gamma (β + 1) / Real.Gamma ((m : ℝ) - γ + 1)
  have hG_oo : ∀ t ∈ Ioo a b, G t = C_G * (t - a) ^ ((m : ℝ) - γ) := fun t ht ↦ by
    rcases eq_or_lt_of_le hbound with h_eq | h_lt
    · have hC1 : C_G = 1 := by
        dsimp only [C_G]; rw [show (m : ℝ) - γ + 1 = β + 1 by linarith,
          div_self (Real.Gamma_pos_of_pos (by linarith)).ne']
      dsimp only [G]; rw [sub_eq_zero.mpr h_eq.symm, rlIntegral_zero_order, hC1, one_mul,
        show (m : ℝ) - γ = β by linarith]
    · dsimp only [G, C_G]
      rw [rlIntegral_sub_rpow (sub_pos.mpr h_lt) (by linarith) ht.1,
        show (m : ℝ) - (β + γ) + β + 1 = (m : ℝ) - γ + 1 by ring,
        show (m : ℝ) - (β + γ) + β = (m : ℝ) - γ by ring]
  have hG_ev : ∀ t ∈ Ioo a b, G =ᶠ[𝓝 t] fun s : ℝ ↦ C_G * (s - a) ^ ((m : ℝ) - γ) :=
    fun t ht ↦ Eventually.mono (Ioo_mem_nhds ht.1 ht.2) fun _ hs ↦ hG_oo _ hs
  have hG_cd : ContDiffOn ℝ ∞ G (Ioo a b) := fun t ht ↦
    ((contDiffAt_const.mul (contDiffAt_sub_rpow ht.1)).congr_of_eventuallyEq
      (hG_ev t ht)).contDiffWithinAt
  have hG_der_m : ∀ t ∈ Ioo a b,
      iteratedDeriv m G t = (Real.Gamma (β + 1) / Real.Gamma (1 - γ)) * (t - a) ^ (-γ) :=
    fun t ht ↦ by
      rw [(hG_ev t ht).iteratedDeriv_eq m, iteratedDeriv_const_mul_field,
        iteratedDeriv_sub_rpow m _ ht.1, show (m : ℝ) - γ - (m : ℝ) = -γ by ring]
      have hprod_eq : (∏ j ∈ Finset.range m, ((m : ℝ) - γ - (j : ℝ))) =
          ∏ j ∈ Finset.range m, ((1 - γ) + (j : ℝ)) := by
        rw [← Finset.prod_range_reflect (fun j ↦ (1 - γ) + (j : ℝ)) m]
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        rw [Nat.cast_sub (Nat.le_sub_one_of_lt (Finset.mem_range.mp hj)),
          Nat.cast_sub (Nat.one_le_of_lt (Finset.mem_range.mp hj)), Nat.cast_one]; ring
      have hGam : Real.Gamma ((m : ℝ) - γ + 1) =
          (∏ j ∈ Finset.range m, ((1 - γ) + (j : ℝ))) * Real.Gamma (1 - γ) := by
        rw [show (m : ℝ) - γ + 1 = (1 - γ) + (m : ℝ) by ring]
        exact gamma_add_nat_eq_prod_mul_gamma m fun j _ ↦ by
          linarith [Nat.cast_nonneg (α := ℝ) j]
      have hGam_ne : Real.Gamma ((m : ℝ) - γ + 1) ≠ 0 :=
        (Real.Gamma_pos_of_pos (by linarith [show (1 : ℝ) ≤ m from by exact_mod_cast hm_pos])).ne'
      dsimp only [C_G]; rw [hprod_eq, hGam]
      field_simp [hGam_ne, (Real.Gamma_pos_of_pos (by linarith : 0 < 1 - γ)).ne']
  have hG_int : IntegrableOn (iteratedDeriv m G) (Ioo a b) := by
    have hI := (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < -γ)
      (a := 0) (b := b - a)).comp_sub_right a
    rw [zero_add, sub_add_cancel] at hI
    exact (((intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).mp hI).const_mul _).congr
      (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ (hG_der_m t ht).symm)
  have hβγ_cap : IsCaputoDiffOn (β + γ) a b h := by
    have hfun : (fun t ↦ h t - taylorPolyWithin (Nat.ceil (β + γ)) h a b t) = h := by
      rw [hceil_sum]; exact hsub_eq
    rw [isCaputoDiffOn_iff, hfun, isRLDiffOn_iff,
      show rlIntegral ((Nat.ceil (β + γ) : ℝ) - (β + γ)) a h = G by rw [hceil_sum]]
    refine ⟨add_nonneg hβ.le hγ.le, by rwa [hceil_sum], add_nonneg hβ.le hγ.le,
      hh_cd.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self, Or.inr ⟨fun j hj ↦ ?_,
        by rwa [hceil_sum]⟩⟩
    rw [hceil_sum] at hj
    exact ((hG_cd.of_le (by simp)).differentiableOn_iteratedDerivWithin (Nat.cast_lt.mpr hj)
      isOpen_Ioo.uniqueDiffOn).congr fun t ht ↦ (iteratedDerivWithin_of_isOpen isOpen_Ioo ht).symm
  refine ⟨h, by rwa [hceil_sum], hβ_cap,
    (isContCaputoDiffOn_const hγ.le (Real.Gamma (β + 1))).congr hab hf1_eq.symm, hβγ_cap,
    fun t ht ↦ ?_⟩
  rw [caputoDerivWithin_congr hab (Ioo_subset_Icc_self ht) hf1_eq, caputoDerivWithin_const hγ,
    caputoDerivWithin_def, rlDerivWithin_def, hceil_sum, hsub_eq,
    iteratedDerivWithin_eq_iteratedDeriv hunique
      ((hG_cd.contDiffAt (Ioo_mem_nhds ht.1 ht.2)).of_le (by simp)) (Ioo_subset_Icc_self ht),
    hG_der_m t ht]
  exact (mul_pos (div_pos (Real.Gamma_pos_of_pos (by linarith))
    (Real.Gamma_pos_of_pos (by linarith))) (Real.rpow_pos_of_pos (sub_pos.mpr ht.1) (-γ))).ne

/-- Left-endpoint non-vanishing for Caputo fractional differentiability (`rem.Cap`(i)): unlike the
Riemann–Liouville case, continuous Caputo $\alpha$-differentiability for $0 < \alpha < 1$ does
not force $f(a) = 0$. -/
theorem rem_Cap_left_ne_zero {α a b : ℝ} (hα0 : 0 < α) (_hα1 : α < 1) :
    ∃ f : ℝ → ℝ, IsContCaputoDiffOn α a b f ∧ f a ≠ 0 :=
  ⟨fun _ ↦ 1, isContCaputoDiffOn_const hα0.le (1 : ℝ), one_ne_zero⟩

/-- Counterexample for literal Definition 2 (`def.Cap`, `main.tex:169-170`): the constant function
$1$ lies in $C^2([0, 1])$ and is continuously Caputo $(3/2)$-differentiable on $[0, 1]$, yet
fails the literal Definition 2 preamble condition ${}^{RL}D_0^{3/2} 1 \in L_1[0, 1]$. -/
theorem defCap_rlDiff_counterexample :
    ContDiffOn ℝ 2 (fun _ : ℝ ↦ (1 : ℝ)) (Icc 0 1) ∧
      IsContCaputoDiffOn (3 / 2) 0 1 (fun _ : ℝ ↦ (1 : ℝ)) ∧
      ¬ IsRLDiffOn (3 / 2) 0 1 (fun _ : ℝ ↦ (1 : ℝ)) := by
  refine ⟨contDiffOn_const, isContCaputoDiffOn_const (by norm_num) (1 : ℝ), fun hrl ↦ ?_⟩
  have hceil : Nat.ceil (3 / 2 : ℝ) = 2 := by
    rw [Nat.ceil_eq_iff (by norm_num)]; norm_num
  have hG : ∀ t : ℝ, 0 < t →
      rlIntegral ((Nat.ceil (3 / 2 : ℝ) : ℝ) - 3 / 2) 0 (fun _ : ℝ ↦ (1 : ℝ)) t =
        (Real.Gamma (3 / 2))⁻¹ * (t - 0) ^ (1 / 2 : ℝ) := fun t ht ↦ by
    rw [hceil, Nat.cast_two, show (2 : ℝ) - 3 / 2 = 1 / 2 by norm_num,
      rlIntegral_const (by norm_num) ht.le (1 : ℝ), smul_eq_mul, mul_one,
      show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num, sub_zero, div_eq_inv_mul]
  rw [isRLDiffOn_iff] at hrl
  rcases hrl.2.2 with h0 | ⟨_, hint⟩
  · norm_num at h0
  · have hC : (Real.Gamma (3 / 2))⁻¹ * ((1 / 2 : ℝ) * (1 / 2 - 1)) ≠ 0 :=
      mul_ne_zero (inv_ne_zero (Real.Gamma_pos_of_pos (by norm_num)).ne') (by norm_num)
    have hint_der : IntegrableOn (fun t : ℝ ↦
        ((Real.Gamma (3 / 2))⁻¹ * ((1 / 2 : ℝ) * (1 / 2 - 1))) * t ^ (-(3 / 2 : ℝ)))
        (Ioo 0 1) := by
      refine hint.congr_fun (fun t ht ↦ ?_) measurableSet_Ioo
      have hev : rlIntegral ((Nat.ceil (3 / 2 : ℝ) : ℝ) - 3 / 2) 0 (fun _ : ℝ ↦ (1 : ℝ)) =ᶠ[𝓝 t]
          fun s : ℝ ↦ (Real.Gamma (3 / 2))⁻¹ * (s - 0) ^ (1 / 2 : ℝ) :=
        Eventually.mono (Ioi_mem_nhds ht.1) fun s hs ↦ hG s hs
      rw [hceil] at hev ⊢
      rw [hev.iteratedDeriv_eq 2, iteratedDeriv_const_mul_field,
        iteratedDeriv_sub_rpow 2 (1 / 2) ht.1]
      simp only [Finset.prod_range_succ, Finset.range_zero, Finset.prod_empty, Nat.cast_zero,
        Nat.cast_one, one_mul, sub_zero, Nat.cast_two,
        show (1 / 2 : ℝ) - 2 = -(3 / 2 : ℝ) by norm_num]
      ring
    have hrpow : IntegrableOn (fun t : ℝ ↦ t ^ (-(3 / 2 : ℝ))) (Ioo 0 1) :=
      (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hC) _).mp hint_der
    have hinv : IntegrableOn (fun t : ℝ ↦ t⁻¹) (Ioo 0 1) := by
      have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ t⁻¹) (volume.restrict (Ioo 0 1)) :=
        (continuousOn_id.inv₀ fun t (ht : t ∈ Ioo 0 1) ↦ ht.1.ne').aestronglyMeasurable
          measurableSet_Ioo
      refine hrpow.mono' hmeas ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      rw [Real.norm_of_nonneg (inv_nonneg.mpr ht.1.le), ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2.le (by norm_num)
    have hI := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr hinv
    rw [intervalIntegrable_inv_iff] at hI
    rcases hI with h0 | h1
    · norm_num at h0
    · exact h1 left_mem_uIcc

end Papers.arxiv_2107_08914
