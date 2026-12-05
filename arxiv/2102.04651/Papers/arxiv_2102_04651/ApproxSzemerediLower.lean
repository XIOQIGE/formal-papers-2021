module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vojtech Rödl, Marcelo Sales, "A blurred
   view of Van der Waerden type theorems", arXiv:2102.04651, https://arxiv.org/abs/2102.04651,
   DOI: https://doi.org/10.1017/s0963548321000535. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_04651.GapRigidity

import Mathlib.Tactic.Positivity

/-!
# Lower Bounds for $\varepsilon$-Approximate Progression-Free and Cube-Free Sets

This module formalizes the base-$q$ Rankin lower-bound construction for $\varepsilon$-approximate
arithmetic progressions $\mathrm{AP}_k(\varepsilon)$ and $m$-dimensional $\varepsilon$-approximate
cubes $C_\varepsilon(m, k)$ in Rödl and Sales, *A blurred view of Van der Waerden type theorems*
(`arXiv:2102.04651`, `arXiv:2102.04651v2`), under standard Lean axioms.

1. **One-dimensional $\mathrm{AP}_k(\varepsilon)$-free lower bound**: for every $k \ge 3$, there
   exists $c_1 > 0$ depending only on $k$ such that for all $0 < \varepsilon \le 1/125$ and
   sufficiently large $N \ge N_0(k, \varepsilon)$, a base-$q$ digit construction with
   $q = \lfloor 1/(25\varepsilon) \rfloor$ yields an $\mathrm{AP}_k(\varepsilon)$-free subset
   $A \subseteq [N]$ of size at least $N^{1 - c_1 (\log(1/\varepsilon))^{1/\ell - 1}}$ where
   $\ell = \lceil \log_2 k \rceil$.
2. **Higher-dimensional $C_\varepsilon(m, k)$-free lower bounds**: lifting $A \subseteq [N]$ to
   the cylinder $A \times [N]^{m-1} \subseteq [N]^m$ yields both the literal $\ell = \lceil
   \log_2(k - 1) \rceil$ bound and the sharp $\ell = \lceil \log_2 k \rceil$ lower bound on the
   extremal cube-free number $f_\varepsilon(N, m, k)$.

## Main declarations

* `Papers.«arxiv-2102.04651».exists_no_approxArithProg_rankin_lower`: one-dimensional
  $\mathrm{AP}_k(\varepsilon)$-free Rankin lower bound with $\ell = \lceil \log_2 k \rceil$.
* `Papers.«arxiv-2102.04651».exists_no_approxCube_rankin_lower`: higher-dimensional
  $C_\varepsilon(m, k)$-free lower bound with $\ell = \lceil \log_2(k - 1) \rceil$.
* `Papers.«arxiv-2102.04651».approxCubeFreeNumber_rankin_lower`: lower bound on
  $f_\varepsilon(N, m, k)$ with $\ell = \lceil \log_2 k \rceil$.

## Source correspondence

Corresponds to `FuzzyAP_k.tex` (`arXiv:2102.04651v2`), Section 3.1
(`\label{pf:szemeredi}`):
* `\label{lem:lowerszemeredi}`:
  `Papers.«arxiv-2102.04651».exists_no_approxArithProg_rankin_lower`.
* `Corollary` (lines 755–761):
  `Papers.«arxiv-2102.04651».exists_no_approxCube_rankin_lower`.
* Lower bound of `\label{th:approximateszemeredi}`:
  `Papers.«arxiv-2102.04651».approxCubeFreeNumber_rankin_lower`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2102_04651

section OneDimLowerBound

private lemma not_hasApproxArithProg_digit_set {ε : ℝ} (hε₀ : 0 < ε) (hε : ε ≤ 1 / 125)
    {k h q : ℕ} (hk : 3 ≤ k) (hq5 : 5 ≤ q) (hεq : 5 * ε * (q : ℝ) ≤ 1 / 5)
    {A_top A_mid : Finset ℕ}
    (hA_top_sub : A_top ⊆ Finset.Icc 1 (q - 1))
    (hA_top_free : ∀ a Δ : ℕ, 1 ≤ Δ → ¬ ∀ t < k, a + t * Δ ∈ A_top)
    (hA_mid_sub : A_mid ⊆ Finset.Icc ((2 * q + 4) / 5) (3 * q / 5))
    (hA_mid_free : ∀ a Δ : ℕ, 1 ≤ Δ → ¬ ∀ t < k, a + t * Δ ∈ A_mid) :
    let D : Finset (Fin h → ℕ) :=
      Fintype.piFinset fun j : Fin h ↦ if j.1 = h - 1 then A_top else A_mid
    ¬ HasApproxArithProg ε k (D.image (baseEval q)) := by
  intro D hAP
  let A : Finset ℕ := D.image (baseEval q)
  rw [hasApproxArithProg_iff] at hAP
  obtain ⟨X, hXA, hX⟩ := hAP
  let x := X.orderEmbOfFin hX.card_eq
  have hmem_D : ∀ i : Fin k, ∃ s ∈ D, baseEval q s = x i := by
    intro i
    have hxi : x i ∈ A := hXA (X.orderEmbOfFin_mem hX.card_eq i)
    exact Finset.mem_image.mp hxi
  choose d_vec hd_mem hd_enc using hmem_D
  let i0 : Fin k := ⟨0, by omega⟩
  let J : Finset (Fin h) :=
    Finset.univ.filter fun j ↦ ¬ ∀ i : Fin k, d_vec i j = d_vec i0 j
  have hJ_ne : J.Nonempty := by
    by_contra hJ_empty
    rw [Finset.not_nonempty_iff_eq_empty] at hJ_empty
    have hconst : ∀ j : Fin h, ∀ i : Fin k, d_vec i j = d_vec i0 j := by
      intro j
      have hj : j ∉ J := by rw [hJ_empty]; exact Finset.notMem_empty j
      simpa [J] using hj
    have hd_eq : d_vec ⟨1, by omega⟩ = d_vec i0 := funext fun j ↦ hconst j ⟨1, by omega⟩
    have hx_eq : x ⟨1, by omega⟩ = x i0 := by rw [← hd_enc ⟨1, by omega⟩, ← hd_enc i0, hd_eq]
    have hinj := x.injective hx_eq
    have hval : (1 : ℕ) = 0 := congrArg Fin.val hinj
    omega
  let j₀ : Fin h := J.max' hJ_ne
  have hj₀_mem : j₀ ∈ J := Finset.max'_mem J hJ_ne
  have hj₀_not_const : ¬ ∀ i : Fin k, d_vec i j₀ = d_vec i0 j₀ :=
    (Finset.mem_filter.mp hj₀_mem).2
  have hhi_const : ∀ j : Fin h, j₀ < j → ∀ i : Fin k, d_vec i j = d_vec i0 j := by
    intro j hj
    have hj_not_mem : j ∉ J := fun hm ↦ not_lt_of_ge (Finset.le_max' J j hm) hj
    simpa [J] using hj_not_mem
  have hd_mid_bound : ∀ i₁ i₂ : Fin k, ∀ j : Fin h, j < j₀ →
      |((d_vec i₂ j : ℝ) - (d_vec i₁ j : ℝ))| ≤ (q : ℝ) / 5 := by
    intro i₁ i₂ j hj
    have hj_lt_h1 : j.1 ≠ h - 1 := by
      have hj_lt : j.1 < j₀.1 := hj
      omega
    have hmem1 := Fintype.mem_piFinset.mp (hd_mem i₁) j
    have hmem2 := Fintype.mem_piFinset.mp (hd_mem i₂) j
    simp only [hj_lt_h1, ↓reduceIte] at hmem1 hmem2
    have h1 := Finset.mem_Icc.mp (hA_mid_sub hmem1)
    have h2 := Finset.mem_Icc.mp (hA_mid_sub hmem2)
    have hgapN : 5 * (3 * q / 5 - (2 * q + 4) / 5) ≤ q := by omega
    have hgapR : ((3 * q / 5 : ℕ) : ℝ) - (((2 * q + 4) / 5 : ℕ) : ℝ) ≤ (q : ℝ) / 5 := by
      have hlo_le_hi : (2 * q + 4) / 5 ≤ 3 * q / 5 := by omega
      have h5 : (5 : ℝ) * (((3 * q / 5 - (2 * q + 4) / 5 : ℕ) : ℝ)) ≤ (q : ℝ) := by
        exact_mod_cast hgapN
      have hsub : ((3 * q / 5 - (2 * q + 4) / 5 : ℕ) : ℝ) =
          ((3 * q / 5 : ℕ) : ℝ) - (((2 * q + 4) / 5 : ℕ) : ℝ) :=
        Nat.cast_sub hlo_le_hi
      linarith
    have h1R : (((2 * q + 4) / 5 : ℕ) : ℝ) ≤ (d_vec i₁ j : ℝ) ∧
        (d_vec i₁ j : ℝ) ≤ ((3 * q / 5 : ℕ) : ℝ) :=
      ⟨by exact_mod_cast h1.1, by exact_mod_cast h1.2⟩
    have h2R : (((2 * q + 4) / 5 : ℕ) : ℝ) ≤ (d_vec i₂ j : ℝ) ∧
        (d_vec i₂ j : ℝ) ≤ ((3 * q / 5 : ℕ) : ℝ) :=
      ⟨by exact_mod_cast h2.1, by exact_mod_cast h2.2⟩
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hgap_approx : ∀ (i : ℕ) (hi : i + 1 < k),
      |((x ⟨i + 1, hi⟩ : ℝ) - (x ⟨i, by omega⟩ : ℝ)) -
        ((d_vec ⟨i + 1, hi⟩ j₀ : ℝ) - (d_vec ⟨i, by omega⟩ j₀ : ℝ)) * (q : ℝ) ^ j₀.1| ≤
        (2 / 5 : ℝ) * (q : ℝ) ^ j₀.1 := by
    intro i hi
    let u : Fin k := ⟨i, by omega⟩
    let v : Fin k := ⟨i + 1, hi⟩
    rw [← hd_enc v, ← hd_enc u]
    exact abs_baseEval_sub_sub_mul_pow_le hq5
      (fun j hj ↦ by rw [hhi_const j hj v, hhi_const j hj u])
      (fun j hj ↦ hd_mid_bound u v j hj)
  have hmono_j₀ : ∀ (i : ℕ) (hi : i + 1 < k),
      d_vec ⟨i, by omega⟩ j₀ ≤ d_vec ⟨i + 1, hi⟩ j₀ := by
    intro i hi
    by_contra hlt
    push Not at hlt
    have hdiff_le : (d_vec ⟨i + 1, hi⟩ j₀ : ℝ) - (d_vec ⟨i, by omega⟩ j₀ : ℝ) ≤ -1 := by
      have h1 : (d_vec ⟨i + 1, hi⟩ j₀ : ℝ) + 1 ≤ (d_vec ⟨i, by omega⟩ j₀ : ℝ) := by
        exact_mod_cast hlt
      linarith
    have happrox := (abs_le.mp (hgap_approx i hi)).2
    have hpow_pos : (0 : ℝ) < (q : ℝ) ^ j₀.1 := by positivity
    have hneg_gap : (x ⟨i + 1, hi⟩ : ℝ) - (x ⟨i, by omega⟩ : ℝ) < 0 := by
      have hmul :
          ((d_vec ⟨i + 1, hi⟩ j₀ : ℝ) - (d_vec ⟨i, by omega⟩ j₀ : ℝ)) * (q : ℝ) ^ j₀.1 ≤
            (-1 : ℝ) * (q : ℝ) ^ j₀.1 :=
        mul_le_mul_of_nonneg_right hdiff_le hpow_pos.le
      linarith
    have hx_lt : x ⟨i, by omega⟩ < x ⟨i + 1, hi⟩ := x.strictMono (by simp)
    have hx_ltR : (x ⟨i, by omega⟩ : ℝ) < (x ⟨i + 1, hi⟩ : ℝ) := by exact_mod_cast hx_lt
    linarith
  have hd_j₀_free : ∀ a Δ : ℕ, 1 ≤ Δ → ¬ ∀ t < k, a + t * Δ ∈
      (Finset.univ.image fun i : Fin k ↦ d_vec i j₀) := by
    intro a Δ hΔ hprog
    have hsub : Finset.univ.image (fun i : Fin k ↦ d_vec i j₀) ⊆
        (if j₀.1 = h - 1 then A_top else A_mid) := by
      intro z hz
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
      exact Fintype.mem_piFinset.mp (hd_mem i) j₀
    by_cases htop : j₀.1 = h - 1
    · simp only [htop, ↓reduceIte] at hsub
      exact hA_top_free a Δ hΔ fun t ht ↦ hsub (hprog t ht)
    · simp only [htop, ↓reduceIte] at hsub
      exact hA_mid_free a Δ hΔ fun t ht ↦ hsub (hprog t ht)
  have hneq_gaps : ∃ (i₁ i₂ : ℕ) (hi₁ : i₁ + 1 < k) (hi₂ : i₂ + 1 < k),
      d_vec ⟨i₁ + 1, hi₁⟩ j₀ - d_vec ⟨i₁, by omega⟩ j₀ ≠
        d_vec ⟨i₂ + 1, hi₂⟩ j₀ - d_vec ⟨i₂, by omega⟩ j₀ := by
    by_contra hcon
    push Not at hcon
    let Δ : ℕ := d_vec ⟨1, by omega⟩ j₀ - d_vec ⟨0, by omega⟩ j₀
    have hstep_eq : ∀ (i : ℕ) (hi : i + 1 < k),
        d_vec ⟨i + 1, hi⟩ j₀ - d_vec ⟨i, by omega⟩ j₀ = Δ := fun i hi ↦
      hcon i 0 hi (by omega)
    have hlin : ∀ (t : ℕ) (ht : t < k),
        d_vec ⟨t, ht⟩ j₀ = d_vec i0 j₀ + t * Δ := by
      intro t
      induction t with
      | zero => intro _; simp [i0]
      | succ t ih =>
        intro ht
        have hstep := hstep_eq t ht
        have hle := hmono_j₀ t ht
        have iht := ih (by omega)
        calc
          d_vec ⟨t + 1, ht⟩ j₀ = d_vec ⟨t, by omega⟩ j₀ + Δ := by omega
          _ = d_vec i0 j₀ + t * Δ + Δ := by rw [iht]
          _ = d_vec i0 j₀ + (t + 1) * Δ := by ring
    have hΔ_ge : 1 ≤ Δ := by
      by_contra hΔ0
      have hΔ_eq : Δ = 0 := by omega
      apply hj₀_not_const
      intro i
      have hi_eq := hlin i.1 i.2
      rw [hΔ_eq, mul_zero, add_zero] at hi_eq
      exact hi_eq
    exact hd_j₀_free (d_vec i0 j₀) Δ hΔ_ge fun t ht ↦
      Finset.mem_image.mpr ⟨⟨t, ht⟩, Finset.mem_univ _, hlin t ht⟩
  obtain ⟨i₁, i₂, hi₁, hi₂, hneq⟩ := hneq_gaps
  let Δ₁ : ℕ := d_vec ⟨i₁ + 1, hi₁⟩ j₀ - d_vec ⟨i₁, by omega⟩ j₀
  let Δ₂ : ℕ := d_vec ⟨i₂ + 1, hi₂⟩ j₀ - d_vec ⟨i₂, by omega⟩ j₀
  have hΔ₁_cast :
      (Δ₁ : ℝ) = (d_vec ⟨i₁ + 1, hi₁⟩ j₀ : ℝ) - (d_vec ⟨i₁, by omega⟩ j₀ : ℝ) := by
    dsimp only [Δ₁]; rw [Nat.cast_sub (hmono_j₀ i₁ hi₁)]
  have hΔ₂_cast :
      (Δ₂ : ℝ) = (d_vec ⟨i₂ + 1, hi₂⟩ j₀ : ℝ) - (d_vec ⟨i₂, by omega⟩ j₀ : ℝ) := by
    dsimp only [Δ₂]; rw [Nat.cast_sub (hmono_j₀ i₂ hi₂)]
  let G₁ : ℝ := (x ⟨i₁ + 1, hi₁⟩ : ℝ) - (x ⟨i₁, by omega⟩ : ℝ)
  let G₂ : ℝ := (x ⟨i₂ + 1, hi₂⟩ : ℝ) - (x ⟨i₂, by omega⟩ : ℝ)
  have hG₁_pos : 0 < G₁ := by
    have hlt : x ⟨i₁, by omega⟩ < x ⟨i₁ + 1, hi₁⟩ := x.strictMono (by simp)
    have hltR : (x ⟨i₁, by omega⟩ : ℝ) < (x ⟨i₁ + 1, hi₁⟩ : ℝ) := by exact_mod_cast hlt
    linarith
  have happrox₁ := hgap_approx i₁ hi₁
  have happrox₂ := hgap_approx i₂ hi₂
  change |G₁ - (d_vec ⟨i₁ + 1, hi₁⟩ j₀ - d_vec ⟨i₁, by omega⟩ j₀) * (q : ℝ) ^ j₀.1| ≤
    (2 / 5 : ℝ) * (q : ℝ) ^ j₀.1 at happrox₁
  change |G₂ - (d_vec ⟨i₂ + 1, hi₂⟩ j₀ - d_vec ⟨i₂, by omega⟩ j₀) * (q : ℝ) ^ j₀.1| ≤
    (2 / 5 : ℝ) * (q : ℝ) ^ j₀.1 at happrox₂
  rw [← hΔ₁_cast] at happrox₁
  rw [← hΔ₂_cast] at happrox₂
  have habs_diff : (1 : ℝ) ≤ |(Δ₂ : ℝ) - (Δ₁ : ℝ)| := by
    have hZ : (1 : ℤ) ≤ |(Δ₂ : ℤ) - (Δ₁ : ℤ)| := Int.one_le_abs (by omega)
    exact_mod_cast hZ
  have hpow_pos : (0 : ℝ) < (q : ℝ) ^ j₀.1 := by positivity
  have hlower_G : (1 / 5 : ℝ) * (q : ℝ) ^ j₀.1 ≤ |G₂ - G₁| := by
    have htri : ((Δ₂ : ℝ) - (Δ₁ : ℝ)) * (q : ℝ) ^ j₀.1 =
        (G₂ - G₁) - (G₂ - (Δ₂ : ℝ) * (q : ℝ) ^ j₀.1) +
          (G₁ - (Δ₁ : ℝ) * (q : ℝ) ^ j₀.1) := by ring
    have hmain : |(Δ₂ : ℝ) - (Δ₁ : ℝ)| * (q : ℝ) ^ j₀.1 ≤
        |G₂ - G₁| + (4 / 5 : ℝ) * (q : ℝ) ^ j₀.1 := by
      calc
        |(Δ₂ : ℝ) - (Δ₁ : ℝ)| * (q : ℝ) ^ j₀.1
          = |((Δ₂ : ℝ) - (Δ₁ : ℝ)) * (q : ℝ) ^ j₀.1| := by
              rw [abs_mul, abs_of_nonneg hpow_pos.le]
        _ = |(G₂ - G₁) - (G₂ - (Δ₂ : ℝ) * (q : ℝ) ^ j₀.1) +
              (G₁ - (Δ₁ : ℝ) * (q : ℝ) ^ j₀.1)| := by rw [htri]
        _ ≤ |(G₂ - G₁) - (G₂ - (Δ₂ : ℝ) * (q : ℝ) ^ j₀.1)| +
              |G₁ - (Δ₁ : ℝ) * (q : ℝ) ^ j₀.1| := abs_add_le _ _
        _ ≤ |G₂ - G₁| + |G₂ - (Δ₂ : ℝ) * (q : ℝ) ^ j₀.1| +
              |G₁ - (Δ₁ : ℝ) * (q : ℝ) ^ j₀.1| := by
            gcongr; exact abs_sub _ _
        _ ≤ |G₂ - G₁| + (2 / 5 : ℝ) * (q : ℝ) ^ j₀.1 + (2 / 5 : ℝ) * (q : ℝ) ^ j₀.1 := by
            gcongr
        _ = |G₂ - G₁| + (4 / 5 : ℝ) * (q : ℝ) ^ j₀.1 := by ring
    have hmul_pow : (q : ℝ) ^ j₀.1 ≤ |(Δ₂ : ℝ) - (Δ₁ : ℝ)| * (q : ℝ) ^ j₀.1 := by nlinarith
    linarith
  have hchar := abs_sub_div_sub_one_lt_of_isApproxArithProg hε₀ (by linarith) hX hi₁ hi₂
  change |G₂ / G₁ - 1| < 5 * ε at hchar
  have hupper_G : |G₂ - G₁| < 5 * ε * G₁ := by
    have heq : G₂ / G₁ - 1 = (G₂ - G₁) / G₁ := by field_simp [hG₁_pos.ne']
    rw [heq, abs_div, abs_of_pos hG₁_pos, div_lt_iff₀ hG₁_pos] at hchar
    exact hchar
  have hΔ₁_le : Δ₁ ≤ q - 1 := by
    have hle_q1 : ∀ i : Fin k, d_vec i j₀ ≤ q - 1 := by
      intro i
      have hmem := Fintype.mem_piFinset.mp (hd_mem i) j₀
      by_cases htop : j₀.1 = h - 1
      · simp only [htop, ↓reduceIte] at hmem
        exact (Finset.mem_Icc.mp (hA_top_sub hmem)).2
      · simp only [htop, ↓reduceIte] at hmem
        have hm := Finset.mem_Icc.mp (hA_mid_sub hmem)
        omega
    have := hle_q1 ⟨i₁ + 1, hi₁⟩
    dsimp only [Δ₁]; omega
  have hG₁_lt : G₁ < (q : ℝ) * (q : ℝ) ^ j₀.1 := by
    have hΔ₁_R : (Δ₁ : ℝ) ≤ (q : ℝ) - 1 := by
      have : (Δ₁ : ℝ) ≤ ((q - 1 : ℕ) : ℝ) := by exact_mod_cast hΔ₁_le
      rwa [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one] at this
    have happrox₁' := (abs_le.mp happrox₁).2
    have h1 : G₁ ≤ ((q : ℝ) - 1 + 2 / 5) * (q : ℝ) ^ j₀.1 := by
      have hmul : (Δ₁ : ℝ) * (q : ℝ) ^ j₀.1 ≤ ((q : ℝ) - 1) * (q : ℝ) ^ j₀.1 :=
        mul_le_mul_of_nonneg_right hΔ₁_R hpow_pos.le
      linarith
    have h2 : ((q : ℝ) - 1 + 2 / 5) * (q : ℝ) ^ j₀.1 < (q : ℝ) * (q : ℝ) ^ j₀.1 := by
      nlinarith
    exact lt_of_le_of_lt h1 h2
  have hcontra : |G₂ - G₁| < (1 / 5 : ℝ) * (q : ℝ) ^ j₀.1 := by
    calc
      |G₂ - G₁| < 5 * ε * G₁ := hupper_G
      _ < 5 * ε * ((q : ℝ) * (q : ℝ) ^ j₀.1) := mul_lt_mul_of_pos_left hG₁_lt (by positivity)
      _ = (5 * ε * (q : ℝ)) * (q : ℝ) ^ j₀.1 := by ring
      _ ≤ (1 / 5 : ℝ) * (q : ℝ) ^ j₀.1 := mul_le_mul_of_nonneg_right hεq hpow_pos.le
  linarith

/-- **One-dimensional `AP_k(ε)`-free Rankin lower bound**: for every `k ≥ 3`, there exists
`c₁ > 0` depending only on `k` such that for every `0 < ε ≤ 1 / 125`, there exists `N₀ ≥ 1` such
that for all `N ≥ N₀`, there is a subset `A ⊆ Finset.Icc 1 N` avoiding `AP_k(ε)` with
`|A| ≥ N ^ (1 - c₁ * (log (1 / ε)) ^ (1 / ℓ - 1))`, where `ℓ = Nat.ceil (Real.logb 2 k)`. -/
theorem exists_no_approxArithProg_rankin_lower (k : ℕ) (hk : 3 ≤ k) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 125 →
      ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
        ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧ ¬ HasApproxArithProg ε k A ∧
          (N : ℝ) ^ (1 - c₁ * (Real.log (1 / ε)) ^
            (1 / ((Nat.ceil (Real.logb 2 (k : ℝ)) : ℕ) : ℝ) - 1)) ≤ (A.card : ℝ) := by
  obtain ⟨c₀, hc₀_pos, hrankin⟩ := exists_rankin_arithProg_free_Icc k hk
  refine ⟨4 * (Real.log 10 + c₀) + 1, by positivity, fun ε hε₀ hε ↦ ?_⟩
  let ℓ : ℕ := Nat.ceil (Real.logb 2 (k : ℝ))
  have hℓ_eq : ℓ = Nat.clog 2 k := (clog_two_eq_ceil_logb k).symm
  have hℓ_ge2 : 2 ≤ ℓ := by
    rw [hℓ_eq]
    exact (Nat.lt_clog_iff_pow_lt (by decide)).mpr (by omega)
  let q : ℕ := ⌊1 / (25 * ε)⌋₊
  obtain ⟨hq5, hLq_gt1, hlog_quarter, _, hεq⟩ := floor_inv_twentyFive_mul_bounds hε₀ hε
  let Lε : ℝ := Real.log (1 / ε)
  let Lq : ℝ := Real.log (q : ℝ)
  have hLq_pos : 0 < Lq := by linarith
  have hLε_pos : 0 < Lε := by
    have : 125 ≤ 1 / ε := by rw [le_div_iff₀ hε₀]; linarith
    exact Real.log_pos (by linarith)
  let expℓ : ℝ := 1 / (ℓ : ℝ) - 1
  let Lε_pow : ℝ := Lε ^ expℓ
  have hLε_pow_pos : 0 < Lε_pow := Real.rpow_pos_of_pos hLε_pos expℓ
  let K : ℝ := Real.log (5 * (q : ℝ) / 4) / Lε_pow
  refine ⟨max (q ^ 2) ⌈Real.exp K⌉₊, le_trans (by nlinarith) (le_max_left _ _), fun N hN ↦ ?_⟩
  have hq2N : q ^ 2 ≤ N := le_trans (le_max_left _ _) hN
  have hK_le_N : Real.exp K ≤ (N : ℝ) := by
    have h1 : Real.exp K ≤ (⌈Real.exp K⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈Real.exp K⌉₊ : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_trans (le_max_right _ _) hN
    exact le_trans h1 h2
  have hN25 : 25 ≤ N := le_trans (by nlinarith : 25 ≤ q ^ 2) hq2N
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hK_le_logN : K ≤ Real.log (N : ℝ) := by
    calc
      K = Real.log (Real.exp K) := (Real.log_exp K).symm
      _ ≤ Real.log (N : ℝ) := Real.log_le_log (Real.exp_pos K) hK_le_N
  let h : ℕ := Nat.log q N
  have hh2 : 2 ≤ h := Nat.le_log_of_pow_le (by omega) hq2N
  have hqh_le_N : q ^ h ≤ N := Nat.pow_log_le_self q (by omega)
  have hN_lt_qh1 : N < q ^ (h + 1) := Nat.lt_pow_succ_log_self (by omega) N
  obtain ⟨A_top, hA_top_sub, hA_top_card, hA_top_free⟩ :=
    hrankin 1 (q - 1) le_rfl (by omega)
  have htop_len : q - 1 + 1 - 1 = q - 1 := by omega
  rw [htop_len] at hA_top_card
  let lo : ℕ := (2 * q + 4) / 5
  let hi : ℕ := 3 * q / 5
  have hlo1 : 1 ≤ lo := by dsimp only [lo]; omega
  have hlo_hi : lo ≤ hi := by dsimp only [lo, hi]; omega
  let M_mid : ℕ := hi + 1 - lo
  have hM_mid_pos : 1 ≤ M_mid := by dsimp only [M_mid]; omega
  obtain ⟨A_mid, hA_mid_sub, hA_mid_card, hA_mid_free⟩ := hrankin lo hi hlo1 hlo_hi
  let D : Finset (Fin h → ℕ) :=
    Fintype.piFinset fun j : Fin h ↦ if j.1 = h - 1 then A_top else A_mid
  let A : Finset ℕ := D.image (baseEval q)
  refine ⟨A, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hz
    refine baseEval_mem_Icc (by omega) (by omega) hqh_le_N ?_ ?_
    · have hs_top := Fintype.mem_piFinset.mp hs ⟨h - 1, by omega⟩
      simp only [↓reduceIte] at hs_top
      exact (Finset.mem_Icc.mp (hA_top_sub hs_top)).1
    · intro j
      have hs_j := Fintype.mem_piFinset.mp hs j
      by_cases htop : j.1 = h - 1
      · simp only [htop, ↓reduceIte] at hs_j
        have hm := (Finset.mem_Icc.mp (hA_top_sub hs_j)).2
        omega
      · simp only [htop, ↓reduceIte] at hs_j
        have hm := Finset.mem_Icc.mp (hA_mid_sub hs_j)
        dsimp only [lo, hi] at hm
        omega
  · exact not_hasApproxArithProg_digit_set hε₀ hε hk hq5 hεq hA_top_sub hA_top_free
      hA_mid_sub hA_mid_free
  · have hD_lt : ∀ s ∈ D, ∀ j : Fin h, s j < q := by
      intro s hs j
      have hs_j := Fintype.mem_piFinset.mp hs j
      by_cases htop : j.1 = h - 1
      · simp only [htop, ↓reduceIte] at hs_j
        have hm := (Finset.mem_Icc.mp (hA_top_sub hs_j)).2
        omega
      · simp only [htop, ↓reduceIte] at hs_j
        have hm := Finset.mem_Icc.mp (hA_mid_sub hs_j)
        dsimp only [lo, hi] at hm
        omega
    have hA_card_eq : A.card = A_top.card * A_mid.card ^ (h - 1) := by
      rw [Finset.card_image_of_injOn (baseEval_injOn (by omega) hD_lt)]
      dsimp only [D]
      rw [Fintype.card_piFinset]
      have htop_mem : (⟨h - 1, by omega⟩ : Fin h) ∈ (Finset.univ : Finset (Fin h)) :=
        Finset.mem_univ _
      rw [← Finset.mul_prod_erase Finset.univ _ htop_mem]
      simp only [↓reduceIte]
      congr 1
      have hconst_prod :
          ∏ j ∈ (Finset.univ : Finset (Fin h)).erase ⟨h - 1, by omega⟩,
              (if j.1 = h - 1 then A_top else A_mid).card =
            ∏ _j ∈ (Finset.univ : Finset (Fin h)).erase ⟨h - 1, by omega⟩, A_mid.card := by
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        have hne : j ≠ ⟨h - 1, by omega⟩ := (Finset.mem_erase.mp hj).1
        have hval_ne : j.1 ≠ h - 1 := fun hv ↦ hne (Fin.ext hv)
        simp [hval_ne]
      rw [hconst_prod, Finset.prod_const, Finset.card_erase_of_mem htop_mem, Finset.card_univ,
        Fintype.card_fin]
    let E : ℝ := Real.exp (-c₀ * Lq ^ (1 / (ℓ : ℝ)))
    have hE_pos : 0 < E := Real.exp_pos _
    have htop_est : (4 / 5 : ℝ) * (q : ℝ) * E ≤ (A_top.card : ℝ) := by
      have hq45 : (4 / 5 : ℝ) * (q : ℝ) ≤ ((q - 1 : ℕ) : ℝ) := by
        have hN45 : 4 * q ≤ 5 * (q - 1) := by omega
        have hR : (4 : ℝ) * (q : ℝ) ≤ 5 * ((q - 1 : ℕ) : ℝ) := by exact_mod_cast hN45
        linarith
      have hlog_top : Real.log ((q - 1 : ℕ) : ℝ) ≤ Lq := by
        apply Real.log_le_log
        · have : 1 ≤ q - 1 := by omega
          positivity
        · exact_mod_cast (by omega : q - 1 ≤ q)
      have hlog_top_nn : 0 ≤ Real.log ((q - 1 : ℕ) : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q - 1))
      have hrpow_le :
          (Real.log ((q - 1 : ℕ) : ℝ)) ^ (1 / (Nat.clog 2 k : ℝ)) ≤ Lq ^ (1 / (ℓ : ℝ)) := by
        rw [← hℓ_eq]
        exact Real.rpow_le_rpow hlog_top_nn hlog_top (by positivity)
      have hexp_top :
          E ≤ Real.exp (-c₀ * (Real.log ((q - 1 : ℕ) : ℝ)) ^ (1 / (Nat.clog 2 k : ℝ))) :=
        Real.exp_le_exp.mpr (by nlinarith)
      calc
        (4 / 5 : ℝ) * (q : ℝ) * E
          ≤ ((q - 1 : ℕ) : ℝ) *
              Real.exp (-c₀ * (Real.log ((q - 1 : ℕ) : ℝ)) ^ (1 / (Nat.clog 2 k : ℝ))) :=
            mul_le_mul hq45 hexp_top hE_pos.le (by positivity)
        _ ≤ (A_top.card : ℝ) := hA_top_card
    have hmid_est : ((q : ℝ) / 10) * E ≤ (A_mid.card : ℝ) := by
      have hq10 : (q : ℝ) / 10 ≤ (M_mid : ℝ) := by
        have hN10 : q ≤ 10 * M_mid := by dsimp only [M_mid, lo, hi]; omega
        have hR : (q : ℝ) ≤ 10 * (M_mid : ℝ) := by exact_mod_cast hN10
        linarith
      have hM_le_q : M_mid ≤ q := by dsimp only [M_mid, lo, hi]; omega
      have hlog_mid : Real.log (M_mid : ℝ) ≤ Lq :=
        Real.log_le_log (by positivity) (by exact_mod_cast hM_le_q)
      have hlog_mid_nn : 0 ≤ Real.log (M_mid : ℝ) :=
        Real.log_nonneg (by exact_mod_cast hM_mid_pos)
      have hrpow_le :
          (Real.log (M_mid : ℝ)) ^ (1 / (Nat.clog 2 k : ℝ)) ≤ Lq ^ (1 / (ℓ : ℝ)) := by
        rw [← hℓ_eq]
        exact Real.rpow_le_rpow hlog_mid_nn hlog_mid (by positivity)
      have hexp_mid : E ≤ Real.exp (-c₀ * (Real.log (M_mid : ℝ)) ^ (1 / (Nat.clog 2 k : ℝ))) :=
        Real.exp_le_exp.mpr (by nlinarith)
      calc
        ((q : ℝ) / 10) * E
          ≤ (M_mid : ℝ) *
              Real.exp (-c₀ * (Real.log (M_mid : ℝ)) ^ (1 / (Nat.clog 2 k : ℝ))) :=
            mul_le_mul hq10 hexp_mid hE_pos.le (by positivity)
        _ ≤ (A_mid.card : ℝ) := hA_mid_card
    have hA_prod :
        (4 / 5 : ℝ) * (q : ℝ) ^ h * (1 / 10 : ℝ) ^ (h - 1) * E ^ h ≤ (A.card : ℝ) := by
      have hcardR : (A.card : ℝ) = (A_top.card : ℝ) * (A_mid.card : ℝ) ^ (h - 1) := by
        exact_mod_cast hA_card_eq
      rw [hcardR]
      have hpow_mid : ((q : ℝ) / 10 * E) ^ (h - 1) ≤ (A_mid.card : ℝ) ^ (h - 1) :=
        pow_le_pow_left₀ (by positivity) hmid_est _
      have hmul := mul_le_mul htop_est hpow_mid (by positivity) (by positivity)
      have heq_alg :
          ((4 / 5 : ℝ) * (q : ℝ) * E) * ((q : ℝ) / 10 * E) ^ (h - 1) =
            (4 / 5 : ℝ) * (q : ℝ) ^ h * (1 / 10 : ℝ) ^ (h - 1) * E ^ h := by
        have hpow_q : (q : ℝ) * (q : ℝ) ^ (h - 1) = (q : ℝ) ^ h := by
          conv_rhs => rw [show h = 1 + (h - 1) by omega, pow_add, pow_one]
        have hpow_E : E * E ^ (h - 1) = E ^ h := by
          conv_rhs => rw [show h = 1 + (h - 1) by omega, pow_add, pow_one]
        rw [mul_pow, div_pow, one_div, inv_pow]
        calc
          4 / 5 * (q : ℝ) * E * ((q : ℝ) ^ (h - 1) / 10 ^ (h - 1) * E ^ (h - 1))
            = 4 / 5 * ((q : ℝ) * (q : ℝ) ^ (h - 1)) * (10 ^ (h - 1))⁻¹ *
                (E * E ^ (h - 1)) := by ring
          _ = 4 / 5 * (q : ℝ) ^ h * (10 ^ (h - 1))⁻¹ * E ^ h := by rw [hpow_q, hpow_E]
      rwa [heq_alg] at hmul
    have hN_div_q : (N : ℝ) / (q : ℝ) < (q : ℝ) ^ h := by
      rw [div_lt_iff₀ (by positivity)]
      have hR : (N : ℝ) < (q : ℝ) ^ (h + 1) := by exact_mod_cast hN_lt_qh1
      rwa [pow_succ] at hR
    have h10_pow : (1 / 10 : ℝ) ^ h ≤ (1 / 10 : ℝ) ^ (h - 1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have h10_exp : (1 / 10 : ℝ) ^ h = Real.exp (-(h : ℝ) * Real.log 10) := by
      have h10 : (10 : ℝ) ^ h = Real.exp ((h : ℝ) * Real.log 10) := by
        rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
      rw [one_div, inv_pow, h10, ← Real.exp_neg]
      congr 1; ring
    have hE_pow : E ^ h = Real.exp (-(h : ℝ) * (c₀ * Lq ^ (1 / (ℓ : ℝ)))) := by
      dsimp only [E]
      rw [← Real.exp_nat_mul]
      congr 1; ring
    have hh_le_log : (h : ℝ) ≤ Real.log (N : ℝ) / Lq := by
      rw [le_div_iff₀ hLq_pos]
      have h1 : (q : ℝ) ^ h ≤ (N : ℝ) := by exact_mod_cast hqh_le_N
      have h2 : Real.log ((q : ℝ) ^ h) ≤ Real.log (N : ℝ) := Real.log_le_log (by positivity) h1
      rwa [Real.log_pow] at h2
    have hLq_pow_le : Lq ^ expℓ ≤ 4 * Lε_pow := by
      dsimp only [Lε_pow, expℓ]
      have hneg_exp : 1 / (ℓ : ℝ) - 1 ≤ 0 := by
        have h1 : 1 / (ℓ : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast (by omega : 1 ≤ ℓ))
          (by positivity)
        linarith
      have h4_le : (1 / 4 : ℝ) ^ (1 / (ℓ : ℝ) - 1) ≤ 4 := by
        rw [one_div, Real.inv_rpow (by norm_num)]
        have h4_neg : ((4 : ℝ) ^ (1 / (ℓ : ℝ) - 1))⁻¹ = (4 : ℝ) ^ (1 - 1 / (ℓ : ℝ)) := by
          rw [← Real.rpow_neg (by norm_num)]
          congr 1; ring
        rw [h4_neg]
        calc
          (4 : ℝ) ^ (1 - 1 / (ℓ : ℝ)) ≤ (4 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num)
              (by linarith [show (0 : ℝ) ≤ 1 / (ℓ : ℝ) by positivity])
          _ = 4 := Real.rpow_one 4
      calc
        Lq ^ (1 / (ℓ : ℝ) - 1) ≤ ((1 / 4 : ℝ) * Lε) ^ (1 / (ℓ : ℝ) - 1) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hlog_quarter hneg_exp
        _ = (1 / 4 : ℝ) ^ (1 / (ℓ : ℝ) - 1) * Lε ^ (1 / (ℓ : ℝ) - 1) :=
          Real.mul_rpow (by norm_num) hLε_pos.le
        _ ≤ 4 * Lε ^ (1 / (ℓ : ℝ) - 1) :=
          mul_le_mul_of_nonneg_right h4_le (Real.rpow_nonneg hLε_pos.le _)
    have hlog10_le : Real.log 10 ≤ Real.log 10 * Lq ^ (1 / (ℓ : ℝ)) := by
      have h1 : 1 ≤ Lq ^ (1 / (ℓ : ℝ)) := Real.one_le_rpow hLq_gt1.le (by positivity)
      have hlog10_nn : 0 ≤ Real.log 10 := Real.log_nonneg (by norm_num)
      nlinarith
    have hexp_step :
        -(4 * (Real.log 10 + c₀) + 1) * Real.log (N : ℝ) * Lε_pow ≤
          Real.log (4 / (5 * (q : ℝ))) -
            (h : ℝ) * (Real.log 10 + c₀ * Lq ^ (1 / (ℓ : ℝ))) := by
      have hK_mul : Real.log (5 * (q : ℝ) / 4) ≤ Real.log (N : ℝ) * Lε_pow :=
        (div_le_iff₀ hLε_pow_pos).mp hK_le_logN
      have hlog_inv : -Real.log (4 / (5 * (q : ℝ))) = Real.log (5 * (q : ℝ) / 4) := by
        rw [← Real.log_inv, inv_div]
      have hcomb :
          (h : ℝ) * (Real.log 10 + c₀ * Lq ^ (1 / (ℓ : ℝ))) ≤
            4 * (Real.log 10 + c₀) * Real.log (N : ℝ) * Lε_pow := by
        have hcoeff_nn : 0 ≤ Real.log 10 + c₀ := by
          linarith [Real.log_nonneg (show (1 : ℝ) ≤ 10 by norm_num)]
        have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN_ge1
        have hh_sum :
            (h : ℝ) * (Real.log 10 + c₀ * Lq ^ (1 / (ℓ : ℝ))) ≤
              (Real.log (N : ℝ) / Lq) * ((Real.log 10 + c₀) * Lq ^ (1 / (ℓ : ℝ))) :=
          mul_le_mul hh_le_log (by linarith) (by positivity) (div_nonneg hlogN_nn hLq_pos.le)
        have hrpow_div : Lq ^ (1 / (ℓ : ℝ)) / Lq = Lq ^ expℓ := by
          dsimp only [expℓ]
          rw [Real.rpow_sub hLq_pos, Real.rpow_one]
        have heq_rhs :
            (Real.log (N : ℝ) / Lq) * ((Real.log 10 + c₀) * Lq ^ (1 / (ℓ : ℝ))) =
              (Real.log 10 + c₀) * Real.log (N : ℝ) * Lq ^ expℓ := by
          rw [← hrpow_div]; ring
        rw [heq_rhs] at hh_sum
        have hmul4 :
            (Real.log 10 + c₀) * Real.log (N : ℝ) * Lq ^ expℓ ≤
              (Real.log 10 + c₀) * Real.log (N : ℝ) * (4 * Lε_pow) :=
          mul_le_mul_of_nonneg_left hLq_pow_le (mul_nonneg hcoeff_nn hlogN_nn)
        linarith
      linarith
    have hrpow_N :
        (N : ℝ) ^ (1 - (4 * (Real.log 10 + c₀) + 1) * Lε_pow) =
          (N : ℝ) * Real.exp (-(4 * (Real.log 10 + c₀) + 1) * Real.log (N : ℝ) * Lε_pow) := by
      rw [Real.rpow_def_of_pos hN_pos]
      have harg :
          Real.log (N : ℝ) * (1 - (4 * (Real.log 10 + c₀) + 1) * Lε_pow) =
            Real.log (N : ℝ) + -(4 * (Real.log 10 + c₀) + 1) * Real.log (N : ℝ) * Lε_pow := by
        ring
      rw [harg, Real.exp_add, Real.exp_log hN_pos]
    calc
      (N : ℝ) ^ (1 - (4 * (Real.log 10 + c₀) + 1) * Lε_pow)
        = (N : ℝ) * Real.exp (-(4 * (Real.log 10 + c₀) + 1) * Real.log (N : ℝ) * Lε_pow) :=
            hrpow_N
      _ ≤ (N : ℝ) * Real.exp (Real.log (4 / (5 * (q : ℝ))) -
            (h : ℝ) * (Real.log 10 + c₀ * Lq ^ (1 / (ℓ : ℝ)))) := by gcongr
      _ = (4 / (5 * (q : ℝ))) * (N : ℝ) *
            Real.exp (-(h : ℝ) * Real.log 10) *
            Real.exp (-(h : ℝ) * (c₀ * Lq ^ (1 / (ℓ : ℝ)))) := by
          rw [sub_eq_add_neg, Real.exp_add, Real.exp_log (by positivity)]
          have hneg :
              -((h : ℝ) * (Real.log 10 + c₀ * Lq ^ (1 / (ℓ : ℝ)))) =
                (-(h : ℝ) * Real.log 10) + (-(h : ℝ) * (c₀ * Lq ^ (1 / (ℓ : ℝ)))) := by ring
          rw [hneg, Real.exp_add]; ring
      _ = (4 / 5 : ℝ) * ((N : ℝ) / (q : ℝ)) * (1 / 10 : ℝ) ^ h * E ^ h := by
          rw [← h10_exp, ← hE_pow]; ring
      _ ≤ (4 / 5 : ℝ) * (q : ℝ) ^ h * (1 / 10 : ℝ) ^ (h - 1) * E ^ h := by
          have hmul1 : (4 / 5 : ℝ) * ((N : ℝ) / (q : ℝ)) ≤ (4 / 5 : ℝ) * (q : ℝ) ^ h := by
            gcongr
          have hmul2 : (4 / 5 : ℝ) * ((N : ℝ) / (q : ℝ)) * (1 / 10 : ℝ) ^ h ≤
              (4 / 5 : ℝ) * (q : ℝ) ^ h * (1 / 10 : ℝ) ^ (h - 1) :=
            mul_le_mul hmul1 h10_pow (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_right hmul2 (by positivity)
      _ ≤ (A.card : ℝ) := hA_prod

end OneDimLowerBound

section HigherDimLowerBound

private lemma card_boxFinset_filter_coord_zero {m N : ℕ} (hm : 1 ≤ m) {A : Finset ℕ}
    (hA : A ⊆ Finset.Icc 1 N) :
    ((boxFinset m N).filter fun s ↦ s ⟨0, hm⟩ ∈ A).card = A.card * N ^ (m - 1) := by
  let f : ℕ × (Fin (m - 1) → ℕ) → (Fin m → ℕ) :=
    fun p j ↦ if hj : j.1 = 0 then p.1 else p.2 ⟨j.1 - 1, by omega⟩
  have hf_inj : Function.Injective f := by
    intro p₁ p₂ h
    have ha : p₁.1 = p₂.1 := by
      have h0 := congrFun h ⟨0, hm⟩
      simpa [f] using h0
    have hg : p₁.2 = p₂.2 := by
      ext i
      have hi := congrFun h ⟨i.1 + 1, by omega⟩
      simpa [f] using hi
    exact Prod.ext ha hg
  let T : Finset (ℕ × (Fin (m - 1) → ℕ)) := A ×ˢ boxFinset (m - 1) N
  have himg : T.image f = (boxFinset m N).filter fun s ↦ s ⟨0, hm⟩ ∈ A := by
    ext s
    simp only [Finset.mem_image, Finset.mem_product, T, Finset.mem_filter, mem_boxFinset]
    constructor
    · rintro ⟨⟨a, g⟩, ⟨ha, hg⟩, rfl⟩
      refine ⟨fun j ↦ ?_, ?_⟩
      · dsimp only [f]
        split_ifs
        · exact Finset.mem_Icc.mp (hA ha)
        · exact hg _
      · simpa [f] using ha
    · rintro ⟨hs_box, hs0⟩
      refine ⟨(s ⟨0, hm⟩, fun i ↦ s ⟨i.1 + 1, by omega⟩), ⟨hs0, fun i ↦ hs_box _⟩, ?_⟩
      ext j
      dsimp only [f]
      split_ifs with hj
      · congr 1; exact Fin.ext hj.symm
      · congr 1; exact Fin.ext (by simp; omega)
  rw [← himg, Finset.card_image_of_injective T hf_inj]
  dsimp only [T]
  rw [Finset.card_product, card_boxFinset]

private lemma not_hasApproxCube_boxFinset_filter {ε : ℝ} (hε : ε ≤ 1 / 2)
    {m k k' N : ℕ} (hm : 1 ≤ m) (hk : k' ≤ k) {A : Finset ℕ}
    (hA_free : ¬ HasApproxArithProg ε k' A) :
    ¬ HasApproxCube ε m k ((boxFinset m N).filter fun s ↦ s ⟨0, hm⟩ ∈ A) := by
  intro hcube
  rw [hasApproxCube_iff] at hcube
  obtain ⟨X, hXS, hX⟩ := hcube
  have hproj : HasApproxArithProg ε k A :=
    hX.proj_line_isApproxArithProg hε ⟨0, hm⟩ fun y hy ↦ (Finset.mem_filter.mp (hXS hy)).2
  exact hA_free (hproj.mono_length hk)

private lemma rpow_sub_mul_card_le {m N cardA cardS : ℕ} {t : ℝ} (hm : 1 ≤ m) (hN : 1 ≤ N)
    (hcard : cardS = cardA * N ^ (m - 1)) (hA : (N : ℝ) ^ (1 - t) ≤ (cardA : ℝ)) :
    (N : ℝ) ^ ((m : ℝ) - t) ≤ (cardS : ℝ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hsplit : (m : ℝ) - t = (1 - t) + ((m - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hm, Nat.cast_one]; ring
  calc
    (N : ℝ) ^ ((m : ℝ) - t)
      = (N : ℝ) ^ (1 - t) * (N : ℝ) ^ ((m - 1 : ℕ) : ℝ) := by rw [hsplit, Real.rpow_add hN_pos]
    _ = (N : ℝ) ^ (1 - t) * (N ^ (m - 1) : ℝ) := by rw [Real.rpow_natCast]
    _ ≤ (cardA : ℝ) * (N ^ (m - 1) : ℝ) := by gcongr
    _ = (cardS : ℝ) := by rw [hcard]; push_cast; rfl

/-- **Higher-dimensional `C_ε(m, k)`-free lower bound with `ℓ = ⌈log₂(k - 1)⌉`**: for every
`k ≥ 3`, there exists `c₁ > 0` depending only on `k` such that for all `0 < ε ≤ 1 / 125`, there
exists `N₀ ≥ 1` depending only on `k` and `ε` such that for all `m ≥ 1` and `N ≥ N₀`, there is a
subset `S ⊆ boxFinset m N` containing no `C_ε(m, k)` with
`|S| ≥ N ^ (m - c₁ * (log (1 / ε)) ^ (1 / ℓ - 1))`, where `ℓ = Nat.ceil (Real.logb 2 (k - 1))`. -/
theorem exists_no_approxCube_rankin_lower (k : ℕ) (hk : 3 ≤ k) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 125 →
      ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ m : ℕ, 1 ≤ m → ∀ N : ℕ, N₀ ≤ N →
        ∃ S : Finset (Fin m → ℕ), S ⊆ boxFinset m N ∧ ¬ HasApproxCube ε m k S ∧
          (N : ℝ) ^ ((m : ℝ) - c₁ * (Real.log (1 / ε)) ^
            (1 / ((Nat.ceil (Real.logb 2 ((k - 1 : ℕ) : ℝ)) : ℕ) : ℝ) - 1)) ≤
            (S.card : ℝ) := by
  by_cases hk3 : k = 3
  · subst hk3
    refine ⟨1, zero_lt_one, fun ε _ hε ↦ ⟨1, le_rfl, fun m hm N hN ↦ ?_⟩⟩
    let S : Finset (Fin m → ℕ) := (boxFinset m N).filter fun s ↦ s ⟨0, hm⟩ = 1
    refine ⟨S, Finset.filter_subset _ _, ?_, ?_⟩
    · have hA1_free : ¬ HasApproxArithProg ε 3 ({1} : Finset ℕ) := by
        intro hAP
        rw [hasApproxArithProg_iff] at hAP
        obtain ⟨X, hXsub, hX⟩ := hAP
        have hcard : X.card = 3 := hX.card_eq
        have hle := Finset.card_le_card hXsub
        rw [Finset.card_singleton, hcard] at hle
        omega
      simpa [S] using
        not_hasApproxCube_boxFinset_filter (by linarith) hm le_rfl hA1_free
    · have hA1_sub : ({1} : Finset ℕ) ⊆ Finset.Icc 1 N := by
        rw [Finset.singleton_subset_iff, Finset.mem_Icc]
        exact ⟨le_rfl, hN⟩
      have hcard : S.card = N ^ (m - 1) := by
        simpa [S] using card_boxFinset_filter_coord_zero hm hA1_sub
      have hℓ1 : Nat.ceil (Real.logb 2 (((3 - 1 : ℕ) : ℝ))) = 1 := by norm_num
      rw [hℓ1]
      have hexp0 : 1 / ((1 : ℕ) : ℝ) - 1 = 0 := by norm_num
      rw [hexp0, Real.rpow_zero, mul_one]
      have hm_sub : (m : ℝ) - 1 = ((m - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub hm, Nat.cast_one]
      rw [hm_sub, Real.rpow_natCast, hcard]
      exact_mod_cast le_rfl
  · obtain ⟨c₁, hc₁_pos, hlow⟩ := exists_no_approxArithProg_rankin_lower (k - 1) (by omega)
    refine ⟨c₁, hc₁_pos, fun ε hε₀ hε ↦ ?_⟩
    obtain ⟨N₀, hN₀, hN_fn⟩ := hlow ε hε₀ hε
    refine ⟨N₀, hN₀, fun m hm N hN ↦ ?_⟩
    obtain ⟨A, hA_sub, hA_free, hA_card⟩ := hN_fn N hN
    let S : Finset (Fin m → ℕ) := (boxFinset m N).filter fun s ↦ s ⟨0, hm⟩ ∈ A
    refine ⟨S, Finset.filter_subset _ _,
      not_hasApproxCube_boxFinset_filter (by linarith) hm (by omega) hA_free, ?_⟩
    exact rpow_sub_mul_card_le hm (le_trans hN₀ hN)
      (card_boxFinset_filter_coord_zero hm hA_sub) hA_card

/-- **Rankin lower bound for `f_ε(N, m, k)` with exponent `ℓ = ⌈log₂ k⌉`**: for every `k ≥ 3`,
there exists `c₁ > 0` depending only on `k` such that for all `0 < ε ≤ 1 / 125`, there exists
`N₀ ≥ 1` depending only on `k` and `ε` such that for all `m ≥ 1` and `N ≥ N₀`,
`N ^ (m - c₁ * (log (1 / ε)) ^ (1 / ℓ - 1)) ≤ f_ε(N, m, k)`. -/
theorem approxCubeFreeNumber_rankin_lower (k : ℕ) (hk : 3 ≤ k) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 125 →
      ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ m : ℕ, 1 ≤ m → ∀ N : ℕ, N₀ ≤ N →
        (N : ℝ) ^ ((m : ℝ) - c₁ * (Real.log (1 / ε)) ^
          (1 / ((Nat.ceil (Real.logb 2 (k : ℝ)) : ℕ) : ℝ) - 1)) ≤
          (approxCubeFreeNumber ε N m k : ℝ) := by
  obtain ⟨c₁, hc₁_pos, hlow⟩ := exists_no_approxArithProg_rankin_lower k hk
  refine ⟨c₁, hc₁_pos, fun ε hε₀ hε ↦ ?_⟩
  obtain ⟨N₀, hN₀, hN_fn⟩ := hlow ε hε₀ hε
  refine ⟨N₀, hN₀, fun m hm N hN ↦ ?_⟩
  obtain ⟨A, hA_sub, hA_free, hA_card⟩ := hN_fn N hN
  let S : Finset (Fin m → ℕ) := (boxFinset m N).filter fun s ↦ s ⟨0, hm⟩ ∈ A
  have hS_box : S ⊆ boxFinset m N := Finset.filter_subset _ _
  have hS_free : ¬ HasApproxCube ε m k S :=
    not_hasApproxCube_boxFinset_filter (by linarith) hm le_rfl hA_free
  have hS_le : (S.card : ℝ) ≤ (approxCubeFreeNumber ε N m k : ℝ) := by
    exact_mod_cast le_approxCubeFreeNumber hS_box hS_free
  exact le_trans (rpow_sub_mul_card_le hm (le_trans hN₀ hN)
    (card_boxFinset_filter_coord_zero hm hA_sub) hA_card) hS_le

end HigherDimLowerBound

end Papers.arxiv_2102_04651
