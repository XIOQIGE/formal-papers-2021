module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melvyn B. Nathanson, "Sidon sets for linear
   forms", arXiv:2101.01034 (v3), https://arxiv.org/abs/2101.01034 (DOI:
   https://doi.org/10.1016/j.jnt.2021.08.005). Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.Padics.PadicNorm
public import Papers.arxiv_2101_01034.Contractions

import Mathlib.Data.Nat.Nth

/-!
# $p$-adic $\varphi$-Sidon Sets

This module formalizes Section 5 (`main.tex`, lines 863–982) of
Melvyn B. Nathanson, *Sidon sets for linear forms* (`arXiv:2101.01034`), working over the
canonical shared carriers in `PaperLib.Combinatorics.LinearFormSidon.Basic` and
`PaperLib.Combinatorics.LinearFormSidon.Extension` (`Finset.HasPropertyN`,
`Set.linearFormTranslate`, `Set.IsLinearFormSidon`). Given a rational linear form
$\varphi(x_1, \dots, x_h) = \sum_{i=1}^h c_i x_i$ satisfying property $N$, we prove the $p$-adic
slice-avoidance lemma for translates $\Phi_J(A', a)$, construct strictly increasing sequences of
positive integers forming a $\varphi$-Sidon set with prescribed simultaneous $p_j$-adic
approximations, deduce the existence of strictly increasing $\varphi$-Sidon sequences converging
$p$-adically to an arbitrary sequence of integers for every prime $p$, and verify a concrete
non-vacuity witness for $x_1 + 2 x_2$. All paper-specific theorems live strictly in
`namespace Papers.«arxiv-2101.01034»` under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2101.01034».infinite_padic_pairwise_disjoint_linearFormTranslate`:
  for a rational linear form `c` with property $N$, a finite set of primes `P₀`, a finite set of
  integers `A'`, an integer `b`, and `ε > 0`, infinitely many positive integers `a` satisfy
  `padicNorm p (a - b) < ε` for all `p ∈ P₀` and make the slice translates
  `Set.linearFormTranslate c J ((Int.cast : ℤ → ℚ) '' A') (a : ℚ)` pairwise disjoint.
* `Papers.«arxiv-2101.01034».exists_strictMono_linearFormSidon_padic_lt`:
  for a rational linear form `c` with property $N$, positive reals `ε k`, primes `p k`, and
  integers `b k`, there exists a strictly increasing `c`-Sidon sequence `a : ℕ → ℕ` of positive
  integers satisfying `padicNorm (p j) (a k - b k) < ε k` whenever `j ≤ k`.
* `Papers.«arxiv-2101.01034».exists_strictMono_linearFormSidon_padic_tendsto`:
  for a rational linear form `c` with property $N$ and any sequence `b : ℕ → ℤ`, there exists a
  strictly increasing `c`-Sidon sequence `a : ℕ → ℕ` of positive integers such that
  `padicNorm p (a k - b k) → 0` as `k → ∞` for every prime `p`.
* `Papers.«arxiv-2101.01034».exists_strictMono_linearFormSidon_padic_witness`:
  non-vacuity witness applying the asymptotic theorem to `c = ![1, 2]` and `b k = k`.

## Source correspondence

Section 5 (`main.tex`, lines 863–982):
* `\label{LinearPerturb:lemma:p-adic}` (lines 869–883):
  `infinite_padic_pairwise_disjoint_linearFormTranslate`.
* `\label{LinearPerturb:theorem:Positive}` (lines 919–930):
  `exists_strictMono_linearFormSidon_padic_lt`.
* `\label{LinearPerturb:theorem:Positive-2}` (lines 964–973):
  `exists_strictMono_linearFormSidon_padic_tendsto`.
* Non-vacuity witness: `exists_strictMono_linearFormSidon_padic_witness`.

## Formalization notes

* `main.tex:872` assumes that the finite set of primes
  $\mathbb{P}_0$ is nonempty; this hypothesis is unused when choosing $k \in \mathbb{N}$ with
  $2^{-k} < \varepsilon$ and taking the empty product to be $1$, so it is omitted cleanly
  (`GENERALIZES`) in `infinite_padic_pairwise_disjoint_linearFormTranslate`.
* `main.tex:956` writes $\Phi_J(A_{n+1}, a_{n+1})$ for
  $\Phi_J(A_n, a_{n+1})$ in the inductive step of `\label{LinearPerturb:theorem:Positive}`;
  `exists_strictMono_linearFormSidon_padic_lt` applies
  `infinite_padic_pairwise_disjoint_linearFormTranslate` and
  `Set.isLinearFormSidon_insert_of_pairwise_disjoint` to the previous prefix $A_n$.
-/

public section

namespace Papers.arxiv_2101_01034

open PaperLib

/-- Given a rational linear form `c` satisfying property $N$, a finite set of primes `P₀`, a
finite set of integers `A'`, an integer `b`, and `ε > 0`, there are infinitely many positive
integers `a` such that `padicNorm p (a - b) < ε` for all `p ∈ P₀` and the slice translates
`Set.linearFormTranslate c J ((Int.cast : ℤ → ℚ) '' A') (a : ℚ)` are pairwise disjoint across
`J : Finset (Fin h)`. -/
theorem infinite_padic_pairwise_disjoint_linearFormTranslate {h : ℕ} {c : Fin h → ℚ}
    (hc : Finset.HasPropertyN c) (P₀ : Finset ℕ) (hP₀ : ∀ p ∈ P₀, p.Prime) {A' : Set ℤ}
    (hA' : A'.Finite) (b : ℤ) {ε : ℝ} (hε : 0 < ε) :
    {a : ℕ | 0 < a ∧ (∀ p ∈ P₀, (padicNorm p ((a : ℚ) - (b : ℚ)) : ℝ) < ε) ∧
      Pairwise
        (Function.onFun Disjoint fun J : Finset (Fin h) ↦
          Set.linearFormTranslate c J ((Int.cast : ℤ → ℚ) '' A') (a : ℚ))}.Infinite := by
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (2⁻¹ : ℝ) < 1)
  let M : ℕ := ∏ p ∈ P₀, p ^ k
  have hM_pos : 0 < M := Finset.prod_pos fun p hp ↦ pow_pos (hP₀ p hp).pos k
  let seq : ℕ → ℕ := fun r ↦ (b + ((r + b.natAbs + 1 : ℕ) : ℤ) * (M : ℤ)).toNat
  have hpos_int : ∀ r : ℕ, 0 < b + ((r + b.natAbs + 1 : ℕ) : ℤ) * (M : ℤ) := fun r ↦ by
    have hbn : 0 < b + ((r + b.natAbs + 1 : ℕ) : ℤ) := by omega
    have hmul : ((r + b.natAbs + 1 : ℕ) : ℤ) ≤ ((r + b.natAbs + 1 : ℕ) : ℤ) * (M : ℤ) :=
      le_mul_of_one_le_right (Int.natCast_nonneg _) (Int.ofNat_le.mpr hM_pos)
    linarith
  have hseq_pos : ∀ r : ℕ, 0 < seq r := fun r ↦ Int.lt_toNat.mpr (hpos_int r)
  have hseq_coe : ∀ r : ℕ, (seq r : ℤ) = b + ((r + b.natAbs + 1 : ℕ) : ℤ) * (M : ℤ) :=
    fun r ↦ Int.toNat_of_nonneg (hpos_int r).le
  have hseq_inj : Function.Injective seq := by
    intro r₁ r₂ hr
    have hz : (seq r₁ : ℤ) = (seq r₂ : ℤ) := Int.ofNat_inj.mpr hr
    rw [hseq_coe r₁, hseq_coe r₂] at hz
    have hM_ne : (M : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hM_pos.ne'
    have hmul_eq : ((r₁ + b.natAbs + 1 : ℕ) : ℤ) * (M : ℤ) =
        ((r₂ + b.natAbs + 1 : ℕ) : ℤ) * (M : ℤ) := add_left_cancel hz
    have hnat : r₁ + b.natAbs + 1 = r₂ + b.natAbs + 1 :=
      Int.ofNat.inj (mul_right_cancel₀ hM_ne hmul_eq)
    omega
  let X : Set ℚ := Set.range fun r : ℕ ↦ (seq r : ℚ)
  have hX_inf : X.Infinite :=
    Set.infinite_range_of_injective (Nat.cast_injective.comp hseq_inj)
  let B : Set ℚ := (Int.cast : ℤ → ℚ) '' A'
  have hB_fin : B.Finite := hA'.image Int.cast
  have hS_inf := infinite_pairwise_disjoint_linearFormTranslate hc hX_inf hB_fin
  by_contra hfin
  rw [Set.not_infinite] at hfin
  refine hS_inf ((hfin.image (Nat.cast : ℕ → ℚ)).subset ?_)
  intro q hq
  rcases hq with ⟨⟨r, rfl⟩, -, hdisj⟩
  refine ⟨seq r, ⟨hseq_pos r, fun p hp ↦ ?_, hdisj⟩, rfl⟩
  have hpFact : Fact p.Prime := ⟨hP₀ p hp⟩
  have hp_dvd_M : p ^ k ∣ M := Finset.dvd_prod_of_mem _ hp
  have hp_dvd : ((p ^ k : ℕ) : ℤ) ∣ ((r + b.natAbs + 1 : ℕ) : ℤ) * (M : ℤ) :=
    Int.natCast_dvd_natCast.mpr (dvd_mul_of_dvd_right hp_dvd_M _)
  have hdiff_eq : (seq r : ℚ) - (b : ℚ) =
      ((((r + b.natAbs + 1 : ℕ) : ℤ) * (M : ℤ) : ℤ) : ℚ) := by
    have hsub : (seq r : ℤ) - b = ((r + b.natAbs + 1 : ℕ) : ℤ) * (M : ℤ) := by
      rw [hseq_coe r]
      ring
    rw [← Int.cast_natCast (seq r), ← Int.cast_sub, hsub]
  have hnorm_le : padicNorm p ((seq r : ℚ) - (b : ℚ)) ≤ (p : ℚ) ^ (-k : ℤ) := by
    rw [hdiff_eq]
    exact padicNorm.dvd_iff_norm_le.mp hp_dvd
  have hpow_le : (p : ℚ) ^ (-k : ℤ) ≤ (2⁻¹ : ℚ) ^ k := by
    rw [zpow_neg, zpow_natCast, ← inv_pow]
    have hp_ge : (2 : ℚ) ≤ p := Nat.cast_le.mpr (hP₀ p hp).two_le
    exact pow_le_pow_left₀ (by positivity) (inv_anti₀ (by norm_num) hp_ge) k
  have hreal_le : (padicNorm p ((seq r : ℚ) - (b : ℚ)) : ℝ) ≤ (2⁻¹ : ℝ) ^ k := by
    have hq_le := Rat.cast_le (K := ℝ).mpr (hnorm_le.trans hpow_le)
    simpa only [Rat.cast_pow, Rat.cast_inv, Rat.cast_ofNat] using hq_le
  exact hreal_le.trans_lt hk

private lemma image_int_natCast_eq {n : ℕ} (a : ℕ → ℕ) :
    (Int.cast : ℤ → ℚ) '' (((Finset.range (n + 1)).image fun k ↦ (a k : ℤ)) : Set ℤ) =
      (((Finset.range (n + 1)).image fun k ↦ (a k : ℚ)) : Set ℚ) := by
  ext q
  simp only [Set.mem_image, Finset.mem_coe, Finset.mem_image, Finset.mem_range]
  refine ⟨?_, ?_⟩
  · rintro ⟨z, ⟨k, hk, rfl⟩, rfl⟩
    exact ⟨k, hk, Int.cast_natCast (a k)⟩
  · rintro ⟨k, hk, rfl⟩
    exact ⟨(a k : ℤ), ⟨k, hk, rfl⟩, Int.cast_natCast (a k)⟩

private def padicSidonInv {h : ℕ} (c : Fin h → ℚ) (ε : ℕ → ℝ) (p : ℕ → ℕ) (b : ℕ → ℤ)
    (n : ℕ) (a : ℕ → ℕ) : Prop :=
  (∀ k ≤ n, 0 < a k) ∧
  (∀ k < n, a k < a (k + 1)) ∧
  Set.IsLinearFormSidon c (((Finset.range (n + 1)).image fun k ↦ (a k : ℚ)) : Set ℚ) ∧
  (∀ k ≤ n, ∀ j ≤ k, (padicNorm (p j) ((a k : ℚ) - (b k : ℚ)) : ℝ) < ε k)

private noncomputable def padicSidonZero {h : ℕ} {c : Fin h → ℚ} (hc : Finset.HasPropertyN c)
    {ε : ℕ → ℝ} (hε : ∀ k, 0 < ε k) {p : ℕ → ℕ} (hp : ∀ k, (p k).Prime) (b : ℕ → ℤ) :
    {a : ℕ → ℕ // padicSidonInv c ε p b 0 a} :=
  let hinf := infinite_padic_pairwise_disjoint_linearFormTranslate hc {p 0}
    (fun q hq ↦ (Finset.mem_singleton.mp hq) ▸ hp 0) Set.finite_empty (b 0) (hε 0)
  let a₀ : ℕ := hinf.nonempty.some
  ⟨fun _ ↦ a₀, by
    obtain ⟨ha₀_pos, ha₀_padic, _⟩ := hinf.nonempty.some_mem
    refine ⟨fun _ _ ↦ ha₀_pos, fun _ hk ↦ (Nat.not_lt_zero _ hk).elim, ?_, ?_⟩
    · have hset : (((Finset.range 1).image fun _ : ℕ ↦ (a₀ : ℚ)) : Set ℚ) = {(a₀ : ℚ)} := by
        ext q
        simp
      rw [hset]
      exact Set.isLinearFormSidon_singleton c (a₀ : ℚ)
    · intro k hk j hj
      obtain rfl : k = 0 := Nat.le_zero.mp hk
      obtain rfl : j = 0 := Nat.le_zero.mp hj
      exact ha₀_padic (p 0) (Finset.mem_singleton_self (p 0))⟩

private noncomputable def padicSidonStep {h : ℕ} {c : Fin h → ℚ} (hc : Finset.HasPropertyN c)
    {ε : ℕ → ℝ} (hε : ∀ k, 0 < ε k) {p : ℕ → ℕ} (hp : ∀ k, (p k).Prime) (b : ℕ → ℤ)
    (n : ℕ) (prev : {a : ℕ → ℕ // padicSidonInv c ε p b n a}) :
    {a : ℕ → ℕ // padicSidonInv c ε p b (n + 1) a} :=
  let a := prev.1
  let P₀ : Finset ℕ := (Finset.range (n + 2)).image p
  let A' : Finset ℤ := (Finset.range (n + 1)).image fun k ↦ (a k : ℤ)
  let hinf := infinite_padic_pairwise_disjoint_linearFormTranslate hc P₀ (fun q hq ↦ by
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hq
    exact hp j) A'.finite_toSet (b (n + 1)) (hε (n + 1))
  let hnext := hinf.exists_gt (a n)
  let next : ℕ := hnext.choose
  let a' : ℕ → ℕ := Function.update a (n + 1) next
  ⟨a', by
    obtain ⟨ha_pos, ha_lt, ha_sid, ha_padic⟩ := prev.2
    obtain ⟨⟨hnext_pos, hnext_padic, hnext_disj⟩, hnext_gt⟩ := hnext.choose_spec
    have ha'_lt : ∀ k ≤ n, a' k = a k := fun k hk ↦
      Function.update_of_ne (Nat.ne_of_lt (Nat.lt_succ_of_le hk)) next a
    have ha'_succ : a' (n + 1) = next := Function.update_self (n + 1) next a
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro k hk
      rcases Nat.le_succ_iff.mp hk with hle | rfl
      · simpa [ha'_lt k hle] using ha_pos k hle
      · simpa [ha'_succ] using hnext_pos
    · intro k hk
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | hEq
      · rw [ha'_lt k hlt.le, ha'_lt (k + 1) hlt]
        exact ha_lt k hlt
      · rw [hEq, ha'_lt n le_rfl, ha'_succ]
        exact hnext_gt
    · have himg : (((Finset.range (n + 2)).image fun k ↦ (a' k : ℚ)) : Set ℚ) =
          insert (next : ℚ) (((Finset.range (n + 1)).image fun k ↦ (a k : ℚ)) : Set ℚ) := by
        rw [Finset.range_add_one, Finset.image_insert, Finset.coe_insert, ha'_succ]
        congr 1
        ext q
        simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_range]
        refine ⟨?_, ?_⟩
        · rintro ⟨k, hk, rfl⟩
          exact ⟨k, hk, by rw [ha'_lt k (Nat.le_of_lt_succ hk)]⟩
        · rintro ⟨k, hk, rfl⟩
          exact ⟨k, hk, by rw [ha'_lt k (Nat.le_of_lt_succ hk)]⟩
      rw [himg, ← image_int_natCast_eq a]
      rw [← image_int_natCast_eq a] at ha_sid
      exact Set.isLinearFormSidon_insert_of_pairwise_disjoint ha_sid hnext_disj
    · intro k hk j hj
      rcases Nat.le_succ_iff.mp hk with hle | rfl
      · rw [ha'_lt k hle]
        exact ha_padic k hle j hj
      · rw [ha'_succ]
        exact hnext_padic (p j)
          (Finset.mem_image_of_mem p (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))⟩

private noncomputable def padicSidonChain {h : ℕ} {c : Fin h → ℚ} (hc : Finset.HasPropertyN c)
    {ε : ℕ → ℝ} (hε : ∀ k, 0 < ε k) {p : ℕ → ℕ} (hp : ∀ k, (p k).Prime) (b : ℕ → ℤ) :
    (n : ℕ) → {a : ℕ → ℕ // padicSidonInv c ε p b n a}
  | 0 => padicSidonZero hc hε hp b
  | n + 1 => padicSidonStep hc hε hp b n (padicSidonChain hc hε hp b n)

private lemma padicSidonChain_eq_of_le {h : ℕ} {c : Fin h → ℚ} (hc : Finset.HasPropertyN c)
    {ε : ℕ → ℝ} (hε : ∀ k, 0 < ε k) {p : ℕ → ℕ} (hp : ∀ k, (p k).Prime) (b : ℕ → ℤ)
    {k n : ℕ} (hkn : k ≤ n) :
    (padicSidonChain hc hε hp b n).1 k = (padicSidonChain hc hε hp b k).1 k := by
  induction n with
  | zero =>
    obtain rfl : k = 0 := Nat.le_zero.mp hkn
    rfl
  | succ n ih =>
    rcases Nat.le_succ_iff.mp hkn with hle | rfl
    · have hne : k ≠ n + 1 := Nat.ne_of_lt (Nat.lt_succ_of_le hle)
      dsimp only [padicSidonChain, padicSidonStep]
      rw [Function.update_of_ne hne]
      exact ih hle
    · rfl

/-- Given a rational linear form `c` satisfying property $N$, a sequence of positive real numbers
`ε`, a sequence of primes `p`, and a sequence of integers `b`, there exists a strictly increasing
sequence `a : ℕ → ℕ` of positive integers such that `Set.range fun k ↦ (a k : ℚ)` is `c`-Sidon and
`padicNorm (p j) (a k - b k) < ε k` whenever `j ≤ k`. -/
theorem exists_strictMono_linearFormSidon_padic_lt {h : ℕ} {c : Fin h → ℚ}
    (hc : Finset.HasPropertyN c) {ε : ℕ → ℝ} (hε : ∀ k, 0 < ε k) {p : ℕ → ℕ}
    (hp : ∀ k, (p k).Prime) (b : ℕ → ℤ) :
    ∃ a : ℕ → ℕ, (∀ k, 0 < a k) ∧ StrictMono a ∧
      Set.IsLinearFormSidon c (Set.range fun k ↦ (a k : ℚ)) ∧
      ∀ k j, j ≤ k → (padicNorm (p j) ((a k : ℚ) - (b k : ℚ)) : ℝ) < ε k := by
  let a : ℕ → ℕ := fun k ↦ (padicSidonChain hc hε hp b k).1 k
  have ha_pos : ∀ k, 0 < a k := fun k ↦ (padicSidonChain hc hε hp b k).2.1 k le_rfl
  have ha_step : ∀ k, a k < a (k + 1) := by
    intro k
    have hk_eq : (padicSidonChain hc hε hp b (k + 1)).1 k = a k :=
      padicSidonChain_eq_of_le hc hε hp b (Nat.le_succ k)
    rw [← hk_eq]
    exact (padicSidonChain hc hε hp b (k + 1)).2.2.1 k (Nat.lt_succ_self k)
  have ha_mono : StrictMono a := strictMono_nat_of_lt_succ ha_step
  have ha_prefix_sid : ∀ N : ℕ,
      Set.IsLinearFormSidon c (((Finset.range (N + 1)).image fun k ↦ (a k : ℚ)) : Set ℚ) := by
    intro N
    have hsid := (padicSidonChain hc hε hp b N).2.2.2.1
    have hcongr : (((Finset.range (N + 1)).image fun k ↦ (a k : ℚ)) : Set ℚ) =
        (((Finset.range (N + 1)).image fun k ↦
          ((padicSidonChain hc hε hp b N).1 k : ℚ)) : Set ℚ) := by
      congr 1
      refine Finset.image_congr fun k hk ↦ ?_
      have hk_le : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [padicSidonChain_eq_of_le hc hε hp b hk_le]
    rwa [hcongr]
  have ha_sid : Set.IsLinearFormSidon c (Set.range fun k ↦ (a k : ℚ)) := by
    rw [Set.isLinearFormSidon_iff]
    intro u v hu hv huv
    choose nu hnu using hu
    choose nv hnv using hv
    let N : ℕ := (Finset.univ.sup nu) ⊔ (Finset.univ.sup nv)
    have huN : ∀ i, u i ∈ (((Finset.range (N + 1)).image fun k ↦ (a k : ℚ)) : Set ℚ) := by
      intro i
      rw [Finset.mem_coe, Finset.mem_image]
      have hle : nu i ≤ N := le_trans (Finset.le_sup (Finset.mem_univ i)) le_sup_left
      exact ⟨nu i, Finset.mem_range.mpr (Nat.lt_succ_of_le hle), hnu i⟩
    have hvN : ∀ i, v i ∈ (((Finset.range (N + 1)).image fun k ↦ (a k : ℚ)) : Set ℚ) := by
      intro i
      rw [Finset.mem_coe, Finset.mem_image]
      have hle : nv i ≤ N := le_trans (Finset.le_sup (Finset.mem_univ i)) le_sup_right
      exact ⟨nv i, Finset.mem_range.mpr (Nat.lt_succ_of_le hle), hnv i⟩
    exact (Set.isLinearFormSidon_iff.mp (ha_prefix_sid N)) huN hvN huv
  have ha_padic : ∀ k j, j ≤ k → (padicNorm (p j) ((a k : ℚ) - (b k : ℚ)) : ℝ) < ε k :=
    fun k j hj ↦ (padicSidonChain hc hε hp b k).2.2.2.2 k le_rfl j hj
  exact ⟨a, ha_pos, ha_mono, ha_sid, ha_padic⟩

/-- Given a rational linear form `c` satisfying property $N$ and any sequence of integers `b`,
there exists a strictly increasing sequence `a : ℕ → ℕ` of positive integers such that
`Set.range fun k ↦ (a k : ℚ)` is `c`-Sidon and `padicNorm p (a k - b k) → 0` as `k → ∞` for
every prime `p`. -/
theorem exists_strictMono_linearFormSidon_padic_tendsto {h : ℕ} {c : Fin h → ℚ}
    (hc : Finset.HasPropertyN c) (b : ℕ → ℤ) :
    ∃ a : ℕ → ℕ, (∀ k, 0 < a k) ∧ StrictMono a ∧
      Set.IsLinearFormSidon c (Set.range fun k ↦ (a k : ℚ)) ∧
      ∀ p : ℕ, p.Prime →
        Filter.Tendsto (fun k ↦ (padicNorm p ((a k : ℚ) - (b k : ℚ)) : ℝ))
          Filter.atTop (nhds 0) := by
  let pSeq : ℕ → ℕ := Nat.nth Nat.Prime
  have hpSeq : ∀ k, (pSeq k).Prime := fun k ↦
    Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime k
  let ε : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have hε : ∀ k, 0 < ε k := fun k ↦ by positivity
  obtain ⟨a, ha_pos, ha_mono, ha_sid, ha_lt⟩ :=
    exists_strictMono_linearFormSidon_padic_lt hc hε hpSeq b
  refine ⟨a, ha_pos, ha_mono, ha_sid, fun p hp ↦ ?_⟩
  have hp_mem : p ∈ Set.range pSeq := by
    rw [Nat.range_nth_of_infinite Nat.infinite_setOfPred_prime]
    exact hp
  obtain ⟨j, hj⟩ := hp_mem
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)) ?_ ?_
  · exact Filter.Eventually.of_forall fun k ↦ Rat.cast_nonneg.mpr (padicNorm.nonneg _)
  · refine Filter.eventually_atTop.mpr ⟨j, fun k hk ↦ ?_⟩
    have hlt := ha_lt k j hk
    rw [hj] at hlt
    exact hlt.le

/-- Non-vacuity witness: for `c = ![1, 2] : Fin 2 → ℚ` and `b k = k`, `c` satisfies property $N$
and admits a strictly increasing `c`-Sidon sequence of positive integers converging $p$-adically to
`b` for every prime `p`. -/
theorem exists_strictMono_linearFormSidon_padic_witness :
    let c : Fin 2 → ℚ := ![1, 2]
    let b : ℕ → ℤ := fun k ↦ (k : ℤ)
    Finset.HasPropertyN c ∧
      ∃ a : ℕ → ℕ, (∀ k, 0 < a k) ∧ StrictMono a ∧
        Set.IsLinearFormSidon c (Set.range fun k ↦ (a k : ℚ)) ∧
        ∀ p : ℕ, p.Prime →
          Filter.Tendsto (fun k ↦ (padicNorm p ((a k : ℚ) - (b k : ℚ)) : ℝ))
            Filter.atTop (nhds 0) := by
  intro c b
  have hc_eq : c = fun i : Fin 2 ↦ (2 : ℚ) ^ (i : ℕ) := by
    ext i
    fin_cases i <;> simp [c]
  have hc : Finset.HasPropertyN c := hc_eq ▸ hasPropertyN_two_pow 2
  exact ⟨hc, exists_strictMono_linearFormSidon_padic_tendsto hc b⟩

end Papers.arxiv_2101_01034
