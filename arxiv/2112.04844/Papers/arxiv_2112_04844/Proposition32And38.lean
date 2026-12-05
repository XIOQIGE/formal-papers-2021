module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lizhong Chu, Dancheng Lu, "The
   $a_0$-invariants of powers of a two-dimensional squarefree monomial ideal", arXiv:2112.04844,
   https://arxiv.org/abs/2112.04844, DOI: https://doi.org/10.1142/s0219498824500518. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_04844.ConcreteGraphs
public import Papers.arxiv_2112_04844.OneDimPowerIdeal

import Mathlib.Tactic.FinCases

/-!
# Proposition 3.2 and Proposition 3.8 Critical-Exponent Results

Formalizes Proposition 3.2 (`\label{3.1}`) and Proposition 3.8 (`\label{3n-3}`) of Chu–Lu
(`arXiv:2112.04844`), proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2112.04844».sum_le_three_mul_sub_one_of_isZeroCriticalExponent`,
  `Papers.«arxiv-2112.04844».four_le_cliqueNum_of_isZeroCriticalExponent_three_mul_sub_one`,
  `Papers.«arxiv-2112.04844».exists_isZeroCriticalExponent_three_mul_sub_one_of_four_le_cliqueNum`,
  `Papers.«arxiv-2112.04844».five_le_cliqueNum_of_isZeroCriticalExponent_five`,
  `Papers.«arxiv-2112.04844».exists_isZeroCriticalExponent_five_of_five_le_cliqueNum`,
  `Papers.«arxiv-2112.04844».not_isZeroCriticalExponent_top_fin_four_sq`: degree `3n - 1`
  upper bound, clique-number criteria for `n ≥ 3` and `n = 2`, and the `K_4` counterexample at
  `n = 2`.
* `exists_isZeroCriticalExponent_three_mul_sub_three_of_embedding_G6_or_G7`:
  degree `3n - 3` `0`-th critical exponent from induced `\mathbb{G}_6` or `\mathbb{G}_7`.

## Source correspondence

`main.tex` (`arXiv:2112.04844`, lines 641–660 and 725–789):
* Proposition 3.2 (`\label{3.1}`): `sum_le_three_mul_sub_one_of_isZeroCriticalExponent`,
  `four_le_cliqueNum_of_isZeroCriticalExponent_three_mul_sub_one`,
  `exists_isZeroCriticalExponent_three_mul_sub_one_of_four_le_cliqueNum`,
  `five_le_cliqueNum_of_isZeroCriticalExponent_five`,
  `exists_isZeroCriticalExponent_five_of_five_le_cliqueNum`,
  `not_isZeroCriticalExponent_top_fin_four_sq`.
* Proposition 3.8 (`\label{3n-3}`):
  `exists_isZeroCriticalExponent_three_mul_sub_three_of_embedding_G6_or_G7`.

## Formalization notes

Proposition 3.2(2) in `arXiv:2112.04844` omits the hypothesis `n ≥ 3` (at `n = 2`, the complete
graph `K_4` has `cliqueNum = 4` yet `I_{K_4}^2` admits no `0`-th critical exponent, whereas
`5 ≤ cliqueNum` is sharp for degree `5` at `n = 2`); see
`not_isZeroCriticalExponent_top_fin_four_sq`, `five_le_cliqueNum_of_isZeroCriticalExponent_five`,
and `exists_isZeroCriticalExponent_five_of_five_le_cliqueNum`.
-/

@[expose] public section

namespace Papers.arxiv_2112_04844

open MvPolynomial SimpleGraph

private lemma deg_add_local {V : Type*} (a b : V →₀ ℕ) :
    (a + b).sum (fun _ c ↦ c) = a.sum (fun _ c ↦ c) + b.sum (fun _ c ↦ c) :=
  Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)

private lemma deg_mono_local {V : Type*} {a b : V →₀ ℕ} (h : a ≤ b) :
    a.sum (fun _ c ↦ c) ≤ b.sum (fun _ c ↦ c) :=
  let ⟨_, hd⟩ := exists_add_of_le h; hd ▸ (deg_add_local _ _ ▸ Nat.le_add_right _ _)

section Proposition32

/-- **Proposition 3.2(1)**: Every `0`-th critical exponent `a` of
`(Δ.oneDimComplex.stanleyReisnerIdeal K) ^ n` has total degree at most `3 * n - 1`. -/
theorem sum_le_three_mul_sub_one_of_isZeroCriticalExponent {V K : Type*} [CommRing K] [IsReduced K]
    [Nontrivial K] {Δ : SimpleGraph V} {n : ℕ} {a : V →₀ ℕ}
    (ha : IsZeroCriticalExponent ((Δ.oneDimComplex.stanleyReisnerIdeal K) ^ n) a) :
    a.sum (fun _ c ↦ c) ≤ 3 * n - 1 := by
  have hI_sqf := isSquarefreeMonomialIdeal_oneDim (R := K) Δ
  have hna := ((isZeroCriticalExponent_iff (hI_sqf.isMonomialIdeal.pow n)).mp ha).1
  have hn_pos : 1 ≤ n := by
    by_contra h0; have hn0 : n = 0 := by omega
    subst hn0; exact hna (by rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top)
  by_contra hgt
  exact hna (monomial_mem_oneDimStanleyReisnerIdeal_pow_of_deg_ge Δ a n (by omega)
    fun v ↦ le_of_lt (lt_of_isZeroCriticalExponent_pow_of_isSquarefreeMonomialIdeal hI_sqf ha v))

private lemma isClique_support_of_isZeroCriticalExponent_three_mul_sub_one {V K : Type*}
    [CommRing K] [IsReduced K] [Nontrivial K] {Δ : SimpleGraph V} {n : ℕ} {a : V →₀ ℕ}
    (ha : IsZeroCriticalExponent ((Δ.oneDimComplex.stanleyReisnerIdeal K) ^ n) a)
    (hdeg : a.sum (fun _ c ↦ c) = 3 * n - 1) : Δ.IsClique (a.support : Set V) := by
  have hI_sqf := isSquarefreeMonomialIdeal_oneDim (R := K) Δ
  have hna := ((isZeroCriticalExponent_iff (hI_sqf.isMonomialIdeal.pow n)).mp ha).1
  have hlt : ∀ v, a v < n :=
    lt_of_isZeroCriticalExponent_pow_of_isSquarefreeMonomialIdeal hI_sqf ha
  have hn_pos : 1 ≤ n := by
    by_contra h0; have hn0 : n = 0 := by omega
    subst hn0; exact hna (by rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top)
  intro u hu v hv huv
  by_contra hnadj
  let e : V →₀ ℕ := Finsupp.single u 1 + Finsupp.single v 1
  have he_le : e ≤ a := pair_le_of_one_le huv
    (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hu))
    (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hv))
  let b : V →₀ ℕ := a - e
  have ha_eq : a = b + e := (tsub_add_cancel_of_le he_le).symm
  have hedeg : e.sum (fun _ c ↦ c) = 2 := by
    simp [e, deg_add_local, Finsupp.sum_single_index]
  have hbdeg : 3 * (n - 1) ≤ b.sum (fun _ c ↦ c) := by
    have h := congrArg (fun f : V →₀ ℕ ↦ f.sum (fun _ c ↦ c)) ha_eq
    rw [deg_add_local, hedeg, hdeg] at h; omega
  have hbmax : ∀ w, b w ≤ n - 1 := fun w ↦ by
    have := hlt w; have : b w ≤ a w := (tsub_le_self : b ≤ a) w; omega
  have hbmem := monomial_mem_oneDimStanleyReisnerIdeal_pow_of_deg_ge (R := K) Δ b (n - 1)
    hbdeg hbmax
  have hemem := monomial_single_add_single_mem_oneDim (R := K) huv hnadj
  have hmul : monomial a (1 : K) ∈ (Δ.oneDimComplex.stanleyReisnerIdeal K) ^ n := by
    rw [show n = (n - 1) + 1 by omega, pow_succ, ha_eq,
      show monomial (b + e) (1 : K) = monomial b 1 * monomial e 1 by
        rw [monomial_mul_monomial, mul_one]]
    exact Ideal.mul_mem_mul hbmem hemem
  exact hna hmul

/-- **Proposition 3.2(2), necessity**: a `0`-th critical exponent of degree `3 * n - 1` for
`(Δ.oneDimComplex.stanleyReisnerIdeal K) ^ n` forces `4 ≤ Δ.cliqueNum`. -/
theorem four_le_cliqueNum_of_isZeroCriticalExponent_three_mul_sub_one {V K : Type*} [Finite V]
    [CommRing K] [IsReduced K] [Nontrivial K] {Δ : SimpleGraph V} {n : ℕ} {a : V →₀ ℕ}
    (ha : IsZeroCriticalExponent ((Δ.oneDimComplex.stanleyReisnerIdeal K) ^ n) a)
    (hdeg : a.sum (fun _ c ↦ c) = 3 * n - 1) : 4 ≤ Δ.cliqueNum := by
  have hI_sqf := isSquarefreeMonomialIdeal_oneDim (R := K) Δ
  have hna := ((isZeroCriticalExponent_iff (hI_sqf.isMonomialIdeal.pow n)).mp ha).1
  have hn_pos : 1 ≤ n := by
    by_contra h0; have hn0 : n = 0 := by omega
    subst hn0; exact hna (by rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top)
  have hcl := isClique_support_of_isZeroCriticalExponent_three_mul_sub_one ha hdeg
  have hsum_le : 3 * n - 1 ≤ a.support.card * (n - 1) := by
    rw [← hdeg, Finsupp.sum]
    calc ∑ v ∈ a.support, a v ≤ ∑ _v ∈ a.support, (n - 1) :=
          Finset.sum_le_sum fun v _ ↦ by
            have := lt_of_isZeroCriticalExponent_pow_of_isSquarefreeMonomialIdeal hI_sqf ha v
            omega
      _ = a.support.card * (n - 1) := by simp
  have h4 : 4 ≤ a.support.card := by
    by_contra hlt
    have hmul : a.support.card * (n - 1) ≤ 3 * (n - 1) := Nat.mul_le_mul_right _ (by omega)
    omega
  exact h4.trans hcl.card_le_cliqueNum

/-- **Sharp `n = 2` necessity**: a `0`-th critical exponent of degree `5` for
`(Δ.oneDimComplex.stanleyReisnerIdeal K) ^ 2` forces `5 ≤ Δ.cliqueNum`. -/
theorem five_le_cliqueNum_of_isZeroCriticalExponent_five {V K : Type*} [Finite V] [CommRing K]
    [IsReduced K] [Nontrivial K] {Δ : SimpleGraph V} {a : V →₀ ℕ}
    (ha : IsZeroCriticalExponent ((Δ.oneDimComplex.stanleyReisnerIdeal K) ^ 2) a)
    (hdeg : a.sum (fun _ c ↦ c) = 5) : 5 ≤ Δ.cliqueNum := by
  have hI_sqf := isSquarefreeMonomialIdeal_oneDim (R := K) Δ
  have hcl := isClique_support_of_isZeroCriticalExponent_three_mul_sub_one ha
    (by omega : a.sum (fun _ c ↦ c) = 3 * 2 - 1)
  have h5 : 5 ≤ a.support.card := by
    rw [← hdeg, Finsupp.sum]
    calc ∑ v ∈ a.support, a v ≤ ∑ _v ∈ a.support, 1 :=
          Finset.sum_le_sum fun v _ ↦ by
            have := lt_of_isZeroCriticalExponent_pow_of_isSquarefreeMonomialIdeal hI_sqf ha v
            omega
      _ = a.support.card := by simp
  exact h5.trans hcl.card_le_cliqueNum

/-- **Proposition 3.2(2), sufficiency (`n ≥ 3`)**: if `4 ≤ Δ.cliqueNum` and `3 ≤ n`, then
`(Δ.oneDimComplex.stanleyReisnerIdeal K) ^ n` admits a `0`-th critical exponent of degree
`3 * n - 1` (`x_1^{n-1} x_2^{n-1} x_3^{n-1} x_4^2` on a `4`-clique). -/
theorem exists_isZeroCriticalExponent_three_mul_sub_one_of_four_le_cliqueNum {V K : Type*}
    [CommRing K] [IsReduced K] [Nontrivial K] {Δ : SimpleGraph V}
    (hcl : 4 ≤ Δ.cliqueNum) {n : ℕ} (hn : 3 ≤ n) :
    ∃ a : V →₀ ℕ,
      IsZeroCriticalExponent ((Δ.oneDimComplex.stanleyReisnerIdeal K) ^ n) a ∧
        a.sum (fun _ c ↦ c) = 3 * n - 1 := by
  classical
  obtain ⟨S, hS⟩ := Δ.exists_isNClique_cliqueNum
  obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq (hS.2.symm ▸ hcl)
  have hTcl : Δ.IsClique (T : Set V) := hS.1.subset (Finset.coe_subset.mpr hTS)
  obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
  obtain ⟨v₁, v₂, v₃, h12, h13, h23, hTerase⟩ :=
    Finset.card_eq_three.mp (by rw [Finset.card_erase_of_mem hv₀, hTcard])
  have hv₁' : v₁ ∈ T.erase v₀ := by rw [hTerase]; simp
  have hv₂' : v₂ ∈ T.erase v₀ := by rw [hTerase]; simp
  have hv₃' : v₃ ∈ T.erase v₀ := by rw [hTerase]; simp
  have hv₁ : v₁ ∈ T := Finset.mem_of_mem_erase hv₁'
  have hv₂ : v₂ ∈ T := Finset.mem_of_mem_erase hv₂'
  have hv₃ : v₃ ∈ T := Finset.mem_of_mem_erase hv₃'
  have h01 : v₀ ≠ v₁ := (Finset.ne_of_mem_erase hv₁').symm
  have h02 : v₀ ≠ v₂ := (Finset.ne_of_mem_erase hv₂').symm
  have h03 : v₀ ≠ v₃ := (Finset.ne_of_mem_erase hv₃').symm
  let a : V →₀ ℕ := Finsupp.single v₀ (n - 1) + Finsupp.single v₁ (n - 1) +
    Finsupp.single v₂ (n - 1) + Finsupp.single v₃ 2
  have hadeg : a.sum (fun _ c ↦ c) = 3 * n - 1 := by
    simp only [a, deg_add_local, Finsupp.sum_single_index]; omega
  refine ⟨a, (isZeroCriticalExponent_iff ((isMonomialIdeal_oneDim Δ).pow n)).mpr
    ⟨fun ha_mem ↦ ?_, fun j ↦ ⟨1, ?_⟩⟩, hadeg⟩
  · obtain ⟨l, hlen, hmin, hle⟩ :=
      (monomial_mem_pow_iff_exists_list_minimal (isMonomialIdeal_oneDim Δ)).mp ha_mem
    have hdeg3 : ∀ m ∈ l, 3 ≤ m.sum (fun _ c ↦ c) := fun m hm ↦ by
      have hmle : m ≤ a := (mem_list_le_sum hm).trans hle
      rcases mem_minimalMonomialExponents_oneDim_iff.mp (hmin m hm) with
          ⟨x, y, hxy, hnadj, rfl⟩ | ⟨x, y, z, hxy, hyz, hxz, rfl⟩
      · exfalso
        have hmemT : ∀ w, 1 ≤ (Finsupp.single x 1 + Finsupp.single y 1 : V →₀ ℕ) w → w ∈ T := by
          intro w hw; have haw : 1 ≤ a w := hw.trans (hmle w); by_contra hwT
          have hne0 : w ≠ v₀ := fun h ↦ hwT (h ▸ hv₀)
          have hne1 : w ≠ v₁ := fun h ↦ hwT (h ▸ hv₁)
          have hne2 : w ≠ v₂ := fun h ↦ hwT (h ▸ hv₂)
          have hne3 : w ≠ v₃ := fun h ↦ hwT (h ▸ hv₃)
          simp [a, Finsupp.single_eq_of_ne hne0, Finsupp.single_eq_of_ne hne1,
            Finsupp.single_eq_of_ne hne2, Finsupp.single_eq_of_ne hne3] at haw
        exact hnadj (hTcl (hmemT x (by simp)) (hmemT y (by simp)) hxy)
      · simp [deg_add_local, Finsupp.sum_single_index]
    have hbound :=
      (list_weighted_sum_ge (fun f : V →₀ ℕ ↦ f.sum fun _ c ↦ c) deg_add_local 3 l hdeg3).trans
        (deg_mono_local hle)
    rw [hlen, hadeg] at hbound; omega
  · by_cases hj : j = v₀ ∨ j = v₁ ∨ j = v₂
    · have hcase : ∀ p q r : V, p ≠ q → p ≠ r → q ≠ r → p ≠ v₃ → q ≠ v₃ → r ≠ v₃ →
          a = Finsupp.single p (n - 1) + Finsupp.single q (n - 1) +
            Finsupp.single r (n - 1) + Finsupp.single v₃ 2 →
          monomial (a + Finsupp.single p 1) (1 : K) ∈
            (Δ.oneDimComplex.stanleyReisnerIdeal K) ^ n := by
        intro p q r hpq hpr hqr hp3 hq3 hr3 haeq
        let t1 : V →₀ ℕ := Finsupp.single p 1 + Finsupp.single q 1 + Finsupp.single v₃ 1
        let t2 : V →₀ ℕ := Finsupp.single p 1 + Finsupp.single r 1 + Finsupp.single v₃ 1
        let t3 : V →₀ ℕ := Finsupp.single p 1 + Finsupp.single q 1 + Finsupp.single r 1
        let l : List (V →₀ ℕ) := t1 :: t2 :: List.replicate (n - 2) t3
        have hlen : l.length = n := by simp [l]; omega
        have hmem : ∀ m ∈ l, monomial m (1 : K) ∈ Δ.oneDimComplex.stanleyReisnerIdeal K := by
          intro m hm; simp only [l, List.mem_cons, List.mem_replicate] at hm
          rcases hm with rfl | rfl | ⟨_, rfl⟩
          · exact monomial_triple_mem_oneDim Δ hpq hp3 hq3
          · exact monomial_triple_mem_oneDim Δ hpr hp3 hr3
          · exact monomial_triple_mem_oneDim Δ hpq hpr hqr
        have h4 := list_replicate_sum_triple (n - 2) p q r
        have hsum_eq : l.sum = a + Finsupp.single p 1 := by
          have hs : ∀ (x : V) {u v w : ℕ}, u + v = w →
              Finsupp.single x u + Finsupp.single x v = Finsupp.single x w := fun x {u v w} h ↦ by
            rw [← Finsupp.single_add, h]
          have hp2 : Finsupp.single p (n - 1) =
              Finsupp.single p (n - 2) + Finsupp.single p 1 :=
            (hs p (show (n - 2) + 1 = n - 1 by omega)).symm
          have hq2 : Finsupp.single q (n - 1) =
              Finsupp.single q (n - 2) + Finsupp.single q 1 :=
            (hs q (show (n - 2) + 1 = n - 1 by omega)).symm
          have hr2 : Finsupp.single r (n - 1) =
              Finsupp.single r (n - 2) + Finsupp.single r 1 :=
            (hs r (show (n - 2) + 1 = n - 1 by omega)).symm
          have hv32 : Finsupp.single v₃ 2 = Finsupp.single v₃ 1 + Finsupp.single v₃ 1 :=
            (hs v₃ (show 1 + 1 = 2 by rfl)).symm
          simp only [l, List.sum_cons, t1, t2, t3]
          rw [h4, haeq, hp2, hq2, hr2, hv32]
          ac_rfl
        rw [← hsum_eq, ← hlen]; exact monomial_list_sum_mem_pow l hmem
      rcases hj with hj | hj | hj <;> rw [hj]
      · exact hcase v₀ v₁ v₂ h01 h02 h12 h03 h13 h23 rfl
      · exact hcase v₁ v₀ v₂ h01.symm h12 h02 h13 h03 h23 (by simp only [a]; ac_rfl)
      · exact hcase v₂ v₀ v₁ h02.symm h12.symm h01 h23 h03 h13 (by simp only [a]; ac_rfl)
    · push Not at hj
      refine monomial_mem_oneDimStanleyReisnerIdeal_pow_of_deg_ge Δ (a + Finsupp.single j 1) n
        (by rw [deg_add_local, hadeg, Finsupp.sum_single_index rfl]; omega) fun z ↦ ?_
      simp only [a, Finsupp.add_apply]
      have hle_single : ∀ (x : V) (c : ℕ), (Finsupp.single x c : V →₀ ℕ) z ≤ c := fun x c ↦ by
        by_cases h : z = x
        · subst h; simp
        · simp [Finsupp.single_eq_of_ne h]
      by_cases hz0 : z = v₀
      · subst hz0
        simp only [Finsupp.single_eq_same, Finsupp.single_eq_of_ne h01,
          Finsupp.single_eq_of_ne h02, Finsupp.single_eq_of_ne h03,
          Finsupp.single_eq_of_ne (Ne.symm hj.1)]; omega
      · by_cases hz1 : z = v₁
        · subst hz1
          simp only [Finsupp.single_eq_same, Finsupp.single_eq_of_ne h01.symm,
            Finsupp.single_eq_of_ne h12, Finsupp.single_eq_of_ne h13,
            Finsupp.single_eq_of_ne (Ne.symm hj.2.1)]; omega
        · by_cases hz2 : z = v₂
          · subst hz2
            simp only [Finsupp.single_eq_same, Finsupp.single_eq_of_ne h02.symm,
              Finsupp.single_eq_of_ne h12.symm, Finsupp.single_eq_of_ne h23,
              Finsupp.single_eq_of_ne (Ne.symm hj.2.2)]; omega
          · have h3 := hle_single v₃ 2
            have hj1 := hle_single j 1
            simp only [Finsupp.single_eq_of_ne hz0, Finsupp.single_eq_of_ne hz1,
              Finsupp.single_eq_of_ne hz2]; omega

/-- **Sharp `n = 2` sufficiency**: if `5 ≤ Δ.cliqueNum`, then
`(Δ.oneDimComplex.stanleyReisnerIdeal K) ^ 2` admits a `0`-th critical exponent of degree `5`
(`x_1 x_2 x_3 x_4 x_5` on a `5`-clique). -/
theorem exists_isZeroCriticalExponent_five_of_five_le_cliqueNum {V K : Type*}
    [CommRing K] [IsReduced K] [Nontrivial K] {Δ : SimpleGraph V} (hcl : 5 ≤ Δ.cliqueNum) :
    ∃ a : V →₀ ℕ,
      IsZeroCriticalExponent ((Δ.oneDimComplex.stanleyReisnerIdeal K) ^ 2) a ∧
        a.sum (fun _ c ↦ c) = 5 := by
  classical
  obtain ⟨S, hS⟩ := Δ.exists_isNClique_cliqueNum
  obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq (hS.2.symm ▸ hcl)
  have hTcl : Δ.IsClique (T : Set V) := hS.1.subset (Finset.coe_subset.mpr hTS)
  let a : V →₀ ℕ := T.sum fun v ↦ Finsupp.single v 1
  have ha_apply : ∀ z : V, a z = if z ∈ T then 1 else 0 := fun z ↦ by
    rw [show a z = ∑ v ∈ T, (Finsupp.single v 1 : V →₀ ℕ) z from
      map_sum (Finsupp.lapply z : (V →₀ ℕ) →ₗ[ℕ] ℕ) _ T]
    split_ifs with hz
    · rw [Finset.sum_eq_single z (fun _ _ h ↦ Finsupp.single_eq_of_ne h.symm)
        (fun h ↦ absurd hz h), Finsupp.single_eq_same]
    · exact Finset.sum_eq_zero fun _ hv ↦ Finsupp.single_eq_of_ne (fun h : z = _ ↦ hz (h ▸ hv))
  have hadeg : a.sum (fun _ c ↦ c) = 5 := by
    have hsupp : a.support = T := Finset.ext fun z ↦ by
      rw [Finsupp.mem_support_iff, ha_apply]; split_ifs with hz <;> simp [hz]
    rw [Finsupp.sum, hsupp]
    calc ∑ z ∈ T, a z = ∑ _z ∈ T, 1 := Finset.sum_congr rfl fun _ hz ↦ by
          rw [ha_apply, ite_eq_left_iff.mpr fun h ↦ (h hz).elim]
      _ = 5 := by simp [hTcard]
  refine ⟨a, (isZeroCriticalExponent_iff ((isMonomialIdeal_oneDim Δ).pow 2)).mpr
    ⟨fun ha_mem ↦ ?_, fun j ↦ ⟨1, ?_⟩⟩, hadeg⟩
  · obtain ⟨l, hlen, hmin, hle⟩ :=
      (monomial_mem_pow_iff_exists_list_minimal (isMonomialIdeal_oneDim Δ)).mp ha_mem
    have hdeg3 : ∀ m ∈ l, 3 ≤ m.sum (fun _ c ↦ c) := fun m hm ↦ by
      have hmle : m ≤ a := (mem_list_le_sum hm).trans hle
      rcases mem_minimalMonomialExponents_oneDim_iff.mp (hmin m hm) with
          ⟨x, y, hxy, hnadj, rfl⟩ | ⟨x, y, z, hxy, hyz, hxz, rfl⟩
      · exfalso
        have hmemT : ∀ w, 1 ≤ (Finsupp.single x 1 + Finsupp.single y 1 : V →₀ ℕ) w → w ∈ T := by
          intro w hw; have := hw.trans (hmle w); rw [ha_apply] at this; split_ifs at this <;> omega
        exact hnadj (hTcl (hmemT x (by simp)) (hmemT y (by simp)) hxy)
      · simp [deg_add_local, Finsupp.sum_single_index]
    have hbound :=
      (list_weighted_sum_ge (fun f : V →₀ ℕ ↦ f.sum fun _ c ↦ c) deg_add_local 3 l hdeg3).trans
        (deg_mono_local hle)
    rw [hlen, hadeg] at hbound; omega
  · refine monomial_mem_oneDimStanleyReisnerIdeal_pow_of_deg_ge Δ (a + Finsupp.single j 1) 2
      (by rw [deg_add_local, hadeg, Finsupp.sum_single_index rfl]) fun z ↦ ?_
    rw [Finsupp.add_apply, ha_apply]; by_cases h : z = j
    · subst h; rw [Finsupp.single_eq_same]; split_ifs <;> omega
    · rw [Finsupp.single_eq_of_ne h]; split_ifs <;> omega

/-- **Counterexample to Proposition 3.2(2) at `n = 2`**: on the complete graph `K_4 = ⊤` on `Fin 4`
(which has `cliqueNum = 4`), `I_{K_4}^2` admits no `0`-th critical exponent at all. -/
theorem not_isZeroCriticalExponent_top_fin_four_sq {K : Type*} [CommRing K] [IsReduced K]
    [Nontrivial K] (a : Fin 4 →₀ ℕ) :
    ¬ IsZeroCriticalExponent
        (((⊤ : SimpleGraph (Fin 4)).oneDimComplex.stanleyReisnerIdeal K) ^ 2) a := by
  intro ha
  have hI_sqf := isSquarefreeMonomialIdeal_oneDim (R := K) (⊤ : SimpleGraph (Fin 4))
  have ha1 : ∀ v : Fin 4, a v ≤ 1 := fun v ↦
    Nat.lt_succ_iff.mp (lt_of_isZeroCriticalExponent_pow_of_isSquarefreeMonomialIdeal hI_sqf ha v)
  obtain ⟨k, hk⟩ := ((isZeroCriticalExponent_iff (hI_sqf.isMonomialIdeal.pow 2)).mp ha).2 0
  obtain ⟨l, hlen, hmin, hle⟩ :=
    (monomial_mem_pow_iff_exists_list_minimal hI_sqf.isMonomialIdeal).mp hk
  have hgen : ∀ m ∈ l, m.sum (fun _ c ↦ c) = 3 ∧ m 0 ≤ 1 := fun m hm ↦ by
    rcases mem_minimalMonomialExponents_oneDim_iff.mp (hmin m hm) with
        ⟨u, v, huv, hnadj, rfl⟩ | ⟨u, v, w, huv, hvw, huw, rfl⟩
    · exact (hnadj huv).elim
    · refine ⟨by simp [deg_add_local, Finsupp.sum_single_index], ?_⟩
      simp only [Finsupp.add_apply, Finsupp.single_apply]
      have := huv.ne; have := hvw.ne; have := huw.ne
      split_ifs <;> omega
  rcases l with _ | ⟨m₁, _ | ⟨m₂, _ | _⟩⟩ <;> simp at hlen
  obtain ⟨hd1, h01⟩ := hgen m₁ (by simp)
  obtain ⟨hd2, h02⟩ := hgen m₂ (by simp)
  have hsum_deg : (m₁ + m₂).sum (fun _ c ↦ c) = 6 := by rw [deg_add_local, hd1, hd2]
  have hsum_fin : (m₁ + m₂).sum (fun _ c ↦ c) =
      (m₁ + m₂) 0 + (m₁ + m₂) 1 + (m₁ + m₂) 2 + (m₁ + m₂) 3 := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_four]
  have hle' : ∀ z : Fin 4, (m₁ + m₂) z ≤ (a + Finsupp.single (0 : Fin 4) k) z := fun z ↦ by
    simpa [List.sum_cons, add_zero] using hle z
  have hne : ∀ z : Fin 4, z ≠ 0 → (m₁ + m₂) z ≤ 1 := fun z hz ↦ by
    have h1 := hle' z; have h2 := ha1 z
    simp only [Finsupp.add_apply, Finsupp.single_apply] at h1
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h.symm hz, add_zero] at h1
    rw [Finsupp.add_apply]
    omega
  have h1 := hne 1 (by decide); have h2 := hne 2 (by decide); have h3 := hne 3 (by decide)
  have h0 : (m₁ + m₂) 0 ≤ 2 := by rw [Finsupp.add_apply]; omega
  omega

end Proposition32

section Proposition38

private lemma exists_isZeroCriticalExponent_three_mul_sub_three_of_five {V K : Type*} [CommRing K]
    [IsReduced K] [Nontrivial K] {Δ : SimpleGraph V} {n : ℕ} (hn : 3 ≤ n)
    {v₀ v₁ v₂ v₃ v₄ : V} (h01 : Δ.Adj v₀ v₁) (h12 : Δ.Adj v₁ v₂) (h02 : Δ.Adj v₀ v₂)
    (h03 : v₀ ≠ v₃) (h13 : v₁ ≠ v₃) (h23 : v₂ ≠ v₃) (h04 : v₀ ≠ v₄) (h14 : v₁ ≠ v₄)
    (h24 : v₂ ≠ v₄) (h34 : v₃ ≠ v₄) (hn03 : ¬ Δ.Adj v₀ v₃) (hn13 : ¬ Δ.Adj v₁ v₃)
    (hn14 : ¬ Δ.Adj v₁ v₄) (hn24 : ¬ Δ.Adj v₂ v₄) :
    ∃ a : V →₀ ℕ,
      IsZeroCriticalExponent ((Δ.oneDimComplex.stanleyReisnerIdeal K) ^ n) a ∧
        a.sum (fun _ c ↦ c) = 3 * n - 3 := by
  classical
  let a : V →₀ ℕ := Finsupp.single v₀ (n - 2) + Finsupp.single v₁ (n - 1) +
    Finsupp.single v₂ (n - 2) + Finsupp.single v₃ 1 + Finsupp.single v₄ 1
  have hadeg : a.sum (fun _ c ↦ c) = 3 * n - 3 := by
    simp only [a, deg_add_local, Finsupp.sum_single_index]; omega
  refine ⟨a, (isZeroCriticalExponent_iff ((isMonomialIdeal_oneDim Δ).pow n)).mpr
    ⟨fun ha_mem ↦ ?_, fun j ↦ ⟨1, ?_⟩⟩, hadeg⟩
  · obtain ⟨l, hlen, hmin, hle⟩ :=
      (monomial_mem_pow_iff_exists_list_minimal (isMonomialIdeal_oneDim Δ)).mp ha_mem
    let w : (V →₀ ℕ) → ℕ := fun g ↦ g.sum (fun _ c ↦ c) + g v₃ + g v₄
    have hw_add : ∀ g₁ g₂, w (g₁ + g₂) = w g₁ + w g₂ := fun g₁ g₂ ↦ by
      simp only [w, deg_add_local, Finsupp.add_apply]; omega
    have hw3 : ∀ m ∈ l, 3 ≤ w m := fun m hm ↦ by
      have hmle : m ≤ a := (mem_list_le_sum hm).trans hle
      rcases mem_minimalMonomialExponents_oneDim_iff.mp (hmin m hm) with
          ⟨x, y, hxy, hnadj, rfl⟩ | ⟨x, y, z, _, _, _, rfl⟩
      · have hdeg2 : (Finsupp.single x 1 + Finsupp.single y 1 : V →₀ ℕ).sum (fun _ c ↦ c) = 2 := by
          simp [deg_add_local, Finsupp.sum_single_index]
        have hmem5 : ∀ u, 1 ≤ (Finsupp.single x 1 + Finsupp.single y 1 : V →₀ ℕ) u →
            u = v₀ ∨ u = v₁ ∨ u = v₂ ∨ u = v₃ ∨ u = v₄ := fun u hu ↦ by
          have hau : 1 ≤ a u := hu.trans (hmle u)
          by_contra hnot; push Not at hnot
          simp [a, Finsupp.single_eq_of_ne hnot.1, Finsupp.single_eq_of_ne hnot.2.1,
            Finsupp.single_eq_of_ne hnot.2.2.1, Finsupp.single_eq_of_ne hnot.2.2.2.1,
            Finsupp.single_eq_of_ne hnot.2.2.2.2] at hau
        have h34_pos : 1 ≤ (Finsupp.single x 1 + Finsupp.single y 1 : V →₀ ℕ) v₃ +
            (Finsupp.single x 1 + Finsupp.single y 1 : V →₀ ℕ) v₄ := by
          rcases hmem5 x (by simp) with rfl | rfl | rfl | rfl | rfl <;>
            rcases hmem5 y (by simp) with rfl | rfl | rfl | rfl | rfl
          all_goals first
            | exact (hxy rfl).elim
            | exact (hnadj h01).elim | exact (hnadj h01.symm).elim
            | exact (hnadj h02).elim | exact (hnadj h02.symm).elim
            | exact (hnadj h12).elim | exact (hnadj h12.symm).elim
            | (simp only [Finsupp.add_apply, Finsupp.single_eq_same]; omega)
        dsimp only [w]; omega
      · dsimp only [w]; simp only [deg_add_local, Finsupp.sum_single_index]; omega
    have hwa : w a = 3 * n - 1 := by
      dsimp only [w]; rw [hadeg]
      simp only [a, Finsupp.add_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne h03.symm, Finsupp.single_eq_of_ne h13.symm,
        Finsupp.single_eq_of_ne h23.symm, Finsupp.single_eq_of_ne h34,
        Finsupp.single_eq_of_ne h04.symm, Finsupp.single_eq_of_ne h14.symm,
        Finsupp.single_eq_of_ne h24.symm, Finsupp.single_eq_of_ne h34.symm]; omega
    have hbound := (list_weighted_sum_ge w hw_add 3 l hw3).trans
      (Nat.add_le_add (Nat.add_le_add (deg_mono_local hle) (hle v₃)) (hle v₄))
    rw [hlen] at hbound; dsimp only [w] at hwa; omega
  · let t012 : V →₀ ℕ := Finsupp.single v₀ 1 + Finsupp.single v₁ 1 + Finsupp.single v₂ 1
    let e03 : V →₀ ℕ := Finsupp.single v₀ 1 + Finsupp.single v₃ 1
    let e13 : V →₀ ℕ := Finsupp.single v₁ 1 + Finsupp.single v₃ 1
    let e14 : V →₀ ℕ := Finsupp.single v₁ 1 + Finsupp.single v₄ 1
    let e24 : V →₀ ℕ := Finsupp.single v₂ 1 + Finsupp.single v₄ 1
    have ht012 : monomial t012 (1 : K) ∈ Δ.oneDimComplex.stanleyReisnerIdeal K :=
      monomial_triple_mem_oneDim Δ h01.ne h02.ne h12.ne
    have he03 : monomial e03 (1 : K) ∈ Δ.oneDimComplex.stanleyReisnerIdeal K :=
      monomial_single_add_single_mem_oneDim h03 hn03
    have he13 : monomial e13 (1 : K) ∈ Δ.oneDimComplex.stanleyReisnerIdeal K :=
      monomial_single_add_single_mem_oneDim h13 hn13
    have he14 : monomial e14 (1 : K) ∈ Δ.oneDimComplex.stanleyReisnerIdeal K :=
      monomial_single_add_single_mem_oneDim h14 hn14
    have he24 : monomial e24 (1 : K) ∈ Δ.oneDimComplex.stanleyReisnerIdeal K :=
      monomial_single_add_single_mem_oneDim h24 hn24
    have hcheck2 : ∀ (j' : V) (g₁ g₂ : V →₀ ℕ),
        monomial g₁ (1 : K) ∈ Δ.oneDimComplex.stanleyReisnerIdeal K →
        monomial g₂ (1 : K) ∈ Δ.oneDimComplex.stanleyReisnerIdeal K →
        (∀ z : V, g₁ z + g₂ z + (n - 2) * t012 z ≤ a z + (Finsupp.single j' 1 : V →₀ ℕ) z) →
        monomial (a + Finsupp.single j' 1) (1 : K) ∈
          (Δ.oneDimComplex.stanleyReisnerIdeal K) ^ n := fun j' g₁ g₂ hg₁ hg₂ hle ↦ by
      let l : List (V →₀ ℕ) := g₁ :: g₂ :: List.replicate (n - 2) t012
      refine monomial_one_mem_of_le (α := l.sum) (fun z ↦ ?_)
        ((show l.length = n by simp [l]; omega) ▸ monomial_list_sum_mem_pow l fun m hm ↦ ?_)
      · simp only [l, List.sum_cons, Finsupp.add_apply, list_sum_replicate_apply]
        have hle' := hle z
        omega
      · simp only [l, List.mem_cons, List.mem_replicate] at hm
        rcases hm with rfl | rfl | ⟨_, rfl⟩ <;> assumption
    have hcheck3 : ∀ (j' : V) (g₁ g₂ g₃ : V →₀ ℕ),
        monomial g₁ (1 : K) ∈ Δ.oneDimComplex.stanleyReisnerIdeal K →
        monomial g₂ (1 : K) ∈ Δ.oneDimComplex.stanleyReisnerIdeal K →
        monomial g₃ (1 : K) ∈ Δ.oneDimComplex.stanleyReisnerIdeal K →
        (∀ z : V, g₁ z + g₂ z + g₃ z + (n - 3) * t012 z ≤
          a z + (Finsupp.single j' 1 : V →₀ ℕ) z) →
        monomial (a + Finsupp.single j' 1) (1 : K) ∈
          (Δ.oneDimComplex.stanleyReisnerIdeal K) ^ n := fun j' g₁ g₂ g₃ hg₁ hg₂ hg₃ hle ↦ by
      let l : List (V →₀ ℕ) := g₁ :: g₂ :: g₃ :: List.replicate (n - 3) t012
      refine monomial_one_mem_of_le (α := l.sum) (fun z ↦ ?_)
        ((show l.length = n by simp [l]; omega) ▸ monomial_list_sum_mem_pow l fun m hm ↦ ?_)
      · simp only [l, List.sum_cons, Finsupp.add_apply, list_sum_replicate_apply]
        have hle' := hle z
        omega
      · simp only [l, List.mem_cons, List.mem_replicate] at hm
        rcases hm with rfl | rfl | rfl | ⟨_, rfl⟩ <;> assumption
    have hle_single : ∀ (x : V) (c : ℕ) (z : V), (Finsupp.single x c : V →₀ ℕ) z ≤ c :=
      fun x c z ↦ by by_cases h : z = x <;> simp [h]
    by_cases hj0 : j = v₀
    · rw [hj0]; refine hcheck2 v₀ e03 e14 he03 he14 fun z ↦ ?_
      simp only [e03, e14, t012, Finsupp.add_apply]
      have := hle_single v₀ 1 z; have := hle_single v₁ 1 z; have := hle_single v₂ 1 z
      have := hle_single v₃ 1 z; have := hle_single v₄ 1 z
      by_cases h0 : z = v₀
      · subst h0; simp only [a, Finsupp.add_apply, Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne h01.ne, Finsupp.single_eq_of_ne h02.ne,
          Finsupp.single_eq_of_ne h03, Finsupp.single_eq_of_ne h04]; omega
      · by_cases h1 : z = v₁
        · subst h1; simp only [a, Finsupp.add_apply, Finsupp.single_eq_same,
            Finsupp.single_eq_of_ne h01.ne.symm, Finsupp.single_eq_of_ne h12.ne,
            Finsupp.single_eq_of_ne h13, Finsupp.single_eq_of_ne h14]; omega
        · by_cases h2 : z = v₂
          · subst h2; simp only [a, Finsupp.add_apply, Finsupp.single_eq_same,
              Finsupp.single_eq_of_ne h02.ne.symm, Finsupp.single_eq_of_ne h12.ne.symm,
              Finsupp.single_eq_of_ne h23, Finsupp.single_eq_of_ne h24]; omega
          · simp [a, Finsupp.single_eq_of_ne h0, Finsupp.single_eq_of_ne h1,
              Finsupp.single_eq_of_ne h2]
    · by_cases hj1 : j = v₁
      · rw [hj1]; refine hcheck2 v₁ e13 e14 he13 he14 fun z ↦ ?_
        simp only [e13, e14, t012, Finsupp.add_apply]
        have := hle_single v₀ 1 z; have := hle_single v₁ 1 z; have := hle_single v₂ 1 z
        have := hle_single v₃ 1 z; have := hle_single v₄ 1 z
        by_cases h0 : z = v₀
        · subst h0; simp only [a, Finsupp.add_apply, Finsupp.single_eq_same,
            Finsupp.single_eq_of_ne h01.ne, Finsupp.single_eq_of_ne h02.ne,
            Finsupp.single_eq_of_ne h03, Finsupp.single_eq_of_ne h04]; omega
        · by_cases h1 : z = v₁
          · subst h1; simp only [a, Finsupp.add_apply, Finsupp.single_eq_same,
              Finsupp.single_eq_of_ne h01.ne.symm, Finsupp.single_eq_of_ne h12.ne,
              Finsupp.single_eq_of_ne h13, Finsupp.single_eq_of_ne h14]; omega
          · by_cases h2 : z = v₂
            · subst h2; simp only [a, Finsupp.add_apply, Finsupp.single_eq_same,
                Finsupp.single_eq_of_ne h02.ne.symm, Finsupp.single_eq_of_ne h12.ne.symm,
                Finsupp.single_eq_of_ne h23, Finsupp.single_eq_of_ne h24]; omega
            · simp [a, Finsupp.single_eq_of_ne h0, Finsupp.single_eq_of_ne h1,
                Finsupp.single_eq_of_ne h2]
      · by_cases hj2 : j = v₂
        · rw [hj2]; refine hcheck2 v₂ e13 e24 he13 he24 fun z ↦ ?_
          simp only [e13, e24, t012, Finsupp.add_apply]
          have := hle_single v₀ 1 z; have := hle_single v₁ 1 z; have := hle_single v₂ 1 z
          have := hle_single v₃ 1 z; have := hle_single v₄ 1 z
          by_cases h0 : z = v₀
          · subst h0; simp only [a, Finsupp.add_apply, Finsupp.single_eq_same,
              Finsupp.single_eq_of_ne h01.ne, Finsupp.single_eq_of_ne h02.ne,
              Finsupp.single_eq_of_ne h03, Finsupp.single_eq_of_ne h04]; omega
          · by_cases h1 : z = v₁
            · subst h1; simp only [a, Finsupp.add_apply, Finsupp.single_eq_same,
                Finsupp.single_eq_of_ne h01.ne.symm, Finsupp.single_eq_of_ne h12.ne,
                Finsupp.single_eq_of_ne h13, Finsupp.single_eq_of_ne h14]; omega
            · by_cases h2 : z = v₂
              · subst h2; simp only [a, Finsupp.add_apply, Finsupp.single_eq_same,
                  Finsupp.single_eq_of_ne h02.ne.symm, Finsupp.single_eq_of_ne h12.ne.symm,
                  Finsupp.single_eq_of_ne h23, Finsupp.single_eq_of_ne h24]; omega
              · simp [a, Finsupp.single_eq_of_ne h0, Finsupp.single_eq_of_ne h1,
                  Finsupp.single_eq_of_ne h2]
        · by_cases hj3 : j = v₃
          · rw [hj3]; refine hcheck3 v₃ e03 e13 e14 he03 he13 he14 fun z ↦ ?_
            simp only [e03, e13, e14, t012, Finsupp.add_apply]
            have := hle_single v₀ 1 z; have := hle_single v₁ 1 z; have := hle_single v₂ 1 z
            have := hle_single v₃ 1 z; have := hle_single v₄ 1 z
            by_cases h0 : z = v₀
            · subst h0; simp only [a, Finsupp.add_apply, Finsupp.single_eq_same,
                Finsupp.single_eq_of_ne h01.ne, Finsupp.single_eq_of_ne h02.ne,
                Finsupp.single_eq_of_ne h03, Finsupp.single_eq_of_ne h04]; omega
            · by_cases h1 : z = v₁
              · subst h1; simp only [a, Finsupp.add_apply, Finsupp.single_eq_same,
                  Finsupp.single_eq_of_ne h01.ne.symm, Finsupp.single_eq_of_ne h12.ne,
                  Finsupp.single_eq_of_ne h13, Finsupp.single_eq_of_ne h14]; omega
              · by_cases h2 : z = v₂
                · subst h2; simp only [a, Finsupp.add_apply, Finsupp.single_eq_same,
                    Finsupp.single_eq_of_ne h02.ne.symm, Finsupp.single_eq_of_ne h12.ne.symm,
                    Finsupp.single_eq_of_ne h23, Finsupp.single_eq_of_ne h24]; omega
                · simp [a, Finsupp.single_eq_of_ne h0, Finsupp.single_eq_of_ne h1,
                    Finsupp.single_eq_of_ne h2]; omega
          · by_cases hj4 : j = v₄
            · rw [hj4]; refine hcheck3 v₄ e13 e14 e24 he13 he14 he24 fun z ↦ ?_
              simp only [e13, e14, e24, t012, Finsupp.add_apply]
              have := hle_single v₀ 1 z; have := hle_single v₁ 1 z; have := hle_single v₂ 1 z
              have := hle_single v₃ 1 z; have := hle_single v₄ 1 z
              by_cases h0 : z = v₀
              · subst h0; simp only [a, Finsupp.add_apply, Finsupp.single_eq_same,
                  Finsupp.single_eq_of_ne h01.ne, Finsupp.single_eq_of_ne h02.ne,
                  Finsupp.single_eq_of_ne h03, Finsupp.single_eq_of_ne h04]; omega
              · by_cases h1 : z = v₁
                · subst h1; simp only [a, Finsupp.add_apply, Finsupp.single_eq_same,
                    Finsupp.single_eq_of_ne h01.ne.symm, Finsupp.single_eq_of_ne h12.ne,
                    Finsupp.single_eq_of_ne h13, Finsupp.single_eq_of_ne h14]; omega
                · by_cases h2 : z = v₂
                  · subst h2; simp only [a, Finsupp.add_apply, Finsupp.single_eq_same,
                      Finsupp.single_eq_of_ne h02.ne.symm, Finsupp.single_eq_of_ne h12.ne.symm,
                      Finsupp.single_eq_of_ne h23, Finsupp.single_eq_of_ne h24]; omega
                  · simp [a, Finsupp.single_eq_of_ne h0, Finsupp.single_eq_of_ne h1,
                      Finsupp.single_eq_of_ne h2]
            · let tj02 : V →₀ ℕ := Finsupp.single j 1 + Finsupp.single v₀ 1 + Finsupp.single v₂ 1
              have htj02 : monomial tj02 (1 : K) ∈ Δ.oneDimComplex.stanleyReisnerIdeal K :=
                monomial_triple_mem_oneDim Δ hj0 hj2 h02.ne
              refine hcheck3 j tj02 e13 e14 htj02 he13 he14 fun z ↦ ?_
              simp only [tj02, e13, e14, t012, Finsupp.add_apply]
              have := hle_single v₀ 1 z; have := hle_single v₁ 1 z; have := hle_single v₂ 1 z
              have := hle_single v₃ 1 z; have := hle_single v₄ 1 z; have := hle_single j 1 z
              by_cases h0 : z = v₀
              · subst h0; simp only [a, Finsupp.add_apply, Finsupp.single_eq_same,
                  Finsupp.single_eq_of_ne h01.ne, Finsupp.single_eq_of_ne h02.ne,
                  Finsupp.single_eq_of_ne h03, Finsupp.single_eq_of_ne h04,
                  Finsupp.single_eq_of_ne (Ne.symm hj0)]; omega
              · by_cases h1 : z = v₁
                · subst h1; simp only [a, Finsupp.add_apply, Finsupp.single_eq_same,
                    Finsupp.single_eq_of_ne h01.ne.symm, Finsupp.single_eq_of_ne h12.ne,
                    Finsupp.single_eq_of_ne h13, Finsupp.single_eq_of_ne h14,
                    Finsupp.single_eq_of_ne (Ne.symm hj1)]; omega
                · by_cases h2 : z = v₂
                  · subst h2; simp only [a, Finsupp.add_apply, Finsupp.single_eq_same,
                      Finsupp.single_eq_of_ne h02.ne.symm, Finsupp.single_eq_of_ne h12.ne.symm,
                      Finsupp.single_eq_of_ne h23, Finsupp.single_eq_of_ne h24,
                      Finsupp.single_eq_of_ne (Ne.symm hj2)]; omega
                  · by_cases h3 : z = v₃
                    · subst h3; simp only [a, Finsupp.add_apply, Finsupp.single_eq_same,
                        Finsupp.single_eq_of_ne h03.symm, Finsupp.single_eq_of_ne h13.symm,
                        Finsupp.single_eq_of_ne h23.symm, Finsupp.single_eq_of_ne h34,
                        Finsupp.single_eq_of_ne (Ne.symm hj3)]; omega
                    · by_cases h4 : z = v₄
                      · subst h4; simp only [a, Finsupp.add_apply, Finsupp.single_eq_same,
                          Finsupp.single_eq_of_ne h04.symm, Finsupp.single_eq_of_ne h14.symm,
                          Finsupp.single_eq_of_ne h24.symm, Finsupp.single_eq_of_ne h34.symm,
                          Finsupp.single_eq_of_ne (Ne.symm hj4)]; omega
                      · simp only [a, Finsupp.add_apply, Finsupp.single_eq_of_ne h0,
                          Finsupp.single_eq_of_ne h1, Finsupp.single_eq_of_ne h2,
                          Finsupp.single_eq_of_ne h3, Finsupp.single_eq_of_ne h4]; omega

/-- **Proposition 3.8**: if `3 ≤ n` and `Δ` contains an induced copy of `graphG6` or `graphG7`,
then `(Δ.oneDimComplex.stanleyReisnerIdeal K) ^ n` admits a `0`-th critical exponent of degree
`3 * n - 3` (`x_0^{n-2} x_1^{n-1} x_2^{n-2} x_3 x_4`). -/
theorem exists_isZeroCriticalExponent_three_mul_sub_three_of_embedding_G6_or_G7 {V K : Type*}
    [CommRing K] [IsReduced K] [Nontrivial K] {Δ : SimpleGraph V} {n : ℕ} (hn : 3 ≤ n)
    (hemb : Nonempty (graphG6 ↪g Δ) ∨ Nonempty (graphG7 ↪g Δ)) :
    ∃ a : V →₀ ℕ,
      IsZeroCriticalExponent ((Δ.oneDimComplex.stanleyReisnerIdeal K) ^ n) a ∧
        a.sum (fun _ c ↦ c) = 3 * n - 3 := by
  rcases hemb with ⟨⟨f⟩⟩ | ⟨⟨f⟩⟩
  · exact exists_isZeroCriticalExponent_three_mul_sub_three_of_five hn
      (v₀ := f 0) (v₁ := f 1) (v₂ := f 2) (v₃ := f 3) (v₄ := f 4)
      (f.map_rel_iff.mpr (by decide)) (f.map_rel_iff.mpr (by decide))
      (f.map_rel_iff.mpr (by decide))
      (f.injective.ne (by decide)) (f.injective.ne (by decide)) (f.injective.ne (by decide))
      (f.injective.ne (by decide)) (f.injective.ne (by decide)) (f.injective.ne (by decide))
      (f.injective.ne (by decide))
      (fun h ↦ absurd (f.map_rel_iff.mp h) (by decide))
      (fun h ↦ absurd (f.map_rel_iff.mp h) (by decide))
      (fun h ↦ absurd (f.map_rel_iff.mp h) (by decide))
      (fun h ↦ absurd (f.map_rel_iff.mp h) (by decide))
  · exact exists_isZeroCriticalExponent_three_mul_sub_three_of_five hn
      (v₀ := f 0) (v₁ := f 1) (v₂ := f 2) (v₃ := f 3) (v₄ := f 4)
      (f.map_rel_iff.mpr (by decide)) (f.map_rel_iff.mpr (by decide))
      (f.map_rel_iff.mpr (by decide))
      (f.injective.ne (by decide)) (f.injective.ne (by decide)) (f.injective.ne (by decide))
      (f.injective.ne (by decide)) (f.injective.ne (by decide)) (f.injective.ne (by decide))
      (f.injective.ne (by decide))
      (fun h ↦ absurd (f.map_rel_iff.mp h) (by decide))
      (fun h ↦ absurd (f.map_rel_iff.mp h) (by decide))
      (fun h ↦ absurd (f.map_rel_iff.mp h) (by decide))
      (fun h ↦ absurd (f.map_rel_iff.mp h) (by decide))

end Proposition38

end Papers.arxiv_2112_04844
