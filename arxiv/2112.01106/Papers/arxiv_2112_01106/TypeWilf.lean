module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel B. Branco, Isabel Colaço, Ignacio
   Ojeda, "The Frobenius Problem for Generalized Repunit Numerical Semigroups",
   arXiv:2112.01106, https://arxiv.org/abs/2112.01106, DOI:
   https://doi.org/10.1007/s00009-022-02233-w. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_01106.Frobenius

/-!
# Type and Wilf's Inequality for Generalized Repunit Numerical Semigroups

This module formalizes Section 6 (`\label{Sect6}`, lines 448–497) of Branco, Colaço, and Ojeda,
*The Frobenius problem for generalized repunit numerical semigroups* (`arXiv:2112.01106`).

The background invariants and general numerical semigroup results used in Section 6 are already
established in `PaperLib.NumberTheory.NumericalSemigroup.PseudoFrobenius`:
- sporadic element count `n(S)` (`AddSubmonoid.sporadicCount`), the partition identity
  `g(S) + n(S) = c(S)` (`AddSubmonoid.numericalGenus_add_sporadicCount`), Wilf's inequality and
  open conjecture (`AddSubmonoid.IsWilfNumerical`, `AddSubmonoid.WilfConjecture`), and the
  Fröberg–Gottlieb–Häggkvist bound `F(S) ≤ (t(S) + 1) * n(S) - 1` (`[FGH, Theorem 20]`,
  `AddSubmonoid.numericalFrobenius_le_mul_sporadicCount`, together with the criterion
  `AddSubmonoid.IsWilfNumerical.of_numericalType_add_one_le_embeddingDimension`);
- the semigroup partial order `≤_S` (`AddSubmonoid.SemigroupLE`), maximal elements
  (`AddSubmonoid.semigroupMaximals`), pseudo-Frobenius numbers `PF(S)`
  (`AddSubmonoid.pseudoFrobeniusSet`), semigroup type `t(S)` (`AddSubmonoid.numericalType`), and
  the Rosales–García-Sánchez maximal-Apéry characterization (`\label{prop28}`,
  `AddSubmonoid.pseudoFrobeniusSet_eq_image_semigroupMaximals_aperySet`).

## Main declarations

- `Papers.arxiv_2112_01106.alphaElem_not_semigroupLE`: pairwise incomparability of `{α_2, …, α_n}`
  under `≤_{S_a(b, n)}`.
- `Papers.arxiv_2112_01106.semigroupMaximals_aperySet_grepunitSemigroup`,
  `Papers.arxiv_2112_01106.semigroupMaximals_aperySet_grepunitSemigroup_eq`: exact determination of
  the `≤_{S_a(b, n)}`-maximal elements of `Ap(S_a(b, n))` (`prop29`).
- `Papers.arxiv_2112_01106.pseudoFrobeniusSet_grepunitSemigroup`,
  `Papers.arxiv_2112_01106.numericalType_grepunitSemigroup`: explicit set of pseudo-Frobenius
  numbers `PF(S_a(b, n))` and type `t(S_a(b, n)) = n - 1` (`cor30`).
- `Papers.arxiv_2112_01106.isWilfNumerical_grepunitSemigroup`: generalized repunit numerical
  semigroups satisfy Wilf's inequality (Section 6).
- `Papers.arxiv_2112_01106.example_typeWilf_two_three_one`,
  `Papers.arxiv_2112_01106.example_typeWilf_two_three_nine`: joint intended-domain witnesses in
  both regimes `a < b^n - 1` (`(2, 3, 1)`) and `b^n - 1 < a` (`(2, 3, 9)`).

## Source correspondence

- `arXiv:2112.01106`, Section 6 (`\label{Sect6}`, lines 448–497):
  - Sporadic count `n(S)`, `g(S) + n(S) = F(S) + 1`, Wilf's inequality, and Wilf's conjecture
    (line 450): `AddSubmonoid.sporadicCount`, `AddSubmonoid.numericalGenus_add_sporadicCount`,
    `AddSubmonoid.IsWilfNumerical`, `AddSubmonoid.WilfConjecture`
    (`PaperLib.NumberTheory.NumericalSemigroup.PseudoFrobenius`).
  - Pseudo-Frobenius numbers `PF(S)`, type `t(S)`, and semigroup order `≤_S` (lines 456–458):
    `AddSubmonoid.pseudoFrobeniusSet`, `AddSubmonoid.numericalType`, `AddSubmonoid.SemigroupLE`,
    `AddSubmonoid.semigroupMaximals`
    (`PaperLib.NumberTheory.NumericalSemigroup.PseudoFrobenius`).
  - `\label{prop28}` (lines 462–465):
    `AddSubmonoid.pseudoFrobeniusSet_eq_image_semigroupMaximals_aperySet`
    (`PaperLib.NumberTheory.NumericalSemigroup.PseudoFrobenius`).
  - `\label{prop29}` (lines 469–481): `Papers.arxiv_2112_01106.alphaElem_not_semigroupLE`,
    `Papers.arxiv_2112_01106.semigroupMaximals_aperySet_grepunitSemigroup`,
    `Papers.arxiv_2112_01106.semigroupMaximals_aperySet_grepunitSemigroup_eq`.
  - `\label{cor30}` (lines 483–495):
    `Papers.arxiv_2112_01106.pseudoFrobeniusSet_grepunitSemigroup`,
    `Papers.arxiv_2112_01106.numericalType_grepunitSemigroup`.
  - `[FGH, Theorem 20]` and Wilf property of `S_a(b, n)` (line 497):
    `AddSubmonoid.numericalFrobenius_le_mul_sporadicCount`,
    `AddSubmonoid.IsWilfNumerical.of_numericalType_add_one_le_embeddingDimension`
    (`PaperLib.NumberTheory.NumericalSemigroup.PseudoFrobenius`),
    `Papers.arxiv_2112_01106.isWilfNumerical_grepunitSemigroup`,
    `Papers.arxiv_2112_01106.example_typeWilf_two_three_one`,
    `Papers.arxiv_2112_01106.example_typeWilf_two_three_nine`.
-/

@[expose] public section

namespace Papers.arxiv_2112_01106

section PseudoFrobeniusAndType

private lemma mul_grepunitGen_mem_semigroup {i : ℕ} (hi : 1 ≤ i) (b n a c : ℕ) :
    c * grepunitGen b n a i ∈ grepunitSemigroup b n a := by
  simpa [smul_eq_mul] using
    AddSubmonoid.nsmul_mem _ (grepunitGen_mem_grepunitSemigroup hi b n a) c

private lemma split_sum_fin_gen {b n a : ℕ} (u : Fin n → ℕ) (m : Fin n) (hm : 1 ≤ u m) :
    ∃ r ∈ grepunitSemigroup b n a,
      ∑ k : Fin n, u k * grepunitGen b n a (k.1 + 1) = grepunitGen b n a (m.1 + 1) + r := by
  have hsplit := (Finset.add_sum_erase Finset.univ
    (fun k : Fin n ↦ u k * grepunitGen b n a (k.1 + 1)) (Finset.mem_univ m)).symm
  refine ⟨(u m - 1) * grepunitGen b n a (m.1 + 1) +
      ∑ k ∈ Finset.univ.erase m, u k * grepunitGen b n a (k.1 + 1), ?_, ?_⟩
  · exact AddSubmonoid.add_mem _ (mul_grepunitGen_mem_semigroup (Nat.succ_pos _) b n a _)
      (AddSubmonoid.sum_mem _ fun k _ ↦ mul_grepunitGen_mem_semigroup (Nat.succ_pos _) b n a _)
  · have hmul : u m * grepunitGen b n a (m.1 + 1) =
        grepunitGen b n a (m.1 + 1) + (u m - 1) * grepunitGen b n a (m.1 + 1) := by
      rw [← one_add_mul, Nat.add_sub_cancel' hm]
    linarith

private lemma exists_gen_add_of_mem_pos {b n a s : ℕ} (hn : 1 ≤ n)
    (hs : s ∈ grepunitSemigroup b n a) (hs_pos : 0 < s) :
    (∃ r ∈ grepunitSemigroup b n a, s = r + grepunitGen b n a 1) ∨
      (∃ m : Fin n, 1 ≤ m.1 ∧ ∃ r ∈ grepunitSemigroup b n a,
        s = grepunitGen b n a (m.1 + 1) + r) := by
  rw [mem_grepunitSemigroup_iff_exists hn] at hs
  obtain ⟨u, hu⟩ := hs
  let i₀ : Fin n := ⟨0, hn⟩
  by_cases hu0 : u i₀ = 0
  · obtain ⟨m, hm_ne⟩ : ∃ m : Fin n, u m ≠ 0 := by
      by_contra hnone
      push Not at hnone
      simp [hnone] at hu
      omega
    have hm1 : 1 ≤ m.1 := by
      by_contra h0
      have hm_eq : m = i₀ := Fin.ext (by dsimp [i₀]; omega)
      exact hm_ne (hm_eq ▸ hu0)
    obtain ⟨r, hrS, hr_eq⟩ := split_sum_fin_gen u m (Nat.pos_of_ne_zero hm_ne)
    exact Or.inr ⟨m, hm1, r, hrS, by omega⟩
  · obtain ⟨r, hrS, hr_eq⟩ := split_sum_fin_gen u i₀ (Nat.pos_of_ne_zero hu0)
    have hi₀ : i₀.1 + 1 = 1 := rfl
    rw [hi₀] at hr_eq
    exact Or.inl ⟨r, hrS, by omega⟩

/-- For `1 < b`, `1 < n`, `0 < a`, and `gcd(r_b(n), a) = 1`, distinct elements `α_i` and `α_j`
(`i, j ∈ Set.Icc 2 n`, `i ≠ j`) are incomparable under `≤_{S_a(b, n)}`. -/
theorem alphaElem_not_semigroupLE {b n a i j : ℕ}
    (hb : 1 < b) (hn : 1 < n) (ha : 0 < a) (hcop : Nat.Coprime (Nat.baseRepunit b n) a)
    (hi : i ∈ Set.Icc 2 n) (hj : j ∈ Set.Icc 2 n) (hij : i ≠ j) :
    ¬ (grepunitSemigroup b n a).SemigroupLE (alphaElem b n a i : ℤ) (alphaElem b n a j : ℤ) := by
  rw [AddSubmonoid.semigroupLE_iff]
  rintro ⟨s, hsS, hs_eq⟩
  have hS : (grepunitSemigroup b n a).IsNumericalSemigroup :=
    isNumericalSemigroup_grepunitSemigroup hcop
  have hmult : (grepunitSemigroup b n a).numericalMultiplicity = grepunitGen b n a 1 := by
    rw [numericalMultiplicity_grepunitSemigroup hb hn ha hS, grepunitGen_one]
  have hne : a ≠ b ^ n - 1 := ne_pow_sub_one_of_coprime hb hn hcop
  have hi' : 2 ≤ i ∧ i ≤ n := Set.mem_Icc.mp hi
  have hj' : 2 ≤ j ∧ j ≤ n := Set.mem_Icc.mp hj
  have hpow : 1 ≤ b ^ n := Nat.one_le_pow n b (by omega)
  have hcast : ((b ^ n - 1 : ℕ) : ℤ) = (b : ℤ) ^ n - 1 := by
    rw [Nat.cast_sub hpow]
    simp
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rcases lt_or_gt_of_ne hij with hij_lt | hji_lt
    · have hα_lt := alphaElem_strictAntiOn_of_lt (by omega) hlt hi hj hij_lt
      omega
    · let k : ℕ := n - (i - j)
      have hk2 : 2 ≤ k := by dsimp [k]; omega
      have hkn : k ≤ n := by dsimp [k]; omega
      have hi_eq := alphaElem_sub_gen_one_eq (b := b) (by omega) hi'.1 hi'.2 (a := a)
      have hj_eq := alphaElem_sub_gen_one_eq (b := b) (by omega) hj'.1 hj'.2 (a := a)
      have hk_eq := alphaElem_sub_gen_one_eq (b := b) (by omega) hk2 hkn (a := a)
      have hn_eq := alphaElem_sub_gen_one_eq (b := b) (by omega) hn le_rfl (a := a)
      have hdiff_z : (alphaElem b n a j : ℤ) - (alphaElem b n a i : ℤ) =
          (alphaElem b n a k : ℤ) - (alphaElem b n a n : ℤ) := by
        have hkn_z : (n : ℤ) - (k : ℤ) = (i : ℤ) - (j : ℤ) := by
          dsimp [k]
          omega
        linear_combination hj_eq - hi_eq - (hk_eq - hn_eq) -
          ((b : ℤ) ^ n - 1 - (a : ℤ)) * hkn_z
      have hsum_k : alphaElem b n a k = alphaElem b n a n + s := by omega
      have hlt_z : (0 : ℤ) < ((i : ℤ) - (j : ℤ)) * ((b : ℤ) ^ n - 1 - (a : ℤ)) :=
        mul_pos (by omega) (by omega)
      have hs_pos : 0 < s := by
        have hji : (alphaElem b n a j : ℤ) - (alphaElem b n a i : ℤ) =
            ((i : ℤ) - (j : ℤ)) * ((b : ℤ) ^ n - 1 - (a : ℤ)) := by
          linear_combination hj_eq - hi_eq
        omega
      have hαk_ap := alphaElem_mem_aperySet hb hn ha hcop hk2 hkn
      rw [hmult] at hαk_ap
      have hαn_ap := alphaElem_mem_aperySet hb hn ha hcop hn le_rfl
      rcases exists_gen_add_of_mem_pos (by omega) hsS hs_pos with
        ⟨r, hrS, rfl⟩ | ⟨m, hm1, r, hrS, rfl⟩
      · refine (AddSubmonoid.mem_aperySet_iff.mp hαk_ap).2 (alphaElem b n a n + r)
          (AddSubmonoid.add_mem _ hαn_ap.1 hrS) ?_
        omega
      · have hlast := alphaElem_last (by omega : 1 ≤ b) n a
        have hsyz := grepunitGen_add_base_mul (by omega : 2 ≤ m.1 + 1) (by omega : 1 ≤ n) b n a
        rw [Nat.add_sub_cancel] at hsyz
        have hred := grepunitGen_add_left le_rfl b n a
        rw [Nat.sub_self, pow_zero, mul_one] at hred
        let tail := b * grepunitGen b n a m.1 + a * grepunitGen b n a 1 + r
        have htailS : tail ∈ grepunitSemigroup b n a :=
          AddSubmonoid.add_mem _ (AddSubmonoid.add_mem _
            (mul_grepunitGen_mem_semigroup hm1 b n a b)
            (mul_grepunitGen_mem_semigroup le_rfl b n a a)) hrS
        refine (AddSubmonoid.mem_aperySet_iff.mp hαk_ap).2 tail htailS ?_
        dsimp [tail]
        linarith
  · rcases lt_or_gt_of_ne hij with hij_lt | hji_lt
    · let k : ℕ := j - i + 2
      have hk2 : 2 ≤ k := by dsimp [k]; omega
      have hkn : k ≤ n := by dsimp [k]; omega
      have hi_eq := alphaElem_sub_gen_one_eq (b := b) (by omega) hi'.1 hi'.2 (a := a)
      have hj_eq := alphaElem_sub_gen_one_eq (b := b) (by omega) hj'.1 hj'.2 (a := a)
      have hk_eq := alphaElem_sub_gen_one_eq (b := b) (by omega) hk2 hkn (a := a)
      have h2_eq := alphaElem_sub_gen_one_eq (b := b) (by omega) le_rfl hn (a := a)
      have hdiff_z : (alphaElem b n a j : ℤ) - (alphaElem b n a i : ℤ) =
          (alphaElem b n a k : ℤ) - (alphaElem b n a 2 : ℤ) := by
        have hk2_z : (k : ℤ) - 2 = (j : ℤ) - (i : ℤ) := by
          dsimp [k]
          omega
        linear_combination hj_eq - hi_eq - (hk_eq - h2_eq) +
          ((b : ℤ) ^ n - 1 - (a : ℤ)) * hk2_z
      have hsum_k : alphaElem b n a k = alphaElem b n a 2 + s := by omega
      have hgt_z : (0 : ℤ) < ((j : ℤ) - (i : ℤ)) * ((a : ℤ) - ((b : ℤ) ^ n - 1)) :=
        mul_pos (by omega) (by omega)
      have hs_pos : 0 < s := by
        have hji : (alphaElem b n a j : ℤ) - (alphaElem b n a i : ℤ) =
            ((j : ℤ) - (i : ℤ)) * ((a : ℤ) - ((b : ℤ) ^ n - 1)) := by
          linear_combination hj_eq - hi_eq
        omega
      have hαk_ap := alphaElem_mem_aperySet hb hn ha hcop hk2 hkn
      rw [hmult] at hαk_ap
      have hα2_ap := alphaElem_mem_aperySet hb hn ha hcop le_rfl hn
      rcases exists_gen_add_of_mem_pos (by omega) hsS hs_pos with
        ⟨r, hrS, rfl⟩ | ⟨m, hm1, r, hrS, rfl⟩
      · refine (AddSubmonoid.mem_aperySet_iff.mp hαk_ap).2 (alphaElem b n a 2 + r)
          (AddSubmonoid.add_mem _ hα2_ap.1 hrS) ?_
        omega
      · have hm_mem : m.1 + 1 ∈ Finset.Icc 2 n := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have hsum_split := (Finset.add_sum_erase (Finset.Icc 2 n)
          (fun l ↦ (b - 1) * grepunitGen b n a l) hm_mem).symm
        let restSum := ∑ l ∈ (Finset.Icc 2 n).erase (m.1 + 1), (b - 1) * grepunitGen b n a l
        have hrestS : restSum ∈ grepunitSemigroup b n a := by
          refine AddSubmonoid.sum_mem _ fun l hl ↦ ?_
          have hl2 : 2 ≤ l := (Finset.mem_Icc.mp (Finset.mem_erase.mp hl).2).1
          exact mul_grepunitGen_mem_semigroup (by omega) b n a (b - 1)
        have hα2_def := alphaElem_def b n a 2
        have hbm : grepunitGen b n a (m.1 + 1) + (b - 1) * grepunitGen b n a (m.1 + 1) =
            b * grepunitGen b n a (m.1 + 1) := by
          zify [show 1 ≤ b by omega]
          ring
        have hsyz := grepunitGen_add_base_mul le_rfl (Nat.succ_pos m.1) b n a
        rw [show 2 - 1 = 1 by rfl, show m.1 + 1 + 1 = m.1 + 2 by omega] at hsyz
        have hb1 : b * grepunitGen b n a 1 =
            (b - 1) * grepunitGen b n a 1 + grepunitGen b n a 1 := by
          zify [show 1 ≤ b by omega]
          ring
        let tail := (b - 1) * grepunitGen b n a 1 + grepunitGen b n a (m.1 + 2) + restSum + r
        have htailS : tail ∈ grepunitSemigroup b n a :=
          AddSubmonoid.add_mem _ (AddSubmonoid.add_mem _ (AddSubmonoid.add_mem _
            (mul_grepunitGen_mem_semigroup le_rfl b n a (b - 1))
            (grepunitGen_mem_grepunitSemigroup (by omega) b n a)) hrestS) hrS
        refine (AddSubmonoid.mem_aperySet_iff.mp hαk_ap).2 tail htailS ?_
        dsimp [tail, restSum]
        linarith
    · have hα_lt := alphaElem_strictMonoOn_of_gt (by omega) hgt hj hi hji_lt
      omega

/-- The set of `≤_{S_a(b, n)}`-maximal elements of `Ap(S_a(b, n))` equals `{α_2, …, α_n}`
whenever `1 < b`, `1 < n`, `0 < a`, and `gcd(r_b(n), a) = 1`. -/
theorem semigroupMaximals_aperySet_grepunitSemigroup {b n a : ℕ}
    (hb : 1 < b) (hn : 1 < n) (ha : 0 < a) (hcop : Nat.Coprime (Nat.baseRepunit b n) a) :
    (grepunitSemigroup b n a).semigroupMaximals
        ((grepunitSemigroup b n a).aperySet (grepunitSemigroup b n a).numericalMultiplicity) =
      alphaElem b n a '' Set.Icc 2 n := by
  ext ω
  rw [AddSubmonoid.mem_semigroupMaximals_iff, Set.mem_image]
  constructor
  · rintro ⟨hω_ap, hω_max⟩
    obtain ⟨i, hi, hle⟩ := semigroupLE_alphaElem_of_mem_aperySet hb hn ha hcop hω_ap
    have hi' := Set.mem_Icc.mp hi
    have hα_ap := alphaElem_mem_aperySet hb hn ha hcop hi'.1 hi'.2
    exact ⟨i, hi, hω_max (alphaElem b n a i) hα_ap hle⟩
  · rintro ⟨i, hi, rfl⟩
    have hi' := Set.mem_Icc.mp hi
    refine ⟨alphaElem_mem_aperySet hb hn ha hcop hi'.1 hi'.2, fun y hy_ap hiy ↦ ?_⟩
    obtain ⟨j, hj, hyj⟩ := semigroupLE_alphaElem_of_mem_aperySet hb hn ha hcop hy_ap
    have hij_le := hiy.trans hyj
    have hij_eq : i = j := by
      by_contra hne
      exact alphaElem_not_semigroupLE hb hn ha hcop hi hj hne hij_le
    subst hij_eq
    have hy_eq_z : (y : ℤ) = (alphaElem b n a i : ℤ) := hyj.antisymm hiy
    exact Int.ofNat.inj hy_eq_z

/-- Expanded generator-sum form of the `≤_{S_a(b, n)}`-maximal elements of `Ap(S_a(b, n))`
whenever `1 < b`, `1 < n`, `0 < a`, and `gcd(r_b(n), a) = 1`:
`{a_i + (b - 1) * ∑ j ∈ Icc i n, a_j | i ∈ Icc 2 n}`. -/
theorem semigroupMaximals_aperySet_grepunitSemigroup_eq {b n a : ℕ}
    (hb : 1 < b) (hn : 1 < n) (ha : 0 < a) (hcop : Nat.Coprime (Nat.baseRepunit b n) a) :
    (grepunitSemigroup b n a).semigroupMaximals
        ((grepunitSemigroup b n a).aperySet (grepunitSemigroup b n a).numericalMultiplicity) =
      (fun i : ℕ ↦ grepunitGen b n a i + (b - 1) * ∑ j ∈ Finset.Icc i n, grepunitGen b n a j) ''
        Set.Icc 2 n := by
  rw [semigroupMaximals_aperySet_grepunitSemigroup hb hn ha hcop]
  exact Set.image_congr fun i _ ↦ alphaElem_eq_add_mul_sum b n a i

/-- Closed description of the pseudo-Frobenius set of `S_a(b, n)` for `1 < b`, `1 < n`, `0 < a`,
and `gcd(r_b(n), a) = 1`:
`PF(S_a(b, n)) = {(n - i + 1) * (b^n - 1 - a) + a * a_1 | i ∈ Icc 2 n}`. -/
theorem pseudoFrobeniusSet_grepunitSemigroup {b n a : ℕ}
    (hb : 1 < b) (hn : 1 < n) (ha : 0 < a) (hcop : Nat.Coprime (Nat.baseRepunit b n) a) :
    (grepunitSemigroup b n a).pseudoFrobeniusSet =
      (fun i : ℕ ↦
        ((n : ℤ) - i + 1) * ((b : ℤ) ^ n - 1 - (a : ℤ)) + (a : ℤ) * (grepunitGen b n a 1 : ℤ)) ''
          Set.Icc 2 n := by
  have hS : (grepunitSemigroup b n a).IsNumericalSemigroup :=
    isNumericalSemigroup_grepunitSemigroup hcop
  rw [AddSubmonoid.pseudoFrobeniusSet_eq_image_semigroupMaximals_aperySet
      (AddSubmonoid.numericalMultiplicity_mem hS) (AddSubmonoid.numericalMultiplicity_pos hS),
    semigroupMaximals_aperySet_grepunitSemigroup hb hn ha hcop, Set.image_image,
    numericalMultiplicity_grepunitSemigroup hb hn ha hS, ← grepunitGen_one b n a]
  refine Set.image_congr fun i hi ↦ ?_
  have hi' := Set.mem_Icc.mp hi
  exact alphaElem_sub_gen_one_eq (b := b) (by omega) hi'.1 hi'.2 (a := a)

/-- For `1 < b`, `1 < n`, `0 < a`, and `gcd(r_b(n), a) = 1`, the type of `S_a(b, n)` is
`t(S_a(b, n)) = n - 1`. -/
theorem numericalType_grepunitSemigroup {b n a : ℕ}
    (hb : 1 < b) (hn : 1 < n) (ha : 0 < a) (hcop : Nat.Coprime (Nat.baseRepunit b n) a) :
    (grepunitSemigroup b n a).numericalType = n - 1 := by
  rw [AddSubmonoid.numericalType_def, pseudoFrobeniusSet_grepunitSemigroup hb hn ha hcop]
  have hne_a : a ≠ b ^ n - 1 := ne_pow_sub_one_of_coprime hb hn hcop
  have hpow : 1 ≤ b ^ n := Nat.one_le_pow n b (by omega)
  have hne_z : (b : ℤ) ^ n - 1 - (a : ℤ) ≠ 0 := by
    have hcast : ((b ^ n - 1 : ℕ) : ℤ) = (b : ℤ) ^ n - 1 := by
      rw [Nat.cast_sub hpow]
      simp
    omega
  have hinj : Function.Injective (fun i : ℕ ↦
      ((n : ℤ) - i + 1) * ((b : ℤ) ^ n - 1 - (a : ℤ)) +
        (a : ℤ) * (grepunitGen b n a 1 : ℤ)) := by
    intro i₁ i₂ heq
    have hmul : ((n : ℤ) - i₁ + 1) * ((b : ℤ) ^ n - 1 - (a : ℤ)) =
        ((n : ℤ) - i₂ + 1) * ((b : ℤ) ^ n - 1 - (a : ℤ)) :=
      add_right_cancel heq
    have hsub := mul_right_cancel₀ hne_z hmul
    omega
  rw [Set.ncard_image_of_injective (Set.Icc 2 n) hinj, ← Finset.coe_Icc, Set.ncard_coe_finset,
    Nat.card_Icc]
  omega

end PseudoFrobeniusAndType

section WilfProperty

/-- Every generalized repunit numerical semigroup `S_a(b, n)` (`1 < b`, `1 < n`, `0 < a`,
`gcd(r_b(n), a) = 1`) satisfies Wilf's inequality `F(S_a(b, n)) ≤ e(S_a(b, n)) * n(S_a(b, n)) - 1`.
-/
theorem isWilfNumerical_grepunitSemigroup {b n a : ℕ}
    (hb : 1 < b) (hn : 1 < n) (ha : 0 < a) (hcop : Nat.Coprime (Nat.baseRepunit b n) a) :
    (grepunitSemigroup b n a).IsWilfNumerical := by
  have hS : (grepunitSemigroup b n a).IsNumericalSemigroup :=
    isNumericalSemigroup_grepunitSemigroup hcop
  refine AddSubmonoid.IsWilfNumerical.of_numericalType_add_one_le_embeddingDimension hS ?_
  rw [numericalType_grepunitSemigroup hb hn ha hcop,
    embeddingDimension_grepunitSemigroup hb hn ha hS]
  omega

/-- Non-vacuity witness in the `a < b^n - 1` regime: `(b, n, a) = (2, 3, 1)` satisfies all standing
hypotheses with `PF(S_1(2, 3)) = {13, 19}`, `t(S_1(2, 3)) = 2`, and `S_1(2, 3)` Wilf. -/
theorem example_typeWilf_two_three_one :
    1 < 2 ∧ 1 < 3 ∧ 0 < 1 ∧ Nat.Coprime (Nat.baseRepunit 2 3) 1 ∧
      (grepunitSemigroup 2 3 1).pseudoFrobeniusSet = {13, 19} ∧
      (grepunitSemigroup 2 3 1).numericalType = 2 ∧
      (grepunitSemigroup 2 3 1).IsWilfNumerical := by
  refine ⟨by decide, by decide, by decide, by decide, ?_, ?_, ?_⟩
  · rw [pseudoFrobeniusSet_grepunitSemigroup (by decide) (by decide) (by decide) (by decide),
      grepunitGen_one]
    ext x
    simp only [Set.mem_image, Set.mem_Icc, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, ⟨hi2, hi3⟩, rfl⟩
      have h : i = 2 ∨ i = 3 := by omega
      rcases h with rfl | rfl
      · right; decide
      · left; decide
    · rintro (rfl | rfl)
      · exact ⟨3, ⟨by decide, by decide⟩, by decide⟩
      · exact ⟨2, ⟨by decide, by decide⟩, by decide⟩
  · rw [numericalType_grepunitSemigroup (by decide) (by decide) (by decide) (by decide)]
  · exact isWilfNumerical_grepunitSemigroup (by decide) (by decide) (by decide) (by decide)

/-- Non-vacuity witness in the `b^n - 1 < a` regime: `(b, n, a) = (2, 3, 9)` satisfies all standing
hypotheses with `PF(S_9(2, 3)) = {59, 61}`, `t(S_9(2, 3)) = 2`, and `S_9(2, 3)` Wilf. -/
theorem example_typeWilf_two_three_nine :
    1 < 2 ∧ 1 < 3 ∧ 0 < 9 ∧ Nat.Coprime (Nat.baseRepunit 2 3) 9 ∧
      (grepunitSemigroup 2 3 9).pseudoFrobeniusSet = {59, 61} ∧
      (grepunitSemigroup 2 3 9).numericalType = 2 ∧
      (grepunitSemigroup 2 3 9).IsWilfNumerical := by
  refine ⟨by decide, by decide, by decide, by decide, ?_, ?_, ?_⟩
  · rw [pseudoFrobeniusSet_grepunitSemigroup (by decide) (by decide) (by decide) (by decide),
      grepunitGen_one]
    ext x
    simp only [Set.mem_image, Set.mem_Icc, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, ⟨hi2, hi3⟩, rfl⟩
      have h : i = 2 ∨ i = 3 := by omega
      rcases h with rfl | rfl
      · left; decide
      · right; decide
    · rintro (rfl | rfl)
      · exact ⟨2, ⟨by decide, by decide⟩, by decide⟩
      · exact ⟨3, ⟨by decide, by decide⟩, by decide⟩
  · rw [numericalType_grepunitSemigroup (by decide) (by decide) (by decide) (by decide)]
  · exact isWilfNumerical_grepunitSemigroup (by decide) (by decide) (by decide) (by decide)

end WilfProperty

end Papers.arxiv_2112_01106
