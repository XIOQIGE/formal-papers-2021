module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Akbary, Zafer Selcuk Aygin, "Sums of
   triangular numbers and sums of squares", arXiv:2107.00787, https://arxiv.org/abs/2107.00787,
   DOI: https://doi.org/10.1016/j.jmaa.2022.126580. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_00787.AlphaBetaRelations
public import Papers.arxiv_2107_00787.EisensteinProjection

/-!
# Exact Eisenstein Coefficients of `f_{N^*}`, `f_N`, `f_{\widetilde{N}}` and Theorem 1.4

This module determines the exact Fourier coefficients of the Eisenstein parts `f_{N^*}^E`, `f_N^E`,
and `f_{\widetilde{N}}^E` on canonical `ModularForm` carriers, establishes the counterexample
`eq_relations_printed_counterexample` to the printed `2^{a+b}` scaling in display `(1.19)`
of `arXiv:2107.00787`, and proves **Theorem 1.4** (`alp_rels3`, parts (i)–(iii)).

## Main declarations

* `Papers.arxiv_2107_00787.eisensteinPart_fNStarModForm`,
  `qExpansion_eisensteinPart_fNStarModForm_coeff`,
  `qExpansion_eisensteinPart_fNModForm_coeff`,
  `qExpansion_eisensteinPart_fNTildeModForm_coeff`: exact Fourier coefficients of `f_{N^*}^E`,
  `f_N^E`, and `f_{\widetilde{N}}^E` on `ModularForm`.
* `Papers.arxiv_2107_00787.eq_relations_printed_counterexample`: counterexample at
  `(a, b) = (4, 0)`, `n = 0` to all three printed scalings in display `(1.19)`.
* `Papers.arxiv_2107_00787.theorem_alp_rels3_i`, `theorem_alp_rels3_ii`,
  `theorem_alp_rels3_iii`: **Theorem 1.4** (`alp_rels3`, parts (i)–(iii)).

## Source correspondence

* Section 1: display `(1.19)` (``) and Theorem 1.4 (``).

## Formalization notes

* Display `(1.19)` (``, `main.tex:775-779`): omits the factor `2^{a+b}` on the
  right-hand side relative to Proposition 1.3 (`gen`); disproved at `(4, 0)`, `n = 0` in
  `eq_relations_printed_counterexample` and repaired in `qExpansion_eisensteinPart_*`.
-/

public section

open Complex Real Matrix Matrix.SpecialLinearGroup CongruenceSubgroup
open UpperHalfPlane hiding I
open scoped BigOperators ModularForm UpperHalfPlane ArithmeticFunction.sigma

namespace Papers.arxiv_2107_00787

/-! ### Character Helper Lemmas -/

private lemma chiNeg3_ne_one : chiNeg3 ≠ 1 := fun h ↦ by
  have := congrArg (· (-1)) h; rw [chiNeg3_neg_one, MulChar.one_apply (by decide)] at this
  norm_num at this

private lemma chiNeg4_ne_one : chiNeg4 ≠ 1 := fun h ↦ by
  have := congrArg (· (-1)) h; rw [chiNeg4_neg_one, MulChar.one_apply (by decide)] at this
  norm_num at this

private lemma chi12_natCast (x : ℕ) :
    chi12 (x : ZMod 12) = chiNeg3 (x : ZMod 3) * chiNeg4 (x : ZMod 4) := by
  rw [show (x : ZMod 12) = ((x : ℤ) : ZMod 12) by simp,
    show (x : ZMod 3) = ((x : ℤ) : ZMod 3) by simp,
    show (x : ZMod 4) = ((x : ℤ) : ZMod 4) by simp,
    chi12_intCast, chiNeg3_intCast, chiNeg4_intCast]
  norm_cast
  exact TauCeti.kroneckerSym_mul_left (by decide : (-3 : ℤ) ≠ 0) (by decide : (-4 : ℤ) ≠ 0) x

private lemma chi12_ne_one : chi12 ≠ 1 := fun h ↦ by
  have := congrArg (· (5 : ZMod 12)) h
  have h5 := chi12_natCast 5
  rw [show ((5 : ℕ) : ZMod 12) = 5 by rfl, show ((5 : ℕ) : ZMod 3) = 2 by decide,
    show ((5 : ℕ) : ZMod 4) = 1 by decide, chiNeg3_two, map_one] at h5
  rw [h5, MulChar.one_apply (by decide)] at this
  norm_num at this

private lemma chiNeg4_two : chiNeg4 (2 : ZMod 4) = 0 :=
  MulChar.map_nonunit _ (by decide)

private lemma chi12_two : chi12 (2 : ZMod 12) = 0 :=
  MulChar.map_nonunit _ (by decide)

private lemma chiNeg4_natCast_sq_of_odd {x : ℕ} (hx : ¬ 2 ∣ x) :
    chiNeg4 (x : ZMod 4) * chiNeg4 (x : ZMod 4) = 1 := by
  rw [← ZMod.natCast_mod x 4]
  rcases (by omega : x % 4 = 1 ∨ x % 4 = 3) with h | h
  · simp [h]
  · simp [h, chiNeg4_three]

private lemma parity_even_chi1 (k : ℕ) :
    chi1 (-1) * chi1 (-1) = (-1 : ℂ) ^ ((2 * k : ℕ) : ℤ) := by
  rw [chi1_apply, one_mul, zpow_natCast, pow_mul, neg_one_sq, one_pow]

private lemma parity_odd_chiNeg4 (k : ℕ) :
    chi1 (-1) * chiNeg4 (-1) = (-1 : ℂ) ^ ((2 * k + 1 : ℕ) : ℤ) ∧
    chiNeg4 (-1) * chi1 (-1) = (-1 : ℂ) ^ ((2 * k + 1 : ℕ) : ℤ) := by
  refine ⟨?_, ?_⟩
  · rw [chi1_apply, chiNeg4_neg_one, zpow_natCast, pow_succ, pow_mul, neg_one_sq, one_pow]
  · rw [chi1_apply, chiNeg4_neg_one, zpow_natCast, pow_succ, pow_mul, neg_one_sq, one_pow]
    norm_num

private lemma parity_odd_chiNeg3 (k : ℕ) :
    chi1 (-1) * chiNeg3 (-1) = (-1 : ℂ) ^ ((2 * k + 1 : ℕ) : ℤ) ∧
    chiNeg3 (-1) * chi1 (-1) = (-1 : ℂ) ^ ((2 * k + 1 : ℕ) : ℤ) := by
  refine ⟨?_, ?_⟩
  · rw [chi1_apply, chiNeg3_neg_one, zpow_natCast, pow_succ, pow_mul, neg_one_sq, one_pow]
  · rw [chi1_apply, chiNeg3_neg_one, zpow_natCast, pow_succ, pow_mul, neg_one_sq, one_pow]
    norm_num

private lemma parity_even_chi12 (k : ℕ) :
    chi1 (-1) * chi12 (-1) = (-1 : ℂ) ^ ((2 * k : ℕ) : ℤ) ∧
    chiNeg3 (-1) * chiNeg4 (-1) = (-1 : ℂ) ^ ((2 * k : ℕ) : ℤ) ∧
    chiNeg4 (-1) * chiNeg3 (-1) = (-1 : ℂ) ^ ((2 * k : ℕ) : ℤ) ∧
    chi12 (-1) * chi1 (-1) = (-1 : ℂ) ^ ((2 * k : ℕ) : ℤ) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [zpow_natCast, pow_mul, neg_one_sq, one_pow]
  · rw [chi1_apply, chi12_neg_one]; norm_num
  · rw [chiNeg3_neg_one, chiNeg4_neg_one]; norm_num
  · rw [chiNeg4_neg_one, chiNeg3_neg_one]; norm_num
  · rw [chi12_neg_one, chi1_apply]; norm_num

/-! ### Clean Wrappers for `12 → 768` and `12 → 48 → 3072` Twist Closure -/

private lemma twist_paperEis_12 {u v w m t e : ℕ} [NeZero u] [NeZero v] [NeZero w]
    {hm : 2 ≤ m} (he : 1 ≤ e) (he3 : e ≤ 3)
    (ε : DirichletCharacter ℂ u) (ψ : DirichletCharacter ℂ v)
    (hε : ε.IsPrimitive) (hψ : ψ.IsPrimitive) (hpar : ε (-1) * ψ (-1) = (-1 : ℂ) ^ (m : ℤ))
    (h2 : m = 2 → ε ≠ 1 ∨ ψ ≠ 1) {χ : DirichletCharacter ℂ w} (hB : χ.generalizedBernoulli m ≠ 0)
    (hu1 : u = 1 → ψ.generalizedBernoulli m = χ.generalizedBernoulli m)
    {htuv : t * (u * v) ∣ 12} :
    ModularForm.twist (indDivPow e) (by decide : 12 * 8 ∣ 768) (by decide : 8 * 8 ∣ 768)
        (paperEis (N := 12) m t hm ε ψ htuv (χ.generalizedBernoulli m)) ∈
      eisensteinSubmodule (by omega : (2 : ℤ) ≤ m) :=
  twist_indDivPow_paperEis_mem hm he he3 (by decide) (by decide) ε ψ hε hψ hpar h2 hB hu1 htuv
    ((mul_dvd_mul_left 16 htuv).trans (by decide : 16 * 12 ∣ 768))

private lemma twist_correctedE2At_12 {d e : ℕ} (he : 1 ≤ e) (he3 : e ≤ 3) {hd : d ∣ 12} :
    ModularForm.twist (indDivPow e) (by decide : 12 * 8 ∣ 768) (by decide : 8 * 8 ∣ 768)
        (correctedE2At 12 d hd) ∈
      eisensteinSubmodule (k := 2) (le_refl 2) :=
  twist_indDivPow_correctedE2At_mem he he3 (by decide) (by decide) hd
    ((mul_dvd_mul_left 16 hd).trans (by decide : 16 * 12 ∣ 768))

private lemma twist_indDiv2Chi4_paperEis_12 {u v u' v' w m t : ℕ}
    [NeZero u'] [NeZero v'] [NeZero w] {hm : 2 ≤ m}
    (ε : DirichletCharacter ℂ u) (ψ : DirichletCharacter ℂ v)
    (ε' : DirichletCharacter ℂ u') (ψ' : DirichletCharacter ℂ v')
    (h4uv : 4 ∣ u * v) (huv : u' * v' = u * v)
    (hε' : ε'.IsPrimitive) (hψ : ψ.IsPrimitive) (hψ' : ψ'.IsPrimitive)
    (hpar : ε (-1) * ψ (-1) = (-1 : ℂ) ^ (m : ℤ))
    (hpar' : ε' (-1) * ψ' (-1) = (-1 : ℂ) ^ (m : ℤ))
    (h2 : m = 2 → ε ≠ 1 ∨ ψ ≠ 1) (h2' : m = 2 → ε' ≠ 1 ∨ ψ' ≠ 1)
    {χ : DirichletCharacter ℂ w} (hB : χ.generalizedBernoulli m ≠ 0)
    (hu1' : u' = 1 → ψ'.generalizedBernoulli m = χ.generalizedBernoulli m)
    (hprod : ε' (2 : ZMod u') * ψ' (2 : ZMod v') = 0)
    (hodd_ε : ∀ x : ℕ, ¬ 2 ∣ x → ε (x : ZMod u) * chiNeg4 (x : ZMod 4) = ε' (x : ZMod u'))
    (hodd_ψ : ∀ x : ℕ, ¬ 2 ∣ x → ψ (x : ZMod v) * chiNeg4 (x : ZMod 4) = ψ' (x : ZMod v'))
    {htuv : t * (u * v) ∣ 12} :
    ModularForm.twist indDiv2Chi4 (by decide : 12 * 8 ∣ 768) (by decide : 8 * 8 ∣ 768)
        (paperEis (N := 12) m t hm ε ψ htuv (χ.generalizedBernoulli m)) ∈
      eisensteinSubmodule (by omega : (2 : ℤ) ≤ m) := by
  have ht3 : t ∣ 3 := Nat.dvd_of_mul_dvd_mul_right (by decide : 0 < 4)
    ((mul_dvd_mul_left t h4uv).trans htuv)
  have ht_odd : ¬ 2 ∣ t := fun h ↦ absurd (h.trans ht3) (by decide)
  have h2L : 2 * t * (u' * v') ∣ 768 := by
    rw [mul_assoc, huv]; exact (mul_dvd_mul_left 2 htuv).trans (by decide : 2 * 12 ∣ 768)
  have h4L : 4 * t * (u' * v') ∣ 768 := by
    rw [mul_assoc, huv]; exact (mul_dvd_mul_left 4 htuv).trans (by decide : 4 * 12 ∣ 768)
  exact twist_indDiv2Chi4_paperEis_mem hm (by decide) (by decide) ht_odd ε ψ ε' ψ' hε' hψ hψ'
    hpar hpar' h2 h2' hB hu1' hprod hodd_ε hodd_ψ htuv h2L h4L

private lemma twist_restrict_paperEis_12 {u v w m t e : ℕ} [NeZero u] [NeZero v] [NeZero w]
    {hm : 2 ≤ m} (he : 1 ≤ e) (he3 : e ≤ 3)
    (ε : DirichletCharacter ℂ u) (ψ : DirichletCharacter ℂ v)
    (hε : ε.IsPrimitive) (hψ : ψ.IsPrimitive) (hpar : ε (-1) * ψ (-1) = (-1 : ℂ) ^ (m : ℤ))
    (h2 : m = 2 → ε ≠ 1 ∨ ψ ≠ 1) {χ : DirichletCharacter ℂ w} (hB : χ.generalizedBernoulli m ≠ 0)
    (hu1 : u = 1 → ψ.generalizedBernoulli m = χ.generalizedBernoulli m)
    {htuv : t * (u * v) ∣ 12} :
    ModularForm.twist (indDivPow e) (by decide : 48 * 8 ∣ 3072) (by decide : 8 * 8 ∣ 3072)
        ((paperEis (N := 12) m t hm ε ψ htuv (χ.generalizedBernoulli m)).restrict
          (Gamma1_map_le_Gamma1_map_of_dvd (by decide : 12 ∣ 48))) ∈
      eisensteinSubmodule (by omega : (2 : ℤ) ≤ m) := by
  rw [restrict_paperEis_eq hm (by decide : 12 ∣ 48) ε ψ h2 hpar hψ hB hu1 htuv]
  exact twist_indDivPow_paperEis_mem hm he he3 (by decide) (by decide) ε ψ hε hψ hpar h2 hB hu1
    _ ((mul_dvd_mul_left 16 htuv).trans (by decide : 16 * 12 ∣ 3072))

private lemma twist_correctedE2At_48_of_12 {d e : ℕ} (he : 1 ≤ e) (he3 : e ≤ 3) {hd : d ∣ 12} :
    ModularForm.twist (indDivPow e) (by decide : 48 * 8 ∣ 3072) (by decide : 8 * 8 ∣ 3072)
        ((correctedE2At 12 d hd).restrict
          (Gamma1_map_le_Gamma1_map_of_dvd (by decide : 12 ∣ 48))) ∈
      eisensteinSubmodule (k := 2) (le_refl 2) := by
  rw [restrict_correctedE2At_eq (by decide : 12 ∣ 48)]
  exact twist_indDivPow_correctedE2At_mem he he3 (by decide) (by decide) _
    ((mul_dvd_mul_left 16 hd).trans (by decide : 16 * 12 ∣ 3072))

private lemma twist_levelRaise_paperEis_12 {u v w m t e : ℕ} [NeZero u] [NeZero v] [NeZero w]
    {hm : 2 ≤ m} (he : 1 ≤ e) (he3 : e ≤ 3)
    (ε : DirichletCharacter ℂ u) (ψ : DirichletCharacter ℂ v)
    (hε : ε.IsPrimitive) (hψ : ψ.IsPrimitive) (hpar : ε (-1) * ψ (-1) = (-1 : ℂ) ^ (m : ℤ))
    (h2 : m = 2 → ε ≠ 1 ∨ ψ ≠ 1) {χ : DirichletCharacter ℂ w} (hB : χ.generalizedBernoulli m ≠ 0)
    (hu1 : u = 1 → ψ.generalizedBernoulli m = χ.generalizedBernoulli m)
    {htuv : t * (u * v) ∣ 12} :
    ModularForm.twist (indDivPow e) (by decide : 48 * 8 ∣ 3072) (by decide : 8 * 8 ∣ 3072)
        (TauCeti.ModularForm.levelRaise 4 (TauCeti.Gamma1_map_le_conjAct_scaleGL 12 4)
          (paperEis (N := 12) m t hm ε ψ htuv (χ.generalizedBernoulli m))) ∈
      eisensteinSubmodule (by omega : (2 : ℤ) ≤ m) := by
  rw [levelRaise_four_paperEis_eq hm ε ψ h2 hpar hψ hB hu1 htuv]
  have h48 : 16 * (4 * t * (u * v)) ∣ 3072 := by
    obtain ⟨q, hq⟩ := htuv
    exact ⟨4 * q, by rw [show (3072 : ℕ) = 256 * 12 by decide, hq]; ring⟩
  exact twist_indDivPow_paperEis_mem hm he he3 (by decide) (by decide) ε ψ hε hψ hpar h2 hB hu1
    _ h48

private lemma twist_correctedE2At_48 {d e : ℕ} (he : 1 ≤ e) (he3 : e ≤ 3) {hd : d ∣ 4 * 12} :
    ModularForm.twist (indDivPow e) (by decide : 48 * 8 ∣ 3072) (by decide : 8 * 8 ∣ 3072)
        (correctedE2At (4 * 12) d hd) ∈
      eisensteinSubmodule (k := 2) (le_refl 2) :=
  twist_indDivPow_correctedE2At_mem he he3 (by decide) (by decide) hd
    ((mul_dvd_mul_left 16 hd).trans (by decide : 16 * (4 * 12) ∣ 3072))

/-! ### Eisenstein-Subspace Closure of Twisted `phiEis` and Its `levelRaise 4` Difference -/

private lemma even_half_ge_two {a b : ℕ} (hab4 : 4 ≤ a + b) (hab : Even (a + b)) :
    (2 : ℤ) ≤ (a + b : ℤ) / 2 := by
  obtain ⟨t, ht⟩ := hab; omega

private lemma linearMap_phiEis_mem_eisensteinSubmodule {L : ℕ} [NeZero L] {a b : ℕ}
    (hab4 : 4 ≤ a + b) (hab : Even (a + b))
    (F : ∀ {k : ℤ}, ModularForm ((Gamma1 12).map (mapGL ℝ)) k →
      ModularForm ((Gamma1 L).map (mapGL ℝ)) k)
    (hadd : ∀ {k : ℤ} (f g : ModularForm ((Gamma1 12).map (mapGL ℝ)) k), F (f + g) = F f + F g)
    (hsub : ∀ {k : ℤ} (f g : ModularForm ((Gamma1 12).map (mapGL ℝ)) k), F (f - g) = F f - F g)
    (hsmul : ∀ {k : ℤ} (c : ℂ) (f : ModularForm ((Gamma1 12).map (mapGL ℝ)) k),
      F (c • f) = c • F f)
    (hmcast : ∀ {k₁ k₂ : ℤ} (h : k₁ = k₂) (f : ModularForm ((Gamma1 12).map (mapGL ℝ)) k₁),
      F (ModularForm.mcast h f) = ModularForm.mcast h (F f))
    (hEis : ∀ {u v w m t : ℕ} [NeZero u] [NeZero v] [NeZero w] {hm : 2 ≤ m}
      (ε : DirichletCharacter ℂ u) (ψ : DirichletCharacter ℂ v)
      (_ : ε.IsPrimitive) (_ : ψ.IsPrimitive) (_ : ε (-1) * ψ (-1) = (-1 : ℂ) ^ (m : ℤ))
      (_ : m = 2 → ε ≠ 1 ∨ ψ ≠ 1) {χ : DirichletCharacter ℂ w} (_ : χ.generalizedBernoulli m ≠ 0)
      (_ : u = 1 → ψ.generalizedBernoulli m = χ.generalizedBernoulli m) {htuv : t * (u * v) ∣ 12},
      F (paperEis (N := 12) m t hm ε ψ htuv (χ.generalizedBernoulli m)) ∈
        eisensteinSubmodule (by omega : (2 : ℤ) ≤ m))
    (hE2 : ∀ {d : ℕ} {hd : d ∣ 12},
      F (correctedE2At 12 d hd) ∈ eisensteinSubmodule (k := 2) (le_refl 2)) :
    F (phiEis a b hab4 hab) ∈ eisensteinSubmodule (even_half_ge_two hab4 hab) := by
  rw [phiEis_def]
  obtain ⟨t, ht⟩ := even_iff_two_dvd.mp hab
  split_ifs with ha h4 h4
  · rw [phiEis1_def]
    split_ifs with hab8
    · rw [phiEis1_ge4_def]; dsimp only; rw [hmcast]
      refine mcast_mem_eisensteinSubmodule (by omega) (by omega) _ ?_
      simp only [hadd, hsmul]
      have hpar := parity_even_chi1 ((a + b) / 4)
      have hB := chi1_generalizedBernoulli_ne_zero (k := (a + b) / 4) (by omega)
      have hm_ne : 2 * ((a + b) / 4) ≠ 2 := by omega
      repeat (first | apply Submodule.add_mem | apply Submodule.smul_mem |
        exact hEis chi1 chi1 chi1_isPrimitive chi1_isPrimitive hpar
          (fun h ↦ absurd h hm_ne) hB (fun _ ↦ rfl))
    · rw [phiEis1_wt2_def]; dsimp only; rw [hmcast]
      refine mcast_mem_eisensteinSubmodule (le_refl 2) (by omega) _ ?_
      simp only [hadd, hsmul]
      repeat (first | apply Submodule.add_mem | apply Submodule.smul_mem | exact hE2)
  · rw [phiEis4_def]; dsimp only; rw [hmcast]
    refine mcast_mem_eisensteinSubmodule (by omega) (by omega) _ ?_
    simp only [hadd, hsub, hsmul]
    obtain ⟨hp1, hp2⟩ := parity_odd_chiNeg4 ((a + b - 2) / 4)
    have hB := chiNeg4_generalizedBernoulli_ne_zero ((a + b - 2) / 4)
    repeat (first | apply Submodule.sub_mem | apply Submodule.add_mem |
      apply Submodule.smul_mem |
      exact hEis chi1 chiNeg4 chi1_isPrimitive chiNeg4_isPrimitive hp1
        (fun _ ↦ Or.inr chiNeg4_ne_one) hB (fun _ ↦ rfl) |
      exact hEis chiNeg4 chi1 chiNeg4_isPrimitive chi1_isPrimitive hp2
        (fun _ ↦ Or.inl chiNeg4_ne_one) hB (fun h ↦ absurd h (by decide)))
  · rw [phiEis12_def]; dsimp only; rw [hmcast]
    refine mcast_mem_eisensteinSubmodule (by omega) (by omega) _ ?_
    simp only [hadd, hsmul]
    obtain ⟨hp1, hp2, hp3, hp4⟩ := parity_even_chi12 ((a + b) / 4)
    have hB := chi12_generalizedBernoulli_ne_zero (k := (a + b) / 4) (by omega)
    repeat (first | apply Submodule.add_mem | apply Submodule.smul_mem |
      exact hEis chi1 chi12 chi1_isPrimitive chi12_isPrimitive hp1
        (fun _ ↦ Or.inr chi12_ne_one) hB (fun _ ↦ rfl) |
      exact hEis chiNeg3 chiNeg4 chiNeg3_isPrimitive chiNeg4_isPrimitive hp2
        (fun _ ↦ Or.inl chiNeg3_ne_one) hB (fun h ↦ absurd h (by decide)) |
      exact hEis chiNeg4 chiNeg3 chiNeg4_isPrimitive chiNeg3_isPrimitive hp3
        (fun _ ↦ Or.inl chiNeg4_ne_one) hB (fun h ↦ absurd h (by decide)) |
      exact hEis chi12 chi1 chi12_isPrimitive chi1_isPrimitive hp4
        (fun _ ↦ Or.inl chi12_ne_one) hB (fun h ↦ absurd h (by decide)))
  · rw [phiEis3_def]; dsimp only; rw [hmcast]
    refine mcast_mem_eisensteinSubmodule (by omega) (by omega) _ ?_
    simp only [hadd, hsub, hsmul]
    obtain ⟨hp1, hp2⟩ := parity_odd_chiNeg3 ((a + b - 2) / 4)
    have hB := chiNeg3_generalizedBernoulli_ne_zero ((a + b - 2) / 4)
    repeat (first | apply Submodule.sub_mem | apply Submodule.add_mem |
      apply Submodule.smul_mem |
      exact hEis chi1 chiNeg3 chi1_isPrimitive chiNeg3_isPrimitive hp1
        (fun _ ↦ Or.inr chiNeg3_ne_one) hB (fun _ ↦ rfl) |
      exact hEis chiNeg3 chi1 chiNeg3_isPrimitive chi1_isPrimitive hp2
        (fun _ ↦ Or.inl chiNeg3_ne_one) hB (fun h ↦ absurd h (by decide)))

private lemma twist_indDivPow_phiEis_mem {a b e : ℕ} (hab4 : 4 ≤ a + b) (hab : Even (a + b))
    (he : 1 ≤ e) (he3 : e ≤ 3) :
    ModularForm.twist (indDivPow e) (by decide : 12 * 8 ∣ 768) (by decide : 8 * 8 ∣ 768)
        (phiEis a b hab4 hab) ∈
      eisensteinSubmodule (even_half_ge_two hab4 hab) :=
  linearMap_phiEis_mem_eisensteinSubmodule hab4 hab
    (fun f ↦ ModularForm.twist (indDivPow e) (by decide : 12 * 8 ∣ 768)
      (by decide : 8 * 8 ∣ 768) f)
    (fun f g ↦ twist_add_right _ _ _ f g) (fun f g ↦ twist_sub_right _ _ _ f g)
    (fun c f ↦ twist_smul_right _ _ _ c f) (fun h f ↦ by rw [twist_mcast])
    (fun ε ψ hε hψ hpar h2 ↦ twist_paperEis_12 he he3 ε ψ hε hψ hpar h2)
    (twist_correctedE2At_12 he he3)

private lemma twist_indDiv2Chi4_phiEis_mem {a b : ℕ} (hab4 : 4 ≤ a + b) (hab : Even (a + b))
    (h4not : ¬ 4 ∣ a + 3 * b) :
    ModularForm.twist indDiv2Chi4 (by decide : 12 * 8 ∣ 768) (by decide : 8 * 8 ∣ 768)
        (phiEis a b hab4 hab) ∈
      eisensteinSubmodule (even_half_ge_two hab4 hab) := by
  rw [phiEis_def]
  obtain ⟨t, ht⟩ := even_iff_two_dvd.mp hab
  have h14 : ∀ x : ℕ, ¬ 2 ∣ x →
      chi1 (x : ZMod 1) * chiNeg4 (x : ZMod 4) = chiNeg4 (x : ZMod 4) :=
    fun x _ ↦ by rw [chi1_apply, one_mul]
  have h44 : ∀ x : ℕ, ¬ 2 ∣ x →
      chiNeg4 (x : ZMod 4) * chiNeg4 (x : ZMod 4) = chi1 (x : ZMod 1) :=
    fun x hx ↦ by rw [chiNeg4_natCast_sq_of_odd hx, chi1_apply]
  split_ifs with ha h4 h4
  · exfalso; obtain ⟨k, hk⟩ := h4; obtain ⟨m, hm⟩ := ha
    exact h4not ⟨k + (a + b - a) / 2, by omega⟩
  · rw [phiEis4_def]; dsimp only; rw [twist_mcast]
    refine mcast_mem_eisensteinSubmodule (by omega) (by omega) _ ?_
    simp only [twist_add_right, twist_sub_right, twist_smul_right]
    obtain ⟨hp1, hp2⟩ := parity_odd_chiNeg4 ((a + b - 2) / 4)
    have hB := chiNeg4_generalizedBernoulli_ne_zero ((a + b - 2) / 4)
    repeat (first | apply Submodule.sub_mem | apply Submodule.add_mem |
      apply Submodule.smul_mem |
      exact twist_indDiv2Chi4_paperEis_12 chi1 chiNeg4 chiNeg4 chi1 (by decide) rfl
        chiNeg4_isPrimitive chiNeg4_isPrimitive chi1_isPrimitive hp1 hp2
        (fun _ ↦ Or.inr chiNeg4_ne_one) (fun _ ↦ Or.inl chiNeg4_ne_one) hB
        (fun h ↦ absurd h (by decide)) (by rw [chiNeg4_two, zero_mul]) h14 h44 |
      exact twist_indDiv2Chi4_paperEis_12 chiNeg4 chi1 chi1 chiNeg4 (by decide) rfl
        chi1_isPrimitive chi1_isPrimitive chiNeg4_isPrimitive hp2 hp1
        (fun _ ↦ Or.inl chiNeg4_ne_one) (fun _ ↦ Or.inr chiNeg4_ne_one) hB
        (fun _ ↦ rfl) (by rw [chiNeg4_two, mul_zero]) h44 h14)
  · rw [phiEis12_def]; dsimp only; rw [twist_mcast]
    refine mcast_mem_eisensteinSubmodule (by omega) (by omega) _ ?_
    simp only [twist_add_right, twist_smul_right]
    obtain ⟨hp1, hp2, hp3, hp4⟩ := parity_even_chi12 ((a + b) / 4)
    have hB := chi12_generalizedBernoulli_ne_zero (k := (a + b) / 4) (by omega)
    have h34 : ∀ x : ℕ, ¬ 2 ∣ x →
        chiNeg3 (x : ZMod 3) * chiNeg4 (x : ZMod 4) = chi12 (x : ZMod 12) :=
      fun x _ ↦ (chi12_natCast x).symm
    have h124 : ∀ x : ℕ, ¬ 2 ∣ x →
        chi12 (x : ZMod 12) * chiNeg4 (x : ZMod 4) = chiNeg3 (x : ZMod 3) :=
      fun x hx ↦ by rw [chi12_natCast, mul_assoc, chiNeg4_natCast_sq_of_odd hx, mul_one]
    repeat (first | apply Submodule.add_mem | apply Submodule.smul_mem |
      exact twist_indDiv2Chi4_paperEis_12 chi1 chi12 chiNeg4 chiNeg3 (by decide) rfl
        chiNeg4_isPrimitive chi12_isPrimitive chiNeg3_isPrimitive hp1 hp3
        (fun _ ↦ Or.inr chi12_ne_one) (fun _ ↦ Or.inl chiNeg4_ne_one) hB
        (fun h ↦ absurd h (by decide)) (by rw [chiNeg4_two, zero_mul]) h14 h124 |
      exact twist_indDiv2Chi4_paperEis_12 chiNeg3 chiNeg4 chi12 chi1 (by decide) rfl
        chi12_isPrimitive chiNeg4_isPrimitive chi1_isPrimitive hp2 hp4
        (fun _ ↦ Or.inl chiNeg3_ne_one) (fun _ ↦ Or.inl chi12_ne_one) hB
        (fun h ↦ absurd h (by decide)) (by rw [chi12_two, zero_mul]) h34 h44 |
      exact twist_indDiv2Chi4_paperEis_12 chiNeg4 chiNeg3 chi1 chi12 (by decide) rfl
        chi1_isPrimitive chiNeg3_isPrimitive chi12_isPrimitive hp3 hp1
        (fun _ ↦ Or.inl chiNeg4_ne_one) (fun _ ↦ Or.inr chi12_ne_one) hB
        (fun _ ↦ rfl) (by rw [chi12_two, mul_zero]) h44 h34 |
      exact twist_indDiv2Chi4_paperEis_12 chi12 chi1 chiNeg3 chiNeg4 (by decide) rfl
        chiNeg3_isPrimitive chi1_isPrimitive chiNeg4_isPrimitive hp4 hp2
        (fun _ ↦ Or.inl chi12_ne_one) (fun _ ↦ Or.inl chiNeg3_ne_one) hB
        (fun h ↦ absurd h (by decide)) (by rw [chiNeg4_two, mul_zero]) h124 h14)
  · exfalso
    obtain ⟨m, rfl⟩ := Nat.not_even_iff_odd.mp ha
    exact h4not (by omega)

private lemma twist_indicatorMod8_phiEis_mem {a b : ℕ} (hab4 : 4 ≤ a + b) (hab : Even (a + b)) :
    ModularForm.twist (indicatorMod8 (a + 3 * b))
        (by decide : 12 * 8 ∣ 768) (by decide : 8 * 8 ∣ 768) (phiEis a b hab4 hab) ∈
      eisensteinSubmodule (even_half_ge_two hab4 hab) := by
  have hev : Even (a + 3 * b) := by
    obtain ⟨t, ht⟩ := hab; exact ⟨t + b, by omega⟩
  rcases indicatorMod8_decomp_even hev with ⟨_, h⟩ | ⟨_, h⟩ | ⟨hmod, h⟩ | ⟨hmod, h⟩
  · rw [h]
    exact twist_indDivPow_phiEis_mem hab4 hab (by decide) (by decide)
  · rw [h, twist_sub_left]
    exact Submodule.sub_mem _
      (twist_indDivPow_phiEis_mem hab4 hab (by decide) (by decide))
      (twist_indDivPow_phiEis_mem hab4 hab (by decide) (by decide))
  · have h4not : ¬ 4 ∣ a + 3 * b := by omega
    rw [h, twist_smul_left, twist_add_left, twist_sub_left]
    exact Submodule.smul_mem _ _ (Submodule.add_mem _ (Submodule.sub_mem _
      (twist_indDivPow_phiEis_mem hab4 hab (by decide) (by decide))
      (twist_indDivPow_phiEis_mem hab4 hab (by decide) (by decide)))
      (twist_indDiv2Chi4_phiEis_mem hab4 hab h4not))
  · have h4not : ¬ 4 ∣ a + 3 * b := by omega
    rw [h, twist_smul_left, twist_sub_left, twist_sub_left]
    exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.sub_mem _
      (twist_indDivPow_phiEis_mem hab4 hab (by decide) (by decide))
      (twist_indDivPow_phiEis_mem hab4 hab (by decide) (by decide)))
      (twist_indDiv2Chi4_phiEis_mem hab4 hab h4not))

private lemma twist_indDivPow_phiEis_restrict_mem {a b e : ℕ}
    (hab4 : 4 ≤ a + b) (hab : Even (a + b)) (he : 1 ≤ e) (he3 : e ≤ 3) :
    ModularForm.twist (indDivPow e) (by decide : 48 * 8 ∣ 3072) (by decide : 8 * 8 ∣ 3072)
        ((phiEis a b hab4 hab).restrict (Gamma1_map_le_Gamma1_map_of_dvd (by decide : 12 ∣ 48))) ∈
      eisensteinSubmodule (even_half_ge_two hab4 hab) :=
  linearMap_phiEis_mem_eisensteinSubmodule hab4 hab
    (fun f ↦ ModularForm.twist (indDivPow e) (by decide : 48 * 8 ∣ 3072)
      (by decide : 8 * 8 ∣ 3072)
      (f.restrict (Gamma1_map_le_Gamma1_map_of_dvd (by decide : 12 ∣ 48))))
    (fun f g ↦ by rw [restrict_add_form, twist_add_right])
    (fun f g ↦ by rw [restrict_sub_form, twist_sub_right])
    (fun c f ↦ by rw [restrict_smul_form, twist_smul_right])
    (fun h f ↦ by rw [restrict_mcast, twist_mcast])
    (fun ε ψ hε hψ hpar h2 ↦ twist_restrict_paperEis_12 he he3 ε ψ hε hψ hpar h2)
    (twist_correctedE2At_48_of_12 he he3)

private lemma twist_indDivPow_phiEis_levelRaise_mem {a b e : ℕ}
    (hab4 : 4 ≤ a + b) (hab : Even (a + b)) (he : 1 ≤ e) (he3 : e ≤ 3) :
    ModularForm.twist (indDivPow e) (by decide : 48 * 8 ∣ 3072) (by decide : 8 * 8 ∣ 3072)
        (TauCeti.ModularForm.levelRaise 4 (TauCeti.Gamma1_map_le_conjAct_scaleGL 12 4)
          (phiEis a b hab4 hab)) ∈
      eisensteinSubmodule (even_half_ge_two hab4 hab) :=
  linearMap_phiEis_mem_eisensteinSubmodule hab4 hab
    (fun f ↦ ModularForm.twist (indDivPow e) (by decide : 48 * 8 ∣ 3072)
      (by decide : 8 * 8 ∣ 3072)
      (TauCeti.ModularForm.levelRaise 4 (TauCeti.Gamma1_map_le_conjAct_scaleGL 12 4) f))
    (fun f g ↦ by rw [levelRaise_add_form, twist_add_right])
    (fun f g ↦ by rw [levelRaise_sub_form, twist_sub_right])
    (fun c f ↦ by rw [levelRaise_smul_form, twist_smul_right])
    (fun h f ↦ by rw [levelRaise_mcast, twist_mcast])
    (fun ε ψ hε hψ hpar h2 ↦ twist_levelRaise_paperEis_12 he he3 ε ψ hε hψ hpar h2)
    (by
      intro d hd
      rw [levelRaise_four_correctedE2At_eq hd, twist_smul_right, twist_sub_right]
      exact Submodule.smul_mem _ _ (Submodule.sub_mem _
        (twist_correctedE2At_48 he he3) (twist_correctedE2At_48 he he3)))

private lemma twist_indDivPow_phiEis_restrict_sub_levelRaise_mem {a b e : ℕ}
    (hab4 : 4 ≤ a + b) (hab : Even (a + b)) (he : 1 ≤ e) (he3 : e ≤ 3) :
    ModularForm.twist (indDivPow e) (by decide : 48 * 8 ∣ 3072) (by decide : 8 * 8 ∣ 3072)
        ((phiEis a b hab4 hab).restrict (Gamma1_map_le_Gamma1_map_of_dvd (by decide : 12 ∣ 48)) -
          TauCeti.ModularForm.levelRaise 4 (TauCeti.Gamma1_map_le_conjAct_scaleGL 12 4)
            (phiEis a b hab4 hab)) ∈
      eisensteinSubmodule (even_half_ge_two hab4 hab) := by
  rw [twist_sub_right]
  exact Submodule.sub_mem _
    (twist_indDivPow_phiEis_restrict_mem hab4 hab he he3)
    (twist_indDivPow_phiEis_levelRaise_mem hab4 hab he he3)

private lemma twist_indicatorMod8_phiEis_sub_levelRaise_mem {a b : ℕ} (hab4 : 4 ≤ a + b)
    (hab : Even (a + b)) (h4 : 4 ∣ a + 3 * b) :
    ModularForm.twist (indicatorMod8 (a + 3 * b))
        (by decide : 48 * 8 ∣ 3072) (by decide : 8 * 8 ∣ 3072)
        ((phiEis a b hab4 hab).restrict (Gamma1_map_le_Gamma1_map_of_dvd (by decide : 12 ∣ 48)) -
          TauCeti.ModularForm.levelRaise 4 (TauCeti.Gamma1_map_le_conjAct_scaleGL 12 4)
            (phiEis a b hab4 hab)) ∈
      eisensteinSubmodule (even_half_ge_two hab4 hab) := by
  have hev : Even (a + 3 * b) := by obtain ⟨t, ht⟩ := hab; exact ⟨t + b, by omega⟩
  rcases indicatorMod8_decomp_even hev with ⟨_, h⟩ | ⟨_, h⟩ | ⟨hmod, _⟩ | ⟨hmod, _⟩
  · rw [h]
    exact twist_indDivPow_phiEis_restrict_sub_levelRaise_mem hab4 hab (by decide) (by decide)
  · rw [h, twist_sub_left]
    exact Submodule.sub_mem _
      (twist_indDivPow_phiEis_restrict_sub_levelRaise_mem hab4 hab (by decide) (by decide))
      (twist_indDivPow_phiEis_restrict_sub_levelRaise_mem hab4 hab (by decide) (by decide))
  · exfalso; omega
  · exfalso; omega

/-! ### Exact Fourier Coefficients of `f_{N^*}^E`, `f_N^E`, and `f_{\widetilde{N}}^E` -/

/-- The Eisenstein part of `f_{N^*}` equals `2^{a+b} · psi8Eis`. -/
theorem eisensteinPart_fNStarModForm {a b : ℕ} (hab4 : 4 ≤ a + b) (hab : Even (a + b)) :
    eisensteinPart (by obtain ⟨t, ht⟩ := hab; omega : (2 : ℤ) ≤ (a + b : ℤ) / 2)
        (fNStarModForm a b hab) =
      (2 : ℂ) ^ (a + b) • psi8Eis a b hab4 hab := by
  refine eisensteinPart_eq_of_mem_of_sub_cusp _
    (Submodule.smul_mem _ _ (psi8Eis_mem_eisensteinSubmodule hab4 hab)) ?_
  rw [fNStarModForm_def, ← smul_sub]
  exact Submodule.smul_mem _ _ (psi8ModForm_sub_psi8Eis_mem_cuspFormSubmodule a b hab4 hab)

/-- Exact Fourier coefficient `[8n + a + 3b] f_{N^*}^E = 2^{a+b} α_{8n + a + 3b}` (repaired
scaling relative to the printed display `(1.19)`). -/
theorem qExpansion_eisensteinPart_fNStarModForm_coeff {a b : ℕ} (hab4 : 4 ≤ a + b)
    (hab : Even (a + b)) (n : ℕ) :
    (qExpansion 1 (eisensteinPart
        (by obtain ⟨t, ht⟩ := hab; omega : (2 : ℤ) ≤ (a + b : ℤ) / 2)
        (fNStarModForm a b hab))).coeff (8 * n + a + 3 * b) =
      (2 : ℂ) ^ (a + b) * (alpha a b (8 * n + a + 3 * b) : ℂ) := by
  rw [eisensteinPart_fNStarModForm hab4 hab, qExpansion_smul_coeff, qExpansion_psi8Eis_coeff]

/-- Exact Fourier coefficient `[8n + a + 3b] f_N^E = β_{8n + a + 3b}` (repaired scaling relative
to the printed display `(1.19)`). -/
theorem qExpansion_eisensteinPart_fNModForm_coeff {a b : ℕ} (hab4 : 4 ≤ a + b)
    (hab : Even (a + b)) (n : ℕ) :
    (qExpansion 1 (eisensteinPart
        (by obtain ⟨t, ht⟩ := hab; omega : (2 : ℤ) ≤ (a + b : ℤ) / 2)
        (fNModForm a b hab))).coeff (8 * n + a + 3 * b) =
      (beta a b (8 * n + a + 3 * b) : ℂ) := by
  have heis : eisensteinPart (by obtain ⟨t, ht⟩ := hab; omega : (2 : ℤ) ≤ (a + b : ℤ) / 2)
        (fNModForm a b hab) =
      ModularForm.twist (indicatorMod8 (a + 3 * b))
        (by decide : 12 * 8 ∣ 768) (by decide : 8 * 8 ∣ 768) (phiEis a b hab4 hab) := by
    refine eisensteinPart_eq_of_mem_of_sub_cusp _ (twist_indicatorMod8_phiEis_mem hab4 hab) ?_
    rw [fNModForm_def, ← twist_sub_right]
    exact twist_mem_cuspFormSubmodule _ _ _
      (phiModForm_sub_phiEis_mem_cuspFormSubmodule a b hab4 hab)
  rw [heis, ModularForm.qExpansion_twist_coeff, indicatorMod8_natCast, qExpansion_phiEis_coeff]
  have hmod : 8 * n + a + 3 * b ≡ a + 3 * b [MOD 8] := by rw [Nat.ModEq]; omega
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd hmod h), one_mul]

/-- Exact Fourier coefficient
`[8n + a + 3b] f_{\widetilde{N}}^E = β_{8n + a + 3b} - β_{2n + (a + 3b)/4}` when `4 ∣ a + 3b`
(repaired scaling relative to the printed display `(1.19)`). -/
theorem qExpansion_eisensteinPart_fNTildeModForm_coeff {a b : ℕ} (hab4 : 4 ≤ a + b)
    (hab : Even (a + b)) (h4 : 4 ∣ a + 3 * b) (n : ℕ) :
    (qExpansion 1 (eisensteinPart
        (by obtain ⟨t, ht⟩ := hab; omega : (2 : ℤ) ≤ (a + b : ℤ) / 2)
        (fNTildeModForm a b hab))).coeff (8 * n + a + 3 * b) =
      (beta a b (8 * n + a + 3 * b) : ℂ) - (beta a b (2 * n + (a + 3 * b) / 4) : ℂ) := by
  have heis : eisensteinPart (by obtain ⟨t, ht⟩ := hab; omega : (2 : ℤ) ≤ (a + b : ℤ) / 2)
        (fNTildeModForm a b hab) =
      ModularForm.twist (indicatorMod8 (a + 3 * b))
        (by decide : 48 * 8 ∣ 3072) (by decide : 8 * 8 ∣ 3072)
        ((phiEis a b hab4 hab).restrict (Gamma1_map_le_Gamma1_map_of_dvd (by decide : 12 ∣ 48)) -
          TauCeti.ModularForm.levelRaise 4 (TauCeti.Gamma1_map_le_conjAct_scaleGL 12 4)
            (phiEis a b hab4 hab)) := by
    refine eisensteinPart_eq_of_mem_of_sub_cusp _
      (twist_indicatorMod8_phiEis_sub_levelRaise_mem hab4 hab h4) ?_
    rw [fNTildeModForm_def, ← twist_sub_right]
    refine twist_mem_cuspFormSubmodule _ _ _ ?_
    have hdiff : ((phiModForm a b hab).restrict
            (Gamma1_map_le_Gamma1_map_of_dvd (by decide : 12 ∣ 48)) -
          TauCeti.ModularForm.levelRaise 4 (TauCeti.Gamma1_map_le_conjAct_scaleGL 12 4)
            (phiModForm a b hab)) -
        ((phiEis a b hab4 hab).restrict
            (Gamma1_map_le_Gamma1_map_of_dvd (by decide : 12 ∣ 48)) -
          TauCeti.ModularForm.levelRaise 4 (TauCeti.Gamma1_map_le_conjAct_scaleGL 12 4)
            (phiEis a b hab4 hab)) =
        (phiModForm a b hab - phiEis a b hab4 hab).restrict
            (Gamma1_map_le_Gamma1_map_of_dvd (by decide : 12 ∣ 48)) -
          TauCeti.ModularForm.levelRaise 4 (TauCeti.Gamma1_map_le_conjAct_scaleGL 12 4)
            (phiModForm a b hab - phiEis a b hab4 hab) := by
      rw [restrict_sub_form, levelRaise_sub_form]; abel_nf
    rw [hdiff]
    have hc := phiModForm_sub_phiEis_mem_cuspFormSubmodule a b hab4 hab
    have hres_hc : (phiModForm a b hab - phiEis a b hab4 hab).restrict
          (Gamma1_map_le_Gamma1_map_of_dvd (by decide : 12 ∣ 48)) ∈
        ModularForm.cuspFormSubmodule ((Gamma1 48).map (mapGL ℝ)) ((a + b : ℤ) / 2) := by
      obtain ⟨g, hg⟩ := hc
      refine ⟨CuspForm.restrict (Gamma1_map_le_Gamma1_map_of_dvd (by decide : 12 ∣ 48)) g, ?_⟩
      ext τ
      exact congrFun (congrArg DFunLike.coe hg) τ
    have hlev_hc : TauCeti.ModularForm.levelRaise 4 (TauCeti.Gamma1_map_le_conjAct_scaleGL 12 4)
          (phiModForm a b hab - phiEis a b hab4 hab) ∈
        ModularForm.cuspFormSubmodule ((Gamma1 48).map (mapGL ℝ)) ((a + b : ℤ) / 2) := by
      have hN : ∀ {N₁ N₂ : ℕ} (h : N₁ = N₂)
          {f₁ : ModularForm ((Gamma1 N₁).map (mapGL ℝ)) ((a + b : ℤ) / 2)}
          {f₂ : ModularForm ((Gamma1 N₂).map (mapGL ℝ)) ((a + b : ℤ) / 2)},
          f₁ ∈ ModularForm.cuspFormSubmodule ((Gamma1 N₁).map (mapGL ℝ)) ((a + b : ℤ) / 2) →
          (∀ τ, f₂ τ = f₁ τ) →
          f₂ ∈ ModularForm.cuspFormSubmodule ((Gamma1 N₂).map (mapGL ℝ)) ((a + b : ℤ) / 2) := by
        rintro N₁ _ rfl f₁ f₂ hf hfeq
        have : f₂ = f₁ := by ext τ; exact hfeq τ
        rwa [this]
      exact hN (by decide : 4 * 12 = 48) (levelRaise_mem_cuspFormSubmodule (d := 4) hc)
        fun _ ↦ rfl
    exact Submodule.sub_mem _ hres_hc hlev_hc
  rw [heis, ModularForm.qExpansion_twist_coeff, indicatorMod8_natCast, qExpansion_sub_coeff,
    ModularForm.coe_restrict, qExpansion_phiEis_coeff,
    TauCeti.ModularForm.qExpansion_levelRaise_coeff_Gamma1, qExpansion_phiEis_coeff]
  have hmod : 8 * n + a + 3 * b ≡ a + 3 * b [MOD 8] := by rw [Nat.ModEq]; omega
  have hdiv4 : 4 ∣ 8 * n + a + 3 * b := by obtain ⟨q, hq⟩ := h4; exact ⟨2 * n + q, by omega⟩
  have hq : (8 * n + a + 3 * b) / 4 = 2 * n + (a + 3 * b) / 4 := by omega
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd hmod h), one_mul,
    ite_eq_left_iff.mpr (fun h ↦ absurd hdiv4 h), hq]

private lemma sigmaTwistedRat_one_chi1 (m : ℕ) :
    sigmaTwistedRat 1 chi1Rat chi1Rat m = (σ 1 m : ℚ) := by
  rw [sigmaTwistedRat_def, ArithmeticFunction.sigma_apply]
  simp

private lemma sigmaTwistedRat_one_one (m : ℕ) :
    sigmaTwistedRat 1 (1 : DirichletCharacter ℚ 1) (1 : DirichletCharacter ℚ 1) m =
      (σ 1 m : ℚ) := by
  rw [← chi1Rat_eq_one]; exact sigmaTwistedRat_one_chi1 m

/-- Counterexample to the printed scaling in `(1.19)` (`main.tex:777-778`): at `(a, b) = (4, 0)`
and `n = 0`, `[4] f_{N^*}^E = 16 ≠ 1 = α_4`, `[4] f_N^E = 24 ≠ 24 / 16 = β_4 / 2^4`, and
`[4] f_{\widetilde{N}}^E = 16 ≠ 1 = (β_4 - β_1) / 2^4`. All three equations in `(1.19)` differ from
the canonical generating functions `f_{N^*}`, `f_N`, `f_{\widetilde{N}}` by a uniform factor of
`2^{a+b}`, which cancels out in the proportionality identities. -/
theorem eq_relations_printed_counterexample :
    (qExpansion 1 (eisensteinPart (by decide : (2 : ℤ) ≤ (4 + 0 : ℤ) / 2)
        (fNStarModForm 4 0 (by decide)))).coeff 4 ≠ (alpha 4 0 4 : ℂ) ∧
    (qExpansion 1 (eisensteinPart (by decide : (2 : ℤ) ≤ (4 + 0 : ℤ) / 2)
        (fNModForm 4 0 (by decide)))).coeff 4 ≠ (beta 4 0 4 : ℂ) / (2 : ℂ) ^ (4 + 0) ∧
    (qExpansion 1 (eisensteinPart (by decide : (2 : ℤ) ≤ (4 + 0 : ℤ) / 2)
        (fNTildeModForm 4 0 (by decide)))).coeff 4 ≠
      ((beta 4 0 4 : ℂ) - (beta 4 0 1 : ℂ)) / (2 : ℂ) ^ (4 + 0) := by
  have h1 := qExpansion_eisensteinPart_fNStarModForm_coeff (a := 4) (b := 0) (by decide)
    (by decide) 0
  have h2 := qExpansion_eisensteinPart_fNModForm_coeff (a := 4) (b := 0) (by decide)
    (by decide) 0
  have h3 := qExpansion_eisensteinPart_fNTildeModForm_coeff (a := 4) (b := 0) (by decide)
    (by decide) (by decide) 0
  have hB2 := chi1Rat_generalizedBernoulli_two
  have hα : alpha 4 0 4 = 1 := by
    rw [alpha_of_even_four_dvd (by decide) (by decide) (by decide) (by decide)]
    dsimp only
    rw [hB2, chi1Rat_eq_one]
    norm_num
  have hβ4 : beta 4 0 4 = 24 := by
    rw [beta_of_even_four_dvd (by decide) (by decide) (by decide) (by decide)]
    dsimp only
    rw [hB2, chi1Rat_eq_one]
    norm_num
    rw [sigmaTwistedRat_one_one, show σ 1 4 = 7 by decide]
    norm_num
  have hβ1 : beta 4 0 1 = 8 := by
    rw [beta_of_even_four_dvd (by decide) (by decide) (by decide) (by decide)]
    dsimp only
    rw [hB2, chi1Rat_eq_one, sigmaTwistedRat_one_one, show σ 1 1 = 1 by decide]
    norm_num
  simp only [mul_zero, zero_add, add_zero] at h1 h2 h3
  rw [show (4 : ℕ) / 4 = 1 by decide] at h3
  rw [h1, h2, h3, hα, hβ4, hβ1]
  refine ⟨?_, ?_, ?_⟩ <;> norm_num

/-! ### Theorem 1.4 (`alp_rels3`) -/

/-- **Theorem 1.4(i)** (`alp_rels3`): for `a, b : ℕ` with `4 ≤ a + b` even and `¬ 8 ∣ a + 3 * b`,
for all `n : ℕ`,
`[8n + a + 3b] f_{N^*}^E = limitRatioN a b · [8n + a + 3b] f_N^E`. -/
theorem theorem_alp_rels3_i {a b : ℕ} (hab4 : 4 ≤ a + b) (hab : Even (a + b))
    (h8 : ¬ 8 ∣ a + 3 * b) (n : ℕ) :
    (qExpansion 1 (eisensteinPart
        (by obtain ⟨t, ht⟩ := hab; omega : (2 : ℤ) ≤ (a + b : ℤ) / 2)
        (fNStarModForm a b hab))).coeff (8 * n + a + 3 * b) =
      (limitRatioN a b : ℂ) * (qExpansion 1 (eisensteinPart
        (by obtain ⟨t, ht⟩ := hab; omega : (2 : ℤ) ≤ (a + b : ℤ) / 2)
        (fNModForm a b hab))).coeff (8 * n + a + 3 * b) := by
  rw [qExpansion_eisensteinPart_fNStarModForm_coeff hab4 hab n,
    qExpansion_eisensteinPart_fNModForm_coeff hab4 hab n]
  have hR := alpha_eq_limitRatioN_mul_beta hab4 hab h8 n
  have h2R : (2 : ℝ) ^ (a + b) ≠ 0 := by positivity
  have hR' : (2 : ℝ) ^ (a + b) * (alpha a b (8 * n + a + 3 * b) : ℝ) =
      limitRatioN a b * (beta a b (8 * n + a + 3 * b) : ℝ) := by
    rw [hR]; field_simp
  exact_mod_cast hR'

/-- **Theorem 1.4(ii)** (`alp_rels3`): for `a, b : ℕ` with `4 ≤ a + b` even and `8 ∣ a + 3 * b`,
for all `n : ℕ` with `ν = (8 * n + a + 3 * b).factorization 2`,
`[8n + a + 3b] f_{N^*}^E = limitRatioNMod8 a b ν · [8n + a + 3b] f_N^E`. -/
theorem theorem_alp_rels3_ii {a b : ℕ} (hab4 : 4 ≤ a + b) (hab : Even (a + b))
    (h8 : 8 ∣ a + 3 * b) (n : ℕ) :
    (qExpansion 1 (eisensteinPart
        (by obtain ⟨t, ht⟩ := hab; omega : (2 : ℤ) ≤ (a + b : ℤ) / 2)
        (fNStarModForm a b hab))).coeff (8 * n + a + 3 * b) =
      (limitRatioNMod8 a b ((8 * n + a + 3 * b).factorization 2) : ℂ) *
        (qExpansion 1 (eisensteinPart
          (by obtain ⟨t, ht⟩ := hab; omega : (2 : ℤ) ≤ (a + b : ℤ) / 2)
          (fNModForm a b hab))).coeff (8 * n + a + 3 * b) := by
  rw [qExpansion_eisensteinPart_fNStarModForm_coeff hab4 hab n,
    qExpansion_eisensteinPart_fNModForm_coeff hab4 hab n]
  have hR := alpha_eq_limitRatioNMod8_mul_beta hab4 hab h8 n
  have h2R : (2 : ℝ) ^ (a + b) ≠ 0 := by positivity
  have hR' : (2 : ℝ) ^ (a + b) * (alpha a b (8 * n + a + 3 * b) : ℝ) =
      limitRatioNMod8 a b ((8 * n + a + 3 * b).factorization 2) *
        (beta a b (8 * n + a + 3 * b) : ℝ) := by
    rw [hR]; field_simp
  exact_mod_cast hR'

/-- **Theorem 1.4(iii)** (`alp_rels3`): for `a, b : ℕ` with `4 ≤ a + b` even and `4 ∣ a + 3 * b`,
for all `n : ℕ`,
`[8n + a + 3b] f_{N^*}^E = limitRatioNTilde a b · [8n + a + 3b] f_{\widetilde{N}}^E`. -/
theorem theorem_alp_rels3_iii {a b : ℕ} (hab4 : 4 ≤ a + b) (hab : Even (a + b))
    (h4 : 4 ∣ a + 3 * b) (n : ℕ) :
    (qExpansion 1 (eisensteinPart
        (by obtain ⟨t, ht⟩ := hab; omega : (2 : ℤ) ≤ (a + b : ℤ) / 2)
        (fNStarModForm a b hab))).coeff (8 * n + a + 3 * b) =
      (limitRatioNTilde a b : ℂ) * (qExpansion 1 (eisensteinPart
        (by obtain ⟨t, ht⟩ := hab; omega : (2 : ℤ) ≤ (a + b : ℤ) / 2)
        (fNTildeModForm a b hab))).coeff (8 * n + a + 3 * b) := by
  rw [qExpansion_eisensteinPart_fNStarModForm_coeff hab4 hab n,
    qExpansion_eisensteinPart_fNTildeModForm_coeff hab4 hab h4 n]
  have hR := alpha_eq_limitRatioNTilde_mul_beta_sub hab4 hab h4 n
  have h2R : (2 : ℝ) ^ (a + b) ≠ 0 := by positivity
  have hR' : (2 : ℝ) ^ (a + b) * (alpha a b (8 * n + a + 3 * b) : ℝ) =
      limitRatioNTilde a b *
        ((beta a b (8 * n + a + 3 * b) : ℝ) - (beta a b (2 * n + (a + 3 * b) / 4) : ℝ)) := by
    rw [hR]; field_simp
  exact_mod_cast hR'

end Papers.arxiv_2107_00787
