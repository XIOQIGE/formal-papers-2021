module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pinaki Prasad Kar, Priyabrat Gochhayat,
   "Zeros of quasi-orthogonal q-Laguerre polynomials", arXiv:2108.07517,
   https://arxiv.org/abs/2108.07517, DOI: https://doi.org/10.1016/j.jmaa.2021.125605. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_07517.Defs
public import Papers.arxiv_2108_07517.Polynomials
public import Papers.arxiv_2108_07517.Zeros
public import Papers.arxiv_2108_07517.Interlacing
public import Papers.arxiv_2108_07517.InterlacingShiftOne
public import Papers.arxiv_2108_07517.InterlacingShiftTwo

/-!
# Lower-Degree Shift-2 Interlacing for Quasi-Orthogonal $q$-Laguerre Polynomials

Formalization of Theorem 6 (``), Remark 2 (``, Case 1 discrepancy), and
Theorem 7 (``) of Kar and Gochhayat, "Zeros of quasi-orthogonal $q$-Laguerre
polynomials" (`arXiv:2108.07517v1`), establishing global interlacing between
`X * monicQLaguerre (n - 1) (δ + 2) q` and `monicQLaguerre n δ q`, coprimality of
`monicQLaguerre n δ q` with `monicQLaguerre (n - 1) (δ + 2) q` and
`monicQLaguerre (n - 2) (δ + 2) q`, positive-half-line interlacing of `monicQLaguerre n δ q`
and `monicQLaguerre (n - 2) (δ + 2) q`, and global interlacing of
`X * (X + C (qLaguerreParamC (n - 1) δ q)) * monicQLaguerre (n - 2) (δ + 2) q` with
`monicQLaguerre n δ q`. All proofs are under standard Lean axioms.

## Main declarations

- Theorem 6 (``): `monicQLaguerreZero_s3t3`, `monicQLaguerre_s3t3`.
- Remark 2 (``): `isCoprime_monicQLaguerre_sub_one_shift_two`,
  `isCoprime_monicQLaguerre_two_one_shift_two_witness`, `not_forall_not_isCoprime_s2r1`.
- Theorem 7 (``): `isCoprime_monicQLaguerre_sub_two_shift_two`,
  `monicQLaguerreZero_s3t4`, `monicQLaguerre_s3t4_Ioi`, `monicQLaguerre_s3t4`.

## Source correspondence

- `main.tex` (`arXiv:2108.07517v1`, ``):
  - `main.tex:406-435` (``): `monicQLaguerreZero_s3t3`, `monicQLaguerre_s3t3`.
  - `main.tex:436-440` (``): `isCoprime_monicQLaguerre_sub_one_shift_two`,
    `isCoprime_monicQLaguerre_two_one_shift_two_witness`, `not_forall_not_isCoprime_s2r1`.
  - `main.tex:443-500` (``): `isCoprime_monicQLaguerre_sub_two_shift_two`,
    `monicQLaguerreZero_s3t4`, `monicQLaguerre_s3t4_Ioi`, `monicQLaguerre_s3t4`.

## Formalization Notes

- Remark 2 (``, `main.tex:436-440`, `arXiv:2108.07517v1`) states that
  `monicQLaguerre n δ q` and `monicQLaguerre (n - 1) (δ + 2) q` cannot be coprime because any
  common zero would be a zero of `monicQLaguerre n (δ + 1) q`. In fact, `\eqref{s3t3e1}` and
  Theorem 6 (``) imply the opposite conclusion: they are always coprime for `1 ≤ n`,
  `-2 < δ < -1`, and `0 < q < 1` (`isCoprime_monicQLaguerre_sub_one_shift_two`), refuted
  explicitly by `isCoprime_monicQLaguerre_two_one_shift_two_witness` and
  `not_forall_not_isCoprime_s2r1`.
-/

public section

namespace Papers.arxiv_2108_07517

open Polynomial

/-! ### Private polynomial and root-isolation helpers -/

section Helpers

private lemma eval_ne_zero_of_isCoprime {f g : ℝ[X]} (hcop : IsCoprime f g) {r : ℝ}
    (hf : f.eval r = 0) : g.eval r ≠ 0 := fun hg ↦ by
  rcases hcop with ⟨u, v, huv⟩; have h1 := congrArg (eval r) huv; simp [hf, hg] at h1

private lemma z_mono {n : ℕ} {δ q : ℝ} (hδ₀ : -2 < δ) (hδ₁ : δ < -1) (hq₀ : 0 < q) (hq₁ : q < 1)
    {i j : Fin n} (h : i.val ≤ j.val) :
    monicQLaguerreZero n δ q i ≤ monicQLaguerreZero n δ q j :=
  (strictMono_monicQLaguerreZero_of_mem_Ioo n hδ₀ hδ₁ hq₀ hq₁).monotone h

private lemma X_sub_C_mul_props {f : ℝ[X]} {c : ℝ}
    (hf0 : f ≠ 0) (hf_sp : f.Splits) (hf_nd : f.roots.Nodup) (hc : c ∉ f.roots) :
    (X - C c) * f ≠ 0 ∧ ((X - C c) * f).Splits ∧ ((X - C c) * f).roots.Nodup ∧
      ((X - C c) * f).roots.toFinset = insert c f.roots.toFinset := by
  have hne : (X - C c) * f ≠ 0 := mul_ne_zero (X_sub_C_ne_zero c) hf0
  have hroots : ((X - C c) * f).roots = c ::ₘ f.roots := by
    rw [roots_mul hne, roots_X_sub_C, Multiset.singleton_add]
  exact ⟨hne, (Splits.X_sub_C c).mul hf_sp, hroots ▸ Multiset.nodup_cons.mpr ⟨hc, hf_nd⟩,
    by ext x; simp [hroots]⟩

private lemma X_mul_props {f : ℝ[X]}
    (hf0 : f ≠ 0) (hf_sp : f.Splits) (hf_nd : f.roots.Nodup) (h0 : (0 : ℝ) ∉ f.roots) :
    X * f ≠ 0 ∧ (X * f).Splits ∧ (X * f).roots.Nodup ∧
      (X * f).roots.toFinset = insert 0 f.roots.toFinset := by
  simpa only [C_0, sub_zero] using X_sub_C_mul_props hf0 hf_sp hf_nd h0

private lemma monicQLaguerreZero_mem_Ioo_of_eval_mul_neg {n : ℕ} {δ q : ℝ}
    {a b : Fin n → ℝ} (hab : ∀ i, a i < b i) (hsep : ∀ ⦃i j : Fin n⦄, i < j → b i ≤ a j)
    (hsign : ∀ i, (monicQLaguerre n δ q).eval (a i) * (monicQLaguerre n δ q).eval (b i) < 0) :
    ∀ i : Fin n, a i < monicQLaguerreZero n δ q i ∧ monicQLaguerreZero n δ q i < b i := by
  rcases splits_nodup_of_eval_mul_neg (degree_monicQLaguerre n δ q) hab hsep hsign with
    ⟨_, _, hcard, huniq, _⟩
  let rFn : Fin n → ℝ := fun i ↦ (huniq i).choose
  have hr_spec : ∀ i, rFn i ∈ (monicQLaguerre n δ q).roots ∧ rFn i ∈ Set.Ioo (a i) (b i) :=
    fun i ↦ (huniq i).choose_spec.1
  have hr_mono : StrictMono rFn := fun i j hij ↦
    ((hr_spec i).2.2.trans_le (hsep hij)).trans (hr_spec j).2.1
  have hr_eq : rFn = monicQLaguerreZero n δ q := by
    have h1 := Finset.orderEmbOfFin_unique hcard
      (fun i ↦ Multiset.mem_toFinset.mpr (hr_spec i).1) hr_mono
    ext i; rw [congrFun h1 i, monicQLaguerreZero_def]; simp only [hcard, ↓reduceDIte]
  exact fun i ↦ hr_eq ▸ (hr_spec i).2

private lemma fin_strictMono_of_lt_succ {k : ℕ} {f : Fin k → ℝ}
    (h : ∀ (i : Fin k) (hi : i.val + 1 < k), f i < f ⟨i.val + 1, hi⟩) : StrictMono f := by
  cases k with
  | zero => exact fun i ↦ Fin.elim0 i
  | succ m => exact Fin.strictMono_iff_lt_succ.mpr fun i ↦ h i.castSucc (Nat.succ_lt_succ i.isLt)

private lemma monicQLaguerreZero_cast {k₁ k₂ : ℕ} {δ q : ℝ} (hk : k₁ = k₂) (i : Fin k₁) :
    monicQLaguerreZero k₁ δ q i = monicQLaguerreZero k₂ δ q (i.cast hk) := by
  subst hk; rfl

end Helpers

/-! ### Theorem 6 (``): Interlacing of `z * L̃_{n-1}^{(δ+2)}` and `L̃_n^{(δ)}` -/

section Theorem6

/-- Zero inequalities for Theorem 6 (``): for `2 ≤ n`, `-2 < δ < -1`, and
`0 < q < 1`, `z_{1, n} < 0 < z_{2, n} < x_{1, n-1} < z_{3, n} < ⋯ < z_{n, n} < x_{n-1, n-1}`. -/
theorem monicQLaguerreZero_s3t3 {n : ℕ} {δ q : ℝ} (hn : 2 ≤ n)
    (hδ₀ : -2 < δ) (hδ₁ : δ < -1) (hq₀ : 0 < q) (hq₁ : q < 1) :
    monicQLaguerreZero n δ q ⟨0, by omega⟩ < 0 ∧
      0 < monicQLaguerreZero n δ q ⟨1, by omega⟩ ∧
      ∀ i : Fin (n - 1),
        monicQLaguerreZero n δ q ⟨i.val + 1, by omega⟩ <
            monicQLaguerreZero (n - 1) (δ + 2) q i ∧
          ∀ hi : i.val + 2 < n,
            monicQLaguerreZero (n - 1) (δ + 2) q i <
              monicQLaguerreZero n δ q ⟨i.val + 2, hi⟩ := by
  have hα₂ : -1 < δ + 2 := by linarith
  have hn1 : 1 ≤ n := by omega
  have hcont := monicQLaguerre_contiguous_s3t3e1 hn1 δ hq₀ hq₁.ne
  let K : ℝ := q ^ n * (1 - q ^ (δ + 1)) / (1 - q ^ n)
  have hq1_neg : 1 - q ^ (δ + 1) < 0 := by
    rw [show δ + 1 = -(-(δ + 1)) by ring, Real.rpow_neg hq₀.le]
    exact sub_neg.mpr ((one_lt_inv₀ (Real.rpow_pos_of_pos hq₀ _)).mpr
      (Real.rpow_lt_one hq₀.le hq₁ (by linarith)))
  have hqn_pos : 0 < 1 - q ^ n := sub_pos.mpr (pow_lt_one₀ hq₀.le hq₁ (by omega : n ≠ 0))
  have hK_neg : K < 0 :=
    div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (pow_pos hq₀ n) hq1_neg) hqn_pos
  have hlast_neg : (monicQLaguerre (n - 1) (δ + 2) q).eval
      (monicQLaguerreZero n δ q ⟨n - 1, by omega⟩) < 0 := by
    have hev := congrArg (eval (monicQLaguerreZero n δ q ⟨n - 1, by omega⟩)) hcont
    simp only [eval_add, eval_mul, eval_X, eval_C,
      eval_monicQLaguerreZero_of_mem_Ioo hδ₀ hδ₁ hq₀ hq₁, mul_zero] at hev
    have hs := eval_sign_shift_one_at_zero hδ₀ hδ₁ hq₀ hq₁ (⟨n - 1, by omega⟩ : Fin n)
    have hexp : n - (⟨n - 1, by omega⟩ : Fin n).val = 1 := by dsimp; omega
    rw [hexp, pow_one] at hs
    have hz_pos := monicQLaguerreZero_pos_of_pos_idx hδ₀ hδ₁ hq₀ hq₁
      (i := (⟨n - 1, by omega⟩ : Fin n)) (by dsimp; omega)
    have hK_mul_pos : 0 < K * (monicQLaguerre n (δ + 1) q).eval
        (monicQLaguerreZero n δ q ⟨n - 1, by omega⟩) :=
      mul_pos_of_neg_of_neg hK_neg (by linarith)
    nlinarith
  let M : ℝ := max (monicQLaguerreZero n δ q ⟨n - 1, by omega⟩)
    (monicQLaguerreZero (n - 1) (δ + 2) q ⟨n - 2, by omega⟩) + 1
  have hz_lt_M : monicQLaguerreZero n δ q ⟨n - 1, by omega⟩ < M :=
    lt_of_le_of_lt (le_max_left _ _) (lt_add_one _)
  have hM_pos : 0 < (monicQLaguerre (n - 1) (δ + 2) q).eval M := by
    refine eval_pos_of_monic_splits_nodup (monic_monicQLaguerre (n - 1) (δ + 2) q)
      (splits_monicQLaguerre_of_gt_neg_one (n - 1) hα₂ hq₀ hq₁)
      (nodup_roots_monicQLaguerre_of_gt_neg_one (n - 1) hα₂ hq₀ hq₁)
      (strictMono_monicQLaguerreZero_of_gt_neg_one (n - 1) hα₂ hq₀ hq₁)
      (fun _ ↦ mem_roots_monicQLaguerre_iff_of_gt_neg_one hα₂ hq₀ hq₁) fun j ↦ ?_
    have hle := (strictMono_monicQLaguerreZero_of_gt_neg_one (n - 1) hα₂ hq₀ hq₁).monotone
      (Fin.le_def.mpr (show j.val ≤ (⟨n - 2, by omega⟩ : Fin (n - 1)).val by
        have := j.isLt; dsimp; omega))
    exact hle.trans_lt (lt_of_le_of_lt (le_max_right _ _) (lt_add_one _))
  let a : Fin (n - 1) → ℝ := fun i ↦ monicQLaguerreZero n δ q ⟨i.val + 1, by omega⟩
  let b : Fin (n - 1) → ℝ := fun i ↦
    if hi : i.val + 2 < n then monicQLaguerreZero n δ q ⟨i.val + 2, hi⟩ else M
  have hab : ∀ i : Fin (n - 1), a i < b i := fun i ↦ by
    by_cases hi : i.val + 2 < n
    · simp only [a, b, hi, ↓reduceDIte]
      exact strictMono_monicQLaguerreZero_of_mem_Ioo n hδ₀ hδ₁ hq₀ hq₁
        (Fin.lt_def.mpr (by dsimp; omega))
    · have hieq : i.val + 1 = n - 1 := by have := i.isLt; omega
      simp only [a, b, hi, ↓reduceDIte, show (⟨i.val + 1, by omega⟩ : Fin n) =
        ⟨n - 1, by omega⟩ from Fin.ext hieq]
      exact hz_lt_M
  have hsep : ∀ ⦃i j : Fin (n - 1)⦄, i < j → b i ≤ a j := fun i j hij ↦ by
    have hij' : i.val < j.val := hij
    have hi : i.val + 2 < n := by have := j.isLt; omega
    simp only [a, b, hi, ↓reduceDIte]
    exact z_mono hδ₀ hδ₁ hq₀ hq₁ (by dsimp; omega)
  have hsign : ∀ i : Fin (n - 1),
      (monicQLaguerre (n - 1) (δ + 2) q).eval (a i) *
        (monicQLaguerre (n - 1) (δ + 2) q).eval (b i) < 0 := fun i ↦ by
    by_cases hi : i.val + 2 < n
    · simp only [a, b, hi, ↓reduceDIte]
      let u := monicQLaguerreZero n δ q ⟨i.val + 1, by omega⟩
      let v := monicQLaguerreZero n δ q ⟨i.val + 2, hi⟩
      have heu := congrArg (eval u) hcont
      have hev := congrArg (eval v) hcont
      have hu0 : (monicQLaguerre n δ q).eval u = 0 :=
        eval_monicQLaguerreZero_of_mem_Ioo hδ₀ hδ₁ hq₀ hq₁ _
      have hv0 : (monicQLaguerre n δ q).eval v = 0 :=
        eval_monicQLaguerreZero_of_mem_Ioo hδ₀ hδ₁ hq₀ hq₁ _
      simp only [eval_add, eval_mul, eval_X, eval_C, hu0, hv0] at heu hev
      have h1 : u * (monicQLaguerre (n - 1) (δ + 2) q).eval u =
          -K * (monicQLaguerre n (δ + 1) q).eval u := by dsimp [K]; linarith
      have h2 : v * (monicQLaguerre (n - 1) (δ + 2) q).eval v =
          -K * (monicQLaguerre n (δ + 1) q).eval v := by dsimp [K]; linarith
      have hprod : (u * v) * ((monicQLaguerre (n - 1) (δ + 2) q).eval u *
            (monicQLaguerre (n - 1) (δ + 2) q).eval v) =
          K ^ 2 * ((monicQLaguerre n (δ + 1) q).eval u *
            (monicQLaguerre n (δ + 1) q).eval v) := by
        linear_combination (v * (monicQLaguerre (n - 1) (δ + 2) q).eval v) * h1 +
          (-K * (monicQLaguerre n (δ + 1) q).eval u) * h2
      have hu_pos := monicQLaguerreZero_pos_of_pos_idx (n := n) hδ₀ hδ₁ hq₀ hq₁
        (i := ⟨i.val + 1, by omega⟩) (Nat.succ_pos i.val)
      have hv_pos := monicQLaguerreZero_pos_of_pos_idx (n := n) hδ₀ hδ₁ hq₀ hq₁
        (i := ⟨i.val + 2, hi⟩) (Nat.succ_pos (i.val + 1))
      have hsy := eval_mul_neg_shift_one_at_consec_zeros hδ₀ hδ₁ hq₀ hq₁
        ⟨i.val + 1, by omega⟩ hi
      have hneg : K ^ 2 * ((monicQLaguerre n (δ + 1) q).eval u *
          (monicQLaguerre n (δ + 1) q).eval v) < 0 :=
        mul_neg_of_pos_of_neg (sq_pos_of_neg hK_neg) hsy
      nlinarith [mul_pos hu_pos hv_pos]
    · have hieq : i.val + 1 = n - 1 := by have := i.isLt; omega
      simp only [a, b, hi, ↓reduceDIte, show (⟨i.val + 1, by omega⟩ : Fin n) =
        ⟨n - 1, by omega⟩ from Fin.ext hieq]
      exact mul_neg_of_neg_of_pos hlast_neg hM_pos
  have hIoo := monicQLaguerreZero_mem_Ioo_of_eval_mul_neg (n := n - 1) (δ := δ + 2) (q := q)
    hab hsep hsign
  refine ⟨monicQLaguerreZero_zero_lt_zero hn1 hδ₀ hδ₁ hq₀ hq₁,
    monicQLaguerreZero_pos_of_pos_idx hδ₀ hδ₁ hq₀ hq₁ (i := ⟨1, by omega⟩) Nat.zero_lt_one,
    fun i ↦ ⟨(hIoo i).1, fun hi ↦ ?_⟩⟩
  simpa only [b, hi, ↓reduceDIte] using (hIoo i).2

/-- Theorem 6 (``): for `2 ≤ n`, `-2 < δ < -1`, and `0 < q < 1`,
`X * monicQLaguerre (n - 1) (δ + 2) q` and `monicQLaguerre n δ q` strictly interlace on `ℝ`. -/
theorem monicQLaguerre_s3t3 {n : ℕ} {δ q : ℝ} (hn : 2 ≤ n)
    (hδ₀ : -2 < δ) (hδ₁ : δ < -1) (hq₀ : 0 < q) (hq₁ : q < 1) :
    StrictInterlaces (X * monicQLaguerre (n - 1) (δ + 2) q) (monicQLaguerre n δ q) := by
  have hα₂ : -1 < δ + 2 := by linarith
  have h0_not : (0 : ℝ) ∉ (monicQLaguerre (n - 1) (δ + 2) q).roots := fun h ↦
    (pos_of_mem_roots_monicQLaguerre_of_gt_neg_one hα₂ hq₀ hq₁ h).ne rfl
  rcases X_mul_props (monicQLaguerre_ne_zero (n - 1) (δ + 2) q)
    (splits_monicQLaguerre_of_gt_neg_one (n - 1) hα₂ hq₀ hq₁)
    (nodup_roots_monicQLaguerre_of_gt_neg_one (n - 1) hα₂ hq₀ hq₁) h0_not with
    ⟨hX0, hXsp, hXnd, hXfin⟩
  let a : Fin n → ℝ := fun k ↦
    if hk0 : k.val = 0 then 0 else monicQLaguerreZero (n - 1) (δ + 2) q ⟨k.val - 1, by omega⟩
  have ha_mono : StrictMono a := fin_strictMono_of_lt_succ fun k hk ↦ by
    by_cases hk0 : k.val = 0
    · simp only [a, hk0, ↓reduceDIte, zero_add, Nat.one_ne_zero, Nat.sub_self]
      exact monicQLaguerreZero_pos_of_gt_neg_one hα₂ hq₀ hq₁ ⟨0, by omega⟩
    · simp only [a, hk0, ↓reduceDIte, show ¬ (k.val + 1 = 0) by omega, Nat.add_sub_cancel]
      exact strictMono_monicQLaguerreZero_of_gt_neg_one (n - 1) hα₂ hq₀ hq₁
        (Fin.lt_def.mpr (by dsimp; omega))
  have ha_mem : ∀ x : ℝ,
      x ∈ (X * monicQLaguerre (n - 1) (δ + 2) q).roots.toFinset ↔ ∃ k : Fin n, a k = x := by
    intro x
    rw [hXfin, Finset.mem_insert, Multiset.mem_toFinset,
      mem_roots_monicQLaguerre_iff_of_gt_neg_one hα₂ hq₀ hq₁]
    refine ⟨?_, ?_⟩
    · rintro (rfl | ⟨i, rfl⟩)
      · exact ⟨⟨0, by omega⟩, by simp [a]⟩
      · exact ⟨⟨i.val + 1, by omega⟩, by simp [a]⟩
    · rintro ⟨k, rfl⟩
      by_cases hk0 : k.val = 0
      · exact Or.inl (by simp only [a, hk0, ↓reduceDIte])
      · exact Or.inr ⟨⟨k.val - 1, by omega⟩, by simp only [a, hk0, ↓reduceDIte]⟩
  rcases monicQLaguerreZero_s3t3 hn hδ₀ hδ₁ hq₀ hq₁ with ⟨hz0, hz1, hinter⟩
  rw [strictInterlaces_iff]
  refine ⟨hX0, monicQLaguerre_ne_zero n δ q, hXsp,
    splits_monicQLaguerre_of_mem_Ioo n hδ₀ hδ₁ hq₀ hq₁, hXnd,
    nodup_roots_monicQLaguerre_of_mem_Ioo n hδ₀ hδ₁ hq₀ hq₁, ?_⟩
  refine (strictInterlacesSets_of_strictMono_eq
    (strictMono_monicQLaguerreZero_of_mem_Ioo n hδ₀ hδ₁ hq₀ hq₁) ha_mono
    (fun x ↦ by
      rw [Multiset.mem_toFinset, mem_roots_monicQLaguerre_iff_of_mem_Ioo hδ₀ hδ₁ hq₀ hq₁])
    ha_mem ⟨fun k ↦ ?_, fun k hk ↦ ?_⟩).symm
  · by_cases hk0 : k.val = 0
    · rw [show k = ⟨0, by omega⟩ from Fin.ext hk0]; simpa only [a, ↓reduceDIte] using hz0
    · simp only [a, hk0, ↓reduceDIte]
      have hidx : (⟨(k.val - 1) + 1, by omega⟩ : Fin n) = k := Fin.ext (by dsimp; omega)
      rw [← hidx]
      exact (hinter ⟨k.val - 1, by omega⟩).1
  · by_cases hk0 : k.val = 0
    · have ha0 : a k = 0 := by simp only [a, hk0, ↓reduceDIte]
      have hz1' := hz1
      rw [show (⟨1, by omega⟩ : Fin n) = ⟨k.val + 1, hk⟩ from Fin.ext (by dsimp; omega)] at hz1'
      rw [ha0]; exact hz1'
    · simp only [a, hk0, ↓reduceDIte]
      have h2 := (hinter ⟨k.val - 1, by omega⟩).2 (by dsimp; omega)
      rw [show (⟨(k.val - 1) + 2, by omega⟩ : Fin n) = ⟨k.val + 1, hk⟩ from
        Fin.ext (by dsimp; omega)] at h2
      exact h2

end Theorem6

/-! ### Remark 2 (``): Coprimality of `L̃_n^{(δ)}` and `L̃_{n-1}^{(δ+2)}` -/

section Remark2

/-- Coprimality of `monicQLaguerre n δ q` and `monicQLaguerre (n - 1) (δ + 2) q` (correcting
Remark 2, ``, `main.tex:436-440`) for `1 ≤ n`, `-2 < δ < -1`, and `0 < q < 1`. -/
theorem isCoprime_monicQLaguerre_sub_one_shift_two {n : ℕ} {δ q : ℝ} (hn : 1 ≤ n)
    (hδ₀ : -2 < δ) (hδ₁ : δ < -1) (hq₀ : 0 < q) (hq₁ : q < 1) :
    IsCoprime (monicQLaguerre n δ q) (monicQLaguerre (n - 1) (δ + 2) q) := by
  by_cases hn1 : n = 1
  · subst hn1; simp only [Nat.sub_self, monicQLaguerre_zero]; exact isCoprime_one_right
  · exact (IsCoprime.of_mul_left_right
      (StrictInterlaces.isCoprime (monicQLaguerre_s3t3 (by omega) hδ₀ hδ₁ hq₀ hq₁))).symm

/-- Explicit standing-hypothesis and coprimality witness for Remark 2 (``) at
`n = 2`, `δ = -3 / 2`, `q = 1 / 2`. -/
theorem isCoprime_monicQLaguerre_two_one_shift_two_witness :
    (2 ≤ 2 ∧ -2 < (-3 / 2 : ℝ) ∧ (-3 / 2 : ℝ) < -1 ∧ 0 < (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) < 1) ∧
      IsCoprime (monicQLaguerre 2 (-3 / 2) (1 / 2)) (monicQLaguerre 1 (-3 / 2 + 2) (1 / 2)) := by
  refine ⟨⟨le_rfl, by norm_num, by norm_num, by norm_num, by norm_num⟩, ?_⟩
  simpa using isCoprime_monicQLaguerre_sub_one_shift_two (n := 2) (δ := -3 / 2) (q := 1 / 2)
    (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Disproof of the negative claim in Remark 2 (``, `main.tex:436-440`): it is false
that `monicQLaguerre n δ q` and `monicQLaguerre (n - 1) (δ + 2) q` fail to be coprime for
`2 ≤ n`, `-2 < δ < -1`, and `0 < q < 1`. -/
theorem not_forall_not_isCoprime_s2r1 :
    ¬ (∀ (n : ℕ) (δ q : ℝ), 2 ≤ n → -2 < δ → δ < -1 → 0 < q → q < 1 →
      ¬ IsCoprime (monicQLaguerre n δ q) (monicQLaguerre (n - 1) (δ + 2) q)) := by
  intro h
  rcases isCoprime_monicQLaguerre_two_one_shift_two_witness with ⟨⟨hn, hδ₀, hδ₁, hq₀, hq₁⟩, hcop⟩
  exact h 2 (-3 / 2) (1 / 2) hn hδ₀ hδ₁ hq₀ hq₁ hcop

end Remark2

/-! ### Theorem 7 (``): Interlacing with `z(z + c_{n-1})` and lower degree -/

section Theorem7

/-- Coprimality of `monicQLaguerre n δ q` and `monicQLaguerre (n - 2) (δ + 2) q` for `3 ≤ n`,
`-2 < δ < -1`, and `0 < q < 1`. -/
theorem isCoprime_monicQLaguerre_sub_two_shift_two {n : ℕ} {δ q : ℝ} (hn : 3 ≤ n)
    (hδ₀ : -2 < δ) (hδ₁ : δ < -1) (hq₀ : 0 < q) (hq₁ : q < 1) :
    IsCoprime (monicQLaguerre n δ q) (monicQLaguerre (n - 2) (δ + 2) q) := by
  have hα₂ : -1 < δ + 2 := by linarith
  rw [isCoprime_iff_disjoint_roots_of_splits (monicQLaguerre_ne_zero n δ q)
    (monicQLaguerre_ne_zero (n - 2) (δ + 2) q)
    (splits_monicQLaguerre_of_mem_Ioo n hδ₀ hδ₁ hq₀ hq₁)
    (splits_monicQLaguerre_of_gt_neg_one (n - 2) hα₂ hq₀ hq₁)]
  refine Finset.disjoint_left.mpr fun r hr1 hr2 ↦ ?_
  rw [Multiset.mem_toFinset] at hr1 hr2
  have h1 := ((mem_roots (monicQLaguerre_ne_zero n δ q)).mp hr1).eq_zero
  have h2 := ((mem_roots (monicQLaguerre_ne_zero (n - 2) (δ + 2) q)).mp hr2).eq_zero
  have hr_pos := pos_of_mem_roots_monicQLaguerre_of_gt_neg_one hα₂ hq₀ hq₁ hr2
  have hc_pos := qLaguerreParamC_pos (n - 1) hδ₁ hq₀ hq₁
  have hev := congrArg (eval r) (monicQLaguerre_contiguous_s3t4e1 (by omega : 2 ≤ n) hδ₀ hq₀ hq₁)
  simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C, h1, h2, mul_zero, zero_add] at hev
  have hm1_zero : (monicQLaguerre (n - 1) δ q).eval r = 0 :=
    (mul_eq_zero.mp hev.symm).resolve_left (add_pos hr_pos hc_pos).ne'
  have hcop := isCoprime_monicQLaguerre_succ (n := n - 1) (by omega) hδ₀ hδ₁ hq₀ hq₁
  rw [show (n - 1) + 1 = n by omega] at hcop
  exact eval_ne_zero_of_isCoprime hcop hm1_zero h1

/-- Zero inequalities and lower bound on `z_{1, n}` in Theorem 7 (``): for `3 ≤ n`,
`-2 < δ < -1`, and `0 < q < 1`, `-c_{n-1} < z_{1, n} < 0 < z_{2, n} < x_{1, n-2} < ⋯ <
x_{n-2, n-2} < z_{n, n}`. -/
theorem monicQLaguerreZero_s3t4 {n : ℕ} {δ q : ℝ} (hn : 3 ≤ n)
    (hδ₀ : -2 < δ) (hδ₁ : δ < -1) (hq₀ : 0 < q) (hq₁ : q < 1) :
    -qLaguerreParamC (n - 1) δ q < monicQLaguerreZero n δ q ⟨0, by omega⟩ ∧
      monicQLaguerreZero n δ q ⟨0, by omega⟩ < 0 ∧
      0 < monicQLaguerreZero n δ q ⟨1, by omega⟩ ∧
      ∀ i : Fin (n - 2),
        monicQLaguerreZero n δ q ⟨i.val + 1, by omega⟩ <
            monicQLaguerreZero (n - 2) (δ + 2) q i ∧
          monicQLaguerreZero (n - 2) (δ + 2) q i <
            monicQLaguerreZero n δ q ⟨i.val + 2, by omega⟩ := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  simp only [show m + 3 - 1 = m + 2 by omega]
  have hα₂ : -1 < δ + 2 := by linarith
  have hc_pos := qLaguerreParamC_pos (m + 2) hδ₁ hq₀ hq₁
  have hcont := monicQLaguerre_contiguous_s3t4e1 (n := m + 3) (by omega) hδ₀ hq₀ hq₁
  simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega] at hcont
  let K₁ : ℝ := (1 - q ^ (m + 2)) / (1 - q ^ (δ + ((m + 3 : ℕ) : ℝ)))
  have hK₁_pos : 0 < K₁ := by
    have hm3 : (3 : ℝ) ≤ ((m + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ m + 3)
    exact div_pos (sub_pos.mpr (pow_lt_one₀ hq₀.le hq₁ (by omega)))
      (sub_pos.mpr (Real.rpow_lt_one hq₀.le hq₁ (by linarith)))
  have hprod_rel : ∀ u v : ℝ, (monicQLaguerre (m + 3) δ q).eval u = 0 →
      (monicQLaguerre (m + 3) δ q).eval v = 0 →
      K₁ ^ 2 * (u ^ 2 * v ^ 2) * ((monicQLaguerre (m + 1) (δ + 2) q).eval u *
          (monicQLaguerre (m + 1) (δ + 2) q).eval v) =
        (u + qLaguerreParamC (m + 2) δ q) * (v + qLaguerreParamC (m + 2) δ q) *
          ((monicQLaguerre (m + 2) δ q).eval u * (monicQLaguerre (m + 2) δ q).eval v) := by
    intro u v hu hv
    have heu := congrArg (eval u) hcont
    have hev := congrArg (eval v) hcont
    simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C, hu, hv, mul_zero, zero_add]
      at heu hev
    have h1 : K₁ * u ^ 2 * (monicQLaguerre (m + 1) (δ + 2) q).eval u =
        (u + qLaguerreParamC (m + 2) δ q) * (monicQLaguerre (m + 2) δ q).eval u := by
      dsimp [K₁]; exact heu
    have h2 : K₁ * v ^ 2 * (monicQLaguerre (m + 1) (δ + 2) q).eval v =
        (v + qLaguerreParamC (m + 2) δ q) * (monicQLaguerre (m + 2) δ q).eval v := by
      dsimp [K₁]; exact hev
    linear_combination (K₁ * v ^ 2 * (monicQLaguerre (m + 1) (δ + 2) q).eval v) * h1 +
      ((u + qLaguerreParamC (m + 2) δ q) * (monicQLaguerre (m + 2) δ q).eval u) * h2
  let a : Fin (m + 1) → ℝ := fun i ↦ monicQLaguerreZero (m + 3) δ q ⟨i.val + 1, by omega⟩
  let b : Fin (m + 1) → ℝ := fun i ↦ monicQLaguerreZero (m + 3) δ q ⟨i.val + 2, by omega⟩
  have hIoo := monicQLaguerreZero_mem_Ioo_of_eval_mul_neg (n := m + 1) (δ := δ + 2) (q := q)
    (a := a) (b := b)
    (fun i ↦ strictMono_monicQLaguerreZero_of_mem_Ioo (m + 3) hδ₀ hδ₁ hq₀ hq₁
      (Fin.lt_def.mpr (by dsimp; omega)))
    (fun i j hij ↦ z_mono hδ₀ hδ₁ hq₀ hq₁ (by dsimp; omega))
    fun i ↦ by
      let u := a i
      let v := b i
      have hu_pos := monicQLaguerreZero_pos_of_pos_idx (n := m + 3) hδ₀ hδ₁ hq₀ hq₁
        (i := ⟨i.val + 1, by omega⟩) (Nat.succ_pos i.val)
      have hv_pos := monicQLaguerreZero_pos_of_pos_idx (n := m + 3) hδ₀ hδ₁ hq₀ hq₁
        (i := ⟨i.val + 2, by omega⟩) (Nat.succ_pos (i.val + 1))
      have hpeq := hprod_rel u v (eval_monicQLaguerreZero_of_mem_Ioo hδ₀ hδ₁ hq₀ hq₁ _)
        (eval_monicQLaguerreZero_of_mem_Ioo hδ₀ hδ₁ hq₀ hq₁ _)
      have hsy := eval_mul_neg_sub_one_at_pos_zeros hδ₀ hδ₁ hq₀ hq₁ i
      have hrhs_neg : (u + qLaguerreParamC (m + 2) δ q) * (v + qLaguerreParamC (m + 2) δ q) *
          ((monicQLaguerre (m + 2) δ q).eval u * (monicQLaguerre (m + 2) δ q).eval v) < 0 :=
        mul_neg_of_pos_of_neg (mul_pos (add_pos hu_pos hc_pos) (add_pos hv_pos hc_pos)) hsy
      have hsq_pos : 0 < K₁ ^ 2 * (u ^ 2 * v ^ 2) :=
        mul_pos (sq_pos_of_pos hK₁_pos) (mul_pos (sq_pos_of_pos hu_pos) (sq_pos_of_pos hv_pos))
      nlinarith
  have hz0_neg := monicQLaguerreZero_zero_lt_zero (n := m + 3) (by omega) hδ₀ hδ₁ hq₀ hq₁
  have hz1_pos := monicQLaguerreZero_pos_of_pos_idx (n := m + 3) hδ₀ hδ₁ hq₀ hq₁
    (i := ⟨1, by omega⟩) Nat.zero_lt_one
  have hnot_Icc : ∀ r ∈ (monicQLaguerre (m + 1) (δ + 2) q).roots,
      r ∉ Set.Icc (monicQLaguerreZero (m + 3) δ q ⟨0, by omega⟩)
        (monicQLaguerreZero (m + 3) δ q ⟨1, by omega⟩) := by
    intro r hr hrI
    rcases (mem_roots_monicQLaguerre_iff_of_gt_neg_one hα₂ hq₀ hq₁).mp hr with ⟨j, rfl⟩
    have h1 := (hIoo j).1
    have hle := z_mono hδ₀ hδ₁ hq₀ hq₁ (i := (⟨1, by omega⟩ : Fin (m + 3)))
      (j := ⟨j.val + 1, by omega⟩) (show 1 ≤ j.val + 1 by omega)
    linarith [hrI.2]
  have hx_pos := eval_mul_pos_of_forall_root_notMem_Icc (monic_monicQLaguerre (m + 1) (δ + 2) q)
    (splits_monicQLaguerre_of_gt_neg_one (m + 1) hα₂ hq₀ hq₁)
    (nodup_roots_monicQLaguerre_of_gt_neg_one (m + 1) hα₂ hq₀ hq₁)
    (hz0_neg.trans hz1_pos).le hnot_Icc
  have hz_pos := eval_mul_pos_sub_one_at_first_two_zeros (m := m) hδ₀ hδ₁ hq₀ hq₁
  have hpeq0 := hprod_rel (monicQLaguerreZero (m + 3) δ q ⟨0, by omega⟩)
    (monicQLaguerreZero (m + 3) δ q ⟨1, by omega⟩)
    (eval_monicQLaguerreZero_of_mem_Ioo hδ₀ hδ₁ hq₀ hq₁ _)
    (eval_monicQLaguerreZero_of_mem_Ioo hδ₀ hδ₁ hq₀ hq₁ _)
  have hsq_pos : 0 < K₁ ^ 2 * ((monicQLaguerreZero (m + 3) δ q ⟨0, by omega⟩) ^ 2 *
      (monicQLaguerreZero (m + 3) δ q ⟨1, by omega⟩) ^ 2) :=
    mul_pos (sq_pos_of_pos hK₁_pos)
      (mul_pos (sq_pos_of_neg hz0_neg) (sq_pos_of_pos hz1_pos))
  have hmul_pos : 0 < (monicQLaguerreZero (m + 3) δ q ⟨0, by omega⟩ +
        qLaguerreParamC (m + 2) δ q) *
      (monicQLaguerreZero (m + 3) δ q ⟨1, by omega⟩ + qLaguerreParamC (m + 2) δ q) := by
    nlinarith [mul_pos hsq_pos hx_pos]
  have hsum_pos : 0 < monicQLaguerreZero (m + 3) δ q ⟨0, by omega⟩ +
      qLaguerreParamC (m + 2) δ q :=
    pos_of_mul_pos_left hmul_pos (add_pos hz1_pos hc_pos).le
  refine ⟨by linarith, hz0_neg, hz1_pos, fun i ↦ ?_⟩
  rw [monicQLaguerreZero_cast (show m + 3 - 2 = m + 1 by omega) i]
  exact hIoo (i.cast (show m + 3 - 2 = m + 1 by omega))

/-- Positive-half-line interlacing in Theorem 7 (``): for `3 ≤ n`, `-2 < δ < -1`,
and `0 < q < 1`, `monicQLaguerre n δ q` and `monicQLaguerre (n - 2) (δ + 2) q` strictly
interlace on `(0, ∞)`. -/
theorem monicQLaguerre_s3t4_Ioi {n : ℕ} {δ q : ℝ} (hn : 3 ≤ n)
    (hδ₀ : -2 < δ) (hδ₁ : δ < -1) (hq₀ : 0 < q) (hq₁ : q < 1) :
    StrictInterlacesOn (Set.Ioi 0) (monicQLaguerre n δ q) (monicQLaguerre (n - 2) (δ + 2) q) := by
  have hα₂ : -1 < δ + 2 := by linarith
  have hroots_eq := rootsIn_Ioi_monicQLaguerre_of_gt_neg_one (n - 2) hα₂ hq₀ hq₁
  have ht7 := (monicQLaguerreZero_s3t4 hn hδ₀ hδ₁ hq₀ hq₁).2.2.2
  rw [strictInterlacesOn_iff]
  refine ⟨monicQLaguerre_ne_zero n δ q, monicQLaguerre_ne_zero (n - 2) (δ + 2) q,
    splits_monicQLaguerre_of_mem_Ioo n hδ₀ hδ₁ hq₀ hq₁,
    splits_monicQLaguerre_of_gt_neg_one (n - 2) hα₂ hq₀ hq₁,
    nodup_roots_monicQLaguerre_of_mem_Ioo n hδ₀ hδ₁ hq₀ hq₁,
    nodup_roots_monicQLaguerre_of_gt_neg_one (n - 2) hα₂ hq₀ hq₁, ?_⟩
  refine (strictInterlacesSets_of_strictMono_succ
    (a := monicQLaguerreZero (n - 2) (δ + 2) q)
    (b := fun j : Fin (n - 2 + 1) ↦ monicQLaguerreZero n δ q ⟨j.val + 1, by omega⟩)
    (strictMono_monicQLaguerreZero_of_gt_neg_one (n - 2) hα₂ hq₀ hq₁)
    (fun i j hij ↦ strictMono_monicQLaguerreZero_of_mem_Ioo n hδ₀ hδ₁ hq₀ hq₁
      (Fin.lt_def.mpr (Nat.succ_lt_succ hij)))
    (fun x ↦ by
      rw [hroots_eq, Multiset.mem_toFinset, mem_roots_monicQLaguerre_iff_of_gt_neg_one hα₂ hq₀ hq₁])
    (fun x ↦ by
      rw [mem_rootsIn_Ioi_monicQLaguerre_iff (by omega : 1 ≤ n) hδ₀ hδ₁ hq₀ hq₁]
      exact ⟨fun ⟨j, hj⟩ ↦ ⟨⟨j.val, by omega⟩, hj⟩, fun ⟨j, hj⟩ ↦ ⟨⟨j.val, by omega⟩, hj⟩⟩)
    fun i ↦ ?_).symm
  have hc : (⟨i.castSucc.val + 1, by omega⟩ : Fin n) = ⟨i.val + 1, by omega⟩ :=
    Fin.ext (by simp)
  have hs : (⟨i.succ.val + 1, by omega⟩ : Fin n) = ⟨i.val + 2, by omega⟩ :=
    Fin.ext (by simp)
  rw [hc, hs]; exact ht7 i

/-- Theorem 7 (``): for `3 ≤ n`, `-2 < δ < -1`, and `0 < q < 1`,
`X * (X + C (qLaguerreParamC (n - 1) δ q)) * monicQLaguerre (n - 2) (δ + 2) q` and
`monicQLaguerre n δ q` strictly interlace on `ℝ`. -/
theorem monicQLaguerre_s3t4 {n : ℕ} {δ q : ℝ} (hn : 3 ≤ n)
    (hδ₀ : -2 < δ) (hδ₁ : δ < -1) (hq₀ : 0 < q) (hq₁ : q < 1) :
    StrictInterlaces
      (X * (X + C (qLaguerreParamC (n - 1) δ q)) * monicQLaguerre (n - 2) (δ + 2) q)
      (monicQLaguerre n δ q) := by
  have hα₂ : -1 < δ + 2 := by linarith
  let c := qLaguerreParamC (n - 1) δ q
  have hc_pos : 0 < c := qLaguerreParamC_pos (n - 1) hδ₁ hq₀ hq₁
  have hc_not : -c ∉ (monicQLaguerre (n - 2) (δ + 2) q).roots := fun h ↦ by
    linarith [pos_of_mem_roots_monicQLaguerre_of_gt_neg_one hα₂ hq₀ hq₁ h]
  rcases X_sub_C_mul_props (monicQLaguerre_ne_zero (n - 2) (δ + 2) q)
    (splits_monicQLaguerre_of_gt_neg_one (n - 2) hα₂ hq₀ hq₁)
    (nodup_roots_monicQLaguerre_of_gt_neg_one (n - 2) hα₂ hq₀ hq₁) hc_not with
    ⟨h10, h1sp, h1nd, h1fin⟩
  have h0_not : (0 : ℝ) ∉ ((X - C (-c)) * monicQLaguerre (n - 2) (δ + 2) q).roots := fun h ↦ by
    rw [← Multiset.mem_toFinset, h1fin, Finset.mem_insert, Multiset.mem_toFinset] at h
    rcases h with h0c | h0x
    · linarith
    · exact (pos_of_mem_roots_monicQLaguerre_of_gt_neg_one hα₂ hq₀ hq₁ h0x).ne rfl
  rcases X_mul_props h10 h1sp h1nd h0_not with ⟨h20, h2sp, h2nd, h2fin⟩
  rw [h1fin] at h2fin
  let a : Fin n → ℝ := fun k ↦
    if hk0 : k.val = 0 then -c
    else if hk1 : k.val = 1 then 0
    else monicQLaguerreZero (n - 2) (δ + 2) q ⟨k.val - 2, by omega⟩
  have ha_mono : StrictMono a := fin_strictMono_of_lt_succ fun k hk ↦ by
    by_cases hk0 : k.val = 0
    · simp only [a, hk0, ↓reduceDIte, zero_add, Nat.one_ne_zero]
      linarith
    · by_cases hk1 : k.val = 1
      · simp only [a, hk1, Nat.one_ne_zero, ↓reduceDIte,
          show ¬ (1 + 1 = 0) by omega, show ¬ (1 + 1 = 1) by omega]
        exact monicQLaguerreZero_pos_of_gt_neg_one hα₂ hq₀ hq₁ ⟨0, by omega⟩
      · simp only [a, hk0, hk1, ↓reduceDIte,
          show ¬ (k.val + 1 = 0) by omega, show ¬ (k.val + 1 = 1) by omega]
        exact strictMono_monicQLaguerreZero_of_gt_neg_one (n - 2) hα₂ hq₀ hq₁
          (Fin.lt_def.mpr (by dsimp; omega))
  have ha_mem : ∀ x : ℝ,
      x ∈ (X * ((X - C (-c)) * monicQLaguerre (n - 2) (δ + 2) q)).roots.toFinset ↔
        ∃ k : Fin n, a k = x := by
    intro x
    rw [h2fin, Finset.mem_insert, Finset.mem_insert, Multiset.mem_toFinset,
      mem_roots_monicQLaguerre_iff_of_gt_neg_one hα₂ hq₀ hq₁]
    refine ⟨?_, ?_⟩
    · rintro (rfl | rfl | ⟨i, rfl⟩)
      · exact ⟨⟨1, by omega⟩, by simp [a]⟩
      · exact ⟨⟨0, by omega⟩, by simp [a]⟩
      · exact ⟨⟨i.val + 2, by omega⟩, by simp [a]⟩
    · rintro ⟨k, rfl⟩
      by_cases hk0 : k.val = 0
      · exact Or.inr (Or.inl (by simp only [a, hk0, ↓reduceDIte]))
      · by_cases hk1 : k.val = 1
        · exact Or.inl (by simp only [a, hk1, Nat.one_ne_zero, ↓reduceDIte])
        · exact Or.inr (Or.inr ⟨⟨k.val - 2, by omega⟩, by simp only [a, hk0, hk1, ↓reduceDIte]⟩)
  rcases monicQLaguerreZero_s3t4 hn hδ₀ hδ₁ hq₀ hq₁ with ⟨hcz, hz0, hz1, hinter⟩
  have hXeq : X * (X + C c) * monicQLaguerre (n - 2) (δ + 2) q =
      X * ((X - C (-c)) * monicQLaguerre (n - 2) (δ + 2) q) := by
    rw [map_neg, sub_neg_eq_add, mul_assoc]
  rw [hXeq, strictInterlaces_iff]
  refine ⟨h20, monicQLaguerre_ne_zero n δ q, h2sp,
    splits_monicQLaguerre_of_mem_Ioo n hδ₀ hδ₁ hq₀ hq₁, h2nd,
    nodup_roots_monicQLaguerre_of_mem_Ioo n hδ₀ hδ₁ hq₀ hq₁,
    strictInterlacesSets_of_strictMono_eq ha_mono
      (strictMono_monicQLaguerreZero_of_mem_Ioo n hδ₀ hδ₁ hq₀ hq₁) ha_mem
      (fun x ↦ by
        rw [Multiset.mem_toFinset, mem_roots_monicQLaguerre_iff_of_mem_Ioo hδ₀ hδ₁ hq₀ hq₁])
      ⟨fun k ↦ ?_, fun k hk ↦ ?_⟩⟩
  · by_cases hk0 : k.val = 0
    · rw [show k = ⟨0, by omega⟩ from Fin.ext hk0]; simpa only [a, ↓reduceDIte] using hcz
    · by_cases hk1 : k.val = 1
      · rw [show k = ⟨1, by omega⟩ from Fin.ext hk1]
        simpa only [a, Nat.one_ne_zero, ↓reduceDIte] using hz1
      · simp only [a, hk0, hk1, ↓reduceDIte]
        have hidx : (⟨k.val - 2 + 2, by omega⟩ : Fin n) = k := Fin.ext (by dsimp; omega)
        rw [← hidx]; exact (hinter ⟨k.val - 2, by omega⟩).2
  · by_cases hk0 : k.val = 0
    · have hk_eq : k = ⟨0, by omega⟩ := Fin.ext hk0
      have ha1 : a ⟨k.val + 1, hk⟩ = 0 := by
        simp only [a, hk0, zero_add, Nat.one_ne_zero, ↓reduceDIte]
      rw [ha1, hk_eq]; exact hz0
    · have ha1 : a ⟨k.val + 1, hk⟩ =
          monicQLaguerreZero (n - 2) (δ + 2) q ⟨k.val - 1, by omega⟩ := by
        simp only [a, show ¬ (k.val + 1 = 0) by omega, show ¬ (k.val + 1 = 1) by omega, ↓reduceDIte,
          show k.val + 1 - 2 = k.val - 1 by omega]
      have h1 := (hinter ⟨k.val - 1, by omega⟩).1
      rw [show (⟨(⟨k.val - 1, by omega⟩ : Fin (n - 2)).val + 1, by omega⟩ : Fin n) = k from
        Fin.ext (by dsimp; omega)] at h1
      rw [ha1]; exact h1

end Theorem7

end Papers.arxiv_2108_07517
