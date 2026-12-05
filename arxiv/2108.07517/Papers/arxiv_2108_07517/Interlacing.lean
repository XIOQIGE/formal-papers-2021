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

/-!
# Interlacing of Consecutive-Degree Quasi-Orthogonal $q$-Laguerre Polynomials

Formalization of Theorem 1 (``) and the adjacent-degree shift-`1` observation
(`main.tex:235-237`) of Kar and Gochhayat, "Zeros of quasi-orthogonal $q$-Laguerre polynomials"
(`arXiv:2108.07517v1`), together with shared sign and positive-root enumeration lemmas used across
Section 2 and Section 3. All proofs are under standard Lean axioms.

## Main declarations

- `eval_sign_shift_one_at_zero`: exact alternating sign of
  `monicQLaguerre n (δ + 1) q` at the zeros of `monicQLaguerre n δ q`.
- `sort_rootsIn_Ioi_monicQLaguerre`: sorted enumeration of `rootsIn (Set.Ioi 0)` for
  `monicQLaguerre n δ q` in the order-`1` quasi-orthogonal regime.
- Theorem 1 (``): `monicQLaguerreZero_s2t1`,
  `monicQLaguerre_strictInterlacesOn_Ioi_succ`, `X_mul_monicQLaguerre_strictInterlaces_succ`,
  `not_strictInterlaces_monicQLaguerre_succ`, `isCoprime_monicQLaguerre_succ`.
- Adjacent-degree shift-`1` interlacing (`main.tex:235-237`):
  `monicQLaguerre_strictInterlaces_sub_one_shift_one`.

## Source correspondence

- `main.tex` (`arXiv:2108.07517v1`, ``):
  - `main.tex:150-189` (``): `monicQLaguerreZero_s2t1`,
    `monicQLaguerre_strictInterlacesOn_Ioi_succ`, `X_mul_monicQLaguerre_strictInterlaces_succ`,
    `not_strictInterlaces_monicQLaguerre_succ`, `isCoprime_monicQLaguerre_succ`.
  - `main.tex:235-237`: `monicQLaguerre_strictInterlaces_sub_one_shift_one`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2108_07517

open Polynomial

/-! ### Private helpers and shared sign/root API -/

section Helpers

private lemma eval_ne_zero_of_isCoprime {f g : ℝ[X]} (hcop : IsCoprime f g) {r : ℝ}
    (hf : f.eval r = 0) : g.eval r ≠ 0 := fun hg ↦ by
  rcases hcop with ⟨u, v, huv⟩; have h1 := congrArg (eval r) huv; simp [hf, hg] at h1

private lemma z_mono {n : ℕ} {δ q : ℝ} (hδ₀ : -2 < δ) (hδ₁ : δ < -1) (hq₀ : 0 < q) (hq₁ : q < 1)
    {i j : Fin n} (h : i.val ≤ j.val) :
    monicQLaguerreZero n δ q i ≤ monicQLaguerreZero n δ q j :=
  (strictMono_monicQLaguerreZero_of_mem_Ioo n hδ₀ hδ₁ hq₀ hq₁).monotone h

private lemma X_mul_props {f : ℝ[X]}
    (hf0 : f ≠ 0) (hf_sp : f.Splits) (hf_nd : f.roots.Nodup) (h0 : (0 : ℝ) ∉ f.roots) :
    X * f ≠ 0 ∧ (X * f).Splits ∧ (X * f).roots.Nodup ∧
      (X * f).roots.toFinset = insert 0 f.roots.toFinset := by
  have hne : X * f ≠ 0 := mul_ne_zero X_ne_zero hf0
  have hroots : (X * f).roots = 0 ::ₘ f.roots := by
    rw [roots_mul hne, roots_X, Multiset.singleton_add]
  exact ⟨hne, Splits.X.mul hf_sp, hroots ▸ Multiset.nodup_cons.mpr ⟨h0, hf_nd⟩,
    by ext x; simp [hroots]⟩

private lemma mul_neg_of_alt_sign_pos {x y : ℝ} {k : ℕ}
    (hx : 0 < (-1 : ℝ) ^ (k + 1) * x) (hy : 0 < (-1 : ℝ) ^ k * y) : x * y < 0 := by
  have hprod : 0 < ((-1 : ℝ) ^ (k + 1) * x) * ((-1 : ℝ) ^ k * y) := mul_pos hx hy
  have hpow : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have hrew : ((-1 : ℝ) ^ (k + 1) * x) * ((-1 : ℝ) ^ k * y) = -(x * y) := by
    rw [pow_succ]; linear_combination -(x * y) * hpow
  linarith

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

/-- Sorted positive real roots of `monicQLaguerre n δ q` in the order-`1` quasi-orthogonal regime
(`1 ≤ n`, `-2 < δ < -1`, `0 < q < 1`), indexing `z_{2, n} < ⋯ < z_{n, n}`. -/
theorem sort_rootsIn_Ioi_monicQLaguerre {n : ℕ} {δ q : ℝ} (hn : 1 ≤ n)
    (hδ₀ : -2 < δ) (hδ₁ : δ < -1) (hq₀ : 0 < q) (hq₁ : q < 1) :
    (rootsIn (Set.Ioi 0) (monicQLaguerre n δ q)).sort (· ≤ ·) =
      List.ofFn (fun j : Fin (n - 1) ↦ monicQLaguerreZero n δ q ⟨j.val + 1, by omega⟩) := by
  let f : Fin (n - 1) → ℝ := fun j ↦ monicQLaguerreZero n δ q ⟨j.val + 1, by omega⟩
  have hf_mono : StrictMono f := fun i j hij ↦
    strictMono_monicQLaguerreZero_of_mem_Ioo n hδ₀ hδ₁ hq₀ hq₁
      (Fin.lt_def.mpr (Nat.succ_lt_succ hij))
  have hpw : (List.ofFn f).Pairwise (· ≤ ·) := List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦ by
    simp only [List.getElem_ofFn]
    exact (hf_mono (show (⟨i, by simpa using hi⟩ : Fin (n - 1)) < ⟨j, by simpa using hj⟩ from
      hij)).le
  have hperm : ((rootsIn (Set.Ioi 0) (monicQLaguerre n δ q)).sort (· ≤ ·)).Perm (List.ofFn f) := by
    refine (List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _)
      (List.nodup_ofFn.mpr hf_mono.injective)).mpr fun x ↦ ?_
    rw [Finset.mem_sort, mem_rootsIn_Ioi_monicQLaguerre_iff hn hδ₀ hδ₁ hq₀ hq₁, List.mem_ofFn]
  exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ le_antisymm h1 h2) (Finset.pairwise_sort _ _) hpw

/-- Alternating sign of `monicQLaguerre n (δ + 1) q` at the zeros `z_{i, n}` of
`monicQLaguerre n δ q` when `-2 < δ < -1` and `0 < q < 1`. -/
theorem eval_sign_shift_one_at_zero {n : ℕ} {δ q : ℝ}
    (hδ₀ : -2 < δ) (hδ₁ : δ < -1) (hq₀ : 0 < q) (hq₁ : q < 1) (i : Fin n) :
    0 < (-1 : ℝ) ^ (n - i.val) *
      (monicQLaguerre n (δ + 1) q).eval (monicQLaguerreZero n δ q i) := by
  have hn : 1 ≤ n := by have := i.isLt; omega
  have hα : -1 < δ + 1 := by linarith
  rcases monicQLaguerreZero_s1e5 hn hδ₀ hδ₁ hq₀ hq₁ with ⟨_, _, hzy, hyz⟩
  have hlt_iff : ∀ k : Fin n,
      (monicQLaguerreZero n δ q i < monicQLaguerreZero n (δ + 1) q k ↔ i.val ≤ k.val) ∧
        monicQLaguerreZero n δ q i ≠ monicQLaguerreZero n (δ + 1) q k := fun k ↦ by
    by_cases hik : i.val ≤ k.val
    · have hlt := (hzy i).trans_le
        ((strictMono_monicQLaguerreZero_of_gt_neg_one n hα hq₀ hq₁).monotone hik)
      exact ⟨⟨fun _ ↦ hik, fun _ ↦ hlt⟩, hlt.ne⟩
    · have hgt := (hyz k (by omega)).trans_le
        (z_mono hδ₀ hδ₁ hq₀ hq₁ (i := ⟨k.val + 1, by omega⟩) (j := i) (by dsimp; omega))
      exact ⟨⟨fun h ↦ by linarith, fun h ↦ absurd h hik⟩, hgt.ne'⟩
  have hsign := eval_sign_of_monic_splits_nodup (monic_monicQLaguerre n (δ + 1) q)
    (splits_monicQLaguerre_of_gt_neg_one n hα hq₀ hq₁)
    (nodup_roots_monicQLaguerre_of_gt_neg_one n hα hq₀ hq₁)
    (strictMono_monicQLaguerreZero_of_gt_neg_one n hα hq₀ hq₁)
    (fun _ ↦ mem_roots_monicQLaguerre_iff_of_gt_neg_one hα hq₀ hq₁) (fun k ↦ (hlt_iff k).2)
  have hfilt : (Finset.univ.filter fun k : Fin n ↦
        monicQLaguerreZero n δ q i < monicQLaguerreZero n (δ + 1) q k) =
      Finset.univ.filter fun k : Fin n ↦ i.val ≤ k.val := by ext k; simp [(hlt_iff k).1]
  have hcomp : (Finset.univ.filter fun k : Fin n ↦ ¬ i.val ≤ k.val).card = i.val := by
    rw [← Finset.card_image_of_injective _ Fin.val_injective,
      show (Finset.univ.filter fun k : Fin n ↦ ¬ i.val ≤ k.val).image Fin.val =
          Finset.range i.val by
        ext m; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_range, not_le]
        exact ⟨fun ⟨_, hk, hm⟩ ↦ hm ▸ hk, fun hm ↦ ⟨⟨m, by omega⟩, hm, rfl⟩⟩, Finset.card_range]
  have hsum := (Finset.card_filter_add_card_filter_not fun k : Fin n ↦ i.val ≤ k.val).trans
    (Finset.card_fin n)
  exact (show (Finset.univ.filter fun k : Fin n ↦
    monicQLaguerreZero n δ q i < monicQLaguerreZero n (δ + 1) q k).card = n - i.val by
      rw [hfilt]; omega) ▸ hsign

end Helpers

/-! ### Theorem 1 (``) and adjacent-degree shift-`1` interlacing -/

section Theorem1

/-- Theorem 1 (``): for `1 ≤ n`, `-2 < δ < -1`, and `0 < q < 1`, the zeros of
`monicQLaguerre n δ q` (`z_{i, n}`) and `monicQLaguerre (n + 1) δ q` (`z_{j, n+1}`) are ordered
as `z_{1, n} < z_{1, n+1} < 0 < z_{2, n+1} < z_{2, n} < ⋯ < z_{n, n} < z_{n+1, n+1}`. -/
theorem monicQLaguerreZero_s2t1 {n : ℕ} {δ q : ℝ} (hn : 1 ≤ n)
    (hδ₀ : -2 < δ) (hδ₁ : δ < -1) (hq₀ : 0 < q) (hq₁ : q < 1) :
    monicQLaguerreZero n δ q ⟨0, hn⟩ < monicQLaguerreZero (n + 1) δ q ⟨0, by omega⟩ ∧
      monicQLaguerreZero (n + 1) δ q ⟨0, by omega⟩ < 0 ∧
      0 < monicQLaguerreZero (n + 1) δ q ⟨1, by omega⟩ ∧
      ∀ i : Fin n, 0 < i.val →
        monicQLaguerreZero (n + 1) δ q i.castSucc < monicQLaguerreZero n δ q i ∧
          monicQLaguerreZero n δ q i < monicQLaguerreZero (n + 1) δ q i.succ := by
  let M : ℝ := max (max 0 (monicQLaguerreZero n δ q ⟨n - 1, by omega⟩))
    (monicQLaguerreZero (n + 1) δ q ⟨n, Nat.lt_succ_self n⟩) + 1
  have hM_pos : 0 < M :=
    lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) (lt_add_one _)
  have hM_gt_n : ∀ i : Fin n, monicQLaguerreZero n δ q i < M := fun i ↦ by
    have hle := z_mono hδ₀ hδ₁ hq₀ hq₁ (i := i) (j := ⟨n - 1, by omega⟩)
      (show i.val ≤ n - 1 by have := i.isLt; omega)
    have hmax : monicQLaguerreZero n δ q ⟨n - 1, by omega⟩ < M :=
      lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) (lt_add_one _)
    exact hle.trans_lt hmax
  have hM_eval : 0 < (monicQLaguerre (n + 1) δ q).eval M := by
    refine eval_pos_of_monic_splits_nodup (monic_monicQLaguerre (n + 1) δ q)
      (splits_monicQLaguerre_of_mem_Ioo (n + 1) hδ₀ hδ₁ hq₀ hq₁)
      (nodup_roots_monicQLaguerre_of_mem_Ioo (n + 1) hδ₀ hδ₁ hq₀ hq₁)
      (strictMono_monicQLaguerreZero_of_mem_Ioo (n + 1) hδ₀ hδ₁ hq₀ hq₁)
      (fun _ ↦ mem_roots_monicQLaguerre_iff_of_mem_Ioo hδ₀ hδ₁ hq₀ hq₁) fun j ↦ ?_
    have hle := z_mono hδ₀ hδ₁ hq₀ hq₁ (i := j) (j := ⟨n, Nat.lt_succ_self n⟩)
      (show j.val ≤ n by have := j.isLt; omega)
    exact hle.trans_lt (lt_of_le_of_lt (le_max_right _ _) (lt_add_one _))
  let p : Fin (n + 2) → ℝ := fun k ↦
    if hk0 : k.val = 0 then monicQLaguerreZero n δ q ⟨0, hn⟩
    else if hk1 : k.val = 1 then 0
    else if hkn : k.val ≤ n then monicQLaguerreZero n δ q ⟨k.val - 1, by omega⟩
    else M
  have hp_mono : StrictMono p := Fin.strictMono_iff_lt_succ.mpr fun k ↦ by
    by_cases hk0 : k.val = 0
    · simp only [p, Fin.val_castSucc, hk0, ↓reduceDIte, Fin.val_succ, zero_add, Nat.one_ne_zero]
      exact monicQLaguerreZero_zero_lt_zero hn hδ₀ hδ₁ hq₀ hq₁
    · by_cases hk1 : k.val = 1
      · by_cases hn1 : n = 1
        · simp only [p, Fin.val_castSucc, hk1, Nat.one_ne_zero, ↓reduceDIte, Fin.val_succ,
            show ¬ (1 + 1 = 0) by omega, show ¬ (1 + 1 = 1) by omega,
            show ¬ (1 + 1 ≤ n) by omega]; exact hM_pos
        · simp only [p, Fin.val_castSucc, hk1, Nat.one_ne_zero, ↓reduceDIte, Fin.val_succ,
            show ¬ (1 + 1 = 0) by omega, show ¬ (1 + 1 = 1) by omega, show 1 + 1 ≤ n by omega]
          exact monicQLaguerreZero_pos_of_pos_idx hδ₀ hδ₁ hq₀ hq₁ (by dsimp; omega)
      · by_cases hkn : k.val + 1 ≤ n
        · simp only [p, Fin.val_castSucc, hk0, hk1, show k.val ≤ n by omega, ↓reduceDIte,
            Fin.val_succ, show ¬ (k.val + 1 = 0) by omega, show ¬ (k.val + 1 = 1) by omega, hkn]
          exact strictMono_monicQLaguerreZero_of_mem_Ioo n hδ₀ hδ₁ hq₀ hq₁
            (Fin.lt_def.mpr (by dsimp; omega))
        · simp only [p, Fin.val_castSucc, hk0, hk1, show k.val ≤ n by have := k.isLt; omega,
            ↓reduceDIte, Fin.val_succ, show ¬ (k.val + 1 = 0) by omega,
            show ¬ (k.val + 1 = 1) by omega, hkn]
          exact hM_gt_n ⟨k.val - 1, by have := k.isLt; omega⟩
  have hp_sign : ∀ k : Fin (n + 2),
      0 < (-1 : ℝ) ^ (n + 1 - k.val) * (monicQLaguerre (n + 1) δ q).eval (p k) := fun k ↦ by
    by_cases hk0 : k.val = 0
    · simp only [p, hk0, ↓reduceDIte, Nat.sub_zero]
      have hsu := congrArg (eval (monicQLaguerreZero n δ q ⟨0, hn⟩))
        (monicQLaguerre_succ_eq n δ hq₀)
      simp only [eval_add, eval_mul, eval_neg, eval_C, eval_X,
        eval_monicQLaguerreZero_of_mem_Ioo hδ₀ hδ₁ hq₀ hq₁, mul_zero, zero_add] at hsu
      have hneg := monicQLaguerreZero_zero_lt_zero hn hδ₀ hδ₁ hq₀ hq₁
      have hs := eval_monicQLaguerre_sign_of_gt_neg_one_of_lt_zero n (by linarith : -1 < δ + 1)
        hq₀ hq₁ hneg
      rw [hsu, pow_succ]
      have hrew : (-1 : ℝ) ^ n * -1 * (monicQLaguerreZero n δ q ⟨0, hn⟩ *
          (monicQLaguerre n (δ + 1) q).eval (monicQLaguerreZero n δ q ⟨0, hn⟩)) =
        (-monicQLaguerreZero n δ q ⟨0, hn⟩) *
          ((-1 : ℝ) ^ n *
            (monicQLaguerre n (δ + 1) q).eval (monicQLaguerreZero n δ q ⟨0, hn⟩)) :=
        by ring
      rw [hrew]; exact mul_pos (neg_pos.mpr hneg) hs
    · by_cases hk1 : k.val = 1
      · have hp1 : p k = 0 := by simp only [p, hk1, Nat.one_ne_zero, ↓reduceDIte]
        rw [hp1, hk1, Nat.add_sub_cancel]
        simpa only [Nat.add_sub_cancel] using
          eval_zero_monicQLaguerre_sign_of_mem_Ioo (n := n + 1) (by omega) hδ₀ hδ₁ hq₀ hq₁
      · by_cases hkn : k.val ≤ n
        · simp only [p, hk0, hk1, hkn, ↓reduceDIte]
          let i : Fin n := ⟨k.val - 1, by omega⟩
          have hsu := congrArg (eval (monicQLaguerreZero n δ q i)) (monicQLaguerre_succ_eq n δ hq₀)
          simp only [eval_add, eval_mul, eval_neg, eval_C, eval_X,
            eval_monicQLaguerreZero_of_mem_Ioo hδ₀ hδ₁ hq₀ hq₁, mul_zero, zero_add] at hsu
          have hpos := monicQLaguerreZero_pos_of_pos_idx hδ₀ hδ₁ hq₀ hq₁ (i := i)
            (by dsimp [i]; omega)
          have hs := eval_sign_shift_one_at_zero hδ₀ hδ₁ hq₀ hq₁ i
          have hexp : n + 1 - k.val = n - i.val := by dsimp [i]; omega
          rw [hsu, hexp, show (-1 : ℝ) ^ (n - i.val) * (monicQLaguerreZero n δ q i *
              (monicQLaguerre n (δ + 1) q).eval (monicQLaguerreZero n δ q i)) =
            monicQLaguerreZero n δ q i * ((-1 : ℝ) ^ (n - i.val) *
              (monicQLaguerre n (δ + 1) q).eval (monicQLaguerreZero n δ q i)) by ring]
          exact mul_pos hpos hs
        · have hpM : p k = M := by simp only [p, hk0, hk1, hkn, ↓reduceDIte]
          have hkeq : k.val = n + 1 := by have := k.isLt; omega
          rw [hpM, hkeq, Nat.sub_self, pow_zero, one_mul]; exact hM_eval
  have hIoo := monicQLaguerreZero_mem_Ioo_of_eval_mul_neg (n := n + 1) (δ := δ) (q := q)
    (a := fun k ↦ p k.castSucc) (b := fun k ↦ p k.succ)
    (fun _ ↦ hp_mono Fin.castSucc_lt_succ)
    (fun _ _ hij ↦ hp_mono.monotone (Fin.succ_le_castSucc_iff.mpr hij))
    (fun k ↦ by
      have hs0 := hp_sign k.castSucc
      have hexp : n + 1 - (k.castSucc).val = (n + 1 - (k.succ).val) + 1 := by
        simp [Fin.val_castSucc, Fin.val_succ]; omega
      rw [hexp] at hs0; exact mul_neg_of_alt_sign_pos hs0 (hp_sign k.succ))
  refine ⟨?_, ?_, ?_, fun i hi ↦ ⟨?_, ?_⟩⟩
  · simpa only [p, Fin.val_castSucc, ↓reduceDIte] using (hIoo ⟨0, by omega⟩).1
  · simpa only [p, Fin.val_succ, zero_add, Nat.one_ne_zero, ↓reduceDIte] using
      (hIoo ⟨0, by omega⟩).2
  · simpa only [p, Fin.val_castSucc, Nat.one_ne_zero, ↓reduceDIte] using (hIoo ⟨1, by omega⟩).1
  · have hpeq : p i.castSucc.succ = monicQLaguerreZero n δ q i := by
      simp only [p, Fin.val_succ, Fin.val_castSucc, show ¬ (i.val + 1 = 0) by omega,
        show ¬ (i.val + 1 = 1) by omega, show i.val + 1 ≤ n by omega, ↓reduceDIte,
        Nat.add_sub_cancel, Fin.eta]
    exact hpeq ▸ (hIoo i.castSucc).2
  · have hpeq : p i.succ.castSucc = monicQLaguerreZero n δ q i := by
      simp only [p, Fin.val_castSucc, Fin.val_succ, show ¬ (i.val + 1 = 0) by omega,
        show ¬ (i.val + 1 = 1) by omega, show i.val + 1 ≤ n by omega, ↓reduceDIte,
        Nat.add_sub_cancel, Fin.eta]
    exact hpeq ▸ (hIoo i.succ).1

/-- Positive-half-line strict interlacing of `monicQLaguerre n δ q` and
`monicQLaguerre (n + 1) δ q` for `1 ≤ n`, `-2 < δ < -1`, and `0 < q < 1`. -/
theorem monicQLaguerre_strictInterlacesOn_Ioi_succ {n : ℕ} {δ q : ℝ} (hn : 1 ≤ n)
    (hδ₀ : -2 < δ) (hδ₁ : δ < -1) (hq₀ : 0 < q) (hq₁ : q < 1) :
    StrictInterlacesOn (Set.Ioi 0) (monicQLaguerre n δ q) (monicQLaguerre (n + 1) δ q) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have ht1 := (monicQLaguerreZero_s2t1 (Nat.succ_pos m) hδ₀ hδ₁ hq₀ hq₁).2.2.2
  rw [strictInterlacesOn_iff]
  refine ⟨monicQLaguerre_ne_zero (m + 1) δ q, monicQLaguerre_ne_zero (m + 2) δ q,
    splits_monicQLaguerre_of_mem_Ioo (m + 1) hδ₀ hδ₁ hq₀ hq₁,
    splits_monicQLaguerre_of_mem_Ioo (m + 2) hδ₀ hδ₁ hq₀ hq₁,
    nodup_roots_monicQLaguerre_of_mem_Ioo (m + 1) hδ₀ hδ₁ hq₀ hq₁,
    nodup_roots_monicQLaguerre_of_mem_Ioo (m + 2) hδ₀ hδ₁ hq₀ hq₁,
    strictInterlacesSets_of_strictMono_succ
      (a := fun j : Fin m ↦ monicQLaguerreZero (m + 1) δ q j.succ)
      (b := fun j : Fin (m + 1) ↦ monicQLaguerreZero (m + 2) δ q j.succ)
      (fun _ _ hij ↦ strictMono_monicQLaguerreZero_of_mem_Ioo (m + 1) hδ₀ hδ₁ hq₀ hq₁
        (Fin.succ_lt_succ_iff.mpr hij))
      (fun _ _ hij ↦ strictMono_monicQLaguerreZero_of_mem_Ioo (m + 2) hδ₀ hδ₁ hq₀ hq₁
        (Fin.succ_lt_succ_iff.mpr hij))
      (fun _ ↦ mem_rootsIn_Ioi_monicQLaguerre_iff (Nat.succ_pos m) hδ₀ hδ₁ hq₀ hq₁)
      (fun _ ↦ mem_rootsIn_Ioi_monicQLaguerre_iff (by omega) hδ₀ hδ₁ hq₀ hq₁)
      (fun j ↦ ht1 j.succ (Nat.succ_pos j.val))⟩

/-- Global strict interlacing of `X * monicQLaguerre n δ q` and `monicQLaguerre (n + 1) δ q` for
`1 ≤ n`, `-2 < δ < -1`, and `0 < q < 1`. -/
theorem X_mul_monicQLaguerre_strictInterlaces_succ {n : ℕ} {δ q : ℝ} (hn : 1 ≤ n)
    (hδ₀ : -2 < δ) (hδ₁ : δ < -1) (hq₀ : 0 < q) (hq₁ : q < 1) :
    StrictInterlaces (X * monicQLaguerre n δ q) (monicQLaguerre (n + 1) δ q) := by
  rcases monicQLaguerreZero_s2t1 hn hδ₀ hδ₁ hq₀ hq₁ with ⟨hz0, hz1, hz2, hpos⟩
  rcases X_mul_props (monicQLaguerre_ne_zero n δ q)
    (splits_monicQLaguerre_of_mem_Ioo n hδ₀ hδ₁ hq₀ hq₁)
    (nodup_roots_monicQLaguerre_of_mem_Ioo n hδ₀ hδ₁ hq₀ hq₁)
    (zero_notMem_roots_monicQLaguerre_of_mem_Ioo n hδ₀ hδ₁ hq₀ hq₁) with
    ⟨hX0, hXsp, hXnd, hXfin⟩
  let a : Fin (n + 1) → ℝ := fun k ↦
    if hk0 : k.val = 0 then monicQLaguerreZero n δ q ⟨0, hn⟩
    else if hk1 : k.val = 1 then 0
    else monicQLaguerreZero n δ q ⟨k.val - 1, by omega⟩
  have ha_mono : StrictMono a := Fin.strictMono_iff_lt_succ.mpr fun k ↦ by
    by_cases hk0 : k.val = 0
    · simp only [a, Fin.val_castSucc, hk0, ↓reduceDIte, Fin.val_succ, zero_add, Nat.one_ne_zero]
      exact monicQLaguerreZero_zero_lt_zero hn hδ₀ hδ₁ hq₀ hq₁
    · by_cases hk1 : k.val = 1
      · simp only [a, Fin.val_castSucc, hk1, Nat.one_ne_zero, ↓reduceDIte, Fin.val_succ,
          show ¬ (1 + 1 = 0) by omega, show ¬ (1 + 1 = 1) by omega]
        exact monicQLaguerreZero_pos_of_pos_idx hδ₀ hδ₁ hq₀ hq₁ (by dsimp; omega)
      · simp only [a, Fin.val_castSucc, hk0, hk1, ↓reduceDIte, Fin.val_succ,
          show ¬ (k.val + 1 = 0) by omega, show ¬ (k.val + 1 = 1) by omega]
        exact strictMono_monicQLaguerreZero_of_mem_Ioo n hδ₀ hδ₁ hq₀ hq₁
          (Fin.lt_def.mpr (by dsimp; omega))
  have ha_mem : ∀ x : ℝ, x ∈ (X * monicQLaguerre n δ q).roots.toFinset ↔ ∃ k, a k = x := fun x ↦ by
    rw [hXfin, Finset.mem_insert, Multiset.mem_toFinset,
      mem_roots_monicQLaguerre_iff_of_mem_Ioo hδ₀ hδ₁ hq₀ hq₁]
    refine ⟨?_, ?_⟩
    · rintro (rfl | ⟨i, rfl⟩)
      · exact ⟨⟨1, by omega⟩, by simp [a]⟩
      · by_cases hi0 : i.val = 0
        · exact ⟨⟨0, by omega⟩, by simp only [a, ↓reduceDIte, show i = ⟨0, hn⟩ from Fin.ext hi0]⟩
        · exact ⟨⟨i.val + 1, by omega⟩, by
            simp only [a, show ¬ (i.val + 1 = 0) by omega, show ¬ (i.val + 1 = 1) by omega,
              ↓reduceDIte, Nat.add_sub_cancel, Fin.eta]⟩
    · rintro ⟨k, rfl⟩
      by_cases hk0 : k.val = 0
      · exact Or.inr ⟨⟨0, hn⟩, by simp only [a, hk0, ↓reduceDIte]⟩
      · by_cases hk1 : k.val = 1
        · exact Or.inl (by simp only [a, hk1, Nat.one_ne_zero, ↓reduceDIte])
        · exact Or.inr ⟨⟨k.val - 1, by omega⟩, by simp only [a, hk0, hk1, ↓reduceDIte]⟩
  rw [strictInterlaces_iff]
  refine ⟨hX0, monicQLaguerre_ne_zero (n + 1) δ q, hXsp,
    splits_monicQLaguerre_of_mem_Ioo (n + 1) hδ₀ hδ₁ hq₀ hq₁, hXnd,
    nodup_roots_monicQLaguerre_of_mem_Ioo (n + 1) hδ₀ hδ₁ hq₀ hq₁,
    strictInterlacesSets_of_strictMono_eq ha_mono
      (strictMono_monicQLaguerreZero_of_mem_Ioo (n + 1) hδ₀ hδ₁ hq₀ hq₁) ha_mem
      (fun x ↦ by
        rw [Multiset.mem_toFinset, mem_roots_monicQLaguerre_iff_of_mem_Ioo hδ₀ hδ₁ hq₀ hq₁])
      ⟨fun k ↦ ?_, fun k hk ↦ ?_⟩⟩
  · by_cases hk0 : k.val = 0
    · rw [show k = ⟨0, by omega⟩ from Fin.ext hk0]; simpa only [a, ↓reduceDIte] using hz0
    · by_cases hk1 : k.val = 1
      · rw [show k = ⟨1, by omega⟩ from Fin.ext hk1]
        simpa only [a, Nat.one_ne_zero, ↓reduceDIte] using hz2
      · simp only [a, hk0, hk1, ↓reduceDIte]
        have heq : (⟨k.val - 1, by omega⟩ : Fin n).succ = k := Fin.ext (by dsimp; omega)
        rw [← heq]; exact (hpos ⟨k.val - 1, by omega⟩ (by dsimp; omega)).2
  · by_cases hk0 : k.val = 0
    · have ha1 : a ⟨k.val + 1, hk⟩ = 0 := by
        simp only [a, hk0, zero_add, Nat.one_ne_zero, ↓reduceDIte]
      have hkz : monicQLaguerreZero (n + 1) δ q k = monicQLaguerreZero (n + 1) δ q ⟨0, by omega⟩ :=
        congrArg _ (Fin.ext hk0)
      rw [ha1, hkz]; exact hz1
    · have ha1 : a ⟨k.val + 1, hk⟩ = monicQLaguerreZero n δ q ⟨k.val, by omega⟩ := by
        simp only [a, show ¬ (k.val + 1 = 0) by omega, show ¬ (k.val + 1 = 1) by omega, ↓reduceDIte,
          Nat.add_sub_cancel]
      have hkz : monicQLaguerreZero (n + 1) δ q k =
          monicQLaguerreZero (n + 1) δ q (⟨k.val, by omega⟩ : Fin n).castSucc :=
        congrArg _ (Fin.ext rfl)
      rw [ha1, hkz]; exact (hpos ⟨k.val, by omega⟩ (Nat.pos_of_ne_zero hk0)).1

/-- Non-interlacing of consecutive quasi-orthogonal $q$-Laguerre polynomials: for `1 ≤ n`,
`-2 < δ < -1`, and `0 < q < 1`, `monicQLaguerre n δ q` and `monicQLaguerre (n + 1) δ q` do not
strictly interlace on `ℝ`. -/
theorem not_strictInterlaces_monicQLaguerre_succ {n : ℕ} {δ q : ℝ} (hn : 1 ≤ n)
    (hδ₀ : -2 < δ) (hδ₁ : δ < -1) (hq₀ : 0 < q) (hq₁ : q < 1) :
    ¬ StrictInterlaces (monicQLaguerre n δ q) (monicQLaguerre (n + 1) δ q) := by
  intro hinter
  have hs1 := sort_roots_monicQLaguerre_of_card
    (card_roots_toFinset_monicQLaguerre_of_mem_Ioo n hδ₀ hδ₁ hq₀ hq₁)
  have hs2 := sort_roots_monicQLaguerre_of_card
    (card_roots_toFinset_monicQLaguerre_of_mem_Ioo (n + 1) hδ₀ hδ₁ hq₀ hq₁)
  rcases (strictInterlacesSets_iff _ _).mp ((strictInterlaces_iff _ _).mp hinter).2.2.2.2.2.2 with
    ⟨_, ⟨_, hlt⟩ | ⟨hlen, _⟩ | ⟨hlen, _⟩⟩
  · have h0 := (hlt 0 (by rw [hs1, List.length_ofFn]; omega) (by rw [hs2, List.length_ofFn]; omega)
      (by rw [hs2, List.length_ofFn]; omega)).1
    simp only [hs1, hs2, List.getElem_ofFn] at h0
    linarith [(monicQLaguerreZero_s2t1 hn hδ₀ hδ₁ hq₀ hq₁).1]
  · rw [hs1, hs2, List.length_ofFn, List.length_ofFn] at hlen; omega
  · rw [hs1, hs2, List.length_ofFn, List.length_ofFn] at hlen; omega

/-- Consecutive quasi-orthogonal $q$-Laguerre polynomials `monicQLaguerre n δ q` and
`monicQLaguerre (n + 1) δ q` are coprime for `1 ≤ n`, `-2 < δ < -1`, and `0 < q < 1`. -/
theorem isCoprime_monicQLaguerre_succ {n : ℕ} {δ q : ℝ} (hn : 1 ≤ n)
    (hδ₀ : -2 < δ) (hδ₁ : δ < -1) (hq₀ : 0 < q) (hq₁ : q < 1) :
    IsCoprime (monicQLaguerre n δ q) (monicQLaguerre (n + 1) δ q) :=
  IsCoprime.of_mul_left_right
    (StrictInterlaces.isCoprime (X_mul_monicQLaguerre_strictInterlaces_succ hn hδ₀ hδ₁ hq₀ hq₁))

/-- Adjacent-degree shift-`1` strict interlacing (`main.tex:235-237`): for `1 ≤ n`, `-2 < δ < -1`,
and `0 < q < 1`, `monicQLaguerre n δ q` and `monicQLaguerre (n - 1) (δ + 1) q` strictly interlace.
-/
theorem monicQLaguerre_strictInterlaces_sub_one_shift_one {n : ℕ} {δ q : ℝ} (hn : 1 ≤ n)
    (hδ₀ : -2 < δ) (hδ₁ : δ < -1) (hq₀ : 0 < q) (hq₁ : q < 1) :
    StrictInterlaces (monicQLaguerre n δ q) (monicQLaguerre (n - 1) (δ + 1) q) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simpa only [Nat.add_sub_cancel] using
    monicQLaguerre_succ_strictInterlaces_shift_one m hδ₀ hδ₁ hq₀ hq₁

end Theorem1

end Papers.arxiv_2108_07517
