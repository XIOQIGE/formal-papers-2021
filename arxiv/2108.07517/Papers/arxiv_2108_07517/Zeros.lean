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

import Mathlib.Analysis.Polynomial.Basic

/-!
# Zero Enumeration and Classical Interlacing of Monic $q$-Laguerre Polynomials

Canonical ascending zero enumeration `monicQLaguerreZero` for the monic $q$-Laguerre polynomials
$\tilde{L}_n^{(\delta)}(z; q)$, real-rootedness and consecutive-degree/parameter-shift interlacing
in the orthogonal regime $\alpha > -1$, real-rootedness and positive/negative root partition in the
order-$1$ quasi-orthogonal regime $\delta \in (-2, -1)$, same-degree and adjacent-degree
interlacing between $\tilde{L}_n^{(\delta)}(z; q)$, $\tilde{L}_{n+1}^{(\delta)}(z; q)$, and
$\tilde{L}_n^{(\delta + 1)}(z; q)$, and reusable coprimality and sign-product helpers for
consecutive root intervals.

## Main declarations

- `isCoprime_iff_disjoint_roots_of_splits`, `eval_mul_neg_of_existsUnique_root_mem_Ioo`,
  `eval_mul_pos_of_forall_root_notMem_Icc`, `eval_mul_neg_of_strictMono_interlaces`,
  `eval_mul_pos_of_strictMono_notMem_Icc`: coprimality criterion via disjoint root sets and
  sign-product criteria across intervals containing one or zero simple roots.
- `monicQLaguerreZero`, `strictMono_monicQLaguerreZero_of_card`,
  `monicQLaguerreZero_mem_roots_of_card`, `eval_monicQLaguerreZero_of_card`,
  `mem_roots_monicQLaguerre_iff_of_card`, `roots_toFinset_monicQLaguerre_of_card`,
  `sort_roots_monicQLaguerre_of_card`, `splits_monicQLaguerre_of_card`,
  `nodup_roots_monicQLaguerre_of_card`: canonical ascending zero enumeration and cardinality-guarded
  interface.
- `splits_monicQLaguerre_of_gt_neg_one`, `nodup_roots_monicQLaguerre_of_gt_neg_one`,
  `card_roots_toFinset_monicQLaguerre_of_gt_neg_one`, `monicQLaguerreZero_pos_of_gt_neg_one`,
  `rootsIn_Ioi_monicQLaguerre_of_gt_neg_one`, `monicQLaguerre_strictInterlaces_succ_of_gt_neg_one`,
  `eval_monicQLaguerre_sign_of_gt_neg_one_of_lt_zero`,
  `monicQLaguerre_strictInterlaces_param_shift_of_gt_neg_one`,
  `monicQLaguerreZero_lt_param_shift_of_gt_neg_one`, `monicQLaguerreZero_s3t1e3`:
  real-rootedness, positivity of zeros, consecutive-degree interlacing, negative-half-line sign
  formula, and parameter-shift interlacing for $\alpha > -1$.
- `splits_monicQLaguerre_of_mem_Ioo`, `nodup_roots_monicQLaguerre_of_mem_Ioo`,
  `card_roots_toFinset_monicQLaguerre_of_mem_Ioo`, `monicQLaguerreZero_zero_lt_zero`,
  `monicQLaguerreZero_pos_of_pos_idx`, `zero_notMem_roots_monicQLaguerre_of_mem_Ioo`,
  `mem_rootsIn_Ioi_monicQLaguerre_iff`, `card_rootsIn_Ioi_monicQLaguerre_of_mem_Ioo`,
  `monicQLaguerre_strictInterlaces_shift_one`, `monicQLaguerreZero_s1e5`,
  `monicQLaguerre_succ_strictInterlaces_shift_one`, `monicQLaguerreZero_s1e6`: real-rootedness,
  single negative root and $n - 1$ positive roots, and parameter-shift interlacing for
  $\delta \in (-2, -1)$.

## Source correspondence

- `main.tex` (`arXiv:2108.07517v1`):
  - `main.tex:119-124`: `monicQLaguerreZero`, `splits_monicQLaguerre_of_mem_Ioo`,
    `nodup_roots_monicQLaguerre_of_mem_Ioo`, `monicQLaguerreZero_zero_lt_zero`,
    `monicQLaguerreZero_pos_of_pos_idx`, `mem_rootsIn_Ioi_monicQLaguerre_iff`,
    `card_rootsIn_Ioi_monicQLaguerre_of_mem_Ioo`.
  - ``, `\eqref{s1e5}`, `main.tex:127-133`:
    `monicQLaguerre_strictInterlaces_shift_one`, `monicQLaguerreZero_s1e5`.
  - ``, `\eqref{s1e6}`, `main.tex:134-139`:
    `monicQLaguerre_succ_strictInterlaces_shift_one`, `monicQLaguerreZero_s1e6`.
  - `\eqref{s3t1e3}`, `main.tex:338-341`:
    `monicQLaguerre_strictInterlaces_param_shift_of_gt_neg_one`,
    `monicQLaguerreZero_lt_param_shift_of_gt_neg_one`, `monicQLaguerreZero_s3t1e3`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2108_07517

open Polynomial

/-! ### Coprimality, sign-product, and asymptotic tail helpers -/

private lemma isCoprime_X_sub_C_of_ne {a b : ℝ} (hab : a ≠ b) :
    IsCoprime (X - C a) (X - C b) := by
  have hsub : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  refine ⟨C (b - a)⁻¹, -C (b - a)⁻¹, ?_⟩
  calc C (b - a)⁻¹ * (X - C a) + -C (b - a)⁻¹ * (X - C b)
      = C (b - a)⁻¹ * (C b - C a) := by ring
    _ = C ((b - a)⁻¹ * (b - a)) := by rw [← map_sub, ← map_mul]
    _ = 1 := by rw [inv_mul_cancel₀ hsub, C_1]

private lemma isCoprime_multiset_prod_left {M : Multiset ℝ} {q : ℝ[X]}
    (h : ∀ a ∈ M, IsCoprime (X - C a) q) :
    IsCoprime (M.map fun a ↦ X - C a).prod q := by
  induction M using Multiset.induction_on with
  | empty => simp only [Multiset.map_zero, Multiset.prod_zero]; exact isCoprime_one_left
  | cons a M ih =>
    rw [Multiset.map_cons, Multiset.prod_cons]
    exact (h a (Multiset.mem_cons_self a M)).mul_left
      (ih fun b hb ↦ h b (Multiset.mem_cons_of_mem hb))

/-- Two nonzero real-splitting polynomials `f` and `g` are coprime if and only if their finite sets
of real roots are disjoint. -/
theorem isCoprime_iff_disjoint_roots_of_splits {f g : ℝ[X]}
    (hf0 : f ≠ 0) (hg0 : g ≠ 0) (hf : f.Splits) (hg : g.Splits) :
    IsCoprime f g ↔ Disjoint f.roots.toFinset g.roots.toFinset := by
  refine ⟨fun hcop ↦ Finset.disjoint_left.mpr fun r hrf hrg ↦ ?_, fun hdisj ↦ ?_⟩
  · rcases hcop with ⟨u, v, huv⟩
    have hev := congrArg (eval r) huv
    simp [((mem_roots hf0).mp (Multiset.mem_toFinset.mp hrf)).eq_zero,
      ((mem_roots hg0).mp (Multiset.mem_toFinset.mp hrg)).eq_zero] at hev
  · have hcf : IsCoprime (C f.leadingCoeff) g :=
      ⟨C f.leadingCoeff⁻¹, 0, by
        rw [zero_mul, add_zero, ← map_mul, inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hf0), C_1]⟩
    have hcg : ∀ p : ℝ[X], IsCoprime p (C g.leadingCoeff) := fun p ↦
      ⟨0, C g.leadingCoeff⁻¹, by
        rw [zero_mul, zero_add, ← map_mul, inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hg0), C_1]⟩
    rw [hf.eq_prod_roots]
    refine hcf.mul_left (isCoprime_multiset_prod_left fun a ha ↦ ?_)
    rw [hg.eq_prod_roots]
    refine (hcg _).mul_right ((isCoprime_multiset_prod_left fun b hb ↦ ?_).symm)
    exact isCoprime_X_sub_C_of_ne fun hab ↦ Finset.disjoint_left.mp hdisj
      (hab ▸ Multiset.mem_toFinset.mpr ha) (Multiset.mem_toFinset.mpr hb)

private lemma mul_neg_of_alt_sign_pos {x y : ℝ} {k : ℕ}
    (hx : 0 < (-1 : ℝ) ^ (k + 1) * x) (hy : 0 < (-1 : ℝ) ^ k * y) : x * y < 0 := by
  have hprod : 0 < ((-1 : ℝ) ^ (k + 1) * x) * ((-1 : ℝ) ^ k * y) := mul_pos hx hy
  have hpow : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have hrew : ((-1 : ℝ) ^ (k + 1) * x) * ((-1 : ℝ) ^ k * y) = -(x * y) := by
    rw [pow_succ]; linear_combination -(x * y) * hpow
  linarith

private lemma mul_pos_of_same_sign_pos {x y : ℝ} {k : ℕ}
    (hx : 0 < (-1 : ℝ) ^ k * x) (hy : 0 < (-1 : ℝ) ^ k * y) : 0 < x * y := by
  have hprod : 0 < ((-1 : ℝ) ^ k * x) * ((-1 : ℝ) ^ k * y) := mul_pos hx hy
  have hpow : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have hrew : ((-1 : ℝ) ^ k * x) * ((-1 : ℝ) ^ k * y) = x * y := by
    linear_combination x * y * hpow
  linarith

/-- If a monic real-splitting polynomial `f` with simple roots enumerated in strictly increasing
order by `a : Fin m → ℝ` has a unique root strictly between consecutive terms `b j` and
`b ⟨j.val + 1, hj⟩` of a strictly increasing family `b : Fin k → ℝ` and vanishes at neither
endpoint, then `f.eval (b j) * f.eval (b ⟨j.val + 1, hj⟩) < 0`. -/
theorem eval_mul_neg_of_strictMono_interlaces {m k : ℕ} {f : ℝ[X]} {a : Fin m → ℝ} {b : Fin k → ℝ}
    (hf_monic : f.Monic) (hf_splits : f.Splits) (hf_nd : f.roots.Nodup)
    (ha_mono : StrictMono a) (ha_roots : ∀ x, x ∈ f.roots ↔ ∃ i, a i = x)
    (hb_mono : StrictMono b) {j : Fin k} (hj : j.val + 1 < k)
    (hb0 : ∀ i, b j ≠ a i) (hb1 : ∀ i, b ⟨j.val + 1, hj⟩ ≠ a i)
    (huniq : ∃! i : Fin m, b j < a i ∧ a i < b ⟨j.val + 1, hj⟩) :
    f.eval (b j) * f.eval (b ⟨j.val + 1, hj⟩) < 0 := by
  have hbj_lt : b j < b ⟨j.val + 1, hj⟩ := hb_mono (Fin.lt_def.mpr (Nat.lt_succ_self j.val))
  have hs0 := eval_sign_of_monic_splits_nodup hf_monic hf_splits hf_nd ha_mono ha_roots hb0
  have hs1 := eval_sign_of_monic_splits_nodup hf_monic hf_splits hf_nd ha_mono ha_roots hb1
  set S₀ : Finset (Fin m) := Finset.univ.filter fun i ↦ b j < a i
  set S₁ : Finset (Fin m) := Finset.univ.filter fun i ↦ b ⟨j.val + 1, hj⟩ < a i
  have hsub : S₁ ⊆ S₀ := fun i hi ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ i, hbj_lt.trans (Finset.mem_filter.mp hi).2⟩
  rcases huniq with ⟨i₀, hi₀, hi₀_uniq⟩
  have hsdiff_eq : S₀ \ S₁ = {i₀} := by
    ext i; simp only [S₀, S₁, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton, not_lt]
    exact ⟨fun ⟨h1, h2⟩ ↦ hi₀_uniq i ⟨h1, lt_of_le_of_ne h2 (hb1 i).symm⟩,
      fun h ↦ h ▸ ⟨hi₀.1, hi₀.2.le⟩⟩
  have hcard_eq : S₀.card = S₁.card + 1 := by
    have hsdiff_card : (S₀ \ S₁).card = 1 := by rw [hsdiff_eq, Finset.card_singleton]
    have hadd := Finset.card_sdiff_add_card_eq_card hsub; omega
  rw [hcard_eq] at hs0
  exact mul_neg_of_alt_sign_pos hs0 hs1

/-- If a monic real-splitting polynomial `f` with simple roots enumerated in strictly increasing
order by `a : Fin m → ℝ` has no root in `[b j, b ⟨j.val + 1, hj⟩]` for a strictly increasing family
`b : Fin k → ℝ`, then `0 < f.eval (b j) * f.eval (b ⟨j.val + 1, hj⟩)`. -/
theorem eval_mul_pos_of_strictMono_notMem_Icc {m k : ℕ} {f : ℝ[X]} {a : Fin m → ℝ} {b : Fin k → ℝ}
    (hf_monic : f.Monic) (hf_splits : f.Splits) (hf_nd : f.roots.Nodup)
    (ha_mono : StrictMono a) (ha_roots : ∀ x, x ∈ f.roots ↔ ∃ i, a i = x)
    (hb_mono : StrictMono b) {j : Fin k} (hj : j.val + 1 < k)
    (hno : ∀ i : Fin m, a i ∉ Set.Icc (b j) (b ⟨j.val + 1, hj⟩)) :
    0 < f.eval (b j) * f.eval (b ⟨j.val + 1, hj⟩) := by
  have hbj_le : b j ≤ b ⟨j.val + 1, hj⟩ := (hb_mono (Fin.lt_def.mpr (Nat.lt_succ_self j.val))).le
  have hb0 : ∀ i, b j ≠ a i := fun i h ↦ hno i (by rw [← h]; exact ⟨le_rfl, hbj_le⟩)
  have hb1 : ∀ i, b ⟨j.val + 1, hj⟩ ≠ a i := fun i h ↦ hno i (by rw [← h]; exact ⟨hbj_le, le_rfl⟩)
  have hs0 := eval_sign_of_monic_splits_nodup hf_monic hf_splits hf_nd ha_mono ha_roots hb0
  have hs1 := eval_sign_of_monic_splits_nodup hf_monic hf_splits hf_nd ha_mono ha_roots hb1
  have hfilt : (Finset.univ.filter fun i : Fin m ↦ b j < a i) =
      Finset.univ.filter fun i : Fin m ↦ b ⟨j.val + 1, hj⟩ < a i := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hlt ↦ by_contra fun hle ↦ hno i ⟨hlt.le, not_lt.mp hle⟩,
      fun hlt ↦ hbj_le.trans_lt hlt⟩
  rw [hfilt] at hs0
  exact mul_pos_of_same_sign_pos hs0 hs1

private lemma mem_roots_iff_orderEmbOfFin (f : ℝ[X]) (x : ℝ) :
    x ∈ f.roots ↔ ∃ i, f.roots.toFinset.orderEmbOfFin rfl i = x := by
  rw [← Multiset.mem_toFinset, ← Finset.mem_coe,
    ← Finset.range_orderEmbOfFin f.roots.toFinset rfl, Set.mem_range]

/-- If a monic real-splitting polynomial `f` with simple roots vanishes at neither `u` nor `v` and
has a unique root in `(u, v)`, then `f.eval u * f.eval v < 0`. -/
theorem eval_mul_neg_of_existsUnique_root_mem_Ioo {f : ℝ[X]} {u v : ℝ}
    (hf_monic : f.Monic) (hf_splits : f.Splits) (hf_nd : f.roots.Nodup)
    (hu : u ∉ f.roots) (hv : v ∉ f.roots) (huniq : ∃! r, r ∈ f.roots ∧ r ∈ Set.Ioo u v) :
    f.eval u * f.eval v < 0 := by
  let a := f.roots.toFinset.orderEmbOfFin rfl
  rcases huniq with ⟨r₀, ⟨hr₀_mem, hr₀_Ioo⟩, hr₀_uniq⟩
  let b : Fin 2 → ℝ := ![u, v]
  have hb_mono : StrictMono b :=
    Fin.strictMono_iff_lt_succ.mpr fun k ↦ by fin_cases k; exact hr₀_Ioo.1.trans hr₀_Ioo.2
  rcases (mem_roots_iff_orderEmbOfFin f r₀).mp hr₀_mem with ⟨i₀, rfl⟩
  exact eval_mul_neg_of_strictMono_interlaces hf_monic hf_splits hf_nd a.strictMono
    (mem_roots_iff_orderEmbOfFin f) hb_mono (j := 0) (by omega)
    (fun i h ↦ hu ((mem_roots_iff_orderEmbOfFin f u).mpr ⟨i, by simpa [b] using h.symm⟩))
    (fun i h ↦ hv ((mem_roots_iff_orderEmbOfFin f v).mpr ⟨i, by simpa [b] using h.symm⟩))
    ⟨i₀, by simpa [b] using hr₀_Ioo, fun i hi ↦ a.injective
      (hr₀_uniq (a i) ⟨(mem_roots_iff_orderEmbOfFin f (a i)).mpr ⟨i, rfl⟩, by simpa [b] using hi⟩)⟩

/-- If `u ≤ v` and a monic real-splitting polynomial `f` with simple roots has no root in `[u, v]`,
then `0 < f.eval u * f.eval v`. -/
theorem eval_mul_pos_of_forall_root_notMem_Icc {f : ℝ[X]} {u v : ℝ}
    (hf_monic : f.Monic) (hf_splits : f.Splits) (hf_nd : f.roots.Nodup)
    (huv : u ≤ v) (hno : ∀ r ∈ f.roots, r ∉ Set.Icc u v) :
    0 < f.eval u * f.eval v := by
  rcases eq_or_lt_of_le huv with rfl | hlt
  · exact mul_self_pos.mpr fun h0 ↦ hno u ((mem_roots hf_monic.ne_zero).mpr h0) ⟨le_rfl, le_rfl⟩
  · let a := f.roots.toFinset.orderEmbOfFin rfl
    let b : Fin 2 → ℝ := ![u, v]
    have hb_mono : StrictMono b :=
      Fin.strictMono_iff_lt_succ.mpr fun k ↦ by fin_cases k; exact hlt
    exact eval_mul_pos_of_strictMono_notMem_Icc hf_monic hf_splits hf_nd a.strictMono
      (mem_roots_iff_orderEmbOfFin f) hb_mono (j := 0) (by omega) fun i ↦ by
        simpa [b] using hno (a i) ((mem_roots_iff_orderEmbOfFin f (a i)).mpr ⟨i, rfl⟩)

private lemma exists_gt_eval_pos_of_monic {f : ℝ[X]} (hf : f.Monic) (B : ℝ) :
    ∃ M > B, 0 < f.eval M := by
  rcases eq_zero_or_pos f.natDegree with h0 | hpos
  · rw [eq_one_of_monic_natDegree_zero hf h0]; exact ⟨B + 1, by linarith, by simp⟩
  · have hdeg : 0 < f.degree := (degree_eq_natDegree hf.ne_zero).symm ▸ WithBot.coe_pos.mpr hpos
    have htend := f.tendsto_atTop_of_leadingCoeff_nonneg hdeg (by simp [hf.leadingCoeff])
    rcases ((Filter.eventually_gt_atTop B).and (htend.eventually_gt_atTop 0)).exists with
      ⟨M, hBM, hM⟩
    exact ⟨M, hBM, hM⟩

private lemma exists_lt_sign_eval_pos_of_monic {f : ℝ[X]} (hf : f.Monic) (B : ℝ) :
    ∃ M < B, 0 < (-1 : ℝ) ^ f.natDegree * f.eval M := by
  let g : ℝ[X] := C ((-1 : ℝ) ^ f.natDegree) * f.comp (-X)
  have hg : g.Monic := by
    rw [Monic.def, leadingCoeff_mul, leadingCoeff_C, comp_neg_X_leadingCoeff_eq, hf.leadingCoeff,
      mul_one, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  rcases exists_gt_eval_pos_of_monic hg (-B) with ⟨t, htB, hgt⟩
  exact ⟨-t, by linarith, by simpa [g] using hgt⟩

/-! ### Canonical ascending zero enumeration `monicQLaguerreZero` -/

/-- Canonical strictly increasing `Fin n`-indexed enumeration of the real zeros of
`monicQLaguerre n δ q` when `(monicQLaguerre n δ q).roots.toFinset.card = n` (and `0` otherwise).
In $0$-indexed `Fin n`, `monicQLaguerreZero n δ q i` represents the $(i + 1)$-th smallest root
$z_{i+1, n}$ of $\tilde{L}_n^{(\delta)}(z; q)$. -/
noncomputable def monicQLaguerreZero (n : ℕ) (δ q : ℝ) (i : Fin n) : ℝ :=
  if h : (monicQLaguerre n δ q).roots.toFinset.card = n then
    (monicQLaguerre n δ q).roots.toFinset.orderEmbOfFin h i
  else 0

theorem monicQLaguerreZero_def (n : ℕ) (δ q : ℝ) (i : Fin n) :
    monicQLaguerreZero n δ q i =
      if h : (monicQLaguerre n δ q).roots.toFinset.card = n then
        (monicQLaguerre n δ q).roots.toFinset.orderEmbOfFin h i
      else 0 := rfl

section CardAPI

private lemma monicQLaguerreZero_eq_orderEmbOfFin {n : ℕ} {δ q : ℝ}
    (hcard : (monicQLaguerre n δ q).roots.toFinset.card = n) :
    monicQLaguerreZero n δ q = (monicQLaguerre n δ q).roots.toFinset.orderEmbOfFin hcard := by
  ext i; simp only [monicQLaguerreZero_def, hcard, ↓reduceDIte]

/-- When `monicQLaguerre n δ q` has `n` distinct real roots, `monicQLaguerreZero n δ q` is
strictly monotone. -/
theorem strictMono_monicQLaguerreZero_of_card {n : ℕ} {δ q : ℝ}
    (hcard : (monicQLaguerre n δ q).roots.toFinset.card = n) :
    StrictMono (monicQLaguerreZero n δ q) := by
  rw [monicQLaguerreZero_eq_orderEmbOfFin hcard]
  exact ((monicQLaguerre n δ q).roots.toFinset.orderEmbOfFin hcard).strictMono
/-- Every `monicQLaguerreZero n δ q i` belongs to `(monicQLaguerre n δ q).roots` when
`(monicQLaguerre n δ q).roots.toFinset.card = n`. -/
theorem monicQLaguerreZero_mem_roots_of_card {n : ℕ} {δ q : ℝ}
    (hcard : (monicQLaguerre n δ q).roots.toFinset.card = n) (i : Fin n) :
    monicQLaguerreZero n δ q i ∈ (monicQLaguerre n δ q).roots := by
  rw [congrFun (monicQLaguerreZero_eq_orderEmbOfFin hcard) i, ← Multiset.mem_toFinset]
  exact Finset.orderEmbOfFin_mem _ hcard i
/-- Every `monicQLaguerreZero n δ q i` is a zero of `monicQLaguerre n δ q` when
`(monicQLaguerre n δ q).roots.toFinset.card = n`. -/
theorem eval_monicQLaguerreZero_of_card {n : ℕ} {δ q : ℝ}
    (hcard : (monicQLaguerre n δ q).roots.toFinset.card = n) (i : Fin n) :
    (monicQLaguerre n δ q).eval (monicQLaguerreZero n δ q i) = 0 :=
  (mem_roots (monicQLaguerre_ne_zero n δ q)).mp (monicQLaguerreZero_mem_roots_of_card hcard i)
/-- Membership in `(monicQLaguerre n δ q).roots` is equivalent to lying in the range of
`monicQLaguerreZero n δ q` when `(monicQLaguerre n δ q).roots.toFinset.card = n`. -/
theorem mem_roots_monicQLaguerre_iff_of_card {n : ℕ} {δ q : ℝ}
    (hcard : (monicQLaguerre n δ q).roots.toFinset.card = n) {r : ℝ} :
    r ∈ (monicQLaguerre n δ q).roots ↔ ∃ i, monicQLaguerreZero n δ q i = r := by
  rw [← Multiset.mem_toFinset, ← Finset.mem_coe,
    ← Finset.range_orderEmbOfFin (monicQLaguerre n δ q).roots.toFinset hcard,
    monicQLaguerreZero_eq_orderEmbOfFin hcard, Set.mem_range]
/-- The `toFinset` of roots of `monicQLaguerre n δ q` is the image of `monicQLaguerreZero n δ q`
when `(monicQLaguerre n δ q).roots.toFinset.card = n`. -/
theorem roots_toFinset_monicQLaguerre_of_card {n : ℕ} {δ q : ℝ}
    (hcard : (monicQLaguerre n δ q).roots.toFinset.card = n) :
    (monicQLaguerre n δ q).roots.toFinset = Finset.univ.image (monicQLaguerreZero n δ q) := by
  rw [monicQLaguerreZero_eq_orderEmbOfFin hcard, Finset.image_orderEmbOfFin_univ]
/-- Sorting `(monicQLaguerre n δ q).roots.toFinset` in ascending order yields
`List.ofFn (monicQLaguerreZero n δ q)` when `(monicQLaguerre n δ q).roots.toFinset.card = n`. -/
theorem sort_roots_monicQLaguerre_of_card {n : ℕ} {δ q : ℝ}
    (hcard : (monicQLaguerre n δ q).roots.toFinset.card = n) :
    (monicQLaguerre n δ q).roots.toFinset.sort (· ≤ ·) = List.ofFn (monicQLaguerreZero n δ q) := by
  rw [monicQLaguerreZero_eq_orderEmbOfFin hcard, List.ofFn_eq_map]
  exact (Finset.listMap_orderEmbOfFin_finRange _ hcard).symm
/-- When `(monicQLaguerre n δ q).roots.toFinset.card = n`, `monicQLaguerre n δ q` splits over `ℝ`.
-/
theorem splits_monicQLaguerre_of_card {n : ℕ} {δ q : ℝ}
    (hcard : (monicQLaguerre n δ q).roots.toFinset.card = n) : (monicQLaguerre n δ q).Splits := by
  have hle1 : (monicQLaguerre n δ q).roots.toFinset.card ≤ (monicQLaguerre n δ q).roots.card :=
    Multiset.toFinset_card_le _
  have hle2 : (monicQLaguerre n δ q).roots.card ≤ n := by
    simpa [natDegree_monicQLaguerre] using card_roots' (monicQLaguerre n δ q)
  rw [splits_iff_card_roots, natDegree_monicQLaguerre]; omega
/-- When `(monicQLaguerre n δ q).roots.toFinset.card = n`, all roots of `monicQLaguerre n δ q` are
simple. -/
theorem nodup_roots_monicQLaguerre_of_card {n : ℕ} {δ q : ℝ}
    (hcard : (monicQLaguerre n δ q).roots.toFinset.card = n) :
    (monicQLaguerre n δ q).roots.Nodup := by
  have hle_card : (monicQLaguerre n δ q).roots.card ≤ n := by
    simpa [natDegree_monicQLaguerre] using card_roots' (monicQLaguerre n δ q)
  have hdedup_card : (monicQLaguerre n δ q).roots.dedup.card = n := by
    rwa [← Multiset.toFinset_val, ← Finset.card_def]
  have hdedup_eq : (monicQLaguerre n δ q).roots.dedup = (monicQLaguerre n δ q).roots :=
    Multiset.eq_of_le_of_card_le (Multiset.dedup_le _) (by omega)
  exact hdedup_eq ▸ Multiset.nodup_dedup _

private lemma strictInterlaces_monicQLaguerre_of_card_succ {n : ℕ} {δ₁ δ₂ q : ℝ}
    (hc₁ : (monicQLaguerre n δ₁ q).roots.toFinset.card = n)
    (hc₂ : (monicQLaguerre (n + 1) δ₂ q).roots.toFinset.card = n + 1)
    (hinter : ∀ i : Fin n,
      monicQLaguerreZero (n + 1) δ₂ q i.castSucc < monicQLaguerreZero n δ₁ q i ∧
        monicQLaguerreZero n δ₁ q i < monicQLaguerreZero (n + 1) δ₂ q i.succ) :
    StrictInterlaces (monicQLaguerre n δ₁ q) (monicQLaguerre (n + 1) δ₂ q) := by
  rw [strictInterlaces_iff]
  exact ⟨monicQLaguerre_ne_zero n δ₁ q, monicQLaguerre_ne_zero (n + 1) δ₂ q,
    splits_monicQLaguerre_of_card hc₁, splits_monicQLaguerre_of_card hc₂,
    nodup_roots_monicQLaguerre_of_card hc₁, nodup_roots_monicQLaguerre_of_card hc₂,
    strictInterlacesSets_of_strictMono_succ
      (strictMono_monicQLaguerreZero_of_card hc₁) (strictMono_monicQLaguerreZero_of_card hc₂)
      (fun x ↦ by rw [Multiset.mem_toFinset, mem_roots_monicQLaguerre_iff_of_card hc₁])
      (fun x ↦ by rw [Multiset.mem_toFinset, mem_roots_monicQLaguerre_iff_of_card hc₂]) hinter⟩

private lemma strictInterlaces_monicQLaguerre_of_card_eq {n : ℕ} {δ₁ δ₂ q : ℝ}
    (hc₁ : (monicQLaguerre n δ₁ q).roots.toFinset.card = n)
    (hc₂ : (monicQLaguerre n δ₂ q).roots.toFinset.card = n)
    (hinter : (∀ i : Fin n, monicQLaguerreZero n δ₁ q i < monicQLaguerreZero n δ₂ q i) ∧
      ∀ (i : Fin n) (hi : i.val + 1 < n),
        monicQLaguerreZero n δ₂ q i < monicQLaguerreZero n δ₁ q ⟨i.val + 1, hi⟩) :
    StrictInterlaces (monicQLaguerre n δ₁ q) (monicQLaguerre n δ₂ q) := by
  rw [strictInterlaces_iff]
  exact ⟨monicQLaguerre_ne_zero n δ₁ q, monicQLaguerre_ne_zero n δ₂ q,
    splits_monicQLaguerre_of_card hc₁, splits_monicQLaguerre_of_card hc₂,
    nodup_roots_monicQLaguerre_of_card hc₁, nodup_roots_monicQLaguerre_of_card hc₂,
    strictInterlacesSets_of_strictMono_eq
      (strictMono_monicQLaguerreZero_of_card hc₁) (strictMono_monicQLaguerreZero_of_card hc₂)
      (fun x ↦ by rw [Multiset.mem_toFinset, mem_roots_monicQLaguerre_iff_of_card hc₁])
      (fun x ↦ by rw [Multiset.mem_toFinset, mem_roots_monicQLaguerre_iff_of_card hc₂]) hinter⟩

private lemma card_and_monicQLaguerreZero_mem_Ioo_of_eval_mul_neg {n : ℕ} {δ q : ℝ}
    {a b : Fin n → ℝ} (hab : ∀ i, a i < b i) (hsep : ∀ ⦃i j : Fin n⦄, i < j → b i ≤ a j)
    (hsign : ∀ i, (monicQLaguerre n δ q).eval (a i) * (monicQLaguerre n δ q).eval (b i) < 0) :
    (monicQLaguerre n δ q).roots.toFinset.card = n ∧
      ∀ i : Fin n, a i < monicQLaguerreZero n δ q i ∧ monicQLaguerreZero n δ q i < b i := by
  rcases splits_nodup_of_eval_mul_neg (degree_monicQLaguerre n δ q) hab hsep hsign with
    ⟨_, _, hcard, huniq, _⟩
  let rFn : Fin n → ℝ := fun i ↦ (huniq i).choose
  have hr_spec : ∀ i, rFn i ∈ (monicQLaguerre n δ q).roots ∧ rFn i ∈ Set.Ioo (a i) (b i) :=
    fun i ↦ (huniq i).choose_spec.1
  have hr_mono : StrictMono rFn := fun i j hij ↦
    ((hr_spec i).2.2.trans_le (hsep hij)).trans (hr_spec j).2.1
  have hr_eq : rFn = monicQLaguerreZero n δ q :=
    (Finset.orderEmbOfFin_unique hcard
      (fun i ↦ Multiset.mem_toFinset.mpr (hr_spec i).1) hr_mono).trans
      (monicQLaguerreZero_eq_orderEmbOfFin hcard).symm
  exact ⟨hcard, fun i ↦ hr_eq ▸ (hr_spec i).2⟩

private lemma card_and_bounds_of_zero_pos_seq {m : ℕ} {δ q : ℝ} {s : Fin (m + 1) → ℝ}
    (hs_mono : StrictMono s) (hs0 : 0 < s ⟨0, Nat.succ_pos m⟩)
    (h0_sign : 0 < (-1 : ℝ) ^ (m + 1) * (monicQLaguerre (m + 1) δ q).eval 0)
    (hs_sign : ∀ j : Fin (m + 1), 0 < (-1 : ℝ) ^ (m - j.val) *
      (monicQLaguerre (m + 1) δ q).eval (s j)) :
    (monicQLaguerre (m + 1) δ q).roots.toFinset.card = m + 1 ∧
      (∀ i : Fin (m + 1), 0 < monicQLaguerreZero (m + 1) δ q i) ∧
      (∀ i : Fin (m + 1), monicQLaguerreZero (m + 1) δ q i < s i) ∧
      ∀ (i : Fin (m + 1)) (hi : i.val + 1 < m + 1),
        s i < monicQLaguerreZero (m + 1) δ q ⟨i.val + 1, hi⟩ := by
  let pt : Fin (m + 2) → ℝ := fun k ↦ if hk0 : k.val = 0 then 0 else s ⟨k.val - 1, by omega⟩
  have hpt_mono : StrictMono pt := Fin.strictMono_iff_lt_succ.mpr fun k ↦ by
    by_cases hk0 : k.val = 0
    · simp only [pt, Fin.val_castSucc, hk0, ↓reduceDIte, Fin.val_succ, zero_add,
        Nat.one_ne_zero, Nat.sub_self]; exact hs0
    · simp only [pt, Fin.val_castSucc, hk0, ↓reduceDIte, Fin.val_succ,
        Nat.succ_ne_zero, Nat.add_sub_cancel]; exact hs_mono (Fin.lt_def.mpr (by dsimp; omega))
  have hpt_sign : ∀ k : Fin (m + 2),
      0 < (-1 : ℝ) ^ (m + 1 - k.val) * (monicQLaguerre (m + 1) δ q).eval (pt k) := fun k ↦ by
    by_cases hk0 : k.val = 0
    · simp only [pt, hk0, ↓reduceDIte, Nat.sub_zero]; exact h0_sign
    · simp only [pt, hk0, ↓reduceDIte]
      have hexp : m + 1 - k.val = m - (⟨k.val - 1, by omega⟩ : Fin (m + 1)).val := by dsimp; omega
      rw [hexp]; exact hs_sign ⟨k.val - 1, by omega⟩
  rcases card_and_monicQLaguerreZero_mem_Ioo_of_eval_mul_neg (n := m + 1) (δ := δ) (q := q)
    (a := fun i ↦ pt i.castSucc) (b := fun i ↦ pt i.succ)
    (fun _ ↦ hpt_mono Fin.castSucc_lt_succ)
    (fun _ _ hij ↦ hpt_mono.monotone (Fin.succ_le_castSucc_iff.mpr hij))
    (fun i ↦ by
      have hs_lo := hpt_sign i.castSucc
      have hexp : m + 1 - (i.castSucc).val = (m + 1 - (i.succ).val) + 1 := by
        simp [Fin.val_castSucc, Fin.val_succ]; omega
      rw [hexp] at hs_lo; exact mul_neg_of_alt_sign_pos hs_lo (hpt_sign i.succ)) with ⟨hcard, hIoo⟩
  have hz0_pos : 0 < monicQLaguerreZero (m + 1) δ q ⟨0, Nat.succ_pos m⟩ := by
    simpa [pt] using (hIoo ⟨0, Nat.succ_pos m⟩).1
  exact ⟨hcard, fun i ↦ hz0_pos.trans_le
      ((strictMono_monicQLaguerreZero_of_card hcard).monotone (Nat.zero_le i.val)),
    fun i ↦ by simpa [pt] using (hIoo i).2,
    fun i hi ↦ by simpa [pt] using (hIoo ⟨i.val + 1, hi⟩).1⟩

private lemma card_and_bounds_of_neg_zero_pos_seq {m : ℕ} {δ q : ℝ} {s : Fin (m + 1) → ℝ}
    (hs_mono : StrictMono s) (hs0 : 0 < s ⟨0, Nat.succ_pos m⟩)
    (h0_sign : 0 < (-1 : ℝ) ^ m * (monicQLaguerre (m + 1) δ q).eval 0)
    (hs_sign : ∀ j : Fin (m + 1), 0 < (-1 : ℝ) ^ (m - j.val) *
      (monicQLaguerre (m + 1) δ q).eval (s j)) :
    (monicQLaguerre (m + 1) δ q).roots.toFinset.card = m + 1 ∧
      monicQLaguerreZero (m + 1) δ q ⟨0, Nat.succ_pos m⟩ < 0 ∧
      (∀ i : Fin (m + 1), monicQLaguerreZero (m + 1) δ q i < s i) ∧
      ∀ (i : Fin (m + 1)) (hi : i.val + 1 < m + 1),
        s i < monicQLaguerreZero (m + 1) δ q ⟨i.val + 1, hi⟩ := by
  rcases exists_lt_sign_eval_pos_of_monic (monic_monicQLaguerre (m + 1) δ q) 0 with
    ⟨M, hM0, hM_sign⟩
  rw [natDegree_monicQLaguerre] at hM_sign
  let a : Fin (m + 1) → ℝ := fun i ↦ if hi0 : i.val = 0 then M else s ⟨i.val - 1, by omega⟩
  let b : Fin (m + 1) → ℝ := fun i ↦ if i.val = 0 then 0 else s i
  have hab : ∀ i : Fin (m + 1), a i < b i := fun i ↦ by
    by_cases hi0 : i.val = 0
    · simp only [a, b, hi0, ↓reduceDIte, ↓reduceIte]; exact hM0
    · simp only [a, b, hi0, ↓reduceDIte, ↓reduceIte]
      exact hs_mono (Fin.lt_def.mpr (by dsimp; omega))
  have hsep : ∀ ⦃i j : Fin (m + 1)⦄, i < j → b i ≤ a j := fun i j hij ↦ by
    have hj0 : j.val ≠ 0 := by omega
    by_cases hi0 : i.val = 0
    · simp only [a, b, hi0, hj0, ↓reduceDIte, ↓reduceIte]
      exact hs0.le.trans (hs_mono.monotone (Nat.zero_le _))
    · simp only [a, b, hi0, hj0, ↓reduceDIte, ↓reduceIte]
      exact hs_mono.monotone (Fin.le_def.mpr (by dsimp; omega))
  have hsign : ∀ i : Fin (m + 1),
      (monicQLaguerre (m + 1) δ q).eval (a i) * (monicQLaguerre (m + 1) δ q).eval (b i) < 0 := by
    intro i; by_cases hi0 : i.val = 0
    · simp only [a, b, hi0, ↓reduceDIte, ↓reduceIte]
      exact mul_neg_of_alt_sign_pos hM_sign h0_sign
    · simp only [a, b, hi0, ↓reduceDIte, ↓reduceIte]
      have hs_lo := hs_sign ⟨i.val - 1, by omega⟩
      have hexp : m - (⟨i.val - 1, by omega⟩ : Fin (m + 1)).val = (m - i.val) + 1 := by
        dsimp; have := i.isLt; omega
      rw [hexp] at hs_lo; exact mul_neg_of_alt_sign_pos hs_lo (hs_sign i)
  rcases card_and_monicQLaguerreZero_mem_Ioo_of_eval_mul_neg hab hsep hsign with ⟨hcard, hIoo⟩
  have hz0_lt : monicQLaguerreZero (m + 1) δ q ⟨0, Nat.succ_pos m⟩ < 0 := by
    simpa only [b, ↓reduceIte] using (hIoo ⟨0, Nat.succ_pos m⟩).2
  refine ⟨hcard, hz0_lt, fun i ↦ ?_, fun i hi ↦ ?_⟩
  · by_cases hi0 : i.val = 0
    · rw [show i = ⟨0, Nat.succ_pos m⟩ from Fin.ext hi0]; exact hz0_lt.trans hs0
    · simpa only [b, hi0, ↓reduceIte] using (hIoo i).2
  · simpa only [a, Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel] using
      (hIoo ⟨i.val + 1, hi⟩).1

private lemma strictMono_append_last {k : ℕ} (hk : 1 ≤ k) {u : Fin k → ℝ} {M : ℝ}
    (hu : StrictMono u) (hM : u ⟨k - 1, by omega⟩ < M) :
    StrictMono (fun j : Fin (k + 1) ↦ if hj : j.val < k then u ⟨j.val, hj⟩ else M) :=
  Fin.strictMono_iff_lt_succ.mpr fun j ↦ by
    by_cases hjk : j.val + 1 < k
    · simp only [Fin.val_castSucc, j.isLt, ↓reduceDIte, Fin.val_succ, hjk]
      exact hu (Fin.lt_def.mpr (by dsimp; omega))
    · have hjeq : j.val = k - 1 := by have := j.isLt; omega
      simp only [Fin.val_castSucc, j.isLt, ↓reduceDIte, Fin.val_succ, hjk]; simpa [hjeq] using hM

end CardAPI

/-! ### Orthogonal regime (`-1 < α`, `0 < q < 1`) and parameter-shift interlacing -/

section OrthogonalRegime

private theorem ortho_card_pos_and_succ_interlace {α q : ℝ} (hα : -1 < α)
    (hq₀ : 0 < q) (hq₁ : q < 1) (n : ℕ) :
    (monicQLaguerre n α q).roots.toFinset.card = n ∧
      (∀ i : Fin n, 0 < monicQLaguerreZero n α q i) ∧
      ((monicQLaguerre (n + 1) α q).roots.toFinset.card = n + 1 ∧
        (∀ j : Fin (n + 1), 0 < monicQLaguerreZero (n + 1) α q j) ∧
        ∀ i : Fin n,
          monicQLaguerreZero (n + 1) α q i.castSucc < monicQLaguerreZero n α q i ∧
            monicQLaguerreZero n α q i < monicQLaguerreZero (n + 1) α q i.succ) := by
  induction n with
  | zero =>
    rcases exists_gt_eval_pos_of_monic (monic_monicQLaguerre 1 α q) 0 with ⟨M, hM0, hM_eval⟩
    rcases card_and_bounds_of_zero_pos_seq (m := 0) (δ := α) (q := q) (s := ![M])
      (fun i j hij ↦ by fin_cases i; fin_cases j; omega) hM0
      (eval_zero_monicQLaguerre_sign_of_gt_neg_one 1 hα hq₀ hq₁)
      (fun j ↦ by fin_cases j; simpa using hM_eval) with ⟨hcard1, hpos1, _, _⟩
    exact ⟨by simp, fun i ↦ Fin.elim0 i, hcard1, hpos1, fun i ↦ Fin.elim0 i⟩
  | succ m ih =>
    rcases ih with ⟨hcard_m, _, hcard_m1, hpos_m1, hinter_m⟩
    refine ⟨hcard_m1, hpos_m1, ?_⟩
    let u : Fin (m + 1) → ℝ := monicQLaguerreZero (m + 1) α q
    have hu_mono : StrictMono u := strictMono_monicQLaguerreZero_of_card hcard_m1
    rcases exists_gt_eval_pos_of_monic (monic_monicQLaguerre (m + 2) α q)
      (u ⟨m, Nat.lt_succ_self m⟩) with ⟨M, huM, hM_eval⟩
    let s : Fin (m + 2) → ℝ := fun j ↦ if hj : j.val < m + 1 then u ⟨j.val, hj⟩ else M
    have hs_mono : StrictMono s := strictMono_append_last (Nat.succ_pos m) hu_mono huM
    have hs_sign : ∀ j : Fin (m + 2),
        0 < (-1 : ℝ) ^ (m + 1 - j.val) * (monicQLaguerre (m + 2) α q).eval (s j) := fun j ↦ by
      by_cases hj : j.val < m + 1
      · simp only [s, hj, ↓reduceDIte]
        let j₀ : Fin (m + 1) := ⟨j.val, hj⟩
        have hrec := congrArg (eval (u j₀)) (monicQLaguerre_rec (by omega : 2 ≤ m + 2) α q)
        simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, eval_sub,
          eval_mul, eval_X, eval_C, u, eval_monicQLaguerreZero_of_card hcard_m1 j₀, mul_zero,
          zero_sub] at hrec
        have hB_pos := qLaguerreRecB_pos_of_gt_neg_one (n := m + 2) (by omega) hα hq₀ hq₁
        have hsign_m := eval_sign_of_monic_splits_nodup_of_interlaces
          (monic_monicQLaguerre m α q) (splits_monicQLaguerre_of_card hcard_m)
          (nodup_roots_monicQLaguerre_of_card hcard_m)
          (strictMono_monicQLaguerreZero_of_card hcard_m)
          (fun _ ↦ mem_roots_monicQLaguerre_iff_of_card hcard_m) hu_mono hinter_m j₀
        have hexp : m + 1 - j.val = (m - j₀.val) + 1 := by dsimp [j₀]; omega
        change 0 < (-1 : ℝ) ^ (m + 1 - j.val) * (monicQLaguerre (m + 2) α q).eval (u j₀)
        rw [hrec, hexp, pow_succ]
        have hrew : (-1 : ℝ) ^ (m - j₀.val) * -1 *
            -(qLaguerreRecB (m + 2) α q * (monicQLaguerre m α q).eval (u j₀)) =
            qLaguerreRecB (m + 2) α q *
              ((-1 : ℝ) ^ (m - j₀.val) * (monicQLaguerre m α q).eval (u j₀)) := by ring
        rw [hrew]; exact mul_pos hB_pos hsign_m
      · have hjeq : j.val = m + 1 := by have := j.isLt; omega
        have hsj : s j = M := by simp only [s, hj, ↓reduceDIte]
        rw [hsj, hjeq, Nat.sub_self, pow_zero, one_mul]; exact hM_eval
    rcases card_and_bounds_of_zero_pos_seq hs_mono (by simpa [s] using hpos_m1 ⟨0, Nat.succ_pos m⟩)
      (eval_zero_monicQLaguerre_sign_of_gt_neg_one (m + 2) hα hq₀ hq₁) hs_sign with
      ⟨hcard_m2, hpos_m2, hlt1, hlt2⟩
    refine ⟨hcard_m2, hpos_m2, fun i ↦ ⟨?_, ?_⟩⟩
    · simpa only [s, Fin.val_castSucc, i.isLt, ↓reduceDIte, Fin.eta, u] using hlt1 i.castSucc
    · have h2 := hlt2 i.castSucc (Nat.succ_lt_succ i.isLt)
      rw [show (⟨(i.castSucc).val + 1, Nat.succ_lt_succ i.isLt⟩ : Fin (m + 2)) = i.succ from
        Fin.ext (by simp)] at h2
      simpa only [s, Fin.val_castSucc, i.isLt, ↓reduceDIte, Fin.eta, u] using h2

/-- For `-1 < α` and `0 < q < 1`, `monicQLaguerre n α q` has `n` distinct real roots. -/
theorem card_roots_toFinset_monicQLaguerre_of_gt_neg_one (n : ℕ) {α q : ℝ}
    (hα : -1 < α) (hq₀ : 0 < q) (hq₁ : q < 1) : (monicQLaguerre n α q).roots.toFinset.card = n :=
  (ortho_card_pos_and_succ_interlace hα hq₀ hq₁ n).1
/-- For `-1 < α` and `0 < q < 1`, `monicQLaguerre n α q` splits over `ℝ`. -/
theorem splits_monicQLaguerre_of_gt_neg_one (n : ℕ) {α q : ℝ}
    (hα : -1 < α) (hq₀ : 0 < q) (hq₁ : q < 1) : (monicQLaguerre n α q).Splits :=
  splits_monicQLaguerre_of_card (card_roots_toFinset_monicQLaguerre_of_gt_neg_one n hα hq₀ hq₁)
/-- For `-1 < α` and `0 < q < 1`, all roots of `monicQLaguerre n α q` are simple. -/
theorem nodup_roots_monicQLaguerre_of_gt_neg_one (n : ℕ) {α q : ℝ}
    (hα : -1 < α) (hq₀ : 0 < q) (hq₁ : q < 1) : (monicQLaguerre n α q).roots.Nodup :=
  nodup_roots_monicQLaguerre_of_card (card_roots_toFinset_monicQLaguerre_of_gt_neg_one n hα hq₀ hq₁)
/-- For `-1 < α` and `0 < q < 1`, `monicQLaguerreZero n α q` is strictly monotone. -/
theorem strictMono_monicQLaguerreZero_of_gt_neg_one (n : ℕ) {α q : ℝ}
    (hα : -1 < α) (hq₀ : 0 < q) (hq₁ : q < 1) : StrictMono (monicQLaguerreZero n α q) :=
  strictMono_monicQLaguerreZero_of_card
    (card_roots_toFinset_monicQLaguerre_of_gt_neg_one n hα hq₀ hq₁)
/-- For `-1 < α` and `0 < q < 1`, every `monicQLaguerreZero n α q i` belongs to
`(monicQLaguerre n α q).roots`. -/
theorem monicQLaguerreZero_mem_roots_of_gt_neg_one {n : ℕ} {α q : ℝ}
    (hα : -1 < α) (hq₀ : 0 < q) (hq₁ : q < 1) (i : Fin n) :
    monicQLaguerreZero n α q i ∈ (monicQLaguerre n α q).roots :=
  monicQLaguerreZero_mem_roots_of_card
    (card_roots_toFinset_monicQLaguerre_of_gt_neg_one n hα hq₀ hq₁) i
/-- For `-1 < α` and `0 < q < 1`, `monicQLaguerre n α q` vanishes at every
`monicQLaguerreZero n α q i`. -/
@[simp] theorem eval_monicQLaguerreZero_of_gt_neg_one {n : ℕ} {α q : ℝ}
    (hα : -1 < α) (hq₀ : 0 < q) (hq₁ : q < 1) (i : Fin n) :
    (monicQLaguerre n α q).eval (monicQLaguerreZero n α q i) = 0 :=
  eval_monicQLaguerreZero_of_card
    (card_roots_toFinset_monicQLaguerre_of_gt_neg_one n hα hq₀ hq₁) i
/-- For `-1 < α` and `0 < q < 1`, `r` is a root of `monicQLaguerre n α q` if and only if
`r = monicQLaguerreZero n α q i` for some `i : Fin n`. -/
theorem mem_roots_monicQLaguerre_iff_of_gt_neg_one {n : ℕ} {α q : ℝ}
    (hα : -1 < α) (hq₀ : 0 < q) (hq₁ : q < 1) {r : ℝ} :
    r ∈ (monicQLaguerre n α q).roots ↔ ∃ i, monicQLaguerreZero n α q i = r :=
  mem_roots_monicQLaguerre_iff_of_card
    (card_roots_toFinset_monicQLaguerre_of_gt_neg_one n hα hq₀ hq₁)
/-- For `-1 < α` and `0 < q < 1`, every zero `monicQLaguerreZero n α q i` is strictly positive. -/
theorem monicQLaguerreZero_pos_of_gt_neg_one {n : ℕ} {α q : ℝ}
    (hα : -1 < α) (hq₀ : 0 < q) (hq₁ : q < 1) (i : Fin n) : 0 < monicQLaguerreZero n α q i :=
  (ortho_card_pos_and_succ_interlace hα hq₀ hq₁ n).2.1 i

/-- For `-1 < α` and `0 < q < 1`, every real root of `monicQLaguerre n α q` is strictly positive.
-/
theorem pos_of_mem_roots_monicQLaguerre_of_gt_neg_one {n : ℕ} {α q r : ℝ}
    (hα : -1 < α) (hq₀ : 0 < q) (hq₁ : q < 1) (hr : r ∈ (monicQLaguerre n α q).roots) :
    0 < r := by
  rcases (mem_roots_monicQLaguerre_iff_of_gt_neg_one hα hq₀ hq₁).mp hr with ⟨i, rfl⟩
  exact monicQLaguerreZero_pos_of_gt_neg_one hα hq₀ hq₁ i
/-- For `-1 < α` and `0 < q < 1`, all roots of `monicQLaguerre n α q` lie in `(0, ∞)`, so
`rootsIn (Set.Ioi 0)` equals `roots.toFinset`. -/
theorem rootsIn_Ioi_monicQLaguerre_of_gt_neg_one (n : ℕ) {α q : ℝ}
    (hα : -1 < α) (hq₀ : 0 < q) (hq₁ : q < 1) :
    rootsIn (Set.Ioi 0) (monicQLaguerre n α q) = (monicQLaguerre n α q).roots.toFinset := by
  ext r; rw [mem_rootsIn_iff, Multiset.mem_toFinset, Set.mem_Ioi, and_iff_left_iff_imp]
  exact pos_of_mem_roots_monicQLaguerre_of_gt_neg_one hα hq₀ hq₁
/-- Consecutive-degree zero inequalities in the orthogonal regime `-1 < α`, `0 < q < 1`:
`z_{i, n+1} < z_{i, n} < z_{i+1, n+1}` for every `i : Fin n`. -/
theorem monicQLaguerreZero_succ_lt_of_gt_neg_one {n : ℕ} {α q : ℝ}
    (hα : -1 < α) (hq₀ : 0 < q) (hq₁ : q < 1) (i : Fin n) :
    monicQLaguerreZero (n + 1) α q i.castSucc < monicQLaguerreZero n α q i ∧
      monicQLaguerreZero n α q i < monicQLaguerreZero (n + 1) α q i.succ :=
  (ortho_card_pos_and_succ_interlace hα hq₀ hq₁ n).2.2.2.2 i
/-- Consecutive-degree strict interlacing in the orthogonal regime `-1 < α`, `0 < q < 1`:
`monicQLaguerre n α q` and `monicQLaguerre (n + 1) α q` strictly interlace. -/
theorem monicQLaguerre_strictInterlaces_succ_of_gt_neg_one (n : ℕ) {α q : ℝ}
    (hα : -1 < α) (hq₀ : 0 < q) (hq₁ : q < 1) :
    StrictInterlaces (monicQLaguerre n α q) (monicQLaguerre (n + 1) α q) :=
  strictInterlaces_monicQLaguerre_of_card_succ
    (card_roots_toFinset_monicQLaguerre_of_gt_neg_one n hα hq₀ hq₁)
    (card_roots_toFinset_monicQLaguerre_of_gt_neg_one (n + 1) hα hq₀ hq₁)
    (monicQLaguerreZero_succ_lt_of_gt_neg_one hα hq₀ hq₁)
/-- Alternating sign of `(monicQLaguerre n α q).eval z` on `(-∞, 0)` when `-1 < α` and `0 < q < 1`:
`0 < (-1) ^ n * (monicQLaguerre n α q).eval z` for every `z < 0`. -/
theorem eval_monicQLaguerre_sign_of_gt_neg_one_of_lt_zero (n : ℕ) {α q z : ℝ}
    (hα : -1 < α) (hq₀ : 0 < q) (hq₁ : q < 1) (hz : z < 0) :
    0 < (-1 : ℝ) ^ n * (monicQLaguerre n α q).eval z :=
  eval_sign_of_monic_splits_nodup_of_forall_lt (monic_monicQLaguerre n α q)
    (splits_monicQLaguerre_of_gt_neg_one n hα hq₀ hq₁)
    (nodup_roots_monicQLaguerre_of_gt_neg_one n hα hq₀ hq₁)
    (strictMono_monicQLaguerreZero_of_gt_neg_one n hα hq₀ hq₁)
    (fun _ ↦ mem_roots_monicQLaguerre_iff_of_gt_neg_one hα hq₀ hq₁)
    (fun i ↦ hz.trans (monicQLaguerreZero_pos_of_gt_neg_one hα hq₀ hq₁ i))

private lemma eval_sign_at_shift_one_zero {m : ℕ} {δ q : ℝ}
    (hδ : -2 < δ) (hq₀ : 0 < q) (hq₁ : q < 1) (j : Fin (m + 1)) :
    0 < (-1 : ℝ) ^ (m - j.val) *
      (monicQLaguerre (m + 1) δ q).eval (monicQLaguerreZero (m + 1) (δ + 1) q j) := by
  have hα1 : -1 < δ + 1 := by linarith
  have hK_pos : 0 < (1 - q ^ (m + 1)) / q ^ (δ + 2 * ((m + 1 : ℕ) : ℝ)) :=
    div_pos (sub_pos.mpr (pow_lt_one₀ hq₀.le hq₁ (Nat.succ_ne_zero m)))
      (Real.rpow_pos_of_pos hq₀ _)
  have hsh := congrArg (eval (monicQLaguerreZero (m + 1) (δ + 1) q j))
    (monicQLaguerre_param_shift m δ hq₀)
  simp only [eval_add, eval_mul, eval_C,
    eval_monicQLaguerreZero_of_gt_neg_one hα1 hq₀ hq₁ j, zero_add] at hsh
  have hsign_m := eval_sign_of_monic_splits_nodup_of_interlaces
    (monic_monicQLaguerre m (δ + 1) q) (splits_monicQLaguerre_of_gt_neg_one m hα1 hq₀ hq₁)
    (nodup_roots_monicQLaguerre_of_gt_neg_one m hα1 hq₀ hq₁)
    (strictMono_monicQLaguerreZero_of_gt_neg_one m hα1 hq₀ hq₁)
    (fun _ ↦ mem_roots_monicQLaguerre_iff_of_gt_neg_one hα1 hq₀ hq₁)
    (strictMono_monicQLaguerreZero_of_gt_neg_one (m + 1) hα1 hq₀ hq₁)
    (monicQLaguerreZero_succ_lt_of_gt_neg_one hα1 hq₀ hq₁) j
  rw [hsh]
  have hrew : (-1 : ℝ) ^ (m - j.val) *
      ((1 - q ^ (m + 1)) / q ^ (δ + 2 * ((m + 1 : ℕ) : ℝ)) *
        (monicQLaguerre m (δ + 1) q).eval (monicQLaguerreZero (m + 1) (δ + 1) q j)) =
      (1 - q ^ (m + 1)) / q ^ (δ + 2 * ((m + 1 : ℕ) : ℝ)) *
        ((-1 : ℝ) ^ (m - j.val) *
          (monicQLaguerre m (δ + 1) q).eval (monicQLaguerreZero (m + 1) (δ + 1) q j)) := by ring
  rw [hrew]; exact mul_pos hK_pos hsign_m

/-- Parameter-shift root inequalities for `-1 < α` and `0 < q < 1`: the zeros of
`monicQLaguerre n α q` and `monicQLaguerre n (α + 1) q` alternate as
`z_{i, n}(α) < z_{i, n}(α + 1) < z_{i + 1, n}(α)`. -/
theorem monicQLaguerreZero_lt_param_shift_of_gt_neg_one (n : ℕ) {α q : ℝ}
    (hα : -1 < α) (hq₀ : 0 < q) (hq₁ : q < 1) :
    (∀ i : Fin n, monicQLaguerreZero n α q i < monicQLaguerreZero n (α + 1) q i) ∧
      ∀ (i : Fin n) (hi : i.val + 1 < n),
        monicQLaguerreZero n (α + 1) q i < monicQLaguerreZero n α q ⟨i.val + 1, hi⟩ := by
  cases n with
  | zero => exact ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  | succ m =>
    have hα1 : -1 < α + 1 := by linarith
    rcases card_and_bounds_of_zero_pos_seq
      (strictMono_monicQLaguerreZero_of_gt_neg_one (m + 1) hα1 hq₀ hq₁)
      (monicQLaguerreZero_pos_of_gt_neg_one hα1 hq₀ hq₁ ⟨0, Nat.succ_pos m⟩)
      (eval_zero_monicQLaguerre_sign_of_gt_neg_one (m + 1) hα hq₀ hq₁)
      (eval_sign_at_shift_one_zero (by linarith) hq₀ hq₁) with ⟨_, _, hlt1, hlt2⟩
    exact ⟨hlt1, hlt2⟩

/-- Equal-degree parameter-shift strict interlacing for `-1 < α` and `0 < q < 1`:
`monicQLaguerre n α q` and `monicQLaguerre n (α + 1) q` strictly interlace. -/
theorem monicQLaguerre_strictInterlaces_param_shift_of_gt_neg_one (n : ℕ) {α q : ℝ}
    (hα : -1 < α) (hq₀ : 0 < q) (hq₁ : q < 1) :
    StrictInterlaces (monicQLaguerre n α q) (monicQLaguerre n (α + 1) q) :=
  strictInterlaces_monicQLaguerre_of_card_eq
    (card_roots_toFinset_monicQLaguerre_of_gt_neg_one n hα hq₀ hq₁)
    (card_roots_toFinset_monicQLaguerre_of_gt_neg_one n (by linarith) hq₀ hq₁)
    (monicQLaguerreZero_lt_param_shift_of_gt_neg_one n hα hq₀ hq₁)

/-- Equal-degree strict interlacing between `monicQLaguerre n (δ + 1) q` and
`monicQLaguerre n (δ + 2) q` for `-2 < δ` and `0 < q < 1`. -/
theorem monicQLaguerre_strictInterlaces_shift_one_two (n : ℕ) {δ q : ℝ}
    (hδ : -2 < δ) (hq₀ : 0 < q) (hq₁ : q < 1) :
    StrictInterlaces (monicQLaguerre n (δ + 1) q) (monicQLaguerre n (δ + 2) q) := by
  simpa only [show δ + 1 + 1 = δ + 2 by ring] using
    monicQLaguerre_strictInterlaces_param_shift_of_gt_neg_one n (by linarith : -1 < δ + 1) hq₀ hq₁

/-- Explicit zero-ordering specialization for `monicQLaguerre n (δ + 1) q` (`y_{i, n}`) and
`monicQLaguerre n (δ + 2) q` (`x_{i, n}`) when `1 ≤ n`, `-2 < δ`, and `0 < q < 1`:
`0 < y_{1, n} < x_{1, n} < y_{2, n} < ⋯ < y_{n, n} < x_{n, n}`. -/
theorem monicQLaguerreZero_s3t1e3 {n : ℕ} {δ q : ℝ} (hn : 1 ≤ n)
    (hδ : -2 < δ) (hq₀ : 0 < q) (hq₁ : q < 1) :
    0 < monicQLaguerreZero n (δ + 1) q ⟨0, hn⟩ ∧
      (∀ i : Fin n, monicQLaguerreZero n (δ + 1) q i < monicQLaguerreZero n (δ + 2) q i) ∧
      ∀ (i : Fin n) (hi : i.val + 1 < n),
        monicQLaguerreZero n (δ + 2) q i < monicQLaguerreZero n (δ + 1) q ⟨i.val + 1, hi⟩ := by
  have hα : -1 < δ + 1 := by linarith
  have hlt := monicQLaguerreZero_lt_param_shift_of_gt_neg_one n hα hq₀ hq₁
  rw [show δ + 1 + 1 = δ + 2 by ring] at hlt
  exact ⟨monicQLaguerreZero_pos_of_gt_neg_one hα hq₀ hq₁ ⟨0, hn⟩, hlt.1, hlt.2⟩

end OrthogonalRegime

/-! ### Quasi-orthogonal order-`1` regime (`-2 < δ < -1`, `0 < q < 1`) -/

section QuasiOrthogonalRegime

private theorem quasi_card_and_shift_one_bounds (n : ℕ) {δ q : ℝ}
    (hδ₀ : -2 < δ) (hδ₁ : δ < -1) (hq₀ : 0 < q) (hq₁ : q < 1) :
    (monicQLaguerre n δ q).roots.toFinset.card = n ∧
      (∀ hn : 1 ≤ n, monicQLaguerreZero n δ q ⟨0, hn⟩ < 0) ∧
      (∀ i : Fin n, monicQLaguerreZero n δ q i < monicQLaguerreZero n (δ + 1) q i) ∧
      ∀ (i : Fin n) (hi : i.val + 1 < n),
        monicQLaguerreZero n (δ + 1) q i < monicQLaguerreZero n δ q ⟨i.val + 1, hi⟩ := by
  cases n with
  | zero => exact ⟨by simp, fun hn ↦ by omega, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  | succ m =>
    have hα : -1 < δ + 1 := by linarith
    have h0_sign := eval_zero_monicQLaguerre_sign_of_mem_Ioo (n := m + 1)
      (by omega) hδ₀ hδ₁ hq₀ hq₁
    rw [Nat.add_sub_cancel] at h0_sign
    rcases card_and_bounds_of_neg_zero_pos_seq
      (strictMono_monicQLaguerreZero_of_gt_neg_one (m + 1) hα hq₀ hq₁)
      (monicQLaguerreZero_pos_of_gt_neg_one hα hq₀ hq₁ ⟨0, Nat.succ_pos m⟩)
      h0_sign (eval_sign_at_shift_one_zero hδ₀ hq₀ hq₁) with ⟨hcard, hz0, hlt1, hlt2⟩
    exact ⟨hcard, fun _ ↦ hz0, hlt1, hlt2⟩

/-- For `-2 < δ < -1` and `0 < q < 1`, `monicQLaguerre n δ q` has `n` distinct real roots. -/
theorem card_roots_toFinset_monicQLaguerre_of_mem_Ioo (n : ℕ) {δ q : ℝ}
    (hδ₀ : -2 < δ) (hδ₁ : δ < -1) (hq₀ : 0 < q) (hq₁ : q < 1) :
    (monicQLaguerre n δ q).roots.toFinset.card = n :=
  (quasi_card_and_shift_one_bounds n hδ₀ hδ₁ hq₀ hq₁).1
/-- For `-2 < δ < -1` and `0 < q < 1`, `monicQLaguerre n δ q` splits over `ℝ`. -/
theorem splits_monicQLaguerre_of_mem_Ioo (n : ℕ) {δ q : ℝ}
    (hδ₀ : -2 < δ) (hδ₁ : δ < -1) (hq₀ : 0 < q) (hq₁ : q < 1) : (monicQLaguerre n δ q).Splits :=
  splits_monicQLaguerre_of_card (card_roots_toFinset_monicQLaguerre_of_mem_Ioo n hδ₀ hδ₁ hq₀ hq₁)
/-- For `-2 < δ < -1` and `0 < q < 1`, all roots of `monicQLaguerre n δ q` are simple. -/
theorem nodup_roots_monicQLaguerre_of_mem_Ioo (n : ℕ) {δ q : ℝ}
    (hδ₀ : -2 < δ) (hδ₁ : δ < -1) (hq₀ : 0 < q) (hq₁ : q < 1) :
    (monicQLaguerre n δ q).roots.Nodup :=
  nodup_roots_monicQLaguerre_of_card
    (card_roots_toFinset_monicQLaguerre_of_mem_Ioo n hδ₀ hδ₁ hq₀ hq₁)
/-- For `-2 < δ < -1` and `0 < q < 1`, `monicQLaguerreZero n δ q` is strictly monotone. -/
theorem strictMono_monicQLaguerreZero_of_mem_Ioo (n : ℕ) {δ q : ℝ}
    (hδ₀ : -2 < δ) (hδ₁ : δ < -1) (hq₀ : 0 < q) (hq₁ : q < 1) :
    StrictMono (monicQLaguerreZero n δ q) :=
  strictMono_monicQLaguerreZero_of_card
    (card_roots_toFinset_monicQLaguerre_of_mem_Ioo n hδ₀ hδ₁ hq₀ hq₁)
/-- For `-2 < δ < -1` and `0 < q < 1`, every `monicQLaguerreZero n δ q i` belongs to
`(monicQLaguerre n δ q).roots`. -/
theorem monicQLaguerreZero_mem_roots_of_mem_Ioo {n : ℕ} {δ q : ℝ}
    (hδ₀ : -2 < δ) (hδ₁ : δ < -1) (hq₀ : 0 < q) (hq₁ : q < 1) (i : Fin n) :
    monicQLaguerreZero n δ q i ∈ (monicQLaguerre n δ q).roots :=
  monicQLaguerreZero_mem_roots_of_card
    (card_roots_toFinset_monicQLaguerre_of_mem_Ioo n hδ₀ hδ₁ hq₀ hq₁) i
/-- For `-2 < δ < -1` and `0 < q < 1`, `monicQLaguerre n δ q` vanishes at every
`monicQLaguerreZero n δ q i`. -/
@[simp] theorem eval_monicQLaguerreZero_of_mem_Ioo {n : ℕ} {δ q : ℝ}
    (hδ₀ : -2 < δ) (hδ₁ : δ < -1) (hq₀ : 0 < q) (hq₁ : q < 1) (i : Fin n) :
    (monicQLaguerre n δ q).eval (monicQLaguerreZero n δ q i) = 0 :=
  eval_monicQLaguerreZero_of_card
    (card_roots_toFinset_monicQLaguerre_of_mem_Ioo n hδ₀ hδ₁ hq₀ hq₁) i
/-- For `-2 < δ < -1` and `0 < q < 1`, `r` is a root of `monicQLaguerre n δ q` if and only if
`r = monicQLaguerreZero n δ q i` for some `i : Fin n`. -/
theorem mem_roots_monicQLaguerre_iff_of_mem_Ioo {n : ℕ} {δ q : ℝ}
    (hδ₀ : -2 < δ) (hδ₁ : δ < -1) (hq₀ : 0 < q) (hq₁ : q < 1) {r : ℝ} :
    r ∈ (monicQLaguerre n δ q).roots ↔ ∃ i, monicQLaguerreZero n δ q i = r :=
  mem_roots_monicQLaguerre_iff_of_card
    (card_roots_toFinset_monicQLaguerre_of_mem_Ioo n hδ₀ hδ₁ hq₀ hq₁)
/-- For `1 ≤ n`, `-2 < δ < -1`, and `0 < q < 1`, the least zero `z_{1, n}` of
`monicQLaguerre n δ q` is strictly negative. -/
theorem monicQLaguerreZero_zero_lt_zero {n : ℕ} {δ q : ℝ} (hn : 1 ≤ n)
    (hδ₀ : -2 < δ) (hδ₁ : δ < -1) (hq₀ : 0 < q) (hq₁ : q < 1) :
    monicQLaguerreZero n δ q ⟨0, hn⟩ < 0 :=
  (quasi_card_and_shift_one_bounds n hδ₀ hδ₁ hq₀ hq₁).2.1 hn

/-- For `-2 < δ < -1` and `0 < q < 1`, every zero `monicQLaguerreZero n δ q i` with `0 < i.val`
(`z_{2, n}, …, z_{n, n}`) is strictly positive. -/
theorem monicQLaguerreZero_pos_of_pos_idx {n : ℕ} {δ q : ℝ}
    (hδ₀ : -2 < δ) (hδ₁ : δ < -1) (hq₀ : 0 < q) (hq₁ : q < 1) {i : Fin n} (hi : 0 < i.val) :
    0 < monicQLaguerreZero n δ q i := by
  have hk : (i.val - 1) + 1 < n := by omega
  have hlt := (quasi_card_and_shift_one_bounds n hδ₀ hδ₁ hq₀ hq₁).2.2.2 ⟨i.val - 1, by omega⟩ hk
  rw [show (⟨(i.val - 1) + 1, hk⟩ : Fin n) = i from Fin.ext (by dsimp; omega)] at hlt
  exact (monicQLaguerreZero_pos_of_gt_neg_one (by linarith) hq₀ hq₁ ⟨i.val - 1, by omega⟩).trans hlt

private lemma monicQLaguerreZero_lt_zero_iff_of_mem_Ioo {n : ℕ} {δ q : ℝ}
    (hδ₀ : -2 < δ) (hδ₁ : δ < -1) (hq₀ : 0 < q) (hq₁ : q < 1) (i : Fin n) :
    monicQLaguerreZero n δ q i < 0 ↔ i.val = 0 := by
  refine ⟨fun hlt ↦ by_contra fun hne ↦ ?_, fun hi0 ↦ ?_⟩
  · linarith [monicQLaguerreZero_pos_of_pos_idx hδ₀ hδ₁ hq₀ hq₁ (Nat.pos_of_ne_zero hne)]
  · have hn : 1 ≤ n := by have := i.isLt; omega
    rw [show i = ⟨0, hn⟩ from Fin.ext hi0]
    exact monicQLaguerreZero_zero_lt_zero hn hδ₀ hδ₁ hq₀ hq₁

private lemma monicQLaguerreZero_pos_iff_of_mem_Ioo {n : ℕ} {δ q : ℝ}
    (hδ₀ : -2 < δ) (hδ₁ : δ < -1) (hq₀ : 0 < q) (hq₁ : q < 1) (i : Fin n) :
    0 < monicQLaguerreZero n δ q i ↔ 0 < i.val := by
  refine ⟨fun hpos ↦ by_contra fun hle ↦ ?_, monicQLaguerreZero_pos_of_pos_idx hδ₀ hδ₁ hq₀ hq₁⟩
  linarith [(monicQLaguerreZero_lt_zero_iff_of_mem_Ioo hδ₀ hδ₁ hq₀ hq₁ i).mpr (by omega)]

/-- For `-2 < δ < -1` and `0 < q < 1`, `0` is never a root of `monicQLaguerre n δ q`. -/
theorem zero_notMem_roots_monicQLaguerre_of_mem_Ioo (n : ℕ) {δ q : ℝ}
    (hδ₀ : -2 < δ) (hδ₁ : δ < -1) (hq₀ : 0 < q) (hq₁ : q < 1) :
    (0 : ℝ) ∉ (monicQLaguerre n δ q).roots := fun h0 ↦ by
  rcases (mem_roots_monicQLaguerre_iff_of_mem_Ioo hδ₀ hδ₁ hq₀ hq₁).mp h0 with ⟨i, hi⟩
  by_cases hi0 : i.val = 0
  · linarith [(monicQLaguerreZero_lt_zero_iff_of_mem_Ioo hδ₀ hδ₁ hq₀ hq₁ i).mpr hi0]
  · linarith [monicQLaguerreZero_pos_of_pos_idx hδ₀ hδ₁ hq₀ hq₁ (Nat.pos_of_ne_zero hi0)]

/-- For `1 ≤ n`, `-2 < δ < -1`, and `0 < q < 1`, the positive roots of `monicQLaguerre n δ q`
are precisely `z_{2, n}, …, z_{n, n}` (`monicQLaguerreZero n δ q ⟨j.val + 1, _⟩` for
`j : Fin (n - 1)`). -/
theorem mem_rootsIn_Ioi_monicQLaguerre_iff {n : ℕ} {δ q : ℝ} (hn : 1 ≤ n)
    (hδ₀ : -2 < δ) (hδ₁ : δ < -1) (hq₀ : 0 < q) (hq₁ : q < 1) {x : ℝ} :
    x ∈ rootsIn (Set.Ioi 0) (monicQLaguerre n δ q) ↔
      ∃ j : Fin (n - 1), monicQLaguerreZero n δ q ⟨j.val + 1, by omega⟩ = x := by
  rw [mem_rootsIn_iff, Set.mem_Ioi, mem_roots_monicQLaguerre_iff_of_mem_Ioo hδ₀ hδ₁ hq₀ hq₁]
  refine ⟨fun ⟨⟨i, hix⟩, hpos⟩ ↦ ?_, fun ⟨j, hj⟩ ↦ ⟨⟨⟨j.val + 1, by omega⟩, hj⟩,
    hj ▸ monicQLaguerreZero_pos_of_pos_idx hδ₀ hδ₁ hq₀ hq₁ (Nat.succ_pos j.val)⟩⟩
  have hi_pos := (monicQLaguerreZero_pos_iff_of_mem_Ioo hδ₀ hδ₁ hq₀ hq₁ i).mp (hix ▸ hpos)
  exact ⟨⟨i.val - 1, by omega⟩, (congrArg _ (Fin.ext (by dsimp; omega))).trans hix⟩

/-- For `1 ≤ n`, `-2 < δ < -1`, and `0 < q < 1`, `monicQLaguerre n δ q` has exactly `n - 1`
positive real roots. -/
theorem card_rootsIn_Ioi_monicQLaguerre_of_mem_Ioo {n : ℕ} {δ q : ℝ} (hn : 1 ≤ n)
    (hδ₀ : -2 < δ) (hδ₁ : δ < -1) (hq₀ : 0 < q) (hq₁ : q < 1) :
    (rootsIn (Set.Ioi 0) (monicQLaguerre n δ q)).card = n - 1 := by
  let f : Fin (n - 1) → ℝ := fun j ↦ monicQLaguerreZero n δ q ⟨j.val + 1, by omega⟩
  have hf_inj : Function.Injective f := fun j₁ j₂ heq ↦ by
    have hinj := (strictMono_monicQLaguerreZero_of_mem_Ioo n hδ₀ hδ₁ hq₀ hq₁).injective heq
    exact Fin.ext (by have hval := congrArg Fin.val hinj; dsimp at hval; omega)
  have heq : rootsIn (Set.Ioi 0) (monicQLaguerre n δ q) = Finset.univ.image f := by
    ext x; rw [mem_rootsIn_Ioi_monicQLaguerre_iff hn hδ₀ hδ₁ hq₀ hq₁]; simp [f]
  rw [heq, Finset.card_image_of_injective _ hf_inj, Finset.card_fin]

/-! ### Same-degree and adjacent-degree parameter-shift interlacing for `-2 < δ < -1` -/

/-- Equal-degree strict interlacing between the order-`1` quasi-orthogonal polynomial
`monicQLaguerre n δ q` and the orthogonal polynomial `monicQLaguerre n (δ + 1) q` for
`-2 < δ < -1` and `0 < q < 1`. -/
theorem monicQLaguerre_strictInterlaces_shift_one (n : ℕ) {δ q : ℝ}
    (hδ₀ : -2 < δ) (hδ₁ : δ < -1) (hq₀ : 0 < q) (hq₁ : q < 1) :
    StrictInterlaces (monicQLaguerre n δ q) (monicQLaguerre n (δ + 1) q) := by
  rcases quasi_card_and_shift_one_bounds n hδ₀ hδ₁ hq₀ hq₁ with ⟨hc1, _, hlt1, hlt2⟩
  exact strictInterlaces_monicQLaguerre_of_card_eq hc1
    (card_roots_toFinset_monicQLaguerre_of_gt_neg_one n (by linarith) hq₀ hq₁) ⟨hlt1, hlt2⟩

/-- Full ordered zero chain for `monicQLaguerre n δ q` (`z_{i, n}`) and
`monicQLaguerre n (δ + 1) q` (`y_{i, n}`) when `1 ≤ n`, `-2 < δ < -1`, and `0 < q < 1`:
`z_{1, n} < 0 < y_{1, n} < z_{2, n} < y_{2, n} < ⋯ < z_{n, n} < y_{n, n}`. -/
theorem monicQLaguerreZero_s1e5 {n : ℕ} {δ q : ℝ} (hn : 1 ≤ n)
    (hδ₀ : -2 < δ) (hδ₁ : δ < -1) (hq₀ : 0 < q) (hq₁ : q < 1) :
    monicQLaguerreZero n δ q ⟨0, hn⟩ < 0 ∧
      0 < monicQLaguerreZero n (δ + 1) q ⟨0, hn⟩ ∧
      (∀ i : Fin n, monicQLaguerreZero n δ q i < monicQLaguerreZero n (δ + 1) q i) ∧
      ∀ (i : Fin n) (hi : i.val + 1 < n),
        monicQLaguerreZero n (δ + 1) q i < monicQLaguerreZero n δ q ⟨i.val + 1, hi⟩ := by
  rcases quasi_card_and_shift_one_bounds n hδ₀ hδ₁ hq₀ hq₁ with ⟨_, hz0, hlt1, hlt2⟩
  exact ⟨hz0 hn, monicQLaguerreZero_pos_of_gt_neg_one (by linarith) hq₀ hq₁ ⟨0, hn⟩, hlt1, hlt2⟩

private lemma eval_sign_of_interlaces_eq {n : ℕ} {f : ℝ[X]} {r s : Fin n → ℝ}
    (hf_monic : f.Monic) (hf_splits : f.Splits) (hf_nd : f.roots.Nodup)
    (hr_mono : StrictMono r) (hr_roots : ∀ x, x ∈ f.roots ↔ ∃ i, r i = x)
    (hs_mono : StrictMono s) (hrs : ∀ i, r i < s i)
    (hsr : ∀ (i : Fin n) (hi : i.val + 1 < n), s i < r ⟨i.val + 1, hi⟩) (j : Fin n) :
    0 < (-1 : ℝ) ^ (n - 1 - j.val) * f.eval (s j) := by
  have hlt_iff : ∀ k : Fin n, (s j < r k ↔ j.val < k.val) ∧ s j ≠ r k := fun k ↦ by
    by_cases hjk : j.val < k.val
    · have hlt : s j < r k := (hsr j (lt_of_le_of_lt (Nat.succ_le_of_lt hjk) k.isLt)).trans_le
        (hr_mono.monotone (Fin.le_def.mpr (Nat.succ_le_of_lt hjk)))
      exact ⟨⟨fun _ ↦ hjk, fun _ ↦ hlt⟩, hlt.ne⟩
    · have hgt : r k < s j := (hrs k).trans_le (hs_mono.monotone (Fin.le_def.mpr (not_lt.mp hjk)))
      exact ⟨⟨fun h ↦ by linarith, fun h ↦ absurd h hjk⟩, hgt.ne'⟩
  have hsign := eval_sign_of_monic_splits_nodup hf_monic hf_splits hf_nd hr_mono hr_roots
    (fun k ↦ (hlt_iff k).2)
  have hfilt : (Finset.univ.filter fun k : Fin n ↦ s j < r k) =
      Finset.univ.filter fun k : Fin n ↦ j.val < k.val := by ext k; simp [(hlt_iff k).1]
  have hcomp : (Finset.univ.filter fun k : Fin n ↦ ¬ j.val < k.val).card = j.val + 1 := by
    rw [← Finset.card_image_of_injective _ Fin.val_injective,
      show (Finset.univ.filter fun k : Fin n ↦ ¬ j.val < k.val).image Fin.val =
          Finset.range (j.val + 1) by
        ext m; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_range, not_lt, Nat.lt_succ_iff]
        exact ⟨fun ⟨_, hk, hm⟩ ↦ hm ▸ hk, fun hm ↦ ⟨⟨m, lt_of_le_of_lt hm j.isLt⟩, hm, rfl⟩⟩,
      Finset.card_range]
  have hsum := (Finset.card_filter_add_card_filter_not fun k : Fin n ↦ j.val < k.val).trans
    (Finset.card_fin n)
  have hcard : (Finset.univ.filter fun k : Fin n ↦ s j < r k).card = n - 1 - j.val := by
    rw [hfilt]; omega
  exact hcard ▸ hsign

/-- Adjacent-degree zero inequalities between `monicQLaguerre (n + 1) δ q` (`z_{j, n+1}`) and
`monicQLaguerre n (δ + 1) q` (`y_{i, n}`) for `-2 < δ < -1` and `0 < q < 1`:
`z_{i, n+1} < y_{i, n} < z_{i+1, n+1}` for every `i : Fin n`. -/
theorem monicQLaguerreZero_succ_lt_shift_one {n : ℕ} {δ q : ℝ}
    (hδ₀ : -2 < δ) (hδ₁ : δ < -1) (hq₀ : 0 < q) (hq₁ : q < 1) (i : Fin n) :
    monicQLaguerreZero (n + 1) δ q i.castSucc < monicQLaguerreZero n (δ + 1) q i ∧
      monicQLaguerreZero n (δ + 1) q i < monicQLaguerreZero (n + 1) δ q i.succ := by
  have hn : 1 ≤ n := by have := i.isLt; omega
  have hα : -1 < δ + 1 := by linarith
  let y : Fin n → ℝ := monicQLaguerreZero n (δ + 1) q
  have hy_mono : StrictMono y := strictMono_monicQLaguerreZero_of_gt_neg_one n hα hq₀ hq₁
  rcases monicQLaguerreZero_s1e5 hn hδ₀ hδ₁ hq₀ hq₁ with ⟨_, hy0_pos, hzy, hyz⟩
  rcases exists_gt_eval_pos_of_monic (monic_monicQLaguerre (n + 1) δ q)
    (y ⟨n - 1, by omega⟩) with ⟨M_hi, hM_hi, hM_hi_pos⟩
  have hC_pos : 0 < (1 - q ^ (δ + (n : ℝ) + 1)) / q ^ (δ + 2 * (n : ℝ) + 1) := by
    have hn_real : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    exact div_pos (sub_pos.mpr (Real.rpow_lt_one hq₀.le hq₁ (by linarith)))
      (Real.rpow_pos_of_pos hq₀ _)
  let s : Fin (n + 1) → ℝ := fun j ↦ if hj : j.val < n then y ⟨j.val, hj⟩ else M_hi
  have hs_mono : StrictMono s := strictMono_append_last hn hy_mono hM_hi
  have hs_sign : ∀ j : Fin (n + 1),
      0 < (-1 : ℝ) ^ (n - j.val) * (monicQLaguerre (n + 1) δ q).eval (s j) := fun j ↦ by
    by_cases hj : j.val < n
    · simp only [s, hj, ↓reduceDIte]
      let j₀ : Fin n := ⟨j.val, hj⟩
      have hsu := congrArg (eval (y j₀)) (monicQLaguerre_succ_eq n δ hq₀)
      simp only [eval_add, eval_mul, eval_neg, eval_C, eval_X, y,
        eval_monicQLaguerreZero_of_gt_neg_one hα hq₀ hq₁ j₀, mul_zero, add_zero] at hsu
      have hsign_z := eval_sign_of_interlaces_eq (monic_monicQLaguerre n δ q)
        (splits_monicQLaguerre_of_mem_Ioo n hδ₀ hδ₁ hq₀ hq₁)
        (nodup_roots_monicQLaguerre_of_mem_Ioo n hδ₀ hδ₁ hq₀ hq₁)
        (strictMono_monicQLaguerreZero_of_mem_Ioo n hδ₀ hδ₁ hq₀ hq₁)
        (fun _ ↦ mem_roots_monicQLaguerre_iff_of_mem_Ioo hδ₀ hδ₁ hq₀ hq₁) hy_mono hzy hyz j₀
      have hexp : n - j.val = (n - 1 - j₀.val) + 1 := by dsimp [j₀]; omega
      simp only [y] at hsign_z ⊢; rw [hsu, hexp, pow_succ]
      have hrew : (-1 : ℝ) ^ (n - 1 - j₀.val) * -1 *
          (-((1 - q ^ (δ + (n : ℝ) + 1)) / q ^ (δ + 2 * (n : ℝ) + 1)) *
            (monicQLaguerre n δ q).eval (monicQLaguerreZero n (δ + 1) q j₀)) =
          (1 - q ^ (δ + (n : ℝ) + 1)) / q ^ (δ + 2 * (n : ℝ) + 1) *
            ((-1 : ℝ) ^ (n - 1 - j₀.val) *
              (monicQLaguerre n δ q).eval (monicQLaguerreZero n (δ + 1) q j₀)) := by ring
      rw [hrew]; exact mul_pos hC_pos hsign_z
    · have hjeq : j.val = n := by have := j.isLt; omega
      have hsj : s j = M_hi := by simp only [s, hj, ↓reduceDIte]
      rw [hsj, hjeq, Nat.sub_self, pow_zero, one_mul]; exact hM_hi_pos
  have h0_sign := eval_zero_monicQLaguerre_sign_of_mem_Ioo (n := n + 1)
    (by omega) hδ₀ hδ₁ hq₀ hq₁
  rw [Nat.add_sub_cancel] at h0_sign
  have hs0 : 0 < s ⟨0, Nat.succ_pos n⟩ := by
    simpa only [s, show 0 < n by omega, ↓reduceDIte, y] using hy0_pos
  rcases card_and_bounds_of_neg_zero_pos_seq hs_mono hs0 h0_sign hs_sign with ⟨_, _, hlt1, hlt2⟩
  refine ⟨?_, ?_⟩
  · simpa only [s, Fin.val_castSucc, i.isLt, ↓reduceDIte, Fin.eta, y] using hlt1 i.castSucc
  · have h2 := hlt2 i.castSucc (Nat.succ_lt_succ i.isLt)
    rw [show (⟨(i.castSucc).val + 1, Nat.succ_lt_succ i.isLt⟩ : Fin (n + 1)) = i.succ from
      Fin.ext (by simp)] at h2
    simpa only [s, Fin.val_castSucc, i.isLt, ↓reduceDIte, Fin.eta, y] using h2

/-- Adjacent-degree strict interlacing between `monicQLaguerre (n + 1) δ q` and
`monicQLaguerre n (δ + 1) q` for `-2 < δ < -1` and `0 < q < 1`. -/
theorem monicQLaguerre_succ_strictInterlaces_shift_one (n : ℕ) {δ q : ℝ}
    (hδ₀ : -2 < δ) (hδ₁ : δ < -1) (hq₀ : 0 < q) (hq₁ : q < 1) :
    StrictInterlaces (monicQLaguerre (n + 1) δ q) (monicQLaguerre n (δ + 1) q) :=
  (strictInterlaces_monicQLaguerre_of_card_succ
    (card_roots_toFinset_monicQLaguerre_of_gt_neg_one n (by linarith) hq₀ hq₁)
    (card_roots_toFinset_monicQLaguerre_of_mem_Ioo (n + 1) hδ₀ hδ₁ hq₀ hq₁)
    (monicQLaguerreZero_succ_lt_shift_one hδ₀ hδ₁ hq₀ hq₁)).symm

/-- Full ordered zero chain for `monicQLaguerre (n + 1) δ q` (`z_{j, n+1}`) and
`monicQLaguerre n (δ + 1) q` (`y_{i, n}`) when `1 ≤ n`, `-2 < δ < -1`, and `0 < q < 1`:
`z_{1, n+1} < 0 < y_{1, n} < z_{2, n+1} < y_{2, n} < ⋯ < z_{n, n+1} < y_{n, n} < z_{n+1, n+1}`. -/
theorem monicQLaguerreZero_s1e6 {n : ℕ} {δ q : ℝ} (hn : 1 ≤ n)
    (hδ₀ : -2 < δ) (hδ₁ : δ < -1) (hq₀ : 0 < q) (hq₁ : q < 1) :
    monicQLaguerreZero (n + 1) δ q ⟨0, by omega⟩ < 0 ∧
      0 < monicQLaguerreZero n (δ + 1) q ⟨0, hn⟩ ∧
      ∀ i : Fin n,
        monicQLaguerreZero (n + 1) δ q i.castSucc < monicQLaguerreZero n (δ + 1) q i ∧
          monicQLaguerreZero n (δ + 1) q i < monicQLaguerreZero (n + 1) δ q i.succ :=
  ⟨monicQLaguerreZero_zero_lt_zero (by omega) hδ₀ hδ₁ hq₀ hq₁,
    monicQLaguerreZero_pos_of_gt_neg_one (by linarith) hq₀ hq₁ ⟨0, hn⟩,
    monicQLaguerreZero_succ_lt_shift_one hδ₀ hδ₁ hq₀ hq₁⟩

end QuasiOrthogonalRegime

end Papers.arxiv_2108_07517
