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

/-!
# Equal-Degree Shift-2 Interlacing for Quasi-Orthogonal $q$-Laguerre Polynomials

Formalization of Theorems 4 and 5 (``, ``) of Kar and Gochhayat,
"Zeros of quasi-orthogonal $q$-Laguerre polynomials" (`arXiv:2108.07517v1`), establishing the
necessary and sufficient condition `qLaguerreParamC n δ q < z_{2, n}` for interlacing between
`monicQLaguerre n δ q` and `monicQLaguerre n (δ + 2) q`, together with the complementary
interlacing result when `z_{2, n} < qLaguerreParamC n δ q`. All proofs are under standard Lean
axioms.

## Main declarations

- `eval_mul_neg_shift_one_at_consec_zeros`, `eval_mul_neg_shift_one_at_shift_two_zeros`,
  `paramC_mem_roots_iff`: sign-change and common-zero characterizations along `\eqref{s3t1e1}`.
- Theorem 4 (``): `existsUnique_common_zero_candidate`,
  `eval_monicQLaguerre_shift_two_mul_sign`, `monicQLaguerre_s3t1`.
- Theorem 5 (``): `exists_mem_Ioo_paramC_of_lt`,
  `monicQLaguerre_s3t2_interlace`, `monicQLaguerre_s3t2`.

## Source correspondence

- `main.tex` (`arXiv:2108.07517v1`, ``):
  - `main.tex:304-353` (``): `existsUnique_common_zero_candidate`,
    `eval_monicQLaguerre_shift_two_mul_sign`, `monicQLaguerre_s3t1`.
  - `main.tex:356-402` (``): `exists_mem_Ioo_paramC_of_lt`,
    `monicQLaguerre_s3t2_interlace`, `monicQLaguerre_s3t2`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2108_07517

open Polynomial

/-! ### Private combinatorial and polynomial helpers -/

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

private lemma sub_mul_sub_pos_of_notMem_Ioo {u v : ℝ} (c : ℝ) (huv : u < v) (hcu : c ≠ u)
    (hcv : c ≠ v) (hnot : c ∉ Set.Ioo u v) : 0 < (u - c) * (v - c) := by
  by_cases h : c < u
  · exact mul_pos (by linarith) (by linarith)
  · have hvc : v < c := lt_of_le_of_ne (by_contra fun hv ↦
      hnot ⟨lt_of_le_of_ne (not_lt.mp h) hcu.symm, not_le.mp hv⟩) hcv.symm
    exact mul_pos_of_neg_of_neg (by linarith) (by linarith)

private lemma mul_neg_of_alt_sign_pos {x y : ℝ} {k : ℕ}
    (hx : 0 < (-1 : ℝ) ^ (k + 1) * x) (hy : 0 < (-1 : ℝ) ^ k * y) : x * y < 0 := by
  have hprod : 0 < ((-1 : ℝ) ^ (k + 1) * x) * ((-1 : ℝ) ^ k * y) := mul_pos hx hy
  have hpow : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have hrew : ((-1 : ℝ) ^ (k + 1) * x) * ((-1 : ℝ) ^ k * y) = -(x * y) := by
    rw [pow_succ]; linear_combination -(x * y) * hpow
  linarith

private lemma disjoint_Ioo_strictMono {k : ℕ} {r : Fin k → ℝ} (hr : StrictMono r)
    {i j : ℕ} (hi : i + 1 < k) (hj : j + 1 < k) (hne : i ≠ j) :
    Disjoint (Set.Ioo (r ⟨i, by omega⟩) (r ⟨i + 1, hi⟩))
      (Set.Ioo (r ⟨j, by omega⟩) (r ⟨j + 1, hj⟩)) := by
  refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : r ⟨i + 1, hi⟩ ≤ r ⟨j, by omega⟩ := hr.monotone (show i + 1 ≤ j by omega)
    linarith [hx₁.2, hx₂.1]
  · have hle : r ⟨j + 1, hj⟩ ≤ r ⟨i, by omega⟩ := hr.monotone (show j + 1 ≤ i by omega)
    linarith [hx₂.2, hx₁.1]

private lemma pigeonhole_disjoint_sets {ι : Type*}
    {S : Finset ℝ} {T : Finset ι} {I : ι → Set ℝ} (hcard : T.card = S.card)
    (hdisj : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → Disjoint (I i) (I j))
    (hmem : ∀ i ∈ T, ∃ r ∈ S, r ∈ I i) :
    (∀ i ∈ T, ∃! r, r ∈ S ∧ r ∈ I i) ∧ ∀ r ∈ S, ∃ i ∈ T, r ∈ I i := by
  classical
  let pick : ι → ℝ := fun i ↦ if hi : i ∈ T then (hmem i hi).choose else 0
  have hspec : ∀ i ∈ T, pick i ∈ S ∧ pick i ∈ I i := fun i hi ↦ by
    simp only [pick, hi, ↓reduceDIte]; exact (hmem i hi).choose_spec
  have hinj : Set.InjOn pick (T : Set ι) := fun i hi j hj hij ↦ by
    by_contra hne
    exact Set.disjoint_left.mp (hdisj i hi j hj hne) (hspec i hi).2 (hij ▸ (hspec j hj).2)
  have himg_eq : T.image pick = S :=
    Finset.eq_of_subset_of_card_le
      (Finset.image_subset_iff.mpr fun i hi ↦ (hspec i hi).1)
      (by rw [Finset.card_image_of_injOn hinj, hcard])
  refine ⟨fun i hi ↦ ⟨pick i, hspec i hi, fun r ⟨hrS, hrI⟩ ↦ ?_⟩, fun r hrS ↦ ?_⟩
  · rcases Finset.mem_image.mp (himg_eq.symm ▸ hrS) with ⟨j, hj, rfl⟩
    by_cases hji : j = i
    · rw [hji]
    · exact absurd (hspec j hj).2 (Set.disjoint_left.mp (hdisj i hi j hj (Ne.symm hji)) hrI)
  · rcases Finset.mem_image.mp (himg_eq.symm ▸ hrS) with ⟨i, hi, rfl⟩
    exact ⟨i, hi, (hspec i hi).2⟩

private lemma existsUnique_insert_of_mem {ι : Type*}
    {S : Finset ℝ} {c : ℝ} {I : ι → Set ℝ} {j₀ : ι}
    (hdisj : ∀ i j, i ≠ j → Disjoint (I i) (I j)) (hc : c ∈ I j₀)
    (hno : ∀ r ∈ S, r ∉ I j₀) (huniq : ∀ j, j ≠ j₀ → ∃! r, r ∈ S ∧ r ∈ I j) :
    ∀ j, ∃! x, x ∈ insert c S ∧ x ∈ I j := fun j ↦ by
  by_cases hjj0 : j = j₀
  · subst hjj0
    refine ⟨c, ⟨Finset.mem_insert_self c S, hc⟩, fun x ⟨hx, hxI⟩ ↦ ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | hxS
    · rfl
    · exact absurd hxI (hno x hxS)
  · rcases huniq j hjj0 with ⟨r, ⟨hrS, hrI⟩, hruniq⟩
    refine ⟨r, ⟨Finset.mem_insert_of_mem hrS, hrI⟩, fun x ⟨hx, hxI⟩ ↦ ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | hxS
    · exact absurd hxI (Set.disjoint_right.mp (hdisj j j₀ hjj0) hc)
    · exact hruniq x ⟨hxS, hxI⟩

private lemma eval_mul_pos_of_two_roots_in_Ioo {f : ℝ[X]} {u v r₁ r₂ : ℝ}
    (hf_monic : f.Monic) (hf_splits : f.Splits) (hf_nd : f.roots.Nodup)
    (hu : u ∉ f.roots) (hv : v ∉ f.roots) (hne : r₁ ≠ r₂)
    (hr₁ : r₁ ∈ f.roots) (hr₁I : r₁ ∈ Set.Ioo u v)
    (hr₂ : r₂ ∈ f.roots) (hr₂I : r₂ ∈ Set.Ioo u v)
    (honly : ∀ r ∈ f.roots, r ∈ Set.Ioo u v → r = r₁ ∨ r = r₂) :
    0 < f.eval u * f.eval v := by
  let a := f.roots.toFinset.orderEmbOfFin rfl
  have ha_roots : ∀ x, x ∈ f.roots ↔ ∃ i, a i = x := fun x ↦ by
    rw [← Multiset.mem_toFinset, ← Finset.mem_coe,
      ← Finset.range_orderEmbOfFin f.roots.toFinset rfl, Set.mem_range]
  rcases (ha_roots r₁).mp hr₁ with ⟨i₁, hi₁⟩
  rcases (ha_roots r₂).mp hr₂ with ⟨i₂, hi₂⟩
  have hi_ne : i₁ ≠ i₂ := fun h ↦ hne (hi₁ ▸ hi₂ ▸ congrArg a h)
  rw [eval_eq_prod_of_monic_splits_nodup hf_monic hf_splits hf_nd a.strictMono ha_roots u,
    eval_eq_prod_of_monic_splits_nodup hf_monic hf_splits hf_nd a.strictMono ha_roots v,
    ← Finset.prod_mul_distrib,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₁),
    ← Finset.mul_prod_erase (Finset.univ.erase i₁) _
      (Finset.mem_erase.mpr ⟨hi_ne.symm, Finset.mem_univ i₂⟩),
    ← mul_assoc]
  refine mul_pos (mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos (by linarith [hi₁ ▸ hr₁I.1])
      (by linarith [hi₁ ▸ hr₁I.2])) (mul_neg_of_neg_of_pos (by linarith [hi₂ ▸ hr₂I.1])
      (by linarith [hi₂ ▸ hr₂I.2]))) (Finset.prod_pos fun i hi ↦ ?_)
  have hi_ne2 : i ≠ i₂ := (Finset.mem_erase.mp hi).1
  have hi_ne1 : i ≠ i₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
  refine sub_mul_sub_pos_of_notMem_Ioo (a i) (hr₁I.1.trans hr₁I.2)
    (fun h ↦ hu (h ▸ (ha_roots (a i)).mpr ⟨i, rfl⟩))
    (fun h ↦ hv (h ▸ (ha_roots (a i)).mpr ⟨i, rfl⟩)) fun hI ↦ ?_
  rcases honly (a i) ((ha_roots (a i)).mpr ⟨i, rfl⟩) hI with h1 | h2
  · exact hi_ne1 (a.injective (h1.trans hi₁.symm))
  · exact hi_ne2 (a.injective (h2.trans hi₂.symm))

end Helpers

/-! ### Theorem 4 (``): Necessary and sufficient condition for shift-`2` interlacing -/

section Theorem4

/-- Sign change of `monicQLaguerre n (δ + 1) q` between consecutive zeros of
`monicQLaguerre n δ q` when `-2 < δ < -1` and `0 < q < 1`. -/
theorem eval_mul_neg_shift_one_at_consec_zeros {n : ℕ} {δ q : ℝ}
    (hδ₀ : -2 < δ) (hδ₁ : δ < -1) (hq₀ : 0 < q) (hq₁ : q < 1)
    (i : Fin n) (hi : i.val + 1 < n) :
    (monicQLaguerre n (δ + 1) q).eval (monicQLaguerreZero n δ q i) *
      (monicQLaguerre n (δ + 1) q).eval (monicQLaguerreZero n δ q ⟨i.val + 1, hi⟩) < 0 := by
  have h1 := eval_sign_shift_one_at_zero hδ₀ hδ₁ hq₀ hq₁ i
  have h2 := eval_sign_shift_one_at_zero hδ₀ hδ₁ hq₀ hq₁ ⟨i.val + 1, hi⟩
  have hexp : n - i.val = (n - (i.val + 1)) + 1 := by omega
  rw [hexp] at h1
  exact mul_neg_of_alt_sign_pos h1 h2

/-- Sign change of `monicQLaguerre n (δ + 1) q` between consecutive zeros of
`monicQLaguerre n (δ + 2) q` when `-2 < δ` and `0 < q < 1`. -/
theorem eval_mul_neg_shift_one_at_shift_two_zeros {n : ℕ} {δ q : ℝ}
    (hδ₀ : -2 < δ) (hq₀ : 0 < q) (hq₁ : q < 1) (i : Fin n) (hi : i.val + 1 < n) :
    (monicQLaguerre n (δ + 1) q).eval (monicQLaguerreZero n (δ + 2) q i) *
      (monicQLaguerre n (δ + 1) q).eval (monicQLaguerreZero n (δ + 2) q ⟨i.val + 1, hi⟩) < 0 := by
  have hn : 1 ≤ n := by omega
  have hα₁ : -1 < δ + 1 := by linarith
  have hα₂ : -1 < δ + 2 := by linarith
  rcases monicQLaguerreZero_s3t1e3 hn hδ₀ hq₀ hq₁ with ⟨_, hyx, hxy⟩
  have hcop := StrictInterlaces.isCoprime
    (monicQLaguerre_strictInterlaces_shift_one_two n hδ₀ hq₀ hq₁)
  have hnot : ∀ k : Fin n,
      monicQLaguerreZero n (δ + 2) q k ∉ (monicQLaguerre n (δ + 1) q).roots := fun k hk ↦
    eval_ne_zero_of_isCoprime hcop.symm (eval_monicQLaguerreZero_of_gt_neg_one hα₂ hq₀ hq₁ k)
      ((mem_roots (monicQLaguerre_ne_zero n (δ + 1) q)).mp hk).eq_zero
  refine eval_mul_neg_of_existsUnique_root_mem_Ioo (monic_monicQLaguerre n (δ + 1) q)
    (splits_monicQLaguerre_of_gt_neg_one n hα₁ hq₀ hq₁)
    (nodup_roots_monicQLaguerre_of_gt_neg_one n hα₁ hq₀ hq₁) (hnot i) (hnot ⟨i.val + 1, hi⟩)
    ⟨monicQLaguerreZero n (δ + 1) q ⟨i.val + 1, hi⟩,
      ⟨monicQLaguerreZero_mem_roots_of_gt_neg_one hα₁ hq₀ hq₁ _, hxy i hi, hyx ⟨i.val + 1, hi⟩⟩,
      fun r ⟨hr, hrI⟩ ↦ ?_⟩
  rcases (mem_roots_monicQLaguerre_iff_of_gt_neg_one hα₁ hq₀ hq₁).mp hr with ⟨k, rfl⟩
  by_cases hlt : k.val < i.val + 1
  · have hle := (strictMono_monicQLaguerreZero_of_gt_neg_one n hα₁ hq₀ hq₁).monotone
      (Fin.le_def.mpr (show k.val ≤ i.val by omega))
    linarith [hyx i, hrI.1]
  · by_cases hgt : i.val + 1 < k.val
    · have hle := (strictMono_monicQLaguerreZero_of_gt_neg_one n hα₁ hq₀ hq₁).monotone
        (show (⟨i.val + 1 + 1, by omega⟩ : Fin n) ≤ k from Fin.le_def.mpr (by dsimp; omega))
      linarith [hxy ⟨i.val + 1, hi⟩ (by dsimp; omega), hrI.2]
    · exact congrArg _ (Fin.ext (by dsimp; omega))

/-- For `2 ≤ n`, `-2 < δ < -1`, and `0 < q < 1`, `qLaguerreParamC n δ q` is a root of
`monicQLaguerre n δ q` if and only if it is a root of `monicQLaguerre n (δ + 2) q`. -/
theorem paramC_mem_roots_iff {n : ℕ} {δ q : ℝ} (hn : 2 ≤ n)
    (hδ₀ : -2 < δ) (hδ₁ : δ < -1) (hq₀ : 0 < q) (hq₁ : q < 1) :
    qLaguerreParamC n δ q ∈ (monicQLaguerre n δ q).roots ↔
      qLaguerreParamC n δ q ∈ (monicQLaguerre n (δ + 2) q).roots := by
  have hc_pos := qLaguerreParamC_pos n hδ₁ hq₀ hq₁
  have hn_real : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hK_pos : 0 < (1 - q ^ (δ + (n : ℝ) + 1)) / q ^ (δ + 2 * (n : ℝ) + 1) :=
    div_pos (sub_pos.mpr (Real.rpow_lt_one hq₀.le hq₁ (by linarith)))
      (Real.rpow_pos_of_pos hq₀ _)
  have hev := congrArg (eval (qLaguerreParamC n δ q)) (monicQLaguerre_contiguous_s3t1e1 n δ hq₀)
  simp only [eval_sub, eval_mul, eval_X, eval_C, sub_self, zero_mul, zero_sub] at hev
  rw [mem_roots (monicQLaguerre_ne_zero n δ q), mem_roots (monicQLaguerre_ne_zero n (δ + 2) q)]
  constructor <;> intro h
  · exact (mul_eq_zero.mp (by rw [hev, h.eq_zero, mul_zero, neg_zero])).resolve_left hc_pos.ne'
  · rw [h.eq_zero, mul_zero] at hev
    have hmul0 : (1 - q ^ (δ + (n : ℝ) + 1)) / q ^ (δ + 2 * (n : ℝ) + 1) *
        (monicQLaguerre n δ q).eval (qLaguerreParamC n δ q) = 0 := by linarith
    exact (mul_eq_zero.mp hmul0).resolve_left hK_pos.ne'

/-- Any common real root of `monicQLaguerre n δ q` and `monicQLaguerre n (δ + 2) q` must equal
`qLaguerreParamC n δ q` (`main.tex:321-322`). -/
theorem existsUnique_common_zero_candidate {n : ℕ} {δ q r : ℝ}
    (hδ₀ : -2 < δ) (hδ₁ : δ < -1) (hq₀ : 0 < q) (hq₁ : q < 1)
    (hr1 : r ∈ (monicQLaguerre n δ q).roots) (hr2 : r ∈ (monicQLaguerre n (δ + 2) q).roots) :
    r = qLaguerreParamC n δ q := by
  have h1 := ((mem_roots (monicQLaguerre_ne_zero n δ q)).mp hr1).eq_zero
  have h2 := ((mem_roots (monicQLaguerre_ne_zero n (δ + 2) q)).mp hr2).eq_zero
  have hcop := StrictInterlaces.isCoprime
    (monicQLaguerre_strictInterlaces_shift_one n hδ₀ hδ₁ hq₀ hq₁)
  have hne := eval_ne_zero_of_isCoprime hcop h1
  have hev := congrArg (eval r) (monicQLaguerre_contiguous_s3t1e1 n δ hq₀)
  simp only [eval_sub, eval_mul, eval_X, eval_C, h1, h2, mul_zero, sub_zero] at hev
  exact sub_eq_zero.mp ((mul_eq_zero.mp hev.symm).resolve_right hne)

/-- Product-sign identity (`\eqref{s3t1e2}`) linking evaluations of `monicQLaguerre n (δ + 2) q`
and `monicQLaguerre n (δ + 1) q` at consecutive zeros of `monicQLaguerre n δ q`. -/
theorem eval_monicQLaguerre_shift_two_mul_sign {n : ℕ} {δ q : ℝ}
    (hδ₀ : -2 < δ) (hδ₁ : δ < -1) (hq₀ : 0 < q) (hq₁ : q < 1)
    (i : Fin n) (hi : i.val + 1 < n) :
    monicQLaguerreZero n δ q i * monicQLaguerreZero n δ q ⟨i.val + 1, hi⟩ *
      ((monicQLaguerre n (δ + 2) q).eval (monicQLaguerreZero n δ q i) *
        (monicQLaguerre n (δ + 2) q).eval (monicQLaguerreZero n δ q ⟨i.val + 1, hi⟩)) =
    (monicQLaguerreZero n δ q i - qLaguerreParamC n δ q) *
      (monicQLaguerreZero n δ q ⟨i.val + 1, hi⟩ - qLaguerreParamC n δ q) *
      ((monicQLaguerre n (δ + 1) q).eval (monicQLaguerreZero n δ q i) *
        (monicQLaguerre n (δ + 1) q).eval (monicQLaguerreZero n δ q ⟨i.val + 1, hi⟩)) := by
  have he1 := congrArg (eval (monicQLaguerreZero n δ q i))
    (monicQLaguerre_contiguous_s3t1e1 n δ hq₀)
  have he2 := congrArg (eval (monicQLaguerreZero n δ q ⟨i.val + 1, hi⟩))
    (monicQLaguerre_contiguous_s3t1e1 n δ hq₀)
  simp only [eval_sub, eval_mul, eval_X, eval_C,
    eval_monicQLaguerreZero_of_mem_Ioo hδ₀ hδ₁ hq₀ hq₁, mul_zero, sub_zero] at he1 he2
  calc monicQLaguerreZero n δ q i * monicQLaguerreZero n δ q ⟨i.val + 1, hi⟩ *
        ((monicQLaguerre n (δ + 2) q).eval (monicQLaguerreZero n δ q i) *
          (monicQLaguerre n (δ + 2) q).eval (monicQLaguerreZero n δ q ⟨i.val + 1, hi⟩))
      = (monicQLaguerreZero n δ q i *
            (monicQLaguerre n (δ + 2) q).eval (monicQLaguerreZero n δ q i)) *
          (monicQLaguerreZero n δ q ⟨i.val + 1, hi⟩ *
            (monicQLaguerre n (δ + 2) q).eval (monicQLaguerreZero n δ q ⟨i.val + 1, hi⟩)) := by
          ring
    _ = _ := by rw [he1, he2]; ring

/-- Theorem 4 (``): for `2 ≤ n`, `-2 < δ < -1`, and `0 < q < 1`, the same-degree
polynomials `monicQLaguerre n δ q` and `monicQLaguerre n (δ + 2) q` strictly interlace if and only
if `qLaguerreParamC n δ q < monicQLaguerreZero n δ q ⟨1, by omega⟩`. -/
theorem monicQLaguerre_s3t1 {n : ℕ} {δ q : ℝ} (hn : 2 ≤ n)
    (hδ₀ : -2 < δ) (hδ₁ : δ < -1) (hq₀ : 0 < q) (hq₁ : q < 1) :
    StrictInterlaces (monicQLaguerre n δ q) (monicQLaguerre n (δ + 2) q) ↔
      qLaguerreParamC n δ q < monicQLaguerreZero n δ q ⟨1, by omega⟩ := by
  have hα₂ : -1 < δ + 2 := by linarith
  have hc_pos := qLaguerreParamC_pos n hδ₁ hq₀ hq₁
  have hz0_neg := monicQLaguerreZero_zero_lt_zero (by omega : 1 ≤ n) hδ₀ hδ₁ hq₀ hq₁
  have hz1_pos := monicQLaguerreZero_pos_of_pos_idx (n := n) hδ₀ hδ₁ hq₀ hq₁
    (i := ⟨1, by omega⟩) Nat.zero_lt_one
  refine ⟨fun hinter ↦ ?_, fun hlt ↦ ?_⟩
  · have hcop := StrictInterlaces.isCoprime hinter
    have hne : qLaguerreParamC n δ q ≠ monicQLaguerreZero n δ q ⟨1, by omega⟩ := fun heq ↦ by
      have hr1 : qLaguerreParamC n δ q ∈ (monicQLaguerre n δ q).roots :=
        heq ▸ monicQLaguerreZero_mem_roots_of_mem_Ioo hδ₀ hδ₁ hq₀ hq₁ _
      have hr2 := (paramC_mem_roots_iff hn hδ₀ hδ₁ hq₀ hq₁).mp hr1
      exact eval_ne_zero_of_isCoprime hcop
        ((mem_roots (monicQLaguerre_ne_zero n δ q)).mp hr1).eq_zero
        ((mem_roots (monicQLaguerre_ne_zero n (δ + 2) q)).mp hr2).eq_zero
    by_contra hnot
    have hgt : monicQLaguerreZero n δ q ⟨1, by omega⟩ < qLaguerreParamC n δ q :=
      lt_of_le_of_ne (not_lt.mp hnot) hne.symm
    have hpeq := eval_monicQLaguerre_shift_two_mul_sign (n := n) hδ₀ hδ₁ hq₀ hq₁
      ⟨0, by omega⟩ (by dsimp; omega)
    have hsign_y := eval_mul_neg_shift_one_at_consec_zeros (n := n) hδ₀ hδ₁ hq₀ hq₁
      ⟨0, by omega⟩ (by dsimp; omega)
    have hpos_x : 0 < (monicQLaguerre n (δ + 2) q).eval (monicQLaguerreZero n δ q ⟨0, by omega⟩) *
        (monicQLaguerre n (δ + 2) q).eval (monicQLaguerreZero n δ q ⟨1, by omega⟩) := by
      have hf1 : monicQLaguerreZero n δ q ⟨0, by omega⟩ - qLaguerreParamC n δ q < 0 := by linarith
      have hf2 : monicQLaguerreZero n δ q ⟨1, by omega⟩ - qLaguerreParamC n δ q < 0 := by linarith
      have hrhs : (monicQLaguerreZero n δ q ⟨0, by omega⟩ - qLaguerreParamC n δ q) *
          (monicQLaguerreZero n δ q ⟨1, by omega⟩ - qLaguerreParamC n δ q) *
          ((monicQLaguerre n (δ + 1) q).eval (monicQLaguerreZero n δ q ⟨0, by omega⟩) *
            (monicQLaguerre n (δ + 1) q).eval (monicQLaguerreZero n δ q ⟨1, by omega⟩)) < 0 :=
        mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg hf1 hf2) hsign_y
      have hzz : monicQLaguerreZero n δ q ⟨0, by omega⟩ *
          monicQLaguerreZero n δ q ⟨1, by omega⟩ < 0 := mul_neg_of_neg_of_pos hz0_neg hz1_pos
      nlinarith
    have hcard_eq : (monicQLaguerre n δ q).roots.toFinset.card =
        (monicQLaguerre n (δ + 2) q).roots.toFinset.card := by
      rw [card_roots_toFinset_monicQLaguerre_of_mem_Ioo n hδ₀ hδ₁ hq₀ hq₁,
        card_roots_toFinset_monicQLaguerre_of_gt_neg_one n hα₂ hq₀ hq₁]
    have huniq := ((strictInterlacesSets_iff_existsUnique_of_card_eq hcard_eq).mp
      ((strictInterlaces_iff _ _).mp hinter).2.2.2.2.2.2).2 0
      (by rw [Finset.length_sort, card_roots_toFinset_monicQLaguerre_of_mem_Ioo n hδ₀ hδ₁ hq₀ hq₁]
          omega)
    have hsort := sort_roots_monicQLaguerre_of_card
      (card_roots_toFinset_monicQLaguerre_of_mem_Ioo n hδ₀ hδ₁ hq₀ hq₁)
    simp only [hsort, List.getElem_ofFn, Multiset.mem_toFinset] at huniq
    have hnot_x : ∀ k : Fin n,
        monicQLaguerreZero n δ q k ∉ (monicQLaguerre n (δ + 2) q).roots := fun k hk ↦
      eval_ne_zero_of_isCoprime hcop (eval_monicQLaguerreZero_of_mem_Ioo hδ₀ hδ₁ hq₀ hq₁ k)
        ((mem_roots (monicQLaguerre_ne_zero n (δ + 2) q)).mp hk).eq_zero
    have hneg_x := eval_mul_neg_of_existsUnique_root_mem_Ioo (monic_monicQLaguerre n (δ + 2) q)
      (splits_monicQLaguerre_of_gt_neg_one n hα₂ hq₀ hq₁)
      (nodup_roots_monicQLaguerre_of_gt_neg_one n hα₂ hq₀ hq₁) (hnot_x ⟨0, by omega⟩)
      (hnot_x ⟨1, by omega⟩) (by simpa only [Set.mem_Ioo] using huniq)
    linarith
  · have hc_not : qLaguerreParamC n δ q ∉ (monicQLaguerre n δ q).roots := fun h ↦ by
      rcases (mem_roots_monicQLaguerre_iff_of_mem_Ioo hδ₀ hδ₁ hq₀ hq₁).mp h with ⟨k, hk⟩
      by_cases hk0 : k.val = 0
      · rw [show k = ⟨0, by omega⟩ from Fin.ext hk0] at hk; linarith
      · have hle := z_mono hδ₀ hδ₁ hq₀ hq₁ (i := (⟨1, by omega⟩ : Fin n)) (j := k)
          (show 1 ≤ k.val by omega)
        linarith
    have hdisj : Disjoint (monicQLaguerre n δ q).roots.toFinset
        (monicQLaguerre n (δ + 2) q).roots.toFinset :=
      Finset.disjoint_left.mpr fun r hr1 hr2 ↦ by
        rw [Multiset.mem_toFinset] at hr1 hr2
        exact hc_not ((existsUnique_common_zero_candidate hδ₀ hδ₁ hq₀ hq₁ hr1 hr2) ▸ hr1)
    let J : Option (Fin (n - 1)) → Set ℝ
      | none => Set.Ioi (monicQLaguerreZero n δ q ⟨n - 1, by omega⟩)
      | some j => Set.Ioo (monicQLaguerreZero n δ q ⟨j.val, by omega⟩)
          (monicQLaguerreZero n δ q ⟨j.val + 1, by omega⟩)
    have hJ_disj : ∀ o₁ ∈ (Finset.univ : Finset (Option (Fin (n - 1)))),
        ∀ o₂ ∈ Finset.univ, o₁ ≠ o₂ → Disjoint (J o₁) (J o₂) := by
      intro o₁ _ o₂ _ hne
      cases o₁ with
      | none =>
        cases o₂ with
        | none => exact absurd rfl hne
        | some j =>
          exact Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
            linarith [Set.mem_Ioi.mp hx₁, hx₂.2, z_mono (n := n) hδ₀ hδ₁ hq₀ hq₁
              (i := ⟨j.val + 1, by omega⟩) (j := ⟨n - 1, by omega⟩)
              (show j.val + 1 ≤ n - 1 by omega)]
      | some j₁ =>
        cases o₂ with
        | none =>
          exact Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
            linarith [hx₁.2, Set.mem_Ioi.mp hx₂, z_mono (n := n) hδ₀ hδ₁ hq₀ hq₁
              (i := ⟨j₁.val + 1, by omega⟩) (j := ⟨n - 1, by omega⟩)
              (show j₁.val + 1 ≤ n - 1 by omega)]
        | some j₂ =>
          exact disjoint_Ioo_strictMono
            (strictMono_monicQLaguerreZero_of_mem_Ioo n hδ₀ hδ₁ hq₀ hq₁)
            (by omega) (by omega) (fun h ↦ hne (congrArg some (Fin.ext h)))
    have hJ_card : (Finset.univ : Finset (Option (Fin (n - 1)))).card =
        (monicQLaguerre n (δ + 2) q).roots.toFinset.card := by
      rw [Finset.card_univ, Fintype.card_option, Fintype.card_fin,
        card_roots_toFinset_monicQLaguerre_of_gt_neg_one n hα₂ hq₀ hq₁]; omega
    have hmem : ∀ o ∈ (Finset.univ : Finset (Option (Fin (n - 1)))),
        ∃ r ∈ (monicQLaguerre n (δ + 2) q).roots.toFinset, r ∈ J o := fun o _ ↦ by
      cases o with
      | none =>
        have h1 :=
          (monicQLaguerreZero_s1e5 (by omega : 1 ≤ n) hδ₀ hδ₁ hq₀ hq₁).2.2.1 ⟨n - 1, by omega⟩
        have h2 := (monicQLaguerreZero_s3t1e3 (by omega : 1 ≤ n) hδ₀ hq₀ hq₁).2.1 ⟨n - 1, by omega⟩
        exact ⟨monicQLaguerreZero n (δ + 2) q ⟨n - 1, by omega⟩,
          Multiset.mem_toFinset.mpr (monicQLaguerreZero_mem_roots_of_gt_neg_one hα₂ hq₀ hq₁ _),
          h1.trans h2⟩
      | some j =>
        have huv := strictMono_monicQLaguerreZero_of_mem_Ioo n hδ₀ hδ₁ hq₀ hq₁
          (Fin.lt_def.mpr (show (⟨j.val, by omega⟩ : Fin n).val <
            (⟨j.val + 1, by omega⟩ : Fin n).val by dsimp; omega))
        have hpeq := eval_monicQLaguerre_shift_two_mul_sign (n := n) hδ₀ hδ₁ hq₀ hq₁
          ⟨j.val, by omega⟩ (by dsimp; omega)
        have hsy := eval_mul_neg_shift_one_at_consec_zeros (n := n) hδ₀ hδ₁ hq₀ hq₁
          ⟨j.val, by omega⟩ (by dsimp; omega)
        have hneg : (monicQLaguerre n (δ + 2) q).eval (monicQLaguerreZero n δ q ⟨j.val, by omega⟩) *
            (monicQLaguerre n (δ + 2) q).eval
              (monicQLaguerreZero n δ q ⟨j.val + 1, by omega⟩) < 0 := by
          by_cases hj0 : j.val = 0
          · have hz0 : monicQLaguerreZero n δ q ⟨j.val, by omega⟩ < 0 := by
              simpa [hj0] using hz0_neg
            have hz1 : qLaguerreParamC n δ q < monicQLaguerreZero n δ q ⟨j.val + 1, by omega⟩ := by
              simpa [hj0] using hlt
            have hzz : monicQLaguerreZero n δ q ⟨j.val, by omega⟩ *
                monicQLaguerreZero n δ q ⟨j.val + 1, by omega⟩ < 0 :=
              mul_neg_of_neg_of_pos hz0 (hc_pos.trans hz1)
            have hcc : (monicQLaguerreZero n δ q ⟨j.val, by omega⟩ - qLaguerreParamC n δ q) *
                (monicQLaguerreZero n δ q ⟨j.val + 1, by omega⟩ - qLaguerreParamC n δ q) < 0 :=
              mul_neg_of_neg_of_pos (by linarith) (by linarith)
            nlinarith
          · have hzj : qLaguerreParamC n δ q < monicQLaguerreZero n δ q ⟨j.val, by omega⟩ :=
              hlt.trans_le (z_mono hδ₀ hδ₁ hq₀ hq₁ (i := (⟨1, by omega⟩ : Fin n))
                (j := ⟨j.val, by omega⟩) (show 1 ≤ j.val by omega))
            have hzz : 0 < monicQLaguerreZero n δ q ⟨j.val, by omega⟩ *
                monicQLaguerreZero n δ q ⟨j.val + 1, by omega⟩ :=
              mul_pos (hc_pos.trans hzj) (hc_pos.trans (hzj.trans huv))
            have hcc : 0 < (monicQLaguerreZero n δ q ⟨j.val, by omega⟩ - qLaguerreParamC n δ q) *
                (monicQLaguerreZero n δ q ⟨j.val + 1, by omega⟩ - qLaguerreParamC n δ q) :=
              mul_pos (by linarith) (by linarith)
            nlinarith
        rcases exists_root_mem_Ioo_of_eval_mul_neg huv hneg with ⟨r, hrI, hrr⟩
        exact ⟨r, Multiset.mem_toFinset.mpr hrr, hrI⟩
    have hpig := pigeonhole_disjoint_sets hJ_card hJ_disj hmem
    have hcard_eq : (monicQLaguerre n δ q).roots.toFinset.card =
        (monicQLaguerre n (δ + 2) q).roots.toFinset.card := by
      rw [card_roots_toFinset_monicQLaguerre_of_mem_Ioo n hδ₀ hδ₁ hq₀ hq₁,
        card_roots_toFinset_monicQLaguerre_of_gt_neg_one n hα₂ hq₀ hq₁]
    rw [strictInterlaces_iff]
    refine ⟨monicQLaguerre_ne_zero n δ q, monicQLaguerre_ne_zero n (δ + 2) q,
      splits_monicQLaguerre_of_mem_Ioo n hδ₀ hδ₁ hq₀ hq₁,
      splits_monicQLaguerre_of_gt_neg_one n hα₂ hq₀ hq₁,
      nodup_roots_monicQLaguerre_of_mem_Ioo n hδ₀ hδ₁ hq₀ hq₁,
      nodup_roots_monicQLaguerre_of_gt_neg_one n hα₂ hq₀ hq₁, ?_⟩
    rw [strictInterlacesSets_iff_existsUnique_of_card_eq hcard_eq]
    refine ⟨hdisj, fun i hi ↦ ?_⟩
    have hsort := sort_roots_monicQLaguerre_of_card
      (card_roots_toFinset_monicQLaguerre_of_mem_Ioo n hδ₀ hδ₁ hq₀ hq₁)
    have hi' : i < n - 1 := by rw [hsort, List.length_ofFn] at hi; omega
    simpa only [hsort, List.getElem_ofFn, J, Set.mem_Ioo] using
      hpig.1 (some ⟨i, hi'⟩) (Finset.mem_univ _)

end Theorem4

/-! ### Theorem 5 (``): Interlacing with `c_n` when `z_{2, n} < c_n` -/

section Theorem5

private lemma s3t2_prod_rel {n : ℕ} {δ q : ℝ} (hn : 2 ≤ n)
    (hδ₀ : -2 < δ) (hq₀ : 0 < q) (hq₁ : q < 1) (j : Fin (n - 1)) :
    (monicQLaguerreZero n (δ + 2) q ⟨j.val, by omega⟩ - qLaguerreParamC n δ q) *
      (monicQLaguerreZero n (δ + 2) q ⟨j.val + 1, by omega⟩ - qLaguerreParamC n δ q) *
      ((monicQLaguerre n (δ + 1) q).eval (monicQLaguerreZero n (δ + 2) q ⟨j.val, by omega⟩) *
        (monicQLaguerre n (δ + 1) q).eval
          (monicQLaguerreZero n (δ + 2) q ⟨j.val + 1, by omega⟩)) =
    ((1 - q ^ (δ + (n : ℝ) + 1)) / q ^ (δ + 2 * (n : ℝ) + 1)) ^ 2 *
      ((monicQLaguerre n δ q).eval (monicQLaguerreZero n (δ + 2) q ⟨j.val, by omega⟩) *
        (monicQLaguerre n δ q).eval (monicQLaguerreZero n (δ + 2) q ⟨j.val + 1, by omega⟩)) := by
  have hα₂ : -1 < δ + 2 := by linarith
  have he1 := congrArg (eval (monicQLaguerreZero n (δ + 2) q ⟨j.val, by omega⟩))
    (monicQLaguerre_contiguous_s3t1e1 n δ hq₀)
  have he2 := congrArg (eval (monicQLaguerreZero n (δ + 2) q ⟨j.val + 1, by omega⟩))
    (monicQLaguerre_contiguous_s3t1e1 n δ hq₀)
  simp only [eval_sub, eval_mul, eval_X, eval_C,
    eval_monicQLaguerreZero_of_gt_neg_one hα₂ hq₀ hq₁, mul_zero] at he1 he2
  have h1 : (monicQLaguerreZero n (δ + 2) q ⟨j.val, by omega⟩ - qLaguerreParamC n δ q) *
      (monicQLaguerre n (δ + 1) q).eval (monicQLaguerreZero n (δ + 2) q ⟨j.val, by omega⟩) =
      (1 - q ^ (δ + (n : ℝ) + 1)) / q ^ (δ + 2 * (n : ℝ) + 1) *
        (monicQLaguerre n δ q).eval (monicQLaguerreZero n (δ + 2) q ⟨j.val, by omega⟩) := by
    linarith
  have h2 : (monicQLaguerreZero n (δ + 2) q ⟨j.val + 1, by omega⟩ - qLaguerreParamC n δ q) *
      (monicQLaguerre n (δ + 1) q).eval (monicQLaguerreZero n (δ + 2) q ⟨j.val + 1, by omega⟩) =
      (1 - q ^ (δ + (n : ℝ) + 1)) / q ^ (δ + 2 * (n : ℝ) + 1) *
        (monicQLaguerre n δ q).eval (monicQLaguerreZero n (δ + 2) q ⟨j.val + 1, by omega⟩) := by
    linarith
  calc _ = ((monicQLaguerreZero n (δ + 2) q ⟨j.val, by omega⟩ - qLaguerreParamC n δ q) *
            (monicQLaguerre n (δ + 1) q).eval
              (monicQLaguerreZero n (δ + 2) q ⟨j.val, by omega⟩)) *
          ((monicQLaguerreZero n (δ + 2) q ⟨j.val + 1, by omega⟩ - qLaguerreParamC n δ q) *
            (monicQLaguerre n (δ + 1) q).eval
              (monicQLaguerreZero n (δ + 2) q ⟨j.val + 1, by omega⟩)) := by ring
    _ = _ := by rw [h1, h2]; ring

/-- Under the hypotheses of Theorem 5 (``), the parameter `qLaguerreParamC n δ q`
necessarily lies in some open interval `(x_{j, n}, x_{j+1, n})` between consecutive zeros of
`monicQLaguerre n (δ + 2) q`. -/
theorem exists_mem_Ioo_paramC_of_lt {n : ℕ} {δ q : ℝ} (hn : 2 ≤ n)
    (hδ₀ : -2 < δ) (hδ₁ : δ < -1) (hq₀ : 0 < q) (hq₁ : q < 1)
    (hcop : IsCoprime (monicQLaguerre n δ q) (monicQLaguerre n (δ + 2) q))
    (hlt : monicQLaguerreZero n δ q ⟨1, by omega⟩ < qLaguerreParamC n δ q) :
    ∃ (j : Fin n) (hj : j.val + 1 < n),
      qLaguerreParamC n δ q ∈
        Set.Ioo (monicQLaguerreZero n (δ + 2) q j)
          (monicQLaguerreZero n (δ + 2) q ⟨j.val + 1, hj⟩) := by
  by_contra hnone; push Not at hnone
  have hα₂ : -1 < δ + 2 := by linarith
  have hn_real : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hK_pos : 0 < (1 - q ^ (δ + (n : ℝ) + 1)) / q ^ (δ + 2 * (n : ℝ) + 1) :=
    div_pos (sub_pos.mpr (Real.rpow_lt_one hq₀.le hq₁ (by linarith)))
      (Real.rpow_pos_of_pos hq₀ _)
  have hc_not_x : qLaguerreParamC n δ q ∉ (monicQLaguerre n (δ + 2) q).roots := fun hr2 ↦
    eval_ne_zero_of_isCoprime hcop
      ((mem_roots (monicQLaguerre_ne_zero n δ q)).mp
        ((paramC_mem_roots_iff hn hδ₀ hδ₁ hq₀ hq₁).mpr hr2)).eq_zero
      ((mem_roots (monicQLaguerre_ne_zero n (δ + 2) q)).mp hr2).eq_zero
  let J : Option (Fin (n - 1)) → Set ℝ
    | none => Set.Iio (monicQLaguerreZero n (δ + 2) q ⟨0, by omega⟩)
    | some j => Set.Ioo (monicQLaguerreZero n (δ + 2) q ⟨j.val, by omega⟩)
        (monicQLaguerreZero n (δ + 2) q ⟨j.val + 1, by omega⟩)
  have hJ_disj : ∀ o₁ ∈ (Finset.univ : Finset (Option (Fin (n - 1)))),
      ∀ o₂ ∈ Finset.univ, o₁ ≠ o₂ → Disjoint (J o₁) (J o₂) := by
    intro o₁ _ o₂ _ hne
    cases o₁ with
    | none =>
      cases o₂ with
      | none => exact absurd rfl hne
      | some j =>
        exact Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
          linarith [Set.mem_Iio.mp hx₁, hx₂.1,
            (strictMono_monicQLaguerreZero_of_gt_neg_one n hα₂ hq₀ hq₁).monotone
              (Fin.le_def.mpr (show (⟨0, by omega⟩ : Fin n).val ≤
                (⟨j.val, by omega⟩ : Fin n).val by dsimp; omega))]
    | some j₁ =>
      cases o₂ with
      | none =>
        exact Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
          linarith [hx₁.1, Set.mem_Iio.mp hx₂,
            (strictMono_monicQLaguerreZero_of_gt_neg_one n hα₂ hq₀ hq₁).monotone
              (Fin.le_def.mpr (show (⟨0, by omega⟩ : Fin n).val ≤
                (⟨j₁.val, by omega⟩ : Fin n).val by dsimp; omega))]
      | some j₂ =>
        exact disjoint_Ioo_strictMono
          (strictMono_monicQLaguerreZero_of_gt_neg_one n hα₂ hq₀ hq₁)
          (by omega) (by omega) (fun h ↦ hne (congrArg some (Fin.ext h)))
  have hJ_card : (Finset.univ : Finset (Option (Fin (n - 1)))).card =
      (monicQLaguerre n δ q).roots.toFinset.card := by
    rw [Finset.card_univ, Fintype.card_option, Fintype.card_fin,
      card_roots_toFinset_monicQLaguerre_of_mem_Ioo n hδ₀ hδ₁ hq₀ hq₁]; omega
  have hmem : ∀ o ∈ (Finset.univ : Finset (Option (Fin (n - 1)))),
      ∃ r ∈ (monicQLaguerre n δ q).roots.toFinset, r ∈ J o := fun o _ ↦ by
    cases o with
    | none =>
      exact ⟨monicQLaguerreZero n δ q ⟨0, by omega⟩,
        Multiset.mem_toFinset.mpr (monicQLaguerreZero_mem_roots_of_mem_Ioo hδ₀ hδ₁ hq₀ hq₁ _),
        (monicQLaguerreZero_zero_lt_zero (by omega) hδ₀ hδ₁ hq₀ hq₁).trans
          (monicQLaguerreZero_pos_of_gt_neg_one hα₂ hq₀ hq₁ ⟨0, by omega⟩)⟩
    | some j =>
      have huv := strictMono_monicQLaguerreZero_of_gt_neg_one n hα₂ hq₀ hq₁
        (Fin.lt_def.mpr (show (⟨j.val, by omega⟩ : Fin n).val <
          (⟨j.val + 1, by omega⟩ : Fin n).val by dsimp; omega))
      have hfac := sub_mul_sub_pos_of_notMem_Ioo (qLaguerreParamC n δ q) huv
        (fun h ↦ hc_not_x (h ▸ monicQLaguerreZero_mem_roots_of_gt_neg_one hα₂ hq₀ hq₁ _))
        (fun h ↦ hc_not_x (h ▸ monicQLaguerreZero_mem_roots_of_gt_neg_one hα₂ hq₀ hq₁ _))
        (hnone ⟨j.val, by omega⟩ (by dsimp; omega))
      have hrel := s3t2_prod_rel hn hδ₀ hq₀ hq₁ j
      have hsy := eval_mul_neg_shift_one_at_shift_two_zeros (n := n) hδ₀ hq₀ hq₁
        ⟨j.val, by omega⟩ (by dsimp; omega)
      have hneg : (monicQLaguerre n δ q).eval (monicQLaguerreZero n (δ + 2) q ⟨j.val, by omega⟩) *
          (monicQLaguerre n δ q).eval
            (monicQLaguerreZero n (δ + 2) q ⟨j.val + 1, by omega⟩) < 0 := by
        have h1 := mul_neg_of_pos_of_neg hfac hsy
        nlinarith [sq_pos_of_pos hK_pos]
      rcases exists_root_mem_Ioo_of_eval_mul_neg huv hneg with ⟨r, hrI, hrr⟩
      exact ⟨r, Multiset.mem_toFinset.mpr hrr, hrI⟩
  have hpig := pigeonhole_disjoint_sets hJ_card hJ_disj hmem
  have hcard_eq : (monicQLaguerre n (δ + 2) q).roots.toFinset.card =
      (monicQLaguerre n δ q).roots.toFinset.card := by
    rw [card_roots_toFinset_monicQLaguerre_of_gt_neg_one n hα₂ hq₀ hq₁,
      card_roots_toFinset_monicQLaguerre_of_mem_Ioo n hδ₀ hδ₁ hq₀ hq₁]
  have hinter : StrictInterlaces (monicQLaguerre n (δ + 2) q) (monicQLaguerre n δ q) := by
    rw [strictInterlaces_iff]
    refine ⟨monicQLaguerre_ne_zero n (δ + 2) q, monicQLaguerre_ne_zero n δ q,
      splits_monicQLaguerre_of_gt_neg_one n hα₂ hq₀ hq₁,
      splits_monicQLaguerre_of_mem_Ioo n hδ₀ hδ₁ hq₀ hq₁,
      nodup_roots_monicQLaguerre_of_gt_neg_one n hα₂ hq₀ hq₁,
      nodup_roots_monicQLaguerre_of_mem_Ioo n hδ₀ hδ₁ hq₀ hq₁, ?_⟩
    rw [strictInterlacesSets_iff_existsUnique_of_card_eq hcard_eq]
    refine ⟨(isCoprime_iff_disjoint_roots_of_splits (monicQLaguerre_ne_zero n (δ + 2) q)
        (monicQLaguerre_ne_zero n δ q) (splits_monicQLaguerre_of_gt_neg_one n hα₂ hq₀ hq₁)
        (splits_monicQLaguerre_of_mem_Ioo n hδ₀ hδ₁ hq₀ hq₁)).mp hcop.symm, fun i hi ↦ ?_⟩
    have hsort := sort_roots_monicQLaguerre_of_card
      (card_roots_toFinset_monicQLaguerre_of_gt_neg_one n hα₂ hq₀ hq₁)
    have hi' : i < n - 1 := by rw [hsort, List.length_ofFn] at hi; omega
    simpa only [hsort, List.getElem_ofFn, J, Set.mem_Ioo] using
      hpig.1 (some ⟨i, hi'⟩) (Finset.mem_univ _)
  linarith [(monicQLaguerre_s3t1 hn hδ₀ hδ₁ hq₀ hq₁).mp (StrictInterlaces.symm hinter)]

/-- Direct interlacing conclusion of Theorem 5 (``): for `2 ≤ n`, `-2 < δ < -1`,
`0 < q < 1`, if `monicQLaguerre n δ q` and `monicQLaguerre n (δ + 2) q` are coprime and
`monicQLaguerreZero n δ q ⟨1, by omega⟩ < qLaguerreParamC n δ q`, then
`(X - C (qLaguerreParamC n δ q)) * monicQLaguerre n δ q` strictly interlaces
`X * monicQLaguerre n (δ + 2) q`. -/
theorem monicQLaguerre_s3t2_interlace {n : ℕ} {δ q : ℝ} (hn : 2 ≤ n)
    (hδ₀ : -2 < δ) (hδ₁ : δ < -1) (hq₀ : 0 < q) (hq₁ : q < 1)
    (hcop : IsCoprime (monicQLaguerre n δ q) (monicQLaguerre n (δ + 2) q))
    (hlt : monicQLaguerreZero n δ q ⟨1, by omega⟩ < qLaguerreParamC n δ q) :
    StrictInterlaces ((X - C (qLaguerreParamC n δ q)) * monicQLaguerre n δ q)
      (X * monicQLaguerre n (δ + 2) q) := by
  have hα₂ : -1 < δ + 2 := by linarith
  have hc_pos := qLaguerreParamC_pos n hδ₁ hq₀ hq₁
  have hn_real : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hK_pos : 0 < (1 - q ^ (δ + (n : ℝ) + 1)) / q ^ (δ + 2 * (n : ℝ) + 1) :=
    div_pos (sub_pos.mpr (Real.rpow_lt_one hq₀.le hq₁ (by linarith)))
      (Real.rpow_pos_of_pos hq₀ _)
  have hc_not_z : qLaguerreParamC n δ q ∉ (monicQLaguerre n δ q).roots := fun hr1 ↦
    eval_ne_zero_of_isCoprime hcop ((mem_roots (monicQLaguerre_ne_zero n δ q)).mp hr1).eq_zero
      ((mem_roots (monicQLaguerre_ne_zero n (δ + 2) q)).mp
        ((paramC_mem_roots_iff hn hδ₀ hδ₁ hq₀ hq₁).mp hr1)).eq_zero
  have hc_not_x : qLaguerreParamC n δ q ∉ (monicQLaguerre n (δ + 2) q).roots := fun hr2 ↦
    hc_not_z ((paramC_mem_roots_iff hn hδ₀ hδ₁ hq₀ hq₁).mpr hr2)
  have h0_not_x : (0 : ℝ) ∉ (monicQLaguerre n (δ + 2) q).roots := fun h ↦
    (pos_of_mem_roots_monicQLaguerre_of_gt_neg_one hα₂ hq₀ hq₁ h).ne rfl
  rcases X_sub_C_mul_props (monicQLaguerre_ne_zero n δ q)
    (splits_monicQLaguerre_of_mem_Ioo n hδ₀ hδ₁ hq₀ hq₁)
    (nodup_roots_monicQLaguerre_of_mem_Ioo n hδ₀ hδ₁ hq₀ hq₁) hc_not_z with ⟨hf0, hfsp, hfnd, hffin⟩
  rcases X_mul_props (monicQLaguerre_ne_zero n (δ + 2) q)
    (splits_monicQLaguerre_of_gt_neg_one n hα₂ hq₀ hq₁)
    (nodup_roots_monicQLaguerre_of_gt_neg_one n hα₂ hq₀ hq₁) h0_not_x with ⟨hg0, hgsp, hgnd, hgfin⟩
  rcases exists_mem_Ioo_paramC_of_lt hn hδ₀ hδ₁ hq₀ hq₁ hcop hlt with ⟨j₀', hj₀', hj₀_mem⟩
  let j₀ : Fin (n - 1) := ⟨j₀'.val, by omega⟩
  have hj₀ : qLaguerreParamC n δ q ∈
      Set.Ioo (monicQLaguerreZero n (δ + 2) q ⟨j₀.val, by omega⟩)
        (monicQLaguerreZero n (δ + 2) q ⟨j₀.val + 1, by omega⟩) := hj₀_mem
  let I : Fin (n - 1) → Set ℝ := fun j ↦
    Set.Ioo (monicQLaguerreZero n (δ + 2) q ⟨j.val, by omega⟩)
      (monicQLaguerreZero n (δ + 2) q ⟨j.val + 1, by omega⟩)
  have hI_disj : ∀ j₁ j₂ : Fin (n - 1), j₁ ≠ j₂ → Disjoint (I j₁) (I j₂) := fun j₁ j₂ hne ↦
    disjoint_Ioo_strictMono (strictMono_monicQLaguerreZero_of_gt_neg_one n hα₂ hq₀ hq₁)
      (by omega) (by omega) (fun h ↦ hne (Fin.ext h))
  have hneg_other : ∀ j : Fin (n - 1), j ≠ j₀ →
      (monicQLaguerre n δ q).eval (monicQLaguerreZero n (δ + 2) q ⟨j.val, by omega⟩) *
        (monicQLaguerre n δ q).eval (monicQLaguerreZero n (δ + 2) q ⟨j.val + 1, by omega⟩) < 0 := by
    intro j hne
    have huv := strictMono_monicQLaguerreZero_of_gt_neg_one n hα₂ hq₀ hq₁
      (Fin.lt_def.mpr (show (⟨j.val, by omega⟩ : Fin n).val <
        (⟨j.val + 1, by omega⟩ : Fin n).val by dsimp; omega))
    have hfac := sub_mul_sub_pos_of_notMem_Ioo (qLaguerreParamC n δ q) huv
      (fun h ↦ hc_not_x (h ▸ monicQLaguerreZero_mem_roots_of_gt_neg_one hα₂ hq₀ hq₁ _))
      (fun h ↦ hc_not_x (h ▸ monicQLaguerreZero_mem_roots_of_gt_neg_one hα₂ hq₀ hq₁ _))
      (fun h ↦ Set.disjoint_left.mp (hI_disj j j₀ hne) h hj₀)
    have hrel := s3t2_prod_rel hn hδ₀ hq₀ hq₁ j
    have hsy := eval_mul_neg_shift_one_at_shift_two_zeros (n := n) hδ₀ hq₀ hq₁
      ⟨j.val, by omega⟩ (by dsimp; omega)
    have h1 := mul_neg_of_pos_of_neg hfac hsy
    nlinarith [sq_pos_of_pos hK_pos]
  have hpos_j0 : 0 < (monicQLaguerre n δ q).eval
      (monicQLaguerreZero n (δ + 2) q ⟨j₀.val, by omega⟩) *
      (monicQLaguerre n δ q).eval (monicQLaguerreZero n (δ + 2) q ⟨j₀.val + 1, by omega⟩) := by
    have hrel := s3t2_prod_rel hn hδ₀ hq₀ hq₁ j₀
    have hsy := eval_mul_neg_shift_one_at_shift_two_zeros (n := n) hδ₀ hq₀ hq₁
      ⟨j₀.val, by omega⟩ (by dsimp; omega)
    have hfac : (monicQLaguerreZero n (δ + 2) q ⟨j₀.val, by omega⟩ - qLaguerreParamC n δ q) *
        (monicQLaguerreZero n (δ + 2) q ⟨j₀.val + 1, by omega⟩ - qLaguerreParamC n δ q) < 0 :=
      mul_neg_of_neg_of_pos (by linarith [hj₀.1]) (by linarith [hj₀.2])
    have h1 := mul_pos_of_neg_of_neg hfac hsy
    nlinarith [sq_pos_of_pos hK_pos]
  have hroot_other : ∀ j : Fin (n - 1), j ≠ j₀ →
      ∃ r ∈ rootsIn (Set.Ioi 0) (monicQLaguerre n δ q), r ∈ I j := fun j hne ↦ by
    have huv := strictMono_monicQLaguerreZero_of_gt_neg_one n hα₂ hq₀ hq₁
      (Fin.lt_def.mpr (show (⟨j.val, by omega⟩ : Fin n).val <
        (⟨j.val + 1, by omega⟩ : Fin n).val by dsimp; omega))
    rcases exists_root_mem_Ioo_of_eval_mul_neg huv (hneg_other j hne) with ⟨r, hrI, hrr⟩
    exact ⟨r, mem_rootsIn_iff.mpr ⟨hrr,
      (monicQLaguerreZero_pos_of_gt_neg_one hα₂ hq₀ hq₁ _).trans hrI.1⟩, hrI⟩
  have hlow : ∃ r ∈ rootsIn (Set.Ioi 0) (monicQLaguerre n δ q),
      r ∈ Set.Ioo (0 : ℝ) (monicQLaguerreZero n (δ + 2) q ⟨0, by omega⟩) := by
    classical
    let T₀ := (Finset.univ : Finset (Fin (n - 1))).erase j₀
    let pick : Fin (n - 1) → ℝ := fun j ↦
      if hj : j ≠ j₀ then (hroot_other j hj).choose else 0
    have hp_spec : ∀ j ∈ T₀, pick j ∈ rootsIn (Set.Ioi 0) (monicQLaguerre n δ q) ∧
        pick j ∈ I j := fun j hj ↦ by
      dsimp only [pick]
      split_ifs with h
      · exact (hroot_other j h).choose_spec
      · exact absurd (Finset.ne_of_mem_erase hj) h
    have hp_inj : Set.InjOn pick (T₀ : Set (Fin (n - 1))) := fun i hi j hj hij ↦ by
      by_contra hne
      exact Set.disjoint_left.mp (hI_disj i j hne) (hp_spec i hi).2 (hij ▸ (hp_spec j hj).2)
    let S₀ := T₀.image pick
    have hS₀_sub : S₀ ⊆ rootsIn (Set.Ioi 0) (monicQLaguerre n δ q) :=
      Finset.image_subset_iff.mpr fun j hj ↦ (hp_spec j hj).1
    have hsdiff_card : (rootsIn (Set.Ioi 0) (monicQLaguerre n δ q) \ S₀).card = 1 := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hS₀_sub, Finset.card_image_of_injOn hp_inj,
        Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_univ, Fintype.card_fin,
        card_rootsIn_Ioi_monicQLaguerre_of_mem_Ioo (by omega) hδ₀ hδ₁ hq₀ hq₁]; omega
    rcases Finset.card_eq_one.mp hsdiff_card with ⟨rStar, hrStar_eq⟩
    have hrStar_mem : rStar ∈ rootsIn (Set.Ioi 0) (monicQLaguerre n δ q) \ S₀ :=
      hrStar_eq ▸ Finset.mem_singleton_self rStar
    have hrStar_in := (Finset.mem_sdiff.mp hrStar_mem).1
    have hrStar_not := (Finset.mem_sdiff.mp hrStar_mem).2
    have hrStar_pos : 0 < rStar := (mem_rootsIn_iff.mp hrStar_in).2
    have hrStar_lt_last : rStar < monicQLaguerreZero n (δ + 2) q ⟨n - 1, by omega⟩ := by
      rcases (mem_roots_monicQLaguerre_iff_of_mem_Ioo hδ₀ hδ₁ hq₀ hq₁).mp
        (mem_rootsIn_iff.mp hrStar_in).1 with ⟨k, rfl⟩
      have h1 := z_mono hδ₀ hδ₁ hq₀ hq₁ (i := k) (j := ⟨n - 1, by omega⟩)
        (show k.val ≤ n - 1 by have := k.isLt; omega)
      have h2 :=
        (monicQLaguerreZero_s1e5 (by omega : 1 ≤ n) hδ₀ hδ₁ hq₀ hq₁).2.2.1 ⟨n - 1, by omega⟩
      have h3 := (monicQLaguerreZero_s3t1e3 (by omega : 1 ≤ n) hδ₀ hq₀ hq₁).2.1 ⟨n - 1, by omega⟩
      linarith
    have hS_union : ∀ r ∈ rootsIn (Set.Ioi 0) (monicQLaguerre n δ q), r = rStar ∨ r ∈ S₀ := by
      intro r hr
      by_cases h0 : r ∈ S₀
      · exact Or.inr h0
      · exact Or.inl (Finset.mem_singleton.mp (hrStar_eq ▸ Finset.mem_sdiff.mpr ⟨hr, h0⟩))
    have hnot_x : ∀ k : Fin n,
        monicQLaguerreZero n (δ + 2) q k ∉ (monicQLaguerre n δ q).roots := fun k hk ↦
      eval_ne_zero_of_isCoprime hcop.symm (eval_monicQLaguerreZero_of_gt_neg_one hα₂ hq₀ hq₁ k)
        ((mem_roots (monicQLaguerre_ne_zero n δ q)).mp hk).eq_zero
    have hnot_I : ∀ j : Fin (n - 1), rStar ∉ I j := fun j hrI ↦ by
      by_cases hjj0 : j = j₀
      · subst hjj0
        have hneg := eval_mul_neg_of_existsUnique_root_mem_Ioo (monic_monicQLaguerre n δ q)
          (splits_monicQLaguerre_of_mem_Ioo n hδ₀ hδ₁ hq₀ hq₁)
          (nodup_roots_monicQLaguerre_of_mem_Ioo n hδ₀ hδ₁ hq₀ hq₁) (hnot_x _) (hnot_x _)
          ⟨rStar, ⟨(mem_rootsIn_iff.mp hrStar_in).1, hrI⟩, fun r ⟨hrr, hrI'⟩ ↦ ?_⟩
        · linarith
        · have hrpos : r ∈ rootsIn (Set.Ioi 0) (monicQLaguerre n δ q) := mem_rootsIn_iff.mpr ⟨hrr,
            (monicQLaguerreZero_pos_of_gt_neg_one hα₂ hq₀ hq₁ _).trans hrI'.1⟩
          rcases hS_union r hrpos with rfl | hrS0
          · rfl
          · rcases Finset.mem_image.mp hrS0 with ⟨k, hk, rfl⟩
            exact False.elim (Set.disjoint_left.mp
              (hI_disj k j₀ (Finset.ne_of_mem_erase hk)) (hp_spec k hk).2 hrI')
      · have hjT : j ∈ T₀ := Finset.mem_erase.mpr ⟨hjj0, Finset.mem_univ j⟩
        have hpos := eval_mul_pos_of_two_roots_in_Ioo (monic_monicQLaguerre n δ q)
          (splits_monicQLaguerre_of_mem_Ioo n hδ₀ hδ₁ hq₀ hq₁)
          (nodup_roots_monicQLaguerre_of_mem_Ioo n hδ₀ hδ₁ hq₀ hq₁) (hnot_x _) (hnot_x _)
          (fun heq ↦ hrStar_not (Finset.mem_image.mpr ⟨j, hjT, by rw [← heq]⟩))
          (mem_rootsIn_iff.mp hrStar_in).1 hrI (mem_rootsIn_iff.mp (hp_spec j hjT).1).1
          (hp_spec j hjT).2 fun r hrr hrI' ↦ by
            have hrpos : r ∈ rootsIn (Set.Ioi 0) (monicQLaguerre n δ q) := mem_rootsIn_iff.mpr ⟨hrr,
              (monicQLaguerreZero_pos_of_gt_neg_one hα₂ hq₀ hq₁ _).trans hrI'.1⟩
            rcases hS_union r hrpos with rfl | hrS0
            · exact Or.inl rfl
            · rcases Finset.mem_image.mp hrS0 with ⟨k, hk, rfl⟩
              by_cases hkj : k = j
              · exact Or.inr (hkj ▸ rfl)
              · exact absurd (hp_spec k hk).2
                  (Set.disjoint_left.mp (hI_disj j k (Ne.symm hkj)) hrI')
        linarith [hneg_other j hjj0]
    refine ⟨rStar, hrStar_in, hrStar_pos, ?_⟩
    by_contra hge; push Not at hge
    have hstep : ∀ k : ℕ, (hk : k < n) →
        monicQLaguerreZero n (δ + 2) q ⟨k, hk⟩ ≤ rStar := fun k ↦ by
      induction k with
      | zero => intro _; exact hge
      | succ m ih =>
        intro hm
        have hlt_m : monicQLaguerreZero n (δ + 2) q ⟨m, by omega⟩ < rStar :=
          lt_of_le_of_ne (ih (by omega)) fun heq ↦ hnot_x ⟨m, by omega⟩
            (heq ▸ (mem_rootsIn_iff.mp hrStar_in).1)
        exact not_lt.mp fun hlt' ↦ hnot_I ⟨m, by omega⟩ ⟨hlt_m, hlt'⟩
    linarith [hstep (n - 1) (by omega)]
  let J : Option (Fin (n - 1)) → Set ℝ
    | none => Set.Ioo (0 : ℝ) (monicQLaguerreZero n (δ + 2) q ⟨0, by omega⟩)
    | some j => I j
  let T : Finset (Option (Fin (n - 1))) := insert none ((Finset.univ.erase j₀).image some)
  have hT_card : T.card = (rootsIn (Set.Ioi 0) (monicQLaguerre n δ q)).card := by
    rw [Finset.card_insert_of_notMem (by simp), Finset.card_image_of_injective _
        (Option.some_injective _), Finset.card_erase_of_mem (Finset.mem_univ j₀),
      Finset.card_univ, Fintype.card_fin,
      card_rootsIn_Ioi_monicQLaguerre_of_mem_Ioo (by omega) hδ₀ hδ₁ hq₀ hq₁]; omega
  have hJ_disj : ∀ o₁ ∈ T, ∀ o₂ ∈ T, o₁ ≠ o₂ → Disjoint (J o₁) (J o₂) := by
    intro o₁ _ o₂ _ hne
    cases o₁ with
    | none =>
      cases o₂ with
      | none => exact absurd rfl hne
      | some k =>
        exact Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
          linarith [hx₁.2, hx₂.1,
            (strictMono_monicQLaguerreZero_of_gt_neg_one n hα₂ hq₀ hq₁).monotone
              (Fin.le_def.mpr (show (⟨0, by omega⟩ : Fin n).val ≤
                (⟨k.val, by omega⟩ : Fin n).val by dsimp; omega))]
    | some k₁ =>
      cases o₂ with
      | none =>
        exact Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
          linarith [hx₁.1, hx₂.2,
            (strictMono_monicQLaguerreZero_of_gt_neg_one n hα₂ hq₀ hq₁).monotone
              (Fin.le_def.mpr (show (⟨0, by omega⟩ : Fin n).val ≤
                (⟨k₁.val, by omega⟩ : Fin n).val by dsimp; omega))]
      | some k₂ => exact hI_disj k₁ k₂ fun h ↦ hne (congrArg some h)
  have hpig := pigeonhole_disjoint_sets hT_card hJ_disj fun o ho ↦ by
    rcases Finset.mem_insert.mp ho with rfl | hsome
    · exact hlow
    · rcases Finset.mem_image.mp hsome with ⟨k, hk, rfl⟩
      exact hroot_other k (Finset.ne_of_mem_erase hk)
  have hJ_disj_all : ∀ o₁ o₂ : Option (Fin (n - 1)), o₁ ≠ o₂ → Disjoint (J o₁) (J o₂) := by
    intro o₁ o₂ hne
    cases o₁ with
    | none =>
      cases o₂ with
      | none => exact absurd rfl hne
      | some k =>
        exact Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
          linarith [hx₁.2, hx₂.1,
            (strictMono_monicQLaguerreZero_of_gt_neg_one n hα₂ hq₀ hq₁).monotone
              (Fin.le_def.mpr (show (⟨0, by omega⟩ : Fin n).val ≤
                (⟨k.val, by omega⟩ : Fin n).val by dsimp; omega))]
    | some k₁ =>
      cases o₂ with
      | none =>
        exact Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
          linarith [hx₁.1, hx₂.2,
            (strictMono_monicQLaguerreZero_of_gt_neg_one n hα₂ hq₀ hq₁).monotone
              (Fin.le_def.mpr (show (⟨0, by omega⟩ : Fin n).val ≤
                (⟨k₁.val, by omega⟩ : Fin n).val by dsimp; omega))]
      | some k₂ => exact hI_disj k₁ k₂ fun h ↦ hne (congrArg some h)
  have huniq_all := existsUnique_insert_of_mem hJ_disj_all (j₀ := some j₀) hj₀
    (fun r hr hrI ↦ by
      rcases hpig.2 r hr with ⟨o, hoT, hro⟩
      have hone : o ≠ some j₀ := by
        rcases Finset.mem_insert.mp hoT with rfl | hsome
        · simp
        · rcases Finset.mem_image.mp hsome with ⟨k, hk, rfl⟩
          exact fun h ↦ Finset.ne_of_mem_erase hk (Option.some.inj h)
      exact Set.disjoint_left.mp (hJ_disj_all o (some j₀) hone) hro hrI)
    (fun o hne ↦ hpig.1 o (by
      cases o with
      | none => exact Finset.mem_insert_self _ _
      | some k => exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem some
          (Finset.mem_erase.mpr ⟨fun h ↦ hne (congrArg some h), Finset.mem_univ k⟩))))
  let b : Fin (n + 1) → ℝ := fun k ↦
    if hk0 : k.val = 0 then 0 else monicQLaguerreZero n (δ + 2) q ⟨k.val - 1, by omega⟩
  have hb_mono : StrictMono b := Fin.strictMono_iff_lt_succ.mpr fun k ↦ by
    by_cases hk0 : k.val = 0
    · simp only [b, Fin.val_castSucc, hk0, ↓reduceDIte, Fin.val_succ, zero_add, Nat.one_ne_zero,
        Nat.sub_self]
      exact monicQLaguerreZero_pos_of_gt_neg_one hα₂ hq₀ hq₁ ⟨0, by omega⟩
    · simp only [b, Fin.val_castSucc, hk0, ↓reduceDIte, Fin.val_succ, Nat.succ_ne_zero,
        Nat.add_sub_cancel]
      exact strictMono_monicQLaguerreZero_of_gt_neg_one n hα₂ hq₀ hq₁
        (Fin.lt_def.mpr (by dsimp; omega))
  have hb_sort : (X * monicQLaguerre n (δ + 2) q).roots.toFinset.sort (· ≤ ·) = List.ofFn b := by
    have hpw : (List.ofFn b).Pairwise (· ≤ ·) :=
      List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦ by
        simp only [List.getElem_ofFn]
        exact (hb_mono (show (⟨i, by simpa using hi⟩ : Fin (n + 1)) <
          ⟨j, by simpa using hj⟩ from hij)).le
    have hperm : ((X * monicQLaguerre n (δ + 2) q).roots.toFinset.sort (· ≤ ·)).Perm
        (List.ofFn b) := by
      refine (List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _)
        (List.nodup_ofFn.mpr hb_mono.injective)).mpr fun x ↦ ?_
      rw [Finset.mem_sort, hgfin, Finset.mem_insert, Multiset.mem_toFinset,
        mem_roots_monicQLaguerre_iff_of_gt_neg_one hα₂ hq₀ hq₁, List.mem_ofFn]
      refine ⟨?_, ?_⟩
      · rintro (rfl | ⟨i, rfl⟩)
        · exact ⟨⟨0, by omega⟩, by simp [b]⟩
        · exact ⟨⟨i.val + 1, by omega⟩, by simp [b]⟩
      · rintro ⟨k, rfl⟩
        by_cases hk0 : k.val = 0
        · exact Or.inl (by simp only [b, hk0, ↓reduceDIte])
        · exact Or.inr ⟨⟨k.val - 1, by omega⟩, by simp only [b, hk0, ↓reduceDIte]⟩
    exact hperm.eq_of_pairwise
      (fun _ _ _ _ h1 h2 ↦ le_antisymm h1 h2) (Finset.pairwise_sort _ _) hpw
  have hcard_eq : (X * monicQLaguerre n (δ + 2) q).roots.toFinset.card =
      ((X - C (qLaguerreParamC n δ q)) * monicQLaguerre n δ q).roots.toFinset.card := by
    rw [hgfin, hffin, Finset.card_insert_of_notMem (by rwa [Multiset.mem_toFinset]),
      Finset.card_insert_of_notMem (by rwa [Multiset.mem_toFinset]),
      card_roots_toFinset_monicQLaguerre_of_gt_neg_one n hα₂ hq₀ hq₁,
      card_roots_toFinset_monicQLaguerre_of_mem_Ioo n hδ₀ hδ₁ hq₀ hq₁]
  have hdisj : Disjoint (X * monicQLaguerre n (δ + 2) q).roots.toFinset
      ((X - C (qLaguerreParamC n δ q)) * monicQLaguerre n δ q).roots.toFinset := by
    refine Finset.disjoint_left.mpr fun r hrg hrf ↦ ?_
    rw [hgfin, Finset.mem_insert, Multiset.mem_toFinset] at hrg
    rw [hffin, Finset.mem_insert, Multiset.mem_toFinset] at hrf
    rcases hrg with rfl | hrx
    · rcases hrf with h0c | hr0
      · linarith
      · exact zero_notMem_roots_monicQLaguerre_of_mem_Ioo n hδ₀ hδ₁ hq₀ hq₁ hr0
    · rcases hrf with rfl | hrz
      · exact hc_not_x hrx
      · exact eval_ne_zero_of_isCoprime hcop
          ((mem_roots (monicQLaguerre_ne_zero n δ q)).mp hrz).eq_zero
          ((mem_roots (monicQLaguerre_ne_zero n (δ + 2) q)).mp hrx).eq_zero
  have hsets : StrictInterlacesSets (X * monicQLaguerre n (δ + 2) q).roots.toFinset
      ((X - C (qLaguerreParamC n δ q)) * monicQLaguerre n δ q).roots.toFinset := by
    rw [strictInterlacesSets_iff_existsUnique_of_card_eq hcard_eq]
    refine ⟨hdisj, fun i hi ↦ ?_⟩
    have hi' : i < n := by rw [hb_sort, List.length_ofFn] at hi; omega
    simp only [hb_sort, List.getElem_ofFn, hffin, Finset.mem_insert, Multiset.mem_toFinset]
    by_cases hi0 : i = 0
    · subst hi0
      simp only [b, ↓reduceDIte, zero_add, Nat.one_ne_zero, Nat.sub_self]
      rcases huniq_all none with ⟨r, ⟨hr, hrI⟩, hruniq⟩
      refine ⟨r, ⟨(Finset.mem_insert.mp hr).imp id fun h ↦ (mem_rootsIn_iff.mp h).1, hrI.1, hrI.2⟩,
        fun y ⟨hy, h1, h2⟩ ↦ hruniq y ⟨Finset.mem_insert.mpr (hy.imp id fun h ↦
          mem_rootsIn_iff.mpr ⟨h, h1⟩), h1, h2⟩⟩
    · simp only [b, hi0, ↓reduceDIte, Nat.succ_ne_zero, Nat.add_sub_cancel]
      have hlo_pos := monicQLaguerreZero_pos_of_gt_neg_one (n := n) hα₂ hq₀ hq₁ ⟨i - 1, by omega⟩
      rcases huniq_all (some ⟨i - 1, by omega⟩) with ⟨r, ⟨hr, hrI⟩, hruniq⟩
      have hrI' : monicQLaguerreZero n (δ + 2) q ⟨i - 1, by omega⟩ < r ∧
          r < monicQLaguerreZero n (δ + 2) q ⟨i, hi'⟩ := by
        simpa only [J, I, Set.mem_Ioo, show i - 1 + 1 = i by omega] using hrI
      refine ⟨r, ⟨(Finset.mem_insert.mp hr).imp id fun h ↦
        (mem_rootsIn_iff.mp h).1, hrI'.1, hrI'.2⟩,
        fun y ⟨hy, h1, h2⟩ ↦ hruniq y ⟨Finset.mem_insert.mpr (hy.imp id fun h ↦
          mem_rootsIn_iff.mpr ⟨h, hlo_pos.trans h1⟩), by
            simpa only [J, I, Set.mem_Ioo, show i - 1 + 1 = i by omega] using
              And.intro h1 h2⟩⟩
  rw [strictInterlaces_iff]
  exact ⟨hf0, hg0, hfsp, hgsp, hfnd, hgnd, StrictInterlacesSets.symm hsets⟩

/-- Theorem 5 (``): for `2 ≤ n`, `-2 < δ < -1`, and `0 < q < 1`, if
`monicQLaguerre n δ q` and `monicQLaguerre n (δ + 2) q` are coprime and
`monicQLaguerreZero n δ q ⟨1, by omega⟩ < qLaguerreParamC n δ q`, then the two polynomials
strictly interlace if `qLaguerreParamC n δ q` avoids every consecutive zero interval of
`monicQLaguerre n (δ + 2) q`, and otherwise
`(X - C (qLaguerreParamC n δ q)) * monicQLaguerre n δ q` strictly interlaces
`X * monicQLaguerre n (δ + 2) q`. -/
theorem monicQLaguerre_s3t2 {n : ℕ} {δ q : ℝ} (hn : 2 ≤ n)
    (hδ₀ : -2 < δ) (hδ₁ : δ < -1) (hq₀ : 0 < q) (hq₁ : q < 1)
    (hcop : IsCoprime (monicQLaguerre n δ q) (monicQLaguerre n (δ + 2) q))
    (hlt : monicQLaguerreZero n δ q ⟨1, by omega⟩ < qLaguerreParamC n δ q) :
    ((∀ (i : Fin n) (hi : i.val + 1 < n),
        qLaguerreParamC n δ q ∉
          Set.Ioo (monicQLaguerreZero n (δ + 2) q i)
            (monicQLaguerreZero n (δ + 2) q ⟨i.val + 1, hi⟩)) →
      StrictInterlaces (monicQLaguerre n δ q) (monicQLaguerre n (δ + 2) q)) ∧
    ((∃ (i : Fin n) (hi : i.val + 1 < n),
        qLaguerreParamC n δ q ∈
          Set.Ioo (monicQLaguerreZero n (δ + 2) q i)
            (monicQLaguerreZero n (δ + 2) q ⟨i.val + 1, hi⟩)) →
      StrictInterlaces ((X - C (qLaguerreParamC n δ q)) * monicQLaguerre n δ q)
        (X * monicQLaguerre n (δ + 2) q)) :=
  ⟨fun hnone ↦ by
      rcases exists_mem_Ioo_paramC_of_lt hn hδ₀ hδ₁ hq₀ hq₁ hcop hlt with ⟨j, hj, hj_mem⟩
      exact absurd hj_mem (hnone j hj),
    fun _ ↦ monicQLaguerre_s3t2_interlace hn hδ₀ hδ₁ hq₀ hq₁ hcop hlt⟩

end Theorem5

end Papers.arxiv_2108_07517
