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
# Common Zeros of Quasi-Orthogonal $q$-Laguerre Polynomials

Formalization of Theorems 8 and 9 (``, ``, `main.tex:506-573`) of
Section 3 (``) of Kar and Gochhayat, "Zeros of quasi-orthogonal $q$-Laguerre
polynomials" (`arXiv:2108.07517v1`). Non-vacuity witnesses and Examples 1–2 (``,
``) are proved in `Papers.arxiv_2108_07517.CommonZeroExamples`. All proofs are under
standard Lean axioms.

## Source correspondence

- `main.tex:506-536` (``): `not_isCoprime_sub_two_iff_eval_recA_eq_zero`,
  `monicQLaguerre_nst1`.
- `main.tex:538-573` (``): `not_isCoprime_shift_two_iff_eval_paramC_eq_zero`,
  `monicQLaguerre_nst2`.
-/

public section

namespace Papers.arxiv_2108_07517

open Polynomial

/-! ### Private combinatorial and polynomial helpers -/

section Helpers

private lemma eval_ne_zero_of_isCoprime {f g : ℝ[X]} (hcop : IsCoprime f g) {r : ℝ}
    (hf : f.eval r = 0) : g.eval r ≠ 0 := fun hg ↦ by
  rcases hcop with ⟨u, v, huv⟩; have h1 := congrArg (eval r) huv; simp [hf, hg] at h1
private lemma z_mono (n : ℕ) {δ q : ℝ} (hδ₀ : -2 < δ) (hδ₁ : δ < -1) (hq₀ : 0 < q) (hq₁ : q < 1)
    {i j : Fin n} (h : i.val ≤ j.val) : monicQLaguerreZero n δ q i ≤ monicQLaguerreZero n δ q j :=
  (strictMono_monicQLaguerreZero_of_mem_Ioo n hδ₀ hδ₁ hq₀ hq₁).monotone h
private lemma sub_mul_sub_pos_of_notMem_Ioo {u v : ℝ} (c : ℝ) (huv : u < v) (hcu : c ≠ u)
    (hcv : c ≠ v) (hnot : c ∉ Set.Ioo u v) : 0 < (u - c) * (v - c) := by
  rcases lt_or_gt_of_ne hcu with h | h
  · exact mul_pos (by linarith) (by linarith)
  · have : v < c := lt_of_le_of_ne (not_lt.mp fun hv ↦ hnot ⟨h, hv⟩) hcv.symm
    exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
private lemma disjoint_Ioo_strictMono {k : ℕ} {r : Fin k → ℝ} (hr : StrictMono r)
    {i j : ℕ} (hi : i + 1 < k) (hj : j + 1 < k) (hne : i ≠ j) :
    Disjoint (Set.Ioo (r ⟨i, by omega⟩) (r ⟨i + 1, hi⟩))
      (Set.Ioo (r ⟨j, by omega⟩) (r ⟨j + 1, hj⟩)) :=
  Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ by
    rcases lt_or_gt_of_ne hne with h | h
    · have := hr.monotone (Fin.mk_le_mk.mpr (by omega) : (⟨i + 1, hi⟩ : Fin k) ≤ ⟨j, by omega⟩)
      linarith [hx₁.2, hx₂.1]
    · have := hr.monotone (Fin.mk_le_mk.mpr (by omega) : (⟨j + 1, hj⟩ : Fin k) ≤ ⟨i, by omega⟩)
      linarith [hx₂.2, hx₁.1]
private lemma card_le_of_disjoint_sets_nonempty {ι : Type*} {S : Finset ℝ} {T : Finset ι}
    {I : ι → Set ℝ} (hdisj : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → Disjoint (I i) (I j))
    (hmem : ∀ i ∈ T, ∃ r ∈ S, r ∈ I i) : T.card ≤ S.card := by
  classical
  let pick : ι → ℝ := fun i ↦ if hi : i ∈ T then (hmem i hi).choose else 0
  have hsp : ∀ i ∈ T, pick i ∈ S ∧ pick i ∈ I i := fun i hi ↦ by
    simp only [pick, hi, ↓reduceDIte]; exact (hmem i hi).choose_spec
  exact Finset.card_le_card_of_injOn pick (fun i hi ↦ (hsp i hi).1) fun i hi j hj hij ↦
    by_contra fun hne ↦ Set.disjoint_left.mp (hdisj i hi j hj hne) (hsp i hi).2
      (hij ▸ (hsp j hj).2)
private lemma pigeonhole_disjoint_sets {ι : Type*} {S : Finset ℝ} {T : Finset ι} {I : ι → Set ℝ}
    (hcard : T.card = S.card) (hdisj : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → Disjoint (I i) (I j))
    (hmem : ∀ i ∈ T, ∃ r ∈ S, r ∈ I i) :
    (∀ i ∈ T, ∃! r, r ∈ S ∧ r ∈ I i) ∧ ∀ r ∈ S, ∃ i ∈ T, r ∈ I i := by
  classical
  let pick : ι → ℝ := fun i ↦ if hi : i ∈ T then (hmem i hi).choose else 0
  have hsp : ∀ i ∈ T, pick i ∈ S ∧ pick i ∈ I i := fun i hi ↦ by
    simp only [pick, hi, ↓reduceDIte]; exact (hmem i hi).choose_spec
  have hinj : Set.InjOn pick T := fun i hi j hj hij ↦ by_contra fun hne ↦
    Set.disjoint_left.mp (hdisj i hi j hj hne) (hsp i hi).2 (hij ▸ (hsp j hj).2)
  have himg : T.image pick = S := Finset.eq_of_subset_of_card_le
    (Finset.image_subset_iff.mpr fun i hi ↦ (hsp i hi).1)
    (by rw [Finset.card_image_of_injOn hinj, hcard])
  refine ⟨fun i hi ↦ ⟨pick i, hsp i hi, fun r ⟨hrS, hrI⟩ ↦ ?_⟩, fun r hrS ↦ ?_⟩
  · rcases Finset.mem_image.mp (himg.symm ▸ hrS) with ⟨j, hj, rfl⟩
    exact by_cases (fun hji : j = i ↦ hji ▸ rfl) fun hji ↦
      absurd (hsp j hj).2 (Set.disjoint_left.mp (hdisj i hi j hj (Ne.symm hji)) hrI)
  · rcases Finset.mem_image.mp (himg.symm ▸ hrS) with ⟨i, hi, rfl⟩; exact ⟨i, hi, (hsp i hi).2⟩
private lemma existsUnique_insert_of_mem {ι : Type*} {S : Finset ℝ} {c : ℝ} {I : ι → Set ℝ}
    {j₀ : ι} (hdisj : ∀ i j, i ≠ j → Disjoint (I i) (I j)) (hc : c ∈ I j₀)
    (hno : ∀ r ∈ S, r ∉ I j₀) (huniq : ∀ j, j ≠ j₀ → ∃! r, r ∈ S ∧ r ∈ I j) :
    ∀ j, ∃! x, x ∈ insert c S ∧ x ∈ I j := fun j ↦ by
  by_cases hjj0 : j = j₀
  · subst hjj0; refine ⟨c, ⟨Finset.mem_insert_self c S, hc⟩, fun x ⟨hx, hxI⟩ ↦ ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | hxS <;> [rfl; exact absurd hxI (hno x hxS)]
  · rcases huniq j hjj0 with ⟨r, ⟨hrS, hrI⟩, hruniq⟩
    refine ⟨r, ⟨Finset.mem_insert_of_mem hrS, hrI⟩, fun x ⟨hx, hxI⟩ ↦ ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | hxS
    · exact absurd hxI (Set.disjoint_right.mp (hdisj j j₀ hjj0) hc)
    · exact hruniq x ⟨hxS, hxI⟩
private lemma eval_mul_pos_of_two_roots_in_Ioo {f : ℝ[X]} {u v r₁ r₂ : ℝ}
    (hf_monic : f.Monic) (hf_splits : f.Splits) (hf_nd : f.roots.Nodup)
    (hu : u ∉ f.roots) (hv : v ∉ f.roots) (hne : r₁ ≠ r₂) (hr₁ : r₁ ∈ f.roots)
    (hr₁I : r₁ ∈ Set.Ioo u v) (hr₂ : r₂ ∈ f.roots) (hr₂I : r₂ ∈ Set.Ioo u v)
    (honly : ∀ r ∈ f.roots, r ∈ Set.Ioo u v → r = r₁ ∨ r = r₂) : 0 < f.eval u * f.eval v := by
  let a := f.roots.toFinset.orderEmbOfFin rfl
  have ha_roots : ∀ x, x ∈ f.roots ↔ ∃ i, a i = x := fun x ↦ by
    rw [← Multiset.mem_toFinset, ← Finset.mem_coe,
      ← Finset.range_orderEmbOfFin f.roots.toFinset rfl, Set.mem_range]
  rcases (ha_roots r₁).mp hr₁ with ⟨i₁, hi₁⟩; rcases (ha_roots r₂).mp hr₂ with ⟨i₂, hi₂⟩
  have hi_ne : i₁ ≠ i₂ := fun h ↦ hne (hi₁ ▸ hi₂ ▸ congrArg a h)
  rw [eval_eq_prod_of_monic_splits_nodup hf_monic hf_splits hf_nd a.strictMono ha_roots u,
    eval_eq_prod_of_monic_splits_nodup hf_monic hf_splits hf_nd a.strictMono ha_roots v,
    ← Finset.prod_mul_distrib, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₁),
    ← Finset.mul_prod_erase (Finset.univ.erase i₁) _
      (Finset.mem_erase.mpr ⟨hi_ne.symm, Finset.mem_univ i₂⟩), ← mul_assoc]
  refine mul_pos (mul_pos_of_neg_of_neg
    (mul_neg_of_neg_of_pos (by linarith [hi₁ ▸ hr₁I.1]) (by linarith [hi₁ ▸ hr₁I.2]))
    (mul_neg_of_neg_of_pos (by linarith [hi₂ ▸ hr₂I.1]) (by linarith [hi₂ ▸ hr₂I.2])))
    (Finset.prod_pos fun i hi ↦ ?_)
  have ⟨hne2, hi'⟩ := Finset.mem_erase.mp hi; have hne1 := (Finset.mem_erase.mp hi').1
  refine sub_mul_sub_pos_of_notMem_Ioo (a i) (hr₁I.1.trans hr₁I.2)
    (fun h ↦ hu (h ▸ (ha_roots _).mpr ⟨i, rfl⟩)) (fun h ↦ hv (h ▸ (ha_roots _).mpr ⟨i, rfl⟩))
    fun hI ↦ ?_
  rcases honly (a i) ((ha_roots _).mpr ⟨i, rfl⟩) hI with h1 | h2
  · exact hne1 (a.injective (h1.trans hi₁.symm))
  · exact hne2 (a.injective (h2.trans hi₂.symm))
private lemma sort_eq_ofFn_of_strictMono {k : ℕ} {A : Finset ℝ} {f : Fin k → ℝ}
    (hf : StrictMono f) (hA : ∀ x, x ∈ A ↔ ∃ i, f i = x) : A.sort (· ≤ ·) = List.ofFn f :=
  ((List.perm_ext_iff_of_nodup (A.sort_nodup (· ≤ ·)) (List.nodup_ofFn.mpr hf.injective)).mpr
    fun x ↦ by rw [Finset.mem_sort, hA, List.mem_ofFn]).eq_of_pairwise
      (fun _ _ _ _ h1 h2 ↦ le_antisymm h1 h2) (A.pairwise_sort (· ≤ ·))
      (List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦ by
        simpa only [List.getElem_ofFn] using hf.monotone (Fin.mk_le_mk.mpr hij.le :
          (⟨i, by simpa using hi⟩ : Fin k) ≤ ⟨j, by simpa using hj⟩))

end Helpers

/-! ### Theorem 8 (``): Non-coprime degree-`2` separation -/

section Theorem8

/-- For `3 ≤ n`, `-2 < δ < -1`, and `0 < q < 1`, `monicQLaguerre n δ q` and
`monicQLaguerre (n - 2) δ q` fail to be coprime if and only if `qLaguerreRecA n δ q` is a zero of
`monicQLaguerre n δ q`. -/
theorem not_isCoprime_sub_two_iff_eval_recA_eq_zero {n : ℕ} {δ q : ℝ} (hn : 3 ≤ n)
    (hδ₀ : -2 < δ) (hδ₁ : δ < -1) (hq₀ : 0 < q) (hq₁ : q < 1) :
    ¬ IsCoprime (monicQLaguerre n δ q) (monicQLaguerre (n - 2) δ q) ↔
      (monicQLaguerre n δ q).eval (qLaguerreRecA n δ q) = 0 := by
  have hb_pos := qLaguerreRecB_pos_of_gt_neg_two hn hδ₀ hq₀ hq₁
  have hcop_succ := isCoprime_monicQLaguerre_succ (n := n - 1) (by omega) hδ₀ hδ₁ hq₀ hq₁
  rw [show n - 1 + 1 = n by omega] at hcop_succ
  have hrec := monicQLaguerre_rec (by omega : 2 ≤ n) δ q
  rw [isCoprime_iff_disjoint_roots_of_splits (monicQLaguerre_ne_zero n δ q)
    (monicQLaguerre_ne_zero (n - 2) δ q) (splits_monicQLaguerre_of_mem_Ioo n hδ₀ hδ₁ hq₀ hq₁)
    (splits_monicQLaguerre_of_mem_Ioo (n - 2) hδ₀ hδ₁ hq₀ hq₁), Finset.not_disjoint_iff]
  constructor
  · rintro ⟨r, hrn, hrm⟩
    rw [Multiset.mem_toFinset, mem_roots (monicQLaguerre_ne_zero n δ q)] at hrn
    rw [Multiset.mem_toFinset, mem_roots (monicQLaguerre_ne_zero (n - 2) δ q)] at hrm
    have hev := congrArg (eval r) hrec
    simp only [eval_sub, eval_mul, eval_X, eval_C, hrn.eq_zero, hrm.eq_zero, mul_zero,
      sub_zero] at hev
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hev.symm).resolve_right
      (eval_ne_zero_of_isCoprime hcop_succ.symm hrn.eq_zero))) ▸ hrn.eq_zero
  · intro heva; have hev := congrArg (eval (qLaguerreRecA n δ q)) hrec
    simp only [eval_sub, eval_mul, eval_X, eval_C, sub_self, zero_mul, zero_sub, heva] at hev
    exact ⟨qLaguerreRecA n δ q,
      Multiset.mem_toFinset.mpr ((mem_roots (monicQLaguerre_ne_zero n δ q)).mpr heva),
      Multiset.mem_toFinset.mpr ((mem_roots (monicQLaguerre_ne_zero (n - 2) δ q)).mpr
        ((mul_eq_zero.mp (by linarith)).resolve_left hb_pos.ne'))⟩

/-- Theorem 8 (``): for `3 ≤ n`, `-2 < δ < -1`, and `0 < q < 1`, if
`monicQLaguerre n δ q` and `monicQLaguerre (n - 2) δ q` are not coprime, then `4 ≤ n`,
`qLaguerreRecA n δ q` is their unique common root, it satisfies `z_{2, n} < a_n < z_{n, n}`, and
the positive zeros of `monicQLaguerre (n - 2) δ q` strictly interlace with the non-common positive
zeros of `monicQLaguerre n δ q`. -/
theorem monicQLaguerre_nst1 {n : ℕ} {δ q : ℝ} (hn : 3 ≤ n)
    (hδ₀ : -2 < δ) (hδ₁ : δ < -1) (hq₀ : 0 < q) (hq₁ : q < 1)
    (hnot : ¬ IsCoprime (monicQLaguerre n δ q) (monicQLaguerre (n - 2) δ q)) :
    4 ≤ n ∧
      (qLaguerreRecA n δ q ∈ (monicQLaguerre n δ q).roots ∧
        qLaguerreRecA n δ q ∈ (monicQLaguerre (n - 2) δ q).roots) ∧
      (∀ r, r ∈ (monicQLaguerre n δ q).roots → r ∈ (monicQLaguerre (n - 2) δ q).roots →
        r = qLaguerreRecA n δ q) ∧
      (monicQLaguerreZero n δ q ⟨1, by omega⟩ < qLaguerreRecA n δ q ∧
        qLaguerreRecA n δ q < monicQLaguerreZero n δ q ⟨n - 1, by omega⟩) ∧
      StrictInterlacesSets (rootsIn (Set.Ioi 0) (monicQLaguerre (n - 2) δ q))
        ((rootsIn (Set.Ioi 0) (monicQLaguerre n δ q)).erase (qLaguerreRecA n δ q)) := by
  have hb_pos := qLaguerreRecB_pos_of_gt_neg_two hn hδ₀ hq₀ hq₁
  have ha_pos := qLaguerreRecA_pos hn hδ₀ hq₀ hq₁
  have hrec := monicQLaguerre_rec (by omega : 2 ≤ n) δ q
  have hcop_succ := isCoprime_monicQLaguerre_succ (n := n - 1) (by omega) hδ₀ hδ₁ hq₀ hq₁
  rw [show n - 1 + 1 = n by omega] at hcop_succ
  have ha_n := (not_isCoprime_sub_two_iff_eval_recA_eq_zero hn hδ₀ hδ₁ hq₀ hq₁).mp hnot
  have ha_m2 : (monicQLaguerre (n - 2) δ q).eval (qLaguerreRecA n δ q) = 0 := by
    have hev := congrArg (eval (qLaguerreRecA n δ q)) hrec
    simp only [eval_sub, eval_mul, eval_X, eval_C, sub_self, zero_mul, zero_sub, ha_n] at hev
    exact (mul_eq_zero.mp (by linarith)).resolve_left hb_pos.ne'
  have ha_mem_n := (mem_roots (monicQLaguerre_ne_zero n δ q)).mpr ha_n
  have ha_mem_m2 := (mem_roots (monicQLaguerre_ne_zero (n - 2) δ q)).mpr ha_m2
  have huniq : ∀ r, r ∈ (monicQLaguerre n δ q).roots →
      r ∈ (monicQLaguerre (n - 2) δ q).roots → r = qLaguerreRecA n δ q := fun r hrn hrm ↦ by
    have hrn0 := ((mem_roots (monicQLaguerre_ne_zero n δ q)).mp hrn).eq_zero
    have hrm0 := ((mem_roots (monicQLaguerre_ne_zero (n - 2) δ q)).mp hrm).eq_zero
    have hev := congrArg (eval r) hrec
    simp only [eval_sub, eval_mul, eval_X, eval_C, hrn0, hrm0, mul_zero, sub_zero] at hev
    exact sub_eq_zero.mp ((mul_eq_zero.mp hev.symm).resolve_right
      (eval_ne_zero_of_isCoprime hcop_succ.symm hrn0))
  have ha_in_B : qLaguerreRecA n δ q ∈ rootsIn (Set.Ioi 0) (monicQLaguerre (n - 2) δ q) :=
    mem_rootsIn_iff.mpr ⟨ha_mem_m2, ha_pos⟩
  have hn4 : 4 ≤ n := by
    have hpos := Finset.card_pos.mpr ⟨_, ha_in_B⟩
    rw [card_rootsIn_Ioi_monicQLaguerre_of_mem_Ioo (by omega) hδ₀ hδ₁ hq₀ hq₁] at hpos; omega
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  simp only [show m + 4 - 2 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega] at *
  set A := qLaguerreRecA (m + 4) δ q; set B := qLaguerreRecB (m + 4) δ q
  set P := monicQLaguerre (m + 4) δ q; set P₁ := monicQLaguerre (m + 3) δ q
  set P₂ := monicQLaguerre (m + 2) δ q; set z := monicQLaguerreZero (m + 4) δ q
  set S_A := (rootsIn (Set.Ioi 0) P).erase A; set S_B := rootsIn (Set.Ioi 0) P₂
  set S_B' := S_B.erase A
  have hS_A_card : S_A.card = m + 2 := by
    rw [Finset.card_erase_of_mem (mem_rootsIn_iff.mpr ⟨ha_mem_n, ha_pos⟩),
      card_rootsIn_Ioi_monicQLaguerre_of_mem_Ioo (by omega) hδ₀ hδ₁ hq₀ hq₁]; omega
  have hS_B_card : S_B.card = m + 1 :=
    card_rootsIn_Ioi_monicQLaguerre_of_mem_Ioo (by omega) hδ₀ hδ₁ hq₀ hq₁
  have hS_B'_card : S_B'.card = m := by rw [Finset.card_erase_of_mem ha_in_B, hS_B_card]; omega
  let z' := S_A.orderEmbOfFin hS_A_card
  have hz'_mem : ∀ x, x ∈ S_A ↔ ∃ i, z' i = x := fun x ↦ by
    rw [← Finset.mem_coe, ← Finset.range_orderEmbOfFin S_A hS_A_card, Set.mem_range]
  have hz'_sort := sort_eq_ofFn_of_strictMono z'.strictMono hz'_mem
  have hz'_idx : ∀ i : Fin (m + 2), ∃ k : Fin (m + 4), 0 < k.val ∧ z k = z' i := fun i ↦ by
    rcases (mem_rootsIn_Ioi_monicQLaguerre_iff (by omega) hδ₀ hδ₁ hq₀ hq₁).mp
      (Finset.mem_erase.mp ((hz'_mem _).mpr ⟨i, rfl⟩)).2 with ⟨j, hj⟩
    exact ⟨⟨j.val + 1, by omega⟩, Nat.succ_pos _, hj⟩
  let I : Fin (m + 1) → Set ℝ := fun i ↦ Set.Ioo (z' ⟨i.val, by omega⟩) (z' ⟨i.val + 1, by omega⟩)
  have hI_disj : ∀ i₁ i₂ : Fin (m + 1), i₁ ≠ i₂ → Disjoint (I i₁) (I i₂) := fun _ _ hne ↦
    disjoint_Ioo_strictMono z'.strictMono (by omega) (by omega) fun h ↦ hne (Fin.ext h)
  have hroot_of_notMem : ∀ i : Fin (m + 1), A ∉ I i → ∃ r ∈ S_B', r ∈ I i := fun i ha_nin ↦ by
    let u := z' ⟨i.val, by omega⟩; let v := z' ⟨i.val + 1, by omega⟩
    rcases hz'_idx ⟨i.val, by omega⟩ with ⟨k₁, hk₁_pos, hk₁⟩
    rcases hz'_idx ⟨i.val + 1, by omega⟩ with ⟨k₂, _, hk₂⟩
    have huv : u < v := z'.strictMono (Fin.mk_lt_mk.mpr (by omega))
    have hk₁₂ : k₁.val < k₂.val := by_contra fun _ ↦ by
      linarith [z_mono (m + 4) hδ₀ hδ₁ hq₀ hq₁ (i := k₂) (j := k₁) (by omega), huv]
    have hk_succ : k₂.val = k₁.val + 1 := by_contra fun _ ↦ by
      let km : Fin (m + 4) := ⟨k₁.val + 1, by omega⟩
      have hz_m := strictMono_monicQLaguerreZero_of_mem_Ioo (m + 4) hδ₀ hδ₁ hq₀ hq₁
      have hz1 : z' ⟨i.val, by omega⟩ < z km := hk₁ ▸ hz_m (Fin.mk_lt_mk.mpr (by omega))
      have hz2 : z km < z' ⟨i.val + 1, by omega⟩ := hk₂ ▸ hz_m (Fin.mk_lt_mk.mpr (by omega))
      by_cases hkm_eq : z km = A
      · exact ha_nin ⟨hkm_eq ▸ hz1, hkm_eq ▸ hz2⟩
      · rcases (hz'_mem _).mp (Finset.mem_erase.mpr ⟨hkm_eq, mem_rootsIn_iff.mpr
          ⟨monicQLaguerreZero_mem_roots_of_mem_Ioo hδ₀ hδ₁ hq₀ hq₁ km,
           monicQLaguerreZero_pos_of_pos_idx hδ₀ hδ₁ hq₀ hq₁ (by dsimp [km]; omega)⟩⟩) with ⟨l, hl⟩
        have h1 := Fin.lt_def.mp (z'.strictMono.lt_iff_lt.mp (hl ▸ hz1))
        have h2 := Fin.lt_def.mp (z'.strictMono.lt_iff_lt.mp (hl ▸ hz2)); dsimp at h1 h2; omega
    have hev_sub := eval_mul_neg_sub_one_at_pos_zeros (m := m + 1) hδ₀ hδ₁ hq₀ hq₁
      ⟨k₁.val - 1, by omega⟩
    rw [show (⟨(⟨k₁.val - 1, by omega⟩ : Fin (m + 2)).val + 1, by omega⟩ : Fin (m + 4)) = k₁
        from Fin.ext (by dsimp; omega),
      show (⟨(⟨k₁.val - 1, by omega⟩ : Fin (m + 2)).val + 2, by omega⟩ : Fin (m + 4)) = k₂
        from Fin.ext (by dsimp; omega)] at hev_sub
    change P₁.eval (z k₁) * P₁.eval (z k₂) < 0 at hev_sub; rw [hk₁, hk₂] at hev_sub
    have hfac := sub_mul_sub_pos_of_notMem_Ioo A huv
      (fun h ↦ (Finset.mem_erase.mp ((hz'_mem _).mpr ⟨⟨i.val, by omega⟩, rfl⟩)).1 h.symm)
      (fun h ↦ (Finset.mem_erase.mp ((hz'_mem _).mpr ⟨⟨i.val + 1, by omega⟩, rfl⟩)).1 h.symm)
      ha_nin
    have heu := congrArg (eval (z k₁)) hrec; have hev := congrArg (eval (z k₂)) hrec
    rw [eval_monicQLaguerreZero_of_mem_Ioo hδ₀ hδ₁ hq₀ hq₁ k₁, hk₁] at heu
    rw [eval_monicQLaguerreZero_of_mem_Ioo hδ₀ hδ₁ hq₀ hq₁ k₂, hk₂] at hev
    simp only [eval_sub, eval_mul, eval_X, eval_C] at heu hev
    have hneg_m2 : P₂.eval u * P₂.eval v < 0 := by
      have hprod : B ^ 2 * (P₂.eval u * P₂.eval v) = (u - A) * (v - A) * (P₁.eval u * P₁.eval v) :=
        by linear_combination (B * P₂.eval v) *
            (by dsimp [u]; linarith : B * P₂.eval u = (u - A) * P₁.eval u) +
          ((u - A) * P₁.eval u) *
            (by dsimp [v]; linarith : B * P₂.eval v = (v - A) * P₁.eval v)
      have hneg := mul_neg_of_pos_of_neg hfac hev_sub; nlinarith [sq_pos_of_pos hb_pos]
    rcases exists_root_mem_Ioo_of_eval_mul_neg huv hneg_m2 with ⟨r, hrI, hrr⟩
    exact ⟨r, Finset.mem_erase.mpr ⟨fun h ↦ ha_nin (h ▸ hrI), mem_rootsIn_iff.mpr ⟨hrr,
      ((show 0 < z k₁ from monicQLaguerreZero_pos_of_pos_idx hδ₀ hδ₁ hq₀ hq₁ hk₁_pos).trans_eq
        hk₁).trans hrI.1⟩⟩, hrI⟩
  have ⟨j₀, hj₀⟩ : ∃ j₀ : Fin (m + 1), A ∈ I j₀ := by_contra fun hall ↦ by
    push Not at hall
    have hle := card_le_of_disjoint_sets_nonempty (S := S_B') (T := Finset.univ) (I := I)
      (fun i _ j _ hne ↦ hI_disj i j hne) (fun i _ ↦ hroot_of_notMem i (hall i))
    rw [Finset.card_univ, Fintype.card_fin, hS_B'_card] at hle; omega
  have hbounds : z ⟨1, by omega⟩ < A ∧ A < z ⟨m + 3, by omega⟩ := by
    rcases hz'_idx ⟨0, by omega⟩ with ⟨k₀, hk₀_pos, hk₀⟩
    rcases hz'_idx ⟨m + 1, by omega⟩ with ⟨k₁, _, hk₁⟩
    have h1 : z ⟨1, by omega⟩ ≤ z' ⟨0, by omega⟩ :=
      hk₀ ▸ z_mono (m + 4) hδ₀ hδ₁ hq₀ hq₁ (i := ⟨1, by omega⟩) (j := k₀) hk₀_pos
    have h2 : z' ⟨m + 1, by omega⟩ ≤ z ⟨m + 3, by omega⟩ :=
      hk₁ ▸ z_mono (m + 4) hδ₀ hδ₁ hq₀ hq₁ (i := k₁) (j := ⟨m + 3, by omega⟩)
        (show k₁.val ≤ m + 3 by have := k₁.isLt; omega)
    exact ⟨h1.trans_lt ((z'.strictMono.monotone (Fin.zero_le _)).trans_lt hj₀.1),
      (hj₀.2.trans_le (z'.strictMono.monotone
        (Fin.mk_le_mk.mpr (by have := j₀.isLt; omega)))).trans_le h2⟩
  have hpig := pigeonhole_disjoint_sets (show (Finset.univ.erase j₀).card = S_B'.card by
      rw [Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_univ, Fintype.card_fin,
        hS_B'_card]; omega)
    (fun i _ j _ hne ↦ hI_disj i j hne) (fun i hi ↦ hroot_of_notMem i fun ha_in ↦
      Set.disjoint_left.mp (hI_disj i j₀ (Finset.ne_of_mem_erase hi)) ha_in hj₀)
  refine ⟨by omega, ⟨ha_mem_n, ha_mem_m2⟩, huniq, hbounds, ?_⟩
  rw [strictInterlacesSets_iff_existsUnique_of_card_succ (by rw [hS_A_card, hS_B_card]),
    show S_B = insert A S_B' from (Finset.insert_erase ha_in_B).symm]
  intro i hi; have hi' : i < m + 1 := by rw [hz'_sort, List.length_ofFn] at hi; omega
  simpa only [hz'_sort, List.getElem_ofFn, I, Set.mem_Ioo] using
    existsUnique_insert_of_mem hI_disj hj₀ (fun r hr hrI ↦ by
      rcases hpig.2 r hr with ⟨k, hkT, hkI⟩
      exact Set.disjoint_left.mp (hI_disj k j₀ (Finset.ne_of_mem_erase hkT)) hkI hrI)
      (fun j hne ↦ hpig.1 j (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j⟩)) ⟨i, hi'⟩

end Theorem8

/-! ### Theorem 9 (``): Non-coprime equal-degree shift-`2` interlacing -/

section Theorem9

private lemma s3t2_prod_rel_pts {n : ℕ} {δ q u v : ℝ} (hq₀ : 0 < q)
    (hu : (monicQLaguerre n (δ + 2) q).eval u = 0)
    (hv : (monicQLaguerre n (δ + 2) q).eval v = 0) :
    (u - qLaguerreParamC n δ q) * (v - qLaguerreParamC n δ q) *
      ((monicQLaguerre n (δ + 1) q).eval u * (monicQLaguerre n (δ + 1) q).eval v) =
    ((1 - q ^ (δ + (n : ℝ) + 1)) / q ^ (δ + 2 * (n : ℝ) + 1)) ^ 2 *
      ((monicQLaguerre n δ q).eval u * (monicQLaguerre n δ q).eval v) := by
  have he1 := congrArg (eval u) (monicQLaguerre_contiguous_s3t1e1 n δ hq₀)
  have he2 := congrArg (eval v) (monicQLaguerre_contiguous_s3t1e1 n δ hq₀)
  simp only [eval_sub, eval_mul, eval_X, eval_C, hu, hv, mul_zero] at he1 he2
  let K := (1 - q ^ (δ + (n : ℝ) + 1)) / q ^ (δ + 2 * (n : ℝ) + 1)
  linear_combination ((v - qLaguerreParamC n δ q) * (monicQLaguerre n (δ + 1) q).eval v) *
    (by dsimp [K]; linarith : (u - qLaguerreParamC n δ q) * (monicQLaguerre n (δ + 1) q).eval u =
      K * (monicQLaguerre n δ q).eval u) + (K * (monicQLaguerre n δ q).eval u) *
    (by dsimp [K]; linarith : (v - qLaguerreParamC n δ q) * (monicQLaguerre n (δ + 1) q).eval v =
      K * (monicQLaguerre n δ q).eval v)
private lemma s3t2_eval_neg_consec {n : ℕ} {δ q : ℝ} (hδ₀ : -2 < δ) (hq₀ : 0 < q) (hq₁ : q < 1)
    {j₀ j : Fin n} (hj₀ : monicQLaguerreZero n (δ + 2) q j₀ = qLaguerreParamC n δ q)
    (hj : j.val + 1 < n) (hj1 : j.val ≠ j₀.val) (hj2 : j.val + 1 ≠ j₀.val) :
    (monicQLaguerre n δ q).eval (monicQLaguerreZero n (δ + 2) q j) *
      (monicQLaguerre n δ q).eval (monicQLaguerreZero n (δ + 2) q ⟨j.val + 1, hj⟩) < 0 := by
  have hα₂ : -1 < δ + 2 := by linarith
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by have := j.isLt; omega)
  have hK_pos : 0 < (1 - q ^ (δ + (n : ℝ) + 1)) / q ^ (δ + 2 * (n : ℝ) + 1) :=
    div_pos (sub_pos.mpr (Real.rpow_lt_one hq₀.le hq₁ (by linarith))) (Real.rpow_pos_of_pos hq₀ _)
  have hx_m := strictMono_monicQLaguerreZero_of_gt_neg_one n hα₂ hq₀ hq₁
  have hfac := sub_mul_sub_pos_of_notMem_Ioo (qLaguerreParamC n δ q)
    (hx_m (Fin.lt_def.mpr (by dsimp; omega) : j < ⟨j.val + 1, hj⟩))
    (hj₀ ▸ fun h ↦ hj1 (congrArg Fin.val (hx_m.injective h.symm)))
    (hj₀ ▸ fun h ↦ hj2 (congrArg Fin.val (hx_m.injective h.symm))) fun hI ↦ by
      rw [← hj₀] at hI
      have hl := Fin.lt_def.mp (hx_m.lt_iff_lt.mp hI.1)
      have hr := Fin.lt_def.mp (hx_m.lt_iff_lt.mp hI.2); dsimp at hl hr; omega
  nlinarith [sq_pos_of_pos hK_pos, s3t2_prod_rel_pts hq₀
    (eval_monicQLaguerreZero_of_gt_neg_one hα₂ hq₀ hq₁ j)
    (eval_monicQLaguerreZero_of_gt_neg_one hα₂ hq₀ hq₁ ⟨j.val + 1, hj⟩),
    mul_neg_of_pos_of_neg hfac
      (eval_mul_neg_shift_one_at_shift_two_zeros (n := n) hδ₀ hq₀ hq₁ j hj)]

/-- For `2 ≤ n`, `-2 < δ < -1`, and `0 < q < 1`, `monicQLaguerre n δ q` and
`monicQLaguerre n (δ + 2) q` fail to be coprime if and only if `qLaguerreParamC n δ q` is a zero
of `monicQLaguerre n δ q`. -/
theorem not_isCoprime_shift_two_iff_eval_paramC_eq_zero {n : ℕ} {δ q : ℝ} (hn : 2 ≤ n)
    (hδ₀ : -2 < δ) (hδ₁ : δ < -1) (hq₀ : 0 < q) (hq₁ : q < 1) :
    ¬ IsCoprime (monicQLaguerre n δ q) (monicQLaguerre n (δ + 2) q) ↔
      (monicQLaguerre n δ q).eval (qLaguerreParamC n δ q) = 0 := by
  rw [isCoprime_iff_disjoint_roots_of_splits (monicQLaguerre_ne_zero n δ q)
    (monicQLaguerre_ne_zero n (δ + 2) q) (splits_monicQLaguerre_of_mem_Ioo n hδ₀ hδ₁ hq₀ hq₁)
    (splits_monicQLaguerre_of_gt_neg_one n (by linarith) hq₀ hq₁), Finset.not_disjoint_iff]
  constructor
  · rintro ⟨r, hr1, hr2⟩; rw [Multiset.mem_toFinset] at hr1 hr2
    rw [← existsUnique_common_zero_candidate hδ₀ hδ₁ hq₀ hq₁ hr1 hr2]
    exact ((mem_roots (monicQLaguerre_ne_zero n δ q)).mp hr1).eq_zero
  · intro hevc; have hc1 := (mem_roots (monicQLaguerre_ne_zero n δ q)).mpr hevc
    exact ⟨qLaguerreParamC n δ q, Multiset.mem_toFinset.mpr hc1,
      Multiset.mem_toFinset.mpr ((paramC_mem_roots_iff hn hδ₀ hδ₁ hq₀ hq₁).mp hc1)⟩

/-- Theorem 9 (``): for `2 ≤ n`, `-2 < δ < -1`, and `0 < q < 1`, if
`monicQLaguerre n δ q` and `monicQLaguerre n (δ + 2) q` are not coprime and
`z_{2, n} < c_n`, then `3 ≤ n`, `c_n` is their unique common root, `x_{1, n} < c_n < x_{n, n}`,
`z_{2, n} < x_{1, n}`, and the positive zeros of `monicQLaguerre n δ q` strictly interlace with
the non-common zeros of `monicQLaguerre n (δ + 2) q`. -/
theorem monicQLaguerre_nst2 {n : ℕ} {δ q : ℝ} (hn : 2 ≤ n)
    (hδ₀ : -2 < δ) (hδ₁ : δ < -1) (hq₀ : 0 < q) (hq₁ : q < 1)
    (hnot : ¬ IsCoprime (monicQLaguerre n δ q) (monicQLaguerre n (δ + 2) q))
    (hlt : monicQLaguerreZero n δ q ⟨1, by omega⟩ < qLaguerreParamC n δ q) :
    3 ≤ n ∧
      (qLaguerreParamC n δ q ∈ (monicQLaguerre n δ q).roots ∧
        qLaguerreParamC n δ q ∈ (monicQLaguerre n (δ + 2) q).roots) ∧
      (∀ r, r ∈ (monicQLaguerre n δ q).roots →
        r ∈ (monicQLaguerre n (δ + 2) q).roots → r = qLaguerreParamC n δ q) ∧
      (monicQLaguerreZero n (δ + 2) q ⟨0, by omega⟩ < qLaguerreParamC n δ q ∧
        qLaguerreParamC n δ q < monicQLaguerreZero n (δ + 2) q ⟨n - 1, by omega⟩) ∧
      monicQLaguerreZero n δ q ⟨1, by omega⟩ < monicQLaguerreZero n (δ + 2) q ⟨0, by omega⟩ ∧
      StrictInterlacesSets (rootsIn (Set.Ioi 0) (monicQLaguerre n δ q))
        ((rootsIn (Set.Ioi 0) (monicQLaguerre n (δ + 2) q)).erase (qLaguerreParamC n δ q)) := by
  have ⟨hα₁, hα₂⟩ : -1 < δ + 1 ∧ -1 < δ + 2 := ⟨by linarith, by linarith⟩
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hc_pos := qLaguerreParamC_pos n hδ₁ hq₀ hq₁
  have hK_pos : 0 < (1 - q ^ (δ + (n : ℝ) + 1)) / q ^ (δ + 2 * (n : ℝ) + 1) :=
    div_pos (sub_pos.mpr (Real.rpow_lt_one hq₀.le hq₁ (by linarith))) (Real.rpow_pos_of_pos hq₀ _)
  have hc_mem_z := (mem_roots (monicQLaguerre_ne_zero n δ q)).mpr
    ((not_isCoprime_shift_two_iff_eval_paramC_eq_zero hn hδ₀ hδ₁ hq₀ hq₁).mp hnot)
  have hc_mem_x := (paramC_mem_roots_iff hn hδ₀ hδ₁ hq₀ hq₁).mp hc_mem_z
  have huniq : ∀ r, r ∈ (monicQLaguerre n δ q).roots →
      r ∈ (monicQLaguerre n (δ + 2) q).roots → r = qLaguerreParamC n δ q :=
    fun _ hr1 hr2 ↦ existsUnique_common_zero_candidate hδ₀ hδ₁ hq₀ hq₁ hr1 hr2
  rcases (mem_rootsIn_Ioi_monicQLaguerre_iff (by omega) hδ₀ hδ₁ hq₀ hq₁).mp
    (mem_rootsIn_iff.mpr ⟨hc_mem_z, hc_pos⟩) with ⟨k_c, hk_c⟩
  have hk_c_gt : 0 < k_c.val := by_contra fun _ ↦ by
    rw [show (⟨k_c.val + 1, by omega⟩ : Fin n) = ⟨1, by omega⟩ from Fin.ext (by dsimp; omega)]
      at hk_c; linarith
  have hn3 : 3 ≤ n := by have := k_c.isLt; omega
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  simp only [show m + 3 - 1 = m + 2 by omega] at *
  set c := qLaguerreParamC (m + 3) δ q; set P := monicQLaguerre (m + 3) δ q
  set P₁ := monicQLaguerre (m + 3) (δ + 1) q; set P₂ := monicQLaguerre (m + 3) (δ + 2) q
  set z := monicQLaguerreZero (m + 3) δ q; set x := monicQLaguerreZero (m + 3) (δ + 2) q
  set y := monicQLaguerreZero (m + 3) (δ + 1) q; set S_z := rootsIn (Set.Ioi 0) P
  set S_x' := (rootsIn (Set.Ioi 0) P₂).erase c
  have hx_m := strictMono_monicQLaguerreZero_of_gt_neg_one (m + 3) hα₂ hq₀ hq₁
  have hy_m := strictMono_monicQLaguerreZero_of_gt_neg_one (m + 3) hα₁ hq₀ hq₁
  rcases (mem_roots_monicQLaguerre_iff_of_gt_neg_one hα₂ hq₀ hq₁).mp hc_mem_x with ⟨j₀, hj₀⟩
  have hz_lt_xm : ∀ k : Fin (m + 3), z k < x ⟨m + 2, by omega⟩ := fun k ↦
    ((z_mono (m + 3) hδ₀ hδ₁ hq₀ hq₁ (i := k) (j := ⟨m + 2, by omega⟩)
      (by dsimp; have := k.isLt; omega)).trans_lt
      ((monicQLaguerreZero_s1e5 (by omega : 1 ≤ m + 3) hδ₀ hδ₁ hq₀ hq₁).2.2.1
        ⟨m + 2, by omega⟩)).trans
      ((monicQLaguerreZero_s3t1e3 (by omega : 1 ≤ m + 3) hδ₀ hq₀ hq₁).2.1 ⟨m + 2, by omega⟩)
  have hj₀_lt : j₀.val < m + 2 := Fin.lt_def.mp (hx_m.lt_iff_lt.mp
    (by linarith [hz_lt_xm ⟨k_c.val + 1, by omega⟩, hk_c, hj₀] : x j₀ < x ⟨m + 2, by omega⟩))
  have hS_z_card : S_z.card = m + 2 :=
    card_rootsIn_Ioi_monicQLaguerre_of_mem_Ioo (by omega) hδ₀ hδ₁ hq₀ hq₁
  have hj₀_pos : 0 < j₀.val := by_contra fun _ ↦ by
    have hxc : x ⟨0, by omega⟩ = c :=
      (congrArg x (Fin.ext (by dsimp; omega) : ⟨0, _⟩ = j₀)).trans hj₀
    let S_hi := S_z.filter (x ⟨0, by omega⟩ < ·)
    have hcard_hi : S_hi.card ≤ m := by
      have hle := Finset.card_le_card (show S_hi ⊆ (S_z.erase c).erase (z ⟨1, by omega⟩) from
        fun _ hr ↦ have ⟨hrz, hrgt⟩ := Finset.mem_filter.mp hr
          Finset.mem_erase.mpr ⟨fun h ↦ by subst h; linarith,
            Finset.mem_erase.mpr ⟨fun h ↦ by subst h; linarith, hrz⟩⟩)
      rw [Finset.card_erase_of_mem
          (Finset.mem_erase.mpr ⟨hlt.ne, (mem_rootsIn_Ioi_monicQLaguerre_iff
            (by omega) hδ₀ hδ₁ hq₀ hq₁).mpr ⟨⟨0, by omega⟩, rfl⟩⟩),
        Finset.card_erase_of_mem (mem_rootsIn_iff.mpr ⟨hc_mem_z, hc_pos⟩), hS_z_card] at hle; omega
    have hle := card_le_of_disjoint_sets_nonempty (S := S_hi) (T := Finset.univ)
      (I := fun i : Fin (m + 1) ↦ Set.Ioo (x ⟨i.val + 1, by omega⟩) (x ⟨i.val + 2, by omega⟩))
      (fun _ _ _ _ hne ↦ disjoint_Ioo_strictMono hx_m (by omega) (by omega)
        fun h ↦ hne (Fin.ext (by omega))) fun i _ ↦ by
        rcases exists_root_mem_Ioo_of_eval_mul_neg (hx_m (Fin.mk_lt_mk.mpr (by omega) :
          (⟨i.val + 1, by omega⟩ : Fin (m + 3)) < ⟨i.val + 2, by omega⟩))
          (s3t2_eval_neg_consec hδ₀ hq₀ hq₁ hj₀ (j := ⟨i.val + 1, by omega⟩)
            (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)) with ⟨r, hrI, hrr⟩
        have hx0_lt : x ⟨0, by omega⟩ < r := (hx_m (Fin.mk_lt_mk.mpr (by omega))).trans hrI.1
        exact ⟨r, Finset.mem_filter.mpr ⟨mem_rootsIn_iff.mpr ⟨hrr,
          (monicQLaguerreZero_pos_of_gt_neg_one hα₂ hq₀ hq₁ ⟨0, by omega⟩).trans hx0_lt⟩,
          hx0_lt⟩, hrI⟩
    rw [Finset.card_univ, Fintype.card_fin] at hle; omega
  have hS_x'_eq : S_x' = P₂.roots.toFinset.erase c := by
    rw [show S_x' = (rootsIn (Set.Ioi 0) P₂).erase c from rfl,
      rootsIn_Ioi_monicQLaguerre_of_gt_neg_one (m + 3) hα₂ hq₀ hq₁]
  have hS_x'_card : S_x'.card = m + 2 := by
    rw [hS_x'_eq, Finset.card_erase_of_mem (Multiset.mem_toFinset.mpr hc_mem_x),
      card_roots_toFinset_monicQLaguerre_of_gt_neg_one (m + 3) hα₂ hq₀ hq₁]; omega
  let x' : Fin (m + 2) → ℝ :=
    fun k ↦ if k.val < j₀.val then x ⟨k.val, by omega⟩ else x ⟨k.val + 1, by omega⟩
  have hx'_m : StrictMono x' := Fin.strictMono_iff_lt_succ.mpr fun k ↦ by
    dsimp only [x']; simp only [Fin.val_castSucc, Fin.val_succ]
    split_ifs <;> exact hx_m (Fin.mk_lt_mk.mpr (by omega))
  have hx'_mem : ∀ r, r ∈ S_x' ↔ ∃ k, x' k = r := fun r ↦ by
    rw [hS_x'_eq, Finset.mem_erase, Multiset.mem_toFinset,
      mem_roots_monicQLaguerre_iff_of_gt_neg_one hα₂ hq₀ hq₁, ← hj₀]
    constructor
    · rintro ⟨hne, ⟨k, rfl⟩⟩; have hkj : k ≠ j₀ := fun h ↦ hne (congrArg x h)
      by_cases hk : k.val < j₀.val
      · exact ⟨⟨k.val, by omega⟩, by dsimp only [x']; simp only [hk, ↓reduceIte]; rfl⟩
      · exact ⟨⟨k.val - 1, by omega⟩, by
          have := Fin.val_ne_of_ne hkj; dsimp only [x']
          simp only [show ¬ k.val - 1 < j₀.val by omega, ↓reduceIte]; congr 1; ext; dsimp; omega⟩
    · rintro ⟨k, rfl⟩
      refine ⟨fun h ↦ ?_, by dsimp only [x']; split_ifs <;> exact ⟨_, rfl⟩⟩
      dsimp only [x'] at h
      split_ifs at h <;> have := congrArg Fin.val (hx_m.injective h) <;> dsimp at this <;> omega
  have hx'_sort := sort_eq_ofFn_of_strictMono hx'_m hx'_mem
  have hx'_eval_neg : ∀ i : Fin (m + 1),
      P.eval (x' ⟨i.val, by omega⟩) * P.eval (x' ⟨i.val + 1, by omega⟩) < 0 := fun i ↦ by
    by_cases h1 : i.val + 1 < j₀.val
    · dsimp only [x']; simp only [show i.val < j₀.val by omega, h1, ↓reduceIte]
      exact s3t2_eval_neg_consec hδ₀ hq₀ hq₁ hj₀ (j := ⟨i.val, by omega⟩)
        (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
    · by_cases h2 : i.val < j₀.val
      · rw [show x' ⟨i.val, by omega⟩ = x ⟨j₀.val - 1, by omega⟩ by
            dsimp only [x']; simp only [h2, ↓reduceIte]; congr 1; ext; dsimp; omega,
          show x' ⟨i.val + 1, by omega⟩ = x ⟨j₀.val + 1, by omega⟩ by
            dsimp only [x']; simp only [h1, ↓reduceIte]; congr 1; ext; dsimp; omega]
        rcases monicQLaguerreZero_s3t1e3 (by omega : 1 ≤ m + 3) hδ₀ hq₀ hq₁ with ⟨_, hyx, hxy⟩
        have hnot_y : ∀ k : Fin (m + 3), x k ∉ P₁.roots := fun k hk ↦
          eval_ne_zero_of_isCoprime (StrictInterlaces.isCoprime
            (monicQLaguerre_strictInterlaces_shift_one_two (m + 3) hδ₀ hq₀ hq₁)).symm
            (eval_monicQLaguerreZero_of_gt_neg_one hα₂ hq₀ hq₁ k)
            ((mem_roots (monicQLaguerre_ne_zero (m + 3) (δ + 1) q)).mp hk).eq_zero
        have hlt1 := hxy ⟨j₀.val - 1, by omega⟩ (by dsimp; omega)
        rw [show (⟨(⟨j₀.val - 1, by omega⟩ : Fin (m + 3)).val + 1, by dsimp; omega⟩ :
          Fin (m + 3)) = j₀ from Fin.ext (by dsimp; omega)] at hlt1
        have hy_pos : 0 < P₁.eval (x ⟨j₀.val - 1, by omega⟩) *
            P₁.eval (x ⟨j₀.val + 1, by omega⟩) := by
          refine eval_mul_pos_of_two_roots_in_Ioo (monic_monicQLaguerre (m + 3) (δ + 1) q)
            (splits_monicQLaguerre_of_gt_neg_one (m + 3) hα₁ hq₀ hq₁)
            (nodup_roots_monicQLaguerre_of_gt_neg_one (m + 3) hα₁ hq₀ hq₁) (hnot_y _) (hnot_y _)
            (fun h ↦ by have := congrArg Fin.val (hy_m.injective h); dsimp at this; omega)
            (monicQLaguerreZero_mem_roots_of_gt_neg_one hα₁ hq₀ hq₁ j₀)
            ⟨hlt1, (hyx j₀).trans (hx_m (Fin.mk_lt_mk.mpr (by omega)))⟩
            (monicQLaguerreZero_mem_roots_of_gt_neg_one hα₁ hq₀ hq₁ ⟨j₀.val + 1, by omega⟩)
            ⟨(hx_m (Fin.mk_lt_mk.mpr (by omega))).trans (hxy j₀ (by omega)),
              hyx ⟨j₀.val + 1, by omega⟩⟩ fun r hr hrI ↦ ?_
          rcases (mem_roots_monicQLaguerre_iff_of_gt_neg_one hα₁ hq₀ hq₁).mp hr with ⟨k, rfl⟩
          by_cases hkl : k.val < j₀.val
          · have := hy_m.monotone (Fin.mk_le_mk.mpr (by omega) : k ≤ ⟨j₀.val - 1, by omega⟩)
            linarith [hyx ⟨j₀.val - 1, by omega⟩, hrI.1]
          · by_cases hkg : j₀.val + 1 < k.val
            · have := hy_m.monotone (Fin.mk_le_mk.mpr (by omega) : ⟨j₀.val + 2, by omega⟩ ≤ k)
              linarith [hxy ⟨j₀.val + 1, by omega⟩ (by dsimp; omega), hrI.2]
            · exact if hke : k.val = j₀.val then Or.inl (congrArg y (Fin.ext hke))
              else Or.inr (congrArg y (Fin.ext (by dsimp; omega)))
        have hneg : (x ⟨j₀.val - 1, by omega⟩ - c) * (x ⟨j₀.val + 1, by omega⟩ - c) *
            (P₁.eval (x ⟨j₀.val - 1, by omega⟩) * P₁.eval (x ⟨j₀.val + 1, by omega⟩)) < 0 := by
          rw [← hj₀]
          exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
            (sub_neg.mpr (hx_m (Fin.mk_lt_mk.mpr (by omega))))
            (sub_pos.mpr (hx_m (Fin.mk_lt_mk.mpr (by omega))))) hy_pos
        nlinarith [sq_pos_of_pos hK_pos, s3t2_prod_rel_pts (n := m + 3) hq₀
          (eval_monicQLaguerreZero_of_gt_neg_one hα₂ hq₀ hq₁ ⟨j₀.val - 1, by omega⟩)
          (eval_monicQLaguerreZero_of_gt_neg_one hα₂ hq₀ hq₁ ⟨j₀.val + 1, by omega⟩)]
      · dsimp only [x']; simp only [h2, h1, ↓reduceIte]
        exact s3t2_eval_neg_consec hδ₀ hq₀ hq₁ hj₀ (j := ⟨i.val + 1, by omega⟩)
          (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
  let I : Fin (m + 1) → Set ℝ := fun i ↦ Set.Ioo (x' ⟨i.val, by omega⟩) (x' ⟨i.val + 1, by omega⟩)
  have hI_disj : ∀ i₁ i₂ : Fin (m + 1), i₁ ≠ i₂ → Disjoint (I i₁) (I i₂) := fun _ _ hne ↦
    disjoint_Ioo_strictMono hx'_m (by omega) (by omega) fun h ↦ hne (Fin.ext h)
  have hx'_pos : ∀ k : Fin (m + 2), 0 < x' k := fun k ↦ by
    dsimp only [x']; split_ifs <;> exact monicQLaguerreZero_pos_of_gt_neg_one hα₂ hq₀ hq₁ _
  have hroot_in : ∀ i : Fin (m + 1), ∃ r ∈ S_z, r ∈ I i := fun i ↦ by
    rcases exists_root_mem_Ioo_of_eval_mul_neg (hx'_m (Fin.mk_lt_mk.mpr (by omega) :
      (⟨i.val, by omega⟩ : Fin (m + 2)) < ⟨i.val + 1, by omega⟩)) (hx'_eval_neg i) with
      ⟨r, hrI, hrr⟩
    exact ⟨r, mem_rootsIn_iff.mpr ⟨hrr, (hx'_pos _).trans hrI.1⟩, hrI⟩
  classical
  let pick : Fin (m + 1) → ℝ := fun i ↦ (hroot_in i).choose
  have hp_spec : ∀ i, pick i ∈ S_z ∧ pick i ∈ I i := fun i ↦ (hroot_in i).choose_spec
  have hp_inj : Function.Injective pick := fun i₁ i₂ hij ↦ by_contra fun hne ↦
    Set.disjoint_left.mp (hI_disj i₁ i₂ hne) (hp_spec i₁).2 (hij ▸ (hp_spec i₂).2)
  let S₀ : Finset ℝ := Finset.univ.image pick
  rcases Finset.card_eq_one.mp (show (S_z \ S₀).card = 1 by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr
      (Finset.image_subset_iff.mpr fun i _ ↦ (hp_spec i).1),
      Finset.card_image_of_injective _ hp_inj, Finset.card_fin, hS_z_card]; omega) with
    ⟨rStar, hrStar_eq⟩
  have ⟨hrStar_in, hrStar_not⟩ := Finset.mem_sdiff.mp (hrStar_eq ▸ Finset.mem_singleton_self rStar)
  have hS_union : ∀ r ∈ S_z, r = rStar ∨ r ∈ S₀ := fun r hr ↦ by_cases (fun h0 : r ∈ S₀ ↦ Or.inr h0)
    fun h0 ↦ Or.inl (Finset.mem_singleton.mp (hrStar_eq ▸ Finset.mem_sdiff.mpr ⟨hr, h0⟩))
  have hpick_uniq : ∀ i : Fin (m + 1), ∀ r ∈ S_z, r ∈ I i → r = rStar ∨ r = pick i :=
    fun i r hr hrI' ↦ by
      rcases hS_union r hr with rfl | hrS0
      · exact Or.inl rfl
      · rcases Finset.mem_image.mp hrS0 with ⟨j, _, rfl⟩
        exact by_cases (fun hji : j = i ↦ Or.inr (hji ▸ rfl)) fun hji ↦
          absurd (hp_spec j).2 (Set.disjoint_left.mp (hI_disj i j (Ne.symm hji)) hrI')
  have hdisj_zx : Disjoint S_z S_x' := Finset.disjoint_left.mpr fun r hrz hrx ↦
    have hrx' := Finset.mem_erase.mp hrx
    hrx'.1 (huniq r (mem_rootsIn_iff.mp hrz).1 (mem_rootsIn_iff.mp hrx'.2).1)
  have hnot_x' : ∀ k : Fin (m + 2), x' k ∉ P.roots := fun k hk ↦ by
    have h1 : x' k ∈ S_x' := (hx'_mem _).mpr ⟨k, rfl⟩
    exact Finset.disjoint_left.mp hdisj_zx
      (mem_rootsIn_iff.mpr ⟨hk, (mem_rootsIn_iff.mp (Finset.mem_erase.mp h1).2).2⟩) h1
  have hrStar_not_I : ∀ i : Fin (m + 1), rStar ∉ I i := fun i hrI ↦ by
    have hpos := eval_mul_pos_of_two_roots_in_Ioo (monic_monicQLaguerre (m + 3) δ q)
      (splits_monicQLaguerre_of_mem_Ioo (m + 3) hδ₀ hδ₁ hq₀ hq₁)
      (nodup_roots_monicQLaguerre_of_mem_Ioo (m + 3) hδ₀ hδ₁ hq₀ hq₁)
      (hnot_x' ⟨i.val, by omega⟩) (hnot_x' ⟨i.val + 1, by omega⟩)
      (fun heq ↦ hrStar_not (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, heq.symm⟩))
      (mem_rootsIn_iff.mp hrStar_in).1 hrI (mem_rootsIn_iff.mp (hp_spec i).1).1 (hp_spec i).2
      fun r hrr hrI' ↦ hpick_uniq i r (mem_rootsIn_iff.mpr ⟨hrr, (hx'_pos _).trans hrI'.1⟩) hrI'
    linarith [hx'_eval_neg i]
  have hx0_eq : x' ⟨0, by omega⟩ = x ⟨0, by omega⟩ := by dsimp only [x']; simp [hj₀_pos]
  rcases (mem_rootsIn_Ioi_monicQLaguerre_iff (by omega) hδ₀ hδ₁ hq₀ hq₁).mp hrStar_in with
    ⟨k_star, hk_star⟩
  have hrStar_lt_x0 : rStar < x ⟨0, by omega⟩ := by
    rw [← hx0_eq]; by_contra hge; push Not at hge
    have hstep : ∀ k : ℕ, (hk : k < m + 2) → x' ⟨k, hk⟩ ≤ rStar := fun k ↦ by
      induction k with
      | zero => intro _; exact hge
      | succ j ih =>
        intro _; have hlt_j : x' ⟨j, by omega⟩ < rStar := lt_of_le_of_ne (ih (by omega))
          fun heq ↦ hnot_x' ⟨j, by omega⟩ (heq ▸ (mem_rootsIn_iff.mp hrStar_in).1)
        exact not_lt.mp fun hlt' ↦ hrStar_not_I ⟨j, by omega⟩ ⟨hlt_j, hlt'⟩
    have hx_eq : x' ⟨m + 1, by omega⟩ = x ⟨m + 2, by omega⟩ := by
      dsimp only [x']; simp [show ¬ m + 1 < j₀.val by omega]
    have hlt_top : rStar < x' ⟨m + 1, by omega⟩ :=
      hk_star ▸ hx_eq.symm ▸ hz_lt_xm ⟨k_star.val + 1, by omega⟩
    linarith [hstep (m + 1) (by omega)]
  have hz1_le_rStar : z ⟨1, by omega⟩ ≤ rStar := hk_star ▸ z_mono (m + 3) hδ₀ hδ₁ hq₀ hq₁
    (i := ⟨1, by omega⟩) (j := ⟨k_star.val + 1, by omega⟩) (Nat.succ_le_succ (Nat.zero_le _))
  refine ⟨by omega, ⟨hc_mem_z, hc_mem_x⟩, huniq,
    hj₀ ▸ ⟨hx_m (Fin.lt_def.mpr hj₀_pos), hx_m (Fin.lt_def.mpr hj₀_lt)⟩,
    hz1_le_rStar.trans_lt hrStar_lt_x0, StrictInterlacesSets.symm ?_⟩
  rw [strictInterlacesSets_iff_existsUnique_of_card_eq (by rw [hS_x'_card, hS_z_card])]
  refine ⟨hdisj_zx.symm, fun i hi ↦ ?_⟩
  have hi' : i < m + 1 := by rw [hx'_sort, List.length_ofFn] at hi; omega
  simp only [hx'_sort, List.getElem_ofFn]
  refine ⟨pick ⟨i, hi'⟩, ⟨(hp_spec ⟨i, hi'⟩).1, (hp_spec ⟨i, hi'⟩).2⟩, fun r ⟨hr_in, hrI⟩ ↦ ?_⟩
  rcases hpick_uniq ⟨i, hi'⟩ r hr_in hrI with rfl | rfl
  · have := hx0_eq ▸ hx'_m.monotone (Fin.zero_le (⟨i, by omega⟩ : Fin (m + 2))); linarith [hrI.1]
  · rfl

end Theorem9

end Papers.arxiv_2108_07517
