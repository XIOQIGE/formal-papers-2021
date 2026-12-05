module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ualbai Umirbaev, Viktor Zhelyabin, "On the
   solvability of graded Novikov algebras", arXiv:2103.07464, https://arxiv.org/abs/2103.07464.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_07464.QuotientGraded
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Combinatorics.Pigeonhole

/-!
# Right Nilpotency Criteria for $\mathbb{Z}_n$-Graded Novikov Algebras

Formalization of Sections 4 and 5 of Umirbaev–Zhelyabin (`arXiv:2103.07464`):

## Main declarations

- `Papers.arxiv_2103_07464.mulSubmodule_top_subRightPower_mul_le`: Lemma 5 (``).
- `Papers.arxiv_2103_07464.rightMulIter_top_le`: Corollary 3 (``).
- `Papers.arxiv_2103_07464.rightPower_le_of_forall_rightMulIter_le`: pigeonhole reduction from
  componentwise right nilpotency to global right nilpotency.
- `Papers.arxiv_2103_07464.exists_rightPower_le_subalgRightIdeal_one`: Lemma 6 (``,
  `N^{[m]} ⊆ A^{\{1\}}` when `A = N_0` is right nilpotent).
- `Papers.arxiv_2103_07464.mul_mem_subRightPower_eq_neg_nsmul`: Lemma 7 (``).
- `Papers.arxiv_2103_07464.mulSubmodule_subRightPower_neg_eq_bot`: Corollary 4 (``).
- `Papers.arxiv_2103_07464.rightMulIter_top_component_two_mul_eq_bot`: Lemma 8 (``).
- `Papers.arxiv_2103_07464.isRightNilpotent_of_graded_annihilated`: Proposition 1 (``).

## Source correspondence

- `main.tex`:
  - Section 4 (`main.tex:505-555`): ``, ``, ``.
  - Section 5 (`main.tex:562-622`): ``, ``, ``, ``.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2103_07464

open NonAssocAlgebra LeftNovikovRing

/-! ### 1. Section 4: Lemma 5, Corollary 3, Pigeonhole Reduction, and Lemma 6 -/

section NilpotencyModuloZeroComponent
variable {K N : Type*} [Field K] [LeftNovikovRing N] [LeftNovikovAlgebra K N]

/-- **Lemma 5** (``, `main.tex:508-512`): for any subspace `V` of `N` and `r ≥ 1`,
`N V^{[r]} V ≤ ⟨V^{[r]}⟩ + N V^{[r+1]}`. -/
theorem mulSubmodule_top_subRightPower_mul_le (V : Submodule K N) {r : ℕ} (hr : 1 ≤ r) :
    mulSubmodule K (mulSubmodule K ⊤ (subRightPower K V r)) V ≤
      rightIdealGen K (subRightPower K V r) ⊔
        mulSubmodule K ⊤ (subRightPower K V (r + 1)) := by
  rw [mulSubmodule_le_iff]
  intro z hz v hv
  induction hz using Submodule.span_induction with
  | mem _ h =>
    rcases h with ⟨x, _, u, hu, rfl⟩
    have hass := LeftPreLieRing.assoc_symm x u v
    simp only [associator_apply] at hass
    have heq : (x * u) * v = (u * x) * v - u * (x * v) + x * (u * v) := by
      have hsub : (x * u) * v - x * (u * v) = (u * x) * v - u * (x * v) := hass
      rw [sub_eq_sub_iff_add_eq_add] at hsub
      rw [sub_add_eq_add_sub, eq_sub_iff_add_eq]
      exact hsub
    rw [heq]
    have h1 : (u * x) * v ∈ rightIdealGen K (subRightPower K V r) :=
      isRightIdealSubmodule_rightIdealGen _ _
        (isRightIdealSubmodule_rightIdealGen _ _ (le_rightIdealGen _ hu) x) v
    have h2 : u * (x * v) ∈ rightIdealGen K (subRightPower K V r) :=
      isRightIdealSubmodule_rightIdealGen _ _ (le_rightIdealGen _ hu) (x * v)
    have h3 : x * (u * v) ∈ mulSubmodule K ⊤ (subRightPower K V (r + 1)) := by
      rw [subRightPower_succ K V hr]
      exact mul_mem_mulSubmodule Submodule.mem_top (mul_mem_mulSubmodule hu hv)
    exact Submodule.add_mem_sup ((rightIdealGen K (subRightPower K V r)).sub_mem h1 h2) h3
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add p q _ _ hp hq => rw [add_mul]; exact Submodule.add_mem _ hp hq
  | smul c p _ hp => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hp

/-- **Corollary 3** (``, `main.tex:518-522`): for any subspace `V` of `N` and `r ≥ 1`,
`N V ... V` (`r + 1` times) `≤ ⟨V^{[r]}⟩ + N V^{[r+1]}`. -/
theorem rightMulIter_top_le (V : Submodule K N) {r : ℕ} (hr : 1 ≤ r) :
    rightMulIter K ⊤ V (r + 1) ≤
      rightIdealGen K (subRightPower K V r) ⊔
        mulSubmodule K ⊤ (subRightPower K V (r + 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hr; clear hr
  induction m with
  | zero =>
    have h2 : rightMulIter K ⊤ V (1 + 1) =
        mulSubmodule K (mulSubmodule K ⊤ (subRightPower K V 1)) V := by
      rw [rightMulIter_succ, rightMulIter_succ, rightMulIter_zero, subRightPower_one]
    rw [h2]
    exact mulSubmodule_top_subRightPower_mul_le V (le_refl 1)
  | succ m ih =>
    have hstep : rightMulIter K ⊤ V (m + 1 + 1 + 1) =
        mulSubmodule K (rightMulIter K ⊤ V (m + 1 + 1)) V := rfl
    rw [hstep]
    refine (mulSubmodule_mono ih (le_rfl : V ≤ V)).trans (mulSubmodule_sup_left_le ?_ ?_)
    · refine (mulSubmodule_rightIdealGen_le (R := K) (subRightPower K V (m + 1)) V).trans ?_
      rw [← subRightPower_succ K V (Nat.le_add_left 1 m)]
      exact le_sup_left
    · exact mulSubmodule_top_subRightPower_mul_le V (Nat.le_add_left 1 (m + 1))

private theorem rightNormedProd_mem_rightMulIter {I V : Submodule K N} {a : N} (ha : a ∈ I)
    {xs : List N} (hxs : ∀ x ∈ xs, x ∈ V) :
    rightNormedProd a xs ∈ rightMulIter K I V xs.length := by
  induction xs using List.reverseRecOn with
  | nil => simpa using ha
  | append_singleton xs x ih =>
    rw [rightNormedProd_append, rightNormedProd_singleton, List.length_append,
      List.length_singleton, rightMulIter_succ]
    exact mul_mem_mulSubmodule
      (ih fun y hy ↦ hxs y (List.mem_append_left _ hy))
      (hxs x (List.mem_append_right _ (List.mem_singleton_self x)))

private theorem rightNormedProd_mem_rightIdeal {I : Submodule K N} (hI : IsRightIdealSubmodule K I)
    {w : N} (hw : w ∈ I) (xs : List N) :
    rightNormedProd w xs ∈ I := by
  induction xs using List.reverseRecOn with
  | nil => exact hw
  | append_singleton xs x ih =>
    rw [rightNormedProd_append, rightNormedProd_singleton]
    exact hI _ ih x

private theorem exists_rightNormedProd_of_mem_rightMulIter_top
    {n : ℕ} (𝒩 : ZMod n → Submodule K N) [DirectSum.Decomposition 𝒩]
    (L : ℕ) {z : N} (hz : z ∈ rightMulIter K ⊤ ⊤ L) :
    z ∈ Submodule.span K {y : N | ∃ a : N, ∃ (xs : List N) (degs : List (ZMod n)),
      xs.length = L ∧ List.Forall₂ (fun x d ↦ x ∈ 𝒩 d) xs degs ∧ y = rightNormedProd a xs} := by
  induction L generalizing z with
  | zero =>
    exact Submodule.subset_span ⟨z, [], [], rfl, List.Forall₂.nil, rfl⟩
  | succ L ih =>
    rw [rightMulIter_succ] at hz
    induction hz using Submodule.span_induction with
    | mem _ h =>
      rcases h with ⟨u, hu, b, hb_top, rfl⟩
      clear hb_top
      have hb : b ∈ ⨆ d : ZMod n, 𝒩 d := by
        rw [iSup_graded_eq_top 𝒩]; exact Submodule.mem_top
      induction hb using Submodule.iSup_induction' with
      | mem d v hv =>
        have ihu := ih hu
        clear hu
        induction ihu using Submodule.span_induction with
        | mem _ h' =>
          rcases h' with ⟨a, xs, degs, hlen, hxs, rfl⟩
          refine Submodule.subset_span ⟨a, xs ++ [v], degs ++ [d], ?_, ?_, ?_⟩
          · simp [hlen]
          · exact forall₂_append hxs (List.Forall₂.cons hv .nil)
          · rw [rightNormedProd_append, rightNormedProd_singleton]
        | zero => rw [zero_mul]; exact Submodule.zero_mem _
        | add p q _ _ hp hq => rw [add_mul]; exact Submodule.add_mem _ hp hq
        | smul c p _ hp => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hp
      | zero => rw [mul_zero]; exact Submodule.zero_mem _
      | add p q _ _ hp hq => rw [mul_add]; exact Submodule.add_mem _ hp hq
    | zero => exact Submodule.zero_mem _
    | add p q _ _ hp hq => exact Submodule.add_mem _ hp hq
    | smul c p _ hp => exact Submodule.smul_mem _ c hp

private theorem exists_sublist_filter_grade {n : ℕ} (𝒩 : ZMod n → Submodule K N) (i : ZMod n)
    {xs : List N} {degs : List (ZMod n)}
    (hxs : List.Forall₂ (fun x d ↦ x ∈ 𝒩 d) xs degs) :
    ∃ good bad : List N,
      xs.Perm (good ++ bad) ∧
      (∀ x ∈ good, x ∈ 𝒩 i) ∧
      good.length = (degs.filter (fun d ↦ decide (d = i))).length := by
  induction hxs with
  | nil => exact ⟨[], [], List.Perm.refl [], fun _ h ↦ False.elim (List.not_mem_nil h), rfl⟩
  | @cons x d xs degs hx _ ih =>
    rcases ih with ⟨good, bad, hperm, hgood, hlen⟩
    by_cases hdi : d = i
    · refine ⟨x :: good, bad, ?_, ?_, ?_⟩
      · exact List.Perm.cons x hperm
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | hy'
        · rwa [← hdi]
        · exact hgood y hy'
      · simp [hdi, hlen]
    · refine ⟨good, x :: bad, ?_, hgood, ?_⟩
      · exact (List.Perm.cons x hperm).trans List.perm_middle.symm
      · simp [hdi, hlen]

/-- Pigeonhole principle for right powers in a `ZMod n`-graded left Novikov algebra:
if `I` is a right ideal submodule and every component `𝒩 i` satisfies
`rightMulIter K ⊤ (𝒩 i) M ≤ I`, then `rightPower K N (n * M + 1) ≤ I`. -/
theorem rightPower_le_of_forall_rightMulIter_le
    {n : ℕ} [NeZero n] (𝒩 : ZMod n → Submodule K N) [DirectSum.Decomposition 𝒩]
    {I : Submodule K N} (hI : IsRightIdealSubmodule K I)
    (M : ℕ) (hM : ∀ i : ZMod n, rightMulIter K ⊤ (𝒩 i) M ≤ I) :
    rightPower K N (n * M + 1) ≤ I := by
  rcases Nat.eq_zero_or_pos M with rfl | hMpos
  · simp only [mul_zero, zero_add, rightPower_one]
    have h0 := hM 0
    simpa [rightMulIter_zero] using h0
  · rw [rightPower_eq_rightMulIter K (A := N) (by omega), show n * M + 1 - 1 = n * M by omega]
    intro z hz
    have hspan := exists_rightNormedProd_of_mem_rightMulIter_top 𝒩 (n * M) hz
    clear hz
    induction hspan using Submodule.span_induction with
    | mem _ h =>
      rcases h with ⟨a, xs, degs, hlen, hxs, rfl⟩
      have hdlen : degs.length = n * M := hxs.length_eq.symm.trans hlen
      have hpig : Fintype.card (ZMod n) * (M - 1) < Fintype.card (Fin degs.length) := by
        rw [ZMod.card, Fintype.card_fin, hdlen]
        have hn : 0 < n := NeZero.pos n
        have hM1 : M = (M - 1) + 1 := (Nat.sub_add_cancel hMpos).symm
        nlinarith
      obtain ⟨i, hi⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card
        (f := fun k : Fin degs.length ↦ degs[k]) hpig
      have hnodup : ((List.finRange degs.length).filter (fun k ↦ decide (degs[k] = i))).Nodup :=
        (List.nodup_finRange _).filter _
      have htofin : ((List.finRange degs.length).filter (fun k ↦ decide (degs[k] = i))).toFinset =
          Finset.univ.filter (fun k : Fin degs.length ↦ degs[k] = i) := by
        ext k; simp
      rw [← htofin, List.toFinset_card_of_nodup hnodup] at hi
      have hmap_fin :
          (List.finRange degs.length).map (fun k : Fin degs.length ↦ degs[k]) = degs :=
        List.ext_getElem (by simp) fun j _ _ ↦ by simp
      have hfilt_len : ((List.finRange degs.length).filter (fun k ↦ decide (degs[k] = i))).length =
          (degs.filter (fun d ↦ decide (d = i))).length := by
        conv_rhs => rw [← hmap_fin, List.filter_map, List.length_map]
        rfl
      rcases exists_sublist_filter_grade 𝒩 i hxs with ⟨good, bad, hperm_xs, hgood_mem, hgood_eq⟩
      have hgood_len : M ≤ good.length := by omega
      let good₁ := good.take M
      let good₂ := good.drop M
      have hgood₁_len : good₁.length = M := List.length_take_of_le hgood_len
      have hgood₁_mem : ∀ x ∈ good₁, x ∈ 𝒩 i :=
        fun x hx ↦ hgood_mem x (List.mem_of_mem_take hx)
      have hprod_eq : rightNormedProd a xs =
          rightNormedProd (rightNormedProd a good₁) (good₂ ++ bad) := by
        rw [rightNormedProd_perm a hperm_xs, ← List.take_append_drop M good]
        change rightNormedProd a ((good₁ ++ good₂) ++ bad) = _
        rw [rightNormedProd_append, rightNormedProd_append, rightNormedProd_append]
      rw [hprod_eq]
      have hhead : rightNormedProd a good₁ ∈ rightMulIter K ⊤ (𝒩 i) M := by
        rw [← hgood₁_len]
        exact rightNormedProd_mem_rightMulIter Submodule.mem_top hgood₁_mem
      exact rightNormedProd_mem_rightIdeal hI (hM i hhead) (good₂ ++ bad)
    | zero => exact I.zero_mem
    | add u v _ _ hu hv => exact I.add_mem hu hv
    | smul c u _ hu => exact I.smul_mem c hu

private theorem zmod_natCast_nsmul_eq_zero {n : ℕ} (i : ZMod n) : n • i = 0 := by
  rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]

private theorem mulSubmodule_bot_left (V : Submodule K N) : mulSubmodule K ⊥ V = ⊥ :=
  eq_bot_iff.mpr (mulSubmodule_le_iff.mpr fun x hx _ _ ↦ by
    rw [Submodule.mem_bot] at hx; rw [hx, zero_mul, Submodule.mem_bot])

private theorem mulSubmodule_comm_right (U V W : Submodule K N) :
    mulSubmodule K (mulSubmodule K U V) W ≤ mulSubmodule K (mulSubmodule K U W) V := by
  rw [mulSubmodule_le_iff]
  intro z hz w hw
  induction hz using Submodule.span_induction with
  | mem _ h =>
    rcases h with ⟨u, hu, v, hv, rfl⟩
    rw [mul_right_comm u v w]
    exact mul_mem_mulSubmodule (mul_mem_mulSubmodule hu hw) hv
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add p q _ _ hp hq => rw [add_mul]; exact Submodule.add_mem _ hp hq
  | smul c p _ hp => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hp

private theorem rightMulIter_add (I V : Submodule K N) (a b : ℕ) :
    rightMulIter K I V (a + b) = rightMulIter K (rightMulIter K I V a) V b := by
  induction b with
  | zero => rfl
  | succ b ih => rw [← Nat.add_assoc, rightMulIter_succ, rightMulIter_succ, ih]

private theorem rightMulIter_sup_left_le (U V W : Submodule K N) (k : ℕ) :
    rightMulIter K (U ⊔ V) W k ≤ rightMulIter K U W k ⊔ rightMulIter K V W k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [rightMulIter_succ, rightMulIter_succ, rightMulIter_succ]
    exact (mulSubmodule_mono ih le_rfl).trans (mulSubmodule_sup_left_le le_sup_left le_sup_right)

private theorem rightMulIter_rightIdeal_le {I : Submodule K N} (hI : IsRightIdealSubmodule K I)
    (V : Submodule K N) (k : ℕ) :
    rightMulIter K I V k ≤ I := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [rightMulIter_succ]
    exact (mulSubmodule_mono ih le_rfl).trans (mulSubmodule_le_iff.mpr fun x hx y _ ↦ hI x hx y)

private theorem rightMulIter_comm_submodules (I V W : Submodule K N) (k l : ℕ) :
    rightMulIter K (rightMulIter K I V k) W l ≤
      rightMulIter K (rightMulIter K I W l) V k := by
  have hstep : ∀ (J : Submodule K N) (m : ℕ),
      mulSubmodule K (rightMulIter K J V m) W ≤ rightMulIter K (mulSubmodule K J W) V m := by
    intro J m
    induction m with
    | zero => exact le_rfl
    | succ m ih =>
      rw [rightMulIter_succ, rightMulIter_succ]
      exact (mulSubmodule_comm_right _ V W).trans (mulSubmodule_mono ih le_rfl)
  induction l with
  | zero => exact le_rfl
  | succ l ih =>
    rw [rightMulIter_succ, rightMulIter_succ]
    exact (mulSubmodule_mono ih le_rfl).trans (hstep _ k)

private theorem rightMulIter_rightIdealGen_le (W V : Submodule K N) (k : ℕ) :
    rightMulIter K (rightIdealGen K W) V k ≤ rightIdealGen K (rightMulIter K W V k) := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [rightMulIter_succ, rightMulIter_succ]
    exact (mulSubmodule_mono ih le_rfl).trans (mulSubmodule_rightIdealGen_le _ V)

/-- **Lemma 6** (``, `main.tex:529-555`): if `N` is `ZMod n`-graded and its `0`-component
`A = N_0` is right nilpotent, then `N^{[m]} ≤ A^{\{1\}}` for some positive integer `m`. -/
theorem exists_rightPower_le_subalgRightIdeal_one
    {n : ℕ} [NeZero n] (𝒩 : ZMod n → Submodule K N)
    [DirectSum.Decomposition 𝒩] [SetLike.GradedMul 𝒩]
    (h0 : IsRightNilpotent K (zeroSubalgebra K 𝒩)) :
    ∃ m ≥ 1, rightPower K N m ≤ subalgRightIdeal K (zeroSubalgebra K 𝒩) 1 := by
  let A := zeroSubalgebra K 𝒩
  rcases h0 with ⟨r, hr1, hr0⟩
  have hAr : subRightPower K (𝒩 0) r = ⊥ := by
    have hmap : Submodule.map A.toSubmodule.subtype (rightPower K A r) = ⊥ := by
      rw [hr0, Submodule.map_bot]
    rwa [rightPower_map_subtype K A hr1] at hmap
  have hNA : rightMulIter K ⊤ (𝒩 0) (r + 1) = ⊥ := by
    have hle := rightMulIter_top_le (𝒩 0) hr1
    have hAr1 : subRightPower K (𝒩 0) (r + 1) = ⊥ := by
      rw [subRightPower_succ K (𝒩 0) hr1, hAr, mulSubmodule_bot_left]
    rw [hAr, hAr1, rightIdealGen_bot, bot_sup_eq] at hle
    exact le_bot_iff.mp (hle.trans (mulSubmodule_le_iff.mpr fun _ _ y hy ↦ by
      rw [Submodule.mem_bot] at hy; rw [hy, mul_zero, Submodule.mem_bot]))
  have h_one : ∀ i : ZMod n,
      rightMulIter K ⊤ (𝒩 i) ((r + 1) * n + 1) ≤ subalgRightIdeal K A 1 := by
    intro i
    by_cases hn1 : n = 1
    · subst hn1
      have hi0 : i = 0 := Subsingleton.elim i 0
      subst hi0
      have hle_iter : rightMulIter K ⊤ (𝒩 0) ((r + 1) * 1 + 1) ≤
          rightMulIter K ⊤ (𝒩 0) (r + 1) := by
        rw [Nat.mul_one, show r + 1 + 1 = 1 + (r + 1) by omega, rightMulIter_add]
        exact rightMulIter_mono K (le_top : rightMulIter K ⊤ (𝒩 0) 1 ≤ ⊤)
          (le_rfl : 𝒩 0 ≤ 𝒩 0) (r + 1)
      rw [hNA] at hle_iter
      exact hle_iter.trans bot_le
    · have hn2 : 2 ≤ n := by have := NeZero.pos n; omega
      have hstep_n : rightMulIter K ⊤ (𝒩 i) (n + 1) ≤
          subalgRightIdeal K A 1 ⊔ mulSubmodule K (mulSubmodule K ⊤ (𝒩 i)) (𝒩 0) := by
        have hc3 := rightMulIter_top_le (𝒩 i) (by omega : 1 ≤ n - 1)
        rw [show n - 1 + 1 = n by omega] at hc3
        have hNin : subRightPower K (𝒩 i) n ≤ 𝒩 0 := by
          have hle := subRightPower_component_le 𝒩 i (by omega : 1 ≤ n)
          rwa [zmod_natCast_nsmul_eq_zero] at hle
        rw [rightMulIter_succ]
        refine (mulSubmodule_mono hc3 le_rfl).trans (mulSubmodule_sup_left_le ?_ ?_)
        · refine (mulSubmodule_rightIdealGen_le _ (𝒩 i)).trans ?_
          rw [← subRightPower_succ K (𝒩 i) (by omega), show n - 1 + 1 = n by omega]
          exact (rightIdealGen_mono K hNin).trans le_sup_left
        · exact ((mulSubmodule_mono (mulSubmodule_mono le_rfl hNin) le_rfl).trans
            (mulSubmodule_comm_right _ _ _)).trans le_sup_right
      have hiter_s : ∀ s : ℕ, rightMulIter K ⊤ (𝒩 i) (s * n + 1) ≤
          subalgRightIdeal K A 1 ⊔ rightMulIter K (mulSubmodule K ⊤ (𝒩 i)) (𝒩 0) s := by
        intro s
        induction s with
        | zero =>
          simp only [zero_mul, zero_add, rightMulIter_zero, rightMulIter_succ]
          exact le_sup_right
        | succ s ih =>
          rw [show (s + 1) * n + 1 = (s * n + 1) + n by ring, rightMulIter_add]
          have hmono := rightMulIter_mono K ih (le_rfl : 𝒩 i ≤ 𝒩 i) n
          refine (hmono.trans (rightMulIter_sup_left_le _ _ (𝒩 i) n)).trans (sup_le ?_ ?_)
          · exact (rightMulIter_rightIdeal_le
              (isRightIdealSubmodule_subalgRightIdeal A 1) (𝒩 i) n).trans le_sup_left
          · refine (rightMulIter_comm_submodules _ _ _ s n).trans ?_
            have hshift : rightMulIter K (mulSubmodule K ⊤ (𝒩 i)) (𝒩 i) n =
                rightMulIter K ⊤ (𝒩 i) (1 + n) := by rw [rightMulIter_add]; rfl
            rw [hshift, show 1 + n = n + 1 by omega]
            refine ((rightMulIter_mono K hstep_n (le_rfl : 𝒩 0 ≤ 𝒩 0) s).trans
              (rightMulIter_sup_left_le _ _ (𝒩 0) s)).trans
              (sup_le
                (c := subalgRightIdeal K A 1 ⊔
                  rightMulIter K (mulSubmodule K ⊤ (𝒩 i)) (𝒩 0) (s + 1)) ?_ ?_)
            · exact (rightMulIter_rightIdeal_le
                (isRightIdealSubmodule_subalgRightIdeal A 1) (𝒩 0) s).trans le_sup_left
            · have h1 : rightMulIter K (mulSubmodule K (mulSubmodule K ⊤ (𝒩 i)) (𝒩 0)) (𝒩 0) s =
                  rightMulIter K (mulSubmodule K ⊤ (𝒩 i)) (𝒩 0) (s + 1) := by
                rw [Nat.add_comm s 1, rightMulIter_add]; rfl
              rw [h1]
              exact (le_sup_right : rightMulIter K (mulSubmodule K ⊤ (𝒩 i)) (𝒩 0) (s + 1) ≤
                subalgRightIdeal K A 1 ⊔
                  rightMulIter K (mulSubmodule K ⊤ (𝒩 i)) (𝒩 0) (s + 1))
      refine (hiter_s (r + 1)).trans
        (sup_le (le_rfl : subalgRightIdeal K A 1 ≤ subalgRightIdeal K A 1) ?_)
      have hle0 := rightMulIter_mono K (le_top : mulSubmodule K ⊤ (𝒩 i) ≤ ⊤)
        (le_rfl : 𝒩 0 ≤ 𝒩 0) (r + 1)
      rw [hNA] at hle0
      exact hle0.trans bot_le
  exact ⟨n * ((r + 1) * n + 1) + 1, by omega,
    rightPower_le_of_forall_rightMulIter_le 𝒩
      (isRightIdealSubmodule_subalgRightIdeal A 1) ((r + 1) * n + 1) h_one⟩

end NilpotencyModuloZeroComponent

/-! ### 2. Section 5: Lemma 7, Corollary 4, Lemma 8, and Proposition 1 -/

section RightNilpotencyOfB
variable {K N : Type*} [Field K] [LeftNovikovRing N] [LeftNovikovAlgebra K N]
  {n : ℕ} [NeZero n] (𝒩 : ZMod n → Submodule K N)
  [DirectSum.Decomposition 𝒩] [SetLike.GradedMul 𝒩]

omit [NeZero n] [DirectSum.Decomposition 𝒩] in
/-- **Lemma 7** (``, `main.tex:571-580`): in a `ZMod n`-graded left Novikov algebra `N`
satisfying `N N_0 = 0` and `x ∘ y = 0` for `x ∈ N_i`, `y ∈ N_{-i}`, any `x ∈ N_{-i}` and
`u ∈ N_i^{[k]}` (`k ≥ 1`) satisfy `x * u = -(k • (u * x))`. -/
theorem mul_mem_subRightPower_eq_neg_nsmul
    (h_ann : mulSubmodule K ⊤ (𝒩 0) = ⊥)
    (h_jord : ∀ i : ZMod n, ∀ x ∈ 𝒩 i, ∀ y ∈ 𝒩 (-i), jordanProd x y = 0)
    (i : ZMod n) {k : ℕ} (hk : 1 ≤ k)
    {x : N} (hx : x ∈ 𝒩 (-i)) {u : N} (hu : u ∈ subRightPower K (𝒩 i) k) :
    x * u = -(k • (u * x)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; clear hk
  induction m generalizing u with
  | zero =>
    rw [subRightPower_one] at hu
    have hj := h_jord (-i) x hx u (by rwa [neg_neg])
    rw [jordanProd_apply, add_eq_zero_iff_eq_neg] at hj
    simpa [one_nsmul] using hj
  | succ m ih =>
    rw [subRightPower_succ K (𝒩 i) (by omega)] at hu
    induction hu using Submodule.span_induction with
    | mem _ h =>
      rcases h with ⟨v, hv, y, hy, rfl⟩
      have hass1 : x * (v * y) = (x * v) * y - associator x v y := by
        simp only [associator_apply]; abel
      have hass2 : associator x v y = (v * x) * y - v * (x * y) := by
        rw [LeftPreLieRing.assoc_symm x v y]; simp only [associator_apply]
      have hxy0 : x * y ∈ 𝒩 0 := by
        have hmem := SetLike.GradedMul.mul_mem hx hy
        rwa [neg_add_cancel] at hmem
      have hvxy : v * (x * y) = 0 := by
        rw [← Submodule.mem_bot (R := K), ← h_ann]
        exact mul_mem_mulSubmodule Submodule.mem_top hxy0
      rw [hass1, hass2, hvxy, sub_zero, ih hv, neg_mul, smul_mul_assoc,
        mul_right_comm v y x, succ_nsmul' (v * x * y) (m + 1), neg_add]
      abel
    | zero => simp
    | add p q _ _ hp hq =>
      rw [mul_add, hp, hq, add_mul, smul_add, neg_add]
    | smul c p _ hp =>
      rw [mul_smul_comm, hp, smul_mul_assoc, smul_neg, smul_comm c (m + 2 : ℕ) (p * x)]

omit [DirectSum.Decomposition 𝒩] in
/-- **Corollary 4** (``, `main.tex:582-585`): if `char K ∤ n`, then `N_i^{[n]} N_{-i} = 0`
for all `i : ZMod n`. -/
theorem mulSubmodule_subRightPower_neg_eq_bot
    (h_ann : mulSubmodule K ⊤ (𝒩 0) = ⊥)
    (h_jord : ∀ i : ZMod n, ∀ x ∈ 𝒩 i, ∀ y ∈ 𝒩 (-i), jordanProd x y = 0)
    (hchar : (n : K) ≠ 0) (i : ZMod n) :
    mulSubmodule K (subRightPower K (𝒩 i) n) (𝒩 (-i)) = ⊥ := by
  rw [eq_bot_iff, mulSubmodule_le_iff]
  intro u hu x hx
  have hn : 1 ≤ n := NeZero.pos n
  have hu0 : u ∈ 𝒩 0 := by
    have hle := subRightPower_component_le 𝒩 i hn
    rw [zmod_natCast_nsmul_eq_zero] at hle
    exact hle hu
  have hxu : x * u = 0 := by
    rw [← Submodule.mem_bot (R := K), ← h_ann]
    exact mul_mem_mulSubmodule Submodule.mem_top hu0
  have hlem := mul_mem_subRightPower_eq_neg_nsmul 𝒩 h_ann h_jord i hn hx hu
  rw [hxu, eq_comm, neg_eq_zero, ← Nat.cast_smul_eq_nsmul K n] at hlem
  rw [Submodule.mem_bot]
  exact (smul_eq_zero.mp hlem).resolve_left hchar

/-- **Lemma 8** (``, `main.tex:587-610`): if `char K ∤ n`, then `N N_i ... N_i`
(`2n` times) `= 0` for all `i : ZMod n`. -/
theorem rightMulIter_top_component_two_mul_eq_bot
    (h_ann : mulSubmodule K ⊤ (𝒩 0) = ⊥)
    (h_jord : ∀ i : ZMod n, ∀ x ∈ 𝒩 i, ∀ y ∈ 𝒩 (-i), jordanProd x y = 0)
    (hchar : (n : K) ≠ 0) (i : ZMod n) :
    rightMulIter K ⊤ (𝒩 i) (2 * n) = ⊥ := by
  by_cases hn1 : n = 1
  · subst hn1
    have hi0 : i = 0 := Subsingleton.elim i 0
    subst hi0
    rw [show 2 * 1 = 2 by omega, rightMulIter_succ, rightMulIter_succ, rightMulIter_zero, h_ann,
      mulSubmodule_bot_left]
  · have hn2 : 2 ≤ n := by have := NeZero.pos n; omega
    have h_n : rightMulIter K ⊤ (𝒩 i) n ≤ rightIdealGen K (𝒩 (-i)) := by
      have hc3 := rightMulIter_top_le (𝒩 i) (by omega : 1 ≤ n - 1)
      rw [show n - 1 + 1 = n by omega] at hc3
      have hNin : subRightPower K (𝒩 i) n ≤ 𝒩 0 := by
        have hle := subRightPower_component_le 𝒩 i (by omega : 1 ≤ n)
        rwa [zmod_natCast_nsmul_eq_zero] at hle
      have h_bot : mulSubmodule K ⊤ (subRightPower K (𝒩 i) n) = ⊥ :=
        le_bot_iff.mp ((mulSubmodule_mono le_rfl hNin).trans (le_of_eq h_ann))
      rw [h_bot, sup_bot_eq] at hc3
      have h_neg : subRightPower K (𝒩 i) (n - 1) ≤ 𝒩 (-i) := by
        have hle := subRightPower_component_le 𝒩 i (by omega : 1 ≤ n - 1)
        have hdeg : (n - 1) • i = -i := by
          rw [nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ n), ZMod.natCast_self,
            Nat.cast_one, zero_sub, neg_one_mul]
        rwa [hdeg] at hle
      exact hc3.trans (rightIdealGen_mono K h_neg)
    have h_jord_symm : mulSubmodule K (𝒩 (-i)) (𝒩 i) ≤ mulSubmodule K (𝒩 i) (𝒩 (-i)) := by
      rw [mulSubmodule_le_iff]
      intro x hx y hy
      have hj := h_jord (-i) x hx y (by rwa [neg_neg])
      rw [jordanProd_apply, add_eq_zero_iff_eq_neg] at hj
      rw [hj]
      exact (mulSubmodule K (𝒩 i) (𝒩 (-i))).neg_mem (mul_mem_mulSubmodule hy hx)
    have h_n1 : rightMulIter K ⊤ (𝒩 i) (n + 1) ≤
        rightIdealGen K (mulSubmodule K (𝒩 i) (𝒩 (-i))) := by
      rw [rightMulIter_succ]
      refine (mulSubmodule_mono h_n le_rfl).trans ?_
      refine (mulSubmodule_rightIdealGen_le _ (𝒩 i)).trans ?_
      exact rightIdealGen_mono K h_jord_symm
    rw [show 2 * n = (n + 1) + (n - 1) by omega, rightMulIter_add]
    refine le_bot_iff.mp ((rightMulIter_mono K h_n1 (le_rfl : 𝒩 i ≤ 𝒩 i) (n - 1)).trans ?_)
    refine (rightMulIter_rightIdealGen_le _ (𝒩 i) (n - 1)).trans ?_
    have hshift : ∀ k : ℕ,
        rightMulIter K (mulSubmodule K (𝒩 i) (𝒩 (-i))) (𝒩 i) k ≤
          mulSubmodule K (subRightPower K (𝒩 i) (k + 1)) (𝒩 (-i)) := by
      intro k
      induction k with
      | zero => rw [rightMulIter_zero, subRightPower_one]
      | succ k ih =>
        rw [rightMulIter_succ, subRightPower_succ K (𝒩 i) (by omega)]
        exact (mulSubmodule_mono ih le_rfl).trans (mulSubmodule_comm_right _ _ _)
    have hbot2 : rightMulIter K (mulSubmodule K (𝒩 i) (𝒩 (-i))) (𝒩 i) (n - 1) = ⊥ :=
      le_bot_iff.mp ((hshift (n - 1)).trans (by
        rw [show n - 1 + 1 = n by omega]
        exact le_of_eq (mulSubmodule_subRightPower_neg_eq_bot 𝒩 h_ann h_jord hchar i)))
    rw [hbot2, rightIdealGen_bot]

/-- **Proposition 1** (``, `main.tex:613-621`): a `ZMod n`-graded left Novikov algebra `N`
over a field `K` with `char K ∤ n` satisfying `N N_0 = 0` and `x ∘ y = 0` for `x ∈ N_i`,
`y ∈ N_{-i}` is right nilpotent. -/
theorem isRightNilpotent_of_graded_annihilated
    (h_ann : mulSubmodule K ⊤ (𝒩 0) = ⊥)
    (h_jord : ∀ i : ZMod n, ∀ x ∈ 𝒩 i, ∀ y ∈ 𝒩 (-i), jordanProd x y = 0)
    (hchar : (n : K) ≠ 0) : IsRightNilpotent K N :=
  ⟨n * (2 * n) + 1, by omega, le_bot_iff.mp (rightPower_le_of_forall_rightMulIter_le 𝒩
    (isRightIdealSubmodule_bot K) (2 * n)
    fun i ↦ le_of_eq (rightMulIter_top_component_two_mul_eq_bot 𝒩 h_ann h_jord hchar i))⟩

end RightNilpotencyOfB

end Papers.arxiv_2103_07464
