module

public import Papers.arxiv_2110_03108.Defs
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.FinCases

/-!
# The Second Pre-Pieri Rule

This module formalizes Sections 4.1 and 4.2 of Darij Grinberg, *The pre-Pieri rules*
(`arXiv:2110.03108v2`), establishing the second pre-Pieri rule for row-ordered noncommutative
determinants `Papers.arxiv_2110_03108.prePieriT` over an arbitrary associative ring `R` (without
assuming commutativity).

Specifically, for `p ≤ n`, `α : Fin n → ℤ`, and `h : ℤ → Fin n → R`, summing `t_{α + β}` over all
`{0, 1}`-valued `n`-tuples `β` of weight `p` equals the row-ordered noncommutative determinant of
`(h (α i + ξ j) i)_{i, j}` where `ξ = secondShiftTuple n p` is the tuple
`(1, ..., n - p, n - p + 2, ..., n + 1)`:
$$
  \sum_{\substack{\beta \in \{0, 1\}^n \\ |\beta| = p}} t_{\alpha + \beta}
  = \mathrm{ncDet}\bigl((h_{\alpha_i + \xi_j,\, i})_{i, j}\bigr).
$$

## Main declarations

* `Papers.arxiv_2110_03108.exists_permAct_of_subset_insert`: pigeonhole-and-sum characterization
  showing an `n`-tuple with `n` distinct values inside `{ξ 0, ..., ξ (n - 1), q}` and the same sum
  as `ξ` is a permutation of `ξ`.
* `Papers.arxiv_2110_03108.prod_iverson_covers01_eq_zero_of_ne_one`: vanishing of the product of
  covering brackets `∏ i, [ξ i ▷eq σ i + 1]` for every non-identity permutation `σ ≠ 1`.
* `Papers.arxiv_2110_03108.det_iverson_covers01_eq_sum_perm`: evaluation of
  `det ([ν i ▷eq j + 1]_{i, j})` as the signed indicator sum over permutations `σ` with
  `ν = permAct (secondShiftTuple n p) σ`.
* `Papers.arxiv_2110_03108.det_iverson_covers01_eq_sum_zeroOne`: evaluation of
  `det ([ν i ▷eq j + 1]_{i, j})` as `∑_{σ, ν - permTuple σ ∈ {0, 1}^n} sgn(σ)`.
* `Papers.arxiv_2110_03108.second_pre_pieri_rule`: the second pre-Pieri rule over an arbitrary
  associative ring `[Ring R]`.
* `Papers.arxiv_2110_03108.second_pre_pieri_example_three_two`: the concrete `n = 3`, `p = 2`
  specialization over `[Ring R]`.
* `Papers.arxiv_2110_03108.second_pre_pieri_example_three_two_literal_counterexample`: integer
  counterexample to the literal third-row subscript in the second display of Example 4.2
  (`prepieri.tex` line 4402).

## Source correspondence

Corresponds to `prepieri.tex` (`arXiv:2110.03108v2`), Sections 4.1–4.2:
* Theorem 4.1: `Papers.arxiv_2110_03108.second_pre_pieri_rule`.
* Example 4.2 (`n = 3`, `p = 2`, following Theorem 4.1):
  `Papers.arxiv_2110_03108.second_pre_pieri_example_three_two` (intended statement) and
  `Papers.arxiv_2110_03108.second_pre_pieri_example_three_two_literal_counterexample` (disproof
  of the literal printed third-row subscript at `prepieri.tex` line 4402).
* Lemma 4.3: `Papers.arxiv_2110_03108.exists_permAct_of_subset_insert`.
* Lemma 4.5: `Papers.arxiv_2110_03108.prod_iverson_covers01_eq_zero_of_ne_one`.
* Lemma 4.6: `Papers.arxiv_2110_03108.det_iverson_covers01_eq_sum_perm`.
* Lemma 4.8: `Papers.arxiv_2110_03108.det_iverson_covers01_eq_sum_zeroOne`.
-/

@[expose] public section

namespace Papers.arxiv_2110_03108

section SecondPrePieriLemmas

private lemma secondShiftTuple_mem_Icc {n p : ℕ} (k : Fin n) :
    1 ≤ secondShiftTuple n p k ∧ secondShiftTuple n p k ≤ (n : ℤ) + 1 := by
  rcases lt_or_ge (k : ℕ) (n - p) with hk | hk
  · rw [secondShiftTuple_of_lt hk]
    omega
  · rw [secondShiftTuple_of_ge hk]
    omega

private lemma secondShiftTuple_add_one_castSucc {n : ℕ} (i : Fin n) :
    secondShiftTuple (n + 1) (n + 1) i.castSucc = secondShiftTuple n n i := by
  have h1 : (n + 1) - (n + 1) ≤ (i.castSucc : ℕ) := by omega
  have h2 : n - n ≤ (i : ℕ) := by omega
  rw [secondShiftTuple_of_ge h1, secondShiftTuple_of_ge h2, Fin.val_castSucc]

private lemma secondShiftTuple_succ_of_le {n p : ℕ} (hp : p ≤ n) (i : Fin n) :
    secondShiftTuple (n + 1) p i.succ = secondShiftTuple n p i + 1 := by
  rcases lt_or_ge (i : ℕ) (n - p) with hi | hi
  · have hi' : (i.succ : ℕ) < (n + 1) - p := by
      rw [Fin.val_succ]
      omega
    rw [secondShiftTuple_of_lt hi', secondShiftTuple_of_lt hi, Fin.val_succ]
    push_cast
    ring
  · have hi' : (n + 1) - p ≤ (i.succ : ℕ) := by
      rw [Fin.val_succ]
      omega
    rw [secondShiftTuple_of_ge hi', secondShiftTuple_of_ge hi, Fin.val_succ]
    push_cast
    ring

private lemma covers01_add_one_iff (u v : ℤ) :
    covers01 (u + 1) (v + 1) ↔ covers01 u v := by
  rw [covers01_def, covers01_def]
  have hsub : (u + 1) - (v + 1) = u - v := by ring
  rw [hsub]

/-- If an integer `n`-tuple `ν` has `n` distinct entries, all lying in
`insert q (Finset.univ.image ξ)`, and satisfies `tupleSum ν = tupleSum ξ`, then `ν = permAct ξ π`
for some permutation `π : Equiv.Perm (Fin n)`. -/
theorem exists_permAct_of_subset_insert {n : ℕ} (q : ℤ) (ν ξ : Fin n → ℤ)
    (hsum : tupleSum ν = tupleSum ξ)
    (hsub : Finset.univ.image ν ⊆ insert q (Finset.univ.image ξ))
    (hcard : (Finset.univ.image ν).card = n) :
    ∃ π : Equiv.Perm (Fin n), ν = permAct ξ π := by
  classical
  let ξ' : Fin (n + 1) → ℤ := Fin.snoc ξ q
  have hν_inj : Function.Injective ν := by
    have hinjOn : Set.InjOn ν (Finset.univ : Finset (Fin n)) :=
      Finset.card_image_iff.mp (by simpa using hcard)
    intro i j hij
    exact hinjOn (Finset.mem_coe.mpr (Finset.mem_univ i))
      (Finset.mem_coe.mpr (Finset.mem_univ j)) hij
  have hex : ∀ i : Fin n, ∃ k : Fin (n + 1), ξ' k = ν i := by
    intro i
    have hmem : ν i ∈ insert q (Finset.univ.image ξ) :=
      hsub (Finset.mem_image_of_mem ν (Finset.mem_univ i))
    rcases Finset.mem_insert.mp hmem with hq | himg
    · exact ⟨Fin.last n, by simp [ξ', hq]⟩
    · obtain ⟨j, _, hj⟩ := Finset.mem_image.mp himg
      exact ⟨j.castSucc, by simp [ξ', hj]⟩
  let f : Fin n → Fin (n + 1) := fun i ↦ Classical.choose (hex i)
  have hf : ∀ i : Fin n, ξ' (f i) = ν i := fun i ↦ Classical.choose_spec (hex i)
  have hf_inj : Function.Injective f := fun i j hij ↦
    hν_inj (by rw [← hf i, ← hf j, hij])
  have hcard_f : (Finset.univ.image f).card = n := by
    rw [Finset.card_image_of_injective Finset.univ hf_inj, Finset.card_fin]
  have hlt_f : (Finset.univ.image f).card < (Finset.univ : Finset (Fin (n + 1))).card := by
    rw [hcard_f, Finset.card_fin]
    omega
  obtain ⟨r, _, hr⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_f
  have huniv : insert r (Finset.univ.image f) = Finset.univ := by
    refine Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_
    rw [Finset.card_insert_of_notMem hr, hcard_f, Finset.card_fin]
  have hsum_split : ∑ k : Fin (n + 1), ξ' k = ξ' r + tupleSum ν := by
    calc
      ∑ k : Fin (n + 1), ξ' k
          = ∑ k ∈ insert r (Finset.univ.image f), ξ' k := by rw [huniv]
      _ = ξ' r + ∑ k ∈ Finset.univ.image f, ξ' k := Finset.sum_insert hr
      _ = ξ' r + ∑ i : Fin n, ξ' (f i) := by
        rw [Finset.sum_image (fun x _ y _ hxy ↦ hf_inj hxy)]
      _ = ξ' r + tupleSum ν := by
        rw [tupleSum_def]
        congr 1
        exact Finset.sum_congr rfl fun i _ ↦ hf i
  have hsum_snoc : ∑ k : Fin (n + 1), ξ' k = tupleSum ξ + q := by
    rw [Fin.sum_univ_castSucc, tupleSum_def]
    simp [ξ']
  have hξ'r : ξ' r = q := by
    omega
  have hr_ne_last : ∀ i : Fin n, f i = Fin.last n → r ≠ Fin.last n := by
    intro i hi heq
    apply hr
    rw [heq, ← hi]
    exact Finset.mem_image_of_mem f (Finset.mem_univ i)
  let g : Fin n → Fin n := fun i ↦
    if hi : f i = Fin.last n then
      ⟨r.val, Fin.val_lt_last (hr_ne_last i hi)⟩
    else
      ⟨(f i).val, Fin.val_lt_last hi⟩
  have hg : ∀ i : Fin n, ξ (g i) = ν i := by
    intro i
    by_cases hi : f i = Fin.last n
    · have hcast : (⟨r.val, Fin.val_lt_last (hr_ne_last i hi)⟩ : Fin n).castSucc = r :=
        Fin.ext rfl
      simp only [g, hi, ↓reduceDIte]
      calc
        ξ ⟨r.val, Fin.val_lt_last (hr_ne_last i hi)⟩
            = ξ' (⟨r.val, Fin.val_lt_last (hr_ne_last i hi)⟩ : Fin n).castSucc := by
              dsimp only [ξ']
              rw [Fin.snoc_castSucc]
        _ = ξ' r := by rw [hcast]
        _ = q := hξ'r
        _ = ξ' (Fin.last n) := by
              dsimp only [ξ']
              rw [Fin.snoc_last]
        _ = ξ' (f i) := by rw [hi]
        _ = ν i := hf i
    · have hcast : (⟨(f i).val, Fin.val_lt_last hi⟩ : Fin n).castSucc = f i := Fin.ext rfl
      simp only [g, hi, ↓reduceDIte]
      calc
        ξ ⟨(f i).val, Fin.val_lt_last hi⟩
            = ξ' (⟨(f i).val, Fin.val_lt_last hi⟩ : Fin n).castSucc := by
              dsimp only [ξ']
              rw [Fin.snoc_castSucc]
        _ = ξ' (f i) := by rw [hcast]
        _ = ν i := hf i
  have hg_inj : Function.Injective g := fun i j hij ↦
    hν_inj (by rw [← hg i, ← hg j, hij])
  let π : Equiv.Perm (Fin n) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj)
  refine ⟨π, ?_⟩
  ext i
  rw [permAct_apply]
  exact (hg i).symm

/-- For `p ≤ n` and any non-identity permutation `σ ≠ 1` on `Fin n`, at least one factor in the
product `∏ i : Fin n, iverson (covers01 (secondShiftTuple n p i) (((σ i : ℕ) : ℤ) + 1))`
vanishes, so the product equals `0`. -/
theorem prod_iverson_covers01_eq_zero_of_ne_one {n p : ℕ} (hp : p ≤ n)
    {σ : Equiv.Perm (Fin n)} (hσ : σ ≠ 1) :
    ∏ i : Fin n, iverson (covers01 (secondShiftTuple n p i) (((σ i : ℕ) : ℤ) + 1)) = 0 := by
  induction n generalizing p with
  | zero =>
    exact (hσ (Subsingleton.elim σ 1)).elim
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le hp with rfl | hp_lt
    · by_cases hlast : σ (Fin.last n) = Fin.last n
      · have hcast : ∀ i : Fin n, (σ i.castSucc : ℕ) < n := fun i ↦
          Fin.val_lt_last fun heq ↦
            (Fin.castSucc_lt_last i).ne (σ.injective (heq.trans hlast.symm))
        have hsymm_last : σ.symm (Fin.last n) = Fin.last n :=
          σ.symm_apply_eq.mpr hlast.symm
        have hsymm_cast : ∀ i : Fin n, (σ.symm i.castSucc : ℕ) < n := fun i ↦
          Fin.val_lt_last fun heq ↦
            (Fin.castSucc_lt_last i).ne (σ.symm.injective (heq.trans hsymm_last.symm))
        let τ : Equiv.Perm (Fin n) :=
          { toFun := fun i ↦ ⟨(σ i.castSucc : ℕ), hcast i⟩
            invFun := fun i ↦ ⟨(σ.symm i.castSucc : ℕ), hsymm_cast i⟩
            left_inv := fun i ↦ by
              ext
              have hval : (⟨(σ i.castSucc : ℕ), hcast i⟩ : Fin n).castSucc = σ i.castSucc := rfl
              simp [hval]
            right_inv := fun i ↦ by
              ext
              have hval : (⟨(σ.symm i.castSucc : ℕ), hsymm_cast i⟩ : Fin n).castSucc =
                  σ.symm i.castSucc := rfl
              simp [hval] }
        have hτ : τ ≠ 1 := by
          intro hτ1
          apply hσ
          ext j
          refine Fin.lastCases ?_ (fun i ↦ ?_) j
          · simp [hlast]
          · have hi := congrArg Fin.val (DFunLike.congr_fun hτ1 i)
            simpa [τ] using hi
        rw [Fin.prod_univ_castSucc]
        have hprod0 :
            ∏ i : Fin n,
              iverson (covers01 (secondShiftTuple (n + 1) (n + 1) i.castSucc)
                (((σ i.castSucc : ℕ) : ℤ) + 1)) = 0 := by
          have hcongr :
              ∏ i : Fin n,
                iverson (covers01 (secondShiftTuple (n + 1) (n + 1) i.castSucc)
                  (((σ i.castSucc : ℕ) : ℤ) + 1)) =
                ∏ i : Fin n,
                  iverson (covers01 (secondShiftTuple n n i) (((τ i : ℕ) : ℤ) + 1)) := by
            refine Finset.prod_congr rfl fun i _ ↦ ?_
            rw [secondShiftTuple_add_one_castSucc]
            rfl
          rw [hcongr]
          exact ih le_rfl hτ
        rw [hprod0, zero_mul]
      · refine Finset.prod_eq_zero (Finset.mem_univ (Fin.last n)) ?_
        rw [iverson_eq_zero_iff, covers01_iff]
        have hlt : (σ (Fin.last n) : ℕ) < n := Fin.val_lt_last hlast
        have hge : (n + 1) - (n + 1) ≤ (Fin.last n : ℕ) := by omega
        rw [secondShiftTuple_of_ge hge, Fin.val_last]
        omega
    · have hp' : p ≤ n := Nat.lt_succ_iff.mp hp_lt
      by_cases h0 : σ 0 = 0
      · have hsucc_ne : ∀ i : Fin n, σ i.succ ≠ 0 := fun i heq ↦
          Fin.succ_ne_zero i (σ.injective (heq.trans h0.symm))
        have hsymm0 : σ.symm 0 = 0 := σ.symm_apply_eq.mpr h0.symm
        have hsymm_succ_ne : ∀ i : Fin n, σ.symm i.succ ≠ 0 := fun i heq ↦
          Fin.succ_ne_zero i (σ.symm.injective (heq.trans hsymm0.symm))
        let τ : Equiv.Perm (Fin n) :=
          { toFun := fun i ↦ (σ i.succ).pred (hsucc_ne i)
            invFun := fun i ↦ (σ.symm i.succ).pred (hsymm_succ_ne i)
            left_inv := fun i ↦ by
              apply Fin.succ_injective
              simp
            right_inv := fun i ↦ by
              apply Fin.succ_injective
              simp }
        have hτ : τ ≠ 1 := by
          intro hτ1
          apply hσ
          ext j
          refine Fin.cases ?_ (fun i ↦ ?_) j
          · simp [h0]
          · have hi := DFunLike.congr_fun hτ1 i
            have hsucc_eq : (τ i).succ = σ i.succ := Fin.succ_pred (σ i.succ) (hsucc_ne i)
            have hi' : (τ i).succ = i.succ := by rw [hi]; rfl
            rw [← hsucc_eq, hi', Equiv.Perm.one_apply]
        rw [Fin.prod_univ_succ]
        have hprod0 :
            ∏ i : Fin n,
              iverson (covers01 (secondShiftTuple (n + 1) p i.succ)
                (((σ i.succ : ℕ) : ℤ) + 1)) = 0 := by
          have hcongr :
              ∏ i : Fin n,
                iverson (covers01 (secondShiftTuple (n + 1) p i.succ)
                  (((σ i.succ : ℕ) : ℤ) + 1)) =
                ∏ i : Fin n,
                  iverson (covers01 (secondShiftTuple n p i) (((τ i : ℕ) : ℤ) + 1)) := by
            refine Finset.prod_congr rfl fun i _ ↦ ?_
            have hτi : ((σ i.succ : ℕ) : ℤ) + 1 = (((τ i : ℕ) : ℤ) + 1) + 1 := by
              have hsucc_eq : (τ i).succ = σ i.succ := Fin.succ_pred (σ i.succ) (hsucc_ne i)
              have hval : (σ i.succ : ℕ) = (τ i : ℕ) + 1 := by
                rw [← hsucc_eq, Fin.val_succ]
              rw [hval]
              push_cast
              ring
            rw [secondShiftTuple_succ_of_le hp' i, hτi]
            exact iverson_congr (covers01_add_one_iff _ _)
          rw [hcongr]
          exact ih hp' hτ
        rw [hprod0, mul_zero]
      · refine Finset.prod_eq_zero (Finset.mem_univ (0 : Fin (n + 1))) ?_
        rw [iverson_eq_zero_iff, covers01_iff]
        have hlt0 : ((0 : Fin (n + 1)) : ℕ) < (n + 1) - p := by
          simp only [Fin.val_zero]
          omega
        have hpos : 0 < (σ 0 : ℕ) := Fin.pos_of_ne_zero h0
        rw [secondShiftTuple_of_lt hlt0, Fin.val_zero]
        omega

/-- For `p ≤ n` and any integer `n`-tuple `ν` with `tupleSum ν = tupleSum (secondShiftTuple n p)`,
the determinant `det ([ν i ▷eq j + 1]_{i, j})` equals the signed sum over permutations `σ`
satisfying `ν = permAct (secondShiftTuple n p) σ`. -/
theorem det_iverson_covers01_eq_sum_perm {n p : ℕ} (hp : p ≤ n) (ν : Fin n → ℤ)
    (hsum : tupleSum ν = tupleSum (secondShiftTuple n p)) :
    (Matrix.of fun i j : Fin n ↦
      iverson (covers01 (ν i) (((j : ℕ) : ℤ) + 1))).det =
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦
        ν = permAct (secondShiftTuple n p) σ), (Equiv.Perm.sign σ : ℤ) := by
  classical
  let ξ := secondShiftTuple n p
  let M : Matrix (Fin n) (Fin n) ℤ :=
    Matrix.of fun i j : Fin n ↦ iverson (covers01 (ν i) (((j : ℕ) : ℤ) + 1))
  change M.det =
    ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ ν = permAct ξ σ),
      (Equiv.Perm.sign σ : ℤ)
  by_cases h1 : ∃ k : Fin n, ¬ (1 ≤ ν k ∧ ν k ≤ (n : ℤ) + 1)
  · obtain ⟨k, hk⟩ := h1
    have hrow : ∀ j : Fin n, M k j = 0 := fun j ↦ by
      simp only [M, Matrix.of_apply, iverson_eq_zero_iff, covers01_iff]
      intro hcov
      apply hk
      rcases hcov with heq | heq <;> omega
    have hdet : M.det = 0 := Matrix.det_eq_zero_of_row_eq_zero k hrow
    have hfilt : Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ ν = permAct ξ σ) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro σ _ hν
      apply hk
      have hνk : ν k = ξ (σ k) := by
        rw [hν, permAct_apply]
      rw [hνk]
      exact secondShiftTuple_mem_Icc (σ k)
    rw [hdet, hfilt, Finset.sum_empty]
  · push Not at h1
    by_cases h2 : (Finset.univ.image ν).card = n
    · let q : ℤ := ((n - p : ℕ) : ℤ) + 1
      have hsub : Finset.univ.image ν ⊆ insert q (Finset.univ.image ξ) := by
        intro x hx
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
        have hxk := h1 k
        obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ ν k - 1)
        have hνk : ν k = (m : ℤ) + 1 := by omega
        have hm_le : m ≤ n := by omega
        rcases lt_trichotomy m (n - p) with hlt | heq | hgt
        · apply Finset.mem_insert_of_mem
          have hlt' : ((⟨m, by omega⟩ : Fin n) : ℕ) < n - p := hlt
          refine Finset.mem_image.mpr ⟨⟨m, by omega⟩, Finset.mem_univ _, ?_⟩
          change secondShiftTuple n p ⟨m, by omega⟩ = ν k
          rw [secondShiftTuple_of_lt hlt', hνk]
        · exact Finset.mem_insert.mpr (Or.inl (by simp [q, hνk, heq]))
        · apply Finset.mem_insert_of_mem
          have hm1 : m - 1 < n := by omega
          have hge : n - p ≤ ((⟨m - 1, hm1⟩ : Fin n) : ℕ) := by
            change n - p ≤ m - 1
            omega
          refine Finset.mem_image.mpr ⟨⟨m - 1, hm1⟩, Finset.mem_univ _, ?_⟩
          change secondShiftTuple n p ⟨m - 1, hm1⟩ = ν k
          rw [secondShiftTuple_of_ge hge, hνk]
          simp only
          omega
      obtain ⟨π, hπ⟩ := exists_permAct_of_subset_insert q ν ξ hsum hsub h2
      have hrhs :
          Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ ν = permAct ξ σ) = {π} := by
        ext σ
        rw [Finset.mem_filter, Finset.mem_singleton, hπ]
        simp only [Finset.mem_univ, true_and, eq_comm (a := permAct ξ π)]
        exact permAct_eq_iff_of_injective (secondShiftTuple_injective n p)
      rw [hrhs, Finset.sum_singleton]
      let Mξ : Matrix (Fin n) (Fin n) ℤ :=
        Matrix.of fun i j : Fin n ↦ iverson (covers01 (ξ i) (((j : ℕ) : ℤ) + 1))
      have hM_sub : M = Mξ.submatrix π id := by
        ext i j
        simp only [M, Mξ, Matrix.submatrix_apply, Matrix.of_apply, id_eq, hπ, permAct_apply]
      have hMξ_det : Mξ.det = 1 := by
        rw [← Matrix.det_transpose, Matrix.det_apply]
        have hdiag :
            ∏ i : Fin n, Mξ.transpose ((1 : Equiv.Perm (Fin n)) i) i = 1 := by
          refine Finset.prod_eq_one fun i _ ↦ ?_
          simp only [Equiv.Perm.coe_one, id_eq, Matrix.transpose_apply, Mξ, Matrix.of_apply,
            iverson_eq_one_iff]
          rcases lt_or_ge (i : ℕ) (n - p) with hi | hi
          · change covers01 (secondShiftTuple n p i) (((i : ℕ) : ℤ) + 1)
            rw [secondShiftTuple_of_lt hi]
            exact covers01_self _
          · change covers01 (secondShiftTuple n p i) (((i : ℕ) : ℤ) + 1)
            rw [secondShiftTuple_of_ge hi, show ((i : ℕ) : ℤ) + 2 = (((i : ℕ) : ℤ) + 1) + 1 by
              ring]
            exact covers01_add_one _
        refine (Finset.sum_eq_single (1 : Equiv.Perm (Fin n)) ?_ ?_).trans ?_
        · intro σ _ hσ
          have hprod : ∏ i : Fin n, Mξ.transpose (σ i) i = 0 := by
            simpa [Mξ] using prod_iverson_covers01_eq_zero_of_ne_one hp hσ
          rw [hprod, smul_zero]
        · intro hmem
          exact (hmem (Finset.mem_univ _)).elim
        · rw [map_one, one_smul]
          exact hdiag
      rw [hM_sub, Matrix.det_permute, hMξ_det, mul_one]
      simp
    · have hnotinj : ¬ Function.Injective ν := by
        intro hinj
        apply h2
        rw [Finset.card_image_of_injective Finset.univ hinj, Finset.card_fin]
      rw [Function.Injective] at hnotinj
      push Not at hnotinj
      obtain ⟨r, s, hrs_eq, hrs_ne⟩ := hnotinj
      have hrow_eq : M r = M s := by
        ext j
        simp [M, hrs_eq]
      have hdet : M.det = 0 := Matrix.det_zero_of_row_eq hrs_ne hrow_eq
      have hfilt : Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ ν = permAct ξ σ) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro σ _ hν
        apply hrs_ne
        have hξ_eq : ξ (σ r) = ξ (σ s) := by
          have hr : ν r = ξ (σ r) := by rw [hν, permAct_apply]
          have hs : ν s = ξ (σ s) := by rw [hν, permAct_apply]
          rw [← hr, ← hs, hrs_eq]
        exact σ.injective (secondShiftTuple_injective n p hξ_eq)
      rw [hdet, hfilt, Finset.sum_empty]

/-- For any integer `n`-tuple `ν`, the determinant `det ([ν i ▷eq j + 1]_{i, j})` equals the signed
sum over permutations `σ : Equiv.Perm (Fin n)` such that `ν - permTuple σ` is `{0, 1}`-valued. -/
theorem det_iverson_covers01_eq_sum_zeroOne {n : ℕ} (ν : Fin n → ℤ) :
    (Matrix.of fun i j : Fin n ↦
      iverson (covers01 (ν i) (((j : ℕ) : ℤ) + 1))).det =
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦
        ∀ i : Fin n, ν i - permTuple σ i = 0 ∨ ν i - permTuple σ i = 1),
        (Equiv.Perm.sign σ : ℤ) := by
  classical
  rw [← Matrix.det_transpose, Matrix.det_apply]
  have hterm :
      ∀ σ : Equiv.Perm (Fin n),
        Equiv.Perm.sign σ •
            ∏ i : Fin n,
              (Matrix.of fun r c : Fin n ↦
                iverson (covers01 (ν r) (((c : ℕ) : ℤ) + 1))).transpose (σ i) i =
          if ∀ i : Fin n, ν i - permTuple σ i = 0 ∨ ν i - permTuple σ i = 1 then
            (Equiv.Perm.sign σ : ℤ)
          else 0 := by
    intro σ
    have hprod :
        (∏ i : Fin n,
          (Matrix.of fun r c : Fin n ↦
            iverson (covers01 (ν r) (((c : ℕ) : ℤ) + 1))).transpose (σ i) i) =
          iverson (∀ i : Fin n, ν i - permTuple σ i = 0 ∨ ν i - permTuple σ i = 1) := by
      calc
        (∏ i : Fin n,
            (Matrix.of fun r c : Fin n ↦
              iverson (covers01 (ν r) (((c : ℕ) : ℤ) + 1))).transpose (σ i) i)
            = ∏ i : Fin n, iverson (ν i - permTuple σ i = 0 ∨ ν i - permTuple σ i = 1) := by
              refine Finset.prod_congr rfl fun i _ ↦ ?_
              rw [Matrix.transpose_apply, Matrix.of_apply]
              apply iverson_congr
              rw [covers01_def, permTuple_apply]
        _ = iverson (∀ i ∈ (Finset.univ : Finset (Fin n)),
              ν i - permTuple σ i = 0 ∨ ν i - permTuple σ i = 1) :=
            prod_iverson_eq_iverson_forall Finset.univ _
        _ = iverson (∀ i : Fin n, ν i - permTuple σ i = 0 ∨ ν i - permTuple σ i = 1) :=
            iverson_congr (by simp)
    rw [hprod, iverson_def, Units.smul_def, zsmul_eq_mul]
    split_ifs <;> simp
  calc
    ∑ σ : Equiv.Perm (Fin n),
        Equiv.Perm.sign σ •
          ∏ i : Fin n,
            (Matrix.of fun r c : Fin n ↦
              iverson (covers01 (ν r) (((c : ℕ) : ℤ) + 1))).transpose (σ i) i
        = ∑ σ : Equiv.Perm (Fin n),
            if ∀ i : Fin n, ν i - permTuple σ i = 0 ∨ ν i - permTuple σ i = 1 then
              (Equiv.Perm.sign σ : ℤ)
            else 0 := Finset.sum_congr rfl fun σ _ ↦ hterm σ
    _ = ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦
          ∀ i : Fin n, ν i - permTuple σ i = 0 ∨ ν i - permTuple σ i = 1),
          (Equiv.Perm.sign σ : ℤ) := by
        rw [Finset.sum_filter]

end SecondPrePieriLemmas

section SecondPrePieriTheorem

private lemma sum_zeroOneTupleSum_prePieriT_eq {R : Type*} [Ring R] (n p : ℕ)
    (h : ℤ → Fin n → R) (α : Fin n → ℤ) :
    ∑ β ∈ zeroOneTupleSum n p, prePieriT h (α + β) =
      ∑ σ : Equiv.Perm (Fin n),
        Equiv.Perm.sign σ •
          ∑ β ∈ zeroOneTupleSum n p,
            (List.ofFn fun i : Fin n ↦ h (α i + (β + permTuple σ) i) i).prod := by
  have hterm : ∀ β : Fin n → ℤ,
      prePieriT h (α + β) =
        ∑ σ : Equiv.Perm (Fin n),
          Equiv.Perm.sign σ •
            (List.ofFn fun i : Fin n ↦ h (α i + (β + permTuple σ) i) i).prod := by
    intro β
    rw [prePieriT_def, Matrix.ncDet_def]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    congr 1
    refine congrArg List.prod (congrArg List.ofFn (funext fun i ↦ ?_))
    rw [prePieriMatrix_apply, Pi.add_apply, Pi.add_apply, permTuple_apply, add_assoc]
  calc
    ∑ β ∈ zeroOneTupleSum n p, prePieriT h (α + β)
        = ∑ β ∈ zeroOneTupleSum n p,
            ∑ σ : Equiv.Perm (Fin n),
              Equiv.Perm.sign σ •
                (List.ofFn fun i : Fin n ↦ h (α i + (β + permTuple σ) i) i).prod :=
          Finset.sum_congr rfl fun β _ ↦ hterm β
    _ = ∑ σ : Equiv.Perm (Fin n),
          ∑ β ∈ zeroOneTupleSum n p,
            Equiv.Perm.sign σ •
              (List.ofFn fun i : Fin n ↦ h (α i + (β + permTuple σ) i) i).prod :=
          Finset.sum_comm
    _ = ∑ σ : Equiv.Perm (Fin n),
          Equiv.Perm.sign σ •
            ∑ β ∈ zeroOneTupleSum n p,
              (List.ofFn fun i : Fin n ↦ h (α i + (β + permTuple σ) i) i).prod :=
          Finset.sum_congr rfl fun σ _ ↦ (Finset.smul_sum).symm

/-- **Second pre-Pieri rule** over an arbitrary associative ring `R`: for `p ≤ n`,
`h : ℤ → Fin n → R`, and `α : Fin n → ℤ`, summing `prePieriT h (α + β)` over all `{0, 1}`-valued
`n`-tuples `β` of weight `p` equals `(prePieriMatrix h α (secondShiftTuple n p)).ncDet`. -/
theorem second_pre_pieri_rule {R : Type*} [Ring R] {n p : ℕ} (hp : p ≤ n)
    (h : ℤ → Fin n → R) (α : Fin n → ℤ) :
    ∑ β ∈ zeroOneTupleSum n p, prePieriT h (α + β) =
      (prePieriMatrix h α (secondShiftTuple n p)).ncDet := by
  classical
  let ξ := secondShiftTuple n p
  let S : Finset (Fin n → ℤ) :=
    (Fintype.piFinset fun _ : Fin n ↦ Finset.Icc (1 : ℤ) ((n : ℤ) + 1)).filter
      (fun ν ↦ tupleSum ν = tupleSum ξ)
  have hmem_add : ∀ {β : Fin n → ℤ} {σ : Equiv.Perm (Fin n)},
      β ∈ zeroOneTupleSum n p → β + permTuple σ ∈ S := by
    intro β σ hβ
    rw [mem_zeroOneTupleSum_iff] at hβ
    rw [Finset.mem_filter, Fintype.mem_piFinset]
    refine ⟨fun i ↦ Finset.mem_Icc.mpr ?_, ?_⟩
    · have hi := hβ.1 i
      rw [Pi.add_apply, permTuple_apply]
      have hlt := (σ i).isLt
      rcases hi with h0 | h1 <;> omega
    · rw [tupleSum_add, hβ.2, tupleSum_permTuple, tupleSum_secondShiftTuple hp, add_comm]
  have hmem_act : ∀ σ : Equiv.Perm (Fin n), permAct ξ σ ∈ S := by
    intro σ
    rw [Finset.mem_filter, Fintype.mem_piFinset]
    refine ⟨fun i ↦ Finset.mem_Icc.mpr ?_, tupleSum_permAct ξ σ⟩
    rw [permAct_apply]
    exact secondShiftTuple_mem_Icc (σ i)
  let P : Equiv.Perm (Fin n) → (Fin n → ℤ) → Prop :=
    fun σ ν ↦ ∀ i : Fin n, ν i - permTuple σ i = 0 ∨ ν i - permTuple σ i = 1
  have hinner : ∀ σ : Equiv.Perm (Fin n),
      (∑ β ∈ zeroOneTupleSum n p,
        (List.ofFn fun i : Fin n ↦ h (α i + (β + permTuple σ) i) i).prod) =
        ∑ ν ∈ S, if P σ ν then (List.ofFn fun i : Fin n ↦ h (α i + ν i) i).prod else 0 := by
    intro σ
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun β _ ↦ β + permTuple σ) ?_ ?_ ?_ ?_
    · intro β hβ
      rw [Finset.mem_filter]
      refine ⟨hmem_add hβ, fun i ↦ ?_⟩
      rw [Pi.add_apply, add_sub_cancel_right]
      exact (mem_zeroOneTupleSum_iff.mp hβ).1 i
    · intro β₁ _ β₂ _ heq
      exact add_right_cancel heq
    · intro ν hν
      rw [Finset.mem_filter] at hν
      refine ⟨ν - permTuple σ, ?_, sub_add_cancel ν (permTuple σ)⟩
      rw [mem_zeroOneTupleSum_iff]
      refine ⟨fun i ↦ hν.2 i, ?_⟩
      have hνsum : tupleSum ν = tupleSum ξ := (Finset.mem_filter.mp hν.1).2
      rw [tupleSum_sub, hνsum, tupleSum_secondShiftTuple hp, tupleSum_permTuple]
      ring
    · intro β _
      rfl
  have hlhs_swap :
      ∑ β ∈ zeroOneTupleSum n p, prePieriT h (α + β) =
        ∑ ν ∈ S,
          (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ P σ ν),
            (Equiv.Perm.sign σ : ℤ)) •
            (List.ofFn fun i : Fin n ↦ h (α i + ν i) i).prod := by
    calc
      ∑ β ∈ zeroOneTupleSum n p, prePieriT h (α + β)
          = ∑ σ : Equiv.Perm (Fin n),
              Equiv.Perm.sign σ •
                ∑ ν ∈ S,
                  if P σ ν then (List.ofFn fun i : Fin n ↦ h (α i + ν i) i).prod else 0 := by
            rw [sum_zeroOneTupleSum_prePieriT_eq n p h α]
            refine Finset.sum_congr rfl fun σ _ ↦ ?_
            rw [hinner σ]
      _ = ∑ σ : Equiv.Perm (Fin n),
            ∑ ν ∈ S,
              if P σ ν then
                Equiv.Perm.sign σ • (List.ofFn fun i : Fin n ↦ h (α i + ν i) i).prod
              else 0 := by
            refine Finset.sum_congr rfl fun σ _ ↦ ?_
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun ν _ ↦ ?_
            split_ifs <;> simp
      _ = ∑ ν ∈ S,
            ∑ σ : Equiv.Perm (Fin n),
              if P σ ν then
                Equiv.Perm.sign σ • (List.ofFn fun i : Fin n ↦ h (α i + ν i) i).prod
              else 0 := Finset.sum_comm
      _ = ∑ ν ∈ S,
            (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ P σ ν),
              (Equiv.Perm.sign σ : ℤ)) •
              (List.ofFn fun i : Fin n ↦ h (α i + ν i) i).prod := by
            refine Finset.sum_congr rfl fun ν _ ↦ ?_
            rw [← Finset.sum_filter, Finset.sum_smul]
            refine Finset.sum_congr rfl fun σ _ ↦ ?_
            rw [Units.smul_def]
  have hcoef_eq : ∀ ν ∈ S,
      (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ P σ ν),
        (Equiv.Perm.sign σ : ℤ)) =
        ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ ν = permAct ξ σ),
          (Equiv.Perm.sign σ : ℤ) := by
    intro ν hν
    have hν_sum : tupleSum ν = tupleSum ξ := (Finset.mem_filter.mp hν).2
    rw [← det_iverson_covers01_eq_sum_zeroOne ν, det_iverson_covers01_eq_sum_perm hp ν hν_sum]
  calc
    ∑ β ∈ zeroOneTupleSum n p, prePieriT h (α + β)
        = ∑ ν ∈ S,
            (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ ν = permAct ξ σ),
              (Equiv.Perm.sign σ : ℤ)) •
              (List.ofFn fun i : Fin n ↦ h (α i + ν i) i).prod := by
          rw [hlhs_swap]
          refine Finset.sum_congr rfl fun ν hν ↦ ?_
          rw [hcoef_eq ν hν]
    _ = ∑ ν ∈ S,
          ∑ σ : Equiv.Perm (Fin n),
            if ν = permAct ξ σ then
              Equiv.Perm.sign σ • (List.ofFn fun i : Fin n ↦ h (α i + ν i) i).prod
            else 0 := by
          refine Finset.sum_congr rfl fun ν _ ↦ ?_
          rw [Finset.sum_smul, Finset.sum_filter]
          refine Finset.sum_congr rfl fun σ _ ↦ ?_
          split_ifs with heq
          · rw [Units.smul_def]
          · rfl
    _ = ∑ σ : Equiv.Perm (Fin n),
          ∑ ν ∈ S,
            if ν = permAct ξ σ then
              Equiv.Perm.sign σ • (List.ofFn fun i : Fin n ↦ h (α i + ν i) i).prod
            else 0 := Finset.sum_comm
    _ = ∑ σ : Equiv.Perm (Fin n),
          Equiv.Perm.sign σ •
            (List.ofFn fun i : Fin n ↦ h (α i + ξ (σ i)) i).prod := by
          refine Finset.sum_congr rfl fun σ _ ↦ ?_
          rw [Finset.sum_ite_eq']
          simp only [hmem_act σ, ↓reduceIte, permAct_apply]
    _ = (prePieriMatrix h α (secondShiftTuple n p)).ncDet := by
          rw [Matrix.ncDet_def]
          refine Finset.sum_congr rfl fun σ _ ↦ ?_
          congr 1

/-- Concrete `n = 3`, `p = 2` specialization of `second_pre_pieri_rule` over an
arbitrary associative ring `R`, expanding the three `{0, 1}`-valued weight-`2` shifts
`(1, 1, 0)`, `(1, 0, 1)`, and `(0, 1, 1)`. -/
theorem second_pre_pieri_example_three_two {R : Type*} [Ring R]
    (h : ℤ → Fin 3 → R) (α : Fin 3 → ℤ) :
    (Matrix.of fun i j : Fin 3 ↦
      match i.1, j.1 with
      | 0, 0 => h (α 0 + 2) 0 | 0, 1 => h (α 0 + 3) 0 | 0, _ => h (α 0 + 4) 0
      | 1, 0 => h (α 1 + 2) 1 | 1, 1 => h (α 1 + 3) 1 | 1, _ => h (α 1 + 4) 1
      | _, 0 => h (α 2 + 1) 2 | _, 1 => h (α 2 + 2) 2 | _, _ => h (α 2 + 3) 2).ncDet +
    (Matrix.of fun i j : Fin 3 ↦
      match i.1, j.1 with
      | 0, 0 => h (α 0 + 2) 0 | 0, 1 => h (α 0 + 3) 0 | 0, _ => h (α 0 + 4) 0
      | 1, 0 => h (α 1 + 1) 1 | 1, 1 => h (α 1 + 2) 1 | 1, _ => h (α 1 + 3) 1
      | _, 0 => h (α 2 + 2) 2 | _, 1 => h (α 2 + 3) 2 | _, _ => h (α 2 + 4) 2).ncDet +
    (Matrix.of fun i j : Fin 3 ↦
      match i.1, j.1 with
      | 0, 0 => h (α 0 + 1) 0 | 0, 1 => h (α 0 + 2) 0 | 0, _ => h (α 0 + 3) 0
      | 1, 0 => h (α 1 + 2) 1 | 1, 1 => h (α 1 + 3) 1 | 1, _ => h (α 1 + 4) 1
      | _, 0 => h (α 2 + 2) 2 | _, 1 => h (α 2 + 3) 2 | _, _ => h (α 2 + 4) 2).ncDet =
    (Matrix.of fun i j : Fin 3 ↦
      match i.1, j.1 with
      | 0, 0 => h (α 0 + 1) 0 | 0, 1 => h (α 0 + 3) 0 | 0, _ => h (α 0 + 4) 0
      | 1, 0 => h (α 1 + 1) 1 | 1, 1 => h (α 1 + 3) 1 | 1, _ => h (α 1 + 4) 1
      | _, 0 => h (α 2 + 1) 2 | _, 1 => h (α 2 + 3) 2 | _, _ => h (α 2 + 4) 2).ncDet := by
  let β₁ : Fin 3 → ℤ := fun i ↦ if i = 2 then 0 else 1
  let β₂ : Fin 3 → ℤ := fun i ↦ if i = 1 then 0 else 1
  let β₃ : Fin 3 → ℤ := fun i ↦ if i = 0 then 0 else 1
  have hset : zeroOneTupleSum 3 2 = {β₁, β₂, β₃} := by
    ext β
    rw [mem_zeroOneTupleSum_iff]
    constructor
    · rintro ⟨h01, hsum⟩
      rw [tupleSum_def, Fin.sum_univ_three] at hsum
      rcases h01 0 with h0 | h0 <;> rcases h01 1 with h1 | h1 <;>
        rcases h01 2 with h2 | h2 <;> try omega
      · simp [show β = β₃ by ext i; fin_cases i <;> simp [β₃, h0, h1, h2]]
      · simp [show β = β₂ by ext i; fin_cases i <;> simp [β₂, h0, h1, h2]]
      · simp [show β = β₁ by ext i; fin_cases i <;> simp [β₁, h0, h1, h2]]
    · intro hmem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl
      · exact ⟨fun i ↦ by fin_cases i <;> simp [β₁], by simp [tupleSum_def, Fin.sum_univ_three, β₁]⟩
      · exact ⟨fun i ↦ by fin_cases i <;> simp [β₂], by simp [tupleSum_def, Fin.sum_univ_three, β₂]⟩
      · exact ⟨fun i ↦ by fin_cases i <;> simp [β₃], by simp [tupleSum_def, Fin.sum_univ_three, β₃]⟩
  have h1 : β₁ ∉ ({β₂, β₃} : Finset (Fin 3 → ℤ)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun heq ↦ by simpa [β₁, β₂] using congrFun heq 1,
      fun heq ↦ by simpa [β₁, β₃] using congrFun heq 0⟩
  have h2 : β₂ ∉ ({β₃} : Finset (Fin 3 → ℤ)) := by
    simp only [Finset.mem_singleton]
    exact fun heq ↦ by simpa [β₂, β₃] using congrFun heq 0
  have hrule := second_pre_pieri_rule (n := 3) (p := 2) (by decide) h α
  rw [hset, Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton, ← add_assoc] at hrule
  refine (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_).trans (hrule.trans ?_) <;>
    (try rw [prePieriT_def]) <;> congr 1 <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [prePieriMatrix_apply, β₁, β₂, β₃, secondShiftTuple_of_lt, secondShiftTuple_of_ge] <;>
    ring_nf

/-- Counterexample showing that the literal third-row second subscript `2` (in `0`-based indexing,
`1`) printed in the second display of the right-hand matrix of Example 4.2 (`prepieri.tex` line
4402) renders that equality false over `ℤ`: taking `α = 0` and `h` nonzero only at `(1, 0)`,
`(3, 1)`, `(4, 2)` gives left-hand side `1` and literal right-hand side `0` (two identical rows). -/
theorem second_pre_pieri_example_three_two_literal_counterexample :
    ∃ (h : ℤ → Fin 3 → ℤ) (α : Fin 3 → ℤ),
      (Matrix.of fun i j : Fin 3 ↦
        match i.1, j.1 with
        | 0, 0 => h (α 0 + 2) 0 | 0, 1 => h (α 0 + 3) 0 | 0, _ => h (α 0 + 4) 0
        | 1, 0 => h (α 1 + 2) 1 | 1, 1 => h (α 1 + 3) 1 | 1, _ => h (α 1 + 4) 1
        | _, 0 => h (α 2 + 1) 2 | _, 1 => h (α 2 + 2) 2 | _, _ => h (α 2 + 3) 2).ncDet +
      (Matrix.of fun i j : Fin 3 ↦
        match i.1, j.1 with
        | 0, 0 => h (α 0 + 2) 0 | 0, 1 => h (α 0 + 3) 0 | 0, _ => h (α 0 + 4) 0
        | 1, 0 => h (α 1 + 1) 1 | 1, 1 => h (α 1 + 2) 1 | 1, _ => h (α 1 + 3) 1
        | _, 0 => h (α 2 + 2) 2 | _, 1 => h (α 2 + 3) 2 | _, _ => h (α 2 + 4) 2).ncDet +
      (Matrix.of fun i j : Fin 3 ↦
        match i.1, j.1 with
        | 0, 0 => h (α 0 + 1) 0 | 0, 1 => h (α 0 + 2) 0 | 0, _ => h (α 0 + 3) 0
        | 1, 0 => h (α 1 + 2) 1 | 1, 1 => h (α 1 + 3) 1 | 1, _ => h (α 1 + 4) 1
        | _, 0 => h (α 2 + 2) 2 | _, 1 => h (α 2 + 3) 2 | _, _ => h (α 2 + 4) 2).ncDet ≠
      (Matrix.of fun i j : Fin 3 ↦
        match i.1, j.1 with
        | 0, 0 => h (α 0 + 1) 0 | 0, 1 => h (α 0 + 3) 0 | 0, _ => h (α 0 + 4) 0
        | 1, 0 => h (α 1 + 1) 1 | 1, 1 => h (α 1 + 3) 1 | 1, _ => h (α 1 + 4) 1
        | _, 0 => h (α 2 + 1) 1 | _, 1 => h (α 2 + 3) 1 | _, _ => h (α 2 + 4) 1).ncDet := by
  let h : ℤ → Fin 3 → ℤ := fun k i ↦
    if (k = 1 ∧ i = 0) ∨ (k = 3 ∧ i = 1) ∨ (k = 4 ∧ i = 2) then 1 else 0
  refine ⟨h, 0, ?_⟩
  rw [second_pre_pieri_example_three_two h 0, Matrix.ncDet_eq_det, Matrix.ncDet_eq_det]
  have hgood : (Matrix.of fun i j : Fin 3 ↦
      match i.1, j.1 with
      | 0, 0 => h ((0 : Fin 3 → ℤ) 0 + 1) 0 | 0, 1 => h ((0 : Fin 3 → ℤ) 0 + 3) 0
      | 0, _ => h ((0 : Fin 3 → ℤ) 0 + 4) 0 | 1, 0 => h ((0 : Fin 3 → ℤ) 1 + 1) 1
      | 1, 1 => h ((0 : Fin 3 → ℤ) 1 + 3) 1 | 1, _ => h ((0 : Fin 3 → ℤ) 1 + 4) 1
      | _, 0 => h ((0 : Fin 3 → ℤ) 2 + 1) 2 | _, 1 => h ((0 : Fin 3 → ℤ) 2 + 3) 2
      | _, _ => h ((0 : Fin 3 → ℤ) 2 + 4) 2) = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h]
  rw [hgood, Matrix.det_one,
    Matrix.det_zero_of_row_eq (i := 1) (j := 2) (by decide) (by ext j; fin_cases j <;> rfl)]
  omega

end SecondPrePieriTheorem

end Papers.arxiv_2110_03108
