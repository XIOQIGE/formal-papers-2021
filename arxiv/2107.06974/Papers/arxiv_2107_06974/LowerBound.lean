module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrzej Dudek, Jaroslaw Grytczuk, Andrzej
   Rucinski, "Multiple twins in permutations", arXiv:2107.06974,
   https://arxiv.org/abs/2107.06974. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2107_06974.BukhZhou
public import Papers.arxiv_2107_06974.Defs

import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Choose.Basic

/-!
# Deterministic Lower Bound on $t^{(r)}(n)$ via Narrow $r$-Twins

Formalizes the deterministic lower bound on $t^{(r)}(n)$ from Section 2.2 of Dudek, Grytczuk,
and Ruciński, *Multiple twins in permutations* (`arXiv:2107.06974`):
$$t^{(r)}(n) = \Omega\left(n^{\frac{R}{2R - 1}}\right), \qquad R = \binom{2r - 1}{r}.$$

1. **Block extraction (`exists_narrowRTwins_of_subseq`)**: Given `(2 * r - 1) * N₀` distinct values
   in `Fin n` ordered into `N₀` consecutive value blocks of size `2 * r - 1`, at least `N₀ / 2`
   blocks have value width at most `W := 2 * n / N₀`. Applying `lemma_bukh_zhou` to the `2 * r - 1`
   induced permutations on these narrow blocks yields `W`-narrow $r$-twins of length `k` with
   `N₀ ≤ 2 * k ^ R`.
2. **Iterated extraction with two-sided gap removal (`containsRTwins_of_iterated_narrow`)**:
   Iteratively extracting `W`-narrow $r$-twins of truncated length `k_step` from the leftmost
   available positions and removing all positions whose values fall within `W` of each column
   minimum prevents future blocks from straddling earlier columns, allowing concatenation via
   `AreRTwins.concat` over `t = ⌊n / (2 * r * N₀)⌋` steps.
3. **Explicit and asymptotic bounds (`minTwinLength_lower_bound_explicit`,
   `minTwinLength_lower_bound`)**: Setting `N₀ = ⌊n^{R/(2R-1)}⌋` yields the explicit bound
   `n^{R/(2R-1)} ≤ 144 * r * t^{(r)}(n)` for `n ≥ (max (4 * r) 36) ^ (2 * R - 1)` and the
   asymptotic bound `t^{(r)}(n) = Ω(n^{R/(2R-1)})` (including the $r = 2$ specialization
   `t^{(2)}(n) = Ω(n^{3/5})`).

## Main declarations

- `Papers.arxiv_2107_06974.exists_narrowRTwins_of_subseq`: single-step narrow $r$-twin extraction.
- `Papers.arxiv_2107_06974.containsRTwins_of_iterated_narrow`: multi-step concatenated
  extraction from explicit step parameters.
- `Papers.arxiv_2107_06974.le_minTwinLength_of_iterated_narrow`: consequent lower bound on
  `minTwinLength r n`.
- `Papers.arxiv_2107_06974.minTwinLength_lower_bound_explicit`,
  `Papers.arxiv_2107_06974.minTwinLength_lower_bound_all`,
  `Papers.arxiv_2107_06974.minTwinLength_lower_bound`: explicit and asymptotic lower bounds on
  $t^{(r)}(n)$ for $r \ge 2$.
- `Papers.arxiv_2107_06974.minTwinLength_two_lower_bound`,
  `Papers.arxiv_2107_06974.minTwinLength_self_eq_one`: $r = 2$ specialization and exact
  small-size non-vacuity checks.

## Source correspondence

Source file: `main.tex` (Section 2.2, deterministic lower-bound
proof of Theorem 1.1 ``).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2107_06974

section BlockExtraction

private lemma sum_sub_le_of_lt_succ {N₀ n : ℕ} (hN : 0 < N₀) (b t : Fin N₀ → ℕ)
    (hbt : ∀ i : Fin N₀, b i ≤ t i)
    (hlt : ∀ (i : ℕ) (hi : i + 1 < N₀), t ⟨i, by omega⟩ < b ⟨i + 1, hi⟩)
    (htn : ∀ i : Fin N₀, t i < n) :
    ∑ i : Fin N₀, (t i - b i) ≤ n := by
  let B : ℕ → ℕ := fun i ↦ if h : i < N₀ then b ⟨i, h⟩ else 0
  let T : ℕ → ℕ := fun i ↦ if h : i < N₀ then t ⟨i, h⟩ else 0
  have hsum : ∀ k ≤ N₀, 0 < k → ∑ i ∈ Finset.range k, (T i - B i) ≤ T (k - 1) := by
    intro k hkN hkpos
    induction k with
    | zero => exact absurd hkpos (by omega)
    | succ k ih =>
      rw [Finset.sum_range_succ]
      rcases Nat.eq_zero_or_pos k with rfl | hkpos'
      · simp
      · have ih' := ih (by omega) hkpos'
        have hlt_k : T (k - 1) < B k := by
          have hk1 : (k - 1) + 1 < N₀ := by omega
          simpa [T, B, show k - 1 < N₀ by omega, show k < N₀ by omega,
            show (k - 1) + 1 = k by omega] using hlt (k - 1) hk1
        have hbk : B k ≤ T k := by
          simpa [T, B, show k < N₀ by omega] using hbt ⟨k, by omega⟩
        simp only [Nat.add_sub_cancel]
        omega
  have hmain := hsum N₀ le_rfl hN
  have hfin : ∑ i : Fin N₀, (t i - b i) = ∑ i ∈ Finset.range N₀, (T i - B i) := by
    rw [← Fin.sum_univ_eq_sum_range (fun i ↦ T i - B i)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [T, B, i.isLt]
  rw [hfin]
  have hlast : T (N₀ - 1) < n := by
    simpa [T, show N₀ - 1 < N₀ by omega] using htn ⟨N₀ - 1, by omega⟩
  omega

private def blkIdx {r N₀ : ℕ} (i : Fin N₀) (j : Fin (2 * r - 1)) : Fin ((2 * r - 1) * N₀) :=
  ⟨i.val * (2 * r - 1) + j.val, by
    have hi : i.val < N₀ := i.isLt
    have hj : j.val < 2 * r - 1 := j.isLt
    nlinarith⟩

private lemma blkIdx_injective {r N₀ : ℕ} {i₁ i₂ : Fin N₀} {j₁ j₂ : Fin (2 * r - 1)}
    (h : blkIdx i₁ j₁ = blkIdx i₂ j₂) : i₁ = i₂ ∧ j₁ = j₂ := by
  have hval : i₁.val * (2 * r - 1) + j₁.val = i₂.val * (2 * r - 1) + j₂.val :=
    congrArg Fin.val h
  have hj₁ : j₁.val < 2 * r - 1 := j₁.isLt
  have hj₂ : j₂.val < 2 * r - 1 := j₂.isLt
  have hi_eq : i₁.val = i₂.val := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have : i₁.val * (2 * r - 1) + j₁.val < i₂.val * (2 * r - 1) + j₂.val := by nlinarith
      omega
    · have : i₂.val * (2 * r - 1) + j₂.val < i₁.val * (2 * r - 1) + j₁.val := by nlinarith
      omega
  have hj_eq : j₁.val = j₂.val := by
    rw [hi_eq] at hval
    omega
  exact ⟨Fin.ext hi_eq, Fin.ext hj_eq⟩

private lemma blkIdx_lt_of_lt {r N₀ : ℕ} {i₁ i₂ : Fin N₀} (hi : i₁ < i₂)
    (j₁ j₂ : Fin (2 * r - 1)) : blkIdx i₁ j₁ < blkIdx i₂ j₂ := by
  change i₁.val * (2 * r - 1) + j₁.val < i₂.val * (2 * r - 1) + j₂.val
  have hj₁ : j₁.val < 2 * r - 1 := j₁.isLt
  have hi' : i₁.val + 1 ≤ i₂.val := Fin.lt_def.mp hi
  nlinarith

/-- Single-step narrow $r$-twin extraction on an injective sequence `f` of `(2 * r - 1) * N₀`
values in `Fin n`: partitioning the sorted value set into `N₀` blocks of `2 * r - 1` consecutive
elements, at least `N₀ / 2` blocks have width at most `W := 2 * n / N₀`, and applying
`lemma_bukh_zhou` to the `2 * r - 1` induced permutations yields `W`-narrow $r$-twins of length
`k` with `N₀ ≤ 2 * k ^ Nat.choose (2 * r - 1) r`. -/
theorem exists_narrowRTwins_of_subseq {n r N₀ : ℕ} (hr : 1 ≤ r) (hN : 1 ≤ N₀)
    {f : Fin ((2 * r - 1) * N₀) → Fin n} (hf : Function.Injective f) :
    let W := 2 * n / N₀
    ∃ (k : ℕ) (e : Fin r → (Fin k ↪o Fin ((2 * r - 1) * N₀))),
      N₀ ≤ 2 * k ^ Nat.choose (2 * r - 1) r ∧
        AreNarrowRTwins (fun x ↦ (f x : ℤ)) (W : ℤ) e := by
  classical
  intro W
  let m := (2 * r - 1) * N₀
  let A_val : Finset (Fin n) := Finset.univ.image f
  have hA_card : A_val.card = m := by
    dsimp [A_val, m]
    rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]
  let a : Fin m ↪o Fin n := A_val.orderEmbOfFin hA_card
  let o_val : Fin m ≃o A_val := A_val.orderIsoOfFin hA_card
  let f_equiv : Fin m ≃ A_val := Equiv.ofBijective
    (fun x : Fin m ↦ (⟨f x, Finset.mem_image_of_mem f (Finset.mem_univ x)⟩ : A_val))
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun x y hxy ↦
      hf (congrArg Subtype.val hxy), by simp [Fintype.card_coe, hA_card]⟩)
  let posOf : Equiv.Perm (Fin m) := o_val.toEquiv.trans f_equiv.symm
  have hpos_spec : ∀ idx : Fin m, f (posOf idx) = a idx := fun idx ↦ by
    have h1 : f_equiv (f_equiv.symm (o_val idx)) = o_val idx :=
      f_equiv.apply_symm_apply (o_val idx)
    have h2 : (o_val idx : Fin n) = a idx := by
      simp [a, o_val]
    exact (congrArg Subtype.val h1).trans h2
  have h2r1_pos : 0 < 2 * r - 1 := by omega
  let jMin : Fin (2 * r - 1) := ⟨0, h2r1_pos⟩
  let jMax : Fin (2 * r - 1) := ⟨2 * r - 2, by omega⟩
  let bot : Fin N₀ → ℕ := fun i ↦ (a (blkIdx i jMin) : ℕ)
  let top : Fin N₀ → ℕ := fun i ↦ (a (blkIdx i jMax) : ℕ)
  have hbot_le : ∀ (i : Fin N₀) (j : Fin (2 * r - 1)),
      bot i ≤ (a (blkIdx i j) : ℕ) := fun i j ↦ by
    apply Fin.val_le_of_le
    apply a.monotone
    change i.val * (2 * r - 1) + 0 ≤ i.val * (2 * r - 1) + j.val
    omega
  have hle_top : ∀ (i : Fin N₀) (j : Fin (2 * r - 1)),
      (a (blkIdx i j) : ℕ) ≤ top i := fun i j ↦ by
    apply Fin.val_le_of_le
    apply a.monotone
    change i.val * (2 * r - 1) + j.val ≤ i.val * (2 * r - 1) + (2 * r - 2)
    have hj : j.val < 2 * r - 1 := j.isLt
    omega
  have hbt : ∀ i : Fin N₀, bot i ≤ top i := fun i ↦ hle_top i jMin
  have hlt_succ : ∀ (i : ℕ) (hi : i + 1 < N₀),
      top ⟨i, by omega⟩ < bot ⟨i + 1, hi⟩ := fun i hi ↦ by
    exact Fin.lt_def.mp (a.strictMono
      (blkIdx_lt_of_lt (show (⟨i, by omega⟩ : Fin N₀) < ⟨i + 1, hi⟩ by simp) jMax jMin))
  have htn : ∀ i : Fin N₀, top i < n := fun i ↦ (a (blkIdx i jMax)).isLt
  have hsum_le : ∑ i : Fin N₀, (top i - bot i) ≤ n :=
    sum_sub_le_of_lt_succ hN bot top hbt hlt_succ htn
  let I : Finset (Fin N₀) := Finset.univ.filter (fun i : Fin N₀ ↦ top i - bot i ≤ W)
  have hI_card : N₀ ≤ 2 * I.card := by
    let Ic := Iᶜ
    have hcard_sum : I.card + Ic.card = N₀ := by
      rw [Finset.card_add_card_compl, Fintype.card_fin]
    have hIc_le : Ic.card * (W + 1) ≤ n := by
      have h1 : ∀ i ∈ Ic, W + 1 ≤ top i - bot i := fun i hi ↦ by
        simp only [Ic, Finset.mem_compl, I, Finset.mem_filter, Finset.mem_univ, true_and,
          not_le] at hi
        omega
      calc
        Ic.card * (W + 1)
            = ∑ _i ∈ Ic, (W + 1) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ i ∈ Ic, (top i - bot i) := Finset.sum_le_sum h1
        _ ≤ ∑ i : Fin N₀, (top i - bot i) :=
          Finset.sum_le_univ_sum_of_nonneg (fun _ ↦ Nat.zero_le _)
        _ ≤ n := hsum_le
    have hdiv_lt : 2 * n < N₀ * (W + 1) := by
      have hmod : 2 * n = N₀ * W + (2 * n) % N₀ := (Nat.div_add_mod (2 * n) N₀).symm
      have hmod_lt : (2 * n) % N₀ < N₀ := Nat.mod_lt (2 * n) hN
      nlinarith
    have hmul_lt : 2 * Ic.card * (W + 1) < N₀ * (W + 1) := by nlinarith
    have hIc_lt : 2 * Ic.card < N₀ := Nat.lt_of_mul_lt_mul_right hmul_lt
    omega
  have hI_pos : 0 < I.card := by omega
  let ι : Fin I.card ↪o Fin N₀ := I.orderEmbOfFin rfl
  let pVal (j : Fin (2 * r - 1)) (u : Fin I.card) : Fin m := posOf (blkIdx (ι u) j)
  have hpVal_inj : ∀ j : Fin (2 * r - 1), Function.Injective (pVal j) := fun j u v huv ↦
    ι.injective (blkIdx_injective (posOf.injective huv)).1
  let q : Fin (2 * r - 1) → Equiv.Perm (Fin I.card) :=
    fun j ↦ (PatternPerm.ofTuple hI_pos (pVal j) (hpVal_inj j)).perm
  let τ : Fin (2 * r - 1) → Equiv.Perm (Fin I.card) := fun j ↦ (q j).symm
  obtain ⟨J, k, s, hJ_card, hs_inj, hs_sub, hI_le, _⟩ := lemma_bukh_zhou hr τ
  have hN_le : N₀ ≤ 2 * k ^ Nat.choose (2 * r - 1) r := le_trans hI_card (by omega)
  let jEmb : Fin r ↪o Fin (2 * r - 1) := J.orderEmbOfFin hJ_card
  have he_mono : ∀ j' : Fin r, StrictMono (fun u : Fin k ↦ pVal (jEmb j') (s u)) := by
    intro j' u v huv
    have hj_mem : jEmb j' ∈ J := J.orderEmbOfFin_mem hJ_card j'
    have hq_iso : IsOrderIsomorphic (q (jEmb j')) (pVal (jEmb j')) :=
      PatternPerm.isOrderIsomorphic_ofTuple hI_pos (pVal (jEmb j')) (hpVal_inj (jEmb j'))
    have hs_lt : (τ (jEmb j')).symm (s u) < (τ (jEmb j')).symm (s v) :=
      hs_sub (jEmb j') hj_mem huv
    have hq_lt : q (jEmb j') (s u) < q (jEmb j') (s v) := by
      simpa [τ] using hs_lt
    exact (hq_iso (s u) (s v)).mp hq_lt
  let e : Fin r → (Fin k ↪o Fin m) :=
    fun j' ↦ OrderEmbedding.ofStrictMono (fun u ↦ pVal (jEmb j') (s u)) (he_mono j')
  have he_twins : AreRTwins (fun x ↦ (f x : ℤ)) e := by
    refine ⟨fun j₁ j₂ hne ↦ ?_, fun j₁ j₂ u v ↦ ?_⟩
    · change Disjoint (Set.range (e j₁)) (Set.range (e j₂))
      rw [Set.disjoint_left]
      rintro x ⟨u, rfl⟩ ⟨v, hv⟩
      have hblk := (blkIdx_injective (posOf.injective hv)).2
      exact hne (jEmb.injective hblk.symm)
    · have hval_eq : ∀ (j' : Fin r) (w : Fin k),
          (f (e j' w) : ℤ) = (a (blkIdx (ι (s w)) (jEmb j')) : ℤ) := fun j' w ↦ by
        simp [e, pVal, hpos_spec]
      dsimp only
      rw [hval_eq j₁ u, hval_eq j₁ v, hval_eq j₂ u, hval_eq j₂ v]
      have hcmp : ∀ j' : Fin r,
          (a (blkIdx (ι (s u)) (jEmb j')) : ℤ) < (a (blkIdx (ι (s v)) (jEmb j')) : ℤ) ↔
            ι (s u) < ι (s v) := fun j' ↦ by
        rw [Int.ofNat_lt, ← Fin.lt_def, a.lt_iff_lt]
        rcases lt_trichotomy (ι (s u)) (ι (s v)) with hlt | heq | hgt
        · exact iff_of_true (blkIdx_lt_of_lt hlt _ _) hlt
        · have huv_eq : u = v := hs_inj (ι.injective heq)
          subst huv_eq
          simp
        · constructor
          · intro hlt'
            have hrev : blkIdx (ι (s v)) (jEmb j') < blkIdx (ι (s u)) (jEmb j') :=
              blkIdx_lt_of_lt hgt _ _
            exact absurd (lt_trans hlt' hrev) (lt_irrefl _)
          · intro hlt'
            exact absurd (lt_trans hlt' hgt) (lt_irrefl _)
      exact (hcmp j₁).trans (hcmp j₂).symm
  have he_narrow : AreNarrowRTwins (fun x ↦ (f x : ℤ)) (W : ℤ) e := by
    rw [areNarrowRTwins_iff_sub_le hr]
    refine ⟨he_twins, fun u j₁ j₂ ↦ ?_⟩
    have hi_mem : ι (s u) ∈ I := I.orderEmbOfFin_mem rfl (s u)
    have hwidth : top (ι (s u)) - bot (ι (s u)) ≤ W :=
      (Finset.mem_filter.mp hi_mem).2
    have hv₁ : (f (e j₁ u) : ℕ) ≤ top (ι (s u)) := by
      simpa [e, pVal, hpos_spec] using hle_top (ι (s u)) (jEmb j₁)
    have hv₂ : bot (ι (s u)) ≤ (f (e j₂ u) : ℕ) := by
      simpa [e, pVal, hpos_spec] using hbot_le (ι (s u)) (jEmb j₂)
    omega
  exact ⟨k, e, hN_le, he_narrow⟩

end BlockExtraction

section IteratedExtraction

private def colMin {n k r : ℕ} (hr : 0 < r) (π : Fin n → ℤ)
    (e : Fin r → (Fin k ↪o Fin n)) (i : Fin k) : ℤ :=
  (Finset.univ.image (fun j : Fin r ↦ π (e j i))).min'
    ⟨π (e ⟨0, hr⟩ i), Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩

private lemma colMin_le {n k r : ℕ} (hr : 0 < r) (π : Fin n → ℤ)
    (e : Fin r → (Fin k ↪o Fin n)) (i : Fin k) (j : Fin r) :
    colMin hr π e i ≤ π (e j i) :=
  Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))

private lemma le_colMin_add_of_areNarrowRTwins {n k r : ℕ} (hr : 0 < r) {π : Fin n → ℤ} {w : ℤ}
    {e : Fin r → (Fin k ↪o Fin n)} (he : AreNarrowRTwins π w e) (i : Fin k) (j : Fin r) :
    π (e j i) ≤ colMin hr π e i + w := by
  have hmem : colMin hr π e i ∈ Finset.univ.image (fun j' : Fin r ↦ π (e j' i)) :=
    Finset.min'_mem _ _
  rw [Finset.mem_image] at hmem
  obtain ⟨j₀, -, hj₀⟩ := hmem
  have hsub := ((areNarrowRTwins_iff_sub_le hr π w e).mp he).2 i j j₀
  rw [hj₀] at hsub
  omega

private structure StepState {n : ℕ} (σ : Equiv.Perm (Fin n)) (r W s : ℕ) where
  e : Fin r → (Fin s ↪o Fin n)
  P : Finset (Fin n)
  narrow : AreNarrowRTwins (fun x ↦ (σ x : ℤ)) (W : ℤ) e
  pos_lt : ∀ j : Fin r, ∀ i : Fin s, ∀ p ∈ P, e j i < p
  val_sep : ∀ (hr : 0 < r) (i : Fin s), ∀ p ∈ P,
    (σ p : ℤ) < colMin hr (fun x ↦ (σ x : ℤ)) e i - (W : ℤ) ∨
      colMin hr (fun x ↦ (σ x : ℤ)) e i + (W : ℤ) < (σ p : ℤ)

private def StepState.recast {n r W s s' : ℕ} (h : s = s') {σ : Equiv.Perm (Fin n)}
    (st : StepState σ r W s) : StepState σ r W s' :=
  h ▸ st

private lemma StepState.P_recast {n r W s s' : ℕ} (h : s = s') {σ : Equiv.Perm (Fin n)}
    (st : StepState σ r W s) : (st.recast h).P = st.P := by
  cases h
  rfl

private def stepStateZero {n : ℕ} (σ : Equiv.Perm (Fin n)) (r W : ℕ) :
    StepState σ r W 0 where
  e := fun _ ↦ ⟨⟨Fin.elim0, fun a ↦ a.elim0⟩, fun {a} ↦ a.elim0⟩
  P := Finset.univ
  narrow := by
    refine ⟨⟨fun j₁ j₂ _ ↦ ?_, fun _ _ a ↦ a.elim0⟩, fun a ↦ a.elim0⟩
    change Disjoint (Set.range (Fin.elim0 : Fin 0 → Fin n))
      (Set.range (Fin.elim0 : Fin 0 → Fin n))
    rw [Set.disjoint_left]
    rintro x ⟨a, _⟩
    exact a.elim0
  pos_lt := fun _ a ↦ a.elim0
  val_sep := fun _ a ↦ a.elim0

private lemma stepState_concat {n r N₀ W s k_step : ℕ} (hr : 1 ≤ r) (hN : 1 ≤ N₀)
    (hW : W = 2 * n / N₀) (hkW : k_step * (2 * W + 1) ≤ N₀)
    (hkR : 2 * k_step ^ Nat.choose (2 * r - 1) r ≤ N₀)
    {σ : Equiv.Perm (Fin n)} (st : StepState σ r W s)
    (hrem : (2 * r - 1) * N₀ ≤ st.P.card) :
    ∃ st' : StepState σ r W (s + k_step), st.P.card - 2 * r * N₀ ≤ st'.P.card := by
  classical
  let π : Fin n → ℤ := fun x ↦ (σ x : ℤ)
  let gP : Fin st.P.card ↪o Fin n := st.P.orderEmbOfFin rfl
  let gA : Fin ((2 * r - 1) * N₀) ↪o Fin n := (Fin.castLEOrderEmb hrem).trans gP
  have hgA_mem : ∀ x, gA x ∈ st.P := fun x ↦ st.P.orderEmbOfFin_mem rfl _
  have hf_inj : Function.Injective (σ ∘ gA) := σ.injective.comp gA.injective
  obtain ⟨k_raw, e₂_loc, hN_le, he₂_loc⟩ := exists_narrowRTwins_of_subseq hr hN hf_inj
  simp only [Function.comp_apply] at he₂_loc
  rw [← hW] at he₂_loc
  have hk_le : k_step ≤ k_raw := by
    have hR_pos : 0 < Nat.choose (2 * r - 1) r := Nat.choose_pos (by omega)
    have hpow : k_step ^ Nat.choose (2 * r - 1) r ≤ k_raw ^ Nat.choose (2 * r - 1) r := by
      omega
    by_contra hlt
    push Not at hlt
    have hstrict : k_raw ^ Nat.choose (2 * r - 1) r < k_step ^ Nat.choose (2 * r - 1) r :=
      Nat.pow_lt_pow_left hlt hR_pos.ne'
    omega
  let e₂ : Fin r → (Fin k_step ↪o Fin n) :=
    fun j ↦ ((Fin.castLEOrderEmb hk_le).trans (e₂_loc j)).trans gA
  have he₂_mem : ∀ j i, e₂ j i ∈ st.P := fun j i ↦ hgA_mem _
  have he₂_narrow : AreNarrowRTwins π (W : ℤ) e₂ := by
    rw [areNarrowRTwins_iff_sub_le hr] at he₂_loc ⊢
    refine ⟨⟨fun j₁ j₂ hne ↦ ?_, fun j₁ j₂ u v ↦ ?_⟩, fun u j₁ j₂ ↦ ?_⟩
    · change Disjoint (Set.range (e₂ j₁)) (Set.range (e₂ j₂))
      rw [Set.disjoint_left]
      rintro x ⟨u, rfl⟩ ⟨v, hv⟩
      have hloc : e₂_loc j₁ (Fin.castLE hk_le u) = e₂_loc j₂ (Fin.castLE hk_le v) :=
        gA.injective hv.symm
      exact (he₂_loc.1.1 hne).le_bot ⟨⟨_, rfl⟩, ⟨_, hloc.symm⟩⟩
    · exact he₂_loc.1.2 j₁ j₂ (Fin.castLE hk_le u) (Fin.castLE hk_le v)
    · exact he₂_loc.2 (Fin.castLE hk_le u) j₁ j₂
  have hpos : ∀ j₁ j₂ : Fin r, ∀ i₁ : Fin s, ∀ i₂ : Fin k_step, st.e j₁ i₁ < e₂ j₂ i₂ :=
    fun j₁ j₂ i₁ i₂ ↦ st.pos_lt j₁ i₁ _ (he₂_mem j₂ i₂)
  have hval : ∀ (i₁ : Fin s) (i₂ : Fin k_step),
      (∀ j₁ j₂ : Fin r, π (e₂ j₂ i₂) < π (st.e j₁ i₁)) ∨
        (∀ j₁ j₂ : Fin r, π (st.e j₁ i₁) < π (e₂ j₂ i₂)) := by
    intro i₁ i₂
    let j₀ : Fin r := ⟨0, hr⟩
    let m₁ := colMin hr π st.e i₁
    have hsep₀ := st.val_sep hr i₁ (e₂ j₀ i₂) (he₂_mem j₀ i₂)
    change π (e₂ j₀ i₂) < m₁ - (W : ℤ) ∨ m₁ + (W : ℤ) < π (e₂ j₀ i₂) at hsep₀
    rcases hsep₀ with hbelow | habove
    · left
      intro j₁ j₂
      have hdiff : π (e₂ j₂ i₂) - π (e₂ j₀ i₂) ≤ (W : ℤ) :=
        ((areNarrowRTwins_iff_sub_le hr π (W : ℤ) e₂).mp he₂_narrow).2 i₂ j₂ j₀
      have hm₁ : m₁ ≤ π (st.e j₁ i₁) := colMin_le hr π st.e i₁ j₁
      omega
    · right
      intro j₁ j₂
      have hm₁ : π (st.e j₁ i₁) ≤ m₁ + (W : ℤ) :=
        le_colMin_add_of_areNarrowRTwins hr st.narrow i₁ j₁
      have hdiff : π (e₂ j₀ i₂) - π (e₂ j₂ i₂) ≤ (W : ℤ) :=
        ((areNarrowRTwins_iff_sub_le hr π (W : ℤ) e₂).mp he₂_narrow).2 i₂ j₀ j₂
      have hsep₂ := st.val_sep hr i₁ (e₂ j₂ i₂) (he₂_mem j₂ i₂)
      change π (e₂ j₂ i₂) < m₁ - (W : ℤ) ∨ m₁ + (W : ℤ) < π (e₂ j₂ i₂) at hsep₂
      rcases hsep₂ with hbad | hgood
      · exfalso
        have hW0 : (0 : ℤ) ≤ (W : ℤ) := Int.natCast_nonneg W
        omega
      · omega
  let e_new : Fin r → (Fin (s + k_step) ↪o Fin n) :=
    fun j ↦ concatOrderEmb (st.e j) (e₂ j) (hpos j j)
  have he_new_twins : AreRTwins π e_new := st.narrow.1.concat he₂_narrow.1 hpos hval
  have he_new_narrow : AreNarrowRTwins π (W : ℤ) e_new := by
    rw [areNarrowRTwins_iff_sub_le hr] at he₂_narrow ⊢
    refine ⟨he_new_twins, fun i j₁ j₂ ↦ ?_⟩
    cases i using Fin.addCases with
    | left i₁ =>
      simpa [e_new] using ((areNarrowRTwins_iff_sub_le hr π (W : ℤ) st.e).mp st.narrow).2 i₁ j₁ j₂
    | right i₂ =>
      simpa [e_new] using he₂_narrow.2 i₂ j₁ j₂
  let A_pos : Finset (Fin n) := Finset.univ.image gA
  let B_pos : Finset (Fin n) := st.P.filter (fun p ↦
    ∃ i : Fin k_step, colMin hr π e₂ i - (W : ℤ) ≤ π p ∧ π p ≤ colMin hr π e₂ i + (W : ℤ))
  let P_new : Finset (Fin n) := (st.P \ A_pos) \ B_pos
  have hP_new_sub : P_new ⊆ st.P :=
    Finset.Subset.trans Finset.sdiff_subset Finset.sdiff_subset
  have hpos_new : ∀ j : Fin r, ∀ i : Fin (s + k_step), ∀ p ∈ P_new, e_new j i < p := by
    intro j i p hp
    have hp_P : p ∈ st.P := hP_new_sub hp
    have hp_nA : p ∉ A_pos := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hp).1).2
    cases i using Fin.addCases with
    | left i₁ =>
      simpa [e_new] using st.pos_lt j i₁ p hp_P
    | right i₂ =>
      let iso := st.P.orderIsoOfFin rfl
      let b : Fin st.P.card := iso.symm ⟨p, hp_P⟩
      have hgb : gP b = p := by
        change st.P.orderEmbOfFin rfl (iso.symm ⟨p, hp_P⟩) = p
        rw [← Finset.coe_orderIsoOfFin_apply (s := st.P) (h := rfl)]
        simp [iso]
      have hb_ge : (2 * r - 1) * N₀ ≤ b.val := by
        by_contra hlt
        push Not at hlt
        have hpA : p ∈ A_pos := by
          refine Finset.mem_image.mpr ⟨⟨b.val, hlt⟩, Finset.mem_univ _, ?_⟩
          simpa [gA, gP] using hgb
        exact hp_nA hpA
      have ha_lt : ((e₂_loc j (Fin.castLE hk_le i₂)).val : ℕ) < b.val :=
        lt_of_lt_of_le (e₂_loc j (Fin.castLE hk_le i₂)).isLt hb_ge
      have hidx_lt :
          Fin.castLE hrem (e₂_loc j (Fin.castLE hk_le i₂)) < b := Fin.lt_def.mpr ha_lt
      simpa [e_new, e₂, gA, hgb] using gP.strictMono hidx_lt
  have hval_new : ∀ (hr' : 0 < r) (i : Fin (s + k_step)), ∀ p ∈ P_new,
      π p < colMin hr' π e_new i - (W : ℤ) ∨
        colMin hr' π e_new i + (W : ℤ) < π p := by
    intro hr' i p hp
    have hp_P : p ∈ st.P := hP_new_sub hp
    have hp_nB : p ∉ B_pos := (Finset.mem_sdiff.mp hp).2
    cases i using Fin.addCases with
    | left i₁ =>
      have hcol : colMin hr' π e_new (Fin.castAdd k_step i₁) = colMin hr' π st.e i₁ := by
        simp [colMin, e_new]
      rw [hcol]
      exact st.val_sep hr' i₁ p hp_P
    | right i₂ =>
      have hcol : colMin hr' π e_new (Fin.natAdd s i₂) = colMin hr π e₂ i₂ := by
        simp [colMin, e_new]
      rw [hcol]
      simp only [B_pos, Finset.mem_filter, hp_P, true_and, not_exists, not_and, not_le] at hp_nB
      by_cases h1 : colMin hr π e₂ i₂ - (W : ℤ) ≤ π p
      · right; exact hp_nB i₂ h1
      · left; omega
  have hA_card : A_pos.card ≤ (2 * r - 1) * N₀ :=
    Finset.card_image_le.trans (by simp)
  have hB_card : B_pos.card ≤ k_step * (2 * W + 1) := by
    let F : Fin k_step → Finset (Fin n) := fun i ↦
      st.P.filter (fun p ↦ colMin hr π e₂ i - (W : ℤ) ≤ π p ∧ π p ≤ colMin hr π e₂ i + (W : ℤ))
    have hsub : B_pos ⊆ Finset.univ.biUnion F := by
      intro p hp
      obtain ⟨hpP, i, hi⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hpP, hi⟩⟩
    have hFi : ∀ i : Fin k_step, (F i).card ≤ 2 * W + 1 := fun i ↦ by
      let m₂ := colMin hr π e₂ i
      let I_i : Finset ℤ := Finset.Icc (m₂ - (W : ℤ)) (m₂ + (W : ℤ))
      have hinj : Finset.card (F i) ≤ I_i.card := by
        refine Finset.card_le_card_of_injOn π (fun p hp ↦ ?_) (fun p _ q _ hpq ↦ σ.injective
          (Fin.ext (Int.ofNat.inj hpq)))
        have hmem := (Finset.mem_filter.mp hp).2
        exact Finset.mem_Icc.mpr hmem
      have hIcc : I_i.card = 2 * W + 1 := by
        dsimp [I_i]
        rw [Int.card_Icc]
        omega
      omega
    calc
      B_pos.card
          ≤ (Finset.univ.biUnion F).card := Finset.card_le_card hsub
      _ ≤ ∑ i : Fin k_step, (F i).card := Finset.card_biUnion_le
      _ ≤ ∑ _i : Fin k_step, (2 * W + 1) := Finset.sum_le_sum (fun i _ ↦ hFi i)
      _ = k_step * (2 * W + 1) := by simp
  have hP_card : st.P.card - 2 * r * N₀ ≤ P_new.card := by
    have hcov : st.P ⊆ P_new ∪ (A_pos ∪ B_pos) := by
      intro p hp
      by_cases hpA : p ∈ A_pos
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ hpA)
      · by_cases hpB : p ∈ B_pos
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ hpB)
        · exact Finset.mem_union_left _
            (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hp, hpA⟩, hpB⟩)
    have hle : st.P.card ≤ P_new.card + A_pos.card + B_pos.card := by
      calc
        st.P.card
            ≤ (P_new ∪ (A_pos ∪ B_pos)).card := Finset.card_le_card hcov
        _ ≤ P_new.card + (A_pos ∪ B_pos).card := Finset.card_union_le _ _
        _ ≤ P_new.card + (A_pos.card + B_pos.card) :=
          Nat.add_le_add_left (Finset.card_union_le _ _) _
        _ = P_new.card + A_pos.card + B_pos.card := by ring
    have h2r : (2 * r - 1) * N₀ + N₀ = 2 * r * N₀ := by
      calc
        (2 * r - 1) * N₀ + N₀ = ((2 * r - 1) + 1) * N₀ := by ring
        _ = 2 * r * N₀ := by rw [Nat.sub_add_cancel (by omega)]
    omega
  exact ⟨⟨e_new, P_new, he_new_narrow, hpos_new, hval_new⟩, hP_card⟩

/-- Multi-step concatenated extraction: if `k_step * (2 * (2 * n / N₀) + 1) ≤ N₀`,
`2 * k_step ^ choose (2 * r - 1) r ≤ N₀`, and `t * (2 * r * N₀) ≤ n`, then every permutation of
`Fin n` contains $r$-twins of length `t * k_step`. -/
theorem containsRTwins_of_iterated_narrow {n r N₀ k_step t : ℕ} (hr : 1 ≤ r) (hN : 1 ≤ N₀)
    (hkW : k_step * (2 * (2 * n / N₀) + 1) ≤ N₀)
    (hkR : 2 * k_step ^ Nat.choose (2 * r - 1) r ≤ N₀)
    (ht : t * (2 * r * N₀) ≤ n) (σ : Equiv.Perm (Fin n)) :
    ContainsRTwins σ r (t * k_step) := by
  let W := 2 * n / N₀
  have hind : ∀ m ≤ t, ∃ st : StepState σ r W (m * k_step),
      n - m * (2 * r * N₀) ≤ st.P.card := by
    intro m hm
    induction m with
    | zero =>
      refine ⟨(stepStateZero σ r W).recast (by simp), ?_⟩
      rw [StepState.P_recast]
      simp [stepStateZero]
    | succ m ih =>
      obtain ⟨st, hP⟩ := ih (Nat.le_of_succ_le hm)
      have hrem : (2 * r - 1) * N₀ ≤ st.P.card := by
        have hm1 : (m + 1) * (2 * r * N₀) ≤ n :=
          le_trans (Nat.mul_le_mul_right _ hm) ht
        have hstep : m * (2 * r * N₀) + 2 * r * N₀ = (m + 1) * (2 * r * N₀) := by ring
        have h2r : (2 * r - 1) * N₀ ≤ 2 * r * N₀ :=
          Nat.mul_le_mul_right N₀ (by omega)
        omega
      obtain ⟨st', hP'⟩ := stepState_concat hr hN rfl hkW hkR st hrem
      refine ⟨st'.recast (Nat.add_one_mul m k_step).symm, ?_⟩
      rw [StepState.P_recast]
      have hstep : (m + 1) * (2 * r * N₀) = m * (2 * r * N₀) + 2 * r * N₀ := by ring
      rw [hstep]
      omega
  obtain ⟨st, -⟩ := hind t le_rfl
  rw [← containsRTwins_perm_val_iff σ,
    ← containsRTwins_comp_strictMono (f := Int.ofNat) (fun _ _ h ↦ Int.ofNat_lt.mpr h)]
  exact ⟨st.e, st.narrow.1⟩

/-- Consequent lower bound on `minTwinLength r n` from `containsRTwins_of_iterated_narrow`. -/
theorem le_minTwinLength_of_iterated_narrow {n r N₀ k_step t : ℕ} (hr : 1 ≤ r) (hN : 1 ≤ N₀)
    (hkW : k_step * (2 * (2 * n / N₀) + 1) ≤ N₀)
    (hkR : 2 * k_step ^ Nat.choose (2 * r - 1) r ≤ N₀)
    (ht : t * (2 * r * N₀) ≤ n) :
    t * k_step ≤ minTwinLength r n :=
  (le_minTwinLength_iff hr).mpr fun σ ↦
    containsRTwins_of_iterated_narrow hr hN hkW hkR ht σ

end IteratedExtraction

section MainLowerBound

private lemma three_le_choose_two_mul_sub_one {r : ℕ} (hr : 2 ≤ r) :
    3 ≤ Nat.choose (2 * r - 1) r := by
  rcases (by omega : r = 2 ∨ 3 ≤ r) with rfl | hr3
  · decide
  · have hsub1 : Nat.choose (2 * r - 1) r =
        Nat.choose (2 * r - 2) (r - 1) + Nat.choose (2 * r - 2) r := by
      have h1 : 2 * r - 1 = (2 * r - 2) + 1 := by omega
      have hr1 : r = (r - 1) + 1 := by omega
      rw [h1, hr1, Nat.choose_succ_succ, Nat.succ_eq_add_one, ← hr1]
    have hsub2 : Nat.choose (2 * r - 2) (r - 1) =
        Nat.choose (2 * r - 3) (r - 2) + Nat.choose (2 * r - 3) (r - 1) := by
      have h2 : 2 * r - 2 = (2 * r - 3) + 1 := by omega
      have hr2 : r - 1 = (r - 2) + 1 := by omega
      rw [h2, hr2, Nat.choose_succ_succ, Nat.succ_eq_add_one, ← hr2]
    have hc1 : 1 ≤ Nat.choose (2 * r - 3) (r - 2) := Nat.choose_pos (by omega)
    have hc2 : 1 ≤ Nat.choose (2 * r - 3) (r - 1) := Nat.choose_pos (by omega)
    have hc3 : 1 ≤ Nat.choose (2 * r - 2) r := Nat.choose_pos (by omega)
    omega

/-- Explicit deterministic lower bound on `minTwinLength r n` for `r ≥ 2` and sufficiently large
`n`: for every `n ≥ (max (4 * r) 36) ^ (2 * R - 1)` with `R = choose (2 * r - 1) r`,
`n ^ (R / (2 * R - 1)) ≤ 144 * r * minTwinLength r n`. -/
theorem minTwinLength_lower_bound_explicit (r n : ℕ) (hr : 2 ≤ r)
    (hn : (max (4 * r) 36) ^ (2 * Nat.choose (2 * r - 1) r - 1) ≤ n) :
    (n : ℝ) ^ ((Nat.choose (2 * r - 1) r : ℝ) / (2 * (Nat.choose (2 * r - 1) r : ℝ) - 1)) ≤
      144 * (r : ℝ) * (minTwinLength r n : ℝ) := by
  set R := Nat.choose (2 * r - 1) r
  have hR3 : 3 ≤ R := three_le_choose_two_mul_sub_one hr
  have hr1 : 1 ≤ r := by omega
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
  have hden_pos : (0 : ℝ) < 2 * (R : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR3
    linarith
  set α : ℝ := (R : ℝ) / (2 * (R : ℝ) - 1)
  set β : ℝ := ((R : ℝ) - 1) / (2 * (R : ℝ) - 1)
  set γ : ℝ := 1 / (2 * (R : ℝ) - 1)
  have hα_pos : 0 < α := div_pos hR_pos hden_pos
  have hγ_pos : 0 < γ := div_pos zero_lt_one hden_pos
  have hγ_le_β : γ ≤ β := by
    apply div_le_div_of_nonneg_right _ hden_pos.le
    have : (3 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR3
    linarith
  have hγ_le_α : γ ≤ α := by
    apply div_le_div_of_nonneg_right _ hden_pos.le
    have : (3 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR3
    linarith
  have hαβ : α + β = 1 := by
    dsimp [α, β]
    rw [← add_div, show (R : ℝ) + ((R : ℝ) - 1) = 2 * (R : ℝ) - 1 by ring,
      div_self hden_pos.ne']
  have hγβ : γ + β = α := by
    dsimp [α, β, γ]
    rw [← add_div]
    congr 1
    ring
  have hγR : γ * (R : ℝ) = α := by
    dsimp [α, γ]
    ring
  set B : ℕ := max (4 * r) 36
  have hB36 : 36 ≤ B := le_max_right _ _
  have hB4r : 4 * r ≤ B := le_max_left _ _
  have h36_le_n : 36 ≤ n := by
    have hB1 : 36 ≤ B ^ 1 := by simpa using hB36
    have hpow : B ^ 1 ≤ B ^ (2 * R - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    exact le_trans hB1 (le_trans hpow hn)
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hB_le_Z : (B : ℝ) ≤ (n : ℝ) ^ γ := by
    have hBn : (B : ℝ) ^ (2 * R - 1 : ℕ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hexp : ((2 * R - 1 : ℕ) : ℝ) = 2 * (R : ℝ) - 1 := by
      have h1 : 1 ≤ 2 * R := by omega
      rw [Nat.cast_sub h1, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    have hrpow : ((B : ℝ) ^ (2 * R - 1 : ℕ)) ^ γ ≤ (n : ℝ) ^ γ :=
      Real.rpow_le_rpow (by positivity) hBn hγ_pos.le
    rw [← Real.rpow_natCast, hexp, ← Real.rpow_mul (by positivity)] at hrpow
    have hmul : (2 * (R : ℝ) - 1) * γ = 1 := by
      dsimp [γ]
      field_simp
    rw [hmul, Real.rpow_one] at hrpow
    exact hrpow
  have h36_le_Z : (36 : ℝ) ≤ (n : ℝ) ^ γ :=
    le_trans (by exact_mod_cast hB36) hB_le_Z
  have hZ_le_Y : (n : ℝ) ^ γ ≤ (n : ℝ) ^ β :=
    Real.rpow_le_rpow_of_exponent_le hn_ge1 hγ_le_β
  have h4r_le_Y : 4 * (r : ℝ) ≤ (n : ℝ) ^ β := by
    have hB_real : 4 * (r : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB4r
    exact le_trans (le_trans hB_real hB_le_Z) hZ_le_Y
  have h1_le_Y : (1 : ℝ) ≤ (n : ℝ) ^ β := by
    have : (36 : ℝ) ≤ (n : ℝ) ^ β := le_trans h36_le_Z hZ_le_Y
    linarith
  have h2_le_X : (2 : ℝ) ≤ (n : ℝ) ^ α := by
    have hZ_le_X : (n : ℝ) ^ γ ≤ (n : ℝ) ^ α :=
      Real.rpow_le_rpow_of_exponent_le hn_ge1 hγ_le_α
    linarith
  set N₀ : ℕ := Nat.floor ((n : ℝ) ^ α)
  set k_step : ℕ := Nat.floor ((n : ℝ) ^ γ / 18)
  set t : ℕ := n / (2 * r * N₀)
  set W : ℕ := 2 * n / N₀
  have hN₀_ge2 : 2 ≤ N₀ := Nat.le_floor (by exact_mod_cast h2_le_X)
  have hN₀_ge1 : 1 ≤ N₀ := by omega
  have hN₀_le : (N₀ : ℝ) ≤ (n : ℝ) ^ α := Nat.floor_le (by positivity)
  have hN₀_gt : (n : ℝ) ^ α - 1 < (N₀ : ℝ) := Nat.sub_one_lt_floor _
  have hX_half_le_N₀ : (n : ℝ) ^ α / 2 ≤ (N₀ : ℝ) := by linarith
  have hk_le : (k_step : ℝ) ≤ (n : ℝ) ^ γ / 18 := Nat.floor_le (by positivity)
  have hk_gt : (n : ℝ) ^ γ / 18 - 1 < (k_step : ℝ) := Nat.sub_one_lt_floor _
  have hk_ge_36 : (n : ℝ) ^ γ / 36 ≤ (k_step : ℝ) := by linarith
  have hXY_eq : (n : ℝ) ^ α * (n : ℝ) ^ β = (n : ℝ) := by
    rw [← Real.rpow_add hn_pos, hαβ, Real.rpow_one]
  have hZY_eq : (n : ℝ) ^ γ * (n : ℝ) ^ β = (n : ℝ) ^ α := by
    rw [← Real.rpow_add hn_pos, hγβ]
  have hZR_eq : ((n : ℝ) ^ γ) ^ (R : ℝ) = (n : ℝ) ^ α := by
    rw [← Real.rpow_mul hn_pos.le, hγR]
  have hW_le : (W : ℝ) ≤ 4 * (n : ℝ) ^ β := by
    have hdiv : (W : ℝ) ≤ 2 * (n : ℝ) / (N₀ : ℝ) := by
      have := Nat.cast_div_le (m := 2 * n) (n := N₀) (α := ℝ)
      simpa [W] using this
    have hN₀_pos : (0 : ℝ) < (N₀ : ℝ) := by positivity
    have h1 : 2 * (n : ℝ) / (N₀ : ℝ) ≤ 2 * (n : ℝ) / ((n : ℝ) ^ α / 2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hX_half_le_N₀
    have h2 : 2 * (n : ℝ) / ((n : ℝ) ^ α / 2) = 4 * (n : ℝ) ^ β := by
      have hXpos : (0 : ℝ) < (n : ℝ) ^ α := by positivity
      calc
        2 * (n : ℝ) / ((n : ℝ) ^ α / 2)
            = 4 * ((n : ℝ) ^ α * (n : ℝ) ^ β) / (n : ℝ) ^ α := by rw [hXY_eq]; ring
        _ = 4 * (n : ℝ) ^ β := by field_simp
    exact le_trans hdiv (le_trans h1 h2.le)
  have hkW : k_step * (2 * W + 1) ≤ N₀ := by
    have hreal : ((k_step * (2 * W + 1) : ℕ) : ℝ) ≤ (N₀ : ℝ) := by
      have h2W1 : (2 * (W : ℝ) + 1) ≤ 9 * (n : ℝ) ^ β := by linarith
      calc
        ((k_step * (2 * W + 1) : ℕ) : ℝ)
            = (k_step : ℝ) * (2 * (W : ℝ) + 1) := by push_cast; ring
        _ ≤ ((n : ℝ) ^ γ / 18) * (9 * (n : ℝ) ^ β) :=
          mul_le_mul hk_le h2W1 (by positivity) (by positivity)
        _ = ((n : ℝ) ^ γ * (n : ℝ) ^ β) / 2 := by ring
        _ = (n : ℝ) ^ α / 2 := by rw [hZY_eq]
        _ ≤ (N₀ : ℝ) := hX_half_le_N₀
    exact_mod_cast hreal
  have hkR : 2 * k_step ^ R ≤ N₀ := by
    have hreal : ((2 * k_step ^ R : ℕ) : ℝ) ≤ (N₀ : ℝ) := by
      have hk4 : (k_step : ℝ) ≤ (n : ℝ) ^ γ / 4 := by
        linarith [show (0 : ℝ) ≤ (n : ℝ) ^ γ by positivity]
      have h4R : (4 : ℝ) ≤ (4 : ℝ) ^ R := by
        have h1 : (4 : ℝ) ^ 1 ≤ (4 : ℝ) ^ R :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        simpa using h1
      have hpow : (k_step : ℝ) ^ R ≤ ((n : ℝ) ^ γ / 4) ^ R :=
        pow_le_pow_left₀ (by positivity) hk4 R
      calc
        ((2 * k_step ^ R : ℕ) : ℝ)
            = 2 * (k_step : ℝ) ^ R := by push_cast; ring
        _ ≤ 2 * ((n : ℝ) ^ γ / 4) ^ R := by gcongr
        _ = 2 * (((n : ℝ) ^ γ) ^ (R : ℝ) / (4 : ℝ) ^ R) := by
          rw [div_pow, Real.rpow_natCast]
        _ = 2 * ((n : ℝ) ^ α / (4 : ℝ) ^ R) := by rw [hZR_eq]
        _ ≤ 2 * ((n : ℝ) ^ α / 4) := by gcongr
        _ = (n : ℝ) ^ α / 2 := by ring
        _ ≤ (N₀ : ℝ) := hX_half_le_N₀
    exact_mod_cast hreal
  have ht_mul : t * (2 * r * N₀) ≤ n := Nat.div_mul_le_self n (2 * r * N₀)
  have hmin : t * k_step ≤ minTwinLength r n :=
    le_minTwinLength_of_iterated_narrow hr1 hN₀_ge1 hkW hkR ht_mul
  have ht_ge : (n : ℝ) ^ β / (4 * (r : ℝ)) ≤ (t : ℝ) := by
    have hden : 0 < 2 * r * N₀ := by positivity
    have hdiv_lt : n < (t + 1) * (2 * r * N₀) := by
      have hmod : n = (2 * r * N₀) * t + n % (2 * r * N₀) :=
        (Nat.div_add_mod n (2 * r * N₀)).symm
      have hmlt : n % (2 * r * N₀) < 2 * r * N₀ := Nat.mod_lt n hden
      nlinarith
    have hdiv_real : (n : ℝ) < ((t : ℝ) + 1) * (2 * (r : ℝ) * (N₀ : ℝ)) := by
      exact_mod_cast hdiv_lt
    have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
    have hN₀_pos : (0 : ℝ) < (N₀ : ℝ) := by positivity
    have h1 : (n : ℝ) / (2 * (r : ℝ) * (N₀ : ℝ)) < (t : ℝ) + 1 :=
      (div_lt_iff₀ (by positivity)).mpr hdiv_real
    have h2 : (n : ℝ) / (2 * (r : ℝ) * (n : ℝ) ^ α) ≤ (n : ℝ) / (2 * (r : ℝ) * (N₀ : ℝ)) :=
      div_le_div_of_nonneg_left hn_pos.le (by positivity) (by gcongr)
    have h3 : (n : ℝ) / (2 * (r : ℝ) * (n : ℝ) ^ α) = (n : ℝ) ^ β / (2 * (r : ℝ)) := by
      have hXpos : (0 : ℝ) < (n : ℝ) ^ α := by positivity
      calc
        (n : ℝ) / (2 * (r : ℝ) * (n : ℝ) ^ α)
            = ((n : ℝ) ^ α * (n : ℝ) ^ β) / (2 * (r : ℝ) * (n : ℝ) ^ α) := by rw [hXY_eq]
        _ = (n : ℝ) ^ β / (2 * (r : ℝ)) := by field_simp
    have h4 : 1 ≤ (n : ℝ) ^ β / (4 * (r : ℝ)) := by
      rwa [one_le_div (by positivity)]
    have hhalf : (n : ℝ) ^ β / (2 * (r : ℝ)) = 2 * ((n : ℝ) ^ β / (4 * (r : ℝ))) := by ring
    linarith
  have hprod : (n : ℝ) ^ α ≤ 144 * (r : ℝ) * ((t * k_step : ℕ) : ℝ) := by
    have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
    have hmul : ((n : ℝ) ^ β / (4 * (r : ℝ))) * ((n : ℝ) ^ γ / 36) ≤ (t : ℝ) * (k_step : ℝ) :=
      mul_le_mul ht_ge hk_ge_36 (by positivity) (by positivity)
    have hlhs : ((n : ℝ) ^ β / (4 * (r : ℝ))) * ((n : ℝ) ^ γ / 36) =
        (n : ℝ) ^ α / (144 * (r : ℝ)) := by
      rw [div_mul_div_comm, mul_comm ((n : ℝ) ^ β) ((n : ℝ) ^ γ), hZY_eq]
      ring
    rw [hlhs] at hmul
    have hmul' : (n : ℝ) ^ α ≤ ((t : ℝ) * (k_step : ℝ)) * (144 * (r : ℝ)) :=
      (div_le_iff₀ (show (0 : ℝ) < 144 * (r : ℝ) by positivity)).mp hmul
    have hmul'' : (n : ℝ) ^ α ≤ 144 * (r : ℝ) * ((t : ℝ) * (k_step : ℝ)) := by linarith
    simpa [Nat.cast_mul, mul_assoc] using hmul''
  have hmin_real : ((t * k_step : ℕ) : ℝ) ≤ (minTwinLength r n : ℝ) := by exact_mod_cast hmin
  calc
    (n : ℝ) ^ α
        ≤ 144 * (r : ℝ) * ((t * k_step : ℕ) : ℝ) := hprod
    _ ≤ 144 * (r : ℝ) * (minTwinLength r n : ℝ) := by gcongr

/-- Unconditional deterministic lower bound valid for every `n : ℕ` and `r ≥ 2`. -/
theorem minTwinLength_lower_bound_all (r n : ℕ) (hr : 2 ≤ r) :
    (n : ℝ) ^ ((Nat.choose (2 * r - 1) r : ℝ) / (2 * (Nat.choose (2 * r - 1) r : ℝ) - 1)) ≤
      144 * (r : ℝ) * (minTwinLength r n : ℝ) +
        (((max (4 * r) 36 : ℕ) : ℝ) ^ Nat.choose (2 * r - 1) r) := by
  set R := Nat.choose (2 * r - 1) r
  set B : ℕ := max (4 * r) 36
  by_cases hn : B ^ (2 * R - 1) ≤ n
  · have h := minTwinLength_lower_bound_explicit r n hr hn
    have hB : (0 : ℝ) ≤ (B : ℝ) ^ R := by positivity
    linarith
  · push Not at hn
    have hR3 : 3 ≤ R := three_le_choose_two_mul_sub_one hr
    have hden_pos : (0 : ℝ) < 2 * (R : ℝ) - 1 := by
      have : (3 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR3
      linarith
    have hexp_nonneg : 0 ≤ (R : ℝ) / (2 * (R : ℝ) - 1) := by positivity
    have hn_le : (n : ℝ) ≤ (B : ℝ) ^ (2 * R - 1 : ℕ) := by exact_mod_cast hn.le
    have hrpow : (n : ℝ) ^ ((R : ℝ) / (2 * (R : ℝ) - 1)) ≤
        ((B : ℝ) ^ (2 * R - 1 : ℕ)) ^ ((R : ℝ) / (2 * (R : ℝ) - 1)) :=
      Real.rpow_le_rpow (Nat.cast_nonneg n) hn_le hexp_nonneg
    have hexp : ((2 * R - 1 : ℕ) : ℝ) = 2 * (R : ℝ) - 1 := by
      have h1 : 1 ≤ 2 * R := by omega
      rw [Nat.cast_sub h1, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    rw [← Real.rpow_natCast, hexp, ← Real.rpow_mul (by positivity)] at hrpow
    have hmul : (2 * (R : ℝ) - 1) * ((R : ℝ) / (2 * (R : ℝ) - 1)) = (R : ℝ) := by
      field_simp
    rw [hmul, Real.rpow_natCast] at hrpow
    have hnonneg : 0 ≤ 144 * (r : ℝ) * (minTwinLength r n : ℝ) := by positivity
    linarith

/-- Deterministic asymptotic lower bound on `minTwinLength r n` ($t^{(r)}(n) = \Omega(n^{R/(2R-1)})$
with $R = \binom{2r - 1}{r}$) for every `r ≥ 2`. -/
theorem minTwinLength_lower_bound (r : ℕ) (hr : 2 ≤ r) :
    (fun n : ℕ ↦ (n : ℝ) ^ ((Nat.choose (2 * r - 1) r : ℝ) /
      (2 * (Nat.choose (2 * r - 1) r : ℝ) - 1))) =O[Filter.atTop]
        (fun n : ℕ ↦ (minTwinLength r n : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound (144 * (r : ℝ)) ?_
  rw [Filter.eventually_atTop]
  refine ⟨(max (4 * r) 36) ^ (2 * Nat.choose (2 * r - 1) r - 1), fun n hn ↦ ?_⟩
  have h := minTwinLength_lower_bound_explicit r n hr hn
  have h1 : 0 ≤ (n : ℝ) ^ ((Nat.choose (2 * r - 1) r : ℝ) /
      (2 * (Nat.choose (2 * r - 1) r : ℝ) - 1)) := by positivity
  have h2 : 0 ≤ (minTwinLength r n : ℝ) := Nat.cast_nonneg _
  simpa only [Real.norm_eq_abs, abs_of_nonneg h1, abs_of_nonneg h2] using h

/-- Specialization of `minTwinLength_lower_bound` to `r = 2` ($t^{(2)}(n) = \Omega(n^{3/5})$). -/
theorem minTwinLength_two_lower_bound :
    (fun n : ℕ ↦ (n : ℝ) ^ ((3 : ℝ) / 5)) =O[Filter.atTop]
      (fun n : ℕ ↦ (minTwinLength 2 n : ℝ)) := by
  have h := minTwinLength_lower_bound 2 le_rfl
  have hchoose : Nat.choose (2 * 2 - 1) 2 = 3 := by decide
  simpa [hchoose, show (2 : ℝ) * 3 - 1 = 5 by norm_num] using h

/-- Non-vacuity check on `minTwinLength`: for every `r ≥ 1`, every permutation of `Fin r` has
`r`-twins of length `1`, and no longer `r`-twins, so `minTwinLength r r = 1`. -/
theorem minTwinLength_self_eq_one {r : ℕ} (hr : 1 ≤ r) : minTwinLength r r = 1 := by
  apply le_antisymm
  · have hmul := mul_minTwinLength_le r r
    nlinarith
  · rw [le_minTwinLength_iff hr]
    intro σ
    let e : Fin r → (Fin 1 ↪o Fin r) := fun j ↦
      OrderEmbedding.ofStrictMono (fun _ ↦ j) fun {a b} hab ↦ by
        rw [Subsingleton.elim a b] at hab
        exact absurd hab (lt_irrefl _)
    refine ⟨e, fun j₁ j₂ hne ↦ ?_, fun j₁ j₂ a b ↦ ?_⟩
    · change Disjoint (Set.range (e j₁)) (Set.range (e j₂))
      rw [Set.disjoint_left]
      rintro x ⟨_, rfl⟩ ⟨_, h⟩
      exact hne h.symm
    · rw [Subsingleton.elim a b]
      simp

end MainLowerBound

end Papers.arxiv_2107_06974
