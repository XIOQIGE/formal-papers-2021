module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonis Antonopoulos, Aris Pagourtzis,
   Stavros Petsalakis, Manolis Vasilakis, "Faster Algorithms for $k$-Subset Sum and Variations",
   arXiv:2112.04244, https://arxiv.org/abs/2112.04244. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.Query.Arith.FFT.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2112_04244.Defs
public import Papers.arxiv_2112_04244.Deterministic
public import Papers.arxiv_2112_04244.MultiDimFFT
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Deterministic Cardinality-Constrained $k$-Subset Sum

Formalizes Section 4.1 (`subsec:koiliaris_cardinality`, Algorithm 7 `CardDisjointSS`,
Theorem at `main.tex` L619–621) of Antonopoulos, Pagourtzis, Petsalakis, and Vasilakis,
*Faster Algorithms for $k$-Subset Sum and Variations* (`arXiv:2112.04244`, `main.tex`).

## Main definitions

* `cardKoiliarisB`: modulus parameter `b = max 1 ⌊(n^k * clog₂ n / c^k)^{1/(k+1)}⌋`.
* `cardDisjointSSLoop`, `cardDisjointSS`: Algorithm 7 (`main.tex` L642–658) in
  `FreeM (ArithQuery ℂ)`.

## Main results

* `mem_eval_cardDisjointSS_iff`: exact decision correctness of `CardDisjointSS`.
* `theorem_deterministic_kss_card` (`main.tex` L619–621): deterministic
  cardinality-constrained $k$-Subset Sum in `Õ((n^k c^{k^2})^{1/(k+1)} t^k)` arithmetic
  operations.
-/

public section

namespace Papers.arxiv_2112_04244

open Finset Cslib Cslib.Query Cslib.Query.ArithQuery

/-- Modulus parameter `b = max 1 ⌊(n^k * clog₂ n / c^k)^{1/(k+1)}⌋` for `CardDisjointSS`
(`main.tex` L649). -/
noncomputable def cardKoiliarisB (k n c : ℕ) : ℕ :=
  max 1 (Nat.floor (((n : ℝ) ^ k * (Nat.clog 2 n : ℝ) / (c : ℝ) ^ k) ^ ((1 : ℝ) / (k + 1))))

/-- `1 ≤ cardKoiliarisB k n c`. -/
theorem one_le_cardKoiliarisB (k n c : ℕ) : 1 ≤ cardKoiliarisB k n c := le_max_left _ _

/-- For `1 ≤ k`, `1 ≤ n`, `1 ≤ c`, `cardKoiliarisB k n c ≤ n`. -/
theorem cardKoiliarisB_le_self {k n c : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) (hc : 1 ≤ c) :
    cardKoiliarisB k n c ≤ n := by
  rw [cardKoiliarisB, max_le_iff]
  refine ⟨hn, Nat.floor_le_of_le ?_⟩
  have hc1 : (1 : ℝ) ≤ (c : ℝ) ^ k := one_le_pow₀ (by exact_mod_cast hc)
  have hdiv : (n : ℝ) ^ k * (Nat.clog 2 n : ℝ) / (c : ℝ) ^ k ≤
      (n : ℝ) ^ k * (Nat.clog 2 n : ℝ) :=
    div_le_self (by positivity) hc1
  have hclog : Nat.clog 2 n ≤ n := (Nat.clog_le_iff_le_pow one_lt_two).mpr Nat.lt_two_pow_self.le
  have hbase : (n : ℝ) ^ k * (Nat.clog 2 n : ℝ) / (c : ℝ) ^ k ≤ (n : ℝ) ^ (k + 1) := by
    refine hdiv.trans ?_
    rw [pow_succ]; gcongr
  calc ((n : ℝ) ^ k * (Nat.clog 2 n : ℝ) / (c : ℝ) ^ k) ^ ((1 : ℝ) / (k + 1))
      ≤ ((n : ℝ) ^ (k + 1)) ^ ((1 : ℝ) / (k + 1)) :=
        Real.rpow_le_rpow (by positivity) hbase (by positivity)
    _ = (n : ℝ) ^ (((k + 1 : ℕ) : ℝ) * ((1 : ℝ) / (k + 1))) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    _ = (n : ℝ) ^ (1 : ℝ) := by
        congr 1
        have hne : (k : ℝ) + 1 ≠ 0 := by positivity
        push_cast
        exact mul_one_div_cancel hne
    _ = (n : ℝ) := Real.rpow_one _

/-- Congruence-class fold for `CardDisjointSS`, retaining cardinality coordinates and
combining via `2k`-dimensional FFT (`main.tex` Algorithm 7, L650–656). -/
noncomputable def cardDisjointSSLoop (k : ℕ) (Z' : Finset ℕ) (t c' b : ℕ) :
    ℕ → FreeM (ArithQuery ℂ) (Finset (Fin (2 * k) → ℕ))
  | 0 => pure {0}
  | l + 1 => do
    let acc ← cardDisjointSSLoop k Z' t c' b l
    let Sl := Z'.filter fun x ↦ x % b = l
    let Ql := Sl.image (· / b)
    let RQ ← disjointSC k Ql (t / b)
    let Rl := (RQ.filter fun v ↦ ∀ i, unpackSnd v i ≤ c').image fun v ↦
      packPair (fun i ↦ unpackFst v i * b + unpackSnd v i * l) (unpackSnd v)
    mdFftSumset (packPair (fun _ : Fin k ↦ t) (fun _ : Fin k ↦ c')) acc Rl

/-- **Algorithm 7 (`CardDisjointSS`, `main.tex` L642–658)**: deterministic
cardinality-constrained `k`-Subset Sum. Uses effective cardinality cap `c' = min c |Z'|`
since no subset of `Z' = Z.filter (· ≤ t)` can exceed `|Z'|`. -/
noncomputable def cardDisjointSS (k : ℕ) (Z : Finset ℕ) (t c : ℕ) :
    FreeM (ArithQuery ℂ) (Finset (Fin (2 * k) → ℕ)) :=
  let Z' := Z.filter (· ≤ t)
  let c' := min c Z'.card
  let b := cardKoiliarisB k Z'.card (max 1 c')
  cardDisjointSSLoop k Z' t c' b b

/-- Reconstruction bijection preserving cardinalities on a congruence class mod `b`. -/
private theorem hasKSubsetSumCard_modClass_iff {k t b l : ℕ} (hb : 1 ≤ b) {Sl : Finset ℕ}
    (hmod : ∀ x ∈ Sl, x % b = l) (s c : Fin k → ℕ) (hs : ∀ i, s i ≤ t) :
    HasKSubsetSumCard k Sl s c ↔
      ∃ v : Fin (2 * k) → ℕ,
        HasKSubsetSumCard k (Sl.image (· / b)) (unpackFst v) (unpackSnd v) ∧
        (∀ i, unpackFst v i ≤ t / b) ∧
        (fun i ↦ unpackFst v i * b + unpackSnd v i * l) = s ∧
        unpackSnd v = c := by
  classical
  have hinj : Set.InjOn (· / b) (Sl : Set ℕ) := by
    intro x hx y hy hdiv
    have hxm := hmod x (Finset.mem_coe.mp hx)
    have hym := hmod y (Finset.mem_coe.mp hy)
    have h1 := Nat.div_add_mod x b
    have h2 := Nat.div_add_mod y b
    have hq : x / b = y / b := hdiv
    rw [← h1, ← h2, hxm, hym, hq]
  constructor
  · intro hK
    obtain ⟨Y, hYsub, hYdisj, hYsum, hYcard⟩ := hasKSubsetSumCard_iff.mp hK
    let q : Fin k → ℕ := fun i ↦ ((Y i).image (· / b)).sum id
    have hcard_eq : ∀ i, ((Y i).image (· / b)).card = c i := fun i ↦ by
      rw [Finset.card_image_of_injOn (hinj.mono (by exact_mod_cast hYsub i)), hYcard i]
    have hsum_eq : ∀ i, q i * b + c i * l = s i := by
      intro i
      have hq_eq : q i = (Y i).sum (· / b) := by
        simpa only [q, Function.comp_def, id_eq] using
          Finset.sum_image (f := id) (g := (· / b)) (hinj.mono (by exact_mod_cast hYsub i))
      rw [hq_eq, ← hYcard i, Finset.sum_mul, ← smul_eq_mul, ← Finset.sum_const,
        ← Finset.sum_add_distrib, ← hYsum i]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hxmod := hmod x (hYsub i hx)
      have hdm := Nat.div_add_mod x b
      dsimp only [id_eq]
      rw [mul_comm (x / b) b, ← hxmod, hdm]
    refine ⟨packPair q c, ?_, fun i ↦ ?_, funext fun i ↦ ?_, unpackSnd_packPair q c⟩
    · rw [unpackFst_packPair, unpackSnd_packPair, hasKSubsetSumCard_iff]
      refine ⟨fun i ↦ (Y i).image (· / b), fun i ↦ Finset.image_subset_image (hYsub i), ?_,
        fun _ ↦ rfl, hcard_eq⟩
      intro i j hij
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hu1
      obtain ⟨y, hy, hxy⟩ := mem_image.mp hu2
      have hxeq : x = y := hinj (hYsub i hx) (hYsub j hy) hxy.symm
      exact Finset.disjoint_left.mp (hYdisj hij) hx (hxeq ▸ hy)
    · simp only [unpackFst_packPair]
      have hle : q i * b ≤ t := by have := hsum_eq i; have := hs i; omega
      exact (Nat.le_div_iff_mul_le hb).mpr hle
    · simp only [unpackFst_packPair, unpackSnd_packPair]
      exact hsum_eq i
  · rintro ⟨v, hvK, _, hvs, hvc⟩
    obtain ⟨W, hWsub, hWdisj, hWsum, hWcard⟩ := hasKSubsetSumCard_iff.mp hvK
    let Y : Fin k → Finset ℕ := fun i ↦ Sl.filter fun x ↦ x / b ∈ W i
    have hYimg : ∀ i, (Y i).image (· / b) = W i := by
      intro i
      ext u
      simp only [mem_image, Y, mem_filter]
      constructor
      · rintro ⟨x, ⟨_, hxu⟩, rfl⟩; exact hxu
      · intro hu
        obtain ⟨x, hx, rfl⟩ := mem_image.mp (hWsub i hu)
        exact ⟨x, ⟨hx, hu⟩, rfl⟩
    have hcard_eq : ∀ i, (Y i).card = c i := fun i ↦ by
      rw [← congr_fun hvc i, ← hWcard i, ← hYimg i]
      exact (Finset.card_image_of_injOn (hinj.mono (by exact_mod_cast filter_subset _ _))).symm
    rw [hasKSubsetSumCard_iff]
    refine ⟨Y, fun i ↦ filter_subset _ _, ?_, fun i ↦ ?_, hcard_eq⟩
    · intro i j hij
      rw [Finset.disjoint_left]
      intro x hxi hxj
      rw [mem_filter] at hxi hxj
      exact Finset.disjoint_left.mp (hWdisj hij) hxi.2 hxj.2
    · have hq_eq : (Y i).sum (· / b) = unpackFst v i := by
        rw [← hWsum i, ← hYimg i]
        simpa only [Function.comp_def, id_eq] using
          (Finset.sum_image (f := id) (g := (· / b))
            (hinj.mono (by exact_mod_cast filter_subset _ _))).symm
      have hsum_eq : (Y i).sum id = (Y i).sum (· / b) * b + (Y i).card * l := by
        rw [Finset.sum_mul, ← smul_eq_mul, ← Finset.sum_const, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hxmod := hmod x (filter_subset _ _ hx)
        have hdm := Nat.div_add_mod x b
        dsimp only [id_eq]
        rw [mul_comm (x / b) b, ← hxmod, hdm]
      rw [hsum_eq, hq_eq, hcard_eq i, ← congr_fun hvc i]
      exact congr_fun hvs i

/-- Loop invariant for `cardDisjointSSLoop`. -/
private theorem eval_cardDisjointSSLoop (k : ℕ) (Z' : Finset ℕ) (t c' b : ℕ) (hb : 1 ≤ b) :
    ∀ m : ℕ, ∀ v : Fin (2 * k) → ℕ,
      v ∈ (cardDisjointSSLoop k Z' t c' b m).eval honest ↔
        HasKSubsetSumCard k (Z'.filter fun x ↦ x % b < m) (unpackFst v) (unpackSnd v) ∧
        (∀ i, unpackFst v i ≤ t) ∧ (∀ i, unpackSnd v i ≤ c')
  | 0, v => by
    simp only [cardDisjointSSLoop, FreeM.eval_pure, mem_singleton, Nat.not_lt_zero, filter_false]
    constructor
    · rintro rfl
      exact ⟨by simpa only [unpackFst_zero, unpackSnd_zero] using hasKSubsetSumCard_zero k ∅,
        fun _ ↦ Nat.zero_le t, fun _ ↦ Nat.zero_le c'⟩
    · rintro ⟨hK, _, _⟩
      obtain ⟨Y, hsub, _, hsum, hcard⟩ := hasKSubsetSumCard_iff.mp hK
      rw [← packPair_unpack v]
      have hs : unpackFst v = 0 := by
        ext i; rw [← hsum i, Finset.subset_empty.mp (hsub i), sum_empty, Pi.zero_apply]
      have hc : unpackSnd v = 0 := by
        ext i; rw [← hcard i, Finset.subset_empty.mp (hsub i), card_empty, Pi.zero_apply]
      rw [hs, hc, packPair_zero]
  | m + 1, v => by
    classical
    have ih := eval_cardDisjointSSLoop k Z' t c' b hb m
    let prev := Z'.filter fun x ↦ x % b < m
    let curr := Z'.filter fun x ↦ x % b = m
    have hdisj : Disjoint prev curr := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rw [mem_filter] at hx1 hx2
      omega
    have hunion : (Z'.filter fun x ↦ x % b < m + 1) = prev ∪ curr := by
      ext x
      simp only [prev, curr, mem_filter, mem_union]
      constructor
      · intro ⟨hx, hlt⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | h
        · exact Or.inl ⟨hx, h⟩
        · exact Or.inr ⟨hx, h⟩
      · rintro (⟨hx, hlt⟩ | ⟨hx, heq⟩)
        · exact ⟨hx, Nat.lt_succ_of_lt hlt⟩
        · exact ⟨hx, by omega⟩
    rw [cardDisjointSSLoop]
    simp only [FreeM.eval_bind, eval_mdFftSumset, mem_cappedSumset, mem_sumset]
    have hzero_acc : (0 : Fin (2 * k) → ℕ) ∈ (cardDisjointSSLoop k Z' t c' b m).eval honest :=
      (ih 0).mpr ⟨by simpa only [unpackFst_zero, unpackSnd_zero] using
        hasKSubsetSumCard_zero k prev, fun _ ↦ Nat.zero_le t, fun _ ↦ Nat.zero_le c'⟩
    have hzero_R : (0 : Fin (2 * k) → ℕ) ∈
        (((disjointSC k (curr.image (· / b)) (t / b)).eval honest).filter
          fun w ↦ ∀ i, unpackSnd w i ≤ c').image
          (fun w ↦ packPair (fun i ↦ unpackFst w i * b + unpackSnd w i * m) (unpackSnd w)) := by
      refine mem_image.mpr ⟨0, mem_filter.mpr ⟨(eval_disjointSC k _ (t / b) 0).mpr ?_,
        fun _ ↦ Nat.zero_le c'⟩, ?_⟩
      · exact ⟨by simpa only [unpackFst_zero, unpackSnd_zero] using hasKSubsetSumCard_zero k _,
          fun _ ↦ Nat.zero_le _⟩
      · have h0 : (fun i : Fin k ↦ unpackFst (0 : Fin (2 * k) → ℕ) i * b +
            unpackSnd (0 : Fin (2 * k) → ℕ) i * m) = 0 := by
          ext i; simp only [unpackFst_zero, unpackSnd_zero, Pi.zero_apply, zero_mul, add_zero]
        rw [h0, unpackSnd_zero, packPair_zero]
    rw [insert_eq_of_mem hzero_acc, insert_eq_of_mem hzero_R, hunion]
    constructor
    · rintro ⟨⟨x, hx, y, hy, rfl⟩, hle⟩
      obtain ⟨hxK, _, _⟩ := (ih x).mp hx
      obtain ⟨w, hw, rfl⟩ := mem_image.mp hy
      obtain ⟨hwSC, _⟩ := mem_filter.mp hw
      obtain ⟨hwK, hwle⟩ := (eval_disjointSC k _ (t / b) w).mp hwSC
      have hle_pack : ∀ i,
          packPair (unpackFst (x + packPair (fun j ↦ unpackFst w j * b + unpackSnd w j * m)
            (unpackSnd w)))
            (unpackSnd (x + packPair (fun j ↦ unpackFst w j * b + unpackSnd w j * m)
              (unpackSnd w))) i ≤
          packPair (fun _ : Fin k ↦ t) (fun _ : Fin k ↦ c') i := fun i ↦ by
        rw [packPair_unpack]; exact hle i
      have hle' := packPair_le_iff.mp hle_pack
      have hs₂_le : ∀ i, unpackFst w i * b + unpackSnd w i * m ≤ t := fun i ↦ by
        have := hle'.1 i
        simp only [unpackFst_add, unpackFst_packPair, Pi.add_apply] at this
        omega
      have hyK : HasKSubsetSumCard k curr
          (fun i ↦ unpackFst w i * b + unpackSnd w i * m) (unpackSnd w) :=
        (hasKSubsetSumCard_modClass_iff hb (fun z hz ↦ (mem_filter.mp hz).2) _ _ hs₂_le).mpr
          ⟨w, hwK, hwle, rfl, rfl⟩
      have hcomb := hxK.of_disjoint_union hdisj hyK
      refine ⟨?_, hle'.1, hle'.2⟩
      simpa only [unpackFst_add, unpackSnd_add, unpackFst_packPair, unpackSnd_packPair] using hcomb
    · rintro ⟨hK, hs_le, hc_le⟩
      obtain ⟨s₁, c₁, s₂, c₂, hK₁, hK₂, hs, hc⟩ := hK.split_disjoint_union hdisj
      have hs₁_le : ∀ i, s₁ i ≤ t := fun i ↦ by
        have h1 := congr_fun hs i; have h2 := hs_le i; simp only [Pi.add_apply] at h1; omega
      have hs₂_le : ∀ i, s₂ i ≤ t := fun i ↦ by
        have h1 := congr_fun hs i; have h2 := hs_le i; simp only [Pi.add_apply] at h1; omega
      have hc₁_le : ∀ i, c₁ i ≤ c' := fun i ↦ by
        have h1 := congr_fun hc i; have h2 := hc_le i; simp only [Pi.add_apply] at h1; omega
      have hc₂_le : ∀ i, c₂ i ≤ c' := fun i ↦ by
        have h1 := congr_fun hc i; have h2 := hc_le i; simp only [Pi.add_apply] at h1; omega
      obtain ⟨w, hwK, hwle, hws, hwc⟩ :=
        (hasKSubsetSumCard_modClass_iff hb (fun z hz ↦ (mem_filter.mp hz).2) s₂ c₂ hs₂_le).mp hK₂
      have hx_mem : packPair s₁ c₁ ∈ (cardDisjointSSLoop k Z' t c' b m).eval honest :=
        (ih (packPair s₁ c₁)).mpr (by simpa only [unpackFst_packPair, unpackSnd_packPair] using
          ⟨hK₁, hs₁_le, hc₁_le⟩)
      have hy_mem : packPair s₂ c₂ ∈
          (((disjointSC k (curr.image (· / b)) (t / b)).eval honest).filter
            fun u ↦ ∀ i, unpackSnd u i ≤ c').image
            (fun u ↦ packPair (fun i ↦ unpackFst u i * b + unpackSnd u i * m) (unpackSnd u)) := by
        refine mem_image.mpr ⟨w, mem_filter.mpr ⟨(eval_disjointSC k _ (t / b) w).mpr ⟨hwK, hwle⟩,
          by rwa [hwc]⟩, ?_⟩
        rw [hws, hwc]
      refine ⟨⟨packPair s₁ c₁, hx_mem, packPair s₂ c₂, hy_mem, ?_⟩, ?_⟩
      · rw [packPair_add, hs, hc, packPair_unpack]
      · rw [← packPair_unpack v, packPair_le_iff]; exact ⟨hs_le, hc_le⟩

/-- Exact correctness of Algorithm 7 (`CardDisjointSS`). -/
theorem mem_eval_cardDisjointSS_iff (k : ℕ) (Z : Finset ℕ) (t c : ℕ)
    (targets cards : Fin k → ℕ) (ht : ∀ i, targets i ≤ t) (hc : ∀ i, cards i ≤ c) :
    packPair targets cards ∈ (cardDisjointSS k Z t c).eval honest ↔
      HasKSubsetSumCard k Z targets cards := by
  let Z' := Z.filter (· ≤ t)
  let c' := min c Z'.card
  let b := cardKoiliarisB k Z'.card (max 1 c')
  have hb : 1 ≤ b := one_le_cardKoiliarisB k Z'.card (max 1 c')
  have hfilt : (Z'.filter fun x ↦ x % b < b) = Z' := by
    ext x; simp only [mem_filter, and_iff_left_iff_imp]
    intro _; exact Nat.mod_lt x hb
  have hloop := eval_cardDisjointSSLoop k Z' t c' b hb b (packPair targets cards)
  rw [hfilt, unpackFst_packPair, unpackSnd_packPair] at hloop
  change packPair targets cards ∈ (cardDisjointSSLoop k Z' t c' b b).eval honest ↔ _
  rw [hloop]
  constructor
  · rintro ⟨h, _, _⟩
    exact (hasKSubsetSumCard_filter_le_iff ht).mp h
  · intro h
    have h' := (hasKSubsetSumCard_filter_le_iff ht).mpr h
    refine ⟨h', ht, fun i ↦ le_min (hc i) ?_⟩
    obtain ⟨Y, hYsub, _, _, hYcard⟩ := hasKSubsetSumCard_iff.mp h'
    rw [← hYcard i]
    exact Finset.card_le_card (hYsub i)

/-- Exact query count bound for `cardDisjointSSLoop`. -/
private theorem countQueries_cardDisjointSSLoop_le {k : ℕ} (hk : 1 ≤ k) (Z' : Finset ℕ)
    (t c' b m : ℕ) :
    (cardDisjointSSLoop k Z' t c' b m).countQueries honest ≤
      ∑ l ∈ Finset.range m,
        (9 * k * 4 ^ (2 * k) * 2 ^ k * (t / b + 1) ^ k *
            ((Z'.filter fun x ↦ x % b = l).card) ^ k *
            (Nat.log 2 (t / b + 1) + Nat.log 2 ((Z'.filter fun x ↦ x % b = l).card + 1) + 4) *
            Nat.clog 2 (Z'.filter fun x ↦ x % b = l).card +
          9 * k * 4 ^ (2 * k) * (t + 1) ^ k * (c' + 1) ^ k *
            (Nat.log 2 (t + 1) + Nat.log 2 (c' + 1) + 4)) := by
  induction m with
  | zero =>
    simp only [cardDisjointSSLoop, FreeM.countQueries_pure, Finset.range_zero, Finset.sum_empty,
      le_refl]
  | succ m ih =>
    rw [cardDisjointSSLoop, Finset.sum_range_succ]
    simp only [FreeM.countQueries_bind]
    set Sl := Z'.filter fun x ↦ x % b = m
    set Ql := Sl.image (· / b)
    have hQcard : Ql.card ≤ Sl.card := Finset.card_image_le
    have hsc := countQueries_disjointSC_le hk Ql (t / b)
    have hsc' : (disjointSC k Ql (t / b)).countQueries honest ≤
        9 * k * 4 ^ (2 * k) * 2 ^ k * (t / b + 1) ^ k * Sl.card ^ k *
          (Nat.log 2 (t / b + 1) + Nat.log 2 (Sl.card + 1) + 4) * Nat.clog 2 Sl.card := by
      refine hsc.trans ?_
      gcongr
    have hfft := countQueries_mdFftSumset_pair_le hk t c'
      ((cardDisjointSSLoop k Z' t c' b m).eval honest)
      ((((disjointSC k Ql (t / b)).eval honest).filter fun v ↦ ∀ i, unpackSnd v i ≤ c').image
        fun v ↦ packPair (fun i ↦ unpackFst v i * b + unpackSnd v i * m) (unpackSnd v))
    omega

/-- Algebraic balancing helper for `CardDisjointSS`: for `c' > 0`, `X = (A / c'^k)^{1/(k+1)}`,
`X * c'^k = (A * c'^{k^2})^{1/(k+1)}`. -/
private theorem rpow_card_balance {k : ℕ} {A c' : ℝ} (hA : 0 ≤ A) (hc' : 0 < c') :
    (A / c' ^ k) ^ ((1 : ℝ) / (k + 1)) * c' ^ k =
      (A * c' ^ (k ^ 2)) ^ ((1 : ℝ) / (k + 1)) := by
  have hck : c' ^ k = (c' ^ (k * (k + 1))) ^ ((1 : ℝ) / (k + 1)) := by
    rw [← Real.rpow_natCast c' (k * (k + 1)), ← Real.rpow_mul hc'.le]
    have hexp : ((k * (k + 1) : ℕ) : ℝ) * (1 / ((k : ℝ) + 1)) = (k : ℝ) := by
      push_cast; field_simp
    rw [hexp, Real.rpow_natCast]
  have hpow_split : c' ^ (k * (k + 1)) = c' ^ k * c' ^ (k ^ 2) := by
    rw [← pow_add]; congr 1; ring
  have hne : c' ^ k ≠ 0 := pow_ne_zero k hc'.ne'
  nth_rw 2 [hck]
  rw [← Real.mul_rpow (by positivity) (by positivity), hpow_split]
  congr 1
  field_simp

/-- Algebraic identity `c'^k = (c'^k * c'^{k^2})^{1/(k+1)}` for `c' ≥ 0`. -/
private theorem pow_eq_rpow_card {k : ℕ} {c' : ℝ} (hc' : 0 ≤ c') :
    c' ^ k = (c' ^ k * c' ^ (k ^ 2)) ^ ((1 : ℝ) / (k + 1)) := by
  rw [← pow_add, ← Real.rpow_natCast c' (k + k ^ 2), ← Real.rpow_mul hc']
  have hexp : ((k + k ^ 2 : ℕ) : ℝ) * (1 / ((k : ℝ) + 1)) = (k : ℝ) := by
    push_cast; field_simp; ring
  rw [hexp, Real.rpow_natCast]

/-- Factor bound `(n'^k * clog 2 n' / c'^k)^(1/(k+1)) * c'^k ≤ M`. -/
private theorem card_balance_Xc_le {k n' n c' c : ℕ}
    (hn' : 1 ≤ n') (hn'n : n' ≤ n) (hc' : 1 ≤ c') (hc'c : c' ≤ c) :
    (((n' : ℝ) ^ k * (Nat.clog 2 n' : ℝ) / (c' : ℝ) ^ k) ^ ((1 : ℝ) / (k + 1))) * (c' : ℝ) ^ k ≤
      ((n : ℝ) ^ k * (c : ℝ) ^ (k ^ 2)) ^ ((1 : ℝ) / (k + 1)) *
        ((1 / Real.log 2 + 1) ^ ((1 : ℝ) / (k + 1)) *
          (Real.log (n : ℝ) + 1) ^ ((1 : ℝ) / (k + 1))) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc'_pos : (0 : ℝ) < (c' : ℝ) := by exact_mod_cast hc'
  have hn1 : 1 ≤ n := hn'.trans hn'n
  rw [rpow_card_balance (by positivity) hc'_pos]
  have hclog_le : (Nat.clog 2 n' : ℝ) ≤ (1 / Real.log 2 + 1) * (Real.log (n : ℝ) + 1) := by
    have h1 := natClog_two_le_real_log hn'
    have h2 : Real.log (n' : ℝ) ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by exact_mod_cast hn') (by exact_mod_cast hn'n)
    have h3 : Real.log (n' : ℝ) / Real.log 2 ≤ (1 / Real.log 2) * Real.log (n : ℝ) := by
      rw [one_div_mul_eq_div]
      exact div_le_div_of_nonneg_right h2 hlog2.le
    have hlogn0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
    have hinv : 0 < 1 / Real.log 2 := div_pos zero_lt_one hlog2
    nlinarith
  have hle_inner : (n' : ℝ) ^ k * (Nat.clog 2 n' : ℝ) * (c' : ℝ) ^ (k ^ 2) ≤
      ((n : ℝ) ^ k * (c : ℝ) ^ (k ^ 2)) * ((1 / Real.log 2 + 1) * (Real.log (n : ℝ) + 1)) := by
    have h1 : (n' : ℝ) ^ k ≤ (n : ℝ) ^ k :=
      pow_le_pow_left₀ (by positivity) (by exact_mod_cast hn'n) k
    have h2 : (c' : ℝ) ^ (k ^ 2) ≤ (c : ℝ) ^ (k ^ 2) :=
      pow_le_pow_left₀ (by positivity) (by exact_mod_cast hc'c) (k ^ 2)
    calc (n' : ℝ) ^ k * (Nat.clog 2 n' : ℝ) * (c' : ℝ) ^ (k ^ 2)
        = ((n' : ℝ) ^ k * (c' : ℝ) ^ (k ^ 2)) * (Nat.clog 2 n' : ℝ) := by ring
      _ ≤ ((n : ℝ) ^ k * (c : ℝ) ^ (k ^ 2)) *
            ((1 / Real.log 2 + 1) * (Real.log (n : ℝ) + 1)) :=
          mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity)) hclog_le
            (by positivity) (by positivity)
  have hlogn_add : 0 ≤ Real.log (n : ℝ) + 1 := by
    linarith [Real.log_nonneg (show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn1)]
  calc ((n' : ℝ) ^ k * (Nat.clog 2 n' : ℝ) * (c' : ℝ) ^ (k ^ 2)) ^ ((1 : ℝ) / (k + 1))
      ≤ (((n : ℝ) ^ k * (c : ℝ) ^ (k ^ 2)) *
          ((1 / Real.log 2 + 1) * (Real.log (n : ℝ) + 1))) ^ ((1 : ℝ) / (k + 1)) :=
        Real.rpow_le_rpow (by positivity) hle_inner (by positivity)
    _ = ((n : ℝ) ^ k * (c : ℝ) ^ (k ^ 2)) ^ ((1 : ℝ) / (k + 1)) *
          ((1 / Real.log 2 + 1) ^ ((1 : ℝ) / (k + 1)) *
            (Real.log (n : ℝ) + 1) ^ ((1 : ℝ) / (k + 1))) := by
        rw [Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow (by positivity) hlogn_add]

/-- Factor bound `c'^k ≤ M` when `c' ≤ n` and `c' ≤ c`. -/
private theorem card_balance_ck_le {k n c' c : ℕ}
    (hn : 1 ≤ n) (hc'n : c' ≤ n) (hc'c : c' ≤ c) :
    (c' : ℝ) ^ k ≤
      ((n : ℝ) ^ k * (c : ℝ) ^ (k ^ 2)) ^ ((1 : ℝ) / (k + 1)) *
        ((1 / Real.log 2 + 1) ^ ((1 : ℝ) / (k + 1)) *
          (Real.log (n : ℝ) + 1) ^ ((1 : ℝ) / (k + 1))) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 : (c' : ℝ) ^ k * (c' : ℝ) ^ (k ^ 2) ≤ (n : ℝ) ^ k * (c : ℝ) ^ (k ^ 2) := by
    refine mul_le_mul (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hc'n) k)
      (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hc'c) (k ^ 2))
      (by positivity) (by positivity)
  have ha : (1 : ℝ) ≤ (1 / Real.log 2 + 1) ^ ((1 : ℝ) / (k + 1)) :=
    Real.one_le_rpow (by linarith [div_pos zero_lt_one hlog2]) (by positivity)
  have hb' : (1 : ℝ) ≤ (Real.log (n : ℝ) + 1) ^ ((1 : ℝ) / (k + 1)) :=
    Real.one_le_rpow (by linarith [Real.log_nonneg (show (1 : ℝ) ≤ (n : ℝ) by
      exact_mod_cast hn)]) (by positivity)
  have hfactor : (1 : ℝ) ≤ (1 / Real.log 2 + 1) ^ ((1 : ℝ) / (k + 1)) *
      (Real.log (n : ℝ) + 1) ^ ((1 : ℝ) / (k + 1)) := one_le_mul_of_one_le_of_one_le ha hb'
  calc (c' : ℝ) ^ k
      = ((c' : ℝ) ^ k * (c' : ℝ) ^ (k ^ 2)) ^ ((1 : ℝ) / (k + 1)) * 1 := by
        rw [← pow_eq_rpow_card (by positivity), mul_one]
    _ ≤ ((n : ℝ) ^ k * (c : ℝ) ^ (k ^ 2)) ^ ((1 : ℝ) / (k + 1)) *
          ((1 / Real.log 2 + 1) ^ ((1 : ℝ) / (k + 1)) *
            (Real.log (n : ℝ) + 1) ^ ((1 : ℝ) / (k + 1))) :=
        mul_le_mul (Real.rpow_le_rpow (by positivity) h1 (by positivity)) hfactor
          (by positivity) (by positivity)

/-- **Deterministic Cardinality-Constrained $k$-Subset Sum Theorem (`main.tex` L619–621)**:
Given a set `Z ⊆ ℕ` of `n ≥ 1` positive integers, targets `t₁, ..., t_k` (`≤ t`), and
cardinalities `c₁, ..., c_k` (`≤ c`, `1 ≤ c`), Algorithm 7 (`cardDisjointSS`) decides
cardinality-constrained $k$-Subset Sum in `Õ((n^k c^{k^2})^{1/(k+1)} t^k)` arithmetic
operations. -/
theorem theorem_deterministic_kss_card {k : ℕ} (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Z : Finset ℕ) (targets cards : Fin k → ℕ) (t c : ℕ),
      (∀ z ∈ Z, 0 < z) → 1 ≤ Z.card → 1 ≤ t → 1 ≤ c →
      (∀ i, targets i ≤ t) → (∀ i, cards i ≤ c) →
        (packPair targets cards ∈ (cardDisjointSS k Z t c).eval honest ↔
          HasKSubsetSumCard k Z targets cards) ∧
        ((cardDisjointSS k Z t c).countQueries honest : ℝ) ≤
          C * ((Z.card : ℝ) ^ k * (c : ℝ) ^ (k ^ 2)) ^ ((1 : ℝ) / (k + 1)) * (t : ℝ) ^ k *
            ((Real.log (Z.card : ℝ) + 1) ^ ((1 : ℝ) / (k + 1)) *
              (Real.log ((t * c : ℕ) : ℝ) + 1)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set Klog : ℝ := 4 / Real.log 2 + 12
  set C₀ : ℝ := (9 * (k : ℝ) * 4 ^ (2 * k) * 2 ^ k * 2 ^ k * Klog * 2 ^ k +
      9 * (k : ℝ) * 4 ^ (2 * k) * 2 ^ k * 2 ^ k * Klog) *
      (1 / Real.log 2 + 1) ^ ((1 : ℝ) / (k + 1))
  refine ⟨C₀, by positivity, fun Z targets cards t c hpos hZcard ht hc htargets hcards ↦ ?_⟩
  refine ⟨mem_eval_cardDisjointSS_iff k Z t c targets cards htargets hcards, ?_⟩
  set Z' := Z.filter (· ≤ t)
  set n' := Z'.card
  set c' := min c n'
  set c₁ := max 1 c'
  set b := cardKoiliarisB k n' c₁
  have hb1 : 1 ≤ b := one_le_cardKoiliarisB k n' c₁
  have hc₁1 : 1 ≤ c₁ := le_max_left 1 c'
  have hn'le_n : n' ≤ Z.card := Finset.card_filter_le _ _
  have hn'le_t : n' ≤ t := by
    have hsub : Z' ⊆ Finset.Icc 1 t := fun z hz ↦ by
      rw [mem_filter] at hz; rw [Finset.mem_Icc]; exact ⟨hpos z hz.1, hz.2⟩
    exact (Finset.card_le_card hsub).trans (by simp only [Nat.card_Icc]; omega)
  have htc_ge_t : (t : ℝ) ≤ ((t * c : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_mul_of_pos_right t hc
  have hlog_tc0 : 0 ≤ Real.log ((t * c : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast Nat.mul_pos ht hc)
  have htp1 : ((t : ℝ) + 1) ^ k ≤ 2 ^ k * (t : ℝ) ^ k := by
    have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by linarith) k
  have hlog_pair : ∀ u : ℕ, u ≤ t →
      (Nat.log 2 (t + 1) : ℝ) + (Nat.log 2 (u + 1) : ℝ) + 4 ≤
        Klog * (Real.log ((t * c : ℕ) : ℝ) + 1) := by
    intro u hu
    have h2 : (Nat.log 2 (u + 1) : ℝ) ≤ (Nat.log 2 (t + 1) : ℝ) := by
      exact_mod_cast Nat.log_mono_right (by omega : u + 1 ≤ t + 1)
    have h3 : (Nat.log 2 (t + 1) : ℝ) + 2 ≤ (2 / Real.log 2 + 6) * (Real.log (t : ℝ) + 1) :=
      natLog_succ_add_two_le ht
    have h4 : Real.log (t : ℝ) ≤ Real.log ((t * c : ℕ) : ℝ) :=
      Real.log_le_log (by exact_mod_cast ht) htc_ge_t
    have h5 : 0 ≤ 2 / Real.log 2 + 6 := by positivity
    have h6 : 2 * (2 / Real.log 2 + 6) = Klog := by simp only [Klog]; ring
    nlinarith
  have hbase := countQueries_cardDisjointSSLoop_le hk Z' t c' b b
  change ((cardDisjointSSLoop k Z' t c' b b).countQueries honest : ℝ) ≤ _
  rcases Nat.eq_zero_or_pos n' with hn'0 | hn'pos
  · have hZ'empty : Z' = ∅ := Finset.card_eq_zero.mp hn'0
    have hc'0 : c' = 0 := by simp only [c', hn'0, Nat.min_zero]
    have hexp_ne : ((1 : ℝ) / ((k : ℝ) + 1)) ≠ 0 := by positivity
    have hb_eq : b = 1 := by
      simp only [b, hn'0, cardKoiliarisB, Nat.cast_zero, zero_pow (by omega : k ≠ 0),
        zero_mul, zero_div, Real.zero_rpow hexp_ne, Nat.floor_zero, max_eq_left (Nat.zero_le 1)]
    have hq0 : (cardDisjointSSLoop k Z' t c' b b).countQueries honest ≤
        9 * k * 4 ^ (2 * k) * (t + 1) ^ k * (Nat.log 2 (t + 1) + 4) := by
      refine hbase.trans ?_
      rw [hb_eq, hc'0, Finset.sum_range_one]
      simp only [hZ'empty, filter_empty, card_empty, zero_pow (by omega : k ≠ 0),
        mul_zero, zero_mul, zero_add, one_pow, mul_one, Nat.log_one_right, add_zero, le_refl]
    have hqR : ((cardDisjointSSLoop k Z' t c' b b).countQueries honest : ℝ) ≤
        9 * (k : ℝ) * 4 ^ (2 * k) * ((t : ℝ) + 1) ^ k *
          ((Nat.log 2 (t + 1) : ℝ) + (Nat.log 2 (0 + 1) : ℝ) + 4) := by
      have h0 : (Nat.log 2 (0 + 1) : ℝ) = 0 := by simp
      rw [h0, add_zero]
      exact_mod_cast hq0
    have hnc1 : (1 : ℝ) ≤ ((Z.card : ℝ) ^ k * (c : ℝ) ^ (k ^ 2)) ^ ((1 : ℝ) / (k + 1)) := by
      refine Real.one_le_rpow ?_ (by positivity)
      have ha : (1 : ℝ) ≤ (Z.card : ℝ) ^ k := one_le_pow₀ (by exact_mod_cast hZcard)
      have hb' : (1 : ℝ) ≤ (c : ℝ) ^ (k ^ 2) := one_le_pow₀ (by exact_mod_cast hc)
      nlinarith
    have hL1 : (1 : ℝ) ≤ (Real.log (Z.card : ℝ) + 1) ^ ((1 : ℝ) / (k + 1)) :=
      Real.one_le_rpow (by linarith [Real.log_nonneg (show (1 : ℝ) ≤ Z.card by
        exact_mod_cast hZcard)]) (by positivity)
    have hC1 : (1 : ℝ) ≤ (1 / Real.log 2 + 1) ^ ((1 : ℝ) / (k + 1)) :=
      Real.one_le_rpow (by linarith [div_pos (show (0 : ℝ) < 1 by norm_num) hlog2]) (by positivity)
    have hpart : 9 * (k : ℝ) * 4 ^ (2 * k) * 2 ^ k * Klog ≤ C₀ := by
      have h2k : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
      have hB : 0 ≤ 9 * (k : ℝ) * 4 ^ (2 * k) * 2 ^ k * Klog := by positivity
      have hA : 0 ≤ 9 * (k : ℝ) * 4 ^ (2 * k) * 2 ^ k * 2 ^ k * Klog * 2 ^ k := by positivity
      have h1 : 9 * (k : ℝ) * 4 ^ (2 * k) * 2 ^ k * Klog ≤
          9 * (k : ℝ) * 4 ^ (2 * k) * 2 ^ k * 2 ^ k * Klog := by
        calc 9 * (k : ℝ) * 4 ^ (2 * k) * 2 ^ k * Klog
            = (9 * (k : ℝ) * 4 ^ (2 * k) * 2 ^ k * Klog) * 1 := (mul_one _).symm
          _ ≤ (9 * (k : ℝ) * 4 ^ (2 * k) * 2 ^ k * Klog) * 2 ^ k :=
              mul_le_mul_of_nonneg_left h2k hB
          _ = 9 * (k : ℝ) * 4 ^ (2 * k) * 2 ^ k * 2 ^ k * Klog := by ring
      have hsum : 9 * (k : ℝ) * 4 ^ (2 * k) * 2 ^ k * Klog ≤
          9 * (k : ℝ) * 4 ^ (2 * k) * 2 ^ k * 2 ^ k * Klog * 2 ^ k +
            9 * (k : ℝ) * 4 ^ (2 * k) * 2 ^ k * 2 ^ k * Klog := by linarith
      calc 9 * (k : ℝ) * 4 ^ (2 * k) * 2 ^ k * Klog
          = (9 * (k : ℝ) * 4 ^ (2 * k) * 2 ^ k * Klog) * 1 := (mul_one _).symm
        _ ≤ (9 * (k : ℝ) * 4 ^ (2 * k) * 2 ^ k * 2 ^ k * Klog * 2 ^ k +
              9 * (k : ℝ) * 4 ^ (2 * k) * 2 ^ k * 2 ^ k * Klog) *
              (1 / Real.log 2 + 1) ^ ((1 : ℝ) / (k + 1)) :=
            mul_le_mul hsum hC1 zero_le_one (by linarith)
        _ = C₀ := rfl
    calc ((cardDisjointSSLoop k Z' t c' b b).countQueries honest : ℝ)
        ≤ 9 * (k : ℝ) * 4 ^ (2 * k) * ((t : ℝ) + 1) ^ k *
            ((Nat.log 2 (t + 1) : ℝ) + (Nat.log 2 (0 + 1) : ℝ) + 4) := hqR
      _ ≤ (9 * (k : ℝ) * 4 ^ (2 * k) * (2 ^ k * (t : ℝ) ^ k)) *
            (Klog * (Real.log ((t * c : ℕ) : ℝ) + 1)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left htp1 (by positivity))
            (hlog_pair 0 (Nat.zero_le t)) (by positivity) (by positivity)
      _ = (9 * (k : ℝ) * 4 ^ (2 * k) * 2 ^ k * Klog) * 1 * (t : ℝ) ^ k *
            (1 * (Real.log ((t * c : ℕ) : ℝ) + 1)) := by ring
      _ ≤ C₀ * ((Z.card : ℝ) ^ k * (c : ℝ) ^ (k ^ 2)) ^ ((1 : ℝ) / (k + 1)) * (t : ℝ) ^ k *
            ((Real.log (Z.card : ℝ) + 1) ^ ((1 : ℝ) / (k + 1)) *
              (Real.log ((t * c : ℕ) : ℝ) + 1)) := by
          gcongr
  · have hc'pos : 1 ≤ c' := le_min hc hn'pos
    have hc₁_eq : c₁ = c' := max_eq_right hc'pos
    have hc'_le_n' : c' ≤ n' := Nat.min_le_right c n'
    have hc'_le_c : c' ≤ c := Nat.min_le_left c n'
    have hc'_le_t : c' ≤ t := hc'_le_n'.trans hn'le_t
    have hb_le_n' : b ≤ n' := cardKoiliarisB_le_self hk hn'pos hc₁1
    have hb_le_t : b ≤ t := hb_le_n'.trans hn'le_t
    have hsum_mod : ∑ l ∈ Finset.range b, (Z'.filter fun x ↦ x % b = l).card ^ k ≤ n' ^ k := by
      calc ∑ l ∈ Finset.range b, (Z'.filter fun x ↦ x % b = l).card ^ k
          ≤ (∑ l ∈ Finset.range b, (Z'.filter fun x ↦ x % b = l).card) ^ k :=
            sum_pow_le_pow_sum _ _ hk
        _ = n' ^ k := by rw [sum_card_mod_classes Z' hb1]
    have hloop_nat : (cardDisjointSSLoop k Z' t c' b b).countQueries honest ≤
        9 * k * 4 ^ (2 * k) * 2 ^ k * (t / b + 1) ^ k * n' ^ k *
          (Nat.log 2 (t + 1) + Nat.log 2 (n' + 1) + 4) * Nat.clog 2 n' +
        b * (9 * k * 4 ^ (2 * k) * (t + 1) ^ k * (c' + 1) ^ k *
          (Nat.log 2 (t + 1) + Nat.log 2 (c' + 1) + 4)) := by
      refine hbase.trans ?_
      rw [Finset.sum_add_distrib]
      refine Nat.add_le_add ?_ ?_
      · calc ∑ l ∈ Finset.range b,
              9 * k * 4 ^ (2 * k) * 2 ^ k * (t / b + 1) ^ k *
                (Z'.filter fun x ↦ x % b = l).card ^ k *
                (Nat.log 2 (t / b + 1) +
                  Nat.log 2 ((Z'.filter fun x ↦ x % b = l).card + 1) + 4) *
                Nat.clog 2 (Z'.filter fun x ↦ x % b = l).card
            ≤ ∑ l ∈ Finset.range b,
                9 * k * 4 ^ (2 * k) * 2 ^ k * (t / b + 1) ^ k *
                  (Z'.filter fun x ↦ x % b = l).card ^ k *
                  (Nat.log 2 (t + 1) + Nat.log 2 (n' + 1) + 4) * Nat.clog 2 n' := by
              refine Finset.sum_le_sum fun l _ ↦ ?_
              have hcl : (Z'.filter fun x ↦ x % b = l).card ≤ n' := Finset.card_filter_le _ _
              have hlog1 : Nat.log 2 (t / b + 1) ≤ Nat.log 2 (t + 1) :=
                Nat.log_mono_right (Nat.add_le_add_right (Nat.div_le_self t b) 1)
              have hlog2' : Nat.log 2 ((Z'.filter fun x ↦ x % b = l).card + 1) ≤
                  Nat.log 2 (n' + 1) :=
                Nat.log_mono_right (Nat.add_le_add_right hcl 1)
              have hclog : Nat.clog 2 (Z'.filter fun x ↦ x % b = l).card ≤ Nat.clog 2 n' :=
                Nat.clog_mono_right 2 hcl
              exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) hclog
          _ = 9 * k * 4 ^ (2 * k) * 2 ^ k * (t / b + 1) ^ k *
                (∑ l ∈ Finset.range b, (Z'.filter fun x ↦ x % b = l).card ^ k) *
                (Nat.log 2 (t + 1) + Nat.log 2 (n' + 1) + 4) * Nat.clog 2 n' := by
              rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
          _ ≤ 9 * k * 4 ^ (2 * k) * 2 ^ k * (t / b + 1) ^ k * n' ^ k *
                (Nat.log 2 (t + 1) + Nat.log 2 (n' + 1) + 4) * Nat.clog 2 n' := by gcongr
      · simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, le_refl]
    have hloopR : ((cardDisjointSSLoop k Z' t c' b b).countQueries honest : ℝ) ≤
        9 * (k : ℝ) * 4 ^ (2 * k) * 2 ^ k * (((t / b : ℕ) : ℝ) + 1) ^ k * (n' : ℝ) ^ k *
          ((Nat.log 2 (t + 1) : ℝ) + (Nat.log 2 (n' + 1) : ℝ) + 4) * (Nat.clog 2 n' : ℝ) +
        (b : ℝ) * (9 * (k : ℝ) * 4 ^ (2 * k) * ((t : ℝ) + 1) ^ k * ((c' : ℝ) + 1) ^ k *
          ((Nat.log 2 (t + 1) : ℝ) + (Nat.log 2 (c' + 1) : ℝ) + 4)) := by
      exact_mod_cast hloop_nat
    have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb1
    have hc'_pos : (0 : ℝ) < (c' : ℝ) := by exact_mod_cast hc'pos
    have htb_pow : (((t / b : ℕ) : ℝ) + 1) ^ k ≤ 2 ^ k * ((t : ℝ) ^ k / (b : ℝ) ^ k) := by
      rw [← div_pow, ← mul_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ k
      have hdiv : ((t / b : ℕ) : ℝ) ≤ (t : ℝ) / (b : ℝ) := Nat.cast_div_le
      have h1 : (1 : ℝ) ≤ (t : ℝ) / (b : ℝ) := (one_le_div hb_pos).mpr (by exact_mod_cast hb_le_t)
      linarith
    have hc'p1 : ((c' : ℝ) + 1) ^ k ≤ 2 ^ k * (c' : ℝ) ^ k := by
      have hc'1 : (1 : ℝ) ≤ (c' : ℝ) := by exact_mod_cast hc'pos
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by linarith) k
    set X : ℝ := ((n' : ℝ) ^ k * (Nat.clog 2 n' : ℝ) / (c' : ℝ) ^ k) ^ ((1 : ℝ) / (k + 1))
    set M : ℝ := ((Z.card : ℝ) ^ k * (c : ℝ) ^ (k ^ 2)) ^ ((1 : ℝ) / (k + 1)) *
        ((1 / Real.log 2 + 1) ^ ((1 : ℝ) / (k + 1)) *
          (Real.log (Z.card : ℝ) + 1) ^ ((1 : ℝ) / (k + 1)))
    have hX_nonneg : 0 ≤ X := by positivity
    have hX_pow : X ^ (k + 1) = (n' : ℝ) ^ k * (Nat.clog 2 n' : ℝ) / (c' : ℝ) ^ k := by
      simp only [X]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      have h1 : (1 : ℝ) / ((k : ℝ) + 1) * ((k + 1 : ℕ) : ℝ) = 1 := by push_cast; field_simp
      rw [h1, Real.rpow_one]
    have hX_le_2b : X ≤ 2 * (b : ℝ) := by
      have hb_def : b = max 1 (Nat.floor X) := by simp only [b, cardKoiliarisB, hc₁_eq, X]
      have hlt : X < (Nat.floor X : ℝ) + 1 := Nat.lt_floor_add_one X
      have hfl : (Nat.floor X : ℝ) ≤ (b : ℝ) := by
        rw [hb_def]; exact_mod_cast le_max_right 1 (Nat.floor X)
      have hb1R : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb1
      linarith
    have hb_le_max : (b : ℝ) ≤ max 1 X := by
      have hb_def : b = max 1 (Nat.floor X) := by simp only [b, cardKoiliarisB, hc₁_eq, X]
      rw [hb_def, Nat.cast_max, Nat.cast_one]
      exact max_le_max_left 1 (Nat.floor_le hX_nonneg)
    have hXc_le_M : X * (c' : ℝ) ^ k ≤ M :=
      card_balance_Xc_le hn'pos hn'le_n hc'pos hc'_le_c
    have hc'k_le_M : (c' : ℝ) ^ k ≤ M :=
      card_balance_ck_le hZcard (hc'_le_n'.trans hn'le_n) hc'_le_c
    have hterm1_bal : (n' : ℝ) ^ k * (Nat.clog 2 n' : ℝ) / (b : ℝ) ^ k ≤ 2 ^ k * M := by
      have hne : (c' : ℝ) ^ k ≠ 0 := pow_ne_zero k hc'_pos.ne'
      have hrew : (n' : ℝ) ^ k * (Nat.clog 2 n' : ℝ) = X ^ (k + 1) * (c' : ℝ) ^ k := by
        rw [hX_pow, div_mul_cancel₀ _ hne]
      rw [hrew, pow_succ]
      have hXdiv : X ^ k / (b : ℝ) ^ k ≤ 2 ^ k := by
        rw [div_le_iff₀ (pow_pos hb_pos k)]
        calc X ^ k ≤ (2 * (b : ℝ)) ^ k := pow_le_pow_left₀ hX_nonneg hX_le_2b k
          _ = 2 ^ k * (b : ℝ) ^ k := mul_pow 2 (b : ℝ) k
      calc X ^ k * X * (c' : ℝ) ^ k / (b : ℝ) ^ k
          = (X ^ k / (b : ℝ) ^ k) * (X * (c' : ℝ) ^ k) := by ring
        _ ≤ 2 ^ k * M := mul_le_mul hXdiv hXc_le_M
            (mul_nonneg hX_nonneg (pow_nonneg hc'_pos.le k)) (by positivity)
    have hterm2_bal : (b : ℝ) * (c' : ℝ) ^ k ≤ M := by
      calc (b : ℝ) * (c' : ℝ) ^ k ≤ max 1 X * (c' : ℝ) ^ k :=
            mul_le_mul_of_nonneg_right hb_le_max (by positivity)
        _ = max (1 * (c' : ℝ) ^ k) (X * (c' : ℝ) ^ k) := by
            rw [max_mul_of_nonneg _ _ (by positivity)]
        _ ≤ M := max_le (by simpa only [one_mul] using hc'k_le_M) hXc_le_M
    have hlog_tc1 : 0 ≤ Real.log ((t * c : ℕ) : ℝ) + 1 := by linarith
    have h1_bound :
        9 * (k : ℝ) * 4 ^ (2 * k) * 2 ^ k * (((t / b : ℕ) : ℝ) + 1) ^ k * (n' : ℝ) ^ k *
          ((Nat.log 2 (t + 1) : ℝ) + (Nat.log 2 (n' + 1) : ℝ) + 4) * (Nat.clog 2 n' : ℝ) ≤
        9 * (k : ℝ) * 4 ^ (2 * k) * 2 ^ k * 2 ^ k * Klog * 2 ^ k * M * (t : ℝ) ^ k *
          (Real.log ((t * c : ℕ) : ℝ) + 1) := by
      have hlp := hlog_pair n' hn'le_t
      calc 9 * (k : ℝ) * 4 ^ (2 * k) * 2 ^ k * (((t / b : ℕ) : ℝ) + 1) ^ k * (n' : ℝ) ^ k *
            ((Nat.log 2 (t + 1) : ℝ) + (Nat.log 2 (n' + 1) : ℝ) + 4) * (Nat.clog 2 n' : ℝ)
          ≤ 9 * (k : ℝ) * 4 ^ (2 * k) * 2 ^ k * (2 ^ k * ((t : ℝ) ^ k / (b : ℝ) ^ k)) *
              (n' : ℝ) ^ k * (Klog * (Real.log ((t * c : ℕ) : ℝ) + 1)) * (Nat.clog 2 n' : ℝ) := by
            gcongr
        _ = (9 * (k : ℝ) * 4 ^ (2 * k) * 2 ^ k * 2 ^ k * Klog) *
              ((n' : ℝ) ^ k * (Nat.clog 2 n' : ℝ) / (b : ℝ) ^ k) * (t : ℝ) ^ k *
              (Real.log ((t * c : ℕ) : ℝ) + 1) := by ring
        _ ≤ (9 * (k : ℝ) * 4 ^ (2 * k) * 2 ^ k * 2 ^ k * Klog) *
              (2 ^ k * M) * (t : ℝ) ^ k * (Real.log ((t * c : ℕ) : ℝ) + 1) := by gcongr
        _ = 9 * (k : ℝ) * 4 ^ (2 * k) * 2 ^ k * 2 ^ k * Klog * 2 ^ k * M * (t : ℝ) ^ k *
              (Real.log ((t * c : ℕ) : ℝ) + 1) := by ring
    have h2_bound :
        (b : ℝ) * (9 * (k : ℝ) * 4 ^ (2 * k) * ((t : ℝ) + 1) ^ k * ((c' : ℝ) + 1) ^ k *
          ((Nat.log 2 (t + 1) : ℝ) + (Nat.log 2 (c' + 1) : ℝ) + 4)) ≤
        9 * (k : ℝ) * 4 ^ (2 * k) * 2 ^ k * 2 ^ k * Klog * M * (t : ℝ) ^ k *
          (Real.log ((t * c : ℕ) : ℝ) + 1) := by
      have hlp := hlog_pair c' hc'_le_t
      calc (b : ℝ) * (9 * (k : ℝ) * 4 ^ (2 * k) * ((t : ℝ) + 1) ^ k * ((c' : ℝ) + 1) ^ k *
            ((Nat.log 2 (t + 1) : ℝ) + (Nat.log 2 (c' + 1) : ℝ) + 4))
          ≤ (b : ℝ) * (9 * (k : ℝ) * 4 ^ (2 * k) * (2 ^ k * (t : ℝ) ^ k) *
              (2 ^ k * (c' : ℝ) ^ k) * (Klog * (Real.log ((t * c : ℕ) : ℝ) + 1))) := by gcongr
        _ = (9 * (k : ℝ) * 4 ^ (2 * k) * 2 ^ k * 2 ^ k * Klog) * ((b : ℝ) * (c' : ℝ) ^ k) *
              (t : ℝ) ^ k * (Real.log ((t * c : ℕ) : ℝ) + 1) := by ring
        _ ≤ (9 * (k : ℝ) * 4 ^ (2 * k) * 2 ^ k * 2 ^ k * Klog) * M *
              (t : ℝ) ^ k * (Real.log ((t * c : ℕ) : ℝ) + 1) := by gcongr
    calc ((cardDisjointSSLoop k Z' t c' b b).countQueries honest : ℝ)
        ≤ (9 * (k : ℝ) * 4 ^ (2 * k) * 2 ^ k * 2 ^ k * Klog * 2 ^ k +
            9 * (k : ℝ) * 4 ^ (2 * k) * 2 ^ k * 2 ^ k * Klog) * M * (t : ℝ) ^ k *
              (Real.log ((t * c : ℕ) : ℝ) + 1) := by linarith
      _ = C₀ * ((Z.card : ℝ) ^ k * (c : ℝ) ^ (k ^ 2)) ^ ((1 : ℝ) / (k + 1)) * (t : ℝ) ^ k *
            ((Real.log (Z.card : ℝ) + 1) ^ ((1 : ℝ) / (k + 1)) *
              (Real.log ((t * c : ℕ) : ℝ) + 1)) := by
          simp only [C₀, M]; ring

end Papers.arxiv_2112_04244
