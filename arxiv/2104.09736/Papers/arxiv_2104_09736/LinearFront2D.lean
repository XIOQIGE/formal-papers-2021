module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ke Shang, Hisao Ishibuchi, Weiyu Chen, Yang
   Nan, Weiduo Liao, "Hypervolume-Optimal $\mu$-Distributions on Line/Plane-based Pareto Fronts
   in Three Dimensions", arXiv:2104.09736 (v1), https://arxiv.org/abs/2104.09736, DOI:
   https://doi.org/10.1109/TEVC.2021.3093114. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_09736.Basic

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two-Dimensional Linear Pareto Front and Brockhoff's Characterization

Exact 2D hypervolume gap identity on `linearFront2D`, Brockhoff's optimal `\mu`-distribution
(`journal_version.tex:290-308`), boundary cases at `![r, r]`, `![r, 0]`, and `![0, 0]`
(`journal_version.tex:162-173`), Type I 3D-to-2D reduction (`journal_version.tex:197`), and the
`journal_version.tex:307` endpoint erratum counterexample (`arXiv:2104.09736v1`).
-/

public section

namespace Papers.arxiv_2104_09736

private lemma fin_sub_one_cast {μ : ℕ} (hμ : 1 ≤ μ) :
    ((⟨μ - 1, by omega⟩ : Fin μ) : ℝ) = (μ : ℝ) - 1 := by simp [Nat.cast_sub hμ]
private lemma volume_null_hyperplane_fin2 (i : Fin 2) (c : ℝ) :
    MeasureTheory.volume {z : Fin 2 → ℝ | z i = c} = 0 := by
  rw [show {z : Fin 2 → ℝ | z i = c} = (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 ↦ ℝ) i)
      ⁻¹' ({c} ×ˢ Set.univ) by ext z; simp [MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv],
    (MeasureTheory.volume_preserving_piFinSuccAbove _ i).measure_preimage ((MeasurableSet.singleton
      c).prod MeasurableSet.univ).nullMeasurableSet, MeasureTheory.Measure.volume_eq_prod,
    MeasureTheory.Measure.prod_prod, Real.volume_singleton, zero_mul]
private lemma volume_eq_of_subset_union_axes {S T : Set (Fin 2 → ℝ)} {a b : ℝ} (hTS : T ⊆ S)
    (hST : S ⊆ T ∪ ({z : Fin 2 → ℝ | z 0 = a} ∪ {z : Fin 2 → ℝ | z 1 = b})) :
    MeasureTheory.volume S = MeasureTheory.volume T := le_antisymm ((MeasureTheory.measure_mono
  hST).trans ((MeasureTheory.measure_union_le _ _).trans_eq (by rw [MeasureTheory.measure_union_null
    (volume_null_hyperplane_fin2 0 a) (volume_null_hyperplane_fin2 1 b), add_zero])))
  (MeasureTheory.measure_mono hTS)
private lemma strictMono_unique_of_image_eq {μ : ℕ} {x y : Fin μ → ℝ} (hx : StrictMono x)
    (hy : StrictMono y) (himg : ∀ a, (∃ i, x i = a) ↔ (∃ j, y j = a)) : x = y := by
  have half : ∀ (a b : Fin μ → ℝ), StrictMono a → StrictMono b → (∀ t, (∃ i, a i = t) →
      ∃ j, b j = t) → ∀ n (hn : n < μ), b ⟨n, hn⟩ ≤ a ⟨n, hn⟩ := fun a b ha hb hab n ↦ by
    induction n using Nat.strong_induction_on with | ind n ih =>
      intro hn; by_contra! hlt; obtain ⟨j, hj⟩ := hab (a ⟨n, hn⟩) ⟨⟨n, hn⟩, rfl⟩
      rcases lt_trichotomy j.val n with h | h | h <;> [linarith [ih j.val h j.isLt, ha (show j <
        ⟨n, hn⟩ from h)]; (rw [show j = ⟨n, hn⟩ from Fin.ext h] at hj; linarith);
        linarith [hb (show ⟨n, hn⟩ < j from h)]]
  ext ⟨k, hk⟩; exact le_antisymm (half y x hy hx (fun t ↦ (himg t).mpr) k hk)
    (half x y hx hy (fun t ↦ (himg t).mp) k hk)

/-- Any `μ`-element subset `B` of `linearFront2D` is uniquely represented by a strictly increasing
map `x : Fin μ → ℝ` into `[0, 1]` via `k ↦ ![x k, 1 - x k]`. -/
theorem linearFront2D_representation {μ : ℕ} {B : Finset (Fin 2 → ℝ)}
    (hB : (B : Set (Fin 2 → ℝ)) ⊆ linearFront2D) (hcard : B.card = μ) :
    ∃! x : Fin μ → ℝ, StrictMono x ∧ (∀ k, 0 ≤ x k ∧ x k ≤ 1) ∧
      B = Finset.univ.image fun k : Fin μ ↦ ![x k, 1 - x k] := by
  have hinj : Set.InjOn (fun p : Fin 2 → ℝ ↦ p 0) B := fun p hp q hq h0 ↦ by
    have := mem_linearFront2D_iff.mp (hB hp); have := mem_linearFront2D_iff.mp (hB hq)
    ext i; fin_cases i <;> [exact h0; (dsimp; linarith)]
  let e := (B.image (· 0)).orderIsoOfFin ((Finset.card_image_of_injOn hinj).trans hcard)
  let x : Fin μ → ℝ := fun k ↦ (e k : ℝ)
  have hx_mem : ∀ k, 0 ≤ x k ∧ x k ≤ 1 := fun k ↦ by
    obtain ⟨p, hpB, _⟩ := Finset.mem_image.mp (e k).property
    have := mem_linearFront2D_iff.mp (hB hpB); dsimp [x]; exact ⟨by linarith, by linarith⟩
  have hB_eq : B = Finset.univ.image fun k : Fin μ ↦ ![x k, 1 - x k] := by
    ext p; simp only [Finset.mem_image, Finset.mem_univ, true_and]; constructor
    · intro hpB; have := mem_linearFront2D_iff.mp (hB hpB)
      have hj0 : x (e.symm ⟨p 0, Finset.mem_image.mpr ⟨p, hpB, rfl⟩⟩) = p 0 := by simp [x]
      exact ⟨_, by ext i; fin_cases i <;> dsimp <;> linarith⟩
    · rintro ⟨k, rfl⟩; obtain ⟨p, hpB, hp0⟩ := Finset.mem_image.mp (e k).property
      have := mem_linearFront2D_iff.mp (hB hpB)
      exact (show ![x k, 1 - x k] = p by
        ext i; fin_cases i <;> [exact hp0.symm; (dsimp [x]; linarith)]) ▸ hpB
  have hmem : ∀ {f g : Fin μ → ℝ}, (Finset.univ.image fun k ↦ ![f k, 1 - f k]) =
      Finset.univ.image (fun k ↦ ![g k, 1 - g k]) → ∀ a, (∃ i, f i = a) → ∃ j, g j = a :=
    fun h a ⟨i, hi⟩ ↦ by
      obtain ⟨j, _, hj⟩ :=
        Finset.mem_image.mp (h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i))
      exact ⟨j, by simpa [hi] using congrFun hj 0⟩
  exact ⟨x, ⟨fun _ _ h ↦ e.strictMono h, hx_mem, hB_eq⟩, fun y ⟨hy_mono, _, hyB⟩ ↦
    strictMono_unique_of_image_eq hy_mono (fun _ _ h ↦ e.strictMono h) fun a ↦
      ⟨hmem (hyB.symm.trans hB_eq) a, hmem (hB_eq.symm.trans hyB) a⟩⟩

/-- Extended sequence `(r₁, x 0, ..., x (μ - 1), 1 - r₂)` on `Fin (μ + 2)`. -/
@[expose] def linearFront2DExt {μ : ℕ} (x : Fin μ → ℝ) (r₁ r₂ : ℝ) (k : Fin (μ + 2)) : ℝ :=
  if hk0 : k.val = 0 then r₁ else if hk : k.val ≤ μ then x ⟨k.val - 1, by omega⟩ else 1 - r₂
@[simp] theorem linearFront2DExt_zero {μ : ℕ} (x : Fin μ → ℝ) (r₁ r₂ : ℝ) :
    linearFront2DExt x r₁ r₂ 0 = r₁ := by simp [linearFront2DExt]
@[simp] theorem linearFront2DExt_last {μ : ℕ} (x : Fin μ → ℝ) (r₁ r₂ : ℝ) :
    linearFront2DExt x r₁ r₂ (Fin.last (μ + 1)) = 1 - r₂ := by simp [linearFront2DExt]
private lemma linearFront2DExt_succ_val {μ : ℕ} (x : Fin μ → ℝ) (r₁ r₂ : ℝ) {k : ℕ} (hk : k < μ) :
    linearFront2DExt x r₁ r₂ ⟨k + 1, by omega⟩ = x ⟨k, hk⟩ := by
  simp [linearFront2DExt, show k + 1 ≤ μ from hk]
private lemma monotone_linearFront2DExt {μ : ℕ} {x : Fin μ → ℝ} (hx_mono : Monotone x)
    (hx_mem : ∀ k, 0 ≤ x k ∧ x k ≤ 1) {r₁ r₂ : ℝ} (hr₁ : r₁ ≤ 0) (hr₂ : r₂ ≤ 0) :
    Monotone (linearFront2DExt x r₁ r₂) := fun ⟨i, hi⟩ ⟨j, hj⟩ hij ↦ by
  have hij' : i ≤ j := hij; simp only [linearFront2DExt]; split_ifs with hi0 hij1 hj0 hj1 <;>
    first | exact le_rfl | omega | linarith [(hx_mem ⟨j - 1, by omega⟩).1] |
      linarith [(hx_mem ⟨i - 1, by omega⟩).2] | exact hx_mono (Fin.mk_le_mk.mpr (by omega)) |
      linarith

/-- Gap sequence `xExt k.succ - xExt k.castSucc` on `Fin (μ + 1)`. -/
@[expose] def linearFront2DGap {μ : ℕ} (x : Fin μ → ℝ) (r₁ r₂ : ℝ) (k : Fin (μ + 1)) : ℝ :=
  linearFront2DExt x r₁ r₂ k.succ - linearFront2DExt x r₁ r₂ k.castSucc
@[simp] theorem linearFront2DGap_apply {μ : ℕ} (x : Fin μ → ℝ) (r₁ r₂ : ℝ) (k : Fin (μ + 1)) :
    linearFront2DGap x r₁ r₂ k =
      linearFront2DExt x r₁ r₂ k.succ - linearFront2DExt x r₁ r₂ k.castSucc := rfl
private lemma sum_sub_succ_castSucc {n : ℕ} (f : Fin (n + 1) → ℝ) :
    ∑ k : Fin n, (f k.succ - f k.castSucc) = f (Fin.last n) - f 0 := by
  induction n with | zero => simp | succ n ih =>
    rw [Fin.sum_univ_castSucc, show ∑ i : Fin n, (f i.castSucc.succ - f i.castSucc.castSucc) =
      ∑ i : Fin n, (f i.succ.castSucc - f i.castSucc.castSucc) from rfl,
      ih (fun k ↦ f k.castSucc), Fin.castSucc_zero, Fin.succ_last]; ring

/-- The gaps `linearFront2DGap x r₁ r₂` sum to `1 - r₁ - r₂`. -/
theorem sum_linearFront2DGap {μ : ℕ} (x : Fin μ → ℝ) (r₁ r₂ : ℝ) :
    ∑ k : Fin (μ + 1), linearFront2DGap x r₁ r₂ k = 1 - r₁ - r₂ := by
  simp only [linearFront2DGap_apply]; rw [sum_sub_succ_castSucc, linearFront2DExt_last,
    linearFront2DExt_zero]; ring
private lemma linearFront2DGap_zero_of_pos {μ : ℕ} (hμ : 1 ≤ μ) (x : Fin μ → ℝ) (r₁ r₂ : ℝ) :
    linearFront2DGap x r₁ r₂ 0 = x ⟨0, by omega⟩ - r₁ := by
  rw [linearFront2DGap_apply, Fin.castSucc_zero, linearFront2DExt_zero]
  exact congrArg (· - r₁) (linearFront2DExt_succ_val x r₁ r₂ hμ)
private lemma linearFront2DGap_last_of_pos {μ : ℕ} (hμ : 1 ≤ μ) (x : Fin μ → ℝ) (r₁ r₂ : ℝ) :
    linearFront2DGap x r₁ r₂ (Fin.last μ) = 1 - r₂ - x ⟨μ - 1, by omega⟩ := by
  rw [linearFront2DGap_apply, Fin.succ_last, linearFront2DExt_last, show (Fin.last μ).castSucc =
    ⟨(μ - 1) + 1, by omega⟩ from Fin.ext (by simp; omega), linearFront2DExt_succ_val x r₁ r₂
    (by omega)]
private lemma linearFront2DGap_succ_val {μ : ℕ} (x : Fin μ → ℝ) (r₁ r₂ : ℝ) {i : ℕ}
    (hi : i + 1 < μ) : linearFront2DGap x r₁ r₂ ⟨i + 1, by omega⟩ =
      x ⟨i + 1, hi⟩ - x ⟨i, by omega⟩ := by
  rw [linearFront2DGap_apply]; exact congrArg₂ (· - ·) (linearFront2DExt_succ_val x r₁ r₂ hi)
    (linearFront2DExt_succ_val x r₁ r₂ (by omega))
private lemma sum_fin_succ_split {μ : ℕ} (hμ : 1 ≤ μ) (f : Fin (μ + 1) → ℝ) :
    ∑ k : Fin (μ + 1), f k =
      f 0 + f (Fin.last μ) + ∑ j : Fin (μ - 1), f ⟨(j : ℕ) + 1, by omega⟩ := by
  cases μ with | zero => omega | succ m =>
    rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc, Fin.succ_last, show ∑ i : Fin m,
      f i.castSucc.succ = ∑ j : Fin (m + 1 - 1), f ⟨(j : ℕ) + 1, by omega⟩ from rfl]; ring

/-- Exact 2D hypervolume algebraic identity for any monotone sequence `x : Fin μ → ℝ` in
`[0, 1]` and reference point `![r₁, r₂]` with `r₁ ≤ 0` and `r₂ ≤ 0`. -/
theorem hvMax_linearFront2D_identity {μ : ℕ} (x : Fin μ → ℝ) (hx_mono : Monotone x)
    (hx_mem : ∀ k, 0 ≤ x k ∧ x k ≤ 1) {r₁ r₂ : ℝ} (hr₁ : r₁ ≤ 0) (hr₂ : r₂ ≤ 0) :
    2 * hvMax (Finset.univ.image fun k : Fin μ ↦ ![x k, 1 - x k]) ![r₁, r₂] =
      (1 - r₁ - r₂) ^ 2 - ∑ k : Fin (μ + 1),
        (linearFront2DExt x r₁ r₂ k.succ - linearFront2DExt x r₁ r₂ k.castSucc) ^ 2 := by
  let A := Finset.univ.image fun k : Fin μ ↦ ![x k, 1 - x k]
  let xExt := linearFront2DExt x r₁ r₂; let d := linearFront2DGap x r₁ r₂
  have hxExt_mono := monotone_linearFront2DExt hx_mono hx_mem hr₁ hr₂
  let R : Fin μ → Set (Fin 2 → ℝ) := fun k ↦ Set.pi Set.univ fun i : Fin 2 ↦
    Set.Ioc (![xExt k.castSucc.castSucc, r₂] i) (![x k, 1 - x k] i)
  have hR_disj : Pairwise fun k₁ k₂ ↦ Disjoint (R k₁) (R k₂) := fun k₁ k₂ hne ↦ by
    wlog hlt : k₁ < k₂ generalizing k₁ k₂
    · exact (this k₂ k₁ hne.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)).symm
    refine Set.disjoint_left.mpr fun z hz1 hz2 ↦ ?_
    have h1 := hz1 0 (Set.mem_univ _); have h2 := hz2 0 (Set.mem_univ _)
    have hle : xExt ⟨k₁.val + 1, by omega⟩ ≤ xExt k₂.castSucc.castSucc :=
      hxExt_mono (Fin.mk_le_mk.mpr (by omega : k₁.val + 1 ≤ k₂.val))
    dsimp only [xExt] at hle; rw [linearFront2DExt_succ_val x r₁ r₂ k₁.isLt] at hle
    dsimp at h1 h2; linarith [h1.2, h2.1]
  have hR_sub : (⋃ k, R k) ⊆ dominatedRegionMaxBox A ![r₁, r₂] := fun z hz ↦ by
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hz
    have h0 := hk 0 (Set.mem_univ _); have h1 := hk 1 (Set.mem_univ _); dsimp at h0 h1
    have hr1 : r₁ ≤ xExt k.castSucc.castSucc := by simpa [xExt] using hxExt_mono (Fin.zero_le _)
    exact mem_dominatedRegionMaxBox_iff.mpr ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ k),
      fun i ↦ by fin_cases i <;> dsimp <;> linarith [h0.1, h1.1, hr1],
      fun i ↦ by fin_cases i <;> dsimp <;> linarith [h0.2, h1.2]⟩
  have hbox_sub : dominatedRegionMaxBox A ![r₁, r₂] ⊆ (⋃ k, R k) ∪
      ({z : Fin 2 → ℝ | z 0 = r₁} ∪ {z : Fin 2 → ℝ | z 1 = r₂}) := fun z hz ↦ by
    obtain ⟨_, hpA, hrz, hzp⟩ := mem_dominatedRegionMaxBox_iff.mp hz
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hpA
    by_cases hz0 : z 0 = r₁; · exact Or.inr (Or.inl hz0)
    by_cases hz1 : z 1 = r₂; · exact Or.inr (Or.inr hz1)
    let F := Finset.univ.filter fun i : Fin μ ↦ z 0 ≤ x i
    let k := F.min' ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hzp 0⟩⟩
    refine Or.inl (Set.mem_iUnion.mpr ⟨k, fun i _ ↦ ?_⟩); fin_cases i
    · refine ⟨?_, (Finset.mem_filter.mp (F.min'_mem _)).2⟩
      rcases Nat.eq_zero_or_pos k.val with hk0 | _
      · rw [show xExt k.castSucc.castSucc = r₁ from (Fin.ext hk0 : k.castSucc.castSucc = 0) ▸
          linearFront2DExt_zero x r₁ r₂]; exact lt_of_le_of_ne (hrz 0) (Ne.symm hz0)
      · let k' : Fin μ := ⟨k.val - 1, by omega⟩
        have hgt := not_le.mp fun hm ↦ not_le_of_gt (Fin.lt_def.mpr (by dsimp [k']; omega))
          (F.min'_le k' (Finset.mem_filter.mpr ⟨Finset.mem_univ k', hm⟩))
        rwa [show xExt k.castSucc.castSucc = x k' from (show k.castSucc.castSucc = ⟨k'.val + 1,
          by omega⟩ from Fin.ext (by dsimp [k']; omega)) ▸
          linearFront2DExt_succ_val _ _ _ k'.isLt]
    · have hkj := hx_mono (F.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hzp 0⟩))
      have hj1 := hzp 1; dsimp at hj1 ⊢; exact ⟨lt_of_le_of_ne (hrz 1) (Ne.symm hz1), by linarith⟩
  have hR_vol : ∀ k : Fin μ, 2 * MeasureTheory.volume.real (R k) =
      ((1 - r₂ - xExt k.castSucc.castSucc) ^ 2 - (1 - r₂ - xExt k.succ.castSucc) ^ 2) -
        d k.castSucc ^ 2 := fun k ↦ by
    have hxk : xExt k.succ.castSucc = x k := linearFront2DExt_succ_val x r₁ r₂ k.isLt
    have hbox : ∀ i, ![xExt k.castSucc.castSucc, r₂] i ≤ ![x k, 1 - x k] i := fun i ↦ by
      fin_cases i <;>
        [exact hxk ▸ hxExt_mono (Fin.castSucc_le_succ _); (dsimp; linarith [(hx_mem k).2])]
    rw [MeasureTheory.measureReal_def, Real.volume_pi_Ioc_toReal hbox, Fin.prod_univ_two]
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, d, xExt] at hxk ⊢
    rw [linearFront2DGap_apply, show k.castSucc.succ = k.succ.castSucc from rfl, hxk]; ring
  rw [hvMax_eq_volume_box, MeasureTheory.measureReal_def, volume_eq_of_subset_union_axes hR_sub
    hbox_sub, ← MeasureTheory.measureReal_def, MeasureTheory.measureReal_iUnion_fintype hR_disj
    (fun _ ↦ MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc) fun _ ↦ by
      rw [Real.volume_pi_Ioc]; exact (ENNReal.prod_lt_top fun _ _ ↦ ENNReal.ofReal_lt_top).ne,
    Finset.mul_sum]; simp_rw [hR_vol, Finset.sum_sub_distrib]
  have hL : d (Fin.last μ) = 1 - r₂ - xExt (Fin.last μ).castSucc := by
    dsimp only [d, xExt]; rw [linearFront2DGap_apply, Fin.succ_last, linearFront2DExt_last]
  have htel := sum_sub_succ_castSucc (fun m : Fin (μ + 1) ↦ (1 - r₂ - xExt m.castSucc) ^ 2)
  rw [Finset.sum_sub_distrib, show xExt (0 : Fin (μ + 1)).castSucc = r₁ from
    linearFront2DExt_zero x r₁ r₂, ← hL] at htel
  have hsumd := Fin.sum_univ_castSucc (fun k : Fin (μ + 1) ↦ d k ^ 2)
  simp_rw [← linearFront2DGap_apply]; change _ = (1 - r₁ - r₂) ^ 2 - ∑ k, d k ^ 2
  linarith [show (1 - r₂ - r₁) ^ 2 = (1 - r₁ - r₂) ^ 2 by ring]

/-- General endpoint upper bound for `2 * hvMax` on `linearFront2D` when `2 ≤ μ`. -/
theorem hvMax_linearFront2D_le_endpoints {μ : ℕ} (hμ : 2 ≤ μ) (x : Fin μ → ℝ)
    (hx_mono : Monotone x) (hx_mem : ∀ k, 0 ≤ x k ∧ x k ≤ 1)
    {r₁ r₂ : ℝ} (hr₁ : r₁ ≤ 0) (hr₂ : r₂ ≤ 0) :
    2 * hvMax (Finset.univ.image fun k : Fin μ ↦ ![x k, 1 - x k]) ![r₁, r₂] ≤
      (1 - r₁ - r₂) ^ 2 - (x ⟨0, by omega⟩ - r₁) ^ 2 - (1 - r₂ - x ⟨μ - 1, by omega⟩) ^ 2 -
        (x ⟨μ - 1, by omega⟩ - x ⟨0, by omega⟩) ^ 2 / (μ - 1 : ℝ) := by
  rw [hvMax_linearFront2D_identity x hx_mono hx_mem hr₁ hr₂]; simp_rw [← linearFront2DGap_apply]
  have hmid : ∑ j : Fin (μ - 1), linearFront2DGap x r₁ r₂ ⟨(j : ℕ) + 1, by omega⟩ =
      x ⟨μ - 1, by omega⟩ - x ⟨0, by omega⟩ := by
    simp_rw [fun j : Fin (μ - 1) ↦ linearFront2DGap_succ_val x r₁ r₂ (by omega : j.val + 1 < μ)]
    exact sum_sub_succ_castSucc (fun k : Fin ((μ - 1) + 1) ↦ x ⟨k.val, by omega⟩)
  have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin (μ - 1))))
    (f := fun j ↦ linearFront2DGap x r₁ r₂ ⟨(j : ℕ) + 1, by omega⟩)
  rw [Finset.card_univ, Fintype.card_fin, hmid, Nat.cast_sub (by omega), Nat.cast_one] at hcs
  have hdiv := (div_le_iff₀' (sub_pos.mpr (by exact_mod_cast (by omega : 1 < μ)))).mpr hcs
  rw [sum_fin_succ_split (by omega : 1 ≤ μ) (fun k ↦ linearFront2DGap x r₁ r₂ k ^ 2),
    linearFront2DGap_zero_of_pos (by omega), linearFront2DGap_last_of_pos (by omega)]; linarith

/-! ### Brockhoff's optimal-distribution characterization and boundary specializations -/

/-- Brockhoff left parameter `F_l` for `linearFront2D` (`f(x) = 1 - x`). -/
@[expose] noncomputable def brockhoffFl (μ : ℕ) (r₁ r₂ : ℝ) : ℝ :=
  min (1 - r₁) (min ((μ + 1 : ℝ) / μ - (1 / μ) * (1 - (1 - r₂))) ((μ : ℝ) / (μ - 1)))

/-- Brockhoff right parameter `F_r` for `linearFront2D` (`f⁻¹(y) = 1 - y`). -/
@[expose] noncomputable def brockhoffFr (μ : ℕ) (r₁ r₂ : ℝ) : ℝ :=
  min (1 - r₂) (min ((μ + 1 : ℝ) / μ - (1 / μ) * (1 - (1 - r₁))) ((μ : ℝ) / (μ - 1)))

/-- Symmetry relating `brockhoffFr` and `brockhoffFl`. -/
theorem brockhoffFr_eq_brockhoffFl_swap (μ : ℕ) (r₁ r₂ : ℝ) :
    brockhoffFr μ r₁ r₂ = brockhoffFl μ r₂ r₁ := rfl

/-- Brockhoff's `i`-th optimal `x`-coordinate (`0`-indexed over `Fin μ`). -/
@[expose] noncomputable def brockhoffOptX (μ : ℕ) (r₁ r₂ : ℝ) (i : Fin μ) : ℝ :=
  (1 - brockhoffFl μ r₁ r₂) +
    ((i : ℝ) + 1) / (μ + 1 : ℝ) * (brockhoffFr μ r₁ r₂ - (1 - brockhoffFl μ r₁ r₂))

/-- Brockhoff's optimal `μ`-point set on `linearFront2D`. -/
@[expose] noncomputable def brockhoffOptSet (μ : ℕ) (r₁ r₂ : ℝ) : Finset (Fin 2 → ℝ) :=
  Finset.univ.image fun i : Fin μ ↦ ![brockhoffOptX μ r₁ r₂ i, 1 - brockhoffOptX μ r₁ r₂ i]
@[simp, grind =] theorem mem_brockhoffOptSet_iff {μ : ℕ} {r₁ r₂ : ℝ} {p : Fin 2 → ℝ} :
    p ∈ brockhoffOptSet μ r₁ r₂ ↔
      ∃ i : Fin μ, p = ![brockhoffOptX μ r₁ r₂ i, 1 - brockhoffOptX μ r₁ r₂ i] := by
  simp [brockhoffOptSet, eq_comm]

/-- Brockhoff's optimal solutions are equispaced along `linearFront2D`. -/
theorem lemma1_equispaced {μ : ℕ} (hμ : 2 ≤ μ) (r₁ r₂ : ℝ) (j : Fin (μ - 1)) :
    brockhoffOptX μ r₁ r₂ (j.succ.cast (Nat.sub_add_cancel (by omega))) -
      brockhoffOptX μ r₁ r₂ (j.castSucc.cast (Nat.sub_add_cancel (by omega))) =
      (brockhoffFr μ r₁ r₂ - (1 - brockhoffFl μ r₁ r₂)) / (μ + 1 : ℝ) := by
  simp only [brockhoffOptX, Fin.val_cast, Fin.val_succ, Fin.val_castSucc, Nat.cast_add,
    Nat.cast_one]; field_simp [show (μ : ℝ) + 1 ≠ 0 by positivity]; ring

private lemma brockhoffFl_eq {μ : ℕ} (hμ : 1 ≤ μ) (a b : ℝ) : brockhoffFl μ a b =
    min (1 - a) (min (((μ : ℝ) + 1 - b) / μ) ((μ : ℝ) / (μ - 1))) := by
  have hm0 : (μ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  dsimp only [brockhoffFl]; congr 1; congr 1; field_simp [hm0]; ring
private lemma brockhoff_left_kkt {μ : ℕ} (hμ : 2 ≤ μ) {r₁ r₂ : ℝ} (hr₁ : r₁ ≤ 0) (hr₂ : r₂ ≤ 0) :
    r₁ ≤ 1 - brockhoffFl μ r₁ r₂ ∧
      0 < (brockhoffFr μ r₁ r₂ - (1 - brockhoffFl μ r₁ r₂)) / (μ + 1 : ℝ) ∧
      0 ≤ (1 - brockhoffFl μ r₁ r₂) +
        (brockhoffFr μ r₁ r₂ - (1 - brockhoffFl μ r₁ r₂)) / (μ + 1 : ℝ) ∧
      ((1 - brockhoffFl μ r₁ r₂) - r₁) * ((1 - brockhoffFl μ r₁ r₂) +
        (brockhoffFr μ r₁ r₂ - (1 - brockhoffFl μ r₁ r₂)) / (μ + 1 : ℝ)) = 0 := by
  have ⟨hm0, hm1, hmp1⟩ : (0 : ℝ) < μ ∧ (0 : ℝ) < (μ : ℝ) - 1 ∧ (0 : ℝ) < (μ : ℝ) + 1 :=
    ⟨by exact_mod_cast (by omega : 0 < μ), sub_pos.mpr (by exact_mod_cast (by omega : 1 < μ)),
      by positivity⟩
  set Fl := brockhoffFl μ r₁ r₂; set Fr := brockhoffFr μ r₁ r₂
  set h := (Fr - (1 - Fl)) / (μ + 1 : ℝ)
  let M (a b : ℝ) := min (1 - a) (min (((μ : ℝ) + 1 - b) / μ) ((μ : ℝ) / (μ - 1)))
  have hFl : Fl = M r₁ r₂ := brockhoffFl_eq (by omega) r₁ r₂
  have hFr : Fr = M r₂ r₁ := brockhoffFl_eq (by omega) r₂ r₁
  have hge1 : ∀ {a b : ℝ}, a ≤ 0 → b ≤ 0 → 1 ≤ M a b := fun _ _ ↦ le_min (by linarith)
    (le_min ((le_div_iff₀ hm0).mpr (by linarith)) ((le_div_iff₀ hm1).mpr (by linarith)))
  suffices hcomp : 0 ≤ (1 - Fl) + h ∧ ((1 - Fl) - r₁) * ((1 - Fl) + h) = 0 from
    ⟨by linarith [show Fl ≤ 1 - r₁ from by rw [hFl]; exact min_le_left _ _],
     div_pos (by linarith [hFl ▸ hge1 hr₁ hr₂, hFr ▸ hge1 hr₂ hr₁]) hmp1, hcomp⟩
  rcases le_total (1 - r₁) (min (((μ : ℝ) + 1 - r₂) / μ) ((μ : ℝ) / (μ - 1))) with ha | ha
  · have hFl_v : Fl = 1 - r₁ := hFl.trans (min_eq_left ha)
    have ha1 := (le_div_iff₀ hm0).mp (ha.trans (min_le_left _ _))
    have ha2 := (le_div_iff₀ hm1).mp (ha.trans (min_le_right _ _))
    have hFr_ge : -((μ : ℝ) * r₁) ≤ Fr := hFr ▸ le_min (by linarith)
      (le_min ((le_div_iff₀ hm0).mpr (by nlinarith)) ((le_div_iff₀ hm1).mpr (by nlinarith)))
    refine ⟨nonneg_of_mul_nonneg_right (by
      dsimp [h]; rw [hFl_v]; field_simp [hmp1.ne']; linarith) hmp1, by rw [hFl_v]; ring⟩
  · suffices hz : (1 - Fl) + h = 0 from ⟨hz.ge, by rw [hz, mul_zero]⟩
    rcases le_total (((μ : ℝ) + 1 - r₂) / μ) ((μ : ℝ) / (μ - 1)) with hb | hb
    · have hFl_v : Fl = ((μ : ℝ) + 1 - r₂) / μ :=
        hFl.trans ((min_eq_right ha).trans (min_eq_left hb))
      rw [min_eq_left hb, div_le_iff₀ hm0] at ha; rw [div_le_div_iff₀ hm0 hm1] at hb
      have hFr_v : Fr = 1 - r₂ := hFr ▸ min_eq_left
        (le_min ((le_div_iff₀ hm0).mpr (by nlinarith)) ((le_div_iff₀ hm1).mpr (by nlinarith)))
      dsimp [h]; rw [hFl_v, hFr_v]; field_simp [hm0.ne', hmp1.ne']; ring
    · have hFl_v : Fl = (μ : ℝ) / (μ - 1) := hFl.trans ((min_eq_right ha).trans (min_eq_right hb))
      rw [min_eq_right hb, div_le_iff₀ hm1] at ha; rw [div_le_div_iff₀ hm1 hm0] at hb
      have hFr_v : Fr = (μ : ℝ) / (μ - 1) := hFr ▸ le_antisymm ((min_le_right _ _).trans
        (min_le_right _ _)) (le_min ((div_le_iff₀ hm1).mpr (by nlinarith))
        (le_min ((div_le_div_iff₀ hm1 hm0).mpr (by nlinarith)) le_rfl))
      dsimp [h]; rw [hFl_v, hFr_v]; field_simp [hm1.ne', hmp1.ne']; ring
private lemma brockhoffOptX_zero {μ : ℕ} (hμ : 1 ≤ μ) (r₁ r₂ : ℝ) :
    brockhoffOptX μ r₁ r₂ ⟨0, by omega⟩ = (1 - brockhoffFl μ r₁ r₂) +
      (brockhoffFr μ r₁ r₂ - (1 - brockhoffFl μ r₁ r₂)) / (μ + 1 : ℝ) := by
  dsimp only [brockhoffOptX]; simp only [Nat.cast_zero, zero_add]; ring
private lemma one_sub_brockhoffOptX_last {μ : ℕ} (hμ : 1 ≤ μ) (r₁ r₂ : ℝ) :
    1 - brockhoffOptX μ r₁ r₂ ⟨μ - 1, by omega⟩ = (1 - brockhoffFl μ r₂ r₁) +
      (brockhoffFr μ r₂ r₁ - (1 - brockhoffFl μ r₂ r₁)) / (μ + 1 : ℝ) := by
  simp only [brockhoffOptX, fin_sub_one_cast hμ, brockhoffFr_eq_brockhoffFl_swap]
  field_simp [show (μ : ℝ) + 1 ≠ 0 by positivity]; ring
private lemma brockhoffOptX_strictMono {μ : ℕ} (hμ : 2 ≤ μ) {r₁ r₂ : ℝ} (hr₁ : r₁ ≤ 0)
    (hr₂ : r₂ ≤ 0) : StrictMono (brockhoffOptX μ r₁ r₂) := fun i j hij ↦ by
  have hh := (div_pos_iff_of_pos_right (by positivity : (0 : ℝ) < μ + 1)).mp
    (brockhoff_left_kkt hμ hr₁ hr₂).2.1
  dsimp only [brockhoffOptX]; gcongr; exact Nat.cast_lt.mpr hij
private lemma brockhoffOptX_mem_Icc {μ : ℕ} (hμ : 2 ≤ μ) {r₁ r₂ : ℝ} (hr₁ : r₁ ≤ 0)
    (hr₂ : r₂ ≤ 0) (i : Fin μ) : 0 ≤ brockhoffOptX μ r₁ r₂ i ∧ brockhoffOptX μ r₁ r₂ i ≤ 1 :=
  let hm := (brockhoffOptX_strictMono hμ hr₁ hr₂).monotone
  ⟨(brockhoffOptX_zero (Nat.le_of_succ_le hμ) r₁ r₂ ▸ (brockhoff_left_kkt hμ hr₁ hr₂).2.2.1).trans
    (hm (Fin.mk_le_mk.mpr (Nat.zero_le _))), (hm (Fin.mk_le_mk.mpr
      (Nat.le_sub_one_of_lt i.isLt))).trans (sub_nonneg.mp (one_sub_brockhoffOptX_last
      (Nat.le_of_succ_le hμ) r₁ r₂ ▸ (brockhoff_left_kkt hμ hr₂ hr₁).2.2.1))⟩
private lemma image_linearFront2D_subset_and_card {μ : ℕ} {x : Fin μ → ℝ} (hx : StrictMono x)
    (hx_mem : ∀ i, 0 ≤ x i ∧ x i ≤ 1) :
    ((Finset.univ.image fun i : Fin μ ↦ ![x i, 1 - x i] : Finset (Fin 2 → ℝ)) :
      Set (Fin 2 → ℝ)) ⊆ linearFront2D ∧
      (Finset.univ.image fun i : Fin μ ↦ ![x i, 1 - x i]).card = μ :=
  ⟨fun _ hp ↦ let ⟨i, _, h⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hp); h ▸
    mem_linearFront2D_iff.mpr ⟨(hx_mem i).1, by dsimp; linarith [(hx_mem i).2], by dsimp; ring⟩,
   by rw [Finset.card_image_of_injective _ (fun _ _ h ↦ hx.injective
     (by simpa using congrFun h 0)), Finset.card_univ, Fintype.card_fin]⟩

/-- `brockhoffOptSet μ r₁ r₂` lies on `linearFront2D` and has cardinality `μ` (`2 ≤ μ`, `r ≤ 0`). -/
theorem brockhoffOptSet_subset_and_card {μ : ℕ} (hμ : 2 ≤ μ) {r₁ r₂ : ℝ} (hr₁ : r₁ ≤ 0)
    (hr₂ : r₂ ≤ 0) : (brockhoffOptSet μ r₁ r₂ : Set (Fin 2 → ℝ)) ⊆ linearFront2D ∧
      (brockhoffOptSet μ r₁ r₂).card = μ :=
  image_linearFront2D_subset_and_card (brockhoffOptX_strictMono hμ hr₁ hr₂)
    (brockhoffOptX_mem_Icc hμ hr₁ hr₂)
private lemma eq_of_linearFront2DGap_eq {μ : ℕ} {x y : Fin μ → ℝ} {r₁ r₂ : ℝ}
    (hgap : ∀ k : Fin (μ + 1), linearFront2DGap x r₁ r₂ k = linearFront2DGap y r₁ r₂ k) :
    x = y := by
  ext ⟨i, hi⟩; suffices ∀ n (hn : n < μ), x ⟨n, hn⟩ = y ⟨n, hn⟩ from this i hi
  intro n; induction n with
  | zero => exact fun hn ↦ by have := hgap 0; rw [linearFront2DGap_zero_of_pos (by omega),
      linearFront2DGap_zero_of_pos (by omega)] at this; linarith
  | succ n ih => exact fun hn ↦ by have := hgap ⟨n + 1, by omega⟩; rw [linearFront2DGap_succ_val
      x r₁ r₂ hn, linearFront2DGap_succ_val y r₁ r₂ hn] at this; linarith [ih (by omega)]

/-- Generalization of Brockhoff's theorem to any `r₁ ≤ 0, r₂ ≤ 0` and `2 ≤ μ`:
`brockhoffOptSet μ r₁ r₂` is the unique hypervolume-optimal `μ`-distribution on `linearFront2D`. -/
theorem brockhoff_optimal_unique_of_nonpos {μ : ℕ} (hμ : 2 ≤ μ) {r₁ r₂ : ℝ} (hr₁ : r₁ ≤ 0)
    (hr₂ : r₂ ≤ 0) : IsHvOptimal linearFront2D ![r₁, r₂] μ (brockhoffOptSet μ r₁ r₂) ∧
      ∀ B : Finset (Fin 2 → ℝ), (B : Set (Fin 2 → ℝ)) ⊆ linearFront2D → B.card = μ →
        hvMax (brockhoffOptSet μ r₁ r₂) ![r₁, r₂] ≤ hvMax B ![r₁, r₂] →
        B = brockhoffOptSet μ r₁ r₂ := by
  have ⟨hA_sub, hA_card⟩ := brockhoffOptSet_subset_and_card hμ hr₁ hr₂; have h1 : 1 ≤ μ := by omega
  let xStar := brockhoffOptX μ r₁ r₂; let dx := linearFront2DGap xStar r₁ r₂
  set L := 1 - brockhoffFl μ r₁ r₂; set R := brockhoffFr μ r₁ r₂; set h := (R - L) / (μ + 1 : ℝ)
  have hL := brockhoff_left_kkt hμ hr₁ hr₂; have hR := brockhoff_left_kkt hμ hr₂ hr₁
  have hR_h : (brockhoffFr μ r₂ r₁ - (1 - brockhoffFl μ r₂ r₁)) / (μ + 1 : ℝ) = h := by
    dsimp [h, L, R]; simp only [brockhoffFr_eq_brockhoffFl_swap]; ring
  have hdx0 : dx 0 = (L - r₁) + h := by
    simp only [dx, xStar, L, R, h, linearFront2DGap_zero_of_pos h1, brockhoffOptX_zero h1]; ring
  have hdxL : dx (Fin.last μ) = ((1 - brockhoffFl μ r₂ r₁) - r₂) + h := by
    dsimp only [dx, xStar]; rw [linearFront2DGap_last_of_pos h1, sub_right_comm,
      one_sub_brockhoffOptX_last h1, hR_h]; ring
  have key_diff : ∀ y : Fin μ → ℝ, Monotone y → (∀ k, 0 ≤ y k ∧ y k ≤ 1) →
      2 * (hvMax (brockhoffOptSet μ r₁ r₂) ![r₁, r₂] -
        hvMax (Finset.univ.image fun k : Fin μ ↦ ![y k, 1 - y k]) ![r₁, r₂]) ≥
      ∑ k : Fin (μ + 1), (linearFront2DGap y r₁ r₂ k - dx k) ^ 2 := fun y hy_m hy_mem ↦ by
    let dy := linearFront2DGap y r₁ r₂; dsimp only [brockhoffOptSet]
    rw [mul_sub, hvMax_linearFront2D_identity xStar (brockhoffOptX_strictMono hμ hr₁ hr₂).monotone
      (brockhoffOptX_mem_Icc hμ hr₁ hr₂) hr₁ hr₂,
      hvMax_linearFront2D_identity y hy_m hy_mem hr₁ hr₂]; simp_rw [← linearFront2DGap_apply]
    have h0 : 0 ≤ (dx 0 - h) * (dy 0 - dx 0) := by
      dsimp only [dy]; rw [hdx0, linearFront2DGap_zero_of_pos h1 y r₁ r₂]
      nlinarith [(hy_mem ⟨0, h1⟩).1, hL.1, hL.2.2.1, hL.2.2.2]
    have hlast : 0 ≤ (dx (Fin.last μ) - h) * (dy (Fin.last μ) - dx (Fin.last μ)) := by
      have := hR_h ▸ hR.2.2.2; dsimp only [dy]; rw [hdxL, linearFront2DGap_last_of_pos h1 y r₁ r₂]
      nlinarith [(hy_mem ⟨μ - 1, by omega⟩).2, hR.1, hR_h ▸ hR.2.2.1]
    have hid : ∑ k, dy k ^ 2 - ∑ k, dx k ^ 2 =
        ∑ k, (dy k - dx k) ^ 2 + 2 * ∑ k, (dx k - h) * (dy k - dx k) := by
      rw [← Finset.sum_sub_distrib, show ∑ k, (dy k ^ 2 - dx k ^ 2) = ∑ k, ((dy k - dx k) ^ 2 +
        2 * ((dx k - h) * (dy k - dx k)) + 2 * (h * (dy k - dx k))) from
        Finset.sum_congr rfl fun _ _ ↦ by ring]
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, show ∑ k, (dy k - dx k) = 0 by
        rw [Finset.sum_sub_distrib, sum_linearFront2DGap, sum_linearFront2DGap, sub_self],
        mul_zero, add_zero]
    have hcross : ∑ k, (dx k - h) * (dy k - dx k) = (dx 0 - h) * (dy 0 - dx 0) +
        (dx (Fin.last μ) - h) * (dy (Fin.last μ) - dx (Fin.last μ)) := by
      rw [sum_fin_succ_split h1, Finset.sum_eq_zero (fun j _ ↦ by
        rw [show dx ⟨(j : ℕ) + 1, by omega⟩ = h from (linearFront2DGap_succ_val xStar r₁ r₂
          (by omega)).trans (lemma1_equispaced hμ r₁ r₂ j), sub_self, zero_mul]), add_zero]
    change ∑ k, (dy k - dx k) ^ 2 ≤ _; linarith
  refine ⟨⟨hA_sub, hA_card, fun B hB hc ↦ ?_⟩, fun B hB hc hle ↦ ?_⟩ <;>
    obtain ⟨y, ⟨hy_m, hy_mem, rfl⟩, -⟩ := linearFront2D_representation hB hc <;>
    have hk := key_diff y hy_m.monotone hy_mem <;>
    have hsq : 0 ≤ ∑ k : Fin (μ + 1), (linearFront2DGap y r₁ r₂ k - dx k) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  · linarith
  · have hsum0 : ∑ k : Fin (μ + 1), (linearFront2DGap y r₁ r₂ k - dx k) ^ 2 = 0 :=
      le_antisymm (by linarith) hsq
    exact (eq_of_linearFront2DGap_eq fun k ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum0 k
        (Finset.mem_univ k)))) ▸ rfl

/-- Brockhoff's optimal-distribution characterization on `linearFront2D` (`2 ≤ μ`, `r₁, r₂ < 0`). -/
theorem lemma1_brockhoff_optimal_unique {μ : ℕ} (hμ : 2 ≤ μ) {r₁ r₂ : ℝ} (hr₁ : r₁ < 0)
    (hr₂ : r₂ < 0) : IsHvOptimal linearFront2D ![r₁, r₂] μ (brockhoffOptSet μ r₁ r₂) ∧
      ∀ B : Finset (Fin 2 → ℝ), (B : Set (Fin 2 → ℝ)) ⊆ linearFront2D → B.card = μ →
        hvMax (brockhoffOptSet μ r₁ r₂) ![r₁, r₂] ≤ hvMax B ![r₁, r₂] →
        B = brockhoffOptSet μ r₁ r₂ := brockhoff_optimal_unique_of_nonpos hμ hr₁.le hr₂.le

private lemma brockhoffOptX_diag_eq {μ : ℕ} (hμ : 2 ≤ μ) {r : ℝ} (hr : r ≤ -1 / (μ - 1 : ℝ))
    (i : Fin μ) : brockhoffOptX μ r r i = (i : ℝ) / (μ - 1 : ℝ) := by
  have ⟨hm0, hm1⟩ : (0 : ℝ) < μ ∧ (0 : ℝ) < (μ : ℝ) - 1 :=
    ⟨by exact_mod_cast (by omega : 0 < μ), sub_pos.mpr (by exact_mod_cast (by omega : 1 < μ))⟩
  have hFl : brockhoffFl μ r r = (μ : ℝ) / (μ - 1) := by
    rw [brockhoffFl_eq (by omega)]; have hr' : r * (μ - 1) ≤ -1 := (le_div_iff₀ hm1).mp hr
    exact le_antisymm ((min_le_right _ _).trans (min_le_right _ _)) (le_min
      ((div_le_iff₀ hm1).mpr (by linarith)) (le_min ((div_le_div_iff₀ hm1 hm0).mpr (by nlinarith))
        le_rfl))
  dsimp only [brockhoffOptX]; rw [(brockhoffFr_eq_brockhoffFl_swap μ r r).trans hFl, hFl]
  field_simp [hm1.ne', show (μ : ℝ) + 1 ≠ 0 by positivity]; ring
private lemma hvMax_arith_zero {μ : ℕ} (hμ : 1 ≤ μ) (d r₁ r₂ : ℝ) (hd : 0 < d)
    (hlast : (μ : ℝ) - 1 ≤ d) (hr₁ : r₁ ≤ 0) (hr₂ : r₂ ≤ 0) :
    hvMax (Finset.univ.image fun i : Fin μ ↦ ![(i : ℝ) / d, 1 - (i : ℝ) / d]) ![r₁, r₂] =
      ((1 - r₁ - r₂) ^ 2 - (r₁ ^ 2 + (1 - r₂ - ((μ : ℝ) - 1) / d) ^ 2 +
        ((μ : ℝ) - 1) / d ^ 2)) / 2 := by
  let x : Fin μ → ℝ := fun i ↦ (i : ℝ) / d
  have hx_mem : ∀ k : Fin μ, 0 ≤ x k ∧ x k ≤ 1 := fun k ↦
    ⟨div_nonneg (Nat.cast_nonneg _) hd.le, (div_le_one hd).mpr (by
      have hk : (k : ℝ) ≤ (μ : ℝ) - 1 := by
        simpa [Nat.cast_sub hμ] using Nat.cast_le (α := ℝ).mpr (Nat.le_sub_one_of_lt k.isLt)
      exact hk.trans hlast)⟩
  have hid := hvMax_linearFront2D_identity x (fun _ _ hij ↦ div_le_div_of_nonneg_right
    (Nat.cast_le.mpr hij) hd.le) hx_mem hr₁ hr₂
  have hsum_sq : ∑ k : Fin (μ + 1), linearFront2DGap x r₁ r₂ k ^ 2 =
      r₁ ^ 2 + (1 - r₂ - ((μ : ℝ) - 1) / d) ^ 2 + ((μ : ℝ) - 1) / d ^ 2 := by
    rw [sum_fin_succ_split hμ, linearFront2DGap_zero_of_pos hμ, linearFront2DGap_last_of_pos hμ]
    simp_rw [fun j : Fin (μ - 1) ↦ show linearFront2DGap x r₁ r₂ ⟨(j : ℕ) + 1, by omega⟩ = 1 / d
      from by rw [linearFront2DGap_succ_val x r₁ r₂ (by omega)]; simp [x]; ring]
    simp only [x, fin_sub_one_cast hμ, Nat.cast_zero, zero_div, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  simp_rw [← linearFront2DGap_apply] at hid; linarith

/-- At `![r, r]` (`r ≤ -1 / (μ - 1)`, `2 ≤ μ`), `brockhoffOptSet μ r r` contains `![0, 1]` and
`![1, 0]` and achieves `hvMax = 1 / 2 + r * (r - 2) - 1 / (2 * (μ - 1))`. -/
theorem lemma1_diag_endpoints_and_hv {μ : ℕ} (hμ : 2 ≤ μ) {r : ℝ} (hr : r ≤ -1 / (μ - 1 : ℝ)) :
    (![0, 1] : Fin 2 → ℝ) ∈ brockhoffOptSet μ r r ∧
      (![1, 0] : Fin 2 → ℝ) ∈ brockhoffOptSet μ r r ∧
      hvMax (brockhoffOptSet μ r r) ![r, r] = 1 / 2 + r * (r - 2) - 1 / (2 * (μ - 1 : ℝ)) := by
  have hm1 : (0 : ℝ) < (μ : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < μ))
  have hr_neg : r ≤ 0 := hr.trans (div_nonpos_of_nonpos_of_nonneg (by norm_num) hm1.le)
  have hx := brockhoffOptX_diag_eq hμ hr
  have hhv := hvMax_arith_zero (by omega : 1 ≤ μ) (μ - 1 : ℝ) r r hm1 le_rfl hr_neg hr_neg
  rw [← show brockhoffOptSet μ r r = Finset.univ.image fun i : Fin μ ↦
      ![(i : ℝ) / (μ - 1 : ℝ), 1 - (i : ℝ) / (μ - 1 : ℝ)] from
    Finset.image_congr fun i _ ↦ by rw [hx i]] at hhv
  refine ⟨mem_brockhoffOptSet_iff.mpr ⟨⟨0, by omega⟩, by simp [hx]⟩,
    mem_brockhoffOptSet_iff.mpr ⟨⟨μ - 1, by omega⟩, by rw [hx, fin_sub_one_cast (by omega),
      div_self hm1.ne', sub_self]⟩, by rw [hhv]; field_simp [hm1.ne']; ring⟩

/-- Uniform `μ`-point set `{![i / μ, 1 - i / μ] | i < μ}` for `![r, 0]` (`r ≤ -1 / μ`). -/
@[expose] noncomputable def rightZeroOptSet (μ : ℕ) : Finset (Fin 2 → ℝ) :=
  Finset.univ.image fun i : Fin μ ↦ ![(i : ℝ) / μ, 1 - (i : ℝ) / μ]
@[simp, grind =] theorem mem_rightZeroOptSet_iff {μ : ℕ} {p : Fin 2 → ℝ} :
    p ∈ rightZeroOptSet μ ↔ ∃ i : Fin μ, p = ![(i : ℝ) / μ, 1 - (i : ℝ) / μ] := by
  simp [rightZeroOptSet, eq_comm]

/-- For `2 ≤ μ` and `r ≤ -1 / μ`, `brockhoffOptSet μ r 0 = rightZeroOptSet μ`. -/
theorem brockhoffOptSet_rightZero_eq {μ : ℕ} (hμ : 2 ≤ μ) {r : ℝ} (hr : r ≤ -1 / (μ : ℝ)) :
    brockhoffOptSet μ r 0 = rightZeroOptSet μ := by
  have ⟨hm0, hm1, hmp1⟩ : (0 : ℝ) < μ ∧ (0 : ℝ) < (μ : ℝ) - 1 ∧ (0 : ℝ) < (μ : ℝ) + 1 :=
    ⟨by exact_mod_cast (by omega : 0 < μ), sub_pos.mpr (by exact_mod_cast (by omega : 1 < μ)),
      by positivity⟩
  have hFl : brockhoffFl μ r 0 = ((μ : ℝ) + 1) / μ := by
    rw [brockhoffFl_eq (by omega), sub_zero]
    exact le_antisymm ((min_le_right _ _).trans (min_le_left _ _)) (le_min
      (by rw [div_le_iff₀ hm0]; linarith [(le_div_iff₀ hm0).mp hr])
      (le_min le_rfl (by rw [div_le_div_iff₀ hm0 hm1]; nlinarith)))
  have hFr : brockhoffFr μ r 0 = 1 := by
    rw [brockhoffFr_eq_brockhoffFl_swap, brockhoffFl_eq (by omega), sub_zero]
    have hr0 : r ≤ 0 := hr.trans (div_nonpos_of_nonpos_of_nonneg (by norm_num) hm0.le)
    exact min_eq_left (le_min ((le_div_iff₀ hm0).mpr (by linarith)) ((le_div_iff₀ hm1).mpr
      (by linarith)))
  exact Finset.image_congr fun i _ ↦ by
    rw [show brockhoffOptX μ r 0 i = (i : ℝ) / μ by
      dsimp only [brockhoffOptX]; rw [hFl, hFr]; field_simp [hm0.ne', hmp1.ne']; ring]

/-- For `1 ≤ μ`, `r ≤ -1 / μ`, `rightZeroOptSet μ` is uniquely optimal for `![r, 0]`, contains
`![0, 1]` (not `![1, 0]`), and achieves `hvMax = 1 / 2 - r - 1 / (2 * μ)`. -/
theorem linear2D_rightZero_optimal_and_hv {μ : ℕ} (hμ : 1 ≤ μ) {r : ℝ} (hr : r ≤ -1 / (μ : ℝ)) :
    IsHvOptimal linearFront2D ![r, 0] μ (rightZeroOptSet μ) ∧
      (∀ B : Finset (Fin 2 → ℝ), (B : Set (Fin 2 → ℝ)) ⊆ linearFront2D → B.card = μ →
        hvMax (rightZeroOptSet μ) ![r, 0] ≤ hvMax B ![r, 0] → B = rightZeroOptSet μ) ∧
      (![0, 1] : Fin 2 → ℝ) ∈ rightZeroOptSet μ ∧ (![1, 0] : Fin 2 → ℝ) ∉ rightZeroOptSet μ ∧
      hvMax (rightZeroOptSet μ) ![r, 0] = 1 / 2 - r - 1 / (2 * (μ : ℝ)) := by
  have hm0 : (0 : ℝ) < μ := Nat.cast_pos.mpr hμ
  have hr_nonpos : r ≤ 0 := hr.trans (div_nonpos_of_nonpos_of_nonneg (by norm_num) hm0.le)
  have h0_mem : (![0, 1] : Fin 2 → ℝ) ∈ rightZeroOptSet μ :=
    mem_rightZeroOptSet_iff.mpr ⟨⟨0, hμ⟩, by simp⟩
  have h1_notMem : (![1, 0] : Fin 2 → ℝ) ∉ rightZeroOptSet μ := fun hmem ↦ by
    obtain ⟨i, hi⟩ := mem_rightZeroOptSet_iff.mp hmem; have h0 := congrFun hi 0; dsimp at h0
    linarith [(div_lt_one hm0).mpr (Nat.cast_lt.mpr i.isLt)]
  have hhv : hvMax (rightZeroOptSet μ) ![r, 0] = 1 / 2 - r - 1 / (2 * (μ : ℝ)) := by
    rw [rightZeroOptSet, hvMax_arith_zero hμ (μ : ℝ) r 0 hm0 (by linarith) hr_nonpos le_rfl]
    field_simp [hm0.ne']; ring
  rcases eq_or_lt_of_le hμ with rfl | hμ2
  · have hA1 : rightZeroOptSet 1 = {![0, 1]} := by
      ext p; simp only [mem_rightZeroOptSet_iff, Finset.mem_singleton]
      exact ⟨fun ⟨i, hi⟩ ↦ by fin_cases i; simpa using hi, fun h ↦ ⟨0, by rw [h]; simp⟩⟩
    have hr1 : r ≤ -1 := by simpa using hr
    have hB1 : ∀ {B : Finset (Fin 2 → ℝ)}, (B : Set (Fin 2 → ℝ)) ⊆ linearFront2D → B.card = 1 →
        ∃ p, B = {p} ∧ 0 ≤ p 0 ∧ p 0 + p 1 = 1 ∧ hvMax B ![r, 0] = (p 0 - r) * p 1 := by
      intro B hB hc; obtain ⟨p, rfl⟩ := Finset.card_eq_one.mp hc
      have hp := mem_linearFront2D_iff.mp (hB (Finset.mem_singleton_self p))
      exact ⟨p, rfl, hp.1, hp.2.2, by rw [hvMax_singleton_of_le (fun i ↦ by fin_cases i <;>
        dsimp <;> linarith [hp.1, hp.2.1, hr_nonpos]), Fin.prod_univ_two]; dsimp; ring⟩
    refine ⟨⟨by rw [hA1]; simp, by rw [hA1, Finset.card_singleton], fun B hB hc ↦ by
      obtain ⟨p, -, hp0, hp1, hBv⟩ := hB1 hB hc; rw [hBv, hhv, Nat.cast_one]; nlinarith⟩,
      fun B hB hc hle ↦ by
        obtain ⟨p, rfl, hp0, hp1, hBv⟩ := hB1 hB hc; rw [hBv, hhv, Nat.cast_one] at hle
        have hp0' : p 0 = 0 := by nlinarith
        rw [show p = ![0, 1] by ext i; fin_cases i <;> [exact hp0'; (dsimp; linarith)], hA1],
      h0_mem, h1_notMem, hhv⟩
  · have hopt := brockhoff_optimal_unique_of_nonpos hμ2 hr_nonpos le_rfl
    rw [brockhoffOptSet_rightZero_eq hμ2 hr] at hopt
    exact ⟨hopt.1, hopt.2, h0_mem, h1_notMem, hhv⟩

/-- Uniform interior `μ`-point set `{![(i + 1) / (μ + 1), 1 - (i + 1) / (μ + 1)] | i < μ}`
at the origin. -/
@[expose] noncomputable def originOptSet (μ : ℕ) : Finset (Fin 2 → ℝ) :=
  Finset.univ.image fun i : Fin μ ↦
    ![((i : ℝ) + 1) / ((μ : ℝ) + 1), 1 - ((i : ℝ) + 1) / ((μ : ℝ) + 1)]
@[simp, grind =] theorem mem_originOptSet_iff {μ : ℕ} {p : Fin 2 → ℝ} : p ∈ originOptSet μ ↔
    ∃ i : Fin μ, p = ![((i : ℝ) + 1) / ((μ : ℝ) + 1), 1 - ((i : ℝ) + 1) / ((μ : ℝ) + 1)] := by
  simp [originOptSet, eq_comm]

/-- Subset of `B` with first coordinate strictly in `(0, 1)`. -/
@[expose] noncomputable def linearFront2DInterior (B : Finset (Fin 2 → ℝ)) : Finset (Fin 2 → ℝ) :=
  B.filter fun p ↦ 0 < p 0 ∧ p 0 < 1
@[simp, grind =] theorem mem_linearFront2DInterior_iff {B : Finset (Fin 2 → ℝ)} {p : Fin 2 → ℝ} :
    p ∈ linearFront2DInterior B ↔ p ∈ B ∧ 0 < p 0 ∧ p 0 < 1 := by simp [linearFront2DInterior]

/-- Boundary points contribute zero measure at `0`, so `hvMax B 0 = hvMax (interior B) 0`. -/
theorem hvMax_origin_eq_interior {B : Finset (Fin 2 → ℝ)}
    (hB : (B : Set (Fin 2 → ℝ)) ⊆ linearFront2D) :
    hvMax B ![0, 0] = hvMax (linearFront2DInterior B) ![0, 0] := by
  have hsub : dominatedRegionMaxBox (linearFront2DInterior B) ![0, 0] ⊆
      dominatedRegionMaxBox B ![0, 0] :=
    dominatedRegionMaxBox_mono_subset (Finset.filter_subset _ B) ![0, 0]
  have hdiff : dominatedRegionMaxBox B ![0, 0] ⊆ dominatedRegionMaxBox (linearFront2DInterior B)
      ![0, 0] ∪ ({z : Fin 2 → ℝ | z 0 = 0} ∪ {z : Fin 2 → ℝ | z 1 = 0}) := fun z hz ↦ by
    obtain ⟨p, hpB, h0z, hzp⟩ := mem_dominatedRegionMaxBox_iff.mp hz
    have hpF := mem_linearFront2D_iff.mp (hB hpB)
    by_cases hp0 : p 0 = 0; · exact Or.inr (Or.inl (le_antisymm (by linarith [hzp 0]) (h0z 0)))
    by_cases hp1 : p 0 = 1
    · exact Or.inr (Or.inr (le_antisymm (by linarith [hzp 1, hpF.2.2]) (h0z 1)))
    exact Or.inl (mem_dominatedRegionMaxBox_iff.mpr ⟨p, mem_linearFront2DInterior_iff.mpr ⟨hpB,
      lt_of_le_of_ne hpF.1 (Ne.symm hp0), lt_of_le_of_ne (by linarith [hpF.2.1, hpF.2.2]) hp1⟩,
      h0z, hzp⟩)
  rw [hvMax_eq_volume_box, hvMax_eq_volume_box, MeasureTheory.measureReal_def,
    MeasureTheory.measureReal_def, volume_eq_of_subset_union_axes hsub hdiff]
private lemma originOptX_props (k : ℕ) :
    StrictMono (fun i : Fin k ↦ ((i : ℝ) + 1) / ((k : ℝ) + 1)) ∧
      ∀ i : Fin k, 0 ≤ ((i : ℝ) + 1) / ((k : ℝ) + 1) ∧ ((i : ℝ) + 1) / ((k : ℝ) + 1) ≤ 1 :=
  let h : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  ⟨fun _ _ hij ↦ div_lt_div_of_pos_right
    (by exact_mod_cast Nat.add_lt_add_right (Fin.lt_def.mp hij) 1) h,
    fun i ↦ ⟨div_nonneg (by positivity) h.le,
      (div_le_one h).mpr (by exact_mod_cast (by omega : i.val + 1 ≤ k + 1))⟩⟩
private lemma linearFront2DGap_origin_eq (k : ℕ) (j : Fin (k + 1)) :
    linearFront2DGap (fun i : Fin k ↦ ((i : ℝ) + 1) / ((k : ℝ) + 1)) 0 0 j =
      1 / ((k : ℝ) + 1) := by
  have hext : ∀ m : Fin (k + 2), linearFront2DExt (fun i : Fin k ↦
      ((i : ℝ) + 1) / ((k : ℝ) + 1)) 0 0 m = (m.val : ℝ) / ((k : ℝ) + 1) := fun m ↦ by
    dsimp only [linearFront2DExt]; split_ifs with hm0 hm <;> [simp [hm0];
      simp [Nat.cast_sub (by omega : 1 ≤ m.val)]; rw [show m.val = k + 1 by omega, Nat.cast_add,
        Nat.cast_one, div_self (by positivity : ((k : ℝ) + 1) ≠ 0), sub_zero]]
  rw [linearFront2DGap_apply, hext, hext, Fin.val_succ, Fin.val_castSucc]; push_cast; ring

/-- `hvMax B ![0, 0] ≤ k / (2 * (k + 1))` with equality iff
`linearFront2DInterior B = originOptSet k`. -/
theorem hvMax_origin_le_interior {B : Finset (Fin 2 → ℝ)}
    (hB : (B : Set (Fin 2 → ℝ)) ⊆ linearFront2D) :
    let B₀ := linearFront2DInterior B; let k := B₀.card
    hvMax B ![0, 0] ≤ (k : ℝ) / (2 * ((k : ℝ) + 1)) ∧
      (hvMax B ![0, 0] = (k : ℝ) / (2 * ((k : ℝ) + 1)) ↔ B₀ = originOptSet k) := by
  dsimp only; set B₀ := linearFront2DInterior B; set k := B₀.card
  obtain ⟨x, ⟨hx_mono, hx_mem, hB₀_eq⟩, hx_uniq⟩ := linearFront2D_representation (μ := k)
    (fun _ hp ↦ hB (mem_linearFront2DInterior_iff.mp (Finset.mem_coe.mp hp)).1) rfl
  have hid := hvMax_linearFront2D_identity x hx_mono.monotone hx_mem le_rfl le_rfl
  rw [← hB₀_eq, ← hvMax_origin_eq_interior hB] at hid; simp_rw [← linearFront2DGap_apply] at hid
  let d := linearFront2DGap x 0 0; let xO : Fin k → ℝ := fun i ↦ ((i : ℝ) + 1) / ((k : ℝ) + 1)
  have hkp1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hsumd : ∑ j : Fin (k + 1), d j = 1 := by simpa [d] using sum_linearFront2DGap x 0 0
  have hvar : ∑ j : Fin (k + 1), (d j - 1 / ((k : ℝ) + 1)) ^ 2 =
      ∑ j : Fin (k + 1), d j ^ 2 - 1 / ((k : ℝ) + 1) := by
    simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, show ∀ j, 2 * d j *
      (1 / ((k : ℝ) + 1)) = 2 / ((k : ℝ) + 1) * d j from fun _ ↦ by ring, ← Finset.mul_sum,
      hsumd, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
      Nat.cast_one]; field_simp [hkp1_pos.ne']; ring
  have h1 : (1 - 0 - 0 : ℝ) ^ 2 - 1 / ((k : ℝ) + 1) = 2 * ((k : ℝ) / (2 * ((k : ℝ) + 1))) := by
    field_simp [hkp1_pos.ne']; ring
  refine ⟨by linarith [show 0 ≤ ∑ j : Fin (k + 1), (d j - 1 / ((k : ℝ) + 1)) ^ 2 from
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _], ⟨fun heq ↦ ?_, fun heq ↦ ?_⟩⟩
  · have hsum0 : ∑ j : Fin (k + 1), (d j - 1 / ((k : ℝ) + 1)) ^ 2 = 0 :=
      le_antisymm (by linarith) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    exact hB₀_eq.trans ((eq_of_linearFront2DGap_eq fun j ↦ (sub_eq_zero.mp (sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum0 j
        (Finset.mem_univ j)))).trans (linearFront2DGap_origin_eq k j).symm) ▸ rfl)
  · have hx_eq := (hx_uniq xO ⟨(originOptX_props k).1, (originOptX_props k).2, heq⟩).symm
    linarith [show ∑ j : Fin (k + 1), (d j - 1 / ((k : ℝ) + 1)) ^ 2 = 0 from Finset.sum_eq_zero
      fun j _ ↦ by dsimp only [d]; rw [hx_eq, linearFront2DGap_origin_eq k j]; ring]

/-- For `μ : ℕ`, `originOptSet μ` uniquely maximizes `hvMax · ![0, 0]` on `linearFront2D`,
achieving `hvMax = μ / (2 * (μ + 1))`. -/
theorem linear2D_origin_optimal_and_hv (μ : ℕ) :
    IsHvOptimal linearFront2D ![0, 0] μ (originOptSet μ) ∧
      hvMax (originOptSet μ) ![0, 0] = (μ : ℝ) / (2 * ((μ : ℝ) + 1)) ∧
      ∀ B : Finset (Fin 2 → ℝ), (B : Set (Fin 2 → ℝ)) ⊆ linearFront2D → B.card = μ →
        hvMax (originOptSet μ) ![0, 0] ≤ hvMax B ![0, 0] → B = originOptSet μ := by
  have hmp1_pos : (0 : ℝ) < (μ : ℝ) + 1 := by positivity
  have hsub_card : (originOptSet μ : Set (Fin 2 → ℝ)) ⊆ linearFront2D ∧
      (originOptSet μ).card = μ :=
    image_linearFront2D_subset_and_card (originOptX_props μ).1 (originOptX_props μ).2
  have hsub := hsub_card.1; have hcard := hsub_card.2
  have hint_eq : linearFront2DInterior (originOptSet μ) = originOptSet μ := by
    ext p; simp only [mem_linearFront2DInterior_iff, mem_originOptSet_iff, and_iff_left_iff_imp]
    rintro ⟨i, rfl⟩; dsimp; exact ⟨div_pos (by positivity) hmp1_pos,
      (div_lt_one hmp1_pos).mpr (by exact_mod_cast (by omega : i.val + 1 < μ + 1))⟩
  have hhv : hvMax (originOptSet μ) ![0, 0] = (μ : ℝ) / (2 * ((μ : ℝ) + 1)) := by
    simpa [hint_eq, hcard] using (hvMax_origin_le_interior hsub).2.mpr (by rw [hint_eq, hcard])
  have hle_m : ∀ m ≤ μ, (m : ℝ) / (2 * ((m : ℝ) + 1)) ≤ (μ : ℝ) / (2 * ((μ : ℝ) + 1)) ∧
      ((μ : ℝ) / (2 * ((μ : ℝ) + 1)) ≤ (m : ℝ) / (2 * ((m : ℝ) + 1)) → m = μ) := fun m hm ↦ by
    have hm' : (m : ℝ) ≤ μ := Nat.cast_le.mpr hm
    rw [div_le_div_iff₀ (by positivity) (by positivity),
      div_le_div_iff₀ (by positivity) (by positivity)]
    exact ⟨by nlinarith, fun h ↦ by exact_mod_cast (by nlinarith : (m : ℝ) = μ)⟩
  have h_int_sub : ∀ S : Finset (Fin 2 → ℝ), linearFront2DInterior S ⊆ S :=
    fun _ ↦ Finset.filter_subset _ _
  refine ⟨⟨hsub, hcard, fun B hB hc ↦ by linarith [(hvMax_origin_le_interior hB).1,
    (hle_m (linearFront2DInterior B).card (hc ▸ Finset.card_le_card (h_int_sub B))).1]⟩, hhv,
    fun B hB hc hle ↦ ?_⟩
  have hB_int := hvMax_origin_le_interior hB
  have hk_le : (linearFront2DInterior B).card ≤ μ := hc ▸ Finset.card_le_card (h_int_sub B)
  have hk_eq : (linearFront2DInterior B).card = μ := (hle_m _ hk_le).2 (by linarith [hB_int.1])
  rw [← Finset.eq_of_subset_of_card_le (h_int_sub B) (by rw [hc, hk_eq]), hB_int.2.mp
    (by rw [hk_eq, ← hhv]; exact le_antisymm (by linarith [hB_int.1, (hle_m _ hk_le).1]) hle),
    hk_eq]

/-! ### Type I single-line 3D-to-2D reduction -/

/-- On `typeIParetoFront`, 3D hypervolume at `![r, r, r]` (`r ≤ 0`) equals `(-r)` times the
2D hypervolume of the `(f₁, f₃)`-projection at `![r, r]`. -/
theorem typeI_hvMax_eq {B : Finset (Fin 3 → ℝ)} (hB : (B : Set (Fin 3 → ℝ)) ⊆ typeIParetoFront)
    {r : ℝ} (hr : r ≤ 0) :
    hvMax B ![r, r, r] = (-r) * hvMax (B.image fun p ↦ ![p 0, p 2]) ![r, r] := by
  let B2 := B.image fun p : Fin 3 → ℝ ↦ ![p 0, p 2]
  have hset : dominatedRegionMaxBox B ![r, r, r] = {z : Fin 3 → ℝ |
      (1 : Fin 3).removeNth z ∈ dominatedRegionMaxBox B2 ![r, r] ∧ z 1 ∈ Set.Icc r 0} := by
    ext z; simp only [mem_dominatedRegionMaxBox_iff, Set.mem_ofPred_eq, Set.mem_Icc, B2,
      Finset.mem_image]
    refine ⟨fun ⟨p, hpB, hrz, hzp⟩ ↦ ?_, fun ⟨⟨_, ⟨p, hpB, rfl⟩, hrq, hqz⟩, hz1l, hz1r⟩ ↦ ?_⟩
    · have hp1 := (mem_typeIParetoFront_iff.mp (hB hpB)).2.1
      exact ⟨⟨![p 0, p 2], ⟨p, hpB, rfl⟩, fun j ↦ by fin_cases j <;> [exact hrz 0; exact hrz 2],
        fun j ↦ by fin_cases j <;> [exact hzp 0; exact hzp 2]⟩, hrz 1, hp1 ▸ hzp 1⟩
    · have hp1 := (mem_typeIParetoFront_iff.mp (hB hpB)).2.1
      exact ⟨p, hpB, fun i ↦ by fin_cases i <;> [exact hrq 0; exact hz1l; exact hrq 1],
        fun i ↦ by fin_cases i <;> [exact hqz 0; exact hp1 ▸ hz1r; exact hqz 1]⟩
  rw [hvMax_eq_volume_box, hvMax_eq_volume_box, hset, volume_real_prism_piFinSuccAbove_Icc
    (1 : Fin 3) r 0 hr _ (measurableSet_dominatedRegionMaxBox B2 ![r, r])]; ring

/-- Uniform `μ`-point set `{![i / (μ - 1), 0, 1 - i / (μ - 1)] | i < μ}` on `typeIParetoFront`. -/
@[expose] noncomputable def typeIUniformSet (μ : ℕ) : Finset (Fin 3 → ℝ) :=
  Finset.univ.image fun i : Fin μ ↦ ![(i : ℝ) / (μ - 1 : ℝ), 0, 1 - (i : ℝ) / (μ - 1 : ℝ)]
@[simp, grind =] theorem mem_typeIUniformSet_iff {μ : ℕ} {p : Fin 3 → ℝ} : p ∈ typeIUniformSet μ ↔
    ∃ i : Fin μ, p = ![(i : ℝ) / (μ - 1 : ℝ), 0, 1 - (i : ℝ) / (μ - 1 : ℝ)] := by
  simp [typeIUniformSet, eq_comm]

/-- For `2 ≤ μ` and `r ≤ -1 / (μ - 1)`, `typeIUniformSet μ` is uniquely optimal on
`typeIParetoFront` for `![r, r, r]`. -/
theorem typeI_uniform_optimal {μ : ℕ} (hμ : 2 ≤ μ) {r : ℝ} (hr : r ≤ -1 / (μ - 1 : ℝ)) :
    IsHvOptimal typeIParetoFront ![r, r, r] μ (typeIUniformSet μ) ∧
      (∀ B : Finset (Fin 3 → ℝ), (B : Set (Fin 3 → ℝ)) ⊆ typeIParetoFront → B.card = μ →
        hvMax (typeIUniformSet μ) ![r, r, r] ≤ hvMax B ![r, r, r] → B = typeIUniformSet μ) ∧
      hvMax (typeIUniformSet μ) ![r, r, r] =
        (-r) * (1 / 2 + r * (r - 2) - 1 / (2 * (μ - 1 : ℝ))) := by
  have hr_neg : r < 0 := lt_of_le_of_lt hr (div_neg_of_neg_of_pos (by norm_num)
    (sub_pos.mpr (by exact_mod_cast (by omega : 1 < μ))))
  let f : (Fin 3 → ℝ) → Fin 2 → ℝ := fun p ↦ ![p 0, p 2]
  have hproj : (typeIUniformSet μ).image f = brockhoffOptSet μ r r := by
    ext q; simp only [Finset.mem_image, mem_typeIUniformSet_iff, mem_brockhoffOptSet_iff]
    exact ⟨fun ⟨_, ⟨i, rfl⟩, hq⟩ ↦ ⟨i, by rw [← hq, brockhoffOptX_diag_eq hμ hr i]; rfl⟩,
      fun ⟨i, hq⟩ ↦ ⟨_, ⟨i, rfl⟩, by rw [hq, brockhoffOptX_diag_eq hμ hr i]; rfl⟩⟩
  have hsub : (typeIUniformSet μ : Set (Fin 3 → ℝ)) ⊆ typeIParetoFront := fun _ hp ↦ by
    obtain ⟨i, rfl⟩ := mem_typeIUniformSet_iff.mp (Finset.mem_coe.mp hp)
    have hi := brockhoffOptX_diag_eq hμ hr i ▸ brockhoffOptX_mem_Icc hμ hr_neg.le hr_neg.le i
    exact mem_typeIParetoFront_iff.mpr ⟨hi.1, rfl, by dsimp; linarith [hi.2], by dsimp; ring⟩
  have hinj : Set.InjOn f typeIParetoFront := fun p hp q hq hpq ↦ by
    ext i; fin_cases i <;> [exact congrFun hpq 0; exact (mem_typeIParetoFront_iff.mp hp).2.1.trans
      (mem_typeIParetoFront_iff.mp hq).2.1.symm; exact congrFun hpq 1]
  have hopt2 := lemma1_brockhoff_optimal_unique hμ hr_neg hr_neg
  have hcard : (typeIUniformSet μ).card = μ := by
    rw [← Finset.card_image_of_injOn (hinj.mono hsub), hproj, hopt2.1.2.1]
  have hps : ∀ {B : Finset (Fin 3 → ℝ)}, (B : Set (Fin 3 → ℝ)) ⊆ typeIParetoFront →
      ((B.image f : Finset (Fin 2 → ℝ)) : Set (Fin 2 → ℝ)) ⊆ linearFront2D := fun hB _ hq ↦ by
    obtain ⟨p, hpB, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hq)
    have hp := mem_typeIParetoFront_iff.mp (hB hpB); exact mem_linearFront2D_iff.mpr ⟨hp.1, hp.2.2⟩
  refine ⟨⟨hsub, hcard, fun B hB hc ↦ ?_⟩, fun B hB hc hle ↦ ?_,
    by rw [typeI_hvMax_eq hsub hr_neg.le, hproj, (lemma1_diag_endpoints_and_hv hμ hr).2.2]⟩
  · rw [typeI_hvMax_eq hB hr_neg.le, typeI_hvMax_eq hsub hr_neg.le, hproj]
    exact mul_le_mul_of_nonneg_left (hopt2.1.2.2 _ (hps hB)
      (by rw [Finset.card_image_of_injOn (hinj.mono hB), hc])) (by linarith)
  · rw [typeI_hvMax_eq hB hr_neg.le, typeI_hvMax_eq hsub hr_neg.le, hproj] at hle
    have himg := hopt2.2 _ (hps hB) (by rw [Finset.card_image_of_injOn (hinj.mono hB), hc])
      (le_of_mul_le_mul_left hle (by linarith : 0 < -r))
    exact Finset.eq_of_subset_of_card_le (fun p hp ↦ by
      obtain ⟨q, hq, hqp⟩ :=
        Finset.mem_image.mp ((himg.trans hproj.symm) ▸ Finset.mem_image_of_mem f hp)
      exact (hinj (hsub hq) (hB hp) hqp) ▸ hq) (by rw [hc, hcard])

/-! ### Section 3.1 endpoint erratum counterexample (`journal_version.tex:307`) -/

/-- Counterexample for `journal_version.tex:307` (`arXiv:2104.09736v1`): at `μ = 2`,
`r = ![-1/2, 0]`, the unique optimal set `{![0, 1], ![1/2, 1/2]}` (`hvMax = 3/4`) omits `![1, 0]`,
while every 2-point subset containing `![1, 0]` has `hvMax ≤ 9/16`. -/
theorem erratum_lemma1_r_zero_endpoint :
    let r : Fin 2 → ℝ := ![-1 / 2, 0]
    let A : Finset (Fin 2 → ℝ) := {![0, 1], ![1 / 2, 1 / 2]}
    r 0 ≤ -1 / (2 : ℝ) ∧ IsHvOptimal linearFront2D r 2 A ∧ hvMax A r = 3 / 4 ∧
      (![0, 1] : Fin 2 → ℝ) ∈ A ∧ (![1, 0] : Fin 2 → ℝ) ∉ A ∧
      ∀ B : Finset (Fin 2 → ℝ), (B : Set (Fin 2 → ℝ)) ⊆ linearFront2D → B.card = 2 →
        (![1, 0] : Fin 2 → ℝ) ∈ B →
        hvMax B r ≤ 9 / 16 ∧ hvMax B r < hvMax A r ∧ ¬ IsHvOptimal linearFront2D r 2 B := by
  dsimp only; have hrz := linear2D_rightZero_optimal_and_hv (μ := 2) (by norm_num)
    (by norm_num : (-1 / 2 : ℝ) ≤ -1 / (2 : ℕ))
  have hA : ({![0, 1], ![1 / 2, 1 / 2]} : Finset (Fin 2 → ℝ)) = rightZeroOptSet 2 := by
    ext p; simp only [Finset.mem_insert, Finset.mem_singleton, mem_rightZeroOptSet_iff]
    refine ⟨by rintro (rfl | rfl) <;> [exact ⟨0, by norm_num⟩; exact ⟨1, by norm_num⟩],
      by rintro ⟨i, rfl⟩; fin_cases i <;> [exact Or.inl (by norm_num); exact Or.inr (by norm_num)]⟩
  have hoptA : IsHvOptimal linearFront2D ![-1 / 2, 0] 2 {![0, 1], ![1 / 2, 1 / 2]} := hA ▸ hrz.1
  have hval : hvMax {![0, 1], ![1 / 2, 1 / 2]} ![-1 / 2, 0] = 3 / 4 := by
    rw [hA, hrz.2.2.2.2]; norm_num
  refine ⟨by norm_num, hoptA, hval, by simp, hA ▸ hrz.2.2.2.1, fun B hB hBc h1B ↦ ?_⟩
  obtain ⟨x, ⟨hx_mono, hx_mem, rfl⟩, -⟩ := linearFront2D_representation hB hBc
  obtain ⟨k, -, hk⟩ := Finset.mem_image.mp h1B; have hxk : x k = 1 := by simpa using congrFun hk 0
  have hx1 : x 1 = 1 := by
    fin_cases k
    · dsimp at hxk; linarith [hx_mono (by decide : (0 : Fin 2) < 1), (hx_mem 1).2]
    · exact hxk
  have hub := hvMax_linearFront2D_le_endpoints (le_refl 2) x hx_mono.monotone hx_mem
    (r₁ := -1 / 2) (r₂ := 0) (by norm_num) le_rfl
  rw [show (⟨0, by omega⟩ : Fin 2) = 0 from rfl, show (⟨2 - 1, by omega⟩ : Fin 2) = 1 from rfl,
    hx1] at hub; norm_num at hub; have hsq : 0 ≤ (x 0 - 1 / 4) ^ 2 := sq_nonneg _
  have hB_le : hvMax (Finset.univ.image fun k : Fin 2 ↦ ![x k, 1 - x k]) ![-1 / 2, 0] ≤ 9 / 16 := by
    rw [show (![-1 / 2, 0] : Fin 2 → ℝ) = ![-(1 / 2), 0] by norm_num]; nlinarith
  exact ⟨hB_le, by linarith, fun hoptB ↦ by linarith [hoptB.2.2 _ hoptA.1 hoptA.2.1]⟩

end Papers.arxiv_2104_09736
