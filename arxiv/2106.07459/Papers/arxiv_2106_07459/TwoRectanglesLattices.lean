module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrian Dumitrescu, Josef Tkadlec, "Piercing
   All Translates of a Set of Axis-Parallel Rectangles", arXiv:2106.07459,
   https://arxiv.org/abs/2106.07459. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_07459.LatticeDensity

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Explicit Piercing Lattices for Two Axis-Parallel Rectangles

Construction and piercing proofs for the three explicit lattices `Λ₁`, `Λ₂`, and `Λ₃` used in
the proof of Theorem 1 (`main.tex:359-415`) of *Piercing All Translates of a Set of Axis-Parallel
Rectangles* (`arXiv:2106.07459`) by Adrian Dumitrescu and Josef Tkadlec.

## Main definitions

- `Papers.arxiv_2106_07459.lattice1`: lattice `Λ₁` with basis `[1, h - 1], [1, -1]`
  (`main.tex:359`).
- `Papers.arxiv_2106_07459.lattice2`: lattice `Λ₂` with basis `[1, k - 1], [1, -1]`
  (`main.tex:393`).
- `Papers.arxiv_2106_07459.lattice3`: lattice `Λ₃` with basis `[1, h - 1], [(w - 1) / k, -1]`
  (`main.tex:397`).

## Main results

- `Papers.arxiv_2106_07459.lattice1_isPiercing`, `lattice2_isPiercing`, `lattice3_isPiercing`:
  exact piercing proofs for `Λ₁`, `Λ₂`, and `Λ₃` along with their fundamental-parallelogram areas.
-/

public section

namespace Papers.arxiv_2106_07459

/-! ### Discrete step lemmas -/

private lemma exists_int_mem_Ico_of_step {f : ℤ → ℝ} {c L : ℝ} (hc : 0 < c)
    (hstep : ∀ n : ℤ, c ≤ f (n + 1) - f n ∧ f (n + 1) - f n ≤ L) (a : ℝ) :
    ∃ n : ℤ, a ≤ f n ∧ f n < a + L := by
  classical
  have hup : ∀ (n₀ : ℤ) (m : ℕ), f n₀ + (m : ℝ) * c ≤ f (n₀ + m) := by
    intro n₀ m
    induction m with
    | zero => simp
    | succ m ih =>
      have h1 := (hstep (n₀ + m)).1
      have heq : n₀ + ((m + 1 : ℕ) : ℤ) = (n₀ + m) + 1 := by push_cast; ring
      rw [heq]
      push_cast
      linarith
  have hdn : ∀ (m : ℕ), f (-(m : ℤ)) ≤ f 0 - (m : ℝ) * c := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have h1 := (hstep (-((m + 1 : ℕ) : ℤ))).1
      have heq : -((m + 1 : ℕ) : ℤ) + 1 = -(m : ℤ) := by push_cast; ring
      rw [heq] at h1
      have hcast : (((m + 1 : ℕ) : ℝ)) = (m : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      linarith
  let m₀ : ℕ := Nat.ceil ((f 0 - a) / c) + 1
  let n₀ : ℤ := -(m₀ : ℤ)
  have hn₀_lt : f n₀ < a := by
    have hceil : (f 0 - a) / c ≤ Nat.ceil ((f 0 - a) / c) := Nat.le_ceil _
    have hm₀ : (f 0 - a) / c < m₀ := by
      dsimp only [m₀]
      push_cast
      linarith
    have hmul : f 0 - a < (m₀ : ℝ) * c := (div_lt_iff₀ hc).mp hm₀
    linarith [hdn m₀]
  have hex : ∃ m : ℕ, a ≤ f (n₀ + m) := by
    let M : ℕ := Nat.ceil ((a - f n₀) / c)
    refine ⟨M, ?_⟩
    have hceil : (a - f n₀) / c ≤ M := Nat.le_ceil _
    have hmul : a - f n₀ ≤ (M : ℝ) * c := (div_le_iff₀ hc).mp hceil
    linarith [hup n₀ M]
  let m : ℕ := Nat.find hex
  have hm_ge : a ≤ f (n₀ + m) := Nat.find_spec hex
  have hm_pos : 0 < m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    rw [hm0, Nat.cast_zero, add_zero] at hm_ge
    linarith
  have hprev_lt : f (n₀ + ((m - 1 : ℕ) : ℤ)) < a := by
    have := Nat.find_min hex (Nat.sub_lt hm_pos zero_lt_one)
    exact lt_of_not_ge this
  have hstep_m := (hstep (n₀ + ((m - 1 : ℕ) : ℤ))).2
  have heq : (n₀ + ((m - 1 : ℕ) : ℤ)) + 1 = n₀ + (m : ℤ) := by omega
  rw [heq] at hstep_m
  exact ⟨n₀ + m, hm_ge, by linarith⟩

private lemma exists_int_mem_Ico_of_neg_step {f : ℤ → ℝ} {c L : ℝ} (hc : 0 < c)
    (hstep : ∀ n : ℤ, c ≤ f n - f (n + 1) ∧ f n - f (n + 1) ≤ L) (a : ℝ) :
    ∃ n : ℤ, a ≤ f n ∧ f n < a + L := by
  let g : ℤ → ℝ := fun n ↦ f (-n)
  have hstep' : ∀ n : ℤ, c ≤ g (n + 1) - g n ∧ g (n + 1) - g n ≤ L := by
    intro n
    have h := hstep (-(n + 1))
    have heq : -(n + 1) + 1 = -n := by ring
    rw [heq] at h
    exact h
  obtain ⟨n, h1, h2⟩ := exists_int_mem_Ico_of_step (f := g) hc hstep' a
  exact ⟨-n, h1, h2⟩

/-! ### Explicit lattices Λ₁, Λ₂, Λ₃ (`main.tex:359-415`) -/

/-- Lattice `Λ₁` with basis `u₁ = [1, h - 1], v₁ = [1, -1]` (`main.tex:359`). -/
public noncomputable def lattice1 (h : ℝ) (hh : 1 ≤ h) : LatticeBasis where
  u := pt 1 (h - 1)
  v := pt 1 (-1)
  det_ne_zero := by
    simp only [pt_zero, pt_one]
    linarith

public theorem lattice1_area {h : ℝ} (hh : 1 ≤ h) : (lattice1 h hh).area = h := by
  rw [LatticeBasis.area_eq, LatticeBasis.det_eq]
  simp only [lattice1, pt_zero, pt_one]
  have heq : (1 : ℝ) * (-1) - (h - 1) * 1 = -h := by ring
  rw [heq, abs_neg, abs_of_pos (by linarith)]

public theorem lattice1_isPiercing {w h : ℝ} (hh : 1 ≤ h)
    (hw : (⌊h⌋ : ℝ) + 1 ≤ w) :
    IsPiercing {axisRectSet w 1, axisRectSet 1 h} (lattice1 h hh).toSet := by
  rw [isPiercing_iff]
  intro S hS x
  have hmem : ∀ (t m : ℤ), pt (t : ℝ) ((m : ℝ) * h - t) ∈ (lattice1 h hh).toSet := fun t m ↦ by
    rw [(lattice1 h hh).mem_toSet_iff]
    refine ⟨m, t - m, ?_⟩
    apply pt_ext
    · simp [lattice1]
    · simp [lattice1]; ring
  rcases hS with rfl | rfl
  · -- Pierce `w × 1` rectangle `[x 0, x 0 + w] × [x 1, x 1 + 1]`.
    let f : ℤ → ℝ := fun m ↦ (⌊(m : ℝ) * h - x 1⌋ : ℝ)
    have hfl_ge_one : (1 : ℝ) ≤ (⌊h⌋ : ℝ) := by
      have : (1 : ℤ) ≤ ⌊h⌋ := Int.le_floor.mpr (by exact_mod_cast hh)
      exact_mod_cast this
    have hstep : ∀ m : ℤ, (1 : ℝ) ≤ f (m + 1) - f m ∧ f (m + 1) - f m ≤ (⌊h⌋ : ℝ) + 1 := by
      intro m
      have h1 : (⌊(m : ℝ) * h - x 1⌋ : ℝ) ≤ (m : ℝ) * h - x 1 := Int.floor_le _
      have h2 : (m : ℝ) * h - x 1 < (⌊(m : ℝ) * h - x 1⌋ : ℝ) + 1 := Int.lt_floor_add_one _
      have h3 : (⌊((m + 1 : ℤ) : ℝ) * h - x 1⌋ : ℝ) ≤ ((m + 1 : ℤ) : ℝ) * h - x 1 :=
        Int.floor_le _
      have h4 : ((m + 1 : ℤ) : ℝ) * h - x 1 < (⌊((m + 1 : ℤ) : ℝ) * h - x 1⌋ : ℝ) + 1 :=
        Int.lt_floor_add_one _
      have hfl1 : (⌊h⌋ : ℝ) ≤ h := Int.floor_le h
      have hfl2 : h < (⌊h⌋ : ℝ) + 1 := Int.lt_floor_add_one h
      have hdiff_lo : (⌊h⌋ : ℤ) ≤ ⌊((m + 1 : ℤ) : ℝ) * h - x 1⌋ - ⌊(m : ℝ) * h - x 1⌋ := by
        have hlt : ((⌊h⌋ - 1 : ℤ) : ℝ) <
            ((⌊((m + 1 : ℤ) : ℝ) * h - x 1⌋ - ⌊(m : ℝ) * h - x 1⌋ : ℤ) : ℝ) := by
          push_cast at h3 h4 ⊢
          linarith
        have hltZ : ⌊h⌋ - 1 < ⌊((m + 1 : ℤ) : ℝ) * h - x 1⌋ - ⌊(m : ℝ) * h - x 1⌋ := by
          exact_mod_cast hlt
        omega
      have hdiff_hi : ⌊((m + 1 : ℤ) : ℝ) * h - x 1⌋ - ⌊(m : ℝ) * h - x 1⌋ ≤ ⌊h⌋ + 1 := by
        have hlt : ((⌊((m + 1 : ℤ) : ℝ) * h - x 1⌋ - ⌊(m : ℝ) * h - x 1⌋ : ℤ) : ℝ) <
            ((⌊h⌋ + 2 : ℤ) : ℝ) := by
          push_cast at h3 h4 ⊢
          linarith
        have hltZ : ⌊((m + 1 : ℤ) : ℝ) * h - x 1⌋ - ⌊(m : ℝ) * h - x 1⌋ < ⌊h⌋ + 2 := by
          exact_mod_cast hlt
        omega
      have hloR : (⌊h⌋ : ℝ) ≤ f (m + 1) - f m := by
        dsimp only [f]
        exact_mod_cast hdiff_lo
      have hhiR : f (m + 1) - f m ≤ (⌊h⌋ : ℝ) + 1 := by
        dsimp only [f]
        exact_mod_cast hdiff_hi
      exact ⟨by linarith, hhiR⟩
    obtain ⟨m, hm1, hm2⟩ := exists_int_mem_Ico_of_step zero_lt_one hstep (x 0)
    let t : ℤ := ⌊(m : ℝ) * h - x 1⌋
    refine ⟨pt (t : ℝ) ((m : ℝ) * h - t), hmem t m, ?_⟩
    rw [mem_vadd_axisRectSet_iff]
    simp only [pt_zero, pt_one]
    have ht1 : (t : ℝ) ≤ (m : ℝ) * h - x 1 := Int.floor_le _
    have ht2 : (m : ℝ) * h - x 1 < (t : ℝ) + 1 := Int.lt_floor_add_one _
    exact ⟨⟨hm1, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · -- Pierce `1 × h` rectangle `[x 0, x 0 + 1] × [x 1, x 1 + h]`.
    let t : ℤ := ⌈x 0⌉
    let m : ℤ := ⌈(x 1 + t) / h⌉
    refine ⟨pt (t : ℝ) ((m : ℝ) * h - t), hmem t m, ?_⟩
    rw [mem_vadd_axisRectSet_iff]
    simp only [pt_zero, pt_one]
    have hhpos : 0 < h := by linarith
    have ht1 : x 0 ≤ t := Int.le_ceil _
    have ht2 : (t : ℝ) < x 0 + 1 := Int.ceil_lt_add_one _
    have hm1 : (x 1 + t) / h ≤ m := Int.le_ceil _
    have hm2 : (m : ℝ) < (x 1 + t) / h + 1 := Int.ceil_lt_add_one _
    have hm1' := (div_le_iff₀ hhpos).mp hm1
    have hm2' := (mul_lt_mul_of_pos_right hm2 hhpos).le
    rw [add_mul, one_mul, div_mul_cancel₀ _ hhpos.ne'] at hm2'
    exact ⟨⟨ht1, ht2.le⟩, ⟨by linarith, by linarith⟩⟩

/-- Lattice `Λ₂` with basis `u₂ = [1, k - 1], v₂ = [1, -1]` (`main.tex:393`). -/
public noncomputable def lattice2 (k : ℕ) (hk : 1 ≤ k) : LatticeBasis where
  u := pt 1 ((k : ℝ) - 1)
  v := pt 1 (-1)
  det_ne_zero := by
    simp only [pt_zero, pt_one]
    have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith

public theorem lattice2_area {k : ℕ} (hk : 1 ≤ k) : (lattice2 k hk).area = (k : ℝ) := by
  rw [LatticeBasis.area_eq, LatticeBasis.det_eq]
  simp only [lattice2, pt_zero, pt_one]
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have heq : (1 : ℝ) * (-1) - ((k : ℝ) - 1) * 1 = -(k : ℝ) := by ring
  rw [heq, abs_neg, abs_of_pos (by linarith)]

public theorem lattice2_isPiercing {k : ℕ} (hk : 1 ≤ k) {w h : ℝ}
    (hw : (k : ℝ) ≤ w) (hh : (k : ℝ) ≤ h) :
    IsPiercing {axisRectSet w 1, axisRectSet 1 h} (lattice2 k hk).toSet := by
  rw [isPiercing_iff]
  intro S hS x
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hmem : ∀ (t m : ℤ), pt (t : ℝ) ((m : ℝ) * k - t) ∈ (lattice2 k hk).toSet := fun t m ↦ by
    rw [(lattice2 k hk).mem_toSet_iff]
    refine ⟨m, t - m, ?_⟩
    apply pt_ext
    · simp [lattice2]
    · simp [lattice2]; ring
  rcases hS with rfl | rfl
  · -- Pierce `w × 1` rectangle using exact step `k`.
    let f : ℤ → ℝ := fun m ↦ (m : ℝ) * k + (⌊-x 1⌋ : ℝ)
    have hstep : ∀ m : ℤ, (k : ℝ) ≤ f (m + 1) - f m ∧ f (m + 1) - f m ≤ (k : ℝ) := fun m ↦ by
      have heq : f (m + 1) - f m = (k : ℝ) := by dsimp only [f]; push_cast; ring
      rw [heq]
      exact ⟨le_rfl, le_rfl⟩
    obtain ⟨m, hm1, hm2⟩ := exists_int_mem_Ico_of_step hkpos hstep (x 0)
    let t : ℤ := m * (k : ℤ) + ⌊-x 1⌋
    have htR : (t : ℝ) = f m := by dsimp only [t, f]; push_cast; ring
    refine ⟨pt (t : ℝ) ((m : ℝ) * k - t), hmem t m, ?_⟩
    rw [mem_vadd_axisRectSet_iff]
    simp only [pt_zero, pt_one, htR]
    have hfl1 : (⌊-x 1⌋ : ℝ) ≤ -x 1 := Int.floor_le _
    have hfl2 : -x 1 < (⌊-x 1⌋ : ℝ) + 1 := Int.lt_floor_add_one _
    exact ⟨⟨hm1, by linarith⟩, ⟨by dsimp only [f]; linarith, by dsimp only [f]; linarith⟩⟩
  · -- Pierce `1 × h` rectangle.
    let t : ℤ := ⌈x 0⌉
    let m : ℤ := ⌈(x 1 + t) / k⌉
    refine ⟨pt (t : ℝ) ((m : ℝ) * k - t), hmem t m, ?_⟩
    rw [mem_vadd_axisRectSet_iff]
    simp only [pt_zero, pt_one]
    have ht1 : x 0 ≤ t := Int.le_ceil _
    have ht2 : (t : ℝ) < x 0 + 1 := Int.ceil_lt_add_one _
    have hm1 : (x 1 + t) / k ≤ m := Int.le_ceil _
    have hm2 : (m : ℝ) < (x 1 + t) / k + 1 := Int.ceil_lt_add_one _
    have hm1' := (div_le_iff₀ hkpos).mp hm1
    have hm2' := (mul_lt_mul_of_pos_right hm2 hkpos).le
    rw [add_mul, one_mul, div_mul_cancel₀ _ hkpos.ne'] at hm2'
    exact ⟨⟨ht1, ht2.le⟩, ⟨by linarith, by linarith⟩⟩

/-- Lattice `Λ₃` with basis `u₃ = [1, h - 1], v₃ = [(w - 1) / k, -1]` (`main.tex:397`). -/
public noncomputable def lattice3 (k : ℕ) (hk : 1 ≤ k) (w h : ℝ)
    (hw : 1 ≤ w) (hh : 1 ≤ h) : LatticeBasis where
  u := pt 1 (h - 1)
  v := pt ((w - 1) / k) (-1)
  det_ne_zero := by
    simp only [pt_zero, pt_one]
    have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
    have hnn : 0 ≤ (h - 1) * ((w - 1) / k) :=
      mul_nonneg (by linarith) (div_nonneg (by linarith) hkpos.le)
    linarith

public theorem lattice3_area {k : ℕ} (hk : 1 ≤ k) {w h : ℝ} (hw : 1 ≤ w) (hh : 1 ≤ h) :
    (lattice3 k hk w h hw hh).area = 1 + (w - 1) * (h - 1) / k := by
  rw [LatticeBasis.area_eq, LatticeBasis.det_eq]
  simp only [lattice3, pt_zero, pt_one]
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have heq : (1 : ℝ) * (-1) - (h - 1) * ((w - 1) / k) = -(1 + (w - 1) * (h - 1) / k) := by ring
  have hpos : 0 < 1 + (w - 1) * (h - 1) / k := by
    have : 0 ≤ (w - 1) * (h - 1) / k :=
      div_nonneg (mul_nonneg (by linarith) (by linarith)) hkpos.le
    linarith
  rw [heq, abs_neg, abs_of_pos hpos]

public theorem lattice3_area_eq {k : ℕ} (hk : 1 ≤ k) (x y : ℝ) :
    1 + ((k : ℝ) + x - 1) * ((k : ℝ) + y - 1) / k =
      (k : ℝ) + x * y - ((k : ℝ) - 1) / k * (1 - x) * (1 - y) := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  field_simp [hkpos.ne']
  ring

public theorem lattice3_isPiercing {k : ℕ} (hk : 1 ≤ k) {w h : ℝ}
    (hw1 : (k : ℝ) ≤ w) (hw2 : w < (k : ℝ) + 1) (hh1 : (k : ℝ) ≤ h) (hh2 : h < (k : ℝ) + 1) :
    have hw : 1 ≤ w := le_trans (by exact_mod_cast hk) hw1
    have hh : 1 ≤ h := le_trans (by exact_mod_cast hk) hh1
    IsPiercing {axisRectSet w 1, axisRectSet 1 h} (lattice3 k hk w h hw hh).toSet := by
  intro hw hh
  rw [isPiercing_iff]
  intro S hS x
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  let α : ℝ := (w - 1) / k
  have hα0 : 0 ≤ α := div_nonneg (by linarith) hkpos.le
  have hα1 : α < 1 := (div_lt_one hkpos).mpr (by linarith)
  have hmem : ∀ (m n : ℤ), pt ((m : ℝ) + n * α) ((m : ℝ) * (h - 1) - n) ∈
      (lattice3 k hk w h hw hh).toSet := fun m n ↦ by
    rw [(lattice3 k hk w h hw hh).mem_toSet_iff]
    refine ⟨m, n, ?_⟩
    apply pt_ext
    · simp [lattice3, α]
    · simp [lattice3, α]; ring
  rcases hS with rfl | rfl
  · -- Pierce `w × 1` rectangle using `n_m = ⌊m (h - 1) - x 1⌋`.
    let nFn : ℤ → ℤ := fun m ↦ ⌊(m : ℝ) * (h - 1) - x 1⌋
    let f : ℤ → ℝ := fun m ↦ (m : ℝ) + (nFn m : ℝ) * α
    have hstep : ∀ m : ℤ, (1 : ℝ) ≤ f (m + 1) - f m ∧ f (m + 1) - f m ≤ w := by
      intro m
      have h1 : (nFn m : ℝ) ≤ (m : ℝ) * (h - 1) - x 1 := Int.floor_le _
      have h2 : (m : ℝ) * (h - 1) - x 1 < (nFn m : ℝ) + 1 := Int.lt_floor_add_one _
      have h3 : (nFn (m + 1) : ℝ) ≤ ((m + 1 : ℤ) : ℝ) * (h - 1) - x 1 := Int.floor_le _
      have h4 : ((m + 1 : ℤ) : ℝ) * (h - 1) - x 1 < (nFn (m + 1) : ℝ) + 1 := Int.lt_floor_add_one _
      have hdiff_lo : ((k : ℤ) - 1) ≤ nFn (m + 1) - nFn m := by
        have hlt : (((k : ℤ) - 2 : ℤ) : ℝ) < ((nFn (m + 1) - nFn m : ℤ) : ℝ) := by
          push_cast at h3 h4 ⊢
          linarith
        have hltZ : (k : ℤ) - 2 < nFn (m + 1) - nFn m := by exact_mod_cast hlt
        omega
      have hdiff_hi : nFn (m + 1) - nFn m ≤ (k : ℤ) := by
        have hlt : ((nFn (m + 1) - nFn m : ℤ) : ℝ) < (((k : ℤ) + 1 : ℤ) : ℝ) := by
          push_cast at h3 h4 ⊢
          linarith
        have hltZ : nFn (m + 1) - nFn m < (k : ℤ) + 1 := by exact_mod_cast hlt
        omega
      have hloR : ((k : ℝ) - 1) ≤ (nFn (m + 1) : ℝ) - (nFn m : ℝ) := by exact_mod_cast hdiff_lo
      have hhiR : (nFn (m + 1) : ℝ) - (nFn m : ℝ) ≤ (k : ℝ) := by exact_mod_cast hdiff_hi
      have hfdiff : f (m + 1) - f m = 1 + ((nFn (m + 1) : ℝ) - (nFn m : ℝ)) * α := by
        dsimp only [f]; push_cast; ring
      have hkα : (k : ℝ) * α = w - 1 := by
        dsimp only [α]
        exact mul_div_cancel₀ _ hkpos.ne'
      have hk1nn : (0 : ℝ) ≤ (k : ℝ) - 1 := by
        have : (1 : ℝ) ≤ k := by exact_mod_cast hk
        linarith
      rw [hfdiff]
      constructor
      · nlinarith
      · nlinarith
    obtain ⟨m, hm1, hm2⟩ := exists_int_mem_Ico_of_step zero_lt_one hstep (x 0)
    refine ⟨pt (f m) ((m : ℝ) * (h - 1) - (nFn m : ℝ)), hmem m (nFn m), ?_⟩
    rw [mem_vadd_axisRectSet_iff]
    simp only [pt_zero, pt_one]
    have hfl1 : (nFn m : ℝ) ≤ (m : ℝ) * (h - 1) - x 1 := Int.floor_le _
    have hfl2 : (m : ℝ) * (h - 1) - x 1 < (nFn m : ℝ) + 1 := Int.lt_floor_add_one _
    exact ⟨⟨hm1, hm2.le⟩, ⟨by linarith, by linarith⟩⟩
  · -- Pierce `1 × h` rectangle using `m_n = ⌈x 0 - n * α⌉`.
    let mFn : ℤ → ℤ := fun n ↦ ⌈x 0 - (n : ℝ) * α⌉
    let g : ℤ → ℝ := fun n ↦ (mFn n : ℝ) * (h - 1) - (n : ℝ)
    have hstep : ∀ n : ℤ, (1 : ℝ) ≤ g n - g (n + 1) ∧ g n - g (n + 1) ≤ h := by
      intro n
      have h1 : x 0 - (n : ℝ) * α ≤ (mFn n : ℝ) := Int.le_ceil _
      have h2 : (mFn n : ℝ) < x 0 - (n : ℝ) * α + 1 := Int.ceil_lt_add_one _
      have h3 : x 0 - ((n + 1 : ℤ) : ℝ) * α ≤ (mFn (n + 1) : ℝ) := Int.le_ceil _
      have h4 : (mFn (n + 1) : ℝ) < x 0 - ((n + 1 : ℤ) : ℝ) * α + 1 := Int.ceil_lt_add_one _
      have hdiff_lo : (0 : ℤ) ≤ mFn n - mFn (n + 1) := by
        have hlt : (-1 : ℝ) < ((mFn n - mFn (n + 1) : ℤ) : ℝ) := by
          push_cast at h3 h4 ⊢
          linarith
        have hltZ : (-1 : ℤ) < mFn n - mFn (n + 1) := by exact_mod_cast hlt
        omega
      have hdiff_hi : mFn n - mFn (n + 1) ≤ (1 : ℤ) := by
        have hlt : ((mFn n - mFn (n + 1) : ℤ) : ℝ) < (2 : ℝ) := by
          push_cast at h3 h4 ⊢
          linarith
        have hltZ : mFn n - mFn (n + 1) < (2 : ℤ) := by exact_mod_cast hlt
        omega
      have hloR : (0 : ℝ) ≤ (mFn n : ℝ) - (mFn (n + 1) : ℝ) := by exact_mod_cast hdiff_lo
      have hhiR : (mFn n : ℝ) - (mFn (n + 1) : ℝ) ≤ 1 := by exact_mod_cast hdiff_hi
      have hgdiff : g n - g (n + 1) = ((mFn n : ℝ) - (mFn (n + 1) : ℝ)) * (h - 1) + 1 := by
        dsimp only [g]; push_cast; ring
      rw [hgdiff]
      exact ⟨by nlinarith, by nlinarith⟩
    obtain ⟨n, hn1, hn2⟩ := exists_int_mem_Ico_of_neg_step zero_lt_one hstep (x 1)
    refine ⟨pt ((mFn n : ℝ) + (n : ℝ) * α) (g n), hmem (mFn n) n, ?_⟩
    rw [mem_vadd_axisRectSet_iff]
    simp only [pt_zero, pt_one]
    have hc1 : x 0 - (n : ℝ) * α ≤ (mFn n : ℝ) := Int.le_ceil _
    have hc2 : (mFn n : ℝ) < x 0 - (n : ℝ) * α + 1 := Int.ceil_lt_add_one _
    exact ⟨⟨by linarith, by linarith⟩, ⟨hn1, hn2.le⟩⟩

end Papers.arxiv_2106_07459
