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

public import Papers.arxiv_2104_09736.LinearFront2D
public import Papers.arxiv_2104_09736.TypeVDecomposition
public import Mathlib.Algebra.Order.Floor.Defs

import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Type V Three-Line Pareto Front: Optimal Distributions and Erratum

Proves Theorem 5.1 (`theorem_5_1_mod3_zero` and `theorem_5_1_mod3_nonzero`) for the Type V
three-line Pareto front (`typeVParetoFront`), together with the literal Type III mislabeling
erratum counterexample (`erratum_theorem5_1_typeIII_typo`) from Shang et al.
(`arXiv:2104.09736v1`).

## Main declarations

- `Papers.arxiv_2104_09736.typeVBalK₁`, `typeVBalK₂`, `typeVBalK₃`: balanced interior counts.
- `Papers.arxiv_2104_09736.theorem_5_1_mod3_zero`: optimality and uniqueness for `3 ∣ μ`.
- `Papers.arxiv_2104_09736.theorem_5_1_mod3_nonzero`: optimality and full characterization for
  `¬ 3 ∣ μ`.
- `Papers.arxiv_2104_09736.erratum_theorem5_1_typeIII_typo`: counterexample refuting the
  literal `"Type III Pareto front"` wording at `journal_version.tex:456`.

## Source correspondence

- `journal_version.tex:454-464` (`theorem5-1`, supplementary Section I).

## Formalization Notes

- `journal_version.tex:456`: states `"Type III Pareto front"` instead of `"Type V Pareto front"`;
  formally refuted by `erratum_theorem5_1_typeIII_typo`.
-/

public section

namespace Papers.arxiv_2104_09736

private lemma fin3_ext' {a b : Fin 3 → ℝ} (h0 : a 0 = b 0) (h1 : a 1 = b 1)
    (h2 : a 2 = b 2) : a = b := funext fun i ↦ by fin_cases i <;> assumption

private lemma typeV_coords' {p : Fin 3 → ℝ} (hp : p ∈ typeVParetoFront) :
    0 ≤ p 0 ∧ 0 ≤ p 1 ∧ 0 ≤ p 2 ∧ p 0 + p 1 + p 2 = 1 ∧ (p 1 = 0 ∨ p 2 = 0 ∨ p 0 = 0) := by
  rcases mem_typeVParetoFront_iff.mp hp with h | h | h
  · exact ⟨h.1, h.2.2.1.ge, h.2.1, by linarith, Or.inl h.2.2.1⟩
  · exact ⟨h.1, h.2.1, h.2.2.1.ge, by linarith, Or.inr (Or.inl h.2.2.1)⟩
  · exact ⟨h.2.2.1.ge, h.1, h.2.1, by linarith, Or.inr (Or.inr h.2.2.1)⟩

private lemma fin3_distinct_sum {p : Fin 3 → ℝ}
    (h : 0 ≤ p 0 ∧ 0 ≤ p 1 ∧ 0 ≤ p 2 ∧ p 0 + p 1 + p 2 = 1 ∧ (p 1 = 0 ∨ p 2 = 0 ∨ p 0 = 0))
    {c₀ c₁ c₂ : Fin 3} (h01 : c₀ ≠ c₁) (h02 : c₀ ≠ c₂) (h12 : c₁ ≠ c₂) :
    p c₀ + p c₁ + p c₂ = 1 ∧ 0 ≤ p c₁ ∧ 0 ≤ p c₂ := by
  fin_cases c₀ <;> fin_cases c₁ <;> fin_cases c₂ <;> dsimp <;> first
    | exact absurd rfl h01 | exact absurd rfl h02 | exact absurd rfl h12
    | exact ⟨by linarith, by linarith, by linarith⟩

private lemma fin3_corner_of_two_zero {p : Fin 3 → ℝ} (hs : p 0 + p 1 + p 2 = 1)
    {a b : Fin 3} (hab : a ≠ b) (ha : p a = 0) (hb : p b = 0) :
    p ∈ ({![1, 0, 0], ![0, 1, 0], ![0, 0, 1]} : Finset (Fin 3 → ℝ)) := by
  simp only [Finset.mem_insert, Finset.mem_singleton]
  fin_cases a <;> fin_cases b <;> dsimp at ha hb <;> first
    | exact absurd rfl hab
    | exact Or.inr (Or.inr (fin3_ext' (by first | exact ha | exact hb)
        (by first | exact ha | exact hb) (by dsimp; linarith)))
    | exact Or.inr (Or.inl (fin3_ext' (by first | exact ha | exact hb) (by dsimp; linarith)
        (by first | exact ha | exact hb)))
    | exact Or.inl (fin3_ext' (by dsimp; linarith) (by first | exact ha | exact hb)
        (by first | exact ha | exact hb))

private lemma unit_frac_Ioo' {k : ℕ} (i : Fin k) :
    0 < ((i : ℝ) + 1) / ((k : ℝ) + 1) ∧ ((i : ℝ) + 1) / ((k : ℝ) + 1) < 1 :=
  ⟨div_pos (by positivity) (by positivity), (div_lt_one (by positivity)).mpr
    (by exact_mod_cast (by omega : i.val + 1 < k + 1))⟩

private lemma img_origin_card' {k : ℕ} (g : ℝ → Fin 3 → ℝ) (hg : ∀ x y, g x = g y → x = y) :
    (Finset.univ.image fun i : Fin k ↦ g (((i : ℝ) + 1) / ((k : ℝ) + 1))).card = k := by
  rw [Finset.card_image_of_injective _ (fun i j hij ↦ Fin.ext (by
    have h := (div_left_inj₀ (by positivity : ((k : ℝ) + 1) ≠ 0)).mp (hg _ _ hij)
    exact_mod_cast (by linarith : (i : ℝ) = j))), Finset.card_univ, Fintype.card_fin]

section TypeVOptimal

private noncomputable def g2D (k : ℕ) : ℝ := (k : ℝ) / (2 * ((k : ℝ) + 1))

private lemma g2D_tangent_bound {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    let sm : ℝ := 1 / (2 * (m : ℝ) * ((m : ℝ) + 1))
    let Cm : ℝ := ((m : ℝ) - 1) / (2 * ((m : ℝ) + 1))
    g2D k ≤ Cm + sm * k ∧ (g2D k = Cm + sm * k ↔ k = m - 1 ∨ k = m) := by
  dsimp only; have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hdiff : ((m : ℝ) - 1) / (2 * ((m : ℝ) + 1)) + 1 / (2 * (m : ℝ) * ((m : ℝ) + 1)) * (k : ℝ) -
      g2D k = (((k : ℝ) - ((m : ℝ) - 1)) * ((k : ℝ) - m)) /
        (2 * (m : ℝ) * ((m : ℝ) + 1) * ((k : ℝ) + 1)) := by
    dsimp [g2D]; field_simp [hm_pos.ne']; ring
  have hprod_nn : 0 ≤ ((k : ℝ) - ((m : ℝ) - 1)) * ((k : ℝ) - m) := by
    rcases le_or_gt k (m - 1) with hle | hgt
    · have : (k : ℝ) ≤ (m : ℝ) - 1 := by
        simpa [Nat.cast_sub hm] using (Nat.cast_le (α := ℝ)).mpr hle
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    · have : (m : ℝ) ≤ k := by exact_mod_cast (by omega : m ≤ k)
      exact mul_nonneg (by linarith) (by linarith)
  refine ⟨by rw [← sub_nonneg, hdiff]; positivity, ⟨fun heq ↦ ?_, fun hk ↦ ?_⟩⟩
  · have hdiv : (((k : ℝ) - ((m : ℝ) - 1)) * ((k : ℝ) - m)) /
        (2 * (m : ℝ) * ((m : ℝ) + 1) * ((k : ℝ) + 1)) = 0 := by linarith
    rcases mul_eq_zero.mp ((div_eq_zero_iff.mp hdiv).resolve_right (by positivity)) with h1 | h2
    · left; exact_mod_cast (by rw [Nat.cast_sub hm, Nat.cast_one]; linarith :
        (k : ℝ) = ((m - 1 : ℕ) : ℝ))
    · right; exact_mod_cast (by linarith : (k : ℝ) = m)
  · have hz : ((k : ℝ) - ((m : ℝ) - 1)) * ((k : ℝ) - m) = 0 := by
      rcases hk with rfl | rfl <;> [simp [Nat.cast_sub hm]; simp]
    rw [hz, zero_div] at hdiff; linarith

private lemma gap_quad_bound {c : ℝ} (hc : c = 1 ∨ c = 2) {m p : ℕ} (hm : 1 ≤ m) (hp : 1 ≤ p)
    {s : ℝ} (hs : 0 < s) : 0 < (1 / c + 1 / (p : ℝ)) * s ^ 2 +
      2 * (1 / (m : ℝ) - 1 / (p : ℝ)) * s +
      ((p : ℝ) - 1 - m) * ((p : ℝ) - m) / ((m : ℝ) * ((m : ℝ) + 1) * p) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm; have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hc_le : (1 / 2 : ℝ) ≤ 1 / c := by rcases hc with rfl | rfl <;> norm_num
  have hcomp : (1 / 2 + 1 / (p : ℝ)) * s ^ 2 ≤ (1 / c + 1 / (p : ℝ)) * s ^ 2 := by nlinarith
  rcases lt_trichotomy p m with hpm | rfl | hmp
  · set d : ℕ := m - p; have hm_eq : (m : ℝ) = p + d := by exact_mod_cast (by omega : m = p + d)
    have hA : (0 : ℝ) < 1 / 2 + 1 / (p : ℝ) := by positivity
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
    have hprod : (1 / 2 + 1 / (p : ℝ)) * ((1 / 2 + 1 / (p : ℝ)) * s ^ 2 +
          2 * (1 / (m : ℝ) - 1 / (p : ℝ)) * s +
          ((p : ℝ) - 1 - m) * ((p : ℝ) - m) / ((m : ℝ) * ((m : ℝ) + 1) * p)) =
        ((1 / 2 + 1 / (p : ℝ)) * s + (1 / (m : ℝ) - 1 / (p : ℝ))) ^ 2 +
          (d : ℝ) * (2 * p + m * p * (d + 1)) /
            (2 * (m : ℝ) ^ 2 * ((m : ℝ) + 1) * (p : ℝ) ^ 2) := by
      rw [hm_eq]; field_simp [hp_pos.ne', (by positivity : (p : ℝ) + d ≠ 0),
        (by positivity : (p : ℝ) + d + 1 ≠ 0)]; ring
    linarith [pos_of_mul_pos_right (hprod ▸ (by positivity : 0 < ((1 / 2 + 1 / (p : ℝ)) * s +
      (1 / (m : ℝ) - 1 / (p : ℝ))) ^ 2 + (d : ℝ) * (2 * p + m * p * (d + 1)) /
      (2 * (m : ℝ) ^ 2 * ((m : ℝ) + 1) * (p : ℝ) ^ 2))) hA.le]
  · simp only [sub_self, mul_zero, zero_div, add_zero, zero_mul]; positivity
  · have hm0 : (m : ℝ) ≤ p := by exact_mod_cast (by omega : m ≤ p)
    have hm1 : (m : ℝ) + 1 ≤ p := by exact_mod_cast (by omega : m + 1 ≤ p)
    linarith [mul_nonneg (sub_nonneg.mpr (one_div_le_one_div_of_le hm_pos hm0)) hs.le,
      show 0 ≤ ((p : ℝ) - 1 - m) * ((p : ℝ) - m) / ((m : ℝ) * ((m : ℝ) + 1) * p) from
        div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity),
      show 0 < (1 / c + 1 / (p : ℝ)) * s ^ 2 by positivity]

private lemma quad_cs2 {k : ℕ} (hk : 2 ≤ k) (a u : ℝ) :
    u ^ 2 / (k : ℝ) ≤ a ^ 2 + (u - a) ^ 2 / ((k : ℝ) - 1) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < k))
  rw [← sub_nonneg, show a ^ 2 + (u - a) ^ 2 / ((k : ℝ) - 1) - u ^ 2 / (k : ℝ) =
    ((k : ℝ) * a - u) ^ 2 / ((k : ℝ) * ((k : ℝ) - 1)) by field_simp [hk0.ne', hk1.ne']; ring]
  positivity

private lemma typeV_proj_sub_linearFront2D {B : Finset (Fin 3 → ℝ)}
    (hB : (B : Set (Fin 3 → ℝ)) ⊆ typeVParetoFront) (c₀ c₁ c₂ : Fin 3)
    (h01 : c₀ ≠ c₁) (h02 : c₀ ≠ c₂) (h12 : c₁ ≠ c₂) :
    (((B.filter fun p ↦ p c₀ = 0).image fun p ↦ ![p c₁, p c₂] : Finset (Fin 2 → ℝ)) :
      Set (Fin 2 → ℝ)) ⊆ linearFront2D := fun _ hq ↦ by
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hq)
  have h1 := Finset.mem_filter.mp hp
  have hs := fin3_distinct_sum (typeV_coords' (hB h1.1)) h01 h02 h12
  exact mem_linearFront2D_iff.mpr ⟨hs.2.1, hs.2.2, by dsimp; linarith [h1.2]⟩

private lemma typeVOptSet_props (k₁ k₂ k₃ : ℕ) :
    let A := typeVOptSet k₁ k₂ k₃
    (![1, 0, 0] : Fin 3 → ℝ) ∈ A ∧ (![0, 1, 0] : Fin 3 → ℝ) ∈ A ∧ (![0, 0, 1] : Fin 3 → ℝ) ∈ A ∧
      (A.filter fun p ↦ p 1 = 0).card = k₁ + 2 ∧ (A.filter fun p ↦ p 2 = 0).card = k₂ + 2 ∧
      (A.filter fun p ↦ p 0 = 0).card = k₃ + 2 ∧ ∀ {r : ℝ}, r ≤ 0 → hvMax A ![r, r, r] =
        (-r) ^ 3 + 3 * (-r) ^ 2 + (-r) * (g2D k₁ + g2D k₂ + g2D k₃) := by
  classical
  dsimp only; set A := typeVOptSet k₁ k₂ k₃
  have h100 : (![1, 0, 0] : Fin 3 → ℝ) ∈ A := mem_typeVOptSet_iff.mpr (Or.inl rfl)
  have h010 : (![0, 1, 0] : Fin 3 → ℝ) ∈ A := mem_typeVOptSet_iff.mpr (Or.inr (Or.inl rfl))
  have h001 : (![0, 0, 1] : Fin 3 → ℝ) ∈ A := mem_typeVOptSet_iff.mpr (Or.inr (Or.inr (Or.inl rfl)))
  have hsub := (typeVOptSet_subset_and_card k₁ k₂ k₃).1
  have ne0 {k : ℕ} (i : Fin k) : ((i : ℝ) + 1) / ((k : ℝ) + 1) ≠ 0 := (unit_frac_Ioo' i).1.ne'
  have ne1 {k : ℕ} (i : Fin k) : 1 - ((i : ℝ) + 1) / ((k : ℝ) + 1) ≠ 0 :=
    sub_ne_zero.mpr (unit_frac_Ioo' i).2.ne'
  have hEdge (c₀ c₁ c₂ : Fin 3) (h01 : c₀ ≠ c₁) (h02 : c₀ ≠ c₂) (h12 : c₁ ≠ c₂)
      (p₁ p₂ : Fin 3 → ℝ) (k : ℕ) (g : ℝ → Fin 3 → ℝ) (hfg : ∀ x, ![g x c₁, g x c₂] = ![x, 1 - x])
      (hf1 : p₁ c₁ = 1) (hf2 : p₂ c₁ = 0) (h1 : p₁ ∈ A ∧ p₁ c₀ = 0) (h2 : p₂ ∈ A ∧ p₂ c₀ = 0)
      (hgA : ∀ i : Fin k, g (((i : ℝ) + 1) / ((k : ℝ) + 1)) ∈ A ∧
        g (((i : ℝ) + 1) / ((k : ℝ) + 1)) c₀ = 0)
      (hback : ∀ p ∈ A, p c₀ = 0 → p = p₁ ∨ p = p₂ ∨
        ∃ i : Fin k, g (((i : ℝ) + 1) / ((k : ℝ) + 1)) = p) :
      (A.filter fun p ↦ p c₀ = 0).card = k + 2 ∧
        hvMax ((A.filter fun p ↦ p c₀ = 0).image fun p ↦ ![p c₁, p c₂]) ![0, 0] = g2D k := by
    let f : (Fin 3 → ℝ) → Fin 2 → ℝ := fun p ↦ ![p c₁, p c₂]
    let S := Finset.univ.image fun i : Fin k ↦ g (((i : ℝ) + 1) / ((k : ℝ) + 1))
    have heq : A.filter (· c₀ = 0) = insert p₁ (insert p₂ S) := by
      ext p; simp only [S, Finset.mem_filter, Finset.mem_insert, Finset.mem_image, Finset.mem_univ,
        true_and]; exact ⟨fun ⟨ha, hc⟩ ↦ hback p ha hc,
        by rintro (rfl | rfl | ⟨i, rfl⟩) <;> [exact h1; exact h2; exact hgA i]⟩
    have hnot : ∀ q, (f q 0 = 0 ∨ f q 0 = 1) → q ∉ S := fun q hq hs ↦ by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hs; have := unit_frac_Ioo' i
      have h0 : f (g (((i : ℝ) + 1) / ((k : ℝ) + 1))) 0 = ((i : ℝ) + 1) / ((k : ℝ) + 1) := by
        simpa [f] using congrFun (hfg (((i : ℝ) + 1) / ((k : ℝ) + 1))) 0
      rcases hq with h | h <;> linarith
    have hint : linearFront2DInterior ((A.filter (· c₀ = 0)).image f) = originOptSet k := by
      rw [heq, Finset.image_insert, Finset.image_insert]; ext q
      simp only [mem_linearFront2DInterior_iff, Finset.mem_insert, Finset.mem_image, S,
        Finset.mem_univ, true_and, mem_originOptSet_iff]
      refine ⟨?_, fun ⟨i, hq⟩ ↦ hq ▸ ⟨Or.inr (Or.inr ⟨_, ⟨i, rfl⟩, hfg _⟩),
        by simpa using unit_frac_Ioo' i⟩⟩
      rintro ⟨rfl | rfl | ⟨_, ⟨i, rfl⟩, rfl⟩, h0, h1⟩ <;> try (dsimp [f] at *; linarith)
      exact ⟨i, hfg _⟩
    have hcard_int : (linearFront2DInterior ((A.filter (· c₀ = 0)).image f)).card = k := by
      rw [hint, (linear2D_origin_optimal_and_hv k).1.2.1]
    have hopt := (hvMax_origin_le_interior
      (typeV_proj_sub_linearFront2D hsub c₀ c₁ c₂ h01 h02 h12)).2.mpr (by rwa [hcard_int])
    rw [hcard_int] at hopt
    have hg_inj : ∀ x y, g x = g y → x = y := fun x y h ↦ by
      have h0 := congrFun (congrArg f h) 0; have hx := congrFun (hfg x) 0
      have hy := congrFun (hfg y) 0; dsimp [f] at h0 hx hy; linarith
    refine ⟨?_, hopt⟩
    rw [heq, Finset.card_insert_of_notMem (by
        simp only [Finset.mem_insert, not_or]
        exact ⟨fun h ↦ by have h0 := congrFun (congrArg f h) 0; dsimp [f] at h0; linarith,
          hnot p₁ (Or.inr hf1)⟩),
      Finset.card_insert_of_notMem (hnot p₂ (Or.inl hf2)), img_origin_card' g hg_inj]
  have he1 := hEdge 1 0 2 (by decide) (by decide) (by decide) ![1, 0, 0] ![0, 0, 1] k₁
    (fun x ↦ ![x, 0, 1 - x]) (fun _ ↦ rfl) rfl rfl ⟨h100, rfl⟩ ⟨h001, rfl⟩
    (fun i ↦ ⟨mem_typeVOptSet_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, rfl⟩)))), rfl⟩)
    fun p hp h ↦ by
      rcases mem_typeVOptSet_iff.mp hp with
        rfl | rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> dsimp at h
      · exact Or.inl rfl
      · norm_num at h
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr ⟨i, rfl⟩)
      · exact absurd h (ne1 i)
      · exact absurd h (ne0 i)
  have he2 := hEdge 2 0 1 (by decide) (by decide) (by decide) ![1, 0, 0] ![0, 1, 0] k₂
    (fun x ↦ ![x, 1 - x, 0]) (fun _ ↦ rfl) rfl rfl ⟨h100, rfl⟩ ⟨h010, rfl⟩
    (fun i ↦ ⟨mem_typeVOptSet_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, rfl⟩))))), rfl⟩)
    fun p hp h ↦ by
      rcases mem_typeVOptSet_iff.mp hp with
        rfl | rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> dsimp at h
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · norm_num at h
      · exact absurd h (ne1 i)
      · exact Or.inr (Or.inr ⟨i, rfl⟩)
      · exact absurd h (ne1 i)
  have he3 := hEdge 0 1 2 (by decide) (by decide) (by decide) ![0, 1, 0] ![0, 0, 1] k₃
    (fun x ↦ ![0, x, 1 - x]) (fun _ ↦ rfl) rfl rfl ⟨h010, rfl⟩ ⟨h001, rfl⟩
    (fun i ↦ ⟨mem_typeVOptSet_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨i, rfl⟩))))), rfl⟩)
    fun p hp h ↦ by
      rcases mem_typeVOptSet_iff.mp hp with
        rfl | rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> dsimp at h
      · norm_num at h
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact absurd h (ne0 i)
      · exact absurd h (ne0 i)
      · exact Or.inr (Or.inr ⟨i, rfl⟩)
  refine ⟨h100, h010, h001, he1.1, he2.1, he3.1, fun {r} hr ↦ ?_⟩
  have hAne : A.Nonempty := ⟨_, h100⟩; rw [typeV_hvMax_eq hAne hsub hr]; dsimp only
  have hM : ∀ i : Fin 3, A.sup' hAne (· i) = 1 := fun i ↦ le_antisymm
    (Finset.sup'_le hAne _ fun p hp ↦ by
      have := typeV_coords' (hsub hp); fin_cases i <;> dsimp <;> linarith)
    (by fin_cases i <;> [exact le_trans (by norm_num) (Finset.le_sup' (· 0) h100);
        exact le_trans (by norm_num) (Finset.le_sup' (· 1) h010);
        exact le_trans (by norm_num) (Finset.le_sup' (· 2) h001)])
  rw [hM 0, hM 1, hM 2, he1.2, he2.2, he3.2]; ring

private lemma typeV_edge_deficit {m : ℕ} (hm : 1 ≤ m) {B : Finset (Fin 3 → ℝ)}
    (hB : (B : Set (Fin 3 → ℝ)) ⊆ typeVParetoFront)
    {M : Fin 3 → ℝ} (hM_pos : ∀ i, 0 < M i) (hM_le : ∀ p ∈ B, ∀ i, p i ≤ M i)
    {pM : Fin 3 → Fin 3 → ℝ} (hpMB : ∀ i, pM i ∈ B) (hpMeq : ∀ i, M i = pM i i)
    (c₀ c₁ c₂ : Fin 3) (h01 : c₀ ≠ c₁) (h02 : c₀ ≠ c₂) (h12 : c₁ ≠ c₂) :
    let Be := (B.filter fun p ↦ p c₀ = 0).image fun p : Fin 3 → ℝ ↦ ![p c₁, p c₂]
    let l := decide (M c₂ < 1 ∧ pM c₂ c₀ = 0); let rt := decide (M c₁ < 1 ∧ pM c₁ c₀ = 0)
    let δL := if l then 1 - M c₂ else 0; let δR := if rt then 1 - M c₁ else 0
    let k := (linearFront2DInterior Be).card
    let c : ℕ := (if l then 1 else 0) + (if rt then 1 else 0)
    hvMax Be ![0, 0] ≤ (δL + δR) / (m : ℝ) + ((m : ℝ) - 1) / (2 * ((m : ℝ) + 1)) +
        1 / (2 * (m : ℝ) * ((m : ℝ) + 1)) * ((k : ℝ) - c) ∧
      (c = 0 → (hvMax Be ![0, 0] = ((m : ℝ) - 1) / (2 * ((m : ℝ) + 1)) +
        1 / (2 * (m : ℝ) * ((m : ℝ) + 1)) * k ↔
        linearFront2DInterior Be = originOptSet k ∧ (k = m - 1 ∨ k = m))) ∧
      (0 < c → hvMax Be ![0, 0] < (δL + δR) / (m : ℝ) + ((m : ℝ) - 1) / (2 * ((m : ℝ) + 1)) +
        1 / (2 * (m : ℝ) * ((m : ℝ) + 1)) * ((k : ℝ) - c)) := by
  classical
  dsimp only; let Be := (B.filter fun p ↦ p c₀ = 0).image fun p : Fin 3 → ℝ ↦ ![p c₁, p c₂]
  set B₀ := linearFront2DInterior Be; set k := B₀.card
  have hB2 := typeV_proj_sub_linearFront2D hB c₀ c₁ c₂ h01 h02 h12
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hsum3 : ∀ p ∈ B, p c₀ + p c₁ + p c₂ = 1 := fun p hp ↦
    (fin3_distinct_sum (typeV_coords' (hB hp)) h01 h02 h12).1
  have hbd : ∀ q ∈ B₀, 1 - M c₂ ≤ q 0 ∧ q 0 ≤ M c₁ := fun q hq ↦ by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp (mem_linearFront2DInterior_iff.mp hq).1
    have h1 := Finset.mem_filter.mp hp; have hs := hsum3 p h1.1
    exact ⟨by dsimp; linarith [hM_le p h1.1 c₂, h1.2], hM_le p h1.1 c₁⟩
  have hquad {c : ℝ} (hc : c = 1 ∨ c = 2) {p : ℕ} (hp : 1 ≤ p) {s : ℝ} (hs : 0 < s)
      (h2b : 2 * hvMax Be ![0, 0] ≤ 1 - s ^ 2 / c - (1 - s) ^ 2 / (p : ℝ)) :
      hvMax Be ![0, 0] < s / (m : ℝ) + ((m : ℝ) - 1) / (2 * ((m : ℝ) + 1)) +
        1 / (2 * (m : ℝ) * ((m : ℝ) + 1)) * ((p : ℝ) - 1) := by
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
    have hc_ne : c ≠ 0 := by rcases hc with rfl | rfl <;> norm_num
    have hq := gap_quad_bound hc hm hp hs
    have hid : 2 * (s / (m : ℝ) + ((m : ℝ) - 1) / (2 * ((m : ℝ) + 1)) +
          1 / (2 * (m : ℝ) * ((m : ℝ) + 1)) * ((p : ℝ) - 1)) -
          (1 - s ^ 2 / c - (1 - s) ^ 2 / (p : ℝ)) =
        (1 / c + 1 / (p : ℝ)) * s ^ 2 + 2 * (1 / (m : ℝ) - 1 / (p : ℝ)) * s +
          ((p : ℝ) - 1 - m) * ((p : ℝ) - m) / ((m : ℝ) * ((m : ℝ) + 1) * p) := by
      field_simp [hm_pos.ne', hp_pos.ne', hc_ne]; ring
    linarith
  have hLmem (hl : M c₂ < 1 ∧ pM c₂ c₀ = 0) : ![pM c₂ c₁, pM c₂ c₂] ∈ B₀ := by
    have hs := hsum3 _ (hpMB c₂)
    exact mem_linearFront2DInterior_iff.mpr ⟨Finset.mem_image.mpr
      ⟨pM c₂, Finset.mem_filter.mpr ⟨hpMB c₂, hl.2⟩, rfl⟩,
      by dsimp; linarith [hpMeq c₂, hl.1], by dsimp; linarith [hpMeq c₂, hM_pos c₂]⟩
  have hRmem (hrt : M c₁ < 1 ∧ pM c₁ c₀ = 0) : ![pM c₁ c₁, pM c₁ c₂] ∈ B₀ := by
    have hs := hsum3 _ (hpMB c₁)
    exact mem_linearFront2DInterior_iff.mpr ⟨Finset.mem_image.mpr
      ⟨pM c₁, Finset.mem_filter.mpr ⟨hpMB c₁, hrt.2⟩, rfl⟩,
      by dsimp; linarith [hpMeq c₁, hM_pos c₁], by dsimp; linarith [hpMeq c₁, hrt.1]⟩
  have hrep (hk1 : 1 ≤ k) : ∃ x : Fin k → ℝ, StrictMono x ∧ (∀ j, 0 ≤ x j ∧ x j ≤ 1) ∧
      (M c₂ < 1 ∧ pM c₂ c₀ = 0 → x ⟨0, hk1⟩ = 1 - M c₂) ∧
      (M c₁ < 1 ∧ pM c₁ c₀ = 0 → x ⟨k - 1, by omega⟩ = M c₁) ∧
      (k = 1 → 2 * hvMax Be ![0, 0] = 1 - (x ⟨0, hk1⟩) ^ 2 - (1 - x ⟨0, hk1⟩) ^ 2) ∧
      (2 ≤ k → 2 * hvMax Be ![0, 0] ≤ 1 - (x ⟨0, hk1⟩) ^ 2 - (1 - x ⟨k - 1, by omega⟩) ^ 2 -
        (x ⟨k - 1, by omega⟩ - x ⟨0, hk1⟩) ^ 2 / ((k : ℝ) - 1)) := by
    obtain ⟨x, ⟨hx_mono, hx_mem, hB₀_eq⟩, -⟩ := linearFront2D_representation (μ := k)
      (fun _ hp ↦ hB2 (mem_linearFront2DInterior_iff.mp (Finset.mem_coe.mp hp)).1) rfl
    have hx_in (j : Fin k) : ![x j, 1 - x j] ∈ B₀ := show _ ∈ linearFront2DInterior Be by
      rw [hB₀_eq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    have hmem_x {p : Fin 2 → ℝ} (hp : p ∈ B₀) : ∃ j : Fin k, x j = p 0 := by
      rw [show B₀ = Finset.univ.image fun k : Fin k ↦ ![x k, 1 - x k] from hB₀_eq] at hp
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hp; exact ⟨j, by simpa using congrFun hj 0⟩
    refine ⟨x, hx_mono, hx_mem, fun hl ↦ ?_, fun hrt ↦ ?_, fun hk_eq ↦ ?_, fun hk2 ↦ ?_⟩
    · have hs := hsum3 _ (hpMB c₂); obtain ⟨j, hj⟩ := hmem_x (hLmem hl)
      exact le_antisymm ((hx_mono.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _))).trans_eq
        (by dsimp at hj; linarith [hpMeq c₂, hl.2])) (hbd _ (hx_in ⟨0, hk1⟩)).1
    · obtain ⟨j, hj⟩ := hmem_x (hRmem hrt)
      exact le_antisymm (hbd _ (hx_in ⟨k - 1, by omega⟩)).2
        ((by dsimp at hj; linarith [hpMeq c₁] : x j = M c₁) ▸
          hx_mono.monotone (Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt j.isLt)))
    · have hB1 : B₀ = {![x ⟨0, hk1⟩, 1 - x ⟨0, hk1⟩]} := by
        dsimp only [B₀]
        rw [hB₀_eq, show (Finset.univ : Finset (Fin k)) = {⟨0, hk1⟩} by
          ext i; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
          exact Fin.ext (by omega), Finset.image_singleton]
      rw [hvMax_origin_eq_interior hB2, show linearFront2DInterior Be = B₀ from rfl, hB1,
        hvMax_singleton_of_le (fun i ↦ by
          fin_cases i
          · exact (hx_mem _).1
          · exact sub_nonneg.mpr (hx_mem _).2),
        Fin.prod_univ_two]
      dsimp; ring
    · have hub := hvMax_linearFront2D_le_endpoints hk2 x hx_mono.monotone hx_mem le_rfl le_rfl
      rw [← hB₀_eq, ← hvMax_origin_eq_interior hB2] at hub; simpa only [one_pow, sub_zero] using hub
  have hc1 {s : ℝ} (hs : 0 < s) (hk1 : 1 ≤ k) (a : ℝ)
      (h1 : k = 1 → 2 * hvMax Be ![0, 0] = 1 - s ^ 2 - (1 - s) ^ 2)
      (h2 : 2 ≤ k → 2 * hvMax Be ![0, 0] ≤ 1 - s ^ 2 - a ^ 2 - (1 - s - a) ^ 2 / ((k : ℝ) - 1)) :
      hvMax Be ![0, 0] < s / (m : ℝ) + ((m : ℝ) - 1) / (2 * ((m : ℝ) + 1)) +
        1 / (2 * (m : ℝ) * ((m : ℝ) + 1)) * ((k : ℝ) - 1) := by
    refine hquad (Or.inl rfl) hk1 hs ?_
    rcases eq_or_lt_of_le hk1 with hk_eq | hk2
    · rw [h1 hk_eq.symm, ← hk_eq, Nat.cast_one]; ring_nf; rfl
    · have := h2 hk2; linarith [quad_cs2 hk2 a (1 - s), div_one (s ^ 2)]
  by_cases hl : M c₂ < 1 ∧ pM c₂ c₀ = 0 <;> by_cases hrt : M c₁ < 1 ∧ pM c₁ c₀ = 0
  · have hk1 : 1 ≤ k := Finset.card_pos.mpr ⟨_, hLmem hl⟩
    obtain ⟨x, _, _, hxl, hxr, _, hs2⟩ := hrep hk1
    have hlt : hvMax Be ![0, 0] < (1 - M c₂ + (1 - M c₁)) / (m : ℝ) +
        ((m : ℝ) - 1) / (2 * ((m : ℝ) + 1)) +
        1 / (2 * (m : ℝ) * ((m : ℝ) + 1)) * ((k : ℝ) - 2) := by
      rcases eq_or_lt_of_le hk1 with hk_eq | hk2
      · have hsum1 : 1 - M c₂ + (1 - M c₁) = 1 := by
          have := hxl hl; have := hxr hrt
          rw [show (⟨k - 1, by omega⟩ : Fin k) = ⟨0, hk1⟩ from Fin.ext (by omega)] at this
          linarith
        have hhv := (hvMax_origin_le_interior hB2).1
        change hvMax Be ![0, 0] ≤ (k : ℝ) / (2 * ((k : ℝ) + 1)) at hhv
        rw [← hk_eq] at hhv; norm_num at hhv
        have hid : (1 - M c₂ + (1 - M c₁)) / (m : ℝ) + ((m : ℝ) - 1) / (2 * ((m : ℝ) + 1)) +
            1 / (2 * (m : ℝ) * ((m : ℝ) + 1)) * ((k : ℝ) - 2) - 1 / 4 =
            ((m : ℝ) ^ 2 + m + 2) / (4 * (m : ℝ) * ((m : ℝ) + 1)) := by
          rw [hsum1, ← hk_eq, Nat.cast_one]; field_simp [hm_pos.ne']; ring
        linarith [show 0 < ((m : ℝ) ^ 2 + m + 2) / (4 * (m : ℝ) * ((m : ℝ) + 1)) by positivity]
      · have hle := hs2 hk2
        rw [hxl hl, hxr hrt, show M c₁ - (1 - M c₂) = 1 - (1 - M c₂ + (1 - M c₁)) by ring] at hle
        have hsq2 : (1 - M c₂ + (1 - M c₁)) ^ 2 / 2 ≤ (1 - M c₂) ^ 2 + (1 - M c₁) ^ 2 := by
          nlinarith [sq_nonneg ((1 - M c₂) - (1 - M c₁))]
        have hq := hquad (Or.inr rfl) (by omega : 1 ≤ k - 1) (s := 1 - M c₂ + (1 - M c₁))
          (by linarith [hl.1, hrt.1]) (by rw [Nat.cast_sub hk1, Nat.cast_one]; linarith)
        rw [Nat.cast_sub hk1, Nat.cast_one] at hq; linarith
    have hl' : decide (M c₂ < 1 ∧ pM c₂ c₀ = 0) = true := decide_eq_true hl
    have hrt' : decide (M c₁ < 1 ∧ pM c₁ c₀ = 0) = true := decide_eq_true hrt
    simp only [hl', hrt', ↓reduceIte, Nat.cast_add, Nat.cast_one]
    exact ⟨by linarith, fun h ↦ by omega, fun _ ↦ by linarith⟩
  · have hk1 : 1 ≤ k := Finset.card_pos.mpr ⟨_, hLmem hl⟩
    obtain ⟨x, _, _, hxl, _, hs1, hs2⟩ := hrep hk1
    have hlt := hc1 (sub_pos.mpr hl.1) hk1 (1 - x ⟨k - 1, by omega⟩)
      (fun hk_eq ↦ by rw [hs1 hk_eq, hxl hl]) fun hk2 ↦ by
        have hle := hs2 hk2
        rw [hxl hl, show x ⟨k - 1, by omega⟩ - (1 - M c₂) =
          1 - (1 - M c₂) - (1 - x ⟨k - 1, by omega⟩) by ring] at hle; exact hle
    have hl' : decide (M c₂ < 1 ∧ pM c₂ c₀ = 0) = true := decide_eq_true hl
    have hrt' : decide (M c₁ < 1 ∧ pM c₁ c₀ = 0) = false := decide_eq_false hrt
    simp only [hl', hrt', Bool.false_eq_true, ↓reduceIte, add_zero, Nat.cast_one]
    exact ⟨hlt.le, fun h ↦ by omega, fun _ ↦ hlt⟩
  · have hk1 : 1 ≤ k := Finset.card_pos.mpr ⟨_, hRmem hrt⟩
    obtain ⟨x, _, _, _, hxr, hs1, hs2⟩ := hrep hk1
    have hlt := hc1 (sub_pos.mpr hrt.1) hk1 (x ⟨0, hk1⟩) (fun hk_eq ↦ by
      rw [hs1 hk_eq, show (⟨0, hk1⟩ : Fin k) = ⟨k - 1, by omega⟩ from Fin.ext (by omega),
        hxr hrt]; ring) fun hk2 ↦ by
      have hle := hs2 hk2
      rw [hxr hrt, show M c₁ - x ⟨0, hk1⟩ = 1 - (1 - M c₁) - x ⟨0, hk1⟩ by ring] at hle
      linarith
    have hl' : decide (M c₂ < 1 ∧ pM c₂ c₀ = 0) = false := decide_eq_false hl
    have hrt' : decide (M c₁ < 1 ∧ pM c₁ c₀ = 0) = true := decide_eq_true hrt
    simp only [hl', hrt', Bool.false_eq_true, ↓reduceIte, zero_add, Nat.cast_one]
    exact ⟨hlt.le, fun h ↦ by omega, fun _ ↦ hlt⟩
  · have h0 := hvMax_origin_le_interior hB2; have ht := g2D_tangent_bound hm k
    dsimp only at h0 ht; dsimp [g2D] at ht
    have hl' : decide (M c₂ < 1 ∧ pM c₂ c₀ = 0) = false := decide_eq_false hl
    have hrt' : decide (M c₁ < 1 ∧ pM c₁ c₀ = 0) = false := decide_eq_false hrt
    simp only [hl', hrt', Bool.false_eq_true, ↓reduceIte, add_zero, zero_div, zero_add,
      Nat.cast_zero, sub_zero]
    exact ⟨h0.1.trans ht.1, fun _ ↦ ⟨fun heq ↦ ⟨h0.2.mp (by linarith [h0.1, ht.1]),
      ht.2.mp (by linarith [h0.1, ht.1])⟩, fun ⟨hi, hk⟩ ↦ by rw [h0.2.mpr hi, ← ht.2.mpr hk]⟩,
      fun hlt ↦ by omega⟩

private lemma typeV_edge_int_bij {B : Finset (Fin 3 → ℝ)}
    (hB : (B : Set (Fin 3 → ℝ)) ⊆ typeVParetoFront)
    (c₀ c₁ c₂ : Fin 3) (h01 : c₀ ≠ c₁) (h02 : c₀ ≠ c₂) (h12 : c₁ ≠ c₂) :
    let E₀ : Finset (Fin 3 → ℝ) := {![1, 0, 0], ![0, 1, 0], ![0, 0, 1]}
    let Bi := (B \ (B ∩ E₀)).filter fun p ↦ p c₀ = 0
    let Be := (B.filter fun p ↦ p c₀ = 0).image fun p : Fin 3 → ℝ ↦ ![p c₁, p c₂]
    Bi.card = (linearFront2DInterior Be).card ∧
      (∀ {k : ℕ}, linearFront2DInterior Be = originOptSet k →
        ∀ p ∈ Bi, ∃ i : Fin k, p c₁ = ((i : ℝ) + 1) / ((k : ℝ) + 1) ∧
          p c₂ = 1 - ((i : ℝ) + 1) / ((k : ℝ) + 1)) := by
  classical
  dsimp only; set E₀ : Finset (Fin 3 → ℝ) := {![1, 0, 0], ![0, 1, 0], ![0, 0, 1]}
  let f : (Fin 3 → ℝ) → Fin 2 → ℝ := fun p ↦ ![p c₁, p c₂]
  have hsum3 : ∀ p ∈ B, p c₀ + p c₁ + p c₂ = 1 ∧ 0 ≤ p c₁ ∧ 0 ≤ p c₂ := fun p hp ↦
    fin3_distinct_sum (typeV_coords' (hB hp)) h01 h02 h12
  have heq_f {a b : Fin 3 → ℝ} (h0 : a c₀ = b c₀) (h1 : a c₁ = b c₁) (h2 : a c₂ = b c₂) : a = b :=
    funext fun i ↦ by fin_cases c₀ <;> fin_cases c₁ <;> fin_cases c₂ <;> first
      | exact absurd rfl h01 | exact absurd rfl h02 | exact absurd rfl h12
      | (fin_cases i <;> assumption)
  have hE₀ : ∀ p ∈ B, p c₀ = 0 → (p ∈ E₀ ↔ p c₁ = 0 ∨ p c₁ = 1) := fun p hp hc₀ ↦ by
    have hs := hsum3 p hp
    refine ⟨fun hE ↦ ?_, fun h01' ↦ ?_⟩
    · simp only [E₀, Finset.mem_insert, Finset.mem_singleton] at hE
      rcases hE with rfl | rfl | rfl <;> fin_cases c₁ <;> norm_num
    · rcases h01' with h | h
      · exact fin3_corner_of_two_zero (typeV_coords' (hB hp)).2.2.2.1 h01 hc₀ h
      · exact fin3_corner_of_two_zero (typeV_coords' (hB hp)).2.2.2.1 h02 hc₀ (by linarith)
  have himg : ((B \ (B ∩ E₀)).filter (· c₀ = 0)).image f =
      linearFront2DInterior ((B.filter (· c₀ = 0)).image f) := by
    ext q; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_inter,
      mem_linearFront2DInterior_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨p, ⟨⟨hpB, hpE⟩, hc₀⟩, rfl⟩
      have hs := hsum3 p hpB; have hne := mt (hE₀ p hpB hc₀).mpr fun h ↦ hpE ⟨hpB, h⟩
      push Not at hne
      exact ⟨⟨p, ⟨hpB, hc₀⟩, rfl⟩, lt_of_le_of_ne hs.2.1 hne.1.symm,
        lt_of_le_of_ne (by dsimp [f]; linarith) (by dsimp [f]; exact hne.2)⟩
    · rintro ⟨⟨p, ⟨hpB, hc₀⟩, rfl⟩, h0, h1⟩
      exact ⟨p, ⟨⟨hpB, fun ⟨_, hE⟩ ↦ by rcases (hE₀ p hpB hc₀).mp hE with h | h <;>
        dsimp [f] at h0 h1 <;> linarith⟩, hc₀⟩, rfl⟩
  have hinj : Set.InjOn f ((B \ (B ∩ E₀)).filter (· c₀ = 0)) := fun a ha b hb hab ↦
    heq_f ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
      (congrFun hab 0) (congrFun hab 1)
  refine ⟨by rw [← himg, Finset.card_image_of_injOn hinj], fun hopt p hp ↦ ?_⟩
  obtain ⟨i, hi⟩ := mem_originOptSet_iff.mp (hopt ▸ (himg ▸ Finset.mem_image_of_mem f hp))
  exact ⟨i, congrFun hi 0, congrFun hi 1⟩

private lemma typeV_missing_corner_lt {μ : ℕ} (hμ : 4 ≤ μ)
    {r : ℝ} (hrm : 1 / ((μ / 3 : ℕ) : ℝ) ≤ -r)
    {B : Finset (Fin 3 → ℝ)} (hB : (B : Set (Fin 3 → ℝ)) ⊆ typeVParetoFront) (hc : B.card = μ)
    {i₀ : Fin 3} (hi₀ : B.sup' (Finset.card_pos.mp (by omega)) (· i₀) = 0) :
    let m : ℕ := μ / 3; let sm : ℝ := 1 / (2 * (m : ℝ) * ((m : ℝ) + 1))
    let Cm : ℝ := ((m : ℝ) - 1) / (2 * ((m : ℝ) + 1))
    hvMax B ![r, r, r] < (-r) ^ 3 + 3 * (-r) ^ 2 + (-r) * (3 * Cm + sm * ((μ : ℝ) - 3)) := by
  dsimp only; set m : ℕ := μ / 3; have hm : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hr0 : r ≤ 0 := by linarith [show (0 : ℝ) < 1 / (m : ℝ) by positivity]
  have hr_pos : 0 < -r := by linarith [show (0 : ℝ) < 1 / (m : ℝ) by positivity]
  have hB_ne : B.Nonempty := Finset.card_pos.mp (by omega)
  let M : Fin 3 → ℝ := fun i ↦ B.sup' hB_ne (· i)
  have hM1 : ∀ i, M i ≤ 1 := fun i ↦ Finset.sup'_le hB_ne _ fun p hp ↦ by
    have := typeV_coords' (hB hp); fin_cases i <;> dsimp <;> linarith
  have hlt2 {Be : Finset (Fin 2 → ℝ)} (hBe : (Be : Set (Fin 2 → ℝ)) ⊆ linearFront2D) :
      hvMax Be ![0, 0] < 1 / 2 := by
    have hle := (hvMax_origin_le_interior hBe).1; set k := (linearFront2DInterior Be).card
    linarith [(div_lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * (k + 1)) zero_lt_two).mpr
      (by linarith : (k : ℝ) * 2 < 1 * (2 * ((k : ℝ) + 1)))]
  have hpi : ∀ p ∈ B, p i₀ = 0 := fun p hp ↦ le_antisymm ((Finset.le_sup' (· i₀) hp).trans_eq hi₀)
    (by have := typeV_coords' (hB hp); fin_cases i₀ <;> dsimp <;> tauto)
  have hze (c₀ c₁ c₂ : Fin 3) (h01 : c₀ ≠ c₁) (h02 : c₀ ≠ c₂) (h12 : c₁ ≠ c₂) (hc : c₀ ≠ i₀) :
      hvMax ((B.filter (· c₀ = 0)).image fun p ↦ ![p c₁, p c₂]) ![0, 0] = 0 := by
    have hP := typeV_proj_sub_linearFront2D hB c₀ c₁ c₂ h01 h02 h12
    have hint : linearFront2DInterior ((B.filter (· c₀ = 0)).image fun p ↦ ![p c₁, p c₂]) = ∅ :=
      Finset.eq_empty_of_forall_notMem fun _ hqi ↦ by
        obtain ⟨hqB, h0, h1⟩ := mem_linearFront2DInterior_iff.mp hqi
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hqB; obtain ⟨hpB, hpc⟩ := Finset.mem_filter.mp hp
        have hpi' := hpi p hpB; have hs := (typeV_coords' (hB hpB)).2.2.2.1
        fin_cases c₀ <;> fin_cases c₁ <;> fin_cases i₀ <;> dsimp at h0 h1 hpc hpi' ⊢ <;> first
          | exact absurd rfl h01 | exact absurd rfl hc | linarith
    have hle := (hvMax_origin_le_interior hP).1; rw [hint, Finset.card_empty] at hle
    norm_num at hle; exact le_antisymm hle (hvMax_nonneg _ _)
  have hsum_le : hvMax ((B.filter (· 1 = 0)).image fun p ↦ ![p 0, p 2]) ![0, 0] +
      hvMax ((B.filter (· 2 = 0)).image fun p ↦ ![p 0, p 1]) ![0, 0] +
      hvMax ((B.filter (· 0 = 0)).image fun p ↦ ![p 1, p 2]) ![0, 0] < 1 / 2 := by
    fin_cases i₀
    · linarith [hze 1 0 2 (by decide) (by decide) (by decide) (by decide),
        hze 2 0 1 (by decide) (by decide) (by decide) (by decide),
        hlt2 (typeV_proj_sub_linearFront2D hB 0 1 2 (by decide) (by decide) (by decide))]
    · linarith [hze 2 0 1 (by decide) (by decide) (by decide) (by decide),
        hze 0 1 2 (by decide) (by decide) (by decide) (by decide),
        hlt2 (typeV_proj_sub_linearFront2D hB 1 0 2 (by decide) (by decide) (by decide))]
    · linarith [hze 1 0 2 (by decide) (by decide) (by decide) (by decide),
        hze 0 1 2 (by decide) (by decide) (by decide) (by decide),
        hlt2 (typeV_proj_sub_linearFront2D hB 2 0 1 (by decide) (by decide) (by decide))]
  have hM_sum : M 0 + M 1 + M 2 ≤ 2 := by
    fin_cases i₀ <;> dsimp at hi₀ <;> linarith [hM1 0, hM1 1, hM1 2]
  have h3m : (3 * m : ℝ) ≤ μ := by exact_mod_cast (by omega : 3 * m ≤ μ)
  have hlow : 3 * ((m : ℝ) - 1) / (2 * (m : ℝ)) ≤ 3 * (((m : ℝ) - 1) / (2 * ((m : ℝ) + 1))) +
      1 / (2 * (m : ℝ) * ((m : ℝ) + 1)) * ((μ : ℝ) - 3) := by
    have h1 : 3 * (((m : ℝ) - 1) / (2 * ((m : ℝ) + 1))) +
        1 / (2 * (m : ℝ) * ((m : ℝ) + 1)) * (3 * (m : ℝ) - 3) = 3 * ((m : ℝ) - 1) / (2 * m) := by
      field_simp [hm_pos.ne']
    nlinarith [show (0 : ℝ) ≤ 1 / (2 * (m : ℝ) * ((m : ℝ) + 1)) by positivity]
  have hpos : 0 < (-r) * (1 / (m : ℝ) + 3 * ((m : ℝ) - 1) / (2 * (m : ℝ)) - 1 / 2) := by
    rw [show 1 / (m : ℝ) + 3 * ((m : ℝ) - 1) / (2 * (m : ℝ)) - 1 / 2 =
      (2 * (m : ℝ) - 1) / (2 * (m : ℝ)) by field_simp [hm_pos.ne']; ring]
    exact mul_pos hr_pos (div_pos (by linarith [show (1 : ℝ) ≤ m by exact_mod_cast hm])
      (by positivity))
  have hhv_eq := typeV_hvMax_eq hB_ne hB hr0; dsimp only at hhv_eq
  have hsq : (-r) * (1 / (m : ℝ)) ≤ (-r) ^ 2 * (3 - (M 0 + M 1 + M 2)) := by nlinarith [sq_nonneg r]
  have hmul := mul_lt_mul_of_pos_left hsum_le hr_pos
  have hlin := mul_le_mul_of_nonneg_left hlow hr_pos.le; linarith

private lemma simp_c0 {l rt : Bool} {x y z u w v k : ℝ}
    (hc : (if l then 1 else 0) + (if rt then 1 else 0) = 0)
    (hle : x ≤ ((if l then y else 0) + (if rt then z else 0)) / u + w +
      v * (k - ((if l then 1 else 0) + (if rt then 1 else 0) : ℕ))) :
    x ≤ w + v * k := by cases l <;> cases rt <;> simp_all

private lemma typeV_corner_dich {M a b : ℝ} (hMp : 0 < M) (hM1 : M ≤ 1) (hs : M + a + b = 1)
    (hz : a = 0 ∨ b = 0 ∨ M = 0) :
    ((if decide (M < 1 ∧ a = 0) then (1 : ℕ) else 0) +
        (if decide (M < 1 ∧ b = 0) then 1 else 0) + (if M = 1 then 1 else 0) = 1) ∧
      ((if decide (M < 1 ∧ a = 0) then 1 - M else 0) +
        (if decide (M < 1 ∧ b = 0) then 1 - M else 0) = 1 - M) := by
  by_cases hlt : M < 1
  · rcases hz with rfl | rfl | rfl <;> [simp [hlt, show b ≠ 0 by linarith, hlt.ne];
      simp [hlt, show a ≠ 0 by linarith, hlt.ne]; linarith]
  · simp [le_antisymm hM1 (not_lt.mp hlt)]

private lemma typeV_opt_char {μ : ℕ} (hμ : 4 ≤ μ) {r : ℝ} (hr : r ≤ -1 / ((μ / 3 : ℕ) : ℝ))
    {B : Finset (Fin 3 → ℝ)} (hB : (B : Set (Fin 3 → ℝ)) ⊆ typeVParetoFront) (hc : B.card = μ) :
    let m : ℕ := μ / 3; let sm : ℝ := 1 / (2 * (m : ℝ) * ((m : ℝ) + 1))
    let Cm : ℝ := ((m : ℝ) - 1) / (2 * ((m : ℝ) + 1))
    let opt : ℝ := (-r) ^ 3 + 3 * (-r) ^ 2 + (-r) * (3 * Cm + sm * ((μ : ℝ) - 3))
    hvMax B ![r, r, r] ≤ opt ∧ (opt ≤ hvMax B ![r, r, r] →
      (![1, 0, 0] : Fin 3 → ℝ) ∈ B ∧ (![0, 1, 0] : Fin 3 → ℝ) ∈ B ∧
      (![0, 0, 1] : Fin 3 → ℝ) ∈ B ∧
      ∃ k₁ k₂ k₃ : ℕ, k₁ + k₂ + k₃ + 3 = μ ∧ (k₁ = m - 1 ∨ k₁ = m) ∧
        (k₂ = m - 1 ∨ k₂ = m) ∧ (k₃ = m - 1 ∨ k₃ = m) ∧ B = typeVOptSet k₁ k₂ k₃) := by
  classical
  dsimp only; set m : ℕ := μ / 3; have hm : 1 ≤ m := by omega
  have hrm : 1 / (m : ℝ) ≤ -r := by rw [neg_div] at hr; linarith
  have hr0 : r ≤ 0 := by linarith [show (0 : ℝ) < 1 / (m : ℝ) by positivity]
  have hr_pos : 0 < -r := by linarith [show (0 : ℝ) < 1 / (m : ℝ) by positivity]
  have hB_ne : B.Nonempty := Finset.card_pos.mp (by omega)
  let M : Fin 3 → ℝ := fun i ↦ B.sup' hB_ne (· i)
  let B_e1 := (B.filter fun p ↦ p 1 = 0).image fun p : Fin 3 → ℝ ↦ ![p 0, p 2]
  let B_e2 := (B.filter fun p ↦ p 2 = 0).image fun p : Fin 3 → ℝ ↦ ![p 0, p 1]
  let B_e3 := (B.filter fun p ↦ p 0 = 0).image fun p : Fin 3 → ℝ ↦ ![p 1, p 2]
  have hM0 : ∀ i, 0 ≤ M i := fun i ↦ let ⟨p, hp⟩ := hB_ne
    (by have := typeV_coords' (hB hp); fin_cases i <;> dsimp <;> tauto : 0 ≤ p i).trans
      (Finset.le_sup' (· i) hp)
  have hM1 : ∀ i, M i ≤ 1 := fun i ↦ Finset.sup'_le hB_ne _ fun p hp ↦ by
    have := typeV_coords' (hB hp); fin_cases i <;> dsimp <;> linarith
  let sm : ℝ := 1 / (2 * (m : ℝ) * ((m : ℝ) + 1)); let Cm : ℝ := ((m : ℝ) - 1) / (2 * ((m : ℝ) + 1))
  let opt : ℝ := (-r) ^ 3 + 3 * (-r) ^ 2 + (-r) * (3 * Cm + sm * ((μ : ℝ) - 3))
  by_cases hM_zero : ∃ i₀ : Fin 3, M i₀ = 0
  · obtain ⟨_, hi₀⟩ := hM_zero; have hlt := typeV_missing_corner_lt hμ hrm hB hc hi₀
    exact ⟨hlt.le, fun hge ↦ absurd hge (not_le_of_gt hlt)⟩
  · push Not at hM_zero
    have hM_pos : ∀ i, 0 < M i := fun i ↦ lt_of_le_of_ne (hM0 i) (Ne.symm (hM_zero i))
    choose pM hpMB hpMeq using fun i ↦ Finset.exists_mem_eq_sup' hB_ne (· i)
    have hM_le : ∀ p ∈ B, ∀ i, p i ≤ M i := fun p hp i ↦ Finset.le_sup' (· i) hp
    let δ : Fin 3 → ℝ := fun i ↦ 1 - M i
    have mk1 (k : Fin 3) (c : Fin 3 → ℝ) (hck : c k = 1) (hc_eq : ∀ p ∈ B, p k = 1 → p = c) :
        M k = 1 ↔ c ∈ B := ⟨fun h ↦ hc_eq _ (hpMB k) ((hpMeq k).symm.trans h) ▸ hpMB k,
      fun h ↦ le_antisymm (hM1 k) (hck ▸ Finset.le_sup' (· k) h)⟩
    have hMeq1 : (M 0 = 1 ↔ (![1, 0, 0] : Fin 3 → ℝ) ∈ B) ∧
        (M 1 = 1 ↔ (![0, 1, 0] : Fin 3 → ℝ) ∈ B) ∧ (M 2 = 1 ↔ (![0, 0, 1] : Fin 3 → ℝ) ∈ B) :=
      ⟨mk1 0 ![1, 0, 0] rfl fun p hp h ↦ let t := typeV_coords' (hB hp); fin3_ext' h
        (by dsimp; linarith) (by dsimp; linarith),
       mk1 1 ![0, 1, 0] rfl fun p hp h ↦ let t := typeV_coords' (hB hp); fin3_ext'
        (by dsimp; linarith) h (by dsimp; linarith),
       mk1 2 ![0, 0, 1] rfl fun p hp h ↦ let t := typeV_coords' (hB hp); fin3_ext'
        (by dsimp; linarith) (by dsimp; linarith) h⟩
    have hb1 := typeV_edge_deficit hm hB hM_pos hM_le hpMB hpMeq 1 0 2
      (by decide) (by decide) (by decide)
    have hb2 := typeV_edge_deficit hm hB hM_pos hM_le hpMB hpMeq 2 0 1
      (by decide) (by decide) (by decide)
    have hb3 := typeV_edge_deficit hm hB hM_pos hM_le hpMB hpMeq 0 1 2
      (by decide) (by decide) (by decide)
    dsimp only at hb1 hb2 hb3
    let l1 := decide (M 2 < 1 ∧ pM 2 1 = 0); let rt1 := decide (M 0 < 1 ∧ pM 0 1 = 0)
    let l2 := decide (M 1 < 1 ∧ pM 1 2 = 0); let rt2 := decide (M 0 < 1 ∧ pM 0 2 = 0)
    let l3 := decide (M 2 < 1 ∧ pM 2 0 = 0); let rt3 := decide (M 1 < 1 ∧ pM 1 0 = 0)
    set k₁' := (linearFront2DInterior B_e1).card; set k₂' := (linearFront2DInterior B_e2).card
    set k₃' := (linearFront2DInterior B_e3).card
    let c₁ : ℕ := (if l1 then 1 else 0) + (if rt1 then 1 else 0)
    let c₂ : ℕ := (if l2 then 1 else 0) + (if rt2 then 1 else 0)
    let c₃ : ℕ := (if l3 then 1 else 0) + (if rt3 then 1 else 0)
    let E₀ : Finset (Fin 3 → ℝ) := {![1, 0, 0], ![0, 1, 0], ![0, 0, 1]}; let B_int := B \ (B ∩ E₀)
    let Bi1 := B_int.filter (· 1 = 0); let Bi2 := B_int.filter (· 2 = 0)
    let Bi3 := B_int.filter (· 0 = 0)
    have he1 := typeV_edge_int_bij hB 1 0 2 (by decide) (by decide) (by decide)
    have he2 := typeV_edge_int_bij hB 2 0 1 (by decide) (by decide) (by decide)
    have he3 := typeV_edge_int_bij hB 0 1 2 (by decide) (by decide) (by decide)
    have hBint_eq : B_int = Bi1 ∪ Bi2 ∪ Bi3 := by
      ext p; simp only [Finset.mem_union, Finset.mem_filter, Bi1, Bi2, Bi3]
      refine ⟨fun hp ↦ ?_, by rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h⟩
      rcases (typeV_coords' (hB (Finset.mem_sdiff.mp hp).1)).2.2.2.2 with h | h | h
      · exact Or.inl (Or.inl ⟨hp, h⟩)
      · exact Or.inl (Or.inr ⟨hp, h⟩)
      · exact Or.inr ⟨hp, h⟩
    have h2z {a b : Fin 3} (hab : a ≠ b) {p} (hp : p ∈ B_int) (ha : p a = 0) (hb : p b = 0) :
        False := let ⟨hpB, hpE⟩ := Finset.mem_sdiff.mp hp; hpE (Finset.mem_inter.mpr ⟨hpB,
      fin3_corner_of_two_zero (typeV_coords' (hB hpB)).2.2.2.1 hab ha hb⟩)
    have hd12 : Disjoint Bi1 Bi2 := Finset.disjoint_left.mpr fun _ h1 h2 ↦
      h2z (by decide) (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h1).2
        (Finset.mem_filter.mp h2).2
    have hd123 : Disjoint (Bi1 ∪ Bi2) Bi3 := Finset.disjoint_left.mpr fun _ h12 h3 ↦ by
      rcases Finset.mem_union.mp h12 with h1 | h2 <;>
        [exact h2z (by decide) (Finset.mem_filter.mp h3).1 (Finset.mem_filter.mp h1).2
          (Finset.mem_filter.mp h3).2;
         exact h2z (by decide) (Finset.mem_filter.mp h3).1 (Finset.mem_filter.mp h2).2
          (Finset.mem_filter.mp h3).2]
    have hB_card_split : (B ∩ E₀).card + k₁' + k₂' + k₃' = μ := by
      have hs : B_int.card + (B ∩ E₀).card = μ := by
        simpa [B_int] using (Finset.card_sdiff_add_card_inter B E₀).trans hc
      rw [hBint_eq, Finset.card_union_of_disjoint hd123, Finset.card_union_of_disjoint hd12] at hs
      have h1 : Bi1.card = k₁' := he1.1; have h2 : Bi2.card = k₂' := he2.1
      have h3 : Bi3.card = k₃' := he3.1; omega
    have hBE_eq : (B ∩ E₀).card = (if M 0 = 1 then 1 else 0) + (if M 1 = 1 then 1 else 0) +
        (if M 2 = 1 then 1 else 0) := by
      rw [Finset.inter_comm, ← Finset.filter_mem_eq_inter, Finset.card_filter,
        Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]
      simp only [hMeq1]; omega
    have hBpM := fun i ↦ typeV_coords' (hB (hpMB i))
    have hc0_p := typeV_corner_dich (hM_pos 0) (hM1 0) ((hpMeq 0).symm ▸ (hBpM 0).2.2.2.1) (by
      rcases (hBpM 0).2.2.2.2 with h | h | h <;> [exact Or.inl h; exact Or.inr (Or.inl h);
        exact Or.inr (Or.inr ((hpMeq 0).trans h))])
    have hc1_p := typeV_corner_dich (a := pM 1 2) (b := pM 1 0) (hM_pos 1) (hM1 1)
      (by dsimp [M]; rw [hpMeq 1]; linarith [(hBpM 1).2.2.2.1]) (by
      rcases (hBpM 1).2.2.2.2 with h | h | h <;> [exact Or.inr (Or.inr ((hpMeq 1).trans h));
        exact Or.inl h; exact Or.inr (Or.inl h)])
    have hc2_p := typeV_corner_dich (a := pM 2 0) (b := pM 2 1) (hM_pos 2) (hM1 2)
      (by dsimp [M]; rw [hpMeq 2]; linarith [(hBpM 2).2.2.2.1]) (by
      rcases (hBpM 2).2.2.2.2 with h | h | h <;> [exact Or.inr (Or.inl h);
        exact Or.inr (Or.inr ((hpMeq 2).trans h)); exact Or.inl h])
    have hc_sum : c₁ + c₂ + c₃ + (B ∩ E₀).card = 3 := by
      have h0 := hc0_p.1; have h1 := hc1_p.1; have h2 := hc2_p.1
      rw [hBE_eq]; dsimp only [c₁, c₂, c₃, l1, rt1, l2, rt2, l3, rt3]; omega
    let d₁ := (if l1 then 1 - M 2 else 0) + (if rt1 then 1 - M 0 else 0)
    let d₂ := (if l2 then 1 - M 1 else 0) + (if rt2 then 1 - M 0 else 0)
    let d₃ := (if l3 then 1 - M 2 else 0) + (if rt3 then 1 - M 1 else 0)
    have hδ_sum : d₁ + d₂ + d₃ = δ 0 + δ 1 + δ 2 := by
      have h0 := hc0_p.2; have h1 := hc1_p.2; have h2 := hc2_p.2
      dsimp only [d₁, d₂, d₃, l1, rt1, l2, rt2, l3, rt3, δ]; linarith
    have hk_eq : ((k₁' : ℝ) - c₁) + ((k₂' : ℝ) - c₂) + ((k₃' : ℝ) - c₃) = (μ : ℝ) - 3 := by
      have h1r : ((B ∩ E₀).card : ℝ) + k₁' + k₂' + k₃' = μ := by exact_mod_cast hB_card_split
      have h2r : (c₁ : ℝ) + c₂ + c₃ + (B ∩ E₀).card = 3 := by exact_mod_cast hc_sum
      linarith
    have hdiv_δ : d₁ / (m : ℝ) + d₂ / (m : ℝ) + d₃ / (m : ℝ) = (δ 0 + δ 1 + δ 2) / (m : ℝ) := by
      rw [← add_div, ← add_div, hδ_sum]
    have hsm_sum : sm * ((k₁' : ℝ) - c₁) + sm * ((k₂' : ℝ) - c₂) + sm * ((k₃' : ℝ) - c₃) =
        sm * ((μ : ℝ) - 3) := by rw [← mul_add, ← mul_add, hk_eq]
    have hsum_bd : hvMax B_e1 ![0, 0] + hvMax B_e2 ![0, 0] + hvMax B_e3 ![0, 0] ≤
        (δ 0 + δ 1 + δ 2) / (m : ℝ) + 3 * Cm + sm * ((μ : ℝ) - 3) := by
      linarith [hb1.1, hb2.1, hb3.1, hdiv_δ, hsm_sum]
    have hhv_eq := typeV_hvMax_eq hB_ne hB hr0; dsimp only at hhv_eq
    change hvMax B ![r, r, r] = (-r) ^ 3 + (-r) ^ 2 * (M 0 + M 1 + M 2) +
      (-r) * (hvMax B_e1 ![0, 0] + hvMax B_e2 ![0, 0] + hvMax B_e3 ![0, 0]) at hhv_eq
    have hM_δ : M 0 + M 1 + M 2 = 3 - (δ 0 + δ 1 + δ 2) := by dsimp [δ]; ring
    have hopt_id : (-r) ^ 3 + (-r) ^ 2 * (3 - (δ 0 + δ 1 + δ 2)) +
        (-r) * ((δ 0 + δ 1 + δ 2) / (m : ℝ) + 3 * Cm + sm * ((μ : ℝ) - 3)) =
        opt - (-r) * (-r - 1 / (m : ℝ)) * (δ 0 + δ 1 + δ 2) := by dsimp [opt]; ring
    have hpen : 0 ≤ (-r) * (-r - 1 / (m : ℝ)) * (δ 0 + δ 1 + δ 2) :=
      mul_nonneg (mul_nonneg hr_pos.le (sub_nonneg.mpr hrm))
        (by dsimp [δ]; linarith [hM1 0, hM1 1, hM1 2])
    have hhv_le : hvMax B ![r, r, r] ≤ opt := by
      have hmul := mul_le_mul_of_nonneg_left hsum_bd hr_pos.le; linarith
    refine ⟨hhv_le, fun hge ↦ ?_⟩
    have hc0 : c₁ = 0 ∧ c₂ = 0 ∧ c₃ = 0 := by
      by_contra hne
      have hsum_lt : hvMax B_e1 ![0, 0] + hvMax B_e2 ![0, 0] + hvMax B_e3 ![0, 0] <
          (δ 0 + δ 1 + δ 2) / (m : ℝ) + 3 * Cm + sm * ((μ : ℝ) - 3) := by
        rcases (by omega : 0 < c₁ ∨ 0 < c₂ ∨ 0 < c₃) with h | h | h
        · linarith [hb1.2.2 h, hb2.1, hb3.1, hdiv_δ, hsm_sum]
        · linarith [hb1.1, hb2.2.2 h, hb3.1, hdiv_δ, hsm_sum]
        · linarith [hb1.1, hb2.1, hb3.2.2 h, hdiv_δ, hsm_sum]
      have hmul := mul_lt_mul_of_pos_left hsum_lt hr_pos; linarith
    obtain ⟨hc1, hc2, hc3⟩ := hc0
    have hM_eq1 : M 0 = 1 ∧ M 1 = 1 ∧ M 2 = 1 := by
      have h3 : (B ∩ E₀).card = 3 := by omega
      rw [h3] at hBE_eq; split_ifs at hBE_eq with h0 h1 h2 <;> first | exact ⟨h0, h1, h2⟩ | omega
    have hsum_eq : hvMax B_e1 ![0, 0] + hvMax B_e2 ![0, 0] + hvMax B_e3 ![0, 0] =
        3 * Cm + sm * ((μ : ℝ) - 3) := by
      have heq : hvMax B ![r, r, r] = opt := le_antisymm hhv_le hge
      rw [hhv_eq, hM_eq1.1, hM_eq1.2.1, hM_eq1.2.2] at heq
      exact mul_left_cancel₀ hr_pos.ne' (by dsimp [opt] at heq; linarith)
    have h1b := simp_c0 hc1 hb1.1; have h2b := simp_c0 hc2 hb2.1; have h3b := simp_c0 hc3 hb3.1
    have hsm_k : sm * k₁' + sm * k₂' + sm * k₃' = sm * ((μ : ℝ) - 3) := by
      have hnat : ((k₁' + k₂' + k₃' + 3 : ℕ) : ℝ) = μ := by
        exact_mod_cast (by omega : k₁' + k₂' + k₃' + 3 = μ)
      rw [← mul_add, ← mul_add]; congr 1; push_cast at hnat; linarith
    obtain ⟨hi1, hk1⟩ := (hb1.2.1 hc1).mp (by linarith [h1b, h2b, h3b, hsum_eq, hsm_k])
    obtain ⟨hi2, hk2⟩ := (hb2.2.1 hc2).mp (by linarith [h1b, h2b, h3b, hsum_eq, hsm_k])
    obtain ⟨hi3, hk3⟩ := (hb3.2.1 hc3).mp (by linarith [h1b, h2b, h3b, hsum_eq, hsm_k])
    have hB_sub_opt : B ⊆ typeVOptSet k₁' k₂' k₃' := fun p hp ↦ by
      by_cases hpE : p ∈ B ∩ E₀
      · rcases (by simpa [E₀] using (Finset.mem_inter.mp hpE).2 : p = ![1, 0, 0] ∨
          p = ![0, 1, 0] ∨ p = ![0, 0, 1]) with h | h | h <;> rw [h] <;> simp [mem_typeVOptSet_iff]
      · have hp_int : p ∈ B_int := Finset.mem_sdiff.mpr ⟨hp, hpE⟩
        rw [hBint_eq] at hp_int; rcases Finset.mem_union.mp hp_int with h12 | h3
        · rcases Finset.mem_union.mp h12 with h1 | h2
          · obtain ⟨i, h0, h2⟩ := he1.2 hi1 p h1
            exact mem_typeVOptSet_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, fin3_ext'
              h0 (Finset.mem_filter.mp h1).2 h2⟩))))
          · obtain ⟨i, h0, h1⟩ := he2.2 hi2 p h2
            exact mem_typeVOptSet_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, fin3_ext'
              h0 h1 (Finset.mem_filter.mp h2).2⟩)))))
        · obtain ⟨i, h1, h2⟩ := he3.2 hi3 p h3
          exact mem_typeVOptSet_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨i, fin3_ext'
            (Finset.mem_filter.mp h3).2 h1 h2⟩)))))
    refine ⟨hMeq1.1.mp hM_eq1.1, hMeq1.2.1.mp hM_eq1.2.1, hMeq1.2.2.mp hM_eq1.2.2,
      k₁', k₂', k₃', by omega, hk1, hk2, hk3, Finset.eq_of_subset_of_card_le hB_sub_opt ?_⟩
    rw [hc, (typeVOptSet_subset_and_card k₁' k₂' k₃').2]; omega

private lemma typeVOptSet_balanced_hv {μ k₁ k₂ k₃ : ℕ} (hμ : 4 ≤ μ)
    (hsum : k₁ + k₂ + k₃ + 3 = μ) (hk1 : k₁ = μ / 3 - 1 ∨ k₁ = μ / 3)
    (hk2 : k₂ = μ / 3 - 1 ∨ k₂ = μ / 3) (hk3 : k₃ = μ / 3 - 1 ∨ k₃ = μ / 3)
    {r : ℝ} (hr0 : r ≤ 0) :
    let m : ℕ := μ / 3
    hvMax (typeVOptSet k₁ k₂ k₃) ![r, r, r] = (-r) ^ 3 + 3 * (-r) ^ 2 +
      (-r) * (3 * (((m : ℝ) - 1) / (2 * ((m : ℝ) + 1))) +
        1 / (2 * (m : ℝ) * ((m : ℝ) + 1)) * ((μ : ℝ) - 3)) := by
  dsimp only; set m : ℕ := μ / 3; have hm : 1 ≤ m := by omega
  rw [(typeVOptSet_props k₁ k₂ k₃).2.2.2.2.2.2 hr0, (g2D_tangent_bound hm k₁).2.mpr hk1,
    (g2D_tangent_bound hm k₂).2.mpr hk2, (g2D_tangent_bound hm k₃).2.mpr hk3]
  have hsum_r : (k₁ : ℝ) + k₂ + k₃ = (μ : ℝ) - 3 := by
    have : ((k₁ + k₂ + k₃ : ℕ) : ℝ) = ((μ - 3 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : k₁ + k₂ + k₃ = μ - 3)
    rw [Nat.cast_sub (by omega : 3 ≤ μ)] at this; push_cast at this; linarith
  rw [← hsum_r]; ring

/-- Canonical balanced interior count on edge 1 (`f₂ = 0`) of `typeVParetoFront` for `μ ≥ 4`. -/
@[expose] def typeVBalK₁ (μ : ℕ) : ℕ := (μ - 3) / 3 + if 0 < (μ - 3) % 3 then 1 else 0

/-- Canonical balanced interior count on edge 2 (`f₃ = 0`) of `typeVParetoFront` for `μ ≥ 4`. -/
@[expose] def typeVBalK₂ (μ : ℕ) : ℕ := (μ - 3) / 3 + if 1 < (μ - 3) % 3 then 1 else 0

/-- Canonical balanced interior count on edge 3 (`f₁ = 0`) of `typeVParetoFront` for `μ ≥ 4`. -/
@[expose] def typeVBalK₃ (μ : ℕ) : ℕ := (μ - 3) / 3

private lemma typeVBalK_props {μ : ℕ} (hμ : 3 < μ) :
    typeVBalK₁ μ + typeVBalK₂ μ + typeVBalK₃ μ + 3 = μ ∧
      (typeVBalK₁ μ = μ / 3 - 1 ∨ typeVBalK₁ μ = μ / 3) ∧
      (typeVBalK₂ μ = μ / 3 - 1 ∨ typeVBalK₂ μ = μ / 3) ∧
      (typeVBalK₃ μ = μ / 3 - 1 ∨ typeVBalK₃ μ = μ / 3) := by
  dsimp [typeVBalK₁, typeVBalK₂, typeVBalK₃]; have := Nat.mod_lt (μ - 3) (by decide : 0 < 3)
  have := Nat.div_add_mod (μ - 3) 3; have := Nat.div_add_mod μ 3
  have := Nat.mod_lt μ (by decide : 0 < 3)
  split_ifs <;> exact ⟨by omega, by omega, by omega, by omega⟩

/-- Type V Theorem 5.1 (`(μ mod 3) = 0`, `journal_version.tex:454-460`). -/
theorem theorem_5_1_mod3_zero {μ : ℕ} (hμ : 3 < μ) (hmod : μ % 3 = 0) {r : ℝ}
    (hr : r ≤ -3 / (μ : ℝ)) :
    let k := μ / 3 - 1; let A := typeVOptSet k k k
    IsHvOptimal typeVParetoFront ![r, r, r] μ A ∧
      (![1, 0, 0] : Fin 3 → ℝ) ∈ A ∧ (![0, 1, 0] : Fin 3 → ℝ) ∈ A ∧
      (![0, 0, 1] : Fin 3 → ℝ) ∈ A ∧ (A.filter fun p ↦ p 1 = 0).card = μ / 3 + 1 ∧
      (A.filter fun p ↦ p 2 = 0).card = μ / 3 + 1 ∧
      (A.filter fun p ↦ p 0 = 0).card = μ / 3 + 1 ∧
      ∀ B : Finset (Fin 3 → ℝ), (B : Set (Fin 3 → ℝ)) ⊆ typeVParetoFront → B.card = μ →
        hvMax A ![r, r, r] ≤ hvMax B ![r, r, r] → B = A := by
  dsimp only; set m : ℕ := μ / 3; set k : ℕ := m - 1; set A := typeVOptSet k k k
  have hm : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hrm : r ≤ -1 / (m : ℝ) := by
    rw [show (μ : ℝ) = 3 * m by exact_mod_cast (by omega : μ = 3 * m)] at hr
    linarith [show (-3 : ℝ) / (3 * (m : ℝ)) = -1 / (m : ℝ) by field_simp [hm_pos.ne']]
  have hr0 : r ≤ 0 := hrm.trans (div_nonpos_of_nonpos_of_nonneg (by norm_num) hm_pos.le)
  have hA_sc := typeVOptSet_subset_and_card k k k
  have hA_props := typeVOptSet_props k k k; dsimp only at hA_props
  have hA_hv := typeVOptSet_balanced_hv hμ (by omega) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) hr0
  refine ⟨⟨hA_sc.1, by rw [hA_sc.2]; omega, fun B hB hc ↦
      hA_hv ▸ (typeV_opt_char hμ hrm hB hc).1⟩, hA_props.1, hA_props.2.1, hA_props.2.2.1,
    by rw [hA_props.2.2.2.1]; omega, by rw [hA_props.2.2.2.2.1]; omega,
    by rw [hA_props.2.2.2.2.2.1]; omega, fun B hB hc hle ↦ ?_⟩
  obtain ⟨_, _, _, k₁, k₂, k₃, hsum, hk1, hk2, hk3, hBeq⟩ :=
    (typeV_opt_char hμ hrm hB hc).2 (hA_hv ▸ hle)
  rw [hBeq, show k₁ = k by omega, show k₂ = k by omega, show k₃ = k by omega]

/-- Type V Theorem 5.1 (`(μ mod 3) ≠ 0`, `journal_version.tex:454-460`). -/
theorem theorem_5_1_mod3_nonzero {μ : ℕ} (hμ : 3 < μ) (hmod : μ % 3 ≠ 0) {r : ℝ}
    (hr : r ≤ -1 / (Nat.floor ((μ : ℝ) / 3) : ℝ)) :
    let A := typeVOptSet (typeVBalK₁ μ) (typeVBalK₂ μ) (typeVBalK₃ μ)
    IsHvOptimal typeVParetoFront ![r, r, r] μ A ∧ (![1, 0, 0] : Fin 3 → ℝ) ∈ A ∧
      (![0, 1, 0] : Fin 3 → ℝ) ∈ A ∧ (![0, 0, 1] : Fin 3 → ℝ) ∈ A ∧
      ∀ B : Finset (Fin 3 → ℝ), (B : Set (Fin 3 → ℝ)) ⊆ typeVParetoFront → B.card = μ →
        hvMax A ![r, r, r] ≤ hvMax B ![r, r, r] →
        (![1, 0, 0] : Fin 3 → ℝ) ∈ B ∧ (![0, 1, 0] : Fin 3 → ℝ) ∈ B ∧
        (![0, 0, 1] : Fin 3 → ℝ) ∈ B ∧
        ∃ k₁ k₂ k₃ : ℕ, k₁ + k₂ + k₃ + 3 = μ ∧ B = typeVOptSet k₁ k₂ k₃ ∧
          (B.filter fun p ↦ p 1 = 0).card = k₁ + 2 ∧ (B.filter fun p ↦ p 2 = 0).card = k₂ + 2 ∧
          (B.filter fun p ↦ p 0 = 0).card = k₃ + 2 ∧
          max (max k₁ k₂) k₃ - min (min k₁ k₂) k₃ = 1 ∧
          ((k₁ = k₂ ∧ k₁ ≠ k₃) ∨ (k₁ = k₃ ∧ k₁ ≠ k₂) ∨ (k₂ = k₃ ∧ k₂ ≠ k₁)) := by
  dsimp only; set m : ℕ := μ / 3; have hm : 1 ≤ m := by omega
  have hfl : Nat.floor ((μ : ℝ) / 3) = m := by
    rw [Nat.floor_eq_iff (by positivity)]
    have := Nat.div_add_mod μ 3; have := Nat.mod_lt μ (by decide : 0 < 3)
    exact ⟨(le_div_iff₀ (by norm_num)).mpr (by exact_mod_cast (by omega : m * 3 ≤ μ)),
      (div_lt_iff₀ (by norm_num)).mpr (by exact_mod_cast (by omega : μ < (m + 1) * 3))⟩
  have hrm : r ≤ -1 / (m : ℝ) := by rwa [hfl] at hr
  have hr0 : r ≤ 0 := hrm.trans (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))
  set A := typeVOptSet (typeVBalK₁ μ) (typeVBalK₂ μ) (typeVBalK₃ μ)
  have hA_sc := typeVOptSet_subset_and_card (typeVBalK₁ μ) (typeVBalK₂ μ) (typeVBalK₃ μ)
  have hA_props := typeVOptSet_props (typeVBalK₁ μ) (typeVBalK₂ μ) (typeVBalK₃ μ)
  dsimp only at hA_props; obtain ⟨hksum, hk1b, hk2b, hk3b⟩ := typeVBalK_props hμ
  have hA_hv := typeVOptSet_balanced_hv hμ hksum hk1b hk2b hk3b hr0
  refine ⟨⟨hA_sc.1, by rw [hA_sc.2, hksum], fun B hB hc ↦
      hA_hv ▸ (typeV_opt_char hμ hrm hB hc).1⟩,
    hA_props.1, hA_props.2.1, hA_props.2.2.1, fun B hB hc hle ↦ ?_⟩
  obtain ⟨e1, e2, e3, k₁, k₂, k₃, hsum, hk1, hk2, hk3, rfl⟩ :=
    (typeV_opt_char hμ hrm hB hc).2 (hA_hv ▸ hle)
  have hBp := typeVOptSet_props k₁ k₂ k₃; dsimp only at hBp
  have := Nat.div_add_mod μ 3; have := Nat.mod_lt μ (by decide : 0 < 3)
  have hbal : max (max k₁ k₂) k₃ - min (min k₁ k₂) k₃ = 1 ∧
      ((k₁ = k₂ ∧ k₁ ≠ k₃) ∨ (k₁ = k₃ ∧ k₁ ≠ k₂) ∨ (k₂ = k₃ ∧ k₂ ≠ k₁)) := by
    rcases hk1 with rfl | rfl <;> rcases hk2 with rfl | rfl <;> rcases hk3 with rfl | rfl <;>
      exact ⟨by omega, by omega⟩
  exact ⟨e1, e2, e3, k₁, k₂, k₃, hsum, rfl, hBp.2.2.2.1, hBp.2.2.2.2.1,
    hBp.2.2.2.2.2.1, hbal.1, hbal.2⟩

/-- Erratum counterexample for `journal_version.tex:456` (`arXiv:2104.09736v1`), which writes
`"Type III Pareto front"` in Theorem 5.1 instead of `"Type V Pareto front"`. -/
theorem erratum_theorem5_1_typeIII_typo :
    ¬ ((typeVOptSet 1 1 1 : Finset (Fin 3 → ℝ)) : Set (Fin 3 → ℝ)) ⊆ typeIIIParetoFront ∧
      (∀ p ∈ typeIIIParetoFront, p 0 = 0 → p = ![0, 1, 0] ∨ p = ![0, 0, 1]) ∧
      (∀ p ∈ typeIIIParetoFront, ¬ (p 0 = 0 ∧ 0 < p 1 ∧ 0 < p 2)) ∧
      (∀ μ : ℕ, 5 ≤ μ → ∀ A : Finset (Fin 3 → ℝ),
        (A : Set (Fin 3 → ℝ)) ⊆ typeIIIParetoFront → A.card = μ →
        ¬ ((A.filter fun p ↦ p 1 = 0).card = (A.filter fun p ↦ p 0 = 0).card ∧
          (A.filter fun p ↦ p 2 = 0).card = (A.filter fun p ↦ p 0 = 0).card)) := by
  have h012 : ∀ p ∈ typeIIIParetoFront, p 0 = 0 → p = ![0, 1, 0] ∨ p = ![0, 0, 1] :=
    fun p hp h0 ↦ by
      rcases mem_typeIIIParetoFront_iff.mp hp with h | h
      · exact Or.inr (fin3_ext' h0 h.2.2.1 (by dsimp; linarith))
      · exact Or.inl (fin3_ext' h0 (by dsimp; linarith) h.2.2.1)
  refine ⟨fun hsub ↦ ?_, h012, fun p hp ⟨h0, h1, h2⟩ ↦ ?_, fun μ hμ A hA hc ⟨he1, he2⟩ ↦ ?_⟩
  · have hmem : (![0, 1 / 2, 1 / 2] : Fin 3 → ℝ) ∈ typeVOptSet 1 1 1 :=
      mem_typeVOptSet_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨0, by norm_num⟩)))))
    rcases mem_typeIIIParetoFront_iff.mp (hsub hmem) with h | h <;> dsimp at h <;> linarith
  · rcases h012 p hp h0 with rfl | rfl <;> dsimp at h1 h2 <;> linarith
  · classical
    have hle0 : (A.filter fun p ↦ p 0 = 0).card ≤ 2 := (Finset.card_le_card
      (t := ({![0, 1, 0], ![0, 0, 1]} : Finset (Fin 3 → ℝ))) fun p hp ↦ by
        obtain ⟨hpA, hp0⟩ := Finset.mem_filter.mp hp
        rcases h012 p (hA hpA) hp0 with rfl | rfl <;> simp).trans Finset.card_le_two
    have hunion : A = (A.filter fun p ↦ p 1 = 0) ∪ (A.filter fun p ↦ p 2 = 0) := by
      ext p; simp only [Finset.mem_union, Finset.mem_filter]
      refine ⟨fun hp ↦ ?_, by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h⟩
      rcases mem_typeIIIParetoFront_iff.mp (hA hp) with h | h
      · exact Or.inl ⟨hp, h.2.2.1⟩
      · exact Or.inr ⟨hp, h.2.2.1⟩
    have hle_sum : A.card ≤ (A.filter fun p ↦ p 1 = 0).card + (A.filter fun p ↦ p 2 = 0).card := by
      conv_lhs => rw [hunion]
      exact Finset.card_union_le _ _
    omega

end TypeVOptimal

end Papers.arxiv_2104_09736
