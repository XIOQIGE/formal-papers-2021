module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Majid Farhadi, Alejandro Toriello, Prasad
   Tetali, "The Traveling Firefighter Problem", arXiv:2107.10454,
   https://arxiv.org/abs/2107.10454. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_10454.EuclideanGeometry

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unbounded $L_\infty$-TSP vs. $L_2$-TSP Ratio on the Euclidean Circle (`main.tex:347`)

This module formalizes the Section 1 Euclidean circle construction (`main.tex:347`): placing
`N - 2` fires at equally spaced locations `e^{2π k i / N}` (`k = 1, ..., N - 2`) and `m = N^3`
distinct fires tightly clustered near `e^{2π (N - 3/2) i / N}` starting from `(1, 0) = e^{0 i}`,
every `L_∞`-optimal (path-TSP) route must traverse the circle counterclockwise and visit all `m`
clustered fires last at delay `≥ 3`, whereas the clockwise route visits them at delay `O(1 / N)`.
Consequently, the relative performance `lpCost 2 σ / optLp 2 s` of an `L_∞`-optimal route is
unbounded (`circle_linf_vs_l2_unbounded`).
-/

public section

namespace Papers.arxiv_2107_10454

open scoped BigOperators ENNReal

section CircleExample

/-- Point `(cos θ, sin θ)` on the unit circle in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def circlePt (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  mkPt (Real.cos θ) (Real.sin θ)

/-- Exact Euclidean chord-length formula for points on the unit circle. -/
theorem dist_circlePt (θ₁ θ₂ : ℝ) :
    dist (circlePt θ₁) (circlePt θ₂) = 2 * |Real.sin ((θ₁ - θ₂) / 2)| := by
  rw [dist_eq_sqrt]
  simp only [circlePt, ptX_mkPt, ptY_mkPt]
  have htrig : (Real.cos θ₁ - Real.cos θ₂) ^ 2 + (Real.sin θ₁ - Real.sin θ₂) ^ 2 =
      (2 * Real.sin ((θ₁ - θ₂) / 2)) ^ 2 := by
    have h1 := Real.sin_sq_add_cos_sq θ₁
    have h2 := Real.sin_sq_add_cos_sq θ₂
    have hsub := Real.cos_sub θ₁ θ₂
    have hhalf : Real.cos (θ₁ - θ₂) = 1 - 2 * Real.sin ((θ₁ - θ₂) / 2) ^ 2 := by
      have hc := Real.cos_two_mul ((θ₁ - θ₂) / 2)
      have hsc := Real.sin_sq_add_cos_sq ((θ₁ - θ₂) / 2)
      have h2x : 2 * ((θ₁ - θ₂) / 2) = θ₁ - θ₂ := by ring
      rw [h2x] at hc; linarith
    nlinarith
  rw [htrig, Real.sqrt_sq_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]

/-- Chord length is bounded below by `2 * sin (δ / 2)` whenever `δ ≤ |θ₁ - θ₂| ≤ 2π - δ`. -/
private theorem dist_circlePt_ge_of_gap {θ₁ θ₂ δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδpi : δ ≤ Real.pi)
    (hlo : δ ≤ |θ₁ - θ₂|) (hhi : |θ₁ - θ₂| ≤ 2 * Real.pi - δ) :
    2 * Real.sin (δ / 2) ≤ dist (circlePt θ₁) (circlePt θ₂) := by
  rw [dist_circlePt]
  have habs_sin : |Real.sin ((θ₁ - θ₂) / 2)| = Real.sin (|θ₁ - θ₂| / 2) := by
    by_cases h : 0 ≤ θ₁ - θ₂
    · rw [abs_of_nonneg h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi
        (by linarith) (by linarith [abs_of_nonneg h]))]
    · push Not at h
      rw [abs_of_neg h]
      have hneg : (θ₁ - θ₂) / 2 = -(-(θ₁ - θ₂) / 2) := by ring
      rw [hneg, Real.sin_neg, abs_neg, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi
        (by linarith) (by linarith [abs_of_neg h]))]
  rw [habs_sin]
  by_cases hmid : |θ₁ - θ₂| ≤ Real.pi
  · exact mul_le_mul_of_nonneg_left
      (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith))
      (by norm_num)
  · push Not at hmid
    have hsym : Real.sin (|θ₁ - θ₂| / 2) = Real.sin (Real.pi - |θ₁ - θ₂| / 2) :=
      (Real.sin_pi_sub _).symm
    rw [hsym]
    exact mul_le_mul_of_nonneg_left
      (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith))
      (by norm_num)

private theorem dist_circlePt_le {θ₁ θ₂ : ℝ} :
    dist (circlePt θ₁) (circlePt θ₂) ≤ |θ₁ - θ₂| := by
  rw [dist_circlePt]
  have h := Real.abs_sin_le_abs (x := (θ₁ - θ₂) / 2)
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h
  linarith

private theorem circlePt_injOn : Set.InjOn circlePt (Set.Ico 0 (2 * Real.pi)) := by
  intro θ₁ h₁ θ₂ h₂ hEq
  have hd : dist (circlePt θ₁) (circlePt θ₂) = 0 := by rw [hEq, dist_self]
  rw [dist_circlePt] at hd
  have hsin : Real.sin ((θ₁ - θ₂) / 2) = 0 := by
    have : |Real.sin ((θ₁ - θ₂) / 2)| = 0 := by linarith
    exact abs_eq_zero.mp this
  by_contra hne
  have habs_lt : |θ₁ - θ₂| < 2 * Real.pi := by
    rw [abs_lt]; constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]
  by_cases h : 0 < θ₁ - θ₂
  · have hpos' : 0 < Real.sin ((θ₁ - θ₂) / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [abs_of_pos h])
    linarith
  · have hneg : θ₁ - θ₂ < 0 := lt_of_le_of_ne (not_lt.mp h) (sub_ne_zero.mpr hne)
    have hpos' : 0 < Real.sin ((θ₂ - θ₁) / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [abs_of_neg hneg])
    have hsin' : Real.sin ((θ₂ - θ₁) / 2) = -Real.sin ((θ₁ - θ₂) / 2) := by
      rw [show (θ₂ - θ₁) / 2 = -((θ₁ - θ₂) / 2) by ring, Real.sin_neg]
    linarith

/-- Helper: in any duplicate-free list `L` containing `b` strictly between its head and last
elements, `walkLen L` pays at least `(|L| - 3) * r₀ + dNear + dFar`. -/
private theorem walkLen_nonlast_cluster_ge {X : Type*} [PseudoMetricSpace X]
    {aLast b : X} {r₀ dNear dFar : ℝ} (hba : b ≠ aLast) (hnear_le : dNear ≤ r₀)
    (hfar_ge : r₀ ≤ dFar) :
    ∀ (L : List X),
      L.Nodup → b ∈ L → L.getLast? ≠ some b → L.head? ≠ some b →
      (∀ u v, u ∈ L → v ∈ L → u ≠ v →
        (u = b ∨ v = b → (u = aLast ∨ v = aLast → dNear ≤ dist u v) ∧
          (u ≠ aLast ∧ v ≠ aLast → dFar ≤ dist u v)) ∧
        (u ≠ b ∧ v ≠ b → r₀ ≤ dist u v)) →
      ((L.length - 3 : ℕ) : ℝ) * r₀ + dNear + dFar ≤ walkLen L := by
  intro L hnd hb hnotLast hnotHead hdist
  obtain ⟨pre, post, rfl⟩ := List.append_of_mem hb
  have hpre_ne : pre ≠ [] := fun h ↦ by subst h; simp at hnotHead
  have hpost_ne : post ≠ [] := fun h ↦ by subst h; simp at hnotLast
  set u := pre.getLast hpre_ne
  set v := post.head hpost_ne
  have hnd_split := List.nodup_append.mp hnd
  have hnd_b : b ∉ post ∧ post.Nodup := List.nodup_cons.mp hnd_split.2.1
  have hu_mem : u ∈ pre := List.getLast_mem hpre_ne
  have hv_mem : v ∈ post := List.head_mem hpost_ne
  have huv_ne : u ≠ v := hnd_split.2.2 u hu_mem v (List.mem_cons_of_mem _ hv_mem)
  have hub_ne : u ≠ b := hnd_split.2.2 u hu_mem b List.mem_cons_self
  have hvb_ne : v ≠ b := fun h ↦ hnd_b.1 (h ▸ hv_mem)
  have hlen_split : walkLen (pre ++ b :: post) =
      walkLen pre + dist u b + dist b v + walkLen post := by
    have hpre_sp : pre = pre.dropLast ++ [u] := (List.dropLast_append_getLast hpre_ne).symm
    cases hpost_eq : post with
    | nil => exact absurd hpost_eq hpost_ne
    | cons v' tl =>
      have hv_eq : v = v' := by simp [v, hpost_eq]
      subst hv_eq
      conv_lhs => rw [hpre_sp, List.append_assoc]
      simp only [List.singleton_append]
      rw [walkLen_append_cons, ← hpre_sp, walkLen_cons_cons, walkLen_cons_cons]
      ring
  have hlen_ge : ∀ (M : List X), M.Nodup → (∀ x ∈ M, x ∈ pre ++ b :: post ∧ x ≠ b) →
      ((M.length - 1 : ℕ) : ℝ) * r₀ ≤ walkLen M := by
    intro M; induction M with
    | nil => intro _ _; simp
    | cons x tl ih =>
      intro hM_nd hM_sub
      cases tl with
      | nil => simp
      | cons y tl' =>
        simp only [walkLen_cons_cons, List.length_cons, Nat.add_sub_cancel]
        have hxy_ne : x ≠ y := fun h ↦ (List.nodup_cons.mp hM_nd).1 (h ▸ List.mem_cons_self)
        have hx := hM_sub x List.mem_cons_self
        have hy := hM_sub y (List.mem_cons_of_mem _ List.mem_cons_self)
        have hdxy : r₀ ≤ dist x y := (hdist x y hx.1 hy.1 hxy_ne).2 ⟨hx.2, hy.2⟩
        have hih := ih (List.nodup_cons.mp hM_nd).2 fun z hz ↦
          hM_sub z (List.mem_cons_of_mem _ hz)
        simp only [List.length_cons, Nat.add_sub_cancel] at hih
        push_cast; linarith
  have hpre_ge := hlen_ge pre hnd_split.1 fun x hx ↦
    ⟨List.mem_append_left _ hx, hnd_split.2.2 x hx b List.mem_cons_self⟩
  have hpost_ge := hlen_ge post hnd_b.2 fun x hx ↦
    ⟨List.mem_append_right _ (List.mem_cons_of_mem _ hx), fun h ↦ hnd_b.1 (h ▸ hx)⟩
  have hsum_uv : dNear + dFar ≤ dist u b + dist b v := by
    have hdu := (hdist u b (List.mem_append_left _ hu_mem)
      (List.mem_append_right _ List.mem_cons_self) hub_ne).1 (Or.inr rfl)
    have hdv := (hdist b v (List.mem_append_right _ List.mem_cons_self)
      (List.mem_append_right _ (List.mem_cons_of_mem _ hv_mem)) hvb_ne.symm).1 (Or.inl rfl)
    by_cases hua : u = aLast
    · have hva : v ≠ aLast := fun h ↦ huv_ne (hua.trans h.symm)
      have h1 : dNear ≤ dist u b := hdu.1 (Or.inl hua)
      have h2 : dFar ≤ dist b v := hdv.2 ⟨hba, hva⟩
      linarith
    · by_cases hva : v = aLast
      · have h1 : dFar ≤ dist u b := hdu.2 ⟨hua, hba⟩
        have h2 : dNear ≤ dist b v := hdv.1 (Or.inr hva)
        linarith
      · have h1 : dFar ≤ dist u b := hdu.2 ⟨hua, hba⟩
        have h2 : dFar ≤ dist b v := hdv.2 ⟨hba, hva⟩
        linarith
  have hlen_nat : (pre ++ b :: post).length - 3 = (pre.length - 1) + (post.length - 1) := by
    have := List.length_pos_of_ne_nil hpre_ne
    have := List.length_pos_of_ne_nil hpost_ne
    simp; omega
  rw [hlen_split, hlen_nat, Nat.cast_add, add_mul]
  linarith

/-! ### Parameterized Circle Instance `CircleInst N` -/

private noncomputable def circleU (N : ℕ) : ℝ := Real.pi / (N : ℝ)

private noncomputable def circleθA (N : ℕ) (k : Fin (N - 1)) : ℝ :=
  2 * (k.val : ℝ) * circleU N

private noncomputable def circleθB (N : ℕ) (j : Fin (N ^ 3)) : ℝ :=
  2 * ((N : ℝ) - 3 / 2 + (j.val : ℝ) / (64 * ((N ^ 3 : ℕ) : ℝ))) * circleU N

private noncomputable def circlePtA (N : ℕ) (k : Fin (N - 1)) : EuclideanSpace ℝ (Fin 2) :=
  circlePt (circleθA N k)

private noncomputable def circlePtB (N : ℕ) (j : Fin (N ^ 3)) : EuclideanSpace ℝ (Fin 2) :=
  circlePt (circleθB N j)

private noncomputable def circleSet (N : ℕ) : Finset (EuclideanSpace ℝ (Fin 2)) :=
  Finset.univ.image (circlePtA N) ∪ Finset.univ.image (circlePtB N)

private theorem circleU_pos {N : ℕ} (hN : 32 ≤ N) : 0 < circleU N := by
  unfold circleU; positivity

private theorem circleU_le {N : ℕ} (hN : 32 ≤ N) : circleU N ≤ Real.pi / 32 := by
  unfold circleU
  exact div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by exact_mod_cast hN)

private theorem circleθA_mem {N : ℕ} (hN : 32 ≤ N) (k : Fin (N - 1)) :
    circleθA N k ∈ Set.Ico 0 (2 * Real.pi) := by
  have hu := circleU_pos hN
  refine ⟨by unfold circleθA; positivity, ?_⟩
  unfold circleθA circleU
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hk : (k.val : ℝ) < (N : ℝ) := by exact_mod_cast (show k.val < N by omega)
  have hdiv : (k.val : ℝ) / (N : ℝ) < 1 := (div_lt_one hNpos).mpr hk
  have hEq : 2 * (k.val : ℝ) * (Real.pi / (N : ℝ)) = 2 * Real.pi * ((k.val : ℝ) / (N : ℝ)) := by
    ring
  rw [hEq]; nlinarith [Real.pi_pos]

private theorem circleθB_mem {N : ℕ} (hN : 32 ≤ N) (j : Fin (N ^ 3)) :
    circleθB N j ∈ Set.Ico 0 (2 * Real.pi) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hmpos : (0 : ℝ) < ((N ^ 3 : ℕ) : ℝ) := by positivity
  have hj_lt : (j.val : ℝ) < ((N ^ 3 : ℕ) : ℝ) := by exact_mod_cast j.isLt
  have hfrac_lt : (j.val : ℝ) / (64 * ((N ^ 3 : ℕ) : ℝ)) < 1 / 64 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hN_ge : (32 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hpos_val : 0 ≤ (N : ℝ) - 3 / 2 + (j.val : ℝ) / (64 * ((N ^ 3 : ℕ) : ℝ)) := by
    have : 0 ≤ (j.val : ℝ) / (64 * ((N ^ 3 : ℕ) : ℝ)) := by positivity
    linarith
  refine ⟨by unfold circleθB; have := circleU_pos hN; positivity, ?_⟩
  unfold circleθB circleU
  have hdiv : ((N : ℝ) - 3 / 2 + (j.val : ℝ) / (64 * ((N ^ 3 : ℕ) : ℝ))) / (N : ℝ) < 1 :=
    (div_lt_one hNpos).mpr (by linarith)
  have hEq : 2 * ((N : ℝ) - 3 / 2 + (j.val : ℝ) / (64 * ((N ^ 3 : ℕ) : ℝ))) *
      (Real.pi / (N : ℝ)) =
      2 * Real.pi * (((N : ℝ) - 3 / 2 + (j.val : ℝ) / (64 * ((N ^ 3 : ℕ) : ℝ))) / (N : ℝ)) := by
    ring
  rw [hEq]; nlinarith [Real.pi_pos]

private theorem circleθA_lt_θB {N : ℕ} (hN : 32 ≤ N) (k : Fin (N - 1)) (j : Fin (N ^ 3)) :
    circleθA N k < circleθB N j := by
  have hu := circleU_pos hN
  have hk : (k.val : ℝ) ≤ (N : ℝ) - 2 := by
    have : (k.val : ℝ) + 2 ≤ (N : ℝ) := by exact_mod_cast (show k.val + 2 ≤ N by omega)
    linarith
  have hj : 0 ≤ (j.val : ℝ) / (64 * ((N ^ 3 : ℕ) : ℝ)) := by positivity
  unfold circleθA circleθB; nlinarith

private theorem circlePtA_inj {N : ℕ} (hN : 32 ≤ N) : Function.Injective (circlePtA N) := by
  intro k₁ k₂ h
  have hEq := circlePt_injOn (circleθA_mem hN k₁) (circleθA_mem hN k₂) h
  unfold circleθA at hEq
  have hu := circleU_pos hN
  have : (k₁.val : ℝ) = (k₂.val : ℝ) := by nlinarith
  exact Fin.ext (by exact_mod_cast this)

private theorem circlePtB_inj {N : ℕ} (hN : 32 ≤ N) : Function.Injective (circlePtB N) := by
  intro j₁ j₂ h
  have hEq := circlePt_injOn (circleθB_mem hN j₁) (circleθB_mem hN j₂) h
  unfold circleθB at hEq
  have hu := circleU_pos hN
  have hmpos : (0 : ℝ) < ((N ^ 3 : ℕ) : ℝ) := by positivity
  have hfrac : (j₁.val : ℝ) / (64 * ((N ^ 3 : ℕ) : ℝ)) =
      (j₂.val : ℝ) / (64 * ((N ^ 3 : ℕ) : ℝ)) := by nlinarith
  have hval : (j₁.val : ℝ) = (j₂.val : ℝ) := by
    have := congrArg (· * (64 * ((N ^ 3 : ℕ) : ℝ))) hfrac
    field_simp at this; linarith
  exact Fin.ext (by exact_mod_cast hval)

private theorem circlePtAB_disj {N : ℕ} (hN : 32 ≤ N) (k : Fin (N - 1)) (j : Fin (N ^ 3)) :
    circlePtA N k ≠ circlePtB N j := fun h ↦ by
  have hEq := circlePt_injOn (circleθA_mem hN k) (circleθB_mem hN j) h
  linarith [circleθA_lt_θB hN k j]

private noncomputable def circleVA {N : ℕ} (k : Fin (N - 1)) : ↥(circleSet N) :=
  ⟨circlePtA N k, Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))⟩

private noncomputable def circleVB {N : ℕ} (j : Fin (N ^ 3)) : ↥(circleSet N) :=
  ⟨circlePtB N j, Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))⟩

private noncomputable def circleStart {N : ℕ} (hN : 32 ≤ N) : ↥(circleSet N) :=
  circleVA ⟨0, by omega⟩

private theorem card_circleSet {N : ℕ} (hN : 32 ≤ N) :
    Fintype.card ↥(circleSet N) = (N - 1) + N ^ 3 := by
  unfold circleSet
  rw [Fintype.card_coe, Finset.card_union_of_disjoint,
    Finset.card_image_of_injective _ (circlePtA_inj hN),
    Finset.card_image_of_injective _ (circlePtB_inj hN),
    Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin]
  rw [Finset.disjoint_left]
  intro x hxA hxB
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hxA
  obtain ⟨j, _, hEq⟩ := Finset.mem_image.mp hxB
  exact circlePtAB_disj hN k j hEq.symm

/-- Counterclockwise route: `a_0, a_1, ..., a_{N-2}, b_0, ..., b_{m-1}`. -/
private noncomputable def circleCCW {N : ℕ} (hN : 32 ≤ N) : Route ↥(circleSet N) (circleStart hN) :=
  let L : List ↥(circleSet N) :=
    (List.finRange (N - 1)).map circleVA ++ (List.finRange (N ^ 3)).map circleVB
  have hnd : L.Nodup := by
    refine List.nodup_append.mpr ⟨(List.nodup_finRange _).map (fun a b h ↦
        circlePtA_inj hN (congrArg Subtype.val h)),
      (List.nodup_finRange _).map (fun a b h ↦ circlePtB_inj hN (congrArg Subtype.val h)), ?_⟩
    intro x hx y hy hxy
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hy
    exact circlePtAB_disj hN k j (congrArg Subtype.val hxy)
  have hcov : ∀ v : ↥(circleSet N), v ∈ L := fun ⟨x, hx⟩ ↦ by
    rcases Finset.mem_union.mp hx with hxA | hxB
    · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hxA
      exact List.mem_append_left _ (List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩)
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hxB
      exact List.mem_append_right _ (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩)
  have hhd : L.head? = some (circleStart hN) := by
    have hne : (List.finRange (N - 1)).map circleVA ≠ [] := by
      intro h; have := congrArg List.length h; simp at this; omega
    dsimp only [L]
    rw [List.head?_append_of_ne_nil _ hne, List.head?_eq_some_head hne, List.head_eq_getElem]
    simp [List.getElem_finRange, circleStart]
  routeOfList L hnd hcov hhd

/-- List of vertices in the clockwise route. -/
private noncomputable abbrev circleCWList {N : ℕ} (hN : 32 ≤ N) : List ↥(circleSet N) :=
  circleStart hN :: (List.finRange (N ^ 3)).map (circleVB (N := N)) ++
    ((List.finRange (N - 2)).map fun i ↦ circleVA (N := N) ⟨N - 2 - i.val, by omega⟩)

private theorem circleCWList_head? {N : ℕ} (hN : 32 ≤ N) :
    (circleCWList hN).head? = some (circleStart hN) := by
  simp [circleCWList]

/-- Clockwise route: `a_0, b_0, ..., b_{m-1}, a_{N-2}, ..., a_1`. -/
private noncomputable def circleCW {N : ℕ} (hN : 32 ≤ N) : Route ↥(circleSet N) (circleStart hN) :=
  routeOfList (circleCWList hN) (by
    have h1 : ((List.finRange (N ^ 3)).map (circleVB (N := N))).Nodup :=
      (List.nodup_finRange _).map fun a b h ↦ circlePtB_inj hN (congrArg Subtype.val h)
    have h2 : (((List.finRange (N - 2)).map fun i ↦
        circleVA (N := N) ⟨N - 2 - i.val, by omega⟩)).Nodup :=
      (List.nodup_finRange _).map fun a b h ↦ by
        have := congrArg Fin.val (circlePtA_inj hN (congrArg Subtype.val h))
        dsimp at this; exact Fin.ext (by omega)
    have hnd_tail : ((List.finRange (N ^ 3)).map (circleVB (N := N)) ++
        ((List.finRange (N - 2)).map fun i ↦
          circleVA (N := N) ⟨N - 2 - i.val, by omega⟩)).Nodup := by
      refine List.nodup_append.mpr ⟨h1, h2, fun x hx y hy hxy ↦ ?_⟩
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp hy
      exact circlePtAB_disj hN _ j (congrArg Subtype.val hxy).symm
    refine List.nodup_cons.mpr ⟨fun hmem ↦ ?_, hnd_tail⟩
    rcases List.mem_append.mp hmem with hB | hA
    · obtain ⟨j, _, hEq⟩ := List.mem_map.mp hB
      exact circlePtAB_disj hN _ j (congrArg Subtype.val hEq).symm
    · obtain ⟨k, _, hEq⟩ := List.mem_map.mp hA
      have := congrArg Fin.val (circlePtA_inj hN (congrArg Subtype.val hEq))
      dsimp at this; omega) (fun ⟨x, hx⟩ ↦ by
    rcases Finset.mem_union.mp hx with hxA | hxB
    · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hxA
      by_cases hk0 : k.val = 0
      · have hEq : (⟨circlePtA N k, hx⟩ : ↥(circleSet N)) = circleStart hN :=
          Subtype.ext (by dsimp [circleStart, circleVA]; congr 1; exact Fin.ext hk0)
        rw [hEq]; exact List.mem_cons_self
      · refine List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map.mpr
          ⟨⟨N - 2 - k.val, by omega⟩, List.mem_finRange _, Subtype.ext ?_⟩))
        dsimp [circleVA]; congr 1; exact Fin.ext (by dsimp; omega)
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hxB
      exact List.mem_cons_of_mem _ (List.mem_append_left _
        (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩)))
    (circleCWList_head? hN)

/-- Exact edge-sum formula for `walkLen ((List.finRange (k + 1)).map f)`. -/
private theorem walkLen_map_finRange {X : Type*} [PseudoMetricSpace X] :
    ∀ (k : ℕ) (f : Fin (k + 1) → X),
      walkLen ((List.finRange (k + 1)).map f) =
        ∑ i : Fin k, dist (f ⟨i.val, by omega⟩) (f ⟨i.val + 1, by omega⟩)
  | 0, f => by simp [List.finRange_succ]
  | k + 1, f => by
    rw [List.finRange_succ_last, List.map_append, List.map_singleton, Fin.sum_univ_castSucc]
    set pre := (List.finRange (k + 1)).map fun i : Fin (k + 1) ↦ f i.castSucc
    have hmap : ((List.finRange (k + 1)).map Fin.castSucc).map f = pre := by
      rw [List.map_map]; rfl
    rw [hmap]
    have hne : pre ≠ [] := by simp [pre]
    have hgl : pre.getLast hne = f ⟨k, by omega⟩ := by
      rw [List.getLast_eq_getElem]; simp [pre, List.getElem_finRange]
    have hsp : pre = pre.dropLast ++ [f ⟨k, by omega⟩] := by
      have := (List.dropLast_append_getLast hne).symm; rwa [hgl] at this
    conv_lhs => rw [hsp, List.append_assoc]
    simp only [List.singleton_append]
    rw [walkLen_append_cons, ← hsp, walkLen_cons_cons, walkLen_singleton, add_zero,
      walkLen_map_finRange k (fun i ↦ f i.castSucc)]
    rfl

/-- Upper bound on `lpCost ⊤ (circleCCW hN)` (`≤ (N - 2) * r₀ + dNear + u / 16`). -/
private theorem circleCCW_linf_le {N : ℕ} (hN : 32 ≤ N) :
    lpCost ⊤ (circleCCW hN) ≤
      ((N - 2 : ℕ) : ℝ) * (2 * Real.sin (circleU N)) + 2 * Real.sin (circleU N / 2) +
        circleU N / 16 := by
  have hu_pos := circleU_pos hN
  have hu_le := circleU_le hN
  have hcard := card_circleSet hN
  have hm_pos : 0 < N ^ 3 := by positivity
  rw [← pathTspCost_eq_lpCost, pathTspCost_eq_last_stepTime]
  unfold circleCCW
  rw [stepTime_routeOfList]
  set LA : List ↥(circleSet N) := (List.finRange (N - 1)).map (circleVA (N := N))
  set LB : List ↥(circleSet N) := (List.finRange (N ^ 3)).map (circleVB (N := N))
  have htake : (LA ++ LB).take (Fintype.card ↥(circleSet N) - 1 + 1) = LA ++ LB :=
    List.take_of_length_le (by simp [LA, LB, hcard]; omega)
  rw [htake]
  have hLA_ne : LA ≠ [] := fun h ↦ by have := congrArg List.length h; simp [LA] at this; omega
  have hLB_ne : LB ≠ [] := fun h ↦ by have := congrArg List.length h; simp [LB] at this; omega
  have hLA_gl : LA.getLast hLA_ne = circleVA ⟨N - 2, by omega⟩ := by
    rw [List.getLast_eq_getElem]; simp [LA, List.getElem_finRange]
    congr 1
  have hLB_hd : LB.head hLB_ne = circleVB ⟨0, hm_pos⟩ := by
    rw [List.head_eq_getElem]; simp [LB, List.getElem_finRange]
  have hsplit : walkLen (LA ++ LB) =
      walkLen LA + dist (circleVA (N := N) ⟨N - 2, by omega⟩) (circleVB ⟨0, hm_pos⟩) +
        walkLen LB := by
    have hspA : LA = LA.dropLast ++ [circleVA ⟨N - 2, by omega⟩] := by
      have := (List.dropLast_append_getLast hLA_ne).symm; rwa [hLA_gl] at this
    cases hLB_eq : LB with
    | nil => exact absurd hLB_eq hLB_ne
    | cons b0 btl =>
      have hb0 : b0 = circleVB ⟨0, hm_pos⟩ := by rw [← hLB_hd]; simp [hLB_eq]
      conv_lhs => rw [hspA, List.append_assoc]
      simp only [List.singleton_append]
      rw [walkLen_append_cons, ← hspA, walkLen_cons_cons, hb0]; ring
  rw [hsplit]
  have hLA_len : walkLen LA = ((N - 2 : ℕ) : ℝ) * (2 * Real.sin (circleU N)) := by
    have hEq : LA = (List.finRange ((N - 2) + 1)).map
        fun i ↦ circleVA (N := N) ⟨i.val, by omega⟩ := by
      refine List.ext_getElem (by simp [LA]; omega) fun i hi _ ↦ by
        simp [LA, List.getElem_finRange]
    rw [hEq, walkLen_map_finRange]
    have hterm : ∀ i : Fin (N - 2),
        dist (circleVA (N := N) ⟨i.val, by omega⟩) (circleVA (N := N) ⟨i.val + 1, by omega⟩) =
          2 * Real.sin (circleU N) := fun i ↦ by
      change dist (circlePt (circleθA N ⟨i.val, by omega⟩))
        (circlePt (circleθA N ⟨i.val + 1, by omega⟩)) = _
      rw [dist_circlePt]
      have hsub : (circleθA N ⟨i.val, by omega⟩ - circleθA N ⟨i.val + 1, by omega⟩) / 2 =
          -circleU N := by unfold circleθA; push_cast; ring
      rw [hsub, Real.sin_neg, abs_neg,
        abs_of_pos (Real.sin_pos_of_pos_of_lt_pi hu_pos (by linarith [Real.pi_pos]))]
    simp [hterm]
  have hAB : dist (circleVA (N := N) ⟨N - 2, by omega⟩) (circleVB ⟨0, hm_pos⟩) =
      2 * Real.sin (circleU N / 2) := by
    change dist (circlePt (circleθA N ⟨N - 2, by omega⟩))
      (circlePt (circleθB N ⟨0, hm_pos⟩)) = _
    rw [dist_circlePt]
    have hN2 : ((N - 2 : ℕ) : ℝ) = (N : ℝ) - 2 := by exact_mod_cast Nat.cast_sub (by omega)
    have hsub : (circleθA N ⟨N - 2, by omega⟩ - circleθB N ⟨0, hm_pos⟩) / 2 =
        -(circleU N / 2) := by
      unfold circleθA circleθB; rw [hN2]; simp; ring
    rw [hsub, Real.sin_neg, abs_neg,
      abs_of_pos (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos]))]
  have hLB_len : walkLen LB ≤ circleU N / 16 := by
    have hEq : LB = (List.finRange ((N ^ 3 - 1) + 1)).map
        fun i ↦ circleVB (N := N) ⟨i.val, by omega⟩ := by
      refine List.ext_getElem (by simp [LB]; omega) fun i hi _ ↦ by
        simp [LB, List.getElem_finRange]
    rw [hEq, walkLen_map_finRange]
    have hterm : ∀ i : Fin (N ^ 3 - 1),
        dist (circleVB (N := N) ⟨i.val, by omega⟩) (circleVB (N := N) ⟨i.val + 1, by omega⟩) ≤
          circleU N / (32 * ((N ^ 3 : ℕ) : ℝ)) := fun i ↦ by
      change dist (circlePt (circleθB N ⟨i.val, by omega⟩))
        (circlePt (circleθB N ⟨i.val + 1, by omega⟩)) ≤ _
      refine dist_circlePt_le.trans ?_
      have hsub : circleθB N ⟨i.val, by omega⟩ - circleθB N ⟨i.val + 1, by omega⟩ =
          -(circleU N / (32 * ((N ^ 3 : ℕ) : ℝ))) := by
        unfold circleθB; push_cast; field_simp; ring
      rw [hsub, abs_neg, abs_of_pos (by positivity)]
    calc ∑ i : Fin (N ^ 3 - 1), _ ≤ ∑ _i : Fin (N ^ 3 - 1),
            (circleU N / (32 * ((N ^ 3 : ℕ) : ℝ))) := Finset.sum_le_sum fun i _ ↦ hterm i
      _ = ((N ^ 3 - 1 : ℕ) : ℝ) * (circleU N / (32 * ((N ^ 3 : ℕ) : ℝ))) := by simp
      _ ≤ ((N ^ 3 : ℕ) : ℝ) * (circleU N / (32 * ((N ^ 3 : ℕ) : ℝ))) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le (N ^ 3) 1) (by positivity)
      _ = circleU N / 32 := by field_simp
      _ ≤ circleU N / 16 := by linarith
  linarith

/-- Upper bound on `optLp 2 (circleStart hN)` via `circleCW hN`: `≤ 6 * u * √(N^3)`. -/
private theorem circleCW_l2_le {N : ℕ} (hN : 32 ≤ N) :
    optLp 2 (circleStart hN) ≤ 6 * circleU N * Real.sqrt ((N ^ 3 : ℕ) : ℝ) := by
  have hu_pos := circleU_pos hN
  have hu_le := circleU_le hN
  have hcard := card_circleSet hN
  have hm_pos : 0 < N ^ 3 := by positivity
  set LB : List ↥(circleSet N) := (List.finRange (N ^ 3)).map (circleVB (N := N))
  set LArev : List ↥(circleSet N) :=
    (List.finRange (N - 2)).map fun i ↦ circleVA (N := N) ⟨N - 2 - i.val, by omega⟩
  have hLB_len : walkLen LB ≤ circleU N := by
    have hEq : LB = (List.finRange ((N ^ 3 - 1) + 1)).map
        fun i ↦ circleVB (N := N) ⟨i.val, by omega⟩ := by
      refine List.ext_getElem (by simp [LB]; omega) fun i hi _ ↦ by
        simp [LB, List.getElem_finRange]
    rw [hEq, walkLen_map_finRange]
    have hterm : ∀ i : Fin (N ^ 3 - 1),
        dist (circleVB (N := N) ⟨i.val, by omega⟩) (circleVB (N := N) ⟨i.val + 1, by omega⟩) ≤
          circleU N / (32 * ((N ^ 3 : ℕ) : ℝ)) := fun i ↦ by
      change dist (circlePt (circleθB N ⟨i.val, by omega⟩))
        (circlePt (circleθB N ⟨i.val + 1, by omega⟩)) ≤ _
      refine dist_circlePt_le.trans ?_
      have hsub : circleθB N ⟨i.val, by omega⟩ - circleθB N ⟨i.val + 1, by omega⟩ =
          -(circleU N / (32 * ((N ^ 3 : ℕ) : ℝ))) := by
        unfold circleθB; push_cast; field_simp; ring
      rw [hsub, abs_neg, abs_of_pos (by positivity)]
    calc ∑ i : Fin (N ^ 3 - 1), _ ≤ ∑ _i : Fin (N ^ 3 - 1),
            (circleU N / (32 * ((N ^ 3 : ℕ) : ℝ))) := Finset.sum_le_sum fun i _ ↦ hterm i
      _ = ((N ^ 3 - 1 : ℕ) : ℝ) * (circleU N / (32 * ((N ^ 3 : ℕ) : ℝ))) := by simp
      _ ≤ ((N ^ 3 : ℕ) : ℝ) * (circleU N / (32 * ((N ^ 3 : ℕ) : ℝ))) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le (N ^ 3) 1) (by positivity)
      _ = circleU N / 32 := by field_simp
      _ ≤ circleU N := by linarith
  have hsB0 : dist (circleStart hN) (circleVB ⟨0, hm_pos⟩) ≤ 3 * circleU N := by
    change dist (circlePt (circleθA N ⟨0, by omega⟩)) (circlePt (circleθB N ⟨0, hm_pos⟩)) ≤ _
    have hsym : circlePt (circleθA N ⟨0, by omega⟩) = circlePt (2 * Real.pi) := by
      simp [circlePt, circleθA]
    rw [hsym]
    refine dist_circlePt_le.trans ?_
    have hdiff : 2 * Real.pi - circleθB N ⟨0, hm_pos⟩ = 3 * circleU N := by
      unfold circleθB circleU; field_simp; ring
    rw [hdiff, abs_of_pos (by positivity)]
  have hB_prefix : walkLen (circleStart hN :: LB) ≤ 4 * circleU N := by
    have hLB_ne : LB ≠ [] := fun h ↦ by have := congrArg List.length h; simp [LB] at this; omega
    cases hLB_eq : LB with
    | nil => exact absurd hLB_eq hLB_ne
    | cons b0 btl =>
      have hb0 : b0 = circleVB ⟨0, hm_pos⟩ := by
        have h1 : LB.head hLB_ne = circleVB ⟨0, hm_pos⟩ := by
          rw [List.head_eq_getElem]; simp [LB, List.getElem_finRange]
        simpa [hLB_eq] using h1
      rw [walkLen_cons_cons, ← hLB_eq, hb0]; linarith
  have hB_delay : ∀ j : Fin (N ^ 3), visitTime (circleCW hN) (circleVB j) ≤ 4 * circleU N := by
    intro j
    have hord : (circleCW hN).order ⟨j.val + 1, by omega⟩ = circleVB j := by
      unfold circleCW
      rw [routeOfList_order_apply]
      · simp [circleCWList, List.getElem_cons_succ, List.getElem_append_left, List.getElem_finRange]
      · simp [circleCWList]; omega
    have hvt : visitTime (circleCW hN) (circleVB j) =
        stepTime (circleCW hN) ⟨j.val + 1, by omega⟩ := by
      rw [← hord, visitTime_order]
    rw [hvt]
    unfold circleCW
    rw [stepTime_routeOfList]
    have hsub : ((circleCWList hN).take (j.val + 1 + 1)).Sublist (circleStart hN :: LB) := by
      have htk : (circleCWList hN).take (j.val + 1 + 1) =
        circleStart hN :: LB.take (j.val + 1) := by
        unfold circleCWList
        rw [List.cons_append, List.take_succ_cons,
          List.take_append_of_le_length (by simp)]
      rw [htk]
      exact List.Sublist.cons_cons _ (List.take_sublist _ _)
    exact (walkLen_sublist_le hsub).trans hB_prefix
  have htotal_le : walkLen (circleCWList hN) ≤ 2 * Real.pi + 4 * circleU N := by
    have hLB_ne : LB ≠ [] := fun h ↦ by have := congrArg List.length h; simp [LB] at this; omega
    have hLA_ne : LArev ≠ [] := by
      intro h; have hlen := congrArg List.length h; simp [LArev] at hlen; omega
    have hLB_gl : LB.getLast hLB_ne = circleVB (N := N) ⟨N ^ 3 - 1, by omega⟩ := by
      rw [List.getLast_eq_getElem]; simp [LB, List.getElem_finRange]
    have hLA_hd : LArev.head hLA_ne = circleVA (N := N) ⟨N - 2, by omega⟩ := by
      rw [List.head_eq_getElem]; simp [LArev, List.getElem_finRange]
    have hsplit : walkLen (circleCWList hN) =
        walkLen (circleStart hN :: LB) +
        dist (circleVB (N := N) ⟨N ^ 3 - 1, by omega⟩) (circleVA (N := N) ⟨N - 2, by omega⟩) +
        walkLen LArev := by
      have hspB : (circleStart hN :: LB) =
          (circleStart hN :: LB).dropLast ++ [circleVB (N := N) ⟨N ^ 3 - 1, by omega⟩] := by
        have hne : circleStart hN :: LB ≠ [] := List.cons_ne_nil _ _
        have hgl : (circleStart hN :: LB).getLast hne = circleVB (N :=
          N) ⟨N ^ 3 - 1, by omega⟩ := by
          rw [List.getLast_cons hLB_ne]; exact hLB_gl
        have := (List.dropLast_append_getLast hne).symm; rwa [hgl] at this
      cases hLA_eq : LArev with
      | nil => exact absurd hLA_eq hLA_ne
      | cons a0 atl =>
        have ha0 : a0 = circleVA (N := N) ⟨N - 2, by omega⟩ := by rw [← hLA_hd]; simp [hLA_eq]
        change walkLen ((circleStart hN :: LB) ++ LArev) = _
        rw [hLA_eq]
        conv_lhs => rw [hspB, List.append_assoc]
        simp only [List.singleton_append]
        rw [walkLen_append_cons, ← hspB, walkLen_cons_cons, ha0]; ring
    rw [hsplit]
    have hmid : dist (circleVB (N := N) ⟨N ^ 3 - 1, by omega⟩)
        (circleVA (N := N) ⟨N - 2, by omega⟩) ≤ 2 * circleU N := by
      change dist (circlePt (circleθB N ⟨N ^ 3 - 1, by omega⟩))
        (circlePt (circleθA N ⟨N - 2, by omega⟩)) ≤ _
      refine dist_circlePt_le.trans ?_
      have hN2 : ((N - 2 : ℕ) : ℝ) = (N : ℝ) - 2 := by exact_mod_cast Nat.cast_sub (by omega)
      have hfrac_le : ((N ^ 3 - 1 : ℕ) : ℝ) / (64 * ((N ^ 3 : ℕ) : ℝ)) ≤ 1 / 64 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have : ((N ^ 3 - 1 : ℕ) : ℝ) ≤ ((N ^ 3 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_le (N ^ 3) 1
        linarith
      have hdiff : circleθB N ⟨N ^ 3 - 1, by omega⟩ - circleθA N ⟨N - 2, by omega⟩ =
          2 * (1 / 2 + ((N ^ 3 - 1 : ℕ) : ℝ) / (64 * ((N ^ 3 : ℕ) : ℝ))) * circleU N := by
        unfold circleθB circleθA; rw [hN2]; ring
      rw [hdiff, abs_of_nonneg (by positivity)]
      nlinarith
    have hLA_len : walkLen LArev ≤ ((N - 3 : ℕ) : ℝ) * (2 * circleU N) := by
      have hEq : LArev = (List.finRange ((N - 3) + 1)).map
          fun i ↦ circleVA (N := N) ⟨N - 2 - i.val, by omega⟩ := by
        refine List.ext_getElem (by simp [LArev]; omega) fun i hi _ ↦ by
          simp [LArev, List.getElem_finRange]
      rw [hEq, walkLen_map_finRange]
      have hterm : ∀ i : Fin (N - 3),
          dist (circleVA (N := N) ⟨N - 2 - i.val, by omega⟩)
            (circleVA (N := N) ⟨N - 2 - (i.val + 1), by omega⟩) ≤ 2 * circleU N := fun i ↦ by
        change dist (circlePt (circleθA N ⟨N - 2 - i.val, by omega⟩))
          (circlePt (circleθA N ⟨N - 2 - (i.val + 1), by omega⟩)) ≤ _
        refine dist_circlePt_le.trans ?_
        have h1' : ((N - 2 - i.val : ℕ) : ℝ) = ((N - 2 - (i.val + 1) : ℕ) : ℝ) + 1 := by
          exact_mod_cast (show N - 2 - i.val = N - 2 - (i.val + 1) + 1 by omega)
        have hsub : circleθA N ⟨N - 2 - i.val, by omega⟩ -
            circleθA N ⟨N - 2 - (i.val + 1), by omega⟩ = 2 * circleU N := by
          unfold circleθA; rw [h1']; ring
        rw [hsub, abs_of_pos (by positivity)]
      calc ∑ i : Fin (N - 3), _ ≤ ∑ _i : Fin (N - 3), (2 * circleU N) :=
            Finset.sum_le_sum fun i _ ↦ hterm i
        _ = ((N - 3 : ℕ) : ℝ) * (2 * circleU N) := by simp
    have hN3_le : ((N - 3 : ℕ) : ℝ) * (2 * circleU N) + 2 * circleU N ≤ 2 * Real.pi := by
      have h1' : ((N - 3 : ℕ) : ℝ) + 1 ≤ (N : ℝ) := by
        exact_mod_cast (show N - 3 + 1 ≤ N by omega)
      have hNu : (N : ℝ) * (2 * circleU N) = 2 * Real.pi := by unfold circleU; field_simp
      nlinarith
    linarith
  have hA_delay : ∀ k : Fin (N - 1), visitTime (circleCW hN) (circleVA k) ≤
      2 * Real.pi + 4 * circleU N := by
    intro k
    rw [visitTime_eq_stepTime_symm]
    refine (stepTime_mono (circleCW hN) (b := ⟨Fintype.card ↥(circleSet N) - 1, by omega⟩)
      (Fin.le_def.mpr (by
        have := ((circleCW hN).order.symm (circleVA k)).isLt; dsimp; omega))).trans ?_
    unfold circleCW
    rw [stepTime_routeOfList]
    have htk : (circleCWList hN).take (Fintype.card ↥(circleSet N) - 1 + 1) = circleCWList hN :=
      List.take_of_length_le (by simp [circleCWList, hcard]; omega)
    rw [htk]; exact htotal_le
  have hl2_sq : (lpCost 2 (circleCW hN)) ^ 2 ≤
      (6 * circleU N) ^ 2 * ((N ^ 3 : ℕ) : ℝ) := by
    rw [← tfpCost_eq_lpCost, tfpCost_sq_eq_sum]
    have huniv : (Finset.univ : Finset ↥(circleSet N)) =
        Finset.univ.image circleVA ∪ Finset.univ.image circleVB := by
      ext ⟨x, hx⟩
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_image, true_and, true_iff]
      rcases Finset.mem_union.mp hx with hxA | hxB
      · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hxA; exact Or.inl ⟨k, rfl⟩
      · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hxB; exact Or.inr ⟨j, rfl⟩
    have hdisj : Disjoint (Finset.univ.image (circleVA (N := N)))
        (Finset.univ.image (circleVB (N := N))) := by
      rw [Finset.disjoint_left]
      intro x hxA hxB
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hxA
      obtain ⟨j, _, hEq⟩ := Finset.mem_image.mp hxB
      exact circlePtAB_disj hN k j (congrArg Subtype.val hEq).symm
    rw [huniv, Finset.sum_union hdisj,
      Finset.sum_image (fun a _ b _ h ↦ circlePtA_inj hN (congrArg Subtype.val h)),
      Finset.sum_image (fun a _ b _ h ↦ circlePtB_inj hN (congrArg Subtype.val h))]
    have hsumB : ∑ j : Fin (N ^ 3), (visitTime (circleCW hN) (circleVB j)) ^ 2 ≤
        ((N ^ 3 : ℕ) : ℝ) * (4 * circleU N) ^ 2 := by
      calc ∑ j : Fin (N ^ 3), (visitTime (circleCW hN) (circleVB j)) ^ 2
          ≤ ∑ _j : Fin (N ^ 3), (4 * circleU N) ^ 2 := Finset.sum_le_sum fun j _ ↦
            pow_le_pow_left₀ (visitTime_nonneg _ _) (hB_delay j) 2
        _ = ((N ^ 3 : ℕ) : ℝ) * (4 * circleU N) ^ 2 := by simp
    have hsumA : ∑ k : Fin (N - 1), (visitTime (circleCW hN) (circleVA k)) ^ 2 ≤
        (N : ℝ) * (2 * Real.pi + 4 * circleU N) ^ 2 := by
      calc ∑ k : Fin (N - 1), (visitTime (circleCW hN) (circleVA k)) ^ 2
          ≤ ∑ _k : Fin (N - 1), (2 * Real.pi + 4 * circleU N) ^ 2 := Finset.sum_le_sum fun k _ ↦
            pow_le_pow_left₀ (visitTime_nonneg _ _) (hA_delay k) 2
        _ = ((N - 1 : ℕ) : ℝ) * (2 * Real.pi + 4 * circleU N) ^ 2 := by simp
        _ ≤ (N : ℝ) * (2 * Real.pi + 4 * circleU N) ^ 2 :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le N 1) (by positivity)
    have hA_small : (N : ℝ) * (2 * Real.pi + 4 * circleU N) ^ 2 ≤
        20 * ((N ^ 3 : ℕ) : ℝ) * (circleU N) ^ 2 := by
      have h1 : 2 * Real.pi + 4 * circleU N ≤ 3 * Real.pi := by linarith
      have h2 : (2 * Real.pi + 4 * circleU N) ^ 2 ≤ 9 * Real.pi ^ 2 := by nlinarith [Real.pi_pos]
      have hm_eq : ((N ^ 3 : ℕ) : ℝ) * (circleU N) ^ 2 = (N : ℝ) * Real.pi ^ 2 := by
        unfold circleU; push_cast; field_simp
      nlinarith [Real.pi_pos]
    nlinarith
  have hsqrt : lpCost 2 (circleCW hN) ≤ 6 * circleU N * Real.sqrt ((N ^ 3 : ℕ) : ℝ) := by
    have h1 := Real.sqrt_le_sqrt hl2_sq
    rw [Real.sqrt_sq (lpCost_nonneg 2 _), Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (by positivity)] at h1
    exact h1
  exact (optLp_le 2 (circleCW hN)).trans hsqrt

/-- Any `L_∞`-optimal route on `circleSet N` has `lpCost 2 σ ≥ 3 * √(N^3)`. -/
private theorem circle_optLinf_l2_ge {N : ℕ} (hN : 32 ≤ N)
    (σ : Route ↥(circleSet N) (circleStart hN))
    (hσ_opt : lpCost ⊤ σ = optLp ⊤ (circleStart hN)) :
    3 * Real.sqrt ((N ^ 3 : ℕ) : ℝ) ≤ lpCost 2 σ := by
  have hu_pos := circleU_pos hN
  have hu_le := circleU_le hN
  have hcard := card_circleSet hN
  set u := circleU N
  set r₀ : ℝ := 2 * Real.sin u
  set dNear : ℝ := 2 * Real.sin (u / 2)
  set dFar : ℝ := 2 * Real.sin (11 * u / 8)
  have hr₀_ge : 4 / (N : ℝ) ≤ r₀ := by
    have h1 := Real.mul_le_sin hu_pos.le (by linarith [Real.pi_pos] : u ≤ Real.pi / 2)
    have hEq : 2 / Real.pi * u = 2 / (N : ℝ) := by dsimp only [u]; unfold circleU; field_simp
    have h2 : 4 / (N : ℝ) = 2 * (2 / (N : ℝ)) := by ring
    rw [hEq] at h1; dsimp only [r₀]; linarith
  have hnear_le : dNear ≤ r₀ := mul_le_mul_of_nonneg_left
    (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith [Real.pi_pos]) (by linarith))
    (by norm_num)
  have hfar_ge : r₀ ≤ dFar := mul_le_mul_of_nonneg_left
    (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith [Real.pi_pos]) (by linarith))
    (by norm_num)
  have hmargin : r₀ + u / 16 < dFar := by
    have hdiff : Real.sin (11 * u / 8) - Real.sin u =
        2 * Real.sin (3 * u / 16) * Real.cos (19 * u / 16) := by
      have h := Real.sin_sub_sin (11 * u / 8) u
      have h1 : (11 * u / 8 - u) / 2 = 3 * u / 16 := by ring
      have h2 : (11 * u / 8 + u) / 2 = 19 * u / 16 := by ring
      rw [h1, h2] at h; linarith
    have hsin_lb : 2 / Real.pi * (3 * u / 16) ≤ Real.sin (3 * u / 16) :=
      Real.mul_le_sin (by linarith) (by linarith [Real.pi_pos])
    have hcos_lb : 1 / 2 ≤ Real.cos (19 * u / 16) := by
      have hle : 19 * u / 16 ≤ Real.pi / 3 := by linarith [Real.pi_pos]
      have h1 := Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos]) hle
      rwa [Real.cos_pi_div_three] at h1
    have hpi_lt4 : Real.pi < 4 := Real.pi_lt_four
    have hsin_lb2 : 3 * u / 32 < Real.sin (3 * u / 16) := by
      have h1 : 3 * u / 32 < 2 / Real.pi * (3 * u / 16) := by
        rw [show 2 / Real.pi * (3 * u / 16) = (3 * u / 8) / Real.pi by ring,
          lt_div_iff₀ Real.pi_pos]
        nlinarith
      linarith
    dsimp only [r₀, dFar]; nlinarith [hdiff, hcos_lb, hsin_lb2]
  have hσ_le : lpCost ⊤ σ ≤ ((N - 2 : ℕ) : ℝ) * r₀ + dNear + u / 16 :=
    hσ_opt.le.trans ((optLp_le ⊤ (circleCCW hN)).trans (circleCCW_linf_le hN))
  let L_all : List ↥(circleSet N) := (List.finRange (Fintype.card ↥(circleSet N))).map σ.order
  have hLall_len : L_all.length = Fintype.card ↥(circleSet N) := by simp [L_all]
  have hwalk_all : walkLen L_all = lpCost ⊤ σ := by
    rw [← pathTspCost_eq_lpCost, pathTspCost_eq_last_stepTime, stepTime_eq_sum]
    have hEq : L_all = (List.finRange ((Fintype.card ↥(circleSet N) - 1) + 1)).map
        fun i ↦ σ.order ⟨i.val, by omega⟩ := by
      refine List.ext_getElem (by
        rw [hLall_len, List.length_map, List.length_finRange]; omega) fun i hi _ ↦ by
        simp [L_all, List.getElem_finRange]
    rw [hEq, walkLen_map_finRange]
  have hσ_B_delay : ∀ j : Fin (N ^ 3), 3 ≤ visitTime σ (circleVB j) := by
    intro j
    let S_j : Finset ↥(circleSet N) := insert (circleVB j) (Finset.univ.image circleVA)
    let L : List ↥(circleSet N) := L_all.filter (· ∈ S_j)
    have hL_sub : L.Sublist L_all := List.filter_sublist
    have hL_nd : L.Nodup := ((List.nodup_finRange _).map σ.order.injective).filter _
    have hL_mem_iff : ∀ x : ↥(circleSet N), x ∈ L ↔ x ∈ S_j := fun x ↦ by
      simp only [L, List.mem_filter, L_all, List.mem_map, List.mem_finRange, true_and,
        decide_eq_true_eq]
      exact ⟨fun h ↦ h.2, fun hx ↦ ⟨⟨σ.order.symm x, by simp⟩, hx⟩⟩
    have hL_len : L.length = N := by
      have hperm : L.Perm S_j.toList :=
        (List.perm_ext_iff_of_nodup hL_nd (Finset.nodup_toList _)).mpr fun x ↦ by
          rw [hL_mem_iff, Finset.mem_toList]
      rw [hperm.length_eq, Finset.length_toList]
      dsimp only [S_j]
      rw [Finset.card_insert_of_notMem (by
          simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
          intro k hEq; exact circlePtAB_disj hN k j (congrArg Subtype.val hEq)),
        Finset.card_image_of_injective _ (fun a b h ↦ circlePtA_inj hN (congrArg Subtype.val h)),
        Finset.card_univ, Fintype.card_fin]
      omega
    have hL_hd : L.head? = some (circleStart hN) := by
      have hne_all : L_all ≠ [] := fun h ↦ by rw [h, List.length_nil] at hLall_len; omega
      have h0 : L_all.head? = some (circleStart hN) := by
        rw [List.head?_eq_some_head hne_all, List.head_eq_getElem]
        simp [L_all, List.getElem_finRange, σ.start_eq]
      cases hLa : L_all with
      | nil => rw [hLa] at h0; simp at h0
      | cons a tl =>
        have has : a = circleStart hN := by rw [hLa] at h0; simpa using h0
        subst has
        have hsS : circleStart hN ∈ S_j :=
          Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _))
        simp [L, hLa, hsS]
    have hL_notHead : L.head? ≠ some (circleVB j) := by
      rw [hL_hd]; intro h; injection h with hEq
      exact circlePtAB_disj hN ⟨0, by omega⟩ j (congrArg Subtype.val hEq)
    have hdist_Sj : ∀ x y : ↥(circleSet N), x ∈ L → y ∈ L → x ≠ y →
        (x = circleVB j ∨ y = circleVB j →
          (x = circleVA ⟨N - 2, by omega⟩ ∨ y = circleVA ⟨N - 2, by omega⟩ →
            dNear ≤ dist x y) ∧
          (x ≠ circleVA ⟨N - 2, by omega⟩ ∧ y ≠ circleVA ⟨N - 2, by omega⟩ →
            dFar ≤ dist x y)) ∧
        (x ≠ circleVB j ∧ y ≠ circleVB j → r₀ ≤ dist x y) := by
      intro x y hxL hyL hxy
      rw [hL_mem_iff] at hxL hyL
      have h2pi_eq : 2 * Real.pi = 2 * (N : ℝ) * u := by dsimp only [u]; unfold circleU; field_simp
      have hB_pair : ∀ k : Fin (N - 1),
          (k.val = N - 2 → dNear ≤ dist (circleVB j) (circleVA k)) ∧
          (k.val ≠ N - 2 → dFar ≤ dist (circleVB j) (circleVA k)) := fun k ↦ by
        have hfrac_nn : 0 ≤ (j.val : ℝ) / (64 * ((N ^ 3 : ℕ) : ℝ)) := by positivity
        have hfrac_lt : (j.val : ℝ) / (64 * ((N ^ 3 : ℕ) : ℝ)) < 1 / 64 := by
          rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
          have : (j.val : ℝ) < ((N ^ 3 : ℕ) : ℝ) := by exact_mod_cast j.isLt
          linarith
        have hdiff_pos : 0 ≤ circleθB N j - circleθA N k :=
          sub_nonneg.mpr (le_of_lt (circleθA_lt_θB hN k j))
        constructor
        · intro hk_eq
          have hN2 : (k.val : ℝ) = (N : ℝ) - 2 := by
            rw [hk_eq]; exact_mod_cast Nat.cast_sub (by omega)
          have hgap : circleθB N j - circleθA N k =
              2 * (1 / 2 + (j.val : ℝ) / (64 * ((N ^ 3 : ℕ) : ℝ))) * u := by
            unfold circleθB circleθA; rw [hN2]; ring
          change 2 * Real.sin (u / 2) ≤ dist (circlePt (circleθB N j)) (circlePt (circleθA N k))
          exact dist_circlePt_ge_of_gap hu_pos.le (by linarith [Real.pi_pos])
            (by rw [abs_of_nonneg hdiff_pos, hgap]; nlinarith)
            (by rw [abs_of_nonneg hdiff_pos, hgap, h2pi_eq]
                have : (32 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
                nlinarith)
        · intro hk_ne
          have hk_le : (k.val : ℝ) ≤ (N : ℝ) - 3 := by
            have : (k.val : ℝ) + 3 ≤ (N : ℝ) := by exact_mod_cast (show k.val + 3 ≤ N by omega)
            linarith
          have hlo : 11 * u / 4 ≤ |circleθB N j - circleθA N k| := by
            rw [abs_of_nonneg hdiff_pos]; unfold circleθB circleθA; nlinarith
          have hhi : |circleθB N j - circleθA N k| ≤ 2 * Real.pi - 11 * u / 4 := by
            rw [abs_of_nonneg hdiff_pos, h2pi_eq]; unfold circleθB circleθA
            have hk0 : (0 : ℝ) ≤ (k.val : ℝ) := by positivity
            nlinarith
          change 2 * Real.sin (11 * u / 8) ≤
            dist (circlePt (circleθB N j)) (circlePt (circleθA N k))
          have h := dist_circlePt_ge_of_gap (θ₁ := circleθB N j) (θ₂ := circleθA N k)
            (δ := 11 * u / 4) (by positivity) (by linarith [Real.pi_pos]) hlo hhi
          simpa [show 11 * u / 4 / 2 = 11 * u / 8 by ring] using h
      constructor
      · intro hvb
        rcases hvb with rfl | rfl
        · have hyA := (Finset.mem_insert.mp hyL).resolve_left hxy.symm
          obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hyA
          refine ⟨fun h ↦ (hB_pair k).1 ?_, fun h ↦ (hB_pair k).2 ?_⟩
          · rcases h with h1 | h2
            · exact absurd (congrArg Subtype.val h1).symm (circlePtAB_disj hN _ _)
            · exact congrArg Fin.val (circlePtA_inj hN (congrArg Subtype.val h2))
          · intro hkeq; exact h.2 (Subtype.ext (by dsimp [circleVA]; congr 1; exact Fin.ext hkeq))
        · have hxA := (Finset.mem_insert.mp hxL).resolve_left hxy
          obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hxA
          rw [dist_comm]
          refine ⟨fun h ↦ (hB_pair k).1 ?_, fun h ↦ (hB_pair k).2 ?_⟩
          · rcases h with h1 | h2
            · exact congrArg Fin.val (circlePtA_inj hN (congrArg Subtype.val h1))
            · exact absurd (congrArg Subtype.val h2).symm (circlePtAB_disj hN _ _)
          · intro hkeq; exact h.1 (Subtype.ext (by dsimp [circleVA]; congr 1; exact Fin.ext hkeq))
      · rintro ⟨hxne, hyne⟩
        obtain ⟨k₁, _, rfl⟩ := Finset.mem_image.mp ((Finset.mem_insert.mp hxL).resolve_left hxne)
        obtain ⟨k₂, _, rfl⟩ := Finset.mem_image.mp ((Finset.mem_insert.mp hyL).resolve_left hyne)
        have hkne : k₁ ≠ k₂ := fun h ↦ hxy (by rw [h])
        have hdiff_ge : 2 * u ≤ |circleθA N k₁ - circleθA N k₂| := by
          unfold circleθA
          have h1 : (1 : ℝ) ≤ |(k₁.val : ℝ) - (k₂.val : ℝ)| := by
            by_cases hlt : k₁.val < k₂.val
            · have : (k₁.val : ℝ) + 1 ≤ (k₂.val : ℝ) := by exact_mod_cast hlt
              rw [abs_of_neg (by linarith)]; linarith
            · have hgt : k₂.val < k₁.val := by omega
              have : (k₂.val : ℝ) + 1 ≤ (k₁.val : ℝ) := by exact_mod_cast hgt
              rw [abs_of_pos (by linarith)]; linarith
          have hEq : 2 * (k₁.val : ℝ) * u - 2 * (k₂.val : ℝ) * u =
              2 * u * ((k₁.val : ℝ) - (k₂.val : ℝ)) := by ring
          rw [hEq, abs_mul, abs_of_pos (by positivity)]; nlinarith
        have hdiff_le : |circleθA N k₁ - circleθA N k₂| ≤ 2 * Real.pi - 2 * u := by
          rw [h2pi_eq]; unfold circleθA
          have h1 : (k₁.val : ℝ) ≤ (N : ℝ) - 2 := by
            have : (k₁.val : ℝ) + 2 ≤ (N : ℝ) := by exact_mod_cast (show k₁.val + 2 ≤ N by omega)
            linarith
          have h2 : (k₂.val : ℝ) ≤ (N : ℝ) - 2 := by
            have : (k₂.val : ℝ) + 2 ≤ (N : ℝ) := by exact_mod_cast (show k₂.val + 2 ≤ N by omega)
            linarith
          rw [abs_le]; constructor <;> nlinarith
        change 2 * Real.sin u ≤ dist (circlePt (circleθA N k₁)) (circlePt (circleθA N k₂))
        have h := dist_circlePt_ge_of_gap (θ₁ := circleθA N k₁) (θ₂ := circleθA N k₂)
          (δ := 2 * u) (by positivity) (by linarith [Real.pi_pos]) hdiff_ge hdiff_le
        simpa [show 2 * u / 2 = u by ring] using h
    have hL_le : walkLen L ≤ ((N - 2 : ℕ) : ℝ) * r₀ + dNear + u / 16 :=
      (walkLen_sublist_le hL_sub).trans (hwalk_all ▸ hσ_le)
    have hL_last : L.getLast? = some (circleVB j) := by
      by_contra hnotLast
      have hlb := walkLen_nonlast_cluster_ge
        (fun h ↦ circlePtAB_disj hN ⟨N - 2, by omega⟩ j (congrArg Subtype.val h).symm)
        hnear_le hfar_ge L hL_nd
        ((hL_mem_iff (circleVB j)).mpr (Finset.mem_insert_self _ _)) hnotLast hL_notHead hdist_Sj
      rw [hL_len] at hlb
      have hN_sub : ((N - 2 : ℕ) : ℝ) = ((N - 3 : ℕ) : ℝ) + 1 := by
        exact_mod_cast (show N - 2 = N - 3 + 1 by omega)
      rw [hN_sub] at hL_le
      linarith
    have hL_ne : L ≠ [] := fun h ↦ by simp [h] at hL_len; omega
    have hL_sp : L = L.dropLast ++ [circleVB j] := by
      have h1 := (List.dropLast_append_getLast hL_ne).symm
      rw [List.getLast?_eq_some_getLast hL_ne] at hL_last
      rwa [Option.some.inj hL_last] at h1
    set kB : Fin (Fintype.card ↥(circleSet N)) := σ.order.symm (circleVB j)
    have hL_take_sub : L.Sublist (L_all.take (kB.val + 1)) := by
      have hsplit_all : L_all = L_all.take (kB.val + 1) ++ L_all.drop (kB.val + 1) :=
        (List.take_append_drop _ _).symm
      have hdrop_nil : (L_all.drop (kB.val + 1)).filter (· ∈ S_j) = [] := by
        refine List.filter_eq_nil_iff.mpr fun x hx hmem ↦ ?_
        have hlt_tk : kB.val < (L_all.take (kB.val + 1)).length := by
          rw [List.length_take, hLall_len]; have := kB.isLt; omega
        have hB_mem : circleVB j ∈ L_all.take (kB.val + 1) := by
          have hget : (L_all.take (kB.val + 1))[kB.val]'hlt_tk = circleVB j := by
            rw [List.getElem_take]
            have hget_all : L_all[kB.val]'(by rw [hLall_len]; exact kB.isLt) = σ.order kB := by
              simp [L_all, List.getElem_finRange]
            rw [hget_all]; exact Equiv.apply_symm_apply _ _
          exact hget ▸ List.getElem_mem hlt_tk
        have hnd_all : L_all.Nodup := (List.nodup_finRange _).map σ.order.injective
        have hdisj_all := (List.nodup_append.mp (hsplit_all ▸ hnd_all)).2.2
        have hfilt_sp : L = (L_all.take (kB.val + 1)).filter (· ∈ S_j) ++
            (L_all.drop (kB.val + 1)).filter (· ∈ S_j) := by
          dsimp only [L]; conv_lhs => rw [hsplit_all, List.filter_append]
        have hx_in_drop : x ∈ (L_all.drop (kB.val + 1)).filter (· ∈ S_j) :=
          List.mem_filter.mpr ⟨hx, hmem⟩
        have hne_dr : (L_all.drop (kB.val + 1)).filter (· ∈ S_j) ≠ [] :=
          List.ne_nil_of_mem hx_in_drop
        have hgl_dr : L.getLast? =
            ((L_all.drop (kB.val + 1)).filter (· ∈ S_j)).getLast? := by
          conv_lhs => rw [hfilt_sp]
          exact List.getLast?_append_of_ne_nil _ hne_dr
        have hB_in_dr : circleVB j ∈ L_all.drop (kB.val + 1) := by
          have h1 : circleVB j ∈ (L_all.drop (kB.val + 1)).filter (· ∈ S_j) := by
            rw [hgl_dr, List.getLast?_eq_some_getLast hne_dr] at hL_last
            rw [← Option.some.inj hL_last]; exact List.getLast_mem hne_dr
          exact (List.mem_filter.mp h1).1
        exact hdisj_all _ hB_mem _ hB_in_dr rfl
      have hL_eq_t : L = (L_all.take (kB.val + 1)).filter (· ∈ S_j) := by
        dsimp only [L]
        conv_lhs => rw [hsplit_all, List.filter_append, hdrop_nil, List.append_nil]
      rw [hL_eq_t]; exact List.filter_sublist
    have htake_len : walkLen (L_all.take (kB.val + 1)) = visitTime σ (circleVB j) := by
      rw [visitTime_eq_stepTime_symm, stepTime_eq_sum]
      have hEq : L_all.take (kB.val + 1) = (List.finRange (kB.val + 1)).map
          fun i ↦ σ.order ⟨i.val, by have := kB.isLt; omega⟩ := by
        refine List.ext_getElem ?_ fun i hi _ ↦ by
          rw [List.getElem_take]
          simp [L_all, List.getElem_finRange]
        rw [List.length_take, hLall_len, List.length_map, List.length_finRange]
        have := kB.isLt; omega
      rw [hEq, walkLen_map_finRange]
    have hvt_ge : walkLen L.dropLast ≤ visitTime σ (circleVB j) := by
      rw [← htake_len]
      exact walkLen_sublist_le ((List.dropLast_sublist L).trans hL_take_sub)
    have hdl_len : L.dropLast.length = N - 1 := by simp [hL_len]
    have hdl_nd : L.dropLast.Nodup := hL_nd.sublist (List.dropLast_sublist L)
    have hdl_noB : ∀ x ∈ L.dropLast, x ∈ L ∧ x ≠ circleVB j := fun x hx ↦ by
      have hnd2 := hL_nd
      rw [hL_sp] at hnd2
      exact ⟨(List.dropLast_sublist L).subset hx,
        (List.nodup_append.mp hnd2).2.2 x hx (circleVB j) List.mem_cons_self⟩
    have hdl_ge : ((L.dropLast.length - 1 : ℕ) : ℝ) * r₀ ≤ walkLen L.dropLast := by
      have hgen : ∀ M : List ↥(circleSet N), M.Nodup → (∀ x ∈ M, x ∈ L ∧ x ≠ circleVB j) →
          ((M.length - 1 : ℕ) : ℝ) * r₀ ≤ walkLen M := by
        intro M; induction M with
        | nil => intro _ _; simp
        | cons x tl ih =>
          intro hM_nd hM_sub
          cases tl with
          | nil => simp
          | cons y tl' =>
            simp only [walkLen_cons_cons, List.length_cons, Nat.add_sub_cancel]
            have hxy_ne : x ≠ y := fun h ↦ (List.nodup_cons.mp hM_nd).1 (h ▸ List.mem_cons_self)
            have hx := hM_sub x List.mem_cons_self
            have hy := hM_sub y (List.mem_cons_of_mem _ List.mem_cons_self)
            have hdxy := (hdist_Sj x y hx.1 hy.1 hxy_ne).2 ⟨hx.2, hy.2⟩
            have hih := ih (List.nodup_cons.mp hM_nd).2 fun z hz ↦
              hM_sub z (List.mem_cons_of_mem _ hz)
            simp only [List.length_cons, Nat.add_sub_cancel] at hih
            push_cast; linarith
      exact hgen L.dropLast hdl_nd hdl_noB
    rw [hdl_len] at hdl_ge
    have hN2_r0 : 3 ≤ ((N - 2 : ℕ) : ℝ) * r₀ := by
      have hN2_eq : ((N - 2 : ℕ) : ℝ) = (N : ℝ) - 2 := by
        rw [Nat.cast_sub (show 2 ≤ N by omega)]; norm_num
      have hN_ge32 : (32 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      have h3 : 3 * (N : ℝ) ≤ 4 * ((N : ℝ) - 2) := by linarith
      have h4 : 3 ≤ ((N : ℝ) - 2) * (4 / (N : ℝ)) := by
        have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
        rw [show ((N : ℝ) - 2) * (4 / (N : ℝ)) = 4 * ((N : ℝ) - 2) / (N : ℝ) by ring,
          le_div_iff₀ hNpos]
        linarith
      have h5 : ((N : ℝ) - 2) * (4 / (N : ℝ)) ≤ ((N : ℝ) - 2) * r₀ :=
        mul_le_mul_of_nonneg_left hr₀_ge (by linarith)
      rw [hN2_eq]; linarith
    have hsub_eq : N - 1 - 1 = N - 2 := by omega
    rw [hsub_eq] at hdl_ge
    linarith
  have hsq_ge : 9 * ((N ^ 3 : ℕ) : ℝ) ≤ (lpCost 2 σ) ^ 2 := by
    rw [← tfpCost_eq_lpCost, tfpCost_sq_eq_sum]
    have h_img :
        ∑ v ∈ (Finset.univ : Finset (Fin (N ^ 3))).image (circleVB (N := N)), (visitTime σ v) ^ 2 =
          ∑ j : Fin (N ^ 3), (visitTime σ (circleVB (N := N) j)) ^ 2 :=
      Finset.sum_image fun a _ b _ (h : circleVB (N := N) a = circleVB (N := N) b) ↦
        circlePtB_inj hN (congrArg Subtype.val h)
    calc 9 * ((N ^ 3 : ℕ) : ℝ) = ∑ _j : Fin (N ^ 3), (3 : ℝ) ^ 2 := by simp; ring
      _ ≤ ∑ j : Fin (N ^ 3), (visitTime σ (circleVB (N := N) j)) ^ 2 :=
          Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ (by norm_num) (hσ_B_delay j) 2
      _ = ∑ v ∈ (Finset.univ : Finset (Fin (N ^ 3))).image (circleVB (N := N)),
            (visitTime σ v) ^ 2 := h_img.symm
      _ ≤ ∑ v : ↥(circleSet N), (visitTime σ v) ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
  have h1 := Real.sqrt_le_sqrt hsq_ge
  rw [Real.sqrt_sq (lpCost_nonneg 2 σ), Real.sqrt_mul (by norm_num),
    show Real.sqrt 9 = 3 by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at h1
  exact h1

/-- **Section 1 Circle Lower Bound (`main.tex:347`)**: On the Euclidean plane `ℝ²`, the relative
performance `lpCost 2 σ / optLp 2 s` of an `L_∞`-optimal (path-TSP) route can be arbitrarily
large. -/
theorem circle_linf_vs_l2_unbounded :
    ∀ C : ℝ, ∃ (P : Finset (EuclideanSpace ℝ (Fin 2))) (s : ↥P) (σ : Route ↥P s),
      lpCost ⊤ σ = optLp ⊤ s ∧ C * optLp 2 s < lpCost 2 σ := by
  classical
  intro C
  set N : ℕ := max 32 (⌈8 * max C 1⌉₊ + 1)
  have hN : 32 ≤ N := le_max_left _ _
  have hN_C : 8 * max C 1 < (N : ℝ) := by
    have h1 : ⌈8 * max C 1⌉₊ + 1 ≤ N := le_max_right _ _
    have h2 : 8 * max C 1 ≤ (⌈8 * max C 1⌉₊ : ℝ) := Nat.le_ceil _
    have h3 : (⌈8 * max C 1⌉₊ : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast h1
    linarith
  obtain ⟨σ, hσ_opt, _⟩ := exists_optLp ⊤ (circleStart hN)
  refine ⟨circleSet N, circleStart hN, σ, hσ_opt, ?_⟩
  have hCW := circleCW_l2_le hN
  have hσ := circle_optLinf_l2_ge hN σ hσ_opt
  have hsqrt_pos : 0 < Real.sqrt ((N ^ 3 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
  have hopt_nn : 0 ≤ optLp 2 (circleStart hN) := optLp_nonneg 2 _
  by_cases hC0 : C ≤ 0
  · have : C * optLp 2 (circleStart hN) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hC0 hopt_nn
    linarith
  · push Not at hC0
    have hC_lt : C * (6 * circleU N) < 3 := by
      have hC_le : C ≤ max C 1 := le_max_left _ _
      have hpi : Real.pi < 4 := Real.pi_lt_four
      have h1 : 6 * C * Real.pi < 3 * (N : ℝ) := by nlinarith
      unfold circleU
      rw [show C * (6 * (Real.pi / (N : ℝ))) = 6 * C * Real.pi / (N : ℝ) by ring,
        div_lt_iff₀ (by positivity)]
      linarith
    have h1 : C * optLp 2 (circleStart hN) ≤
        C * (6 * circleU N * Real.sqrt ((N ^ 3 : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_left hCW hC0.le
    have h2 : C * (6 * circleU N * Real.sqrt ((N ^ 3 : ℕ) : ℝ)) <
        3 * Real.sqrt ((N ^ 3 : ℕ) : ℝ) := by
      have := mul_lt_mul_of_pos_right hC_lt hsqrt_pos; linarith
    linarith

end CircleExample

end Papers.arxiv_2107_10454

end
