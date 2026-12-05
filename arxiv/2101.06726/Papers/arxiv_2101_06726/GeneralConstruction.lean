module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Livinsky, "A construction for bipatite
   Tur\'an numbers", arXiv:2101.06726, https://arxiv.org/abs/2101.06726. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.FieldTheory.Finite.NormSystem
public import Papers.arxiv_2101_06726.FurediGraph

/-!
# Higher Complete Bipartite Freeness of Füredi Graphs $G(q, t)$

This module formalizes the algebraic and graph-theoretic constructions of Section 3 ("General
case") of Ivan Livinsky, *A construction for bipartite Turán numbers* (`arXiv:2101.06726v1`):

1. **Shifted norm-system bound over $\mathrm{GF}(q^r)$**: recalling the Kollár–Rónyai–Szabó
   norm-system bounds (`Papers.arxiv_2101_06726.ncard_norm_add_eq_le_factorial` and
   `Papers.arxiv_2101_06726.card_filter_norm_add_eq_le_factorial`) and specializing the
   geometric-sum power bound (`FiniteField.ncard_pow_geomSum_add_eq_le_factorial`) to the canonical
   finite field `Papers.arxiv_2101_06726.GaloisFieldOfPrimePow (q ^ r) (hq.pow hr)` shows that
   for any injective shifts `d : Fin r → GF(q^r)` and any targets `c : Fin r → GF(q^r)`, at most
   `r!` elements `x ∈ GF(q^r)` satisfy `(x + d i) ^ (∑ k ∈ range r, q ^ k) = c i` for all
   `i : Fin r`.
2. **$K_{r, (r - 1)! + 1}$-freeness and counting for $G(q^{r - 1}, q^{r - 2} + \cdots + q + 1)$**:
   expressing the last `r - 2` vertices among `r` pairwise distinct vertices in
   `Papers.arxiv_2101_06726.FurediVertex F H` as nonzero linear combinations
   `α_j • p_0 + β_j • p_1` of the first two produces `r - 1` distinct shifts
   `0, α_3 / β_3, …, α_r / β_r`, bounding common raw neighbors by `(r - 1)!`. For every prime
   power `q` and every `r ≥ 2`, $G(q^{r - 1}, \sum_{k = 0}^{r - 2} q^k)$ is
   $K_{r, (r - 1)! + 1}$-free, has `(q^{r - 1} + 1)(q - 1)` vertices, and has at least
   `(q^{2r - 2} - 1)(q - 1) / 2` edges.
3. **$K_{r, t^{r - 1}(r - 1)! + 1}$-freeness and counting for
   $G(q^{r - 1}, t(q^{r - 2} + \cdots + q + 1))$**: partitioning the `(r - 1)`-tuples of `(∑ q^k)`th
   powers inside the `t`-torsion subgroup of `Fˣ` into at most `t^{r - 1}` fibers of size at most
   `(r - 1)!` shows that for every prime power `q`, `r ≥ 2`, and `t ∣ q - 1`,
   $G(q^{r - 1}, t \sum_{k = 0}^{r - 2} q^k)$ is $K_{r, t^{r - 1}(r - 1)! + 1}$-free, has
   `(q^{r - 1} + 1)((q - 1) / t)` vertices, and has at least
   `(q^{2r - 2} - 1)(q - 1) / (2t)` edges.

## Main declarations

- `Papers.arxiv_2101_06726.ncard_norm_add_eq_le_factorial`,
  `Papers.arxiv_2101_06726.card_filter_norm_add_eq_le_factorial`,
  `Papers.arxiv_2101_06726.ncard_pow_geomSum_add_eq_galoisFieldOfPrimePow_le_factorial`,
  `Papers.arxiv_2101_06726.card_filter_pow_geomSum_add_eq_galoisFieldOfPrimePow_le_factorial`
- `Papers.arxiv_2101_06726.natCard_commonRawAdj_le_factorial`,
  `Papers.arxiv_2101_06726.free_completeBipartiteGraph_factorial_furediSubgroupGraph`,
  `Papers.arxiv_2101_06726.free_completeBipartiteGraph_factorial_furediGraph`
- `Papers.arxiv_2101_06726.card_furediQTVertex_pow_geomSum`,
  `Papers.arxiv_2101_06726.le_two_mul_card_edgeFinset_furediGraph_pow_geomSum`,
  `Papers.arxiv_2101_06726.div_two_le_card_edgeFinset_furediGraph_pow_geomSum`
- `Papers.arxiv_2101_06726.natCard_commonRawAdj_le_pow_mul_factorial`,
  `Papers.arxiv_2101_06726.free_completeBipartiteGraph_pow_mul_factorial_furediSubgroupGraph`,
  `Papers.arxiv_2101_06726.free_completeBipartiteGraph_pow_mul_factorial_furediGraph`
- `Papers.arxiv_2101_06726.mul_card_furediQTVertex_pow_mul_geomSum`,
  `Papers.arxiv_2101_06726.card_furediQTVertex_pow_mul_geomSum`,
  `Papers.arxiv_2101_06726.le_two_mul_mul_card_edgeFinset_furediGraph_pow_mul_geomSum`,
  `Papers.arxiv_2101_06726.div_le_card_edgeFinset_furediGraph_pow_mul_geomSum`
- `Papers.arxiv_2101_06726.card_furediQTVertex_twenty_seven_thirteen`,
  `Papers.arxiv_2101_06726.le_card_edgeFinset_furediGraph_twenty_seven_thirteen`,
  `Papers.arxiv_2101_06726.free_completeBipartiteGraph_furediGraph_twenty_seven_thirteen`,
  `Papers.arxiv_2101_06726.card_furediQTVertex_one_twenty_five_sixty_two`,
  `Papers.arxiv_2101_06726.le_card_edgeFinset_furediGraph_one_twenty_five_sixty_two`,
  `Papers.arxiv_2101_06726.free_completeBipartiteGraph_furediGraph_one_twenty_five_sixty_two`

## Source correspondence

All references below correspond to `arXiv:2101.06726v1` (`main.tex`,
Section 3, lines 195–272):

- Lemma 3.1 (``, lines 198–211):
  `Papers.arxiv_2101_06726.ncard_norm_add_eq_le_factorial`,
  `Papers.arxiv_2101_06726.card_filter_norm_add_eq_le_factorial`,
  `Papers.arxiv_2101_06726.ncard_pow_geomSum_add_eq_galoisFieldOfPrimePow_le_factorial`,
  `Papers.arxiv_2101_06726.card_filter_pow_geomSum_add_eq_galoisFieldOfPrimePow_le_factorial`
  (specializing `FiniteField.ncard_norm_add_eq_le_factorial`,
  `FiniteField.card_filter_norm_add_eq_le_factorial`,
  `FiniteField.ncard_pow_geomSum_add_eq_le_factorial`, and
  `FiniteField.card_filter_pow_geomSum_add_eq_le_factorial` from
  `PaperLib.FieldTheory.Finite.NormSystem`).
- Theorem 3.2 (``, lines 215–251):
  `Papers.arxiv_2101_06726.natCard_commonRawAdj_le_factorial`,
  `Papers.arxiv_2101_06726.free_completeBipartiteGraph_factorial_furediSubgroupGraph`,
  `Papers.arxiv_2101_06726.free_completeBipartiteGraph_factorial_furediGraph`.
- Vertex count $(q^{r - 1} + 1)(q - 1)$ and edge lower bound $\frac{1}{2}(q^{2r - 2} - 1)(q - 1)$
  for $G(q^{r - 1}, q^{r - 2} + \cdots + q + 1)$ (line 252):
  `Papers.arxiv_2101_06726.card_furediQTVertex_pow_geomSum`,
  `Papers.arxiv_2101_06726.le_two_mul_card_edgeFinset_furediGraph_pow_geomSum`,
  `Papers.arxiv_2101_06726.div_two_le_card_edgeFinset_furediGraph_pow_geomSum`.
- Theorem 3.3 (``, lines 258–271) and counting formulas for
  $G(q^{r - 1}, t(q^{r - 2} + \cdots + q + 1))$:
  `Papers.arxiv_2101_06726.natCard_commonRawAdj_le_pow_mul_factorial`,
  `Papers.arxiv_2101_06726.free_completeBipartiteGraph_pow_mul_factorial_furediSubgroupGraph`,
  `Papers.arxiv_2101_06726.free_completeBipartiteGraph_pow_mul_factorial_furediGraph`,
  `Papers.arxiv_2101_06726.mul_card_furediQTVertex_pow_mul_geomSum`,
  `Papers.arxiv_2101_06726.card_furediQTVertex_pow_mul_geomSum`,
  `Papers.arxiv_2101_06726.le_two_mul_mul_card_edgeFinset_furediGraph_pow_mul_geomSum`,
  `Papers.arxiv_2101_06726.div_le_card_edgeFinset_furediGraph_pow_mul_geomSum`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2101_06726

open Finset SimpleGraph

/-! ### 1. Shifted Norm-System Bound over $\mathrm{GF}(q^r)$ -/

/-- Recall of `FiniteField.ncard_norm_add_eq_le_factorial` (Lemma 3.1): for any extension `L / K`
of fields with `L` finite, any `c : Fin (Module.finrank K L) → L`, and any injective tuple
`d : Fin (Module.finrank K L) → L`, at most `(Module.finrank K L).factorial` elements `x : L`
satisfy `algebraMap K L (Algebra.norm K (x + d i)) = c i` for all `i`. -/
theorem ncard_norm_add_eq_le_factorial {K L : Type*} [Field K] [Field L] [Finite L] [Algebra K L]
    (c d : Fin (Module.finrank K L) → L) (hd : Function.Injective d) :
    Set.ncard {x : L | ∀ i : Fin (Module.finrank K L),
        algebraMap K L (Algebra.norm K (x + d i)) = c i} ≤
      (Module.finrank K L).factorial :=
  FiniteField.ncard_norm_add_eq_le_factorial c d hd

/-- Recall of `FiniteField.card_filter_norm_add_eq_le_factorial` (Lemma 3.1): for any extension
`L / K` of fields with `L` finite (`[Fintype L]`), any `c : Fin (Module.finrank K L) → L`, and any
injective tuple `d : Fin (Module.finrank K L) → L`, at most `(Module.finrank K L).factorial`
elements `x : L` satisfy `algebraMap K L (Algebra.norm K (x + d i)) = c i` for all `i`. -/
theorem card_filter_norm_add_eq_le_factorial {K L : Type*} [Field K] [Field L] [Fintype L]
    [Algebra K L] (c d : Fin (Module.finrank K L) → L) (hd : Function.Injective d)
    [DecidablePred fun x : L ↦
      ∀ i : Fin (Module.finrank K L), algebraMap K L (Algebra.norm K (x + d i)) = c i] :
    #(Finset.univ.filter fun x : L ↦
      ∀ i : Fin (Module.finrank K L),
        algebraMap K L (Algebra.norm K (x + d i)) = c i) ≤
      (Module.finrank K L).factorial :=
  FiniteField.card_filter_norm_add_eq_le_factorial c d hd

/-- Over the canonical finite field $\mathrm{GF}(q^r)$ (`hq : IsPrimePow q`, `hr : r ≠ 0`), for any
targets `c : Fin r → GF(q^r)` and any injective tuple `d : Fin r → GF(q^r)`, at most `r.factorial`
elements `x` satisfy `(x + d i) ^ (∑ k ∈ Finset.range r, q ^ k) = c i` for all `i : Fin r`. -/
theorem ncard_pow_geomSum_add_eq_galoisFieldOfPrimePow_le_factorial
    {q r : ℕ} (hq : IsPrimePow q) (hr : r ≠ 0)
    (c d : Fin r → GaloisFieldOfPrimePow (q ^ r) (hq.pow hr))
    (hd : Function.Injective d) :
    Set.ncard {x : GaloisFieldOfPrimePow (q ^ r) (hq.pow hr) |
      ∀ i : Fin r, (x + d i) ^ (∑ k ∈ Finset.range r, q ^ k) = c i} ≤ r.factorial :=
  FiniteField.ncard_pow_geomSum_add_eq_le_factorial (Nat.one_le_iff_ne_zero.mpr hr)
    (natCard_galoisFieldOfPrimePow (q ^ r) (hq.pow hr)) c d hd

/-- `Finset.filter` form of the shifted norm-system bound over $\mathrm{GF}(q^r)$: for any prime
power `q`, nonzero `r`, targets `c`, and injective shifts `d`, at most `r.factorial` elements `x`
of `GaloisFieldOfPrimePow (q ^ r) (hq.pow hr)` satisfy
`(x + d i) ^ (∑ k ∈ Finset.range r, q ^ k) = c i` for all `i : Fin r`. -/
theorem card_filter_pow_geomSum_add_eq_galoisFieldOfPrimePow_le_factorial
    {q r : ℕ} (hq : IsPrimePow q) (hr : r ≠ 0)
    (c d : Fin r → GaloisFieldOfPrimePow (q ^ r) (hq.pow hr))
    (hd : Function.Injective d)
    [DecidablePred fun x : GaloisFieldOfPrimePow (q ^ r) (hq.pow hr) ↦
      ∀ i : Fin r, (x + d i) ^ (∑ k ∈ Finset.range r, q ^ k) = c i] :
    #(Finset.univ.filter fun x : GaloisFieldOfPrimePow (q ^ r) (hq.pow hr) ↦
      ∀ i : Fin r, (x + d i) ^ (∑ k ∈ Finset.range r, q ^ k) = c i) ≤ r.factorial :=
  FiniteField.card_filter_pow_geomSum_add_eq_le_factorial (Nat.one_le_iff_ne_zero.mpr hr)
    (card_galoisFieldOfPrimePow (q ^ r) (hq.pow hr)) c d hd

/-! ### 2. Linear-Combination Shifts and $K_{r, (r - 1)! + 1}$-Freeness -/

section GeneralBipartiteFreeness

private lemma geomSum_mul_sub_one {q : ℕ} (hq : 1 ≤ q) (m : ℕ) :
    (∑ k ∈ Finset.range m, q ^ k) * (q - 1) = q ^ m - 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, add_mul, ih]
    have hpow_m : 1 ≤ q ^ m := Nat.one_le_pow m q hq
    have hpow_le : q ^ m ≤ q ^ (m + 1) := Nat.pow_le_pow_right hq (Nat.le_succ m)
    have hterm : q ^ m * (q - 1) = q ^ (m + 1) - q ^ m := by
      rw [Nat.mul_sub_one, ← pow_succ]
    omega

private lemma geomSum_pos {q m : ℕ} (hm : 1 ≤ m) :
    0 < ∑ k ∈ Finset.range m, q ^ k := by
  have hmem : 0 ∈ Finset.range m := Finset.mem_range.mpr hm
  have hle : q ^ 0 ≤ ∑ k ∈ Finset.range m, q ^ k :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hmem
  rw [pow_zero] at hle
  omega

private lemma sq_pow_sub_one_eq {q r : ℕ} (hq : 1 ≤ q) :
    (q ^ (r - 1)) ^ 2 - 1 =
      (∑ k ∈ Finset.range (r - 1), q ^ k) * ((q ^ (r - 1) + 1) * (q - 1)) := by
  set A := q ^ (r - 1)
  have hA : 1 ≤ A := Nat.one_le_pow (r - 1) q hq
  have hA2 : 1 ≤ A ^ 2 := by nlinarith
  have hdiff : A ^ 2 - 1 = (A + 1) * (A - 1) := by
    zify [hA, hA2]
    ring
  rw [hdiff, ← geomSum_mul_sub_one hq (r - 1)]
  ring

private lemma exists_injective_shifts_of_common_furediRawAdj
    {F : Type*} [Field F] {H : Subgroup Fˣ} {r : ℕ} (hr : 2 ≤ r)
    {u : Fin r → FurediVertex F H} (hu : Function.Injective u)
    (w₀ : FurediVertex F H) (hw₀ : ∀ i : Fin r, furediRawAdj H (u i) w₀) :
    ∃ (p₀ p₁ : F × F) (hp₀ : p₀ ≠ 0) (hp₁ : p₁ ≠ 0) (d β' : Fin (r - 1) → F),
      FurediVertex.mk (H := H) p₀ hp₀ = u ⟨0, by omega⟩ ∧
      FurediVertex.mk (H := H) p₁ hp₁ = u ⟨1, by omega⟩ ∧
      FurediVertex.mk (H := H) p₀ hp₀ ≠ FurediVertex.mk p₁ hp₁ ∧
      Function.Injective d ∧
      (∀ k : Fin (r - 1), β' k ≠ 0) ∧
      (∀ w : FurediVertex F H, (∀ i : Fin r, furediRawAdj H (u i) w) →
        ∀ k : Fin (r - 1),
          memUnitsSubgroup H (β' k * (commonRawAdjRatio H p₀ p₁ w + d k))) := by
  let p : Fin r → F × F := fun i ↦ (FurediVertex.exists_rep (u i)).choose
  have hp : ∀ i : Fin r, p i ≠ 0 :=
    fun i ↦ (FurediVertex.exists_rep (u i)).choose_spec.choose
  have hmk : ∀ i : Fin r, FurediVertex.mk (H := H) (p i) (hp i) = u i :=
    fun i ↦ (FurediVertex.exists_rep (u i)).choose_spec.choose_spec
  let i₀ : Fin r := ⟨0, by omega⟩
  let i₁ : Fin r := ⟨1, by omega⟩
  have hi₀₁ : i₀ ≠ i₁ := by
    intro h
    simpa [i₀, i₁] using congrArg Fin.val h
  have hne₀₁ : FurediVertex.mk (H := H) (p i₀) (hp i₀) ≠ FurediVertex.mk (p i₁) (hp i₁) := by
    rw [hmk i₀, hmk i₁]
    exact hu.ne hi₀₁
  have hw₀_p : ∀ i : Fin r, furediRawAdj H (FurediVertex.mk (p i) (hp i)) w₀ :=
    fun i ↦ (hmk i).symm ▸ hw₀ i
  have hdet : (p i₀).1 * (p i₁).2 - (p i₀).2 * (p i₁).1 ≠ 0 :=
    det_ne_zero_of_common_furediRawAdj (hp i₀) (hp i₁) hne₀₁ (hw₀_p i₀) (hw₀_p i₁)
  let idx : Fin (r - 2) → Fin r := fun j ↦ ⟨j.1 + 2, by omega⟩
  let ab : Fin (r - 2) → F × F := fun j ↦
    (existsUnique_linear_combination_of_det_ne_zero hdet (p (idx j))).choose
  have hab₁ : ∀ j : Fin (r - 2), (ab j).1 * (p i₀).1 + (ab j).2 * (p i₁).1 = (p (idx j)).1 :=
    fun j ↦ (existsUnique_linear_combination_of_det_ne_zero hdet (p (idx j))).choose_spec.1.1
  have hab₂ : ∀ j : Fin (r - 2), (ab j).1 * (p i₀).2 + (ab j).2 * (p i₁).2 = (p (idx j)).2 :=
    fun j ↦ (existsUnique_linear_combination_of_det_ne_zero hdet (p (idx j))).choose_spec.1.2
  let r₀ : F := commonRawAdjRatio H (p i₀) (p i₁) w₀
  have hr₀ : memUnitsSubgroup H r₀ :=
    memUnitsSubgroup_commonRawAdjRatio (hp i₀) (hp i₁) (hw₀_p i₀) (hw₀_p i₁)
  have hz₀ : ∀ j : Fin (r - 2), memUnitsSubgroup H ((ab j).1 + (ab j).2 * r₀) := fun j ↦
    memUnitsSubgroup_add_mul_commonRawAdjRatio (hp i₀) (hp (idx j)) (hab₁ j) (hab₂ j)
      (hw₀_p i₀) (hw₀_p (idx j))
  have hα_ne : ∀ j : Fin (r - 2), (ab j).1 ≠ 0 := by
    intro j h0
    have hmem_mul : memUnitsSubgroup H ((ab j).2 * r₀) := by
      have hz := hz₀ j
      rwa [h0, zero_add] at hz
    have hmem_β : memUnitsSubgroup H (ab j).2 := by
      have hdiv := hmem_mul.div hr₀
      rwa [mul_div_cancel_right₀ _ hr₀.ne_zero] at hdiv
    rcases (memUnitsSubgroup_def H _).mp hmem_β with ⟨v, hv, hv_eq⟩
    have heq_mk : FurediVertex.mk (H := H) (p (idx j)) (hp (idx j)) =
        FurediVertex.mk (p i₁) (hp i₁) := by
      rw [FurediVertex.mk_eq_mk_iff]
      refine ⟨⟨v, hv⟩, ?_, ?_⟩
      · rw [hv_eq, ← hab₁ j, h0, zero_mul, zero_add]
      · rw [hv_eq, ← hab₂ j, h0, zero_mul, zero_add]
    rw [hmk (idx j), hmk i₁] at heq_mk
    have hij := congrArg Fin.val (hu heq_mk)
    dsimp [idx, i₁] at hij
    omega
  have hβ_ne : ∀ j : Fin (r - 2), (ab j).2 ≠ 0 := by
    intro j h0
    have hmem_α : memUnitsSubgroup H (ab j).1 := by
      have hz := hz₀ j
      rwa [h0, zero_mul, add_zero] at hz
    rcases (memUnitsSubgroup_def H _).mp hmem_α with ⟨v, hv, hv_eq⟩
    have heq_mk : FurediVertex.mk (H := H) (p (idx j)) (hp (idx j)) =
        FurediVertex.mk (p i₀) (hp i₀) := by
      rw [FurediVertex.mk_eq_mk_iff]
      refine ⟨⟨v, hv⟩, ?_, ?_⟩
      · rw [hv_eq, ← hab₁ j, h0, zero_mul, add_zero]
      · rw [hv_eq, ← hab₂ j, h0, zero_mul, add_zero]
    rw [hmk (idx j), hmk i₀] at heq_mk
    have hij := congrArg Fin.val (hu heq_mk)
    dsimp [idx, i₀] at hij
    omega
  have hdiv_inj : Function.Injective (fun j : Fin (r - 2) ↦ (ab j).1 / (ab j).2) := by
    intro j₁ j₂ hdiv
    dsimp only at hdiv
    let c : F := (ab j₁).2 / (ab j₂).2
    have hβ_scale : (ab j₁).2 = c * (ab j₂).2 := (div_mul_cancel₀ _ (hβ_ne j₂)).symm
    have hα_scale : (ab j₁).1 = c * (ab j₂).1 := by
      calc
        (ab j₁).1 = ((ab j₁).1 / (ab j₁).2) * (ab j₁).2 :=
          (div_mul_cancel₀ _ (hβ_ne j₁)).symm
        _ = ((ab j₂).1 / (ab j₂).2) * (c * (ab j₂).2) := by rw [hdiv, ← hβ_scale]
        _ = c * (((ab j₂).1 / (ab j₂).2) * (ab j₂).2) := by ring
        _ = c * (ab j₂).1 := by rw [div_mul_cancel₀ _ (hβ_ne j₂)]
    have hc_eq : ((ab j₁).1 + (ab j₁).2 * r₀) / ((ab j₂).1 + (ab j₂).2 * r₀) = c := by
      have hnum : (ab j₁).1 + (ab j₁).2 * r₀ = c * ((ab j₂).1 + (ab j₂).2 * r₀) := by
        rw [hα_scale, hβ_scale]
        ring
      rw [hnum, mul_div_cancel_right₀ c (hz₀ j₂).ne_zero]
    have hc_mem : memUnitsSubgroup H c := hc_eq ▸ (hz₀ j₁).div (hz₀ j₂)
    rcases (memUnitsSubgroup_def H _).mp hc_mem with ⟨v, hv, hv_eq⟩
    have heq_mk : FurediVertex.mk (H := H) (p (idx j₁)) (hp (idx j₁)) =
        FurediVertex.mk (p (idx j₂)) (hp (idx j₂)) := by
      rw [FurediVertex.mk_eq_mk_iff]
      refine ⟨⟨v, hv⟩, ?_, ?_⟩
      · rw [hv_eq, ← hab₁ j₁, ← hab₁ j₂, hα_scale, hβ_scale]
        ring
      · rw [hv_eq, ← hab₂ j₁, ← hab₂ j₂, hα_scale, hβ_scale]
        ring
    rw [hmk (idx j₁), hmk (idx j₂)] at heq_mk
    have hij := congrArg Fin.val (hu heq_mk)
    dsimp [idx] at hij
    exact Fin.ext (by omega)
  let d : Fin (r - 1) → F := fun k ↦
    if hk : k.1 = 0 then 0
    else (ab ⟨k.1 - 1, by omega⟩).1 / (ab ⟨k.1 - 1, by omega⟩).2
  let β' : Fin (r - 1) → F := fun k ↦
    if hk : k.1 = 0 then 1
    else (ab ⟨k.1 - 1, by omega⟩).2
  refine ⟨p i₀, p i₁, hp i₀, hp i₁, d, β', hmk i₀, hmk i₁, hne₀₁, ?_, ?_, ?_⟩
  · intro k₁ k₂ hdk
    dsimp [d] at hdk
    split_ifs at hdk with hk₁ hk₂
    · exact Fin.ext (by omega)
    · exact False.elim (div_ne_zero (hα_ne _) (hβ_ne _) hdk.symm)
    · exact False.elim (div_ne_zero (hα_ne _) (hβ_ne _) hdk)
    · have hj := congrArg Fin.val (hdiv_inj hdk)
      dsimp at hj
      exact Fin.ext (by omega)
  · intro k
    dsimp [β']
    split_ifs with hk
    · exact one_ne_zero
    · exact hβ_ne _
  · intro w hw k
    have hw_p : ∀ i : Fin r, furediRawAdj H (FurediVertex.mk (p i) (hp i)) w :=
      fun i ↦ (hmk i).symm ▸ hw i
    dsimp [d, β']
    split_ifs with hk
    · rw [one_mul, add_zero]
      exact memUnitsSubgroup_commonRawAdjRatio (hp i₀) (hp i₁) (hw_p i₀) (hw_p i₁)
    · let j : Fin (r - 2) := ⟨k.1 - 1, by omega⟩
      have hlin :
          (ab j).2 * (commonRawAdjRatio H (p i₀) (p i₁) w + (ab j).1 / (ab j).2) =
            (ab j).1 + (ab j).2 * commonRawAdjRatio H (p i₀) (p i₁) w := by
        rw [mul_add, mul_div_cancel₀ _ (hβ_ne j), add_comm]
      rw [hlin]
      exact memUnitsSubgroup_add_mul_commonRawAdjRatio (hp i₀) (hp (idx j)) (hab₁ j) (hab₂ j)
        (hw_p i₀) (hw_p (idx j))

private lemma free_completeBipartiteGraph_of_natCard_commonRawAdj_le
    {F : Type*} [Field F] [Finite F] {H : Subgroup Fˣ} {r B : ℕ}
    (hbound : ∀ {u : Fin r → FurediVertex F H}, Function.Injective u →
      Nat.card { w : FurediVertex F H // ∀ i : Fin r, furediRawAdj H (u i) w } ≤ B) :
    (completeBipartiteGraph (Fin r) (Fin (B + 1))).Free (furediSubgroupGraph F H) := by
  rintro ⟨c⟩
  let u : Fin r → FurediVertex F H := fun i ↦ c (Sum.inl i)
  have hu : Function.Injective u := fun i₁ i₂ h ↦ Sum.inl_injective (c.injective h)
  let g : Fin (B + 1) → { w : FurediVertex F H // ∀ i : Fin r, furediRawAdj H (u i) w } :=
    fun j ↦ ⟨c (Sum.inr j), fun i ↦ (c.toHom.map_adj (by simp [completeBipartiteGraph_adj])).2⟩
  have hg : Function.Injective g := fun j₁ j₂ hj ↦
    Sum.inr_injective (c.injective (congrArg Subtype.val hj))
  have hle : Nat.card (Fin (B + 1)) ≤ B :=
    (Nat.card_le_card_of_injective g hg).trans (hbound hu)
  rw [Nat.card_fin] at hle
  omega

/-- Over a finite field `F` of cardinality `q ^ (r - 1)` (`r ≥ 2`) with a subgroup `H : Subgroup Fˣ`
of cardinality `∑ k ∈ Finset.range (r - 1), q ^ k`, any `r` pairwise distinct vertices in
`FurediVertex F H` share at most `(r - 1).factorial` common raw neighbors. -/
theorem natCard_commonRawAdj_le_factorial {F : Type*} [Field F] [Fintype F]
    {H : Subgroup Fˣ} {q r : ℕ} (hr : 2 ≤ r)
    (hF : Fintype.card F = q ^ (r - 1))
    (hH : Nat.card H = ∑ k ∈ Finset.range (r - 1), q ^ k)
    {u : Fin r → FurediVertex F H} (hu : Function.Injective u) :
    Nat.card { w : FurediVertex F H // ∀ i : Fin r, furediRawAdj H (u i) w } ≤
      (r - 1).factorial := by
  classical
  have hH_eq : H = unitsPowKerSubgroup F (∑ k ∈ Finset.range (r - 1), q ^ k) :=
    eq_unitsPowKerSubgroup_of_card_eq hH
  subst hH_eq
  let S := ∑ k ∈ Finset.range (r - 1), q ^ k
  by_cases hne :
      Nonempty
        { w : FurediVertex F (unitsPowKerSubgroup F S) //
          ∀ i : Fin r, furediRawAdj (unitsPowKerSubgroup F S) (u i) w }
  · obtain ⟨w₀, hw₀⟩ := hne
    obtain ⟨p₀, p₁, hp₀, hp₁, d, β', hu₀, hu₁, hne₀₁, hd, hβ', hmem⟩ :=
      exists_injective_shifts_of_common_furediRawAdj hr hu w₀ hw₀
    let c : Fin (r - 1) → F := fun k ↦ (β' k ^ S)⁻¹
    let Sol : Set F := {x : F | ∀ k : Fin (r - 1), (x + d k) ^ S = c k}
    let f :
        { w : FurediVertex F (unitsPowKerSubgroup F S) //
          ∀ i : Fin r, furediRawAdj (unitsPowKerSubgroup F S) (u i) w } → Sol :=
      fun w ↦ ⟨commonRawAdjRatio (unitsPowKerSubgroup F S) p₀ p₁ w.1, fun k ↦ by
        have hm := hmem w.1 w.2 k
        rw [memUnitsSubgroup_unitsPowKerSubgroup_iff, mul_pow] at hm
        exact eq_inv_of_mul_eq_one_right hm.2⟩
    have hf : Function.Injective f := by
      intro w₁ w₂ heq
      have hratio :
          commonRawAdjRatio (unitsPowKerSubgroup F S) p₀ p₁ w₁.1 =
            commonRawAdjRatio (unitsPowKerSubgroup F S) p₀ p₁ w₂.1 :=
        congrArg Subtype.val heq
      ext1
      exact injOn_commonRawAdjRatio hp₀ hp₁ hne₀₁
        (hu₀.symm ▸ w₁.2 ⟨0, by omega⟩) (hu₁.symm ▸ w₁.2 ⟨1, by omega⟩)
        (hu₀.symm ▸ w₂.2 ⟨0, by omega⟩) hratio
    calc
      Nat.card
          { w : FurediVertex F (unitsPowKerSubgroup F S) //
            ∀ i : Fin r, furediRawAdj (unitsPowKerSubgroup F S) (u i) w }
        ≤ Nat.card Sol := Nat.card_le_card_of_injective f hf
      _ = Sol.ncard := (Set.ncard_def Sol).symm
      _ ≤ (r - 1).factorial :=
          FiniteField.ncard_pow_geomSum_add_eq_le_factorial (by omega)
            (Nat.card_eq_fintype_card.trans hF) c d hd
  · have _ :
        IsEmpty
          { w : FurediVertex F (unitsPowKerSubgroup F S) //
            ∀ i : Fin r, furediRawAdj (unitsPowKerSubgroup F S) (u i) w } :=
      not_nonempty_iff.mp hne
    rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero]
    exact Nat.zero_le _

/-- For any finite field `F` of cardinality `q ^ (r - 1)` (`r ≥ 2`) and any subgroup
`H : Subgroup Fˣ` of cardinality `∑ k ∈ Finset.range (r - 1), q ^ k`, the graph
`furediSubgroupGraph F H` is $K_{r, (r - 1)! + 1}$-free. -/
theorem free_completeBipartiteGraph_factorial_furediSubgroupGraph
    {F : Type*} [Field F] [Fintype F] {H : Subgroup Fˣ} {q r : ℕ} (hr : 2 ≤ r)
    (hF : Fintype.card F = q ^ (r - 1))
    (hH : Nat.card H = ∑ k ∈ Finset.range (r - 1), q ^ k) :
    (completeBipartiteGraph (Fin r) (Fin ((r - 1).factorial + 1))).Free
      (furediSubgroupGraph F H) :=
  free_completeBipartiteGraph_of_natCard_commonRawAdj_le
    (natCard_commonRawAdj_le_factorial hr hF hH)

/-- For every prime power `q` and every `r ≥ 2`, Füredi's graph
$G(q^{r - 1}, q^{r - 2} + \cdots + q + 1)$ is $K_{r, (r - 1)! + 1}$-free. -/
theorem free_completeBipartiteGraph_factorial_furediGraph
    {q r : ℕ} (hq : IsPrimePow q) (hr : 2 ≤ r) :
    (completeBipartiteGraph (Fin r) (Fin ((r - 1).factorial + 1))).Free
      (furediGraph (q ^ (r - 1)) (hq.pow (by omega)) (∑ k ∈ Finset.range (r - 1), q ^ k)) := by
  have hdvd : (∑ k ∈ Finset.range (r - 1), q ^ k) ∣ q ^ (r - 1) - 1 :=
    ⟨q - 1, (geomSum_mul_sub_one hq.one_lt.le (r - 1)).symm⟩
  exact free_completeBipartiteGraph_factorial_furediSubgroupGraph hr
    (card_galoisFieldOfPrimePow (q ^ (r - 1)) (hq.pow (by omega)))
    (natCard_unitsPowKerSubgroup (by simpa using hdvd))

/-! ### 3. Vertex Count and Edge Lower Bound for $G(q^{r - 1}, q^{r - 2} + \cdots + q + 1)$ -/

/-- For every prime power `q` and every `r ≥ 2`, the graph
$G(q^{r - 1}, q^{r - 2} + \cdots + q + 1)$ has `(q ^ (r - 1) + 1) * (q - 1)` vertices. -/
theorem card_furediQTVertex_pow_geomSum {q r : ℕ} (hq : IsPrimePow q) (hr : 2 ≤ r) :
    Fintype.card
      (FurediQTVertex (q ^ (r - 1)) (hq.pow (by omega)) (∑ k ∈ Finset.range (r - 1), q ^ k)) =
      (q ^ (r - 1) + 1) * (q - 1) := by
  let S := ∑ k ∈ Finset.range (r - 1), q ^ k
  have hdvd : S ∣ q ^ (r - 1) - 1 :=
    ⟨q - 1, (geomSum_mul_sub_one hq.one_lt.le (r - 1)).symm⟩
  have hmul := mul_card_furediQTVertex (hq.pow (by omega)) hdvd
  rw [sq_pow_sub_one_eq hq.one_lt.le] at hmul
  exact Nat.mul_left_cancel (geomSum_pos (by omega)) hmul

/-- Cleared-denominator natural-number edge lower bound
`(q ^ (2 * r - 2) - 1) * (q - 1) ≤ 2 * #E(G(q^{r - 1}, q^{r - 2} + ⋯ + q + 1))` for every prime
power `q` and every `r ≥ 2`. -/
theorem le_two_mul_card_edgeFinset_furediGraph_pow_geomSum
    {q r : ℕ} (hq : IsPrimePow q) (hr : 2 ≤ r) :
    (q ^ (2 * r - 2) - 1) * (q - 1) ≤
      2 * #(furediGraph (q ^ (r - 1)) (hq.pow (by omega))
        (∑ k ∈ Finset.range (r - 1), q ^ k)).edgeFinset := by
  let S := ∑ k ∈ Finset.range (r - 1), q ^ k
  have hdvd : S ∣ q ^ (r - 1) - 1 :=
    ⟨q - 1, (geomSum_mul_sub_one hq.one_lt.le (r - 1)).symm⟩
  have hle := le_two_mul_mul_card_edgeFinset_furediGraph (hq.pow (by omega)) hdvd
  have hpow : (q ^ (r - 1)) ^ 2 = q ^ (2 * r - 2) := by
    rw [← pow_mul]
    congr 1
    omega
  have hlhs : ((q ^ (r - 1)) ^ 2 - 1) * (q ^ (r - 1) - 1) =
      S * ((q ^ (2 * r - 2) - 1) * (q - 1)) := by
    rw [hpow, ← geomSum_mul_sub_one hq.one_lt.le (r - 1)]
    ring
  have hrhs :
      2 * S * #(furediGraph (q ^ (r - 1)) (hq.pow (by omega)) S).edgeFinset =
        S * (2 * #(furediGraph (q ^ (r - 1)) (hq.pow (by omega)) S).edgeFinset) := by
    ring
  rw [hlhs, hrhs] at hle
  exact Nat.le_of_mul_le_mul_left hle (geomSum_pos (by omega))

/-- Real-number edge lower bound
`((q : ℝ) ^ (2 * r - 2) - 1) * ((q : ℝ) - 1) / 2 ≤ #E(G(q^{r - 1}, q^{r - 2} + ⋯ + q + 1))` for
every prime power `q` and every `r ≥ 2`. -/
theorem div_two_le_card_edgeFinset_furediGraph_pow_geomSum
    {q r : ℕ} (hq : IsPrimePow q) (hr : 2 ≤ r) :
    ((q : ℝ) ^ (2 * r - 2) - 1) * ((q : ℝ) - 1) / 2 ≤
      (#(furediGraph (q ^ (r - 1)) (hq.pow (by omega))
        (∑ k ∈ Finset.range (r - 1), q ^ k)).edgeFinset : ℝ) := by
  have hq1 : 1 ≤ q := hq.one_lt.le
  have hqpow : 1 ≤ q ^ (2 * r - 2) := Nat.one_le_pow (2 * r - 2) q hq1
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2)]
  have hnat :
      (((q ^ (2 * r - 2) - 1) * (q - 1) : ℕ) : ℝ) ≤
        ((2 * #(furediGraph (q ^ (r - 1)) (hq.pow (by omega))
          (∑ k ∈ Finset.range (r - 1), q ^ k)).edgeFinset : ℕ) : ℝ) := by
    exact_mod_cast le_two_mul_card_edgeFinset_furediGraph_pow_geomSum hq hr
  push_cast [hq1, hqpow] at hnat
  linarith

/-! ### 4. Subgroup Multiples and $K_{r, t^{r - 1}(r - 1)! + 1}$-Freeness -/

/-- Over a finite field `F` of cardinality `q ^ (r - 1)` (`r ≥ 2`) with a subgroup `H : Subgroup Fˣ`
of cardinality `t * ∑ k ∈ Finset.range (r - 1), q ^ k`, any `r` pairwise distinct vertices in
`FurediVertex F H` share at most `t ^ (r - 1) * (r - 1).factorial` common raw neighbors. -/
theorem natCard_commonRawAdj_le_pow_mul_factorial {F : Type*} [Field F] [Fintype F]
    {H : Subgroup Fˣ} {q r t : ℕ} (hr : 2 ≤ r)
    (hF : Fintype.card F = q ^ (r - 1))
    (hH : Nat.card H = t * ∑ k ∈ Finset.range (r - 1), q ^ k)
    {u : Fin r → FurediVertex F H} (hu : Function.Injective u) :
    Nat.card { w : FurediVertex F H // ∀ i : Fin r, furediRawAdj H (u i) w } ≤
      t ^ (r - 1) * (r - 1).factorial := by
  classical
  have hdvd_F : (t * ∑ k ∈ Finset.range (r - 1), q ^ k) ∣ Fintype.card F - 1 := by
    have hcard_units : Nat.card Fˣ = Fintype.card F - 1 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_units]
    rw [← hH, ← hcard_units]
    exact Subgroup.card_subgroup_dvd_card H
  have hH_eq : H = unitsPowKerSubgroup F (t * ∑ k ∈ Finset.range (r - 1), q ^ k) :=
    eq_unitsPowKerSubgroup_of_card_eq hH
  subst hH_eq
  let S := ∑ k ∈ Finset.range (r - 1), q ^ k
  let H₀ := unitsPowKerSubgroup F (t * S)
  by_cases hne : Nonempty { w : FurediVertex F H₀ // ∀ i : Fin r, furediRawAdj H₀ (u i) w }
  · obtain ⟨w₀, hw₀⟩ := hne
    obtain ⟨p₀, p₁, hp₀, hp₁, d, β', hu₀, hu₁, hne₀₁, hd, hβ', hmem⟩ :=
      exists_injective_shifts_of_common_furediRawAdj hr hu w₀ hw₀
    have ht_dvd : t ∣ Fintype.card F - 1 := dvd_trans (dvd_mul_right t S) hdvd_F
    let K := unitsPowKerSubgroup F t
    let _ : Fintype K := Fintype.ofFinite K
    have hK_card : Fintype.card K = t := card_unitsPowKerSubgroup ht_dvd
    let W : Finset (FurediVertex F H₀) :=
      Finset.univ.filter fun w ↦ ∀ i : Fin r, furediRawAdj H₀ (u i) w
    let X : Finset F := W.image (commonRawAdjRatio H₀ p₀ p₁)
    have hW_card :
        Nat.card { w : FurediVertex F H₀ // ∀ i : Fin r, furediRawAdj H₀ (u i) w } = #X := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      refine (Finset.card_image_of_injOn fun w₁ hw₁ w₂ hw₂ hratio ↦ ?_).symm
      have hw₁_all := (Finset.mem_filter.mp hw₁).2
      have hw₂_all := (Finset.mem_filter.mp hw₂).2
      exact injOn_commonRawAdjRatio hp₀ hp₁ hne₀₁
        (hu₀.symm ▸ hw₁_all ⟨0, by omega⟩) (hu₁.symm ▸ hw₁_all ⟨1, by omega⟩)
        (hu₀.symm ▸ hw₂_all ⟨0, by omega⟩) hratio
    let φ : F → (Fin (r - 1) → K) := fun x k ↦
      let y : F := (β' k * (x + d k)) ^ S
      if hy : y ≠ 0 ∧ y ^ t = 1 then
        ⟨Units.mk0 y hy.1, by
          rw [mem_unitsPowKerSubgroup_iff]
          ext
          simpa using hy.2⟩
      else 1
    have hφ_mem : ∀ x ∈ X, ∀ k : Fin (r - 1),
        (((φ x k : K) : Fˣ) : F) = β' k ^ S * (x + d k) ^ S := by
      intro x hx k
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hx
      have hm := hmem w (Finset.mem_filter.mp hw).2 k
      rw [memUnitsSubgroup_unitsPowKerSubgroup_iff] at hm
      have hy_ne : (β' k * (commonRawAdjRatio H₀ p₀ p₁ w + d k)) ^ S ≠ 0 :=
        pow_ne_zero S hm.1
      have hy_pow : ((β' k * (commonRawAdjRatio H₀ p₀ p₁ w + d k)) ^ S) ^ t = 1 := by
        rw [← pow_mul, mul_comm S t, hm.2]
      dsimp only [φ]
      split_ifs with hy
      · rw [Units.val_mk0, mul_pow]
      · exact False.elim (hy ⟨hy_ne, hy_pow⟩)
    have hfiber : ∀ g : Fin (r - 1) → K,
        #(X.filter fun x ↦ φ x = g) ≤ (r - 1).factorial := by
      intro g
      let cg : Fin (r - 1) → F := fun k ↦ (((g k : K) : Fˣ) : F) * (β' k ^ S)⁻¹
      have hsub : X.filter (fun x ↦ φ x = g) ⊆
          Finset.univ.filter (fun x : F ↦ ∀ k : Fin (r - 1), (x + d k) ^ S = cg k) := by
        intro x hx
        rcases Finset.mem_filter.mp hx with ⟨hxX, hφx⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ x, fun k ↦ ?_⟩
        have hval : (((g k : K) : Fˣ) : F) = β' k ^ S * (x + d k) ^ S := by
          rw [← hφx]
          exact hφ_mem x hxX k
        have hβS : β' k ^ S ≠ 0 := pow_ne_zero S (hβ' k)
        dsimp only [cg]
        rw [hval, mul_right_comm, mul_inv_cancel₀ hβS, one_mul]
      exact (Finset.card_le_card hsub).trans
        (FiniteField.card_filter_pow_geomSum_add_eq_le_factorial (by omega) hF cg d hd)
    rw [hW_card, Finset.card_eq_sum_card_fiberwise (f := φ) (t := Finset.univ)
      (fun x _ ↦ Finset.mem_univ (φ x))]
    calc
      ∑ g : Fin (r - 1) → K, #(X.filter fun x ↦ φ x = g)
        ≤ ∑ _g : Fin (r - 1) → K, (r - 1).factorial :=
          Finset.sum_le_sum fun g _ ↦ hfiber g
      _ = Fintype.card (Fin (r - 1) → K) * (r - 1).factorial := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
      _ = t ^ (r - 1) * (r - 1).factorial := by
          rw [Fintype.card_fun, hK_card, Fintype.card_fin]
  · have _ : IsEmpty { w : FurediVertex F H₀ // ∀ i : Fin r, furediRawAdj H₀ (u i) w } :=
      not_nonempty_iff.mp hne
    rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero]
    exact Nat.zero_le _

/-- For any finite field `F` of cardinality `q ^ (r - 1)` (`r ≥ 2`) and any subgroup
`H : Subgroup Fˣ` of cardinality `t * ∑ k ∈ Finset.range (r - 1), q ^ k`, the graph
`furediSubgroupGraph F H` is $K_{r, t^{r - 1}(r - 1)! + 1}$-free. -/
theorem free_completeBipartiteGraph_pow_mul_factorial_furediSubgroupGraph
    {F : Type*} [Field F] [Fintype F] {H : Subgroup Fˣ} {q r t : ℕ} (hr : 2 ≤ r)
    (hF : Fintype.card F = q ^ (r - 1))
    (hH : Nat.card H = t * ∑ k ∈ Finset.range (r - 1), q ^ k) :
    (completeBipartiteGraph (Fin r) (Fin (t ^ (r - 1) * (r - 1).factorial + 1))).Free
      (furediSubgroupGraph F H) :=
  free_completeBipartiteGraph_of_natCard_commonRawAdj_le
    (natCard_commonRawAdj_le_pow_mul_factorial hr hF hH)

private lemma mul_geomSum_dvd_pow_sub_one {q r t : ℕ} (hq : IsPrimePow q) (ht : t ∣ q - 1) :
    (t * ∑ k ∈ Finset.range (r - 1), q ^ k) ∣ q ^ (r - 1) - 1 := by
  rcases ht with ⟨k, hk⟩
  refine ⟨k, ?_⟩
  rw [← geomSum_mul_sub_one hq.one_lt.le (r - 1), hk]
  ring

/-- For every prime power `q`, every `r ≥ 2`, and every `t ∣ q - 1`, Füredi's graph
$G(q^{r - 1}, t(q^{r - 2} + \cdots + q + 1))$ is $K_{r, t^{r - 1}(r - 1)! + 1}$-free. -/
theorem free_completeBipartiteGraph_pow_mul_factorial_furediGraph
    {q r t : ℕ} (hq : IsPrimePow q) (hr : 2 ≤ r) (ht : t ∣ q - 1) :
    (completeBipartiteGraph (Fin r) (Fin (t ^ (r - 1) * (r - 1).factorial + 1))).Free
      (furediGraph (q ^ (r - 1)) (hq.pow (by omega))
        (t * ∑ k ∈ Finset.range (r - 1), q ^ k)) := by
  have hdvd := mul_geomSum_dvd_pow_sub_one (r := r) hq ht
  exact free_completeBipartiteGraph_pow_mul_factorial_furediSubgroupGraph hr
    (card_galoisFieldOfPrimePow (q ^ (r - 1)) (hq.pow (by omega)))
    (natCard_unitsPowKerSubgroup (by simpa using hdvd))

/-- Cleared-denominator vertex-count identity
`t * |V(G(q^{r - 1}, t(q^{r - 2} + ⋯ + q + 1)))| = (q ^ (r - 1) + 1) * (q - 1)` for every prime
power `q`, every `r ≥ 2`, and every `t ∣ q - 1`. -/
theorem mul_card_furediQTVertex_pow_mul_geomSum
    {q r t : ℕ} (hq : IsPrimePow q) (hr : 2 ≤ r) (ht : t ∣ q - 1) :
    t * Fintype.card
      (FurediQTVertex (q ^ (r - 1)) (hq.pow (by omega))
        (t * ∑ k ∈ Finset.range (r - 1), q ^ k)) =
      (q ^ (r - 1) + 1) * (q - 1) := by
  let S := ∑ k ∈ Finset.range (r - 1), q ^ k
  have hdvd : t * S ∣ q ^ (r - 1) - 1 := mul_geomSum_dvd_pow_sub_one hq ht
  have hmul := mul_card_furediQTVertex (hq.pow (by omega)) hdvd
  rw [sq_pow_sub_one_eq hq.one_lt.le] at hmul
  have hrearr :
      S * (t * Fintype.card (FurediQTVertex (q ^ (r - 1)) (hq.pow (by omega)) (t * S))) =
        S * ((q ^ (r - 1) + 1) * (q - 1)) := by
    linear_combination hmul
  exact Nat.mul_left_cancel (geomSum_pos (by omega)) hrearr

/-- Exact vertex count `(q ^ (r - 1) + 1) * ((q - 1) / t)` of
$G(q^{r - 1}, t(q^{r - 2} + \cdots + q + 1))$ when `hq : IsPrimePow q`, `r ≥ 2`, and
`t ∣ q - 1`. -/
theorem card_furediQTVertex_pow_mul_geomSum
    {q r t : ℕ} (hq : IsPrimePow q) (hr : 2 ≤ r) (ht : t ∣ q - 1) :
    Fintype.card
      (FurediQTVertex (q ^ (r - 1)) (hq.pow (by omega))
        (t * ∑ k ∈ Finset.range (r - 1), q ^ k)) =
      (q ^ (r - 1) + 1) * ((q - 1) / t) := by
  have ht_pos : 0 < t := Nat.pos_of_dvd_of_pos ht (Nat.sub_pos_of_lt hq.one_lt)
  have hmul := mul_card_furediQTVertex_pow_mul_geomSum hq hr ht
  have hrhs : (q ^ (r - 1) + 1) * (q - 1) = t * ((q ^ (r - 1) + 1) * ((q - 1) / t)) := by
    conv_lhs => rw [← Nat.mul_div_cancel' ht]
    ring
  rw [hrhs] at hmul
  exact Nat.mul_left_cancel ht_pos hmul

/-- Cleared-denominator natural-number edge lower bound
`(q ^ (2 * r - 2) - 1) * (q - 1) ≤ 2 * t * #E(G(q^{r - 1}, t(q^{r - 2} + ⋯ + q + 1)))` when
`hq : IsPrimePow q`, `r ≥ 2`, and `t ∣ q - 1`. -/
theorem le_two_mul_mul_card_edgeFinset_furediGraph_pow_mul_geomSum
    {q r t : ℕ} (hq : IsPrimePow q) (hr : 2 ≤ r) (ht : t ∣ q - 1) :
    (q ^ (2 * r - 2) - 1) * (q - 1) ≤
      2 * t * #(furediGraph (q ^ (r - 1)) (hq.pow (by omega))
        (t * ∑ k ∈ Finset.range (r - 1), q ^ k)).edgeFinset := by
  let S := ∑ k ∈ Finset.range (r - 1), q ^ k
  have hdvd : t * S ∣ q ^ (r - 1) - 1 := mul_geomSum_dvd_pow_sub_one hq ht
  have hle := le_two_mul_mul_card_edgeFinset_furediGraph (hq.pow (by omega)) hdvd
  have hpow : (q ^ (r - 1)) ^ 2 = q ^ (2 * r - 2) := by
    rw [← pow_mul]
    congr 1
    omega
  have hlhs : ((q ^ (r - 1)) ^ 2 - 1) * (q ^ (r - 1) - 1) =
      S * ((q ^ (2 * r - 2) - 1) * (q - 1)) := by
    rw [hpow, ← geomSum_mul_sub_one hq.one_lt.le (r - 1)]
    ring
  have hrhs :
      2 * (t * S) * #(furediGraph (q ^ (r - 1)) (hq.pow (by omega)) (t * S)).edgeFinset =
        S * (2 * t * #(furediGraph (q ^ (r - 1)) (hq.pow (by omega)) (t * S)).edgeFinset) := by
    ring
  rw [hlhs, hrhs] at hle
  exact Nat.le_of_mul_le_mul_left hle (geomSum_pos (by omega))

/-- Real-number edge lower bound
`((q : ℝ) ^ (2 * r - 2) - 1) * ((q : ℝ) - 1) / (2 * t) ≤ #E(G(q^{r - 1}, t(q^{r - 2} + ⋯ + q + 1)))`
when `hq : IsPrimePow q`, `r ≥ 2`, and `t ∣ q - 1`. -/
theorem div_le_card_edgeFinset_furediGraph_pow_mul_geomSum
    {q r t : ℕ} (hq : IsPrimePow q) (hr : 2 ≤ r) (ht : t ∣ q - 1) :
    ((q : ℝ) ^ (2 * r - 2) - 1) * ((q : ℝ) - 1) / (2 * (t : ℝ)) ≤
      (#(furediGraph (q ^ (r - 1)) (hq.pow (by omega))
        (t * ∑ k ∈ Finset.range (r - 1), q ^ k)).edgeFinset : ℝ) := by
  have hq1 : 1 ≤ q := hq.one_lt.le
  have hqpow : 1 ≤ q ^ (2 * r - 2) := Nat.one_le_pow (2 * r - 2) q hq1
  have ht_pos : 0 < t := Nat.pos_of_dvd_of_pos ht (Nat.sub_pos_of_lt hq.one_lt)
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (t : ℝ))]
  have hnat :
      (((q ^ (2 * r - 2) - 1) * (q - 1) : ℕ) : ℝ) ≤
        ((2 * t * #(furediGraph (q ^ (r - 1)) (hq.pow (by omega))
          (t * ∑ k ∈ Finset.range (r - 1), q ^ k)).edgeFinset : ℕ) : ℝ) := by
    exact_mod_cast le_two_mul_mul_card_edgeFinset_furediGraph_pow_mul_geomSum hq hr ht
  push_cast [hq1, hqpow] at hnat
  linarith

/-! ### 5. Concrete Intended-Domain Benchmarks ($G(27, 13)$ and $G(125, 62)$) -/

/-- At `r = 4, q = 3`, the graph $G(27, 13)$ over $\mathrm{GF}(3^3)$ has `(27 + 1) * (3 - 1) = 56`
vertices. -/
theorem card_furediQTVertex_twenty_seven_thirteen :
    Fintype.card
      (FurediQTVertex 27
        (show IsPrimePow (3 ^ 3) from (Nat.Prime.isPrimePow (by decide)).pow (by decide)) 13) =
      56 := by
  have h := card_furediQTVertex_pow_geomSum (q := 3) (r := 4)
    (Nat.Prime.isPrimePow (by decide)) (by decide)
  have hsum : (∑ k ∈ Finset.range (4 - 1), 3 ^ k) = 13 := by decide
  simpa [hsum] using h

/-- At `r = 4, q = 3`, the `56`-vertex graph $G(27, 13)$ has at least `728` edges. -/
theorem le_card_edgeFinset_furediGraph_twenty_seven_thirteen :
    728 ≤
      #(furediGraph 27
        (show IsPrimePow (3 ^ 3) from (Nat.Prime.isPrimePow (by decide)).pow (by decide))
        13).edgeFinset := by
  have h := le_two_mul_card_edgeFinset_furediGraph_pow_geomSum (q := 3) (r := 4)
    (Nat.Prime.isPrimePow (by decide)) (by decide)
  have hsum : (∑ k ∈ Finset.range 3, 3 ^ k) = 13 := by decide
  change (3 ^ (2 * 4 - 2) - 1) * (3 - 1) ≤
    2 * #(furediGraph 27 _ (∑ k ∈ Finset.range 3, 3 ^ k)).edgeFinset at h
  rw [hsum] at h
  omega

/-- At `r = 4, q = 3`, the `56`-vertex graph $G(27, 13)$ is $K_{4, 7}$-free. -/
theorem free_completeBipartiteGraph_furediGraph_twenty_seven_thirteen :
    (completeBipartiteGraph (Fin 4) (Fin 7)).Free
      (furediGraph 27
        (show IsPrimePow (3 ^ 3) from (Nat.Prime.isPrimePow (by decide)).pow (by decide)) 13) := by
  have h := free_completeBipartiteGraph_factorial_furediGraph (q := 3) (r := 4)
    (Nat.Prime.isPrimePow (by decide)) (by decide)
  have hsum : (∑ k ∈ Finset.range 3, 3 ^ k) = 13 := by decide
  change (completeBipartiteGraph (Fin 4) (Fin 7)).Free
    (furediGraph 27 _ (∑ k ∈ Finset.range 3, 3 ^ k)) at h
  rwa [hsum] at h

/-- At `r = 4, q = 5, t = 2`, the graph $G(125, 62)$ over $\mathrm{GF}(5^3)$ has
`(125 + 1) * ((5 - 1) / 2) = 252` vertices. -/
theorem card_furediQTVertex_one_twenty_five_sixty_two :
    Fintype.card
      (FurediQTVertex 125
        (show IsPrimePow (5 ^ 3) from (Nat.Prime.isPrimePow (by decide)).pow (by decide)) 62) =
      252 := by
  have h := card_furediQTVertex_pow_mul_geomSum (q := 5) (r := 4) (t := 2)
    (Nat.Prime.isPrimePow (by decide)) (by decide) (by decide)
  have hsum : 2 * (∑ k ∈ Finset.range (4 - 1), 5 ^ k) = 62 := by decide
  simpa [hsum] using h

/-- At `r = 4, q = 5, t = 2`, the `252`-vertex graph $G(125, 62)$ has at least `15624` edges. -/
theorem le_card_edgeFinset_furediGraph_one_twenty_five_sixty_two :
    15624 ≤
      #(furediGraph 125
        (show IsPrimePow (5 ^ 3) from (Nat.Prime.isPrimePow (by decide)).pow (by decide))
        62).edgeFinset := by
  have h := le_two_mul_mul_card_edgeFinset_furediGraph_pow_mul_geomSum (q := 5) (r := 4) (t := 2)
    (Nat.Prime.isPrimePow (by decide)) (by decide) (by decide)
  have hsum : 2 * (∑ k ∈ Finset.range 3, 5 ^ k) = 62 := by decide
  change (5 ^ (2 * 4 - 2) - 1) * (5 - 1) ≤
    2 * 2 * #(furediGraph 125 _ (2 * ∑ k ∈ Finset.range 3, 5 ^ k)).edgeFinset at h
  rw [hsum] at h
  omega

/-- At `r = 4, q = 5, t = 2`, the `252`-vertex graph $G(125, 62)$ is $K_{4, 49}$-free. -/
theorem free_completeBipartiteGraph_furediGraph_one_twenty_five_sixty_two :
    (completeBipartiteGraph (Fin 4) (Fin 49)).Free
      (furediGraph 125
        (show IsPrimePow (5 ^ 3) from (Nat.Prime.isPrimePow (by decide)).pow (by decide)) 62) := by
  have h := free_completeBipartiteGraph_pow_mul_factorial_furediGraph (q := 5) (r := 4) (t := 2)
    (Nat.Prime.isPrimePow (by decide)) (by decide) (by decide)
  have hsum : 2 * (∑ k ∈ Finset.range 3, 5 ^ k) = 62 := by decide
  change (completeBipartiteGraph (Fin 4) (Fin 49)).Free
    (furediGraph 125 _ (2 * ∑ k ∈ Finset.range 3, 5 ^ k)) at h
  rwa [hsum] at h

end GeneralBipartiteFreeness

end Papers.arxiv_2101_06726
