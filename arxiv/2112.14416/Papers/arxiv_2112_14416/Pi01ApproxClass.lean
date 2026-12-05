module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George Barmpalias, Lu Liu, "Irreducibility
   of enumerable betting strategies", arXiv:2112.14416, https://arxiv.org/abs/2112.14416.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.AlgorithmicRandomness.TreeMartingale
public import Papers.arxiv_2112_14416.RatBoxes

import PaperLib.Computability.ComputableAnalysis.EffectiveEncoding
import TauCeti.Computability.RE

/-!
# Uniformly $\Pi^0_1$ Supermartingale Approximation Classes

This module develops uniformly $\Pi^0_1$ approximation classes of finite tree supermartingale
sequences `L : List (List Bool → ℝ)` whose horizon complements are recursively enumerable unions
of rational open boxes on `(ℕ × List Bool) → ℝ`:

1. **Coordinate flattening (`approxAt`)**: flattens a finite list of tree functions onto
   `(ℕ × List Bool) → ℝ`, defaulting to `0` beyond `L.length`, with product-topology continuity
   `continuous_approxAt_ofFn` on `Fin n → List Bool → ℝ`.
2. **Uniformly $\Pi^0_1$ approximation classes (`IsUniformPi01ApproxClass`)**: classes of
   nonempty supermartingale lists admitting a uniform `REPred` family of forbidden rational open
   boxes at each horizon `t + 1`.
3. **Closure properties and topological closedness**: the ambient class `supermartingaleApproxSet`,
   refinement by excluding an `REPred` box family (`inter_compl_ratBox`), binary intersection
   (`inter`), empty class (`isUniformPi01ApproxClass_empty`), binary union (`union`), bounded
   indexed unions `⋃ i < l, 𝓜 i` (`isUniformPi01ApproxClass_biUnion_lt`), and product closedness
   of finite-horizon slices (`isClosed_ofFn_mem`, `isClosed_tuple_ofFn_mem`).

## Main declarations

- `Papers.arxiv_2112_14416.approxAt`, `Papers.arxiv_2112_14416.continuous_approxAt_ofFn`,
  `Papers.arxiv_2112_14416.IsUniformPi01ApproxClass`,
  `Papers.arxiv_2112_14416.supermartingaleApproxSet`,
  `Papers.arxiv_2112_14416.isUniformPi01ApproxClass_supermartingaleApproxSet`,
  `Papers.arxiv_2112_14416.IsUniformPi01ApproxClass.inter_compl_ratBox`,
  `Papers.arxiv_2112_14416.IsUniformPi01ApproxClass.inter`,
  `Papers.arxiv_2112_14416.isUniformPi01ApproxClass_empty`,
  `Papers.arxiv_2112_14416.IsUniformPi01ApproxClass.union`,
  `Papers.arxiv_2112_14416.isUniformPi01ApproxClass_biUnion_lt`,
  `Papers.arxiv_2112_14416.IsUniformPi01ApproxClass.isClosed_ofFn_mem`,
  `Papers.arxiv_2112_14416.IsUniformPi01ApproxClass.isClosed_tuple_ofFn_mem`.

## Source correspondence

Corresponds to `generalizebetting3combine.tex`:

- Section `\label{singsecgen}` (lines 96–97, uniformly $\Pi^0_1$ classes of supermartingale
  approximations $M[\le t]$ and closure under finite intersections and bounded unions):
  `approxAt`, `IsUniformPi01ApproxClass`, `supermartingaleApproxSet`,
  `isUniformPi01ApproxClass_supermartingaleApproxSet`,
  `IsUniformPi01ApproxClass.inter_compl_ratBox`, `IsUniformPi01ApproxClass.inter`,
  `IsUniformPi01ApproxClass.union`, `isUniformPi01ApproxClass_biUnion_lt`,
  `IsUniformPi01ApproxClass.isClosed_ofFn_mem`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_14416

open Computability
open scoped Topology

/-! ### 1. Coordinate flattening of approximation prefixes -/

/-- Coordinate flattening of a finite sequence `L : List (List Bool → ℝ)` of tree functions onto
`(ℕ × List Bool) → ℝ`, defaulting to `0` at time indices beyond `L.length`. -/
def approxAt (L : List (List Bool → ℝ)) (p : ℕ × List Bool) : ℝ :=
  (L[p.1]?.getD (fun _ ↦ 0)) p.2

/-- Definitional unfolding of `approxAt`. -/
theorem approxAt_def (L : List (List Bool → ℝ)) (p : ℕ × List Bool) :
    approxAt L p = (L[p.1]?.getD (fun _ ↦ 0)) p.2 := by rfl

@[simp, grind =]
theorem approxAt_nil (p : ℕ × List Bool) : approxAt [] p = 0 := by rfl

@[simp, grind =]
theorem approxAt_cons_zero (M : List Bool → ℝ) (L : List (List Bool → ℝ)) (σ : List Bool) :
    approxAt (M :: L) (0, σ) = M σ := by rfl

@[simp, grind =]
theorem approxAt_cons_succ (M : List Bool → ℝ) (L : List (List Bool → ℝ))
    (i : ℕ) (σ : List Bool) :
    approxAt (M :: L) (i + 1, σ) = approxAt L (i, σ) := by rfl

theorem approxAt_of_lt {L : List (List Bool → ℝ)} {i : ℕ} (hi : i < L.length) (σ : List Bool) :
    approxAt L (i, σ) = L[i] σ := by
  simp [approxAt_def, hi]

theorem approxAt_of_le {L : List (List Bool → ℝ)} {i : ℕ} (hi : L.length ≤ i) (σ : List Bool) :
    approxAt L (i, σ) = 0 := by
  simp [approxAt_def, List.getElem?_eq_none hi]

@[simp]
theorem approxAt_ofFn_fin {n : ℕ} (F : Fin n → List Bool → ℝ) (i : Fin n) (σ : List Bool) :
    approxAt (List.ofFn F) (i.1, σ) = F i σ := by
  simp [approxAt_def]

/-- Continuity of `F ↦ approxAt (List.ofFn F)` from `(Fin n → List Bool → ℝ)` to
`(ℕ × List Bool → ℝ)` in the product topologies. -/
theorem continuous_approxAt_ofFn (n : ℕ) :
    Continuous (fun F : Fin n → List Bool → ℝ ↦ approxAt (List.ofFn F)) := by
  refine continuous_pi fun ⟨i, σ⟩ ↦ ?_
  by_cases hi : i < n
  · let j : Fin n := ⟨i, hi⟩
    have heq : (fun F : Fin n → List Bool → ℝ ↦ approxAt (List.ofFn F) (i, σ)) =
        fun F ↦ F j σ := funext fun F ↦ approxAt_ofFn_fin F j σ
    rw [heq]; exact (continuous_apply σ).comp (continuous_apply j)
  · have heq : (fun F : Fin n → List Bool → ℝ ↦ approxAt (List.ofFn F) (i, σ)) =
        fun _ ↦ 0 :=
      funext fun _ ↦ approxAt_of_le (by simp; omega) σ
    rw [heq]; exact continuous_const

/-! ### 2. Uniformly $\Pi^0_1$ approximation classes and closure properties -/

/-- A set `𝓜` of finite supermartingale sequences `L : List (List Bool → ℝ)` is a *uniformly
$\Pi^0_1$ approximation class* if every `L ∈ 𝓜` is a nonempty list of supermartingales and
there exists an `REPred` relation `R : ℕ × RatBox (ℕ × List Bool) → Prop` enumerating rational
open-box complements for `𝓜` uniformly at each horizon `L.length = t + 1`. -/
def IsUniformPi01ApproxClass (𝓜 : Set (List (List Bool → ℝ))) : Prop :=
  (∀ L ∈ 𝓜, L ≠ [] ∧ ∀ M ∈ L, IsSupermartingale M) ∧
    ∃ R : ℕ × RatBox (ℕ × List Bool) → Prop, REPred R ∧
      ∀ (t : ℕ) (L : List (List Bool → ℝ)), L.length = t + 1 →
        (L ∉ 𝓜 ↔ ∃ B : RatBox (ℕ × List Bool), R (t, B) ∧ evalRatBox (approxAt L) B)

/-- Definitional unfolding of `IsUniformPi01ApproxClass`. -/
theorem isUniformPi01ApproxClass_def (𝓜 : Set (List (List Bool → ℝ))) :
    IsUniformPi01ApproxClass 𝓜 =
      ((∀ L ∈ 𝓜, L ≠ [] ∧ ∀ M ∈ L, IsSupermartingale M) ∧
        ∃ R : ℕ × RatBox (ℕ × List Bool) → Prop, REPred R ∧
          ∀ (t : ℕ) (L : List (List Bool → ℝ)), L.length = t + 1 →
            (L ∉ 𝓜 ↔
              ∃ B : RatBox (ℕ × List Bool), R (t, B) ∧ evalRatBox (approxAt L) B)) := by
  rfl

@[grind =]
theorem isUniformPi01ApproxClass_iff {𝓜 : Set (List (List Bool → ℝ))} :
    IsUniformPi01ApproxClass 𝓜 ↔
      (∀ L ∈ 𝓜, L ≠ [] ∧ ∀ M ∈ L, IsSupermartingale M) ∧
        ∃ R : ℕ × RatBox (ℕ × List Bool) → Prop, REPred R ∧
          ∀ (t : ℕ) (L : List (List Bool → ℝ)), L.length = t + 1 →
            (L ∉ 𝓜 ↔ ∃ B : RatBox (ℕ × List Bool), R (t, B) ∧ evalRatBox (approxAt L) B) := by
  rw [isUniformPi01ApproxClass_def]

/-- Every member of a uniformly $\Pi^0_1$ approximation class is nonempty. -/
theorem IsUniformPi01ApproxClass.ne_nil {𝓜 : Set (List (List Bool → ℝ))}
    (h𝓜 : IsUniformPi01ApproxClass 𝓜) {L : List (List Bool → ℝ)} (hL : L ∈ 𝓜) : L ≠ [] :=
  ((isUniformPi01ApproxClass_iff.mp h𝓜).1 L hL).1

/-- Every entry of a member of a uniformly $\Pi^0_1$ approximation class is a tree
supermartingale. -/
theorem IsUniformPi01ApproxClass.isSupermartingale {𝓜 : Set (List (List Bool → ℝ))}
    (h𝓜 : IsUniformPi01ApproxClass 𝓜) {L : List (List Bool → ℝ)} (hL : L ∈ 𝓜)
    {M : List Bool → ℝ} (hM : M ∈ L) : IsSupermartingale M :=
  ((isUniformPi01ApproxClass_iff.mp h𝓜).1 L hL).2 M hM

/-- The ambient class of all nonempty finite lists of tree supermartingales. -/
def supermartingaleApproxSet : Set (List (List Bool → ℝ)) :=
  {L | L ≠ [] ∧ ∀ M ∈ L, IsSupermartingale M}

/-- Definitional unfolding of `supermartingaleApproxSet`. -/
theorem supermartingaleApproxSet_def :
    supermartingaleApproxSet = {L | L ≠ [] ∧ ∀ M ∈ L, IsSupermartingale M} := by rfl

@[grind =]
theorem mem_supermartingaleApproxSet_iff {L : List (List Bool → ℝ)} :
    L ∈ supermartingaleApproxSet ↔ L ≠ [] ∧ ∀ M ∈ L, IsSupermartingale M := by
  rw [supermartingaleApproxSet_def, Set.mem_ofPred_eq]

private lemma step_gt_iff_exists_rat {a b c : ℝ} :
    2 * c < a + b ↔
      ∃ q₀ q₁ r : ℚ,
        2 * r < q₀ + q₁ ∧ (q₀ : ℝ) < a ∧ (q₁ : ℝ) < b ∧ c < (r : ℝ) := by
  refine ⟨fun hlt ↦ ?_, fun ⟨q₀, q₁, r, hqr, hq₀, hq₁, hr⟩ ↦ ?_⟩
  · have hδ : 0 < (a + b - 2 * c) / 5 := by linarith
    obtain ⟨q₀, hq₀₁, hq₀₂⟩ := exists_rat_btwn (sub_lt_self a hδ)
    obtain ⟨q₁, hq₁₁, hq₁₂⟩ := exists_rat_btwn (sub_lt_self b hδ)
    obtain ⟨r, hr₁, hr₂⟩ := exists_rat_btwn (lt_add_of_pos_right c hδ)
    have hreal : ((2 * r : ℚ) : ℝ) < ((q₀ + q₁ : ℚ) : ℝ) := by push_cast; linarith
    exact ⟨q₀, q₁, r, Rat.cast_lt.mp hreal, hq₀₂, hq₁₂, hr₁⟩
  · have hreal : ((2 * r : ℚ) : ℝ) < ((q₀ + q₁ : ℚ) : ℝ) := Rat.cast_lt.mpr hqr
    push_cast at hreal; linarith

/-- **The ambient supermartingale approximation class is uniformly $\Pi^0_1$**: violations of
nonnegativity or of the binary averaging inequality at any stage `i ≤ t` and string `σ` are
witnessed by recursively enumerable rational open boxes. -/
theorem isUniformPi01ApproxClass_supermartingaleApproxSet :
    IsUniformPi01ApproxClass supermartingaleApproxSet := by
  refine isUniformPi01ApproxClass_iff.mpr ⟨fun _ h ↦ mem_supermartingaleApproxSet_iff.mp h, ?_⟩
  let negBox (i : ℕ) (σ : List Bool) : RatBox (ℕ × List Bool) := [((i, σ), none, some 0)]
  let stepBox (i : ℕ) (σ : List Bool) (q₀ q₁ r : ℚ) : RatBox (ℕ × List Bool) :=
    [((i, σ ++ [false]), some q₀, none), ((i, σ ++ [true]), some q₁, none),
     ((i, σ), none, some r)]
  let R₁ (p : ℕ × RatBox (ℕ × List Bool)) : Prop :=
    ∃ w : ℕ × List Bool, w.1 ≤ p.1 ∧ p.2 = negBox w.1 w.2
  let R₂ (p : ℕ × RatBox (ℕ × List Bool)) : Prop :=
    ∃ w : (ℕ × List Bool) × ℚ × ℚ × ℚ,
      (w.1.1 ≤ p.1 ∧ 2 * w.2.2.2 < w.2.1 + w.2.2.1) ∧
        p.2 = stepBox w.1.1 w.1.2 w.2.1 w.2.2.1 w.2.2.2
  have hR₁ : REPred R₁ := by
    have hle : ComputablePred fun z : (ℕ × RatBox (ℕ × List Bool)) × (ℕ × List Bool) ↦
        z.2.1 ≤ z.1.1 :=
      (Primrec.nat_le.comp (Primrec.fst.comp Primrec.snd)
        (Primrec.fst.comp Primrec.fst)).computablePred
    have hbox : Computable fun z : (ℕ × RatBox (ℕ × List Bool)) × (ℕ × List Bool) ↦
        negBox z.2.1 z.2.2 :=
      Primrec.list_cons.to_comp.comp
        (Computable.snd.pair (Computable.const (none, some (0 : ℚ)))) (Computable.const [])
    exact rePred_exists
      (hle.and (computablePred_eq (Computable.snd.comp Computable.fst) hbox)).to_re
  have hR₂ : REPred R₂ := by
    let W := (ℕ × List Bool) × ℚ × ℚ × ℚ
    let Z := (ℕ × RatBox (ℕ × List Bool)) × W
    have hle : ComputablePred fun z : Z ↦ z.2.1.1 ≤ z.1.1 :=
      (Primrec.nat_le.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
        (Primrec.fst.comp Primrec.fst)).computablePred
    have hq₀ : Computable fun z : Z ↦ z.2.2.1 :=
      Computable.fst.comp (Computable.snd.comp Computable.snd)
    have hq₁ : Computable fun z : Z ↦ z.2.2.2.1 :=
      Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
    have hr : Computable fun z : Z ↦ z.2.2.2.2 :=
      Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
    have hrat : ComputablePred fun z : Z ↦ 2 * z.2.2.2.2 < z.2.2.1 + z.2.2.2.1 :=
      computablePred_rat_lt_of (computable_rat_mul.comp (Computable.const 2) hr)
        (computable_rat_add.comp hq₀ hq₁)
    have hi : Computable fun z : Z ↦ z.2.1.1 :=
      Computable.fst.comp (Computable.fst.comp Computable.snd)
    have hσ : Computable fun z : Z ↦ z.2.1.2 :=
      Computable.snd.comp (Computable.fst.comp Computable.snd)
    have hb₀ : Computable fun z : Z ↦
        (((z.2.1.1, z.2.1.2 ++ [false]), some z.2.2.1, none) : RatBound (ℕ × List Bool)) :=
      (hi.pair (Primrec.list_append.to_comp.comp hσ (Computable.const [false]))).pair
        ((Primrec.option_some.to_comp.comp hq₀).pair (Computable.const none))
    have hb₁ : Computable fun z : Z ↦
        (((z.2.1.1, z.2.1.2 ++ [true]), some z.2.2.2.1, none) : RatBound (ℕ × List Bool)) :=
      (hi.pair (Primrec.list_append.to_comp.comp hσ (Computable.const [true]))).pair
        ((Primrec.option_some.to_comp.comp hq₁).pair (Computable.const none))
    have hb₂ : Computable fun z : Z ↦
        (((z.2.1.1, z.2.1.2), none, some z.2.2.2.2) : RatBound (ℕ × List Bool)) :=
      (hi.pair hσ).pair ((Computable.const none).pair (Primrec.option_some.to_comp.comp hr))
    have hbox : Computable fun z : Z ↦
        stepBox z.2.1.1 z.2.1.2 z.2.2.1 z.2.2.2.1 z.2.2.2.2 :=
      Primrec.list_cons.to_comp.comp hb₀
        (Primrec.list_cons.to_comp.comp hb₁
          (Primrec.list_cons.to_comp.comp hb₂ (Computable.const [])))
    exact rePred_exists
      ((hle.and hrat).and (computablePred_eq (Computable.snd.comp Computable.fst) hbox)).to_re
  refine ⟨fun p ↦ R₁ p ∨ R₂ p, rePred_or hR₁ hR₂, fun t L hlen ↦ ?_⟩
  have hne : L ≠ [] := by intro h; simp [h] at hlen
  have hnot_iff : L ∉ supermartingaleApproxSet ↔
      ∃ (i : ℕ) (hi : i < L.length), ¬ IsSupermartingale L[i] := by
    rw [mem_supermartingaleApproxSet_iff, not_and_or, Classical.not_not]
    simp [hne, List.mem_iff_getElem]
  rw [hnot_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨i, hi, hnot⟩
    have hit : i ≤ t := by omega
    rw [isSupermartingale_iff, not_and_or] at hnot
    push Not at hnot
    rcases hnot with ⟨σ, hneg⟩ | ⟨σ, hstep⟩
    · exact ⟨negBox i σ, Or.inl ⟨(i, σ), hit, rfl⟩,
        by simp [negBox, approxAt_of_lt hi, hneg]⟩
    · obtain ⟨q₀, q₁, r, hqr, hq₀, hq₁, hr⟩ := step_gt_iff_exists_rat.mp hstep
      exact ⟨stepBox i σ q₀ q₁ r, Or.inr ⟨((i, σ), q₀, q₁, r), ⟨hit, hqr⟩, rfl⟩,
        by simp [stepBox, approxAt_of_lt hi, hq₀, hq₁, hr]⟩
  · rintro ⟨B, (⟨w, hit, rfl⟩ | ⟨w, ⟨hit, hqr⟩, rfl⟩), heval⟩
    · rcases w with ⟨i, σ⟩
      dsimp only at hit
      have hi : i < L.length := by omega
      refine ⟨i, hi, fun hsm ↦ ?_⟩
      simp only [negBox, evalRatBox_cons, evalRatBox_nil, evalRatBound_mk, Option.mem_def,
        reduceCtorEq, IsEmpty.forall_iff, implies_true, Option.some.injEq, true_and, and_true,
        approxAt_of_lt hi] at heval
      have hneg := heval 0 rfl
      norm_num at hneg
      linarith [hsm.nonneg σ]
    · rcases w with ⟨⟨i, σ⟩, q₀, q₁, r⟩
      dsimp only at hit
      have hi : i < L.length := by omega
      refine ⟨i, hi, fun hsm ↦ ?_⟩
      simp only [stepBox, evalRatBox_cons, evalRatBox_nil, evalRatBound_mk, Option.mem_def,
        Option.some.injEq, reduceCtorEq, IsEmpty.forall_iff, implies_true, and_true, true_and,
        approxAt_of_lt hi] at heval
      have hgt := step_gt_iff_exists_rat.mpr
        ⟨q₀, q₁, r, hqr, heval.1 q₀ rfl, heval.2.1 q₁ rfl, heval.2.2 r rfl⟩
      linarith [hsm.step_le σ]

/-- Non-vacuity witness: `[fun _ ↦ 1]` belongs to `supermartingaleApproxSet`. -/
theorem exists_mem_supermartingaleApproxSet :
    ∃ L : List (List Bool → ℝ), L ∈ supermartingaleApproxSet :=
  ⟨[fun _ ↦ (1 : ℝ)], mem_supermartingaleApproxSet_iff.mpr ⟨by simp, fun M hM ↦ by
    rw [List.mem_singleton.mp hM]; exact (isMartingale_const (zero_le_one' ℝ)).isSupermartingale⟩⟩

/-- Non-tautology witness: `[fun _ ↦ -1]` does not belong to `supermartingaleApproxSet`. -/
theorem exists_not_mem_supermartingaleApproxSet :
    ∃ L : List (List Bool → ℝ), L ∉ supermartingaleApproxSet := by
  refine ⟨[fun _ ↦ -1], fun h ↦ ?_⟩
  have hsm := (mem_supermartingaleApproxSet_iff.mp h).2 (fun _ ↦ -1) (by simp)
  linarith [hsm.nonneg []]

/-- Refining a uniformly $\Pi^0_1$ approximation class `𝓜` by excluding an `REPred` family `S` of
forbidden rational open boxes yields a uniformly $\Pi^0_1$ approximation class. -/
theorem IsUniformPi01ApproxClass.inter_compl_ratBox {𝓜 : Set (List (List Bool → ℝ))}
    (h𝓜 : IsUniformPi01ApproxClass 𝓜) {S : ℕ × RatBox (ℕ × List Bool) → Prop} (hS : REPred S) :
    IsUniformPi01ApproxClass
      {L ∈ 𝓜 | ∀ t : ℕ, L.length = t + 1 →
        ∀ B : RatBox (ℕ × List Bool), S (t, B) → ¬ evalRatBox (approxAt L) B} := by
  obtain ⟨hsm, R, hR, hRspec⟩ := isUniformPi01ApproxClass_iff.mp h𝓜
  refine isUniformPi01ApproxClass_iff.mpr
    ⟨fun L hL ↦ hsm L hL.1, ⟨fun p ↦ R p ∨ S p, rePred_or hR hS, fun t L hlen ↦ ?_⟩⟩
  simp only [Set.mem_sep_iff, not_and_or, not_forall, Classical.not_not]
  rw [hRspec t L hlen]
  refine ⟨?_, ?_⟩
  · rintro (⟨B, hRB, heB⟩ | ⟨t', ht', B, hSB, heB⟩)
    · exact ⟨B, Or.inl hRB, heB⟩
    · obtain rfl : t' = t := by omega
      exact ⟨B, Or.inr hSB, heB⟩
  · rintro ⟨B, hRB | hSB, heB⟩
    · exact Or.inl ⟨B, hRB, heB⟩
    · exact Or.inr ⟨t, hlen, B, hSB, heB⟩

/-- Binary intersection of two uniformly $\Pi^0_1$ approximation classes is uniformly $\Pi^0_1$. -/
theorem IsUniformPi01ApproxClass.inter {𝓜₁ 𝓜₂ : Set (List (List Bool → ℝ))}
    (h₁ : IsUniformPi01ApproxClass 𝓜₁) (h₂ : IsUniformPi01ApproxClass 𝓜₂) :
    IsUniformPi01ApproxClass (𝓜₁ ∩ 𝓜₂) := by
  obtain ⟨hsm₁, R₁, hR₁, hspec₁⟩ := isUniformPi01ApproxClass_iff.mp h₁
  obtain ⟨_, R₂, hR₂, hspec₂⟩ := isUniformPi01ApproxClass_iff.mp h₂
  refine isUniformPi01ApproxClass_iff.mpr
    ⟨fun L hL ↦ hsm₁ L hL.1, ⟨fun p ↦ R₁ p ∨ R₂ p, rePred_or hR₁ hR₂, fun t L hlen ↦ ?_⟩⟩
  rw [Set.mem_inter_iff, not_and_or, hspec₁ t L hlen, hspec₂ t L hlen]
  exact ⟨fun h ↦ h.elim (fun ⟨B, hr, he⟩ ↦ ⟨B, Or.inl hr, he⟩)
      (fun ⟨B, hr, he⟩ ↦ ⟨B, Or.inr hr, he⟩),
    fun ⟨B, hr, he⟩ ↦ hr.elim (fun h ↦ Or.inl ⟨B, h, he⟩) (fun h ↦ Or.inr ⟨B, h, he⟩)⟩

/-- The empty class `∅` is vacuously a uniformly $\Pi^0_1$ approximation class (witnessed at
every horizon by the unconstrained empty box `[]`). -/
theorem isUniformPi01ApproxClass_empty :
    IsUniformPi01ApproxClass (∅ : Set (List (List Bool → ℝ))) :=
  isUniformPi01ApproxClass_iff.mpr
    ⟨fun _ h ↦ False.elim h, ⟨fun p ↦ p.2 = [],
      (computablePred_eq Computable.snd (Computable.const [])).to_re, fun _ _ _ ↦ by simp⟩⟩

/-- Binary union of two uniformly $\Pi^0_1$ approximation classes is uniformly $\Pi^0_1$ (by
concatenating rational open boxes from each complement). -/
theorem IsUniformPi01ApproxClass.union {𝓜₁ 𝓜₂ : Set (List (List Bool → ℝ))}
    (h₁ : IsUniformPi01ApproxClass 𝓜₁) (h₂ : IsUniformPi01ApproxClass 𝓜₂) :
    IsUniformPi01ApproxClass (𝓜₁ ∪ 𝓜₂) := by
  obtain ⟨hsm₁, R₁, hR₁, hspec₁⟩ := isUniformPi01ApproxClass_iff.mp h₁
  obtain ⟨hsm₂, R₂, hR₂, hspec₂⟩ := isUniformPi01ApproxClass_iff.mp h₂
  refine isUniformPi01ApproxClass_iff.mpr ⟨fun L hL ↦ hL.elim (hsm₁ L) (hsm₂ L), ?_⟩
  let W := RatBox (ℕ × List Bool) × RatBox (ℕ × List Bool)
  let P (p : ℕ × RatBox (ℕ × List Bool)) (w : W) : Prop :=
    (R₁ (p.1, w.1) ∧ R₂ (p.1, w.2)) ∧ p.2 = w.1 ++ w.2
  have hP₁ : REPred fun z : (ℕ × RatBox (ℕ × List Bool)) × W ↦ R₁ (z.1.1, z.2.1) :=
    Partrec.comp hR₁
      ((Computable.fst.comp Computable.fst).pair (Computable.fst.comp Computable.snd))
  have hP₂ : REPred fun z : (ℕ × RatBox (ℕ × List Bool)) × W ↦ R₂ (z.1.1, z.2.2) :=
    Partrec.comp hR₂
      ((Computable.fst.comp Computable.fst).pair (Computable.snd.comp Computable.snd))
  have hPeq :
      ComputablePred fun z : (ℕ × RatBox (ℕ × List Bool)) × W ↦ z.1.2 = z.2.1 ++ z.2.2 :=
    computablePred_eq (Computable.snd.comp Computable.fst)
      (Primrec.list_append.to_comp.comp (Computable.fst.comp Computable.snd)
        (Computable.snd.comp Computable.snd))
  refine ⟨fun p ↦ ∃ w, P p w, rePred_exists (rePred_and (rePred_and hP₁ hP₂) hPeq.to_re),
    fun t L hlen ↦ ?_⟩
  rw [Set.mem_union, not_or, hspec₁ t L hlen, hspec₂ t L hlen]
  refine ⟨fun ⟨⟨B₁, hB₁, he₁⟩, ⟨B₂, hB₂, he₂⟩⟩ ↦
      ⟨B₁ ++ B₂, ⟨(B₁, B₂), ⟨hB₁, hB₂⟩, rfl⟩, (evalRatBox_append _ _ _).mpr ⟨he₁, he₂⟩⟩,
    fun ⟨_, ⟨⟨B₁, B₂⟩, ⟨hB₁, hB₂⟩, rfl⟩, he⟩ ↦ ?_⟩
  obtain ⟨he₁, he₂⟩ := (evalRatBox_append _ _ _).mp he
  exact ⟨⟨B₁, hB₁, he₁⟩, ⟨B₂, hB₂, he₂⟩⟩

/-- **Bounded indexed union closure for uniformly $\Pi^0_1$ approximation classes**: if `(𝓜 i)`
is a sequence of supermartingale approximation classes whose complements are uniformly enumerated
by an `REPred` relation `R (l, i, t, B)` for `i < l`, then `⋃ i < l, 𝓜 i` is a uniformly
$\Pi^0_1$ approximation class for every `l : ℕ`. -/
theorem isUniformPi01ApproxClass_biUnion_lt {l : ℕ} {𝓜 : ℕ → Set (List (List Bool → ℝ))}
    (hsm : ∀ i : ℕ, i < l → ∀ L ∈ 𝓜 i, L ≠ [] ∧ ∀ M ∈ L, IsSupermartingale M)
    {R : ℕ × ℕ × ℕ × RatBox (ℕ × List Bool) → Prop} (hR : REPred R)
    (hspec : ∀ i : ℕ, i < l → ∀ (t : ℕ) (L : List (List Bool → ℝ)), L.length = t + 1 →
      (L ∉ 𝓜 i ↔
        ∃ B : RatBox (ℕ × List Bool), R (l, i, t, B) ∧ evalRatBox (approxAt L) B)) :
    IsUniformPi01ApproxClass (⋃ i < l, 𝓜 i) := by
  refine isUniformPi01ApproxClass_iff.mpr ⟨fun L hL ↦ ?_, ?_⟩
  · simp only [Set.mem_iUnion, exists_prop] at hL
    obtain ⟨i, hi, hLi⟩ := hL; exact hsm i hi L hLi
  · let itemPred : (ℕ × ℕ) × (ℕ × RatBox (ℕ × List Bool)) → Prop :=
      fun z ↦ R (z.1.1, z.2.1, z.1.2, z.2.2)
    have hitem : REPred itemPred :=
      Partrec.comp hR ((Computable.fst.comp Computable.fst).pair
        ((Computable.fst.comp Computable.snd).pair
          ((Computable.snd.comp Computable.fst).pair (Computable.snd.comp Computable.snd))))
    have hlist : REPred fun z : (ℕ × ℕ) × List (ℕ × RatBox (ℕ × List Bool)) ↦
        ∀ ib ∈ z.2, itemPred (z.1, ib) :=
      rePred_forall_mem_list hitem
    let Z := (ℕ × RatBox (ℕ × List Bool)) × List (RatBox (ℕ × List Bool))
    let Q (p : ℕ × RatBox (ℕ × List Bool)) (Bs : List (RatBox (ℕ × List Bool))) : Prop :=
      (∀ ib ∈ List.zip (List.range l) Bs, itemPred ((l, p.1), ib)) ∧
        (Bs.length = l ∧ Bs.flatten = p.2)
    have hzip : Computable fun z : Z ↦ List.zip (List.range l) z.2 := by
      have hmap : Computable fun Bs : List (RatBox (ℕ × List Bool)) ↦
          (List.range (min l Bs.length)).map fun i ↦ (i, Bs.getD i []) :=
        computable_list_map'
          (Primrec.list_range.to_comp.comp
            (Primrec.nat_min.to_comp.comp (Computable.const l) Primrec.list_length.to_comp))
          (Computable.snd.pair
            ((Primrec.list_getD ([] : RatBox (ℕ × List Bool))).to_comp.comp
              Computable.fst Computable.snd))
      refine (hmap.comp Computable.snd).of_eq fun ⟨_, Bs⟩ ↦ ?_
      apply List.ext_getElem
      · simp
      · intro i h₁ _
        simp only [List.getElem_map, List.getElem_range, List.getElem_zip]
        have hiB : i < Bs.length := by simp at h₁; omega
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiB, Option.getD_some]
    have hQ₁ :
        REPred fun z : Z ↦ ∀ ib ∈ List.zip (List.range l) z.2, itemPred ((l, z.1.1), ib) :=
      Partrec.comp hlist
        (((Computable.const l).pair (Computable.fst.comp Computable.fst)).pair hzip)
    have hQlen : ComputablePred fun z : Z ↦ z.2.length = l :=
      computablePred_eq (Primrec.list_length.to_comp.comp Computable.snd) (Computable.const l)
    have hQflat : ComputablePred fun z : Z ↦ z.2.flatten = z.1.2 :=
      computablePred_eq (computable_list_flatten.comp Computable.snd)
        (Computable.snd.comp Computable.fst)
    have hQ : REPred fun z : Z ↦ Q z.1 z.2 := rePred_and hQ₁ (hQlen.and hQflat).to_re
    refine ⟨fun p ↦ ∃ Bs, Q p Bs, rePred_exists hQ, fun t L hlen ↦ ?_⟩
    simp only [Set.mem_iUnion, exists_prop]; push Not
    refine ⟨fun hall ↦ ?_, ?_⟩
    · classical
      have hex : ∀ i : Fin l, ∃ B, R (l, i.1, t, B) ∧ evalRatBox (approxAt L) B :=
        fun i ↦ (hspec i.1 i.2 t L hlen).mp (hall i.1 i.2)
      let BOf (i : Fin l) : RatBox (ℕ × List Bool) := Classical.choose (hex i)
      let Bs : List (RatBox (ℕ × List Bool)) := List.ofFn BOf
      refine ⟨Bs.flatten, ⟨Bs, ?_, by simp [Bs], rfl⟩, ?_⟩
      · intro ib hib
        have hlen_zip : (List.zip (List.range l) Bs).length = l := by simp [Bs]
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hib
        have hkl : k < l := by omega
        have hget : (List.zip (List.range l) Bs)[k] = (k, BOf ⟨k, hkl⟩) := by simp [Bs]
        rw [hget]; exact (Classical.choose_spec (hex ⟨k, hkl⟩)).1
      · rw [evalRatBox_flatten]; intro B hB
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hB
        have hkl : k < l := by simp only [Bs, List.length_ofFn] at hk; exact hk
        simpa [Bs] using (Classical.choose_spec (hex ⟨k, hkl⟩)).2
    · rintro ⟨B, ⟨Bs, hitems, hBslen, hflat⟩, heval⟩ i hi
      dsimp only at hitems hflat
      rw [← hflat] at heval
      rw [hspec i hi t L hlen]
      have hiBs : i < Bs.length := by omega
      have hlt : i < (List.zip (List.range l) Bs).length := by simp [hBslen, hi]
      have hmem_zip : (i, Bs[i]) ∈ List.zip (List.range l) Bs := by
        have heq : (List.zip (List.range l) Bs)[i] = (i, Bs[i]) := by simp
        rw [← heq]; exact List.getElem_mem hlt
      exact ⟨Bs[i], hitems (i, Bs[i]) hmem_zip,
        (evalRatBox_flatten _ _).mp heval Bs[i] (List.getElem_mem hiBs)⟩

/-- **Topological closedness of horizon slices**: for any uniformly $\Pi^0_1$ approximation
class `𝓜` and horizon `t : ℕ`, `{F : Fin (t + 1) → List Bool → ℝ | List.ofFn F ∈ 𝓜}` is
closed in the product topology. -/
theorem IsUniformPi01ApproxClass.isClosed_ofFn_mem {𝓜 : Set (List (List Bool → ℝ))}
    (h𝓜 : IsUniformPi01ApproxClass 𝓜) (t : ℕ) :
    IsClosed {F : Fin (t + 1) → List Bool → ℝ | List.ofFn F ∈ 𝓜} := by
  obtain ⟨_, R, _, hspec⟩ := isUniformPi01ApproxClass_iff.mp h𝓜
  rw [← isOpen_compl_iff]
  have hcompl : {F : Fin (t + 1) → List Bool → ℝ | List.ofFn F ∈ 𝓜}ᶜ =
      ⋃ (B : RatBox (ℕ × List Bool)) (_ : R (t, B)),
        (fun F : Fin (t + 1) → List Bool → ℝ ↦ approxAt (List.ofFn F)) ⁻¹'
          {x | evalRatBox x B} := by
    ext F
    simp only [Set.mem_compl_iff, Set.mem_iUnion, Set.mem_preimage, exists_prop]
    exact hspec t (List.ofFn F) List.length_ofFn
  rw [hcompl]
  exact isOpen_iUnion fun B ↦ isOpen_iUnion fun _ ↦
    (isOpen_setOf_evalRatBox B).preimage (continuous_approxAt_ofFn (t + 1))

/-- Product closedness for `k`-tuples of supermartingale approximations of length `t + 1` in `𝓜`.
-/
theorem IsUniformPi01ApproxClass.isClosed_tuple_ofFn_mem {𝓜 : Set (List (List Bool → ℝ))}
    (h𝓜 : IsUniformPi01ApproxClass 𝓜) (t k : ℕ) :
    IsClosed {F : Fin (t + 1) → Fin k → List Bool → ℝ |
      ∀ j : Fin k, List.ofFn (fun s ↦ F s j) ∈ 𝓜} := by
  have heq : {F : Fin (t + 1) → Fin k → List Bool → ℝ |
      ∀ j : Fin k, List.ofFn (fun s ↦ F s j) ∈ 𝓜} =
      ⋂ j : Fin k, (fun F s ↦ F s j) ⁻¹' {G | List.ofFn G ∈ 𝓜} := by ext F; simp
  rw [heq]
  exact isClosed_iInter fun j ↦
    (h𝓜.isClosed_ofFn_mem t).preimage
      (continuous_pi fun s ↦ (continuous_apply j).comp (continuous_apply s))

end Papers.arxiv_2112_14416
