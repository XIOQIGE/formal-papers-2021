module

/- Source paper attribution (adapted work):
   Adapted from: Michal Boczek, Ondrej Hutník, Marek Kaluszka,
   "Choquet-Sugeno-like operator based on relation and conditional aggregation operators",
   arXiv:2102.00064 (v1), https://arxiv.org/abs/2102.00064.
   Copyright (c) 2021 Michal Boczek, Ondrej Hutník, Marek Kaluszka,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 of CC BY 4.0). Modifications: AI-generated Lean 4 formalization adapted from
   the source preprint; no endorsement by the original authors is implied.
   See README.md.
-/

public import Papers.arxiv_2102_00064.DiscreteChoquet
public import Papers.arxiv_2102_00064.Properties

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Idempotency Characterizations and Joint Non-Vacuity for the Choquet–Sugeno-Like Operator

This module formalizes the second part of Section 5 of Boczek, Hutník, and Kaluszka,
*Choquet-Sugeno-like operator based on relation and conditional aggregation operators*
(`arXiv:2102.00064v1`), under standard Lean axioms:

- idempotency (`choquetSugenoOp_const_eq_iff`) with the repaired first-sum filter
  $C \neq \emptyset \wedge D \neq \emptyset$ and a `Fin 2` counterexample
  (`ex_prop511_printed_eq35_ne`) to the printed filter $D \neq \emptyset$;
- all six kernel specializations for $\mathrm{L}_1$–$\mathrm{L}_7$, including the `complRel`
  specialization for $\mathrm{L}_5$, the repaired chain characterization for $\mathrm{L}_7$ along
  $\mathcal{R}^-$ (`choquetSugenoOp_kernelL7_relMinus_idempotent_iff`), and the `Fin 2`
  counterexample `ex_bullet6_printed_L7_ne`;
- a joint non-vacuity witness (`exists_nonadditive_choquetSugenoOp_all_properties`) on `Fin 3`
  with a genuinely non-additive capacity satisfying zero-preservation, monotonicity, positive
  homogeneity, subadditivity, convexity, and idempotency simultaneously.

## Main declarations

- `choquetSugenoOp_const_eq_iff`, `ex_prop511_printed_eq35_ne`: repaired idempotency
  characterization and counterexample.
- `choquetSugenoOp_kernelL1_const_eq_zero`, `choquetSugenoOp_kernelL1_not_idempotent`:
  constant-function vanishing and non-idempotency for $\mathrm{L}_1$.
- `choquetSugenoOp_kernelL2_idempotent_iff`,
  `choquetSugenoOp_kernelL2_decompSingleton_idempotent_iff`,
  `choquetSugenoOp_kernelL3_idempotent_iff`,
  `choquetSugenoOp_kernelL3_decompSingleton_idempotent_iff`: idempotency reductions for
  $\mathrm{L}_2$ and $\mathrm{L}_3$.
- `choquetSugenoOp_kernelL4_relPlus_idempotent_iff`, `choquetSugenoOp_kernelL4_relPlus_mul_const`:
  idempotency along $\mathcal{R}^+$ for $\mathrm{L}_4$.
- `choquetSugenoOp_kernelL5_complRel_idempotent_iff`: idempotency on `decompOne` with `complRel`
  for $\mathrm{L}_5$.
- `choquetSugenoOp_kernelL6_relMinus_idempotent_iff`,
  `choquetSugenoOp_kernelL6_relMinus_const_of_mono`: idempotency along $\mathcal{R}^-$ for
  $\mathrm{L}_6$.
- `choquetSugenoOp_kernelL7_relMinus_idempotent_iff`, `ex_bullet6_printed_L7_ne`: repaired
  idempotency along $\mathcal{R}^-$ for $\mathrm{L}_7$ and `Fin 2` counterexample.
- `exists_nonadditive_choquetSugenoOp_all_properties`: joint intended-domain non-vacuity witness.

## Source correspondence

All anchors refer to `main.tex` (`arXiv:2102.00064v1`):

- Proposition 5.11 (`\label{p:1}`, Equation `(42)`, `lines 1174--1184`):
  `choquetSugenoOp_const_eq_iff`, `ex_prop511_printed_eq35_ne`.
- Section 5 idempotency bullets (`lines 1188--1220`, `\label{p:2}`, `\label{p:3}`,
  `\label{id:n2}`): `choquetSugenoOp_kernelL1_const_eq_zero`,
  `choquetSugenoOp_kernelL1_not_idempotent`, `choquetSugenoOp_kernelL2_idempotent_iff`,
  `choquetSugenoOp_kernelL2_decompSingleton_idempotent_iff`,
  `choquetSugenoOp_kernelL3_idempotent_iff`,
  `choquetSugenoOp_kernelL3_decompSingleton_idempotent_iff`,
  `choquetSugenoOp_kernelL4_relPlus_idempotent_iff`,
  `choquetSugenoOp_kernelL4_relPlus_mul_const`,
  `choquetSugenoOp_kernelL5_complRel_idempotent_iff`,
  `choquetSugenoOp_kernelL6_relMinus_idempotent_iff`,
  `choquetSugenoOp_kernelL6_relMinus_const_of_mono`,
  `choquetSugenoOp_kernelL7_relMinus_idempotent_iff`, `ex_bullet6_printed_L7_ne`.

## Formalization notes

Two statement discrepancies in Section 5 of `arXiv:2102.00064v1` are resolved in this module with
sharp repairs and `Fin 2` counterexamples:

1. Proposition 5.11 (`\label{p:1}`, Equation `(42)`, `lines 1174--1184`): the printed first sum
   omits $C \neq \emptyset$, double-counting pairs $(\emptyset, D)$ with $D \neq \emptyset$
   (`ex_prop511_printed_eq35_ne`, `choquetSugenoOp_const_eq_iff`).
2. Section 5 Bullet 6 (`lines 1215--1219`): along $\mathcal{R}^-$, the initial pair
   $(D_1, \emptyset)$ evaluates $\mathrm{F}_2$ at $0$ rather than $b$
   (`ex_bullet6_printed_L7_ne`, `choquetSugenoOp_kernelL7_relMinus_idempotent_iff`).
-/

public section

open Set

namespace Papers.arxiv_2102_00064

section Helpers

private lemma image_congr_eq {α β : Type*} {S : Set α} {f g : α → β}
    (h : ∀ x ∈ S, f x = g x) : f '' S = g '' S := by
  ext y
  exact ⟨fun ⟨x, hx, hy⟩ ↦ ⟨x, hx, (h x hx).symm.trans hy⟩,
    fun ⟨x, hx, hy⟩ ↦ ⟨x, hx, (h x hx).trans hy⟩⟩

private lemma image_const_eq_singleton {α β : Type*} {S : Set α} (hS : S.Nonempty)
    {f : α → β} {c : β} (h : ∀ x ∈ S, f x = c) : f '' S = {c} := by
  ext y
  simp only [Set.mem_image, Set.mem_singleton_iff]
  exact ⟨fun ⟨x, hx, hy⟩ ↦ hy ▸ h x hx, fun hy ↦ let ⟨x, hx⟩ := hS; ⟨x, hx, hy ▸ h x hx⟩⟩

private lemma singleton_univ_mem_decompChain (X : Type*) [MeasurableSpace X] [Nonempty X] :
    ({Set.univ} : Set (Set X)) ∈ decompChain X := by
  rw [mem_decompChain_iff, isFiniteChain_iff]
  refine ⟨Set.finite_singleton _, Set.singleton_nonempty _, ?_, Set.subsingleton_singleton.isChain⟩
  rintro D rfl
  exact ⟨MeasurableSet.univ, Set.univ_nonempty⟩

end Helpers

/-! ### Idempotency (repaired characterization, counterexample, and kernel specializations) -/

section Idempotency

private lemma choquetSugenoTerm_const_of_isIdempotent {X : Type*} [MeasurableSpace X]
    {ℋ : DecompSystem X} (ℛ : RelationFamily ℋ) (L : ℝ → ℝ → ℝ → ℝ → ℝ)
    {𝒜 𝒜hat : CondAggFamily X} (h𝒜 : 𝒜.IsIdempotent) (h𝒜hat : 𝒜hat.IsIdempotent)
    (μ : MonotoneMeasure X) (μhat : SignedSetFun X) (b : ℝ) (hb : 0 ≤ b)
    {𝒟 : Set (Set X)} (h𝒟 : 𝒟 ∈ ℋ) :
    choquetSugenoTerm ℛ L 𝒜 𝒜hat μ μhat (NonnegBddMeasFun.const b hb) 𝒟 =
      (∑ p ∈ (ℛ.rel 𝒟).filter (fun p ↦ p.1 ≠ ∅ ∧ p.2 ≠ ∅), L b b (μ p.1) (μhat p.2)) +
      (∑ p ∈ (ℛ.rel 𝒟).filter (fun p ↦ p.1 ≠ ∅ ∧ p.2 = ∅), L b 0 (μ p.1) 0) +
      (∑ p ∈ (ℛ.rel 𝒟).filter (fun p ↦ p.1 = ∅ ∧ p.2 ≠ ∅), L 0 b 0 (μhat p.2)) +
      (∑ _p ∈ (ℛ.rel 𝒟).filter (fun p ↦ p.1 = ∅ ∧ p.2 = ∅), L 0 0 0 0) := by
  classical
  rw [choquetSugenoTerm_eq_four_sums]
  have h1 :
      ∑ p ∈ (ℛ.rel 𝒟).filter (fun p ↦ p.1 ≠ ∅ ∧ p.2 ≠ ∅),
        L (𝒜.eval p.1 (NonnegBddMeasFun.const b hb))
          (𝒜hat.eval p.2 (NonnegBddMeasFun.const b hb)) (μ p.1) (μhat p.2) =
      ∑ p ∈ (ℛ.rel 𝒟).filter (fun p ↦ p.1 ≠ ∅ ∧ p.2 ≠ ∅), L b b (μ p.1) (μhat p.2) := by
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [Finset.mem_filter] at hp
    have hdom := ℛ.mem_domain h𝒟 hp.1
    rw [CondAggFamily.eval_const_of_isIdempotent h𝒜
        (ℋ.mem_sigma0 h𝒟 (hdom.1.resolve_right hp.2.1)),
      CondAggFamily.eval_const_of_isIdempotent h𝒜hat
        (ℋ.mem_sigma0 h𝒟 (hdom.2.resolve_right hp.2.2))]
  have h2 :
      ∑ p ∈ (ℛ.rel 𝒟).filter (fun p ↦ p.1 ≠ ∅ ∧ p.2 = ∅),
        L (𝒜.eval p.1 (NonnegBddMeasFun.const b hb)) 0 (μ p.1) 0 =
      ∑ p ∈ (ℛ.rel 𝒟).filter (fun p ↦ p.1 ≠ ∅ ∧ p.2 = ∅), L b 0 (μ p.1) 0 := by
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [Finset.mem_filter] at hp
    rw [CondAggFamily.eval_const_of_isIdempotent h𝒜
      (ℋ.mem_sigma0 h𝒟 ((ℛ.mem_domain h𝒟 hp.1).1.resolve_right hp.2.1))]
  have h3 :
      ∑ p ∈ (ℛ.rel 𝒟).filter (fun p ↦ p.1 = ∅ ∧ p.2 ≠ ∅),
        L 0 (𝒜hat.eval p.2 (NonnegBddMeasFun.const b hb)) 0 (μhat p.2) =
      ∑ p ∈ (ℛ.rel 𝒟).filter (fun p ↦ p.1 = ∅ ∧ p.2 ≠ ∅), L 0 b 0 (μhat p.2) := by
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [Finset.mem_filter] at hp
    rw [CondAggFamily.eval_const_of_isIdempotent h𝒜hat
      (ℋ.mem_sigma0 h𝒟 ((ℛ.mem_domain h𝒟 hp.1).2.resolve_right hp.2.2))]
  rw [h1, h2, h3]

/-- Repaired idempotency characterization: for idempotent FCAs `𝒜` and `𝒜hat`,
`choquetSugenoOp` preserves every constant function $b \mathbf{1}_X$ ($b \ge 0$) if and only if
the four-part supremum with first-sum filter $p.1 \neq \emptyset \wedge p.2 \neq \emptyset$ equals
$b$ for all $b \ge 0$. -/
theorem choquetSugenoOp_const_eq_iff {X : Type*} [MeasurableSpace X] (ℋ : DecompSystem X)
    (ℛ : RelationFamily ℋ) (L : ℝ → ℝ → ℝ → ℝ → ℝ) {𝒜 𝒜hat : CondAggFamily X}
    (h𝒜 : 𝒜.IsIdempotent) (h𝒜hat : 𝒜hat.IsIdempotent)
    (μ : MonotoneMeasure X) (μhat : SignedSetFun X) :
    (∀ (b : ℝ) (hb : 0 ≤ b),
      choquetSugenoOp ℋ ℛ L 𝒜 𝒜hat μ μhat (NonnegBddMeasFun.const b hb) = b) ↔
    ∀ (b : ℝ), 0 ≤ b →
      sSup ((fun 𝒟 ↦
        (∑ p ∈ (ℛ.rel 𝒟).filter (fun p ↦ p.1 ≠ ∅ ∧ p.2 ≠ ∅), L b b (μ p.1) (μhat p.2)) +
        (∑ p ∈ (ℛ.rel 𝒟).filter (fun p ↦ p.1 ≠ ∅ ∧ p.2 = ∅), L b 0 (μ p.1) 0) +
        (∑ p ∈ (ℛ.rel 𝒟).filter (fun p ↦ p.1 = ∅ ∧ p.2 ≠ ∅), L 0 b 0 (μhat p.2)) +
        (∑ _p ∈ (ℛ.rel 𝒟).filter (fun p ↦ p.1 = ∅ ∧ p.2 = ∅), L 0 0 0 0)) ''
        (ℋ : Set (Set (Set X)))) = b := by
  classical
  refine forall_congr' fun b ↦ forall_congr' fun hb ↦ ?_
  rw [choquetSugenoOp_def, image_congr_eq (fun 𝒟 h𝒟 ↦
    choquetSugenoTerm_const_of_isIdempotent ℛ L h𝒜 h𝒜hat μ μhat b hb h𝒟)]

/-- Counterexample to the printed idempotency formula whose first sum filters only by
$D \neq \emptyset$ (omitting $C \neq \emptyset$): on `Fin 2` with $\mathcal{H} = \{\{X\}\}$,
$\mathcal{R}(\{X\}) = \{(\emptyset, X)\}$, $\mathscr{A} = \widehat{\mathscr{A}} =
\mathscr{A}^{\inf}$, and $\mathrm{L}(x, y, z, w) = y$, the operator is idempotent on all
constants $b \mathbf{1}_X$ while the printed formula evaluates to $2 \neq 1$ at $b = 1$. -/
theorem ex_prop511_printed_eq35_ne :
    ∃ (ℋ : DecompSystem (Fin 2)) (ℛ : RelationFamily ℋ) (L : ℝ → ℝ → ℝ → ℝ → ℝ)
      (𝒜 𝒜hat : CondAggFamily (Fin 2)) (μ : MonotoneMeasure (Fin 2))
      (μhat : SignedSetFun (Fin 2)),
      𝒜.IsIdempotent ∧ 𝒜hat.IsIdempotent ∧
      (∀ (b : ℝ) (hb : 0 ≤ b),
        choquetSugenoOp ℋ ℛ L 𝒜 𝒜hat μ μhat (NonnegBddMeasFun.const b hb) = b) ∧
      sSup ((fun 𝒟 ↦
        (∑ p ∈ (ℛ.rel 𝒟).filter (fun p ↦ p.2 ≠ ∅), L 1 1 (μ p.1) (μhat p.2)) +
        (∑ p ∈ (ℛ.rel 𝒟).filter (fun p ↦ p.1 ≠ ∅ ∧ p.2 = ∅), L 1 0 (μ p.1) 0) +
        (∑ p ∈ (ℛ.rel 𝒟).filter (fun p ↦ p.1 = ∅ ∧ p.2 ≠ ∅), L 0 1 0 (μhat p.2)) +
        (∑ _p ∈ (ℛ.rel 𝒟).filter (fun p ↦ p.1 = ∅ ∧ p.2 = ∅), L 0 0 0 0)) ''
        (ℋ : Set (Set (Set (Fin 2))))) ≠ 1 := by
  classical
  let ℋ : DecompSystem (Fin 2) :=
    { collections := {{(Set.univ : Set (Fin 2))}}
      nonempty' := Set.singleton_nonempty _
      subset_sigma0' := by rintro _ rfl E rfl; exact ⟨MeasurableSet.univ, Set.univ_nonempty⟩ }
  let ℛ : RelationFamily ℋ :=
    { rel := fun _ ↦ {(∅, Set.univ)}
      mem_domain' := by
        intro 𝒟 h𝒟 p hp
        rw [Finset.mem_singleton] at hp
        have h𝒟' : 𝒟 = {Set.univ} := h𝒟
        subst hp; rw [h𝒟']; exact ⟨Or.inr rfl, Or.inl rfl⟩ }
  let L : ℝ → ℝ → ℝ → ℝ → ℝ := fun _ y _ _ ↦ y
  let μ := MonotoneMeasure.uniformCapacity (X := Fin 2)
  have huniv_ne : (Set.univ : Set (Fin 2)) ≠ ∅ := Set.univ_nonempty.ne_empty
  have huniv_mem : (Set.univ : Set (Fin 2)) ∈ nonemptyMeasurableSets (Fin 2) :=
    ⟨MeasurableSet.univ, Set.univ_nonempty⟩
  refine ⟨ℋ, ℛ, L, infFamily (Fin 2), infFamily (Fin 2), μ, μ.toSignedSetFun,
    isIdempotent_infFamily (Fin 2), isIdempotent_infFamily (Fin 2), ?_, ?_⟩
  · intro b hb
    rw [choquetSugenoOp_def, image_const_eq_singleton ℋ.nonempty (c := b), csSup_singleton]
    intro 𝒟 _
    rw [choquetSugenoTerm_def]
    have hrel : ℛ.rel 𝒟 = {(∅, (Set.univ : Set (Fin 2)))} := rfl
    rw [hrel, Finset.sum_singleton]
    exact CondAggFamily.eval_const_of_isIdempotent (isIdempotent_infFamily (Fin 2))
      huniv_mem b hb
  · rw [image_const_eq_singleton ℋ.nonempty (c := (2 : ℝ)), csSup_singleton]
    · norm_num
    · intro 𝒟 _
      have hrel : ℛ.rel 𝒟 = {(∅, (Set.univ : Set (Fin 2)))} := rfl
      rw [hrel, Finset.filter_singleton, Finset.filter_singleton, Finset.filter_singleton,
        Finset.filter_singleton]
      simp [L, huniv_ne]
      norm_num

/-! #### Specialization 1: `kernelL1` ($p$-variation) -/

/-- For `kernelL1 p` with $p \ge 1$, if `𝒜` and `𝒜hat` are idempotent and every relation pair
consists of nonempty sets, then every constant function $b \mathbf{1}_X$ evaluates to $0$. -/
theorem choquetSugenoOp_kernelL1_const_eq_zero {X : Type*} [MeasurableSpace X]
    (ℋ : DecompSystem X) (ℛ : RelationFamily ℋ) {p : ℝ} (hp : 1 ≤ p)
    {𝒜 𝒜hat : CondAggFamily X} (h𝒜 : 𝒜.IsIdempotent) (h𝒜hat : 𝒜hat.IsIdempotent)
    (hℛ : ∀ 𝒟 ∈ ℋ, ∀ q ∈ ℛ.rel 𝒟, q.1 ≠ ∅ ∧ q.2 ≠ ∅)
    (μ : MonotoneMeasure X) (μhat : SignedSetFun X) (b : ℝ) (hb : 0 ≤ b) :
    choquetSugenoOp ℋ ℛ (kernelL1 p) 𝒜 𝒜hat μ μhat (NonnegBddMeasFun.const b hb) = 0 := by
  have hp0 : p ≠ 0 := by linarith
  rw [choquetSugenoOp_def, image_const_eq_singleton ℋ.nonempty (c := 0), csSup_singleton]
  intro 𝒟 h𝒟
  rw [choquetSugenoTerm_def]
  refine Finset.sum_eq_zero fun q hq ↦ ?_
  have hne := hℛ 𝒟 h𝒟 q hq
  have hdom := ℛ.mem_domain h𝒟 hq
  rw [CondAggFamily.eval_const_of_isIdempotent h𝒜 (ℋ.mem_sigma0 h𝒟 (hdom.1.resolve_right hne.1)),
    CondAggFamily.eval_const_of_isIdempotent h𝒜hat (ℋ.mem_sigma0 h𝒟 (hdom.2.resolve_right hne.2))]
  simp [kernelL1_apply, Real.zero_rpow hp0]

/-- Under the hypotheses of `choquetSugenoOp_kernelL1_const_eq_zero`, the `kernelL1 p` operator
is not idempotent (sending $\mathbf{1}_X$ to $0 \neq 1$). -/
theorem choquetSugenoOp_kernelL1_not_idempotent {X : Type*} [MeasurableSpace X]
    (ℋ : DecompSystem X) (ℛ : RelationFamily ℋ) {p : ℝ} (hp : 1 ≤ p)
    {𝒜 𝒜hat : CondAggFamily X} (h𝒜 : 𝒜.IsIdempotent) (h𝒜hat : 𝒜hat.IsIdempotent)
    (hℛ : ∀ 𝒟 ∈ ℋ, ∀ q ∈ ℛ.rel 𝒟, q.1 ≠ ∅ ∧ q.2 ≠ ∅)
    (μ : MonotoneMeasure X) (μhat : SignedSetFun X) :
    ¬ (∀ (b : ℝ) (hb : 0 ≤ b),
      choquetSugenoOp ℋ ℛ (kernelL1 p) 𝒜 𝒜hat μ μhat (NonnegBddMeasFun.const b hb) = b) := by
  intro h
  have h1 := h 1 zero_le_one
  rw [choquetSugenoOp_kernelL1_const_eq_zero ℋ ℛ hp h𝒜 h𝒜hat hℛ μ μhat 1 zero_le_one] at h1
  norm_num at h1

/-! #### Specialization 2: `kernelL2` and `kernelL3` -/

/-- Idempotency reduction for `kernelL2 op` when `op 0 z = 0` for $z \ge 0$. -/
theorem choquetSugenoOp_kernelL2_idempotent_iff {X : Type*} [MeasurableSpace X]
    (ℋ : DecompSystem X) (ℛ : RelationFamily ℋ) {op : ℝ → ℝ → ℝ}
    (hop0_left : ∀ ⦃z : ℝ⦄, 0 ≤ z → op 0 z = 0)
    {𝒜 𝒜hat : CondAggFamily X} (h𝒜 : 𝒜.IsIdempotent) (h𝒜hat : 𝒜hat.IsIdempotent)
    (μ : MonotoneMeasure X) (μhat : SignedSetFun X) :
    (∀ (b : ℝ) (hb : 0 ≤ b),
      choquetSugenoOp ℋ ℛ (kernelL2 op) 𝒜 𝒜hat μ μhat (NonnegBddMeasFun.const b hb) = b) ↔
    ∀ (b : ℝ), 0 ≤ b →
      sSup ((fun 𝒟 ↦
        ∑ p ∈ (ℛ.rel 𝒟).filter (fun p ↦ p.1 ≠ ∅), op b (μ p.1)) ''
        (ℋ : Set (Set (Set X)))) = b := by
  classical
  rw [choquetSugenoOp_const_eq_iff ℋ ℛ (kernelL2 op) h𝒜 h𝒜hat μ μhat]
  refine forall_congr' fun b ↦ imp_congr_right fun _ ↦ ?_
  rw [image_congr_eq (g := fun 𝒟 ↦ ∑ p ∈ (ℛ.rel 𝒟).filter (fun p ↦ p.1 ≠ ∅), op b (μ p.1))]
  intro 𝒟 _
  simp only [kernelL2_apply, hop0_left le_rfl, Finset.sum_const_zero, add_zero]
  rw [← Finset.sum_filter_add_sum_filter_not ((ℛ.rel 𝒟).filter (fun p ↦ p.1 ≠ ∅))
    (fun p ↦ p.2 ≠ ∅)]
  simp only [Finset.filter_filter, not_not]

/-- Singleton-collection specialization of `choquetSugenoOp_kernelL2_idempotent_iff`: for
$\mathcal{H} = \{\{D\} : D \in \Sigma_0\}$ and the diagonal relation, idempotency reduces to
$\sup_{C \in \Sigma_0} (b \circ \mu(C)) = b$ for all $b \ge 0$. -/
theorem choquetSugenoOp_kernelL2_decompSingleton_idempotent_iff {X : Type*} [MeasurableSpace X]
    [Nonempty X] {op : ℝ → ℝ → ℝ}
    (hop0_left : ∀ ⦃z : ℝ⦄, 0 ≤ z → op 0 z = 0)
    {𝒜 𝒜hat : CondAggFamily X} (h𝒜 : 𝒜.IsIdempotent) (h𝒜hat : 𝒜hat.IsIdempotent)
    (μ : MonotoneMeasure X) (μhat : SignedSetFun X) :
    (∀ (b : ℝ) (hb : 0 ≤ b),
      choquetSugenoOp (decompSingleton X)
        (RelationFamily.diagonal (decompSingleton X)
          (by rintro _ ⟨D, _, rfl⟩; exact Set.finite_singleton D))
        (kernelL2 op) 𝒜 𝒜hat μ μhat (NonnegBddMeasFun.const b hb) = b) ↔
    ∀ (b : ℝ), 0 ≤ b →
      sSup ((fun C ↦ op b (μ C)) '' nonemptyMeasurableSets X) = b := by
  classical
  let hfin : ∀ ⦃𝒟 : Set (Set X)⦄, 𝒟 ∈ decompSingleton X → 𝒟.Finite := by
    rintro _ ⟨D, _, rfl⟩; exact Set.finite_singleton D
  rw [choquetSugenoOp_kernelL2_idempotent_iff (decompSingleton X)
    (RelationFamily.diagonal (decompSingleton X) hfin) hop0_left h𝒜 h𝒜hat μ μhat]
  refine forall_congr' fun b ↦ imp_congr_right fun _ ↦ ?_
  have hsingle : ∀ {C : Set X} (hC : C ∈ nonemptyMeasurableSets X),
      ∑ p ∈ ((RelationFamily.diagonal (decompSingleton X) hfin).rel {C}).filter (fun p ↦ p.1 ≠ ∅),
        op b (μ p.1) = op b (μ C) := by
    intro C hC
    have h𝒟 : ({C} : Set (Set X)) ∈ decompSingleton X := ⟨C, hC, rfl⟩
    rw [RelationFamily.diagonal_rel_eq (decompSingleton X) hfin h𝒟]
    have hto : (hfin h𝒟).toFinset = {C} := by ext E; simp
    rw [hto, Finset.image_singleton, Finset.filter_singleton,
      ite_eq_left_iff.mpr (fun hc ↦ (hc hC.2.ne_empty).elim), Finset.sum_singleton]
  have himg :
      ((fun 𝒟 ↦
        ∑ p ∈ ((RelationFamily.diagonal (decompSingleton X) hfin).rel 𝒟).filter (fun p ↦ p.1 ≠ ∅),
          op b (μ p.1)) '' (decompSingleton X : Set (Set (Set X)))) =
      (fun C ↦ op b (μ C)) '' nonemptyMeasurableSets X := by
    ext y
    simp only [Set.mem_image]
    constructor
    · rintro ⟨𝒟, h𝒟, rfl⟩
      obtain ⟨C, hC, rfl⟩ := mem_decompSingleton_iff.mp h𝒟
      exact ⟨C, hC, (hsingle hC).symm⟩
    · rintro ⟨C, hC, rfl⟩
      exact ⟨{C}, ⟨C, hC, rfl⟩, hsingle hC⟩
  rw [himg]

/-- Dual idempotency reduction for `kernelL3 op` when `op 0 w = 0` for all $w \in \mathbb{R}$. -/
theorem choquetSugenoOp_kernelL3_idempotent_iff {X : Type*} [MeasurableSpace X]
    (ℋ : DecompSystem X) (ℛ : RelationFamily ℋ) {op : ℝ → ℝ → ℝ}
    (hop0_left : ∀ w : ℝ, op 0 w = 0)
    {𝒜 𝒜hat : CondAggFamily X} (h𝒜 : 𝒜.IsIdempotent) (h𝒜hat : 𝒜hat.IsIdempotent)
    (μ : MonotoneMeasure X) (μhat : SignedSetFun X) :
    (∀ (b : ℝ) (hb : 0 ≤ b),
      choquetSugenoOp ℋ ℛ (kernelL3 op) 𝒜 𝒜hat μ μhat (NonnegBddMeasFun.const b hb) = b) ↔
    ∀ (b : ℝ), 0 ≤ b →
      sSup ((fun 𝒟 ↦
        ∑ p ∈ (ℛ.rel 𝒟).filter (fun p ↦ p.2 ≠ ∅), op b (μhat p.2)) ''
        (ℋ : Set (Set (Set X)))) = b := by
  classical
  rw [choquetSugenoOp_const_eq_iff ℋ ℛ (kernelL3 op) h𝒜 h𝒜hat μ μhat]
  refine forall_congr' fun b ↦ imp_congr_right fun _ ↦ ?_
  rw [image_congr_eq (g := fun 𝒟 ↦ ∑ p ∈ (ℛ.rel 𝒟).filter (fun p ↦ p.2 ≠ ∅), op b (μhat p.2))]
  intro 𝒟 _
  simp only [kernelL3_apply, hop0_left 0, Finset.sum_const_zero, add_zero]
  rw [← Finset.sum_filter_add_sum_filter_not ((ℛ.rel 𝒟).filter (fun p ↦ p.2 ≠ ∅))
    (fun p ↦ p.1 ≠ ∅)]
  simp only [Finset.filter_filter, not_not, and_comm]

/-- Singleton-collection specialization of `choquetSugenoOp_kernelL3_idempotent_iff`: for
$\mathcal{H} = \{\{D\} : D \in \Sigma_0\}$ and the diagonal relation, idempotency reduces to
$\sup_{D \in \Sigma_0} (b \circ \widehat{\mu}(D)) = b$ for all $b \ge 0$. -/
theorem choquetSugenoOp_kernelL3_decompSingleton_idempotent_iff {X : Type*} [MeasurableSpace X]
    [Nonempty X] {op : ℝ → ℝ → ℝ} (hop0_left : ∀ w : ℝ, op 0 w = 0)
    {𝒜 𝒜hat : CondAggFamily X} (h𝒜 : 𝒜.IsIdempotent) (h𝒜hat : 𝒜hat.IsIdempotent)
    (μ : MonotoneMeasure X) (μhat : SignedSetFun X) :
    (∀ (b : ℝ) (hb : 0 ≤ b),
      choquetSugenoOp (decompSingleton X)
        (RelationFamily.diagonal (decompSingleton X)
          (by rintro _ ⟨D, _, rfl⟩; exact Set.finite_singleton D))
        (kernelL3 op) 𝒜 𝒜hat μ μhat (NonnegBddMeasFun.const b hb) = b) ↔
    ∀ (b : ℝ), 0 ≤ b →
      sSup ((fun D ↦ op b (μhat D)) '' nonemptyMeasurableSets X) = b := by
  classical
  let hfin : ∀ ⦃𝒟 : Set (Set X)⦄, 𝒟 ∈ decompSingleton X → 𝒟.Finite := by
    rintro _ ⟨D, _, rfl⟩; exact Set.finite_singleton D
  rw [choquetSugenoOp_kernelL3_idempotent_iff (decompSingleton X)
    (RelationFamily.diagonal (decompSingleton X) hfin) hop0_left h𝒜 h𝒜hat μ μhat]
  refine forall_congr' fun b ↦ imp_congr_right fun _ ↦ ?_
  have hsingle : ∀ {D : Set X} (hD : D ∈ nonemptyMeasurableSets X),
      ∑ p ∈ ((RelationFamily.diagonal (decompSingleton X) hfin).rel {D}).filter (fun p ↦ p.2 ≠ ∅),
        op b (μhat p.2) = op b (μhat D) := by
    intro D hD
    have h𝒟 : ({D} : Set (Set X)) ∈ decompSingleton X := ⟨D, hD, rfl⟩
    rw [RelationFamily.diagonal_rel_eq (decompSingleton X) hfin h𝒟]
    have hto : (hfin h𝒟).toFinset = {D} := by ext E; simp
    rw [hto, Finset.image_singleton, Finset.filter_singleton,
      ite_eq_left_iff.mpr (fun hc ↦ (hc hD.2.ne_empty).elim), Finset.sum_singleton]
  have himg :
      ((fun 𝒟 ↦
        ∑ p ∈ ((RelationFamily.diagonal (decompSingleton X) hfin).rel 𝒟).filter (fun p ↦ p.2 ≠ ∅),
          op b (μhat p.2)) '' (decompSingleton X : Set (Set (Set X)))) =
      (fun D ↦ op b (μhat D)) '' nonemptyMeasurableSets X := by
    ext y
    simp only [Set.mem_image]
    constructor
    · rintro ⟨𝒟, h𝒟, rfl⟩
      obtain ⟨D, hD, rfl⟩ := mem_decompSingleton_iff.mp h𝒟
      exact ⟨D, hD, (hsingle hD).symm⟩
    · rintro ⟨D, hD, rfl⟩
      exact ⟨{D}, ⟨D, hD, rfl⟩, hsingle hD⟩
  rw [himg]

/-! #### Specialization 3: `kernelL4` along `decompChain` and `relPlus` -/

/-- Idempotency reduction for `kernelL4 op` on `decompChain X` with `relPlus X` when
$\widehat{\mu} \le \mu$ on measurable sets. -/
theorem choquetSugenoOp_kernelL4_relPlus_idempotent_iff {X : Type*} [MeasurableSpace X]
    [Nonempty X] (op : ℝ → ℝ → ℝ) {𝒜 𝒜hat : CondAggFamily X} (h𝒜 : 𝒜.IsIdempotent)
    {μ μhat : MonotoneMeasure X} (hle : μhat.LeOnMeas μ) :
    (∀ (b : ℝ) (hb : 0 ≤ b),
      choquetSugenoOp (decompChain X) (relPlus X) (kernelL4 op) 𝒜 𝒜hat μ μhat.toSignedSetFun
        (NonnegBddMeasFun.const b hb) = b) ↔
    ∀ (b : ℝ), 0 ≤ b →
      sSup ((fun 𝒟 : {𝒟 : Set (Set X) // 𝒟 ∈ decompChain X} ↦
        ∑ i : Fin (chainLen 𝒟.2),
          op b (μ (chainSeq 𝒟.2 i) - μhat (chainNext 𝒟.2 i))) '' Set.univ) = b := by
  have hterm : ∀ (b : ℝ) (hb : 0 ≤ b) {𝒟 : Set (Set X)} (h𝒟 : 𝒟 ∈ decompChain X),
      choquetSugenoTerm (relPlus X) (kernelL4 op) 𝒜 𝒜hat μ μhat.toSignedSetFun
        (NonnegBddMeasFun.const b hb) 𝒟 =
        ∑ i : Fin (chainLen h𝒟), op b (μ (chainSeq h𝒟 i) - μhat (chainNext h𝒟 i)) := by
    intro b hb 𝒟 h𝒟
    rw [choquetSugenoTerm_relPlus_eq _ _ _ _ _ _ h𝒟]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hD_m := (mem_nonemptyMeasurableSets_iff.mp (chainSeq_mem_sigma0 h𝒟 i)).1
    have hN_m := measurableSet_chainNext h𝒟 i
    have hdiff : 0 ≤ μ (chainSeq h𝒟 i) - μhat (chainNext h𝒟 i) :=
      sub_nonneg.mpr ((hle hN_m).trans (μ.mono hN_m hD_m (chainNext_subset h𝒟 i)))
    rw [kernelL4_apply,
      CondAggFamily.eval_const_of_isIdempotent h𝒜 (chainSeq_mem_sigma0 h𝒟 i) b hb,
      MonotoneMeasure.toSignedSetFun_apply, posPart_of_nonneg hdiff]
  refine forall_congr' fun b ↦ forall_congr' fun hb ↦ ?_
  rw [choquetSugenoOp_def]
  have himg :
      (choquetSugenoTerm (relPlus X) (kernelL4 op) 𝒜 𝒜hat μ μhat.toSignedSetFun
          (NonnegBddMeasFun.const b hb) '' (decompChain X : Set (Set (Set X)))) =
      (fun 𝒟 : {𝒟 : Set (Set X) // 𝒟 ∈ decompChain X} ↦
        ∑ i : Fin (chainLen 𝒟.2),
          op b (μ (chainSeq 𝒟.2 i) - μhat (chainNext 𝒟.2 i))) '' Set.univ := by
    ext y; simp only [Set.mem_image, Set.mem_univ, true_and]
    exact ⟨fun ⟨𝒟, h𝒟, hy⟩ ↦ ⟨⟨𝒟, h𝒟⟩, hy ▸ (hterm b hb h𝒟).symm⟩,
      fun ⟨⟨𝒟, h𝒟⟩, hy⟩ ↦ ⟨𝒟, h𝒟, hy ▸ hterm b hb h𝒟⟩⟩
  rw [himg]

private lemma sum_chain_diff_eq_head {X : Type*} [MeasurableSpace X] [Nonempty X]
    (μ : MonotoneMeasure X) {𝒟 : Set (Set X)} (h𝒟 : 𝒟 ∈ decompChain X) :
    ∑ i : Fin (chainLen h𝒟), (μ (chainSeq h𝒟 i) - μ (chainNext h𝒟 i)) =
      μ (chainSeq h𝒟 ⟨0, chainLen_pos h𝒟⟩) := by
  let l := chainLen h𝒟
  have hl : 0 < l := chainLen_pos h𝒟
  let a : ℕ → ℝ := fun k ↦ if hk : k < l then μ (chainSeq h𝒟 ⟨k, hk⟩) else 0
  have hstep : ∀ i : Fin l, μ (chainSeq h𝒟 i) - μ (chainNext h𝒟 i) = a i.1 - a (i.1 + 1) := by
    intro i
    simp only [a, i.2, ↓reduceDIte]
    by_cases h : i.1 + 1 < l
    · rw [chainNext_of_lt h𝒟 h, dite_eq_left_of_eq_true (eq_true h)]
    · rw [chainNext_of_eq_last h𝒟 (by omega), MonotoneMeasure.map_empty,
        dite_eq_right_of_eq_false (eq_false h)]
  have htele : ∀ n : ℕ, ∑ k ∈ Finset.range n, (a k - a (k + 1)) = a 0 - a n := by
    intro n; induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih]; ring
  calc
    ∑ i : Fin l, (μ (chainSeq h𝒟 i) - μ (chainNext h𝒟 i))
        = ∑ i : Fin l, (a i.1 - a (i.1 + 1)) := Finset.sum_congr rfl fun i _ ↦ hstep i
    _ = ∑ k ∈ Finset.range l, (a k - a (k + 1)) :=
      Fin.sum_univ_eq_sum_range (fun k ↦ a k - a (k + 1)) l
    _ = a 0 - a l := htele l
    _ = μ (chainSeq h𝒟 ⟨0, hl⟩) := by simp [a, hl]

/-- For multiplication $\circ = \cdot$ and a capacity $\mu = \widehat{\mu} \in \mathbf{M}^1$, the
`kernelL4` operator on `decompChain X` along `relPlus X` is idempotent for every idempotent FCA
`𝒜`. -/
theorem choquetSugenoOp_kernelL4_relPlus_mul_const {X : Type*} [MeasurableSpace X] [Nonempty X]
    {𝒜 𝒜hat : CondAggFamily X} (h𝒜 : 𝒜.IsIdempotent)
    {μ : MonotoneMeasure X} (hμ : μ.IsCapacity) (b : ℝ) (hb : 0 ≤ b) :
    choquetSugenoOp (decompChain X) (relPlus X) (kernelL4 (· * ·)) 𝒜 𝒜hat μ μ.toSignedSetFun
      (NonnegBddMeasFun.const b hb) = b := by
  have hterm : ∀ {𝒟 : Set (Set X)} (h𝒟 : 𝒟 ∈ decompChain X),
      choquetSugenoTerm (relPlus X) (kernelL4 (· * ·)) 𝒜 𝒜hat μ μ.toSignedSetFun
        (NonnegBddMeasFun.const b hb) 𝒟 = b * μ (chainSeq h𝒟 ⟨0, chainLen_pos h𝒟⟩) := by
    intro 𝒟 h𝒟
    rw [choquetSugenoTerm_relPlus_eq _ _ _ _ _ _ h𝒟]
    have hrew :
        (∑ i : Fin (chainLen h𝒟),
          kernelL4 (· * ·) (𝒜.eval (chainSeq h𝒟 i) (NonnegBddMeasFun.const b hb))
            (𝒜hat.eval (chainNext h𝒟 i) (NonnegBddMeasFun.const b hb))
            (μ (chainSeq h𝒟 i)) (μ.toSignedSetFun (chainNext h𝒟 i))) =
        ∑ i : Fin (chainLen h𝒟), b * (μ (chainSeq h𝒟 i) - μ (chainNext h𝒟 i)) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hD_m := (mem_nonemptyMeasurableSets_iff.mp (chainSeq_mem_sigma0 h𝒟 i)).1
      have hN_m := measurableSet_chainNext h𝒟 i
      have hdiff : 0 ≤ μ (chainSeq h𝒟 i) - μ (chainNext h𝒟 i) :=
        sub_nonneg.mpr (μ.mono hN_m hD_m (chainNext_subset h𝒟 i))
      rw [kernelL4_apply,
        CondAggFamily.eval_const_of_isIdempotent h𝒜 (chainSeq_mem_sigma0 h𝒟 i) b hb,
        MonotoneMeasure.toSignedSetFun_apply, posPart_of_nonneg hdiff]
    rw [hrew, ← Finset.mul_sum, sum_chain_diff_eq_head μ h𝒟]
  have hle_b : ∀ {𝒟 : Set (Set X)} (h𝒟 : 𝒟 ∈ decompChain X),
      choquetSugenoTerm (relPlus X) (kernelL4 (· * ·)) 𝒜 𝒜hat μ μ.toSignedSetFun
        (NonnegBddMeasFun.const b hb) 𝒟 ≤ b := fun h𝒟 ↦ by
    rw [hterm h𝒟]
    have hle1 := μ.le_one_of_isCapacity hμ (chainSeq_mem_sigma0 h𝒟 ⟨0, chainLen_pos h𝒟⟩).1
    nlinarith
  have hbdd : BddAbove ((choquetSugenoTerm (relPlus X) (kernelL4 (· * ·)) 𝒜 𝒜hat μ
      μ.toSignedSetFun (NonnegBddMeasFun.const b hb)) ''
      (decompChain X : Set (Set (Set X)))) :=
    ⟨b, by rintro _ ⟨𝒟, h𝒟, rfl⟩; exact hle_b h𝒟⟩
  apply le_antisymm (choquetSugenoOp_le fun _ h𝒟 ↦ hle_b h𝒟)
  have huniv_mem := singleton_univ_mem_decompChain X
  have hval : choquetSugenoTerm (relPlus X) (kernelL4 (· * ·)) 𝒜 𝒜hat μ μ.toSignedSetFun
      (NonnegBddMeasFun.const b hb) {Set.univ} = b := by
    rw [hterm huniv_mem]
    have hhead : chainSeq huniv_mem ⟨0, chainLen_pos huniv_mem⟩ = Set.univ := by
      simpa using chainSeq_mem huniv_mem ⟨0, chainLen_pos huniv_mem⟩
    rw [hhead, MonotoneMeasure.isCapacity_iff.mp hμ, mul_one]
  exact hval.symm.trans_le (choquetSugenoTerm_le_choquetSugenoOp hbdd huniv_mem)

/-! #### Specialization 4: `kernelL5` on `decompOne` with `complRel` -/

/-- Idempotency reduction for `kernelL5 op` on `decompOne X` with the complement relation
`complRel X` when `op 0 z = 0` for $z \ge 0$: the only surviving term is `(Set.univ, ∅)`,
reducing idempotency to `op b (μ Set.univ) = b` for all $b \ge 0$. -/
theorem choquetSugenoOp_kernelL5_complRel_idempotent_iff {X : Type*} [Finite X] [Nonempty X]
    [MeasurableSpace X] {op : ℝ → ℝ → ℝ} (hop0 : ∀ ⦃z : ℝ⦄, 0 ≤ z → op 0 z = 0)
    {𝒜 𝒜hat : CondAggFamily X} (h𝒜 : 𝒜.IsIdempotent) (h𝒜hat : 𝒜hat.IsIdempotent)
    (μ : MonotoneMeasure X) (μhat : SignedSetFun X) :
    (∀ (b : ℝ) (hb : 0 ≤ b),
      choquetSugenoOp (decompOne X) (complRel X) (kernelL5 op) 𝒜 𝒜hat μ μhat
        (NonnegBddMeasFun.const b hb) = b) ↔
    ∀ (b : ℝ), 0 ≤ b → op b (μ Set.univ) = b := by
  classical
  have huniv_mem : (Set.univ : Set X) ∈ nonemptyMeasurableSets X :=
    ⟨MeasurableSet.univ, Set.univ_nonempty⟩
  have h𝒟_one : nonemptyMeasurableSets X ∈ decompOne X := mem_decompOne_iff.mpr rfl
  have hℛ : ∀ p : Set X × Set X,
      p ∈ (complRel X).rel (nonemptyMeasurableSets X) ↔
        ∃ D ∈ nonemptyMeasurableSets X, p = (D, Dᶜ) := by
    intro p
    rw [complRel_rel_eq h𝒟_one]
    simp only [Finset.mem_image, Set.Finite.mem_toFinset]
    exact ⟨fun ⟨D, hD, hp⟩ ↦ ⟨D, hD, hp.symm⟩, fun ⟨D, hD, hp⟩ ↦ ⟨D, hD, hp.symm⟩⟩
  have hterm : ∀ (b : ℝ) (hb : 0 ≤ b),
      choquetSugenoTerm (complRel X) (kernelL5 op) 𝒜 𝒜hat μ μhat (NonnegBddMeasFun.const b hb)
        (nonemptyMeasurableSets X) = op b (μ Set.univ) := by
    intro b hb
    rw [choquetSugenoTerm_def]
    have hmem_univ : ((Set.univ : Set X), (∅ : Set X)) ∈
        (complRel X).rel (nonemptyMeasurableSets X) :=
      (hℛ _).mpr ⟨Set.univ, huniv_mem, by simp⟩
    rw [Finset.sum_eq_single ((Set.univ : Set X), (∅ : Set X))]
    · rw [CondAggFamily.eval_const_of_isIdempotent h𝒜 huniv_mem b hb, CondAggFamily.eval_empty,
        kernelL5_apply, sub_zero, posPart_of_nonneg hb]
    · intro p hp hne
      obtain ⟨D, hD, rfl⟩ := (hℛ p).mp hp
      have hD_ne_univ : D ≠ Set.univ := fun hEq ↦ hne (by subst hEq; simp)
      have hDc_mem : Dᶜ ∈ nonemptyMeasurableSets X :=
        ⟨hD.1.compl, Set.nonempty_compl.mpr hD_ne_univ⟩
      rw [CondAggFamily.eval_const_of_isIdempotent h𝒜 hD b hb,
        CondAggFamily.eval_const_of_isIdempotent h𝒜hat hDc_mem b hb,
        kernelL5_apply, sub_self, posPart_of_nonneg le_rfl]
      exact hop0 (μ.nonneg hD.1)
    · intro habs; exact (habs hmem_univ).elim
  refine forall_congr' fun b ↦ forall_congr' fun hb ↦ ?_
  rw [choquetSugenoOp_def, image_const_eq_singleton (decompOne X).nonempty
    (c := op b (μ Set.univ)), csSup_singleton]
  intro 𝒟 h𝒟
  rw [mem_decompOne_iff.mp h𝒟]
  exact hterm b hb

/-! #### Specialization 5: `kernelL6` along `decompChain` and `relMinus` -/

/-- Idempotency reduction for `kernelL6 op δ` on `decompChain X` along `relMinus X` when `δ` is a
dissimilarity function and `op 0 z = 0` for $z \ge 0$. -/
theorem choquetSugenoOp_kernelL6_relMinus_idempotent_iff {X : Type*} [MeasurableSpace X]
    [Nonempty X] {op δ : ℝ → ℝ → ℝ} (hδ : IsDissimilarity δ)
    (hop0 : ∀ ⦃z : ℝ⦄, 0 ≤ z → op 0 z = 0)
    {𝒜 𝒜hat : CondAggFamily X} (h𝒜 : 𝒜.IsIdempotent) (h𝒜hat : 𝒜hat.IsIdempotent)
    (μ : MonotoneMeasure X) (μhat : SignedSetFun X) :
    (∀ (b : ℝ) (hb : 0 ≤ b),
      choquetSugenoOp (decompChain X) (relMinus X) (kernelL6 op δ) 𝒜 𝒜hat μ μhat
        (NonnegBddMeasFun.const b hb) = b) ↔
    ∀ (b : ℝ), 0 ≤ b →
      sSup ((fun D ↦ op (δ b 0) (μ D)) '' nonemptyMeasurableSets X) = b := by
  have hterm : ∀ (b : ℝ) (hb : 0 ≤ b) {𝒟 : Set (Set X)} (h𝒟 : 𝒟 ∈ decompChain X),
      choquetSugenoTerm (relMinus X) (kernelL6 op δ) 𝒜 𝒜hat μ μhat
        (NonnegBddMeasFun.const b hb) 𝒟 =
        op (δ b 0) (μ (chainSeq h𝒟 ⟨0, chainLen_pos h𝒟⟩)) := by
    intro b hb 𝒟 h𝒟
    rw [choquetSugenoTerm_relMinus_eq _ _ _ _ _ _ h𝒟,
      Finset.sum_eq_single ⟨0, chainLen_pos h𝒟⟩]
    · rw [chainPrev_zero, CondAggFamily.eval_empty,
        CondAggFamily.eval_const_of_isIdempotent h𝒜 (chainSeq_mem_sigma0 h𝒟 _) b hb,
        kernelL6_apply]
    · intro i _ hi
      have hpos : 0 < i.1 := Nat.pos_of_ne_zero fun h0 ↦ hi (Fin.ext h0)
      rw [chainPrev_of_pos h𝒟 hpos,
        CondAggFamily.eval_const_of_isIdempotent h𝒜 (chainSeq_mem_sigma0 h𝒟 i) b hb,
        CondAggFamily.eval_const_of_isIdempotent h𝒜hat (chainSeq_mem_sigma0 h𝒟 _) b hb,
        kernelL6_apply, hδ.self hb]
      exact hop0 (μ.nonneg (chainSeq_mem_sigma0 h𝒟 i).1)
    · intro habs; exact (habs (Finset.mem_univ _)).elim
  refine forall_congr' fun b ↦ forall_congr' fun hb ↦ ?_
  rw [choquetSugenoOp_def]
  have himg :
      (choquetSugenoTerm (relMinus X) (kernelL6 op δ) 𝒜 𝒜hat μ μhat
          (NonnegBddMeasFun.const b hb) '' (decompChain X : Set (Set (Set X)))) =
      (fun D ↦ op (δ b 0) (μ D)) '' nonemptyMeasurableSets X := by
    ext y; simp only [Set.mem_image]
    constructor
    · rintro ⟨𝒟, h𝒟, rfl⟩
      exact ⟨chainSeq h𝒟 ⟨0, chainLen_pos h𝒟⟩, chainSeq_mem_sigma0 h𝒟 _, (hterm b hb h𝒟).symm⟩
    · rintro ⟨D, hD, rfl⟩
      have h𝒟 : ({D} : Set (Set X)) ∈ decompChain X := by
        rw [mem_decompChain_iff, isFiniteChain_iff]
        exact ⟨Set.finite_singleton D, Set.singleton_nonempty D, by rintro _ rfl; exact hD,
          Set.subsingleton_singleton.isChain⟩
      refine ⟨{D}, h𝒟, ?_⟩
      rw [hterm b hb h𝒟]
      have hhead : chainSeq h𝒟 ⟨0, chainLen_pos h𝒟⟩ = D := by
        simpa using chainSeq_mem h𝒟 ⟨0, chainLen_pos h𝒟⟩
      rw [hhead]
  rw [himg]

/-- Sufficient condition for idempotency of `kernelL6 op δ` along `relMinus X`: if `z ↦ op a z`
is nondecreasing on $[0, \infty)$ for $a \ge 0$ and $\delta(b, 0) \circ \mu(X) = b$, then the
operator preserves every constant $b \mathbf{1}_X$. -/
theorem choquetSugenoOp_kernelL6_relMinus_const_of_mono {X : Type*} [MeasurableSpace X]
    [Nonempty X] {op δ : ℝ → ℝ → ℝ} (hδ : IsDissimilarity δ)
    (hop0 : ∀ ⦃z : ℝ⦄, 0 ≤ z → op 0 z = 0)
    (hmono : ∀ ⦃a z₁ z₂ : ℝ⦄, 0 ≤ a → 0 ≤ z₁ → z₁ ≤ z₂ → op a z₁ ≤ op a z₂)
    {𝒜 𝒜hat : CondAggFamily X} (h𝒜 : 𝒜.IsIdempotent) (h𝒜hat : 𝒜hat.IsIdempotent)
    (μ : MonotoneMeasure X) (μhat : SignedSetFun X)
    (hunit : ∀ ⦃b : ℝ⦄, 0 ≤ b → op (δ b 0) (μ Set.univ) = b) :
    ∀ (b : ℝ) (hb : 0 ≤ b),
      choquetSugenoOp (decompChain X) (relMinus X) (kernelL6 op δ) 𝒜 𝒜hat μ μhat
        (NonnegBddMeasFun.const b hb) = b := by
  rw [choquetSugenoOp_kernelL6_relMinus_idempotent_iff hδ hop0 h𝒜 h𝒜hat μ μhat]
  intro b hb
  have huniv_mem : (Set.univ : Set X) ∈ nonemptyMeasurableSets X :=
    ⟨MeasurableSet.univ, Set.univ_nonempty⟩
  have hle : ∀ D ∈ nonemptyMeasurableSets X, op (δ b 0) (μ D) ≤ b := fun D hD ↦
    (hmono (hδ.nonneg hb le_rfl) (μ.nonneg hD.1)
      (μ.mono hD.1 MeasurableSet.univ (Set.subset_univ D))).trans_eq (hunit hb)
  have hbdd : BddAbove ((fun D ↦ op (δ b 0) (μ D)) '' nonemptyMeasurableSets X) :=
    ⟨b, by rintro _ ⟨D, hD, rfl⟩; exact hle D hD⟩
  apply le_antisymm
  · exact csSup_le ⟨_, ⟨Set.univ, huniv_mem, rfl⟩⟩ (by rintro _ ⟨D, hD, rfl⟩; exact hle D hD)
  · exact (hunit hb).symm.trans_le (le_csSup hbdd ⟨Set.univ, huniv_mem, rfl⟩)

/-! #### Specialization 6: `kernelL7` along `decompChain` and `relMinus` -/

/-- Repaired idempotency characterization for `kernelL7 F₁ F₂` on `decompChain X` along
`relMinus X`: the initial chain term $(D_0, \emptyset)$ contributes
$\mathrm{F}_1(b, \mu(D_0)) - \mathrm{F}_2(0, \mu(D_0))$, while positive indices contribute
$\mathrm{F}_1(b, \mu(D_i)) - \mathrm{F}_2(b, \mu(D_i))$. -/
theorem choquetSugenoOp_kernelL7_relMinus_idempotent_iff {X : Type*} [MeasurableSpace X]
    [Nonempty X] (F₁ F₂ : ℝ → ℝ → ℝ) {𝒜 𝒜hat : CondAggFamily X}
    (h𝒜 : 𝒜.IsIdempotent) (h𝒜hat : 𝒜hat.IsIdempotent)
    (μ : MonotoneMeasure X) (μhat : SignedSetFun X) :
    (∀ (b : ℝ) (hb : 0 ≤ b),
      choquetSugenoOp (decompChain X) (relMinus X) (kernelL7 F₁ F₂) 𝒜 𝒜hat μ μhat
        (NonnegBddMeasFun.const b hb) = b) ↔
    ∀ (b : ℝ), 0 ≤ b →
      sSup ((fun 𝒟 : {𝒟 : Set (Set X) // 𝒟 ∈ decompChain X} ↦
        (F₁ b (μ (chainSeq 𝒟.2 ⟨0, chainLen_pos 𝒟.2⟩)) -
          F₂ 0 (μ (chainSeq 𝒟.2 ⟨0, chainLen_pos 𝒟.2⟩))) +
        ∑ i ∈ Finset.univ.filter (fun i : Fin (chainLen 𝒟.2) ↦ 0 < i.1),
          (F₁ b (μ (chainSeq 𝒟.2 i)) - F₂ b (μ (chainSeq 𝒟.2 i)))) '' Set.univ) = b := by
  have hterm : ∀ (b : ℝ) (hb : 0 ≤ b) {𝒟 : Set (Set X)} (h𝒟 : 𝒟 ∈ decompChain X),
      choquetSugenoTerm (relMinus X) (kernelL7 F₁ F₂) 𝒜 𝒜hat μ μhat
        (NonnegBddMeasFun.const b hb) 𝒟 =
        (F₁ b (μ (chainSeq h𝒟 ⟨0, chainLen_pos h𝒟⟩)) -
          F₂ 0 (μ (chainSeq h𝒟 ⟨0, chainLen_pos h𝒟⟩))) +
        ∑ i ∈ Finset.univ.filter (fun i : Fin (chainLen h𝒟) ↦ 0 < i.1),
          (F₁ b (μ (chainSeq h𝒟 i)) - F₂ b (μ (chainSeq h𝒟 i))) := by
    intro b hb 𝒟 h𝒟
    rw [choquetSugenoTerm_relMinus_eq _ _ _ _ _ _ h𝒟]
    have hsplit : (Finset.univ : Finset (Fin (chainLen h𝒟))) =
        insert ⟨0, chainLen_pos h𝒟⟩
          (Finset.univ.filter (fun i : Fin (chainLen h𝒟) ↦ 0 < i.1)) := by
      ext i
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff]
      rcases Nat.eq_zero_or_pos i.1 with h0 | hpos
      · exact Or.inl (Fin.ext h0)
      · exact Or.inr hpos
    conv_lhs => rw [hsplit]
    rw [Finset.sum_insert (by simp)]
    congr 1
    · rw [chainPrev_zero, CondAggFamily.eval_empty,
        CondAggFamily.eval_const_of_isIdempotent h𝒜 (chainSeq_mem_sigma0 h𝒟 _) b hb,
        kernelL7_apply]
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [chainPrev_of_pos h𝒟 (Finset.mem_filter.mp hi).2,
        CondAggFamily.eval_const_of_isIdempotent h𝒜 (chainSeq_mem_sigma0 h𝒟 i) b hb,
        CondAggFamily.eval_const_of_isIdempotent h𝒜hat (chainSeq_mem_sigma0 h𝒟 _) b hb,
        kernelL7_apply]
  refine forall_congr' fun b ↦ forall_congr' fun hb ↦ ?_
  rw [choquetSugenoOp_def]
  have himg :
      (choquetSugenoTerm (relMinus X) (kernelL7 F₁ F₂) 𝒜 𝒜hat μ μhat
          (NonnegBddMeasFun.const b hb) '' (decompChain X : Set (Set (Set X)))) =
      (fun 𝒟 : {𝒟 : Set (Set X) // 𝒟 ∈ decompChain X} ↦
        (F₁ b (μ (chainSeq 𝒟.2 ⟨0, chainLen_pos 𝒟.2⟩)) -
          F₂ 0 (μ (chainSeq 𝒟.2 ⟨0, chainLen_pos 𝒟.2⟩))) +
        ∑ i ∈ Finset.univ.filter (fun i : Fin (chainLen 𝒟.2) ↦ 0 < i.1),
          (F₁ b (μ (chainSeq 𝒟.2 i)) - F₂ b (μ (chainSeq 𝒟.2 i)))) '' Set.univ := by
    ext y; simp only [Set.mem_image, Set.mem_univ, true_and]
    exact ⟨fun ⟨𝒟, h𝒟, hy⟩ ↦ ⟨⟨𝒟, h𝒟⟩, hy ▸ (hterm b hb h𝒟).symm⟩,
      fun ⟨⟨𝒟, h𝒟⟩, hy⟩ ↦ ⟨𝒟, h𝒟, hy ▸ hterm b hb h𝒟⟩⟩
  rw [himg]

/-- Counterexample to the printed `kernelL7` idempotency formula: on `Fin 2` with
$\mathrm{F}_1(x, z) = \mathrm{F}_2(x, z) = x z$, $\mu = \mathrm{uniformCapacity}$, and
$\mathscr{A} = \widehat{\mathscr{A}} = \mathscr{A}^{\inf}$, the operator is idempotent on all
constants $b \mathbf{1}_X$, whereas the printed formula evaluates to $0 \neq 1$ at $b = 1$. -/
theorem ex_bullet6_printed_L7_ne :
    let F : ℝ → ℝ → ℝ := fun x z ↦ x * z
    let μ := MonotoneMeasure.uniformCapacity (X := Fin 2)
    (∀ (b : ℝ) (hb : 0 ≤ b),
      choquetSugenoOp (decompChain (Fin 2)) (relMinus (Fin 2)) (kernelL7 F F)
        (infFamily (Fin 2)) (infFamily (Fin 2)) μ μ.toSignedSetFun
        (NonnegBddMeasFun.const b hb) = b) ∧
    sSup ((fun 𝒟 : {𝒟 : Set (Set (Fin 2)) // 𝒟 ∈ decompChain (Fin 2)} ↦
      ∑ i : Fin (chainLen 𝒟.2), (F 1 (μ (chainSeq 𝒟.2 i)) - F 1 (μ (chainSeq 𝒟.2 i)))) ''
      Set.univ) ≠ 1 := by
  intro F μ
  constructor
  · rw [choquetSugenoOp_kernelL7_relMinus_idempotent_iff F F (isIdempotent_infFamily (Fin 2))
      (isIdempotent_infFamily (Fin 2)) μ μ.toSignedSetFun]
    intro b hb
    let g : {𝒟 : Set (Set (Fin 2)) // 𝒟 ∈ decompChain (Fin 2)} → ℝ := fun 𝒟 ↦
      (F b (μ (chainSeq 𝒟.2 ⟨0, chainLen_pos 𝒟.2⟩)) -
        F 0 (μ (chainSeq 𝒟.2 ⟨0, chainLen_pos 𝒟.2⟩))) +
      ∑ i ∈ Finset.univ.filter (fun i : Fin (chainLen 𝒟.2) ↦ 0 < i.1),
        (F b (μ (chainSeq 𝒟.2 i)) - F b (μ (chainSeq 𝒟.2 i)))
    change sSup (g '' Set.univ) = b
    have hg : ∀ 𝒟, g 𝒟 = b * μ (chainSeq 𝒟.2 ⟨0, chainLen_pos 𝒟.2⟩) := fun 𝒟 ↦ by simp [g, F]
    have hle : ∀ 𝒟, g 𝒟 ≤ b := fun 𝒟 ↦ by
      rw [hg 𝒟]
      have hle1 := μ.le_one_of_isCapacity MonotoneMeasure.isCapacity_uniformCapacity
        (chainSeq_mem_sigma0 𝒟.2 ⟨0, chainLen_pos 𝒟.2⟩).1
      nlinarith
    have huniv_mem := singleton_univ_mem_decompChain (Fin 2)
    have hval : g ⟨{Set.univ}, huniv_mem⟩ = b := by
      rw [hg]
      have hhead : chainSeq huniv_mem ⟨0, chainLen_pos huniv_mem⟩ = Set.univ := by
        simpa using chainSeq_mem huniv_mem ⟨0, chainLen_pos huniv_mem⟩
      rw [hhead, MonotoneMeasure.isCapacity_iff.mp MonotoneMeasure.isCapacity_uniformCapacity,
        mul_one]
    apply le_antisymm
    · exact csSup_le ⟨_, ⟨⟨{Set.univ}, huniv_mem⟩, Set.mem_univ _, rfl⟩⟩
        (by rintro _ ⟨𝒟, -, rfl⟩; exact hle 𝒟)
    · exact hval.symm.trans_le (le_csSup ⟨b, by rintro _ ⟨𝒟, -, rfl⟩; exact hle 𝒟⟩
        ⟨⟨{Set.univ}, huniv_mem⟩, Set.mem_univ _, rfl⟩)
  · have hne : (Set.univ : Set {𝒟 : Set (Set (Fin 2)) // 𝒟 ∈ decompChain (Fin 2)}).Nonempty :=
      ⟨⟨{Set.univ}, singleton_univ_mem_decompChain (Fin 2)⟩, Set.mem_univ _⟩
    rw [image_const_eq_singleton hne (c := (0 : ℝ)) (fun _ _ ↦ by simp), csSup_singleton]
    norm_num

end Idempotency

/-! ### Joint intended-domain non-vacuity witness -/

section NonVacuity

private noncomputable def nonaddCapacity : MonotoneMeasure (Fin 3) where
  toFun D := by classical exact if D = ∅ then 0 else 1
  map_empty' := by classical simp
  nonneg' D _ := by classical split_ifs <;> norm_num
  mono' C D _ _ hCD := by
    classical
    by_cases hC : C = ∅
    · simp [hC]; split_ifs <;> norm_num
    · have hD : D ≠ ∅ := fun h ↦ hC (Set.eq_empty_of_subset hCD h)
      simp [hC, hD]

private lemma nonaddCapacity_apply (D : Set (Fin 3)) :
    nonaddCapacity D = by classical exact if D = ∅ then 0 else 1 := rfl

private lemma isCapacity_nonaddCapacity : nonaddCapacity.IsCapacity := by
  classical
  rw [MonotoneMeasure.isCapacity_iff, nonaddCapacity_apply]
  simp [Set.univ_nonempty.ne_empty]

private lemma nonaddCapacity_not_additive :
    nonaddCapacity ({0} ∪ {1}) ≠ nonaddCapacity {0} + nonaddCapacity {1} := by
  classical
  have h01 : (({0} : Set (Fin 3)) ∪ {1}) ≠ ∅ := Set.nonempty_iff_ne_empty.mp ⟨0, Or.inl rfl⟩
  rw [nonaddCapacity_apply, nonaddCapacity_apply, nonaddCapacity_apply]
  simp only [Set.singleton_ne_empty, h01, ↓reduceIte]
  norm_num

/-- Joint intended-domain non-vacuity witness: on `Fin 3` with a genuinely non-additive capacity
$\mu$ ($\mu(\{0\} \cup \{1\}) = 1 \neq 2 = \mu(\{0\}) + \mu(\{1\})$), $\mathcal{H} =
\mathcal{H}_{\text{chain}}$, $\mathcal{R} = \mathcal{R}^+$, $\mathrm{L} = \mathrm{L}_4(\cdot)$,
and $\mathscr{A} = \widehat{\mathscr{A}} = \mathscr{A}^{\sup}$, the Choquet–Sugeno-like operator
simultaneously satisfies zero-preservation, monotonicity, positive homogeneity, subadditivity,
convexity, and idempotency. -/
theorem exists_nonadditive_choquetSugenoOp_all_properties :
    ∃ (μ : MonotoneMeasure (Fin 3)),
      μ.IsCapacity ∧
      μ ({0} ∪ {1}) ≠ μ {0} + μ {1} ∧
      (let op := choquetSugenoOp (decompChain (Fin 3)) (relPlus (Fin 3)) (kernelL4 (· * ·))
        (supFamily (Fin 3)) (supFamily (Fin 3)) μ μ.toSignedSetFun
       op 0 = 0 ∧
       (∀ ⦃f g : NonnegBddMeasFun (Fin 3)⦄, f ≤ g → op f ≤ op g) ∧
       (∀ (α : ℝ) (hα : 0 ≤ α) (f : NonnegBddMeasFun (Fin 3)), op (f.smul α hα) = α * op f) ∧
       (∀ f g : NonnegBddMeasFun (Fin 3), op (f + g) ≤ op f + op g) ∧
       (∀ (lam : ℝ) (h0 : 0 < lam) (h1 : lam < 1) (f g : NonnegBddMeasFun (Fin 3)),
         op (NonnegBddMeasFun.convexComb lam h0.le h1.le f g) ≤
           lam * op f + (1 - lam) * op g) ∧
       (∀ (b : ℝ) (hb : 0 ≤ b), op (NonnegBddMeasFun.const b hb) = b)) := by
  have hL_zero : ∀ ⦃z w : ℝ⦄, 0 ≤ z → kernelL4 (· * ·) 0 0 z w = 0 :=
    fun _ _ _ ↦ kernelL4_zero (fun _ _ ↦ zero_mul _) _ _
  have hL_mono : ∀ ⦃x₁ x₂ y₁ y₂ z w : ℝ⦄, 0 ≤ x₁ → x₁ ≤ x₂ → 0 ≤ y₁ → y₁ ≤ y₂ → 0 ≤ z →
      kernelL4 (· * ·) x₁ y₁ z w ≤ kernelL4 (· * ·) x₂ y₂ z w := by
    intro x₁ x₂ y₁ y₂ z w hx₁ hx _ _ _
    exact kernelL4_mono (op := (· * ·))
      (fun _ _ _ _ hle hb ↦ mul_le_mul_of_nonneg_right hle hb) hx₁ hx
  have hL_smul : ∀ ⦃α x y z w : ℝ⦄, 0 ≤ α → 0 ≤ x → 0 ≤ y → 0 ≤ z →
      kernelL4 (· * ·) (α * x) (α * y) z w = α * kernelL4 (· * ·) x y z w := by
    intro α x y z w hα hx _ _
    exact kernelL4_smul (op := (· * ·)) (fun _ _ _ _ _ _ ↦ mul_assoc _ _ _) hα hx
  have hL_sub : ∀ ⦃x y a b z w : ℝ⦄, 0 ≤ x → 0 ≤ y → 0 ≤ a → 0 ≤ b → 0 ≤ z →
      kernelL4 (· * ·) (x + a) (y + b) z w ≤
        kernelL4 (· * ·) x y z w + kernelL4 (· * ·) a b z w := by
    intro x y a b z w hx _ ha _ _
    exact kernelL4_subadd (op := (· * ·)) (fun _ _ _ _ _ _ ↦ (add_mul _ _ _).le) hx ha
  have hL_conv : ∀ ⦃lam x y a b z w : ℝ⦄, 0 < lam → lam < 1 →
      0 ≤ x → 0 ≤ y → 0 ≤ a → 0 ≤ b → 0 ≤ z →
      kernelL4 (· * ·) (lam * x + (1 - lam) * a) (lam * y + (1 - lam) * b) z w ≤
        lam * kernelL4 (· * ·) x y z w + (1 - lam) * kernelL4 (· * ·) a b z w := by
    intro lam x y a b z w h0 h1 hx _ ha _ _
    exact kernelL4_convex (op := (· * ·)) (fun _ _ _ _ _ _ _ _ _ ↦ by linarith)
      h0 h1 hx ha
  refine ⟨nonaddCapacity, isCapacity_nonaddCapacity, nonaddCapacity_not_additive,
    choquetSugenoOp_zero (decompChain (Fin 3)) (relPlus (Fin 3)) hL_zero
      (supFamily (Fin 3)) (supFamily (Fin 3)) nonaddCapacity nonaddCapacity.toSignedSetFun,
    fun _ _ hfg ↦ choquetSugenoOp_mono_of_finite (decompChain (Fin 3)) (relPlus (Fin 3)) hL_mono
      (supFamily (Fin 3)) (supFamily (Fin 3)) nonaddCapacity nonaddCapacity.toSignedSetFun hfg,
    fun α hα f ↦ choquetSugenoOp_smul_of_finite (decompChain (Fin 3)) (relPlus (Fin 3))
      (isHomogeneous_supFamily (Fin 3)) (isHomogeneous_supFamily (Fin 3)) hL_smul
      nonaddCapacity nonaddCapacity.toSignedSetFun α hα f,
    fun f g ↦ choquetSugenoOp_add_le_of_finite (decompChain (Fin 3)) (relPlus (Fin 3))
      (isSubadditive_supFamily (Fin 3)) (isSubadditive_supFamily (Fin 3)) hL_mono hL_sub
      nonaddCapacity nonaddCapacity.toSignedSetFun f g,
    fun lam h0 h1 f g ↦ choquetSugenoOp_convexComb_le_of_finite (decompChain (Fin 3))
      (relPlus (Fin 3)) (isConvex_supFamily (Fin 3)) (isConvex_supFamily (Fin 3)) hL_mono hL_conv
      nonaddCapacity nonaddCapacity.toSignedSetFun h0 h1 f g,
    fun b hb ↦ choquetSugenoOp_kernelL4_relPlus_mul_const (isIdempotent_supFamily (Fin 3))
      isCapacity_nonaddCapacity b hb⟩

end NonVacuity

end Papers.arxiv_2102_00064
