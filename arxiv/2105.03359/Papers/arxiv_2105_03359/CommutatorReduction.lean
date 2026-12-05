module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ronald Ismael Quispe Urure, Tatiana
   Aparecida Gouveia, "Superidentities for the algebras $UT_2$ and $UT_3$ on a finite field",
   arXiv:2105.03359 (v1), https://arxiv.org/abs/2105.03359. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_03359.Defs
public import Papers.arxiv_2105_03359.Straightening

/-!
# Commutator Reduction Modulo the $T_2$-Ideal $M$

This module formalizes the auxiliary $T_2$-ideal
$M = \langle w_1 z_1, w_1 w_2 \mid w_i \in \Omega_i \rangle_{T_2}$ and the commutator reduction
lemmas for $UT_3$ over a finite field `F` of cardinality $q$, under standard Lean axioms:

1. **The $T_2$-ideal `idealM F` and $\Omega_i$-product membership**:
   `idealMGen`, `idealM`, `isT2Ideal_idealM`, `rename_superVar_mem_idealM`, membership of
   `lieBracket u v * z` and `frobDiff F u * z` in `idealM F` for even `u, v` and odd `z`,
   membership of pairwise products of even brackets and Frobenius differences in `idealM F`, and
   consequences for `embedY F` applied to variable commutators and ordered $q$-commutators.
2. **Degree-1-in-$Z$ iterated commutators and single-$Z$ commutator straightening modulo $M$**:
   `zYIterComm`, `zYIterComm_mem_freeSuperGrading_one`, multihomogeneous $Z$-degree preservation
   for `varCommutator` and `orderedCommProdSpan`, `varCommutator_zDeg_one_mod_idealM`, and
   `isVarCommutator_zDeg_one_mod_idealM`.

## Main declarations

- `Papers.arxiv_2105_03359.idealMGen`, `Papers.arxiv_2105_03359.idealM`,
  `Papers.arxiv_2105_03359.isT2Ideal_idealM`,
  `Papers.arxiv_2105_03359.rename_superVar_mem_idealM`
- `Papers.arxiv_2105_03359.lieBracket_mul_odd_mem_idealM`,
  `Papers.arxiv_2105_03359.frobDiff_mul_odd_mem_idealM`,
  `Papers.arxiv_2105_03359.IsVarCommutator.embedY_mul_mem_idealM`,
  `Papers.arxiv_2105_03359.IsVarCommutator.lieBracket_embedY_add_mul_mem_idealM`
- `Papers.arxiv_2105_03359.lieBracket_mul_lieBracket_mem_idealM`,
  `Papers.arxiv_2105_03359.lieBracket_mul_frobDiff_mem_idealM`,
  `Papers.arxiv_2105_03359.frobDiff_mul_lieBracket_mem_idealM`,
  `Papers.arxiv_2105_03359.frobDiff_mul_frobDiff_mem_idealM`,
  `Papers.arxiv_2105_03359.IsOrderedQCommutator.embedY_mul_embedY_mem_idealM`
- `Papers.arxiv_2105_03359.zYIterComm`,
  `Papers.arxiv_2105_03359.zYIterComm_mem_freeSuperGrading_one`,
  `Papers.arxiv_2105_03359.varCommutator_zDeg_one_mod_idealM`,
  `Papers.arxiv_2105_03359.isVarCommutator_zDeg_one_mod_idealM`

## Source correspondence

- Section 3 (`Superidentities of UT_3 with the grading (A^(0), A^(1))`, lines 432–455 of
  `artigoversaofinalarkiv.tex`): definition of $M$ (line 432) and Lemma 3.2
  `\label{lemma one variable}` (lines 434–455). (Lemma 3.3 is formalized in
  `Papers/arxiv_2105_03359/CommutatorReductionQ.lean`.)

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2105_03359

/-! ### 1. The $T_2$-ideal $M$ and $\Omega_i$-product membership -/

section IdealM

/-- Generator set $\{w_1 z_1, w_1 w_2 \mid w_i \in \Omega_i\}$ of the auxiliary $T_2$-ideal $M$ in
`NonUnitalFreeAlgebra F SuperVar`. -/
noncomputable def idealMGen (F : Type*) [Field F] [Fintype F] :
    Set (NonUnitalFreeAlgebra F SuperVar) :=
  {f | ∃ w₁ ∈ omegaSetSuper F 0, f = w₁ * NonUnitalFreeAlgebra.of (.z 0)} ∪
    {f | ∃ w₁ ∈ omegaSetSuper F 0, ∃ w₂ ∈ omegaSetSuper F 1, f = w₁ * w₂}

/-- Definitional formula for `idealMGen`. -/
theorem idealMGen_def (F : Type*) [Field F] [Fintype F] :
    idealMGen F =
      ({f | ∃ w₁ ∈ omegaSetSuper F 0, f = w₁ * NonUnitalFreeAlgebra.of (.z 0)} ∪
        {f | ∃ w₁ ∈ omegaSetSuper F 0, ∃ w₂ ∈ omegaSetSuper F 1, f = w₁ * w₂}) := rfl

/-- The $T_2$-ideal $M = \langle w_1 z_1, w_1 w_2 \mid w_i \in \Omega_i \rangle_{T_2}$ of
`NonUnitalFreeAlgebra F SuperVar`. -/
noncomputable def idealM (F : Type*) [Field F] [Fintype F] :
    Submodule F (NonUnitalFreeAlgebra F SuperVar) :=
  t2IdealSpan F (idealMGen F)

/-- Definitional formula for `idealM`. -/
theorem idealM_def (F : Type*) [Field F] [Fintype F] :
    idealM F = t2IdealSpan F (idealMGen F) := rfl

/-- `idealM F` is a $T_2$-ideal. -/
theorem isT2Ideal_idealM (F : Type*) [Field F] [Fintype F] :
    IsT2Ideal F (idealM F) :=
  isT2Ideal_t2IdealSpan F (idealMGen F)

/-- Any grade-preserving variable renaming on `SuperVar` maps `idealM F` into `idealM F`. -/
theorem rename_superVar_mem_idealM {F : Type*} [Field F] [Fintype F]
    (fy fz : ℕ → ℕ) {f : NonUnitalFreeAlgebra F SuperVar} (hf : f ∈ idealM F) :
    NonUnitalFreeAlgebra.rename
      (fun v : SuperVar ↦ match v with | .y i => .y (fy i) | .z j => .z (fz j)) f ∈ idealM F := by
  let g : SuperVar → SuperVar := fun v ↦ match v with | .y i => .y (fy i) | .z j => .z (fz j)
  let σ : SuperVar → NonUnitalFreeAlgebra F SuperVar := NonUnitalFreeAlgebra.of ∘ g
  have hσ : IsSuperValuation (freeSuperGrading F) σ :=
    ⟨fun i ↦ of_y_mem_freeSuperGrading_zero F (fy i),
      fun j ↦ of_z_mem_freeSuperGrading_one F (fz j)⟩
  have heq : NonUnitalFreeAlgebra.rename g = NonUnitalFreeAlgebra.eval σ := by
    ext v; simp [σ, g]
  change NonUnitalFreeAlgebra.rename g f ∈ idealM F
  rw [heq]
  exact (isT2Ideal_idealM F).2.2 _ (isSuperEndo_eval hσ) f hf

private theorem lieBracket_mem_idealM_left {F : Type*} [Field F] [Fintype F]
    {u : NonUnitalFreeAlgebra F SuperVar} (hu : u ∈ idealM F)
    (w : NonUnitalFreeAlgebra F SuperVar) :
    lieBracket u w ∈ idealM F := by
  rw [lieBracket_def]
  exact (idealM F).sub_mem ((isT2Ideal_idealM F).2.1 u hu w) ((isT2Ideal_idealM F).1 w u hu)

private theorem omega0_lie_mem (F : Type*) [Field F] [Fintype F] :
    lieBracket (NonUnitalFreeAlgebra.of (.y 0)) (NonUnitalFreeAlgebra.of (.y 1)) ∈
      omegaSetSuper F 0 :=
  ⟨lieBracket (NonUnitalFreeAlgebra.of 0) (NonUnitalFreeAlgebra.of 1),
    by rw [omegaSet_zero]; exact Set.mem_insert _ _, by simp⟩

private theorem omega0_frob_mem (F : Type*) [Field F] [Fintype F] :
    frobDiff F (NonUnitalFreeAlgebra.of (.y 1)) ∈ omegaSetSuper F 0 :=
  ⟨frobDiff F (NonUnitalFreeAlgebra.of 1),
    by rw [omegaSet_zero]; exact Set.mem_insert_of_mem _ (Set.mem_singleton _), by simp⟩

private theorem omega1_lie_mem (F : Type*) [Field F] [Fintype F] :
    lieBracket (NonUnitalFreeAlgebra.of (.y 2)) (NonUnitalFreeAlgebra.of (.y 3)) ∈
      omegaSetSuper F 1 :=
  ⟨lieBracket (NonUnitalFreeAlgebra.of 2) (NonUnitalFreeAlgebra.of 3),
    by rw [omegaSet_one]; exact Set.mem_insert _ _, by simp⟩

private theorem omega1_frob_mem (F : Type*) [Field F] [Fintype F] :
    frobDiff F (NonUnitalFreeAlgebra.of (.y 3)) ∈ omegaSetSuper F 1 :=
  ⟨frobDiff F (NonUnitalFreeAlgebra.of 3),
    by rw [omegaSet_one]; exact Set.mem_insert_of_mem _ (Set.mem_singleton _), by simp⟩

private noncomputable def fourEvenOneOddVal {F : Type*} [CommRing F]
    (u₀ u₁ u₂ u₃ z₀ : NonUnitalFreeAlgebra F SuperVar) :
    SuperVar → NonUnitalFreeAlgebra F SuperVar
  | .y 0 => u₀
  | .y 1 => u₁
  | .y 2 => u₂
  | .y 3 => u₃
  | .y (_ + 4) => 0
  | .z 0 => z₀
  | .z (_ + 1) => 0

private theorem isSuperValuation_fourEvenOneOddVal {F : Type*} [CommRing F]
    {u₀ u₁ u₂ u₃ z₀ : NonUnitalFreeAlgebra F SuperVar}
    (hu₀ : u₀ ∈ freeSuperGrading F 0) (hu₁ : u₁ ∈ freeSuperGrading F 0)
    (hu₂ : u₂ ∈ freeSuperGrading F 0) (hu₃ : u₃ ∈ freeSuperGrading F 0)
    (hz₀ : z₀ ∈ freeSuperGrading F 1) :
    IsSuperValuation (freeSuperGrading F) (fourEvenOneOddVal u₀ u₁ u₂ u₃ z₀) := by
  refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
  · rcases i with _ | _ | _ | _ | _
    · exact hu₀
    · exact hu₁
    · exact hu₂
    · exact hu₃
    · exact (freeSuperGrading F 0).zero_mem
  · rcases j with _ | _
    · exact hz₀
    · exact (freeSuperGrading F 1).zero_mem

/-- For any even elements `u, v ∈ freeSuperGrading F 0` and odd element `z ∈ freeSuperGrading F 1`,
the product `[u, v] * z` belongs to `idealM F`. -/
theorem lieBracket_mul_odd_mem_idealM {F : Type*} [Field F] [Fintype F]
    {u v z : NonUnitalFreeAlgebra F SuperVar}
    (hu : u ∈ freeSuperGrading F 0) (hv : v ∈ freeSuperGrading F 0)
    (hz : z ∈ freeSuperGrading F 1) :
    lieBracket u v * z ∈ idealM F := by
  let σ := fourEvenOneOddVal u v 0 0 z
  have hσ := isSuperValuation_fourEvenOneOddVal hu hv
    (freeSuperGrading F 0).zero_mem (freeSuperGrading F 0).zero_mem hz
  have hgen : lieBracket (NonUnitalFreeAlgebra.of (.y 0)) (NonUnitalFreeAlgebra.of (.y 1)) *
      NonUnitalFreeAlgebra.of (.z 0) ∈ idealM F :=
    subset_t2IdealSpan _ (Or.inl ⟨_, omega0_lie_mem F, rfl⟩)
  have himg := (isT2Ideal_idealM F).2.2 (NonUnitalFreeAlgebra.eval σ) (isSuperEndo_eval hσ) _ hgen
  simpa [σ, fourEvenOneOddVal] using himg

/-- For any even element `u ∈ freeSuperGrading F 0` and odd element `z ∈ freeSuperGrading F 1`,
the product `(u^q - u) * z` belongs to `idealM F`. -/
theorem frobDiff_mul_odd_mem_idealM {F : Type*} [Field F] [Fintype F]
    {u z : NonUnitalFreeAlgebra F SuperVar}
    (hu : u ∈ freeSuperGrading F 0) (hz : z ∈ freeSuperGrading F 1) :
    frobDiff F u * z ∈ idealM F := by
  let σ := fourEvenOneOddVal 0 u 0 0 z
  have hσ := isSuperValuation_fourEvenOneOddVal (freeSuperGrading F 0).zero_mem hu
    (freeSuperGrading F 0).zero_mem (freeSuperGrading F 0).zero_mem hz
  have hgen : frobDiff F (NonUnitalFreeAlgebra.of (.y 1)) *
      NonUnitalFreeAlgebra.of (.z 0) ∈ idealM F :=
    subset_t2IdealSpan _ (Or.inl ⟨_, omega0_frob_mem F, rfl⟩)
  have himg := (isT2Ideal_idealM F).2.2 (NonUnitalFreeAlgebra.eval σ) (isSuperEndo_eval hσ) _ hgen
  simpa [σ, fourEvenOneOddVal] using himg

/-- For any even elements `u₁, v₁, u₂, v₂ ∈ freeSuperGrading F 0`,
`[u₁, v₁] * [u₂, v₂] ∈ idealM F`. -/
theorem lieBracket_mul_lieBracket_mem_idealM {F : Type*} [Field F] [Fintype F]
    {u₁ v₁ u₂ v₂ : NonUnitalFreeAlgebra F SuperVar}
    (hu₁ : u₁ ∈ freeSuperGrading F 0) (hv₁ : v₁ ∈ freeSuperGrading F 0)
    (hu₂ : u₂ ∈ freeSuperGrading F 0) (hv₂ : v₂ ∈ freeSuperGrading F 0) :
    lieBracket u₁ v₁ * lieBracket u₂ v₂ ∈ idealM F := by
  let σ := fourEvenOneOddVal u₁ v₁ u₂ v₂ 0
  have hσ := isSuperValuation_fourEvenOneOddVal hu₁ hv₁ hu₂ hv₂ (freeSuperGrading F 1).zero_mem
  have hgen : lieBracket (NonUnitalFreeAlgebra.of (.y 0)) (NonUnitalFreeAlgebra.of (.y 1)) *
      lieBracket (NonUnitalFreeAlgebra.of (.y 2)) (NonUnitalFreeAlgebra.of (.y 3)) ∈ idealM F :=
    subset_t2IdealSpan _ (Or.inr ⟨_, omega0_lie_mem F, _, omega1_lie_mem F, rfl⟩)
  have himg := (isT2Ideal_idealM F).2.2 (NonUnitalFreeAlgebra.eval σ) (isSuperEndo_eval hσ) _ hgen
  simpa [σ, fourEvenOneOddVal] using himg

/-- For any even elements `u₁, v₁, u₂ ∈ freeSuperGrading F 0`,
`[u₁, v₁] * (u₂^q - u₂) ∈ idealM F`. -/
theorem lieBracket_mul_frobDiff_mem_idealM {F : Type*} [Field F] [Fintype F]
    {u₁ v₁ u₂ : NonUnitalFreeAlgebra F SuperVar}
    (hu₁ : u₁ ∈ freeSuperGrading F 0) (hv₁ : v₁ ∈ freeSuperGrading F 0)
    (hu₂ : u₂ ∈ freeSuperGrading F 0) :
    lieBracket u₁ v₁ * frobDiff F u₂ ∈ idealM F := by
  let σ := fourEvenOneOddVal u₁ v₁ 0 u₂ 0
  have hσ := isSuperValuation_fourEvenOneOddVal hu₁ hv₁ (freeSuperGrading F 0).zero_mem hu₂
    (freeSuperGrading F 1).zero_mem
  have hgen : lieBracket (NonUnitalFreeAlgebra.of (.y 0)) (NonUnitalFreeAlgebra.of (.y 1)) *
      frobDiff F (NonUnitalFreeAlgebra.of (.y 3)) ∈ idealM F :=
    subset_t2IdealSpan _ (Or.inr ⟨_, omega0_lie_mem F, _, omega1_frob_mem F, rfl⟩)
  have himg := (isT2Ideal_idealM F).2.2 (NonUnitalFreeAlgebra.eval σ) (isSuperEndo_eval hσ) _ hgen
  simpa [σ, fourEvenOneOddVal] using himg

/-- For any even elements `u₁, u₂, v₂ ∈ freeSuperGrading F 0`,
`(u₁^q - u₁) * [u₂, v₂] ∈ idealM F`. -/
theorem frobDiff_mul_lieBracket_mem_idealM {F : Type*} [Field F] [Fintype F]
    {u₁ u₂ v₂ : NonUnitalFreeAlgebra F SuperVar}
    (hu₁ : u₁ ∈ freeSuperGrading F 0) (hu₂ : u₂ ∈ freeSuperGrading F 0)
    (hv₂ : v₂ ∈ freeSuperGrading F 0) :
    frobDiff F u₁ * lieBracket u₂ v₂ ∈ idealM F := by
  let σ := fourEvenOneOddVal 0 u₁ u₂ v₂ 0
  have hσ := isSuperValuation_fourEvenOneOddVal (freeSuperGrading F 0).zero_mem hu₁ hu₂ hv₂
    (freeSuperGrading F 1).zero_mem
  have hgen : frobDiff F (NonUnitalFreeAlgebra.of (.y 1)) *
      lieBracket (NonUnitalFreeAlgebra.of (.y 2)) (NonUnitalFreeAlgebra.of (.y 3)) ∈ idealM F :=
    subset_t2IdealSpan _ (Or.inr ⟨_, omega0_frob_mem F, _, omega1_lie_mem F, rfl⟩)
  have himg := (isT2Ideal_idealM F).2.2 (NonUnitalFreeAlgebra.eval σ) (isSuperEndo_eval hσ) _ hgen
  simpa [σ, fourEvenOneOddVal] using himg

/-- For any even elements `u₁, u₂ ∈ freeSuperGrading F 0`,
`(u₁^q - u₁) * (u₂^q - u₂) ∈ idealM F`. -/
theorem frobDiff_mul_frobDiff_mem_idealM {F : Type*} [Field F] [Fintype F]
    {u₁ u₂ : NonUnitalFreeAlgebra F SuperVar}
    (hu₁ : u₁ ∈ freeSuperGrading F 0) (hu₂ : u₂ ∈ freeSuperGrading F 0) :
    frobDiff F u₁ * frobDiff F u₂ ∈ idealM F := by
  let σ := fourEvenOneOddVal 0 u₁ 0 u₂ 0
  have hσ := isSuperValuation_fourEvenOneOddVal (freeSuperGrading F 0).zero_mem hu₁
    (freeSuperGrading F 0).zero_mem hu₂ (freeSuperGrading F 1).zero_mem
  have hgen : frobDiff F (NonUnitalFreeAlgebra.of (.y 1)) *
      frobDiff F (NonUnitalFreeAlgebra.of (.y 3)) ∈ idealM F :=
    subset_t2IdealSpan _ (Or.inr ⟨_, omega0_frob_mem F, _, omega1_frob_mem F, rfl⟩)
  have himg := (isT2Ideal_idealM F).2.2 (NonUnitalFreeAlgebra.eval σ) (isSuperEndo_eval hσ) _ hgen
  simpa [σ, fourEvenOneOddVal] using himg

private theorem isVarCommutator_eq_lieBracket {R X : Type*} [CommRing R]
    {p : NonUnitalFreeAlgebra R X} (hp : IsVarCommutator R p) :
    ∃ a b : NonUnitalFreeAlgebra R X, p = lieBracket a b := by
  obtain ⟨l, hl, rfl⟩ := hp
  rcases hrev : l.reverse with _ | ⟨x, rev₀⟩
  · have : l = [] := List.reverse_eq_nil_iff.mp hrev
    simp [this] at hl
  · have hl_eq : l = rev₀.reverse ++ [x] := by simpa using congrArg List.reverse hrev
    have hne : rev₀.reverse ≠ [] := by
      intro h; simp [hl_eq, h] at hl
    exact ⟨varCommutator R rev₀.reverse, NonUnitalFreeAlgebra.of x, by
      rw [hl_eq, varCommutator_append_singleton R hne x, ← lieBracket_def]⟩

/-- For any commutator `p` of variables in $Y$ and any odd element `z ∈ freeSuperGrading F 1`,
`embedY F p * z ∈ idealM F`. -/
theorem IsVarCommutator.embedY_mul_mem_idealM {F : Type*} [Field F] [Fintype F]
    {p : NonUnitalFreeAlgebra F ℕ} (hp : IsVarCommutator F p)
    {z : NonUnitalFreeAlgebra F SuperVar} (hz : z ∈ freeSuperGrading F 1) :
    embedY F p * z ∈ idealM F := by
  obtain ⟨a, b, rfl⟩ := isVarCommutator_eq_lieBracket hp
  rw [map_lieBracket]
  exact lieBracket_mul_odd_mem_idealM (embedY_mem_freeSuperGrading_zero F a)
    (embedY_mem_freeSuperGrading_zero F b) hz

/-- Modulo `idealM F`, `[embedY F p, z] ≡ -z * embedY F p` for every commutator `p` of variables
in $Y$ and every `z ∈ freeSuperGrading F 1`. -/
theorem IsVarCommutator.lieBracket_embedY_add_mul_mem_idealM {F : Type*} [Field F] [Fintype F]
    {p : NonUnitalFreeAlgebra F ℕ} (hp : IsVarCommutator F p)
    {z : NonUnitalFreeAlgebra F SuperVar} (hz : z ∈ freeSuperGrading F 1) :
    lieBracket (embedY F p) z + z * embedY F p ∈ idealM F := by
  have heq : lieBracket (embedY F p) z + z * embedY F p = embedY F p * z := by
    rw [lieBracket_def, sub_add_cancel]
  rw [heq]
  exact hp.embedY_mul_mem_idealM hz

/-- Span version of `IsVarCommutator.embedY_mul_mem_idealM`: if `h` belongs to the `F`-span of
commutators of variables in $Y$ and `z ∈ freeSuperGrading F 1`, then `embedY F h * z ∈ idealM F`. -/
theorem embedY_mul_mem_idealM_of_mem_span_varCommutator {F : Type*} [Field F] [Fintype F]
    {h : NonUnitalFreeAlgebra F ℕ}
    (hh : h ∈ Submodule.span F {q : NonUnitalFreeAlgebra F ℕ | IsVarCommutator F q})
    {z : NonUnitalFreeAlgebra F SuperVar} (hz : z ∈ freeSuperGrading F 1) :
    embedY F h * z ∈ idealM F := by
  induction hh using Submodule.span_induction with
  | zero => simp
  | add a b _ _ iha ihb => rw [map_add, add_mul]; exact (idealM F).add_mem iha ihb
  | smul r a _ iha => rw [map_smul, smul_mul_assoc]; exact (idealM F).smul_mem r iha
  | mem p hp => exact hp.embedY_mul_mem_idealM hz

/-- Product of two embedded $Y$-commutators belongs to `idealM F`. -/
theorem IsVarCommutator.embedY_mul_embedY_mem_idealM {F : Type*} [Field F] [Fintype F]
    {p₁ p₂ : NonUnitalFreeAlgebra F ℕ} (hp₁ : IsVarCommutator F p₁)
    (hp₂ : IsVarCommutator F p₂) :
    embedY F p₁ * embedY F p₂ ∈ idealM F := by
  obtain ⟨a₁, b₁, rfl⟩ := isVarCommutator_eq_lieBracket hp₁
  obtain ⟨a₂, b₂, rfl⟩ := isVarCommutator_eq_lieBracket hp₂
  rw [map_lieBracket, map_lieBracket]
  exact lieBracket_mul_lieBracket_mem_idealM
    (embedY_mem_freeSuperGrading_zero F a₁) (embedY_mem_freeSuperGrading_zero F b₁)
    (embedY_mem_freeSuperGrading_zero F a₂) (embedY_mem_freeSuperGrading_zero F b₂)

private theorem iterCommutatorSeq_eq_or_lieBracket {A : Type*} [NonUnitalRing A]
    (u₀ : A) (ls : List (A × ℕ)) :
    ((ls.map Prod.snd).sum = 0 ∧ iterCommutatorSeq u₀ ls = u₀) ∨
      (∃ a b : A, iterCommutatorSeq u₀ ls = lieBracket a b) := by
  induction ls using List.reverseRecOn with
  | nil => exact Or.inl ⟨rfl, rfl⟩
  | append_singleton init p ih =>
    rw [iterCommutatorSeq_append, iterCommutatorSeq_cons, iterCommutatorSeq_nil]
    rcases p with ⟨v, _ | k⟩
    · simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons,
        List.sum_nil, add_zero, iterCommutator_zero]
      exact ih
    · exact Or.inr ⟨iterCommutator (iterCommutatorSeq u₀ init) v k, v, rfl⟩

private theorem isOrderedQCommutator_lieBracket_or_frobDiff {F : Type*} [Field F] [Fintype F]
    {p : NonUnitalFreeAlgebra F ℕ} (hp : IsOrderedQCommutator F p) :
    (∃ a b : NonUnitalFreeAlgebra F ℕ, p = lieBracket a b) ∨
      (∃ a : NonUnitalFreeAlgebra F ℕ, p = frobDiff F a) := by
  rcases hp with ⟨j₁, j₂, js, s₁, s₂, ss, _, _, _, _, _, _, hs₂, _, _, rfl⟩ |
      ⟨l₁, lt, _, _, _, rfl⟩
  · rw [qCommTypeI_def]
    rcases iterCommutatorSeq_eq_or_lieBracket (NonUnitalFreeAlgebra.of (R := F) j₁)
        ((NonUnitalFreeAlgebra.of j₂, s₂) :: (NonUnitalFreeAlgebra.of j₁, s₁ - 1) ::
          (js.zip ss).map fun q ↦ (NonUnitalFreeAlgebra.of q.1, q.2)) with ⟨hsum, _⟩ | hlie
    · simp only [List.map_cons, List.sum_cons] at hsum
      omega
    · exact Or.inl hlie
  · rw [qCommTypeII_def]
    rcases iterCommutatorSeq_eq_or_lieBracket (frobDiff F (NonUnitalFreeAlgebra.of l₁))
        (lt.map fun q ↦ (NonUnitalFreeAlgebra.of (R := F) q.1, q.2)) with ⟨_, heq⟩ | hlie
    · exact Or.inr ⟨NonUnitalFreeAlgebra.of l₁, heq⟩
    · exact Or.inl hlie

/-- For any ordered $q$-commutator `p` in $F\langle Y\rangle$ and any odd element
`z ∈ freeSuperGrading F 1`, `embedY F p * z ∈ idealM F`. -/
theorem IsOrderedQCommutator.embedY_mul_mem_idealM {F : Type*} [Field F] [Fintype F]
    {p : NonUnitalFreeAlgebra F ℕ} (hp : IsOrderedQCommutator F p)
    {z : NonUnitalFreeAlgebra F SuperVar} (hz : z ∈ freeSuperGrading F 1) :
    embedY F p * z ∈ idealM F := by
  rcases isOrderedQCommutator_lieBracket_or_frobDiff hp with ⟨a, b, rfl⟩ | ⟨a, rfl⟩
  · rw [map_lieBracket]
    exact lieBracket_mul_odd_mem_idealM (embedY_mem_freeSuperGrading_zero F a)
      (embedY_mem_freeSuperGrading_zero F b) hz
  · rw [map_frobDiff]
    exact frobDiff_mul_odd_mem_idealM (embedY_mem_freeSuperGrading_zero F a) hz

/-- For any two ordered $q$-commutators `p₁, p₂` in $F\langle Y\rangle$,
`embedY F p₁ * embedY F p₂ ∈ idealM F`. -/
theorem IsOrderedQCommutator.embedY_mul_embedY_mem_idealM {F : Type*} [Field F] [Fintype F]
    {p₁ p₂ : NonUnitalFreeAlgebra F ℕ} (hp₁ : IsOrderedQCommutator F p₁)
    (hp₂ : IsOrderedQCommutator F p₂) :
    embedY F p₁ * embedY F p₂ ∈ idealM F := by
  rcases isOrderedQCommutator_lieBracket_or_frobDiff hp₁ with ⟨a₁, b₁, rfl⟩ | ⟨a₁, rfl⟩ <;>
    rcases isOrderedQCommutator_lieBracket_or_frobDiff hp₂ with ⟨a₂, b₂, rfl⟩ | ⟨a₂, rfl⟩
  · rw [map_lieBracket, map_lieBracket]
    exact lieBracket_mul_lieBracket_mem_idealM
      (embedY_mem_freeSuperGrading_zero F a₁) (embedY_mem_freeSuperGrading_zero F b₁)
      (embedY_mem_freeSuperGrading_zero F a₂) (embedY_mem_freeSuperGrading_zero F b₂)
  · rw [map_lieBracket, map_frobDiff]
    exact lieBracket_mul_frobDiff_mem_idealM
      (embedY_mem_freeSuperGrading_zero F a₁) (embedY_mem_freeSuperGrading_zero F b₁)
      (embedY_mem_freeSuperGrading_zero F a₂)
  · rw [map_frobDiff, map_lieBracket]
    exact frobDiff_mul_lieBracket_mem_idealM
      (embedY_mem_freeSuperGrading_zero F a₁) (embedY_mem_freeSuperGrading_zero F a₂)
      (embedY_mem_freeSuperGrading_zero F b₂)
  · rw [map_frobDiff, map_frobDiff]
    exact frobDiff_mul_frobDiff_mem_idealM
      (embedY_mem_freeSuperGrading_zero F a₁) (embedY_mem_freeSuperGrading_zero F a₂)

end IdealM

/-! ### 2. Degree-1-in-$Z$ iterated commutators and single-$Z$ straightening modulo $M$ -/

section ZYIterCommAndSingleZ

private def hasWordPerm {R X : Type*} [CommRing R] (l : List X)
    (f : NonUnitalFreeAlgebra R X) : Prop :=
  ∀ w : FreeSemigroup X, f.coeff w ≠ 0 → w.toFreeMonoid.toList.Perm l

private theorem hasWordPerm_zero {R X : Type*} [CommRing R] (l : List X) :
    hasWordPerm (R := R) l 0 := fun w hw ↦ by simp at hw

private theorem hasWordPerm_congr {R X : Type*} [CommRing R] {l₁ l₂ : List X}
    (h : l₁.Perm l₂) {f : NonUnitalFreeAlgebra R X} (hf : hasWordPerm l₁ f) :
    hasWordPerm l₂ f := fun w hw ↦ (hf w hw).trans h

private theorem hasWordPerm_add {R X : Type*} [CommRing R] {l : List X}
    {f g : NonUnitalFreeAlgebra R X} (hf : hasWordPerm l f) (hg : hasWordPerm l g) :
    hasWordPerm l (f + g) := fun w hw ↦ by
  rw [MonoidAlgebra.coeff_add, Finsupp.add_apply] at hw
  by_cases hfw : f.coeff w = 0
  · rw [hfw, zero_add] at hw; exact hg w hw
  · exact hf w hfw

private theorem hasWordPerm_neg {R X : Type*} [CommRing R] {l : List X}
    {f : NonUnitalFreeAlgebra R X} (hf : hasWordPerm l f) :
    hasWordPerm l (-f) := fun w hw ↦ by
  rw [MonoidAlgebra.coeff_neg, Finsupp.neg_apply, neg_ne_zero] at hw
  exact hf w hw

private theorem hasWordPerm_sub {R X : Type*} [CommRing R] {l : List X}
    {f g : NonUnitalFreeAlgebra R X} (hf : hasWordPerm l f) (hg : hasWordPerm l g) :
    hasWordPerm l (f - g) := by
  rw [sub_eq_add_neg]; exact hasWordPerm_add hf (hasWordPerm_neg hg)

private theorem hasWordPerm_smul {R X : Type*} [CommRing R] {l : List X}
    (c : R) {f : NonUnitalFreeAlgebra R X} (hf : hasWordPerm l f) :
    hasWordPerm l (c • f) := fun w hw ↦ by
  rw [MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul] at hw
  exact hf w (right_ne_zero_of_mul hw)

private theorem eq_sum_support_single {R X : Type*} [CommRing R]
    (f : NonUnitalFreeAlgebra R X) :
    f = ∑ u ∈ f.coeff.support, MonoidAlgebra.single u (f.coeff u) := by
  ext w
  rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  by_cases hw : w ∈ f.coeff.support
  · rw [Finset.sum_eq_single w (fun u _ huw ↦ by simp [MonoidAlgebra.coeff_single, huw])
      (fun h ↦ absurd hw h)]
    simp
  · rw [Finset.sum_eq_zero (fun u hu ↦ by
      have huw : u ≠ w := fun h ↦ hw (h ▸ hu)
      simp [MonoidAlgebra.coeff_single, huw])]
    exact Finsupp.notMem_support_iff.mp hw

private theorem hasWordPerm_of {R X : Type*} [CommRing R] (x : X) :
    hasWordPerm [x] (NonUnitalFreeAlgebra.of (R := R) x) := fun w hw ↦ by
  classical
  rw [NonUnitalFreeAlgebra.of_def, MonoidAlgebra.coeff_single, Finsupp.single_apply] at hw
  by_cases hwx : FreeSemigroup.of x = w
  · subst hwx; simp [FreeSemigroup.toFreeMonoid_of]
  · simp [hwx] at hw

private theorem hasWordPerm_mul {R X : Type*} [CommRing R] {l₁ l₂ : List X}
    {f g : NonUnitalFreeAlgebra R X} (hf : hasWordPerm l₁ f) (hg : hasWordPerm l₂ g) :
    hasWordPerm (l₁ ++ l₂) (f * g) := fun w hw ↦ by
  classical
  have hprod : f * g = ∑ u ∈ f.coeff.support, ∑ v ∈ g.coeff.support,
      MonoidAlgebra.single (u * v) (f.coeff u * g.coeff v) := by
    conv_lhs => rw [eq_sum_support_single f, eq_sum_support_single g]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ ↦ MonoidAlgebra.single_mul_single u v _ _
  rw [hprod, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply] at hw
  obtain ⟨u, hu, hu_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
  rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply] at hu_ne
  obtain ⟨v, hv, hv_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu_ne
  rw [MonoidAlgebra.coeff_single, Finsupp.single_apply] at hv_ne
  by_cases huv : u * v = w
  · subst huv; rw [map_mul, FreeMonoid.toList_mul]
    exact (hf u (Finsupp.mem_support_iff.mp hu)).append (hg v (Finsupp.mem_support_iff.mp hv))
  · simp [huv] at hv_ne

private theorem hasWordPerm_lieBracket {R X : Type*} [CommRing R] {l₁ l₂ : List X}
    {f g : NonUnitalFreeAlgebra R X} (hf : hasWordPerm l₁ f) (hg : hasWordPerm l₂ g) :
    hasWordPerm (l₁ ++ l₂) (lieBracket f g) := by
  rw [lieBracket_def]
  exact hasWordPerm_sub (hasWordPerm_mul hf hg)
    (hasWordPerm_congr List.perm_append_comm (hasWordPerm_mul hg hf))

private theorem hasWordPerm_varCommutator {R X : Type*} [CommRing R] (l : List X) :
    hasWordPerm l (varCommutator R l) := by
  induction l using List.reverseRecOn with
  | nil => exact hasWordPerm_zero []
  | append_singleton init x ih =>
    cases init with
    | nil => simpa using hasWordPerm_of x
    | cons a as =>
      rw [varCommutator_append_singleton R (List.cons_ne_nil a as) x, ← lieBracket_def]
      exact hasWordPerm_lieBracket ih (hasWordPerm_of x)

/-- Every word with nonzero coefficient in `varCommutator R l` is a permutation of `l`. -/
theorem toList_perm_of_coeff_varCommutator_ne_zero {R X : Type*} [CommRing R]
    {l : List X} {w : FreeSemigroup X} (hw : (varCommutator R l).coeff w ≠ 0) :
    w.toFreeMonoid.toList.Perm l :=
  hasWordPerm_varCommutator l w hw

/-- Every word with nonzero coefficient in `varCommutator R l` has $Z$-degree equal to
`l.countP SuperVar.isZ`. -/
theorem zDegSemigroup_eq_of_coeff_varCommutator_ne_zero {R : Type*} [CommRing R]
    {l : List SuperVar} {w : FreeSemigroup SuperVar}
    (hw : (varCommutator R l).coeff w ≠ 0) :
    zDegSemigroup w = l.countP SuperVar.isZ :=
  (toList_perm_of_coeff_varCommutator_ne_zero hw).countP_eq SuperVar.isZ

private theorem hasWordPerm_neProd_varCommutator {R X : Type*} [CommRing R]
    (ls : List (List X)) :
    hasWordPerm ls.flatten (neProd (ls.map (varCommutator R))) := by
  induction ls with
  | nil => exact hasWordPerm_zero []
  | cons l₁ rest ih =>
    cases rest with
    | nil =>
      simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.map_cons,
        List.map_nil, neProd_singleton]
      exact hasWordPerm_varCommutator l₁
    | cons l₂ tl =>
      simp only [List.flatten_cons, List.map_cons, neProd_cons_cons]
      exact hasWordPerm_mul (hasWordPerm_varCommutator l₁) ih

private theorem hasWordPerm_of_mem_orderedCommProdSpan {R : Type*} [CommRing R]
    {X : Type*} [LinearOrder X] {l : List X} {g : NonUnitalFreeAlgebra R X}
    (hg : g ∈ orderedCommProdSpan R l) :
    hasWordPerm l g := by
  induction hg using Submodule.span_induction with
  | zero => exact hasWordPerm_zero l
  | add a b _ _ iha ihb => exact hasWordPerm_add iha ihb
  | smul r a _ iha => exact hasWordPerm_smul r iha
  | mem p hp =>
    obtain ⟨_, m, _, hm, ⟨ls, _, _, rfl, rfl⟩⟩ := hp
    exact hasWordPerm_congr hm (hasWordPerm_neProd_varCommutator ls)

/-- Every word with nonzero coefficient in an element of `orderedCommProdSpan R l` has $Z$-degree
equal to `l.countP SuperVar.isZ`. -/
theorem zDegSemigroup_eq_of_mem_orderedCommProdSpan {R : Type*} [CommRing R]
    {l : List SuperVar} {g : NonUnitalFreeAlgebra R SuperVar}
    (hg : g ∈ orderedCommProdSpan R l) {w : FreeSemigroup SuperVar} (hw : g.coeff w ≠ 0) :
    zDegSemigroup w = l.countP SuperVar.isZ :=
  (hasWordPerm_of_mem_orderedCommProdSpan hg w hw).countP_eq SuperVar.isZ

/-- `orderedCommProdSpan R l` is contained in the `R`-span of products `neProd cs` of at least two
ordered variable commutators. -/
theorem orderedCommProdSpan_le_span_neProd (R : Type*) [CommRing R]
    {X : Type*} [LinearOrder X] (l : List X) :
    orderedCommProdSpan R l ≤ Submodule.span R
      {q | ∃ cs : List (NonUnitalFreeAlgebra R X),
        2 ≤ cs.length ∧ (∀ c ∈ cs, IsOrderedVarCommutator R c) ∧ q = neProd cs} := by
  refine Submodule.span_mono ?_
  rintro _ ⟨k, _, hk, _, hprod⟩
  obtain ⟨cs, hlen, hcs, rfl⟩ := hprod.exists_neProd_ordered
  exact ⟨cs, hlen ▸ hk, hcs, rfl⟩

/-- Degree-1-in-$Z$ sequential iterated commutator
$[z_j, y_{j_1}^{(s_1)}, \ldots, y_{j_n}^{(s_n)}]$ in `NonUnitalFreeAlgebra F SuperVar`. -/
noncomputable def zYIterComm (F : Type*) [CommRing F] (j : ℕ) (ys : List (ℕ × ℕ)) :
    NonUnitalFreeAlgebra F SuperVar :=
  iterCommutatorSeq (NonUnitalFreeAlgebra.of (.z j))
    (ys.map fun p ↦ (NonUnitalFreeAlgebra.of (.y p.1), p.2))

/-- Definitional formula for `zYIterComm`. -/
theorem zYIterComm_def (F : Type*) [CommRing F] (j : ℕ) (ys : List (ℕ × ℕ)) :
    zYIterComm F j ys = iterCommutatorSeq (NonUnitalFreeAlgebra.of (.z j))
      (ys.map fun p ↦ (NonUnitalFreeAlgebra.of (.y p.1), p.2)) := rfl

@[simp, grind =]
theorem zYIterComm_nil (F : Type*) [CommRing F] (j : ℕ) :
    zYIterComm F j [] = NonUnitalFreeAlgebra.of (.z j) := rfl

@[simp]
theorem zYIterComm_append (F : Type*) [CommRing F] (j : ℕ) (ys₁ ys₂ : List (ℕ × ℕ)) :
    zYIterComm F j (ys₁ ++ ys₂) =
      iterCommutatorSeq (zYIterComm F j ys₁)
        (ys₂.map fun p ↦ (NonUnitalFreeAlgebra.of (.y p.1), p.2)) := by
  simp [zYIterComm_def]

/-- Appending a single `(i, r)` pair to `zYIterComm` applies `iterCommutator · (of (.y i)) r`. -/
theorem zYIterComm_snoc (F : Type*) [CommRing F] (j : ℕ) (ys : List (ℕ × ℕ)) (i r : ℕ) :
    zYIterComm F j (ys ++ [(i, r)]) =
      iterCommutator (zYIterComm F j ys) (NonUnitalFreeAlgebra.of (.y i)) r := by
  simp [zYIterComm_def]

/-- Dropping zero-multiplicity pairs from `ys` leaves `zYIterComm F j ys` unchanged. -/
theorem zYIterComm_filter_pos (F : Type*) [CommRing F] (j : ℕ) (ys : List (ℕ × ℕ)) :
    zYIterComm F j (ys.filter fun p ↦ decide (1 ≤ p.2)) = zYIterComm F j ys := by
  have haux : ∀ (u : NonUnitalFreeAlgebra F SuperVar) (l : List (ℕ × ℕ)),
      iterCommutatorSeq u
        ((l.filter fun p ↦ decide (1 ≤ p.2)).map fun p ↦ (NonUnitalFreeAlgebra.of (.y p.1), p.2)) =
      iterCommutatorSeq u (l.map fun p ↦ (NonUnitalFreeAlgebra.of (.y p.1), p.2)) := by
    intro u l
    induction l generalizing u with
    | nil => rfl
    | cons p tl ih =>
      rcases p with ⟨i, _ | r⟩
      · simp [ih u]
      · simp [ih]
  exact haux _ ys

/-- Every `zYIterComm F j ys` belongs to the odd graded component `freeSuperGrading F 1`. -/
theorem zYIterComm_mem_freeSuperGrading_one (F : Type*) [CommRing F] (j : ℕ)
    (ys : List (ℕ × ℕ)) :
    zYIterComm F j ys ∈ freeSuperGrading F 1 := by
  have hFG := isSuperGrading_freeSuperGrading F
  have haux : ∀ (u : NonUnitalFreeAlgebra F SuperVar), u ∈ freeSuperGrading F 1 →
      ∀ l : List (ℕ × ℕ),
        iterCommutatorSeq u (l.map fun p ↦ (NonUnitalFreeAlgebra.of (.y p.1), p.2)) ∈
          freeSuperGrading F 1 := by
    intro u hu l
    induction l generalizing u with
    | nil => exact hu
    | cons p tl ih =>
      simp only [List.map_cons, iterCommutatorSeq_cons]
      have hstep := hFG.iterCommutator_mem hu (of_y_mem_freeSuperGrading_zero F p.1) p.2
      rw [nsmul_zero, add_zero] at hstep
      exact ih _ hstep
  exact haux _ (of_z_mem_freeSuperGrading_one F j) ys

/-- Every word with nonzero coefficient in `zYIterComm F j ys` has $Z$-degree `1`. -/
theorem zDegSemigroup_eq_one_of_coeff_zYIterComm_ne_zero {F : Type*} [CommRing F]
    {j : ℕ} {ys : List (ℕ × ℕ)} {w : FreeSemigroup SuperVar}
    (hw : (zYIterComm F j ys).coeff w ≠ 0) :
    zDegSemigroup w = 1 := by
  have hexp : ∀ l : List (ℕ × ℕ),
      ∃ ks : List ℕ,
        zYIterComm F j l = varCommutator F (.z j :: ks.map SuperVar.y) := by
    intro l
    induction l using List.reverseRecOn with
    | nil => exact ⟨[], rfl⟩
    | append_singleton init p ih =>
      obtain ⟨ks₀, hks₀⟩ := ih
      rcases p with ⟨i, r⟩
      have hstep : ∀ s : ℕ,
          iterCommutator (varCommutator F (.z j :: ks₀.map SuperVar.y))
            (NonUnitalFreeAlgebra.of (.y i)) s =
          varCommutator F (.z j :: (ks₀ ++ List.replicate s i).map SuperVar.y) := by
        intro s
        induction s with
        | zero => simp
        | succ s ihs =>
          rw [iterCommutator_succ, ihs, lieBracket_def,
            ← varCommutator_append_singleton F (List.cons_ne_nil _ _) (SuperVar.y i)]
          congr 1
          simp [List.replicate_succ', List.append_assoc]
      exact ⟨ks₀ ++ List.replicate r i, by rw [zYIterComm_snoc, hks₀, hstep r]⟩
  obtain ⟨ks, hks⟩ := hexp ys
  rw [hks] at hw
  have hdeg := zDegSemigroup_eq_of_coeff_varCommutator_ne_zero hw
  have hcnt : (ks.map SuperVar.y).countP SuperVar.isZ = 0 := by
    induction ks with
    | nil => rfl
    | cons _ _ _ => simp
  rw [List.countP_cons, SuperVar.isZ_z] at hdeg
  simpa [hcnt] using hdeg

private noncomputable def atLeastOneOrdSpan (R : Type*) [CommRing R]
    (l : List SuperVar) : Submodule R (NonUnitalFreeAlgebra R SuperVar) :=
  orderedCommSpan R l ⊔ orderedCommProdSpan R l

private theorem orderedCommProdSpan_perm {R : Type*} [CommRing R]
    {l₁ l₂ : List SuperVar} (h : l₁.Perm l₂) :
    orderedCommProdSpan R l₁ = orderedCommProdSpan R l₂ :=
  le_antisymm
    (Submodule.span_mono fun _ ⟨k, m, hk, hm, hp⟩ ↦ ⟨k, m, hk, hm.trans h, hp⟩)
    (Submodule.span_mono fun _ ⟨k, m, hk, hm, hp⟩ ↦ ⟨k, m, hk, hm.trans h.symm, hp⟩)

private theorem atLeastOneOrdSpan_eq_span (R : Type*) [CommRing R] (l : List SuperVar) :
    atLeastOneOrdSpan R l = Submodule.span R
      {p | ∃ (k : ℕ) (m : List SuperVar), 1 ≤ k ∧ m.Perm l ∧ OrderedCommProdTerm R k m p} := by
  apply le_antisymm
  · refine sup_le ?_ ?_
    · refine Submodule.span_mono fun p hp ↦ ?_
      obtain ⟨l', hl', ho, rfl⟩ := hp
      exact ⟨1, l', le_rfl, hl', ⟨[l'], rfl, by simp [ho], by simp, rfl⟩⟩
    · refine Submodule.span_mono fun p hp ↦ ?_
      obtain ⟨k, m, hk, hm, hp⟩ := hp
      exact ⟨k, m, by omega, hm, hp⟩
  · refine Submodule.span_le.mpr fun p hp ↦ ?_
    obtain ⟨k, m, hk, hm, ⟨ls, rfl, hord, rfl, rfl⟩⟩ := hp
    rcases Nat.eq_or_lt_of_le hk with h1 | h2
    · rcases ls with _ | ⟨l₁, _ | _⟩
      · simp at h1
      · simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at hm
        exact Submodule.mem_sup_left
          (Submodule.subset_span ⟨l₁, hm, hord l₁ List.mem_cons_self, rfl⟩)
      · simp at h1
    · exact Submodule.mem_sup_right
        (Submodule.subset_span ⟨ls.length, ls.flatten, h2, hm, ⟨ls, rfl, hord, rfl, rfl⟩⟩)

private theorem mul_mem_orderedCommProdSpan_super {R : Type*} [CommRing R]
    {l₁ l₂ : List SuperVar} {u v : NonUnitalFreeAlgebra R SuperVar}
    (hu : u ∈ atLeastOneOrdSpan R l₁) (hv : v ∈ atLeastOneOrdSpan R l₂) :
    u * v ∈ orderedCommProdSpan R (l₁ ++ l₂) := by
  rw [atLeastOneOrdSpan_eq_span] at hu hv
  induction hu using Submodule.span_induction with
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add a b _ _ iha ihb => rw [add_mul]; exact add_mem iha ihb
  | smul r a _ iha => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r iha
  | mem a ha =>
    obtain ⟨k₁, _, hk₁, hm₁, ⟨ls₁, rfl, hord₁, rfl, rfl⟩⟩ := ha
    induction hv using Submodule.span_induction with
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add c d _ _ ihc ihd => rw [mul_add]; exact add_mem ihc ihd
    | smul r c _ ihc => rw [mul_smul_comm]; exact Submodule.smul_mem _ r ihc
    | mem b hb =>
      obtain ⟨k₂, _, hk₂, hm₂, ⟨ls₂, rfl, hord₂, rfl, rfl⟩⟩ := hb
      have hne₁ : ls₁.map (varCommutator R) ≠ [] := by
        intro h; rw [List.map_eq_nil_iff] at h; simp [h] at hk₁
      have hne₂ : ls₂.map (varCommutator R) ≠ [] := by
        intro h; rw [List.map_eq_nil_iff] at h; simp [h] at hk₂
      rw [← neProd_append_of_ne_nil hne₁ hne₂, ← List.map_append]
      refine Submodule.subset_span ⟨(ls₁ ++ ls₂).length, (ls₁ ++ ls₂).flatten,
        by simp; omega, by rw [List.flatten_append]; exact hm₁.append hm₂,
        ⟨ls₁ ++ ls₂, rfl, fun l hl ↦ ?_, rfl, rfl⟩⟩
      rcases List.mem_append.mp hl with hl₁ | hl₂
      · exact hord₁ l hl₁
      · exact hord₂ l hl₂

private theorem lieBracket_neProd_ordered_mem {R : Type*} [CommRing R]
    (ls : List (List SuperVar)) (v : SuperVar)
    (hls : 1 ≤ ls.length) (hord : ∀ l ∈ ls, IsOrderedVarList l) :
    lieBracket (neProd (ls.map (varCommutator R))) (NonUnitalFreeAlgebra.of v) ∈
      if 2 ≤ ls.length then orderedCommProdSpan R (ls.flatten ++ [v])
      else atLeastOneOrdSpan R (ls.flatten ++ [v]) := by
  induction ls with
  | nil => simp at hls
  | cons l₁ rest ih =>
    have hl₁_ord : IsOrderedVarList l₁ := hord l₁ List.mem_cons_self
    have hl₁_two : 2 ≤ l₁.length := hl₁_ord.two_le_length
    have hl₁_ne : l₁ ≠ [] := by intro h; simp [h] at hl₁_two
    have hl₁_v : lieBracket (varCommutator R l₁) (NonUnitalFreeAlgebra.of v) ∈
        atLeastOneOrdSpan R (l₁ ++ [v]) := by
      rw [lieBracket_def, ← varCommutator_append_singleton R hl₁_ne v]
      exact varCommutator_mem_ordered_sup_prod R (by simp; omega)
    cases rest with
    | nil =>
      simpa using hl₁_v
    | cons l₂ tail =>
      simp only [List.length_cons, Nat.le_add_left, ↓reduceIte, List.map_cons, neProd_cons_cons,
        lieBracket_mul_left, List.flatten_cons]
      have hl₁_mem : varCommutator R l₁ ∈ atLeastOneOrdSpan R l₁ :=
        Submodule.mem_sup_left (Submodule.subset_span ⟨l₁, List.Perm.refl _, hl₁_ord, rfl⟩)
      have hrest_ih := ih (by simp) (fun l hl ↦ hord l (List.mem_cons_of_mem _ hl))
      have hrest_at1 :
          lieBracket (neProd ((l₂ :: tail).map (varCommutator R))) (NonUnitalFreeAlgebra.of v) ∈
            atLeastOneOrdSpan R ((l₂ :: tail).flatten ++ [v]) := by
        split_ifs at hrest_ih with h2
        · exact Submodule.mem_sup_right hrest_ih
        · exact hrest_ih
      have hterm1 : varCommutator R l₁ *
          lieBracket (neProd ((l₂ :: tail).map (varCommutator R))) (NonUnitalFreeAlgebra.of v) ∈
          orderedCommProdSpan R ((l₁ ++ (l₂ :: tail).flatten) ++ [v]) := by
        simpa [List.append_assoc] using mul_mem_orderedCommProdSpan_super hl₁_mem hrest_at1
      have hrest_prod : neProd ((l₂ :: tail).map (varCommutator R)) ∈
          atLeastOneOrdSpan R (l₂ :: tail).flatten := by
        rw [atLeastOneOrdSpan_eq_span]
        exact Submodule.subset_span ⟨(l₂ :: tail).length, (l₂ :: tail).flatten, by simp,
          List.Perm.refl _, ⟨l₂ :: tail, rfl,
            fun l hl ↦ hord l (List.mem_cons_of_mem _ hl), rfl, rfl⟩⟩
      have hterm2 := mul_mem_orderedCommProdSpan_super hl₁_v hrest_prod
      have hperm :
          ((l₁ ++ [v]) ++ (l₂ :: tail).flatten).Perm ((l₁ ++ (l₂ :: tail).flatten) ++ [v]) := by
        rw [List.append_assoc, List.append_assoc]
        exact List.Perm.refl l₁ |>.append (List.perm_append_singleton v _).symm
      rw [orderedCommProdSpan_perm hperm] at hterm2
      exact add_mem hterm1 hterm2

private theorem lieBracket_of_mem_orderedCommProdSpan {R : Type*} [CommRing R]
    {l₀ : List SuperVar} {g : NonUnitalFreeAlgebra R SuperVar}
    (hg : g ∈ orderedCommProdSpan R l₀) (v : SuperVar) :
    lieBracket g (NonUnitalFreeAlgebra.of v) ∈ orderedCommProdSpan R (l₀ ++ [v]) := by
  induction hg using Submodule.span_induction with
  | zero => simp
  | add a b _ _ iha ihb => rw [lieBracket_add_left]; exact add_mem iha ihb
  | smul r a _ iha => rw [lieBracket_smul_left]; exact Submodule.smul_mem _ r iha
  | mem p hp =>
    obtain ⟨k, m, hk, hm, ⟨ls, rfl, hord, rfl, rfl⟩⟩ := hp
    have hres := lieBracket_neProd_ordered_mem (R := R) ls v (by omega) hord
    simp only [hk, ↓reduceIte] at hres
    rwa [orderedCommProdSpan_perm (hm.append_right [v])] at hres

private noncomputable def multihomogYCommSpan (R : Type*) [CommRing R]
    (ks : List ℕ) : Submodule R (NonUnitalFreeAlgebra R ℕ) :=
  Submodule.span R {q | ∃ m : List ℕ, m.Perm ks ∧ 2 ≤ m.length ∧ q = varCommutator R m}

private theorem multihomogYCommSpan_perm {R : Type*} [CommRing R]
    {ks₁ ks₂ : List ℕ} (h : ks₁.Perm ks₂) :
    multihomogYCommSpan R ks₁ = multihomogYCommSpan R ks₂ :=
  le_antisymm
    (Submodule.span_mono fun _ ⟨m, hm, hl, he⟩ ↦ ⟨m, hm.trans h, hl, he⟩)
    (Submodule.span_mono fun _ ⟨m, hm, hl, he⟩ ↦ ⟨m, hm.trans h.symm, hl, he⟩)

private theorem multihomogYCommSpan_le_varCommSpan {R : Type*} [CommRing R] (ks : List ℕ) :
    multihomogYCommSpan R ks ≤
      Submodule.span R {q : NonUnitalFreeAlgebra R ℕ | IsVarCommutator R q} :=
  Submodule.span_mono fun _ ⟨m, _, hl, he⟩ ↦ ⟨m, hl, he⟩

private theorem lieBracket_z_mul_embedY_step {R : Type*} [CommRing R]
    (j c : ℕ) {ks : List ℕ} {h : NonUnitalFreeAlgebra R ℕ}
    (hh : h ∈ multihomogYCommSpan R ks) :
    ∃ (h' : NonUnitalFreeAlgebra R ℕ) (g' : NonUnitalFreeAlgebra R SuperVar),
      h' ∈ multihomogYCommSpan R (ks ++ [c]) ∧
      g' ∈ orderedCommProdSpan R ((.z j :: ks.map SuperVar.y) ++ [.y c]) ∧
      lieBracket (NonUnitalFreeAlgebra.of (.z j) * embedY R h) (NonUnitalFreeAlgebra.of (.y c)) =
        NonUnitalFreeAlgebra.of (.z j) * embedY R h' + g' := by
  induction hh using Submodule.span_induction with
  | zero => exact ⟨0, 0, Submodule.zero_mem _, Submodule.zero_mem _, by simp⟩
  | add a b _ _ iha ihb =>
    obtain ⟨ha', ga', hha', hga', eq_a⟩ := iha
    obtain ⟨hb', gb', hhb', hgb', eq_b⟩ := ihb
    refine ⟨ha' + hb', ga' + gb', add_mem hha' hhb', add_mem hga' hgb', ?_⟩
    rw [map_add, mul_add, lieBracket_add_left, eq_a, eq_b, map_add, mul_add]
    abel
  | smul r a _ iha =>
    obtain ⟨ha', ga', hha', hga', eq_a⟩ := iha
    refine ⟨r • ha', r • ga', Submodule.smul_mem _ r hha', Submodule.smul_mem _ r hga', ?_⟩
    rw [map_smul, mul_smul_comm, lieBracket_smul_left, eq_a, smul_add, map_smul, mul_smul_comm]
  | mem q hq =>
    obtain ⟨m, hm_perm, hm_len, rfl⟩ := hq
    have hm_ne : m ≠ [] := by intro h; simp [h] at hm_len
    refine ⟨varCommutator R (m ++ [c]),
      lieBracket (NonUnitalFreeAlgebra.of (.z j)) (NonUnitalFreeAlgebra.of (.y c)) *
        embedY R (varCommutator R m),
      Submodule.subset_span ⟨m ++ [c], hm_perm.append_right [c], by simp; omega, rfl⟩,
      ?_, ?_⟩
    · have hzy : lieBracket (NonUnitalFreeAlgebra.of (R := R) (.z j))
          (NonUnitalFreeAlgebra.of (.y c)) ∈
          atLeastOneOrdSpan R [SuperVar.z j, SuperVar.y c] := by
        have hord : IsOrderedVarList [SuperVar.z j, SuperVar.y c] :=
          ⟨SuperVar.y_lt_z c j, List.pairwise_singleton _ _⟩
        exact Submodule.mem_sup_left (Submodule.subset_span ⟨[SuperVar.z j, SuperVar.y c],
          List.Perm.refl _, hord, by simp [varCommutator_pair, lieBracket_def]⟩)
      have hmy : embedY R (varCommutator R m) ∈ atLeastOneOrdSpan R (m.map SuperVar.y) := by
        rw [embedY_def, rename_varCommutator]
        exact varCommutator_mem_ordered_sup_prod R (by simp; omega)
      have hprod := mul_mem_orderedCommProdSpan_super hzy hmy
      have hperm : ([SuperVar.z j, SuperVar.y c] ++ m.map SuperVar.y).Perm
          ((SuperVar.z j :: m.map SuperVar.y) ++ [SuperVar.y c]) := by
        change (SuperVar.z j :: SuperVar.y c :: m.map SuperVar.y).Perm
          (SuperVar.z j :: (m.map SuperVar.y ++ [SuperVar.y c]))
        exact List.Perm.cons (.z j)
          (List.perm_append_singleton (SuperVar.y c) (m.map SuperVar.y)).symm
      have hperm2 : ((SuperVar.z j :: m.map SuperVar.y) ++ [SuperVar.y c]).Perm
          ((SuperVar.z j :: ks.map SuperVar.y) ++ [SuperVar.y c]) :=
        (List.Perm.cons (SuperVar.z j) (hm_perm.map SuperVar.y)).append_right [SuperVar.y c]
      rwa [orderedCommProdSpan_perm (hperm.trans hperm2)] at hprod
    · rw [lieBracket_mul_left]
      congr 1
      have hbr : lieBracket (embedY R (varCommutator R m)) (NonUnitalFreeAlgebra.of (.y c)) =
          embedY R (varCommutator R (m ++ [c])) := by
        rw [varCommutator_append_singleton R hm_ne c, ← lieBracket_def, map_lieBracket, embedY_of]
      rw [hbr]

private def runEncodeNat : List ℕ → List (ℕ × ℕ)
  | [] => []
  | a :: l =>
    match runEncodeNat l with
    | [] => [(a, 1)]
    | (b, s) :: tl => if a = b then (a, s + 1) :: tl else (a, 1) :: (b, s) :: tl

private theorem runEncodeNat_ne_nil {l : List ℕ} (hl : l ≠ []) : runEncodeNat l ≠ [] := by
  cases l with
  | nil => contradiction
  | cons a tl =>
    simp only [runEncodeNat]
    cases runEncodeNat tl with
    | nil => simp
    | cons _ _ => dsimp only; split_ifs <;> simp

private theorem runEncodeNat_sortedLT {l : List ℕ} (hl : l.Pairwise (· ≤ ·)) :
    ((runEncodeNat l).map Prod.fst).SortedLT := by
  have hcons : ∀ {x : ℕ} {ys : List (ℕ × ℕ)},
      (ys.map Prod.fst).SortedLT → (∀ p ∈ ys, x < p.1) →
      (((x, 1) :: ys).map Prod.fst).SortedLT := fun {x ys} hsort hlt ↦ by
    rw [List.sortedLT_iff_pairwise] at hsort ⊢
    rw [List.map_cons, List.pairwise_cons]
    refine ⟨fun y hy ↦ ?_, hsort⟩
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy
    exact hlt p hp
  have hmem : ∀ (l : List ℕ) (p : ℕ × ℕ), p ∈ runEncodeNat l → p.1 ∈ l := by
    intro l p hp
    induction l generalizing p with
    | nil => simp [runEncodeNat] at hp
    | cons a tl ih =>
      simp only [runEncodeNat] at hp
      cases hrec : runEncodeNat tl with
      | nil =>
        rw [hrec] at hp
        rcases List.mem_singleton.mp hp with rfl
        exact List.mem_cons_self
      | cons hd rest =>
        rw [hrec] at hp
        dsimp only at hp
        split_ifs at hp with ha
        · rcases List.mem_cons.mp hp with rfl | hp'
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (ih p (hrec ▸ List.mem_cons_of_mem _ hp'))
        · rcases List.mem_cons.mp hp with rfl | hp'
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (ih p (hrec ▸ hp'))
  induction l with
  | nil => simp [runEncodeNat, List.sortedLT_iff_pairwise]
  | cons a tl ih =>
    rw [List.pairwise_cons] at hl
    have ih_sort := ih hl.2
    simp only [runEncodeNat]
    cases hrec : runEncodeNat tl with
    | nil => simp [List.sortedLT_iff_pairwise]
    | cons hd rest =>
      rw [hrec] at ih_sort
      dsimp only
      split_ifs with ha
      · rw [List.map_cons]
        simpa [ha] using ih_sort
      · refine hcons ih_sort fun p hp ↦ ?_
        have hpa : a ≤ p.1 := hl.1 p.1 (hmem tl p (hrec ▸ hp))
        rw [List.sortedLT_iff_pairwise, List.map_cons, List.pairwise_cons] at ih_sort
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact Nat.lt_of_le_of_ne hpa ha
        · have hhd_lt : hd.1 < p.1 := ih_sort.1 p.1 (List.mem_map.mpr ⟨p, hp', rfl⟩)
          have ha_hd : a ≤ hd.1 := hl.1 hd.1 (hmem tl hd (hrec ▸ List.mem_cons_self))
          exact Nat.lt_of_le_of_lt ha_hd hhd_lt

private theorem runEncodeNat_pos {l : List ℕ} :
    ∀ s ∈ (runEncodeNat l).map Prod.snd, 1 ≤ s := by
  intro s hs
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hs
  induction l generalizing p with
  | nil => simp [runEncodeNat] at hp
  | cons a tl ih =>
    simp only [runEncodeNat] at hp
    cases hrec : runEncodeNat tl with
    | nil =>
      rw [hrec] at hp
      rcases List.mem_singleton.mp hp with rfl
      omega
    | cons hd rest =>
      rw [hrec] at hp
      dsimp only at hp
      split_ifs at hp with ha
      · rcases List.mem_cons.mp hp with rfl | hp'
        · omega
        · exact ih p (hrec ▸ List.mem_cons_of_mem _ hp')
            (List.mem_map_of_mem (hrec ▸ List.mem_cons_of_mem _ hp'))
      · rcases List.mem_cons.mp hp with rfl | hp'
        · omega
        · exact ih p (hrec ▸ hp') (List.mem_map_of_mem (hrec ▸ hp'))

private theorem iterCommutatorSeq_runEncodeNat {R : Type*} [CommRing R]
    (u : NonUnitalFreeAlgebra R SuperVar) (l : List ℕ) :
    iterCommutatorSeq u
        ((runEncodeNat l).map fun p ↦ (NonUnitalFreeAlgebra.of (.y p.1), p.2)) =
      l.foldl (fun acc i ↦ lieBracket acc (NonUnitalFreeAlgebra.of (.y i))) u := by
  induction l generalizing u with
  | nil => rfl
  | cons a tl ih =>
    simp only [runEncodeNat, List.foldl_cons]
    cases hrec : runEncodeNat tl with
    | nil =>
      have hnil : tl = [] := by
        by_contra hne
        exact runEncodeNat_ne_nil hne hrec
      subst hnil
      simp
    | cons hd rest =>
      dsimp only
      by_cases ha : a = hd.1
      · have hite : (if a = hd.1 then (a, hd.2 + 1) :: rest else (a, 1) :: hd :: rest) =
            (a, hd.2 + 1) :: rest := by simp [ha]
        rw [hite, List.map_cons, iterCommutatorSeq_cons]
        have hstep : ∀ s : ℕ,
            iterCommutator u (NonUnitalFreeAlgebra.of (.y a)) (s + 1) =
              iterCommutator (lieBracket u (NonUnitalFreeAlgebra.of (.y a)))
                (NonUnitalFreeAlgebra.of (.y a)) s := by
          intro s
          induction s with
          | zero => rfl
          | succ s ihs => rw [iterCommutator_succ, ihs, ← iterCommutator_succ]
        rw [hstep hd.2]
        have ih_sub := ih (lieBracket u (NonUnitalFreeAlgebra.of (.y a)))
        rw [hrec, List.map_cons, iterCommutatorSeq_cons, ← ha] at ih_sub
        exact ih_sub
      · have hite : (if a = hd.1 then (a, hd.2 + 1) :: rest else (a, 1) :: hd :: rest) =
            (a, 1) :: hd :: rest := by simp [ha]
        rw [hite, List.map_cons, iterCommutatorSeq_cons, iterCommutator_one]
        have ih_sub := ih (lieBracket u (NonUnitalFreeAlgebra.of (.y a)))
        rw [hrec, List.map_cons, iterCommutatorSeq_cons] at ih_sub
        exact ih_sub

private theorem zYIterComm_runEncodeNat_perm {R : Type*} [CommRing R] (j : ℕ) (ys : List ℕ) :
    zYIterComm R j (runEncodeNat (ys.insertionSort (· ≤ ·))) =
      varCommutator R (.z j :: ((ys.insertionSort (· ≤ ·)).map SuperVar.y)) := by
  have hfold : ∀ (u : NonUnitalFreeAlgebra R SuperVar) (l : List ℕ),
      l.foldl (fun acc i ↦ lieBracket acc (NonUnitalFreeAlgebra.of (.y i))) u =
        (l.map SuperVar.y).foldl (fun acc v ↦ acc * NonUnitalFreeAlgebra.of v -
          NonUnitalFreeAlgebra.of v * acc) u := by
    intro u l
    induction l generalizing u with
    | nil => rfl
    | cons a tl ih =>
      simp only [List.map_cons, List.foldl_cons, lieBracket_def]
      exact ih _
  rw [zYIterComm_def, iterCommutatorSeq_runEncodeNat, hfold]
  rfl

private theorem foldl_lieBracket_sub {R : Type*} [CommRing R]
    (u₁ u₂ : NonUnitalFreeAlgebra R SuperVar) (t : List SuperVar) :
    t.foldl (fun acc v ↦ lieBracket acc (NonUnitalFreeAlgebra.of v)) u₁ -
      t.foldl (fun acc v ↦ lieBracket acc (NonUnitalFreeAlgebra.of v)) u₂ =
      t.foldl (fun acc v ↦ lieBracket acc (NonUnitalFreeAlgebra.of v)) (u₁ - u₂) := by
  induction t generalizing u₁ u₂ with
  | nil => rfl
  | cons v vs ih => simp [lieBracket_sub_left, ih]

private theorem foldl_lieBracket_add {R : Type*} [CommRing R]
    (u₁ u₂ : NonUnitalFreeAlgebra R SuperVar) (t : List SuperVar) :
    t.foldl (fun acc v ↦ lieBracket acc (NonUnitalFreeAlgebra.of v)) (u₁ + u₂) =
      t.foldl (fun acc v ↦ lieBracket acc (NonUnitalFreeAlgebra.of v)) u₁ +
        t.foldl (fun acc v ↦ lieBracket acc (NonUnitalFreeAlgebra.of v)) u₂ := by
  induction t generalizing u₁ u₂ with
  | nil => rfl
  | cons v vs ih => simp [lieBracket_add_left, ih]

private theorem foldl_lieBracket_mem_idealM {F : Type*} [Field F] [Fintype F]
    {u : NonUnitalFreeAlgebra F SuperVar} (hu : u ∈ idealM F) (t : List SuperVar) :
    t.foldl (fun acc v ↦ lieBracket acc (NonUnitalFreeAlgebra.of v)) u ∈ idealM F := by
  induction t generalizing u with
  | nil => exact hu
  | cons _ _ ih => exact ih (lieBracket_mem_idealM_left hu _)

private theorem foldl_lieBracket_mem_orderedCommProdSpan {R : Type*} [CommRing R]
    {l₀ : List SuperVar} {g : NonUnitalFreeAlgebra R SuperVar}
    (hg : g ∈ orderedCommProdSpan R l₀) (t : List SuperVar) :
    t.foldl (fun acc v ↦ lieBracket acc (NonUnitalFreeAlgebra.of v)) g ∈
      orderedCommProdSpan R (l₀ ++ t) := by
  induction t generalizing l₀ g with
  | nil => simpa using hg
  | cons v vs ih =>
    simp only [List.foldl_cons]
    simpa [List.append_assoc] using ih (lieBracket_of_mem_orderedCommProdSpan hg v)

private theorem foldl_lieBracket_z_mul_embedY {R : Type*} [CommRing R]
    (j : ℕ) (t : List ℕ) {ks₀ : List ℕ} {h₀ : NonUnitalFreeAlgebra R ℕ}
    (hh₀ : h₀ ∈ multihomogYCommSpan R ks₀) :
    ∃ (h' : NonUnitalFreeAlgebra R ℕ) (g' : NonUnitalFreeAlgebra R SuperVar),
      h' ∈ multihomogYCommSpan R (ks₀ ++ t) ∧
      g' ∈ orderedCommProdSpan R ((.z j :: ks₀.map SuperVar.y) ++ t.map SuperVar.y) ∧
      (t.map SuperVar.y).foldl (fun acc v ↦ lieBracket acc (NonUnitalFreeAlgebra.of v))
        (NonUnitalFreeAlgebra.of (.z j) * embedY R h₀) =
        NonUnitalFreeAlgebra.of (.z j) * embedY R h' + g' := by
  induction t generalizing ks₀ h₀ with
  | nil => exact ⟨h₀, 0, by simpa using hh₀, Submodule.zero_mem _, by simp⟩
  | cons c cs ih =>
    simp only [List.map_cons, List.foldl_cons]
    obtain ⟨h₁, g₁, hh₁, hg₁, heq₁⟩ := lieBracket_z_mul_embedY_step j c hh₀
    obtain ⟨h₂, g₂, hh₂, hg₂, heq₂⟩ := ih hh₁
    have hg₁' : (cs.map SuperVar.y).foldl
        (fun acc v ↦ lieBracket acc (NonUnitalFreeAlgebra.of v)) g₁ ∈
        orderedCommProdSpan R ((.z j :: ks₀.map SuperVar.y) ++ (c :: cs).map SuperVar.y) := by
      simpa [List.append_assoc] using
        foldl_lieBracket_mem_orderedCommProdSpan hg₁ (cs.map SuperVar.y)
    have hg₂' : g₂ ∈ orderedCommProdSpan R
        ((.z j :: ks₀.map SuperVar.y) ++ (c :: cs).map SuperVar.y) := by
      simpa [List.append_assoc] using hg₂
    refine ⟨h₂,
      (cs.map SuperVar.y).foldl (fun acc v ↦ lieBracket acc (NonUnitalFreeAlgebra.of v)) g₁ + g₂,
      by simpa [List.append_assoc] using hh₂, add_mem hg₁' hg₂', ?_⟩
    rw [heq₁, foldl_lieBracket_add, heq₂]; abel

private theorem varCommutator_append_foldl {R : Type*} [CommRing R]
    {l : List SuperVar} (hl : l ≠ []) (t : List SuperVar) :
    varCommutator R (l ++ t) =
      t.foldl (fun acc v ↦ lieBracket acc (NonUnitalFreeAlgebra.of v)) (varCommutator R l) := by
  cases l with
  | nil => contradiction
  | cons w ws => simp [varCommutator_def, lieBracket_def, List.foldl_append]

private theorem lieBracket_ordered_pair_mem_prod {R : Type*} [CommRing R]
    {l₀ : List SuperVar} (hl₀ : 2 ≤ l₀.length) (a b : SuperVar) :
    lieBracket (varCommutator R l₀) (varCommutator R [a, b]) ∈
      orderedCommProdSpan R (l₀ ++ [a, b]) := by
  have hord_case : ∀ {x y : SuperVar}, y < x →
      lieBracket (varCommutator R l₀) (varCommutator R [x, y]) ∈
        orderedCommProdSpan R (l₀ ++ [x, y]) := by
    intro x y hyx
    have hxy_ord : IsOrderedVarList [x, y] := ⟨hyx, List.pairwise_singleton _ _⟩
    obtain ⟨u₁, hu₁, u₂, hu₂, hu_eq⟩ := Submodule.mem_sup.mp
      (varCommutator_mem_ordered_sup_prod R hl₀)
    rw [← hu_eq, lieBracket_add_left]
    refine add_mem ?_ ?_
    · clear hu₂ hu_eq
      induction hu₁ using Submodule.span_induction with
      | zero => simp
      | add p q _ _ ihp ihq => rw [lieBracket_add_left]; exact add_mem ihp ihq
      | smul r p _ ihp => rw [lieBracket_smul_left]; exact Submodule.smul_mem _ r ihp
      | mem p hp =>
        obtain ⟨l', hl', ho, rfl⟩ := hp
        have hterm : DoubleCommLieTerm R (l' ++ [x, y])
            (varCommutator R l' * varCommutator R [x, y] -
              varCommutator R [x, y] * varCommutator R l') :=
          .base ho hxy_ord
        have hmem := hterm.mem_orderedCommProdSpan
        rw [orderedCommProdSpan_perm (hl'.append_right [x, y])] at hmem
        exact hmem
    · have hu₂_at1 : u₂ ∈ atLeastOneOrdSpan R l₀ := Submodule.mem_sup_right hu₂
      have hxy_at1 : varCommutator R [x, y] ∈ atLeastOneOrdSpan R [x, y] :=
        Submodule.mem_sup_left (Submodule.subset_span ⟨[x, y], List.Perm.refl _, hxy_ord, rfl⟩)
      have hp1 := mul_mem_orderedCommProdSpan_super hu₂_at1 hxy_at1
      have hp2 := mul_mem_orderedCommProdSpan_super hxy_at1 hu₂_at1
      rw [orderedCommProdSpan_perm List.perm_append_comm] at hp2
      exact sub_mem hp1 hp2
  rcases lt_trichotomy a b with hab | rfl | hba
  · have hswap : varCommutator R [a, b] = -varCommutator R [b, a] := by simp [varCommutator_pair]
    have hperm : (l₀ ++ [b, a]).Perm (l₀ ++ [a, b]) :=
      List.Perm.refl l₀ |>.append (List.Perm.swap a b [])
    rw [hswap, lieBracket_neg_right, ← orderedCommProdSpan_perm hperm]
    exact neg_mem (hord_case hab)
  · simp [varCommutator_pair]
  · exact hord_case hba

private theorem adj_swap_z_y_mod {F : Type*} [Field F] [Fintype F]
    (j : ℕ) (pfx : List ℕ) (a b : ℕ) (sfx : List ℕ) :
    ∃ (h : NonUnitalFreeAlgebra F ℕ) (g : NonUnitalFreeAlgebra F SuperVar),
      h ∈ Submodule.span F {q : NonUnitalFreeAlgebra F ℕ | IsVarCommutator F q} ∧
      g ∈ orderedCommProdSpan F (.z j :: (pfx ++ a :: b :: sfx).map SuperVar.y) ∧
      varCommutator F (.z j :: (pfx ++ a :: b :: sfx).map SuperVar.y) -
        varCommutator F (.z j :: (pfx ++ b :: a :: sfx).map SuperVar.y) -
        (NonUnitalFreeAlgebra.of (.z j) * embedY F h + g) ∈ idealM F := by
  let base := .z j :: pfx.map SuperVar.y
  have hbase : base ≠ [] := List.cons_ne_nil _ _
  have happ₁ : .z j :: (pfx ++ a :: b :: sfx).map SuperVar.y =
      base ++ (.y a :: .y b :: sfx.map SuperVar.y) := by simp [base]
  have happ₂ : .z j :: (pfx ++ b :: a :: sfx).map SuperVar.y =
      base ++ (.y b :: .y a :: sfx.map SuperVar.y) := by simp [base]
  rw [happ₁, happ₂, varCommutator_append_foldl hbase, varCommutator_append_foldl hbase]
  simp only [List.foldl_cons]
  rw [foldl_lieBracket_sub]
  have hjac :
      lieBracket (lieBracket (varCommutator F base) (NonUnitalFreeAlgebra.of (.y a)))
          (NonUnitalFreeAlgebra.of (.y b)) -
        lieBracket (lieBracket (varCommutator F base) (NonUnitalFreeAlgebra.of (.y b)))
          (NonUnitalFreeAlgebra.of (.y a)) =
        lieBracket (varCommutator F base) (varCommutator F [.y a, .y b]) := by
    rw [lieBracket_jacobi]
    simp [varCommutator_pair, lieBracket_def]
  rw [hjac]
  cases pfx with
  | nil =>
    simp only [base, List.map_nil]
    have hp_vc : IsVarCommutator F (varCommutator F [a, b]) := ⟨[a, b], by simp, rfl⟩
    have hp_span : varCommutator F [a, b] ∈ multihomogYCommSpan F [a, b] :=
      Submodule.subset_span ⟨[a, b], List.Perm.refl _, by simp, rfl⟩
    have hbase_eq :
        lieBracket (varCommutator F [.z j]) (varCommutator F [.y a, .y b]) -
          NonUnitalFreeAlgebra.of (.z j) * embedY F (varCommutator F [a, b]) ∈ idealM F := by
      have h1 : lieBracket (varCommutator F [.z j]) (varCommutator F [.y a, .y b]) =
          -lieBracket (embedY F (varCommutator F [a, b])) (NonUnitalFreeAlgebra.of (.z j)) := by
        rw [varCommutator_singleton, lieBracket_anticomm, embedY_def, rename_varCommutator]
        rfl
      rw [h1]
      have h2 := neg_mem (hp_vc.lieBracket_embedY_add_mul_mem_idealM
        (of_z_mem_freeSuperGrading_one F j))
      simpa [sub_eq_add_neg, add_comm] using h2
    have hfold_m := foldl_lieBracket_mem_idealM hbase_eq (sfx.map SuperVar.y)
    rw [← foldl_lieBracket_sub] at hfold_m
    obtain ⟨h', g', hh', hg', heq'⟩ := foldl_lieBracket_z_mul_embedY j sfx hp_span
    rw [heq'] at hfold_m
    have hg'_perm : g' ∈ orderedCommProdSpan F
        ((.z j :: [].map SuperVar.y) ++ (.y a :: .y b :: sfx.map SuperVar.y)) := by
      have hperm : ((.z j :: [a, b].map SuperVar.y) ++ sfx.map SuperVar.y).Perm
          ((.z j :: [].map SuperVar.y) ++ (.y a :: .y b :: sfx.map SuperVar.y)) := by
        simp [List.Perm.refl]
      rwa [orderedCommProdSpan_perm hperm] at hg'
    refine ⟨h', g', multihomogYCommSpan_le_varCommSpan _ hh', hg'_perm, hfold_m⟩
  | cons c cs =>
    have hbase_len : 2 ≤ base.length := by simp [base]
    have hprod := lieBracket_ordered_pair_mem_prod (R := F) hbase_len (.y a) (.y b)
    have hfold_g := foldl_lieBracket_mem_orderedCommProdSpan hprod (sfx.map SuperVar.y)
    have hperm : ((SuperVar.z j :: (c :: cs).map SuperVar.y ++
        [SuperVar.y a, SuperVar.y b]) ++ sfx.map SuperVar.y).Perm
        (base ++ (SuperVar.y a :: SuperVar.y b :: sfx.map SuperVar.y)) := by
      change (SuperVar.z j :: ((SuperVar.y c :: cs.map SuperVar.y ++
          [SuperVar.y a, SuperVar.y b]) ++ sfx.map SuperVar.y)).Perm
        (SuperVar.z j :: (SuperVar.y c :: cs.map SuperVar.y ++
          (SuperVar.y a :: SuperVar.y b :: sfx.map SuperVar.y)))
      simp [List.append_assoc, List.Perm.refl]
    rw [orderedCommProdSpan_perm hperm] at hfold_g
    refine ⟨0, _, Submodule.zero_mem _, hfold_g, ?_⟩
    simp

private theorem perm_z_y_mod {F : Type*} [Field F] [Fintype F] (j : ℕ)
    {xs₁ xs₂ : List ℕ} (hperm : xs₁.Perm xs₂) (pfx : List ℕ) :
    ∃ (h : NonUnitalFreeAlgebra F ℕ) (g : NonUnitalFreeAlgebra F SuperVar),
      h ∈ Submodule.span F {q : NonUnitalFreeAlgebra F ℕ | IsVarCommutator F q} ∧
      g ∈ orderedCommProdSpan F (.z j :: (pfx ++ xs₁).map SuperVar.y) ∧
      varCommutator F (.z j :: (pfx ++ xs₁).map SuperVar.y) -
        varCommutator F (.z j :: (pfx ++ xs₂).map SuperVar.y) -
        (NonUnitalFreeAlgebra.of (.z j) * embedY F h + g) ∈ idealM F := by
  induction hperm generalizing pfx with
  | nil => exact ⟨0, 0, Submodule.zero_mem _, Submodule.zero_mem _, by simp⟩
  | @cons x l₁ l₂ _ ih =>
    obtain ⟨h, g, hh, hg, hmem⟩ := ih (pfx ++ [x])
    have heq₁ : pfx ++ x :: l₁ = (pfx ++ [x]) ++ l₁ := by simp [List.append_assoc]
    have heq₂ : pfx ++ x :: l₂ = (pfx ++ [x]) ++ l₂ := by simp [List.append_assoc]
    rw [heq₁, heq₂]
    exact ⟨h, g, hh, hg, hmem⟩
  | @swap x y l =>
    exact adj_swap_z_y_mod j pfx y x l
  | @trans l₁ l₂ l₃ h₁ _ ih₁ ih₂ =>
    obtain ⟨h₁', g₁, hh₁, hg₁, hm₁⟩ := ih₁ pfx
    obtain ⟨h₂', g₂, hh₂, hg₂, hm₂⟩ := ih₂ pfx
    have hperm_l : (SuperVar.z j :: (pfx ++ l₂).map SuperVar.y).Perm
        (SuperVar.z j :: (pfx ++ l₁).map SuperVar.y) :=
      List.Perm.cons (.z j) (((List.Perm.refl pfx).append h₁.symm).map SuperVar.y)
    rw [orderedCommProdSpan_perm hperm_l] at hg₂
    refine ⟨h₁' + h₂', g₁ + g₂, add_mem hh₁ hh₂, add_mem hg₁ hg₂, ?_⟩
    have hsum := (idealM F).add_mem hm₁ hm₂
    have heq :
        (varCommutator F (.z j :: (pfx ++ l₁).map SuperVar.y) -
            varCommutator F (.z j :: (pfx ++ l₂).map SuperVar.y) -
            (NonUnitalFreeAlgebra.of (.z j) * embedY F h₁' + g₁)) +
          (varCommutator F (.z j :: (pfx ++ l₂).map SuperVar.y) -
            varCommutator F (.z j :: (pfx ++ l₃).map SuperVar.y) -
            (NonUnitalFreeAlgebra.of (.z j) * embedY F h₂' + g₂)) =
          varCommutator F (.z j :: (pfx ++ l₁).map SuperVar.y) -
            varCommutator F (.z j :: (pfx ++ l₃).map SuperVar.y) -
            (NonUnitalFreeAlgebra.of (.z j) * embedY F (h₁' + h₂') + (g₁ + g₂)) := by
      rw [map_add, mul_add]
      abel
    rwa [heq] at hsum

/-- Let $l$ be a list of variables in $Y \cup Z$ of length at least $2$ containing exactly one
occurrence of $Z$ (specifically $z_j$). Then modulo $M = \mathrm{idealM}\ F$, `varCommutator F l`
equals $\alpha [z_j, y_{j_1}^{(s_1)}, \ldots, y_{j_n}^{(s_n)}] + z_j h + g$, where
$\alpha \in \{0, 1, -1\}$, $j_1 < \cdots < j_n$, $s_i \ge 1$, $h$ is a linear combination of
commutators in $Y$, and $g$ is a linear combination of products of at least two ordered commutators
in $Y \cup Z$ with every nonzero word in $g$ having $Z$-degree `1`. -/
theorem varCommutator_zDeg_one_mod_idealM {F : Type*} [Field F] [Fintype F]
    {l : List SuperVar} (hl : 2 ≤ l.length) (j : ℕ)
    (hz : l.countP SuperVar.isZ = 1) (hj : SuperVar.z j ∈ l) :
    ∃ (α : F) (ys : List (ℕ × ℕ)) (h : NonUnitalFreeAlgebra F ℕ)
      (g : NonUnitalFreeAlgebra F SuperVar),
      α ∈ ({0, 1, -1} : Set F) ∧
      (ys.map Prod.fst).SortedLT ∧
      (∀ s ∈ ys.map Prod.snd, 1 ≤ s) ∧
      1 ≤ ys.length ∧
      h ∈ Submodule.span F {q : NonUnitalFreeAlgebra F ℕ | IsVarCommutator F q} ∧
      g ∈ Submodule.span F
        {q : NonUnitalFreeAlgebra F SuperVar |
          ∃ cs : List (NonUnitalFreeAlgebra F SuperVar),
            2 ≤ cs.length ∧ (∀ c ∈ cs, IsOrderedVarCommutator F c) ∧ q = neProd cs} ∧
      (∀ w : FreeSemigroup SuperVar, g.coeff w ≠ 0 → zDegSemigroup w = 1) ∧
      varCommutator F l -
          (α • zYIterComm F j ys + NonUnitalFreeAlgebra.of (.z j) * embedY F h + g) ∈
        idealM F := by
  have hz_eq : ∀ v ∈ l, v.isZ = true → v = .z j := by
    intro v hv hvis
    by_contra hne
    have hperm := List.perm_cons_erase hj
    have hv_in : v ∈ l.erase (.z j) := (List.mem_erase_of_ne hne).mpr hv
    have hcount_ge2 : 2 ≤ l.countP SuperVar.isZ := by
      rw [hperm.countP_eq SuperVar.isZ, List.countP_cons_of_pos (by simp)]
      have hpos : 0 < (l.erase (.z j)).countP SuperVar.isZ :=
        List.countP_pos_iff.mpr ⟨v, hv_in, hvis⟩
      omega
    omega
  have extract_y : ∀ m : List SuperVar, (∀ v ∈ m, v ∈ l) → SuperVar.z j ∉ m →
      ∃ ks : List ℕ, m = ks.map SuperVar.y := by
    intro m hm hnz
    induction m with
    | nil => exact ⟨[], rfl⟩
    | cons u us ih =>
      have hu_l := hm u List.mem_cons_self
      have hu_ne : u ≠ .z j := fun h ↦ hnz (h ▸ List.mem_cons_self)
      have hu_y : ∃ a : ℕ, u = .y a := by
        cases u with
        | y a => exact ⟨a, rfl⟩
        | z k => exact absurd (hz_eq (.z k) hu_l rfl) hu_ne
      obtain ⟨a, rfl⟩ := hu_y
      obtain ⟨ks, rfl⟩ := ih (fun v hv ↦ hm v (List.mem_cons_of_mem _ hv))
        (fun h ↦ hnz (List.mem_cons_of_mem _ h))
      exact ⟨a :: ks, rfl⟩
  have split_at_z : ∀ (m : List SuperVar), (∀ v ∈ m, v ∈ l) → SuperVar.z j ∈ m →
      m.countP SuperVar.isZ = 1 →
      ∃ pfx sfx : List ℕ, m = pfx.map SuperVar.y ++ [.z j] ++ sfx.map SuperVar.y := by
    intro m
    induction m with
    | nil => intro _ hm _; simp at hm
    | cons u us ih =>
      intro hm hzm hcnt
      cases u with
      | z k =>
        have hk : SuperVar.z k = .z j := hz_eq (.z k) (hm _ List.mem_cons_self) rfl
        injection hk with hk_eq
        subst hk_eq
        rw [List.countP_cons_of_pos (by simp)] at hcnt
        have hus_cnt : us.countP SuperVar.isZ = 0 := by omega
        have hnz : SuperVar.z k ∉ us := fun h ↦ by
          have hpos : 0 < us.countP SuperVar.isZ :=
            List.countP_pos_iff.mpr ⟨SuperVar.z k, h, SuperVar.isZ_z k⟩
          omega
        obtain ⟨sfx, rfl⟩ := extract_y us (fun v hv ↦ hm v (List.mem_cons_of_mem _ hv)) hnz
        exact ⟨[], sfx, by simp⟩
      | y a =>
        have hzm' : SuperVar.z j ∈ us := by
          rcases List.mem_cons.mp hzm with h | h
          · cases h
          · exact h
        rw [List.countP_cons_of_neg (by simp)] at hcnt
        obtain ⟨pfx, sfx, rfl⟩ := ih (fun v hv ↦ hm v (List.mem_cons_of_mem _ hv)) hzm' hcnt
        exact ⟨a :: pfx, sfx, by simp [List.append_assoc]⟩
  obtain ⟨pfx, sfx, hsplit⟩ := split_at_z l (fun _ h ↦ h) hj hz
  have hsort_case : ∀ (ks : List ℕ), 1 ≤ ks.length → l.Perm (.z j :: ks.map SuperVar.y) →
      ∃ (ys : List (ℕ × ℕ)) (h : NonUnitalFreeAlgebra F ℕ) (g : NonUnitalFreeAlgebra F SuperVar),
        (ys.map Prod.fst).SortedLT ∧ (∀ s ∈ ys.map Prod.snd, 1 ≤ s) ∧ 1 ≤ ys.length ∧
        h ∈ Submodule.span F {q : NonUnitalFreeAlgebra F ℕ | IsVarCommutator F q} ∧
        g ∈ Submodule.span F
          {q : NonUnitalFreeAlgebra F SuperVar |
            ∃ cs : List (NonUnitalFreeAlgebra F SuperVar),
              2 ≤ cs.length ∧ (∀ c ∈ cs, IsOrderedVarCommutator F c) ∧ q = neProd cs} ∧
        (∀ w : FreeSemigroup SuperVar, g.coeff w ≠ 0 → zDegSemigroup w = 1) ∧
        varCommutator F (.z j :: ks.map SuperVar.y) -
          (zYIterComm F j ys + NonUnitalFreeAlgebra.of (.z j) * embedY F h + g) ∈ idealM F := by
    intro ks hks_pos hl_perm
    have hperm_sort : ks.Perm (ks.insertionSort (· ≤ ·)) :=
      (List.perm_insertionSort (· ≤ ·) ks).symm
    obtain ⟨h, g, hh, hg, hmem⟩ := perm_z_y_mod (F := F) j hperm_sort []
    simp only [List.nil_append] at hg hmem
    have hsort_pw : (ks.insertionSort (· ≤ ·)).Pairwise (· ≤ ·) :=
      List.pairwise_insertionSort (· ≤ ·) ks
    let ys := runEncodeNat (ks.insertionSort (· ≤ ·))
    have hys_ne : ys ≠ [] := runEncodeNat_ne_nil fun hnil ↦ by
      have := hperm_sort.length_eq
      rw [hnil, List.length_nil] at this
      omega
    have hys_len : 1 ≤ ys.length := List.length_pos_of_ne_nil hys_ne
    have hzy_eq : varCommutator F (.z j :: (ks.insertionSort (· ≤ ·)).map SuperVar.y) =
        zYIterComm F j ys :=
      (zYIterComm_runEncodeNat_perm j ks).symm
    rw [hzy_eq] at hmem
    have hg_deg : ∀ w : FreeSemigroup SuperVar, g.coeff w ≠ 0 → zDegSemigroup w = 1 := by
      intro w hw
      have hd := zDegSemigroup_eq_of_mem_orderedCommProdSpan hg hw
      have hl_cnt : (.z j :: ks.map SuperVar.y).countP SuperVar.isZ = 1 := by
        rw [← hl_perm.countP_eq SuperVar.isZ]
        exact hz
      rwa [hl_cnt] at hd
    have hsub : varCommutator F (.z j :: ks.map SuperVar.y) -
        (zYIterComm F j ys + NonUnitalFreeAlgebra.of (.z j) * embedY F h + g) ∈ idealM F := by
      convert hmem using 1
      abel
    exact ⟨ys, h, g, runEncodeNat_sortedLT hsort_pw, runEncodeNat_pos, hys_len, hh,
      orderedCommProdSpan_le_span_neProd F _ hg, hg_deg, hsub⟩
  rcases pfx with _ | ⟨a, _ | ⟨b, pfx'⟩⟩
  · simp only [List.map_nil, List.nil_append, List.singleton_append] at hsplit
    have hks_pos : 1 ≤ sfx.length := by
      rw [hsplit] at hl
      simpa using hl
    obtain ⟨ys, h, g, hsort, hpos, hlen, hh, hg, hdeg, hmem⟩ :=
      hsort_case sfx hks_pos (by rw [hsplit])
    refine ⟨1, ys, h, g, Or.inr (Or.inl rfl), hsort, hpos, hlen, hh, hg, hdeg, ?_⟩
    simpa [hsplit, one_smul] using hmem
  · have hl_perm : l.Perm (.z j :: (a :: sfx).map SuperVar.y) := by
      rw [hsplit]
      change (SuperVar.y a :: SuperVar.z j :: sfx.map SuperVar.y).Perm
        (SuperVar.z j :: SuperVar.y a :: sfx.map SuperVar.y)
      exact List.Perm.swap (.z j) (.y a) (sfx.map SuperVar.y)
    obtain ⟨ys, h, g, hsort, hpos, hlen, hh, hg, hdeg, hmem⟩ :=
      hsort_case (a :: sfx) (by simp) hl_perm
    have hvar_eq : varCommutator F l = -varCommutator F (.z j :: (a :: sfx).map SuperVar.y) := by
      rw [hsplit]
      simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append]
      have h2 : varCommutator F [SuperVar.y a, SuperVar.z j] =
          -varCommutator F [SuperVar.z j, SuperVar.y a] := by
        simp [varCommutator_pair]
      rw [show (SuperVar.y a :: SuperVar.z j :: sfx.map SuperVar.y) =
          [SuperVar.y a, SuperVar.z j] ++ sfx.map SuperVar.y from rfl,
        show (SuperVar.z j :: SuperVar.y a :: sfx.map SuperVar.y) =
          [SuperVar.z j, SuperVar.y a] ++ sfx.map SuperVar.y from rfl,
        varCommutator_append_foldl (List.cons_ne_nil _ _),
        varCommutator_append_foldl (List.cons_ne_nil _ _), h2]
      have hfold_neg : ∀ (u : NonUnitalFreeAlgebra F SuperVar) (t : List SuperVar),
          t.foldl (fun acc v ↦ lieBracket acc (NonUnitalFreeAlgebra.of v)) (-u) =
            -(t.foldl (fun acc v ↦ lieBracket acc (NonUnitalFreeAlgebra.of v)) u) := by
        intro u t
        induction t generalizing u with
        | nil => rfl
        | cons v vs ih => simp [lieBracket_neg_left, ih]
      exact hfold_neg _ _
    refine ⟨-1, ys, -h, -g, Or.inr (Or.inr rfl), hsort, hpos, hlen,
      Submodule.neg_mem _ hh, Submodule.neg_mem _ hg, fun w hw ↦ by
        rw [MonoidAlgebra.coeff_neg, Finsupp.neg_apply, neg_ne_zero] at hw; exact hdeg w hw, ?_⟩
    have hneg := (idealM F).neg_mem hmem
    convert hneg using 1
    rw [hvar_eq, map_neg, mul_neg, neg_smul, one_smul]
    abel
  · have hpfx_len : 2 ≤ (a :: b :: pfx').length := by simp
    have hpfx_ne : (a :: b :: pfx').map SuperVar.y ≠ [] := by simp
    have hl_step1 : varCommutator F ((a :: b :: pfx').map SuperVar.y ++ [.z j]) =
        lieBracket (embedY F (varCommutator F (a :: b :: pfx')))
          (NonUnitalFreeAlgebra.of (.z j)) := by
      rw [varCommutator_append_singleton F hpfx_ne (.z j), ← lieBracket_def, embedY_def,
        rename_varCommutator]
    have hpfx_vc : IsVarCommutator F (varCommutator F (a :: b :: pfx')) := ⟨_, hpfx_len, rfl⟩
    have hpfx_span : varCommutator F (a :: b :: pfx') ∈
        multihomogYCommSpan F (a :: b :: pfx') :=
      Submodule.subset_span ⟨_, List.Perm.refl _, hpfx_len, rfl⟩
    have hneg_mod :
        lieBracket (embedY F (varCommutator F (a :: b :: pfx'))) (NonUnitalFreeAlgebra.of (.z j)) -
          NonUnitalFreeAlgebra.of (.z j) * embedY F (-varCommutator F (a :: b :: pfx')) ∈
          idealM F := by
      have h0 := hpfx_vc.lieBracket_embedY_add_mul_mem_idealM (of_z_mem_freeSuperGrading_one F j)
      simpa [map_neg, mul_neg, sub_eq_add_neg] using h0
    have hfold_m := foldl_lieBracket_mem_idealM hneg_mod (sfx.map SuperVar.y)
    rw [← foldl_lieBracket_sub] at hfold_m
    obtain ⟨h', g', hh', hg', heq'⟩ := foldl_lieBracket_z_mul_embedY j sfx
      (Submodule.neg_mem _ hpfx_span)
    rw [heq'] at hfold_m
    have hvar_l : varCommutator F l = (sfx.map SuperVar.y).foldl
        (fun acc v ↦ lieBracket acc (NonUnitalFreeAlgebra.of v))
        (lieBracket (embedY F (varCommutator F (a :: b :: pfx')))
          (NonUnitalFreeAlgebra.of (.z j))) := by
      rw [hsplit, varCommutator_append_foldl (by simp), hl_step1]
    rw [← hvar_l] at hfold_m
    have hg'_deg : ∀ w : FreeSemigroup SuperVar, g'.coeff w ≠ 0 → zDegSemigroup w = 1 := by
      intro w hw
      have hd := zDegSemigroup_eq_of_mem_orderedCommProdSpan hg' hw
      have hcnt : ((.z j :: (a :: b :: pfx').map SuperVar.y) ++ sfx.map SuperVar.y).countP
          SuperVar.isZ = 1 := by
        have hperm : ((SuperVar.z j :: (a :: b :: pfx').map SuperVar.y) ++
            sfx.map SuperVar.y).Perm l := by
          rw [hsplit]
          exact ((List.perm_append_singleton (SuperVar.z j) _).symm).append_right
            (sfx.map SuperVar.y)
        rw [hperm.countP_eq SuperVar.isZ, hz]
      rwa [hcnt] at hd
    refine ⟨0, [(0, 1)], h', g', Or.inl rfl, by simp [List.sortedLT_iff_pairwise],
      by simp, by simp, multihomogYCommSpan_le_varCommSpan _ hh',
      orderedCommProdSpan_le_span_neProd F _ hg', hg'_deg, ?_⟩
    simpa [zero_smul, zero_add] using hfold_m

/-- Wrapper for Lemma 3.2 accepting any `p` satisfying `IsVarCommutator F p` whose words all have
$Z$-degree `1` (containing a unique $Z$-variable `.z j`). -/
theorem isVarCommutator_zDeg_one_mod_idealM {F : Type*} [Field F] [Fintype F]
    {p : NonUnitalFreeAlgebra F SuperVar} (hp : IsVarCommutator F p)
    (j : ℕ) (hz : ∃ l : List SuperVar, 2 ≤ l.length ∧ p = varCommutator F l ∧
      l.countP SuperVar.isZ = 1 ∧ SuperVar.z j ∈ l) :
    ∃ (α : F) (ys : List (ℕ × ℕ)) (h : NonUnitalFreeAlgebra F ℕ)
      (g : NonUnitalFreeAlgebra F SuperVar),
      α ∈ ({0, 1, -1} : Set F) ∧
      (ys.map Prod.fst).SortedLT ∧
      (∀ s ∈ ys.map Prod.snd, 1 ≤ s) ∧
      1 ≤ ys.length ∧
      h ∈ Submodule.span F {q : NonUnitalFreeAlgebra F ℕ | IsVarCommutator F q} ∧
      g ∈ Submodule.span F
        {q : NonUnitalFreeAlgebra F SuperVar |
          ∃ cs : List (NonUnitalFreeAlgebra F SuperVar),
            2 ≤ cs.length ∧ (∀ c ∈ cs, IsOrderedVarCommutator F c) ∧ q = neProd cs} ∧
      (∀ w : FreeSemigroup SuperVar, g.coeff w ≠ 0 → zDegSemigroup w = 1) ∧
      p - (α • zYIterComm F j ys + NonUnitalFreeAlgebra.of (.z j) * embedY F h + g) ∈
        idealM F := by
  obtain ⟨l, hl, rfl, hcnt, hj⟩ := hz
  exact varCommutator_zDeg_one_mod_idealM hl j hcnt hj

end ZYIterCommAndSingleZ

end Papers.arxiv_2105_03359

