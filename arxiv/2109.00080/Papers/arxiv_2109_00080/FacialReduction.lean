module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olga Kostyukova, Tatiana Tchemisova, "Face
   reduction and the immobile indices approaches to regularization of linear Copositive
   Programming problems", arXiv:2109.00080, https://arxiv.org/abs/2109.00080. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_00080.SIPDuality

import Mathlib.Analysis.Convex.Cone.InnerDual
import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Waki–Muramatsu Facial Reduction Algorithm for Linear Copositive Programming

This module formalizes the Waki–Muramatsu Facial Reduction Algorithm (FRA) applied to linear
copositive programming problems, under standard Lean axioms:

- `faceIntersectPerp`: the facial reduction step $\mathcal{F} \cap \{Y\}^\perp$ for
  $Y \in \mathcal{F}^*$.
- `WakiMuramatsuRun`: valid $k$-step runs of the algorithm, together with monotonicity of the face
  chain, containment of the constraint image and minimal face $\mathbf{F}_{\min}$, linear
  independence of the separating matrices $Y_1, \dots, Y_k$, and the iteration bound
  $k \le \dim(\mathrm{Ker}\,\mathcal{A})$.
- `WakiMuramatsuRun.exists_terminal_extension` and `WakiMuramatsuRun.eq_minimalFace_of_isTerminal`:
  finite termination in at most $\dim(\mathrm{Ker}\,\mathcal{A})$ iterations and exact
  identification of the terminal face with the minimal face $\mathbf{F}_{\min}$.
- `wakiMuramatsu_iter0_Y1_rep`: Carathéodory decomposition of the initial separating matrix $Y_1$
  into at most $p(p+1)/2$ nonnegative rank-one outer products orthogonal to $A_0, \dots, A_n$.
- `innerDual_copositive_inter_perp` and `exists_closure_essential_in_F1_dual`: the dual cone
  representation $\mathcal{F}_1^* = \mathrm{cl}(\mathcal{CP}^p + \mathbb{R} Y_1)$ and a concrete
  $2 \times 2$ witness showing that the topological closure operator is essential.

## Source correspondence

- Section 4.1 (`main.tex:595-676`): Waki–Muramatsu FRA steps 1–4, initial iteration $i = 0$
  representation, iteration $i = 1$ dual cone formula (`C1`–`C3`), and essentiality of closure.
- Section 4.2 Discussion, item 1 (`main.tex:977`): iteration bound
  $\le \dim(\mathrm{Ker}\,\mathcal{A})$.
-/

public section

namespace Papers.arxiv_2109_00080

open Matrix ProperCone Set
open scoped BigOperators RealInnerProductSpace

variable {n p : ℕ}

/-! ### 1. Facial Reduction Step and Valid Algorithm Runs -/

/-- Intersecting a face $\mathcal{F}$ of the copositive cone with the orthogonal hyperplane
$\{Y\}^\perp$ for $Y \in \mathcal{F}^*$ produces a subface of the copositive cone. -/
noncomputable def faceIntersectPerp (F : PointedCone.Face (copositivePointedCone p))
    (Y : Matrix.SymmFrobenius (Fin p))
    (hY : Y ∈ ProperCone.innerDual (F : Set (Matrix.SymmFrobenius (Fin p)))) :
    PointedCone.Face (copositivePointedCone p) where
  carrier := {D ∈ (F : Set (Matrix.SymmFrobenius (Fin p))) | inner ℝ D Y = 0}
  zero_mem' := ⟨F.toPointedCone.zero_mem, inner_zero_left Y⟩
  add_mem' {D₁ D₂} h₁ h₂ :=
    ⟨F.toPointedCone.add_mem h₁.1 h₂.1, by rw [inner_add_left, h₁.2, h₂.2, add_zero]⟩
  smul_mem' c {D} h :=
    ⟨F.toPointedCone.smul_mem c.2 h.1, by
      change inner ℝ ((c : ℝ) • D) Y = 0; rw [real_inner_smul_left, h.2, mul_zero]⟩
  isFaceOf := by
    refine PointedCone.IsFaceOf.of_mem_of_add_mem_left
      (fun D hD ↦ F.toPointedCone_le hD.1) fun {x y} hx hy hxy ↦ ?_
    have hxF : x ∈ F := F.isFaceOf.mem_of_add_mem_left hx hy hxy.1
    have hyF : y ∈ F := F.isFaceOf.mem_of_add_mem_right hx hy hxy.1
    have hix : 0 ≤ inner ℝ x Y := (ProperCone.mem_innerDual.mp hY) hxF
    have hiy : 0 ≤ inner ℝ y Y := (ProperCone.mem_innerDual.mp hY) hyF
    have hsum : inner ℝ x Y + inner ℝ y Y = 0 := by rw [← inner_add_left]; exact hxy.2
    exact ⟨hxF, by linarith⟩

/-- Definitional carrier of `faceIntersectPerp`. -/
lemma faceIntersectPerp_def (F : PointedCone.Face (copositivePointedCone p))
    (Y : Matrix.SymmFrobenius (Fin p))
    (hY : Y ∈ ProperCone.innerDual (F : Set (Matrix.SymmFrobenius (Fin p)))) :
    (faceIntersectPerp F Y hY : Set (Matrix.SymmFrobenius (Fin p))) =
      {D ∈ (F : Set (Matrix.SymmFrobenius (Fin p))) | inner ℝ D Y = 0} := by rfl

@[simp]
lemma mem_faceIntersectPerp_iff {F : PointedCone.Face (copositivePointedCone p)}
    {Y : Matrix.SymmFrobenius (Fin p)}
    {hY : Y ∈ ProperCone.innerDual (F : Set (Matrix.SymmFrobenius (Fin p)))}
    {D : Matrix.SymmFrobenius (Fin p)} :
    D ∈ faceIntersectPerp F Y hY ↔ D ∈ F ∧ inner ℝ D Y = 0 := by rfl

/-- The reduced face `faceIntersectPerp F Y hY` is contained in `F`. -/
lemma faceIntersectPerp_le (F : PointedCone.Face (copositivePointedCone p))
    (Y : Matrix.SymmFrobenius (Fin p))
    (hY : Y ∈ ProperCone.innerDual (F : Set (Matrix.SymmFrobenius (Fin p)))) :
    faceIntersectPerp F Y hY ≤ F :=
  fun _ hD ↦ hD.1

/-- A valid $k$-iteration run of the Waki–Muramatsu facial reduction algorithm for a linear
copositive program, recording separating matrices $Y_1, \dots, Y_k$ and the decreasing chain of
faces $\mathcal{F}_0, \dots, \mathcal{F}_k$ of the copositive cone. -/
structure WakiMuramatsuRun (P : LinearCoP n p) (k : ℕ) where
  /-- Separating dual matrices $Y_1, \dots, Y_k$. -/
  Y : Fin k → Matrix.SymmFrobenius (Fin p)
  /-- Sequence of faces $\mathcal{F}_0, \dots, \mathcal{F}_k$ of the copositive cone. -/
  F : Fin (k + 1) → PointedCone.Face (copositivePointedCone p)
  /-- Initial face $\mathcal{F}_0 = \mathcal{COP}^p$. -/
  F_zero : F 0 = ⊤
  /-- Every separating matrix lies in $\mathrm{Ker}\,\mathcal{A}$. -/
  Y_mem_ker : ∀ i : Fin k, Y i ∈ P.ker
  /-- Each separating matrix $Y_{i+1}$ lies in the dual cone $\mathcal{F}_i^*$. -/
  Y_mem_dual : ∀ i : Fin k,
    Y i ∈ ProperCone.innerDual (F i.castSucc : Set (Matrix.SymmFrobenius (Fin p)))
  /-- Linear independence step: $Y_{i+1} \notin \mathrm{span}\{Y_1, \dots, Y_i\}$. -/
  Y_not_mem_span : ∀ i : Fin k, Y i ∉ Submodule.span ℝ {Y j | j < i}
  /-- Face update $\mathcal{F}_{i+1} = \mathcal{F}_i \cap \{Y_{i+1}\}^\perp$. -/
  F_succ : ∀ i : Fin k,
    (F i.succ : Set (Matrix.SymmFrobenius (Fin p))) =
      {D ∈ (F i.castSucc : Set (Matrix.SymmFrobenius (Fin p))) | inner ℝ D (Y i) = 0}

/-- Stopping criterion of the Waki–Muramatsu facial reduction algorithm:
$\mathrm{Ker}\,\mathcal{A} \cap \mathcal{F}_k^* \subseteq \mathrm{span}\{Y_1, \dots, Y_k\}$. -/
def WakiMuramatsuRun.IsTerminal {P : LinearCoP n p} {k : ℕ} (run : WakiMuramatsuRun P k) : Prop :=
  (P.ker : Set (Matrix.SymmFrobenius (Fin p))) ∩
      (ProperCone.innerDual (run.F (Fin.last k) : Set (Matrix.SymmFrobenius (Fin p))) :
        Set (Matrix.SymmFrobenius (Fin p))) ⊆
    (Submodule.span ℝ (Set.range run.Y) : Set (Matrix.SymmFrobenius (Fin p)))

/-- Definitional expansion of `WakiMuramatsuRun.IsTerminal`. -/
lemma WakiMuramatsuRun.isTerminal_def {P : LinearCoP n p} {k : ℕ} (run : WakiMuramatsuRun P k) :
    run.IsTerminal =
      ((P.ker : Set (Matrix.SymmFrobenius (Fin p))) ∩
          (ProperCone.innerDual (run.F (Fin.last k) : Set (Matrix.SymmFrobenius (Fin p))) :
            Set (Matrix.SymmFrobenius (Fin p))) ⊆
        (Submodule.span ℝ (Set.range run.Y) : Set (Matrix.SymmFrobenius (Fin p)))) := by rfl

@[simp]
lemma WakiMuramatsuRun.isTerminal_iff {P : LinearCoP n p} {k : ℕ} (run : WakiMuramatsuRun P k) :
    run.IsTerminal ↔
      ∀ Y : Matrix.SymmFrobenius (Fin p),
        Y ∈ P.ker →
        Y ∈ ProperCone.innerDual (run.F (Fin.last k) : Set (Matrix.SymmFrobenius (Fin p))) →
        Y ∈ Submodule.span ℝ (Set.range run.Y) :=
  ⟨fun h _ hker hdual ↦ h ⟨hker, hdual⟩, fun h Y hY ↦ h Y hY.1 hY.2⟩

/-! ### 2. Invariants, Linear Independence, and Iteration Bound -/

/-- Every face produced during a Waki–Muramatsu run contains the constraint image $\mathcal{D}$. -/
theorem WakiMuramatsuRun.constraintImage_subset {P : LinearCoP n p} {k : ℕ}
    (run : WakiMuramatsuRun P k) (i : Fin (k + 1)) :
    P.constraintImage ⊆ (run.F i : Set (Matrix.SymmFrobenius (Fin p))) := by
  induction i using Fin.induction with
  | zero =>
    intro D hD
    rcases (P.mem_constraintImage_iff).mp hD with ⟨x, hx, rfl⟩
    rw [run.F_zero]
    exact (P.mem_feasibleSet_iff).mp hx
  | succ i ih =>
    intro D hD
    rw [run.F_succ i]
    rcases (P.mem_constraintImage_iff).mp hD with ⟨x, hx, rfl⟩
    exact ⟨ih ((P.mem_constraintImage_iff).mpr ⟨x, hx, rfl⟩),
      P.inner_eval_eq_zero_of_mem_ker (run.Y_mem_ker i) x⟩

/-- Every face produced during a Waki–Muramatsu run contains the minimal face $\mathbf{F}_{\min}$.
-/
theorem WakiMuramatsuRun.minimalFace_le {P : LinearCoP n p} {k : ℕ}
    (run : WakiMuramatsuRun P k) (i : Fin (k + 1)) :
    P.minimalFace ≤ run.F i :=
  P.minimalFace_le (run.constraintImage_subset i)

/-- The sequence of faces $\mathcal{F}_0 \supseteq \mathcal{F}_1 \supseteq \cdots \supseteq
\mathcal{F}_k$ is antitone. -/
theorem WakiMuramatsuRun.antitone_F {P : LinearCoP n p} {k : ℕ}
    (run : WakiMuramatsuRun P k) {i j : Fin (k + 1)} (hij : i ≤ j) :
    run.F j ≤ run.F i := by
  have hstep : ∀ m : Fin k, run.F m.succ ≤ run.F m.castSucc := fun m D hD ↦ by
    have hD' : D ∈ (run.F m.succ : Set (Matrix.SymmFrobenius (Fin p))) := hD
    rw [run.F_succ m] at hD'; exact hD'.1
  have hanti : Antitone run.F := antitone_iff_forall_lt.mpr fun a b hab ↦ by
    induction b using Fin.induction with
    | zero => exact absurd hab (Fin.not_lt_zero a)
    | succ b ih =>
      rcases eq_or_lt_of_le (Fin.le_castSucc_iff.mpr hab) with rfl | hlt
      · exact hstep b
      · exact (hstep b).trans (ih hlt)
  exact hanti hij

/-- The separating matrices $Y_1, \dots, Y_k$ generated by a Waki–Muramatsu run are linearly
independent over $\mathbb{R}$. -/
theorem WakiMuramatsuRun.linearIndependent_Y {P : LinearCoP n p} {k : ℕ}
    (run : WakiMuramatsuRun P k) :
    LinearIndependent ℝ run.Y := by
  classical
  rw [Fintype.linearIndependent_iff]; intro c hc
  by_contra hne; push Not at hne
  let S : Finset (Fin k) := Finset.univ.filter fun i ↦ c i ≠ 0
  have hSne : S.Nonempty := by
    rcases hne with ⟨i, hi⟩; exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  let m : Fin k := S.max' hSne
  have hcm : c m ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2
  have hgt_zero : ∀ j : Fin k, m < j → c j = 0 := fun j hmj ↦ by
    by_contra hcj
    exact not_le_of_gt hmj
      (Finset.le_max' S j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hcj⟩))
  let L : Finset (Fin k) := Finset.univ.filter fun j ↦ j < m
  have hsum_split : ∑ i : Fin k, c i • run.Y i = c m • run.Y m + ∑ j ∈ L, c j • run.Y j := by
    rw [← Finset.sum_insert (f := fun j ↦ c j • run.Y j) (show m ∉ L by simp [L])]
    refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_).symm
    have hnot : j ≠ m ∧ ¬ j < m := by simpa [L] using hj
    rw [hgt_zero j (lt_of_le_of_ne (not_lt.mp hnot.2) hnot.1.symm), zero_smul]
  have hYm_eq : run.Y m = ∑ j ∈ L, (-(c m)⁻¹ * c j) • run.Y j := by
    have hinv := congrArg ((c m)⁻¹ • ·)
      (eq_neg_of_add_eq_zero_left (hsum_split.symm.trans hc))
    rw [inv_smul_smul₀ hcm, smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib] at hinv
    exact hinv.trans (Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul, ← neg_smul, neg_mul])
  exact run.Y_not_mem_span m <| by
    rw [hYm_eq]
    exact Submodule.sum_mem _ fun j hj ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, (Finset.mem_filter.mp hj).2, rfl⟩)

/-- Any valid Waki–Muramatsu run performs at most $\dim(\mathrm{Ker}\,\mathcal{A})$ iterations. -/
theorem WakiMuramatsuRun.le_finrank_ker {P : LinearCoP n p} {k : ℕ}
    (run : WakiMuramatsuRun P k) :
    k ≤ Module.finrank ℝ P.ker := by
  let Yker : Fin k → P.ker := fun i ↦ ⟨run.Y i, run.Y_mem_ker i⟩
  have hli : LinearIndependent ℝ Yker :=
    LinearIndependent.of_comp P.ker.subtype run.linearIndependent_Y
  simpa using hli.fintype_card_le_finrank

/-! ### 3. Extension, Termination Existence, and Identification with the Minimal Face -/

/-- The initial empty ($0$-step) Waki–Muramatsu run with $\mathcal{F}_0 = \mathcal{COP}^p$. -/
noncomputable def WakiMuramatsuRun.empty (P : LinearCoP n p) : WakiMuramatsuRun P 0 where
  Y := Fin.elim0
  F := fun _ ↦ ⊤
  F_zero := rfl
  Y_mem_ker := fun i ↦ i.elim0
  Y_mem_dual := fun i ↦ i.elim0
  Y_not_mem_span := fun i ↦ i.elim0
  F_succ := fun i ↦ i.elim0

/-- Advancing a Waki–Muramatsu run by one iteration with a separating matrix
$Y_{k+1} \in (\mathrm{Ker}\,\mathcal{A} \cap \mathcal{F}_k^*) \setminus
\mathrm{span}\{Y_1, \dots, Y_k\}$. -/
noncomputable def WakiMuramatsuRun.step {P : LinearCoP n p} {k : ℕ}
    (run : WakiMuramatsuRun P k) (Ynew : Matrix.SymmFrobenius (Fin p))
    (hker : Ynew ∈ P.ker)
    (hdual : Ynew ∈ ProperCone.innerDual (run.F (Fin.last k) : Set (Matrix.SymmFrobenius (Fin p))))
    (hnotspan : Ynew ∉ Submodule.span ℝ (Set.range run.Y)) :
    WakiMuramatsuRun P (k + 1) where
  Y := Fin.snoc run.Y Ynew
  F := Fin.snoc run.F (faceIntersectPerp (run.F (Fin.last k)) Ynew hdual)
  F_zero := by
    have h0 : (0 : Fin (k + 2)) = (0 : Fin (k + 1)).castSucc := rfl
    rw [h0, Fin.snoc_castSucc, run.F_zero]
  Y_mem_ker := Fin.lastCases (by simpa using hker) fun i ↦ by simpa using run.Y_mem_ker i
  Y_mem_dual := Fin.lastCases (by
      rw [Fin.snoc_last]
      have hcast : (Fin.last k).castSucc = (Fin.last k : Fin (k + 1)).castSucc := rfl
      rw [hcast, Fin.snoc_castSucc]; exact hdual)
    fun i ↦ by simp only [Fin.snoc_castSucc]; exact run.Y_mem_dual i
  Y_not_mem_span := Fin.lastCases (by
      rw [Fin.snoc_last]
      have hset : {Fin.snoc run.Y Ynew j | j < Fin.last k} = Set.range run.Y := by
        ext Z; simp only [mem_ofPred_eq, mem_range]
        refine ⟨fun ⟨j, hj, h⟩ ↦ ?_, fun ⟨j₀, h⟩ ↦
          ⟨j₀.castSucc, Fin.castSucc_lt_last j₀, by simpa using h⟩⟩
        rcases Fin.exists_castSucc_eq.mpr (ne_of_lt hj) with ⟨j₀, rfl⟩
        exact ⟨j₀, by simpa using h⟩
      rw [hset]; exact hnotspan)
    fun i ↦ by
      rw [Fin.snoc_castSucc]
      have hset : {Fin.snoc run.Y Ynew j | j < i.castSucc} = {run.Y j | j < i} := by
        ext Z; simp only [mem_ofPred_eq]
        refine ⟨fun ⟨j, hj, h⟩ ↦ ?_, fun ⟨j₀, hj₀, h⟩ ↦
          ⟨j₀.castSucc, Fin.castSucc_lt_castSucc_iff.mpr hj₀, by simpa using h⟩⟩
        rcases Fin.exists_castSucc_eq.mpr (ne_of_lt (lt_trans hj (Fin.castSucc_lt_last i))) with
          ⟨j₀, rfl⟩
        exact ⟨j₀, Fin.castSucc_lt_castSucc_iff.mp hj, by simpa using h⟩
      rw [hset]; exact run.Y_not_mem_span i
  F_succ := Fin.lastCases (by
      rw [Fin.snoc_last, Fin.succ_last, Fin.snoc_last]
      have hcast : (Fin.last k).castSucc = (Fin.last k : Fin (k + 1)).castSucc := rfl
      rw [hcast, Fin.snoc_castSucc]
      exact faceIntersectPerp_def (run.F (Fin.last k)) Ynew hdual)
    fun i ↦ by
      rw [Fin.snoc_castSucc, Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
      exact run.F_succ i

/-- Every linear copositive program admits a terminal Waki–Muramatsu run of length at most
$\dim(\mathrm{Ker}\,\mathcal{A})$. -/
theorem WakiMuramatsuRun.exists_terminal_extension (P : LinearCoP n p) :
    ∃ (k : ℕ) (run : WakiMuramatsuRun P k),
      k ≤ Module.finrank ℝ P.ker ∧ run.IsTerminal := by
  suffices h : ∀ (m k : ℕ) (run : WakiMuramatsuRun P k),
      Module.finrank ℝ P.ker - k ≤ m →
      ∃ (k' : ℕ) (run' : WakiMuramatsuRun P k'),
        k' ≤ Module.finrank ℝ P.ker ∧ run'.IsTerminal from
    h (Module.finrank ℝ P.ker) 0 (WakiMuramatsuRun.empty P) (Nat.sub_le _ _)
  intro m; induction m with
  | zero =>
    intro k run hm
    by_cases hterm : run.IsTerminal
    · exact ⟨k, run, run.le_finrank_ker, hterm⟩
    · rw [WakiMuramatsuRun.isTerminal_iff] at hterm; push Not at hterm
      rcases hterm with ⟨Ynew, hker, hdual, hnotspan⟩
      have hle := (run.step Ynew hker hdual hnotspan).le_finrank_ker; omega
  | succ m ih =>
    intro k run hm
    by_cases hterm : run.IsTerminal
    · exact ⟨k, run, run.le_finrank_ker, hterm⟩
    · rw [WakiMuramatsuRun.isTerminal_iff] at hterm; push Not at hterm
      rcases hterm with ⟨Ynew, hker, hdual, hnotspan⟩
      let run' := run.step Ynew hker hdual hnotspan
      have hle := run'.le_finrank_ker
      exact ih (k + 1) run' (by omega)

private lemma coe_affineSpan_eq_coe_span_cone {E : Type*} [AddCommGroup E] [Module ℝ E]
    (K : PointedCone ℝ E) :
    (affineSpan ℝ (K : Set E) : Set E) = (Submodule.span ℝ (K : Set E) : Set E) := by
  ext x
  refine ⟨fun hx ↦ (affineSpan_le.mpr Submodule.subset_span :
      affineSpan ℝ (K : Set E) ≤ (Submodule.span ℝ (K : Set E)).toAffineSubspace) hx,
    fun hx ↦ ?_⟩
  have hdir : x ∈ (affineSpan ℝ (K : Set E)).direction := by
    rw [direction_affineSpan]
    exact (Submodule.span_le.mpr fun k hk ↦ by simpa using vsub_mem_vectorSpan ℝ hk K.zero_mem) hx
  simpa using AffineSubspace.vadd_mem_of_mem_direction hdir (subset_affineSpan ℝ _ K.zero_mem)

private lemma mem_intrinsicInterior_iff_mem_interior_span {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (K : PointedCone ℝ E) {x : E} :
    x ∈ intrinsicInterior ℝ (K : Set E) ↔
      ∃ hx : x ∈ Submodule.span ℝ (K : Set E),
        (⟨x, hx⟩ : Submodule.span ℝ (K : Set E)) ∈
          interior (((↑) : Submodule.span ℝ (K : Set E) → E) ⁻¹' (K : Set E)) := by
  let L := Submodule.span ℝ (K : Set E)
  let A := affineSpan ℝ (K : Set E)
  have hAL_iff : ∀ z : E, z ∈ A ↔ z ∈ L :=
    fun z ↦ Set.ext_iff.mp (coe_affineSpan_eq_coe_span_cone K) z
  constructor
  · intro hx
    rcases mem_intrinsicInterior.mp hx with ⟨z, hz_int, hz_eq⟩
    have hxL : x ∈ L := (hAL_iff x).mp (hz_eq ▸ z.2)
    rcases isOpen_induced_iff.mp (isOpen_interior (s := ((↑) ⁻¹' (K : Set E) : Set A))) with
      ⟨U, hU_open, hU_eq⟩
    have hU_mem : x ∈ U := by
      have : z ∈ ((↑) ⁻¹' U : Set A) := hU_eq ▸ hz_int; simpa [hz_eq] using this
    refine ⟨hxL, mem_interior.mpr ⟨((↑) : L → E) ⁻¹' U, fun w hw ↦ ?_,
      hU_open.preimage continuous_subtype_val, hU_mem⟩⟩
    have hwA : (w : E) ∈ A := (hAL_iff w).mpr w.2
    have hw_int : (⟨(w : E), hwA⟩ : A) ∈ interior ((↑) ⁻¹' (K : Set E) : Set A) := hU_eq.symm ▸ hw
    have hw_mem := interior_subset hw_int
    exact hw_mem
  · rintro ⟨hxL, hx_int⟩
    rcases isOpen_induced_iff.mp (isOpen_interior (s := ((↑) ⁻¹' (K : Set E) : Set L))) with
      ⟨U, hU_open, hU_eq⟩
    have hU_mem : x ∈ U := by
      have : (⟨x, hxL⟩ : L) ∈ ((↑) ⁻¹' U : Set L) := hU_eq ▸ hx_int; simpa using this
    refine mem_intrinsicInterior.mpr ⟨⟨x, (hAL_iff x).mpr hxL⟩, ?_, rfl⟩
    refine mem_interior.mpr ⟨((↑) : A → E) ⁻¹' U, fun w hw ↦ ?_,
      hU_open.preimage continuous_subtype_val, hU_mem⟩
    have hwL : (w : E) ∈ L := (hAL_iff w).mp w.2
    have hw_int : (⟨(w : E), hwL⟩ : L) ∈ interior ((↑) ⁻¹' (K : Set E) : Set L) := hU_eq.symm ▸ hw
    have hw_mem := interior_subset hw_int
    exact hw_mem

private lemma face_eq_of_mem_intrinsicInterior {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {C : PointedCone ℝ E} {F₁ F₂ : PointedCone.Face C}
    (hle : F₁ ≤ F₂) {x : E} (hx₁ : x ∈ F₁)
    (hx₂ : x ∈ intrinsicInterior ℝ (F₂ : Set E)) :
    F₂ ≤ F₁ := by
  let L := Submodule.span ℝ (F₂.toPointedCone : Set E)
  let K_L : Set L := ((↑) : L → E) ⁻¹' (F₂.toPointedCone : Set E)
  rcases (mem_intrinsicInterior_iff_mem_interior_span F₂.toPointedCone).mp hx₂ with ⟨hxL, hx_int⟩
  intro y hy₂
  have hyL : y ∈ L := Submodule.subset_span hy₂
  let xL : L := ⟨x, hxL⟩
  let dL : L := ⟨x - y, L.sub_mem hxL hyL⟩
  have hcont : Continuous (fun t : ℝ ↦ xL + t • dL) := by fun_prop
  have hmem0 : (fun t : ℝ ↦ xL + t • dL) 0 ∈ interior K_L := by simpa [xL] using hx_int
  have hnhds : (fun t : ℝ ↦ xL + t • dL) ⁻¹' interior K_L ∈ nhds (0 : ℝ) :=
    (isOpen_interior.preimage hcont).mem_nhds hmem0
  rcases Metric.mem_nhds_iff.mp hnhds with ⟨ε, hε, hball⟩
  set t : ℝ := ε / 2 with ht_def
  have ht_pos : 0 < t := by positivity
  have ht_ball : t ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht_pos]; linarith [ht_def]
  have hz_mem : x + t • (x - y) ∈ F₂ := by
    have hmem : xL + t • dL ∈ K_L := interior_subset (hball ht_ball)
    exact hmem
  have hface : F₁.toPointedCone.IsFaceOf F₂.toPointedCone :=
    (F₁.isFaceOf.isFaceOf_iff_le F₂.isFaceOf).mpr hle
  have hsum : (x + t • (x - y)) + t • y = (1 + t) • x := by
    rw [smul_sub, add_smul, one_smul]; abel
  have hty_F₁ : t • y ∈ F₁ :=
    hface.mem_of_add_mem_right hz_mem (F₂.toPointedCone.smul_mem ht_pos.le hy₂)
      (hsum.symm ▸ F₁.toPointedCone.smul_mem (by positivity) hx₁)
  rw [show y = t⁻¹ • (t • y) by rw [inv_smul_smul₀ ht_pos.ne']]
  exact F₁.toPointedCone.smul_mem (inv_nonneg.mpr ht_pos.le) hty_F₁

private lemma mem_span_insert_range_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    (a₀ : E) (a : Fin n → E) {D : E} :
    D ∈ Submodule.span ℝ (Set.insert a₀ (Set.range a)) ↔
      ∃ (α₀ : ℝ) (α : Fin n → ℝ), D = α₀ • a₀ + ∑ i : Fin n, α i • a i := by
  classical
  refine ⟨fun hD ↦ ?_, fun ⟨α₀, α, h⟩ ↦ h ▸ Submodule.add_mem _
    (Submodule.smul_mem _ α₀ (Submodule.subset_span (Set.mem_insert a₀ _)))
    (Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ (α i) (Submodule.subset_span (Set.mem_insert_of_mem a₀ ⟨i, rfl⟩)))⟩
  refine Submodule.span_induction (p := fun w _ ↦
      ∃ (α₀ : ℝ) (α : Fin n → ℝ), w = α₀ • a₀ + ∑ i : Fin n, α i • a i) ?_
    ⟨0, 0, by simp⟩ ?_ ?_ hD
  · rintro _ (rfl | ⟨i, rfl⟩)
    · exact ⟨1, 0, by simp⟩
    · exact ⟨0, Pi.single i (1 : ℝ), by simp⟩
  · rintro _ _ _ _ ⟨α₀, α, rfl⟩ ⟨β₀, β, rfl⟩
    exact ⟨α₀ + β₀, fun i ↦ α i + β i, by simp only [add_smul, Finset.sum_add_distrib]; abel⟩
  · rintro r _ _ ⟨α₀, α, rfl⟩
    refine ⟨r * α₀, fun i ↦ r * α i, ?_⟩
    rw [smul_add, Finset.smul_sum, mul_smul]
    exact congrArg (_ + ·) (Finset.sum_congr rfl fun i _ ↦ (mul_smul ..).symm)

/-- Correctness of the Waki–Muramatsu stopping condition for any feasible linear copositive
program: when the algorithm terminates at iteration $k$, the final face $\mathcal{F}_k$ equals
the minimal face $\mathbf{F}_{\min}$. -/
theorem WakiMuramatsuRun.eq_minimalFace_of_isTerminal_of_nonempty (P : LinearCoP n p)
    (hX : P.feasibleSet.Nonempty) {k : ℕ} (run : WakiMuramatsuRun P k)
    (hterm : run.IsTerminal) :
    run.F (Fin.last k) = P.minimalFace := by
  let E := Matrix.SymmFrobenius (Fin p)
  let Fk := run.F (Fin.last k)
  refine le_antisymm ?_ (run.minimalFace_le (Fin.last k))
  suffices hex : ∃ x : Fin n → ℝ, P.eval x ∈ intrinsicInterior ℝ (Fk : Set E) by
    rcases hex with ⟨x, hx_int⟩
    have hx_feas : x ∈ P.feasibleSet :=
      (P.mem_feasibleSet_iff).mpr (Fk.toPointedCone_le (intrinsicInterior_subset hx_int))
    have hx_min : P.eval x ∈ P.minimalFace :=
      P.constraintImage_subset_minimalFace ((P.mem_constraintImage_iff).mpr ⟨x, hx_feas, rfl⟩)
    exact face_eq_of_mem_intrinsicInterior (run.minimalFace_le (Fin.last k)) hx_min hx_int
  by_contra hno; push Not at hno
  rcases hX with ⟨x₀, hx₀⟩
  have hDfeas_Fk : P.eval x₀ ∈ Fk :=
    run.constraintImage_subset (Fin.last k) ((P.mem_constraintImage_iff).mpr ⟨x₀, hx₀, rfl⟩)
  let L_A : Submodule ℝ E := Submodule.span ℝ (Set.insert P.A₀ (Set.range P.A))
  let V : Submodule ℝ E := Submodule.span ℝ (Fk.toPointedCone : Set E)
  let K_V : Set V := ((↑) : V → E) ⁻¹' (Fk.toPointedCone : Set E)
  have hadd_int : ∀ {u w : V}, u ∈ interior K_V → w ∈ K_V → u + w ∈ interior K_V := by
    intro u w hu hw; rcases mem_interior.mp hu with ⟨U, hUK, hUopen, huU⟩
    exact mem_interior.mpr ⟨(· + w) '' U,
      by rintro _ ⟨z, hz, rfl⟩; exact Fk.toPointedCone.add_mem (hUK hz) hw,
      (Homeomorph.addRight w).isOpenMap U hUopen, ⟨u, huU, rfl⟩⟩
  have hsmul_int : ∀ {u : V} {δ : ℝ}, u ∈ interior K_V → 0 < δ → δ • u ∈ interior K_V := by
    intro u δ hu hδ; rcases mem_interior.mp hu with ⟨U, hUK, hUopen, huU⟩
    exact mem_interior.mpr ⟨(δ • ·) '' U,
      by rintro _ ⟨z, hz, rfl⟩; exact Fk.toPointedCone.smul_mem hδ.le (hUK hz),
      (Homeomorph.smulOfNeZero δ hδ.ne').isOpenMap U hUopen, ⟨u, huU, rfl⟩⟩
  have hLA_disj : ∀ D : E, D ∈ L_A → D ∉ intrinsicInterior ℝ (Fk : Set E) := by
    intro D hDL hDint
    rcases (mem_span_insert_range_iff P.A₀ P.A).mp hDL with ⟨α₀, α, hD_eq⟩
    rcases (mem_intrinsicInterior_iff_mem_interior_span Fk.toPointedCone).mp hDint with
      ⟨hDV, hD_intV⟩
    set r : ℝ := max 1 (1 - α₀)
    have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hsum_pos : 0 < α₀ + r := by linarith [le_max_right (1 : ℝ) (1 - α₀)]
    let uV : V := ⟨D, hDV⟩
    let wV : V := ⟨P.eval x₀, Submodule.subset_span hDfeas_Fk⟩
    have hz_intV : (α₀ + r)⁻¹ • (uV + r • wV) ∈ interior K_V :=
      hsmul_int (hadd_int hD_intV (Fk.toPointedCone.smul_mem hr_pos.le hDfeas_Fk))
        (inv_pos.mpr hsum_pos)
    let x' : Fin n → ℝ := fun i ↦ (α₀ + r)⁻¹ * (α i + r * x₀ i)
    have heval_eq : P.eval x' = (((α₀ + r)⁻¹ • (uV + r • wV) : V) : E) := by
      simp only [Submodule.coe_smul_of_tower, Submodule.coe_add, uV, wV, hD_eq, LinearCoP.eval_def,
        x', smul_add, Finset.smul_sum, smul_smul]
      have h1 : (α₀ + r)⁻¹ * α₀ + (α₀ + r)⁻¹ * r = 1 := by
        rw [← mul_add, inv_mul_cancel₀ hsum_pos.ne']
      calc ∑ i : Fin n, ((α₀ + r)⁻¹ * (α i + r * x₀ i)) • P.A i + P.A₀
          = (∑ i : Fin n, ((α₀ + r)⁻¹ * α i) • P.A i +
              ∑ i : Fin n, ((α₀ + r)⁻¹ * r * x₀ i) • P.A i) +
              ((α₀ + r)⁻¹ * α₀ + (α₀ + r)⁻¹ * r) • P.A₀ := by
            rw [h1, one_smul, ← Finset.sum_add_distrib]
            refine congrArg (· + P.A₀) (Finset.sum_congr rfl fun i _ ↦ ?_)
            rw [mul_add, ← mul_assoc, add_smul]
        _ = ((α₀ + r)⁻¹ * α₀) • P.A₀ + ∑ i : Fin n, ((α₀ + r)⁻¹ * α i) • P.A i +
              (∑ i : Fin n, ((α₀ + r)⁻¹ * r * x₀ i) • P.A i + ((α₀ + r)⁻¹ * r) • P.A₀) := by
            rw [add_smul]; abel
    exact hno x' <| by
      rw [heval_eq]
      exact (mem_intrinsicInterior_iff_mem_interior_span Fk.toPointedCone).mpr
        ⟨((α₀ + r)⁻¹ • (uV + r • wV)).2, hz_intV⟩
  rcases (intrinsicInterior_nonempty Fk.toPointedCone.convex).mpr
      ⟨0, Fk.toPointedCone.zero_mem⟩ with ⟨D₀, hD₀_int⟩
  rcases (mem_intrinsicInterior_iff_mem_interior_span Fk.toPointedCone).mp hD₀_int with
    ⟨hD₀V, hD₀_intV⟩
  let W : Submodule ℝ V := L_A.comap V.subtype
  have hdisj : Disjoint (interior K_V) (W : Set V) := by
    rw [Set.disjoint_left]; intro v hv_int hvW
    exact hLA_disj (v : E) hvW
      ((mem_intrinsicInterior_iff_mem_interior_span Fk.toPointedCone).mpr ⟨v.2, hv_int⟩)
  rcases geometric_hahn_banach_open (Fk.toPointedCone.convex.linear_preimage V.subtype).interior
      isOpen_interior W.convex hdisj with ⟨f, u, hf₁, hf₂⟩
  have hfW : ∀ w ∈ W, f w = 0 := fun w hw ↦ by
    by_contra hfw
    have hsep := hf₂ (((u - 1) / f w) • w) (W.smul_mem _ hw)
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hfw] at hsep; linarith
  have hu_le : u ≤ 0 := by have h0 := hf₂ 0 W.zero_mem; rw [hfW 0 W.zero_mem] at h0; exact h0
  let g : V →L[ℝ] ℝ := -f
  have hgW : ∀ w ∈ W, g w = 0 := fun w hw ↦ by
    change -(f w) = 0; rw [hfW w hw, neg_zero]
  have hg_pos : ∀ v ∈ interior K_V, 0 < g v := fun v hv ↦ by
    have hlt : f v < u := hf₁ v hv; change 0 < -(f v); linarith
  have hg_nn : ∀ v ∈ K_V, 0 ≤ g v := fun v hv ↦ by
    by_contra hneg; push Not at hneg
    let v₀ : V := ⟨D₀, hD₀V⟩
    have hv₀_pos : 0 < g v₀ := hg_pos v₀ hD₀_intV
    set t : ℝ := (-g v) / (2 * g v₀)
    have ht_pos : 0 < t := div_pos (neg_pos.mpr hneg) (by positivity)
    have hpos := hg_pos _ (hadd_int (hsmul_int hD₀_intV ht_pos) hv)
    rw [map_add, map_smul, smul_eq_mul] at hpos
    have hcalc : t * g v₀ = (-g v) / 2 := by dsimp [t]; field_simp [hv₀_pos.ne']
    linarith
  let Φ : V × L_A →ₗ[ℝ] E := V.subtype.coprod L_A.subtype
  let Ψ : V × L_A →ₗ[ℝ] ℝ := g.toLinearMap.coprod 0
  have hkerΦ : LinearMap.ker Φ ≤ LinearMap.ker Ψ := by
    rintro ⟨v, w⟩ hq; rw [LinearMap.mem_ker] at hq ⊢
    have hv_eq : (v : E) = -(w : E) := eq_neg_of_add_eq_zero_left hq
    have hvW : v ∈ W := by
      change (v : E) ∈ L_A; rw [hv_eq]; exact L_A.neg_mem w.2
    change g v + 0 = 0; rw [add_zero, hgW v hvW]
  let M : Submodule ℝ E := LinearMap.range Φ
  let H₀ : M →ₗ[ℝ] ℝ :=
    ((LinearMap.ker Φ).liftQ Ψ hkerΦ).comp Φ.quotKerEquivRange.symm.toLinearMap
  let H : E →L[ℝ] ℝ := (H₀.comp M.orthogonalProjectionOnto.toLinearMap).toContinuousLinearMap
  let Y : E := (InnerProductSpace.toDual ℝ E).symm H
  have hinner_Y : ∀ Z : E, inner ℝ Z Y = H Z := fun Z ↦ by
    rw [real_inner_comm]
    exact congrArg (fun φ : StrongDual ℝ E ↦ φ Z)
      ((InnerProductSpace.toDual ℝ E).apply_symm_apply H)
  have hH_on_M : ∀ (v : V) (w : L_A), H ((v : E) + (w : E)) = g v := fun v w ↦ by
    have hm : (v : E) + (w : E) ∈ M := ⟨(v, w), rfl⟩
    change H₀ (M.orthogonalProjectionOnto ((v : E) + (w : E))) = g v
    rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨(v : E) + (w : E), hm⟩]
    change ((LinearMap.ker Φ).liftQ Ψ hkerΦ)
      (Φ.quotKerEquivRange.symm (Φ.quotKerEquivRange (Submodule.Quotient.mk (v, w)))) = g v
    rw [LinearEquiv.symm_apply_apply]; change g v + 0 = g v; exact add_zero _
  have hY_ker : Y ∈ P.ker := by
    have hLA_zero : ∀ Z ∈ L_A, inner ℝ Z Y = 0 := fun Z hZ ↦ by
      rw [hinner_Y, show Z = ((0 : V) : E) + (⟨Z, hZ⟩ : L_A) by simp, hH_on_M, hgW 0 W.zero_mem]
    rw [LinearCoP.mem_ker_iff]
    exact ⟨hLA_zero P.A₀ (Submodule.subset_span (Set.mem_insert P.A₀ _)),
      fun j ↦ hLA_zero (P.A j) (Submodule.subset_span (Set.mem_insert_of_mem P.A₀ ⟨j, rfl⟩))⟩
  have hY_dual : Y ∈ ProperCone.innerDual (Fk : Set E) := by
    rw [ProperCone.mem_innerDual]; intro Z hZ
    have hZV : Z ∈ V := Submodule.subset_span hZ
    rw [hinner_Y, show Z = (⟨Z, hZV⟩ : V) + ((0 : L_A) : E) by simp, hH_on_M]
    exact hg_nn ⟨Z, hZV⟩ hZ
  have hY_pos : 0 < inner ℝ D₀ Y := by
    rw [hinner_Y, show D₀ = (⟨D₀, hD₀V⟩ : V) + ((0 : L_A) : E) by simp, hH_on_M]
    exact hg_pos ⟨D₀, hD₀V⟩ hD₀_intV
  have hD₀_perp_span : ∀ Z ∈ Submodule.span ℝ (Set.range run.Y), inner ℝ D₀ Z = 0 := by
    intro Z hZ
    refine Submodule.span_induction (p := fun w _ ↦ inner ℝ D₀ w = 0) ?_ (inner_zero_right D₀)
      (fun _ _ _ _ h₁ h₂ ↦ by rw [inner_add_right, h₁, h₂, add_zero])
      (fun r _ _ h ↦ by rw [real_inner_smul_right, h, mul_zero]) hZ
    rintro _ ⟨i, rfl⟩
    have hD₀_succ : D₀ ∈ (run.F i.succ : Set E) :=
      run.antitone_F (Fin.le_last i.succ) (intrinsicInterior_subset hD₀_int)
    rw [run.F_succ i] at hD₀_succ; exact hD₀_succ.2
  linarith [hD₀_perp_span Y ((WakiMuramatsuRun.isTerminal_iff run).mp hterm Y hY_ker hY_dual)]

/-- Correctness of the Waki–Muramatsu stopping condition under $A_0 \in \mathcal{COP}^p$: when the
algorithm terminates at iteration $k$, the final face $\mathcal{F}_k$ equals $\mathbf{F}_{\min}$.
-/
theorem WakiMuramatsuRun.eq_minimalFace_of_isTerminal (P : LinearCoP n p)
    (hA0 : P.A₀ ∈ copositiveCone (Fin p)) {k : ℕ} (run : WakiMuramatsuRun P k)
    (hterm : run.IsTerminal) :
    run.F (Fin.last k) = P.minimalFace :=
  run.eq_minimalFace_of_isTerminal_of_nonempty P
    ⟨0, (P.mem_feasibleSet_iff).mpr (by simpa using hA0)⟩ hterm

/-! ### 4. Initial Iteration ($i = 0$) Carathéodory Representation of $Y_1$ -/

/-- At the initial iteration $i = 0$, every nonzero separating matrix
$Y_1 \in \mathrm{Ker}\,\mathcal{A} \cap (\mathcal{COP}^p)^*$ admits a Carathéodory decomposition
into $0 < k \le p(p+1)/2$ nonzero nonnegative rank-one outer products $t_i t_i^\top$ satisfying
$\sum_{i=1}^k t_i^\top A_j t_i = 0$ for every $j = 0, 1, \dots, n$. -/
theorem wakiMuramatsu_iter0_Y1_rep (P : LinearCoP n p) {Y₁ : Matrix.SymmFrobenius (Fin p)}
    (hker : Y₁ ∈ P.ker)
    (hdual : Y₁ ∈
      ProperCone.innerDual (copositiveCone (Fin p) : Set (Matrix.SymmFrobenius (Fin p))))
    (hne : Y₁ ≠ 0) :
    ∃ (k : ℕ) (t : Fin k → Fin p → ℝ),
      0 < k ∧ k ≤ p * (p + 1) / 2 ∧
      (∀ i, (∀ j, 0 ≤ t i j) ∧ t i ≠ 0) ∧
      Y₁ = ∑ i : Fin k, Matrix.SymmFrobenius.outerSelf (WithLp.toLp 2 (t i)) ∧
      (∑ i : Fin k, quadForm P.A₀ (t i) = 0) ∧
      (∀ j : Fin n, ∑ i : Fin k, quadForm (P.A j) (t i) = 0) := by
  rw [ProperCone.innerDual_copositiveCone] at hdual
  rcases exists_cp_caratheodory_rep hdual hne with ⟨k, t, hk_pos, hk_le, ht, hY₁⟩
  have hsum_quad : ∀ A : Matrix.SymmFrobenius (Fin p),
      ∑ i : Fin k, quadForm A (t i) = inner ℝ A Y₁ := fun A ↦ by
    simp_rw [quadForm_eq_inner_outerSelf, ← inner_sum, ← hY₁]
  exact ⟨k, t, hk_pos, hk_le, ht, hY₁,
    by rw [hsum_quad, ((LinearCoP.mem_ker_iff P).mp hker).1],
    fun j ↦ by rw [hsum_quad, ((LinearCoP.mem_ker_iff P).mp hker).2 j]⟩

/-! ### 5. Iteration $i = 1$ Dual Cone Formula and Essentiality of Closure -/

/-- Dual cone formula at iteration $i = 1$: the dual cone of
$\mathcal{F}_1 = \mathcal{COP}^p \cap \{Y_1\}^\perp$ equals the topological closure of
$\mathcal{CP}^p + \mathbb{R} Y_1$. -/
theorem innerDual_copositive_inter_perp (Y₁ : Matrix.SymmFrobenius (Fin p)) :
    (ProperCone.innerDual
        {D ∈ (copositiveCone (Fin p) : Set (Matrix.SymmFrobenius (Fin p))) |
          inner ℝ D Y₁ = 0} :
        Set (Matrix.SymmFrobenius (Fin p))) =
      closure {D : Matrix.SymmFrobenius (Fin p) |
        ∃ C ∈ completelyPositiveCone (Fin p), ∃ α : ℝ, D = C + α • Y₁} := by
  let E := Matrix.SymmFrobenius (Fin p)
  let lineY₁ : PointedCone ℝ E := (Submodule.span ℝ ({Y₁} : Set E)).restrictScalars _
  let Scone : PointedCone ℝ E := (completelyPositiveCone (Fin p)).toPointedCone ⊔ lineY₁
  have hScone_carrier : (Scone : Set E) =
      {D : E | ∃ C ∈ completelyPositiveCone (Fin p), ∃ α : ℝ, D = C + α • Y₁} := by
    ext D; change D ∈ Scone ↔ _; rw [Submodule.mem_sup]
    refine ⟨fun ⟨C, hC, W, hW, h⟩ ↦ ?_, fun ⟨C, hC, α, h⟩ ↦
      ⟨C, hC, α • Y₁, Submodule.mem_span_singleton.mpr ⟨α, rfl⟩, h.symm⟩⟩
    rcases Submodule.mem_span_singleton.mp hW with ⟨α, rfl⟩
    exact ⟨C, hC, α, h.symm⟩
  have hdual_Scone : (ProperCone.innerDual (Scone : Set E) : Set E) =
      {D ∈ (copositiveCone (Fin p) : Set E) | inner ℝ D Y₁ = 0} := by
    ext D; change D ∈ ProperCone.innerDual (Scone : Set E) ↔ _; rw [ProperCone.mem_innerDual]
    constructor
    · intro hD
      refine ⟨?_, ?_⟩
      · have hcop : D ∈ ProperCone.innerDual (completelyPositiveCone (Fin p) : Set E) :=
          ProperCone.mem_innerDual.mpr fun C hC ↦ hD (Submodule.mem_sup_left hC)
        rwa [ProperCone.innerDual_completelyPositiveCone] at hcop
      · have hpos : 0 ≤ inner ℝ Y₁ D :=
          hD (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton Y₁)))
        have hneg : 0 ≤ inner ℝ ((-1 : ℝ) • Y₁) D :=
          hD (Submodule.mem_sup_right (Submodule.mem_span_singleton.mpr ⟨-1, rfl⟩))
        rw [real_inner_smul_left, neg_one_mul] at hneg
        rw [real_inner_comm]; linarith
    · rintro ⟨hDcop, hDperp⟩ X hX
      have hX' : X ∈ (Scone : Set E) := hX
      rw [hScone_carrier] at hX'; rcases hX' with ⟨C, hC, α, rfl⟩
      rw [inner_add_left, real_inner_smul_left, real_inner_comm D Y₁, hDperp, mul_zero, add_zero]
      rw [← ProperCone.innerDual_completelyPositiveCone] at hDcop
      exact (ProperCone.mem_innerDual.mp hDcop) hC
  rw [← hdual_Scone, innerDual_innerDual_eq_closure_pointedCone Scone, hScone_carrier]

/-- The topological closure operator in the dual cone formula
$\mathcal{F}_1^* = \mathrm{cl}(\mathcal{CP}^p + \mathbb{R} Y_1)$ is essential: there exists a
$2 \times 2$ linear copositive problem with $A_0 \in \mathcal{COP}^2$ and separating matrices
$Y_1, Y_2 \in \mathrm{Ker}\,\mathcal{A}$ such that $Y_1 \in \mathcal{CP}^2 \setminus \{0\}$,
$Y_2 \in \mathcal{F}_1^* \setminus \mathrm{span}\{Y_1\}$, yet $Y_2$ does not belong to the
unclosed sum $\mathcal{CP}^2 + \mathbb{R} Y_1$. -/
theorem exists_closure_essential_in_F1_dual :
    ∃ (P : LinearCoP 1 2) (Y₁ Y₂ : Matrix.SymmFrobenius (Fin 2)),
      P.A₀ ∈ copositiveCone (Fin 2) ∧
      Y₁ ∈ P.ker ∧
      Y₁ ∈ completelyPositiveCone (Fin 2) ∧
      Y₁ ≠ 0 ∧
      Y₂ ∈ ProperCone.innerDual
        {D ∈ (copositiveCone (Fin 2) : Set (Matrix.SymmFrobenius (Fin 2))) |
          inner ℝ D Y₁ = 0} ∧
      Y₂ ∉ Submodule.span ℝ ({Y₁} : Set (Matrix.SymmFrobenius (Fin 2))) ∧
      Y₂ ∈ P.ker ∧
      ¬ ∃ C ∈ completelyPositiveCone (Fin 2), ∃ α : ℝ, Y₂ = C + α • Y₁ := by
  let P : LinearCoP 1 2 :=
    { c := 0, A₀ := Matrix.SymmFrobenius.symmSingle (1 : Fin 2) 1, A := fun _ ↦ 0 }
  let Y₁ : Matrix.SymmFrobenius (Fin 2) := Matrix.SymmFrobenius.symmSingle (0 : Fin 2) 0
  let Y₂ : Matrix.SymmFrobenius (Fin 2) := Matrix.SymmFrobenius.symmSingle (0 : Fin 2) 1
  let t : Fin 2 → ℝ := Pi.single (0 : Fin 2) (1 : ℝ)
  have ht_nn : ∀ k : Fin 2, 0 ≤ t k := fun k ↦ by fin_cases k <;> simp [t]
  have hA₀_cop : P.A₀ ∈ copositiveCone (Fin 2) := by
    refine ProperCone.mem_copositiveCone_of_nonneg_entries fun i j ↦ ?_
    change 0 ≤ (Matrix.SymmFrobenius.symmSingle (1 : Fin 2) 1).toMatrix i j
    rw [Matrix.SymmFrobenius.toMatrix_symmSingle_apply]; split_ifs <;> norm_num
  have hY₁_ker : Y₁ ∈ P.ker := by
    rw [LinearCoP.mem_ker_iff]; refine ⟨?_, fun _ ↦ inner_zero_left _⟩
    change inner ℝ (Matrix.SymmFrobenius.symmSingle (1 : Fin 2) 1) Y₁ = 0
    rw [Matrix.SymmFrobenius.inner_symmSingle_self_left]
    exact Matrix.SymmFrobenius.toMatrix_symmSingle_apply_of_ne (Or.inl (by decide))
      (Or.inl (by decide))
  have hY₁_cp : Y₁ ∈ completelyPositiveCone (Fin 2) := by
    have hY₁_eq : Y₁ = Matrix.SymmFrobenius.outerSelf (WithLp.toLp 2 t) := by
      apply Matrix.SymmFrobenius.ext; intro i j
      rw [Matrix.SymmFrobenius.toMatrix_outerSelf_apply]
      change (Matrix.SymmFrobenius.symmSingle (0 : Fin 2) 0).toMatrix i j = t i * t j
      rw [Matrix.SymmFrobenius.toMatrix_symmSingle_apply]
      fin_cases i <;> fin_cases j <;> simp [t]
    rw [hY₁_eq]; exact ProperCone.outerSelf_mem_completelyPositiveCone ht_nn
  have hY₂_dual : Y₂ ∈ ProperCone.innerDual
      {D ∈ (copositiveCone (Fin 2) : Set (Matrix.SymmFrobenius (Fin 2))) |
        inner ℝ D Y₁ = 0} := by
    rw [ProperCone.mem_innerDual]; rintro D ⟨hDcop, hDperp⟩
    have hD00 : D.toMatrix 0 0 = 0 := by
      rwa [Matrix.SymmFrobenius.inner_symmSingle_self_right] at hDperp
    have ht_quad : quadForm D t = 0 := by
      rw [quadForm_def]; simp [t, dotProduct, Matrix.mulVec, Fin.sum_univ_two, hD00]
    have hDt_nn := (mulVec_nonneg_and_eq_zero_of_quadForm_eq_zero hDcop ht_nn ht_quad).1 1
    have hD10 : (D.toMatrix.mulVec t) 1 = D.toMatrix 1 0 := by
      simp [t, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [hD10, D.toMatrix_apply_comm 1 0] at hDt_nn
    change 0 ≤ inner ℝ D (Matrix.SymmFrobenius.symmSingle (0 : Fin 2) 1)
    rw [Matrix.SymmFrobenius.inner_symmSingle_right_of_ne (by decide)]; linarith
  have hY₂_not_span : Y₂ ∉ Submodule.span ℝ ({Y₁} : Set (Matrix.SymmFrobenius (Fin 2))) := by
    intro hmem; rcases Submodule.mem_span_singleton.mp hmem with ⟨α, hα⟩
    have h01 := congrArg (fun M : Matrix.SymmFrobenius (Fin 2) ↦ M.toMatrix 0 1) hα
    simp only [map_smul, Matrix.smul_apply, smul_eq_mul] at h01
    have h1 : Y₁.toMatrix 0 1 = 0 :=
      Matrix.SymmFrobenius.toMatrix_symmSingle_apply_of_ne (Or.inr (by decide))
        (Or.inr (by decide))
    have h2 : Y₂.toMatrix 0 1 = 1 := Matrix.SymmFrobenius.toMatrix_symmSingle_apply_left 0 1
    rw [h1, h2, mul_zero] at h01; norm_num at h01
  have hY₂_ker : Y₂ ∈ P.ker := by
    rw [LinearCoP.mem_ker_iff]; refine ⟨?_, fun _ ↦ inner_zero_left _⟩
    change inner ℝ (Matrix.SymmFrobenius.symmSingle (1 : Fin 2) 1) Y₂ = 0
    rw [Matrix.SymmFrobenius.inner_symmSingle_self_left]
    exact Matrix.SymmFrobenius.toMatrix_symmSingle_apply_of_ne (Or.inl (by decide))
      (Or.inr (by decide))
  have hY₂_not_sum : ¬ ∃ C ∈ completelyPositiveCone (Fin 2), ∃ α : ℝ, Y₂ = C + α • Y₁ := by
    rintro ⟨C, hC, α, hEq⟩
    have hC_eq : C = Y₂ - α • Y₁ := eq_sub_of_add_eq hEq.symm
    have hC11 : C.toMatrix 1 1 = 0 := by
      rw [hC_eq, map_sub, map_smul, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.SymmFrobenius.toMatrix_symmSingle_apply_of_ne (Or.inl (by decide))
          (Or.inr (by decide)),
        Matrix.SymmFrobenius.toMatrix_symmSingle_apply_of_ne (Or.inl (by decide))
          (Or.inl (by decide)), mul_zero, sub_zero]
    have hC01 : C.toMatrix 0 1 = 1 := by
      rw [hC_eq, map_sub, map_smul, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.SymmFrobenius.toMatrix_symmSingle_apply_left 0 1,
        Matrix.SymmFrobenius.toMatrix_symmSingle_apply_of_ne (Or.inr (by decide))
          (Or.inr (by decide)), mul_zero, sub_zero]
    rcases ProperCone.mem_completelyPositiveCone_iff_exists_sum_outerSelf.mp hC with
      ⟨m, v, _, rfl⟩
    have hsum11 : ∑ i : Fin m, (v i).ofLp 1 * (v i).ofLp 1 = 0 := by
      simpa [Matrix.sum_apply, Matrix.SymmFrobenius.toMatrix_outerSelf_apply] using hC11
    have hv1 : ∀ i : Fin m, (v i).ofLp 1 = 0 := fun i ↦
      mul_self_eq_zero.mp <| (Finset.sum_eq_zero_iff_of_nonneg
        fun j _ ↦ mul_self_nonneg ((v j).ofLp 1)).mp hsum11 i (Finset.mem_univ i)
    have hsum01 : ∑ i : Fin m, (v i).ofLp 0 * (v i).ofLp 1 = 1 := by
      simpa [Matrix.sum_apply, Matrix.SymmFrobenius.toMatrix_outerSelf_apply] using hC01
    have hzero : ∑ i : Fin m, (v i).ofLp 0 * (v i).ofLp 1 = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [hv1 i, mul_zero]
    linarith
  exact ⟨P, Y₁, Y₂, hA₀_cop, hY₁_ker, hY₁_cp, Matrix.SymmFrobenius.symmSingle_ne_zero 0 0,
    hY₂_dual, hY₂_not_span, hY₂_ker, hY₂_not_sum⟩

end Papers.arxiv_2109_00080
