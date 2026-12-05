module

/- Source paper attribution (adapted work):
   Adapted from: Alirio Gómez Gómez and Pedro L. Kaufmann,
   "On the Vapnik-Chervonenkis dimension of products of intervals in $\mathbb{R}^d$",
   arXiv:2104.07136 (2021-04-14), https://arxiv.org/abs/2104.07136.
   Copyright (c) 2021 Alirio Gómez Gómez and Pedro L. Kaufmann, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5 of CC BY 4.0). Modifications: AI-generated Lean 4
   formalization adapted from the source preprint; no endorsement by the
   original authors is implied.
-/

public import Papers.arxiv_2104_07136.TheoremA
public import Papers.arxiv_2104_07136.TheoremB

/-!
# Formalization Notes Verification and Repaired Statements

Counterexamples and sharp repaired statements for the three source-text discrepancies in Alirio
Gómez Gómez and Pedro L. Kaufmann, *On the Vapnik-Chervonenkis dimension of products of intervals
in $\mathbb{R}^d$* (`arxiv.tex`, arXiv:2104.07136, 2021-04-14).

## Main declarations

- `Papers.arxiv_2104_07136.erratum1_counterexample_d1`,
  `Papers.arxiv_2104_07136.erratum1_counterexample_all`,
  `Papers.arxiv_2104_07136.erratum1_repaired`:
  counterexamples and sharp repaired evaluation $\mathrm{VC}(\mathcal{C}_d) = \lfloor (3d+1)/2
  \rfloor$ for $d \ge 1$, correcting $\lfloor 3(d+1)/2 \rfloor$ in Section 3 (line 346).
- `Papers.arxiv_2104_07136.erratum2_counterexample_d3`,
  `Papers.arxiv_2104_07136.erratum2_counterexample_odd_ge_three`,
  `Papers.arxiv_2104_07136.erratum2_repaired`:
  counterexamples for odd $d \ge 3$ and sharp repaired evaluation of
  $\mathrm{VC}(\mathcal{D}_d)$ ($\mathrm{VC}(\mathcal{D}_1) = 2$ and
  $\mathrm{VC}(\mathcal{D}_d) = \lfloor 3d/2 \rfloor$ for all $d \ge 2$), correcting the
  unlabelled Proposition in Section 3 (lines 351–352).
- `Papers.arxiv_2104_07136.erratum3_counterexample`,
  `Papers.arxiv_2104_07136.erratum3_repaired`:
  $2$-point counterexample showing $d(A \setminus \{x_0\}, C) = 0$ when $C$ contains another point
  of $A$, together with the positive separation $d(A \setminus C, C) > 0$ for finite $A$ and closed
  $C$ with $A \setminus C \neq \emptyset$ and $C \neq \emptyset$, correcting the proof of
  Proposition 2 (``, Section 2, line 241).

## Source correspondence

Corresponds to `arxiv.tex` (arXiv:2104.07136, 2021-04-14):
- Section 3 (display equation, line 346): `erratum1_counterexample_d1`,
  `erratum1_counterexample_all`, `erratum1_repaired`.
- Section 3 (unlabelled Proposition, lines 351–352): `erratum2_counterexample_d3`,
  `erratum2_counterexample_odd_ge_three`, `erratum2_repaired`.
- Section 2 (proof of Proposition 2, ``, line 241):
  `erratum3_counterexample`, `erratum3_repaired`.

## Formalization Notes

Documents and resolves the three compiled-source discrepancies in `arxiv.tex`:
1. Section 3 (line 346): the comparison display prints $\lfloor 3(d+1)/2 \rfloor$ instead of
   $\lfloor (3d+1)/2 \rfloor$ for $\mathrm{VC}(\mathcal{C}_d)$, which overstates the value by $1$
   for every $d \ge 1$.
2. Section 3 (lines 351–352): the unlabelled Proposition states
   $\mathrm{VC}(\mathcal{D}_d) = (3d+1)/2$ for every odd $d \ge 1$; while this holds at $d = 1$
   ($\mathrm{VC}(\mathcal{D}_1) = 2$), for every odd $d \ge 3$ one has
   $\mathrm{VC}(\mathcal{D}_d) = \lfloor 3d/2 \rfloor = (3d-1)/2$ (e.g., $4$ rather than $5$ at
   $d = 3$), and for all $d \ge 2$ one has $\mathrm{VC}(\mathcal{D}_d) = \lfloor 3d/2 \rfloor$.
3. Section 2 (``, line 241): in the proof of Proposition 2 for
   $\mathcal{C}_d$, the text asserts $d(A \setminus \{\mathbf{x}\}, C_j) > 0$ whenever
   $\mathbf{x} \in C_j$; whenever $C_j$ contains another element of $A$ (for instance when
   $C_j \cap A = A$ and $|A| \ge 2$), $(A \setminus \{\mathbf{x}\}) \cap C_j \neq \emptyset$ and
   the distance is $0$, whereas $d(A \setminus C_j, C_j) > 0$ holds whenever
   $A \setminus C_j \neq \emptyset$ and $C_j \neq \emptyset$.
-/

@[expose] public section

namespace Papers.arxiv_2104_07136

open ProbabilityTheory

/-! ### 1. Erratum 1: Comparison Display for $\mathrm{VC}(\mathcal{C}_d)$ (Section 3, line 346) -/

section Erratum1

/-- Repaired VC-dimension identity: for every $d \ge 1$, the VC dimension of closed balls in
$\ell_\infty^d$ equals $\lfloor (3d + 1) / 2 \rfloor$. -/
theorem erratum1_repaired (d : ℕ) (hd : 1 ≤ d) :
    vcDim (linftyBallClass d) = (((3 * d + 1) / 2 : ℕ) : ℕ∞) := by
  rcases eq_or_lt_of_le hd with rfl | hd2
  · simpa using vcDim_linftyBallClass_one
  · rw [vcDim_linftyBallClass_eq_vcDim_degenerateBallZeroClass_add_two hd2,
      vcDim_degenerateBallZeroClass_eq]
    norm_cast
    omega

/-- Counterexample at $d = 1$ refuting the formula $\lfloor 3(d + 1) / 2 \rfloor$ for
$\mathrm{VC}(\mathcal{C}_d)$:
$\mathrm{VC}(\mathcal{C}_1) = 2 \neq 3 = \lfloor 3(1 + 1) / 2 \rfloor$. -/
theorem erratum1_counterexample_d1 :
    vcDim (linftyBallClass 1) ≠ (((3 * (1 + 1) / 2 : ℕ) : ℕ∞)) := by
  rw [vcDim_linftyBallClass_one]
  norm_num

/-- All-dimensions counterexample refuting the formula $\lfloor 3(d + 1) / 2 \rfloor$ for
$\mathrm{VC}(\mathcal{C}_d)$: for every $d \ge 1$,
$\mathrm{VC}(\mathcal{C}_d) \neq \lfloor 3(d + 1) / 2 \rfloor$. -/
theorem erratum1_counterexample_all (d : ℕ) (hd : 1 ≤ d) :
    vcDim (linftyBallClass d) ≠ (((3 * (d + 1) / 2 : ℕ) : ℕ∞)) := by
  rw [erratum1_repaired d hd]
  intro h
  norm_cast at h
  omega

end Erratum1

/-! ### 2. Erratum 2: Exact Evaluation of $\mathrm{VC}(\mathcal{D}_d)$
(Section 3, lines 351–352) -/

section Erratum2

/-- Counterexample at $d = 3$ refuting the formula $(3d + 1) / 2$ for $\mathrm{VC}(\mathcal{D}_d)$
at odd dimensions: $\mathrm{VC}(\mathcal{D}_3) = 4 \neq 5 = (3 \cdot 3 + 1) / 2$. -/
theorem erratum2_counterexample_d3 :
    vcDim (degenerateBallClass 3) ≠ (((3 * 3 + 1) / 2 : ℕ) : ℕ∞) := by
  rw [vcDim_degenerateBallClass_eq_of_two_le (by omega)]
  norm_num

/-- Counterexample for every odd $d \ge 3$ refuting the formula $(3d + 1) / 2$ for
$\mathrm{VC}(\mathcal{D}_d)$: $\mathrm{VC}(\mathcal{D}_d) \neq (3d + 1) / 2$. -/
theorem erratum2_counterexample_odd_ge_three (d : ℕ) (hd : 3 ≤ d) (hodd : Odd d) :
    vcDim (degenerateBallClass d) ≠ (((3 * d + 1) / 2 : ℕ) : ℕ∞) := by
  rw [vcDim_degenerateBallClass_eq_of_two_le (by omega)]
  obtain ⟨k, rfl⟩ := hodd
  intro h
  norm_cast at h
  omega

/-- Sharp evaluation of $\mathrm{VC}(\mathcal{D}_d)$ across all positive dimensions:
$\mathrm{VC}(\mathcal{D}_1) = 2$ and $\mathrm{VC}(\mathcal{D}_d) = \lfloor 3d / 2 \rfloor$ for
every $d \ge 2$ (both even and odd). -/
theorem erratum2_repaired :
    vcDim (degenerateBallClass 1) = 2 ∧
      ∀ d : ℕ, 2 ≤ d → vcDim (degenerateBallClass d) = ((3 * d / 2 : ℕ) : ℕ∞) :=
  ⟨vcDim_degenerateBallClass_one, fun _ hd ↦ vcDim_degenerateBallClass_eq_of_two_le hd⟩

end Erratum2

/-! ### 3. Erratum 3: Set Separation in Proposition 2 (Section 2, line 241) -/

section Erratum3

private lemma mem_closedBall_linfty_one_iff {c x : LinftySpace 1} {r : ℝ} (hr : 0 ≤ r) :
    x ∈ Metric.closedBall c r ↔ |x 0 - c 0| ≤ r := by
  rw [mem_closedBall_linfty_iff hr]
  exact ⟨fun h ↦ h 0, fun h i ↦ (Fin.eq_zero i).symm ▸ h⟩

private lemma pair_inter_eq_of_iff {α : Type*} {x₀ x₁ : α} {C T : Set α}
    (hT : T ⊆ ({x₀, x₁} : Set α)) (hx₀ : x₀ ∈ C ↔ x₀ ∈ T) (hx₁ : x₁ ∈ C ↔ x₁ ∈ T) :
    ({x₀, x₁} : Set α) ∩ C = T := by
  ext z
  simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨rfl | rfl, hzC⟩
    · exact hx₀.mp hzC
    · exact hx₁.mp hzC
  · intro hzT
    rcases hT hzT with rfl | rfl
    · exact ⟨Or.inl rfl, hx₀.mpr hzT⟩
    · exact ⟨Or.inr rfl, hx₁.mpr hzT⟩

private lemma shattersSet_linftyBallClass_pair_zero_one :
    let x₀ : LinftySpace 1 := WithLp.toLp ⊤ ![0]
    let x₁ : LinftySpace 1 := WithLp.toLp ⊤ ![1]
    ShattersSet (linftyBallClass 1) ({x₀, x₁} : Set (LinftySpace 1)) := by
  intro x₀ x₁ T hT
  by_cases hx₀ : x₀ ∈ T <;> by_cases hx₁ : x₁ ∈ T
  · let c : LinftySpace 1 := WithLp.toLp ⊤ ![1 / 2]
    refine ⟨Metric.closedBall c (1 / 2), closedBall_mem_linftyBallClass c (by norm_num),
      pair_inter_eq_of_iff hT ?_ ?_⟩
    · rw [mem_closedBall_linfty_one_iff (by norm_num)]
      simp [x₀, c, hx₀]
    · rw [mem_closedBall_linfty_one_iff (by norm_num)]
      simp [x₁, c, hx₁]
      norm_num
  · refine ⟨Metric.closedBall x₀ 0, closedBall_mem_linftyBallClass x₀ le_rfl,
      pair_inter_eq_of_iff hT ?_ ?_⟩
    · rw [mem_closedBall_linfty_one_iff le_rfl]
      simp [x₀, hx₀]
    · rw [mem_closedBall_linfty_one_iff le_rfl]
      simp [x₀, x₁, hx₁]
  · refine ⟨Metric.closedBall x₁ 0, closedBall_mem_linftyBallClass x₁ le_rfl,
      pair_inter_eq_of_iff hT ?_ ?_⟩
    · rw [mem_closedBall_linfty_one_iff le_rfl]
      simp [x₀, x₁, hx₀]
    · rw [mem_closedBall_linfty_one_iff le_rfl]
      simp [x₁, hx₁]
  · let c : LinftySpace 1 := WithLp.toLp ⊤ ![2]
    refine ⟨Metric.closedBall c 0, closedBall_mem_linftyBallClass c le_rfl,
      pair_inter_eq_of_iff hT ?_ ?_⟩
    · rw [mem_closedBall_linfty_one_iff le_rfl]
      simp [x₀, c, hx₀]
    · rw [mem_closedBall_linfty_one_iff le_rfl]
      simp [x₁, c, hx₁]
      norm_num

/-- Counterexample showing that $d(A \setminus \{x_0\}, C) = 0$ can occur for a
$\mathcal{C}_1$-shattered finite set $A = \{0, 1\} \subset \ell_\infty^1$, $x_0 = 0 \in A$, and
$C = \overline{B}(1/2, 1/2) \in \mathcal{C}_1$ satisfying $x_0 \in C$, $A \cap C = A$,
$(A \setminus \{x_0\}) \neq \emptyset$, and $C \neq \emptyset$. -/
theorem erratum3_counterexample :
    let x₀ : LinftySpace 1 := WithLp.toLp ⊤ ![0]
    let x₁ : LinftySpace 1 := WithLp.toLp ⊤ ![1]
    let A : Finset (LinftySpace 1) := {x₀, x₁}
    let C : Set (LinftySpace 1) := Metric.closedBall (WithLp.toLp ⊤ ![1 / 2]) (1 / 2)
    ShattersSet (linftyBallClass 1) (A : Set (LinftySpace 1)) ∧
      x₀ ∈ A ∧
      C ∈ linftyBallClass 1 ∧
      x₀ ∈ C ∧
      (A : Set (LinftySpace 1)) ∩ C = (A : Set (LinftySpace 1)) ∧
      ((A : Set (LinftySpace 1)) \ {x₀}).Nonempty ∧
      C.Nonempty ∧
      sInf { dist a y | (a ∈ (A : Set (LinftySpace 1)) \ {x₀}) (y ∈ C) } = 0 := by
  intro x₀ x₁ A C
  have hx₀₁ : x₀ ≠ x₁ := by
    intro h
    have h0 := congrArg (fun v : LinftySpace 1 ↦ v 0) h
    simp [x₀, x₁] at h0
  have hx₀C : x₀ ∈ C := by
    rw [mem_closedBall_linfty_one_iff (by norm_num)]
    simp [x₀]
  have hx₁C : x₁ ∈ C := by
    rw [mem_closedBall_linfty_one_iff (by norm_num)]
    simp [x₁]
    norm_num
  have hx₁_diff : x₁ ∈ (A : Set (LinftySpace 1)) \ {x₀} := by
    refine ⟨?_, ?_⟩
    · simp [A]
    · simpa [Set.mem_singleton_iff] using hx₀₁.symm
  refine ⟨?_, ?_, ?_, hx₀C, ?_, ⟨x₁, hx₁_diff⟩, ⟨x₀, hx₀C⟩, ?_⟩
  · simpa [A] using shattersSet_linftyBallClass_pair_zero_one
  · simp [A]
  · exact closedBall_mem_linftyBallClass _ (by norm_num)
  · refine Set.inter_eq_left.mpr fun z hz ↦ ?_
    simp only [A, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · exact hx₀C
    · exact hx₁C
  · let S : Set ℝ := { dist a y | (a ∈ (A : Set (LinftySpace 1)) \ {x₀}) (y ∈ C) }
    have h0mem : (0 : ℝ) ∈ S := ⟨x₁, hx₁_diff, x₁, hx₁C, dist_self x₁⟩
    have hlb : (0 : ℝ) ∈ lowerBounds S := by
      rintro _ ⟨a, _, y, _, rfl⟩
      exact dist_nonneg
    exact le_antisymm (csInf_le ⟨0, hlb⟩ h0mem) (le_csInf ⟨0, h0mem⟩ hlb)

/-- Positive set-separation bound: for any dimension $d \in \mathbb{N}$, finite
$A \subset \ell_\infty^d$, and closed $C \subseteq \ell_\infty^d$ with $A \setminus C \neq
\emptyset$ and $C \neq \emptyset$, the distance $d(A \setminus C, C)$ is strictly positive. -/
theorem erratum3_repaired {d : ℕ} {A : Finset (LinftySpace d)} {C : Set (LinftySpace d)}
    (hCcl : IsClosed C) (hdiff : ((A : Set (LinftySpace d)) \ C).Nonempty)
    (hCne : C.Nonempty) :
    0 < sInf { dist a y | (a ∈ (A : Set (LinftySpace d)) \ C) (y ∈ C) } := by
  classical
  let B : Finset (LinftySpace d) := A.filter (fun a ↦ a ∉ C)
  have hB_mem : ∀ {a : LinftySpace d}, a ∈ B ↔ a ∈ (A : Set (LinftySpace d)) \ C := by
    intro a
    simp [B, Finset.mem_filter]
  obtain ⟨a₀, ha₀_diff⟩ := hdiff
  have hBne : B.Nonempty := ⟨a₀, hB_mem.mpr ha₀_diff⟩
  obtain ⟨a₁, ha₁B, ha₁_min⟩ := B.exists_min_image (fun a ↦ Metric.infDist a C) hBne
  have ha₁_notC : a₁ ∉ C := (hB_mem.mp ha₁B).2
  have hpos : 0 < Metric.infDist a₁ C := (hCcl.notMem_iff_infDist_pos hCne).mp ha₁_notC
  obtain ⟨y₀, hy₀C⟩ := hCne
  have hSne : ({ dist a y | (a ∈ (A : Set (LinftySpace d)) \ C) (y ∈ C) } : Set ℝ).Nonempty :=
    ⟨dist a₀ y₀, a₀, ha₀_diff, y₀, hy₀C, rfl⟩
  have hle : Metric.infDist a₁ C ≤
      sInf { dist a y | (a ∈ (A : Set (LinftySpace d)) \ C) (y ∈ C) } := by
    refine le_csInf hSne ?_
    rintro _ ⟨a, ha_diff, y, hyC, rfl⟩
    exact (ha₁_min a (hB_mem.mpr ha_diff)).trans (Metric.infDist_le_dist_of_mem hyC)
  exact hpos.trans_le hle

end Erratum3

end Papers.arxiv_2104_07136
