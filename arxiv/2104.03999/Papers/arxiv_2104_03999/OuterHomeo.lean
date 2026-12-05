module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: JOZEF BOBOK, JERNEJ ČINČ, PIOTR OPROCHA,
   SERGE TROUBETZKOY, "S-limit shadowing is generic for continuous Lebesgue measure-preserving
   circle maps", arXiv:2104.03999, https://arxiv.org/abs/2104.03999, DOI:
   https://doi.org/10.1017/etds.2021.112. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_03999.CircleMeasureMaps
public import Papers.arxiv_2104_03999.DenseFamily

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Cardinality
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Outer Homeomorphism Structure and Explicit Piecewise Formula (`arXiv:2104.03999`)

Periodic extension `outerHomeoPeriodic`, lifted composition `hCompLift` (`\tilde G` in Lemma 13),
minimal non-differentiability subdivision `InTildeF0Data` for `InTildeF0` lifts, and the
explicit piecewise linear formula, continuity, and strict monotonicity of `outerHomeo` on `[0, 1]`,
proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2104_03999.outerHomeoPeriodic`,
  `Papers.arxiv_2104_03999.hCompLift`: 1-equivariant outer homeomorphism extension and lifted
  composition $x \mapsto h(F(x)) + \tilde F(x) - F(x)$.
- `Papers.arxiv_2104_03999.InTildeF0Data`, `Papers.arxiv_2104_03999.InTildeF0.data`:
  minimal non-differentiability subdivision of `[0, 1]` for `F ∈ InTildeF0`, nonzero constant piece
  slopes `M k` with `M 0 = M (Fin.last K)`, no interior integer crossings, and `2 ≤ K`.
- `Papers.arxiv_2104_03999.InTildeF0Data.outerHomeo_formula_on_Icc`,
  `Papers.arxiv_2104_03999.InTildeF0.continuous_outerHomeo`,
  `Papers.arxiv_2104_03999.InTildeF0.strictMonoOn_outerHomeo`,
  `Papers.arxiv_2104_03999.InTildeF0.continuous_hCompLift`: piecewise linear homeomorphism
  properties of `outerHomeo F` and continuity of `hCompLift F`.

## Source correspondence

- `main.tex`:
  - Section 3.2 (Lemma 13):
    `outerHomeoPeriodic`, `hCompLift`, `InTildeF0Data`, `InTildeF0.data`,
    `InTildeF0.continuous_outerHomeo`, `InTildeF0.strictMonoOn_outerHomeo`.
-/

public section

namespace Papers.arxiv_2104_03999

open Dynamics Filter MeasureTheory Set
open scoped Topology

section OuterHomeoPeriodicAndComposition

/-- `1`-equivariant periodic extension of `outerHomeo F` from `[0, 1]` to `ℝ`. -/
noncomputable def outerHomeoPeriodic (F : ℝ → ℝ) (y : ℝ) : ℝ :=
  periodicLiftExt (outerHomeo F) 1 y

/-- Definitional equality for `outerHomeoPeriodic`. -/
lemma outerHomeoPeriodic_def (F : ℝ → ℝ) (y : ℝ) :
    outerHomeoPeriodic F y = periodicLiftExt (outerHomeo F) 1 y := by
  rfl

/-- At `0`, `outerHomeo F 0 = 0`. -/
lemma outerHomeo_zero (F : ℝ → ℝ) : outerHomeo F 0 = 0 :=
  outerHomeo_of_le_zero F le_rfl

/-- At `1`, `outerHomeo F 1 = 1`. -/
lemma outerHomeo_one (F : ℝ → ℝ) : outerHomeo F 1 = 1 :=
  outerHomeo_of_one_le F le_rfl

/-- `outerHomeoPeriodic F` shifts by `1` under `y ↦ y + 1`. -/
@[simp]
lemma outerHomeoPeriodic_add_one (F : ℝ → ℝ) (y : ℝ) :
    outerHomeoPeriodic F (y + 1) = outerHomeoPeriodic F y + 1 := by
  rw [outerHomeoPeriodic_def, outerHomeoPeriodic_def, periodicLiftExt_add_one]
  norm_num

/-- `outerHomeoPeriodic F` shifts by `k` under `y ↦ y + k` for any integer `k`. -/
theorem outerHomeoPeriodic_add_int (F : ℝ → ℝ) (y : ℝ) (k : ℤ) :
    outerHomeoPeriodic F (y + k) = outerHomeoPeriodic F y + k := by
  rw [outerHomeoPeriodic_def, outerHomeoPeriodic_def, periodicLiftExt_add_int]
  norm_num

/-- On `[0, 1]`, `outerHomeoPeriodic F` agrees with `outerHomeo F`. -/
theorem outerHomeoPeriodic_eq_of_mem_Icc (F : ℝ → ℝ) {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    outerHomeoPeriodic F y = outerHomeo F y := by
  rw [outerHomeoPeriodic_def]
  exact periodicLiftExt_eq_of_mem_Icc (by simp) hy

/-- Lifted composition `hCompLift F x = outerHomeoPeriodic F (F x)`, equal everywhere on `ℝ` to
`outerHomeo F (liftRep F x) + ⌊F x⌋` (`\tilde G` in Lemma 13). -/
noncomputable def hCompLift (F : ℝ → ℝ) (x : ℝ) : ℝ :=
  outerHomeoPeriodic F (F x)

/-- Definitional equality for `hCompLift`. -/
lemma hCompLift_def (F : ℝ → ℝ) (x : ℝ) :
    hCompLift F x = outerHomeoPeriodic F (F x) := by
  rfl

/-- Explicit representative decomposition `hCompLift F x = outerHomeo F (liftRep F x) + ⌊F x⌋`. -/
theorem hCompLift_eq (F : ℝ → ℝ) (x : ℝ) :
    hCompLift F x = outerHomeo F (liftRep F x) + (⌊F x⌋ : ℝ) := by
  rw [hCompLift_def]
  have hFx : F x = liftRep F x + (⌊F x⌋ : ℝ) := by rw [liftRep_def, Int.fract_add_floor]
  conv_lhs => rw [hFx, outerHomeoPeriodic_add_int]
  rw [outerHomeoPeriodic_eq_of_mem_Icc F (Ico_subset_Icc_self (liftRep_mem_Ico F x))]

/-- Integer equivariance of `hCompLift F` with the same degree as `F`. -/
theorem hCompLift_add_one (F : ℝ → ℝ) {d : ℤ} (hdeg : ∀ x : ℝ, F (x + 1) = F x + d) (x : ℝ) :
    hCompLift F (x + 1) = hCompLift F x + d := by
  rw [hCompLift_def, hdeg x, outerHomeoPeriodic_add_int, hCompLift_def]

end OuterHomeoPeriodicAndComposition

section NonDiffSubdivisionAndFormula

/-- Minimal non-differentiability subdivision and piecewise affine data on `[0, 1]` extracted
from a lift `F ∈ InTildeF0`. -/
structure InTildeF0Data (F : ℝ → ℝ) where
  /-- Topological degree `F (x + 1) - F x`. -/
  d : ℤ
  /-- Integer equivariance `F (x + 1) = F x + d`. -/
  hdeg : ∀ x : ℝ, F (x + 1) = F x + d
  /-- Continuity of `F`. -/
  hcont : Continuous F
  /-- Number of interior non-differentiability points in `(0, 1)` (`≥ 2`). -/
  K : ℕ
  /-- At least two interior kinks in `(0, 1)`. -/
  two_le_K : 2 ≤ K
  /-- Minimal strict subdivision of `[0, 1]` containing `0`, `1`, and `nonDiffSet F ∩ [0, 1]`. -/
  p : Fin (K + 2) → ℝ
  /-- Strict interval subdivision of `[0, 1]`. -/
  hp_sub : Order.IsStrictIntervalSubdivision p 0 1
  /-- `F` is affine with nonzero slope `M k` on each cell `[p k.castSucc, p k.succ]`. -/
  M : Fin (K + 1) → ℝ
  /-- Every cell slope `M k` is nonzero. -/
  hM_ne : ∀ k : Fin (K + 1), M k ≠ 0
  /-- Affine representation on each closed cell. -/
  haff : ∀ k : Fin (K + 1), ∀ x ∈ Set.Icc (p k.castSucc) (p k.succ),
    F x = F (p k.castSucc) + M k * (x - p k.castSucc)
  /-- Boundary slopes at `0` and `1` agree. -/
  hM_wrap : M 0 = M (Fin.last K)
  /-- Differentiability at `0` with derivative `M 0`. -/
  hdiff_zero : DifferentiableAt ℝ F 0 ∧ deriv F 0 = M 0
  /-- Differentiability at `1` with derivative `M 0`. -/
  hdiff_one : DifferentiableAt ℝ F 1 ∧ deriv F 1 = M 0
  /-- Every interior node belongs to `nonDiffSet F ∩ [0, 1]`. -/
  hnode_nd : ∀ j : Fin K, p j.succ.castSucc ∈ nonDiffSet F ∩ Set.Icc (0 : ℝ) 1
  /-- Exact characterization of `nonDiffSet F ∩ [0, 1]`. -/
  hnd_range : nonDiffSet F ∩ Set.Icc (0 : ℝ) 1 = Set.range (fun j : Fin K ↦ p j.succ.castSucc)
  /-- All interior nodes lie in `qPiSet`. -/
  hp_qPi : ∀ j : Fin K, p j.succ.castSucc ∈ qPiSet
  /-- `nonDiffSet F ∩ [0, 1]` equals `{x ∈ [0, 1) | liftRep F x ∈ S}`. -/
  hnd_S : nonDiffSet F ∩ Set.Icc (0 : ℝ) 1 =
    {x ∈ Set.Ico (0 : ℝ) 1 |
      liftRep F x ∈ ({0} ∪ liftRep F '' (turningSet F ∩ Set.Icc (0 : ℝ) 1))}
  /-- Surjectivity on `[0, 1)`. -/
  hliftRep_img : liftRep F '' Set.Ico (0 : ℝ) 1 = Set.Ico (0 : ℝ) 1
  /-- `liftRep F 0 = liftRep F 1` lies in `(0, 1) \ S`. -/
  hlr0_mem : liftRep F 0 ∈ Set.Ioo (0 : ℝ) 1 ∧
    liftRep F 0 ∉ ({0} ∪ liftRep F '' (turningSet F ∩ Set.Icc (0 : ℝ) 1))
  /-- Constant floor `n k` on each open cell `(p k.castSucc, p k.succ)`. -/
  n : Fin (K + 1) → ℤ
  /-- Open cells do not cross integer heights. -/
  hnoInt : ∀ k : Fin (K + 1),
    F '' Set.Ioo (p k.castSucc) (p k.succ) ⊆ Set.Ioo (n k : ℝ) ((n k : ℝ) + 1)

namespace InTildeF0Data

/-- Fractional left height `F (p k.castSucc) - n k` on cell `k`. -/
noncomputable def c {F : ℝ → ℝ} (D : InTildeF0Data F) (k : Fin (D.K + 1)) : ℝ :=
  F (D.p k.castSucc) - D.n k

lemma c_def {F : ℝ → ℝ} (D : InTildeF0Data F) (k : Fin (D.K + 1)) :
    D.c k = F (D.p k.castSucc) - D.n k := by rfl

/-- Fractional right height `F (p k.succ) - n k` on cell `k`. -/
noncomputable def dv {F : ℝ → ℝ} (D : InTildeF0Data F) (k : Fin (D.K + 1)) : ℝ :=
  F (D.p k.succ) - D.n k

lemma dv_def {F : ℝ → ℝ} (D : InTildeF0Data F) (k : Fin (D.K + 1)) :
    D.dv k = F (D.p k.succ) - D.n k := by rfl

/-- Lower endpoint `min (c k) (dv k)` of the `k`-th fractional image interval. -/
noncomputable def a {F : ℝ → ℝ} (D : InTildeF0Data F) (k : Fin (D.K + 1)) : ℝ :=
  min (D.c k) (D.dv k)

lemma a_def {F : ℝ → ℝ} (D : InTildeF0Data F) (k : Fin (D.K + 1)) :
    D.a k = min (D.c k) (D.dv k) := by rfl

/-- Upper endpoint `max (c k) (dv k)` of the `k`-th fractional image interval. -/
noncomputable def b {F : ℝ → ℝ} (D : InTildeF0Data F) (k : Fin (D.K + 1)) : ℝ :=
  max (D.c k) (D.dv k)

lemma b_def {F : ℝ → ℝ} (D : InTildeF0Data F) (k : Fin (D.K + 1)) :
    D.b k = max (D.c k) (D.dv k) := by rfl

end InTildeF0Data

private lemma finite_nonDiff_of_pa {F : ℝ → ℝ} {N : ℕ} {s : Fin (N + 2) → ℝ}
    {m : Fin (N + 1) → ℝ} (hs : Order.IsStrictIntervalSubdivision s 0 1)
    (haff : ∀ k : Fin (N + 1), m k ≠ 0 ∧
      ∀ x ∈ Set.Icc (s k.castSucc) (s k.succ), F x = F (s k.castSucc) + m k * (x - s k.castSucc)) :
    nonDiffSet F ∩ Set.Icc (0 : ℝ) 1 ⊆ insert 1 (Set.range s) := by
  intro x ⟨hxnd, hx01⟩
  by_cases hx1 : x = 1
  · exact hx1 ▸ Set.mem_insert _ _
  · obtain ⟨k, hkx, _⟩ :=
      hs.isIntervalSubdivision.existsUnique_mem_Ico ⟨hx01.1, lt_of_le_of_ne hx01.2 hx1⟩
    by_cases hxs : x = s k.castSucc
    · exact Set.mem_insert_of_mem _ ⟨k.castSucc, hxs.symm⟩
    · exfalso
      exact (mem_nonDiffSet_iff.mp hxnd) (differentiableAt_and_deriv_of_affine_Ioo
        ⟨lt_of_le_of_ne hkx.1 (Ne.symm hxs), hkx.2⟩
        (fun t ht ↦ (haff k).2 t (Ioo_subset_Icc_self ht))).1

private lemma affine_on_interval_of_pa {F : ℝ → ℝ} (hFcont : Continuous F)
    {N : ℕ} {s : Fin (N + 2) → ℝ} {m : Fin (N + 1) → ℝ}
    (hs : Order.IsStrictIntervalSubdivision s 0 1)
    (haff : ∀ k : Fin (N + 1), m k ≠ 0 ∧
      ∀ x ∈ Set.Icc (s k.castSucc) (s k.succ), F x = F (s k.castSucc) + m k * (x - s k.castSucc))
    {u v : ℝ} (h0u : 0 ≤ u) (huv : u < v) (hv1 : v ≤ 1)
    (hdiff_open : ∀ x ∈ Set.Ioo u v, DifferentiableAt ℝ F x) :
    ∃ M : ℝ, M ≠ 0 ∧ ∀ x ∈ Set.Icc u v, F x = F u + M * (x - u) := by
  have hxmid : (u + v) / 2 ∈ Set.Ioo u v := ⟨by linarith, by linarith⟩
  have hxmid01 : (u + v) / 2 ∈ Set.Ico (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  obtain ⟨k₀, hk₀, _⟩ := hs.isIntervalSubdivision.existsUnique_mem_Ico hxmid01
  let M : ℝ := deriv F ((u + v) / 2)
  have hM_ne : M ≠ 0 := by
    by_cases heq : (u + v) / 2 = s k₀.castSucc
    · have hk₀_pos : 0 < k₀.val := Fin.pos_of_ne_zero fun h0 ↦ by
        have hzero : (u + v) / 2 = 0 := by
          rw [heq, h0, Fin.castSucc_zero, hs.isIntervalSubdivision.apply_zero]
        linarith
      let p : Fin (N + 1) := ⟨k₀.val - 1, by omega⟩
      have hps : p.succ = k₀.castSucc := Fin.ext (by simp [p]; omega)
      have hd := deriv_at_subdivision_node_local (hps ▸ hs.apply_castSucc_lt_succ p)
        (hs.apply_castSucc_lt_succ k₀) (fun t ht ↦ (haff p).2 t (hps ▸ ht))
        (fun t ht ↦ (haff k₀).2 t ht) (heq ▸ hdiff_open _ hxmid)
      rw [show M = deriv F (s k₀.castSucc) by simp only [M, heq], ← hd.2]
      exact (haff k₀).1
    · have hd := differentiableAt_and_deriv_of_affine_Ioo
        ⟨lt_of_le_of_ne hk₀.1 (Ne.symm heq), hk₀.2⟩
        (fun t ht ↦ (haff k₀).2 t (Ioo_subset_Icc_self ht))
      rw [show M = deriv F ((u + v) / 2) from rfl, hd.2]
      exact (haff k₀).1
  have hloc : IsLocallyConstant (fun x : Set.Ioo u v ↦ deriv F x.1) := by
    rw [IsLocallyConstant.iff_exists_open]
    intro x
    have hx01 : x.1 ∈ Set.Ico (0 : ℝ) 1 := ⟨by linarith [x.2.1], by linarith [x.2.2]⟩
    obtain ⟨k, hkx, _⟩ := hs.isIntervalSubdivision.existsUnique_mem_Ico hx01
    by_cases hxk : x.1 = s k.castSucc
    · have hkpos : 0 < k.val := Fin.pos_of_ne_zero fun h0 ↦ by
        have hzero : x.1 = 0 := by
          rw [hxk, h0, Fin.castSucc_zero, hs.isIntervalSubdivision.apply_zero]
        linarith [x.2.1]
      let p : Fin (N + 1) := ⟨k.val - 1, by omega⟩
      have hps : p.succ = k.castSucc := Fin.ext (by simp [p]; omega)
      have hd := deriv_at_subdivision_node_local (hps ▸ hs.apply_castSucc_lt_succ p)
        (hs.apply_castSucc_lt_succ k) (fun t ht ↦ (haff p).2 t (hps ▸ ht))
        (fun t ht ↦ (haff k).2 t ht) (hxk ▸ hdiff_open x.1 x.2)
      refine ⟨Subtype.val ⁻¹' Set.Ioo (s p.castSucc) (s k.succ),
        isOpen_Ioo.preimage continuous_subtype_val, ⟨?_, ?_⟩, fun y hy ↦ ?_⟩
      · rw [hxk, ← hps]; exact hs.apply_castSucc_lt_succ p
      · rw [hxk]; exact hs.apply_castSucc_lt_succ k
      · rcases lt_trichotomy y.1 (s k.castSucc) with hlt | heq | hgt
        · have hyIoo : y.1 ∈ Set.Ioo (s p.castSucc) (s p.succ) := ⟨hy.1, hps ▸ hlt⟩
          have hdy := (differentiableAt_and_deriv_of_affine_Ioo hyIoo
            (fun t ht ↦ (haff p).2 t (Ioo_subset_Icc_self ht))).2
          rw [hdy, hd.1, ← hxk]
        · rw [heq, ← hxk]
        · have hyIoo : y.1 ∈ Set.Ioo (s k.castSucc) (s k.succ) := ⟨hgt, hy.2⟩
          have hdy := (differentiableAt_and_deriv_of_affine_Ioo hyIoo
            (fun t ht ↦ (haff k).2 t (Ioo_subset_Icc_self ht))).2
          rw [hdy, hd.2, ← hxk]
    · have hxIoo : x.1 ∈ Set.Ioo (s k.castSucc) (s k.succ) :=
        ⟨lt_of_le_of_ne hkx.1 (Ne.symm hxk), hkx.2⟩
      have hdx := (differentiableAt_and_deriv_of_affine_Ioo hxIoo
        (fun t ht ↦ (haff k).2 t (Ioo_subset_Icc_self ht))).2
      refine ⟨Subtype.val ⁻¹' Set.Ioo (s k.castSucc) (s k.succ),
        isOpen_Ioo.preimage continuous_subtype_val, hxIoo, fun y hy ↦ ?_⟩
      have hdy := (differentiableAt_and_deriv_of_affine_Ioo hy
        (fun t ht ↦ (haff k).2 t (Ioo_subset_Icc_self ht))).2
      rw [hdy, hdx]
  have hderiv_const : ∀ x ∈ Set.Ioo u v, deriv F x = M := fun x hx ↦
    have : PreconnectedSpace (Set.Ioo u v) := Subtype.preconnectedSpace isPreconnected_Ioo
    hloc.apply_eq_of_preconnectedSpace ⟨x, hx⟩ ⟨(u + v) / 2, hxmid⟩
  let g : ℝ → ℝ := fun x ↦ F ((u + v) / 2) + M * (x - (u + v) / 2)
  have hg_cont : Continuous g := by dsimp only [g]; fun_prop
  have hg_diff : DifferentiableOn ℝ g (Set.Ioo u v) := fun x _ ↦
    ((hasDerivAt_affine_local (F ((u + v) / 2)) M ((u + v) / 2) x).differentiableAt
      ).differentiableWithinAt
  have hg_deriv : ∀ x ∈ Set.Ioo u v, deriv g x = M := fun x _ ↦
    (hasDerivAt_affine_local (F ((u + v) / 2)) M ((u + v) / 2) x).deriv
  have heq_Ioo : Set.EqOn F g (Set.Ioo u v) := isOpen_Ioo.eqOn_of_deriv_eq isPreconnected_Ioo
    (fun x hx ↦ (hdiff_open x hx).differentiableWithinAt) hg_diff
    (fun x hx ↦ (hderiv_const x hx).trans (hg_deriv x hx).symm) hxmid (by simp [g])
  have heq_Icc : Set.EqOn F g (Set.Icc u v) := by
    have hsub : Set.Ioo u v ⊆ {x : ℝ | F x = g x} := heq_Ioo
    have hcl := (isClosed_eq hFcont hg_cont).closure_subset_iff.mpr hsub
    rw [closure_Ioo huv.ne] at hcl
    exact hcl
  have hFu : F u = F ((u + v) / 2) + M * (u - (u + v) / 2) := heq_Icc ⟨le_rfl, huv.le⟩
  refine ⟨M, hM_ne, fun x hx ↦ ?_⟩
  rw [heq_Icc hx, hFu]
  dsimp only [g]
  ring

private lemma deriv_zero_eq_deriv_one {F : ℝ → ℝ} {d : ℤ}
    (hdeg : ∀ x : ℝ, F (x + 1) = F x + d) (hdiff1 : DifferentiableAt ℝ F 1) :
    DifferentiableAt ℝ F 0 ∧ deriv F 0 = deriv F 1 := by
  have hcomp : HasDerivAt (fun x : ℝ ↦ F (x + 1) - (d : ℝ)) (deriv F 1) 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ t + 1) 1 0 := (hasDerivAt_id' 0).add_const 1
    have h2 : HasDerivAt F (deriv F (0 + 1)) (0 + 1) := by simpa using hdiff1.hasDerivAt
    simpa [mul_one] using ((h2.comp 0 h1).sub_const (d : ℝ))
  have hF0 : HasDerivAt F (deriv F 1) 0 := hcomp.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun x ↦ by dsimp only; rw [hdeg x]; ring)
  exact ⟨hF0.differentiableAt, hF0.deriv⟩

private lemma deriv_eq_of_Icc_affine {F : ℝ → ℝ} {u v M : ℝ} (huv : u < v)
    (haff : ∀ x ∈ Set.Icc u v, F x = F u + M * (x - u)) :
    (DifferentiableAt ℝ F u → deriv F u = M) ∧
    (DifferentiableAt ℝ F v → deriv F v = M) := by
  refine ⟨fun hdu ↦ ?_, fun hdv ↦ ?_⟩
  · have hR : HasDerivWithinAt F M (Set.Icc u v) u :=
      (hasDerivAt_affine_local (F u) M u u).hasDerivWithinAt.congr haff (haff u ⟨le_rfl, huv.le⟩)
    exact (uniqueDiffOn_Icc huv u ⟨le_rfl, huv.le⟩).eq_deriv _ hdu.hasDerivAt.hasDerivWithinAt hR
  · have hL : HasDerivWithinAt F M (Set.Icc u v) v :=
      (hasDerivAt_affine_local (F u) M u v).hasDerivWithinAt.congr haff (haff v ⟨huv.le, le_rfl⟩)
    exact (uniqueDiffOn_Icc huv v ⟨huv.le, le_rfl⟩).eq_deriv _ hdv.hasDerivAt.hasDerivWithinAt hL

private lemma no_int_on_open_cell {F : ℝ → ℝ} (hFcont : Continuous F) {u v : ℝ} (huv : u < v)
    (hno0 : ∀ x ∈ Set.Ioo u v, liftRep F x ≠ 0) :
    ∃ n : ℤ, F '' Set.Ioo u v ⊆ Set.Ioo (n : ℝ) ((n : ℝ) + 1) := by
  let xm : ℝ := (u + v) / 2
  have hxm : xm ∈ Set.Ioo u v := ⟨by dsimp [xm]; linarith, by dsimp [xm]; linarith⟩
  let n : ℤ := ⌊F xm⌋
  have hne_int : F xm ≠ n := fun heq ↦ hno0 xm hxm (by rw [liftRep_def, heq, Int.fract_intCast])
  have hFx_lo : (n : ℝ) < F xm := lt_of_le_of_ne (Int.floor_le (F xm)) hne_int.symm
  have hFx_hi : F xm < (n : ℝ) + 1 := Int.lt_floor_add_one (F xm)
  refine ⟨n, fun y hy ↦ ?_⟩
  rcases hy with ⟨x, hx, rfl⟩
  refine ⟨?_, ?_⟩
  · by_contra! hle
    obtain ⟨w, hw, hFw⟩ := intermediate_value_uIcc hFcont.continuousOn
      (Set.Icc_subset_uIcc (⟨hle, hFx_lo.le⟩ : (n : ℝ) ∈ Set.Icc (F x) (F xm)))
    have hw_Ioo : w ∈ Set.Ioo u v := by
      rcases Set.mem_uIcc.mp hw with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        exact ⟨by linarith [hx.1, hxm.1], by linarith [hx.2, hxm.2]⟩
    exact hno0 w hw_Ioo (by rw [liftRep_def, hFw, Int.fract_intCast])
  · by_contra! hge
    obtain ⟨w, hw, hFw⟩ := intermediate_value_uIcc hFcont.continuousOn
      (Set.Icc_subset_uIcc (⟨hFx_hi.le, hge⟩ : (n : ℝ) + 1 ∈ Set.Icc (F xm) (F x)))
    have hw_Ioo : w ∈ Set.Ioo u v := by
      rcases Set.mem_uIcc.mp hw with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        exact ⟨by linarith [hx.1, hxm.1], by linarith [hx.2, hxm.2]⟩
    exact hno0 w hw_Ioo (by
      rw [liftRep_def, hFw, show (n : ℝ) + 1 = ((n + 1 : ℤ) : ℝ) by push_cast; ring,
        Int.fract_intCast])

/-- Extract the canonical minimal non-differentiability subdivision and piecewise affine data from
any `F ∈ InTildeF0`. -/
noncomputable def InTildeF0.data {F : ℝ → ℝ} (hF : InTildeF0 F) : InTildeF0Data F := by
  classical
  have hF_parts := inTildeF0_iff.mp hF
  have honto_ex := isOntoCircleLift_iff.mp hF_parts.1
  let f_map := Classical.choose honto_ex
  have hf_lift : IsCircleMapLift F f_map := (Classical.choose_spec honto_ex).1
  have hf_surj : Function.Surjective f_map := (Classical.choose_spec honto_ex).2
  have hpa := hF_parts.2.1
  have hnd_eq := hF_parts.2.2.1
  have hnd_sub := hF_parts.2.2.2
  have hcont : Continuous F := hf_lift.continuous_lift
  let d : ℤ := circleLiftDegree F
  have hdeg : ∀ x : ℝ, F (x + 1) = F x + d := hf_lift.map_add_one_eq_add_degree
  have hpa_ex := (isPiecewiseAffineLift_iff.mp hpa).2.2
  let N : ℕ := Classical.choose hpa_ex
  let s : Fin (N + 2) → ℝ := Classical.choose (Classical.choose_spec hpa_ex)
  let m : Fin (N + 1) → ℝ := Classical.choose (Classical.choose_spec (Classical.choose_spec hpa_ex))
  have hs_spec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hpa_ex))
  have hs : Order.IsStrictIntervalSubdivision s 0 1 := hs_spec.1
  have haff := hs_spec.2
  have hnd_fin : (nonDiffSet F ∩ Set.Icc (0 : ℝ) 1).Finite :=
    ((Set.finite_range s).insert 1).subset (finite_nonDiff_of_pa hs haff)
  let E_fin : Finset ℝ := hnd_fin.toFinset
  have hE_mem (x : ℝ) : x ∈ E_fin ↔ x ∈ nonDiffSet F ∩ Set.Icc (0 : ℝ) 1 := hnd_fin.mem_toFinset
  have hnd1 : (1 : ℝ) ∉ nonDiffSet F ∩ Set.Icc (0 : ℝ) 1 := by rw [hnd_eq]; simp
  have hdiff1 : DifferentiableAt ℝ F 1 := by
    by_contra hnd; exact hnd1 ⟨mem_nonDiffSet_iff.mpr hnd, zero_le_one, le_rfl⟩
  have h01_d := deriv_zero_eq_deriv_one hdeg hdiff1
  have hdiff0 := h01_d.1
  have hder01 := h01_d.2
  have hnd0 : (0 : ℝ) ∉ nonDiffSet F ∩ Set.Icc (0 : ℝ) 1 := fun h ↦
    (mem_nonDiffSet_iff.mp h.1) hdiff0
  have hE_Ioo : ∀ x ∈ E_fin, x ∈ Set.Ioo (0 : ℝ) 1 := fun x hx ↦ by
    have h := (hE_mem x).mp hx
    exact ⟨lt_of_le_of_ne h.2.1 fun h0 ↦ hnd0 (h0 ▸ h),
      lt_of_le_of_ne h.2.2 fun h1 ↦ hnd1 (h1 ▸ h)⟩
  have hlr_img : liftRep F '' Set.Ico (0 : ℝ) 1 = Set.Ico (0 : ℝ) 1 :=
    (surjective_iff_liftRep_image_Ico hf_lift).mp hf_surj
  have hx0_ex : ∃ x₀ ∈ nonDiffSet F ∩ Set.Icc (0 : ℝ) 1, liftRep F x₀ = 0 := by
    have h0mem : (0 : ℝ) ∈ liftRep F '' Set.Ico (0 : ℝ) 1 :=
      hlr_img.symm ▸ (⟨le_rfl, zero_lt_one⟩ : (0 : ℝ) ∈ Set.Ico (0 : ℝ) 1)
    let x₀ := Classical.choose h0mem
    have hx₀ := Classical.choose_spec h0mem
    exact ⟨x₀, hnd_eq.symm ▸ ⟨hx₀.1, Or.inl hx₀.2⟩, hx₀.2⟩
  let K : ℕ := E_fin.card
  have hK1 : 1 ≤ K := Finset.card_pos.mpr ⟨hx0_ex.choose, (hE_mem _).mpr hx0_ex.choose_spec.1⟩
  let Q_fin : Finset ℝ := insert 0 (insert 1 E_fin)
  have h0Q : (0 : ℝ) ∈ Q_fin := Finset.mem_insert_self _ _
  have h1Q : (1 : ℝ) ∈ Q_fin := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have h0notE : (0 : ℝ) ∉ E_fin := fun h ↦ (hE_Ioo 0 h).1.ne rfl
  have h1notE : (1 : ℝ) ∉ E_fin := fun h ↦ (hE_Ioo 1 h).2.ne rfl
  have hQcard : Q_fin.card = K + 2 := by
    rw [Finset.card_insert_of_notMem (by simp [h0notE]), Finset.card_insert_of_notMem h1notE]
  let p : Fin (K + 2) → ℝ := Q_fin.orderEmbOfFin hQcard
  have hQ_bounds : ∀ q ∈ Q_fin, (0 : ℝ) ≤ q ∧ q ≤ 1 := fun q hq ↦ by
    simp only [Q_fin, Finset.mem_insert] at hq
    rcases hq with rfl | rfl | hqE
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨zero_le_one, le_rfl⟩
    · exact Ioo_subset_Icc_self (hE_Ioo q hqE)
  have hp0 : p 0 = 0 := by
    have hz : p ⟨0, by omega⟩ = Q_fin.min' ⟨0, h0Q⟩ :=
      Finset.orderEmbOfFin_zero hQcard (by omega)
    exact hz.trans (le_antisymm (Q_fin.min'_le 0 h0Q)
      (Q_fin.le_min' ⟨0, h0Q⟩ 0 fun q hq ↦ (hQ_bounds q hq).1))
  have hplast : p (Fin.last (K + 1)) = 1 := by
    have hl : p ⟨(K + 2) - 1, by omega⟩ = Q_fin.max' ⟨1, h1Q⟩ :=
      Finset.orderEmbOfFin_last hQcard (by omega)
    exact hl.trans (le_antisymm
      (Q_fin.max'_le ⟨1, h1Q⟩ 1 fun q hq ↦ (hQ_bounds q hq).2) (Q_fin.le_max' 1 h1Q))
  have hp_sub : Order.IsStrictIntervalSubdivision p 0 1 :=
    Order.isStrictIntervalSubdivision_iff.mpr
      ⟨(Q_fin.orderEmbOfFin hQcard).strictMono, hp0, hplast⟩
  have hp_range : Set.range p = (Q_fin : Set ℝ) := Finset.range_orderEmbOfFin Q_fin hQcard
  have hnode_nd : ∀ j : Fin K, p j.succ.castSucc ∈ nonDiffSet F ∩ Set.Icc (0 : ℝ) 1 := fun j ↦ by
    have hmem : p j.succ.castSucc ∈ (Q_fin : Set ℝ) := hp_range ▸ Set.mem_range_self _
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp hmem) with h0 | hmem'
    · have h0lt : (0 : Fin (K + 2)) < j.succ.castSucc := Fin.lt_def.mpr (by simp)
      exact absurd h0 (hp0 ▸ (hp_sub.strictMono h0lt).ne')
    · rcases Finset.mem_insert.mp hmem' with h1 | hE
      · have hlt := hp_sub.strictMono (Fin.lt_def.mpr (by
          simp only [Fin.val_castSucc, Fin.val_succ, Fin.val_last]; omega) :
          j.succ.castSucc < Fin.last (K + 1))
        rw [h1, hplast] at hlt
        exact absurd hlt (lt_irrefl 1)
      · exact (hE_mem _).mp hE
  have hnd_range :
      nonDiffSet F ∩ Set.Icc (0 : ℝ) 1 = Set.range (fun j : Fin K ↦ p j.succ.castSucc) := by
    ext x
    constructor
    · intro hx
      have hmem : x ∈ Set.range p := hp_range ▸ Finset.mem_coe.mpr
        (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ((hE_mem x).mpr hx)))
      obtain ⟨i, rfl⟩ := hmem
      have hi0 : i ≠ 0 := fun h0 ↦ hnd0 (by rw [h0, hp0] at hx; exact hx)
      have hil : i ≠ Fin.last (K + 1) := fun hl ↦ hnd1 (by rw [hl, hplast] at hx; exact hx)
      refine ⟨⟨i.val - 1, by have := Fin.val_lt_last hil; omega⟩, ?_⟩
      exact congrArg p (Fin.ext (by simp; have := Fin.pos_of_ne_zero hi0; omega))
    · rintro ⟨j, rfl⟩; exact hnode_nd j
  have hopen_diff : ∀ k : Fin (K + 1), ∀ x ∈ Set.Ioo (p k.castSucc) (p k.succ),
      DifferentiableAt ℝ F x := fun k x hx ↦ by
    by_contra hnd
    have hxIcc : x ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨(hp_sub.isIntervalSubdivision.mem_Icc k.castSucc).1.trans hx.1.le,
       hx.2.le.trans (hp_sub.isIntervalSubdivision.mem_Icc k.succ).2⟩
    obtain ⟨j, hj⟩ := hnd_range.subset ⟨mem_nonDiffSet_iff.mpr hnd, hxIcc⟩
    have hlt1 := hp_sub.strictMono.lt_iff_lt.mp (hj ▸ hx.1)
    have hlt2 := hp_sub.strictMono.lt_iff_lt.mp (hj ▸ hx.2)
    simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at hlt1 hlt2
    omega
  have hpiece : ∀ k : Fin (K + 1),
      ∃ M : ℝ, M ≠ 0 ∧ ∀ x ∈ Set.Icc (p k.castSucc) (p k.succ),
        F x = F (p k.castSucc) + M * (x - p k.castSucc) := fun k ↦
    affine_on_interval_of_pa hcont hs haff (hp_sub.isIntervalSubdivision.mem_Icc k.castSucc).1
      (hp_sub.apply_castSucc_lt_succ k) (hp_sub.isIntervalSubdivision.mem_Icc k.succ).2
      (hopen_diff k)
  let M : Fin (K + 1) → ℝ := fun k ↦ Classical.choose (hpiece k)
  have hM_ne : ∀ k : Fin (K + 1), M k ≠ 0 := fun k ↦ (Classical.choose_spec (hpiece k)).1
  have hM_aff : ∀ k : Fin (K + 1), ∀ x ∈ Set.Icc (p k.castSucc) (p k.succ),
      F x = F (p k.castSucc) + M k * (x - p k.castSucc) :=
    fun k ↦ (Classical.choose_spec (hpiece k)).2
  have hdz0 : deriv F 0 = M 0 := by
    have hp01 : (0 : ℝ) < p (0 : Fin (K + 1)).succ := by
      rw [← hp0]; exact hp_sub.apply_castSucc_lt_succ 0
    exact (deriv_eq_of_Icc_affine hp01
      (fun x hx ↦ by simpa [hp0] using hM_aff 0 x (by simpa [hp0] using hx))).1 hdiff0
  have hd1l : deriv F 1 = M (Fin.last K) := by
    have hpl : p (Fin.last K).castSucc < 1 := by
      rw [← hplast, ← Fin.succ_last K]; exact hp_sub.apply_castSucc_lt_succ (Fin.last K)
    exact (deriv_eq_of_Icc_affine hpl fun x hx ↦ hM_aff (Fin.last K) x
      ⟨hx.1, hx.2.trans_eq (by rw [Fin.succ_last, hplast])⟩).2 hdiff1
  have hM_wrap : M 0 = M (Fin.last K) := hdz0.symm.trans (hder01.trans hd1l)
  have hK2 : 2 ≤ K := by
    by_contra hlt
    have hKeq : K = 1 := by omega
    let i1 : Fin (K + 2) := ⟨1, by omega⟩
    let j0 : Fin (K + 1) := 0
    let j1 : Fin (K + 1) := Fin.last K
    have hj0s : j0.succ = i1 := Fin.ext (by simp [j0, i1])
    have hj1c : j1.castSucc = i1 := Fin.ext (by simp [j1, i1, hKeq])
    have hj1s : j1.succ = Fin.last (K + 1) := Fin.succ_last K
    have hp_lt1 : 0 < p i1 := hp0 ▸ hp_sub.strictMono (Fin.lt_def.mpr (by simp [i1]))
    have hp_lt2 : p i1 < 1 :=
      hplast ▸ hp_sub.strictMono (Fin.lt_def.mpr (by simp [i1, hKeq]))
    have hM01 : M j0 = M j1 := hM_wrap
    have hL : ∀ x ∈ Set.Icc (0 : ℝ) (p i1), F x = F 0 + M j0 * x := fun x hx ↦ by
      have hx' : x ∈ Set.Icc (p j0.castSucc) (p j0.succ) := by
        simpa [j0, hp0, hj0s] using hx
      have h := hM_aff j0 x hx'
      simpa [j0, hp0] using h
    have hFp1 : F (p i1) = F 0 + M j0 * p i1 := hL (p i1) ⟨hp_lt1.le, le_rfl⟩
    have hR : ∀ x ∈ Set.Icc (p i1) 1, F x = F 0 + M j0 * x := fun x hx ↦ by
      have hx' : x ∈ Set.Icc (p j1.castSucc) (p j1.succ) := by
        simpa [hj1c, hj1s, hplast] using hx
      have h := hM_aff j1 x hx'
      rw [hj1c] at h
      rw [h, ← hM01, hFp1]; ring
    have hdiff_p1 : DifferentiableAt ℝ F (p i1) := by
      have hagree : ∀ x ∈ Set.Ioo (0 : ℝ) 1, F x = F 0 + M j0 * (x - 0) := fun x hx ↦ by
        rcases le_or_gt x (p i1) with hxle | hxgt
        · simpa using hL x ⟨hx.1.le, hxle⟩
        · simpa using hR x ⟨hxgt.le, hx.2.le⟩
      exact (differentiableAt_and_deriv_of_affine_Ioo ⟨hp_lt1, hp_lt2⟩ hagree).1
    let k0 : Fin K := ⟨0, by omega⟩
    have hnd_i1 : p k0.succ.castSucc ∈ nonDiffSet F := (hnode_nd k0).1
    have hpi1 : k0.succ.castSucc = i1 := Fin.ext (by simp [k0, i1])
    exact (mem_nonDiffSet_iff.mp (hpi1 ▸ hnd_i1)) hdiff_p1
  have hlr0_notS :
      liftRep F 0 ∉ ({0} ∪ liftRep F '' (turningSet F ∩ Set.Icc (0 : ℝ) 1)) := fun h ↦
    hnd0 (hnd_eq.symm ▸ ⟨⟨le_rfl, zero_lt_one⟩, h⟩)
  have hlr0_Ioo : liftRep F 0 ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne (liftRep_mem_Ico F 0).1 fun h ↦ hlr0_notS (Or.inl h.symm),
      (liftRep_mem_Ico F 0).2⟩
  have hnoInt : ∀ k : Fin (K + 1),
      ∃ n : ℤ, F '' Set.Ioo (p k.castSucc) (p k.succ) ⊆ Set.Ioo (n : ℝ) ((n : ℝ) + 1) :=
    fun k ↦ no_int_on_open_cell hcont (hp_sub.apply_castSucc_lt_succ k) fun x hx h0 ↦ by
      have hxIco : x ∈ Set.Ico (0 : ℝ) 1 :=
        ⟨(hp_sub.isIntervalSubdivision.mem_Icc k.castSucc).1.trans hx.1.le,
         hx.2.trans_le (hp_sub.isIntervalSubdivision.mem_Icc k.succ).2⟩
      have hxnd : x ∈ nonDiffSet F ∩ Set.Icc (0 : ℝ) 1 :=
        hnd_eq.symm ▸ ⟨hxIco, Or.inl h0⟩
      exact (mem_nonDiffSet_iff.mp hxnd.1) (hopen_diff k x hx)
  exact
    { d := d, hdeg := hdeg, hcont := hcont, K := K, two_le_K := hK2, p := p, hp_sub := hp_sub
      M := M, hM_ne := hM_ne, haff := hM_aff, hM_wrap := hM_wrap
      hdiff_zero := ⟨hdiff0, hdz0⟩, hdiff_one := ⟨hdiff1, hder01.symm.trans hdz0⟩
      hnode_nd := hnode_nd, hnd_range := hnd_range
      hp_qPi := fun j ↦ hnd_sub (hnode_nd j), hnd_S := hnd_eq, hliftRep_img := hlr_img
      hlr0_mem := ⟨hlr0_Ioo, hlr0_notS⟩, n := fun k ↦ Classical.choose (hnoInt k)
      hnoInt := fun k ↦ Classical.choose_spec (hnoInt k) }

namespace InTildeF0Data

/-- `turningSet F ∩ [0, 1]` is contained in `nonDiffSet F ∩ [0, 1]`. -/
theorem turning_subset_nonDiff {F : ℝ → ℝ} (D : InTildeF0Data F) :
    turningSet F ∩ Set.Icc (0 : ℝ) 1 ⊆ nonDiffSet F ∩ Set.Icc (0 : ℝ) 1 := by
  intro x ⟨hxtr, hx01⟩
  refine ⟨mem_nonDiffSet_iff.mpr fun hdiff ↦ ?_, hx01⟩
  have hdz := (mem_turningSet_iff.mp hxtr).deriv_eq_zero
  by_cases hx0 : x = 0
  · exact D.hM_ne 0 ((hx0 ▸ D.hdiff_zero.2).symm.trans hdz)
  · by_cases hx1 : x = 1
    · exact D.hM_ne 0 ((hx1 ▸ D.hdiff_one.2).symm.trans hdz)
    · obtain ⟨k, hkx, _⟩ :=
        D.hp_sub.isIntervalSubdivision.existsUnique_mem_Ico ⟨hx01.1, lt_of_le_of_ne hx01.2 hx1⟩
      by_cases hxk : x = D.p k.castSucc
      · have hkpos : 0 < k.val := Fin.pos_of_ne_zero fun h0 ↦
          hx0 (by rw [hxk, h0, Fin.castSucc_zero, D.hp_sub.isIntervalSubdivision.apply_zero])
        have hidx : (⟨k.val - 1, by omega⟩ : Fin D.K).succ.castSucc = k.castSucc := by
          ext; simp; omega
        have hdiff' :
            DifferentiableAt ℝ F (D.p (⟨k.val - 1, by omega⟩ : Fin D.K).succ.castSucc) := by
          rw [hidx, ← hxk]
          exact hdiff
        exact (mem_nonDiffSet_iff.mp (D.hnode_nd ⟨k.val - 1, by omega⟩).1) hdiff'
      · have hd := (differentiableAt_and_deriv_of_affine_Ioo
          ⟨lt_of_le_of_ne hkx.1 (Ne.symm hxk), hkx.2⟩
          (fun t ht ↦ D.haff k t (Ioo_subset_Icc_self ht))).2
        exact D.hM_ne k (hd.symm.trans hdz)

/-- Fractional left and right heights `c k, dv k` lie in `[0, 1]`, and `0 ≤ a k < b k ≤ 1`. -/
theorem a_lt_b_and_mem_Icc {F : ℝ → ℝ} (D : InTildeF0Data F) (k : Fin (D.K + 1)) :
    0 ≤ D.a k ∧ D.a k < D.b k ∧ D.b k ≤ 1 ∧
      D.c k ∈ Set.Icc (0 : ℝ) 1 ∧ D.dv k ∈ Set.Icc (0 : ℝ) 1 ∧
      D.b k - D.a k = |D.M k| * (D.p k.succ - D.p k.castSucc) := by
  have hc_Icc : D.c k ∈ Set.Icc (0 : ℝ) 1 := by
    have hcl : ∀ x ∈ Set.Ioo (D.p k.castSucc) (D.p k.succ),
        F x - D.n k ∈ Set.Icc (0 : ℝ) 1 := fun x hx ↦
      let h := D.hnoInt k ⟨x, hx, rfl⟩
      ⟨sub_nonneg.mpr h.1.le, by linarith [h.2]⟩
    have hcont : Continuous (fun x : ℝ ↦ F x - (D.n k : ℝ)) := D.hcont.sub continuous_const
    have hmem : D.p k.castSucc ∈ Set.Icc (D.p k.castSucc) (D.p k.succ) :=
      ⟨le_rfl, (D.hp_sub.apply_castSucc_lt_succ k).le⟩
    rw [← closure_Ioo (D.hp_sub.apply_castSucc_lt_succ k).ne] at hmem
    rw [c_def]
    exact isClosed_Icc.closure_subset_iff.mpr (Set.image_subset_iff.mpr hcl)
      (mem_closure_image hcont.continuousAt hmem)
  have hdv_Icc : D.dv k ∈ Set.Icc (0 : ℝ) 1 := by
    have hcl : ∀ x ∈ Set.Ioo (D.p k.castSucc) (D.p k.succ),
        F x - D.n k ∈ Set.Icc (0 : ℝ) 1 := fun x hx ↦
      let h := D.hnoInt k ⟨x, hx, rfl⟩
      ⟨sub_nonneg.mpr h.1.le, by linarith [h.2]⟩
    have hcont : Continuous (fun x : ℝ ↦ F x - (D.n k : ℝ)) := D.hcont.sub continuous_const
    have hmem : D.p k.succ ∈ Set.Icc (D.p k.castSucc) (D.p k.succ) :=
      ⟨(D.hp_sub.apply_castSucc_lt_succ k).le, le_rfl⟩
    rw [← closure_Ioo (D.hp_sub.apply_castSucc_lt_succ k).ne] at hmem
    rw [dv_def]
    exact isClosed_Icc.closure_subset_iff.mpr (Set.image_subset_iff.mpr hcl)
      (mem_closure_image hcont.continuousAt hmem)
  have hstep : D.dv k = D.c k + D.M k * (D.p k.succ - D.p k.castSucc) := by
    rw [dv_def, c_def, D.haff k (D.p k.succ) ⟨(D.hp_sub.apply_castSucc_lt_succ k).le, le_rfl⟩]
    ring
  have hdiff : D.c k ≠ D.dv k := fun heq ↦ by
    have hlen : D.p k.succ - D.p k.castSucc ≠ 0 :=
      (sub_pos.mpr (D.hp_sub.apply_castSucc_lt_succ k)).ne'
    have h0 : D.M k * (D.p k.succ - D.p k.castSucc) = 0 := by linarith
    rcases mul_eq_zero.mp h0 with hm | hl
    exacts [D.hM_ne k hm, hlen hl]
  have hab : D.a k < D.b k := by
    rw [a_def, b_def]
    rcases lt_or_gt_of_ne hdiff with h | h
    · rw [min_eq_left h.le, max_eq_right h.le]; exact h
    · rw [min_eq_right h.le, max_eq_left h.le]; exact h
  have hba : D.b k - D.a k = |D.M k| * (D.p k.succ - D.p k.castSucc) := by
    have hlen : 0 < D.p k.succ - D.p k.castSucc := sub_pos.mpr (D.hp_sub.apply_castSucc_lt_succ k)
    rw [a_def, b_def, max_sub_min_eq_abs, hstep, add_sub_cancel_left, abs_mul, abs_of_pos hlen]
  rw [a_def, b_def]
  exact ⟨le_min hc_Icc.1 hdv_Icc.1, a_def D k ▸ b_def D k ▸ hab,
    max_le hc_Icc.2 hdv_Icc.2, hc_Icc, hdv_Icc, a_def D k ▸ b_def D k ▸ hba⟩

private lemma ofReal_mul_max_zero {c x : ℝ} (hc : 0 ≤ c) :
    ENNReal.ofReal (c * x) = ENNReal.ofReal (c * max 0 x) := by
  rcases le_total 0 x with hx | hx
  · rw [max_eq_right hx]
  · rw [max_eq_left hx, mul_zero, ENNReal.ofReal_zero,
      ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hc hx)]

/-- Explicit formula for `outerHomeo F y` for all `y ∈ [0, 1]`. -/
theorem outerHomeo_formula_on_Icc {F : ℝ → ℝ} (D : InTildeF0Data F) {y : ℝ}
    (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    outerHomeo F y =
      ∑ k : Fin (D.K + 1), |D.M k|⁻¹ * max 0 (min y (D.b k) - D.a k) := by
  have hk_props := D.a_lt_b_and_mem_Icc
  rcases eq_or_lt_of_le hy.1 with rfl | hy0
  · rw [outerHomeo_zero]
    symm
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hle : min (0 : ℝ) (D.b k) - D.a k ≤ 0 := by
      linarith [(hk_props k).1, min_le_left (0 : ℝ) (D.b k)]
    rw [max_eq_left hle, mul_zero]
  rcases eq_or_lt_of_le hy.2 with rfl | hy1
  · rw [outerHomeo_one]
    have hterm (k : Fin (D.K + 1)) :
        |D.M k|⁻¹ * max 0 (min (1 : ℝ) (D.b k) - D.a k) = D.p k.succ - D.p k.castSucc := by
      have hk := hk_props k
      rw [min_eq_right hk.2.2.1, max_eq_right (sub_nonneg.mpr hk.2.1.le), hk.2.2.2.2.2,
        ← mul_assoc, inv_mul_cancel₀ (abs_pos.mpr (D.hM_ne k)).ne', one_mul]
    simp_rw [hterm]
    have hsum := Order.sum_sub_apply_of_endpoints (id : ℝ → ℝ)
      D.hp_sub.isIntervalSubdivision.apply_zero D.hp_sub.isIntervalSubdivision.apply_last
    simpa only [id_eq, sub_zero] using hsum.symm
  rw [outerHomeo_of_mem_Ioo F hy0 hy1]
  have hdisj : Pairwise (Function.onFun Disjoint fun k : Fin (D.K + 1) ↦
      liftRep F ⁻¹' Set.Ioo (0 : ℝ) y ∩ Set.Ioo (D.p k.castSucc) (D.p k.succ)) := by
    have hb := Order.pairwiseDisjoint_Ioo_castSucc_succ D.hp_sub.isIntervalSubdivision.monotone
    intro i j hij
    exact (hb (mem_univ i) (mem_univ j) hij).mono inter_subset_right inter_subset_right
  have hae_not : ∀ᵐ x ∂(volume : Measure ℝ), x ∉ Set.range D.p := by
    rw [ae_iff]
    simp only [not_not, ofPred_mem_eq]
    exact (Set.finite_range D.p).measure_zero volume
  have hae : (liftRep F ⁻¹' Set.Ioo (0 : ℝ) y ∩ Set.Ico (0 : ℝ) 1 : Set ℝ) =ᵐ[volume]
      ⋃ k : Fin (D.K + 1),
        (liftRep F ⁻¹' Set.Ioo (0 : ℝ) y ∩ Set.Ioo (D.p k.castSucc) (D.p k.succ)) := by
    filter_upwards [hae_not] with x hx
    refine ⟨fun ⟨hxA, hxIco⟩ ↦ ?_, fun hxU ↦ ?_⟩
    · obtain ⟨k, hk, _⟩ := D.hp_sub.isIntervalSubdivision.existsUnique_mem_Ico hxIco
      have hne : x ≠ D.p k.castSucc := fun h0 ↦ hx ⟨k.castSucc, h0.symm⟩
      exact mem_iUnion.mpr ⟨k, hxA, lt_of_le_of_ne hk.1 hne.symm, hk.2⟩
    · rcases mem_iUnion.mp hxU with ⟨k, hxA, hxIoo⟩
      have hne1 : x ≠ 1 := fun h1 ↦
        hx ⟨Fin.last (D.K + 1), h1 ▸ D.hp_sub.isIntervalSubdivision.apply_last⟩
      exact ⟨hxA, (D.hp_sub.isIntervalSubdivision.mem_Icc k.castSucc).1.trans hxIoo.1.le,
        lt_of_le_of_ne (hxIoo.2.le.trans (D.hp_sub.isIntervalSubdivision.mem_Icc k.succ).2) hne1⟩
  have hmeas_lr : Measurable (liftRep F) := by
    have h : liftRep F = fun x ↦ Int.fract (F x) := funext fun x ↦ liftRep_def F x
    rw [h]
    exact measurable_fract.comp D.hcont.measurable
  have hmeas (k : Fin (D.K + 1)) :
      MeasurableSet (liftRep F ⁻¹' Set.Ioo (0 : ℝ) y ∩ Set.Ioo (D.p k.castSucc) (D.p k.succ)) :=
    (measurableSet_Ioo.preimage hmeas_lr).inter measurableSet_Ioo
  have hvol_k (k : Fin (D.K + 1)) :
      volume (liftRep F ⁻¹' Set.Ioo (0 : ℝ) y ∩ Set.Ioo (D.p k.castSucc) (D.p k.succ)) =
        ENNReal.ofReal (|D.M k|⁻¹ * max 0 (min y (D.b k) - D.a k)) := by
    have hrep : ∀ x ∈ Set.Ioo (D.p k.castSucc) (D.p k.succ),
        liftRep F x = D.c k + D.M k * (x - D.p k.castSucc) := fun x hx ↦ by
      have hmem := D.hnoInt k ⟨x, hx, rfl⟩
      have hfl : ⌊F x⌋ = D.n k := Int.floor_eq_iff.mpr ⟨hmem.1.le, hmem.2⟩
      rw [liftRep_def, Int.fract, hfl, c_def, D.haff k x (Ioo_subset_Icc_self hx)]
      ring
    rw [volume_preimage_affine_inter_Ioo (D.hp_sub.apply_castSucc_lt_succ k) (D.hM_ne k) hrep]
    have hstep : D.c k + D.M k * (D.p k.succ - D.p k.castSucc) = D.dv k := by
      rw [c_def, dv_def, D.haff k (D.p k.succ) ⟨(D.hp_sub.apply_castSucc_lt_succ k).le, le_rfl⟩]
      ring
    have huIoo : Set.uIoo (D.c k) (D.c k + D.M k * (D.p k.succ - D.p k.castSucc)) =
        Set.Ioo (D.a k) (D.b k) := by
      rw [hstep, a_def, b_def]; rfl
    have hinter : Set.Ioo (0 : ℝ) y ∩ Set.Ioo (D.a k) (D.b k) =
        Set.Ioo (D.a k) (min y (D.b k)) := by
      ext t
      simp only [mem_inter_iff, mem_Ioo]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2.1, lt_min h1.2 h2.2⟩,
        fun ⟨h1, h2⟩ ↦ ⟨⟨(hk_props k).1.trans_lt h1, lt_of_lt_of_le h2 (min_le_left _ _)⟩,
          ⟨h1, lt_of_lt_of_le h2 (min_le_right _ _)⟩⟩⟩
    rw [huIoo, hinter, Real.volume_Ioo, ← ENNReal.ofReal_mul (by positivity)]
    exact ofReal_mul_max_zero (by positivity)
  rw [measure_congr hae, measure_iUnion hdisj hmeas, tsum_fintype]
  simp_rw [hvol_k]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ by positivity),
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun k _ ↦ by positivity)]

/-- Continuity of `outerHomeo F` on `ℝ` for every `F ∈ InTildeF0`. -/
theorem continuous_outerHomeo_of_data {F : ℝ → ℝ} (D : InTildeF0Data F) :
    Continuous (outerHomeo F) := by
  let g : ℝ → ℝ := fun y ↦ ∑ k : Fin (D.K + 1), |D.M k|⁻¹ * max 0 (min y (D.b k) - D.a k)
  have hg_cont : Continuous g := by
    dsimp only [g]
    fun_prop
  have hg0 : g 0 = 0 := (D.outerHomeo_formula_on_Icc ⟨le_rfl, zero_le_one⟩).symm.trans
    (outerHomeo_zero F)
  have hg1 : g 1 = 1 := (D.outerHomeo_formula_on_Icc ⟨zero_le_one, le_rfl⟩).symm.trans
    (outerHomeo_one F)
  have heq : outerHomeo F = fun y ↦ g (max 0 (min y 1)) := by
    ext y
    rcases le_total y 0 with hy0 | hy0
    · rw [outerHomeo_of_le_zero F hy0, min_eq_left (hy0.trans zero_le_one), max_eq_left hy0, hg0]
    · rcases le_total 1 y with hy1 | hy1
      · rw [outerHomeo_of_one_le F hy1, min_eq_right hy1, max_eq_right zero_le_one, hg1]
      · have hyIcc : y ∈ Set.Icc (0 : ℝ) 1 := ⟨hy0, hy1⟩
        rw [D.outerHomeo_formula_on_Icc hyIcc, min_eq_left hy1, max_eq_right hy0]
  rw [heq]
  exact hg_cont.comp (continuous_const.max (continuous_id.min continuous_const))

/-- Strict monotonicity of `outerHomeo F` on `[0, 1]` for `F ∈ InTildeF0`. -/
theorem strictMonoOn_outerHomeo_of_data {F : ℝ → ℝ} (D : InTildeF0Data F) :
    StrictMonoOn (outerHomeo F) (Set.Icc (0 : ℝ) 1) := by
  intro u hu v hv huv
  have hfin : (Set.range D.a ∪ Set.range D.b).Finite :=
    (Set.finite_range _).union (Set.finite_range _)
  obtain ⟨w, hw_Ioo, hwnot⟩ : (Set.Ioo u v \ (Set.range D.a ∪ Set.range D.b)).Nonempty := by
    by_contra! h
    have hcnt := hfin.countable.mono (Set.sdiff_eq_empty.mp h)
    rw [Cardinal.Real.Ioo_countable_iff] at hcnt
    linarith
  have hw01 : w ∈ Set.Ico (0 : ℝ) 1 := ⟨hu.1.trans_lt hw_Ioo.1 |>.le, hw_Ioo.2.trans_le hv.2⟩
  have hwimg : w ∈ liftRep F '' Set.Ico (0 : ℝ) 1 := D.hliftRep_img.symm ▸ hw01
  obtain ⟨x, hxIco, hfx⟩ := hwimg
  have hx_not_p : x ∉ Set.range D.p := fun ⟨j, hj⟩ ↦ hwnot (by
    have h0w : 0 < w := hu.1.trans_lt hw_Ioo.1
    have hw1 : w < 1 := hw_Ioo.2.trans_le hv.2
    have hFx_not_int : F x ∉ Set.range ((↑) : ℤ → ℝ) := fun ⟨m, hm⟩ ↦ by
      have : w = 0 := by rw [← hfx, liftRep_def, ← hm, Int.fract_intCast]
      linarith
    rcases Fin.lt_or_eq_of_le (Fin.le_last j) with hjlt | rfl
    · let k : Fin (D.K + 1) := ⟨j.val, by have := Fin.lt_def.mp hjlt; omega⟩
      have hkj : D.p k.castSucc = x := by rw [← hj]; exact congrArg D.p (Fin.ext rfl)
      have hfl : ⌊F x⌋ = D.n k := by
        have h1 : (D.n k : ℝ) ≤ F (D.p k.castSucc) := by
          have := (D.a_lt_b_and_mem_Icc k).2.2.2.1; rw [c_def] at this; linarith [this.1]
        have h2 : F (D.p k.castSucc) ≤ (D.n k : ℝ) + 1 := by
          have := (D.a_lt_b_and_mem_Icc k).2.2.2.1; rw [c_def] at this; linarith [this.2]
        rw [hkj] at h1 h2
        exact Int.floor_eq_iff.mpr ⟨h1, lt_of_le_of_ne h2 fun heq ↦
          hFx_not_int ⟨D.n k + 1, by push_cast; linarith⟩⟩
      have hwc : w = D.c k := by
        rw [← hfx, liftRep_def, Int.fract, hfl, ← hkj, c_def]
      rw [hwc]
      rcases min_cases (D.c k) (D.dv k) with ⟨hm, _⟩ | ⟨hm, hle⟩
      · exact Or.inl ⟨k, (a_def D k).trans hm⟩
      · exact Or.inr ⟨k, (b_def D k).trans (max_eq_left hle.le)⟩
    · rw [← hj, D.hp_sub.isIntervalSubdivision.apply_last] at hxIco
      linarith [hxIco.2])
  obtain ⟨k, hkx, _⟩ := D.hp_sub.isIntervalSubdivision.existsUnique_mem_Ico hxIco
  have hxIoo : x ∈ Set.Ioo (D.p k.castSucc) (D.p k.succ) :=
    ⟨lt_of_le_of_ne hkx.1 fun h ↦ hx_not_p ⟨k.castSucc, h⟩, hkx.2⟩
  have hwab : w ∈ Set.Ioo (D.a k) (D.b k) := by
    have hmem := D.hnoInt k ⟨x, hxIoo, rfl⟩
    have hfl : ⌊F x⌋ = D.n k := Int.floor_eq_iff.mpr ⟨hmem.1.le, hmem.2⟩
    have hrep : w = D.c k + D.M k * (x - D.p k.castSucc) := by
      rw [← hfx, liftRep_def, Int.fract, hfl, c_def, D.haff k x (Ioo_subset_Icc_self hxIoo)]
      ring
    have hstep : D.dv k = D.c k + D.M k * (D.p k.succ - D.p k.castSucc) := by
      rw [dv_def, c_def, D.haff k (D.p k.succ) ⟨(D.hp_sub.apply_castSucc_lt_succ k).le, le_rfl⟩]
      ring
    rcases lt_or_gt_of_ne (D.hM_ne k) with hmneg | hmpos
    · have hlt : D.dv k < D.c k := by nlinarith [D.hp_sub.apply_castSucc_lt_succ k]
      rw [a_def, b_def, min_eq_right hlt.le, max_eq_left hlt.le]
      exact ⟨by nlinarith [hxIoo.2], by nlinarith [hxIoo.1]⟩
    · have hlt : D.c k < D.dv k := by nlinarith [D.hp_sub.apply_castSucc_lt_succ k]
      rw [a_def, b_def, min_eq_left hlt.le, max_eq_right hlt.le]
      exact ⟨by nlinarith [hxIoo.1], by nlinarith [hxIoo.2]⟩
  rw [D.outerHomeo_formula_on_Icc hu, D.outerHomeo_formula_on_Icc hv]
  refine Finset.sum_lt_sum (fun j _ ↦ ?_) ⟨k, Finset.mem_univ k, ?_⟩
  · refine mul_le_mul_of_nonneg_left (max_le_max_left 0 (sub_le_sub_right
      (min_le_min_right (D.b j) huv.le) (D.a j))) (by positivity)
  · refine mul_lt_mul_of_pos_left ?_ (inv_pos.mpr (abs_pos.mpr (D.hM_ne k)))
    have hlt1 : max 0 (min u (D.b k) - D.a k) < w - D.a k := max_lt (sub_pos.mpr hwab.1)
      (sub_lt_sub_right ((min_le_left u (D.b k)).trans_lt hw_Ioo.1) (D.a k))
    have hle2 : w - D.a k ≤ max 0 (min v (D.b k) - D.a k) :=
      (sub_le_sub_right (le_min hw_Ioo.2.le hwab.2.le) (D.a k)).trans (le_max_right _ _)
    exact hlt1.trans_le hle2

end InTildeF0Data

/-- Continuity of `outerHomeo F` on `ℝ` for `F ∈ InTildeF0`. -/
theorem InTildeF0.continuous_outerHomeo {F : ℝ → ℝ} (hF : InTildeF0 F) :
    Continuous (outerHomeo F) :=
  hF.data.continuous_outerHomeo_of_data

/-- Strict monotonicity of `outerHomeo F` on `[0, 1]` for `F ∈ InTildeF0`. -/
theorem InTildeF0.strictMonoOn_outerHomeo {F : ℝ → ℝ} (hF : InTildeF0 F) :
    StrictMonoOn (outerHomeo F) (Set.Icc (0 : ℝ) 1) :=
  hF.data.strictMonoOn_outerHomeo_of_data

/-- Continuity of `outerHomeoPeriodic F` on `ℝ` for `F ∈ InTildeF0`. -/
theorem InTildeF0.continuous_outerHomeoPeriodic {F : ℝ → ℝ} (hF : InTildeF0 F) :
    Continuous (outerHomeoPeriodic F) :=
  continuous_periodicLiftExt hF.continuous_outerHomeo.continuousOn (by simp)

/-- Continuity of `hCompLift F` on `ℝ` for `F ∈ InTildeF0`. -/
theorem InTildeF0.continuous_hCompLift {F : ℝ → ℝ} (hF : InTildeF0 F) :
    Continuous (hCompLift F) :=
  hF.continuous_outerHomeoPeriodic.comp hF.data.hcont

end NonDiffSubdivisionAndFormula

end Papers.arxiv_2104_03999
