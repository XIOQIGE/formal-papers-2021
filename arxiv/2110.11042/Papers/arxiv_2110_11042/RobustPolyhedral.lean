module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alka Arya, Shubham Singh, "A New Robust
   Network Slack Based Measure Model", arXiv:2110.11042, https://arxiv.org/abs/2110.11042.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_11042.Defs
public import Papers.arxiv_2110_11042.RobustDualityBridges

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polyhedral Robust Two-Stage SBM Models and Efficiencies

Stage 1 and Stage 2 polyhedral linear robust counterparts (`mod1.15` and `012`), robust
equivalence theorems (`theoremR1`, `012`), efficiency bounds (`Thm.effi5`, `Thm.effi6`), overall
efficiency characterization, literal errata counterexamples, and non-degenerate `Fin 2` witnesses
for Arya and Singh (`arXiv:2110.11042`, §3.2.2).

## Source correspondence & errata

Corresponds to `template.tex` §3.2.2 (``,
``, ``, ``, ``, lines 720–810).
Repairs the omitted multiplier nonnegativity `0 ≤ ν`, omitted `0 ≤ s.sMinus`, omitted
per-constraint dual indexing, and `∀ i, ℓ` → `∀ d, ℓ` typo in `mod1.15`; repairs `- cUndes`,
`λ'_j = 0` → `0 ≤ λ'_j`, spurious `Ω_d` in line 789, and omitted dual indexing in `012`; and
repairs the line-799 overall efficiency condition.
-/

public section

namespace Papers.arxiv_2110_11042

open Matrix
open scoped BigOperators

private lemma mul_smul_comm_dot_coord {L : ℕ} (c : ℝ) (v : Fin L → ℝ) (ℓ : Fin L) :
    (c • v) ℓ = v ℓ * c := by
  simp [Pi.smul_apply, smul_eq_mul, mul_comm]

private lemma polyhedral_neg_slack_iff {n K L : ℕ} {H : Matrix (Fin K) (Fin L) ℝ}
    {q : Fin K → ℝ} (hne : (polyhedralSet H q).Nonempty) (p c : ℝ) (a₀ lam : Fin n → ℝ)
    (aDev : Fin n → Fin L → ℝ) (k : Fin n) :
    (∀ ζ ∈ polyhedralSet H q,
      -(p * (a₀ k + aDev k ⬝ᵥ ζ) - (∑ j : Fin n, (a₀ j + aDev j ⬝ᵥ ζ) * lam j) - c) ≤ 0) ↔
      ∃ u : Fin K → ℝ, (∀ r, 0 ≤ u r) ∧
        (∀ ℓ, (∑ r, H r ℓ * u r) + (∑ j, aDev j ℓ * lam j) - p * aDev k ℓ = 0) ∧
        -p * a₀ k + (∑ j, a₀ j * lam j) + c + ∑ r, q r * u r ≤ 0 := by
  simp_rw [affine_neg_slack_constraint_eq, forall_mem_polyhedralSet_add_dotProduct_le_iff hne]
  refine exists_congr fun u ↦ and_congr_right fun _ ↦ and_congr
    (forall_congr' fun _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩)
    ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private lemma polyhedral_pos_slack_iff {n K L : ℕ} {H : Matrix (Fin K) (Fin L) ℝ}
    {q : Fin K → ℝ} (hne : (polyhedralSet H q).Nonempty) (p c : ℝ) (a₀ lam : Fin n → ℝ)
    (aDev : Fin n → Fin L → ℝ) (k : Fin n) :
    (∀ ζ ∈ polyhedralSet H q,
      p * (a₀ k + aDev k ⬝ᵥ ζ) - (∑ j : Fin n, (a₀ j + aDev j ⬝ᵥ ζ) * lam j) + c ≤ 0) ↔
      ∃ u : Fin K → ℝ, (∀ r, 0 ≤ u r) ∧
        (∀ ℓ, (∑ r, H r ℓ * u r) + p * aDev k ℓ - ∑ j, aDev j ℓ * lam j = 0) ∧
        p * a₀ k - (∑ j, a₀ j * lam j) + c + ∑ r, q r * u r ≤ 0 := by
  simp_rw [affine_pos_slack_constraint_eq, forall_mem_polyhedralSet_add_dotProduct_le_iff hne]
  refine exists_congr fun u ↦ and_congr_right fun _ ↦ and_congr ?_ Iff.rfl
  exact forall_congr' fun _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private lemma polyhedral_scalar_mul_sub_iff {K L : ℕ} {H : Matrix (Fin K) (Fin L) ℝ}
    {q : Fin K → ℝ} (hne : (polyhedralSet H q).Nonempty)
    (d₀ v s : ℝ) (dDev : Fin L → ℝ) :
    (∀ ζ ∈ polyhedralSet H q, (d₀ + dDev ⬝ᵥ ζ) * v - s ≤ 0) ↔
      ∃ u : Fin K → ℝ, (∀ r, 0 ≤ u r) ∧
        (∀ ℓ, (∑ r, H r ℓ * u r) + dDev ℓ * v = 0) ∧
        d₀ * v - s + ∑ r, q r * u r ≤ 0 := by
  simp_rw [affine_scalar_mul_sub_eq, forall_mem_polyhedralSet_add_dotProduct_le_iff hne,
    mul_smul_comm_dot_coord]

/-! ### 1. Stage 1 Polyhedral Robust Model (`mod1.15`), Equivalence, and Efficiency -/

section Stage1Polyhedral

/-- Feasibility with explicit dual variables `(ν, ν₁, ν₂, ν₃)` for the repaired Stage 1
polyhedral robust LP (`mod1.15` with `0 ≤ ν`, `0 ≤ s.sMinus`, and per-constraint indexing). -/
def IsFeasibleMod115WithDuals {m D n K L : ℕ}
    (Hx : Fin m → Matrix (Fin K) (Fin L) ℝ) (qx : Fin m → Fin K → ℝ)
    (Hz : Fin D → Matrix (Fin K) (Fin L) ℝ) (qz : Fin D → Fin K → ℝ)
    (x₀ : Matrix (Fin m) (Fin n) ℝ) (xDev : Fin m → Fin n → Fin L → ℝ)
    (z₀ : Matrix (Fin D) (Fin n) ℝ) (zDev : Fin D → Fin n → Fin L → ℝ)
    (k : Fin n) (s : Stage1EpigraphPoint m D n)
    (ν : Fin m → Fin K → ℝ) (ν₁ : Fin D → Fin K → ℝ)
    (ν₂ : Fin D → Fin K → ℝ) (ν₃ : Fin m → Fin K → ℝ) : Prop :=
  s.w - s.p - (∑ d : Fin D, s.b d) / (D : ℝ) ≤ 0 ∧ s.p - (∑ i : Fin m, s.a i) / (m : ℝ) ≤ 1 ∧
  (∀ i, -s.p * x₀ i k + (∑ j, x₀ i j * s.lam j) + s.sMinus i + ∑ r, qx i r * ν i r ≤ 0) ∧
  (∀ i ℓ, (∑ r, Hx i r ℓ * ν i r) + (∑ j, xDev i j ℓ * s.lam j) - s.p * xDev i k ℓ = 0) ∧
  (∀ d, s.p * z₀ d k - (∑ j, z₀ d j * s.lam j) + s.sInt d + ∑ r, qz d r * ν₁ d r ≤ 0) ∧
  (∀ d ℓ, (∑ r, Hz d r ℓ * ν₁ d r) + s.p * zDev d k ℓ - ∑ j, zDev d j ℓ * s.lam j = 0) ∧
  (∀ d, z₀ d k * s.b d - s.sInt d + ∑ r, qz d r * ν₂ d r ≤ 0) ∧
  (∀ d ℓ, (∑ r, Hz d r ℓ * ν₂ d r) + zDev d k ℓ * s.b d = 0) ∧
  (∀ i, x₀ i k * s.a i - s.sMinus i + ∑ r, qx i r * ν₃ i r ≤ 0) ∧
  (∀ i ℓ, (∑ r, Hx i r ℓ * ν₃ i r) + xDev i k ℓ * s.a i = 0) ∧
  s.p - ∑ j, s.lam j = 0 ∧ 0 < s.p ∧ (∀ j, 0 ≤ s.lam j) ∧ (∀ i, 0 ≤ s.sMinus i) ∧
  (∀ d, 0 ≤ s.sInt d) ∧ (∀ i r, 0 ≤ ν i r) ∧ (∀ d r, 0 ≤ ν₁ d r) ∧
  (∀ d r, 0 ≤ ν₂ d r) ∧ (∀ i r, 0 ≤ ν₃ i r)

/-- Existentially projected feasibility for the repaired Stage 1 polyhedral LP (`mod1.15`). -/
def IsFeasibleMod115 {m D n K L : ℕ}
    (Hx : Fin m → Matrix (Fin K) (Fin L) ℝ) (qx : Fin m → Fin K → ℝ)
    (Hz : Fin D → Matrix (Fin K) (Fin L) ℝ) (qz : Fin D → Fin K → ℝ)
    (x₀ : Matrix (Fin m) (Fin n) ℝ) (xDev : Fin m → Fin n → Fin L → ℝ)
    (z₀ : Matrix (Fin D) (Fin n) ℝ) (zDev : Fin D → Fin n → Fin L → ℝ)
    (k : Fin n) (s : Stage1EpigraphPoint m D n) : Prop :=
  ∃ ν ν₁ ν₂ ν₃, IsFeasibleMod115WithDuals Hx qx Hz qz x₀ xDev z₀ zDev k s ν ν₁ ν₂ ν₃

/-- Optimality predicate for the repaired Stage 1 polyhedral LP (`mod1.15`). -/
def IsOptimalMod115 {m D n K L : ℕ}
    (Hx : Fin m → Matrix (Fin K) (Fin L) ℝ) (qx : Fin m → Fin K → ℝ)
    (Hz : Fin D → Matrix (Fin K) (Fin L) ℝ) (qz : Fin D → Fin K → ℝ)
    (x₀ : Matrix (Fin m) (Fin n) ℝ) (xDev : Fin m → Fin n → Fin L → ℝ)
    (z₀ : Matrix (Fin D) (Fin n) ℝ) (zDev : Fin D → Fin n → Fin L → ℝ)
    (k : Fin n) (s : Stage1EpigraphPoint m D n) : Prop :=
  IsFeasibleMod115 Hx qx Hz qz x₀ xDev z₀ zDev k s ∧
    ∀ s', IsFeasibleMod115 Hx qx Hz qz x₀ xDev z₀ zDev k s' → s'.w ≤ s.w

/-- Optimality predicate with explicit dual variables for Stage 1 polyhedral LP (`mod1.15`). -/
def IsOptimalMod115WithDuals {m D n K L : ℕ}
    (Hx : Fin m → Matrix (Fin K) (Fin L) ℝ) (qx : Fin m → Fin K → ℝ)
    (Hz : Fin D → Matrix (Fin K) (Fin L) ℝ) (qz : Fin D → Fin K → ℝ)
    (x₀ : Matrix (Fin m) (Fin n) ℝ) (xDev : Fin m → Fin n → Fin L → ℝ)
    (z₀ : Matrix (Fin D) (Fin n) ℝ) (zDev : Fin D → Fin n → Fin L → ℝ)
    (k : Fin n) (s : Stage1EpigraphPoint m D n)
    (ν : Fin m → Fin K → ℝ) (ν₁ : Fin D → Fin K → ℝ)
    (ν₂ : Fin D → Fin K → ℝ) (ν₃ : Fin m → Fin K → ℝ) : Prop :=
  IsFeasibleMod115WithDuals Hx qx Hz qz x₀ xDev z₀ zDev k s ν ν₁ ν₂ ν₃ ∧
    ∀ s' ν' ν₁' ν₂' ν₃',
      IsFeasibleMod115WithDuals Hx qx Hz qz x₀ xDev z₀ zDev k s' ν' ν₁' ν₂' ν₃' → s'.w ≤ s.w

@[simp, grind =] lemma isFeasibleMod115WithDuals_iff {m D n K L : ℕ}
    {Hx : Fin m → Matrix (Fin K) (Fin L) ℝ} {qx : Fin m → Fin K → ℝ}
    {Hz : Fin D → Matrix (Fin K) (Fin L) ℝ} {qz : Fin D → Fin K → ℝ}
    {x₀ : Matrix (Fin m) (Fin n) ℝ} {xDev : Fin m → Fin n → Fin L → ℝ}
    {z₀ : Matrix (Fin D) (Fin n) ℝ} {zDev : Fin D → Fin n → Fin L → ℝ}
    {k : Fin n} {s : Stage1EpigraphPoint m D n}
    {ν : Fin m → Fin K → ℝ} {ν₁ : Fin D → Fin K → ℝ}
    {ν₂ : Fin D → Fin K → ℝ} {ν₃ : Fin m → Fin K → ℝ} :
    IsFeasibleMod115WithDuals Hx qx Hz qz x₀ xDev z₀ zDev k s ν ν₁ ν₂ ν₃ ↔
      s.w - s.p - (∑ d : Fin D, s.b d) / (D : ℝ) ≤ 0 ∧
      s.p - (∑ i : Fin m, s.a i) / (m : ℝ) ≤ 1 ∧
      (∀ i, -s.p * x₀ i k + (∑ j, x₀ i j * s.lam j) + s.sMinus i + ∑ r, qx i r * ν i r ≤ 0) ∧
      (∀ i ℓ, (∑ r, Hx i r ℓ * ν i r) + (∑ j, xDev i j ℓ * s.lam j) - s.p * xDev i k ℓ = 0) ∧
      (∀ d, s.p * z₀ d k - (∑ j, z₀ d j * s.lam j) + s.sInt d + ∑ r, qz d r * ν₁ d r ≤ 0) ∧
      (∀ d ℓ, (∑ r, Hz d r ℓ * ν₁ d r) + s.p * zDev d k ℓ - ∑ j, zDev d j ℓ * s.lam j = 0) ∧
      (∀ d, z₀ d k * s.b d - s.sInt d + ∑ r, qz d r * ν₂ d r ≤ 0) ∧
      (∀ d ℓ, (∑ r, Hz d r ℓ * ν₂ d r) + zDev d k ℓ * s.b d = 0) ∧
      (∀ i, x₀ i k * s.a i - s.sMinus i + ∑ r, qx i r * ν₃ i r ≤ 0) ∧
      (∀ i ℓ, (∑ r, Hx i r ℓ * ν₃ i r) + xDev i k ℓ * s.a i = 0) ∧
      s.p - ∑ j, s.lam j = 0 ∧ 0 < s.p ∧ (∀ j, 0 ≤ s.lam j) ∧ (∀ i, 0 ≤ s.sMinus i) ∧
      (∀ d, 0 ≤ s.sInt d) ∧ (∀ i r, 0 ≤ ν i r) ∧ (∀ d r, 0 ≤ ν₁ d r) ∧
      (∀ d r, 0 ≤ ν₂ d r) ∧ (∀ i r, 0 ≤ ν₃ i r) := Iff.rfl

@[simp, grind =] lemma isFeasibleMod115_iff {m D n K L : ℕ}
    {Hx : Fin m → Matrix (Fin K) (Fin L) ℝ} {qx : Fin m → Fin K → ℝ}
    {Hz : Fin D → Matrix (Fin K) (Fin L) ℝ} {qz : Fin D → Fin K → ℝ}
    {x₀ : Matrix (Fin m) (Fin n) ℝ} {xDev : Fin m → Fin n → Fin L → ℝ}
    {z₀ : Matrix (Fin D) (Fin n) ℝ} {zDev : Fin D → Fin n → Fin L → ℝ}
    {k : Fin n} {s : Stage1EpigraphPoint m D n} :
    IsFeasibleMod115 Hx qx Hz qz x₀ xDev z₀ zDev k s ↔
      ∃ ν ν₁ ν₂ ν₃, IsFeasibleMod115WithDuals Hx qx Hz qz x₀ xDev z₀ zDev k s ν ν₁ ν₂ ν₃ :=
  Iff.rfl

lemma isOptimalMod115_iff {m D n K L : ℕ}
    {Hx : Fin m → Matrix (Fin K) (Fin L) ℝ} {qx : Fin m → Fin K → ℝ}
    {Hz : Fin D → Matrix (Fin K) (Fin L) ℝ} {qz : Fin D → Fin K → ℝ}
    {x₀ : Matrix (Fin m) (Fin n) ℝ} {xDev : Fin m → Fin n → Fin L → ℝ}
    {z₀ : Matrix (Fin D) (Fin n) ℝ} {zDev : Fin D → Fin n → Fin L → ℝ}
    {k : Fin n} {s : Stage1EpigraphPoint m D n} :
    IsOptimalMod115 Hx qx Hz qz x₀ xDev z₀ zDev k s ↔
      IsFeasibleMod115 Hx qx Hz qz x₀ xDev z₀ zDev k s ∧
        ∀ s', IsFeasibleMod115 Hx qx Hz qz x₀ xDev z₀ zDev k s' → s'.w ≤ s.w := Iff.rfl

lemma isOptimalMod115WithDuals_iff {m D n K L : ℕ}
    {Hx : Fin m → Matrix (Fin K) (Fin L) ℝ} {qx : Fin m → Fin K → ℝ}
    {Hz : Fin D → Matrix (Fin K) (Fin L) ℝ} {qz : Fin D → Fin K → ℝ}
    {x₀ : Matrix (Fin m) (Fin n) ℝ} {xDev : Fin m → Fin n → Fin L → ℝ}
    {z₀ : Matrix (Fin D) (Fin n) ℝ} {zDev : Fin D → Fin n → Fin L → ℝ}
    {k : Fin n} {s : Stage1EpigraphPoint m D n}
    {ν : Fin m → Fin K → ℝ} {ν₁ : Fin D → Fin K → ℝ}
    {ν₂ : Fin D → Fin K → ℝ} {ν₃ : Fin m → Fin K → ℝ} :
    IsOptimalMod115WithDuals Hx qx Hz qz x₀ xDev z₀ zDev k s ν ν₁ ν₂ ν₃ ↔
      IsFeasibleMod115WithDuals Hx qx Hz qz x₀ xDev z₀ zDev k s ν ν₁ ν₂ ν₃ ∧
        ∀ s' ν' ν₁' ν₂' ν₃',
          IsFeasibleMod115WithDuals Hx qx Hz qz x₀ xDev z₀ zDev k s' ν' ν₁' ν₂' ν₃' →
            s'.w ≤ s.w := Iff.rfl

/-- Constraint-by-constraint polyhedral robust counterpart equivalence between `mod1.13`
(over nonempty polyhedra `polyhedralSet (Hx i) (qx i)`, `polyhedralSet (Hz d) (qz d)`) and
the repaired linear program `mod1.15` (`theoremR1`). -/
theorem isFeasibleMod113_polyhedral_iff_mod115 {m D n K L : ℕ}
    {Hx : Fin m → Matrix (Fin K) (Fin L) ℝ} {qx : Fin m → Fin K → ℝ}
    {Hz : Fin D → Matrix (Fin K) (Fin L) ℝ} {qz : Fin D → Fin K → ℝ}
    (hne_x : ∀ i : Fin m, (polyhedralSet (Hx i) (qx i)).Nonempty)
    (hne_z : ∀ d : Fin D, (polyhedralSet (Hz d) (qz d)).Nonempty)
    (x₀ : Matrix (Fin m) (Fin n) ℝ) (xDev : Fin m → Fin n → Fin L → ℝ)
    (z₀ : Matrix (Fin D) (Fin n) ℝ) (zDev : Fin D → Fin n → Fin L → ℝ)
    (k : Fin n) (s : Stage1EpigraphPoint m D n) :
    IsFeasibleMod113 x₀ xDev z₀ zDev (fun i ↦ polyhedralSet (Hx i) (qx i))
      (fun d ↦ polyhedralSet (Hz d) (qz d)) k s ↔
      IsFeasibleMod115 Hx qx Hz qz x₀ xDev z₀ zDev k s := by
  rw [isFeasibleMod113_iff, isFeasibleMod115_iff]
  constructor
  · rintro ⟨hw, ha, hx, hz, hb, haB, hlamSum, hp, hlam, hsM, hsI⟩
    choose ν hν using fun i ↦
      (polyhedral_neg_slack_iff (hne_x i) s.p (s.sMinus i) (x₀ i) s.lam (xDev i) k).mp (hx i)
    choose ν₁ hν₁ using fun d ↦
      (polyhedral_pos_slack_iff (hne_z d) s.p (s.sInt d) (z₀ d) s.lam (zDev d) k).mp (hz d)
    choose ν₂ hν₂ using fun d ↦
      (polyhedral_scalar_mul_sub_iff (hne_z d) (z₀ d k) (s.b d) (s.sInt d) (zDev d k)).mp (hb d)
    choose ν₃ hν₃ using fun i ↦
      (polyhedral_scalar_mul_sub_iff (hne_x i) (x₀ i k) (s.a i) (s.sMinus i) (xDev i k)).mp
        (haB i)
    exact ⟨ν, ν₁, ν₂, ν₃, hw, ha, fun i ↦ (hν i).2.2, fun i ↦ (hν i).2.1,
      fun d ↦ (hν₁ d).2.2, fun d ↦ (hν₁ d).2.1, fun d ↦ (hν₂ d).2.2, fun d ↦ (hν₂ d).2.1,
      fun i ↦ (hν₃ i).2.2, fun i ↦ (hν₃ i).2.1, hlamSum, hp, hlam, hsM, hsI,
      fun i ↦ (hν i).1, fun d ↦ (hν₁ d).1, fun d ↦ (hν₂ d).1, fun i ↦ (hν₃ i).1⟩
  · rintro ⟨ν, ν₁, ν₂, ν₃, hw, ha, hx1, hx2, hz1, hz2, hb1, hb2, ha1, ha2,
      hlamSum, hp, hlam, hsM, hsI, hν, hν₁, hν₂, hν₃⟩
    refine ⟨hw, ha,
      fun i ↦ (polyhedral_neg_slack_iff (hne_x i) _ _ _ _ _ _).mpr ⟨ν i, hν i, hx2 i, hx1 i⟩,
      fun d ↦ (polyhedral_pos_slack_iff (hne_z d) _ _ _ _ _ _).mpr ⟨ν₁ d, hν₁ d, hz2 d, hz1 d⟩,
      fun d ↦ (polyhedral_scalar_mul_sub_iff (hne_z d) _ _ _ _).mpr ⟨ν₂ d, hν₂ d, hb2 d, hb1 d⟩,
      fun i ↦ (polyhedral_scalar_mul_sub_iff (hne_x i) _ _ _ _).mpr ⟨ν₃ i, hν₃ i, ha2 i, ha1 i⟩,
      hlamSum, hp, hlam, hsM, hsI⟩

/-- Optimality equivalence for `theoremR1` between `mod1.13` under nonempty polyhedral
uncertainty sets and the repaired linear program `mod1.15`. -/
theorem theoremR1_mod115_optimal_iff {m D n K L : ℕ}
    {Hx : Fin m → Matrix (Fin K) (Fin L) ℝ} {qx : Fin m → Fin K → ℝ}
    {Hz : Fin D → Matrix (Fin K) (Fin L) ℝ} {qz : Fin D → Fin K → ℝ}
    (hne_x : ∀ i : Fin m, (polyhedralSet (Hx i) (qx i)).Nonempty)
    (hne_z : ∀ d : Fin D, (polyhedralSet (Hz d) (qz d)).Nonempty)
    (x₀ : Matrix (Fin m) (Fin n) ℝ) (xDev : Fin m → Fin n → Fin L → ℝ)
    (z₀ : Matrix (Fin D) (Fin n) ℝ) (zDev : Fin D → Fin n → Fin L → ℝ)
    (k : Fin n) (s : Stage1EpigraphPoint m D n) :
    IsOptimalMod113 x₀ xDev z₀ zDev (fun i ↦ polyhedralSet (Hx i) (qx i))
      (fun d ↦ polyhedralSet (Hz d) (qz d)) k s ↔
      IsOptimalMod115 Hx qx Hz qz x₀ xDev z₀ zDev k s := by
  simp only [isOptimalMod113_iff, isOptimalMod115_iff,
    isFeasibleMod113_polyhedral_iff_mod115 hne_x hne_z]

/-- Self-evaluation feasibility at `w = 1` with zero dual multipliers for `mod1.15`. -/
theorem isFeasibleMod115WithDuals_selfEval {m D n K L : ℕ}
    (Hx : Fin m → Matrix (Fin K) (Fin L) ℝ) (qx : Fin m → Fin K → ℝ)
    (Hz : Fin D → Matrix (Fin K) (Fin L) ℝ) (qz : Fin D → Fin K → ℝ)
    (x₀ : Matrix (Fin m) (Fin n) ℝ) (xDev : Fin m → Fin n → Fin L → ℝ)
    (z₀ : Matrix (Fin D) (Fin n) ℝ) (zDev : Fin D → Fin n → Fin L → ℝ) (k : Fin n) :
    IsFeasibleMod115WithDuals Hx qx Hz qz x₀ xDev z₀ zDev k
      ⟨1, 1, fun j ↦ if j = k then 1 else 0, 0, 0, 0, 0⟩ 0 0 0 0 := by
  rw [isFeasibleMod115WithDuals_iff]; dsimp only
  refine ⟨by simp, by simp, fun _ ↦ by simp, fun _ _ ↦ by simp, fun _ ↦ by simp,
    fun _ _ ↦ by simp, fun _ ↦ by simp, fun _ _ ↦ by simp, fun _ ↦ by simp,
    fun _ _ ↦ by simp, by simp, zero_lt_one, fun j ↦ by split_ifs <;> norm_num,
    fun _ ↦ le_rfl, fun _ ↦ le_rfl, fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl,
    fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl⟩

/-- Self-evaluation feasibility at `w = 1` for the Stage 1 polyhedral model `mod1.15`. -/
theorem isFeasibleMod115_selfEval {m D n K L : ℕ}
    (Hx : Fin m → Matrix (Fin K) (Fin L) ℝ) (qx : Fin m → Fin K → ℝ)
    (Hz : Fin D → Matrix (Fin K) (Fin L) ℝ) (qz : Fin D → Fin K → ℝ)
    (x₀ : Matrix (Fin m) (Fin n) ℝ) (xDev : Fin m → Fin n → Fin L → ℝ)
    (z₀ : Matrix (Fin D) (Fin n) ℝ) (zDev : Fin D → Fin n → Fin L → ℝ) (k : Fin n) :
    IsFeasibleMod115 Hx qx Hz qz x₀ xDev z₀ zDev k
      ⟨1, 1, fun j ↦ if j = k then 1 else 0, 0, 0, 0, 0⟩ :=
  ⟨0, 0, 0, 0, isFeasibleMod115WithDuals_selfEval Hx qx Hz qz x₀ xDev z₀ zDev k⟩

/-- Stage 1 polyhedral efficiency bound (`Thm.effi5`): every optimal solution of `mod1.15`
satisfies `1 ≤ s.w` and `stage1Eff s ∈ Set.Ioc 0 1`. -/
theorem thm_effi5 {m D n K L : ℕ}
    {Hx : Fin m → Matrix (Fin K) (Fin L) ℝ} {qx : Fin m → Fin K → ℝ}
    {Hz : Fin D → Matrix (Fin K) (Fin L) ℝ} {qz : Fin D → Fin K → ℝ}
    {x₀ : Matrix (Fin m) (Fin n) ℝ} {xDev : Fin m → Fin n → Fin L → ℝ}
    {z₀ : Matrix (Fin D) (Fin n) ℝ} {zDev : Fin D → Fin n → Fin L → ℝ}
    {k : Fin n} {s : Stage1EpigraphPoint m D n}
    (hs : IsOptimalMod115 Hx qx Hz qz x₀ xDev z₀ zDev k s) :
    1 ≤ s.w ∧ stage1Eff s ∈ Set.Ioc 0 1 := by
  have hw : 1 ≤ s.w := (isOptimalMod115_iff.mp hs).2 _
    (isFeasibleMod115_selfEval Hx qx Hz qz x₀ xDev z₀ zDev k)
  rw [stage1Eff_def]
  exact ⟨hw, one_div_pos.mpr (by linarith), div_le_one_of_le₀ hw (by linarith)⟩

/-- Explicit-dual version of `Thm.effi5` for any optimal tuple `(s, ν, ν₁, ν₂, ν₃)`. -/
theorem thm_effi5_withDuals {m D n K L : ℕ}
    {Hx : Fin m → Matrix (Fin K) (Fin L) ℝ} {qx : Fin m → Fin K → ℝ}
    {Hz : Fin D → Matrix (Fin K) (Fin L) ℝ} {qz : Fin D → Fin K → ℝ}
    {x₀ : Matrix (Fin m) (Fin n) ℝ} {xDev : Fin m → Fin n → Fin L → ℝ}
    {z₀ : Matrix (Fin D) (Fin n) ℝ} {zDev : Fin D → Fin n → Fin L → ℝ}
    {k : Fin n} {s : Stage1EpigraphPoint m D n}
    {ν : Fin m → Fin K → ℝ} {ν₁ : Fin D → Fin K → ℝ}
    {ν₂ : Fin D → Fin K → ℝ} {ν₃ : Fin m → Fin K → ℝ}
    (hs : IsOptimalMod115WithDuals Hx qx Hz qz x₀ xDev z₀ zDev k s ν ν₁ ν₂ ν₃) :
    1 ≤ s.w ∧ stage1Eff s ∈ Set.Ioc 0 1 := by
  have hw : 1 ≤ s.w := (isOptimalMod115WithDuals_iff.mp hs).2 _ 0 0 0 0
    (isFeasibleMod115WithDuals_selfEval Hx qx Hz qz x₀ xDev z₀ zDev k)
  rw [stage1Eff_def]
  exact ⟨hw, one_div_pos.mpr (by linarith), div_le_one_of_le₀ hw (by linarith)⟩

end Stage1Polyhedral

/-! ### 2. Stage 2 Polyhedral Robust Model (`012`), Equivalence, and Efficiency -/

section Stage2Polyhedral

/-- Feasibility with explicit dual variables `(v, v₁, v₂, v₃, v₄, v₅)` for the repaired Stage 2
polyhedral robust LP (`012` with `+ cUndes`, `0 ≤ s.lam`, no spurious `Ω_d`, and per-constraint
indexing). -/
def IsFeasibleMod012WithDuals {D s₁ s₂ n K L : ℕ}
    (Hz : Fin D → Matrix (Fin K) (Fin L) ℝ) (qz : Fin D → Fin K → ℝ)
    (HD : Fin s₁ → Matrix (Fin K) (Fin L) ℝ) (qD : Fin s₁ → Fin K → ℝ)
    (HU : Fin s₂ → Matrix (Fin K) (Fin L) ℝ) (qU : Fin s₂ → Fin K → ℝ)
    (z₀ : Matrix (Fin D) (Fin n) ℝ) (zDev : Fin D → Fin n → Fin L → ℝ)
    (yD₀ : Matrix (Fin s₁) (Fin n) ℝ) (yDDev : Fin s₁ → Fin n → Fin L → ℝ)
    (yU₀ : Matrix (Fin s₂) (Fin n) ℝ) (yUDev : Fin s₂ → Fin n → Fin L → ℝ)
    (k : Fin n) (s : Stage2EpigraphPoint D s₁ s₂ n)
    (v : Fin D → Fin K → ℝ) (v₁ : Fin s₁ → Fin K → ℝ) (v₂ : Fin s₂ → Fin K → ℝ)
    (v₃ : Fin s₁ → Fin K → ℝ) (v₄ : Fin s₂ → Fin K → ℝ) (v₅ : Fin D → Fin K → ℝ) : Prop :=
  s.w - s.p - ((∑ r₁, s.cDes r₁) + (∑ r₂, s.cUndes r₂)) / ((s₁ + s₂ : ℕ) : ℝ) ≤ 0 ∧
  s.p - (∑ d, s.b d) / (D : ℝ) ≤ 1 ∧
  (∀ d, -s.p * z₀ d k + (∑ j, z₀ d j * s.lam j) + s.sInt d + ∑ r, qz d r * v d r ≤ 0) ∧
  (∀ d ℓ, (∑ r, Hz d r ℓ * v d r) + (∑ j, zDev d j ℓ * s.lam j) - s.p * zDev d k ℓ = 0) ∧
  (∀ r₁, s.p * yD₀ r₁ k - (∑ j, yD₀ r₁ j * s.lam j) + s.sDes r₁ + ∑ r, qD r₁ r * v₁ r₁ r ≤ 0) ∧
  (∀ r₁ ℓ, (∑ r, HD r₁ r ℓ * v₁ r₁ r) + s.p * yDDev r₁ k ℓ - ∑ j, yDDev r₁ j ℓ * s.lam j = 0) ∧
  (∀ r₂, -s.p * yU₀ r₂ k + (∑ j, yU₀ r₂ j * s.lam j) + s.sUndes r₂ +
    ∑ r, qU r₂ r * v₂ r₂ r ≤ 0) ∧
  (∀ r₂ ℓ, (∑ r, HU r₂ r ℓ * v₂ r₂ r) + (∑ j, yUDev r₂ j ℓ * s.lam j) -
    s.p * yUDev r₂ k ℓ = 0) ∧
  s.p - ∑ j, s.lam j = 0 ∧
  (∀ r₁, yD₀ r₁ k * s.cDes r₁ - s.sDes r₁ + ∑ r, qD r₁ r * v₃ r₁ r ≤ 0) ∧
  (∀ r₁ ℓ, (∑ r, HD r₁ r ℓ * v₃ r₁ r) + yDDev r₁ k ℓ * s.cDes r₁ = 0) ∧
  (∀ r₂, yU₀ r₂ k * s.cUndes r₂ - s.sUndes r₂ + ∑ r, qU r₂ r * v₄ r₂ r ≤ 0) ∧
  (∀ r₂ ℓ, (∑ r, HU r₂ r ℓ * v₄ r₂ r) + yUDev r₂ k ℓ * s.cUndes r₂ = 0) ∧
  (∀ d, z₀ d k * s.b d - s.sInt d + ∑ r, qz d r * v₅ d r ≤ 0) ∧
  (∀ d ℓ, (∑ r, Hz d r ℓ * v₅ d r) + zDev d k ℓ * s.b d = 0) ∧
  0 < s.p ∧ (∀ j, 0 ≤ s.lam j) ∧ (∀ d, 0 ≤ s.sInt d) ∧
  (∀ r₁, 0 ≤ s.sDes r₁) ∧ (∀ r₂, 0 ≤ s.sUndes r₂) ∧
  (∀ d r, 0 ≤ v d r) ∧ (∀ r₁ r, 0 ≤ v₁ r₁ r) ∧ (∀ r₂ r, 0 ≤ v₂ r₂ r) ∧
  (∀ r₁ r, 0 ≤ v₃ r₁ r) ∧ (∀ r₂ r, 0 ≤ v₄ r₂ r) ∧ (∀ d r, 0 ≤ v₅ d r)

/-- Existentially projected feasibility for the repaired Stage 2 polyhedral LP (`012`). -/
def IsFeasibleMod012 {D s₁ s₂ n K L : ℕ}
    (Hz : Fin D → Matrix (Fin K) (Fin L) ℝ) (qz : Fin D → Fin K → ℝ)
    (HD : Fin s₁ → Matrix (Fin K) (Fin L) ℝ) (qD : Fin s₁ → Fin K → ℝ)
    (HU : Fin s₂ → Matrix (Fin K) (Fin L) ℝ) (qU : Fin s₂ → Fin K → ℝ)
    (z₀ : Matrix (Fin D) (Fin n) ℝ) (zDev : Fin D → Fin n → Fin L → ℝ)
    (yD₀ : Matrix (Fin s₁) (Fin n) ℝ) (yDDev : Fin s₁ → Fin n → Fin L → ℝ)
    (yU₀ : Matrix (Fin s₂) (Fin n) ℝ) (yUDev : Fin s₂ → Fin n → Fin L → ℝ)
    (k : Fin n) (s : Stage2EpigraphPoint D s₁ s₂ n) : Prop :=
  ∃ v v₁ v₂ v₃ v₄ v₅,
    IsFeasibleMod012WithDuals Hz qz HD qD HU qU z₀ zDev yD₀ yDDev yU₀ yUDev k s v v₁ v₂ v₃ v₄ v₅

/-- Optimality predicate for the repaired Stage 2 polyhedral LP (`012`). -/
def IsOptimalMod012 {D s₁ s₂ n K L : ℕ}
    (Hz : Fin D → Matrix (Fin K) (Fin L) ℝ) (qz : Fin D → Fin K → ℝ)
    (HD : Fin s₁ → Matrix (Fin K) (Fin L) ℝ) (qD : Fin s₁ → Fin K → ℝ)
    (HU : Fin s₂ → Matrix (Fin K) (Fin L) ℝ) (qU : Fin s₂ → Fin K → ℝ)
    (z₀ : Matrix (Fin D) (Fin n) ℝ) (zDev : Fin D → Fin n → Fin L → ℝ)
    (yD₀ : Matrix (Fin s₁) (Fin n) ℝ) (yDDev : Fin s₁ → Fin n → Fin L → ℝ)
    (yU₀ : Matrix (Fin s₂) (Fin n) ℝ) (yUDev : Fin s₂ → Fin n → Fin L → ℝ)
    (k : Fin n) (s : Stage2EpigraphPoint D s₁ s₂ n) : Prop :=
  IsFeasibleMod012 Hz qz HD qD HU qU z₀ zDev yD₀ yDDev yU₀ yUDev k s ∧
    ∀ s', IsFeasibleMod012 Hz qz HD qD HU qU z₀ zDev yD₀ yDDev yU₀ yUDev k s' → s'.w ≤ s.w

/-- Optimality predicate with explicit dual variables for Stage 2 polyhedral LP (`012`). -/
def IsOptimalMod012WithDuals {D s₁ s₂ n K L : ℕ}
    (Hz : Fin D → Matrix (Fin K) (Fin L) ℝ) (qz : Fin D → Fin K → ℝ)
    (HD : Fin s₁ → Matrix (Fin K) (Fin L) ℝ) (qD : Fin s₁ → Fin K → ℝ)
    (HU : Fin s₂ → Matrix (Fin K) (Fin L) ℝ) (qU : Fin s₂ → Fin K → ℝ)
    (z₀ : Matrix (Fin D) (Fin n) ℝ) (zDev : Fin D → Fin n → Fin L → ℝ)
    (yD₀ : Matrix (Fin s₁) (Fin n) ℝ) (yDDev : Fin s₁ → Fin n → Fin L → ℝ)
    (yU₀ : Matrix (Fin s₂) (Fin n) ℝ) (yUDev : Fin s₂ → Fin n → Fin L → ℝ)
    (k : Fin n) (s : Stage2EpigraphPoint D s₁ s₂ n)
    (v : Fin D → Fin K → ℝ) (v₁ : Fin s₁ → Fin K → ℝ) (v₂ : Fin s₂ → Fin K → ℝ)
    (v₃ : Fin s₁ → Fin K → ℝ) (v₄ : Fin s₂ → Fin K → ℝ) (v₅ : Fin D → Fin K → ℝ) : Prop :=
  IsFeasibleMod012WithDuals Hz qz HD qD HU qU z₀ zDev yD₀ yDDev yU₀ yUDev k s v v₁ v₂ v₃ v₄ v₅ ∧
    ∀ s' v' v₁' v₂' v₃' v₄' v₅',
      IsFeasibleMod012WithDuals Hz qz HD qD HU qU z₀ zDev yD₀ yDDev yU₀ yUDev
        k s' v' v₁' v₂' v₃' v₄' v₅' → s'.w ≤ s.w

@[simp, grind =] lemma isFeasibleMod012WithDuals_iff {D s₁ s₂ n K L : ℕ}
    {Hz : Fin D → Matrix (Fin K) (Fin L) ℝ} {qz : Fin D → Fin K → ℝ}
    {HD : Fin s₁ → Matrix (Fin K) (Fin L) ℝ} {qD : Fin s₁ → Fin K → ℝ}
    {HU : Fin s₂ → Matrix (Fin K) (Fin L) ℝ} {qU : Fin s₂ → Fin K → ℝ}
    {z₀ : Matrix (Fin D) (Fin n) ℝ} {zDev : Fin D → Fin n → Fin L → ℝ}
    {yD₀ : Matrix (Fin s₁) (Fin n) ℝ} {yDDev : Fin s₁ → Fin n → Fin L → ℝ}
    {yU₀ : Matrix (Fin s₂) (Fin n) ℝ} {yUDev : Fin s₂ → Fin n → Fin L → ℝ}
    {k : Fin n} {s : Stage2EpigraphPoint D s₁ s₂ n}
    {v : Fin D → Fin K → ℝ} {v₁ : Fin s₁ → Fin K → ℝ} {v₂ : Fin s₂ → Fin K → ℝ}
    {v₃ : Fin s₁ → Fin K → ℝ} {v₄ : Fin s₂ → Fin K → ℝ} {v₅ : Fin D → Fin K → ℝ} :
    IsFeasibleMod012WithDuals Hz qz HD qD HU qU z₀ zDev yD₀ yDDev yU₀ yUDev k s v v₁ v₂ v₃ v₄ v₅ ↔
      s.w - s.p - ((∑ r₁, s.cDes r₁) + (∑ r₂, s.cUndes r₂)) / ((s₁ + s₂ : ℕ) : ℝ) ≤ 0 ∧
      s.p - (∑ d, s.b d) / (D : ℝ) ≤ 1 ∧
      (∀ d, -s.p * z₀ d k + (∑ j, z₀ d j * s.lam j) + s.sInt d + ∑ r, qz d r * v d r ≤ 0) ∧
      (∀ d ℓ, (∑ r, Hz d r ℓ * v d r) + (∑ j, zDev d j ℓ * s.lam j) - s.p * zDev d k ℓ = 0) ∧
      (∀ r₁, s.p * yD₀ r₁ k - (∑ j, yD₀ r₁ j * s.lam j) + s.sDes r₁ +
        ∑ r, qD r₁ r * v₁ r₁ r ≤ 0) ∧
      (∀ r₁ ℓ, (∑ r, HD r₁ r ℓ * v₁ r₁ r) + s.p * yDDev r₁ k ℓ -
        ∑ j, yDDev r₁ j ℓ * s.lam j = 0) ∧
      (∀ r₂, -s.p * yU₀ r₂ k + (∑ j, yU₀ r₂ j * s.lam j) + s.sUndes r₂ +
        ∑ r, qU r₂ r * v₂ r₂ r ≤ 0) ∧
      (∀ r₂ ℓ, (∑ r, HU r₂ r ℓ * v₂ r₂ r) + (∑ j, yUDev r₂ j ℓ * s.lam j) -
        s.p * yUDev r₂ k ℓ = 0) ∧
      s.p - ∑ j, s.lam j = 0 ∧
      (∀ r₁, yD₀ r₁ k * s.cDes r₁ - s.sDes r₁ + ∑ r, qD r₁ r * v₃ r₁ r ≤ 0) ∧
      (∀ r₁ ℓ, (∑ r, HD r₁ r ℓ * v₃ r₁ r) + yDDev r₁ k ℓ * s.cDes r₁ = 0) ∧
      (∀ r₂, yU₀ r₂ k * s.cUndes r₂ - s.sUndes r₂ + ∑ r, qU r₂ r * v₄ r₂ r ≤ 0) ∧
      (∀ r₂ ℓ, (∑ r, HU r₂ r ℓ * v₄ r₂ r) + yUDev r₂ k ℓ * s.cUndes r₂ = 0) ∧
      (∀ d, z₀ d k * s.b d - s.sInt d + ∑ r, qz d r * v₅ d r ≤ 0) ∧
      (∀ d ℓ, (∑ r, Hz d r ℓ * v₅ d r) + zDev d k ℓ * s.b d = 0) ∧
      0 < s.p ∧ (∀ j, 0 ≤ s.lam j) ∧ (∀ d, 0 ≤ s.sInt d) ∧
      (∀ r₁, 0 ≤ s.sDes r₁) ∧ (∀ r₂, 0 ≤ s.sUndes r₂) ∧
      (∀ d r, 0 ≤ v d r) ∧ (∀ r₁ r, 0 ≤ v₁ r₁ r) ∧ (∀ r₂ r, 0 ≤ v₂ r₂ r) ∧
      (∀ r₁ r, 0 ≤ v₃ r₁ r) ∧ (∀ r₂ r, 0 ≤ v₄ r₂ r) ∧ (∀ d r, 0 ≤ v₅ d r) := Iff.rfl

@[simp, grind =] lemma isFeasibleMod012_iff {D s₁ s₂ n K L : ℕ}
    {Hz : Fin D → Matrix (Fin K) (Fin L) ℝ} {qz : Fin D → Fin K → ℝ}
    {HD : Fin s₁ → Matrix (Fin K) (Fin L) ℝ} {qD : Fin s₁ → Fin K → ℝ}
    {HU : Fin s₂ → Matrix (Fin K) (Fin L) ℝ} {qU : Fin s₂ → Fin K → ℝ}
    {z₀ : Matrix (Fin D) (Fin n) ℝ} {zDev : Fin D → Fin n → Fin L → ℝ}
    {yD₀ : Matrix (Fin s₁) (Fin n) ℝ} {yDDev : Fin s₁ → Fin n → Fin L → ℝ}
    {yU₀ : Matrix (Fin s₂) (Fin n) ℝ} {yUDev : Fin s₂ → Fin n → Fin L → ℝ}
    {k : Fin n} {s : Stage2EpigraphPoint D s₁ s₂ n} :
    IsFeasibleMod012 Hz qz HD qD HU qU z₀ zDev yD₀ yDDev yU₀ yUDev k s ↔
      ∃ v v₁ v₂ v₃ v₄ v₅,
        IsFeasibleMod012WithDuals Hz qz HD qD HU qU z₀ zDev yD₀ yDDev yU₀ yUDev
          k s v v₁ v₂ v₃ v₄ v₅ := Iff.rfl

lemma isOptimalMod012_iff {D s₁ s₂ n K L : ℕ}
    {Hz : Fin D → Matrix (Fin K) (Fin L) ℝ} {qz : Fin D → Fin K → ℝ}
    {HD : Fin s₁ → Matrix (Fin K) (Fin L) ℝ} {qD : Fin s₁ → Fin K → ℝ}
    {HU : Fin s₂ → Matrix (Fin K) (Fin L) ℝ} {qU : Fin s₂ → Fin K → ℝ}
    {z₀ : Matrix (Fin D) (Fin n) ℝ} {zDev : Fin D → Fin n → Fin L → ℝ}
    {yD₀ : Matrix (Fin s₁) (Fin n) ℝ} {yDDev : Fin s₁ → Fin n → Fin L → ℝ}
    {yU₀ : Matrix (Fin s₂) (Fin n) ℝ} {yUDev : Fin s₂ → Fin n → Fin L → ℝ}
    {k : Fin n} {s : Stage2EpigraphPoint D s₁ s₂ n} :
    IsOptimalMod012 Hz qz HD qD HU qU z₀ zDev yD₀ yDDev yU₀ yUDev k s ↔
      IsFeasibleMod012 Hz qz HD qD HU qU z₀ zDev yD₀ yDDev yU₀ yUDev k s ∧
        ∀ s', IsFeasibleMod012 Hz qz HD qD HU qU z₀ zDev yD₀ yDDev yU₀ yUDev k s' → s'.w ≤ s.w :=
  Iff.rfl

lemma isOptimalMod012WithDuals_iff {D s₁ s₂ n K L : ℕ}
    {Hz : Fin D → Matrix (Fin K) (Fin L) ℝ} {qz : Fin D → Fin K → ℝ}
    {HD : Fin s₁ → Matrix (Fin K) (Fin L) ℝ} {qD : Fin s₁ → Fin K → ℝ}
    {HU : Fin s₂ → Matrix (Fin K) (Fin L) ℝ} {qU : Fin s₂ → Fin K → ℝ}
    {z₀ : Matrix (Fin D) (Fin n) ℝ} {zDev : Fin D → Fin n → Fin L → ℝ}
    {yD₀ : Matrix (Fin s₁) (Fin n) ℝ} {yDDev : Fin s₁ → Fin n → Fin L → ℝ}
    {yU₀ : Matrix (Fin s₂) (Fin n) ℝ} {yUDev : Fin s₂ → Fin n → Fin L → ℝ}
    {k : Fin n} {s : Stage2EpigraphPoint D s₁ s₂ n}
    {v : Fin D → Fin K → ℝ} {v₁ : Fin s₁ → Fin K → ℝ} {v₂ : Fin s₂ → Fin K → ℝ}
    {v₃ : Fin s₁ → Fin K → ℝ} {v₄ : Fin s₂ → Fin K → ℝ} {v₅ : Fin D → Fin K → ℝ} :
    IsOptimalMod012WithDuals Hz qz HD qD HU qU z₀ zDev yD₀ yDDev yU₀ yUDev k s v v₁ v₂ v₃ v₄ v₅ ↔
      IsFeasibleMod012WithDuals Hz qz HD qD HU qU z₀ zDev yD₀ yDDev yU₀ yUDev
          k s v v₁ v₂ v₃ v₄ v₅ ∧
        ∀ s' v' v₁' v₂' v₃' v₄' v₅',
          IsFeasibleMod012WithDuals Hz qz HD qD HU qU z₀ zDev yD₀ yDDev yU₀ yUDev
            k s' v' v₁' v₂' v₃' v₄' v₅' → s'.w ≤ s.w := Iff.rfl

/-- Constraint-by-constraint polyhedral robust counterpart equivalence between
`IsFeasibleRobustStage2` (over nonempty polyhedral sets) and the repaired linear program
`IsFeasibleMod012` (``). -/
theorem isFeasibleRobustStage2_polyhedral_iff_mod012 {D s₁ s₂ n K L : ℕ}
    {Hz : Fin D → Matrix (Fin K) (Fin L) ℝ} {qz : Fin D → Fin K → ℝ}
    {HD : Fin s₁ → Matrix (Fin K) (Fin L) ℝ} {qD : Fin s₁ → Fin K → ℝ}
    {HU : Fin s₂ → Matrix (Fin K) (Fin L) ℝ} {qU : Fin s₂ → Fin K → ℝ}
    (hne_z : ∀ d : Fin D, (polyhedralSet (Hz d) (qz d)).Nonempty)
    (hne_D : ∀ r₁ : Fin s₁, (polyhedralSet (HD r₁) (qD r₁)).Nonempty)
    (hne_U : ∀ r₂ : Fin s₂, (polyhedralSet (HU r₂) (qU r₂)).Nonempty)
    (z₀ : Matrix (Fin D) (Fin n) ℝ) (zDev : Fin D → Fin n → Fin L → ℝ)
    (yD₀ : Matrix (Fin s₁) (Fin n) ℝ) (yDDev : Fin s₁ → Fin n → Fin L → ℝ)
    (yU₀ : Matrix (Fin s₂) (Fin n) ℝ) (yUDev : Fin s₂ → Fin n → Fin L → ℝ)
    (k : Fin n) (s : Stage2EpigraphPoint D s₁ s₂ n) :
    IsFeasibleRobustStage2 z₀ zDev yD₀ yDDev yU₀ yUDev
      (fun d ↦ polyhedralSet (Hz d) (qz d)) (fun r₁ ↦ polyhedralSet (HD r₁) (qD r₁))
      (fun r₂ ↦ polyhedralSet (HU r₂) (qU r₂)) k s ↔
      IsFeasibleMod012 Hz qz HD qD HU qU z₀ zDev yD₀ yDDev yU₀ yUDev k s := by
  have hflip (a₀ : Fin n → ℝ) (aDev : Fin n → Fin L → ℝ) (c : ℝ) (ζ : Fin L → ℝ) :
      -(s.p * (a₀ k + aDev k ⬝ᵥ ζ) - (∑ j, (a₀ j + aDev j ⬝ᵥ ζ) * s.lam j) - c) =
        -(s.p * (a₀ k + aDev k ⬝ᵥ ζ)) + (∑ j, (a₀ j + aDev j ⬝ᵥ ζ) * s.lam j) + c := by ring
  have hz_eq (d : Fin D) := by
    simpa only [hflip] using
      polyhedral_neg_slack_iff (hne_z d) s.p (s.sInt d) (z₀ d) s.lam (zDev d) k
  have hU_eq (r₂ : Fin s₂) := by
    simpa only [hflip] using
      polyhedral_neg_slack_iff (hne_U r₂) s.p (s.sUndes r₂) (yU₀ r₂) s.lam (yUDev r₂) k
  rw [isFeasibleRobustStage2_iff, isFeasibleMod012_iff]
  constructor
  · rintro ⟨hw, hb, hz, hD, hU, hlamSum, hcD, hcU, hbb, hp, hlam, hsI, hsD, hsU⟩
    choose v hv using fun d ↦ (hz_eq d).mp (hz d)
    choose v₁ hv₁ using fun r₁ ↦
      (polyhedral_pos_slack_iff (hne_D r₁) s.p (s.sDes r₁) (yD₀ r₁) s.lam (yDDev r₁) k).mp (hD r₁)
    choose v₂ hv₂ using fun r₂ ↦ (hU_eq r₂).mp (hU r₂)
    choose v₃ hv₃ using fun r₁ ↦ (polyhedral_scalar_mul_sub_iff (hne_D r₁)
      (yD₀ r₁ k) (s.cDes r₁) (s.sDes r₁) (yDDev r₁ k)).mp (hcD r₁)
    choose v₄ hv₄ using fun r₂ ↦ (polyhedral_scalar_mul_sub_iff (hne_U r₂)
      (yU₀ r₂ k) (s.cUndes r₂) (s.sUndes r₂) (yUDev r₂ k)).mp (hcU r₂)
    choose v₅ hv₅ using fun d ↦ (polyhedral_scalar_mul_sub_iff (hne_z d)
      (z₀ d k) (s.b d) (s.sInt d) (zDev d k)).mp (hbb d)
    exact ⟨v, v₁, v₂, v₃, v₄, v₅, hw, hb, fun d ↦ (hv d).2.2, fun d ↦ (hv d).2.1,
      fun r₁ ↦ (hv₁ r₁).2.2, fun r₁ ↦ (hv₁ r₁).2.1, fun r₂ ↦ (hv₂ r₂).2.2,
      fun r₂ ↦ (hv₂ r₂).2.1, hlamSum, fun r₁ ↦ (hv₃ r₁).2.2, fun r₁ ↦ (hv₃ r₁).2.1,
      fun r₂ ↦ (hv₄ r₂).2.2, fun r₂ ↦ (hv₄ r₂).2.1, fun d ↦ (hv₅ d).2.2,
      fun d ↦ (hv₅ d).2.1, hp, hlam, hsI, hsD, hsU, fun d ↦ (hv d).1,
      fun r₁ ↦ (hv₁ r₁).1, fun r₂ ↦ (hv₂ r₂).1, fun r₁ ↦ (hv₃ r₁).1,
      fun r₂ ↦ (hv₄ r₂).1, fun d ↦ (hv₅ d).1⟩
  · rintro ⟨v, v₁, v₂, v₃, v₄, v₅, hw, hb, hz1, hz2, hD1, hD2, hU1, hU2, hlamSum,
      hcD1, hcD2, hcU1, hcU2, hb1, hb2, hp, hlam, hsI, hsD, hsU,
      hv, hv₁, hv₂, hv₃, hv₄, hv₅⟩
    refine ⟨hw, hb, fun d ↦ (hz_eq d).mpr ⟨v d, hv d, hz2 d, hz1 d⟩,
      fun r₁ ↦ (polyhedral_pos_slack_iff (hne_D r₁) _ _ _ _ _ _).mpr
        ⟨v₁ r₁, hv₁ r₁, hD2 r₁, hD1 r₁⟩,
      fun r₂ ↦ (hU_eq r₂).mpr ⟨v₂ r₂, hv₂ r₂, hU2 r₂, hU1 r₂⟩, hlamSum,
      fun r₁ ↦ (polyhedral_scalar_mul_sub_iff (hne_D r₁) _ _ _ _).mpr
        ⟨v₃ r₁, hv₃ r₁, hcD2 r₁, hcD1 r₁⟩,
      fun r₂ ↦ (polyhedral_scalar_mul_sub_iff (hne_U r₂) _ _ _ _).mpr
        ⟨v₄ r₂, hv₄ r₂, hcU2 r₂, hcU1 r₂⟩,
      fun d ↦ (polyhedral_scalar_mul_sub_iff (hne_z d) _ _ _ _).mpr
        ⟨v₅ d, hv₅ d, hb2 d, hb1 d⟩,
      hp, hlam, hsI, hsD, hsU⟩

/-- Optimality equivalence for `` between robust Stage 2 under nonempty polyhedral
sets and the repaired linear program `IsOptimalMod012`. -/
theorem thm012_optimal_iff {D s₁ s₂ n K L : ℕ}
    {Hz : Fin D → Matrix (Fin K) (Fin L) ℝ} {qz : Fin D → Fin K → ℝ}
    {HD : Fin s₁ → Matrix (Fin K) (Fin L) ℝ} {qD : Fin s₁ → Fin K → ℝ}
    {HU : Fin s₂ → Matrix (Fin K) (Fin L) ℝ} {qU : Fin s₂ → Fin K → ℝ}
    (hne_z : ∀ d : Fin D, (polyhedralSet (Hz d) (qz d)).Nonempty)
    (hne_D : ∀ r₁ : Fin s₁, (polyhedralSet (HD r₁) (qD r₁)).Nonempty)
    (hne_U : ∀ r₂ : Fin s₂, (polyhedralSet (HU r₂) (qU r₂)).Nonempty)
    (z₀ : Matrix (Fin D) (Fin n) ℝ) (zDev : Fin D → Fin n → Fin L → ℝ)
    (yD₀ : Matrix (Fin s₁) (Fin n) ℝ) (yDDev : Fin s₁ → Fin n → Fin L → ℝ)
    (yU₀ : Matrix (Fin s₂) (Fin n) ℝ) (yUDev : Fin s₂ → Fin n → Fin L → ℝ)
    (k : Fin n) (s : Stage2EpigraphPoint D s₁ s₂ n) :
    IsOptimalRobustStage2 z₀ zDev yD₀ yDDev yU₀ yUDev
      (fun d ↦ polyhedralSet (Hz d) (qz d)) (fun r₁ ↦ polyhedralSet (HD r₁) (qD r₁))
      (fun r₂ ↦ polyhedralSet (HU r₂) (qU r₂)) k s ↔
      IsOptimalMod012 Hz qz HD qD HU qU z₀ zDev yD₀ yDDev yU₀ yUDev k s := by
  simp only [isOptimalRobustStage2_iff, isOptimalMod012_iff,
    isFeasibleRobustStage2_polyhedral_iff_mod012 hne_z hne_D hne_U]

/-- Self-evaluation feasibility at `w = 1` with zero dual multipliers for `mod012`. -/
theorem isFeasibleMod012WithDuals_selfEval {D s₁ s₂ n K L : ℕ}
    (Hz : Fin D → Matrix (Fin K) (Fin L) ℝ) (qz : Fin D → Fin K → ℝ)
    (HD : Fin s₁ → Matrix (Fin K) (Fin L) ℝ) (qD : Fin s₁ → Fin K → ℝ)
    (HU : Fin s₂ → Matrix (Fin K) (Fin L) ℝ) (qU : Fin s₂ → Fin K → ℝ)
    (z₀ : Matrix (Fin D) (Fin n) ℝ) (zDev : Fin D → Fin n → Fin L → ℝ)
    (yD₀ : Matrix (Fin s₁) (Fin n) ℝ) (yDDev : Fin s₁ → Fin n → Fin L → ℝ)
    (yU₀ : Matrix (Fin s₂) (Fin n) ℝ) (yUDev : Fin s₂ → Fin n → Fin L → ℝ) (k : Fin n) :
    IsFeasibleMod012WithDuals Hz qz HD qD HU qU z₀ zDev yD₀ yDDev yU₀ yUDev k
      ⟨1, 1, fun j ↦ if j = k then 1 else 0, 0, 0, 0, 0, 0, 0⟩ 0 0 0 0 0 0 := by
  rw [isFeasibleMod012WithDuals_iff]; dsimp only
  refine ⟨by simp, by simp, fun _ ↦ by simp, fun _ _ ↦ by simp, fun _ ↦ by simp,
    fun _ _ ↦ by simp, fun _ ↦ by simp, fun _ _ ↦ by simp, by simp, fun _ ↦ by simp,
    fun _ _ ↦ by simp, fun _ ↦ by simp, fun _ _ ↦ by simp, fun _ ↦ by simp,
    fun _ _ ↦ by simp, zero_lt_one, fun j ↦ by split_ifs <;> norm_num, fun _ ↦ le_rfl,
    fun _ ↦ le_rfl, fun _ ↦ le_rfl, fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl,
    fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl⟩

/-- Self-evaluation feasibility at `w = 1` for the Stage 2 polyhedral model `mod012`. -/
theorem isFeasibleMod012_selfEval {D s₁ s₂ n K L : ℕ}
    (Hz : Fin D → Matrix (Fin K) (Fin L) ℝ) (qz : Fin D → Fin K → ℝ)
    (HD : Fin s₁ → Matrix (Fin K) (Fin L) ℝ) (qD : Fin s₁ → Fin K → ℝ)
    (HU : Fin s₂ → Matrix (Fin K) (Fin L) ℝ) (qU : Fin s₂ → Fin K → ℝ)
    (z₀ : Matrix (Fin D) (Fin n) ℝ) (zDev : Fin D → Fin n → Fin L → ℝ)
    (yD₀ : Matrix (Fin s₁) (Fin n) ℝ) (yDDev : Fin s₁ → Fin n → Fin L → ℝ)
    (yU₀ : Matrix (Fin s₂) (Fin n) ℝ) (yUDev : Fin s₂ → Fin n → Fin L → ℝ) (k : Fin n) :
    IsFeasibleMod012 Hz qz HD qD HU qU z₀ zDev yD₀ yDDev yU₀ yUDev k
      ⟨1, 1, fun j ↦ if j = k then 1 else 0, 0, 0, 0, 0, 0, 0⟩ :=
  ⟨0, 0, 0, 0, 0, 0, isFeasibleMod012WithDuals_selfEval
    Hz qz HD qD HU qU z₀ zDev yD₀ yDDev yU₀ yUDev k⟩

/-- Stage 2 polyhedral efficiency bound (`Thm.effi6`): every optimal solution of `mod012`
satisfies `1 ≤ s.w` and `stage2Eff s ∈ Set.Ioc 0 1`. -/
theorem thm_effi6 {D s₁ s₂ n K L : ℕ}
    {Hz : Fin D → Matrix (Fin K) (Fin L) ℝ} {qz : Fin D → Fin K → ℝ}
    {HD : Fin s₁ → Matrix (Fin K) (Fin L) ℝ} {qD : Fin s₁ → Fin K → ℝ}
    {HU : Fin s₂ → Matrix (Fin K) (Fin L) ℝ} {qU : Fin s₂ → Fin K → ℝ}
    {z₀ : Matrix (Fin D) (Fin n) ℝ} {zDev : Fin D → Fin n → Fin L → ℝ}
    {yD₀ : Matrix (Fin s₁) (Fin n) ℝ} {yDDev : Fin s₁ → Fin n → Fin L → ℝ}
    {yU₀ : Matrix (Fin s₂) (Fin n) ℝ} {yUDev : Fin s₂ → Fin n → Fin L → ℝ}
    {k : Fin n} {s : Stage2EpigraphPoint D s₁ s₂ n}
    (hs : IsOptimalMod012 Hz qz HD qD HU qU z₀ zDev yD₀ yDDev yU₀ yUDev k s) :
    1 ≤ s.w ∧ stage2Eff s ∈ Set.Ioc 0 1 := by
  have hw : 1 ≤ s.w := (isOptimalMod012_iff.mp hs).2 _
    (isFeasibleMod012_selfEval Hz qz HD qD HU qU z₀ zDev yD₀ yDDev yU₀ yUDev k)
  rw [stage2Eff_def]
  exact ⟨hw, one_div_pos.mpr (by linarith), div_le_one_of_le₀ hw (by linarith)⟩

/-- Explicit-dual version of `Thm.effi6` for any optimal tuple `(s, v, v₁, v₂, v₃, v₄, v₅)`. -/
theorem thm_effi6_withDuals {D s₁ s₂ n K L : ℕ}
    {Hz : Fin D → Matrix (Fin K) (Fin L) ℝ} {qz : Fin D → Fin K → ℝ}
    {HD : Fin s₁ → Matrix (Fin K) (Fin L) ℝ} {qD : Fin s₁ → Fin K → ℝ}
    {HU : Fin s₂ → Matrix (Fin K) (Fin L) ℝ} {qU : Fin s₂ → Fin K → ℝ}
    {z₀ : Matrix (Fin D) (Fin n) ℝ} {zDev : Fin D → Fin n → Fin L → ℝ}
    {yD₀ : Matrix (Fin s₁) (Fin n) ℝ} {yDDev : Fin s₁ → Fin n → Fin L → ℝ}
    {yU₀ : Matrix (Fin s₂) (Fin n) ℝ} {yUDev : Fin s₂ → Fin n → Fin L → ℝ}
    {k : Fin n} {s : Stage2EpigraphPoint D s₁ s₂ n}
    {v : Fin D → Fin K → ℝ} {v₁ : Fin s₁ → Fin K → ℝ} {v₂ : Fin s₂ → Fin K → ℝ}
    {v₃ : Fin s₁ → Fin K → ℝ} {v₄ : Fin s₂ → Fin K → ℝ} {v₅ : Fin D → Fin K → ℝ}
    (hs : IsOptimalMod012WithDuals Hz qz HD qD HU qU z₀ zDev yD₀ yDDev yU₀ yUDev
      k s v v₁ v₂ v₃ v₄ v₅) :
    1 ≤ s.w ∧ stage2Eff s ∈ Set.Ioc 0 1 := by
  have hw : 1 ≤ s.w := (isOptimalMod012WithDuals_iff.mp hs).2 _ 0 0 0 0 0 0
    (isFeasibleMod012WithDuals_selfEval Hz qz HD qD HU qU z₀ zDev yD₀ yDDev yU₀ yUDev k)
  rw [stage2Eff_def]
  exact ⟨hw, one_div_pos.mpr (by linarith), div_le_one_of_le₀ hw (by linarith)⟩

/-- Overall efficiency equals `1` if and only if both Stage 1 and Stage 2 efficiencies equal `1`
(repairing the typo `E_k^{2*} = 1` and `E_k^{2*} = 1` at `template.tex:799`). -/
theorem polyhedral_overallEff_eq_one_iff {e1 e2 : ℝ}
    (he1 : e1 ∈ Set.Ioc 0 1) (he2 : e2 ∈ Set.Ioc 0 1) :
    overallEff e1 e2 = 1 ↔ e1 = 1 ∧ e2 = 1 := by
  rw [overallEff_def]
  refine ⟨fun h ↦ ?_, by rintro ⟨rfl, rfl⟩; norm_num⟩
  have h1 : 1 ≤ e1 := by nlinarith [he1.1, he2.1, he2.2]
  have h2 : 1 ≤ e2 := by nlinarith [he1.1, he1.2, he2.1]
  exact ⟨le_antisymm he1.2 h1, le_antisymm he2.2 h2⟩

end Stage2Polyhedral

/-! ### 3. Literal Errata Counterexamples and Non-Degenerate `Fin 2` Polyhedral Witness -/

section LiteralErrataAndWitness

/-- Literal Stage 1 polyhedral feasibility from `template.tex:727-733` omitting multiplier
nonnegativity (`0 ≤ ν, ν₁, ν₂, ν₃`) and slack nonnegativity (`0 ≤ s.sMinus`). -/
def IsFeasibleMod115LiteralNoNonneg {m D n K L : ℕ}
    (Hx : Fin m → Matrix (Fin K) (Fin L) ℝ) (qx : Fin m → Fin K → ℝ)
    (Hz : Fin D → Matrix (Fin K) (Fin L) ℝ) (qz : Fin D → Fin K → ℝ)
    (x₀ : Matrix (Fin m) (Fin n) ℝ) (xDev : Fin m → Fin n → Fin L → ℝ)
    (z₀ : Matrix (Fin D) (Fin n) ℝ) (zDev : Fin D → Fin n → Fin L → ℝ)
    (k : Fin n) (s : Stage1EpigraphPoint m D n) : Prop :=
  ∃ (ν : Fin m → Fin K → ℝ) (ν₁ : Fin D → Fin K → ℝ)
    (ν₂ : Fin D → Fin K → ℝ) (ν₃ : Fin m → Fin K → ℝ),
    s.w - s.p - (∑ d, s.b d) / (D : ℝ) ≤ 0 ∧ s.p - (∑ i, s.a i) / (m : ℝ) ≤ 1 ∧
    (∀ i, -s.p * x₀ i k + (∑ j, x₀ i j * s.lam j) + s.sMinus i + ∑ r, qx i r * ν i r ≤ 0) ∧
    (∀ i ℓ, (∑ r, Hx i r ℓ * ν i r) + (∑ j, xDev i j ℓ * s.lam j) - s.p * xDev i k ℓ = 0) ∧
    (∀ d, s.p * z₀ d k - (∑ j, z₀ d j * s.lam j) + s.sInt d + ∑ r, qz d r * ν₁ d r ≤ 0) ∧
    (∀ d ℓ, (∑ r, Hz d r ℓ * ν₁ d r) + s.p * zDev d k ℓ - ∑ j, zDev d j ℓ * s.lam j = 0) ∧
    (∀ d, z₀ d k * s.b d - s.sInt d + ∑ r, qz d r * ν₂ d r ≤ 0) ∧
    (∀ d ℓ, (∑ r, Hz d r ℓ * ν₂ d r) + zDev d k ℓ * s.b d = 0) ∧
    (∀ i, x₀ i k * s.a i - s.sMinus i + ∑ r, qx i r * ν₃ i r ≤ 0) ∧
    (∀ i ℓ, (∑ r, Hx i r ℓ * ν₃ i r) + xDev i k ℓ * s.a i = 0) ∧
    s.p - ∑ j, s.lam j = 0 ∧ 0 < s.p ∧ (∀ j, 0 ≤ s.lam j) ∧ (∀ d, 0 ≤ s.sInt d)

/-- Literal Stage 2 polyhedral feasibility (`template.tex:780-790`) capturing the `-` sign on
`cUndes`, the literal intensity equality `s.lam j = 0`, and the spurious `Ω_d` factor. -/
def IsFeasibleMod012Literal {D s₁ s₂ n K L : ℕ}
    (Hz : Fin D → Matrix (Fin K) (Fin L) ℝ) (qz : Fin D → Fin K → ℝ)
    (HD : Fin s₁ → Matrix (Fin K) (Fin L) ℝ) (qD : Fin s₁ → Fin K → ℝ)
    (HU : Fin s₂ → Matrix (Fin K) (Fin L) ℝ) (qU : Fin s₂ → Fin K → ℝ)
    (z₀ : Matrix (Fin D) (Fin n) ℝ) (zDev : Fin D → Fin n → Fin L → ℝ)
    (yD₀ : Matrix (Fin s₁) (Fin n) ℝ) (yDDev : Fin s₁ → Fin n → Fin L → ℝ)
    (yU₀ : Matrix (Fin s₂) (Fin n) ℝ) (yUDev : Fin s₂ → Fin n → Fin L → ℝ)
    (Ωz : Fin D → ℝ) (k : Fin n) (s : Stage2EpigraphPoint D s₁ s₂ n) : Prop :=
  ∃ (v : Fin D → Fin K → ℝ) (v₁ : Fin s₁ → Fin K → ℝ) (v₂ : Fin s₂ → Fin K → ℝ)
    (v₃ : Fin s₁ → Fin K → ℝ) (v₄ : Fin s₂ → Fin K → ℝ) (v₅ : Fin D → Fin K → ℝ),
    s.w - s.p - ((∑ r₁, s.cDes r₁) - (∑ r₂, s.cUndes r₂)) / ((s₁ + s₂ : ℕ) : ℝ) ≤ 0 ∧
    s.p - (∑ d, s.b d) / (D : ℝ) ≤ 1 ∧
    (∀ d, -s.p * z₀ d k + (∑ j, z₀ d j * s.lam j) + s.sInt d + ∑ r, qz d r * v d r ≤ 0) ∧
    (∀ d ℓ, (∑ r, Hz d r ℓ * v d r) + (∑ j, zDev d j ℓ * s.lam j) - s.p * zDev d k ℓ = 0) ∧
    (∀ r₁, s.p * yD₀ r₁ k - (∑ j, yD₀ r₁ j * s.lam j) + s.sDes r₁ +
      ∑ r, qD r₁ r * v₁ r₁ r ≤ 0) ∧
    (∀ r₁ ℓ, (∑ r, HD r₁ r ℓ * v₁ r₁ r) + s.p * yDDev r₁ k ℓ -
      ∑ j, yDDev r₁ j ℓ * s.lam j = 0) ∧
    (∀ r₂, -s.p * yU₀ r₂ k + (∑ j, yU₀ r₂ j * s.lam j) + s.sUndes r₂ +
      ∑ r, qU r₂ r * v₂ r₂ r ≤ 0) ∧
    (∀ r₂ ℓ, (∑ r, HU r₂ r ℓ * v₂ r₂ r) + (∑ j, yUDev r₂ j ℓ * s.lam j) -
      s.p * yUDev r₂ k ℓ = 0) ∧
    s.p - ∑ j, s.lam j = 0 ∧
    (∀ r₁, yD₀ r₁ k * s.cDes r₁ - s.sDes r₁ + ∑ r, qD r₁ r * v₃ r₁ r ≤ 0) ∧
    (∀ r₁ ℓ, (∑ r, HD r₁ r ℓ * v₃ r₁ r) + yDDev r₁ k ℓ * s.cDes r₁ = 0) ∧
    (∀ r₂, yU₀ r₂ k * s.cUndes r₂ - s.sUndes r₂ + ∑ r, qU r₂ r * v₄ r₂ r ≤ 0) ∧
    (∀ r₂ ℓ, (∑ r, HU r₂ r ℓ * v₄ r₂ r) + yUDev r₂ k ℓ * s.cUndes r₂ = 0) ∧
    (∀ d, z₀ d k * s.b d - s.sInt d + (∑ r, qz d r * v₅ d r) * Ωz d ≤ 0) ∧
    (∀ d ℓ, (∑ r, Hz d r ℓ * v₅ d r) + zDev d k ℓ * s.b d = 0) ∧
    0 < s.p ∧ (∀ j, s.lam j = 0) ∧ (∀ d, 0 ≤ s.sInt d) ∧
    (∀ r₁, 0 ≤ s.sDes r₁) ∧ (∀ r₂, 0 ≤ s.sUndes r₂) ∧
    (∀ d r, 0 ≤ v d r) ∧ (∀ r₁ r, 0 ≤ v₁ r₁ r) ∧ (∀ r₂ r, 0 ≤ v₂ r₂ r) ∧
    (∀ r₁ r, 0 ≤ v₃ r₁ r) ∧ (∀ r₂ r, 0 ≤ v₄ r₂ r) ∧ (∀ d r, 0 ≤ v₅ d r)

/-- Stage 2 polyhedral feasibility with `0 ≤ s.lam` restored while retaining the literal `-` sign
on `cUndes` from `template.tex:781`. -/
def IsFeasibleMod012LiteralNegSign {D s₁ s₂ n K L : ℕ}
    (Hz : Fin D → Matrix (Fin K) (Fin L) ℝ) (qz : Fin D → Fin K → ℝ)
    (HD : Fin s₁ → Matrix (Fin K) (Fin L) ℝ) (qD : Fin s₁ → Fin K → ℝ)
    (HU : Fin s₂ → Matrix (Fin K) (Fin L) ℝ) (qU : Fin s₂ → Fin K → ℝ)
    (z₀ : Matrix (Fin D) (Fin n) ℝ) (zDev : Fin D → Fin n → Fin L → ℝ)
    (yD₀ : Matrix (Fin s₁) (Fin n) ℝ) (yDDev : Fin s₁ → Fin n → Fin L → ℝ)
    (yU₀ : Matrix (Fin s₂) (Fin n) ℝ) (yUDev : Fin s₂ → Fin n → Fin L → ℝ)
    (k : Fin n) (s : Stage2EpigraphPoint D s₁ s₂ n) : Prop :=
  ∃ (v : Fin D → Fin K → ℝ) (v₁ : Fin s₁ → Fin K → ℝ) (v₂ : Fin s₂ → Fin K → ℝ)
    (v₃ : Fin s₁ → Fin K → ℝ) (v₄ : Fin s₂ → Fin K → ℝ) (v₅ : Fin D → Fin K → ℝ),
    s.w - s.p - ((∑ r₁, s.cDes r₁) - (∑ r₂, s.cUndes r₂)) / ((s₁ + s₂ : ℕ) : ℝ) ≤ 0 ∧
    s.p - (∑ d, s.b d) / (D : ℝ) ≤ 1 ∧
    (∀ d, -s.p * z₀ d k + (∑ j, z₀ d j * s.lam j) + s.sInt d + ∑ r, qz d r * v d r ≤ 0) ∧
    (∀ d ℓ, (∑ r, Hz d r ℓ * v d r) + (∑ j, zDev d j ℓ * s.lam j) - s.p * zDev d k ℓ = 0) ∧
    (∀ r₁, s.p * yD₀ r₁ k - (∑ j, yD₀ r₁ j * s.lam j) + s.sDes r₁ +
      ∑ r, qD r₁ r * v₁ r₁ r ≤ 0) ∧
    (∀ r₁ ℓ, (∑ r, HD r₁ r ℓ * v₁ r₁ r) + s.p * yDDev r₁ k ℓ -
      ∑ j, yDDev r₁ j ℓ * s.lam j = 0) ∧
    (∀ r₂, -s.p * yU₀ r₂ k + (∑ j, yU₀ r₂ j * s.lam j) + s.sUndes r₂ +
      ∑ r, qU r₂ r * v₂ r₂ r ≤ 0) ∧
    (∀ r₂ ℓ, (∑ r, HU r₂ r ℓ * v₂ r₂ r) + (∑ j, yUDev r₂ j ℓ * s.lam j) -
      s.p * yUDev r₂ k ℓ = 0) ∧
    s.p - ∑ j, s.lam j = 0 ∧
    (∀ r₁, yD₀ r₁ k * s.cDes r₁ - s.sDes r₁ + ∑ r, qD r₁ r * v₃ r₁ r ≤ 0) ∧
    (∀ r₁ ℓ, (∑ r, HD r₁ r ℓ * v₃ r₁ r) + yDDev r₁ k ℓ * s.cDes r₁ = 0) ∧
    (∀ r₂, yU₀ r₂ k * s.cUndes r₂ - s.sUndes r₂ + ∑ r, qU r₂ r * v₄ r₂ r ≤ 0) ∧
    (∀ r₂ ℓ, (∑ r, HU r₂ r ℓ * v₄ r₂ r) + yUDev r₂ k ℓ * s.cUndes r₂ = 0) ∧
    (∀ d, z₀ d k * s.b d - s.sInt d + ∑ r, qz d r * v₅ d r ≤ 0) ∧
    (∀ d ℓ, (∑ r, Hz d r ℓ * v₅ d r) + zDev d k ℓ * s.b d = 0) ∧
    0 < s.p ∧ (∀ j, 0 ≤ s.lam j) ∧ (∀ d, 0 ≤ s.sInt d) ∧
    (∀ r₁, 0 ≤ s.sDes r₁) ∧ (∀ r₂, 0 ≤ s.sUndes r₂) ∧
    (∀ d r, 0 ≤ v d r) ∧ (∀ r₁ r, 0 ≤ v₁ r₁ r) ∧ (∀ r₂ r, 0 ≤ v₂ r₂ r) ∧
    (∀ r₁ r, 0 ≤ v₃ r₁ r) ∧ (∀ r₂ r, 0 ≤ v₄ r₂ r) ∧ (∀ d r, 0 ≤ v₅ d r)

private noncomputable def boxH : Matrix (Fin 4) (Fin 2) ℝ :=
  Matrix.of fun r ℓ ↦
    if r = 0 ∧ ℓ = 0 then 1 else if r = 1 ∧ ℓ = 0 then -1
    else if r = 2 ∧ ℓ = 1 then 1 else if r = 3 ∧ ℓ = 1 then -1 else 0

private noncomputable def boxQ : Fin 4 → ℝ := fun _ ↦ 1 / 2

private lemma zero_mem_box : (0 : Fin 2 → ℝ) ∈ polyhedralSet boxH boxQ :=
  mem_polyhedralSet_iff.mpr fun _ ↦ by simp [boxQ]

private lemma max_neg_sub_max (t : ℝ) :
    max (-t) 0 - max t 0 + t = 0 ∧ max (-t) 0 + max t 0 = |t| := by
  by_cases ht : 0 ≤ t
  · rw [max_eq_right (neg_nonpos.mpr ht), max_eq_left ht, abs_of_nonneg ht]
    exact ⟨by ring, by ring⟩
  · push Not at ht
    rw [max_eq_left (neg_pos.mpr ht).le, max_eq_right ht.le, abs_of_neg ht]
    exact ⟨by ring, by ring⟩

private lemma box_dual_iff (a : ℝ) (c : Fin 2 → ℝ) :
    (∃ ν : Fin 4 → ℝ, (∀ r : Fin 4, 0 ≤ ν r) ∧
      (∀ ℓ : Fin 2, (∑ r : Fin 4, boxH r ℓ * ν r) + c ℓ = 0) ∧
      a + ∑ r : Fin 4, boxQ r * ν r ≤ 0) ↔
      a + (1 / 2) * (|c 0| + |c 1|) ≤ 0 := by
  constructor
  · rintro ⟨ν, hν, hlin, hobj⟩
    have h0 := hlin 0; have h1 := hlin 1
    simp only [Fin.sum_univ_four, boxH, Matrix.of_apply, Fin.isValue] at h0 h1
    norm_num at h0 h1
    have hq : ∑ r : Fin 4, boxQ r * ν r = (1 / 2) * (ν 0 + ν 1 + ν 2 + ν 3) := by
      simp [Fin.sum_univ_four, boxQ]; ring
    have hc0 : |c 0| ≤ ν 0 + ν 1 := by
      rw [show c 0 = ν 1 - ν 0 by linarith]
      exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (hν 1), abs_of_nonneg (hν 0), add_comm])
    have hc1 : |c 1| ≤ ν 2 + ν 3 := by
      rw [show c 1 = ν 3 - ν 2 by linarith]
      exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (hν 3), abs_of_nonneg (hν 2), add_comm])
    linarith
  · intro hle
    let ν : Fin 4 → ℝ := ![max (-c 0) 0, max (c 0) 0, max (-c 1) 0, max (c 1) 0]
    refine ⟨ν, fun r ↦ by fin_cases r <;> exact le_max_right _ _, fun ℓ ↦ ?_, ?_⟩
    · fin_cases ℓ <;>
        [simp only [Fin.sum_univ_four, boxH, Matrix.of_apply, Fin.isValue, ν];
         simp only [Fin.sum_univ_four, boxH, Matrix.of_apply, Fin.isValue, ν]] <;>
        [ (norm_num; exact (max_neg_sub_max (c 0)).1);
          (norm_num; exact (max_neg_sub_max (c 1)).1) ]
    · have hq : ∑ r : Fin 4, boxQ r * ν r = (1 / 2) * (|c 0| + |c 1|) := by
        simp only [Fin.sum_univ_four, boxQ, ν]
        norm_num; linarith [(max_neg_sub_max (c 0)).2, (max_neg_sub_max (c 1)).2]
      linarith

private noncomputable def exX0 : Matrix (Fin 1) (Fin 2) ℝ := fun _ j ↦ if j = 0 then 2 else 4
private noncomputable def exZ0 : Matrix (Fin 1) (Fin 2) ℝ := fun _ _ ↦ 2
private noncomputable def exYD0 : Matrix (Fin 1) (Fin 2) ℝ := fun _ j ↦ if j = 0 then 4 else 2
private noncomputable def exYU0 : Matrix (Fin 1) (Fin 2) ℝ := fun _ j ↦ if j = 0 then 2 else 4
private noncomputable def exDev12 : Fin 1 → Fin 2 → Fin 2 → ℝ :=
  fun _ j _ ↦ if j = 0 then (1 / 2 : ℝ) else 1
private noncomputable def exDevZ : Fin 1 → Fin 2 → Fin 2 → ℝ := fun _ _ _ ↦ (1 / 2 : ℝ)

private lemma ex_x0_pos : ∀ i j, 0 < exX0 i j := fun _ j ↦ by fin_cases j <;> simp [exX0]
private lemma ex_z0_pos : ∀ d j, 0 < exZ0 d j := fun _ _ ↦ by simp [exZ0]
private lemma ex_yD0_pos : ∀ r₁ j, 0 < exYD0 r₁ j := fun _ j ↦ by fin_cases j <;> simp [exYD0]
private lemma ex_yU0_pos : ∀ r₂ j, 0 < exYU0 r₂ j := fun _ j ↦ by fin_cases j <;> simp [exYU0]
private lemma ex_devZ_ne : ∀ d j ℓ, exDevZ d j ℓ ≠ 0 := fun _ _ _ ↦ by simp [exDevZ]
private lemma ex_dev12_ne : ∀ i j ℓ, exDev12 i j ℓ ≠ 0 :=
  fun _ j _ ↦ by fin_cases j <;> simp [exDev12]

/-- Concrete `Fin 2` witness showing that omitting multiplier nonnegativity `0 ≤ ν` and slack
nonnegativity `0 ≤ s.sMinus` (`template.tex:727-733`) makes an infeasible-in-`mod1.13` point
with `w` strictly above the `mod1.13` optimum feasible in `IsFeasibleMod115LiteralNoNonneg`. -/
theorem exists_mod115_literal_unsound_without_nonneg :
    ∃ (Hx : Fin 1 → Matrix (Fin 4) (Fin 2) ℝ) (qx : Fin 1 → Fin 4 → ℝ)
      (Hz : Fin 1 → Matrix (Fin 4) (Fin 2) ℝ) (qz : Fin 1 → Fin 4 → ℝ)
      (x₀ : Matrix (Fin 1) (Fin 2) ℝ) (xDev : Fin 1 → Fin 2 → Fin 2 → ℝ)
      (z₀ : Matrix (Fin 1) (Fin 2) ℝ) (zDev : Fin 1 → Fin 2 → Fin 2 → ℝ)
      (sInf sOpt : Stage1EpigraphPoint 1 1 2),
      (∀ i, (polyhedralSet (Hx i) (qx i)).Nonempty) ∧
      (∀ d, (polyhedralSet (Hz d) (qz d)).Nonempty) ∧
      (∀ i j, 0 < x₀ i j) ∧ (∀ d j, 0 < z₀ d j) ∧
      (∀ i j ℓ, xDev i j ℓ ≠ 0) ∧ (∀ d j ℓ, zDev d j ℓ ≠ 0) ∧
      IsFeasibleMod115LiteralNoNonneg Hx qx Hz qz x₀ xDev z₀ zDev 0 sInf ∧
      ¬ IsFeasibleMod113 x₀ xDev z₀ zDev
          (fun i ↦ polyhedralSet (Hx i) (qx i))
          (fun d ↦ polyhedralSet (Hz d) (qz d)) 0 sInf ∧
      IsOptimalMod113 x₀ xDev z₀ zDev
        (fun i ↦ polyhedralSet (Hx i) (qx i))
        (fun d ↦ polyhedralSet (Hz d) (qz d)) 0 sOpt ∧
      sOpt.w < sInf.w := by
  let H : Fin 1 → Matrix (Fin 4) (Fin 2) ℝ := fun _ ↦ boxH
  let q : Fin 1 → Fin 4 → ℝ := fun _ ↦ boxQ
  let sInf : Stage1EpigraphPoint 1 1 2 :=
    ⟨2, 1, fun j ↦ if j = 0 then 1 else 0, 0, 0, 0, fun _ ↦ 1⟩
  let sOpt : Stage1EpigraphPoint 1 1 2 :=
    ⟨1, 1, fun j ↦ if j = 0 then 1 else 0, 0, 0, 0, 0⟩
  have hopt : IsOptimalMod113 exX0 exDev12 exZ0 exDevZ
      (fun i ↦ polyhedralSet (H i) (q i)) (fun d ↦ polyhedralSet (H d) (q d)) 0 sOpt := by
    rw [theoremR1_mod115_optimal_iff (fun _ ↦ ⟨0, zero_mem_box⟩)
      (fun _ ↦ ⟨0, zero_mem_box⟩), isOptimalMod115_iff]
    refine ⟨isFeasibleMod115_selfEval H q H q exX0 exDev12 exZ0 exDevZ 0, fun s' hs' ↦ ?_⟩
    rw [← isFeasibleMod113_polyhedral_iff_mod115 (fun _ ↦ ⟨0, zero_mem_box⟩)
      (fun _ ↦ ⟨0, zero_mem_box⟩), isFeasibleMod113_iff] at hs'
    rcases hs' with ⟨hw', ha', hx', hz', hb', haB', hlamSum', _, hlamN', hsM', hsI'⟩
    have hx0 := hx' 0 0 zero_mem_box; have hz0 := hz' 0 0 zero_mem_box
    have hb0 := hb' 0 0 zero_mem_box; have ha0 := haB' 0 0 zero_mem_box
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [Fin.sum_univ_one, Fin.sum_univ_two, Fin.isValue, h10, ↓reduceIte,
      Nat.cast_one, div_one, dotProduct_zero, add_zero, exX0, exZ0]
      at hw' ha' hx0 hz0 hb0 ha0 hlamSum'
    dsimp only [sOpt]
    linarith [hlamN' 1, hsM' 0, hsI' 0]
  refine ⟨H, q, H, q, exX0, exDev12, exZ0, exDevZ, sInf, sOpt,
    fun _ ↦ ⟨0, zero_mem_box⟩, fun _ ↦ ⟨0, zero_mem_box⟩, ex_x0_pos, ex_z0_pos,
    ex_dev12_ne, ex_devZ_ne, ?_, ?_, hopt, by dsimp [sOpt, sInf]; norm_num⟩
  · refine ⟨0, 0, fun _ ↦ ![-11 / 2, -5, -11 / 2, -5], 0, ?_⟩
    dsimp only [sInf]
    refine ⟨by norm_num, by norm_num, Fin.forall_fin_one.mpr (by simp [exX0]),
      fun _ ℓ ↦ by fin_cases ℓ <;> simp [exDev12],
      Fin.forall_fin_one.mpr (by simp [exZ0]), fun _ ℓ ↦ by fin_cases ℓ <;> simp [exDevZ],
      Fin.forall_fin_one.mpr (by simp [Fin.sum_univ_four, exZ0, q, boxQ]; norm_num),
      fun _ ℓ ↦ by fin_cases ℓ <;> simp [Fin.sum_univ_four, H, boxH, exDevZ] <;> norm_num,
      Fin.forall_fin_one.mpr (by simp), fun _ _ ↦ by simp, by simp, zero_lt_one,
      fun j ↦ by fin_cases j <;> norm_num, fun _ ↦ le_rfl⟩
  · intro h113
    rw [isFeasibleMod113_iff] at h113
    have hb0 := h113.2.2.2.2.1 0 0 zero_mem_box
    simp only [dotProduct_zero, add_zero, exZ0, sInf] at hb0
    norm_num at hb0

/-- Concrete `Fin 2` witness showing that even with multiplier nonnegativity `0 ≤ ν, ν₁, ν₂, ν₃`
and nonempty polyhedra, omitting `0 ≤ s.sMinus` breaks `mod1.13 ↔ mod1.15`. -/
theorem exists_mod115_missing_sMinus_nonneg_breaks_equiv :
    ∃ (Hx : Fin 1 → Matrix (Fin 4) (Fin 2) ℝ) (qx : Fin 1 → Fin 4 → ℝ)
      (Hz : Fin 1 → Matrix (Fin 4) (Fin 2) ℝ) (qz : Fin 1 → Fin 4 → ℝ)
      (x₀ : Matrix (Fin 1) (Fin 2) ℝ) (xDev : Fin 1 → Fin 2 → Fin 2 → ℝ)
      (z₀ : Matrix (Fin 1) (Fin 2) ℝ) (zDev : Fin 1 → Fin 2 → Fin 2 → ℝ)
      (s : Stage1EpigraphPoint 1 1 2)
      (ν : Fin 1 → Fin 4 → ℝ) (ν₁ : Fin 1 → Fin 4 → ℝ)
      (ν₂ : Fin 1 → Fin 4 → ℝ) (ν₃ : Fin 1 → Fin 4 → ℝ),
      (∀ i, (polyhedralSet (Hx i) (qx i)).Nonempty) ∧
      (∀ d, (polyhedralSet (Hz d) (qz d)).Nonempty) ∧
      (∀ i j, 0 < x₀ i j) ∧ (∀ d j, 0 < z₀ d j) ∧
      (∀ i j ℓ, xDev i j ℓ ≠ 0) ∧ (∀ d j ℓ, zDev d j ℓ ≠ 0) ∧
      (s.w - s.p - (∑ d : Fin 1, s.b d) / (1 : ℝ) ≤ 0 ∧
       s.p - (∑ i : Fin 1, s.a i) / (1 : ℝ) ≤ 1 ∧
       (∀ i : Fin 1, -s.p * x₀ i 0 + (∑ j : Fin 2, x₀ i j * s.lam j) + s.sMinus i +
         ∑ r : Fin 4, qx i r * ν i r ≤ 0) ∧
       (∀ i : Fin 1, ∀ ℓ : Fin 2,
         (∑ r : Fin 4, Hx i r ℓ * ν i r) + (∑ j : Fin 2, xDev i j ℓ * s.lam j) -
           s.p * xDev i 0 ℓ = 0) ∧
       (∀ d : Fin 1, s.p * z₀ d 0 - (∑ j : Fin 2, z₀ d j * s.lam j) + s.sInt d +
         ∑ r : Fin 4, qz d r * ν₁ d r ≤ 0) ∧
       (∀ d : Fin 1, ∀ ℓ : Fin 2,
         (∑ r : Fin 4, Hz d r ℓ * ν₁ d r) + s.p * zDev d 0 ℓ -
           ∑ j : Fin 2, zDev d j ℓ * s.lam j = 0) ∧
       (∀ d : Fin 1, z₀ d 0 * s.b d - s.sInt d + ∑ r : Fin 4, qz d r * ν₂ d r ≤ 0) ∧
       (∀ d : Fin 1, ∀ ℓ : Fin 2,
         (∑ r : Fin 4, Hz d r ℓ * ν₂ d r) + zDev d 0 ℓ * s.b d = 0) ∧
       (∀ i : Fin 1, x₀ i 0 * s.a i - s.sMinus i + ∑ r : Fin 4, qx i r * ν₃ i r ≤ 0) ∧
       (∀ i : Fin 1, ∀ ℓ : Fin 2,
         (∑ r : Fin 4, Hx i r ℓ * ν₃ i r) + xDev i 0 ℓ * s.a i = 0) ∧
       s.p - ∑ j : Fin 2, s.lam j = 0 ∧ 0 < s.p ∧ (∀ j : Fin 2, 0 ≤ s.lam j) ∧
       (∀ d : Fin 1, 0 ≤ s.sInt d) ∧ (∀ i r, 0 ≤ ν i r) ∧ (∀ d r, 0 ≤ ν₁ d r) ∧
       (∀ d r, 0 ≤ ν₂ d r) ∧ (∀ i r, 0 ≤ ν₃ i r)) ∧
      ¬ IsFeasibleMod113 x₀ xDev z₀ zDev
          (fun i ↦ polyhedralSet (Hx i) (qx i))
          (fun d ↦ polyhedralSet (Hz d) (qz d)) 0 s ∧
      ¬ IsFeasibleMod115 Hx qx Hz qz x₀ xDev z₀ zDev 0 s := by
  let H : Fin 1 → Matrix (Fin 4) (Fin 2) ℝ := fun _ ↦ boxH
  let q : Fin 1 → Fin 4 → ℝ := fun _ ↦ boxQ
  let s : Stage1EpigraphPoint 1 1 2 :=
    ⟨1 / 4, 1 / 4, ![0, 1 / 4], ![-3 / 4], ![0], ![-3 / 4], ![0]⟩
  let ν : Fin 1 → Fin 4 → ℝ := fun _ ↦ ![0, 1 / 8, 0, 1 / 8]
  let ν₃ : Fin 1 → Fin 4 → ℝ := fun _ ↦ ![3 / 8, 0, 3 / 8, 0]
  refine ⟨H, q, H, q, exX0, exDev12, exZ0, exDevZ, s, ν, 0, 0, ν₃,
    fun _ ↦ ⟨0, zero_mem_box⟩, fun _ ↦ ⟨0, zero_mem_box⟩, ex_x0_pos, ex_z0_pos,
    ex_dev12_ne, ex_devZ_ne, ?_, ?_, ?_⟩
  · dsimp only [s, ν, ν₃]
    refine ⟨by norm_num, by norm_num,
      Fin.forall_fin_one.mpr (by
        simp [Fin.sum_univ_four, Fin.sum_univ_two, exX0, q, boxQ]; norm_num),
      fun _ ℓ ↦ by fin_cases ℓ <;>
        simp [Fin.sum_univ_four, Fin.sum_univ_two, H, boxH, exDev12] <;> norm_num,
      Fin.forall_fin_one.mpr (by simp [Fin.sum_univ_two, exZ0]; norm_num),
      fun _ ℓ ↦ by fin_cases ℓ <;> simp [Fin.sum_univ_two, exDevZ] <;> norm_num,
      Fin.forall_fin_one.mpr (by simp), fun _ _ ↦ by simp,
      Fin.forall_fin_one.mpr (by simp [Fin.sum_univ_four, exX0, q, boxQ]; norm_num),
      fun _ ℓ ↦ by fin_cases ℓ <;> simp [Fin.sum_univ_four, H, boxH, exDev12] <;> norm_num,
      by simp [Fin.sum_univ_two], by norm_num,
      fun j ↦ by fin_cases j <;> norm_num, fun _ ↦ by norm_num,
      fun _ r ↦ by fin_cases r <;> norm_num, fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl,
      fun _ r ↦ by fin_cases r <;> norm_num⟩
  · intro h113
    have hm := (isFeasibleMod113_iff.mp h113).2.2.2.2.2.2.2.2.2.1 0
    dsimp only [s] at hm; norm_num at hm
  · intro h115
    rcases h115 with ⟨_, _, _, _, h⟩
    have hm := (isFeasibleMod115WithDuals_iff.mp h).2.2.2.2.2.2.2.2.2.2.2.2.2.1 0
    dsimp only [s] at hm; norm_num at hm

/-- Concrete `m = 2` witness showing that sharing an unindexed dual multiplier `ν` across
input constraints `i = 0, 1` (`template.tex:727-728`) makes a `mod1.13`-feasible point
infeasible. -/
theorem exists_mod115_unindexed_duals_breaks_equiv :
    ∃ (Hx : Fin 2 → Matrix (Fin 4) (Fin 2) ℝ) (qx : Fin 2 → Fin 4 → ℝ)
      (Hz : Fin 1 → Matrix (Fin 4) (Fin 2) ℝ) (qz : Fin 1 → Fin 4 → ℝ)
      (x₀ : Matrix (Fin 2) (Fin 2) ℝ) (xDev : Fin 2 → Fin 2 → Fin 2 → ℝ)
      (z₀ : Matrix (Fin 1) (Fin 2) ℝ) (zDev : Fin 1 → Fin 2 → Fin 2 → ℝ)
      (s : Stage1EpigraphPoint 2 1 2),
      (∀ i, (polyhedralSet (Hx i) (qx i)).Nonempty) ∧
      (∀ d, (polyhedralSet (Hz d) (qz d)).Nonempty) ∧
      (∀ i j, 0 < x₀ i j) ∧ (∀ d j, 0 < z₀ d j) ∧
      (∀ i j ℓ, xDev i j ℓ ≠ 0) ∧ (∀ d j ℓ, zDev d j ℓ ≠ 0) ∧
      IsFeasibleMod113 x₀ xDev z₀ zDev
        (fun i ↦ polyhedralSet (Hx i) (qx i))
        (fun d ↦ polyhedralSet (Hz d) (qz d)) 0 s ∧
      ¬ ∃ ν : Fin 4 → ℝ, (∀ r : Fin 4, 0 ≤ ν r) ∧
        (∀ i : Fin 2, ∀ ℓ : Fin 2,
          (∑ r : Fin 4, Hx i r ℓ * ν r) + (∑ j : Fin 2, xDev i j ℓ * s.lam j) -
            s.p * xDev i 0 ℓ = 0) ∧
        (∀ i : Fin 2, -s.p * x₀ i 0 + (∑ j : Fin 2, x₀ i j * s.lam j) + s.sMinus i +
          ∑ r : Fin 4, qx i r * ν r ≤ 0) := by
  let Hx : Fin 2 → Matrix (Fin 4) (Fin 2) ℝ := fun _ ↦ boxH
  let qx : Fin 2 → Fin 4 → ℝ := fun _ ↦ boxQ
  let Hz : Fin 1 → Matrix (Fin 4) (Fin 2) ℝ := fun _ ↦ boxH
  let qz : Fin 1 → Fin 4 → ℝ := fun _ ↦ boxQ
  let x₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![4, 2], ![4, 2]]
  let xDev : Fin 2 → Fin 2 → Fin 2 → ℝ := fun i j _ ↦
    if i = 0 then (if j = 0 then 1 / 2 else 1) else (if j = 0 then 1 else 1 / 2)
  let s : Stage1EpigraphPoint 2 1 2 := ⟨1, 1, ![0, 1], ![1, 1], ![0], ![0, 0], ![0]⟩
  let ν : Fin 2 → Fin 4 → ℝ :=
    fun i ↦ if i = 0 then ![0, 1 / 2, 0, 1 / 2] else ![1 / 2, 0, 1 / 2, 0]
  refine ⟨Hx, qx, Hz, qz, x₀, xDev, exZ0, exDevZ, s,
    fun _ ↦ ⟨0, zero_mem_box⟩, fun _ ↦ ⟨0, zero_mem_box⟩,
    fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [x₀], ex_z0_pos,
    fun i j _ ↦ by fin_cases i <;> fin_cases j <;> norm_num [xDev], ex_devZ_ne, ?_, ?_⟩
  · rw [isFeasibleMod113_polyhedral_iff_mod115 (fun _ ↦ ⟨0, zero_mem_box⟩)
      (fun _ ↦ ⟨0, zero_mem_box⟩)]
    refine ⟨ν, 0, 0, 0, ?_⟩
    dsimp only [s, ν]
    refine ⟨by norm_num, by norm_num,
      fun i ↦ by fin_cases i <;>
        simp [Fin.sum_univ_four, Fin.sum_univ_two, x₀, boxQ] <;> norm_num,
      fun i ℓ ↦ by fin_cases i <;> fin_cases ℓ <;>
        simp [Fin.sum_univ_four, Fin.sum_univ_two, boxH, xDev] <;> norm_num,
      Fin.forall_fin_one.mpr (by simp [Fin.sum_univ_two, exZ0]),
      fun _ ℓ ↦ by fin_cases ℓ <;> simp [Fin.sum_univ_two, exDevZ],
      Fin.forall_fin_one.mpr (by simp), fun _ _ ↦ by simp,
      fun i ↦ by fin_cases i <;> simp, fun i _ ↦ by fin_cases i <;> simp,
      by simp [Fin.sum_univ_two], zero_lt_one,
      fun j ↦ by fin_cases j <;> norm_num, fun i ↦ by fin_cases i <;> norm_num,
      fun _ ↦ by norm_num, fun i r ↦ by fin_cases i <;> fin_cases r <;> norm_num,
      fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl⟩
  · rintro ⟨u, _, hlin, _⟩
    have h0 := hlin 0 0
    have h1 := hlin 1 0
    simp only [Fin.sum_univ_four, Fin.sum_univ_two, Hx, boxH, Matrix.of_apply, Fin.isValue,
      xDev, s, ↓reduceIte] at h0 h1
    norm_num at h0 h1
    linarith

/-- Concrete witness showing that omitting nonemptiness of `polyhedralSet` breaks
`mod1.13 ↔ mod1.15`. -/
theorem exists_mod115_empty_polyhedron_breaks_equiv :
    ∃ (Hx : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ) (qx : Fin 1 → Fin 2 → ℝ)
      (Hz : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ) (qz : Fin 1 → Fin 2 → ℝ)
      (x₀ : Matrix (Fin 1) (Fin 1) ℝ) (xDev : Fin 1 → Fin 1 → Fin 2 → ℝ)
      (z₀ : Matrix (Fin 1) (Fin 1) ℝ) (zDev : Fin 1 → Fin 1 → Fin 2 → ℝ)
      (s : Stage1EpigraphPoint 1 1 1),
      (∀ i j, 0 < x₀ i j) ∧ (∀ d j, 0 < z₀ d j) ∧
      (∀ i j ℓ, xDev i j ℓ ≠ 0) ∧ (∀ d j ℓ, zDev d j ℓ ≠ 0) ∧
      polyhedralSet (Hx 0) (qx 0) = ∅ ∧
      (polyhedralSet (Hz 0) (qz 0)).Nonempty ∧
      IsFeasibleMod113 x₀ xDev z₀ zDev
        (fun i ↦ polyhedralSet (Hx i) (qx i))
        (fun d ↦ polyhedralSet (Hz d) (qz d)) 0 s ∧
      ¬ IsFeasibleMod115 Hx qx Hz qz x₀ xDev z₀ zDev 0 s := by
  let Hx : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ Matrix.of ![![-1, 0], ![1, 0]]
  let qx : Fin 1 → Fin 2 → ℝ := fun _ ↦ ![0, -1]
  let Hz : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ Matrix.of ![![1, 0], ![0, 1]]
  let qz : Fin 1 → Fin 2 → ℝ := fun _ ↦ ![1, 1]
  let x₀ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![2]]
  let z₀ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![2]]
  let xDev : Fin 1 → Fin 1 → Fin 2 → ℝ := fun _ _ _ ↦ 1
  let zDev : Fin 1 → Fin 1 → Fin 2 → ℝ := fun _ _ _ ↦ 1
  let s : Stage1EpigraphPoint 1 1 1 := ⟨2, 2, ![2], ![1], ![0], ![1], ![0]⟩
  have hempty : polyhedralSet (Hx 0) (qx 0) = ∅ := by
    ext ζ
    simp only [Set.mem_empty_iff_false, iff_false, mem_polyhedralSet_iff]
    intro hζ
    have h0 := hζ 0; have h1 := hζ 1
    simp [Hx, qx, mulVec, dotProduct] at h0 h1
    linarith
  have hnez : (polyhedralSet (Hz 0) (qz 0)).Nonempty :=
    ⟨0, mem_polyhedralSet_iff.mpr fun r ↦ by fin_cases r <;> simp [Hz, qz]⟩
  refine ⟨Hx, qx, Hz, qz, x₀, xDev, z₀, zDev, s, fun _ _ ↦ by simp [x₀],
    fun _ _ ↦ by simp [z₀], fun _ _ _ ↦ one_ne_zero, fun _ _ _ ↦ one_ne_zero,
    hempty, hnez, ?_, ?_⟩
  · rw [isFeasibleMod113_iff]
    refine ⟨by simp [s], by simp [s]; norm_num,
      fun i ζ hζ ↦ by fin_cases i; rw [hempty] at hζ; exact False.elim (Set.notMem_empty ζ hζ),
      fun d ζ _ ↦ by fin_cases d; simp [s, z₀, zDev]; linarith,
      fun d ζ _ ↦ by fin_cases d; simp [s, z₀, zDev],
      fun i ζ hζ ↦ by fin_cases i; rw [hempty] at hζ; exact False.elim (Set.notMem_empty ζ hζ),
      by simp [s], by norm_num [s], fun _ ↦ by norm_num [s],
      fun _ ↦ by norm_num [s], fun _ ↦ by norm_num [s]⟩
  · rintro ⟨_, _, _, ν₃, h⟩
    have hlin := (isFeasibleMod115WithDuals_iff.mp h).2.2.2.2.2.2.2.2.2.1 0 1
    simp [Fin.sum_univ_two, Hx, xDev, s] at hlin

/-- The literal Stage 2 polyhedral model (`template.tex:789` `λ'_j = 0`) is unconditionally
infeasible because `0 < s.p` contradicts `s.p - ∑ j, s.lam j = 0`. -/
theorem not_exists_isFeasibleMod012Literal {D s₁ s₂ n K L : ℕ}
    (Hz : Fin D → Matrix (Fin K) (Fin L) ℝ) (qz : Fin D → Fin K → ℝ)
    (HD : Fin s₁ → Matrix (Fin K) (Fin L) ℝ) (qD : Fin s₁ → Fin K → ℝ)
    (HU : Fin s₂ → Matrix (Fin K) (Fin L) ℝ) (qU : Fin s₂ → Fin K → ℝ)
    (z₀ : Matrix (Fin D) (Fin n) ℝ) (zDev : Fin D → Fin n → Fin L → ℝ)
    (yD₀ : Matrix (Fin s₁) (Fin n) ℝ) (yDDev : Fin s₁ → Fin n → Fin L → ℝ)
    (yU₀ : Matrix (Fin s₂) (Fin n) ℝ) (yUDev : Fin s₂ → Fin n → Fin L → ℝ)
    (Ωz : Fin D → ℝ) (k : Fin n) :
    ¬ ∃ s : Stage2EpigraphPoint D s₁ s₂ n,
      IsFeasibleMod012Literal Hz qz HD qD HU qU z₀ zDev yD₀ yDDev yU₀ yUDev Ωz k s := by
  rintro ⟨s, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hlamSum, _, _, _, _, _, _,
    hpPos, hlamZero, _⟩
  have hsum : ∑ j : Fin n, s.lam j = 0 := Finset.sum_eq_zero fun j _ ↦ hlamZero j
  linarith

/-- Non-degenerate `Fin 2` witness with positive data, nonempty polyhedra, and nonzero
deviations showing that `IsFeasibleMod012Literal` has an empty feasible set while
`IsFeasibleMod012` is nonempty. -/
theorem exists_mod012_literal_empty :
    ∃ (Hz : Fin 1 → Matrix (Fin 4) (Fin 2) ℝ) (qz : Fin 1 → Fin 4 → ℝ)
      (HD : Fin 1 → Matrix (Fin 4) (Fin 2) ℝ) (qD : Fin 1 → Fin 4 → ℝ)
      (HU : Fin 1 → Matrix (Fin 4) (Fin 2) ℝ) (qU : Fin 1 → Fin 4 → ℝ)
      (z₀ : Matrix (Fin 1) (Fin 2) ℝ) (zDev : Fin 1 → Fin 2 → Fin 2 → ℝ)
      (yD₀ : Matrix (Fin 1) (Fin 2) ℝ) (yDDev : Fin 1 → Fin 2 → Fin 2 → ℝ)
      (yU₀ : Matrix (Fin 1) (Fin 2) ℝ) (yUDev : Fin 1 → Fin 2 → Fin 2 → ℝ)
      (Ωz : Fin 1 → ℝ) (k : Fin 2),
      (∀ d, (polyhedralSet (Hz d) (qz d)).Nonempty) ∧
      (∀ r₁, (polyhedralSet (HD r₁) (qD r₁)).Nonempty) ∧
      (∀ r₂, (polyhedralSet (HU r₂) (qU r₂)).Nonempty) ∧
      (∀ d j, 0 < z₀ d j) ∧ (∀ r₁ j, 0 < yD₀ r₁ j) ∧ (∀ r₂ j, 0 < yU₀ r₂ j) ∧
      (∀ d, 0 < Ωz d) ∧
      (∀ d j ℓ, zDev d j ℓ ≠ 0) ∧ (∀ r₁ j ℓ, yDDev r₁ j ℓ ≠ 0) ∧
      (∀ r₂ j ℓ, yUDev r₂ j ℓ ≠ 0) ∧
      {s : Stage2EpigraphPoint 1 1 1 2 |
        IsFeasibleMod012Literal Hz qz HD qD HU qU z₀ zDev yD₀ yDDev yU₀ yUDev Ωz k s} = ∅ ∧
      (∃ s : Stage2EpigraphPoint 1 1 1 2,
        IsFeasibleMod012 Hz qz HD qD HU qU z₀ zDev yD₀ yDDev yU₀ yUDev k s) := by
  let H : Fin 1 → Matrix (Fin 4) (Fin 2) ℝ := fun _ ↦ boxH
  let q : Fin 1 → Fin 4 → ℝ := fun _ ↦ boxQ
  refine ⟨H, q, H, q, H, q, exZ0, exDevZ, exYD0, exDev12, exYU0, exDev12,
    fun _ ↦ 1, 0, fun _ ↦ ⟨0, zero_mem_box⟩, fun _ ↦ ⟨0, zero_mem_box⟩,
    fun _ ↦ ⟨0, zero_mem_box⟩, ex_z0_pos, ex_yD0_pos, ex_yU0_pos, fun _ ↦ zero_lt_one,
    ex_devZ_ne, ex_dev12_ne, ex_dev12_ne, ?_,
    ⟨_, isFeasibleMod012_selfEval H q H q H q exZ0 exDevZ exYD0 exDev12 exYU0 exDev12 0⟩⟩
  ext s
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  intro hs
  exact not_exists_isFeasibleMod012Literal H q H q H q exZ0 exDevZ exYD0 exDev12
    exYU0 exDev12 (fun _ ↦ 1) 0 ⟨s, hs⟩

private lemma exMod012NegSign_feasible (M : ℝ) (hM : 0 ≤ M) :
    IsFeasibleMod012LiteralNegSign (fun _ ↦ boxH) (fun _ ↦ boxQ) (fun _ ↦ boxH)
      (fun _ ↦ boxQ) (fun _ ↦ boxH) (fun _ ↦ boxQ) exZ0 exDevZ exYD0 exDev12
      exYU0 exDev12 0
      ⟨1 + M / 2, 1, fun j ↦ if j = 0 then 1 else 0, 0, 0, 0, 0, 0, fun _ ↦ -M⟩ := by
  refine ⟨0, 0, 0, 0, fun _ ↦ ![M / 2, 0, M / 2, 0], 0, ?_⟩
  dsimp only
  refine ⟨by norm_num, by simp, Fin.forall_fin_one.mpr (by simp [exZ0]),
    fun _ ℓ ↦ by fin_cases ℓ <;> simp [exDevZ],
    Fin.forall_fin_one.mpr (by simp [exYD0]),
    fun _ ℓ ↦ by fin_cases ℓ <;> simp [exDev12],
    Fin.forall_fin_one.mpr (by simp [exYU0]),
    fun _ ℓ ↦ by fin_cases ℓ <;> simp [exDev12], by simp,
    Fin.forall_fin_one.mpr (by simp), fun _ _ ↦ by simp,
    Fin.forall_fin_one.mpr (by simp [Fin.sum_univ_four, exYU0, boxQ]; linarith),
    fun _ ℓ ↦ by fin_cases ℓ <;> simp [Fin.sum_univ_four, boxH, exDev12] <;> linarith,
    Fin.forall_fin_one.mpr (by simp), fun _ _ ↦ by simp, zero_lt_one,
    fun j ↦ by fin_cases j <;> norm_num, fun _ ↦ le_rfl, fun _ ↦ le_rfl, fun _ ↦ le_rfl,
    fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl,
    fun _ r ↦ by fin_cases r <;> dsimp <;> linarith, fun _ _ ↦ le_rfl⟩

/-- Non-degenerate `Fin 2` witness showing that even with `0 ≤ s.lam` restored, retaining the
literal `-` sign on `cUndes` (`template.tex:781`) makes Model `012` unbounded above. -/
theorem exists_mod012_literal_sign_unbounded :
    ∃ (Hz : Fin 1 → Matrix (Fin 4) (Fin 2) ℝ) (qz : Fin 1 → Fin 4 → ℝ)
      (HD : Fin 1 → Matrix (Fin 4) (Fin 2) ℝ) (qD : Fin 1 → Fin 4 → ℝ)
      (HU : Fin 1 → Matrix (Fin 4) (Fin 2) ℝ) (qU : Fin 1 → Fin 4 → ℝ)
      (z₀ : Matrix (Fin 1) (Fin 2) ℝ) (zDev : Fin 1 → Fin 2 → Fin 2 → ℝ)
      (yD₀ : Matrix (Fin 1) (Fin 2) ℝ) (yDDev : Fin 1 → Fin 2 → Fin 2 → ℝ)
      (yU₀ : Matrix (Fin 1) (Fin 2) ℝ) (yUDev : Fin 1 → Fin 2 → Fin 2 → ℝ) (k : Fin 2),
      (∀ d, (polyhedralSet (Hz d) (qz d)).Nonempty) ∧
      (∀ r₁, (polyhedralSet (HD r₁) (qD r₁)).Nonempty) ∧
      (∀ r₂, (polyhedralSet (HU r₂) (qU r₂)).Nonempty) ∧
      (∀ d j, 0 < z₀ d j) ∧ (∀ r₁ j, 0 < yD₀ r₁ j) ∧ (∀ r₂ j, 0 < yU₀ r₂ j) ∧
      (∀ d j ℓ, zDev d j ℓ ≠ 0) ∧ (∀ r₁ j ℓ, yDDev r₁ j ℓ ≠ 0) ∧
      (∀ r₂ j ℓ, yUDev r₂ j ℓ ≠ 0) ∧
      (∀ W : ℝ, ∃ s : Stage2EpigraphPoint 1 1 1 2,
        IsFeasibleMod012LiteralNegSign Hz qz HD qD HU qU z₀ zDev yD₀ yDDev yU₀ yUDev k s ∧
          W < s.w) ∧
      (¬ ∃ sStar : Stage2EpigraphPoint 1 1 1 2,
        IsFeasibleMod012LiteralNegSign Hz qz HD qD HU qU z₀ zDev yD₀ yDDev yU₀ yUDev k sStar ∧
        ∀ s' : Stage2EpigraphPoint 1 1 1 2,
          IsFeasibleMod012LiteralNegSign Hz qz HD qD HU qU z₀ zDev yD₀ yDDev yU₀ yUDev k s' →
            s'.w ≤ sStar.w) := by
  let H : Fin 1 → Matrix (Fin 4) (Fin 2) ℝ := fun _ ↦ boxH
  let q : Fin 1 → Fin 4 → ℝ := fun _ ↦ boxQ
  refine ⟨H, q, H, q, H, q, exZ0, exDevZ, exYD0, exDev12, exYU0, exDev12, 0,
    fun _ ↦ ⟨0, zero_mem_box⟩, fun _ ↦ ⟨0, zero_mem_box⟩, fun _ ↦ ⟨0, zero_mem_box⟩,
    ex_z0_pos, ex_yD0_pos, ex_yU0_pos, ex_devZ_ne, ex_dev12_ne, ex_dev12_ne,
    fun W ↦ ⟨_, exMod012NegSign_feasible (max 0 (2 * W)) (le_max_left _ _),
      by dsimp only; linarith [le_max_right (0 : ℝ) (2 * W)]⟩, ?_⟩
  rintro ⟨sStar, _, hmax⟩
  have hle := hmax _ (exMod012NegSign_feasible (max 0 (2 * sStar.w)) (le_max_left _ _))
  dsimp only at hle; linarith [le_max_right (0 : ℝ) (2 * sStar.w)]

/-- Concrete witness showing that the spurious `Ω_d` factor (`Ω_d = 2` in `template.tex:789`)
makes a robustly feasible `Stage2` point fail the literal `012` dual inequality. -/
theorem exists_mod012_spurious_omega_breaks_equiv :
    ∃ (Hz : Fin 1 → Matrix (Fin 4) (Fin 2) ℝ) (qz : Fin 1 → Fin 4 → ℝ)
      (HD : Fin 1 → Matrix (Fin 4) (Fin 2) ℝ) (qD : Fin 1 → Fin 4 → ℝ)
      (HU : Fin 1 → Matrix (Fin 4) (Fin 2) ℝ) (qU : Fin 1 → Fin 4 → ℝ)
      (z₀ : Matrix (Fin 1) (Fin 2) ℝ) (zDev : Fin 1 → Fin 2 → Fin 2 → ℝ)
      (yD₀ : Matrix (Fin 1) (Fin 2) ℝ) (yDDev : Fin 1 → Fin 2 → Fin 2 → ℝ)
      (yU₀ : Matrix (Fin 1) (Fin 2) ℝ) (yUDev : Fin 1 → Fin 2 → Fin 2 → ℝ)
      (s : Stage2EpigraphPoint 1 1 1 2),
      (∀ d, (polyhedralSet (Hz d) (qz d)).Nonempty) ∧
      (∀ r₁, (polyhedralSet (HD r₁) (qD r₁)).Nonempty) ∧
      (∀ r₂, (polyhedralSet (HU r₂) (qU r₂)).Nonempty) ∧
      (∀ d j, 0 < z₀ d j) ∧ (∀ r₁ j, 0 < yD₀ r₁ j) ∧ (∀ r₂ j, 0 < yU₀ r₂ j) ∧
      (∀ d j ℓ, zDev d j ℓ ≠ 0) ∧ (∀ r₁ j ℓ, yDDev r₁ j ℓ ≠ 0) ∧
      (∀ r₂ j ℓ, yUDev r₂ j ℓ ≠ 0) ∧
      IsFeasibleRobustStage2 z₀ zDev yD₀ yDDev yU₀ yUDev
        (fun d ↦ polyhedralSet (Hz d) (qz d)) (fun r₁ ↦ polyhedralSet (HD r₁) (qD r₁))
        (fun r₂ ↦ polyhedralSet (HU r₂) (qU r₂)) 1 s ∧
      ¬ ∃ v₅ : Fin 1 → Fin 4 → ℝ, (∀ d r, 0 ≤ v₅ d r) ∧
        (∀ d ℓ, (∑ r : Fin 4, Hz d r ℓ * v₅ d r) + zDev d 1 ℓ * s.b d = 0) ∧
        (∀ d, z₀ d 1 * s.b d - s.sInt d + (2 : ℝ) * ∑ r : Fin 4, qz d r * v₅ d r ≤ 0) := by
  let H : Fin 1 → Matrix (Fin 4) (Fin 2) ℝ := fun _ ↦ boxH
  let q : Fin 1 → Fin 4 → ℝ := fun _ ↦ boxQ
  let z₀ : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1 / 2, 3]]
  let yD₀ : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![3, 1]]
  let yU₀ : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 3]]
  let dev : Fin 1 → Fin 2 → Fin 2 → ℝ := fun _ _ _ ↦ 1
  let s : Stage2EpigraphPoint 1 1 1 2 := ⟨2, 2, ![2, 0], ![4], ![0], ![0], ![1], ![0], ![0]⟩
  refine ⟨H, q, H, q, H, q, z₀, dev, yD₀, dev, yU₀, dev, s,
    fun _ ↦ ⟨0, zero_mem_box⟩, fun _ ↦ ⟨0, zero_mem_box⟩, fun _ ↦ ⟨0, zero_mem_box⟩,
    fun _ j ↦ by fin_cases j <;> norm_num [z₀],
    fun _ j ↦ by fin_cases j <;> norm_num [yD₀],
    fun _ j ↦ by fin_cases j <;> norm_num [yU₀],
    fun _ _ _ ↦ one_ne_zero, fun _ _ _ ↦ one_ne_zero, fun _ _ _ ↦ one_ne_zero, ?_, ?_⟩
  · rw [isFeasibleRobustStage2_polyhedral_iff_mod012 (fun _ ↦ ⟨0, zero_mem_box⟩)
      (fun _ ↦ ⟨0, zero_mem_box⟩) (fun _ ↦ ⟨0, zero_mem_box⟩)]
    refine ⟨0, 0, 0, 0, 0, fun _ ↦ ![0, 1, 0, 1], ?_⟩
    dsimp only [s]
    refine ⟨by norm_num, by norm_num,
      Fin.forall_fin_one.mpr (by simp [Fin.sum_univ_two, z₀]; norm_num),
      fun _ ℓ ↦ by fin_cases ℓ <;> simp [Fin.sum_univ_two, dev],
      Fin.forall_fin_one.mpr (by simp [Fin.sum_univ_two, yD₀]),
      fun _ ℓ ↦ by fin_cases ℓ <;> simp [Fin.sum_univ_two, dev],
      Fin.forall_fin_one.mpr (by simp [Fin.sum_univ_two, yU₀]),
      fun _ ℓ ↦ by fin_cases ℓ <;> simp [Fin.sum_univ_two, dev],
      by simp [Fin.sum_univ_two],
      Fin.forall_fin_one.mpr (by simp), fun _ _ ↦ by simp,
      Fin.forall_fin_one.mpr (by simp), fun _ _ ↦ by simp,
      Fin.forall_fin_one.mpr (by simp [Fin.sum_univ_four, z₀, boxQ]; norm_num),
      fun _ ℓ ↦ by fin_cases ℓ <;> simp [Fin.sum_univ_four, boxH, dev],
      by norm_num, fun j ↦ by fin_cases j <;> norm_num, fun _ ↦ by norm_num,
      fun _ ↦ by norm_num, fun _ ↦ by norm_num,
      fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl,
      fun _ _ ↦ le_rfl, fun _ r ↦ by fin_cases r <;> norm_num⟩
  · rintro ⟨v₅, hv₅, hlin, hobj⟩
    have hl0 := hlin 0 0; have hl1 := hlin 0 1; have ho0 := hobj 0
    simp only [Fin.sum_univ_four, H, boxH, Matrix.of_apply, Fin.isValue, dev, s, q, boxQ,
      z₀] at hl0 hl1 ho0
    norm_num at hl0 hl1 ho0
    linarith [hv₅ 0 0, hv₅ 0 1, hv₅ 0 2, hv₅ 0 3]

private lemma box_dual_const_mp {a : ℝ} (v : ℝ) (c : Fin 2 → ℝ) {ν : Fin 4 → ℝ}
    (hν : ∀ r : Fin 4, 0 ≤ ν r) (hlin : ∀ ℓ : Fin 2, (∑ r : Fin 4, boxH r ℓ * ν r) + c ℓ = 0)
    (hobj : a + ∑ r : Fin 4, boxQ r * ν r ≤ 0) (hc : ∀ ℓ : Fin 2, c ℓ = v) :
    a + |v| ≤ 0 := by
  have h := (box_dual_iff a c).mp ⟨ν, hν, hlin, hobj⟩
  rw [hc 0, hc 1] at h; linarith

private lemma stage1_box_ineqs {k : Fin 2} {s' : Stage1EpigraphPoint 1 1 2}
    (hs' : IsFeasibleMod115 (fun _ ↦ boxH) (fun _ ↦ boxQ) (fun _ ↦ boxH) (fun _ ↦ boxQ)
      exX0 exDev12 exZ0 exDevZ k s') :
    s'.w - s'.p - s'.b 0 ≤ 0 ∧ s'.p - s'.a 0 ≤ 1 ∧ s'.p - (s'.lam 0 + s'.lam 1) = 0 ∧
    0 ≤ s'.lam 0 ∧ 0 ≤ s'.lam 1 ∧ 0 ≤ s'.sMinus 0 ∧ s'.sInt 0 = 0 ∧
    -s'.p * exX0 0 k + (2 * s'.lam 0 + 4 * s'.lam 1) + s'.sMinus 0 +
      |1 / 2 * s'.lam 0 + s'.lam 1 - s'.p * exDev12 0 k 0| ≤ 0 ∧
    2 * s'.b 0 + 1 / 2 * |s'.b 0| ≤ 0 ∧
    exX0 0 k * s'.a 0 - s'.sMinus 0 + |exDev12 0 k 0 * s'.a 0| ≤ 0 := by
  rcases hs' with ⟨ν, ν₁, ν₂, ν₃, h⟩
  rcases isFeasibleMod115WithDuals_iff.mp h with
    ⟨hw', ha', hx1, hx2, hz1, hz2, hb1, hb2, ha1, ha2, hlamSum', _, hlamN', hsM', hsI',
      hν, hν₁, hν₂, hν₃⟩
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [Fin.sum_univ_one, Fin.sum_univ_two, Nat.cast_one, div_one, Fin.isValue, h10,
    ↓reduceIte, exX0, exZ0] at hw' ha' hx1 hz1 hb1 ha1 hlamSum'
  have hx0 := box_dual_const_mp (1 / 2 * s'.lam 0 + s'.lam 1 - s'.p * exDev12 0 k 0)
    (fun ℓ ↦ (∑ j, exDev12 0 j ℓ * s'.lam j) - s'.p * exDev12 0 k ℓ)
    (hν 0) (fun ℓ ↦ by linarith [hx2 0 ℓ]) (hx1 0) (fun ℓ ↦ by simp [Fin.sum_univ_two, exDev12])
  have hz0 := box_dual_const_mp (s'.p * (1 / 2) - (1 / 2 * s'.lam 0 + 1 / 2 * s'.lam 1))
    (fun ℓ ↦ s'.p * exDevZ 0 k ℓ - ∑ j, exDevZ 0 j ℓ * s'.lam j)
    (hν₁ 0) (fun ℓ ↦ by linarith [hz2 0 ℓ]) (hz1 0) (fun ℓ ↦ by simp [Fin.sum_univ_two, exDevZ])
  have hb0 := box_dual_const_mp (1 / 2 * s'.b 0) (fun ℓ ↦ exDevZ 0 k ℓ * s'.b 0)
    (hν₂ 0) (hb2 0) (hb1 0) (fun ℓ ↦ by simp [exDevZ])
  have ha0 := box_dual_const_mp (exDev12 0 k 0 * s'.a 0) (fun ℓ ↦ exDev12 0 k ℓ * s'.a 0)
    (hν₃ 0) (ha2 0) (ha1 0) (fun ℓ ↦ by simp [exDev12])
  have hzs : s'.p * (1 / 2) - (1 / 2 * s'.lam 0 + 1 / 2 * s'.lam 1) = 0 := by linarith
  rw [hzs, abs_zero] at hz0
  have hsi0 : s'.sInt 0 = 0 := le_antisymm (by linarith) (hsI' 0)
  rw [hsi0, sub_zero, abs_mul (1 / 2 : ℝ) (s'.b 0),
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at hb0
  exact ⟨hw', ha', hlamSum', hlamN' 0, hlamN' 1, hsM' 0, hsi0, hx0, hb0, ha0⟩

private lemma ex_stage1_poly_k0_opt :
    IsOptimalMod115 (fun _ ↦ boxH) (fun _ ↦ boxQ) (fun _ ↦ boxH) (fun _ ↦ boxQ)
      exX0 exDev12 exZ0 exDevZ 0 ⟨1, 1, fun j ↦ if j = 0 then 1 else 0, 0, 0, 0, 0⟩ := by
  rw [isOptimalMod115_iff]
  refine ⟨isFeasibleMod115_selfEval _ _ _ _ _ _ _ _ 0, fun s' hs' ↦ ?_⟩
  rcases stage1_box_ineqs hs' with ⟨hw', ha', hlamSum', _, hlam1, hsm, _, hx0, hb0, ha0⟩
  simp only [Fin.isValue, ↓reduceIte, exX0, exDev12] at hx0 ha0
  have hx_eq : |1 / 2 * s'.lam 0 + s'.lam 1 - s'.p * (1 / 2)| = |s'.lam 1 / 2| := by
    congr 1; linarith
  have ha_eq : |1 / 2 * s'.a 0| = 1 / 2 * |s'.a 0| := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  rw [hx_eq] at hx0; rw [ha_eq] at ha0
  have h1 : s'.lam 1 = 0 := by linarith [le_abs_self (s'.lam 1 / 2)]
  have hsm0 : s'.sMinus 0 = 0 := by linarith [abs_nonneg (s'.lam 1 / 2)]
  have ha_le : s'.a 0 ≤ 0 := by linarith [neg_le_abs (s'.a 0)]
  have hb_le : s'.b 0 ≤ 0 := by linarith [neg_le_abs (s'.b 0)]
  dsimp only; linarith

private lemma ex_stage1_poly_k1_opt :
    IsOptimalMod115 (fun _ ↦ boxH) (fun _ ↦ boxQ) (fun _ ↦ boxH) (fun _ ↦ boxQ)
      exX0 exDev12 exZ0 exDevZ 1
      ⟨10 / 7, 10 / 7, fun j ↦ if j = 0 then 10 / 7 else 0,
        fun _ ↦ 15 / 7, fun _ ↦ 0, fun _ ↦ 3 / 7, fun _ ↦ 0⟩ := by
  rw [isOptimalMod115_iff]; constructor
  · have hx_b := (box_dual_iff (-((10 / 7 : ℝ) * 4) + 2 * (10 / 7) + 15 / 7)
      (fun _ ↦ 1 / 2 * (10 / 7) - 10 / 7 * 1)).mpr (by norm_num)
    have ha_b := (box_dual_iff ((4 : ℝ) * (3 / 7) - 15 / 7)
      (fun _ ↦ (1 : ℝ) * (3 / 7))).mpr (by norm_num)
    rcases hx_b with ⟨νx, hνx, hlinx, hobjx⟩; rcases ha_b with ⟨νa, hνa, hlina, hobja⟩
    refine ⟨fun _ ↦ νx, 0, 0, fun _ ↦ νa, ?_⟩
    rw [isFeasibleMod115WithDuals_iff]; dsimp only
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    refine ⟨by norm_num, by norm_num,
      Fin.forall_fin_one.mpr (by simpa [Fin.sum_univ_two, h10, exX0] using hobjx),
      fun _ ℓ ↦ by simp only [Fin.sum_univ_two, h10, ↓reduceIte, exDev12]; linarith [hlinx ℓ],
      Fin.forall_fin_one.mpr (by simp [exZ0]; norm_num),
      fun _ ℓ ↦ by fin_cases ℓ <;> simp [exDevZ] <;> norm_num,
      Fin.forall_fin_one.mpr (by simp), fun _ _ ↦ by simp,
      Fin.forall_fin_one.mpr (by simpa [exX0] using hobja),
      fun _ ℓ ↦ by simpa [h10, exDev12] using hlina ℓ,
      by simp, by norm_num, fun j ↦ by fin_cases j <;> norm_num, fun _ ↦ by norm_num,
      fun _ ↦ le_rfl, fun _ ↦ hνx, fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl, fun _ ↦ hνa⟩
  · intro s' hs'
    rcases stage1_box_ineqs hs' with ⟨hw', ha', hlamSum', hlam0, hlam1, _, _, hx0, hb0, ha0⟩
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [Fin.isValue, h10, ↓reduceIte, exX0, exDev12, one_mul] at hx0 ha0
    have hx_eq : |1 / 2 * s'.lam 0 + s'.lam 1 - s'.p * 1| = |s'.lam 0 / 2| := by
      rw [show 1 / 2 * s'.lam 0 + s'.lam 1 - s'.p * 1 = -(s'.lam 0 / 2) by linarith, abs_neg]
    rw [hx_eq] at hx0
    have hsm : s'.sMinus 0 ≤ 3 / 2 * s'.lam 0 := by linarith [le_abs_self (s'.lam 0 / 2)]
    have ha_le : 5 * s'.a 0 ≤ 3 / 2 * s'.lam 0 := by linarith [le_abs_self (s'.a 0)]
    have hb_le : s'.b 0 ≤ 0 := by linarith [neg_le_abs (s'.b 0)]
    dsimp only; linarith

private lemma stage2_box_ineqs {k : Fin 2} {t' : Stage2EpigraphPoint 1 1 1 2}
    (ht' : IsFeasibleMod012 (fun _ ↦ boxH) (fun _ ↦ boxQ) (fun _ ↦ boxH) (fun _ ↦ boxQ)
      (fun _ ↦ boxH) (fun _ ↦ boxQ) exZ0 exDevZ exYD0 exDev12 exYU0 exDev12 k t') :
    t'.w - t'.p - (t'.cDes 0 + t'.cUndes 0) / 2 ≤ 0 ∧ t'.p - t'.b 0 ≤ 1 ∧
    t'.p - (t'.lam 0 + t'.lam 1) = 0 ∧ 0 ≤ t'.lam 0 ∧ 0 ≤ t'.lam 1 ∧
    0 ≤ t'.sDes 0 ∧ 0 ≤ t'.sUndes 0 ∧ t'.sInt 0 = 0 ∧
    t'.p * exYD0 0 k - (4 * t'.lam 0 + 2 * t'.lam 1) + t'.sDes 0 +
      |t'.p * exDev12 0 k 0 - (1 / 2 * t'.lam 0 + t'.lam 1)| ≤ 0 ∧
    -t'.p * exYU0 0 k + (2 * t'.lam 0 + 4 * t'.lam 1) + t'.sUndes 0 +
      |1 / 2 * t'.lam 0 + t'.lam 1 - t'.p * exDev12 0 k 0| ≤ 0 ∧
    exYD0 0 k * t'.cDes 0 - t'.sDes 0 + |exDev12 0 k 0 * t'.cDes 0| ≤ 0 ∧
    exYU0 0 k * t'.cUndes 0 - t'.sUndes 0 + |exDev12 0 k 0 * t'.cUndes 0| ≤ 0 ∧
    2 * t'.b 0 + 1 / 2 * |t'.b 0| ≤ 0 := by
  rcases ht' with ⟨v, v₁, v₂, v₃, v₄, v₅, h⟩
  rcases isFeasibleMod012WithDuals_iff.mp h with
    ⟨hw', hb', hz1, hz2, hD1, hD2, hU1, hU2, hlamSum', hcD1, hcD2, hcU1, hcU2, hbb1, hbb2,
      _, hlamN', hsI', hsD', hsU', hv, hv₁, hv₂, hv₃, hv₄, hv₅⟩
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [Fin.sum_univ_one, Fin.sum_univ_two, Nat.cast_one, Nat.cast_add, div_one,
    Fin.isValue, h10, ↓reduceIte, exZ0, exYD0, exYU0]
    at hw' hb' hz1 hD1 hU1 hcD1 hcU1 hbb1 hlamSum'
  have hz0 := box_dual_const_mp (1 / 2 * t'.lam 0 + 1 / 2 * t'.lam 1 - t'.p * (1 / 2))
    (fun ℓ ↦ (∑ j, exDevZ 0 j ℓ * t'.lam j) - t'.p * exDevZ 0 k ℓ)
    (hv 0) (fun ℓ ↦ by linarith [hz2 0 ℓ]) (hz1 0) (fun ℓ ↦ by simp [Fin.sum_univ_two, exDevZ])
  have hD0 := box_dual_const_mp (t'.p * exDev12 0 k 0 - (1 / 2 * t'.lam 0 + t'.lam 1))
    (fun ℓ ↦ t'.p * exDev12 0 k ℓ - ∑ j, exDev12 0 j ℓ * t'.lam j)
    (hv₁ 0) (fun ℓ ↦ by linarith [hD2 0 ℓ]) (hD1 0) (fun ℓ ↦ by simp [Fin.sum_univ_two, exDev12])
  have hU0 := box_dual_const_mp (1 / 2 * t'.lam 0 + t'.lam 1 - t'.p * exDev12 0 k 0)
    (fun ℓ ↦ (∑ j, exDev12 0 j ℓ * t'.lam j) - t'.p * exDev12 0 k ℓ)
    (hv₂ 0) (fun ℓ ↦ by linarith [hU2 0 ℓ]) (hU1 0) (fun ℓ ↦ by simp [Fin.sum_univ_two, exDev12])
  have hcD0 := box_dual_const_mp (exDev12 0 k 0 * t'.cDes 0)
    (fun ℓ ↦ exDev12 0 k ℓ * t'.cDes 0) (hv₃ 0) (hcD2 0) (hcD1 0) (fun ℓ ↦ by simp [exDev12])
  have hcU0 := box_dual_const_mp (exDev12 0 k 0 * t'.cUndes 0)
    (fun ℓ ↦ exDev12 0 k ℓ * t'.cUndes 0) (hv₄ 0) (hcU2 0) (hcU1 0) (fun ℓ ↦ by simp [exDev12])
  have hbb0 := box_dual_const_mp (1 / 2 * t'.b 0)
    (fun ℓ ↦ exDevZ 0 k ℓ * t'.b 0) (hv₅ 0) (hbb2 0) (hbb1 0) (fun ℓ ↦ by simp [exDevZ])
  have hzs : 1 / 2 * t'.lam 0 + 1 / 2 * t'.lam 1 - t'.p * (1 / 2) = 0 := by linarith
  rw [hzs, abs_zero] at hz0
  have hsi0 : t'.sInt 0 = 0 := le_antisymm (by linarith) (hsI' 0)
  rw [hsi0, sub_zero, abs_mul (1 / 2 : ℝ) (t'.b 0),
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at hbb0
  have hw'' : t'.w - t'.p - (t'.cDes 0 + t'.cUndes 0) / 2 ≤ 0 := by linarith
  exact ⟨hw'', hb', hlamSum', hlamN' 0, hlamN' 1, hsD' 0, hsU' 0, hsi0, hD0, hU0,
    hcD0, hcU0, hbb0⟩

private lemma ex_stage2_poly_k0_opt :
    IsOptimalMod012 (fun _ ↦ boxH) (fun _ ↦ boxQ) (fun _ ↦ boxH) (fun _ ↦ boxQ)
      (fun _ ↦ boxH) (fun _ ↦ boxQ) exZ0 exDevZ exYD0 exDev12 exYU0 exDev12 0
      ⟨1, 1, fun j ↦ if j = 0 then 1 else 0, 0, 0, 0, 0, 0, 0⟩ := by
  rw [isOptimalMod012_iff]
  refine ⟨isFeasibleMod012_selfEval _ _ _ _ _ _ _ _ _ _ _ _ 0, fun t' ht' ↦ ?_⟩
  rcases stage2_box_ineqs ht' with
    ⟨hw', hb', hlamSum', _, hlam1, hsd, hsu, _, hD0, hU0, hcD0, hcU0, hbb0⟩
  simp only [Fin.isValue, ↓reduceIte, exYD0, exYU0, exDev12] at hD0 hU0 hcD0 hcU0
  have hDs : |t'.p * (1 / 2) - (1 / 2 * t'.lam 0 + t'.lam 1)| = |t'.lam 1 / 2| := by
    rw [show t'.p * (1 / 2) - (1 / 2 * t'.lam 0 + t'.lam 1) = -(t'.lam 1 / 2) by linarith,
      abs_neg]
  have hUs : |1 / 2 * t'.lam 0 + t'.lam 1 - t'.p * (1 / 2)| = |t'.lam 1 / 2| := by
    congr 1; linarith
  have hhalf (x : ℝ) : |1 / 2 * x| = 1 / 2 * |x| := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  rw [hDs] at hD0; rw [hUs] at hU0; rw [hhalf] at hcD0 hcU0
  have hlam1_eq : t'.lam 1 = 0 := by linarith [le_abs_self (t'.lam 1 / 2)]
  have hsd0 : t'.sDes 0 = 0 := by linarith [abs_nonneg (t'.lam 1 / 2)]
  have hsu0 : t'.sUndes 0 = 0 := by linarith [abs_nonneg (t'.lam 1 / 2)]
  have hcD : t'.cDes 0 ≤ 0 := by linarith [neg_le_abs (t'.cDes 0)]
  have hcU : t'.cUndes 0 ≤ 0 := by linarith [neg_le_abs (t'.cUndes 0)]
  have hb : t'.b 0 ≤ 0 := by linarith [neg_le_abs (t'.b 0)]
  dsimp only; linarith

private lemma ex_stage2_poly_k1_opt :
    IsOptimalMod012 (fun _ ↦ boxH) (fun _ ↦ boxQ) (fun _ ↦ boxH) (fun _ ↦ boxQ)
      (fun _ ↦ boxH) (fun _ ↦ boxQ) exZ0 exDevZ exYD0 exDev12 exYU0 exDev12 1
      ⟨7 / 5, 1, fun j ↦ if j = 0 then 1 else 0,
        fun _ ↦ 0, fun _ ↦ 3 / 2, fun _ ↦ 3 / 2, fun _ ↦ 0, fun _ ↦ 1 / 2, fun _ ↦ 3 / 10⟩ := by
  rw [isOptimalMod012_iff]; constructor
  · have hD_b := (box_dual_iff ((1 : ℝ) * 2 - 4 * 1 + 3 / 2)
      (fun _ ↦ (1 : ℝ) * 1 - 1 / 2 * 1)).mpr (by norm_num)
    have hU_b := (box_dual_iff (-(1 : ℝ) * 4 + 2 * 1 + 3 / 2)
      (fun _ ↦ 1 / 2 * 1 - (1 : ℝ) * 1)).mpr (by norm_num)
    have hcD_b := (box_dual_iff ((2 : ℝ) * (1 / 2) - 3 / 2)
      (fun _ ↦ (1 : ℝ) * (1 / 2))).mpr (by norm_num)
    have hcU_b := (box_dual_iff ((4 : ℝ) * (3 / 10) - 3 / 2)
      (fun _ ↦ (1 : ℝ) * (3 / 10))).mpr (by norm_num)
    rcases hD_b with ⟨vD, hvD, hlinD, hobjD⟩; rcases hU_b with ⟨vU, hvU, hlinU, hobjU⟩
    rcases hcD_b with ⟨vcD, hvcD, hlincD, hobjcD⟩; rcases hcU_b with ⟨vcU, hvcU, hlincU, hobjcU⟩
    refine ⟨0, fun _ ↦ vD, fun _ ↦ vU, fun _ ↦ vcD, fun _ ↦ vcU, 0, ?_⟩
    rw [isFeasibleMod012WithDuals_iff]; dsimp only
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    refine ⟨by norm_num, by norm_num, Fin.forall_fin_one.mpr (by simp [exZ0]),
      fun _ ℓ ↦ by fin_cases ℓ <;> simp [exDevZ],
      Fin.forall_fin_one.mpr (by simpa [Fin.sum_univ_two, h10, exYD0] using hobjD),
      fun _ ℓ ↦ by simp only [Fin.sum_univ_two, h10, ↓reduceIte, exDev12]; linarith [hlinD ℓ],
      Fin.forall_fin_one.mpr (by simpa [Fin.sum_univ_two, h10, exYU0] using hobjU),
      fun _ ℓ ↦ by simp only [Fin.sum_univ_two, h10, ↓reduceIte, exDev12]; linarith [hlinU ℓ],
      by simp, Fin.forall_fin_one.mpr (by simpa [h10, exYD0] using hobjcD),
      fun _ ℓ ↦ by simpa [h10, exDev12] using hlincD ℓ,
      Fin.forall_fin_one.mpr (by simpa [h10, exYU0] using hobjcU),
      fun _ ℓ ↦ by simpa [h10, exDev12] using hlincU ℓ,
      Fin.forall_fin_one.mpr (by simp), fun _ _ ↦ by simp, zero_lt_one,
      fun j ↦ by fin_cases j <;> norm_num, fun _ ↦ le_rfl,
      fun _ ↦ by norm_num, fun _ ↦ by norm_num, fun _ _ ↦ le_rfl,
      fun _ ↦ hvD, fun _ ↦ hvU, fun _ ↦ hvcD, fun _ ↦ hvcU, fun _ _ ↦ le_rfl⟩
  · intro t' ht'
    rcases stage2_box_ineqs ht' with
      ⟨hw', hb', hlamSum', hlam0, hlam1, _, _, _, hD0, hU0, hcD0, hcU0, hbb0⟩
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [Fin.isValue, h10, ↓reduceIte, exYD0, exYU0, exDev12, one_mul] at hD0 hU0 hcD0 hcU0
    have hDs : |t'.p * 1 - (1 / 2 * t'.lam 0 + t'.lam 1)| = |t'.lam 0 / 2| := by
      congr 1; linarith
    have hUs : |1 / 2 * t'.lam 0 + t'.lam 1 - t'.p * 1| = |t'.lam 0 / 2| := by
      rw [show 1 / 2 * t'.lam 0 + t'.lam 1 - t'.p * 1 = -(t'.lam 0 / 2) by linarith, abs_neg]
    rw [hDs] at hD0; rw [hUs] at hU0
    have hb : t'.b 0 ≤ 0 := by linarith [neg_le_abs (t'.b 0)]
    have hsd : t'.sDes 0 ≤ 3 / 2 * t'.lam 0 := by linarith [le_abs_self (t'.lam 0 / 2)]
    have hsu : t'.sUndes 0 ≤ 3 / 2 * t'.lam 0 := by linarith [le_abs_self (t'.lam 0 / 2)]
    have hcD : 3 * t'.cDes 0 ≤ 3 / 2 * t'.lam 0 := by linarith [le_abs_self (t'.cDes 0)]
    have hcU : 5 * t'.cUndes 0 ≤ 3 / 2 * t'.lam 0 := by linarith [le_abs_self (t'.cUndes 0)]
    dsimp only; linarith

/-- Non-degenerate `Fin 2` (`L = 2`, `K = 4`) two-stage polyhedral witness with positive nominal
data, nonempty polyhedra (`[-1/2, 1/2]^2`), and nonzero deviations, showing an efficient DMU
(`k = 0`, `w* = 1`, `overallEff = 1`) and a strictly inefficient DMU (`k = 1`, `1 < w*`,
`overallEff ∈ (0, 1)`). -/
theorem exists_nondegenerate_fin2_polyhedral_witness :
    ∃ (Hx : Fin 1 → Matrix (Fin 4) (Fin 2) ℝ) (qx : Fin 1 → Fin 4 → ℝ)
      (Hz : Fin 1 → Matrix (Fin 4) (Fin 2) ℝ) (qz : Fin 1 → Fin 4 → ℝ)
      (HD : Fin 1 → Matrix (Fin 4) (Fin 2) ℝ) (qD : Fin 1 → Fin 4 → ℝ)
      (HU : Fin 1 → Matrix (Fin 4) (Fin 2) ℝ) (qU : Fin 1 → Fin 4 → ℝ)
      (x₀ : Matrix (Fin 1) (Fin 2) ℝ) (xDev : Fin 1 → Fin 2 → Fin 2 → ℝ)
      (z₀ : Matrix (Fin 1) (Fin 2) ℝ) (zDev : Fin 1 → Fin 2 → Fin 2 → ℝ)
      (yD₀ : Matrix (Fin 1) (Fin 2) ℝ) (yDDev : Fin 1 → Fin 2 → Fin 2 → ℝ)
      (yU₀ : Matrix (Fin 1) (Fin 2) ℝ) (yUDev : Fin 1 → Fin 2 → Fin 2 → ℝ)
      (s₀ s₁ : Stage1EpigraphPoint 1 1 2) (t₀ t₁ : Stage2EpigraphPoint 1 1 1 2),
      (∀ i, (polyhedralSet (Hx i) (qx i)).Nonempty) ∧
      (∀ d, (polyhedralSet (Hz d) (qz d)).Nonempty) ∧
      (∀ r₁, (polyhedralSet (HD r₁) (qD r₁)).Nonempty) ∧
      (∀ r₂, (polyhedralSet (HU r₂) (qU r₂)).Nonempty) ∧
      (∀ i j, 0 < x₀ i j) ∧ (∀ d j, 0 < z₀ d j) ∧
      (∀ r₁ j, 0 < yD₀ r₁ j) ∧ (∀ r₂ j, 0 < yU₀ r₂ j) ∧
      (∀ i j ℓ, xDev i j ℓ ≠ 0) ∧ (∀ d j ℓ, zDev d j ℓ ≠ 0) ∧
      (∀ r₁ j ℓ, yDDev r₁ j ℓ ≠ 0) ∧ (∀ r₂ j ℓ, yUDev r₂ j ℓ ≠ 0) ∧
      IsOptimalMod115 Hx qx Hz qz x₀ xDev z₀ zDev 0 s₀ ∧ s₀.w = 1 ∧ stage1Eff s₀ = 1 ∧
      IsOptimalMod115 Hx qx Hz qz x₀ xDev z₀ zDev 1 s₁ ∧
      1 < s₁.w ∧ stage1Eff s₁ ∈ Set.Ioo 0 1 ∧
      IsOptimalMod012 Hz qz HD qD HU qU z₀ zDev yD₀ yDDev yU₀ yUDev 0 t₀ ∧
      t₀.w = 1 ∧ stage2Eff t₀ = 1 ∧
      IsOptimalMod012 Hz qz HD qD HU qU z₀ zDev yD₀ yDDev yU₀ yUDev 1 t₁ ∧
      1 < t₁.w ∧ stage2Eff t₁ ∈ Set.Ioo 0 1 ∧
      overallEff (stage1Eff s₀) (stage2Eff t₀) = 1 ∧
      overallEff (stage1Eff s₁) (stage2Eff t₁) ∈ Set.Ioo 0 1 := by
  let H : Fin 1 → Matrix (Fin 4) (Fin 2) ℝ := fun _ ↦ boxH
  let q : Fin 1 → Fin 4 → ℝ := fun _ ↦ boxQ
  refine ⟨H, q, H, q, H, q, H, q, exX0, exDev12, exZ0, exDevZ, exYD0, exDev12, exYU0,
    exDev12, _, _, _, _, fun _ ↦ ⟨0, zero_mem_box⟩, fun _ ↦ ⟨0, zero_mem_box⟩,
    fun _ ↦ ⟨0, zero_mem_box⟩, fun _ ↦ ⟨0, zero_mem_box⟩, ex_x0_pos, ex_z0_pos,
    ex_yD0_pos, ex_yU0_pos, ex_dev12_ne, ex_devZ_ne, ex_dev12_ne, ex_dev12_ne,
    ex_stage1_poly_k0_opt, rfl, by simp [stage1Eff_def],
    ex_stage1_poly_k1_opt, by norm_num, by simp [stage1Eff_def]; norm_num,
    ex_stage2_poly_k0_opt, rfl, by simp [stage2Eff_def],
    ex_stage2_poly_k1_opt, by norm_num, by simp [stage2Eff_def]; norm_num,
    by simp [overallEff_def, stage1Eff_def, stage2Eff_def],
    by simp [overallEff_def, stage1Eff_def, stage2Eff_def]; norm_num⟩

end LiteralErrataAndWitness

end Papers.arxiv_2110_11042
