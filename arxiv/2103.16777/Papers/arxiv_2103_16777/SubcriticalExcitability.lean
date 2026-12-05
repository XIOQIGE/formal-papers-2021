module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shousuke Ohmori, Yoshihiro Yamazaki, "A
   simple model for ultradiscrete Hopf bifurcation", arXiv:2103.16777 (v1),
   https://arxiv.org/abs/2103.16777. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_16777.Model
public import PaperLib.Dynamics.DifferenceEquation.Stability

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Subcritical Global Stability and Excitability for B ≤ 0

This module formalizes under standard Lean axioms the subcritical regime (`B ≤ 0`) of the
two-dimensional ultradiscrete Hopf bifurcation normal-form model introduced by Shousuke Ohmori and
Yoshihiro Yamazaki in `arXiv:2103.16777v1` ("A simple model for ultradiscrete Hopf bifurcation"),
establishing finite-time absorption onto the unique equilibrium `fixedPtII B = (B, B)`, global
asymptotic stability, the general subcritical excitability dichotomy for `B ≤ 0`, and excitable
spike trajectories at `B = -1`.

## Main declarations

- **Case (i-a), two-step absorption from `regionII₁`**: `orbit_one_of_mem_regionII`,
  `orbit_two_of_mem_regionII₁`, and `orbit_eq_fixedPtII_of_ge_two_of_mem_regionII₁`.
- **Case (i-b), four-step flowchart from `regionI` to `regionII₁` and six-step absorption**:
  `regionI_flowchart_branches`, `regionI_enters_regionII₁_within_four`,
  `orbit_six_of_mem_regionI`, and `orbit_eq_fixedPtII_of_ge_six_of_mem_regionI`.
- **Case (i-c), one-step entry from `regionII₂` to `regionI` and seven-step absorption**:
  `regionII₂_enters_regionI_one`, `orbit_seven_of_mem_regionII₂`, and
  `orbit_eq_fixedPtII_of_ge_seven_of_mem_regionII₂`.
- **Global finite-time absorption and global asymptotic stability**:
  `orbit_seven_eq_fixedPtII_of_nonpos`, `orbit_eq_fixedPtII_of_ge_seven_of_nonpos`,
  `tendsto_orbit_fixedPtII_of_nonpos`, `isDiscreteLyapunovStable_fixedPtII_of_nonpos`, and
  `isDiscreteGloballyAsymptoticallyStable_fixedPtII_of_nonpos`.
- **Subcritical excitability for `B ≤ 0` and witnesses at `B = -1`**:
  `orbit_mem_regionII_of_mem_regionII₁`, `excitability_dichotomy_of_nonpos`,
  `excitability_subthreshold_witness` (monotone two-step relaxation from `(-10, -5) ∈ regionII₁`
  staying in `regionII`), and `excitability_suprathreshold_witness` (large-amplitude excursions
  through `regionI` from `(-10, 5) ∈ regionII₂` and `(-10, 2) ∈ regionII₂` returning to `(-1, -1)`
  at step `6`).

## Source correspondence

- Source preprint: Shousuke Ohmori and Yoshihiro Yamazaki, *A simple model for ultradiscrete Hopf
  bifurcation*, `arXiv:2103.16777v1` (2021), Section 2, Case (i)(a)–(c).
- Case (i-a): `orbit_one_of_mem_regionII`, `orbit_two_of_mem_regionII₁`,
  `orbit_eq_fixedPtII_of_ge_two_of_mem_regionII₁`.
- Case (i-b) and Fig. 2 (flowchart): `regionI_flowchart_branches`,
  `regionI_enters_regionII₁_within_four`, `orbit_six_of_mem_regionI`,
  `orbit_eq_fixedPtII_of_ge_six_of_mem_regionI`.
- Case (i-c): `regionII₂_enters_regionI_one`, `orbit_seven_of_mem_regionII₂`,
  `orbit_eq_fixedPtII_of_ge_seven_of_mem_regionII₂`.
- Global stability of `(B, B)` for `B ≤ 0`: `orbit_seven_eq_fixedPtII_of_nonpos`,
  `orbit_eq_fixedPtII_of_ge_seven_of_nonpos`, `tendsto_orbit_fixedPtII_of_nonpos`,
  `isDiscreteLyapunovStable_fixedPtII_of_nonpos`,
  `isDiscreteGloballyAsymptoticallyStable_fixedPtII_of_nonpos`.
- Subcritical excitability for `B ≤ 0` and witnesses at `B = -1` (Figs. 3–4):
  `orbit_mem_regionII_of_mem_regionII₁`, `excitability_dichotomy_of_nonpos`,
  `excitability_subthreshold_witness`, `excitability_suprathreshold_witness`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2103_16777

/-! ### Orbit Shifting and Step Helpers -/

private lemma orbit_add_eq {B : ℝ} (p : ℝ × ℝ) (m k : ℕ) :
    ultradiscreteHopfOrbit B p (m + k) =
      ultradiscreteHopfOrbit B (ultradiscreteHopfOrbit B p m) k := by
  rw [Nat.add_comm, ultradiscreteHopfOrbit_def, Function.iterate_add_apply,
    ← ultradiscreteHopfOrbit_def, ← ultradiscreteHopfOrbit_def]

private lemma orbit_eq_fixedPtII_of_le {B : ℝ} {p : ℝ × ℝ} {N n : ℕ}
    (hB : B ≤ 0) (hN : ultradiscreteHopfOrbit B p N = fixedPtII B) (hn : N ≤ n) :
    ultradiscreteHopfOrbit B p n = fixedPtII B := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [orbit_add_eq, hN]
  exact (isFixedPt_fixedPtII_of_nonpos hB).iterate k

private lemma orbit_succ_snd_nonpos {B : ℝ} (hB : B ≤ 0) (p : ℝ × ℝ) (k : ℕ) :
    (ultradiscreteHopfOrbit B p (k + 1)).2 ≤ 0 := by
  rw [ultradiscreteHopfOrbit_succ, ultradiscreteHopfStep_apply]
  have hmax : (0 : ℝ) ≤ max 0 (2 * (ultradiscreteHopfOrbit B p k).1) := le_max_left _ _
  linarith

private lemma orbit_succ_snd_neg_of_pos_fst {B : ℝ} (hB : B ≤ 0) {p : ℝ × ℝ} {k : ℕ}
    (hk : 0 < (ultradiscreteHopfOrbit B p k).1) :
    (ultradiscreteHopfOrbit B p (k + 1)).2 < 0 := by
  rw [ultradiscreteHopfOrbit_succ, ultradiscreteHopfStep_apply]
  have hmax : 2 * (ultradiscreteHopfOrbit B p k).1 ≤
      max 0 (2 * (ultradiscreteHopfOrbit B p k).1) := le_max_right _ _
  linarith

private lemma orbit_succ_pos_fst {B : ℝ} (hB : B ≤ 0) (p : ℝ × ℝ) (k : ℕ)
    (hk : 0 < (ultradiscreteHopfOrbit B p (k + 2)).1) :
    0 < (ultradiscreteHopfOrbit B p (k + 1)).1 := by
  by_contra hle
  push Not at hle
  have hmem : ultradiscreteHopfOrbit B p (k + 1) ∈ regionII := hle
  have h2 : ultradiscreteHopfOrbit B p (k + 2) =
      ((ultradiscreteHopfOrbit B p (k + 1)).2, B) := by
    rw [ultradiscreteHopfOrbit_succ, ultradiscreteHopfStep_eq_regionIIAffine hmem,
      regionIIAffine_apply]
  rw [h2] at hk
  linarith [orbit_succ_snd_nonpos hB p k]

private lemma orbit_succ_of_regionI_eq {B x y : ℝ} {p : ℝ × ℝ} {k : ℕ}
    (hk : ultradiscreteHopfOrbit B p k = (x, y))
    (hx : 0 < (ultradiscreteHopfOrbit B p k).1) :
    ultradiscreteHopfOrbit B p (k + 1) = (2 * x + y, B - 2 * x) := by
  rw [ultradiscreteHopfOrbit_succ, ultradiscreteHopfStep_eq_regionIAffine hx, hk,
    regionIAffine_apply]
  exact Prod.ext rfl (by ring)

private lemma orbit_one_of_mem_regionI {B : ℝ} {p : ℝ × ℝ} (hp : p ∈ regionI) :
    ultradiscreteHopfOrbit B p 1 = (2 * p.1 + p.2, B - 2 * p.1) :=
  orbit_succ_of_regionI_eq rfl hp

private lemma orbit_two_of_mem_regionI {B : ℝ} {p : ℝ × ℝ}
    (hp : p ∈ regionI) (hx1 : 0 < (ultradiscreteHopfOrbit B p 1).1) :
    ultradiscreteHopfOrbit B p 2 =
      (B + 2 * p.1 + 2 * p.2, B - 2 * (2 * p.1 + p.2)) := by
  rw [orbit_succ_of_regionI_eq (orbit_one_of_mem_regionI hp) hx1]
  exact Prod.ext (by ring) (by ring)

private lemma orbit_three_of_mem_regionI {B : ℝ} {p : ℝ × ℝ}
    (hp : p ∈ regionI) (hx1 : 0 < (ultradiscreteHopfOrbit B p 1).1)
    (hx2 : 0 < (ultradiscreteHopfOrbit B p 2).1) :
    ultradiscreteHopfOrbit B p 3 =
      (3 * B + 2 * p.2, B - 2 * (B + 2 * p.1 + 2 * p.2)) := by
  rw [orbit_succ_of_regionI_eq (orbit_two_of_mem_regionI hp hx1) hx2]
  exact Prod.ext (by ring) (by ring)

private lemma orbit_four_of_mem_regionI {B : ℝ} {p : ℝ × ℝ}
    (hp : p ∈ regionI) (hx1 : 0 < (ultradiscreteHopfOrbit B p 1).1)
    (hx2 : 0 < (ultradiscreteHopfOrbit B p 2).1)
    (hx3 : 0 < (ultradiscreteHopfOrbit B p 3).1) :
    ultradiscreteHopfOrbit B p 4 =
      (5 * B - 4 * p.1, B - 2 * (3 * B + 2 * p.2)) := by
  rw [orbit_succ_of_regionI_eq (orbit_three_of_mem_regionI hp hx1 hx2) hx3]
  exact Prod.ext (by ring) (by ring)

/-! ### 1. Case (i-a): Two-Step Absorption from Region II-1 -/

section CaseIA

/-- Any state `p ∈ regionII` maps in one step under `ultradiscreteHopfStep B` to `(p.2, B)`. -/
theorem orbit_one_of_mem_regionII {B : ℝ} {p : ℝ × ℝ} (hp : p ∈ regionII) :
    ultradiscreteHopfOrbit B p 1 = (p.2, B) := by
  rw [ultradiscreteHopfOrbit_succ, ultradiscreteHopfOrbit_zero,
    ultradiscreteHopfStep_eq_regionIIAffine hp, regionIIAffine_apply]

/-- For any `B : ℝ`, any state `p ∈ regionII₁` reaches `fixedPtII B = (B, B)` in two steps. -/
theorem orbit_two_of_mem_regionII₁ {B : ℝ} {p : ℝ × ℝ} (hp : p ∈ regionII₁) :
    ultradiscreteHopfOrbit B p 2 = fixedPtII B := by
  have hpII : p ∈ regionII := regionII₁_subset_regionII hp
  have h1 : ultradiscreteHopfOrbit B p 1 = (p.2, B) := orbit_one_of_mem_regionII hpII
  have h1II : ultradiscreteHopfOrbit B p 1 ∈ regionII := by
    rw [h1, mem_regionII_iff]
    exact (mem_regionII₁_iff.mp hp).2
  change ultradiscreteHopfOrbit B p (1 + 1) = fixedPtII B
  rw [ultradiscreteHopfOrbit_succ, ultradiscreteHopfStep_eq_regionIIAffine h1II, h1,
    regionIIAffine_apply, fixedPtII_apply]

/-- When `B ≤ 0`, any state `p ∈ regionII₁` remains at `fixedPtII B` for all steps `n ≥ 2`. -/
theorem orbit_eq_fixedPtII_of_ge_two_of_mem_regionII₁ {B : ℝ} {p : ℝ × ℝ}
    (hB : B ≤ 0) (hp : p ∈ regionII₁) :
    ∀ n : ℕ, 2 ≤ n → ultradiscreteHopfOrbit B p n = fixedPtII B :=
  fun _ hn ↦ orbit_eq_fixedPtII_of_le hB (orbit_two_of_mem_regionII₁ hp) hn

end CaseIA

/-! ### 2. Case (i-b): Four-Step Flowchart from Region I to Region II-1 and Six-Step Absorption -/

section CaseIB

/-- Four-step flowchart for `B ≤ 0` starting from `p ∈ regionI`: at each step `k ∈ {1, 2, 3, 4}`,
either the orbit enters `regionII₁` with strictly negative second coordinate along the explicit
affine branch (and strictly negative first coordinate as well at step `4`), or it stays in
`regionI` and advances until entering `regionII₁` no later than step `4`. -/
theorem regionI_flowchart_branches {B : ℝ} {p : ℝ × ℝ} (hB : B ≤ 0) (hp : p ∈ regionI) :
    (ultradiscreteHopfOrbit B p 1 = (2 * p.1 + p.2, B - 2 * p.1) ∧
      (ultradiscreteHopfOrbit B p 1).2 < 0 ∧
      ultradiscreteHopfOrbit B p 1 ∈ regionII₁) ∨
    (0 < (ultradiscreteHopfOrbit B p 1).1 ∧
      ultradiscreteHopfOrbit B p 2 = (B + 2 * p.1 + 2 * p.2, B - 2 * (2 * p.1 + p.2)) ∧
      (ultradiscreteHopfOrbit B p 2).2 < 0 ∧
      ultradiscreteHopfOrbit B p 2 ∈ regionII₁) ∨
    (0 < (ultradiscreteHopfOrbit B p 2).1 ∧
      ultradiscreteHopfOrbit B p 3 = (3 * B + 2 * p.2, B - 2 * (B + 2 * p.1 + 2 * p.2)) ∧
      (ultradiscreteHopfOrbit B p 3).2 < 0 ∧
      ultradiscreteHopfOrbit B p 3 ∈ regionII₁) ∨
    (0 < (ultradiscreteHopfOrbit B p 3).1 ∧
      ultradiscreteHopfOrbit B p 4 = (5 * B - 4 * p.1, B - 2 * (3 * B + 2 * p.2)) ∧
      (ultradiscreteHopfOrbit B p 4).1 < 0 ∧
      (ultradiscreteHopfOrbit B p 4).2 < 0 ∧
      ultradiscreteHopfOrbit B p 4 ∈ regionII₁) := by
  have hp1 : 0 < p.1 := mem_regionI_iff.mp hp
  have h1 := orbit_one_of_mem_regionI (B := B) hp
  have hy1 : (ultradiscreteHopfOrbit B p 1).2 < 0 :=
    orbit_succ_snd_neg_of_pos_fst hB (k := 0) hp1
  rcases le_or_gt (ultradiscreteHopfOrbit B p 1).1 0 with hx1 | hx1
  · exact Or.inl ⟨h1, hy1, ⟨hx1, hy1.le⟩⟩
  · have h2 := orbit_two_of_mem_regionI hp hx1
    have hy2 : (ultradiscreteHopfOrbit B p 2).2 < 0 :=
      orbit_succ_snd_neg_of_pos_fst hB (k := 1) hx1
    rcases le_or_gt (ultradiscreteHopfOrbit B p 2).1 0 with hx2 | hx2
    · exact Or.inr (Or.inl ⟨hx1, h2, hy2, ⟨hx2, hy2.le⟩⟩)
    · have h3 := orbit_three_of_mem_regionI hp hx1 hx2
      have hy3 : (ultradiscreteHopfOrbit B p 3).2 < 0 :=
        orbit_succ_snd_neg_of_pos_fst hB (k := 2) hx2
      rcases le_or_gt (ultradiscreteHopfOrbit B p 3).1 0 with hx3 | hx3
      · exact Or.inr (Or.inr (Or.inl ⟨hx2, h3, hy3, ⟨hx3, hy3.le⟩⟩))
      · have h4 := orbit_four_of_mem_regionI hp hx1 hx2 hx3
        have hx4 : (ultradiscreteHopfOrbit B p 4).1 < 0 := by
          rw [h4]
          linarith
        have hy4 : (ultradiscreteHopfOrbit B p 4).2 < 0 :=
          orbit_succ_snd_neg_of_pos_fst hB (k := 3) hx3
        exact Or.inr (Or.inr (Or.inr ⟨hx3, h4, hx4, hy4, ⟨hx4.le, hy4.le⟩⟩))

/-- When `B ≤ 0`, every orbit starting in `regionI` enters `regionII₁` within at most four steps.
-/
theorem regionI_enters_regionII₁_within_four {B : ℝ} {p : ℝ × ℝ}
    (hB : B ≤ 0) (hp : p ∈ regionI) :
    ∃ k ≤ 4, ultradiscreteHopfOrbit B p k ∈ regionII₁ := by
  rcases regionI_flowchart_branches hB hp with
    ⟨_, _, h1⟩ | ⟨_, _, _, h2⟩ | ⟨_, _, _, h3⟩ | ⟨_, _, _, _, h4⟩
  · exact ⟨1, by omega, h1⟩
  · exact ⟨2, by omega, h2⟩
  · exact ⟨3, by omega, h3⟩
  · exact ⟨4, by omega, h4⟩

/-- When `B ≤ 0`, every orbit starting in `regionI` reaches `fixedPtII B` within six steps. -/
theorem orbit_six_of_mem_regionI {B : ℝ} {p : ℝ × ℝ} (hB : B ≤ 0) (hp : p ∈ regionI) :
    ultradiscreteHopfOrbit B p 6 = fixedPtII B := by
  obtain ⟨k, hk_le, hk_mem⟩ := regionI_enters_regionII₁_within_four hB hp
  have hk2 : ultradiscreteHopfOrbit B p (k + 2) = fixedPtII B := by
    rw [orbit_add_eq]
    exact orbit_two_of_mem_regionII₁ hk_mem
  exact orbit_eq_fixedPtII_of_le hB hk2 (by omega)

/-- When `B ≤ 0`, every orbit starting in `regionI` equals `fixedPtII B` for all `n ≥ 6`. -/
theorem orbit_eq_fixedPtII_of_ge_six_of_mem_regionI {B : ℝ} {p : ℝ × ℝ}
    (hB : B ≤ 0) (hp : p ∈ regionI) :
    ∀ n : ℕ, 6 ≤ n → ultradiscreteHopfOrbit B p n = fixedPtII B :=
  fun _ hn ↦ orbit_eq_fixedPtII_of_le hB (orbit_six_of_mem_regionI hB hp) hn

end CaseIB

/-! ### 3. Case (i-c): One-Step Entry from Region II-2 to Region I and Seven-Step Absorption -/

section CaseIC

/-- Every state `p ∈ regionII₂` enters `regionI` in one iteration step. -/
theorem regionII₂_enters_regionI_one {B : ℝ} {p : ℝ × ℝ} (hp : p ∈ regionII₂) :
    ultradiscreteHopfOrbit B p 1 ∈ regionI := by
  rw [orbit_one_of_mem_regionII (regionII₂_subset_regionII hp), mem_regionI_iff]
  exact (mem_regionII₂_iff.mp hp).2

/-- When `B ≤ 0`, every orbit starting in `regionII₂` reaches `fixedPtII B` within seven steps. -/
theorem orbit_seven_of_mem_regionII₂ {B : ℝ} {p : ℝ × ℝ} (hB : B ≤ 0) (hp : p ∈ regionII₂) :
    ultradiscreteHopfOrbit B p 7 = fixedPtII B := by
  change ultradiscreteHopfOrbit B p (1 + 6) = fixedPtII B
  rw [orbit_add_eq]
  exact orbit_six_of_mem_regionI hB (regionII₂_enters_regionI_one hp)

/-- When `B ≤ 0`, every orbit starting in `regionII₂` equals `fixedPtII B` for all `n ≥ 7`. -/
theorem orbit_eq_fixedPtII_of_ge_seven_of_mem_regionII₂ {B : ℝ} {p : ℝ × ℝ}
    (hB : B ≤ 0) (hp : p ∈ regionII₂) :
    ∀ n : ℕ, 7 ≤ n → ultradiscreteHopfOrbit B p n = fixedPtII B :=
  fun _ hn ↦ orbit_eq_fixedPtII_of_le hB (orbit_seven_of_mem_regionII₂ hB hp) hn

end CaseIC

/-! ### 4. Global Finite-Time Absorption and Global Asymptotic Stability for B ≤ 0 -/

section GlobalStability

/-- When `B ≤ 0`, every planar initial condition `p : ℝ × ℝ` reaches `fixedPtII B` within seven
iteration steps. -/
theorem orbit_seven_eq_fixedPtII_of_nonpos {B : ℝ} (hB : B ≤ 0) :
    ∀ p : ℝ × ℝ, ultradiscreteHopfOrbit B p 7 = fixedPtII B := by
  intro p
  rcases lt_or_ge 0 p.1 with hpI | hpII
  · exact orbit_eq_fixedPtII_of_ge_six_of_mem_regionI hB hpI 7 (by omega)
  · rcases le_or_gt p.2 0 with hp2 | hp2
    · exact orbit_eq_fixedPtII_of_ge_two_of_mem_regionII₁ hB ⟨hpII, hp2⟩ 7 (by omega)
    · exact orbit_seven_of_mem_regionII₂ hB ⟨hpII, hp2⟩

/-- When `B ≤ 0`, every planar initial condition `p : ℝ × ℝ` equals `fixedPtII B` for all
`n ≥ 7`. -/
theorem orbit_eq_fixedPtII_of_ge_seven_of_nonpos {B : ℝ} (hB : B ≤ 0) :
    ∀ p : ℝ × ℝ, ∀ n : ℕ, 7 ≤ n → ultradiscreteHopfOrbit B p n = fixedPtII B :=
  fun p _ hn ↦ orbit_eq_fixedPtII_of_le hB (orbit_seven_eq_fixedPtII_of_nonpos hB p) hn

/-- When `B ≤ 0`, every trajectory of `ultradiscreteHopfStep B` converges to `fixedPtII B`. -/
theorem tendsto_orbit_fixedPtII_of_nonpos {B : ℝ} (hB : B ≤ 0) :
    ∀ p : ℝ × ℝ, Filter.Tendsto (ultradiscreteHopfOrbit B p) Filter.atTop (nhds (fixedPtII B)) :=
  fun p ↦ tendsto_atTop_of_eventually_const (orbit_eq_fixedPtII_of_ge_seven_of_nonpos hB p)

private lemma abs_pair_comb_le (a b x y M : ℝ) (hx : |x| ≤ M) (hy : |y| ≤ M)
    (hab : |a| + |b| ≤ 8) :
    |a * x + b * y| ≤ 8 * M := by
  have hM : 0 ≤ M := (abs_nonneg _).trans hx
  calc |a * x + b * y| ≤ |a * x| + |b * y| := abs_add_le _ _
    _ = |a| * |x| + |b| * |y| := by rw [abs_mul, abs_mul]
    _ ≤ |a| * M + |b| * M := by gcongr
    _ = (|a| + |b|) * M := by ring
    _ ≤ 8 * M := by gcongr

private lemma max_abs_orbit_zero_of_mem_regionII₁ {p : ℝ × ℝ} (hp : p ∈ regionII₁) :
    ∀ n : ℕ, max |(ultradiscreteHopfOrbit 0 p n).1| |(ultradiscreteHopfOrbit 0 p n).2| ≤
      max |p.1| |p.2| := by
  intro n
  rcases n with _ | _ | n
  · rfl
  · rw [orbit_one_of_mem_regionII (regionII₁_subset_regionII hp), abs_zero]
    exact max_le (le_max_right _ _) (le_max_of_le_left (abs_nonneg _))
  · have hn : ultradiscreteHopfOrbit 0 p (n + 2) = fixedPtII 0 :=
      orbit_eq_fixedPtII_of_ge_two_of_mem_regionII₁ le_rfl hp (n + 2) (by omega)
    rw [hn, fixedPtII_apply, abs_zero, max_self]
    exact le_max_of_le_left (abs_nonneg _)

private lemma max_abs_orbit_zero_of_mem_regionI {p : ℝ × ℝ} (hp : p ∈ regionI) :
    ∀ n : ℕ, max |(ultradiscreteHopfOrbit 0 p n).1| |(ultradiscreteHopfOrbit 0 p n).2| ≤
      8 * max |p.1| |p.2| := by
  let M : ℝ := max |p.1| |p.2|
  have hM1 : |p.1| ≤ M := le_max_left _ _
  have hM2 : |p.2| ≤ M := le_max_right _ _
  have hM0 : 0 ≤ M := (abs_nonneg _).trans hM1
  have hstep1 : max |(ultradiscreteHopfOrbit 0 p 1).1| |(ultradiscreteHopfOrbit 0 p 1).2| ≤
      8 * M := by
    rw [orbit_one_of_mem_regionI hp]
    refine max_le ?_ ?_
    · have heq : 2 * p.1 + p.2 = 2 * p.1 + 1 * p.2 := by ring
      rw [heq]
      exact abs_pair_comb_le 2 1 p.1 p.2 M hM1 hM2 (by norm_num)
    · have heq : (0 : ℝ) - 2 * p.1 = (-2) * p.1 + 0 * p.2 := by ring
      rw [heq]
      exact abs_pair_comb_le (-2) 0 p.1 p.2 M hM1 hM2 (by norm_num)
  have hstep2 : 0 < (ultradiscreteHopfOrbit 0 p 1).1 →
      max |(ultradiscreteHopfOrbit 0 p 2).1| |(ultradiscreteHopfOrbit 0 p 2).2| ≤ 8 * M := by
    intro hx1
    rw [orbit_two_of_mem_regionI hp hx1]
    refine max_le ?_ ?_
    · have heq : (0 : ℝ) + 2 * p.1 + 2 * p.2 = 2 * p.1 + 2 * p.2 := by ring
      rw [heq]
      exact abs_pair_comb_le 2 2 p.1 p.2 M hM1 hM2 (by norm_num)
    · have heq : (0 : ℝ) - 2 * (2 * p.1 + p.2) = (-4) * p.1 + (-2) * p.2 := by ring
      rw [heq]
      exact abs_pair_comb_le (-4) (-2) p.1 p.2 M hM1 hM2 (by norm_num)
  have hstep3 : 0 < (ultradiscreteHopfOrbit 0 p 2).1 →
      max |(ultradiscreteHopfOrbit 0 p 3).1| |(ultradiscreteHopfOrbit 0 p 3).2| ≤ 8 * M := by
    intro hx2
    have hx1 := orbit_succ_pos_fst le_rfl p 0 hx2
    rw [orbit_three_of_mem_regionI hp hx1 hx2]
    refine max_le ?_ ?_
    · have heq : 3 * (0 : ℝ) + 2 * p.2 = 0 * p.1 + 2 * p.2 := by ring
      rw [heq]
      exact abs_pair_comb_le 0 2 p.1 p.2 M hM1 hM2 (by norm_num)
    · have heq : (0 : ℝ) - 2 * (0 + 2 * p.1 + 2 * p.2) = (-4) * p.1 + (-4) * p.2 := by ring
      rw [heq]
      exact abs_pair_comb_le (-4) (-4) p.1 p.2 M hM1 hM2 (by norm_num)
  have hstep4 : 0 < (ultradiscreteHopfOrbit 0 p 3).1 →
      max |(ultradiscreteHopfOrbit 0 p 4).1| |(ultradiscreteHopfOrbit 0 p 4).2| ≤ 8 * M := by
    intro hx3
    have hx2 := orbit_succ_pos_fst le_rfl p 1 hx3
    have hx1 := orbit_succ_pos_fst le_rfl p 0 hx2
    rw [orbit_four_of_mem_regionI hp hx1 hx2 hx3]
    refine max_le ?_ ?_
    · have heq : 5 * (0 : ℝ) - 4 * p.1 = (-4) * p.1 + 0 * p.2 := by ring
      rw [heq]
      exact abs_pair_comb_le (-4) 0 p.1 p.2 M hM1 hM2 (by norm_num)
    · have heq : (0 : ℝ) - 2 * (3 * (0 : ℝ) + 2 * p.2) = 0 * p.1 + (-4) * p.2 := by ring
      rw [heq]
      exact abs_pair_comb_le 0 (-4) p.1 p.2 M hM1 hM2 (by norm_num)
  intro n
  rcases n with _ | n
  · exact le_mul_of_one_le_left hM0 (by norm_num)
  · rcases regionI_flowchart_branches le_rfl hp with
      ⟨_, _, h1⟩ | ⟨hx1, _, _, h2⟩ | ⟨hx2, _, _, h3⟩ | ⟨hx3, _, _, _, h4⟩
    · rw [Nat.add_comm, orbit_add_eq]
      exact (max_abs_orbit_zero_of_mem_regionII₁ h1 n).trans hstep1
    · rcases n with _ | n
      · exact hstep1
      · rw [Nat.add_comm, orbit_add_eq]
        exact (max_abs_orbit_zero_of_mem_regionII₁ h2 n).trans (hstep2 hx1)
    · rcases n with _ | _ | n
      · exact hstep1
      · exact hstep2 (orbit_succ_pos_fst le_rfl p 0 hx2)
      · rw [Nat.add_comm, orbit_add_eq]
        exact (max_abs_orbit_zero_of_mem_regionII₁ h3 n).trans (hstep3 hx2)
    · rcases n with _ | _ | _ | n
      · exact hstep1
      · exact hstep2 (orbit_succ_pos_fst le_rfl p 0 (orbit_succ_pos_fst le_rfl p 1 hx3))
      · exact hstep3 (orbit_succ_pos_fst le_rfl p 1 hx3)
      · rw [Nat.add_comm, orbit_add_eq]
        exact (max_abs_orbit_zero_of_mem_regionII₁ h4 n).trans (hstep4 hx3)

private lemma max_abs_orbit_zero_le (p : ℝ × ℝ) (n : ℕ) :
    max |(ultradiscreteHopfOrbit 0 p n).1| |(ultradiscreteHopfOrbit 0 p n).2| ≤
      8 * max |p.1| |p.2| := by
  rcases lt_or_ge 0 p.1 with hpI | hpII
  · exact max_abs_orbit_zero_of_mem_regionI hpI n
  · rcases le_or_gt p.2 0 with hp2 | hp2
    · have h0 : 0 ≤ max |p.1| |p.2| := le_max_of_le_left (abs_nonneg _)
      exact (max_abs_orbit_zero_of_mem_regionII₁ ⟨hpII, hp2⟩ n).trans (by linarith)
    · rcases n with _ | n
      · have h0 : 0 ≤ max |p.1| |p.2| := le_max_of_le_left (abs_nonneg _)
        exact le_mul_of_one_le_left h0 (by norm_num)
      · rw [Nat.add_comm, orbit_add_eq]
        have h1I : ultradiscreteHopfOrbit 0 p 1 ∈ regionI :=
          regionII₂_enters_regionI_one ⟨hpII, hp2⟩
        have h1eq : ultradiscreteHopfOrbit 0 p 1 = (p.2, 0) :=
          orbit_one_of_mem_regionII hpII
        have hle : max |(ultradiscreteHopfOrbit 0 p 1).1| |(ultradiscreteHopfOrbit 0 p 1).2| ≤
            max |p.1| |p.2| := by
          rw [h1eq, abs_zero]
          exact max_le (le_max_right _ _) (le_max_of_le_left (abs_nonneg _))
        exact (max_abs_orbit_zero_of_mem_regionI h1I n).trans (by linarith)

/-- When `B ≤ 0`, the unique equilibrium `fixedPtII B = (B, B)` is discrete-time Lyapunov
stable. -/
theorem isDiscreteLyapunovStable_fixedPtII_of_nonpos {B : ℝ} (hB : B ≤ 0) :
    Dynamics.IsDiscreteLyapunovStable (ultradiscreteHopfStep B) (fixedPtII B) := by
  rw [Dynamics.isDiscreteLyapunovStable_iff_dist]
  intro ε hε
  rcases lt_or_eq_of_le hB with hB_neg | rfl
  · refine ⟨min (-B / 2) ε, lt_min (by linarith) hε, fun p hp n ↦ ?_⟩
    rw [← ultradiscreteHopfOrbit_def]
    have hp_dist : max |p.1 - B| |p.2 - B| < min (-B / 2) ε := by
      simpa [Prod.dist_eq, Real.dist_eq, fixedPtII_apply] using hp
    have hx_lt : |p.1 - B| < -B / 2 :=
      (le_max_left _ _).trans_lt (hp_dist.trans_le (min_le_left _ _))
    have hy_lt : |p.2 - B| < -B / 2 :=
      (le_max_right _ _).trans_lt (hp_dist.trans_le (min_le_left _ _))
    have hx_neg : p.1 ≤ 0 := by linarith [(abs_lt.mp hx_lt).2]
    have hy_neg : p.2 ≤ 0 := by linarith [(abs_lt.mp hy_lt).2]
    have hpII₁ : p ∈ regionII₁ := ⟨hx_neg, hy_neg⟩
    rcases n with _ | _ | n
    · exact hp.trans_le (min_le_right _ _)
    · rw [orbit_one_of_mem_regionII (regionII₁_subset_regionII hpII₁)]
      have h1_dist : dist (p.2, B) (fixedPtII B) = |p.2 - B| := by
        rw [fixedPtII_apply, dist_prod_same_right, Real.dist_eq]
      rw [h1_dist]
      exact (le_max_right _ _).trans_lt (hp_dist.trans_le (min_le_right _ _))
    · rw [orbit_eq_fixedPtII_of_ge_two_of_mem_regionII₁ hB hpII₁ (n + 2) (by omega), dist_self]
      exact hε
  · refine ⟨ε / 9, by positivity, fun p hp n ↦ ?_⟩
    rw [← ultradiscreteHopfOrbit_def]
    have hp_dist : max |p.1| |p.2| < ε / 9 := by
      simpa [Prod.dist_eq, Real.dist_eq, fixedPtII_apply] using hp
    have hn_dist :
        dist (ultradiscreteHopfOrbit 0 p n) (fixedPtII 0) =
          max |(ultradiscreteHopfOrbit 0 p n).1| |(ultradiscreteHopfOrbit 0 p n).2| := by
      simp [Prod.dist_eq, fixedPtII_apply]
    rw [hn_dist]
    exact (max_abs_orbit_zero_le p n).trans_lt (by linarith)

/-- When `B ≤ 0`, the unique equilibrium `fixedPtII B = (B, B)` is discrete-time globally
asymptotically stable on `Set.univ`. -/
theorem isDiscreteGloballyAsymptoticallyStable_fixedPtII_of_nonpos {B : ℝ} (hB : B ≤ 0) :
    Dynamics.IsDiscreteGloballyAsymptoticallyStableIn
      (ultradiscreteHopfStep B) Set.univ (fixedPtII B) :=
  ⟨isDiscreteLyapunovStable_fixedPtII_of_nonpos hB,
    fun p _ ↦ tendsto_orbit_fixedPtII_of_nonpos hB p⟩

end GlobalStability

/-! ### 5. Subcritical Excitability for B ≤ 0 and Witnesses for B = -1 -/

section ExcitabilityWitnesses

/-- When `B ≤ 0`, every orbit starting in `regionII₁` stays in `regionII` for all `n : ℕ`. -/
theorem orbit_mem_regionII_of_mem_regionII₁ {B : ℝ} (hB : B ≤ 0) {p : ℝ × ℝ}
    (hp : p ∈ regionII₁) (n : ℕ) :
    ultradiscreteHopfOrbit B p n ∈ regionII := by
  rcases n with _ | _ | n
  · exact regionII₁_subset_regionII hp
  · rw [orbit_one_of_mem_regionII (regionII₁_subset_regionII hp), mem_regionII_iff]
    exact (mem_regionII₁_iff.mp hp).2
  · rw [orbit_eq_fixedPtII_of_ge_two_of_mem_regionII₁ hB hp (n + 2) (by omega)]
    exact fixedPtII_mem_regionII_of_nonpos hB

/-- Subcritical excitability dichotomy for `B ≤ 0`: any initial state `p ∈ regionII` either lies
in `regionII₁` (staying in `regionII` for all `n : ℕ` and settling at `fixedPtII B` for all
`n ≥ 2`) or lies in `regionII₂` (entering `regionI` at step `1` with first coordinate `p.2 > 0`
before returning to `fixedPtII B` for all `n ≥ 7`). -/
theorem excitability_dichotomy_of_nonpos {B : ℝ} (hB : B ≤ 0) {p : ℝ × ℝ} (hp : p ∈ regionII) :
    (p ∈ regionII₁ ∧
      (∀ n : ℕ, ultradiscreteHopfOrbit B p n ∈ regionII) ∧
      ∀ n : ℕ, 2 ≤ n → ultradiscreteHopfOrbit B p n = fixedPtII B) ∨
    (p ∈ regionII₂ ∧
      ultradiscreteHopfOrbit B p 1 ∈ regionI ∧
      (ultradiscreteHopfOrbit B p 1).1 = p.2 ∧
      ∀ n : ℕ, 7 ≤ n → ultradiscreteHopfOrbit B p n = fixedPtII B) := by
  rcases le_or_gt p.2 0 with hp2 | hp2
  · have hpII₁ : p ∈ regionII₁ := ⟨hp, hp2⟩
    exact Or.inl ⟨hpII₁, orbit_mem_regionII_of_mem_regionII₁ hB hpII₁,
      orbit_eq_fixedPtII_of_ge_two_of_mem_regionII₁ hB hpII₁⟩
  · have hpII₂ : p ∈ regionII₂ := ⟨hp, hp2⟩
    refine Or.inr ⟨hpII₂, regionII₂_enters_regionI_one hpII₂, ?_,
      orbit_eq_fixedPtII_of_ge_seven_of_mem_regionII₂ hB hpII₂⟩
    rw [orbit_one_of_mem_regionII hp]

private lemma orbit_step_eval {B x y x' y' : ℝ} {p : ℝ × ℝ} {n : ℕ}
    (hn : ultradiscreteHopfOrbit B p n = (x, y))
    (hx : y + max 0 (2 * x) = x') (hy : B - max 0 (2 * x) = y') :
    ultradiscreteHopfOrbit B p (n + 1) = (x', y') := by
  rw [ultradiscreteHopfOrbit_succ, hn, ultradiscreteHopfStep_apply, hx, hy]

/-- Subthreshold excitability witness at `B = -1`: starting from `(-10, -5) ∈ regionII₁`,
the trajectory steps to `(-5, -1)` and settles at `(-1, -1)` at step `2`, remaining in
`regionII` (`X_n ≤ 0`) for all `n : ℕ`. -/
theorem excitability_subthreshold_witness :
    let p₀ : ℝ × ℝ := (-10, -5)
    p₀ ∈ regionII₁ ∧
    ultradiscreteHopfOrbit (-1) p₀ 1 = (-5, -1) ∧
    ultradiscreteHopfOrbit (-1) p₀ 2 = (-1, -1) ∧
    ∀ n : ℕ, (ultradiscreteHopfOrbit (-1) p₀ n).1 ≤ 0 := by
  intro p₀
  have hp₀ : p₀ ∈ regionII₁ := by
    rw [mem_regionII₁_iff]
    norm_num [p₀]
  have h1 : ultradiscreteHopfOrbit (-1) p₀ 1 = (-5, -1) :=
    orbit_step_eval rfl (by norm_num) (by norm_num)
  have h2 : ultradiscreteHopfOrbit (-1) p₀ 2 = (-1, -1) :=
    orbit_step_eval h1 (by norm_num) (by norm_num)
  refine ⟨hp₀, h1, h2, fun n ↦ ?_⟩
  rcases n with _ | _ | n
  · norm_num [p₀]
  · rw [h1]
    norm_num
  · have hn : ultradiscreteHopfOrbit (-1) p₀ (n + 2) = fixedPtII (-1) :=
      orbit_eq_fixedPtII_of_ge_two_of_mem_regionII₁ (by norm_num) hp₀ (n + 2) (by omega)
    rw [hn, fixedPtII_apply]
    norm_num

/-- Suprathreshold excitability witness at `B = -1`: starting from `p₀ = (-10, 5) ∈ regionII₂`,
the trajectory follows `(-10, 5) → (5, -1) → (9, -11) → (7, -19) → (-5, -15) → (-15, -1) →
(-1, -1)`, spending steps `1`, `2`, `3` in `regionI` (`X_n > 0`) before returning to `(-1, -1)` at
step `6`; likewise `q₀ = (-10, 2) ∈ regionII₂` follows `(-10, 2) → (2, -1) → (3, -5) → (1, -7)
→ (-5, -3) → (-3, -1) → (-1, -1)`. -/
theorem excitability_suprathreshold_witness :
    let p₀ : ℝ × ℝ := (-10, 5)
    let q₀ : ℝ × ℝ := (-10, 2)
    (p₀ ∈ regionII₂ ∧
      ultradiscreteHopfOrbit (-1) p₀ 1 = (5, -1) ∧
      0 < (ultradiscreteHopfOrbit (-1) p₀ 1).1 ∧
      ultradiscreteHopfOrbit (-1) p₀ 2 = (9, -11) ∧
      0 < (ultradiscreteHopfOrbit (-1) p₀ 2).1 ∧
      ultradiscreteHopfOrbit (-1) p₀ 3 = (7, -19) ∧
      0 < (ultradiscreteHopfOrbit (-1) p₀ 3).1 ∧
      ultradiscreteHopfOrbit (-1) p₀ 4 = (-5, -15) ∧
      ultradiscreteHopfOrbit (-1) p₀ 5 = (-15, -1) ∧
      ultradiscreteHopfOrbit (-1) p₀ 6 = (-1, -1)) ∧
    (q₀ ∈ regionII₂ ∧
      ultradiscreteHopfOrbit (-1) q₀ 1 = (2, -1) ∧
      0 < (ultradiscreteHopfOrbit (-1) q₀ 1).1 ∧
      ultradiscreteHopfOrbit (-1) q₀ 2 = (3, -5) ∧
      0 < (ultradiscreteHopfOrbit (-1) q₀ 2).1 ∧
      ultradiscreteHopfOrbit (-1) q₀ 3 = (1, -7) ∧
      0 < (ultradiscreteHopfOrbit (-1) q₀ 3).1 ∧
      ultradiscreteHopfOrbit (-1) q₀ 4 = (-5, -3) ∧
      ultradiscreteHopfOrbit (-1) q₀ 5 = (-3, -1) ∧
      ultradiscreteHopfOrbit (-1) q₀ 6 = (-1, -1)) := by
  intro p₀ q₀
  have hp₀ : p₀ ∈ regionII₂ := by
    rw [mem_regionII₂_iff]
    norm_num [p₀]
  have hp1 : ultradiscreteHopfOrbit (-1) p₀ 1 = (5, -1) :=
    orbit_step_eval rfl (by norm_num) (by norm_num)
  have hp2 : ultradiscreteHopfOrbit (-1) p₀ 2 = (9, -11) :=
    orbit_step_eval hp1 (by norm_num) (by norm_num)
  have hp3 : ultradiscreteHopfOrbit (-1) p₀ 3 = (7, -19) :=
    orbit_step_eval hp2 (by norm_num) (by norm_num)
  have hp4 : ultradiscreteHopfOrbit (-1) p₀ 4 = (-5, -15) :=
    orbit_step_eval hp3 (by norm_num) (by norm_num)
  have hp5 : ultradiscreteHopfOrbit (-1) p₀ 5 = (-15, -1) :=
    orbit_step_eval hp4 (by norm_num) (by norm_num)
  have hp6 : ultradiscreteHopfOrbit (-1) p₀ 6 = (-1, -1) :=
    orbit_step_eval hp5 (by norm_num) (by norm_num)
  have hq₀ : q₀ ∈ regionII₂ := by
    rw [mem_regionII₂_iff]
    norm_num [q₀]
  have hq1 : ultradiscreteHopfOrbit (-1) q₀ 1 = (2, -1) :=
    orbit_step_eval rfl (by norm_num) (by norm_num)
  have hq2 : ultradiscreteHopfOrbit (-1) q₀ 2 = (3, -5) :=
    orbit_step_eval hq1 (by norm_num) (by norm_num)
  have hq3 : ultradiscreteHopfOrbit (-1) q₀ 3 = (1, -7) :=
    orbit_step_eval hq2 (by norm_num) (by norm_num)
  have hq4 : ultradiscreteHopfOrbit (-1) q₀ 4 = (-5, -3) :=
    orbit_step_eval hq3 (by norm_num) (by norm_num)
  have hq5 : ultradiscreteHopfOrbit (-1) q₀ 5 = (-3, -1) :=
    orbit_step_eval hq4 (by norm_num) (by norm_num)
  have hq6 : ultradiscreteHopfOrbit (-1) q₀ 6 = (-1, -1) :=
    orbit_step_eval hq5 (by norm_num) (by norm_num)
  refine ⟨⟨hp₀, hp1, by rw [hp1]; norm_num, hp2, by rw [hp2]; norm_num,
      hp3, by rw [hp3]; norm_num, hp4, hp5, hp6⟩,
    ⟨hq₀, hq1, by rw [hq1]; norm_num, hq2, by rw [hq2]; norm_num,
      hq3, by rw [hq3]; norm_num, hq4, hq5, hq6⟩⟩

end ExcitabilityWitnesses

end Papers.arxiv_2103_16777

end
