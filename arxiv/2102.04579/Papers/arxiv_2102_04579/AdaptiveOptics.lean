module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ulysse Chabaud, Damian Markham, Adel Sohbi,
   "Quantum machine learning with adaptive linear optics", arXiv:2102.04579,
   https://arxiv.org/abs/2102.04579, DOI: https://doi.org/10.22331/q-2021-07-05-496. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.Bipartite
public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import Papers.arxiv_2102_04579.FockSpace

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Adaptive Linear Optical Interferometers and Partial-Trace Overlap Identities

This module formalizes the adaptive linear optical model of Section 3.1–3.2 of
*Quantum machine learning with adaptive linear optics* (`arXiv:2102.04579`):
adaptive interferometers `U^p` (`main.tex:376-386`), total and marginal output probabilities
(`main.tex:730, 738`), inductive probability normalization, unnormalized post-measurement output
states `|ψ_p⟩` (`main.tex:819`), partial-trace Eq. `outputALO` (`main.tex:392`), the four-step
overlap trace identity Eq. `overlapALO` (`main.tex:429-435`) for unnormalized and normalized
states, and the 2-mode 50:50 beam-splitter counterexample documenting the missing normalization
factor in Eq. `overlapALO`.

## Main definitions

- `AdaptiveInterferometer`: `m`-mode adaptive interferometer with `k ≤ m` adaptive layers.
- `AdaptiveInterferometer.unitaryAt`: branch interferometer `U^p` (`main.tex:376`).
- `totalProb`, `adapProb`, `finalProb`: joint, adaptive, and final probabilities.
- `outputState`: unnormalized post-measurement state `|ψ_p⟩` (`main.tex:819`).
- `BoundedFock`, `bipartiteEvolvedState`, `embedSectorState`: bipartite Fock embeddings.

## Main results

- `AdaptiveInterferometer.unitaryAt_mem_unitaryGroup`: every branch `U^p` is unitary.
- `sum_totalProb_eq_one`, `sum_finalProb_eq_one`: adaptive output distributions sum to `1`.
- `partialTraceLeft_outputALO`: partial trace yields `|ψ_p⟩⟨ψ_p|` (`main.tex:392`).
- `overlapALO_chain`, `overlapALO_normalized`, `counterexample_overlapALO_normalized`:
  unnormalized and normalized Eq. `overlapALO` (`main.tex:429-435`) and beam-splitter witness.
-/

public section

namespace Papers.arxiv_2102_04579

open scoped BigOperators Matrix Kronecker

/-! ### Adaptive linear optical interferometers -/

/-- An adaptive linear optical interferometer over `m` modes with `k ≤ m` single-mode adaptive
photon-number measurements (`main.tex:373-388`, Eq. `Up` and Eq. `eq:adapUnit`). -/
@[ext]
structure AdaptiveInterferometer (m k : ℕ) where
  /-- The number of adaptive measurements does not exceed the number of modes. -/
  hk : k ≤ m
  /-- Initial nonadaptive `m`-mode unitary interferometer `U_0`. -/
  initial : Matrix (Fin m) (Fin m) ℂ
  /-- Unitarity of `U_0`. -/
  initial_mem_unitary : initial ∈ Matrix.unitaryGroup (Fin m) ℂ
  /-- Adaptive unitary `U_{j+1}(p_1, ..., p_{j+1})` on the remaining `m - (j + 1)` modes. -/
  step : (j : Fin k) → (Fin (j.1 + 1) → ℕ) → Matrix (Fin (m - (j.1 + 1))) (Fin (m - (j.1 + 1))) ℂ
  /-- Unitarity of each adaptive layer `U_{j+1}(p_1, ..., p_{j+1})`. -/
  step_mem_unitary : ∀ j p, step j p ∈ Matrix.unitaryGroup (Fin (m - (j.1 + 1))) ℂ

namespace AdaptiveInterferometer

/-- Prefix interferometer after the first `l ≤ k` adaptive measurements (`main.tex:376`). -/
def unitaryPrefix {m k : ℕ} (𝒰 : AdaptiveInterferometer m k) :
    (l : ℕ) → (hl : l ≤ k) → (Fin l → ℕ) → Matrix (Fin m) (Fin m) ℂ
  | 0, _, _ => 𝒰.initial
  | l + 1, hl, p =>
      blockIdMatrix (le_trans hl 𝒰.hk) (𝒰.step ⟨l, hl⟩ p) *
        𝒰.unitaryPrefix l (Nat.le_of_succ_le hl) (fun i ↦ p i.castSucc)

/-- Every prefix interferometer `unitaryPrefix` is unitary. -/
theorem unitaryPrefix_mem_unitaryGroup {m k : ℕ} (𝒰 : AdaptiveInterferometer m k) :
    ∀ (l : ℕ) (hl : l ≤ k) (p : Fin l → ℕ),
      𝒰.unitaryPrefix l hl p ∈ Matrix.unitaryGroup (Fin m) ℂ
  | 0, _, _ => 𝒰.initial_mem_unitary
  | l + 1, hl, p =>
      Submonoid.mul_mem _
        (blockIdMatrix_mem_unitaryGroup (le_trans hl 𝒰.hk) (𝒰.step_mem_unitary ⟨l, hl⟩ p))
        (𝒰.unitaryPrefix_mem_unitaryGroup l (Nat.le_of_succ_le hl) _)

/-- The complete unitary matrix `U^p` corresponding to adaptive measurement outcome `p : Fin k → ℕ`
(`main.tex:376`, Eq. `Up`). -/
def unitaryAt {m k : ℕ} (𝒰 : AdaptiveInterferometer m k) (p : Fin k → ℕ) :
    Matrix (Fin m) (Fin m) ℂ :=
  𝒰.unitaryPrefix k le_rfl p

/-- Every adaptive branch `U^p` is an `m × m` unitary matrix. -/
theorem unitaryAt_mem_unitaryGroup {m k : ℕ} (𝒰 : AdaptiveInterferometer m k) (p : Fin k → ℕ) :
    𝒰.unitaryAt p ∈ Matrix.unitaryGroup (Fin m) ℂ :=
  𝒰.unitaryPrefix_mem_unitaryGroup k le_rfl p

/-- Single-adaptive-measurement formula `U^p = (1_1 ⊕ U_1(p)) U_0` (`main.tex:376`). -/
theorem unitaryAt_one {m : ℕ} (𝒰 : AdaptiveInterferometer m 1) (p : Fin 1 → ℕ) :
    𝒰.unitaryAt p = blockIdMatrix 𝒰.hk (𝒰.step ⟨0, by omega⟩ p) * 𝒰.initial := by
  rfl

end AdaptiveInterferometer

/-- Total probability `Pr^{total}_{m, n}[p, s]` of observing adaptive outcome `p ∈ Φ_{k, r}` and
final outcome `s ∈ Φ_{m-k, n-r}` on standard input `t = (1^n, 0^{m-n})` (`main.tex:730`). -/
noncomputable def totalProb {m n k r : ℕ} (𝒰 : AdaptiveInterferometer m k)
    (hn : n ≤ m) (hr : r ≤ n) (p : FockIndex k r) (s : FockIndex (m - k) (n - r)) : ℝ :=
  bosonProb (𝒰.unitaryAt p.1)
    ⟨concatIndex 𝒰.hk p.1 s.1, concatIndex_mem_modeSpace 𝒰.hk hr p.2 s.2⟩
    (standardInputIndex hn)

/-- Explicit permanent formula for `totalProb` (`main.tex:730`):
`Pr^{total}_{m, n}[p, s] = (p! * s!)⁻¹ * |Per(U^p_{(p, s), t})|^2`. -/
theorem totalProb_eq {m n k r : ℕ} (𝒰 : AdaptiveInterferometer m k)
    (hn : n ≤ m) (hr : r ≤ n) (p : FockIndex k r) (s : FockIndex (m - k) (n - r)) :
    totalProb 𝒰 hn hr p s =
      ‖(repeatSquare (𝒰.unitaryAt p.1) (concatIndex 𝒰.hk p.1 s.1) (standardInput m n)
        (mem_modeSpace.mp (concatIndex_mem_modeSpace 𝒰.hk hr p.2 s.2))
        (sum_standardInput hn)).permanent‖ ^ 2 /
        ((multiFact p.1 : ℝ) * (multiFact s.1 : ℝ)) := by
  unfold totalProb
  rw [bosonProb_eq, multiFact_concatIndex]
  have hst : (standardInputIndex hn).1 = standardInput m n := standardInputIndex_val hn
  have hcongr : ∀ {t₁ t₂ : Fin m → ℕ} (ht : t₁ = t₂) (h1 : ∑ i, t₁ i = n) (h2 : ∑ i, t₂ i = n),
      repeatSquare (𝒰.unitaryAt p.1) (concatIndex 𝒰.hk p.1 s.1) t₁
        (mem_modeSpace.mp (concatIndex_mem_modeSpace 𝒰.hk hr p.2 s.2)) h1 =
      repeatSquare (𝒰.unitaryAt p.1) (concatIndex 𝒰.hk p.1 s.1) t₂
        (mem_modeSpace.mp (concatIndex_mem_modeSpace 𝒰.hk hr p.2 s.2)) h2 := by
    rintro t₁ _ rfl _ _; rfl
  rw [hcongr hst _ (sum_standardInput hn), hst, multiFact_standardInput]
  push_cast
  ring

/-- Probability `Pr^{adap}_{m, n}[p]` of obtaining adaptive measurement outcome `p ∈ Φ_{k, r}`
(`main.tex:810, 822`). -/
noncomputable def adapProb {m n k r : ℕ} (𝒰 : AdaptiveInterferometer m k)
    (hn : n ≤ m) (hr : r ≤ n) (p : FockIndex k r) : ℝ :=
  ∑ s : FockIndex (m - k) (n - r), totalProb 𝒰 hn hr p s

/-- Lower bound `Pr^{total}_{m, n}[p, s] ≤ Pr^{adap}_{m, n}[p]`. -/
theorem totalProb_le_adapProb {m n k r : ℕ} (𝒰 : AdaptiveInterferometer m k)
    (hn : n ≤ m) (hr : r ≤ n) (p : FockIndex k r) (s : FockIndex (m - k) (n - r)) :
    totalProb 𝒰 hn hr p s ≤ adapProb 𝒰 hn hr p := by
  unfold adapProb
  exact Finset.single_le_sum (f := fun s' ↦ totalProb 𝒰 hn hr p s')
    (fun s' _ ↦ by rw [totalProb_eq]; positivity) (Finset.mem_univ s)

/-- Marginal final probability `Pr^{final}_{m, n}[s]` of obtaining final outcome
`s ∈ Φ_{m-k, n-r}` (`main.tex:737-739`, Eq. `probak`). -/
noncomputable def finalProb {m n k r : ℕ} (𝒰 : AdaptiveInterferometer m k)
    (hn : n ≤ m) (hr : r ≤ n) (s : FockIndex (m - k) (n - r)) : ℝ :=
  ∑ p : FockIndex k r, totalProb 𝒰 hn hr p s

/-- Lower bound `Pr^{total}_{m, n}[p, s] ≤ Pr^{final}_{m, n}[s]`. -/
theorem totalProb_le_finalProb {m n k r : ℕ} (𝒰 : AdaptiveInterferometer m k)
    (hn : n ≤ m) (hr : r ≤ n) (p : FockIndex k r) (s : FockIndex (m - k) (n - r)) :
    totalProb 𝒰 hn hr p s ≤ finalProb 𝒰 hn hr s := by
  unfold finalProb
  exact Finset.single_le_sum (f := fun p' ↦ totalProb 𝒰 hn hr p' s)
    (fun p' _ ↦ by rw [totalProb_eq]; positivity) (Finset.mem_univ p)

/-- Explicit permanent sum formula for `finalProb` (`main.tex:738`, Eq. `probak`). -/
theorem finalProb_eq {m n k r : ℕ} (𝒰 : AdaptiveInterferometer m k)
    (hn : n ≤ m) (hr : r ≤ n) (s : FockIndex (m - k) (n - r)) :
    finalProb 𝒰 hn hr s =
      ((multiFact s.1 : ℝ)⁻¹) *
        ∑ p : FockIndex k r,
          ((multiFact p.1 : ℝ)⁻¹) *
            ‖(repeatSquare (𝒰.unitaryAt p.1) (concatIndex 𝒰.hk p.1 s.1) (standardInput m n)
              (mem_modeSpace.mp (concatIndex_mem_modeSpace 𝒰.hk hr p.2 s.2))
              (sum_standardInput hn)).permanent‖ ^ 2 := by
  unfold finalProb
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [totalProb_eq]
  ring

/-- Equivalence splitting `FockIndex m n` into `(r, p ∈ Φ_{l, r}, s ∈ Φ_{m-l, n-r})`. -/
private def fockSplitEquiv {m n l : ℕ} (hl : l ≤ m) :
    (Σ r : Fin (n + 1), FockIndex l r.1 × FockIndex (m - l) (n - r.1)) ≃ FockIndex m n where
  toFun x := ⟨concatIndex hl x.2.1.1 x.2.2.1,
    concatIndex_mem_modeSpace hl (Nat.le_of_lt_succ x.1.2) x.2.1.2 x.2.2.2⟩
  invFun u :=
    let p : Fin l → ℕ := fun i ↦ u.1 (Fin.castLE hl i)
    let s : Fin (m - l) → ℕ := fun j ↦ u.1 (Fin.cast (Nat.add_sub_of_le hl) (Fin.natAdd l j))
    have hsum : (∑ i, p i) + ∑ j, s j = n := by
      rw [← sum_concatIndex hl p s, concatIndex_split hl u.1, u.sum_eq]
    ⟨⟨∑ i, p i, by omega⟩,
      ⟨p, mem_modeSpace.mpr rfl⟩,
      ⟨s, mem_modeSpace.mpr (by dsimp only; omega)⟩⟩
  left_inv x := by
    rcases x with ⟨⟨r, hr⟩, ⟨p, hp⟩, ⟨s, hs⟩⟩
    have hsum_p : ∑ i, concatIndex hl p s (Fin.castLE hl i) = r := by
      simp [mem_modeSpace.mp hp]
    apply Sigma.ext (Fin.ext hsum_p)
    have hp_eq : (fun i ↦ concatIndex hl p s (Fin.castLE hl i)) = p := by
      funext i; exact concatIndex_castLE hl p s i
    have hs_eq : (fun j ↦ concatIndex hl p s (Fin.cast (Nat.add_sub_of_le hl) (Fin.natAdd l j))) =
        s := by
      funext j; exact concatIndex_natAdd hl p s j
    cases hsum_p
    apply heq_of_eq
    exact Prod.ext (Subtype.ext hp_eq) (Subtype.ext hs_eq)
  right_inv u := Subtype.ext (concatIndex_split hl u.1)

/-- Inductive normalization of prefix adaptive probabilities: after any `l ≤ k` adaptive
measurements, the total output probabilities sum to `1`. -/
private lemma sum_prefix_totalProb_eq_one {m n k : ℕ} (𝒰 : AdaptiveInterferometer m k)
    (hn : n ≤ m) :
    ∀ (l : ℕ) (hl : l ≤ k),
      ∑ r : Fin (n + 1), ∑ p : FockIndex l r.1, ∑ s : FockIndex (m - l) (n - r.1),
        bosonProb (𝒰.unitaryPrefix l hl p.1)
          ⟨concatIndex (le_trans hl 𝒰.hk) p.1 s.1,
            concatIndex_mem_modeSpace (le_trans hl 𝒰.hk) (Nat.le_of_lt_succ r.2) p.2 s.2⟩
          (standardInputIndex hn) = 1
  | 0, hl => by
    have heq := Equiv.sum_comp (fockSplitEquiv (m := m) (n := n) (l := 0) (Nat.zero_le m))
      (fun u ↦ bosonProb 𝒰.initial u (standardInputIndex hn))
    rw [Fintype.sum_sigma] at heq
    simp_rw [Fintype.sum_prod_type] at heq
    simpa [AdaptiveInterferometer.unitaryPrefix, fockSplitEquiv] using
      heq.trans (sum_bosonProb_eq_one 𝒰.initial_mem_unitary (standardInputIndex hn))
  | l + 1, hl => by
    have hl' : l ≤ k := Nat.le_of_succ_le hl
    have hstep_norm : ∀ (r : Fin (n + 1)) (p : FockIndex (l + 1) r.1),
        ∑ s : FockIndex (m - (l + 1)) (n - r.1),
          bosonProb (𝒰.unitaryPrefix (l + 1) hl p.1)
            ⟨concatIndex (le_trans hl 𝒰.hk) p.1 s.1,
              concatIndex_mem_modeSpace (le_trans hl 𝒰.hk) (Nat.le_of_lt_succ r.2) p.2 s.2⟩
            (standardInputIndex hn) =
        ∑ s : FockIndex (m - (l + 1)) (n - r.1),
          bosonProb (𝒰.unitaryPrefix l hl' (fun i ↦ p.1 i.castSucc))
            ⟨concatIndex (le_trans hl 𝒰.hk) p.1 s.1,
              concatIndex_mem_modeSpace (le_trans hl 𝒰.hk) (Nat.le_of_lt_succ r.2) p.2 s.2⟩
            (standardInputIndex hn) := by
      intro r p
      let W := 𝒰.step ⟨l, hl⟩ p.1
      have hW : W ∈ Matrix.unitaryGroup (Fin (m - (l + 1))) ℂ := 𝒰.step_mem_unitary ⟨l, hl⟩ p.1
      let Uprev := 𝒰.unitaryPrefix l hl' (fun i ↦ p.1 i.castSucc)
      have hentry : ∀ s : FockIndex (m - (l + 1)) (n - r.1),
          fockMatrix (𝒰.unitaryPrefix (l + 1) hl p.1) n
            ⟨concatIndex (le_trans hl 𝒰.hk) p.1 s.1,
              concatIndex_mem_modeSpace (le_trans hl 𝒰.hk) (Nat.le_of_lt_succ r.2) p.2 s.2⟩
            (standardInputIndex hn) =
          ∑ s' : FockIndex (m - (l + 1)) (n - r.1),
            fockMatrix W (n - r.1) s s' *
              fockMatrix Uprev n
                ⟨concatIndex (le_trans hl 𝒰.hk) p.1 s'.1,
                  concatIndex_mem_modeSpace (le_trans hl 𝒰.hk) (Nat.le_of_lt_succ r.2) p.2 s'.2⟩
                (standardInputIndex hn) := by
        intro s
        change fockMatrix (blockIdMatrix (le_trans hl 𝒰.hk) W * Uprev) n _ _ = _
        rw [fockMatrix_mul, Matrix.mul_apply]
        rw [← Equiv.sum_comp (fockSplitEquiv (m := m) (n := n) (l := l + 1) (le_trans hl 𝒰.hk))]
        rw [Fintype.sum_sigma, Finset.sum_eq_single r]
        · rw [Fintype.sum_prod_type, Finset.sum_eq_single p]
          · refine Finset.sum_congr rfl fun s' _ ↦ ?_
            simp only [fockSplitEquiv, Equiv.coe_fn_mk]
            rw [fockMatrix_blockIdMatrix (le_trans hl 𝒰.hk)
              (Nat.le_of_lt_succ r.2) (Nat.le_of_lt_succ r.2) W p s p s']
            simp
          · intro p' _ hp'
            rw [Finset.sum_eq_zero]
            intro s' _
            simp only [fockSplitEquiv, Equiv.coe_fn_mk]
            rw [fockMatrix_blockIdMatrix (le_trans hl 𝒰.hk)
              (Nat.le_of_lt_succ r.2) (Nat.le_of_lt_succ r.2) W p s p' s']
            have hne : p.1 ≠ p'.1 := fun h ↦ hp' (Subtype.ext h.symm)
            simp [hne]
          · intro hp_abs; exact absurd (Finset.mem_univ p) hp_abs
        · intro r' _ hr'
          rw [Fintype.sum_prod_type, Finset.sum_eq_zero]
          intro p' _
          rw [Finset.sum_eq_zero]
          intro s' _
          simp only [fockSplitEquiv, Equiv.coe_fn_mk]
          rw [fockMatrix_blockIdMatrix (le_trans hl 𝒰.hk)
            (Nat.le_of_lt_succ r.2) (Nat.le_of_lt_succ r'.2) W p s p' s']
          have hne : r.1 ≠ r'.1 := fun h ↦ hr' (Fin.ext h.symm)
          simp [hne]
        · intro hr_abs; exact absurd (Finset.mem_univ r) hr_abs
      let v : FockIndex (m - (l + 1)) (n - r.1) → ℂ := fun s' ↦
        fockMatrix Uprev n
          ⟨concatIndex (le_trans hl 𝒰.hk) p.1 s'.1,
            concatIndex_mem_modeSpace (le_trans hl 𝒰.hk) (Nat.le_of_lt_succ r.2) p.2 s'.2⟩
          (standardInputIndex hn)
      let M := fockMatrix W (n - r.1)
      have hM : Mᴴ * M = 1 := by
        simpa [Matrix.star_eq_conjTranspose] using
          Matrix.mem_unitaryGroup_iff'.mp (fockMatrix_mem_unitaryGroup hW (n - r.1))
      have hnorm : ∑ s : FockIndex (m - (l + 1)) (n - r.1), ‖(M *ᵥ v) s‖ ^ 2 =
          ∑ s' : FockIndex (m - (l + 1)) (n - r.1), ‖v s'‖ ^ 2 := by
        have hdot : (star (M *ᵥ v) ⬝ᵥ (M *ᵥ v)) = star v ⬝ᵥ v := by
          rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hM,
            Matrix.vecMul_one]
        have hre := congrArg Complex.re hdot
        simp only [dotProduct, Pi.star_apply, Complex.re_sum] at hre
        have hterm : ∀ w : FockIndex (m - (l + 1)) (n - r.1) → ℂ, ∀ x,
            (star (w x) * w x).re = ‖w x‖ ^ 2 := fun w x ↦ by
          rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
        simp_rw [hterm] at hre
        exact hre
      have hlhs : ∑ s : FockIndex (m - (l + 1)) (n - r.1),
          bosonProb (𝒰.unitaryPrefix (l + 1) hl p.1)
            ⟨concatIndex (le_trans hl 𝒰.hk) p.1 s.1,
              concatIndex_mem_modeSpace (le_trans hl 𝒰.hk) (Nat.le_of_lt_succ r.2) p.2 s.2⟩
            (standardInputIndex hn) =
          ∑ s : FockIndex (m - (l + 1)) (n - r.1), ‖(M *ᵥ v) s‖ ^ 2 := by
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [bosonProb_eq_norm_sq, hentry s]
        rfl
      rw [hlhs, hnorm]
      refine Finset.sum_congr rfl fun s' _ ↦ ?_
      rw [bosonProb_eq_norm_sq]
    simp_rw [hstep_norm]
    let stepEquiv :
        (Σ r : Fin (n + 1), FockIndex (l + 1) r.1 × FockIndex (m - (l + 1)) (n - r.1)) ≃
        (Σ r' : Fin (n + 1), FockIndex l r'.1 × FockIndex (m - l) (n - r'.1)) :=
      (fockSplitEquiv (le_trans hl 𝒰.hk)).trans (fockSplitEquiv (le_trans hl' 𝒰.hk)).symm
    have hstep_pres : ∀ x,
        (stepEquiv x).2.1.1 = (fun i : Fin l ↦ x.2.1.1 i.castSucc) := by
      intro x
      funext i
      change concatIndex (le_trans hl 𝒰.hk) x.2.1.1 x.2.2.1
          (Fin.castLE (le_trans hl' 𝒰.hk) i) = x.2.1.1 i.castSucc
      have hcast : Fin.castLE (le_trans hl' 𝒰.hk) i =
          Fin.castLE (le_trans hl 𝒰.hk) i.castSucc := by ext; rfl
      rw [hcast, concatIndex_castLE]
    have hsum_eq :
        ∑ x : (Σ r : Fin (n + 1), FockIndex (l + 1) r.1 × FockIndex (m - (l + 1)) (n - r.1)),
          bosonProb (𝒰.unitaryPrefix l hl' (fun i ↦ x.2.1.1 i.castSucc))
            (fockSplitEquiv (le_trans hl 𝒰.hk) x) (standardInputIndex hn) =
        ∑ y : (Σ r' : Fin (n + 1), FockIndex l r'.1 × FockIndex (m - l) (n - r'.1)),
          bosonProb (𝒰.unitaryPrefix l hl' y.2.1.1)
            (fockSplitEquiv (le_trans hl' 𝒰.hk) y) (standardInputIndex hn) := by
      rw [← Equiv.sum_comp stepEquiv]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [hstep_pres x]
      have hidx : fockSplitEquiv (le_trans hl' 𝒰.hk) (stepEquiv x) =
          fockSplitEquiv (le_trans hl 𝒰.hk) x := by
        simp [stepEquiv]
      rw [hidx]
    have hIH := sum_prefix_totalProb_eq_one 𝒰 hn l hl'
    rw [Fintype.sum_sigma] at hsum_eq
    simp_rw [Fintype.sum_prod_type] at hsum_eq
    rw [Fintype.sum_sigma] at hsum_eq
    simp_rw [Fintype.sum_prod_type] at hsum_eq
    simpa [fockSplitEquiv] using hsum_eq.trans hIH

/-- Total adaptive output probabilities sum to `1` over all `(r, p, s)`. -/
theorem sum_totalProb_eq_one {m n k : ℕ} (𝒰 : AdaptiveInterferometer m k) (hn : n ≤ m) :
    ∑ r : Fin (n + 1), ∑ p : FockIndex k r.1, ∑ s : FockIndex (m - k) (n - r.1),
      totalProb 𝒰 hn (Nat.le_of_lt_succ r.2) p s = 1 :=
  sum_prefix_totalProb_eq_one 𝒰 hn k le_rfl

/-- Marginal final output probabilities `Pr^{final}_{m, n}[s]` sum to `1`. -/
theorem sum_finalProb_eq_one {m n k : ℕ} (𝒰 : AdaptiveInterferometer m k) (hn : n ≤ m) :
    ∑ r : Fin (n + 1), ∑ s : FockIndex (m - k) (n - r.1),
      finalProb 𝒰 hn (Nat.le_of_lt_succ r.2) s = 1 := by
  have h := sum_totalProb_eq_one 𝒰 hn
  rw [← h]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  unfold finalProb
  rw [Finset.sum_comm]

/-! ### Unnormalized output state `|ψ_p⟩`, partial trace Eq. `outputALO`, and Eq. `overlapALO` -/

/-- Unnormalized output state `|ψ_p⟩ ∈ FockSpace (m - k) (n - r)` of an `m`-mode interferometer
`U` conditioned on adaptive measurement outcome `p ∈ Φ_{k, r}` (`main.tex:819`):
`|ψ_p⟩ = ∑_{s ∈ Φ_{m-k, n-r}} (Per(U_{(p, s), t}) / √(p! s!)) |s⟩`. -/
noncomputable def outputState {m n k r : ℕ} (U : Matrix (Fin m) (Fin m) ℂ)
    (hn : n ≤ m) (hk : k ≤ m) (hr : r ≤ n) (p : FockIndex k r) :
    FockSpace (m - k) (n - r) :=
  (WithLp.equiv 2 (FockIndex (m - k) (n - r) → ℂ)).symm fun s ↦
    fockMatrix U n
      ⟨concatIndex hk p.1 s.1, concatIndex_mem_modeSpace hk hr p.2 s.2⟩
      (standardInputIndex hn)

/-- Entrywise formula for `outputState` matching `main.tex:819`. -/
theorem outputState_apply {m n k r : ℕ} (U : Matrix (Fin m) (Fin m) ℂ)
    (hn : n ≤ m) (hk : k ≤ m) (hr : r ≤ n) (p : FockIndex k r) (s : FockIndex (m - k) (n - r)) :
    (outputState U hn hk hr p).ofLp s =
      (repeatSquare U (concatIndex hk p.1 s.1) (standardInput m n)
        (mem_modeSpace.mp (concatIndex_mem_modeSpace hk hr p.2 s.2))
        (sum_standardInput hn)).permanent /
        ((Real.sqrt (multiFact p.1) : ℂ) * (Real.sqrt (multiFact s.1) : ℂ)) := by
  change fockMatrix U n _ _ = _
  rw [fockMatrix_apply, multiFact_concatIndex]
  have hst : (standardInputIndex hn).1 = standardInput m n := standardInputIndex_val hn
  have hcongr : ∀ {t₁ t₂ : Fin m → ℕ} (ht : t₁ = t₂) (h1 : ∑ i, t₁ i = n) (h2 : ∑ i, t₂ i = n),
      repeatSquare U (concatIndex hk p.1 s.1) t₁
        (mem_modeSpace.mp (concatIndex_mem_modeSpace hk hr p.2 s.2)) h1 =
      repeatSquare U (concatIndex hk p.1 s.1) t₂
        (mem_modeSpace.mp (concatIndex_mem_modeSpace hk hr p.2 s.2)) h2 := by
    rintro t₁ _ rfl _ _; rfl
  rw [hcongr hst _ (sum_standardInput hn), hst, multiFact_standardInput]
  have hmul : (Real.sqrt ((multiFact p.1 * multiFact s.1 : ℕ) : ℝ) : ℂ) =
      (Real.sqrt (multiFact p.1) : ℂ) * (Real.sqrt (multiFact s.1) : ℂ) := by
    norm_cast
    rw [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _)]
  rw [hmul]
  simp

/-- Squared norm of `|ψ_p⟩` equals `Pr^{adap}_{m, n}[p]` (`main.tex:822`). -/
theorem norm_outputState_sq_eq_adapProb {m n k r : ℕ} (𝒰 : AdaptiveInterferometer m k)
    (hn : n ≤ m) (hr : r ≤ n) (p : FockIndex k r) :
    ‖outputState (𝒰.unitaryAt p.1) hn 𝒰.hk hr p‖ ^ 2 = adapProb 𝒰 hn hr p := by
  rw [EuclideanSpace.norm_sq_eq]
  unfold adapProb totalProb
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [bosonProb_eq_norm_sq]
  rfl

/-- Total Fock basis of at most `n` photons in `d` modes, used for bipartite partial-trace
embeddings. -/
abbrev BoundedFock (d n : ℕ) : Type :=
  Σ r : Fin (n + 1), FockIndex d r.1

/-- Embedding of the `n`-photon evolved state `Û |t⟩` into the bipartite Fock space
`BoundedFock k n × BoundedFock (m - k) n`. -/
noncomputable def bipartiteEvolvedState {m n k : ℕ} (U : Matrix (Fin m) (Fin m) ℂ)
    (hn : n ≤ m) (hk : k ≤ m) :
    EuclideanSpace ℂ (BoundedFock k n × BoundedFock (m - k) n) :=
  (WithLp.equiv 2 _).symm fun ps ↦
    if h : ps.1.1.1 + ps.2.1.1 = n then
      fockMatrix U n
        ⟨concatIndex hk ps.1.2.1 ps.2.2.1,
          by
            rw [mem_modeSpace, sum_concatIndex, ps.1.2.sum_eq, ps.2.2.sum_eq, h]⟩
        (standardInputIndex hn)
    else 0

/-- Embedding of a fixed-sector state `ψ ∈ FockSpace (m - k) (n - r)` into
`EuclideanSpace ℂ (BoundedFock (m - k) n)`. -/
noncomputable def embedSectorState {m n k r : ℕ}
    (ψ : FockSpace (m - k) (n - r)) :
    EuclideanSpace ℂ (BoundedFock (m - k) n) :=
  (WithLp.equiv 2 _).symm fun q ↦
    if h : q.1.1 = n - r then
      ψ.ofLp ⟨q.2.1, h ▸ q.2.2⟩
    else 0

/-- Inner product of embedded sector states equals the sector inner product when `r₁ = r₂`,
and vanishes when `r₁ ≠ r₂` (`main.tex:438`). -/
theorem inner_embedSectorState {m n k r₁ r₂ : ℕ} (hr₁ : r₁ ≤ n) (hr₂ : r₂ ≤ n)
    (φ : FockSpace (m - k) (n - r₁)) (ψ : FockSpace (m - k) (n - r₂)) :
    inner ℂ (embedSectorState φ) (embedSectorState ψ) =
      if h : r₁ = r₂ then inner ℂ φ (h ▸ ψ) else 0 := by
  rw [PiLp.inner_apply, Fintype.sum_sigma]
  split_ifs with h
  · subst h
    rw [Finset.sum_eq_single (⟨n - r₁, by omega⟩ : Fin (n + 1))]
    · rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      simp [embedSectorState]
    · intro q _ hq
      rw [Finset.sum_eq_zero]
      intro s _
      have hne : q.1 ≠ n - r₁ := fun heq ↦ hq (Fin.ext heq)
      simp [embedSectorState, hne]
    · intro habs; exact absurd (Finset.mem_univ _) habs
  · refine Finset.sum_eq_zero fun q _ ↦ Finset.sum_eq_zero fun s _ ↦ ?_
    by_cases h1 : q.1 = n - r₁
    · have h2 : ¬ (n - r₁ = n - r₂) := by omega
      simp only [embedSectorState, WithLp.equiv_symm_apply, h1, h2, ↓reduceDIte, inner_zero_right]
    · simp only [embedSectorState, WithLp.equiv_symm_apply, h1, ↓reduceDIte, inner_zero_left]

/-- Eq. `outputALO` (`main.tex:392`): tracing out the first `k` modes after projecting onto
`|p⟩⟨p| ⊗ 1_{m-k}` yields the pure (unnormalized) density matrix `|ψ_p⟩⟨ψ_p|`. -/
theorem partialTraceLeft_outputALO {m n k r : ℕ} (U : Matrix (Fin m) (Fin m) ℂ)
    (hn : n ≤ m) (hk : k ≤ m) (hr : r ≤ n) (p : FockIndex k r) :
    Cslib.Quantum.partialTraceLeft
      (((Cslib.Quantum.pureState (Cslib.Quantum.ket (⟨⟨r, Nat.lt_succ_of_le hr⟩, p⟩ :
          BoundedFock k n))) ⊗ₖ
        (1 : Matrix (BoundedFock (m - k) n) (BoundedFock (m - k) n) ℂ)) *
        Cslib.Quantum.pureState (bipartiteEvolvedState U hn hk)) =
      Cslib.Quantum.pureState (embedSectorState (outputState U hn hk hr p)) := by
  let pB : BoundedFock k n := ⟨⟨r, Nat.lt_succ_of_le hr⟩, p⟩
  ext q₁ q₂
  rw [Cslib.Quantum.partialTraceLeft_apply, Cslib.Quantum.pureState_apply]
  simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Cslib.Quantum.pureState_apply,
    Cslib.Quantum.ket_apply, Matrix.one_apply]
  change ∑ x : BoundedFock k n, ∑ y : BoundedFock k n × BoundedFock (m - k) n,
      (((if x = pB then (1 : ℂ) else 0) * star (if y.1 = pB then 1 else 0)) *
        (if q₁ = y.2 then 1 else 0)) *
      ((bipartiteEvolvedState U hn hk).ofLp y *
        star ((bipartiteEvolvedState U hn hk).ofLp (x, q₂))) = _
  rw [Finset.sum_eq_single pB]
  · rw [Finset.sum_eq_single (pB, q₁)]
    · simp only [↓reduceIte, mul_one, star_one, one_mul]
      by_cases h1 : q₁.1.1 = n - r <;> by_cases h2 : q₂.1.1 = n - r
      · have hs : pB.1.1 + (n - r) = n := by dsimp [pB]; omega
        simp only [bipartiteEvolvedState, embedSectorState, outputState, h1, h2, hs,
          ↓reduceDIte, WithLp.equiv_symm_apply]
        rfl
      · have hs2 : ¬ (pB.1.1 + q₂.1.1 = n) := by dsimp [pB]; omega
        simp [bipartiteEvolvedState, embedSectorState, hs2, h2]
      · have hs1 : ¬ (pB.1.1 + q₁.1.1 = n) := by dsimp [pB]; omega
        simp [bipartiteEvolvedState, embedSectorState, hs1, h1]
      · have hs1 : ¬ (pB.1.1 + q₁.1.1 = n) := by dsimp [pB]; omega
        simp [bipartiteEvolvedState, embedSectorState, hs1, h1]
    · intro x _ hx
      by_cases hx1 : x.1 = pB
      · have hx2 : q₁ ≠ x.2 := fun h ↦ hx (Prod.ext hx1 h.symm)
        simp [hx2]
      · simp [hx1]
    · intro habs; exact absurd (Finset.mem_univ _) habs
  · intro x _ hx
    rw [Finset.sum_eq_zero]
    intro y _
    simp [hx]
  · intro habs; exact absurd (Finset.mem_univ _) habs

/-- Trace of a product of two pure-state matrices equals the squared overlap. -/
private lemma trace_pureState_mul_pureState {ι : Type*} [Fintype ι]
    (φ ψ : EuclideanSpace ℂ ι) :
    (Cslib.Quantum.pureState φ * Cslib.Quantum.pureState ψ).trace =
      ((‖inner ℂ φ ψ‖ ^ 2 : ℝ) : ℂ) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Cslib.Quantum.pureState_apply]
  have hfactor : ∑ i, ∑ j, φ.ofLp i * star (φ.ofLp j) * (ψ.ofLp j * star (ψ.ofLp i)) =
      (∑ j, star (φ.ofLp j) * ψ.ofLp j) * (∑ i, star (ψ.ofLp i) * φ.ofLp i) := by
    rw [Finset.sum_mul, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hfactor]
  have hinner : ∑ j, star (φ.ofLp j) * ψ.ofLp j = inner ℂ φ ψ := by
    rw [PiLp.inner_apply]; simp [mul_comm]
  have hinner' : ∑ i, star (ψ.ofLp i) * φ.ofLp i = star (inner ℂ φ ψ) := by
    rw [← inner_conj_symm, PiLp.inner_apply]; simp [mul_comm]
  rw [hinner, hinner', Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- Eq. `overlapALO` (`main.tex:429-435`): exact four-step trace identity for the unnormalized
post-measurement state `|ψ_p⟩` and any state `ψ` on the remaining `m - k` modes. -/
theorem overlapALO_chain {m n k r : ℕ} (U : Matrix (Fin m) (Fin m) ℂ)
    (hn : n ≤ m) (hk : k ≤ m) (hr : r ≤ n) (p : FockIndex k r)
    (ψ : EuclideanSpace ℂ (BoundedFock (m - k) n)) :
    let pB : BoundedFock k n := ⟨⟨r, Nat.lt_succ_of_le hr⟩, p⟩
    let ρ := Cslib.Quantum.pureState (bipartiteEvolvedState U hn hk)
    let P_p := Cslib.Quantum.pureState (Cslib.Quantum.ket pB)
    let ρ_ψ := Cslib.Quantum.pureState ψ
    ((‖inner ℂ (embedSectorState (outputState U hn hk hr p)) ψ‖ ^ 2 : ℝ) : ℂ) =
      (Cslib.Quantum.partialTraceLeft ((P_p ⊗ₖ 1) * ρ) * ρ_ψ).trace ∧
    (Cslib.Quantum.partialTraceLeft ((P_p ⊗ₖ 1) * ρ) * ρ_ψ).trace =
      (((P_p ⊗ₖ 1) * ρ) * (1 ⊗ₖ ρ_ψ)).trace ∧
    (((P_p ⊗ₖ 1) * ρ) * (1 ⊗ₖ ρ_ψ)).trace =
      (ρ * (P_p ⊗ₖ ρ_ψ)).trace ∧
    (ρ * (P_p ⊗ₖ ρ_ψ)).trace =
      ((‖inner ℂ (bipartiteEvolvedState U hn hk)
          (Cslib.Quantum.prodState (Cslib.Quantum.ket pB) ψ)‖ ^ 2 : ℝ) : ℂ) := by
  intro pB ρ P_p ρ_ψ
  have h1 : ((‖inner ℂ (embedSectorState (outputState U hn hk hr p)) ψ‖ ^ 2 : ℝ) : ℂ) =
      (Cslib.Quantum.partialTraceLeft ((P_p ⊗ₖ 1) * ρ) * ρ_ψ).trace := by
    rw [partialTraceLeft_outputALO, trace_pureState_mul_pureState]
  have h2 : (Cslib.Quantum.partialTraceLeft ((P_p ⊗ₖ 1) * ρ) * ρ_ψ).trace =
      (((P_p ⊗ₖ 1) * ρ) * (1 ⊗ₖ ρ_ψ)).trace := by
    let A := (P_p ⊗ₖ (1 : Matrix (BoundedFock (m - k) n) (BoundedFock (m - k) n) ℂ)) * ρ
    change (Cslib.Quantum.partialTraceLeft A * ρ_ψ).trace = (A * (1 ⊗ₖ ρ_ψ)).trace
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Cslib.Quantum.partialTraceLeft_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
      Fintype.sum_prod_type]
    have hstep : ∀ q₁ : BoundedFock (m - k) n,
        ∑ q₂ : BoundedFock (m - k) n, (∑ i : BoundedFock k n, A (i, q₁) (i, q₂)) * ρ_ψ q₂ q₁ =
        ∑ i : BoundedFock k n, ∑ q₂ : BoundedFock (m - k) n, A (i, q₁) (i, q₂) * ρ_ψ q₂ q₁ := by
      intro q₁
      simp_rw [Finset.sum_mul]
      exact Finset.sum_comm
    simp_rw [hstep]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun q₁ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q₂ _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · simp
    · intro i' _ hi'; simp [hi']
    · intro habs; exact absurd (Finset.mem_univ i) habs
  have h3 : (((P_p ⊗ₖ 1) * ρ) * (1 ⊗ₖ ρ_ψ)).trace = (ρ * (P_p ⊗ₖ ρ_ψ)).trace := by
    rw [Matrix.trace_mul_cycle, Matrix.mul_assoc]
    have hprod : (1 ⊗ₖ ρ_ψ) * (P_p ⊗ₖ 1) = P_p ⊗ₖ ρ_ψ := by
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
    rw [← Matrix.mul_assoc (1 ⊗ₖ ρ_ψ), hprod, Matrix.trace_mul_comm]
  have h4 : (ρ * (P_p ⊗ₖ ρ_ψ)).trace =
      ((‖inner ℂ (bipartiteEvolvedState U hn hk)
          (Cslib.Quantum.prodState (Cslib.Quantum.ket pB) ψ)‖ ^ 2 : ℝ) : ℂ) := by
    have hkr : P_p ⊗ₖ ρ_ψ =
        Cslib.Quantum.pureState (Cslib.Quantum.prodState (Cslib.Quantum.ket pB) ψ) := by
      ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
      simp only [P_p, ρ_ψ, Matrix.kroneckerMap_apply, Cslib.Quantum.pureState_apply,
        Cslib.Quantum.prodState_apply, star_mul']
      ring
    rw [hkr, trace_pureState_mul_pureState]
  exact ⟨h1, h2, h3, h4⟩

/-- Normalized version of Eq. `overlapALO` (`main.tex:429-435`): for the unit-norm physical
post-measurement state `φ_norm = (√Pr^{adap}[p])⁻¹ • |ψ_p⟩`, the circuit projection probability
`Tr[(|t⟩⟨t|) U^{p†} (|p⟩⟨p| ⊗ |ψ⟩⟨ψ|) U^p]` equals `Pr^{adap}[p] * |⟨φ_norm | ψ⟩|^2`. -/
theorem overlapALO_normalized {m n k r : ℕ} (𝒰 : AdaptiveInterferometer m k)
    (hn : n ≤ m) (hr : r ≤ n) (p : FockIndex k r)
    (hpos : 0 < adapProb 𝒰 hn hr p)
    (ψ : EuclideanSpace ℂ (BoundedFock (m - k) n)) :
    let U := 𝒰.unitaryAt p.1
    let pB : BoundedFock k n := ⟨⟨r, Nat.lt_succ_of_le hr⟩, p⟩
    let φ_norm : EuclideanSpace ℂ (BoundedFock (m - k) n) :=
      ((Real.sqrt (adapProb 𝒰 hn hr p))⁻¹ : ℂ) •
        embedSectorState (outputState U hn 𝒰.hk hr p)
    ‖φ_norm‖ = 1 ∧
      ((adapProb 𝒰 hn hr p * ‖inner ℂ φ_norm ψ‖ ^ 2 : ℝ) : ℂ) =
        (Cslib.Quantum.pureState (bipartiteEvolvedState U hn 𝒰.hk) *
          (Cslib.Quantum.pureState (Cslib.Quantum.ket pB) ⊗ₖ
            Cslib.Quantum.pureState ψ)).trace := by
  intro U pB φ_norm
  have hnorm_emb : ‖embedSectorState (outputState U hn 𝒰.hk hr p)‖ ^ 2 = adapProb 𝒰 hn hr p := by
    have hin := inner_embedSectorState hr hr (outputState U hn 𝒰.hk hr p)
      (outputState U hn 𝒰.hk hr p)
    simp only [↓reduceDIte] at hin
    have hre := congrArg RCLike.re hin
    rw [inner_self_eq_norm_sq, inner_self_eq_norm_sq] at hre
    exact hre.trans (norm_outputState_sq_eq_adapProb 𝒰 hn hr p)
  have hnorm_emb' : ‖embedSectorState (outputState U hn 𝒰.hk hr p)‖ =
      Real.sqrt (adapProb 𝒰 hn hr p) := by
    rw [← Real.sqrt_sq (norm_nonneg _), hnorm_emb]
  have hsqrt_pos : 0 < Real.sqrt (adapProb 𝒰 hn hr p) := Real.sqrt_pos.mpr hpos
  have hunit : ‖φ_norm‖ = 1 := by
    dsimp [φ_norm]
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hsqrt_pos.le, hnorm_emb',
      inv_mul_cancel₀ hsqrt_pos.ne']
  refine ⟨hunit, ?_⟩
  have hchain := overlapALO_chain U hn 𝒰.hk hr p ψ
  have htr : ((‖inner ℂ (embedSectorState (outputState U hn 𝒰.hk hr p)) ψ‖ ^ 2 : ℝ) : ℂ) =
      (Cslib.Quantum.pureState (bipartiteEvolvedState U hn 𝒰.hk) *
        (Cslib.Quantum.pureState (Cslib.Quantum.ket pB) ⊗ₖ
          Cslib.Quantum.pureState ψ)).trace :=
    hchain.1.trans (hchain.2.1.trans hchain.2.2.1)
  rw [← htr]
  congr 1
  dsimp [φ_norm]
  rw [inner_smul_left, norm_mul, Complex.norm_conj, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg hsqrt_pos.le, mul_pow, inv_pow, Real.sq_sqrt hpos.le]
  field_simp [hpos.ne']

/-- Counterexample witnessing the normalization factor in Eq. `overlapALO` (`main.tex:429-435`):
for the 2-mode, 1-photon, 1-adaptive-measurement 50:50 beam splitter
`U_0 = (1 / √2) [[1, 1], [1, -1]]` and outcome `p = (0)`, the normalized physical post-measurement
state `φ_norm` satisfies `‖φ_norm‖ = 1` and self-overlap `|⟨φ_norm | φ_norm⟩|^2 = 1`, whereas the
unnormalized trace on the RHS of Eq. `overlapALO` equals `1 / 2 ≠ 1`. -/
theorem counterexample_overlapALO_normalized :
    ∃ (𝒰 : AdaptiveInterferometer 2 1) (p : FockIndex 1 0)
      (φ_norm : EuclideanSpace ℂ (BoundedFock (2 - 1) 1)),
      ‖φ_norm‖ = 1 ∧
      ‖inner ℂ φ_norm φ_norm‖ ^ 2 = 1 ∧
      (Cslib.Quantum.pureState (bipartiteEvolvedState (𝒰.unitaryAt p.1) (by omega) 𝒰.hk) *
        (Cslib.Quantum.pureState (Cslib.Quantum.ket (⟨⟨0, by omega⟩, p⟩ : BoundedFock 1 1)) ⊗ₖ
          Cslib.Quantum.pureState φ_norm)).trace = (1 / 2 : ℂ) ∧
      (1 / 2 : ℂ) ≠ ((‖inner ℂ φ_norm φ_norm‖ ^ 2 : ℝ) : ℂ) := by
  let s2 : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
  let U0 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦
    if i = 1 ∧ j = 1 then -s2 else s2
  have hs2_sq : s2 * s2 = (1 / 2 : ℂ) := by
    dsimp [s2]
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hstar_s2 : (starRingEnd ℂ) s2 = s2 := by
    dsimp [s2]
    rw [map_inv₀, Complex.conj_ofReal]
  have hU0 : U0 ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [U0, Matrix.mul_apply, Fin.sum_univ_two, hstar_s2] <;>
      linear_combination (2 : ℂ) * hs2_sq
  let 𝒰 : AdaptiveInterferometer 2 1 :=
    { hk := by decide
      initial := U0
      initial_mem_unitary := hU0
      step := fun _ _ ↦ 1
      step_mem_unitary := fun _ _ ↦ Submonoid.one_mem _ }
  let p : FockIndex 1 0 := ⟨0, mem_modeSpace.mpr (by simp)⟩
  let s1 : FockIndex (2 - 1) (1 - 0) := ⟨fun _ ↦ 1, mem_modeSpace.mpr (by simp)⟩
  have hUp : 𝒰.unitaryAt p.1 = U0 := by
    change blockIdMatrix (m := 2) (j := 1) (by decide) (1 : Matrix (Fin 1) (Fin 1) ℂ) * U0 = U0
    rw [blockIdMatrix_one, Matrix.one_mul]
  have hadap : adapProb 𝒰 (n := 1) (by decide) (by decide) p = 1 / 2 := by
    unfold adapProb
    have huniv : (Finset.univ : Finset (FockIndex (2 - 1) (1 - 0))) = {s1} := by
      ext x
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      apply Subtype.ext
      funext i
      fin_cases i
      have hsum := x.sum_eq
      simpa [s1] using hsum
    rw [huniv, Finset.sum_singleton, totalProb_eq, hUp]
    have hper : (repeatSquare U0 (concatIndex 𝒰.hk p.1 s1.1) (standardInput 2 1)
        (mem_modeSpace.mp (concatIndex_mem_modeSpace 𝒰.hk (by decide) p.2 s1.2))
        (sum_standardInput (by decide))).permanent = s2 := by
      rw [Matrix.permanent_unique, repeatSquare_apply]
      have hrow : repeatIdx (concatIndex 𝒰.hk p.1 s1.1)
          (Fin.cast (mem_modeSpace.mp (concatIndex_mem_modeSpace 𝒰.hk (by decide) p.2 s1.2)).symm
            (0 : Fin 1)) = (1 : Fin 2) := by
        have hcnt := card_filter_repeatIdx_cast_eq (concatIndex 𝒰.hk p.1 s1.1)
          (mem_modeSpace.mp (concatIndex_mem_modeSpace 𝒰.hk (by decide) p.2 s1.2)) 1
        have hval : concatIndex 𝒰.hk p.1 s1.1 1 = 1 := by
          have : (1 : Fin 2) = Fin.cast (Nat.add_sub_of_le 𝒰.hk) (Fin.natAdd 1 0) := by ext; rfl
          rw [this, concatIndex_natAdd]
        rw [hval] at hcnt
        have hpos_card : 0 < (Finset.univ.filter fun x : Fin 1 ↦
            repeatIdx (concatIndex 𝒰.hk p.1 s1.1)
              (Fin.cast (mem_modeSpace.mp
                (concatIndex_mem_modeSpace 𝒰.hk (by decide) p.2 s1.2)).symm x) = 1).card := by
          rw [hcnt]; norm_num
        obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos_card
        fin_cases x
        exact (Finset.mem_filter.mp hx).2
      have hcol : repeatIdx (standardInput 2 1)
          (Fin.cast (sum_standardInput (m := 2) (n := 1) (by decide)).symm (0 : Fin 1)) =
          (0 : Fin 2) := by
        have hcnt := card_filter_repeatIdx_cast_eq (standardInput 2 1)
          (sum_standardInput (m := 2) (n := 1) (by decide)) 0
        have hval : standardInput 2 1 0 = 1 := by simp [standardInput_apply]
        rw [hval] at hcnt
        have hpos_card : 0 < (Finset.univ.filter fun x : Fin 1 ↦
            repeatIdx (standardInput 2 1)
              (Fin.cast (sum_standardInput (m := 2) (n := 1) (by decide)).symm x) = 0).card := by
          rw [hcnt]; norm_num
        obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos_card
        fin_cases x
        exact (Finset.mem_filter.mp hx).2
      change U0 (repeatIdx (concatIndex 𝒰.hk p.1 s1.1) (Fin.cast _ (0 : Fin 1)))
        (repeatIdx (standardInput 2 1) (Fin.cast _ (0 : Fin 1))) = s2
      rw [hrow, hcol]
      simp [U0]
    rw [hper]
    have hnorm : ‖s2‖ ^ 2 = (1 / 2 : ℝ) := by
      dsimp [s2]
      rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
        Real.sq_sqrt (by norm_num)]
      norm_num
    rw [hnorm]
    have hp1 : multiFact p.1 = 1 := multiFact_zero 1
    have hs1 : multiFact s1.1 = 1 := multiFact_one 1
    rw [hp1, hs1]
    norm_num
  have hpos : 0 < adapProb 𝒰 (n := 1) (by decide) (by decide) p := by rw [hadap]; norm_num
  let φ_norm : EuclideanSpace ℂ (BoundedFock (2 - 1) 1) :=
    ((Real.sqrt (adapProb 𝒰 (n := 1) (by decide) (by decide) p))⁻¹ : ℂ) •
      embedSectorState (outputState (𝒰.unitaryAt p.1) (by decide) 𝒰.hk (by decide) p)
  have hmain := overlapALO_normalized 𝒰 (n := 1) (by decide) (by decide) p hpos φ_norm
  refine ⟨𝒰, p, φ_norm, hmain.1, ?_, ?_, ?_⟩
  · rw [inner_self_eq_norm_sq_to_K, hmain.1]; norm_num
  · rw [← hmain.2]
    change ((adapProb 𝒰 (n := 1) (by decide) (by decide) p *
        ‖inner ℂ φ_norm φ_norm‖ ^ 2 : ℝ) : ℂ) = 1 / 2
    rw [inner_self_eq_norm_sq_to_K, hmain.1, hadap]
    norm_num
  · rw [inner_self_eq_norm_sq_to_K, hmain.1]
    norm_num

end Papers.arxiv_2102_04579

end
