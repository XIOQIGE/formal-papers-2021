module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Braverman, Viska Wei, Samson Zhou,
   "Symmetric Norm Estimation and Regression on Sliding Windows", arXiv:2109.01635,
   https://arxiv.org/abs/2109.01635. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Primitives.PRG.Nisan.Bits
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Papers.arxiv_2109_01635.Defs
public import Papers.arxiv_2109_01635.SphereConcentration
public import Papers.arxiv_2109_01635.HeavyHitters
public import Papers.arxiv_2109_01635.HeavyHittersSpace
public import Papers.arxiv_2109_01635.SymmetricNisan
public import Papers.arxiv_2109_01635.SymmetricEstimate
import CslibFrontier.Foundations.Data.Finset.Density
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Universal Sliding-Window Symmetric Norm Parameters and Definitions (`arXiv:2109.01635`)

Formalizes **Theorem `thm:sym:universal`** (`main.tex:282-285`) and **Theorem `thm:sym:norm`**
(`main.tex:255-258`) of Braverman–Wei–Zhou (`arXiv:2109.01635`):

- `Papers.arxiv_2109_01635.mmc_le_dim`: every symmetric norm on `ℝⁿ` satisfies `mmc ℓ ≤ n`.
- `Papers.arxiv_2109_01635.universalSymNormAlg`, `universalSymNorm`: universal one-pass sliding-
  window sketch combining a random boundary shift, Nisan-PRG subsampling across `L_max + 1`
  dyadic levels and `R` repetitions, and masked Algorithm 2 (`slidingWindowHHAlgMasked`) instances.
- `Papers.arxiv_2109_01635.solves_universalSymNorm`, `spaceLE_universalSymNorm`: **Theorem
  `thm:sym:universal`**, outputting a `(1 + ε)`-approximation to any symmetric norm `ℓ` with
  `mmc ℓ ≤ √S` with failure probability at most `1 / 3` using
  `S * poly(1 / ε, log (m + n))` bits of working state space (and `S * poly(1 / ε, log (m + n))`
  Nisan-PRG seed bits).
- `Papers.arxiv_2109_01635.symNorm`, `solves_symNorm`, `spaceLE_symNorm`: **Theorem
  `thm:sym:norm`**, instantiating `universalSymNorm` at `S = (mmc ℓ) ^ 2` for space
  `(mmc ℓ) ^ 2 * poly(1 / ε, log (m + n))`.
-/

public section

namespace Papers.arxiv_2109_01635

open Cslib Cslib.Crypto.PRG Cslib.Crypto.PRG.Nisan Cslib.Probability Cslib.Streaming Finset
open scoped BigOperators

/-! ### Universal dimension upper bound `mmc ℓ ≤ n` -/

/-- Every symmetric norm `ℓ` on `ℝⁿ` (`n ≥ 1`) satisfies `mmc ℓ ≤ n`: on every `k`-dimensional
restriction `1 ≤ k ≤ n`, Cauchy–Schwarz yields `sphereMax ≤ √k · ℓ(e₀)` while the pigeonhole
principle on `∑ u_j² = 1` yields `sphereMedian ≥ (1 / √k) · ℓ(e₀)`. -/
theorem mmc_le_dim {n : ℕ} (hn : 1 ≤ n) (ℓ : SymmetricNorm n) : mmc ℓ ≤ (n : ℝ) := by
  rw [mmc_le_iff hn ℓ]
  intro k hk1 hkn
  set ℓk : SymmetricNorm k := ℓ.restrict hkn
  let e0 : EuclideanSpace ℝ (Fin k) := EuclideanSpace.single ⟨0, hk1⟩ 1
  have he0_pos : 0 < ℓk e0 := by
    refine ℓk.apply_pos_of_ne_zero fun h0 ↦ ?_
    have hval := congrArg (fun v : EuclideanSpace ℝ (Fin k) ↦ v ⟨0, hk1⟩) h0
    simp [e0] at hval
  have he_norm : ∀ j : Fin k, ℓk (EuclideanSpace.single j (1 : ℝ)) = ℓk e0 := by
    intro j
    let σ : Equiv.Perm (Fin k) := Equiv.swap j ⟨0, hk1⟩
    have hperm : permVec σ e0 = EuclideanSpace.single j (1 : ℝ) := by
      ext i
      simp only [permVec_apply, e0, EuclideanSpace.single, σ]
      by_cases hi : i = j
      · subst hi; simp
      · by_cases hi0 : i = ⟨0, hk1⟩
        · subst hi0; simp [Equiv.swap_apply_right, hi]
        · have hne : Equiv.swap j ⟨0, hk1⟩ i ≠ ⟨0, hk1⟩ := by
            rw [Equiv.swap_apply_of_ne_of_ne hi hi0]; exact hi0
          simp [hi, hne]
    rw [← hperm, ℓk.map_perm']
  have hmax_le : sphereMax ℓk ≤ Real.sqrt k * ℓk e0 := by
    obtain ⟨u, hu⟩ := exists_mem_sphere_eq_sphereMax hk1 ℓk
    rw [← hu]
    have hsum_eq : (u : EuclideanSpace ℝ (Fin k)) =
        ∑ j : Fin k, (u : EuclideanSpace ℝ (Fin k)) j • EuclideanSpace.single j (1 : ℝ) := by
      ext i
      have h1 := map_sum (WithLp.linearEquiv 2 ℝ (Fin k → ℝ))
        (fun j : Fin k ↦ (u : EuclideanSpace ℝ (Fin k)) j • EuclideanSpace.single j (1 : ℝ))
        Finset.univ
      have hcoord : (∑ j : Fin k, (u : EuclideanSpace ℝ (Fin k)) j •
          EuclideanSpace.single j (1 : ℝ)) i =
          ∑ j : Fin k, ((u : EuclideanSpace ℝ (Fin k)) j • EuclideanSpace.single j (1 : ℝ)) i :=
        (congrFun h1 i).trans (Finset.sum_apply i Finset.univ _)
      rw [hcoord, Finset.sum_eq_single i]
      · simp [EuclideanSpace.single]
      · intro j _ hji; simp [EuclideanSpace.single, Ne.symm hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have htri : ℓk u ≤ (∑ j : Fin k, |(u : EuclideanSpace ℝ (Fin k)) j|) * ℓk e0 := by
      calc ℓk u
          = ℓk (∑ j : Fin k,
              (u : EuclideanSpace ℝ (Fin k)) j • EuclideanSpace.single j (1 : ℝ)) := by
            rw [← hsum_eq]
        _ ≤ ∑ j : Fin k, ℓk ((u : EuclideanSpace ℝ (Fin k)) j •
              EuclideanSpace.single j (1 : ℝ)) := ℓk.map_sum_le Finset.univ _
        _ = ∑ j : Fin k, |(u : EuclideanSpace ℝ (Fin k)) j| * ℓk e0 := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [ℓk.map_smul_eq_mul, he_norm j]
        _ = (∑ j : Fin k, |(u : EuclideanSpace ℝ (Fin k)) j|) * ℓk e0 := by
            rw [Finset.sum_mul]
    have hnorm_u : ∑ j : Fin k, ((u : EuclideanSpace ℝ (Fin k)) j) ^ 2 = 1 := by
      have h1 : ‖(u : EuclideanSpace ℝ (Fin k))‖ = 1 := mem_sphere_zero_iff_norm.mp u.property
      have h2 := congrArg (· ^ 2) h1
      rw [EuclideanSpace.norm_sq_eq] at h2
      simpa [Real.norm_eq_abs, sq_abs] using h2
    have hcs : (∑ j : Fin k, |(u : EuclideanSpace ℝ (Fin k)) j|) ≤ Real.sqrt k := by
      have hsq : (∑ j : Fin k, |(u : EuclideanSpace ℝ (Fin k)) j| * (1 : ℝ)) ^ 2 ≤
          (∑ j : Fin k, |(u : EuclideanSpace ℝ (Fin k)) j| ^ 2) *
            (∑ _j : Fin k, (1 : ℝ) ^ 2) := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
      simp only [mul_one, sq_abs, hnorm_u, one_pow, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, one_mul] at hsq
      have hnn : 0 ≤ ∑ j : Fin k, |(u : EuclideanSpace ℝ (Fin k)) j| :=
        Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      have hrt := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq hnn] at hrt
    exact htri.trans (mul_le_mul_of_nonneg_right hcs he0_pos.le)
  have hmed_ge : (1 / Real.sqrt k) * ℓk e0 ≤ sphereMedian ℓk := by
    refine le_sphereMedian_of_forall_le hk1 ℓk fun u ↦ ?_
    have hnorm_u : ∑ j : Fin k, ((u : EuclideanSpace ℝ (Fin k)) j) ^ 2 = 1 := by
      have h1 : ‖(u : EuclideanSpace ℝ (Fin k))‖ = 1 := mem_sphere_zero_iff_norm.mp u.property
      have h2 := congrArg (· ^ 2) h1
      rw [EuclideanSpace.norm_sq_eq] at h2
      simpa [Real.norm_eq_abs, sq_abs] using h2
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
    have hex : ∃ j : Fin k, (1 / (k : ℝ)) ≤ ((u : EuclideanSpace ℝ (Fin k)) j) ^ 2 := by
      by_contra hall
      push Not at hall
      have hlt : ∑ j : Fin k, ((u : EuclideanSpace ℝ (Fin k)) j) ^ 2 <
          ∑ _j : Fin k, (1 / (k : ℝ)) :=
        Finset.sum_lt_sum_of_nonempty ⟨⟨0, hk1⟩, Finset.mem_univ _⟩ fun j _ ↦ hall j
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlt
      rw [mul_one_div_cancel hk_pos.ne'] at hlt
      linarith
    obtain ⟨j₀, hj₀⟩ := hex
    have habs_ge : 1 / Real.sqrt k ≤ |(u : EuclideanSpace ℝ (Fin k)) j₀| := by
      have hrt := Real.sqrt_le_sqrt hj₀
      rw [Real.sqrt_sq_eq_abs, Real.sqrt_div zero_le_one, Real.sqrt_one] at hrt
      exact hrt
    have hdom : ℓk (|(u : EuclideanSpace ℝ (Fin k)) j₀| • EuclideanSpace.single j₀ (1 : ℝ)) ≤
        ℓk u := by
      refine ℓk.le_of_abs_le fun j ↦ ?_
      simp only [PiLp.smul_apply, smul_eq_mul, EuclideanSpace.single]
      by_cases hj : j = j₀
      · subst hj; simp [abs_abs]
      · simp [hj]
    rw [ℓk.map_smul_eq_mul, abs_abs, he_norm j₀] at hdom
    exact (mul_le_mul_of_nonneg_right habs_ge he0_pos.le).trans hdom
  rw [mc_eq, div_le_iff₀ (sphereMedian_pos hk1 ℓk)]
  have hsqrt_pos : 0 < Real.sqrt k := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hk1)
  have h1 : Real.sqrt k * ℓk e0 = (k : ℝ) * ((1 / Real.sqrt k) * ℓk e0) := by
    have hsq : Real.sqrt k * Real.sqrt k = (k : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg k)
    field_simp [hsqrt_pos.ne']
    nlinarith
  have h2 : (k : ℝ) * ((1 / Real.sqrt k) * ℓk e0) ≤ (k : ℝ) * sphereMedian ℓk :=
    mul_le_mul_of_nonneg_left hmed_ge (Nat.cast_nonneg k)
  have h3 : (k : ℝ) * sphereMedian ℓk ≤ (n : ℝ) * sphereMedian ℓk :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hkn) (sphereMedian_pos hk1 ℓk).le
  linarith

/-! ### Concrete parameters and definition of `universalSymNorm` -/

/-- Effective space cap `S_eff = min S n²`: preserves `mmc ℓ ≤ √S ↔ mmc ℓ ≤ √S_eff` while ensuring
`log S_eff ≤ 2 log n` so the space bound is strictly linear in `S`. -/
@[expose]
noncomputable def symSeff (n : ℕ) (S : ℝ) : ℝ := min S ((n : ℝ) ^ 2)

/-- Internal relative error `ε₀ = min (ε / 2) (1 / 2)` ensuring `1 / (1 - ε₀) ≤ 1 + ε`. -/
@[expose]
noncomputable def symEps0 (ε : ℝ) : ℝ := min (ε / 2) (1 / 2)

theorem symEps0_eq (ε : ℝ) : symEps0 ε = min (ε / 2) (1 / 2) := rfl

/-- Level-set base `α = 1 + ε₀ / 16`. -/
@[expose]
noncomputable def symAlpha (ε : ℝ) : ℝ := 1 + symEps0 ε / 16

theorem symAlpha_eq (ε : ℝ) : symAlpha ε = 1 + symEps0 ε / 16 := rfl

/-- Number of boundary-shift positions `Q = ⌈96 / ε₀⌉ + 1 ≥ 1`. -/
@[expose]
noncomputable def symQ (ε : ℝ) : ℕ := Nat.ceil (96 / symEps0 ε) + 1

/-- Number of non-zero level sets `K' = ⌈log (2 m) / log α⌉ + 2`. -/
@[expose]
noncomputable def symK (m : ℕ) (ε : ℝ) : ℕ :=
  Nat.ceil (Real.log (2 * (m : ℝ)) / Real.log (symAlpha ε)) + 2

theorem symK_eq (m : ℕ) (ε : ℝ) :
    symK m ε = Nat.ceil (Real.log (2 * (m : ℝ)) / Real.log (symAlpha ε)) + 2 := rfl

/-- Contributing-level threshold `β₀ = ε₀ / (8 K')`. -/
@[expose]
noncomputable def symBeta0 (m : ℕ) (ε : ℝ) : ℝ := symEps0 ε / (8 * (symK m ε : ℝ))

theorem symBeta0_eq (m : ℕ) (ε : ℝ) : symBeta0 m ε = symEps0 ε / (8 * (symK m ε : ℝ)) := rfl

/-- Effective importance parameter `β_eff = (β₀ / 2)² / (144 S_eff K' log (9 n))`. -/
@[expose]
noncomputable def symBetaEff (n m : ℕ) (ε S : ℝ) : ℝ :=
  (symBeta0 m ε / 2) ^ 2 / (144 * symSeff n S * (symK m ε : ℝ) * Real.log (9 * (n : ℝ)))

theorem symBetaEff_eq (n m : ℕ) (ε S : ℝ) :
    symBetaEff n m ε S =
      (symBeta0 m ε / 2) ^ 2 / (144 * symSeff n S * (symK m ε : ℝ) * Real.log (9 * (n : ℝ))) :=
  rfl

/-- Per-level collision tolerance `δ_sub = ε₀ / 64`. -/
@[expose]
noncomputable def symDeltaSub (ε : ℝ) : ℝ := symEps0 ε / 64

theorem symDeltaSub_eq (ε : ℝ) : symDeltaSub ε = symEps0 ε / 64 := rfl

/-- Active hit-rate threshold `θ = min (1 / 4) (δ_sub * β_eff)`. -/
@[expose]
noncomputable def symTheta (n m : ℕ) (ε S : ℝ) : ℝ :=
  min (1 / 4) (symDeltaSub ε * symBetaEff n m ε S)

theorem symTheta_eq (n m : ℕ) (ε S : ℝ) :
    symTheta n m ε S = min (1 / 4) (symDeltaSub ε * symBetaEff n m ε S) := rfl

/-- Level-count estimation accuracy `ε' = ε₀ / 8`. -/
@[expose]
noncomputable def symEpsPrime (ε : ℝ) : ℝ := symEps0 ε / 8

theorem symEpsPrime_eq (ε : ℝ) : symEpsPrime ε = symEps0 ε / 8 := rfl

/-- Maximum dyadic subsampling level `L_max = ⌈log (n / θ) / log 2⌉ + 2`. -/
@[expose]
noncomputable def symLMax (n m : ℕ) (ε S : ℝ) : ℕ :=
  Nat.ceil (Real.log ((n : ℝ) / symTheta n m ε S) / Real.log 2) + 2

theorem symLMax_eq (n m : ℕ) (ε S : ℝ) :
    symLMax n m ε S = Nat.ceil (Real.log ((n : ℝ) / symTheta n m ε S) / Real.log 2) + 2 := rfl

/-- Nisan read-once width parameter `a = 2 ⌈log₂ (m + 1)⌉ + 12`. -/
@[expose]
def symNisanA (m : ℕ) : ℕ := 2 * Nat.clog 2 (m + 1) + 12

/-- Nisan fooling-error exponent `d = ⌈log (48 / (ε' θ)) / log 2⌉ + 2`. -/
@[expose]
noncomputable def symNisanD (n m : ℕ) (ε S : ℝ) : ℕ :=
  Nat.ceil (Real.log (48 / (symEpsPrime ε * symTheta n m ε S)) / Real.log 2) + 2

/-- Nisan recursion depth `k_prg = ⌈log₂ (n * L_max + 1)⌉`. -/
@[expose]
noncomputable def symNisanK (n m : ℕ) (ε S : ℝ) : ℕ :=
  Nat.clog 2 (n * symLMax n m ε S + 1)

/-- Nisan word width `w = 2 * (k_prg + a + d)`. -/
@[expose]
noncomputable def symNisanW (n m : ℕ) (ε S : ℝ) : ℕ :=
  2 * (symNisanK n m ε S + symNisanA m + symNisanD n m ε S)

/-- Unconditional bit-length feasibility for `nisanSubsampleSet`. -/
theorem symNisanHnh (n m : ℕ) (ε S : ℝ) (h : Fin (symLMax n m ε S + 1)) :
    n * h.val ≤ 2 ^ symNisanK n m ε S * symNisanW n m ε S := by
  have hh : h.val ≤ symLMax n m ε S := Nat.lt_succ_iff.mp h.isLt
  have h1 : n * h.val ≤ n * symLMax n m ε S := Nat.mul_le_mul_left n hh
  have h2 : n * symLMax n m ε S + 1 ≤ 2 ^ symNisanK n m ε S :=
    Nat.le_pow_clog one_lt_two _
  have hw : 1 ≤ symNisanW n m ε S := by
    dsimp only [symNisanW, symNisanA]; omega
  calc n * h.val ≤ n * symLMax n m ε S + 1 := by omega
    _ ≤ 2 ^ symNisanK n m ε S := h2
    _ ≤ 2 ^ symNisanK n m ε S * symNisanW n m ε S := Nat.le_mul_of_pos_right _ (by omega)

/-- Number of independent subsampling repetitions `R` per dyadic level `h`. -/
@[expose]
noncomputable def symR (n m : ℕ) (ε S : ℝ) : ℕ :=
  Nat.ceil (3 * (48 / symEpsPrime ε) ^ 2 / symTheta n m ε S *
    Real.log (48 * (symK m ε : ℝ) * ((symLMax n m ε S + 1 : ℕ) : ℝ))) + 1

theorem symR_eq (n m : ℕ) (ε S : ℝ) :
    symR n m ε S =
      Nat.ceil (3 * (48 / symEpsPrime ε) ^ 2 / symTheta n m ε S *
        Real.log (48 * (symK m ε : ℝ) * ((symLMax n m ε S + 1 : ℕ) : ℝ))) + 1 := rfl

/-- Heavy-hitter frequency accuracy `ν = min (1 / 8) ((γ ^ (1 / 2) - 1) / 2)`. -/
@[expose]
noncomputable def symNu (ε : ℝ) : ℝ :=
  min (1 / 8) (((symAlpha ε ^ (1 / (symQ ε : ℝ))) ^ (1 / 2 : ℝ) - 1) / 2)

/-- Heavy-hitter sketch depth `r_hh`. -/
@[expose]
noncomputable def symRhh (n m : ℕ) (ε S : ℝ) : ℕ :=
  Nat.ceil (Real.log (12 * ((symLMax n m ε S + 1 : ℕ) : ℝ) * (symR n m ε S : ℝ) *
    (m : ℝ) ^ 2 * (n + 2 : ℝ)) / Real.log (9 / 8)) + 1

theorem symRhh_eq (n m : ℕ) (ε S : ℝ) :
    symRhh n m ε S =
      Nat.ceil (Real.log (12 * ((symLMax n m ε S + 1 : ℕ) : ℝ) * (symR n m ε S : ℝ) *
        (m : ℝ) ^ 2 * (n + 2 : ℝ)) / Real.log (9 / 8)) + 1 := rfl

/-- AMS smooth-histogram bucket cap `K_a`. -/
@[expose]
noncomputable def symKa (m : ℕ) : ℕ :=
  Nat.ceil (Real.log ((m : ℝ) ^ 2) / Real.log amsDecayGamma) + 1

theorem symKa_eq (m : ℕ) :
    symKa m = Nat.ceil (Real.log ((m : ℝ) ^ 2) / Real.log amsDecayGamma) + 1 := rfl

/-- Doubled AMS smooth-histogram bucket cap `K_ams = 2 K_a`. -/
@[expose]
noncomputable def symKams (m : ℕ) : ℕ := 2 * symKa m

theorem symKams_eq (m : ℕ) : symKams m = 2 * symKa m := rfl

/-- Heavy-hitter checkpoint cap `K_t`. -/
@[expose]
noncomputable def symKt (m : ℕ) : ℕ :=
  Nat.ceil (Real.log (m : ℝ) / Real.log hhDecayGamma) + 1

theorem symKt_eq (m : ℕ) :
    symKt m = Nat.ceil (Real.log (m : ℝ) / Real.log hhDecayGamma) + 1 := rfl

/-- Doubled heavy-hitter checkpoint cap `K_T = 2 K_t`. -/
@[expose]
noncomputable def symKT (m : ℕ) : ℕ := 2 * symKt m

theorem symKT_eq (m : ℕ) : symKT m = 2 * symKt m := rfl

/-- Heavy-hitter tracked-item cap `K_H`. -/
@[expose]
noncomputable def symKH (m : ℕ) (ε : ℝ) : ℕ :=
  Nat.ceil ((symKT m : ℝ) * (4096 / (symNu ε * (1 / 2 : ℝ)) ^ 2)) + 1

theorem symKH_eq (m : ℕ) (ε : ℝ) :
    symKH m ε = Nat.ceil ((symKT m : ℝ) * (4096 / (symNu ε * (1 / 2 : ℝ)) ^ 2)) + 1 := rfl

/-- Single-item sliding-window counter bucket cap `K_cnt`. -/
@[expose]
noncomputable def symKcnt (m : ℕ) (ε : ℝ) : ℕ :=
  Nat.ceil (Real.log (m : ℝ) / Real.log (1 + symNu ε / 4)) + 1

theorem symKcnt_eq (m : ℕ) (ε : ℝ) :
    symKcnt m ε = Nat.ceil (Real.log (m : ℝ) / Real.log (1 + symNu ε / 4)) + 1 := rfl

/-- Nominal wrapper around `HHSeed n ν η r` keeping `Fintype` typeclass synthesis shallow when
forming `(L_max + 1) × R` product seed spaces. -/
@[ext]
structure SymHHSeed (n : ℕ) (ν η : ℝ) (r : ℕ) where
  /-- Underlying Algorithm 2 seed. -/
  val : HHSeed n ν η r

noncomputable instance instFintypeSymHHSeed (n : ℕ) (ν η : ℝ) (r : ℕ) :
    Fintype (SymHHSeed n ν η r) :=
  Fintype.ofEquiv (HHSeed n ν η r)
    { toFun := SymHHSeed.mk
      invFun := SymHHSeed.val
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

noncomputable instance instNonemptySymHHSeed (n : ℕ) (ν η : ℝ) (r : ℕ) :
    Nonempty (SymHHSeed n ν η r) :=
  ⟨⟨Classical.arbitrary (HHSeed n ν η r)⟩⟩

theorem dens_symHHSeed_eq {n : ℕ} {ν η : ℝ} {r : ℕ} (P : HHSeed n ν η r → Prop)
    [DecidablePred P] :
    (dens (Finset.univ.filter fun s : SymHHSeed n ν η r ↦ P s.val) : ℝ) =
      (dens (Finset.univ.filter P) : ℝ) := by
  simp only [Finset.nnratCast_dens]
  have hcard_f : (Finset.univ.filter fun s : SymHHSeed n ν η r ↦ P s.val).card =
      (Finset.univ.filter P).card :=
    Finset.card_bij (fun s _ ↦ s.val)
      (fun s hs ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hs).2⟩)
      (fun a _ b _ h ↦ SymHHSeed.ext h)
      (fun ω hω ↦ ⟨⟨ω⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hω).2⟩, rfl⟩)
  have hcard_u : Fintype.card (SymHHSeed n ν η r) = Fintype.card (HHSeed n ν η r) :=
    Fintype.card_of_bijective
      ⟨fun a b h ↦ SymHHSeed.ext h, fun ω ↦ ⟨⟨ω⟩, rfl⟩⟩
  rw [hcard_f, hcard_u]

/-- Random seed type for `universalSymNorm`: a uniform boundary shift `u : Fin Q`,
`(L_max + 1) × R` Nisan PRG seeds, and `(L_max + 1) × R` masked heavy-hitter seeds. -/
@[ext]
structure UniversalSymSeed (n m : ℕ) (ε S : ℝ) where
  /-- Uniform boundary-shift index `u : Fin (symQ ε)`. -/
  shift : Fin (symQ ε)
  /-- Nisan subsampling PRG seeds for each dyadic level `h` and repetition `r`. -/
  nisan : Fin (symLMax n m ε S + 1) → Fin (symR n m ε S) →
    BitSeed (symNisanW n m ε S) (symNisanK n m ε S)
  /-- Masked heavy-hitter seeds for each dyadic level `h` and repetition `r`. -/
  hh : Fin (symLMax n m ε S + 1) → Fin (symR n m ε S) →
    SymHHSeed n (symNu ε) (1 / 2) (symRhh n m ε S)

/-- Equivalence between `UniversalSymSeed` and its 3-component product type. -/
@[expose]
def equivUniversalSymSeed (n m : ℕ) (ε S : ℝ) :
    UniversalSymSeed n m ε S ≃
      Fin (symQ ε) ×
        (Fin (symLMax n m ε S + 1) → Fin (symR n m ε S) →
          BitSeed (symNisanW n m ε S) (symNisanK n m ε S)) ×
        (Fin (symLMax n m ε S + 1) → Fin (symR n m ε S) →
          SymHHSeed n (symNu ε) (1 / 2) (symRhh n m ε S)) where
  toFun ω := (ω.shift, ω.nisan, ω.hh)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable instance instFintypeUniversalSymSeed (n m : ℕ) (ε S : ℝ) :
    Fintype (UniversalSymSeed n m ε S) :=
  let _ : Fintype (Fin (symLMax n m ε S + 1) → Fin (symR n m ε S) →
      BitSeed (symNisanW n m ε S) (symNisanK n m ε S)) := inferInstance
  let _ : Fintype (Fin (symLMax n m ε S + 1) → Fin (symR n m ε S) →
      SymHHSeed n (symNu ε) (1 / 2) (symRhh n m ε S)) := inferInstance
  Fintype.ofEquiv _ (equivUniversalSymSeed n m ε S).symm

noncomputable instance instNonemptyUniversalSymSeed (n m : ℕ) (ε S : ℝ) :
    Nonempty (UniversalSymSeed n m ε S) :=
  ⟨⟨⟨0, by dsimp only [symQ]; omega⟩,
    fun _ _ ↦ Classical.arbitrary _,
    fun _ _ ↦ Classical.arbitrary _⟩⟩

/-- Working streaming state of `universalSymNorm`: `(L_max + 1) × R` masked Algorithm 2 states. -/
abbrev UniversalSymState (n m : ℕ) (ε S : ℝ) : Type :=
  Fin (symLMax n m ε S + 1) → Fin (symR n m ε S) →
    HHState n (symNu ε) (1 / 2) (symRhh n m ε S)

/-- Subsampling mask induced by a Nisan PRG seed `z` at dyadic level `h`. -/
@[expose]
noncomputable def symMask (n m : ℕ) (ε S : ℝ) (h : Fin (symLMax n m ε S + 1))
    (z : BitSeed (symNisanW n m ε S) (symNisanK n m ε S)) : Fin n → Bool :=
  fun j ↦ decide (j ∈ nisanSubsampleSet (symNisanW n m ε S) (symNisanK n m ε S) n h.val
    (symNisanHnh n m ε S h) z)

/-- Deterministic universal sliding-window symmetric-norm sketch given seed `ω = (u, z, ω_hh)`:
runs `(L_max + 1) * R` masked heavy-hitter instances in parallel and evaluates
`(1 / (1 - ε₀)) * estimateFromHH ℓ ...` for any queried symmetric norm `ℓ : SymmetricNorm n`. -/
@[expose]
noncomputable def universalSymNormAlg (n W m : ℕ) (ε S : ℝ)
    (ω : UniversalSymSeed n m ε S) :
    Algorithm (UniversalSymState n m ε S) (Fin n) (SymmetricNorm n → ℝ) where
  init h r :=
    (slidingWindowHHAlgMasked n W (1 / 2) (symNu ε) (symRhh n m ε S)
      (symKams m) (symKT m) (symKH m ε) (symMask n m ε S h (ω.nisan h r)) (ω.hh h r).val).init
  update q a h r :=
    (slidingWindowHHAlgMasked n W (1 / 2) (symNu ε) (symRhh n m ε S)
      (symKams m) (symKT m) (symKH m ε) (symMask n m ε S h (ω.nisan h r)) (ω.hh h r).val).update
      (q h r) a
  output q ℓ :=
    let out h r :=
      (slidingWindowHHAlgMasked n W (1 / 2) (symNu ε) (symRhh n m ε S)
        (symKams m) (symKT m) (symKH m ε) (symMask n m ε S h (ω.nisan h r)) (ω.hh h r).val).output
        (q h r)
    (1 / (1 - symEps0 ε)) *
      estimateFromHH (K' := symK m ε) ℓ (symAlpha ε) (symTheta n m ε S) (symEpsPrime ε) ω.shift
        (fun h r ↦ (out h r).1) (fun h r ↦ (out h r).2)

/-- Randomized universal sliding-window symmetric-norm estimator (`thm:sym:universal`,
`main.tex:282-285`). -/
@[expose]
noncomputable def universalSymNorm (n W m : ℕ) (ε S : ℝ) :
    Randomized (UniversalSymState n m ε S) (Fin n) (SymmetricNorm n → ℝ) :=
  (PMF.uniformOfFintype (UniversalSymSeed n m ε S)).map (universalSymNormAlg n W m ε S)

theorem universalSymNorm_eq (n W m : ℕ) (ε S : ℝ) :
    universalSymNorm n W m ε S =
      (PMF.uniformOfFintype (UniversalSymSeed n m ε S)).map (universalSymNormAlg n W m ε S) := rfl

theorem state_universalSymNormAlg (n W m : ℕ) (ε S : ℝ)
    (ω : UniversalSymSeed n m ε S) (s : List (Fin n))
    (h : Fin (symLMax n m ε S + 1)) (r : Fin (symR n m ε S)) :
    (universalSymNormAlg n W m ε S ω).state s h r =
      (slidingWindowHHAlgMasked n W (1 / 2) (symNu ε) (symRhh n m ε S)
        (symKams m) (symKT m) (symKH m ε) (symMask n m ε S h (ω.nisan h r))
        (ω.hh h r).val).state s := by
  induction s using List.reverseRecOn with
  | nil => rfl
  | append_singleton s a ih =>
    rw [Algorithm.state_append, Algorithm.state_append]
    exact congrArg (fun st ↦ (slidingWindowHHAlgMasked n W (1 / 2) (symNu ε) (symRhh n m ε S)
      (symKams m) (symKT m) (symKH m ε) (symMask n m ε S h (ω.nisan h r))
      (ω.hh h r).val).update st a) ih

/-! ### Elementary parameter inequalities -/

theorem log_one_add_ge_half {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    t / 2 ≤ Real.log (1 + t) := by
  have h1 := Real.one_sub_inv_le_log_of_pos (by linarith : 0 < 1 + t)
  have h2 : t / 2 ≤ 1 - (1 + t)⁻¹ := by
    have hpos : 0 < 1 + t := by linarith
    have heq : 1 - (1 + t)⁻¹ = t / (1 + t) := by field_simp [hpos.ne']; ring
    rw [heq, div_le_div_iff₀ (by norm_num) hpos]
    nlinarith
  exact h2.trans h1

theorem nat_pow_gt_of_ceil_log {a x : ℝ} (ha : 1 < a) (hx : 0 < x) :
    x < a ^ (Nat.ceil (Real.log x / Real.log a) + 1) := by
  have ha_pos : 0 < a := by linarith
  have hloga : 0 < Real.log a := Real.log_pos ha
  have hceil : Real.log x / Real.log a < ((Nat.ceil (Real.log x / Real.log a) + 1 : ℕ) : ℝ) := by
    push_cast
    linarith [Nat.le_ceil (Real.log x / Real.log a)]
  have hmul : Real.log x < ((Nat.ceil (Real.log x / Real.log a) + 1 : ℕ) : ℝ) * Real.log a :=
    (div_lt_iff₀ hloga).mp hceil
  have hexp := Real.exp_lt_exp.mpr hmul
  rw [Real.exp_log hx, Real.exp_nat_mul, Real.exp_log ha_pos] at hexp
  exact hexp

theorem symEps0_bounds {ε : ℝ} (hε : 0 < ε) :
    0 < symEps0 ε ∧ symEps0 ε ≤ 1 / 2 ∧ symEps0 ε ≤ ε / 2 :=
  ⟨lt_min (by linarith) (by norm_num), min_le_right _ _, min_le_left _ _⟩

theorem symAlpha_bounds {ε : ℝ} (hε : 0 < ε) :
    1 < symAlpha ε ∧ symAlpha ε ≤ 1 + symEps0 ε / 16 ∧ symAlpha ε ≤ 2 := by
  obtain ⟨h0, hhalf, _⟩ := symEps0_bounds hε
  refine ⟨by dsimp only [symAlpha]; linarith, le_rfl, by dsimp only [symAlpha]; linarith⟩

theorem symQ_bounds {ε : ℝ} (hε : 0 < ε) :
    1 ≤ symQ ε ∧ 96 / symEps0 ε ≤ (symQ ε : ℝ) ∧ (symQ ε : ℝ) ≤ 96 / symEps0 ε + 2 := by
  obtain ⟨h0, _, _⟩ := symEps0_bounds hε
  dsimp only [symQ]
  refine ⟨by omega, ?_, ?_⟩
  · push_cast; linarith [Nat.le_ceil (96 / symEps0 ε)]
  · push_cast; linarith [Nat.ceil_lt_add_one (show 0 ≤ 96 / symEps0 ε by positivity)]

theorem symK_bounds {m : ℕ} (hm : 1 ≤ m) {ε : ℝ} (hε : 0 < ε) :
    2 ≤ symK m ε ∧ 2 * (m : ℝ) < (symAlpha ε) ^ (symK m ε - 1) ∧
      (symAlpha ε) ^ (symK m ε - 1) ≤ 8 * (m : ℝ) := by
  obtain ⟨hα1, _, hα2⟩ := symAlpha_bounds hε
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have h1 : 2 ≤ symK m ε := by dsimp only [symK]; omega
  have hsub : symK m ε - 1 = Nat.ceil (Real.log (2 * (m : ℝ)) / Real.log (symAlpha ε)) + 1 := by
    dsimp only [symK]; omega
  have hgt : 2 * (m : ℝ) < (symAlpha ε) ^ (symK m ε - 1) := by
    rw [hsub]
    exact nat_pow_gt_of_ceil_log hα1 (by positivity)
  have hle : (symAlpha ε) ^ (symK m ε - 1) ≤ 8 * (m : ℝ) := by
    rw [hsub]
    set c := Nat.ceil (Real.log (2 * (m : ℝ)) / Real.log (symAlpha ε))
    have hlog2m : 0 ≤ Real.log (2 * (m : ℝ)) := by
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      exact Real.log_nonneg (by linarith)
    have hloga : 0 < Real.log (symAlpha ε) := Real.log_pos hα1
    have hclt : (c : ℝ) < Real.log (2 * (m : ℝ)) / Real.log (symAlpha ε) + 1 :=
      Nat.ceil_lt_add_one (div_nonneg hlog2m hloga.le)
    have hmul : ((c + 1 : ℕ) : ℝ) * Real.log (symAlpha ε) ≤
        Real.log (2 * (m : ℝ)) + 2 * Real.log (symAlpha ε) := by
      push_cast
      have hdiv := (mul_lt_mul_of_pos_right hclt hloga).le
      rw [add_mul, div_mul_cancel₀ _ hloga.ne', one_mul] at hdiv
      linarith
    have hexp := Real.exp_le_exp.mpr hmul
    rw [Real.exp_nat_mul, Real.exp_log (by linarith : 0 < symAlpha ε), Real.exp_add,
      Real.exp_log (by positivity : 0 < 2 * (m : ℝ)),
      show 2 * Real.log (symAlpha ε) = ((2 : ℕ) : ℝ) * Real.log (symAlpha ε) by norm_num,
      Real.exp_nat_mul, Real.exp_log (by linarith : 0 < symAlpha ε)] at hexp
    have hsq : (symAlpha ε) ^ 2 ≤ 4 := by nlinarith
    nlinarith
  exact ⟨h1, hgt, hle⟩

theorem symNu_bounds {ε : ℝ} (hε : 0 < ε) :
    0 < symNu ε ∧ symNu ε ≤ 1 / 8 ∧
      1 + symNu ε ≤ (symAlpha ε ^ (1 / (symQ ε : ℝ))) ^ (1 / 2 : ℝ) ∧
      symEps0 ε / (128 * (symQ ε : ℝ)) ≤ symNu ε := by
  obtain ⟨hε0, hεhalf, _⟩ := symEps0_bounds hε
  obtain ⟨hα1, _, _⟩ := symAlpha_bounds hε
  obtain ⟨hQ1, _, _⟩ := symQ_bounds hε
  have hQ_pos : (0 : ℝ) < (symQ ε : ℝ) := Nat.cast_pos.mpr hQ1
  have hα_pos : 0 < symAlpha ε := by linarith
  set γ : ℝ := symAlpha ε ^ (1 / (symQ ε : ℝ))
  set sγ : ℝ := γ ^ (1 / 2 : ℝ)
  have hγ_pos : 0 < γ := Real.rpow_pos_of_pos hα_pos _
  have hγ_gt1 : 1 < γ := Real.one_lt_rpow hα1 (by positivity)
  have hsγ_gt1 : 1 < sγ := Real.one_lt_rpow hγ_gt1 (by norm_num)
  have hlog_α : symEps0 ε / 32 ≤ Real.log (symAlpha ε) := by
    have := log_one_add_ge_half (show 0 ≤ symEps0 ε / 16 by positivity) (by linarith)
    dsimp only [symAlpha]; linarith
  have hsγ_ge : 1 + symEps0 ε / (64 * (symQ ε : ℝ)) ≤ sγ := by
    have hlog_sγ : Real.log sγ = Real.log (symAlpha ε) / (2 * (symQ ε : ℝ)) := by
      dsimp only [sγ, γ]
      rw [Real.log_rpow hγ_pos, Real.log_rpow hα_pos]
      ring
    have h1 : symEps0 ε / (64 * (symQ ε : ℝ)) ≤ Real.log sγ := by
      rw [hlog_sγ, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have h2 := Real.add_one_le_exp (Real.log sγ)
    rw [Real.exp_log (by linarith : 0 < sγ)] at h2
    linarith
  have hlow : symEps0 ε / (128 * (symQ ε : ℝ)) ≤ (sγ - 1) / 2 := by
    have hhalf : symEps0 ε / (128 * (symQ ε : ℝ)) = symEps0 ε / (64 * (symQ ε : ℝ)) / 2 := by ring
    linarith
  have hlow2 : symEps0 ε / (128 * (symQ ε : ℝ)) ≤ 1 / 8 := by
    have hQge1 : (1 : ℝ) ≤ (symQ ε : ℝ) := by exact_mod_cast hQ1
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  refine ⟨lt_min (by norm_num) (by linarith), min_le_left _ _, ?_, le_min hlow2 hlow⟩
  have hle : symNu ε ≤ (sγ - 1) / 2 := min_le_right _ _
  linarith

theorem symBetaEff_bounds {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) {ε S : ℝ}
    (hε : 0 < ε) (hS : 1 ≤ S) :
    0 < symBetaEff n m ε S ∧ symBetaEff n m ε S ≤ 1 := by
  obtain ⟨hε0, hεhalf, _⟩ := symEps0_bounds hε
  obtain ⟨hK2, _, _⟩ := symK_bounds hm hε
  have hK_ge2 : (2 : ℝ) ≤ (symK m ε : ℝ) := by exact_mod_cast hK2
  have hS_ge1 : 1 ≤ symSeff n S := by
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    exact le_min hS (by nlinarith)
  have hlog2 : (2 : ℝ) < Real.log (9 * (n : ℝ)) := two_lt_log_nine_mul (by omega)
  have hβ0_pos : 0 < symBeta0 m ε := by dsimp only [symBeta0]; positivity
  have hβ0_le1 : symBeta0 m ε ≤ 1 := by
    dsimp only [symBeta0]; rw [div_le_one (by positivity)]; linarith
  dsimp only [symBetaEff]
  refine ⟨by positivity, ?_⟩
  rw [div_le_one (by positivity)]
  have h1 : (1 : ℝ) ≤ symSeff n S * (symK m ε : ℝ) := by nlinarith
  nlinarith

theorem symTheta_bounds {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) {ε S : ℝ}
    (hε : 0 < ε) (hS : 1 ≤ S) :
    0 < symTheta n m ε S ∧ symTheta n m ε S ≤ 1 / 4 ∧
      symTheta n m ε S ≤ symDeltaSub ε * symBetaEff n m ε S := by
  obtain ⟨hε0, _, _⟩ := symEps0_bounds hε
  obtain ⟨hβpos, _⟩ := symBetaEff_bounds hn hm hε hS
  have hδpos : 0 < symDeltaSub ε := by dsimp only [symDeltaSub]; positivity
  exact ⟨lt_min (by norm_num) (mul_pos hδpos hβpos), min_le_left _ _, min_le_right _ _⟩

theorem symNisanD_bound {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) {ε S : ℝ}
    (hε : 0 < ε) (hS : 1 ≤ S) :
    ((2 ^ symNisanD n m ε S : ℕ) : ℝ)⁻¹ ≤ (symEpsPrime ε / 48) * symTheta n m ε S := by
  obtain ⟨hε0, _, _⟩ := symEps0_bounds hε
  obtain ⟨hθpos, _, _⟩ := symTheta_bounds hn hm hε hS
  have hε'pos : 0 < symEpsPrime ε := by dsimp only [symEpsPrime]; positivity
  have hgt : 48 / (symEpsPrime ε * symTheta n m ε S) <
      (2 : ℝ) ^ (Nat.ceil (Real.log (48 / (symEpsPrime ε * symTheta n m ε S)) /
        Real.log 2) + 1) :=
    nat_pow_gt_of_ceil_log one_lt_two (by positivity)
  have hpow : (2 : ℝ) ^ (Nat.ceil (Real.log (48 / (symEpsPrime ε * symTheta n m ε S)) /
      Real.log 2) + 1) ≤ ((2 ^ symNisanD n m ε S : ℕ) : ℝ) := by
    rw [Nat.cast_pow, Nat.cast_ofNat]
    exact pow_le_pow_right₀ one_le_two (by dsimp only [symNisanD]; omega)
  have hle : 48 / (symEpsPrime ε * symTheta n m ε S) ≤ ((2 ^ symNisanD n m ε S : ℕ) : ℝ) :=
    hgt.le.trans hpow
  have hden_pos : 0 < ((2 ^ symNisanD n m ε S : ℕ) : ℝ) := by positivity
  rw [inv_le_iff_one_le_mul₀' hden_pos]
  have h1 := (div_le_iff₀ (mul_pos hε'pos hθpos)).mp hle
  linarith

theorem symNisanA_bound {m Q K' : ℕ} (hm : 1 ≤ m) {ε : ℝ} (hε : 0 < ε)
    (hK' : K' = symK m ε) (u : Fin Q) {i : ℕ} (hi : i ∈ Finset.Icc 1 K') :
    let γ := symAlpha ε ^ (1 / (Q : ℝ))
    let W_max := max 1 (Nat.floor ((symAlpha ε ^ (i - 1) / γ ^ u.val) ^ 2))
    4 ≤ 2 ^ symNisanA m ∧ 12 * (W_max + 2) ≤ 2 ^ symNisanA m := by
  obtain ⟨hα1, _, _⟩ := symAlpha_bounds hε
  obtain ⟨_, _, hαK⟩ := symK_bounds hm hε
  have hα_pos : 0 < symAlpha ε := by linarith
  have hγ_ge1 : 1 ≤ symAlpha ε ^ (1 / (Q : ℝ)) :=
    Real.one_le_rpow hα1.le (by positivity)
  have hγu_ge1 : 1 ≤ (symAlpha ε ^ (1 / (Q : ℝ))) ^ u.val := one_le_pow₀ hγ_ge1
  have hiK : i - 1 ≤ symK m ε - 1 := by
    have := (Finset.mem_Icc.mp hi).2; omega
  have hnum_le : symAlpha ε ^ (i - 1) / (symAlpha ε ^ (1 / (Q : ℝ))) ^ u.val ≤ 8 * (m : ℝ) := by
    calc symAlpha ε ^ (i - 1) / (symAlpha ε ^ (1 / (Q : ℝ))) ^ u.val
        ≤ symAlpha ε ^ (i - 1) := div_le_self (pow_nonneg hα_pos.le _) hγu_ge1
      _ ≤ symAlpha ε ^ (symK m ε - 1) := pow_le_pow_right₀ hα1.le hiK
      _ ≤ 8 * (m : ℝ) := hαK
  have hsq_le : (symAlpha ε ^ (i - 1) / (symAlpha ε ^ (1 / (Q : ℝ))) ^ u.val) ^ 2 ≤
      ((64 * m ^ 2 : ℕ) : ℝ) := by
    have hnn : 0 ≤ symAlpha ε ^ (i - 1) / (symAlpha ε ^ (1 / (Q : ℝ))) ^ u.val := by positivity
    have h := pow_le_pow_left₀ hnn hnum_le 2
    push_cast; linarith
  have hfl_le : Nat.floor ((symAlpha ε ^ (i - 1) / (symAlpha ε ^ (1 / (Q : ℝ))) ^ u.val) ^ 2) ≤
      64 * m ^ 2 := Nat.floor_le_of_le hsq_le
  have hW_le : max 1 (Nat.floor ((symAlpha ε ^ (i - 1) /
      (symAlpha ε ^ (1 / (Q : ℝ))) ^ u.val) ^ 2)) ≤ 64 * (m + 1) ^ 2 := by
    refine max_le ?_ ?_
    · nlinarith
    · nlinarith
  have hclog : m + 1 ≤ 2 ^ Nat.clog 2 (m + 1) := Nat.le_pow_clog one_lt_two (m + 1)
  have hpow2 : (m + 1) ^ 2 ≤ 2 ^ (2 * Nat.clog 2 (m + 1)) := by
    calc (m + 1) ^ 2 ≤ (2 ^ Nat.clog 2 (m + 1)) ^ 2 := Nat.pow_le_pow_left hclog 2
      _ = 2 ^ (2 * Nat.clog 2 (m + 1)) := by rw [← pow_mul, mul_comm]
  have h2a : 2 ^ symNisanA m = 4096 * 2 ^ (2 * Nat.clog 2 (m + 1)) := by
    dsimp only [symNisanA]; rw [pow_add]; ring
  constructor
  · rw [h2a]; have : 1 ≤ 2 ^ (2 * Nat.clog 2 (m + 1)) := Nat.one_le_two_pow; omega
  · rw [h2a]
    set t := (m + 1) ^ 2
    have ht : 1 ≤ t := Nat.one_le_pow 2 (m + 1) (Nat.succ_pos m)
    have h2 : 12 * (64 * t + 2) ≤ 4096 * t := by omega
    have h3 : 4096 * t ≤ 4096 * 2 ^ (2 * Nat.clog 2 (m + 1)) :=
      Nat.mul_le_mul_left 4096 hpow2
    omega

theorem symLMax_exists_level {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) {ε S : ℝ}
    (hε : 0 < ε) (hS : 1 ≤ S) {b : ℕ} (hb1 : 1 ≤ b) (hbn : b ≤ n) :
    ∃ h : Fin (symLMax n m ε S + 1),
      symTheta n m ε S / 2 < (b : ℝ) * (1 / 2 : ℝ) ^ h.val ∧
        (b : ℝ) * (1 / 2 : ℝ) ^ h.val ≤ symTheta n m ε S := by
  obtain ⟨hθpos, hθle, _⟩ := symTheta_bounds hn hm hε hS
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hgt : (n : ℝ) / symTheta n m ε S <
      (2 : ℝ) ^ (Nat.ceil (Real.log ((n : ℝ) / symTheta n m ε S) / Real.log 2) + 1) :=
    nat_pow_gt_of_ceil_log one_lt_two (by positivity)
  have h2L : (n : ℝ) / symTheta n m ε S ≤ (2 : ℝ) ^ symLMax n m ε S :=
    hgt.le.trans (pow_le_pow_right₀ one_le_two (by dsimp only [symLMax]; omega))
  have hL_ok : (b : ℝ) * (1 / 2 : ℝ) ^ symLMax n m ε S ≤ symTheta n m ε S := by
    have h1 : (n : ℝ) ≤ symTheta n m ε S * (2 : ℝ) ^ symLMax n m ε S := by
      linarith [(div_le_iff₀ hθpos).mp h2L]
    have hb_le : (b : ℝ) ≤ (n : ℝ) := by exact_mod_cast hbn
    have h2 : (b : ℝ) ≤ symTheta n m ε S * (2 : ℝ) ^ symLMax n m ε S := hb_le.trans h1
    rw [one_div, inv_pow, mul_inv_le_iff₀ (by positivity)]
    linarith
  have hex : ∃ h : ℕ, (b : ℝ) * (1 / 2 : ℝ) ^ h ≤ symTheta n m ε S := ⟨symLMax n m ε S, hL_ok⟩
  classical
  set h₀ := Nat.find hex
  have hh0_le : h₀ ≤ symLMax n m ε S := Nat.find_min' hex hL_ok
  have hh0_ok : (b : ℝ) * (1 / 2 : ℝ) ^ h₀ ≤ symTheta n m ε S := Nat.find_spec hex
  have hh0_pos : 1 ≤ h₀ := by
    by_contra h0
    have heq : h₀ = 0 := by omega
    rw [heq, pow_zero, mul_one] at hh0_ok
    have hb1r : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb1
    linarith
  have hprev : symTheta n m ε S < (b : ℝ) * (1 / 2 : ℝ) ^ (h₀ - 1) := by
    have hnot := Nat.find_min hex (show h₀ - 1 < h₀ by omega)
    exact lt_of_not_ge hnot
  refine ⟨⟨h₀, by omega⟩, ?_, hh0_ok⟩
  have hhalf : (b : ℝ) * (1 / 2 : ℝ) ^ h₀ = ((b : ℝ) * (1 / 2 : ℝ) ^ (h₀ - 1)) / 2 := by
    have hpow : (1 / 2 : ℝ) ^ h₀ = (1 / 2 : ℝ) ^ (h₀ - 1) * (1 / 2 : ℝ) := by
      rw [← pow_succ, Nat.sub_add_cancel hh0_pos]
    rw [hpow]; ring
  linarith

theorem symR_exp_bound {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) {ε S : ℝ}
    (hε : 0 < ε) (hS : 1 ≤ S) :
    let δ : ℝ := symEpsPrime ε / 48
    2 * Real.exp (-(δ ^ 2 * (symR n m ε S : ℝ) * symTheta n m ε S) / (2 + 2 * δ / 3)) ≤
      1 / (24 * (symK m ε : ℝ) * ((symLMax n m ε S + 1 : ℕ) : ℝ)) := by
  obtain ⟨hε0, hεhalf, _⟩ := symEps0_bounds hε
  obtain ⟨hK2, _, _⟩ := symK_bounds hm hε
  obtain ⟨hθpos, _, _⟩ := symTheta_bounds hn hm hε hS
  have hε'pos : 0 < symEpsPrime ε := by dsimp only [symEpsPrime]; positivity
  set δ : ℝ := symEpsPrime ε / 48
  have hδpos : 0 < δ := by positivity
  have hδle1 : δ ≤ 1 := by dsimp only [δ, symEpsPrime]; linarith
  have hdenom : 2 + 2 * δ / 3 ≤ 3 := by linarith
  have hKL_pos : (0 : ℝ) < 48 * (symK m ε : ℝ) * ((symLMax n m ε S + 1 : ℕ) : ℝ) := by
    have : (2 : ℝ) ≤ (symK m ε : ℝ) := by exact_mod_cast hK2
    positivity
  have hKL_ge1 : (1 : ℝ) ≤ 48 * (symK m ε : ℝ) * ((symLMax n m ε S + 1 : ℕ) : ℝ) := by
    have h1 : (2 : ℝ) ≤ (symK m ε : ℝ) := by exact_mod_cast hK2
    have h2 : (1 : ℝ) ≤ ((symLMax n m ε S + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos _
    nlinarith
  have hR_ge : 3 * (48 / symEpsPrime ε) ^ 2 / symTheta n m ε S *
      Real.log (48 * (symK m ε : ℝ) * ((symLMax n m ε S + 1 : ℕ) : ℝ)) ≤
      (symR n m ε S : ℝ) := by
    have hceil := Nat.le_ceil
      (3 * (48 / symEpsPrime ε) ^ 2 / symTheta n m ε S *
        Real.log (48 * (symK m ε : ℝ) * ((symLMax n m ε S + 1 : ℕ) : ℝ)))
    have hcast : (symR n m ε S : ℝ) =
        (Nat.ceil (3 * (48 / symEpsPrime ε) ^ 2 / symTheta n m ε S *
          Real.log (48 * (symK m ε : ℝ) * ((symLMax n m ε S + 1 : ℕ) : ℝ))) : ℝ) + 1 := by
      simp [symR]
    linarith
  have hexp_ge : Real.log (48 * (symK m ε : ℝ) * ((symLMax n m ε S + 1 : ℕ) : ℝ)) ≤
      (δ ^ 2 * (symR n m ε S : ℝ) * symTheta n m ε S) / (2 + 2 * δ / 3) := by
    have h1 : 3 * Real.log (48 * (symK m ε : ℝ) * ((symLMax n m ε S + 1 : ℕ) : ℝ)) ≤
        δ ^ 2 * (symR n m ε S : ℝ) * symTheta n m ε S := by
      have hm1 := mul_le_mul_of_nonneg_left hR_ge (show 0 ≤ δ ^ 2 * symTheta n m ε S by positivity)
      have hsimp : δ ^ 2 * symTheta n m ε S *
          (3 * (48 / symEpsPrime ε) ^ 2 / symTheta n m ε S *
            Real.log (48 * (symK m ε : ℝ) * ((symLMax n m ε S + 1 : ℕ) : ℝ))) =
          3 * Real.log (48 * (symK m ε : ℝ) * ((symLMax n m ε S + 1 : ℕ) : ℝ)) := by
        dsimp only [δ]; field_simp [hε'pos.ne', hθpos.ne']
      linarith
    rw [le_div_iff₀ (by positivity)]
    have hlog_nn : 0 ≤ Real.log (48 * (symK m ε : ℝ) * ((symLMax n m ε S + 1 : ℕ) : ℝ)) :=
      Real.log_nonneg hKL_ge1
    nlinarith
  have he : Real.exp (-(δ ^ 2 * (symR n m ε S : ℝ) * symTheta n m ε S) / (2 + 2 * δ / 3)) ≤
      (48 * (symK m ε : ℝ) * ((symLMax n m ε S + 1 : ℕ) : ℝ))⁻¹ := by
    rw [neg_div, Real.exp_neg, ← Real.exp_log hKL_pos]
    exact inv_anti₀ (Real.exp_pos _) (Real.exp_le_exp.mpr hexp_ge)
  have hmul := mul_le_mul_of_nonneg_left he zero_le_two
  have hrhs : 2 * (48 * (symK m ε : ℝ) * ((symLMax n m ε S + 1 : ℕ) : ℝ))⁻¹ =
      1 / (24 * (symK m ε : ℝ) * ((symLMax n m ε S + 1 : ℕ) : ℝ)) := by
    field_simp [hKL_pos.ne']
    ring
  linarith

theorem symRhh_bound {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) {ε S : ℝ} :
    ((symLMax n m ε S + 1 : ℕ) : ℝ) * (symR n m ε S : ℝ) *
      ((m : ℝ) ^ 2 * (n + 2 : ℝ) * (8 / 9 : ℝ) ^ symRhh n m ε S) ≤ 1 / 12 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hL_pos : (0 : ℝ) < ((symLMax n m ε S + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hR_pos : (0 : ℝ) < (symR n m ε S : ℝ) := by dsimp only [symR]; positivity
  set X : ℝ := 12 * ((symLMax n m ε S + 1 : ℕ) : ℝ) * (symR n m ε S : ℝ) *
    (m : ℝ) ^ 2 * (n + 2 : ℝ)
  have hX_pos : 0 < X := by positivity
  have hgt : X < (9 / 8 : ℝ) ^ symRhh n m ε S := by
    dsimp only [symRhh]
    exact nat_pow_gt_of_ceil_log (by norm_num : (1 : ℝ) < 9 / 8) hX_pos
  have hinv : (8 / 9 : ℝ) ^ symRhh n m ε S = ((9 / 8 : ℝ) ^ symRhh n m ε S)⁻¹ := by
    rw [← inv_pow]; norm_num
  rw [hinv]
  have hpow_pos : 0 < (9 / 8 : ℝ) ^ symRhh n m ε S := by positivity
  have h1 : ((symLMax n m ε S + 1 : ℕ) : ℝ) * (symR n m ε S : ℝ) *
      ((m : ℝ) ^ 2 * (n + 2 : ℝ) * ((9 / 8 : ℝ) ^ symRhh n m ε S)⁻¹) =
      (X / 12) / (9 / 8 : ℝ) ^ symRhh n m ε S := by
    dsimp only [X]; field_simp [hpow_pos.ne']
  rw [h1, div_le_iff₀ hpow_pos]
  linarith


end Papers.arxiv_2109_01635
