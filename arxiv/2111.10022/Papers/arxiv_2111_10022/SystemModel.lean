module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: The Khai Nguyen, Ha H. Nguyen, Ebrahim
   Bedeer, "Concurrent Transmission and Multiuser Detection of LoRa Signals", arXiv:2111.10022
   (v1), https://arxiv.org/abs/2111.10022. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# LoRa Multiuser System Model, Chirp Orthogonality, and Dechirped DFT

This module formalizes Section II (``) and the deterministic signal-processing
derivations of Section III (``, Equations `(1)`–`(6)`) of
The Khai Nguyen, Ha H. Nguyen, and Ebrahim Bedeer, *Concurrent Transmission and Multiuser Detection
of LoRa Signals* (`arXiv:2111.10022v1`).

## Main declarations

- `Papers.arxiv_2111_10022.LoRaSystem`: network parameters `(M, Nu, L, Nt, p, β, σSq)` with
  positivity hypotheses for multi-gateway, multi-antenna LoRa uplink transmission.
- `Papers.arxiv_2111_10022.loraBaseChirp` and `Papers.arxiv_2111_10022.loraChirp`: the basic
  baseband up-chirp `x_0[n]` (`Eq. (1)`) and cyclic shifts `x_m[n] = x_0[n + m]` (`Eq. (2)`).
- `Papers.arxiv_2111_10022.sum_loraChirp_mul_star`: discrete orthogonality of the `M` LoRa chirps
  over one symbol period (`Eq. (2)`).
- `Papers.arxiv_2111_10022.receivedSignal`, `Papers.arxiv_2111_10022.dechirpedSignal`, and
  `Papers.arxiv_2111_10022.dftBin`: uplink multiuser signal (`Eq. (3)`), dechirped signal
  (`Eq. (5)`), and normalized `M`-point discrete Fourier transform (`Eq. (6)`).
- `Papers.arxiv_2111_10022.dftBin_dechirpedSignal`: exact spectral decomposition of the
  dechirped signal into active-user contributions plus DFT noise (`Eq. (6)`).
- `Papers.arxiv_2111_10022.expectedBinPower`, `Papers.arxiv_2111_10022.singleEdBinPower`,
  `Papers.arxiv_2111_10022.pairEdBinPower`, `Papers.arxiv_2111_10022.avgActiveBinMean`, and
  `Papers.arxiv_2111_10022.avgActiveBinVar`: expected frequency-bin powers (`Eqs. (8), (17),
  (18), (31), (32)`).

## Source correspondence

- `main.tex`: Section II (``, lines 78–104),
  Equations `(1)`–`(3)` (``), and Section III (``, lines 105–143),
  Equations `(4)`–`(7)` (``, ``, ``).

## Formalization Notes

- In `Eq. (2)` (`main.tex:91`), the symbol index range is printed as `m = 0, 1, \dots, M`, while
  line 101 specifies `m_g \in \{0, 1, \dots, M-1\}`. By `loraBaseChirp_periodic`, `x_M[n] = x_0[n]`.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2111_10022

/-- Parameters of a multiuser, multi-gateway, multi-antenna LoRa uplink network.
Here `M` is the number of chirp samples per symbol (`M = 2 ^ SF`), `Nu` is the number of
simultaneously transmitting end devices (EDs), `L` is the number of gateways (GWs), `Nt` is the
number of antennas per GW, `p g` is the transmit power of ED `g`, `β g l` is the large-scale fading
coefficient between ED `g` and GW `l`, and `σSq` is the AWGN variance. -/
structure LoRaSystem where
  /-- Number of chirp samples per LoRa symbol (`M = 2 ^ SF`). -/
  M : ℕ
  /-- Positivity of `M`. -/
  hM : 0 < M
  /-- Number of concurrently transmitting end devices (`N_u`). -/
  Nu : ℕ
  /-- Positivity of `N_u`. -/
  hNu : 0 < Nu
  /-- Number of gateways (`L`). -/
  L : ℕ
  /-- Positivity of `L`. -/
  hL : 0 < L
  /-- Number of antennas per gateway (`N_t`). -/
  Nt : ℕ
  /-- Positivity of `N_t`. -/
  hNt : 0 < Nt
  /-- Transmit power `p_g` of each end device `g`. -/
  p : Fin Nu → ℝ
  /-- Non-negativity of transmit powers. -/
  hp : ∀ g, 0 ≤ p g
  /-- Large-scale fading coefficient `β_{g,ℓ}` from ED `g` to GW `ℓ`. -/
  β : Fin Nu → Fin L → ℝ
  /-- Positivity of large-scale fading coefficients. -/
  hβ : ∀ g l, 0 < β g l
  /-- Additive white Gaussian noise variance `σ^2`. -/
  σSq : ℝ
  /-- Positivity of noise variance. -/
  hσSq : 0 < σSq

/-- Unfolding lemma for `LoRaSystem.hM`. -/
lemma LoRaSystem.M_ne_zero (sys : LoRaSystem) : sys.M ≠ 0 := sys.hM.ne'

/-- Unfolding lemma for `LoRaSystem.hNu`. -/
lemma LoRaSystem.Nu_ne_zero (sys : LoRaSystem) : sys.Nu ≠ 0 := sys.hNu.ne'

/-- Unfolding lemma for `LoRaSystem.hL`. -/
lemma LoRaSystem.L_ne_zero (sys : LoRaSystem) : sys.L ≠ 0 := sys.hL.ne'

/-- Unfolding lemma for `LoRaSystem.hNt`. -/
lemma LoRaSystem.Nt_ne_zero (sys : LoRaSystem) : sys.Nt ≠ 0 := sys.hNt.ne'

/-- The basic baseband LoRa up-chirp sample `x_0[n] = exp(j 2π (n^2 / (2M) - n / 2))`. -/
noncomputable def loraBaseChirp (M : ℕ) (n : ℤ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) ^ 2 / (2 * (M : ℂ)) - (n : ℂ) / 2))

/-- Unfolding lemma for `loraBaseChirp`. -/
lemma loraBaseChirp_def (M : ℕ) (n : ℤ) :
    loraBaseChirp M n =
      Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) ^ 2 / (2 * (M : ℂ)) - (n : ℂ) / 2)) := by
  unfold loraBaseChirp
  rfl

/-- The `m`-th shifted LoRa chirp `x_m[n] = x_0[n + m]`. -/
noncomputable def loraChirp (M : ℕ) (m n : ℤ) : ℂ :=
  loraBaseChirp M (n + m)

/-- Unfolding lemma for `loraChirp`. -/
lemma loraChirp_def (M : ℕ) (m n : ℤ) : loraChirp M m n = loraBaseChirp M (n + m) := by
  unfold loraChirp
  rfl

/-- Unit modulus of the basic LoRa chirp `x_0[n]`. -/
@[simp]
lemma norm_loraBaseChirp (M : ℕ) (n : ℤ) : ‖loraBaseChirp M n‖ = 1 := by
  rw [loraBaseChirp_def]
  have harg :
      2 * (Real.pi : ℂ) * Complex.I * ((n : ℂ) ^ 2 / (2 * (M : ℂ)) - (n : ℂ) / 2) =
        ((2 * Real.pi * ((n : ℝ) ^ 2 / (2 * (M : ℝ)) - (n : ℝ) / 2) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

/-- Unit modulus of every shifted LoRa chirp `x_m[n]`. -/
@[simp]
lemma norm_loraChirp (M : ℕ) (m n : ℤ) : ‖loraChirp M m n‖ = 1 := by
  rw [loraChirp_def]
  exact norm_loraBaseChirp M (n + m)

/-- Product of `x_0[n]` with its complex conjugate equals `1`. -/
@[simp]
lemma loraBaseChirp_mul_star (M : ℕ) (n : ℤ) :
    loraBaseChirp M n * starRingEnd ℂ (loraBaseChirp M n) = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_loraBaseChirp]
  norm_num

/-- Product of `star (x_0[n])` with `x_0[n]` equals `1`. -/
@[simp]
lemma star_loraBaseChirp_mul (M : ℕ) (n : ℤ) :
    starRingEnd ℂ (loraBaseChirp M n) * loraBaseChirp M n = 1 := by
  rw [mul_comm, loraBaseChirp_mul_star]

/-- Periodicity `x_0[n + M] = x_0[n]` of the basic LoRa up-chirp for `M ≠ 0`. -/
theorem loraBaseChirp_periodic {M : ℕ} (hM : M ≠ 0) (n : ℤ) :
    loraBaseChirp M (n + M) = loraBaseChirp M n := by
  have hM_ne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM
  rw [loraBaseChirp_def, loraBaseChirp_def]
  have hexp :
      2 * (Real.pi : ℂ) * Complex.I *
          (((n + (M : ℤ) : ℤ) : ℂ) ^ 2 / (2 * (M : ℂ)) - ((n + (M : ℤ) : ℤ) : ℂ) / 2) =
        2 * (Real.pi : ℂ) * Complex.I * ((n : ℂ) ^ 2 / (2 * (M : ℂ)) - (n : ℂ) / 2) +
          (n : ℤ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast
    field_simp [hM_ne]
    ring
  rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Algebraic dechirping identity: `x_m[n] * conj(x_0[n])` factors into a constant chirp phase
`exp(j 2π (m^2 / (2M) - m / 2))` times the linear Fourier tone `exp(j 2π m n / M)`. -/
theorem loraChirp_mul_star_baseChirp {M : ℕ} (hM : M ≠ 0) (m n : ℤ) :
    loraChirp M m n * star (loraBaseChirp M n) =
      loraBaseChirp M m *
        Complex.exp (2 * Real.pi * Complex.I * ((m : ℂ) * (n : ℂ) / (M : ℂ))) := by
  have hM_ne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM
  rw [loraChirp_def, loraBaseChirp_def, loraBaseChirp_def, loraBaseChirp_def,
    RCLike.star_def, ← Complex.exp_conj]
  have hconj :
      starRingEnd ℂ
          (2 * (Real.pi : ℂ) * Complex.I * ((n : ℂ) ^ 2 / (2 * (M : ℂ)) - (n : ℂ) / 2)) =
        -(2 * (Real.pi : ℂ) * Complex.I * ((n : ℂ) ^ 2 / (2 * (M : ℂ)) - (n : ℂ) / 2)) := by
    simp [Complex.conj_ofNat, mul_comm, mul_left_comm]
  rw [hconj, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  field_simp [hM_ne]
  ring

/-- Standard discrete Fourier orthogonality sum over `n ∈ {0, ..., M - 1}`:
`∑_{n=0}^{M-1} exp(j 2π n d / M)` equals `M` when `M ∣ d` and `0` otherwise. -/
theorem sum_exp_two_pi_mul_div_eq {M : ℕ} (hM : 0 < M) (d : ℤ) :
    (∑ n ∈ Finset.range M,
      Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) * (d : ℂ) / (M : ℂ)))) =
      if (M : ℤ) ∣ d then (M : ℂ) else 0 := by
  split_ifs with hd
  · obtain ⟨q, rfl⟩ := hd
    have hM_ne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
    have hterm : ∀ n ∈ Finset.range M,
        Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) * (((M : ℤ) * q : ℤ) : ℂ) / (M : ℂ))) =
          1 := by
      intro n _
      have hexp :
          2 * (Real.pi : ℂ) * Complex.I * ((n : ℂ) * (((M : ℤ) * q : ℤ) : ℂ) / (M : ℂ)) =
            (((n : ℤ) * q : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        push_cast
        field_simp [hM_ne]
      rw [hexp, Complex.exp_int_mul_two_pi_mul_I]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  · set ω : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((d : ℂ) / (M : ℂ)))
    have hω_pow : ω ^ M = 1 := by
      dsimp [ω]
      rw [← Complex.exp_nat_mul]
      have hM_ne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
      have hexp :
          (M : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * ((d : ℂ) / (M : ℂ))) =
            d * (2 * (Real.pi : ℂ) * Complex.I) := by
        field_simp [hM_ne]
      rw [hexp, Complex.exp_int_mul_two_pi_mul_I]
    have hω_ne : ω ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨k, hk⟩ := h1
      have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hM_ne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
      have hdk : (d : ℂ) = (k : ℂ) * (M : ℂ) := by
        have h1' : (d : ℂ) / (M : ℂ) = (k : ℂ) := mul_left_cancel₀ hpi (by
          calc
            2 * (Real.pi : ℂ) * Complex.I * ((d : ℂ) / (M : ℂ)) =
                (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := hk
            _ = 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) := by ring)
        exact (div_eq_iff hM_ne).mp h1'
      have hdk_int : d = k * (M : ℤ) := by exact_mod_cast hdk
      exact hd ⟨k, by linarith⟩
    have hsum :
        (∑ n ∈ Finset.range M,
          Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) * (d : ℂ) / (M : ℂ)))) =
          ∑ n ∈ Finset.range M, ω ^ n := by
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      dsimp [ω]
      rw [← Complex.exp_nat_mul]
      congr 1
      ring
    rw [hsum]
    have hgeom := geom_sum_mul ω M
    rw [hω_pow, sub_self] at hgeom
    exact mul_eq_zero.mp hgeom |>.resolve_right (sub_ne_zero.mpr hω_ne)

/-- Discrete orthogonality of the `M` LoRa chirps `m, m' ∈ {0, ..., M - 1}`:
`∑_{n=0}^{M-1} x_m[n] * conj(x_{m'}[n])` equals `M` if `m = m'` and `0` if `m ≠ m'`. -/
theorem sum_loraChirp_mul_star {M : ℕ} (hM : 0 < M) (m m' : Fin M) :
    (∑ n ∈ Finset.range M, loraChirp M m n * star (loraChirp M m' n)) =
      if m = m' then (M : ℂ) else 0 := by
  have hM_ne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hterm : ∀ n ∈ Finset.range M,
      loraChirp M m n * star (loraChirp M m' n) =
        Complex.exp (2 * Real.pi * Complex.I *
          (((m : ℂ) ^ 2 - (m' : ℂ) ^ 2) / (2 * (M : ℂ)) - ((m : ℂ) - (m' : ℂ)) / 2)) *
          Complex.exp (2 * Real.pi * Complex.I *
            ((n : ℂ) * (((m : ℤ) - (m' : ℤ) : ℤ) : ℂ) / (M : ℂ))) := by
    intro n _
    rw [loraChirp_def, loraChirp_def, loraBaseChirp_def, loraBaseChirp_def, RCLike.star_def,
      ← Complex.exp_conj]
    have hconj :
        starRingEnd ℂ (2 * (Real.pi : ℂ) * Complex.I *
            (((n + (m' : ℤ) : ℤ) : ℂ) ^ 2 / (2 * (M : ℂ)) - ((n + (m' : ℤ) : ℤ) : ℂ) / 2)) =
          -(2 * (Real.pi : ℂ) * Complex.I *
            (((n + (m' : ℤ) : ℤ) : ℂ) ^ 2 / (2 * (M : ℂ)) - ((n + (m' : ℤ) : ℤ) : ℂ) / 2)) := by
      simp [Complex.conj_ofNat, mul_comm, mul_left_comm]
    rw [hconj, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    field_simp [hM_ne]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_exp_two_pi_mul_div_eq hM]
  have hdvd : ((M : ℤ) ∣ ((m : ℤ) - (m' : ℤ))) ↔ m = m' := by
    constructor
    · rintro ⟨q, hq⟩
      have hm1 : (0 : ℤ) ≤ m := Nat.cast_nonneg _
      have hm2 : (m : ℤ) < M := Nat.cast_lt.mpr m.isLt
      have hm1' : (0 : ℤ) ≤ m' := Nat.cast_nonneg _
      have hm2' : (m' : ℤ) < M := Nat.cast_lt.mpr m'.isLt
      have hq0 : q = 0 := by nlinarith
      subst hq0
      exact Fin.ext (by omega)
    · rintro rfl
      simp
  simp only [hdvd]
  split_ifs with heq
  · subst heq
    simp
  · simp

/-- Set `𝒰_k = {g | m_g = k}` of end devices transmitting the `k`-th chirp. -/
def activeUsers {Nu M : ℕ} (m : Fin Nu → Fin M) (k : Fin M) : Finset (Fin Nu) :=
  Finset.univ.filter fun g ↦ m g = k

/-- Membership characterization for `activeUsers`. -/
@[simp]
lemma mem_activeUsers {Nu M : ℕ} (m : Fin Nu → Fin M) (k : Fin M) (g : Fin Nu) :
    g ∈ activeUsers m k ↔ m g = k := by
  unfold activeUsers
  simp

/-- Multiuser received signal sample `y_{ℓ,a}[n]` at GW `ℓ`, antenna `a`, sample `n`. -/
noncomputable def receivedSignal (sys : LoRaSystem) (h : Fin sys.Nu → Fin sys.L → Fin sys.Nt → ℂ)
    (w : Fin sys.L → Fin sys.Nt → Fin sys.M → ℂ) (m : Fin sys.Nu → Fin sys.M)
    (l : Fin sys.L) (a : Fin sys.Nt) (n : Fin sys.M) : ℂ :=
  (∑ g : Fin sys.Nu, h g l a * Real.sqrt (sys.p g) * loraChirp sys.M (m g) n) + w l a n

/-- Phase-rotated channel gain `ĥ_{g,ℓ,a} = h_{g,ℓ,a} * x_0[m_g]` after dechirping. -/
noncomputable def phaseRotatedChannel (M : ℕ) (h : ℂ) (mg : ℤ) : ℂ :=
  h * loraBaseChirp M mg

/-- Unfolding lemma for `phaseRotatedChannel`. -/
lemma phaseRotatedChannel_def (M : ℕ) (h : ℂ) (mg : ℤ) :
    phaseRotatedChannel M h mg = h * loraBaseChirp M mg := by
  unfold phaseRotatedChannel
  rfl

/-- Dechirped signal sample `z_{ℓ,a}[n] = y_{ℓ,a}[n] * conj(x_0[n])`. -/
noncomputable def dechirpedSignal (M : ℕ) (y : Fin M → ℂ) (n : Fin M) : ℂ :=
  y n * star (loraBaseChirp M n)

/-- Unfolding lemma for `dechirpedSignal`. -/
lemma dechirpedSignal_def (M : ℕ) (y : Fin M → ℂ) (n : Fin M) :
    dechirpedSignal M y n = y n * star (loraBaseChirp M n) := by
  unfold dechirpedSignal
  rfl

/-- Normalized `M`-point discrete Fourier transform
`Z[k] = M^{-1/2} ∑_{n=0}^{M-1} z[n] exp(-j 2π n k / M)`. -/
noncomputable def dftBin (M : ℕ) (z : Fin M → ℂ) (k : Fin M) : ℂ :=
  (1 / (Real.sqrt M : ℂ)) *
    ∑ n : Fin M, z n * Complex.exp (-2 * Real.pi * Complex.I * ((n : ℂ) * (k : ℂ) / (M : ℂ)))

/-- Unfolding lemma for `dftBin`. -/
lemma dftBin_def (M : ℕ) (z : Fin M → ℂ) (k : Fin M) :
    dftBin M z k =
      (1 / (Real.sqrt M : ℂ)) *
        ∑ n : Fin M, z n *
          Complex.exp (-2 * Real.pi * Complex.I * ((n : ℂ) * (k : ℂ) / (M : ℂ))) := by
  unfold dftBin
  rfl

/-- Exact dechirped DFT decomposition: applying dechirping followed by the normalized `M`-point
DFT isolates the end devices transmitting in frequency bin `k`:
`Z_{ℓ,a}[k] = √M ∑_{g ∈ 𝒰_k} ĥ_{g,ℓ,a} √p_g + W_{ℓ,a}[k]`. -/
theorem dftBin_dechirpedSignal (sys : LoRaSystem)
    (h : Fin sys.Nu → Fin sys.L → Fin sys.Nt → ℂ)
    (w : Fin sys.L → Fin sys.Nt → Fin sys.M → ℂ)
    (m : Fin sys.Nu → Fin sys.M) (l : Fin sys.L) (a : Fin sys.Nt) (k : Fin sys.M) :
    dftBin sys.M (dechirpedSignal sys.M (receivedSignal sys h w m l a)) k =
      (Real.sqrt sys.M : ℂ) *
        (∑ g ∈ activeUsers m k, phaseRotatedChannel sys.M (h g l a) (m g) * Real.sqrt (sys.p g)) +
      dftBin sys.M (dechirpedSignal sys.M (w l a)) k := by
  have hM_pos : (0 : ℝ) < sys.M := Nat.cast_pos.mpr sys.hM
  have hsqrt_ne : (Real.sqrt sys.M : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hM_pos)
  have hM_ne : (sys.M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr sys.hM.ne'
  dsimp [dftBin, dechirpedSignal, receivedSignal, phaseRotatedChannel]
  have hdechirp : ∀ n : Fin sys.M,
      ((∑ g : Fin sys.Nu, h g l a * Real.sqrt (sys.p g) * loraChirp sys.M (m g) n) + w l a n) *
          star (loraBaseChirp sys.M n) *
          Complex.exp (-2 * Real.pi * Complex.I * ((n : ℂ) * (k : ℂ) / (sys.M : ℂ))) =
        (∑ g : Fin sys.Nu, h g l a * loraBaseChirp sys.M (m g) * Real.sqrt (sys.p g) *
          Complex.exp (2 * Real.pi * Complex.I *
            ((n : ℂ) * (((m g : ℤ) - (k : ℤ) : ℤ) : ℂ) / (sys.M : ℂ)))) +
        w l a n * star (loraBaseChirp sys.M n) *
          Complex.exp (-2 * Real.pi * Complex.I * ((n : ℂ) * (k : ℂ) / (sys.M : ℂ))) := by
    intro n
    rw [add_mul, add_mul, Finset.sum_mul, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    calc
      h g l a * Real.sqrt (sys.p g) * loraChirp sys.M (m g) n * star (loraBaseChirp sys.M n) *
          Complex.exp (-2 * Real.pi * Complex.I * ((n : ℂ) * (k : ℂ) / (sys.M : ℂ)))
        = h g l a * Real.sqrt (sys.p g) *
            (loraChirp sys.M (m g) n * star (loraBaseChirp sys.M n)) *
            Complex.exp (-2 * Real.pi * Complex.I * ((n : ℂ) * (k : ℂ) / (sys.M : ℂ))) := by ring
      _ = h g l a * Real.sqrt (sys.p g) *
            (loraBaseChirp sys.M (m g) *
              Complex.exp (2 * Real.pi * Complex.I * ((m g : ℂ) * (n : ℂ) / (sys.M : ℂ)))) *
            Complex.exp (-2 * Real.pi * Complex.I * ((n : ℂ) * (k : ℂ) / (sys.M : ℂ))) := by
          rw [loraChirp_mul_star_baseChirp sys.hM.ne']
          push_cast
          ring
      _ = h g l a * loraBaseChirp sys.M (m g) * Real.sqrt (sys.p g) *
            (Complex.exp (2 * Real.pi * Complex.I * ((m g : ℂ) * (n : ℂ) / (sys.M : ℂ))) *
              Complex.exp (-2 * Real.pi * Complex.I * ((n : ℂ) * (k : ℂ) / (sys.M : ℂ)))) := by
          ring
      _ = h g l a * loraBaseChirp sys.M (m g) * Real.sqrt (sys.p g) *
            Complex.exp (2 * Real.pi * Complex.I *
              ((n : ℂ) * (((m g : ℤ) - (k : ℤ) : ℤ) : ℂ) / (sys.M : ℂ))) := by
          rw [← Complex.exp_add]
          congr 2
          push_cast
          field_simp [hM_ne]
          ring
  simp only [RCLike.star_def] at hdechirp
  rw [Finset.sum_congr rfl fun n _ ↦ hdechirp n]
  rw [Finset.sum_add_distrib, mul_add]
  congr 1
  rw [Finset.sum_comm]
  have huser : ∀ g : Fin sys.Nu,
      (∑ n : Fin sys.M, h g l a * loraBaseChirp sys.M (m g) * Real.sqrt (sys.p g) *
          Complex.exp (2 * Real.pi * Complex.I *
            ((n : ℂ) * (((m g : ℤ) - (k : ℤ) : ℤ) : ℂ) / (sys.M : ℂ)))) =
        if g ∈ activeUsers m k then
          h g l a * loraBaseChirp sys.M (m g) * Real.sqrt (sys.p g) * (sys.M : ℂ)
        else 0 := by
    intro g
    rw [← Finset.mul_sum]
    have hsum := sum_exp_two_pi_mul_div_eq sys.hM ((m g : ℤ) - (k : ℤ))
    rw [← Fin.sum_univ_eq_sum_range] at hsum
    rw [hsum]
    have hdvd : ((sys.M : ℤ) ∣ ((m g : ℤ) - (k : ℤ))) ↔ g ∈ activeUsers m k := by
      rw [mem_activeUsers]
      constructor
      · rintro ⟨q, hq⟩
        have hm1 : (0 : ℤ) ≤ m g := Nat.cast_nonneg _
        have hm2 : ((m g : ℕ) : ℤ) < sys.M := Nat.cast_lt.mpr (m g).isLt
        have hm1' : (0 : ℤ) ≤ k := Nat.cast_nonneg _
        have hm2' : (k : ℤ) < sys.M := Nat.cast_lt.mpr k.isLt
        have hq0 : q = 0 := by nlinarith
        subst hq0
        exact Fin.ext (by omega)
      · rintro rfl
        simp
    simp only [hdvd]
    split_ifs <;> simp
  simp_rw [huser, ← Finset.sum_filter]
  have hfilter : Finset.univ.filter (fun g : Fin sys.Nu ↦ g ∈ activeUsers m k) =
      activeUsers m k := by
    ext g
    simp
  rw [hfilter, ← Finset.sum_mul]
  have hM_sq : (sys.M : ℂ) = (Real.sqrt sys.M : ℂ) * (Real.sqrt sys.M : ℂ) := by
    exact_mod_cast (Real.mul_self_sqrt hM_pos.le).symm
  calc
    1 / (Real.sqrt sys.M : ℂ) *
        ((∑ g ∈ activeUsers m k, h g l a * loraBaseChirp sys.M (m g) * Real.sqrt (sys.p g)) *
          (sys.M : ℂ))
      = 1 / (Real.sqrt sys.M : ℂ) *
          ((∑ g ∈ activeUsers m k, h g l a * loraBaseChirp sys.M (m g) * Real.sqrt (sys.p g)) *
            ((Real.sqrt sys.M : ℂ) * (Real.sqrt sys.M : ℂ))) := by rw [hM_sq]
    _ = (Real.sqrt sys.M : ℂ) *
          ∑ g ∈ activeUsers m k, h g l a * loraBaseChirp sys.M (m g) * Real.sqrt (sys.p g) := by
        field_simp [hsqrt_ne]

/-- Expected per-antenna received power `ρ_{ℓ,k}(m) = M ∑_{g ∈ 𝒰_k} β_{g,ℓ} p_g + σ^2` at GW `ℓ`
and frequency bin `k`. -/
noncomputable def expectedBinPower (sys : LoRaSystem) (m : Fin sys.Nu → Fin sys.M)
    (l : Fin sys.L) (k : Fin sys.M) : ℝ :=
  (sys.M : ℝ) * (∑ g ∈ activeUsers m k, sys.β g l * sys.p g) + sys.σSq

/-- Unfolding lemma for `expectedBinPower`. -/
lemma expectedBinPower_def (sys : LoRaSystem) (m : Fin sys.Nu → Fin sys.M)
    (l : Fin sys.L) (k : Fin sys.M) :
    expectedBinPower sys m l k =
      (sys.M : ℝ) * (∑ g ∈ activeUsers m k, sys.β g l * sys.p g) + sys.σSq := by
  unfold expectedBinPower
  rfl

/-- Strict positivity of `expectedBinPower` since `σ^2 > 0` and `M, β, p ≥ 0`. -/
lemma expectedBinPower_pos (sys : LoRaSystem) (m : Fin sys.Nu → Fin sys.M)
    (l : Fin sys.L) (k : Fin sys.M) : 0 < expectedBinPower sys m l k := by
  rw [expectedBinPower_def]
  have hsum : 0 ≤ ∑ g ∈ activeUsers m k, sys.β g l * sys.p g :=
    Finset.sum_nonneg fun g _ ↦ mul_nonneg (sys.hβ g l).le (sys.hp g)
  linarith [sys.hσSq, mul_nonneg (Nat.cast_nonneg sys.M) hsum]

/-- When bin `k` is inactive (`𝒰_k = ∅`), `expectedBinPower` equals the noise variance `σ^2`. -/
lemma expectedBinPower_of_activeUsers_eq_empty (sys : LoRaSystem) (m : Fin sys.Nu → Fin sys.M)
    (l : Fin sys.L) (k : Fin sys.M) (hk : activeUsers m k = ∅) :
    expectedBinPower sys m l k = sys.σSq := by
  simp [expectedBinPower_def, hk]

/-- Expected bin power `μ̂_{g,ℓ} = M β_{g,ℓ} p_g + σ^2` at GW `ℓ` when only ED `g` transmits on
the bin. -/
noncomputable def singleEdBinPower (sys : LoRaSystem) (g : Fin sys.Nu) (l : Fin sys.L) : ℝ :=
  (sys.M : ℝ) * sys.β g l * sys.p g + sys.σSq

/-- Unfolding lemma for `singleEdBinPower`. -/
lemma singleEdBinPower_def (sys : LoRaSystem) (g : Fin sys.Nu) (l : Fin sys.L) :
    singleEdBinPower sys g l = (sys.M : ℝ) * sys.β g l * sys.p g + sys.σSq := by
  unfold singleEdBinPower
  rfl

/-- Strict positivity of `singleEdBinPower`. -/
lemma singleEdBinPower_pos (sys : LoRaSystem) (g : Fin sys.Nu) (l : Fin sys.L) :
    0 < singleEdBinPower sys g l := by
  rw [singleEdBinPower_def]
  have h1 : 0 ≤ (sys.M : ℝ) * sys.β g l * sys.p g :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg sys.M) (sys.hβ g l).le) (sys.hp g)
  linarith [sys.hσSq]

/-- Expected bin power `μ̂_{g,g',ℓ} = M β_{g,ℓ} p_g + M β_{g',ℓ} p_{g'} + σ^2` at GW `ℓ` when EDs
`g` and `g'` transmit the same chirp. -/
noncomputable def pairEdBinPower (sys : LoRaSystem) (g g' : Fin sys.Nu) (l : Fin sys.L) : ℝ :=
  (sys.M : ℝ) * sys.β g l * sys.p g + (sys.M : ℝ) * sys.β g' l * sys.p g' + sys.σSq

/-- Unfolding lemma for `pairEdBinPower`. -/
lemma pairEdBinPower_def (sys : LoRaSystem) (g g' : Fin sys.Nu) (l : Fin sys.L) :
    pairEdBinPower sys g g' l =
      (sys.M : ℝ) * sys.β g l * sys.p g + (sys.M : ℝ) * sys.β g' l * sys.p g' + sys.σSq := by
  unfold pairEdBinPower
  rfl

/-- Strict positivity of `pairEdBinPower`. -/
lemma pairEdBinPower_pos (sys : LoRaSystem) (g g' : Fin sys.Nu) (l : Fin sys.L) :
    0 < pairEdBinPower sys g g' l := by
  rw [pairEdBinPower_def]
  have h1 : 0 ≤ (sys.M : ℝ) * sys.β g l * sys.p g :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg sys.M) (sys.hβ g l).le) (sys.hp g)
  have h2 : 0 ≤ (sys.M : ℝ) * sys.β g' l * sys.p g' :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg sys.M) (sys.hβ g' l).le) (sys.hp g')
  linarith [sys.hσSq]

/-- Gateway-averaged single-ED active bin mean `μ_g = (1/L) ∑_{ℓ=1}^L (M β_{g,ℓ} p_g + σ^2)`. -/
noncomputable def avgActiveBinMean (sys : LoRaSystem) (g : Fin sys.Nu) : ℝ :=
  (1 / (sys.L : ℝ)) * ∑ l : Fin sys.L, singleEdBinPower sys g l

/-- Unfolding lemma for `avgActiveBinMean`. -/
lemma avgActiveBinMean_def (sys : LoRaSystem) (g : Fin sys.Nu) :
    avgActiveBinMean sys g = (1 / (sys.L : ℝ)) * ∑ l : Fin sys.L, singleEdBinPower sys g l := by
  unfold avgActiveBinMean
  rfl

/-- Gateway-averaged single-ED active bin second moment
`σ_g^2 = (1/L) ∑_{ℓ=1}^L (M β_{g,ℓ} p_g + σ^2)^2`. -/
noncomputable def avgActiveBinVar (sys : LoRaSystem) (g : Fin sys.Nu) : ℝ :=
  (1 / (sys.L : ℝ)) * ∑ l : Fin sys.L, (singleEdBinPower sys g l) ^ 2

/-- Unfolding lemma for `avgActiveBinVar`. -/
lemma avgActiveBinVar_def (sys : LoRaSystem) (g : Fin sys.Nu) :
    avgActiveBinVar sys g =
      (1 / (sys.L : ℝ)) * ∑ l : Fin sys.L, (singleEdBinPower sys g l) ^ 2 := by
  unfold avgActiveBinVar
  rfl

/-- Strict positivity of `avgActiveBinMean`. -/
lemma avgActiveBinMean_pos (sys : LoRaSystem) (g : Fin sys.Nu) :
    0 < avgActiveBinMean sys g := by
  rw [avgActiveBinMean_def]
  have hL : (0 : ℝ) < sys.L := Nat.cast_pos.mpr sys.hL
  have hnonempty : (Finset.univ : Finset (Fin sys.L)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, sys.hL⟩⟩
  have hsum : 0 < ∑ l : Fin sys.L, singleEdBinPower sys g l :=
    Finset.sum_pos (fun l _ ↦ singleEdBinPower_pos sys g l) hnonempty
  positivity

/-- Strict positivity of `avgActiveBinVar`. -/
lemma avgActiveBinVar_pos (sys : LoRaSystem) (g : Fin sys.Nu) :
    0 < avgActiveBinVar sys g := by
  rw [avgActiveBinVar_def]
  have hL : (0 : ℝ) < sys.L := Nat.cast_pos.mpr sys.hL
  have hnonempty : (Finset.univ : Finset (Fin sys.L)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, sys.hL⟩⟩
  have hsum : 0 < ∑ l : Fin sys.L, (singleEdBinPower sys g l) ^ 2 :=
    Finset.sum_pos (fun l _ ↦ sq_pos_of_pos (singleEdBinPower_pos sys g l)) hnonempty
  positivity

end Papers.arxiv_2111_10022
