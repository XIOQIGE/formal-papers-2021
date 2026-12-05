module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaqing Kou, Aurelio Hurtado-de-Mendoza,
   Saumitra Joshi, Soledad Le Clainche, Esteban Ferrer, "Eigensolution analysis of immersed
   boundary method based on volume penalization: applications to high-order schemes",
   arXiv:2107.10155 (v1), https://arxiv.org/abs/2107.10155, DOI:
   https://doi.org/10.1016/j.jcp.2021.110817. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_10155.AdvectionPDE
public import Papers.arxiv_2107_10155.FluxReconstruction
public import Papers.arxiv_2107_10155.NonModalRayleigh

/-!
# Semi-Discrete Bloch Eigensolution Analysis and Global IBM Operator (`arxiv-2107.10155`)

Formalization of Sections 3.1, 3.3, and 4.1 (Eqs. (10)–(15) and (18)–(21)) of Jiaqing Kou,
Aurelio Hurtado-de-Mendoza, Saumitra Joshi, Soledad Le Clainche, and Esteban Ferrer,
*Eigensolution analysis of immersed boundary method based on volume penalization: applications to
high-order schemes* (`arXiv:2107.10155v1`, `ms.tex`,
lines 195–234, 246–407, and 487–536).

## Main declarations

All declarations live in `namespace Papers.arxiv_2107_10155`:

* **Modified frequency and modified wavenumber (Section 3.1, Eqs. (11)–(13))**:
  `modifiedFrequency`, `modifiedWavenumber`, `normalizedWavenumber`,
  `neg_I_mul_modifiedFrequency`, `neg_I_mul_c_mul_modifiedWavenumber`,
  `modifiedWavenumber_re_eq`, `modifiedWavenumber_im_eq`, `modifiedWavenumber_im_nonpos_iff`,
  `modifiedWavenumber_analytical`.
* **Global $N$-element periodic/Bloch IBM operator (Section 3.1, Eqs. (14)–(15))**:
  `ibmGlobalMatrix`, `blochLiftVec`, `ibmGlobalMatrix_mulVec_blochWave`,
  `ibmGlobalMatrix_eigenvector_of_elem`, `ibmGlobalMatrix_periodic_wavenumber`,
  `ibmGlobalMatrix_mulVec_const_zero_wavenumber`.
* **Solid ratio, wavenumber rescaling, IBM dissipation decomposition, and $P = 0$ upwind loop
  dispersion (Section 3.3 & Section 4.1, Eqs. (18)–(21))**:
  `solidWidth1D`, `solidRatio1D`, `rescaledWavenumber`, `rescaledWavenumber_zero_ratio`,
  `lt_rescaledWavenumber`, `ibmInducedDissipation`, `schemeDissipation`,
  `ibmInducedDissipation_add_schemeDissipation`,
  `shortTermDiffusionExact_ibmGlobalMatrix_const_zero_wavenumber`,
  `upwindP0_global_loop_dispersion`, `witness_semiDiscrete_ibm_P0_upwind`.

## Source correspondence

* `ms.tex` (`arXiv:2107.10155v1`):
  - Eqs. (10)–(13) (``, lines 197–216): `modifiedFrequency`, `modifiedWavenumber`,
    `normalizedWavenumber`, `neg_I_mul_modifiedFrequency`, `neg_I_mul_c_mul_modifiedWavenumber`,
    `modifiedWavenumber_re_eq`, `modifiedWavenumber_im_eq`, `modifiedWavenumber_im_nonpos_iff`,
    `modifiedWavenumber_analytical`.
  - Eqs. (14)–(15) (``, lines 218–233): `ibmGlobalMatrix`, `blochLiftVec`,
    `ibmGlobalMatrix_mulVec_blochWave`, `ibmGlobalMatrix_eigenvector_of_elem`,
    `ibmGlobalMatrix_periodic_wavenumber`.
  - Eqs. (18)–(19) (``, lines 248–260): `solidWidth1D`, `solidRatio1D`,
    `rescaledWavenumber`, `rescaledWavenumber_zero_ratio`, `lt_rescaledWavenumber`.
  - Eqs. (20)–(21) (lines 270–276 & 488): `ibmInducedDissipation`, `schemeDissipation`,
    `ibmInducedDissipation_add_schemeDissipation`,
    `ibmGlobalMatrix_mulVec_const_zero_wavenumber`,
    `shortTermDiffusionExact_ibmGlobalMatrix_const_zero_wavenumber`.
  - Exact $P = 0$ upwind loop dispersion and solid-mode decoupling (Section 3.3):
    `upwindP0_global_loop_dispersion`, `witness_semiDiscrete_ibm_P0_upwind`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped InnerProductSpace Matrix Polynomial

namespace Papers.arxiv_2107_10155

/-! ### 1. Modified Frequency and Modified Wavenumber (Section 3.1, Eqs. (11)–(13)) -/

section ModifiedWavenumber

/-- Modified complex angular frequency `ω* = i * λ` associated with semi-discrete eigenvalue `λ`
via `-i ω* = λ`. -/
noncomputable def modifiedFrequency (lam : ℂ) : ℂ :=
  Complex.I * lam

/-- Definitional equality for `modifiedFrequency`. -/
theorem modifiedFrequency_def :
    modifiedFrequency = fun lam : ℂ ↦ Complex.I * lam := rfl

/-- Pointwise evaluation formula for `modifiedFrequency`. -/
@[simp, grind =]
theorem modifiedFrequency_apply (lam : ℂ) :
    modifiedFrequency lam = Complex.I * lam := rfl

/-- Identity `-i * ω* = λ` recovering the eigenvalue `λ` from `ω* = modifiedFrequency lam`. -/
theorem neg_I_mul_modifiedFrequency (lam : ℂ) :
    -Complex.I * modifiedFrequency lam = lam := by
  rw [modifiedFrequency_apply]
  calc
    -Complex.I * (Complex.I * lam) = -(Complex.I * Complex.I) * lam := by ring
    _ = lam := by simp

/-- Modified complex wavenumber `k* = ω* / c = (i * λ) / c` for wave speed `c`. -/
noncomputable def modifiedWavenumber (c : ℝ) (lam : ℂ) : ℂ :=
  modifiedFrequency lam / (c : ℂ)

/-- Definitional equality for `modifiedWavenumber`. -/
theorem modifiedWavenumber_def (c : ℝ) :
    modifiedWavenumber c = fun lam : ℂ ↦ modifiedFrequency lam / (c : ℂ) := rfl

/-- Pointwise evaluation formula for `modifiedWavenumber`. -/
@[simp, grind =]
theorem modifiedWavenumber_apply (c : ℝ) (lam : ℂ) :
    modifiedWavenumber c lam = modifiedFrequency lam / (c : ℂ) := rfl

/-- Identity `-i c k* = λ` for nonzero wave speed `c ≠ 0`. -/
theorem neg_I_mul_c_mul_modifiedWavenumber {c : ℝ} (hc : c ≠ 0) (lam : ℂ) :
    -Complex.I * (c : ℂ) * modifiedWavenumber c lam = lam := by
  have hcc : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
  rw [modifiedWavenumber_apply]
  calc
    -Complex.I * (c : ℂ) * (modifiedFrequency lam / (c : ℂ)) =
        (-Complex.I * modifiedFrequency lam) * ((c : ℂ) / (c : ℂ)) := by ring
    _ = lam * 1 := by rw [neg_I_mul_modifiedFrequency, div_self hcc]
    _ = lam := mul_one lam

/-- Real part of the modified wavenumber (dispersion relation):
`Re(k*) = Re(ω*) / c = -Im(λ) / c`. -/
theorem modifiedWavenumber_re_eq (c : ℝ) (lam : ℂ) :
    (modifiedWavenumber c lam).re = (modifiedFrequency lam).re / c ∧
      (modifiedWavenumber c lam).re = -lam.im / c := by
  have hre_div : (modifiedWavenumber c lam).re = (modifiedFrequency lam).re / c := by
    rw [modifiedWavenumber_apply, Complex.div_ofReal_re]
  have hfreq_re : (modifiedFrequency lam).re = -lam.im := by
    simp [modifiedFrequency_apply]
  exact ⟨hre_div, hre_div.trans (by rw [hfreq_re])⟩

/-- Imaginary part of the modified wavenumber (dissipation relation):
`Im(k*) = Im(ω*) / c = Re(λ) / c`. -/
theorem modifiedWavenumber_im_eq (c : ℝ) (lam : ℂ) :
    (modifiedWavenumber c lam).im = (modifiedFrequency lam).im / c ∧
      (modifiedWavenumber c lam).im = lam.re / c := by
  have him_div : (modifiedWavenumber c lam).im = (modifiedFrequency lam).im / c := by
    rw [modifiedWavenumber_apply, Complex.div_ofReal_im]
  have hfreq_im : (modifiedFrequency lam).im = lam.re := by
    simp [modifiedFrequency_apply]
  exact ⟨him_div, him_div.trans (by rw [hfreq_im])⟩

/-- Semi-discrete temporal stability criterion (`0 < c`): `Im(k*) ≤ 0 ↔ Re(λ) ≤ 0`. -/
theorem modifiedWavenumber_im_nonpos_iff {c : ℝ} (hc : 0 < c) (lam : ℂ) :
    (modifiedWavenumber c lam).im ≤ 0 ↔ lam.re ≤ 0 := by
  rw [(modifiedWavenumber_im_eq c lam).2]
  exact div_nonpos_iff.trans
    ⟨fun h ↦ h.elim (fun h1 ↦ absurd h1.2 (not_le.mpr hc)) (fun h2 ↦ h2.1),
     fun h ↦ Or.inr ⟨h, hc.le⟩⟩

/-- Exact analytical wave consistency (`c ≠ 0`): for `λ = -i c k` with real `k`,
`Re(k*) = k` and `Im(k*) = 0`. -/
theorem modifiedWavenumber_analytical {c : ℝ} (hc : c ≠ 0) (k : ℝ) :
    let lam : ℂ := -Complex.I * (c : ℂ) * (k : ℂ)
    (modifiedWavenumber c lam).re = k ∧ (modifiedWavenumber c lam).im = 0 := by
  intro lam
  have hre : lam.re = 0 := by simp [lam]
  have him : lam.im = -(c * k) := by simp [lam]
  refine ⟨?_, ?_⟩
  · rw [(modifiedWavenumber_re_eq c lam).2, him]
    field_simp [hc]
  · rw [(modifiedWavenumber_im_eq c lam).2, hre, zero_div]

/-- Wavenumber normalized by the smallest resolved length scale `h / (P + 1)` of a degree-`P`
element of width `h`. -/
noncomputable def normalizedWavenumber (h : ℝ) (P : ℕ) (k : ℂ) : ℂ :=
  k * ((h / ((P : ℝ) + 1) : ℝ) : ℂ)

/-- Definitional equality for `normalizedWavenumber`. -/
theorem normalizedWavenumber_def (h : ℝ) (P : ℕ) :
    normalizedWavenumber h P = fun k : ℂ ↦ k * ((h / ((P : ℝ) + 1) : ℝ) : ℂ) := rfl

/-- Pointwise evaluation formula for `normalizedWavenumber`. -/
@[simp, grind =]
theorem normalizedWavenumber_apply (h : ℝ) (P : ℕ) (k : ℂ) :
    normalizedWavenumber h P k = k * ((h / ((P : ℝ) + 1) : ℝ) : ℂ) := rfl

end ModifiedWavenumber

/-! ### 2. Global Periodic/Bloch IBM Discretization Operator (Section 3.1, Eqs. (14)–(15)) -/

section GlobalBlochOperator

/-- Global `N`-element semi-discrete IBM operator on `Fin N × Fin (P + 1)` with Bloch-periodic
ghost boundary conditions `u₀ = exp(-2 i k T) u_N`, `u_{N+1} = exp(2 i k T) u₁`, local matrices
`(L, C, R)`, penalization parameter `η`, and pointwise solid mask `χ : Fin N → Fin (P + 1) → ℝ`. -/
noncomputable def ibmGlobalMatrix {N P : ℕ}
    (L C R : Matrix (Fin (P + 1)) (Fin (P + 1)) ℝ)
    (k T η : ℝ) (χ : Fin N → Fin (P + 1) → ℝ) :
    Matrix (Fin N × Fin (P + 1)) (Fin N × Fin (P + 1)) ℂ :=
  Matrix.of fun p q : Fin N × Fin (P + 1) ↦
    (if p.1 = q.1 then
      (C p.2 q.2 : ℂ) - (if p.2 = q.2 then ((χ p.1 p.2 / η : ℝ) : ℂ) else 0)
    else 0) +
    (if q.1.val + 1 = p.1.val then (L p.2 q.2 : ℂ) else 0) +
    (if p.1.val = 0 ∧ q.1.val = N - 1 then
      Complex.exp (-2 * Complex.I * (k : ℂ) * (T : ℂ)) * (L p.2 q.2 : ℂ)
    else 0) +
    (if p.1.val + 1 = q.1.val then (R p.2 q.2 : ℂ) else 0) +
    (if p.1.val = N - 1 ∧ q.1.val = 0 then
      Complex.exp (2 * Complex.I * (k : ℂ) * (T : ℂ)) * (R p.2 q.2 : ℂ)
    else 0)

/-- Definitional equality for `ibmGlobalMatrix`. -/
theorem ibmGlobalMatrix_def {N P : ℕ}
    (L C R : Matrix (Fin (P + 1)) (Fin (P + 1)) ℝ)
    (k T η : ℝ) (χ : Fin N → Fin (P + 1) → ℝ) :
    ibmGlobalMatrix L C R k T η χ =
      Matrix.of fun p q : Fin N × Fin (P + 1) ↦
        (if p.1 = q.1 then
          (C p.2 q.2 : ℂ) - (if p.2 = q.2 then ((χ p.1 p.2 / η : ℝ) : ℂ) else 0)
        else 0) +
        (if q.1.val + 1 = p.1.val then (L p.2 q.2 : ℂ) else 0) +
        (if p.1.val = 0 ∧ q.1.val = N - 1 then
          Complex.exp (-2 * Complex.I * (k : ℂ) * (T : ℂ)) * (L p.2 q.2 : ℂ)
        else 0) +
        (if p.1.val + 1 = q.1.val then (R p.2 q.2 : ℂ) else 0) +
        (if p.1.val = N - 1 ∧ q.1.val = 0 then
          Complex.exp (2 * Complex.I * (k : ℂ) * (T : ℂ)) * (R p.2 q.2 : ℂ)
        else 0) := rfl

/-- Entrywise evaluation formula for `ibmGlobalMatrix`. -/
@[simp, grind =]
theorem ibmGlobalMatrix_apply {N P : ℕ}
    (L C R : Matrix (Fin (P + 1)) (Fin (P + 1)) ℝ)
    (k T η : ℝ) (χ : Fin N → Fin (P + 1) → ℝ)
    (p q : Fin N × Fin (P + 1)) :
    ibmGlobalMatrix L C R k T η χ p q =
      (if p.1 = q.1 then
        (C p.2 q.2 : ℂ) - (if p.2 = q.2 then ((χ p.1 p.2 / η : ℝ) : ℂ) else 0)
      else 0) +
      (if q.1.val + 1 = p.1.val then (L p.2 q.2 : ℂ) else 0) +
      (if p.1.val = 0 ∧ q.1.val = N - 1 then
        Complex.exp (-2 * Complex.I * (k : ℂ) * (T : ℂ)) * (L p.2 q.2 : ℂ)
      else 0) +
      (if p.1.val + 1 = q.1.val then (R p.2 q.2 : ℂ) else 0) +
      (if p.1.val = N - 1 ∧ q.1.val = 0 then
        Complex.exp (2 * Complex.I * (k : ℂ) * (T : ℂ)) * (R p.2 q.2 : ℂ)
      else 0) := rfl

/-- For `N = 1` without penalization (`χ = 0`), `ibmGlobalMatrix` reduces to the single-element
Bloch operator `frElemMatrix L C R (2 * T) k`. -/
theorem ibmGlobalMatrix_one_zero_mask {P : ℕ}
    (L C R : Matrix (Fin (P + 1)) (Fin (P + 1)) ℝ) (k T η : ℝ) :
    ibmGlobalMatrix (N := 1) L C R k T η 0 =
      Matrix.of fun p q : Fin 1 × Fin (P + 1) ↦ frElemMatrix L C R (2 * T) k p.2 q.2 := by
  ext p q
  rcases p with ⟨n, i⟩
  rcases q with ⟨m, j⟩
  have hn : n = 0 := Fin.ext (by omega)
  have hm : m = 0 := Fin.ext (by omega)
  subst hn hm
  simp only [ibmGlobalMatrix_apply, Pi.zero_apply, zero_div, Complex.ofReal_zero, ite_self,
    sub_zero, Fin.val_zero, Nat.sub_self, ↓reduceIte, Nat.add_eq_left, one_ne_zero, and_self,
    Matrix.of_apply, frElemMatrix_apply]
  have h1 : -2 * Complex.I * (k : ℂ) * (T : ℂ) = -Complex.I * (k : ℂ) * ((2 * T : ℝ) : ℂ) := by
    push_cast; ring
  have h2 : 2 * Complex.I * (k : ℂ) * (T : ℂ) = Complex.I * (k : ℂ) * ((2 * T : ℝ) : ℂ) := by
    push_cast; ring
  rw [h1, h2]
  ring

/-- Block action `(ibmGlobalMatrix L C R k T η χ *ᵥ U) (n, i)` decomposed into diagonal,
left-neighbor (with ghost wrap-around at `n = 0`), and right-neighbor (with ghost wrap-around at
`n = N - 1`) contributions. -/
theorem ibmGlobalMatrix_mulVec_apply {N P : ℕ}
    (L C R : Matrix (Fin (P + 1)) (Fin (P + 1)) ℝ)
    (k T η : ℝ) (χ : Fin N → Fin (P + 1) → ℝ)
    (U : Fin N × Fin (P + 1) → ℂ) (n : Fin N) (i : Fin (P + 1)) :
    (ibmGlobalMatrix L C R k T η χ *ᵥ U) (n, i) =
      (∑ j : Fin (P + 1), (C i j : ℂ) * U (n, j)) -
        ((χ n i / η : ℝ) : ℂ) * U (n, i) +
      (∑ m : Fin N, if m.val + 1 = n.val then
        ∑ j : Fin (P + 1), (L i j : ℂ) * U (m, j) else 0) +
      (if n.val = 0 then
        Complex.exp (-2 * Complex.I * (k : ℂ) * (T : ℂ)) *
          ∑ m : Fin N, if m.val = N - 1 then
            ∑ j : Fin (P + 1), (L i j : ℂ) * U (m, j) else 0
      else 0) +
      (∑ m : Fin N, if n.val + 1 = m.val then
        ∑ j : Fin (P + 1), (R i j : ℂ) * U (m, j) else 0) +
      (if n.val = N - 1 then
        Complex.exp (2 * Complex.I * (k : ℂ) * (T : ℂ)) *
          ∑ m : Fin N, if m.val = 0 then
            ∑ j : Fin (P + 1), (R i j : ℂ) * U (m, j) else 0
      else 0) := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  have hsplit :
      (∑ m : Fin N, ∑ j : Fin (P + 1), ibmGlobalMatrix L C R k T η χ (n, i) (m, j) * U (m, j)) =
      (∑ m : Fin N, if n = m then
        (∑ j : Fin (P + 1), (C i j : ℂ) * U (m, j)) -
          ∑ j : Fin (P + 1), (if i = j then ((χ n i / η : ℝ) : ℂ) else 0) * U (m, j)
      else 0) +
      (∑ m : Fin N, if m.val + 1 = n.val then
        ∑ j : Fin (P + 1), (L i j : ℂ) * U (m, j) else 0) +
      (∑ m : Fin N, if n.val = 0 ∧ m.val = N - 1 then
        Complex.exp (-2 * Complex.I * (k : ℂ) * (T : ℂ)) *
          ∑ j : Fin (P + 1), (L i j : ℂ) * U (m, j)
      else 0) +
      (∑ m : Fin N, if n.val + 1 = m.val then
        ∑ j : Fin (P + 1), (R i j : ℂ) * U (m, j) else 0) +
      (∑ m : Fin N, if n.val = N - 1 ∧ m.val = 0 then
        Complex.exp (2 * Complex.I * (k : ℂ) * (T : ℂ)) *
          ∑ j : Fin (P + 1), (R i j : ℂ) * U (m, j)
      else 0) := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [ibmGlobalMatrix_apply, add_mul, ite_mul, zero_mul, sub_mul,
      Finset.sum_add_distrib]
    split_ifs <;> simp only [Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc,
      Finset.sum_const_zero, add_zero, zero_add]
  rw [hsplit]
  have hdiag :
      (∑ m : Fin N, if n = m then
        (∑ j : Fin (P + 1), (C i j : ℂ) * U (m, j)) -
          ∑ j : Fin (P + 1), (if i = j then ((χ n i / η : ℝ) : ℂ) else 0) * U (m, j)
      else 0) =
      (∑ j : Fin (P + 1), (C i j : ℂ) * U (n, j)) - ((χ n i / η : ℝ) : ℂ) * U (n, i) := by
    rw [Finset.sum_ite_eq]
    simp
  have htop :
      (∑ m : Fin N, if n.val = 0 ∧ m.val = N - 1 then
        Complex.exp (-2 * Complex.I * (k : ℂ) * (T : ℂ)) *
          ∑ j : Fin (P + 1), (L i j : ℂ) * U (m, j)
      else 0) =
      if n.val = 0 then
        Complex.exp (-2 * Complex.I * (k : ℂ) * (T : ℂ)) *
          ∑ m : Fin N, if m.val = N - 1 then
            ∑ j : Fin (P + 1), (L i j : ℂ) * U (m, j) else 0
      else 0 := by
    by_cases hn0 : n.val = 0
    · simp [hn0, Finset.mul_sum]
    · simp [hn0]
  have hbot :
      (∑ m : Fin N, if n.val = N - 1 ∧ m.val = 0 then
        Complex.exp (2 * Complex.I * (k : ℂ) * (T : ℂ)) *
          ∑ j : Fin (P + 1), (R i j : ℂ) * U (m, j)
      else 0) =
      if n.val = N - 1 then
        Complex.exp (2 * Complex.I * (k : ℂ) * (T : ℂ)) *
          ∑ m : Fin N, if m.val = 0 then
            ∑ j : Fin (P + 1), (R i j : ℂ) * U (m, j) else 0
      else 0 := by
    by_cases hnN : n.val = N - 1
    · simp [hnN, Finset.mul_sum]
    · simp [hnN]
  rw [hdiag, htop, hbot]

/-- Bloch-Floquet lift `n ↦ exp(i k n h) • v` of an elemental mode `v : Fin (P + 1) → ℂ` onto the
`N`-element mesh of cell width `h`. -/
noncomputable def blochLiftVec {N P : ℕ} (h k : ℝ) (v : Fin (P + 1) → ℂ) :
    Fin N × Fin (P + 1) → ℂ :=
  fun p ↦ Complex.exp (Complex.I * (k : ℂ) * ((p.1.val : ℝ) : ℂ) * (h : ℂ)) * v p.2

/-- Definitional equality for `blochLiftVec`. -/
theorem blochLiftVec_def {N P : ℕ} (h k : ℝ) (v : Fin (P + 1) → ℂ) :
    blochLiftVec (N := N) h k v =
      fun p ↦ Complex.exp (Complex.I * (k : ℂ) * ((p.1.val : ℝ) : ℂ) * (h : ℂ)) * v p.2 := rfl

/-- Pointwise evaluation formula for `blochLiftVec`. -/
@[simp, grind =]
theorem blochLiftVec_apply {N P : ℕ} (h k : ℝ) (v : Fin (P + 1) → ℂ)
    (p : Fin N × Fin (P + 1)) :
    blochLiftVec (N := N) h k v p =
      Complex.exp (Complex.I * (k : ℂ) * ((p.1.val : ℝ) : ℂ) * (h : ℂ)) * v p.2 := rfl

/-- In the unpenalized periodic domain (`χ = 0`, `2 * T = N * h`), `ibmGlobalMatrix` acts on
`blochLiftVec h k v` by applying `frElemMatrix L C R h k` blockwise. -/
theorem ibmGlobalMatrix_mulVec_blochWave {N P : ℕ} (hN : 0 < N)
    (L C R : Matrix (Fin (P + 1)) (Fin (P + 1)) ℝ)
    (h k T η : ℝ) (hT : 2 * T = (N : ℝ) * h) (v : Fin (P + 1) → ℂ) :
    ibmGlobalMatrix (N := N) L C R k T η 0 *ᵥ blochLiftVec h k v =
      blochLiftVec h k (frElemMatrix L C R h k *ᵥ v) := by
  ext ⟨n, i⟩
  rw [ibmGlobalMatrix_mulVec_apply, blochLiftVec_apply]
  have hTC : 2 * (T : ℂ) = ((N : ℝ) : ℂ) * (h : ℂ) := by
    have h1 : ((2 * T : ℝ) : ℂ) = (((N : ℝ) * h : ℝ) : ℂ) := congrArg Complex.ofReal hT
    push_cast at h1
    exact h1
  let e : Fin N → ℂ := fun m ↦ Complex.exp (Complex.I * (k : ℂ) * ((m.val : ℝ) : ℂ) * (h : ℂ))
  have hpull : ∀ (M : Matrix (Fin (P + 1)) (Fin (P + 1)) ℝ) (m : Fin N),
      (∑ j : Fin (P + 1), (M i j : ℂ) * blochLiftVec h k v (m, j)) =
        e m * ∑ j : Fin (P + 1), (M i j : ℂ) * v j := by
    intro M m
    simp only [blochLiftVec_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp [e]
    ring
  have he_prev : ∀ m : Fin N, m.val + 1 = n.val →
      e m = e n * Complex.exp (-Complex.I * (k : ℂ) * (h : ℂ)) := by
    intro m hm
    dsimp [e]
    rw [← Complex.exp_add]
    congr 1
    have hmc : ((n.val : ℝ) : ℂ) = ((m.val : ℝ) : ℂ) + 1 := by exact_mod_cast hm.symm
    calc
      Complex.I * (k : ℂ) * ((m.val : ℝ) : ℂ) * (h : ℂ)
        = Complex.I * (k : ℂ) * (((m.val : ℝ) : ℂ) + 1) * (h : ℂ) +
            -Complex.I * (k : ℂ) * (h : ℂ) := by ring
      _ = Complex.I * (k : ℂ) * ((n.val : ℝ) : ℂ) * (h : ℂ) +
            -Complex.I * (k : ℂ) * (h : ℂ) := by rw [← hmc]
  have he_next : ∀ m : Fin N, n.val + 1 = m.val →
      e m = e n * Complex.exp (Complex.I * (k : ℂ) * (h : ℂ)) := by
    intro m hm
    dsimp [e]
    rw [← Complex.exp_add]
    congr 1
    have hmc : ((m.val : ℝ) : ℂ) = ((n.val : ℝ) : ℂ) + 1 := by exact_mod_cast hm.symm
    calc
      Complex.I * (k : ℂ) * ((m.val : ℝ) : ℂ) * (h : ℂ)
        = Complex.I * (k : ℂ) * (((n.val : ℝ) : ℂ) + 1) * (h : ℂ) := by rw [hmc]
      _ = Complex.I * (k : ℂ) * ((n.val : ℝ) : ℂ) * (h : ℂ) +
            Complex.I * (k : ℂ) * (h : ℂ) := by ring
  have hL_term :
      (∑ m : Fin N, if m.val + 1 = n.val then
        ∑ j : Fin (P + 1), (L i j : ℂ) * blochLiftVec h k v (m, j) else 0) +
      (if n.val = 0 then
        Complex.exp (-2 * Complex.I * (k : ℂ) * (T : ℂ)) *
          ∑ m : Fin N, if m.val = N - 1 then
            ∑ j : Fin (P + 1), (L i j : ℂ) * blochLiftVec h k v (m, j) else 0
      else 0) =
      e n * (Complex.exp (-Complex.I * (k : ℂ) * (h : ℂ)) *
        ∑ j : Fin (P + 1), (L i j : ℂ) * v j) := by
    by_cases hn0 : n.val = 0
    · have hzero :
          (∑ m : Fin N, if m.val + 1 = n.val then
            ∑ j : Fin (P + 1), (L i j : ℂ) * blochLiftVec h k v (m, j) else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro m _
        have hne : ¬ (m.val + 1 = n.val) := by omega
        simp only [hne, ↓reduceIte]
      rw [hzero, zero_add]
      simp only [hn0, ↓reduceIte]
      have hex : ∃! m : Fin N, m.val = N - 1 :=
        ⟨⟨N - 1, Nat.sub_lt hN zero_lt_one⟩, rfl, fun m hm ↦ Fin.ext hm⟩
      rcases hex with ⟨mLast, hmLast, hmLastUniq⟩
      have hsumLast :
          (∑ m : Fin N, if m.val = N - 1 then
            ∑ j : Fin (P + 1), (L i j : ℂ) * blochLiftVec h k v (m, j) else 0) =
          ∑ j : Fin (P + 1), (L i j : ℂ) * blochLiftVec h k v (mLast, j) := by
        rw [Finset.sum_eq_single mLast]
        · simp only [hmLast, ↓reduceIte]
        · intro m _ hne
          have hm : ¬ (m.val = N - 1) := fun h ↦ hne (hmLastUniq m h)
          simp only [hm, ↓reduceIte]
        · intro hmem
          exact absurd (Finset.mem_univ mLast) hmem
      rw [hsumLast, hpull L mLast]
      have hen0 : e n = 1 := by
        simp [e, hn0]
      have hphase :
          Complex.exp (-2 * Complex.I * (k : ℂ) * (T : ℂ)) * e mLast =
          Complex.exp (-Complex.I * (k : ℂ) * (h : ℂ)) := by
        dsimp [e]
        rw [← Complex.exp_add]
        congr 1
        have hmN : ((mLast.val : ℝ) : ℂ) + 1 = ((N : ℝ) : ℂ) := by
          have hnat : mLast.val + 1 = N := by
            rw [hmLast]
            exact Nat.sub_add_cancel hN
          exact_mod_cast hnat
        calc
          -2 * Complex.I * (k : ℂ) * (T : ℂ) +
              Complex.I * (k : ℂ) * ((mLast.val : ℝ) : ℂ) * (h : ℂ)
            = -Complex.I * (k : ℂ) * (2 * (T : ℂ)) +
                Complex.I * (k : ℂ) * ((mLast.val : ℝ) : ℂ) * (h : ℂ) := by ring
          _ = -Complex.I * (k : ℂ) * (((N : ℝ) : ℂ) * (h : ℂ)) +
                Complex.I * (k : ℂ) * ((mLast.val : ℝ) : ℂ) * (h : ℂ) := by rw [hTC]
          _ = -Complex.I * (k : ℂ) * ((((mLast.val : ℝ) : ℂ) + 1) * (h : ℂ)) +
                Complex.I * (k : ℂ) * ((mLast.val : ℝ) : ℂ) * (h : ℂ) := by rw [hmN]
          _ = -Complex.I * (k : ℂ) * (h : ℂ) := by ring
      rw [hen0, one_mul, ← mul_assoc, hphase]
    · simp only [hn0, ↓reduceIte, add_zero]
      have hex : ∃! m : Fin N, m.val + 1 = n.val :=
        ⟨⟨n.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) n.isLt⟩,
          Nat.sub_add_cancel (Nat.pos_of_ne_zero hn0),
          fun m hm ↦ Fin.ext (by dsimp only; omega)⟩
      rcases hex with ⟨mPrev, hmPrev, hmPrevUniq⟩
      have hsumPrev :
          (∑ m : Fin N, if m.val + 1 = n.val then
            ∑ j : Fin (P + 1), (L i j : ℂ) * blochLiftVec h k v (m, j) else 0) =
          ∑ j : Fin (P + 1), (L i j : ℂ) * blochLiftVec h k v (mPrev, j) := by
        rw [Finset.sum_eq_single mPrev]
        · simp only [hmPrev, ↓reduceIte]
        · intro m _ hne
          have hm : ¬ (m.val + 1 = n.val) := fun h ↦ hne (hmPrevUniq m h)
          simp only [hm, ↓reduceIte]
        · intro hmem
          exact absurd (Finset.mem_univ mPrev) hmem
      rw [hsumPrev, hpull L mPrev, he_prev mPrev hmPrev, mul_assoc]
  have hR_term :
      (∑ m : Fin N, if n.val + 1 = m.val then
        ∑ j : Fin (P + 1), (R i j : ℂ) * blochLiftVec h k v (m, j) else 0) +
      (if n.val = N - 1 then
        Complex.exp (2 * Complex.I * (k : ℂ) * (T : ℂ)) *
          ∑ m : Fin N, if m.val = 0 then
            ∑ j : Fin (P + 1), (R i j : ℂ) * blochLiftVec h k v (m, j) else 0
      else 0) =
      e n * (Complex.exp (Complex.I * (k : ℂ) * (h : ℂ)) *
        ∑ j : Fin (P + 1), (R i j : ℂ) * v j) := by
    by_cases hnN : n.val = N - 1
    · have hzero :
          (∑ m : Fin N, if n.val + 1 = m.val then
            ∑ j : Fin (P + 1), (R i j : ℂ) * blochLiftVec h k v (m, j) else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro m _
        have hne : ¬ (n.val + 1 = m.val) := by omega
        simp only [hne, ↓reduceIte]
      rw [hzero, zero_add]
      simp only [hnN, ↓reduceIte]
      have hex : ∃! m : Fin N, m.val = 0 :=
        ⟨⟨0, hN⟩, rfl, fun m hm ↦ Fin.ext hm⟩
      rcases hex with ⟨mFirst, hmFirst, hmFirstUniq⟩
      have hsumFirst :
          (∑ m : Fin N, if m.val = 0 then
            ∑ j : Fin (P + 1), (R i j : ℂ) * blochLiftVec h k v (m, j) else 0) =
          ∑ j : Fin (P + 1), (R i j : ℂ) * blochLiftVec h k v (mFirst, j) := by
        rw [Finset.sum_eq_single mFirst]
        · simp only [hmFirst, ↓reduceIte]
        · intro m _ hne
          have hm : ¬ (m.val = 0) := fun h ↦ hne (hmFirstUniq m h)
          simp only [hm, ↓reduceIte]
        · intro hmem
          exact absurd (Finset.mem_univ mFirst) hmem
      rw [hsumFirst, hpull R mFirst]
      have hem0 : e mFirst = 1 := by
        simp [e, hmFirst]
      rw [hem0, one_mul]
      have hphase :
          Complex.exp (2 * Complex.I * (k : ℂ) * (T : ℂ)) =
          e n * Complex.exp (Complex.I * (k : ℂ) * (h : ℂ)) := by
        dsimp [e]
        rw [← Complex.exp_add]
        congr 1
        have hnN_cast : ((n.val : ℝ) : ℂ) + 1 = ((N : ℝ) : ℂ) := by
          have hnat : n.val + 1 = N := by
            rw [hnN]
            exact Nat.sub_add_cancel hN
          exact_mod_cast hnat
        calc
          2 * Complex.I * (k : ℂ) * (T : ℂ)
            = Complex.I * (k : ℂ) * (2 * (T : ℂ)) := by ring
          _ = Complex.I * (k : ℂ) * (((N : ℝ) : ℂ) * (h : ℂ)) := by rw [hTC]
          _ = Complex.I * (k : ℂ) * ((((n.val : ℝ) : ℂ) + 1) * (h : ℂ)) := by rw [hnN_cast]
          _ = Complex.I * (k : ℂ) * ((n.val : ℝ) : ℂ) * (h : ℂ) +
                Complex.I * (k : ℂ) * (h : ℂ) := by ring
      rw [hphase, mul_assoc]
    · simp only [hnN, ↓reduceIte, add_zero]
      have hex : ∃! m : Fin N, n.val + 1 = m.val :=
        ⟨⟨n.val + 1, by omega⟩, rfl, fun m hm ↦ Fin.ext hm.symm⟩
      rcases hex with ⟨mNext, hmNext, hmNextUniq⟩
      have hsumNext :
          (∑ m : Fin N, if n.val + 1 = m.val then
            ∑ j : Fin (P + 1), (R i j : ℂ) * blochLiftVec h k v (m, j) else 0) =
          ∑ j : Fin (P + 1), (R i j : ℂ) * blochLiftVec h k v (mNext, j) := by
        rw [Finset.sum_eq_single mNext]
        · simp only [hmNext, ↓reduceIte]
        · intro m _ hne
          have hm : ¬ (n.val + 1 = m.val) := fun h ↦ hne (hmNextUniq m h)
          simp only [hm, ↓reduceIte]
        · intro hmem
          exact absurd (Finset.mem_univ mNext) hmem
      rw [hsumNext, hpull R mNext, he_next mNext hmNext, mul_assoc]
  have hC_term :
      (∑ j : Fin (P + 1), (C i j : ℂ) * blochLiftVec h k v (n, j)) -
        (((0 : Fin N → Fin (P + 1) → ℝ) n i / η : ℝ) : ℂ) * blochLiftVec h k v (n, i) =
      e n * ∑ j : Fin (P + 1), (C i j : ℂ) * v j := by
    rw [hpull C n]
    simp only [Pi.zero_apply, zero_div, Complex.ofReal_zero, zero_mul, sub_zero]
  calc
    (∑ j : Fin (P + 1), (C i j : ℂ) * blochLiftVec h k v (n, j)) -
        (((0 : Fin N → Fin (P + 1) → ℝ) n i / η : ℝ) : ℂ) * blochLiftVec h k v (n, i) +
        (∑ m : Fin N, if m.val + 1 = n.val then
          ∑ j : Fin (P + 1), (L i j : ℂ) * blochLiftVec h k v (m, j) else 0) +
        (if n.val = 0 then
          Complex.exp (-2 * Complex.I * (k : ℂ) * (T : ℂ)) *
            ∑ m : Fin N, if m.val = N - 1 then
              ∑ j : Fin (P + 1), (L i j : ℂ) * blochLiftVec h k v (m, j) else 0
        else 0) +
        (∑ m : Fin N, if n.val + 1 = m.val then
          ∑ j : Fin (P + 1), (R i j : ℂ) * blochLiftVec h k v (m, j) else 0) +
        (if n.val = N - 1 then
          Complex.exp (2 * Complex.I * (k : ℂ) * (T : ℂ)) *
            ∑ m : Fin N, if m.val = 0 then
              ∑ j : Fin (P + 1), (R i j : ℂ) * blochLiftVec h k v (m, j) else 0
        else 0)
      = ((∑ j : Fin (P + 1), (C i j : ℂ) * blochLiftVec h k v (n, j)) -
          (((0 : Fin N → Fin (P + 1) → ℝ) n i / η : ℝ) : ℂ) * blochLiftVec h k v (n, i)) +
        ((∑ m : Fin N, if m.val + 1 = n.val then
          ∑ j : Fin (P + 1), (L i j : ℂ) * blochLiftVec h k v (m, j) else 0) +
        (if n.val = 0 then
          Complex.exp (-2 * Complex.I * (k : ℂ) * (T : ℂ)) *
            ∑ m : Fin N, if m.val = N - 1 then
              ∑ j : Fin (P + 1), (L i j : ℂ) * blochLiftVec h k v (m, j) else 0
        else 0)) +
        ((∑ m : Fin N, if n.val + 1 = m.val then
          ∑ j : Fin (P + 1), (R i j : ℂ) * blochLiftVec h k v (m, j) else 0) +
        (if n.val = N - 1 then
          Complex.exp (2 * Complex.I * (k : ℂ) * (T : ℂ)) *
            ∑ m : Fin N, if m.val = 0 then
              ∑ j : Fin (P + 1), (R i j : ℂ) * blochLiftVec h k v (m, j) else 0
        else 0)) := by ring
    _ = e n * ∑ j : Fin (P + 1), (C i j : ℂ) * v j +
        e n * (Complex.exp (-Complex.I * (k : ℂ) * (h : ℂ)) *
          ∑ j : Fin (P + 1), (L i j : ℂ) * v j) +
        e n * (Complex.exp (Complex.I * (k : ℂ) * (h : ℂ)) *
          ∑ j : Fin (P + 1), (R i j : ℂ) * v j) := by rw [hC_term, hL_term, hR_term]
    _ = e n * ((frElemMatrix L C R h k *ᵥ v) i) := by
        rw [Matrix.mulVec, dotProduct]
        simp only [frElemMatrix_apply, add_mul, mul_assoc,
          Finset.sum_add_distrib, ← Finset.mul_sum]
        ring

/-- Every elemental eigenpair `(lam, v)` of `frElemMatrix L C R h k` lifts via `blochLiftVec h k`
to an eigenpair of the unpenalized global operator `ibmGlobalMatrix L C R k T η 0`. -/
theorem ibmGlobalMatrix_eigenvector_of_elem {N P : ℕ} (hN : 0 < N)
    (L C R : Matrix (Fin (P + 1)) (Fin (P + 1)) ℝ)
    (h k T η : ℝ) (hT : 2 * T = (N : ℝ) * h)
    {v : Fin (P + 1) → ℂ} {lam : ℂ}
    (hEig : frElemMatrix L C R h k *ᵥ v = lam • v) :
    ibmGlobalMatrix (N := N) L C R k T η 0 *ᵥ blochLiftVec h k v =
      lam • blochLiftVec h k v := by
  rw [ibmGlobalMatrix_mulVec_blochWave hN L C R h k T η hT v, hEig]
  ext ⟨n, i⟩
  simp only [blochLiftVec_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Bloch-zone periodicity of `ibmGlobalMatrix`: shifting the wavenumber `k` by `m * π / T`
(`m : ℤ`, `T ≠ 0`) leaves `ibmGlobalMatrix L C R k T η χ` unchanged, explaining why secondary
global modes arise as shifted replicas across the `N` elements. -/
theorem ibmGlobalMatrix_periodic_wavenumber {N P : ℕ}
    (L C R : Matrix (Fin (P + 1)) (Fin (P + 1)) ℝ)
    (k T η : ℝ) (hT : T ≠ 0) (m : ℤ) (χ : Fin N → Fin (P + 1) → ℝ) :
    ibmGlobalMatrix L C R (k + (m : ℝ) * Real.pi / T) T η χ =
      ibmGlobalMatrix L C R k T η χ := by
  have hTc : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT
  have hneg :
      Complex.exp (-2 * Complex.I * ((k + (m : ℝ) * Real.pi / T : ℝ) : ℂ) * (T : ℂ)) =
        Complex.exp (-2 * Complex.I * (k : ℂ) * (T : ℂ)) := by
    have harg :
        -2 * Complex.I * ((k + (m : ℝ) * Real.pi / T : ℝ) : ℂ) * (T : ℂ) =
          -2 * Complex.I * (k : ℂ) * (T : ℂ) + (-m : ℤ) * (2 * Real.pi * Complex.I) := by
      push_cast
      field_simp [hTc]
      ring
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hpos :
      Complex.exp (2 * Complex.I * ((k + (m : ℝ) * Real.pi / T : ℝ) : ℂ) * (T : ℂ)) =
        Complex.exp (2 * Complex.I * (k : ℂ) * (T : ℂ)) := by
    have harg :
        2 * Complex.I * ((k + (m : ℝ) * Real.pi / T : ℝ) : ℂ) * (T : ℂ) =
          2 * Complex.I * (k : ℂ) * (T : ℂ) + (m : ℤ) * (2 * Real.pi * Complex.I) := by
      push_cast
      field_simp [hTc]
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  ext p q
  simp only [ibmGlobalMatrix_apply, hneg, hpos]

end GlobalBlochOperator

/-! ### 3. Solid Ratio, Wavenumber Rescaling, and IBM Dissipation Subtraction (Section 3.3) -/

section SemiDiscreteIBM

/-- Width `Δ = Z * h` of a solid region spanning `Z` elements of uniform width `h`. -/
def solidWidth1D (Z : ℕ) (h : ℝ) : ℝ :=
  (Z : ℝ) * h

/-- Definitional equality for `solidWidth1D`. -/
theorem solidWidth1D_def (Z : ℕ) :
    solidWidth1D Z = fun h : ℝ ↦ (Z : ℝ) * h := rfl

/-- Pointwise evaluation formula for `solidWidth1D`. -/
@[simp, grind =]
theorem solidWidth1D_apply (Z : ℕ) (h : ℝ) :
    solidWidth1D Z h = (Z : ℝ) * h := rfl

/-- Ratio `r = Z / N` of solid elements `Z` to total elements `N`. -/
noncomputable def solidRatio1D (Z N : ℕ) : ℝ :=
  (Z : ℝ) / (N : ℝ)

/-- Definitional equality for `solidRatio1D`. -/
theorem solidRatio1D_def :
    solidRatio1D = fun Z N : ℕ ↦ (Z : ℝ) / (N : ℝ) := rfl

/-- Pointwise evaluation formula for `solidRatio1D`. -/
@[simp, grind =]
theorem solidRatio1D_apply (Z N : ℕ) :
    solidRatio1D Z N = (Z : ℝ) / (N : ℝ) := rfl

/-- Consistency `r = Δ / (N * h)` for nonzero cell width `h ≠ 0`. -/
theorem solidRatio1D_eq_width_div (Z N : ℕ) {h : ℝ} (hh : h ≠ 0) :
    solidRatio1D Z N = solidWidth1D Z h / ((N : ℝ) * h) := by
  rw [solidRatio1D_apply, solidWidth1D_apply]
  field_simp [hh]

/-- Bounds `0 ≤ solidRatio1D Z N ≤ 1` whenever `Z ≤ N`. -/
theorem solidRatio1D_bounds {Z N : ℕ} (hZN : Z ≤ N) :
    0 ≤ solidRatio1D Z N ∧ solidRatio1D Z N ≤ 1 := by
  rw [solidRatio1D_apply]
  refine ⟨div_nonneg (Nat.cast_nonneg Z) (Nat.cast_nonneg N), ?_⟩
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · exact (div_le_one (Nat.cast_pos.mpr hN)).mpr (Nat.cast_le.mpr hZN)

/-- Fluid-region rescaled wavenumber `k̂ = k / (1 - r)` accounting for the shortened fluid domain
fraction `1 - r`. -/
noncomputable def rescaledWavenumber (r k : ℝ) : ℝ :=
  k / (1 - r)

/-- Definitional equality for `rescaledWavenumber`. -/
theorem rescaledWavenumber_def :
    rescaledWavenumber = fun r k : ℝ ↦ k / (1 - r) := rfl

/-- Pointwise evaluation formula for `rescaledWavenumber`. -/
@[simp, grind =]
theorem rescaledWavenumber_apply (r k : ℝ) :
    rescaledWavenumber r k = k / (1 - r) := rfl

/-- Consistency with the unpenalized advection equation (`r = 0`): `rescaledWavenumber 0 k = k`. -/
theorem rescaledWavenumber_zero_ratio (k : ℝ) :
    rescaledWavenumber 0 k = k := by
  simp [rescaledWavenumber_apply]

/-- Presence of a non-trivial solid region (`0 < r < 1`) strictly increases positive initial
wavenumbers (`k < k / (1 - r)`). -/
theorem lt_rescaledWavenumber {r k : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hk : 0 < k) :
    k < rescaledWavenumber r k := by
  rw [rescaledWavenumber_apply, lt_div_iff₀ (by linarith)]
  nlinarith

/-- IBM-induced dissipation `γ_IBM = Im(k*(0)) * h / (P + 1)` evaluated at zero wavenumber `k = 0`.
-/
noncomputable def ibmInducedDissipation (h : ℝ) (P : ℕ) (kStarZero : ℂ) : ℝ :=
  kStarZero.im * h / ((P : ℝ) + 1)

/-- Definitional equality for `ibmInducedDissipation`. -/
theorem ibmInducedDissipation_def (h : ℝ) (P : ℕ) :
    ibmInducedDissipation h P = fun kStarZero : ℂ ↦ kStarZero.im * h / ((P : ℝ) + 1) := rfl

/-- Pointwise evaluation formula for `ibmInducedDissipation`. -/
@[simp, grind =]
theorem ibmInducedDissipation_apply (h : ℝ) (P : ℕ) (kStarZero : ℂ) :
    ibmInducedDissipation h P kStarZero = kStarZero.im * h / ((P : ℝ) + 1) := rfl

/-- Residual scheme dissipation `γ_FR* = γ - γ_IBM` obtained after subtracting the constant
IBM-induced dissipation from the total dissipation `γ`. -/
def schemeDissipation (γ γIBM : ℝ) : ℝ :=
  γ - γIBM

/-- Definitional equality for `schemeDissipation`. -/
theorem schemeDissipation_def :
    schemeDissipation = fun γ γIBM : ℝ ↦ γ - γIBM := rfl

/-- Pointwise evaluation formula for `schemeDissipation`. -/
@[simp, grind =]
theorem schemeDissipation_apply (γ γIBM : ℝ) :
    schemeDissipation γ γIBM = γ - γIBM := rfl

/-- Exact decomposition `γ = γ_IBM + γ_FR*` for `γ_IBM = ibmInducedDissipation h P kStarZero`. -/
theorem ibmInducedDissipation_add_schemeDissipation (γ h : ℝ) (P : ℕ) (kStarZero : ℂ) :
    ibmInducedDissipation h P kStarZero +
      schemeDissipation γ (ibmInducedDissipation h P kStarZero) = γ := by
  rw [schemeDissipation_apply]
  ring

/-- Action of `ibmGlobalMatrix` at zero wavenumber `k = 0` on the constant global state
`U_const = 1`: because `(L + C + R) *ᵥ 1 = 0`, the spatial FR contribution vanishes identically
and only the pure IBM damping `-(χ n i / η)` remains. -/
theorem ibmGlobalMatrix_mulVec_const_zero_wavenumber {N P : ℕ} (hN : 0 < N)
    (h : ℝ) (gL gR : ℝ[X]) (c lam : ℝ) {r : Fin (P + 1) → ℝ} (hr : Function.Injective r)
    (T η : ℝ) (χ : Fin N → Fin (P + 1) → ℝ) (n : Fin N) (i : Fin (P + 1)) :
    (ibmGlobalMatrix (N := N) (frLocalL h gL c lam r) (frLocalC h gL gR c lam r)
        (frLocalR h gR c lam r) 0 T η χ *ᵥ fun _ ↦ (1 : ℂ)) (n, i) =
      -((χ n i / η : ℝ) : ℂ) := by
  rw [ibmGlobalMatrix_mulVec_apply]
  simp only [mul_one, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul]
  have hL_sum :
      (∑ m : Fin N, if m.val + 1 = n.val then
        ∑ j : Fin (P + 1), (frLocalL h gL c lam r i j : ℂ) else 0) +
      (if n.val = 0 then
        ∑ m : Fin N, if m.val = N - 1 then
          ∑ j : Fin (P + 1), (frLocalL h gL c lam r i j : ℂ) else 0
      else 0) =
      ∑ j : Fin (P + 1), (frLocalL h gL c lam r i j : ℂ) := by
    by_cases hn0 : n.val = 0
    · have hzero :
          (∑ m : Fin N, if m.val + 1 = n.val then
            ∑ j : Fin (P + 1), (frLocalL h gL c lam r i j : ℂ) else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro m _
        have hne : ¬ (m.val + 1 = n.val) := by omega
        simp only [hne, ↓reduceIte]
      rw [hzero, zero_add]
      simp only [hn0, ↓reduceIte]
      have hex : ∃! m : Fin N, m.val = N - 1 :=
        ⟨⟨N - 1, Nat.sub_lt hN zero_lt_one⟩, rfl, fun m hm ↦ Fin.ext hm⟩
      rcases hex with ⟨mLast, hmLast, hmLastUniq⟩
      rw [Finset.sum_eq_single mLast]
      · simp only [hmLast, ↓reduceIte]
      · intro m _ hne
        have hm : ¬ (m.val = N - 1) := fun h ↦ hne (hmLastUniq m h)
        simp only [hm, ↓reduceIte]
      · intro hmem
        exact absurd (Finset.mem_univ mLast) hmem
    · simp only [hn0, ↓reduceIte, add_zero]
      have hex : ∃! m : Fin N, m.val + 1 = n.val :=
        ⟨⟨n.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) n.isLt⟩,
          Nat.sub_add_cancel (Nat.pos_of_ne_zero hn0),
          fun m hm ↦ Fin.ext (by dsimp only; omega)⟩
      rcases hex with ⟨mPrev, hmPrev, hmPrevUniq⟩
      rw [Finset.sum_eq_single mPrev]
      · simp only [hmPrev, ↓reduceIte]
      · intro m _ hne
        have hm : ¬ (m.val + 1 = n.val) := fun h ↦ hne (hmPrevUniq m h)
        simp only [hm, ↓reduceIte]
      · intro hmem
        exact absurd (Finset.mem_univ mPrev) hmem
  have hR_sum :
      (∑ m : Fin N, if n.val + 1 = m.val then
        ∑ j : Fin (P + 1), (frLocalR h gR c lam r i j : ℂ) else 0) +
      (if n.val = N - 1 then
        ∑ m : Fin N, if m.val = 0 then
          ∑ j : Fin (P + 1), (frLocalR h gR c lam r i j : ℂ) else 0
      else 0) =
      ∑ j : Fin (P + 1), (frLocalR h gR c lam r i j : ℂ) := by
    by_cases hnN : n.val = N - 1
    · have hzero :
          (∑ m : Fin N, if n.val + 1 = m.val then
            ∑ j : Fin (P + 1), (frLocalR h gR c lam r i j : ℂ) else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro m _
        have hne : ¬ (n.val + 1 = m.val) := by omega
        simp only [hne, ↓reduceIte]
      rw [hzero, zero_add]
      simp only [hnN, ↓reduceIte]
      have hex : ∃! m : Fin N, m.val = 0 := ⟨⟨0, hN⟩, rfl, fun m hm ↦ Fin.ext hm⟩
      rcases hex with ⟨mFirst, hmFirst, hmFirstUniq⟩
      rw [Finset.sum_eq_single mFirst]
      · simp only [hmFirst, ↓reduceIte]
      · intro m _ hne
        have hm : ¬ (m.val = 0) := fun h ↦ hne (hmFirstUniq m h)
        simp only [hm, ↓reduceIte]
      · intro hmem
        exact absurd (Finset.mem_univ mFirst) hmem
    · simp only [hnN, ↓reduceIte, add_zero]
      have hex : ∃! m : Fin N, n.val + 1 = m.val :=
        ⟨⟨n.val + 1, by omega⟩, rfl, fun m hm ↦ Fin.ext hm.symm⟩
      rcases hex with ⟨mNext, hmNext, hmNextUniq⟩
      rw [Finset.sum_eq_single mNext]
      · simp only [hmNext, ↓reduceIte]
      · intro m _ hne
        have hm : ¬ (n.val + 1 = m.val) := fun h ↦ hne (hmNextUniq m h)
        simp only [hm, ↓reduceIte]
      · intro hmem
        exact absurd (Finset.mem_univ mNext) hmem
  have hLCR_zero :
      (∑ j : Fin (P + 1), (frLocalL h gL c lam r i j : ℂ)) +
      (∑ j : Fin (P + 1), (frLocalC h gL gR c lam r i j : ℂ)) +
      (∑ j : Fin (P + 1), (frLocalR h gR c lam r i j : ℂ)) = 0 := by
    have hreal := congrArg (fun w : Fin (P + 1) → ℝ ↦ w i)
      (frLocalL_add_frLocalC_add_frLocalR_mulVec_one h gL gR c lam hr)
    simp only [Pi.zero_apply, Matrix.mulVec, dotProduct, mul_one, Matrix.add_apply,
      Finset.sum_add_distrib] at hreal
    have hcast :
        (((∑ j : Fin (P + 1), frLocalL h gL c lam r i j) +
          (∑ j : Fin (P + 1), frLocalC h gL gR c lam r i j) +
          (∑ j : Fin (P + 1), frLocalR h gR c lam r i j) : ℝ) : ℂ) = 0 := by
      exact_mod_cast hreal
    simpa [Complex.ofReal_add, Complex.ofReal_sum] using hcast
  calc
    (∑ j : Fin (P + 1), (frLocalC h gL gR c lam r i j : ℂ)) - ((χ n i / η : ℝ) : ℂ) +
        (∑ m : Fin N, if m.val + 1 = n.val then
          ∑ j : Fin (P + 1), (frLocalL h gL c lam r i j : ℂ) else 0) +
        (if n.val = 0 then
          ∑ m : Fin N, if m.val = N - 1 then
            ∑ j : Fin (P + 1), (frLocalL h gL c lam r i j : ℂ) else 0
        else 0) +
        (∑ m : Fin N, if n.val + 1 = m.val then
          ∑ j : Fin (P + 1), (frLocalR h gR c lam r i j : ℂ) else 0) +
        (if n.val = N - 1 then
          ∑ m : Fin N, if m.val = 0 then
            ∑ j : Fin (P + 1), (frLocalR h gR c lam r i j : ℂ) else 0
        else 0)
      = (∑ j : Fin (P + 1), (frLocalC h gL gR c lam r i j : ℂ)) - ((χ n i / η : ℝ) : ℂ) +
          ((∑ m : Fin N, if m.val + 1 = n.val then
              ∑ j : Fin (P + 1), (frLocalL h gL c lam r i j : ℂ) else 0) +
            (if n.val = 0 then
              ∑ m : Fin N, if m.val = N - 1 then
                ∑ j : Fin (P + 1), (frLocalL h gL c lam r i j : ℂ) else 0
            else 0)) +
          ((∑ m : Fin N, if n.val + 1 = m.val then
              ∑ j : Fin (P + 1), (frLocalR h gR c lam r i j : ℂ) else 0) +
            (if n.val = N - 1 then
              ∑ m : Fin N, if m.val = 0 then
                ∑ j : Fin (P + 1), (frLocalR h gR c lam r i j : ℂ) else 0
            else 0)) := by ring
    _ = (∑ j : Fin (P + 1), (frLocalC h gL gR c lam r i j : ℂ)) - ((χ n i / η : ℝ) : ℂ) +
          (∑ j : Fin (P + 1), (frLocalL h gL c lam r i j : ℂ)) +
          (∑ j : Fin (P + 1), (frLocalR h gR c lam r i j : ℂ)) := by
          rw [hL_sum, hR_sum]
    _ = ((∑ j : Fin (P + 1), (frLocalL h gL c lam r i j : ℂ)) +
          (∑ j : Fin (P + 1), (frLocalC h gL gR c lam r i j : ℂ)) +
          (∑ j : Fin (P + 1), (frLocalR h gR c lam r i j : ℂ))) -
          ((χ n i / η : ℝ) : ℂ) := by ring
    _ = -((χ n i / η : ℝ) : ℂ) := by rw [hLCR_zero, zero_sub]

/-- Pure IBM short-term dissipation at `k = 0`: on the constant initial state `uConst = 1` with `Z`
solid elements (`Z ≤ N`, `0 < N`), `shortTermDiffusionExact` of `ibmGlobalMatrix` at `k = 0`
equals `-(h / (c * (P + 1))) * (solidRatio1D Z N / η)`. -/
theorem shortTermDiffusionExact_ibmGlobalMatrix_const_zero_wavenumber {N P Z : ℕ}
    (hN : 0 < N) (hZN : Z ≤ N)
    (h : ℝ) {c : ℝ} (hc : c ≠ 0) (lam : ℝ)
    (gL gR : ℝ[X]) {r : Fin (P + 1) → ℝ} (hr : Function.Injective r)
    (T η : ℝ) :
    let χ : Fin N → Fin (P + 1) → ℝ := fun n _ ↦ if n.val < Z then 1 else 0
    let uConst : EuclideanSpace ℂ (Fin N × Fin (P + 1)) := WithLp.toLp 2 (fun _ ↦ (1 : ℂ))
    shortTermDiffusionExact h c P
        (ibmGlobalMatrix (N := N) (frLocalL h gL c lam r) (frLocalC h gL gR c lam r)
          (frLocalR h gR c lam r) 0 T η χ)
        uConst =
      -(h / (c * ((P : ℝ) + 1))) * (solidRatio1D Z N / η) := by
  intro χ uConst
  have hnorm_sq : ‖uConst‖ ^ 2 = (N : ℝ) * ((P : ℝ) + 1) := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [uConst, Fintype.card_prod]
  have hinner_re :
      (⟪uConst,
        (ibmGlobalMatrix (N := N) (frLocalL h gL c lam r) (frLocalC h gL gR c lam r)
          (frLocalR h gR c lam r) 0 T η χ).toEuclideanLin uConst⟫_ℂ).re =
      -((Z : ℝ) * ((P : ℝ) + 1) / η) := by
    rw [PiLp.inner_apply, Complex.re_sum]
    have hterm : ∀ p : Fin N × Fin (P + 1),
        (inner ℂ (uConst p)
          (((ibmGlobalMatrix (N := N) (frLocalL h gL c lam r) (frLocalC h gL gR c lam r)
            (frLocalR h gR c lam r) 0 T η χ).toEuclideanLin uConst) p)).re =
        -(χ p.1 p.2 / η) := by
      intro ⟨n, i⟩
      have hact :
          ((ibmGlobalMatrix (N := N) (frLocalL h gL c lam r) (frLocalC h gL gR c lam r)
            (frLocalR h gR c lam r) 0 T η χ).toEuclideanLin uConst) (n, i) =
          -((χ n i / η : ℝ) : ℂ) := by
        simpa [uConst, Matrix.toLpLin_apply] using
          ibmGlobalMatrix_mulVec_const_zero_wavenumber hN h gL gR c lam hr T η χ n i
      rw [hact]
      simp [uConst]
    simp_rw [hterm, Fintype.sum_prod_type]
    have hsumZ : (∑ n : Fin N, if n.val < Z then (1 : ℝ) else 0) = (Z : ℝ) := by
      have hcard : (Finset.univ.filter fun n : Fin N ↦ n.val < Z).card = Z := by
        have hbij : Finset.univ.filter (fun n : Fin N ↦ n.val < Z) =
            (Finset.range Z).attach.image fun x ↦
              ⟨x.1, lt_of_lt_of_le (Finset.mem_range.mp x.2) hZN⟩ := by
          ext n
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_attach]
          constructor
          · intro hn
            exact ⟨⟨n.val, Finset.mem_range.mpr hn⟩, Fin.ext rfl⟩
          · rintro ⟨⟨k, hk⟩, rfl⟩
            exact Finset.mem_range.mp hk
        rw [hbij, Finset.card_image_of_injective, Finset.card_attach, Finset.card_range]
        intro a b hab
        exact Subtype.ext (congrArg Fin.val hab)
      rw [← Finset.sum_filter]
      simp [hcard]
    have hinner_n : ∀ n : Fin N,
        (∑ _i : Fin (P + 1), -(χ n _i / η)) =
          -((P : ℝ) + 1) * ((if n.val < Z then (1 : ℝ) else 0) / η) := by
      intro n
      simp only [χ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_add, Nat.cast_one]
      ring
    simp_rw [hinner_n, ← Finset.mul_sum, ← Finset.sum_div, hsumZ]
    ring
  rw [shortTermDiffusionExact_apply, complexRayleighQuotient_re_eq, hinner_re, hnorm_sq,
    solidRatio1D_apply]
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hPne : (P : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hc, hNne, hPne]

/-- Exact loop characteristic equation for the `P = 0` upwind (`lam = 1`, `0 < c`) global IBM
operator with `N` elements and `Z` solid elements (`χ n 0 = 1` for `n < Z`, `0` otherwise):
any nonzero eigenvector with eigenvalue `μ ∉ {-c/h, -(c/h + 1/η)}` satisfies
`((c / h) / (c / h + μ)) ^ (N - Z) * ((c / h) / (c / h + 1 / η + μ)) ^ Z = exp(2 i k T)`. -/
theorem upwindP0_global_loop_dispersion {N Z : ℕ} (hN : 2 ≤ N) (hZN : Z ≤ N)
    {h c η : ℝ} (hh : 0 < h) (hc : 0 < c) (k T : ℝ)
    {U : Fin N × Fin 1 → ℂ} (hU : U ≠ 0) {μ : ℂ}
    (hFluid : (c / h : ℂ) + μ ≠ 0)
    (hSolid : (c / h : ℂ) + 1 / (η : ℂ) + μ ≠ 0)
    (hEig :
      ibmGlobalMatrix (N := N)
        (frLocalL h (radauLeftPoly 0) c 1 (gaussSolutionNodes 0))
        (frLocalC h (radauLeftPoly 0) (radauRightPoly 0) c 1 (gaussSolutionNodes 0))
        (frLocalR h (radauRightPoly 0) c 1 (gaussSolutionNodes 0))
        k T η (fun n _ ↦ if n.val < Z then 1 else 0) *ᵥ U = μ • U) :
    ((c / h : ℂ) / ((c / h : ℂ) + μ)) ^ (N - Z) *
      ((c / h : ℂ) / ((c / h : ℂ) + 1 / (η : ℂ) + μ)) ^ Z =
      Complex.exp (2 * Complex.I * (k : ℂ) * (T : ℂ)) := by
  let a : ℂ := (c / h : ℂ)
  have ha : a ≠ 0 := by
    dsimp [a]
    exact div_ne_zero (Complex.ofReal_ne_zero.mpr hc.ne') (Complex.ofReal_ne_zero.mpr hh.ne')
  let f : ℕ → ℂ := fun m ↦ if hm : m < N then U (⟨m, hm⟩, 0) else 0
  have hf_eq : ∀ (k : ℕ) (hk : k < N), f k = U (⟨k, hk⟩, 0) := fun k hk ↦ by
    dsimp [f]
    simp only [hk, ↓reduceDIte]
  have hsum1 : ∀ g : Fin (0 + 1) → ℂ, (∑ j : Fin (0 + 1), g j) = g 0 := fun g ↦
    Finset.sum_eq_single 0 (fun j _ hj ↦ absurd (Fin.ext (by omega)) hj)
      (fun hmem ↦ absurd (Finset.mem_univ 0) hmem)
  have hrow0 :
      Complex.exp (-2 * Complex.I * (k : ℂ) * (T : ℂ)) * a * f (N - 1) =
        (a + (if 0 < Z then 1 / (η : ℂ) else 0) + μ) * f 0 := by
    have h0 := congrArg (fun w : Fin N × Fin 1 → ℂ ↦ w (⟨0, by omega⟩, 0)) hEig
    rw [ibmGlobalMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul,
      frLocalR_eq_zero_of_upwind h _ hc.le _] at h0
    simp_rw [hsum1] at h0
    simp only [Matrix.zero_apply, Complex.ofReal_zero, zero_mul, ite_self,
      Finset.sum_const_zero, mul_zero, ↓reduceIte, zero_add] at h0
    rw [frLocalC_zero_upwind h hc.le, frLocalL_zero_upwind h hc.le] at h0
    have hno_prev : ∀ m : Fin N, ¬ (m.val + 1 = 0) := fun _ hm ↦ by omega
    simp only [hno_prev, ↓reduceIte, Finset.sum_const_zero] at h0
    have hex : ∃! m : Fin N, m.val = N - 1 :=
      ⟨⟨N - 1, by omega⟩, rfl, fun m hm ↦ Fin.ext hm⟩
    rcases hex with ⟨mLast, hmLast, hmLastUniq⟩
    have hsumLast :
        (∑ m : Fin N, if m.val = N - 1 then
          ((c / h : ℝ) : ℂ) * U (m, 0) else 0) =
        ((c / h : ℝ) : ℂ) * f (N - 1) := by
      rw [Finset.sum_eq_single mLast]
      · simp only [hmLast, ↓reduceIte]
        have hmProd : (mLast, (0 : Fin 1)) = (⟨N - 1, by omega⟩, 0) :=
          Prod.ext (Fin.ext hmLast) rfl
        rw [hmProd, hf_eq (N - 1) (by omega)]
      · intro m _ hne
        have hm : ¬ (m.val = N - 1) := fun h ↦ hne (hmLastUniq m h)
        simp only [hm, ↓reduceIte]
      · intro hmem
        exact absurd (Finset.mem_univ mLast) hmem
    rw [hsumLast] at h0
    have hf0 : U (⟨0, by omega⟩, 0) = f 0 := (hf_eq 0 (by omega)).symm
    rw [hf0] at h0
    have hchi :
        (((if (0 : ℕ) < Z then (1 : ℝ) else 0) / η : ℝ) : ℂ) =
          if 0 < Z then 1 / (η : ℂ) else 0 := by
      split_ifs <;> simp
    rw [hchi] at h0
    dsimp [a]
    push_cast at h0 ⊢
    by_cases hZ0 : 0 < Z
    · simp only [hZ0, ↓reduceIte, div_eq_mul_inv, one_mul, add_zero] at h0 ⊢
      linear_combination h0
    · simp only [hZ0, ↓reduceIte, div_eq_mul_inv, add_zero, sub_zero, zero_mul] at h0 ⊢
      linear_combination h0
  have hrow_step : ∀ m : ℕ, m + 1 < N →
      a * f m = (a + (if m + 1 < Z then 1 / (η : ℂ) else 0) + μ) * f (m + 1) := by
    intro m hm
    have hm1 := congrArg (fun w : Fin N × Fin 1 → ℂ ↦ w (⟨m + 1, hm⟩, 0)) hEig
    rw [ibmGlobalMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul,
      frLocalR_eq_zero_of_upwind h _ hc.le _] at hm1
    simp_rw [hsum1] at hm1
    simp only [Matrix.zero_apply, Complex.ofReal_zero, zero_mul, ite_self,
      Finset.sum_const_zero, mul_zero] at hm1
    rw [frLocalC_zero_upwind h hc.le, frLocalL_zero_upwind h hc.le] at hm1
    have hne0 : ¬ (m + 1 = 0) := by omega
    simp only [hne0, ↓reduceIte, add_zero] at hm1
    have hex : ∃! q : Fin N, q.val + 1 = m + 1 :=
      ⟨⟨m, by omega⟩, rfl, fun q hq ↦ Fin.ext (by dsimp only; omega)⟩
    rcases hex with ⟨qPrev, hqPrev, hqPrevUniq⟩
    have hsumPrev :
        (∑ q : Fin N, if q.val + 1 = m + 1 then
          ((c / h : ℝ) : ℂ) * U (q, 0) else 0) =
        ((c / h : ℝ) : ℂ) * f m := by
      rw [Finset.sum_eq_single qPrev]
      · simp only [hqPrev, ↓reduceIte]
        have hqProd : (qPrev, (0 : Fin 1)) = (⟨m, by omega⟩, 0) :=
          Prod.ext (Fin.ext (by dsimp only; omega)) rfl
        rw [hqProd, hf_eq m (by omega)]
      · intro q _ hne
        have hq : ¬ (q.val + 1 = m + 1) := fun h ↦ hne (hqPrevUniq q h)
        simp only [hq, ↓reduceIte]
      · intro hmem
        exact absurd (Finset.mem_univ qPrev) hmem
    rw [hsumPrev] at hm1
    have hfm1 : U (⟨m + 1, hm⟩, 0) = f (m + 1) := (hf_eq (m + 1) hm).symm
    rw [hfm1] at hm1
    have hchi :
        (((if m + 1 < Z then (1 : ℝ) else 0) / η : ℝ) : ℂ) =
          if m + 1 < Z then 1 / (η : ℂ) else 0 := by
      split_ifs <;> simp
    rw [hchi] at hm1
    dsimp [a]
    push_cast at hm1 ⊢
    by_cases hmZ : m + 1 < Z
    · simp only [hmZ, ↓reduceIte, div_eq_mul_inv, one_mul] at hm1 ⊢
      linear_combination hm1
    · simp only [hmZ, ↓reduceIte, div_eq_mul_inv, add_zero, sub_zero, zero_mul] at hm1 ⊢
      linear_combination hm1
  let rSol : ℂ := a / (a + 1 / (η : ℂ) + μ)
  let rFlu : ℂ := a / (a + μ)
  have hstep_div : ∀ m : ℕ, m + 1 < N →
      f (m + 1) = (if m + 1 < Z then rSol else rFlu) * f m := by
    intro m hm
    have hs := hrow_step m hm
    by_cases hmZ : m + 1 < Z
    · simp only [hmZ, ↓reduceIte] at hs ⊢
      dsimp [rSol, a] at hs ⊢
      rw [div_mul_eq_mul_div, eq_div_iff hSolid]
      linear_combination -hs
    · simp only [hmZ, ↓reduceIte, add_zero] at hs ⊢
      dsimp [rFlu, a] at hs ⊢
      rw [div_mul_eq_mul_div, eq_div_iff hFluid]
      linear_combination -hs
  have hprod_formula : ∀ m : ℕ, m < N →
      f m = rSol ^ (min (m + 1) Z - 1) * rFlu ^ (m - (min (m + 1) Z - 1)) * f 0 := by
    intro m
    induction m with
    | zero =>
      intro _
      have hmin0 : min 1 Z - 1 = 0 := by omega
      simp [hmin0]
    | succ m ih =>
      intro hm
      rw [hstep_div m hm, ih (by omega)]
      by_cases hmZ : m + 1 < Z
      · have hmin1 : min (m + 2) Z - 1 = m + 1 := by omega
        have hmin0 : min (m + 1) Z - 1 = m := by omega
        simp only [hmZ, ↓reduceIte, hmin1, hmin0, Nat.sub_self, pow_zero, mul_one, pow_succ]
        ring
      · have hmin1 : min (m + 2) Z - 1 = Z - 1 := by omega
        have hmin0 : min (m + 1) Z - 1 = Z - 1 := by omega
        have hsub : m + 1 - (Z - 1) = (m - (Z - 1)) + 1 := by omega
        simp only [hmZ, ↓reduceIte, hmin1, hmin0, hsub, pow_succ]
        ring
  have hf0_ne : f 0 ≠ 0 := by
    intro hf0_zero
    apply hU
    ext ⟨n, i⟩
    have hi0 : i = 0 := Fin.ext (by omega)
    subst hi0
    have hfn : U (n, 0) = f n.val := by simp [f, n.isLt]
    rw [hfn, hprod_formula n.val n.isLt, hf0_zero, mul_zero]
    rfl
  have hN1 := hprod_formula (N - 1) (by omega)
  have hN1_add : N - 1 + 1 = N := by omega
  rw [hN1_add, Nat.min_eq_right hZN] at hN1
  have hclose :
      Complex.exp (-2 * Complex.I * (k : ℂ) * (T : ℂ)) * a * f (N - 1) =
        (a + (if 0 < Z then 1 / (η : ℂ) else 0) + μ) * f 0 := hrow0
  rw [hN1] at hclose
  have hcancel :
      Complex.exp (-2 * Complex.I * (k : ℂ) * (T : ℂ)) * a *
        (rSol ^ (Z - 1) * rFlu ^ (N - 1 - (Z - 1))) =
        a + (if 0 < Z then 1 / (η : ℂ) else 0) + μ :=
    mul_right_cancel₀ hf0_ne (by linear_combination hclose)
  have hden_ne : a + (if 0 < Z then 1 / (η : ℂ) else 0) + μ ≠ 0 := by
    by_cases hZ0 : 0 < Z
    · simpa [hZ0] using hSolid
    · simpa [hZ0] using hFluid
  have hdiv_eq :
      Complex.exp (-2 * Complex.I * (k : ℂ) * (T : ℂ)) *
        ((a / (a + (if 0 < Z then 1 / (η : ℂ) else 0) + μ)) *
          (rSol ^ (Z - 1) * rFlu ^ (N - 1 - (Z - 1)))) = 1 := by
    calc
      Complex.exp (-2 * Complex.I * (k : ℂ) * (T : ℂ)) *
          ((a / (a + (if 0 < Z then 1 / (η : ℂ) else 0) + μ)) *
            (rSol ^ (Z - 1) * rFlu ^ (N - 1 - (Z - 1))))
        = (Complex.exp (-2 * Complex.I * (k : ℂ) * (T : ℂ)) * a *
            (rSol ^ (Z - 1) * rFlu ^ (N - 1 - (Z - 1)))) /
            (a + (if 0 < Z then 1 / (η : ℂ) else 0) + μ) := by ring
      _ = (a + (if 0 < Z then 1 / (η : ℂ) else 0) + μ) /
            (a + (if 0 < Z then 1 / (η : ℂ) else 0) + μ) := by rw [hcancel]
      _ = 1 := div_self hden_ne
  have hpow_tot :
      (a / (a + (if 0 < Z then 1 / (η : ℂ) else 0) + μ)) *
        (rSol ^ (Z - 1) * rFlu ^ (N - 1 - (Z - 1))) =
        rFlu ^ (N - Z) * rSol ^ Z := by
    by_cases hZ0 : Z = 0
    · subst hZ0
      simp only [Nat.not_lt_zero, ↓reduceIte, add_zero, Nat.zero_sub, pow_zero, Nat.sub_zero,
        one_mul, mul_one]
      have hsubN : N - 1 + 1 = N := by omega
      calc
        rFlu * rFlu ^ (N - 1) = rFlu ^ (N - 1 + 1) := (pow_succ' rFlu (N - 1)).symm
        _ = rFlu ^ N := by rw [hsubN]
    · have hZpos : 0 < Z := Nat.pos_of_ne_zero hZ0
      have hsubZ : Z - 1 + 1 = Z := by omega
      have hsubNZ : N - 1 - (Z - 1) = N - Z := by omega
      simp only [hZpos, ↓reduceIte, hsubNZ]
      calc
        rSol * (rSol ^ (Z - 1) * rFlu ^ (N - Z))
          = rFlu ^ (N - Z) * (rSol * rSol ^ (Z - 1)) := by ring
        _ = rFlu ^ (N - Z) * rSol ^ (Z - 1 + 1) := by rw [← pow_succ' rSol (Z - 1)]
        _ = rFlu ^ (N - Z) * rSol ^ Z := by rw [hsubZ]
  rw [hpow_tot] at hdiv_eq
  have hexp_inv :
      Complex.exp (-2 * Complex.I * (k : ℂ) * (T : ℂ)) *
        Complex.exp (2 * Complex.I * (k : ℂ) * (T : ℂ)) = 1 := by
    rw [← Complex.exp_add]
    have hzero :
        -2 * Complex.I * (k : ℂ) * (T : ℂ) + 2 * Complex.I * (k : ℂ) * (T : ℂ) = 0 := by ring
    rw [hzero, Complex.exp_zero]
  have hexp_ne : Complex.exp (-2 * Complex.I * (k : ℂ) * (T : ℂ)) ≠ 0 := Complex.exp_ne_zero _
  exact mul_left_cancel₀ hexp_ne (hdiv_eq.trans hexp_inv.symm)

/-- Non-vacuity witness for the global semi-discrete IBM operator (`N = 40`, `Z = 1`, `r = 1 / 40`,
`P = 3`, `h = 2 / 40 = 0.05`, `c = 1`, `η = 1e-4`), verifying the solid ratio, wavenumber
rescaling `k̂ = (40 / 39) k`, and pure IBM short-term dissipation at `k = 0` on the constant
state. -/
theorem witness_semiDiscrete_ibm_P0_upwind :
    let h : ℝ := 2 / 40
    let χ : Fin 40 → Fin 4 → ℝ := fun n _ ↦ if n.val < 1 then 1 else 0
    let uConst : EuclideanSpace ℂ (Fin 40 × Fin 4) := WithLp.toLp 2 (fun _ ↦ (1 : ℂ))
    solidRatio1D 1 40 = 1 / 40 ∧
      rescaledWavenumber (solidRatio1D 1 40) 39 = 40 ∧
      shortTermDiffusionExact h 1 3
        (ibmGlobalMatrix (N := 40)
          (frLocalL h (radauLeftPoly 3) 1 1 (gaussSolutionNodes 3))
          (frLocalC h (radauLeftPoly 3) (radauRightPoly 3) 1 1 (gaussSolutionNodes 3))
          (frLocalR h (radauRightPoly 3) 1 1 (gaussSolutionNodes 3))
          0 1 (1e-4) χ)
        uConst = -(25 / 8 : ℝ) := by
  intro h χ uConst
  have hr : solidRatio1D 1 40 = 1 / 40 := by
    rw [solidRatio1D_apply]
    norm_num
  have hk : rescaledWavenumber (solidRatio1D 1 40) 39 = 40 := by
    rw [hr, rescaledWavenumber_apply]
    norm_num
  have hsd := shortTermDiffusionExact_ibmGlobalMatrix_const_zero_wavenumber
    (N := 40) (P := 3) (Z := 1) (by omega) (by omega)
    h one_ne_zero 1 (radauLeftPoly 3) (radauRightPoly 3) (injective_gaussSolutionNodes 3) 1 (1e-4)
  dsimp only at hsd
  refine ⟨hr, hk, ?_⟩
  rw [hsd, hr]
  norm_num [h]

end SemiDiscreteIBM

end Papers.arxiv_2107_10155
