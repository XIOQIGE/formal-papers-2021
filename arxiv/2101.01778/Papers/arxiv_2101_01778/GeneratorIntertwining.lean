module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sung Chan Choi, "Spatial Parrondo games and
   an interacting particle system", arXiv:2101.01778, https://arxiv.org/abs/2101.01778. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2101_01778.Defs

/-!
# Generator Equivalence and Intertwining Lemma 2 (``)

This module formalizes the generator identities from Section 3 (``) of
Choi (2021):
1. Equivalence between the directed two-site transfer representation and the spin-flip plus
   exclusion representation of $\Omega_{A'}$ (`infGenAPrimeTwoSided_eq_infGenAPrime`,
   lines 282–296).
2. Lemma 2 (``, lines 355–368): exact intertwining
   $\Omega^N_{A'} \psi_N f = \psi_N \Omega_{A'} f$, $\Omega^N_B \psi_N f = \psi_N \Omega_B f$,
   and $\Omega^N_{C'} \psi_N f = \psi_N \Omega_{C'} f$ for cylinder functions $f$ supported on
   $[-K, K]$ whenever $N \ge 2K + 4$.
3. Explicit verification of the compiled-TeX factor-of-two typo in `\eqref{Omega_C'2}` (line 519).

## Main declarations

- `Papers.arxiv_2101_01778.infGenAPrimeTwoSided_eq_infGenAPrime`: equality of the two
  representations of $\Omega_{A'}$ on cylinder functions.
- `Papers.arxiv_2101_01778.discGenAPrime_psiN`,
  `Papers.arxiv_2101_01778.discGenAPrime_psiN_eq_infGenAPrime`,
  `Papers.arxiv_2101_01778.discGenB_psiN`,
  `Papers.arxiv_2101_01778.discGenCPrime_psiN`: Lemma 2 (``).
- `Papers.arxiv_2101_01778.infGenCPrimeMisprint`,
  `Papers.arxiv_2101_01778.infGenCPrimeMisprint_sub_infGenCPrime`,
  `Papers.arxiv_2101_01778.infGenCPrimeMisprint_ne_infGenCPrime_witness`: formalization and
  counterexample for the compiled-TeX typo in `\eqref{Omega_C'2}` (line 519).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2101.01778`):
- Section 3 (lines 281–296): `transferInf_bond_identity`, `infGenAPrimeTwoSided_eq_infGenAPrime`.
- Lemma 2 `` (lines 355–368): `discGenAPrime_psiN`,
  `discGenAPrime_psiN_eq_infGenAPrime`, `discGenB_psiN`, `discGenCPrime_psiN`.
- Section 3 `` (lines 517–520): `infGenCPrimeMisprint`,
  `infGenCPrimeMisprint_ne_infGenCPrime_witness`.

## Formalization Notes

- `\eqref{Omega_C'2}` (line 519) omits the factor $1/2$ in front of
  $\gamma \sum_x [f({}_x\eta_{x+1}) - f(\eta)]$, writing
  $\gamma \sum_x [f({}_x\eta_{x+1}) - f(\eta)]$ instead of
  $(\gamma / 2) \sum_x [f({}_x\eta_{x+1}) - f(\eta)]$ as in `\eqref{Omega-C'}` (line 159).
  Formalized in `infGenCPrimeMisprint` and `infGenCPrimeMisprint_ne_infGenCPrime_witness`.
-/

public section

namespace Papers.arxiv_2101_01778

open MeasureTheory ProbabilityTheory

noncomputable section

/-! ### Equivalence of the two forms of $\Omega_{A'}$ -/

section GeneratorEquivalence

/-- Pointwise nearest-neighbor bond identity decomposing directed transfers across $\{x, x+1\}$
into spin flips and nearest-neighbor exchange. -/
theorem transferInf_bond_identity (x : ℤ) (η : ℤ → Bool) (f : (ℤ → Bool) → ℝ) :
    (1 / 2 : ℝ) * (f (transferInf x true η) - f η) +
      (1 / 2 : ℝ) * (f (transferInf (x + 1) false η) - f η) =
      (if η x = η (x + 1) then (1 / 2 : ℝ) else 0) *
        ((f (flipAt x η) - f η) + (f (flipAt (x + 1) η) - f η)) +
      (1 / 2 : ℝ) * (f (swapCoord x (x + 1) η) - f η) := by
  cases hx : η x <;> cases hx1 : η (x + 1)
  · have htr1 : transferInf x true η = flipAt (x + 1) η := by
      ext y; simp only [transferInf_true_apply, flipAt_apply]
      split_ifs <;> simp_all
    have htr2 : transferInf (x + 1) false η = flipAt x η := by
      ext y; simp only [transferInf_false_apply, add_sub_cancel_right, flipAt_apply]
      split_ifs <;> simp_all
    have hsw : swapCoord x (x + 1) η = η := by
      ext y; by_cases hy1 : y = x
      · subst hy1; simp [swapCoord_left, hx, hx1]
      · by_cases hy2 : y = x + 1
        · subst hy2; simp [swapCoord_right, hx, hx1]
        · simp [swapCoord_of_ne η hy1 hy2]
    rw [htr1, htr2, hsw]
    simp only [↓reduceIte, sub_self, mul_zero, add_zero]
    ring
  · have htr1 : transferInf x true η = η := by
      ext y; simp only [transferInf_true_apply]
      split_ifs <;> simp_all
    have htr2 : transferInf (x + 1) false η = swapCoord x (x + 1) η := by
      ext y; by_cases hy1 : y = x
      · subst hy1; simp [transferInf_false_apply, swapCoord_left, hx1]
      · by_cases hy2 : y = x + 1
        · subst hy2; simp [transferInf_false_apply, swapCoord_right, hx, hy1]
        · simp [transferInf_false_apply, swapCoord_of_ne η hy1 hy2, hy1, hy2]
    rw [htr1, htr2]
    simp only [Bool.false_eq_true, ↓reduceIte, sub_self, mul_zero, zero_mul, zero_add]
  · have htr1 : transferInf x true η = swapCoord x (x + 1) η := by
      ext y; by_cases hy1 : y = x
      · subst hy1; simp [transferInf_true_apply, swapCoord_left, hx1]
      · by_cases hy2 : y = x + 1
        · subst hy2; simp [transferInf_true_apply, swapCoord_right, hx, hy1]
        · simp [transferInf_true_apply, swapCoord_of_ne η hy1 hy2, hy1, hy2]
    have htr2 : transferInf (x + 1) false η = η := by
      ext y; simp only [transferInf_false_apply, add_sub_cancel_right]
      split_ifs <;> simp_all
    rw [htr1, htr2]
    simp only [Bool.true_eq_false, ↓reduceIte, sub_self, mul_zero, add_zero]
    ring
  · have htr1 : transferInf x true η = flipAt x η := by
      ext y; simp only [transferInf_true_apply, flipAt_apply]
      split_ifs <;> simp_all
    have htr2 : transferInf (x + 1) false η = flipAt (x + 1) η := by
      ext y; simp only [transferInf_false_apply, add_sub_cancel_right, flipAt_apply]
      split_ifs <;> simp_all
    have hsw : swapCoord x (x + 1) η = η := by
      ext y; by_cases hy1 : y = x
      · subst hy1; simp [swapCoord_left, hx, hx1]
      · by_cases hy2 : y = x + 1
        · subst hy2; simp [swapCoord_right, hx, hx1]
        · simp [swapCoord_of_ne η hy1 hy2]
    rw [htr1, htr2, hsw]
    simp only [↓reduceIte, sub_self, mul_zero, add_zero]
    ring

/-- If $f$ has cylinder support in $[-K, K]$ and $x \notin [-K, K + 1]$, then
$f(\eta^{x, -1}) = f(\eta)$. -/
theorem transferInf_false_eq_of_notMem {K : ℕ} {f : (ℤ → Bool) → ℝ}
    (hf : HasCylinderSupport (Finset.Icc (-(K : ℤ)) (K : ℤ)) f)
    {x : ℤ} (hx : x < -(K : ℤ) ∨ (K : ℤ) + 1 < x) (η : ℤ → Bool) :
    f (transferInf x false η) = f η := by
  refine hf fun y hy ↦ ?_
  rw [Finset.mem_Icc] at hy
  simp only [transferInf_false_apply]
  rcases hx with hx | hx <;> split_ifs <;> first | rfl | omega

/-- If $f$ has cylinder support in $[-K, K]$ and $x \notin [-K - 1, K]$, then
$f(\eta^{x, 1}) = f(\eta)$. -/
theorem transferInf_true_eq_of_notMem {K : ℕ} {f : (ℤ → Bool) → ℝ}
    (hf : HasCylinderSupport (Finset.Icc (-(K : ℤ)) (K : ℤ)) f)
    {x : ℤ} (hx : x < -((K : ℤ) + 1) ∨ (K : ℤ) < x) (η : ℤ → Bool) :
    f (transferInf x true η) = f η := by
  refine hf fun y hy ↦ ?_
  rw [Finset.mem_Icc] at hy
  simp only [transferInf_true_apply]
  rcases hx with hx | hx <;> split_ifs <;> first | rfl | omega

/-- If $f$ has cylinder support in $[-K, K]$ and $x \notin [-K, K]$, then $f(\eta_x) = f(\eta)$. -/
theorem flipAt_eq_of_notMem {K : ℕ} {f : (ℤ → Bool) → ℝ}
    (hf : HasCylinderSupport (Finset.Icc (-(K : ℤ)) (K : ℤ)) f)
    {x : ℤ} (hx : x < -(K : ℤ) ∨ (K : ℤ) < x) (η : ℤ → Bool) :
    f (flipAt x η) = f η := by
  refine hf fun y hy ↦ ?_
  rw [Finset.mem_Icc] at hy
  exact flipAt_of_ne η (by omega)

/-- If $f$ has cylinder support in $[-K, K]$ and $x \notin [-K - 1, K]$, then
$f({}_x\eta_{x+1}) = f(\eta)$. -/
theorem swapCoord_succ_eq_of_notMem {K : ℕ} {f : (ℤ → Bool) → ℝ}
    (hf : HasCylinderSupport (Finset.Icc (-(K : ℤ)) (K : ℤ)) f)
    {x : ℤ} (hx : x < -((K : ℤ) + 1) ∨ (K : ℤ) < x) (η : ℤ → Bool) :
    f (swapCoord x (x + 1) η) = f η := by
  refine hf fun y hy ↦ ?_
  rw [Finset.mem_Icc] at hy
  exact swapCoord_of_ne η (by omega) (by omega)

/-- Exact equality between the two-sided directed-transfer generator `infGenAPrimeTwoSided` and
the spin-flip plus exclusion generator `infGenAPrime` on $[-M, M]$ with $M \ge K + 1$ for any
observable $f$ supported in $[-K, K]$. -/
theorem infGenAPrimeTwoSided_eq_infGenAPrime {K M : ℕ} (hKM : K + 1 ≤ M)
    {f : (ℤ → Bool) → ℝ} (hf : HasCylinderSupport (Finset.Icc (-(K : ℤ)) (K : ℤ)) f)
    (η : ℤ → Bool) :
    infGenAPrimeTwoSided M f η = infGenAPrime M f η := by
  have hshift : ∑ x ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
      (f (transferInf x false η) - f η) =
      ∑ x ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
        (f (transferInf (x + 1) false η) - f η) := by
    have h1 : Finset.Icc (-(M : ℤ)) (M : ℤ) =
        insert (-(M : ℤ)) (Finset.Icc (-(M : ℤ) + 1) (M : ℤ)) := by
      ext z; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have h2 : Finset.Icc (-(M : ℤ)) (M : ℤ) =
        insert (M : ℤ) (Finset.Icc (-(M : ℤ)) ((M : ℤ) - 1)) := by
      ext z; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    calc
      ∑ x ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), (f (transferInf x false η) - f η)
        = ∑ x ∈ Finset.Icc (-(M : ℤ) + 1) (M : ℤ), (f (transferInf x false η) - f η) := by
          rw [h1, Finset.sum_insert (by simp),
            transferInf_false_eq_of_notMem hf (Or.inl (by omega)) η, sub_self, zero_add]
      _ = ∑ x ∈ Finset.Icc (-(M : ℤ)) ((M : ℤ) - 1),
            (f (transferInf (x + 1) false η) - f η) := by
          refine Finset.sum_bij (fun x _ ↦ x - 1) ?_ ?_ ?_ ?_
          · intro x hx; simp only [Finset.mem_Icc] at hx ⊢; omega
          · intro x₁ _ x₂ _ h; omega
          · intro y hy; simp only [Finset.mem_Icc] at hy
            exact ⟨y + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro x _; ring_nf
      _ = ∑ x ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), (f (transferInf (x + 1) false η) - f η) := by
          symm
          rw [h2, Finset.sum_insert (by simp),
            transferInf_false_eq_of_notMem hf (Or.inr (by omega)) η, sub_self, zero_add]
  have hsplit : infGenAPrimeTwoSided M f η =
      ∑ x ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
        ((1 / 2 : ℝ) * (f (transferInf x true η) - f η) +
         (1 / 2 : ℝ) * (f (transferInf (x + 1) false η) - f η)) := by
    simp only [infGenAPrimeTwoSided_apply]
    calc
      ∑ x ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
          ((1 / 2 : ℝ) * f (transferInf x false η) +
           (1 / 2 : ℝ) * f (transferInf x true η) - f η)
        = (1 / 2 : ℝ) * ∑ x ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
            (f (transferInf x false η) - f η) +
          (1 / 2 : ℝ) * ∑ x ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
            (f (transferInf x true η) - f η) := by
          simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun x _ ↦ by ring
      _ = (1 / 2 : ℝ) * ∑ x ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
            (f (transferInf (x + 1) false η) - f η) +
          (1 / 2 : ℝ) * ∑ x ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
            (f (transferInf x true η) - f η) := by rw [hshift]
      _ = ∑ x ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
            ((1 / 2 : ℝ) * (f (transferInf x true η) - f η) +
             (1 / 2 : ℝ) * (f (transferInf (x + 1) false η) - f η)) := by
          simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun x _ ↦ by ring
  rw [hsplit]
  simp_rw [transferInf_bond_identity]
  rw [Finset.sum_add_distrib]
  have hshift2 :
      ∑ x ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
        (if η x = η (x + 1) then (1 / 2 : ℝ) else 0) * (f (flipAt (x + 1) η) - f η) =
      ∑ x ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
        (if η (x - 1) = η x then (1 / 2 : ℝ) else 0) * (f (flipAt x η) - f η) := by
    have h1 : Finset.Icc (-(M : ℤ)) (M : ℤ) =
        insert (M : ℤ) (Finset.Icc (-(M : ℤ)) ((M : ℤ) - 1)) := by
      ext z; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have h2 : Finset.Icc (-(M : ℤ)) (M : ℤ) =
        insert (-(M : ℤ)) (Finset.Icc (-(M : ℤ) + 1) (M : ℤ)) := by
      ext z; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    calc
      ∑ x ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
          (if η x = η (x + 1) then (1 / 2 : ℝ) else 0) * (f (flipAt (x + 1) η) - f η)
        = ∑ x ∈ Finset.Icc (-(M : ℤ)) ((M : ℤ) - 1),
            (if η x = η (x + 1) then (1 / 2 : ℝ) else 0) * (f (flipAt (x + 1) η) - f η) := by
          rw [h1, Finset.sum_insert (by simp),
            flipAt_eq_of_notMem hf (Or.inr (by omega)) η, sub_self, mul_zero, zero_add]
      _ = ∑ x ∈ Finset.Icc (-(M : ℤ) + 1) (M : ℤ),
            (if η (x - 1) = η x then (1 / 2 : ℝ) else 0) * (f (flipAt x η) - f η) := by
          refine Finset.sum_bij (fun x _ ↦ x + 1) ?_ ?_ ?_ ?_
          · intro x hx; simp only [Finset.mem_Icc] at hx ⊢; omega
          · intro x₁ _ x₂ _ h; omega
          · intro y hy; simp only [Finset.mem_Icc] at hy
            exact ⟨y - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro x _; ring_nf
      _ = ∑ x ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
            (if η (x - 1) = η x then (1 / 2 : ℝ) else 0) * (f (flipAt x η) - f η) := by
          symm
          rw [h2, Finset.sum_insert (by simp),
            flipAt_eq_of_notMem hf (Or.inl (by omega)) η, sub_self, mul_zero, zero_add]
  have hfirst :
      ∑ x ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
        (if η x = η (x + 1) then (1 / 2 : ℝ) else 0) *
          ((f (flipAt x η) - f η) + (f (flipAt (x + 1) η) - f η)) =
      ∑ x ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
        rateAPrimeInf x η * (f (flipAt x η) - f η) := by
    calc
      ∑ x ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
          (if η x = η (x + 1) then (1 / 2 : ℝ) else 0) *
            ((f (flipAt x η) - f η) + (f (flipAt (x + 1) η) - f η))
        = ∑ x ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
            (if η x = η (x + 1) then (1 / 2 : ℝ) else 0) * (f (flipAt x η) - f η) +
          ∑ x ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
            (if η x = η (x + 1) then (1 / 2 : ℝ) else 0) * (f (flipAt (x + 1) η) - f η) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun x _ ↦ by ring
      _ = ∑ x ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
            (if η x = η (x + 1) then (1 / 2 : ℝ) else 0) * (f (flipAt x η) - f η) +
          ∑ x ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
            (if η (x - 1) = η x then (1 / 2 : ℝ) else 0) * (f (flipAt x η) - f η) := by
          rw [hshift2]
      _ = ∑ x ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
            rateAPrimeInf x η * (f (flipAt x η) - f η) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [rateAPrimeInf_apply]
          cases hx0 : η x <;> cases hx1 : η (x + 1) <;> cases hx2 : η (x - 1) <;>
            simp <;> ring
  rw [hfirst, infGenAPrime_apply]
  congr 1
  rw [Finset.mul_sum]

end GeneratorEquivalence

/-! ### Lemma 2 (``): Intertwining of discrete and infinite generators -/

section LemmaOmegaPsi

/-- For $N \ge 2K + 4$ and $x \in [-K - 1, K]$, `embedConfig N` intertwines the circular
forward transfer `transferFin N x true` with `transferInf x true`. -/
theorem embedConfig_transferFin_true {K N : ℕ} (hN : 2 * K + 4 ≤ N)
    (x : PlayerSite N) (_hx1 : -((K : ℤ) + 1) ≤ x.1) (hx2 : x.1 ≤ (K : ℤ))
    (η : PlayerSite N → Bool) :
    embedConfig N (transferFin N x true η) = transferInf x.1 true (embedConfig N η) := by
  have hr := le_rightIndex_of_two_mul_add_four_le hN
  have hneR : x.1 ≠ rightIndex N := by omega
  have hsucc : (circSucc N x).1 = x.1 + 1 := circSucc_val_of_ne x hneR
  ext y
  by_cases hy : y ∈ playerFinset N
  · rw [embedConfig_of_mem _ hy, transferFin_true_apply (by omega : 3 ≤ N),
      transferInf_true_apply]
    have h1 : (⟨y, hy⟩ = x) ↔ y = x.1 := Subtype.ext_iff
    have h2 : (⟨y, hy⟩ = circSucc N x) ↔ y = x.1 + 1 := by
      rw [Subtype.ext_iff, hsucc]
    simp only [h1, h2, embedConfig_of_mem η hy]
  · rw [embedConfig_of_notMem _ hy, transferInf_true_apply]
    have hmem := (mem_playerFinset_iff N x.1).mp x.2
    have hmemS := (mem_playerFinset_iff N (x.1 + 1)).mpr ⟨by omega, by omega⟩
    have hy1 : y ≠ x.1 := fun h ↦ hy (h ▸ x.2)
    have hy2 : y ≠ x.1 + 1 := fun h ↦ hy (h ▸ hmemS)
    simp [hy1, hy2, embedConfig_of_notMem η hy]

/-- For $N \ge 2K + 4$ and $x \in [-K, K + 1]$, `embedConfig N` intertwines the circular
backward transfer `transferFin N x false` with `transferInf x false`. -/
theorem embedConfig_transferFin_false {K N : ℕ} (hN : 2 * K + 4 ≤ N)
    (x : PlayerSite N) (hx1 : -(K : ℤ) ≤ x.1) (_hx2 : x.1 ≤ (K : ℤ) + 1)
    (η : PlayerSite N → Bool) :
    embedConfig N (transferFin N x false η) = transferInf x.1 false (embedConfig N η) := by
  have hl := leftIndex_le_of_two_mul_add_four_le hN
  have hneL : x.1 ≠ leftIndex N := by omega
  have hpred : (circPred N x).1 = x.1 - 1 := circPred_val_of_ne x hneL
  ext y
  by_cases hy : y ∈ playerFinset N
  · rw [embedConfig_of_mem _ hy, transferFin_false_apply, transferInf_false_apply]
    have h1 : (⟨y, hy⟩ = circPred N x) ↔ y = x.1 - 1 := by
      rw [Subtype.ext_iff, hpred]
    have h2 : (⟨y, hy⟩ = x) ↔ y = x.1 := Subtype.ext_iff
    simp only [h1, h2, embedConfig_of_mem η hy]
  · rw [embedConfig_of_notMem _ hy, transferInf_false_apply]
    have hmem := (mem_playerFinset_iff N x.1).mp x.2
    have hmemP := (mem_playerFinset_iff N (x.1 - 1)).mpr ⟨by omega, by omega⟩
    have hy1 : y ≠ x.1 - 1 := fun h ↦ hy (h ▸ hmemP)
    have hy2 : y ≠ x.1 := fun h ↦ hy (h ▸ x.2)
    simp [hy1, hy2, embedConfig_of_notMem η hy]

/-- For any $x : \mathrm{PlayerSite}\ N$, `embedConfig N` intertwines `flipAt x` with
`flipAt x.1`. -/
theorem embedConfig_flipAt (N : ℕ) (x : PlayerSite N) (η : PlayerSite N → Bool) :
    embedConfig N (flipAt x η) = flipAt x.1 (embedConfig N η) := by
  ext y
  by_cases hy : y ∈ playerFinset N
  · rw [embedConfig_of_mem _ hy]
    by_cases hyx : y = x.1
    · subst hyx
      have hsub : (⟨x.1, hy⟩ : PlayerSite N) = x := Subtype.ext rfl
      rw [hsub, flipAt_self, flipAt_self, embedConfig_coe]
    · have hsub : (⟨y, hy⟩ : PlayerSite N) ≠ x := fun h ↦ hyx (congrArg Subtype.val h)
      rw [flipAt_of_ne _ hsub, flipAt_of_ne _ hyx, embedConfig_of_mem η hy]
  · have hyx : y ≠ x.1 := fun h ↦ hy (h ▸ x.2)
    rw [embedConfig_of_notMem _ hy, flipAt_of_ne _ hyx, embedConfig_of_notMem η hy]

/-- For $N \ge 2K + 4$ and $x \in [-K, K]$, the circular neighbor code `neighborCodeFin N x η`
coincides with `neighborCodeInf x.1 (embedConfig N η)`. -/
theorem neighborCodeFin_eq_neighborCodeInf {K N : ℕ} (hN : 2 * K + 4 ≤ N)
    (x : PlayerSite N) (hx1 : -(K : ℤ) ≤ x.1) (hx2 : x.1 ≤ (K : ℤ))
    (η : PlayerSite N → Bool) :
    neighborCodeFin N x η = neighborCodeInf x.1 (embedConfig N η) := by
  have hl := leftIndex_le_of_two_mul_add_four_le hN
  have hr := le_rightIndex_of_two_mul_add_four_le hN
  have hpred : (circPred N x).1 = x.1 - 1 := circPred_val_of_ne x (by omega)
  have hsucc : (circSucc N x).1 = x.1 + 1 := circSucc_val_of_ne x (by omega)
  have hmemP : x.1 - 1 ∈ playerFinset N :=
    (mem_playerFinset_iff N (x.1 - 1)).mpr ⟨by omega, by omega⟩
  have hmemS : x.1 + 1 ∈ playerFinset N :=
    (mem_playerFinset_iff N (x.1 + 1)).mpr ⟨by omega, by omega⟩
  have hηP : η (circPred N x) = embedConfig N η (x.1 - 1) := by
    have hsub : circPred N x = ⟨x.1 - 1, hmemP⟩ := Subtype.ext hpred
    rw [hsub, embedConfig_of_mem η hmemP]
  have hηS : η (circSucc N x) = embedConfig N η (x.1 + 1) := by
    have hsub : circSucc N x = ⟨x.1 + 1, hmemS⟩ := Subtype.ext hsucc
    rw [hsub, embedConfig_of_mem η hmemS]
  ext
  simp [neighborCodeFin_apply, neighborCodeInf_apply, hηP, hηS]

/-- For $N \ge 2K + 4$ and $x \in [-K, K]$,
`rateBFin p N x η = rateBInf p x.1 (embedConfig N η)`. -/
theorem rateBFin_eq_rateBInf (p : Fin 4 → ℝ) {K N : ℕ} (hN : 2 * K + 4 ≤ N)
    (x : PlayerSite N) (hx1 : -(K : ℤ) ≤ x.1) (hx2 : x.1 ≤ (K : ℤ))
    (η : PlayerSite N → Bool) :
    rateBFin p N x η = rateBInf p x.1 (embedConfig N η) := by
  simp only [rateBFin_apply, rateBInf_apply, embedConfig_coe,
    neighborCodeFin_eq_neighborCodeInf hN x hx1 hx2 η]

private theorem psiN_transferFin_false_of_outside {K N : ℕ} (hN : 2 * K + 4 ≤ N)
    {f : (ℤ → Bool) → ℝ} (hf : HasCylinderSupport (Finset.Icc (-(K : ℤ)) (K : ℤ)) f)
    (x : PlayerSite N) (hx : x.1 < -(K : ℤ) ∨ (K : ℤ) + 1 < x.1)
    (η : PlayerSite N → Bool) :
    psiN N f (transferFin N x false η) = psiN N f η := by
  have hl := leftIndex_le_of_two_mul_add_four_le hN
  have hr := le_rightIndex_of_two_mul_add_four_le hN
  have hxmem := (mem_playerFinset_iff N x.1).mp x.2
  have hpred : (circPred N x).1 < -(K : ℤ) ∨ (K : ℤ) < (circPred N x).1 := by
    by_cases hL : x.1 = leftIndex N
    · rw [circPred_val_of_eq x hL]; exact Or.inr (by omega)
    · rw [circPred_val_of_ne x hL]; omega
  rw [psiN_apply, psiN_apply]
  refine hf fun y hy ↦ ?_
  rw [Finset.mem_Icc] at hy
  by_cases hymem : y ∈ playerFinset N
  · rw [embedConfig_of_mem _ hymem, embedConfig_of_mem η hymem, transferFin_false_apply]
    have hy1 : (⟨y, hymem⟩ : PlayerSite N) ≠ circPred N x := by
      intro h; have hv := congrArg Subtype.val h; dsimp only at hv; omega
    have hy2 : (⟨y, hymem⟩ : PlayerSite N) ≠ x := by
      intro h; have hv := congrArg Subtype.val h; dsimp only at hv; omega
    simp [hy1, hy2]
  · rw [embedConfig_of_notMem _ hymem, embedConfig_of_notMem η hymem]

private theorem psiN_transferFin_true_of_outside {K N : ℕ} (hN : 2 * K + 4 ≤ N)
    {f : (ℤ → Bool) → ℝ} (hf : HasCylinderSupport (Finset.Icc (-(K : ℤ)) (K : ℤ)) f)
    (x : PlayerSite N) (hx : x.1 < -((K : ℤ) + 1) ∨ (K : ℤ) < x.1)
    (η : PlayerSite N → Bool) :
    psiN N f (transferFin N x true η) = psiN N f η := by
  have hl := leftIndex_le_of_two_mul_add_four_le hN
  have hr := le_rightIndex_of_two_mul_add_four_le hN
  have hxmem := (mem_playerFinset_iff N x.1).mp x.2
  have hsucc : (circSucc N x).1 < -(K : ℤ) ∨ (K : ℤ) < (circSucc N x).1 := by
    by_cases hR : x.1 = rightIndex N
    · rw [circSucc_val_of_eq x hR]; exact Or.inl (by omega)
    · rw [circSucc_val_of_ne x hR]; omega
  rw [psiN_apply, psiN_apply]
  refine hf fun y hy ↦ ?_
  rw [Finset.mem_Icc] at hy
  by_cases hymem : y ∈ playerFinset N
  · rw [embedConfig_of_mem _ hymem, embedConfig_of_mem η hymem,
      transferFin_true_apply (by omega : 3 ≤ N)]
    have hy1 : (⟨y, hymem⟩ : PlayerSite N) ≠ x := by
      intro h; have hv := congrArg Subtype.val h; dsimp only at hv; omega
    have hy2 : (⟨y, hymem⟩ : PlayerSite N) ≠ circSucc N x := by
      intro h; have hv := congrArg Subtype.val h; dsimp only at hv; omega
    simp [hy1, hy2]
  · rw [embedConfig_of_notMem _ hymem, embedConfig_of_notMem η hymem]

/-- Intertwining of discrete and infinite-volume generators for game $A'$ (two-sided form): for
any observable $f$ supported in $[-K, K]$ and any $N \ge 2K + 4$,
$(\Omega^N_{A'} \psi_N f)(\eta) = \psi_N(\Omega_{A'} f)(\eta)$. -/
theorem discGenAPrime_psiN {K N : ℕ} (hN : 2 * K + 4 ≤ N)
    {f : (ℤ → Bool) → ℝ} (hf : HasCylinderSupport (Finset.Icc (-(K : ℤ)) (K : ℤ)) f)
    (η : PlayerSite N → Bool) :
    discGenAPrime N (psiN N f) η = psiN N (infGenAPrimeTwoSided (K + 1) f) η := by
  have hl := leftIndex_le_of_two_mul_add_four_le hN
  have hr := le_rightIndex_of_two_mul_add_four_le hN
  have hsub : Finset.Icc (-((K + 1 : ℕ) : ℤ)) ((K + 1 : ℕ) : ℤ) ⊆ playerFinset N := by
    intro z hz
    rw [Finset.mem_Icc] at hz
    exact (mem_playerFinset_iff N z).mpr ⟨by omega, by omega⟩
  rw [discGenAPrime_apply]
  simp_rw [psiN_apply]
  rw [infGenAPrimeTwoSided_apply]
  rw [Finset.sum_subset hsub ?_]
  · refine Finset.sum_bij (fun (x : PlayerSite N) _ ↦ x.1)
      (fun x _ ↦ x.2) (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun z hz ↦ ⟨⟨z, hz⟩, Finset.mem_univ _, rfl⟩) (fun x _ ↦ ?_)
    have hfalse : f (embedConfig N (transferFin N x false η)) =
        f (transferInf x.1 false (embedConfig N η)) := by
      by_cases hx : x.1 < -(K : ℤ) ∨ (K : ℤ) + 1 < x.1
      · have h1 := psiN_transferFin_false_of_outside hN hf x hx η
        simp only [psiN_apply] at h1
        rw [h1, transferInf_false_eq_of_notMem hf hx (embedConfig N η)]
      · push Not at hx
        rw [embedConfig_transferFin_false hN x hx.1 hx.2 η]
    have htrue : f (embedConfig N (transferFin N x true η)) =
        f (transferInf x.1 true (embedConfig N η)) := by
      by_cases hx : x.1 < -((K : ℤ) + 1) ∨ (K : ℤ) < x.1
      · have h1 := psiN_transferFin_true_of_outside hN hf x hx η
        simp only [psiN_apply] at h1
        rw [h1, transferInf_true_eq_of_notMem hf hx (embedConfig N η)]
      · push Not at hx
        rw [embedConfig_transferFin_true hN x hx.1 hx.2 η]
    rw [hfalse, htrue]
  · intro z _ hnot
    rw [Finset.mem_Icc] at hnot
    push Not at hnot
    have h1 := transferInf_false_eq_of_notMem hf (x := z) (by
      by_cases hlt : z < -(K + 1 : ℕ)
      · exact Or.inl (by omega)
      · exact Or.inr (by have := hnot (by omega); omega)) (embedConfig N η)
    have h2 := transferInf_true_eq_of_notMem hf (x := z) (by
      by_cases hlt : z < -(K + 1 : ℕ)
      · exact Or.inl (by omega)
      · exact Or.inr (by have := hnot (by omega); omega)) (embedConfig N η)
    rw [h1, h2]
    ring

/-- Intertwining of discrete and infinite-volume generators for game $A'$ (spin-flip plus
exclusion form): for any observable $f$ supported in $[-K, K]$ and any $N \ge 2K + 4$,
$(\Omega^N_{A'} \psi_N f)(\eta) = \psi_N(\Omega_{A'} f)(\eta)$. -/
theorem discGenAPrime_psiN_eq_infGenAPrime {K N : ℕ} (hN : 2 * K + 4 ≤ N)
    {f : (ℤ → Bool) → ℝ} (hf : HasCylinderSupport (Finset.Icc (-(K : ℤ)) (K : ℤ)) f)
    (η : PlayerSite N → Bool) :
    discGenAPrime N (psiN N f) η = psiN N (infGenAPrime (K + 1) f) η := by
  rw [discGenAPrime_psiN hN hf η, psiN_apply, infGenAPrimeTwoSided_eq_infGenAPrime le_rfl hf,
    psiN_apply]

/-- Intertwining of discrete and infinite-volume generators for game $B$: for any observable $f$
supported in $[-K, K]$ and any $N \ge 2K + 4$,
$(\Omega^N_B \psi_N f)(\eta) = \psi_N(\Omega_B f)(\eta)$. -/
theorem discGenB_psiN (p : Fin 4 → ℝ) {K N : ℕ} (hN : 2 * K + 4 ≤ N)
    {f : (ℤ → Bool) → ℝ} (hf : HasCylinderSupport (Finset.Icc (-(K : ℤ)) (K : ℤ)) f)
    (η : PlayerSite N → Bool) :
    discGenB p N (psiN N f) η = psiN N (infGenB p (K + 1) f) η := by
  have hl := leftIndex_le_of_two_mul_add_four_le hN
  have hr := le_rightIndex_of_two_mul_add_four_le hN
  have hsub : Finset.Icc (-((K + 1 : ℕ) : ℤ)) ((K + 1 : ℕ) : ℤ) ⊆ playerFinset N := by
    intro z hz
    rw [Finset.mem_Icc] at hz
    exact (mem_playerFinset_iff N z).mpr ⟨by omega, by omega⟩
  rw [discGenB_apply]
  simp_rw [psiN_apply]
  rw [infGenB_apply, Finset.sum_subset hsub ?_]
  · refine Finset.sum_bij (fun (x : PlayerSite N) _ ↦ x.1)
      (fun x _ ↦ x.2) (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun z hz ↦ ⟨⟨z, hz⟩, Finset.mem_univ _, rfl⟩) (fun x _ ↦ ?_)
    by_cases hxin : -(K : ℤ) ≤ x.1 ∧ x.1 ≤ (K : ℤ)
    · rw [rateBFin_eq_rateBInf p hN x hxin.1 hxin.2 η, embedConfig_flipAt N x η]
    · have hxout : x.1 < -(K : ℤ) ∨ (K : ℤ) < x.1 := by omega
      rw [embedConfig_flipAt N x η, flipAt_eq_of_notMem hf hxout]
      ring
  · intro z _ hnot
    rw [Finset.mem_Icc] at hnot
    push Not at hnot
    have hxout : z < -(K : ℤ) ∨ (K : ℤ) < z := by
      by_cases hlt : z < -((K + 1 : ℕ) : ℤ)
      · exact Or.inl (by omega)
      · exact Or.inr (by have := hnot (by omega); omega)
    rw [flipAt_eq_of_notMem hf hxout]
    ring

/-- Intertwining of discrete and infinite-volume generators for the $(\gamma, 1 - \gamma)$
mixture game $C'$: for any observable $f$ supported in $[-K, K]$ and any $N \ge 2K + 4$,
$(\Omega^N_{C'} \psi_N f)(\eta) = \psi_N(\Omega_{C'} f)(\eta)$. -/
theorem discGenCPrime_psiN (p : Fin 4 → ℝ) (γ : ℝ) {K N : ℕ} (hN : 2 * K + 4 ≤ N)
    {f : (ℤ → Bool) → ℝ} (hf : HasCylinderSupport (Finset.Icc (-(K : ℤ)) (K : ℤ)) f)
    (η : PlayerSite N → Bool) :
    discGenCPrime p γ N (psiN N f) η = psiN N (infGenCPrime p γ (K + 1) f) η := by
  rw [discGenCPrime_apply, discGenAPrime_psiN_eq_infGenAPrime hN hf η,
    discGenB_psiN p hN hf η]
  simp_rw [psiN_apply]
  rw [infGenCPrime_apply]

end LemmaOmegaPsi

/-! ### Erratum witness for `\eqref{Omega_C'2}` (line 519 of `main.tex`) -/

section ErratumOmegaCPrime2

/-- Modified generator formula with coefficient $\gamma$ in place of $\frac{\gamma}{2}$ on
the exclusion sum $\sum_{x \in [-K, K]} [f({}_x\eta_{x+1}) - f(\eta)]$. -/
def infGenCPrimeMisprint (p : Fin 4 → ℝ) (γ : ℝ) (K : ℕ)
    (f : (ℤ → Bool) → ℝ) (η : ℤ → Bool) : ℝ :=
  γ * ∑ x ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), rateAPrimeInf x η * (f (flipAt x η) - f η) +
  γ * ∑ x ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), (f (swapCoord x (x + 1) η) - f η) +
  (1 - γ) * infGenB p K f η

/-- For any $p$, $\gamma$, $K$, $f$, and $\eta$, the difference between `infGenCPrimeMisprint`
and `infGenCPrime` equals
$\frac{\gamma}{2} \sum_{x \in [-K, K]} [f({}_x\eta_{x+1}) - f(\eta)]$. -/
theorem infGenCPrimeMisprint_sub_infGenCPrime (p : Fin 4 → ℝ) (γ : ℝ) (K : ℕ)
    (f : (ℤ → Bool) → ℝ) (η : ℤ → Bool) :
    infGenCPrimeMisprint p γ K f η - infGenCPrime p γ K f η =
      (γ / 2) * ∑ x ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), (f (swapCoord x (x + 1) η) - f η) := by
  unfold infGenCPrimeMisprint
  rw [infGenCPrime_apply, infGenAPrime_apply]
  ring

/-- Concrete witness showing `infGenCPrimeMisprint` differs from `infGenCPrime` for any
$p : \mathrm{Fin}\ 4 \to \mathbb{R}$ at $K = 1$, $\gamma = 1/2$,
$f(\eta) = \mathbf{1}_{\{\eta(0) = 1\}}$, and $\eta = \mathbf{1}_{\{0\}}$. -/
theorem infGenCPrimeMisprint_ne_infGenCPrime_witness (p : Fin 4 → ℝ) :
    infGenCPrimeMisprint p (1 / 2) 1
      (fun η ↦ if η 0 then (1 : ℝ) else 0) (fun x ↦ decide (x = 0)) ≠
    infGenCPrime p (1 / 2) 1
      (fun η ↦ if η 0 then (1 : ℝ) else 0) (fun x ↦ decide (x = 0)) := by
  intro heq
  have hdiff := infGenCPrimeMisprint_sub_infGenCPrime p (1 / 2) 1
    (fun η ↦ if η 0 then (1 : ℝ) else 0) (fun x ↦ decide (x = 0))
  rw [heq, sub_self] at hdiff
  push_cast at hdiff
  simp only [decide_true, ↓reduceIte] at hdiff
  have hIcc : Finset.Icc (-(1 : ℤ)) (1 : ℤ) = {-1, 0, 1} := by decide
  have hsw1 : swapCoord (-1 : ℤ) 0 (fun y ↦ decide (y = 0)) 0 = false := by
    rw [swapCoord_right]; simp
  have hsw2 : swapCoord (0 : ℤ) 1 (fun y ↦ decide (y = 0)) 0 = false := by
    rw [swapCoord_left]; simp
  have hsw3 : swapCoord (1 : ℤ) 2 (fun y ↦ decide (y = 0)) 0 = true := by
    rw [swapCoord_of_ne _ (by omega) (by omega)]; simp
  have hsum :
      (∑ x ∈ Finset.Icc (-(1 : ℤ)) (1 : ℤ),
        ((if swapCoord x (x + 1) (fun y ↦ decide (y = 0)) 0 then (1 : ℝ) else 0) - 1)) = -2 := by
    rw [hIcc]
    simp only [Finset.mem_insert, Finset.mem_singleton, show (-1 : ℤ) ≠ 0 by omega,
      show (-1 : ℤ) ≠ 1 by omega, show (0 : ℤ) ≠ 1 by omega, or_self, not_false_eq_true,
      Finset.sum_insert, Finset.sum_singleton]
    norm_num [hsw1, hsw2, hsw3]
  rw [hsum] at hdiff
  norm_num at hdiff

end ErratumOmegaCPrime2

end

end Papers.arxiv_2101_01778
