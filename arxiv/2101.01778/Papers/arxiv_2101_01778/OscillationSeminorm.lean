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
public import «Papers».arxiv_2101_01778.FellerSemigroup

/-!
# Finite-Circle Oscillation Seminorm $\Delta_y(u)$ and $\|u\|_\mathrm{osc}$

This module defines the single-site oscillation $\Delta_y(u)$ and total oscillation seminorm
$\|u\|_\mathrm{osc}$ on the finite-circle observable space $Z_n := \Sigma_{n+3} \to \mathbb{R}$,
establishing subadditivity, homogeneity, continuity, global oscillation control, and the uniform
cylinder-pullback bound for $\psi_{n+3} f$.

## Main declarations

- `Papers.arxiv_2101_01778.siteOsc`, `Papers.arxiv_2101_01778.totalOsc`: single-site and
  total oscillation seminorms on $\Sigma_N$ and $Z_n$.
- `Papers.arxiv_2101_01778.exists_flipAt_sub_eq_siteOsc`,
  `Papers.arxiv_2101_01778.continuous_totalOsc`: attainment of $\Delta_y(u)$ and continuity of
  $\|\cdot\|_\mathrm{osc}$.
- `Papers.arxiv_2101_01778.abs_sub_le_totalOsc`,
  `Papers.arxiv_2101_01778.totalOsc_psiCLM_le`: pointwise oscillation domination and bound
  $\|\psi_{n+3} f\|_\mathrm{osc} \le 2(2K+1)\|f\|$ for cylinder observables supported in
  $[-K, K]$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2101.01778`), Section 2
(``, lines 250–256), implementing Liggett's oscillation seminorm on finite-volume
circle approximations.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2101_01778

open MeasureTheory ProbabilityTheory

noncomputable section

/-! ### Finite-circle oscillation seminorm $\Delta_y(u)$ and $\|u\|_\mathrm{osc}$ -/

section OscillationSeminorm

/-- Single-site oscillation $\Delta_y(u) := \sup_{\eta \in \Sigma_N} |u(\eta_y) - u(\eta)|$. -/
def siteOsc (N : ℕ) (u : (PlayerSite N → Bool) → ℝ) (y : PlayerSite N) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun η : PlayerSite N → Bool ↦ |u (flipAt y η) - u η|

/-- Definitional unfolding of `siteOsc`. -/
theorem siteOsc_def (N : ℕ) (u : (PlayerSite N → Bool) → ℝ) (y : PlayerSite N) :
    siteOsc N u y =
      Finset.univ.sup' Finset.univ_nonempty fun η : PlayerSite N → Bool ↦
        |u (flipAt y η) - u η| := by
  simp [siteOsc]

/-- Total oscillation seminorm $\|u\|_\mathrm{osc} := \sum_{y \in \Sigma_{n+3}} \Delta_y(u)$
on $Z_n$. -/
def totalOsc (n : ℕ) (u : Z_N n) : ℝ :=
  ∑ y : PlayerSite (n + 3), siteOsc (n + 3) u y

/-- Definitional unfolding of `totalOsc`. -/
theorem totalOsc_def (n : ℕ) (u : Z_N n) :
    totalOsc n u = ∑ y : PlayerSite (n + 3), siteOsc (n + 3) u y := by
  simp [totalOsc]

/-- Every single-site oscillation satisfies `0 ≤ siteOsc N u y`. -/
theorem siteOsc_nonneg (N : ℕ) (u : (PlayerSite N → Bool) → ℝ) (y : PlayerSite N) :
    0 ≤ siteOsc N u y := by
  let η₀ : PlayerSite N → Bool := fun _ ↦ false
  rw [siteOsc_def]
  exact (abs_nonneg _).trans
    (Finset.le_sup' (fun η ↦ |u (flipAt y η) - u η|) (Finset.mem_univ η₀))

/-- Every difference `|u (flipAt y η) - u η|` is bounded above by `siteOsc N u y`. -/
theorem abs_sub_flipAt_le_siteOsc (N : ℕ) (u : (PlayerSite N → Bool) → ℝ) (y : PlayerSite N)
    (η : PlayerSite N → Bool) :
    |u (flipAt y η) - u η| ≤ siteOsc N u y := by
  rw [siteOsc_def]
  exact Finset.le_sup' (fun ξ ↦ |u (flipAt y ξ) - u ξ|) (Finset.mem_univ η)

/-- Directed difference bound `u (flipAt y η) - u η ≤ siteOsc N u y`. -/
theorem sub_flipAt_le_siteOsc (N : ℕ) (u : (PlayerSite N → Bool) → ℝ) (y : PlayerSite N)
    (η : PlayerSite N → Bool) :
    u (flipAt y η) - u η ≤ siteOsc N u y :=
  (le_abs_self _).trans (abs_sub_flipAt_le_siteOsc N u y η)

/-- At every site $y$, there exists a configuration $\eta$ attaining
$u(\eta_y) - u(\eta) = \Delta_y(u)$. -/
theorem exists_flipAt_sub_eq_siteOsc (N : ℕ) (u : (PlayerSite N → Bool) → ℝ)
    (y : PlayerSite N) :
    ∃ η : PlayerSite N → Bool, u (flipAt y η) - u η = siteOsc N u y := by
  obtain ⟨η₀, -, hη₀⟩ := Finset.exists_mem_eq_sup' (s := (Finset.univ : Finset _))
    Finset.univ_nonempty (fun η : PlayerSite N → Bool ↦ |u (flipAt y η) - u η|)
  rcases le_total 0 (u (flipAt y η₀) - u η₀) with hpos | hneg
  · exact ⟨η₀, by rw [siteOsc_def, hη₀, abs_of_nonneg hpos]⟩
  · refine ⟨flipAt y η₀, ?_⟩
    rw [siteOsc_def, hη₀, abs_of_nonpos hneg, flipAt_flipAt, neg_sub]

/-- Subadditivity of `siteOsc`. -/
theorem siteOsc_add_le (N : ℕ) (u v : (PlayerSite N → Bool) → ℝ) (y : PlayerSite N) :
    siteOsc N (u + v) y ≤ siteOsc N u y + siteOsc N v y := by
  rw [siteOsc_def]
  refine Finset.sup'_le Finset.univ_nonempty _ fun η _ ↦ ?_
  calc |(u + v) (flipAt y η) - (u + v) η|
      = |(u (flipAt y η) - u η) + (v (flipAt y η) - v η)| := by
        simp only [Pi.add_apply]; ring_nf
    _ ≤ |u (flipAt y η) - u η| + |v (flipAt y η) - v η| := abs_add_le _ _
    _ ≤ siteOsc N u y + siteOsc N v y :=
        add_le_add (abs_sub_flipAt_le_siteOsc N u y η) (abs_sub_flipAt_le_siteOsc N v y η)

/-- Absolute homogeneity of `siteOsc`. -/
theorem siteOsc_smul (N : ℕ) (c : ℝ) (u : (PlayerSite N → Bool) → ℝ) (y : PlayerSite N) :
    siteOsc N (c • u) y = |c| * siteOsc N u y := by
  refine le_antisymm ?_ ?_
  · rw [siteOsc_def]
    refine Finset.sup'_le Finset.univ_nonempty _ fun η _ ↦ ?_
    calc |(c • u) (flipAt y η) - (c • u) η|
        = |c| * |u (flipAt y η) - u η| := by
          simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub, abs_mul]
      _ ≤ |c| * siteOsc N u y :=
          mul_le_mul_of_nonneg_left (abs_sub_flipAt_le_siteOsc N u y η) (abs_nonneg c)
  · obtain ⟨η₀, -, hη₀⟩ := Finset.exists_mem_eq_sup' (s := (Finset.univ : Finset _))
      Finset.univ_nonempty (fun η : PlayerSite N → Bool ↦ |u (flipAt y η) - u η|)
    calc |c| * siteOsc N u y
        = |c| * |u (flipAt y η₀) - u η₀| := by rw [siteOsc_def, hη₀]
      _ = |(c • u) (flipAt y η₀) - (c • u) η₀| := by
          simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub, abs_mul]
      _ ≤ siteOsc N (c • u) y := abs_sub_flipAt_le_siteOsc N (c • u) y η₀

/-- Nonnegativity of `totalOsc`. -/
theorem totalOsc_nonneg (n : ℕ) (u : Z_N n) : 0 ≤ totalOsc n u := by
  rw [totalOsc_def]
  exact Finset.sum_nonneg fun y _ ↦ siteOsc_nonneg (n + 3) u y

/-- The zero observable has zero total oscillation. -/
@[simp]
theorem totalOsc_zero (n : ℕ) : totalOsc n 0 = 0 := by
  rw [totalOsc_def]
  refine Finset.sum_eq_zero fun y _ ↦ ?_
  refine le_antisymm ?_ (siteOsc_nonneg (n + 3) 0 y)
  rw [siteOsc_def]
  exact Finset.sup'_le _ _ fun _ _ ↦ by simp

/-- Subadditivity of `totalOsc`. -/
theorem totalOsc_add_le (n : ℕ) (u v : Z_N n) :
    totalOsc n (u + v) ≤ totalOsc n u + totalOsc n v := by
  simpa only [totalOsc_def, Finset.sum_add_distrib] using
    Finset.sum_le_sum fun y _ ↦ siteOsc_add_le (n + 3) u v y

/-- Absolute homogeneity of `totalOsc`. -/
theorem totalOsc_smul (n : ℕ) (c : ℝ) (u : Z_N n) :
    totalOsc n (c • u) = |c| * totalOsc n u := by
  simp only [totalOsc_def, siteOsc_smul, Finset.mul_sum]

/-- Subadditivity of `totalOsc` over finite sums. -/
theorem totalOsc_finset_sum_le {ι : Type*} (n : ℕ) (s : Finset ι) (u : ι → Z_N n) :
    totalOsc n (∑ i ∈ s, u i) ≤ ∑ i ∈ s, totalOsc n (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s his ih =>
    rw [Finset.sum_insert his, Finset.sum_insert his]
    exact le_trans (totalOsc_add_le n (u i) (∑ j ∈ s, u j)) (by linarith)

/-- Upper bound `totalOsc n u ≤ 2 * (n + 3) * ‖u‖`. -/
theorem totalOsc_le_norm (n : ℕ) (u : Z_N n) :
    totalOsc n u ≤ 2 * ((n : ℝ) + 3) * ‖u‖ := by
  have hsite : ∀ y : PlayerSite (n + 3), siteOsc (n + 3) u y ≤ 2 * ‖u‖ := fun y ↦ by
    rw [siteOsc_def]
    refine Finset.sup'_le Finset.univ_nonempty _ fun η _ ↦ ?_
    calc |u (flipAt y η) - u η|
        ≤ |u (flipAt y η)| + |u η| := abs_sub _ _
      _ ≤ ‖u‖ + ‖u‖ := add_le_add (norm_le_pi_norm u _) (norm_le_pi_norm u _)
      _ = 2 * ‖u‖ := by ring
  rw [totalOsc_def]
  calc ∑ y : PlayerSite (n + 3), siteOsc (n + 3) u y
      ≤ ∑ _ : PlayerSite (n + 3), (2 * ‖u‖) := Finset.sum_le_sum fun y _ ↦ hsite y
    _ = ((Fintype.card (PlayerSite (n + 3)) : ℕ) : ℝ) * (2 * ‖u‖) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ = 2 * ((n : ℝ) + 3) * ‖u‖ := by
        rw [card_playerSite (by omega : 1 ≤ n + 3)]; push_cast; ring

/-- Continuity of `totalOsc n` on `Z_N n`. -/
theorem continuous_totalOsc (n : ℕ) : Continuous (totalOsc n) := by
  rw [Metric.continuous_iff]
  intro u ε hε
  let C : ℝ := 2 * ((n : ℝ) + 3)
  have hC : 0 < C := by positivity
  refine ⟨ε / C, div_pos hε hC, fun v hv ↦ ?_⟩
  rw [dist_eq_norm] at hv
  rw [Real.dist_eq]
  have h1 : totalOsc n v - totalOsc n u ≤ totalOsc n (v - u) := by
    have h := totalOsc_add_le n (v - u) u
    simpa [sub_add_cancel] using h
  have h2 : totalOsc n u - totalOsc n v ≤ totalOsc n (v - u) := by
    have h := totalOsc_add_le n (u - v) v
    have hneg : totalOsc n (u - v) = totalOsc n (v - u) := by
      have : u - v = (-1 : ℝ) • (v - u) := by ext η; simp
      rw [this, totalOsc_smul, abs_neg, abs_one, one_mul]
    rw [hneg] at h
    simpa [sub_add_cancel] using h
  have habs : |totalOsc n v - totalOsc n u| ≤ totalOsc n (v - u) :=
    abs_le.mpr ⟨by linarith, h1⟩
  calc |totalOsc n v - totalOsc n u|
      ≤ C * ‖v - u‖ := habs.trans (totalOsc_le_norm n (v - u))
    _ < C * (ε / C) := mul_lt_mul_of_pos_left hv hC
    _ = ε := mul_div_cancel₀ ε hC.ne'

private theorem abs_sub_le_sum_filter_siteOsc (N : ℕ) (u : (PlayerSite N → Bool) → ℝ) :
    ∀ (k : ℕ) (ζ₁ ζ₂ : PlayerSite N → Bool),
      (Finset.univ.filter fun y ↦ ζ₁ y ≠ ζ₂ y).card = k →
      |u ζ₁ - u ζ₂| ≤ ∑ y ∈ Finset.univ.filter (fun y ↦ ζ₁ y ≠ ζ₂ y), siteOsc N u y
  | 0, ζ₁, ζ₂, hcard => by
    have hempty : (Finset.univ.filter fun y ↦ ζ₁ y ≠ ζ₂ y) = ∅ :=
      Finset.card_eq_zero.mp hcard
    have heq : ζ₁ = ζ₂ := by
      ext y
      by_contra hne
      have hy : y ∈ Finset.univ.filter fun y ↦ ζ₁ y ≠ ζ₂ y :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ y, hne⟩
      rw [hempty] at hy
      exact Finset.notMem_empty y hy
    subst heq
    simp
  | k + 1, ζ₁, ζ₂, hcard => by
    have hne : (Finset.univ.filter fun y ↦ ζ₁ y ≠ ζ₂ y).Nonempty :=
      Finset.card_pos.mp (by omega)
    obtain ⟨y₀, hy₀⟩ := hne
    have hy₀diff : ζ₁ y₀ ≠ ζ₂ y₀ := (Finset.mem_filter.mp hy₀).2
    let ζ' : PlayerSite N → Bool := flipAt y₀ ζ₁
    have hy₀eq : ζ' y₀ = ζ₂ y₀ := by
      dsimp only [ζ']
      rw [flipAt_self]
      cases h1 : ζ₁ y₀ <;> cases h2 : ζ₂ y₀ <;> simp_all
    have hfilter :
        (Finset.univ.filter fun y ↦ ζ' y ≠ ζ₂ y) =
          (Finset.univ.filter fun y ↦ ζ₁ y ≠ ζ₂ y).erase y₀ := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ζ']
      by_cases hy : y = y₀
      · subst hy; exact ⟨fun h ↦ absurd hy₀eq h, fun h ↦ absurd rfl h.1⟩
      · rw [flipAt_of_ne ζ₁ hy]
        exact ⟨fun h ↦ ⟨hy, h⟩, fun h ↦ h.2⟩
    have hcard' : (Finset.univ.filter fun y ↦ ζ' y ≠ ζ₂ y).card = k := by
      rw [hfilter, Finset.card_erase_of_mem hy₀, hcard]
      omega
    have ih := abs_sub_le_sum_filter_siteOsc N u k ζ' ζ₂ hcard'
    rw [hfilter] at ih
    calc |u ζ₁ - u ζ₂|
        ≤ |u ζ₁ - u ζ'| + |u ζ' - u ζ₂| := abs_sub_le _ _ _
      _ = |u (flipAt y₀ ζ₁) - u ζ₁| + |u ζ' - u ζ₂| := by rw [abs_sub_comm (u ζ₁)]
      _ ≤ siteOsc N u y₀ +
            ∑ y ∈ (Finset.univ.filter fun y ↦ ζ₁ y ≠ ζ₂ y).erase y₀, siteOsc N u y :=
          add_le_add (abs_sub_flipAt_le_siteOsc N u y₀ ζ₁) ih
      _ = ∑ y ∈ Finset.univ.filter fun y ↦ ζ₁ y ≠ ζ₂ y, siteOsc N u y :=
          Finset.add_sum_erase _ _ hy₀

/-- Global oscillation bound `|u ζ₁ - u ζ₂| ≤ totalOsc n u` for any configurations
`ζ₁, ζ₂ : PlayerSite (n + 3) → Bool`. -/
theorem abs_sub_le_totalOsc (n : ℕ) (u : Z_N n) (ζ₁ ζ₂ : PlayerSite (n + 3) → Bool) :
    |u ζ₁ - u ζ₂| ≤ totalOsc n u := by
  have h1 := abs_sub_le_sum_filter_siteOsc (n + 3) u
    (Finset.univ.filter fun y ↦ ζ₁ y ≠ ζ₂ y).card ζ₁ ζ₂ rfl
  rw [totalOsc_def]
  exact h1.trans <| Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    fun y _ _ ↦ siteOsc_nonneg (n + 3) u y

/-- Oscillation bound on the pullback of a cylinder function supported on `[-K, K]`. -/
theorem totalOsc_psiCLM_le {K : ℕ} {f : C(ℤ → Bool, ℝ)}
    (hf : HasCylinderSupport (Finset.Icc (-(K : ℤ)) (K : ℤ)) f) (n : ℕ) :
    totalOsc n (psiCLM n f) ≤ (2 * (K : ℝ) + 1) * (2 * ‖f‖) := by
  let S : Finset (PlayerSite (n + 3)) :=
    Finset.univ.filter fun y ↦ y.1 ∈ Finset.Icc (-(K : ℤ)) (K : ℤ)
  have hzero : ∀ y : PlayerSite (n + 3), y ∉ S → siteOsc (n + 3) (psiCLM n f) y = 0 := by
    intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, S] at hy
    refine le_antisymm ?_ (siteOsc_nonneg (n + 3) _ y)
    rw [siteOsc_def]
    refine Finset.sup'_le Finset.univ_nonempty _ fun η _ ↦ ?_
    rw [psiCLM_apply, psiCLM_apply, embedConfig_flipAt]
    have heq : f (flipAt y.1 (embedConfig (n + 3) η)) = f (embedConfig (n + 3) η) := by
      refine hf fun z hz ↦ ?_
      have hzy : z ≠ y.1 := fun h ↦ hy (h ▸ hz)
      exact flipAt_of_ne _ hzy
    rw [heq, sub_self, abs_zero]
  have hsite : ∀ y : PlayerSite (n + 3), siteOsc (n + 3) (psiCLM n f) y ≤ 2 * ‖f‖ := fun y ↦ by
    rw [siteOsc_def]
    refine Finset.sup'_le Finset.univ_nonempty _ fun η _ ↦ ?_
    calc |psiCLM n f (flipAt y η) - psiCLM n f η|
        ≤ |psiCLM n f (flipAt y η)| + |psiCLM n f η| := abs_sub _ _
      _ ≤ ‖f‖ + ‖f‖ := by
          rw [psiCLM_apply, psiCLM_apply]
          exact add_le_add (f.norm_coe_le_norm _) (f.norm_coe_le_norm _)
      _ = 2 * ‖f‖ := by ring
  have hcard : S.card ≤ 2 * K + 1 := by
    have hinj : Set.InjOn (fun y : PlayerSite (n + 3) ↦ y.1) (S : Set (PlayerSite (n + 3))) :=
      fun _ _ _ _ h ↦ Subtype.ext h
    have himg : Finset.image (fun y : PlayerSite (n + 3) ↦ y.1) S ⊆
        Finset.Icc (-(K : ℤ)) (K : ℤ) := by
      intro z hz
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
      exact (Finset.mem_filter.mp hy).2
    have hle : S.card ≤ (Finset.Icc (-(K : ℤ)) (K : ℤ)).card := by
      rw [← Finset.card_image_of_injOn hinj]
      exact Finset.card_le_card himg
    rw [Int.card_Icc] at hle
    omega
  rw [totalOsc_def]
  calc ∑ y : PlayerSite (n + 3), siteOsc (n + 3) (psiCLM n f) y
      = ∑ y ∈ S, siteOsc (n + 3) (psiCLM n f) y :=
        (Finset.sum_subset (Finset.filter_subset _ _) fun y _ hy ↦ hzero y hy).symm
    _ ≤ ∑ _ ∈ S, (2 * ‖f‖) := Finset.sum_le_sum fun y _ ↦ hsite y
    _ = (S.card : ℝ) * (2 * ‖f‖) := by simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * (K : ℝ) + 1) * (2 * ‖f‖) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact_mod_cast hcard

end OscillationSeminorm

end

end Papers.arxiv_2101_01778
