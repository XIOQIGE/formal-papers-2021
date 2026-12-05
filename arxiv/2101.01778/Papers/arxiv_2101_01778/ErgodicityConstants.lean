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
# Liggett Basic-Inequality Constants $M$ and $\varepsilon$ for Game $C'$

This module formalizes Section 2 (``) of Choi (2021), evaluating the total
variation interaction bound $M$ and minimum single-site flip rate $\varepsilon$ for the
interacting particle system generator $\Omega_{C'} := \gamma \Omega_{A'} + (1 - \gamma) \Omega_B$
on $\Sigma := \{0, 1\}^{\mathbb{Z}}$.

## Main declarations

- `Papers.arxiv_2101_01778.jumpMeasureSingleton`, `Papers.arxiv_2101_01778.jumpMeasurePair`:
  finite jump measures $c_{\{x\}}(\eta, G)$ and $c_{\{x, x+1\}}(\eta, H)$ representing
  $\Omega_{C'}$ in Liggett's general form.
- `Papers.arxiv_2101_01778.tvDiffSingleton_eq`,
  `Papers.arxiv_2101_01778.sup_tvDiffPair_succ`: exact total-variation differences under
  single-site perturbations $\eta_u$.
- `Papers.arxiv_2101_01778.rateAPrimeInf_add_flipAt`,
  `Papers.arxiv_2101_01778.rateBInf_add_flipAt`: unit complementary flip-rate identities
  $c'(u, \eta) + c'(u, \eta_u) = 1$ and $c(u, \eta) + c(u, \eta_u) = 1$.
- `Papers.arxiv_2101_01778.liggettM`, `Papers.arxiv_2101_01778.liggettEps`: explicit closed-form
  formulas for Liggett's basic-inequality constants $M$ and $\varepsilon$.
- `Papers.arxiv_2101_01778.liggettM_lt_liggettEps_iff`: exact equivalence
  $M < \varepsilon \iff \text{ergodicityCondition}(p, \gamma)$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2101.01778`):
- `` (lines 173–177): `jumpMeasureSingleton`, `jumpMeasurePair`.
- `` (lines 181–220): `tvDiffSingleton_eq`, `sup_tvDiffPair_succ`, `liggettM`.
- `` (lines 223–248): `rateAPrimeInf_add_flipAt`, `rateBInf_add_flipAt`,
  `liggettEps`.
- `` (lines 250–256): `liggettM_lt_liggettEps_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2101_01778

noncomputable section

/-! ### Jump measures $c_{\{x\}}(\eta, G)$ and $c_{\{x, x+1\}}(\eta, H)$ -/

section JumpMeasures

/-- Single-site jump measure $c_{\{x\}}(\eta, G) := \delta_{1 - \eta(x)}(G)
[\gamma c'(x, \eta) + (1 - \gamma) c(x, \eta)]$ for $G \subseteq \{0, 1\}$. -/
def jumpMeasureSingleton (p : Fin 4 → ℝ) (γ : ℝ) (x : ℤ) (η : ℤ → Bool)
    (G : Finset Bool) : ℝ :=
  (if (!η x) ∈ G then (1 : ℝ) else 0) *
    (γ * rateAPrimeInf x η + (1 - γ) * rateBInf p x η)

/-- Nearest-neighbor pair jump measure
$c_{\{x, x+1\}}(\eta, H) := \delta_{(\eta(x+1), \eta(x))}(H) \frac{\gamma}{2}
\mathbf{1}_{\{\eta(x) \ne \eta(x+1)\}}$ for $H \subseteq \{0, 1\}^2$. -/
def jumpMeasurePair (γ : ℝ) (x : ℤ) (η : ℤ → Bool) (H : Finset (Bool × Bool)) : ℝ :=
  (if (η (x + 1), η x) ∈ H then (1 : ℝ) else 0) *
    ((γ / 2) * (if η x ≠ η (x + 1) then (1 : ℝ) else 0))

/-- For $u \ne x$, the total variation distance
$\sup_{G \subseteq \{0, 1\}} |c_{\{x\}}(\eta, G) - c_{\{x\}}(\eta_u, G)|$ equals
$|\gamma c'(x, \eta) + (1 - \gamma) c(x, \eta) -
[\gamma c'(x, \eta_u) + (1 - \gamma) c(x, \eta_u)]|$. -/
theorem tvDiffSingleton_eq (p : Fin 4 → ℝ) (γ : ℝ) {x u : ℤ} (hux : u ≠ x)
    (η : ℤ → Bool) :
    (⨆ G : Finset Bool,
      |jumpMeasureSingleton p γ x η G - jumpMeasureSingleton p γ x (flipAt u η) G|) =
      |(γ * rateAPrimeInf x η + (1 - γ) * rateBInf p x η) -
       (γ * rateAPrimeInf x (flipAt u η) + (1 - γ) * rateBInf p x (flipAt u η))| := by
  have hflipx : flipAt u η x = η x := flipAt_of_ne η hux.symm
  have hval : ∀ G : Finset Bool,
      |jumpMeasureSingleton p γ x η G - jumpMeasureSingleton p γ x (flipAt u η) G| =
        (if (!η x) ∈ G then (1 : ℝ) else 0) *
          |(γ * rateAPrimeInf x η + (1 - γ) * rateBInf p x η) -
           (γ * rateAPrimeInf x (flipAt u η) + (1 - γ) * rateBInf p x (flipAt u η))| := by
    intro G
    unfold jumpMeasureSingleton
    rw [hflipx, ← mul_sub, abs_mul]
    split_ifs <;> simp
  simp_rw [hval]
  refine le_antisymm ?_ ?_
  · refine ciSup_le fun G ↦ ?_
    split_ifs <;> simp
  · have hle := le_ciSup (f := fun G : Finset Bool ↦
      (if (!η x) ∈ G then (1 : ℝ) else 0) *
        |(γ * rateAPrimeInf x η + (1 - γ) * rateBInf p x η) -
         (γ * rateAPrimeInf x (flipAt u η) + (1 - γ) * rateBInf p x (flipAt u η))|)
      (Set.finite_range _).bddAbove {!η x}
    simpa using hle

/-- For $v \notin \{x, x + 1\}$, perturbing $\eta$ at $v$ leaves $c_{\{x, x+1\}}(\eta, H)$
unchanged. -/
theorem jumpMeasurePair_flipAt_of_ne (γ : ℝ) {x v : ℤ} (hvx : v ≠ x) (hvx1 : v ≠ x + 1)
    (η : ℤ → Bool) (H : Finset (Bool × Bool)) :
    jumpMeasurePair γ x (flipAt v η) H = jumpMeasurePair γ x η H := by
  unfold jumpMeasurePair
  rw [flipAt_of_ne η hvx.symm, flipAt_of_ne η hvx1.symm]

/-- For $0 \le \gamma$, the supremum over $\eta \in \Sigma$ and $H \subseteq \{0, 1\}^2$ of
$|c_{\{x, x+1\}}(\eta, H) - c_{\{x, x+1\}}(\eta_{x+1}, H)|$ equals $\gamma / 2$. -/
theorem sup_tvDiffPair_succ {γ : ℝ} (hγ : 0 ≤ γ) (x : ℤ) :
    (⨆ η : ℤ → Bool, ⨆ H : Finset (Bool × Bool),
      |jumpMeasurePair γ x η H - jumpMeasurePair γ x (flipAt (x + 1) η) H|) = γ / 2 := by
  have hxne : x ≠ x + 1 := by omega
  have hhalf : 0 ≤ γ / 2 := by linarith
  have hpoint : ∀ (η : ℤ → Bool) (H : Finset (Bool × Bool)),
      |jumpMeasurePair γ x η H - jumpMeasurePair γ x (flipAt (x + 1) η) H| ≤ γ / 2 := by
    intro η H
    unfold jumpMeasurePair
    rw [flipAt_of_ne η hxne, flipAt_self]
    by_cases heq : η x = η (x + 1)
    · have hne : η x ≠ !η (x + 1) := by cases hb : η (x + 1) <;> simp [heq, hb]
      simp only [ne_eq, heq, not_true_eq_false, ↓reduceIte, mul_zero, zero_sub, abs_neg]
      split_ifs <;> simp [abs_of_nonneg hhalf, hhalf]
    · have hne2 : ¬ (η x ≠ !η (x + 1)) := by
        cases ha : η x <;> cases hb : η (x + 1) <;> simp_all
      simp only [ne_eq, heq, not_false_eq_true, ↓reduceIte, mul_one, hne2, mul_zero, sub_zero]
      split_ifs <;> simp [abs_of_nonneg hhalf, hhalf]
  refine le_antisymm ?_ ?_
  · refine ciSup_le fun η ↦ ciSup_le fun H ↦ hpoint η H
  · let η₀ : ℤ → Bool := fun y ↦ decide (y = x + 1)
    let H₀ : Finset (Bool × Bool) := {(true, false)}
    have hge1 : (⨆ H : Finset (Bool × Bool),
        |jumpMeasurePair γ x η₀ H - jumpMeasurePair γ x (flipAt (x + 1) η₀) H|) ≤
        (⨆ η : ℤ → Bool, ⨆ H : Finset (Bool × Bool),
          |jumpMeasurePair γ x η H - jumpMeasurePair γ x (flipAt (x + 1) η) H|) := by
      refine le_ciSup (f := fun η : ℤ → Bool ↦ ⨆ H : Finset (Bool × Bool),
        |jumpMeasurePair γ x η H - jumpMeasurePair γ x (flipAt (x + 1) η) H|) ?_ η₀
      refine ⟨γ / 2, ?_⟩
      rintro _ ⟨η, rfl⟩
      exact ciSup_le fun H ↦ hpoint η H
    have hge2 : |jumpMeasurePair γ x η₀ H₀ - jumpMeasurePair γ x (flipAt (x + 1) η₀) H₀| ≤
        ⨆ H : Finset (Bool × Bool),
          |jumpMeasurePair γ x η₀ H - jumpMeasurePair γ x (flipAt (x + 1) η₀) H| :=
      le_ciSup (f := fun H : Finset (Bool × Bool) ↦
        |jumpMeasurePair γ x η₀ H - jumpMeasurePair γ x (flipAt (x + 1) η₀) H|)
        (Set.finite_range _).bddAbove H₀
    have heval : |jumpMeasurePair γ x η₀ H₀ - jumpMeasurePair γ x (flipAt (x + 1) η₀) H₀| =
        γ / 2 := by
      have hx0 : η₀ x = false := by simp [η₀]
      have hx1 : η₀ (x + 1) = true := by simp [η₀]
      unfold jumpMeasurePair
      rw [flipAt_of_ne η₀ hxne, flipAt_self, hx0, hx1]
      simp [H₀, abs_of_nonneg hhalf]
    linarith

end JumpMeasures

/-! ### Rate identities and evaluation of $M$ and $\varepsilon$ -/

section ConstantsEvaluation

/-- Complementary flip-rate sum for game $A'$: $c'(u, \eta) + c'(u, \eta_u) = 1$. -/
theorem rateAPrimeInf_add_flipAt (u : ℤ) (η : ℤ → Bool) :
    rateAPrimeInf u η + rateAPrimeInf u (flipAt u η) = 1 := by
  have h1 : u + 1 ≠ u := by omega
  have h2 : u - 1 ≠ u := by omega
  simp only [rateAPrimeInf_apply, flipAt_self, flipAt_of_ne η h1, flipAt_of_ne η h2]
  cases ha : η u <;> cases hb : η (u + 1) <;> cases hc : η (u - 1) <;> norm_num

/-- Complementary flip-rate sum for game $B$: $c(u, \eta) + c(u, \eta_u) = 1$. -/
theorem rateBInf_add_flipAt (p : Fin 4 → ℝ) (u : ℤ) (η : ℤ → Bool) :
    rateBInf p u η + rateBInf p u (flipAt u η) = 1 := by
  have h1 : u - 1 ≠ u := by omega
  have h2 : u + 1 ≠ u := by omega
  have hm : neighborCodeInf u (flipAt u η) = neighborCodeInf u η := by
    simp only [neighborCodeInf_apply, flipAt_of_ne η h1, flipAt_of_ne η h2]
  simp only [rateBInf_apply, flipAt_self, hm]
  cases hb : η u <;> simp

/-- Combined single-site flip rate sum for game $C'$:
$\gamma [c'(u, \eta) + c'(u, \eta_u)] + (1 - \gamma) [c(u, \eta) + c(u, \eta_u)] = 1$. -/
theorem combinedRate_add_flipAt (p : Fin 4 → ℝ) (γ : ℝ) (u : ℤ) (η : ℤ → Bool) :
    (γ * rateAPrimeInf u η + (1 - γ) * rateBInf p u η) +
      (γ * rateAPrimeInf u (flipAt u η) + (1 - γ) * rateBInf p u (flipAt u η)) = 1 := by
  linear_combination γ * rateAPrimeInf_add_flipAt u η +
    (1 - γ) * rateBInf_add_flipAt p u η

/-- For $u \notin \{x - 1, x, x + 1\}$, perturbing $\eta$ at $u$ leaves both $c'(x, \eta)$ and
$c(x, \eta)$ unchanged. -/
theorem rates_flipAt_of_not_neighbor (p : Fin 4 → ℝ) (γ : ℝ) {x u : ℤ}
    (hu0 : u ≠ x) (hu1 : u ≠ x + 1) (hu2 : u ≠ x - 1) (η : ℤ → Bool) :
    γ * rateAPrimeInf x (flipAt u η) + (1 - γ) * rateBInf p x (flipAt u η) =
      γ * rateAPrimeInf x η + (1 - γ) * rateBInf p x η := by
  simp only [rateAPrimeInf_apply, rateBInf_apply, neighborCodeInf_apply,
    flipAt_of_ne η hu0.symm, flipAt_of_ne η hu1.symm, flipAt_of_ne η hu2.symm]

private def rightOscFormula (p : Fin 4 → ℝ) (γ : ℝ) (bm1 bx bp1 : Bool) : ℝ :=
  |γ * (((if bx = bp1 then (1 : ℝ) else 0) + (if bx = bm1 then 1 else 0)) / 2 -
        ((if bx = !bp1 then (1 : ℝ) else 0) + (if bx = bm1 then 1 else 0)) / 2) +
   (1 - γ) * ((if bx then 1 - p ⟨2 * (if bm1 then 1 else 0) + (if bp1 then 1 else 0),
                                   by split_ifs <;> omega⟩
               else p ⟨2 * (if bm1 then 1 else 0) + (if bp1 then 1 else 0),
                       by split_ifs <;> omega⟩) -
              (if bx then 1 - p ⟨2 * (if bm1 then 1 else 0) + (if !bp1 then 1 else 0),
                                   by split_ifs <;> omega⟩
               else p ⟨2 * (if bm1 then 1 else 0) + (if !bp1 then 1 else 0),
                       by split_ifs <;> omega⟩))|

private theorem rightOscFormula_le (p : Fin 4 → ℝ) (γ : ℝ) (bm1 bx bp1 : Bool) :
    rightOscFormula p γ bm1 bx bp1 ≤
      max |γ / 2 + (1 - γ) * (p 0 - p 1)| |γ / 2 + (1 - γ) * (p 2 - p 3)| := by
  cases bm1 <;> cases bx <;> cases bp1 <;>
    simp only [rightOscFormula, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
      Bool.not_false, Bool.not_true]
  all_goals
    have hfin0 : (⟨2 * 0 + 0, by omega⟩ : Fin 4) = 0 := rfl
    have hfin1 : (⟨2 * 0 + 1, by omega⟩ : Fin 4) = 1 := rfl
    have hfin2 : (⟨2 * 1 + 0, by omega⟩ : Fin 4) = 2 := rfl
    have hfin3 : (⟨2 * 1 + 1, by omega⟩ : Fin 4) = 3 := rfl
    simp only [hfin0, hfin1, hfin2, hfin3]
    solve
    | refine le_max_of_le_left (le_of_eq (abs_eq_abs.mpr (Or.inl ?_))); ring
    | refine le_max_of_le_left (le_of_eq (abs_eq_abs.mpr (Or.inr ?_))); ring
    | refine le_max_of_le_right (le_of_eq (abs_eq_abs.mpr (Or.inl ?_))); ring
    | refine le_max_of_le_right (le_of_eq (abs_eq_abs.mpr (Or.inr ?_))); ring

private theorem rightOsc_eq_formula (p : Fin 4 → ℝ) (γ : ℝ) (x : ℤ) (η : ℤ → Bool) :
    |γ * (rateAPrimeInf x η - rateAPrimeInf x (flipAt (x + 1) η)) +
     (1 - γ) * (rateBInf p x η - rateBInf p x (flipAt (x + 1) η))| =
      rightOscFormula p γ (η (x - 1)) (η x) (η (x + 1)) := by
  have hxm1 : x - 1 ≠ x + 1 := by omega
  have hx0 : x ≠ x + 1 := by omega
  simp only [rateAPrimeInf_apply, rateBInf_apply, neighborCodeInf_apply,
    flipAt_self, flipAt_of_ne η hxm1, flipAt_of_ne η hx0, rightOscFormula]

/-- Explicit closed-form evaluation of the right-neighbor oscillation supremum:
$\sup_{\eta \in \Sigma} |\gamma[c'(x, \eta) - c'(x, \eta_{x+1})] +
(1 - \gamma)[c(x, \eta) - c(x, \eta_{x+1})]| =
\max(|\frac{\gamma}{2} + (1 - \gamma)(p_0 - p_1)|,
     |\frac{\gamma}{2} + (1 - \gamma)(p_2 - p_3)|)$. -/
theorem sup_rightNeighbor_oscillation (p : Fin 4 → ℝ) (γ : ℝ) (x : ℤ) :
    (⨆ η : ℤ → Bool,
      |γ * (rateAPrimeInf x η - rateAPrimeInf x (flipAt (x + 1) η)) +
       (1 - γ) * (rateBInf p x η - rateBInf p x (flipAt (x + 1) η))|) =
      max |γ / 2 + (1 - γ) * (p 0 - p 1)| |γ / 2 + (1 - γ) * (p 2 - p 3)| := by
  have hpoint : ∀ η : ℤ → Bool,
      |γ * (rateAPrimeInf x η - rateAPrimeInf x (flipAt (x + 1) η)) +
       (1 - γ) * (rateBInf p x η - rateBInf p x (flipAt (x + 1) η))| ≤
        max |γ / 2 + (1 - γ) * (p 0 - p 1)| |γ / 2 + (1 - γ) * (p 2 - p 3)| := fun η ↦ by
    rw [rightOsc_eq_formula]; exact rightOscFormula_le p γ _ _ _
  refine le_antisymm (ciSup_le hpoint) ?_
  have hbdd : BddAbove (Set.range fun η : ℤ → Bool ↦
      |γ * (rateAPrimeInf x η - rateAPrimeInf x (flipAt (x + 1) η)) +
       (1 - γ) * (rateBInf p x η - rateBInf p x (flipAt (x + 1) η))|) :=
    ⟨_, fun _ ⟨η, hη⟩ ↦ by rw [← hη]; exact hpoint η⟩
  refine max_le ?_ ?_
  · have hle := le_ciSup hbdd (fun _ ↦ false)
    rw [rightOsc_eq_formula] at hle
    have heval : rightOscFormula p γ false false false =
        |γ / 2 + (1 - γ) * (p 0 - p 1)| := by
      simp only [rightOscFormula, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
      have hfin0 : (⟨2 * 0 + 0, by omega⟩ : Fin 4) = 0 := rfl
      have hfin1 : (⟨2 * 0 + 1, by omega⟩ : Fin 4) = 1 := rfl
      rw [hfin0, hfin1]; ring_nf
    linarith
  · have hle := le_ciSup hbdd (fun y ↦ decide (y = x - 1))
    rw [rightOsc_eq_formula] at hle
    have h1 : decide (x - 1 = x - 1) = true := decide_eq_true rfl
    have h2 : decide (x = x - 1) = false := decide_eq_false (by omega)
    have h3 : decide (x + 1 = x - 1) = false := decide_eq_false (by omega)
    rw [h1, h2, h3] at hle
    have heval : rightOscFormula p γ true false false =
        |γ / 2 + (1 - γ) * (p 2 - p 3)| := by
      simp only [rightOscFormula, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
      have hfin2 : (⟨2 * 1 + 0, by omega⟩ : Fin 4) = 2 := rfl
      have hfin3 : (⟨2 * 1 + 1, by omega⟩ : Fin 4) = 3 := rfl
      rw [hfin2, hfin3]; ring_nf
    linarith

private def leftOscFormula (p : Fin 4 → ℝ) (γ : ℝ) (bm1 bx bp1 : Bool) : ℝ :=
  |γ * (((if bx = bp1 then (1 : ℝ) else 0) + (if bx = bm1 then 1 else 0)) / 2 -
        ((if bx = bp1 then (1 : ℝ) else 0) + (if bx = !bm1 then 1 else 0)) / 2) +
   (1 - γ) * ((if bx then 1 - p ⟨2 * (if bm1 then 1 else 0) + (if bp1 then 1 else 0),
                                   by split_ifs <;> omega⟩
               else p ⟨2 * (if bm1 then 1 else 0) + (if bp1 then 1 else 0),
                       by split_ifs <;> omega⟩) -
              (if bx then 1 - p ⟨2 * (if !bm1 then 1 else 0) + (if bp1 then 1 else 0),
                                   by split_ifs <;> omega⟩
               else p ⟨2 * (if !bm1 then 1 else 0) + (if bp1 then 1 else 0),
                       by split_ifs <;> omega⟩))|

private theorem leftOscFormula_le (p : Fin 4 → ℝ) (γ : ℝ) (bm1 bx bp1 : Bool) :
    leftOscFormula p γ bm1 bx bp1 ≤
      max |γ / 2 + (1 - γ) * (p 0 - p 2)| |γ / 2 + (1 - γ) * (p 1 - p 3)| := by
  cases bm1 <;> cases bx <;> cases bp1 <;>
    simp only [leftOscFormula, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
      Bool.not_false, Bool.not_true]
  all_goals
    have hfin0 : (⟨2 * 0 + 0, by omega⟩ : Fin 4) = 0 := rfl
    have hfin1 : (⟨2 * 0 + 1, by omega⟩ : Fin 4) = 1 := rfl
    have hfin2 : (⟨2 * 1 + 0, by omega⟩ : Fin 4) = 2 := rfl
    have hfin3 : (⟨2 * 1 + 1, by omega⟩ : Fin 4) = 3 := rfl
    simp only [hfin0, hfin1, hfin2, hfin3]
    solve
    | refine le_max_of_le_left (le_of_eq (abs_eq_abs.mpr (Or.inl ?_))); ring
    | refine le_max_of_le_left (le_of_eq (abs_eq_abs.mpr (Or.inr ?_))); ring
    | refine le_max_of_le_right (le_of_eq (abs_eq_abs.mpr (Or.inl ?_))); ring
    | refine le_max_of_le_right (le_of_eq (abs_eq_abs.mpr (Or.inr ?_))); ring

private theorem leftOsc_eq_formula (p : Fin 4 → ℝ) (γ : ℝ) (x : ℤ) (η : ℤ → Bool) :
    |γ * (rateAPrimeInf x η - rateAPrimeInf x (flipAt (x - 1) η)) +
     (1 - γ) * (rateBInf p x η - rateBInf p x (flipAt (x - 1) η))| =
      leftOscFormula p γ (η (x - 1)) (η x) (η (x + 1)) := by
  have hxp1 : x + 1 ≠ x - 1 := by omega
  have hx0 : x ≠ x - 1 := by omega
  simp only [rateAPrimeInf_apply, rateBInf_apply, neighborCodeInf_apply,
    flipAt_self, flipAt_of_ne η hxp1, flipAt_of_ne η hx0, leftOscFormula]

/-- Explicit closed-form evaluation of the left-neighbor oscillation supremum:
$\sup_{\eta \in \Sigma} |\gamma[c'(x, \eta) - c'(x, \eta_{x-1})] +
(1 - \gamma)[c(x, \eta) - c(x, \eta_{x-1})]| =
\max(|\frac{\gamma}{2} + (1 - \gamma)(p_0 - p_2)|,
     |\frac{\gamma}{2} + (1 - \gamma)(p_1 - p_3)|)$. -/
theorem sup_leftNeighbor_oscillation (p : Fin 4 → ℝ) (γ : ℝ) (x : ℤ) :
    (⨆ η : ℤ → Bool,
      |γ * (rateAPrimeInf x η - rateAPrimeInf x (flipAt (x - 1) η)) +
       (1 - γ) * (rateBInf p x η - rateBInf p x (flipAt (x - 1) η))|) =
      max |γ / 2 + (1 - γ) * (p 0 - p 2)| |γ / 2 + (1 - γ) * (p 1 - p 3)| := by
  have hpoint : ∀ η : ℤ → Bool,
      |γ * (rateAPrimeInf x η - rateAPrimeInf x (flipAt (x - 1) η)) +
       (1 - γ) * (rateBInf p x η - rateBInf p x (flipAt (x - 1) η))| ≤
        max |γ / 2 + (1 - γ) * (p 0 - p 2)| |γ / 2 + (1 - γ) * (p 1 - p 3)| := fun η ↦ by
    rw [leftOsc_eq_formula]; exact leftOscFormula_le p γ _ _ _
  refine le_antisymm (ciSup_le hpoint) ?_
  have hbdd : BddAbove (Set.range fun η : ℤ → Bool ↦
      |γ * (rateAPrimeInf x η - rateAPrimeInf x (flipAt (x - 1) η)) +
       (1 - γ) * (rateBInf p x η - rateBInf p x (flipAt (x - 1) η))|) :=
    ⟨_, fun _ ⟨η, hη⟩ ↦ by rw [← hη]; exact hpoint η⟩
  refine max_le ?_ ?_
  · have hle := le_ciSup hbdd (fun _ ↦ false)
    rw [leftOsc_eq_formula] at hle
    have heval : leftOscFormula p γ false false false =
        |γ / 2 + (1 - γ) * (p 0 - p 2)| := by
      simp only [leftOscFormula, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
      have hfin0 : (⟨2 * 0 + 0, by omega⟩ : Fin 4) = 0 := rfl
      have hfin2 : (⟨2 * 1 + 0, by omega⟩ : Fin 4) = 2 := rfl
      rw [hfin0, hfin2]; ring_nf
    linarith
  · have hle := le_ciSup hbdd (fun y ↦ decide (y = x + 1))
    rw [leftOsc_eq_formula] at hle
    have h1 : decide (x - 1 = x + 1) = false := decide_eq_false (by omega)
    have h2 : decide (x = x + 1) = false := decide_eq_false (by omega)
    have h3 : decide (x + 1 = x + 1) = true := decide_eq_true rfl
    rw [h1, h2, h3] at hle
    have heval : leftOscFormula p γ false false true =
        |γ / 2 + (1 - γ) * (p 1 - p 3)| := by
      simp only [leftOscFormula, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
      have hfin1 : (⟨2 * 0 + 1, by omega⟩ : Fin 4) = 1 := rfl
      have hfin3 : (⟨2 * 1 + 1, by omega⟩ : Fin 4) = 3 := rfl
      rw [hfin1, hfin3]; ring_nf
    linarith

/-- Liggett's oscillation constant $M$ for $\Omega_{C'}$:
$M = \max(|\frac{\gamma}{2} + (1 - \gamma)(p_0 - p_1)|,
          |\frac{\gamma}{2} + (1 - \gamma)(p_2 - p_3)|) +
     \max(|\frac{\gamma}{2} + (1 - \gamma)(p_0 - p_2)|,
          |\frac{\gamma}{2} + (1 - \gamma)(p_1 - p_3)|) + \gamma$. -/
def liggettM (p : Fin 4 → ℝ) (γ : ℝ) : ℝ :=
  max |γ / 2 + (1 - γ) * (p 0 - p 1)| |γ / 2 + (1 - γ) * (p 2 - p 3)| +
    max |γ / 2 + (1 - γ) * (p 0 - p 2)| |γ / 2 + (1 - γ) * (p 1 - p 3)| + γ

/-- Pointwise evaluation of `liggettM`. -/
@[simp, grind =]
theorem liggettM_apply (p : Fin 4 → ℝ) (γ : ℝ) :
    liggettM p γ =
      max |γ / 2 + (1 - γ) * (p 0 - p 1)| |γ / 2 + (1 - γ) * (p 2 - p 3)| +
        max |γ / 2 + (1 - γ) * (p 0 - p 2)| |γ / 2 + (1 - γ) * (p 1 - p 3)| + γ := by
  simp [liggettM]

/-- Liggett's minimum flip-rate constant $\varepsilon = 1 + \gamma$ for $\Omega_{C'}$. -/
def liggettEps (_p : Fin 4 → ℝ) (γ : ℝ) : ℝ := 1 + γ

/-- Pointwise evaluation of `liggettEps`. -/
@[simp, grind =]
theorem liggettEps_apply (p : Fin 4 → ℝ) (γ : ℝ) :
    liggettEps p γ = 1 + γ := by
  simp [liggettEps]

/-- Evaluation of $\varepsilon = \inf_{u, \eta} [\gamma(c'(u,\eta) + c'(u,\eta_u)) +
(1-\gamma)(c(u,\eta) + c(u,\eta_u)) + \gamma] = 1 + \gamma$. -/
theorem liggettEps_eq_inf (p : Fin 4 → ℝ) (γ : ℝ) :
    (⨅ (u : ℤ) (η : ℤ → Bool),
      ((γ * rateAPrimeInf u η + (1 - γ) * rateBInf p u η) +
       (γ * rateAPrimeInf u (flipAt u η) + (1 - γ) * rateBInf p u (flipAt u η)) + γ)) =
      liggettEps p γ := by
  simp only [combinedRate_add_flipAt, ciInf_const, liggettEps]

/-- Exact equivalence between Liggett's basic inequality $M < \varepsilon$ and
`ergodicityCondition p γ`. -/
theorem liggettM_lt_liggettEps_iff (p : Fin 4 → ℝ) (γ : ℝ) :
    liggettM p γ < liggettEps p γ ↔ ergodicityCondition p γ := by
  unfold liggettM liggettEps
  simp only [ergodicityCondition_iff]
  constructor <;> intro h <;> linarith

/-- Non-vacuity benchmark: `ergodicityCondition` holds for uniform parameters
$p_0 = p_1 = p_2 = p_3 = 1/4$ and $\gamma = 1/2$. -/
theorem ergodicityCondition_uniform_half :
    ergodicityCondition ![1 / 4, 1 / 4, 1 / 4, 1 / 4] (1 / 2) := by
  simp only [ergodicityCondition_iff]
  norm_num

/-- Negative sharpness benchmark: `ergodicityCondition` fails for extreme parameters
$p = (0, 1, 1, 0)$ and $\gamma = 0$ (where the left-hand side equals $2 \ge 1$). -/
theorem not_ergodicityCondition_extreme :
    ¬ ergodicityCondition ![0, 1, 1, 0] 0 := by
  simp only [ergodicityCondition_iff]
  norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]

end ConstantsEvaluation

end

end Papers.arxiv_2101_01778
