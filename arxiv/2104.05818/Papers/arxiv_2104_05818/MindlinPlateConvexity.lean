module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sansit Patnaik, Sai Sidhardh, Fabio
   Semperlotti, "Displacement-Driven Approach to Nonlocal Elasticity", arXiv:2104.05818,
   https://arxiv.org/abs/2104.05818, DOI: https://doi.org/10.1016/j.euromechsol.2021.104434.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_05818.MindlinPlateBridge

/-!
# Nonlocal Mindlin Plate: Unconditional Nonnegativity and Convexity

Unconditional nonnegativity of `mindlinPlateEnergy`, convexity of `mindlinPlateEnergy` with respect
to abstract linear nonlocal strain-gradient operators, nonlocal strain-energy functional
`nonlocalMindlinEnergy` with pointwise membrane/bending/shear integrands, and convexity
`convexOn_nonlocalMindlinEnergy` without requiring kernel symmetry.

## Source correspondence

- `arXiv:2104.05818v1`, `Main.tex`, `\label{sec: application}`:
  - `\label{sec: plates}`, Eq. (45) (`Main.tex:575–584`):
    `mindlinPlateEnergy_nonneg`, `convexOn_mindlinPlateEnergy_linear`, `nonlocalMindlinEnergy`,
    `mindlinMembraneIntegrand`, `mindlinBendingIntegrand`, `mindlinShearIntegrand`,
    `convexOn_nonlocalMindlinEnergy`.
-/

public section

namespace Papers.arxiv_2104_05818

open Elasticity MeasureTheory

private lemma planeStressQuad_nonneg {ν : ℝ} (hν : |ν| ≤ 1) (a b : ℝ) :
    0 ≤ a ^ 2 + 2 * ν * a * b + b ^ 2 := by
  have hν_bd := abs_le.mp hν
  have h1ν : 0 ≤ 1 - ν ^ 2 := by nlinarith [hν_bd.1, hν_bd.2]
  have hid : a ^ 2 + 2 * ν * a * b + b ^ 2 = (1 - ν ^ 2) * a ^ 2 + (b + ν * a) ^ 2 := by ring
  rw [hid]; nlinarith [sq_nonneg a, sq_nonneg (b + ν * a)]

private lemma plateRigidities_nonneg {E ν G κ_s h_p : ℝ}
    (hE : 0 ≤ E) (hν : |ν| ≤ 1) (hG : 0 ≤ G) (hκ : 0 ≤ κ_s) (hh : 0 ≤ h_p) :
    0 ≤ plateExtensionalRigidity E ν h_p ∧
      0 ≤ plateFlexuralRigidity E ν h_p ∧
      0 ≤ plateShearRigidity G κ_s h_p := by
  have hν_bd := abs_le.mp hν
  have h1ν : 0 ≤ 1 - ν ^ 2 := by nlinarith [hν_bd.1, hν_bd.2]
  refine ⟨?_, ?_, ?_⟩
  · rw [plateExtensionalRigidity_def]; positivity
  · rw [plateFlexuralRigidity_def]; positivity
  · rw [plateShearRigidity_def]; positivity

/-- Unconditional nonnegativity of `mindlinPlateEnergy` for `E, G, κ_s, L_p, B_p, h_p ≥ 0` and
`|ν| ≤ 1` (`-1 ≤ ν ≤ 1`), without requiring kernel symmetry. -/
theorem mindlinPlateEnergy_nonneg {E ν G κ_s L_p B_p h_p : ℝ}
    (hE : 0 ≤ E) (hν : |ν| ≤ 1) (hG : 0 ≤ G) (hκ : 0 ≤ κ_s)
    (hL : 0 ≤ L_p) (hB : 0 ≤ B_p) (hh : 0 ≤ h_p)
    (Dₓu₀ Dᵧu₀ Dₓv₀ Dᵧv₀ Dₓw₀ Dᵧw₀ Dₓθₓ Dᵧθₓ Dₓθᵧ Dᵧθᵧ θₓ θᵧ : ℝ → ℝ → ℝ) :
    0 ≤ mindlinPlateEnergy E ν G κ_s L_p B_p h_p
      Dₓu₀ Dᵧu₀ Dₓv₀ Dᵧv₀ Dₓw₀ Dᵧw₀ Dₓθₓ Dᵧθₓ Dₓθᵧ Dᵧθᵧ θₓ θᵧ := by
  have hν_bd := abs_le.mp hν
  have h1ν : 0 ≤ 1 - ν ^ 2 := by nlinarith [hν_bd.1, hν_bd.2]
  rcases plateRigidities_nonneg hE hν hG hκ hh with ⟨hA, hD, hAs⟩
  have h1 : 0 ≤ (1 - ν) / 2 := by linarith [hν_bd.2]
  have hm : 0 ≤ mindlinMembraneEnergy E ν L_p B_p h_p Dₓu₀ Dᵧu₀ Dₓv₀ Dᵧv₀ := by
    rw [mindlinMembraneEnergy_def]
    refine mul_nonneg (by positivity) (intervalIntegral.integral_nonneg hL fun x _ ↦
      intervalIntegral.integral_nonneg hB fun y _ ↦ ?_)
    have hq := planeStressQuad_nonneg hν (Dₓu₀ x y) (Dᵧv₀ x y)
    positivity
  have hb : 0 ≤ mindlinBendingEnergy E ν L_p B_p h_p Dₓθₓ Dᵧθₓ Dₓθᵧ Dᵧθᵧ := by
    rw [mindlinBendingEnergy_def]
    refine mul_nonneg (by positivity) (intervalIntegral.integral_nonneg hL fun x _ ↦
      intervalIntegral.integral_nonneg hB fun y _ ↦ ?_)
    have hq := planeStressQuad_nonneg hν (Dₓθₓ x y) (Dᵧθᵧ x y)
    positivity
  have hs : 0 ≤ mindlinShearEnergy G κ_s L_p B_p h_p Dₓw₀ Dᵧw₀ θₓ θᵧ := by
    rw [mindlinShearEnergy_def]
    refine mul_nonneg (by positivity) (intervalIntegral.integral_nonneg hL fun x _ ↦
      intervalIntegral.integral_nonneg hB fun y _ ↦ ?_)
    positivity
  rw [mindlinPlateEnergy_def]; linarith

private lemma mindlinPointwise_convex_bound {A D As ν a b : ℝ}
    (hA : 0 ≤ A) (hD : 0 ≤ D) (hAs : 0 ≤ As) (hν : |ν| ≤ 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (u₁ u₂ v₁ v₂ g₁ g₂ tx₁ tx₂ ty₁ ty₂ gt₁ gt₂ sx₁ sx₂ sy₁ sy₂ : ℝ) :
    A * ((a * u₁ + b * u₂) ^ 2 + 2 * ν * (a * u₁ + b * u₂) * (a * v₁ + b * v₂) +
        (a * v₁ + b * v₂) ^ 2 + (1 - ν) / 2 * (a * g₁ + b * g₂) ^ 2) +
      D * ((a * tx₁ + b * tx₂) ^ 2 + 2 * ν * (a * tx₁ + b * tx₂) * (a * ty₁ + b * ty₂) +
        (a * ty₁ + b * ty₂) ^ 2 + (1 - ν) / 2 * (a * gt₁ + b * gt₂) ^ 2) +
      As * ((a * sx₁ + b * sx₂) ^ 2 + (a * sy₁ + b * sy₂) ^ 2) ≤
    a * (A * (u₁ ^ 2 + 2 * ν * u₁ * v₁ + v₁ ^ 2 + (1 - ν) / 2 * g₁ ^ 2) +
        D * (tx₁ ^ 2 + 2 * ν * tx₁ * ty₁ + ty₁ ^ 2 + (1 - ν) / 2 * gt₁ ^ 2) +
        As * (sx₁ ^ 2 + sy₁ ^ 2)) +
      b * (A * (u₂ ^ 2 + 2 * ν * u₂ * v₂ + v₂ ^ 2 + (1 - ν) / 2 * g₂ ^ 2) +
        D * (tx₂ ^ 2 + 2 * ν * tx₂ * ty₂ + ty₂ ^ 2 + (1 - ν) / 2 * gt₂ ^ 2) +
        As * (sx₂ ^ 2 + sy₂ ^ 2)) := by
  have h1ν : 0 ≤ (1 - ν) / 2 := by linarith [(abs_le.mp hν).2]
  have hq1 : 0 ≤ A * (a * b * ((u₁ - u₂) ^ 2 + 2 * ν * (u₁ - u₂) * (v₁ - v₂) + (v₁ - v₂) ^ 2)) :=
    mul_nonneg hA (mul_nonneg (mul_nonneg ha hb) (planeStressQuad_nonneg hν (u₁ - u₂) (v₁ - v₂)))
  have hq2 : 0 ≤ A * ((1 - ν) / 2) * (a * b * (g₁ - g₂) ^ 2) := by positivity
  have hq3 : 0 ≤ D * (a * b * ((tx₁ - tx₂) ^ 2 + 2 * ν * (tx₁ - tx₂) * (ty₁ - ty₂) +
      (ty₁ - ty₂) ^ 2)) :=
    mul_nonneg hD (mul_nonneg (mul_nonneg ha hb)
      (planeStressQuad_nonneg hν (tx₁ - tx₂) (ty₁ - ty₂)))
  have hq4 : 0 ≤ D * ((1 - ν) / 2) * (a * b * (gt₁ - gt₂) ^ 2) := by positivity
  have hq5 : 0 ≤ As * (a * b * (sx₁ - sx₂) ^ 2) := by positivity
  have hq6 : 0 ≤ As * (a * b * (sy₁ - sy₂) ^ 2) := by positivity
  have hb' : b = 1 - a := by linarith
  subst hb'
  have hid :
      (a * (A * (u₁ ^ 2 + 2 * ν * u₁ * v₁ + v₁ ^ 2 + (1 - ν) / 2 * g₁ ^ 2) +
          D * (tx₁ ^ 2 + 2 * ν * tx₁ * ty₁ + ty₁ ^ 2 + (1 - ν) / 2 * gt₁ ^ 2) +
          As * (sx₁ ^ 2 + sy₁ ^ 2)) +
        (1 - a) * (A * (u₂ ^ 2 + 2 * ν * u₂ * v₂ + v₂ ^ 2 + (1 - ν) / 2 * g₂ ^ 2) +
          D * (tx₂ ^ 2 + 2 * ν * tx₂ * ty₂ + ty₂ ^ 2 + (1 - ν) / 2 * gt₂ ^ 2) +
          As * (sx₂ ^ 2 + sy₂ ^ 2))) -
      (A * ((a * u₁ + (1 - a) * u₂) ^ 2 +
          2 * ν * (a * u₁ + (1 - a) * u₂) * (a * v₁ + (1 - a) * v₂) +
          (a * v₁ + (1 - a) * v₂) ^ 2 + (1 - ν) / 2 * (a * g₁ + (1 - a) * g₂) ^ 2) +
        D * ((a * tx₁ + (1 - a) * tx₂) ^ 2 +
          2 * ν * (a * tx₁ + (1 - a) * tx₂) * (a * ty₁ + (1 - a) * ty₂) +
          (a * ty₁ + (1 - a) * ty₂) ^ 2 + (1 - ν) / 2 * (a * gt₁ + (1 - a) * gt₂) ^ 2) +
        As * ((a * sx₁ + (1 - a) * sx₂) ^ 2 + (a * sy₁ + (1 - a) * sy₂) ^ 2)) =
      A * (a * (1 - a) * ((u₁ - u₂) ^ 2 + 2 * ν * (u₁ - u₂) * (v₁ - v₂) + (v₁ - v₂) ^ 2)) +
        A * ((1 - ν) / 2) * (a * (1 - a) * (g₁ - g₂) ^ 2) +
        D * (a * (1 - a) * ((tx₁ - tx₂) ^ 2 + 2 * ν * (tx₁ - tx₂) * (ty₁ - ty₂) +
          (ty₁ - ty₂) ^ 2)) +
        D * ((1 - ν) / 2) * (a * (1 - a) * (gt₁ - gt₂) ^ 2) +
        As * (a * (1 - a) * (sx₁ - sx₂) ^ 2) +
        As * (a * (1 - a) * (sy₁ - sy₂) ^ 2) := by ring
  linarith

/-- Convexity of `mindlinPlateEnergy` with respect to any linear nonlocal strain-gradient
operators on any convex set `S` of midplane states, without requiring kernel symmetry. -/
theorem convexOn_mindlinPlateEnergy_linear {E ν G κ_s L_p B_p h_p : ℝ}
    (hE : 0 ≤ E) (hν : |ν| ≤ 1) (hG : 0 ≤ G) (hκ : 0 ≤ κ_s)
    (hL : 0 ≤ L_p) (hB : 0 ≤ B_p) (hh : 0 ≤ h_p)
    {S : Set ((ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ))}
    (hS : Convex ℝ S)
    (Dₓ Dᵧ : (ℝ → ℝ → ℝ) → (ℝ → ℝ → ℝ))
    (hDₓ_add : ∀ f g, Dₓ (f + g) = Dₓ f + Dₓ g)
    (hDₓ_smul : ∀ (c : ℝ) f, Dₓ (c • f) = c • Dₓ f)
    (hDᵧ_add : ∀ f g, Dᵧ (f + g) = Dᵧ f + Dᵧ g)
    (hDᵧ_smul : ∀ (c : ℝ) f, Dᵧ (c • f) = c • Dᵧ f)
    (hIntMy : ∀ q ∈ S, ∀ x, IntervalIntegrable (fun y ↦
      plateExtensionalRigidity E ν h_p *
        ((Dₓ q.1 x y) ^ 2 + 2 * ν * (Dₓ q.1 x y) * (Dᵧ q.2.1 x y) + (Dᵧ q.2.1 x y) ^ 2 +
          (1 - ν) / 2 * (Dᵧ q.1 x y + Dₓ q.2.1 x y) ^ 2)) volume 0 B_p)
    (hIntBy : ∀ q ∈ S, ∀ x, IntervalIntegrable (fun y ↦
      plateFlexuralRigidity E ν h_p *
        ((Dₓ q.2.2.2.1 x y) ^ 2 + 2 * ν * (Dₓ q.2.2.2.1 x y) * (Dᵧ q.2.2.2.2 x y) +
          (Dᵧ q.2.2.2.2 x y) ^ 2 +
          (1 - ν) / 2 * (Dᵧ q.2.2.2.1 x y + Dₓ q.2.2.2.2 x y) ^ 2)) volume 0 B_p)
    (hIntSy : ∀ q ∈ S, ∀ x, IntervalIntegrable (fun y ↦
      plateShearRigidity G κ_s h_p *
        ((Dₓ q.2.2.1 x y - q.2.2.2.1 x y) ^ 2 + (Dᵧ q.2.2.1 x y - q.2.2.2.2 x y) ^ 2))
      volume 0 B_p)
    (hIntMx : ∀ q ∈ S, IntervalIntegrable (fun x ↦ ∫ y in (0 : ℝ)..B_p,
      plateExtensionalRigidity E ν h_p *
        ((Dₓ q.1 x y) ^ 2 + 2 * ν * (Dₓ q.1 x y) * (Dᵧ q.2.1 x y) + (Dᵧ q.2.1 x y) ^ 2 +
          (1 - ν) / 2 * (Dᵧ q.1 x y + Dₓ q.2.1 x y) ^ 2)) volume 0 L_p)
    (hIntBx : ∀ q ∈ S, IntervalIntegrable (fun x ↦ ∫ y in (0 : ℝ)..B_p,
      plateFlexuralRigidity E ν h_p *
        ((Dₓ q.2.2.2.1 x y) ^ 2 + 2 * ν * (Dₓ q.2.2.2.1 x y) * (Dᵧ q.2.2.2.2 x y) +
          (Dᵧ q.2.2.2.2 x y) ^ 2 +
          (1 - ν) / 2 * (Dᵧ q.2.2.2.1 x y + Dₓ q.2.2.2.2 x y) ^ 2)) volume 0 L_p)
    (hIntSx : ∀ q ∈ S, IntervalIntegrable (fun x ↦ ∫ y in (0 : ℝ)..B_p,
      plateShearRigidity G κ_s h_p *
        ((Dₓ q.2.2.1 x y - q.2.2.2.1 x y) ^ 2 + (Dᵧ q.2.2.1 x y - q.2.2.2.2 x y) ^ 2))
      volume 0 L_p) :
    ConvexOn ℝ S (fun q ↦ mindlinPlateEnergy E ν G κ_s L_p B_p h_p
      (Dₓ q.1) (Dᵧ q.1) (Dₓ q.2.1) (Dᵧ q.2.1) (Dₓ q.2.2.1) (Dᵧ q.2.2.1)
      (Dₓ q.2.2.2.1) (Dᵧ q.2.2.2.1) (Dₓ q.2.2.2.2) (Dᵧ q.2.2.2.2) q.2.2.2.1 q.2.2.2.2) := by
  refine ⟨hS, fun q₁ hq₁ q₂ hq₂ a b ha hb hab ↦ ?_⟩
  dsimp only
  rcases plateRigidities_nonneg hE hν hG hκ hh with ⟨hA, hD, hAs⟩
  let Φ : (ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ :=
    fun q x y ↦
      plateExtensionalRigidity E ν h_p *
          ((Dₓ q.1 x y) ^ 2 + 2 * ν * (Dₓ q.1 x y) * (Dᵧ q.2.1 x y) + (Dᵧ q.2.1 x y) ^ 2 +
            (1 - ν) / 2 * (Dᵧ q.1 x y + Dₓ q.2.1 x y) ^ 2) +
        plateFlexuralRigidity E ν h_p *
          ((Dₓ q.2.2.2.1 x y) ^ 2 + 2 * ν * (Dₓ q.2.2.2.1 x y) * (Dᵧ q.2.2.2.2 x y) +
            (Dᵧ q.2.2.2.2 x y) ^ 2 +
            (1 - ν) / 2 * (Dᵧ q.2.2.2.1 x y + Dₓ q.2.2.2.2 x y) ^ 2) +
        plateShearRigidity G κ_s h_p *
          ((Dₓ q.2.2.1 x y - q.2.2.2.1 x y) ^ 2 + (Dᵧ q.2.2.1 x y - q.2.2.2.2 x y) ^ 2)
  have hInty : ∀ q ∈ S, ∀ x, IntervalIntegrable (fun y ↦ Φ q x y) volume 0 B_p := fun q hq x ↦
    ((hIntMy q hq x).add (hIntBy q hq x)).add (hIntSy q hq x)
  have hIntx : ∀ q ∈ S, IntervalIntegrable (fun x ↦ ∫ y in (0 : ℝ)..B_p, Φ q x y) volume 0 L_p :=
    fun q hq ↦ by
      have hcongr : (fun x ↦ ∫ y in (0 : ℝ)..B_p, Φ q x y) =
          fun x ↦ (∫ y in (0 : ℝ)..B_p, plateExtensionalRigidity E ν h_p *
              ((Dₓ q.1 x y) ^ 2 + 2 * ν * (Dₓ q.1 x y) * (Dᵧ q.2.1 x y) + (Dᵧ q.2.1 x y) ^ 2 +
                (1 - ν) / 2 * (Dᵧ q.1 x y + Dₓ q.2.1 x y) ^ 2)) +
            (∫ y in (0 : ℝ)..B_p, plateFlexuralRigidity E ν h_p *
              ((Dₓ q.2.2.2.1 x y) ^ 2 + 2 * ν * (Dₓ q.2.2.2.1 x y) * (Dᵧ q.2.2.2.2 x y) +
                (Dᵧ q.2.2.2.2 x y) ^ 2 +
                (1 - ν) / 2 * (Dᵧ q.2.2.2.1 x y + Dₓ q.2.2.2.2 x y) ^ 2)) +
            (∫ y in (0 : ℝ)..B_p, plateShearRigidity G κ_s h_p *
              ((Dₓ q.2.2.1 x y - q.2.2.2.1 x y) ^ 2 + (Dᵧ q.2.2.1 x y - q.2.2.2.2 x y) ^ 2)) :=
        funext fun x ↦ by
          dsimp [Φ]
          rw [intervalIntegral.integral_add ((hIntMy q hq x).add (hIntBy q hq x)) (hIntSy q hq x),
            intervalIntegral.integral_add (hIntMy q hq x) (hIntBy q hq x)]
      rw [hcongr]; exact ((hIntMx q hq).add (hIntBx q hq)).add (hIntSx q hq)
  have hpt : ∀ x y : ℝ, Φ (a • q₁ + b • q₂) x y ≤ a * Φ q₁ x y + b * Φ q₂ x y := fun x y ↦ by
    dsimp [Φ]
    simp only [hDₓ_add, hDₓ_smul, hDᵧ_add, hDᵧ_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hbd := mindlinPointwise_convex_bound hA hD hAs hν ha hb hab
      (Dₓ q₁.1 x y) (Dₓ q₂.1 x y) (Dᵧ q₁.2.1 x y) (Dᵧ q₂.2.1 x y)
      (Dᵧ q₁.1 x y + Dₓ q₁.2.1 x y) (Dᵧ q₂.1 x y + Dₓ q₂.2.1 x y)
      (Dₓ q₁.2.2.2.1 x y) (Dₓ q₂.2.2.2.1 x y) (Dᵧ q₁.2.2.2.2 x y) (Dᵧ q₂.2.2.2.2 x y)
      (Dᵧ q₁.2.2.2.1 x y + Dₓ q₁.2.2.2.2 x y) (Dᵧ q₂.2.2.2.1 x y + Dₓ q₂.2.2.2.2 x y)
      (Dₓ q₁.2.2.1 x y - q₁.2.2.2.1 x y) (Dₓ q₂.2.2.1 x y - q₂.2.2.2.1 x y)
      (Dᵧ q₁.2.2.1 x y - q₁.2.2.2.2 x y) (Dᵧ q₂.2.2.1 x y - q₂.2.2.2.2 x y)
    have h1 : a * (Dᵧ q₁.1 x y + Dₓ q₁.2.1 x y) + b * (Dᵧ q₂.1 x y + Dₓ q₂.2.1 x y) =
        (a * Dᵧ q₁.1 x y + b * Dᵧ q₂.1 x y) + (a * Dₓ q₁.2.1 x y + b * Dₓ q₂.2.1 x y) := by ring
    have h2 : a * (Dᵧ q₁.2.2.2.1 x y + Dₓ q₁.2.2.2.2 x y) +
          b * (Dᵧ q₂.2.2.2.1 x y + Dₓ q₂.2.2.2.2 x y) =
        (a * Dᵧ q₁.2.2.2.1 x y + b * Dᵧ q₂.2.2.2.1 x y) +
          (a * Dₓ q₁.2.2.2.2 x y + b * Dₓ q₂.2.2.2.2 x y) := by ring
    have h3 : a * (Dₓ q₁.2.2.1 x y - q₁.2.2.2.1 x y) + b * (Dₓ q₂.2.2.1 x y - q₂.2.2.2.1 x y) =
        (a * Dₓ q₁.2.2.1 x y + b * Dₓ q₂.2.2.1 x y) -
          (a * q₁.2.2.2.1 x y + b * q₂.2.2.2.1 x y) := by ring
    have h4 : a * (Dᵧ q₁.2.2.1 x y - q₁.2.2.2.2 x y) + b * (Dᵧ q₂.2.2.1 x y - q₂.2.2.2.2 x y) =
        (a * Dᵧ q₁.2.2.1 x y + b * Dᵧ q₂.2.2.1 x y) -
          (a * q₁.2.2.2.2 x y + b * q₂.2.2.2.2 x y) := by ring
    rw [← h1, ← h2, ← h3, ← h4]
    exact hbd
  have hy_mono : ∀ x : ℝ, (∫ y in (0 : ℝ)..B_p, Φ (a • q₁ + b • q₂) x y) ≤
      a * (∫ y in (0 : ℝ)..B_p, Φ q₁ x y) + b * (∫ y in (0 : ℝ)..B_p, Φ q₂ x y) := fun x ↦ by
    have hm := intervalIntegral.integral_mono_on hB (hInty _ (hS hq₁ hq₂ ha hb hab) x)
      (((hInty q₁ hq₁ x).const_mul a).add ((hInty q₂ hq₂ x).const_mul b))
      fun y _ ↦ hpt x y
    rwa [intervalIntegral.integral_add ((hInty q₁ hq₁ x).const_mul a)
      ((hInty q₂ hq₂ x).const_mul b),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hm
  have hx_mono := intervalIntegral.integral_mono_on hL (hIntx _ (hS hq₁ hq₂ ha hb hab))
    (((hIntx q₁ hq₁).const_mul a).add ((hIntx q₂ hq₂).const_mul b)) fun x _ ↦ hy_mono x
  rw [intervalIntegral.integral_add ((hIntx q₁ hq₁).const_mul a) ((hIntx q₂ hq₂).const_mul b),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hx_mono
  have hsplit : ∀ {q}, q ∈ S → mindlinPlateEnergy E ν G κ_s L_p B_p h_p
      (Dₓ q.1) (Dᵧ q.1) (Dₓ q.2.1) (Dᵧ q.2.1) (Dₓ q.2.2.1) (Dᵧ q.2.2.1)
      (Dₓ q.2.2.2.1) (Dᵧ q.2.2.2.1) (Dₓ q.2.2.2.2) (Dᵧ q.2.2.2.2) q.2.2.2.1 q.2.2.2.2 =
      (1 / 2 : ℝ) * ∫ x in (0 : ℝ)..L_p, ∫ y in (0 : ℝ)..B_p, Φ q x y := fun {q} hq ↦ by
    rw [mindlinPlateEnergy_def, mindlinMembraneEnergy_def,
      mindlinBendingEnergy_def, mindlinShearEnergy_def]
    have hy : ∀ x : ℝ, (∫ y in (0 : ℝ)..B_p, Φ q x y) =
        (∫ y in (0 : ℝ)..B_p, plateExtensionalRigidity E ν h_p *
            ((Dₓ q.1 x y) ^ 2 + 2 * ν * (Dₓ q.1 x y) * (Dᵧ q.2.1 x y) + (Dᵧ q.2.1 x y) ^ 2 +
              (1 - ν) / 2 * (Dᵧ q.1 x y + Dₓ q.2.1 x y) ^ 2)) +
          (∫ y in (0 : ℝ)..B_p, plateFlexuralRigidity E ν h_p *
            ((Dₓ q.2.2.2.1 x y) ^ 2 + 2 * ν * (Dₓ q.2.2.2.1 x y) * (Dᵧ q.2.2.2.2 x y) +
              (Dᵧ q.2.2.2.2 x y) ^ 2 +
              (1 - ν) / 2 * (Dᵧ q.2.2.2.1 x y + Dₓ q.2.2.2.2 x y) ^ 2)) +
          (∫ y in (0 : ℝ)..B_p, plateShearRigidity G κ_s h_p *
            ((Dₓ q.2.2.1 x y - q.2.2.2.1 x y) ^ 2 + (Dᵧ q.2.2.1 x y - q.2.2.2.2 x y) ^ 2)) :=
      fun x ↦ by
        dsimp [Φ]
        rw [intervalIntegral.integral_add ((hIntMy q hq x).add (hIntBy q hq x)) (hIntSy q hq x),
          intervalIntegral.integral_add (hIntMy q hq x) (hIntBy q hq x)]
    simp_rw [hy]
    rw [intervalIntegral.integral_add ((hIntMx q hq).add (hIntBx q hq)) (hIntSx q hq),
      intervalIntegral.integral_add (hIntMx q hq) (hIntBx q hq)]
    ring
  rw [hsplit (hS hq₁ hq₂ ha hb hab), hsplit hq₁, hsplit hq₂]
  simp only [smul_eq_mul]
  linarith

/-- Nonlocal Mindlin plate strain energy functional on `(u₀, v₀, w₀, θₓ, θᵧ)`. -/
noncomputable def nonlocalMindlinEnergy (E ν G κ_s L_p B_p h_p : ℝ)
    (K₂ : (ℝ × ℝ) → (ℝ × ℝ) → ℝ)
    (lMinusX lPlusX cMinusX cPlusX lMinusY lPlusY cMinusY cPlusY : ℝ → ℝ → ℝ)
    (q : (ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ)) : ℝ :=
  mindlinPlateEnergy E ν G κ_s L_p B_p h_p
    (plateNonlocalDerivX K₂ lMinusX lPlusX cMinusX cPlusX q.1)
    (plateNonlocalDerivY K₂ lMinusY lPlusY cMinusY cPlusY q.1)
    (plateNonlocalDerivX K₂ lMinusX lPlusX cMinusX cPlusX q.2.1)
    (plateNonlocalDerivY K₂ lMinusY lPlusY cMinusY cPlusY q.2.1)
    (plateNonlocalDerivX K₂ lMinusX lPlusX cMinusX cPlusX q.2.2.1)
    (plateNonlocalDerivY K₂ lMinusY lPlusY cMinusY cPlusY q.2.2.1)
    (plateNonlocalDerivX K₂ lMinusX lPlusX cMinusX cPlusX q.2.2.2.1)
    (plateNonlocalDerivY K₂ lMinusY lPlusY cMinusY cPlusY q.2.2.2.1)
    (plateNonlocalDerivX K₂ lMinusX lPlusX cMinusX cPlusX q.2.2.2.2)
    (plateNonlocalDerivY K₂ lMinusY lPlusY cMinusY cPlusY q.2.2.2.2)
    q.2.2.2.1 q.2.2.2.2

theorem nonlocalMindlinEnergy_def (E ν G κ_s L_p B_p h_p : ℝ)
    (K₂ : (ℝ × ℝ) → (ℝ × ℝ) → ℝ)
    (lMinusX lPlusX cMinusX cPlusX lMinusY lPlusY cMinusY cPlusY : ℝ → ℝ → ℝ)
    (q : (ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ)) :
    nonlocalMindlinEnergy E ν G κ_s L_p B_p h_p K₂
        lMinusX lPlusX cMinusX cPlusX lMinusY lPlusY cMinusY cPlusY q =
      mindlinPlateEnergy E ν G κ_s L_p B_p h_p
        (plateNonlocalDerivX K₂ lMinusX lPlusX cMinusX cPlusX q.1)
        (plateNonlocalDerivY K₂ lMinusY lPlusY cMinusY cPlusY q.1)
        (plateNonlocalDerivX K₂ lMinusX lPlusX cMinusX cPlusX q.2.1)
        (plateNonlocalDerivY K₂ lMinusY lPlusY cMinusY cPlusY q.2.1)
        (plateNonlocalDerivX K₂ lMinusX lPlusX cMinusX cPlusX q.2.2.1)
        (plateNonlocalDerivY K₂ lMinusY lPlusY cMinusY cPlusY q.2.2.1)
        (plateNonlocalDerivX K₂ lMinusX lPlusX cMinusX cPlusX q.2.2.2.1)
        (plateNonlocalDerivY K₂ lMinusY lPlusY cMinusY cPlusY q.2.2.2.1)
        (plateNonlocalDerivX K₂ lMinusX lPlusX cMinusX cPlusX q.2.2.2.2)
        (plateNonlocalDerivY K₂ lMinusY lPlusY cMinusY cPlusY q.2.2.2.2)
        q.2.2.2.1 q.2.2.2.2 := by rfl

/-- Pointwise membrane strain-energy density `2 * U_{\text{mem}}(x, y)` for a nonlocal Mindlin
plate. -/
noncomputable def mindlinMembraneIntegrand (E ν h_p : ℝ)
    (K₂ : (ℝ × ℝ) → (ℝ × ℝ) → ℝ)
    (lMinusX lPlusX cMinusX cPlusX lMinusY lPlusY cMinusY cPlusY : ℝ → ℝ → ℝ)
    (q : (ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ))
    (x y : ℝ) : ℝ :=
  let Dx := plateNonlocalDerivX K₂ lMinusX lPlusX cMinusX cPlusX
  let Dy := plateNonlocalDerivY K₂ lMinusY lPlusY cMinusY cPlusY
  plateExtensionalRigidity E ν h_p *
    ((Dx q.1 x y) ^ 2 + 2 * ν * (Dx q.1 x y) * (Dy q.2.1 x y) + (Dy q.2.1 x y) ^ 2 +
      (1 - ν) / 2 * (Dy q.1 x y + Dx q.2.1 x y) ^ 2)

theorem mindlinMembraneIntegrand_def (E ν h_p : ℝ)
    (K₂ : (ℝ × ℝ) → (ℝ × ℝ) → ℝ)
    (lMinusX lPlusX cMinusX cPlusX lMinusY lPlusY cMinusY cPlusY : ℝ → ℝ → ℝ)
    (q : (ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ))
    (x y : ℝ) :
    mindlinMembraneIntegrand E ν h_p K₂
        lMinusX lPlusX cMinusX cPlusX lMinusY lPlusY cMinusY cPlusY q x y =
      let Dx := plateNonlocalDerivX K₂ lMinusX lPlusX cMinusX cPlusX
      let Dy := plateNonlocalDerivY K₂ lMinusY lPlusY cMinusY cPlusY
      plateExtensionalRigidity E ν h_p *
        ((Dx q.1 x y) ^ 2 + 2 * ν * (Dx q.1 x y) * (Dy q.2.1 x y) + (Dy q.2.1 x y) ^ 2 +
          (1 - ν) / 2 * (Dy q.1 x y + Dx q.2.1 x y) ^ 2) := by rfl

/-- Pointwise bending strain-energy density `2 * U_{\text{bend}}(x, y)` for a nonlocal Mindlin
plate. -/
noncomputable def mindlinBendingIntegrand (E ν h_p : ℝ)
    (K₂ : (ℝ × ℝ) → (ℝ × ℝ) → ℝ)
    (lMinusX lPlusX cMinusX cPlusX lMinusY lPlusY cMinusY cPlusY : ℝ → ℝ → ℝ)
    (q : (ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ))
    (x y : ℝ) : ℝ :=
  let Dx := plateNonlocalDerivX K₂ lMinusX lPlusX cMinusX cPlusX
  let Dy := plateNonlocalDerivY K₂ lMinusY lPlusY cMinusY cPlusY
  plateFlexuralRigidity E ν h_p *
    ((Dx q.2.2.2.1 x y) ^ 2 + 2 * ν * (Dx q.2.2.2.1 x y) * (Dy q.2.2.2.2 x y) +
      (Dy q.2.2.2.2 x y) ^ 2 +
      (1 - ν) / 2 * (Dy q.2.2.2.1 x y + Dx q.2.2.2.2 x y) ^ 2)

theorem mindlinBendingIntegrand_def (E ν h_p : ℝ)
    (K₂ : (ℝ × ℝ) → (ℝ × ℝ) → ℝ)
    (lMinusX lPlusX cMinusX cPlusX lMinusY lPlusY cMinusY cPlusY : ℝ → ℝ → ℝ)
    (q : (ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ))
    (x y : ℝ) :
    mindlinBendingIntegrand E ν h_p K₂
        lMinusX lPlusX cMinusX cPlusX lMinusY lPlusY cMinusY cPlusY q x y =
      let Dx := plateNonlocalDerivX K₂ lMinusX lPlusX cMinusX cPlusX
      let Dy := plateNonlocalDerivY K₂ lMinusY lPlusY cMinusY cPlusY
      plateFlexuralRigidity E ν h_p *
        ((Dx q.2.2.2.1 x y) ^ 2 + 2 * ν * (Dx q.2.2.2.1 x y) * (Dy q.2.2.2.2 x y) +
          (Dy q.2.2.2.2 x y) ^ 2 +
          (1 - ν) / 2 * (Dy q.2.2.2.1 x y + Dx q.2.2.2.2 x y) ^ 2) := by rfl

/-- Pointwise transverse-shear strain-energy density `2 * U_{\text{shear}}(x, y)` for a nonlocal
Mindlin plate. -/
noncomputable def mindlinShearIntegrand (G κ_s h_p : ℝ)
    (K₂ : (ℝ × ℝ) → (ℝ × ℝ) → ℝ)
    (lMinusX lPlusX cMinusX cPlusX lMinusY lPlusY cMinusY cPlusY : ℝ → ℝ → ℝ)
    (q : (ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ))
    (x y : ℝ) : ℝ :=
  let Dx := plateNonlocalDerivX K₂ lMinusX lPlusX cMinusX cPlusX
  let Dy := plateNonlocalDerivY K₂ lMinusY lPlusY cMinusY cPlusY
  plateShearRigidity G κ_s h_p *
    ((Dx q.2.2.1 x y - q.2.2.2.1 x y) ^ 2 + (Dy q.2.2.1 x y - q.2.2.2.2 x y) ^ 2)

theorem mindlinShearIntegrand_def (G κ_s h_p : ℝ)
    (K₂ : (ℝ × ℝ) → (ℝ × ℝ) → ℝ)
    (lMinusX lPlusX cMinusX cPlusX lMinusY lPlusY cMinusY cPlusY : ℝ → ℝ → ℝ)
    (q : (ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ))
    (x y : ℝ) :
    mindlinShearIntegrand G κ_s h_p K₂
        lMinusX lPlusX cMinusX cPlusX lMinusY lPlusY cMinusY cPlusY q x y =
      let Dx := plateNonlocalDerivX K₂ lMinusX lPlusX cMinusX cPlusX
      let Dy := plateNonlocalDerivY K₂ lMinusY lPlusY cMinusY cPlusY
      plateShearRigidity G κ_s h_p *
        ((Dx q.2.2.1 x y - q.2.2.2.1 x y) ^ 2 + (Dy q.2.2.1 x y - q.2.2.2.2 x y) ^ 2) := by rfl

private lemma intervalIntegrable_plateX_smul {K₂ : (ℝ × ℝ) → (ℝ × ℝ) → ℝ} {a b : ℝ}
    {f : ℝ → ℝ → ℝ} (c x y : ℝ)
    (hi : IntervalIntegrable
      (fun s ↦ K₂ (x, y) (s, y) * deriv (fun t ↦ f t y) s) volume a b) :
    IntervalIntegrable
      (fun s ↦ K₂ (x, y) (s, y) * deriv (fun t ↦ (c • f) t y) s) volume a b := by
  have hfn : (fun s ↦ K₂ (x, y) (s, y) * deriv (fun t ↦ (c • f) t y) s) =
      fun s ↦ c * (K₂ (x, y) (s, y) * deriv (fun t ↦ f t y) s) :=
    funext fun s ↦ by
      change K₂ (x, y) (s, y) * deriv (fun t ↦ c * f t y) s = _
      rw [deriv_const_mul_field c]; ring
  rw [hfn]; exact hi.const_mul c

private lemma intervalIntegrable_plateY_smul {K₂ : (ℝ × ℝ) → (ℝ × ℝ) → ℝ} {a b : ℝ}
    {f : ℝ → ℝ → ℝ} (c x y : ℝ)
    (hi : IntervalIntegrable
      (fun s ↦ K₂ (x, y) (x, s) * deriv (fun t ↦ f x t) s) volume a b) :
    IntervalIntegrable
      (fun s ↦ K₂ (x, y) (x, s) * deriv (fun t ↦ (c • f) x t) s) volume a b := by
  have hfn : (fun s ↦ K₂ (x, y) (x, s) * deriv (fun t ↦ (c • f) x t) s) =
      fun s ↦ c * (K₂ (x, y) (x, s) * deriv (fun t ↦ f x t) s) :=
    funext fun s ↦ by
      change K₂ (x, y) (x, s) * deriv (fun t ↦ c * f x t) s = _
      rw [deriv_const_mul_field c]; ring
  rw [hfn]; exact hi.const_mul c

/-- Convexity of `nonlocalMindlinEnergy` on any convex set `S` of differentiable plate states
with interval-integrable nonlocal derivatives and integrable energy densities, without requiring
kernel symmetry. -/
theorem convexOn_nonlocalMindlinEnergy {E ν G κ_s L_p B_p h_p : ℝ}
    (hE : 0 ≤ E) (hν : |ν| ≤ 1) (hG : 0 ≤ G) (hκ : 0 ≤ κ_s)
    (hL : 0 ≤ L_p) (hB : 0 ≤ B_p) (hh : 0 ≤ h_p)
    (K₂ : (ℝ × ℝ) → (ℝ × ℝ) → ℝ)
    (lMinusX lPlusX cMinusX cPlusX lMinusY lPlusY cMinusY cPlusY : ℝ → ℝ → ℝ)
    {S : Set ((ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ))}
    (hS : Convex ℝ S)
    (hDiffX : ∀ q ∈ S, ∀ y s,
      DifferentiableAt ℝ (fun t ↦ q.1 t y) s ∧ DifferentiableAt ℝ (fun t ↦ q.2.1 t y) s ∧
      DifferentiableAt ℝ (fun t ↦ q.2.2.1 t y) s ∧ DifferentiableAt ℝ (fun t ↦ q.2.2.2.1 t y) s ∧
      DifferentiableAt ℝ (fun t ↦ q.2.2.2.2 t y) s)
    (hDiffY : ∀ q ∈ S, ∀ x s,
      DifferentiableAt ℝ (fun t ↦ q.1 x t) s ∧ DifferentiableAt ℝ (fun t ↦ q.2.1 x t) s ∧
      DifferentiableAt ℝ (fun t ↦ q.2.2.1 x t) s ∧ DifferentiableAt ℝ (fun t ↦ q.2.2.2.1 x t) s ∧
      DifferentiableAt ℝ (fun t ↦ q.2.2.2.2 x t) s)
    (hIntXM : ∀ q ∈ S, ∀ x y,
      IntervalIntegrable (fun s ↦ K₂ (x, y) (s, y) * deriv (fun t ↦ q.1 t y) s)
        volume (x - lMinusX x y) x ∧
      IntervalIntegrable (fun s ↦ K₂ (x, y) (s, y) * deriv (fun t ↦ q.2.1 t y) s)
        volume (x - lMinusX x y) x ∧
      IntervalIntegrable (fun s ↦ K₂ (x, y) (s, y) * deriv (fun t ↦ q.2.2.1 t y) s)
        volume (x - lMinusX x y) x ∧
      IntervalIntegrable (fun s ↦ K₂ (x, y) (s, y) * deriv (fun t ↦ q.2.2.2.1 t y) s)
        volume (x - lMinusX x y) x ∧
      IntervalIntegrable (fun s ↦ K₂ (x, y) (s, y) * deriv (fun t ↦ q.2.2.2.2 t y) s)
        volume (x - lMinusX x y) x)
    (hIntXP : ∀ q ∈ S, ∀ x y,
      IntervalIntegrable (fun s ↦ K₂ (x, y) (s, y) * deriv (fun t ↦ q.1 t y) s)
        volume x (x + lPlusX x y) ∧
      IntervalIntegrable (fun s ↦ K₂ (x, y) (s, y) * deriv (fun t ↦ q.2.1 t y) s)
        volume x (x + lPlusX x y) ∧
      IntervalIntegrable (fun s ↦ K₂ (x, y) (s, y) * deriv (fun t ↦ q.2.2.1 t y) s)
        volume x (x + lPlusX x y) ∧
      IntervalIntegrable (fun s ↦ K₂ (x, y) (s, y) * deriv (fun t ↦ q.2.2.2.1 t y) s)
        volume x (x + lPlusX x y) ∧
      IntervalIntegrable (fun s ↦ K₂ (x, y) (s, y) * deriv (fun t ↦ q.2.2.2.2 t y) s)
        volume x (x + lPlusX x y))
    (hIntYM : ∀ q ∈ S, ∀ x y,
      IntervalIntegrable (fun s ↦ K₂ (x, y) (x, s) * deriv (fun t ↦ q.1 x t) s)
        volume (y - lMinusY x y) y ∧
      IntervalIntegrable (fun s ↦ K₂ (x, y) (x, s) * deriv (fun t ↦ q.2.1 x t) s)
        volume (y - lMinusY x y) y ∧
      IntervalIntegrable (fun s ↦ K₂ (x, y) (x, s) * deriv (fun t ↦ q.2.2.1 x t) s)
        volume (y - lMinusY x y) y ∧
      IntervalIntegrable (fun s ↦ K₂ (x, y) (x, s) * deriv (fun t ↦ q.2.2.2.1 x t) s)
        volume (y - lMinusY x y) y ∧
      IntervalIntegrable (fun s ↦ K₂ (x, y) (x, s) * deriv (fun t ↦ q.2.2.2.2 x t) s)
        volume (y - lMinusY x y) y)
    (hIntYP : ∀ q ∈ S, ∀ x y,
      IntervalIntegrable (fun s ↦ K₂ (x, y) (x, s) * deriv (fun t ↦ q.1 x t) s)
        volume y (y + lPlusY x y) ∧
      IntervalIntegrable (fun s ↦ K₂ (x, y) (x, s) * deriv (fun t ↦ q.2.1 x t) s)
        volume y (y + lPlusY x y) ∧
      IntervalIntegrable (fun s ↦ K₂ (x, y) (x, s) * deriv (fun t ↦ q.2.2.1 x t) s)
        volume y (y + lPlusY x y) ∧
      IntervalIntegrable (fun s ↦ K₂ (x, y) (x, s) * deriv (fun t ↦ q.2.2.2.1 x t) s)
        volume y (y + lPlusY x y) ∧
      IntervalIntegrable (fun s ↦ K₂ (x, y) (x, s) * deriv (fun t ↦ q.2.2.2.2 x t) s)
        volume y (y + lPlusY x y))
    (hIntMy : ∀ q ∈ S, ∀ x, IntervalIntegrable
      (mindlinMembraneIntegrand E ν h_p K₂
        lMinusX lPlusX cMinusX cPlusX lMinusY lPlusY cMinusY cPlusY q x) volume 0 B_p)
    (hIntBy : ∀ q ∈ S, ∀ x, IntervalIntegrable
      (mindlinBendingIntegrand E ν h_p K₂
        lMinusX lPlusX cMinusX cPlusX lMinusY lPlusY cMinusY cPlusY q x) volume 0 B_p)
    (hIntSy : ∀ q ∈ S, ∀ x, IntervalIntegrable
      (mindlinShearIntegrand G κ_s h_p K₂
        lMinusX lPlusX cMinusX cPlusX lMinusY lPlusY cMinusY cPlusY q x) volume 0 B_p)
    (hIntMx : ∀ q ∈ S, IntervalIntegrable (fun x ↦ ∫ y in (0 : ℝ)..B_p,
      mindlinMembraneIntegrand E ν h_p K₂
        lMinusX lPlusX cMinusX cPlusX lMinusY lPlusY cMinusY cPlusY q x y) volume 0 L_p)
    (hIntBx : ∀ q ∈ S, IntervalIntegrable (fun x ↦ ∫ y in (0 : ℝ)..B_p,
      mindlinBendingIntegrand E ν h_p K₂
        lMinusX lPlusX cMinusX cPlusX lMinusY lPlusY cMinusY cPlusY q x y) volume 0 L_p)
    (hIntSx : ∀ q ∈ S, IntervalIntegrable (fun x ↦ ∫ y in (0 : ℝ)..B_p,
      mindlinShearIntegrand G κ_s h_p K₂
        lMinusX lPlusX cMinusX cPlusX lMinusY lPlusY cMinusY cPlusY q x y) volume 0 L_p) :
    ConvexOn ℝ S
      (nonlocalMindlinEnergy E ν G κ_s L_p B_p h_p K₂
        lMinusX lPlusX cMinusX cPlusX lMinusY lPlusY cMinusY cPlusY) := by
  refine ⟨hS, fun q₁ hq₁ q₂ hq₂ a b ha hb hab ↦ ?_⟩
  rcases plateRigidities_nonneg hE hν hG hκ hh with ⟨hA, hD, hAs⟩
  let Φ : (ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ :=
    fun q x y ↦
      mindlinMembraneIntegrand E ν h_p K₂
          lMinusX lPlusX cMinusX cPlusX lMinusY lPlusY cMinusY cPlusY q x y +
        mindlinBendingIntegrand E ν h_p K₂
          lMinusX lPlusX cMinusX cPlusX lMinusY lPlusY cMinusY cPlusY q x y +
        mindlinShearIntegrand G κ_s h_p K₂
          lMinusX lPlusX cMinusX cPlusX lMinusY lPlusY cMinusY cPlusY q x y
  have hInty : ∀ q ∈ S, ∀ x, IntervalIntegrable (fun y ↦ Φ q x y) volume 0 B_p := fun q hq x ↦
    ((hIntMy q hq x).add (hIntBy q hq x)).add (hIntSy q hq x)
  have hIntx : ∀ q ∈ S, IntervalIntegrable (fun x ↦ ∫ y in (0 : ℝ)..B_p, Φ q x y) volume 0 L_p :=
    fun q hq ↦ by
      have hcongr : (fun x ↦ ∫ y in (0 : ℝ)..B_p, Φ q x y) =
          fun x ↦ (∫ y in (0 : ℝ)..B_p, mindlinMembraneIntegrand E ν h_p K₂
              lMinusX lPlusX cMinusX cPlusX lMinusY lPlusY cMinusY cPlusY q x y) +
            (∫ y in (0 : ℝ)..B_p, mindlinBendingIntegrand E ν h_p K₂
              lMinusX lPlusX cMinusX cPlusX lMinusY lPlusY cMinusY cPlusY q x y) +
            (∫ y in (0 : ℝ)..B_p, mindlinShearIntegrand G κ_s h_p K₂
              lMinusX lPlusX cMinusX cPlusX lMinusY lPlusY cMinusY cPlusY q x y) :=
        funext fun x ↦ by
          dsimp [Φ]
          rw [intervalIntegral.integral_add ((hIntMy q hq x).add (hIntBy q hq x)) (hIntSy q hq x),
            intervalIntegral.integral_add (hIntMy q hq x) (hIntBy q hq x)]
      rw [hcongr]; exact ((hIntMx q hq).add (hIntBx q hq)).add (hIntSx q hq)
  have hpt : ∀ x y : ℝ, Φ (a • q₁ + b • q₂) x y ≤ a * Φ q₁ x y + b * Φ q₂ x y := by
    intro x y
    have hxm1 := hIntXM q₁ hq₁ x y; have hxm2 := hIntXM q₂ hq₂ x y
    have hxp1 := hIntXP q₁ hq₁ x y; have hxp2 := hIntXP q₂ hq₂ x y
    have hym1 := hIntYM q₁ hq₁ x y; have hym2 := hIntYM q₂ hq₂ x y
    have hyp1 := hIntYP q₁ hq₁ x y; have hyp2 := hIntYP q₂ hq₂ x y
    have hDx1 : plateNonlocalDerivX K₂ lMinusX lPlusX cMinusX cPlusX (a • q₁.1 + b • q₂.1) x y =
        a * plateNonlocalDerivX K₂ lMinusX lPlusX cMinusX cPlusX q₁.1 x y +
          b * plateNonlocalDerivX K₂ lMinusX lPlusX cMinusX cPlusX q₂.1 x y := by
      rw [plateNonlocalDerivX_add K₂ lMinusX lPlusX cMinusX cPlusX
        (f := a • q₁.1) (g := b • q₂.1)
        (fun s ↦ DifferentiableAt.const_smul (hDiffX q₁ hq₁ y s).1 a)
        (fun s ↦ DifferentiableAt.const_smul (hDiffX q₂ hq₂ y s).1 b)
        (intervalIntegrable_plateX_smul a x y hxm1.1)
        (intervalIntegrable_plateX_smul b x y hxm2.1)
        (intervalIntegrable_plateX_smul a x y hxp1.1)
        (intervalIntegrable_plateX_smul b x y hxp2.1),
        plateNonlocalDerivX_smul, plateNonlocalDerivX_smul]
    have hDy1 : plateNonlocalDerivY K₂ lMinusY lPlusY cMinusY cPlusY (a • q₁.1 + b • q₂.1) x y =
        a * plateNonlocalDerivY K₂ lMinusY lPlusY cMinusY cPlusY q₁.1 x y +
          b * plateNonlocalDerivY K₂ lMinusY lPlusY cMinusY cPlusY q₂.1 x y := by
      rw [plateNonlocalDerivY_add K₂ lMinusY lPlusY cMinusY cPlusY
        (f := a • q₁.1) (g := b • q₂.1)
        (fun s ↦ DifferentiableAt.const_smul (hDiffY q₁ hq₁ x s).1 a)
        (fun s ↦ DifferentiableAt.const_smul (hDiffY q₂ hq₂ x s).1 b)
        (intervalIntegrable_plateY_smul a x y hym1.1)
        (intervalIntegrable_plateY_smul b x y hym2.1)
        (intervalIntegrable_plateY_smul a x y hyp1.1)
        (intervalIntegrable_plateY_smul b x y hyp2.1),
        plateNonlocalDerivY_smul, plateNonlocalDerivY_smul]
    have hDx2 : plateNonlocalDerivX K₂ lMinusX lPlusX cMinusX cPlusX
        (a • q₁.2.1 + b • q₂.2.1) x y =
        a * plateNonlocalDerivX K₂ lMinusX lPlusX cMinusX cPlusX q₁.2.1 x y +
          b * plateNonlocalDerivX K₂ lMinusX lPlusX cMinusX cPlusX q₂.2.1 x y := by
      rw [plateNonlocalDerivX_add K₂ lMinusX lPlusX cMinusX cPlusX
        (f := a • q₁.2.1) (g := b • q₂.2.1)
        (fun s ↦ DifferentiableAt.const_smul (hDiffX q₁ hq₁ y s).2.1 a)
        (fun s ↦ DifferentiableAt.const_smul (hDiffX q₂ hq₂ y s).2.1 b)
        (intervalIntegrable_plateX_smul a x y hxm1.2.1)
        (intervalIntegrable_plateX_smul b x y hxm2.2.1)
        (intervalIntegrable_plateX_smul a x y hxp1.2.1)
        (intervalIntegrable_plateX_smul b x y hxp2.2.1),
        plateNonlocalDerivX_smul, plateNonlocalDerivX_smul]
    have hDy2 : plateNonlocalDerivY K₂ lMinusY lPlusY cMinusY cPlusY
        (a • q₁.2.1 + b • q₂.2.1) x y =
        a * plateNonlocalDerivY K₂ lMinusY lPlusY cMinusY cPlusY q₁.2.1 x y +
          b * plateNonlocalDerivY K₂ lMinusY lPlusY cMinusY cPlusY q₂.2.1 x y := by
      rw [plateNonlocalDerivY_add K₂ lMinusY lPlusY cMinusY cPlusY
        (f := a • q₁.2.1) (g := b • q₂.2.1)
        (fun s ↦ DifferentiableAt.const_smul (hDiffY q₁ hq₁ x s).2.1 a)
        (fun s ↦ DifferentiableAt.const_smul (hDiffY q₂ hq₂ x s).2.1 b)
        (intervalIntegrable_plateY_smul a x y hym1.2.1)
        (intervalIntegrable_plateY_smul b x y hym2.2.1)
        (intervalIntegrable_plateY_smul a x y hyp1.2.1)
        (intervalIntegrable_plateY_smul b x y hyp2.2.1),
        plateNonlocalDerivY_smul, plateNonlocalDerivY_smul]
    have hDx3 : plateNonlocalDerivX K₂ lMinusX lPlusX cMinusX cPlusX
        (a • q₁.2.2.1 + b • q₂.2.2.1) x y =
        a * plateNonlocalDerivX K₂ lMinusX lPlusX cMinusX cPlusX q₁.2.2.1 x y +
          b * plateNonlocalDerivX K₂ lMinusX lPlusX cMinusX cPlusX q₂.2.2.1 x y := by
      rw [plateNonlocalDerivX_add K₂ lMinusX lPlusX cMinusX cPlusX
        (f := a • q₁.2.2.1) (g := b • q₂.2.2.1)
        (fun s ↦ DifferentiableAt.const_smul (hDiffX q₁ hq₁ y s).2.2.1 a)
        (fun s ↦ DifferentiableAt.const_smul (hDiffX q₂ hq₂ y s).2.2.1 b)
        (intervalIntegrable_plateX_smul a x y hxm1.2.2.1)
        (intervalIntegrable_plateX_smul b x y hxm2.2.2.1)
        (intervalIntegrable_plateX_smul a x y hxp1.2.2.1)
        (intervalIntegrable_plateX_smul b x y hxp2.2.2.1),
        plateNonlocalDerivX_smul, plateNonlocalDerivX_smul]
    have hDy3 : plateNonlocalDerivY K₂ lMinusY lPlusY cMinusY cPlusY
        (a • q₁.2.2.1 + b • q₂.2.2.1) x y =
        a * plateNonlocalDerivY K₂ lMinusY lPlusY cMinusY cPlusY q₁.2.2.1 x y +
          b * plateNonlocalDerivY K₂ lMinusY lPlusY cMinusY cPlusY q₂.2.2.1 x y := by
      rw [plateNonlocalDerivY_add K₂ lMinusY lPlusY cMinusY cPlusY
        (f := a • q₁.2.2.1) (g := b • q₂.2.2.1)
        (fun s ↦ DifferentiableAt.const_smul (hDiffY q₁ hq₁ x s).2.2.1 a)
        (fun s ↦ DifferentiableAt.const_smul (hDiffY q₂ hq₂ x s).2.2.1 b)
        (intervalIntegrable_plateY_smul a x y hym1.2.2.1)
        (intervalIntegrable_plateY_smul b x y hym2.2.2.1)
        (intervalIntegrable_plateY_smul a x y hyp1.2.2.1)
        (intervalIntegrable_plateY_smul b x y hyp2.2.2.1),
        plateNonlocalDerivY_smul, plateNonlocalDerivY_smul]
    have hDx4 : plateNonlocalDerivX K₂ lMinusX lPlusX cMinusX cPlusX
        (a • q₁.2.2.2.1 + b • q₂.2.2.2.1) x y =
        a * plateNonlocalDerivX K₂ lMinusX lPlusX cMinusX cPlusX q₁.2.2.2.1 x y +
          b * plateNonlocalDerivX K₂ lMinusX lPlusX cMinusX cPlusX q₂.2.2.2.1 x y := by
      rw [plateNonlocalDerivX_add K₂ lMinusX lPlusX cMinusX cPlusX
        (f := a • q₁.2.2.2.1) (g := b • q₂.2.2.2.1)
        (fun s ↦ DifferentiableAt.const_smul (hDiffX q₁ hq₁ y s).2.2.2.1 a)
        (fun s ↦ DifferentiableAt.const_smul (hDiffX q₂ hq₂ y s).2.2.2.1 b)
        (intervalIntegrable_plateX_smul a x y hxm1.2.2.2.1)
        (intervalIntegrable_plateX_smul b x y hxm2.2.2.2.1)
        (intervalIntegrable_plateX_smul a x y hxp1.2.2.2.1)
        (intervalIntegrable_plateX_smul b x y hxp2.2.2.2.1),
        plateNonlocalDerivX_smul, plateNonlocalDerivX_smul]
    have hDy4 : plateNonlocalDerivY K₂ lMinusY lPlusY cMinusY cPlusY
        (a • q₁.2.2.2.1 + b • q₂.2.2.2.1) x y =
        a * plateNonlocalDerivY K₂ lMinusY lPlusY cMinusY cPlusY q₁.2.2.2.1 x y +
          b * plateNonlocalDerivY K₂ lMinusY lPlusY cMinusY cPlusY q₂.2.2.2.1 x y := by
      rw [plateNonlocalDerivY_add K₂ lMinusY lPlusY cMinusY cPlusY
        (f := a • q₁.2.2.2.1) (g := b • q₂.2.2.2.1)
        (fun s ↦ DifferentiableAt.const_smul (hDiffY q₁ hq₁ x s).2.2.2.1 a)
        (fun s ↦ DifferentiableAt.const_smul (hDiffY q₂ hq₂ x s).2.2.2.1 b)
        (intervalIntegrable_plateY_smul a x y hym1.2.2.2.1)
        (intervalIntegrable_plateY_smul b x y hym2.2.2.2.1)
        (intervalIntegrable_plateY_smul a x y hyp1.2.2.2.1)
        (intervalIntegrable_plateY_smul b x y hyp2.2.2.2.1),
        plateNonlocalDerivY_smul, plateNonlocalDerivY_smul]
    have hDx5 : plateNonlocalDerivX K₂ lMinusX lPlusX cMinusX cPlusX
        (a • q₁.2.2.2.2 + b • q₂.2.2.2.2) x y =
        a * plateNonlocalDerivX K₂ lMinusX lPlusX cMinusX cPlusX q₁.2.2.2.2 x y +
          b * plateNonlocalDerivX K₂ lMinusX lPlusX cMinusX cPlusX q₂.2.2.2.2 x y := by
      rw [plateNonlocalDerivX_add K₂ lMinusX lPlusX cMinusX cPlusX
        (f := a • q₁.2.2.2.2) (g := b • q₂.2.2.2.2)
        (fun s ↦ DifferentiableAt.const_smul (hDiffX q₁ hq₁ y s).2.2.2.2 a)
        (fun s ↦ DifferentiableAt.const_smul (hDiffX q₂ hq₂ y s).2.2.2.2 b)
        (intervalIntegrable_plateX_smul a x y hxm1.2.2.2.2)
        (intervalIntegrable_plateX_smul b x y hxm2.2.2.2.2)
        (intervalIntegrable_plateX_smul a x y hxp1.2.2.2.2)
        (intervalIntegrable_plateX_smul b x y hxp2.2.2.2.2),
        plateNonlocalDerivX_smul, plateNonlocalDerivX_smul]
    have hDy5 : plateNonlocalDerivY K₂ lMinusY lPlusY cMinusY cPlusY
        (a • q₁.2.2.2.2 + b • q₂.2.2.2.2) x y =
        a * plateNonlocalDerivY K₂ lMinusY lPlusY cMinusY cPlusY q₁.2.2.2.2 x y +
          b * plateNonlocalDerivY K₂ lMinusY lPlusY cMinusY cPlusY q₂.2.2.2.2 x y := by
      rw [plateNonlocalDerivY_add K₂ lMinusY lPlusY cMinusY cPlusY
        (f := a • q₁.2.2.2.2) (g := b • q₂.2.2.2.2)
        (fun s ↦ DifferentiableAt.const_smul (hDiffY q₁ hq₁ x s).2.2.2.2 a)
        (fun s ↦ DifferentiableAt.const_smul (hDiffY q₂ hq₂ x s).2.2.2.2 b)
        (intervalIntegrable_plateY_smul a x y hym1.2.2.2.2)
        (intervalIntegrable_plateY_smul b x y hym2.2.2.2.2)
        (intervalIntegrable_plateY_smul a x y hyp1.2.2.2.2)
        (intervalIntegrable_plateY_smul b x y hyp2.2.2.2.2),
        plateNonlocalDerivY_smul, plateNonlocalDerivY_smul]
    dsimp [Φ]
    simp only [mindlinMembraneIntegrand_def, mindlinBendingIntegrand_def, mindlinShearIntegrand_def,
      Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    rw [hDx1, hDy1, hDx2, hDy2, hDx3, hDy3, hDx4, hDy4, hDx5, hDy5]
    set Dx := plateNonlocalDerivX K₂ lMinusX lPlusX cMinusX cPlusX
    set Dy := plateNonlocalDerivY K₂ lMinusY lPlusY cMinusY cPlusY
    have hbd := mindlinPointwise_convex_bound hA hD hAs hν ha hb hab
      (Dx q₁.1 x y) (Dx q₂.1 x y) (Dy q₁.2.1 x y) (Dy q₂.2.1 x y)
      (Dy q₁.1 x y + Dx q₁.2.1 x y) (Dy q₂.1 x y + Dx q₂.2.1 x y)
      (Dx q₁.2.2.2.1 x y) (Dx q₂.2.2.2.1 x y) (Dy q₁.2.2.2.2 x y) (Dy q₂.2.2.2.2 x y)
      (Dy q₁.2.2.2.1 x y + Dx q₁.2.2.2.2 x y) (Dy q₂.2.2.2.1 x y + Dx q₂.2.2.2.2 x y)
      (Dx q₁.2.2.1 x y - q₁.2.2.2.1 x y) (Dx q₂.2.2.1 x y - q₂.2.2.2.1 x y)
      (Dy q₁.2.2.1 x y - q₁.2.2.2.2 x y) (Dy q₂.2.2.1 x y - q₂.2.2.2.2 x y)
    have h1 : a * (Dy q₁.1 x y + Dx q₁.2.1 x y) + b * (Dy q₂.1 x y + Dx q₂.2.1 x y) =
        (a * Dy q₁.1 x y + b * Dy q₂.1 x y) + (a * Dx q₁.2.1 x y + b * Dx q₂.2.1 x y) := by ring
    have h2 : a * (Dy q₁.2.2.2.1 x y + Dx q₁.2.2.2.2 x y) +
          b * (Dy q₂.2.2.2.1 x y + Dx q₂.2.2.2.2 x y) =
        (a * Dy q₁.2.2.2.1 x y + b * Dy q₂.2.2.2.1 x y) +
          (a * Dx q₁.2.2.2.2 x y + b * Dx q₂.2.2.2.2 x y) := by ring
    have h3 : a * (Dx q₁.2.2.1 x y - q₁.2.2.2.1 x y) + b * (Dx q₂.2.2.1 x y - q₂.2.2.2.1 x y) =
        (a * Dx q₁.2.2.1 x y + b * Dx q₂.2.2.1 x y) -
          (a * q₁.2.2.2.1 x y + b * q₂.2.2.2.1 x y) := by ring
    have h4 : a * (Dy q₁.2.2.1 x y - q₁.2.2.2.2 x y) + b * (Dy q₂.2.2.1 x y - q₂.2.2.2.2 x y) =
        (a * Dy q₁.2.2.1 x y + b * Dy q₂.2.2.1 x y) -
          (a * q₁.2.2.2.2 x y + b * q₂.2.2.2.2 x y) := by ring
    rw [← h1, ← h2, ← h3, ← h4]
    exact hbd
  have hy_mono : ∀ x : ℝ, (∫ y in (0 : ℝ)..B_p, Φ (a • q₁ + b • q₂) x y) ≤
      a * (∫ y in (0 : ℝ)..B_p, Φ q₁ x y) + b * (∫ y in (0 : ℝ)..B_p, Φ q₂ x y) := fun x ↦ by
    have hm := intervalIntegral.integral_mono_on hB (hInty _ (hS hq₁ hq₂ ha hb hab) x)
      (((hInty q₁ hq₁ x).const_mul a).add ((hInty q₂ hq₂ x).const_mul b))
      fun y _ ↦ hpt x y
    rwa [intervalIntegral.integral_add ((hInty q₁ hq₁ x).const_mul a)
      ((hInty q₂ hq₂ x).const_mul b),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hm
  have hx_mono := intervalIntegral.integral_mono_on hL (hIntx _ (hS hq₁ hq₂ ha hb hab))
    (((hIntx q₁ hq₁).const_mul a).add ((hIntx q₂ hq₂).const_mul b)) fun x _ ↦ hy_mono x
  rw [intervalIntegral.integral_add ((hIntx q₁ hq₁).const_mul a) ((hIntx q₂ hq₂).const_mul b),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hx_mono
  have hsplit : ∀ {q}, q ∈ S →
      nonlocalMindlinEnergy E ν G κ_s L_p B_p h_p K₂
        lMinusX lPlusX cMinusX cPlusX lMinusY lPlusY cMinusY cPlusY q =
      (1 / 2 : ℝ) * ∫ x in (0 : ℝ)..L_p, ∫ y in (0 : ℝ)..B_p, Φ q x y := fun {q} hq ↦ by
    rw [nonlocalMindlinEnergy_def, mindlinPlateEnergy_def, mindlinMembraneEnergy_def,
      mindlinBendingEnergy_def, mindlinShearEnergy_def]
    have hy : ∀ x : ℝ, (∫ y in (0 : ℝ)..B_p, Φ q x y) =
        (∫ y in (0 : ℝ)..B_p, mindlinMembraneIntegrand E ν h_p K₂
            lMinusX lPlusX cMinusX cPlusX lMinusY lPlusY cMinusY cPlusY q x y) +
          (∫ y in (0 : ℝ)..B_p, mindlinBendingIntegrand E ν h_p K₂
            lMinusX lPlusX cMinusX cPlusX lMinusY lPlusY cMinusY cPlusY q x y) +
          (∫ y in (0 : ℝ)..B_p, mindlinShearIntegrand G κ_s h_p K₂
            lMinusX lPlusX cMinusX cPlusX lMinusY lPlusY cMinusY cPlusY q x y) :=
      fun x ↦ by
        dsimp [Φ]
        rw [intervalIntegral.integral_add ((hIntMy q hq x).add (hIntBy q hq x)) (hIntSy q hq x),
          intervalIntegral.integral_add (hIntMy q hq x) (hIntBy q hq x)]
    simp_rw [hy]
    rw [intervalIntegral.integral_add ((hIntMx q hq).add (hIntBx q hq)) (hIntSx q hq),
      intervalIntegral.integral_add (hIntMx q hq) (hIntBx q hq)]
    simp only [mindlinMembraneIntegrand_def, mindlinBendingIntegrand_def, mindlinShearIntegrand_def]
    ring
  rw [hsplit (hS hq₁ hq₂ ha hb hab), hsplit hq₁, hsplit hq₂]
  simp only [smul_eq_mul]
  linarith

end Papers.arxiv_2104_05818
