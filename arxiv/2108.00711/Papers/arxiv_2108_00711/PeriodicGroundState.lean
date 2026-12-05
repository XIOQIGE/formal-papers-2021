module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bobo Hua, Wendi Xu, "Existence of ground
   state solutions to some Nonlinear Schr\"{o}dinger equations on lattice graphs",
   arXiv:2108.00711, https://arxiv.org/abs/2108.00711. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2108_00711.QuasiTransitiveTools
public import Papers.arxiv_2108_00711.VariationalFunctional

/-!
# Periodic and Quasi-Transitive Ground States for Discrete Nonlinear Schrödinger Equations

Existence of ground-state solutions to $-\Delta u + P(x) u = f(x, u)$ ($u \in H^1(G)$) under
$T$-periodic hypotheses on $\mathbb{Z}^d$ and $\Gamma$-invariance on quasi-transitive locally
finite graphs, together with sharpness counterexamples and intended-domain witnesses:

1. **Nehari-sublevel coercivity**: every energy sublevel $\{u \in \mathcal{N} : \Phi(u) \le B\}$ on
   a locally finite graph with bounded positive potential $P$ and superquadratic Nehari
   nonlinearity $f$ is uniformly norm-bounded in `WeightedSobolevH1 G P`.
2. **$\Gamma$-invariant quasi-transitive ground states**: attainment of `TauCeti.nehariInfimum` by a
   critical point on `TauCeti.nehariManifold` via Ekeland's variational principle, vertex
   concentration, orbit-aligned pullbacks, weak compactness, and Fatou lower semicontinuity.
3. **$T$-periodic ground states on $\mathbb{Z}^d$**: unconditional attainment for all $d \in
   \mathbb{N}$ (including $d = 0$) and positive periods $T > 0$ via `intLatticePeriodSubgroup d T`.
4. **Potential-hill nonexistence and sharpness at $T = 0$**: on $\mathbb{Z}^1$ with $P_0(x) = 1 +
   (\|x\|_1 + 1)^{-1}$ and $f(x, s) = s^3$, $P_0$ is vacuously $0$-periodic and bounded in
   $(1, 2]$, yet $\inf_{\mathcal{N}_{P_0}} \Phi_{P_0} = c_1$ is strictly unattained.
5. **Intended-domain witnesses**: non-constant $2$-periodic checkerboard data on $\mathbb{Z}^2$,
   and automorphism-invariant two-valued data on the connected infinite non-vertex-transitive
   quasi-transitive graph `biInfiniteCombGraph`.

## Main declarations

* `GraphSchrodinger.exists_norm_le_of_mem_nehariManifold_of_functional_le`,
  `GraphSchrodinger.exists_nehari_minimizer_of_isQuasiTransitiveAction`,
  `GraphSchrodinger.exists_groundStateSolution_of_isQuasiTransitiveAction`,
  `GraphSchrodinger.exists_groundStateSolution_of_subgroup_aut`,
  `GraphSchrodinger.exists_groundStateSolution_of_isQuasiTransitive`,
  `GraphSchrodinger.exists_groundStateSolution_intLattice_periodic`.
* `GraphSchrodinger.intLatticeHillPotential`,
  `GraphSchrodinger.isLatticePeriodic_zero_intLatticeHillPotential`,
  `GraphSchrodinger.one_lt_intLatticeHillPotential`,
  `GraphSchrodinger.intLatticeHillPotential_le_two`,
  `GraphSchrodinger.instIsBoundedPositivePotentialIntLatticeHillPotential`,
  `GraphSchrodinger.tendsto_intLatticeHillPotential`,
  `GraphSchrodinger.not_exists_groundStateSolution_intLatticeHillPotential`,
  `GraphSchrodinger.exists_zero_periodic_without_groundStateSolution`.
* `GraphSchrodinger.isNehariNonlinearity_mul_cube`, `GraphSchrodinger.periodicCheckerPotential`,
  `GraphSchrodinger.periodicCheckerCubic`,
  `GraphSchrodinger.exists_groundStateSolution_periodicChecker`,
  `GraphSchrodinger.combTwoValuedPotential`, `GraphSchrodinger.combCubicNonlinearity`,
  `GraphSchrodinger.snd_biInfiniteCombGraph_aut`,
  `GraphSchrodinger.exists_groundStateSolution_biInfiniteCombGraph`.

## Source correspondence

Read against `NLS.tex` (B. Hua and W. Xu):
* Section 1 (`\label{thm1}`, lines 116–138) and Section 4 (lines 318–438):
  `GraphSchrodinger.exists_norm_le_of_mem_nehariManifold_of_functional_le`,
  `GraphSchrodinger.exists_groundStateSolution_intLattice_periodic`,
  `GraphSchrodinger.intLatticeHillPotential`,
  `GraphSchrodinger.not_exists_groundStateSolution_intLatticeHillPotential`,
  `GraphSchrodinger.exists_zero_periodic_without_groundStateSolution`,
  `GraphSchrodinger.periodicCheckerPotential`, `GraphSchrodinger.periodicCheckerCubic`,
  `GraphSchrodinger.exists_groundStateSolution_periodicChecker`.
* Section 1 (`\label{thm3}`, lines 156–160) and Section 5 (lines 500–504):
  `GraphSchrodinger.exists_nehari_minimizer_of_isQuasiTransitiveAction`,
  `GraphSchrodinger.exists_groundStateSolution_of_isQuasiTransitiveAction`,
  `GraphSchrodinger.exists_groundStateSolution_of_subgroup_aut`,
  `GraphSchrodinger.exists_groundStateSolution_of_isQuasiTransitive`,
  `GraphSchrodinger.combTwoValuedPotential`, `GraphSchrodinger.combCubicNonlinearity`,
  `GraphSchrodinger.snd_biInfiniteCombGraph_aut`,
  `GraphSchrodinger.exists_groundStateSolution_biInfiniteCombGraph`.

## Formalization notes

In `NLS.tex` line 116, periods $T \in \mathbb{N}$ denote positive periods with nonempty
$[0, T)^N \cap \mathbb{Z}^N$ at line 361, formalized via `0 < T` with $T = 0$ sharpness proved in
`exists_zero_periodic_without_groundStateSolution`; line 372 cites boundedness of $\Omega$ during
coercivity, whereas `exists_norm_le_of_mem_nehariManifold_of_functional_le` holds on arbitrary
locally finite graphs.
-/

@[expose] public section
open Filter Set Topology
namespace Papers.arxiv_2108_00711
noncomputable section

/-! ### 1. Nehari-Sublevel Coercivity on General Locally Finite Graphs -/
section SublevelCoercivity

/-- Every energy sublevel `{u ∈ nehariManifold (schrodingerFunctional G P f) | Φ(u) ≤ B}` on an
arbitrary locally finite graph `G` with bounded positive potential `P` and superquadratic Nehari
nonlinearity `f` is uniformly bounded in the weighted Sobolev norm. -/
theorem exists_norm_le_of_mem_nehariManifold_of_functional_le {V : Type*} (G : SimpleGraph V)
    [G.LocallyFinite] (P : V → ℝ) [IsBoundedPositivePotential P] (f : V → ℝ → ℝ)
    [IsNehariNonlinearity f] (B : ℝ) :
    ∃ M > (0 : ℝ), ∀ u ∈ TauCeti.nehariManifold (schrodingerFunctional G P f),
      schrodingerFunctional G P f u ≤ B → ‖u‖ ≤ M := by
  by_contra! h
  choose u hu_mem hu_le hu_gt using fun n : ℕ ↦ h ((n : ℝ) + 1) (by positivity)
  have hu_pos (n : ℕ) : 0 < ‖u n‖ := (by positivity : (0 : ℝ) < (n : ℝ) + 1).trans (hu_gt n)
  let v : ℕ → WeightedSobolevH1 G P := fun n ↦ ‖u n‖⁻¹ • u n
  have hv_norm (n : ℕ) : ‖v n‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hu_pos n)),
      inv_mul_cancel₀ (hu_pos n).ne']
  have hv_ray : ∀ s > (0 : ℝ), ∀ᶠ n in atTop, schrodingerFunctional G P f (s • v n) ≤ B :=
    fun s hs ↦ Eventually.of_forall fun n ↦ by
      have hsmul : s • v n = (s * ‖u n‖⁻¹) • u n := smul_smul s ‖u n‖⁻¹ (u n)
      have hmem' : u n ∈ TauCeti.nehariManifold (actionFunctional (schrodingerNemytskii G P f)) :=
        by rw [← schrodingerFunctional_def]; exact hu_mem n
      have hle := actionFunctional_smul_le_of_mem_nehariManifold hmem'
        (mul_nonneg hs.le (inv_nonneg.mpr (hu_pos n).le))
      rw [← schrodingerFunctional_def, ← hsmul] at hle; exact hle.trans (hu_le n)
  obtain ⟨q, hq, _, hnot⟩ := not_tendsto_tsum_rpow_of_unit_ray_bounded hv_norm ⟨B, hv_ray⟩
  rw [Metric.tendsto_atTop] at hnot; push Not at hnot
  obtain ⟨η, hη_pos, hfreq⟩ := hnot
  obtain ⟨C_lp, hC_lp_pos, hC_lp⟩ := exists_norm_weightedToLp2CLM_le (G := G) (P := P)
  let δ : ℝ := (η / (2 * C_lp ^ 2)) ^ (1 / (q - 2))
  have hδ_pos : 0 < δ := Real.rpow_pos_of_pos (by positivity) _
  obtain ⟨R, hR_pos, hsup⟩ := IsNehariNonlinearity.superquadratic (f := f) (1 / δ ^ 2)
  obtain ⟨n, hn, hn_dist⟩ := hfreq (Nat.ceil (R / δ))
  have hn_sum : η ≤ ∑' x : V, |v n x| ^ q := by
    have hnn : 0 ≤ ∑' x : V, |v n x| ^ q := tsum_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) q
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hn_dist
  have hv_lp : ‖weightedToLp2CLM G P (v n)‖ ≤ C_lp := by
    simpa only [hv_norm n, mul_one] using hC_lp (v n)
  obtain ⟨y, hy⟩ : ∃ y : V, δ ≤ |v n y| :=
    exists_le_abs_of_le_tsum_rpow (u := weightedToLp2CLM G P (v n)) hq hη_pos hC_lp_pos hn_sum hv_lp
  have hun_norm_gt : R / δ < ‖u n‖ := (Nat.le_ceil (R / δ)).trans_lt
    ((Nat.cast_le.mpr hn).trans_lt ((lt_add_one (n : ℝ)).trans (hu_gt n)))
  have hun_eq : ‖u n‖ • v n = u n := by
    dsimp only [v]; rw [smul_smul, mul_inv_cancel₀ (hu_pos n).ne', one_smul]
  have huny_abs : |u n y| = ‖u n‖ * |v n y| := calc
    |u n y| = |(‖u n‖ • v n) y| := by rw [hun_eq]
    _ = ‖u n‖ * |v n y| := by
      rw [WeightedSobolevH1.coe_smul, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (hu_pos n)]
  have hR_le : R ≤ |u n y| := by
    rw [huny_abs]; exact ((div_lt_iff₀ hδ_pos).mp hun_norm_gt).le.trans
      (mul_le_mul_of_nonneg_left hy (hu_pos n).le)
  have huny_sq_ge : ‖u n‖ ^ 2 * δ ^ 2 ≤ (u n y) ^ 2 := by
    rw [← sq_abs (u n y), huny_abs, mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ_pos.le hy 2) (sq_nonneg ‖u n‖)
  have huny_sq_pos : 0 < (u n y) ^ 2 := sq_pos_of_ne_zero (abs_pos.mp (hR_pos.trans_le hR_le))
  have hprim_ge : ‖u n‖ ^ 2 ≤ primitiveF f y (u n y) := by
    have h1 := (le_div_iff₀ huny_sq_pos).mp (hsup y (u n y) hR_le)
    have h2 : ‖u n‖ ^ 2 ≤ 1 / δ ^ 2 * (u n y) ^ 2 := calc
      ‖u n‖ ^ 2 = 1 / δ ^ 2 * (‖u n‖ ^ 2 * δ ^ 2) := by field_simp [hδ_pos.ne']
      _ ≤ 1 / δ ^ 2 * (u n y) ^ 2 := mul_le_mul_of_nonneg_left huny_sq_ge (by positivity)
    exact h2.trans h1
  have hnem_ge : ‖u n‖ ^ 2 ≤ schrodingerNemytskii G P f (u n) := hprim_ge.trans
    (by rw [schrodingerNemytskii_def]; exact primitiveF_le_l2Nemytskii f _ y)
  obtain ⟨α, hα_pos, hα⟩ :=
    exists_nehariManifold_energy_lower_bound (I := schrodingerNemytskii G P f)
  have hΦ_pos : 0 < schrodingerFunctional G P f (u n) := by
    rw [schrodingerFunctional_def]
    exact hα_pos.trans_le (hα (u n) (by rw [← schrodingerFunctional_def]; exact hu_mem n))
  have hΦ_eq := schrodingerFunctional_apply G P f (u n)
  nlinarith [sq_pos_of_pos (hu_pos n)]

end SublevelCoercivity

/-! ### 2. $\Gamma$-Invariant Ground States on Quasi-Transitive Graphs -/

section QuasiTransitiveGroundState

/-- On any nonempty locally finite graph `G` admitting a quasi-transitive group action of `Γ` under
which the bounded positive potential `P` and superquadratic Nehari nonlinearity `f` are invariant,
the Nehari infimum of `schrodingerFunctional G P f` is attained at a critical point on
`TauCeti.nehariManifold`. -/
theorem exists_nehari_minimizer_of_isQuasiTransitiveAction {V : Type*} [Nonempty V]
    (G : SimpleGraph V) [G.LocallyFinite] {Γ : Type*} [Group Γ] [MulAction Γ V]
    (hqt : G.IsQuasiTransitiveAction Γ) (P : V → ℝ) [IsBoundedPositivePotential P]
    (hP_inv : ∀ (g : Γ) (x : V), P (g • x) = P x) (f : V → ℝ → ℝ) [IsNehariNonlinearity f]
    (hf_inv : ∀ (g : Γ) (x : V) (t : ℝ), f (g • x) t = f x t) :
    ∃ u ∈ TauCeti.nehariManifold (schrodingerFunctional G P f),
      fderiv ℝ (schrodingerFunctional G P f) u = 0 ∧
        schrodingerFunctional G P f u = TauCeti.nehariInfimum (schrodingerFunctional G P f) := by
  have : G.IsIsometricAction Γ := (SimpleGraph.isQuasiTransitiveAction_iff.mp hqt).2
  let I := schrodingerNemytskii G P f; let Φ := schrodingerFunctional G P f
  let c := TauCeti.nehariInfimum Φ
  obtain ⟨w, _, hps⟩ := exists_sphere_and_nehari_palaisSmaleSeq_nehariInfimum (I := I)
  let u₀_seq : ℕ → WeightedSobolevH1 G P := fun n ↦ (nehariHomeo I (w n) : WeightedSobolevH1 G P)
  have hu₀_mem (n : ℕ) : u₀_seq n ∈ TauCeti.nehariManifold Φ := by
    change (nehariHomeo I (w n) : WeightedSobolevH1 G P) ∈
      TauCeti.nehariManifold (schrodingerFunctional G P f)
    rw [schrodingerFunctional_def]; exact (nehariHomeo I (w n)).2
  obtain ⟨hu₀_val_raw, hu₀_deriv_raw⟩ := TauCeti.isPalaisSmaleSeqAt_iff.mp hps
  have hu₀_val : Tendsto (fun n ↦ Φ (u₀_seq n)) atTop (𝓝 c) := by
    simpa only [Function.comp_def, Φ, c, I, u₀_seq, schrodingerFunctional_def] using hu₀_val_raw
  have hu₀_deriv : Tendsto (fun n ↦ ‖fderiv ℝ Φ (u₀_seq n)‖) atTop (𝓝 0) := by
    simpa only [Φ, I, u₀_seq, schrodingerFunctional_def] using hu₀_deriv_raw
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hu₀_val.eventually (Iio_mem_nhds (lt_add_one c)))
  let u₁ : ℕ → WeightedSobolevH1 G P := fun n ↦ u₀_seq (n + N₀)
  have hu₁_mem (n : ℕ) : u₁ n ∈ TauCeti.nehariManifold Φ := hu₀_mem (n + N₀)
  have hu₁_le (n : ℕ) : Φ (u₁ n) ≤ c + 1 := (hN₀ (n + N₀) (Nat.le_add_left N₀ n)).le
  have hu₁_val : Tendsto (fun n ↦ Φ (u₁ n)) atTop (𝓝 c) := hu₀_val.comp (tendsto_add_atTop_nat N₀)
  have hu₁_deriv : Tendsto (fun n ↦ ‖fderiv ℝ Φ (u₁ n)‖) atTop (𝓝 0) :=
    hu₀_deriv.comp (tendsto_add_atTop_nat N₀)
  obtain ⟨M, hM_pos, hM⟩ := exists_norm_le_of_mem_nehariManifold_of_functional_le G P f (c + 1)
  have hu₁_norm (n : ℕ) : ‖u₁ n‖ ≤ M := hM (u₁ n) (hu₁_mem n) (hu₁_le n)
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    exists_pos_le_abs_of_mem_nehariManifold_of_norm_le (G := G) (P := P) (f := f) hM_pos
  choose y hy using fun n : ℕ ↦ hδ (u₁ n) (hu₁_mem n) (hu₁_norm n)
  obtain ⟨x₀, g, σ, hσ, horb⟩ := exists_subseq_orbit_eq hqt y
  have hP_iso (k : ℕ) (x : V) : P (G.mulActionIso (g k) x) = P x := by
    rw [SimpleGraph.mulActionIso_apply]; exact hP_inv (g k) x
  have hf_iso (k : ℕ) (x : V) (t : ℝ) : f (G.mulActionIso (g k) x) t = f x t := by
    rw [SimpleGraph.mulActionIso_apply]; exact hf_inv (g k) x t
  let u₂ : ℕ → WeightedSobolevH1 G P :=
    fun k ↦ weightedSobolevPullback G P (hP_iso k) (u₁ (σ k))
  have hu₂_mem (k : ℕ) : u₂ k ∈ TauCeti.nehariManifold Φ :=
    (weightedSobolevPullback_mem_nehariManifold_iff (hP_iso k) (hf_iso k)).mpr (hu₁_mem (σ k))
  have hu₂_norm (k : ℕ) : ‖u₂ k‖ ≤ M := by
    simpa only [u₂, LinearIsometryEquiv.norm_map] using hu₁_norm (σ k)
  have hu₂_val : Tendsto (fun k ↦ Φ (u₂ k)) atTop (𝓝 c) :=
    (hu₁_val.comp hσ.tendsto_atTop).congr fun k ↦
      (schrodingerFunctional_weightedSobolevPullback (hP_iso k) (hf_iso k) (u₁ (σ k))).symm
  have hu₂_deriv : Tendsto (fun k ↦ ‖fderiv ℝ Φ (u₂ k)‖) atTop (𝓝 0) :=
    (hu₁_deriv.comp hσ.tendsto_atTop).congr fun k ↦
      (norm_fderiv_schrodingerFunctional_weightedSobolevPullback
        (hP_iso k) (hf_iso k) (u₁ (σ k))).symm
  have hu₂_x₀ (k : ℕ) : δ ≤ |u₂ k x₀| := by
    have hsymm : (G.mulActionIso (g k)).symm x₀ = y (σ k) := (G.mulActionIso (g k)).injective
      (by rw [RelIso.apply_symm_apply, SimpleGraph.mulActionIso_apply]; exact (horb k).symm)
    simpa only [u₂, weightedSobolevPullback_apply, hsymm] using hy (σ k)
  obtain ⟨u₀, τ, hτ, hw_lim⟩ := exists_subseq_tendsto_toWeakSpace ⟨M, hu₂_norm⟩
  have hpt (x : V) : Tendsto (fun j ↦ u₂ (τ j) x) atTop (𝓝 (u₀ x)) :=
    tendsto_apply_of_tendsto_toWeakSpace hw_lim x
  have hu₀_x₀ : δ ≤ |u₀ x₀| :=
    ge_of_tendsto (hpt x₀).abs (Eventually.of_forall fun j ↦ hu₂_x₀ (τ j))
  have hu₀_ne : u₀ ≠ 0 := fun h0 ↦ (hδ_pos.trans_le hu₀_x₀).ne' (by simp [h0])
  have hu₀_crit : fderiv ℝ Φ u₀ = 0 :=
    fderiv_schrodingerFunctional_eq_zero_of_tendsto_toWeakSpace hw_lim
      (hu₂_deriv.comp hτ.tendsto_atTop)
  have hu₀_mem_N : u₀ ∈ TauCeti.nehariManifold Φ :=
    TauCeti.mem_nehariManifold_iff.mpr ⟨hu₀_ne, by rw [hu₀_crit]; simp⟩
  have hdens_lim : Tendsto (fun j ↦ ∑' x : V, nehariDensity f x (u₂ (τ j) x)) atTop (𝓝 c) :=
    (hu₂_val.comp hτ.tendsto_atTop).congr fun j ↦
      schrodingerFunctional_eq_tsum_nehariDensity_of_mem_nehariManifold (hu₂_mem (τ j))
  have hu₀_le_c : Φ u₀ ≤ c := by
    dsimp only [Φ]
    rw [schrodingerFunctional_eq_tsum_nehariDensity_of_mem_nehariManifold hu₀_mem_N]
    exact tsum_nehariDensity_le_of_tendsto
      (u := fun j ↦ weightedToLp2CLM G P (u₂ (τ j))) (u₀ := weightedToLp2CLM G P u₀)
      hdens_lim hpt
  exact ⟨u₀, hu₀_mem_N, hu₀_crit,
    (fderiv_schrodingerFunctional_eq_zero_of_le_nehariInfimum hu₀_mem_N hu₀_le_c).2⟩
/-- On any nonempty locally finite graph `G` admitting a quasi-transitive group action of `Γ`, every
strictly positive `Γ`-invariant potential `P` and `Γ`-invariant superquadratic Nehari nonlinearity
`f` admit a ground-state solution in `SobolevH1 G`. -/
theorem exists_groundStateSolution_of_isQuasiTransitiveAction {V : Type*} [Nonempty V]
    (G : SimpleGraph V) [G.LocallyFinite] {Γ : Type*} [Group Γ] [MulAction Γ V]
    (hqt : G.IsQuasiTransitiveAction Γ) {P : V → ℝ} (hP_pos : ∀ x : V, 0 < P x)
    (hP_inv : ∀ (g : Γ) (x : V), P (g • x) = P x) {f : V → ℝ → ℝ} [IsNehariNonlinearity f]
    (hf_inv : ∀ (g : Γ) (x : V) (t : ℝ), f (g • x) t = f x t) :
    ∃ u : SobolevH1 G, IsGroundStateSolution G P f u := by
  have : IsBoundedPositivePotential P := isBoundedPositivePotential_iff.mpr
    (exists_pos_bounds_of_invariant_of_isQuasiTransitiveAction hqt hP_inv hP_pos)
  obtain ⟨u, hu_mem, hu_crit, hu_eq⟩ :=
    exists_nehari_minimizer_of_isQuasiTransitiveAction G hqt P hP_inv f hf_inv
  exact ⟨u.toSobolev, isGroundStateSolution_of_nehari_minimizer hu_mem hu_crit hu_eq.le⟩
/-- Subgroup formulation of ground-state existence on quasi-transitive graphs: if a subgroup
`Γ : Subgroup (G ≃g G)` acts with finitely many vertex orbits on a nonempty locally finite graph
`G`, then every strictly positive `Γ`-invariant potential `P` and `Γ`-invariant superquadratic
Nehari nonlinearity `f` admit a ground-state solution in `SobolevH1 G`. -/
theorem exists_groundStateSolution_of_subgroup_aut {V : Type*} [Nonempty V]
    (G : SimpleGraph V) [G.LocallyFinite] (Γ : Subgroup (G ≃g G))
    [Finite (MulAction.orbitRel.Quotient Γ V)] {P : V → ℝ} (hP_pos : ∀ x : V, 0 < P x)
    (hP_inv : ∀ (g : Γ) (x : V), P (g • x) = P x) {f : V → ℝ → ℝ} [IsNehariNonlinearity f]
    (hf_inv : ∀ (g : Γ) (x : V) (t : ℝ), f (g • x) t = f x t) :
    ∃ u : SobolevH1 G, IsGroundStateSolution G P f u :=
  exists_groundStateSolution_of_isQuasiTransitiveAction G
    ((isQuasiTransitiveAction_subgroup_iff G Γ).mpr ‹_›) hP_pos hP_inv hf_inv
/-- Full automorphism-group specialization: on any nonempty locally finite quasi-transitive graph
`G`, every strictly positive `(G ≃g G)`-invariant potential `P` and `(G ≃g G)`-invariant
superquadratic Nehari nonlinearity `f` admit a ground-state solution in `SobolevH1 G`. -/
theorem exists_groundStateSolution_of_isQuasiTransitive {V : Type*} [Nonempty V]
    (G : SimpleGraph V) [G.LocallyFinite] (hqt : G.IsQuasiTransitive) {P : V → ℝ}
    (hP_pos : ∀ x : V, 0 < P x) (hP_inv : ∀ (φ : G ≃g G) (x : V), P (φ x) = P x)
    {f : V → ℝ → ℝ} [IsNehariNonlinearity f]
    (hf_inv : ∀ (φ : G ≃g G) (x : V) (t : ℝ), f (φ x) t = f x t) :
    ∃ u : SobolevH1 G, IsGroundStateSolution G P f u :=
  exists_groundStateSolution_of_isQuasiTransitiveAction G
    (SimpleGraph.isQuasiTransitiveAction_iff.mpr
      ⟨SimpleGraph.isQuasiTransitive_iff.mp hqt, inferInstance⟩)
    hP_pos hP_inv hf_inv

end QuasiTransitiveGroundState

/-! ### 3. $T$-Periodic Ground States on Integer Lattice Graphs $\mathbb{Z}^d$ -/
section PeriodicLatticeGroundState
/-- On the $d$-dimensional integer lattice graph `SimpleGraph.intLatticeGraph d` (for any
$d \in \mathbb{N}$ and any positive period $T > 0$), every strictly positive $T$-periodic potential
`P` and coordinatewise $T$-periodic superquadratic Nehari nonlinearity `f` admit a ground-state
solution in `SobolevH1 (SimpleGraph.intLatticeGraph d)`. -/
theorem exists_groundStateSolution_intLattice_periodic {d T : ℕ} (hT : 0 < T)
    {P : (Fin d → ℤ) → ℝ} (hP_per : Combinatorics.Grid.IsLatticePeriodic T P)
    (hP_pos : ∀ x : Fin d → ℤ, 0 < P x) {f : (Fin d → ℤ) → ℝ → ℝ} [IsNehariNonlinearity f]
    (hf_per : ∀ t : ℝ, Combinatorics.Grid.IsLatticePeriodic T (fun x ↦ f x t)) :
    ∃ u : SobolevH1 (SimpleGraph.intLatticeGraph d),
      IsGroundStateSolution (SimpleGraph.intLatticeGraph d) P f u :=
  exists_groundStateSolution_of_isQuasiTransitiveAction (SimpleGraph.intLatticeGraph d)
    (isQuasiTransitiveAction_intLatticePeriodSubgroup hT) hP_pos
    (invariant_intLatticePeriodSubgroup_of_isLatticePeriodic hP_per)
    (fun g x t ↦ invariant_intLatticePeriodSubgroup_of_isLatticePeriodic (hf_per t) g x)
end PeriodicLatticeGroundState

/-! ### 4. Potential-Hill Nonexistence and Sharpness of $0 < T$ at $T = 0$ -/
section PotentialHillSharpness
/-- Strictly decreasing radially decaying potential hill $P_0(x) = 1 + (\|x\|_1 + 1)^{-1}$ on the
one-dimensional integer lattice $\mathbb{Z}^1$ (`Fin 1 → ℤ`), bounded in $(1, 2]$ and tending to
its infimum $1$ as $\|x\|_1 \to \infty$. -/
def intLatticeHillPotential (x : Fin 1 → ℤ) : ℝ :=
  1 + ((Combinatorics.Grid.intL1Norm x : ℝ) + 1)⁻¹
theorem intLatticeHillPotential_def :
    intLatticeHillPotential =
      fun x : Fin 1 → ℤ ↦ 1 + ((Combinatorics.Grid.intL1Norm x : ℝ) + 1)⁻¹ := rfl
@[simp, grind =] theorem intLatticeHillPotential_apply (x : Fin 1 → ℤ) :
    intLatticeHillPotential x = 1 + ((Combinatorics.Grid.intL1Norm x : ℝ) + 1)⁻¹ := rfl

/-- `intLatticeHillPotential` is vacuously $0$-periodic on $\mathbb{Z}^1$. -/
theorem isLatticePeriodic_zero_intLatticeHillPotential :
    Combinatorics.Grid.IsLatticePeriodic 0 intLatticeHillPotential :=
  Combinatorics.Grid.isLatticePeriodic_zero intLatticeHillPotential
/-- Strict lower bound `1 < intLatticeHillPotential x` at every vertex $x \in \mathbb{Z}^1$. -/
theorem one_lt_intLatticeHillPotential (x : Fin 1 → ℤ) : 1 < intLatticeHillPotential x := by
  rw [intLatticeHillPotential_apply]
  linarith [inv_pos.mpr (by positivity : (0 : ℝ) < (Combinatorics.Grid.intL1Norm x : ℝ) + 1)]
/-- Uniform upper bound `intLatticeHillPotential x ≤ 2` at every vertex $x \in \mathbb{Z}^1$. -/
theorem intLatticeHillPotential_le_two (x : Fin 1 → ℤ) : intLatticeHillPotential x ≤ 2 := by
  rw [intLatticeHillPotential_apply]
  have h1 : (1 : ℝ) ≤ (Combinatorics.Grid.intL1Norm x : ℝ) + 1 := by
    linarith [Nat.cast_nonneg (α := ℝ) (Combinatorics.Grid.intL1Norm x)]
  linarith [inv_le_one_of_one_le₀ h1]
/-- `intLatticeHillPotential` is a bounded uniformly positive potential on $\mathbb{Z}^1$. -/
instance instIsBoundedPositivePotentialIntLatticeHillPotential :
    IsBoundedPositivePotential intLatticeHillPotential where
  exists_lower := ⟨1, zero_lt_one, fun x ↦ (one_lt_intLatticeHillPotential x).le⟩
  exists_upper := ⟨2, zero_lt_two, intLatticeHillPotential_le_two⟩
/-- Asymptotic limit `intLatticeHillPotential x → 1` as `Combinatorics.Grid.intL1Norm x → ∞`. -/
theorem tendsto_intLatticeHillPotential :
    Tendsto intLatticeHillPotential (atTop.comap Combinatorics.Grid.intL1Norm) (𝓝 1) := by
  rw [← Combinatorics.Grid.cofinite_eq_comap_intL1Norm 1, intLatticeHillPotential_def]
  simpa [one_div] using
    tendsto_const_nhds.add Combinatorics.Grid.tendsto_inv_intL1Norm_add_one_cofinite

private lemma primitiveF_cube_eq {V : Type*} (x : V) (t : ℝ) :
    primitiveF (fun _ : V ↦ fun s : ℝ ↦ s ^ 3) x t = (1 / 4 : ℝ) * t ^ 4 := by
  have hfun : (fun s : ℝ ↦ s ^ 3) = powerNonlinearity 4 :=
    funext fun s ↦ (powerNonlinearity_four s).symm
  have hpow : |t| ^ (4 : ℝ) = t ^ 4 := by
    rw [show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast]
    calc |t| ^ 4 = (|t| ^ 2) ^ 2 := by ring
      _ = (t ^ 2) ^ 2 := by rw [sq_abs]
      _ = t ^ 4 := by ring
  rw [primitiveF_def, hfun, integral_powerNonlinearity (by norm_num : (2 : ℝ) < 4) t, hpow]; ring

private lemma strict_lower_bound_intLatticeHillPotential
    {u : SobolevH1 (SimpleGraph.intLatticeGraph 1)}
    (hu : u ∈ schrodingerNehariSet (SimpleGraph.intLatticeGraph 1)
      intLatticeHillPotential (fun _ s ↦ s ^ 3)) :
    have : IsBoundedPositivePotential (fun _ : Fin 1 → ℤ ↦ (1 : ℝ)) :=
      IsBoundedPositivePotential.const zero_lt_one
    TauCeti.nehariInfimum (schrodingerFunctional (SimpleGraph.intLatticeGraph 1)
      (fun _ ↦ (1 : ℝ)) (fun _ s ↦ s ^ 3)) <
      schrodingerEnergy (SimpleGraph.intLatticeGraph 1) intLatticeHillPotential
        (fun _ s ↦ s ^ 3) u := by
  let G₁ := SimpleGraph.intLatticeGraph 1; let P₀ := intLatticeHillPotential
  let P₁ : (Fin 1 → ℤ) → ℝ := fun _ ↦ 1; let fcube : (Fin 1 → ℤ) → ℝ → ℝ := fun _ s ↦ s ^ 3
  have : IsBoundedPositivePotential P₁ := IsBoundedPositivePotential.const zero_lt_one
  let u₀ : WeightedSobolevH1 G₁ P₀ := ⟨u⟩; let u₁ : WeightedSobolevH1 G₁ P₁ := ⟨u⟩
  have hu₀_mem : u₀ ∈ TauCeti.nehariManifold (schrodingerFunctional G₁ P₀ fcube) :=
    mem_nehariManifold_schrodingerFunctional_iff.mpr hu
  have hu_ne : u ≠ 0 := (mem_schrodingerNehariSet_iff.mp hu).1
  have hu₁_ne : u₁ ≠ 0 := fun h0 ↦ hu_ne (congrArg WeightedSobolevH1.toSobolev h0)
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : Fin 1 → ℤ, u x₀ ≠ 0 := by
    by_contra! hall; exact hu_ne (SobolevH1.ext hall)
  let s₁ : ℝ := nehariScale (schrodingerNemytskii G₁ P₁ fcube) u₁
  have hs₁ : 0 < s₁ := nehariScale_pos hu₁_ne
  have hs₁_mem : s₁ • u₁ ∈ TauCeti.nehariManifold (schrodingerFunctional G₁ P₁ fcube) := by
    rw [schrodingerFunctional_def]; exact nehariScale_smul_mem_nehariManifold hu₁_ne
  have hc₁_le : TauCeti.nehariInfimum (schrodingerFunctional G₁ P₁ fcube) ≤
      schrodingerFunctional G₁ P₁ fcube (s₁ • u₁) :=
    TauCeti.nehariInfimum_le
      (bddBelow_image_nehariManifold_actionFunctional (I := schrodingerNemytskii G₁ P₁ fcube))
      hs₁_mem
  have hnem_eq : schrodingerNemytskii G₁ P₁ fcube (s₁ • u₁) =
      schrodingerNemytskii G₁ P₀ fcube (s₁ • u₀) := by
    rw [schrodingerNemytskii_eq_tsum, schrodingerNemytskii_eq_tsum]; rfl
  have hsum₀ := summable_pot_sq_sobolevH1 P₀ (s₁ • u)
  have hsum₁ := summable_pot_sq_sobolevH1 P₁ (s₁ • u)
  have hdiff_pos : 0 < (∑' x : Fin 1 → ℤ, P₀ x * ((s₁ • u) x) ^ 2) -
      ∑' x : Fin 1 → ℤ, P₁ x * ((s₁ • u) x) ^ 2 := by
    rw [← hsum₀.tsum_sub hsum₁]
    have hnn (x : Fin 1 → ℤ) : 0 ≤ P₀ x * ((s₁ • u) x) ^ 2 - P₁ x * ((s₁ • u) x) ^ 2 := by
      nlinarith [(one_lt_intLatticeHillPotential x).le, sq_nonneg ((s₁ • u) x)]
    have hx₀_pos : 0 < P₀ x₀ * ((s₁ • u) x₀) ^ 2 - P₁ x₀ * ((s₁ • u) x₀) ^ 2 := by
      have hlt : P₁ x₀ < P₀ x₀ := one_lt_intLatticeHillPotential x₀
      have hsq : 0 < ((s₁ • u) x₀) ^ 2 := sq_pos_of_ne_zero (mul_ne_zero hs₁.ne' hx₀)
      nlinarith
    exact hx₀_pos.trans_le ((hsum₀.sub hsum₁).le_tsum x₀ fun x _ ↦ hnn x)
  have hnorm_lt : ‖s₁ • u₁‖ ^ 2 < ‖s₁ • u₀‖ ^ 2 := by
    rw [norm_sq_weightedSobolevH1_eq_dirichletEnergy_add,
      norm_sq_weightedSobolevH1_eq_dirichletEnergy_add]
    change dirichletEnergy G₁ (s₁ • u) + (∑' x, P₁ x * ((s₁ • u) x) ^ 2) <
      dirichletEnergy G₁ (s₁ • u) + ∑' x, P₀ x * ((s₁ • u) x) ^ 2
    linarith
  have hΦ_lt : schrodingerFunctional G₁ P₁ fcube (s₁ • u₁) <
      schrodingerFunctional G₁ P₀ fcube (s₁ • u₀) := by
    rw [schrodingerFunctional_apply, schrodingerFunctional_apply, hnem_eq]; linarith
  have hray_le : schrodingerFunctional G₁ P₀ fcube (s₁ • u₀) ≤
      schrodingerFunctional G₁ P₀ fcube u₀ := by
    rw [schrodingerFunctional_def]
    exact actionFunctional_smul_le_of_mem_nehariManifold
      (by rwa [← schrodingerFunctional_def]) hs₁.le
  rw [← schrodingerFunctional_eq_schrodingerEnergy G₁ P₀ fcube u₀]
  exact (hc₁_le.trans_lt hΦ_lt).trans_le hray_le

private lemma tendsto_pullback_hill_norm_sq
    (w : WeightedSobolevH1 (SimpleGraph.intLatticeGraph 1) (fun _ ↦ (1 : ℝ))) :
    have : IsBoundedPositivePotential (fun _ : Fin 1 → ℤ ↦ (1 : ℝ)) :=
      IsBoundedPositivePotential.const zero_lt_one
    Tendsto (fun n : ℕ ↦
      ‖(⟨sobolevPullback (SimpleGraph.intLatticeGraph 1)
          (SimpleGraph.intLatticeTranslateIso (fun _ : Fin 1 ↦ (n : ℤ))) w.toSobolev⟩ :
        WeightedSobolevH1 (SimpleGraph.intLatticeGraph 1) intLatticeHillPotential)‖ ^ 2)
      atTop (𝓝 (‖w‖ ^ 2)) := by
  let G₁ := SimpleGraph.intLatticeGraph 1; let P₀ := intLatticeHillPotential
  let P₁ : (Fin 1 → ℤ) → ℝ := fun _ ↦ 1
  have : IsBoundedPositivePotential P₁ := IsBoundedPositivePotential.const zero_lt_one
  let τ : ℕ → (G₁ ≃g G₁) := fun n ↦ SimpleGraph.intLatticeTranslateIso (fun _ : Fin 1 ↦ (n : ℤ))
  let z : ℕ → WeightedSobolevH1 G₁ P₀ := fun n ↦ ⟨sobolevPullback G₁ (τ n) w.toSobolev⟩
  let g : ℕ → (Fin 1 → ℤ) → ℝ := fun n y ↦ (P₀ (τ n y) - 1) * (w y) ^ 2
  have hw_hasSum : HasSum (fun y : Fin 1 → ℤ ↦ (w y) ^ 2)
      (‖weightedToLp2CLM G₁ P₁ w‖ ^ 2) := by
    simpa [Real.norm_eq_abs, sq_abs] using
      lp.hasSum_norm (p := 2) (by norm_num) (weightedToLp2CLM G₁ P₁ w)
  have hg_nonneg (n : ℕ) (y : Fin 1 → ℤ) : 0 ≤ g n y :=
    mul_nonneg (sub_nonneg.mpr (one_lt_intLatticeHillPotential (τ n y)).le) (sq_nonneg (w y))
  have hg_le (n : ℕ) (y : Fin 1 → ℤ) : g n y ≤ (w y) ^ 2 :=
    mul_le_of_le_one_left (sq_nonneg (w y)) (by linarith [intLatticeHillPotential_le_two (τ n y)])
  have hg_sum (n : ℕ) : Summable (g n) :=
    hw_hasSum.summable.of_nonneg_of_le (hg_nonneg n) (hg_le n)
  have hdiff_eq (n : ℕ) : ‖z n‖ ^ 2 - ‖w‖ ^ 2 = ∑' y : Fin 1 → ℤ, g n y := by
    rw [norm_sq_weightedSobolevH1_eq_dirichletEnergy_add (z n),
      norm_sq_weightedSobolevH1_eq_dirichletEnergy_add w]
    change (dirichletEnergy G₁ (sobolevPullback G₁ (τ n) w.toSobolev) +
        ∑' x, P₀ x * (w ((τ n).symm x)) ^ 2) -
      (dirichletEnergy G₁ w.toSobolev + ∑' y, 1 * (w y) ^ 2) = _
    rw [dirichletEnergy_sobolevPullback]
    have hreindex : (∑' x : Fin 1 → ℤ, P₀ x * (w ((τ n).symm x)) ^ 2) =
        ∑' y : Fin 1 → ℤ, P₀ (τ n y) * (w y) ^ 2 := by
      rw [← (τ n).toEquiv.tsum_eq]
      exact tsum_congr fun y ↦ by
        change P₀ (τ n y) * (w ((τ n).symm (τ n y))) ^ 2 = _; rw [RelIso.symm_apply_apply]
    have hs1 : Summable fun y : Fin 1 → ℤ ↦ P₀ (τ n y) * (w y) ^ 2 :=
      (hw_hasSum.summable.mul_left 2).of_nonneg_of_le
        (fun y ↦ mul_nonneg (IsBoundedPositivePotential.nonneg (τ n y)) (sq_nonneg _)) fun y ↦
        mul_le_mul_of_nonneg_right (intLatticeHillPotential_le_two (τ n y)) (sq_nonneg _)
    have hs2 : Summable fun y : Fin 1 → ℤ ↦ (1 : ℝ) * (w y) ^ 2 :=
      hw_hasSum.summable.mul_left 1
    rw [hreindex, add_sub_add_left_eq_sub, ← hs1.tsum_sub hs2]
    exact tsum_congr fun y ↦ by dsimp [g]; ring
  have hg_pt (y : Fin 1 → ℤ) : Tendsto (fun n : ℕ ↦ g n y) atTop (𝓝 0) := by
    have hl1 : Tendsto (fun n : ℕ ↦ Combinatorics.Grid.intL1Norm (τ n y)) atTop atTop :=
      tendsto_atTop.mpr fun R ↦ eventually_atTop.mpr ⟨R + Combinatorics.Grid.intL1Norm y,
        fun n hn ↦ by
          have hn_eq : Combinatorics.Grid.intL1Norm (fun _ : Fin 1 ↦ (n : ℤ)) = n := by
            simp [Combinatorics.Grid.intL1Norm_def]
          have hsub : (τ n y) + (-y) = (fun _ : Fin 1 ↦ (n : ℤ)) := by
            change SimpleGraph.intLatticeTranslateIso (fun _ : Fin 1 ↦ (n : ℤ)) y + (-y) = _
            rw [SimpleGraph.intLatticeTranslateIso_apply]; abel
          have htri := (Combinatorics.Grid.intL1Norm_add_le (τ n y) (-y)).trans_eq
            (by rw [Combinatorics.Grid.intL1Norm_neg])
          rw [hsub, hn_eq] at htri; omega⟩
    have hP_lim : Tendsto (fun n : ℕ ↦ P₀ (τ n y)) atTop (𝓝 1) :=
      tendsto_intLatticeHillPotential.comp (tendsto_comap_iff.mpr hl1)
    simpa only [g, sub_self, zero_mul] using (hP_lim.sub_const 1).mul_const ((w y) ^ 2)
  suffices hzero : Tendsto (fun n : ℕ ↦ ∑' y : Fin 1 → ℤ, g n y) atTop (𝓝 0) by
    have hlim := hzero.add_const (‖w‖ ^ 2); rw [zero_add] at hlim
    exact hlim.congr fun n ↦ by dsimp only [z, τ, P₀, G₁] at hdiff_eq ⊢; linarith [hdiff_eq n]
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨S, hS⟩ := (Metric.tendsto_nhds.mp hw_hasSum (ε / 2) (half_pos hε)).exists
  rw [Real.dist_eq] at hS
  have htail_w : (∑' y : {y : Fin 1 → ℤ // y ∉ S}, (w y.1) ^ 2) < ε / 2 := by
    have hsplit := hw_hasSum.summable.sum_add_tsum_subtype_compl S
    linarith [neg_abs_le ((∑ y ∈ S, (w y) ^ 2) - ‖weightedToLp2CLM G₁ P₁ w‖ ^ 2),
      hw_hasSum.tsum_eq]
  have hfin_lim : Tendsto (fun n : ℕ ↦ ∑ y ∈ S, g n y) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum S fun y _ ↦ hg_pt y
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hfin_lim.eventually (Iio_mem_nhds (half_pos hε)))
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg (hg_nonneg n)),
    ← (hg_sum n).sum_add_tsum_subtype_compl S]
  have htail_g : (∑' y : {y : Fin 1 → ℤ // y ∉ S}, g n y.1) ≤
      ∑' y : {y : Fin 1 → ℤ // y ∉ S}, (w y.1) ^ 2 :=
    ((hg_sum n).subtype _).tsum_le_tsum (fun y ↦ hg_le n y.1) (hw_hasSum.summable.subtype _)
  linarith [hN n hn]

/-- **Potential-hill nonexistence theorem on $\mathbb{Z}^1$.** The cubic discrete nonlinear
Schrödinger equation $-\Delta u + (1 + (\|x\|_1 + 1)^{-1}) u = u^3$ on
`SimpleGraph.intLatticeGraph 1` admits **no** ground-state solution in `SobolevH1`: every element of
the Nehari manifold has energy strictly greater than the asymptotic constant-potential threshold
$c_1$, whereas translated copies of a constant-potential ground state drive the energy arbitrarily
close to $c_1$. -/
theorem not_exists_groundStateSolution_intLatticeHillPotential :
    ¬ ∃ u : SobolevH1 (SimpleGraph.intLatticeGraph 1),
      IsGroundStateSolution (SimpleGraph.intLatticeGraph 1) intLatticeHillPotential
        (fun _ s ↦ s ^ 3) u := by
  rintro ⟨u, hu_gs⟩
  let G₁ := SimpleGraph.intLatticeGraph 1; let P₀ := intLatticeHillPotential
  let P₁ : (Fin 1 → ℤ) → ℝ := fun _ ↦ 1; let fcube : (Fin 1 → ℤ) → ℝ → ℝ := fun _ s ↦ s ^ 3
  have : IsBoundedPositivePotential P₁ := IsBoundedPositivePotential.const zero_lt_one
  let c₁ : ℝ := TauCeti.nehariInfimum (schrodingerFunctional G₁ P₁ fcube)
  have hstrict : c₁ < schrodingerEnergy G₁ P₀ fcube u :=
    strict_lower_bound_intLatticeHillPotential hu_gs.mem_schrodingerNehariSet
  have hqt₁ : G₁.IsQuasiTransitiveAction (G₁ ≃g G₁) :=
    SimpleGraph.isQuasiTransitiveAction_iff.mpr
      ⟨SimpleGraph.isQuasiTransitive_iff.mp (isQuasiTransitive_intLatticeGraph 1), inferInstance⟩
  obtain ⟨w₁, hw₁_mem, _, hw₁_eq⟩ := exists_nehari_minimizer_of_isQuasiTransitiveAction G₁ hqt₁ P₁
    (fun _ _ ↦ rfl) fcube (fun _ _ _ ↦ rfl)
  obtain ⟨hw₁_ne, hw₁_neh⟩ := mem_nehariManifold_schrodingerFunctional_iff_norm_sq.mp hw₁_mem
  have hw₁_pos : 0 < ‖w₁‖ := norm_pos_iff.mpr hw₁_ne
  have hw₁_pow4 : ‖w₁‖ ^ 2 = ∑' y : Fin 1 → ℤ, (w₁ y) ^ 4 := by
    rw [hw₁_neh]; exact tsum_congr fun y ↦ by dsimp [fcube]; ring
  have hc₁_val : c₁ = (1 / 4 : ℝ) * ‖w₁‖ ^ 2 := by
    dsimp only [c₁]; rw [← hw₁_eq, schrodingerFunctional_apply, schrodingerNemytskii_eq_tsum]
    have hnem : (∑' y : Fin 1 → ℤ, primitiveF fcube y (w₁ y)) = (1 / 4 : ℝ) * ‖w₁‖ ^ 2 := by
      dsimp only [fcube]; simp_rw [primitiveF_cube_eq, tsum_mul_left, ← hw₁_pow4]
    rw [hnem]; ring
  let τ : ℕ → (G₁ ≃g G₁) := fun n ↦ SimpleGraph.intLatticeTranslateIso (fun _ : Fin 1 ↦ (n : ℤ))
  let z : ℕ → WeightedSobolevH1 G₁ P₀ := fun n ↦ ⟨sobolevPullback G₁ (τ n) w₁.toSobolev⟩
  have hz_ne (n : ℕ) : z n ≠ 0 := fun h0 ↦ hw₁_ne (toSobolev_eq_zero_iff.mp
    ((sobolevPullback G₁ (τ n)).injective
      ((congrArg WeightedSobolevH1.toSobolev h0).trans (map_zero _).symm)))
  have hz_pow4 (n : ℕ) : (∑' x : Fin 1 → ℤ, (z n x) ^ 4) = ‖w₁‖ ^ 2 := by
    rw [hw₁_pow4]; exact (τ n).symm.toEquiv.tsum_eq fun y ↦ (w₁ y) ^ 4
  let s : ℕ → ℝ := fun n ↦ ‖z n‖ / ‖w₁‖
  have hs_pos (n : ℕ) : 0 < s n := div_pos (norm_pos_iff.mpr (hz_ne n)) hw₁_pos
  have hsz_mem (n : ℕ) : (s n • z n).toSobolev ∈ schrodingerNehariSet G₁ P₀ fcube := by
    rw [← mem_nehariManifold_schrodingerFunctional_iff,
      mem_nehariManifold_schrodingerFunctional_iff_norm_sq]
    refine ⟨smul_ne_zero (hs_pos n).ne' (hz_ne n), ?_⟩
    have hlhs : ‖s n • z n‖ ^ 2 = ‖z n‖ ^ 4 / ‖w₁‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hs_pos n)]; dsimp [s]; field_simp [hw₁_pos.ne']
    have hrhs : (∑' x : Fin 1 → ℤ, fcube x ((s n • z n) x) * (s n • z n) x) =
        ‖z n‖ ^ 4 / ‖w₁‖ ^ 2 := by
      have hpt (x : Fin 1 → ℤ) : fcube x ((s n • z n) x) * (s n • z n) x =
          (s n) ^ 4 * (z n x) ^ 4 := by change (s n * z n x) ^ 3 * (s n * z n x) = _; ring
      rw [tsum_congr hpt, tsum_mul_left, hz_pow4 n]; dsimp [s]; field_simp [hw₁_pos.ne']
    exact hlhs.trans hrhs.symm
  have hsz_energy (n : ℕ) : schrodingerEnergy G₁ P₀ fcube (s n • z n).toSobolev =
      (1 / 4 : ℝ) * ‖z n‖ ^ 4 / ‖w₁‖ ^ 2 := by
    rw [← schrodingerFunctional_eq_schrodingerEnergy, schrodingerFunctional_apply,
      schrodingerNemytskii_eq_tsum, norm_smul, Real.norm_eq_abs, abs_of_pos (hs_pos n)]
    have hnem : (∑' x : Fin 1 → ℤ, primitiveF fcube x ((s n • z n) x)) =
        (1 / 4 : ℝ) * (s n) ^ 4 * ‖w₁‖ ^ 2 := by
      have hpt (x : Fin 1 → ℤ) : primitiveF fcube x ((s n • z n) x) =
          (1 / 4 : ℝ) * (s n) ^ 4 * (z n x) ^ 4 := by
        rw [primitiveF_cube_eq]; change (1 / 4 : ℝ) * (s n * z n x) ^ 4 = _; ring
      rw [tsum_congr hpt, tsum_mul_left, hz_pow4 n]
    rw [hnem]; dsimp [s]; field_simp [hw₁_pos.ne']; ring
  have hle_seq (n : ℕ) : schrodingerEnergy G₁ P₀ fcube u ≤
      (1 / 4 : ℝ) * ‖z n‖ ^ 4 / ‖w₁‖ ^ 2 :=
    (hu_gs.2.2.2 (s n • z n).toSobolev (hsz_mem n)).trans_eq (hsz_energy n)
  have hpow4 : Tendsto (fun n : ℕ ↦ ‖z n‖ ^ 4) atTop (𝓝 (‖w₁‖ ^ 4)) := by
    simpa only [← pow_mul] using (tendsto_pullback_hill_norm_sq w₁).pow 2
  have htarget : (1 / 4 : ℝ) * ‖w₁‖ ^ 4 / ‖w₁‖ ^ 2 = c₁ := by rw [hc₁_val]; field_simp [hw₁_pos.ne']
  have hlim_energy : Tendsto (fun n : ℕ ↦ (1 / 4 : ℝ) * ‖z n‖ ^ 4 / ‖w₁‖ ^ 2) atTop (𝓝 c₁) :=
    htarget ▸ (hpow4.const_mul (1 / 4 : ℝ)).div_const (‖w₁‖ ^ 2)
  exact hstrict.not_ge (ge_of_tendsto' hlim_energy hle_seq)

/-- Sharpness of the positive-period hypothesis `0 < T` in
`exists_groundStateSolution_intLattice_periodic`: at `T = 0` on `SimpleGraph.intLatticeGraph 1`,
there exist a $0$-periodic bounded positive potential `P` and a $0$-periodic superquadratic Nehari
nonlinearity `f` admitting no ground-state solution. -/
theorem exists_zero_periodic_without_groundStateSolution :
    ∃ (P : (Fin 1 → ℤ) → ℝ) (f : (Fin 1 → ℤ) → ℝ → ℝ),
      Combinatorics.Grid.IsLatticePeriodic 0 P ∧
        (∀ x : Fin 1 → ℤ, 0 < P x) ∧
        IsBoundedPositivePotential P ∧
        IsNehariNonlinearity f ∧
        (∀ t : ℝ, Combinatorics.Grid.IsLatticePeriodic 0 (fun x ↦ f x t)) ∧
        ¬ ∃ u : SobolevH1 (SimpleGraph.intLatticeGraph 1),
          IsGroundStateSolution (SimpleGraph.intLatticeGraph 1) P f u :=
  ⟨intLatticeHillPotential, fun _ ↦ fun s : ℝ ↦ s ^ 3,
    isLatticePeriodic_zero_intLatticeHillPotential,
    fun x ↦ zero_lt_one.trans (one_lt_intLatticeHillPotential x), inferInstance,
    instIsNehariNonlinearityConst (g := fun s : ℝ ↦ s ^ 3),
    fun _ ↦ Combinatorics.Grid.isLatticePeriodic_zero _,
    not_exists_groundStateSolution_intLatticeHillPotential⟩

end PotentialHillSharpness

/-! ### 5. Intended-Domain Joint-Hypothesis Witnesses -/
section WeightedCubicHelper
/-- Any vertex-dependent cubic nonlinearity `fun x s ↦ w x * s ^ 3` with uniformly positive and
bounded weight `0 < c₁ ≤ w x ≤ c₂` satisfies `IsNehariNonlinearity`. -/
theorem isNehariNonlinearity_mul_cube {V : Type*} {w : V → ℝ} {c₁ c₂ : ℝ} (hc₁ : 0 < c₁)
    (hlow : ∀ x : V, c₁ ≤ w x) (hhigh : ∀ x : V, w x ≤ c₂) :
    IsNehariNonlinearity (fun x s ↦ w x * s ^ 3) where
  continuous_snd _ := continuous_const.mul (continuous_id.pow 3)
  exists_growth := by
    let a : ℝ := max c₂ 1
    have ha : 0 < a := lt_of_lt_of_le zero_lt_one (le_max_right c₂ 1)
    refine ⟨a, ha, 4, by norm_num, fun x u ↦ ?_⟩
    have hpow : |u| ^ ((4 : ℝ) - 1) = |u| ^ 3 := by
      rw [show (4 : ℝ) - 1 = (3 : ℕ) by norm_num, Real.rpow_natCast]
    rw [abs_mul, abs_of_pos (hc₁.trans_le (hlow x)), abs_pow, hpow]
    exact (mul_le_mul_of_nonneg_right ((hhigh x).trans (le_max_left c₂ 1)) (by positivity)).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (abs_nonneg u)) ha.le)
  littleO_zero ε hε := by
    let a : ℝ := max c₂ 1
    have ha : 0 < a := lt_of_lt_of_le zero_lt_one (le_max_right c₂ 1)
    refine ⟨Real.sqrt (ε / a), Real.sqrt_pos.mpr (div_pos hε ha), fun x u hu ↦ ?_⟩
    have hu_sq : u ^ 2 ≤ ε / a := by
      simpa only [sq_abs, Real.sq_sqrt (div_pos hε ha).le] using
        pow_le_pow_left₀ (abs_nonneg u) hu 2
    rw [abs_mul, abs_of_pos (hc₁.trans_le (hlow x)), abs_pow]
    calc w x * |u| ^ 3 = w x * u ^ 2 * |u| := by rw [← sq_abs]; ring
      _ ≤ a * (ε / a) * |u| := mul_le_mul_of_nonneg_right
          (mul_le_mul ((hhigh x).trans (le_max_left c₂ 1)) hu_sq (sq_nonneg u) ha.le) (abs_nonneg u)
      _ = ε * |u| := by field_simp [ha.ne']
  strictMonoOn_neg x a ha b hb hab := by
    dsimp only
    have ha_neg : a < 0 := mem_Iio.mp ha; have hb_neg : b < 0 := mem_Iio.mp hb
    have hrew (t : ℝ) (ht : t < 0) : w x * t ^ 3 / |t| = -(w x * t ^ 2) := by
      rw [abs_of_neg ht]; field_simp [ht.ne]
    rw [hrew a ha_neg, hrew b hb_neg, neg_lt_neg_iff]
    have hsq_lt : b ^ 2 < a ^ 2 := by
      rw [← sq_abs b, ← sq_abs a]
      exact pow_lt_pow_left₀ (by rw [abs_of_neg ha_neg, abs_of_neg hb_neg]; linarith)
        (abs_nonneg b) two_ne_zero
    exact mul_lt_mul_of_pos_left hsq_lt (hc₁.trans_le (hlow x))
  strictMonoOn_pos x a ha b hb hab := by
    dsimp only
    have ha_pos : 0 < a := mem_Ioi.mp ha; have hb_pos : 0 < b := mem_Ioi.mp hb
    have hrew (t : ℝ) (ht : 0 < t) : w x * t ^ 3 / |t| = w x * t ^ 2 := by
      rw [abs_of_pos ht]; field_simp [ht.ne']
    rw [hrew a ha_pos, hrew b hb_pos]
    exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hab ha_pos.le two_ne_zero)
      (hc₁.trans_le (hlow x))
  superquadratic M := by
    let R : ℝ := Real.sqrt (4 * max M 0 / c₁) + 1
    have hR : 0 < R := by positivity
    refine ⟨R, hR, fun x u hu ↦ ?_⟩
    have hu_pos : 0 < |u| := hR.trans_le hu
    have hu_sq_ge : 4 * max M 0 / c₁ ≤ u ^ 2 := by
      have hlt : Real.sqrt (4 * max M 0 / c₁) ≤ |u| := by dsimp [R] at hu; linarith
      have hpow := pow_le_pow_left₀ (Real.sqrt_nonneg _) hlt 2
      rwa [Real.sq_sqrt (by positivity), sq_abs] at hpow
    have hprim : primitiveF (fun y s ↦ w y * s ^ 3) x u = w x * ((1 / 4 : ℝ) * u ^ 4) := by
      have hcube := primitiveF_cube_eq (V := Unit) () u; rw [primitiveF_def] at hcube ⊢
      have hsmul : (fun s : ℝ ↦ w x * s ^ 3) = fun s ↦ w x • (fun t : ℝ ↦ t ^ 3) s := rfl
      rw [hsmul, intervalIntegral.integral_smul, smul_eq_mul, hcube]
    rw [hprim]
    calc M ≤ max M 0 := le_max_left M 0
      _ = (c₁ / 4) * (4 * max M 0 / c₁) := by field_simp [hc₁.ne']
      _ ≤ (w x / 4) * u ^ 2 := mul_le_mul (by linarith [hlow x]) hu_sq_ge (by positivity)
          (by linarith [hc₁.trans_le (hlow x)])
      _ = w x * ((1 / 4 : ℝ) * u ^ 4) / u ^ 2 := by field_simp [abs_pos.mp hu_pos]

end WeightedCubicHelper
section PeriodicCheckerWitness
/-- Non-constant $2$-periodic checkerboard potential $x \mapsto 1 + (x_0 \bmod 2)$ on
$\mathbb{Z}^2$. -/
def periodicCheckerPotential (x : Fin 2 → ℤ) : ℝ := 1 + ((x 0 % 2 : ℤ) : ℝ)
theorem periodicCheckerPotential_def :
    periodicCheckerPotential = fun x : Fin 2 → ℤ ↦ 1 + ((x 0 % 2 : ℤ) : ℝ) := rfl
@[simp, grind =] theorem periodicCheckerPotential_apply (x : Fin 2 → ℤ) :
    periodicCheckerPotential x = 1 + ((x 0 % 2 : ℤ) : ℝ) := rfl
/-- Non-constant $2$-periodic cubic nonlinearity $(x, s) \mapsto (1 + (x_0 \bmod 2)) s^3$ on
$\mathbb{Z}^2$. -/
def periodicCheckerCubic (x : Fin 2 → ℤ) (s : ℝ) : ℝ := (1 + ((x 0 % 2 : ℤ) : ℝ)) * s ^ 3
theorem periodicCheckerCubic_def :
    periodicCheckerCubic = fun (x : Fin 2 → ℤ) (s : ℝ) ↦ (1 + ((x 0 % 2 : ℤ) : ℝ)) * s ^ 3 := rfl
@[simp, grind =] theorem periodicCheckerCubic_apply (x : Fin 2 → ℤ) (s : ℝ) :
    periodicCheckerCubic x s = (1 + ((x 0 % 2 : ℤ) : ℝ)) * s ^ 3 := rfl
/-- Uniform lower bound `1 ≤ periodicCheckerPotential x` on $\mathbb{Z}^2$. -/
theorem one_le_periodicCheckerPotential (x : Fin 2 → ℤ) : 1 ≤ periodicCheckerPotential x := by
  rw [periodicCheckerPotential_apply]
  have h0 : (0 : ℝ) ≤ ((x 0 % 2 : ℤ) : ℝ) := by exact_mod_cast Int.emod_nonneg (x 0) (by decide)
  linarith
/-- Uniform upper bound `periodicCheckerPotential x ≤ 2` on $\mathbb{Z}^2$. -/
theorem periodicCheckerPotential_le_two (x : Fin 2 → ℤ) : periodicCheckerPotential x ≤ 2 := by
  rw [periodicCheckerPotential_apply]
  have hlt : x 0 % 2 < 2 := Int.emod_lt_of_pos (x 0) (by decide)
  have hle : ((x 0 % 2 : ℤ) : ℝ) ≤ 1 := by exact_mod_cast (by omega : x 0 % 2 ≤ 1)
  linarith
/-- Pointwise strict positivity of `periodicCheckerPotential`. -/
theorem periodicCheckerPotential_pos (x : Fin 2 → ℤ) : 0 < periodicCheckerPotential x :=
  zero_lt_one.trans_le (one_le_periodicCheckerPotential x)
/-- `periodicCheckerPotential` is $2$-periodic on $\mathbb{Z}^2$. -/
theorem isLatticePeriodic_two_periodicCheckerPotential :
    Combinatorics.Grid.IsLatticePeriodic 2 periodicCheckerPotential :=
  (Combinatorics.Grid.IsLatticePeriodic.const 2 (1 : ℝ)).add
    Combinatorics.Grid.isLatticePeriodic_two_mod_zero
/-- `periodicCheckerPotential` is genuinely $2$-periodic (not $1$-periodic, hence non-constant). -/
theorem not_isLatticePeriodic_one_periodicCheckerPotential :
    ¬ Combinatorics.Grid.IsLatticePeriodic 1 periodicCheckerPotential := fun hper ↦ by
  have h0 := hper 0 0; simp [Combinatorics.Grid.intAxisPoint_apply] at h0
/-- For every `s : ℝ`, `x ↦ periodicCheckerCubic x s` is $2$-periodic on $\mathbb{Z}^2$. -/
theorem isLatticePeriodic_two_periodicCheckerCubic (s : ℝ) :
    Combinatorics.Grid.IsLatticePeriodic 2 (fun x ↦ periodicCheckerCubic x s) :=
  isLatticePeriodic_two_periodicCheckerPotential.mul
    (Combinatorics.Grid.IsLatticePeriodic.const 2 (s ^ 3))
/-- At `s = 1`, `x ↦ periodicCheckerCubic x 1` is not $1$-periodic on $\mathbb{Z}^2$. -/
theorem not_isLatticePeriodic_one_periodicCheckerCubic :
    ¬ Combinatorics.Grid.IsLatticePeriodic 1 (fun x ↦ periodicCheckerCubic x 1) := fun hper ↦
  not_isLatticePeriodic_one_periodicCheckerPotential
    (by simpa [periodicCheckerCubic_apply, periodicCheckerPotential_def] using hper)
/-- `periodicCheckerPotential` satisfies `IsBoundedPositivePotential`. -/
instance instIsBoundedPositivePotentialPeriodicCheckerPotential :
    IsBoundedPositivePotential periodicCheckerPotential where
  exists_lower := ⟨1, zero_lt_one, one_le_periodicCheckerPotential⟩
  exists_upper := ⟨2, zero_lt_two, periodicCheckerPotential_le_two⟩
/-- `periodicCheckerCubic` satisfies `IsNehariNonlinearity`. -/
instance instIsNehariNonlinearityPeriodicCheckerCubic :
    IsNehariNonlinearity periodicCheckerCubic :=
  isNehariNonlinearity_mul_cube zero_lt_one one_le_periodicCheckerPotential
    periodicCheckerPotential_le_two
/-- Non-constant $2$-periodic ground-state witness on `SimpleGraph.intLatticeGraph 2`. -/
theorem exists_groundStateSolution_periodicChecker :
    ∃ u : SobolevH1 (SimpleGraph.intLatticeGraph 2),
      IsGroundStateSolution (SimpleGraph.intLatticeGraph 2) periodicCheckerPotential
        periodicCheckerCubic u :=
  exists_groundStateSolution_intLattice_periodic (by decide : 0 < 2)
    isLatticePeriodic_two_periodicCheckerPotential periodicCheckerPotential_pos
    isLatticePeriodic_two_periodicCheckerCubic

end PeriodicCheckerWitness
section CombQuasiTransitiveWitness
/-- Two-valued potential on `biInfiniteCombGraph` taking value $1$ on degree-$3$ spine vertices
`(n, false)` and value $2$ on degree-$1$ pendant teeth `(n, true)`. -/
def combTwoValuedPotential (p : ℤ × Bool) : ℝ := if p.2 then 2 else 1
theorem combTwoValuedPotential_def :
    combTwoValuedPotential = fun p : ℤ × Bool ↦ if p.2 then 2 else 1 := rfl
@[simp, grind =] theorem combTwoValuedPotential_apply (p : ℤ × Bool) :
    combTwoValuedPotential p = if p.2 then 2 else 1 := rfl
/-- Non-constant cubic nonlinearity on `biInfiniteCombGraph` taking weight $1$ on spine vertices and
weight $2$ on pendant teeth. -/
def combCubicNonlinearity (p : ℤ × Bool) (s : ℝ) : ℝ := (if p.2 then 2 else 1) * s ^ 3
theorem combCubicNonlinearity_def :
    combCubicNonlinearity = fun (p : ℤ × Bool) (s : ℝ) ↦ (if p.2 then 2 else 1) * s ^ 3 := rfl
@[simp, grind =] theorem combCubicNonlinearity_apply (p : ℤ × Bool) (s : ℝ) :
    combCubicNonlinearity p s = (if p.2 then 2 else 1) * s ^ 3 := rfl
/-- Every graph automorphism of `biInfiniteCombGraph` preserves the `Bool` component separating
degree-$3$ spine vertices from degree-$1$ tooth vertices. -/
@[simp, grind =]
theorem snd_biInfiniteCombGraph_aut (φ : biInfiniteCombGraph ≃g biInfiniteCombGraph)
    (p : ℤ × Bool) : (φ p).2 = p.2 := by
  have hdeg := φ.degree_eq p
  generalize hq : φ p = q at hdeg ⊢
  rcases p with ⟨n, _ | _⟩ <;> rcases q with ⟨m, _ | _⟩
  · rfl
  · rw [degree_biInfiniteCombGraph_true, degree_biInfiniteCombGraph_false] at hdeg; omega
  · rw [degree_biInfiniteCombGraph_false, degree_biInfiniteCombGraph_true] at hdeg; omega
  · rfl
/-- Uniform lower bound `1 ≤ combTwoValuedPotential p` on `ℤ × Bool`. -/
theorem one_le_combTwoValuedPotential (p : ℤ × Bool) : 1 ≤ combTwoValuedPotential p := by
  rw [combTwoValuedPotential_apply]; split_ifs <;> norm_num
/-- Uniform upper bound `combTwoValuedPotential p ≤ 2` on `ℤ × Bool`. -/
theorem combTwoValuedPotential_le_two (p : ℤ × Bool) : combTwoValuedPotential p ≤ 2 := by
  rw [combTwoValuedPotential_apply]; split_ifs <;> norm_num
/-- Pointwise strict positivity of `combTwoValuedPotential`. -/
theorem combTwoValuedPotential_pos (p : ℤ × Bool) : 0 < combTwoValuedPotential p :=
  zero_lt_one.trans_le (one_le_combTwoValuedPotential p)
/-- Non-constancy of `combTwoValuedPotential` across the two orbits of `biInfiniteCombGraph`. -/
theorem combTwoValuedPotential_ne :
    combTwoValuedPotential (0, false) ≠ combTwoValuedPotential (0, true) := by simp
/-- Full `(biInfiniteCombGraph ≃g biInfiniteCombGraph)`-invariance of `combTwoValuedPotential`. -/
theorem combTwoValuedPotential_aut_eq (φ : biInfiniteCombGraph ≃g biInfiniteCombGraph)
    (p : ℤ × Bool) : combTwoValuedPotential (φ p) = combTwoValuedPotential p := by
  rw [combTwoValuedPotential_apply, combTwoValuedPotential_apply, snd_biInfiniteCombGraph_aut]
/-- Full `(biInfiniteCombGraph ≃g biInfiniteCombGraph)`-invariance of `combCubicNonlinearity`. -/
theorem combCubicNonlinearity_aut_eq (φ : biInfiniteCombGraph ≃g biInfiniteCombGraph)
    (p : ℤ × Bool) (s : ℝ) : combCubicNonlinearity (φ p) s = combCubicNonlinearity p s := by
  rw [combCubicNonlinearity_apply, combCubicNonlinearity_apply, snd_biInfiniteCombGraph_aut]
/-- `combTwoValuedPotential` satisfies `IsBoundedPositivePotential`. -/
instance instIsBoundedPositivePotentialCombTwoValuedPotential :
    IsBoundedPositivePotential combTwoValuedPotential where
  exists_lower := ⟨1, zero_lt_one, one_le_combTwoValuedPotential⟩
  exists_upper := ⟨2, zero_lt_two, combTwoValuedPotential_le_two⟩
/-- `combCubicNonlinearity` satisfies `IsNehariNonlinearity`. -/
instance instIsNehariNonlinearityCombCubicNonlinearity :
    IsNehariNonlinearity combCubicNonlinearity :=
  isNehariNonlinearity_mul_cube zero_lt_one one_le_combTwoValuedPotential
    combTwoValuedPotential_le_two
/-- Ground-state existence on the infinite, connected, quasi-transitive, non-vertex-transitive graph
`biInfiniteCombGraph` with non-constant automorphism-invariant potential and nonlinearity. -/
theorem exists_groundStateSolution_biInfiniteCombGraph :
    Infinite (ℤ × Bool) ∧
      biInfiniteCombGraph.Connected ∧
      biInfiniteCombGraph.IsQuasiTransitive ∧
      ¬ biInfiniteCombGraph.IsVertexTransitive ∧
      ∃ u : SobolevH1 biInfiniteCombGraph,
        IsGroundStateSolution biInfiniteCombGraph combTwoValuedPotential combCubicNonlinearity u :=
  ⟨inferInstance, connected_biInfiniteCombGraph, isQuasiTransitive_biInfiniteCombGraph,
    not_isVertexTransitive_biInfiniteCombGraph,
    exists_groundStateSolution_of_isQuasiTransitive biInfiniteCombGraph
      isQuasiTransitive_biInfiniteCombGraph combTwoValuedPotential_pos combTwoValuedPotential_aut_eq
      combCubicNonlinearity_aut_eq⟩

end CombQuasiTransitiveWitness

end
end Papers.arxiv_2108_00711
