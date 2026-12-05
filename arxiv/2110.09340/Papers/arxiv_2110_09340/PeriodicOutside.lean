module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Van Tu Le, "Fixed points of Koch's maps",
   arXiv:2110.09340 (v1), https://arxiv.org/abs/2110.09340, DOI: https://doi.org/10.1090/ecgd/370.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_09340.OutsidePostcritical

/-!
# Repelling Periodic Orbits Outside the Post-Critical Set (Theorem 1)

This module formalizes Theorem 1 (`\label{thm:origin}`, Koch 2013, Corollary 7.2) in
Van Tu Le, *Fixed points of Koch's maps* (`arXiv:2110.09340v1`), under standard Lean axioms:

If $\mathbf{x} \in \mathbb{C}^{k+m-1} \setminus PC(G_{k,m})$ is a periodic point of $G_{k,m}$ of
period $p \ge 1$ and $\mu \in \mathbb{C}$ is an eigenvalue of $D_{\mathbf{x}}(G_{k,m}^{\circ p})$,
then $1 < \|\mu\|$.

The proof conjugates $G_{k,m}$ to $F_{k,m}$, observes that the entire periodic orbit stays outside
$PC(F_{k,m})$ and $C(F_{k,m})$, intertwines the inverse transpose chain
$L_{*, \mathbf{z}} \circ \dots \circ L_{*, F_{k,m}^{\circ (p-1)}(\mathbf{z})}$ with the
quadratic-differential pushforward composition $P_*^{(p)}$, and telescopes the strict area-norm
contraction `quadDiffNormOn_pushforward_step_lt` over a single common disk $B(0, R)$ containing all
poles along the cycle.
-/

public section

namespace Papers.arxiv_2110_09340

open MeasureTheory Set Function

/-! ### Orbit invariance outside the post-critical set and derivative chains -/

section PeriodicOutside

private lemma differentiable_iterate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E → E} (hf : Differentiable ℂ f) (p : ℕ) : Differentiable ℂ (f^[p]) := by
  induction p with
  | zero => exact differentiable_id
  | succ p ih =>
    have heq : f^[p + 1] = f ∘ f^[p] := funext fun x ↦ iterate_succ_apply' f p x
    rw [heq]
    exact hf.comp ih

private lemma hasEigenvalue_linearEquiv_iff_symm {V : Type*} [AddCommGroup V] [Module ℂ V]
    (e : V ≃ₗ[ℂ] V) (μ : ℂ) :
    Module.End.HasEigenvalue (e : V →ₗ[ℂ] V) μ ↔
      μ ≠ 0 ∧ Module.End.HasEigenvalue (e.symm : V →ₗ[ℂ] V) μ⁻¹ := by
  have hfwd : ∀ (f : V ≃ₗ[ℂ] V) (c : ℂ),
      Module.End.HasEigenvalue (f : V →ₗ[ℂ] V) c →
        c ≠ 0 ∧ Module.End.HasEigenvalue (f.symm : V →ₗ[ℂ] V) c⁻¹ := by
    intro f c hc
    rcases hc.exists_hasEigenvector with ⟨v, hv_mem, hv0⟩
    rw [Module.End.mem_eigenspace_iff] at hv_mem
    have hfv0 : f v ≠ 0 := by rwa [ne_eq, map_eq_zero_iff f f.injective]
    have hc0 : c ≠ 0 := by
      intro h0
      rw [h0, zero_smul] at hv_mem
      exact hfv0 hv_mem
    refine ⟨hc0, Module.End.hasEigenvalue_of_hasEigenvector ⟨?_, hv0⟩⟩
    rw [Module.End.mem_eigenspace_iff]
    apply f.injective
    rw [LinearEquiv.coe_coe, f.apply_symm_apply, map_smul]
    change v = c⁻¹ • (f : V →ₗ[ℂ] V) v
    rw [hv_mem, smul_smul, inv_mul_cancel₀ hc0, one_smul]
  refine ⟨hfwd e μ, fun ⟨_, hsymm⟩ ↦ ?_⟩
  simpa [inv_inv] using (hfwd e.symm μ⁻¹ hsymm).2

/-- A periodic point outside $PC(f)$ stays outside $PC(f)$ along its entire forward orbit. -/
theorem notMem_postCriticalSet_iterate_of_isPeriodicPt {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] {f : E → E} {p : ℕ} (hp : 1 ≤ p) {z : E}
    (hz : IsPeriodicPt f p z) (hnpc : z ∉ postCriticalSet f) (s : ℕ) :
    f^[s] z ∉ postCriticalSet f := by
  intro hs
  apply hnpc
  have hle : s ≤ (s + 1) * p := by nlinarith
  have hit : f^[(s + 1) * p - s] (f^[s] z) ∈ postCriticalSet f :=
    ((mapsTo_postCriticalSet f).iterate ((s + 1) * p - s)) hs
  have heq : f^[(s + 1) * p - s] (f^[s] z) = z := by
    rw [← iterate_add_apply, Nat.sub_add_cancel hle, (hz.const_mul (s + 1)).eq]
  rwa [heq] at hit

/-- A periodic point outside $PC(f)$ never hits $C(f)$ along its forward orbit. -/
theorem notMem_criticalSet_iterate_of_isPeriodicPt {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] {f : E → E} {p : ℕ} (hp : 1 ≤ p) {z : E}
    (hz : IsPeriodicPt f p z) (hnpc : z ∉ postCriticalSet f) (s : ℕ) :
    f^[s] z ∉ criticalSet f := fun hcrit ↦
  notMem_postCriticalSet_iterate_of_isPeriodicPt hp hz hnpc (s + 1)
    (criticalValueSet_subset_postCriticalSet f
      (mem_criticalValueSet_iff.mpr ⟨f^[s] z, hcrit, (iterate_succ_apply' f s z).symm⟩))

private noncomputable def orbitDerivLinear (d : ℕ) (β : ℂ) (hd : 2 ≤ d) (hβd : β ^ d = 1)
    (hβ1 : β ≠ 1) (k : ℕ) (m : ℕ+) (z : ↥(moduliSubspace β k m)) :
    ℕ → Module.End ℂ ↥(moduliSubspace β k m)
  | 0 => 1
  | n + 1 =>
    moduliDerivLinear d β hd hβd hβ1 k m ((moduliMap d β hd hβd hβ1 k m)^[n] z) ∘ₗ
      orbitDerivLinear d β hd hβd hβ1 k m z n

private lemma fderiv_iterate_moduliMap_eq (d : ℕ) (β : ℂ) (hd : 2 ≤ d) (hβd : β ^ d = 1)
    (hβ1 : β ≠ 1) (k : ℕ) (m : ℕ+) (z : ↥(moduliSubspace β k m)) (n : ℕ) :
    (fderiv ℂ ((moduliMap d β hd hβd hβ1 k m)^[n]) z).toLinearMap =
      orbitDerivLinear d β hd hβd hβ1 k m z n := by
  let f := moduliMap d β hd hβd hβ1 k m
  induction n with
  | zero =>
    change (fderiv ℂ (fun x ↦ x) z).toLinearMap = 1
    rw [fderiv_fun_id]
    rfl
  | succ n ih =>
    have hcomp : f^[n + 1] = f ∘ f^[n] := funext fun x ↦ iterate_succ_apply' f n x
    rw [orbitDerivLinear, ← ih, hcomp]
    have hf1 : DifferentiableAt ℂ f (f^[n] z) := differentiable_moduliMap d β hd hβd hβ1 k m _
    have hf2 : DifferentiableAt ℂ (f^[n]) z :=
      differentiable_iterate (differentiable_moduliMap d β hd hβd hβ1 k m) n z
    rw [fderiv_comp z hf1 hf2]
    dsimp only [f]
    exact LinearMap.ext fun v ↦ by simp [moduliDerivLinear_apply]

private noncomputable def quadDiffPushforwardRev (d : ℕ) (β : ℂ) (hd : 2 ≤ d) (hβd : β ^ d = 1)
    (hβ1 : β ≠ 1) (k : ℕ) (m : ℕ+) (z : ↥(moduliSubspace β k m)) :
    ℕ → Module.End ℂ (Fin (k + (m : ℕ)) → ℂ)
  | 0 => 1
  | n + 1 =>
    quadDiffPushforwardLinear d β k m
        (((moduliMap d β hd hβd hβ1 k m)^[n] z : ↥(moduliSubspace β k m)) : ℕ+ → ℂ) ∘ₗ
      quadDiffPushforwardRev d β hd hβd hβ1 k m z n

private noncomputable def orbitDualInvRev (d : ℕ) (β : ℂ) (hd : 2 ≤ d) (hβd : β ^ d = 1)
    (hβ1 : β ≠ 1) (k : ℕ) (m : ℕ+) (z : ↥(moduliSubspace β k m)) :
    ℕ → Module.End ℂ (Module.Dual ℂ ↥(moduliSubspace β k m))
  | 0 => 1
  | n + 1 =>
    moduliDualInvLinear d β hd hβd k m ((moduliMap d β hd hβd hβ1 k m)^[n] z) ∘ₗ
      orbitDualInvRev d β hd hβd hβ1 k m z n

private lemma quadDiffToDualLinear_comp_quadDiffPushforwardRev
    (d : ℕ) (β : ℂ) (hd : 2 ≤ d) (hβd : β ^ d = 1) (hβ1 : β ≠ 1)
    (k : ℕ) (m : ℕ+) (z : ↥(moduliSubspace β k m)) (n : ℕ) :
    quadDiffToDualLinear β k m ∘ₗ quadDiffPushforwardRev d β hd hβd hβ1 k m z n =
      orbitDualInvRev d β hd hβd hβ1 k m z n ∘ₗ quadDiffToDualLinear β k m := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [quadDiffPushforwardRev, orbitDualInvRev, ← LinearMap.comp_assoc,
      quadDiffToDualLinear_comp_quadDiffPushforwardLinear, LinearMap.comp_assoc, ih,
      ← LinearMap.comp_assoc]

private lemma orbitDerivLinear_dualMap_comp_orbitDualInvRev
    (d : ℕ) (β : ℂ) (hd : 2 ≤ d) (hβd : β ^ d = 1) (hβ1 : β ≠ 1)
    (k : ℕ) (m : ℕ+) {z : ↥(moduliSubspace β k m)}
    (hncrit : ∀ s : ℕ, (moduliMap d β hd hβd hβ1 k m)^[s] z ∉
      criticalSet (moduliMap d β hd hβd hβ1 k m)) (n : ℕ) :
    (orbitDerivLinear d β hd hβd hβ1 k m z n).dualMap ∘ₗ
        orbitDualInvRev d β hd hβd hβ1 k m z n = 1 := by
  induction n with
  | zero =>
    change (1 : Module.End ℂ _).dualMap ∘ₗ 1 = 1
    ext φ v; rfl
  | succ n ih =>
    rw [orbitDerivLinear, ← LinearMap.dualMap_comp_dualMap, orbitDualInvRev,
      LinearMap.comp_assoc]
    conv_lhs =>
      arg 2
      rw [← LinearMap.comp_assoc,
        moduliDerivLinear_dualMap_comp_moduliDualInvLinear_of_notMem_criticalSet
          d β hd hβd hβ1 k m (hncrit n),
        LinearMap.id_comp]
    exact ih

private lemma orbitDualInvRev_comp_orbitDerivLinear_dualMap
    (d : ℕ) (β : ℂ) (hd : 2 ≤ d) (hβd : β ^ d = 1) (hβ1 : β ≠ 1)
    (k : ℕ) (m : ℕ+) {z : ↥(moduliSubspace β k m)}
    (hncrit : ∀ s : ℕ, (moduliMap d β hd hβd hβ1 k m)^[s] z ∉
      criticalSet (moduliMap d β hd hβd hβ1 k m)) (n : ℕ) :
    orbitDualInvRev d β hd hβd hβ1 k m z n ∘ₗ
        (orbitDerivLinear d β hd hβd hβ1 k m z n).dualMap = 1 := by
  induction n with
  | zero =>
    change 1 ∘ₗ (1 : Module.End ℂ _).dualMap = 1
    ext φ v; rfl
  | succ n ih =>
    rw [orbitDerivLinear, ← LinearMap.dualMap_comp_dualMap, orbitDualInvRev,
      LinearMap.comp_assoc]
    conv_lhs =>
      arg 2
      rw [← LinearMap.comp_assoc, ih, show (1 : Module.End ℂ _) = LinearMap.id from rfl,
        LinearMap.id_comp]
    exact moduliDualInvLinear_comp_moduliDerivLinear_dualMap_of_notMem_criticalSet
      d β hd hβd hβ1 k m (hncrit n)

private lemma hasEigenvalue_quadDiffPushforwardRev_of_hasOrbitEigenvalue
    (d : ℕ) (β : ℂ) (hd : 2 ≤ d) (hβd : β ^ d = 1) (hβ1 : β ≠ 1)
    (k : ℕ) (m : ℕ+) {p : ℕ} (hp : 1 ≤ p) {z : ↥(moduliSubspace β k m)}
    (hz : IsPeriodicPt (moduliMap d β hd hβd hβ1 k m) p z)
    (hnpc : z ∉ postCriticalSet (moduliMap d β hd hβd hβ1 k m)) {μ : ℂ}
    (hμ : HasOrbitEigenvalue (moduliMap d β hd hβd hβ1 k m) p z μ) :
    μ ≠ 0 ∧ Module.End.HasEigenvalue (quadDiffPushforwardRev d β hd hβd hβ1 k m z p) μ⁻¹ := by
  have hβ0 : β ≠ 0 := rootOfUnity_ne_zero (by omega) hβd
  have hncrit : ∀ s : ℕ, (moduliMap d β hd hβd hβ1 k m)^[s] z ∉
      criticalSet (moduliMap d β hd hβd hβ1 k m) :=
    notMem_criticalSet_iterate_of_isPeriodicPt hp hz hnpc
  have heig : Module.End.HasEigenvalue
      ((orbitDerivLinear d β hd hβd hβ1 k m z p).dualMap) μ := by
    rw [Module.End.hasEigenvalue_dualMap_iff, ← fderiv_iterate_moduliMap_eq]
    exact (hasOrbitEigenvalue_iff.mp hμ).2.2
  let e : Module.Dual ℂ ↥(moduliSubspace β k m) ≃ₗ[ℂ]
      Module.Dual ℂ ↥(moduliSubspace β k m) :=
    LinearEquiv.ofLinearMap
      (orbitDerivLinear d β hd hβd hβ1 k m z p).dualMap
      (orbitDualInvRev d β hd hβd hβ1 k m z p)
      (orbitDerivLinear_dualMap_comp_orbitDualInvRev d β hd hβd hβ1 k m hncrit p)
      (orbitDualInvRev_comp_orbitDerivLinear_dualMap d β hd hβd hβ1 k m hncrit p)
  obtain ⟨hμ0, hinv⟩ := (hasEigenvalue_linearEquiv_iff_symm e μ).mp heig
  refine ⟨hμ0, ?_⟩
  let π := quadDiffToDualLinear β k m
  have hπ_inj : Function.Injective π.dualMap := by
    intro φ₁ φ₂ heq
    ext y
    obtain ⟨x, rfl⟩ := quadDiffToDualLinear_surjective hβ0 k m y
    exact DFunLike.congr_fun heq x
  change Module.End.HasEigenvalue (orbitDualInvRev d β hd hβd hβ1 k m z p) μ⁻¹ at hinv
  rw [← Module.End.hasEigenvalue_dualMap_iff] at hinv ⊢
  rcases hinv.exists_hasEigenvector with ⟨φ, hφ_mem, hφ0⟩
  rw [Module.End.mem_eigenspace_iff] at hφ_mem
  refine Module.End.hasEigenvalue_of_hasEigenvector (x := π.dualMap φ) ⟨?_, ?_⟩
  · rw [Module.End.mem_eigenspace_iff]
    change (π ∘ₗ quadDiffPushforwardRev d β hd hβd hβ1 k m z p).dualMap φ = μ⁻¹ • π.dualMap φ
    rw [quadDiffToDualLinear_comp_quadDiffPushforwardRev,
      ← LinearMap.dualMap_comp_dualMap, LinearMap.comp_apply, hφ_mem, map_smul]
  · intro h0
    exact hφ0 (hπ_inj (h0.trans (map_zero π.dualMap).symm))

private lemma quadDiffPushforwardRev_eq_zero_of_le
    (d : ℕ) (β : ℂ) (hd : 2 ≤ d) (hβd : β ^ d = 1) (hβ1 : β ≠ 1)
    (k : ℕ) (m : ℕ+) (z : ↥(moduliSubspace β k m)) (c : Fin (k + (m : ℕ)) → ℂ) :
    ∀ {s n : ℕ}, s ≤ n →
      quadDiffPushforwardRev d β hd hβd hβ1 k m z s c = 0 →
      quadDiffPushforwardRev d β hd hβd hβ1 k m z n c = 0 := by
  intro s n hsn hs
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hsn
  induction t with
  | zero => simpa using hs
  | succ t ih =>
    rw [← add_assoc, quadDiffPushforwardRev, LinearMap.comp_apply,
      ih (Nat.le_add_right s t), map_zero]

/-- Theorem 1 for the moduli map $F_{k,m}$: every eigenvalue $\mu$ of $F_{k,m}$ along a
periodic cycle outside $PC(F_{k,m})$ satisfies $1 < \|\mu\|$. -/
theorem one_lt_norm_of_hasOrbitEigenvalue_moduliMap_of_notMem_postCriticalSet
    (d : ℕ) (β : ℂ) (hd : 2 ≤ d) (hβd : β ^ d = 1) (hβ1 : β ≠ 1)
    (k : ℕ) (m : ℕ+) {p : ℕ} {z : ↥(moduliSubspace β k m)}
    (hnpc : z ∉ postCriticalSet (moduliMap d β hd hβd hβ1 k m)) {μ : ℂ}
    (hμ : HasOrbitEigenvalue (moduliMap d β hd hβd hβ1 k m) p z μ) :
    1 < ‖μ‖ := by
  obtain ⟨hp, hz, hμ_eig⟩ := hasOrbitEigenvalue_iff.mp hμ
  have hμ' : HasOrbitEigenvalue (moduliMap d β hd hβd hβ1 k m) p z μ :=
    hasOrbitEigenvalue_iff.mpr ⟨hp, hz, hμ_eig⟩
  obtain ⟨hμ0, hP_eig⟩ :=
    hasEigenvalue_quadDiffPushforwardRev_of_hasOrbitEigenvalue
      d β hd hβd hβ1 k m hp hz hnpc hμ'
  rcases hP_eig.exists_hasEigenvector with ⟨c, hc_mem, hc0⟩
  rw [Module.End.mem_eigenspace_iff] at hc_mem
  let f := moduliMap d β hd hβd hβ1 k m
  have hP_ne0 : ∀ s : ℕ, s ≤ p → quadDiffPushforwardRev d β hd hβd hβ1 k m z s c ≠ 0 := by
    intro s hsp hs0
    have hp0 := quadDiffPushforwardRev_eq_zero_of_le d β hd hβd hβ1 k m z c hsp hs0
    rw [hc_mem] at hp0
    exact hc0 ((smul_eq_zero.mp hp0).resolve_left (inv_ne_zero hμ0))
  let R : ℝ :=
    2 * (∑ s : Fin p, ∑ r : Fin (k + (m : ℕ)), ‖quadPole ((f^[s.1] z : ℕ+ → ℂ)) r‖) + 4
  have hR4 : 4 ≤ R := by
    dsimp only [R]
    have hsum : 0 ≤ ∑ s : Fin p, ∑ r : Fin (k + (m : ℕ)),
        ‖quadPole ((f^[s.1] z : ℕ+ → ℂ)) r‖ :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    linarith
  have hper_mod : ∀ s : ℕ, f^[s] z = f^[s % p] z := fun s ↦ by
    have hdiv := Nat.div_add_mod s p
    have hfp : f^[p * (s / p)] z = z := by
      rw [mul_comm]; exact (hz.const_mul (s / p)).eq
    conv_lhs => rw [← hdiv, add_comm, iterate_add_apply, hfp]
  have hpole_lt : ∀ (s : ℕ) (r : Fin (k + (m : ℕ))),
      ‖quadPole ((f^[s] z : ℕ+ → ℂ)) r‖ < R - 1 := by
    intro s r
    rw [hper_mod s]
    let sp : Fin p := ⟨s % p, Nat.mod_lt s hp⟩
    have hle_in : ‖quadPole ((f^[sp.1] z : ℕ+ → ℂ)) r‖ ≤
        ∑ r' : Fin (k + (m : ℕ)), ‖quadPole ((f^[sp.1] z : ℕ+ → ℂ)) r'‖ :=
      Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ r)
    have hle_out :
        (∑ r' : Fin (k + (m : ℕ)), ‖quadPole ((f^[sp.1] z : ℕ+ → ℂ)) r'‖) ≤
          ∑ s' : Fin p, ∑ r' : Fin (k + (m : ℕ)), ‖quadPole ((f^[s'.1] z : ℕ+ → ℂ)) r'‖ :=
      Finset.single_le_sum
        (f := fun s' : Fin p ↦ ∑ r' : Fin (k + (m : ℕ)), ‖quadPole ((f^[s'.1] z : ℕ+ → ℂ)) r'‖)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Finset.mem_univ sp)
    have hsum : 0 ≤ ∑ s' : Fin p, ∑ r' : Fin (k + (m : ℕ)),
        ‖quadPole ((f^[s'.1] z : ℕ+ → ℂ)) r'‖ :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    dsimp only [R]
    linarith
  have hy1_lt : ∀ s : ℕ, ‖((f^[s] z : ℕ+ → ℂ) 1)‖ < R - 1 := by
    intro s
    have h0 := hpole_lt s ⟨0, Nat.add_pos_right k m.pos⟩
    rwa [quadPole_apply, show (⟨0, Nat.add_pos_right k m.pos⟩ : Fin (k + (m : ℕ))).1.succPNat = 1
      from PNat.eq rfl] at h0
  have hstep : ∀ s : ℕ, s < p →
      quadDiffNormOn R k m ((f^[s + 1] z : ℕ+ → ℂ))
          (quadDiffPushforwardRev d β hd hβd hβ1 k m z (s + 1) c) <
        quadDiffNormOn R k m ((f^[s] z : ℕ+ → ℂ))
          (quadDiffPushforwardRev d β hd hβd hβ1 k m z s c) := by
    intro s hs
    rw [quadDiffPushforwardRev, LinearMap.comp_apply]
    exact quadDiffNormOn_pushforward_step_lt d β hd hβd hβ1 k m hR4
      (iterate_succ_apply' f s z).symm
      (notMem_postCriticalSet_iterate_of_isPeriodicPt hp hz hnpc s)
      (notMem_criticalSet_iterate_of_isPeriodicPt hp hz hnpc s)
      (hpole_lt s) (hy1_lt (s + 1)) (hP_ne0 s (by omega))
  have hchain : ∀ n : ℕ, 1 ≤ n → n ≤ p →
      quadDiffNormOn R k m ((f^[n] z : ℕ+ → ℂ))
          (quadDiffPushforwardRev d β hd hβd hβ1 k m z n c) <
        quadDiffNormOn R k m (z : ℕ+ → ℂ) c := by
    intro n hn1 hnp
    induction n with
    | zero => omega
    | succ n ih =>
      by_cases hn0 : n = 0
      · subst hn0
        simpa [quadDiffPushforwardRev] using hstep 0 (by omega)
      · exact (hstep n (by omega)).trans (ih (by omega) (by omega))
  have hlt := hchain p hp le_rfl
  rw [hz.eq, hc_mem, quadDiffNormOn_smul] at hlt
  have hpos : 0 < quadDiffNormOn R k m (z : ℕ+ → ℂ) c :=
    quadDiffNormOn_pos_of_notMem_postCriticalSet d β hd hβd hβ1 k m hR4 hnpc (hpole_lt 0) hc0
  have hinv_lt : ‖μ⁻¹‖ < 1 := by nlinarith
  rw [norm_inv] at hinv_lt
  exact (inv_lt_one₀ (norm_pos_iff.mpr hμ0)).mp hinv_lt

/-- **Theorem 1** (`\label{thm:origin}`, Koch 2013, Corollary 7.2): if $\mu \in \mathbb{C}$ is an
eigenvalue of $G_{k,m}$ along a periodic cycle outside $PC(G_{k,m})$, then $1 < \|\mu\|$. -/
theorem one_lt_norm_of_hasOrbitEigenvalue_kochMapG_of_notMem_postCriticalSet
    (d : ℕ) (β : ℂ) (hd : 2 ≤ d) (hβd : β ^ d = 1) (hβ1 : β ≠ 1)
    (k : ℕ) (m : ℕ+) {p : ℕ} {x : Fin (k + (m : ℕ) - 1) → ℂ}
    (hx_npc : x ∉ postCriticalSet (kochMapG d β k m)) {μ : ℂ}
    (hμ : HasOrbitEigenvalue (kochMapG d β k m) p x μ) :
    1 < ‖μ‖ := by
  have hβ0 : β ≠ 0 := rootOfUnity_ne_zero (by omega) hβd
  let Φ := kochConjEquiv β hβ0 hβ1 k m
  have hΦ_npc : Φ x ∉ postCriticalSet (moduliMap d β hd hβd hβ1 k m) := by
    rw [← image_kochConjEquiv_postCriticalSet d β hd hβd hβ1 k m]
    rintro ⟨y, hy, hyx⟩
    exact hx_npc ((Φ.injective hyx) ▸ hy)
  have hΦ_μ : HasOrbitEigenvalue (moduliMap d β hd hβd hβ1 k m) p (Φ x) μ :=
    (hasOrbitEigenvalue_moduliMap_kochConjEquiv_iff d β hd hβd hβ1 k m p x μ).mpr hμ
  exact one_lt_norm_of_hasOrbitEigenvalue_moduliMap_of_notMem_postCriticalSet
    d β hd hβd hβ1 k m hΦ_npc hΦ_μ

end PeriodicOutside

end Papers.arxiv_2110_09340

end
