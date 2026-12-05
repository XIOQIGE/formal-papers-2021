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

public import Papers.arxiv_2110_09340.DualDerivative
public import PaperLib.Dynamics.Complex.Multiplier.Defs
import PaperLib.Dynamics.Complex.Multiplier.Invariance
import Mathlib.Data.ZMod.Basic

/-!
# Derivatives at Fixed Points Inside the Post-Critical Set

This module formalizes Section 4.2.4 of Van Tu Le, *Fixed points of Koch's maps*
(`arXiv:2110.09340v1`), under standard Lean axioms:

1. **Annihilator subspace $\mathcal{M}_{k',m'}^0 \le \mathcal{M}_{k,m}^*$ and spectrum
   decomposition**:
   for $(k', m') \preceq (k, m)$, the dual annihilator `moduliAnnihilator` has dimension
   $(k + m - 1) - (k' + m' - 1)$ (so it is nontrivial when $(k', m') \prec (k, m)$), is
   invariant under the transpose $L^* = (D_{\mathbf{z}} F_{k,m})^*$, and induces the eigenvalue
   splitting $\mathrm{Spec} L = \mathrm{Spec}(L|_{\mathcal{M}_{k',m'}}) \cup
   \mathrm{Spec}(L^*|_{\mathcal{M}_{k',m'}^0})$.
2. **Periodic case $k' = 0$** (Lemmas 4.13 and 4.14):
   $\mathcal{M}_{0,m'}^0 = \mathrm{span}\{\alpha_1, \dots, \alpha_{k+m}\}$ where
   $\alpha_i = \omega_i - \omega_{i+m'}$, with $L^* \alpha_1 = 0$ and
   $L^* \alpha_i = \delta_{i-1} \alpha_{i-1}$ ($i \ge 2$), so $L^*|_{\mathcal{M}_{0,m'}^0}$ is
   nilpotent with unique eigenvalue $0$.
3. **Strictly preperiodic case $k' \ne 0$** (Lemmas 4.15–4.17 and Proposition 4.12):
   $\mathcal{M}_{k,m'}^0 = \mathrm{span}\{\beta_j \mid j \in \mathbb{Z}/m\mathbb{Z}\}$
   where $\beta_j = \omega_{\underline{j}} - \omega_{\underline{j+m'}}$, satisfying
   $L^* \beta_j = \delta_{\underline{j-1}} \beta_{j-1}$,
   $(L^*)^{m'} \beta_j = \lambda \beta_{j-m'}$, and $(L^*)^m \beta_j = \lambda^{m/m'} \beta_j$
   for the cycle multiplier $\lambda \ne 0$, yielding
   $\mathrm{Spec}(L^*|_{\mathcal{M}_{k,m'}^0}) =
   \{\mu \in \mathbb{C} \mid \mu^m = \lambda^{m/m'} \wedge \mu^{m'} \ne \lambda\}$.
-/

public section

namespace Papers.arxiv_2110_09340

open Polynomial Set Function
open scoped BigOperators

/-! ### Annihilator subspace $\mathcal{M}_{k',m'}^0$ and spectrum decomposition -/

section AnnihilatorSubspace

/-- Dual annihilator $\mathcal{M}_{k',m'}^0 = \{\varphi \in \mathcal{M}_{k,m}^* \mid
\varphi|_{\mathcal{M}_{k',m'}} = 0\}$ for $\mathcal{M}_{k',m'} \le \mathcal{M}_{k,m}$. -/
def moduliAnnihilator (β : ℂ) {k' k : ℕ} {m' m : ℕ+}
    (hle : moduliSubspace β k' m' ≤ moduliSubspace β k m) :
    Submodule ℂ (Module.Dual ℂ ↥(moduliSubspace β k m)) :=
  (Submodule.map (Submodule.inclusion hle) ⊤).dualAnnihilator

lemma moduliAnnihilator_def (β : ℂ) {k' k : ℕ} {m' m : ℕ+}
    (hle : moduliSubspace β k' m' ≤ moduliSubspace β k m) :
    moduliAnnihilator β hle = (Submodule.map (Submodule.inclusion hle) ⊤).dualAnnihilator := by
  rfl

@[simp] theorem mem_moduliAnnihilator_iff {β : ℂ} {k' k : ℕ} {m' m : ℕ+}
    {hle : moduliSubspace β k' m' ≤ moduliSubspace β k m}
    {φ : Module.Dual ℂ ↥(moduliSubspace β k m)} :
    φ ∈ moduliAnnihilator β hle ↔
      ∀ v : ↥(moduliSubspace β k' m'), φ (Submodule.inclusion hle v) = 0 := by
  rw [moduliAnnihilator_def, Submodule.mem_dualAnnihilator]
  exact ⟨fun h v ↦ h _ ⟨v, Submodule.mem_top, rfl⟩, by rintro h _ ⟨v, -, rfl⟩; exact h v⟩

private noncomputable def embeddedModuliEquiv (β : ℂ) {k' k : ℕ} {m' m : ℕ+}
    (hle : moduliSubspace β k' m' ≤ moduliSubspace β k m) :
    ↥(moduliSubspace β k' m') ≃ₗ[ℂ] ↥(Submodule.map (Submodule.inclusion hle) ⊤) :=
  (LinearEquiv.ofTop ⊤ rfl).symm.trans
    (Submodule.equivMapOfInjective (Submodule.inclusion hle)
      (Submodule.inclusion_injective hle) ⊤)

private lemma coe_embeddedModuliEquiv_apply (β : ℂ) {k' k : ℕ} {m' m : ℕ+}
    (hle : moduliSubspace β k' m' ≤ moduliSubspace β k m) (v : ↥(moduliSubspace β k' m')) :
    (embeddedModuliEquiv β hle v : ↥(moduliSubspace β k m)) = Submodule.inclusion hle v := rfl

/-- Dimension of the annihilator subspace $\mathcal{M}_{k',m'}^0 \le \mathcal{M}_{k,m}^*$. -/
theorem finrank_moduliAnnihilator {β : ℂ} (hβ0 : β ≠ 0) {k' k : ℕ} {m' m : ℕ+}
    (hle : moduliSubspace β k' m' ≤ moduliSubspace β k m) :
    Module.finrank ℂ (moduliAnnihilator β hle) =
      (k + (m : ℕ) - 1) - (k' + (m' : ℕ) - 1) := by
  let W := Submodule.map (Submodule.inclusion hle) ⊤
  have hW_finrank : Module.finrank ℂ W = k' + (m' : ℕ) - 1 := by
    rw [← (embeddedModuliEquiv β hle).finrank_eq, finrank_moduliSubspace hβ0 k' m']
  have hsum := Subspace.finrank_add_finrank_dualAnnihilator_eq W
  rw [hW_finrank, finrank_moduliSubspace hβ0 k m] at hsum
  change (k' + (m' : ℕ) - 1) + Module.finrank ℂ (moduliAnnihilator β hle) =
    k + (m : ℕ) - 1 at hsum
  omega

private lemma kochPairLT_dim_lt {k' k : ℕ} {m' m : ℕ+} (hlt : KochPairLT (k', m') (k, m)) :
    k' + (m' : ℕ) - 1 < k + (m : ℕ) - 1 := by
  rw [kochPairLT_iff, kochPairLE_iff] at hlt
  rcases hlt with ⟨⟨hm_dvd, hk_cases⟩, hne⟩
  have hm'_le : (m' : ℕ) ≤ (m : ℕ) := Nat.le_of_dvd m.pos hm_dvd
  rcases hk_cases with rfl | ⟨rfl, hk_dvd⟩
  · have hm'_ne : (m' : ℕ) ≠ (m : ℕ) := fun h ↦ hne (Prod.ext rfl (Subtype.ext h))
    have := m'.pos; omega
  · by_cases hk0 : k = 0
    · subst hk0
      have hm'_ne : (m' : ℕ) ≠ (m : ℕ) := fun h ↦ hne (Prod.ext rfl (Subtype.ext h))
      have := m'.pos; omega
    · have hm'_le_k : (m' : ℕ) ≤ k := Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) hk_dvd
      have := m'.pos; have := m.pos; omega

theorem finrank_moduliAnnihilator_of_kochPairLT {β : ℂ} (hβ0 : β ≠ 0) {k' k : ℕ} {m' m : ℕ+}
    (hlt : KochPairLT (k', m') (k, m))
    (hle : moduliSubspace β k' m' ≤ moduliSubspace β k m) :
    1 ≤ Module.finrank ℂ (moduliAnnihilator β hle) := by
  rw [finrank_moduliAnnihilator hβ0 hle]
  have := kochPairLT_dim_lt hlt
  omega

theorem nontrivial_moduliAnnihilator_of_kochPairLT {β : ℂ} (hβ0 : β ≠ 0) {k' k : ℕ} {m' m : ℕ+}
    (hlt : KochPairLT (k', m') (k, m))
    (hle : moduliSubspace β k' m' ≤ moduliSubspace β k m) :
    Nontrivial (moduliAnnihilator β hle) := by
  rw [← Module.finrank_pos_iff (R := ℂ) (M := ↥(moduliAnnihilator β hle))]
  have := finrank_moduliAnnihilator_of_kochPairLT hβ0 hlt hle
  omega

/-- Invariance of the embedded subspace $\mathcal{M}_{k',m'} \le \mathcal{M}_{k,m}$ under
$L = D_{\mathbf{z}} F_{k,m}$. -/
theorem moduliSubspace_map_inclusion_le_comap (d : ℕ) (β : ℂ) (hd : 2 ≤ d) (hβd : β ^ d = 1)
    (hβ1 : β ≠ 1) {k' k : ℕ} {m' m : ℕ+}
    (hle : moduliSubspace β k' m' ≤ moduliSubspace β k m)
    (z' : ↥(moduliSubspace β k' m')) :
    Submodule.map (Submodule.inclusion hle) ⊤ ≤
      (Submodule.map (Submodule.inclusion hle) ⊤).comap
        (moduliDerivLinear d β hd hβd hβ1 k m (Submodule.inclusion hle z')) := by
  rintro _ ⟨v, -, rfl⟩
  rw [Submodule.mem_comap, moduliDerivLinear_inclusion_eq]
  exact ⟨moduliDerivLinear d β hd hβd hβ1 k' m' z' v, Submodule.mem_top, rfl⟩

/-- Invariance of the annihilator $\mathcal{M}_{k',m'}^0 \le \mathcal{M}_{k,m}^*$ under
$L^* = (D_{\mathbf{z}} F_{k,m})^*$. -/
theorem moduliAnnihilator_le_comap_dualMap (d : ℕ) (β : ℂ) (hd : 2 ≤ d) (hβd : β ^ d = 1)
    (hβ1 : β ≠ 1) {k' k : ℕ} {m' m : ℕ+}
    (hle : moduliSubspace β k' m' ≤ moduliSubspace β k m)
    (z' : ↥(moduliSubspace β k' m')) :
    moduliAnnihilator β hle ≤
      (moduliAnnihilator β hle).comap
        (moduliDerivLinear d β hd hβd hβ1 k m (Submodule.inclusion hle z')).dualMap := by
  intro φ hφ
  rw [Submodule.mem_comap, mem_moduliAnnihilator_iff]
  rw [mem_moduliAnnihilator_iff] at hφ
  intro v
  rw [LinearMap.dualMap_apply, moduliDerivLinear_inclusion_eq]
  exact hφ (moduliDerivLinear d β hd hβd hβ1 k' m' z' v)

/-- Restricted dual derivative endomorphism $L^*|_{\mathcal{M}_{k',m'}^0} \in
\mathrm{End}_{\mathbb{C}}(\mathcal{M}_{k',m'}^0)$. -/
noncomputable def annihilatorDualDerivLinear (d : ℕ) (β : ℂ) (hd : 2 ≤ d) (hβd : β ^ d = 1)
    (hβ1 : β ≠ 1) {k' k : ℕ} {m' m : ℕ+}
    (hle : moduliSubspace β k' m' ≤ moduliSubspace β k m)
    (z' : ↥(moduliSubspace β k' m')) :
    Module.End ℂ ↥(moduliAnnihilator β hle) :=
  (moduliDerivLinear d β hd hβd hβ1 k m (Submodule.inclusion hle z')).dualMap.restrict
    (moduliAnnihilator_le_comap_dualMap d β hd hβd hβ1 hle z')

lemma annihilatorDualDerivLinear_def (d : ℕ) (β : ℂ) (hd : 2 ≤ d) (hβd : β ^ d = 1)
    (hβ1 : β ≠ 1) {k' k : ℕ} {m' m : ℕ+}
    (hle : moduliSubspace β k' m' ≤ moduliSubspace β k m)
    (z' : ↥(moduliSubspace β k' m')) :
    annihilatorDualDerivLinear d β hd hβd hβ1 hle z' =
      (moduliDerivLinear d β hd hβd hβ1 k m (Submodule.inclusion hle z')).dualMap.restrict
        (moduliAnnihilator_le_comap_dualMap d β hd hβd hβ1 hle z') := by rfl

@[simp] lemma coe_annihilatorDualDerivLinear_apply (d : ℕ) (β : ℂ) (hd : 2 ≤ d)
    (hβd : β ^ d = 1) (hβ1 : β ≠ 1) {k' k : ℕ} {m' m : ℕ+}
    (hle : moduliSubspace β k' m' ≤ moduliSubspace β k m)
    (z' : ↥(moduliSubspace β k' m')) (φ : ↥(moduliAnnihilator β hle)) :
    (annihilatorDualDerivLinear d β hd hβd hβ1 hle z' φ :
        Module.Dual ℂ ↥(moduliSubspace β k m)) =
      (moduliDerivLinear d β hd hβd hβ1 k m (Submodule.inclusion hle z')).dualMap
        (φ : Module.Dual ℂ ↥(moduliSubspace β k m)) := by
  rw [annihilatorDualDerivLinear_def, LinearMap.coe_restrict_apply]

private lemma hasEigenvalue_iff_of_intertwine {U W : Type*} [AddCommGroup U] [Module ℂ U]
    [AddCommGroup W] [Module ℂ W] (e : U ≃ₗ[ℂ] W) {f : Module.End ℂ U} {g : Module.End ℂ W}
    (h : ∀ x, e (f x) = g (e x)) (μ : ℂ) :
    f.HasEigenvalue μ ↔ g.HasEigenvalue μ := by
  have hconj : e.conj f = g := by
    ext y
    simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, h,
      e.apply_symm_apply]
  rw [← hconj, Module.End.hasEigenvalue_conj_iff]

private def quotDualEquivDualAnnihilator {V : Type*} [AddCommGroup V] [Module ℂ V]
    (P : Submodule ℂ V) : Module.Dual ℂ (V ⧸ P) ≃ₗ[ℂ] P.dualAnnihilator where
  toFun ψ := ⟨ψ ∘ₗ P.mkQ, (Submodule.mem_dualAnnihilator _).mpr fun x hx ↦ by
    simp [LinearMap.comp_apply, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero P).mpr hx]⟩
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl
  invFun φ := P.liftQ φ.1 fun x hx ↦
    LinearMap.mem_ker.mpr ((Submodule.mem_dualAnnihilator _).mp φ.2 x hx)
  left_inv ψ := LinearMap.ext fun q ↦ by
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective P q
    rfl
  right_inv _ := by ext; rfl

private lemma end_pow_apply_of_mem_eigenspace {V : Type*} [AddCommGroup V] [Module ℂ V]
    {f : Module.End ℂ V} {μ : ℂ} {v : V} (hv : v ∈ f.eigenspace μ) (n : ℕ) :
    (f ^ n) v = (μ ^ n) • v := by
  rw [Module.End.mem_eigenspace_iff] at hv
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hv, smul_smul, ← pow_succ]

/-- Spectrum decomposition (Equation 14):
$\mathrm{Spec} L = \mathrm{Spec}(L|_{\mathcal{M}_{k',m'}}) \cup
\mathrm{Spec}(L^*|_{\mathcal{M}_{k',m'}^0})$. -/
theorem hasEigenvalue_moduliDerivLinear_iff_or_annihilator (d : ℕ) (β : ℂ) (hd : 2 ≤ d)
    (hβd : β ^ d = 1) (hβ1 : β ≠ 1) {k' k : ℕ} {m' m : ℕ+}
    (hle : moduliSubspace β k' m' ≤ moduliSubspace β k m)
    (z' : ↥(moduliSubspace β k' m')) (μ : ℂ) :
    Module.End.HasEigenvalue
        (moduliDerivLinear d β hd hβd hβ1 k m (Submodule.inclusion hle z')) μ ↔
      Module.End.HasEigenvalue (moduliDerivLinear d β hd hβd hβ1 k' m' z') μ ∨
        Module.End.HasEigenvalue (annihilatorDualDerivLinear d β hd hβd hβ1 hle z') μ := by
  let L := moduliDerivLinear d β hd hβd hβ1 k m (Submodule.inclusion hle z')
  let L' := moduliDerivLinear d β hd hβd hβ1 k' m' z'
  let P := Submodule.map (Submodule.inclusion hle) ⊤
  have hP := moduliSubspace_map_inclusion_le_comap d β hd hβd hβ1 hle z'
  rw [Module.End.hasEigenvalue_iff_restrict_or_mapQ L hP μ]
  apply or_congr
  · symm
    refine hasEigenvalue_iff_of_intertwine (embeddedModuliEquiv β hle) (fun v ↦ ?_) μ
    apply Subtype.ext
    rw [coe_embeddedModuliEquiv_apply, LinearMap.coe_restrict_apply, coe_embeddedModuliEquiv_apply]
    exact (moduliDerivLinear_inclusion_eq d β hd hβd hβ1 hle z' v).symm
  · rw [← Module.End.hasEigenvalue_dualMap_iff (P.mapQ P L hP) μ]
    let eQ := (quotDualEquivDualAnnihilator P).trans
      (LinearEquiv.ofEq P.dualAnnihilator (moduliAnnihilator β hle)
        (moduliAnnihilator_def β hle).symm)
    refine hasEigenvalue_iff_of_intertwine eQ (fun ψ ↦ ?_) μ
    apply Subtype.ext
    rw [coe_annihilatorDualDerivLinear_apply]
    change ((quotDualEquivDualAnnihilator P) ((P.mapQ P L hP).dualMap ψ) :
        Module.Dual ℂ ↥(moduliSubspace β k m)) =
      L.dualMap (quotDualEquivDualAnnihilator P ψ : Module.Dual ℂ ↥(moduliSubspace β k m))
    ext x
    simp [quotDualEquivDualAnnihilator, L]

end AnnihilatorSubspace

/-! ### Case $k' = 0$: Lemmas 4.13 and 4.14 -/

section PeriodicCase

/-- Difference linear form $\alpha_i = \omega_i - \omega_{i+m'} \in \mathcal{M}_{k,m}^*$ for
$i \in \mathbb{N}_+$. -/
def alphaForm (β : ℂ) (k : ℕ) (m m' i : ℕ+) :
    Module.Dual ℂ ↥(moduliSubspace β k m) :=
  omegaForm β k m i - omegaForm β k m (i + m')

lemma alphaForm_def (β : ℂ) (k : ℕ) (m m' i : ℕ+) :
    alphaForm β k m m' i = omegaForm β k m i - omegaForm β k m (i + m') := by rfl

@[simp] lemma alphaForm_apply (β : ℂ) (k : ℕ) (m m' i : ℕ+)
    (v : ↥(moduliSubspace β k m)) :
    alphaForm β k m m' i v = (v : ℕ+ → ℂ) i - (v : ℕ+ → ℂ) (i + m') := by
  simp [alphaForm_def]

private lemma dualAnnihilator_ker_linearForm {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (φ : Module.Dual ℂ V) :
    (LinearMap.ker φ).dualAnnihilator = Submodule.span ℂ {φ} := by
  symm
  refine Submodule.eq_of_le_of_finrank_eq
    ((Submodule.span_singleton_le_iff_mem φ _).mpr
      ((Submodule.mem_dualAnnihilator _).mpr fun x hx ↦ LinearMap.mem_ker.mp hx)) ?_
  by_cases hφ : φ = 0
  · subst hφ
    rw [Submodule.span_zero_singleton, finrank_bot, LinearMap.ker_zero,
      Submodule.dualAnnihilator_top, finrank_bot]
  · rw [finrank_span_singleton hφ]
    have hrange : LinearMap.range φ = ⊤ := by
      refine Submodule.eq_top_of_finrank_eq ?_
      have hpos : 0 < Module.finrank ℂ (LinearMap.range φ) := by
        rw [Module.finrank_pos_iff]
        obtain ⟨x, hx⟩ : ∃ x, φ x ≠ 0 := by
          by_contra hall; push Not at hall; exact hφ (LinearMap.ext hall)
        exact ⟨⟨φ x, x, rfl⟩, 0, fun h ↦ hx (congrArg Subtype.val h)⟩
      have hle := Submodule.finrank_le (LinearMap.range φ)
      rw [Module.finrank_self] at hle ⊢
      omega
    have hrk := LinearMap.finrank_range_add_finrank_ker φ
    rw [hrange, finrank_top, Module.finrank_self] at hrk
    have hdu := Subspace.finrank_add_finrank_dualAnnihilator_eq (LinearMap.ker φ)
    omega

private lemma mem_preperSubspace_zero_of_forall_alphaForm_eq_zero {β : ℂ} {k : ℕ} {m' m : ℕ+}
    (v : ↥(moduliSubspace β k m))
    (hv : ∀ i : Fin (k + (m : ℕ)), alphaForm β k m m' i.1.succPNat v = 0) :
    (v : ℕ+ → ℂ) ∈ preperSubspace 0 m' := by
  rw [mem_preperSubspace_iff]
  intro j _
  have hv_small : ∀ {n : ℕ} (hn1 : 1 ≤ n) (hn2 : n ≤ k + (m : ℕ)),
      (v : ℕ+ → ℂ) (⟨n, hn1⟩ + m') = (v : ℕ+ → ℂ) ⟨n, hn1⟩ := by
    intro n hn1 hn2
    let p : ℕ+ := ⟨n, hn1⟩
    have hker := hv ⟨n - 1, by omega⟩
    have hp : (⟨n - 1, by omega⟩ : Fin (k + (m : ℕ))).1.succPNat = p :=
      PNat.eq (show n - 1 + 1 = n by omega)
    rw [hp, alphaForm_apply, sub_eq_zero] at hker
    exact hker.symm
  by_cases hj_le : (j : ℕ) ≤ k + (m : ℕ)
  · exact hv_small j.pos hj_le
  · have hvP := (mem_moduliSubspace_iff.mp v.2).1
    let r := ((j : ℕ) - (k + 1)) % (m : ℕ)
    let q := ((j : ℕ) - (k + 1)) / (m : ℕ)
    let j' : ℕ+ := ⟨k + 1 + r, by omega⟩
    have hr_lt : r < (m : ℕ) := Nat.mod_lt _ m.pos
    have hj_decomp : (j : ℕ) = (j' : ℕ) + q * (m : ℕ) := by
      have hdiv := Nat.div_add_mod ((j : ℕ) - (k + 1)) (m : ℕ)
      have hcomm := Nat.mul_comm (m : ℕ) q
      change (j : ℕ) = k + 1 + r + q * (m : ℕ)
      dsimp only [r, q] at hcomm ⊢
      omega
    have hvj : (v : ℕ+ → ℂ) j = (v : ℕ+ → ℂ) j' := by
      have h1 := seqAtZero_add_mul_of_mem_preperSubspace hvP
        (n := (j' : ℕ)) (by change k + 1 ≤ k + 1 + r; omega) q
      rwa [← hj_decomp, seqAtZero_pnat, seqAtZero_pnat] at h1
    have hvjm : (v : ℕ+ → ℂ) (j + m') = (v : ℕ+ → ℂ) (j' + m') := by
      have hdecomp' : ((j + m' : ℕ+) : ℕ) = ((j' + m' : ℕ+) : ℕ) + q * (m : ℕ) := by
        rw [PNat.add_coe, PNat.add_coe, hj_decomp]; ring
      have h1 := seqAtZero_add_mul_of_mem_preperSubspace hvP
        (n := ((j' + m' : ℕ+) : ℕ))
        (by rw [PNat.add_coe]; change k + 1 ≤ k + 1 + r + _; omega) q
      rwa [← hdecomp', seqAtZero_pnat, seqAtZero_pnat] at h1
    rw [hvj, hvjm]
    exact hv_small j'.pos (by change k + 1 + r ≤ k + (m : ℕ); omega)

/-- Lemma 4.13: when $(0, m') \prec (k, m)$, the annihilator $\mathcal{M}_{0,m'}^0$ is spanned
by $\{\alpha_1, \dots, \alpha_{k+m}\}$. -/
theorem moduliAnnihilator_zero_eq_span_alphaForm {β : ℂ} (hβ0 : β ≠ 0) (hβ1 : β ≠ 1)
    {k : ℕ} {m' m : ℕ+} (hlt : KochPairLT (0, m') (k, m))
    (hle : moduliSubspace β 0 m' ≤ moduliSubspace β k m) :
    moduliAnnihilator β hle =
      Submodule.span ℂ
        (Set.range fun i : Fin (k + (m : ℕ)) ↦ alphaForm β k m m' i.1.succPNat) := by
  have hle_pair := (kochPairLT_iff.mp hlt).1
  rw [kochPairLE_iff] at hle_pair
  rcases hle_pair with ⟨⟨qm, hqm⟩, hk_cases⟩
  have hqm_pos : 1 ≤ qm := by
    by_contra h0; have : qm = 0 := by omega
    rw [this, mul_zero] at hqm; exact Nat.ne_of_gt m.pos hqm
  have hqm_comm : (m : ℕ) = qm * (m' : ℕ) := by rw [hqm, mul_comm]
  let α : Fin (k + (m : ℕ)) → Module.Dual ℂ ↥(moduliSubspace β k m) :=
    fun i ↦ alphaForm β k m m' i.1.succPNat
  have hW : Submodule.map (Submodule.inclusion hle) ⊤ =
      ⨅ i : Fin (k + (m : ℕ)), LinearMap.ker (α i) := by
    ext v
    rw [Submodule.mem_iInf]
    constructor
    · rintro ⟨u, -, rfl⟩ i
      dsimp only [α]
      rw [LinearMap.mem_ker, alphaForm_apply, sub_eq_zero]
      have hu_coe : ((Submodule.inclusion hle u : ↥(moduliSubspace β k m)) : ℕ+ → ℂ) =
          (u : ℕ+ → ℂ) := rfl
      rw [hu_coe]
      exact ((mem_preperSubspace_iff.mp (mem_moduliSubspace_iff.mp u.2).1)
        i.1.succPNat (Nat.succ_le_of_lt i.1.succPNat.pos)).symm
    · intro hv
      have hvP0 := mem_preperSubspace_zero_of_forall_alphaForm_eq_zero v
        fun i ↦ LinearMap.mem_ker.mp (hv i)
      refine ⟨⟨(v : ℕ+ → ℂ), mem_moduliSubspace_iff.mpr ⟨hvP0, ?_⟩⟩, Submodule.mem_top, rfl⟩
      rw [mem_hyperSubspace_zero_iff hβ0]
      have hmul_val : ∀ {q : ℕ}, 1 ≤ q →
          seqAtZero (v : ℕ+ → ℂ) (q * (m' : ℕ)) = (v : ℕ+ → ℂ) m' := by
        intro q hq
        rcases Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0) with ⟨s, rfl⟩
        have heq : (s + 1) * (m' : ℕ) = (m' : ℕ) + s * (m' : ℕ) := by ring
        rw [heq, seqAtZero_add_mul_of_mem_preperSubspace hvP0 (by have := m'.pos; omega) s,
          seqAtZero_pnat]
      have hvH := sub_eq_zero.mp (mem_hyperSubspace_iff.mp (mem_moduliSubspace_iff.mp v.2).2)
      have hdvd_k : (m' : ℕ) ∣ k := by
        dsimp only at hk_cases
        rcases hk_cases with hk0 | ⟨_, hkd⟩
        · rw [← hk0]; exact dvd_zero _
        · exact hkd
      rcases hdvd_k with ⟨qk, hqk⟩
      have hqk_comm : k = qk * (m' : ℕ) := by rw [hqk, mul_comm]
      have hkm_eq : k + (m : ℕ) = (qk + qm) * (m' : ℕ) := by rw [hqk_comm, hqm_comm]; ring
      rw [hkm_eq, hmul_val (by omega)] at hvH
      by_cases hqk0 : qk = 0
      · have hk0 : k = 0 := by rw [hqk_comm, hqk0, zero_mul]
        have hvk0 : seqAtZero (v : ℕ+ → ℂ) k = 0 :=
          (congrArg (seqAtZero (v : ℕ+ → ℂ)) hk0).trans (seqAtZero_zero _)
        rw [hvk0] at hvH
        exact (mul_eq_zero.mp hvH).resolve_left hβ0
      · have hvk : seqAtZero (v : ℕ+ → ℂ) k = (v : ℕ+ → ℂ) m' := by
          rw [← hmul_val (by omega : 1 ≤ qk)]
          exact congrArg (seqAtZero (v : ℕ+ → ℂ)) hqk_comm
        rw [hvk] at hvH
        have hfac : (β - 1) * (v : ℕ+ → ℂ) m' = 0 := by linear_combination hvH
        exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hβ1)
  rw [moduliAnnihilator_def, hW, Subspace.dualAnnihilator_iInf_eq]
  simp_rw [dualAnnihilator_ker_linearForm]
  exact Submodule.span_range_eq_iSup.symm

/-- Lemma 4.14 ($i = 1$): when $\mathbf{z} \in \mathcal{M}_{0,m'}$, $L^* \alpha_1 = 0$. -/
theorem dualMap_moduliDerivLinear_alphaForm_one (d : ℕ) (β : ℂ) (hd : 2 ≤ d) (hβd : β ^ d = 1)
    (hβ1 : β ≠ 1) {k : ℕ} {m' m : ℕ+} {z : ↥(moduliSubspace β k m)}
    (hz0 : (z : ℕ+ → ℂ) ∈ moduliSubspace β 0 m') :
    (moduliDerivLinear d β hd hβd hβ1 k m z).dualMap (alphaForm β k m m' 1) = 0 := by
  have hβ0 : β ≠ 0 := rootOfUnity_ne_zero (by omega) hβd
  have hzm' : (z : ℕ+ → ℂ) m' = 0 :=
    (mem_hyperSubspace_zero_iff hβ0).mp (mem_moduliSubspace_iff.mp hz0).2
  rw [alphaForm_def, map_sub, add_comm (1 : ℕ+) m',
    dualMap_moduliDerivLinear_omegaForm_succ, deltaCoeff_pnat, hzm',
    zero_pow (by omega : d - 1 ≠ 0), mul_zero, zero_smul, zero_add, sub_self]

/-- Lemma 4.14 ($i \ge 2$): when $\mathbf{z} \in \mathcal{M}_{0,m'}$,
$L^* \alpha_i = \delta_{i-1} \alpha_{i-1}$. -/
theorem dualMap_moduliDerivLinear_alphaForm_of_two_le (d : ℕ) (β : ℂ) (hd : 2 ≤ d)
    (hβd : β ^ d = 1) (hβ1 : β ≠ 1) {k : ℕ} {m' m : ℕ+} {z : ↥(moduliSubspace β k m)}
    (hz0 : (z : ℕ+ → ℂ) ∈ moduliSubspace β 0 m') {i : ℕ+} (hi : 2 ≤ (i : ℕ)) :
    (moduliDerivLinear d β hd hβd hβ1 k m z).dualMap (alphaForm β k m m' i) =
      deltaCoeff d (z : ℕ+ → ℂ) ((i : ℕ) - 1) •
        alphaForm β k m m' ⟨(i : ℕ) - 1, by omega⟩ := by
  have hzP0 := (mem_moduliSubspace_iff.mp hz0).1
  rw [alphaForm_def, map_sub,
    dualMap_moduliDerivLinear_omegaForm_eq d β hd hβd hβ1 k m z i,
    dualMap_moduliDerivLinear_omegaForm_eq d β hd hβd hβ1 k m z (i + m')]
  have hsub_eq : ((i + m' : ℕ+) : ℕ) - 1 = ((i : ℕ) - 1) + 1 * (m' : ℕ) := by
    rw [PNat.add_coe]; omega
  have hdelta : deltaCoeff d (z : ℕ+ → ℂ) (((i + m' : ℕ+) : ℕ) - 1) =
      deltaCoeff d (z : ℕ+ → ℂ) ((i : ℕ) - 1) := by
    rw [hsub_eq]
    exact deltaCoeff_add_mul_of_mem_preperSubspace hzP0 hd (by omega) 1
  let im1 : ℕ+ := Nat.toPNat ((i : ℕ) - 1) (by omega)
  have h1 : omegaFormNat β k m ((i : ℕ) - 1) = omegaForm β k m im1 := by
    rw [show (i : ℕ) - 1 = (im1 : ℕ) from rfl, omegaFormNat_pnat]
  have h2 : omegaFormNat β k m (((i + m' : ℕ+) : ℕ) - 1) = omegaForm β k m (im1 + m') := by
    have hcoe : ((i + m' : ℕ+) : ℕ) - 1 = ((im1 + m' : ℕ+) : ℕ) := by
      rw [PNat.add_coe, PNat.add_coe]
      change (i : ℕ) + (m' : ℕ) - 1 = (i : ℕ) - 1 + (m' : ℕ)
      omega
    rw [hcoe, omegaFormNat_pnat]
  have halpha : omegaForm β k m im1 - omegaForm β k m (im1 + m') =
      alphaForm β k m m' ⟨(i : ℕ) - 1, by omega⟩ := by
    rw [← alphaForm_def]
    exact congrArg (alphaForm β k m m') (Subtype.ext rfl)
  rw [hdelta, h1, h2, ← halpha, smul_sub]
  abel

/-- Nilpotency of $L^*|_{\mathcal{M}_{0,m'}^0}$ when $(0, m') \prec (k, m)$. -/
theorem annihilatorDualDerivLinear_zero_pow_eq_zero (d : ℕ) (β : ℂ) (hd : 2 ≤ d)
    (hβd : β ^ d = 1) (hβ1 : β ≠ 1) {k : ℕ} {m' m : ℕ+}
    (hlt : KochPairLT (0, m') (k, m))
    (hle : moduliSubspace β 0 m' ≤ moduliSubspace β k m)
    (z' : ↥(moduliSubspace β 0 m')) :
    (annihilatorDualDerivLinear d β hd hβd hβ1 hle z') ^ (k + (m : ℕ)) = 0 := by
  have hβ0 : β ≠ 0 := rootOfUnity_ne_zero (by omega) hβd
  let L := moduliDerivLinear d β hd hβd hβ1 k m (Submodule.inclusion hle z')
  have hpow : ∀ (n : ℕ) (i : ℕ+), (i : ℕ) ≤ n →
      (L.dualMap ^ n) (alphaForm β k m m' i) = 0 := by
    intro n
    induction n with
    | zero => intro i hi; have := i.pos; omega
    | succ n ih =>
      intro i hi
      rw [pow_succ, mul_apply_eq_comp]
      by_cases hi1 : (i : ℕ) = 1
      · rw [show i = 1 from Subtype.ext hi1,
          dualMap_moduliDerivLinear_alphaForm_one d β hd hβd hβ1
            (z := Submodule.inclusion hle z') z'.2, map_zero]
      · have hi2 : 2 ≤ (i : ℕ) := by have := i.pos; omega
        rw [dualMap_moduliDerivLinear_alphaForm_of_two_le d β hd hβd hβ1
            (z := Submodule.inclusion hle z') z'.2 hi2,
          map_smul, ih ⟨(i : ℕ) - 1, by omega⟩ (by change (i : ℕ) - 1 ≤ n; omega), smul_zero]
  ext φ x
  have hmem : (φ : Module.Dual ℂ ↥(moduliSubspace β k m)) ∈
      Submodule.span ℂ
        (Set.range fun i : Fin (k + (m : ℕ)) ↦
          alphaForm β k m m' i.1.succPNat) :=
    (SetLike.ext_iff.mp (moduliAnnihilator_zero_eq_span_alphaForm hβ0 hβ1 hlt hle) _).mp φ.2
  suffices hzero : ∀ ψ ∈ Submodule.span ℂ
      (Set.range fun i : Fin (k + (m : ℕ)) ↦
        alphaForm β k m m' i.1.succPNat),
      (L.dualMap ^ (k + (m : ℕ))) ψ = 0 by
    have hcoe : ∀ r : ℕ, (((annihilatorDualDerivLinear d β hd hβd hβ1 hle z' ^ r) φ :
          ↥(moduliAnnihilator β hle)) : Module.Dual ℂ ↥(moduliSubspace β k m)) =
        (L.dualMap ^ r) (φ : Module.Dual ℂ ↥(moduliSubspace β k m)) := by
      intro r
      induction r with
      | zero => rfl
      | succ r ihr =>
        rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp,
          coe_annihilatorDualDerivLinear_apply, ihr]
    rw [hcoe, hzero _ hmem]
    rfl
  intro ψ hψ
  induction hψ using Submodule.span_induction with
  | mem y hy =>
    rcases hy with ⟨r, rfl⟩
    exact hpow (k + (m : ℕ)) r.1.succPNat (by rw [Nat.succPNat_coe]; have := r.2; omega)
  | zero => simp
  | add u w _ _ ihu ihw => rw [map_add, ihu, ihw, add_zero]
  | smul c u _ ihu => rw [map_smul, ihu, smul_zero]

/-- Proposition 4.12 when $k' = 0$: $\mathrm{Spec}(L^*|_{\mathcal{M}_{0,m'}^0}) = \{0\}$. -/
theorem hasEigenvalue_annihilatorDualDerivLinear_zero_iff (d : ℕ) (β : ℂ) (hd : 2 ≤ d)
    (hβd : β ^ d = 1) (hβ1 : β ≠ 1) {k : ℕ} {m' m : ℕ+}
    (hlt : KochPairLT (0, m') (k, m))
    (hle : moduliSubspace β 0 m' ≤ moduliSubspace β k m)
    (z' : ↥(moduliSubspace β 0 m')) (μ : ℂ) :
    Module.End.HasEigenvalue (annihilatorDualDerivLinear d β hd hβd hβ1 hle z') μ ↔ μ = 0 := by
  have hβ0 : β ≠ 0 := rootOfUnity_ne_zero (by omega) hβd
  let T := annihilatorDualDerivLinear d β hd hβd hβ1 hle z'
  have hnil : T ^ (k + (m : ℕ)) = 0 :=
    annihilatorDualDerivLinear_zero_pow_eq_zero d β hd hβd hβ1 hlt hle z'
  constructor
  · intro hμ
    rcases hμ.exists_hasEigenvector with ⟨φ, hφ_eig, hφ0⟩
    have hpow_eig := end_pow_apply_of_mem_eigenspace hφ_eig (k + (m : ℕ))
    rw [hnil, LinearMap.zero_apply, eq_comm, smul_eq_zero] at hpow_eig
    exact eq_zero_of_pow_eq_zero (hpow_eig.resolve_right hφ0)
  · rintro rfl
    classical
    have hex : ∃ n : ℕ, T ^ n = 0 := ⟨k + (m : ℕ), hnil⟩
    let n₀ := Nat.find hex
    have hn₀ : T ^ n₀ = 0 := Nat.find_spec hex
    have hnontriv : Nontrivial ↥(moduliAnnihilator β hle) :=
      nontrivial_moduliAnnihilator_of_kochPairLT hβ0 hlt hle
    have hn₀_pos : 1 ≤ n₀ := by
      by_contra h0
      have hz0 : n₀ = 0 := by omega
      rw [hz0, pow_zero] at hn₀
      obtain ⟨φ, ψ, hne⟩ := exists_pair_ne ↥(moduliAnnihilator β hle)
      have := congrArg (fun f : Module.End ℂ _ ↦ f φ) hn₀
      simp at this
      exact hne (this.trans (congrArg (fun f : Module.End ℂ _ ↦ f ψ) hn₀).symm)
    have hprev_ne : T ^ (n₀ - 1) ≠ 0 := Nat.find_min hex (by omega)
    obtain ⟨φ, hφ⟩ : ∃ φ, (T ^ (n₀ - 1)) φ ≠ 0 := by
      by_contra hall; push Not at hall; exact hprev_ne (LinearMap.ext hall)
    refine Module.End.hasEigenvalue_of_hasEigenvector ⟨?_, hφ⟩
    rw [Module.End.mem_eigenspace_iff, zero_smul, ← mul_apply_eq_comp, ← pow_succ',
      show n₀ - 1 + 1 = n₀ by omega, hn₀, LinearMap.zero_apply]

end PeriodicCase

/-! ### Case $k' \ne 0$: Lemmas 4.15–4.17 and Proposition 4.12 -/

section PreperiodicCase

/-- Canonical representative $\underline{j} \in \{k + 1, \dots, k + m\}$ of
$j \in \mathbb{Z}/m\mathbb{Z}$. -/
def zmodRep (k : ℕ) (m : ℕ+) (j : ZMod (m : ℕ)) : ℕ+ :=
  ⟨k + 1 + (j - ((k + 1 : ℕ) : ZMod (m : ℕ))).val, Nat.add_pos_left (Nat.succ_pos k) _⟩

lemma zmodRep_def (k : ℕ) (m : ℕ+) (j : ZMod (m : ℕ)) :
    zmodRep k m j =
      ⟨k + 1 + (j - ((k + 1 : ℕ) : ZMod (m : ℕ))).val,
        Nat.add_pos_left (Nat.succ_pos k) _⟩ := by rfl

lemma le_zmodRep (k : ℕ) (m : ℕ+) (j : ZMod (m : ℕ)) :
    k + 1 ≤ (zmodRep k m j : ℕ) := by
  change k + 1 ≤ k + 1 + (j - ((k + 1 : ℕ) : ZMod (m : ℕ))).val
  omega

lemma zmodRep_le (k : ℕ) (m : ℕ+) (j : ZMod (m : ℕ)) :
    (zmodRep k m j : ℕ) ≤ k + (m : ℕ) := by
  have : NeZero (m : ℕ) := ⟨m.ne_zero⟩
  have hlt := ZMod.val_lt (j - ((k + 1 : ℕ) : ZMod (m : ℕ)))
  change k + 1 + (j - ((k + 1 : ℕ) : ZMod (m : ℕ))).val ≤ k + (m : ℕ)
  omega

@[simp] lemma natCast_zmodRep (k : ℕ) (m : ℕ+) (j : ZMod (m : ℕ)) :
    ((zmodRep k m j : ℕ) : ZMod (m : ℕ)) = j := by
  have : NeZero (m : ℕ) := ⟨m.ne_zero⟩
  change (((k + 1 + (j - ((k + 1 : ℕ) : ZMod (m : ℕ))).val : ℕ)) : ZMod (m : ℕ)) = j
  rw [Nat.cast_add, ZMod.natCast_zmod_val, add_sub_cancel]

private lemma zmodRep_eq_of_bounds {k : ℕ} {m : ℕ+} {n : ℕ} (hn1 : k + 1 ≤ n)
    (hn2 : n ≤ k + (m : ℕ)) (j : ZMod (m : ℕ)) (hj : (n : ZMod (m : ℕ)) = j) :
    (zmodRep k m j : ℕ) = n := by
  have : NeZero (m : ℕ) := ⟨m.ne_zero⟩
  change k + 1 + (j - ((k + 1 : ℕ) : ZMod (m : ℕ))).val = n
  have hdiff : j - ((k + 1 : ℕ) : ZMod (m : ℕ)) = ((n - (k + 1) : ℕ) : ZMod (m : ℕ)) := by
    rw [← hj, Nat.cast_sub hn1]
  rw [hdiff, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  omega

private lemma zmodRep_sub_one_of_eq (k : ℕ) (m : ℕ+) {j : ZMod (m : ℕ)}
    (hj : (zmodRep k m j : ℕ) = k + 1) :
    (zmodRep k m (j - 1) : ℕ) = k + (m : ℕ) := by
  refine zmodRep_eq_of_bounds (by have := m.pos; omega) le_rfl (j - 1) ?_
  have hj_cast : j = ((k + 1 : ℕ) : ZMod (m : ℕ)) := by
    rw [← natCast_zmodRep k m j, hj]
  rw [hj_cast, Nat.cast_add, Nat.cast_add, ZMod.natCast_self, add_zero, Nat.cast_one,
    add_sub_cancel_right]

private lemma zmodRep_sub_one_of_ne (k : ℕ) (m : ℕ+) {j : ZMod (m : ℕ)}
    (hj : (zmodRep k m j : ℕ) ≠ k + 1) :
    (zmodRep k m (j - 1) : ℕ) = (zmodRep k m j : ℕ) - 1 := by
  have h1 := le_zmodRep k m j
  have h2 := zmodRep_le k m j
  refine zmodRep_eq_of_bounds (by omega) (by omega) (j - 1) ?_
  rw [Nat.cast_sub (by omega), natCast_zmodRep, Nat.cast_one]

private lemma zmodRep_cast_eq_of_dvd {k : ℕ} {m' m : ℕ+} (hm : (m' : ℕ) ∣ (m : ℕ))
    (j : ZMod (m : ℕ)) :
    ((zmodRep k m (j + (m' : ℕ)) : ℕ) : ZMod (m' : ℕ)) =
      ((zmodRep k m j : ℕ) : ZMod (m' : ℕ)) := by
  have h1 : (((zmodRep k m (j + (m' : ℕ)) : ℕ) : ZMod (m : ℕ))) = j + (m' : ℕ) :=
    natCast_zmodRep k m _
  have h2 : (((zmodRep k m j : ℕ) : ZMod (m : ℕ))) = j := natCast_zmodRep k m j
  have hc1 := congrArg (ZMod.castHom hm (ZMod (m' : ℕ))) h1
  have hc2 := congrArg (ZMod.castHom hm (ZMod (m' : ℕ))) h2
  simp only [map_natCast, map_add, ZMod.natCast_self, add_zero] at hc1 hc2
  exact hc1.trans hc2.symm

private lemma apply_eq_of_mem_preperSubspace_of_zmod_eq {k : ℕ} {m' : ℕ+} {x : ℕ+ → ℂ}
    (hx : x ∈ preperSubspace k m') {a b : ℕ+} (ha : k + 1 ≤ (a : ℕ)) (hb : k + 1 ≤ (b : ℕ))
    (hab : ((a : ℕ) : ZMod (m' : ℕ)) = ((b : ℕ) : ZMod (m' : ℕ))) :
    x a = x b := by
  have : NeZero (m' : ℕ) := ⟨m'.ne_zero⟩
  have hle_or : (a : ℕ) ≤ (b : ℕ) ∨ (b : ℕ) ≤ (a : ℕ) := le_total _ _
  have hstep : ∀ {u v : ℕ+}, k + 1 ≤ (u : ℕ) → (u : ℕ) ≤ (v : ℕ) →
      ((u : ℕ) : ZMod (m' : ℕ)) = ((v : ℕ) : ZMod (m' : ℕ)) → x v = x u := by
    intro u v hu huv huv_mod
    have hdvd : (m' : ℕ) ∣ ((v : ℕ) - (u : ℕ)) := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub huv, huv_mod, sub_self]
    rcases hdvd with ⟨t, ht⟩
    have hv_eq : (v : ℕ) = (u : ℕ) + t * (m' : ℕ) := by
      have hcomm := Nat.mul_comm (m' : ℕ) t; omega
    have hseq := seqAtZero_add_mul_of_mem_preperSubspace hx hu t
    rwa [← hv_eq, seqAtZero_pnat, seqAtZero_pnat] at hseq
  rcases hle_or with h | h
  · exact (hstep ha h hab).symm
  · exact hstep hb h hab.symm

/-- Cyclic difference form $\beta_j = \omega_{\underline{j}} - \omega_{\underline{j+m'}} \in
\mathcal{M}_{k,m}^*$ for $j \in \mathbb{Z}/m\mathbb{Z}$. -/
def betaForm (β : ℂ) (k : ℕ) (m m' : ℕ+) (j : ZMod (m : ℕ)) :
    Module.Dual ℂ ↥(moduliSubspace β k m) :=
  omegaForm β k m (zmodRep k m j) - omegaForm β k m (zmodRep k m (j + (m' : ℕ)))

lemma betaForm_def (β : ℂ) (k : ℕ) (m m' : ℕ+) (j : ZMod (m : ℕ)) :
    betaForm β k m m' j =
      omegaForm β k m (zmodRep k m j) - omegaForm β k m (zmodRep k m (j + (m' : ℕ))) := by rfl

@[simp] lemma betaForm_apply (β : ℂ) (k : ℕ) (m m' : ℕ+) (j : ZMod (m : ℕ))
    (v : ↥(moduliSubspace β k m)) :
    betaForm β k m m' j v =
      (v : ℕ+ → ℂ) (zmodRep k m j) - (v : ℕ+ → ℂ) (zmodRep k m (j + (m' : ℕ))) := by
  simp [betaForm_def]

private lemma kochPairLT_fst_eq_and_exists_mul {k' k : ℕ} {m' m : ℕ+}
    (hlt : KochPairLT (k', m') (k, m)) (hk' : k' ≠ 0) :
    k' = k ∧ ∃ p : ℕ, 1 ≤ p ∧ (m : ℕ) = (m' : ℕ) * p := by
  have hle_pair := (kochPairLT_iff.mp hlt).1
  rw [kochPairLE_iff] at hle_pair
  rcases hle_pair with ⟨⟨p, hp⟩, hk_cases⟩
  have hkeq : k' = k := by
    dsimp only at hk_cases
    rcases hk_cases with h | ⟨h0, _⟩
    · exact h
    · exact absurd h0 hk'
  have hp_pos : 1 ≤ p := by
    by_contra h0
    have : p = 0 := by omega
    rw [this, mul_zero] at hp
    exact Nat.ne_of_gt m.pos hp
  exact ⟨hkeq, p, hp_pos, hp⟩

/-- Lemma 4.15: when $(k', m') \prec (k, m)$ with $k' \ne 0$ (so $k' = k$), the annihilator
$\mathcal{M}_{k,m'}^0$ is spanned by $\{\beta_j \mid j \in \mathbb{Z}/m\mathbb{Z}\}$. -/
theorem moduliAnnihilator_eq_span_betaForm {β : ℂ} {k' k : ℕ} {m' m : ℕ+}
    (hlt : KochPairLT (k', m') (k, m)) (hk' : k' ≠ 0)
    (hle : moduliSubspace β k' m' ≤ moduliSubspace β k m) :
    moduliAnnihilator β hle = Submodule.span ℂ (Set.range (betaForm β k m m')) := by
  obtain ⟨hkeq, p, hp_pos, hp⟩ := kochPairLT_fst_eq_and_exists_mul hlt hk'
  subst hkeq
  have hp_comm : (m : ℕ) = p * (m' : ℕ) := by rw [hp, mul_comm]
  have hm_dvd : (m' : ℕ) ∣ (m : ℕ) := ⟨p, hp⟩
  have hW : Submodule.map (Submodule.inclusion hle) ⊤ =
      ⨅ j : ZMod (m : ℕ), LinearMap.ker (betaForm β k' m m' j) := by
    ext v
    rw [Submodule.mem_iInf]
    constructor
    · rintro ⟨u, -, rfl⟩ j
      rw [LinearMap.mem_ker, betaForm_apply, sub_eq_zero]
      exact apply_eq_of_mem_preperSubspace_of_zmod_eq (mem_moduliSubspace_iff.mp u.2).1
        (le_zmodRep k' m j) (le_zmodRep k' m (j + (m' : ℕ)))
        (zmodRep_cast_eq_of_dvd hm_dvd j).symm
    · intro hv
      have hvP : (v : ℕ+ → ℂ) ∈ preperSubspace k' m' := by
        rw [mem_preperSubspace_iff]
        intro i hi
        let j : ZMod (m : ℕ) := ((i : ℕ) : ZMod (m : ℕ))
        have hker := hv j
        rw [LinearMap.mem_ker, betaForm_apply, sub_eq_zero] at hker
        have hvPm := (mem_moduliSubspace_iff.mp v.2).1
        have h1 : (v : ℕ+ → ℂ) i = (v : ℕ+ → ℂ) (zmodRep k' m j) :=
          apply_eq_of_mem_preperSubspace_of_zmod_eq hvPm hi (le_zmodRep k' m j)
            (natCast_zmodRep k' m j).symm
        have h2 : (v : ℕ+ → ℂ) (i + m') = (v : ℕ+ → ℂ) (zmodRep k' m (j + (m' : ℕ))) :=
          apply_eq_of_mem_preperSubspace_of_zmod_eq hvPm
            (by rw [PNat.add_coe]; omega) (le_zmodRep k' m (j + (m' : ℕ)))
            (by rw [PNat.add_coe, Nat.cast_add, natCast_zmodRep])
        rw [h1, h2, hker]
      refine ⟨⟨(v : ℕ+ → ℂ), mem_moduliSubspace_iff.mpr ⟨hvP, ?_⟩⟩, Submodule.mem_top, rfl⟩
      rw [mem_hyperSubspace_iff]
      have hvH := mem_hyperSubspace_iff.mp (mem_moduliSubspace_iff.mp v.2).2
      have hkm_eq : k' + (m : ℕ) = (k' + (m' : ℕ)) + (p - 1) * (m' : ℕ) := by
        rw [hp_comm]
        rcases Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0) with ⟨s, rfl⟩
        simp [Nat.succ_mul]; ring
      rwa [hkm_eq, seqAtZero_add_mul_of_mem_preperSubspace hvP (by have := m'.pos; omega)] at hvH
  rw [moduliAnnihilator_def, hW, Subspace.dualAnnihilator_iInf_eq]
  simp_rw [dualAnnihilator_ker_linearForm]
  exact Submodule.span_range_eq_iSup.symm

private lemma dualMap_moduliDerivLinear_omegaForm_zmodRep (d : ℕ) (β : ℂ) (hd : 2 ≤ d)
    (hβd : β ^ d = 1) (hβ1 : β ≠ 1) (k : ℕ) (m : ℕ+) (z : ↥(moduliSubspace β k m))
    (j : ZMod (m : ℕ)) :
    (moduliDerivLinear d β hd hβd hβ1 k m z).dualMap (omegaForm β k m (zmodRep k m j)) =
      deltaCoeff d (z : ℕ+ → ℂ) (zmodRep k m (j - 1)) •
          omegaForm β k m (zmodRep k m (j - 1)) +
        (moduliDerivLinear d β hd hβd hβ1 k m z).dualMap (omegaForm β k m 1) := by
  by_cases hj : (zmodRep k m j : ℕ) = k + 1
  · have hjm1 : (zmodRep k m (j - 1) : ℕ) = k + (m : ℕ) := zmodRep_sub_one_of_eq k m hj
    rw [dualMap_moduliDerivLinear_omegaForm_eq, hj, Nat.add_sub_cancel,
      deltaCoeff_smul_omegaFormNat_add_period hd hβd z, ← hjm1, omegaFormNat_pnat]
  · have h1 := le_zmodRep k m j
    have hjm1 : (zmodRep k m (j - 1) : ℕ) = (zmodRep k m j : ℕ) - 1 :=
      zmodRep_sub_one_of_ne k m hj
    rw [dualMap_moduliDerivLinear_omegaForm_of_two_le d β hd hβd hβ1 k m z (by omega),
      show (⟨(zmodRep k m j : ℕ) - 1, by omega⟩ : ℕ+) = zmodRep k m (j - 1) from
        Subtype.ext hjm1.symm, hjm1]

/-- Lemma 4.16: when $\mathbf{z} \in \mathcal{M}_{k,m'}$ and $m' \mid m$,
$L^* \beta_j = \delta_{\underline{j-1}} \beta_{j-1}$ for all $j \in \mathbb{Z}/m\mathbb{Z}$. -/
theorem dualMap_moduliDerivLinear_betaForm (d : ℕ) (β : ℂ) (hd : 2 ≤ d) (hβd : β ^ d = 1)
    (hβ1 : β ≠ 1) {k : ℕ} {m' m : ℕ+} (hm : (m' : ℕ) ∣ (m : ℕ))
    {z : ↥(moduliSubspace β k m)} (hzm' : (z : ℕ+ → ℂ) ∈ preperSubspace k m')
    (j : ZMod (m : ℕ)) :
    (moduliDerivLinear d β hd hβd hβ1 k m z).dualMap (betaForm β k m m' j) =
      deltaCoeff d (z : ℕ+ → ℂ) (zmodRep k m (j - 1)) • betaForm β k m m' (j - 1) := by
  rw [betaForm_def, map_sub,
    dualMap_moduliDerivLinear_omegaForm_zmodRep d β hd hβd hβ1 k m z j,
    dualMap_moduliDerivLinear_omegaForm_zmodRep d β hd hβd hβ1 k m z (j + (m' : ℕ))]
  have hshift : j + (m' : ℕ) - 1 = (j - 1) + (m' : ℕ) := by ring
  have hdelta : deltaCoeff d (z : ℕ+ → ℂ) (zmodRep k m (j + (m' : ℕ) - 1)) =
      deltaCoeff d (z : ℕ+ → ℂ) (zmodRep k m (j - 1)) := by
    rw [hshift, deltaCoeff_pnat, deltaCoeff_pnat]
    congr 2
    exact apply_eq_of_mem_preperSubspace_of_zmod_eq hzm'
      (le_zmodRep k m ((j - 1) + (m' : ℕ))) (le_zmodRep k m (j - 1))
      (zmodRep_cast_eq_of_dvd hm (j - 1))
  rw [hdelta, hshift, betaForm_def, smul_sub]
  abel

/-- For a fixed point $\mathbf{z}$ of $F_{k,m}$ of exact type $(k', m')$ with $k' \ne 0$, every
entry $z_i$ ($i \ge 1$) is nonzero. -/
theorem fixedPt_apply_ne_zero_of_isSeqExactType_of_ne_zero {d : ℕ} {β : ℂ} {hd : 2 ≤ d}
    {hβd : β ^ d = 1} {hβ1 : β ≠ 1} {k k' : ℕ} {m m' : ℕ+} {z : ↥(moduliSubspace β k m)}
    (hz : IsFixedPt (moduliMap d β hd hβd hβ1 k m) z)
    (hex : IsSeqExactType (z : ℕ+ → ℂ) k' m') (hk' : k' ≠ 0) (i : ℕ+) :
    (z : ℕ+ → ℂ) i ≠ 0 := by
  intro hzi
  have horb := fixedPt_moduliMap_eq_criticalOrbitSeq hz
  have hpre0 : IsSeqPreperiodicType (z : ℕ+ → ℂ) 0 i := by
    rw [isSeqPreperiodicType_iff, horb,
      criticalOrbitSeq_unicriticalPoly_mem_preperSubspace_zero_iff (by omega),
      ← criticalOrbitSeq_apply, ← horb]
    exact hzi
  exact hk' (Nat.eq_zero_of_le_zero (hex.le_of_isSeqPreperiodicType hpre0))

/-- Periodic multiplier $\lambda$ along the cycle of $P^{\circ k}(z_1)$ equals the product
$\prod_{r=0}^{m'-1} \delta_{\underline{j - (r+1)}}$ for every $j \in \mathbb{Z}/m\mathbb{Z}$,
and is nonzero when $k' \ne 0$. -/
theorem periodicMultiplier_cycle_eq_prod_deltaCoeff {d : ℕ} {β : ℂ} {hd : 2 ≤ d}
    {hβd : β ^ d = 1} {hβ1 : β ≠ 1} {k k' : ℕ} {m m' : ℕ+} {z : ↥(moduliSubspace β k m)}
    (hz : IsFixedPt (moduliMap d β hd hβd hβ1 k m) z)
    (hex : IsSeqExactType (z : ℕ+ → ℂ) k' m') (hk' : k' ≠ 0)
    (hlt : KochPairLT (k', m') (k, m)) (j : ZMod (m : ℕ)) :
    Dynamics.periodicMultiplier (unicriticalPoly d ((z : ℕ+ → ℂ) 1)).eval (m' : ℕ)
        (((unicriticalPoly d ((z : ℕ+ → ℂ) 1)).eval^[k]) ((z : ℕ+ → ℂ) 1)) =
      ∏ r ∈ Finset.range (m' : ℕ),
        deltaCoeff d (z : ℕ+ → ℂ) (zmodRep k m (j - ((r + 1 : ℕ) : ZMod (m : ℕ)))) ∧
      Dynamics.periodicMultiplier (unicriticalPoly d ((z : ℕ+ → ℂ) 1)).eval (m' : ℕ)
        (((unicriticalPoly d ((z : ℕ+ → ℂ) 1)).eval^[k]) ((z : ℕ+ → ℂ) 1)) ≠ 0 := by
  obtain ⟨hkeq, p, -, hp⟩ := kochPairLT_fst_eq_and_exists_mul hlt hk'
  subst hkeq
  have hm_dvd : (m' : ℕ) ∣ (m : ℕ) := ⟨p, hp⟩
  let P := unicriticalPoly d ((z : ℕ+ → ℂ) 1)
  have horb := fixedPt_moduliMap_eq_criticalOrbitSeq hz
  have hz_iter : ∀ n : ℕ, seqAtZero (z : ℕ+ → ℂ) n = (P.eval^[n]) 0 := fun n ↦ by
    rw [horb, seqAtZero_criticalOrbitSeq]
  have hz_pnat : ∀ i : ℕ+, (z : ℕ+ → ℂ) i = (P.eval^[(i : ℕ)]) 0 := fun i ↦ by
    rw [← seqAtZero_pnat (z : ℕ+ → ℂ) i, hz_iter]
  let ik1 : ℕ+ := Nat.succPNat k'
  have hik1 : (ik1 : ℕ) = k' + 1 := Nat.succPNat_coe k'
  have hw0_eq : ((P.eval^[k']) ((z : ℕ+ → ℂ) 1)) = (z : ℕ+ → ℂ) ik1 := by
    rw [hz_pnat 1, ← iterate_add_apply, hz_pnat ik1, hik1]
    rfl
  have hw0_per : IsPeriodicPt P.eval (m' : ℕ) ((z : ℕ+ → ℂ) ik1) := by
    rw [IsPeriodicPt, IsFixedPt, hz_pnat ik1, ← iterate_add_apply, hik1,
      add_comm (m' : ℕ) (k' + 1), ← hz_iter (k' + 1 + (m' : ℕ)),
      ← hz_iter (k' + 1)]
    have hper := (isSeqPreperiodicType_iff_forall.mp hex.isSeqPreperiodicType) ik1 (by rw [hik1])
    rwa [← seqAtZero_pnat (z : ℕ+ → ℂ) (ik1 + m'),
      ← seqAtZero_pnat (z : ℕ+ → ℂ) ik1, PNat.add_coe, hik1] at hper
  let s₀ := ((zmodRep k' m j : ℕ) - (k' + 1)) % (m' : ℕ)
  have hrep_eq : (z : ℕ+ → ℂ) (zmodRep k' m j) =
      (P.eval^[s₀]) ((z : ℕ+ → ℂ) ik1) := by
    rw [hz_pnat ik1, ← iterate_add_apply, hik1, ← hz_iter (s₀ + (k' + 1)),
      ← seqAtZero_pnat (z : ℕ+ → ℂ) (zmodRep k' m j)]
    have h1 := le_zmodRep k' m j
    let q := ((zmodRep k' m j : ℕ) - (k' + 1)) / (m' : ℕ)
    have hdecomp : (zmodRep k' m j : ℕ) = (s₀ + (k' + 1)) + q * (m' : ℕ) := by
      have hdiv := Nat.div_add_mod ((zmodRep k' m j : ℕ) - (k' + 1)) (m' : ℕ)
      have hcomm := Nat.mul_comm (m' : ℕ) q
      dsimp only [s₀, q] at hcomm ⊢
      omega
    rw [hdecomp]
    exact seqAtZero_add_mul_of_mem_preperSubspace hex.mem_preperSubspace (by omega) q
  have hmult_shift :
      Dynamics.periodicMultiplier P.eval (m' : ℕ) (((P.eval^[k']) ((z : ℕ+ → ℂ) 1))) =
        Dynamics.periodicMultiplier P.eval (m' : ℕ) ((z : ℕ+ → ℂ) (zmodRep k' m j)) := by
    rw [hw0_eq, hrep_eq]
    exact (Dynamics.periodicMultiplier_iterate_eq hw0_per
      (fun r _ ↦ P.differentiableAt) s₀).symm
  have hprod :
      Dynamics.periodicMultiplier P.eval (m' : ℕ) ((z : ℕ+ → ℂ) (zmodRep k' m j)) =
        ∏ r ∈ Finset.range (m' : ℕ),
          deltaCoeff d (z : ℕ+ → ℂ) (zmodRep k' m (j - ((r + 1 : ℕ) : ZMod (m : ℕ)))) := by
    rw [Dynamics.periodicMultiplier_eq_prod (fun r _ ↦ P.differentiableAt),
      ← Finset.prod_range_reflect
        (fun r ↦ deriv P.eval ((P.eval^[r]) ((z : ℕ+ → ℂ) (zmodRep k' m j)))) (m' : ℕ)]
    refine Finset.prod_congr rfl fun r hr ↦ ?_
    rw [Finset.mem_range] at hr
    have hderiv : ∀ x : ℂ, deriv P.eval x = (d : ℂ) * x ^ (d - 1) := fun x ↦ by
      rw [(P.hasDerivAt x).deriv]
      exact eval_derivative_unicriticalPoly d ((z : ℕ+ → ℂ) 1) x
    rw [hderiv, deltaCoeff_pnat]
    congr 2
    suffices hwalk : ∀ (t : ℕ) (ht : t < (m' : ℕ)),
        (P.eval^[t]) ((z : ℕ+ → ℂ) (zmodRep k' m j)) =
          (z : ℕ+ → ℂ) (zmodRep k' m (j - (((m' : ℕ) - 1 - t + 1 : ℕ) : ZMod (m : ℕ)))) by
      have hw := hwalk ((m' : ℕ) - 1 - r) (by omega)
      rwa [show (m' : ℕ) - 1 - ((m' : ℕ) - 1 - r) + 1 = r + 1 by omega] at hw
    intro t
    induction t with
    | zero =>
      intro _
      rw [iterate_zero_apply, show (m' : ℕ) - 1 - 0 + 1 = (m' : ℕ) by have := m'.pos; omega]
      refine apply_eq_of_mem_preperSubspace_of_zmod_eq hex.mem_preperSubspace
        (le_zmodRep k' m j) (le_zmodRep k' m (j - ((m' : ℕ) : ZMod (m : ℕ)))) ?_
      have h1 : (((zmodRep k' m (j - ((m' : ℕ) : ZMod (m : ℕ))) : ℕ) : ZMod (m : ℕ))) =
          j - ((m' : ℕ) : ZMod (m : ℕ)) := natCast_zmodRep k' m _
      have h2 : (((zmodRep k' m j : ℕ) : ZMod (m : ℕ))) = j := natCast_zmodRep k' m j
      have hc1 := congrArg (ZMod.castHom hm_dvd (ZMod (m' : ℕ))) h1
      have hc2 := congrArg (ZMod.castHom hm_dvd (ZMod (m' : ℕ))) h2
      simp only [map_natCast, map_sub, ZMod.natCast_self, sub_zero] at hc1 hc2
      exact hc2.trans hc1.symm
    | succ t iht =>
      intro ht
      rw [iterate_succ_apply', iht (by omega)]
      let ja : ZMod (m : ℕ) := j - (((m' : ℕ) - 1 - t + 1 : ℕ) : ZMod (m : ℕ))
      let jb : ZMod (m : ℕ) := j - (((m' : ℕ) - 1 - (t + 1) + 1 : ℕ) : ZMod (m : ℕ))
      let a := zmodRep k' m ja
      let b := zmodRep k' m jb
      have ha_step : P.eval ((z : ℕ+ → ℂ) a) = (z : ℕ+ → ℂ) (a + 1) := by
        rw [hz_pnat a, hz_pnat (a + 1), PNat.add_coe, PNat.one_coe, iterate_succ_apply']
      change P.eval ((z : ℕ+ → ℂ) a) = (z : ℕ+ → ℂ) b
      rw [ha_step]
      refine apply_eq_of_mem_preperSubspace_of_zmod_eq hex.mem_preperSubspace
        (by rw [PNat.add_coe, PNat.one_coe]; change k' + 1 ≤ (zmodRep k' m ja : ℕ) + 1
            have := le_zmodRep k' m ja; omega)
        (le_zmodRep k' m jb) ?_
      have hsub_idx : (m' : ℕ) - 1 - t + 1 = ((m' : ℕ) - 1 - (t + 1) + 1) + 1 := by omega
      have hab : ((a + 1 : ℕ+) : ℕ) ≡ (b : ℕ) [MOD (m : ℕ)] := by
        rw [← ZMod.natCast_eq_natCast_iff, PNat.add_coe, PNat.one_coe, Nat.cast_add,
          Nat.cast_one]
        change ((a : ℕ) : ZMod (m : ℕ)) + 1 = ((b : ℕ) : ZMod (m : ℕ))
        dsimp only [a, b, ja, jb]
        rw [natCast_zmodRep, natCast_zmodRep, hsub_idx, Nat.cast_add, Nat.cast_one]
        ring
      have hab_m' : ((a + 1 : ℕ+) : ℕ) ≡ (b : ℕ) [MOD (m' : ℕ)] := hab.of_dvd hm_dvd
      rwa [← ZMod.natCast_eq_natCast_iff] at hab_m'
  have heq_final :
      Dynamics.periodicMultiplier P.eval (m' : ℕ) (((P.eval^[k']) ((z : ℕ+ → ℂ) 1))) =
        ∏ r ∈ Finset.range (m' : ℕ),
          deltaCoeff d (z : ℕ+ → ℂ) (zmodRep k' m (j - ((r + 1 : ℕ) : ZMod (m : ℕ)))) :=
    hmult_shift.trans hprod
  refine ⟨heq_final, ?_⟩
  rw [heq_final, Finset.prod_ne_zero_iff]
  intro r _
  rw [deltaCoeff_pnat_ne_zero_iff hd]
  exact fixedPt_apply_ne_zero_of_isSeqExactType_of_ne_zero hz hex hk' _

/-- Lemma 4.17: when $(k', m') \prec (k, m)$ with $k' \ne 0$, for every
$j \in \mathbb{Z}/m\mathbb{Z}$, $(L^*)^{m'} \beta_j = \lambda \beta_{j-m'}$ and
$(L^*)^m \beta_j = \lambda^{m/m'} \beta_j$. -/
theorem dualMap_moduliDerivLinear_pow_period_betaForm (d : ℕ) (β : ℂ) (hd : 2 ≤ d)
    (hβd : β ^ d = 1) (hβ1 : β ≠ 1) {k k' : ℕ} {m m' : ℕ+} {z : ↥(moduliSubspace β k m)}
    (hz : IsFixedPt (moduliMap d β hd hβd hβ1 k m) z)
    (hex : IsSeqExactType (z : ℕ+ → ℂ) k' m') (hk' : k' ≠ 0)
    (hlt : KochPairLT (k', m') (k, m)) (j : ZMod (m : ℕ)) :
    let lam := Dynamics.periodicMultiplier (unicriticalPoly d ((z : ℕ+ → ℂ) 1)).eval (m' : ℕ)
      (((unicriticalPoly d ((z : ℕ+ → ℂ) 1)).eval^[k]) ((z : ℕ+ → ℂ) 1))
    ((moduliDerivLinear d β hd hβd hβ1 k m z).dualMap ^ (m' : ℕ)) (betaForm β k m m' j) =
        lam • betaForm β k m m' (j - (m' : ℕ)) ∧
      ((moduliDerivLinear d β hd hβd hβ1 k m z).dualMap ^ (m : ℕ)) (betaForm β k m m' j) =
        (lam ^ ((m : ℕ) / (m' : ℕ))) • betaForm β k m m' j := by
  intro lam
  obtain ⟨hkeq, p, -, hp⟩ := kochPairLT_fst_eq_and_exists_mul hlt hk'
  subst hkeq
  have hm_dvd : (m' : ℕ) ∣ (m : ℕ) := ⟨p, hp⟩
  have hzP := hex.mem_preperSubspace
  let L := moduliDerivLinear d β hd hβd hβ1 k' m z
  have hiter : ∀ (n : ℕ) (j₀ : ZMod (m : ℕ)),
      (L.dualMap ^ n) (betaForm β k' m m' j₀) =
        (∏ r ∈ Finset.range n,
          deltaCoeff d (z : ℕ+ → ℂ) (zmodRep k' m (j₀ - ((r + 1 : ℕ) : ZMod (m : ℕ))))) •
          betaForm β k' m m' (j₀ - (n : ZMod (m : ℕ))) := by
    intro n
    induction n with
    | zero => intro j₀; simp
    | succ n ih =>
      intro j₀
      rw [pow_succ, mul_apply_eq_comp,
        dualMap_moduliDerivLinear_betaForm d β hd hβd hβ1 hm_dvd hzP j₀, map_smul,
        ih (j₀ - 1), smul_smul, Finset.prod_range_succ',
        mul_comm (∏ x ∈ Finset.range n, _)]
      congr 2
      · simp
      · refine Finset.prod_congr rfl fun r _ ↦ ?_
        refine congrArg (fun u ↦ deltaCoeff d (z : ℕ+ → ℂ) (zmodRep k' m u)) ?_
        push_cast
        ring
      · push_cast
        ring
  have hpart1 : (L.dualMap ^ (m' : ℕ)) (betaForm β k' m m' j) =
      lam • betaForm β k' m m' (j - (m' : ℕ)) := by
    rw [hiter (m' : ℕ) j, ← (periodicMultiplier_cycle_eq_prod_deltaCoeff hz hex hk' hlt j).1]
  refine ⟨hpart1, ?_⟩
  have hiter_mul : ∀ (q : ℕ) (j₀ : ZMod (m : ℕ)),
      (L.dualMap ^ (q * (m' : ℕ))) (betaForm β k' m m' j₀) =
        (lam ^ q) • betaForm β k' m m' (j₀ - ((q * (m' : ℕ) : ℕ) : ZMod (m : ℕ))) := by
    intro q
    induction q with
    | zero => intro j₀; simp
    | succ q ih =>
      intro j₀
      have h1 : (L.dualMap ^ ((q + 1) * (m' : ℕ))) (betaForm β k' m m' j₀) =
          (L.dualMap ^ (q * (m' : ℕ))) ((L.dualMap ^ (m' : ℕ)) (betaForm β k' m m' j₀)) := by
        rw [show (q + 1) * (m' : ℕ) = q * (m' : ℕ) + (m' : ℕ) by ring, pow_add,
          mul_apply_eq_comp]
      rw [h1, hiter (m' : ℕ) j₀,
        ← (periodicMultiplier_cycle_eq_prod_deltaCoeff hz hex hk' hlt j₀).1, map_smul,
        ih (j₀ - (m' : ℕ)), smul_smul, pow_succ']
      congr 2
      simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      ring
  have hp_div : (m : ℕ) / (m' : ℕ) = p := by
    rw [hp, Nat.mul_div_cancel_left _ m'.pos]
  have hp_comm : (m : ℕ) = p * (m' : ℕ) := by rw [hp, mul_comm]
  rw [hp_div, hp_comm, hiter_mul p j, ← hp_comm, ZMod.natCast_self, sub_zero]

private noncomputable def rootsOfUnityFinset (n : ℕ) : Finset ℂ :=
  ((Polynomial.X ^ n - 1 : ℂ[X]).roots).toFinset

private lemma mem_rootsOfUnityFinset_iff {n : ℕ} (hn : 1 ≤ n) {ζ : ℂ} :
    ζ ∈ rootsOfUnityFinset n ↔ ζ ^ n = 1 := by
  have hne : (Polynomial.X ^ n - 1 : ℂ[X]) ≠ 0 :=
    (Polynomial.monic_X_pow_sub_C 1 (by omega : n ≠ 0)).ne_zero
  rw [rootsOfUnityFinset, Multiset.mem_toFinset, Polynomial.mem_roots hne,
    Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_one, sub_eq_zero]

private lemma card_rootsOfUnityFinset {n : ℕ} (hn : 1 ≤ n) :
    (rootsOfUnityFinset n).card = n := by
  let P : ℂ[X] := Polynomial.X ^ n - 1
  have hdeg : P.natDegree = n := by
    dsimp only [P]
    rw [show (1 : ℂ[X]) = Polynomial.C 1 from rfl, Polynomial.natDegree_X_pow_sub_C]
  have hsplits : P.Splits := IsAlgClosed.splits P
  have hnodup : P.roots.Nodup := by
    have hsep : P.Separable := by
      dsimp only [P]
      rw [show (1 : ℂ[X]) = Polynomial.C 1 from rfl]
      exact Polynomial.separable_X_pow_sub_C 1 (Nat.cast_ne_zero.mpr (by omega : n ≠ 0))
        one_ne_zero
    exact Polynomial.nodup_roots hsep
  rw [rootsOfUnityFinset, Multiset.toFinset_card_of_nodup hnodup,
    hsplits.natDegree_eq_card_roots.symm, hdeg]

private lemma sum_rootsOfUnityFinset_inv_pow {n : ℕ} (hn : 1 ≤ n) {t : ℕ} (ht1 : 1 ≤ t)
    (htn : t < n) :
    ∑ ζ ∈ rootsOfUnityFinset n, ζ⁻¹ ^ t = 0 := by
  let Q : ℂ[X] := Polynomial.X ^ t - 1
  have hQ_ne : Q ≠ 0 := (Polynomial.monic_X_pow_sub_C 1 (by omega : t ≠ 0)).ne_zero
  have hQ_deg : Q.natDegree = t := by
    dsimp only [Q]
    rw [show (1 : ℂ[X]) = Polynomial.C 1 from rfl, Polynomial.natDegree_X_pow_sub_C]
  have hQ_card : Q.roots.toFinset.card ≤ t :=
    (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' Q).trans (by rw [hQ_deg]))
  have hlt_card : Q.roots.toFinset.card < (rootsOfUnityFinset n).card := by
    rw [card_rootsOfUnityFinset hn]; omega
  obtain ⟨ω, hωR, hωQ⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_card
  have hωn : ω ^ n = 1 := (mem_rootsOfUnityFinset_iff hn).mp hωR
  have hω0 : ω ≠ 0 := rootOfUnity_ne_zero hn hωn
  have hωt : ω ^ t ≠ 1 := by
    intro h1
    apply hωQ
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hQ_ne, Polynomial.IsRoot.def]
    simp [Q, h1]
  have hperm : ∑ ζ ∈ rootsOfUnityFinset n, (ω * ζ)⁻¹ ^ t =
      ∑ ζ ∈ rootsOfUnityFinset n, ζ⁻¹ ^ t := by
    refine Finset.sum_bij (fun ζ _ ↦ ω * ζ)
      (fun ζ hζ ↦ (mem_rootsOfUnityFinset_iff hn).mpr
        (by rw [mul_pow, hωn, (mem_rootsOfUnityFinset_iff hn).mp hζ, mul_one]))
      (fun ζ₁ _ ζ₂ _ h ↦ mul_left_cancel₀ hω0 h)
      (fun η hη ↦ ⟨ω⁻¹ * η, (mem_rootsOfUnityFinset_iff hn).mpr
        (by rw [mul_pow, inv_pow, hωn, inv_one, one_mul, (mem_rootsOfUnityFinset_iff hn).mp hη]),
        mul_inv_cancel_left₀ hω0 η⟩)
      (fun _ _ ↦ rfl)
  have hmul_sum : (ω⁻¹ ^ t) * (∑ ζ ∈ rootsOfUnityFinset n, ζ⁻¹ ^ t) =
      ∑ ζ ∈ rootsOfUnityFinset n, ζ⁻¹ ^ t := by
    rw [Finset.mul_sum, ← hperm]
    refine Finset.sum_congr rfl fun ζ _ ↦ ?_
    rw [mul_inv, mul_pow]
  have hωinv_t : ω⁻¹ ^ t ≠ 1 := by
    rw [inv_pow]
    exact inv_ne_one.mpr hωt
  have hfac : (1 - ω⁻¹ ^ t) * (∑ ζ ∈ rootsOfUnityFinset n, ζ⁻¹ ^ t) = 0 := by
    linear_combination -hmul_sum
  exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr (Ne.symm hωinv_t))

private lemma sum_range_mul_split {M : Type*} [AddCommMonoid M] (p a : ℕ) (_ha : 1 ≤ a)
    (f : ℕ → M) :
    ∑ t ∈ Finset.range (p * a), f t =
      ∑ r ∈ Finset.range a, ∑ q ∈ Finset.range p, f (q * a + r) := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih]
    simp_rw [Finset.sum_range_succ]
    rw [Finset.sum_add_distrib]

/-- Proposition 4.12 when $k' \ne 0$:
$\mathrm{Spec}(L^*|_{\mathcal{M}_{k,m'}^0}) =
\{\mu \in \mathbb{C} \mid \mu^m = \lambda^{m/m'} \wedge \mu^{m'} \ne \lambda\}$. -/
theorem hasEigenvalue_annihilatorDualDerivLinear_pos_iff (d : ℕ) (β : ℂ) (hd : 2 ≤ d)
    (hβd : β ^ d = 1) (hβ1 : β ≠ 1) {k k' : ℕ} {m m' : ℕ+}
    (hle : moduliSubspace β k' m' ≤ moduliSubspace β k m)
    (z' : ↥(moduliSubspace β k' m'))
    (hz : IsFixedPt (moduliMap d β hd hβd hβ1 k m) (Submodule.inclusion hle z'))
    (hex : IsSeqExactType (z' : ℕ+ → ℂ) k' m') (hk' : k' ≠ 0)
    (hlt : KochPairLT (k', m') (k, m)) (μ : ℂ) :
    Module.End.HasEigenvalue (annihilatorDualDerivLinear d β hd hβd hβ1 hle z') μ ↔
      μ ^ (m : ℕ) =
          Dynamics.periodicMultiplier (unicriticalPoly d ((z' : ℕ+ → ℂ) 1)).eval (m' : ℕ)
            (((unicriticalPoly d ((z' : ℕ+ → ℂ) 1)).eval^[k]) ((z' : ℕ+ → ℂ) 1)) ^
            ((m : ℕ) / (m' : ℕ)) ∧
        μ ^ (m' : ℕ) ≠
          Dynamics.periodicMultiplier (unicriticalPoly d ((z' : ℕ+ → ℂ) 1)).eval (m' : ℕ)
            (((unicriticalPoly d ((z' : ℕ+ → ℂ) 1)).eval^[k]) ((z' : ℕ+ → ℂ) 1)) := by
  have hβ0 : β ≠ 0 := rootOfUnity_ne_zero (by omega) hβd
  obtain ⟨hkeq, p, hp_pos, hp⟩ := kochPairLT_fst_eq_and_exists_mul hlt hk'
  subst hkeq
  have hp_comm : (m : ℕ) = p * (m' : ℕ) := by rw [hp, mul_comm]
  have hp_div : (m : ℕ) / (m' : ℕ) = p := by rw [hp, Nat.mul_div_cancel_left _ m'.pos]
  let z := Submodule.inclusion hle z'
  have hm_dvd : (m' : ℕ) ∣ (m : ℕ) := ⟨p, hp⟩
  have hz_coe : ((Submodule.inclusion hle z' : ↥(moduliSubspace β k' m)) : ℕ+ → ℂ) =
      (z' : ℕ+ → ℂ) := rfl
  let P := unicriticalPoly d ((z' : ℕ+ → ℂ) 1)
  let lam := Dynamics.periodicMultiplier P.eval (m' : ℕ) (((P.eval^[k']) ((z' : ℕ+ → ℂ) 1)))
  have hlam_def :
      Dynamics.periodicMultiplier P.eval (m' : ℕ) (((P.eval^[k']) ((z' : ℕ+ → ℂ) 1))) = lam :=
    rfl
  have hlam_ne : lam ≠ 0 := (periodicMultiplier_cycle_eq_prod_deltaCoeff hz hex hk' hlt 0).2
  obtain ⟨ν, hν⟩ := IsAlgClosed.exists_pow_nat_eq lam m'.pos
  have hν0 : ν ≠ 0 := fun h0 ↦ hlam_ne (by rw [← hν, h0, zero_pow m'.ne_zero])
  let L_ann := annihilatorDualDerivLinear d β hd hβd hβ1 hle z'
  let T : Module.End ℂ ↥(moduliAnnihilator β hle) := ν⁻¹ • L_ann
  have hbeta_mem : ∀ j : ZMod (m : ℕ), betaForm β k' m m' j ∈ moduliAnnihilator β hle := by
    intro j; rw [moduliAnnihilator_eq_span_betaForm hlt hk' hle]
    exact Submodule.subset_span ⟨j, rfl⟩
  let b : ZMod (m : ℕ) → ↥(moduliAnnihilator β hle) :=
    fun j ↦ ⟨betaForm β k' m m' j, hbeta_mem j⟩
  have hb_span : Submodule.span ℂ (Set.range b) = ⊤ := by
    rw [eq_top_iff]
    intro φ _
    have hφ_span : (φ : Module.Dual ℂ ↥(moduliSubspace β k' m)) ∈
        Submodule.span ℂ (Set.range (betaForm β k' m m')) :=
      (SetLike.ext_iff.mp (moduliAnnihilator_eq_span_betaForm hlt hk' hle) _).mp φ.2
    have hmap : Submodule.span ℂ (Set.range (betaForm β k' m m')) =
        Submodule.map (moduliAnnihilator β hle).subtype (Submodule.span ℂ (Set.range b)) := by
      rw [Submodule.map_span, ← Set.range_comp]; rfl
    rw [hmap, Submodule.mem_map] at hφ_span
    rcases hφ_span with ⟨ψ, hψ, hψ_eq⟩
    exact Subtype.ext hψ_eq ▸ hψ
  have hT_step : ∀ j : ZMod (m : ℕ),
      T (b j) = (ν⁻¹ * deltaCoeff d (z' : ℕ+ → ℂ) (zmodRep k' m (j - 1))) • b (j - 1) := by
    intro j
    apply Subtype.ext
    dsimp only [T, L_ann]
    rw [LinearMap.smul_apply, SetLike.val_smul, coe_annihilatorDualDerivLinear_apply,
      SetLike.val_smul]
    dsimp only [b]
    rw [dualMap_moduliDerivLinear_betaForm d β hd hβd hβ1 hm_dvd hex.mem_preperSubspace j,
      hz_coe, smul_smul]
  have hT_pow_m' : ∀ j : ZMod (m : ℕ), (T ^ (m' : ℕ)) (b j) = b (j - (m' : ℕ)) := by
    intro j
    apply Subtype.ext
    have hL_pow : (((L_ann ^ (m' : ℕ)) (b j) : ↥(moduliAnnihilator β hle)) :
          Module.Dual ℂ ↥(moduliSubspace β k' m)) =
        ((moduliDerivLinear d β hd hβd hβ1 k' m z).dualMap ^ (m' : ℕ))
          (betaForm β k' m m' j) := by
      induction (m' : ℕ) with
      | zero => simp [b]
      | succ n ihn =>
        rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp,
          coe_annihilatorDualDerivLinear_apply, ihn]
    dsimp only [T]
    rw [smul_pow, LinearMap.smul_apply, SetLike.val_smul, hL_pow,
      (dualMap_moduliDerivLinear_pow_period_betaForm d β hd hβd hβ1 hz hex hk' hlt j).1,
      hz_coe, hlam_def, smul_smul, inv_pow, hν, inv_mul_cancel₀ hlam_ne, one_smul]
  have hT_pow_mul : ∀ q : ℕ, (T ^ (q * (m' : ℕ))) (b 0) =
      b (- ((q * (m' : ℕ) : ℕ) : ZMod (m : ℕ))) := by
    intro q; induction q with
    | zero => simp
    | succ q ih =>
      rw [show (q + 1) * (m' : ℕ) = (m' : ℕ) + q * (m' : ℕ) by ring, pow_add,
        mul_apply_eq_comp, ih, hT_pow_m']
      congr 1; rw [Nat.cast_add, Nat.cast_mul]; ring
  have hsum_q : ∑ q ∈ Finset.range p, (T ^ (q * (m' : ℕ))) (b 0) = 0 := by
    apply Subtype.ext
    rw [Submodule.coe_sum, Submodule.coe_zero]
    simp_rw [hT_pow_mul]
    dsimp only [b]
    simp_rw [betaForm_def]
    rw [Finset.sum_sub_distrib, sub_eq_zero]
    have hp_zero : (((p * (m' : ℕ) : ℕ) : ZMod (m : ℕ))) = 0 := by
      rw [← hp_comm, ZMod.natCast_self]
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0) with ⟨s, rfl⟩
    rw [Finset.sum_range_succ, Finset.sum_range_succ']
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun q _ ↦ ?_) ?_
    · congr 2; push_cast; ring
    · congr 2; push_cast at hp_zero ⊢
      simp only [zero_mul, neg_zero, zero_add]
      linear_combination -hp_zero
  have hsum_T_b0 : ∑ t ∈ Finset.range (m : ℕ), (T ^ t) (b 0) = 0 := by
    rw [show Finset.range (m : ℕ) = Finset.range (p * (m' : ℕ)) by rw [hp_comm],
      sum_range_mul_split p (m' : ℕ) m'.pos]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    have hcomm : ∑ q ∈ Finset.range p, (T ^ (q * (m' : ℕ) + r)) (b 0) =
        (T ^ r) (∑ q ∈ Finset.range p, (T ^ (q * (m' : ℕ))) (b 0)) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [add_comm, pow_add, mul_apply_eq_comp]
    rw [hcomm, hsum_q, map_zero]
  have hT_pow_b0 : ∀ t : ℕ,
      ∃ c : ℂ, c ≠ 0 ∧ (T ^ t) (b 0) = c • b (- (t : ZMod (m : ℕ))) := by
    intro t; induction t with
    | zero => exact ⟨1, one_ne_zero, by simp⟩
    | succ t iht =>
      rcases iht with ⟨c, hc0, hct⟩
      rw [pow_succ', mul_apply_eq_comp, hct, map_smul, hT_step, smul_smul]
      refine ⟨c * (ν⁻¹ * deltaCoeff d (z' : ℕ+ → ℂ)
          (zmodRep k' m (- (t : ZMod (m : ℕ)) - 1))), ?_, ?_⟩
      · refine mul_ne_zero hc0 (mul_ne_zero (inv_ne_zero hν0) ?_)
        rw [deltaCoeff_pnat_ne_zero_iff hd]
        exact fixedPt_apply_ne_zero_of_isSeqExactType_of_ne_zero hz hex hk' _
      · congr 1; exact congrArg b (by rw [Nat.cast_add, Nat.cast_one]; ring)
  have hT_gen :
      Submodule.span ℂ (Set.range fun t : Fin (m : ℕ) ↦ (T ^ (t : ℕ)) (b 0)) = ⊤ := by
    rw [eq_top_iff, ← hb_span, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    have : NeZero (m : ℕ) := ⟨m.ne_zero⟩
    let t : Fin (m : ℕ) := ⟨(-j).val, ZMod.val_lt (-j)⟩
    have htj : - ((t : ℕ) : ZMod (m : ℕ)) = j := by
      dsimp only [t]; rw [ZMod.natCast_zmod_val, neg_neg]
    rcases hT_pow_b0 (t : ℕ) with ⟨c, hc0, hct⟩
    rw [htj] at hct
    have hspan : (T ^ (t : ℕ)) (b 0) ∈
        Submodule.span ℂ (Set.range fun s : Fin (m : ℕ) ↦ (T ^ (s : ℕ)) (b 0)) :=
      Submodule.subset_span ⟨t, rfl⟩
    have hsmul := Submodule.smul_mem _ c⁻¹ hspan
    rwa [hct, inv_smul_smul₀ hc0] at hsmul
  have hsum_T : ∑ t ∈ Finset.range (m : ℕ), T ^ t = 0 := by
    refine LinearMap.ext fun φ ↦ ?_
    rw [LinearMap.zero_apply]
    have hφ_mem :
        φ ∈ Submodule.span ℂ (Set.range fun t : Fin (m : ℕ) ↦ (T ^ (t : ℕ)) (b 0)) := by
      rw [hT_gen]; exact Submodule.mem_top
    induction hφ_mem using Submodule.span_induction with
    | mem y hy =>
      rcases hy with ⟨s, rfl⟩
      rw [LinearMap.sum_apply]
      have hcomm : ∑ t ∈ Finset.range (m : ℕ), (T ^ t) ((T ^ (s : ℕ)) (b 0)) =
          (T ^ (s : ℕ)) (∑ t ∈ Finset.range (m : ℕ), (T ^ t) (b 0)) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [← mul_apply_eq_comp, ← pow_add, add_comm, pow_add, mul_apply_eq_comp]
      rw [hcomm, hsum_T_b0, map_zero]
    | zero => simp
    | add u w _ _ ihu ihw => rw [map_add, ihu, ihw, add_zero]
    | smul c u _ ihu => rw [map_smul, ihu, smul_zero]
  have hT_pow_m : T ^ (m : ℕ) = 1 := by
    have hgeom : ∀ n : ℕ, (T - 1) * (∑ t ∈ Finset.range n, T ^ t) = T ^ n - 1 := by
      intro n; induction n with
      | zero => simp
      | succ n ihn =>
        rw [Finset.sum_range_succ, mul_add, ihn, sub_mul, one_mul, ← pow_succ']
        abel
    have hg := hgeom (m : ℕ)
    rw [hsum_T, mul_zero] at hg
    exact sub_eq_zero.mp hg.symm
  let H : ℂ → Module.End ℂ ↥(moduliAnnihilator β hle) :=
    fun ζ ↦ ((m : ℂ)⁻¹) • ∑ t ∈ Finset.range (m : ℕ), (ζ⁻¹ ^ t) • T ^ t
  have hH_comm_T : ∀ ζ : ℂ, H ζ * T = T * H ζ := fun ζ ↦ by
    dsimp only [H]
    rw [smul_mul_assoc]
    conv_rhs => rw [mul_smul_comm]
    refine congrArg _ ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [smul_mul_assoc]
    conv_rhs => rw [mul_smul_comm]
    rw [← pow_succ, ← pow_succ']
  have hH_mul_T : ∀ {ζ : ℂ}, ζ ^ (m : ℕ) = 1 → T * H ζ = ζ • H ζ := by
    intro ζ hζm
    have hζ0 : ζ ≠ 0 := rootOfUnity_ne_zero m.pos hζm
    dsimp only [H]
    rw [mul_smul_comm]
    have hterm : ∑ t ∈ Finset.range (m : ℕ), T * ((ζ⁻¹ ^ t) • T ^ t) =
        ζ • ∑ t ∈ Finset.range (m : ℕ), (ζ⁻¹ ^ t) • T ^ t := by
      rw [Finset.smul_sum]
      have h1 : ∑ t ∈ Finset.range (m : ℕ), T * ((ζ⁻¹ ^ t) • T ^ t) =
          ∑ t ∈ Finset.range (m : ℕ), (ζ⁻¹ ^ t) • T ^ (t + 1) :=
        Finset.sum_congr rfl fun t _ ↦ by
          calc T * ((ζ⁻¹ ^ t) • T ^ t) = (ζ⁻¹ ^ t) • (T * T ^ t) := mul_smul_comm _ _ _
            _ = (ζ⁻¹ ^ t) • T ^ (t + 1) := by rw [← pow_succ']
      rw [h1]
      obtain ⟨n, hn⟩ : ∃ n, (m : ℕ) = n + 1 := ⟨(m : ℕ) - 1, by have := m.pos; omega⟩
      have hζ_inv_n : ζ⁻¹ ^ n = ζ := by
        calc ζ⁻¹ ^ n = ζ * (ζ⁻¹ * ζ⁻¹ ^ n) := by rw [← mul_assoc, mul_inv_cancel₀ hζ0, one_mul]
          _ = ζ * (ζ ^ (m : ℕ))⁻¹ := by rw [← pow_succ', ← hn, inv_pow]
          _ = ζ := by rw [hζm, inv_one, mul_one]
      rw [hn, Finset.sum_range_succ, Finset.sum_range_succ', ← hn, hT_pow_m, hζ_inv_n,
        pow_zero, one_smul, pow_zero]
      congr 1
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      have hsc : ζ * ζ⁻¹ ^ (t + 1) = ζ⁻¹ ^ t := by
        rw [pow_succ', ← mul_assoc, mul_inv_cancel₀ hζ0, one_mul]
      rw [smul_smul, hsc]
    rw [Finset.mul_sum, hterm, smul_comm]
  have hH_eig : ∀ {ζ : ℂ} {φ : ↥(moduliAnnihilator β hle)},
      ζ ^ (m : ℕ) = 1 → φ ∈ T.eigenspace ζ → H ζ φ = φ := by
    intro ζ φ hζm hφ
    dsimp only [H]; rw [LinearMap.smul_apply, LinearMap.sum_apply]
    have hζ0 : ζ ≠ 0 := rootOfUnity_ne_zero m.pos hζm
    have hterm : ∑ t ∈ Finset.range (m : ℕ), ((ζ⁻¹ ^ t) • T ^ t) φ = (m : ℂ) • φ := by
      have each : ∀ t ∈ Finset.range (m : ℕ), ((ζ⁻¹ ^ t) • T ^ t) φ = φ := fun t _ ↦ by
        rw [LinearMap.smul_apply, end_pow_apply_of_mem_eigenspace hφ t, smul_smul, ← mul_pow,
          inv_mul_cancel₀ hζ0, one_pow, one_smul]
      rw [Finset.sum_congr rfl each, Finset.sum_const, Finset.card_range,
        ← Nat.cast_smul_eq_nsmul ℂ]
    rw [hterm, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr m.ne_zero), one_smul]
  have hH_vanish : ∀ {ζ : ℂ}, ζ ^ (m' : ℕ) = 1 → H ζ = 0 := by
    intro ζ hζm'
    have hHb0 : H ζ (b 0) = 0 := by
      dsimp only [H]
      rw [LinearMap.smul_apply, LinearMap.sum_apply, smul_eq_zero]
      right
      rw [show Finset.range (m : ℕ) = Finset.range (p * (m' : ℕ)) by rw [hp_comm],
        sum_range_mul_split p (m' : ℕ) m'.pos]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      have hterm :
          ∑ q ∈ Finset.range p,
              ((ζ⁻¹ ^ (q * (m' : ℕ) + r)) • T ^ (q * (m' : ℕ) + r)) (b 0) =
            ((ζ⁻¹ ^ r) • (T ^ r)) (∑ q ∈ Finset.range p, (T ^ (q * (m' : ℕ))) (b 0)) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        rw [LinearMap.smul_apply, LinearMap.smul_apply, pow_add, mul_comm q (m' : ℕ), pow_mul,
          inv_pow, hζm', inv_one, one_pow, one_mul, add_comm, pow_add, mul_apply_eq_comp]
      rw [hterm, hsum_q, map_zero]
    ext φ
    have hφ_mem :
        φ ∈ Submodule.span ℂ (Set.range fun t : Fin (m : ℕ) ↦ (T ^ (t : ℕ)) (b 0)) := by
      rw [hT_gen]; exact Submodule.mem_top
    induction hφ_mem using Submodule.span_induction with
    | mem y hy =>
      rcases hy with ⟨s, rfl⟩
      rw [LinearMap.zero_apply]
      have hcomm : ∀ t : ℕ, H ζ ((T ^ t) (b 0)) = (T ^ t) (H ζ (b 0)) := by
        intro t; induction t with
        | zero => rfl
        | succ t iht =>
          calc H ζ ((T ^ (t + 1)) (b 0))
              = (H ζ * T) ((T ^ t) (b 0)) := by rw [pow_succ', mul_apply_eq_comp]; rfl
            _ = T (H ζ ((T ^ t) (b 0))) := by rw [hH_comm_T ζ]; rfl
            _ = (T ^ (t + 1)) (H ζ (b 0)) := by rw [iht, pow_succ', mul_apply_eq_comp]
      rw [hcomm (s : ℕ), hHb0, map_zero]
    | zero => simp
    | add u w _ _ ihu ihw => simp [ihu, ihw]
    | smul c u _ ihu => simp [ihu]
  have hsum_H : ∑ ζ ∈ (rootsOfUnityFinset (m : ℕ)).erase 1, H ζ = 1 := by
    have h1_mem : (1 : ℂ) ∈ rootsOfUnityFinset (m : ℕ) :=
      (mem_rootsOfUnityFinset_iff m.pos).mpr (one_pow _)
    have hadd := Finset.add_sum_erase (rootsOfUnityFinset (m : ℕ)) H h1_mem
    rw [hH_vanish (one_pow _), zero_add] at hadd
    rw [hadd]
    dsimp only [H]; rw [← Finset.smul_sum, Finset.sum_comm]; simp_rw [← Finset.sum_smul]
    rcases Nat.exists_eq_succ_of_ne_zero m.ne_zero with ⟨n, hn⟩
    rw [hn, Finset.sum_range_succ', pow_zero]
    have hrest : ∑ x ∈ Finset.range n,
        (∑ y ∈ rootsOfUnityFinset (n + 1), y⁻¹ ^ (x + 1)) • T ^ (x + 1) = 0 := by
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      rw [Finset.mem_range] at hx
      rw [sum_rootsOfUnityFinset_inv_pow (by omega) (by omega) (by omega), zero_smul]
    rw [hrest, zero_add, ← hn]
    have hzero_term : ∑ y ∈ rootsOfUnityFinset (m : ℕ), y⁻¹ ^ 0 = (m : ℂ) := by
      simp [card_rootsOfUnityFinset m.pos]
    rw [hzero_term, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr m.ne_zero), one_smul]
  have hfinrank_eig_le : ∀ {ζ : ℂ}, ζ ^ (m : ℕ) = 1 →
      Module.finrank ℂ (T.eigenspace ζ) ≤ 1 := by
    intro ζ hζm
    have hle_span : T.eigenspace ζ ≤ Submodule.span ℂ {H ζ (b 0)} := by
      intro φ hφ
      rw [← hH_eig hζm hφ]; clear hφ
      have hφ_mem :
          φ ∈ Submodule.span ℂ (Set.range fun t : Fin (m : ℕ) ↦ (T ^ (t : ℕ)) (b 0)) := by
        rw [hT_gen]; exact Submodule.mem_top
      induction hφ_mem using Submodule.span_induction with
      | mem y hy =>
        rcases hy with ⟨s, rfl⟩
        have hH_pow : ∀ t : ℕ, H ζ ((T ^ t) (b 0)) = (ζ ^ t) • H ζ (b 0) := by
          intro t; induction t with
          | zero => simp
          | succ t iht =>
            calc H ζ ((T ^ (t + 1)) (b 0))
                = (H ζ * T) ((T ^ t) (b 0)) := by rw [pow_succ', mul_apply_eq_comp]; rfl
              _ = T (H ζ ((T ^ t) (b 0))) := by rw [hH_comm_T ζ]; rfl
              _ = (ζ ^ t) • ((T * H ζ) (b 0)) := by rw [iht, map_smul]; rfl
              _ = (ζ ^ (t + 1)) • H ζ (b 0) := by
                rw [hH_mul_T hζm, LinearMap.smul_apply, smul_smul, ← pow_succ]
        rw [hH_pow (s : ℕ)]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
      | zero => simp
      | add u w _ _ ihu ihw => rw [map_add]; exact Submodule.add_mem _ ihu ihw
      | smul c u _ ihu => rw [map_smul]; exact Submodule.smul_mem _ c ihu
    by_cases h0 : H ζ (b 0) = 0
    · rw [h0, Submodule.span_zero_singleton, le_bot_iff] at hle_span
      rw [hle_span, finrank_bot]; exact zero_le_one
    · exact (Submodule.finrank_mono hle_span).trans (finrank_span_singleton h0).le
  let S' : Finset ℂ := (rootsOfUnityFinset (m : ℕ)).filter fun ζ ↦ ζ ^ (m' : ℕ) ≠ 1
  have hS'_card : S'.card = (m : ℕ) - (m' : ℕ) := by
    have hsub : rootsOfUnityFinset (m' : ℕ) ⊆ rootsOfUnityFinset (m : ℕ) := by
      intro ζ hζ
      rw [mem_rootsOfUnityFinset_iff m.pos]; rw [mem_rootsOfUnityFinset_iff m'.pos] at hζ
      rw [hp, pow_mul, hζ, one_pow]
    have hsdiff : S' = rootsOfUnityFinset (m : ℕ) \ rootsOfUnityFinset (m' : ℕ) := by
      ext ζ; simp [S', mem_rootsOfUnityFinset_iff m.pos, mem_rootsOfUnityFinset_iff m'.pos]
    rw [hsdiff, Finset.card_sdiff_of_subset hsub, card_rootsOfUnityFinset m.pos,
      card_rootsOfUnityFinset m'.pos]
  classical
  let E : Finset ℂ := S'.filter fun ζ ↦ T.HasEigenvalue ζ
  have hE_top : ⨆ ζ ∈ E, T.eigenspace ζ = ⊤ := by
    rw [eq_top_iff]; intro φ _
    have hdecomp : φ = ∑ ζ ∈ (rootsOfUnityFinset (m : ℕ)).erase 1, H ζ φ := by
      have := congrArg (fun f : Module.End ℂ _ ↦ f φ) hsum_H
      simpa using this.symm
    rw [hdecomp]
    refine Submodule.sum_mem _ fun ζ hζ ↦ ?_
    have hζm : ζ ^ (m : ℕ) = 1 :=
      (mem_rootsOfUnityFinset_iff m.pos).mp (Finset.mem_of_mem_erase hζ)
    by_cases hH0 : H ζ φ = 0
    · rw [hH0]; exact Submodule.zero_mem _
    · have hζm' : ζ ^ (m' : ℕ) ≠ 1 := fun h1 ↦ hH0 (by rw [hH_vanish h1, LinearMap.zero_apply])
      have hζ_eig : H ζ φ ∈ T.eigenspace ζ := by
        rw [Module.End.mem_eigenspace_iff, ← mul_apply_eq_comp, hH_mul_T hζm,
          LinearMap.smul_apply]
      have hζ_has : T.HasEigenvalue ζ := Module.End.hasEigenvalue_of_hasEigenvector ⟨hζ_eig, hH0⟩
      have hζE : ζ ∈ E := by simp [E, S', mem_rootsOfUnityFinset_iff m.pos, hζm, hζm', hζ_has]
      exact Submodule.mem_iSup_of_mem ζ (Submodule.mem_iSup_of_mem hζE hζ_eig)
  have hE_le : (m : ℕ) - (m' : ℕ) ≤ E.card := by
    have hfin : Module.finrank ℂ ↥(moduliAnnihilator β hle) = (m : ℕ) - (m' : ℕ) := by
      rw [finrank_moduliAnnihilator hβ0 hle]; have := m'.pos; have := m.pos; omega
    rw [← hfin]
    have htop_fin : Module.finrank ℂ ↥(⨆ ζ ∈ E, T.eigenspace ζ) =
        Module.finrank ℂ ↥(moduliAnnihilator β hle) := by rw [hE_top, finrank_top]
    rw [← htop_fin]
    have hsubadd : ∀ F : Finset ℂ, (∀ ζ ∈ F, T.HasEigenvalue ζ ∧ ζ ^ (m : ℕ) = 1) →
        Module.finrank ℂ ↥(⨆ ζ ∈ F, T.eigenspace ζ) ≤ F.card := by
      intro F; induction F using Finset.induction_on with
      | empty => simp
      | @insert a F ha ih =>
        intro hF
        rw [Finset.iSup_insert, Finset.card_insert_of_notMem ha]
        have hle1 := Submodule.finrank_sup_add_finrank_inf_eq (T.eigenspace a)
          (⨆ ζ ∈ F, T.eigenspace ζ)
        have ha_fin : Module.finrank ℂ (T.eigenspace a) ≤ 1 :=
          hfinrank_eig_le (hF a (Finset.mem_insert_self a F)).2
        have hF_fin := ih fun ζ hζ ↦ hF ζ (Finset.mem_insert_of_mem hζ)
        omega
    exact hsubadd E fun ζ hζ ↦ by
      simp only [E, S', Finset.mem_filter, mem_rootsOfUnityFinset_iff m.pos] at hζ
      exact ⟨hζ.2, hζ.1.1⟩
  have hE_eq_S' : E = S' :=
    Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (hS'_card ▸ hE_le)
  have hT_cond : ∀ ζ : ℂ, T.HasEigenvalue ζ → ζ ^ (m : ℕ) = 1 ∧ ζ ^ (m' : ℕ) ≠ 1 := by
    intro ζ h; refine ⟨?_, ?_⟩
    · rcases h.exists_hasEigenvector with ⟨φ, hφ_eig, hφ0⟩
      have hpow := end_pow_apply_of_mem_eigenspace hφ_eig (m : ℕ)
      rw [hT_pow_m, one_apply_eq_self] at hpow
      have hfac : (ζ ^ (m : ℕ) - 1) • φ = 0 := by rw [sub_smul, one_smul, ← hpow, sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp hfac).resolve_right hφ0)
    · intro h1; rcases h.exists_hasEigenvector with ⟨φ, hφ_eig, hφ0⟩
      have hζm : ζ ^ (m : ℕ) = 1 := by rw [hp, pow_mul, h1, one_pow]
      have hHφ := hH_eig hζm hφ_eig
      rw [hH_vanish h1, LinearMap.zero_apply] at hHφ; exact hφ0 hHφ.symm
  have hmem_E : ∀ ζ : ℂ, ζ ∈ E ↔ T.HasEigenvalue ζ := fun ζ ↦ by
    simp only [E, S', Finset.mem_filter, mem_rootsOfUnityFinset_iff m.pos]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hT_cond ζ h, h⟩⟩
  have hT_eig_iff : ∀ ζ : ℂ, T.HasEigenvalue ζ ↔ ζ ^ (m : ℕ) = 1 ∧ ζ ^ (m' : ℕ) ≠ 1 := by
    intro ζ; rw [← hmem_E ζ, hE_eq_S']; simp [S', mem_rootsOfUnityFinset_iff m.pos]
  have hL_eig_iff : L_ann.HasEigenvalue μ ↔ T.HasEigenvalue (ν⁻¹ * μ) := by
    have heig_eq : L_ann.eigenspace μ = T.eigenspace (ν⁻¹ * μ) := by
      ext φ
      simp only [T, Module.End.mem_eigenspace_iff, LinearMap.smul_apply]
      constructor
      · intro h; rw [h, smul_smul]
      · intro h
        have := congrArg (fun ψ ↦ ν • ψ) h
        simp only [smul_smul, mul_inv_cancel₀ hν0, one_smul, ← mul_assoc, one_mul] at this
        exact this
    rw [Module.End.hasEigenvalue_iff, Module.End.hasEigenvalue_iff, heig_eq]
  rw [hL_eig_iff, hT_eig_iff, hp_div]
  have hνm_eq : ν ^ (m : ℕ) = lam ^ p := by rw [hp_comm, mul_comm p, pow_mul, hν]
  rw [mul_pow, inv_pow, hνm_eq, inv_mul_eq_one₀ (pow_ne_zero p hlam_ne),
    mul_pow, inv_pow, hν, ne_eq, inv_mul_eq_one₀ hlam_ne]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.symm, Ne.symm h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1.symm, Ne.symm h2⟩⟩

/-- Proposition 4.12 (`\label{prop: eigenvalue inside}`): complete characterization of
$\mathrm{Spec}(L^*|_{\mathcal{M}_{k',m'}^0})$ for any fixed point
$\mathbf{z} \in \mathcal{M}_{k,m}$ of exact type $(k', m') \prec (k, m)$. -/
theorem hasEigenvalue_annihilatorDualDerivLinear_iff (d : ℕ) (β : ℂ) (hd : 2 ≤ d)
    (hβd : β ^ d = 1) (hβ1 : β ≠ 1) {k k' : ℕ} {m m' : ℕ+}
    (hle : moduliSubspace β k' m' ≤ moduliSubspace β k m)
    (z' : ↥(moduliSubspace β k' m'))
    (hz : IsFixedPt (moduliMap d β hd hβd hβ1 k m) (Submodule.inclusion hle z'))
    (hex : IsSeqExactType (z' : ℕ+ → ℂ) k' m')
    (hlt : KochPairLT (k', m') (k, m)) (μ : ℂ) :
    Module.End.HasEigenvalue (annihilatorDualDerivLinear d β hd hβd hβ1 hle z') μ ↔
      if k' = 0 then μ = 0
      else
        μ ^ (m : ℕ) =
            Dynamics.periodicMultiplier (unicriticalPoly d ((z' : ℕ+ → ℂ) 1)).eval (m' : ℕ)
              (((unicriticalPoly d ((z' : ℕ+ → ℂ) 1)).eval^[k']) ((z' : ℕ+ → ℂ) 1)) ^
              ((m : ℕ) / (m' : ℕ)) ∧
          μ ^ (m' : ℕ) ≠
            Dynamics.periodicMultiplier (unicriticalPoly d ((z' : ℕ+ → ℂ) 1)).eval (m' : ℕ)
              (((unicriticalPoly d ((z' : ℕ+ → ℂ) 1)).eval^[k']) ((z' : ℕ+ → ℂ) 1)) := by
  split_ifs with hk0
  · subst hk0
    exact hasEigenvalue_annihilatorDualDerivLinear_zero_iff d β hd hβd hβ1 hlt hle z' μ
  · obtain ⟨hkeq, -⟩ := kochPairLT_fst_eq_and_exists_mul hlt hk0
    subst hkeq
    exact hasEigenvalue_annihilatorDualDerivLinear_pos_iff d β hd hβd hβ1 hle z' hz hex hk0
      hlt μ

end PreperiodicCase

end Papers.arxiv_2110_09340

end
