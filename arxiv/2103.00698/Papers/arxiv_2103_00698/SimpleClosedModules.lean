module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shigeru Kuroda, Tran Giang Nam, "Anick type
   automorphisms and new irreducible representations of Leavitt path algebras",
   arXiv:2103.00698v1, https://arxiv.org/abs/2103.00698v1, DOI: https://doi.org/10.4171/jncg/489.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.SimpleModule.Basic
public import Papers.arxiv_2103_00698.ChenModules
public import Papers.arxiv_2103_00698.SimpleClosedBasis

import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# Simple Modules $S^f_c$, Endomorphism Algebras, and Classification (`arXiv:2103.00698`)

Formalizes Theorem 3.2 (`\label{Rangmod}`, lines 398–441) and Remark 3.3(1)–(2) (lines 445–451)
of `arXiv:2103.00698` for the simple left $L_K(E)$-modules $S^f_c$ associated to a simple closed
path $c$ and an irreducible polynomial $f \in \mathrm{Irr}(K[x])$ with $f(0) = 1$.

## Main declarations

* `Papers.«arxiv-2103.00698».ghostPath_smul_distinctRay_sum_eq_zero`,
  `Papers.«arxiv-2103.00698».ghostPath_smul_distinctRay_sum_eq_term`: ray-projection isolation.
* `Papers.«arxiv-2103.00698».isSimpleModule_simpleClosedModule`,
  `Papers.«arxiv-2103.00698».isSimpleModule_simpleClosedModule_unital`: simplicity of $S^f_c$
  (Theorem 3.2(1)).
* `Papers.«arxiv-2103.00698».simpleClosedQuotEquiv`,
  `Papers.«arxiv-2103.00698».simpleClosedUnitalQuotEquiv`: $S^f_c \cong L_K(E)v / L_K(E)f(c)$
  (Theorem 3.2(1)).
* `Papers.«arxiv-2103.00698».simpleClosedEndAlgEquiv`,
  `Papers.«arxiv-2103.00698».simpleClosedUnitalEndAlgEquiv`:
  $\mathrm{End}_{L_K(E)}(S^f_c) \cong K[x]/(f)$ (Theorem 3.2(1)).
* `Papers.«arxiv-2103.00698».simpleClosedModuleEquivOfIsCyclicRotation`,
  `Papers.«arxiv-2103.00698».nonempty_simpleClosedModule_linearEquiv_iff`,
  `Papers.«arxiv-2103.00698».nonempty_simpleClosedModule_unitalLinearEquiv_iff`:
  isomorphism classification $S^f_c \cong S^g_d \iff f = g \land c^\infty \sim d^\infty$
  (Theorem 3.2(2)).
* `Papers.«arxiv-2103.00698».nonempty_simpleClosedModule_linearEquiv_iff_cyclicRotationSetoid`,
  `Papers.«arxiv-2103.00698».simpleClosedOneSubXEquivChen`,
  `Papers.«arxiv-2103.00698».simpleClosedQuotientOneSubXEquivChen`: Remark 3.3(1)–(2).
-/

public section

universe u v w

namespace Papers.arxiv_2103_00698

open Quiver Quiver.RowFiniteLeavittPathAlgebra Polynomial

/-! ### 1. Ray-projection isolation for distinct-ray sums -/

section RayProjection
variable {K : Type w} [CommRing K] {V : Type u} [Quiver.{v} V]

private theorem ghostPath_mul_rayTerm_eq {v₁ v₂ w : V} {c₁ : Path v₁ v₁} {c₂ : Path v₂ v₂}
    (f : Polynomial K) (μ₀ : Path w v₁) (β : Σ u : V, Path u v₂) (p : Polynomial K) (l m : ℕ) :
    (ghostPath (k := K) (μ₀.comp (c₁.loopPow l)) : LPAUnitization K V) •
      (((realPath (k := K) β.2 * evalClosedPathVal K c₂ p :
        RowFiniteLeavittPathAlgebra K V) : LPAUnitization K V) • simpleClosedGen K c₂ f) =
      ((ghostPath (k := K) (μ₀.comp (c₁.loopPow l)) * realPath (β.2.comp (c₂.loopPow m)) *
        evalClosedPathVal K c₂ (p * tailPoly f ^ m) : RowFiniteLeavittPathAlgebra K V) :
        LPAUnitization K V) • simpleClosedGen K c₂ f := by
  conv_lhs => rhs; rhs; rw [simpleClosedGen_eq_loopPow_tailPoly c₂ f m]
  rw [← Unitization.inr_mul, ← mul_smul, ← Unitization.inr_mul, ← mul_smul, ← Unitization.inr_mul]
  congr 2; rw [realPath_comp, evalClosedPathVal_mul]; simp only [mul_assoc]
  have hcomm : evalClosedPathVal K c₂ p * realPath (c₂.loopPow m) =
      realPath (c₂.loopPow m) * evalClosedPathVal K c₂ p := by
    rw [← evalClosedPathVal_X_pow c₂ m, ← evalClosedPathVal_mul, ← evalClosedPathVal_mul, mul_comm]
  rw [← mul_assoc (evalClosedPathVal K c₂ p), hcomm]; simp only [mul_assoc]

private theorem ghostPath_comp_loopPow_smul_single_eq_zero {v₁ v₂ w : V} {c₁ : Path v₁ v₁}
    (hc₁ : 0 < c₁.length) {c₂ : Path v₂ v₂} (hc₂ : 0 < c₂.length) (f : Polynomial K)
    {μ₀ : Path w v₁} {β : Σ u : V, Path u v₂} (p : Polynomial K)
    (hne : prependPeriodicRay c₁ hc₁ ⟨w, μ₀⟩ ≠ prependPeriodicRay c₂ hc₂ β) :
    ∃ L : ℕ, ∀ l : ℕ, L ≤ l →
      (ghostPath (k := K) (μ₀.comp (c₁.loopPow l)) : LPAUnitization K V) •
        (((realPath (k := K) β.2 * evalClosedPathVal K c₂ p :
          RowFiniteLeavittPathAlgebra K V) : LPAUnitization K V) • simpleClosedGen K c₂ f) = 0 := by
  have hpref {v : V} (c : Path v v) (hc : 0 < c.length) (γ : Σ u : V, Path u v) (k : ℕ) :
      ((prependPeriodicRay c hc γ).prefixPath (γ.2.length + k * c.length)).toTotalList =
        (γ.2.comp (c.loopPow k)).toTotalList := by
    let δ := c.periodicInfinitePath hc
    have hdrop : (prependPeriodicRay c hc γ).drop γ.2.length = δ := by
      simpa [prependPeriodicRay_def, Path.length_cast] using InfinitePath.drop_length_prependPath
        δ (γ.2.cast rfl (Path.periodicInfinitePath_vertex_zero c hc).symm)
    have hpre : ((prependPeriodicRay c hc γ).prefixPath γ.2.length).toTotalList =
        γ.2.toTotalList := by
      have htot := congrArg Path.toTotalList (InfinitePath.prefixPath_length_prependPath
        δ (γ.2.cast rfl (Path.periodicInfinitePath_vertex_zero c hc).symm))
      rw [prependPeriodicRay_def]
      rwa [Path.toTotalList_cast, Path.toTotalList_cast, Path.length_cast] at htot
    have hγ_pow : (δ.prefixPath (k * c.length)).toTotalList = (c.loopPow k).toTotalList := by
      have htot := congrArg Path.toTotalList
        (InfinitePath.prefixPath_mul_eq_loopPow (Path.drop_length_periodicInfinitePath c hc) k)
      rw [Path.toTotalList_loopPow, Path.toTotalList_cast, Path.toTotalList_cast,
        Path.toTotalList_prefixPath_periodicInfinitePath c hc, ← Path.toTotalList_loopPow] at htot
      exact htot.symm
    rw [InfinitePath.toTotalList_prefixPath_add, hdrop, hpre, hγ_pow, Path.toTotalList_comp]
  obtain ⟨N, hN⟩ := InfinitePath.exists_prefixPath_toTotalList_ne hne
  refine ⟨N + 1, fun l hl ↦ ?_⟩
  let m : ℕ := μ₀.length + l * c₁.length + 1
  have h1 : l ≤ l * c₁.length := Nat.le_mul_of_pos_right l hc₁
  have h2 : m ≤ m * c₂.length := Nat.le_mul_of_pos_right m hc₂
  have hlen1 : (μ₀.comp (c₁.loopPow l)).length = μ₀.length + l * c₁.length := by
    rw [Path.length_comp, Path.length_loopPow]
  have hlen2 : (β.2.comp (c₂.loopPow m)).length = β.2.length + m * c₂.length := by
    rw [Path.length_comp, Path.length_loopPow]
  have hzero : ghostPath (k := K) (μ₀.comp (c₁.loopPow l)) *
      realPath (β.2.comp (c₂.loopPow m)) = 0 := by
    have h₁ : ((prependPeriodicRay c₁ hc₁ ⟨w, μ₀⟩).prefixPath
        (μ₀.comp (c₁.loopPow l)).length).toTotalList = (μ₀.comp (c₁.loopPow l)).toTotalList :=
      hlen1 ▸ hpref c₁ hc₁ ⟨w, μ₀⟩ l
    have h₂ := hlen2 ▸ hpref c₂ hc₂ β m
    have hne' := hlen1 ▸ hN (μ₀.length + l * c₁.length) (by omega)
    by_cases hw : w = β.1
    · subst hw
      rcases ghostPath_mul_realPath_trichotomy (k := K) (μ₀.comp (c₁.loopPow l))
          (β.2.comp (c₂.loopPow m)) with ⟨r, hr⟩ | ⟨r, hr⟩ | h0
      · exfalso; apply hne'
        obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (by omega :
          (μ₀.comp (c₁.loopPow l)).length ≤ (β.2.comp (c₂.loopPow m)).length)
        have htot := congrArg Path.toTotalList hr
        rw [Path.toTotalList_comp (μ₀.comp (c₁.loopPow l)) r, ← h₁, ← h₂, hk,
          InfinitePath.toTotalList_prefixPath_add] at htot
        exact (List.append_inj htot (by simp [Path.length_toTotalList])).1.symm
      · exfalso; apply hne'
        have hr0 : r.length = 0 := by
          have hcl := congrArg Path.length hr
          simp only [Path.length_comp, Path.length_loopPow] at hcl; omega
        have hvv := Path.eq_of_length_zero r hr0; subst hvv
        obtain rfl := Path.eq_nil_of_length_zero r hr0; rw [Path.comp_nil] at hr
        rw [h₁, hr, ← h₂]
      · exact h0
    · exact ghostPath_mul_realPath_of_source_ne hw _ _
  rw [ghostPath_mul_rayTerm_eq f μ₀ β p l m, hzero, zero_mul, Unitization.inr_zero, zero_smul]

/-- **Ray-Projection Isolation (Zero Case, possibly distinct cycles `c₁, c₂`)**: if
`μ₀ c₁^\infty` differs from every ray `(β i) c₂^\infty`, then `(μ₀ c₁^l)^*` annihilates
`∑ i, β_i p_i(c₂) z` for all sufficiently large `l`. -/
theorem ghostPath_smul_distinctRay_sum_eq_zero {v₁ v₂ w : V} {c₁ : Path v₁ v₁}
    (hc₁ : 0 < c₁.length) {c₂ : Path v₂ v₂} (hc₂ : 0 < c₂.length) (f : Polynomial K)
    {μ₀ : Path w v₁} {d : ℕ} (β : Fin d → Σ u : V, Path u v₂) (p : Fin d → Polynomial K)
    (hne : ∀ i : Fin d, prependPeriodicRay c₁ hc₁ ⟨w, μ₀⟩ ≠ prependPeriodicRay c₂ hc₂ (β i)) :
    ∃ L : ℕ, ∀ l : ℕ, L ≤ l →
      (ghostPath (k := K) (μ₀.comp (c₁.loopPow l)) : LPAUnitization K V) •
        (∑ i : Fin d, ((realPath (k := K) (β i).2 * evalClosedPathVal K c₂ (p i) :
          RowFiniteLeavittPathAlgebra K V) : LPAUnitization K V) • simpleClosedGen K c₂ f) = 0 := by
  classical
  choose L hL using fun i ↦
    ghostPath_comp_loopPow_smul_single_eq_zero (K := K) hc₁ hc₂ f (p i) (hne i)
  refine ⟨Finset.univ.sup L, fun l hl ↦ ?_⟩
  rw [Finset.smul_sum]
  exact Finset.sum_eq_zero fun i _ ↦ hL i l (le_trans (Finset.le_sup (Finset.mem_univ i)) hl)

/-- **Ray-Projection Isolation (Hit Case)**: for a sum over pairwise distinct rays
`(β i) c^\infty`, multiplying on the left by `((β i₀) c^l)^*` for sufficiently large `l`
isolates the `i₀`-th term `p_{i₀}(c) f_1(c)^l z`. -/
theorem ghostPath_smul_distinctRay_sum_eq_term {v : V} {c : Path v v} (hc : 0 < c.length)
    (f : Polynomial K) {d : ℕ} (β : Fin d → Σ u : V, Path u v) (p : Fin d → Polynomial K)
    (hinj : Function.Injective (prependPeriodicRay c hc ∘ β)) (i₀ : Fin d) :
    ∃ L : ℕ, ∀ l : ℕ, L ≤ l →
      (ghostPath (k := K) ((β i₀).2.comp (c.loopPow l)) : LPAUnitization K V) •
        (∑ i : Fin d, ((realPath (k := K) (β i).2 * evalClosedPathVal K c (p i) :
          RowFiniteLeavittPathAlgebra K V) : LPAUnitization K V) • simpleClosedGen K c f) =
      (evalClosedPathVal K c (p i₀ * tailPoly f ^ l) : LPAUnitization K V) •
        simpleClosedGen K c f := by
  classical
  choose L hL using fun i (hi : i ≠ i₀) ↦
    ghostPath_comp_loopPow_smul_single_eq_zero (K := K) hc hc f (p i) (fun h ↦ hi (hinj h).symm)
  let L₀ : ℕ := Finset.univ.sup fun i ↦ if h : i ≠ i₀ then L i h else 0
  refine ⟨L₀, fun l hl ↦ ?_⟩
  rw [Finset.smul_sum, Finset.sum_eq_single i₀]
  · rw [ghostPath_mul_rayTerm_eq f (β i₀).2 (β i₀) (p i₀) l l, ghostPath_mul_realPath_self,
      vertex_mul_evalClosedPathVal]
  · intro i _ hi
    have hle : L i hi ≤ L₀ := by
      have hs := Finset.le_sup (f := fun j ↦ if h : j ≠ i₀ then L j h else 0) (Finset.mem_univ i)
      rwa [dite_eq_left hi] at hs
    exact hL i hi l (le_trans hle hl)
  · exact fun h ↦ absurd (Finset.mem_univ i₀) h

end RayProjection

/-! ### 2. Theorem 3.2(1): Simplicity, quotient presentation, and endomorphism algebra -/

section Theorem32Part1
variable {K : Type w} [Field K] {V : Type u} [Quiver.{v} V]

/-- An irreducible polynomial $f \in K[x]$ with $f(0) = 1$ does not divide its tail $f_1(x)$. -/
theorem not_dvd_tailPoly {f : Polynomial K} (hf : IsConstOneIrreducible f) :
    ¬ f ∣ tailPoly f := fun hdvd ↦ by
  obtain ⟨hf_irr, hf0⟩ := isConstOneIrreducible_iff.mp hf
  have h1 : f ∣ (1 : Polynomial K) := by
    have h : f ∣ (1 - Polynomial.X * tailPoly f) + Polynomial.X * tailPoly f :=
      dvd_add (by rw [one_sub_X_mul_tailPoly hf0]) (dvd_mul_of_dvd_right hdvd Polynomial.X)
    rwa [sub_add_cancel] at h
  exact hf_irr.not_isUnit (isUnit_of_dvd_one h1)

/-- If $f \in \mathrm{Irr}(K[x])$ does not divide $p$, then $f$ does not divide $p f_1(x)^l$. -/
theorem not_dvd_mul_tailPoly_pow {f p : Polynomial K} (hf : IsConstOneIrreducible f)
    (hp : ¬ f ∣ p) (l : ℕ) : ¬ f ∣ p * tailPoly f ^ l := by
  have hprime : Prime f :=
    UniqueFactorizationMonoid.irreducible_iff_prime.mp (isConstOneIrreducible_iff.mp hf).1
  intro h
  rcases hprime.dvd_or_dvd h with hp' | hpow
  · exact hp hp'
  · exact not_dvd_tailPoly hf (hprime.dvd_of_dvd_pow hpow)

private theorem exists_coprime_mul_eq_one_mod {f q : Polynomial K} (hf : Irreducible f)
    (hq : ¬ f ∣ q) : ∃ a b : Polynomial K, a * f + b * q = 1 :=
  hf.coprime_iff_not_dvd.mpr hq

/-- **Theorem 3.2(1a) (Simplicity)**: for a field $K$, a simple closed path $c$, and
$f \in \mathrm{Irr}(K[x])$, the cyclic left `LPAUnitization K V`-module $S^f_c$ is simple
(`main.tex` lines 400 & 407–416). -/
theorem isSimpleModule_simpleClosedModule {v : V} {c : Path v v} (hc : c.IsPrimitiveClosed)
    {f : Polynomial K} (hf : IsConstOneIrreducible f) :
    IsSimpleModule (LPAUnitization K V) (SimpleClosedModule K c f) := by
  obtain ⟨hf_irr, hf0⟩ := isConstOneIrreducible_iff.mp hf
  rw [isSimpleModule_iff_toSpanSingleton_surjective]
  refine ⟨⟨⟨simpleClosedGen K c f, 0,
    simpleClosedGen_ne_zero hc.length_pos hf0 (fun h ↦ hf_irr.not_isUnit (isUnit_of_dvd_one h))⟩⟩,
    fun y hy x ↦ ?_⟩
  let N := Submodule.span (LPAUnitization K V) {y}
  obtain ⟨d, β, p, hinj, hndvd, hyeq⟩ := exists_distinctRay_rep_simpleClosedModule hc hf0 y
  have hyN : y ∈ N := Submodule.subset_span (Set.mem_singleton y)
  have hd : 0 < d := by
    rcases Nat.eq_zero_or_pos d with rfl | hpos
    · exact absurd (by simpa using hyeq) hy
    · exact hpos
  let i₀ : Fin d := ⟨0, hd⟩
  obtain ⟨L, hL⟩ := ghostPath_smul_distinctRay_sum_eq_term (K := K) hc.length_pos f β p hinj i₀
  have hmem1 : (evalClosedPathVal K c (p i₀ * tailPoly f ^ L) : LPAUnitization K V) •
      simpleClosedGen K c f ∈ N := by
    rw [← hL L le_rfl, ← hyeq]
    exact N.smul_mem _ hyN
  obtain ⟨h, q, hbez⟩ :=
    exists_coprime_mul_eq_one_mod hf_irr (not_dvd_mul_tailPoly_pow hf (hndvd i₀) L)
  have hzN : simpleClosedGen K c f ∈ N := by
    have hqmem := N.smul_mem (evalClosedPathVal K c q : LPAUnitization K V) hmem1
    have hEq : (evalClosedPathVal K c q : LPAUnitization K V) •
        ((evalClosedPathVal K c (p i₀ * tailPoly f ^ L) : LPAUnitization K V) •
          simpleClosedGen K c f) = simpleClosedGen K c f := by
      rw [← mul_smul, ← Unitization.inr_mul, ← evalClosedPathVal_mul,
        show q * (p i₀ * tailPoly f ^ L) = 1 - h * f by linear_combination hbez,
        evalClosedPathVal_sub, evalClosedPathVal_one, evalClosedPathVal_mul,
        Unitization.inr_sub, sub_smul, vertex_smul_simpleClosedGen, Unitization.inr_mul,
        mul_smul, evalClosedPathVal_smul_simpleClosedGen_self c hf0, smul_zero, sub_zero]
    rwa [hEq] at hqmem
  obtain ⟨r, rfl⟩ := exists_lpa_smul_simpleClosedGen x
  exact Submodule.mem_span_singleton.mp (N.smul_mem _ hzN)

/-- **Theorem 3.2(1a) (Unital Simplicity)**: over a finite vertex set `V`, $S^f_c$ is a simple
left `RowFiniteLeavittPathAlgebra K V`-module. -/
theorem isSimpleModule_simpleClosedModule_unital [Finite V] {v : V} {c : Path v v}
    (hc : c.IsPrimitiveClosed) {f : Polynomial K} (hf : IsConstOneIrreducible f) :
    IsSimpleModule (RowFiniteLeavittPathAlgebra K V) (SimpleClosedModule K c f) := by
  have hs := isSimpleModule_simpleClosedModule (K := K) hc hf
  rw [isSimpleModule_iff_toSpanSingleton_surjective] at hs ⊢
  refine ⟨hs.1, fun y hy z ↦ ?_⟩
  obtain ⟨x, rfl⟩ := hs.2 y hy z
  exact ⟨unitizationToLPA K V x, unitizationToLPA_smul_simpleClosedModule x y⟩

/-- **Theorem 3.2(1b) (Quotient Presentation)**: $S^f_c \cong L_K(E)v / L_K(E)f(c)$ as left
`LPAUnitization K V`-modules via $z \mapsto \overline{v}$ (`main.tex` line 400). -/
noncomputable def simpleClosedQuotEquiv {v : V} {c : Path v v} (hc : c.IsPrimitiveClosed)
    {f : Polynomial K} (hf : IsConstOneIrreducible f) :
    SimpleClosedModule K c f ≃ₗ[LPAUnitization K V] SimpleClosedQuotientModule K c f := by
  obtain ⟨hf_irr, hf0⟩ := isConstOneIrreducible_iff.mp hf
  have : IsSimpleModule (LPAUnitization K V) (SimpleClosedModule K c f) :=
    isSimpleModule_simpleClosedModule (K := K) hc hf
  refine LinearEquiv.ofBijective (simpleClosedToQuot K c hf0)
    ⟨?_, surjective_simpleClosedToQuot c hf0⟩
  rw [← LinearMap.ker_eq_bot]
  rcases eq_bot_or_eq_top (LinearMap.ker (simpleClosedToQuot K c hf0)) with hbot | htop
  · exact hbot
  · exfalso
    have hz : simpleClosedGen K c f ∈ LinearMap.ker (simpleClosedToQuot K c hf0) := by
      rw [htop]; trivial
    rw [LinearMap.mem_ker, simpleClosedToQuot_gen] at hz
    exact simpleClosedQuotientGen_ne_zero hc.length_pos hf0
      (fun h ↦ hf_irr.not_isUnit (isUnit_of_dvd_one h)) hz

@[simp] theorem simpleClosedQuotEquiv_gen {v : V} {c : Path v v} (hc : c.IsPrimitiveClosed)
    {f : Polynomial K} (hf : IsConstOneIrreducible f) :
    simpleClosedQuotEquiv (K := K) hc hf (simpleClosedGen K c f) =
      simpleClosedQuotientGen K c f := simpleClosedToQuot_gen c (isConstOneIrreducible_iff.mp hf).2

/-- **Theorem 3.2(1b) (Unital Quotient Presentation)**: over a finite vertex set `V`,
$S^f_c \cong L_K(E)v / L_K(E)f(c)$ as left `RowFiniteLeavittPathAlgebra K V`-modules. -/
noncomputable def simpleClosedUnitalQuotEquiv [Finite V] {v : V} {c : Path v v}
    (hc : c.IsPrimitiveClosed) {f : Polynomial K} (hf : IsConstOneIrreducible f) :
    SimpleClosedModule K c f ≃ₗ[RowFiniteLeavittPathAlgebra K V] SimpleClosedQuotientModule K c f :=
  let e := simpleClosedQuotEquiv (K := K) hc hf
  { toFun := e, invFun := e.symm, left_inv := e.left_inv, right_inv := e.right_inv,
    map_add' := e.map_add, map_smul' := fun a y ↦ by
      rw [RingHom.id_apply, ← unitizationToLPA_inr (K := K) a,
        unitizationToLPA_smul_simpleClosedModule, unitizationToLPA_smul_simpleClosedQuotientModule,
        e.map_smul] }

@[simp] theorem simpleClosedUnitalQuotEquiv_gen [Finite V] {v : V} {c : Path v v}
    (hc : c.IsPrimitiveClosed) {f : Polynomial K} (hf : IsConstOneIrreducible f) :
    simpleClosedUnitalQuotEquiv (K := K) hc hf (simpleClosedGen K c f) =
      simpleClosedQuotientGen K c f := simpleClosedToQuot_gen c (isConstOneIrreducible_iff.mp hf).2

/-- Unified homomorphism-rigidity lemma (`main.tex` lines 418–426 & 437): any nonzero
`LPAUnitization K V`-linear map $\psi : S^f_c \to S^g_c$ sends $z_f \mapsto q(c) z_g$ for some
$q \in K[X]$ with $g \nmid q$, using $c^m (c^*)^m z_f = c^m f_1(c)^m z_f = z_f$ (valid even when
$c$ has exits). -/
private theorem exists_evalClosedPathVal_of_hom_ne_zero {v : V} {c : Path v v}
    (hc : c.IsPrimitiveClosed) {f g : Polynomial K} (hf : IsConstOneIrreducible f)
    (hg : IsConstOneIrreducible g)
    (ψ : SimpleClosedModule K c f →ₗ[LPAUnitization K V] SimpleClosedModule K c g)
    (hψ : ψ ≠ 0) :
    ∃ q : Polynomial K, ¬ g ∣ q ∧
      ψ (simpleClosedGen K c f) =
        (evalClosedPathVal K c q : LPAUnitization K V) • simpleClosedGen K c g := by
  obtain ⟨hf_irr, hf0⟩ := isConstOneIrreducible_iff.mp hf
  obtain ⟨hg_irr, hg0⟩ := isConstOneIrreducible_iff.mp hg
  have : IsSimpleModule (LPAUnitization K V) (SimpleClosedModule K c f) :=
    isSimpleModule_simpleClosedModule (K := K) hc hf
  have hinj : Function.Injective ψ := by
    rw [← LinearMap.ker_eq_bot]
    rcases eq_bot_or_eq_top (LinearMap.ker ψ) with hbot | htop
    · exact hbot
    · exact absurd (LinearMap.ker_eq_top.mp htop) hψ
  obtain ⟨d, β, p, hinjβ, hndvd, hψz⟩ :=
    exists_distinctRay_rep_simpleClosedModule hc hg0 (ψ (simpleClosedGen K c f))
  have hex : ∃ i₀ : Fin d,
      prependPeriodicRay c hc.length_pos ⟨v, Path.nil⟩ =
        prependPeriodicRay c hc.length_pos (β i₀) := by
    by_contra hnone; push Not at hnone
    obtain ⟨L, hL⟩ := ghostPath_smul_distinctRay_sum_eq_zero (K := K)
      hc.length_pos hc.length_pos g β p hnone
    have h0 : ψ ((ghostPath (k := K) (c.loopPow L) : LPAUnitization K V) •
        simpleClosedGen K c f) = 0 := by
      rw [map_smul, hψz]; simpa [Path.nil_comp] using hL L le_rfl
    have hgz : (evalClosedPathVal K c (tailPoly f ^ L) : LPAUnitization K V) •
        simpleClosedGen K c f = 0 := by
      rw [← ghostPath_loopPow_smul_simpleClosedGen]; exact hinj (by simpa using h0)
    have hdvd := (evalClosedPathVal_smul_simpleClosedGen_eq_zero_iff hc.length_pos hf0 _).mp hgz
    have hprime : Prime f := UniqueFactorizationMonoid.irreducible_iff_prime.mp hf_irr
    exact not_dvd_tailPoly hf (hprime.dvd_of_dvd_pow hdvd)
  obtain ⟨i₀, hi₀⟩ := hex
  rcases hβ0 : β i₀ with ⟨u₀, α₀⟩
  rw [hβ0] at hi₀
  obtain ⟨hu, hloop⟩ := (prependPeriodicRay_eq_iff hc).mp hi₀
  dsimp only at hu; subst hu
  have hα₀ : ∃ t : ℕ, α₀ = c.loopPow t := by
    rcases hloop with ⟨t, ht⟩ | ⟨k, hk⟩
    · exact ⟨t, by simpa using ht⟩
    · have hlen := congrArg Path.length hk
      simp only [Path.length_cast, Path.length_nil, Path.length_comp] at hlen
      exact ⟨0, (Path.eq_nil_of_length_zero α₀ (by omega)).trans (Path.loopPow_zero c).symm⟩
  obtain ⟨t, rfl⟩ := hα₀
  obtain ⟨L, hL⟩ := ghostPath_smul_distinctRay_sum_eq_term (K := K) hc.length_pos g β p hinjβ i₀
  have hghost : (ghostPath (k := K) (c.loopPow (t + L)) : LPAUnitization K V) •
      ψ (simpleClosedGen K c f) =
      (evalClosedPathVal K c (p i₀ * tailPoly g ^ L) : LPAUnitization K V) •
        simpleClosedGen K c g := by
    rw [hψz]; have hstep := hL L le_rfl
    have heq : ∀ {γ : Σ u : V, Path u v}, γ = ⟨v, c.loopPow t⟩ →
        ghostPath (k := K) (γ.2.comp (c.loopPow L)) = ghostPath (k := K) (c.loopPow (t + L)) := by
      rintro _ rfl; rw [← Path.loopPow_add]
    rwa [heq hβ0] at hstep
  let q : Polynomial K := Polynomial.X ^ (t + L) * (p i₀ * tailPoly g ^ L)
  have hψq : ψ (simpleClosedGen K c f) =
      (evalClosedPathVal K c q : LPAUnitization K V) • simpleClosedGen K c g := by
    have hrec : (realPath (k := K) (c.loopPow (t + L)) : LPAUnitization K V) •
        ((ghostPath (k := K) (c.loopPow (t + L)) : LPAUnitization K V) •
          simpleClosedGen K c f) = simpleClosedGen K c f := by
      rw [ghostPath_loopPow_smul_simpleClosedGen, ← mul_smul]
      exact (simpleClosedGen_eq_loopPow_tailPoly c f (t + L)).symm
    calc ψ (simpleClosedGen K c f)
        = ψ ((realPath (k := K) (c.loopPow (t + L)) : LPAUnitization K V) •
            ((ghostPath (k := K) (c.loopPow (t + L)) : LPAUnitization K V) •
              simpleClosedGen K c f)) := by rw [hrec]
      _ = (realPath (k := K) (c.loopPow (t + L)) : LPAUnitization K V) •
            ((ghostPath (k := K) (c.loopPow (t + L)) : LPAUnitization K V) •
              ψ (simpleClosedGen K c f)) := by rw [map_smul, map_smul]
      _ = (evalClosedPathVal K c q : LPAUnitization K V) • simpleClosedGen K c g := by
        rw [hghost, ← mul_smul, ← Unitization.inr_mul, ← evalClosedPathVal_X_pow c (t + L),
          ← evalClosedPathVal_mul]
  refine ⟨q, fun hdvd ↦ ?_, hψq⟩
  have hzero : ψ (simpleClosedGen K c f) = 0 := by
    rw [hψq]
    exact (evalClosedPathVal_smul_simpleClosedGen_eq_zero_iff hc.length_pos hg0 q).mpr hdvd
  exact simpleClosedGen_ne_zero hc.length_pos hf0
    (fun h ↦ hf_irr.not_isUnit (isUnit_of_dvd_one h)) (hinj (by simpa using hzero))

private noncomputable def evalClosedEnd {v : V} (c : Path v v) (f : Polynomial K)
    (p : Polynomial K) : Module.End (LPAUnitization K V) (SimpleClosedModule K c f) :=
  Submodule.liftQ _
    (LinearMap.toSpanSingleton (LPAUnitization K V) (SimpleClosedModule K c f)
      ((evalClosedPathVal K c p : LPAUnitization K V) • simpleClosedGen K c f))
    (fun x hx ↦ by
      rw [simpleClosedRelIdeal_def] at hx
      rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]
      induction hx using Submodule.span_induction with
      | mem _ hy =>
        rw [Set.mem_singleton_iff] at hy; subst hy
        rw [sub_smul, one_smul, ← mul_smul, ← Unitization.inr_mul, ← evalClosedPathVal_mul,
          mul_comm, evalClosedPathVal_mul, Unitization.inr_mul, mul_smul,
          ← simpleClosedGen_eq_tail c f, sub_self]
      | zero => rw [zero_smul]
      | add _ _ _ _ ih₁ ih₂ => rw [add_smul, ih₁, ih₂, add_zero]
      | smul _ _ _ ih => rw [smul_eq_mul, mul_smul, ih, smul_zero])

private theorem evalClosedEnd_gen {v : V} (c : Path v v) (f p : Polynomial K) :
    evalClosedEnd (K := K) c f p (simpleClosedGen K c f) =
      (evalClosedPathVal K c p : LPAUnitization K V) • simpleClosedGen K c f := by
  conv_lhs => rhs; rw [simpleClosedGen_def]
  dsimp [evalClosedEnd]
  rw [LinearMap.toSpanSingleton_apply, one_smul]

private theorem linearMap_ext_simpleClosedGen {v : V} {c : Path v v}
    {f : Polynomial K} {M : Type*} [AddCommMonoid M] [Module (LPAUnitization K V) M]
    {φ₁ φ₂ : SimpleClosedModule K c f →ₗ[LPAUnitization K V] M}
    (h : φ₁ (simpleClosedGen K c f) = φ₂ (simpleClosedGen K c f)) : φ₁ = φ₂ := by
  ext y; obtain ⟨r, rfl⟩ := exists_lpa_smul_simpleClosedGen y
  rw [map_smul, map_smul, h]

private noncomputable def evalClosedEndAlgHom {v : V} (c : Path v v) (f : Polynomial K) :
    Polynomial K →ₐ[K] Module.End (LPAUnitization K V) (SimpleClosedModule K c f) where
  toFun := evalClosedEnd c f
  map_one' := linearMap_ext_simpleClosedGen (by
    rw [evalClosedEnd_gen, evalClosedPathVal_one, vertex_smul_simpleClosedGen, one_apply_eq_self])
  map_mul' p q := linearMap_ext_simpleClosedGen (by
    rw [mul_apply_eq_comp, evalClosedEnd_gen, evalClosedEnd_gen, map_smul, evalClosedEnd_gen,
      ← mul_smul, ← Unitization.inr_mul, ← evalClosedPathVal_mul, mul_comm])
  map_zero' := linearMap_ext_simpleClosedGen (by
    rw [evalClosedEnd_gen, evalClosedPathVal_def, map_zero, Corner.coe_zero, Unitization.inr_zero,
      zero_smul, LinearMap.zero_apply])
  map_add' p q := linearMap_ext_simpleClosedGen (by
    rw [LinearMap.add_apply, evalClosedEnd_gen, evalClosedEnd_gen, evalClosedEnd_gen,
      evalClosedPathVal_add, Unitization.inr_add, add_smul])
  commutes' k := linearMap_ext_simpleClosedGen (by
    rw [evalClosedEnd_gen, Polynomial.algebraMap_eq, Algebra.algebraMap_eq_smul_one,
      LinearMap.smul_apply, one_apply_eq_self,
      show evalClosedPathVal K c (Polynomial.C k) = k • vertex v by
        rw [evalClosedPathVal_def, evalClosedPath_C, Corner.coe_algebraMap],
      Unitization.inr_smul, smul_assoc, vertex_smul_simpleClosedGen])

/-- **Theorem 3.2(1c) (Endomorphism Algebra)**: $\mathrm{End}_{L_K(E)}(S^f_c) \cong K[X]/(f)$
as $K$-algebras (`main.tex` lines 400 & 418–426). -/
noncomputable def simpleClosedEndAlgEquiv {v : V} {c : Path v v} (hc : c.IsPrimitiveClosed)
    {f : Polynomial K} (hf : IsConstOneIrreducible f) :
    Module.End (LPAUnitization K V) (SimpleClosedModule K c f) ≃ₐ[K]
      (Polynomial K ⧸ Ideal.span ({f} : Set (Polynomial K))) := by
  obtain ⟨_, hf0⟩ := isConstOneIrreducible_iff.mp hf
  let I : Ideal (Polynomial K) := Ideal.span ({f} : Set (Polynomial K))
  let Φ : (Polynomial K ⧸ I) →ₐ[K] Module.End (LPAUnitization K V) (SimpleClosedModule K c f) :=
    Ideal.Quotient.liftₐ I (evalClosedEndAlgHom c f) fun p hp ↦ by
      obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hp
      exact linearMap_ext_simpleClosedGen (by
        change evalClosedEnd c f (f * q) (simpleClosedGen K c f) = 0
        rw [evalClosedEnd_gen, mul_comm, evalClosedPathVal_mul, Unitization.inr_mul, mul_smul,
          evalClosedPathVal_smul_simpleClosedGen_self c hf0, smul_zero])
  have hbij : Function.Bijective Φ := by
    refine ⟨?_, ?_⟩
    · rw [injective_iff_map_eq_zero]; intro x hx
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
      have hp0 : (evalClosedPathVal K c p : LPAUnitization K V) • simpleClosedGen K c f = 0 := by
        have h := LinearMap.congr_fun hx (simpleClosedGen K c f)
        simpa [Φ, evalClosedEndAlgHom, evalClosedEnd_gen] using h
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr
        ((evalClosedPathVal_smul_simpleClosedGen_eq_zero_iff hc.length_pos hf0 p).mp hp0))
    · intro ψ
      by_cases hψ : ψ = 0
      · exact ⟨0, by rw [map_zero, hψ]⟩
      · obtain ⟨q, _, hq⟩ := exists_evalClosedPathVal_of_hom_ne_zero hc hf hf ψ hψ
        refine ⟨Ideal.Quotient.mk I q, linearMap_ext_simpleClosedGen ?_⟩
        simpa [Φ, evalClosedEndAlgHom, evalClosedEnd_gen] using hq.symm
  exact (AlgEquiv.ofBijective Φ hbij).symm

/-- **Theorem 3.2(1c) (Unital Endomorphism Algebra)**: over a finite vertex set `V`,
$\mathrm{End}_{L_K(E)}(S^f_c) \cong K[X]/(f)$ as $K$-algebras for the unital algebra
`RowFiniteLeavittPathAlgebra K V`. -/
noncomputable def simpleClosedUnitalEndAlgEquiv [Finite V] {v : V} {c : Path v v}
    (hc : c.IsPrimitiveClosed) {f : Polynomial K} (hf : IsConstOneIrreducible f) :
    Module.End (RowFiniteLeavittPathAlgebra K V) (SimpleClosedModule K c f) ≃ₐ[K]
      (Polynomial K ⧸ Ideal.span ({f} : Set (Polynomial K))) :=
  let toUnit : Module.End (RowFiniteLeavittPathAlgebra K V) (SimpleClosedModule K c f) ≃ₐ[K]
      Module.End (LPAUnitization K V) (SimpleClosedModule K c f) :=
    { toFun := fun φ ↦
        { toFun := φ, map_add' := φ.map_add
          map_smul' := fun x y ↦ by
            rw [RingHom.id_apply, ← unitizationToLPA_smul_simpleClosedModule x y,
              ← unitizationToLPA_smul_simpleClosedModule x (φ y), φ.map_smul] }
      invFun := fun ψ ↦
        { toFun := ψ, map_add' := ψ.map_add
          map_smul' := fun a y ↦ by
            rw [RingHom.id_apply, lpa_smul_simpleClosedModule_def, lpa_smul_simpleClosedModule_def,
              ψ.map_smul] }
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl, commutes' := fun _ ↦ rfl }
  toUnit.trans (simpleClosedEndAlgEquiv hc hf)

end Theorem32Part1

/-! ### 3. Theorem 3.2(2): Isomorphism classification of $S^f_c$ and $S^g_d$ -/

section Theorem32Part2
variable {K : Type w} [Field K] {V : Type u} [Quiver.{v} V]

private theorem realPath_loopPow_comp_mul {v w : V} (p : Path v w) (q : Path w v) (m : ℕ) :
    realPath (k := K) ((p.comp q).loopPow m) * realPath p =
      realPath p * realPath ((q.comp p).loopPow m) := by
  induction m with
  | zero => simp [Path.loopPow_zero, realPath_nil, vertex_mul_realPath, realPath_mul_vertex]
  | succ m ih =>
    rw [Path.loopPow_succ', realPath_comp, mul_assoc, ih, ← mul_assoc, realPath_comp,
      mul_assoc (realPath p), ← realPath_comp q p, mul_assoc (realPath p),
      ← realPath_comp, ← Path.loopPow_succ']

private theorem evalClosedPathVal_comp_mul_realPath {v w : V} (p : Path v w) (q : Path w v)
    (h : Polynomial K) :
    evalClosedPathVal K (p.comp q) h * realPath p =
      realPath p * evalClosedPathVal K (q.comp p) h := by
  rw [evalClosedPathVal_eq_sum, evalClosedPathVal_eq_sum, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [smul_mul_assoc, mul_smul_comm, realPath_loopPow_comp_mul]

/-- Explicit cyclic-rotation isomorphism $S^f_c \cong S^f_d$ whenever $c$ and $d$ are cyclic
rotations of one another (`main.tex` lines 435 & 440). -/
noncomputable def simpleClosedModuleEquivOfIsCyclicRotation {v w : V} {c : Path v v} {d : Path w w}
    (hc : c.IsPrimitiveClosed) (hd : d.IsPrimitiveClosed) {f : Polynomial K}
    (hf : IsConstOneIrreducible f) (hrot : c.IsCyclicRotation d) :
    SimpleClosedModule K c f ≃ₗ[LPAUnitization K V] SimpleClosedModule K d f := by
  classical
  let p : Path v w := hrot.choose
  let q : Path w v := hrot.choose_spec.choose
  have hpq : c = p.comp q := hrot.choose_spec.choose_spec.1
  have hqp : d = q.comp p := hrot.choose_spec.choose_spec.2
  let θ : SimpleClosedModule K c f →ₗ[LPAUnitization K V] SimpleClosedModule K d f :=
    Submodule.liftQ _
      (LinearMap.toSpanSingleton (LPAUnitization K V) (SimpleClosedModule K d f)
        ((realPath (k := K) p : LPAUnitization K V) • simpleClosedGen K d f))
      (fun x hx ↦ by
        rw [simpleClosedRelIdeal_def] at hx
        rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]
        induction hx using Submodule.span_induction with
        | mem _ hy =>
          rw [Set.mem_singleton_iff] at hy; subst hy
          rw [sub_smul, one_smul, ← mul_smul, ← Unitization.inr_mul, hpq,
            evalClosedPathVal_comp_mul_realPath p q, ← hqp, Unitization.inr_mul, mul_smul,
            ← simpleClosedGen_eq_tail d f, sub_self]
        | zero => rw [zero_smul]
        | add _ _ _ _ ih₁ ih₂ => rw [add_smul, ih₁, ih₂, add_zero]
        | smul _ _ _ ih => rw [smul_eq_mul, mul_smul, ih, smul_zero])
  have hθgen : θ (simpleClosedGen K c f) =
      (realPath (k := K) p : LPAUnitization K V) • simpleClosedGen K d f := by
    rw [simpleClosedGen_def]; dsimp [θ]
    rw [LinearMap.toSpanSingleton_apply, one_smul]
  obtain ⟨hf_irr, hf0⟩ := isConstOneIrreducible_iff.mp hf
  have hθne : θ ≠ 0 := fun h0 ↦ by
    have h1 : (realPath (k := K) p : LPAUnitization K V) • simpleClosedGen K d f = 0 := by
      simpa [hθgen] using LinearMap.congr_fun h0 (simpleClosedGen K c f)
    have h2 : simpleClosedGen K d f = 0 := by
      have hg := congrArg ((ghostPath (k := K) p : LPAUnitization K V) • ·) h1
      rw [← mul_smul, ← Unitization.inr_mul, ghostPath_mul_realPath_self,
        vertex_smul_simpleClosedGen, smul_zero] at hg
      exact hg
    exact simpleClosedGen_ne_zero hd.length_pos hf0
      (fun h ↦ hf_irr.not_isUnit (isUnit_of_dvd_one h)) h2
  have : IsSimpleModule (LPAUnitization K V) (SimpleClosedModule K c f) :=
    isSimpleModule_simpleClosedModule (K := K) hc hf
  have : IsSimpleModule (LPAUnitization K V) (SimpleClosedModule K d f) :=
    isSimpleModule_simpleClosedModule (K := K) hd hf
  refine LinearEquiv.ofBijective θ ⟨?_, ?_⟩
  · rw [← LinearMap.ker_eq_bot]
    rcases eq_bot_or_eq_top (LinearMap.ker θ) with hbot | htop
    · exact hbot
    · exact absurd (LinearMap.ker_eq_top.mp htop) hθne
  · rw [← LinearMap.range_eq_top]
    rcases eq_bot_or_eq_top (LinearMap.range θ) with hbot | htop
    · exact absurd (LinearMap.range_eq_bot.mp hbot) hθne
    · exact htop

/-- **Theorem 3.2(2) (Tail-Equivalence Classification)**: for simple closed paths $c, d$ and
$f, g \in \mathrm{Irr}(K[x])$, $S^f_c \cong S^g_d$ as left `LPAUnitization K V`-modules iff
$f = g$ and $c^\infty \sim d^\infty$ (`main.tex` line 402). -/
theorem nonempty_simpleClosedModule_linearEquiv_iff {v w : V} {c : Path v v} {d : Path w w}
    (hc : c.IsPrimitiveClosed) (hd : d.IsPrimitiveClosed) {f g : Polynomial K}
    (hf : IsConstOneIrreducible f) (hg : IsConstOneIrreducible g) :
    Nonempty (SimpleClosedModule K c f ≃ₗ[LPAUnitization K V] SimpleClosedModule K d g) ↔
      f = g ∧ (c.periodicInfinitePath hc.length_pos).TailEquiv
        (d.periodicInfinitePath hd.length_pos) := by
  obtain ⟨hf_irr, hf0⟩ := isConstOneIrreducible_iff.mp hf
  obtain ⟨hg_irr, hg0⟩ := isConstOneIrreducible_iff.mp hg
  refine ⟨fun ⟨e⟩ ↦ ?_, fun ⟨hfg, htail⟩ ↦ ?_⟩
  · obtain ⟨s, β, p, _, _, hez⟩ :=
      exists_distinctRay_rep_simpleClosedModule hd hg0 (e (simpleClosedGen K c f))
    have hex : ∃ i₀ : Fin s,
        prependPeriodicRay c hc.length_pos ⟨v, Path.nil⟩ =
          prependPeriodicRay d hd.length_pos (β i₀) := by
      by_contra hnone; push Not at hnone
      obtain ⟨L, hL⟩ := ghostPath_smul_distinctRay_sum_eq_zero (K := K)
        hc.length_pos hd.length_pos g β p hnone
      have h0 : e ((ghostPath (k := K) (c.loopPow L) : LPAUnitization K V) •
          simpleClosedGen K c f) = 0 := by
        rw [map_smul, hez]; simpa [Path.nil_comp] using hL L le_rfl
      have hgz : (evalClosedPathVal K c (tailPoly f ^ L) : LPAUnitization K V) •
          simpleClosedGen K c f = 0 := by
        rw [← ghostPath_loopPow_smul_simpleClosedGen]; exact e.injective (by simpa using h0)
      have hdvd := (evalClosedPathVal_smul_simpleClosedGen_eq_zero_iff hc.length_pos hf0 _).mp hgz
      have hprime : Prime f := UniqueFactorizationMonoid.irreducible_iff_prime.mp hf_irr
      exact not_dvd_tailPoly hf (hprime.dvd_of_dvd_pow hdvd)
    obtain ⟨i₀, hi₀⟩ := hex
    have htail : (c.periodicInfinitePath hc.length_pos).TailEquiv
        (d.periodicInfinitePath hd.length_pos) := by
      have hnil : prependPeriodicRay c hc.length_pos ⟨v, Path.nil⟩ =
          c.periodicInfinitePath hc.length_pos := by
        rw [prependPeriodicRay_def]
        exact InfinitePath.prependPath_of_length_zero _ _ (by simp [Path.length_cast])
      rw [← hnil, hi₀, prependPeriodicRay_def]
      exact InfinitePath.tailEquiv_prependPath (d.periodicInfinitePath hd.length_pos)
        ((β i₀).2.cast rfl (Path.periodicInfinitePath_vertex_zero d hd.length_pos).symm)
    have hrot : c.IsCyclicRotation d :=
      (Path.tailEquiv_periodicInfinitePath_iff_isCyclicRotation hc hd).mp htail
    let e_rot := simpleClosedModuleEquivOfIsCyclicRotation (K := K) hd hc hg hrot.symm
    let ψ : SimpleClosedModule K c f →ₗ[LPAUnitization K V] SimpleClosedModule K c g :=
      (e.trans e_rot).toLinearMap
    have hψne : ψ ≠ 0 := fun h0 ↦
      simpleClosedGen_ne_zero hc.length_pos hf0
        (fun h ↦ hf_irr.not_isUnit (isUnit_of_dvd_one h))
        ((e.trans e_rot).injective
          (by simpa [ψ] using LinearMap.congr_fun h0 (simpleClosedGen K c f)))
    obtain ⟨q, hqndvd, hψq⟩ := exists_evalClosedPathVal_of_hom_ne_zero hc hf hg ψ hψne
    have hfq0 : (evalClosedPathVal K c (f * q) : LPAUnitization K V) •
        simpleClosedGen K c g = 0 := by
      have h := congrArg ψ (evalClosedPathVal_smul_simpleClosedGen_self c hf0)
      rwa [map_smul, map_zero, hψq, ← mul_smul, ← Unitization.inr_mul,
        ← evalClosedPathVal_mul] at h
    have hg_dvd_fq : g ∣ f * q :=
      (evalClosedPathVal_smul_simpleClosedGen_eq_zero_iff hc.length_pos hg0 _).mp hfq0
    have hprime_g : Prime g := UniqueFactorizationMonoid.irreducible_iff_prime.mp hg_irr
    have hg_dvd_f : g ∣ f := (hprime_g.dvd_or_dvd hg_dvd_fq).resolve_right hqndvd
    obtain ⟨u, hu⟩ := hg_dvd_f
    have hu_unit : IsUnit u := (hf_irr.isUnit_or_isUnit hu).resolve_left hg_irr.not_isUnit
    obtain ⟨r, _, hr⟩ := Polynomial.isUnit_iff.mp hu_unit
    have hr1 : r = 1 := by
      have hc0 := congrArg (fun P : Polynomial K ↦ P.coeff 0) hu
      rw [← hr, Polynomial.coeff_mul_C, hf0, hg0, one_mul] at hc0
      exact hc0.symm
    have hfg : f = g := by rw [hu, ← hr, hr1, map_one, mul_one]
    exact ⟨hfg, htail⟩
  · subst hfg
    exact ⟨simpleClosedModuleEquivOfIsCyclicRotation hc hd hf
      ((Path.tailEquiv_periodicInfinitePath_iff_isCyclicRotation hc hd).mp htail)⟩

/-- **Theorem 3.2(2) (Cyclic-Rotation Form)**: $S^f_c \cong S^g_d$ iff $f = g$ and $c$ is a
cyclic rotation of $d$. -/
theorem nonempty_simpleClosedModule_linearEquiv_iff_isCyclicRotation {v w : V} {c : Path v v}
    {d : Path w w} (hc : c.IsPrimitiveClosed) (hd : d.IsPrimitiveClosed) {f g : Polynomial K}
    (hf : IsConstOneIrreducible f) (hg : IsConstOneIrreducible g) :
    Nonempty (SimpleClosedModule K c f ≃ₗ[LPAUnitization K V] SimpleClosedModule K d g) ↔
      f = g ∧ c.IsCyclicRotation d := by
  rw [nonempty_simpleClosedModule_linearEquiv_iff hc hd hf hg,
    Path.tailEquiv_periodicInfinitePath_iff_isCyclicRotation hc hd]

/-- **Theorem 3.2(2) (Unital Tail-Equivalence Classification)**: over a finite vertex set `V`,
$S^f_c \cong S^g_d$ as unital `RowFiniteLeavittPathAlgebra K V`-modules iff $f = g$ and
$c^\infty \sim d^\infty$. -/
theorem nonempty_simpleClosedModule_unitalLinearEquiv_iff [Finite V] {v w : V} {c : Path v v}
    {d : Path w w} (hc : c.IsPrimitiveClosed) (hd : d.IsPrimitiveClosed) {f g : Polynomial K}
    (hf : IsConstOneIrreducible f) (hg : IsConstOneIrreducible g) :
    Nonempty (SimpleClosedModule K c f ≃ₗ[RowFiniteLeavittPathAlgebra K V]
        SimpleClosedModule K d g) ↔
      f = g ∧ (c.periodicInfinitePath hc.length_pos).TailEquiv
        (d.periodicInfinitePath hd.length_pos) := by
  rw [← nonempty_simpleClosedModule_linearEquiv_iff hc hd hf hg]
  let fwd (e : SimpleClosedModule K c f ≃ₗ[RowFiniteLeavittPathAlgebra K V]
      SimpleClosedModule K d g) :
      SimpleClosedModule K c f ≃ₗ[LPAUnitization K V] SimpleClosedModule K d g :=
    { toFun := e, invFun := e.symm, left_inv := e.left_inv, right_inv := e.right_inv,
      map_add' := e.map_add,
      map_smul' := fun x y ↦ by
        rw [RingHom.id_apply, ← unitizationToLPA_smul_simpleClosedModule x y,
          ← unitizationToLPA_smul_simpleClosedModule x (e y), e.map_smul] }
  let bwd (e : SimpleClosedModule K c f ≃ₗ[LPAUnitization K V] SimpleClosedModule K d g) :
      SimpleClosedModule K c f ≃ₗ[RowFiniteLeavittPathAlgebra K V] SimpleClosedModule K d g :=
    { toFun := e, invFun := e.symm, left_inv := e.left_inv, right_inv := e.right_inv,
      map_add' := e.map_add,
      map_smul' := fun a y ↦ by
        rw [RingHom.id_apply, lpa_smul_simpleClosedModule_def, lpa_smul_simpleClosedModule_def,
          e.map_smul] }
  exact ⟨fun ⟨e⟩ ↦ ⟨fwd e⟩, fun ⟨e⟩ ↦ ⟨bwd e⟩⟩

/-- **Theorem 3.2(2) (Unital Cyclic-Rotation Classification)**: over a finite vertex set `V`,
$S^f_c \cong S^g_d$ as unital `RowFiniteLeavittPathAlgebra K V`-modules iff $f = g$ and
`c.IsCyclicRotation d`. -/
theorem nonempty_simpleClosedModule_unitalLinearEquiv_iff_isCyclicRotation [Finite V] {v w : V}
    {c : Path v v} {d : Path w w} (hc : c.IsPrimitiveClosed) (hd : d.IsPrimitiveClosed)
    {f g : Polynomial K} (hf : IsConstOneIrreducible f) (hg : IsConstOneIrreducible g) :
    Nonempty (SimpleClosedModule K c f ≃ₗ[RowFiniteLeavittPathAlgebra K V]
        SimpleClosedModule K d g) ↔
      f = g ∧ c.IsCyclicRotation d := by
  rw [nonempty_simpleClosedModule_unitalLinearEquiv_iff hc hd hf hg,
    Path.tailEquiv_periodicInfinitePath_iff_isCyclicRotation hc hd]

end Theorem32Part2

/-! ### 4. Remark 3.3(1)–(2): Cyclic-rotation classes $\Pi_c$ and the case $f = 1 - X$ -/

section Remark33
variable {K : Type w} [Field K] {V : Type u} [Quiver.{v} V]

/-- **Remark 3.3(1)**: on `BundledSimpleClosedPath V`, the isomorphism class of $S^f_c$ depends
precisely on $(f, \Pi_c)$, i.e., on `f` and the cyclic-rotation class
`Quotient.mk (cyclicRotationSetoid V) c` (`main.tex` line 447). -/
theorem nonempty_simpleClosedModule_linearEquiv_iff_cyclicRotationSetoid
    (c d : BundledSimpleClosedPath V) {f g : Polynomial K}
    (hf : IsConstOneIrreducible f) (hg : IsConstOneIrreducible g) :
    Nonempty (SimpleClosedModule K c.path f ≃ₗ[LPAUnitization K V]
        SimpleClosedModule K d.path g) ↔
      f = g ∧ Quotient.mk (cyclicRotationSetoid V) c = Quotient.mk (cyclicRotationSetoid V) d := by
  rw [nonempty_simpleClosedModule_linearEquiv_iff_isCyclicRotation
      c.isPrimitiveClosed d.isPrimitiveClosed hf hg,
    Quotient.eq]
  exact and_congr_right fun _ ↦ (cyclicRotationSetoid_rel_iff c d).symm

/-- **Remark 3.3(1) (Unital form)**: finite-vertex `RowFiniteLeavittPathAlgebra K V`-module
classification by `(f, Π_c)`. -/
theorem nonempty_simpleClosedModule_unitalLinearEquiv_iff_cyclicRotationSetoid [Finite V]
    (c d : BundledSimpleClosedPath V) {f g : Polynomial K}
    (hf : IsConstOneIrreducible f) (hg : IsConstOneIrreducible g) :
    Nonempty (SimpleClosedModule K c.path f ≃ₗ[RowFiniteLeavittPathAlgebra K V]
        SimpleClosedModule K d.path g) ↔
      f = g ∧ Quotient.mk (cyclicRotationSetoid V) c = Quotient.mk (cyclicRotationSetoid V) d := by
  rw [nonempty_simpleClosedModule_unitalLinearEquiv_iff_isCyclicRotation
      c.isPrimitiveClosed d.isPrimitiveClosed hf hg,
    Quotient.eq]
  exact and_congr_right fun _ ↦ (cyclicRotationSetoid_rel_iff c d).symm

/-- Tail polynomial of $1 - X$ is identically $1$ (Remark 3.3(2)). -/
@[simp] theorem tailPoly_one_sub_X : tailPoly (1 - Polynomial.X : Polynomial K) = 1 := by
  ext n
  cases n with
  | zero => simp [tailPoly_coeff, Polynomial.coeff_one, Polynomial.coeff_X]
  | succ n => simp [tailPoly_coeff, Polynomial.coeff_one, Polynomial.coeff_X]

/-- The linear polynomial $1 - X$ belongs to $\mathrm{Irr}(K[x])$ (`IsConstOneIrreducible`). -/
theorem isConstOneIrreducible_one_sub_X :
    IsConstOneIrreducible (1 - Polynomial.X : Polynomial K) := by
  rw [isConstOneIrreducible_iff]
  exact ⟨Associated.irreducible ⟨(-1 : (Polynomial K)ˣ), by simp⟩
    (Polynomial.irreducible_X_sub_C (1 : K)), by simp⟩

/-- Left submodules $L_K(E)(1 - c)$ and $L_K(E)(c - v)$ inside $L_K(E)v$ coincide
(Remark 3.3(2)). -/
theorem leftMulEvalSubmodule_one_sub_X {v : V} (c : Path v v) :
    leftMulEvalSubmodule K c (1 - Polynomial.X) = leftMulEvalSubmodule K c (Polynomial.X - 1) := by
  ext x; rw [mem_leftMulEvalSubmodule_iff, mem_leftMulEvalSubmodule_iff]
  have hneg : evalClosedPathVal K c (1 - Polynomial.X) =
      -evalClosedPathVal K c (Polynomial.X - 1) := by
    rw [evalClosedPathVal_sub, evalClosedPathVal_sub, neg_sub]
  constructor
  · rintro ⟨r, hr⟩; refine ⟨-r, ?_⟩; rw [← hr, hneg, mul_neg, neg_mul]
  · rintro ⟨r, hr⟩; refine ⟨-r, ?_⟩; rw [← hr, hneg, mul_neg, neg_mul, neg_neg]

private noncomputable def simpleClosedOneSubXToChen {v : V} {c : Path v v}
    (hc : c.IsPrimitiveClosed) :
    SimpleClosedModule K c (1 - Polynomial.X) →ₗ[LPAUnitization K V]
      ChenModule K (c.periodicInfinitePath hc.length_pos) :=
  Submodule.liftQ _
    (LinearMap.toSpanSingleton (LPAUnitization K V)
      (ChenModule K (c.periodicInfinitePath hc.length_pos))
      (chenGen K (c.periodicInfinitePath hc.length_pos)))
    (fun x hx ↦ by
      rw [simpleClosedRelIdeal_def] at hx
      rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]
      have h1c : ((1 : LPAUnitization K V) -
          (evalClosedPathVal K c (Polynomial.X * tailPoly (1 - Polynomial.X)) :
            LPAUnitization K V)) •
          chenGen K (c.periodicInfinitePath hc.length_pos) = 0 := by
        rw [tailPoly_one_sub_X, mul_one, evalClosedPathVal_X, sub_smul, one_smul]
        have hsmul : (realPath (k := K) c : LPAUnitization K V) •
            chenGen K (c.periodicInfinitePath hc.length_pos) =
            chenGen K (c.periodicInfinitePath hc.length_pos) := by
          classical
          have hp0 : v = (c.periodicInfinitePath hc.length_pos).head :=
            (Path.periodicInfinitePath_vertex_zero c hc.length_pos).symm
          rw [chenGen_def, realPath_inr_smul_chenBasisElem, dite_eq_left hp0]
          exact (chenBasisElem_eq_iff _ _ _).mpr
            (Path.prependPath_periodicInfinitePath c hc.length_pos)
        rw [hsmul, sub_self]
      induction hx using Submodule.span_induction with
      | mem _ hy => rw [Set.mem_singleton_iff] at hy; subst hy; exact h1c
      | zero => rw [zero_smul]
      | add _ _ _ _ ih₁ ih₂ => rw [add_smul, ih₁, ih₂, add_zero]
      | smul _ _ _ ih => rw [smul_eq_mul, mul_smul, ih, smul_zero])

private theorem simpleClosedOneSubXToChen_gen {v : V} {c : Path v v}
    (hc : c.IsPrimitiveClosed) :
    simpleClosedOneSubXToChen (K := K) hc (simpleClosedGen K c (1 - Polynomial.X)) =
      chenGen K (c.periodicInfinitePath hc.length_pos) := by
  rw [simpleClosedGen_def]; dsimp [simpleClosedOneSubXToChen]
  rw [LinearMap.toSpanSingleton_apply, one_smul]

/-- **Remark 3.3(2)** (`main.tex` lines 448–451): $S^{1-x}_c \cong V_{[c^\infty]}$ as left
`LPAUnitization K V`-modules via $z \mapsto [c^\infty]$. -/
noncomputable def simpleClosedOneSubXEquivChen {v : V} {c : Path v v}
    (hc : c.IsPrimitiveClosed) :
    SimpleClosedModule K c (1 - Polynomial.X) ≃ₗ[LPAUnitization K V]
      ChenModule K (c.periodicInfinitePath hc.length_pos) := by
  let φ := simpleClosedOneSubXToChen (K := K) hc
  have hφne : φ ≠ 0 := fun h0 ↦ chenGen_ne_zero K (c.periodicInfinitePath hc.length_pos)
    ((simpleClosedOneSubXToChen_gen hc).symm.trans (LinearMap.congr_fun h0 _))
  have : IsSimpleModule (LPAUnitization K V) (SimpleClosedModule K c (1 - Polynomial.X)) :=
    isSimpleModule_simpleClosedModule hc isConstOneIrreducible_one_sub_X
  have : IsSimpleModule (LPAUnitization K V)
      (ChenModule K (c.periodicInfinitePath hc.length_pos)) := isSimpleModule_chenModule K _
  refine LinearEquiv.ofBijective φ ⟨?_, ?_⟩
  · rw [← LinearMap.ker_eq_bot]
    rcases eq_bot_or_eq_top (LinearMap.ker φ) with hbot | htop
    · exact hbot
    · exact absurd (LinearMap.ker_eq_top.mp htop) hφne
  · rw [← LinearMap.range_eq_top]
    rcases eq_bot_or_eq_top (LinearMap.range φ) with hbot | htop
    · exact absurd (LinearMap.range_eq_bot.mp hbot) hφne
    · exact htop

@[simp] theorem simpleClosedOneSubXEquivChen_gen {v : V} {c : Path v v}
    (hc : c.IsPrimitiveClosed) :
    simpleClosedOneSubXEquivChen (K := K) hc (simpleClosedGen K c (1 - Polynomial.X)) =
      chenGen K (c.periodicInfinitePath hc.length_pos) :=
  simpleClosedOneSubXToChen_gen hc

/-- **Remark 3.3(2) (Unital form)**: over finite `V`, $S^{1-x}_c \cong V_{[c^\infty]}$ as left
`RowFiniteLeavittPathAlgebra K V`-modules. -/
noncomputable def simpleClosedOneSubXUnitalEquivChen [Finite V] {v : V} {c : Path v v}
    (hc : c.IsPrimitiveClosed) :
    SimpleClosedModule K c (1 - Polynomial.X) ≃ₗ[RowFiniteLeavittPathAlgebra K V]
      ChenModule K (c.periodicInfinitePath hc.length_pos) :=
  let e := simpleClosedOneSubXEquivChen (K := K) hc
  { toFun := e, invFun := e.symm, left_inv := e.left_inv, right_inv := e.right_inv
    map_add' := e.map_add
    map_smul' := fun a y ↦ by
      rw [RingHom.id_apply, ← unitizationToLPA_inr (K := K) a,
        unitizationToLPA_smul_simpleClosedModule, unitizationToLPA_smul_chenModule, e.map_smul] }

/-- **Remark 3.3(2) (Quotient-to-Chen equivalence)**: $L_K(E)v / L_K(E)(1 - c) \cong V_{[c^\infty]}$
as left `LPAUnitization K V`-modules. -/
noncomputable def simpleClosedQuotientOneSubXEquivChen {v : V} {c : Path v v}
    (hc : c.IsPrimitiveClosed) :
    SimpleClosedQuotientModule K c (1 - Polynomial.X) ≃ₗ[LPAUnitization K V]
      ChenModule K (c.periodicInfinitePath hc.length_pos) :=
  (simpleClosedQuotEquiv hc isConstOneIrreducible_one_sub_X).symm.trans
    (simpleClosedOneSubXEquivChen hc)

/-- **Remark 3.3(2) (Unital quotient-to-Chen equivalence)**: over finite `V`,
$L_K(E)v / L_K(E)(1 - c) \cong V_{[c^\infty]}$ as left `RowFiniteLeavittPathAlgebra K V`-modules. -/
noncomputable def simpleClosedQuotientOneSubXUnitalEquivChen [Finite V] {v : V} {c : Path v v}
    (hc : c.IsPrimitiveClosed) :
    SimpleClosedQuotientModule K c (1 - Polynomial.X) ≃ₗ[RowFiniteLeavittPathAlgebra K V]
      ChenModule K (c.periodicInfinitePath hc.length_pos) :=
  (simpleClosedUnitalQuotEquiv hc isConstOneIrreducible_one_sub_X).symm.trans
    (simpleClosedOneSubXUnitalEquivChen hc)

end Remark33

end Papers.arxiv_2103_00698
