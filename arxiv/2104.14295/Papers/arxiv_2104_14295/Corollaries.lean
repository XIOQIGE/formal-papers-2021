module

/- Source paper attribution (adapted work):
   Adapted from: Żywilla Fechner, Eszter Gselmann, and László Székelyhidi,
   "Moment functions and exponential monomials on commutative hypergroups",
   arXiv:2104.14295 (2021-04-29), https://arxiv.org/abs/2104.14295.
   Copyright (c) 2021 Żywilla Fechner, Eszter Gselmann, László Székelyhidi.
   Licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5 of CC BY 4.0). Modifications: AI-generated Lean 4
   formalization adapted from the source preprint; no endorsement by the
   original authors is implied.
-/

public import PaperLib.Analysis.HarmonicAnalysis.Hypergroup.Polynomial
public import PaperLib.Analysis.HarmonicAnalysis.Hypergroup.SturmLiouville
public import Papers.arxiv_2104_14295.MainTheorem

/-!
# Moment Functions and Exponential Monomials: Polynomial and Sturm–Liouville Corollaries

Formalization under standard Lean axioms of the polynomial and Sturm–Liouville corollaries of
Żywilla Fechner, Eszter Gselmann, and László Székelyhidi, *Moment functions and exponential
monomials on commutative hypergroups*, `arXiv:2104.14295` (`2021-04-29`,
`main.tex`):

1. **Zero- or one-dimensional `m`-sine bridge**:
   `Papers.arxiv_2104_14295.expMonomial_mem_span_momentFun_of_finrank_le_one` extends the main
   theorem from `Module.finrank ℂ (mSineSubmodule (variety φ) m) = 1` to `≤ 1` via stabilization of
   `Papers.arxiv_2104_14295.nilpFiltration`.
2. **Polynomial hypergroups**: on any `PolynomialHypergroup P`, every exponential monomial lies in
   the linear span of moment functions in its variety, linear combinations of moment functions are
   dense in `C(ℕ, ℂ)`, and every complex sequence is a pointwise limit of linear combinations of
   moment functions.
3. **Sturm–Liouville hypergroups**: on any `SturmLiouvilleHypergroup A`, every exponential monomial
   lies in the linear span of moment functions in its variety, and every function in a
   synthesizable variety `V` is the uniform limit on compact subsets of a sequence of linear
   combinations of moment functions in `V`.
4. **Concrete witnesses**: `Papers.arxiv_2104_14295.chebyshevT_tendsto_pointwise_momentFun` on
   `PolynomialHypergroup.chebyshevT` and
   `Papers.arxiv_2104_14295.cosine_tendsto_compact_momentFun` on
   `SturmLiouvilleHypergroup.cosine`.

## Main declarations

* `Papers.arxiv_2104_14295.expMonomial_mem_span_momentFun_of_finrank_le_one`: bridge from
  `finrank ≤ 1` of the `m`-sine space to the span of generalized moment functions.
* `Papers.arxiv_2104_14295.polynomialHypergroup_expMonomial_mem_span_momentFun`,
  `Papers.arxiv_2104_14295.polynomialHypergroup_dense_span_momentFun`,
  `Papers.arxiv_2104_14295.polynomialHypergroup_tendsto_pointwise_momentFun`: polynomial
  hypergroup corollaries.
* `Papers.arxiv_2104_14295.sturmLiouvilleHypergroup_expMonomial_mem_span_momentFun`,
  `Papers.arxiv_2104_14295.sturmLiouvilleHypergroup_mem_closure_span_momentFun`,
  `Papers.arxiv_2104_14295.sturmLiouvilleHypergroup_tendsto_compact_momentFun`: Sturm–Liouville
  hypergroup corollaries.
* `Papers.arxiv_2104_14295.chebyshevT_tendsto_pointwise_momentFun`,
  `Papers.arxiv_2104_14295.cosine_tendsto_compact_momentFun`: concrete witnesses on `chebyshevT`
  and `cosine`.

## Source correspondence

* `main.tex` (`arXiv:2104.14295`):
  * Section 2, Corollary 2.2 (lines 348–354):
    `Papers.arxiv_2104_14295.polynomialHypergroup_expMonomial_mem_span_momentFun`,
    `Papers.arxiv_2104_14295.polynomialHypergroup_dense_span_momentFun`,
    `Papers.arxiv_2104_14295.polynomialHypergroup_tendsto_pointwise_momentFun`.
  * Section 2, Corollary 2.3 (lines 358–360):
    `Papers.arxiv_2104_14295.sturmLiouvilleHypergroup_expMonomial_mem_span_momentFun`,
    `Papers.arxiv_2104_14295.sturmLiouvilleHypergroup_mem_closure_span_momentFun`,
    `Papers.arxiv_2104_14295.sturmLiouvilleHypergroup_tendsto_compact_momentFun`.
  * Helper bridge and concrete realizations:
    `Papers.arxiv_2104_14295.expMonomial_mem_span_momentFun_of_finrank_le_one`,
    `Papers.arxiv_2104_14295.chebyshevT_tendsto_pointwise_momentFun`,
    `Papers.arxiv_2104_14295.cosine_tendsto_compact_momentFun`.
-/

public section

namespace Papers.arxiv_2104_14295

open Filter MeasureTheory Set TopologicalSpace Topology PaperLib PaperLib.Hypergroup
open scoped Polynomial

section Helpers

private lemma mem_closure_span_momentFun_of_isSynthesizable
    {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [MeasurableSpace X] [BorelSpace X] [CommHypergroup X]
    (hmono : ∀ φ : C(X, ℂ), IsExpMonomial φ →
      φ ∈ Submodule.span ℂ {ψ : C(X, ℂ) | ψ ∈ variety φ ∧ IsMomentFun ψ})
    {V : Variety X} (hV : IsSynthesizable V) {f : C(X, ℂ)} (hf : f ∈ V) :
    f ∈ closure (Submodule.span ℂ {ψ : C(X, ℂ) | ψ ∈ V ∧ IsMomentFun ψ} : Set C(X, ℂ)) := by
  have hle : Submodule.span ℂ {φ : C(X, ℂ) | φ ∈ V ∧ IsExpMonomial φ} ≤
      Submodule.span ℂ {ψ : C(X, ℂ) | ψ ∈ V ∧ IsMomentFun ψ} := by
    refine Submodule.span_le.mpr ?_
    rintro φ ⟨hφV, hφ_mono⟩
    refine Submodule.span_mono ?_ (hmono φ hφ_mono)
    rintro ψ ⟨hψ_var, hψ_mom⟩
    exact ⟨variety_le_iff.mpr hφV hψ_var, hψ_mom⟩
  exact closure_mono (SetLike.coe_subset_coe.mpr hle) ((isSynthesizable_iff V).mp hV hf)

private lemma exists_seq_tendsto_of_mem_closure
    {X : Type*} [TopologicalSpace X] [HemicompactSpace X] [CompactlyCoherentSpace X]
    {S : Set C(X, ℂ)} {f : C(X, ℂ)} (hf : f ∈ closure S) :
    ∃ u : ℕ → C(X, ℂ), (∀ k : ℕ, u k ∈ S) ∧ Tendsto u atTop (𝓝 f) := by
  have _ : MetrizableSpace C(X, ℂ) := (ContinuousMap.frechet_exhaustion_package ℂ ℂ).2.1
  exact mem_closure_iff_seq_limit.mp hf

private lemma tendstoUniformlyOn_of_tendsto_compactOpen
    {X : Type*} [TopologicalSpace X] {u : ℕ → C(X, ℂ)} {f : C(X, ℂ)}
    (hu : Tendsto u atTop (𝓝 f)) {K : Set X} (hK : IsCompact K) :
    TendstoUniformlyOn (fun k x ↦ u k x) f atTop K := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  let Kc : Compacts X := ⟨K, hK⟩
  have hlim := ((ContinuousMap.withSeminorms_compactSeminorm ℂ ℂ).tendsto_nhds u f).mp hu Kc ε hε
  refine hlim.mono fun k hk x hx ↦ ?_
  have hle : dist (f x) (u k x) ≤ ContinuousMap.compactSeminorm ℂ ℂ Kc (u k - f) := by
    rw [dist_comm, Complex.dist_eq]
    exact ContinuousMap.norm_apply_le_compactSeminorm (u k - f) hx
  exact hle.trans_lt hk

end Helpers

/-! ### Helper bridge for `mSineSubmodule` of dimension at most `1` -/

section Bridge

/-- Every `m`-exponential monomial `φ` on a commutative hypergroup whose variety has `m`-sine
subspace of dimension at most `1` lies in the `ℂ`-linear span of the generalized moment functions
in `variety φ`. -/
theorem expMonomial_mem_span_momentFun_of_finrank_le_one
    {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [MeasurableSpace X] [BorelSpace X] [CommHypergroup X]
    {m φ : C(X, ℂ)} (hm : IsExponential m) (hφ : IsExpMonomialOf m φ)
    (hsine : Module.finrank ℂ (mSineSubmodule (variety φ) m) ≤ 1) :
    φ ∈ Submodule.span ℂ {ψ : C(X, ℂ) | ψ ∈ variety φ ∧ IsMomentFun ψ} := by
  rcases eq_or_lt_of_le hsine with h1 | hlt
  · exact expMonomial_mem_span_momentFun hm hφ h1
  · have h0 : Module.finrank ℂ (mSineSubmodule (variety φ) m) = 0 := by omega
    let V := variety φ
    have _ : FiniteDimensional ℂ V.toSubmodule := hφ.isExpPoly
    have hle_V : mSineSubmodule V m ≤ V.toSubmodule := fun _ hs ↦
      (mem_mSineSubmodule_iff.mp hs).1
    have _ : FiniteDimensional ℂ (mSineSubmodule V m) :=
      FiniteDimensional.of_injective (Submodule.inclusion hle_V)
        (Submodule.inclusion_injective _)
    have hbot : mSineSubmodule V m = ⊥ := Submodule.finrank_eq_zero.mp h0
    have hF1_eq_F2 : nilpFiltration V m 1 = nilpFiltration V m 2 := by
      rw [nilpFiltration_one_eq_span hm hφ.mem_variety,
        nilpFiltration_two_eq_sup hm hφ.mem_variety, hbot, sup_bot_eq]
    have hV_eq_F1 : nilpFiltration V m 1 = V.toSubmodule := by
      by_contra hne
      have hlt_V : nilpFiltration V m 1 < V.toSubmodule :=
        lt_of_le_of_ne (nilpFiltration_le_variety V m 1) hne
      have hlt2 := nilpFiltration_lt_succ_of_lt hm hφ.mem_variety
        (fun _ hm' hm'V ↦ hφ.eq_of_isExponential_mem_variety hm' hm'V) hlt_V
      exact hlt2.ne hF1_eq_F2
    have hφ_span : φ ∈ Submodule.span ℂ {m} := by
      rw [← nilpFiltration_one_eq_span hm hφ.mem_variety, hV_eq_F1]
      exact mem_variety_self φ
    exact Submodule.span_mono (Set.singleton_subset_iff.mpr
      (show m ∈ {ψ : C(X, ℂ) | ψ ∈ variety φ ∧ IsMomentFun ψ} from
        ⟨hφ.mem_variety, hm.isMomentFun⟩)) hφ_span

end Bridge

/-! ### Polynomial hypergroup corollaries -/

section PolynomialCorollaries

/-- On a polynomial hypergroup, every exponential monomial `φ : C(ℕ, ℂ)` lies in the `ℂ`-linear
span of the generalized moment functions in `variety φ`. -/
theorem polynomialHypergroup_expMonomial_mem_span_momentFun
    {P : ℕ → ℝ[X]} (H : PolynomialHypergroup P) {φ : C(ℕ, ℂ)}
    (hφ : @IsExpMonomial ℕ _ _ _ _ _ H.toCommHypergroup.toHypergroup φ) :
    φ ∈ Submodule.span ℂ
      {ψ : C(ℕ, ℂ) |
        ψ ∈ @variety ℕ _ _ _ _ _ H.toCommHypergroup.toHypergroup φ ∧
        @IsMomentFun ℕ _ _ _ _ _ H.toCommHypergroup.toHypergroup ψ} := by
  let _ : CommHypergroup ℕ := H.toCommHypergroup
  obtain ⟨m, hmφ⟩ := (isExpMonomial_iff φ).mp hφ
  exact expMonomial_mem_span_momentFun_of_finrank_le_one hmφ.isExponential hmφ
    (H.finrank_mSineSubmodule_le_one (variety φ) m)

/-- On a polynomial hypergroup, the `ℂ`-linear span of all generalized moment functions is dense
in `C(ℕ, ℂ)` with the compact-open topology. -/
theorem polynomialHypergroup_dense_span_momentFun
    {P : ℕ → ℝ[X]} (H : PolynomialHypergroup P) :
    Dense (Submodule.span ℂ
      {ψ : C(ℕ, ℂ) | @IsMomentFun ℕ _ _ _ _ _ H.toCommHypergroup.toHypergroup ψ} :
      Set C(ℕ, ℂ)) := by
  let _ : CommHypergroup ℕ := H.toCommHypergroup
  refine dense_iff_closure_eq.mpr (Set.eq_univ_of_forall fun g ↦ ?_)
  have hcl := mem_closure_span_momentFun_of_isSynthesizable
    (fun φ hφ ↦ polynomialHypergroup_expMonomial_mem_span_momentFun H hφ)
    H.isSynthesizable_top (Variety.mem_top (f := g))
  have hset : {ψ : C(ℕ, ℂ) | ψ ∈ (⊤ : Variety ℕ) ∧ IsMomentFun ψ} =
      {ψ : C(ℕ, ℂ) | IsMomentFun ψ} := by
    ext ψ
    simp
  simpa [hset] using hcl

/-- On a polynomial hypergroup, every complex sequence `f : ℕ → ℂ` is the pointwise limit of a
sequence of `ℂ`-linear combinations of generalized moment functions. -/
theorem polynomialHypergroup_tendsto_pointwise_momentFun
    {P : ℕ → ℝ[X]} (H : PolynomialHypergroup P) (f : ℕ → ℂ) :
    ∃ u : ℕ → C(ℕ, ℂ),
      (∀ k : ℕ, u k ∈ Submodule.span ℂ
        {ψ : C(ℕ, ℂ) | @IsMomentFun ℕ _ _ _ _ _ H.toCommHypergroup.toHypergroup ψ}) ∧
      ∀ n : ℕ, Tendsto (fun k ↦ u k n) atTop (𝓝 (f n)) := by
  let _ : CommHypergroup ℕ := H.toCommHypergroup
  let fCont : C(ℕ, ℂ) := ⟨f, continuous_of_discreteTopology⟩
  have hf_cl : fCont ∈ closure (Submodule.span ℂ
      {ψ : C(ℕ, ℂ) | IsMomentFun ψ} : Set C(ℕ, ℂ)) :=
    (polynomialHypergroup_dense_span_momentFun H).closure_eq.symm ▸ Set.mem_univ fCont
  obtain ⟨u, hu_mem, hu_tend⟩ := exists_seq_tendsto_of_mem_closure hf_cl
  refine ⟨u, hu_mem, fun n ↦ ?_⟩
  have hunif := tendstoUniformlyOn_of_tendsto_compactOpen hu_tend (isCompact_singleton (x := n))
  simpa [fCont] using hunif.tendsto_at (Set.mem_singleton n)

end PolynomialCorollaries

/-! ### Sturm–Liouville hypergroup corollaries -/

section SturmLiouvilleCorollaries

/-- On a Sturm–Liouville hypergroup, every exponential monomial `φ : C(Set.Ici (0 : ℝ), ℂ)` lies
in the `ℂ`-linear span of the generalized moment functions in `variety φ`. -/
theorem sturmLiouvilleHypergroup_expMonomial_mem_span_momentFun
    {A : ℝ → ℝ} (S : SturmLiouvilleHypergroup A) {φ : C(Set.Ici (0 : ℝ), ℂ)}
    (hφ : @IsExpMonomial (Set.Ici (0 : ℝ)) _ _ _ _ _ S.toCommHypergroup.toHypergroup φ) :
    φ ∈ Submodule.span ℂ
      {ψ : C(Set.Ici (0 : ℝ), ℂ) |
        ψ ∈ @variety (Set.Ici (0 : ℝ)) _ _ _ _ _ S.toCommHypergroup.toHypergroup φ ∧
        @IsMomentFun (Set.Ici (0 : ℝ)) _ _ _ _ _ S.toCommHypergroup.toHypergroup ψ} := by
  let _ : CommHypergroup (Set.Ici (0 : ℝ)) := S.toCommHypergroup
  obtain ⟨m, hmφ⟩ := (isExpMonomial_iff φ).mp hφ
  exact expMonomial_mem_span_momentFun_of_finrank_le_one hmφ.isExponential hmφ
    (S.finrank_mSineSubmodule_le_one hmφ.isExponential (variety φ))

/-- On a Sturm–Liouville hypergroup, every function in a synthesizable variety `V` lies in the
compact-open closure of the `ℂ`-linear span of the generalized moment functions in `V`. -/
theorem sturmLiouvilleHypergroup_mem_closure_span_momentFun
    {A : ℝ → ℝ} (S : SturmLiouvilleHypergroup A)
    {V : @Variety (Set.Ici (0 : ℝ)) _ _ _ _ _ S.toCommHypergroup.toHypergroup}
    (hV : @IsSynthesizable (Set.Ici (0 : ℝ)) _ _ _ _ _ S.toCommHypergroup.toHypergroup V)
    {f : C(Set.Ici (0 : ℝ), ℂ)} (hf : f ∈ V) :
    f ∈ closure (Submodule.span ℂ
      {ψ : C(Set.Ici (0 : ℝ), ℂ) |
        ψ ∈ V ∧
        @IsMomentFun (Set.Ici (0 : ℝ)) _ _ _ _ _ S.toCommHypergroup.toHypergroup ψ} :
      Set C(Set.Ici (0 : ℝ), ℂ)) := by
  let _ : CommHypergroup (Set.Ici (0 : ℝ)) := S.toCommHypergroup
  exact mem_closure_span_momentFun_of_isSynthesizable
    (fun φ hφ ↦ sturmLiouvilleHypergroup_expMonomial_mem_span_momentFun S hφ) hV hf

/-- On a Sturm–Liouville hypergroup, every function `f` in a synthesizable variety `V` is the
compact-open limit (and hence uniform limit on every compact set) of a sequence of `ℂ`-linear
combinations of generalized moment functions in `V`. -/
theorem sturmLiouvilleHypergroup_tendsto_compact_momentFun
    {A : ℝ → ℝ} (S : SturmLiouvilleHypergroup A)
    {V : @Variety (Set.Ici (0 : ℝ)) _ _ _ _ _ S.toCommHypergroup.toHypergroup}
    (hV : @IsSynthesizable (Set.Ici (0 : ℝ)) _ _ _ _ _ S.toCommHypergroup.toHypergroup V)
    {f : C(Set.Ici (0 : ℝ), ℂ)} (hf : f ∈ V) :
    ∃ u : ℕ → C(Set.Ici (0 : ℝ), ℂ),
      (∀ k : ℕ, u k ∈ Submodule.span ℂ
        {ψ : C(Set.Ici (0 : ℝ), ℂ) |
          ψ ∈ V ∧
          @IsMomentFun (Set.Ici (0 : ℝ)) _ _ _ _ _ S.toCommHypergroup.toHypergroup ψ}) ∧
      Tendsto u atTop (𝓝 f) ∧
      ∀ K : Set (Set.Ici (0 : ℝ)), IsCompact K →
        TendstoUniformlyOn (fun k x ↦ u k x) f atTop K := by
  let _ : CommHypergroup (Set.Ici (0 : ℝ)) := S.toCommHypergroup
  obtain ⟨u, hu_mem, hu_tend⟩ := exists_seq_tendsto_of_mem_closure
    (sturmLiouvilleHypergroup_mem_closure_span_momentFun S hV hf)
  exact ⟨u, hu_mem, hu_tend, fun _ hK ↦ tendstoUniformlyOn_of_tendsto_compactOpen hu_tend hK⟩

end SturmLiouvilleCorollaries

/-! ### Concrete intended-domain witnesses -/

section Witnesses

/-- Concrete witness for the polynomial hypergroup corollary: on `PolynomialHypergroup.chebyshevT`,
the sequence `n ↦ (n : ℂ) ^ 2` is the pointwise limit of `ℂ`-linear combinations of generalized
moment functions. -/
theorem chebyshevT_tendsto_pointwise_momentFun :
    ∃ u : ℕ → C(ℕ, ℂ),
      (∀ k : ℕ, u k ∈ Submodule.span ℂ
        {ψ : C(ℕ, ℂ) |
          @IsMomentFun ℕ _ _ _ _ _
            PolynomialHypergroup.chebyshevT.toCommHypergroup.toHypergroup ψ}) ∧
      ∀ n : ℕ, Tendsto (fun k ↦ u k n) atTop (𝓝 ((n : ℂ) ^ 2)) :=
  polynomialHypergroup_tendsto_pointwise_momentFun PolynomialHypergroup.chebyshevT
    (fun n : ℕ ↦ (n : ℂ) ^ 2)

/-- Concrete witness for the Sturm–Liouville hypergroup corollary: on
`SturmLiouvilleHypergroup.cosine`, `φ(x) = (x : ℂ) ^ 2` generates a finite-dimensional
synthesizable variety and is the uniform limit on compact sets of linear combinations of
generalized moment functions in `variety φ`. -/
theorem cosine_tendsto_compact_momentFun :
    let φ : C(Set.Ici (0 : ℝ), ℂ) :=
      ⟨fun t : Set.Ici (0 : ℝ) ↦ (t.1 : ℂ) ^ 2,
        (Complex.continuous_ofReal.comp continuous_subtype_val).pow 2⟩
    let V := @variety (Set.Ici (0 : ℝ)) _ _ _ _ _
      SturmLiouvilleHypergroup.cosine.toCommHypergroup.toHypergroup φ
    ∃ u : ℕ → C(Set.Ici (0 : ℝ), ℂ),
      (∀ k : ℕ, u k ∈ Submodule.span ℂ
        {ψ : C(Set.Ici (0 : ℝ), ℂ) |
          ψ ∈ V ∧
          @IsMomentFun (Set.Ici (0 : ℝ)) _ _ _ _ _
            SturmLiouvilleHypergroup.cosine.toCommHypergroup.toHypergroup ψ}) ∧
      Tendsto u atTop (𝓝 φ) ∧
      ∀ K : Set (Set.Ici (0 : ℝ)), IsCompact K →
        TendstoUniformlyOn (fun k x ↦ u k x) φ atTop K := by
  let _ : CommHypergroup (Set.Ici (0 : ℝ)) := SturmLiouvilleHypergroup.cosineCommHypergroup
  let φ : C(Set.Ici (0 : ℝ), ℂ) :=
    ⟨fun t : Set.Ici (0 : ℝ) ↦ (t.1 : ℂ) ^ 2,
      (Complex.continuous_ofReal.comp continuous_subtype_val).pow 2⟩
  let seq : ℕ → C(Set.Ici (0 : ℝ), ℂ) := fun k ↦ if k = 0 then 1 else φ
  have hms : IsMomentSeqFor (1 : C(Set.Ici (0 : ℝ), ℂ)) seq 1 := by
    refine ⟨SturmLiouvilleHypergroup.isExponential_one_cosine, rfl, fun k hk x y ↦ ?_⟩
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl | rfl
    · rw [Finset.sum_range_one]
      simpa [seq] using SturmLiouvilleHypergroup.isExponential_one_cosine.convEval_eq x y
    · rw [Finset.sum_range_succ, Finset.sum_range_one]
      simpa [seq, φ, mul_comm, add_comm] using SturmLiouvilleHypergroup.isMSine_one_sq_cosine x y
  have _ : FiniteDimensional ℂ (variety φ).toSubmodule := hms.isExpPoly (k := 1) le_rfl
  exact sturmLiouvilleHypergroup_tendsto_compact_momentFun SturmLiouvilleHypergroup.cosine
    (Variety.isSynthesizable_of_finiteDimensional (variety φ)) (mem_variety_self φ)

end Witnesses

end Papers.arxiv_2104_14295
