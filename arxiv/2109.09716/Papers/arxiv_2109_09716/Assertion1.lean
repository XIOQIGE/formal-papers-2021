module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evgenii Reznichenko, "Functions on products
   of pseudocompact spaces", arXiv:2109.09716, https://arxiv.org/abs/2109.09716, DOI:
   https://doi.org/10.1016/j.topol.2021.107935. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2109_09716.Corollary1

/-!
# Countable Products of Eberlein Compacta and Assertion 1 (``)

Formalizes unconditionally under standard Lean axioms:

1. **Countable products of Eberlein compact spaces**: any countable product
   $\prod_{n \in \mathbb{N}} Z_n$ of Eberlein compact spaces is an Eberlein compact space
   (`eberleinCompactSpace_pi_nat`).
2. **Assertion 1 (``, `scfps.tex`, lines 251–409)**: any $2$-$\beta$-extendable function
   $\Phi : X_1 \times X_2 \times X_3 \to \mathbb{R}$ on a product of three pseudocompact spaces
   extends to a separately continuous function on $\beta X_1 \times \beta X_2 \times \beta X_3$
   (`assertion_a1`, `assertion_a1_pi`).

## Main declarations

- `Papers.arxiv_2109_09716.eberleinCompactSpace_pi_nat`: a countable product of
  `EberleinCompactSpace` spaces is an `EberleinCompactSpace`.
- `Papers.arxiv_2109_09716.assertion_a1_lemma`: unlabelled intermediate Lemma inside Section 3
  Assertion 1 (`scfps.tex`, lines 257–406) extending $\Phi$ to $\beta X_1 \times Y_2 \times X_3$.
- `Papers.arxiv_2109_09716.assertion_a1`: Section 3 Assertion 1 (``) for ternary
  products $X_1 \times X_2 \times X_3$.
- `Papers.arxiv_2109_09716.assertion_a1_pi`: indexed-product form of Assertion 1 for any finite
  index type $\iota$ with $|\iota| \le 3$ and any `IsNBetaExtendable 2` function.

## Source correspondence

- `scfps.tex`:
  - Section 3 Assertion 1 (``, lines 251–409) and its internal unlabelled Lemma
    (lines 257–406): `eberleinCompactSpace_pi_nat`, `assertion_a1_lemma`, `assertion_a1`,
    `assertion_a1_pi`.

## Formalization Notes

None.
-/

public section

open Filter Function Set Topology
open scoped Topology

namespace Papers.arxiv_2109_09716

section EberleinCountableProduct

private noncomputable def unitSquash (r : ℝ) : ℝ := r / (1 + |r|)

private lemma unitSquash_zero : unitSquash 0 = 0 := by simp [unitSquash]

private lemma abs_unitSquash_lt_one (r : ℝ) : |unitSquash r| < 1 := by
  have hpos : (0 : ℝ) < 1 + |r| := by positivity
  rw [unitSquash, abs_div, abs_of_pos hpos, div_lt_one hpos]
  linarith

private lemma continuous_unitSquash : Continuous unitSquash :=
  continuous_id.div (continuous_const.add continuous_abs) fun _ ↦ by positivity

private lemma injective_unitSquash : Function.Injective unitSquash := by
  intro r₁ r₂ h
  have h1 : (0 : ℝ) < 1 + |r₁| := by positivity
  have h2 : (0 : ℝ) < 1 + |r₂| := by positivity
  have hcross : r₁ * (1 + |r₂|) = r₂ * (1 + |r₁|) := by
    have := congrArg (· * ((1 + |r₁|) * (1 + |r₂|))) h
    dsimp only [unitSquash] at this
    field_simp [h1.ne', h2.ne'] at this
    linarith
  have hsign : 0 ≤ r₁ ↔ 0 ≤ r₂ := by
    have hs₁ : 0 ≤ unitSquash r₁ ↔ 0 ≤ r₁ := div_nonneg_iff.trans (by
      constructor
      · rintro (⟨hr, _⟩ | ⟨_, hneg⟩)
        · exact hr
        · linarith
      · intro hr
        exact Or.inl ⟨hr, h1.le⟩)
    have hs₂ : 0 ≤ unitSquash r₂ ↔ 0 ≤ r₂ := div_nonneg_iff.trans (by
      constructor
      · rintro (⟨hr, _⟩ | ⟨_, hneg⟩)
        · exact hr
        · linarith
      · intro hr
        exact Or.inl ⟨hr, h2.le⟩)
    rw [← hs₁, ← hs₂, h]
  by_cases hr₁ : 0 ≤ r₁
  · have hr₂ : 0 ≤ r₂ := hsign.mp hr₁
    rw [abs_of_nonneg hr₁, abs_of_nonneg hr₂] at hcross
    linarith
  · have hr₁' : r₁ < 0 := lt_of_not_ge hr₁
    have hr₂' : r₂ < 0 := lt_of_not_ge (fun h2' ↦ hr₁ (hsign.mpr h2'))
    rw [abs_of_neg hr₁', abs_of_neg hr₂'] at hcross
    linarith

/-- Any countable product of Eberlein compact spaces is an Eberlein compact space (cited in
Section 3 Assertion 1, line 316). -/
theorem eberleinCompactSpace_pi_nat {Z : ℕ → Type*} [∀ n, TopologicalSpace (Z n)]
    [∀ n, TopologicalSpace.EberleinCompactSpace (Z n)] :
    TopologicalSpace.EberleinCompactSpace (∀ n, Z n) := by
  classical
  have hex : ∀ n : ℕ, ∃ (T : Type _)
      (φ : Z n → {f : T → ℝ | Tendsto f cofinite (𝓝 0)}), Topology.IsEmbedding φ := fun n ↦
    ((TopologicalSpace.eberleinCompactSpace_tfae (Z n)).out 1 3).mp
      (inferInstance : TopologicalSpace.EberleinCompactSpace (Z n))
  choose T φ hφ_emb using hex
  let ST := Σ n : ℕ, T n
  let Φ : (∀ n, Z n) → {f : ST → ℝ | Tendsto f cofinite (𝓝 0)} := fun z ↦
    ⟨fun ⟨n, t⟩ ↦ unitSquash ((φ n (z n)).1 t) / ((n : ℝ) + 1), by
      change Tendsto _ cofinite (𝓝 0)
      rw [Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      have hfin_n : ∀ n < N,
          {t : T n | ε ≤ |unitSquash ((φ n (z n)).1 t) / ((n : ℝ) + 1)|}.Finite := by
        intro n _
        have hcof : (fun t : T n ↦ unitSquash ((φ n (z n)).1 t) / ((n : ℝ) + 1)) ⁻¹'
            Metric.ball 0 ε ∈ cofinite := by
          have htend : Tendsto (fun t : T n ↦ unitSquash ((φ n (z n)).1 t) / ((n : ℝ) + 1))
              cofinite (𝓝 0) := by
            have h0 : Tendsto (fun t : T n ↦ unitSquash ((φ n (z n)).1 t)) cofinite (𝓝 0) := by
              simpa [unitSquash_zero, Function.comp_def] using
                (continuous_unitSquash.tendsto 0).comp (φ n (z n)).2
            simpa [zero_div] using h0.div_const ((n : ℝ) + 1)
          exact htend (Metric.ball_mem_nhds 0 hε)
        refine (Filter.mem_cofinite.mp hcof).subset fun t ht ↦ ?_
        simpa only [Set.mem_compl_iff, Set.mem_preimage, Metric.mem_ball, dist_zero_right,
          Real.norm_eq_abs, not_lt, Set.mem_ofPred_eq] using ht
      let bad : Set ST :=
        {p : ST | ε ≤ |unitSquash ((φ p.1 (z p.1)).1 p.2) / ((p.1 : ℝ) + 1)|}
      have hbad_sub : bad ⊆
          (Finset.range N).sigma (fun n ↦
            if hn : n < N then (hfin_n n hn).toFinset else ∅) := by
        rintro ⟨n, t⟩ hnt
        have hlt : n < N := by
          by_contra hge
          have hle : N ≤ n := Nat.le_of_not_lt hge
          have hposN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
          have hle' : (N : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hle
          have hbound : |unitSquash ((φ n (z n)).1 t) / ((n : ℝ) + 1)| < ε := by
            rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
            calc |unitSquash ((φ n (z n)).1 t)| / ((n : ℝ) + 1)
                < 1 / ((n : ℝ) + 1) :=
                  div_lt_div_of_pos_right (abs_unitSquash_lt_one _) (by positivity)
              _ ≤ 1 / ((N : ℝ) + 1) := one_div_le_one_div_of_le hposN hle'
              _ < ε := hN
          exact absurd hnt (not_le.mpr hbound)
        rw [Finset.coe_sigma, Set.mem_sigma_iff]
        refine ⟨Finset.mem_range.mpr hlt, ?_⟩
        simp only [hlt, ↓reduceDIte]
        exact (hfin_n n hlt).mem_toFinset.mpr hnt
      have hbad_fin : bad.Finite := (Finset.finite_toSet _).subset hbad_sub
      rw [Filter.eventually_cofinite]
      refine hbad_fin.subset fun ⟨n, t⟩ hmem ↦ ?_
      simpa [bad, Metric.mem_ball, dist_zero_right] using hmem⟩
  have hΦ_cont : Continuous Φ := by
    refine Continuous.subtype_mk (continuous_pi fun ⟨n, t⟩ ↦ ?_) _
    have hcomp1 : Continuous fun z : ∀ m, Z m ↦ (φ n (z n)).1 t :=
      (continuous_apply t).comp (continuous_subtype_val.comp
        ((hφ_emb n).continuous.comp (continuous_apply n)))
    exact (continuous_unitSquash.comp hcomp1).div_const ((n : ℝ) + 1)
  have hΦ_inj : Function.Injective Φ := by
    intro z₁ z₂ h
    ext n
    apply (hφ_emb n).injective
    ext t
    have ht := congrFun (congrArg Subtype.val h) ⟨n, t⟩
    dsimp only [Φ] at ht
    have hpos : ((n : ℝ) + 1) ≠ 0 := by positivity
    exact injective_unitSquash (div_left_inj₀ hpos |>.mp ht)
  have hΦ_emb : Topology.IsEmbedding Φ := (hΦ_cont.isClosedEmbedding hΦ_inj).isEmbedding
  exact TopologicalSpace.EberleinCompactSpace.of_isEmbedding_zeroAtInfty_pointwise hΦ_emb

end EberleinCountableProduct

section AssertionA1

private lemma separatelyContinuous₃_of_extends_slices {X₁ X₂ X₃ : Type*}
    [TopologicalSpace X₁] [TopologicalSpace X₂] [TopologicalSpace X₃]
    {Φ : X₁ × X₂ × X₃ → ℝ}
    (h12 : ∀ x₃ : X₃, ExtendsSeparatelyContinuous₂ fun p : X₁ × X₂ ↦ Φ (p.1, p.2, x₃))
    (h13 : ∀ x₂ : X₂, ExtendsSeparatelyContinuous₂ fun p : X₁ × X₃ ↦ Φ (p.1, x₂, p.2)) :
    IsSeparatelyContinuous₃ Φ := by
  refine ⟨fun x₂ x₃ ↦ ?_, fun x₁ x₃ ↦ ?_, fun x₁ x₂ ↦ ?_⟩
  · obtain ⟨g, hg_sc, hg_ext⟩ := h12 x₃
    have heq : (fun x₁ : X₁ ↦ Φ (x₁, x₂, x₃)) =
        fun x₁ ↦ g (stoneCechUnit x₁, stoneCechUnit x₂) :=
      funext fun x₁ ↦ (hg_ext x₁ x₂).symm
    rw [heq]
    exact (hg_sc.1 (stoneCechUnit x₂)).comp continuous_stoneCechUnit
  · obtain ⟨g, hg_sc, hg_ext⟩ := h12 x₃
    have heq : (fun x₂ : X₂ ↦ Φ (x₁, x₂, x₃)) =
        fun x₂ ↦ g (stoneCechUnit x₁, stoneCechUnit x₂) :=
      funext fun x₂ ↦ (hg_ext x₁ x₂).symm
    rw [heq]
    exact (hg_sc.2 (stoneCechUnit x₁)).comp continuous_stoneCechUnit
  · obtain ⟨g, hg_sc, hg_ext⟩ := h13 x₂
    have heq : (fun x₃ : X₃ ↦ Φ (x₁, x₂, x₃)) =
        fun x₃ ↦ g (stoneCechUnit x₁, stoneCechUnit x₃) :=
      funext fun x₃ ↦ (hg_ext x₁ x₃).symm
    rw [heq]
    exact (hg_sc.2 (stoneCechUnit x₁)).comp continuous_stoneCechUnit

/-- **Unlabelled Lemma inside Assertion 1** (`scfps.tex`, lines 257–406): if $X_1, X_2$ are
pseudocompact and $\Phi : X_1 \times X_2 \times X_3 \to \mathbb{R}$ is $2$-$\beta$-extendable,
then $\Phi$ extends to a separately continuous function
$\Psi : \beta X_1 \times Y_2 \times X_3 \to \mathbb{R}$, where $Y_2$ is `countableClosureHull X₂`.
-/
theorem assertion_a1_lemma {X₁ X₂ X₃ : Type*} [TopologicalSpace X₁] [TopologicalSpace X₂]
    [TopologicalSpace X₃] [TopologicalSpace.IsPseudocompact X₁]
    [TopologicalSpace.IsPseudocompact X₂]
    {Φ : X₁ × X₂ × X₃ → ℝ}
    (h12 : ∀ x₃ : X₃, ExtendsSeparatelyContinuous₂ fun p : X₁ × X₂ ↦ Φ (p.1, p.2, x₃))
    (h13 : ∀ x₂ : X₂, ExtendsSeparatelyContinuous₂ fun p : X₁ × X₃ ↦ Φ (p.1, x₂, p.2))
    (h23 : ∀ x₁ : X₁, ExtendsSeparatelyContinuous₂ fun p : X₂ × X₃ ↦ Φ (x₁, p.1, p.2)) :
    ∃ Ψ : StoneCech X₁ × countableClosureHull X₂ × X₃ → ℝ,
      IsSeparatelyContinuous₃ Ψ ∧
        ∀ (x₁ : X₁) (x₂ : X₂) (x₃ : X₃),
          Ψ (stoneCechUnit x₁,
            ⟨stoneCechUnit x₂, stoneCechUnit_mem_countableClosureHull x₂⟩, x₃) =
            Φ (x₁, x₂, x₃) := by
  classical
  have hΦ_sc : IsSeparatelyContinuous₃ Φ := separatelyContinuous₃_of_extends_slices h12 h13
  let hat_g : X₃ → StoneCech X₁ × StoneCech X₂ → ℝ := fun z ↦ Classical.choose (h12 z)
  have hhat_g_sc : ∀ z : X₃, TopologicalSpace.SeparatelyContinuous (hat_g z) :=
    fun z ↦ (Classical.choose_spec (h12 z)).1
  have hhat_g_ext : ∀ (z : X₃) (x₁ : X₁) (x₂ : X₂),
      hat_g z (stoneCechUnit x₁, stoneCechUnit x₂) = Φ (x₁, x₂, z) :=
    fun z x₁ x₂ ↦ (Classical.choose_spec (h12 z)).2 x₁ x₂
  let Ψ : StoneCech X₁ × countableClosureHull X₂ × X₃ → ℝ := fun p ↦
    hat_g p.2.2 (p.1, p.2.1.1)
  refine ⟨Ψ, ⟨fun y₂ y₃ ↦ ?_, fun y₁ y₃ ↦ ?_, fun y₁ y₂ ↦ ?_⟩, fun x₁ x₂ x₃ ↦ ?_⟩
  · exact (hhat_g_sc y₃).1 y₂.1
  · exact ((hhat_g_sc y₃).2 y₁).comp continuous_subtype_val
  · have hy₂_mem := y₂.2
    rw [mem_countableClosureHull_iff] at hy₂_mem
    obtain ⟨M, hMcnt, hy₂_cl⟩ := hy₂_mem
    have hMne : M.Nonempty := by
      by_contra hMempty
      rw [Set.not_nonempty_iff_eq_empty] at hMempty
      subst hMempty
      simp at hy₂_cl
    obtain ⟨p, hp⟩ := hMcnt.exists_surjective hMne
    let fn : ℕ → X₁ × X₃ → ℝ := fun n q ↦ Φ (q.1, (p n).1, q.2)
    have hfn_sc : ∀ n : ℕ, TopologicalSpace.SeparatelyContinuous (fn n) := fun n ↦
      ⟨fun x₃ ↦ hΦ_sc.1 (p n).1 x₃, fun x₁ ↦ hΦ_sc.2.2 x₁ (p n).1⟩
    let φn : ∀ n : ℕ, X₁ → PointwiseContinuousMap X₃ ℝ := fun n ↦
      curryPointwise₂ (hfn_sc n)
    have hEn_eb : ∀ n : ℕ, TopologicalSpace.EberleinCompactSpace (Set.range (φn n)) := fun n ↦
      eberleinCompactSpace_range_of_extends_both (hfn_sc n) (h13 (p n).1)
    let φn₀ : ∀ n : ℕ, X₁ → Set.range (φn n) := fun n x₁ ↦ ⟨φn n x₁, Set.mem_range_self x₁⟩
    have hφn₀_cont : ∀ n : ℕ, Continuous (φn₀ n) := fun n ↦
      (continuous_curryPointwise₂ (hfn_sc n)).subtype_mk _
    let hat_φn : ∀ n : ℕ, StoneCech X₁ → Set.range (φn n) := fun n ↦
      stoneCechExtend (hφn₀_cont n)
    have hhat_φn_eq : ∀ (n : ℕ) (z : X₃) (w : StoneCech X₁),
        hat_g z (w, stoneCechUnit (p n).1) = (hat_φn n w).1 z := by
      intro n z w
      have h1 : Continuous fun y : StoneCech X₁ ↦ hat_g z (y, stoneCechUnit (p n).1) :=
        (hhat_g_sc z).1 (stoneCechUnit (p n).1)
      have h2 : Continuous fun y : StoneCech X₁ ↦ (hat_φn n y).1 z :=
        ((PointwiseContinuousMap.continuous_eval_const z).comp continuous_subtype_val).comp
          (continuous_stoneCechExtend (hφn₀_cont n))
      refine congrFun (h1.ext_on denseRange_stoneCechUnit h2 fun _ ⟨x₁, hx₁⟩ ↦ ?_) w
      subst hx₁
      have hext : hat_φn n (stoneCechUnit x₁) = φn₀ n x₁ :=
        stoneCechExtend_stoneCechUnit (hφn₀_cont n) x₁
      rw [hext]
      dsimp only [φn₀, φn]
      rw [curryPointwise₂_apply]
      exact hhat_g_ext z x₁ (p n).1
    let E := ∀ n : ℕ, Set.range (φn n)
    let _ : TopologicalSpace E := inferInstance
    have hE_eb : TopologicalSpace.EberleinCompactSpace E :=
      eberleinCompactSpace_pi_nat
    let φ : X₁ → E := fun x₁ n ↦ φn₀ n x₁
    have hφ_cont : Continuous φ := continuous_pi fun n ↦ hφn₀_cont n
    let K : Set E := Set.range φ
    have hK_ps : TopologicalSpace.IsPseudocompact K :=
      TopologicalSpace.IsPseudocompact.range hφ_cont
    have hK_cpt : IsCompact K := isCompact_of_eberleinCompactSpace_isPseudocompact K
    have : CompactSpace K := isCompact_iff_compactSpace.mp hK_cpt
    have : T2Space K := inferInstance
    let φ₀ : X₁ → K := fun x₁ ↦ ⟨φ x₁, Set.mem_range_self x₁⟩
    have hφ₀_cont : Continuous φ₀ := hφ_cont.subtype_mk _
    let hat_φ : StoneCech X₁ → K := stoneCechExtend hφ₀_cont
    obtain ⟨y₁', hy₁'⟩ := (hat_φ y₁).2
    have hy₁'_coord : ∀ n : ℕ, φn n y₁' = (hat_φn n y₁).1 := fun n ↦ by
      have h1 : Continuous fun w : StoneCech X₁ ↦ (hat_φ w).1 n :=
        (continuous_apply n).comp
          (continuous_subtype_val.comp (continuous_stoneCechExtend hφ₀_cont))
      have h2 : Continuous fun w : StoneCech X₁ ↦ hat_φn n w :=
        continuous_stoneCechExtend (hφn₀_cont n)
      have heq_fn := h1.ext_on denseRange_stoneCechUnit h2 fun _ ⟨x₁, hx₁⟩ ↦ by
        subst hx₁
        have hext₁ : hat_φ (stoneCechUnit x₁) = φ₀ x₁ :=
          stoneCechExtend_stoneCechUnit hφ₀_cont x₁
        have hext₂ : hat_φn n (stoneCechUnit x₁) = φn₀ n x₁ :=
          stoneCechExtend_stoneCechUnit (hφn₀_cont n) x₁
        dsimp only
        rw [hext₁, hext₂]
      have hval := congrFun heq_fn y₁
      have hny : (hat_φ y₁).1 n = φ y₁' n := congrFun hy₁'.symm n
      rw [hny] at hval
      exact congrArg Subtype.val hval
    have hh3_eq : (fun z : X₃ ↦ Ψ (y₁, y₂, z)) =
        fun z : X₃ ↦ Ψ (stoneCechUnit y₁', y₂, z) := by
      ext z
      change hat_g z (y₁, y₂.1) = hat_g z (stoneCechUnit y₁', y₂.1)
      have hcl_agree : Set.EqOn (fun y : StoneCech X₂ ↦ hat_g z (y₁, y))
          (fun y : StoneCech X₂ ↦ hat_g z (stoneCechUnit y₁', y))
          (closure (stoneCechUnit '' M)) := by
        refine Set.EqOn.closure ?_ ((hhat_g_sc z).2 y₁) ((hhat_g_sc z).2 (stoneCechUnit y₁'))
        rintro _ ⟨m, hmM, rfl⟩
        obtain ⟨n, hn⟩ := hp ⟨m, hmM⟩
        have hpn : (p n).1 = m := congrArg Subtype.val hn
        rw [← hpn]
        dsimp only
        rw [hhat_φn_eq n z y₁, ← hy₁'_coord n]
        dsimp only [φn]
        rw [curryPointwise₂_apply]
        exact (hhat_g_ext z y₁' (p n).1).symm
      exact hcl_agree hy₂_cl
    let q : X₂ × X₃ → ℝ := fun r ↦ Φ (y₁', r.1, r.2)
    have hq_sc : TopologicalSpace.SeparatelyContinuous q :=
      ⟨fun x₃ ↦ hΦ_sc.2.1 y₁' x₃, fun x₂ ↦ hΦ_sc.2.2 y₁' x₂⟩
    let ψ : X₂ → PointwiseContinuousMap X₃ ℝ := curryPointwise₂ hq_sc
    have hQ_eb : TopologicalSpace.EberleinCompactSpace (Set.range ψ) :=
      eberleinCompactSpace_range_of_extends_both hq_sc (h23 y₁')
    let ψ₀ : X₂ → Set.range ψ := fun x₂ ↦ ⟨ψ x₂, Set.mem_range_self x₂⟩
    have hψ₀_cont : Continuous ψ₀ := (continuous_curryPointwise₂ hq_sc).subtype_mk _
    let hat_ψ : StoneCech X₂ → Set.range ψ := stoneCechExtend hψ₀_cont
    obtain ⟨y₂', hy₂'⟩ := (hat_ψ y₂.1).2
    have hhat_ψ_eq : ∀ z : X₃, hat_g z (stoneCechUnit y₁', y₂.1) = Φ (y₁', y₂', z) := by
      intro z
      have h1 : Continuous fun y : StoneCech X₂ ↦ hat_g z (stoneCechUnit y₁', y) :=
        (hhat_g_sc z).2 (stoneCechUnit y₁')
      have h2 : Continuous fun y : StoneCech X₂ ↦ (hat_ψ y).1 z :=
        ((PointwiseContinuousMap.continuous_eval_const z).comp continuous_subtype_val).comp
          (continuous_stoneCechExtend hψ₀_cont)
      have heq_y := congrFun (h1.ext_on denseRange_stoneCechUnit h2 fun _ ⟨x₂, hx₂⟩ ↦ by
        subst hx₂
        have hext : hat_ψ (stoneCechUnit x₂) = ψ₀ x₂ :=
          stoneCechExtend_stoneCechUnit hψ₀_cont x₂
        rw [hext]
        dsimp only [ψ₀, ψ]
        rw [curryPointwise₂_apply]
        exact hhat_g_ext z y₁' x₂) y₂.1
      rw [heq_y, ← hy₂']
      dsimp only [ψ]
      rw [curryPointwise₂_apply]
    have hh3_eq2 : (fun z : X₃ ↦ Ψ (y₁, y₂, z)) = fun z : X₃ ↦ Φ (y₁', y₂', z) := by
      ext z
      rw [congrFun hh3_eq z]
      exact hhat_ψ_eq z
    change Continuous fun z : X₃ ↦ Ψ (y₁, y₂, z)
    rw [hh3_eq2]
    exact hΦ_sc.2.2 y₁' y₂'
  · exact hhat_g_ext x₃ x₁ x₂

universe u₁ u₂ u₃ in
/-- **Assertion 1 (``, `scfps.tex`, lines 251–409)**: let $X_1, X_2, X_3$ be
pseudocompact spaces and let $\Phi : X_1 \times X_2 \times X_3 \to \mathbb{R}$ be
$2$-$\beta$-extendable (every two-coordinate fiber restriction extends to a separately continuous
function on the product of their Stone–Čech compactifications). Then $\Phi$ extends to a
separately continuous function $\hat{\Phi} : \beta X_1 \times \beta X_2 \times \beta X_3 \to
\mathbb{R}$. -/
theorem assertion_a1 {X₁ : Type u₁} {X₂ : Type u₂} {X₃ : Type u₃}
    [TopologicalSpace X₁] [TopologicalSpace X₂] [TopologicalSpace X₃]
    [TopologicalSpace.IsPseudocompact X₁] [TopologicalSpace.IsPseudocompact X₂]
    [TopologicalSpace.IsPseudocompact X₃] {Φ : X₁ × X₂ × X₃ → ℝ}
    (h12 : ∀ x₃ : X₃, ExtendsSeparatelyContinuous₂ fun p : X₁ × X₂ ↦ Φ (p.1, p.2, x₃))
    (h13 : ∀ x₂ : X₂, ExtendsSeparatelyContinuous₂ fun p : X₁ × X₃ ↦ Φ (p.1, x₂, p.2))
    (h23 : ∀ x₁ : X₁, ExtendsSeparatelyContinuous₂ fun p : X₂ × X₃ ↦ Φ (x₁, p.1, p.2)) :
    ExtendsSeparatelyContinuous₃ Φ := by
  by_cases hne₁ : Nonempty X₁
  · by_cases hne₂ : Nonempty X₂
    · by_cases hne₃ : Nonempty X₃
      · have : Nonempty X₁ := hne₁
        have : Nonempty X₂ := hne₂
        have : Nonempty X₃ := hne₃
        obtain ⟨Ψ, hΨ_sc, hΨ_ext⟩ := assertion_a1_lemma h12 h13 h23
        have : CompactSpace (StoneCech X₁) := inferInstance
        have : CountablyCompactSpace (StoneCech X₁) := inferInstance
        have : CountablyCompactSpace (countableClosureHull X₂) :=
          countablyCompactSpace_countableClosureHull X₂
        obtain ⟨hatΨ, hhatΨ_sc, hhatΨ_ext⟩ := corollary_c1 hΨ_sc
        let e₁ : StoneCech X₁ ≃ₜ StoneCech (StoneCech X₁) :=
          (stoneCechStoneCechHomeomorph X₁).symm
        let e₂ : StoneCech X₂ ≃ₜ StoneCech (countableClosureHull X₂) :=
          (stoneCechCountableClosureHullHomeomorph X₂).symm
        refine ⟨fun p ↦ hatΨ (e₁ p.1, e₂ p.2.1, p.2.2), ⟨fun y₂ y₃ ↦ ?_, fun y₁ y₃ ↦ ?_,
          fun y₁ y₂ ↦ ?_⟩, fun x₁ x₂ x₃ ↦ ?_⟩
        · exact (hhatΨ_sc.1 (e₂ y₂) y₃).comp e₁.continuous
        · exact (hhatΨ_sc.2.1 (e₁ y₁) y₃).comp e₂.continuous
        · exact hhatΨ_sc.2.2 (e₁ y₁) (e₂ y₂)
        · have he₁ : e₁ (stoneCechUnit x₁) = stoneCechUnit (stoneCechUnit x₁) := rfl
          have he₂ : e₂ (stoneCechUnit x₂) =
              stoneCechUnit ⟨stoneCechUnit x₂, stoneCechUnit_mem_countableClosureHull x₂⟩ := by
            apply (stoneCechCountableClosureHullHomeomorph X₂).injective
            rw [(stoneCechCountableClosureHullHomeomorph X₂).apply_symm_apply]
            exact (stoneCechCountableClosureHullHomeomorph_stoneCechUnit
              ⟨stoneCechUnit x₂, stoneCechUnit_mem_countableClosureHull x₂⟩).symm
          dsimp only
          rw [he₁, he₂, hhatΨ_ext, hΨ_ext]
      · have : IsEmpty X₃ := not_nonempty_iff.mp hne₃
        have : IsEmpty (StoneCech X₃) := isEmpty_stoneCech
        refine ⟨fun p ↦ isEmptyElim p.2.2,
          ⟨fun _ y₃ ↦ isEmptyElim y₃, fun _ y₃ ↦ isEmptyElim y₃, fun _ _ ↦ ?_⟩,
          fun _ _ x₃ ↦ isEmptyElim x₃⟩
        exact continuous_iff_continuousAt.mpr fun y₃ ↦ isEmptyElim y₃
    · have : IsEmpty X₂ := not_nonempty_iff.mp hne₂
      have : IsEmpty (StoneCech X₂) := isEmpty_stoneCech
      refine ⟨fun p ↦ isEmptyElim p.2.1,
        ⟨fun y₂ _ ↦ isEmptyElim y₂, fun _ _ ↦ ?_, fun _ y₂ ↦ isEmptyElim y₂⟩,
        fun _ x₂ _ ↦ isEmptyElim x₂⟩
      exact continuous_iff_continuousAt.mpr fun y₂ ↦ isEmptyElim y₂
  · have : IsEmpty X₁ := not_nonempty_iff.mp hne₁
    have : IsEmpty (StoneCech X₁) := isEmpty_stoneCech
    refine ⟨fun p ↦ isEmptyElim p.1,
      ⟨fun _ _ ↦ ?_, fun y₁ _ ↦ isEmptyElim y₁, fun y₁ _ ↦ isEmptyElim y₁⟩,
      fun x₁ _ _ ↦ isEmptyElim x₁⟩
    exact continuous_iff_continuousAt.mpr fun y₁ ↦ isEmptyElim y₁

private noncomputable def pairToSubset {ι : Type*} {Y : ι → Type*} {a b : ι}
    (p : Y a × Y b) (u : ({a, b} : Set ι)) : Y u.1 := by
  classical
  exact if hau : u.1 = a then Eq.rec (motive := fun x _ ↦ Y x) p.1 hau.symm
    else
      have hub : b = u.1 := (Set.mem_singleton_iff.mp (Or.resolve_left u.2 hau)).symm
      Eq.rec (motive := fun x _ ↦ Y x) p.2 hub

private lemma pairToSubset_left {ι : Type*} {Y : ι → Type*} {a b : ι} (p : Y a × Y b) :
    pairToSubset p ⟨a, Set.mem_insert a _⟩ = p.1 := by
  classical
  simp [pairToSubset]

private lemma pairToSubset_right {ι : Type*} {Y : ι → Type*} {a b : ι} (hab : a ≠ b)
    (p : Y a × Y b) :
    pairToSubset p ⟨b, Set.mem_insert_of_mem a (Set.mem_singleton b)⟩ = p.2 := by
  classical
  simp [pairToSubset, hab.symm]

private lemma extendsSeparatelyContinuous₂_of_isNBetaExtendable {ι : Type*} {X : ι → Type*}
    [∀ i, TopologicalSpace (X i)] {Φ : (∀ i, X i) → ℝ} (hΦ : IsNBetaExtendable 2 Φ)
    {a b : ι} (hab : a ≠ b) (y : ∀ k : (({a, b} : Set ι)ᶜ : Set ι), X k.1)
    [Nonempty (X a)] [Nonempty (X b)] :
    ExtendsSeparatelyContinuous₂
      fun p : X a × X b ↦ Φ (spliceSet ({a, b} : Set ι) y (pairToSubset p)) := by
  classical
  let B : Set ι := {a, b}
  have hBfin : B.Finite := (Set.finite_singleton b).insert a
  have hBcard : B.ncard ≤ 2 := by
    have hle := Set.ncard_insert_le a ({b} : Set ι)
    simp only [Set.ncard_singleton] at hle
    exact hle
  obtain ⟨g, hg_sc, hg_ext⟩ := hΦ B hBfin hBcard y
  let z₀a : StoneCech (X a) := stoneCechUnit (Classical.arbitrary (X a))
  let z₀b : StoneCech (X b) := stoneCechUnit (Classical.arbitrary (X b))
  let ua : B := ⟨a, Set.mem_insert a _⟩
  let ub : B := ⟨b, Set.mem_insert_of_mem a (Set.mem_singleton b)⟩
  refine ⟨fun p ↦ g (pairToSubset (Y := fun i ↦ StoneCech (X i)) p),
    ⟨fun z₂ ↦ ?_, fun z₁ ↦ ?_⟩, fun xa xb ↦ ?_⟩
  · have heq : (fun z₁ ↦ g (pairToSubset (Y := fun i ↦ StoneCech (X i)) (z₁, z₂))) =
        fun z₁ ↦ g (singleUpdate (pairToSubset (Y := fun i ↦ StoneCech (X i)) (z₀a, z₂))
          ua z₁) := by
      ext z₁
      congr 1
      ext ⟨u, hu⟩
      by_cases hau : u = a
      · subst hau
        have hu_eq : (⟨u, hu⟩ : B) = ua := rfl
        rw [hu_eq, singleUpdate_self]
        exact pairToSubset_left (Y := fun i ↦ StoneCech (X i)) (z₁, z₂)
      · have hub : u = b := Set.mem_singleton_iff.mp (Or.resolve_left hu hau)
        subst hub
        have hne : (⟨u, hu⟩ : B) ≠ ua := fun h ↦ hau (congrArg Subtype.val h)
        rw [singleUpdate_of_ne _ hne]
        change pairToSubset (Y := fun i ↦ StoneCech (X i)) (z₁, z₂)
            ⟨u, Set.mem_insert_of_mem a (Set.mem_singleton u)⟩ =
          pairToSubset (Y := fun i ↦ StoneCech (X i)) (z₀a, z₂)
            ⟨u, Set.mem_insert_of_mem a (Set.mem_singleton u)⟩
        rw [pairToSubset_right hab, pairToSubset_right hab]
    rw [heq]
    exact hg_sc ua (pairToSubset (Y := fun i ↦ StoneCech (X i)) (z₀a, z₂))
  · have heq : (fun z₂ ↦ g (pairToSubset (Y := fun i ↦ StoneCech (X i)) (z₁, z₂))) =
        fun z₂ ↦ g (singleUpdate (pairToSubset (Y := fun i ↦ StoneCech (X i)) (z₁, z₀b))
          ub z₂) := by
      ext z₂
      congr 1
      ext ⟨u, hu⟩
      by_cases hub : u = b
      · subst hub
        have hu_eq : (⟨u, hu⟩ : B) = ub := rfl
        rw [hu_eq, singleUpdate_self]
        exact pairToSubset_right (Y := fun i ↦ StoneCech (X i)) hab (z₁, z₂)
      · have hau : u = a := Or.resolve_right hu hub
        subst hau
        have hne : (⟨u, hu⟩ : B) ≠ ub := fun h ↦ hub (congrArg Subtype.val h)
        rw [singleUpdate_of_ne _ hne]
        change pairToSubset (Y := fun i ↦ StoneCech (X i)) (z₁, z₂) ⟨u, Set.mem_insert u _⟩ =
          pairToSubset (Y := fun i ↦ StoneCech (X i)) (z₁, z₀b) ⟨u, Set.mem_insert u _⟩
        rw [pairToSubset_left, pairToSubset_left]
    rw [heq]
    exact hg_sc ub (pairToSubset (Y := fun i ↦ StoneCech (X i)) (z₁, z₀b))
  · have htoB : pairToSubset (Y := fun i ↦ StoneCech (X i))
        (stoneCechUnit xa, stoneCechUnit xb) =
        fun u : B ↦ stoneCechUnit (pairToSubset (Y := X) (xa, xb) u) := by
      ext ⟨u, hu⟩
      by_cases hau : u = a
      · subst hau
        change pairToSubset (Y := fun i ↦ StoneCech (X i))
            (stoneCechUnit xa, stoneCechUnit xb) ⟨u, Set.mem_insert u _⟩ =
          stoneCechUnit (pairToSubset (Y := X) (xa, xb) ⟨u, Set.mem_insert u _⟩)
        rw [pairToSubset_left, pairToSubset_left]
      · have hub : u = b := Set.mem_singleton_iff.mp (Or.resolve_left hu hau)
        subst hub
        change pairToSubset (Y := fun i ↦ StoneCech (X i))
            (stoneCechUnit xa, stoneCechUnit xb)
            ⟨u, Set.mem_insert_of_mem a (Set.mem_singleton u)⟩ =
          stoneCechUnit (pairToSubset (Y := X) (xa, xb)
            ⟨u, Set.mem_insert_of_mem a (Set.mem_singleton u)⟩)
        rw [pairToSubset_right hab, pairToSubset_right hab]
    dsimp only
    rw [htoB, hg_ext (pairToSubset (Y := X) (xa, xb))]
    rfl

private noncomputable def piFromFin3 {ι : Type*} {X : ι → Type*} (e : Fin 3 ≃ ι)
    (p : X (e 0) × X (e 1) × X (e 2)) (i : ι) : X i := by
  classical
  exact if h0 : i = e 0 then Eq.rec (motive := fun x _ ↦ X x) p.1 h0.symm
    else if h1 : i = e 1 then Eq.rec (motive := fun x _ ↦ X x) p.2.1 h1.symm
    else Eq.rec (motive := fun x _ ↦ X x) p.2.2 (show e 2 = i from by
      obtain ⟨k, rfl⟩ := e.surjective i
      fin_cases k
      · exact False.elim (h0 rfl)
      · exact False.elim (h1 rfl)
      · rfl)

private lemma piFromFin3_e0 {ι : Type*} {X : ι → Type*} (e : Fin 3 ≃ ι)
    (p : X (e 0) × X (e 1) × X (e 2)) : piFromFin3 e p (e 0) = p.1 := by
  classical
  simp [piFromFin3]

private lemma piFromFin3_e1 {ι : Type*} {X : ι → Type*} (e : Fin 3 ≃ ι)
    (p : X (e 0) × X (e 1) × X (e 2)) : piFromFin3 e p (e 1) = p.2.1 := by
  classical
  have h10 : e 1 ≠ e 0 := e.injective.ne (by decide)
  simp [piFromFin3, h10]

private lemma piFromFin3_e2 {ι : Type*} {X : ι → Type*} (e : Fin 3 ≃ ι)
    (p : X (e 0) × X (e 1) × X (e 2)) : piFromFin3 e p (e 2) = p.2.2 := by
  classical
  have h20 : e 2 ≠ e 0 := e.injective.ne (by decide)
  have h21 : e 2 ≠ e 1 := e.injective.ne (by decide)
  simp [piFromFin3, h20, h21]

private lemma piFromFin3_eq_self {ι : Type*} {X : ι → Type*} (e : Fin 3 ≃ ι) (x : ∀ i, X i) :
    piFromFin3 e (x (e 0), x (e 1), x (e 2)) = x := by
  ext i
  obtain ⟨k, rfl⟩ := e.surjective i
  fin_cases k <;> simp [piFromFin3_e0, piFromFin3_e1, piFromFin3_e2]

private noncomputable def singleOutsidePair {ι : Type*} {X : ι → Type*} {a b c : ι}
    (hc_eq : ∀ k : ι, k ∉ ({a, b} : Set ι) → k = c) (val : X c) :
    ∀ k : (({a, b} : Set ι)ᶜ : Set ι), X k.1 := fun ⟨k, hk⟩ ↦
  Eq.rec (motive := fun x _ ↦ X x) val (hc_eq k hk).symm

private lemma singleOutsidePair_apply {ι : Type*} {X : ι → Type*} {a b c : ι}
    (hac : c ≠ a) (hbc : c ≠ b) (hc_eq : ∀ k : ι, k ∉ ({a, b} : Set ι) → k = c) (val : X c) :
    singleOutsidePair hc_eq val ⟨c, by simp [hac, hbc]⟩ = val := by
  simp [singleOutsidePair]

/-- Indexed-product form of Assertion 1 (``): for any finite index type $\iota$ with
$|\iota| \le 3$ and pseudocompact spaces $X_i$ ($i \in \iota$), every $2$-$\beta$-extendable
function $\Phi : \prod_{i \in \iota} X_i \to \mathbb{R}$ extends to a separately continuous
function on $\prod_{i \in \iota} \beta X_i$. -/
theorem assertion_a1_pi {ι : Type*} [Finite ι] (hcard : Nat.card ι ≤ 3) {X : ι → Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, TopologicalSpace.IsPseudocompact (X i)]
    {Φ : (∀ i, X i) → ℝ} (hΦ : IsNBetaExtendable 2 Φ) :
    ExtendsSeparatelyContinuousPi Φ := by
  classical
  by_cases hne : ∀ i, Nonempty (X i)
  · have : ∀ i, Nonempty (X i) := hne
    by_cases hle2 : Nat.card ι ≤ 2
    · have hUfin : (Set.univ : Set ι).Finite := Set.finite_univ
      have hUcard : (Set.univ : Set ι).ncard ≤ 2 := by
        simpa [Set.ncard_univ] using hle2
      let y₀ : ∀ c : ((Set.univ : Set ι)ᶜ : Set ι), X c.1 :=
        fun c ↦ False.elim (c.2 (Set.mem_univ _))
      obtain ⟨g, hg_sc, hg_ext⟩ := hΦ Set.univ hUfin hUcard y₀
      let toU : (∀ i, StoneCech (X i)) → ∀ b : (Set.univ : Set ι), StoneCech (X b.1) :=
        fun z b ↦ z b.1
      refine ⟨fun z ↦ g (toU z), fun i z ↦ ?_, fun x ↦ ?_⟩
      · have heq : (fun u ↦ g (toU (singleUpdate z i u))) =
            fun u ↦ g (singleUpdate (toU z) ⟨i, Set.mem_univ i⟩ u) := by
          ext u
          congr 1
          ext ⟨j, hj⟩
          by_cases hji : j = i
          · subst hji
            simp [toU]
          · have hne_j : (⟨j, hj⟩ : (Set.univ : Set ι)) ≠ ⟨i, Set.mem_univ i⟩ :=
              fun h ↦ hji (congrArg Subtype.val h)
            simp [toU, hji, hne_j]
        change Continuous fun u ↦ g (toU (singleUpdate z i u))
        rw [heq]
        exact hg_sc ⟨i, Set.mem_univ i⟩ (toU z)
      · dsimp only [toU]
        rw [hg_ext (fun b ↦ x b.1)]
        simp only [fiberRestrict_apply]
        congr 1
        ext i
        simp
    · have hcard3 : Nat.card ι = 3 := by omega
      let _ : Fintype ι := Fintype.ofFinite ι
      have hft3 : Fintype.card ι = 3 := by simpa [Nat.card_eq_fintype_card] using hcard3
      let e : Fin 3 ≃ ι := (Fintype.equivFinOfCardEq hft3).symm
      let Φ' : X (e 0) × X (e 1) × X (e 2) → ℝ := fun p ↦ Φ (piFromFin3 e p)
      have h12 : ∀ x₃ : X (e 2),
          ExtendsSeparatelyContinuous₂ fun p : X (e 0) × X (e 1) ↦ Φ' (p.1, p.2, x₃) := by
        intro x₃
        have hab : e 0 ≠ e 1 := e.injective.ne (by decide)
        have h20 : e 2 ≠ e 0 := e.injective.ne (by decide)
        have h21 : e 2 ≠ e 1 := e.injective.ne (by decide)
        have hc_eq : ∀ k : ι, k ∉ ({e 0, e 1} : Set ι) → k = e 2 := by
          intro k hk
          obtain ⟨m, rfl⟩ := e.surjective k
          fin_cases m
          · exact False.elim (hk (Set.mem_insert _ _))
          · exact False.elim (hk (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
          · rfl
        let y := singleOutsidePair hc_eq x₃
        have heq : (fun p : X (e 0) × X (e 1) ↦ Φ' (p.1, p.2, x₃)) =
            fun p : X (e 0) × X (e 1) ↦
              Φ (spliceSet ({e 0, e 1} : Set ι) y (pairToSubset p)) := by
          ext ⟨x₁, x₂⟩
          dsimp only [Φ']
          congr 1
          ext i
          obtain ⟨m, rfl⟩ := e.surjective i
          have hm : m = 0 ∨ m = 1 ∨ m = 2 := by fin_cases m <;> simp
          rcases hm with rfl | rfl | rfl
          · rw [piFromFin3_e0, spliceSet_apply_of_mem (Set.mem_insert (e 0) _)]
            exact (pairToSubset_left (x₁, x₂)).symm
          · rw [piFromFin3_e1,
              spliceSet_apply_of_mem (Set.mem_insert_of_mem (e 0) (Set.mem_singleton (e 1)))]
            exact (pairToSubset_right hab (x₁, x₂)).symm
          · have hnot : e 2 ∉ ({e 0, e 1} : Set ι) := by simp [h20, h21]
            rw [piFromFin3_e2, spliceSet_apply_of_notMem hnot]
            exact (singleOutsidePair_apply h20 h21 hc_eq x₃).symm
        rw [heq]
        exact extendsSeparatelyContinuous₂_of_isNBetaExtendable hΦ hab y
      have h13 : ∀ x₂ : X (e 1),
          ExtendsSeparatelyContinuous₂ fun p : X (e 0) × X (e 2) ↦ Φ' (p.1, x₂, p.2) := by
        intro x₂
        have hab : e 0 ≠ e 2 := e.injective.ne (by decide)
        have h10 : e 1 ≠ e 0 := e.injective.ne (by decide)
        have h12' : e 1 ≠ e 2 := e.injective.ne (by decide)
        have hc_eq : ∀ k : ι, k ∉ ({e 0, e 2} : Set ι) → k = e 1 := by
          intro k hk
          obtain ⟨m, rfl⟩ := e.surjective k
          fin_cases m
          · exact False.elim (hk (Set.mem_insert _ _))
          · rfl
          · exact False.elim (hk (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
        let y := singleOutsidePair hc_eq x₂
        have heq : (fun p : X (e 0) × X (e 2) ↦ Φ' (p.1, x₂, p.2)) =
            fun p : X (e 0) × X (e 2) ↦
              Φ (spliceSet ({e 0, e 2} : Set ι) y (pairToSubset p)) := by
          ext ⟨x₁, x₃⟩
          dsimp only [Φ']
          congr 1
          ext i
          obtain ⟨m, rfl⟩ := e.surjective i
          have hm : m = 0 ∨ m = 1 ∨ m = 2 := by fin_cases m <;> simp
          rcases hm with rfl | rfl | rfl
          · rw [piFromFin3_e0, spliceSet_apply_of_mem (Set.mem_insert (e 0) _)]
            exact (pairToSubset_left (x₁, x₃)).symm
          · have hnot : e 1 ∉ ({e 0, e 2} : Set ι) := by simp [h10, h12']
            rw [piFromFin3_e1, spliceSet_apply_of_notMem hnot]
            exact (singleOutsidePair_apply h10 h12' hc_eq x₂).symm
          · rw [piFromFin3_e2,
              spliceSet_apply_of_mem (Set.mem_insert_of_mem (e 0) (Set.mem_singleton (e 2)))]
            exact (pairToSubset_right hab (x₁, x₃)).symm
        rw [heq]
        exact extendsSeparatelyContinuous₂_of_isNBetaExtendable hΦ hab y
      have h23 : ∀ x₁ : X (e 0),
          ExtendsSeparatelyContinuous₂ fun p : X (e 1) × X (e 2) ↦ Φ' (x₁, p.1, p.2) := by
        intro x₁
        have hab : e 1 ≠ e 2 := e.injective.ne (by decide)
        have h01 : e 0 ≠ e 1 := e.injective.ne (by decide)
        have h02 : e 0 ≠ e 2 := e.injective.ne (by decide)
        have hc_eq : ∀ k : ι, k ∉ ({e 1, e 2} : Set ι) → k = e 0 := by
          intro k hk
          obtain ⟨m, rfl⟩ := e.surjective k
          fin_cases m
          · rfl
          · exact False.elim (hk (Set.mem_insert _ _))
          · exact False.elim (hk (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
        let y := singleOutsidePair hc_eq x₁
        have heq : (fun p : X (e 1) × X (e 2) ↦ Φ' (x₁, p.1, p.2)) =
            fun p : X (e 1) × X (e 2) ↦
              Φ (spliceSet ({e 1, e 2} : Set ι) y (pairToSubset p)) := by
          ext ⟨x₂, x₃⟩
          dsimp only [Φ']
          congr 1
          ext i
          obtain ⟨m, rfl⟩ := e.surjective i
          have hm : m = 0 ∨ m = 1 ∨ m = 2 := by fin_cases m <;> simp
          rcases hm with rfl | rfl | rfl
          · have hnot : e 0 ∉ ({e 1, e 2} : Set ι) := by simp [h01, h02]
            rw [piFromFin3_e0, spliceSet_apply_of_notMem hnot]
            exact (singleOutsidePair_apply h01 h02 hc_eq x₁).symm
          · rw [piFromFin3_e1, spliceSet_apply_of_mem (Set.mem_insert (e 1) _)]
            exact (pairToSubset_left (x₂, x₃)).symm
          · rw [piFromFin3_e2,
              spliceSet_apply_of_mem (Set.mem_insert_of_mem (e 1) (Set.mem_singleton (e 2)))]
            exact (pairToSubset_right hab (x₂, x₃)).symm
        rw [heq]
        exact extendsSeparatelyContinuous₂_of_isNBetaExtendable hΦ hab y
      obtain ⟨hatΦ', hhatΦ'_sc, hhatΦ'_ext⟩ := assertion_a1 h12 h13 h23
      refine ⟨fun z ↦ hatΦ' (z (e 0), z (e 1), z (e 2)), fun i z ↦ ?_, fun x ↦ ?_⟩
      · obtain ⟨m, rfl⟩ := e.surjective i
        fin_cases m
        · have heq : (fun u : StoneCech (X (e 0)) ↦
              hatΦ' (singleUpdate z (e 0) u (e 0), singleUpdate z (e 0) u (e 1),
                singleUpdate z (e 0) u (e 2))) =
              fun u ↦ hatΦ' (u, z (e 1), z (e 2)) := by
            ext u
            simp [e.injective.ne (by decide : (1 : Fin 3) ≠ 0),
              e.injective.ne (by decide : (2 : Fin 3) ≠ 0)]
          change Continuous fun u ↦ hatΦ' (singleUpdate z (e 0) u (e 0),
            singleUpdate z (e 0) u (e 1), singleUpdate z (e 0) u (e 2))
          rw [heq]
          exact hhatΦ'_sc.1 (z (e 1)) (z (e 2))
        · have heq : (fun u : StoneCech (X (e 1)) ↦
              hatΦ' (singleUpdate z (e 1) u (e 0), singleUpdate z (e 1) u (e 1),
                singleUpdate z (e 1) u (e 2))) =
              fun u ↦ hatΦ' (z (e 0), u, z (e 2)) := by
            ext u
            simp [e.injective.ne (by decide : (0 : Fin 3) ≠ 1),
              e.injective.ne (by decide : (2 : Fin 3) ≠ 1)]
          change Continuous fun u ↦ hatΦ' (singleUpdate z (e 1) u (e 0),
            singleUpdate z (e 1) u (e 1), singleUpdate z (e 1) u (e 2))
          rw [heq]
          exact hhatΦ'_sc.2.1 (z (e 0)) (z (e 2))
        · have heq : (fun u : StoneCech (X (e 2)) ↦
              hatΦ' (singleUpdate z (e 2) u (e 0), singleUpdate z (e 2) u (e 1),
                singleUpdate z (e 2) u (e 2))) =
              fun u ↦ hatΦ' (z (e 0), z (e 1), u) := by
            ext u
            simp [e.injective.ne (by decide : (0 : Fin 3) ≠ 2),
              e.injective.ne (by decide : (1 : Fin 3) ≠ 2)]
          change Continuous fun u ↦ hatΦ' (singleUpdate z (e 2) u (e 0),
            singleUpdate z (e 2) u (e 1), singleUpdate z (e 2) u (e 2))
          rw [heq]
          exact hhatΦ'_sc.2.2 (z (e 0)) (z (e 1))
      · dsimp only
        rw [hhatΦ'_ext (x (e 0)) (x (e 1)) (x (e 2))]
        simp only [Φ']
        rw [piFromFin3_eq_self]
  · push Not at hne
    obtain ⟨i₀, hi₀⟩ := hne
    have : IsEmpty (X i₀) := hi₀
    have : IsEmpty (StoneCech (X i₀)) := isEmpty_stoneCech
    refine ⟨fun z ↦ isEmptyElim (z i₀), fun i z ↦ ?_, fun x ↦ isEmptyElim (x i₀)⟩
    exact continuous_iff_continuousAt.mpr fun _ ↦ isEmptyElim (z i₀)

end AssertionA1

end Papers.arxiv_2109_09716
