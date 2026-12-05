module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark de Berg, Morteza Monemizadeh, Yu
   Zhong, "$k$-Center Clustering with Outliers in the Sliding-Window Model", arXiv:2109.11853,
   https://arxiv.org/abs/2109.11853. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_11853.Defs
public import Papers.arxiv_2109_11853.DecisionSketch

import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sliding-Window Lower-Bound Model and Adversarial Framework

This module formalizes the general sliding-window lower-bound model of Section 3 of
de Berg, Monemizadeh, and Zhong (`arXiv:2109.11853`, `main.tex:946-969`), together with:

* `SlidingWindowAlg`: deterministic oblivious sliding-window algorithms maintaining a set of
  timestamped objects whose expiration times cannot be recovered once discarded.
* `exactSlidingWindowAlg`: a concrete unconditional inhabitant storing all active points and
  returning an exact optimal `(k, z)`-center solution on `ℝ`, witnessing non-vacuity of the model.
* `AdversarialSchedule`: a reusable arrival/expiration timing schedule guaranteeing `ValidStream`,
  clean active-window transitions across `tMinus < tPlus`, and the missing-expiration
  contradiction lemma `ratio_contradiction_of_missing_exp`.
* General 1D `optRadius` upper and lower bound lemmas (`optRadius_le_half_width_of_intervals`,
  `optRadius_ge_half_gap_of_k_plus_one_clusters`, `optRadius_ge_half_span_of_k_clusters_two_grids`).
-/

namespace Papers.arxiv_2109_11853

public section

/-! ### The sliding-window lower-bound model (`main.tex:946-969`) -/

/-- A deterministic, oblivious sliding-window `c`-approximation algorithm for the `(k, z)`-center
problem in `ℝ` on streams with spread bounds `(dmin, dmax)` (`main.tex:948-968`).

The algorithm maintains a finite collection `state stream t : Finset Obj` of objects, each tagged
with an expiration time `objExp o : ℝ`, and reports a `(k, z)`-center solution uniquely determined
by `state stream t`. It satisfies all four assumptions of Section 3:
1. Every stored object carries the expiration time of some currently active point (`active_exp`).
2. Once an active point's expiration time is absent from `state`, it can never reappear
   (`no_recovery`).
3. `state` only changes on point arrivals or expirations of currently stored objects
   (`piecewise_const`).
4. `state stream t` depends only on arrivals up to time `t` (`oblivious`), and `report` returns a
   valid `c`-approximate `(k, z)`-center solution (`valid_approx`). -/
structure SlidingWindowAlg.{u} (k z : ℕ) (W dmin dmax c : ℝ) where
  /-- Type of objects stored in the sketch `S(t)`. -/
  Obj : Type u
  /-- Expiration time associated with each stored object. -/
  objExp : Obj → ℝ
  /-- Stored sketch `S(t)` maintained on `stream` at query time `t`. -/
  state : Finset (TimedPoint ℝ) → ℝ → Finset Obj
  /-- Solution `(C, r)` uniquely determined by the stored set `S(t)`. -/
  report : Finset Obj → Finset ℝ × ℝ
  /-- Bullet 1: every stored object's expiration time equals `expTime W p` for some active point
  `p ∈ P(t)` (`main.tex:953-954`). -/
  active_exp : ∀ (stream : Finset (TimedPoint ℝ)) (t : ℝ),
    ValidStream stream W → HasSpreadBounds stream dmin dmax →
    ∀ o ∈ state stream t, ∃ p ∈ activePoints stream W t, objExp o = expTime W p
  /-- Bullet 2: discarded expiration times cannot be recovered (`main.tex:955-957`). -/
  no_recovery : ∀ (stream : Finset (TimedPoint ℝ)) (t₁ t₂ : ℝ),
    ValidStream stream W → HasSpreadBounds stream dmin dmax →
    t₁ < t₂ → ∀ p ∈ activePoints stream W t₁,
    (∀ o ∈ state stream t₁, objExp o ≠ expTime W p) →
    ∀ o ∈ state stream t₂, objExp o ≠ expTime W p
  /-- Bullet 3: `S(t)` only changes upon arrivals or expirations of objects in `S(t)`
  (`main.tex:958-959`). -/
  piecewise_const : ∀ (stream : Finset (TimedPoint ℝ)) (t₁ t₂ : ℝ),
    ValidStream stream W → HasSpreadBounds stream dmin dmax →
    t₁ ≤ t₂ →
    (∀ p ∈ stream, ¬ (t₁ < p.arrTime ∧ p.arrTime ≤ t₂)) →
    (∀ o ∈ state stream t₁, ¬ (t₁ < objExp o ∧ objExp o ≤ t₂)) →
    state stream t₂ = state stream t₁
  /-- Bullet 4: `S(t)` is deterministic and oblivious of future arrivals (`main.tex:960-962`). -/
  oblivious : ∀ (stream₁ stream₂ : Finset (TimedPoint ℝ)) (t : ℝ),
    ValidStream stream₁ W → HasSpreadBounds stream₁ dmin dmax →
    ValidStream stream₂ W → HasSpreadBounds stream₂ dmin dmax →
    (∀ p, (p ∈ stream₁ ∧ p.arrTime ≤ t) ↔ (p ∈ stream₂ ∧ p.arrTime ≤ t)) →
    state stream₁ t = state stream₂ t
  /-- Validity and `c`-approximation guarantee of the reported solution (`main.tex:967-968`). -/
  valid_approx : ∀ (stream : Finset (TimedPoint ℝ)) (t : ℝ),
    ValidStream stream W → HasSpreadBounds stream dmin dmax →
    let sol := report (state stream t)
    IsValidKCenterSolution k z (activePoints stream W t) sol.1 sol.2 ∧
      sol.2 ≤ c * optRadius k z (activePoints stream W t)

/-- Concrete unconditional inhabitant of `SlidingWindowAlg` storing all active points `P(t)` and
solving `(k, z)`-center exactly on `ℝ`, proving non-vacuity of the lower-bound model for every
`k ≥ 1`, `c ≥ 1`, and arbitrary `(W, dmin, dmax)`. -/
noncomputable def exactSlidingWindowAlg (k z : ℕ) (hk : 0 < k) (W dmin dmax c : ℝ) (hc : 1 ≤ c) :
    SlidingWindowAlg.{0} k z W dmin dmax c where
  Obj := TimedPoint ℝ
  objExp := expTime W
  state stream t := activePoints stream W t
  report S := (exactSolverOfProper (X := ℝ) k z hk).solve S
  active_exp _ _ _ _ o ho := ⟨o, ho, rfl⟩
  no_recovery _ _ _ _ _ _ p hp hmiss := absurd rfl (hmiss p hp)
  piecewise_const stream t₁ t₂ _ _ hle hno_arr hno_exp := by
    ext p
    simp only [mem_activePoints]
    constructor
    · rintro ⟨hp, harr, hexp⟩
      have harr₁ : p.arrTime ≤ t₁ := by
        by_contra hgt
        push Not at hgt
        exact hno_arr p hp ⟨hgt, harr⟩
      exact ⟨hp, harr₁, lt_of_le_of_lt hle hexp⟩
    · rintro ⟨hp, harr, hexp⟩
      have hexp₂ : t₂ < expTime W p := by
        by_contra hle'
        push Not at hle'
        exact hno_exp p (mem_activePoints.2 ⟨hp, harr, hexp⟩) ⟨hexp, hle'⟩
      exact ⟨hp, harr.trans hle, hexp₂⟩
  oblivious stream₁ stream₂ t _ _ _ _ hagree := by
    ext p
    simp only [mem_activePoints]
    constructor
    · rintro ⟨hp, harr, hexp⟩
      obtain ⟨hp₂, harr₂⟩ := (hagree p).1 ⟨hp, harr⟩
      exact ⟨hp₂, harr₂, hexp⟩
    · rintro ⟨hp, harr, hexp⟩
      obtain ⟨hp₁, harr₁⟩ := (hagree p).2 ⟨hp, harr⟩
      exact ⟨hp₁, harr₁, hexp⟩
  valid_approx stream t _ _ := by
    dsimp only
    set solver := exactSolverOfProper (X := ℝ) k z hk
    refine ⟨solver.valid _, ?_⟩
    have h1 := solver.approx (activePoints stream W t)
    have hnn := optRadius_nonneg k z (activePoints stream W t)
    nlinarith

/-! ### Spread monotonicity and missing-expiration bridge lemmas -/

/-- Spread bounds are preserved under passing to a substream. -/
theorem HasSpreadBounds.mono {X : Type*} [PseudoMetricSpace X]
    {stream₁ stream₂ : Finset (TimedPoint X)} {dmin dmax : ℝ}
    (h : HasSpreadBounds stream₂ dmin dmax) (hsub : stream₁ ⊆ stream₂) :
    HasSpreadBounds stream₁ dmin dmax where
  dmin_pos := h.dmin_pos
  dmin_le_dmax := h.dmin_le_dmax
  dist_ge_dmin p hp q hq hne := h.dist_ge_dmin p (hsub hp) q (hsub hq) hne
  dist_le_dmax p hp q hq := h.dist_le_dmax p (hsub hp) q (hsub hq)

/-- If every point of `stream` lies at an integer coordinate in `[lo, hi]` with `hi - lo ≤ dmax`
and `1 ≤ dmax`, then `stream` satisfies `HasSpreadBounds stream 1 dmax`. -/
theorem hasSpreadBounds_of_int_coords {stream : Finset (TimedPoint ℝ)} {lo hi dmax : ℝ}
    (hdmax : 1 ≤ dmax) (hspan : hi - lo ≤ dmax)
    (hint : ∀ p ∈ stream, ∃ n : ℤ, p.point = (n : ℝ))
    (hbounds : ∀ p ∈ stream, lo ≤ p.point ∧ p.point ≤ hi) :
    HasSpreadBounds stream 1 dmax where
  dmin_pos := zero_lt_one
  dmin_le_dmax := hdmax
  dist_ge_dmin p hp q hq hne := by
    obtain ⟨np, hnp⟩ := hint p hp
    obtain ⟨nq, hnq⟩ := hint q hq
    rw [Real.dist_eq, hnp, hnq]
    have hne_int : np ≠ nq := by
      intro hEq
      apply hne
      rw [hnp, hnq, hEq]
    have hsub_ne : np - nq ≠ 0 := sub_ne_zero.2 hne_int
    have habs_ge : (1 : ℤ) ≤ |np - nq| := Int.one_le_abs hsub_ne
    have hcast : (1 : ℝ) ≤ (|np - nq| : ℤ) := by exact_mod_cast habs_ge
    simpa [Int.cast_abs, Int.cast_sub] using hcast
  dist_le_dmax p hp q hq := by
    obtain ⟨hplo, hphi⟩ := hbounds p hp
    obtain ⟨hqlo, hqhi⟩ := hbounds q hq
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith

/-- Pigeonhole lemma: if a subset `T` of a valid stream `stream₀` has cardinality strictly greater
than `(alg.state stream₀ t₀).card`, then some `p ∈ T` has an expiration time not stored by `alg`
at time `t₀`. -/
theorem exists_missing_exp_of_card_lt {k z : ℕ} {W dmin dmax c : ℝ}
    (alg : SlidingWindowAlg k z W dmin dmax c)
    {stream₀ T : Finset (TimedPoint ℝ)} {t₀ : ℝ}
    (hvalid : ValidStream stream₀ W) (hT : T ⊆ stream₀)
    (hcard : (alg.state stream₀ t₀).card < T.card) :
    ∃ p ∈ T, ∀ o ∈ alg.state stream₀ t₀, alg.objExp o ≠ expTime W p := by
  classical
  have hinj : Set.InjOn (expTime W) (T : Set (TimedPoint ℝ)) := fun p hp q hq heq ↦
    hvalid.expTime_inj (hT hp) (hT hq) heq
  have hT_img : (T.image (expTime W)).card = T.card := Finset.card_image_of_injOn hinj
  have hS_img : ((alg.state stream₀ t₀).image alg.objExp).card ≤ (alg.state stream₀ t₀).card :=
    Finset.card_image_le
  have hlt : ((alg.state stream₀ t₀).image alg.objExp).card < (T.image (expTime W)).card := by
    omega
  obtain ⟨y, hyT, hyS⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  obtain ⟨p, hpT, rfl⟩ := Finset.mem_image.1 hyT
  refine ⟨p, hpT, fun o ho heq ↦ hyS ?_⟩
  exact Finset.mem_image.2 ⟨o, ho, heq⟩

/-- Core adversarial contradiction lemma: if `pStar ∈ P₀(t₀)` has no stored expiration time in
`alg.state stream₀ t₀`, `stream` agrees with `stream₀` through `t₀`, no arrivals occur in
`(tMinus, tPlus]`, no other active point at `tMinus` expires in `(tMinus, tPlus]`, and
`c * opt(tPlus) < opt(tMinus)`, then we obtain a contradiction. -/
theorem ratio_contradiction_of_missing_exp {k z : ℕ} {W dmin dmax c : ℝ}
    (alg : SlidingWindowAlg k z W dmin dmax c)
    {stream₀ stream : Finset (TimedPoint ℝ)} {t₀ tMinus tPlus : ℝ} {pStar : TimedPoint ℝ}
    (hval₀ : ValidStream stream₀ W) (hsp₀ : HasSpreadBounds stream₀ dmin dmax)
    (hval : ValidStream stream W) (hsp : HasSpreadBounds stream dmin dmax)
    (hagree : ∀ p, (p ∈ stream₀ ∧ p.arrTime ≤ t₀) ↔ (p ∈ stream ∧ p.arrTime ≤ t₀))
    (hpStar : pStar ∈ activePoints stream₀ W t₀)
    (hmiss : ∀ o ∈ alg.state stream₀ t₀, alg.objExp o ≠ expTime W pStar)
    (ht₀ : t₀ < tMinus) (htm : tMinus ≤ tPlus)
    (hno_arr : ∀ p ∈ stream, ¬ (tMinus < p.arrTime ∧ p.arrTime ≤ tPlus))
    (hno_other_exp : ∀ q ∈ activePoints stream W tMinus,
      expTime W q ≠ expTime W pStar → ¬ (tMinus < expTime W q ∧ expTime W q ≤ tPlus))
    (hratio : c * optRadius k z (activePoints stream W tPlus) <
      optRadius k z (activePoints stream W tMinus)) :
    False := by
  have hstate₀ : alg.state stream t₀ = alg.state stream₀ t₀ :=
    alg.oblivious stream stream₀ t₀ hval hsp hval₀ hsp₀ fun p ↦ (hagree p).symm
  have hpStar_stream : pStar ∈ activePoints stream W t₀ := by
    rw [mem_activePoints] at hpStar ⊢
    obtain ⟨hp₀, harr, hexp⟩ := hpStar
    obtain ⟨hp, harr'⟩ := (hagree pStar).1 ⟨hp₀, harr⟩
    exact ⟨hp, harr', hexp⟩
  have hmiss_t₀ : ∀ o ∈ alg.state stream t₀, alg.objExp o ≠ expTime W pStar := by
    intro o ho
    rw [hstate₀] at ho
    exact hmiss o ho
  have hmiss_minus : ∀ o ∈ alg.state stream tMinus, alg.objExp o ≠ expTime W pStar :=
    alg.no_recovery stream t₀ tMinus hval hsp ht₀ pStar hpStar_stream hmiss_t₀
  have hno_obj_exp : ∀ o ∈ alg.state stream tMinus,
      ¬ (tMinus < alg.objExp o ∧ alg.objExp o ≤ tPlus) := by
    intro o ho
    obtain ⟨q, hq, hqeq⟩ := alg.active_exp stream tMinus hval hsp o ho
    have hne : expTime W q ≠ expTime W pStar := by
      rw [← hqeq]
      exact hmiss_minus o ho
    rw [hqeq]
    exact hno_other_exp q hq hne
  have hsame : alg.state stream tPlus = alg.state stream tMinus :=
    alg.piecewise_const stream tMinus tPlus hval hsp htm hno_arr hno_obj_exp
  have hminus := alg.valid_approx stream tMinus hval hsp
  have hplus := alg.valid_approx stream tPlus hval hsp
  dsimp only at hminus hplus
  rw [hsame] at hplus
  have hopt_le : optRadius k z (activePoints stream W tMinus) ≤
      (alg.report (alg.state stream tMinus)).2 := optRadius_le hminus.1
  linarith [hplus.2]

/-! ### Reusable adversarial timing schedule -/

/-- A timing schedule placing `N` initial points in `[0, W / 4)` at spacing `δ = W / (4(N + 1))`,
and `L` adversarial follow-up points strictly inside `(W + mStar * δ - 3δ/4, W + mStar * δ - δ/2)`,
with query times `tMinus = W + mStar * δ - δ/4` and `tPlus = W + mStar * δ + δ/4`. -/
structure AdversarialSchedule (N L : ℕ) where
  /-- Sliding-window duration `W > 0`. -/
  W : ℝ
  /-- Positivity of the window duration. -/
  hW : 0 < W
  /-- Spatial coordinates of the `N` initial points in arrival order. -/
  initLocs : Fin N → ℝ
  /-- Index of the unstored target point `p*`. -/
  mStar : Fin N
  /-- Spatial coordinates of the `L` adversarial continuation points. -/
  addLocs : Fin L → ℝ

namespace AdversarialSchedule

variable {N L : ℕ} (S : AdversarialSchedule N L)

/-- Arrival spacing `δ := W / (4 * (N + 1))` between initial points. -/
noncomputable def delta : ℝ := S.W / (4 * ((N : ℝ) + 1))

/-- Positivity of `delta`. -/
theorem delta_pos : 0 < S.delta := by
  unfold delta
  have hden : 0 < 4 * ((N : ℝ) + 1) := by positivity
  exact div_pos S.hW hden

/-- `(N + 1) * delta = W / 4`. -/
theorem succ_mul_delta : ((N : ℝ) + 1) * S.delta = S.W / 4 := by
  unfold delta
  have hne : (N : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hne]

/-- `delta ≤ W / 4`. -/
theorem delta_le_quarter_W : S.delta ≤ S.W / 4 := by
  have h := S.succ_mul_delta
  have h1 : (1 : ℝ) ≤ (N : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) N]
  have hpos := S.delta_pos
  nlinarith

/-- Arrival step `δ / (4 * (L + 1))` between adversarial continuation points. -/
noncomputable def addStep : ℝ := S.delta / (4 * ((L : ℝ) + 1))

/-- Positivity of `addStep`. -/
theorem addStep_pos : 0 < S.addStep := by
  unfold addStep
  have hden : 0 < 4 * ((L : ℝ) + 1) := by positivity
  exact div_pos S.delta_pos hden

/-- The `m`-th initial stream point, arriving at `m * δ`. -/
noncomputable def initPt (m : Fin N) : TimedPoint ℝ :=
  ⟨S.initLocs m, (m.1 : ℝ) * S.delta⟩

/-- Initial stream consisting of all `N` initial points. -/
noncomputable def stream₀ : Finset (TimedPoint ℝ) := by
  classical
  exact Finset.univ.image S.initPt

/-- Time `t₀ := N * δ` immediately after all initial points have arrived. -/
noncomputable def t₀ : ℝ := (N : ℝ) * S.delta

/-- The `r`-th adversarial follow-up point, arriving strictly inside
`(W + mStar * δ - 3δ/4, W + mStar * δ - δ/2)`. -/
noncomputable def addPt (r : Fin L) : TimedPoint ℝ :=
  ⟨S.addLocs r, S.W + (S.mStar.1 : ℝ) * S.delta - 3 * S.delta / 4 + ((r.1 : ℝ) + 1) * S.addStep⟩

/-- Full stream combining the initial points and adversarial follow-up points. -/
noncomputable def stream : Finset (TimedPoint ℝ) := by
  classical
  exact S.stream₀ ∪ Finset.univ.image S.addPt

/-- Query time `tMinus := W + mStar * δ - δ/4` immediately before `p*` expires. -/
noncomputable def tMinus : ℝ := S.W + (S.mStar.1 : ℝ) * S.delta - S.delta / 4

/-- Query time `tPlus := W + mStar * δ + δ/4` immediately after `p*` expires. -/
noncomputable def tPlus : ℝ := S.W + (S.mStar.1 : ℝ) * S.delta + S.delta / 4

/-- `initPt` is injective because distinct indices have distinct arrival times. -/
theorem initPt_injective : Function.Injective S.initPt := by
  intro m₁ m₂ heq
  have htime : (m₁.1 : ℝ) * S.delta = (m₂.1 : ℝ) * S.delta := congrArg TimedPoint.arrTime heq
  have hcast : (m₁.1 : ℝ) = (m₂.1 : ℝ) := mul_right_cancel₀ S.delta_pos.ne' htime
  exact Fin.ext (Nat.cast_injective hcast)

/-- Expiration time of `initPt m` equals `W + m * δ`. -/
theorem initPt_expTime (m : Fin N) : expTime S.W (S.initPt m) = S.W + (m.1 : ℝ) * S.delta := by
  have h := expTime_sub_arrTime S.W (S.initPt m)
  have ha : (S.initPt m).arrTime = (m.1 : ℝ) * S.delta := rfl
  linarith

/-- Spatial coordinate of `initPt m`. -/
theorem initPt_point (m : Fin N) : (S.initPt m).point = S.initLocs m := by rfl

/-- Spatial coordinate of `addPt r`. -/
theorem addPt_point (r : Fin L) : (S.addPt r).point = S.addLocs r := by rfl

/-- Membership characterization for `stream₀`. -/
theorem mem_stream₀ {p : TimedPoint ℝ} : p ∈ S.stream₀ ↔ ∃ m : Fin N, p = S.initPt m := by
  classical
  simp [stream₀, eq_comm]

/-- Cardinality of `stream₀` equals `N`. -/
theorem card_stream₀ : S.stream₀.card = N := by
  classical
  rw [stream₀, Finset.card_image_of_injective _ S.initPt_injective, Finset.card_univ,
    Fintype.card_fin]

/-- Membership characterization for `stream`. -/
theorem mem_stream {p : TimedPoint ℝ} :
    p ∈ S.stream ↔ (∃ m : Fin N, p = S.initPt m) ∨ (∃ r : Fin L, p = S.addPt r) := by
  classical
  simp [stream, stream₀, eq_comm]

/-- Two adversarial schedules with the same `(W, initLocs)` share identical initial stream,
query time `t₀`, and initial points `initPt`. -/
theorem same_initial {L₁ L₂ : ℕ} (S₁ : AdversarialSchedule N L₁) (S₂ : AdversarialSchedule N L₂)
    (hW : S₁.W = S₂.W) (hloc : S₁.initLocs = S₂.initLocs) :
    S₁.stream₀ = S₂.stream₀ ∧ S₁.t₀ = S₂.t₀ ∧ ∀ m, S₁.initPt m = S₂.initPt m := by
  have hδ : S₁.delta = S₂.delta := by simp [delta, hW]
  have hpt : ∀ m, S₁.initPt m = S₂.initPt m := fun m ↦ by
    simp [initPt, hloc, hδ]
  refine ⟨?_, by simp [t₀, hδ], hpt⟩
  ext p
  rw [S₁.mem_stream₀, S₂.mem_stream₀]
  simp [hpt]

/-- `addPt` is injective because distinct indices have distinct arrival times. -/
theorem addPt_injective : Function.Injective S.addPt := by
  intro r₁ r₂ heq
  have htime : ((r₁.1 : ℝ) + 1) * S.addStep = ((r₂.1 : ℝ) + 1) * S.addStep := by
    have ht := congrArg TimedPoint.arrTime heq
    dsimp only [addPt] at ht
    linarith
  have hcast : (r₁.1 : ℝ) = (r₂.1 : ℝ) := by
    have := mul_right_cancel₀ S.addStep_pos.ne' htime
    linarith
  exact Fin.ext (Nat.cast_injective hcast)

/-- Bounds on the arrival time of any initial point: `0 ≤ arrTime < t₀ < W / 4`. -/
theorem initPt_arrTime_bounds (m : Fin N) :
    0 ≤ (S.initPt m).arrTime ∧ (S.initPt m).arrTime < S.t₀ ∧ S.t₀ < S.W / 4 := by
  have hm_lt : (m.1 : ℝ) < (N : ℝ) := Nat.cast_lt.2 m.2
  have hm_nn : (0 : ℝ) ≤ (m.1 : ℝ) := Nat.cast_nonneg _
  have hδ := S.delta_pos
  have hsucc := S.succ_mul_delta
  refine ⟨mul_nonneg hm_nn hδ.le, ?_, ?_⟩
  · dsimp only [initPt, t₀]
    exact mul_lt_mul_of_pos_right hm_lt hδ
  · dsimp only [t₀]
    linarith

/-- Bounds on the arrival time of any adversarial follow-up point: strictly inside
`(W + mStar * δ - 3δ/4, W + mStar * δ - δ/2)`. -/
theorem addPt_arrTime_bounds (r : Fin L) :
    S.W + (S.mStar.1 : ℝ) * S.delta - 3 * S.delta / 4 < (S.addPt r).arrTime ∧
      (S.addPt r).arrTime < S.W + (S.mStar.1 : ℝ) * S.delta - S.delta / 2 := by
  have hstep := S.addStep_pos
  have hr_pos : (0 : ℝ) < (r.1 : ℝ) + 1 := by positivity
  have hr_le : (r.1 : ℝ) + 1 ≤ (L : ℝ) := by exact_mod_cast Nat.succ_le_of_lt r.2
  have hr_lt : (r.1 : ℝ) + 1 < (L : ℝ) + 1 := by linarith
  have hmul : ((L : ℝ) + 1) * S.addStep = S.delta / 4 := by
    unfold addStep
    have hne : (L : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hne]
  have hlt_q : ((r.1 : ℝ) + 1) * S.addStep < S.delta / 4 := by
    have := mul_lt_mul_of_pos_right hr_lt hstep
    linarith
  dsimp only [addPt]
  constructor
  · nlinarith
  · linarith

/-- Every adversarial follow-up point arrives strictly after `t₀` and strictly after `W / 2`. -/
theorem addPt_arrTime_gt_half_W (r : Fin L) : S.W / 2 < (S.addPt r).arrTime := by
  have hlo := (S.addPt_arrTime_bounds r).1
  have hδ := S.delta_le_quarter_W
  have hm_nn : (0 : ℝ) ≤ (S.mStar.1 : ℝ) * S.delta :=
    mul_nonneg (Nat.cast_nonneg _) S.delta_pos.le
  linarith [S.hW]

/-- Every adversarial follow-up point arrives strictly before `(5/4) * W`. -/
theorem addPt_arrTime_lt_five_quarters_W (r : Fin L) : (S.addPt r).arrTime < 5 * S.W / 4 := by
  have hhi := (S.addPt_arrTime_bounds r).2
  have hm_lt : (S.mStar.1 : ℝ) * S.delta < S.W / 4 :=
    (S.initPt_arrTime_bounds S.mStar).2.1.trans (S.initPt_arrTime_bounds S.mStar).2.2
  have hδ := S.delta_pos
  linarith

/-- The full adversarial stream `S.stream` is a valid sliding-window stream of window `S.W`. -/
theorem valid_stream : ValidStream S.stream S.W := by
  classical
  have hmem : ∀ p ∈ S.stream, (∃ m, p = S.initPt m) ∨ (∃ r, p = S.addPt r) := by
    intro p hp
    simp only [stream, stream₀, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hp
    rcases hp with ⟨m, rfl⟩ | ⟨r, rfl⟩
    · exact Or.inl ⟨m, rfl⟩
    · exact Or.inr ⟨r, rfl⟩
  refine ⟨S.hW, ?_, ?_⟩
  · intro p hp q hq harr
    rcases hmem p hp with ⟨mp, rfl⟩ | ⟨rp, rfl⟩ <;> rcases hmem q hq with ⟨mq, rfl⟩ | ⟨rq, rfl⟩
    · have hcast : (mp.1 : ℝ) = (mq.1 : ℝ) := mul_right_cancel₀ S.delta_pos.ne' harr
      rw [Fin.ext (Nat.cast_injective hcast)]
    · have h1 := (S.initPt_arrTime_bounds mp).2.1.trans (S.initPt_arrTime_bounds mp).2.2
      have h2 := S.addPt_arrTime_gt_half_W rq
      linarith [S.hW]
    · have h1 := S.addPt_arrTime_gt_half_W rp
      have h2 := (S.initPt_arrTime_bounds mq).2.1.trans (S.initPt_arrTime_bounds mq).2.2
      linarith [S.hW]
    · have ht : ((rp.1 : ℝ) + 1) * S.addStep = ((rq.1 : ℝ) + 1) * S.addStep := by
        dsimp only [addPt] at harr
        linarith
      have hcast : (rp.1 : ℝ) = (rq.1 : ℝ) := by
        have := mul_right_cancel₀ S.addStep_pos.ne' ht
        linarith
      rw [Fin.ext (Nat.cast_injective hcast)]
  · intro p hp q hq heq
    have hexp := expTime_sub_arrTime S.W q
    rcases hmem p hp with ⟨mp, rfl⟩ | ⟨rp, rfl⟩ <;> rcases hmem q hq with ⟨mq, rfl⟩ | ⟨rq, rfl⟩
    · have h1 := (S.initPt_arrTime_bounds mp).2.1.trans (S.initPt_arrTime_bounds mp).2.2
      have h2 := (S.initPt_arrTime_bounds mq).1
      linarith [S.hW]
    · have h1 := (S.initPt_arrTime_bounds mp).2.1.trans (S.initPt_arrTime_bounds mp).2.2
      have h2 := S.addPt_arrTime_gt_half_W rq
      linarith [S.hW]
    · obtain ⟨hlo, hhi⟩ := S.addPt_arrTime_bounds rp
      rw [S.initPt_expTime] at heq
      have hδ := S.delta_pos
      rcases lt_or_ge mq.1 S.mStar.1 with hlt | hge
      · have hle : (mq.1 : ℝ) + 1 ≤ (S.mStar.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
        nlinarith
      · have hge' : (S.mStar.1 : ℝ) ≤ (mq.1 : ℝ) := Nat.cast_le.2 hge
        nlinarith
    · have h1 := S.addPt_arrTime_lt_five_quarters_W rp
      have h2 := S.addPt_arrTime_gt_half_W rq
      linarith [S.hW]

/-- The initial stream `S.stream₀` is a valid sliding-window stream of window `S.W`. -/
theorem valid_stream₀ : ValidStream S.stream₀ S.W := by
  classical
  have hsub : S.stream₀ ⊆ S.stream := Finset.subset_union_left
  exact ⟨S.hW,
    fun p hp q hq h ↦ S.valid_stream.arrTime_inj p (hsub hp) q (hsub hq) h,
    fun p hp q hq h ↦ S.valid_stream.arrTime_ne_expTime p (hsub hp) q (hsub hq) h⟩

/-- Every initial point is active at time `t₀`. -/
theorem activePoints_stream₀_t₀ : activePoints S.stream₀ S.W S.t₀ = S.stream₀ := by
  classical
  ext p
  simp only [mem_activePoints, and_iff_left_iff_imp]
  intro hp
  simp only [stream₀, Finset.mem_image, Finset.mem_univ, true_and] at hp
  obtain ⟨m, rfl⟩ := hp
  obtain ⟨hm0, hmt, htW⟩ := S.initPt_arrTime_bounds m
  exact ⟨hmt.le, by linarith [S.hW, expTime_sub_arrTime S.W (S.initPt m)]⟩

/-- `S.stream₀` and `S.stream` agree on all arrivals up to time `t₀`. -/
theorem agree_up_to_t₀ :
    ∀ p, (p ∈ S.stream₀ ∧ p.arrTime ≤ S.t₀) ↔ (p ∈ S.stream ∧ p.arrTime ≤ S.t₀) := by
  classical
  intro p
  constructor
  · rintro ⟨hp, harr⟩
    exact ⟨Finset.mem_union_left _ hp, harr⟩
  · rintro ⟨hp, harr⟩
    simp only [stream, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hp
    rcases hp with hp₀ | ⟨r, rfl⟩
    · exact ⟨hp₀, harr⟩
    · have h1 := S.addPt_arrTime_gt_half_W r
      have h2 := (S.initPt_arrTime_bounds S.mStar).2.2
      linarith [S.hW]

/-- Time ordering `t₀ < tMinus < tPlus`. -/
theorem time_order : S.t₀ < S.tMinus ∧ S.tMinus < S.tPlus := by
  have htW := (S.initPt_arrTime_bounds S.mStar).2.2
  have hδ := S.delta_pos
  have hδW := S.delta_le_quarter_W
  have hm_nn : (0 : ℝ) ≤ (S.mStar.1 : ℝ) * S.delta :=
    mul_nonneg (Nat.cast_nonneg _) hδ.le
  dsimp only [tMinus, tPlus]
  constructor <;> linarith

/-- No point of `S.stream` arrives in `(tMinus, tPlus]`. -/
theorem no_arrival_between :
    ∀ p ∈ S.stream, ¬ (S.tMinus < p.arrTime ∧ p.arrTime ≤ S.tPlus) := by
  classical
  intro p hp ⟨hlo, _⟩
  simp only [stream, stream₀, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hp
  rcases hp with ⟨m, rfl⟩ | ⟨r, rfl⟩
  · have h1 := (S.initPt_arrTime_bounds m).2.1
    have h2 := S.time_order.1
    linarith
  · have h1 := (S.addPt_arrTime_bounds r).2
    dsimp only [tMinus] at hlo
    linarith [S.delta_pos]

/-- No point of `S.stream` other than `initPt mStar` expires in `(tMinus, tPlus]`. -/
theorem no_other_exp_between :
    ∀ q ∈ activePoints S.stream S.W S.tMinus,
      expTime S.W q ≠ expTime S.W (S.initPt S.mStar) →
      ¬ (S.tMinus < expTime S.W q ∧ expTime S.W q ≤ S.tPlus) := by
  classical
  intro q hq hne ⟨hlo, hhi⟩
  have hqS := activePoints_subset S.stream S.W S.tMinus hq
  simp only [stream, stream₀, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hqS
  rcases hqS with ⟨m, rfl⟩ | ⟨r, rfl⟩
  · have hm_ne : m ≠ S.mStar := fun hEq ↦ hne (by rw [hEq])
    have hm_ne' : m.1 ≠ S.mStar.1 := fun hEq ↦ hm_ne (Fin.ext hEq)
    rw [S.initPt_expTime] at hlo hhi
    dsimp only [tMinus, tPlus] at hlo hhi
    have hδ := S.delta_pos
    rcases lt_or_gt_of_ne hm_ne' with hlt | hgt
    · have hle : (m.1 : ℝ) + 1 ≤ (S.mStar.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      nlinarith
    · have hge : (S.mStar.1 : ℝ) + 1 ≤ (m.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
      nlinarith
  · have h1 := S.addPt_arrTime_gt_half_W r
    have hm_lt : (S.mStar.1 : ℝ) * S.delta < S.W / 4 :=
      (S.initPt_arrTime_bounds S.mStar).2.1.trans (S.initPt_arrTime_bounds S.mStar).2.2
    have hδW := S.delta_le_quarter_W
    have hexp := expTime_sub_arrTime S.W (S.addPt r)
    dsimp only [tPlus] at hhi
    linarith [S.hW]

/-- Exact membership characterization of active points at `tMinus`: all initial points with
`mStar ≤ m`, together with all adversarial follow-up points `addPt r`. -/
theorem mem_activePoints_tMinus {p : TimedPoint ℝ} :
    p ∈ activePoints S.stream S.W S.tMinus ↔
      (∃ m : Fin N, S.mStar ≤ m ∧ p = S.initPt m) ∨ (∃ r : Fin L, p = S.addPt r) := by
  classical
  simp only [mem_activePoints, stream, stream₀, Finset.mem_union, Finset.mem_image,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨m, rfl⟩ | ⟨r, rfl⟩, _, hexp⟩
    · left
      refine ⟨m, ?_, rfl⟩
      rw [S.initPt_expTime] at hexp
      dsimp only [tMinus] at hexp
      have hδ := S.delta_pos
      by_contra hlt
      push Not at hlt
      have hle : (m.1 : ℝ) + 1 ≤ (S.mStar.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      nlinarith
    · exact Or.inr ⟨r, rfl⟩
  · rintro (⟨m, hle, rfl⟩ | ⟨r, rfl⟩)
    · refine ⟨Or.inl ⟨m, rfl⟩, ?_, ?_⟩
      · exact ((S.initPt_arrTime_bounds m).2.1.trans S.time_order.1).le
      · rw [S.initPt_expTime]
        dsimp only [tMinus]
        have hle' : (S.mStar.1 : ℝ) ≤ (m.1 : ℝ) := Nat.cast_le.2 hle
        nlinarith [S.delta_pos]
    · refine ⟨Or.inr ⟨r, rfl⟩, ?_, ?_⟩
      · have hhi := (S.addPt_arrTime_bounds r).2
        dsimp only [tMinus]
        linarith [S.delta_pos]
      · have h1 := S.addPt_arrTime_gt_half_W r
        have hm_lt : (S.mStar.1 : ℝ) * S.delta < S.W / 4 :=
          (S.initPt_arrTime_bounds S.mStar).2.1.trans (S.initPt_arrTime_bounds S.mStar).2.2
        have hsub := expTime_sub_arrTime S.W (S.addPt r)
        dsimp only [tMinus]
        linarith [S.hW, S.delta_pos]

/-- Exact membership characterization of active points at `tPlus`: all initial points with
`mStar < m`, together with all adversarial follow-up points `addPt r`. -/
theorem mem_activePoints_tPlus {p : TimedPoint ℝ} :
    p ∈ activePoints S.stream S.W S.tPlus ↔
      (∃ m : Fin N, S.mStar < m ∧ p = S.initPt m) ∨ (∃ r : Fin L, p = S.addPt r) := by
  classical
  simp only [mem_activePoints, stream, stream₀, Finset.mem_union, Finset.mem_image,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨m, rfl⟩ | ⟨r, rfl⟩, _, hexp⟩
    · left
      refine ⟨m, ?_, rfl⟩
      rw [S.initPt_expTime] at hexp
      dsimp only [tPlus] at hexp
      have hδ := S.delta_pos
      by_contra hle
      push Not at hle
      have hle' : (m.1 : ℝ) ≤ (S.mStar.1 : ℝ) := Nat.cast_le.2 hle
      nlinarith
    · exact Or.inr ⟨r, rfl⟩
  · rintro (⟨m, hlt, rfl⟩ | ⟨r, rfl⟩)
    · refine ⟨Or.inl ⟨m, rfl⟩, ?_, ?_⟩
      · exact ((S.initPt_arrTime_bounds m).2.1.trans (S.time_order.1.trans S.time_order.2)).le
      · rw [S.initPt_expTime]
        dsimp only [tPlus]
        have hge : (S.mStar.1 : ℝ) + 1 ≤ (m.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
        nlinarith [S.delta_pos]
    · refine ⟨Or.inr ⟨r, rfl⟩, ?_, ?_⟩
      · have hhi := (S.addPt_arrTime_bounds r).2
        dsimp only [tPlus]
        linarith [S.delta_pos]
      · have h1 := S.addPt_arrTime_gt_half_W r
        have hm_lt : (S.mStar.1 : ℝ) * S.delta < S.W / 4 :=
          (S.initPt_arrTime_bounds S.mStar).2.1.trans (S.initPt_arrTime_bounds S.mStar).2.2
        have hδW := S.delta_le_quarter_W
        have hsub := expTime_sub_arrTime S.W (S.addPt r)
        dsimp only [tPlus]
        linarith [S.hW]

/-- Applying `ratio_contradiction_of_missing_exp` directly to an `AdversarialSchedule`. -/
theorem contradiction_of_missing_exp {k z : ℕ} {dmin dmax c : ℝ}
    (alg : SlidingWindowAlg k z S.W dmin dmax c)
    (hsp : HasSpreadBounds S.stream dmin dmax)
    (hmiss : ∀ o ∈ alg.state S.stream₀ S.t₀, alg.objExp o ≠ expTime S.W (S.initPt S.mStar))
    (hratio : c * optRadius k z (activePoints S.stream S.W S.tPlus) <
      optRadius k z (activePoints S.stream S.W S.tMinus)) :
    False := by
  classical
  have hsp₀ : HasSpreadBounds S.stream₀ dmin dmax := hsp.mono Finset.subset_union_left
  have hpStar : S.initPt S.mStar ∈ activePoints S.stream₀ S.W S.t₀ := by
    rw [S.activePoints_stream₀_t₀]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  exact ratio_contradiction_of_missing_exp alg S.valid_stream₀ hsp₀ S.valid_stream hsp
    S.agree_up_to_t₀ hpStar hmiss S.time_order.1 S.time_order.2.le
    S.no_arrival_between S.no_other_exp_between hratio

end AdversarialSchedule

/-! ### 1D `(k, z)`-center upper and lower bound lemmas -/

/-- If `P \ O` (with `|O| ≤ z`) is covered by `k` closed intervals `[lo i, hi i]` of width at most
`D ≥ 0`, then `optRadius k z P ≤ D / 2`. -/
theorem optRadius_le_half_width_of_intervals {k z : ℕ} {P O : Finset (TimedPoint ℝ)}
    {lo hi : Fin k → ℝ} {D : ℝ} (hD : 0 ≤ D) (hOsub : O ⊆ P) (hOcard : O.card ≤ z)
    (hwidth : ∀ i, hi i - lo i ≤ D)
    (hcov : ∀ p ∈ P, p ∉ O → ∃ i : Fin k, lo i ≤ p.point ∧ p.point ≤ hi i) :
    optRadius k z P ≤ D / 2 := by
  classical
  let C : Finset ℝ := Finset.univ.image fun i : Fin k ↦ (lo i + hi i) / 2
  have hsol : IsValidKCenterSolution k z P C (D / 2) := by
    refine ⟨by linarith, ?_, ?_⟩
    · exact Finset.card_image_le.trans (by simp)
    · rw [coversWithOutliers_iff]
      refine ⟨O, hOsub, hOcard, fun p hp hpO ↦ ?_⟩
      obtain ⟨i, hlo, hhi⟩ := hcov p hp hpO
      refine ⟨(lo i + hi i) / 2, Finset.mem_image_of_mem _ (Finset.mem_univ i), ?_⟩
      rw [Real.dist_eq, abs_le]
      have hw := hwidth i
      constructor <;> linarith
  exact optRadius_le hsol

/-- Pigeonhole lower bound for `k + 1` separated clusters: if `P` contains `k + 1` subsets of size
at least `z + 1` at pairwise distance at least `gap`, then `gap / 2 ≤ optRadius k z P`. -/
theorem optRadius_ge_half_gap_of_k_plus_one_clusters {k z : ℕ} {P : Finset (TimedPoint ℝ)}
    {C : Fin (k + 1) → Finset (TimedPoint ℝ)} {gap : ℝ} (hk : 0 < k)
    (hsub : ∀ i, C i ⊆ P) (hcard : ∀ i, z + 1 ≤ (C i).card)
    (hsep : ∀ i j, i ≠ j → ∀ p ∈ C i, ∀ q ∈ C j, gap ≤ dist p.point q.point) :
    gap / 2 ≤ optRadius k z P := by
  classical
  apply le_optRadius (Or.inl hk)
  intro K r hsol
  obtain ⟨O, _, hOcard, hcov⟩ := coversWithOutliers_iff.1 hsol.covers
  have hex : ∀ i : Fin (k + 1), ∃ p ∈ C i, p ∉ O := fun i ↦ by
    have hlt : O.card < (C i).card := by have := hcard i; omega
    exact Finset.exists_mem_notMem_of_card_lt_card hlt
  choose p hpC hpO using hex
  have hcenter : ∀ i : Fin (k + 1), ∃ c ∈ K, dist (p i).point c ≤ r := fun i ↦
    hcov (p i) (hsub i (hpC i)) (hpO i)
  choose ctr hctrK hdist using hcenter
  have hlt : Fintype.card K < Fintype.card (Fin (k + 1)) := by
    rw [Fintype.card_coe, Fintype.card_fin]
    have := hsol.card_le
    omega
  obtain ⟨i, j, hij, heq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin (k + 1) ↦ (⟨ctr i, hctrK i⟩ : K)) hlt
  have hceq : ctr i = ctr j := congrArg Subtype.val heq
  have hgap := hsep i j hij (p i) (hpC i) (p j) (hpC j)
  have htri : dist (p i).point (p j).point ≤
      dist (p i).point (ctr i) + dist (ctr i) (p j).point := dist_triangle _ _ _
  have hdj : dist (ctr i) (p j).point ≤ r := by
    rw [hceq, dist_comm]
    exact hdist j
  linarith [hdist i]

/-- Two-grid outlier-splitting lemma for `k` well-separated clusters: if `P` contains `k` clusters
of size `≥ z + 1` at pairwise distance `≥ sep`, and inside cluster `iStar` there are two uniformly
spaced `(z + 1)`-point grids `a(m) = x₀ + m * h` and `b(n) = y₀ + n * h` (`h ≥ 0`, `x₀ ≤ y₀`,
disjoint images, `y₀ - x₀ ≤ sep`), then `(y₀ - x₀) / 2 ≤ optRadius k z P`. -/
theorem optRadius_ge_half_span_of_k_clusters_two_grids {k z : ℕ} {P : Finset (TimedPoint ℝ)}
    {C : Fin k → Finset (TimedPoint ℝ)} {sep x₀ y₀ h : ℝ} (iStar : Fin k)
    {a b : Fin (z + 1) → TimedPoint ℝ}
    (hsub : ∀ i, C i ⊆ P) (hcard : ∀ i, z + 1 ≤ (C i).card)
    (hsep : ∀ i j, i ≠ j → ∀ p ∈ C i, ∀ q ∈ C j, sep ≤ dist p.point q.point)
    (ha_inj : Function.Injective a) (hb_inj : Function.Injective b)
    (haC : ∀ m, a m ∈ C iStar) (hbC : ∀ n, b n ∈ C iStar)
    (hdisj : ∀ m n, a m ≠ b n)
    (hh : 0 ≤ h) (ha_loc : ∀ m : Fin (z + 1), (a m).point = x₀ + (m.1 : ℝ) * h)
    (hb_loc : ∀ n : Fin (z + 1), (b n).point = y₀ + (n.1 : ℝ) * h)
    (hspan_le : y₀ - x₀ ≤ sep) :
    (y₀ - x₀) / 2 ≤ optRadius k z P := by
  classical
  apply le_optRadius (Or.inl (Fin.pos iStar))
  intro K r hsol
  obtain ⟨O, _, hOcard, hcov⟩ := coversWithOutliers_iff.1 hsol.covers
  have hex : ∀ i : Fin k, ∃ p ∈ C i, p ∉ O := fun i ↦ by
    have hlt : O.card < (C i).card := by have := hcard i; omega
    exact Finset.exists_mem_notMem_of_card_lt_card hlt
  choose p hpC hpO using hex
  have hcenter : ∀ i : Fin k, ∃ c ∈ K, dist (p i).point c ≤ r := fun i ↦
    hcov (p i) (hsub i (hpC i)) (hpO i)
  choose ctr hctrK hdist using hcenter
  by_cases hinj : Function.Injective ctr
  · -- `ctr : Fin k → K` is injective with `K.card ≤ k`, hence surjective onto `K`.
    have hbij : Function.Surjective (fun i : Fin k ↦ (⟨ctr i, hctrK i⟩ : K)) := by
      have hinj' : Function.Injective (fun i : Fin k ↦ (⟨ctr i, hctrK i⟩ : K)) :=
        fun i j heq ↦ hinj (congrArg Subtype.val heq)
      have hcard_le : Fintype.card K ≤ Fintype.card (Fin k) := by
        rw [Fintype.card_coe, Fintype.card_fin]
        exact hsol.card_le
      have hcard_ge : Fintype.card (Fin k) ≤ Fintype.card K :=
        Fintype.card_le_of_injective _ hinj'
      exact (Fintype.bijective_iff_injective_and_card _).2
        ⟨hinj', le_antisymm hcard_ge hcard_le⟩ |>.2
    -- Split outliers `O` across the disjoint grids `A` and `B`.
    let A : Finset (TimedPoint ℝ) := Finset.univ.image a
    let B : Finset (TimedPoint ℝ) := Finset.univ.image b
    have hAB_disj : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro x hxA hxB
      obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hxA
      obtain ⟨n, -, heq⟩ := Finset.mem_image.1 hxB
      exact hdisj m n heq.symm
    let rA : ℕ := (O ∩ A).card
    let rB : ℕ := (O ∩ B).card
    have hrAB : rA + rB ≤ z := by
      have hdisjO : Disjoint (O ∩ A) (O ∩ B) :=
        Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hAB_disj
      have hsubO : (O ∩ A) ∪ (O ∩ B) ⊆ O :=
        Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left
      calc rA + rB = ((O ∩ A) ∪ (O ∩ B)).card := (Finset.card_union_of_disjoint hdisjO).symm
        _ ≤ O.card := Finset.card_le_card hsubO
        _ ≤ z := hOcard
    -- There exists `m₀ ≤ rA` with `a m₀ ∉ O`.
    let A_pref : Finset (TimedPoint ℝ) :=
      (Finset.univ.filter fun m : Fin (z + 1) ↦ m.1 ≤ rA).image a
    have hA_pref_card : A_pref.card = rA + 1 := by
      rw [Finset.card_image_of_injective _ ha_inj]
      have hbijF : (Finset.univ.filter fun m : Fin (z + 1) ↦ m.1 ≤ rA).card =
          (Finset.range (rA + 1)).card := by
        apply Finset.card_bij (fun m _ ↦ m.1)
        · intro m hm
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
          exact Finset.mem_range.2 (Nat.lt_succ_of_le hm)
        · intro m₁ _ m₂ _ hEq
          exact Fin.ext hEq
        · intro t ht
          have hlt : t < rA + 1 := Finset.mem_range.1 ht
          have htz : t < z + 1 := by omega
          exact ⟨⟨t, htz⟩, by simp; omega, rfl⟩
      rw [hbijF, Finset.card_range]
    have hOA_lt : (O ∩ A).card < A_pref.card := by change rA < A_pref.card; omega
    obtain ⟨ptA, hptA_mem, hptA_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hOA_lt
    obtain ⟨m₀, hm₀_f, rfl⟩ := Finset.mem_image.1 hptA_mem
    have hm₀_le : m₀.1 ≤ rA := (Finset.mem_filter.1 hm₀_f).2
    have ha_notO : a m₀ ∉ O := fun hO ↦
      hptA_not (Finset.mem_inter.2 ⟨hO, Finset.mem_image_of_mem _ (Finset.mem_univ m₀)⟩)
    -- There exists `n₀ ≥ z - rB` with `b n₀ ∉ O`.
    let B_suff : Finset (TimedPoint ℝ) :=
      (Finset.univ.filter fun n : Fin (z + 1) ↦ z - rB ≤ n.1).image b
    have hB_suff_card : B_suff.card = rB + 1 := by
      rw [Finset.card_image_of_injective _ hb_inj]
      have hbijF : (Finset.univ.filter fun n : Fin (z + 1) ↦ z - rB ≤ n.1).card =
          (Finset.range (rB + 1)).card := by
        apply Finset.card_bij (fun n _ ↦ z - n.1)
        · intro n hn
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hn
          exact Finset.mem_range.2 (by omega)
        · intro n₁ hn₁ n₂ hn₂ hEq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hn₁ hn₂
          have h1 : n₁.1 ≤ z := Nat.le_of_lt_succ n₁.2
          have h2 : n₂.1 ≤ z := Nat.le_of_lt_succ n₂.2
          exact Fin.ext (by omega)
        · intro t ht
          have hlt : t < rB + 1 := Finset.mem_range.1 ht
          have htz : z - t < z + 1 := by omega
          refine ⟨⟨z - t, htz⟩, by simp; omega, ?_⟩
          dsimp only
          omega
      rw [hbijF, Finset.card_range]
    have hOB_lt : (O ∩ B).card < B_suff.card := by change rB < B_suff.card; omega
    obtain ⟨ptB, hptB_mem, hptB_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hOB_lt
    obtain ⟨n₀, hn₀_f, rfl⟩ := Finset.mem_image.1 hptB_mem
    have hn₀_ge : z - rB ≤ n₀.1 := (Finset.mem_filter.1 hn₀_f).2
    have hb_notO : b n₀ ∉ O := fun hO ↦
      hptB_not (Finset.mem_inter.2 ⟨hO, Finset.mem_image_of_mem _ (Finset.mem_univ n₀)⟩)
    -- Cover `a m₀` and `b n₀` with centers `ca, cb ∈ K`.
    obtain ⟨ca, hcaK, hca_d⟩ := hcov (a m₀) (hsub iStar (haC m₀)) ha_notO
    obtain ⟨cb, hcbK, hcb_d⟩ := hcov (b n₀) (hsub iStar (hbC n₀)) hb_notO
    by_cases hcab : ca = cb
    · have hmn : m₀.1 ≤ n₀.1 := by omega
      have hmnR : (m₀.1 : ℝ) ≤ (n₀.1 : ℝ) := Nat.cast_le.2 hmn
      have hdist_ab : y₀ - x₀ ≤ dist (a m₀).point (b n₀).point := by
        rw [Real.dist_eq, ha_loc m₀, hb_loc n₀]
        have hdiff : (b n₀).point - (a m₀).point = (y₀ - x₀) + ((n₀.1 : ℝ) - (m₀.1 : ℝ)) * h := by
          rw [ha_loc m₀, hb_loc n₀]; ring
        have hge : y₀ - x₀ ≤ y₀ + (n₀.1 : ℝ) * h - (x₀ + (m₀.1 : ℝ) * h) := by nlinarith
        have hle_abs : y₀ + (n₀.1 : ℝ) * h - (x₀ + (m₀.1 : ℝ) * h) ≤
            |(x₀ + (m₀.1 : ℝ) * h) - (y₀ + (n₀.1 : ℝ) * h)| := by
          rw [abs_sub_comm]
          exact le_abs_self _
        linarith
      have htri : dist (a m₀).point (b n₀).point ≤
          dist (a m₀).point ca + dist ca (b n₀).point := dist_triangle _ _ _
      have hcb' : dist ca (b n₀).point ≤ r := by
        rw [hcab, dist_comm]
        exact hcb_d
      linarith
    · -- Since `ca ≠ cb` and `ctr` surjects onto `K`, one of them equals `ctr j` for `j ≠ iStar`.
      obtain ⟨ia, hia⟩ := hbij ⟨ca, hcaK⟩
      obtain ⟨ib, hib⟩ := hbij ⟨cb, hcbK⟩
      have hia_eq : ctr ia = ca := congrArg Subtype.val hia
      have hib_eq : ctr ib = cb := congrArg Subtype.val hib
      have hne_idx : ia ≠ iStar ∨ ib ≠ iStar := by
        by_contra hboth
        push Not at hboth
        exact hcab (by rw [← hia_eq, ← hib_eq, hboth.1, hboth.2])
      rcases hne_idx with hia_ne | hib_ne
      · have hgap := hsep iStar ia hia_ne.symm (a m₀) (haC m₀) (p ia) (hpC ia)
        have htri := dist_triangle (a m₀).point ca (p ia).point
        have hpa' : dist ca (p ia).point ≤ r := by
          rw [← hia_eq, dist_comm]
          exact hdist ia
        linarith
      · have hgap := hsep iStar ib hib_ne.symm (b n₀) (hbC n₀) (p ib) (hpC ib)
        have htri := dist_triangle (b n₀).point cb (p ib).point
        have hpb' : dist cb (p ib).point ≤ r := by
          rw [← hib_eq, dist_comm]
          exact hdist ib
        linarith
  · -- `ctr` is not injective: two distinct clusters share a center, giving `2r ≥ sep ≥ y₀ - x₀`.
    unfold Function.Injective at hinj
    push Not at hinj
    obtain ⟨i, j, heq, hij⟩ := hinj
    have hgap := hsep i j hij (p i) (hpC i) (p j) (hpC j)
    have htri := dist_triangle (p i).point (ctr i) (p j).point
    have hdj : dist (ctr i) (p j).point ≤ r := by
      rw [heq, dist_comm]
      exact hdist j
    linarith [hdist i]

end

end Papers.arxiv_2109_11853
