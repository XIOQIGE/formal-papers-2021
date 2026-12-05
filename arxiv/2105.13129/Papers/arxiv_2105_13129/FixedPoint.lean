module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nihal TaŞ, Nihal Özgür, "A New
   Generalization of Rhoades' Condition", arXiv:2105.13129 (v1),
   https://arxiv.org/abs/2105.13129. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_13129.SmulianAndChebyshev

import Mathlib.Order.Zorn
import Mathlib.Tactic

/-!
# Fixed Point Theorem for Condition $(\mathbf{NS25})$ in Reflexive $S$-Banach Spaces

This module formalizes the main fixed point theorem (Theorem 3.1) in Section 3 of Nihal Taş
and Nihal Özgür, *A New Generalization of Rhoades' Condition* (`arXiv:2105.13129v1`):

- **Uniqueness (`SNormedSpace.unique_fixedPoint_of_ns25On`)**: Any self-mapping $T : A \to A$
  satisfying Rhoades' contractive condition $(\mathbf{NS25})$ on a subset $A$ has at most one
  fixed point.
- **Existence and uniqueness (`SNormedSpace.existsUnique_fixedPoint_of_ns25`)**: If $X$ is a
  reflexive $S$-Banach space whose symmetric gauge $\rho_S(x) = \Vert 0, x, -x \Vert$ is
  subadditive, $A \subseteq X$ is a nonempty, $S$-closed, $S$-bounded, convex subset with
  $S$-normal structure, and $T : A \to A$ is $S$-continuous and satisfies $(\mathbf{NS25})$,
  then $T$ possesses a unique fixed point in $A$.

## Main declarations

- `SNormedSpace.unique_fixedPoint_of_ns25On`.
- `SNormedSpace.existsUnique_fixedPoint_of_ns25`.

## Source correspondence

- `snormedspaces_son.tex` (`arXiv:2105.13129v1`, Section 3):
  - Theorem 3.1 (lines 1081–1759): `SNormedSpace.unique_fixedPoint_of_ns25On` and
    `SNormedSpace.existsUnique_fixedPoint_of_ns25` (with explicit subadditivity of the symmetric
    gauge $\rho_S(x) = \Vert 0, x, -x \Vert$ required for convexity of $S$-Chebyshev centers and
    convex-hull $S$-diameter invariance; see `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2105_13129

namespace SNormedSpace

open Filter Set Topology

section FixedPointTheorem

variable {X : Type*} [AddCommGroup X] [Module ℝ X] (S : SNormedSpace X)

/-- Uniqueness of fixed points under $(\mathbf{NS25})$ on a subset $A \subseteq X$: any two fixed
points of a mapping $T : A \to A$ satisfying `S.SatisfiesNS25On A T` must coincide. -/
theorem unique_fixedPoint_of_ns25On {A : Set X} {T : A → A}
    (hns25 : S.SatisfiesNS25On A T) {x y : A} (hx : T x = x) (hy : T y = y) :
    x = y := by
  by_contra hxy
  have hlt := (S.satisfiesNS25On_def A T).mp hns25 x y hxy
  rw [hx, hy, sub_self, snorm_zero, S.snorm_zero_sub_symm (y : X) (x : X)] at hlt
  simp only [lt_max_iff, lt_irrefl, false_or, or_false, sub_self, snorm_zero, or_self] at hlt
  linarith [S.nonneg 0 ((x : X) - (y : X)) ((y : X) - (x : X))]

private lemma convex_symmGauge_sub_le
    (hsub : S.IsSubadditiveSymmetricGauge) (w : X) (M : ℝ) :
    Convex ℝ { u : X | S.symmGauge (u - w) ≤ M } := by
  rw [S.isSubadditiveSymmetricGauge_def] at hsub
  intro u₁ hu₁ u₂ hu₂ a b ha hb hab
  have hlin : (a • u₁ + b • u₂) - w = a • (u₁ - w) + b • (u₂ - w) := by
    calc
      (a • u₁ + b • u₂) - w = (a • u₁ + b • u₂) - (a + b) • w := by rw [hab, one_smul]
      _ = a • (u₁ - w) + b • (u₂ - w) := by module
  have hu₁' : S.symmGauge (u₁ - w) ≤ M := hu₁
  have hu₂' : S.symmGauge (u₂ - w) ≤ M := hu₂
  calc
    S.symmGauge ((a • u₁ + b • u₂) - w)
        = S.symmGauge (a • (u₁ - w) + b • (u₂ - w)) := by rw [hlin]
    _ ≤ S.symmGauge (a • (u₁ - w)) + S.symmGauge (b • (u₂ - w)) := hsub _ _
    _ = a * S.symmGauge (u₁ - w) + b * S.symmGauge (u₂ - w) := by
        rw [S.symmGauge_smul, S.symmGauge_smul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * M + b * M := by nlinarith
    _ = (a + b) * M := by ring
    _ = M := by rw [hab, one_mul]

private lemma convex_symmGauge_sub_lt
    (hsub : S.IsSubadditiveSymmetricGauge) (w : X) (D : ℝ) :
    Convex ℝ { u : X | S.symmGauge (u - w) < D } := by
  rw [S.isSubadditiveSymmetricGauge_def] at hsub
  intro u₁ hu₁ u₂ hu₂ a b ha hb hab
  have hu₁' : S.symmGauge (u₁ - w) < D := hu₁
  have hu₂' : S.symmGauge (u₂ - w) < D := hu₂
  by_cases ha0 : a = 0
  · subst ha0
    rw [zero_add] at hab
    subst hab
    rw [zero_smul, one_smul, zero_add]
    exact hu₂'
  · have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    have hlin : (a • u₁ + b • u₂) - w = a • (u₁ - w) + b • (u₂ - w) := by
      calc
        (a • u₁ + b • u₂) - w = (a • u₁ + b • u₂) - (a + b) • w := by rw [hab, one_smul]
        _ = a • (u₁ - w) + b • (u₂ - w) := by module
    calc
      S.symmGauge ((a • u₁ + b • u₂) - w)
          = S.symmGauge (a • (u₁ - w) + b • (u₂ - w)) := by rw [hlin]
      _ ≤ S.symmGauge (a • (u₁ - w)) + S.symmGauge (b • (u₂ - w)) := hsub _ _
      _ = a * S.symmGauge (u₁ - w) + b * S.symmGauge (u₂ - w) := by
          rw [S.symmGauge_smul, S.symmGauge_smul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ < a * D + b * D := by nlinarith
      _ = (a + b) * D := by ring
      _ = D := by rw [hab, one_mul]

private lemma convex_sClosure
    (hsub : S.IsSubadditiveSymmetricGauge) {E : Set X} (hE : Convex ℝ E) :
    Convex ℝ (S.sClosure E) := by
  rw [S.isSubadditiveSymmetricGauge_def] at hsub
  intro u hu v hv a b ha hb hab
  rw [S.mem_sClosure_iff] at hu hv ⊢
  obtain ⟨useq, huseqE, huseq⟩ := hu
  obtain ⟨vseq, hvseqE, hvseq⟩ := hv
  refine ⟨fun n ↦ a • useq n + b • vseq n, fun n ↦ hE (huseqE n) (hvseqE n) ha hb hab, ?_⟩
  rw [S.sConvergesTo_iff] at huseq hvseq ⊢
  intro ε hε
  obtain ⟨n₁, hn₁⟩ := huseq (ε / (2 * (a + 1))) (by positivity)
  obtain ⟨n₂, hn₂⟩ := hvseq (ε / (2 * (b + 1))) (by positivity)
  refine ⟨max n₁ n₂, fun n hn ↦ ?_⟩
  have h1 : S.snorm 0 ((a • useq n + b • vseq n) - (a • u + b • v))
      ((a • u + b • v) - (a • useq n + b • vseq n)) =
      S.symmGauge (a • (useq n - u) + b • (vseq n - v)) := by
    have hdiff1 : (a • useq n + b • vseq n) - (a • u + b • v) =
        a • (useq n - u) + b • (vseq n - v) := by module
    have hdiff2 : (a • u + b • v) - (a • useq n + b • vseq n) =
        -(a • (useq n - u) + b • (vseq n - v)) := by module
    rw [symmGauge_apply, hdiff1, hdiff2]
  have hu_symm : S.symmGauge (useq n - u) = S.snorm 0 (useq n - u) (u - useq n) := by
    rw [symmGauge_apply, neg_sub]
  have hv_symm : S.symmGauge (vseq n - v) = S.snorm 0 (vseq n - v) (v - vseq n) := by
    rw [symmGauge_apply, neg_sub]
  have htri := hsub (a • (useq n - u)) (b • (vseq n - v))
  rw [S.symmGauge_smul, S.symmGauge_smul, abs_of_nonneg ha, abs_of_nonneg hb,
    hu_symm, hv_symm] at htri
  have hun : S.snorm 0 (useq n - u) (u - useq n) < ε / (2 * (a + 1)) :=
    hn₁ n (le_of_max_le_left hn)
  have hvn : S.snorm 0 (vseq n - v) (v - vseq n) < ε / (2 * (b + 1)) :=
    hn₂ n (le_of_max_le_right hn)
  have ha_mul : a * S.snorm 0 (useq n - u) (u - useq n) ≤ ε / 2 := by
    have hmul : a * S.snorm 0 (useq n - u) (u - useq n) ≤ a * (ε / (2 * (a + 1))) :=
      mul_le_mul_of_nonneg_left hun.le ha
    have hfrac : a * (ε / (2 * (a + 1))) ≤ ε / 2 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    exact hmul.trans hfrac
  have hb_mul : b * S.snorm 0 (vseq n - v) (v - vseq n) ≤ ε / 2 := by
    have hmul : b * S.snorm 0 (vseq n - v) (v - vseq n) ≤ b * (ε / (2 * (b + 1))) :=
      mul_le_mul_of_nonneg_left hvn.le hb
    have hfrac : b * (ε / (2 * (b + 1))) ≤ ε / 2 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    exact hmul.trans hfrac
  have hsum_lt : a * S.snorm 0 (useq n - u) (u - useq n) +
      b * S.snorm 0 (vseq n - v) (v - vseq n) < ε := by
    by_cases ha0 : a = 0
    · subst ha0
      rw [zero_add] at hab
      subst hab
      have h1_lt : 1 * S.snorm 0 (vseq n - v) (v - vseq n) < ε := by
        have hfrac : ε / (2 * ((1 : ℝ) + 1)) < ε := by linarith
        linarith
      linarith
    · have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      have ha_strict : a * S.snorm 0 (useq n - u) (u - useq n) < ε / 2 := by
        have hmul : a * S.snorm 0 (useq n - u) (u - useq n) < a * (ε / (2 * (a + 1))) :=
          mul_lt_mul_of_pos_left hun hapos
        have hfrac : a * (ε / (2 * (a + 1))) ≤ ε / 2 := by
          rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith
        exact hmul.trans_le hfrac
      linarith
  rw [h1]
  exact htri.trans_lt hsum_lt

private lemma sDiam_sChebyshevCenter_le
    {F : Set X} (hFne : F.Nonempty) (hbdd : S.IsSBounded F)
    (hCne : (S.sChebyshevCenter F).Nonempty) :
    S.sDiam (S.sChebyshevCenter F) ≤ S.sChebyshevRadius F := by
  refine S.sDiam_le hCne fun x hx y hy ↦ ?_
  rw [S.mem_sChebyshevCenter_iff] at hx hy
  calc
    S.snorm 0 (x - y) (y - x) ≤ S.sRadius F x := S.snorm_le_sRadius hFne hbdd x hy.1
    _ = S.sChebyshevRadius F := hx.2

/-- Theorem 3.1 (with explicit symmetric-gauge subadditivity): if $X$ is a reflexive
$S$-Banach space whose symmetric gauge $\rho_S(x) = \Vert 0, x, -x \Vert$ is subadditive,
$A \subseteq X$ is a nonempty, $S$-closed, $S$-bounded, convex subset having $S$-normal structure,
and $T : A \to A$ is $S$-continuous and satisfies Rhoades' condition $(\mathbf{NS25})$, then $T$
has a unique fixed point in $A$. -/
theorem existsUnique_fixedPoint_of_ns25
    (hrefl : S.IsReflexiveSBanach) (hsub : S.IsSubadditiveSymmetricGauge)
    {A : Set X} (hA : A.Nonempty) (hclosed : S.IsSClosed A) (hbdd : S.IsSBounded A)
    (hconv : Convex ℝ A) (hnorm : S.HasSNormalStructure A)
    {T : A → A} (hcont : S.SContinuousOn A T) (hns25 : S.SatisfiesNS25On A T) :
    ∃! x : A, T x = x := by
  let IsAdm (F : Set X) : Prop :=
    F ⊆ A ∧ F.Nonempty ∧ S.IsSClosed F ∧ Convex ℝ F ∧
      ∀ x : A, (x : X) ∈ F → (T x : X) ∈ F
  let 𝒜 : Set (Set X) := { F : Set X | IsAdm F }
  have hA_adm : A ∈ 𝒜 := ⟨Subset.rfl, hA, hclosed, hconv, fun x _ ↦ (T x).property⟩
  have hzorn : ∃ F, F ⊆ A ∧ Minimal (· ∈ 𝒜) F := by
    refine zorn_superset_nonempty 𝒜 (fun c hc hchain hcne ↦ ?_) A hA_adm
    let F₀ : Set X := ⋂ i : c, (i : Set X)
    have hdir : Directed (· ⊇ ·) (fun i : c ↦ (i : Set X)) := by
      intro i j
      by_cases hij : (i : Set X) = (j : Set X)
      · exact ⟨i, Subset.rfl, hij.subset⟩
      · rcases hchain i.2 j.2 hij with h | h
        · exact ⟨i, Subset.rfl, h⟩
        · exact ⟨j, h, Subset.rfl⟩
    have hF₀_ne : F₀.Nonempty := by
      refine S.sInter_directed_nonempty_of_isReflexiveSBanach hrefl hdir fun i ↦ ?_
      obtain ⟨hiA, hine, hicl, hiconv, _⟩ := hc i.2
      have hibdd : S.IsSBounded (i : Set X) := by
        rw [S.isSBounded_def] at hbdd ⊢
        obtain ⟨r, hr0, hr⟩ := hbdd
        exact ⟨r, hr0, fun x hx y hy ↦ hr x (hiA hx) y (hiA hy)⟩
      exact ⟨hine, hicl, hibdd, hiconv⟩
    obtain ⟨s₀, hs₀⟩ := hcne
    have hF₀_sub : F₀ ⊆ A :=
      (iInter_subset (fun i : c ↦ (i : Set X)) ⟨s₀, hs₀⟩).trans (hc hs₀).1
    have hF₀_closed : S.IsSClosed F₀ := by
      let : NormedAddCommGroup X := S.canonicalNormedAddCommGroup
      refine S.isSClosed_iff_isClosed.mpr (isClosed_iInter fun i : c ↦ ?_)
      exact S.isSClosed_iff_isClosed.mp (hc i.2).2.2.1
    have hF₀_conv : Convex ℝ F₀ :=
      convex_iInter fun i : c ↦ (hc i.2).2.2.2.1
    have hF₀_inv : ∀ x : A, (x : X) ∈ F₀ → (T x : X) ∈ F₀ := by
      intro x hx
      refine mem_iInter.mpr fun i : c ↦ ?_
      exact (hc i.2).2.2.2.2 x (mem_iInter.mp hx i)
    refine ⟨F₀, ⟨hF₀_sub, hF₀_ne, hF₀_closed, hF₀_conv, hF₀_inv⟩, fun s hs ↦ ?_⟩
    exact iInter_subset (fun i : c ↦ (i : Set X)) ⟨s, hs⟩
  obtain ⟨F, _, hFmin⟩ := hzorn
  obtain ⟨hFA, hFne, hFclosed, hFconv, hFinv⟩ := hFmin.prop
  have hFbdd : S.IsSBounded F := by
    rw [S.isSBounded_def] at hbdd ⊢
    obtain ⟨r, hr0, hr⟩ := hbdd
    exact ⟨r, hr0, fun x hx y hy ↦ hr x (hFA hx) y (hFA hy)⟩
  have hFdiam_zero : S.sDiam F = 0 := by
    by_contra hdiam_ne
    have hdiam_pos : 0 < S.sDiam F :=
      lt_of_le_of_ne (S.sDiam_nonneg hFne hFbdd) (Ne.symm hdiam_ne)
    obtain ⟨u₀, hu₀_nd⟩ := (S.hasSNormalStructure_def A).mp hnorm F hFA hFbdd hFconv hdiam_pos
    obtain ⟨hu₀F, hu₀_rad⟩ := (S.isNonSDiametral_def F u₀).mp hu₀_nd
    let r₀ := S.sChebyshevRadius F
    have hr₀_lt : r₀ < S.sDiam F :=
      (S.sChebyshevRadius_le_sRadius hFne hFbdd hu₀F).trans_lt hu₀_rad
    obtain ⟨hCne, _, hCconv⟩ :=
      S.sChebyshevCenter_nonempty_isSClosed_convex hrefl hsub hFne hFclosed hFbdd hFconv
    have hC_sub_F : S.sChebyshevCenter F ⊆ F := fun _ hx ↦ (S.mem_sChebyshevCenter_iff.mp hx).1
    let stepSet (E : Set X) : Set X :=
      convexHull ℝ (E ∪ { y : X | ∃ x : A, (x : X) ∈ E ∧ y = (T x : X) })
    let Fseq : ℕ → Set X := Nat.rec (S.sChebyshevCenter F) (fun _ E ↦ stepSet E)
    have hFseq_sub : ∀ m : ℕ, Fseq m ⊆ F := by
      intro m
      induction m with
      | zero => exact hC_sub_F
      | succ m ih =>
          refine convexHull_min (union_subset ih ?_) hFconv
          rintro _ ⟨x, hx, rfl⟩
          exact hFinv x (ih hx)
    have hFseq_mono : Monotone Fseq := by
      refine monotone_nat_of_le_succ fun m ↦ ?_
      exact subset_union_left.trans (subset_convexHull ℝ _)
    have hFseq_ne : ∀ m : ℕ, (Fseq m).Nonempty := fun m ↦
      hCne.mono (hFseq_mono (Nat.zero_le m))
    have hFseq_conv : ∀ m : ℕ, Convex ℝ (Fseq m) := by
      intro m
      cases m with
      | zero => exact hCconv
      | succ m => exact convex_convexHull ℝ _
    have hFseq_bdd : ∀ m : ℕ, S.IsSBounded (Fseq m) := by
      intro m
      rw [S.isSBounded_def] at hFbdd ⊢
      obtain ⟨r, hr0, hr⟩ := hFbdd
      exact ⟨r, hr0, fun x hx y hy ↦ hr x (hFseq_sub m hx) y (hFseq_sub m hy)⟩
    have hFseq_diam : ∀ m : ℕ, S.sDiam (Fseq m) ≤ r₀ := by
      intro m
      induction m with
      | zero => exact S.sDiam_sChebyshevCenter_le hFne hFbdd hCne
      | succ m ih =>
          have hpair_m : ∀ u ∈ Fseq m, ∀ v ∈ Fseq m, S.symmGauge (u - v) ≤ r₀ := by
            intro u hu v hv
            have hsymm : S.symmGauge (u - v) = S.snorm 0 (u - v) (v - u) := by
              rw [symmGauge_apply, neg_sub]
            rw [hsymm]
            exact (S.snorm_le_sDiam (hFseq_bdd m) hu hv).trans ih
          have hself_m : ∀ y : A, (y : X) ∈ Fseq m →
              S.symmGauge ((y : X) - (T y : X)) ≤ r₀ := by
            intro y hy
            by_contra hnot
            push Not at hnot
            let D := S.symmGauge ((y : X) - (T y : X))
            have hstrict : ∀ k : ℕ, k ≤ m → ∀ u ∈ Fseq k,
                S.symmGauge (u - (T y : X)) < D := by
              intro k hkm
              induction k with
              | zero =>
                  intro u hu
                  have hu' := S.mem_sChebyshevCenter_iff.mp hu
                  have hTyF : (T y : X) ∈ F := hFinv y (hFseq_sub m hy)
                  have hsymm : S.symmGauge (u - (T y : X)) =
                      S.snorm 0 (u - (T y : X)) ((T y : X) - u) := by
                    rw [symmGauge_apply, neg_sub]
                  have hle : S.symmGauge (u - (T y : X)) ≤ r₀ := by
                    rw [hsymm]
                    exact (S.snorm_le_sRadius hFne hFbdd u hTyF).trans hu'.2.le
                  exact hle.trans_lt hnot
              | succ k ihk =>
                  have hk_lt_m : k < m := Nat.lt_of_succ_le hkm
                  have ihk' := ihk hk_lt_m.le
                  intro u hu
                  have hsubU :
                      (Fseq k ∪ { w : X | ∃ z : A, (z : X) ∈ Fseq k ∧ w = (T z : X) }) ⊆
                        { w : X | S.symmGauge (w - (T y : X)) < D } := by
                    rintro w (hw | ⟨z, hz, rfl⟩)
                    · exact ihk' w hw
                    · by_cases hzy : z = y
                      · subst hzy
                        simp only [mem_ofPred_eq, sub_self, S.symmGauge_eq_zero_iff.mpr rfl]
                        exact (S.sChebyshevRadius_nonneg hFne hFbdd).trans_lt hnot
                      · have hlt := (S.satisfiesNS25On_def A T).mp hns25 z y hzy
                        have hzm : (z : X) ∈ Fseq m := hFseq_mono hk_lt_m.le hz
                        have hTzm : (T z : X) ∈ Fseq m :=
                          hFseq_mono hkm (subset_convexHull ℝ _ (Or.inr ⟨z, hz, rfl⟩))
                        have ht1 : S.snorm 0 ((z : X) - (y : X)) ((y : X) - (z : X)) ≤ D := by
                          have hsymm : S.snorm 0 ((z : X) - (y : X)) ((y : X) - (z : X)) =
                              S.symmGauge ((z : X) - (y : X)) := by
                            rw [symmGauge_apply, neg_sub]
                          rw [hsymm]
                          exact (hpair_m _ hzm _ hy).trans hnot.le
                        have ht2 :
                            S.snorm 0 ((T z : X) - (z : X)) ((z : X) - (T z : X)) ≤ D := by
                          have hsymm : S.snorm 0 ((T z : X) - (z : X)) ((z : X) - (T z : X)) =
                              S.symmGauge ((T z : X) - (z : X)) := by
                            rw [symmGauge_apply, neg_sub]
                          rw [hsymm]
                          exact (hpair_m _ hTzm _ hzm).trans hnot.le
                        have ht3 :
                            S.snorm 0 ((T y : X) - (y : X)) ((y : X) - (T y : X)) ≤ D := by
                          have hsymm : S.snorm 0 ((T y : X) - (y : X)) ((y : X) - (T y : X)) =
                              S.symmGauge ((y : X) - (T y : X)) := by
                            rw [S.snorm_zero_sub_symm, symmGauge_apply, neg_sub]
                          rw [hsymm]
                        have ht4 :
                            S.snorm 0 ((T y : X) - (z : X)) ((z : X) - (T y : X)) ≤ D := by
                          have hsymm : S.snorm 0 ((T y : X) - (z : X)) ((z : X) - (T y : X)) =
                              S.symmGauge ((z : X) - (T y : X)) := by
                            rw [S.snorm_zero_sub_symm, symmGauge_apply, neg_sub]
                          rw [hsymm]
                          exact (ihk' (z : X) hz).le
                        have ht5 :
                            S.snorm 0 ((T z : X) - (y : X)) ((y : X) - (T z : X)) ≤ D := by
                          have hsymm : S.snorm 0 ((T z : X) - (y : X)) ((y : X) - (T z : X)) =
                              S.symmGauge ((T z : X) - (y : X)) := by
                            rw [symmGauge_apply, neg_sub]
                          rw [hsymm]
                          exact (hpair_m _ hTzm _ hy).trans hnot.le
                        have hlhs : S.snorm 0 ((T z : X) - (T y : X)) ((T y : X) - (T z : X)) =
                            S.symmGauge ((T z : X) - (T y : X)) := by
                          rw [symmGauge_apply, neg_sub]
                        have hmax : max (S.snorm 0 ((z : X) - (y : X)) ((y : X) - (z : X)))
                            (max (S.snorm 0 ((T z : X) - (z : X)) ((z : X) - (T z : X)))
                              (max (S.snorm 0 ((T y : X) - (y : X)) ((y : X) - (T y : X)))
                                (max (S.snorm 0 ((T y : X) - (z : X)) ((z : X) - (T y : X)))
                                  (S.snorm 0 ((T z : X) - (y : X)) ((y : X) - (T z : X)))))) ≤
                            D := by
                          simp only [max_le_iff, ht1, ht2, ht3, ht4, ht5, and_self]
                        change S.symmGauge ((T z : X) - (T y : X)) < D
                        rw [← hlhs]
                        exact hlt.trans_le hmax
                  exact convexHull_min hsubU (S.convex_symmGauge_sub_lt hsub (T y : X) D) hu
            exact lt_irrefl D (hstrict m le_rfl (y : X) hy)
          have hcross_m : ∀ x y : A, (x : X) ∈ Fseq m → (y : X) ∈ Fseq m →
              S.symmGauge ((x : X) - (T y : X)) ≤ r₀ := by
            intro x y hx hy
            have hk : ∀ k : ℕ, k ≤ m → ∀ u ∈ Fseq k,
                S.symmGauge (u - (T y : X)) ≤ r₀ := by
              intro k hkm
              induction k with
              | zero =>
                  intro u hu
                  have hu' := S.mem_sChebyshevCenter_iff.mp hu
                  have hTyF : (T y : X) ∈ F := hFinv y (hFseq_sub m hy)
                  have hsymm : S.symmGauge (u - (T y : X)) =
                      S.snorm 0 (u - (T y : X)) ((T y : X) - u) := by
                    rw [symmGauge_apply, neg_sub]
                  rw [hsymm]
                  exact (S.snorm_le_sRadius hFne hFbdd u hTyF).trans hu'.2.le
              | succ k ihk =>
                  have hk_lt_m : k < m := Nat.lt_of_succ_le hkm
                  have ihk' := ihk hk_lt_m.le
                  intro u hu
                  have hsubC :
                      (Fseq k ∪ { w : X | ∃ z : A, (z : X) ∈ Fseq k ∧ w = (T z : X) }) ⊆
                        { w : X | S.symmGauge (w - (T y : X)) ≤ r₀ } := by
                    rintro w (hw | ⟨z, hz, rfl⟩)
                    · exact ihk' w hw
                    · by_cases hzy : z = y
                      · subst hzy
                        simp only [mem_ofPred_eq, sub_self, S.symmGauge_eq_zero_iff.mpr rfl]
                        exact S.sChebyshevRadius_nonneg hFne hFbdd
                      · have hlt := (S.satisfiesNS25On_def A T).mp hns25 z y hzy
                        have hzm : (z : X) ∈ Fseq m := hFseq_mono hk_lt_m.le hz
                        have hTzm : (T z : X) ∈ Fseq m :=
                          hFseq_mono hkm (subset_convexHull ℝ _ (Or.inr ⟨z, hz, rfl⟩))
                        have ht1 :
                            S.snorm 0 ((z : X) - (y : X)) ((y : X) - (z : X)) ≤ r₀ := by
                          have hsymm : S.snorm 0 ((z : X) - (y : X)) ((y : X) - (z : X)) =
                              S.symmGauge ((z : X) - (y : X)) := by
                            rw [symmGauge_apply, neg_sub]
                          rw [hsymm]
                          exact hpair_m _ hzm _ hy
                        have ht2 :
                            S.snorm 0 ((T z : X) - (z : X)) ((z : X) - (T z : X)) ≤ r₀ := by
                          have hsymm : S.snorm 0 ((T z : X) - (z : X)) ((z : X) - (T z : X)) =
                              S.symmGauge ((T z : X) - (z : X)) := by
                            rw [symmGauge_apply, neg_sub]
                          rw [hsymm]
                          exact hpair_m _ hTzm _ hzm
                        have ht3 :
                            S.snorm 0 ((T y : X) - (y : X)) ((y : X) - (T y : X)) ≤ r₀ := by
                          have hsymm : S.snorm 0 ((T y : X) - (y : X)) ((y : X) - (T y : X)) =
                              S.symmGauge ((y : X) - (T y : X)) := by
                            rw [S.snorm_zero_sub_symm, symmGauge_apply, neg_sub]
                          rw [hsymm]
                          exact hself_m y hy
                        have ht4 :
                            S.snorm 0 ((T y : X) - (z : X)) ((z : X) - (T y : X)) ≤ r₀ := by
                          have hsymm : S.snorm 0 ((T y : X) - (z : X)) ((z : X) - (T y : X)) =
                              S.symmGauge ((z : X) - (T y : X)) := by
                            rw [S.snorm_zero_sub_symm, symmGauge_apply, neg_sub]
                          rw [hsymm]
                          exact ihk' (z : X) hz
                        have ht5 :
                            S.snorm 0 ((T z : X) - (y : X)) ((y : X) - (T z : X)) ≤ r₀ := by
                          have hsymm : S.snorm 0 ((T z : X) - (y : X)) ((y : X) - (T z : X)) =
                              S.symmGauge ((T z : X) - (y : X)) := by
                            rw [symmGauge_apply, neg_sub]
                          rw [hsymm]
                          exact hpair_m _ hTzm _ hy
                        have hlhs : S.snorm 0 ((T z : X) - (T y : X)) ((T y : X) - (T z : X)) =
                            S.symmGauge ((T z : X) - (T y : X)) := by
                          rw [symmGauge_apply, neg_sub]
                        have hmax : max (S.snorm 0 ((z : X) - (y : X)) ((y : X) - (z : X)))
                            (max (S.snorm 0 ((T z : X) - (z : X)) ((z : X) - (T z : X)))
                              (max (S.snorm 0 ((T y : X) - (y : X)) ((y : X) - (T y : X)))
                                (max (S.snorm 0 ((T y : X) - (z : X)) ((z : X) - (T y : X)))
                                  (S.snorm 0 ((T z : X) - (y : X)) ((y : X) - (T z : X)))))) ≤
                            r₀ := by
                          simp only [max_le_iff, ht1, ht2, ht3, ht4, ht5, and_self]
                        change S.symmGauge ((T z : X) - (T y : X)) ≤ r₀
                        rw [← hlhs]
                        exact (hlt.trans_le hmax).le
                  exact convexHull_min hsubC (S.convex_symmGauge_sub_le hsub (T y : X) r₀) hu
            exact hk m le_rfl (x : X) hx
          have hTT_m : ∀ x y : A, (x : X) ∈ Fseq m → (y : X) ∈ Fseq m →
              S.symmGauge ((T x : X) - (T y : X)) ≤ r₀ := by
            intro x y hx hy
            by_cases hxy : x = y
            · subst hxy
              simp only [sub_self, S.symmGauge_eq_zero_iff.mpr rfl]
              exact S.sChebyshevRadius_nonneg hFne hFbdd
            · have hlt := (S.satisfiesNS25On_def A T).mp hns25 x y hxy
              have ht1 : S.snorm 0 ((x : X) - (y : X)) ((y : X) - (x : X)) ≤ r₀ := by
                have hsymm : S.snorm 0 ((x : X) - (y : X)) ((y : X) - (x : X)) =
                    S.symmGauge ((x : X) - (y : X)) := by
                  rw [symmGauge_apply, neg_sub]
                rw [hsymm]
                exact hpair_m _ hx _ hy
              have ht2 : S.snorm 0 ((T x : X) - (x : X)) ((x : X) - (T x : X)) ≤ r₀ := by
                have hsymm : S.snorm 0 ((T x : X) - (x : X)) ((x : X) - (T x : X)) =
                    S.symmGauge ((x : X) - (T x : X)) := by
                  rw [S.snorm_zero_sub_symm, symmGauge_apply, neg_sub]
                rw [hsymm]
                exact hself_m x hx
              have ht3 : S.snorm 0 ((T y : X) - (y : X)) ((y : X) - (T y : X)) ≤ r₀ := by
                have hsymm : S.snorm 0 ((T y : X) - (y : X)) ((y : X) - (T y : X)) =
                    S.symmGauge ((y : X) - (T y : X)) := by
                  rw [S.snorm_zero_sub_symm, symmGauge_apply, neg_sub]
                rw [hsymm]
                exact hself_m y hy
              have ht4 : S.snorm 0 ((T y : X) - (x : X)) ((x : X) - (T y : X)) ≤ r₀ := by
                have hsymm : S.snorm 0 ((T y : X) - (x : X)) ((x : X) - (T y : X)) =
                    S.symmGauge ((x : X) - (T y : X)) := by
                  rw [S.snorm_zero_sub_symm, symmGauge_apply, neg_sub]
                rw [hsymm]
                exact hcross_m x y hx hy
              have ht5 : S.snorm 0 ((T x : X) - (y : X)) ((y : X) - (T x : X)) ≤ r₀ := by
                have hsymm : S.snorm 0 ((T x : X) - (y : X)) ((y : X) - (T x : X)) =
                    S.symmGauge ((y : X) - (T x : X)) := by
                  rw [S.snorm_zero_sub_symm, symmGauge_apply, neg_sub]
                rw [hsymm]
                exact hcross_m y x hy hx
              have hlhs : S.snorm 0 ((T x : X) - (T y : X)) ((T y : X) - (T x : X)) =
                  S.symmGauge ((T x : X) - (T y : X)) := by
                rw [symmGauge_apply, neg_sub]
              have hmax : max (S.snorm 0 ((x : X) - (y : X)) ((y : X) - (x : X)))
                  (max (S.snorm 0 ((T x : X) - (x : X)) ((x : X) - (T x : X)))
                    (max (S.snorm 0 ((T y : X) - (y : X)) ((y : X) - (T y : X)))
                      (max (S.snorm 0 ((T y : X) - (x : X)) ((x : X) - (T y : X)))
                        (S.snorm 0 ((T x : X) - (y : X)) ((y : X) - (T x : X)))))) ≤ r₀ := by
                simp only [max_le_iff, ht1, ht2, ht3, ht4, ht5, and_self]
              rw [← hlhs]
              exact (hlt.trans_le hmax).le
          let G := Fseq m ∪ { w : X | ∃ z : A, (z : X) ∈ Fseq m ∧ w = (T z : X) }
          have hG_ne : G.Nonempty := (hFseq_ne m).mono subset_union_left
          have hG_bdd : S.IsSBounded G := by
            rw [S.isSBounded_def] at hFbdd ⊢
            obtain ⟨r, hr0, hr⟩ := hFbdd
            refine ⟨r, hr0, fun u hu v hv ↦ hr u ?_ v ?_⟩
            · rcases hu with hu | ⟨z, hz, rfl⟩
              · exact hFseq_sub m hu
              · exact hFinv z (hFseq_sub m hz)
            · rcases hv with hv | ⟨z, hz, rfl⟩
              · exact hFseq_sub m hv
              · exact hFinv z (hFseq_sub m hz)
          have hG_diam : S.sDiam G ≤ r₀ := by
            refine S.sDiam_le hG_ne fun u hu v hv ↦ ?_
            have hsymm : S.snorm 0 (u - v) (v - u) = S.symmGauge (u - v) := by
              rw [symmGauge_apply, neg_sub]
            rw [hsymm]
            rcases hu with hu | ⟨x, hx, rfl⟩ <;> rcases hv with hv | ⟨y, hy, rfl⟩
            · exact hpair_m u hu v hv
            · exact hcross_m ⟨u, hFA (hFseq_sub m hu)⟩ y hu hy
            · rw [← S.symmGauge_neg, neg_sub]
              exact hcross_m ⟨v, hFA (hFseq_sub m hv)⟩ x hv hx
            · exact hTT_m x y hx hy
          calc
            S.sDiam (Fseq (m + 1)) = S.sDiam (convexHull ℝ G) := rfl
            _ = S.sDiam G := S.sDiam_convexHull hsub hG_ne hG_bdd
            _ ≤ r₀ := hG_diam
    let F_inf : Set X := ⋃ m : ℕ, Fseq m
    have hFinf_sub_F : F_inf ⊆ F := iUnion_subset hFseq_sub
    have hFinf_sub_A : F_inf ⊆ A := hFinf_sub_F.trans hFA
    have hFinf_ne : F_inf.Nonempty := (hFseq_ne 0).mono (subset_iUnion Fseq 0)
    have hFinf_bdd : S.IsSBounded F_inf := by
      rw [S.isSBounded_def] at hFbdd ⊢
      obtain ⟨r, hr0, hr⟩ := hFbdd
      exact ⟨r, hr0, fun x hx y hy ↦ hr x (hFinf_sub_F hx) y (hFinf_sub_F hy)⟩
    have hFinf_conv : Convex ℝ F_inf := by
      intro u hu v hv a b ha hb hab
      obtain ⟨m₁, hm₁⟩ := mem_iUnion.mp hu
      obtain ⟨m₂, hm₂⟩ := mem_iUnion.mp hv
      let m := max m₁ m₂
      have hum : u ∈ Fseq m := hFseq_mono (le_max_left m₁ m₂) hm₁
      have hvm : v ∈ Fseq m := hFseq_mono (le_max_right m₁ m₂) hm₂
      exact mem_iUnion.mpr ⟨m, hFseq_conv m hum hvm ha hb hab⟩
    have hFinf_inv : ∀ x : A, (x : X) ∈ F_inf → (T x : X) ∈ F_inf := by
      intro x hx
      obtain ⟨m, hm⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨m + 1, subset_convexHull ℝ _ (Or.inr ⟨x, hm, rfl⟩)⟩
    have hFinf_diam : S.sDiam F_inf ≤ r₀ := by
      refine S.sDiam_le hFinf_ne fun u hu v hv ↦ ?_
      obtain ⟨m₁, hm₁⟩ := mem_iUnion.mp hu
      obtain ⟨m₂, hm₂⟩ := mem_iUnion.mp hv
      let m := max m₁ m₂
      have hum : u ∈ Fseq m := hFseq_mono (le_max_left m₁ m₂) hm₁
      have hvm : v ∈ Fseq m := hFseq_mono (le_max_right m₁ m₂) hm₂
      exact (S.snorm_le_sDiam (hFseq_bdd m) hum hvm).trans (hFseq_diam m)
    let M : Set X := S.sClosure F_inf
    have hM_sub_F : M ⊆ F := by
      let : NormedAddCommGroup X := S.canonicalNormedAddCommGroup
      dsimp only [M]
      rw [S.sClosure_eq_closure]
      exact closure_minimal hFinf_sub_F (S.isSClosed_iff_isClosed.mp hFclosed)
    have hM_ne : M.Nonempty := by
      let : NormedAddCommGroup X := S.canonicalNormedAddCommGroup
      dsimp only [M]
      rw [S.sClosure_eq_closure]
      exact hFinf_ne.mono subset_closure
    have hM_closed : S.IsSClosed M := by
      let : NormedAddCommGroup X := S.canonicalNormedAddCommGroup
      dsimp only [M]
      refine S.isSClosed_iff_isClosed.mpr ?_
      rw [S.sClosure_eq_closure]
      exact isClosed_closure
    have hM_inv : ∀ x : A, (x : X) ∈ M → (T x : X) ∈ M := by
      intro x hx
      rw [S.mem_sClosure_iff] at hx ⊢
      obtain ⟨xseq, hxseq, hconv_x⟩ := hx
      let xseqA : ℕ → A := fun n ↦ ⟨xseq n, hFinf_sub_A (hxseq n)⟩
      exact ⟨fun n ↦ (T (xseqA n) : X), fun n ↦ hFinf_inv (xseqA n) (hxseq n),
        (S.sContinuousOn_def A T).mp hcont xseqA x hconv_x⟩
    have hM_adm : M ∈ 𝒜 :=
      ⟨hM_sub_F.trans hFA, hM_ne, hM_closed, S.convex_sClosure hsub hFinf_conv, hM_inv⟩
    have hFM_eq : M = F := hFmin.eq_of_subset hM_adm hM_sub_F
    have hM_diam : S.sDiam M ≤ r₀ :=
      (S.sDiam_sClosure hsub hFinf_ne hFinf_bdd).trans_le hFinf_diam
    rw [hFM_eq] at hM_diam
    linarith
  have hF_subsing : F.Subsingleton :=
    (S.sDiam_eq_zero_iff_subsingleton hFne hFbdd).mp hFdiam_zero
  obtain ⟨x₀, hx₀F⟩ := hFne
  let p₀ : A := ⟨x₀, hFA hx₀F⟩
  have hp₀_fix : T p₀ = p₀ := by
    ext
    exact hF_subsing (hFinv p₀ hx₀F) hx₀F
  exact ⟨p₀, hp₀_fix, fun y hy ↦ S.unique_fixedPoint_of_ns25On hns25 hy hp₀_fix⟩

end FixedPointTheorem

end SNormedSpace

end Papers.arxiv_2105_13129
