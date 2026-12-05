module

public import Papers.arxiv_2104_11973.Defs

/-!
# Alternating-Word Distortion Identity for Circle Homeomorphisms (Lemma 2)

This module formalizes Lemma 2 (``) of Banecki and Szarek,
*Distortion in the group of circle homeomorphisms* (`arXiv:2104.11973v1`), proving the existence of
a universal alternating-word equation $x^{k_1} g_1 \cdots x^{k_l} g_l = x^k$ with
$k \neq k_1 + \cdots + k_l$ and generators $g_j \in G_{\mathrm{triv}} \cup \mathrm{T}$
independent of $\beta \in (0, 10^{-3})$ satisfied by $x = T_\beta$.

The development proceeds in three stages:

1. **Structural alternating-word combinator**: `Papers.arxiv_2104_11973.alternatingWordProd`,
   `Papers.arxiv_2104_11973.alternatingWordExpSum`, and
   `Papers.arxiv_2104_11973.alternatingWordInv` package products
   $x^{k_1} g_1 \cdots x^{k_l} g_l$ and their total $x$-exponent sums in an arbitrary group, with
   append, formal inversion, generator-set closure, and `List.ofFn` / `Finset.univ.sum` bridges.
2. **Realization and lift calculation in any
   `Papers.arxiv_2104_11973.IsInterpolatingCircleSubgroup G`**: we realize $f_1$ and $f_2$ via
   `Papers.arxiv_2104_11973.IsInterpolatingCircleSubgroup.exists_mem_eq_plCircleLift`, check
   their membership in `Papers.arxiv_2104_11973.circleHomeoTrivSet G`, and verify the exact
   real-lift identities for $H_1, H_2, H_3, H_4, H_5$ leading to ``,
   ``, and ``.
3. **Exported theorems**: `Papers.arxiv_2104_11973.lemma2_spec` (recording $k = 2$ and
   $\sum_j k_j = 8$), `Papers.arxiv_2104_11973.lemma2_of_isInterpolatingCircleSubgroup`,
   `Papers.arxiv_2104_11973.lemma2_paffPos`,
   `Papers.arxiv_2104_11973.lemma2_orientationPreservingDiffSubgroup`, and
   `Papers.arxiv_2104_11973.lemma2_diff`.

## Main declarations

- `Papers.arxiv_2104_11973.alternatingWordProd`,
  `Papers.arxiv_2104_11973.alternatingWordProd_singleton_zero_left`,
  `Papers.arxiv_2104_11973.alternatingWordProd_singleton_one_right`,
  `Papers.arxiv_2104_11973.alternatingWordExpSum`,
  `Papers.arxiv_2104_11973.alternatingWordInv`,
  `Papers.arxiv_2104_11973.alternatingWordProd_alternatingWordInv`,
  `Papers.arxiv_2104_11973.alternatingWordExpSum_alternatingWordInv`,
  `Papers.arxiv_2104_11973.mem_snd_alternatingWordInv`,
  `Papers.arxiv_2104_11973.alternatingWordProd_eq_list_ofFn`,
  `Papers.arxiv_2104_11973.alternatingWordExpSum_eq_finset_sum`.
- `Papers.arxiv_2104_11973.lemma2_spec`,
  `Papers.arxiv_2104_11973.lemma2_of_isInterpolatingCircleSubgroup`,
  `Papers.arxiv_2104_11973.lemma2_paffPos`,
  `Papers.arxiv_2104_11973.lemma2_orientationPreservingDiffSubgroup`,
  `Papers.arxiv_2104_11973.lemma2_diff`.

## Source correspondence

- Specification file: `main.tex`
- Lines 213–221 (``, ``):
  `Papers.arxiv_2104_11973.lemma2_spec`,
  `Papers.arxiv_2104_11973.lemma2_of_isInterpolatingCircleSubgroup`,
  `Papers.arxiv_2104_11973.lemma2_paffPos`,
  `Papers.arxiv_2104_11973.lemma2_orientationPreservingDiffSubgroup`,
  `Papers.arxiv_2104_11973.lemma2_diff`.
- Lines 270–346 (``, ``, ``):
  constructed via the interpolating subgroup lifts in Section 2 of this module.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2104_11973

open Function Set Dynamics
open scoped ContDiff Manifold

section AlternatingWord

/-- Product $x^{k_1} g_1 \cdots x^{k_l} g_l$ in a group `G` determined by a list `ws` of pairs
`(k_j, g_j) : ℤ × G`. -/
@[expose] def alternatingWordProd {G : Type*} [Group G] (x : G) (ws : List (ℤ × G)) : G :=
  (ws.map fun p ↦ x ^ p.1 * p.2).prod

/-- Definitional equality for `Papers.arxiv_2104_11973.alternatingWordProd`. -/
lemma alternatingWordProd_def {G : Type*} [Group G] (x : G) (ws : List (ℤ × G)) :
    alternatingWordProd x ws = (ws.map fun p ↦ x ^ p.1 * p.2).prod := rfl

/-- The empty alternating word evaluates to `1`. -/
@[simp, grind =] lemma alternatingWordProd_nil {G : Type*} [Group G] (x : G) :
    alternatingWordProd x ([] : List (ℤ × G)) = 1 := rfl

/-- Evaluation of `Papers.arxiv_2104_11973.alternatingWordProd` on `p :: ws`. -/
@[simp, grind =] lemma alternatingWordProd_cons {G : Type*} [Group G] (x : G) (p : ℤ × G)
    (ws : List (ℤ × G)) :
    alternatingWordProd x (p :: ws) = (x ^ p.1 * p.2) * alternatingWordProd x ws := rfl

/-- Appending alternating words multiplies their `Papers.arxiv_2104_11973.alternatingWordProd`
values. -/
@[simp] theorem alternatingWordProd_append {G : Type*} [Group G] (x : G)
    (ws₁ ws₂ : List (ℤ × G)) :
    alternatingWordProd x (ws₁ ++ ws₂) =
      alternatingWordProd x ws₁ * alternatingWordProd x ws₂ := by
  simp only [alternatingWordProd, List.map_append, List.prod_append]

/-- Single-factor evaluation for a generator pair `(0, g)`. -/
theorem alternatingWordProd_singleton_zero_left {G : Type*} [Group G] (x g : G) :
    alternatingWordProd x [(0, g)] = g := by
  simp

/-- Single-factor evaluation for a pure power pair `(r, 1)`. -/
theorem alternatingWordProd_singleton_one_right {G : Type*} [Group G] (x : G) (r : ℤ) :
    alternatingWordProd x [(r, 1)] = x ^ r := by
  simp

/-- Total $x$-exponent sum $\sum_j k_j$ of an alternating word `ws : List (ℤ × G)`. -/
@[expose] def alternatingWordExpSum {G : Type*} (ws : List (ℤ × G)) : ℤ :=
  (ws.map Prod.fst).sum

/-- Definitional equality for `Papers.arxiv_2104_11973.alternatingWordExpSum`. -/
lemma alternatingWordExpSum_def {G : Type*} (ws : List (ℤ × G)) :
    alternatingWordExpSum ws = (ws.map Prod.fst).sum := rfl

/-- The empty alternating word has exponent sum `0`. -/
@[simp, grind =] lemma alternatingWordExpSum_nil {G : Type*} :
    alternatingWordExpSum ([] : List (ℤ × G)) = 0 := rfl

/-- Exponent sum of `p :: ws`. -/
@[simp, grind =] lemma alternatingWordExpSum_cons {G : Type*} (p : ℤ × G)
    (ws : List (ℤ × G)) :
    alternatingWordExpSum (p :: ws) = p.1 + alternatingWordExpSum ws := rfl

/-- Appending alternating words adds their `Papers.arxiv_2104_11973.alternatingWordExpSum`
values. -/
@[simp] theorem alternatingWordExpSum_append {G : Type*} (ws₁ ws₂ : List (ℤ × G)) :
    alternatingWordExpSum (ws₁ ++ ws₂) =
      alternatingWordExpSum ws₁ + alternatingWordExpSum ws₂ := by
  simp only [alternatingWordExpSum, List.map_append, List.sum_append]

/-- Formal inversion of an alternating word `ws : List (ℤ × G)` reversing factor order and
splitting $(x^k g)^{-1} = (x^0 g^{-1})(x^{-k} \cdot 1)$. -/
@[expose] def alternatingWordInv {G : Type*} [Inv G] [One G] : List (ℤ × G) → List (ℤ × G)
  | [] => []
  | p :: ws => alternatingWordInv ws ++ [(0, p.2⁻¹), (-p.1, 1)]

/-- `Papers.arxiv_2104_11973.alternatingWordInv` sends the empty list to the empty list. -/
@[simp, grind =] lemma alternatingWordInv_nil {G : Type*} [Inv G] [One G] :
    alternatingWordInv ([] : List (ℤ × G)) = [] := rfl

/-- `Papers.arxiv_2104_11973.alternatingWordInv` on `p :: ws`. -/
@[simp, grind =] lemma alternatingWordInv_cons {G : Type*} [Inv G] [One G] (p : ℤ × G)
    (ws : List (ℤ × G)) :
    alternatingWordInv (p :: ws) = alternatingWordInv ws ++ [(0, p.2⁻¹), (-p.1, 1)] := rfl

/-- Formally inverting an alternating word inverts its
`Papers.arxiv_2104_11973.alternatingWordProd` in any group `G`. -/
@[simp] theorem alternatingWordProd_alternatingWordInv {G : Type*} [Group G] (x : G)
    (ws : List (ℤ × G)) :
    alternatingWordProd x (alternatingWordInv ws) = (alternatingWordProd x ws)⁻¹ := by
  induction ws with
  | nil => simp
  | cons p ws ih =>
    rw [alternatingWordInv_cons, alternatingWordProd_append, ih]
    simp only [alternatingWordProd_cons, alternatingWordProd_nil, zpow_zero, one_mul, mul_one,
      zpow_neg, mul_inv_rev, mul_assoc]

/-- Formally inverting an alternating word negates its
`Papers.arxiv_2104_11973.alternatingWordExpSum`. -/
@[simp] theorem alternatingWordExpSum_alternatingWordInv {G : Type*} [Inv G] [One G]
    (ws : List (ℤ × G)) :
    alternatingWordExpSum (alternatingWordInv ws) = -alternatingWordExpSum ws := by
  induction ws with
  | nil => simp
  | cons p ws ih =>
    rw [alternatingWordInv_cons, alternatingWordExpSum_append, ih, alternatingWordExpSum_cons]
    simp only [alternatingWordExpSum_cons, alternatingWordExpSum_nil]
    omega

/-- Generator-set closure under `Papers.arxiv_2104_11973.alternatingWordInv`: if `S` contains
`1` and is closed under inversion, then `Papers.arxiv_2104_11973.alternatingWordInv` preserves
membership of second components in `S`. -/
theorem mem_snd_alternatingWordInv {G : Type*} [Inv G] [One G] {S : Set G}
    (h1 : (1 : G) ∈ S) (hinv : ∀ g ∈ S, g⁻¹ ∈ S) {ws : List (ℤ × G)}
    (hws : ∀ p ∈ ws, p.2 ∈ S) :
    ∀ q ∈ alternatingWordInv ws, q.2 ∈ S := by
  induction ws with
  | nil => simp
  | cons p ws ih =>
    intro q hq
    rw [alternatingWordInv_cons, List.mem_append] at hq
    rcases hq with hq | hq
    · exact ih (fun r hr ↦ hws r (List.mem_cons_of_mem p hr)) q hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact hinv p.2 (hws p List.mem_cons_self)
      · exact h1

/-- Bridge from `Papers.arxiv_2104_11973.alternatingWordProd` to `List.ofFn` indexed by
`Fin ws.length`. -/
theorem alternatingWordProd_eq_list_ofFn {G : Type*} [Group G] (x : G)
    (ws : List (ℤ × G)) :
    (List.ofFn fun j : Fin ws.length ↦ x ^ ws[j].1 * ws[j].2).prod =
      alternatingWordProd x ws := by
  induction ws with
  | nil => simp
  | cons p ws ih =>
    change (List.ofFn fun j : Fin (ws.length + 1) ↦ x ^ (p :: ws)[j].1 * (p :: ws)[j].2).prod =
      alternatingWordProd x (p :: ws)
    rw [List.ofFn_succ, List.prod_cons, alternatingWordProd_cons, ← ih]
    rfl

/-- Bridge from `Papers.arxiv_2104_11973.alternatingWordExpSum` to `Finset.univ.sum` indexed by
`Fin ws.length`. -/
theorem alternatingWordExpSum_eq_finset_sum {G : Type*} (ws : List (ℤ × G)) :
    Finset.univ.sum (fun j : Fin ws.length ↦ ws[j].1) = alternatingWordExpSum ws := by
  induction ws with
  | nil => simp
  | cons p ws ih =>
    change (∑ j : Fin (ws.length + 1), (p :: ws)[j].1) = alternatingWordExpSum (p :: ws)
    rw [Fin.sum_univ_succ, alternatingWordExpSum_cons, ← ih]
    rfl

end AlternatingWord

section Lemma2Construction

private lemma strictMono_fin4 {v : Fin 4 → ℝ} (h01 : v 0 < v 1) (h12 : v 1 < v 2)
    (h23 : v 2 < v 3) : StrictMono v := by
  refine Fin.strictMono_iff_lt_succ.mpr fun k ↦ ?_
  fin_cases k
  · exact h01
  · exact h12
  · exact h23

private lemma lift_add_int {F : ℝ → ℝ} (hper : ∀ u : ℝ, F (u + 1) = F u + 1)
    (u : ℝ) (m : ℤ) : F (u + m) = F u + m := by
  simpa using AddCircle.lift_add_int_mul (T := (1 : ℝ)) hper u m

private lemma lift_sub_one {F : ℝ → ℝ} (hper : ∀ u : ℝ, F (u + 1) = F u + 1)
    (u : ℝ) : F (u - 1) = F u - 1 := by
  have h := hper (u - 1)
  rw [sub_add_cancel] at h
  linarith

private lemma lift_symm_add_one {F : ℝ ≃ₜ ℝ} (hper : ∀ u : ℝ, F (u + 1) = F u + 1)
    (u : ℝ) : F.symm (u + 1) = F.symm u + 1 := by
  apply F.injective
  rw [F.apply_symm_apply, hper, F.apply_symm_apply]

private lemma lift_symm_sub_one {F : ℝ ≃ₜ ℝ} (hper : ∀ u : ℝ, F (u + 1) = F u + 1)
    (u : ℝ) : F.symm (u - 1) = F.symm u - 1 :=
  lift_sub_one (lift_symm_add_one hper) u

private lemma strictMono_symm_real {F : ℝ ≃ₜ ℝ} (hsm : StrictMono F) : StrictMono F.symm := by
  intro a b hab
  by_contra hle
  have hba := hsm.monotone (le_of_not_gt hle)
  exact hab.not_ge (by simpa only [Homeomorph.apply_symm_apply] using hba)

private lemma isCircleMapLift_congr {F₁ F₂ : ℝ → ℝ} {g : UnitAddCircle → UnitAddCircle}
    (h : ∀ u : ℝ, F₁ u = F₂ u) (hL : IsCircleMapLift F₁ g) : IsCircleMapLift F₂ g := by
  have heq : F₁ = F₂ := funext h
  rwa [← heq]

private lemma isCircleMapLift_subgroup_mul
    {G : Subgroup (UnitAddCircle ≃ₜ UnitAddCircle)}
    {g₁ g₂ : G} {H₁ H₂ : ℝ → ℝ}
    (h₁ : IsCircleMapLift H₁ g₁.1) (h₂ : IsCircleMapLift H₂ g₂.1) :
    IsCircleMapLift (fun u ↦ H₁ (H₂ u)) (g₁ * g₂).1 := by
  refine ⟨h₁.continuous_lift.comp h₂.continuous_lift, fun u ↦ ?_⟩
  change ((H₁ (H₂ u) : ℝ) : UnitAddCircle) = g₁.1 (g₂.1 (u : UnitAddCircle))
  rw [h₁.semiconj (H₂ u), h₂.semiconj u]

private lemma isCircleMapLift_subgroup_trans
    {G : Subgroup (UnitAddCircle ≃ₜ UnitAddCircle)}
    {g₁ g₂ : G} {H₁ H₂ : ℝ ≃ₜ ℝ}
    (h₁ : IsCircleMapLift H₁ g₁.1) (h₂ : IsCircleMapLift H₂ g₂.1) :
    IsCircleMapLift (H₂.trans H₁) (g₁ * g₂).1 := by
  refine ⟨H₁.continuous.comp H₂.continuous, fun u ↦ ?_⟩
  change ((H₁ (H₂ u) : ℝ) : UnitAddCircle) = g₁.1 (g₂.1 (u : UnitAddCircle))
  rw [h₁.semiconj (H₂ u), h₂.semiconj u]

private lemma isCircleMapLift_subgroup_inv
    {G : Subgroup (UnitAddCircle ≃ₜ UnitAddCircle)}
    {g : G} {H : ℝ ≃ₜ ℝ} (hL : IsCircleMapLift H g.1) :
    IsCircleMapLift H.symm (g⁻¹).1 := by
  refine ⟨H.symm.continuous, fun u ↦ ?_⟩
  apply g.1.injective
  change g.1 ((H.symm u : ℝ) : UnitAddCircle) = g.1 (g.1.symm (u : UnitAddCircle))
  rw [g.1.apply_symm_apply, ← hL.semiconj (H.symm u), H.apply_symm_apply]

private lemma isCircleMapLift_circleSubgroupRot
    (G : Subgroup (UnitAddCircle ≃ₜ UnitAddCircle)) [IsInterpolatingCircleSubgroup G]
    (c : ℝ) :
    IsCircleMapLift (Homeomorph.addRight c) (circleSubgroupRot G (c : UnitAddCircle)).1 := by
  refine ⟨continuous_id.add continuous_const, fun u ↦ ?_⟩
  change ((u + c : ℝ) : UnitAddCircle) =
    (circleSubgroupRot G (c : UnitAddCircle)).1 (u : UnitAddCircle)
  rw [val_circleSubgroupRot, circleRotHomeo_apply, AddCircle.coe_add]

private lemma coe_neg_half_eq_half :
    ((-(1 / 2 : ℝ) : ℝ) : UnitAddCircle) = ((1 / 2 : ℝ) : UnitAddCircle) :=
  (UnitAddCircle.coe_eq_coe_iff_exists_int_sub (-(1 / 2 : ℝ)) (1 / 2)).mpr ⟨-1, by norm_num⟩

private lemma isCircleMapLift_circleSubgroupRot_add_neg_half
    (G : Subgroup (UnitAddCircle ≃ₜ UnitAddCircle)) [IsInterpolatingCircleSubgroup G] :
    IsCircleMapLift (Homeomorph.addRight (-(1 / 2 : ℝ)))
      (circleSubgroupRot G ((1 / 2 : ℝ) : UnitAddCircle)).1 := by
  refine ⟨continuous_id.add continuous_const, fun u ↦ ?_⟩
  change ((u + -(1 / 2 : ℝ) : ℝ) : UnitAddCircle) =
    (circleSubgroupRot G ((1 / 2 : ℝ) : UnitAddCircle)).1 (u : UnitAddCircle)
  rw [val_circleSubgroupRot, circleRotHomeo_apply, AddCircle.coe_add, coe_neg_half_eq_half]

private lemma eq_circleSubgroupRot_of_lift_eq_add {G : Subgroup (UnitAddCircle ≃ₜ UnitAddCircle)}
    [IsInterpolatingCircleSubgroup G] {g : G} {H : ℝ → ℝ} (hL : IsCircleMapLift H g.1)
    {c : ℝ} (hc : ∀ u : ℝ, H u = u + c) :
    g = circleSubgroupRot G (c : UnitAddCircle) := by
  apply Subtype.ext
  ext z
  induction z using QuotientAddGroup.induction_on with | H u =>
  rw [← hL.semiconj u, hc u, val_circleSubgroupRot, circleRotHomeo_apply, AddCircle.coe_add]

private lemma mem_circleHomeoTrivSet_of_lift_eqOn_Ioo
    {G : Subgroup (UnitAddCircle ≃ₜ UnitAddCircle)} {g : G} {H : ℝ → ℝ}
    (hL : IsCircleMapLift H g.1) {a b : ℝ} (hab : a < b)
    (hfix : ∀ u ∈ Set.Ioo a b, H u = u) :
    g ∈ circleHomeoTrivSet G := by
  rw [mem_circleHomeoTrivSet_iff]
  refine ⟨((↑) : ℝ → UnitAddCircle) '' Set.Ioo a b,
    QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo,
    ⟨(((a + b) / 2 : ℝ) : UnitAddCircle), (a + b) / 2, ⟨by linarith, by linarith⟩, rfl⟩, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  rw [← hL.semiconj u, hfix u hu]

private lemma plCircleLift_affine_on_subinterval {n : ℕ} [NeZero n] (x y : Fin n → ℝ)
    (hx : StrictMono x)
    (hx_span : x ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩ < x ⟨0, NeZero.pos n⟩ + 1)
    (k : Fin n) {u : ℝ} (hu : u ∈ Set.Icc (extCircleNodes x k.castSucc) (extCircleNodes x k.succ)) :
    plCircleLift x y u = extCircleNodes y k.castSucc +
      (extCircleNodes y k.succ - extCircleNodes y k.castSucc) *
        ((u - extCircleNodes x k.castSucc) /
          (extCircleNodes x k.succ - extCircleNodes x k.castSucc)) := by
  have hsmX := strictMono_extCircleNodes hx hx_span
  have hu_Icc : u ∈ Set.Icc (x ⟨0, NeZero.pos n⟩) (x ⟨0, NeZero.pos n⟩ + 1) :=
    ⟨by rw [← extCircleNodes_zero x]; exact (hsmX.monotone (Fin.zero_le _)).trans hu.1,
      by rw [← extCircleNodes_last x]; exact hu.2.trans (hsmX.monotone (Fin.le_last _))⟩
  rw [plCircleLift_eq_plCircleBase_of_mem_Icc y hx hx_span hu_Icc,
    plCircleBase_eq_affine_of_mem_Icc y hx hx_span k hu]

private lemma exists_f1 (G : Subgroup (UnitAddCircle ≃ₜ UnitAddCircle))
    [IsInterpolatingCircleSubgroup G] :
    ∃ f₁ : G, f₁ ∈ circleHomeoTrivSet G ∧
      ∃ F₁ : ℝ ≃ₜ ℝ, IsCircleMapLift F₁ f₁.1 ∧ StrictMono F₁ ∧
        (∀ u : ℝ, F₁ (u + 1) = F₁ u + 1) ∧
        (∀ u ∈ Set.Icc (-(1 / 10 : ℝ)) (1 / 10), F₁ u = u) ∧
        (∀ u ∈ Set.Icc (2 / 5 : ℝ) (3 / 5), F₁ u = 2 * u - 2 / 5) ∧
        (∀ u ∈ Set.Icc (2 / 5 : ℝ) (4 / 5), F₁.symm u = u / 2 + 1 / 5) := by
  let x₁ : Fin 4 → ℝ := ![-(3 / 25), 3 / 25, 19 / 50, 31 / 50]
  let y₁ : Fin 4 → ℝ := ![-(3 / 25), 3 / 25, 9 / 25, 21 / 25]
  have hx₁ : StrictMono x₁ :=
    strictMono_fin4 (by norm_num [x₁]) (by norm_num [x₁]) (by norm_num [x₁])
  have hx₁_span : x₁ ⟨4 - 1, by decide⟩ < x₁ ⟨0, by decide⟩ + 1 := by
    change x₁ 3 < x₁ 0 + 1
    norm_num [x₁]
  have hy₁ : StrictMono y₁ :=
    strictMono_fin4 (by norm_num [y₁]) (by norm_num [y₁]) (by norm_num [y₁])
  have hy₁_span : y₁ ⟨4 - 1, by decide⟩ < y₁ ⟨0, by decide⟩ + 1 := by
    change y₁ 3 < y₁ 0 + 1
    norm_num [y₁]
  have hε : (0 : ℝ) < 1 / 100 := by norm_num
  obtain ⟨φ, hφG, F₁, hL, hsm, hper, hFeq⟩ :=
    IsInterpolatingCircleSubgroup.exists_mem_eq_plCircleLift (G := G) x₁ y₁ hx₁ hx₁_span hy₁
      hy₁_span hε
  have hx0 : extCircleNodes x₁ (0 : Fin 4).castSucc = -(3 / 25 : ℝ) := by
    rw [extCircleNodes_castSucc]; norm_num [x₁]
  have hx1 : extCircleNodes x₁ (0 : Fin 4).succ = (3 / 25 : ℝ) := by
    rw [show (0 : Fin 4).succ = (1 : Fin 4).castSucc from rfl, extCircleNodes_castSucc]
    norm_num [x₁]
  have hy0 : extCircleNodes y₁ (0 : Fin 4).castSucc = -(3 / 25 : ℝ) := by
    rw [extCircleNodes_castSucc]; norm_num [y₁]
  have hy1 : extCircleNodes y₁ (0 : Fin 4).succ = (3 / 25 : ℝ) := by
    rw [show (0 : Fin 4).succ = (1 : Fin 4).castSucc from rfl, extCircleNodes_castSucc]
    norm_num [y₁]
  have hx2 : extCircleNodes x₁ (2 : Fin 4).castSucc = (19 / 50 : ℝ) := by
    rw [extCircleNodes_castSucc]; norm_num [x₁]
  have hx3 : extCircleNodes x₁ (2 : Fin 4).succ = (31 / 50 : ℝ) := by
    rw [show (2 : Fin 4).succ = (3 : Fin 4).castSucc from rfl, extCircleNodes_castSucc]
    norm_num [x₁]
  have hy2 : extCircleNodes y₁ (2 : Fin 4).castSucc = (9 / 25 : ℝ) := by
    rw [extCircleNodes_castSucc]; norm_num [y₁]
  have hy3 : extCircleNodes y₁ (2 : Fin 4).succ = (21 / 25 : ℝ) := by
    rw [show (2 : Fin 4).succ = (3 : Fin 4).castSucc from rfl, extCircleNodes_castSucc]
    norm_num [y₁]
  have hfix_lo : ∀ u ∈ Set.Icc (-(1 / 10 : ℝ)) (1 / 10), F₁ u = u := fun u hu ↦ by
    have hmem_eps : u ∈ Set.Icc (extCircleNodes x₁ (0 : Fin 4).castSucc + 1 / 100)
        (extCircleNodes x₁ (0 : Fin 4).succ - 1 / 100) := by
      rw [hx0, hx1]; constructor <;> linarith [hu.1, hu.2]
    have hmem_sub : u ∈ Set.Icc (extCircleNodes x₁ (0 : Fin 4).castSucc)
        (extCircleNodes x₁ (0 : Fin 4).succ) := by
      rw [hx0, hx1]; constructor <;> linarith [hu.1, hu.2]
    rw [hFeq 0 hmem_eps, plCircleLift_affine_on_subinterval x₁ y₁ hx₁ hx₁_span 0 hmem_sub,
      hx0, hx1, hy0, hy1]
    ring
  have hdouble : ∀ u ∈ Set.Icc (2 / 5 : ℝ) (3 / 5), F₁ u = 2 * u - 2 / 5 := fun u hu ↦ by
    have hmem_eps : u ∈ Set.Icc (extCircleNodes x₁ (2 : Fin 4).castSucc + 1 / 100)
        (extCircleNodes x₁ (2 : Fin 4).succ - 1 / 100) := by
      rw [hx2, hx3]; constructor <;> linarith [hu.1, hu.2]
    have hmem_sub : u ∈ Set.Icc (extCircleNodes x₁ (2 : Fin 4).castSucc)
        (extCircleNodes x₁ (2 : Fin 4).succ) := by
      rw [hx2, hx3]; constructor <;> linarith [hu.1, hu.2]
    rw [hFeq 2 hmem_eps, plCircleLift_affine_on_subinterval x₁ y₁ hx₁ hx₁_span 2 hmem_sub,
      hx2, hx3, hy2, hy3]
    ring
  have hsymm_half : ∀ u ∈ Set.Icc (2 / 5 : ℝ) (4 / 5), F₁.symm u = u / 2 + 1 / 5 := fun u hu ↦ by
    apply F₁.injective
    have hw : u / 2 + 1 / 5 ∈ Set.Icc (2 / 5 : ℝ) (3 / 5) :=
      ⟨by linarith [hu.1], by linarith [hu.2]⟩
    rw [F₁.apply_symm_apply, hdouble _ hw]
    ring
  refine ⟨⟨φ, hφG⟩,
    mem_circleHomeoTrivSet_of_lift_eqOn_Ioo hL (by norm_num : (-(1 / 10 : ℝ)) < 1 / 10)
      fun u hu ↦ hfix_lo u ⟨hu.1.le, hu.2.le⟩,
    F₁, hL, hsm, hper, hfix_lo, hdouble, hsymm_half⟩

private lemma exists_f2 (G : Subgroup (UnitAddCircle ≃ₜ UnitAddCircle))
    [IsInterpolatingCircleSubgroup G] :
    ∃ f₂ : G, f₂ ∈ circleHomeoTrivSet G ∧
      ∃ F₂ : ℝ ≃ₜ ℝ, IsCircleMapLift F₂ f₂.1 ∧ StrictMono F₂ ∧
        (∀ u : ℝ, F₂ (u + 1) = F₂ u + 1) ∧
        (∀ u ∈ Set.Icc (3 / 250 : ℝ) (61 / 125), F₂ u = 2 * u) ∧
        (∀ u ∈ Set.Icc (3 / 125 : ℝ) (122 / 125), F₂.symm u = u / 2) ∧
        (∀ u ∈ Set.Icc (0 : ℝ) (1 / 50), F₂ u ∈ Set.Icc (-(2 / 25 : ℝ)) (2 / 25)) ∧
        (∀ u ∈ Set.Icc (12 / 25 : ℝ) 1, F₂ u ∈ Set.Icc (23 / 25 : ℝ) (27 / 25)) := by
  let x₂ : Fin 4 → ℝ := ![1 / 100, 49 / 100, 197 / 200, 199 / 200]
  let y₂ : Fin 4 → ℝ := ![1 / 50, 49 / 50, 197 / 200, 199 / 200]
  have hx₂ : StrictMono x₂ :=
    strictMono_fin4 (by norm_num [x₂]) (by norm_num [x₂]) (by norm_num [x₂])
  have hx₂_span : x₂ ⟨4 - 1, by decide⟩ < x₂ ⟨0, by decide⟩ + 1 := by
    change x₂ 3 < x₂ 0 + 1
    norm_num [x₂]
  have hy₂ : StrictMono y₂ :=
    strictMono_fin4 (by norm_num [y₂]) (by norm_num [y₂]) (by norm_num [y₂])
  have hy₂_span : y₂ ⟨4 - 1, by decide⟩ < y₂ ⟨0, by decide⟩ + 1 := by
    change y₂ 3 < y₂ 0 + 1
    norm_num [y₂]
  have hε : (0 : ℝ) < 1 / 500 := by norm_num
  obtain ⟨φ, hφG, F₂, hL, hsm, hper, hFeq⟩ :=
    IsInterpolatingCircleSubgroup.exists_mem_eq_plCircleLift (G := G) x₂ y₂ hx₂ hx₂_span hy₂
      hy₂_span hε
  have hx0 : extCircleNodes x₂ (0 : Fin 4).castSucc = (1 / 100 : ℝ) := by
    rw [extCircleNodes_castSucc]; norm_num [x₂]
  have hx1 : extCircleNodes x₂ (0 : Fin 4).succ = (49 / 100 : ℝ) := by
    rw [show (0 : Fin 4).succ = (1 : Fin 4).castSucc from rfl, extCircleNodes_castSucc]
    norm_num [x₂]
  have hy0 : extCircleNodes y₂ (0 : Fin 4).castSucc = (1 / 50 : ℝ) := by
    rw [extCircleNodes_castSucc]; norm_num [y₂]
  have hy1 : extCircleNodes y₂ (0 : Fin 4).succ = (49 / 50 : ℝ) := by
    rw [show (0 : Fin 4).succ = (1 : Fin 4).castSucc from rfl, extCircleNodes_castSucc]
    norm_num [y₂]
  have hx2 : extCircleNodes x₂ (2 : Fin 4).castSucc = (197 / 200 : ℝ) := by
    rw [extCircleNodes_castSucc]; norm_num [x₂]
  have hx3 : extCircleNodes x₂ (2 : Fin 4).succ = (199 / 200 : ℝ) := by
    rw [show (2 : Fin 4).succ = (3 : Fin 4).castSucc from rfl, extCircleNodes_castSucc]
    norm_num [x₂]
  have hy2 : extCircleNodes y₂ (2 : Fin 4).castSucc = (197 / 200 : ℝ) := by
    rw [extCircleNodes_castSucc]; norm_num [y₂]
  have hy3 : extCircleNodes y₂ (2 : Fin 4).succ = (199 / 200 : ℝ) := by
    rw [show (2 : Fin 4).succ = (3 : Fin 4).castSucc from rfl, extCircleNodes_castSucc]
    norm_num [y₂]
  have hdouble : ∀ u ∈ Set.Icc (3 / 250 : ℝ) (61 / 125), F₂ u = 2 * u := fun u hu ↦ by
    have hmem_eps : u ∈ Set.Icc (extCircleNodes x₂ (0 : Fin 4).castSucc + 1 / 500)
        (extCircleNodes x₂ (0 : Fin 4).succ - 1 / 500) := by
      rw [hx0, hx1]; constructor <;> linarith [hu.1, hu.2]
    have hmem_sub : u ∈ Set.Icc (extCircleNodes x₂ (0 : Fin 4).castSucc)
        (extCircleNodes x₂ (0 : Fin 4).succ) := by
      rw [hx0, hx1]; constructor <;> linarith [hu.1, hu.2]
    rw [hFeq 0 hmem_eps, plCircleLift_affine_on_subinterval x₂ y₂ hx₂ hx₂_span 0 hmem_sub,
      hx0, hx1, hy0, hy1]
    ring
  have hfix : ∀ u ∈ Set.Icc (987 / 1000 : ℝ) (993 / 1000), F₂ u = u := fun u hu ↦ by
    have hmem_eps : u ∈ Set.Icc (extCircleNodes x₂ (2 : Fin 4).castSucc + 1 / 500)
        (extCircleNodes x₂ (2 : Fin 4).succ - 1 / 500) := by
      rw [hx2, hx3]; constructor <;> linarith [hu.1, hu.2]
    have hmem_sub : u ∈ Set.Icc (extCircleNodes x₂ (2 : Fin 4).castSucc)
        (extCircleNodes x₂ (2 : Fin 4).succ) := by
      rw [hx2, hx3]; constructor <;> linarith [hu.1, hu.2]
    rw [hFeq 2 hmem_eps, plCircleLift_affine_on_subinterval x₂ y₂ hx₂ hx₂_span 2 hmem_sub,
      hx2, hx3, hy2, hy3]
    ring
  have hsymm_half : ∀ u ∈ Set.Icc (3 / 125 : ℝ) (122 / 125), F₂.symm u = u / 2 := fun u hu ↦ by
    apply F₂.injective
    have hw : u / 2 ∈ Set.Icc (3 / 250 : ℝ) (61 / 125) := ⟨by linarith [hu.1], by linarith [hu.2]⟩
    rw [F₂.apply_symm_apply, hdouble _ hw]
    ring
  have hF₂_neg : F₂ (-(3 / 250 : ℝ)) = -(3 / 250 : ℝ) := by
    have h988 : F₂ (247 / 250 : ℝ) = 247 / 250 :=
      hfix (247 / 250) ⟨by norm_num, by norm_num⟩
    have hstep := lift_sub_one hper (247 / 250)
    rw [show (247 / 250 : ℝ) - 1 = -(3 / 250 : ℝ) by norm_num, h988] at hstep
    linarith
  have hF₂_lo : ∀ u ∈ Set.Icc (0 : ℝ) (1 / 50), F₂ u ∈ Set.Icc (-(2 / 25 : ℝ)) (2 / 25) := by
    intro u hu
    have h1 : F₂ (-(3 / 250 : ℝ)) ≤ F₂ u := hsm.monotone (by linarith [hu.1])
    have h2 : F₂ u ≤ F₂ (1 / 50) := hsm.monotone hu.2
    have hF₂_50 : F₂ (1 / 50 : ℝ) = 1 / 25 := by
      rw [hdouble (1 / 50) ⟨by norm_num, by norm_num⟩]; norm_num
    rw [hF₂_neg] at h1
    rw [hF₂_50] at h2
    exact ⟨by linarith, by linarith⟩
  have hF₂_hi : ∀ u ∈ Set.Icc (12 / 25 : ℝ) 1, F₂ u ∈ Set.Icc (23 / 25 : ℝ) (27 / 25) := by
    intro u hu
    have h1 : F₂ (12 / 25) ≤ F₂ u := hsm.monotone hu.1
    have h2 : F₂ u ≤ F₂ (1 / 50 + 1) := hsm.monotone (by linarith [hu.2])
    have hF₂_48 : F₂ (12 / 25 : ℝ) = 24 / 25 := by
      rw [hdouble (12 / 25) ⟨by norm_num, by norm_num⟩]; norm_num
    have hF₂_50 : F₂ (1 / 50 + 1 : ℝ) = 26 / 25 := by
      rw [hper, hdouble (1 / 50) ⟨by norm_num, by norm_num⟩]; norm_num
    rw [hF₂_48] at h1
    rw [hF₂_50] at h2
    exact ⟨by linarith, by linarith⟩
  refine ⟨⟨φ, hφG⟩, mem_circleHomeoTrivSet_of_lift_eqOn_Ioo hL
      (by norm_num : (987 / 1000 : ℝ) < 993 / 1000) fun u hu ↦ hfix u ⟨hu.1.le, hu.2.le⟩,
    F₂, hL, hsm, hper, hdouble, hsymm_half, hF₂_lo, hF₂_hi⟩

private lemma h1_lift_props {F₁ H₁ : ℝ ≃ₜ ℝ} (hsm₁ : StrictMono F₁)
    (hper₁ : ∀ u : ℝ, F₁ (u + 1) = F₁ u + 1)
    (hfix_lo : ∀ u ∈ Set.Icc (-(1 / 10 : ℝ)) (1 / 10), F₁ u = u)
    (hdouble : ∀ u ∈ Set.Icc (2 / 5 : ℝ) (3 / 5), F₁ u = 2 * u - 2 / 5)
    (hsymm_half : ∀ u ∈ Set.Icc (2 / 5 : ℝ) (4 / 5), F₁.symm u = u / 2 + 1 / 5)
    {β : ℝ} (hβ : β ∈ Set.Ioo 0 (1 / 1000 : ℝ))
    (hH₁_apply : ∀ u : ℝ, H₁ u = F₁ (F₁.symm u + 2 * β) - 2 * β) :
    StrictMono H₁ ∧ (∀ u : ℝ, H₁ (u + 1) = H₁ u + 1) ∧
      (∀ u ∈ Set.Icc (41 / 100 : ℝ) (79 / 100), H₁ u = u + 2 * β) ∧
      (∀ u ∈ Set.Icc (-(9 / 100 : ℝ)) (9 / 100), H₁ u = u) := by
  have hsm_H₁ : StrictMono H₁ := by
    intro a b hab
    rw [hH₁_apply, hH₁_apply]
    have hab1 : F₁.symm a < F₁.symm b := strictMono_symm_real hsm₁ hab
    have hab2 : F₁ (F₁.symm a + 2 * β) < F₁ (F₁.symm b + 2 * β) := hsm₁ (by linarith)
    linarith
  have hper_H₁ : ∀ u : ℝ, H₁ (u + 1) = H₁ u + 1 := fun u ↦ by
    rw [hH₁_apply, hH₁_apply, lift_symm_add_one hper₁,
      show F₁.symm u + 1 + 2 * β = (F₁.symm u + 2 * β) + 1 by ring, hper₁]
    ring
  have hshift : ∀ u ∈ Set.Icc (41 / 100 : ℝ) (79 / 100), H₁ u = u + 2 * β := fun u hu ↦ by
    have hu1 : u ∈ Set.Icc (2 / 5 : ℝ) (4 / 5) := ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hu2 : F₁.symm u + 2 * β ∈ Set.Icc (2 / 5 : ℝ) (3 / 5) := by
      rw [hsymm_half u hu1]
      exact ⟨by linarith [hu.1, hβ.1], by linarith [hu.2, hβ.2]⟩
    rw [hH₁_apply, hdouble _ hu2, hsymm_half u hu1]
    ring
  have hfix1 : ∀ u ∈ Set.Icc (-(9 / 100 : ℝ)) (9 / 100), H₁ u = u := fun u hu ↦ by
    have hu1 : u ∈ Set.Icc (-(1 / 10 : ℝ)) (1 / 10) := ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hsymm_u : F₁.symm u = u := F₁.injective (by rw [F₁.apply_symm_apply, hfix_lo u hu1])
    have hu2 : u + 2 * β ∈ Set.Icc (-(1 / 10 : ℝ)) (1 / 10) :=
      ⟨by linarith [hu.1, hβ.1], by linarith [hu.2, hβ.2]⟩
    rw [hH₁_apply, hsymm_u, hfix_lo _ hu2]
    ring
  exact ⟨hsm_H₁, hper_H₁, hshift, hfix1⟩

private lemma h2_h3_lift_props {H₁ H₂ H₃ : ℝ ≃ₜ ℝ} (hsm₁ : StrictMono H₁)
    (hper₁ : ∀ u : ℝ, H₁ (u + 1) = H₁ u + 1)
    {β : ℝ} (hshift : ∀ u ∈ Set.Icc (41 / 100 : ℝ) (79 / 100), H₁ u = u + 2 * β)
    (hfix_lo : ∀ u ∈ Set.Icc (-(9 / 100 : ℝ)) (9 / 100), H₁ u = u)
    (hβ : β ∈ Set.Ioo 0 (1 / 1000 : ℝ))
    (hH₂_apply : ∀ u : ℝ, H₂ u = H₁.symm (H₁ u + 1 / 2) - 1 / 2)
    (hH₃_apply : ∀ u : ℝ, H₃ u = H₂ u + 2 * β) :
    StrictMono H₃ ∧ (∀ u : ℝ, H₃ (u + 1) = H₃ u + 1) ∧
      (∀ u ∈ Set.Icc (-(2 / 25 : ℝ)) (2 / 25), H₃ u = u) ∧
      (∀ u ∈ Set.Icc (23 / 25 : ℝ) (27 / 25), H₃ u = u) ∧
      (∀ u : ℝ, H₃ (H₃ u - 2 * β - 1 / 2) + 2 * β + 1 / 2 = u + 4 * β) := by
  have hper_H₂ : ∀ u : ℝ, H₂ (u + 1) = H₂ u + 1 := fun u ↦ by
    rw [hH₂_apply, hH₂_apply, hper₁,
      show H₁ u + 1 + 1 / 2 = (H₁ u + 1 / 2) + 1 by ring, lift_symm_add_one hper₁]
    ring
  have hH₂_invol : ∀ u : ℝ, H₂ (H₂ u + 1 / 2) - 1 / 2 = u := fun u ↦ by
    rw [hH₂_apply, hH₂_apply, sub_add_cancel, H₁.apply_symm_apply,
      show H₁ u + 1 / 2 + 1 / 2 = H₁ u + 1 by ring, lift_symm_add_one hper₁,
      H₁.symm_apply_apply]
    ring
  have hsm_H₃ : StrictMono H₃ := by
    intro a b hab
    rw [hH₃_apply, hH₃_apply, hH₂_apply, hH₂_apply]
    have hab1 : H₁ a + 1 / 2 < H₁ b + 1 / 2 := by linarith [hsm₁ hab]
    have hab2 : H₁.symm (H₁ a + 1 / 2) < H₁.symm (H₁ b + 1 / 2) :=
      strictMono_symm_real hsm₁ hab1
    linarith
  have hper_H₃ : ∀ u : ℝ, H₃ (u + 1) = H₃ u + 1 := fun u ↦ by
    rw [hH₃_apply, hH₃_apply, hper_H₂]; ring
  have hH₃_fix_lo : ∀ u ∈ Set.Icc (-(2 / 25 : ℝ)) (2 / 25), H₃ u = u := fun u hu ↦ by
    have hu1 : u ∈ Set.Icc (-(9 / 100 : ℝ)) (9 / 100) := ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hu2 : u + 1 / 2 - 2 * β ∈ Set.Icc (41 / 100 : ℝ) (79 / 100) :=
      ⟨by linarith [hu.1, hβ.2], by linarith [hu.2, hβ.1]⟩
    have hsymm_eq : H₁.symm (u + 1 / 2) = u + 1 / 2 - 2 * β := by
      apply H₁.injective
      rw [H₁.apply_symm_apply, hshift _ hu2]
      ring
    rw [hH₃_apply, hH₂_apply, hfix_lo u hu1, hsymm_eq]
    ring
  have hH₃_fix_hi : ∀ u ∈ Set.Icc (23 / 25 : ℝ) (27 / 25), H₃ u = u := fun u hu ↦ by
    have hsub : u - 1 ∈ Set.Icc (-(2 / 25 : ℝ)) (2 / 25) :=
      ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hstep := hper_H₃ (u - 1)
    rw [sub_add_cancel, hH₃_fix_lo (u - 1) hsub] at hstep
    linarith
  have hH₃_eq : ∀ u : ℝ, H₃ (H₃ u - 2 * β - 1 / 2) + 2 * β + 1 / 2 = u + 4 * β := fun u ↦ by
    rw [hH₃_apply, hH₃_apply, show H₂ u + 2 * β - 2 * β - 1 / 2 = (H₂ u + 1 / 2) - 1 by ring,
      lift_sub_one hper_H₂]
    linarith [hH₂_invol u]
  exact ⟨hsm_H₃, hper_H₃, hH₃_fix_lo, hH₃_fix_hi, hH₃_eq⟩

private lemma h4_h5_lift_props {F₂ H₃ H₄ H₅ : ℝ ≃ₜ ℝ}
    (hper_F₂ : ∀ u : ℝ, F₂ (u + 1) = F₂ u + 1)
    (hdouble_F₂ : ∀ u ∈ Set.Icc (3 / 250 : ℝ) (61 / 125), F₂ u = 2 * u)
    (hsymm_F₂ : ∀ u ∈ Set.Icc (3 / 125 : ℝ) (122 / 125), F₂.symm u = u / 2)
    (hF₂_lo : ∀ u ∈ Set.Icc (0 : ℝ) (1 / 50), F₂ u ∈ Set.Icc (-(2 / 25 : ℝ)) (2 / 25))
    (hF₂_hi : ∀ u ∈ Set.Icc (12 / 25 : ℝ) 1, F₂ u ∈ Set.Icc (23 / 25 : ℝ) (27 / 25))
    (hsm_H₃ : StrictMono H₃) (hper_H₃ : ∀ u : ℝ, H₃ (u + 1) = H₃ u + 1)
    (hH₃_fix_lo : ∀ u ∈ Set.Icc (-(2 / 25 : ℝ)) (2 / 25), H₃ u = u)
    (hH₃_fix_hi : ∀ u ∈ Set.Icc (23 / 25 : ℝ) (27 / 25), H₃ u = u)
    {β : ℝ} (hH₃_eq : ∀ u : ℝ, H₃ (H₃ u - 2 * β - 1 / 2) + 2 * β + 1 / 2 = u + 4 * β)
    (hH₄_apply : ∀ u : ℝ, H₄ u = F₂.symm (H₃ (F₂ u)))
    (hH₅_apply : ∀ u : ℝ, H₅ u = H₄ (H₄ u + 1 / 2) - 1 / 2) :
    ∀ u : ℝ, H₅ (H₅ u - β - 1 / 4) + β + 1 / 4 = u + 2 * β := by
  have hper_H₄ : ∀ u : ℝ, H₄ (u + 1) = H₄ u + 1 := fun u ↦ by
    rw [hH₄_apply, hH₄_apply, hper_F₂, hper_H₃, lift_symm_add_one hper_F₂]
  have hH₄_lo : ∀ u ∈ Set.Icc (0 : ℝ) (1 / 2), H₄ u = H₃ (2 * u) / 2 := fun u hu ↦ by
    rcases le_or_gt u (1 / 50) with hu1 | hu1
    · have hF₂u := hF₂_lo u ⟨hu.1, hu1⟩
      have h2u : 2 * u ∈ Set.Icc (-(2 / 25 : ℝ)) (2 / 25) := ⟨by linarith [hu.1], by linarith⟩
      rw [hH₄_apply, hH₃_fix_lo _ hF₂u, F₂.symm_apply_apply, hH₃_fix_lo _ h2u]
      ring
    · rcases le_or_gt u (12 / 25) with hu2 | hu2
      · have hsub : u ∈ Set.Icc (3 / 250 : ℝ) (61 / 125) := ⟨by linarith, by linarith⟩
        have hF₂u : F₂ u = 2 * u := hdouble_F₂ u hsub
        have h3_eq : H₃ (3 / 125 : ℝ) = 3 / 125 :=
          hH₃_fix_lo (3 / 125) ⟨by norm_num, by norm_num⟩
        have h122_eq : H₃ (122 / 125 : ℝ) = 122 / 125 :=
          hH₃_fix_hi (122 / 125) ⟨by norm_num, by norm_num⟩
        have hH₃_mem : H₃ (2 * u) ∈ Set.Icc (3 / 125 : ℝ) (122 / 125) := by
          constructor
          · rw [← h3_eq]; exact hsm_H₃.monotone (by linarith)
          · rw [← h122_eq]; exact hsm_H₃.monotone (by linarith)
        rw [hH₄_apply, hF₂u, hsymm_F₂ _ hH₃_mem]
      · have hF₂u := hF₂_hi u ⟨hu2.le, by linarith [hu.2]⟩
        have h2u : 2 * u ∈ Set.Icc (23 / 25 : ℝ) (27 / 25) := ⟨by linarith, by linarith [hu.2]⟩
        rw [hH₄_apply, hH₃_fix_hi _ hF₂u, F₂.symm_apply_apply, hH₃_fix_hi _ h2u]
        ring
  have hH₄_hi : ∀ u ∈ Set.Icc (1 / 2 : ℝ) 1, H₄ u = u := fun u hu ↦ by
    have hF₂u := hF₂_hi u ⟨by linarith [hu.1], hu.2⟩
    rw [hH₄_apply, hH₃_fix_hi _ hF₂u, F₂.symm_apply_apply]
  have hper_H₅ : ∀ u : ℝ, H₅ (u + 1) = H₅ u + 1 := fun u ↦ by
    rw [hH₅_apply, hH₅_apply, hper_H₄,
      show H₄ u + 1 + 1 / 2 = (H₄ u + 1 / 2) + 1 by ring, hper_H₄]
    ring
  have hH₅_Icc : ∀ u ∈ Set.Icc (0 : ℝ) 1, H₅ u = H₃ (2 * u) / 2 := fun u hu ↦ by
    rcases le_or_gt u (1 / 2) with hu_half | hu_half
    · have h4u : H₄ u = H₃ (2 * u) / 2 := hH₄_lo u ⟨hu.1, hu_half⟩
      have h0_eq : H₃ 0 = 0 := hH₃_fix_lo 0 ⟨by norm_num, by norm_num⟩
      have h1_eq : H₃ 1 = 1 := hH₃_fix_hi 1 ⟨by norm_num, by norm_num⟩
      have hH₃_mem : H₃ (2 * u) ∈ Set.Icc (0 : ℝ) 1 := by
        constructor
        · rw [← h0_eq]; exact hsm_H₃.monotone (by linarith [hu.1])
        · rw [← h1_eq]; exact hsm_H₃.monotone (by linarith)
      have hmid_mem : H₄ u + 1 / 2 ∈ Set.Icc (1 / 2 : ℝ) 1 := by
        rw [h4u]; exact ⟨by linarith [hH₃_mem.1], by linarith [hH₃_mem.2]⟩
      rw [hH₅_apply, hH₄_hi _ hmid_mem, h4u]
      ring
    · have h4u : H₄ u = u := hH₄_hi u ⟨hu_half.le, hu.2⟩
      have hsub : u - 1 / 2 ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨by linarith, by linarith [hu.2]⟩
      have hstep := hper_H₄ (u - 1 / 2)
      rw [show u - 1 / 2 + 1 = u + 1 / 2 by ring, hH₄_lo (u - 1 / 2) hsub] at hstep
      have h3_step := lift_sub_one hper_H₃ (2 * u)
      rw [show 2 * u - 1 = 2 * (u - 1 / 2) by ring] at h3_step
      rw [hH₅_apply, h4u, hstep, h3_step]
      ring
  have hH₅_all : ∀ u : ℝ, H₅ u = H₃ (2 * u) / 2 := fun u ↦ by
    let v : ℝ := Int.fract u
    let m : ℤ := ⌊u⌋
    have hv : v ∈ Set.Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg u, (Int.fract_lt_one u).le⟩
    have huv : u = v + m := (Int.fract_add_floor u).symm
    have hm2 : H₃ (2 * (v + m)) = H₃ (2 * v) + (2 * m : ℤ) := by
      rw [show 2 * (v + m) = 2 * v + (2 * m : ℤ) by push_cast; ring]
      exact lift_add_int hper_H₃ (2 * v) (2 * m)
    rw [huv, lift_add_int hper_H₅ v m, hH₅_Icc v hv, hm2]
    push_cast
    ring
  intro u
  rw [hH₅_all, hH₅_all, show 2 * (H₃ (2 * u) / 2 - β - 1 / 4) = H₃ (2 * u) - 2 * β - 1 / 2 by ring]
  linarith [hH₃_eq (2 * u)]

private lemma lemma2_lift_word (G : Subgroup (UnitAddCircle ≃ₜ UnitAddCircle))
    [IsInterpolatingCircleSubgroup G] :
    ∃ (ws : List (ℤ × G)),
      alternatingWordExpSum ws = 8 ∧
      (∀ p ∈ ws, p.2 ∈ circleHomeoTrivSet G ∪ circleHomeoRotSet G) ∧
      ∀ β : ℝ, β ∈ Set.Ioo 0 (1 / 1000 : ℝ) →
        alternatingWordProd (circleSubgroupRot G (β : UnitAddCircle)) ws =
          circleSubgroupRot G (β : UnitAddCircle) ^ (2 : ℤ) := by
  obtain ⟨f₁, hf₁_triv, F₁, hL₁, hsm₁, hper₁, hfix_lo, hdouble₁, hsymm₁⟩ := exists_f1 G
  obtain ⟨f₂, hf₂_triv, F₂, hL₂, _, hper₂, hdouble₂, hsymm₂, hF₂_lo, hF₂_hi⟩ := exists_f2 G
  let rHalf : G := circleSubgroupRot G ((1 / 2 : ℝ) : UnitAddCircle)
  let rQtr : G := circleSubgroupRot G ((1 / 4 : ℝ) : UnitAddCircle)
  let rNegQtr : G := circleSubgroupRot G ((-(1 / 4 : ℝ) : ℝ) : UnitAddCircle)
  let ws₁ : List (ℤ × G) := [(-2, f₁), (2, f₁⁻¹)]
  let ws₂ : List (ℤ × G) := [(0, rHalf)] ++ alternatingWordInv ws₁ ++ [(0, rHalf)] ++ ws₁
  let ws₃ : List (ℤ × G) := [(2, 1)] ++ ws₂
  let ws₄ : List (ℤ × G) := [(0, f₂⁻¹)] ++ ws₃ ++ [(0, f₂)]
  let ws₅ : List (ℤ × G) := [(0, rHalf)] ++ ws₄ ++ [(0, rHalf)] ++ ws₄
  let ws : List (ℤ × G) := [(1, rQtr)] ++ ws₅ ++ [(-1, rNegQtr)] ++ ws₅
  have hS_one : (1 : G) ∈ circleHomeoTrivSet G ∪ circleHomeoRotSet G :=
    Or.inl (one_mem_circleHomeoTrivSet G)
  have hS_inv : ∀ g ∈ circleHomeoTrivSet G ∪ circleHomeoRotSet G,
      g⁻¹ ∈ circleHomeoTrivSet G ∪ circleHomeoRotSet G := by
    rintro g (hg | hg)
    · exact Or.inl (inv_mem_circleHomeoTrivSet hg)
    · exact Or.inr (inv_mem_circleHomeoRotSet hg)
  have hws₁_mem : ∀ p ∈ ws₁, p.2 ∈ circleHomeoTrivSet G ∪ circleHomeoRotSet G := by
    intro p hp
    simp only [ws₁, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact Or.inl hf₁_triv
    · exact Or.inl (inv_mem_circleHomeoTrivSet hf₁_triv)
  have hws₂_mem : ∀ p ∈ ws₂, p.2 ∈ circleHomeoTrivSet G ∪ circleHomeoRotSet G := by
    intro p hp
    simp only [ws₂, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with ((rfl | hinv) | rfl) | h1
    · exact Or.inr (circleSubgroupRot_mem_circleHomeoRotSet G _)
    · exact mem_snd_alternatingWordInv hS_one hS_inv hws₁_mem p hinv
    · exact Or.inr (circleSubgroupRot_mem_circleHomeoRotSet G _)
    · exact hws₁_mem p h1
  have hws₃_mem : ∀ p ∈ ws₃, p.2 ∈ circleHomeoTrivSet G ∪ circleHomeoRotSet G := by
    intro p hp
    simp only [ws₃, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | h2
    · exact hS_one
    · exact hws₂_mem p h2
  have hws₄_mem : ∀ p ∈ ws₄, p.2 ∈ circleHomeoTrivSet G ∪ circleHomeoRotSet G := by
    intro p hp
    simp only [ws₄, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with (rfl | h3) | rfl
    · exact Or.inl (inv_mem_circleHomeoTrivSet hf₂_triv)
    · exact hws₃_mem p h3
    · exact Or.inl hf₂_triv
  have hws₅_mem : ∀ p ∈ ws₅, p.2 ∈ circleHomeoTrivSet G ∪ circleHomeoRotSet G := by
    intro p hp
    simp only [ws₅, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with ((rfl | h4) | rfl) | h4
    · exact Or.inr (circleSubgroupRot_mem_circleHomeoRotSet G _)
    · exact hws₄_mem p h4
    · exact Or.inr (circleSubgroupRot_mem_circleHomeoRotSet G _)
    · exact hws₄_mem p h4
  have hws_mem : ∀ p ∈ ws, p.2 ∈ circleHomeoTrivSet G ∪ circleHomeoRotSet G := by
    intro p hp
    simp only [ws, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with ((rfl | h5) | rfl) | h5
    · exact Or.inr (circleSubgroupRot_mem_circleHomeoRotSet G _)
    · exact hws₅_mem p h5
    · exact Or.inr (circleSubgroupRot_mem_circleHomeoRotSet G _)
    · exact hws₅_mem p h5
  have hws_sum : alternatingWordExpSum ws = 8 := by
    simp only [ws, ws₅, ws₄, ws₃, ws₂, ws₁, alternatingWordExpSum_append,
      alternatingWordExpSum_alternatingWordInv, alternatingWordExpSum_cons,
      alternatingWordExpSum_nil]
    norm_num
  refine ⟨ws, hws_sum, hws_mem, fun β hβ ↦ ?_⟩
  let x : G := circleSubgroupRot G (β : UnitAddCircle)
  have hx2 : x ^ (2 : ℤ) = circleSubgroupRot G ((2 * β : ℝ) : UnitAddCircle) := by
    rw [← circleSubgroupRot_zsmul]
    congr 1
    rw [← AddCircle.coe_zsmul, zsmul_eq_mul]
    norm_num
  have hx_neg2 : x ^ (-2 : ℤ) = circleSubgroupRot G ((-(2 * β) : ℝ) : UnitAddCircle) := by
    rw [zpow_neg, hx2, ← circleSubgroupRot_neg, AddCircle.coe_neg]
  have hx_qtr : x ^ (1 : ℤ) * rQtr = circleSubgroupRot G ((β + 1 / 4 : ℝ) : UnitAddCircle) := by
    rw [zpow_one, AddCircle.coe_add, circleSubgroupRot_add]
  have hx_neg_qtr :
      x ^ (-1 : ℤ) * rNegQtr = circleSubgroupRot G ((-β - 1 / 4 : ℝ) : UnitAddCircle) := by
    have hβ_neg : ((-β : ℝ) : UnitAddCircle) = -(β : UnitAddCircle) := by rw [AddCircle.coe_neg]
    rw [show (-β - 1 / 4 : ℝ) = -β + -(1 / 4) by ring, AddCircle.coe_add, hβ_neg,
      circleSubgroupRot_add, circleSubgroupRot_neg, zpow_neg_one]
  let g₁ : G := alternatingWordProd x ws₁
  let g₂ : G := alternatingWordProd x ws₂
  let g₃ : G := alternatingWordProd x ws₃
  let g₄ : G := alternatingWordProd x ws₄
  let g₅ : G := alternatingWordProd x ws₅
  have hg₁_eq : g₁ = x ^ (-2 : ℤ) * f₁ * x ^ (2 : ℤ) * f₁⁻¹ := by
    simp [g₁, ws₁, mul_assoc]
  have hg₂_eq : g₂ = rHalf * g₁⁻¹ * rHalf * g₁ := by
    simp [g₂, g₁, ws₂, mul_assoc]
  have hg₃_eq : g₃ = x ^ (2 : ℤ) * g₂ := by
    simp [g₃, g₂, ws₃]
  have hg₄_eq : g₄ = f₂⁻¹ * g₃ * f₂ := by
    simp [g₄, g₃, ws₄, mul_assoc]
  have hg₅_eq : g₅ = rHalf * g₄ * rHalf * g₄ := by
    simp [g₅, g₄, ws₅, mul_assoc]
  have hprod_eq : alternatingWordProd x ws =
      circleSubgroupRot G ((β + 1 / 4 : ℝ) : UnitAddCircle) * g₅ *
        circleSubgroupRot G ((-β - 1 / 4 : ℝ) : UnitAddCircle) * g₅ := by
    have hw : alternatingWordProd x ws =
        (x ^ (1 : ℤ) * rQtr) * g₅ * (x ^ (-1 : ℤ) * rNegQtr) * g₅ := by
      simp [g₅, ws, mul_assoc]
    rw [hw, hx_qtr, hx_neg_qtr]
  obtain ⟨H₁, hLH₁, hH₁_apply⟩ : ∃ H₁ : ℝ ≃ₜ ℝ, IsCircleMapLift H₁ g₁.1 ∧
      ∀ u : ℝ, H₁ u = F₁ (F₁.symm u + 2 * β) - 2 * β := by
    refine ⟨((F₁.symm.trans (Homeomorph.addRight (2 * β))).trans F₁).trans
      (Homeomorph.addRight (-(2 * β))), ?_, fun u ↦ by
        change F₁ (F₁.symm u + 2 * β) + -(2 * β) = F₁ (F₁.symm u + 2 * β) - 2 * β
        ring⟩
    rw [hg₁_eq, hx_neg2, hx2, mul_assoc, mul_assoc]
    have hsub1 := isCircleMapLift_subgroup_trans (isCircleMapLift_circleSubgroupRot G (2 * β))
      (isCircleMapLift_subgroup_inv hL₁)
    have hsub2 := isCircleMapLift_subgroup_trans hL₁ hsub1
    exact isCircleMapLift_subgroup_trans (isCircleMapLift_circleSubgroupRot G (-(2 * β))) hsub2
  obtain ⟨hsm_H₁, hper_H₁, hshift_H₁, hfix_H₁⟩ :=
    h1_lift_props hsm₁ hper₁ hfix_lo hdouble₁ hsymm₁ hβ hH₁_apply
  obtain ⟨H₂, hLH₂, hH₂_apply⟩ : ∃ H₂ : ℝ ≃ₜ ℝ, IsCircleMapLift H₂ g₂.1 ∧
      ∀ u : ℝ, H₂ u = H₁.symm (H₁ u + 1 / 2) - 1 / 2 := by
    refine ⟨((H₁.trans (Homeomorph.addRight (1 / 2))).trans H₁.symm).trans
      (Homeomorph.addRight (-(1 / 2))), ?_, fun u ↦ by
        change H₁.symm (H₁ u + 1 / 2) + -(1 / 2) = H₁.symm (H₁ u + 1 / 2) - 1 / 2
        ring⟩
    rw [hg₂_eq, mul_assoc, mul_assoc]
    have hsub1 := isCircleMapLift_subgroup_trans (isCircleMapLift_circleSubgroupRot G (1 / 2)) hLH₁
    have hsub2 := isCircleMapLift_subgroup_trans (isCircleMapLift_subgroup_inv hLH₁) hsub1
    exact isCircleMapLift_subgroup_trans (isCircleMapLift_circleSubgroupRot_add_neg_half G) hsub2
  obtain ⟨H₃, hLH₃, hH₃_apply⟩ : ∃ H₃ : ℝ ≃ₜ ℝ, IsCircleMapLift H₃ g₃.1 ∧
      ∀ u : ℝ, H₃ u = H₂ u + 2 * β := by
    refine ⟨H₂.trans (Homeomorph.addRight (2 * β)), ?_, fun u ↦ rfl⟩
    rw [hg₃_eq, hx2]
    exact isCircleMapLift_subgroup_trans (isCircleMapLift_circleSubgroupRot G (2 * β)) hLH₂
  obtain ⟨hsm_H₃, hper_H₃, hH₃_lo, hH₃_hi, hH₃_eq⟩ :=
    h2_h3_lift_props hsm_H₁ hper_H₁ hshift_H₁ hfix_H₁ hβ hH₂_apply hH₃_apply
  obtain ⟨H₄, hLH₄, hH₄_apply⟩ : ∃ H₄ : ℝ ≃ₜ ℝ, IsCircleMapLift H₄ g₄.1 ∧
      ∀ u : ℝ, H₄ u = F₂.symm (H₃ (F₂ u)) := by
    refine ⟨(F₂.trans H₃).trans F₂.symm, ?_, fun u ↦ rfl⟩
    rw [hg₄_eq, mul_assoc]
    exact isCircleMapLift_subgroup_trans (isCircleMapLift_subgroup_inv hL₂)
      (isCircleMapLift_subgroup_trans hLH₃ hL₂)
  obtain ⟨H₅, hLH₅, hH₅_apply⟩ : ∃ H₅ : ℝ ≃ₜ ℝ, IsCircleMapLift H₅ g₅.1 ∧
      ∀ u : ℝ, H₅ u = H₄ (H₄ u + 1 / 2) - 1 / 2 := by
    refine ⟨((H₄.trans (Homeomorph.addRight (1 / 2))).trans H₄).trans
      (Homeomorph.addRight (-(1 / 2))), ?_, fun u ↦ by
        change H₄ (H₄ u + 1 / 2) + -(1 / 2) = H₄ (H₄ u + 1 / 2) - 1 / 2
        ring⟩
    rw [hg₅_eq, mul_assoc, mul_assoc]
    have hsub1 := isCircleMapLift_subgroup_trans (isCircleMapLift_circleSubgroupRot G (1 / 2)) hLH₄
    have hsub2 := isCircleMapLift_subgroup_trans hLH₄ hsub1
    exact isCircleMapLift_subgroup_trans (isCircleMapLift_circleSubgroupRot_add_neg_half G) hsub2
  have hH₅_eq := h4_h5_lift_props hper₂ hdouble₂ hsymm₂ hF₂_lo hF₂_hi hsm_H₃ hper_H₃
    hH₃_lo hH₃_hi hH₃_eq hH₄_apply hH₅_apply
  have hL_final : IsCircleMapLift (fun u ↦ H₅ (H₅ u - β - 1 / 4) + β + 1 / 4)
      (alternatingWordProd x ws).1 := by
    rw [hprod_eq, mul_assoc, mul_assoc]
    have hsub1 :=
      isCircleMapLift_subgroup_trans (isCircleMapLift_circleSubgroupRot G (-β - 1 / 4)) hLH₅
    have hsub2 := isCircleMapLift_subgroup_trans hLH₅ hsub1
    have hsub3 :=
      isCircleMapLift_subgroup_trans (isCircleMapLift_circleSubgroupRot G (β + 1 / 4)) hsub2
    refine isCircleMapLift_congr (fun u ↦ ?_) hsub3
    have harg : H₅ (H₅ u + (-β - 1 / 4)) = H₅ (H₅ u - β - 1 / 4) :=
      congrArg H₅ (by ring)
    change H₅ (H₅ u + (-β - 1 / 4)) + (β + 1 / 4) = H₅ (H₅ u - β - 1 / 4) + β + 1 / 4
    rw [harg]
    ring
  change alternatingWordProd x ws = x ^ (2 : ℤ)
  exact (eq_circleSubgroupRot_of_lift_eq_add hL_final hH₅_eq).trans hx2.symm

/-- Explicit specification form of Lemma 2 (``) in any interpolating circle
subgroup $G$: there exist $l \in \mathbb{N}$, exponents $k_1, \dots, k_l \in \mathbb{Z}$ with
$\sum_{j=1}^l k_j = 8$, and generators $g_1, \dots, g_l \in G_{\mathrm{triv}} \cup \mathrm{T}$
such that for all $\beta \in (0, 10^{-3})$, $x^{k_1} g_1 \cdots x^{k_l} g_l = x^2$ for
$x = T_\beta$. -/
theorem lemma2_spec (G : Subgroup (UnitAddCircle ≃ₜ UnitAddCircle))
    [IsInterpolatingCircleSubgroup G] :
    ∃ (l : ℕ) (ks : Fin l → ℤ) (gs : Fin l → G),
      Finset.univ.sum ks = 8 ∧
      (∀ j, gs j ∈ circleHomeoTrivSet G ∪ circleHomeoRotSet G) ∧
      ∀ β : ℝ, β ∈ Set.Ioo 0 (1 / 1000 : ℝ) →
        (List.ofFn fun j : Fin l ↦
          circleSubgroupRot G (β : UnitAddCircle) ^ ks j * gs j).prod =
          circleSubgroupRot G (β : UnitAddCircle) ^ (2 : ℤ) := by
  obtain ⟨ws, hsum, hmem, hprod⟩ := lemma2_lift_word G
  refine ⟨ws.length, fun j ↦ ws[j].1, fun j ↦ ws[j].2, ?_, fun j ↦ hmem _ (List.getElem_mem j.2),
    fun β hβ ↦ ?_⟩
  · rw [alternatingWordExpSum_eq_finset_sum, hsum]
  · rw [alternatingWordProd_eq_list_ofFn, hprod β hβ]

/-- Lemma 2 (``, ``) in any interpolating circle subgroup
`G`: there exist $l \in \mathbb{N}$, $k, k_1, \dots, k_l \in \mathbb{Z}$ with $k \neq \sum_j k_j$,
and generators $g_1, \dots, g_l \in G_{\mathrm{triv}} \cup \mathrm{T}$ such that for all
$\beta \in (0, 10^{-3})$, $T_\beta^{k_1} g_1 \cdots T_\beta^{k_l} g_l = T_\beta^k$. -/
theorem lemma2_of_isInterpolatingCircleSubgroup
    (G : Subgroup (UnitAddCircle ≃ₜ UnitAddCircle)) [IsInterpolatingCircleSubgroup G] :
    ∃ (l : ℕ) (k : ℤ) (ks : Fin l → ℤ) (gs : Fin l → G),
      k ≠ Finset.univ.sum ks ∧
      (∀ j, gs j ∈ circleHomeoTrivSet G ∪ circleHomeoRotSet G) ∧
      ∀ β : ℝ, β ∈ Set.Ioo 0 (1 / 1000 : ℝ) →
        (List.ofFn fun j : Fin l ↦
          circleSubgroupRot G (β : UnitAddCircle) ^ ks j * gs j).prod =
          circleSubgroupRot G (β : UnitAddCircle) ^ k := by
  obtain ⟨l, ks, gs, hsum, hmem, hprod⟩ := lemma2_spec G
  exact ⟨l, 2, ks, gs, by omega, hmem, hprod⟩

/-- Lemma 2 (``) in the piecewise-affine orientation-preserving circle
homeomorphism group $\mathrm{PAff}_+(\mathbf{S}^1)$ (`Dynamics.paffPosCircleSubgroup`). -/
theorem lemma2_paffPos :
    ∃ (l : ℕ) (k : ℤ) (ks : Fin l → ℤ) (gs : Fin l → paffPosCircleSubgroup),
      k ≠ Finset.univ.sum ks ∧
      (∀ j, gs j ∈ circleHomeoTrivSet paffPosCircleSubgroup ∪
        circleHomeoRotSet paffPosCircleSubgroup) ∧
      ∀ β : ℝ, β ∈ Set.Ioo 0 (1 / 1000 : ℝ) →
        (List.ofFn fun j : Fin l ↦
          paffPosRotHomeo (β : UnitAddCircle) ^ ks j * gs j).prod =
          paffPosRotHomeo (β : UnitAddCircle) ^ k := by
  simpa only [circleSubgroupRot_paffPos_eq] using
    lemma2_of_isInterpolatingCircleSubgroup paffPosCircleSubgroup

private lemma mem_smooth_triv_or_rot_of_equiv
    (g : smoothPosHomeoSubgroup)
    (hg : g ∈ circleHomeoTrivSet smoothPosHomeoSubgroup ∪
      circleHomeoRotSet smoothPosHomeoSubgroup) :
    (orientationPreservingDiffMulEquiv.symm g).1 ∈ smoothCircleTrivSet ∪ smoothCircleRotSet := by
  let g' := orientationPreservingDiffMulEquiv.symm g
  have hto : g'.1.toHomeomorph = g.1 := by
    rw [← val_orientationPreservingDiffMulEquiv g']
    exact congrArg Subtype.val (orientationPreservingDiffMulEquiv.apply_symm_apply g)
  rcases hg with htriv | hrot
  · left
    rw [mem_smoothCircleTrivSet_iff, isTrivialOnOpenDiffeo_iff_toHomeomorph, hto]
    exact htriv
  · right
    obtain ⟨α, hα⟩ := hrot
    refine ⟨α, Diffeomorph.toHomeomorphHom_injective ?_⟩
    rw [Diffeomorph.toHomeomorphHom_apply, Diffeomorph.toHomeomorphHom_apply,
      toHomeomorph_circleRotDiffeo, ← hα, hto]

/-- Lemma 2 (``) inside the orientation-preserving smooth diffeomorphism
subgroup `Dynamics.orientationPreservingDiffSubgroup`. -/
theorem lemma2_orientationPreservingDiffSubgroup :
    ∃ (l : ℕ) (k : ℤ) (ks : Fin l → ℤ) (gs : Fin l → orientationPreservingDiffSubgroup),
      k ≠ Finset.univ.sum ks ∧
      (∀ j, (gs j).1 ∈ smoothCircleTrivSet ∪ smoothCircleRotSet) ∧
      ∀ β : ℝ, β ∈ Set.Ioo 0 (1 / 1000 : ℝ) →
        (List.ofFn fun j : Fin l ↦
          (⟨circleRotDiffeo (β : UnitAddCircle),
            circleRotDiffeo_mem_orientationPreservingDiffSubgroup _⟩ :
              orientationPreservingDiffSubgroup) ^ ks j * gs j).prod =
          (⟨circleRotDiffeo (β : UnitAddCircle),
            circleRotDiffeo_mem_orientationPreservingDiffSubgroup _⟩ :
              orientationPreservingDiffSubgroup) ^ k := by
  obtain ⟨l, k, ks, gs, hne, hmem, hprod⟩ :=
    lemma2_of_isInterpolatingCircleSubgroup smoothPosHomeoSubgroup
  refine ⟨l, k, ks, fun j ↦ orientationPreservingDiffMulEquiv.symm (gs j), hne,
    fun j ↦ mem_smooth_triv_or_rot_of_equiv (gs j) (hmem j), fun β hβ ↦ ?_⟩
  apply orientationPreservingDiffMulEquiv.injective
  simp only [map_list_prod, List.map_ofFn, Function.comp_def, map_mul, map_zpow,
    orientationPreservingDiffMulEquiv_rot, MulEquiv.apply_symm_apply]
  exact hprod β hβ

/-- Lemma 2 (``) in the smooth circle diffeomorphism group
$\mathrm{Diff}^\infty(\mathbb{R}/\mathbb{Z})$ (`TauCeti.Diff 𝓘(ℝ) UnitAddCircle ∞`). -/
theorem lemma2_diff :
    ∃ (l : ℕ) (k : ℤ) (ks : Fin l → ℤ) (gs : Fin l → TauCeti.Diff 𝓘(ℝ) UnitAddCircle ∞),
      k ≠ Finset.univ.sum ks ∧
      (∀ j, gs j ∈ smoothCircleTrivSet ∪ smoothCircleRotSet) ∧
      ∀ β : ℝ, β ∈ Set.Ioo 0 (1 / 1000 : ℝ) →
        (List.ofFn fun j : Fin l ↦ circleRotDiffeo (β : UnitAddCircle) ^ ks j * gs j).prod =
          circleRotDiffeo (β : UnitAddCircle) ^ k := by
  obtain ⟨l, k, ks, gs, hne, hmem, hprod⟩ := lemma2_orientationPreservingDiffSubgroup
  refine ⟨l, k, ks, fun j ↦ (gs j).1, hne, hmem, fun β hβ ↦ ?_⟩
  have hval := congrArg Subtype.val (hprod β hβ)
  simpa only [SubmonoidClass.coe_list_prod, List.map_ofFn, Function.comp_def,
    Subgroup.coe_mul, Subgroup.coe_zpow] using hval

end Lemma2Construction

end Papers.arxiv_2104_11973
