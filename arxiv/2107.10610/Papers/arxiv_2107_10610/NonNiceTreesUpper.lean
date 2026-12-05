module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dániel Gerbner, "Generalized Turán problems
   for $K_{2,t}$", arXiv:2107.10610, https://arxiv.org/abs/2107.10610, DOI:
   https://doi.org/10.37236/10588. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2107_10610.NonNiceTreesDecomp

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TauCeti.Combinatorics.SimpleGraph.Counting

/-!
# Universal $K_{2,t}$-Free Upper Bound for Arbitrary Trees (`arxiv-2107.10610`)

Proves the universal sharp upper bound
$$\mathrm{ex}(n, T, K_{2,t}) = O\!\left(n^{\alpha_2(T, \emptyset) / 2}\right)$$
for every finite tree $T$ and every $t \ge 2$ via a 3-state rooted-tree dynamic program matching
`HasTwoCover T S (alpha2 T S)` with 2-closed witness sets.

## Main declarations (`Papers.arxiv_2107_10610`)

* `exists_hasTwoCover_alpha2`: every finite tree `T` and pinned set `S` admits a 2-cover of cost
  `alpha2 T S`.
* `pinnedCopyCount_le_of_isTree_alpha2`: universal non-asymptotic $K_{2,t}$-free pinned-embedding
  upper bound `pinnedCopyCount T S G x ≤ C * |V(G)|^(alpha2 T S / 2)`.
* `generalizedExtremalNumber_isTree_isBigO_alpha2`: universal sharp
  $O(n^{\alpha_2(T, \emptyset) / 2})$ upper bound for `generalizedExtremalNumber`.
-/

public section

noncomputable section

open Filter Finset Function SimpleGraph
open scoped Asymptotics

namespace Papers.arxiv_2107_10610

universe u

section TreeDP

/-- Bundled 3-state DP solution at a rooted tree `(T, r)` with pinned set `S`. -/
private structure RootDPData {W : Type*} [Fintype W] [DecidableEq W] (T : SimpleGraph W) (r : W)
    (S : Finset W) where
  b_in : ℕ
  b_half : ℕ
  b_free : ℕ
  H_in : Finset W
  H_half : Finset W
  H_free : Finset W
  le_half : b_in ≤ b_half
  le_free : b_half ≤ b_free
  free_le : b_free ≤ b_in + 2
  gap_one : b_half = b_in + 1 → b_free = b_half + 1
  cov_in : HasTwoCover T (insert r S) b_in
  cov_half : HasTwoCover (addParent T r) (insert none (S.image some)) b_half
  cov_free : HasTwoCover T S b_free
  sub_in : insert r S ⊆ H_in
  cl_in : IsTwoClosed T H_in
  sc_in : b_in ≤ score2 T H_in
  sub_half : S ⊆ H_half
  cl_half : IsTwoClosed (addParent T r) (insert none (H_half.image some))
  sc_half : b_half ≤ score2 (addParent T r) (insert none (H_half.image some))
  sub_free : S ⊆ H_free
  cl_free : IsTwoClosed T H_free
  sc_free : b_free ≤ score2 T H_free
  q2 : b_half = b_in + 2 → r ∉ H_half ∧ ∀ y ∈ H_half, ¬T.Adj r y
  p1 : b_free = b_half + 1 → ∃ hr : r ∉ H_free,
    2 ≤ freeCount T H_free ((T.induce (H_freeᶜ : Set W)).connectedComponentMk ⟨r, hr⟩)
  p2 : b_free = b_half + 2 → r ∉ H_free

private lemma dp_p_pos_notMem {W : Type*} [Fintype W] [DecidableEq W] {T : SimpleGraph W} {r : W}
    {S : Finset W} (d : RootDPData T r S) (hp : d.b_half < d.b_free) : r ∉ d.H_free := by
  have hle : d.b_free ≤ d.b_half + 2 := by linarith [d.le_half, d.free_le]
  have hcases : d.b_free = d.b_half + 1 ∨ d.b_free = d.b_half + 2 := by omega
  rcases hcases with h1 | h2
  · exact (d.p1 h1).1
  · exact d.p2 h2

private lemma dp_p_pos_bound {W : Type*} [Fintype W] [DecidableEq W] {T : SimpleGraph W} {r : W}
    {S : Finset W} (d : RootDPData T r S) (hp : d.b_half < d.b_free) :
    d.b_half ≤ otherScore2 T d.H_free (dp_p_pos_notMem d hp) +
      freeCount T d.H_free
        ((T.induce (d.H_freeᶜ : Set W)).connectedComponentMk ⟨r, dp_p_pos_notMem d hp⟩) := by
  have hsc := d.sc_free
  rw [score2_eq_otherScore2_add T d.cl_free (dp_p_pos_notMem d hp)] at hsc
  have hle : d.b_free ≤ d.b_half + 2 := by linarith [d.le_half, d.free_le]
  have hcases : d.b_free = d.b_half + 1 ∨ d.b_free = d.b_half + 2 := by omega
  rcases hcases with h1 | h2
  · have hu2 := (d.p1 h1).2; omega
  · omega

private lemma sum_p_eq_two_bound {ι : Type*} (F : Finset ι) (b o u : ι → ℕ)
    (h : ∀ i ∈ F, b i + 2 ≤ o i + (1 + max 1 (u i))) :
    (∑ i ∈ F, b i) + 2 ≤ (∑ i ∈ F, o i) + (1 + max 1 (∑ i ∈ F, u i)) := by
  classical
  by_cases hu0 : ∑ i ∈ F, u i = 0
  · have hall0 : ∀ i ∈ F, u i = 0 := Finset.sum_eq_zero_iff.mp hu0
    have hle : ∑ i ∈ F, b i ≤ ∑ i ∈ F, o i := Finset.sum_le_sum fun i hi ↦ by
      have hi' := h i hi; rw [hall0 i hi] at hi'; omega
    omega
  · obtain ⟨i₀, hi₀, hui₀⟩ : ∃ i ∈ F, 0 < u i := by
      by_contra hnone; push Not at hnone
      exact hu0 (Finset.sum_eq_zero fun i hi ↦ Nat.eq_zero_of_le_zero (hnone i hi))
    have hsum_le : ∑ i ∈ F, b i + 1 ≤ (∑ i ∈ F, o i) + ∑ i ∈ F, u i := by
      rw [← Finset.sum_add_distrib]
      have h1 : b i₀ + 1 ≤ o i₀ + u i₀ := by have := h i₀ hi₀; omega
      have hrest : ∑ i ∈ F.erase i₀, b i ≤ ∑ i ∈ F.erase i₀, (o i + u i) :=
        Finset.sum_le_sum fun i hi ↦ by have := h i (Finset.mem_of_mem_erase hi); omega
      rw [← Finset.add_sum_erase _ _ hi₀, ← Finset.add_sum_erase _ (fun i ↦ o i + u i) hi₀]
      omega
    have hpos : 1 ≤ ∑ i ∈ F, u i := Nat.pos_of_ne_zero hu0
    omega

/-- Generic cover-lifting helper: combines a seed cover `(X₀, E₀)` closing `r_G` and all vertices
outside `⋃_{c ∈ D} V_c` with half-covers on every child `c ∈ D`. -/
private lemma hasTwoCover_combine_half_rest {W V : Type*} [Fintype W] [Fintype V]
    [DecidableEq W] [DecidableEq V] {T : SimpleGraph W} [DecidableRel T.Adj] {r : W}
    {G : SimpleGraph V} {S_G : Finset V} {r_G : V}
    {D : Finset ↥(T.neighborFinset r)}
    {f : ∀ c : ↥(T.neighborFinset r),
      addParent (T.induce (subVerts T r c.1 : Set W))
        ⟨c.1, self_mem_subVerts T ((T.mem_neighborFinset r c.1).mp c.2)⟩ →g G}
    (hf_inj : ∀ c, Function.Injective (f c))
    (hf_none : ∀ c, f c none = r_G)
    {Sc : ∀ c : ↥(T.neighborFinset r), Finset ↥(subVerts T r c.1)}
    (hf_S : ∀ c, ∀ z ∈ Sc c, f c (some z) ∈ S_G)
    {b : ↥(T.neighborFinset r) → ℕ}
    (hcov_half : ∀ c ∈ D,
      HasTwoCover (addParent (T.induce (subVerts T r c.1 : Set W))
          ⟨c.1, self_mem_subVerts T ((T.mem_neighborFinset r c.1).mp c.2)⟩)
        (insert none ((Sc c).image some)) (b c))
    (X₀ : Finset V) (E₀ : Finset (V × V))
    (hE₀ : ∀ e ∈ E₀, G.Adj e.1 e.2)
    (hr_cl : r_G ∈ twoClosure G (S_G ∪ X₀ ∪ E₀.biUnion fun e ↦ {e.1, e.2}))
    (hout : ∀ v : V, (∀ c ∈ D, ∀ u : ↥(subVerts T r c.1), f c (some u) ≠ v) →
      v ∈ twoClosure G (S_G ∪ X₀ ∪ E₀.biUnion fun e ↦ {e.1, e.2})) :
    HasTwoCover G S_G (2 * #X₀ + 3 * #E₀ + ∑ c ∈ D, b c) := by
  classical
  rw [hasTwoCover_iff]
  have hch (c : ↥D) := (hasTwoCover_iff _ _ _).mp (hcov_half c.1 c.2)
  let Xc (c : ↥D) := (hch c).choose
  let Ec (c : ↥D) := (hch c).choose_spec.choose
  let X : Finset V := X₀ ∪ Finset.univ.biUnion fun c : ↥D ↦ (Xc c).image (f c.1)
  let E : Finset (V × V) :=
    E₀ ∪ Finset.univ.biUnion fun c : ↥D ↦ (Ec c).image (Prod.map (f c.1) (f c.1))
  refine ⟨X, E, ?_, ?_, ?_⟩
  · intro e he
    rcases Finset.mem_union.mp he with he0 | hec
    · exact hE₀ e he0
    · obtain ⟨c, -, he'⟩ := Finset.mem_biUnion.mp hec
      obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_image.mp he'
      exact (f c.1).map_rel ((hch c).choose_spec.choose_spec.1 e₀ he₀)
  · set A₀ := S_G ∪ X₀ ∪ E₀.biUnion fun e ↦ {e.1, e.2}
    set A := S_G ∪ X ∪ E.biUnion fun e ↦ {e.1, e.2}
    have hA₀A : A₀ ⊆ A := by
      intro v hv
      simp only [A₀, A, X, E, Finset.mem_union, Finset.mem_biUnion] at hv ⊢
      rcases hv with (hS | hX) | ⟨e, he, hve⟩
      · exact Or.inl (Or.inl hS)
      · exact Or.inl (Or.inr (Or.inl hX))
      · exact Or.inr ⟨e, Or.inl he, hve⟩
    have hcl_sub : twoClosure G A₀ ⊆ twoClosure G A := twoClosure_mono G hA₀A
    refine Finset.eq_univ_of_forall fun v ↦ ?_
    by_cases hmem : ∃ c : ↥D, ∃ u : ↥(subVerts T r c.1.1), f c.1 (some u) = v
    · obtain ⟨c, u, rfl⟩ := hmem
      refine forall_mem_twoClosure_of_hom_inj (f c.1) (hf_inj c.1)
        (hch c).choose_spec.choose_spec.2.1 (fun z hz ↦ ?_) (some u)
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_image, Finset.mem_biUnion] at hz
      rcases hz with ((rfl | ⟨y, hy, rfl⟩) | hzX) | ⟨e₀, he₀, hze⟩
      · rw [hf_none]; exact hcl_sub hr_cl
      · exact subset_twoClosure G A
          (Finset.mem_union_left _ (Finset.mem_union_left _ (hf_S c.1 y hy)))
      · exact subset_twoClosure G A (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
            ⟨c, Finset.mem_univ c, Finset.mem_image_of_mem _ hzX⟩))))
      · have hze' : z = e₀.1 ∨ z = e₀.2 := by simpa using hze
        refine subset_twoClosure G A (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨(f c.1 e₀.1, f c.1 e₀.2), Finset.mem_union_right _ (Finset.mem_biUnion.mpr
            ⟨c, Finset.mem_univ c, Finset.mem_image.mpr ⟨e₀, he₀, rfl⟩⟩), ?_⟩))
        rcases hze' with rfl | rfl <;> simp
    · push Not at hmem
      exact hcl_sub (hout v fun c hc u ↦ hmem ⟨c, hc⟩ u)
  · have hXle : #X ≤ #X₀ + ∑ c : ↥D, #(Xc c) :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_left
        (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le)) _)
    have hEle : #E ≤ #E₀ + ∑ c : ↥D, #(Ec c) :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_left
        (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le)) _)
    have hsum : ∑ c : ↥D, (2 * #(Xc c) + 3 * #(Ec c)) ≤ ∑ c ∈ D, b c := by
      rw [← Finset.sum_coe_sort D b]
      exact Finset.sum_le_sum fun c _ ↦ (hch c).choose_spec.choose_spec.2.2
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
    omega

/-- Lift a cover of `T` (on `S`) into `addParent T r` (on `insert none (S.image some)`). -/
private lemma hasTwoCover_lift_addParent {W : Type*} [Fintype W] [DecidableEq W]
    {T : SimpleGraph W} {r : W} {S : Finset W} {c : ℕ} (h : HasTwoCover T S c) :
    HasTwoCover (addParent T r) (insert none (S.image some)) c := by
  rw [hasTwoCover_iff] at h ⊢
  rcases h with ⟨X, E, hE, hcl, hcost⟩
  let embSome : T →g addParent T r := ⟨some, fun h ↦ h⟩
  refine ⟨X.image some, E.image (Prod.map some some), ?_, ?_, ?_⟩
  · intro e he; obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_image.mp he; exact hE e₀ he₀
  · refine Finset.eq_univ_of_forall fun v ↦ ?_
    cases v with
    | none => exact subset_twoClosure _ _ (by simp)
    | some w =>
        exact forall_mem_twoClosure_of_hom_inj embSome (Option.some_injective W) hcl (fun u hu ↦ by
          simp only [Finset.mem_union, Finset.mem_biUnion] at hu
          rcases hu with (huS | huX) | ⟨e₀, he₀, hue⟩
          · exact subset_twoClosure _ _ (Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_insert_of_mem (Finset.mem_image_of_mem some huS))))
          · exact subset_twoClosure _ _ (Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_image_of_mem some huX)))
          · have hue' : u = e₀.1 ∨ u = e₀.2 := by simpa using hue
            refine subset_twoClosure _ _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
              ⟨(some e₀.1, some e₀.2), Finset.mem_image.mpr ⟨e₀, he₀, rfl⟩, ?_⟩))
            rcases hue' with rfl | rfl
            · exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) w
  · have hX : #(X.image some) ≤ #X := Finset.card_image_le
    have hE' : #(E.image (Prod.map some some)) ≤ #E := Finset.card_image_le
    omega

private def embParHom {W : Type*} [Fintype W] (T : SimpleGraph W) [DecidableRel T.Adj]
    (r : W) (c : ↥(T.neighborFinset r)) :
    addParent (T.induce (subVerts T r c.1 : Set W))
      ⟨c.1, self_mem_subVerts T ((T.mem_neighborFinset r c.1).mp c.2)⟩ →g T where
  toFun := Option.elim' r Subtype.val
  map_rel' := by
    rintro (_ | u) (_ | v) h
    · exact False.elim h
    · have hv : v.1 = c.1 := congrArg Subtype.val h
      rw [Option.elim'_none, Option.elim'_some, hv]
      exact (T.mem_neighborFinset r c.1).mp c.2
    · have hu : u.1 = c.1 := congrArg Subtype.val h
      rw [Option.elim'_some, Option.elim'_none, hu]
      exact ((T.mem_neighborFinset r c.1).mp c.2).symm
    · exact h

private lemma embParHom_injective {W : Type*} [Fintype W] (T : SimpleGraph W) [DecidableRel T.Adj]
    (r : W) (c : ↥(T.neighborFinset r)) : Function.Injective (embParHom T r c) := by
  rintro (_ | u) (_ | v) h
  · rfl
  · exfalso
    have he : r = v.1 := h
    have hv := v.2
    rw [← he] at hv
    exact notMem_subVerts_root T r c.1 hv
  · exfalso
    have he : u.1 = r := h
    have hu := u.2
    rw [he] at hu
    exact notMem_subVerts_root T r c.1 hu
  · exact congrArg some (Subtype.ext h)

private lemma freeCount_congr_set {W : Type*} (T : SimpleGraph W)
    {H₁ H₂ : Finset W} (hEq : H₁ = H₂) {r : W} (hr₁ : r ∉ H₁) (hr₂ : r ∉ H₂) :
    freeCount T H₁ ((T.induce (H₁ᶜ : Set W)).connectedComponentMk ⟨r, hr₁⟩) =
    freeCount T H₂ ((T.induce (H₂ᶜ : Set W)).connectedComponentMk ⟨r, hr₂⟩) := by
  subst hEq; rfl

private lemma otherScore2_congr_set {W : Type*} [Fintype W] (T : SimpleGraph W)
    {H₁ H₂ : Finset W} (hEq : H₁ = H₂) {r : W} (hr₁ : r ∉ H₁) (hr₂ : r ∉ H₂) :
    otherScore2 T H₁ hr₁ = otherScore2 T H₂ hr₂ := by
  subst hEq; rfl

private lemma dp_step_all_p_pos {W : Type*} [Fintype W] [DecidableEq W] (T : SimpleGraph W)
    [DecidableRel T.Adj] (hT : T.IsTree) (r : W) (S : Finset W)
    (d : (c : ↥(T.neighborFinset r)) → RootDPData (T.induce (subVerts T r c.1 : Set W))
      ⟨c.1, self_mem_subVerts T ((T.mem_neighborFinset r c.1).mp c.2)⟩
      (Finset.univ.filter fun w : ↥(subVerts T r c.1) ↦ w.1 ∈ S))
    (H_in : Finset W)
    (hcov_in : HasTwoCover T (insert r S) (∑ c, (d c).b_half))
    (hcov_half_plus2 : HasTwoCover (addParent T r) (insert none (S.image some))
      ((∑ c, (d c).b_half) + 2))
    (hcov_half_via : ∀ c₀ : ↥(T.neighborFinset r),
      HasTwoCover (addParent T r) (insert none (S.image some))
        ((∑ c, (d c).b_half) + ((d c₀).b_free - (d c₀).b_half)))
    (hsub_in : insert r S ⊆ H_in) (hcl_in : IsTwoClosed T H_in)
    (hsc_in : (∑ c, (d c).b_half) ≤ score2 T H_in)
    (hglue_sub : ∀ (F : (c : ↥(T.neighborFinset r)) → Finset ↥(subVerts T r c.1)),
      (∀ c, (Finset.univ.filter fun w : ↥(subVerts T r c.1) ↦ w.1 ∈ S) ⊆ F c) →
      S ⊆ glueChild T r false F)
    (hall_p_pos : ∀ c, (d c).b_half < (d c).b_free) :
    Nonempty (RootDPData T r S) := by
  let Nr := T.neighborFinset r
  let Tc (c : ↥Nr) := T.induce (subVerts T r c.1 : Set W)
  let cr (c : ↥Nr) : ↥(subVerts T r c.1) :=
    ⟨c.1, self_mem_subVerts T ((T.mem_neighborFinset r c.1).mp c.2)⟩
  let S_H : ℕ := ∑ c : ↥Nr, (d c).b_half
  let p (c : ↥Nr) : ℕ := (d c).b_free - (d c).b_half
  let q (c : ↥Nr) : ℕ := (d c).b_half - (d c).b_in
  have hpq_le : ∀ c : ↥Nr, p c + q c ≤ 2 := fun c ↦ by
    dsimp only [p, q]
    have := (d c).le_half; have := (d c).le_free; have := (d c).free_le; omega
  let F (c : ↥Nr) : Finset ↥(subVerts T r c.1) := (d c).H_free
  have hall_open : ∀ c : ↥Nr, cr c ∉ F c := fun c ↦ dp_p_pos_notMem (d c) (hall_p_pos c)
  have hr_le : #(Finset.univ.filter fun c : ↥Nr ↦ cr c ∈ F c) ≤ 1 := by
    have hempty : Finset.univ.filter (fun c : ↥Nr ↦ cr c ∈ F c) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun c _ ↦ hall_open c
    rw [hempty, Finset.card_empty]; exact Nat.zero_le 1
  obtain ⟨hcl_all, hfree_all, hother_all⟩ :=
    score2_decomp_glue_false T hT r F hr_le (fun c ↦ (d c).cl_free)
  let H_all := glueChild T r false F
  have hcl_all' : IsTwoClosed T H_all := hcl_all
  have hr_na : r ∉ H_all := by simp [H_all, mem_glueChild_root]
  have hfree_all' : freeCount T H_all
      ((T.induce (H_allᶜ : Set W)).connectedComponentMk ⟨r, hr_na⟩) =
      1 + ∑ c : ↥Nr, freeCount (Tc c) (F c)
        (((Tc c).induce ((F c : Set _)ᶜ)).connectedComponentMk ⟨cr c, hall_open c⟩) := by
    change freeCount T (glueChild T r false F)
      ((T.induce ((glueChild T r false F : Set W)ᶜ)).connectedComponentMk ⟨r, hr_na⟩) = _
    rw [hfree_all]
    congr 1
    · exact ite_eq_left hall_open
    · refine Finset.sum_congr rfl fun c _ ↦ dite_eq_left (hall_open c)
  have hother_all' : otherScore2 T H_all hr_na =
      ∑ c : ↥Nr, otherScore2 (Tc c) (F c) (hall_open c) := by
    change otherScore2 T (glueChild T r false F) hr_na = _
    rw [hother_all]
    refine Finset.sum_congr rfl fun c _ ↦ dite_eq_left (hall_open c)
  have hr_free_all : ∀ y ∈ H_all, ¬T.Adj r y := fun y hy hadj ↦ by
    let c : ↥Nr := ⟨y, (T.mem_neighborFinset r y).mpr hadj⟩
    exact hall_open c ((mem_glueChild_subVerts T hT r false F c (cr c)).mp hy)
  have hcl_all_par : IsTwoClosed (addParent T r) (insert none (H_all.image some)) :=
    (isTwoClosed_addParent_iff T r H_all).mpr ⟨hcl_all, fun _ ↦ hr_free_all⟩
  have hsub_all : S ⊆ H_all := hglue_sub F fun c ↦ (d c).sub_free
  have hcov_free : HasTwoCover T S (S_H + 2) := hasTwoCover_of_insert_vertex hcov_in
  by_cases hex1 : ∃ c₀ : ↥Nr, p c₀ = 1
  · -- b_half = S_H + 1, b_free = S_H + 2
    obtain ⟨c₀, hc₀_p1⟩ := hex1
    have hcov_half : HasTwoCover (addParent T r) (insert none (S.image some)) (S_H + 1) := by
      have h := hcov_half_via c₀
      dsimp only [p] at hc₀_p1
      rw [hc₀_p1] at h
      exact h
    have hp1_eq : (d c₀).b_free = (d c₀).b_half + 1 := by
      dsimp only [p] at hc₀_p1; have := (d c₀).le_free; omega
    have hsum_u_ge2 : 2 ≤ ∑ c : ↥Nr,
        freeCount (Tc c) (F c)
          (((Tc c).induce ((F c : Set _)ᶜ)).connectedComponentMk ⟨cr c, hall_open c⟩) := by
      have hterm := Finset.single_le_sum (f := fun c : ↥Nr ↦
        freeCount (Tc c) (F c)
          (((Tc c).induce ((F c : Set _)ᶜ)).connectedComponentMk ⟨cr c, hall_open c⟩))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ c₀)
      have hu0 : 2 ≤ freeCount (Tc c₀) (F c₀)
          (((Tc c₀).induce ((F c₀ : Set _)ᶜ)).connectedComponentMk ⟨cr c₀, hall_open c₀⟩) :=
        ((d c₀).p1 hp1_eq).2
      omega
    have hle_sum : S_H ≤ (∑ c : ↥Nr, otherScore2 (Tc c) (F c) (hall_open c)) +
        ∑ c : ↥Nr, freeCount (Tc c) (F c)
          (((Tc c).induce ((F c : Set _)ᶜ)).connectedComponentMk ⟨cr c, hall_open c⟩) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun c _ ↦ dp_p_pos_bound (d c) (hall_p_pos c)
    have hsc_par : S_H + 1 ≤ score2 (addParent T r) (insert none (H_all.image some)) := by
      rw [(score2_addParent_eq_of_notMem T r hr_na hcl_all_par).2, hother_all', hfree_all']
      omega
    have hsc_f : S_H + 2 ≤ score2 T H_all := by
      rw [score2_eq_otherScore2_add T hcl_all' hr_na, hother_all', hfree_all']; omega
    have hfree_ge2 : 2 ≤ freeCount T H_all
        ((T.induce (H_allᶜ : Set W)).connectedComponentMk ⟨r, hr_na⟩) := by
      rw [hfree_all']; omega
    exact ⟨{
      b_in := S_H, b_half := S_H + 1, b_free := S_H + 2
      H_in := H_in, H_half := H_all, H_free := H_all
      le_half := by omega, le_free := by omega, free_le := by omega
      gap_one := fun _ ↦ rfl
      cov_in := hcov_in, cov_half := hcov_half, cov_free := hcov_free
      sub_in := hsub_in, cl_in := hcl_in, sc_in := hsc_in
      sub_half := hsub_all, cl_half := hcl_all_par, sc_half := hsc_par
      sub_free := hsub_all, cl_free := hcl_all, sc_free := hsc_f
      q2 := fun h ↦ by omega
      p1 := fun _ ↦ ⟨hr_na, hfree_ge2⟩
      p2 := fun h ↦ by omega }⟩
  · -- ∀ c, p c = 2: b_half = S_H + 2, b_free = S_H + 2
    have hsc_par : S_H + 2 ≤ score2 (addParent T r) (insert none (H_all.image some)) := by
      rw [(score2_addParent_eq_of_notMem T r hr_na hcl_all_par).2, hother_all', hfree_all',
        Nat.add_sub_cancel_left]
      have hbd := sum_p_eq_two_bound (Finset.univ : Finset ↥Nr) (fun c ↦ (d c).b_half)
        (fun c ↦ otherScore2 (Tc c) (F c) (hall_open c))
        (fun c ↦ freeCount (Tc c) (F c)
          (((Tc c).induce ((F c : Set _)ᶜ)).connectedComponentMk ⟨cr c, hall_open c⟩))
        (fun c _ ↦ by
          have hp2 : (d c).b_free = (d c).b_half + 2 := by
            have h1 := hall_p_pos c
            have h2 : p c ≠ 1 := fun h ↦ hex1 ⟨c, h⟩
            have h3 := hpq_le c
            dsimp only [p, q] at h2 h3
            omega
          have hopen_c : cr c ∉ (d c).H_free := hall_open c
          have hsc_c := (d c).sc_free
          rw [score2_eq_otherScore2_add (Tc c) (d c).cl_free hopen_c] at hsc_c
          dsimp only [F]
          omega)
      exact hbd
    have hsc_f : S_H + 2 ≤ score2 T H_all := by
      rw [score2_eq_otherScore2_add T hcl_all' hr_na]
      have hpar := hsc_par
      rw [(score2_addParent_eq_of_notMem T r hr_na hcl_all_par).2] at hpar
      omega
    exact ⟨{
      b_in := S_H, b_half := S_H + 2, b_free := S_H + 2
      H_in := H_in, H_half := H_all, H_free := H_all
      le_half := by omega, le_free := le_rfl, free_le := by omega
      gap_one := fun h ↦ by omega
      cov_in := hcov_in, cov_half := hcov_half_plus2, cov_free := hcov_free
      sub_in := hsub_in, cl_in := hcl_in, sc_in := hsc_in
      sub_half := hsub_all, cl_half := hcl_all_par, sc_half := hsc_par
      sub_free := hsub_all, cl_free := hcl_all, sc_free := hsc_f
      q2 := fun _ ↦ ⟨hr_na, hr_free_all⟩
      p1 := fun h ↦ by omega, p2 := fun h ↦ by omega }⟩

private lemma exists_rootDPData_aux :
    ∀ N : ℕ, ∀ {W : Type u} [Fintype W] [DecidableEq W] (T : SimpleGraph W),
      T.IsTree → Fintype.card W = N → ∀ (r : W) (S : Finset W),
        Nonempty (RootDPData T r S) := by
  intro N
  induction N using Nat.strongRecOn with
  | ind N ih =>
    intro W _ _ T hT hcard r S
    classical
    let Nr := T.neighborFinset r
    let Tc (c : ↥Nr) := T.induce (subVerts T r c.1 : Set W)
    let cr (c : ↥Nr) : ↥(subVerts T r c.1) :=
      ⟨c.1, self_mem_subVerts T ((T.mem_neighborFinset r c.1).mp c.2)⟩
    let Sc (c : ↥Nr) : Finset ↥(subVerts T r c.1) := Finset.univ.filter fun w ↦ w.1 ∈ S
    let d (c : ↥Nr) : RootDPData (Tc c) (cr c) (Sc c) :=
      (ih (Fintype.card ↥(subVerts T r c.1)) (hcard ▸ card_subVerts_lt T r c.1)
        (Tc c) (isTree_induce_subVerts T hT ((T.mem_neighborFinset r c.1).mp c.2))
        rfl (cr c) (Sc c)).some
    let S_H : ℕ := ∑ c : ↥Nr, (d c).b_half
    let embSub (c : ↥Nr) : Tc c →g T := ⟨Subtype.val, fun h ↦ h⟩
    let embPar (c : ↥Nr) := embParHom T r c
    let embSome : T →g addParent T r := ⟨some, fun h ↦ h⟩
    -- 1. Universal in-cover (cost S_H)
    have hcov_in : HasTwoCover T (insert r S) S_H := by
      have h := hasTwoCover_combine_half_rest (T := T) (r := r) (G := T) (S_G := insert r S)
        (r_G := r) (D := Finset.univ) (f := embPar) (fun c ↦ embParHom_injective T r c)
        (fun _ ↦ rfl) (Sc := Sc)
        (fun c z hz ↦ Finset.mem_insert_of_mem (Finset.mem_filter.mp hz).2)
        (b := fun c ↦ (d c).b_half) (fun c _ ↦ (d c).cov_half) ∅ ∅ (fun _ h ↦ by simp at h)
        (subset_twoClosure T _ (by simp))
        (fun v hv ↦ by
          by_cases hvr : v = r
          · exact hvr ▸ subset_twoClosure T _ (by simp)
          · obtain ⟨c0, ⟨hc0, hv_sub⟩, -⟩ := exists_unique_subVerts T hT r hvr
            exact absurd rfl (hv ⟨c0, hc0⟩ (Finset.mem_univ _) ⟨v, hv_sub⟩))
      simpa [S_H] using h
    -- 2. Half-cover + 2 (cost S_H + 2)
    have hcov_half_plus2 :
        HasTwoCover (addParent T r) (insert none (S.image some)) (S_H + 2) := by
      refine hasTwoCover_of_insert_vertex (r := some r) ?_
      have heq : insert (some r) (insert none (S.image some)) =
          insert none ((insert r S).image some) := by ext v; cases v <;> simp [or_comm]
      rw [heq]; exact hasTwoCover_lift_addParent hcov_in
    -- 3. Half-cover via free-cover of one child c₀ (cost S_H + p c₀)
    have hcov_half_via : ∀ c₀ : ↥Nr,
        HasTwoCover (addParent T r) (insert none (S.image some))
          (S_H + ((d c₀).b_free - (d c₀).b_half)) := by
      intro c₀
      obtain ⟨X0, E0, hE0, hcl0, hcost0⟩ := (hasTwoCover_iff _ _ _).mp (d c₀).cov_free
      let f0 : Tc c₀ →g addParent T r := embSome.comp (embSub c₀)
      let fc (c : ↥Nr) : addParent (Tc c) (cr c) →g addParent T r := embSome.comp (embPar c)
      let X₀ := X0.image f0; let E₀ := E0.image (Prod.map f0 f0)
      set A₀ := insert none (S.image some) ∪ X₀ ∪ E₀.biUnion fun e ↦ {e.1, e.2}
      have hc0_fill : ∀ u : ↥(subVerts T r c₀.1), f0 u ∈ twoClosure (addParent T r) A₀ :=
        forall_mem_twoClosure_of_hom_inj f0 ((Option.some_injective W).comp Subtype.val_injective)
          hcl0 fun u hu ↦ by
          simp only [Finset.mem_union, Finset.mem_biUnion] at hu
          rcases hu with (huS | huX) | ⟨e₀, he₀, hue⟩
          · exact subset_twoClosure _ _ (Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_insert_of_mem
                (Finset.mem_image_of_mem some (Finset.mem_filter.mp huS).2))))
          · exact subset_twoClosure _ _ (Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_image_of_mem f0 huX)))
          · have hue' : u = e₀.1 ∨ u = e₀.2 := by simpa using hue
            refine subset_twoClosure _ _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
              ⟨(f0 e₀.1, f0 e₀.2), Finset.mem_image.mpr ⟨e₀, he₀, rfl⟩, ?_⟩))
            rcases hue' with rfl | rfl <;> simp
      have hr_cl : some r ∈ twoClosure (addParent T r) A₀ := by
        by_contra hr_not
        have h_eq := (isTwoClosed_def _ _).mp (isTwoClosed_twoClosure (addParent T r) A₀)
          (some r) hr_not none (subset_twoClosure _ _ (by simp [A₀])) (some c₀.1) (hc0_fill (cr c₀))
          rfl ((T.mem_neighborFinset r c₀.1).mp c₀.2)
        cases h_eq
      have hcomb := hasTwoCover_combine_half_rest (T := T) (r := r) (G := addParent T r)
        (S_G := insert none (S.image some)) (r_G := some r) (D := Finset.univ.erase c₀)
        (f := fc) (fun c ↦ (Option.some_injective W).comp (embParHom_injective T r c))
        (fun _ ↦ rfl) (Sc := Sc)
        (fun c z hz ↦ Finset.mem_insert_of_mem
          (Finset.mem_image_of_mem some (Finset.mem_filter.mp hz).2))
        (b := fun c ↦ (d c).b_half) (fun c _ ↦ (d c).cov_half) X₀ E₀
        (fun e he ↦ by
          obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_image.mp he
          exact f0.map_rel (hE0 e₀ he₀))
        hr_cl (fun v hv ↦ by
          cases v with
          | none => exact subset_twoClosure _ _ (by simp)
          | some w =>
              by_cases hwr : w = r
              · exact hwr ▸ hr_cl
              · obtain ⟨c1, ⟨hc1, hw_sub⟩, -⟩ := exists_unique_subVerts T hT r hwr
                let c : ↥Nr := ⟨c1, hc1⟩
                by_cases hcc0 : c = c₀
                · subst hcc0; exact hc0_fill ⟨w, hw_sub⟩
                · exact absurd rfl
                    (hv c (Finset.mem_erase.mpr ⟨hcc0, Finset.mem_univ c⟩) ⟨w, hw_sub⟩))
      refine hcomb.mono ?_
      have hXle : #X₀ ≤ #X0 := Finset.card_image_le
      have hEle : #E₀ ≤ #E0 := Finset.card_image_le
      have hsum_er : (d c₀).b_half + ∑ c ∈ Finset.univ.erase c₀, (d c).b_half = S_H :=
        Finset.add_sum_erase Finset.univ (fun c : ↥Nr ↦ (d c).b_half) (Finset.mem_univ c₀)
      have hle := (d c₀).le_free
      dsimp only [Nr, S_H] at hsum_er ⊢
      omega
    -- 4. Free-cover via two distinct children c₁, c₂ (cost S_H + p c₁ + p c₂)
    have hcov_free_pair : ∀ (c₁ c₂ : ↥Nr), c₁ ≠ c₂ →
        HasTwoCover T S
          (S_H + ((d c₁).b_free - (d c₁).b_half) + ((d c₂).b_free - (d c₂).b_half)) := by
      intro c₁ c₂ hne
      obtain ⟨X1, E1, hE1, hcl1, hcost1⟩ := (hasTwoCover_iff _ _ _).mp (d c₁).cov_free
      obtain ⟨X2, E2, hE2, hcl2, hcost2⟩ := (hasTwoCover_iff _ _ _).mp (d c₂).cov_free
      let X₀ := X1.image (embSub c₁) ∪ X2.image (embSub c₂)
      let E₀ := E1.image (Prod.map (embSub c₁) (embSub c₁)) ∪
        E2.image (Prod.map (embSub c₂) (embSub c₂))
      set A₀ := S ∪ X₀ ∪ E₀.biUnion fun e ↦ {e.1, e.2}
      have hfill1 : ∀ u : ↥(subVerts T r c₁.1), embSub c₁ u ∈ twoClosure T A₀ :=
        forall_mem_twoClosure_of_hom_inj (embSub c₁) Subtype.val_injective hcl1 fun u hu ↦ by
          simp only [Finset.mem_union, Finset.mem_biUnion] at hu
          rcases hu with (huS | huX) | ⟨e₀, he₀, hue⟩
          · exact subset_twoClosure _ _ (Finset.mem_union_left _
              (Finset.mem_union_left _ (Finset.mem_filter.mp huS).2))
          · exact subset_twoClosure _ _ (Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_union_left _ (Finset.mem_image_of_mem _ huX))))
          · have hue' : u = e₀.1 ∨ u = e₀.2 := by simpa using hue
            refine subset_twoClosure _ _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
              ⟨(embSub c₁ e₀.1, embSub c₁ e₀.2),
                Finset.mem_union_left _ (Finset.mem_image.mpr ⟨e₀, he₀, rfl⟩), ?_⟩))
            rcases hue' with rfl | rfl <;> simp
      have hfill2 : ∀ u : ↥(subVerts T r c₂.1), embSub c₂ u ∈ twoClosure T A₀ :=
        forall_mem_twoClosure_of_hom_inj (embSub c₂) Subtype.val_injective hcl2 fun u hu ↦ by
          simp only [Finset.mem_union, Finset.mem_biUnion] at hu
          rcases hu with (huS | huX) | ⟨e₀, he₀, hue⟩
          · exact subset_twoClosure _ _ (Finset.mem_union_left _
              (Finset.mem_union_left _ (Finset.mem_filter.mp huS).2))
          · exact subset_twoClosure _ _ (Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_union_right _ (Finset.mem_image_of_mem _ huX))))
          · have hue' : u = e₀.1 ∨ u = e₀.2 := by simpa using hue
            refine subset_twoClosure _ _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
              ⟨(embSub c₂ e₀.1, embSub c₂ e₀.2),
                Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e₀, he₀, rfl⟩), ?_⟩))
            rcases hue' with rfl | rfl <;> simp
      have hr_cl : r ∈ twoClosure T A₀ := by
        by_contra hr_not
        have hne_val : c₁.1 ≠ c₂.1 := fun h ↦ hne (Subtype.ext h)
        exact hne_val ((isTwoClosed_def _ _).mp (isTwoClosed_twoClosure T A₀) r hr_not
          c₁.1 (hfill1 (cr c₁)) c₂.1 (hfill2 (cr c₂))
          ((T.mem_neighborFinset r c₁.1).mp c₁.2) ((T.mem_neighborFinset r c₂.1).mp c₂.2))
      have hcomb := hasTwoCover_combine_half_rest (T := T) (r := r) (G := T) (S_G := S)
        (r_G := r) (D := (Finset.univ.erase c₁).erase c₂) (f := embPar)
        (fun c ↦ embParHom_injective T r c) (fun _ ↦ rfl) (Sc := Sc)
        (fun c z hz ↦ (Finset.mem_filter.mp hz).2)
        (b := fun c ↦ (d c).b_half) (fun c _ ↦ (d c).cov_half) X₀ E₀
        (fun e he ↦ by
          rcases Finset.mem_union.mp he with h1 | h2
          · obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_image.mp h1; exact (embSub c₁).map_rel (hE1 e₀ he₀)
          · obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_image.mp h2; exact (embSub c₂).map_rel (hE2 e₀ he₀))
        hr_cl (fun w hw ↦ by
          by_cases hwr : w = r
          · exact hwr ▸ hr_cl
          · obtain ⟨c0, ⟨hc0, hw_sub⟩, -⟩ := exists_unique_subVerts T hT r hwr
            let c : ↥Nr := ⟨c0, hc0⟩
            by_cases hc1 : c = c₁
            · subst hc1; exact hfill1 ⟨w, hw_sub⟩
            · by_cases hc2 : c = c₂
              · subst hc2; exact hfill2 ⟨w, hw_sub⟩
              · exact absurd rfl (hw c (Finset.mem_erase.mpr
                  ⟨hc2, Finset.mem_erase.mpr ⟨hc1, Finset.mem_univ c⟩⟩) ⟨w, hw_sub⟩))
      refine hcomb.mono ?_
      have hXle : #X₀ ≤ #X1 + #X2 :=
        (Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le Finset.card_image_le)
      have hEle : #E₀ ≤ #E1 + #E2 :=
        (Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le Finset.card_image_le)
      have h1 := Finset.add_sum_erase Finset.univ (fun c : ↥Nr ↦ (d c).b_half) (Finset.mem_univ c₁)
      have h2 := Finset.add_sum_erase (Finset.univ.erase c₁) (fun c : ↥Nr ↦ (d c).b_half)
        (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ c₂⟩)
      have hle1 := (d c₁).le_free; have hle2 := (d c₂).le_free
      dsimp only [Nr, S_H] at h1 h2 ⊢
      omega
    -- 5. Free-cover via edge (r, c₀) + in-cover of c₀ (when q c₀ = 2)
    have hcov_free_edge : ∀ c₀ : ↥Nr, (d c₀).b_half = (d c₀).b_in + 2 →
        HasTwoCover T S (S_H + 1) := by
      intro c₀ hq2
      obtain ⟨X0, E0, hE0, hcl0, hcost0⟩ := (hasTwoCover_iff _ _ _).mp (d c₀).cov_in
      let X₀ := X0.image (embSub c₀)
      let E₀ := insert (r, c₀.1) (E0.image (Prod.map (embSub c₀) (embSub c₀)))
      set A₀ := S ∪ X₀ ∪ E₀.biUnion fun e ↦ {e.1, e.2}
      have hr_cl : r ∈ twoClosure T A₀ := subset_twoClosure T A₀ (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨(r, c₀.1), Finset.mem_insert_self _ _, by simp⟩))
      have hc0_cl : c₀.1 ∈ twoClosure T A₀ := subset_twoClosure T A₀ (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨(r, c₀.1), Finset.mem_insert_self _ _, by simp⟩))
      have hfill0 : ∀ u : ↥(subVerts T r c₀.1), embSub c₀ u ∈ twoClosure T A₀ :=
        forall_mem_twoClosure_of_hom_inj (embSub c₀) Subtype.val_injective hcl0 fun u hu ↦ by
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_biUnion] at hu
          rcases hu with ((rfl | huS) | huX) | ⟨e₀, he₀, hue⟩
          · exact hc0_cl
          · exact subset_twoClosure _ _ (Finset.mem_union_left _
              (Finset.mem_union_left _ (Finset.mem_filter.mp huS).2))
          · exact subset_twoClosure _ _ (Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_image_of_mem _ huX)))
          · have hue' : u = e₀.1 ∨ u = e₀.2 := by simpa using hue
            refine subset_twoClosure _ _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
              ⟨(embSub c₀ e₀.1, embSub c₀ e₀.2),
                Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨e₀, he₀, rfl⟩), ?_⟩))
            rcases hue' with rfl | rfl <;> simp
      have hcomb := hasTwoCover_combine_half_rest (T := T) (r := r) (G := T) (S_G := S)
        (r_G := r) (D := Finset.univ.erase c₀) (f := embPar)
        (fun c ↦ embParHom_injective T r c) (fun _ ↦ rfl) (Sc := Sc)
        (fun c z hz ↦ (Finset.mem_filter.mp hz).2)
        (b := fun c ↦ (d c).b_half) (fun c _ ↦ (d c).cov_half) X₀ E₀
        (fun e he ↦ by
          rcases Finset.mem_insert.mp he with rfl | he'
          · exact (T.mem_neighborFinset r c₀.1).mp c₀.2
          · obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_image.mp he'
            exact (embSub c₀).map_rel (hE0 e₀ he₀))
        hr_cl (fun w hw ↦ by
          by_cases hwr : w = r
          · exact hwr ▸ hr_cl
          · obtain ⟨c1, ⟨hc1, hw_sub⟩, -⟩ := exists_unique_subVerts T hT r hwr
            let c : ↥Nr := ⟨c1, hc1⟩
            by_cases hcc0 : c = c₀
            · subst hcc0; exact hfill0 ⟨w, hw_sub⟩
            · exact absurd rfl
                (hw c (Finset.mem_erase.mpr ⟨hcc0, Finset.mem_univ c⟩) ⟨w, hw_sub⟩))
      refine hcomb.mono ?_
      have hXle : #X₀ ≤ #X0 := Finset.card_image_le
      have hEle : #E₀ ≤ #E0 + 1 :=
        (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_image_le 1)
      have hsum_er := Finset.add_sum_erase Finset.univ (fun c : ↥Nr ↦ (d c).b_half)
        (Finset.mem_univ c₀)
      dsimp only [Nr, S_H] at hsum_er ⊢
      omega
    -- Build H_in = glueChild T r true (fun c ↦ (d c).H_half)
    let H_in : Finset W := glueChild T r true fun c ↦ (d c).H_half
    have hr_in : r ∈ H_in := (mem_glueChild_root T r true _).mpr rfl
    have hsub_in : insert r S ⊆ H_in := by
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hwS
      · exact hr_in
      · by_cases hwr : w = r
        · exact hwr ▸ hr_in
        · obtain ⟨c0, ⟨hc0, hw_sub⟩, -⟩ := exists_unique_subVerts T hT r hwr
          let c : ↥Nr := ⟨c0, hc0⟩
          exact (mem_glueChild_subVerts T hT r true _ c ⟨w, hw_sub⟩).mpr
            ((d c).sub_half (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwS⟩))
    obtain ⟨hcl_in, hsc_in_eq⟩ := score2_decomp_glue_true T hT r (fun c ↦ (d c).H_half)
      (fun c ↦ (d c).cl_half)
    have hsc_in : S_H ≤ score2 T H_in := hsc_in_eq ▸ Finset.sum_le_sum fun c _ ↦ (d c).sc_half
    -- Case 1: r ∈ S
    by_cases hrS : r ∈ S
    · have hS_ins : insert r S = S := Finset.insert_eq_of_mem hrS
      have hcov_in' : HasTwoCover T S S_H := hS_ins ▸ hcov_in
      exact ⟨{
        b_in := S_H, b_half := S_H, b_free := S_H
        H_in := H_in, H_half := H_in, H_free := H_in
        le_half := le_rfl, le_free := le_rfl, free_le := by omega
        gap_one := fun h ↦ by omega
        cov_in := hcov_in, cov_half := hasTwoCover_lift_addParent hcov_in', cov_free := hcov_in'
        sub_in := hsub_in, cl_in := hcl_in, sc_in := hsc_in
        sub_half := (Finset.subset_insert r S).trans hsub_in
        cl_half := (isTwoClosed_addParent_iff T r H_in).mpr ⟨hcl_in, fun h ↦ absurd hr_in h⟩
        sc_half := by rw [score2_addParent_eq_of_mem T r hr_in hcl_in]; exact hsc_in
        sub_free := (Finset.subset_insert r S).trans hsub_in
        cl_free := hcl_in, sc_free := hsc_in
        q2 := fun h ↦ by omega, p1 := fun h ↦ by omega, p2 := fun h ↦ by omega }⟩
    -- Case 2: r ∉ S
    · let p (c : ↥Nr) : ℕ := (d c).b_free - (d c).b_half
      let q (c : ↥Nr) : ℕ := (d c).b_half - (d c).b_in
      have hpq_le (c : ↥Nr) : p c + q c ≤ 2 := by
        dsimp only [p, q]
        have := (d c).le_half; have := (d c).le_free; have := (d c).free_le; omega
      have hq1_p1 (c : ↥Nr) : q c = 1 → p c = 1 := fun hq1 ↦ by
        dsimp only [p, q] at hq1 ⊢
        have := (d c).le_half; have := (d c).le_free; have := (d c).gap_one (by omega); omega
      have hglue_sub : ∀ (F : ∀ c : ↥Nr, Finset ↥(subVerts T r c.1)),
          (∀ c, Sc c ⊆ F c) → S ⊆ glueChild T r false F := by
        intro F hF w hw
        have hwr : w ≠ r := fun h ↦ hrS (h ▸ hw)
        obtain ⟨c0, ⟨hc0, hw_sub⟩, -⟩ := exists_unique_subVerts T hT r hwr
        let c : ↥Nr := ⟨c0, hc0⟩
        exact (mem_glueChild_subVerts T hT r false F c ⟨w, hw_sub⟩).mpr
          (hF c (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩))
      by_cases hex0 : ∃ c : ↥Nr, p c = 0
      · -- Subcase 2A: b_half = S_H, H_half = H_in
        obtain ⟨c₀, hc₀_p0⟩ := hex0
        have hcov_half : HasTwoCover (addParent T r) (insert none (S.image some)) S_H := by
          have := hcov_half_via c₀; simpa [p, hc₀_p0] using this
        have hcl_half : IsTwoClosed (addParent T r) (insert none (H_in.image some)) :=
          (isTwoClosed_addParent_iff T r H_in).mpr ⟨hcl_in, fun h ↦ absurd hr_in h⟩
        have hsc_half : S_H ≤ score2 (addParent T r) (insert none (H_in.image some)) := by
          rw [score2_addParent_eq_of_mem T r hr_in hcl_in]; exact hsc_in
        by_cases hpair0 : ∃ c₁ c₂ : ↥Nr, c₁ ≠ c₂ ∧ p c₁ = 0 ∧ p c₂ = 0
        · -- δ_free = 0
          obtain ⟨c₁, c₂, hne, hp1, hp2⟩ := hpair0
          have hcov_free : HasTwoCover T S S_H := by
            have := hcov_free_pair c₁ c₂ hne; simpa [p, hp1, hp2] using this
          exact ⟨{
            b_in := S_H, b_half := S_H, b_free := S_H
            H_in := H_in, H_half := H_in, H_free := H_in
            le_half := le_rfl, le_free := le_rfl, free_le := by omega
            gap_one := fun h ↦ by omega
            cov_in := hcov_in, cov_half := hcov_half, cov_free := hcov_free
            sub_in := hsub_in, cl_in := hcl_in, sc_in := hsc_in
            sub_half := (Finset.subset_insert r S).trans hsub_in
            cl_half := hcl_half, sc_half := hsc_half
            sub_free := (Finset.subset_insert r S).trans hsub_in
            cl_free := hcl_in, sc_free := hsc_in
            q2 := fun h ↦ by omega, p1 := fun h ↦ by omega, p2 := fun h ↦ by omega }⟩
        · have hother_p_pos : ∀ c : ↥Nr, c ≠ c₀ → (d c).b_half < (d c).b_free := by
            intro c hne
            have hpc0 : p c ≠ 0 := fun h ↦ hpair0 ⟨c₀, c, hne.symm, hc₀_p0, h⟩
            dsimp only [p] at hpc0
            have := (d c).le_free; omega
          by_cases hq2_c0 : q c₀ = 2
          · -- δ_free = 1 via q c₀ = 2
            have hq2_eq : (d c₀).b_half = (d c₀).b_in + 2 := by
              dsimp only [q] at hq2_c0; have := (d c₀).le_half; omega
            have hcov_free : HasTwoCover T S (S_H + 1) := hcov_free_edge c₀ hq2_eq
            let F (c : ↥Nr) : Finset ↥(subVerts T r c.1) :=
              if h : c = c₀ then h ▸ (d c₀).H_half else (d c).H_free
            have hF_c0 : F c₀ = (d c₀).H_half := by simp [F]
            have hF_ne : ∀ {c : ↥Nr}, c ≠ c₀ → F c = (d c).H_free := fun h ↦ by simp [F, h]
            have hc0_q2 := (d c₀).q2 hq2_eq
            have hall_open : ∀ c : ↥Nr, cr c ∉ F c := fun c ↦ by
              by_cases hcc0 : c = c₀
              · subst c; rw [hF_c0]; exact hc0_q2.1
              · rw [hF_ne hcc0]; exact dp_p_pos_notMem (d c) (hother_p_pos c hcc0)
            have hr_le : #(Finset.univ.filter fun c : ↥Nr ↦ cr c ∈ F c) ≤ 1 := by
              have hempty : Finset.univ.filter (fun c : ↥Nr ↦ cr c ∈ F c) = ∅ :=
                Finset.filter_eq_empty_iff.mpr fun c _ ↦ hall_open c
              rw [hempty, Finset.card_empty]; exact Nat.zero_le 1
            have hcl_F : ∀ c : ↥Nr, IsTwoClosed (Tc c) (F c) := fun c ↦ by
              by_cases hcc0 : c = c₀
              · subst c; rw [hF_c0]
                exact ((isTwoClosed_addParent_iff _ _ _).mp (d c₀).cl_half).1
              · rw [hF_ne hcc0]; exact (d c).cl_free
            obtain ⟨hcl_f, hfree_f, hother_f⟩ := score2_decomp_glue_false T hT r F hr_le hcl_F
            have hr_nf : r ∉ glueChild T r false F := by simp [mem_glueChild_root]
            have hfree_f' : freeCount T (glueChild T r false F)
                ((T.induce ((glueChild T r false F : Set W)ᶜ)).connectedComponentMk ⟨r, hr_nf⟩) =
                1 + ∑ c : ↥Nr, freeCount (Tc c) (F c)
                  (((Tc c).induce ((F c : Set _)ᶜ)).connectedComponentMk ⟨cr c, hall_open c⟩) := by
              rw [hfree_f]
              congr 1
              · split_ifs with h
                · rfl
                · exact absurd hall_open h
              · refine Finset.sum_congr rfl fun c _ ↦ ?_
                split_ifs with h
                · exact absurd h (hall_open c)
                · rfl
            have hother_f' : otherScore2 T (glueChild T r false F) hr_nf =
                ∑ c : ↥Nr, otherScore2 (Tc c) (F c) (hall_open c) := by
              rw [hother_f]
              refine Finset.sum_congr rfl fun c _ ↦ ?_
              split_ifs with h
              · exact absurd h (hall_open c)
              · rfl
            have hsub_f : S ⊆ glueChild T r false F := hglue_sub F fun c ↦ by
              by_cases hcc0 : c = c₀
              · subst c; rw [hF_c0]; exact (d c₀).sub_half
              · rw [hF_ne hcc0]; exact (d c).sub_free
            have hsc_c0 := score2_addParent_eq_of_notMem (Tc c₀) (cr c₀) hc0_q2.1 (d c₀).cl_half
            have hfree_ge2 : 2 ≤ freeCount T (glueChild T r false F)
                ((T.induce ((glueChild T r false F : Set W)ᶜ)).connectedComponentMk
                  ⟨r, hr_nf⟩) := by
              rw [hfree_f']
              have hterm : freeCount (Tc c₀) (F c₀)
                  (((Tc c₀).induce ((F c₀ : Set _)ᶜ)).connectedComponentMk
                    ⟨cr c₀, hall_open c₀⟩) ≤ _ :=
                Finset.single_le_sum (f := fun c : ↥Nr ↦
                  freeCount (Tc c) (F c)
                    (((Tc c).induce ((F c : Set _)ᶜ)).connectedComponentMk ⟨cr c, hall_open c⟩))
                  (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ c₀)
              have hu0 : 1 ≤ freeCount (Tc c₀) (F c₀)
                  (((Tc c₀).induce ((F c₀ : Set _)ᶜ)).connectedComponentMk
                    ⟨cr c₀, hall_open c₀⟩) := by
                rw [freeCount_congr_set (Tc c₀) hF_c0 (hall_open c₀) hc0_q2.1]
                exact hsc_c0.1
              omega
            have hsc_f : S_H + 1 ≤ score2 T (glueChild T r false F) := by
              rw [score2_eq_otherScore2_add T hcl_f hr_nf, hother_f', hfree_f']
              have hsum_le : S_H ≤ (∑ c : ↥Nr, otherScore2 (Tc c) (F c) (hall_open c)) +
                  (∑ c : ↥Nr, freeCount (Tc c) (F c)
                    (((Tc c).induce ((F c : Set _)ᶜ)).connectedComponentMk
                      ⟨cr c, hall_open c⟩)) + 1 := by
                dsimp only [S_H]
                rw [← Finset.sum_add_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ c₀),
                  ← Finset.add_sum_erase _ _ (Finset.mem_univ c₀)]
                have h0 : (d c₀).b_half ≤ otherScore2 (Tc c₀) (F c₀) (hall_open c₀) +
                    freeCount (Tc c₀) (F c₀)
                      (((Tc c₀).induce ((F c₀ : Set _)ᶜ)).connectedComponentMk
                        ⟨cr c₀, hall_open c₀⟩) + 1 := by
                  rw [otherScore2_congr_set (Tc c₀) hF_c0 (hall_open c₀) hc0_q2.1,
                    freeCount_congr_set (Tc c₀) hF_c0 (hall_open c₀) hc0_q2.1]
                  have hsc0 := (d c₀).sc_half
                  rw [hsc_c0.2] at hsc0
                  have h1 := hsc_c0.1
                  omega
                have hrest : ∑ c ∈ Finset.univ.erase c₀, (d c).b_half ≤
                    ∑ c ∈ Finset.univ.erase c₀, (otherScore2 (Tc c) (F c) (hall_open c) +
                      freeCount (Tc c) (F c)
                        (((Tc c).induce ((F c : Set _)ᶜ)).connectedComponentMk
                          ⟨cr c, hall_open c⟩)) := by
                  refine Finset.sum_le_sum fun c hc ↦ ?_
                  have hne := Finset.ne_of_mem_erase hc
                  have hopen' := dp_p_pos_notMem (d c) (hother_p_pos c hne)
                  rw [otherScore2_congr_set (Tc c) (hF_ne hne) (hall_open c) hopen',
                    freeCount_congr_set (Tc c) (hF_ne hne) (hall_open c) hopen']
                  exact dp_p_pos_bound (d c) (hother_p_pos c hne)
                omega
              omega
            exact ⟨{
              b_in := S_H, b_half := S_H, b_free := S_H + 1
              H_in := H_in, H_half := H_in, H_free := glueChild T r false F
              le_half := le_rfl, le_free := by omega, free_le := by omega
              gap_one := fun h ↦ by omega
              cov_in := hcov_in, cov_half := hcov_half, cov_free := hcov_free
              sub_in := hsub_in, cl_in := hcl_in, sc_in := hsc_in
              sub_half := (Finset.subset_insert r S).trans hsub_in
              cl_half := hcl_half, sc_half := hsc_half
              sub_free := hsub_f, cl_free := hcl_f, sc_free := hsc_f
              q2 := fun h ↦ by omega
              p1 := fun _ ↦ ⟨hr_nf, hfree_ge2⟩
              p2 := fun h ↦ by omega }⟩
          · -- q c₀ = 0, so b_in c₀ = b_half c₀
            have hq0_c0 : (d c₀).b_in = (d c₀).b_half := by
              have h1 := hpq_le c₀; have h2 := hq1_p1 c₀; have h3 := (d c₀).le_half
              dsimp only [p, q] at h1 h2 hc₀_p0 hq2_c0
              omega
            let F (c : ↥Nr) : Finset ↥(subVerts T r c.1) :=
              if h : c = c₀ then h ▸ (d c₀).H_in else (d c).H_free
            have hF_c0 : F c₀ = (d c₀).H_in := by simp [F]
            have hF_ne : ∀ {c : ↥Nr}, c ≠ c₀ → F c = (d c).H_free := fun h ↦ by simp [F, h]
            have hc0_in : cr c₀ ∈ F c₀ := by
              rw [hF_c0]; exact (d c₀).sub_in (Finset.mem_insert_self _ _)
            have hc_open : ∀ {c : ↥Nr}, c ≠ c₀ → cr c ∉ F c := fun h ↦ by
              rw [hF_ne h]; exact dp_p_pos_notMem (d _) (hother_p_pos _ h)
            have hr_le : #(Finset.univ.filter fun c : ↥Nr ↦ cr c ∈ F c) ≤ 1 := by
              refine Finset.card_le_one.mpr fun a ha b hb ↦ ?_
              have ha' : a = c₀ := by_contra fun hne ↦ hc_open hne (Finset.mem_filter.mp ha).2
              have hb' : b = c₀ := by_contra fun hne ↦ hc_open hne (Finset.mem_filter.mp hb).2
              exact ha'.trans hb'.symm
            have hcl_F : ∀ c : ↥Nr, IsTwoClosed (Tc c) (F c) := fun c ↦ by
              by_cases hcc0 : c = c₀
              · subst c; rw [hF_c0]; exact (d c₀).cl_in
              · rw [hF_ne hcc0]; exact (d c).cl_free
            obtain ⟨hcl_f, hfree_f, hother_f⟩ := score2_decomp_glue_false T hT r F hr_le hcl_F
            have hr_nf : r ∉ glueChild T r false F := by simp [mem_glueChild_root]
            have hsub_f : S ⊆ glueChild T r false F := hglue_sub F fun c ↦ by
              by_cases hcc0 : c = c₀
              · subst c; rw [hF_c0]; exact (Finset.subset_insert _ _).trans (d c₀).sub_in
              · rw [hF_ne hcc0]; exact (d c).sub_free
            have hnot_all : ¬∀ c : ↥Nr, cr c ∉ F c := fun hall ↦ hall c₀ hc0_in
            have hfree_f' : freeCount T (glueChild T r false F)
                ((T.induce ((glueChild T r false F : Set W)ᶜ)).connectedComponentMk ⟨r, hr_nf⟩) =
                ∑ c : ↥Nr, if hc : cr c ∉ F c then
                  freeCount (Tc c) (F c)
                    (((Tc c).induce ((F c : Set _)ᶜ)).connectedComponentMk ⟨cr c, hc⟩)
                else 0 := by
              rw [hfree_f]
              have h0 : (if ∀ c : ↥(T.neighborFinset r),
                  (⟨c.1, self_mem_subVerts T ((T.mem_neighborFinset r c.1).mp c.2)⟩ :
                    ↥(subVerts T r c.1)) ∉ F c then 1 else 0) = 0 := by
                split_ifs with h
                · exact absurd h hnot_all
                · rfl
              rw [h0, zero_add]
            have hother_f' : otherScore2 T (glueChild T r false F) hr_nf =
                ∑ c : ↥Nr, if hc : cr c ∉ F c then otherScore2 (Tc c) (F c) hc
                  else score2 (Tc c) (F c) := hother_f
            by_cases hex1 : ∃ c₁ : ↥Nr, c₁ ≠ c₀ ∧ p c₁ = 1
            · -- δ_free = 1 via p c₀ = 0, p c₁ = 1
              obtain ⟨c₁, hne1, hp1⟩ := hex1
              have hcov_free : HasTwoCover T S (S_H + 1) := by
                have := hcov_free_pair c₀ c₁ hne1.symm; simpa [p, hc₀_p0, hp1] using this
              have hp1_eq : (d c₁).b_free = (d c₁).b_half + 1 := by
                dsimp only [p] at hp1; have := (d c₁).le_free; omega
              have hfree_ge2 : 2 ≤ freeCount T (glueChild T r false F)
                  ((T.induce ((glueChild T r false F : Set W)ᶜ)).connectedComponentMk
                    ⟨r, hr_nf⟩) := by
                rw [hfree_f']
                have hterm : freeCount (Tc c₁) (F c₁)
                    (((Tc c₁).induce ((F c₁ : Set _)ᶜ)).connectedComponentMk
                      ⟨cr c₁, hc_open hne1⟩) ≤ _ :=
                  (Finset.single_le_sum (f := fun c : ↥Nr ↦
                    if hc : cr c ∉ F c then
                      freeCount (Tc c) (F c)
                        (((Tc c).induce ((F c : Set _)ᶜ)).connectedComponentMk ⟨cr c, hc⟩)
                    else 0) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ c₁)).trans_eq' (by
                    simp [hc_open hne1])
                have hu1 : 2 ≤ freeCount (Tc c₁) (F c₁)
                    (((Tc c₁).induce ((F c₁ : Set _)ᶜ)).connectedComponentMk
                      ⟨cr c₁, hc_open hne1⟩) := by
                  rw [freeCount_congr_set (Tc c₁) (hF_ne hne1) (hc_open hne1)
                    ((d c₁).p1 hp1_eq).1]
                  exact ((d c₁).p1 hp1_eq).2
                omega
              have hsc_f : S_H + 1 ≤ score2 T (glueChild T r false F) := by
                rw [score2_eq_otherScore2_add T hcl_f hr_nf]
                have hle_sum : S_H ≤ otherScore2 T (glueChild T r false F) hr_nf +
                    freeCount T (glueChild T r false F)
                      ((T.induce ((glueChild T r false F : Set W)ᶜ)).connectedComponentMk
                        ⟨r, hr_nf⟩) := by
                  rw [hother_f', hfree_f']
                  dsimp only [S_H]
                  rw [← Finset.sum_add_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ c₀),
                    ← Finset.add_sum_erase _ _ (Finset.mem_univ c₀)]
                  have h0 : (d c₀).b_half ≤ score2 (Tc c₀) (F c₀) := by
                    rw [hF_c0, ← hq0_c0]; exact (d c₀).sc_in
                  have h0' : (d c₀).b_half ≤
                      (if hc : cr c₀ ∉ F c₀ then otherScore2 (Tc c₀) (F c₀) hc
                        else score2 (Tc c₀) (F c₀)) +
                      (if hc : cr c₀ ∉ F c₀ then
                        freeCount (Tc c₀) (F c₀)
                          (((Tc c₀).induce ((F c₀ : Set _)ᶜ)).connectedComponentMk ⟨cr c₀, hc⟩)
                       else 0) := by
                    rw [dite_eq_right (not_not.mpr hc0_in), dite_eq_right (not_not.mpr hc0_in),
                      add_zero]
                    exact h0
                  have hrest : ∑ c ∈ Finset.univ.erase c₀, (d c).b_half ≤
                      ∑ c ∈ Finset.univ.erase c₀,
                        ((if hc : cr c ∉ F c then otherScore2 (Tc c) (F c) hc
                            else score2 (Tc c) (F c)) +
                         (if hc : cr c ∉ F c then
                           freeCount (Tc c) (F c)
                             (((Tc c).induce ((F c : Set _)ᶜ)).connectedComponentMk ⟨cr c, hc⟩)
                          else 0)) := by
                    refine Finset.sum_le_sum fun c hc ↦ ?_
                    have hne := Finset.ne_of_mem_erase hc
                    have hopen := hc_open hne
                    have hopen' := dp_p_pos_notMem (d c) (hother_p_pos c hne)
                    rw [dite_eq_left hopen, dite_eq_left hopen,
                      otherScore2_congr_set (Tc c) (hF_ne hne) hopen hopen',
                      freeCount_congr_set (Tc c) (hF_ne hne) hopen hopen']
                    exact dp_p_pos_bound (d c) (hother_p_pos c hne)
                  omega
                omega
              exact ⟨{
                b_in := S_H, b_half := S_H, b_free := S_H + 1
                H_in := H_in, H_half := H_in, H_free := glueChild T r false F
                le_half := le_rfl, le_free := by omega, free_le := by omega
                gap_one := fun h ↦ by omega
                cov_in := hcov_in, cov_half := hcov_half, cov_free := hcov_free
                sub_in := hsub_in, cl_in := hcl_in, sc_in := hsc_in
                sub_half := (Finset.subset_insert r S).trans hsub_in
                cl_half := hcl_half, sc_half := hsc_half
                sub_free := hsub_f, cl_free := hcl_f, sc_free := hsc_f
                q2 := fun h ↦ by omega
                p1 := fun _ ↦ ⟨hr_nf, hfree_ge2⟩
                p2 := fun h ↦ by omega }⟩
            · -- δ_free = 2: ∀ c ≠ c₀, p c = 2
              have hcov_free : HasTwoCover T S (S_H + 2) := hasTwoCover_of_insert_vertex hcov_in
              have hsc_f : S_H + 2 ≤ score2 T (glueChild T r false F) := by
                rw [score2_eq_otherScore2_add T hcl_f hr_nf, hother_f', hfree_f']
                dsimp only [S_H]
                rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c₀),
                  ← Finset.add_sum_erase _ _ (Finset.mem_univ c₀),
                  ← Finset.add_sum_erase _ (fun c : ↥Nr ↦
                    if hc : cr c ∉ F c then
                      freeCount (Tc c) (F c)
                        (((Tc c).induce ((F c : Set _)ᶜ)).connectedComponentMk ⟨cr c, hc⟩)
                    else 0) (Finset.mem_univ c₀)]
                have hc0_other : (if hc : cr c₀ ∉ F c₀ then otherScore2 (Tc c₀) (F c₀) hc
                    else score2 (Tc c₀) (F c₀)) = score2 (Tc c₀) (F c₀) :=
                  dite_eq_right (not_not.mpr hc0_in)
                have hc0_free : (if hc : cr c₀ ∉ F c₀ then
                    freeCount (Tc c₀) (F c₀)
                      (((Tc c₀).induce ((F c₀ : Set _)ᶜ)).connectedComponentMk ⟨cr c₀, hc⟩)
                    else 0) = 0 :=
                  dite_eq_right (not_not.mpr hc0_in)
                rw [hc0_other, hc0_free, zero_add]
                have h0 : (d c₀).b_half ≤ score2 (Tc c₀) (F c₀) := by
                  rw [hF_c0, ← hq0_c0]; exact (d c₀).sc_in
                have hrest := sum_p_eq_two_bound (Finset.univ.erase c₀)
                  (fun c ↦ (d c).b_half)
                  (fun c ↦ if hc : cr c ∉ F c then otherScore2 (Tc c) (F c) hc
                    else score2 (Tc c) (F c))
                  (fun c ↦ if hc : cr c ∉ F c then
                    freeCount (Tc c) (F c)
                      (((Tc c).induce ((F c : Set _)ᶜ)).connectedComponentMk ⟨cr c, hc⟩)
                    else 0)
                  (fun c hc ↦ by
                    have hne := Finset.ne_of_mem_erase hc
                    have hp2 : (d c).b_free = (d c).b_half + 2 := by
                      have h1 := hother_p_pos c hne
                      have h2 : p c ≠ 1 := fun h ↦ hex1 ⟨c, hne, h⟩
                      have h3 := hpq_le c
                      dsimp only [p, q] at h2 h3
                      omega
                    have hopen := hc_open hne
                    have hopen' := dp_p_pos_notMem (d c) (hother_p_pos c hne)
                    rw [dite_eq_left hopen, dite_eq_left hopen,
                      otherScore2_congr_set (Tc c) (hF_ne hne) hopen hopen',
                      freeCount_congr_set (Tc c) (hF_ne hne) hopen hopen']
                    have hsc_c := (d c).sc_free
                    rw [score2_eq_otherScore2_add (Tc c) (d c).cl_free hopen'] at hsc_c
                    omega)
                omega
              exact ⟨{
                b_in := S_H, b_half := S_H, b_free := S_H + 2
                H_in := H_in, H_half := H_in, H_free := glueChild T r false F
                le_half := le_rfl, le_free := by omega, free_le := by omega
                gap_one := fun h ↦ by omega
                cov_in := hcov_in, cov_half := hcov_half, cov_free := hcov_free
                sub_in := hsub_in, cl_in := hcl_in, sc_in := hsc_in
                sub_half := (Finset.subset_insert r S).trans hsub_in
                cl_half := hcl_half, sc_half := hsc_half
                sub_free := hsub_f, cl_free := hcl_f, sc_free := hsc_f
                q2 := fun h ↦ by omega, p1 := fun h ↦ by omega
                p2 := fun _ ↦ hr_nf }⟩
      · -- Subcase 2B: ∀ c, p c ≥ 1
        have hall_p_pos : ∀ c : ↥Nr, (d c).b_half < (d c).b_free := fun c ↦ by
          have hne0 : p c ≠ 0 := fun h ↦ hex0 ⟨c, h⟩
          dsimp only [p] at hne0
          have := (d c).le_free; omega
        exact dp_step_all_p_pos T hT r S d H_in hcov_in hcov_half_plus2 hcov_half_via hsub_in
          hcl_in hsc_in hglue_sub hall_p_pos

/-- Every finite tree `T` and pinned set `S` admits a 2-cover of cost `alpha2 T S`. -/
theorem exists_hasTwoCover_alpha2 {W : Type*} [Fintype W] (T : SimpleGraph W)
    (hT : T.IsTree) (S : Finset W) : HasTwoCover T S (alpha2 T S) := by
  classical
  let r : W := hT.connected.nonempty.some
  let d := (exists_rootDPData_aux (Fintype.card W) T hT rfl r S).some
  exact d.cov_free.mono (d.sc_free.trans (score2_le_alpha2 T d.sub_free d.cl_free))

/-- Universal non-asymptotic $K_{2,t}$-free pinned-embedding upper bound for every finite tree `T`
and pinned set `S`: `pinnedCopyCount T S G x ≤ C * |V(G)|^(alpha2 T S / 2)`. -/
theorem pinnedCopyCount_le_of_isTree_alpha2 {W : Type*} [Fintype W] (T : SimpleGraph W)
    (hT : T.IsTree) (S : Finset W) {t : ℕ} (ht : 2 ≤ t) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {V : Type*} [Fintype V] (G : SimpleGraph V),
      (completeBipartiteGraph (Fin 2) (Fin t)).Free G →
      ∀ x : W → V, (pinnedCopyCount T S G x : ℝ) ≤
        C * (Fintype.card V : ℝ) ^ ((alpha2 T S : ℝ) / 2) := by
  have : Nonempty W := hT.connected.nonempty
  have hcov := exists_hasTwoCover_alpha2 T hT S
  have ht1 : (0 : ℝ) ≤ (t : ℝ) - 1 := by
    linarith [show (2 : ℝ) ≤ t from Nat.cast_le.mpr ht]
  refine ⟨((t : ℝ) - 1) ^ Fintype.card W * (Real.sqrt ((t : ℝ) - 1) + 1) ^ alpha2 T S,
    by positivity, fun G hfree x ↦ ?_⟩
  exact pinnedCopyCount_le_of_hasTwoCover T S (alpha2 T S) hcov G ht hfree x

/-- Universal sharp generalized Turán upper bound for every finite tree `T` (`t ≥ 2`):
`ex(n, T, K_{2,t}) = O(n^(alpha2 T ∅ / 2))`. -/
theorem generalizedExtremalNumber_isTree_isBigO_alpha2 {W : Type*} [Fintype W]
    (T : SimpleGraph W) (hT : T.IsTree) {t : ℕ} (ht : 2 ≤ t) :
    (fun n : ℕ ↦ (generalizedExtremalNumber n T
        (completeBipartiteGraph (Fin 2) (Fin t)) : ℝ)) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ ((alpha2 T ∅ : ℝ) / 2)) := by
  obtain ⟨C, hC, hbound⟩ := pinnedCopyCount_le_of_isTree_alpha2 T hT ∅ ht
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hne_bot : completeBipartiteGraph (Fin 2) (Fin t) ≠ ⊥ := by
    intro h
    have hadj : (completeBipartiteGraph (Fin 2) (Fin t)).Adj (.inl 0) (.inr ⟨0, by omega⟩) := by
      simp [completeBipartiteGraph_adj]
    rw [h] at hadj; exact hadj
  obtain ⟨G, hG_free, hG_eq⟩ := exists_free_copyCount_eq_generalizedExtremalNumber (n := n)
    (H := T) ⟨⊥, free_bot hne_bot⟩
  rw [← hG_eq, Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
  have hcopy_le : G.copyCount T ≤ G.labelledCopyCount T := by
    rw [labelledCopyCount_eq_card_iso_mul_copyCount]
    have _ : Finite (T ≃g T) :=
      Finite.of_injective RelIso.toEquiv fun _ _ h ↦ by ext x; exact Equiv.congr_fun h x
    exact Nat.le_mul_of_pos_left _ Nat.card_pos
  have hx : G.labelledCopyCount T = pinnedCopyCount T ∅ G (fun _ ↦ (⟨0, hn⟩ : Fin n)) :=
    (pinnedCopyCount_empty T G _).symm
  have hle_r :
      (G.copyCount T : ℝ) ≤ (pinnedCopyCount T ∅ G (fun _ ↦ (⟨0, hn⟩ : Fin n)) : ℝ) := by
    rw [← hx]; exact Nat.cast_le.mpr hcopy_le
  refine hle_r.trans ?_
  simpa [Fintype.card_fin] using hbound G hG_free (fun _ ↦ (⟨0, hn⟩ : Fin n))

end TreeDP

end Papers.arxiv_2107_10610
