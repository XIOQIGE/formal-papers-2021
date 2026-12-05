module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nóra Gabriella Szőke, "Topological full
   groups of line-like minimal group actions are amenable", arXiv:2101.02042,
   https://arxiv.org/abs/2101.02042. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_02042.UbiquitousPatterns

/-!
# Stabilizer Translation Lemma (`le:stab`, Claims 3.19–3.22)

Formalization of the pattern-translation step in Section 3.3 (`le:stab`, Lemma 3.18,
Claims 3.19–3.22) of Szőke, *"Topological full groups of line-like minimal group actions are
amenable"* (`arXiv:2101.02042v1`), under standard Lean axioms:

- **Walk & local ball isomorphism helpers**: geodesic prefix/suffix decomposition, first entry
  along a walk, intermediate-value edge on a walk, and the pointed graph isomorphism
  `LocalBallIso` between `B_n(p)` and `B_n(z)` induced by `SameLocalAction S n F p z`.
- **Stabilizer translation lemma (`exists_translated_quasiHalfLine_invariant`, `le:stab`)**:
  constructing complementary cut sets `A⁺` and `A⁻`, proving `A⁻ = (A⁺)ᶜ`, boundary transport
  `∂A⁺ = h(∂Y)` and `∂A⁻ = h(∂Yᶜ)`, `F`-invariance of `A⁺` and `A⁻`, and infiniteness of both
  sets, yielding `Y_z ∈ {A⁺, A⁻}` with `∂Y_z ⊆ B_R(z)`, `+∞ ∈ Y_z`, `-∞ ∈ Y_zᶜ`, and
  `F ⊆ [[G ↷ Ω]]_{Y_z}`.
-/

public section

noncomputable section

open Set Function Filter
open scoped Pointwise

namespace Papers.arxiv_2101_02042

/-! ### 1. Graph Walk Helpers and Local Ball Isomorphism -/

section LocalBallIsoHelpers

private lemma dist_mem_support_le_length' {V : Type*} {Γ : SimpleGraph V} {a b u : V}
    (w : Γ.Walk a b) (hu : u ∈ w.support) :
    Γ.dist a u ≤ w.length ∧ Γ.dist u b ≤ w.length := by
  induction w with
  | nil =>
    rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hu
    subst hu; simp
  | @cons x y z hadj w' ih =>
    rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hu
    rcases hu with rfl | hu'
    · exact ⟨by simp, (SimpleGraph.dist_le (w'.cons hadj)).trans le_rfl⟩
    · obtain ⟨h1, h2⟩ := ih hu'
      have hxy : Γ.dist x y ≤ 1 := (SimpleGraph.dist_eq_one_iff_adj.mpr hadj).le
      have hxu : Γ.dist x u ≤ Γ.dist x y + Γ.dist y u := hadj.reachable.dist_triangle_left _
      rw [SimpleGraph.Walk.length_cons]
      exact ⟨by omega, h2.trans (Nat.le_succ _)⟩

private lemma walk_dist_getVert_le' {V : Type*} {Γ : SimpleGraph V} {x y : V}
    (w : Γ.Walk x y) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ w.length) :
    Γ.dist (w.getVert a) (w.getVert b) ≤ b - a := by
  induction w generalizing a b with
  | nil =>
    have ha : a = 0 := by simp only [SimpleGraph.Walk.length_nil] at hb; omega
    have hb0 : b = 0 := by simp only [SimpleGraph.Walk.length_nil] at hb; omega
    simp [ha, hb0]
  | @cons u v z hadj w' ih =>
    rcases a with _ | a' <;> rcases b with _ | b'
    · simp
    · rw [SimpleGraph.Walk.getVert_zero, SimpleGraph.Walk.getVert_cons_succ]
      rw [SimpleGraph.Walk.length_cons] at hb
      have hstep := ih (Nat.zero_le b') (Nat.succ_le_succ_iff.mp hb)
      rw [SimpleGraph.Walk.getVert_zero] at hstep
      have htri : Γ.dist u (w'.getVert b') ≤ Γ.dist u v + Γ.dist v (w'.getVert b') :=
        hadj.reachable.dist_triangle_left _
      have he : Γ.dist u v ≤ 1 := (SimpleGraph.dist_eq_one_iff_adj.mpr hadj).le
      omega
    · omega
    · rw [SimpleGraph.Walk.getVert_cons_succ, SimpleGraph.Walk.getVert_cons_succ]
      rw [SimpleGraph.Walk.length_cons] at hb
      simpa [Nat.succ_sub_succ_eq_sub] using
        ih (Nat.succ_le_succ_iff.mp hab) (Nat.succ_le_succ_iff.mp hb)

private lemma geodesicWalk_dist_getVert' {V : Type*} {Γ : SimpleGraph V} (hconn : Γ.Connected)
    {x y : V} {w : Γ.Walk x y} (hw : w.length = Γ.dist x y) {a b : ℕ} (ha : a ≤ w.length)
    (hb : b ≤ w.length) :
    Γ.dist (w.getVert a) (w.getVert b) = ((a : ℤ) - b).natAbs := by
  wlog hab : a ≤ b generalizing a b
  · rw [SimpleGraph.dist_comm, this hb ha (le_of_not_ge hab)]
    rw [show ((b : ℤ) - a) = -((a : ℤ) - b) by ring, Int.natAbs_neg]
  have h1 : Γ.dist x (w.getVert a) ≤ a := by
    simpa [SimpleGraph.Walk.getVert_zero] using walk_dist_getVert_le' w (Nat.zero_le a) ha
  have h2 : Γ.dist (w.getVert a) (w.getVert b) ≤ b - a := walk_dist_getVert_le' w hab hb
  have h3 : Γ.dist (w.getVert b) y ≤ w.length - b := by
    simpa [SimpleGraph.Walk.getVert_length] using walk_dist_getVert_le' w hb le_rfl
  have htri : Γ.dist x y ≤
      Γ.dist x (w.getVert a) + Γ.dist (w.getVert a) (w.getVert b) + Γ.dist (w.getVert b) y :=
    le_trans hconn.dist_triangle (Nat.add_le_add_right hconn.dist_triangle _)
  have heq : Γ.dist (w.getVert a) (w.getVert b) = b - a := by omega
  rw [heq]; omega

private lemma exists_prefix_walk_aux {V : Type*} {Γ : SimpleGraph V} {a b : V}
    (w : Γ.Walk a b) (k : ℕ) (hk : k ≤ w.length) (y : V) (hy : y = w.getVert k) :
    ∃ p : Γ.Walk a y, p.length = k ∧ ∀ v ∈ p.support, ∃ i ≤ k, v = w.getVert i := by
  induction w generalizing k y with
  | nil =>
    have hk0 : k = 0 := by simp only [SimpleGraph.Walk.length_nil] at hk; omega
    subst hk0
    rw [SimpleGraph.Walk.getVert_zero] at hy; subst hy
    refine ⟨SimpleGraph.Walk.nil, rfl, fun v hv ↦ ?_⟩
    rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hv
    exact ⟨0, le_rfl, by simp [hv]⟩
  | @cons u z b' hadj w' ih =>
    cases k with
    | zero =>
      rw [SimpleGraph.Walk.getVert_zero] at hy; subst hy
      refine ⟨SimpleGraph.Walk.nil, rfl, fun v hv ↦ ?_⟩
      rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hv
      exact ⟨0, le_rfl, by simp [hv]⟩
    | succ k' =>
      rw [SimpleGraph.Walk.length_cons] at hk
      rw [SimpleGraph.Walk.getVert_cons_succ] at hy
      obtain ⟨p', hp'_len, hp'_sup⟩ := ih k' (Nat.succ_le_succ_iff.mp hk) y hy
      refine ⟨p'.cons hadj, by rw [SimpleGraph.Walk.length_cons, hp'_len], fun v hv ↦ ?_⟩
      rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hv
      rcases hv with rfl | hv'
      · exact ⟨0, Nat.zero_le _, rfl⟩
      · obtain ⟨i, hi, rfl⟩ := hp'_sup v hv'
        exact ⟨i + 1, Nat.succ_le_succ hi, by simp⟩

private lemma exists_prefix_walk {V : Type*} {Γ : SimpleGraph V} {a b : V}
    (w : Γ.Walk a b) (k : ℕ) (hk : k ≤ w.length) :
    ∃ p : Γ.Walk a (w.getVert k), p.length = k ∧
      ∀ v ∈ p.support, ∃ i ≤ k, v = w.getVert i :=
  exists_prefix_walk_aux w k hk (w.getVert k) rfl

private lemma exists_suffix_walk_aux {V : Type*} {Γ : SimpleGraph V} {a b : V}
    (w : Γ.Walk a b) (k : ℕ) (hk : k ≤ w.length) (x : V) (hx : x = w.getVert k) :
    ∃ q : Γ.Walk x b, q.length = w.length - k ∧
      ∀ v ∈ q.support, ∃ i, k ≤ i ∧ i ≤ w.length ∧ v = w.getVert i := by
  induction w generalizing k x with
  | nil =>
    have hk0 : k = 0 := by simp only [SimpleGraph.Walk.length_nil] at hk; omega
    subst hk0
    rw [SimpleGraph.Walk.getVert_zero] at hx; subst hx
    refine ⟨SimpleGraph.Walk.nil, rfl, fun v hv ↦ ?_⟩
    rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hv
    exact ⟨0, le_rfl, le_rfl, by simp [hv]⟩
  | @cons u z b' hadj w' ih =>
    cases k with
    | zero =>
      rw [SimpleGraph.Walk.getVert_zero] at hx; subst hx
      refine ⟨w'.cons hadj, (Nat.sub_zero _).symm, fun v hv ↦ ?_⟩
      rw [SimpleGraph.Walk.mem_support_iff_exists_getVert] at hv
      obtain ⟨i, rfl, hi⟩ := hv
      exact ⟨i, Nat.zero_le _, hi, rfl⟩
    | succ k' =>
      rw [SimpleGraph.Walk.length_cons] at hk
      rw [SimpleGraph.Walk.getVert_cons_succ] at hx
      obtain ⟨q', hq'_len, hq'_sup⟩ := ih k' (Nat.succ_le_succ_iff.mp hk) x hx
      refine ⟨q', ?_, fun v hv ↦ ?_⟩
      · rw [SimpleGraph.Walk.length_cons, hq'_len, Nat.succ_sub_succ_eq_sub]
      · obtain ⟨i, hi1, hi2, rfl⟩ := hq'_sup v hv
        exact ⟨i + 1, Nat.succ_le_succ hi1, by rw [SimpleGraph.Walk.length_cons]; omega, by simp⟩

private lemma exists_suffix_walk {V : Type*} {Γ : SimpleGraph V} {a b : V}
    (w : Γ.Walk a b) (k : ℕ) (hk : k ≤ w.length) :
    ∃ q : Γ.Walk (w.getVert k) b, q.length = w.length - k ∧
      ∀ v ∈ q.support, ∃ i, k ≤ i ∧ i ≤ w.length ∧ v = w.getVert i :=
  exists_suffix_walk_aux w k hk (w.getVert k) rfl

private lemma exists_geodesic_prefix_walk {V : Type*} {Γ : SimpleGraph V} (hconn : Γ.Connected)
    {a b : V} (k : ℕ) (hk : k ≤ Γ.dist a b) :
    ∃ y : V, Γ.dist a y = k ∧ Γ.dist y b = Γ.dist a b - k ∧
      ∃ p : Γ.Walk a y, ∀ v ∈ p.support,
        Γ.dist a b - k ≤ Γ.dist b v ∧ Γ.dist b v ≤ Γ.dist a b := by
  obtain ⟨w, hw⟩ := hconn.exists_walk_length_eq_dist a b
  have hk_len : k ≤ w.length := hw ▸ hk
  obtain ⟨p, _, hp_sup⟩ := exists_prefix_walk w k hk_len
  refine ⟨w.getVert k, ?_, ?_, p, fun v hv ↦ ?_⟩
  · simpa [SimpleGraph.Walk.getVert_zero] using
      geodesicWalk_dist_getVert' hconn hw (Nat.zero_le _) hk_len
  · have := geodesicWalk_dist_getVert' hconn hw hk_len le_rfl
    rw [SimpleGraph.Walk.getVert_length] at this; rw [this]; omega
  · obtain ⟨i, hi, rfl⟩ := hp_sup v hv
    have hi_len : i ≤ w.length := hi.trans hk_len
    have hd := geodesicWalk_dist_getVert' hconn hw le_rfl hi_len
    rw [SimpleGraph.Walk.getVert_length] at hd
    rw [hd]; omega

private lemma walk_biInfiniteGeodesic_segment {V : Type*} {Γ : SimpleGraph V}
    {ℓ : ℤ → V} (hℓ : IsBiInfiniteGeodesic Γ ℓ) (a b : ℤ) :
    ∃ w : Γ.Walk (ℓ a) (ℓ b), ∀ v ∈ w.support, ∃ t : ℤ,
      v = ℓ t ∧ min a b ≤ t ∧ t ≤ max a b := by
  wlog hab : a ≤ b generalizing a b
  · obtain ⟨w, hw⟩ := this b a (le_of_not_ge hab)
    refine ⟨w.reverse, fun v hv ↦ ?_⟩
    rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hv
    obtain ⟨t, rfl, h1, h2⟩ := hw v hv
    exact ⟨t, rfl, by simpa [min_comm] using h1, by simpa [max_comm] using h2⟩
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, b = a + n := ⟨(b - a).toNat, by omega⟩
  induction n with
  | zero =>
    refine ⟨SimpleGraph.Walk.nil.copy rfl (by simp), fun v hv ↦ ?_⟩
    rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_nil, List.mem_singleton] at hv
    exact ⟨a, hv, by omega, by omega⟩
  | succ n ih =>
    obtain ⟨w, hw⟩ := ih (by omega)
    have hadj : Γ.Adj (ℓ (a + n)) (ℓ (a + (n + 1 : ℕ))) := by
      simpa [Nat.cast_add, add_assoc] using hℓ.adj_succ (a + n)
    refine ⟨w.concat hadj, fun v hv ↦ ?_⟩
    rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hv
    rcases hv with hvw | rfl
    · obtain ⟨t, rfl, h1, h2⟩ := hw v hvw
      exact ⟨t, rfl, by omega, by omega⟩
    · exact ⟨a + (n + 1 : ℕ), rfl, by omega, by omega⟩

private lemma exists_walk_first_entry {V : Type*} {Γ : SimpleGraph V} (B : Set V)
    {x b : V} (w : Γ.Walk x b) (hx : x ∉ B) (hb : b ∈ B) :
    ∃ b₀ ∈ B, ∃ u ∉ B, Γ.Adj u b₀ ∧
      ∃ w₀ : Γ.Walk x b₀,
        (∀ v ∈ w₀.support, v = b₀ ∨ v ∉ B) ∧ ∀ v ∈ w₀.support, v ∈ w.support := by
  induction w with
  | nil => exact absurd hb hx
  | @cons x y b hadj w' ih =>
    by_cases hy : y ∈ B
    · refine ⟨y, hy, x, hx, hadj, SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil,
        fun v hv ↦ ?_, fun v hv ↦ ?_⟩
      · simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
          List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl
        · exact Or.inr hx
        · exact Or.inl rfl
      · simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
          List.mem_cons, List.not_mem_nil, or_false] at hv ⊢
        rcases hv with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (SimpleGraph.Walk.start_mem_support _)
    · obtain ⟨b₀, hb₀, u, hu, hadj', w₀, hw₀_mem, hw₀_sub⟩ := ih hy hb
      refine ⟨b₀, hb₀, u, hu, hadj', w₀.cons hadj, fun v hv ↦ ?_, fun v hv ↦ ?_⟩
      · rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hv
        rcases hv with rfl | hv'
        · exact Or.inr hx
        · exact hw₀_mem v hv'
      · rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hv ⊢
        rcases hv with rfl | hv'
        · exact Or.inl rfl
        · exact Or.inr (hw₀_sub v hv')

private lemma exists_adj_opposite_sides_on_walk {V : Type*} {Γ : SimpleGraph V}
    {k : V → ℤ} {k₀ : ℤ} {a b : V} (w : Γ.Walk a b)
    (hne : ∀ v ∈ w.support, k v ≠ k₀)
    (hopp : (k a < k₀ ∧ k₀ < k b) ∨ (k b < k₀ ∧ k₀ < k a)) :
    ∃ u ∈ w.support, ∃ v ∈ w.support, Γ.Adj u v ∧
      ((k u < k₀ ∧ k₀ < k v) ∨ (k v < k₀ ∧ k₀ < k u)) := by
  induction w with
  | nil => rcases hopp with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  | @cons x y b hadj w' ih =>
    have hy_ne : k y ≠ k₀ := hne y (List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support _))
    by_cases hsame : (k x < k₀ ∧ k₀ < k y) ∨ (k y < k₀ ∧ k₀ < k x)
    · exact ⟨x, SimpleGraph.Walk.start_mem_support _, y,
        List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support _), hadj, hsame⟩
    · have hopp' : (k y < k₀ ∧ k₀ < k b) ∨ (k b < k₀ ∧ k₀ < k y) := by
        have hx_ne := hne x (SimpleGraph.Walk.start_mem_support _)
        rcases hopp with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨by omega, h2⟩
        · exact Or.inr ⟨h1, by omega⟩
      obtain ⟨u, hu, v, hv, hadj', h⟩ :=
        ih (fun z hz ↦ hne z (List.mem_cons_of_mem _ hz)) hopp'
      exact ⟨u, List.mem_cons_of_mem _ hu, v, List.mem_cons_of_mem _ hv, hadj', h⟩

private structure LocalBallIso {G Ω : Type*} [Group G] [MulAction G Ω] (S : Finset G)
    (p : Ω) (z : MulAction.orbit G p) (n : ℕ) where
  toFun :
    (SimpleGraph.leftSchreier G (X := MulAction.orbit G p) (S : Set G)).graphBall
        ⟨p, MulAction.mem_orbit_self p⟩ n →
      (SimpleGraph.leftSchreier G (X := MulAction.orbit G p) (S : Set G)).graphBall z n
  invFun :
    (SimpleGraph.leftSchreier G (X := MulAction.orbit G p) (S : Set G)).graphBall z n →
      (SimpleGraph.leftSchreier G (X := MulAction.orbit G p) (S : Set G)).graphBall
        ⟨p, MulAction.mem_orbit_self p⟩ n
  left_inv : Function.LeftInverse invFun toFun
  right_inv : Function.RightInverse invFun toFun
  adj_iff : ∀ u v,
    (SimpleGraph.leftSchreier G (X := MulAction.orbit G p) (S : Set G)).Adj u.1 v.1 ↔
      (SimpleGraph.leftSchreier G (X := MulAction.orbit G p) (S : Set G)).Adj
        (toFun u).1 (toFun v).1
  dist_eq : ∀ u,
    (SimpleGraph.leftSchreier G (X := MulAction.orbit G p) (S : Set G)).dist
        ⟨p, MulAction.mem_orbit_self p⟩ u.1 =
      (SimpleGraph.leftSchreier G (X := MulAction.orbit G p) (S : Set G)).dist z (toFun u).1
  eq_smul_invFun : ∀ u, ∃ d ∈ Group.symmUnit (S : Set G) ^ n,
    d • z = u.1 ∧ d • ⟨p, MulAction.mem_orbit_self p⟩ = (invFun u).1
  eq_smul_toFun : ∀ u, ∃ d ∈ Group.symmUnit (S : Set G) ^ n,
    d • ⟨p, MulAction.mem_orbit_self p⟩ = u.1 ∧ d • z = (toFun u).1

private def mkLocalBallIso {G Ω : Type*} [Group G] [TopologicalSpace Ω] [CompactSpace Ω]
    [MulAction G Ω] {S : Finset G} (hGen : Subgroup.closure (S : Set G) = ⊤) {p : Ω}
    {z : MulAction.orbit G p} {n : ℕ} {F : Set (MulAction.topologicalFullGroup G Ω)}
    (hlocal : SameLocalAction S n F p z.1) :
    LocalBallIso S p z n := by
  classical
  rw [sameLocalAction_def] at hlocal
  let Γ := SimpleGraph.leftSchreier G (X := MulAction.orbit G p) (S : Set G)
  let p₀ : MulAction.orbit G p := ⟨p, MulAction.mem_orbit_self p⟩
  let D : Set G := Group.symmUnit (S : Set G) ^ n
  have hconn : Γ.Connected := schreierOrbitConnected hGen p
  have hD_p : ∀ u : Γ.graphBall p₀ n, ∃ d ∈ D, d • p₀ = u.1 := fun u ↦ by
    let x : MulAction.orbit G p := u.1
    have hx : x ∈ Γ.graphBall p₀ n := u.2
    rw [graphBall_leftSchreier_eq_symmUnit_pow hGen n p₀, mem_setSmulPoint_iff] at hx
    exact hx
  have hD_z : ∀ v : Γ.graphBall z n, ∃ d ∈ D, d • z = v.1 := fun v ↦ by
    let x : MulAction.orbit G p := v.1
    have hx : x ∈ Γ.graphBall z n := v.2
    rw [graphBall_leftSchreier_eq_symmUnit_pow hGen n z, mem_setSmulPoint_iff] at hx
    exact hx
  let repP : Γ.graphBall p₀ n → G := fun u ↦ (hD_p u).choose
  let repZ : Γ.graphBall z n → G := fun v ↦ (hD_z v).choose
  have hrepP_mem : ∀ u, repP u ∈ D := fun u ↦ (hD_p u).choose_spec.1
  have hrepP_eq : ∀ u, repP u • p₀ = u.1 := fun u ↦ (hD_p u).choose_spec.2
  have hrepZ_mem : ∀ v, repZ v ∈ D := fun v ↦ (hD_z v).choose_spec.1
  have hrepZ_eq : ∀ v, repZ v • z = v.1 := fun v ↦ (hD_z v).choose_spec.2
  have hmatch : ∀ {d₁ d₂ : G}, d₁ ∈ D → d₂ ∈ D → (d₁ • p₀ = d₂ • p₀ ↔ d₁ • z = d₂ • z) :=
    fun {d₁ d₂} hd₁ hd₂ ↦ by
      rw [Subtype.ext_iff, Subtype.ext_iff]
      exact hlocal.1 d₁ hd₁ d₂ hd₂
  let toFun : Γ.graphBall p₀ n → Γ.graphBall z n := fun u ↦
    ⟨repP u • z, by
      rw [graphBall_leftSchreier_eq_symmUnit_pow hGen n z, mem_setSmulPoint_iff]
      exact ⟨repP u, hrepP_mem u, rfl⟩⟩
  let invFun : Γ.graphBall z n → Γ.graphBall p₀ n := fun v ↦
    ⟨repZ v • p₀, by
      rw [graphBall_leftSchreier_eq_symmUnit_pow hGen n p₀, mem_setSmulPoint_iff]
      exact ⟨repZ v, hrepZ_mem v, rfl⟩⟩
  have hleft : Function.LeftInverse invFun toFun := fun u ↦ by
    apply Subtype.ext
    change repZ (toFun u) • p₀ = u.1
    have h1 : repZ (toFun u) • z = repP u • z := hrepZ_eq (toFun u)
    rw [(hmatch (hrepZ_mem _) (hrepP_mem u)).mpr h1, hrepP_eq u]
  have hright : Function.RightInverse invFun toFun := fun v ↦ by
    apply Subtype.ext
    change repP (invFun v) • z = v.1
    have h1 : repP (invFun v) • p₀ = repZ v • p₀ := hrepP_eq (invFun v)
    rw [(hmatch (hrepP_mem _) (hrepZ_mem v)).mp h1, hrepZ_eq v]
  have hadj : ∀ u v : Γ.graphBall p₀ n, Γ.Adj u.1 v.1 ↔ Γ.Adj (toFun u).1 (toFun v).1 := by
    intro u v
    have h1 := hlocal.2.1 (repP u) (hrepP_mem u) (repP v) (hrepP_mem v)
    have hL : Γ.Adj u.1 v.1 ↔
        (SimpleGraph.leftSchreier G (X := Ω) (S : Set G)).Adj (repP u • p) (repP v • p) := by
      rw [← hrepP_eq u, ← hrepP_eq v]
      simp only [Γ, SimpleGraph.leftSchreier_adj, ne_eq, Subtype.ext_iff]
      rfl
    have hR : Γ.Adj (toFun u).1 (toFun v).1 ↔
        (SimpleGraph.leftSchreier G (X := Ω) (S : Set G)).Adj
          (repP u • z.1) (repP v • z.1) := by
      simp only [Γ, toFun, SimpleGraph.leftSchreier_adj, ne_eq, Subtype.ext_iff]
      rfl
    exact hL.trans (h1.trans hR.symm)
  have hmap_p0 : toFun ⟨p₀, SimpleGraph.self_mem_graphBall Γ p₀ n⟩ =
      ⟨z, SimpleGraph.self_mem_graphBall Γ z n⟩ := by
    apply Subtype.ext
    change repP ⟨p₀, SimpleGraph.self_mem_graphBall Γ p₀ n⟩ • z = z
    have h1D : (1 : G) ∈ D := Group.symmUnit_pow_mono (Nat.zero_le n) (by simp)
    have h1p : repP ⟨p₀, SimpleGraph.self_mem_graphBall Γ p₀ n⟩ • p₀ = (1 : G) • p₀ := by
      rw [one_smul]; exact hrepP_eq ⟨p₀, SimpleGraph.self_mem_graphBall Γ p₀ n⟩
    rw [(hmatch (hrepP_mem _) h1D).mp h1p, one_smul]
  have hinv_z : invFun ⟨z, SimpleGraph.self_mem_graphBall Γ z n⟩ =
      ⟨p₀, SimpleGraph.self_mem_graphBall Γ p₀ n⟩ := by
    rw [← hmap_p0]; exact hleft _
  have hwalk_fwd : ∀ {a b : MulAction.orbit G p} (w : Γ.Walk a b),
      (∀ v ∈ w.support, v ∈ Γ.graphBall p₀ n) →
      ∀ (ha : a ∈ Γ.graphBall p₀ n) (hb : b ∈ Γ.graphBall p₀ n),
      ∃ w' : Γ.Walk (toFun ⟨a, ha⟩).1 (toFun ⟨b, hb⟩).1, w'.length = w.length := by
    intro a b w hw ha hb
    induction w with
    | nil => exact ⟨SimpleGraph.Walk.nil, rfl⟩
    | @cons x y c hxy w' ih =>
      have hy : y ∈ Γ.graphBall p₀ n :=
        hw y (List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support _))
      obtain ⟨w'', hw''⟩ := ih (fun v hv ↦ hw v (List.mem_cons_of_mem _ hv)) hy hb
      have hxy' : Γ.Adj (toFun ⟨x, ha⟩).1 (toFun ⟨y, hy⟩).1 :=
        (hadj ⟨x, ha⟩ ⟨y, hy⟩).mp hxy
      exact ⟨w''.cons hxy', by simp [hw'']⟩
  have hwalk_bwd : ∀ {a b : MulAction.orbit G p} (w : Γ.Walk a b),
      (∀ v ∈ w.support, v ∈ Γ.graphBall z n) →
      ∀ (ha : a ∈ Γ.graphBall z n) (hb : b ∈ Γ.graphBall z n),
      ∃ w' : Γ.Walk (invFun ⟨a, ha⟩).1 (invFun ⟨b, hb⟩).1, w'.length = w.length := by
    intro a b w hw ha hb
    induction w with
    | nil => exact ⟨SimpleGraph.Walk.nil, rfl⟩
    | @cons x y c hxy w' ih =>
      have hy : y ∈ Γ.graphBall z n :=
        hw y (List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support _))
      obtain ⟨w'', hw''⟩ := ih (fun v hv ↦ hw v (List.mem_cons_of_mem _ hv)) hy hb
      have hadj_inv : Γ.Adj (invFun ⟨x, ha⟩).1 (invFun ⟨y, hy⟩).1 := by
        rw [hadj (invFun ⟨x, ha⟩) (invFun ⟨y, hy⟩), hright ⟨x, ha⟩, hright ⟨y, hy⟩]
        exact hxy
      exact ⟨w''.cons hadj_inv, by simp [hw'']⟩
  have hdist : ∀ u : Γ.graphBall p₀ n, Γ.dist p₀ u.1 = Γ.dist z (toFun u).1 := fun u ↦ by
    apply le_antisymm
    · obtain ⟨w, hw⟩ := hconn.exists_walk_length_eq_dist z (toFun u).1
      have hsup : ∀ v ∈ w.support, v ∈ Γ.graphBall z n := fun v hv ↦ by
        rw [mem_graphBall_iff_dist_le_of_connected hconn]
        have := (dist_mem_support_le_length' w hv).1
        rw [hw] at this
        exact this.trans ((mem_graphBall_iff_dist_le_of_connected hconn).mp (toFun u).2)
      obtain ⟨w', hw'⟩ := hwalk_bwd w hsup (SimpleGraph.self_mem_graphBall Γ z n) (toFun u).2
      have hstart : (invFun ⟨z, SimpleGraph.self_mem_graphBall Γ z n⟩).1 = p₀ :=
        congrArg Subtype.val hinv_z
      have hend : (invFun ⟨(toFun u).1, (toFun u).2⟩).1 = u.1 :=
        congrArg Subtype.val (hleft u)
      exact (SimpleGraph.dist_le (w'.copy hstart hend)).trans
        (by rw [SimpleGraph.Walk.length_copy]; exact (hw'.trans hw).le)
    · obtain ⟨w, hw⟩ := hconn.exists_walk_length_eq_dist p₀ u.1
      have hsup : ∀ v ∈ w.support, v ∈ Γ.graphBall p₀ n := fun v hv ↦ by
        rw [mem_graphBall_iff_dist_le_of_connected hconn]
        have := (dist_mem_support_le_length' w hv).1
        rw [hw] at this
        exact this.trans ((mem_graphBall_iff_dist_le_of_connected hconn).mp u.2)
      obtain ⟨w', hw'⟩ := hwalk_fwd w hsup (SimpleGraph.self_mem_graphBall Γ p₀ n) u.2
      have hstart : (toFun ⟨p₀, SimpleGraph.self_mem_graphBall Γ p₀ n⟩).1 = z :=
        congrArg Subtype.val hmap_p0
      exact (SimpleGraph.dist_le (w'.copy hstart rfl)).trans
        (by rw [SimpleGraph.Walk.length_copy]; exact (hw'.trans hw).le)
  exact ⟨toFun, invFun, hleft, hright, hadj, hdist,
    fun v ↦ ⟨repZ v, hrepZ_mem v, hrepZ_eq v, rfl⟩,
    fun u ↦ ⟨repP u, hrepP_mem u, hrepP_eq u, rfl⟩⟩

private lemma walk_invFun_of_walk_in_ball {G Ω : Type*} [Group G] [MulAction G Ω]
    {S : Finset G} {p : Ω} {z : MulAction.orbit G p} {n : ℕ} (hiso : LocalBallIso S p z n)
    {a b : MulAction.orbit G p}
    (w : (SimpleGraph.leftSchreier G (X := MulAction.orbit G p) (S : Set G)).Walk a b)
    (hw : ∀ v ∈ w.support, v ∈
      (SimpleGraph.leftSchreier G (X := MulAction.orbit G p) (S : Set G)).graphBall z n)
    (ha : a ∈ (SimpleGraph.leftSchreier G (X := MulAction.orbit G p) (S : Set G)).graphBall z n)
    (hb : b ∈ (SimpleGraph.leftSchreier G (X := MulAction.orbit G p) (S : Set G)).graphBall z n) :
    ∃ w' : (SimpleGraph.leftSchreier G (X := MulAction.orbit G p) (S : Set G)).Walk
        (hiso.invFun ⟨a, ha⟩).1 (hiso.invFun ⟨b, hb⟩).1,
      ∀ u ∈ w'.support, ∃ v ∈ w.support, ∃ hv : v ∈
        (SimpleGraph.leftSchreier G (X := MulAction.orbit G p) (S : Set G)).graphBall z n,
        u = (hiso.invFun ⟨v, hv⟩).1 := by
  induction w with
  | nil =>
    exact ⟨SimpleGraph.Walk.nil, fun u hu ↦ by
      rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hu
      exact ⟨_, SimpleGraph.Walk.start_mem_support _, ha, hu⟩⟩
  | @cons x y c hxy w' ih =>
    have hy := hw y (List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support _))
    obtain ⟨w'', hw''⟩ := ih (fun v hv ↦ hw v (List.mem_cons_of_mem _ hv)) hy hb
    have hadj_inv :
        (SimpleGraph.leftSchreier G (X := MulAction.orbit G p) (S : Set G)).Adj
          (hiso.invFun ⟨x, ha⟩).1 (hiso.invFun ⟨y, hy⟩).1 := by
      rw [hiso.adj_iff (hiso.invFun ⟨x, ha⟩) (hiso.invFun ⟨y, hy⟩),
        hiso.right_inv ⟨x, ha⟩, hiso.right_inv ⟨y, hy⟩]
      exact hxy
    refine ⟨w''.cons hadj_inv, fun u hu ↦ ?_⟩
    rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hu
    rcases hu with rfl | hu'
    · exact ⟨x, SimpleGraph.Walk.start_mem_support _, ha, rfl⟩
    · obtain ⟨v, hv_sup, hv_ball, rfl⟩ := hw'' u hu'
      exact ⟨v, List.mem_cons_of_mem _ hv_sup, hv_ball, rfl⟩

private lemma smul_perm_eq_self_iff {X : Type*} (σ : Equiv.Perm X) (A : Set X) :
    σ • A = A ↔ ∀ x : X, σ x ∈ A ↔ x ∈ A := by
  constructor
  · intro h x
    calc
      σ x ∈ A ↔ σ x ∈ σ • A := by rw [h]
      _ ↔ x ∈ A := by
        simp only [Set.mem_smul_set, Equiv.Perm.smul_def, EmbeddingLike.apply_eq_iff_eq,
          exists_eq_right]
  · intro h
    ext y
    simp only [Set.mem_smul_set, Equiv.Perm.smul_def]
    refine ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ (h x).mpr hx, fun hy ↦ ⟨σ⁻¹ y, ?_, by simp⟩⟩
    exact (h (σ⁻¹ y)).mp (by simpa using hy)

end LocalBallIsoHelpers

/-! ### 2. Stabilizer Translation Lemma (`le:stab`, Claims 3.19–3.22) -/

section StabilizerTranslationLemma

private lemma exists_sameLocalAction_invFun_eq {G Ω : Type*} [Group G] [TopologicalSpace Ω]
    [CompactSpace Ω] [MulAction G Ω] {S : Finset G} (hGen : Subgroup.closure (S : Set G) = ⊤)
    {p : Ω} {z : MulAction.orbit G p} {n : ℕ} {F : Set (MulAction.topologicalFullGroup G Ω)}
    (hlocal : SameLocalAction S n F p z.1) (hiso : LocalBallIso S p z n)
    {φ : MulAction.topologicalFullGroup G Ω} (hφ : φ ∈ F)
    (hdφ_le : cocycleWordDisp (S : Set G) φ ≤ n)
    {u : (SimpleGraph.leftSchreier G (X := MulAction.orbit G p) (S : Set G)).graphBall z n}
    (hu : (SimpleGraph.leftSchreier G (X := MulAction.orbit G p) (S : Set G)).dist z u.1 ≤
      n - cocycleWordDisp (S : Set G) φ) :
    ∃ h_in : (epsOrbitHom p φ : Equiv.Perm _) u.1 ∈
      (SimpleGraph.leftSchreier G (X := MulAction.orbit G p) (S : Set G)).graphBall z n,
      (hiso.invFun ⟨(epsOrbitHom p φ : Equiv.Perm _) u.1, h_in⟩).1 =
        (epsOrbitHom p φ : Equiv.Perm _) (hiso.invFun u).1 := by
  rw [sameLocalAction_def] at hlocal
  let Γ := SimpleGraph.leftSchreier G (X := MulAction.orbit G p) (S : Set G)
  let p₀ : MulAction.orbit G p := ⟨p, MulAction.mem_orbit_self p⟩
  let dφ : ℕ := cocycleWordDisp (S : Set G) φ
  have hconn : Γ.Connected := schreierOrbitConnected hGen p
  have hu_sub : u.1 ∈ Γ.graphBall z (n - dφ) :=
    (mem_graphBall_iff_dist_le_of_connected hconn).mpr hu
  rw [graphBall_leftSchreier_eq_symmUnit_pow hGen (n - dφ) z, mem_setSmulPoint_iff] at hu_sub
  obtain ⟨d, hd_sub, hdz⟩ := hu_sub
  have hd_n : d ∈ Group.symmUnit (S : Set G) ^ n :=
    Group.symmUnit_pow_mono (Nat.sub_le n dφ) hd_sub
  obtain ⟨d₀, hd₀_n, hd₀_z, hd₀_p⟩ := hiso.eq_smul_invFun u
  have hdp₀ : d • p₀ = (hiso.invFun u).1 := by
    rw [← hd₀_p, Subtype.ext_iff]
    exact (hlocal.1 d hd_n d₀ hd₀_n).mpr (congrArg Subtype.val (hdz.trans hd₀_z.symm))
  obtain ⟨c, hc_iso, hc_bd, hc_eq⟩ := hlocal.2.2 φ hφ
  let g : G := c (d • z.1)
  have hg_p : c (d • p) = g := hc_eq d hd_n
  have hg_mem : g ∈ Group.symmUnit (S : Set G) ^ dφ :=
    Group.symmUnit_pow_mono (hc_bd (d • z.1)) (Group.mem_symmUnit_pow_wordLength hGen g)
  have hgd_mem : g * d ∈ Group.symmUnit (S : Set G) ^ n := by
    have hpow : dφ + (n - dφ) = n := Nat.add_sub_of_le hdφ_le
    rw [← hpow, pow_add]
    exact Set.mul_mem_mul hg_mem hd_sub
  have hphi_u : (epsOrbitHom p φ : Equiv.Perm _) u.1 = (g * d) • z := by
    apply Subtype.ext
    rw [coe_epsOrbitHom_apply, ← hdz]
    change (φ : Ω ≃ₜ Ω) (d • z.1) = (g * d) • z.1
    dsimp only [g]
    rw [(MulAction.isOrbitCocycle_iff.mp hc_iso) (d • z.1), mul_smul]
  have hu'_ball : (epsOrbitHom p φ : Equiv.Perm _) u.1 ∈ Γ.graphBall z n := by
    rw [hphi_u, graphBall_leftSchreier_eq_symmUnit_pow hGen n z, mem_setSmulPoint_iff]
    exact ⟨g * d, hgd_mem, rfl⟩
  refine ⟨hu'_ball, ?_⟩
  obtain ⟨d₁, hd₁_n, hd₁_z, hd₁_p⟩ := hiso.eq_smul_invFun ⟨_, hu'_ball⟩
  rw [← hd₁_p]
  have hd₁_eq : d₁ • p₀ = (g * d) • p₀ := by
    rw [Subtype.ext_iff]
    refine (hlocal.1 d₁ hd₁_n (g * d) hgd_mem).mpr ?_
    exact congrArg Subtype.val (hd₁_z.trans hphi_u)
  rw [hd₁_eq, mul_smul, hdp₀]
  apply Subtype.ext
  rw [coe_epsOrbitHom_apply]
  change g • (hiso.invFun u).1.1 = (φ : Ω ≃ₜ Ω) (hiso.invFun u).1.1
  have hinv_val : (hiso.invFun u).1.1 = d • p := congrArg Subtype.val hdp₀.symm
  rw [hinv_val, ← hg_p]
  exact ((MulAction.isOrbitCocycle_iff.mp hc_iso) (d • p)).symm

private lemma infinite_of_cut_shell {G Ω : Type*} [Group G] [MulAction G Ω]
    {S : Finset G} {p : Ω} {z : MulAction.orbit G p}
    {ℓ : ℤ → MulAction.orbit G p}
    (hℓ : IsBiInfiniteGeodesic
      (SimpleGraph.leftSchreier G (X := MulAction.orbit G p) (S : Set G)) ℓ)
    {m R n : ℕ} (hm1 : 1 ≤ m)
    (hm : ∀ x : MulAction.orbit G p, ∃ k : ℤ,
      (SimpleGraph.leftSchreier G (X := MulAction.orbit G p) (S : Set G)).dist x (ℓ k) ≤ m)
    {p₀ : MulAction.orbit G p} {Y₀ A : Set (MulAction.orbit G p)}
    (hY₀_inf : Y₀.Infinite)
    (hdY₀c : graphBoundary (SimpleGraph.leftSchreier G (X := MulAction.orbit G p) (S : Set G))
      Y₀ᶜ ⊆ (SimpleGraph.leftSchreier G (X := MulAction.orbit G p) (S : Set G)).graphBall p₀ R)
    (hBd_A : graphBoundary (SimpleGraph.leftSchreier G (X := MulAction.orbit G p) (S : Set G))
      A ⊆ (SimpleGraph.leftSchreier G (X := MulAction.orbit G p) (S : Set G)).graphBall z R)
    (hn_6mR : 6 * m + R < n)
    (hconn : (SimpleGraph.leftSchreier G (X := MulAction.orbit G p) (S : Set G)).Connected)
    (hmap : ∀ u : MulAction.orbit G p,
      (SimpleGraph.leftSchreier G (X := MulAction.orbit G p) (S : Set G)).dist p₀ u ≤ n →
      ∃ v ∈ (SimpleGraph.leftSchreier G (X := MulAction.orbit G p) (S : Set G)).graphBall z n,
        (SimpleGraph.leftSchreier G (X := MulAction.orbit G p) (S : Set G)).dist z v =
          (SimpleGraph.leftSchreier G (X := MulAction.orbit G p) (S : Set G)).dist p₀ u ∧
        (v ∉ A → u ∈ Y₀ᶜ)) :
    A.Infinite := by
  let Γ := SimpleGraph.leftSchreier G (X := MulAction.orbit G p) (S : Set G)
  let _ : Γ.LocallyFinite := SimpleGraph.locallyFiniteLeftSchreier _ S.finite_toSet
  by_contra hfin
  rw [Set.not_infinite] at hfin
  let kz : ℤ := (hm z).choose
  have hkz : Γ.dist z (ℓ kz) ≤ m := (hm z).choose_spec
  let ℓ' : ℤ → MulAction.orbit G p := fun t ↦ ℓ (t + kz)
  have hℓ' : IsBiInfiniteGeodesic Γ ℓ' := hℓ.shift kz
  have hBd_ℓ' : graphBoundary Γ A ⊆ Γ.graphBall (ℓ' 0) (R + m) := fun v hv ↦ by
    have hvR : Γ.dist z v ≤ R := (mem_graphBall_iff_dist_le_of_connected hconn).mp (hBd_A hv)
    have htri : Γ.dist (ℓ' 0) v ≤ Γ.dist (ℓ' 0) z + Γ.dist z v := hconn.dist_triangle
    have hzℓ : Γ.dist (ℓ' 0) z ≤ m := by
      dsimp only [ℓ']; rw [zero_add, SimpleGraph.dist_comm]; exact hkz
    exact (mem_graphBall_iff_dist_le_of_connected (Γ := Γ) hconn).mpr (by omega)
  have hnPos : ¬ PosEndIn ℓ' A := fun h ↦ by
    obtain ⟨K, hK⟩ := posEndIn_iff.mp h
    exact ((Set.Ici_infinite K).image hℓ'.injective.injOn).not_finite
      (hfin.subset fun _ ⟨t, ht, htx⟩ ↦ htx ▸ hK t ht)
  have hnNeg : ¬ NegEndIn ℓ' A := fun h ↦ by
    obtain ⟨K, hK⟩ := negEndIn_iff.mp h
    exact ((Set.Iic_infinite K).image hℓ'.injective.injOn).not_finite
      (hfin.subset fun _ ⟨t, ht, htx⟩ ↦ htx ▸ hK t ht)
  have hℓ'_pos_out : ∀ t : ℤ, (R + m : ℤ) + 1 ≤ t → ℓ' t ∉ A := by
    have hex : ∃ t₀ : ℤ, (R + m : ℤ) + 1 ≤ t₀ ∧ ℓ' t₀ ∉ A := by
      by_contra! hno; exact hnPos (posEndIn_iff.mpr ⟨(R + m : ℤ) + 1, hno⟩)
    obtain ⟨t₀, ht₀, ht₀_not⟩ := hex
    intro t ht
    wlog hle : t₀ ≤ t generalizing t₀ t
    · obtain ⟨w, hw⟩ := walk_biInfiniteGeodesic_segment hℓ' t t₀
      refine fun hmem ↦ ht₀_not ((mem_iff_mem_of_walk_disjoint_graphBoundary w
        fun v hv hb ↦ ?_).mp hmem)
      obtain ⟨s, rfl, hs1, hs2⟩ := hw v hv
      have hb0 : Γ.dist (ℓ' 0) (ℓ' s) ≤ R + m :=
        (mem_graphBall_iff_dist_le_of_connected hconn).mp (hBd_ℓ' hb)
      rw [hℓ'.dist_apply, zero_sub, Int.natAbs_neg] at hb0
      omega
    · obtain ⟨w, hw⟩ := walk_biInfiniteGeodesic_segment hℓ' t₀ t
      refine fun hmem ↦ ht₀_not ((mem_iff_mem_of_walk_disjoint_graphBoundary w
        fun v hv hb ↦ ?_).mpr hmem)
      obtain ⟨s, rfl, hs1, hs2⟩ := hw v hv
      have hb0 : Γ.dist (ℓ' 0) (ℓ' s) ≤ R + m :=
        (mem_graphBall_iff_dist_le_of_connected hconn).mp (hBd_ℓ' hb)
      rw [hℓ'.dist_apply, zero_sub, Int.natAbs_neg] at hb0
      omega
  have hℓ'_neg_out : ∀ t : ℤ, t ≤ -((R + m : ℤ) + 1) → ℓ' t ∉ A := by
    have hex : ∃ t₀ : ℤ, t₀ ≤ -((R + m : ℤ) + 1) ∧ ℓ' t₀ ∉ A := by
      by_contra! hno; exact hnNeg (negEndIn_iff.mpr ⟨-((R + m : ℤ) + 1), hno⟩)
    obtain ⟨t₀, ht₀, ht₀_not⟩ := hex
    intro t ht
    wlog hle : t ≤ t₀ generalizing t₀ t
    · obtain ⟨w, hw⟩ := walk_biInfiniteGeodesic_segment hℓ' t₀ t
      refine fun hmem ↦ ht₀_not ((mem_iff_mem_of_walk_disjoint_graphBoundary w
        fun v hv hb ↦ ?_).mpr hmem)
      obtain ⟨s, rfl, hs1, hs2⟩ := hw v hv
      have hb0 : Γ.dist (ℓ' 0) (ℓ' s) ≤ R + m :=
        (mem_graphBall_iff_dist_le_of_connected hconn).mp (hBd_ℓ' hb)
      rw [hℓ'.dist_apply, zero_sub, Int.natAbs_neg] at hb0
      omega
    · obtain ⟨w, hw⟩ := walk_biInfiniteGeodesic_segment hℓ' t t₀
      refine fun hmem ↦ ht₀_not ((mem_iff_mem_of_walk_disjoint_graphBoundary w
        fun v hv hb ↦ ?_).mp hmem)
      obtain ⟨s, rfl, hs1, hs2⟩ := hw v hv
      have hb0 : Γ.dist (ℓ' 0) (ℓ' s) ≤ R + m :=
        (mem_graphBall_iff_dist_le_of_connected hconn).mp (hBd_ℓ' hb)
      rw [hℓ'.dist_apply, zero_sub, Int.natAbs_neg] at hb0
      omega
  have hshell_z : ∀ x : MulAction.orbit G p,
      n - m < Γ.dist z x → Γ.dist z x ≤ n → x ∉ A := fun x hgt _ hxA ↦ by
    obtain ⟨k, (hk : Γ.dist x (ℓ k) ≤ m)⟩ := hm x
    let t : ℤ := k - kz
    have ht_eq : ℓ' t = ℓ k := by simp [ℓ', t]
    have ht_abs : (R + m : ℕ) + 1 ≤ t.natAbs := by
      have h1 : Γ.dist z (ℓ k) ≤ Γ.dist z (ℓ kz) + Γ.dist (ℓ kz) (ℓ k) := hconn.dist_triangle
      have h2 : Γ.dist z x ≤ Γ.dist z (ℓ k) + Γ.dist (ℓ k) x := hconn.dist_triangle
      rw [hℓ.dist_apply] at h1
      rw [SimpleGraph.dist_comm (u := ℓ k) (v := x)] at h2
      have : (kz - k).natAbs = t.natAbs := by dsimp only [t]; omega
      omega
    have hℓt_not : ℓ' t ∉ A := by
      rcases le_or_gt 0 t with ht0 | ht0
      · exact hℓ'_pos_out t (by omega)
      · exact hℓ'_neg_out t (by omega)
    obtain ⟨w, hw⟩ := exists_walk_of_dist_le hconn (ht_eq ▸ hk)
    have hw_disj : ∀ v ∈ w.support, v ∉ graphBoundary Γ A := fun v hv hbd ↦ by
      have hvR : Γ.dist z v ≤ R := (mem_graphBall_iff_dist_le_of_connected hconn).mp (hBd_A hbd)
      have hvx : Γ.dist x v ≤ m := (dist_mem_support_le_length' w hv).1.trans hw
      have htri : Γ.dist z x ≤ Γ.dist z v + Γ.dist x v := by
        rw [SimpleGraph.dist_comm (u := x) (v := v)]
        exact hconn.dist_triangle
      omega
    exact hℓt_not ((mem_iff_mem_of_walk_disjoint_graphBoundary w hw_disj).mp hxA)
  have hshell_p0 : ∀ u : MulAction.orbit G p,
      n - m < Γ.dist p₀ u → Γ.dist p₀ u ≤ n → u ∈ Y₀ᶜ := fun u hgt hle ↦ by
    obtain ⟨v, _, (hdv : Γ.dist z v = Γ.dist p₀ u), huv⟩ := hmap u hle
    exact huv (hshell_z v (hdv ▸ hgt) (hdv ▸ hle))
  have hY₀_sub : Y₀ ⊆ Γ.graphBall p₀ (n - m) := fun u huY ↦ by
    by_contra hu_out
    rw [mem_graphBall_iff_dist_le_of_connected hconn, not_le] at hu_out
    by_cases hle_n : Γ.dist p₀ u ≤ n
    · exact hshell_p0 u hu_out hle_n huY
    · have hgt_n : n < Γ.dist p₀ u := lt_of_not_ge hle_n
      obtain ⟨w, hw⟩ := hconn.exists_walk_length_eq_dist p₀ u
      have hn_len : n ≤ w.length := hw ▸ hgt_n.le
      obtain ⟨q, _, hq_sup⟩ := exists_suffix_walk w n hn_len
      have hmid_dist : Γ.dist p₀ (w.getVert n) = n := by
        simpa [SimpleGraph.Walk.getVert_zero] using
          geodesicWalk_dist_getVert' hconn hw (Nat.zero_le _) hn_len
      have hmid_Yc : w.getVert n ∈ Y₀ᶜ := hshell_p0 _ (by omega) hmid_dist.le
      have hq_disj : ∀ v ∈ q.support, v ∉ graphBoundary Γ Y₀ᶜ := fun v hv hbd ↦ by
        obtain ⟨i, hi1, hi2, rfl⟩ := hq_sup v hv
        have hvR : Γ.dist p₀ (w.getVert i) ≤ R :=
          (mem_graphBall_iff_dist_le_of_connected hconn).mp (hdY₀c hbd)
        have hdi : Γ.dist p₀ (w.getVert i) = i := by
          simpa [SimpleGraph.Walk.getVert_zero] using
            geodesicWalk_dist_getVert' hconn hw (Nat.zero_le _) hi2
        omega
      exact (mem_iff_mem_of_walk_disjoint_graphBoundary q hq_disj).mp hmid_Yc huY
  exact hY₀_inf ((SimpleGraph.finite_graphBall Γ p₀ (n - m)).subset hY₀_sub)

private lemma dist_entry_eq_radius {V : Type*} {Γ : SimpleGraph V} (hconn : Γ.Connected)
    {n : ℕ} {z zp u : V} (hzp : Γ.dist z zp ≤ n) (hu_out : n < Γ.dist z u)
    (hadj : Γ.Adj u zp) : Γ.dist z zp = n := by
  have htri : Γ.dist z u ≤ Γ.dist z zp + 1 := by
    have h := hconn.dist_triangle (u := z) (v := zp) (w := u)
    rwa [SimpleGraph.dist_eq_one_iff_adj.mpr hadj.symm] at h
  omega

private lemma dist_shell_of_near {V : Type*} {Γ : SimpleGraph V} (hconn : Γ.Connected)
    {m R n : ℕ} {z y v : V} (hn : 6 * m + R < n)
    (hdy : Γ.dist y z = n - 3 * m) (hyv : Γ.dist y v ≤ m) :
    R < Γ.dist z v ∧ Γ.dist z v ≤ n := by
  have ha := hconn.dist_triangle (u := z) (v := y) (w := v)
  have hb := hconn.dist_triangle (u := y) (v := v) (w := z)
  rw [SimpleGraph.dist_comm (u := z) (v := y)] at ha
  rw [SimpleGraph.dist_comm (u := v) (v := z)] at hb
  omega

private lemma dist_geod_projection_shell {V : Type*} {Γ : SimpleGraph V} (hconn : Γ.Connected)
    {ℓ : ℤ → V} (hℓ : IsBiInfiniteGeodesic Γ ℓ) {m R n : ℕ} {z : V} {kz t : ℤ}
    (hn : 6 * m + R < n) (hkz : Γ.dist z (ℓ kz) ≤ m)
    (ht_lo : n - 5 * m ≤ (kz - t).natAbs) (ht_hi : (kz - t).natAbs ≤ n - m) :
    R < Γ.dist z (ℓ t) ∧ Γ.dist z (ℓ t) ≤ n := by
  have ha := hconn.dist_triangle (u := z) (v := ℓ kz) (w := ℓ t)
  have hb := hconn.dist_triangle (u := ℓ kz) (v := z) (w := ℓ t)
  rw [hℓ.dist_apply] at ha hb
  rw [SimpleGraph.dist_comm (u := ℓ kz) (v := z)] at hb
  omega

private lemma exists_shell_walk_between_spheres {V : Type*} {Γ : SimpleGraph V}
    (hconn : Γ.Connected) {ℓ : ℤ → V} (hℓ : IsBiInfiniteGeodesic Γ ℓ)
    {m R n : ℕ} (hn : 6 * m + R < n)
    (hm : ∀ x : V, ∃ k : ℤ, Γ.dist x (ℓ k) ≤ m)
    {z zp zm : V} (hdzp : Γ.dist z zp = n) (hdzm : Γ.dist z zm = n)
    (w₀ : Γ.Walk zp zm) (hw₀ : ∀ v ∈ w₀.support, n ≤ Γ.dist z v) :
    ∃ P : Γ.Walk zp zm, ∀ v ∈ P.support, R < Γ.dist z v ∧ Γ.dist z v ≤ n := by
  classical
  let kz : ℤ := (hm z).choose
  have hkz : Γ.dist z (ℓ kz) ≤ m := (hm z).choose_spec
  let kOf : V → ℤ := fun v ↦ (hm v).choose
  have hkOf : ∀ v, Γ.dist v (ℓ (kOf v)) ≤ m := fun v ↦ (hm v).choose_spec
  have hkOf_gap : ∀ {v : V}, n ≤ Γ.dist z v → n - 2 * m ≤ (kz - kOf v).natAbs := fun {v} hdv ↦ by
    have h1 := hconn.dist_triangle (u := z) (v := ℓ kz) (w := v)
    have h2 := hconn.dist_triangle (u := ℓ kz) (v := ℓ (kOf v)) (w := v)
    rw [hℓ.dist_apply, SimpleGraph.dist_comm (u := ℓ (kOf v))] at h2
    have h3 := hkOf v
    omega
  have hkOf_ne : ∀ v ∈ w₀.support, kOf v ≠ kz := fun v hv heq ↦ by
    have hgap := hkOf_gap (hw₀ v hv)
    rw [heq, sub_self, Int.natAbs_zero] at hgap
    omega
  by_cases hsep : (kOf zp < kz ∧ kz < kOf zm) ∨ (kOf zm < kz ∧ kz < kOf zp)
  · exfalso
    obtain ⟨u, hu, v, hv, huv_adj, huv_sep⟩ :=
      exists_adj_opposite_sides_on_walk w₀ hkOf_ne hsep
    have hgu := hkOf_gap (hw₀ u hu)
    have hgv := hkOf_gap (hw₀ v hv)
    have hbig : 2 * (n - 2 * m) ≤ Γ.dist (ℓ (kOf u)) (ℓ (kOf v)) := by
      rw [hℓ.dist_apply]
      rcases huv_sep with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
    have hsmall : Γ.dist (ℓ (kOf u)) (ℓ (kOf v)) ≤ 2 * m + 1 := by
      have h1 := hconn.dist_triangle (u := ℓ (kOf u)) (v := u) (w := ℓ (kOf v))
      have h2 := hconn.dist_triangle (u := u) (v := v) (w := ℓ (kOf v))
      rw [SimpleGraph.dist_comm (u := ℓ (kOf u)) (v := u)] at h1
      rw [SimpleGraph.dist_eq_one_iff_adj.mpr huv_adj] at h2
      have := hkOf u; have := hkOf v; omega
    omega
  · have hsame_side : (kz < kOf zp ∧ kz < kOf zm) ∨ (kOf zp < kz ∧ kOf zm < kz) := by
      have h1 := hkOf_ne zp (SimpleGraph.Walk.start_mem_support _)
      have h2 := hkOf_ne zm (SimpleGraph.Walk.end_mem_support _)
      omega
    have h3m_le : 3 * m ≤ n := by omega
    have hdzp_symm : Γ.dist zp z = n := SimpleGraph.dist_comm.trans hdzp
    have hdzm_symm : Γ.dist zm z = n := SimpleGraph.dist_comm.trans hdzm
    obtain ⟨yp, hdyp_p, hdyp_z, w_p1, hw_p1⟩ :=
      exists_geodesic_prefix_walk hconn (3 * m) (hdzp_symm.symm ▸ h3m_le)
    rw [hdzp_symm] at hdyp_z hw_p1
    obtain ⟨ym, hdym_m, hdym_z, w_m5, hw_m5⟩ :=
      exists_geodesic_prefix_walk hconn (3 * m) (hdzm_symm.symm ▸ h3m_le)
    rw [hdzm_symm] at hdym_z hw_m5
    let kyp : ℤ := kOf yp
    let kym : ℤ := kOf ym
    have hkyp_dist : Γ.dist yp (ℓ kyp) ≤ m := hkOf yp
    have hkym_dist : Γ.dist ym (ℓ kym) ≤ m := hkOf ym
    obtain ⟨w_p2, hw_p2⟩ := exists_walk_of_dist_le hconn hkyp_dist
    obtain ⟨w_m4, hw_m4⟩ := exists_walk_of_dist_le hconn hkym_dist
    have hky_bd : ∀ {y : V}, Γ.dist z y = n - 3 * m → Γ.dist y (ℓ (kOf y)) ≤ m →
        n - 5 * m ≤ (kz - kOf y).natAbs ∧ (kz - kOf y).natAbs ≤ n - m := by
      intro y hdy hky
      have h1 := hconn.dist_triangle (u := z) (v := ℓ kz) (w := y)
      have h2 := hconn.dist_triangle (u := ℓ kz) (v := ℓ (kOf y)) (w := y)
      have h3 := hconn.dist_triangle (u := ℓ kz) (v := z) (w := ℓ (kOf y))
      have h4 := hconn.dist_triangle (u := z) (v := y) (w := ℓ (kOf y))
      rw [hℓ.dist_apply] at h2 h3
      rw [SimpleGraph.dist_comm (u := ℓ (kOf y)) (v := y)] at h2
      rw [SimpleGraph.dist_comm (u := ℓ kz) (v := z)] at h3
      omega
    have hkyp_bd := hky_bd (by rw [SimpleGraph.dist_comm, hdyp_z]) hkyp_dist
    have hkym_bd := hky_bd (by rw [SimpleGraph.dist_comm, hdym_z]) hkym_dist
    have hgapp : (kOf zp - kyp).natAbs ≤ 5 * m := by
      have h1 := hconn.dist_triangle (u := ℓ (kOf zp)) (v := zp) (w := ℓ kyp)
      have h2 := hconn.dist_triangle (u := zp) (v := yp) (w := ℓ kyp)
      rw [hℓ.dist_apply, SimpleGraph.dist_comm (u := ℓ (kOf zp)) (v := zp)] at h1
      have := hkOf zp; omega
    have hgapm : (kOf zm - kym).natAbs ≤ 5 * m := by
      have h1 := hconn.dist_triangle (u := ℓ (kOf zm)) (v := zm) (w := ℓ kym)
      have h2 := hconn.dist_triangle (u := zm) (v := ym) (w := ℓ kym)
      rw [hℓ.dist_apply, SimpleGraph.dist_comm (u := ℓ (kOf zm)) (v := zm)] at h1
      have := hkOf zm; omega
    have hgap_zp := hkOf_gap (le_of_eq hdzp.symm)
    have hgap_zm := hkOf_gap (le_of_eq hdzm.symm)
    have hky_same : (kz < kyp ∧ kz < kym) ∨ (kyp < kz ∧ kym < kz) := by
      rcases hsame_side with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨by omega, by omega⟩
      · exact Or.inr ⟨by omega, by omega⟩
    obtain ⟨w₃, hw₃⟩ := walk_biInfiniteGeodesic_segment hℓ kyp kym
    refine ⟨((w_p1.append w_p2).append w₃).append (w_m4.reverse.append w_m5.reverse),
      fun v hv ↦ ?_⟩
    have hmem_app : ∀ {a b c : V} (wa : Γ.Walk a b) (wb : Γ.Walk b c) {u},
        u ∈ (wa.append wb).support → u ∈ wa.support ∨ u ∈ wb.support :=
      fun {_ _ _} wa wb {_} h ↦ by
        rw [SimpleGraph.Walk.support_append, List.mem_append] at h
        exact h.imp_right List.mem_of_mem_tail
    rcases hmem_app _ _ hv with hvL | hvR
    · rcases hmem_app _ _ hvL with hv12 | hv3
      · rcases hmem_app _ _ hv12 with hv1 | hv2
        · have h := hw_p1 v hv1; omega
        · exact dist_shell_of_near hconn hn hdyp_z
            ((dist_mem_support_le_length' w_p2 hv2).1.trans hw_p2)
      · obtain ⟨t, rfl, ht1, ht2⟩ := hw₃ v hv3
        have ht_bd : n - 5 * m ≤ (kz - t).natAbs ∧ (kz - t).natAbs ≤ n - m := by
          rcases hky_same with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> omega
        exact dist_geod_projection_shell hconn hℓ hn hkz ht_bd.1 ht_bd.2
    · rcases hmem_app _ _ hvR with hv4 | hv5
      · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hv4
        exact dist_shell_of_near hconn hn hdym_z
          ((dist_mem_support_le_length' w_m4 hv4).1.trans hw_m4)
      · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hv5
        have h := hw_m5 v hv5; omega

/-- **Lemma 3.18 (`le:stab`, Claims 3.19–3.22)**: for any finite subset `F ⊆ [[G ↷ Ω]]_Y`,
radius `n > N_φ = 6m + R + 2d_φ` for all `φ ∈ F`, and point `z ∈ G • p` with the same local
`S^n`-action as `p`, there exists `Y_z ⊆ G • p` with `∂Y_z ⊆ B_R(z)`, `+∞ ∈ Y_z`, `-∞ ∈ Y_zᶜ`,
and `F ⊆ [[G ↷ Ω]]_{Y_z}`. -/
theorem exists_translated_quasiHalfLine_invariant {G Ω : Type*} [Group G] [TopologicalSpace Ω]
    [CompactSpace Ω] [MulAction G Ω] {S : Finset G} (hGen : Subgroup.closure (S : Set G) = ⊤)
    {p : Ω} {ℓ : ℤ → MulAction.orbit G p}
    (hℓ : IsBiInfiniteGeodesic
      (SimpleGraph.leftSchreier G (X := MulAction.orbit G p) (S : Set G)) ℓ)
    {m R : ℕ} (hm1 : 1 ≤ m)
    (hm : ∀ x : MulAction.orbit G p, ∃ k : ℤ,
      (SimpleGraph.leftSchreier G (X := MulAction.orbit G p) (S : Set G)).dist x (ℓ k) ≤ m)
    {Y : Set (MulAction.orbit G p)} (hY_inf : Y.Infinite) (hYc_inf : Yᶜ.Infinite)
    (hdY : graphBoundary (SimpleGraph.leftSchreier G (X := MulAction.orbit G p) (S : Set G)) Y ⊆
      (SimpleGraph.leftSchreier G (X := MulAction.orbit G p) (S : Set G)).graphBall
        ⟨p, MulAction.mem_orbit_self p⟩ R)
    (hdYc : graphBoundary (SimpleGraph.leftSchreier G (X := MulAction.orbit G p) (S : Set G)) Yᶜ ⊆
      (SimpleGraph.leftSchreier G (X := MulAction.orbit G p) (S : Set G)).graphBall
        ⟨p, MulAction.mem_orbit_self p⟩ R)
    (F : Finset (MulAction.topologicalFullGroup G Ω))
    (hF_stab : ∀ φ ∈ F, φ ∈ orbitSetStabilizer p Y)
    {n : ℕ} (hn0 : stabRadiusBound m R 0 < n)
    (hn : ∀ φ ∈ F, stabRadiusBound m R (cocycleWordDisp (S : Set G) φ) < n)
    {z : MulAction.orbit G p}
    (hlocal : SameLocalAction S n (F : Set (MulAction.topologicalFullGroup G Ω)) p z.1) :
    ∃ Yz : Set (MulAction.orbit G p),
      graphBoundary (SimpleGraph.leftSchreier G (X := MulAction.orbit G p) (S : Set G)) Yz ⊆
        (SimpleGraph.leftSchreier G (X := MulAction.orbit G p) (S : Set G)).graphBall z R ∧
      graphBoundary (SimpleGraph.leftSchreier G (X := MulAction.orbit G p) (S : Set G)) Yzᶜ ⊆
        (SimpleGraph.leftSchreier G (X := MulAction.orbit G p) (S : Set G)).graphBall z R ∧
      PosEndIn ℓ Yz ∧ ¬ NegEndIn ℓ Yz ∧ NegEndIn ℓ Yzᶜ ∧
      ∀ φ ∈ F, φ ∈ orbitSetStabilizer p Yz := by
  let Γ := SimpleGraph.leftSchreier G (X := MulAction.orbit G p) (S : Set G)
  let _ : Γ.LocallyFinite := SimpleGraph.locallyFiniteLeftSchreier _ S.finite_toSet
  have hconn : Γ.Connected := schreierOrbitConnected hGen p
  let p₀ : MulAction.orbit G p := ⟨p, MulAction.mem_orbit_self p⟩
  have hn_6mR : 6 * m + R < n := by simpa [stabRadiusBound_def] using hn0
  have hRn : R < n := by omega
  let hiso := mkLocalBallIso hGen hlocal
  let Bpos : Set (MulAction.orbit G p) :=
    {v | ∃ hv : v ∈ Γ.graphBall z n, (hiso.invFun ⟨v, hv⟩).1 ∈ Y}
  let Bneg : Set (MulAction.orbit G p) :=
    {v | ∃ hv : v ∈ Γ.graphBall z n, (hiso.invFun ⟨v, hv⟩).1 ∉ Y}
  have hB_part : ∀ v ∈ Γ.graphBall z n, v ∈ Bpos ∨ v ∈ Bneg := fun v hv ↦ by
    by_cases hy : (hiso.invFun ⟨v, hv⟩).1 ∈ Y
    · exact Or.inl ⟨hv, hy⟩
    · exact Or.inr ⟨hv, hy⟩
  have hB_disj : Disjoint Bpos Bneg := Set.disjoint_left.mpr fun v ⟨hv1, hy1⟩ ⟨hv2, hy2⟩ ↦ by
    have : (⟨v, hv1⟩ : Γ.graphBall z n) = ⟨v, hv2⟩ := rfl
    exact hy2 (this ▸ hy1)
  have hBpos_sub : Bpos ⊆ Γ.graphBall z n := fun _ ⟨hv, _⟩ ↦ hv
  have hBneg_sub : Bneg ⊆ Γ.graphBall z n := fun _ ⟨hv, _⟩ ↦ hv
  let Apos : Set (MulAction.orbit G p) :=
    {x | ∃ b ∈ Bpos, ∃ w : Γ.Walk x b, ∀ v ∈ w.support, v ∉ Bneg}
  let Aneg : Set (MulAction.orbit G p) :=
    {x | ∃ b ∈ Bneg, ∃ w : Γ.Walk x b, ∀ v ∈ w.support, v ∉ Bpos}
  have hBpos_Apos : Bpos ⊆ Apos := fun b hb ↦ ⟨b, hb, SimpleGraph.Walk.nil, fun v hv ↦ by
    rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hv
    exact hv ▸ Set.disjoint_left.mp hB_disj hb⟩
  have hBneg_Aneg : Bneg ⊆ Aneg := fun b hb ↦ ⟨b, hb, SimpleGraph.Walk.nil, fun v hv ↦ by
    rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hv
    exact hv ▸ Set.disjoint_right.mp hB_disj hb⟩
  have hA_union_walk : ∀ {x y : MulAction.orbit G p} (w : Γ.Walk x y),
      y = z → x ∈ Apos ∨ x ∈ Aneg := by
    intro x y w
    induction w with
    | nil =>
      intro hy; subst hy
      rcases hB_part _ (SimpleGraph.self_mem_graphBall Γ _ n) with hz | hz
      · exact Or.inl (hBpos_Apos hz)
      · exact Or.inr (hBneg_Aneg hz)
    | @cons x₁ y₁ _ hadj w' ih =>
      intro hy₂
      by_cases hxB : x₁ ∈ Γ.graphBall z n
      · rcases hB_part x₁ hxB with hx | hx
        · exact Or.inl (hBpos_Apos hx)
        · exact Or.inr (hBneg_Aneg hx)
      · rcases ih hy₂ with ⟨b, hb, w₀, hw₀⟩ | ⟨b, hb, w₀, hw₀⟩
        · exact Or.inl ⟨b, hb, w₀.cons hadj, fun v hv ↦ by
            rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hv
            rcases hv with rfl | hv'
            · exact fun hmem ↦ hxB (hBneg_sub hmem)
            · exact hw₀ v hv'⟩
        · exact Or.inr ⟨b, hb, w₀.cons hadj, fun v hv ↦ by
            rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hv
            rcases hv with rfl | hv'
            · exact fun hmem ↦ hxB (hBpos_sub hmem)
            · exact hw₀ v hv'⟩
  have hA_union : ∀ x, x ∈ Apos ∨ x ∈ Aneg := fun x ↦
    let ⟨w, _⟩ := hconn.exists_walk_length_eq_dist x z
    hA_union_walk w rfl
  -- Claim 3.19: `Apos` and `Aneg` are disjoint, hence `Aneg = Aposᶜ`.
  have hA_disj : Disjoint Apos Aneg := Set.disjoint_left.mpr fun x hxP hxN ↦ by
    obtain ⟨b₁, hb₁, w₁, hw₁⟩ := hxP
    obtain ⟨b₂, hb₂, w₂, hw₂⟩ := hxN
    have hx_not_ball : x ∉ Γ.graphBall z n := fun hmem ↦ by
      rcases hB_part x hmem with hx | hx
      · exact hw₂ x (SimpleGraph.Walk.start_mem_support _) hx
      · exact hw₁ x (SimpleGraph.Walk.start_mem_support _) hx
    obtain ⟨zp, hzp_ball, u₁, hu₁_out, hu₁_adj, wp, hwp_sup, hwp_sub⟩ :=
      exists_walk_first_entry (Γ.graphBall z n) w₁ hx_not_ball (hBpos_sub hb₁)
    obtain ⟨zm, hzm_ball, u₂, hu₂_out, hu₂_adj, wn, hwn_sup, hwn_sub⟩ :=
      exists_walk_first_entry (Γ.graphBall z n) w₂ hx_not_ball (hBneg_sub hb₂)
    have hzp_Bpos : zp ∈ Bpos := by
      rcases hB_part zp hzp_ball with h | h
      · exact h
      · exact absurd h (hw₁ zp (hwp_sub zp (SimpleGraph.Walk.end_mem_support _)))
    have hzm_Bneg : zm ∈ Bneg := by
      rcases hB_part zm hzm_ball with h | h
      · exact absurd h (hw₂ zm (hwn_sub zm (SimpleGraph.Walk.end_mem_support _)))
      · exact h
    have hdzp : Γ.dist z zp = n :=
      dist_entry_eq_radius hconn ((mem_graphBall_iff_dist_le_of_connected hconn).mp hzp_ball)
        (not_le.mp (by simpa [mem_graphBall_iff_dist_le_of_connected hconn] using hu₁_out))
        hu₁_adj
    have hdzm : Γ.dist z zm = n :=
      dist_entry_eq_radius hconn ((mem_graphBall_iff_dist_le_of_connected hconn).mp hzm_ball)
        (not_le.mp (by simpa [mem_graphBall_iff_dist_le_of_connected hconn] using hu₂_out))
        hu₂_adj
    let w₀ : Γ.Walk zp zm := wp.reverse.append wn
    have hw₀_dist : ∀ v ∈ w₀.support, n ≤ Γ.dist z v := fun v hv ↦ by
      rw [SimpleGraph.Walk.support_append, List.mem_append, SimpleGraph.Walk.support_reverse,
        List.mem_reverse] at hv
      rcases hv with hv1 | hv2
      · rcases hwp_sup v hv1 with rfl | hout
        · exact hdzp.symm.le
        · exact (not_le.mp
            (by simpa [mem_graphBall_iff_dist_le_of_connected hconn] using hout)).le
      · rcases hwn_sup v (List.mem_of_mem_tail hv2) with rfl | hout
        · exact hdzm.symm.le
        · exact (not_le.mp
            (by simpa [mem_graphBall_iff_dist_le_of_connected hconn] using hout)).le
    obtain ⟨P, hP_bd⟩ :=
      exists_shell_walk_between_spheres hconn hℓ hn_6mR hm hdzp hdzm w₀ hw₀_dist
    obtain ⟨P', hP'⟩ := walk_invFun_of_walk_in_ball hiso P
      (fun v hv ↦ (mem_graphBall_iff_dist_le_of_connected hconn).mpr (hP_bd v hv).2)
      hzp_ball hzm_ball
    have hP'_disj : ∀ u ∈ P'.support, u ∉ graphBoundary Γ Y := fun u hu hbd ↦ by
      obtain ⟨v, hv_sup, hv_ball, rfl⟩ := hP' u hu
      have hu_R : Γ.dist p₀ (hiso.invFun ⟨v, hv_ball⟩).1 ≤ R :=
        (mem_graphBall_iff_dist_le_of_connected hconn).mp (hdY hbd)
      have hv_d : Γ.dist p₀ (hiso.invFun ⟨v, hv_ball⟩).1 = Γ.dist z v :=
        (hiso.dist_eq (hiso.invFun ⟨v, hv_ball⟩)).trans
          (congrArg (Γ.dist z ·) (congrArg Subtype.val (hiso.right_inv ⟨v, hv_ball⟩)))
      exact Nat.not_lt.mpr (hv_d ▸ hu_R) (hP_bd v hv_sup).1
    have hiff := mem_iff_mem_of_walk_disjoint_graphBoundary P' hP'_disj
    exact hzm_Bneg.2 (hiff.mp hzp_Bpos.2)
  have hA_compl : Aneg = Aposᶜ := by
    ext x
    refine ⟨fun hxN hxP ↦ Set.disjoint_left.mp hA_disj hxP hxN, fun hx ↦ ?_⟩
    exact (hA_union x).resolve_left hx
  -- Claim 3.20: boundary transport `∂Apos ⊆ B_R(z)` and `∂Aneg ⊆ B_R(z)`.
  have hBd_Apos : graphBoundary Γ Apos ⊆ Γ.graphBall z R := by
    intro x hx
    rcases mem_graphBoundary_iff.mp hx with ⟨hxP, y, hyNotP, hadj⟩
    have hyN : y ∈ Aneg := hA_compl ▸ hyNotP
    have hy_ball : y ∈ Γ.graphBall z n := by
      by_contra hy_out
      obtain ⟨b, hb, w, hw⟩ := hxP
      exact Set.disjoint_left.mp hA_disj ⟨b, hb, w.cons hadj.symm, fun v hv ↦ by
        rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hv
        rcases hv with rfl | hv'
        · exact fun hmem ↦ hy_out (hBneg_sub hmem)
        · exact hw v hv'⟩ hyN
    have hx_ball : x ∈ Γ.graphBall z n := by
      by_contra hx_out
      obtain ⟨b, hb, w, hw⟩ := hyN
      exact Set.disjoint_left.mp hA_disj hxP ⟨b, hb, w.cons hadj, fun v hv ↦ by
        rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hv
        rcases hv with rfl | hv'
        · exact fun hmem ↦ hx_out (hBpos_sub hmem)
        · exact hw v hv'⟩
    have hxB : x ∈ Bpos := (hB_part x hx_ball).resolve_right fun hmem ↦
      Set.disjoint_left.mp hA_disj hxP (hBneg_Aneg hmem)
    have hyB : y ∈ Bneg := (hB_part y hy_ball).resolve_left fun hmem ↦
      Set.disjoint_left.mp hA_disj (hBpos_Apos hmem) hyN
    have hadj_inv : Γ.Adj (hiso.invFun ⟨x, hx_ball⟩).1 (hiso.invFun ⟨y, hy_ball⟩).1 := by
      rw [hiso.adj_iff _ _, hiso.right_inv ⟨x, hx_ball⟩, hiso.right_inv ⟨y, hy_ball⟩]
      exact hadj
    have hinv_bd : (hiso.invFun ⟨x, hx_ball⟩).1 ∈ graphBoundary Γ Y :=
      mem_graphBoundary_iff.mpr ⟨hxB.2, _, hyB.2, hadj_inv⟩
    have hinv_R : Γ.dist p₀ (hiso.invFun ⟨x, hx_ball⟩).1 ≤ R :=
      (mem_graphBall_iff_dist_le_of_connected hconn).mp (hdY hinv_bd)
    have hdist_eq : Γ.dist p₀ (hiso.invFun ⟨x, hx_ball⟩).1 = Γ.dist z x :=
      (hiso.dist_eq (hiso.invFun ⟨x, hx_ball⟩)).trans
        (congrArg (Γ.dist z ·) (congrArg Subtype.val (hiso.right_inv ⟨x, hx_ball⟩)))
    exact (mem_graphBall_iff_dist_le_of_connected hconn).mpr (hdist_eq ▸ hinv_R)
  have hBd_Aneg : graphBoundary Γ Aneg ⊆ Γ.graphBall z R := by
    intro x hx
    rcases mem_graphBoundary_iff.mp hx with ⟨hxN, y, hyNotN, hadj⟩
    have hyP : y ∈ Apos := by rw [hA_compl] at hyNotN; exact not_not.mp hyNotN
    have hy_ball : y ∈ Γ.graphBall z n := by
      by_contra hy_out
      obtain ⟨b, hb, w, hw⟩ := hxN
      exact Set.disjoint_left.mp hA_disj hyP ⟨b, hb, w.cons hadj.symm, fun v hv ↦ by
        rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hv
        rcases hv with rfl | hv'
        · exact fun hmem ↦ hy_out (hBpos_sub hmem)
        · exact hw v hv'⟩
    have hx_ball : x ∈ Γ.graphBall z n := by
      by_contra hx_out
      obtain ⟨b, hb, w, hw⟩ := hyP
      exact Set.disjoint_left.mp hA_disj ⟨b, hb, w.cons hadj, fun v hv ↦ by
        rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hv
        rcases hv with rfl | hv'
        · exact fun hmem ↦ hx_out (hBneg_sub hmem)
        · exact hw v hv'⟩ hxN
    have hxB : x ∈ Bneg := (hB_part x hx_ball).resolve_left fun hmem ↦
      Set.disjoint_left.mp hA_disj (hBpos_Apos hmem) hxN
    have hyB : y ∈ Bpos := (hB_part y hy_ball).resolve_right fun hmem ↦
      Set.disjoint_left.mp hA_disj hyP (hBneg_Aneg hmem)
    have hadj_inv : Γ.Adj (hiso.invFun ⟨x, hx_ball⟩).1 (hiso.invFun ⟨y, hy_ball⟩).1 := by
      rw [hiso.adj_iff _ _, hiso.right_inv ⟨x, hx_ball⟩, hiso.right_inv ⟨y, hy_ball⟩]
      exact hadj
    have hinv_bd : (hiso.invFun ⟨x, hx_ball⟩).1 ∈ graphBoundary Γ Yᶜ :=
      mem_graphBoundary_iff.mpr ⟨hxB.2, _, not_not.mpr hyB.2, hadj_inv⟩
    have hinv_R : Γ.dist p₀ (hiso.invFun ⟨x, hx_ball⟩).1 ≤ R :=
      (mem_graphBall_iff_dist_le_of_connected hconn).mp (hdYc hinv_bd)
    have hdist_eq : Γ.dist p₀ (hiso.invFun ⟨x, hx_ball⟩).1 = Γ.dist z x :=
      (hiso.dist_eq (hiso.invFun ⟨x, hx_ball⟩)).trans
        (congrArg (Γ.dist z ·) (congrArg Subtype.val (hiso.right_inv ⟨x, hx_ball⟩)))
    exact (mem_graphBall_iff_dist_le_of_connected hconn).mpr (hdist_eq ▸ hinv_R)
  -- Claim 3.21: `F`-invariance of `Apos` and `Aneg`.
  have hInv_Apos : ∀ φ ∈ F, φ ∈ orbitSetStabilizer p Apos := fun φ hφ ↦ by
    rw [mem_orbitSetStabilizer_iff]
    change (epsOrbitHom p φ).1 • Apos = Apos
    rw [smul_perm_eq_self_iff]
    intro x
    let dφ : ℕ := cocycleWordDisp (S : Set G) φ
    have hn_phi : 6 * m + R + 2 * dφ < n := by
      simpa [stabRadiusBound_def, dφ] using hn φ hφ
    let σ : Equiv.Perm (MulAction.orbit G p) := (epsOrbitHom p φ).1
    by_cases hshell : n - dφ < Γ.dist z x
    · obtain ⟨w, (hw : w.length ≤ dφ)⟩ := exists_walk_of_dist_le hconn
        (dist_epsOrbitHom_le_cocycleWordDisp hGen p φ x)
      have hw_disj : ∀ v ∈ w.support, v ∉ graphBoundary Γ Apos := fun v hv hbd ↦ by
        have hv_R : Γ.dist z v ≤ R :=
          (mem_graphBall_iff_dist_le_of_connected hconn).mp (hBd_Apos hbd)
        have hvx : Γ.dist x v ≤ dφ := (dist_mem_support_le_length' w hv).1.trans hw
        have htri : Γ.dist z x ≤ Γ.dist z v + Γ.dist x v := by
          rw [SimpleGraph.dist_comm (u := x) (v := v)]
          exact hconn.dist_triangle
        omega
      exact (mem_iff_mem_of_walk_disjoint_graphBoundary w hw_disj).symm
    · have hle_sub : Γ.dist z x ≤ n - dφ := le_of_not_gt hshell
      have hx_ball : x ∈ Γ.graphBall z n :=
        (mem_graphBall_iff_dist_le_of_connected hconn).mpr (hle_sub.trans (Nat.sub_le n dφ))
      obtain ⟨hσx_ball, hcomm⟩ :=
        exists_sameLocalAction_invFun_eq hGen hlocal hiso hφ (by omega)
          (u := ⟨x, hx_ball⟩) hle_sub
      have hx_iff : x ∈ Apos ↔ (hiso.invFun ⟨x, hx_ball⟩).1 ∈ Y := by
        constructor
        · intro hxA
          exact ((hB_part x hx_ball).resolve_right fun hmem ↦
            Set.disjoint_left.mp hA_disj hxA (hBneg_Aneg hmem)).2
        · intro hxY
          exact hBpos_Apos ⟨hx_ball, hxY⟩
      have hσx_iff : σ x ∈ Apos ↔ (hiso.invFun ⟨σ x, hσx_ball⟩).1 ∈ Y := by
        constructor
        · intro hxA
          exact ((hB_part (σ x) hσx_ball).resolve_right fun hmem ↦
            Set.disjoint_left.mp hA_disj hxA (hBneg_Aneg hmem)).2
        · intro hxY
          exact hBpos_Apos ⟨hσx_ball, hxY⟩
      have hstab_iff :
          σ (hiso.invFun ⟨x, hx_ball⟩).1 ∈ Y ↔ (hiso.invFun ⟨x, hx_ball⟩).1 ∈ Y :=
        (smul_perm_eq_self_iff σ Y).mp (mem_orbitSetStabilizer_iff.mp (hF_stab φ hφ)) _
      rw [hσx_iff, hcomm, hstab_iff, hx_iff]
  have hInv_Aneg : ∀ φ ∈ F, φ ∈ orbitSetStabilizer p Aneg := fun φ hφ ↦ by
    rw [mem_orbitSetStabilizer_iff, hA_compl]
    change (epsOrbitHom p φ).1 • Aposᶜ = Aposᶜ
    rw [smul_perm_eq_self_iff]
    intro x
    have hiff := (smul_perm_eq_self_iff (epsOrbitHom p φ).1 Apos).mp
      (mem_orbitSetStabilizer_iff.mp (hInv_Apos φ hφ)) x
    simp [hiff]
  -- Claim 3.22: both `Apos` and `Aneg` are infinite.
  have hApos_inf : Apos.Infinite :=
    infinite_of_cut_shell hℓ hm1 hm hY_inf hdYc hBd_Apos hn_6mR hconn fun u hle ↦ by
      let hu_ball : u ∈ Γ.graphBall p₀ n :=
        (mem_graphBall_iff_dist_le_of_connected hconn).mpr hle
      let v := hiso.toFun ⟨u, hu_ball⟩
      refine ⟨v.1, v.2, (hiso.dist_eq ⟨u, hu_ball⟩).symm, fun hvN ↦ ?_⟩
      have hv_Aneg : v.1 ∈ Aneg := hA_compl ▸ hvN
      have hv_Bneg : v.1 ∈ Bneg := (hB_part v.1 v.2).resolve_left fun hmem ↦
        Set.disjoint_left.mp hA_disj (hBpos_Apos hmem) hv_Aneg
      have hback : hiso.invFun ⟨v.1, v.2⟩ = ⟨u, hu_ball⟩ := hiso.left_inv ⟨u, hu_ball⟩
      have hnotY := hv_Bneg.2
      rwa [hback] at hnotY
  have hAneg_inf : Aneg.Infinite :=
    infinite_of_cut_shell hℓ hm1 hm hYc_inf (by simpa [compl_compl] using hdY) hBd_Aneg hn_6mR
      hconn fun u hle ↦ by
        let hu_ball : u ∈ Γ.graphBall p₀ n :=
          (mem_graphBall_iff_dist_le_of_connected hconn).mpr hle
        let v := hiso.toFun ⟨u, hu_ball⟩
        refine ⟨v.1, v.2, (hiso.dist_eq ⟨u, hu_ball⟩).symm, fun hvN ↦ ?_⟩
        have hv_Apos : v.1 ∈ Apos := by rw [hA_compl] at hvN; exact not_not.mp hvN
        have hv_Bpos : v.1 ∈ Bpos := (hB_part v.1 v.2).resolve_right fun hmem ↦
          Set.disjoint_left.mp hA_disj hv_Apos (hBneg_Aneg hmem)
        have hback : hiso.invFun ⟨v.1, v.2⟩ = ⟨u, hu_ball⟩ := hiso.left_inv ⟨u, hu_ball⟩
        have hY := hv_Bpos.2
        rw [hback] at hY
        simpa [compl_compl] using hY
  -- Conclude using `unique_end_of_infinite_compl_finite_boundary`.
  have hBd_Apos_fin : (graphBoundary Γ Apos).Finite :=
    (SimpleGraph.finite_graphBall Γ z R).subset hBd_Apos
  have hBd_Aneg_fin : (graphBoundary Γ Aneg).Finite :=
    (SimpleGraph.finite_graphBall Γ z R).subset hBd_Aneg
  have huniq := unique_end_of_infinite_compl_finite_boundary hconn hℓ hm hApos_inf
    (by simpa [hA_compl] using hAneg_inf) hBd_Apos_fin
  have hAneg_end := exists_end_of_infinite_finite_boundary hconn hℓ hm hAneg_inf hBd_Aneg_fin
  rcases huniq with ⟨hpos, hnneg⟩ | ⟨hneg, hnpos⟩
  · refine ⟨Apos, hBd_Apos, by rwa [← hA_compl], hpos, hnneg, ?_, hInv_Apos⟩
    rw [← hA_compl]
    rcases hAneg_end with hpN | hnN
    · exact absurd hpN (by simpa [hA_compl] using not_posEndIn_compl hpos)
    · exact hnN
  · have hposN : PosEndIn ℓ Aneg := by
      rcases hAneg_end with hpN | hnN
      · exact hpN
      · exact absurd hnN (by simpa [hA_compl] using not_negEndIn_compl hneg)
    have hnnegN : ¬ NegEndIn ℓ Aneg := by
      simpa [hA_compl] using not_negEndIn_compl hneg
    have hAneg_compl : Anegᶜ = Apos := by rw [hA_compl, compl_compl]
    exact ⟨Aneg, hBd_Aneg, by rwa [hAneg_compl], hposN, hnnegN, by rwa [hAneg_compl], hInv_Aneg⟩

end StabilizerTranslationLemma

end Papers.arxiv_2101_02042

end

end
