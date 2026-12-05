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

public import Papers.arxiv_2101_02042.StabilizerTranslation
public import TauCeti.GroupTheory.LocallyFinite

/-!
# Local Finiteness of the Cocycle Kernel (`prop:stab_loc_fin`, Claims 3.24–3.25)

Formalization of Section 3.4 (`prop:stab_loc_fin`, Proposition 3.23, Claims 3.24–3.25) of Szőke,
*"Topological full groups of line-like minimal group actions are amenable"* (`arXiv:2101.02042v1`),
under standard Lean axioms:

- **Bi-infinite decreasing chain and bounded slices**: for any finite `F ⊆ [[G ↷ Ω]]_Y`,
  `exists_translated_quasiHalfLine_invariant` produces a `ℤ`-indexed decreasing family `Y_i` of
  `F`-invariant sets covering the orbit `G • p` in finite slices `Y_i \ Y_{i+1}` of uniformly
  bounded cardinality `≤ M`.
- **Local finiteness (`locallyFinite_orbitSetStabilizer`, `prop:stab_loc_fin`)**: embedding
  `⟨F⟩` into a finite product of `Equiv.Perm (Fin M)` indexed by the finite set of local action
  signatures proves `TauCeti.Group.IsLocallyFinite (orbitSetStabilizer p (quasiHalfLine f))`.
-/

public section

noncomputable section

open Set Function Filter
open scoped Pointwise

namespace Papers.arxiv_2101_02042

/-! ### 1. Permutation-Group Embedding and Local Finiteness (`prop:stab_loc_fin`) -/

section StabilizerLocallyFiniteSection

private lemma dist_mem_support_le_first {V : Type*} {Γ : SimpleGraph V} {a b u : V}
    (w : Γ.Walk a b) (hu : u ∈ w.support) : Γ.dist a u ≤ w.length := by
  induction w with
  | nil =>
    rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hu
    subst hu; simp
  | @cons x y z hadj w' ih =>
    rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hu
    rcases hu with rfl | hu'
    · simp
    · have hxy : Γ.dist x y ≤ 1 := (SimpleGraph.dist_eq_one_iff_adj.mpr hadj).le
      have hxu : Γ.dist x u ≤ Γ.dist x y + Γ.dist y u := hadj.reachable.dist_triangle_left _
      have := ih hu'
      rw [SimpleGraph.Walk.length_cons]
      omega

private lemma walk_geod_segment {V : Type*} {Γ : SimpleGraph V}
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

private lemma perm_smul_eq_self_iff {X : Type*} (σ : Equiv.Perm X) (A : Set X) :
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

private def toPermFinM_hom (k M : ℕ) (hk : k ≤ M) : Equiv.Perm (Fin k) →* Equiv.Perm (Fin M) where
  toFun σ :=
    { toFun := fun j ↦
        if hj : j.1 < k then ⟨(σ ⟨j.1, hj⟩).1, lt_of_lt_of_le (σ ⟨j.1, hj⟩).2 hk⟩ else j
      invFun := fun j ↦
        if hj : j.1 < k then ⟨(σ⁻¹ ⟨j.1, hj⟩).1, lt_of_lt_of_le (σ⁻¹ ⟨j.1, hj⟩).2 hk⟩ else j
      left_inv := fun j ↦ by
        by_cases hj : j.1 < k
        · ext; simp [hj, (σ ⟨j.1, hj⟩).2]
        · simp [hj]
      right_inv := fun j ↦ by
        by_cases hj : j.1 < k
        · ext; simp [hj]
        · simp [hj] }
  map_one' := by ext j; by_cases hj : j.1 < k <;> simp
  map_mul' σ τ := by
    ext j
    by_cases hj : j.1 < k
    · simp [hj, (τ ⟨j.1, hj⟩).2]
    · simp [hj]

private lemma toPermFinM_injective (k M : ℕ) (hk : k ≤ M) :
    Function.Injective (toPermFinM_hom k M hk) := by
  intro σ τ hst
  ext j
  have h := congrArg (fun ρ : Equiv.Perm (Fin M) ↦ (ρ ⟨j.1, lt_of_lt_of_le j.2 hk⟩).1) hst
  simpa [toPermFinM_hom, j.2] using h

private lemma finite_closure_of_invariant_slices {G Ω : Type*} [Group G] [TopologicalSpace Ω]
    [CompactSpace Ω] [T2Space Ω] [MulAction G Ω] [MulAction.IsMinimal G Ω] (p : Ω)
    (F : Finset (MulAction.topologicalFullGroup G Ω)) (Z : ℤ → Set (MulAction.orbit G p))
    (M : ℕ) (hZ_fin : ∀ i : ℤ, (Z i).Finite)
    (hZ_card : ∀ i : ℤ, (hZ_fin i).toFinset.card ≤ M)
    (hcover : ∀ x : MulAction.orbit G p, ∃ i : ℤ, x ∈ Z i)
    (hF_Z : ∀ i : ℤ, ∀ φ ∈ F, ∀ x : MulAction.orbit G p,
      (epsOrbitHom p φ).1 x ∈ Z i ↔ x ∈ Z i) :
    Finite (Subgroup.closure (F : Set (MulAction.topologicalFullGroup G Ω))) := by
  classical
  let H := Subgroup.closure (F : Set (MulAction.topologicalFullGroup G Ω))
  have hH_Z : ∀ (i : ℤ) (φ : H) (x : MulAction.orbit G p),
      (epsOrbitHom p φ.1).1 x ∈ Z i ↔ x ∈ Z i := by
    intro i ⟨φ, hφ⟩
    refine Subgroup.closure_induction
      (p := fun ψ _ ↦ ∀ x : MulAction.orbit G p, (epsOrbitHom p ψ).1 x ∈ Z i ↔ x ∈ Z i)
      (fun ψ hψ x ↦ hF_Z i ψ hψ x) (fun x ↦ by simp) ?_ ?_ hφ
    · intro a b _ _ ha hb x
      change (epsOrbitHom p (a * b)).1 x ∈ Z i ↔ x ∈ Z i
      rw [MonoidHom.map_mul]; exact (ha _).trans (hb x)
    · intro a _ ha x
      change (epsOrbitHom p a⁻¹).1 x ∈ Z i ↔ x ∈ Z i
      have hback : (epsOrbitHom p a).1 ((epsOrbitHom p a⁻¹).1 x) = x := by
        change ((epsOrbitHom p a * epsOrbitHom p a⁻¹ : _).1 x) = x
        rw [← MonoidHom.map_mul, mul_inv_cancel, map_one]; rfl
      rw [← hback, ha ((epsOrbitHom p a⁻¹).1 x), hback]
  let ρZ : ∀ i : ℤ, H →* Equiv.Perm ((hZ_fin i).toFinset) := fun i ↦
    { toFun := fun φ ↦
        { toFun := fun x ↦ ⟨(epsOrbitHom p φ.1).1 x.1,
            (hZ_fin i).mem_toFinset.mpr ((hH_Z i φ x.1).mpr ((hZ_fin i).mem_toFinset.mp x.2))⟩
          invFun := fun x ↦ ⟨(epsOrbitHom p φ⁻¹.1).1 x.1,
            (hZ_fin i).mem_toFinset.mpr ((hH_Z i φ⁻¹ x.1).mpr ((hZ_fin i).mem_toFinset.mp x.2))⟩
          left_inv := fun x ↦ Subtype.ext (by
            change ((epsOrbitHom p φ⁻¹.1 * epsOrbitHom p φ.1 : _).1 x.1) = x.1
            rw [← MonoidHom.map_mul, Subgroup.coe_inv, inv_mul_cancel, map_one]; rfl)
          right_inv := fun x ↦ Subtype.ext (by
            change ((epsOrbitHom p φ.1 * epsOrbitHom p φ⁻¹.1 : _).1 x.1) = x.1
            rw [← MonoidHom.map_mul, Subgroup.coe_inv, mul_inv_cancel, map_one]; rfl) }
      map_one' := by ext x; simp
      map_mul' := fun φ ψ ↦ by ext x; simp }
  let eFin : ∀ i : ℤ, (hZ_fin i).toFinset ≃ Fin (hZ_fin i).toFinset.card :=
    fun i ↦ Finset.equivFin _
  let ρ : ∀ i : ℤ, H →* Equiv.Perm (Fin M) := fun i ↦
    (toPermFinM_hom _ M (hZ_card i)).comp
      ((Equiv.permCongrHom (eFin i)).toMonoidHom.comp (ρZ i))
  have hρ_inj : ∀ {i : ℤ} {φ ψ : H}, ρ i φ = ρ i ψ →
      ∀ x ∈ Z i, (epsOrbitHom p φ.1).1 x = (epsOrbitHom p ψ.1).1 x := by
    intro i φ ψ heq x hxZ
    have h1 := toPermFinM_injective _ M (hZ_card i) heq
    have h2 : ρZ i φ = ρZ i ψ := by
      refine Equiv.Perm.ext fun y ↦ ?_
      have hcon := congrArg (fun σ : Equiv.Perm (Fin (hZ_fin i).toFinset.card) ↦
        (eFin i).symm (σ (eFin i y))) h1
      simpa using hcon
    have h3 := congrArg (fun σ : Equiv.Perm ((hZ_fin i).toFinset) ↦
      (σ ⟨x, (hZ_fin i).mem_toFinset.mpr hxZ⟩).1) h2
    simpa [ρZ] using h3
  let Sig := ↥F → Equiv.Perm (Fin M)
  let sig : ℤ → Sig := fun i s ↦ ρ i ⟨s.1, Subgroup.subset_closure s.2⟩
  have hsig_eq : ∀ {i j : ℤ}, sig i = sig j → ∀ φ : H, ρ i φ = ρ j φ := by
    intro i j hij ⟨φ, hφ⟩
    refine Subgroup.closure_induction
      (p := fun ψ (hψ : ψ ∈ (H : Set (MulAction.topologicalFullGroup G Ω))) ↦
        ρ i ⟨ψ, hψ⟩ = ρ j ⟨ψ, hψ⟩)
      (fun s hs ↦ congrFun hij ⟨s, hs⟩)
      (by change ρ i 1 = ρ j 1; simp only [map_one]) ?_ ?_ hφ
    · intro a b ha hb h1 h2
      calc
        ρ i ⟨a * b, Subgroup.mul_mem _ ha hb⟩ = ρ i ⟨a, ha⟩ * ρ i ⟨b, hb⟩ :=
          (ρ i).map_mul ⟨a, ha⟩ ⟨b, hb⟩
        _ = ρ j ⟨a, ha⟩ * ρ j ⟨b, hb⟩ := by rw [h1, h2]
        _ = ρ j ⟨a * b, Subgroup.mul_mem _ ha hb⟩ := ((ρ j).map_mul ⟨a, ha⟩ ⟨b, hb⟩).symm
    · intro a ha h1
      calc
        ρ i ⟨a⁻¹, Subgroup.inv_mem _ ha⟩ = (ρ i ⟨a, ha⟩)⁻¹ := (ρ i).map_inv ⟨a, ha⟩
        _ = (ρ j ⟨a, ha⟩)⁻¹ := by rw [h1]
        _ = ρ j ⟨a⁻¹, Subgroup.inv_mem _ ha⟩ := ((ρ j).map_inv ⟨a, ha⟩).symm
  let Φ : H → Set.range sig → Equiv.Perm (Fin M) := fun φ τ ↦ ρ τ.2.choose φ
  have hΦ_inj : Function.Injective Φ := fun φ ψ hφψ ↦ by
    apply Subtype.ext
    apply epsOrbitHom_injective p
    apply Subtype.ext
    refine Equiv.Perm.ext fun x ↦ ?_
    obtain ⟨i, hi⟩ := hcover x
    let τ : Set.range sig := ⟨sig i, ⟨i, rfl⟩⟩
    have hτ_eq : sig τ.2.choose = sig i := τ.2.choose_spec
    have hρ_eq : ρ i φ = ρ i ψ := by
      have hchoose : ρ τ.2.choose φ = ρ τ.2.choose ψ := congrFun hφψ τ
      rw [← hsig_eq hτ_eq φ, hchoose, hsig_eq hτ_eq ψ]
    exact hρ_inj hρ_eq x hi
  have _ : Finite (Set.range sig → Equiv.Perm (Fin M)) := Pi.finite
  exact Finite.of_injective Φ hΦ_inj

private lemma finite_closure_of_stabilizer_finset {G Ω : Type*} [Group G]
    [TopologicalSpace Ω] [CompactSpace Ω] [T2Space Ω] [MulAction G Ω] [ContinuousConstSMul G Ω]
    [MulAction.IsMinimal G Ω] {S : Finset G} (hGen : Subgroup.closure (S : Set G) = ⊤)
    {p : Ω} (hp : IsActionContinuityPoint G Ω p) {α β γ : ℝ} {f : MulAction.orbit G p → ℤ}
    (hf : IntQuasiIsometry
      (SimpleGraph.leftSchreier G (X := MulAction.orbit G p) (S : Set G)) α β γ f)
    {Y : Set (MulAction.orbit G p)} (hY_inf : Y.Infinite) (hYc_inf : Yᶜ.Infinite)
    (hdY_fin : (graphBoundary
      (SimpleGraph.leftSchreier G (X := MulAction.orbit G p) (S : Set G)) Y).Finite)
    (F : Finset (MulAction.topologicalFullGroup G Ω))
    (hF_stab : ∀ φ ∈ F, φ ∈ orbitSetStabilizer p Y) :
    Finite (Subgroup.closure (F : Set (MulAction.topologicalFullGroup G Ω))) := by
  classical
  let Γ := SimpleGraph.leftSchreier G (X := MulAction.orbit G p) (S : Set G)
  let _ : Γ.LocallyFinite := SimpleGraph.locallyFiniteLeftSchreier _ S.finite_toSet
  have hconn : Γ.Connected := schreierOrbitConnected hGen p
  let p₀ : MulAction.orbit G p := ⟨p, MulAction.mem_orbit_self p⟩
  have hYc_fin : (graphBoundary Γ Yᶜ).Finite := finite_graphBoundary_compl_of_finite hdY_fin
  obtain ⟨ℓ₀, hℓ₀⟩ := exists_biInfiniteGeodesic_of_intQuasiIsometry hconn hf
  let m : ℕ := mGeodConst α β
  have hm1 : 1 ≤ m := one_le_mGeodConst hf.one_le hf.nonneg_beta
  have hm₀ : ∀ x, ∃ k : ℤ, Γ.dist x (ℓ₀ k) ≤ m := fun x ↦ by
    obtain ⟨k, hk⟩ := subset_graphNbhd_biInfiniteGeodesic_of_intQuasiIsometry hconn hf hℓ₀ x
    exact ⟨k, SimpleGraph.dist_comm.trans_le ((mem_graphBall_iff_dist_le_of_connected hconn).mp hk)⟩
  have huniq := unique_end_of_infinite_compl_finite_boundary hconn hℓ₀ hm₀ hY_inf hYc_inf hdY_fin
  have hYc_end := exists_end_of_infinite_finite_boundary hconn hℓ₀ hm₀ hYc_inf hYc_fin
  obtain ⟨ℓ, hℓ, hPosY, hNegYc, hm⟩ :
      ∃ ℓ : ℤ → MulAction.orbit G p, IsBiInfiniteGeodesic Γ ℓ ∧
        PosEndIn ℓ Y ∧ NegEndIn ℓ Yᶜ ∧
        ∀ x : MulAction.orbit G p, ∃ k : ℤ, Γ.dist x (ℓ k) ≤ m := by
    rcases huniq with ⟨hpos, _⟩ | ⟨hneg, _⟩
    · exact ⟨ℓ₀, hℓ₀, hpos, hYc_end.resolve_left (not_posEndIn_compl hpos), hm₀⟩
    · refine ⟨fun k ↦ ℓ₀ (-k), hℓ₀.neg, posEndIn_neg_iff.mpr hneg,
        negEndIn_neg_iff.mpr (hYc_end.resolve_right (not_negEndIn_compl hneg)), fun x ↦ ?_⟩
      obtain ⟨k, hk⟩ := hm₀ x
      exact ⟨-k, by simpa using hk⟩
  obtain ⟨R, hR⟩ := SimpleGraph.exists_subset_graphBall_of_finite hconn p₀ (hdY_fin.union hYc_fin)
  have hdY_R : graphBoundary Γ Y ⊆ Γ.graphBall p₀ R := Set.subset_union_left.trans hR
  have hdYc_R : graphBoundary Γ Yᶜ ⊆ Γ.graphBall p₀ R := Set.subset_union_right.trans hR
  let n : ℕ := 1 + stabRadiusBound m R (F.sup (cocycleWordDisp (S : Set G)))
  have hn0 : stabRadiusBound m R 0 < n := by simp only [n, stabRadiusBound_def]; omega
  have hn : ∀ φ ∈ F, stabRadiusBound m R (cocycleWordDisp (S : Set G) φ) < n := fun φ hφ ↦ by
    have := Finset.le_sup (f := cocycleWordDisp (S : Set G)) hφ
    simp only [n, stabRadiusBound_def]; omega
  have hRn : R < n := by
    have : 6 * m + R < n := by simpa [stabRadiusBound_def] using hn0
    omega
  obtain ⟨r, hr⟩ := ubiquitous_pattern_at_continuityPoint hGen hp F n
  let half : ℕ := r + n + m + 1
  let step : ℕ := 2 * half
  let y : ℤ → MulAction.orbit G p := fun i ↦ ℓ (i * (step : ℤ))
  have hzi : ∀ i : ℤ, ∃ z ∈ Γ.graphBall (y i) r,
      SameLocalAction S n (F : Set (MulAction.topologicalFullGroup G Ω)) p z.1 :=
    fun i ↦ hr (y i)
  let z : ℤ → MulAction.orbit G p := fun i ↦ (hzi i).choose
  have hz_ball : ∀ i : ℤ, z i ∈ Γ.graphBall (y i) r := fun i ↦ (hzi i).choose_spec.1
  have hYi : ∀ i : ℤ, ∃ Yz : Set (MulAction.orbit G p),
      graphBoundary Γ Yz ⊆ Γ.graphBall (z i) R ∧
      graphBoundary Γ Yzᶜ ⊆ Γ.graphBall (z i) R ∧
      PosEndIn ℓ Yz ∧ ¬ NegEndIn ℓ Yz ∧ NegEndIn ℓ Yzᶜ ∧
      ∀ φ ∈ F, φ ∈ orbitSetStabilizer p Yz :=
    fun i ↦ exists_translated_quasiHalfLine_invariant hGen hℓ hm1 hm hY_inf hYc_inf hdY_R hdYc_R F
      hF_stab hn0 hn (hzi i).choose_spec.2
  let Yseq : ℤ → Set (MulAction.orbit G p) := fun i ↦ (hYi i).choose
  have hBd_pos : ∀ i : ℤ, graphBoundary Γ (Yseq i) ⊆ Γ.graphBall (z i) n := fun i ↦
    (hYi i).choose_spec.1.trans (SimpleGraph.graphBall_mono hRn.le)
  have hBd_neg : ∀ i : ℤ, graphBoundary Γ (Yseq i)ᶜ ⊆ Γ.graphBall (z i) n := fun i ↦
    (hYi i).choose_spec.2.1.trans (SimpleGraph.graphBall_mono hRn.le)
  have hPos_Yseq : ∀ i : ℤ, PosEndIn ℓ (Yseq i) := fun i ↦ (hYi i).choose_spec.2.2.1
  have hNeg_Yseqc : ∀ i : ℤ, NegEndIn ℓ (Yseq i)ᶜ := fun i ↦ (hYi i).choose_spec.2.2.2.2.1
  have hF_Yseq : ∀ i : ℤ, ∀ φ ∈ F, φ ∈ orbitSetStabilizer p (Yseq i) :=
    fun i ↦ (hYi i).choose_spec.2.2.2.2.2
  have hfar_of_ge : ∀ (i k : ℤ) (u : MulAction.orbit G p),
      (half : ℕ) ≤ (k - i * (step : ℤ)).natAbs → u ∈ Γ.graphBall (z i) n →
      m + 1 ≤ Γ.dist (ℓ k) u :=
    fun i k u hk hu ↦ by
      have hyz : Γ.dist (y i) (z i) ≤ r :=
        (mem_graphBall_iff_dist_le_of_connected hconn).mp (hz_ball i)
      have hzu : Γ.dist (z i) u ≤ n :=
        (mem_graphBall_iff_dist_le_of_connected hconn).mp hu
      have hyk : Γ.dist (ℓ k) (y i) = (k - i * (step : ℤ)).natAbs := hℓ.dist_apply k (i * step)
      have htri1 := hconn.dist_triangle (u := ℓ k) (v := u) (w := y i)
      have htri2 := hconn.dist_triangle (u := u) (v := z i) (w := y i)
      rw [SimpleGraph.dist_comm (u := u) (v := z i), SimpleGraph.dist_comm (u := z i) (v := y i)]
        at htri2
      omega
  have hwalk_ray_disj : ∀ (i a b : ℤ),
      (∀ t : ℤ, min a b ≤ t → t ≤ max a b → (half : ℕ) ≤ (t - i * (step : ℤ)).natAbs) →
      ∃ w : Γ.Walk (ℓ a) (ℓ b), ∀ v ∈ w.support, v ∉ graphBoundary Γ (Yseq i) ∧
        v ∉ graphBoundary Γ (Yseq i)ᶜ := fun i a b ht_ge ↦ by
    obtain ⟨w, hw⟩ := walk_geod_segment hℓ a b
    refine ⟨w, fun v hv ↦ ?_⟩
    obtain ⟨t, rfl, ht1, ht2⟩ := hw v hv
    have hge := ht_ge t ht1 ht2
    exact ⟨fun hbd ↦ by have := hfar_of_ge i t (ℓ t) hge (hBd_pos i hbd); simp at this,
      fun hbd ↦ by have := hfar_of_ge i t (ℓ t) hge (hBd_neg i hbd); simp at this⟩
  have hnot_mem_Yseq : ∀ (i : ℤ) {x : MulAction.orbit G p} {k : ℤ},
      Γ.dist x (ℓ k) ≤ m → k ≤ i * (step : ℤ) - (half : ℤ) → x ∉ Yseq i := by
    intro i x k hdx hk_le hxY
    obtain ⟨K₀, hK₀⟩ := negEndIn_iff.mp (hNeg_Yseqc i)
    let K : ℤ := min k K₀
    have hK_mem : ℓ K ∈ (Yseq i)ᶜ := hK₀ K (min_le_right _ _)
    obtain ⟨w₁, hw₁⟩ := exists_walk_of_dist_le hconn hdx
    obtain ⟨w₂, hw₂⟩ := hwalk_ray_disj i k K fun t ht1 ht2 ↦ by
      have : t ≤ k := by rw [max_eq_left (min_le_left k K₀)] at ht2; exact ht2
      omega
    have hw₁_disj : ∀ v ∈ w₁.support, v ∉ graphBoundary Γ (Yseq i) := fun v hv hbd ↦ by
      have hvx := (dist_mem_support_le_first w₁.reverse
        (by simpa [SimpleGraph.Walk.support_reverse] using hv)).trans
        ((SimpleGraph.Walk.length_reverse w₁).symm ▸ hw₁)
      have hge := hfar_of_ge i k v (by omega) (hBd_pos i hbd)
      omega
    have hℓk_mem : ℓ k ∈ Yseq i := (mem_iff_mem_of_walk_disjoint_graphBoundary w₁ hw₁_disj).mp hxY
    have hℓK_mem : ℓ K ∈ Yseq i :=
      (mem_iff_mem_of_walk_disjoint_graphBoundary w₂ fun v hv ↦ (hw₂ v hv).1).mp hℓk_mem
    exact hK_mem hℓK_mem
  have hmem_Yseq : ∀ (i : ℤ) {x : MulAction.orbit G p} {k : ℤ},
      Γ.dist x (ℓ k) ≤ m → i * (step : ℤ) + (half : ℤ) ≤ k → x ∈ Yseq i := by
    intro i x k hdx hk_ge
    obtain ⟨K₀, hK₀⟩ := posEndIn_iff.mp (hPos_Yseq i)
    let K : ℤ := max k K₀
    have hK_mem : ℓ K ∈ Yseq i := hK₀ K (le_max_right _ _)
    obtain ⟨w₁, hw₁⟩ := exists_walk_of_dist_le hconn hdx
    obtain ⟨w₂, hw₂⟩ := hwalk_ray_disj i k K fun t ht1 ht2 ↦ by
      have : k ≤ t := by rw [min_eq_left (le_max_left k K₀)] at ht1; exact ht1
      omega
    have hw₁_disj : ∀ v ∈ w₁.support, v ∉ graphBoundary Γ (Yseq i) := fun v hv hbd ↦ by
      have hvx := (dist_mem_support_le_first w₁.reverse
        (by simpa [SimpleGraph.Walk.support_reverse] using hv)).trans
        ((SimpleGraph.Walk.length_reverse w₁).symm ▸ hw₁)
      have hge := hfar_of_ge i k v (by omega) (hBd_pos i hbd)
      omega
    have hℓk_mem : ℓ k ∈ Yseq i :=
      (mem_iff_mem_of_walk_disjoint_graphBoundary w₂ fun v hv ↦ (hw₂ v hv).1).mpr hK_mem
    exact (mem_iff_mem_of_walk_disjoint_graphBoundary w₁ hw₁_disj).mpr hℓk_mem
  -- Claim 3.24: `Yseq (i + 1) ⊆ Yseq i`.
  have hY_anti : ∀ i : ℤ, Yseq (i + 1) ⊆ Yseq i := fun i x hx ↦ by
    let mid : ℤ := i * (step : ℤ) + (half : ℤ)
    have hstep_succ : (i + 1) * (step : ℤ) = i * (step : ℤ) + 2 * (half : ℤ) := by
      dsimp only [step]; push_cast; ring
    have hmid_le : mid ≤ (i + 1) * (step : ℤ) - (half : ℤ) := by
      dsimp only [mid]; omega
    have hmid_in : ℓ mid ∈ Yseq i :=
      hmem_Yseq i (by simp : Γ.dist (ℓ mid) (ℓ mid) ≤ m) le_rfl
    have hmid_out : ℓ mid ∉ Yseq (i + 1) :=
      hnot_mem_Yseq (i + 1) (by simp : Γ.dist (ℓ mid) (ℓ mid) ≤ m) hmid_le
    obtain ⟨kx, hkx⟩ := hm x
    obtain ⟨w₁, hw₁⟩ := exists_walk_of_dist_le hconn hkx
    by_cases hside : mid ≤ kx
    · obtain ⟨w₂, hw₂⟩ := hwalk_ray_disj i kx mid fun t ht1 ht2 ↦ by
        have : mid ≤ t := by rw [min_eq_right hside] at ht1; exact ht1
        dsimp only [mid] at this; omega
      have hw₁_disj : ∀ v ∈ w₁.support, v ∉ graphBoundary Γ (Yseq i) := fun v hv hbd ↦ by
        have hvx := (dist_mem_support_le_first w₁.reverse
          (by simpa [SimpleGraph.Walk.support_reverse] using hv)).trans
          ((SimpleGraph.Walk.length_reverse w₁).symm ▸ hw₁)
        have hge := hfar_of_ge i kx v (by dsimp only [mid] at hside; omega) (hBd_pos i hbd)
        omega
      have hℓkx_in : ℓ kx ∈ Yseq i :=
        (mem_iff_mem_of_walk_disjoint_graphBoundary w₂ fun v hv ↦ (hw₂ v hv).1).mpr hmid_in
      exact (mem_iff_mem_of_walk_disjoint_graphBoundary w₁ hw₁_disj).mpr hℓkx_in
    · have hside' : kx ≤ mid := le_of_not_ge hside
      obtain ⟨w₂, hw₂⟩ := hwalk_ray_disj (i + 1) kx mid fun t ht1 ht2 ↦ by
        have : t ≤ mid := by rw [max_eq_right hside'] at ht2; exact ht2
        dsimp only [mid] at this; omega
      have hw₁_disj : ∀ v ∈ w₁.support, v ∉ graphBoundary Γ (Yseq (i + 1)) := fun v hv hbd ↦ by
        have hvx := (dist_mem_support_le_first w₁.reverse
          (by simpa [SimpleGraph.Walk.support_reverse] using hv)).trans
          ((SimpleGraph.Walk.length_reverse w₁).symm ▸ hw₁)
        have hge := hfar_of_ge (i + 1) kx v (by dsimp only [mid] at hside'; omega)
          (hBd_pos (i + 1) hbd)
        omega
      have hℓkx_in : ℓ kx ∈ Yseq (i + 1) :=
        (mem_iff_mem_of_walk_disjoint_graphBoundary w₁ hw₁_disj).mp hx
      have hmid_in' : ℓ mid ∈ Yseq (i + 1) :=
        (mem_iff_mem_of_walk_disjoint_graphBoundary w₂ fun v hv ↦ (hw₂ v hv).1).mp hℓkx_in
      exact absurd hmid_in' hmid_out
  -- Claim 3.25: each slice `Z i := Yseq i \ Yseq (i + 1)` is finite with uniform bound `M`.
  let Z : ℤ → Set (MulAction.orbit G p) := fun i ↦ Yseq i \ Yseq (i + 1)
  let Rslice : ℕ := step + half + m
  let M : ℕ := (2 * S.card + 1) ^ Rslice
  have hZ_sub : ∀ i : ℤ, Z i ⊆ Γ.graphBall (y i) Rslice := fun i x ⟨hx1, hx2⟩ ↦ by
    obtain ⟨kx, hkx⟩ := hm x
    have hgt : i * (step : ℤ) - (half : ℤ) < kx := by
      by_contra! hle
      exact hnot_mem_Yseq i hkx hle hx1
    have hlt : kx < (i + 1) * (step : ℤ) + (half : ℤ) := by
      by_contra! hge
      exact hx2 (hmem_Yseq (i + 1) hkx hge)
    have hdyx : Γ.dist (y i) (ℓ kx) ≤ step + half := by
      rw [show y i = ℓ (i * (step : ℤ)) from rfl, hℓ.dist_apply]
      have hnext : (i + 1) * (step : ℤ) = i * (step : ℤ) + (step : ℤ) := by ring
      rw [hnext] at hlt
      omega
    have htri := hconn.dist_triangle (u := y i) (v := ℓ kx) (w := x)
    rw [SimpleGraph.dist_comm (u := ℓ kx) (v := x)] at htri
    exact (mem_graphBall_iff_dist_le_of_connected hconn).mpr (by omega)
  have hZ_fin : ∀ i : ℤ, (Z i).Finite := fun i ↦
    (SimpleGraph.finite_graphBall Γ (y i) Rslice).subset (hZ_sub i)
  have hdeg : ∀ v : MulAction.orbit G p, Γ.degree v ≤ 2 * S.card := fun v ↦ by
    have h1 := SimpleGraph.degree_leftSchreier_le G (X := MulAction.orbit G p)
      S.finite_toSet v
    have hfin_eq : S.finite_toSet.toFinset = S := by ext g; simp
    simpa [hfin_eq] using h1
  have hZ_card : ∀ i : ℤ, (hZ_fin i).toFinset.card ≤ M := fun i ↦ by
    have hsub' : Z i ⊆ {q : MulAction.orbit G p | Γ.dist (y i) q ≤ Rslice} := fun x hx ↦
      (mem_graphBall_iff_dist_le_of_connected hconn).mp (hZ_sub i hx)
    have hball_fin : {q : MulAction.orbit G p | Γ.dist (y i) q ≤ Rslice}.Finite :=
      (SimpleGraph.finite_graphBall Γ (y i) Rslice).subset fun _ hx ↦
        (mem_graphBall_iff_dist_le_of_connected hconn).mpr hx
    have hncard : (Z i).ncard ≤ {q : MulAction.orbit G p | Γ.dist (y i) q ≤ Rslice}.ncard :=
      Set.ncard_le_ncard hsub' hball_fin
    have hball := SimpleGraph.ncard_dist_le_pow_maxDegree Γ hconn hdeg (y i) Rslice
    rw [Set.ncard_eq_toFinset_card (Z i) (hZ_fin i)] at hncard
    exact hncard.trans hball
  -- Covering: `⋃ i, Z i = Set.univ`.
  have hcover : ∀ x : MulAction.orbit G p, ∃ i : ℤ, x ∈ Z i := fun x ↦ by
    obtain ⟨kx, hkx⟩ := hm x
    let ilo : ℤ := -(kx.natAbs : ℤ) - (half : ℤ) - 1
    let ihi : ℤ := (kx.natAbs : ℤ) + (half : ℤ) + 1
    have hstep2 : (2 : ℤ) ≤ (step : ℤ) := by dsimp only [step, half]; omega
    have hpos_k : (0 : ℤ) ≤ (kx.natAbs : ℤ) + (half : ℤ) + 1 := by positivity
    have hmul : (2 : ℤ) * ((kx.natAbs : ℤ) + (half : ℤ) + 1) ≤
        ((kx.natAbs : ℤ) + (half : ℤ) + 1) * (step : ℤ) := by nlinarith
    have hlo : x ∈ Yseq ilo := by
      refine hmem_Yseq ilo hkx ?_
      have heq : ilo * (step : ℤ) = -(((kx.natAbs : ℤ) + (half : ℤ) + 1) * (step : ℤ)) := by
        dsimp only [ilo]; ring
      have hkx_abs : -(kx.natAbs : ℤ) ≤ kx := by omega
      omega
    have hhi : x ∉ Yseq ihi := by
      refine hnot_mem_Yseq ihi hkx ?_
      have heq : ihi * (step : ℤ) = ((kx.natAbs : ℤ) + (half : ℤ) + 1) * (step : ℤ) := rfl
      have hkx_abs : kx ≤ (kx.natAbs : ℤ) := Int.le_natAbs
      omega
    have hex_i : ∀ (d : ℕ) (a : ℤ), x ∈ Yseq a → x ∉ Yseq (a + d) →
        ∃ i : ℤ, x ∈ Yseq i ∧ x ∉ Yseq (i + 1) := by
      intro d
      induction d with
      | zero => intro a ha hna; simp only [Nat.cast_zero, add_zero] at hna; exact absurd ha hna
      | succ d ih =>
        intro a ha hna
        by_cases hnext : x ∈ Yseq (a + 1)
        · have hna' : x ∉ Yseq ((a + 1) + d) := by
            rwa [add_assoc, add_comm (1 : ℤ) (d : ℤ), ← Nat.cast_add_one]
          exact ih (a + 1) hnext hna'
        · exact ⟨a, ha, hnext⟩
    have hle_lh : ilo ≤ ihi := by omega
    obtain ⟨d, hd⟩ : ∃ d : ℕ, ihi = ilo + d := ⟨(ihi - ilo).toNat, by omega⟩
    exact hex_i d ilo hlo (hd ▸ hhi)
  have hF_Z : ∀ i : ℤ, ∀ φ ∈ F, ∀ x : MulAction.orbit G p,
      (epsOrbitHom p φ).1 x ∈ Z i ↔ x ∈ Z i := fun i φ hφ x ↦ by
    have h1 := (perm_smul_eq_self_iff (epsOrbitHom p φ).1 (Yseq i)).mp
      (mem_orbitSetStabilizer_iff.mp (hF_Yseq i φ hφ)) x
    have h2 := (perm_smul_eq_self_iff (epsOrbitHom p φ).1 (Yseq (i + 1))).mp
      (mem_orbitSetStabilizer_iff.mp (hF_Yseq (i + 1) φ hφ)) x
    simp only [Z, Set.mem_sdiff, h1, h2]
  exact finite_closure_of_invariant_slices p F Z M hZ_fin hZ_card hcover hF_Z

/-- Local finiteness of `orbitSetStabilizer p Y` for any bi-infinite cut `Y` with finite boundary
around an action continuity point `p` whose orbit Schreier graph is `IntQuasiIsometric` to `ℤ`.
-/
theorem locallyFinite_orbitSetStabilizer_of_finite_boundary {G Ω : Type*} [Group G]
    [TopologicalSpace Ω] [CompactSpace Ω] [T2Space Ω] [MulAction G Ω] [ContinuousConstSMul G Ω]
    [MulAction.IsMinimal G Ω] {S : Finset G} (hGen : Subgroup.closure (S : Set G) = ⊤)
    {p : Ω} (hp : IsActionContinuityPoint G Ω p) {α β γ : ℝ} {f : MulAction.orbit G p → ℤ}
    (hf : IntQuasiIsometry
      (SimpleGraph.leftSchreier G (X := MulAction.orbit G p) (S : Set G)) α β γ f)
    {Y : Set (MulAction.orbit G p)} (hY_inf : Y.Infinite) (hYc_inf : Yᶜ.Infinite)
    (hdY_fin : (graphBoundary
      (SimpleGraph.leftSchreier G (X := MulAction.orbit G p) (S : Set G)) Y).Finite) :
    TauCeti.Group.IsLocallyFinite (orbitSetStabilizer p Y) := by
  classical
  refine TauCeti.Group.IsLocallyFinite.mk fun s hs ↦ ?_
  let F : Finset (MulAction.topologicalFullGroup G Ω) := hs.toFinset.image Subtype.val
  have hF_stab : ∀ φ ∈ F, φ ∈ orbitSetStabilizer p Y := fun φ hφ ↦ by
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hφ
    exact a.2
  have _ : Finite (Subgroup.closure (F : Set (MulAction.topologicalFullGroup G Ω))) :=
    finite_closure_of_stabilizer_finset hGen hp hf hY_inf hYc_inf hdY_fin F hF_stab
  let ι : Subgroup.closure s → Subgroup.closure (F : Set (MulAction.topologicalFullGroup G Ω)) :=
    fun x ↦ ⟨x.1.1, by
      refine Subgroup.closure_induction (p := fun a _ ↦
        a.1 ∈ Subgroup.closure (F : Set (MulAction.topologicalFullGroup G Ω)))
        (fun a ha ↦ Subgroup.subset_closure (Finset.mem_image_of_mem Subtype.val
          (hs.mem_toFinset.mpr ha)))
        (one_mem _) (fun _ _ _ _ h1 h2 ↦ mul_mem h1 h2) (fun _ _ h1 ↦ inv_mem h1) x.2⟩
  exact Finite.of_injective ι fun a b hab ↦
    Subtype.ext (Subtype.ext (congrArg
      (fun w : Subgroup.closure (F : Set (MulAction.topologicalFullGroup G Ω)) ↦ w.1) hab))

/-- **Proposition 3.23 (`prop:stab_loc_fin`)**: for an action continuity point `p` whose orbit
Schreier graph admits an `IntQuasiIsometry` $f$ to $\mathbb{Z}$, the stabilizer
$[[G \curvearrowright \Omega]]_Y$ of `Y = quasiHalfLine f` is locally finite. -/
theorem locallyFinite_orbitSetStabilizer {G Ω : Type*} [Group G]
    [TopologicalSpace Ω] [CompactSpace Ω] [T2Space Ω] [MulAction G Ω] [ContinuousConstSMul G Ω]
    [MulAction.IsMinimal G Ω] {S : Finset G} (hGen : Subgroup.closure (S : Set G) = ⊤)
    {p : Ω} (hp : IsActionContinuityPoint G Ω p) {α β γ : ℝ} {f : MulAction.orbit G p → ℤ}
    (hf : IntQuasiIsometry
      (SimpleGraph.leftSchreier G (X := MulAction.orbit G p) (S : Set G)) α β γ f) :
    TauCeti.Group.IsLocallyFinite (orbitSetStabilizer p (quasiHalfLine f)) := by
  have hconn := schreierOrbitConnected hGen p
  let _ := SimpleGraph.locallyFiniteLeftSchreier (X := MulAction.orbit G p) G S.finite_toSet
  exact locallyFinite_orbitSetStabilizer_of_finite_boundary hGen hp hf
    (infinite_quasiHalfLine hf) (infinite_compl_quasiHalfLine hf)
    (finite_graphBoundary_quasiHalfLine hconn hf)

end StabilizerLocallyFiniteSection

end Papers.arxiv_2101_02042

end

end
