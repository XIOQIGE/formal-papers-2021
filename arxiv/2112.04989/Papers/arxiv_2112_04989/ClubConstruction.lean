module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Neri, Paolo Santonastaso,
   Ferdinando Zullo, "The geometry of one-weight codes in the sum-rank metric",
   arXiv:2112.04989, https://arxiv.org/abs/2112.04989, DOI:
   https://doi.org/10.1016/j.jcta.2022.105703. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_04989.LiftingConstruction

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.FieldTheory.Perfect
import Mathlib.RingTheory.Trace.Basic

/-!
# The Trace $(m - 1)$-Club and Its Lifted One-Weight Sum-Rank Code

Formalization of the trace $(m - 1)$-club construction concluding Section 7.2 (`sec:non-hom2`,
lines 1456–1470) of Alessandro Neri, Paolo Santonastaso, and Ferdinando Zullo, "The geometry of
one-weight codes in the sum-rank metric" (`arXiv:2112.04989`, JCTA 2023), under standard Lean
axioms.

## Main declarations

* `clubLinearMap`, `clubSubspace`, `clubHeadPoint`, `finrank_clubSubspace` (the $F$-linear
  embedding $y \mapsto (y, \mathrm{Tr}_{E/F}(y))$, its range $\mathcal{U} \subseteq E^2$ of
  $F$-dimension $m$, and its head point $\langle (1, 0) \rangle_E$).
* `linearSetWeight_clubSubspace_head`, `linearSetWeight_clubSubspace_le_one_of_ne_head`,
  `ncard_linearSet_clubSubspace_diff_head`, `ncard_linearSet_clubSubspace` (weight $m - 1$ at the
  head point, weight $1$ at each of the remaining $q^{m - 1}$ points of $L_{\mathcal{U}}$, and
  cardinality $|L_{\mathcal{U}}| = q^{m - 1} + 1$).
* `liftingSystem_clubSubspace_spec`, `liftedClubCode_isOneWeight` (applying the lifting
  construction $\mathcal{M}$ of `LiftingConstruction.lean` to $\mathcal{U}$ produces a sum-rank
  nondegenerate one-weight $[\mathbf{n}, 2, d]_{q^m/q}$ code with
  $d = (m - 2) q^{m - 1} + (m - 1) (q^m - q^{m - 1}) + 1$, and for $m \ge 3$ the exact sorted
  block-length profile $\mathbf{n} = (m, m - 1, \dots, m - 1, m - 2, \dots, m - 2)$).

## Source correspondence

* `main.tex` (Section 7.2 / `sec:non-hom2`, lines 1456–1470: trace
  club example).
-/

@[expose] public section

namespace Papers.arxiv_2112_04989

open Function Matrix
open scoped LinearAlgebra.Projectivization

section ClubExample

/-- $F$-linear embedding $y \mapsto (y, \mathrm{Tr}_{E/F}(y))$ from $E$ into $E^2$. -/
noncomputable def clubLinearMap (F E : Type*) [Field F] [Field E] [Algebra F E] :
    E →ₗ[F] (Fin 2 → E) where
  toFun y := ![y, algebraMap F E (Algebra.trace F E y)]
  map_add' x y := by
    ext i; rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;> simp [map_add]
  map_smul' c x := by
    ext i; rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
    · simp [Algebra.smul_def]
    · simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Pi.smul_apply, RingHom.id_apply]
      rw [map_smul, smul_eq_mul, map_mul, Algebra.smul_def]

/-- The $(m - 1)$-club $F$-subspace $\mathcal{U} = \{(y, \mathrm{Tr}_{E/F}(y)) \mid y \in E\}
\subseteq E^2$. -/
noncomputable def clubSubspace (F E : Type*) [Field F] [Field E] [Algebra F E] :
    Submodule F (Fin 2 → E) :=
  LinearMap.range (clubLinearMap F E)

/-- Head point $\langle (1, 0) \rangle_E \in \mathrm{PG}(1, E)$ of `clubSubspace F E`. -/
noncomputable def clubHeadPoint (E : Type*) [Field E] : ℙ E (Fin 2 → E) :=
  Projectivization.mk E ![1, 0] (by simp)

private theorem clubLinearMap_injective (F E : Type*) [Field F] [Field E] [Algebra F E] :
    Function.Injective (clubLinearMap F E) := fun x y hxy ↦ by
  simpa [clubLinearMap] using congrFun hxy 0

/-- The $F$-subspace `clubSubspace F E` has $F$-dimension $[E : F]$. -/
theorem finrank_clubSubspace (F E : Type*) [Field F] [Field E] [Algebra F E] :
    Module.finrank F (clubSubspace F E) = Module.finrank F E :=
  LinearMap.finrank_range_of_inj (clubLinearMap_injective F E)

/-- For a finite separable field extension $E/F$, the head point $\langle (1, 0) \rangle_E$ has
weight $[E : F] - 1$ in $L_{\mathrm{clubSubspace}\,F\,E}$. -/
theorem linearSetWeight_clubSubspace_head (F E : Type*) [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] [Algebra.IsSeparable F E] :
    Projectivization.linearSetWeight E (clubSubspace F E) (clubHeadPoint E) =
      Module.finrank F E - 1 := by
  rw [Projectivization.linearSetWeight_def]
  let K := LinearMap.ker (Algebra.trace F E)
  let I : Submodule F (Fin 2 → E) :=
    (clubHeadPoint E).submodule.restrictScalars F ⊓ clubSubspace F E
  have hmem_I : ∀ x : K, clubLinearMap F E x.1 ∈ I := fun ⟨x, hx⟩ ↦ by
    refine ⟨?_, ⟨x, rfl⟩⟩
    change clubLinearMap F E x ∈ (clubHeadPoint E).submodule
    rw [clubHeadPoint, Projectivization.submodule_mk, Submodule.mem_span_singleton]
    refine ⟨x, ?_⟩
    have htr : Algebra.trace F E x = 0 := hx
    ext i; rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;> simp [clubLinearMap, htr]
  let f : K →ₗ[F] I := ((clubLinearMap F E).domRestrict K).codRestrict I hmem_I
  have hf_bij : Function.Bijective f := by
    refine ⟨fun a b hab ↦ Subtype.ext (clubLinearMap_injective F E (congrArg Subtype.val hab)), ?_⟩
    rintro ⟨v, hv_head, y, rfl⟩
    change clubLinearMap F E y ∈ (clubHeadPoint E).submodule at hv_head
    rw [clubHeadPoint, Projectivization.submodule_mk, Submodule.mem_span_singleton] at hv_head
    obtain ⟨c, hc⟩ := hv_head
    have htr0 : Algebra.trace F E y = 0 := by
      have h1 := congrFun hc 1
      simp only [clubLinearMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_one,
        Matrix.cons_val_zero, Pi.smul_apply, smul_eq_mul, mul_zero] at h1
      exact (map_eq_zero_iff (algebraMap F E) (algebraMap F E).injective).mp h1.symm
    exact ⟨⟨y, htr0⟩, Subtype.ext rfl⟩
  have hfin_eq : Module.finrank F K = Module.finrank F I :=
    (LinearEquiv.ofBijective f hf_bij).finrank_eq
  have hrk := LinearMap.finrank_range_add_finrank_ker (Algebra.trace F E)
  have hrange_top : LinearMap.range (Algebra.trace F E) = ⊤ :=
    LinearMap.range_eq_top.mpr (Algebra.trace_surjective F E)
  rw [hrange_top, finrank_top, Module.finrank_self] at hrk
  change Module.finrank F K = _ at hfin_eq
  rw [hfin_eq] at hrk
  change Module.finrank F I = _
  omega

/-- Every projective point $P \ne \langle (1, 0) \rangle_E$ has weight at most $1$ in
$L_{\mathrm{clubSubspace}\,F\,E}$. -/
theorem linearSetWeight_clubSubspace_le_one_of_ne_head {F E : Type*}
    [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]
    {P : ℙ E (Fin 2 → E)} (hP : P ≠ clubHeadPoint E) :
    Projectivization.linearSetWeight E (clubSubspace F E) P ≤ 1 := by
  have _ : FiniteDimensional F (Fin 2 → E) := Module.Finite.trans E (Fin 2 → E)
  rw [Projectivization.linearSetWeight_def]
  let w := P.rep
  have hw0 : w ≠ 0 := P.rep_ne_zero
  have hw1 : w 1 ≠ 0 := fun h10 ↦ hP <| by
    have hw00 : w 0 ≠ 0 := fun h00 ↦ hw0 (funext (Fin.forall_fin_two.mpr ⟨h00, h10⟩))
    rw [← P.mk_rep, clubHeadPoint, Projectivization.mk_eq_mk_iff]
    refine ⟨Units.mk0 (w 0) hw00, ?_⟩
    ext i; rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
    · simp [w]
    · change (w 0) * 0 = w 1
      rw [mul_zero, h10]
  let v₀ : Fin 2 → E := (w 1)⁻¹ • w
  have hsub : P.submodule.restrictScalars F ⊓ clubSubspace F E ≤ Submodule.span F {v₀} := by
    rintro u ⟨huP, y, rfl⟩
    change clubLinearMap F E y ∈ P.submodule at huP
    rw [P.submodule_eq, Submodule.mem_span_singleton] at huP
    obtain ⟨c, hc⟩ := huP
    have hc1 : c * w 1 = algebraMap F E (Algebra.trace F E y) := by
      simpa [clubLinearMap, w] using congrFun hc 1
    have hc_eq : c = algebraMap F E (Algebra.trace F E y) * (w 1)⁻¹ := by
      rw [← hc1, mul_assoc, mul_inv_cancel₀ hw1, mul_one]
    rw [Submodule.mem_span_singleton]
    refine ⟨Algebra.trace F E y, ?_⟩
    ext i
    have hi := (congrFun hc i).symm
    simp only [Pi.smul_apply, smul_eq_mul, hc_eq] at hi
    rw [hi]
    simp [v₀, w, Algebra.smul_def, mul_assoc]
  have hcard1 : Module.finrank F (Submodule.span F ({v₀} : Set (Fin 2 → E))) ≤ 1 := by
    simpa using finrank_span_le_card (R := F) ({v₀} : Set (Fin 2 → E))
  exact (Submodule.finrank_mono hsub).trans hcard1

/-- Over finite fields $\mathbb{F}_{q^m}/\mathbb{F}_q$, there are exactly $q^{m - 1}$ projective
points in $L_{\mathrm{clubSubspace}\,F\,E} \setminus \{\langle (1, 0) \rangle_E\}$, and each of
them has weight $1$. -/
theorem ncard_linearSet_clubSubspace_diff_head (F E : Type*)
    [Field F] [Fintype F] [Field E] [Finite E] [Algebra F E] :
    let q := Fintype.card F
    let m := Module.finrank F E
    (Projectivization.linearSet E (clubSubspace F E) \ {clubHeadPoint E}).ncard = q ^ (m - 1) ∧
      ∀ P ∈ Projectivization.linearSet E (clubSubspace F E) \ {clubHeadPoint E},
        Projectivization.linearSetWeight E (clubSubspace F E) P = 1 := by
  classical
  dsimp only
  have _ : Fintype E := Fintype.ofFinite E
  have _ : FiniteDimensional F E := Module.Finite.of_finite
  have _ : FiniteDimensional F (Fin 2 → E) := Module.Finite.trans E (Fin 2 → E)
  set S := Projectivization.linearSet E (clubSubspace F E) \ {clubHeadPoint E}
  have hwt1 : ∀ P ∈ S, Projectivization.linearSetWeight E (clubSubspace F E) P = 1 := by
    rintro P ⟨hP_mem, hP_ne⟩
    have hle :=
      linearSetWeight_clubSubspace_le_one_of_ne_head (F := F) (Set.mem_singleton_iff.not.mp hP_ne)
    have hpos :=
      (Projectivization.linearSetWeight_pos_iff_mem_linearSet (F := F) (clubSubspace F E) P).mpr
        hP_mem
    omega
  let T : Set E := { η : E | Algebra.trace F E η = 1 }
  let φ : E → ℙ E (Fin 2 → E) := fun η ↦ Projectivization.mk E ![η, 1] (by simp)
  have hφ_maps : Set.MapsTo φ T S := fun η hη ↦ by
    have htr : Algebra.trace F E η = 1 := hη
    refine ⟨⟨![η, 1], ?_, by simp, rfl⟩, ?_⟩
    · refine ⟨η, ?_⟩
      ext i; rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;> simp [clubLinearMap, htr]
    · simp only [Set.mem_singleton_iff, φ, clubHeadPoint, Projectivization.mk_eq_mk_iff]
      rintro ⟨u, hu⟩
      have h1 := congrFun hu 1
      simp at h1
  have hφ_inj : Set.InjOn φ T := fun η₁ _ η₂ _ h12 ↦ by
    obtain ⟨u, hu⟩ := (Projectivization.mk_eq_mk_iff E _ _ _ _).mp h12
    have hu1 : (u : E) = 1 := by simpa [Units.smul_def] using congrFun hu 1
    have hu0 := congrFun hu 0
    simpa [Units.smul_def, hu1] using hu0.symm
  have hφ_surj : Set.SurjOn φ T S := by
    rintro P ⟨⟨v, ⟨y, rfl⟩, hv0, rfl⟩, hP_ne⟩
    have htr_ne : Algebra.trace F E y ≠ 0 := fun htr0 ↦ hP_ne <| by
      have hy0 : y ≠ 0 := fun h0 ↦ hv0 (by subst h0; simp [clubLinearMap])
      rw [Set.mem_singleton_iff, clubHeadPoint, Projectivization.mk_eq_mk_iff]
      refine ⟨Units.mk0 y hy0, ?_⟩
      ext i; rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
      · simp [clubLinearMap]
      · simp [clubLinearMap, htr0]
    let t := Algebra.trace F E y
    let η : E := t⁻¹ • y
    refine ⟨η, ?_, ?_⟩
    · change Algebra.trace F E (t⁻¹ • y) = 1
      rw [map_smul, smul_eq_mul]
      exact inv_mul_cancel₀ htr_ne
    · simp only [φ, Projectivization.mk_eq_mk_iff]
      have htE : algebraMap F E t ≠ 0 :=
        fun h0 ↦ htr_ne ((map_eq_zero_iff _ (algebraMap F E).injective).mp h0)
      refine ⟨Units.mk0 (algebraMap F E t)⁻¹ (inv_ne_zero htE), ?_⟩
      ext i; rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
      · change (algebraMap F E t)⁻¹ * y = η
        simp [η, Algebra.smul_def]
      · change (algebraMap F E t)⁻¹ * algebraMap F E t = 1
        exact inv_mul_cancel₀ htE
  have hbij : Set.BijOn φ T S := ⟨hφ_maps, hφ_inj, hφ_surj⟩
  have hcard_S : S.ncard = T.ncard := (Set.BijOn.ncard_eq hbij).symm
  obtain ⟨η₀, hη₀⟩ := Algebra.trace_surjective F E 1
  let K : Set E := (LinearMap.ker (Algebra.trace F E) : Set E)
  have hTK : Set.BijOn (fun z : E ↦ z + η₀) K T := by
    refine ⟨fun z hz ↦ ?_, fun z₁ _ z₂ _ h ↦ add_right_cancel h,
      fun η hη ↦ ⟨η - η₀, ?_, sub_add_cancel η η₀⟩⟩
    · change Algebra.trace F E (z + η₀) = 1
      have hz0 : Algebra.trace F E z = 0 := hz
      rw [map_add, hz0, zero_add, hη₀]
    · change Algebra.trace F E (η - η₀) = 0
      have hη1 : Algebra.trace F E η = 1 := hη
      rw [map_sub, hη1, hη₀, sub_self]
  have hcard_T : T.ncard = K.ncard := (Set.BijOn.ncard_eq hTK).symm
  have hrk := LinearMap.finrank_range_add_finrank_ker (Algebra.trace F E)
  have hrange_top : LinearMap.range (Algebra.trace F E) = ⊤ :=
    LinearMap.range_eq_top.mpr (Algebra.trace_surjective F E)
  rw [hrange_top, finrank_top, Module.finrank_self] at hrk
  have hfin_K : Module.finrank F (LinearMap.ker (Algebra.trace F E)) = Module.finrank F E - 1 := by
    omega
  have hcard_K : K.ncard = Fintype.card F ^ (Module.finrank F E - 1) := by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
    exact Module.card_eq_pow_finrank.trans (congrArg _ hfin_K)
  exact ⟨hcard_S.trans (hcard_T.trans hcard_K), hwt1⟩

/-- Over finite fields $\mathbb{F}_{q^m}/\mathbb{F}_q$ with $m \ge 2$, the club linear set
$L_{\mathrm{clubSubspace}\,F\,E}$ has cardinality $q^{m - 1} + 1$. -/
theorem ncard_linearSet_clubSubspace {F E : Type*}
    [Field F] [Fintype F] [Field E] [Finite E] [Algebra F E]
    (hm2 : 2 ≤ Module.finrank F E) :
    (Projectivization.linearSet E (clubSubspace F E)).ncard =
      Fintype.card F ^ (Module.finrank F E - 1) + 1 := by
  have _ : FiniteDimensional F E := Module.Finite.of_finite
  have _ : FiniteDimensional F (Fin 2 → E) := Module.Finite.trans E (Fin 2 → E)
  have hhead_mem : clubHeadPoint E ∈ Projectivization.linearSet E (clubSubspace F E) := by
    rw [← Projectivization.linearSetWeight_pos_iff_mem_linearSet (F := F),
      linearSetWeight_clubSubspace_head]
    omega
  obtain ⟨hdiff, _⟩ := ncard_linearSet_clubSubspace_diff_head F E
  have hins : insert (clubHeadPoint E)
      (Projectivization.linearSet E (clubSubspace F E) \ {clubHeadPoint E}) =
      Projectivization.linearSet E (clubSubspace F E) :=
    Set.insert_sdiff_singleton.trans (Set.insert_eq_of_mem hhead_mem)
  rw [← hins, Set.ncard_insert_of_notMem (by simp), hdiff]

private theorem antitone_finAppend {a b : ℕ} {f : Fin a → ℕ} {g : Fin b → ℕ}
    (hf : Antitone f) (hg : Antitone g) (hfg : ∀ i j, g j ≤ f i) :
    Antitone (Fin.append f g) := by
  intro x y
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) x
  · refine Fin.addCases (fun i' hxy ↦ ?_) (fun j' _ ↦ ?_) y
    · rw [Fin.append_left, Fin.append_left]
      exact hf (Fin.le_def.mpr (Fin.le_def.mp hxy))
    · rw [Fin.append_left, Fin.append_right]
      exact hfg i j'
  · refine Fin.addCases (fun i' hxy ↦ ?_) (fun j' hxy ↦ ?_) y
    · exfalso
      have h1 : a + j.1 ≤ i'.1 := Fin.le_def.mp hxy
      omega
    · rw [Fin.append_right, Fin.append_right]
      have h1 : a + j.1 ≤ a + j'.1 := Fin.le_def.mp hxy
      exact hg (Fin.le_def.mpr (by omega))

/-- Applying the lifting construction $\mathcal{M}$ to the singleton club tuple
$\mathcal{U} = (\mathrm{clubSubspace}\,F\,E)$ yields maximum weight $M = m - 1$, minimum distance
$d = (m - 2) q^{m - 1} + (m - 1) (q^m - q^{m - 1}) + 1$ for all $m \ge 2$, and for $m \ge 3$ the
exact block-length profile $(m, m - 1, \dots, m - 1, m - 2, \dots, m - 2)$ of length $q^m + 1$. -/
theorem liftingSystem_clubSubspace_spec {F E : Type*}
    [Field F] [Fintype F] [Field E] [Finite E] [Algebra F E]
    (hm2 : 2 ≤ Module.finrank F E) :
    let q := Fintype.card F
    let m := Module.finrank F E
    let U : Fin 1 → Submodule F (Fin 2 → E) := fun _ ↦ clubSubspace F E
    let d := (m - 2) * q ^ (m - 1) + (m - 1) * (q ^ m - q ^ (m - 1)) + 1
    liftingMaxWeight E U = m - 1 ∧
      liftingMinDist E U = d ∧
      IsSumRankSystem F E (liftingBlockLengths E U) 2 d (liftingSystem E U) ∧
      (3 ≤ m →
        ∃ hlen : liftingBlockCount E U = 1 + ((q ^ m - q ^ (m - 1)) + q ^ (m - 1)),
          liftingBlockLengths E U ∘ finCongr hlen.symm =
            Fin.append (fun _ : Fin 1 ↦ m)
              (Fin.append (fun _ : Fin (q ^ m - q ^ (m - 1)) ↦ m - 1)
                (fun _ : Fin (q ^ (m - 1)) ↦ m - 2))) := by
  classical
  dsimp only
  have _ : Fintype E := Fintype.ofFinite E
  have _ : FiniteDimensional F E := Module.Finite.of_finite
  have _ : FiniteDimensional F (Fin 2 → E) := Module.Finite.trans E (Fin 2 → E)
  have _ : Fintype (ℙ E (Fin 2 → E)) := Fintype.ofFinite (ℙ E (Fin 2 → E))
  set q := Fintype.card F
  set m := Module.finrank F E
  set U : Fin 1 → Submodule F (Fin 2 → E) := fun _ ↦ clubSubspace F E
  have hwt_eq : ∀ P : ℙ E (Fin 2 → E),
      multiLinearSetWeight E U P = Projectivization.linearSetWeight E (clubSubspace F E) P :=
    fun P ↦ by simp [multiLinearSetWeight_def, U]
  have hLU_eq : multiLinearSet E U = Projectivization.linearSet E (clubSubspace F E) := by
    ext P; simp [mem_multiLinearSet_iff, U]
  have hM_eq : liftingMaxWeight E U = m - 1 := by
    apply le_antisymm
    · obtain ⟨P, hP⟩ := exists_multiLinearSetWeight_eq_liftingMaxWeight U
      rw [← hP, hwt_eq]
      by_cases hPh : P = clubHeadPoint E
      · rw [hPh, linearSetWeight_clubSubspace_head]
      · exact (linearSetWeight_clubSubspace_le_one_of_ne_head hPh).trans (by omega)
    · have hle := multiLinearSetWeight_le_liftingMaxWeight U (clubHeadPoint E)
      rwa [hwt_eq, linearSetWeight_clubSubspace_head] at hle
  have hM1 : 1 ≤ liftingMaxWeight E U := by rw [hM_eq]; omega
  obtain ⟨hdiff_card, hdiff_wt1⟩ := ncard_linearSet_clubSubspace_diff_head F E
  have hLU_card : (multiLinearSet E U).ncard = q ^ (m - 1) + 1 := by
    rw [hLU_eq]; exact ncard_linearSet_clubSubspace hm2
  have hq_ge2 : 2 ≤ q := Fintype.one_lt_card
  have hpow_lt : q ^ (m - 1) < q ^ m := Nat.pow_lt_pow_right (by omega) (by omega)
  have hz_eq : liftingComplementCount E U = q ^ m - q ^ (m - 1) := by
    rw [liftingComplementCount_def]
    change q ^ m + 1 - (multiLinearSet E U).ncard = q ^ m - q ^ (m - 1)
    rw [hLU_card]; omega
  have hhead_mem : clubHeadPoint E ∈ Projectivization.linearSet E (clubSubspace F E) := by
    rw [← Projectivization.linearSetWeight_pos_iff_mem_linearSet (F := F),
      linearSetWeight_clubSubspace_head]
    omega
  have hℓ_eq : liftingInternalDeficit E U = (m - 2) * q ^ (m - 1) := by
    rw [liftingInternalDeficit_def, hLU_eq, hM_eq, finsum_mem_eq_toFinset_sum]
    set Sdiff := (Projectivization.linearSet E (clubSubspace F E) \ {clubHeadPoint E}).toFinset
    have htoFin : (Projectivization.linearSet E (clubSubspace F E)).toFinset =
        insert (clubHeadPoint E) Sdiff := by
      ext P
      simp only [Set.mem_toFinset, Finset.mem_insert, Set.mem_sdiff, Set.mem_singleton_iff, Sdiff]
      exact ⟨fun h ↦ by by_cases hp : P = clubHeadPoint E <;> simp [hp, h],
        fun h ↦ h.elim (fun hp ↦ hp ▸ hhead_mem) And.left⟩
    have hnotMem : clubHeadPoint E ∉ Sdiff := by simp [Sdiff]
    rw [htoFin, Finset.sum_insert hnotMem, hwt_eq, linearSetWeight_clubSubspace_head]
    have hsub0 : m - 1 - (Module.finrank F E - 1) = 0 := by change m - 1 - (m - 1) = 0; omega
    rw [hsub0, zero_add]
    have hcongr : ∀ P ∈ Sdiff, m - 1 - multiLinearSetWeight E U P = m - 2 := fun P hP ↦ by
      rw [hwt_eq, hdiff_wt1 P (Set.mem_toFinset.mp hP)]
      omega
    have hScard : Sdiff.card = q ^ (m - 1) := by
      rw [← Set.ncard_coe_finset, Set.coe_toFinset]
      exact hdiff_card
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, hScard, smul_eq_mul, mul_comm]
  obtain ⟨hsys, _, hz_formula⟩ := isSumRankSystem_liftingSystem hM1
  have hsum_U : (∑ i : Fin 1, Module.finrank F (U i)) = m := by
    rw [Finset.univ_unique, Finset.sum_singleton]
    exact finrank_clubSubspace F E
  have hd_eq : liftingMinDist E U =
      (m - 2) * q ^ (m - 1) + (m - 1) * (q ^ m - q ^ (m - 1)) + 1 := by
    rw [hz_formula (by rw [hz_eq]; omega), hsum_U, hz_eq, hM_eq, hℓ_eq]
    have hsub1 : (q ^ m - q ^ (m - 1) - 1) * (m - 1) + (m - 1) =
        (q ^ m - q ^ (m - 1)) * (m - 1) := by
      have h1 : 1 ≤ q ^ m - q ^ (m - 1) := by omega
      calc (q ^ m - q ^ (m - 1) - 1) * (m - 1) + (m - 1)
          = (q ^ m - q ^ (m - 1) - 1 + 1) * (m - 1) := by rw [← Nat.add_one_mul]
        _ = (q ^ m - q ^ (m - 1)) * (m - 1) := by rw [Nat.sub_add_cancel h1]
    calc m + (q ^ m - q ^ (m - 1) - 1) * (m - 1) + (m - 2) * q ^ (m - 1)
        = ((q ^ m - q ^ (m - 1) - 1) * (m - 1) + (m - 1)) + (m - 2) * q ^ (m - 1) + 1 := by omega
      _ = (q ^ m - q ^ (m - 1)) * (m - 1) + (m - 2) * q ^ (m - 1) + 1 := by rw [hsub1]
      _ = (m - 2) * q ^ (m - 1) + (m - 1) * (q ^ m - q ^ (m - 1)) + 1 := by ring
  rw [hd_eq] at hsys
  refine ⟨hM_eq, hd_eq, hsys, fun hm3 ↦ ?_⟩
  have hdiv0 : ∀ P : ℙ E (Fin 2 → E),
      (liftingMaxWeight E U - multiLinearSetWeight E U P) / m = 0 := fun P ↦
    Nat.div_eq_of_lt (by rw [hM_eq]; omega)
  have hmod_eq : ∀ P : ℙ E (Fin 2 → E),
      (liftingMaxWeight E U - multiLinearSetWeight E U P) % m =
        liftingMaxWeight E U - multiLinearSetWeight E U P := fun P ↦
    Nat.mod_eq_of_lt (by rw [hM_eq]; omega)
  let S0 : Set (ℙ E (Fin 2 → E)) := (Projectivization.linearSet E (clubSubspace F E))ᶜ
  let S1 : Set (ℙ E (Fin 2 → E)) :=
    Projectivization.linearSet E (clubSubspace F E) \ {clubHeadPoint E}
  have hS0_card : S0.ncard = q ^ m - q ^ (m - 1) := by
    have hcard_E : Fintype.card E = q ^ m := Module.card_eq_pow_finrank
    have huniv : (Set.univ : Set (ℙ E (Fin 2 → E))).ncard = q ^ m + 1 := by
      rw [Projectivization.ncard_univ_eq_qSum (K := E) (V := Fin 2 → E),
        Module.finrank_fintype_fun_eq_card, Fintype.card_fin, Nat.card_eq_fintype_card, hcard_E,
        Projectivization.qSum_succ, Projectivization.qSum_one, pow_one, add_comm]
    have hadd := Set.ncard_add_ncard_compl (Projectivization.linearSet E (clubSubspace F E))
    have hclub_card : (Projectivization.linearSet E (clubSubspace F E)).ncard =
        q ^ (m - 1) + 1 := ncard_linearSet_clubSubspace hm2
    rw [← Set.ncard_univ, huniv, hclub_card] at hadd
    dsimp only [S0]; omega
  let RemSub := { P : ℙ E (Fin 2 → E) //
      0 < (liftingMaxWeight E U - multiLinearSetWeight E U P) % Module.finrank F E }
  have hRem_iff : ∀ P : ℙ E (Fin 2 → E),
      0 < (liftingMaxWeight E U - multiLinearSetWeight E U P) % Module.finrank F E ↔
        P ∈ S0 ∪ S1 := fun P ↦ by
    change 0 < (liftingMaxWeight E U - multiLinearSetWeight E U P) % m ↔ P ∈ S0 ∪ S1
    rw [hmod_eq, hM_eq, hwt_eq]
    by_cases hPh : P = clubHeadPoint E
    · subst hPh
      have hsub0 : m - 1 - (Module.finrank F E - 1) = 0 := by change m - 1 - (m - 1) = 0; omega
      rw [linearSetWeight_clubSubspace_head, hsub0]
      simp [S0, S1, hhead_mem]
    · by_cases hPm : P ∈ Projectivization.linearSet E (clubSubspace F E)
      · have hp1 : P ∈ S1 := ⟨hPm, hPh⟩
        rw [hdiff_wt1 P hp1]
        simp only [Set.mem_union, hp1, or_true, iff_true]
        omega
      · have hp0 : P ∈ S0 := hPm
        have hw0 : Projectivization.linearSetWeight E (clubSubspace F E) P = 0 := by
          by_contra hne0
          exact hPm
            ((Projectivization.linearSetWeight_pos_iff_mem_linearSet (F := F) _ P).mp
              (Nat.pos_of_ne_zero hne0))
        rw [hw0]
        simp only [Set.mem_union, hp0, true_or, iff_true]
        omega
  let eS0 : Fin (q ^ m - q ^ (m - 1)) ≃ S0 :=
    (Fintype.equivFinOfCardEq (Nat.card_eq_fintype_card.symm.trans
      ((Nat.card_coe_set_eq _).trans hS0_card))).symm
  let eS1 : Fin (q ^ (m - 1)) ≃ S1 :=
    (Fintype.equivFinOfCardEq (Nat.card_eq_fintype_card.symm.trans
      ((Nat.card_coe_set_eq _).trans hdiff_card))).symm
  have hdisj : Disjoint S0 S1 := Set.disjoint_left.mpr fun _ h0 h1 ↦ h0 h1.1
  let eUnionRem : ↥(S0 ∪ S1) ≃ RemSub :=
    { toFun := fun x ↦ ⟨x.1, (hRem_iff x.1).mpr x.2⟩
      invFun := fun x ↦ ⟨x.1, (hRem_iff x.1).mp x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let eRem : Fin ((q ^ m - q ^ (m - 1)) + q ^ (m - 1)) ≃ RemSub :=
    finSumFinEquiv.symm.trans <|
      (Equiv.sumCongr eS0 eS1).trans <|
        (Equiv.Set.union hdisj).symm.trans eUnionRem
  have hEmpty : IsEmpty (Σ P : ℙ E (Fin 2 → E),
      Fin ((liftingMaxWeight E U - multiLinearSetWeight E U P) / m)) :=
    ⟨fun ⟨P, j⟩ ↦ Fin.elim0 (Fin.cast (hdiv0 P) j)⟩
  let eAux : Fin ((q ^ m - q ^ (m - 1)) + q ^ (m - 1)) ≃ LiftingAuxIdx E U :=
    eRem.trans (Equiv.emptySum _ RemSub).symm
  let eAll : Fin (1 + ((q ^ m - q ^ (m - 1)) + q ^ (m - 1))) ≃ LiftingRawIdx E U :=
    finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl (Fin 1)) eAux)
  have hlen : liftingBlockCount E U = 1 + ((q ^ m - q ^ (m - 1)) + q ^ (m - 1)) := by
    rw [liftingBlockCount_def, Nat.card_eq_fintype_card, ← Fintype.card_congr eAll,
      Fintype.card_fin]
  refine ⟨hlen, ?_⟩
  let target : Fin (1 + ((q ^ m - q ^ (m - 1)) + q ^ (m - 1))) → ℕ :=
    Fin.append (fun _ : Fin 1 ↦ m)
      (Fin.append (fun _ : Fin (q ^ m - q ^ (m - 1)) ↦ m - 1)
        (fun _ : Fin (q ^ (m - 1)) ↦ m - 2))
  have hmod1 : (m - 1) % Module.finrank F E = m - 1 :=
    Nat.mod_eq_of_lt (by change m - 1 < m; omega)
  have hmod2 : (m - 2) % Module.finrank F E = m - 2 :=
    Nat.mod_eq_of_lt (by change m - 2 < m; omega)
  have hraw_eq : liftingRawDim E U ∘ eAll = target := by
    ext k
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
    · simp only [Function.comp_apply, eAll, Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd,
        Equiv.sumCongr_apply, Equiv.coe_refl, Sum.map_inl, id_eq, liftingRawDim_inl, U,
        finrank_clubSubspace, target, Fin.append_left]
      rfl
    · refine Fin.addCases (fun i0 ↦ ?_) (fun i1 ↦ ?_) j
      · have hP0 : (eS0 i0).1 ∉ Projectivization.linearSet E (clubSubspace F E) := (eS0 i0).2
        have hw0 : multiLinearSetWeight E U (eS0 i0).1 = 0 := by
          rw [hwt_eq]
          by_contra hne
          exact hP0
            ((Projectivization.linearSetWeight_pos_iff_mem_linearSet (F := F) _ _).mp
              (Nat.pos_of_ne_zero hne))
        have heAll : eAll (Fin.natAdd 1 (Fin.castAdd (q ^ (m - 1)) i0)) =
            Sum.inr (Sum.inr (eUnionRem ((Equiv.Set.union hdisj).symm (Sum.inl (eS0 i0))))) := by
          simp [eAll, eAux, eRem]
        simp only [Function.comp_apply, heAll, target, Fin.append_right, Fin.append_left]
        rw [liftingRawDim_inr_inr]
        simp [eUnionRem, hM_eq, hw0, hmod1]
      · have hP1 : (eS1 i1).1 ∈ S1 := (eS1 i1).2
        have hw1 : multiLinearSetWeight E U (eS1 i1).1 = 1 := by
          rw [hwt_eq]; exact hdiff_wt1 _ hP1
        have hm12 : m - 1 - 1 = m - 2 := by omega
        have heAll : eAll (Fin.natAdd 1 (Fin.natAdd (q ^ m - q ^ (m - 1)) i1)) =
            Sum.inr (Sum.inr (eUnionRem ((Equiv.Set.union hdisj).symm (Sum.inr (eS1 i1))))) := by
          simp [eAll, eAux, eRem]
        simp only [Function.comp_apply, heAll, target, Fin.append_right]
        rw [liftingRawDim_inr_inr]
        simp [eUnionRem, hM_eq, hw1, hm12, hmod2]
  have hanti_target : Antitone target :=
    antitone_finAppend antitone_const
      (antitone_finAppend antitone_const antitone_const (fun _ _ ↦ by omega))
      (fun _ j ↦ Fin.addCases (fun _ ↦ by simp only [Fin.append_left]; omega)
        (fun _ ↦ by simp only [Fin.append_right]; omega) j)
  let σ : Equiv.Perm (Fin (1 + ((q ^ m - q ^ (m - 1)) + q ^ (m - 1)))) :=
    (finCongr hlen.symm).trans ((liftingIndexEquiv E U).trans eAll.symm)
  have hcomp_σ : target ∘ σ = liftingBlockLengths E U ∘ finCongr hlen.symm := by
    ext k
    rw [liftingBlockLengths_def]
    simp only [Function.comp_apply, ← hraw_eq, σ]
    simp
  have hanti_lhs : Antitone (target ∘ σ) := by
    rw [hcomp_σ]
    intro a b hab
    exact antitone_liftingBlockLengths U (by simpa using hab)
  have heq := Tuple.unique_antitone hanti_lhs
    (show Antitone (target ∘ Equiv.refl _) from hanti_target)
  rwa [hcomp_σ, Equiv.coe_refl, Function.comp_id] at heq

/-- Every lifted code $C \in \Phi([\mathcal{M}(\mathcal{U})])$ obtained from the singleton club
tuple $\mathcal{U} = (\mathrm{clubSubspace}\,F\,E)$ ($m \ge 2$) is a sum-rank nondegenerate
one-weight $[\mathbf{n}, 2, d]_{q^m/q}$ code of weight
$d = (m - 2) q^{m - 1} + (m - 1) (q^m - q^{m - 1}) + 1$. -/
theorem liftedClubCode_isOneWeight {F E : Type*}
    [Field F] [Fintype F] [Field E] [Finite E] [Algebra F E]
    (hm2 : 2 ≤ Module.finrank F E)
    (b : (k : Fin (liftingBlockCount E (fun _ : Fin 1 ↦ clubSubspace F E))) →
      Module.Basis
        (Fin (liftingBlockLengths E (fun _ : Fin 1 ↦ clubSubspace F E) k)) F
        (liftingSystem E (fun _ : Fin 1 ↦ clubSubspace F E) k))
    {C : Submodule E (VecSumRank E (liftingBlockLengths E (fun _ : Fin 1 ↦ clubSubspace F E)))}
    (hC : AreSumRankEquivalent F
      (codeOfSystemBasis (liftingSystem E (fun _ : Fin 1 ↦ clubSubspace F E)) b) C) :
    let q := Fintype.card F
    let m := Module.finrank F E
    let d := (m - 2) * q ^ (m - 1) + (m - 1) * (q ^ m - q ^ (m - 1)) + 1
    IsVecSumRankNondegenerate F C ∧
      Module.finrank E C = 2 ∧
      vecCodeMinDist F C = d ∧
      IsOneWeight F C d := by
  dsimp only
  have _ : FiniteDimensional F E := Module.Finite.of_finite
  let U : Fin 1 → Submodule F (Fin 2 → E) := fun _ ↦ clubSubspace F E
  obtain ⟨hM_eq, hd_eq, _, _⟩ := liftingSystem_clubSubspace_spec (F := F) (E := E) hm2
  have hpos : ∀ i : Fin 1, 1 ≤ Module.finrank F (U i) := fun _ ↦ by
    change 1 ≤ Module.finrank F (clubSubspace F E)
    rw [finrank_clubSubspace]; omega
  have hM1 : 1 ≤ liftingMaxWeight E U := by rw [hM_eq]; omega
  obtain ⟨hnd, hfin, hmin, h1w⟩ := liftingSystem_code_isOneWeight hpos hM1 b hC
  rw [hd_eq] at hmin h1w
  exact ⟨hnd, hfin, hmin, h1w⟩

end ClubExample

end Papers.arxiv_2112_04989
