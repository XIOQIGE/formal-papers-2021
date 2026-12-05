module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Salkinder, "$n \times n \times n$
   Rubik's Cubes and God's Number", arXiv:2112.08602, https://arxiv.org/abs/2112.08602. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_08602.ConfigSubgroups

/-!
# Coordinate Projections and First Law of Cubology (Necessary Conditions)

This module defines the orbit-level permutation and orientation coordinate projections on
`RubiksCube.ConfigGroup n` and proves **Theorem 8** and
**Theorem 9** from Section 3.1 of `arXiv:2112.08602`.
-/

@[expose] public section

namespace Papers.arxiv_2112_08602

namespace RubiksCube

/-! ### Coordinate Projections on `ConfigGroup n` and Theorems 8–9 (First Law Necessity) -/

/-- Inverse coordinate projection from `ConfigGroup n` to `OrbitConfigTuple n` (`2 ≤ n`). -/
noncomputable def configTupleOf {n : ℕ} (hn : 2 ≤ n) :
    ConfigGroup n →* OrbitConfigTuple n :=
  (orbitConfigTupleMulEquiv hn).symm.toMonoidHom

@[simp]
theorem orbitTupleToStickerPerm_configTupleOf {n : ℕ} (hn : 2 ≤ n) (g : ConfigGroup n) :
    orbitTupleToStickerPerm hn (configTupleOf hn g) = g.1 := by
  change ((orbitConfigTupleMulEquiv hn) ((orbitConfigTupleMulEquiv hn).symm g)).1 = g.1
  rw [MulEquiv.apply_symm_apply]

@[simp]
theorem configTupleOf_orbitConfigTuple {n : ℕ} (hn : 2 ≤ n) (t : OrbitConfigTuple n) :
    configTupleOf hn (orbitConfigTupleMulEquiv hn t) = t :=
  (orbitConfigTupleMulEquiv hn).symm_apply_apply t

/-- Corner permutation projection $\sigma : \mathcal{S}_{\mathrm{conf}}(n) \to
\mathrm{Sym}(\mathrm{CornerPos})$. -/
noncomputable def cornerPermHom {n : ℕ} (hn : 2 ≤ n) :
    ConfigGroup n →* Equiv.Perm CornerPos :=
  SemidirectProduct.rightHom.comp ((MonoidHom.fst _ _).comp (configTupleOf hn))

@[simp]
theorem cornerPermHom_apply {n : ℕ} (hn : 2 ≤ n) (g : ConfigGroup n) :
    cornerPermHom hn g = (configTupleOf hn g).1.right := rfl

/-- Corner orientation vector $x : \mathrm{CornerPos} \to \mathbb{Z}_3$ of $g \in
\mathcal{S}_{\mathrm{conf}}(n)$. -/
noncomputable def cornerOrient {n : ℕ} (hn : 2 ≤ n) (g : ConfigGroup n) :
    CornerPos → ZMod 3 :=
  fun c ↦ Multiplicative.toAdd ((configTupleOf hn g).1.left c)

theorem cornerOrient_def {n : ℕ} (hn : 2 ≤ n) (g : ConfigGroup n) :
    cornerOrient hn g = fun c ↦ Multiplicative.toAdd ((configTupleOf hn g).1.left c) := rfl

theorem cornerOrient_apply {n : ℕ} (hn : 2 ≤ n) (g : ConfigGroup n) (c : CornerPos) :
    cornerOrient hn g c = Multiplicative.toAdd ((configTupleOf hn g).1.left c) := rfl

/-- Single-edge permutation projection $\tau_s : \mathcal{S}_{\mathrm{conf}}(n) \to
\mathrm{Sym}(\mathrm{SingleEdgePos})$ (`Odd n`). -/
noncomputable def singleEdgePermHom {n : ℕ} (hn : 2 ≤ n) (hodd : Odd n) :
    ConfigGroup n →* Equiv.Perm SingleEdgePos :=
  SemidirectProduct.rightHom.comp
    ((Pi.evalMonoidHom (fun _ : { _u : Fin 1 // Odd n } ↦ SingleEdgeWreath) ⟨0, hodd⟩).comp
      ((MonoidHom.fst _ _).comp ((MonoidHom.snd _ _).comp (configTupleOf hn))))

@[simp]
theorem singleEdgePermHom_apply {n : ℕ} (hn : 2 ≤ n) (hodd : Odd n) (g : ConfigGroup n) :
    singleEdgePermHom hn hodd g = ((configTupleOf hn g).2.1 ⟨0, hodd⟩).right := rfl

/-- Single-edge orientation vector $z : \mathrm{SingleEdgePos} \to \mathbb{Z}_2$ (`Odd n`). -/
noncomputable def singleEdgeOrient {n : ℕ} (hn : 2 ≤ n) (hodd : Odd n) (g : ConfigGroup n) :
    SingleEdgePos → ZMod 2 :=
  fun e ↦ Multiplicative.toAdd (((configTupleOf hn g).2.1 ⟨0, hodd⟩).left e)

theorem singleEdgeOrient_def {n : ℕ} (hn : 2 ≤ n) (hodd : Odd n) (g : ConfigGroup n) :
    singleEdgeOrient hn hodd g =
      fun e ↦ Multiplicative.toAdd (((configTupleOf hn g).2.1 ⟨0, hodd⟩).left e) := rfl

theorem singleEdgeOrient_apply {n : ℕ} (hn : 2 ≤ n) (hodd : Odd n) (g : ConfigGroup n)
    (e : SingleEdgePos) :
    singleEdgeOrient hn hodd g e =
      Multiplicative.toAdd (((configTupleOf hn g).2.1 ⟨0, hodd⟩).left e) := rfl

/-- Coupled-edge permutation projection $\tau_{c_i} : \mathcal{S}_{\mathrm{conf}}(n) \to
\mathrm{Sym}(\mathrm{CoupledEdgePos})$ on slice `i`. -/
noncomputable def coupledEdgePermHom {n : ℕ} (hn : 2 ≤ n) (i : CoupledSliceIdx n) :
    ConfigGroup n →* Equiv.Perm CoupledEdgePos :=
  SemidirectProduct.rightHom.comp
    ((Pi.evalMonoidHom (fun _ : CoupledSliceIdx n ↦ CoupledEdgeWreath) i).comp
      ((MonoidHom.fst _ _).comp
        ((MonoidHom.snd _ _).comp ((MonoidHom.snd _ _).comp (configTupleOf hn)))))

@[simp]
theorem coupledEdgePermHom_apply {n : ℕ} (hn : 2 ≤ n) (i : CoupledSliceIdx n)
    (g : ConfigGroup n) :
    coupledEdgePermHom hn i g = ((configTupleOf hn g).2.2.1 i).right := rfl

/-- Coupled-edge orientation vector $y_i : \mathrm{CoupledEdgePos} \to \mathbb{Z}_2$ on slice `i`.
-/
noncomputable def coupledEdgeOrient {n : ℕ} (hn : 2 ≤ n) (i : CoupledSliceIdx n)
    (g : ConfigGroup n) : CoupledEdgePos → ZMod 2 :=
  fun e ↦ Multiplicative.toAdd (((configTupleOf hn g).2.2.1 i).left e)

@[simp]
theorem coupledEdgeOrient_eq_zero_iff {n : ℕ} (hn : 2 ≤ n) (i : CoupledSliceIdx n)
    (g : ConfigGroup n) :
    coupledEdgeOrient hn i g = 0 ↔ ((configTupleOf hn g).2.2.1 i).left = 1 := by
  constructor
  · intro h
    funext e
    exact Multiplicative.toAdd.injective (by simpa [coupledEdgeOrient] using congrFun h e)
  · intro h
    funext e
    simp [coupledEdgeOrient, h]

/-- Center-corner permutation projection $\rho_{c_i} : \mathcal{S}_{\mathrm{conf}}(n) \to
\mathrm{Sym}(\mathrm{CenterCornerPos})$ on slice `i`. -/
noncomputable def centerCornerPermHom {n : ℕ} (hn : 2 ≤ n) (i : CoupledSliceIdx n) :
    ConfigGroup n →* Equiv.Perm CenterCornerPos :=
  (Pi.evalMonoidHom (fun _ : CoupledSliceIdx n ↦ Equiv.Perm CenterCornerPos) i).comp
    ((MonoidHom.fst _ _).comp
      ((MonoidHom.snd _ _).comp
        ((MonoidHom.snd _ _).comp ((MonoidHom.snd _ _).comp (configTupleOf hn)))))

@[simp]
theorem centerCornerPermHom_apply {n : ℕ} (hn : 2 ≤ n) (i : CoupledSliceIdx n)
    (g : ConfigGroup n) :
    centerCornerPermHom hn i g = (configTupleOf hn g).2.2.2.1 i := rfl

/-- Center-edge permutation projection $\rho_{e_{i,j}} : \mathcal{S}_{\mathrm{conf}}(n) \to
\mathrm{Sym}(\mathrm{CenterEdgePos})$ on chiral orbit `p = (i, j)`. -/
noncomputable def centerEdgePermHom {n : ℕ} (hn : 2 ≤ n) (p : CenterEdgeOrbitIdx n) :
    ConfigGroup n →* Equiv.Perm CenterEdgePos :=
  (Pi.evalMonoidHom (fun _ : CenterEdgeOrbitIdx n ↦ Equiv.Perm CenterEdgePos) p).comp
    ((MonoidHom.snd _ _).comp
      ((MonoidHom.snd _ _).comp
        ((MonoidHom.snd _ _).comp ((MonoidHom.snd _ _).comp (configTupleOf hn)))))

@[simp]
theorem centerEdgePermHom_apply {n : ℕ} (hn : 2 ≤ n) (p : CenterEdgeOrbitIdx n)
    (g : ConfigGroup n) :
    centerEdgePermHom hn p g = (configTupleOf hn g).2.2.2.2 p := rfl

/-- Coupled-edge sign factor $\mathrm{sgn}(\tau_j)$ associated to `j : CenterSliceIdx n` in
Condition 2 of the First Law (`main.tex:475, 504`): equals $\mathrm{sgn}(\tau_{c_j})$ when
$j < \lfloor n / 2 \rfloor$ and $+1$ on the central slice $j = \lfloor n / 2 \rfloor$ of an odd
cube (where no coupled edges exist). -/
noncomputable def coupledSliceSignHom {n : ℕ} (hn : 2 ≤ n) (j : CenterSliceIdx n) :
    ConfigGroup n →* ℤˣ :=
  if hj : j.1.1 < n / 2 then
    Equiv.Perm.sign.comp (coupledEdgePermHom hn ⟨⟨j.1.1, hj⟩, j.2⟩)
  else 1

theorem coupledSliceSignHom_apply_lt {n : ℕ} (hn : 2 ≤ n) (j : CenterSliceIdx n)
    (hj : j.1.1 < n / 2) (g : ConfigGroup n) :
    coupledSliceSignHom hn j g =
      Equiv.Perm.sign (coupledEdgePermHom hn ⟨⟨j.1.1, hj⟩, j.2⟩ g) := by
  simp only [coupledSliceSignHom, hj, ↓reduceDIte, MonoidHom.comp_apply]

theorem coupledSliceSignHom_apply_not_lt {n : ℕ} (hn : 2 ≤ n) (j : CenterSliceIdx n)
    (hj : ¬ j.1.1 < n / 2) (g : ConfigGroup n) :
    coupledSliceSignHom hn j g = 1 := by
  simp only [coupledSliceSignHom, hj, ↓reduceDIte, MonoidHom.one_apply]

theorem coupledSliceSignHom_of_even {n : ℕ} (hn : 2 ≤ n) (heven : Even n)
    (j : CenterSliceIdx n) :
    coupledSliceSignHom hn j =
      Equiv.Perm.sign.comp (coupledEdgePermHom hn
        ⟨⟨j.1.1, by obtain ⟨m, rfl⟩ := heven; have := j.1.2; omega⟩, j.2⟩) := by
  have hj : j.1.1 < n / 2 := by obtain ⟨m, rfl⟩ := heven; have := j.1.2; omega
  simp [coupledSliceSignHom, hj]

/-- Sum of corner orientations as a group homomorphism into `Multiplicative (ZMod 3)`. -/
noncomputable def cornerOrientSumHom {n : ℕ} (hn : 2 ≤ n) :
    ConfigGroup n →* Multiplicative (ZMod 3) where
  toFun g := Multiplicative.ofAdd (∑ c : CornerPos, cornerOrient hn g c)
  map_one' := by
    have h0 : ∀ c : CornerPos, cornerOrient hn 1 c = 0 := fun c ↦ by
      simp [cornerOrient, map_one]
    simp [h0]
  map_mul' g₁ g₂ := by
    rw [← ofAdd_add]
    congr 1
    have hmul : ∀ c : CornerPos,
        cornerOrient hn (g₁ * g₂) c =
          cornerOrient hn g₁ c + cornerOrient hn g₂ ((cornerPermHom hn g₁)⁻¹ c) := by
      intro c
      rw [cornerPermHom_apply]
      dsimp only [cornerOrient]
      rw [map_mul, Prod.fst_mul, TauCeti.PermutationWreathProduct.mul_left, toAdd_mul]
      rfl
    simp only [hmul, Finset.sum_add_distrib]
    rw [Equiv.sum_comp (cornerPermHom hn g₁)⁻¹ (cornerOrient hn g₂)]

@[simp]
theorem cornerOrientSumHom_apply {n : ℕ} (hn : 2 ≤ n) (g : ConfigGroup n) :
    cornerOrientSumHom hn g = Multiplicative.ofAdd (∑ c : CornerPos, cornerOrient hn g c) := rfl

/-- Sum of single-edge orientations as a group homomorphism into `Multiplicative (ZMod 2)`. -/
noncomputable def singleEdgeOrientSumHom {n : ℕ} (hn : 2 ≤ n) (hodd : Odd n) :
    ConfigGroup n →* Multiplicative (ZMod 2) where
  toFun g := Multiplicative.ofAdd (∑ e : SingleEdgePos, singleEdgeOrient hn hodd g e)
  map_one' := by
    have h0 : ∀ e : SingleEdgePos, singleEdgeOrient hn hodd 1 e = 0 := fun e ↦ by
      simp [singleEdgeOrient, map_one]
    simp [h0]
  map_mul' g₁ g₂ := by
    rw [← ofAdd_add]
    congr 1
    have hmul : ∀ e : SingleEdgePos,
        singleEdgeOrient hn hodd (g₁ * g₂) e =
          singleEdgeOrient hn hodd g₁ e +
            singleEdgeOrient hn hodd g₂ ((singleEdgePermHom hn hodd g₁)⁻¹ e) := by
      intro e
      rw [singleEdgePermHom_apply]
      dsimp only [singleEdgeOrient]
      rw [map_mul, Prod.snd_mul, Prod.fst_mul, Pi.mul_apply,
        TauCeti.PermutationWreathProduct.mul_left, toAdd_mul]
      rfl
    simp only [hmul, Finset.sum_add_distrib]
    rw [Equiv.sum_comp (singleEdgePermHom hn hodd g₁)⁻¹ (singleEdgeOrient hn hodd g₂)]

@[simp]
theorem singleEdgeOrientSumHom_apply {n : ℕ} (hn : 2 ≤ n) (hodd : Odd n) (g : ConfigGroup n) :
    singleEdgeOrientSumHom hn hodd g =
      Multiplicative.ofAdd (∑ e : SingleEdgePos, singleEdgeOrient hn hodd g e) := rfl

/-- First Law of Cubology conditions (1)–(5) on an odd $n \times n \times n$ Rubik's Cube
(`main.tex:471-480, 949-958`). -/
def FirstLawOdd {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) (g : ConfigGroup n) : Prop :=
  let h2n : 2 ≤ n := by omega
  Equiv.Perm.sign (cornerPermHom h2n g) = Equiv.Perm.sign (singleEdgePermHom h2n hodd g) ∧
    (∀ i : CoupledSliceIdx n,
      Equiv.Perm.sign (cornerPermHom h2n g) = Equiv.Perm.sign (centerCornerPermHom h2n i g)) ∧
    (∀ p : CenterEdgeOrbitIdx n,
      Equiv.Perm.sign (centerEdgePermHom h2n p g) =
        Equiv.Perm.sign (cornerPermHom h2n g) *
          Equiv.Perm.sign (coupledEdgePermHom h2n p.1.1 g) *
          coupledSliceSignHom h2n p.1.2 g) ∧
    (∑ c : CornerPos, cornerOrient h2n g c = 0) ∧
    (∑ e : SingleEdgePos, singleEdgeOrient h2n hodd g e = 0) ∧
    (∀ i : CoupledSliceIdx n, coupledEdgeOrient h2n i g = 0)

/-- First Law of Cubology conditions (1)–(4) on an even $n \times n \times n$ Rubik's Cube
(`main.tex:500-508, 988-996`). -/
def FirstLawEven {n : ℕ} (hn : 2 ≤ n) (heven : Even n) (g : ConfigGroup n) : Prop :=
  (∀ i : CoupledSliceIdx n,
    Equiv.Perm.sign (cornerPermHom hn g) = Equiv.Perm.sign (centerCornerPermHom hn i g)) ∧
    (∀ p : CenterEdgeOrbitIdx n,
      Equiv.Perm.sign (centerEdgePermHom hn p g) =
        Equiv.Perm.sign (cornerPermHom hn g) *
          Equiv.Perm.sign (coupledEdgePermHom hn p.1.1 g) *
          Equiv.Perm.sign (coupledEdgePermHom hn
            ⟨⟨p.1.2.1.1, by obtain ⟨m, rfl⟩ := heven; have := p.1.2.1.2; omega⟩,
              p.1.2.2⟩ g)) ∧
    (∑ c : CornerPos, cornerOrient hn g c = 0) ∧
    (∀ i : CoupledSliceIdx n, coupledEdgeOrient hn i g = 0)

/-! ### Finite Sign and Orientation Lemmas for Slice Generators -/

private def enumCornerPos : List CornerPos :=
  ([true, false]).flatMap fun b₁ ↦ ([true, false]).flatMap fun b₂ ↦
    ([true, false]).map fun b₃ ↦ (b₁, b₂, b₃)

private lemma mem_enumCornerPos (c : CornerPos) : c ∈ enumCornerPos := by
  rcases c with ⟨b₁, b₂, b₃⟩
  cases b₁
  all_goals cases b₂
  all_goals cases b₃
  all_goals decide

private def enumSingleEdgePos : List SingleEdgePos :=
  ([Axis.x, .y, .z]).flatMap fun a ↦ ([true, false]).flatMap fun b₁ ↦
    ([true, false]).map fun b₂ ↦ (a, b₁, b₂)

private lemma mem_enumSingleEdgePos (e : SingleEdgePos) : e ∈ enumSingleEdgePos := by
  rcases e with ⟨a, b₁, b₂⟩
  cases a
  all_goals cases b₁
  all_goals cases b₂
  all_goals decide

private def enumCoupledPos : List CoupledEdgePos :=
  ([Axis.x, .y, .z]).flatMap fun a ↦ ([true, false]).flatMap fun b₀ ↦
    ([true, false]).flatMap fun b₁ ↦ ([true, false]).map fun b₂ ↦ (a, b₀, b₁, b₂)

private lemma mem_enumCoupledPos (e : CoupledEdgePos) : e ∈ enumCoupledPos := by
  rcases e with ⟨a, b₀, b₁, b₂⟩
  cases a
  all_goals cases b₀
  all_goals cases b₁
  all_goals cases b₂
  all_goals decide

private def enumCenterPos24 : List (Face × Fin 4) :=
  ([Face.F, .B, .R, .L, .U, .D]).flatMap fun f ↦
    ([0, 1, 2, 3] : List (Fin 4)).map fun q ↦ (f, q)

private lemma mem_enumCenterPos24 (p : Face × Fin 4) : p ∈ enumCenterPos24 := by
  rcases p with ⟨f, q⟩
  cases f
  all_goals fin_cases q
  all_goals decide

theorem cornerPosTurn_sign (f : Face) : Equiv.Perm.sign (cornerPosTurn f) = -1 := by
  rw [sign_eq_neg_one_pow_swapPairs enumCornerPos mem_enumCornerPos]
  cases f
  all_goals decide

theorem singleEdgeFacePosTurn_sign (f : Face) :
    Equiv.Perm.sign (singleEdgeFacePosTurn f) = -1 := by
  rw [sign_eq_neg_one_pow_swapPairs enumSingleEdgePos mem_enumSingleEdgePos]
  cases f
  all_goals decide

theorem coupledEdgeOuterPosTurn_sign (f : Face) :
    Equiv.Perm.sign (coupledEdgeOuterPosTurn f) = 1 := by
  rw [sign_eq_neg_one_pow_swapPairs enumCoupledPos mem_enumCoupledPos]
  cases f
  all_goals decide

theorem coupledEdgeSlicePosTurn_sign (f : Face) :
    Equiv.Perm.sign (coupledEdgeSlicePosTurn f) = -1 := by
  rw [sign_eq_neg_one_pow_swapPairs enumCoupledPos mem_enumCoupledPos]
  cases f
  all_goals decide

theorem centerCornerOuterTurn_sign (f : Face) :
    Equiv.Perm.sign (centerCornerOuterTurn f) = -1 := by
  rw [sign_eq_neg_one_pow_swapPairs enumCenterPos24 mem_enumCenterPos24]
  cases f
  all_goals decide

theorem centerCornerSliceTurn_sign (f : Face) :
    Equiv.Perm.sign (centerCornerSliceTurn f) = 1 := by
  rw [sign_eq_neg_one_pow_swapPairs enumCenterPos24 mem_enumCenterPos24]
  cases f
  all_goals decide

theorem centerEdgeOuterTurn_sign (f : Face) :
    Equiv.Perm.sign (centerEdgeOuterTurn f) = -1 := by
  rw [sign_eq_neg_one_pow_swapPairs enumCenterPos24 mem_enumCenterPos24]
  cases f
  all_goals decide

theorem centerEdgeFirstTurn_sign (f : Face) :
    Equiv.Perm.sign (centerEdgeFirstTurn f) = -1 := by
  rw [sign_eq_neg_one_pow_swapPairs enumCenterPos24 mem_enumCenterPos24]
  cases f
  all_goals decide

theorem centerEdgeSecondTurn_sign (f : Face) :
    Equiv.Perm.sign (centerEdgeSecondTurn f) = -1 := by
  rw [sign_eq_neg_one_pow_swapPairs enumCenterPos24 mem_enumCenterPos24]
  cases f
  all_goals decide

private lemma cornerFaceTurn_snd_add (f : Face) (c : CornerPos) (o : ZMod 3) :
    (cornerFaceTurn f (c, o)).2 = o + (cornerFaceTurn f (c, 0)).2 := by
  rcases c with ⟨b₁, b₂, b₃⟩
  cases f
  all_goals cases b₁
  all_goals cases b₂
  all_goals cases b₃
  all_goals fin_cases o
  all_goals decide

private lemma singleEdgeFaceTurn_snd_add' (f : Face) (e : SingleEdgePos) (o : ZMod 2) :
    (singleEdgeFaceTurn f (e, o)).2 = o + (singleEdgeFaceTurn f (e, 0)).2 := by
  rcases e with ⟨a, b₁, b₂⟩
  cases f
  all_goals cases a
  all_goals cases b₁
  all_goals cases b₂
  all_goals fin_cases o
  all_goals decide

private lemma cornerFaceTurn_orient_sum (f : Face) :
    ∑ c : CornerPos, (cornerFaceTurn f ((cornerPosTurn f)⁻¹ c, 0)).2 = 0 := by
  cases f
  all_goals decide

private lemma singleEdgeFaceTurn_orient_sum (f : Face) :
    ∑ e : SingleEdgePos, (singleEdgeFaceTurn f ((singleEdgeFacePosTurn f)⁻¹ e, 0)).2 = 0 := by
  cases f
  all_goals decide

/-- Explicit coordinate tuple of any non-central slice turn `sliceTurn n f k` (`2 ≤ n`). -/
noncomputable def sliceConfigTuple (n : ℕ) (f : Face) (k : Fin (n / 2)) : OrbitConfigTuple n :=
  if k.1 = 0 then
    (⟨fun c ↦ Multiplicative.ofAdd (cornerFaceTurn f ((cornerPosTurn f)⁻¹ c, 0)).2,
        cornerPosTurn f⟩,
      fun _ ↦ ⟨fun e ↦ Multiplicative.ofAdd
        (singleEdgeFaceTurn f ((singleEdgeFacePosTurn f)⁻¹ e, 0)).2, singleEdgeFacePosTurn f⟩,
      fun _ ↦ ⟨1, coupledEdgeOuterPosTurn f⟩,
      fun _ ↦ centerCornerOuterTurn f,
      fun _ ↦ centerEdgeOuterTurn f)
  else
    (1,
      1,
      fun i ↦ if i.1.1 = k.1 then ⟨1, coupledEdgeSlicePosTurn f⟩ else 1,
      fun i ↦ if i.1.1 = k.1 then centerCornerSliceTurn f else 1,
      fun p ↦
        if p.1.1.1.1 = k.1 then centerEdgeFirstTurn f
        else if p.1.2.1.1 = k.1 then centerEdgeSecondTurn f
        else 1)

theorem sliceConfigTuple_def (n : ℕ) (f : Face) (k : Fin (n / 2)) :
    sliceConfigTuple n f k =
      ((if k.1 = 0 then
        (⟨fun c ↦ Multiplicative.ofAdd (cornerFaceTurn f ((cornerPosTurn f)⁻¹ c, 0)).2,
            cornerPosTurn f⟩,
          fun _ ↦ ⟨fun e ↦ Multiplicative.ofAdd
            (singleEdgeFaceTurn f ((singleEdgeFacePosTurn f)⁻¹ e, 0)).2, singleEdgeFacePosTurn f⟩,
          fun _ ↦ ⟨1, coupledEdgeOuterPosTurn f⟩,
          fun _ ↦ centerCornerOuterTurn f,
          fun _ ↦ centerEdgeOuterTurn f)
      else
        (1,
          1,
          fun i ↦ if i.1.1 = k.1 then ⟨1, coupledEdgeSlicePosTurn f⟩ else 1,
          fun i ↦ if i.1.1 = k.1 then centerCornerSliceTurn f else 1,
          fun p ↦
            if p.1.1.1.1 = k.1 then centerEdgeFirstTurn f
            else if p.1.2.1.1 = k.1 then centerEdgeSecondTurn f
            else 1)) : OrbitConfigTuple n) := rfl

theorem configTupleOf_sliceTurn {n : ℕ} (hn : 2 ≤ n) (f : Face) (k : Fin (n / 2)) :
    configTupleOf hn
      ⟨sliceTurn n f ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.div_le_self n 2)⟩,
        sliceTurn_isCubieReassembly n f k⟩ = sliceConfigTuple n f k := by
  apply orbitTupleToStickerPerm_injective hn
  rw [orbitTupleToStickerPerm_configTupleOf]
  apply (orbitPermEquiv hn).symm.injective
  rw [orbitTupleToStickerPerm_apply, MulEquiv.symm_apply_apply, sliceOrbitPerm_eq_conj hn f k]
  apply Equiv.Perm.ext
  intro x
  by_cases hk : k.1 = 0
  · cases x with
    | corner s =>
      rw [orbitTupleToOrbitPerm_corner, sliceOrbitPerm_zero_corner _ _ _ hk]
      simp only [sliceConfigTuple, hk, ↓reduceIte, wreathToStickerPerm_apply]
      congr 1
      have hinv : (cornerPosTurn f)⁻¹ (cornerPosTurn f s.1) = s.1 :=
        (cornerPosTurn f).symm_apply_apply s.1
      refine Prod.ext (cornerFaceTurn_fst f s) ?_
      dsimp only [toAdd_ofAdd]
      rw [hinv, cornerFaceTurn_snd_add f s.1 s.2]
    | singleEdge hodd s =>
      rw [orbitTupleToOrbitPerm_singleEdge, sliceOrbitPerm_zero_singleEdge _ _ _ hk]
      simp only [sliceConfigTuple, hk, ↓reduceIte, wreathToStickerPerm_apply]
      congr 1
      have hinv : (singleEdgeFacePosTurn f)⁻¹ (singleEdgeFacePosTurn f s.1) = s.1 :=
        (singleEdgeFacePosTurn f).symm_apply_apply s.1
      refine Prod.ext (singleEdgeFaceTurn_fst f s) ?_
      dsimp only [toAdd_ofAdd]
      rw [hinv, singleEdgeFaceTurn_snd_add' f s.1 s.2]
    | coupledEdge i s =>
      rw [orbitTupleToOrbitPerm_coupledEdge, sliceOrbitPerm_zero_coupledEdge _ _ _ hk]
      simp only [sliceConfigTuple, hk, ↓reduceIte, wreathToStickerPerm_apply, Pi.one_apply,
        toAdd_one, add_zero]
      exact congrArg (OrbitSticker.coupledEdge i)
        (Prod.ext (coupledEdgeOuterTurn_fst f s) (coupledEdgeOuterTurn_snd f s))
    | centerCorner i p =>
      rw [orbitTupleToOrbitPerm_centerCorner, sliceOrbitPerm_zero_centerCorner _ _ _ hk]
      simp [sliceConfigTuple, hk]
    | centerEdge p q =>
      rw [orbitTupleToOrbitPerm_centerEdge, sliceOrbitPerm_zero_centerEdge _ _ _ hk]
      simp [sliceConfigTuple, hk]
    | fixedCenter hodd g =>
      rw [orbitTupleToOrbitPerm_fixedCenter, sliceOrbitPerm_zero_fixedCenter _ _ _ hk]
  · cases x with
    | corner s =>
      rw [orbitTupleToOrbitPerm_corner, sliceOrbitPerm_pos_corner _ _ _ hk]
      simp [sliceConfigTuple, hk]
    | singleEdge hodd s =>
      rw [orbitTupleToOrbitPerm_singleEdge, sliceOrbitPerm_pos_singleEdge _ _ _ hk]
      simp [sliceConfigTuple, hk]
    | coupledEdge i s =>
      rw [orbitTupleToOrbitPerm_coupledEdge, sliceOrbitPerm_pos_coupledEdge _ _ _ hk]
      simp only [sliceConfigTuple, hk, ↓reduceIte]
      by_cases hik : i.1.1 = k.1
      · simp only [hik, ↓reduceIte, wreathToStickerPerm_apply, Pi.one_apply, toAdd_one, add_zero]
        exact congrArg (OrbitSticker.coupledEdge i)
          (Prod.ext (coupledEdgeSliceTurn_fst f s) (coupledEdgeSliceTurn_snd f s))
      · simp [hik]
    | centerCorner i p =>
      rw [orbitTupleToOrbitPerm_centerCorner, sliceOrbitPerm_pos_centerCorner _ _ _ hk]
      simp only [sliceConfigTuple, hk, ↓reduceIte]
      split_ifs
      all_goals rfl
    | centerEdge p q =>
      rw [orbitTupleToOrbitPerm_centerEdge, sliceOrbitPerm_pos_centerEdge _ _ _ hk]
      simp only [sliceConfigTuple, hk, ↓reduceIte]
      split_ifs
      all_goals rfl
    | fixedCenter hodd g =>
      rw [orbitTupleToOrbitPerm_fixedCenter, sliceOrbitPerm_pos_fixedCenter _ _ _ hk]

private lemma coupledSliceSignHom_sliceTurn {n : ℕ} (hn : 2 ≤ n) (f : Face) (k : Fin (n / 2))
    (j : CenterSliceIdx n) :
    coupledSliceSignHom hn j
        ⟨sliceTurn n f ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.div_le_self n 2)⟩,
          sliceTurn_isCubieReassembly n f k⟩ =
      if k.1 = 0 then 1 else if j.1.1 = k.1 then -1 else 1 := by
  let gc : ConfigGroup n :=
    ⟨sliceTurn n f ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.div_le_self n 2)⟩,
      sliceTurn_isCubieReassembly n f k⟩
  by_cases hj : j.1.1 < n / 2
  · let ic : CoupledSliceIdx n := ⟨⟨j.1.1, hj⟩, j.2⟩
    have h1 : coupledSliceSignHom hn j gc = Equiv.Perm.sign (coupledEdgePermHom hn ic gc) :=
      coupledSliceSignHom_apply_lt hn j hj gc
    have h2 : coupledEdgePermHom hn ic gc = ((sliceConfigTuple n f k).2.2.1 ic).right := by
      rw [coupledEdgePermHom_apply hn ic gc, configTupleOf_sliceTurn hn f k]
    rw [h1, h2]
    have hic : ic.1.1 = j.1.1 := rfl
    by_cases hk : k.1 = 0
    · simp [sliceConfigTuple, hk, coupledEdgeOuterPosTurn_sign]
    · by_cases hjk : j.1.1 = k.1
      · simp [sliceConfigTuple, hk, hic, hjk, coupledEdgeSlicePosTurn_sign]
      · simp [sliceConfigTuple, hk, hic, hjk]
  · rw [coupledSliceSignHom_apply_not_lt hn j hj gc]
    by_cases hk : k.1 = 0
    · simp [hk]
    · have hjk : j.1.1 ≠ k.1 := fun h ↦ hj (h ▸ k.2)
      simp [hk, hjk]

/-- General invariant theorem (`2 ≤ n`) underlying Theorems 8 and 9: every move $g \in
\mathbf{G}_n$ satisfies center-corner parity locking, center-edge parity coupling, zero-sum corner
twist, and zero coupled-edge flip. -/
theorem cubeGroup_invariants {n : ℕ} (hn : 2 ≤ n) {g : Equiv.Perm (Sticker n)}
    (hg : g ∈ CubeGroup n) :
    let gc : ConfigGroup n := ⟨g, cubeGroup_le_configGroup n hg⟩
    (∀ i : CoupledSliceIdx n,
      Equiv.Perm.sign (cornerPermHom hn gc) = Equiv.Perm.sign (centerCornerPermHom hn i gc)) ∧
    (∀ p : CenterEdgeOrbitIdx n,
      Equiv.Perm.sign (centerEdgePermHom hn p gc) =
        Equiv.Perm.sign (cornerPermHom hn gc) *
          Equiv.Perm.sign (coupledEdgePermHom hn p.1.1 gc) *
          coupledSliceSignHom hn p.1.2 gc) ∧
    (∑ c : CornerPos, cornerOrient hn gc c = 0) ∧
    (∀ i : CoupledSliceIdx n, coupledEdgeOrient hn i gc = 0) := by
  let S : Subgroup (ConfigGroup n) :=
    { carrier := {gc |
        (∀ i : CoupledSliceIdx n,
          Equiv.Perm.sign (cornerPermHom hn gc) = Equiv.Perm.sign (centerCornerPermHom hn i gc)) ∧
        (∀ p : CenterEdgeOrbitIdx n,
          Equiv.Perm.sign (centerEdgePermHom hn p gc) =
            Equiv.Perm.sign (cornerPermHom hn gc) *
              Equiv.Perm.sign (coupledEdgePermHom hn p.1.1 gc) *
              coupledSliceSignHom hn p.1.2 gc) ∧
        cornerOrientSumHom hn gc = 1 ∧
        ∀ i : CoupledSliceIdx n, coupledEdgeOrient hn i gc = 0}
      one_mem' := ⟨fun _ ↦ by simp,
        fun _ ↦ by simp,
        map_one _,
        fun i ↦ by rw [coupledEdgeOrient_eq_zero_iff, map_one]; rfl⟩
      mul_mem' := by
        rintro a b ⟨ha1, ha2, ha3, ha4⟩ ⟨hb1, hb2, hb3, hb4⟩
        refine ⟨fun i ↦ ?_, fun p ↦ ?_, by rw [map_mul, ha3, hb3, one_mul], fun i ↦ ?_⟩
        · rw [map_mul, map_mul, map_mul, map_mul, ha1 i, hb1 i]
        · rw [map_mul, map_mul, map_mul, map_mul, map_mul, map_mul, map_mul, ha2 p, hb2 p]
          ac_rfl
        · have ha4' := (coupledEdgeOrient_eq_zero_iff hn i a).mp (ha4 i)
          have hb4' := (coupledEdgeOrient_eq_zero_iff hn i b).mp (hb4 i)
          rw [coupledEdgeOrient_eq_zero_iff]
          funext e
          rw [map_mul, Prod.snd_mul, Prod.snd_mul, Prod.fst_mul, Pi.mul_apply,
            TauCeti.PermutationWreathProduct.mul_left, ha4', hb4']
          simp
      inv_mem' := by
        rintro a ⟨ha1, ha2, ha3, ha4⟩
        refine ⟨fun i ↦ ?_, fun p ↦ ?_, by rw [map_inv, ha3, inv_one], fun i ↦ ?_⟩
        · rw [map_inv, map_inv, map_inv, map_inv, ha1 i]
        · simp only [map_inv, ha2 p, mul_inv_rev]
          ac_rfl
        · have ha4' := (coupledEdgeOrient_eq_zero_iff hn i a).mp (ha4 i)
          rw [coupledEdgeOrient_eq_zero_iff]
          funext e
          rw [map_inv, Prod.snd_inv, Prod.snd_inv, Prod.fst_inv, Pi.inv_apply,
            TauCeti.PermutationWreathProduct.inv_left, ha4']
          simp }
  have hgen : ∀ (f : Face) (k : Fin (n / 2)),
      (⟨sliceTurn n f ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.div_le_self n 2)⟩,
        sliceTurn_isCubieReassembly n f k⟩ : ConfigGroup n) ∈ S := by
    intro f k
    let gc : ConfigGroup n :=
      ⟨sliceTurn n f ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.div_le_self n 2)⟩,
        sliceTurn_isCubieReassembly n f k⟩
    have hcfg : configTupleOf hn gc = sliceConfigTuple n f k := configTupleOf_sliceTurn hn f k
    by_cases hk : k.1 = 0
    · refine ⟨fun i ↦ ?_, fun p ↦ ?_, ?_, fun i ↦ ?_⟩
      · rw [cornerPermHom_apply, centerCornerPermHom_apply, hcfg]
        simp only [sliceConfigTuple, hk, ↓reduceIte, cornerPosTurn_sign,
          centerCornerOuterTurn_sign]
      · have hsj : coupledSliceSignHom hn p.1.2 gc = 1 := by
          simpa [gc, hk] using coupledSliceSignHom_sliceTurn hn f k p.1.2
        rw [centerEdgePermHom_apply, cornerPermHom_apply, coupledEdgePermHom_apply, hsj, hcfg]
        simp [sliceConfigTuple, hk, centerEdgeOuterTurn_sign, cornerPosTurn_sign,
          coupledEdgeOuterPosTurn_sign]
      · rw [cornerOrientSumHom_apply]
        dsimp only [cornerOrient]
        rw [hcfg]
        simp only [sliceConfigTuple, hk, ↓reduceIte, toAdd_ofAdd,
          cornerFaceTurn_orient_sum, ofAdd_zero]
      · rw [coupledEdgeOrient_eq_zero_iff, hcfg]
        simp [sliceConfigTuple, hk]
    · refine ⟨fun i ↦ ?_, fun p ↦ ?_, ?_, fun i ↦ ?_⟩
      · rw [cornerPermHom_apply, centerCornerPermHom_apply, hcfg]
        simp only [sliceConfigTuple, hk, ↓reduceIte]
        split_ifs
        · rw [centerCornerSliceTurn_sign]
          simp
        · simp
      · have hcrn : Equiv.Perm.sign (cornerPermHom hn gc) = 1 := by
          rw [cornerPermHom_apply, hcfg]
          simp [sliceConfigTuple, hk]
        have hce1 : Equiv.Perm.sign (coupledEdgePermHom hn p.1.1 gc) =
            if p.1.1.1.1 = k.1 then -1 else 1 := by
          rw [coupledEdgePermHom_apply, hcfg]
          simp only [sliceConfigTuple, hk, ↓reduceIte]
          split_ifs
          · exact coupledEdgeSlicePosTurn_sign f
          · simp
        have hce2 : coupledSliceSignHom hn p.1.2 gc =
            if p.1.2.1.1 = k.1 then -1 else 1 := by
          simpa [gc, hk] using coupledSliceSignHom_sliceTurn hn f k p.1.2
        have hced : Equiv.Perm.sign (centerEdgePermHom hn p gc) =
            if p.1.1.1.1 = k.1 then -1 else if p.1.2.1.1 = k.1 then -1 else 1 := by
          rw [centerEdgePermHom_apply, hcfg]
          simp only [sliceConfigTuple, hk, ↓reduceIte]
          split_ifs
          · exact centerEdgeFirstTurn_sign f
          · exact centerEdgeSecondTurn_sign f
          · simp
        rw [hced, hcrn, hce1, hce2]
        by_cases hi : p.1.1.1.1 = k.1
        · have hj : p.1.2.1.1 ≠ k.1 := fun h ↦ p.2 (hi.trans h.symm)
          simp [hi, hj]
        · by_cases hj : p.1.2.1.1 = k.1
          all_goals simp [hi, hj]
      · rw [cornerOrientSumHom_apply]
        dsimp only [cornerOrient]
        rw [hcfg]
        simp [sliceConfigTuple, hk]
      · funext e
        dsimp only [coupledEdgeOrient]
        rw [hcfg]
        simp only [sliceConfigTuple, hk, ↓reduceIte]
        split_ifs
        all_goals simp
  have hle : CubeGroup n ≤ S.map (ConfigGroup n).subtype := by
    rw [cubeGroup_eq_closure, Subgroup.closure_le]
    rintro _ ⟨f, k, rfl⟩
    exact ⟨⟨sliceTurn n f ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.div_le_self n 2)⟩,
      sliceTurn_isCubieReassembly n f k⟩, hgen f k, rfl⟩
  obtain ⟨gc', hgc', hgc'_eq⟩ := hle hg
  have heq : (⟨g, cubeGroup_le_configGroup n hg⟩ : ConfigGroup n) = gc' :=
    Subtype.ext hgc'_eq.symm
  rw [heq] at *
  rcases hgc' with ⟨h1, h2, h3, h4⟩
  exact ⟨h1, h2, Multiplicative.ofAdd.injective (cornerOrientSumHom_apply hn gc' ▸ h3), h4⟩

/-- **Theorem 8** (`main.tex:471-480`): First Law of
Cubology (necessity for odd cubes). Every valid configuration $g \in \mathbf{G}_n$ of an odd
$n \times n \times n$ Rubik's Cube ($n \ge 3$) satisfies Conditions (1)–(5) of `FirstLawOdd`. -/
theorem firstLaw_necessary_odd {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n)
    {g : Equiv.Perm (Sticker n)} (hg : g ∈ CubeGroup n) :
    FirstLawOdd hn hodd ⟨g, cubeGroup_le_configGroup n hg⟩ := by
  have h2n : 2 ≤ n := by omega
  obtain ⟨h1, h2, h3, h4⟩ := cubeGroup_invariants h2n hg
  let S_odd : Subgroup (ConfigGroup n) :=
    { carrier := {gc |
        Equiv.Perm.sign (cornerPermHom h2n gc) =
          Equiv.Perm.sign (singleEdgePermHom h2n hodd gc) ∧
        singleEdgeOrientSumHom h2n hodd gc = 1}
      one_mem' := ⟨by simp, map_one _⟩
      mul_mem' := by
        rintro a b ⟨ha1, ha2⟩ ⟨hb1, hb2⟩
        exact ⟨by rw [map_mul, map_mul, map_mul, map_mul, ha1, hb1],
          by rw [map_mul, ha2, hb2, one_mul]⟩
      inv_mem' := by
        rintro a ⟨ha1, ha2⟩
        exact ⟨by rw [map_inv, map_inv, map_inv, map_inv, ha1],
          by rw [map_inv, ha2, inv_one]⟩ }
  have hgen : ∀ (f : Face) (k : Fin (n / 2)),
      (⟨sliceTurn n f ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.div_le_self n 2)⟩,
        sliceTurn_isCubieReassembly n f k⟩ : ConfigGroup n) ∈ S_odd := by
    intro f k
    let gc : ConfigGroup n :=
      ⟨sliceTurn n f ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.div_le_self n 2)⟩,
        sliceTurn_isCubieReassembly n f k⟩
    have hcfg : configTupleOf h2n gc = sliceConfigTuple n f k := configTupleOf_sliceTurn h2n f k
    by_cases hk : k.1 = 0
    · refine ⟨?_, ?_⟩
      · rw [cornerPermHom_apply, singleEdgePermHom_apply, hcfg]
        simp [sliceConfigTuple, hk, cornerPosTurn_sign, singleEdgeFacePosTurn_sign]
      · rw [singleEdgeOrientSumHom_apply]
        dsimp only [singleEdgeOrient]
        rw [hcfg]
        simp only [sliceConfigTuple, hk, ↓reduceIte, toAdd_ofAdd,
          singleEdgeFaceTurn_orient_sum, ofAdd_zero]
    · refine ⟨?_, ?_⟩
      · rw [cornerPermHom_apply, singleEdgePermHom_apply, hcfg]
        simp [sliceConfigTuple, hk]
      · rw [singleEdgeOrientSumHom_apply]
        dsimp only [singleEdgeOrient]
        rw [hcfg]
        simp [sliceConfigTuple, hk]
  have hle : CubeGroup n ≤ S_odd.map (ConfigGroup n).subtype := by
    rw [cubeGroup_eq_closure, Subgroup.closure_le]
    rintro _ ⟨f, k, rfl⟩
    exact ⟨⟨sliceTurn n f ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.div_le_self n 2)⟩,
      sliceTurn_isCubieReassembly n f k⟩, hgen f k, rfl⟩
  obtain ⟨gc', hgc', hgc'_eq⟩ := hle hg
  have heq : (⟨g, cubeGroup_le_configGroup n hg⟩ : ConfigGroup n) = gc' :=
    Subtype.ext hgc'_eq.symm
  have hmem : (⟨g, cubeGroup_le_configGroup n hg⟩ : ConfigGroup n) ∈ S_odd := heq ▸ hgc'
  exact ⟨hmem.1, h1, h2, h3,
    Multiplicative.ofAdd.injective (singleEdgeOrientSumHom_apply h2n hodd _ ▸ hmem.2), h4⟩

/-- **Theorem 9** (`main.tex:500-508`): First Law of
Cubology (necessity for even cubes). Every valid configuration $g \in \mathbf{G}_n$ of an even
$n \times n \times n$ Rubik's Cube ($n \ge 2$) satisfies Conditions (1)–(4) of `FirstLawEven`. -/
theorem firstLaw_necessary_even {n : ℕ} (hn : 2 ≤ n) (heven : Even n)
    {g : Equiv.Perm (Sticker n)} (hg : g ∈ CubeGroup n) :
    FirstLawEven hn heven ⟨g, cubeGroup_le_configGroup n hg⟩ := by
  obtain ⟨h1, h2, h3, h4⟩ := cubeGroup_invariants hn hg
  refine ⟨h1, fun p ↦ ?_, h3, h4⟩
  have hp := h2 p
  rwa [coupledSliceSignHom_of_even hn heven p.1.2] at hp

end RubiksCube

end Papers.arxiv_2112_08602
