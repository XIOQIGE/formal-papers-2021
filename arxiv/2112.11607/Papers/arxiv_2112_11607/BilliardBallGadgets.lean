module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "The Complexity of Iterated
   Reversible Computation", arXiv:2112.11607, https://arxiv.org/abs/2112.11607, DOI:
   https://doi.org/10.46298/theoretics.23.10. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_11607.BilliardBallTrace

/-!
# Section 5.1 (Gadgets): Verified Margolus BBM Tiles (`SubDelay`, `SubSwap`, Switch, InvSwitch)

This module defines the four synchronized constant-duration (`T_tile = 1012`), constant-advance
(`U_tile = 1024`), lane-spaced (`D_lane = 256`) Margolus Billiard-Ball Model tiles and proves their
exact I/O behavior and diagonal `(u, v)` bounding-box confinement using the verified 1-ball and
2-ball trace checkers from `BilliardBallTrace`.
-/

public section

namespace Papers.arxiv_2112_11607

/-- Diagonal lane spacing `v_{k+1} - v_k = 256`. -/
@[expose] def D_lane : ℤ := 256

theorem D_lane_def : D_lane = 256 := rfl

/-- Diagonal tile advance `u_out - u_in = 1024`. -/
@[expose] def U_tile : ℤ := 1024

theorem U_tile_def : U_tile = 1024 := rfl

/-- Synchronized tile duration `T_tile = 1012` (even). -/
@[expose] def T_tile : ℕ := 1012

theorem T_tile_def : T_tile = 1012 := rfl

/-- Empty BBM configuration (zero mirrors and zero balls). -/
@[expose] def bbmEmpty : BBMConfig := mirrorsConfig []

theorem bbmEmpty_apply (p : ℤ × ℤ) : bbmEmpty p = false := rfl

@[simp] theorem bbmUnion_empty_left (c : BBMConfig) : bbmUnion bbmEmpty c = c := by
  funext p; simp [bbmUnion_def, bbmEmpty_apply]

@[simp] theorem bbmUnion_empty_right (c : BBMConfig) : bbmUnion c bbmEmpty = c := by
  funext p; simp [bbmUnion_def, bbmEmpty_apply]

/-- Optional signal configuration: empty when `b = false`, `s.toConfig` when `b = true`. -/
@[expose] def optSig (b : Bool) (s : Sig) : BBMConfig :=
  if b then s.toConfig else bbmEmpty

theorem optSig_def (b : Bool) (s : Sig) : optSig b s = if b then s.toConfig else bbmEmpty := rfl

@[simp] theorem optSig_false (s : Sig) : optSig false s = bbmEmpty := rfl
@[simp] theorem optSig_true (s : Sig) : optSig true s = s.toConfig := rfl

/-- Helper: static mirrors remain fixed under `bbmRun t`. -/
theorem bbmRun_mirrors_fixed (t : ℕ) (ms : List Mirror) (hms : checkMirrors ms = true) :
    bbmRun t (mirrorsConfig ms) = mirrorsConfig ms :=
  bbmRunFrom_mirrors_fixed t false ms hms

/-- Helper: `mirrorsConfig ms` lies in `InUVBox u0 u1 v0 v1` whenever every mirror's bbox does. -/
theorem inUVBox_mirrors_of_all (ms : List Mirror) (u0 u1 v0 v1 : ℤ)
    (h : ms.all (fun m => boxInUV m.bbox u0 u1 v0 v1) = true) :
    InUVBox u0 u1 v0 v1 (mirrorsConfig ms) := by
  intro p hp
  rcases mirrorsConfig_mem_exists ms p hp with ⟨m, hm, hpm⟩
  simp only [List.all_eq_true] at h
  exact boxInUV_sound (h m hm) (m.mem_bbox p hpm)

/-- Exposed structural equality on `Dir`. -/
@[expose] def dirEq : Dir → Dir → Bool
  | .SE, .SE => true
  | .NE, .NE => true
  | .SW, .SW => true
  | .NW, .NW => true
  | _, _ => false

theorem dirEq_eq_true {a b : Dir} : dirEq a b = true ↔ a = b := by
  cases a <;> cases b <;> simp [dirEq]

/-- Exposed structural equality on `Sig`. -/
@[expose] def sigEq (a b : Sig) : Bool :=
  dirEq a.dir b.dir && a.x == b.x && a.y == b.y

theorem sigEq_eq_true {a b : Sig} : sigEq a b = true ↔ a = b := by
  cases a; cases b
  simp [sigEq, Bool.and_eq_true, dirEq_eq_true, beq_iff_eq, and_assoc]

/-- Computable 1-ball trace + endpoint + UV-box certificate checker. -/
@[expose] def checkTrace1UV (ms : List Mirror) (s₀ sFinal : Sig) (T : ℕ) (evs : List Event1)
    (u0 u1 v0 v1 : ℤ) : Bool :=
  match runTrace1Raw ms s₀ evs with
  | some (sf, t, tes) =>
    sigEq sf sFinal && (t == T) && checkTraceInUV ms tes u0 u1 v0 v1
  | none => false

/-- Computable concurrent 2-ball trace + separation + UV-box certificate checker. -/
@[expose] def checkTrace2UV (ms : List Mirror) (s₁ s₁' s₂ s₂' : Sig) (T : ℕ)
    (evs₁ evs₂ : List Event1) (u0 u1 v0 v1 : ℤ) : Bool :=
  match runTrace1Raw ms s₁ evs₁, runTrace1Raw ms s₂ evs₂ with
  | some (sf₁, t₁, tes₁), some (sf₂, t₂, tes₂) =>
    sigEq sf₁ s₁' && (t₁ == T) && sigEq sf₂ s₂' && (t₂ == T) &&
    checkTwoTracesSep tes₁ tes₂ &&
    checkTraceInUV ms tes₁ u0 u1 v0 v1 &&
    checkTraceInUV ms tes₂ u0 u1 v0 v1
  | _, _ => false

theorem checkTrace1UV_sound (ms : List Mirror) (s₀ sFinal : Sig) (T : ℕ) (evs : List Event1)
    (u0 u1 v0 v1 : ℤ) (hcm : checkMirrors ms = true) (hv : s₀.valid = true)
    (hchk : checkTrace1UV ms s₀ sFinal T evs u0 u1 v0 v1 = true) :
    bbmRun T (bbmUnion (mirrorsConfig ms) s₀.toConfig) =
      bbmUnion (mirrorsConfig ms) sFinal.toConfig ∧
    ∀ j < T, InUVBox u0 u1 v0 v1 (bbmRun j (bbmUnion (mirrorsConfig ms) s₀.toConfig)) := by
  unfold checkTrace1UV at hchk
  cases hraw : runTrace1Raw ms s₀ evs with
  | none => simp [hraw] at hchk
  | some res =>
    rcases res with ⟨sf, t, tes⟩
    simp only [hraw, Bool.and_eq_true, sigEq_eq_true, beq_iff_eq] at hchk
    rcases hchk with ⟨⟨hsf, ht⟩, huv⟩
    subst hsf; subst ht
    exact inUVBox_of_runTrace1 ms s₀ sf t evs tes u0 u1 v0 v1
      (runTrace1_of_raw ms s₀ evs _ hcm hv hraw) huv

theorem checkTrace2UV_sound (ms : List Mirror) (s₁ s₁' s₂ s₂' : Sig) (T : ℕ)
    (evs₁ evs₂ : List Event1) (u0 u1 v0 v1 : ℤ)
    (hcm : checkMirrors ms = true) (hv₁ : s₁.valid = true) (hv₂ : s₂.valid = true)
    (hchk : checkTrace2UV ms s₁ s₁' s₂ s₂' T evs₁ evs₂ u0 u1 v0 v1 = true) :
    bbmRun T (bbmUnion (mirrorsConfig ms) (bbmUnion s₁.toConfig s₂.toConfig)) =
      bbmUnion (mirrorsConfig ms) (bbmUnion s₁'.toConfig s₂'.toConfig) ∧
    ∀ j < T, InUVBox u0 u1 v0 v1
      (bbmRun j (bbmUnion (mirrorsConfig ms) (bbmUnion s₁.toConfig s₂.toConfig))) := by
  unfold checkTrace2UV at hchk
  cases hraw1 : runTrace1Raw ms s₁ evs₁ with
  | none => simp [hraw1] at hchk
  | some res1 =>
    cases hraw2 : runTrace1Raw ms s₂ evs₂ with
    | none => simp [hraw1, hraw2] at hchk
    | some res2 =>
      rcases res1 with ⟨sf₁, t₁, tes₁⟩
      rcases res2 with ⟨sf₂, t₂, tes₂⟩
      simp only [hraw1, hraw2, Bool.and_eq_true, sigEq_eq_true, beq_iff_eq] at hchk
      rcases hchk with ⟨⟨⟨⟨⟨⟨hs1, ht1⟩, hs2⟩, ht2⟩, hsep⟩, huv1⟩, huv2⟩
      subst hs1; subst ht1; subst hs2; subst ht2
      exact inUVBox_of_checkTwoTracesSep ms s₁ sf₁ s₂ sf₂ _ evs₁ evs₂ tes₁ tes₂ u0 u1 v0 v1
        (runTrace1_of_raw ms s₁ evs₁ _ hcm hv₁ hraw1)
        (runTrace1_of_raw ms s₂ evs₂ _ hcm hv₂ hraw2) hsep huv1 huv2

/-- Splice two consecutive even-duration `bbmRun` + `InUVBox` segments. -/
private theorem splice_even_uv {T₁ T₂ : ℕ} {c₀ c₁ c₂ : BBMConfig} {u0 u1 v0 v1 : ℤ}
    (hT₁ : T₁ % 2 = 0)
    (h1 : bbmRun T₁ c₀ = c₁ ∧ ∀ j < T₁, InUVBox u0 u1 v0 v1 (bbmRun j c₀))
    (h2 : bbmRun T₂ c₁ = c₂ ∧ ∀ j < T₂, InUVBox u0 u1 v0 v1 (bbmRun j c₁)) :
    bbmRun (T₁ + T₂) c₀ = c₂ ∧ ∀ j < T₁ + T₂, InUVBox u0 u1 v0 v1 (bbmRun j c₀) := by
  refine ⟨by rw [bbmRun_add_even T₁ T₂ hT₁, h1.1, h2.1], fun j hj => ?_⟩
  by_cases hlt : j < T₁
  · exact h1.2 j hlt
  · have hrew : j = T₁ + (j - T₁) := by omega
    rw [hrew, bbmRun_add_even T₁ (j - T₁) hT₁, h1.1]
    exact h2.2 (j - T₁) (by omega)

/-! ### Tile 1: `SubDelay` (1 lane: `v = 0 ↦ v = 0`, `Δu = 1024`, `T = 1012`) -/

/-- Mirror layout for the 1-lane `SubDelay` tile (`Δu = 1024`, `T = 1012`). -/
@[expose] def subDelayMirrors : List Mirror :=
  [⟨20, 23, 4, 2⟩, ⟨50, (-11), 4, 2⟩, ⟨67, 4, 2, 4⟩, ⟨58, 9, 2, 4⟩, ⟨71, 18, 2, 4⟩,
   ⟨42, 43, 2, 4⟩, ⟨56, 59, 4, 2⟩, ⟨86, 25, 4, 2⟩, ⟨103, 40, 2, 4⟩, ⟨94, 45, 2, 4⟩,
   ⟨107, 54, 2, 4⟩, ⟨78, 79, 2, 4⟩, ⟨92, 95, 4, 2⟩, ⟨122, 61, 4, 2⟩, ⟨139, 76, 2, 4⟩,
   ⟨130, 81, 2, 4⟩, ⟨143, 90, 2, 4⟩, ⟨114, 115, 2, 4⟩, ⟨128, 131, 4, 2⟩, ⟨158, 97, 4, 2⟩,
   ⟨175, 112, 2, 4⟩, ⟨166, 117, 2, 4⟩, ⟨179, 126, 2, 4⟩, ⟨150, 151, 2, 4⟩, ⟨164, 167, 4, 2⟩,
   ⟨194, 133, 4, 2⟩, ⟨211, 148, 2, 4⟩, ⟨202, 153, 2, 4⟩, ⟨215, 162, 2, 4⟩, ⟨186, 187, 2, 4⟩,
   ⟨200, 203, 4, 2⟩, ⟨230, 169, 4, 2⟩, ⟨247, 184, 2, 4⟩, ⟨238, 189, 2, 4⟩, ⟨251, 198, 2, 4⟩,
   ⟨222, 223, 2, 4⟩, ⟨236, 239, 4, 2⟩, ⟨264, 207, 4, 2⟩, ⟨281, 222, 2, 4⟩, ⟨272, 227, 2, 4⟩,
   ⟨285, 236, 2, 4⟩, ⟨258, 259, 2, 4⟩]

private def subDelayEvs : List Event1 :=
  [.free 20, .refl 0 .NE, .free 26, .refl 1 .SE, .free 10, .refl 2 .SW, .refl 3 .SE, .free 6,
   .refl 4 .SW, .free 20, .refl 5 .SE, .free 10, .refl 6 .NE, .free 26, .refl 7 .SE, .free 10,
   .refl 8 .SW, .refl 9 .SE, .free 6, .refl 10 .SW, .free 20, .refl 11 .SE, .free 10,
   .refl 12 .NE, .free 26, .refl 13 .SE, .free 10, .refl 14 .SW, .refl 15 .SE, .free 6,
   .refl 16 .SW, .free 20, .refl 17 .SE, .free 10, .refl 18 .NE, .free 26, .refl 19 .SE,
   .free 10, .refl 20 .SW, .refl 21 .SE, .free 6, .refl 22 .SW, .free 20, .refl 23 .SE,
   .free 10, .refl 24 .NE, .free 26, .refl 25 .SE, .free 10, .refl 26 .SW, .refl 27 .SE,
   .free 6, .refl 28 .SW, .free 20, .refl 29 .SE, .free 10, .refl 30 .NE, .free 26,
   .refl 31 .SE, .free 10, .refl 32 .SW, .refl 33 .SE, .free 6, .refl 34 .SW, .free 20,
   .refl 35 .SE, .free 10, .refl 36 .NE, .free 24, .refl 37 .SE, .free 10, .refl 38 .SW,
   .refl 39 .SE, .free 6, .refl 40 .SW, .free 18, .refl 41 .SE, .free 60, .free 60, .free 60,
   .free 60, .free 10]

theorem subDelayMirrors_valid : checkMirrors subDelayMirrors = true := by decide

theorem subDelayMirrors_uv :
    subDelayMirrors.all (fun m => boxInUV m.bbox 10 1014 (-120) 120) = true := by decide

private theorem subDelay_trace_ok :
    checkTrace1UV subDelayMirrors (sigSE_uv 0 0) (sigSE_uv 1024 0) 1012 subDelayEvs
      0 1026 (-120) 120 = true := by decide

theorem subDelay_spec (b : Bool) :
    bbmRun T_tile (bbmUnion (mirrorsConfig subDelayMirrors) (optSig b (sigSE_uv 0 0))) =
      bbmUnion (mirrorsConfig subDelayMirrors) (optSig b (sigSE_uv U_tile 0)) ∧
    ∀ j < T_tile, InUVBox 0 1026 (-120) 120
      (bbmRun j (bbmUnion (mirrorsConfig subDelayMirrors) (optSig b (sigSE_uv 0 0)))) := by
  cases b
  · simp only [optSig_false, bbmUnion_empty_right]
    refine ⟨bbmRun_mirrors_fixed T_tile subDelayMirrors subDelayMirrors_valid, fun j _ => ?_⟩
    rw [bbmRun_mirrors_fixed j subDelayMirrors subDelayMirrors_valid]
    intro p hp
    have h := inUVBox_mirrors_of_all subDelayMirrors 10 1014 (-120) 120 subDelayMirrors_uv p hp
    omega
  · exact checkTrace1UV_sound subDelayMirrors (sigSE_uv 0 0) (sigSE_uv 1024 0) 1012 subDelayEvs
      0 1026 (-120) 120 subDelayMirrors_valid (by decide) subDelay_trace_ok

/-! ### Tile 2: `SubSwap` (2 lanes: `(v=0, v=256) ↦ (v=256, v=0)`, `Δu = 1024`, `T = 1012`) -/

/-- Mirror layout for the 2-lane `SubSwap` tile (`Δu = 1024`, `T = 1012`). -/
@[expose] def subSwapMirrors : List Mirror :=
  [⟨23, 20, 2, 4⟩, ⟨0, 39, 2, 4⟩, ⟨13, 48, 2, 4⟩, ⟨(-12), 69, 2, 4⟩, ⟨245, 322, 2, 4⟩,
   ⟨198, 365, 2, 4⟩, ⟨211, 374, 2, 4⟩, ⟨162, 419, 2, 4⟩, ⟨176, 435, 4, 2⟩, ⟨206, 401, 4, 2⟩,
   ⟨223, 416, 2, 4⟩, ⟨214, 421, 2, 4⟩, ⟨227, 430, 2, 4⟩, ⟨198, 455, 2, 4⟩, ⟨212, 471, 4, 2⟩,
   ⟨242, 437, 4, 2⟩, ⟨259, 452, 2, 4⟩, ⟨250, 457, 2, 4⟩, ⟨263, 466, 2, 4⟩, ⟨234, 491, 2, 4⟩,
   ⟨248, 507, 4, 2⟩, ⟨278, 473, 4, 2⟩, ⟨295, 488, 2, 4⟩, ⟨286, 493, 2, 4⟩, ⟨299, 502, 2, 4⟩,
   ⟨270, 527, 2, 4⟩, ⟨284, 543, 4, 2⟩, ⟨314, 509, 4, 2⟩, ⟨331, 524, 2, 4⟩, ⟨322, 529, 2, 4⟩,
   ⟨335, 538, 2, 4⟩, ⟨306, 563, 2, 4⟩, ⟨320, 579, 4, 2⟩, ⟨348, 547, 4, 2⟩, ⟨365, 562, 2, 4⟩,
   ⟨356, 567, 2, 4⟩, ⟨369, 576, 2, 4⟩, ⟨342, 599, 2, 4⟩, ⟨(-58), 201, 4, 2⟩, ⟨70, 69, 4, 2⟩,
   ⟨84, 87, 4, 2⟩, ⟨114, 53, 4, 2⟩, ⟨131, 68, 2, 4⟩, ⟨122, 73, 2, 4⟩, ⟨135, 82, 2, 4⟩,
   ⟨106, 107, 2, 4⟩, ⟨120, 123, 4, 2⟩, ⟨150, 89, 4, 2⟩, ⟨167, 104, 2, 4⟩, ⟨158, 109, 2, 4⟩,
   ⟨171, 118, 2, 4⟩, ⟨142, 143, 2, 4⟩, ⟨156, 159, 4, 2⟩, ⟨186, 125, 4, 2⟩, ⟨203, 140, 2, 4⟩,
   ⟨194, 145, 2, 4⟩, ⟨207, 154, 2, 4⟩, ⟨178, 179, 2, 4⟩, ⟨192, 195, 4, 2⟩, ⟨222, 161, 4, 2⟩,
   ⟨239, 176, 2, 4⟩, ⟨230, 181, 2, 4⟩, ⟨243, 190, 2, 4⟩, ⟨214, 215, 2, 4⟩, ⟨228, 231, 4, 2⟩,
   ⟨246, 209, 4, 2⟩, ⟨263, 224, 2, 4⟩, ⟨254, 229, 2, 4⟩, ⟨267, 238, 2, 4⟩, ⟨250, 251, 2, 4⟩,
   ⟨264, 267, 4, 2⟩, ⟨274, 253, 4, 2⟩, ⟨291, 268, 2, 4⟩, ⟨282, 273, 2, 4⟩, ⟨295, 282, 2, 4⟩,
   ⟨286, 287, 2, 4⟩]

private def subSwapEvs0 : List Event1 :=
  [.free 20, .refl 0 .SW, .free 14, .refl 1 .SE, .free 6, .refl 2 .SW, .free 16, .refl 3 .SE,
   .free 60, .free 60, .free 60, .free 60, .free 10, .refl 4 .SW, .free 38, .refl 5 .SE,
   .free 6, .refl 6 .SW, .free 40, .refl 7 .SE, .free 10, .refl 8 .NE, .free 26, .refl 9 .SE,
   .free 10, .refl 10 .SW, .refl 11 .SE, .free 6, .refl 12 .SW, .free 20, .refl 13 .SE,
   .free 10, .refl 14 .NE, .free 26, .refl 15 .SE, .free 10, .refl 16 .SW, .refl 17 .SE,
   .free 6, .refl 18 .SW, .free 20, .refl 19 .SE, .free 10, .refl 20 .NE, .free 26,
   .refl 21 .SE, .free 10, .refl 22 .SW, .refl 23 .SE, .free 6, .refl 24 .SW, .free 20,
   .refl 25 .SE, .free 10, .refl 26 .NE, .free 26, .refl 27 .SE, .free 10, .refl 28 .SW,
   .refl 29 .SE, .free 6, .refl 30 .SW, .free 20, .refl 31 .SE, .free 10, .refl 32 .NE,
   .free 24, .refl 33 .SE, .free 10, .refl 34 .SW, .refl 35 .SE, .free 6, .refl 36 .SW,
   .free 18, .refl 37 .SE, .free 38]

private def subSwapEvs1 : List Event1 :=
  [.free 60, .free 10, .refl 38 .NE, .free 60, .free 60, .free 4, .refl 39 .SE, .free 10,
   .refl 40 .NE, .free 26, .refl 41 .SE, .free 10, .refl 42 .SW, .refl 43 .SE, .free 6,
   .refl 44 .SW, .free 20, .refl 45 .SE, .free 10, .refl 46 .NE, .free 26, .refl 47 .SE,
   .free 10, .refl 48 .SW, .refl 49 .SE, .free 6, .refl 50 .SW, .free 20, .refl 51 .SE,
   .free 10, .refl 52 .NE, .free 26, .refl 53 .SE, .free 10, .refl 54 .SW, .refl 55 .SE,
   .free 6, .refl 56 .SW, .free 20, .refl 57 .SE, .free 10, .refl 58 .NE, .free 26,
   .refl 59 .SE, .free 10, .refl 60 .SW, .refl 61 .SE, .free 6, .refl 62 .SW, .free 20,
   .refl 63 .SE, .free 10, .refl 64 .NE, .free 14, .refl 65 .SE, .free 10, .refl 66 .SW,
   .refl 67 .SE, .free 6, .refl 68 .SW, .free 8, .refl 69 .SE, .free 10, .refl 70 .NE, .free 6,
   .refl 71 .SE, .free 10, .refl 72 .SW, .refl 73 .SE, .free 6, .refl 74 .SW, .refl 75 .SE,
   .free 60, .free 60, .free 60, .free 42]

theorem subSwapMirrors_valid : checkMirrors subSwapMirrors = true := by decide

theorem subSwapMirrors_uv :
    subSwapMirrors.all (fun m => boxInUV m.bbox 10 1014 (-120) 376) = true := by decide

private theorem subSwap_trace0_ok :
    checkTrace1UV subSwapMirrors (sigSE_uv 0 0) (sigSE_uv 1024 256) 1012 subSwapEvs0
      0 1026 (-120) 376 = true := by decide

private theorem subSwap_trace1_ok :
    checkTrace1UV subSwapMirrors (sigSE_uv 0 256) (sigSE_uv 1024 0) 1012 subSwapEvs1
      0 1026 (-120) 376 = true := by decide

private theorem subSwap_trace2_ok :
    checkTrace2UV subSwapMirrors (sigSE_uv 0 0) (sigSE_uv 1024 256)
      (sigSE_uv 0 256) (sigSE_uv 1024 0) 1012 subSwapEvs0 subSwapEvs1
      0 1026 (-120) 376 = true := by decide

theorem subSwap_spec (b₀ b₁ : Bool) :
    bbmRun T_tile (bbmUnion (mirrorsConfig subSwapMirrors)
        (bbmUnion (optSig b₀ (sigSE_uv 0 0)) (optSig b₁ (sigSE_uv 0 256)))) =
      bbmUnion (mirrorsConfig subSwapMirrors)
        (bbmUnion (optSig b₁ (sigSE_uv U_tile 0)) (optSig b₀ (sigSE_uv U_tile 256))) ∧
    ∀ j < T_tile, InUVBox 0 1026 (-120) 376
      (bbmRun j (bbmUnion (mirrorsConfig subSwapMirrors)
        (bbmUnion (optSig b₀ (sigSE_uv 0 0)) (optSig b₁ (sigSE_uv 0 256))))) := by
  cases b₀ <;> cases b₁
  · simp only [optSig_false, bbmUnion_empty_right]
    refine ⟨bbmRun_mirrors_fixed T_tile subSwapMirrors subSwapMirrors_valid, fun j _ => ?_⟩
    rw [bbmRun_mirrors_fixed j subSwapMirrors subSwapMirrors_valid]
    intro p hp
    have h := inUVBox_mirrors_of_all subSwapMirrors 10 1014 (-120) 376 subSwapMirrors_uv p hp
    omega
  · simp only [optSig_false, optSig_true, bbmUnion_empty_left, bbmUnion_empty_right]
    exact checkTrace1UV_sound subSwapMirrors (sigSE_uv 0 256) (sigSE_uv 1024 0) 1012 subSwapEvs1
      0 1026 (-120) 376 subSwapMirrors_valid (by decide) subSwap_trace1_ok
  · simp only [optSig_false, optSig_true, bbmUnion_empty_left, bbmUnion_empty_right]
    exact checkTrace1UV_sound subSwapMirrors (sigSE_uv 0 0) (sigSE_uv 1024 256) 1012 subSwapEvs0
      0 1026 (-120) 376 subSwapMirrors_valid (by decide) subSwap_trace0_ok
  · simp only [optSig_true]
    have h := checkTrace2UV_sound subSwapMirrors (sigSE_uv 0 0) (sigSE_uv 1024 256)
      (sigSE_uv 0 256) (sigSE_uv 1024 0) 1012 subSwapEvs0 subSwapEvs1 0 1026 (-120) 376
      subSwapMirrors_valid (by decide) (by decide) subSwap_trace2_ok
    refine ⟨?_, h.2⟩
    unfold T_tile U_tile; rw [h.1]; funext p; simp [bbmUnion_def, Bool.or_comm]

/-! ### Tile 3: `StdSwitch` (3 lanes: `(0, X, C) ↦ (¬C ∧ X, C ∧ X, C)`, `Δu = 1024`, `T = 1012`) -/

/-- Mirror layout for the 3-lane `StdSwitch` tile (`Δu = 1024`, `T = 1012`). -/
@[expose] def stdSwitchMirrors : List Mirror :=
  [⟨(-136), 379, 4, 2⟩, ⟨(-117), 136, 2, 4⟩, ⟨(-142), 157, 2, 4⟩, ⟨(-128), 173, 4, 2⟩,
   ⟨(-108), 149, 4, 2⟩, ⟨(-91), 164, 2, 4⟩, ⟨(-100), 169, 2, 4⟩, ⟨(-87), 178, 2, 4⟩,
   ⟨(-106), 193, 2, 4⟩, ⟨(-92), 209, 4, 2⟩, ⟨(-82), 195, 4, 2⟩, ⟨(-65), 210, 2, 4⟩,
   ⟨(-74), 215, 2, 4⟩, ⟨(-61), 224, 2, 4⟩, ⟨(-70), 229, 2, 4⟩, ⟨(-24), 261, 4, 2⟩,
   ⟨(-10), 249, 4, 2⟩, ⟨(-6), 297, 4, 2⟩, ⟨0, 287, 4, 2⟩, ⟨17, 302, 2, 4⟩, ⟨(-10), 325, 2, 4⟩,
   ⟨3, 334, 2, 4⟩, ⟨(-24), 357, 2, 4⟩, ⟨(-10), 373, 4, 2⟩, ⟨20, 339, 4, 2⟩, ⟨37, 354, 2, 4⟩,
   ⟨28, 359, 2, 4⟩, ⟨41, 368, 2, 4⟩, ⟨12, 393, 2, 4⟩, ⟨26, 409, 4, 2⟩, ⟨56, 375, 4, 2⟩,
   ⟨73, 390, 2, 4⟩, ⟨64, 395, 2, 4⟩, ⟨77, 404, 2, 4⟩, ⟨48, 429, 2, 4⟩, ⟨62, 445, 4, 2⟩,
   ⟨78, 425, 4, 2⟩, ⟨95, 440, 2, 4⟩, ⟨86, 445, 2, 4⟩, ⟨99, 454, 2, 4⟩, ⟨84, 465, 2, 4⟩,
   ⟨(-7), 276, 2, 4⟩, ⟨(-56), 321, 2, 4⟩, ⟨(-43), 330, 2, 4⟩, ⟨(-94), 377, 2, 4⟩,
   ⟨(-80), 393, 4, 2⟩, ⟨(-56), 365, 4, 2⟩, ⟨(-39), 380, 2, 4⟩, ⟨(-48), 385, 2, 4⟩,
   ⟨(-35), 394, 2, 4⟩, ⟨(-58), 413, 2, 4⟩, ⟨(-44), 429, 4, 2⟩, ⟨(-34), 415, 4, 2⟩,
   ⟨(-17), 430, 2, 4⟩, ⟨(-26), 435, 2, 4⟩, ⟨(-13), 444, 2, 4⟩, ⟨(-22), 449, 2, 4⟩,
   ⟨128, 601, 4, 2⟩, ⟨166, 559, 4, 2⟩, ⟨176, 573, 4, 2⟩, ⟨4, 267, 4, 2⟩, ⟨14, 253, 4, 2⟩,
   ⟨68, 311, 4, 2⟩, ⟨96, 279, 4, 2⟩, ⟨113, 294, 2, 4⟩, ⟨104, 299, 2, 4⟩, ⟨117, 308, 2, 4⟩,
   ⟨90, 331, 2, 4⟩, ⟨104, 347, 4, 2⟩, ⟨114, 333, 4, 2⟩, ⟨131, 348, 2, 4⟩, ⟨122, 353, 2, 4⟩,
   ⟨135, 362, 2, 4⟩, ⟨126, 367, 2, 4⟩, ⟨223, 460, 2, 4⟩, ⟨174, 505, 2, 4⟩, ⟨187, 514, 2, 4⟩,
   ⟨138, 559, 2, 4⟩, ⟨162, 585, 4, 2⟩, ⟨22, 323, 4, 2⟩, ⟨176, 165, 4, 2⟩, ⟨189, 176, 2, 4⟩,
   ⟨180, 181, 2, 4⟩, ⟨194, 197, 4, 2⟩, ⟨224, 163, 4, 2⟩, ⟨241, 178, 2, 4⟩, ⟨232, 183, 2, 4⟩,
   ⟨245, 192, 2, 4⟩, ⟨216, 217, 2, 4⟩, ⟨230, 233, 4, 2⟩, ⟨260, 199, 4, 2⟩, ⟨277, 214, 2, 4⟩,
   ⟨268, 219, 2, 4⟩, ⟨281, 228, 2, 4⟩, ⟨252, 253, 2, 4⟩, ⟨266, 269, 4, 2⟩, ⟨284, 247, 4, 2⟩,
   ⟨301, 262, 2, 4⟩, ⟨292, 267, 2, 4⟩, ⟨305, 276, 2, 4⟩, ⟨288, 289, 2, 4⟩, ⟨302, 305, 4, 2⟩,
   ⟨312, 291, 4, 2⟩, ⟨329, 306, 2, 4⟩, ⟨320, 311, 2, 4⟩, ⟨333, 320, 2, 4⟩, ⟨324, 325, 2, 4⟩,
   ⟨196, 581, 4, 2⟩, ⟨264, 509, 4, 2⟩, ⟨277, 520, 2, 4⟩, ⟨268, 525, 2, 4⟩, ⟨282, 541, 4, 2⟩,
   ⟨304, 515, 4, 2⟩, ⟨321, 530, 2, 4⟩, ⟨312, 535, 2, 4⟩, ⟨325, 544, 2, 4⟩, ⟨304, 561, 2, 4⟩,
   ⟨192, 551, 4, 2⟩, ⟨203, 560, 2, 4⟩, ⟨162, 597, 2, 4⟩, ⟨175, 606, 2, 4⟩, ⟨132, 645, 2, 4⟩,
   ⟨146, 661, 4, 2⟩, ⟨160, 643, 4, 2⟩, ⟨177, 658, 2, 4⟩, ⟨168, 663, 2, 4⟩, ⟨181, 672, 2, 4⟩,
   ⟨168, 681, 2, 4⟩]

private def swEvsXPre : List Event1 :=
  [.free 8, .refl 1 .SW, .free 16, .refl 2 .SE, .free 10, .refl 3 .NE, .free 16, .refl 4 .SE,
   .free 10, .refl 5 .SW, .refl 6 .SE, .free 6, .refl 7 .SW, .free 10, .refl 8 .SE, .free 10,
   .refl 9 .NE, .free 6, .refl 10 .SE, .free 10, .refl 11 .SW, .refl 12 .SE, .free 6,
   .refl 13 .SW, .refl 14 .SE, .free 34]

private def swEvsCPre : List Event1 :=
  [.free 60, .free 60, .refl 0 .NE, .free 60, .free 40]

private def swEvsXc : List Event1 :=
  [.free 20, .refl 17 .NE, .free 2, .refl 18 .SE, .free 10, .refl 19 .SW, .free 18,
   .refl 20 .SE, .free 6, .refl 21 .SW, .free 18, .refl 22 .SE, .free 10, .refl 23 .NE,
   .free 26, .refl 24 .SE, .free 10, .refl 25 .SW, .refl 26 .SE, .free 6, .refl 27 .SW,
   .free 20, .refl 28 .SE, .free 10, .refl 29 .NE, .free 26, .refl 30 .SE, .free 10,
   .refl 31 .SW, .refl 32 .SE, .free 6, .refl 33 .SW, .free 20, .refl 34 .SE, .free 10,
   .refl 35 .NE, .free 12, .refl 36 .SE, .free 10, .refl 37 .SW, .refl 38 .SE, .free 6,
   .refl 39 .SW, .free 6, .refl 40 .SE, .free 48, .free 44]

private def swEvsCc : List Event1 :=
  [.free 2, .refl 15 .SE, .free 10, .refl 41 .SW, .free 40, .refl 42 .SE, .free 6,
   .refl 43 .SW, .free 42, .refl 44 .SE, .free 10, .refl 45 .NE, .free 20, .refl 46 .SE,
   .free 10, .refl 47 .SW, .refl 48 .SE, .free 6, .refl 49 .SW, .free 14, .refl 50 .SE,
   .free 10, .refl 51 .NE, .free 6, .refl 52 .SE, .free 10, .refl 53 .SW, .refl 54 .SE,
   .free 6, .refl 55 .SW, .refl 56 .SE, .free 60, .free 60, .free 26, .refl 57 .NE, .free 34,
   .refl 58 .SE, .free 6, .refl 59 .NE]

private def swEvsXu : List Event1 :=
  [.free 8, .refl 1 .SW, .free 16, .refl 2 .SE, .free 10, .refl 3 .NE, .free 16, .refl 4 .SE,
   .free 10, .refl 5 .SW, .refl 6 .SE, .free 6, .refl 7 .SW, .free 10, .refl 8 .SE, .free 10,
   .refl 9 .NE, .free 6, .refl 10 .SE, .free 10, .refl 11 .SW, .refl 12 .SE, .free 6,
   .refl 13 .SW, .refl 14 .SE, .free 34, .free 8, .free 20, .pass 17 .hSE, .free 20,
   .refl 79 .NE, .free 60, .free 60, .free 30, .refl 80 .SE, .free 6, .refl 81 .SW,
   .refl 82 .SE, .free 10, .refl 83 .NE, .free 26, .refl 84 .SE, .free 10, .refl 85 .SW,
   .refl 86 .SE, .free 6, .refl 87 .SW, .free 20, .refl 88 .SE, .free 10, .refl 89 .NE,
   .free 26, .refl 90 .SE, .free 10, .refl 91 .SW, .refl 92 .SE, .free 6, .refl 93 .SW,
   .free 20, .refl 94 .SE, .free 10, .refl 95 .NE, .free 14, .refl 96 .SE, .free 10,
   .refl 97 .SW, .refl 98 .SE, .free 6, .refl 99 .SW, .free 8, .refl 100 .SE, .free 10,
   .refl 101 .NE, .free 6, .refl 102 .SE, .free 10, .refl 103 .SW, .refl 104 .SE, .free 6,
   .refl 105 .SW, .refl 106 .SE, .free 60, .free 60, .free 60, .free 4]

private def swEvsCuf : List Event1 :=
  [.free 60, .free 60, .refl 0 .NE, .free 60, .free 40, .free 8, .free 2, .pass 15 .hNE,
   .free 6, .refl 16 .SE, .free 10, .refl 60 .NE, .free 6, .refl 61 .SE, .free 50,
   .refl 62 .NE, .free 24, .refl 63 .SE, .free 10, .refl 64 .SW, .refl 65 .SE, .free 6,
   .refl 66 .SW, .free 18, .refl 67 .SE, .free 10, .refl 68 .NE, .free 6, .refl 69 .SE,
   .free 10, .refl 70 .SW, .refl 71 .SE, .free 6, .refl 72 .SW, .refl 73 .SE, .free 60,
   .free 30, .refl 74 .SW, .free 40, .refl 75 .SE, .free 6, .refl 76 .SW, .free 40,
   .refl 77 .SE, .free 20, .refl 78 .NE, .free 6, .pass 59 .hNE2, .free 8, .free 6,
   .refl 117 .SE, .free 4, .refl 118 .SW, .free 32, .refl 119 .SE, .free 6, .refl 120 .SW,
   .free 34, .refl 121 .SE, .free 10, .refl 122 .NE, .free 10, .refl 123 .SE, .free 10,
   .refl 124 .SW, .refl 125 .SE, .free 6, .refl 126 .SW, .free 4, .refl 127 .SE, .free 60,
   .free 24]

private def swEvsXPost : List Event1 :=
  [.free 10, .refl 107 .NE, .free 60, .free 4, .refl 108 .SE, .free 6, .refl 109 .SW,
   .refl 110 .SE, .free 10, .refl 111 .NE, .free 18, .refl 112 .SE, .free 10, .refl 113 .SW,
   .refl 114 .SE, .free 6, .refl 115 .SW, .free 12, .refl 116 .SE, .free 60, .free 16]

private def swEvsCPost : List Event1 :=
  [.free 6, .refl 117 .SE, .free 4, .refl 118 .SW, .free 32, .refl 119 .SE, .free 6,
   .refl 120 .SW, .free 34, .refl 121 .SE, .free 10, .refl 122 .NE, .free 10, .refl 123 .SE,
   .free 10, .refl 124 .SW, .refl 125 .SE, .free 6, .refl 126 .SW, .free 4, .refl 127 .SE,
   .free 60, .free 24]

theorem stdSwitchMirrors_valid : checkMirrors stdSwitchMirrors = true := by decide

theorem stdSwitchMirrors_uv :
    stdSwitchMirrors.all (fun m => boxInUV m.bbox 10 1014 (-120) 632) = true := by decide

private theorem sw_mirrors_uv_wide :
    stdSwitchMirrors.all (fun m => boxInUV m.bbox 0 1026 (-120) 632) = true := by decide

private theorem sw_coll1_sep :
    stdSwitchMirrors.all (fun m => boxSep (-32, -24, 265, 276) m.bbox) = true := by decide

private theorem sw_coll2_sep :
    stdSwitchMirrors.all (fun m => boxSep (180, 188, 559, 570) m.bbox) = true := by decide

private theorem sw_pre_ok :
    checkTrace2UV stdSwitchMirrors (sigSE_uv 0 256) ⟨.SE, -32, 266⟩
      (sigSE_uv 0 512) ⟨.NE, -32, 275⟩ 226 swEvsXPre swEvsCPre
      0 1026 (-120) 632 = true := by decide

private theorem sw_mid_ok :
    checkTrace2UV stdSwitchMirrors ⟨.SE, -26, 274⟩ ⟨.SE, 180, 560⟩
      ⟨.NE, -26, 267⟩ ⟨.NE, 180, 569⟩ 498 swEvsXc swEvsCc
      0 1026 (-120) 632 = true := by decide

private theorem sw_post_ok :
    checkTrace2UV stdSwitchMirrors ⟨.SE, 186, 568⟩ (sigSE_uv 1024 256)
      ⟨.NE, 186, 561⟩ (sigSE_uv 1024 512) 272 swEvsXPost swEvsCPost
      0 1026 (-120) 632 = true := by decide

private theorem sw_xu_ok :
    checkTrace1UV stdSwitchMirrors (sigSE_uv 0 256) (sigSE_uv 1024 0) 1012 swEvsXu
      0 1026 (-120) 632 = true := by decide

private theorem sw_cuf_ok :
    checkTrace1UV stdSwitchMirrors (sigSE_uv 0 512) (sigSE_uv 1024 512) 1012 swEvsCuf
      0 1026 (-120) 632 = true := by decide

theorem stdSwitch_spec (x c : Bool) :
    bbmRun T_tile (bbmUnion (mirrorsConfig stdSwitchMirrors)
        (bbmUnion (optSig x (sigSE_uv 0 256)) (optSig c (sigSE_uv 0 512)))) =
      bbmUnion (mirrorsConfig stdSwitchMirrors)
        (bbmUnion (optSig (!c && x) (sigSE_uv U_tile 0))
          (bbmUnion (optSig (c && x) (sigSE_uv U_tile 256))
            (optSig c (sigSE_uv U_tile 512)))) ∧
    ∀ j < T_tile, InUVBox 0 1026 (-120) 632
      (bbmRun j (bbmUnion (mirrorsConfig stdSwitchMirrors)
        (bbmUnion (optSig x (sigSE_uv 0 256)) (optSig c (sigSE_uv 0 512))))) := by
  cases x <;> cases c
  · simp only [optSig_false, Bool.not_false, Bool.and_false, bbmUnion_empty_right]
    refine ⟨bbmRun_mirrors_fixed T_tile stdSwitchMirrors stdSwitchMirrors_valid, fun j _ => ?_⟩
    rw [bbmRun_mirrors_fixed j stdSwitchMirrors stdSwitchMirrors_valid]
    exact inUVBox_mirrors_of_all stdSwitchMirrors 0 1026 (-120) 632 sw_mirrors_uv_wide
  · simp only [optSig_false, optSig_true, Bool.not_true, Bool.and_false,
      bbmUnion_empty_left]
    exact checkTrace1UV_sound stdSwitchMirrors (sigSE_uv 0 512) (sigSE_uv 1024 512) 1012 swEvsCuf
      0 1026 (-120) 632 stdSwitchMirrors_valid (by decide) sw_cuf_ok
  · simp only [optSig_false, optSig_true, Bool.not_false, Bool.and_true,
      bbmUnion_empty_right]
    exact checkTrace1UV_sound stdSwitchMirrors (sigSE_uv 0 256) (sigSE_uv 1024 0) 1012 swEvsXu
      0 1026 (-120) 632 stdSwitchMirrors_valid (by decide) sw_xu_ok
  · simp only [optSig_false, optSig_true, Bool.not_true, Bool.false_and, Bool.true_and,
      bbmUnion_empty_left]
    have h1 := checkTrace2UV_sound stdSwitchMirrors (sigSE_uv 0 256) ⟨.SE, -32, 266⟩
      (sigSE_uv 0 512) ⟨.NE, -32, 275⟩ 226 swEvsXPre swEvsCPre 0 1026 (-120) 632
      stdSwitchMirrors_valid (by decide) (by decide) sw_pre_ok
    have h2 := collSENE_with_mirrors stdSwitchMirrors (-32) 266 0 1026 (-120) 632
      stdSwitchMirrors_valid (by decide) (by decide) sw_coll1_sep sw_mirrors_uv_wide (by decide)
    have h3 := checkTrace2UV_sound stdSwitchMirrors ⟨.SE, -26, 274⟩ ⟨.SE, 180, 560⟩
      ⟨.NE, -26, 267⟩ ⟨.NE, 180, 569⟩ 498 swEvsXc swEvsCc 0 1026 (-120) 632
      stdSwitchMirrors_valid (by decide) (by decide) sw_mid_ok
    have h4 := collSENE_with_mirrors stdSwitchMirrors 180 560 0 1026 (-120) 632
      stdSwitchMirrors_valid (by decide) (by decide) sw_coll2_sep sw_mirrors_uv_wide (by decide)
    have h5 := checkTrace2UV_sound stdSwitchMirrors ⟨.SE, 186, 568⟩ (sigSE_uv 1024 256)
      ⟨.NE, 186, 561⟩ (sigSE_uv 1024 512) 272 swEvsXPost swEvsCPost 0 1026 (-120) 632
      stdSwitchMirrors_valid (by decide) (by decide) sw_post_ok
    have h12 := splice_even_uv (by decide) h1 h2
    have h13 := splice_even_uv (by decide) h12 h3
    have h14 := splice_even_uv (by decide) h13 h4
    have h15 := splice_even_uv (by decide) h14 h5
    exact h15

/-! ### Tile 4: `StdInvSwitch` (`(¬C ∧ X, C ∧ X, C) ↦ (0, X, C)`, `Δu = 1024`, `T = 1012`) -/

/-- Additional mirrors augmenting `stdSwitchMirrors` to form the inverse switch tile. -/
@[expose] def stdInvSwitchExtraMirrors : List Mirror :=
  [⟨9, 6, 2, 4⟩, ⟨(-20), 31, 2, 4⟩, ⟨(-7), 40, 2, 4⟩, ⟨(-36), 65, 2, 4⟩, ⟨(-22), 81, 4, 2⟩,
   ⟨8, 47, 4, 2⟩, ⟨25, 62, 2, 4⟩, ⟨16, 67, 2, 4⟩, ⟨29, 76, 2, 4⟩, ⟨0, 101, 2, 4⟩,
   ⟨14, 117, 4, 2⟩, ⟨36, 91, 4, 2⟩, ⟨53, 106, 2, 4⟩, ⟨44, 111, 2, 4⟩, ⟨57, 120, 2, 4⟩,
   ⟨36, 137, 2, 4⟩, ⟨50, 153, 4, 2⟩, ⟨60, 139, 4, 2⟩, ⟨77, 154, 2, 4⟩, ⟨68, 159, 2, 4⟩,
   ⟨81, 168, 2, 4⟩, ⟨72, 173, 2, 4⟩, ⟨299, 396, 2, 4⟩, ⟨154, 537, 2, 4⟩]

/-- Mirror layout for the 3-lane `StdInvSwitch` tile (`Δu = 1024`, `T = 1012`). -/
@[expose] def stdInvSwitchMirrors : List Mirror :=
  stdSwitchMirrors ++ stdInvSwitchExtraMirrors

private def iswEvsXc : List Event1 :=
  [.free 20, .refl 17 .NE, .free 2, .refl 18 .SE, .free 10, .refl 19 .SW, .free 18,
   .refl 20 .SE, .free 6, .refl 21 .SW, .free 18, .refl 22 .SE, .free 10, .refl 23 .NE,
   .free 26, .refl 24 .SE, .free 10, .refl 25 .SW, .refl 26 .SE, .free 6, .refl 27 .SW,
   .free 20, .refl 28 .SE, .free 10, .refl 29 .NE, .free 26, .refl 30 .SE, .free 10,
   .refl 31 .SW, .refl 32 .SE, .free 6, .refl 33 .SW, .free 20, .refl 34 .SE, .free 10,
   .refl 35 .NE, .free 12, .refl 36 .SE, .free 10, .refl 37 .SW, .refl 38 .SE, .free 6,
   .refl 39 .SW, .free 6, .refl 40 .SE, .free 48, .free 18, .pass 151 .vSE, .free 20]

private def iswEvsAFull : List Event1 :=
  [.free 6, .refl 128 .SW, .free 14, .free 6, .refl 129 .SE, .free 6, .refl 130 .SW, .free 20,
   .refl 131 .SE, .free 10, .refl 132 .NE, .free 26, .refl 133 .SE, .free 10, .refl 134 .SW,
   .refl 135 .SE, .free 6, .refl 136 .SW, .free 20, .refl 137 .SE, .free 10, .refl 138 .NE,
   .free 18, .refl 139 .SE, .free 10, .refl 140 .SW, .refl 141 .SE, .free 6, .refl 142 .SW,
   .free 12, .refl 143 .SE, .free 10, .refl 144 .NE, .free 6, .refl 145 .SE, .free 10,
   .refl 146 .SW, .refl 147 .SE, .free 6, .refl 148 .SW, .refl 149 .SE, .free 60, .free 60,
   .free 60, .free 40, .refl 150 .SW, .free 60, .free 60, .free 16, .refl 151 .SE, .free 20,
   .free 8, .free 10, .refl 107 .NE, .free 60, .free 4, .refl 108 .SE, .free 6, .refl 109 .SW,
   .refl 110 .SE, .free 10, .refl 111 .NE, .free 18, .refl 112 .SE, .free 10, .refl 113 .SW,
   .refl 114 .SE, .free 6, .refl 115 .SW, .free 12, .refl 116 .SE, .free 60, .free 16]

theorem stdInvSwitchMirrors_valid : checkMirrors stdInvSwitchMirrors = true := by decide

theorem stdInvSwitchMirrors_uv :
    stdInvSwitchMirrors.all (fun m => boxInUV m.bbox 10 1014 (-120) 632) = true := by decide

private theorem isw_mirrors_uv_wide :
    stdInvSwitchMirrors.all (fun m => boxInUV m.bbox 0 1026 (-120) 632) = true := by decide

private theorem isw_coll1_sep :
    stdInvSwitchMirrors.all (fun m => boxSep (-32, -24, 265, 276) m.bbox) = true := by decide

private theorem isw_coll2_sep :
    stdInvSwitchMirrors.all (fun m => boxSep (180, 188, 559, 570) m.bbox) = true := by decide

private theorem isw_pre_ok :
    checkTrace2UV stdInvSwitchMirrors (sigSE_uv 0 256) ⟨.SE, -32, 266⟩
      (sigSE_uv 0 512) ⟨.NE, -32, 275⟩ 226 swEvsXPre swEvsCPre
      0 1026 (-120) 632 = true := by decide

private theorem isw_mid_ok :
    checkTrace2UV stdInvSwitchMirrors ⟨.SE, -26, 274⟩ ⟨.SE, 180, 560⟩
      ⟨.NE, -26, 267⟩ ⟨.NE, 180, 569⟩ 498 iswEvsXc swEvsCc
      0 1026 (-120) 632 = true := by decide

private theorem isw_post_ok :
    checkTrace2UV stdInvSwitchMirrors ⟨.SE, 186, 568⟩ (sigSE_uv 1024 256)
      ⟨.NE, 186, 561⟩ (sigSE_uv 1024 512) 272 swEvsXPost swEvsCPost
      0 1026 (-120) 632 = true := by decide

private theorem isw_afull_ok :
    checkTrace1UV stdInvSwitchMirrors (sigSE_uv 0 0) (sigSE_uv 1024 256) 1012 iswEvsAFull
      0 1026 (-120) 632 = true := by decide

private theorem isw_cuf_ok :
    checkTrace1UV stdInvSwitchMirrors (sigSE_uv 0 512) (sigSE_uv 1024 512) 1012 swEvsCuf
      0 1026 (-120) 632 = true := by decide

theorem stdInvSwitch_spec (x c : Bool) :
    bbmRun T_tile (bbmUnion (mirrorsConfig stdInvSwitchMirrors)
        (bbmUnion (optSig (!c && x) (sigSE_uv 0 0))
          (bbmUnion (optSig (c && x) (sigSE_uv 0 256))
            (optSig c (sigSE_uv 0 512))))) =
      bbmUnion (mirrorsConfig stdInvSwitchMirrors)
        (bbmUnion (optSig x (sigSE_uv U_tile 256)) (optSig c (sigSE_uv U_tile 512))) ∧
    ∀ j < T_tile, InUVBox 0 1026 (-120) 632
      (bbmRun j (bbmUnion (mirrorsConfig stdInvSwitchMirrors)
        (bbmUnion (optSig (!c && x) (sigSE_uv 0 0))
          (bbmUnion (optSig (c && x) (sigSE_uv 0 256))
            (optSig c (sigSE_uv 0 512)))))) := by
  cases x <;> cases c
  · simp only [optSig_false, Bool.not_false, Bool.and_false, bbmUnion_empty_right]
    refine ⟨bbmRun_mirrors_fixed T_tile stdInvSwitchMirrors stdInvSwitchMirrors_valid,
      fun j _ => ?_⟩
    rw [bbmRun_mirrors_fixed j stdInvSwitchMirrors stdInvSwitchMirrors_valid]
    exact inUVBox_mirrors_of_all stdInvSwitchMirrors 0 1026 (-120) 632 isw_mirrors_uv_wide
  · simp only [optSig_false, optSig_true, Bool.not_true, Bool.and_false,
      bbmUnion_empty_left]
    exact checkTrace1UV_sound stdInvSwitchMirrors (sigSE_uv 0 512) (sigSE_uv 1024 512) 1012
      swEvsCuf 0 1026 (-120) 632 stdInvSwitchMirrors_valid (by decide) isw_cuf_ok
  · simp only [optSig_false, optSig_true, Bool.not_false, Bool.and_true,
      bbmUnion_empty_right]
    exact checkTrace1UV_sound stdInvSwitchMirrors (sigSE_uv 0 0) (sigSE_uv 1024 256) 1012
      iswEvsAFull 0 1026 (-120) 632 stdInvSwitchMirrors_valid (by decide) isw_afull_ok
  · simp only [optSig_false, optSig_true, Bool.not_true, Bool.false_and, Bool.true_and,
      bbmUnion_empty_left]
    have h1 := checkTrace2UV_sound stdInvSwitchMirrors (sigSE_uv 0 256) ⟨.SE, -32, 266⟩
      (sigSE_uv 0 512) ⟨.NE, -32, 275⟩ 226 swEvsXPre swEvsCPre 0 1026 (-120) 632
      stdInvSwitchMirrors_valid (by decide) (by decide) isw_pre_ok
    have h2 := collSENE_with_mirrors stdInvSwitchMirrors (-32) 266 0 1026 (-120) 632
      stdInvSwitchMirrors_valid (by decide) (by decide) isw_coll1_sep isw_mirrors_uv_wide
      (by decide)
    have h3 := checkTrace2UV_sound stdInvSwitchMirrors ⟨.SE, -26, 274⟩ ⟨.SE, 180, 560⟩
      ⟨.NE, -26, 267⟩ ⟨.NE, 180, 569⟩ 498 iswEvsXc swEvsCc 0 1026 (-120) 632
      stdInvSwitchMirrors_valid (by decide) (by decide) isw_mid_ok
    have h4 := collSENE_with_mirrors stdInvSwitchMirrors 180 560 0 1026 (-120) 632
      stdInvSwitchMirrors_valid (by decide) (by decide) isw_coll2_sep isw_mirrors_uv_wide
      (by decide)
    have h5 := checkTrace2UV_sound stdInvSwitchMirrors ⟨.SE, 186, 568⟩ (sigSE_uv 1024 256)
      ⟨.NE, 186, 561⟩ (sigSE_uv 1024 512) 272 swEvsXPost swEvsCPost 0 1026 (-120) 632
      stdInvSwitchMirrors_valid (by decide) (by decide) isw_post_ok
    have h12 := splice_even_uv (by decide) h1 h2
    have h13 := splice_even_uv (by decide) h12 h3
    have h14 := splice_even_uv (by decide) h13 h4
    have h15 := splice_even_uv (by decide) h14 h5
    exact h15

end Papers.arxiv_2112_11607
