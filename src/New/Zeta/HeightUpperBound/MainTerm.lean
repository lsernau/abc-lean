import Lib.LFunction.Artin.PrimeSums
import New.Zeta.FixedPrime.PairingPeriodic
import New.Zeta.HeightUpperBound.Parameters

/-!
# The main term of the height and the contribution of the prime `Q`

The upper bound for heights in the Castelnuovo–Severi inequality (`Main`) is reached in steps; this
file defines the form of bound that passes from step to step and the tool that lowers a bound, the
product formula at the auxiliary prime `Q`. `X` is the cone over the number field `L`, `ζ_a(V)` a
digit point on coordinates `κ`, and `info X Z = 𝓘(Z)` (Glossary in `Main`). From `Parameters`, where
`L` contains `√-1` and `Q` is unramified in `L`:
* `n` digits, `R = w n`, `cubeSide b = Q ^ (R + b n)`;
* the *roof* `μ / ϖ` on `n` digits, and the profile `roofBox 1`, one on `n` digits over the top
  period `(ϖ / Q, ϖ]`; the roof lives on a longer interval;
* the error term `ℓ = ϖ · #κ · n² log Q` for heights, and the small distance
  `e = √(#κ · n / Q ^ w)` (`errorUnit`).

`HeightLEMainTerm` says that `ζ_a(V)`, if of full norm, has height at most `R log Q ∑ ∫ a dμ + C ℓ`
up to the distance `C e` (`NearHeightLE`), and that `a ≤ C μ / ϖ`. The second clause leaves a mass
of at most `C #κ · n / Q` below `ϖ / Q`, and the top period sees the rest of `a`. Main result
(`HeightLEUpToError.of_add_heightMainTerm`): if `a` is at most `C` times the roof, `E` is uniform on
the cube of side `cubeSide 2`, a centered `q` is independent of `E` and `q ∔ ζ_a(E)` has height at
most `D + R log Q ∑ ∫ a dμ`, then `q` has height at most `D`, up to errors. Idea: add
`𝐮 = R ϖ 𝓘(E mod Q ^ (R + n))` to a small multiple, and project. By the product formula at `Q` the
bound falls by `log Q` times the excess of the local pairing with `𝐮` over the inner product with
`𝐮`. The inner product is small. A period records a residue only after reduction at `Q`; over `L`
the point of the top period completes `𝓘(E mod Q ^ (R + n))` to `𝓘(E)`
(`roofBox_one_coneAdd_info`), so the two are orthogonal, as norms show (smallest case at
`digitPoint`). The pairing is at least the inner product with the digit point of `R μ`
(`inner_linear_le_pair`), nearly `R ∑ ∫ a dμ`. `HeightLEMainTerm` passes to multiples and sums, and
from a cube to all shorter integer vectors (`heightLEMainTerm_of_cube`). `Cut` builds on this.
-/

open Function Set Discrete CatZeroCone NumberField ModP FiltrationCone
  ModP.DigitProfile LatticeBox MeasureTheory
open Real (log)
open SplittingHoms (intCoordinates)
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace HeightUpperBound.HeightBoundParameters

variable {L : Type} [Field L] [NumberField L] {X : FiltrationCone L} {κ κ' ι : Type}
    [Fintype κ] [Fintype κ']
  {S : HeightBoundParameters L} {b : ℕ} {C C' : ℝ≥0} {D D' : ℝ}

/-! ### Heights up to the error term -/

variable (S κ C) in
/-- The height of `x` is at most `D` *up to the errors* that the upper bound allows on the
coordinates `κ`: it is at most `D + C ℓ`, with `ℓ = ϖ · #κ · n² log Q`, up to the distance
`C · errorUnit` (`NearHeightLE`). The one constant `C` measures both errors. -/
abbrev HeightLEUpToError (x : X) (D : ℝ) : Prop :=
  NearHeightLE (C * S.errorUnit κ) x (D + C * S.heightErrorTerm κ)

/-- A point within `C'` error units (`errorUnit`) of `x` has the same bound, with the constant
`C + C'`. -/
theorem HeightLEUpToError.of_dist_le {x x' : X} (h : S.HeightLEUpToError κ C x D)
    (near : dist x x' ≤ C' * S.errorUnit κ) : S.HeightLEUpToError κ (C + C') x' D :=
  (NearHeightLE.of_dist_le h near).mono (by simp [add_mul]) (by grw [← le_self_add (a := C)])

/-! ### The main term -/

variable {a a' : κ → DigitProfile} {B B' : Set (κ → 𝓞 L)} {T : (κ → 𝓞 L) ≃ₗ[𝓞 L] κ → 𝓞 L}

variable (S) in
/-- The main term of the height of the digit point of `a` on integers of size about `Q ^ R`:
`R ϖ log Q` times the inner product with the roof `μ / ϖ`. It is linear in `a`, and it is `R log Q`
times the weight `∑ ∫ a dμ` if `a` lives where the roof does (`heightMainTerm_eq`). -/
def heightMainTerm : (κ → DigitProfile) →ₗ[ℝ≥0] ℝ where
  toFun a := log S.Q * (S.R * S.ϖ * profileInner a fun _ => S.roof)
  map_add' _ _ := by
    simp only [profileInner_comm _ fun _ => S.roof, mul_add,
      profileInner_add_right ⟨(S.lowerEnd_mem _).1, fun _ => S.isSupportedIn_roof⟩]
  map_smul' _ _ := by
    simp [profileInner_comm _ fun _ => S.roof, profileInner_smul_right, mul_left_comm,
      NNReal.smul_def]

/-- The definition of the main term. -/
theorem heightMainTerm_apply :
    S.heightMainTerm a = log S.Q * (S.R * S.ϖ * profileInner a fun _ => S.roof) := rfl

/-- If `a` lies below `C` times the roof, the main term is `R log Q` times the weight. -/
theorem heightMainTerm_eq (le : ∀ k, a k ≤ C • S.roof) :
    S.heightMainTerm a = S.R * log S.Q * ∑ k, lebesgueWeight (a k) := by
  simp only [heightMainTerm_apply, profileInner, ← Finset.sum_div,
    S.logInner_roof (S.isSupportedIn_of_le_roof (le _))]
  field [S.ϖ_pos.ne']

variable (X S C a B) in
/-- The profile `a` *has the main term* on a set `B` of vectors over `𝓞 L`: for all random vectors
`V` with values in `B` and full norm `‖ζ_a(V)‖² = ⟨a, a⟩`, the height of `ζ_a(V)` is at most
`R log Q ∑ ∫ a dμ`, in the sense of `HeightLEUpToError` with the constant `C`. This is the form of
the upper bound that passes from step to step. -/
structure HeightLEMainTerm : Prop where
  /-- The profile is at most `C μ / ϖ`, on `n` digits; so its mass below `ϖ / Q` is small
  (`profileInner_le`). -/
  le_support k : a k ≤ C • S.roof
  /-- The height is at most the main term plus `C ℓ`, up to the distance `C · errorUnit`. -/
  nearHeightLEOn : NearHeightLEOn X (C * S.errorUnit κ) B a
    (S.heightMainTerm a + C * S.heightErrorTerm κ)

/-- If `a` lies below `C` times the roof (the weight `μ / ϖ` on `n` digits), then its squared norm
`⟨a, a⟩` is at most `C² #κ · n`. -/
theorem profileInner_self_le (le : ∀ k, a k ≤ C • S.roof) :
    profileInner a a ≤ C ^ 2 * (Fintype.card κ * S.n) := by
  -- The roof lies below the indicator of its box, on which `a` has the mass `C #κ · n` at most.
  have compact : IsCompactlySupported a :=
    ⟨(S.lowerEnd_mem _).1, fun k => S.isSupportedIn_of_le_roof (le k)⟩
  have below (k) : a k ≤ C • S.roofBox := by grw [le, S.roof_le_roofBox]
  have mass : profileInner a (fun _ => S.roofBox) ≤ C * (Fintype.card κ * S.n) := by
    simpa [roofBox, lowerEnd, errorUnit_sq] using S.profileInner_window_le le 0
  calc profileInner a a
    _ ≤ profileInner a (C • fun _ : κ => S.roofBox) := profileInner_mono compact le_rfl below
    _ = C * profileInner a fun _ => S.roofBox := profileInner_smul_right ..
    _ ≤ _ := by grw [mass, sq, mul_assoc]

namespace HeightLEMainTerm

/-- The bound persists for a larger constant and a smaller set of vectors. -/
theorem mono (h : S.HeightLEMainTerm X C a B) (le : C ≤ C')
    (subset : B' ⊆ B := by rfl) : S.HeightLEMainTerm X C' a B' :=
  have nonneg := S.errorUnit_nonneg κ
  ⟨fun k => (h.le_support k).trans (smul_le_smul_of_nonneg_right le zero_le),
    h.nearHeightLEOn.mono (by gcongr) subset (by gcongr)⟩

/-- Coordinates may be renamed, and coordinates of weight zero may be added. Let `e` embed `κ'` in
`κ`, and let `a` extend `a'` by zero. If `a'` has the main term with the constant `C` on the vectors
with entries in the subring `R` and of house at most `q` (`houseBall`), then so does `a`. -/
theorem of_comp {a' : κ' → DigitProfile} {q R} (h : S.HeightLEMainTerm X C a' (houseBall q R))
    (e : κ' ↪ κ) (eq : ∀ k, a' k = a (e k)) (off : ∀ k ∉ range e, a k = 0) :
    S.HeightLEMainTerm X C a (houseBall q R) where
  le_support k := by
    obtain ⟨k, rfl⟩ | out := em (k ∈ range e)
    · simpa only [eq] using h.le_support k
    · simp [off k out]
  nearHeightLEOn := by
    have price_eq : S.heightMainTerm a' = S.heightMainTerm a :=
      congrArg (fun z => log S.Q * (_ * z)) <| Fintype.sum_of_injective e e.injective _ _
        (fun k out => by simp [off k out, logInner]) (by simp [eq])
    -- Both errors grow with the number of coordinates.
    refine (h.nearHeightLEOn.of_comp e eq off).mono ?_ le_rfl ?_
    · grw [errorUnit, errorUnit, Fintype.card_le_of_embedding e]
    · grw [price_eq, heightErrorTerm, heightErrorTerm, Fintype.card_le_of_embedding e]

/-- The profile zero has the main term, without errors. -/
theorem zero : S.HeightLEMainTerm X 0 0 B :=
  ⟨by simp, fun _ _ _ => by simpa [X.digitPoint_zero] using heightLE_zero⟩

/-- The height bound passes from `a` to the multiple `c a`, with the constant `c C`. -/
theorem smul (h : S.HeightLEMainTerm X C a B) (c : ℝ≥0) :
    S.HeightLEMainTerm X (c * C) (c • a) B := by
  obtain rfl | ne := eq_or_ne c 0
  · simpa using zero
  refine ⟨fun k => by grw [Pi.smul_apply, h.le_support, smul_smul], fun V mem detached => ?_⟩
  -- The digit point and the main term are both homogeneous in the profile.
  have full : HasFullNorm X a V := detached.of_le_smul (c := c⁻¹) (by simp [ne])
  simpa only [X.digitPoint_smul, map_smul, NNReal.smul_def, smul_eq_mul, NNReal.coe_mul, mul_add,
    mul_assoc] using (h.nearHeightLEOn V mem full).smul c

/-- If the height bound holds for `a` and for `a'` on `B`, then it holds for `a + a'`, and the
constants in the errors add. -/
theorem add (h : S.HeightLEMainTerm X C a B) (h' : S.HeightLEMainTerm X C' a' B) :
    S.HeightLEMainTerm X (C + C') (a + a') B where
  le_support k := by grw [Pi.add_apply, h.le_support, h'.le_support, add_smul]
  nearHeightLEOn V mem full := by
    -- The digit point and the main term are both additive in the profile.
    rw [full.digitPoint_add, map_add, NNReal.coe_add, add_mul, add_mul, add_add_add_comm]
    exact (h.nearHeightLEOn V mem (full.of_le (by simp))).coneAdd
      (h'.nearHeightLEOn V mem (full.of_le (by simp)))

/-- If the height bound `R log Q ∑ ∫ a i dμ` holds for each profile `a i` on `B`, with the constant
`C i` in the errors, then it holds for `∑ a i` with the constant `∑ C i`. -/
theorem sum {I : Finset ι} {a : ι → κ → DigitProfile} {C : ι → ℝ≥0}
    (h : ∀ i ∈ I, S.HeightLEMainTerm X (C i) (a i) B) :
    S.HeightLEMainTerm X (∑ i ∈ I, C i) (∑ i ∈ I, a i) B := by
  induction I using Finset.cons_induction with
  | empty => exact zero
  | cons i I hi ih =>
    rw [Finset.forall_mem_cons] at h
    simpa only [Finset.sum_cons] using h.1.add (ih h.2)

end HeightLEMainTerm

/-! ### The product formula at `Q` -/

section Refund

variable {E : SampleSpace → S.Cube κ 2} (hE : Uniform E)
include hE

-- For a uniform point `E` of the cube of side `Q ^ (R + 2 n)`: its digit points, and the point
-- `𝓘(E mod Q ^ (R + n))`.
local notation "ζ" γ:max => (digitPoint (fun _ => γ) (cubePoint S κ 2 ∘ E) : X)
local notation "𝐟" => info X (cubeMod (cubeSide S 1) ∘ leastResidue ∘ E)

/-- For `E` uniform on the cube of side `Q ^ (R + 2 n)`, let `ζ_a(E)` be the digit point of the top
box `a` (weight one on `n` digits and `μ ∈ (ϖ / Q, ϖ]`). Its sum in the cone with
`𝐟 = 𝓘(E mod Q ^ (R + n))` is `𝓘(E)`: the digit point supplies the top `n` digits in base `Q`. -/
theorem roofBox_one_coneAdd_info : ζ (S.roofBox 1) ∔ 𝐟 = info X E := by
  -- The class `E` has two digits, `D = E mod Q ^ (R + n)` and `T`. In the sum with `𝓘(D)` the least
  -- residue may be replaced by the representative `V` of `T`, whose digit point is `𝓘(T)`.
  let ω := Pi.basisFun ℤ κ
  obtain ⟨high, bijective, digits⟩ :=
    exists_bijective_boxRep_eq ω (show S.cubeSide 2 = S.cubeSide 1 * S.Q ^ (1 * S.n) by ring)
  let D := cubeMod (S.cubeSide 1) ∘ leastResidue ∘ E
  let T := high ∘ E
  let V := boxRep ω ∘ T
  let z (W) := X.digitPoint (fun _ => S.roofBox 1) (intCoordinates L κ ∘ W)
  have joint : Uniform (pair D T) := hE.comp (.of_bijective bijective)
  have division : leastResidue ∘ E = boxRep ω ∘ D + S.cubeSide 1 • V :=
    funext fun _ => (digits _).symm
  have fills := S.isPeriodSum_roofBox 1
  have hV : UniformMod _ V D := uniformMod_boxRep ω joint.snd joint.independent.symm
  have apart : Independent V D := joint.independent.symm.comp_left _
  calc z (leastResidue ∘ E) ∔ info X D
    _ = z V ∔ info X D := division ▸ SplittingHoms.digitPoint_add_smul_coneAdd_info
        (fills.hasFullNorm_hom hV) apart (.comp_left .rfl _) (by positivity)
        fun _ => fills.le_one
    _ = info X (pair D T) := by
        rw [show z V = info X T from fills.digitPoint_eq_info joint.snd,
          info_pair joint.independent, coneAdd_comm]
    _ = info X E := info_comp_of_injective bijective.injective

-- The point `𝐮 = R ϖ 𝐟`, and the digit point `𝐯` for the weight `R μ` on the top period.
local notation "𝐬" => (R S * ϖ S : ℝ≥0)
local notation "𝐮" => (𝐬 • 𝐟)
local notation "𝐯" => (ζ (((R S : ℝ≥0) • Profile.ramp (ϖ S)) • roofBox S 1))

/-- **The gain at `Q` nearly reaches the main term.** Let `a` lie below `C` times the weight `μ / ϖ`
(`roof`), and let `y = ζ_a(T E)` for an invertible linear map `T`. The product formula at `Q` gains
`log Q (⟪y, 𝐯⟫ - ⟪y, 𝐮⟫)`, where `𝐯` is the digit point for the weight `R μ` on `(ϖ / Q, ϖ]` and
`𝐮 = R ϖ 𝓘(E mod Q ^ (R + n))`. This is at least the main term of `a` less `2 C ℓ`. -/
theorem heightMainTerm_le_gain (le : ∀ k, a k ≤ C • S.roof) :
    letI y := X.digitPoint a (T ∘ S.cubePoint κ 2 ∘ E)
    S.heightMainTerm a ≤ log S.Q * (⟪y, 𝐯⟫ - ⟪y, 𝐮⟫) + 2 * C * S.heightErrorTerm κ := by
  -- Inner products of `y` with digit points are inner products `A` of profiles, as `T E` has full
  -- norm and `T` keeps the digit point of a profile that is equal on all coordinates.
  have full : X.HasFullNorm (fun _ => S.roofBox) (T ∘ S.cubePoint κ 2 ∘ E) :=
    ((S.hasIsometricDigits_cubePoint κ 2 X).linearEquiv_comp T).hasFullNorm hE
  have inside (k) := S.isSupportedIn_of_le_roof (le k)
  set y := X.digitPoint a (T ∘ S.cubePoint κ 2 ∘ E)
  let A (γ : DigitProfile) := profileInner a fun _ => γ
  have seen {γ} (hγ : IsSupportedIn γ S.roofBox) : ⟪y, ζ γ⟫ = A γ := by
    have same : digitPoint (fun _ => γ) (T ∘ S.cubePoint κ 2 ∘ E) = ζ γ :=
      X.digitPoint_linearMap (hE.dependsOnFinite.comp _) T.isUnit_det'.ne_zero fun _ _ _ => le_rfl
    rw [← same, (full.of_isSupportedIn fun k => (inside k).add hγ).inner_digitPoint]
  have total : ⟪y, info X E⟫ = profileMass a :=
    (full.of_isSupportedIn inside).inner_digitPoint_info hE (.comp_left .rfl (T ∘ _))
  -- The part of `a` below the top box `χ` has the mass `C m` at most. As `ζ χ ∔ 𝐟 = 𝓘(E)`,
  -- this part is all that `𝐟` sees of `y`.
  let χ := S.roofBox 1
  let m := S.errorUnit κ 1 ^ 2
  have lower_le : S.lowerEnd S.w ≤ S.lowerEnd 1 := by
    unfold lowerEnd
    gcongr <;> linarith [S.le_Q, S.three_le_w]
  have hχ : χ.IsSupportedIn S.roofBox := (isSupportedIn_window ..).mono le_rfl lower_le le_rfl
  have charge : ⟪y, 𝐟⟫ ≤ C * m := by
    have mass : profileMass a ≤ A χ + C * m :=
      S.profileInner_le le (v' := χ) le_rfl (by simp +contextual [χ, window_apply])
    have parts : A χ + ⟪y, 𝐟⟫ ≤ profileMass a := by
      grw [← seen hχ, inner_add_inner_le, roofBox_one_coneAdd_info hE, total]
    linarith
  -- The main term is `𝐬 log Q` times `A roof`, and the weight `v = μ / ϖ` on `χ` misses the same
  -- part of `a`.
  let v := (S.ϖ⁻¹ • Profile.ramp S.ϖ) • χ
  have main : A S.roof ≤ A v + C * m :=
    S.profileInner_le le S.roof_le_one fun i lt μ mem => by
      -- On the top box `v = μ / ϖ`, of which the roof is a restriction.
      simpa [v, χ, window_apply, slope, lt, mem, -mem_Ioc] using!
        indicator_le_self _ (S.ϖ⁻¹ • Profile.ramp S.ϖ) μ
  have on_v : ⟪y, 𝐯⟫ = 𝐬 * A v := by
    -- The weight `R μ` of `𝐯` lives on `χ` and is `R ϖ` times `v`.
    rw [seen fun _ _ ne => hχ (right_ne_zero_of_mul ne), ← profileInner_smul_right]
    simp [A, v, χ, Pi.smul_def, ← smul_assoc, S.ϖ_pos.ne']
  -- The two losses cost `2 C 𝐬 m log Q ≤ 2 C ℓ`.
  calc log S.Q * (S.R * S.ϖ * A S.roof)
    _ ≤ log S.Q * (S.R * S.ϖ * (A v - ⟪y, 𝐟⟫ + 2 * C * m)) := by
        gcongr
        linarith [main, charge]
    _ = log S.Q * (⟪y, 𝐯⟫ - ⟪y, 𝐮⟫) + 2 * C * (log S.Q * (S.R * S.ϖ * m)) := by
        rw [on_v, CatZeroCone.inner_smul_right]
        push_cast
        ring
    _ ≤ _ := by grw [S.log_mul_le_heightErrorTerm κ one_pos]

/-- Let `E` be uniform on the cube of side `Q ^ (R + 2 n)`, and let `w` be a centered point
(`IsCentered`: like mean zero) that depends on finitely many coordinates of the sample space. At a
prime `𝔭` above `Q` the local pairing of `w` with `𝐮 = R ϖ 𝓘(E mod Q ^ (R + n))` (the term at `𝔭`
of the product formula, `pairing`) is at least the inner product of `w` with `𝐯`, the digit point
of `E` for the weight `R μ` on `n` digits and `μ ∈ (ϖ / Q, ϖ]`. -/
theorem inner_linear_le_pair {w : X} [IsCentered w] (hw : IsFinitelySupported w) {𝔭}
    (h𝔭 : 𝔭 ∈ primesAbove L {(S.Q : ℕ)}) : ⟪w, 𝐯⟫ ≤ 𝔭.pairing.pair w 𝐮 := by
  -- Apply `inner_digitPoint_le_pairing_info`: as `R μ ≤ (R + n - j) μ` on the digits `j < n`, the
  -- pairing of `𝐯` at `Q` depends only on `E mod Q ^ (R + n)`, and on the least residue the
  -- constant weight `R ϖ` gives `𝐮`.
  -- Let `W` be the least residue of `E`; it is uniform modulo `p ^ (R + n)`, where `p = Q`.
  have above : 𝔭.p = S.Q := Finset.mem_singleton.1 (mem_primesAbove.1 h𝔭)
  let W := leastResidue ∘ E
  have hW : UniformMod (𝔭.p ^ (S.R + S.n)) W :=
    uniformMod_leastResidue (above ▸ pow_dvd_pow _ (by omega)) hE
  -- The bound for `W` in the standard coordinates, on the window `(l, p l]` with `l = ϖ / Q`.
  let l := S.lowerEnd 1
  have bound : ⟪w, X.digitPoint (((S.R : ℝ≥0) • Profile.ramp S.ϖ) •
      fun _ => window S.n l (𝔭.p * l)) (intCoordinates L κ ∘ W)⟫ ≤
      𝔭.pairing.pair w (𝐬 • info X (cubeMod (𝔭.p ^ (S.R + S.n)) ∘ W)) :=
    (isFrobenius_intCoordinates _).inner_digitPoint_le_pairing_info (S.lowerEnd_mem 1).1 hW
      le_rfl hw
  -- This is the claim, as `p l = ϖ`.
  rw [above, ← pow_one (S.Q : ℝ), S.pow_mul_lowerEnd] at bound
  rwa [cubeSide, one_mul]

/-- **Removing a digit point lowers the height bound by its main term.** Let `a` lie below `C` times
the weight `μ / ϖ` (`roof`), so that its main term is `R log Q ∑ ∫ a dμ`. Let `E` be uniform on
the cube of side `Q ^ (R + 2 n)`, let `T` be an invertible linear map, and let a centered point `q`
depend only on a variable independent of `E`. If `q ∔ ζ_a(T E)` has height at most `D` plus the main
term of `a`, then `q` has height at most `D`; the constant of the errors (`HeightLEUpToError`) grows
from `C` to `5 C`. -/
theorem HeightLEUpToError.of_add_heightMainTerm (le : ∀ k, a k ≤ C • S.roof) {q : X} [IsCentered q]
    {Z : SampleSpace → ι} (indep : Independent Z E) (hq : DependsOnVar q Z)
    (h : S.HeightLEUpToError κ C (q ∔ digitPoint a (T ∘ S.cubePoint κ 2 ∘ E))
      (D + S.heightMainTerm a)) :
    S.HeightLEUpToError κ (5 * C) q D := by
  -- Let `y` be the digit point and `w` the sum. Adding `𝐮` to a multiple of `w` costs no height,
  -- and the projection to `Z` returns the same multiple of `q`.
  set y := X.digitPoint a (T ∘ S.cubePoint κ 2 ∘ E)
  let w := q ∔ y
  have hy : DependsOnVar y E := dependsOnVar_digitPoint_comp (f := T ∘ _)
  have hf : DependsOnVar 𝐟 E := dependsOnVar_info.mono fun _ _ same => by simp [same]
  have hu : DependsOnVar 𝐮 E := hf.nnreal_smul 𝐬
  have free : HeightLE 𝐮 0 := by simpa using (heightLE_info_zero _).smul 𝐬
  have projected (s : ℝ≥0) : condProj Z (s • w ∔ 𝐮) = s • q := by
    -- The points `s y` and `𝐮` depend on `E` only, which is independent of `Z`.
    have hq' := hq.nnreal_smul s
    have hy' := hy.nnreal_smul s
    calc condProj Z (s • w ∔ 𝐮)
      _ = condProj Z ((s • y ∔ 𝐮) ∔ s • q) := by
          rw [smul_coneAdd, indep.coneAdd_assoc hq' hy' hu, coneAdd_comm]
      _ = s • q := indep.symm.condProj_coneAdd_eq_right (hy'.coneAdd hu) hq'
  have finite : IsFinitelySupported w :=
    have on_pair : DependsOnVar w (pair Z E) := (hq.pair_left E).coneAdd (hy.pair_right Z)
    on_pair.isFinitelySupported (indep.left.prodMk hE.dependsOnFinite)
  -- Apply the product formula at the primes above `Q`, which have the total weight `log Q`. The
  -- bound of `h` falls by the gain `G` and rises by a cost for the distance `C e`.
  let e := S.errorUnit κ
  let ℓ := S.heightErrorTerm κ
  let G := log S.Q * (⟪w, 𝐯⟫ - ⟪w, 𝐮⟫)
  have lowered : NearHeightLE (C * e) q
      (D + S.heightMainTerm a + C * ℓ + 2 * (log S.Q * ‖𝐮‖ * (C * e)) - G) :=
    h.sub_gain_of_condProj free (sum_normalizedLogNorm_eq_log S.prime S.not_dvd)
      (fun _ => inner_linear_le_pair hE finite) projected
  -- This is the gain of `y`, as `q` adds nothing to inner products with points on `E`.
  have gain : S.heightMainTerm a ≤ G + 2 * C * ℓ := by
    unfold G
    rw [indep.inner_coneAdd_left hq hy dependsOnVar_digitPoint_comp,
      indep.inner_coneAdd_left hq hy hu]
    exact heightMainTerm_le_gain hE le
  -- The point `𝐟` is `𝓘` of a uniform class modulo `Q ^ (R + n)`, so the distance costs `2 C ℓ`.
  have residue : Uniform (cubeMod (S.cubeSide 1) ∘ leastResidue ∘ E) :=
    (uniformMod_leastResidue (pow_dvd_pow _ (by omega)) hE).uniform
  have norm_le : ‖𝐟‖ * e ≤ S.errorUnit κ 1 ^ 2 :=
    S.norm_info_mul_errorUnit_le κ X (by omega) S.three_le_w residue
  have distance := calc log S.Q * ‖𝐮‖ * e
    _ = log S.Q * (S.R * S.ϖ * (‖𝐟‖ * e)) := by
        simp [CatZeroCone.norm_smul, mul_assoc]
    _ ≤ log S.Q * (S.R * S.ϖ * S.errorUnit κ 1 ^ 2) := by gcongr
    _ ≤ ℓ := S.log_mul_le_heightErrorTerm κ one_pos
  refine lowered.mono (by push_cast; nlinarith [C.coe_nonneg, S.errorUnit_nonneg κ]) ?_
  calc D + S.heightMainTerm a + C * ℓ + 2 * (log S.Q * ‖𝐮‖ * (C * e)) - G
    _ = D + (S.heightMainTerm a - G) + C * ℓ + 2 * C * (log S.Q * ‖𝐮‖ * e) := by ring
    _ ≤ D + 2 * C * ℓ + C * ℓ + 2 * C * ℓ := by grw [distance, sub_le_iff_le_add'.2 gain]
    _ = D + (5 * C : ℝ≥0) * ℓ := by
        push_cast
        ring

end Refund

variable [DecidableEq κ]

/-- **From a cube to all shorter integer vectors.** Let `a` be at most `C' μ / ϖ` (`roof`), and `T`
an invertible linear map. Suppose that `ζ_a(T E)` has height at most `R log Q ∑ ∫ a dμ` for every
uniform point `E` of the cube of side `Q ^ (R + b n)`, with the constant `C` in the errors. Then
the same bound holds for `ζ_a(T V)` whenever this has full norm and `V` is an integer vector with
entries at most this side, with the constant `C + C'`. -/
theorem heightLEMainTerm_of_cube (le : ∀ k, a k ≤ C' • S.roof)
    (h : ∀ ⦃E⦄, Uniform E →
      S.HeightLEUpToError κ C (digitFamily X a (T ∘ S.cubePoint κ b) E) (S.heightMainTerm a)) :
    S.HeightLEMainTerm X (C + C') a (T '' houseBall (S.cubeSide b) ⊥) := by
  -- Write the vectors as `ν D = T (τ D)` with `D` uniform and `τ` short, and add an independent
  -- point `E` of the cube.
  refine ⟨fun k => (le k).trans (by simp [add_smul]), fun V mem detached => ?_⟩
  obtain ⟨I, ν, rfl⟩ := detached.dependsOnFinite.exists_eq_comp_pattern
  have hD := uniform_pattern I
  have values : ∀ d, ∃ t : κ → ℤ, T (t ·) = ν d ∧ ∀ k, |(t k : ℝ)| ≤ S.cubeSide b := by
    refine hD.surjective.forall.2 fun o => ?_
    obtain ⟨W, ball, eq⟩ := mem o
    choose t cast using fun k => Subring.mem_bot.1 (ball k).2
    obtain rfl := funext cast
    exact ⟨t, eq, fun k => by simpa using (ball k).1⟩
  choose τ eq short using values
  obtain ⟨E, joint⟩ := hD.exists_uniform_pair (S.Cube κ b)
  replace le : a ≤ C' • 1 := fun k => (le k).trans (by grw [S.roof_le_one]; rfl)
  -- Let `y` be the digit point of `T (E + τ D)`. The sum `E + τ D` differs by a carry from its
  -- class `E + c D`, a uniform point of the cube, and `2 carryBound κ ≤ e`.
  let φ := T ∘ S.cubePoint κ b
  let c := cubeMod (S.cubeSide b) ∘ τ
  let y : X := digitPoint a (φ ∘ E + ν ∘ pattern I)
  have over_ℤ : HasSmallCarry (carryBound κ) leastResidue c τ := by
    simpa using hasSmallCarry_leastResidue_of_abs_le le_rfl (by simpa using! short)
  have carries : HasSmallCarry (carryBound κ) φ c ν :=
    funext eq ▸ (over_ℤ.comp (intCoordinates L κ).hom).comp T
  have small : 2 * carryBound κ ≤ S.errorUnit κ :=
    (S.carryBound_le κ).trans (S.errorUnit_anti κ (by omega))
  have near := calc dist (digitFamily X a φ (E + c ∘ pattern I)) y
    _ ≤ 2 * C' * carryBound κ := carries.dist_digitFamily_le le joint
    _ ≤ C' * S.errorUnit κ := by grw [← small, mul_comm 2 _, mul_assoc]
  have moved : S.HeightLEUpToError κ (C + C') y (S.heightMainTerm a) :=
    .of_dist_le (h (joint.shear _).fst) near
  -- Adding `C' 𝓘(E)` and projecting to `D` removes the point of the cube.
  have forget : condProj (pattern I) (y ∔ C' • info X E) = digitPoint a (ν ∘ pattern I) :=
    detached.condProj_digitPoint_add_coneAdd_info joint.independent (.comp_left .rfl _)
      (.comp_left .rfl _) le
  simpa only [forget] using! (moved.coneAdd_smul (heightLE_info_zero E) C').condProj (pattern I)

end HeightUpperBound.HeightBoundParameters

