import Lib.Hermitian.Siegel.Model
import Lib.Hermitian.Siegel.Pointed

/-!
# The theta-null tower

This file describes how automorphisms of `ℂ` act on the moduli of principally polarised abelian
varieties with level structure. Fix a *large* level `M`, a multiple of `largeThetaLevel g` with
`g = |ι|`, so that the theta constants of level `M` (the *theta nulls*) embed a quotient of Siegel
space in projective space (`Siegel.model`). A *marking* of an automorphism `σ` from `τ` to `τ'` is a
symplectic similitude over `ℤ̂` along which `σ` carries the values at the torsion points of one
theta function of `τ`, nonzero at `0`, to those of a theta function of `τ'`. If it is `1` modulo
`2`, then `σ` carries the values of `θ` for `τ` to those for `τ'`, up to a common factor.

The markings that are `1` modulo `2 M` and join points whose theta nulls `σ` matches make the model
a *tower* (`Siegel.tower`): a model with an action of `Aut (ℂ / ℚ(ζ))` on its points and their level
structures, for `ζ = exp (π i / M²)`. The main point is that for each `N` there are a model `Q`
whose group is `1` modulo `N`, and holomorphic functions `f` such that `σ` carries every `f x` to a
multiple of the coordinates in `Q` of a conjugate of `x`, with markings whose actions on `𝔰𝔭` all
agree modulo `N` (`exists_model_isTowerMarking`). The proof takes the theta nulls of level `M² N`
for `Q` and uses `exists_isMarking_reduce_eq`: every `τ` has a marking congruent to `diag(1, k)`
modulo a given integer, where `k` is the cyclotomic character of `σ`. The tower is used for Galois
actions on abelian varieties and in `New.Shimura.CanonicalTower.Theta`.

Reference: Milne, Introduction to Shimura varieties, 2017, Theorem 6.11 and Proposition 14.12;
Igusa, Theta Functions, 1972; Shimura, Theta functions with complex multiplication, 1976.
-/

open Matrix ProfiniteInt HermitianDatum SiegelSpace

noncomputable section

namespace Siegel

variable {ι : Type} [Fintype ι] [DecidableEq ι] {M : ℕ} [NeZero M]

/-- Conjugation by a marking `v` is an automorphism of `𝔰𝔭 ⊗ ℤ̂`. It is `1` modulo every `N` for
which `v` is `1` modulo `N`. -/
theorem exists_eq_conjMatrix_of_isMarking {σ : ℂ ≃+* ℂ} {τ τ' : SiegelSpace ι} {v}
    (marking : IsMarking σ τ τ' v) :
    ∃ u : GL _ ProfiniteInt, u.1 = conjMatrix v ∧ ∀ (N) [NeZero N], v.map (reduce N) = 1 →
      u.map FiniteAdele.ofProfinite ∈ (datum ι).adelicCongruenceSubgroup N :=
  ⟨(isUnit_conjMatrix marking.isUnit marking.similitude).unit, rfl, fun _ _ level =>
    ⟨(isEndomorphism_conjMatrix marking.isUnit marking.similitude).map _,
      FiniteAdele.map_ofProfinite_mem_congruenceSubgroup_iff.2
        (conjMatrix_map_eq_one marking.isUnit level)⟩⟩

variable (large : largeThetaLevel (Fintype.card ι) ∣ M)

/-- The automorphism `σ` carries `y` to `y'` in the embedding by the theta nulls of level `M`, the
matrix `v` over `ℤ̂` is its action on the torsion points, and `u` is the induced action on
`𝔰𝔭 ⊗ 𝔸_f`. The markings `u` of `Siegel.tower` are those for which some `v` exists. -/
structure IsTowerMarking (σ : ℂ ≃+* ℂ) (y y' : Fin (spDim ι) → ℝ)
    (v : Matrix (ι ⊕ ι) (ι ⊕ ι) ProfiniteInt) (u : GL (Fin (spDim ι)) FiniteAdele) : Prop where
  /-- `σ` fixes `ζ = exp (π i / M²)`. -/
  map_thetaRootOfUnity : σ (thetaRootOfUnity M) = thetaRootOfUnity M
  /-- `σ` carries the image of `y` in projective space to that of `y'`. -/
  isConjugate : (model large).toQuasiProjectiveModel.IsConjugate σ y y'
  /-- `v` is a symplectic similitude along which `σ` carries the torsion points of the abelian
  variety of `y` to those of `y'`. -/
  isMarking : IsMarking σ (periodMatrix y) (periodMatrix y') v
  /-- `v ≡ 1` modulo `2 M`. -/
  level : v.map (reduce (2 * M)) = 1
  /-- `u` is conjugation by `v` on `𝔰𝔭`. -/
  eq_conjMatrix : u.val = (conjMatrix v).map FiniteAdele.ofProfinite

/-- **Conjugates of the congruence covers of Siegel space.** Let `σ` fix `ζ = exp (π i / M²)` and
let `N ≥ 1`. There are a model `Q` whose group fixes the theta nulls of level `M` and is `1` modulo
`N`, holomorphic functions `f` and an element `a` of level `2 M` such that `σ` carries every point
`x` to some `x'` with a marking `u ≡ a` modulo `N`, and `σ (f x)` is proportional to `Q.θ x'`. -/
theorem exists_model_isTowerMarking {σ : ℂ ≃+* ℂ}
    (fixes : σ (thetaRootOfUnity M) = thetaRootOfUnity M) (N : ℕ) [NeZero N] :
    ∃ (Q : (datum ι).Model) (f : _ → Q.κ → ℂ) (a : (datum ι).adelicCongruenceSubgroup (2 * M)),
      Q.Γ ≤ (model large).Γ ⊓ (datum ι).congruenceSubgroup N ∧
      (∀ i, (datum ι).IsHolomorphic (f · i)) ∧
      ∀ x ∈ (datum ι).domain, ∃ x' u, (∃ v, IsTowerMarking large σ x x' v u.1) ∧
        (u / a).1 ∈ FiniteAdele.congruenceSubgroup _ N ∧ Proportional (σ ∘ f x) (Q.θ x') := by
  -- Take the theta nulls of level `L = M² N`. Their stabiliser lies in `Γ(2 L) ≤ Γ(2 M²)`, which
  -- fixes the theta nulls of level `M`.
  let L := M ^ 2 * N
  have deep : largeThetaLevel (Fintype.card ι) ∣ L := large.trans ⟨M * N, by ring⟩
  have fixes_nulls : thetaNullStabilizer ι L ≤ thetaNullStabilizer ι M := fun γ ⟨congr, _⟩ =>
    congruenceSubgroup_le_thetaNullStabilizer
      (MonoidHom.congruenceSubgroup_anti (show 2 * M ^ 2 ∣ 2 * L from ⟨N, by ring⟩) congr)
  have group_le : (model deep).Γ ≤ (model large).Γ ⊓ (datum ι).congruenceSubgroup N :=
    le_inf (Subgroup.map_mono fixes_nulls)
      (map_thetaNullStabilizer_le_congruenceSubgroup (show N ∣ 2 * L from ⟨2 * M ^ 2, by ring⟩))
  -- Every point `x` has a marking `v x ≡ diag(1, k)` modulo `2 L²`, where the cyclotomic
  -- character `k` of `σ` is `1` modulo `2 M²`.
  choose τ' v marking congr using fun x =>
    exists_isMarking_reduce_eq σ (periodMatrix (ι := ι) x) (2 * L ^ 2)
  have k_eq : reduce (2 * M ^ 2) (cyclotomic σ) = 1 :=
    (reduce_cyclotomic_eq_one_iff isPrimitiveRoot_thetaRootOfUnity).2 fixes
  have trivial (x) : (v x).map (reduce (2 * M ^ 2)) = 1 := by
    have dvd : 2 * M ^ 2 ∣ 2 * L ^ 2 := ⟨(M * N) ^ 2, by ring⟩
    simp [map_reduce_eq_of_dvd dvd (congr x), fromBlocks_map, map_smul', k_eq]
  have level (x) : (v x).map (reduce (2 * M)) = 1 :=
    map_reduce_eq_one_of_dvd ⟨M, by ring⟩ (trivial x)
  -- Conjugation by `v x` on `𝔰𝔭` is an invertible matrix `u x`, whose adelic image has level `2 M`.
  choose u induces mem using fun x => exists_eq_conjMatrix_of_isMarking (marking x)
  let U (x) : (datum ι).adelicCongruenceSubgroup (2 * M) := ⟨_, mem x (2 * M) (level x)⟩
  -- So all markings are congruent to the marking `v x₀` of the base point, and they carry the
  -- value of `θ` at `(v x₀)⁻¹ c / L` to the theta null at `c`.
  let x₀ := (datum ι).base
  replace congr (x) : (v x).map (reduce (2 * L ^ 2)) = (v x₀).map (reduce (2 * L ^ 2)) :=
    (congr x).trans (congr x₀).symm
  choose l image using fun c : ThetaChar ι L =>
    exists_mulVecModEq_of_isUnit (marking x₀).isUnit (2 * L ^ 2) fun s => (c s).val
  let f (x) (c) := (periodMatrix x).theta (l c · / L) 0
  refine ⟨model deep, f, U x₀, group_le, fun c => (theta_periodMatrix_mem_growthLE _).1,
    fun x hx => ?_⟩
  have nulls : Proportional (σ ∘ (model large).θ x) ((model large).θ (periodPoint (τ' x))) := by
    simpa [model] using ((marking x).proportional_thetaNull (trivial x)).symm
  have deep_nulls : Proportional (σ ∘ f x) ((model deep).θ (periodPoint (τ' x))) := by
    obtain ⟨κ, κ_ne, law⟩ := (marking x).exists_isConjugateFunction_theta_of_reduce_eq_one
      (map_reduce_eq_one_of_dvd (dvd_mul_right ..) (level x))
    have value (c) : σ (f x c) = κ * (τ' x).thetaNull L c :=
      have carries : MulVecModEq (2 * L ^ 2) (v x) (l c) fun s => (c s).val := by
        rw [MulVecModEq, congr x, image c]
      law L carries
    exact .symm ⟨κ, κ_ne, funext fun c => by simp [model, value]⟩
  have close : (u x).map (reduce N) = (u x₀).map (reduce N) := Units.ext <| by
    have dvd : N ∣ 2 * L ^ 2 := ⟨2 * M ^ 2 * L, by ring⟩
    simp [induces, conjMatrix_map (marking _).isUnit, map_reduce_eq_of_dvd dvd (congr x)]
  refine ⟨periodPoint (τ' x), U x, ⟨v x, ?_⟩, ?_, deep_nulls⟩
  · exact
      { map_thetaRootOfUnity := fixes
        isConjugate := ⟨hx, periodPoint_mem_domain _, nulls⟩
        isMarking := by simpa using marking x
        level := level x
        eq_conjMatrix := congr($(induces x).map FiniteAdele.ofProfinite) }
  · rw [Subgroup.coe_div, ← map_div, FiniteAdele.map_ofProfinite_mem_congruenceSubgroup_iff]
    exact congrArg Units.val ((map_div (GeneralLinearGroup.map (reduce N)) ..).trans
      (div_eq_one.2 close))

/-- **The theta-null tower of Siegel space**: the projective embedding of a quotient of Siegel space
by the theta nulls of a large level `M`, with the action of `Aut (ℂ / ℚ(ζ))`, `ζ = exp (π i / M²)`,
on all its congruence covers. The boundary is cut out by products of theta nulls that are cusp
forms (`cuspSupports`). A marking is conjugation on `𝔰𝔭` by the matrix `v ≡ 1 mod 2 M` over `ℤ̂`
by which `σ` acts on torsion points, for points `y`, `y'` whose theta nulls `σ` matches
(`IsTowerMarking`). -/
def tower : (datum ι).CongruenceTower where
  baseModel := model large
  boundary := cuspSupports ι M
  M := ⟨2 * M, NeZero.pos _⟩
  ζ := thetaRootOfUnity M
  Marking σ y y' u := ∃ v, IsTowerMarking large σ y y' v u
  isBoundary := isBoundary_cuspSupports large
  isFaithful := isFaithful_datum
  four_dvd := (four_dvd_of_largeThetaLevel_dvd large).mul_left 2
  le_congruenceSubgroup_M := map_thetaNullStabilizer_le_congruenceSubgroup dvd_rfl
  isIntegral_ζ := (isPrimitiveRoot_thetaRootOfUnity (M := M)).isIntegral (NeZero.pos _)
  mem_of_marking := fun ⟨_, h⟩ => ⟨h.isConjugate.left_mem, h.isConjugate.right_mem⟩
  map_ζ_of_marking := fun ⟨_, h⟩ => h.map_thetaRootOfUnity
  proportional_of_marking := fun ⟨_, h⟩ => h.isConjugate.comp_coords
  marking_refl := by
    -- The matrix on torsion points is `γ` itself.
    rintro y hy _ ⟨γ, hγ, rfl⟩ u eq
    obtain ⟨τ, rfl⟩ := range_periodPoint.ge hy
    have cast := conjMatrix_map (SymplecticGroup.isUnit γ) (Int.castRingHom ProfiniteInt)
    rw [symplecticAut_smul_periodPoint]
    exact ⟨γ.1.map (↑),
      { map_thetaRootOfUnity := rfl
        isConjugate := ⟨hy, periodPoint_mem_domain _,
          by simpa [model] using τ.proportional_thetaNull_smul hγ⟩
        isMarking := by simpa using τ.isMarking_one_smul γ
        level := map_reduce_thetaNullStabilizer hγ
        eq_conjMatrix := by
          simpa [eq, coe_symplecticAut, Function.comp_def] using
            congr(($cast).map FiniteAdele.ofProfinite) }⟩
  eq_one_of_marking := by
    rintro y _ ⟨v, h⟩
    have one : v = 1 :=
      h.isMarking.eq_of_reduce_eq (periodMatrix y).isMarking_one
        (three_le_two_mul_of_largeThetaLevel_dvd large) (by simpa using h.level)
    exact Subtype.ext (Units.ext (by simp [h.eq_conjMatrix, one]))
  marking_trans := fun ⟨v, h⟩ ⟨v', h'⟩ => ⟨v' * v,
    { map_thetaRootOfUnity := by simp [h.map_thetaRootOfUnity, h'.map_thetaRootOfUnity]
      isConjugate := h.isConjugate.trans h'.isConjugate
      isMarking := h.isMarking.trans h'.isMarking
      level := by simp [h.level, h'.level]
      eq_conjMatrix := by
        simpa [conjMatrix_mul h.isMarking.isUnit h.isMarking.similitude] using!
          congr($(h'.eq_conjMatrix) * $(h.eq_conjMatrix)) }⟩
  exists_model _ fixes N _ := exists_model_isTowerMarking large fixes N

end Siegel

