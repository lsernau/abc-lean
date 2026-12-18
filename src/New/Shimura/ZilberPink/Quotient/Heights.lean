import New.Shimura.ZilberPink.Quotient.Models
import New.Shimura.ZilberPink.Quotient.Weight

/-!
# Zilber–Pink in a projective model: degrees, complexity and heights

Let `Γ \ X` be a pure Shimura variety and `θ` a projective model (`IsModel`) of a cover
`Λ \ X`, with `Λ` congruent to `1` modulo `3`. This file proves `Theorems.zilber_pink_polynomial`
and `Theorems.zilber_pink_heights` from `Model.SizeLE.encard_isOptimal_le_of_finrank_le` and
`Model.SizeLE.hasEquationsOfSize_of_isOptimal`, and the existence of small models
(`Theorems.shimura_exists_model`). It passes from `Λ` to `Γ`, then moves the base point to a
small special point and fixes the numerals.

The forms `φ` are functions on `X`, and `θ` are their lifts to frames (`lifts`). By `model`, the `φ`
are cusp forms of weight `k` that embed `Λ \ X`; `model.toModel` is this embedding as a `Model`, and
`R` bounds its data by `σ s`. Bounds are terms `σ t` of an increasing sequence (`GrowthScale`), and
`t` is called the *level*. The sequence grows so fast that applying `ack 11` costs only one level
(`absorbs`). Offsets such as `10 ^ 9` are generous sums of the levels that the lemmas add.
-/

open Zariski (IsComponent IsSpecialClosure)

namespace HermitianDatum

variable {n r s k b : ℕ} {D : HermitianDatum n} {θ : Fin r → D.FrameMatrix → ℂ} {σ : GrowthScale}
  {ζ ξ : ℂ} {V : Set (Fin n → ℝ)}

/-! ### From the group of the model to a larger group -/

namespace GeneratesFormsLocally

variable {Γ Λ : Subgroup D.aut} {φ : (Fin n → ℝ) → Fin r → ℂ}
  (model : D.GeneratesFormsLocally Λ k φ)
  (lifts : ∀ i, D.frameBundle.IsHomogeneousLift k (φ · i) (θ i)) (le : Λ ≤ Γ)
  (absorbs : σ.Absorbs (ack 11)) (R : model.toModel.SizeLE (σ s))
include lifts le absorbs R

/-- The group `Γ` as a group of integer matrices. -/
local notation "Γ'" => Subgroup.map (Subgroup.subtype _) Γ

/-- **Optimal subvarieties are few.** A closed `V ⊆ Γ \ X` is cut out in some degree `δ` over a
field `K ∋ ξ` of degree at most some `d` over `ℚ(t₁, …, tₘ)`, with finitely many algebraically
independent `tᵢ ∈ ℂ`. For all such `δ`, `K`, `d` the number of optimal subvarieties, and the degree
of equations with them as components, are at most `(δ + log₂ d + 2) ^ κ`, and their special closures
have complexity at most `(δ + d + 2) ^ κ`. With `t = s + 10 ^ 9`, a generous level, `ℚ(ξ)` contains
the roots of the nonzero integer polynomials of degree at most `σ t` and `ℓ¹`-norm at most
`2 ^ σ t`, and `κ ≥ σ (t + 56)`, the level at which the complexity is bounded. -/
theorem encard_isOptimal_le_pow {κ : ℕ} (le_κ : σ (s + 10 ^ 9 + 56) ≤ κ)
    (generates : Size.smallPolyRoots (σ (s + 10 ^ 9)) ∅ ⊆
      (IntermediateField.adjoin ℚ {ξ} : Set ℂ)) (closed : D.IsZariskiClosed Γ' V) :
    (∃ (δ d : ℕ) (K : IntermediateField ℚ ℂ),
      K.FinitelyGeneratedOfDegree d ∧ ξ ∈ K ∧ D.IsCutOutOverField θ K δ V) ∧
    ∀ (δ d : ℕ) (K : IntermediateField ℚ ℂ),
      K.FinitelyGeneratedOfDegree d → ξ ∈ K → D.IsCutOutOverField θ K δ V →
        {W | D.IsOptimal Γ' V W}.encard ≤ ((δ + Nat.log 2 d + 2) ^ κ : ℕ) ∧
        ∀ W, D.IsOptimal Γ' V W →
          (∃ Z, D.IsCutOutOverField θ K ((δ + Nat.log 2 d + 2) ^ κ) Z ∧
            IsComponent (D.IsZariskiClosed Γ') W Z) ∧
          ∃ S, IsSpecialClosure (D.IsSpecial Γ') W S ∧
            D.ComplexityAtMost Γ' ((δ + d + 2) ^ κ) S := by
  -- The optimal subvarieties for `Γ` are unions of those for `Λ`, so
  -- `encard_isOptimal_le_of_finrank_le` bounds them, at the levels `t + 26` and `t + 27`, where
  -- `t = s + 10 ^ 9`. Passing from a denominator to spanning vectors takes `30` more levels.
  let Q := model.toModel.toQuasiProjectiveModel
  have quotient := model.isOpenQuotient le
  have hσ : σ.Absorbs (ack 8) := absorbs.of_ack_le (by norm_num)
  obtain ⟨t, ht⟩ : ∃ t, s + 10 ^ 9 = t := exists_eq'
  rw [ht] at le_κ
  refine ⟨?defined, fun δ d K hK hξ cut => ?_⟩
  case defined =>
    -- Finitely many forms cut out `V`; adjoin their coefficients `T` and `ξ`.
    classical
    obtain ⟨𝒢, rfl⟩ := quotient.isClosed_of_quotient closed
    obtain ⟨δ, T, -, cut : Q.IsCutOut T δ (Q.zeroSet 𝒢)⟩ :=
      QuasiProjectiveModel.exists_isCutOut_zeroSet (K := .univ) (𝒢 := 𝒢) (by simp)
    obtain ⟨d, K, degree, subset⟩ :=
      IntermediateField.exists_finitelyGeneratedOfDegree (insert ξ T)
    rw [Finset.coe_insert, Set.insert_subset_iff] at subset
    exact ⟨δ, d, K, degree, subset.1,
      (cutOutOverField_iff lifts model).2 (cut.mono subset.2 le_rfl)⟩
  rw [cutOutOverField_iff lifts model] at cut
  -- The field `K` has degree at most `d` over the countable field `ℚ(u)`.
  obtain ⟨_, u, K, free, _, degree, rfl⟩ := hK
  have : Countable (IntermediateField.adjoin ℚ (.range u)) :=
    inferInstanceAs (Countable (IntermediateField.adjoin ℚ _).toSubfield)
  have roots_mem : Size.smallPolyRoots (σ (s + 10 ^ 9)) ∅ ⊆ (K : Set ℂ) :=
    generates.trans (IntermediateField.adjoin_simple_le_iff.2 hξ)
  -- Galois orbits are large over `ℚ`, so over `ℚ(u)`: special subvarieties are defined over `ℚ̄`.
  have orbits : model.toModel.specialComplexity.HasLargeGaloisOrbits
      (IntermediateField.adjoin ℚ (.range u)) fun e => (e + 2) ^ σ (s + 10 ^ 9) :=
    (R.hasLargeGaloisOrbits hσ).adjoin free
      (R.isDefinedOver hσ Size.smallPolyRoots_subset_algebraicClosure)
  -- The bounds for `Λ` are terms of the scales of the powers of `δ + log₂ d + 2` and `δ + d + 2`.
  let τ := σ.exp (δ + Nat.log 2 d + 2)
  let ρ := σ.exp (δ + d + 2)
  let OptimalΛ := Q.IsOptimal (D.IsSpecialSubvariety Λ) V
  obtain ⟨⟨few, enclosed⟩, simple⟩ :
      ({Y | OptimalΛ Y}.encard ≤ τ (t + 27) ∧
        ∀ m, ∃ Z, Q.IsCutOut K (τ (t + 27)) Z ∧ Q.dim Z ≤ m ∧
          ∀ Y, OptimalΛ Y → Q.dim Y ≤ m → Y ⊆ Z) ∧
      ∀ Y S, OptimalΛ Y → Zariski.IsSpecialClosure (D.IsSpecialSubvariety Λ) Y S →
        model.toModel.specialComplexity.AtMost S (ρ (t + 26)) := by
    rw [← ht]
    exact R.encard_isOptimal_le_of_finrank_le hσ orbits degree roots_mem cut
  -- Here `τ u = (δ + log₂ d + 2) ^ σ u` and `ρ u = (δ + d + 2) ^ σ u`.
  have τ_le : τ (t + 27) ≤ (δ + Nat.log 2 d + 2) ^ κ :=
    Nat.pow_le_pow_right (by omega) ((σ.mono (by omega)).trans le_κ)
  have ρ_le : ρ (t + 56) ≤ (δ + d + 2) ^ κ := Nat.pow_le_pow_right (by omega) le_κ
  -- The bounds pass from `Λ` to `Γ`.
  refine ⟨?count, fun W hW => ⟨?degree, ?complexity⟩⟩
  case count => exact ((quotient.encard_isOptimal_le closed).trans few).trans (Nat.cast_le.2 τ_le)
  case degree =>
    -- The set `Z` contains the components of `W` and has no larger dimension.
    obtain ⟨Z, cut, dim_le, contains⟩ := enclosed (Q.dim W)
    exact ⟨Z, (cutOutOverField_iff lifts model).2 (cut.mono subset_rfl τ_le),
      quotient.isComponent_of_forall_isOptimal closed hW dim_le contains⟩
  case complexity =>
    -- The special closure of `W` is the orbit of the special closure `S` of a component `Y`,
    -- which is given by a subalgebra `U` of small denominator.
    obtain ⟨Y, hY, -⟩ := quotient.exists_isComponent_of_quotient hW.1
    obtain ⟨S, hS⟩ := quotient.exists_isSpecialClosure Y hY.isSubvariety
    obtain ⟨U, den : D.den U ≤ ρ (t + 26), hU, ⟨x, hx⟩,
        rfl : S = Zariski.orbit Λ (D.subdomain U)⟩ :=
      simple Y S (quotient.isOptimal_of_isComponent closed hW hY) hS
    have closure := quotient.isSpecialClosure_biUnion hW.1 hY hS
    -- At a translate of a point `x` in a Siegel set the denominator bounds spanning vectors.
    have := model.finiteIndex
    have reduces : D.SiegelSetCovers Λ (ρ (t + 26)) :=
      (R.siegelSetCovers hσ.id_of_ack).mono (ρ.le_size_of_le_dim le_rfl (by omega))
    obtain ⟨γ, hγ, reduced⟩ := reduces hx.1
    have dim_le : n ≤ ρ.dim (t + 26) := σ.le_size_of_level_le R.sizeLE.dim_le (by omega)
    obtain ⟨U', hU', -, spanned : U'.SpanSizeLE (ρ (t + 56)),
        eq : Zariski.orbit Λ (D.subdomain U) = Zariski.orbit Λ (D.subdomain U')⟩ :=
      exists_spanSizeLE_orbit_eq dim_le hU den ⟨γ, hγ, x, hx, rfl⟩ reduced
    -- So the special closure of `W` is the `Γ`-orbit of the subdomain of `U'`.
    rw [eq, Zariski.biUnion_orbit_singleton, Zariski.orbit_orbit le] at closure
    exact ⟨_, closure, complexityAtMost_orbit hU' spanned ρ_le⟩

/-- **Heights** for `Γ`, from a small model of `Λ \ X`. If a closed `V ⊆ Γ \ X` is cut out by
equations of size `b` over some `ℤ[η]` (a bound for the degrees and integer coefficients of these
and of an equation of `η`), then it has at most `c` optimal subvarieties, for any
`c ≥ σ (b + s + 500)`. Each is cut out by equations of size `c`, and the coordinate ratios of an
optimal point are algebraic numbers of that size. -/
theorem encard_isOptimal_le_of_isCutOutOfSize
    (image : model.toModel.toQuasiProjectiveModel.SizeLE (σ s)) {c : ℕ}
    (le_c : σ (b + s + 500) ≤ c) (closed : D.IsZariskiClosed Γ' V)
    (V_cut : D.IsCutOutOfSize θ b V) :
    {W | D.IsOptimal Γ' V W}.encard ≤ c ∧ ∀ W, D.IsOptimal Γ' V W →
      D.IsCutOutOfSize θ c W ∧ (Zariski.dim (D.IsZariskiClosed Γ') W = 0 →
        ∀ x ∈ D.cone θ W, ∀ i j, AlgebraicOfSize c (x i / x j)) := by
  -- Optimal subvarieties for `Λ` have small equations. So those for `Γ` are few and have small
  -- equations (`FamilySizeLE.of_isOpenQuotient`), and it remains to bound the coordinates of
  -- points.
  let Q := model.toModel.toQuasiProjectiveModel
  have quotient := model.isOpenQuotient le
  have hσ : σ.Absorbs id := absorbs.id_of_ack
  simp only [cutOutOfSize_iff lifts model] at V_cut ⊢
  have le_cb {j} (hj : j ≤ b + s + 500 := by omega) : σ j ≤ c := (σ.mono hj).trans le_c
  -- Pass to algebraic coefficients, then to the optimal subvarieties for `Λ`, then to their unions.
  let u := b + s + 23
  have V_small : Q.HasEquationsOfSize (σ u) V := V_cut.hasEquationsOfSize hσ R.card_le
  have upstairs : Q.FamilySizeLE (σ (u + 21)) {W | Q.IsOptimal (D.IsSpecialSubvariety Λ) V W} :=
    (R.of_le (by omega)).hasEquationsOfSize_of_isOptimal absorbs (image.mono (σ.mono (by omega)))
      V_small
  let t := u + 21 + 23
  have size : Q.SizeLE (σ t) := image.mono (σ.mono (by omega))
  have few : Q.FamilySizeLE (σ t) {W | D.IsOptimal (Γ.map D.aut.subtype) V W} :=
    upstairs.of_isOpenQuotient hσ (σ.le_size_of_level_le R.card_le (by omega)) quotient closed
  refine ⟨few.encard_le.trans (Nat.cast_le.2 le_cb), fun W hW => ?_⟩
  have small : Q.HasEquationsOfSize (σ t) W := few.small W hW
  refine ⟨.of_hasEquationsOfSize hσ le_cb size.card_le small, fun point x hx i j => ?_⟩
  -- If `W` is a point, it is the orbit of a point `p` below `x`, so countable.
  obtain ⟨p, hp, above⟩ := (cone_eq_coneOver lifts small.isClosed.subset).le hx
  have subvariety : Zariski.IsSubvariety _ W := hW.1
  have orbit : Zariski.orbit Γ {p} = W := quotient.isNoetherian.eq_of_dim_le
    (quotient.isSubvariety_fibre (small.isClosed.subset hp)) subvariety
    (quotient.fibre_subset subvariety.isClosed hp) (point.trans_le zero_le)
  have countable : W.Countable := orbit ▸ (Set.to_countable _).image2 (Set.countable_singleton p) _
  -- A countable set with small equations consists of points with small algebraic coordinates.
  have algebraic : AlgebraicOfSize (σ (t + 52)) (x i / x j) := .of_mem_smallPolyRoots hσ <|
    small.hasRatiosIn_smallPolyRoots_of_countable size hσ countable ⟨p, hp, above⟩ i j
  exact algebraic.mono le_cb

end GeneratesFormsLocally

/-! ### The numerals

A sequence `σ` that absorbs `ack 11` can be taken with `σ u ≤ ack 13 x` for `u < 10 ^ 19 * x`. -/

variable {Λ Γ : Subgroup (GL (Fin n) ℤ)} (arithmetic : D.IsArithmetic Λ)
  (level : ∀ γ ∈ Λ, ∀ i j, 3 ∣ (γ.1 - 1) i j)
include arithmetic level

/-- An arithmetic group of matrices congruent to `1` modulo `3` is a subgroup of finite index of the
principal congruence subgroup. -/
theorem IsArithmetic.exists_le_congruenceSubgroup (index_le : Λ.relIndex D.aut ≤ s) :
    ∃ Λ₀ : Subgroup D.aut, Λ₀.map D.aut.subtype = Λ ∧ Λ₀.FiniteIndex ∧
      Λ₀ ≤ D.congruenceSubgroup 3 ∧ Λ₀.index ≤ σ (s + 200) := by
  obtain ⟨Λ₀, rfl, _, index_eq⟩ := arithmetic.exists_eq_map
  exact ⟨Λ₀, rfl, ‹_›, fun γ hγ => MonoidHom.mem_congruenceSubgroup_iff.2 (level _ ⟨γ, hγ, rfl⟩),
    (index_eq.trans_le index_le).trans (le_self_add.trans σ.strictMono.le_apply)⟩

/-- **Small projective models.** If `s` bounds the Lie algebra and the index of `Λ`, then `Λ \ X`
has a projective model of size `ack 13 (s + 1)`. -/
theorem IsArithmetic.exists_isModel (size : D.toLieLattice.SizeLE s)
    (index_le : Λ.relIndex D.aut ≤ s) :
    ∃ (r : ℕ) (θ : Fin r → D.FrameMatrix → ℂ) (ζ : ℂ),
      D.IsModel Λ θ (ack 13 (s + 1)) ζ := by
  obtain ⟨σ, hσ, le_ack⟩ := GrowthScale.exists_absorbs_le_ack 11 13
  obtain ⟨D', same, pointed⟩ := exists_hasSameDomain_isSmallWithSpecialBasePoint hσ.id_of_ack size
  obtain ⟨Λ, rfl, _, le, hΛ⟩ := (same.isArithmetic arithmetic).exists_le_congruenceSubgroup
    (σ := σ) level (same.aut_eq ▸ index_le)
  -- The special point gives a small model by cusp forms. Lift these to forms on frames.
  obtain ⟨k, -, models⟩ := pointed.exists_model_isSmall (hσ.of_ack_le (by norm_num))
  obtain ⟨r, φ, model : D'.GeneratesFormsLocally Λ k φ, isSmall⟩ := models _ le_rfl le hΛ
  choose θ' lifts using fun i => D'.frameBundle.exists_isHomogeneousLift k (φ · i)
  have weight : k ≤ σ (s + 10 ^ 7) := σ.le_size_of_level_le isSmall.weight_le (by omega)
  have image : model.toModel.toQuasiProjectiveModel.SizeLE (σ (s + 10 ^ 7)) :=
    (isSmall.sizeLE_toQuasiProjectiveModel hσ.id_of_ack).mono (σ.mono (by omega))
  obtain ⟨ζ, -, projective⟩ := exists_isModel_of_generatesFormsLocally lifts model
    hσ.id_of_ack weight image (le_ack (x := s + 1) (by omega))
  obtain ⟨θ, -, model_iff⟩ := same.symm.exists_cone_eq θ'
  exact ⟨r, θ, ζ, (model_iff ..).1 projective⟩

namespace IsModel

variable (le : Λ ≤ Γ) (le_aut : Γ ≤ D.aut)
include le le_aut

/-- At a small special base point, a projective model of size `s` comes from cusp forms `φ` whose
weight, model and image are bounded by `σ (s + 210)`. -/
theorem exists_sizeLE (projective : D.IsModel Λ θ s ζ) (hσ : σ.Absorbs id)
    (pointed : D.IsSmallWithSpecialBasePoint (σ (s + 200))) (index_le : Λ.relIndex D.aut ≤ s) :
    ∃ Λ₀ Γ₀ : Subgroup D.aut, Λ₀.map D.aut.subtype = Λ ∧ Γ₀.map D.aut.subtype = Γ ∧ Λ₀ ≤ Γ₀ ∧
      ∃ k ≤ σ (s + 210), ∃ (φ : (Fin n → ℝ) → Fin r → ℂ) (model : D.GeneratesFormsLocally Λ₀ k φ),
        (∀ i, D.frameBundle.IsHomogeneousLift k (φ · i) (θ i)) ∧
          model.toModel.SizeLE (σ (s + 210)) ∧
            model.toModel.toQuasiProjectiveModel.SizeLE (σ (s + 210)) := by
  obtain ⟨Λ, rfl, _, principal, hΛ⟩ :=
    arithmetic.exists_le_congruenceSubgroup (σ := σ) level index_le
  obtain ⟨k, hk, φ, lifts, model, image⟩ := projective.exists_generatesFormsLocally hσ principal
  have weight {t} : k ≤ σ (s + t) := hk.trans (le_self_add.trans σ.strictMono.le_apply)
  exact ⟨Λ, Γ.subgroupOf _, rfl, Subgroup.map_subgroupOf_eq_of_le le_aut,
    Subgroup.map_le_iff_le_comap.1 le, k, weight, φ, model, lifts,
    model.toModel.sizeLE_of_mem_automorphicForms model.mem_automorphicForms ⟨pointed.sizeLE, hΛ⟩
      weight (image.mono (σ.mono (by omega))), image.mono (σ.mono (by omega))⟩

variable (size : D.toLieLattice.SizeLE s) (index_le : Λ.relIndex D.aut ≤ s)
  (projective : D.IsModel Λ θ s ζ)
include size index_le projective

/-- **Zilber–Pink with heights**, in a model of size `s`: a closed set with equations of size `b`
has at most `ack 13 (b + s + 1)` optimal subvarieties, with equations, and for points coordinates,
of that size. -/
theorem encard_isOptimal_le_of_isCutOutOfSize (closed : D.IsZariskiClosed Γ V)
    (equations : D.IsCutOutOfSize θ b V) :
    {W | D.IsOptimal Γ V W}.encard ≤ ack 13 (b + s + 1) ∧ ∀ W, D.IsOptimal Γ V W →
      D.IsCutOutOfSize θ (ack 13 (b + s + 1)) W ∧
        (Zariski.dim (D.IsZariskiClosed Γ) W = 0 →
          ∀ x ∈ D.cone θ W, ∀ i j, AlgebraicOfSize (ack 13 (b + s + 1)) (x i / x j)) := by
  obtain ⟨σ, hσ, le_ack⟩ := GrowthScale.exists_absorbs_le_ack 11 13
  obtain ⟨D', same, pointed⟩ := exists_hasSameDomain_isSmallWithSpecialBasePoint hσ.id_of_ack size
  obtain ⟨θ', cone_eq, model_iff⟩ := same.exists_cone_eq θ
  simp only [HermitianDatum.IsOptimal, HermitianDatum.IsCutOutOfSize, cone_eq, model_iff,
    same.domain_eq, same.aut_eq, same.isZariskiClosed_eq, same.isSpecial_eq]
    at le_aut index_le projective closed equations ⊢
  obtain ⟨Λ, Γ, rfl, rfl, le, k, -, φ, model, lifts, R, image⟩ := projective.exists_sizeLE
    (same.isArithmetic arithmetic) level le le_aut hσ.id_of_ack pointed index_le
  exact model.encard_isOptimal_le_of_isCutOutOfSize lifts le hσ R image (le_ack (by omega))
    closed equations

/-- **Zilber–Pink with polynomial bounds**, in a model of size `s`: the bounds of
`GeneratesFormsLocally.encard_isOptimal_le_pow` hold with `κ = ack 13 (s + 1)`, for an algebraic
number `ξ` of size `κ` over which the model is defined. -/
theorem exists_encard_isOptimal_le_pow :
    ∃ ξ, D.IsModel Λ θ (ack 13 (s + 1)) ξ ∧ ∀ V, D.IsZariskiClosed Γ V →
    (∃ (δ d : ℕ) (K : IntermediateField ℚ ℂ),
      K.FinitelyGeneratedOfDegree d ∧ ξ ∈ K ∧ D.IsCutOutOverField θ K δ V) ∧
    ∀ (δ d : ℕ) (K : IntermediateField ℚ ℂ),
      K.FinitelyGeneratedOfDegree d → ξ ∈ K → D.IsCutOutOverField θ K δ V →
        {W | D.IsOptimal Γ V W}.encard ≤ ((δ + Nat.log 2 d + 2) ^ ack 13 (s + 1) : ℕ) ∧
        ∀ W, D.IsOptimal Γ V W →
          (∃ Z, D.IsCutOutOverField θ K ((δ + Nat.log 2 d + 2) ^ ack 13 (s + 1)) Z ∧
            IsComponent (D.IsZariskiClosed Γ) W Z) ∧
          ∃ S, IsSpecialClosure (D.IsSpecial Γ) W S ∧
            D.ComplexityAtMost Γ ((δ + d + 2) ^ ack 13 (s + 1)) S := by
  obtain ⟨σ, hσ, le_ack⟩ := GrowthScale.exists_absorbs_le_ack 11 13
  obtain ⟨D', same, pointed⟩ := exists_hasSameDomain_isSmallWithSpecialBasePoint hσ.id_of_ack size
  obtain ⟨θ', cone_eq, model_iff⟩ := same.exists_cone_eq θ
  simp only [HermitianDatum.IsOptimal, HermitianDatum.IsCutOutOverField, cone_eq, model_iff,
    same.domain_eq, same.aut_eq, same.isZariskiClosed_eq, same.isSpecial_eq,
    same.complexityAtMost_eq] at le_aut index_le projective ⊢
  obtain ⟨Λ, Γ, rfl, rfl, le, k, weight, φ, model, lifts, R, image⟩ := projective.exists_sizeLE
    (same.isArithmetic arithmetic) level le le_aut hσ.id_of_ack pointed index_le
  -- Let `ξ` generate the small numbers.
  have step : σ (s + 210) ≤ σ (s + 210 + 10 ^ 9) := σ.mono le_self_add
  obtain ⟨ξ, generates, over_ξ⟩ := exists_isModel_of_generatesFormsLocally lifts model
    hσ.id_of_ack (weight.trans step) (image.mono step) (le_ack (x := s + 1) (by omega))
  exact ⟨ξ, over_ξ, fun V =>
    model.encard_isOptimal_le_pow lifts le hσ R (le_ack (by omega)) generates⟩

end IsModel

end HermitianDatum
