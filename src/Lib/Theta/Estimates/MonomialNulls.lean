import Lib.Projective.Cone.Segre
import Lib.Theta.Torus.Power
import Lib.Theta.Torus.Product

/-!
# Theta nulls as monomials in projective coordinates

This file defines a condition under which the heights and the reduction of a family of abelian
varieties can be controlled by projective coordinates on its base. Let `τ x` be period matrices of
genus `g = |ι|`, indexed by the points `x` of a set with homogeneous coordinates `θ x`. Let `𝓑` be a
family of sets of coordinates. The *boundary* is the locus where each `B ∈ 𝓑` contains a vanishing
coordinate. The condition `HasMonomialNulls` has two parts, for each `B ∈ 𝓑`. First, the theta nulls
(theta constants) of level four of `τ x` are, up to a common factor, monomials of degree `g` in
`θ x`, which may depend on `B`. Second, each class of characteristics modulo `2` contains one whose
monomial has its variables in `B`, so it is not zero where no coordinate in `B` vanishes.

The condition holds on Siegel space with its theta nulls of a level divisible by four as coordinates
(`hasMonomialNulls_thetaNull`). It passes to products and powers of tori (`HasMonomialNulls.prod`,
`HasMonomialNulls.power`), because the nulls of a product are products of nulls. It is used for the
abelian fibres of mixed Shimura varieties (`Lib.MixedDomain.Model.Tower`) and for covers by division
points (`New.Shimura.GaloisOrbit.UniformizedModel.Division`).
-/

namespace SiegelSpace

variable {ι ι' A κ : Type} [Fintype ι] [Fintype ι']
  {τ : A → SiegelSpace ι} {τ' : A → SiegelSpace ι'} {θ : A → κ → ℂ} {𝓑 : Set (Finset κ)}

variable (τ θ 𝓑) in
/-- The theta nulls of the period matrices `τ x` are monomials in the homogeneous coordinates `θ x`.
Precisely, for each set of coordinates `B ∈ 𝓑`, each characteristic of level four is assigned a
monomial of degree `|ι|`. The values of these monomials at `θ x` are the theta nulls of `τ x` times
a common factor. Each class of characteristics modulo `2` has one whose monomial involves only
coordinates in `B`. At a valuation ring of `ℂ` in which `2` is a unit, this gives good reduction
wherever the coordinates in some `B ∈ 𝓑` are units and the others are integral. -/
abbrev HasMonomialNulls : Prop := IsMonomialIn 𝓑 ι (τ · |>.thetaNull 4) ThetaChar.parity θ

/-- Give Siegel space its theta nulls of a level `M` divisible by four as coordinates. Then the
nulls of level four are, up to a common factor, monomials of degree `|ι|` in these coordinates. The
sets `B` of `HasMonomialNulls` are the sets of characteristics of level `M` that contain, for each
class modulo `2` of characteristics of level four, a member written with denominator `M`
(`cuspSupports ι M`). -/
theorem hasMonomialNulls_thetaNull [DecidableEq ι] {M : ℕ} [NeZero M] (dvd : 4 ∣ M) :
    HasMonomialNulls id (·.thetaNull M) (cuspSupports ι M) := by
  -- A null has degree one; bring it to degree `|ι|` with powers of a fixed null from `B`.
  intro B hB
  have classes : ∀ s, ∃ c : ThetaChar ι 4, c.parity = s ∧ c.raiseLevel M ∈ B := hB
  obtain empty | ⟨⟨l⟩⟩ := isEmpty_or_nonempty ι
  · -- In dimension zero the null and the monomial are both `1`.
    exact ⟨fun _ => isEmptyElim, fun _ => ⟨1, by simp [thetaNull, theta_eq_one]⟩,
      by simp [eq_iff_true_of_subsingleton]⟩
  · -- Otherwise the monomial of `c` has the factor `c` at the index `l`, and `b` at the others.
    obtain ⟨b, -, hb⟩ := classes 0
    let f (c : ThetaChar ι 4) := Function.update (fun _ : ι => b.raiseLevel M) l (c.raiseLevel M)
    have monomial (τ : SiegelSpace ι) (c) :
        τ.thetaNull 4 b ^ (Fintype.card ι - 1) * τ.thetaNull 4 c = ∏ i, τ.thetaNull M (f c i) := by
      simp [f, Function.apply_update fun _ => τ.thetaNull M, Finset.prod_update_of_mem,
        τ.thetaNull_raiseLevel dvd, Finset.card_sdiff, mul_comm]
    refine ⟨f, fun τ => ⟨_, monomial τ⟩, fun s => ?_⟩
    obtain ⟨c, parity, hc⟩ := classes s
    exact ⟨c, parity, by grind⟩

namespace HasMonomialNulls

variable (h : HasMonomialNulls τ θ 𝓑)
include h

/-- Let the theta nulls of level four of two families of tori be monomials in the same coordinates
`θ`, in the sense of `HasMonomialNulls` for the same `𝓑`. Then so are those of the products of the
tori, since a null of a product is a product of nulls of the factors. -/
theorem prod (h' : HasMonomialNulls τ' θ 𝓑) :
    HasMonomialNulls (fun x => (τ x).prod (τ' x)) θ 𝓑 := by
  -- A characteristic of the product is a pair of characteristics; multiply their monomials.
  intro B hB
  obtain ⟨f, monomial, classes⟩ := h B hB
  obtain ⟨f', monomial', classes'⟩ := h' B hB
  let F (c : ThetaChar (ι ⊕ ι') 4) : ι ⊕ ι' → κ :=
    Sum.elim (f (c ∘ Sum.map .inl .inl)) (f' (c ∘ Sum.map .inr .inr))
  refine ⟨F, fun x => ?_, fun s => ?_⟩
  · obtain ⟨a, eq : ∀ c, a * (τ x).thetaNull 4 c = ∏ i, θ x (f c i)⟩ := monomial x
    obtain ⟨a', eq' : ∀ c, a' * (τ' x).thetaNull 4 c = ∏ i, θ x (f' c i)⟩ := monomial' x
    refine ⟨a * a', fun c => ?_⟩
    show a * a' * ((τ x).prod (τ' x)).thetaNull 4 c = ∏ i, θ x (F c i)
    rw [thetaNull_prod, mul_mul_mul_comm, eq, eq', Fintype.prod_sum_type]
    rfl
  · -- In the class `s` take the pair of the characteristics given for the two halves of `s`.
    obtain ⟨s, s', rfl⟩ := exists_eq_pair s
    obtain ⟨c, rfl, mem⟩ := classes s
    obtain ⟨c', rfl, mem'⟩ := classes' s'
    exact ⟨pair c c', comp_pair ZMod.cast c c', by simp [F, mem, mem']⟩

/-- Let the theta nulls of level four of a family of tori be monomials in the coordinates `θ`, in
the sense of `HasMonomialNulls`. Then so are those of the powers of the tori with factors indexed by
`I`, since a null of a power is a product of `|I|` nulls. -/
theorem power (I : Type) [Fintype I] [DecidableEq I] :
    HasMonomialNulls (fun x => (τ x).power I) θ 𝓑 := by
  -- A characteristic of the power is a family of characteristics; multiply their monomials.
  intro B hB
  obtain ⟨f, monomial, classes⟩ := h B hB
  let F (c : ThetaChar (ι × I) 4) (i : ι × I) : κ := f (c ∘ powerSummand i.2) i.1
  refine ⟨F, fun x => ?_, fun s => ?_⟩
  · obtain ⟨a, eq : ∀ c, a * (τ x).thetaNull 4 c = ∏ i, θ x (f c i)⟩ := monomial x
    refine ⟨a ^ Fintype.card I, fun c => ?_⟩
    calc a ^ Fintype.card I * ((τ x).power I).thetaNull 4 c
        = ∏ l, a * (τ x).thetaNull 4 (c ∘ powerSummand l) := by
          simp [thetaNull_power, Finset.prod_mul_distrib]
      _ = ∏ i, θ x (F c i) := by simp only [F, eq, Fintype.prod_prod_type_right]
  · -- In the class `s` take the family `b` of the characteristics `c l` given for the parts of `s`.
    choose c parity mem using fun l => classes (s ∘ powerSummand l)
    let b : ThetaChar (ι × I) 4 := Sum.elim (fun i => c i.2 (.inl i.1)) fun i => c i.2 (.inr i.1)
    have summand (l) : b ∘ powerSummand l = c l := by ext (_ | _) <;> rfl
    have b_parity : b.parity = s :=
      funext_powerSummand fun l => (congrArg ThetaChar.parity (summand l)).trans (parity l)
    exact ⟨b, b_parity, by simp [F, summand, mem]⟩

end HasMonomialNulls

end SiegelSpace
