import Lib.Automorphic.Tower.Marking

/-!
# The Galois action on all congruence covers of an arithmetic quotient

This file constructs an action of `Aut (ℂ / ℚ(ζ))` on an arithmetic quotient and on all its
congruence covers at once (a `CongruenceTower`), as for the canonical model of a Shimura variety.
Here `D` is a Lie algebra `𝔤` on `ℤⁿ` with a hermitian symmetric domain, `P` embeds the quotient of
level `M` in projective space by cusp forms of weight `k` over `ℚ̄` (`IsPrincipal`, which includes
`3 ∣ M`), `4 ∣ M`, and `ζ` is an algebraic integer. It is assumed that `D` is faithful, that the
quotients of all levels divisible by `3` have such embeddings of weight `k`, and that Hecke maps
detect levels (`HasPrincipalModels`).

An automorphism `τ` of `ℂ` is to carry the image of a point `y` in the quotient to the image of a
point `y'`. Its effect on the points above these in the covers is recorded by an automorphism `u` of
`𝔤 ⊗ ℤ̂`; for elliptic curves, `u` comes from the map that `τ` induces on torsion points. To define
`u`, one asks for an automorphism `κ` of the ring of cusp forms of all levels and constants with
`(κ F)(y') = τ (F(y))` for all `F`, up to scale, which permutes the Hecke translates `x θ` of the
coordinates as `u` permutes the `x` modulo `M`. Such a pair `(κ, u)`, with `κ ζ = ζ` and `u ≡ 1`
modulo `M`, is called a *marking* of `(τ, y, y')` (`IsMarking`).

If every `τ` that fixes `ζ` has a marking at one pair of points, then the matrices `u` compose
correctly and describe a Galois action on the points of all the covers (`IsPrincipal.tower`):
one marking of `τ` gives one at every `y`, after multiplication by an adelic element of any given
level. `New.Shimura.CanonicalTower.Existence` applies this construction.

Reference: Milne, Canonical models of (mixed) Shimura varieties and automorphic vector bundles,
1990, II §6, Theorem 6.1.
-/

open Matrix FiniteAdele

noncomputable section

namespace HermitianDatum.Model.IsPrincipal

open CongruenceTower Symmetry

variable {n k : ℕ} {D : HermitianDatum n} {M : ℕ+} {P : D.Model} {ζ : algebraicClosure ℚ ℂ}

/-- The congruence tower over a principal model `P`, that is, an embedding of the quotient by the
principal congruence subgroup of level `M` by forms of weight `k` over `ℚ̄`. For an algebraic
integer `ζ` it records the action of `Aut (ℂ / ℚ(ζ))` on this quotient and on all its congruence
covers: `τ` carries `y` to `y'` and acts on level structures by `u` if `u` is the matrix of a
marking `(κ, u)` of `(τ, y, y')` (`IsMarking`). One assumes that `4 ∣ M`, that every `τ` that fixes
`ζ` has a marking at one pair of points, and `D.HasPrincipalModels k`. -/
def tower [h : D.HasPrincipalModels k] (hP : P.IsPrincipal k M) (four_dvd : 4 ∣ (M : ℕ))
    (integral : IsIntegral ℤ ζ.1)
    (exists_isMarking : ∀ τ : ℂ ≃+* ℂ, τ ζ = ζ → ∃ y y', ∃ p : hP.Symmetry ζ, p.IsMarking τ y y') :
    D.CongruenceTower where
  baseModel := P
  boundary := .range fun J : P.Atlas k ↦ {J 0}
  M := M
  weight := k
  ζ := ζ
  Marking τ y y' u := ∃ hy hy', ∃ p : hP.Symmetry ζ,
    p.IsMarking τ ⟨y, hy⟩ ⟨y', hy'⟩ ∧ u.1 = p.adelicMatrix
  isBoundary := hP.isBoundary
  isFaithful := h.isFaithful
  four_dvd := four_dvd
  le_congruenceSubgroup_M := hP.group_eq.le
  isIntegral_ζ := integral
  mem_of_marking := fun ⟨hy, hy', _⟩ ↦ ⟨hy, hy'⟩
  map_ζ_of_marking := fun ⟨_, _, p, hp, _⟩ ↦ by
    have fixes : p • algebraMap _ (D.formRing k) ζ = algebraMap _ _ ζ := p.2.zeta
    simpa [fixes] using hp.isScalarMultiple.apply_algebraMap ζ
  proportional_of_marking := fun ⟨_, _, _, hp, _⟩ ↦
    hp.proportional hasValues_coord (coord_eq_iff.2 hp.level)
  -- The marking is the Hecke map of `γ`.
  marking_refl y hy γ hγ u eq :=
    ⟨hy, act_mem_domain γ hy, adelicHecke (D.toAdelicClosure (autToRational γ)),
      ⟨hP.toAdelicClosure_mem_level hγ,
        isScalarMultiple_compSMul_of_ratAct_eq (toRat_smul γ.1 y)⟩,
      .trans (by ext; simp [eq]) (γ.1.map_map_intCast _).symm⟩
  eq_one_of_marking := fun ⟨_, _, p, hp, eq⟩ ↦ by
    -- The marking is a Hecke map of level `M` with a fixed point.
    obtain ⟨g, rfl, fixes⟩ := exists_eq_adelicHecke_toAdelicClosure hp.isScalarMultiple
    obtain rfl : g = 1 :=
      eq_one_of_ratAct_eq (FiniteAdele.congruenceSubgroup_anti hP.three_dvd hp.level) fixes
    exact Subtype.ext (by simpa using! eq)
  marking_trans := fun ⟨hy, _, p, hp, eq⟩ ⟨_, hy'', q, hq, eq'⟩ ↦
    ⟨hy, hy'', q * p, hp.trans hq, by simp [eq, eq']⟩
  exists_model τ fixes N _ := by
    -- Take a model `Q` of level `M N`, and a marking `p`. Every point has a marking `a p` with `a`
    -- of level `M N`, which carries the forms `p⁻¹ θ` to the coordinates `θ` of `Q`.
    obtain ⟨y, y', p, hp⟩ := exists_isMarking τ fixes
    obtain ⟨Q, hQ⟩ := h.exists_isPrincipal (hP.three_dvd.mul_right N) (NeZero.pos _)
    have group_le : Q.Γ ≤ P.Γ ⊓ D.congruenceSubgroup N := by
      simp [hP.group_eq, hQ.group_eq, D.congruenceSubgroup_anti]
    obtain ⟨_, -, f, form, eq⟩ := exists_forall_mem_boundedForms fun i : Q.κ ↦
      (isHomogeneous_coord i).smul p⁻¹
    refine ⟨Q, f, ⟨_, p.adelicMatrix_mem_autGroup, hp.level⟩, group_le,
      fun i ↦ (form i).1, fun x hx ↦ ?_⟩
    obtain ⟨x', a, ha, moved⟩ :=
      hp.exists_isMarking_adelicHecke_mul hQ.level_pos (dvd_mul_right _ N) ⟨x, hx⟩
    have image (i) : (adelicHecke a * p) • p⁻¹ • Q.coord i = Q.coord i := by
      simpa [mul_smul] using! hasLevel_coord i a ha
    exact ⟨x', ⟨_, adelicMatrix_mem_autGroup _, moved.level⟩, ⟨hx, x'.2, _, moved, rfl⟩,
      by simpa using! FiniteAdele.congruenceSubgroup_anti (dvd_mul_left N _) ha,
      moved.proportional eq image⟩

end HermitianDatum.Model.IsPrincipal

