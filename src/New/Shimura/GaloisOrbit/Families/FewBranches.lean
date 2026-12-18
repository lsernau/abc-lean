import Lib.Ramification.SmallDisc
import Lib.Ramification.SmallSeries
import New.Shimura.GaloisOrbit.Families.Degeneration
import New.Shimura.GaloisOrbit.Families.CoverField

/-!
# Few Puiseux branches glue conjugate points

The step "Dichotomy" must show that at few primes inertia carries a point `p` of a Shimura variety
to a given conjugate `p' ≠ p`, unless `p` has a Galois degeneration.
Each such prime yields a Puiseux expansion of a special kind; this file
shows that these are few, and `Families.DegeneratePlaces` then applies the product formula. Put the
pair in a family of pairs, finite over affine space with coordinates `t`, and give both points a
level structure `Λ`. The function field `F` has at most `[F : ℚ(t)]` expansions along a monomial
curve through the generic point, `t i ↦ t i (X ^ e) ^ b i`. An expansion *glues conjugates*
(`GluesConjugates`) if the two points have the same limit and, whenever `g ∈ Γ` matches their limits
on a deeper level `Λ'`, the points `p` and `g p'` are conjugate on `Λ'`. This imitates a prime at
which `Λ'` is unramified: there, points of `Λ'` above `p` and `p'` that are congruent are conjugate
under inertia. At the boundary one takes `p' = p`, and a rotation `X ↦ ζ X` with `ζ ^ e = 1` does
the matching, as `τ ↦ τ + 1` rotates a root `X` of `q` at a cusp of a modular curve.

Main result, `exists_card_gluingBranches_mul_le`, used in `Families.GaloisDegeneration`: suppose
that for each degeneration `β` at most a proportion `1 / K` of the deck maps `γ` have monodromy that
agrees on `Λ` with a Galois conjugation (`ActsAsGaloisConjugation`). Then at most a small multiple
of `[F : ℚ(t)] / K` expansions glue conjugates. By Puiseux's theorem each such expansion is that
along a translate `γ β` of one of few degenerations. Gluing forces the agreement for `γ`, which
gives the count (`card_gluingBranches_mul_le`).
-/

open MvPolynomial Size Set Filter Topology Complex Ramification AffineBranch LaurentSeries
open Modular (HasQExpansion)
open IntermediateField (adjoin adjoin_adjoin_left)
open UpperHalfPlane hiding I

noncomputable section

namespace UniformizedModel.PairChart.FamilyThroughPair

variable {Pt : Type} [TopologicalSpace Pt] {M : UniformizedModel Pt}
  {x : Bool → Pt} {d X Z : ℕ} {C : M.PairChart x} {𝓜 : SmallVarietyThrough (C.affinePoint x) d X Z}
  {R : C.FamilyThroughPair 𝓜} {𝔮 : R.GenericMember} {Λ Λ' : M.Cover} {β : C(ℍ, R.Y)}
  {σ : GrowthScale} {r K : ℕ} {b : Fin d → ℕ} {y : Fin d → ℂ}

/-! ### Formal and analytic branches

The given points are `x false` and `x true`. The numbers `X` and `Z` are the sizes of the base `𝓜`,
while in series `X` is the variable, and `R.Y` is the total space of the family. The coordinates
of a generic member `𝔮` generate the function field of a cover, and `generator` lists them: the
index `.inl (j, c)` is an affine coordinate of the point `j`, and `.inr (j, a)` the function `a` of
`Λ` at it. A formal branch `φ` is an embedding in Laurent series, an analytic branch `β` a lifted
punctured disc, and `R.p.Branch` a continuous map over the base. The map `twist τ μ` acts on series
by `τ` on the coefficients and `X ↦ μ X`. Bounds are terms `σ r` of a fast growing sequence
(`GrowthScale`); an offset as in `σ (r + 20)` only counts how often a bound is raised to a power. -/

section Branches

variable {γ γ' : R.G} {e : ℕ} [NeZero e] {φ : 𝔮.functionField Λ →+* ℂ⸨X⸩}
  {le : 𝔮.functionField Λ ≤ 𝔮.functionField Λ'}

omit [NeZero e] in
variable (R) in
/-- A punctured disc on a monomial curve that misses the discriminant lifts to the family, as the
half-plane that parametrises it is simply connected. -/
theorem exists_lift_monomialDisc (misses : ∀ u : ℍ, aeval (monomialDisc b y u) 𝓜.disc ≠ 0) :
    ∃ β : C(ℍ, R.Y), ∀ u, R.p (β u) = monomialDisc b y u := by
  let g : C(ℍ, _) := ⟨(monomialDisc b y ·), by unfold monomialDisc weightedSMul; fun_prop⟩
  have base (u) : g u ∈ R.p.base := (R.eval_discr _).trans_ne (misses u)
  obtain ⟨q, above⟩ := R.p.range_eq.ge (base .I)
  obtain ⟨β, -, lifts⟩ := (R.p.isCoveringMapOn.existsUnique_continuousMap_lifts g above base).exists
  exact ⟨β, congrFun lifts⟩

omit [NeZero e] in
/-- **Local monodromy.** Let `β` lift the punctured disc of a monomial curve. If one turn round the
puncture keeps the affine coordinates of the two points, it takes `β` to a translate by `G`. -/
theorem exists_vadd_one_eq_smul (lifts : ∀ u, R.p (β u) = monomialDisc b y u)
    (periodic : ∀ u, R.coord (β ((1 : ℝ) +ᵥ u)) = R.coord (β u)) :
    ∃ loop : R.G, ∀ u, β ((1 : ℝ) +ᵥ u) = loop • β u := by
  -- One turn keeps `t` and `ξ`, so the point of `𝓜`, and the family is a covering with group `G`.
  have closes (u) : R.branch (β ((1 : ℝ) +ᵥ u)) = R.branch (β u) :=
    regularOff.point_ext 𝓜.isDiscriminant.ne
      (by simp [R.branch_comp_base, lifts, monomialDisc, add_comm, qParam_add_one])
      (by simpa only [Function.comp_def, R.branch_coord] using! periodic u)
  exact R.isQuotientCoveringMap.exists_eq_smul_of_comp_eq β.continuous
    (β.continuous.comp (isometry_real_vadd 1).continuous) (_root_.funext closes)

/-- Let the punctured disc of a monomial curve miss the discriminant, and let `k ⊂ ℂ` be a field
algebraic over `ℚ`. Let the `k`-linear homomorphism `ψ` map the ring of the cover over `k` to the
Laurent series above the curve. Then `ψ` gives the expansions along a lift `s` of the disc to the
points of this ring. -/
theorem exists_hasQExpansion (misses : ∀ u : ℍ, aeval (monomialDisc b y u) 𝓜.disc ≠ 0)
    {k : Type} [Field k] [Algebra k ℂ]
    [Algebra ℚ k] [Algebra.IsAlgebraic ℚ k] {ψ : 𝔮.coverRing Λ k →+* ℂ⸨X⸩}
    (curve : ∀ i, ψ (regularOff.base i) = .single (e * b i : ℤ) (y i))
    (constants : ∀ c, ψ (algebraMap k _ c) = .C (algebraMap k ℂ c)) :
    ∃ s : C(ℍ, ComplexPoint k (𝔮.coverRing Λ k)),
      (𝔮.finiteEtaleAway Λ k).etale.domain ∘ s = (fun u : ℍ ↦ monomialDisc b y u) ∧
        ∀ a, HasQExpansion e (s · a) (ψ a) := by
  -- The coordinates on the disc have the monomials as their expansions. So all series converge.
  have expands (i) : HasQExpansion e (monomialDisc b y · i) (ψ (regularOff.base i)) := by
    simpa only [curve] using! hasQExpansion_weightedSMul i
  exact ComplexPoint.exists_hasQExpansion_apply
    (φ := ⟨ψ, by simp [constants, algebraMap_eq_hahnSeriesC]⟩) (𝔮.finiteEtaleAway Λ k) expands
    fun u ↦ (aeval_map_algebraMap ..).trans_ne (misses u)

/-- **Cauchy's inequality** along a branch `φ` of the function field of the cover, above the
punctured unit disc of the curve `q ↦ (q ^ b i * y i)`, if that misses the discriminant. If `a` is
integral over `ℤ[t]` and at most `2 ^ g max (1, |t|) ^ D`, each coefficient of `φ a` is at most
`2 ^ g * (1 + ‖y‖) ^ D`. -/
theorem norm_coeff_le {a : 𝔮.functionField Λ} {D g : ℕ}
    (hφ : IsPuiseuxBranch e b y φ) (misses : ∀ u : ℍ, aeval (monomialDisc b y u) 𝓜.disc ≠ 0)
    (growth : IsIntegralOfGrowth g D 𝓜.t (a : ℂ)) (n : ℕ) :
    ‖(φ a).coeff n‖ ≤ 2 ^ g * (1 + ‖y‖) ^ D := by
  -- The ring `B` of the cover over `ℚ` is étale over the base, hence normal. So it contains `a`.
  let B := 𝔮.coverRing Λ ℚ
  have mem : ↑a ∈ B := regularOff.mem_of_mem_adjoin_of_mem_integralOver
    (𝔮.finiteEtaleAway Λ ℚ).etale ((adjoin_adjoin_left ..).le a.2)
    (integralOver_le ((subset_insert ..).trans subset_integralOver) growth.isIntegral)
  -- The restriction `ψ` of `φ` to `B` gives the expansions along a lift of the disc.
  have le : B ≤ ((𝔮.functionField Λ).restrictScalars ℚ).toSubalgebra :=
    Algebra.adjoin_le (𝔮.union_subset_functionField Λ)
  let ψ := φ.comp (Subalgebra.inclusion le).toRingHom
  obtain ⟨s, lifts, expands⟩ := exists_hasQExpansion misses (ψ := ψ) hφ
    fun c ↦ by simp [-HahnSeries.C_apply]
  -- The points of the lift are homomorphisms on `B` that send `t` into the disc, so they bound `a`.
  have base_le (u j) : ‖s u (regularOff.base j)‖ ≤ 1 + ‖y‖ := by
    have above : s u (regularOff.base j) = monomialDisc b y u j := congr($lifts u j)
    grw [above, norm_le_pi_norm _ j,
      norm_weightedSMul_le (Function.Periodic.norm_qParam_lt_one one_pos u.im_pos).le]
    simp
  have growth_B : IsIntegralOfGrowth g D regularOff.base (⟨a, mem⟩ : B) :=
    growth.subring (A := B.toSubring) _ mem
  exact (expands ⟨a, mem⟩).norm_coeff_le
    (fun u ↦ growth_B.norm_map_le (s u).toRingHom (by simp) (base_le u)) n

/-- **The ramification index of the variety along a branch is at most the bound for its degree.**
Let `φ` be a Puiseux expansion in `X` above the curve `t i ↦ y i (X ^ e) ^ b i`. Then `e = k n`,
where `k` is at most the bound `X` for the degree of `𝓜`, and the coordinates of `𝓜` (the indices
`.inl c`) are series in `X ^ n`. In this variable the curve has the exponents `k b`. -/
theorem exists_ramificationIndex_le (hφ : IsPuiseuxBranch e b y φ) :
    ∃ k ≤ X, ∃ (n : ℕ) (_ : NeZero n), e = k * n ∧ IsPuiseuxBranch n (k • b) y φ ∧
      ∀ c, ∃ g, substXPow n g = φ (𝔮.generator Λ (.inl c)) := by
  -- On the function field `E` of `𝓜`, of degree at most `X`, the branch is `ψ (X ^ n)`.
  let E := adjoin 𝓜.baseField (range 𝓜.ξ)
  have le : E ≤ 𝔮.functionField Λ := adjoin.mono _ _ _ (𝔮.range_ξ_subset Λ)
  let ι := IntermediateField.inclusion le
  obtain ⟨k, k_le, n, ne, ψ, rfl, -, eq : ∀ a : E, substXPow n (ψ a) = φ (ι a)⟩ :=
    (hφ.comp ι).exists_substXPow_eq
  refine ⟨k, k_le.trans 𝓜.finrank_le, n, ne, rfl, fun i ↦ ?_, fun c ↦ ?_⟩
  · -- The exponents agree: `n (k b) = (k n) b`.
    simp [hφ i, mul_assoc, mul_left_comm]
  · -- The generator is the coordinate `ξ c`, which lies in `E`.
    have mem : ↑(𝔮.generator Λ (.inl c)) ∈ E :=
      IntermediateField.subset_adjoin _ _ ⟨c, congrFun 𝔮.coord_eq.symm c⟩
    exact ⟨_, eq ⟨_, mem⟩⟩

/-! ### Expansions and branches of the family -/

variable (β e φ) in
/-- The embedding `φ` assigns a Laurent series to each coordinate on the cover `Λ`. After one
automorphism `τ` of the coefficients, these series sum, at `X = exp (2 π i u / e)`, to the values of
the coordinates at `β u`, for all `u` in the upper half-plane. This ties a formal branch of the
function field to an analytic branch `β` of the family, as in Puiseux's theorem. The automorphism
moves the curve to one whose disc misses the discriminant, and makes the expansion linear over the
algebraic numbers. -/
def IsExpansionAlong : Prop := ∃ τ : ℂ ≃+* ℂ, ∀ c,
  HasQExpansion e (fun u ↦ R.coverCoordinates Λ (β u) c) (twist τ.toRingHom 1 (φ (𝔮.generator Λ c)))

omit [NeZero e] in
/-- Let `φ` be a branch above the curve through `t`, and let `y` be another generic point. After an
automorphism `τ` of the coefficients, the series of the coordinates are the values of a homomorphism
`ψ` on the ring of the cover over the algebraic numbers, which fixes these numbers and lies above
the curve through `y`. -/
theorem exists_ringHom_coverRing (hy : AlgebraicIndependent ℚ y) (hφ : IsPuiseuxBranch e b 𝓜.t φ) :
    ∃ (τ : ℂ ≃+* ℂ) (ψ : 𝔮.coverRing Λ AlgebraicNumber →+* ℂ⸨X⸩),
      (∀ i, ψ (regularOff.base i) = .single (e * b i : ℤ) (y i)) ∧
      (∀ c, ψ (algebraMap AlgebraicNumber _ c) = .C (algebraMap _ ℂ c)) ∧
      ∀ c, ψ (regularOff.coord c) = twist τ.toRingHom 1 (φ (𝔮.generator Λ c)) := by
  -- A conjugate `φ'` of `φ` lies over the curve through `y` and keeps the relations over the field
  -- `k` of algebraic numbers: it extends to a homomorphism `ψ'` on `F` that fixes them.
  let k := AlgebraicNumber
  let F := IntermediateField.adjoin (𝔮.functionField Λ) (algebraicClosure ℚ ℂ : Set ℂ)
  obtain ⟨τ, ψ' : F →+* ℂ⸨X⸩, moves : τ ∘ 𝓜.t = y, extension, constants⟩ :=
    φ.exists_twist_extension 𝓜.algebraicIndependent hy
  let φ' := (twist τ.toRingHom 1).comp φ
  change ∀ a, ψ' (algebraMap _ F a) = φ' a at extension
  have hφ' : IsPuiseuxBranch e b y φ' := hφ.twist τ 1 (by simpa)
  -- The ring of the cover over `k` lies in `F`, so `ψ'` restricts to it.
  have le : (𝔮.coverRing Λ k).toSubring ≤ F.toSubring := by
    rw [GenericMember.coverRing, regularOff, Algebra.adjoin_eq_ring_closure, Subring.closure_le]
    exact union_subset (range_subset_iff.2 fun c ↦ IntermediateField.subset_adjoin _ _ c.2)
      fun a mem ↦ F.algebraMap_mem ⟨a, 𝔮.union_subset_functionField Λ mem⟩
  exact ⟨τ, ψ'.comp (Subring.inclusion le), fun i ↦ (extension ⟨𝓜.t i, _⟩).trans (hφ' i),
    constants, fun c ↦ extension (𝔮.generator Λ c)⟩

/-- A formal branch comes from an analytic one. Let `β` lift the punctured disc of the monomial
curve with exponents `b` through a generic point `y`, and let `φ` be a Puiseux branch of the
function field of the cover `Λ` above the curve `t i ↦ t i (X ^ e) ^ b i`, with the same exponents
(`IsPuiseuxBranch`). Then `φ`, after an automorphism of the coefficients (`IsExpansionAlong`), gives
the expansions of the coordinates of `Λ` along a translate of `β` by a deck map over the base. -/
theorem exists_isExpansionAlong (hy : AlgebraicIndependent ℚ y)
    (lifts : ∀ u, R.p (β u) = monomialDisc b y u)
    (hφ : IsPuiseuxBranch e b 𝓜.t φ) : ∃ δ : _root_.deck R.p, IsExpansionAlong (δ⁻¹ • β) e φ := by
  -- A conjugate `ψ` of `φ` gives the expansions along a lift `s` of the disc to the cover.
  obtain ⟨τ, ψ, curve : ∀ i, ψ (regularOff.base i) = .single (e * b i : ℤ) (y i), constants,
      ψ_coord : ∀ c, ψ (regularOff.coord c) = twist τ.toRingHom 1 (φ (𝔮.generator Λ c))⟩ :=
    exists_ringHom_coverRing hy hφ
  have misses (u : ℍ) : aeval (monomialDisc b y u) 𝓜.disc ≠ 0 := by
    simp [← lifts, ← R.eval_discr, R.p.eval_discr_ne_zero]
  let π := (𝔮.finiteEtaleAway Λ AlgebraicNumber).etale.domain
  obtain ⟨s, above : π ∘ s = fun u : ℍ ↦ monomialDisc b y u,
      expands : ∀ a, HasQExpansion e (s · a) (ψ a)⟩ := exists_hasQExpansion misses curve constants
  -- The map `c` given by the coordinates is onto, so `s i = c (δ⁻¹ β i)` for some `δ`.
  obtain ⟨c, onto, -, c_eq : ∀ q, c q ∘ regularOff.coord = R.coverCoordinates Λ q⟩ :=
    𝔮.exists_branch_comp_coord_eq Λ
  obtain ⟨q₀, meet : c q₀ = s .I⟩ := onto _
  have fibre : R.p (β .I) = R.p q₀ := by
    rw [lifts, ← c.apply_eq, meet, ← congrFun above .I, Function.comp]
  obtain ⟨δ, moves : δ • q₀ = β .I⟩ := R.p.exists_smul_eq fibre
  -- Both `s` and `s' = c (δ⁻¹ β)` lift the disc, and they meet at `i`. So they are equal.
  let s' := c.1.comp (δ⁻¹ • β)
  have both : π ∘ s = π ∘ s' := above.trans (by simp [π, s', Function.comp_def, c.apply_eq, lifts])
  have same : ⇑s = s' := (T2Space.isSeparatedMap π).eq_of_comp_eq
    π.isLocalHomeomorph.isLocallyInjective s.2 s'.2 both .I (by simp [s', ← moves, meet])
  -- So the values of the coordinates along `s` are the coordinates of `δ⁻¹ β`.
  have values (u i) : s u (regularOff.coord i) = R.coverCoordinates Λ (δ⁻¹ • β u) i := by
    rw [same]
    exact congrFun (c_eq _) i
  exact ⟨δ, τ, fun i ↦ by simpa only [values, ψ_coord] using! expands (regularOff.coord i)⟩

namespace IsExpansionAlong

variable {χ : 𝔮.functionField (Λ.fiberProduct Λ') →+* ℂ⸨X⸩}
  {le : 𝔮.functionField Λ ≤ 𝔮.functionField (Λ.fiberProduct Λ')}

omit [NeZero e] in
/-- Expansions of the coordinates of a fibre product restrict to expansions on the first factor. -/
theorem of_fiberProduct (h : IsExpansionAlong β e χ) :
    IsExpansionAlong β e (χ.comp (IntermediateField.inclusion le).toRingHom) :=
  h.imp fun _ h ↦ Sum.rec (h <| .inl ·) fun (j, a) ↦ h (.inr (j, .inl a))

omit [NeZero e] in
/-- If the branch `φ` gives the expansions along `β`, then `γ φ` gives those along `γ β`. -/
theorem smul (h : IsExpansionAlong β e φ) (γ : R.G) :
    IsExpansionAlong (γ • β) e (φ.comp (𝔮.deckHom Λ γ).toRingHom) :=
  h.imp fun _ h c ↦ by simpa [R.coverCoordinates_smul, 𝔮.deckHom_generator] using h _

/-- Puiseux expansions with a degenerate constant term come from a degeneration. Let `β` lift the
punctured disc of a monomial curve (`lifts`), and let `φ` give the expansions, along `γ β`, of the
affine coordinates of the two points and the functions of the cover `Λ` (`h`). Let those of the
affine coordinates be series in `X ^ e` (`unramified`). Of `respects` we use only that they have no
pole and that their constant terms form a degenerate pair of equal points (`IsDegenerate`), so its
index `n` is free. Then `β`
is the branch of a degeneration: along it the images of the two points meet off the boundary, or the
first point has no limit in `Pt`. -/
theorem exists_degeneration (h : IsExpansionAlong (γ • β) e φ)
    (unramified : ∀ c, ∃ g, substXPow e g = φ (𝔮.generator Λ (.inl c)))
    {n} (respects : C.GluesConjugates n Λ (φ ∘ 𝔮.generator Λ))
    (lifts : ∀ u, R.p (β u) = monomialDisc b y u) :
    ∃ 𝔡 : R.Degeneration, 𝔡.branch = β := by
  -- The twist `ψ` expands the coordinates, the affine ones in power series `g c` in `q = X ^ e`.
  obtain ⟨τ, h⟩ := h
  let ψ := twist τ.toRingHom 1 ∘ φ ∘ 𝔮.generator Λ
  replace respects : C.GluesConjugates n Λ ψ := respects.twist τ 1
  choose g₀ g₀_eq using unramified
  let g (c) := twist τ.toRingHom 1 (g₀ c)
  have g_eq (c) : substXPow e (g c) = ψ (.inl c) := by
    ext
    simp [g, ψ, ← g₀_eq, coeff_substXPow_eq_ite, apply_ite τ]
  have regular (c) : 0 ≤ (g c).orderTop :=
    (le_orderTop_substXPow_iff (e := e)).1 (by simpa [g_eq] using respects.regular (.inl c))
  have expands (c) : HasQExpansion 1 (fun u ↦ R.coord (β u) c) (g c) := by
    have along : HasQExpansion e (fun u ↦ R.coord (γ • β u) c) (ψ (.inl c)) := h (.inl c)
    rw [← Modular.hasQExpansion_substXPow_iff (one_mul e), g_eq]
    simpa only [R.coord_smul] using along
  -- Their sums are holomorphic on the disc and extend the coordinates over the puncture.
  let disc (q j c) := LaurentSeries.eval (g (j, some c)) q
  have differentiableOn (j) : DifferentiableOn ℂ (disc · j) (Metric.ball 0 1) :=
    differentiableOn_pi.2 fun _ ↦
      differentiableOn_eval_of_zero_le_orderTop (expands _).mem_convergent (regular _)
  have extendsOverPuncture (j) : ExtendsOverPuncture (disc · j) (M.ratio C.i₀ ∘ R.point j ∘ β) :=
    ⟨(differentiableOn j).continuousOn, fun u ↦ _root_.funext fun c ↦ by
      simpa using! (expands (j, some c)).eval_qParam u⟩
  -- Their values at the centre are the constant terms, so form a degenerate pair.
  have centre : (fun j c ↦ (ψ (.inl (j, some c))).coeff 0) = disc 0 := by
    simp [disc, ← g_eq, eval_zero_right, coeff_substXPow_eq_ite]
  have degenerates : C.IsDegenerate (disc 0) := centre ▸ respects.degenerates
  -- Functions of `q` are periodic, so one turn translates `β`.
  obtain ⟨loop, vadd_one⟩ := exists_vadd_one_eq_smul lifts fun u ↦ _root_.funext fun c ↦ by
    simpa using (expands c).vadd_eq u
  -- The lift is holomorphic, because it lies over the monomial curve.
  have analytic : AnalyticOnNhd ℂ (R.p ∘ β ∘ ofComplex) upperHalfPlaneSet :=
    .congr isOpen_upperHalfPlaneSet (fun u _ ↦ analyticAt_monomialDisc (b := b) (y := y) u)
      fun u hu ↦ by simp [lifts, ofComplex_apply_of_im_pos hu]
  have isHolomorphicAt u (hu : u ∈ upperHalfPlaneSet) : R.p.IsHolomorphicAt (β ∘ ofComplex) u :=
    ⟨β.continuous.continuousAt.comp (mdifferentiableAt_ofComplex hu).continuousAt, analytic u hu⟩
  exact ⟨{ branch := β, localMonodromy := loop, disc, isHolomorphicAt, vadd_one, differentiableOn,
            extendsOverPuncture, degenerates }, rfl⟩

/-! ### Gluing along a degeneration -/

variable {𝔡 : R.Degeneration}

/-- **Monodromy describes the matching of level structures in the limit.** Let `β` be the lifted
punctured disc of the degeneration `𝔡`, and let `φ` expand the coordinates on the cover `Λ` along
`γ β`. Let `p` be the first point of the family and `p'` its `Degeneration.partner`. Say that
`g ∈ Γ` matches (`Glues`) if the functions of `Λ` at `p` and at `g p'` have the same constant terms,
when the two points meet (`C.diagonal`), or have the same series up to a rotation `X ↦ ζ X`, when
`p` tends to the boundary. Then `g` matches if and only if it is inverse, modulo the group of `Λ`,
to a quotient `ρ'(γ) ρ(λ) ^ k ρ(γ)⁻¹` of the monodromies of `p'` and `p` (`monodromyQuotient`), for
some number `k` of turns `λ` round the puncture. -/
theorem glues_iff_exists_monodromyQuotient_mem_group (h : IsExpansionAlong (γ • 𝔡.branch) e φ)
    {g : M.Γ} : Λ.Glues e (φ ∘ 𝔮.generator Λ) (g * 𝔡.toPartner) C.diagonal ↔
      ∃ k, g * 𝔡.monodromyQuotient (k, γ) ∈ Λ.group := by
  -- Gluing does not see the automorphism of the coefficients, so pass to the series `ψ` that
  -- converge.
  obtain ⟨τ, h⟩ := h
  rw [← Cover.glues_twist_iff (τ := τ) (μ := 1)]
  set ψ := twist τ.toRingHom 1 ∘ φ ∘ 𝔮.generator Λ
  have expands (j a) : HasQExpansion e (fun u ↦ Λ.value C.i₀ (R.point j (γ • 𝔡.branch u)) a)
      (ψ (.inr (j, a))) := h (.inr (j, a))
  set g' := g * 𝔡.toPartner
  let π := (Λ.twist g').1
  have group_iff {z z'} (ne : M.θ z C.i₀ ≠ 0) {k}
      (meet : 𝔡.monodromyQuotient (k, γ) • z = 𝔡.toPartner • z') :
      (∀ a, Λ.value C.i₀ z' (π a) = Λ.value C.i₀ z a) ↔
        g * 𝔡.monodromyQuotient (k, γ) ∈ Λ.group := by
    simp only [Λ.mem_group_iff ne, π, g', mul_smul, meet, ← Λ.value_smul, eq_comm]
  cases diagonal : C.diagonal
  case true =>
    -- The constant terms are the values at the centres `z j` of the two points.
    obtain ⟨z, z_ne, limit, meet⟩ := 𝔡.exists_tendsto_smul diagonal γ
    have constant (j a) : (ψ (.inr (j, a))).coeff 0 = Λ.value C.i₀ (z j) a :=
      (expands j a).coeff_zero_eq_of_tendsto
        ((Λ.continuousAt_value (z_ne j) a).tendsto.comp (limit j))
    have mem_iff (k) : Λ.Glues e ψ g' true ↔ g * 𝔡.monodromyQuotient (k, γ) ∈ Λ.group := by
      simp only [Cover.Glues, constant, ← group_iff (z_ne false) (meet k), π, eq_comm]
    exact ⟨fun glues => ⟨0, (mem_iff 0).1 glues⟩, fun ⟨k, mem⟩ => (mem_iff k).2 mem⟩
  case false =>
    -- A rotation continues the values through some number `n` of turns. The monodromy quotient with
    -- index `n` makes these turns.
    let y (u : ℍ) := R.point false (γ • 𝔡.branch u)
    have meet (n : ℕ) (u) : 𝔡.monodromyQuotient (n, γ) • y u = 𝔡.toPartner • y ((n : ℝ) +ᵥ u) := by
      simp [y, Degeneration.monodromyQuotient, Degeneration.partner, 𝔡.vadd_natCast, Lift.map_smul,
        𝔡.toPartner_eq_one, diagonal, mul_smul]
    calc Λ.Glues e ψ g' false
      _ ↔ ∃ n : ℕ, ∀ u a, Λ.value C.i₀ (y ((n : ℝ) +ᵥ u)) (π a) = Λ.value C.i₀ (y u) a :=
        Modular.exists_rescale_eq_iff_exists_vadd (expands false <| π ·) (expands false)
      _ ↔ ∃ n, g * 𝔡.monodromyQuotient (n, γ) ∈ Λ.group := by
        simp only [y, group_iff (R.θ_ne_zero false _) (meet ..), forall_const]

/-- **Gluing forces monodromy to act as Galois conjugation.** Let `β` be the lifted punctured disc
of the degeneration `𝔡`. Let `χ` expand the coordinates on the fibre product of `Λ` and `Λ'` along
`γ' β`, and let the restriction of `χ` to `Λ` be the expansion along `γ β`. Suppose that each
`g ∈ Γ` that matches the level structures in the limit of `χ` relates Galois conjugates
(`GluesConjugates`). Then each monodromy quotient for `γ` is congruent, modulo the group of `Λ`, to
one that acts on the given points as a Galois conjugation on `Λ'`. -/
theorem actsAsGaloisConjugation (deep : IsExpansionAlong (γ' • 𝔡.branch) e χ)
    (respects : C.GluesConjugates e _ (χ ∘ 𝔮.generator _))
    (h : IsExpansionAlong (γ • 𝔡.branch) e (χ.comp (IntermediateField.inclusion le).toRingHom)) :
    𝔡.ActsAsGaloisConjugation Λ Λ' γ := fun k => by
  -- A quotient `c` for `γ` glues on `Λ`, so it agrees there with a quotient `c'` for `γ'`.
  let c := 𝔡.monodromyQuotient (k, γ)
  have glues := (h.glues_iff_exists_monodromyQuotient_mem_group (g := c⁻¹)).2 ⟨k, by simp [c]⟩
  obtain ⟨k', alike⟩ : ∃ k', c⁻¹ * 𝔡.monodromyQuotient (k', γ') ∈ Λ.group :=
    deep.of_fiberProduct.glues_iff_exists_monodromyQuotient_mem_group.1 glues
  -- This `c'` glues on the fibre product, so it relates conjugates.
  let c' := 𝔡.monodromyQuotient (k', γ')
  have glues' : Cover.Glues e _ (χ ∘ 𝔮.generator _) (c'⁻¹ * 𝔡.toPartner) C.diagonal :=
    deep.glues_iff_exists_monodromyQuotient_mem_group.2 ⟨k', by simp [c']⟩
  obtain ⟨τ, conjugate⟩ := respects.exists_isConjugate _ glues'
  refine ⟨c', ⟨(k', γ'), rfl⟩, alike, τ, ?_⟩
  simpa [mul_smul, Degeneration.partner, R.point_base] using conjugate.of_fiberProduct.2

end IsExpansionAlong

/-! ### Counting the branches -/

/-- **Few branches glue conjugates.** Let `F` be the function field of the cover `Λ`. Count the
Puiseux expansions of `F` above a monomial curve that glue conjugates on `Λ × Λ'`
(`gluingBranches`). Let each be the expansion along a translate of one of the degenerations `𝔡 i`,
with `X ^ n i` as the coordinate of its disc, where `n i` divides the index `e` of the curve. If,
for each of these, the monodromy quotients of at most a proportion `1 / K` of the `γ ∈ G` are
congruent on `Λ` to ones that relate conjugates on `Λ'` (`ActsAsGaloisConjugation`), the count is at
most `|I| [F : ℚ(t)] / K`. The proportion is taken on finite quotients of `G` (`IsSparse`). -/
theorem card_gluingBranches_mul_le {I : Type} [Finite I] {𝔡 : I → R.Degeneration} {n : I → ℕ}
    (complete : ∀ φ : 𝔮.functionField (Λ.fiberProduct Λ') →+* ℂ⸨X⸩,
      IsPuiseuxBranch e b 𝓜.t φ → C.GluesConjugates e _ (φ ∘ 𝔮.generator _) →
        ∃ i, n i ∣ e ∧ ∃ γ : R.G, IsExpansionAlong (γ • (𝔡 i).branch) (n i) φ)
    (sparse : ∀ i, IsSparse K ((𝔡 i).ActsAsGaloisConjugation Λ Λ')) :
    (gluingBranches (𝔮.functionField_le_fiberProduct Λ Λ') e b).card * K ≤
      Nat.card I * Module.finrank 𝓜.baseField (𝔮.functionField Λ) := by
  -- Let `B i` consist of the expansions along a translate of `𝔡 i` such that all `γ` along which
  -- they are expansions lie in the sparse set.
  classical
  have := Fintype.ofFinite I
  set S := gluingBranches (𝔮.functionField_le_fiberProduct Λ Λ') e b
  let Along (i) (φ : 𝔮.functionField Λ →+* ℂ⸨X⸩) (γ : R.G) :=
    IsExpansionAlong (γ • (𝔡 i).branch) (n i) φ
  let B (i) := S.filter fun φ ↦
    (∃ δ, Along i φ δ) ∧ ∀ γ, Along i φ γ → (𝔡 i).ActsAsGaloisConjugation Λ Λ' γ
  have share (i) : (B i).card * K ≤ Module.finrank 𝓜.baseField (𝔮.functionField Λ) := by
    -- If `φ` has the branch `δ β`, its translate by `γ δ⁻¹` has the branch `γ β`.
    rw [← ncard_coe_finset, Finset.coe_filter]
    refine 𝔮.ncard_mul_le_finrank_of_isSparse
      (fun _ ↦ isPuiseuxBranch_of_mem_gluingBranches ∘ And.left) ?_
    rintro φ ⟨-, ⟨δ, along⟩, -⟩
    refine .of_mul_right δ⁻¹ ((sparse i).mono fun γ ⟨_, _, acts⟩ ↦ acts γ ?_)
    simpa only [Along, mul_smul, inv_smul_smul] using! along.smul (γ * δ⁻¹)
  -- A branch `χ` that glues conjugates restricts to a member of some `B i`.
  have cover : S ⊆ Finset.univ.biUnion B := fun _ mem ↦ by
    obtain ⟨χ, ⟨branch, respects⟩, rfl⟩ := mem_gluingBranches.1 mem
    obtain ⟨i, dvd, γ, deep⟩ := complete χ branch respects
    have := NeZero.mk (ne_zero_of_dvd_ne_zero (NeZero.ne e) dvd)
    exact Finset.subset_biUnion_of_mem B (Finset.mem_univ i) <| Finset.mem_filter.2
      ⟨mem, ⟨γ, deep.of_fiberProduct⟩, fun _ ↦ deep.actsAsGaloisConjugation (respects.of_dvd dvd)⟩
  grw [Finset.card_le_card cover, Finset.card_biUnion_le, Finset.sum_mul, share]
  simp

end Branches

variable (R) in
/-- **Few Puiseux expansions glue conjugates.** Let `σ r` bound the size `X` of the base and the
exponents `b` of a monomial curve. Let `F` be the function field of a cover `Λ` at any generic
member, and take further covers `Λ' j`. Consider the degenerations with an annulus that stays far
from infinity and the discriminant (`ExhaustionLE`). Along each of them, for large `j`, let at most
a proportion `1 / K` of the deck maps (`IsSparse`) have monodromy that agrees on `Λ` with a Galois
conjugation on `Λ' j` (`ActsAsGaloisConjugation`). Then for some `j` at most
`(X + 1) X [F : ℚ(t)] / K` Puiseux expansions of `F` above the curve imitate a degenerate prime on
`Λ × Λ' j` (`gluingBranches`). -/
theorem exists_card_gluingBranches_mul_le (hb : ∀ i, b i ≤ σ r) (hX : X ≤ σ r)
    {Λ' : ℕ → M.Cover} (sparse : ∀ 𝔡 : R.Degeneration, 𝔡.ExhaustionLE (σ (r + 21)) →
      ∀ᶠ j in atTop, IsSparse K (𝔡.ActsAsGaloisConjugation Λ (Λ' j))) :
    ∃ j, ∀ (𝔮 : R.GenericMember) (e) [NeZero e],
      (gluingBranches (𝔮.functionField_le_fiberProduct Λ (Λ' j)) e b).card * K ≤
        (X + 1) * X * Module.finrank 𝓜.baseField (𝔮.functionField Λ) := by
  -- At most `(X + 1) X` degenerations are needed to see all expansions that glue conjugates.
  -- For each `k ≤ X` take a generic point `y k` whose disc with the exponents `k b` is far from the
  -- discriminant `Δ`: it misses `Δ = 0`, and for `Im u < 4` the exhaustion is at most
  -- `2 ^ σ (r + 21)` (`far`). Lift the disc to `β k`, so that `R.p ∘ β k` is the disc (`lifts`).
  choose y hy far using fun k : Fin (X + 1) ↦
    exists_forall_exhaustion_le (b := k.1 • b) (𝓜.isDiscriminant.polySizeLE.mono (by small))
      𝓜.disc_ne_zero fun i ↦ σ.mul_le (k.is_le.trans hX) (hb i)
  choose β lifts using fun k ↦ R.exists_lift_monomialDisc fun u ↦ (far k u).1
  -- Translate the lifts by one deck map over the base for each coset of `G`. Keep the translates
  -- that are degenerations.
  let translate (κ : Fin (X + 1) × (_root_.deck R.p ⧸ R.group)) := κ.2.out⁻¹ • β κ.1
  have above (κ u) : R.p (translate κ u) = monomialDisc (κ.1.1 • b) (y κ.1) u :=
    (R.p.apply_smul ..).trans (lifts κ.1 u)
  let I := {κ // ∃ 𝔡 : R.Degeneration, 𝔡.branch = translate κ}
  choose 𝔡 branch_eq using fun κ : I ↦ κ.2
  have few : Nat.card I ≤ (X + 1) * X :=
    -- There are `X + 1` values of `k` and at most `X` cosets.
    (Finite.card_subtype_le _).trans (by simpa using! Nat.mul_le_mul_left (X + 1) R.degree_le)
  -- Each lies over one of the discs, so stays far from the discriminant on the strip.
  have low (κ) : (𝔡 κ).ExhaustionLE (σ (r + 21)) := fun u lt ↦ ⟨R.p.eval_discr_ne_zero _, by
    simpa only [branch_eq, above, MvPolynomial.exhaustion, ← R.eval_discr] using! (far _ u).2 lt⟩
  -- One `j` serves them all. It remains to expand each `φ` that glues along a translate of one of
  -- them; with the exponents `k b` the coordinate of the disc is `X ^ (e / k)`.
  obtain ⟨j, rare : ∀ κ, IsSparse K ((𝔡 κ).ActsAsGaloisConjugation Λ (Λ' j))⟩ :=
    (eventually_all.2 fun κ ↦ sparse _ (low κ)).exists
  refine ⟨j, fun 𝔮 e _ ↦ ?_⟩
  let order (κ : I) : ℕ := κ.1.1
  suffices complete : ∀ φ, IsPuiseuxBranch e b 𝓜.t φ →
      C.GluesConjugates e _ (φ ∘ 𝔮.generator (Λ.fiberProduct (Λ' j))) →
      ∃ κ, e / order κ ∣ e ∧ ∃ γ : R.G, IsExpansionAlong (γ • (𝔡 κ).branch) (e / order κ) φ from
    (card_gluingBranches_mul_le complete rare).trans (by grw [few])
  intro φ hφ respects
  -- On the variety, `φ` consists of series in a root `X ^ n` of `X ^ e` of an order `k ≤ X`.
  obtain ⟨k, k_le, n, _, rfl, branch, unramified⟩ := exists_ramificationIndex_le hφ
  lift k to Fin (X + 1) using Nat.lt_succ_of_le k_le
  -- It expands along some `δ⁻¹ β k`. Up to `G` this is the translate for the coset of `δ`, which is
  -- therefore a degeneration (`exists_degeneration`), so an index `κ : I`.
  obtain ⟨δ, along⟩ := exists_isExpansionAlong (hy k) (lifts k) branch
  obtain ⟨γ, out_eq⟩ := QuotientGroup.mk_out_eq_mul R.group δ
  have same : δ⁻¹ • β k = γ • translate (k, δ) := by
    simp [translate, out_eq, Subgroup.smul_def, mul_smul]
  rw [same] at along
  let κ : I := ⟨(k, δ), along.exists_degeneration unramified respects (above _)⟩
  -- Its variable is `X ^ n`, as required.
  have n_eq : k * n / order κ = n :=
    Nat.mul_div_cancel_left n (Nat.pos_of_mul_pos_right (NeZero.pos (k * n)))
  refine ⟨κ, ?_⟩
  rw [n_eq, branch_eq]
  exact ⟨dvd_mul_left .., γ, along⟩

end UniformizedModel.PairChart.FamilyThroughPair
