import New.Mixed.Descent.Arithmetic
import Lib.MixedDomain.Monodromy.AdjointPart
import New.Mixed.Dichotomy.Family
import New.Shimura.GaloisOrbit.SmallSlice

/-!
# A Galois degeneration gives a descent

This file proves the geometric half of the dichotomy (`Main`) on a mixed Shimura variety, the
quotient by a group `Γ` of integer matrices on the Lie algebra `P` of the datum. A *Galois
degeneration* at `p` (`HasGaloisDegeneration`) is a family `f` through `p` with a second
family `f'`, its *partner*, and a loop `t` around a puncture of the base. There either `f` and `f'`
meet, or `f' = f` tends to the boundary. Let `ρ` and `ρ'` be their monodromies, homomorphisms from
the fundamental group of the base to `Γ`. The quotients `c = ρ'(γ) ρ(t) ^ k ρ(γ)⁻¹`, for all loops
`γ` and all `k ≥ 0`, satisfy the linear equations of the Galois action on the level structures at
`p` (`galoisSpan`), and their span, hence the matrix algebra `A` that they generate, has small
generators in a suitable basis.

Main result (`ConstantsLE.descends_of_galoisDegeneration`): then a translate of `p` under `Γ` lies
on a *slice*, a weakly special subdomain, of positive dimension and bounded complexity inside its
special closure. A
special correspondence contracts it, like the quotient of a torus by a subtorus, so `p` descends
(`Descends`). For the proof, the `c` preserve the Mumford–Tate algebra of `p`, so
`U = {z | ad z ∈ A}` normalises it. By the theorem of the fixed part the Hodge cocharacters of `c f`
and `f'` differ by a constant modulo `U_ℂ`, so `U` or a subalgebra of it gives the slice.

Example: `p = (2, 4)` in `𝔾ₘ²` and `f z = f' z = (z, z²)`, with the puncture `z = 0`. The `c`
translate the logarithm `s ∈ W_ℂ = ℂ²` by multiples of `(1, 2)`, and by Kummer theory so does the
Galois group on the roots of `p`. Here `U` is the line through `(1, 2)` in `W`, and the slice is the
curve `y = x²`.
-/

open Matrix Set Size

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

noncomputable section

namespace PolarizedMixedDatum.ThetaTower

open UniformizedModel UniformizedModel.PairChart FamilyThroughPair Degeneration

variable {n : ℕ} {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  {M : PolarizedMixedDatum n α β} {𝒯 : M.ThetaTower} {σ : GrowthScale} {s d X Z : ℕ} {p : M.domain}

/-! ### Elements in the span of the Galois group

Call `g ∈ Γ` *Galois at level* `r` if some automorphism of `ℂ` carries `p` to `g⁻¹ p` with their
level `r` structures (`IsConjugateAtLevel`); these `g` approximate the Galois action on the level
structures at `p`. The *Galois span* (`galoisSpan p`) is the set of integer matrices `z` on `P_ℤ`
with `ψ z = 0` for each integral linear form `ψ` such that `r ∣ ψ g` whenever `g` is Galois at level
`r`. In the example it lies in the rational span of `1` and the translation by `(1, 2)`. Suppose
that each such `g` maps a vector `x` into a rational subspace modulo `r`. This is a linear condition
on `g`, so each member of the span maps `x` into that subspace. -/

section Galois

/-- **Conjugation respects the conjugates of the grading element modulo the level.** Let the
Mumford–Tate algebra of `p` contain `b = (1, 0, v, s)`. Then `b` has an integral multiple `u ≠ 0`
such that, if `q` is conjugate to `p` with its level `r` structure, the Mumford–Tate algebra of `q`
contains an integral vector congruent to `u` modulo `r`. -/
theorem exists_add_smul_mem_of_isConjugateAtLevel {b} (hb : b ∈ mumfordTateAlgebra p.1)
    (t_eq : b.t = 1) (x_eq : b.x = 0) : ∃ N ≠ (0 : ℚ), ∃ u : M.LieAlg ℤ, (↑) ∘ u = N • b ∧
      ∀ (r : ℕ) [NeZero r] τ q, 𝒯.IsConjugateAtLevel r τ p q →
        ∃ y, (↑) ∘ (u + r • y) ∈ mumfordTateAlgebra q.1 := by
  -- An isogeny `κ` takes `b` to `w`. The integer matrix `K = N κ⁻¹`, with `N = det κ`, takes `w`
  -- back to `N b`.
  obtain ⟨t, _, l, m, weight : (isogeny t (M.intTranslation l m)).lie b = .mk 1 0 0 0⟩ :=
    exists_lie_isogeny_eq_weight t_eq x_eq
  set κ := isogeny t (M.intTranslation l m)
  let K := κ.matrix.adjugate
  let N : ℚ := κ.matrix.det
  have N_ne : N ≠ 0 := by
    simpa [N, Int.cast_det, isUnit_iff_isUnit_det] using
      mulVec_injective_iff_isUnit.1 (bijective_lie_isogeny ..).1
  have inverse (c) : K.map (↑) *ᵥ κ.lie c = N • c := by
    simp [K, N, Hom.lie_apply, map_intCast_adjugate, adjugate_mul, ← Int.cast_det, smul_mulVec]
  let w : M.LieAlg ℤ := .mk 1 0 0 0
  have multiple : (↑) ∘ (K *ᵥ w) = N • b := by
    simp [w, intCast_comp_mulVec, ← inverse, weight]
  refine ⟨N, N_ne, K *ᵥ w, multiple, fun r _ τ q level => ?_⟩
  -- The algebra of `κ p` holds `w`, and `κ p / r` is conjugate to `κ q / r`. So that of `κ q` holds
  -- some `w + r y`.
  have fix : τ 𝒯.pureTower.ζ = 𝒯.pureTower.ζ :=
    𝒯.pureTower.map_ζ_of_marking level.pure.choose_spec.1
  have w_mem : LieAlg.mk 1 0 0 0 ∈ mumfordTateAlgebra (κ p) :=
    κ.mumfordTateAlgebra_apply.ge ⟨b, hb, weight⟩
  obtain ⟨y, near⟩ : ∃ y, (↑) ∘ (w + r • y) ∈ mumfordTateAlgebra (κ q) :=
    exists_weight_add_smul_mem fix (level.isConjugate_isogeny t l m) w_mem
  -- It is the image of a vector `c` of the algebra of `q`, and `K` takes it back to `N c`.
  obtain ⟨c, hc, image : κ.lie c = (↑) ∘ (w + r • y)⟩ := κ.mumfordTateAlgebra_apply.le near
  have back : (↑) ∘ (K *ᵥ w + r • K *ᵥ y) = N • c := by
    rw [← mulVec_smul, ← mulVec_add, intCast_comp_mulVec, ← image, inverse]
  exact ⟨K *ᵥ y, mem_of_eq_of_mem back (Submodule.smul_mem _ N hc)⟩

/-- **The Galois action on division points respects Mumford–Tate algebras.** A matrix `z` in the
Galois span of `p` (`galoisSpan`) maps each vector `b` of the Mumford–Tate algebra of `p` without
component in `𝔢` into this algebra. -/
theorem mulVec_mem_mumfordTateAlgebra_of_mem_galoisSpan {z} (mem : z ∈ 𝒯.levelLattice.galoisSpan p)
    {b} (hb : b ∈ mumfordTateAlgebra p.1) (x_eq : b.x = 0) :
    z.map (↑) *ᵥ b ∈ mumfordTateAlgebra p.1 := by
  -- The vectors with coefficient `1` at `w` span this part: add a multiple of one of them, `b₀`.
  let U := mumfordTateAlgebra p.1
  wlog t_eq : b.t = 1 generalizing b
  · obtain ⟨v, s, base⟩ := exists_conj_weight_mem (mem_specialSubdomain_mumfordTateAlgebra p.2)
    set b₀ : M.LieAlg ℚ := .mk 1 0 v s
    have at_base : z.map (↑) *ᵥ b₀ ∈ U := this base rfl rfl
    have sum : z.map (↑) *ᵥ (b + (1 - b.t) • b₀) ∈ U :=
      this (add_mem hb (U.smul_mem _ base)) (by simp [b₀, x_eq]) (by simp [b₀])
    rwa [mulVec_add, mulVec_smul, add_mem_cancel_right (U.smul_mem _ at_base)] at sum
  -- Replace `b` by an integral multiple `u` that conjugation respects.
  obtain ⟨N, N_ne, u, multiple : (↑) ∘ u = N • b, respects⟩ :=
    𝒯.exists_add_smul_mem_of_isConjugateAtLevel hb t_eq x_eq
  suffices (↑) ∘ (z *ᵥ u) ∈ U.toSubmodule by
    rwa [intCast_comp_mulVec, multiple, mulVec_smul, Submodule.smul_mem_iff _ N_ne] at this
  -- Let `g⁻¹ p` be conjugate to `p` at level `r`, and `A` the matrix of `g`; we need a vector of
  -- `U` congruent to `A u`. Move a vector `u + r y` of the algebra of `g⁻¹ p` to `p` by `A`.
  refine LevelLattice.mulVec_mem_of_mem_galoisSpan mem
    fun r _ τ g (level : 𝒯.IsConjugateAtLevel r τ p (g⁻¹ • p)) => ?_
  obtain ⟨y, near⟩ : ∃ y, (↑) ∘ (u + r • y) ∈ mumfordTateAlgebra (g.1⁻¹ • p.1) :=
    respects r τ (g⁻¹ • p) level
  let A := 𝒯.levelLattice.φ g
  have image : (↑) ∘ (A *ᵥ u + r • A *ᵥ y) ∈ mumfordTateAlgebra (g.1 • g.1⁻¹ • p.1) := by
    rw [← mulVec_smul, ← mulVec_add, intCast_comp_mulVec]
    exact g.1.toHom.mumfordTateAlgebra_apply.ge ⟨_, near, rfl⟩
  exact ⟨A *ᵥ y, by rwa [smul_inv_smul] at image⟩

variable {c : 𝒯.Γ} (mem : M.adjointRep ℤ c ∈ 𝒯.levelLattice.galoisSpan p)
include mem

/-- Let the matrix of `c ∈ Γ` on `P_ℤ` lie in the Galois span of `p` (`galoisSpan`). Then its block
`c.γ` on the Lie algebra `𝔢` of the hermitian domain keeps each rational subalgebra `H` of `𝔢` with
`[y, H] ⊆ H_ℝ`, where `y` is the point below `p`. -/
theorem γ_smul_le_of_mem_galoisSpan {H} (stable : M.pure.IsNormalisedSubalgebra H p.1.y) :
    c.1.γ • H ≤ H := by
  -- Regard an integral vector `x` of `H` as a vector `z` of `P`. On components in `𝔢` the action
  -- of `g` is that of `g.γ`.
  refine Submodule.map_le_of_forall_intCast_mem fun x hx => ?_
  let z : M.LieAlg ℤ := .mk 0 x 0 0
  have acts (g : M.Aut) : LieAlg.x (M.adjointRep ℤ g *ᵥ z) = g.γ.1.1 *ᵥ x :=
    (adjointRep_mulVec_degree_zero g z).2
  rw [← acts]
  -- Let `g⁻¹ p` be conjugate to `p` at level `r`. It lies over `g.γ⁻¹ y`, so modulo `r` the vector
  -- `g z` has its component in `H`.
  refine LevelLattice.mulVec_mem_of_mem_galoisSpan (U := H.comap LieAlg.x) mem
    fun r _ τ g level => ?_
  obtain ⟨e, near : Int.cast ∘ (g.1.γ.1.1 *ᵥ x + r • e) ∈ H⟩ :=
    𝒯.pureTower.exists_mulVec_add_smul_mem_of_isConjugateAtLevel stable
      (g := ⟨g.1.γ, γ_mem_pure g.2⟩) level.pure hx
  exact ⟨LieAlg.mk 0 e 0 0, by rwa [← acts] at near⟩

/-- If the matrix of `c` lies in the Galois span of `p` (`galoisSpan`), then `c p` lies on the least
special subdomain through `p`. -/
theorem smul_mem_specialSubdomain_of_mem_galoisSpan :
    c.1 • p.1 ∈ specialSubdomain (mumfordTateAlgebra p.1) := by
  set U := mumfordTateAlgebra p.1
  have hp : p.1 ∈ specialSubdomain U := mem_specialSubdomain_mumfordTateAlgebra p.2
  obtain ⟨-, y_mem : p.1.y ∈ (purePart U).realSpan,
      grading_mem : p.1.deligneGrading ∈ U.complexSpan⟩ :=
    mem_specialSubdomain_iff.1 hp
  refine mem_specialSubdomain_iff.2 ⟨(c • p).2, ?_, ?_⟩
  · -- The element `c` keeps the part of `U` in `𝔢`, whose real span holds the point `y` below
    -- `p`.
    have keeps : c.1.γ • purePart U ≤ purePart U :=
      γ_smul_le_of_mem_galoisSpan mem (isNormalizedBy_of_mem_specialSubdomain hp).purePart
    exact Submodule.piBaseChange_mono keeps
      (HermitianDatum.smul_mem_realSpan_smul_iff.2 y_mem)
  -- It also keeps the part of `U` in `ℚ w ⊕ V ⊕ W`, which holds the rational components of the
  -- grading at `p`.
  let φ := c.1.toHom
  have image : φ.complex p.1.deligneGrading = (c.1 • p.1).deligneGrading :=
    c.1.deligneGrading_smul.symm
  -- For each linear map `ℓ : ℂ → ℚ`, the component `ℓ (c w_p) = c (ℓ w_p)` lies in `U`.
  rw [Submodule.mem_piBaseChange_iff_forall_comp_mem] at grading_mem ⊢
  intro ℓ
  rw [← image, φ.map_complex]
  exact mulVec_mem_mumfordTateAlgebra_of_mem_galoisSpan mem (grading_mem ℓ) (by simp)

end Galois

/-! ### The subalgebra of a degenerating branch

The letters are those of `Family`. The family `R` of pairs of points passes through the pair `x`,
with `p = x false`. It lives on the universal cover `R.Y` of an open part of the base `𝓜`, a
variety of dimension `d` whose degree and height the number `X` bounds and on which the pair
satisfies no further equation of size `Z`, and `f = R.point false`. The branch `𝔡`
is the lift of a punctured disc of the base, along which either the two points meet in the quotient
(`C.diagonal`) or the first tends to the boundary. The partner `f' = 𝔡.partner` is, in the first
case, the translate of the second point with the same limit, and in the second case `f` itself. The
element `𝔡.turn` is `ρ(t)`, and `𝔡.monodromyQuotient i` is `c`. Bounds are terms of a growth scale
`σ` (`GrowthScale`): `σ s` bounds entries of vectors and `σ.dim s ≤ σ s` bounds ranks. The index `s`
counts steps of the scale and is no congruence level. -/

section Branch

variable {x : Bool → M.domain} {C : 𝒯.uniformizedModel.PairChart x}
    {𝓜 : SmallVarietyThrough (C.affinePoint x) d X Z}
  {R : C.FamilyThroughPair 𝓜} (𝔡 : R.Degeneration)

/-- The rational Lie subalgebra of the `z ∈ P` with `ad z` in the matrix algebra generated by the
elements `Degeneration.monodromyQuotient` of `Γ`. These are the `ρ'(γ) ρ(t) ^ k ρ(γ)⁻¹`, where `ρ`
and `ρ'` are the monodromies of the first point of the family and of its partner, and `t` is the
loop around the puncture. It stands for the Lie algebra of the Zariski closure of the group that
they generate, and gives the direction of a weakly special subdomain. -/
abbrev monodromySubalgebra : LieSubalgebra ℚ (M.LieAlg ℚ) :=
  adjointLieSubalgebra ((↑) ∘ 𝔡.monodromyQuotient)

/-- **Theorem of the fixed part for a pair of period maps.** Let `f` be the first point of the
family of pairs, moved by one of the monodromy quotients, and `f'` (`partner`) the point compared
with it: the `Γ`-translate of the second point with the same limit along the punctured disc or, at
the boundary, the first point. The difference `μ (f' q) - μ (f q)` of their Hodge cocharacters does
not depend on the member `q` of the family, modulo the complex span of `monodromySubalgebra 𝔡`. -/
theorem sub_sub_mem_monodromySubalgebra (i) (q q' : R.Y) :
    (𝔡.partner q).1.μ - (𝔡.monodromyQuotient i • R.point false q).1.μ -
      ((𝔡.partner q').1.μ - (𝔡.monodromyQuotient i • R.point false q').1.μ) ∈
      (monodromySubalgebra 𝔡).complexSpan := by
  -- It is constant modulo the quotients of the two monodromies, which lie in the generated algebra.
  let f := periodMap ((R.point false).smul (𝔡.monodromyQuotient i))
  let f' := periodMap 𝔡.partner
  have constant := f.adMatrix_mul_sub_mul_mem_span f' 1 q q'
  simp only [mul_one, one_mul, ← map_sub] at constant
  rw [mem_complexSpan_adjointLieSubalgebra_iff, sub_sub_sub_comm]
  exact 𝔡.span_quotients_le ((M.adjointRep ℂ).comp 𝒯.Γ.subtype) i constant

/-- Let the local monodromy act trivially on the hermitian domain, as it does if the two points of
the family meet. Then the subalgebra `U = monodromySubalgebra 𝔡` defines a weakly special subdomain
through `p = x false` that is not a point: the Hodge cocharacter `μ p` normalises `U_ℂ`, and some
`q ≠ p` has `μ q - μ p ∈ U_ℂ` (`slice`). -/
theorem isNormalizedBy_monodromySubalgebra (trivial : 𝔡.turn.1.γ = 1) :
    IsNormalizedBy (monodromySubalgebra 𝔡) (x false).1 ∧
      ∃ q ∈ slice (monodromySubalgebra 𝔡) (x false).1, q ≠ x false := by
  -- We show that `μ` agrees modulo `U_ℂ` at `p`, at some `q ≠ p` and at `c p` for each quotient
  -- `c`.
  let Uℂ := (monodromySubalgebra 𝔡).complexSpan
  let μ (y : M.domain) := y.1.μ
  -- At the boundary the turn is a translation by a vector of `W`, other than `1`. Then a quotient
  -- `c`, a conjugate of its power, is one too, so `ad (μ (c p) - μ p) = c - 1` lies in the algebra
  -- of the quotients.
  have toric (boundary : ¬ C.diagonal) : 𝔡.turn ≠ 1 ∧
      ∀ i, μ (𝔡.monodromyQuotient i • x false) - μ (x false) ∈ Uℂ := by
    obtain ⟨ne, m, turn_eq : 𝔡.turn.1 = M.intTranslation 0 m⟩ :=
      exists_turn_eq_translation trivial boundary
    refine ⟨ne, fun (k, γ) => ?_⟩
    set c := 𝔡.monodromyQuotient (k, γ)
    have c_eq : c.1 = M.intTranslation 0 (k • m) := by
      simp [c, 𝔡.monodromyQuotient_eq boundary, turn_eq, conj_translation_zero_pow]
    have moved : M.adMatrix ℂ (μ (c • x false) - μ (x false)) = M.adjointRep ℂ c - 1 := by
      simpa [μ, c_eq] using adMatrix_μ_translation_smul_sub (k • m) (x false).1
    rw [mem_complexSpan_adjointLieSubalgebra_iff, moved]
    exact sub_mem (Algebra.subset_adjoin ⟨(k, γ), rfl⟩) (one_mem _)
  -- If the points meet, use the theorem of the fixed part as for pure families.
  obtain ⟨⟨q, ne : q ≠ x false, sub_mem : μ q - μ (x false) ∈ Uℂ⟩,
      moved : ∀ i, μ (𝔡.monodromyQuotient i • x false) - μ (x false) ∈ Uℂ⟩ :=
    𝔡.exists_sub_mem_and_smul_sub_mem Uℂ.isClosed_of_finiteDimensional (K := μ) (by fun_prop)
      (constant := sub_sub_mem_monodromySubalgebra 𝔡) toric
  -- The quotients are the automorphisms that define `U`.
  exact ⟨isNormalizedBy_adjointLieSubalgebra (x false).2 moved, q, ⟨q.2, sub_mem⟩,
    Subtype.coe_ne_coe.2 ne⟩

/-- Let the first point of the family, which passes through `p = x false`, leave the domain at the
puncture (`¬ C.diagonal`). Then `U = monodromySubalgebra 𝔡` is an ideal of a rational subalgebra `E`
whose complex span the Hodge cocharacter `μ p` normalises. -/
theorem exists_monodromySubalgebra_le_and_le_normalizer (boundary : ¬ C.diagonal) :
    ∃ E, IsNormalizedBy E (x false).1 ∧ monodromySubalgebra 𝔡 ≤ E ∧
      E ≤ (monodromySubalgebra 𝔡).normalizer := by
  -- Take for `E` the subalgebra of the whole monodromy group of the first point `f`.
  let f := periodMap (R.point false)
  let E := adjointLieSubalgebra f.ρ
  have ρ_eq (γ) : f.ρ γ = (R.point false).monodromy γ := rfl
  have hodge : IsNormalizedBy E (x false).1 := by
    simpa [f, R.point_base] using f.isNormalizedBy_adjointLieSubalgebra R.basePoint
  -- The quotients, conjugates of powers of the turn, lie in this group.
  have le : monodromySubalgebra 𝔡 ≤ E := fun _ mem => by
    refine Algebra.adjoin_mono (range_subset_iff.2 fun ⟨k, γ⟩ => ?_) mem
    use γ * 𝔡.localMonodromy ^ k * γ⁻¹
    simp [ρ_eq, 𝔡.monodromyQuotient_eq boundary]
  -- The group permutes them by conjugation, `γ` taking the index `δ` to `γ δ`. So it preserves `U`.
  refine ⟨E, hodge, le, adjointLieSubalgebra_le_normalizer fun γ =>
    map_adjointLieSubalgebra_le fun ⟨k, δ⟩ => ⟨(k, γ * δ), ?_⟩⟩
  simp [ρ_eq, 𝔡.monodromyQuotient_eq boundary, mul_assoc]

/-- Let the first point of the family leave the domain at the puncture (`¬ C.diagonal`), and let `y`
be the point of the hermitian domain `X` below `x false`. Then the monodromy `𝔡.turn` around the
puncture moves `y` within `X ∩ (y + H_ℝ)`, where `H` is the graded part of `monodromySubalgebra 𝔡`
in the Lie algebra `𝔢` of `X`. So this slice is not a point unless the turn fixes `y`. -/
theorem turn_smul_mem_slice_purePart (boundary : ¬ C.diagonal) :
    (𝔡.turn • x false).1.y ∈ M.pure.slice (purePart (monodromySubalgebra 𝔡)) (x false).1.y := by
  let f := periodMap (R.point false)
  let t := 𝔡.localMonodromy
  -- The partner is the first point `f`, and one of the quotients acts as the loop `t`.
  have self (q) : 𝔡.partner q = f q := by simp [f, 𝔡.partner_eq boundary]
  have moved (q) : (𝔡.monodromyQuotient (1, 1) • R.point false q).1 = f (t • q) := by
    simp [f, t, monodromyQuotient, Lift.map_smul]
  -- So `t` changes `μ ∘ f` by a constant modulo `U`: the theorem of the fixed part, regrouped.
  have constant (q q') : (f (t • q)).μ - (f q).μ - ((f (t • q')).μ - (f q').μ) ∈
      (monodromySubalgebra 𝔡).complexSpan := by
    convert sub_sub_mem_monodromySubalgebra 𝔡 (1, 1) q' q using 1
    simp only [self, moved]
    abel
  -- At the base point `q` we have `x false = f q`, and the turn takes it to `f (t • q)`.
  rw [← R.point_base, ← Lift.map_smul]
  exact f.smul_mem_slice_purePart constant R.basePoint

/-- **A degeneration gives a small weakly special subdomain.** The subalgebra
`U = monodromySubalgebra 𝔡` contains one, `V`, that defines a weakly special subdomain through
`p = x false` other than a point: `μ p` normalises `V_ℂ`, and some `q ≠ p` has `μ q - μ p ∈ V_ℂ`
(`slice`). Its size is bounded after a morphism `φ`, in use a change of basis. If `σ.dim s` bounds
the size of `M` (`SizeLE`) and `φ U` has integer generators with entries at most
`σ s`, then `φ V` has such generators at most `σ (s + 10 dim P)`. -/
theorem exists_small_slice_le_monodromySubalgebra (size : M.SizeLE (σ.dim s)) {φ : M.Hom M}
    (small : ((monodromySubalgebra 𝔡).map φ.lie).SpanSizeLE (σ s)) :
    ∃ V ≤ monodromySubalgebra 𝔡, IsNormalizedBy V (x false).1 ∧
      (V.map φ.lie).SpanSizeLE (σ (s + 10 * Fintype.card M.Index)) ∧
        ∃ q ∈ slice V (x false).1, q ≠ x false := by
  -- If the turn acts trivially on the hermitian domain, then `U` itself will do.
  by_cases trivial : 𝔡.turn.1.γ = 1
  · obtain ⟨stable, moves⟩ := isNormalizedBy_monodromySubalgebra 𝔡 trivial
    exact ⟨_, le_rfl, stable, small.mono (by small), moves⟩
  -- Otherwise we are at the boundary, where `U` is an ideal. Take the last term of its derived
  -- series. Its slice has a point `q` over the image under the turn of the point below `p`. The
  -- pure group acts freely, so `q ≠ p`.
  have boundary : ¬ C.diagonal := fun diagonal => trivial (by simp [𝔡.turn_eq_one diagonal])
  obtain ⟨E, hE, le, ideal⟩ := exists_monodromySubalgebra_le_and_le_normalizer 𝔡 boundary
  obtain ⟨V, V_le, stable, V_small, covers⟩ :=
    hE.exists_small_isNormalizedBy_le_of_ideal le ideal size small
  obtain ⟨q, mem, y_eq : q.y = (𝔡.turn • x false).1.y⟩ :=
    covers (turn_smul_mem_slice_purePart 𝔡 boundary)
  have dim_le : Module.finrank ℚ (monodromySubalgebra 𝔡) ≤ Fintype.card M.Index :=
    (Submodule.finrank_le _).trans_eq (Module.finrank_fintype_fun_eq_card ℚ)
  refine ⟨V, V_le, stable, V_small.mono (σ.mono (by omega)), q, mem, fun eq => trivial ?_⟩
  have fixed : (𝔡.turn • x false).1.y = (x false).1.y := by rwa [eq, eq_comm] at y_eq
  exact (𝒯.γ_eq_one_of_y_smul_eq 𝔡.turn.2 (x false).2 fixed).1

/-- **Small monodromy gives a subalgebra that is small in a suitable basis.** Let the span of the
monodromy quotients of the branch `𝔡`, hence the algebra `A` that they generate, have, after
conjugation by an element of `Γ`, integral generators with entries at most `σ s`, a term of a fast
growing sequence (`HasSmallMonodromy`). Let `σ.dim s` bound `(dim P)²` and the size of `M`
(`SizeLE`). Then an element of `Γ` maps `U = {z | ad z ∈ A}` (`monodromySubalgebra`) onto a span of
integer vectors with entries at most `σ (s + 17)`. -/
theorem exists_spanSizeLE_monodromySubalgebra (size : M.SizeLE (σ.dim s))
    (sq_le : Fintype.card M.Index * Fintype.card M.Index ≤ σ.dim s)
    (generators : 𝔡.HasSmallMonodromy 𝒯.levelLattice (σ s)) :
    ∃ a ∈ 𝒯.Γ, ((monodromySubalgebra 𝔡).map a.toHom.lie).SpanSizeLE (σ (s + 17)) := by
  -- The subalgebra `U` is the preimage of `A` under `ad`, the solution space of a linear system.
  -- Its data are small at the level `s + 5`: the generators of `A`, the structure constants, and
  -- the number of matrix entries.
  have card_le : Fintype.card (M.Index × M.Index) ≤ σ.dim (s + 5) :=
    σ.le_dim_of_level_le (by rwa [Fintype.card_prod]) le_self_add
  -- An admitted change of basis `g` is the matrix of some `a ∈ Γ`, so it respects the bracket.
  have respects : ∀ g ∈ 𝒯.levelLattice.frames, ∀ z,
      g.1.map (↑) * M.adMatrix ℚ z = M.adMatrix ℚ (g • z) * g.1.map (↑) :=
    forall_mem_image.2 fun a _ => mul_adMatrix a.toHom.lie.map_lie
  -- Solving the system in a suitable basis `g` costs `12` levels.
  obtain ⟨g, hg, small⟩ : ∃ g ∈ 𝒯.levelLattice.frames,
      (g • (monodromySubalgebra 𝔡).toSubmodule).SpanSizeLE (σ (s + 5 + 12)) :=
    (generators.mono (σ.mono le_self_add)).exists_spanSizeLE size.natAbs_adMatrix_single_le
      card_le (ad := M.adMatrix ℚ) adMatrix_eq_sum respects
  obtain ⟨a, ha, rfl⟩ := hg
  exact ⟨a, ha, small⟩

end Branch

/-- **A point with a Galois degeneration descends.** Let a degenerating family of pairs pass through
`p` whose monodromy quotients imitate the Galois group of `p` and have a span with integral
generators at most `σ s` (`HasGaloisDegeneration`; `σ` is a fast growing sequence). Then `p`
descends (`Descends`): up to Galois conjugation, a special correspondence of complexity
(`SpanSizeLE`) at most `σ (s + 17 + 10 dim P + 230)` contracts directions in the special closure
of `p` and so lowers its dimension. Here `σ.dim s` bounds `(dim P)²` and the constants
(`ConstantsLE`) of the model `𝒯` and of the model that receives the image of `p`. The summand
`17` comes from the monodromy subalgebra, `10 dim P` from its derived series and `230` from the
contraction. -/
theorem ConstantsLE.descends_of_galoisDegeneration (bounded : 𝒯.ConstantsLE (σ.dim s))
    (sq_le : Fintype.card M.Index * Fintype.card M.Index ≤ σ.dim s)
    (link : 𝒯.levelLattice.HasGaloisDegeneration p (σ s))
    (bounded' : 𝒯.centralQuotientTower.ConstantsLE (σ.dim s)) :
    𝒯.Descends p.1 (σ (s + 17 + 10 * Fintype.card M.Index + 230)) := by
  -- The subalgebra `U` of the degeneration normalises `mt p`, as `c (mt p) = mt (c p) ⊆ mt p` for
  -- each quotient `c`. A translate `φ U` is small.
  obtain ⟨𝔡, start, generators, spans⟩ := link
  let U := monodromySubalgebra 𝔡
  have normalizes : U ≤ (mumfordTateAlgebra p.1).normalizer :=
    adjointLieSubalgebra_le_normalizer fun i => (Hom.mumfordTateAlgebra_apply _).ge.trans
      (mumfordTateAlgebra_le (smul_mem_specialSubdomain_of_mem_galoisSpan (spans i)))
  obtain ⟨a, ha, small : (U.map a.toHom.lie).SpanSizeLE (σ (s + 17))⟩ :=
    exists_spanSizeLE_monodromySubalgebra 𝔡 bounded.datum sq_le generators
  set φ := a.toHom
  -- It contains a subalgebra `V` normalised by `p` whose slice has a second point `x`, and `φ V` is
  -- small.
  set t := s + 17 + 10 * Fintype.card M.Index
  obtain ⟨V, le : V ≤ U, stable, V_small : (V.map φ.lie).SpanSizeLE (σ t), x, mem, ne⟩ :=
    exists_small_slice_le_monodromySubalgebra 𝔡 (bounded.datum.mono (by small)) small
  rw [start] at stable mem ne
  -- As `φ V` normalises `mt (φ p)`, its slice lies in the least special subdomain. Contract it.
  have moved : V.map φ.lie ≤ (mumfordTateAlgebra (φ p.1)).normalizer := by
    rw [φ.mumfordTateAlgebra_apply]
    exact (LieSubalgebra.gc_map_comap.monotone_l (le.trans normalizes)).trans φ.map_normalizer_le
  have inside : IsSliceInClosure (V.map φ.lie) (φ p.1) :=
    (stable.map φ).isSliceInClosure_of_le_normalizer moved
  have le_t : σ.dim s ≤ σ.dim t := σ.dim_mono (by omega)
  obtain ⟨q, descent, contracts : specialDim q + sliceDim _ ≤ specialDim (φ p.1)⟩ :=
    (bounded.mono le_t).exists_descendsTo_of_isSliceInClosure (bounded'.mono le_t) inside V_small
  -- The slice is not a point, so the dimension drops. Translate back from `φ p` to `p`.
  have pos : sliceDim (V.map φ.lie) ≠ 0 := fun zero => (MulAction.injective a).ne ne
    (((stable.map φ).sliceDim_eq_zero_iff.1 zero).le (φ.mapsTo_slice mem))
  have descends : 𝒯.Descends (φ p.1) (σ (t + 230)) := ⟨q, descent, by omega⟩
  simpa [φ, Aut.toHom] using descends.smul (inv_mem ha)

end PolarizedMixedDatum.ThetaTower
