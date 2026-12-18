import Mathlib

/-!
# Smooth actions extend along dense homomorphisms

This file extends an action of a group on a ring to a completion of the group, as one passes from
rational to adelic Hecke operators. A group `G` acts on a semiring `R` by automorphisms, and
`ι : G →* A` is a homomorphism with dense image to a topological group. The action is *smooth* if
each `x : R` is fixed by all `g` with `ι g` in some neighbourhood of `1`.

For a smooth action and a point `a` of `A`, the element `g • x` is the same for all `g` with `ι g`
close enough to `a`, because the quotient of two such `g` has image close to `1`. Such a limit of
automorphisms is a ring homomorphism (`exists_ringHom_eventually_smul_eq`), and these homomorphisms
are an action of `A` with locally constant orbit maps (`MonoidHom.exists_extension_of_smooth`). It
gives the action of the adelic Hecke group on the ring of algebraic automorphic forms in
`Lib.Automorphic.Tower.Ring`.
-/

open Filter Topology

/-- Let a monoid act on a semiring, and let `g • x` be eventually constant along a filter for each
`x`. Then the limit is a ring homomorphism. -/
theorem exists_ringHom_eventually_smul_eq {G R : Type*} [Monoid G] [Semiring R]
    [MulSemiringAction G R] {l : Filter G} [l.NeBot]
    (constant : ∀ x : R, ∃ y, ∀ᶠ g in l, g • x = y) :
    ∃ f : R →+* R, ∀ x, ∀ᶠ g in l, g • x = f x := by
  -- It is a pointwise limit of homomorphisms, for the discrete topology on `R`.
  choose f limit using constant
  let : TopologicalSpace R := ⊥
  have := discreteTopology_bot R
  have pointwise : Tendsto (fun g x ↦ MulSemiringAction.toRingHom G R g x) l (𝓝 f) := by
    simpa [tendsto_pi_nhds] using limit
  exact ⟨{ monoidHomOfTendsto f _ pointwise, addMonoidHomOfTendsto f _ pointwise with }, limit⟩

namespace MonoidHom

variable {G A R : Type*} [Group G] [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
  [Semiring R] [MulSemiringAction G R] (ι : G →* A)

/-- If `ι g` tends to `a` and `ι g'` tends to `b`, then `ι (g * g')` tends to `a * b`. -/
theorem tendsto_mul_comap_nhds (a b : A) :
    Tendsto (fun g : G × G ↦ g.1 * g.2) ((𝓝 a).comap ι ×ˢ (𝓝 b).comap ι)
      ((𝓝 (a * b)).comap ι) := by
  simpa only [tendsto_comap_iff, Function.comp_def, map_mul] using
    (tendsto_comap.comp tendsto_fst).mul (tendsto_comap.comp tendsto_snd)

/-- **A smooth action extends along a homomorphism with dense image.** If each element of `R` is
fixed by all `g` with `ι g` close enough to `1` (`smooth`), then `A` has an action `ρ` on `R` in
which `ι g` acts as `g`, and `ρ a x` is locally constant in `a`. -/
theorem exists_extension_of_smooth (dense : DenseRange ι)
    (smooth : ∀ x : R, ∀ᶠ g in (𝓝 1).comap ι, g • x = x) :
    ∃ ρ : A →* R →+* R, (∀ g x, ρ (ι g) x = g • x) ∧ ∀ x, IsLocallyConstant (ρ · x) := by
  -- Let `a` act on `x` as do all `g` with `ι g` close to `a`. There are such `g`, by density.
  have (a : A) : ((𝓝 a).comap ι).NeBot :=
    comap_neBot_iff_frequently.2 (mem_closure_iff_frequently.1 (dense a))
  -- They act alike: if `ι g` is close to `a⁻¹` and `ι g'` to `a`, then `g g'` fixes `x`.
  have constant (a) (x : R) : ∃ y, ∀ᶠ g in (𝓝 a).comap ι, g • x = y := by
    have quotient : ∀ᶠ g in (𝓝 a⁻¹).comap ι ×ˢ (𝓝 a).comap ι, (g.1 * g.2) • x = x :=
      (ι.tendsto_mul_comap_nhds _ _).eventually (p := (· • x = x)) (by simpa using smooth x)
    obtain ⟨g, hg⟩ := quotient.curry.exists
    exact ⟨g⁻¹ • x, hg.mono fun g' eq ↦ by rw [eq_inv_smul_iff, ← mul_smul, eq]⟩
  choose ρ limit using fun a ↦ exists_ringHom_eventually_smul_eq (constant a)
  have extension (g x) : ρ (ι g) x = g • x :=
    ((eventually_comap.1 (limit (ι g) x)).self_of_nhds g rfl).symm
  -- The law of an action is checked on elements of `G` with images close enough to `a` and `b`.
  have mul (a b x) : ρ (a * b) x = ρ a (ρ b x) := by
    obtain ⟨⟨g, h⟩, product, left, right⟩ :=
      (((ι.tendsto_mul_comap_nhds a b).eventually (limit (a * b) x)).and
        ((limit a (ρ b x)).prod_mk (limit b x))).exists
    rw [← product, mul_smul, right, left]
  have one : ρ 1 = 1 := RingHom.ext (by simpa using extension 1)
  refine ⟨⟨⟨ρ, one⟩, fun a b ↦ RingHom.ext (mul a b)⟩, extension,
    fun x ↦ (IsLocallyConstant.iff_eventually_eq _).2 fun a ↦ ?_⟩
  -- If `b` is close to `a`, some `ι g` is close enough to both.
  filter_upwards [(eventually_comap.1 (limit a x)).eventually_nhds] with b near
  obtain ⟨g, at_a, at_b⟩ := ((eventually_comap.2 near).and (limit b x)).exists
  exact at_b.symm.trans at_a

end MonoidHom
