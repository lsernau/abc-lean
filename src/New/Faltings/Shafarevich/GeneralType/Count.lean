import New.Faltings.Shafarevich.GeneralType.SmallModel

/-!
# Counting birational classes of varieties of general type with good reduction

This file proves the counting half of the effective Shafarevich theorem for varieties of general
type, which `Main` states. Let `K` be a number field and `S` a finite set of primes; the conductor
`cond S` and the scale `σ` are as in the glossary of `GaloisDescent`. A variety in `ℙ^(N-1)` is
given by its homogeneous ideal `I`, and `IsGenericZero I x` says that `x` is a generic point of
it. Consider the smooth geometrically integral varieties of general type and dimension `n` that are
cut out in degree `d` (`IsSmoothVariety`) and have smooth reduction at each `v ∉ S` after a linear
change of coordinates that may depend on `v` (`HasSmoothReduction`). By
`exists_finset_birational_card_le_exp_cond` they lie in at most `exp (κ * cond S)` birational
classes over `K`, where `κ` is a power of `2 [K : ℚ]` whose exponent depends only on `N` and `d`.

By `exists_isBoundedHypersurfaceModel` (`SmallModel`) each function field is that of a hypersurface
`χ = 0` of bounded degree, with coefficients of height linear in `cond S`. The polynomial `χ`
determines the field, and Northcott's theorem with a count (`northcott_mvPolynomial`) bounds the
logarithm of the number of such `χ` by a multiple of `cond S`.
-/

open NumberField IsDedekindDomain FunctionField Module IntermediateField Set Size MvPolynomial
open ProjectiveIdeal

namespace Shafarevich

/-- Two varieties are birational if their function fields have generators `t` and `t'` that satisfy
the same polynomial equations. Here `Birational I J` says that one field over `K` is the function
field of both: it holds generic points of `I` and of `J`, and the ratios of each generate it. -/
theorem birational_of_forall_aeval_eq_zero_iff {K R R' : Type} [Field K] [Field R] [Field R']
    [Algebra K R] [Algebra K R'] {N m : ℕ} {I J : Ideal (MvPolynomial (Fin N) K)} {x : Fin N → R}
    {x' : Fin N → R'} (hx : IsGenericZero I x) (hx' : IsGenericZero J x') {t : Fin m → R}
    {t' : Fin m → R'} (top : adjoin K (range t) = ⊤) (top' : adjoin K (range t') = ⊤)
    (same : ∀ Q : MvPolynomial _ K, aeval t Q = 0 ↔ aeval t' Q = 0) : Birational I J := by
  -- An isomorphism `f` sends `t` to `t'`, and `x` to a generic point in `R'`.
  obtain ⟨f, rfl⟩ :=
    SpecializesOver.exists_algHom_comp_eq (fun Q ↦ (same Q).1) (fun Q ↦ (same Q).2) top
  have onto : adjoin K (range f) = ⊤ :=
    eq_top_mono (adjoin.mono _ _ _ (range_comp_subset_range t f)) top'
  have birational : IsBirationalSystem K (range (f ∘ x)) := by
    rw [IsBirationalSystem, range_comp, fieldOfRatios_image, isBirationalSystem_range_iff.2 hx.2]
    simpa using onto
  have equations (g : MvPolynomial (Fin N) K) (e) (hg : g.IsHomogeneous e) :
      g ∈ I ↔ aeval (f ∘ x) g = 0 := by
    rw [hx.1 g e hg, ← map_eq_zero f, comp_aeval_apply, Function.comp_def]
  exact ⟨R', _, _, f ∘ x, x', ⟨equations, isBirationalSystem_range_iff.1 birational⟩, hx'⟩

/-- **Varieties of general type with good reduction lie in few birational classes.** Let `P` be a
property of ideals that implies general type for smooth varieties of dimension `n` that are cut out
in degree `d`.
There is a set `T` of at most `exp ((2 [K : ℚ]) ^ σ (e + 6) * cond S)` ideals,
`cond S = 1 + ∑_{v ∈ S} log N v + log |D_K|`, such that each variety with `P` and good reduction
outside `S` is birational over `K` to a member of `T` with `P`. The property `P` lets the count be
applied to a subclass, such as the canonically polarised varieties and the minimal surfaces.

Here `σ` is a sequence of bounds that grows at each step by at least `ack (3 N + 8)`, and
`e = σ (N + d + 2985) + 1` is the level of the hypersurfaces of `exists_isBoundedHypersurfaceModel`,
so `σ e` bounds their degree. The offset `2985` is explained there, and the six further levels pay
for Northcott's count (`northcott_mvPolynomial`). -/
theorem exists_finset_birational_card_le_exp_cond {N n d : ℕ} {σ : GrowthScale}
    (hσ : σ.Absorbs (ack (3 * N + 8))) {K : Type} [Field K] [NumberField K]
    (S : Finset (HeightOneSpectrum (𝓞 K))) {P : Ideal (MvPolynomial (Fin N) K) → Prop}
    (general : ∀ I, IsSmoothVariety n d I → P I → IsOfGeneralType I) :
    ∃ T : Finset (Ideal (MvPolynomial (Fin N) K)),
      (T.card : ℝ) ≤ Real.exp ((2 * finrank ℚ K) ^ σ (σ (N + d + 2985) + 7) * cond S) ∧
        ∀ I, IsSmoothVariety n d I → P I → (∀ v ∉ S, HasSmoothReduction n I v) →
          ∃ J ∈ T, IsSmoothVariety n d J ∧ P J ∧ Birational I J := by
  -- Give each variety `I` in question a generic point `x I`, and a hypersurface model with the
  -- coordinates `t I` and the equation `χ I`.
  classical
  let V := {I // IsSmoothVariety n d I ∧ P I ∧ ∀ v ∉ S, HasSmoothReduction n I v}
  obtain empty | nonempty := isEmpty_or_nonempty V
  · exact ⟨∅, by simpa using Real.exp_nonneg _, fun I hI hP good ↦ empty.elim ⟨I, hI, hP, good⟩⟩
  have smooth (I : V) : IsSmoothVariety n d I.1 := I.2.left
  have property (I : V) : P I.1 := I.2.right.left
  choose R _ _ x hx t χ model using fun I : V ↦ exists_isBoundedHypersurfaceModel (smooth I)
    (general I (smooth I) (property I)) I.2.right.right hσ
  -- By Northcott's theorem the equations lie in a small set `U`.
  obtain ⟨U, card_U, mem_U⟩ := northcott_mvPolynomial S (model nonempty.some).card_le
  -- Keep one variety for each equation. Varieties with the same equation are birational.
  refine ⟨U.image fun f ↦ (Function.invFun χ f).1, by grw [Finset.card_image_le, card_U],
    fun I hI hP good ↦ ?_⟩
  let I : V := ⟨I, hI, hP, good⟩
  let J := Function.invFun χ (χ I)
  have same : χ J = χ I := Function.invFun_eq ⟨I, rfl⟩
  have mem : χ I ∈ U := mem_U _ (model I).totalDegree_le (model I).coeff_mem
  refine ⟨J, U.mem_image_of_mem _ mem, smooth J, property J,
    birational_of_forall_aeval_eq_zero_iff (hx I) (hx J)
    (model I).adjoin_eq_top (model J).adjoin_eq_top fun Q ↦ ?_⟩
  rw [(model I).aeval_eq_zero_iff, (model J).aeval_eq_zero_iff, same]

end Shafarevich
