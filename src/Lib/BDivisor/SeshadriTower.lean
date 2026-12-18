import Lib.BDivisor.Seshadri

/-!
# Seshadri constants grow in a tower of covers

Seshadri constants tend to infinity along a suitable tower of finite étale covers of a variety with
large algebraic fundamental group (Di Cerbo–Di Cerbo).
This file proves a form of it for the upper bound on sections
in `New.Curves.SharpMordell.MilnorWood.CliffordSeveri`: at the generic point, for towers that may
ramify, and with many sections in place of ampleness.

Let `K / k` be a function field in characteristic zero; divisors live on all models at once. Let the
Galois extension `Ω` of `K` be *generically large*: it stays infinite over each variety of positive
dimension through a very general point (`IsGenericallyLarge`). Its *levels* are the finite Galois
subextensions. Let the coordinates at the generic point be sections of a divisor `Γ ≥ 0`, and let
`h⁰(E, Γ) ≥ c [E : K]` for arbitrarily large levels `E`, `c > 0`. For each `μ` there is a level on
which the point is isolated among the common zeros of the sections of `Γ` that vanish there to order
`μ`, after extending the constants to the field of the point (`exists_isIsolatedOrigin`). For `k`
uncountable and algebraically closed, `Lib.BDivisor.Seshadri` then shows that a zero of order `μ` at
a suitable general point lowers the volume of `Γ` plus any big divisor by at least `μⁿ`, where `n`
is the dimension, as a Seshadri constant of at least `μ` would.
1. The sections of `Γ` on `Ω` generate `Ω` up to a finite degree
   (`finiteDimensional_of_sections_subset`). So on a variety of positive dimension through the point
   they span a space of infinite dimension (`isAlgebraic_of_finiteDimensional`).
2. On a variety of common zeros the dimension is finite, since a section is determined there by its
   jet (`X_mem_radical_baseIdeal`). Finitely many sections cut out these zeros, and lie in a level.

Reference: G. Di Cerbo, L. F. Di Cerbo, On Seshadri constants of varieties with large fundamental
group, 2019, Thm 1.4, 1.7 (étale towers, smooth projective X; here the generic point, ramified
towers, b-divisors); Kollár, Shafarevich maps and automorphic forms, 1995 (generically large
fundamental groups).
-/

open Filter Module MvPowerSeries IntermediateField

namespace FunctionField

open CartierBDivisor

variable {k K Ω C : Type} [Field k] [Field K] [Algebra k K] [Field Ω] [Algebra K Ω] [Field C]
  [Algebra k C] {n : ℕ} {Γ : CartierBDivisor k K}

/-- Each element of a Galois extension lies in all large finite Galois subextensions. -/
theorem _root_.FiniteGaloisIntermediateField.eventually_mem [IsGalois K Ω] (x : Ω) :
    ∀ᶠ E : FiniteGaloisIntermediateField K Ω in atTop, x ∈ E.1 :=
  (eventually_ge_atTop _).mono fun _ ↦ FiniteGaloisIntermediateField.adjoin_simple_le_iff.1

/-- Finitely many distinct maps on a Galois extension stay distinct on all large finite Galois
subextensions. -/
theorem _root_.FiniteGaloisIntermediateField.eventually_injOn [IsGalois K Ω] {α : Type}
    {f : α → Ω → Ω} (injective : Function.Injective f) (S : Finset α) :
    ∀ᶠ E : FiniteGaloisIntermediateField K Ω in atTop, Set.InjOn (fun a (x : E) ↦ f a x) S := by
  -- Fix two distinct maps. They differ at some `x`, which lies in all large `E`.
  refine S.eventually_all.2 fun a _ ↦ S.eventually_all.2 fun b _ ↦ ?_
  obtain rfl | ne := eq_or_ne a b
  · simp
  obtain ⟨x, differ⟩ : ∃ x, f a x ≠ f b x := Function.ne_iff.1 (injective.ne ne)
  filter_upwards [FiniteGaloisIntermediateField.eventually_mem x] with E mem eq
  exact absurd (congrFun eq ⟨x, mem⟩) differ

variable [Algebra k Ω]

variable (k K Ω) in
/-- The Galois extension `Ω` of `K` is *generically large* if it stays infinite over each variety of
positive dimension through a very general point. This is a function field form of Kollár's condition
that the fundamental group of each such variety has infinite image in the group of the tower. If
`Ω` became finite over such a variety, it would embed in the function field `F` of a finite cover,
with constants `C` of finite transcendence degree over `k`. So we ask that each embedding of `Ω` in
such a field make `K` constant: the variety is a point. The union of the covers of a complex abelian
variety by multiplications is the model case. -/
def IsGenericallyLarge : Prop :=
  ∀ (C : Type) [Field C] [IsAlgClosed C] [Algebra k C] [FinTrdeg k C]
    ⦃F : Type⦄ [Field F] [Algebra C F] [Algebra k F] [IsScalarTower k C F]
    [Algebra.EssFiniteType C F] (z : Ω →ₐ[k] F) (a : K), IsAlgebraic C (z (algebraMap K Ω a))

variable [IsScalarTower k K Ω] {τ : Ω →ₐ[k] MvPowerSeries (Fin n) C}

local notation "Level" => FiniteGaloisIntermediateField K Ω

local notation "germs " E:max =>
  AlgHom.sectionGerms (AlgHom.comp τ (IsScalarTower.toAlgHom k E _)) (pullback k E Γ)

/-!
### Expansions at the generic point

The generic point is given by the Taylor expansion there, a `k`-algebra map `τ` from `Ω` to
`C⟦X₁, …, Xₙ⟧`. For `K = k(y)` take for `C` the algebraic closure of `k(b)`, with
a new variable `b`, and `τ y = b + X`; the hypothesis `coordinate` asks for such functions `y`. From
`Lib.BDivisor.Seshadri` and `Lib.PowerSeries.Jets`, for `E = Ω` or a level `E`:
* `V = germs E` is the `C`-span of the expansions `τ f` of the sections `f` of `Γ` on `E`;
* `baseIdeal V μ` is the ideal generated by the members of `V` that vanish to order `μ`;
* `IsIsolatedOrigin V μ` says that `V` contains `1` and each variable, and this ideal a power of
  each variable.
-/

/-- A power series in the span of the expansions of the sections of `Γ` on `Ω` lies in the span for
the sections on `E`, for all large levels (finite Galois subextensions) `E`. -/
theorem eventually_mem_sectionGerms [IsGalois K Ω] {s} (mem : s ∈ germs Ω) :
    ∀ᶠ E : Level in atTop, s ∈ germs E := by
  -- It involves finitely many sections `f i`, which lie in all large levels.
  obtain ⟨_, c, a, rfl⟩ := Submodule.mem_span_set'.1 mem
  choose f hf eq using fun i ↦ (a i).2
  filter_upwards [eventually_all.2 fun i ↦ FiniteGaloisIntermediateField.eventually_mem (f i)]
    with E contains
  have on_level (i) : ⟨f i, contains i⟩ ∈ (pullback k E Γ).sections :=
    mem_sections_of_pullback (k' := k) (E := Ω) (by simpa only [pullback_pullback] using! hf i)
  exact sum_mem fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, on_level i, eq i⟩)

variable [CharZero k] [Algebra.EssFiniteType k K] [IsGalois K Ω] {c : ℝ} (hc : 0 < c)
  (many : ∃ᶠ E : FiniteGaloisIntermediateField K Ω in atTop,
    c * finrank K E ≤ (pullback k E Γ).ell)
include hc many

/-- **Many sections generate the tower up to a finite degree.** Let the divisor `Γ` have
`h⁰(E, Γ) ≥ c [E : K]` on arbitrarily large levels (finite Galois subextensions) `E`, `c > 0`. Then
`Ω` is finite over each intermediate field `L₀` that contains the sections of `Γ` on `Ω`. -/
theorem finiteDimensional_of_sections_subset {L₀ : IntermediateField K Ω}
    (mem : ∀ f ∈ (pullback k Ω Γ).sections, f ∈ L₀) : FiniteDimensional L₀ Ω := by
  -- By Fujita's bound, `n! h⁰(L, Γ) ≤ A [L : K]` for each finite extension `L` of `K`, where `A` is
  -- the volume of `Γ` plus `n` times the poles of a transcendence basis.
  obtain ⟨n, _⟩ := exists_hasDimension k K
  obtain ⟨y, hy⟩ := HasDimension.exists_isTranscendenceBasis k K
  let A := (Γ + n • poleDivisor k y).volume
  -- We show that a finite set `S` that is independent over `L₀` has at most `A / c` members.
  refine rank_lt_aleph0_iff.1 ((rank_le (n := ⌊A / c⌋₊) fun S independent ↦ ?_).trans_lt (by simp))
  -- The set `S` lies in a large level `E`, and is independent over `L = L₀ ∩ E`.
  obtain ⟨E, lots, contains⟩ := (many.and_eventually (S.eventually_all.2 fun x _ ↦
    FiniteGaloisIntermediateField.eventually_mem x)).exists
  let L := L₀.comap E.1.val
  have lifts : LinearIndependent L fun x : S ↦ (⟨x, contains x x.2⟩ : E) := by
    refine Fintype.linearIndependent_iff.2 fun g relation x ↦ ?_
    have zero := Fintype.linearIndependent_iff.1 independent (fun y ↦ ⟨g y, (g y).2⟩)
      ((map_sum E.1.val ..).symm.trans congr($relation)) x
    exact Subtype.ext (Subtype.ext congr($zero))
  have degree : S.card ≤ finrank L E := by simpa using lifts.fintype_card_le_finrank
  -- But `L` contains all sections on `E`, so its degree over `K` is large.
  have : HasDimension k L n := .of_finite K L
  let ι := (IsScalarTower.toAlgHom k L E).toLinearMap
  have inside : (pullback k E Γ).sections ≤ (pullback k L Γ).sections.map ι := fun f hf ↦
    ⟨⟨f, mem f (map_mem_sections_pullback E.1.val hf)⟩,
      mem_sections_of_pullback (k' := k) (E := E) (by rwa [pullback_pullback]), rfl⟩
  have pos : (0 : ℝ) < finrank K L := mod_cast finrank_pos
  have : Free L E := .of_divisionRing ..
  refine Nat.le_floor ((le_div_iff₀' hc).2 (le_of_mul_le_mul_left ?_ pos))
  calc finrank K L * (c * S.card) ≤ c * (finrank K L * finrank L E) := by
        grw [degree, mul_left_comm]
    _ ≤ (pullback k E Γ).ell := by rwa [← Nat.cast_mul, finrank_mul_finrank]
    _ ≤ (pullback k L Γ).ell :=
        mod_cast (Submodule.finrank_mono inside).trans (Submodule.finrank_map_le ..)
    _ ≤ n.factorial * (pullback k L Γ).ell := mod_cast Nat.le_mul_of_pos_left _ n.factorial_pos
    _ ≤ (pullback k L (Γ + n • poleDivisor k y)).volume :=
        factorial_mul_ell_le_volume (hy.algebraMap_comp (A := L)).isAlgebraic (by simp)
    _ = finrank K L * A := volume_pullback L _

namespace IsGenericallyLarge

variable [IsAlgClosed C] [FinTrdeg k C] (large : IsGenericallyLarge k K Ω)
include large

/-- **A variety on which the sections span a finite-dimensional space is a point.** Let the Galois
extension `Ω / K` stay infinite over each variety of positive dimension (`IsGenericallyLarge`), and
let `h⁰(E, Γ) ≥ c [E : K]`, `c > 0`, on arbitrarily large levels (finite Galois subextensions) `E`.
Let `z` embed `Ω` in a field `Φ` over an algebraically closed `C`, `trdeg (C / k) < ∞`; it is the
generic point of a variety over `C` with the function field `C · z K`. If `z` maps the sections of
`Γ` on `Ω` into a space `W` of finite dimension over `C`, then `z K` is algebraic over `C`. -/
theorem isAlgebraic_of_finiteDimensional {Φ : Type} [Field Φ] [Algebra C Φ] [Algebra k Φ]
    [IsScalarTower k C Φ] (z : Ω →ₐ[k] Φ) {W : Submodule C Φ} (finite : W.FG)
    (mem : ∀ f ∈ (pullback k Ω Γ).sections, z f ∈ W) (a : K) :
    IsAlgebraic C (z (algebraMap K _ a)) := by
  -- Let `Y` generate `K` and let `T` span `W`. The field `F₀ = C(z Y, T)` contains `z K` and `W`.
  obtain ⟨Y, top⟩ := fg_top k K
  obtain ⟨T, rfl⟩ := finite
  let χ := z.comp (IsScalarTower.toAlgHom k K _)
  let F₀ := adjoin C (χ '' Y ∪ T)
  have K_le : adjoin k Y ≤ (F₀.restrictScalars k).comap χ :=
    adjoin_le_iff.2 fun a ha ↦ subset_adjoin _ _ (.inl ⟨a, ha, rfl⟩)
  have W_le : Submodule.span C T ≤ F₀.toSubmodule :=
    Submodule.span_le.2 fun t ht ↦ subset_adjoin _ _ (.inr ht)
  -- Its preimage `L` contains the sections, so finitely many elements `B` generate `Ω` over `L`.
  let L : IntermediateField K Ω :=
    (F₀.toSubfield.comap z.toRingHom).toIntermediateField fun a ↦ K_le (top.ge mem_top)
  have : FiniteDimensional L Ω :=
    finiteDimensional_of_sections_subset hc many fun f hf ↦ W_le (mem f hf)
  obtain ⟨B, generates⟩ := fg_top L Ω
  -- Then `z` embeds `Ω` in the function field `F = C(z Y, T, z B)`.
  let F := adjoin C (χ '' Y ∪ T ∪ z '' B)
  have inside : (adjoin L B).toSubfield ≤ F.toSubfield.comap z.toRingHom :=
    adjoin_le_subfield _ _ (Set.range_subset_iff.2 fun a ↦ adjoin.mono _ _ _ le_sup_left a.2)
      fun b hb ↦ subset_adjoin _ _ (.inr ⟨b, hb, rfl⟩)
  let ι : Ω →ₐ[k] F :=
    ⟨z.toRingHom.codRestrict F fun x ↦ inside (generates.ge mem_top), (Subtype.ext <| z.commutes ·)⟩
  -- As `F` is finitely generated over `C` and the tower is generically large, `z K` is constant.
  exact (large C ι a).algebraMap

/-- **The generic point is isolated in the base locus on `Ω`.** Let `Ω / K` be generically large
(`IsGenericallyLarge`), let `h⁰(E, Γ) ≥ c [E : K]` on arbitrarily large levels (finite Galois
subextensions) `E`, and let `τ` be the Taylor expansion at the generic point, with `y ∈ K` as the
`i`-th coordinate. Then a power of the `i`-th variable lies in the ideal generated by those members
of order at least `μ` of the span of the expansions of the sections of `Γ` on `Ω` (`baseIdeal`). -/
theorem X_mem_radical_baseIdeal {y : K} {b : C} {i : Fin n}
    (coordinate : τ (algebraMap K _ y) = .C b + X i) (μ : ℕ) :
    X i ∈ (baseIdeal (germs Ω) μ).radical := by
  -- Let the prime `𝔭` contain the ideal. On the span `G` of the expansions the value at `𝔭` depends
  -- only on the jet below degree `μ`. So the values have finite dimension, and `y` has an algebraic
  -- value.
  rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
  intro 𝔭 ⟨le, prime⟩
  let G := germs Ω
  let jet := ((idealOfVars (Fin n) C ^ μ).restrictScalars C).mkQ.domRestrict G
  let value : MvPowerSeries (Fin n) C →ₐ[C] 𝔭.ResidueField := IsScalarTower.toAlgHom ..
  have factors : jet.ker ≤ (value.toLinearMap.domRestrict G).ker := fun s vanishes ↦
    Ideal.algebraMap_residueField_eq_zero.2 <| le <| Ideal.subset_span
      ⟨s.2, (Submodule.Quotient.mk_eq_zero _).1 vanishes⟩
  have finite : (G.map value.toLinearMap).FG := by
    rw [← LinearMap.range_domRestrict, Submodule.range_fg_iff_ker_cofg]
    exact .of_le factors (.ker jet)
  have algebraic : IsAlgebraic C (value (τ (algebraMap K _ y))) :=
    large.isAlgebraic_of_finiteDimensional hc many ((value.restrictScalars k).comp τ) finite
      (fun f hf ↦ ⟨_, Submodule.subset_span ⟨f, hf, rfl⟩, rfl⟩) y
  -- So `y` has a constant value `a` at `𝔭`. It is `b`, as `𝔭` contains no unit.
  obtain ⟨a, eq⟩ := IsIntegrallyClosedIn.algebraMap_eq_of_integral algebraic.isIntegral
  have mem : .C b + X i - .C a ∈ 𝔭 := by
    rw [← coordinate, ← Ideal.algebraMap_residueField_eq_zero, map_sub]
    exact sub_eq_zero.2 eq.symm
  obtain rfl : b = a := by
    simpa [isUnit_iff_constantCoeff, sub_eq_zero] using
      mt (𝔭.eq_top_of_isUnit_mem mem) prime.ne_top
  simpa using mem

/-- **Growth of Seshadri constants in a tower.** Let `Ω / K` be a generically large Galois
extension (`IsGenericallyLarge`), and let `Γ` have at least `c [E : K]` independent sections on
arbitrarily large levels (finite Galois subextensions) `E`, `c > 0`. Let `Γ ≥ 0`, and let `τ` be the
Taylor expansion at a generic point in coordinates that are sections of `Γ`. For each `μ` there is a
level on which the `C`-span of the Taylor series of the sections of `Γ` holds `1` and the variables,
and this point is isolated among the common zeros of its members that vanish there to order `μ`
(`IsIsolatedOrigin`). This is the hypothesis of the volume bound in `Lib.BDivisor.Seshadri`;
the statement itself names no Seshadri constant. -/
theorem exists_isIsolatedOrigin (nonneg : 0 ≤ Γ)
    (coordinate : ∀ i, ∃ y ∈ Γ.sections, ∃ b, τ (algebraMap K _ y) = .C b + X i) (μ : ℕ) :
    ∃ E : Level, IsIsolatedOrigin (germs E) μ := by
  -- Finitely many germs `T` generate the base ideal on `Ω`. They come from some level `E₀`.
  choose y mem b coordinate using coordinate
  obtain ⟨T, subset, generates : baseIdeal (germs Ω) μ = .span T⟩ :=
    (Submodule.fg_span_iff_fg_span_finset_subset _).1 (baseIdeal (germs Ω) μ).fg_of_isNoetherianRing
  obtain ⟨E₀, contains : ∀ s ∈ T, s ∈ germs E₀⟩ :=
    (T.eventually_all.2 fun s hs ↦ eventually_mem_sectionGerms (subset hs).1).exists
  have le : baseIdeal (germs Ω) μ ≤ baseIdeal (germs E₀) μ :=
    generates.trans_le (Ideal.span_mono fun s hs ↦ ⟨contains s hs, (subset hs).2⟩)
  -- So the base ideal on `E₀` contains a power of each variable.
  have effective : 0 ≤ pullback k E₀ Γ := fun _ ↦ nonneg _
  have X_mem (i) : X i ∈ germs E₀ :=
    AlgHom.X_mem_sectionGerms _ effective (algebraMap_mem_sections_pullback (mem i)) (coordinate i)
  exact ⟨E₀, AlgHom.one_mem_sectionGerms _ effective, X_mem, fun i ↦
    Ideal.radical_mono le (large.X_mem_radical_baseIdeal hc many (coordinate i) μ)⟩

end IsGenericallyLarge

end FunctionField
