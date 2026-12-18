import New.Period.Crystalline.MaximumPrincipleBdR
import New.Period.Crystalline.Gauss

/-!
# The tower at `p` is crystalline

This file proves a pointwise form of a known comparison between the `ℤ_p`-local system of the
`p`-power levels of a Shimura variety and its de Rham bundle with Frobenius; the model is the
crystalline comparison for the Tate module of an abelian scheme. `T` is a canonical tower
(`IsCanonical`) of all congruence covers, `v` an isomorphism `ℂ ≃ ℂ_p`, and `p > 15` a large split
prime of good reduction (`DeRhamPrime`). Let `η` be a point of `T` over a complete algebraically
closed field `L ⊇ ℚ_p` whose image `x` in the variety is integral. In the fibre of the bundle at a
lift of `x` to `A_inf`, the vectors over `B_dR` that Frobenius fixes (`IsFrobeniusImage`, through a
variant `Cris` of `A_cris`) contain the `ℤ_p`-lattice `Λ(η)` of Fontaine and Laffaille. A *period
frame* `X` is a basis of it in a distinguished orbit of `G(ℤ_p)` (`IsPeriodFrame`), and a *period
point* under `η` is a lift with a frame. An *isogeny* `ψ`
(`isogenyGroup`) is a symmetry of `T`, a Hecke map times a deck map, whose component at `p` is
integral on the compact factors. It moves `η` to `η ψ` and identifies the fibres, and `ψ_p ∈ G(ℚ_p)`
is its component at `p` on the noncompact factors.

Main result (`Chart.PeriodPoint.exists_isCrystalline`): for a suitable period frame `X`, each
`Λ(η ψ)` has the basis `X ψ_p`. For finitely many `ψ`, their matrices in all frames at `η` and the
`η ψ` (*Hecke matrices*) form one orbit of a compact group, compatibly with ultraproducts of the
fields `L`. At points with generic reduction (*Gauss points*) it is the orbit of the `ψ_p`
(`Gauss`). Each point is the centre of a polydisc, its Taylor expansion, so it has the same orbit by
a maximum principle (`MaximumPrincipleBdR`). By compactness one frame serves all `ψ`. The period
bound needs this twice: to realise lattices of an isocrystal by isogenous points (`Isogeny`), and
for Hodge–Tate cocharacters (`GaloisImage.HodgeTate.AtPrime`). Read first `Slope` (with the
glossary), `Extension`, `Correspondence`, `PeriodPoint`, `Igusa`, `Gauss`, `MaximumPrinciple` and
`MaximumPrincipleBdR`.

Reference: Esnault, Groechenig, appendix to Pila, Shankar, Tsimerman, Canonical heights on Shimura
varieties and the André–Oort conjecture, 2021, Thm A.22; ibid. Cor 5.3, Thm 5.1; Bakker, Shankar,
Tsimerman, Finiteness of function field-valued points on exceptional Shimura varieties, 2025,
Conditions 4.1.
-/

open Matrix MinusculeChevalleyLattice Filter Topology CompleteField

noncomputable section

/-- The entries of a family of invertible matrices, as one tuple indexed by the member of the
family, the row and the column. The maximum principle is stated for tuples. -/
abbrev Matrix.entries {Ψ A : Type} {m : ℕ} [CommRing A] (γ : Ψ → GL (Fin m) A)
    (t : Ψ × Fin m × Fin m) : A := γ t.1 t.2.1 t.2.2

namespace HermitianDatum.CongruenceTower.DeRhamPrime

open DeRhamPlus DeRhamPrime.Chart Chart.PeriodPoint

variable {n m p : ℕ} {D : HermitianDatum n} {T : D.CongruenceTower} [T.IsCanonical] [Fact p.Prime]
  {v : PadicPlace p} [T.GoodReduction v] {e : T.DeRhamPrime v m} {c : e.Chart}
  {I Ψ : Type} {𝒰 : Ultrafilter I} {K : I → CompleteField p} {L : CompleteField p}
  {ψ : Ψ → T.Symmetry} {η ζ : T.Point L} {γ γ' : Ψ → GL (Fin m) (DeRhamPlus p L.ring)}

local notation "𝒢" => padicIntegralGroup p e.hodge
local notation "𝔮" => GeneralLinearGroup.map (DeRhamPlus.ofPadic p _)

/-- The group `G(ℤ_p)` of the changes of a period frame is compact. -/
instance : CompactSpace 𝒢 :=
  isCompact_iff_compactSpace.1 (isCompact_padicIntegralGroup e.isLargeCharacteristic_hodge)

variable (e ψ η) in
/-- The families `γ` of *Hecke matrices* at the point `η` of the tower. A symmetry `ψ` (a Hecke map
times a deck map) identifies the de Rham fibres at `η` and `η ψ`. Fix one period frame `X` of the
lattice of Fontaine and Laffaille at `η`. Then `γ i` is a matrix over `B_dR⁺` such that `X γ i` is a
period frame of the lattice at `η (ψ i)` (`heckeMatrices`). -/
def heckeFamilies : Set (Ψ → GL (Fin m) (DeRhamPlus p L.ring)) :=
  {γ | ∃ (c : e.Chart) (P : c.PeriodPoint L.ring),
    η.IsAbove P.value ∧ ∀ i, γ i ∈ P.heckeMatrices η (ψ i)}

variable (c ψ) in
/-- The tuples of entries of the families of Hecke matrices (`heckeFamilies`) at all points of the
tower above a point `x` of the chart. The maximum principle is applied to these values. -/
def Chart.heckeEntries (L : CompleteField p) (x : c.ring →+* L.ring) :
    Set (Ψ × Fin m × Fin m → DeRhamPlus p L.ring) :=
  {w | ∃ η : T.Point L, η.IsAbove x ∧ ∃ γ ∈ e.heckeFamilies ψ η, entries γ = w}

/-- The family `k γ_i k'_i`, for `g = (k, k')`. It replaces `γ_i` when the frame at the point
changes by `k⁻¹` and the frames at the translates change by `k'_i`. -/
def reframe (g : 𝒢 × (Ψ → 𝒢)) (γ : Ψ → GL (Fin m) (DeRhamPlus p L.ring)) (i : Ψ) :
    GL (Fin m) (DeRhamPlus p L.ring) := 𝔮 g.1.1 * γ i * 𝔮 (g.2 i).1

/-- The families of Hecke matrices at one point form one orbit under the changes of frames: if `γ`
is such a family, then `γ'` is one if and only if `γ'_i = k γ_i k'_i` with `k, k'_i ∈ G(ℤ_p)`. -/
theorem mem_heckeFamilies_iff (mem : γ ∈ e.heckeFamilies ψ η) :
    γ' ∈ e.heckeFamilies ψ η ↔ ∃ g : 𝒢 × (Ψ → 𝒢), reframe g γ = γ' := by
  obtain ⟨c, P, under, mem⟩ := mem
  constructor
  · rintro ⟨_, Q, under', mem'⟩
    -- The two frames at `η` differ by some `k`, so both `k γ_i` and `γ'_i` belong to `Q`.
    obtain ⟨k, hk, change⟩ :=
      exists_isHeckeMatrix_of_mem_integralGroup (P' := P) (one_mem _) under' (by simpa)
    have moved (i) : 𝔮 k * γ i ∈ Q.heckeMatrices η (1 * ψ i) :=
      change.mul_mem_heckeMatrices under' (by simpa using mem i)
    -- They differ by changes `k'_i` of the frames at the translates: `γ'_i = k γ_i k'_i`.
    choose k' hk' eq using fun i ↦ exists_eq_mul (moved i) (mem' i)
    exact ⟨(⟨k, hk⟩, fun i ↦ ⟨_, hk' i⟩), funext fun i ↦ (eq i).symm⟩
  · -- The matrices `k γ_i k'_i` belong to the frame of `P` changed by `k⁻¹`.
    rintro ⟨⟨k, k'⟩, rfl⟩
    refine ⟨c, P.mul k⁻¹, under, fun i ↦ ?_⟩
    simpa [reframe] using mul_mem_heckeMatrices (mem i) k⁻¹ (k' i)

/-- Changes of frames commute with limits. Let `π` embed an ultraproduct of the fields `K s` in `L`.
A family over the `B_dR⁺(K s)` *converges* to an element of `B_dR⁺(L)` if both are images of one
element of `B_dR⁺` of the product of the valuation rings (`graph π`). Let the entries of `δ s`
converge to those of `γ`, and let the changes `g s` tend to `g'` along the ultrafilter. Then the
`δ s` changed by the `g s` converge to `γ` changed by `g'`. -/
theorem reframe_mem_graph {π : Limit 𝒰 K L} {δ : ∀ s, Ψ → GL (Fin m) (DeRhamPlus p (K s).ring)}
    (tends : ∀ t, (fun s ↦ entries (δ s) t, entries γ t) ∈ graph π)
    {g : I → 𝒢 × (Ψ → 𝒢)} {g' : 𝒢 × (Ψ → 𝒢)} (near : Tendsto g 𝒰 (𝓝 g')) :
    ∀ t, (fun s ↦ entries (reframe (g s) (δ s)) t, entries (reframe g' γ) t) ∈ graph π := by
  -- Say that matrices converge if their entries do. Products converge, as the graph is a subring.
  let Converges (M : ∀ s, GL (Fin m) (DeRhamPlus p (K s).ring))
    (N : GL (Fin m) (DeRhamPlus p L.ring)) := ∀ a b, (fun s ↦ M s a b, N a b) ∈ graph π
  have mul {M N M' N'} (h : Converges M N) (h' : Converges M' N') : Converges (M * M') (N * N') :=
    fun a b ↦ by
      convert sum_mem (t := .univ) fun j _ ↦ mul_mem (h a j) (h' j b) using 1
      ext <;> simp [Matrix.mul_apply, Prod.fst_sum, Prod.snd_sum]
  -- Let `k` be a component of `g`. Its entries are bounded, as `G(ℤ_p)` is compact, so they
  -- converge in `B_dR⁺`.
  have change {k : 𝒢 × (Ψ → 𝒢) → 𝒢} (hk : Continuous k) :
      Converges (fun s ↦ 𝔮 (k (g s)).1) (𝔮 (k g').1) := fun a b ↦
    have entry : Continuous fun g ↦ (k g).1 a b := by fun_prop
    ofPadic_mem_graph_of_tendsto π (isCompact_range entry) (fun s ↦ ⟨g s, rfl⟩)
      ((entry.tendsto _).comp near)
  intro ⟨i, a, b⟩
  exact mul (mul (change continuous_fst) fun a b ↦ tends (i, a, b))
    (change (k := (·.2 i)) (by fun_prop)) a b

open IsLocalRing in
variable (c) in
/-- Let `y` be a Gauss point of the polydisc about a point `x` of the chart: each series with a unit
among its coefficients is a unit at `y`. Then the image of `y` under the Taylor expansion at `x`
reduces to a point over the generic point of affine space modulo `p` (`IsGenericIdeal`). -/
theorem Chart.isGenericIdeal_of_isUnit {K : CompleteField p} {x : c.ring →+* K.ring}
    {y : _ →+* L.ring} (units : ∀ f α, IsUnit (f.coeff α) → IsUnit (y f)) :
    c.IsGenericIdeal ((maximalIdeal _).comap (y.comp (c.bundle.taylor x))) := by
  -- The kernel of the Taylor expansion at the reduction of `x` is generic. It is enough that our
  -- ideal lies in it and contains `p`, which is a unit in no valuation ring.
  have p_mem (F : CompleteField p) : ↑p ∈ maximalIdeal F.ring := (Fact.out : ¬IsUnit (p : F.ring))
  have generic : c.IsGenericIdeal (RingHom.ker (c.bundle.taylor ((residue _).comp x))) :=
    isGenericIdeal_ker_taylor _ ((residue_eq_zero_iff _).2 (p_mem K))
  refine generic.of_le (fun a nonunit ↦ ?_) (by simpa using p_mem L)
  -- If `a` is no unit at `y`, then no coefficient of its Taylor expansion at `x` is a unit.
  ext α
  exact (residue_eq_zero_iff _).2 (mt (units (c.bundle.taylor x a) α) nonunit)

/-! ### Limits of points of the tower -/

section

variable (π : Limit 𝒰 K L) {η : ∀ s, T.Point (K s)} {x : ∀ s, c.ring →+* (K s).ring}

variable (e η) in
/-- Let `π` embed an ultraproduct of the fields `K s` in `L`; it takes a family of integral elements
to its *limit* in `L`. The point `ζ` of the tower over `L` is a *limit* of the points `η s` over the
`K s` if the value of each regular function at `ζ` is the limit of its values at the `η s`. This is
asked on each chart, after translating the points by any symmetry `χ` of the tower, and for the
indices in any set `J` of the ultrafilter on which the translates lie in the chart. -/
def IsLimit (ζ : T.Point L) : Prop :=
  ∀ ⦃c : e.Chart⦄ χ ⦃J⦄ (large : J ∈ 𝒰) ⦃x : ∀ s : J, c.ring →+* (K s).ring⦄,
    (∀ s : J, ((η s).translate χ).IsAbove (x s)) →
      (ζ.translate χ).IsAbove ((π.restrict large).ring.comp (.pi x))

/-- Points `η s` of the tower above points `x s` of a chart have a limit (`IsLimit`) that lies above
the limit of the `x s` under `π`. -/
theorem exists_isLimit (above : ∀ s, (η s).IsAbove (x s)) :
    ∃ ζ, ζ.IsAbove (π.ring.comp (.pi x)) ∧ e.IsLimit π η ζ := by
  -- Families with almost all members equal have the same limit.
  let Θ (s) : (∀ s, (K s).ring) →+* K s := (K s).ring.subtype.comp (Pi.evalRingHom _ s)
  have same (w w') (most : ∀ᶠ s in 𝒰, Θ s w = Θ s w') :
      L.ring.subtype.comp π.ring w = L.ring.subtype.comp π.ring w' :=
    congrArg L.ring.subtype (π.congr (most.mono fun _ ↦ Subtype.ext))
  -- So some `ζ` lies above the limit of the `x s`, and `ζ χ` lies above `z` as soon as each value
  -- `z f` is the limit of a family `w` whose members are almost all values of `f` at the `η s χ`.
  obtain ⟨ζ, source, translate⟩ :=
    exists_isAbove_of_eventually 𝒰 same (η := η) (Θ := Θ) (x := .pi x) above
  refine ⟨ζ, source, fun c' χ J large y values ↦
    translate χ (y := L.ring.subtype.comp _) fun f ↦ ?_⟩
  -- Let the translates by `χ` lie above `y s` for `s ∈ J`. Extend the values `y s f` to a family
  -- `w` on all indices.
  obtain ⟨w, eq : (fun s : J ↦ w s) = RingHom.pi y f⟩ :=
    Subtype.surjective_restrict (β := fun s ↦ (K s).ring) _ _
  have limit : π.ring w = (π.restrict large).ring (RingHom.pi y f) := by
    simp [← eq, π.ring_restrict]
  have value (s : J) : (f.1, Θ s w) ∈ evaluationGraph ((η s).translate χ).toRingHom := by
    simpa [Θ, show w s = y s f from congrFun eq s] using values s f
  exact ⟨w, congrArg L.ring.subtype limit, mem_of_superset large fun s mem ↦ value ⟨s, mem⟩⟩

/-- Each point `ζ` of the tower above the limit of points `x s` of a chart is a limit (`IsLimit`) of
points above the `x s`. -/
theorem exists_isLimit_of_isAbove (above : ζ.IsAbove (π.ring.comp (.pi x))) :
    ∃ η : ∀ s, T.Point (K s), (∀ s, (η s).IsAbove (x s)) ∧ e.IsLimit π η ζ := by
  -- Choose any points above the `x s`. Some `κ` in the inertia group takes their limit to a
  -- multiple of `ζ`; it fixes the functions on the chart.
  choose η source using fun s ↦ c.exists_point_isAbove (.comp (ValuationSubring.subtype _) (x s))
  obtain ⟨ζ', above', limit⟩ := exists_isLimit π source
  obtain ⟨κ, hκ, same : (ζ'.translate κ).IsMultiple ζ⟩ :=
    c.exists_isMultiple above' isClosed_inertiaGroup above
  refine ⟨fun s ↦ (η s).translate κ, fun s ↦ c.isAbove_translate (source s) hκ,
    fun _ χ J large y values ↦ ?_⟩
  -- Let the `η s κ χ` lie above points `y s`. Then `ζ' κ χ` lies above their limit, and it is a
  -- multiple of `ζ χ`.
  have translates : (ζ'.translate (κ * χ)).IsAbove ((π.restrict large).ring.comp (.pi y)) :=
    limit (κ * χ) large (by simpa only [Point.translate_mul] using values)
  have multiple : (ζ'.translate (κ * χ)).IsMultiple (ζ.translate χ) := by
    simpa [Point.translate_mul] using same.translate χ
  exact translates.multiple multiple

variable {π} in
/-- Let the points `η s` have the limit `ζ`, and let their translates by `χ` lie above integral
points of the chart `c` for `s` in a set `J` of the ultrafilter. There is a period point `P` (a lift
to `A_inf` with a period frame) over the product of the valuation rings of the `K s`, `s ∈ J`, whose
base change to each factor lifts the image of `η s χ` in the chart, and whose base change to `L`
lifts that of `ζ χ`. -/
theorem IsLimit.exists_periodPoint (limit : e.IsLimit π η ζ) {χ J} (large : J ∈ 𝒰) [Nonempty J]
    (inside : ∀ s : J, ∃ x : c.ring →+* (K s).ring, ((η s).translate χ).IsAbove x) :
    ∃ P : c.PeriodPoint (∀ s : J, (K s).ring),
      (∀ s : J, ((η s).translate χ).IsAbove (P.map (Pi.evalRingHom _ s)).value) ∧
        (ζ.translate χ).IsAbove (P.map (π.restrict large).ring).value := by
  -- Lift the point of the chart over the product whose components `x s` lie below the translates.
  choose x values using inside
  obtain ⟨P, value⟩ := exists_periodPoint_pi (p := p) (.pi x)
  refine ⟨P, ?_⟩
  simp only [value_map, value]
  exact ⟨values, limit χ large values⟩

end

section

variable [Finite Ψ]

/-- Let points `η s` of the tower lie above points `x s` of one chart and have the limit `ζ`. For
finitely many symmetries, there are families `δ s` of Hecke matrices at the `η s`, for `s` in a set
`J` of the ultrafilter, whose entries converge (`graph`) to those of such a family `δ'` at `ζ`. -/
theorem IsLimit.exists_heckeFamilies_mem_graph {π : Limit 𝒰 K L} {η : ∀ s, T.Point (K s)}
    {x : ∀ s, c.ring →+* (K s).ring} (limit : e.IsLimit π η ζ)
    (source : ∀ s, (η s).IsAbove (x s)) :
    ∃ J, ∃ large : J ∈ 𝒰, ∃ δ : ∀ s : J, Ψ → GL _ (DeRhamPlus p (K s).ring),
      (∀ s : J, δ s ∈ e.heckeFamilies ψ (η s)) ∧ ∃ δ' ∈ e.heckeFamilies ψ ζ,
        ∀ t, (fun s ↦ entries (δ s) t, entries δ' t) ∈ graph (π.restrict large) := by
  -- There are finitely many charts, so for `s` in a large set `J` the translates lie above integral
  -- points of fixed charts `c' i`.
  have chart (i) : ∃ c' : e.Chart, ∀ᶠ s in 𝒰, ∃ z : c'.ring →+* (K s).ring,
      ((η s).translate (ψ i)).IsAbove z := 𝒰.eventually_exists_iff.1 <| .of_forall fun s ↦
    exists_isAbove_translate_of_mem (K s).valuation_natCast_lt_one (source s) (ψ i)
  choose c' inside using chart
  obtain ⟨J, large, inside⟩ := (eventually_all.2 inside).exists_mem
  have := (𝒰.nonempty_of_mem large).to_subtype
  -- Over the product of the valuation rings take period points `P` under the `η s` and `ζ`, and
  -- `P' i` under their translates by `ψ i`, and Hecke matrices `δ i` between them.
  let ev (s : J) := Pi.evalRingHom (fun s : J ↦ (K s).ring) s
  let lim := (π.restrict large).ring
  obtain ⟨P, under, under'⟩ : ∃ P : c.PeriodPoint _,
      (∀ s : J, (η s).IsAbove (P.map (ev s)).value) ∧ ζ.IsAbove (P.map lim).value := by
    simpa only [Point.translate_one] using
      limit.exists_periodPoint (χ := 1) large fun s ↦ ⟨x s, by simpa using source s⟩
  have lift (i) : ∃ P' : (c' i).PeriodPoint _,
      (∀ s : J, ((η s).translate (ψ i)).IsAbove (P'.map (ev s)).value) ∧
        (ζ.translate (ψ i)).IsAbove (P'.map lim).value :=
    limit.exists_periodPoint large fun s ↦ inside s s.2 i
  choose P' target target' using lift
  choose δ (hecke : ∀ i, P.IsHeckeMatrix (ψ i) (P' i) (δ i)) using
    fun i ↦ exists_isHeckeMatrix_pi under (target i)
  -- Their images under any map `f` are Hecke matrices between the images of the period points.
  let image {L : CompleteField p} (f : _ →+* L.ring) (i) := (δ i).map (DeRhamPlus.map p f)
  have image_mem {L : CompleteField p} (f : _ →+* L.ring) {ζ : T.Point L}
      (under : ζ.IsAbove (P.map f).value)
      (target : ∀ i, (ζ.translate (ψ i)).IsAbove ((P' i).map f).value) :
      image f ∈ e.heckeFamilies ψ ζ :=
    ⟨c, P.map f, under, fun i ↦ ⟨_, _, target i, (hecke i).map f⟩⟩
  refine ⟨J, large, fun s ↦ image (ev s), fun s ↦ image_mem _ (under s) (target · s),
    image lim, image_mem _ under' target', fun t ↦ ?_⟩
  -- A pair lies in `graph` if it consists of the images under `ev s` and `lim` of one element over
  -- the product, here an entry of `δ`.
  exact ⟨entries δ t, rfl⟩

/-- Let points `η s` of the tower lie above points `x s` of one chart and have the limit `ζ`. For
finitely many symmetries, families of Hecke matrices at the `η s` converge to such a family at `ζ`:
on a set of the ultrafilter, all come from one family over `B_dR⁺` of the product of the valuation
rings (`Tends`). -/
theorem exists_heckeFamilies_converges {π : Limit 𝒰 K L} {η : ∀ s, T.Point (K s)}
    {x : ∀ s, c.ring →+* (K s).ring} (source : ∀ s, (η s).IsAbove (x s))
    (limit : e.IsLimit π η ζ) {γ : ∀ s, Ψ → GL _ (DeRhamPlus p (K s).ring)}
    (mem : ∀ s, γ s ∈ e.heckeFamilies ψ (η s)) :
    ∃ γ' ∈ e.heckeFamilies ψ ζ, Tends π (entries <| γ ·) (entries γ') := by
  -- Some families `δ s` converge to a family `δ'` at `ζ`.
  obtain ⟨J, large, δ, factor, δ', mem', converges⟩ :=
    limit.exists_heckeFamilies_mem_graph (ψ := ψ) source
  -- The given matrices differ from the `δ s` by changes of frames, which converge by compactness.
  have differ (s : J) : ∃ g, reframe g (δ s) = γ s := (mem_heckeFamilies_iff (factor s)).1 (mem s)
  choose g same using differ
  obtain ⟨g', near⟩ : ∃ g', Tendsto g (𝒰.restrict large) (𝓝 g') :=
    ⟨_, ((𝒰.restrict large).map g).le_nhds_lim⟩
  -- The limit is `δ'` changed by `g'`.
  have tends (t) :
      (fun s : J ↦ entries (γ s) t, entries (reframe g' δ') t) ∈ graph (π.restrict large) := by
    simpa only [← same] using reframe_mem_graph converges near t
  exact ⟨reframe g' δ', (mem_heckeFamilies_iff mem').2 ⟨g', rfl⟩, J, large, tends⟩

/-- The Hecke matrices of finitely many symmetries commute with ultraproducts of fields
(`IsNatural`): those above points `x s` of the chart converge to Hecke matrices above the limit of
the `x s`, and each of the latter is such a limit. -/
theorem Chart.isNatural_heckeEntries : IsNatural Tends (c.heckeEntries ψ) where
  exists_limit π x w mem := by
    -- The points `η s` have a limit `ζ`, and the matrices `γ s` at them have a limit `γ'` at `ζ`.
    choose η above γ mem eq using mem
    obtain rfl : (entries <| γ ·) = w := funext eq
    obtain ⟨ζ, above', limit⟩ := exists_isLimit π above
    obtain ⟨γ', mem', tends⟩ := exists_heckeFamilies_converges above limit mem
    exact ⟨entries γ', ⟨ζ, above', γ', mem', rfl⟩, tends⟩
  exists_converges π x w value := by
    -- The point `ζ` of the given matrices `γ` is a limit of points `η s` above the `x s`.
    obtain ⟨ζ, above', γ, mem, rfl⟩ := value
    obtain ⟨η, above, limit⟩ := exists_isLimit_of_isAbove π above'
    -- Any matrices `δ s` at the `η s` have a limit `δ'` at `ζ`.
    choose P value using fun s ↦ exists_periodPoint (p := p) (x s)
    have under (s) : (η s).IsAbove (P s).value := value s ▸ above s
    choose δ hecke using fun s i ↦ exists_mem_heckeMatrices (under s) (ψ i)
    have factor (s) : δ s ∈ e.heckeFamilies ψ (η s) := ⟨c, P s, under s, hecke s⟩
    obtain ⟨δ', mem', J, large, tends⟩ := exists_heckeFamilies_converges above limit factor
    -- Change all frames by the one change `g` that takes `δ'` to the given matrices.
    obtain ⟨g, rfl : reframe g δ' = γ⟩ := (mem_heckeFamilies_iff mem').1 mem
    have factor' (s) : reframe g (δ s) ∈ e.heckeFamilies ψ (η s) :=
      (mem_heckeFamilies_iff (factor s)).2 ⟨g, rfl⟩
    have tends' : Tends π (fun s ↦ entries (reframe g (δ s))) (entries (reframe g δ')) :=
      ⟨J, large, reframe_mem_graph tends tendsto_const_nhds⟩
    exact ⟨_, fun s ↦ ⟨η s, above s, _, factor' s, rfl⟩, tends'⟩

variable (isogeny : ∀ i, ψ i ∈ e.isogenyGroup)
include isogeny

/-- The Hecke matrices `γ i` of finitely many isogenies `ψ i` at a point of the tower have entries
in `ℚ_p`: there are `k` and `k'_i` in `G(ℤ_p)` with `γ i = k (ψ i)_p k'_i`, where `ψ_p` is the
component at `p` on the noncompact factors (`hodgeComponent`). -/
theorem exists_mul_hodgeComponent_mul_eq (mem : γ ∈ e.heckeFamilies ψ η) :
    ∃ k : 𝒢, ∀ i, ∃ k' : 𝒢, 𝔮 (k.1 * e.hodgeComponent (ψ i) * k'.1) = γ i := by
  -- The entries of the matrices `k ψ_p k'`, in `ℚ_p` and in `B_dR⁺`.
  let orbit (g : 𝒢 × (Ψ → 𝒢)) := entries fun i ↦ g.1.1 * e.hodgeComponent (ψ i) * (g.2 i).1
  have image {L : CompleteField p} (g) : DeRhamPlus.ofPadic p L.ring ∘ orbit g =
      entries (reframe g fun i ↦ 𝔮 (e.hodgeComponent (ψ i))) := by
    simp only [funext (reframe.eq_1 _ _), ← map_mul]
    rfl
  -- Above the Gauss points `y` of the polydisc about the given point the tower is crystalline, so
  -- the entries lie in the orbit.
  obtain ⟨c, P, under, -⟩ := id mem
  let Inside (L x) := c.heckeEntries ψ L x ⊆ (DeRhamPlus.ofPadic p _ ∘ ·) '' .range orbit
  have generic (L' y) (units : ∀ f α, IsUnit (f.coeff α) → IsUnit (y f)) :
      Inside L' (.comp y (c.bundle.taylor P.value)) := by
    rintro _ ⟨η, above, γ, mem, rfl⟩
    obtain ⟨c', P, crystalline⟩ :=
      exists_isCrystalline_of_isGenericIdeal above (Chart.isGenericIdeal_of_isUnit c units)
    have components : (fun i ↦ 𝔮 (e.hodgeComponent (ψ i))) ∈ e.heckeFamilies ψ η :=
      ⟨c', P, crystalline.under, fun i ↦ crystalline.mem_heckeMatrices (isogeny i)⟩
    obtain ⟨g, rfl⟩ := (mem_heckeFamilies_iff components).1 mem
    exact ⟨_, ⟨g, rfl⟩, image g⟩
  -- The orbit is compact, so by the maximum principle this passes from the rim `|X| = 1` of each
  -- disc `ℓ` to its centre, and so from the Gauss points of the polydisc to its centre.
  have compact : IsCompact (.range orbit) := isCompact_range <| continuous_pi fun t ↦ by
    dsimp only [orbit, entries]
    fun_prop
  have arc (F ℓ) (rim : ∀ K y, IsUnit (y .X) → Inside K (.comp y ℓ)) :
      Inside F (PowerSeries.constantCoeff.comp ℓ) :=
    subset_of_isNatural (c.isNatural_heckeEntries.comp ℓ) rim compact F _
  have centre : Inside L (MvPowerSeries.constantCoeff.comp (c.bundle.taylor P.value)) :=
    centre_of_forall_gaussPoint arc _ generic
  -- The centre is the point below `η`.
  obtain ⟨_, ⟨g, rfl⟩, eq⟩ := centre ⟨η, fun f ↦ by simpa using under f, γ, mem, rfl⟩
  refine ⟨g.1, fun i ↦ ⟨g.2 i, ?_⟩⟩
  ext a b
  exact congr($eq (i, a, b))

end

/-- **The tower at `p` is crystalline.** Let `η` be a point of the tower over a complete
algebraically closed field, above an integral point `x` of a chart. There is a lift of `x` to
`A_inf`, with a basis `X` of the lattice of Fontaine and Laffaille, such that for every isogeny `ψ`,
with the component `ψ_p` at `p`, the lattice at the translate `η ψ` has the basis `X ψ_p`. -/
theorem Chart.PeriodPoint.exists_isCrystalline {x : c.ring →+* L.ring} (under : η.IsAbove x) :
    ∃ P : c.PeriodPoint L.ring, P.value = x ∧ P.IsCrystalline η := by
  -- Start from any period point and change its frame by some `k ∈ G(ℤ_p)`.
  obtain ⟨P, rfl⟩ := exists_periodPoint (p := p) x
  -- For each isogeny `ψ`, the changes `(k, k')` of all frames with `k ψ_p k'_ψ = γ ψ` form a closed
  -- subset of a compact group.
  choose γ mem using fun ψ : e.isogenyGroup ↦ exists_mem_heckeMatrices under ψ
  let Fits (ψ : e.isogenyGroup) :=
    {(k, k') : 𝒢 × (e.isogenyGroup → 𝒢) | 𝔮 (k.1 * e.hodgeComponent ψ.1 * (k' ψ).1) = γ ψ}
  have closed (ψ) : IsClosed (Fits ψ) :=
    have fibre : IsClosed {a : GL _ ℚ_[p] | 𝔮 a = γ ψ} := Set.Subsingleton.isClosed fun _ ha _ hb ↦
      GeneralLinearGroup.map_injective (RingHom.injective _) (ha.trans hb.symm)
    fibre.preimage (by fun_prop)
  -- Finitely many of these sets meet, so all meet.
  have finite (S : Finset e.isogenyGroup) : (⋂ ψ ∈ S, Fits ψ).Nonempty := by
    obtain ⟨k, fits⟩ := exists_mul_hodgeComponent_mul_eq (ψ := fun ψ : S ↦ ψ.1.1)
      (γ := fun ψ ↦ γ ψ) (·.1.2) ⟨c, P, under, fun ψ ↦ mem ψ⟩
    -- Outside `S` the changes `k' ψ` are arbitrary.
    choose! k' eq using Subtype.forall.1 fits
    exact ⟨(k, k'), Set.mem_iInter₂.2 eq⟩
  obtain ⟨⟨k, k'⟩, fits⟩ := CompactSpace.iInter_nonempty closed finite
  refine ⟨P.mul k, rfl, under, fun ψ hψ ↦ ?_⟩
  lift ψ to e.isogenyGroup using hψ
  have eq : 𝔮 (k.1 * e.hodgeComponent ψ.1 * (k' ψ).1) = γ ψ := Set.mem_iInter.1 fits ψ
  simpa [← eq, mul_assoc] using mul_mem_heckeMatrices (mem ψ) k (k' ψ)⁻¹

end HermitianDatum.CongruenceTower.DeRhamPrime
