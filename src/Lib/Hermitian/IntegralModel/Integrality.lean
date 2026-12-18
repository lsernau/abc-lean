import Lib.Hermitian.IntegralModel.GoodReduction
import Lib.Valuation.AbsoluteValue.ValuativeCriteria
import Lib.Valuation.Inertia.Field

/-!
# A criterion for Hecke translates of integral points to be integral

This file gives a criterion for reduction off the boundary of a Shimura variety, here the base of a
canonical tower (`IsCanonical`), to be invariant under Hecke maps, as potentially good reduction of
abelian varieties is under isogeny. Modular forms `θ_i` embed the variety in projective space, and
`v` is a place of `ℂ` over a prime `p`. The first coordinate `θ_b` of a chart (`WronskianChart`)
decays faster than the largest `θ_i` at the cusps.
A point `ξ` evaluates the forms of all levels in a valued
field, and lies over `v` if it induces `v` on `ℚ(ζ)`. Put `|ξ| = max |ξ θ_i|`; `ξ` is *integral* if
`|ξ θ_b| = |ξ|` for some such `θ_b`. A *symmetry* `ψ` (a Hecke map times a *deck map*, a change of
level structure) moves `ξ` to `ξψ : F ↦ ξ (ψ F)`.

Let inertia at integral points be trivial at the prime factors of `m`, and let each point `η` with
`|p| < 1` that is not integral have,
for each chart that contains it, a translate by a symmetry of denominator `m`
that is still not integral and has a larger ratio `|η θ_b| / |η|`. Then all
translates of an integral point are integral (`IsIntegralOver.isIntegral_translate`), as in the
criterion of Néron, Ogg and Shafarevich. Integrality is a finite set of inequalities, so a
counterexample `ξ`, `ξψ` persists at a valuation that is discrete on a field `E` over which both are
defined. Inertia over `E` fixes the points that such symmetries reach from `ξψ`. So their ratios
are values of `E`, and one is largest. `GoodPrimes.Main` applies the criterion.

Reference: Serre, Tate, Good reduction of abelian varieties, 1968, Thm 1; Bakker, Shankar,
Tsimerman, Integral canonical models of exceptional Shimura varieties, 2024, Thm 6.2; Bakker,
Tsimerman, CM points have everywhere good reduction, 2024, Thm 2.
-/

/-- **Unramified elements have a largest value.** Let `Ω` be Galois over `E`, with a valuation ring
`O` such that `O ∩ E` is Noetherian. The valuation attains a maximum on each nonempty family of
members of `O` in the inertia field. -/
theorem ValuationSubring.exists_forall_valuation_le_of_inertia {E Ω ι : Type*} [Field E] [Field Ω]
    [Algebra E Ω] [IsGalois E Ω] {O : ValuationSubring Ω}
    [IsNoetherianRing (O.comap (algebraMap E Ω))] [Nonempty ι] {a : ι → Ω} (mem : ∀ i, a i ∈ O)
    (fixed : ∀ i, a i ∈ O.inertiaField E) : ∃ i, ∀ j, O.valuation (a j) ≤ O.valuation (a i) := by
  -- Each `a i` has the value of some `e i` in the Noetherian ring `A = O ∩ E`.
  let A := O.comap (algebraMap E Ω)
  choose e value using fun i ↦
    O.exists_valuation_eq_of_mem_inertiaField (AlgEquiv.isLocallyConstant_smul E) (fixed i)
  lift e to ι → A using fun i ↦ O.mem_of_valuation_le (value i).le (mem i)
  -- The valuation `v` of `A` is at most one, so it has a maximum on the `e i`.
  let v := O.valuation.comap (algebraMap A Ω)
  have integral (c : A) : v c ≤ 1 := O.valuation_le_one ⟨_, c.2⟩
  simpa only [← value] using!
    v.exists_forall_le_of_fg (IsNoetherian.noetherian ⊤) integral (a := e) fun _ ↦ trivial

namespace HermitianDatum.CongruenceTower.Point

variable {p : ℕ} [Fact p.Prime] {v : PadicPlace p} {Ω : Type} [Field Ω] {O : ValuationSubring Ω}
  {n : ℕ} {D : HermitianDatum n} {T : D.CongruenceTower} [T.IsCanonical] {ξ : T.Point Ω}
      {ψ : T.Symmetry}

variable (ξ ψ) in
/-- Let `ξ` be a point (an evaluation of the modular forms of all levels) and `ψ` a Hecke map times
a deck map (a change of level structure). There is a finite set `Φ` of modular forms such that each
deck map `κ` with `ξ (κ F) = ξ F` for all `F ∈ Φ` has `ψ⁻¹ κ ψ` a deck map too. So such a `κ` fixes
the coordinates of the translate `ξψ`. -/
theorem exists_finset_conj_mem_deckGroup : ∃ Φ : Finset T.formRing, ∀ κ ∈ T.deckGroup,
    (∀ F ∈ Φ, ξ (κ • F) = ξ F) → ψ⁻¹ * κ * ψ ∈ T.deckGroup := by
  -- The deck maps that move some `ψ θ_i` form a compact set `K`. None of them fixes all values, as
  -- only `1` does. So none of them fixes the values of some finite set `Φ`.
  let K := (T.deckGroup : Set T.Symmetry) \ ⋂ i, {κ | κ • ψ • T.coord i = ψ • T.coord i}
  have compact : IsCompact K := isCompact_deckGroup.diff
    (isOpen_iInter_of_finite fun i ↦ (isLocallyConstant_smul _).isOpen_fiber _)
  have free : Disjoint K (⋂ F, {κ | ξ (κ • F) = ξ F}) := Set.disjoint_left.2 fun κ hκ fixes ↦ by
    obtain rfl : κ = 1 :=
      ξ.eq_one_of_isMultiple hκ.1 (IsScalarMultiple.of_forall_eq (Set.mem_iInter.1 fixes))
    simp [K] at hκ
  obtain ⟨Φ, disjoint⟩ := compact.elim_finite_subfamily_closed _
    (fun F ↦ ((isLocallyConstant_smul F).comp ξ).isClosed_fiber _) free
  refine ⟨Φ, fun κ deck fixes ↦ conj_mem_deckGroup_iff.2 (funext ?_)⟩
  simpa [K, deck] using disjoint.notMem_of_mem_right (Set.mem_iInter₂.2 fixes)

/-- The values of a point are algebraic over each field that contains its coordinates. -/
theorem apply_mem_algebraicClosure {E : Subfield Ω} (coords : ∀ i, ξ (T.coord i) ∈ E) (F) :
    ξ F ∈ algebraicClosure E Ω := by
  -- All forms are integral over `ℚ[θ, 1 / θ_(J 0)]`.
  have := ξ.charZero
  obtain ⟨J, ne⟩ := ξ.exists_ne_zero
  have generators (i) : _root_.IsIntegral E (ξ (T.coord i)) :=
    isIntegral_algebraMap (x := (⟨_, coords i⟩ : E))
  exact mem_algebraicClosure_iff'.2 <| isIntegral_map_of_mul_coord_eq_one J generators
    (generators _).inv (inv_mul_cancel₀ ne) F

/-- **Integrality is tested at discrete valuations.** Let the point `ξ` be integral over `v` at `O`
(`IsIntegralOver`), and let its translate `ξψ` not be integral. Then some point `η` has the same two
properties at a valuation ring `W` of a Galois extension `L` of a field `E`, with `W` discrete on
`E`. Moreover each automorphism of `L` over `E` acts on the values of `η` as some `κ` in the group
of the covering (`deckGroup`) for which `ψ⁻¹ κ ψ` lies in that group too. -/
theorem IsIntegralOver.exists_isGalois_not_isIntegral (h : ξ.IsIntegralOver v O)
    (far : ¬ (ξ.translate ψ).IsIntegral O) :
    ∃ (E L : Type) (_ : Field E) (_ : Field L) (_ : Algebra E L) (_ : IsGalois E L)
      (W : ValuationSubring L) (η : T.Point L), IsNoetherianRing (W.comap (algebraMap E L)) ∧
        η.IsIntegralOver v W ∧ ¬ (η.translate ψ).IsIntegral W ∧ ∀ τ : Gal(L/E),
          ∃ κ ∈ T.deckGroup, ψ⁻¹ * κ * ψ ∈ T.deckGroup ∧ ∀ F, τ (η F) = η (κ • F) := by
  -- Let the field of values be algebraically closed.
  wlog closed : IsAlgClosed Ω generalizing Ω
  · obtain ⟨O, rfl⟩ := O.exists_liesOver (L := AlgebraicClosure Ω)
    let j := algebraMap Ω (AlgebraicClosure Ω)
    exact this (IsMultiple.rfl.isIntegralOver_comap_iff.1 h)
      (mt (IsMultiple.isIntegral_comap_iff (f := j) .rfl).2 far :) inferInstance
  -- The finite set `S` holds the values that matter: `1` and `p` tell that a ring lies over `v`,
  -- the coordinates of `ξ` and `ξψ` tell whether these are integral, and the values of `zetaForm`,
  -- of the coordinates and of the forms `Φ` control the deck map `κ`.
  obtain ⟨Φ, conj⟩ : ∃ Φ : Finset T.formRing, ∀ κ ∈ T.deckGroup,
      (∀ F ∈ Φ, ξ (κ • F) = ξ F) → ψ⁻¹ * κ * ψ ∈ T.deckGroup :=
    ξ.exists_finset_conj_mem_deckGroup ψ
  let S := {1, ↑p, ξ T.zetaForm} ∪ .range (ξ <| T.coord ·) ∪ .range (ξ <| ψ • T.coord ·) ∪ ξ '' Φ
  -- Take a ring `W` that contains the base ring, orders `S` as `O` does and is discrete
  -- on a field `E ⊇ S`.
  let f := ξ.toRingHom.comp (algebraMap (T.baseRing v) _)
  let := f.toAlgebra
  have base : O.IsOver (T.baseRing v) := h.algebraMap_mem
  obtain ⟨E, W, noetherian, constants, subset, same⟩ :
      ∃ (E : Subfield Ω) (W : ValuationSubring Ω), IsNoetherianRing (W.comap E.subtype) ∧
        (∀ a, f a ∈ E ∧ f a ∈ W) ∧ S ⊆ E ∧
        ∀ a ∈ S, ∀ b ∈ S, W.valuation a ≤ W.valuation b ↔ O.valuation a ≤ O.valuation b :=
    base.exists_isNoetherianRing (Set.toFinite S)
  -- It lies over `v`, and the largest coordinates at `ξ` and `ξψ` stay the same.
  have lt : W.valuation p < 1 := by
    simpa [h.valuation_prime_lt_one.not_ge] using same 1 (by simp [S]) p (by simp [S])
  have integral_iff {ζ : T.Point Ω} (mem : ∀ i, ζ (T.coord i) ∈ S) :
      ζ.IsIntegral W ↔ ζ.IsIntegral O := by
    simp only [isIntegral_iff_forall_le, same _ (mem _) _ (mem _)]
  have integral : ξ.IsIntegralOver v W :=
    ⟨(constants · |>.2), lt, (integral_iff (by simp [S])).2 h.isIntegral⟩
  replace far : ¬ (ξ.translate ψ).IsIntegral W := mt (integral_iff (by simp [S])).1 far
  -- All values lie in the algebraic closure `L` of `E`; the point `η` is `ξ` with values in `L`.
  have : CharZero Ω := ξ.charZero
  let L := algebraicClosure E Ω
  have mem (F) : ξ F ∈ L := apply_mem_algebraicClosure (fun i ↦ subset (by simp [S])) F
  let η : T.Point L :=
    ⟨ξ.toRingHom.codRestrict L mem, by simpa [Subtype.ext_iff] using ξ.exists_ne_zero⟩
  have image : ξ.IsMultiple (η.map L.val) := .rfl
  refine ⟨E, L, _, _, _, inferInstance, W.comap L.val, η, noetherian,
    image.isIntegralOver_comap_iff.2 integral,
    mt ((image.translate ψ).isIntegral_comap_iff (η := η.translate ψ)).1 far, fun τ ↦ ?_⟩
  -- An automorphism `τ` over `E` fixes `S`. So it acts as some `κ`, which keeps the values of `Φ`.
  have fixes {F} (hF : ξ F ∈ S) : τ (η F) = η F := τ.commutes ⟨ξ F, subset hF⟩
  obtain ⟨κ, deck, eq⟩ : ∃ κ ∈ T.deckGroup, η.map (τ : L →+* L) = η.translate κ :=
    exists_eq_translate (fixes (by simp [S])) fun i ↦ fixes (by simp [S])
  have marks (F) : τ (η F) = η (κ • F) := congrArg (· F) eq
  have keeps (F) (hF : F ∈ Φ) : η (κ • F) = η F := (marks F).symm.trans (fixes (.inr ⟨F, hF, rfl⟩))
  exact ⟨κ, deck, conj κ deck fun F hF ↦ congrArg Subtype.val (keeps F hF), marks⟩

/-- **Translates of integral points are integral.** Let `v` lie over `p` and `m > 0`. Suppose first
that inertia at each integral point over `v` (`HasInertiaIn`) has trivial `l`-component at each
prime `l ∣ m`. Suppose second that each point `ζ` with `|p| < 1` that is not integral can be moved
away from the boundary: for each chart `J` that contains it, some Hecke map `y` of denominator `m`
(up to a change of level structure) raises the ratio `|θ_(J 0)| / max |θ_i|` of the coordinates and
leaves `ζ y` not integral. Then each Hecke translate of an integral point over `v` is integral. -/
theorem IsIntegralOver.isIntegral_translate {m : ℕ} (m_pos : 0 < m)
    (unramified : ∀ (l : ℕ) [Fact l.Prime], l ∣ m → T.HasInertiaIn v (Symmetry.component l).ker)
    (steps : ∀ {Ω : Type} [Field Ω] {O : ValuationSubring Ω} {ζ : T.Point Ω} {J : T.WronskianChart},
      O.valuation p < 1 → ζ (T.coord (J 0)) ≠ 0 → ¬ ζ.IsIntegral O →
        ∃ y : T.Symmetry, FiniteAdele.HasDenominator m y.adelicMatrix ∧
          ¬ (ζ.translate y).IsIntegral O ∧ O.valuation (ζ (T.coord (J 0))) / ζ.norm O <
            O.valuation (ζ (y • T.coord (J 0))) / (ζ.translate y).norm O)
    (h : ξ.IsIntegralOver v O) (ψ : T.Symmetry) : (ξ.translate ψ).IsIntegral O := by
  -- Otherwise this fails at a discrete valuation, where each `τ` over `E` acts as a deck map `κ τ`.
  -- Let `X ∋ ψ` consist of the `x` such that `ξ x` is not integral and the `x⁻¹ (κ τ) x`, for `τ`
  -- in the inertia group, are deck maps.
  by_contra far
  obtain ⟨E, Ω, _, _, _, _, O, ξ, _, h, far, marked : ∀ τ : Gal(Ω/E), ∃ κ ∈ T.deckGroup,
      ψ⁻¹ * κ * ψ ∈ T.deckGroup ∧ ∀ F, τ (ξ F) = ξ (κ • F)⟩ :=
    h.exists_isGalois_not_isIntegral far
  choose κ deck keeps marks using marked
  let X := {x : T.Symmetry | ¬ (ξ.translate x).IsIntegral O ∧
    ∀ τ ∈ O.inertia Gal(Ω/E), x⁻¹ * κ τ * x ∈ T.deckGroup}
  have ψ_mem : ψ ∈ X := ⟨far, fun τ _ ↦ keeps τ⟩
  obtain ⟨J, ne⟩ := (ξ.translate ψ).exists_ne_zero
  set b := J 0
  -- Let `d x` be the quotient of `θ_b` by a largest coordinate at `ξ x`. Inertia over `E` fixes it.
  choose i largest using fun x ↦ (ξ.translate x).exists_valuation_coord_eq_norm O
  let d (x) := ξ (x • T.coord b) / ξ (x • T.coord (i x))
  have size (x) : O.valuation (d x) = O.valuation (ξ (x • T.coord b)) / (ξ.translate x).norm O :=
    largest x ▸ map_div₀ ..
  have integral (x : X) : d x ∈ O := O.div_mem_of_valuation_le <|
    ((ξ.translate x).valuation_coord_le_norm b).trans (largest x).ge
  have fixed (x : X) : d x ∈ O.inertiaField E := fun ⟨τ, inertial⟩ ↦ show τ _ = _ by
    have fixes (l) : κ τ • x.1 • T.coord l = x.1 • T.coord l :=
      congrFun (conj_mem_deckGroup_iff.1 (x.2.2 τ inertial)) l
    simp [d, marks, fixes]
  -- So some `|d x|` is largest. It is not zero, and a step `y` raises it.
  have : Nonempty X := ⟨⟨ψ, ψ_mem⟩⟩
  obtain ⟨⟨x, hx⟩, max⟩ := O.exists_forall_valuation_le_of_inertia integral fixed
  simp only [size] at max
  have pos : 0 < O.valuation (ξ (x • T.coord b)) / (ξ.translate x).norm O :=
    (div_pos (O.valuation.pos_iff.2 ne) norm_pos).trans_le (max ⟨ψ, ψ_mem⟩)
  have x_ne : ξ (x • T.coord b) ≠ 0 := fun zero ↦ by simp [zero] at pos
  obtain ⟨y, den, far', lt⟩ :=
    steps (ζ := ξ.translate x) h.valuation_prime_lt_one x_ne hx.1
  -- But `x y` lies in `X`. For the deck map `x⁻¹ (κ τ) x` is trivial at the `l ∣ m`, so it has the
  -- level `m² M`, and its conjugate by `y` has the level `M`.
  have conj (τ) (inertial : τ ∈ O.inertia Gal(Ω/E)) : (x * y)⁻¹ * κ τ * (x * y) ∈ T.deckGroup := by
    have marking : ξ.IsMarking τ (κ τ) := IsScalarMultiple.of_forall_eq (marks τ)
    have trivial (l) [Fact l.Prime] (dvd : l ∣ m) : (x⁻¹ * κ τ * x).component l = 1 := by
      simp [MonoidHom.mem_ker.1 (unramified l dvd h inertial (deck τ) marking)]
    have deep : x⁻¹ * κ τ * x ∈ T.congruenceGroup (m ^ 2 * T.M) :=
      FiniteAdele.mem_congruenceSubgroup_pow_mul (hx.2 τ inertial) trivial 2
    simpa [mul_assoc] using! den.inv.conj_mem_congruenceSubgroup_of_sq_mul deep
  have mem : x * y ∈ X := ⟨translate_mul (ξ := ξ) ▸ far', conj⟩
  exact lt.not_ge (by simpa [mul_smul, translate_mul] using max ⟨_, mem⟩)

end HermitianDatum.CongruenceTower.Point
