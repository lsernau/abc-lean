import Lib.NumberField.Discriminant.SmallField
import New.WittVanishing.Range
import New.Shimura.GaloisOrbit.Families.DegeneratePlaces

/-!
# The dichotomy: bounded height or a Galois degeneration

This is step 15, *Dichotomy*, of the overview, on the way to large Galois orbits. Let `M` be a
quotient `Γ\Pt` in projective space, such as a Shimura variety (`UniformizedModel`), and `L` a
lattice with level structures, such as the homology of the universal abelian variety, with Galois
acting on `L / r L`. A number `b` bounds their equations, level covers and metric
(`LevelLattice.SizeLE`). A *Galois degeneration* at `y` is a family of pairs, in which `y` meets the
second point or has no limit, such that the *monodromy quotients*, which compare the monodromies of
the two points, lie in the linear span of the Galois group of `y` and span a space with
bounded generators. Example: a non-CM point of a modular curve moves to a cusp.
Bounds are values `σ s` of a `GrowthScale`: one step of `s` allows a power, with exponent `σ.dim s`.

Main result, `height_le_or_hasGaloisDegeneration`: given an inequality of Szpiro type
(`HasSzpiroBound`), `y` has height `h` polynomial in its degree, or a Galois degeneration of that
size. Without one, the places unramified in the field of the model where `y` ramifies or meets the
boundary have a mass (`OutsideFewPlaces`) at most `ε h + C`
(`outsideFewPlaces_hasRatiosIn_inertiaField`; this needs no Szpiro bound, and `Mixed.Dichotomy.Main`
uses it). The mass bounds the discriminant of the field of `y`, and the inequality gives
`h ≤ h / 2 + C'`, with `C'` polynomial in the degree. `Period.AlgebraicPoint.Height` and
`CMTorsion.Antilinear` apply this. The bound for the mass has four parts; each names the files
that it uses.
1. At a ramified prime inertia takes `y` to a conjugate, so the two are congruent. Move the pair in
   an algebraic family with level structures (`SmallVarietyThrough`, `FamilyThroughPair`,
   `SpreadingOut`, `AlgebraicCover`), which degenerates where they meet (`Degeneration`).
2. If a degeneration has an annulus far from infinity and the discriminant, the span of its
   monodromy quotients has small generators (`NearlySuperharmonic`, `ShortSpan`, `SmallMonodromy`).
   If they often agree with Galois conjugation, they lie in the Galois span, by a `2`-adic argument
   (`SparseTranslates`, `MonodromyCongruence`).
3. So without a Galois degeneration few Puiseux expansions of the family show the two points meeting
   as they do at such a prime (`CoverField`, `FewBranches`, `GaloisDegeneration`).
4. A function of small degree vanishes to high order along these few (`VanishingFunction`). One of
   them passes through the pair at each such prime, so the value at the pair is highly divisible
   there, and the product formula bounds the mass (`MonomialCurves`, `DegeneratePlaces`).

After this file, `SubHodgeStructure` turns a Galois degeneration into a sub-Hodge structure.
-/

open MvPolynomial NumberField Size

namespace UniformizedModel

variable {Pt : Type} [TopologicalSpace Pt] {M : UniformizedModel Pt}
  {σ : GrowthScale} {b s d : ℕ} {k : IntermediateField ℚ ℂ} {H : ℝ} {x : Bool → Pt}

/-- Let an inertia element `τ` at `w` carry `p` to `q`. If the pair degenerates at `w` in no chart,
then `τ` fixes the image of `p` in projective space, and `p` reduces off the boundary. -/
theorem IsConjugate.self_of_forall_not_isDegenerateAt {w : ValuationSubring ℂ} {τ p q}
    (carries : M.IsConjugate τ p q) (inertial : τ ∈ w.inertia (ℂ ≃+* ℂ))
    (off : ∀ C : M.PairChart (cond · q p), ¬ C.IsDegenerateAt w) :
    M.IsConjugate τ p p ∧ IsOffZeroLocus M.boundary (M.θ p) w := by
  -- Otherwise we find a chart in which the pair degenerates.
  classical
  by_contra fails
  -- If `p` reduces off the boundary, then `τ` moves `p`, so `q` lies in another orbit.
  let Interior := IsOffZeroLocus M.boundary (M.θ p) w
  have apart (interior : Interior) (γ : M.Γ) (eq : γ • q = p) : False :=
    have fixes : M.IsConjugate τ p p := by simpa only [eq] using carries.smul γ
    fails ⟨fixes, interior⟩
  -- Take an affine chart in which `p` is integral; it contains `q` too. Let it be diagonal if `p`
  -- reduces off the boundary.
  obtain ⟨i₀, chart : InChart (M.θ p) i₀ w⟩ :=
    FunctionField.exists_inChart (M.ne_zero p) w
  let C : M.PairChart (cond · q p) :=
    { i₀
      diagonal := decide Interior
      θ_ne_zero := Bool.forall_bool.2 ⟨chart.1, carries.θ_ne_zero chart.1⟩
      smul_ne diagonal := apart (of_decide_eq_true diagonal) }
  exact off C
    { inChart := chart
      exists_inertia := ⟨τ, inertial, carries⟩
      diagonal_iff := decide_eq_true_iff }

namespace LevelLattice.SizeLE

open IntermediateField Module PadicPlace

variable {ι : Type} [Fintype ι] [DecidableEq ι] {L : M.LevelLattice ι}
  (size : L.SizeLE b) (hb : b ≤ σ.dim s) (hσ : σ.DimAbsorbs (2 ^ ·)) (top : σ (s + 40) ≤ H)
include size hb hσ top

/-! ### The ramification of a point without a Galois degeneration

Here `b ≤ σ.dim s` bounds the model and the lattice, and the exponents grow fast
(`2 ^ σ.dim s ≤ σ.dim (s + 1)`, by `hσ`). The point `p` has no Galois degeneration for the bound
`σ (s + 40)` (the hypothesis `unlinked`). Each set of places below has mass at most `H / σ s'`,
where `H` bounds `σ (s + 40)` and a height. A small factor in the mass costs a few steps of the
index `s'`, which goes down from `s + 30` to `s + 20`. The gap between `s + 30` and `s + 40` leaves
room for a variety through a pair of points on which the pair has no further equation up to a much
larger size. A pair is a map `x : Bool → Pt` with first point `x false`, so `(cond · q p)` is the
pair `(p, q)`. `LevelLattice` and `HasSmallMonodromy` are defined in `MonodromyCongruence`,
`HasGaloisDegeneration` and `LevelLattice.SizeLE` in `GaloisDegeneration`.

A picture of the diagonal case. Let `p` be a CM point of a modular curve `Y`, with invariant `j`,
and `j'` a conjugate that has no small relation with `j`; the family is `Y × Y`. At a ramified
prime where inertia takes `j` to `j'` the number `j - j'` is divisible, but the product formula
for it bounds the mass only by a multiple of the height `h`. On the cover of level `2 ^ m` the
diagonal splits into the graphs of the `γ ∈ SL₂(ℤ / 2 ^ m)`. At such a prime the pair meets only
graphs of `γ` that act as Galois conjugations. These lie in a coset of the Galois group of `p`,
which is abelian up to index two, so they are a small share of all `γ`. Hence some function
vanishes along them to an order that is a large multiple `1 / ε` of its degree, and the product
formula for its value gives a mass of about `ε h`.
-/

/-- The primes where a pair of points degenerates, in one affine chart `C`, are few. Let the pair be
defined over `k`, of height at most `σ (s + 30) H` in `C`. Let its first point have no Galois
degeneration (a family whose monodromy imitates its Galois group) for the bound `σ (s + 40)`, a term
of a fast growing sequence, and let `σ (s + 40) ≤ H`. Take the places where `k` has ramification
index at most `σ (s + 30)` and the pair degenerates in `C` (`IsDegenerateAt`): the first point
reduces into `C`, on the boundary exactly if `C` is a boundary chart, and inertia carries it to the
second. Their mass, the sum of the `log p` by places, is at most `H / σ (s + 30)`. -/
theorem outsideFewPlaces_not_isDegenerateAt [NumberField k]
    (unlinked : ¬ L.HasGaloisDegeneration (x false) (σ (s + 40))) (C : M.PairChart x)
    (hS : ∀ i, C.affinePoint x i ∈ k)
    (low : affineAbsLogHeight (C.affinePoint x) ≤ σ (s + 30) * H) :
    OutsideFewPlaces (H / σ (s + 30)) fun w ↦
      w.v.RamificationLE k (σ (s + 30)) → ¬ C.IsDegenerateAt w.v.ring := by
  -- We search for varieties on which the pair is generic for `c` more levels: the monodromy costs
  -- `5000 b²`, and Siegel's lemma `300`. The pair has at most `n` coordinates, so the search has at
  -- most `n + 1` steps of about this cost. Take them below the level `t` of a finer scale `υ`,
  -- between `σ (s + 30)` and `σ (s + 40)`.
  set c := 5000 * b ^ 2 + 300 with c_eq
  let n := 2 * (b + 1)
  let t := (c + 42 * n + 82) * (n + 1)
  obtain ⟨υ, le_inner : ∀ r, σ (s + 30) ≤ υ r, inner_le : ∀ r ≤ σ.dim (s + 30), υ r ≤ σ (s + 40)⟩ :=
    hσ.exists_growthScale_between_levels (s + 30)
  have t_le : υ t ≤ σ (s + 40) := inner_le t (by unfold t n c; small)
  have last : υ t ≤ H := top.trans' (mod_cast t_le)
  have nonneg : 0 ≤ H := (υ t).cast_nonneg.trans last
  -- From here on all levels are those of `υ`. Few varieties `𝓜 ∈ 𝒮` of level `r + 30` serve most
  -- places.
  obtain ⟨r, lt : n < r, r_le : r + 30 + c ≤ t, d, d_le : d ≤ n,
      𝒮 : Finset (SmallVarietyThrough _ d (υ (r + 30)) (υ (r + 30 + c))), few : 𝒮.card ≤ υ r,
      resolved : OutsideFewPlaces (H / υ r) fun w ↦
        (∀ i, C.affinePoint x i ∈ w.v.ring) → ∃ 𝓜 ∈ 𝒮, 𝓜.IsResolvedAt w.v.ring⟩ :=
    exists_outsideFewPlaces_isResolvedAt (C.affinePoint x) size.card_pair_le le_rfl last
  -- There is no Galois degeneration for the smaller bound `υ (r + 30 + c)` either. So the pair
  -- rarely degenerates where one of the varieties is resolved.
  have below : υ (r + 30 + c) ≤ σ (s + 40) := (υ.mono r_le).trans t_le
  have unlinked' : ¬ L.HasGaloisDegeneration (x false) (υ (r + 30 + c)) :=
    fun link ↦ unlinked (link.mono below)
  have d_le' : d ≤ υ.dim (r + 30) := υ.le_dim_of_le_add_two (by omega)
  have low' : affineAbsLogHeight (C.affinePoint x) ≤ υ (r + 30) * H := by grw [low, le_inner]
  have each (𝓜 : 𝒮) : OutsideFewPlaces (H / υ (r + 30)) fun w ↦ w.v.RamificationLE k (υ (r + 30)) →
      𝓜.1.IsResolvedAt w.v.ring → ¬ C.IsDegenerateAt w.v.ring :=
    C.outsideFewPlaces_not_isDegenerateAt_of_isResolvedAt 𝓜.1 size unlinked'
      (top := by grw [below, top]) hS d_le' le_rfl (ht := by omega) low'
  -- Add the masses, at the cost of the factor `υ (r + 30) / υ r` for the number of varieties.
  have all : OutsideFewPlaces (H / υ r) fun w ↦ ∀ 𝓜 : 𝒮, w.v.RamificationLE k (υ (r + 30)) →
      𝓜.1.IsResolvedAt w.v.ring → ¬ C.IsDegenerateAt w.v.ring :=
    .forall_of_card_le each nonneg (q := r) (by simpa) (levels := by omega)
  -- Return to the scale `σ`. Where the pair degenerates it is integral, so some `𝓜` is resolved
  -- there.
  have mass : H / υ n ≤ H / σ (s + 30) :=
    div_le_div_of_nonneg_left nonneg (σ.cast_pos _) (mod_cast le_inner n)
  refine ((resolved.and_of_lt all lt).trans_le mass).mono
    fun w ⟨some_resolved, none_degenerate⟩ ramification degenerate ↦ ?_
  obtain ⟨𝓜, mem, resolved_at⟩ := some_resolved degenerate.integral
  exact none_degenerate ⟨𝓜, mem⟩ (ramification.mono (le_inner _)) resolved_at degenerate

section

variable {p : Pt} (low : absLogHeight (M.θ p) ≤ H)
  (unlinked : ¬ L.HasGaloisDegeneration p (σ (s + 40)))
  {K : IntermediateField ℚ ℂ} [NumberField K] (ζ_mem : M.ζ ∈ K)
  {E : IntermediateField K ℂ} [FiniteDimensional K E] (hp : HasRatiosIn E (M.θ p))
  (degree_le : finrank K E ≤ σ (s + 20))
include low unlinked ζ_mem hp degree_le

/-- **A point and a conjugate rarely degenerate.** Let `p` be a point of a quotient `Γ\Pt` in
projective space that has no Galois degeneration (no degenerating family of pairs whose monodromy
quotients lie in the span of its Galois group) with generators below `σ (s + 40)`, a term of a fast
growing sequence. Let the quotient be defined over the number field `K`, and `p` over an extension
`E` of degree at most `σ (s + 20)`. Let `q` be a conjugate of `p` over `K`, and let `H` bound `h(p)`
and `σ (s + 40)`. Take the places at which `K` is unramified and the pair degenerates in a given
chart (`IsDegenerateAt`; at these inertia carries `p` to `q`). Their mass is at most
`H / σ (s + 30)`, where the places above a prime `l` together have the mass `log l`. -/
theorem outsideFewPlaces_not_isDegenerateAt_of_isConjugate {ρ : Gal(ℂ/K)} {q}
    (conjugate : M.IsConjugate ρ p q) (C : M.PairChart (cond · q p)) :
    OutsideFewPlaces (H / σ (s + 30)) fun w ↦
      K ≤ w.v.inertiaField → ¬ C.IsDegenerateAt w.v.ring := by
  -- Both points are defined over `F = E · ρ E`, which has small degree.
  let F := E ⊔ E.map ρ.toAlgHom
  have : FiniteDimensional K F := finiteDimensional_sup ..
  have F_le : finrank K F ≤ σ (s + 30) := by
    grw [finrank_sup_le, ← (E.equivMap _).toLinearEquiv.finrank_eq, degree_le]
    small
  let k := F.restrictScalars ℚ
  have : NumberField k := .of_module_finite K F
  have ratios : HasRatiosIn k (M.θ p) := hp.mono (le_sup_left (a := E))
  -- Each coordinate is `ζ`, a coordinate of `p` or a conjugate of one.
  have rational : ∀ c, C.affinePoint (cond · q p) c ∈ k
    | (_, none) => F.algebraMap_mem ⟨_, ζ_mem⟩
    | (false, some i) => ratios i C.i₀
    | (true, some i) => le_sup_right (a := E) ⟨_, hp i C.i₀, congrFun (conjugate.comp_ratio _) i⟩
  have height_le : ∀ c, absLogHeight₁ (C.affinePoint (cond · q p) c) ≤ H
    | (_, none) => calc
      absLogHeight₁ M.ζ ≤ 2 * b :=
        absLogHeight₁_le_of_mem_smallPolyRoots_empty size.ζ_mem_smallPolyRoots
      _ ≤ σ (s + 40) := by small
      _ ≤ H := top
    | (j, some i) => calc
      absLogHeight₁ (M.ratio C.i₀ (cond j q p) i) = absLogHeight₁ (M.ratio C.i₀ p i) := by
        cases j <;> simp [← conjugate.comp_ratio]
      _ ≤ absLogHeight (M.θ p) := ratios.absLogHeight₁_div_le ..
      _ ≤ H := low
  have pair_le : affineAbsLogHeight (C.affinePoint (cond · q p)) ≤ σ (s + 30) * H :=
    affineAbsLogHeight_le_mul (size.card_pair_le.trans (by small)) height_le
      ((absLogHeight_nonneg _).trans low)
  -- Where `K` is unramified, the degree of `F` bounds its ramification.
  exact (size.outsideFewPlaces_not_isDegenerateAt hb hσ top unlinked C rational pair_le).mono
    fun w off unramified ↦
      off ((ramificationLE_one unramified).of_finrank_mul_le (by simpa using F_le))

/-- **A point is rarely ramified and rarely meets the boundary.** Let `p` have no Galois
degeneration (a family whose monodromy imitates its Galois group) for the bound `σ (s + 40)`, a term
of a fast growing sequence. Let the model be defined over the number field `K`, and `p` over an
extension `E` of degree at most `σ (s + 20)`. Let `H` bound `h(p)` and `σ (s + 40)`. Outside a set
of places of mass at most `H / σ (s + 20)`, at each place where `K` is unramified, inertia fixes the
image of `p` in projective space and `p` reduces off the boundary. Here the places above a prime `l`
together have the mass `log l`. -/
theorem outsideFewPlaces_hasRatiosIn_inertiaField :
    OutsideFewPlaces (H / σ (s + 20)) fun w ↦ K ≤ w.v.inertiaField →
      HasRatiosIn w.v.inertiaField (M.θ p) ∧ IsOffZeroLocus M.boundary (M.θ p) w.v.ring := by
  -- Each embedding `φ` of `E` extends to some `ρ φ`, which carries `p` to a point `q φ`.
  choose ρ ρ_eq using fun φ : E →ₐ[K] ℂ ↦ exists_algEquiv_extend_of_isAlgebraic φ
  have fixes (φ) : ρ φ M.ζ = M.ζ := (ρ φ).commutes ⟨_, ζ_mem⟩
  choose q proportional using fun φ ↦ M.exists_proportional (ρ φ) (fixes φ) p
  have conjugate (φ) : M.IsConjugate (ρ φ) p (q φ) := ⟨fixes φ, proportional φ⟩
  -- Each pair `p`, `q φ` rarely degenerates in a given chart.
  let Chart := Σ φ, M.PairChart (cond · (q φ) p)
  have each (C : Chart) : OutsideFewPlaces (H / σ (s + 30)) fun w ↦
      K ≤ w.v.inertiaField → ¬ C.2.IsDegenerateAt w.v.ring :=
    size.outsideFewPlaces_not_isDegenerateAt_of_isConjugate hb hσ top low unlinked ζ_mem hp
      degree_le (conjugate C.1) C.2
  -- There are few such pairs and charts, so the masses can be added.
  have injective : Function.Injective fun C : Chart ↦ (C.1, C.2.diagonal, some C.2.i₀) := by
    rintro ⟨_, ⟨⟩⟩ ⟨_, ⟨⟩⟩ ⟨⟩
    rfl
  have := Fintype.ofInjective _ injective
  have card_le : Fintype.card Chart ≤ σ (s + 23) := by
    grw [Fintype.card_le_of_injective _ injective, Fintype.card_prod, AlgHom.card, degree_le,
      size.card_pair_le]
    small
  refine (OutsideFewPlaces.forall_of_card_le each ((Nat.cast_nonneg _).trans top) card_le
    (levels := by omega)).mono fun w off unramified ↦ ?_
  -- At another place an inertia element carries `p` to the point of the embedding that it induces.
  -- So it fixes `p`, which is off the boundary.
  have fixed (τ : w.v.inertia) :
      M.IsConjugate τ p p ∧ IsOffZeroLocus M.boundary (M.θ p) w.v.ring := by
    let τ' : Gal(ℂ/K) := .ofRingEquiv (f := τ) fun a ↦ unramified a.2 τ
    let φ := τ'.toAlgHom.comp E.val
    obtain ⟨i₀, ne⟩ := Function.ne_iff.1 (M.ne_zero p)
    -- The coordinates of `p` lie in `E`, where `τ'` and `ρ φ` agree.
    have image (i) : τ' (M.ratio i₀ p i) = M.ratio i₀ (q φ) i := calc
      _ = ρ φ (M.ratio i₀ p i) := (ρ_eq φ ⟨_, hp i i₀⟩).symm
      _ = _ := congrFun ((conjugate φ).comp_ratio i₀) i
    have moves : M.IsConjugate τ p (q φ) := isConjugate_of_map_ratio ne (unramified ζ_mem τ) image
    exact moves.self_of_forall_not_isDegenerateAt τ.2.mem_inertia (off ⟨φ, ·⟩ unramified)
  exact ⟨fun i i₀ τ ↦ congrFun ((fixed τ).1.comp_ratio i₀) i, (fixed 1).2⟩

end

/-! ### The height -/

omit hσ top

variable (szpiro : HasSzpiroBound M.θ b) [NumberField k] {y : Pt} (hy : HasRatiosIn k (M.θ y))
  (degree_le : finrank ℚ k ≤ σ s)
include szpiro hy degree_le

/-- **Dichotomy.** Let the model and the lattice have size `b ≤ σ.dim s`, and let the model satisfy
the inequality of Szpiro type `HasSzpiroBound` with the constant `b`. A point `y` over a field of
degree at most `σ s` has height at most `σ (s + 40)`, or it has a Galois degeneration whose
monodromy quotients span a space with generators of entries at most `σ (s + 40)`, after an admitted
change of basis. In use the exponents `σ.dim` depend on the model alone and each of the forty steps
is a power, so the bound is `(deg y + 2) ^ c` with `c` independent of `y`. The hypothesis `hσ` makes
the exponents grow fast (`2 ^ σ.dim s ≤ σ.dim (s + 1)`). -/
theorem height_le_or_hasGaloisDegeneration (hσ : σ.DimAbsorbs (2 ^ ·)) :
    absLogHeight (M.θ y) ≤ σ (s + 40) ∨ L.HasGaloisDegeneration y (σ (s + 40)) := by
  refine or_iff_not_imp_right.2 fun unlinked ↦ ?_
  -- Suppose that there is no degeneration. Let `k₀ ⊆ k` be the least field over which the point is
  -- defined.
  let k₀ := sInf {F : IntermediateField ℚ ℂ | HasRatiosIn F (M.θ y)}
  have ratios : HasRatiosIn k₀ (M.θ y) := fun i j ↦ mem_sInf.2 fun _ hF ↦ hF i j
  have le : k₀ ≤ k := sInf_le hy
  have : NumberField k₀ := numberField_of_le le
  have d_le : finrank ℚ k₀ ≤ σ (s + 1) := (finrank_le_of_le_right le).trans (by small)
  -- The field `K = ℚ(ζ)` of the model has small degree and discriminant, and `E = K k` has small
  -- degree over it.
  let K := adjoin ℚ (({M.ζ} : Finset ℂ) : Set ℂ)
  have ζ_small : M.ζ ∈ smallPolyRoots (σ s) ∅ :=
    smallPolyRoots_mono (by small) subset_rfl size.ζ_mem_smallPolyRoots
  obtain ⟨_, K_le : finrank ℚ K ≤ σ (s + 1), discr_le : (discr K).natAbs ≤ 2 ^ σ (s + 10)⟩ :=
    exists_finrank_adjoin_le_and_discr_le (T := {M.ζ}) (size.pos.trans_le hb) (by simpa)
  let E := extendScalars (le_sup_left : K ≤ K ⊔ k)
  have : NumberField E := inferInstanceAs (NumberField (K ⊔ k :))
  have E_le : finrank K E ≤ σ (s + 20) :=
    (finrank_top_le_finrank_of_isScalarTower ℚ K E).trans ((finrank_sup_le K k).trans (by small))
  -- Suppose that the height `h` exceeds `σ (s + 40)`. Then the mass of the places that ramify in
  -- `k₀` is a small share of it.
  by_contra! large
  set h := absLogHeight (M.θ y)
  have relative : OutsideFewPlaces (h / σ (s + 20)) fun w ↦
      K ≤ w.v.inertiaField → k₀ ≤ w.v.inertiaField :=
    (size.outsideFewPlaces_hasRatiosIn_inertiaField hb hσ large.le le_rfl unlinked
      (subset_adjoin _ _ (by simp)) (E := E) (hy.mono (le_sup_right : k ≤ K ⊔ k)) E_le).mono
      fun _ fixes base ↦ sInf_le (fixes base).1
  have log_le : Real.log (discr K).natAbs ≤ σ (s + 10) := by small
  have base : OutsideFewPlaces (h / σ (s + 20)) (K ≤ ·.v.inertiaField) :=
    (OutsideFewPlaces.le_inertiaField K).of_le_size log_le large.le (by omega)
  let B := h / σ (s + 12)
  have few : OutsideFewPlaces B (k₀ ≤ ·.v.inertiaField) :=
    (base.and_of_lt relative (by omega)).mono fun _ ⟨base, imp⟩ ↦ imp base
  -- By Szpiro's inequality this mass `B ≥ 1` bounds the height, so `h + 1 ≤ h`.
  have height_le : h ≤ b * degreeDiscrError k₀ b := szpiro k₀ y ratios
  have pos := σ.cast_pos (s + 12)
  have one_le : 1 ≤ B := (one_le_div pos).2 (by grw [← large, σ.mono (by omega : s + 12 ≤ s + 40)])
  have contradiction := calc
    h + 1 ≤ σ (s + 11) * (B + B) := by
      grw [height_le, few.mul_degreeDiscrError_le (by small) d_le, one_le]
    _ = 2 * σ (s + 11) * B := by ring
    _ ≤ σ (s + 12) * B := mul_le_mul_of_nonneg_right (by small) few.nonneg
    _ = h := mul_div_cancel₀ h pos.ne'
  linarith

end LevelLattice.SizeLE

end UniformizedModel


