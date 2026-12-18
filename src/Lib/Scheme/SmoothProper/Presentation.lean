import Lib.Elimination.Specialization.GenericUpTo
import Lib.Birational.Growth
import Lib.Combinatorics.CardBound
import Lib.Scheme.SmoothProper.TopForm
import Lib.Derivation.Jacobian

/-!
# Explicit presentations of three divisors on a smooth proper variety

This file shows that the effective form of Vojta's conjecture applies to every variety: the finite
presentation in terms of which its constants are stated always exists.

Let `V` be a smooth proper variety over a number field `k`, with a canonical divisor `K`, any
divisor `D` and a big divisor `A`. A presentation of size `g` (`Presentation`) consists of an atlas
(a finite affine cover with coordinates, some of which form a transcendence basis `τ`), local
equations of the three divisors, a top form `φ dτ` with divisor `K`, and `dim V + 1` sections of
some `m A` with algebraically independent ratios. Each of these functions satisfies with `τ` a
nonzero integer polynomial of degree at most `g` and `ℓ¹`-norm at most `2 ^ g`. Such a presentation
exists for some `g` (`exists_presentation_of_bounded_size`), since there are finitely many functions
and each is algebraic over `ℚ(τ)`. The sections exist because `A` is big (`exists_isBigBy`). The
result is used in `New.Vojta.Inequality.Scheme.Constants`.
-/

open AlgebraicGeometry Module Set Filter FunctionField NumberField Size

namespace SmoothProperVariety

variable {k : Type} [Field k] [NumberField k] {V : SmoothProperVariety k} {K D A : V.Divisor}

/-! ### Atlases -/

omit [NumberField k] in
/-- Let `U` be an affine open set that is nonempty, as the point `x` witnesses. For all large `s`
there are `s` functions that generate the ring of functions regular on `U` as a `k`-algebra
(`IsCoordinates`). -/
theorem eventually_exists_isCoordinates {U : V.X.affineOpens} {x : V.X} (hx : x ∈ U.1) :
    ∀ᶠ s in atTop, ∃ t : Fin s → V.K, IsCoordinates U t := by
  -- List `1` and the members of a set `S` that generates the ring `R` of `U`.
  obtain ⟨R, chart⟩ := V.isModel.exists_isAffineChart_of_isAffineOpen U.2 hx
  obtain ⟨S, generates⟩ := R.fg_iff_finiteType.2 chart.toAffineChart.finiteType
  filter_upwards [eventually_ge_atTop (insert 1 S : Set V.K).ncard] with s le
  obtain ⟨t, range_eq⟩ := (S.finite_toSet.insert 1).exists_range_eq ⟨1, by simp⟩ le
  exact ⟨t, (isCoordinates_iff chart).2 (by rw [range_eq, Algebra.adjoin_insert_one, generates])⟩

/-- For finitely many divisors there is an atlas with nonempty charts such that each divisor `D a`
has an equation `f a i` on the whole of each chart `U i`. -/
theorem exists_atlas_isEquationOn {ι : Type*} [Finite ι] (D : ι → V.Divisor) :
    ∃ (q s : ℕ) (𝒜 : V.Atlas q s) (f : ι → Fin (q + 1) → V.K), (∀ i, ∃ x, x ∈ (𝒜.U i).1) ∧
      ∀ a i, (D a).IsEquationOn (𝒜.U i) (f a i) := by
  -- The equations at `x` serve on an affine neighbourhood `U x`; finitely many of these cover.
  have chart (x : V.X) : ∃ U : V.X.affineOpens, x ∈ U.1 ∧
      ∀ a, (D a).IsEquationOn U ((D a).eqn x) := by
    choose W mem ratio using fun a ↦ (D a).locally x
    obtain ⟨U, affine, hx, subset⟩ := exists_isAffineOpen_mem_and_subset (x := x)
      (U := ⟨_, isOpen_iInter_of_finite fun a ↦ (W a).isOpen⟩) (mem_iInter.2 mem)
    exact ⟨⟨U, affine⟩, hx, fun a y hy ↦ ratio a y (mem_iInter.1 (subset hy) a)⟩
  choose U mem equation using chart
  obtain ⟨q, p, covers⟩ := exists_fin_cover mem
  -- Choose the same number of coordinates on each chart. Those of the first chart include étale
  -- coordinates at a point, which form a transcendence basis.
  have large : ∀ᶠ s in atTop, ∀ i, ∃ t : Fin s → V.K, IsCoordinates (U (p i)) t :=
    eventually_all.2 fun i ↦ eventually_exists_isCoordinates (mem (p i))
  obtain ⟨s, hs⟩ := large.exists
  choose t coordinates using hs
  obtain ⟨base, etale⟩ := (coordinates 0).exists_isLocalCoordinates_localRing (mem (p 0))
  let 𝒜 : V.Atlas q s :=
    { U := U ∘ p
      t, base, covers, coordinates
      independent := etale.basis.1.restrictScalars (algebraMap ℚ k).injective }
  exact ⟨q, s, 𝒜, _, fun i ↦ ⟨p i, mem (p i)⟩, fun a i ↦ equation (p i) a⟩

/-! ### Big divisors -/

/-- **A multiple of a big divisor gives a generically finite map to projective space.** If `A` is
big and `n = dim V`, then for some `m > 0` there are sections `σ 0 ≠ 0`, `σ 1`, …, `σ n` of `m A`
whose `n` ratios `σ l / σ 0` are algebraically independent over `k`; this is what `IsBigBy` says. -/
theorem exists_isBigBy (hA : A.IsBig) : ∃ (m : ℕ) (σ : _), A.IsBigBy m σ := by
  -- Take equations `a i` of `A` on the charts of an atlas. The poles of a section of `m A` are at
  -- most `m` times those of their inverses.
  obtain ⟨q, s, 𝒜, a, -, equation⟩ := exists_atlas_isEquationOn ![A]
  have subset (m : ℕ) : {f | A.IsSection m f} ⊆ polesLE k (a 0)⁻¹ m := fun f hf ↦
    mem_polesLE_of_forall_valuation_le fun O hO ↦ by
      obtain ⟨i, x, hx, -, centre⟩ := 𝒜.exists_localRing_le (hO.of_tower ℚ)
      exact ⟨_, pow_mem_polesLE i, hf.valuation_le (equation 0 i) hx centre⟩
  obtain ⟨c, c_pos, big⟩ := hA
  obtain ⟨m, m_pos, ⟨g, hg, ne⟩, algebraic⟩ :=
    exists_isAlgebraic_fieldOfRatios 𝒜.isTranscendenceBasis subset c_pos big
  -- The sections are `g` and `g y` for a transcendence basis `y`.
  obtain ⟨y, basis, mem⟩ := 𝒜.isTranscendenceBasis.exists_forall_mul_mem ne algebraic
  exact ⟨m, Fin.cons g (g * y ·), m_pos, ne, Fin.cases hg mem, by simpa [ne] using basis.1⟩

/-! ### The presentation -/

variable (D) in
/-- **Divisors on a variety can be given by equations of bounded degree and height.** Let `K` be
canonical and `A` big. For some `g` there is a term of `Presentation K D A g`: `q + 1` affine charts
with `s` coordinates each, those of the first chart including a transcendence basis `τ`; local
equations of `K`, `D` and `A`; a form `φ dτ` with divisor `K`; and `dim V + 1` sections of some
`m A` with algebraically independent ratios.
Here `q + s` and `m` are at most `g`, and each of these functions satisfies with
`τ` a nonzero integer polynomial of degree at most `g` and `ℓ¹`-norm at most `2 ^ g`. -/
theorem exists_presentation_of_bounded_size (hK : K.IsCanonical) (hA : A.IsBig) :
    ∃ g, Nonempty (Presentation K D A g) := by
  -- Choose an atlas, local equations, a form and sections: finitely many functions in all.
  obtain ⟨q, s, 𝒜, f, nonempty, equation⟩ := exists_atlas_isEquationOn ![K, D, A]
  obtain ⟨ω, hω⟩ := hK
  obtain ⟨φ, rfl⟩ : ∃ φ : V.K, φ • topWedge k 𝒜.τ = ω :=
    𝒜.isTranscendenceBasis.exists_smul_topWedge_eq ω
  obtain ⟨m, σ, big⟩ := exists_isBigBy hA
  -- Every large `g` bounds all their sizes.
  have basis : IsTranscendenceBasis ℚ 𝒜.τ :=
    (Algebra.IsAlgebraic.isTranscendenceBasis_iff ℚ k).2 𝒜.isTranscendenceBasis
  have algebraic (a : V.K) : ∀ᶠ g in atTop, IsAlgebraicOfSize g 𝒜.τ a :=
    (eventually_mem_smallPolyRoots (basis.isAlgebraic_field.isAlgebraic a)).mono
      fun _ ↦ (exceptional_optionElim_iff basis.1).2
  have large : ∀ᶠ g in atTop, q + s ≤ g ∧ m ≤ g ∧ (∀ i j, IsAlgebraicOfSize g 𝒜.τ (𝒜.t i j)) ∧
      IsAlgebraicOfSize g 𝒜.τ φ ∧ (∀ a i, IsAlgebraicOfSize g 𝒜.τ (f a i)) ∧
      ∀ l, IsAlgebraicOfSize g 𝒜.τ (σ l) := by
    simp only [eventually_and, eventually_all, eventually_ge_atTop, algebraic,
      implies_true, and_self]
  obtain ⟨g, card_le, m_le, size_t, size_φ, size_f, size_σ⟩ := large.exists
  have isEquation (a i) : 𝒜.IsEquationOfSize g (![K, D, A] a) i (f a i) :=
    ⟨equation a i, size_f a i⟩
  exact ⟨g, ⟨{
    q, s, φ, m, σ, nonempty
    atlas := 𝒜
    κ := f 0
    h := f 1
    a := f 2
    size := ⟨card_le, size_t⟩
    form := ⟨hω, size_φ⟩
    equations i := ⟨isEquation 0 i, isEquation 1 i, isEquation 2 i⟩
    sections := ⟨big, m_le, size_σ⟩ }⟩⟩

end SmoothProperVariety
