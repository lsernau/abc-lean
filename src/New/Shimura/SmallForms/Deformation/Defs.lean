import Lib.Automorphic.Holomorphic.Slash
import Lib.Elimination.Specialization.Moved
import New.Shimura.SmallForms.SmallTestValues
import New.Shimura.SmallForms.WronskianPowers

/-!
# Deformations of forms with their Hecke correspondences

This file defines the objects of the rigidity proof behind `SmallForms.Main`: an arithmetic quotient
cannot be deformed together with its Hecke correspondences. Let the coefficients of their equations,
the *constants* `a`, vary along an analytic arc that keeps their integer relations of bounded size.
Then the values `(θ ∣ b)(y₀)` of forms at Hecke translates of the base point, which are among the
constants, do not vary (`Rigidity`). A coordinate that no such arc moves is algebraic, with a
bounded equation; this is why only equations of bounded size are used. The plan is that of Faltings'
proof that `Γ \ X` is defined over `ℚ̄`.

Let `θ` be cusp forms of weight `k` on a hermitian symmetric domain `X` of dimension `N` with base
point `y₀`, `H` the rational automorphisms of bounded denominator (*Hecke maps*), and `f ∣ b` the
slash operator. Weight `k` means that `f (dz₁ ∧ ⋯ ∧ dz_N) ^ k` is invariant (classical weight `2 k`
on the upper half plane). The vector `Θ = (a, x, G)` lists the constants, forms `x ⊇ θ` for a
subgroup `L` of high level, and the powers `G_I = ω W_I ^ k` of their Wronskians
(`HeckeCoordinates`). The *graph* of `b ∈ H` is the weighted cone over the pairs `(Θ, Θ ∣ b)`. Let
`a'` keep the integer relations of `a` of bounded *size* (degree and logarithmic `ℓ¹`-norm). The
*moved graph* over `a'` consists of the solutions with `θ ≠ 0` of the integer equations of bounded
size of the graph, with `a'` in place of `a` (`IsOnMovedGraph`).

Picture: for `b : z ↦ p z` the graph is the curve `∑ a_mn X ^ m Y ^ n = 0` of the `(j(z), j(p z))`.
Forget that the `a_mn` are integers and adjoin them as coordinates; the equation then cuts out a
family of plane curves, the moved graphs. On a modular curve `G_I = ω x₀ ^ (2 k) (dt/dz) ^ k` for
`t = x₁ / x₀`. The `G_I` turn two analytic facts into algebraic ones that survive the move: `t` is a
local coordinate where `G_I ≠ 0`, and `θ` is small against `G ^ 2` at the cusps. Bounds are terms of
a fast growing sequence `σ` (`GrowthScale`). The proof goes on in `Cones`, `Existence`, `Family`,
`Transition`, `Rigidity`; the coordinates are chosen in `Main`.
-/

open Matrix Set Topology Filter Metric MvPolynomial Size

noncomputable section

namespace HermitianDatum

variable {n : ℕ} {D : HermitianDatum n} {κ : Type} [Fintype κ]

variable (D) in
/-- Cusp forms `x_l` for a group `L` of high level that extend the cusp forms `θ` of weight `k` for
`Λ`. They give weighted homogeneous coordinates `Θ = (a, x, G)`, of degrees `0`, `1` and
`(N + 1) k + 1` with `N = D.dim`, for the Hecke correspondences `y ↦ (y, b y)`, `b` of denominator
at most `σ (u + 300)`. In them the correspondences have equations of bounded degree and height over
`ℤ[a]`.

* `G_I = ω W_I ^ k`, where `W_I` is the Wronskian of `x_(I 0), …, x_(I N)` (`wronskianPowers`).
  These forms are projective local coordinates where `G_I ≠ 0`, and the `G_I ^ 2` bound the `θ_i`
  (`isBigO`), so also `θ_i` times any other coordinate (`Cones`). The number `ω` makes `G_J`, for
  the forms `θ_(J l)`, equal to `1` at `y₀` (`one`).
* The constants `a_j` are the values of the `x_l` and `G_I` at many points `w y₀` (`constants`), so
  the equations follow by Cramer's rule.

The data are the forms (`ν`, `x`, `f`, `J`), the group `level` and the number `ω`; the other
fields are conditions. All bounds are terms `σ (u + c)` of a fast growing sequence. The offsets `c`
only leave room between successive choices: `0` for the `θ_i`, `300` for the denominators of the
`b`, `310` for the level of `L`, `340` for the embedding by `x`, `1280` for the denominators of the
`w`, `1300` for the number of constants, `1340` for the equations of the graphs and `1420` for the
relations that an arc keeps. -/
structure HeckeCoordinates (Λ : Subgroup D.aut) (k : ℕ) (θ : (Fin n → ℝ) → κ → ℂ)
    (σ : GrowthScale) (u : ℕ) where
  /-- The `θ_i` embed `Λ \ X`, and `σ u` bounds them, the Lie algebra and its base point. -/
  tested : D.HasSmallTestValues Λ k θ σ u
  /-- The index set of the forms `x_l`. -/
  ν : Type
  [fintype : Fintype ν]
  /-- The forms `x_l`. -/
  x : (Fin n → ℝ) → ν → ℂ
  /-- An index map, not a form: `f i` is the place of `θ_i` among the `x_l`. -/
  f : κ → ν
  /-- The form with the index `f i` is `θ_i`. -/
  x_f (y i) : x y (f i) = θ y i
  /-- The group `L` for which the `x_l` are forms. -/
  level : Subgroup D.aut
  /-- `L` lies in the principal congruence subgroup of level `σ (u + 310)`, far above the squares of
  the denominators of the Hecke maps. This makes `(x, x ∣ b)` embed the graph of `b`
  (`mem_conjInto_of_eq_smul`), and makes the Wronskians of `x` bound `θ` (`isBigO`). -/
  deep : level ≤ D.congruenceSubgroup (σ (u + 310))
  /-- The `x_l` embed `L \ X` in projective space, and `σ (u + 340)` bounds their weight and number
  and the index of `L`. -/
  embeds : D.IsEmbeddingOfSizeLE level k (σ (u + 340)) x
  /-- The places among the `θ_i` of `N + 1` forms that are local coordinates at `y₀`. -/
  J : Fin (D.dim + 1) → κ
  /-- The factor in `G_I = ω W_I ^ k`. -/
  ω : ℂ
  /-- The normalisation `G_J(y₀) = 1`. It pins down `ω`, which the forms do not determine. -/
  one : D.wronskianPowers k x ω D.base (f ∘ J) = 1

namespace HeckeCoordinates

attribute [instance] fintype

variable {Λ k} {θ : (Fin n → ℝ) → κ → ℂ} {σ u} (𝓒 : D.HeckeCoordinates Λ k θ σ u)

/-- The Hecke maps: the rational automorphisms of denominator at most `σ (u + 300)`. -/
local notation "H" => autDenLE D (σ (u + 300))
/-- A holomorphic chart of the whole domain onto a bounded domain in `ℂ^N`, with `y₀` at `0`, chosen
once and for all. -/
local notation "𝐜" => fixedChart D

instance : 𝓒.level.FiniteIndex := 𝓒.embeds.finiteIndex

instance : Nonempty 𝓒.ν := ⟨𝓒.f (𝓒.J 0)⟩

theorem ω_ne_zero : 𝓒.ω ≠ 0 := left_ne_zero_of_mul_eq_one 𝓒.one

include 𝓒 in
/-- Some Hecke map fixes `y₀` and has powers that approach all rotations about `y₀`. -/
theorem exists_generatesRotations : ∃ δ : H, D.GeneratesRotations (δ.1.1.map (↑)) := by
  obtain ⟨δ, hδ : δ ∈ D.autDenLE (σ (u + 200)), rotations⟩ :=
    𝓒.tested.exists_generatesRotations 𝓒.tested.dimAbsorbs
  exact ⟨⟨δ, autDenLE_mono (by small) hδ⟩, rotations⟩

/-- In Petersson norms `|θ_i| ≤ C |G| ^ 2`, where `|G|` is the largest `|G_I|`. This makes the moved
graphs proper over their first point, and bounds the deformed forms (`Deformation.Family`). -/
theorem isBigO (i) : D.peterssonNorm k (θ · i) =O[𝓟 D.domain]
    (D.peterssonNorm (k * D.wronskianDegree k) (D.wronskianPowers k 𝓒.x 𝓒.ω) · ^ 2) := by
  -- The level of `L` is far above the index of `Λ`, so the Wronskians decay more slowly than `θ_i`.
  have hθ := 𝓒.tested
  have := hθ.finiteIndex
  have below : D.IsBelowWronskians k 𝓒.x (𝓒.f i) :=
    isBelowWronskians hθ.discrLE hθ.le_weight (by small) hθ.weight_le 𝓒.deep
      𝓒.embeds.toSpansCuspForms hθ.index_le (by simpa [𝓒.x_f] using hθ.mem_boundedForms i)
  simpa only [𝓒.x_f] using below.isBigO 𝓒.ω_ne_zero

/-- The vector `(x, G)` of the forms and the powers of their Wronskians. -/
local notation "𝔉" => fun y ↦ x 𝓒 y ⊕ᵥ wronskianPowers k D (x 𝓒) (ω 𝓒) y
/-- Their degrees `1` and `(N + 1) k + 1`: the function `𝔉_o` has the weight `k * d o`. -/
local notation "d" => (1 ⊕ᵥ fun _ ↦ wronskianDegree D k : _ → ℕ)

/-- The *constants*, the numbers over which the Hecke correspondences have small equations, as
`(j(τ), j(p τ))` has over the coefficients of `Φ_p`. They are the values at the base point of the
translates `x_l ∣ w` and `G_I ∣ w` by all rational automorphisms `w` of denominator at most
`σ (u + 1280)` (`heckeValue`). This bound is so large that a form of bounded weight is determined
by its values at the points `w y₀`; so Cramer's rule writes the relations between forms with these
coefficients. -/
def constants : Set ℂ :=
  ⋃ w ∈ D.autDenLE (σ (u + 1280)), range fun o ↦ D.heckeValue (k * d o) (𝔉 · o) w

/-- The vector `a` of the constants, each indexed by itself. An arc moves its entries. -/
abbrev a : 𝓒.constants → ℂ := Subtype.val

/-- The index set of the coordinates: constants, forms, powers of Wronskians. The maps `const`,
`form` and `wronskianPower` give the indices of `a_j`, `x_l` and `G_I`, and `form ∘ f` those of the
`θ_i`. A pair of vectors `w = (z, z')` is a function on `ι ⊕ ι`, with `z = w ∘ .inl` and
`z' = w ∘ .inr`; so `w ∘ .inr ∘ form ∘ f` is the `θ`-part of `z'`. -/
abbrev ι := 𝓒.constants ⊕ 𝓒.ν ⊕ (Fin (D.dim + 1) → 𝓒.ν)

/-- The vector `Θ = (a, x, G)` of all coordinates, a function on the domain. -/
def Θ (y : Fin n → ℝ) : 𝓒.ι → ℂ := 𝓒.a ⊕ᵥ 𝔉 y

/-- The degrees of the three kinds of coordinates: the function `Θ_i` has the weight `k * deg i`. -/
abbrev deg : 𝓒.ι → ℕ := 0 ⊕ᵥ d

/-- No coordinate of a pair of vectors has a larger degree than the `G_I`. -/
theorem deg_le : ∀ i, (𝓒.deg ⊕ᵥ 𝓒.deg) i ≤ D.wronskianDegree k := by simp

/-- The index of the constant `a_j`. -/
abbrev const : 𝓒.constants → 𝓒.ι := .inl

/-- The index of the form `x_l`. -/
abbrev form (l : 𝓒.ν) : 𝓒.ι := .inr (.inl l)

/-- The index of `G_I`, which is `ω` times the `k`-th power of the Wronskian of the `x_(I l)`. -/
abbrev wronskianPower (I : Fin (D.dim + 1) → 𝓒.ν) : 𝓒.ι := .inr (.inr I)

@[simp] theorem Θ_const (y j) : 𝓒.Θ y (.inl j) = j := rfl

theorem Θ_f (y i) : 𝓒.Θ y (𝓒.form (𝓒.f i)) = θ y i := 𝓒.x_f y i

/-- The equation `G_I = ω W_I ^ k`. -/
theorem Θ_wronskianPower (y I) :
    𝓒.Θ y (𝓒.wronskianPower I) =
      𝓒.ω * 𝐜.wronskian (fun l y ↦ 𝓒.Θ y (𝓒.form (I l))) y ^ k := rfl

/-- The coordinate `Θ_i` is a form for `L` of weight `k * deg i`, with bounded Petersson norm. -/
theorem mem_boundedForms : ∀ i, (𝓒.Θ · i) ∈ D.boundedForms 𝓒.level (k * 𝓒.deg i)
  | .inl j => SetLike.algebraMap_mem_graded (D.boundedForms _) j.1
  | .inr (.inl l) => by simpa using! 𝓒.embeds.mem_boundedForms l
  | .inr (.inr I) => wronskianPowers_mem_boundedForms 𝓒.embeds.mem_boundedForms I

/-- The identity is a Hecke map. -/
@[simps] instance : One H := ⟨1, one_mem_autDenLE (σ.one_le _)⟩

/-- The inverse of a Hecke map is a Hecke map. -/
@[simps] instance : InvolutiveInv H where
  inv b := ⟨b⁻¹, inv_mem_autDenLE b.2⟩
  inv_inv b := Subtype.ext (inv_inv b.1)

/-- The vector `(Θ ∣ g)(y)`: the slash operator of `g` applied to each coordinate `Θ_i` in its
weight `k * deg i`. It represents the point `g y` (`translate_eq`). -/
def translate (g : Matrix (Fin n) (Fin n) ℝ) (y : Fin n → ℝ) (i : 𝓒.ι) : ℂ :=
  D.slash (k * 𝓒.deg i) g (𝓒.Θ · i) y

/-- For `w` of denominator at most `σ (u + 1280)` all entries of `(Θ ∣ w)(y₀)` are constants. -/
theorem translate_base_mem {w} (hw : w ∈ D.autDenLE (σ (u + 1280))) :
    ∀ i, 𝓒.translate (w.1.map (↑)) D.base i ∈ 𝓒.constants
  | .inl j => by simp [translate, slash]
  | .inr o => mem_biUnion hw ⟨o, rfl⟩

/-- The forms `x_l` and `G_I` take only finitely many values at the Hecke translates of the base
point that define `constants`: at most `σ (u + 1300)`, a term of the fast growing sequence shortly
after the bound `σ (u + 1280)` for the denominators. So the constants can serve as coordinates. -/
theorem finite_constants : 𝓒.constants.Finite ∧ 𝓒.constants.ncard ≤ σ (u + 1300) := by
  have ⟨finite, few⟩ : 𝓒.constants.Finite ∧ 𝓒.constants.ncard ≤ σ (u + 1285) * Fintype.card _ :=
    finite_heckeValues (𝓒.embeds.index_le.trans (by small)) (by small [𝓒.tested.discrLE.dim_le])
      fun o ↦ (𝓒.mem_boundedForms (.inr o)).2.1
  refine ⟨finite, few.trans ?_⟩
  -- There are `#ν` forms `x_l` and `#ν ^ (N + 1)` forms `G_I`.
  calc _ = σ (u + 1285) * (Fintype.card 𝓒.ν + Fintype.card 𝓒.ν ^ (D.dim + 1)) := by simp
    _ ≤ _ := by small [𝓒.embeds.card_le, 𝓒.tested.dim_domain_le]

instance : Fintype 𝓒.constants := 𝓒.finite_constants.1.fintype

/-- A pair of vectors has at most `σ (u + 1310)` coordinates. -/
theorem card_le : Fintype.card (𝓒.ι ⊕ 𝓒.ι) ≤ σ (u + 1310) := by
  simpa using by small [𝓒.finite_constants.2, 𝓒.embeds.card_le, 𝓒.tested.dim_domain_le]

variable (b : D.autDenLE (σ (u + 300))) (a' : 𝓒.constants → ℂ)

/-- The value `(Θ_i ∣ b)(y₀)` for a Hecke map `b`, as a member of the set of constants. It is also
the index of this constant: if `a'` are other constants, `a' (value b i)` is the moved value. -/
def value (i : 𝓒.ι) : 𝓒.constants :=
  ⟨_, 𝓒.translate_base_mem (autDenLE_mono (by small) b.2) i⟩

@[simp] theorem coe_value (i) :
    𝓒.value b i = D.slash (k * 𝓒.deg i) (b.1.1.map (↑)) (𝓒.Θ · i) D.base := rfl

theorem comp_value : 𝓒.a ∘ 𝓒.value b = 𝓒.translate (b.1.1.map (↑)) D.base := rfl

/-- The pair of vectors `(Θ(y), (Θ ∣ b)(y))`. It represents the point `(y, b y)` of the Hecke
correspondence of `b`, like `(j(τ), j(p τ))`. -/
def pair (y : Fin n → ℝ) : 𝓒.ι ⊕ 𝓒.ι → ℂ := 𝓒.Θ y ⊕ᵥ 𝓒.translate (b.1.1.map (↑)) y

/-- The weighted cone over the graph of `b`: the pairs of vectors `t ^ deg i * Θ_i(y)` and
`t ^ deg i * (Θ_i ∣ b)(y)`, with `t ≠ 0` and `y ∈ X`. -/
def graph : Set (𝓒.ι ⊕ 𝓒.ι → ℂ) :=
  {w | ∃ t ≠ 0, ∃ y ∈ D.domain, weightedSMul (𝓒.deg ⊕ᵥ 𝓒.deg) t (𝓒.pair b y) = w}

/-- The numbers `a'` behave like the constants `a`. Each matrix of at most `N + 2` pairs of vectors,
with `a'` for the constants of its first vector, has a *copy* over `a`: a matrix with `a` in these
places whose entries satisfy the same integer equations of size `2 ^ σ (u + 1370)`, a bound above
that for the equations of the graphs. This holds along arcs (`eventually_hasCopies`). -/
def HasCopies : Prop :=
  ∀ m ≤ D.dim + 1, ∀ w : (𝓒.ι ⊕ 𝓒.ι) × Fin (m + 1) → ℂ, w ∘ (·, 0) ∘ .inl ∘ 𝓒.const = a' →
    ∃ w', w' ∘ (·, 0) ∘ .inl ∘ 𝓒.const = 𝓒.a ∧ SameSmallRelations (σ.exp 2 (u + 1370)) (pairs w w')

/-- The pair of vectors `w` lies on the *moved graph* of `b` over `a'`, numbers that behave like the
constants `a` (`HasCopies`): it solves the integer equations of bounded size of the graph of `b`,
has `a'` in place of `a`, and lies off the locus `θ = 0`. On the graph `θ ≠ 0`, and the points that
its closure adds (the vertex and points over the cusps) have `θ = 0`: for `a' = a` the
moved graph is the graph (`IsOnMovedGraph.mem_graph`). -/
structure IsOnMovedGraph (w : 𝓒.ι ⊕ 𝓒.ι → ℂ) : Prop where
  /-- Each integer polynomial of size `2 ^ σ (u + 1340)` (`PolySizeLE`) that vanishes on the graph
  vanishes at `w`; `spread g C` is the common zero set of those of size `g` that vanish on `C`. -/
  mem_spread : w ∈ spread (σ.exp 2 (u + 1340)) (𝓒.graph b)
  /-- The constants in the first vector are `a'`. -/
  comp_const : w ∘ .inl ∘ 𝓒.const = a'
  /-- The coordinates `θ_i` of the first vector are not all zero. -/
  ne_zero : w ∘ .inl ∘ 𝓒.form ∘ 𝓒.f ≠ 0
  /-- Points over `a'` have copies over `a`, so they inherit the properties of the graph. -/
  copies : 𝓒.HasCopies a'

/-- The deformation of the quotient `L \ X` (`L = 𝓒.level`) that belongs to the constants `a'`: the
vectors `z` such that `(z, z)` lies on the moved graph of the identity over `a'` (`IsOnMovedGraph`).
It is a fibre of the family of these sets over the space of constants. Over the original constants
`a` it is the weighted cone over the image of `Θ`. -/
def fibre : Set (𝓒.ι → ℂ) := {z | 𝓒.IsOnMovedGraph 1 a' (z ⊕ᵥ z)}

/-- The vector `v` is tangent at the pair `w` to the moved graph of `b` through `w`
(`IsOnMovedGraph`), the fibre of the spread of the graph over the constants of the first vector
(`IsTangentToFibre`): the integer equations that define `IsOnMovedGraph` have derivative zero along
`v`, and the entries of `v` at these constants are zero. -/
def IsTangent (w v : 𝓒.ι ⊕ 𝓒.ι → ℂ) : Prop :=
  IsTangentToFibre (σ.exp 2 (u + 1340)) (𝓒.graph b) (.inl ∘ 𝓒.const) w v

variable {𝓒 a' b} {z z' : 𝓒.ι → ℂ} {g : Matrix (Fin n) (Fin n) ℝ} {y : Fin n → ℝ}

theorem hasCopies_self : 𝓒.HasCopies 𝓒.a :=
  fun _ _ w const ↦ ⟨w, const, sameSmallRelations_pairs_iff_aeval_eq_zero.2 fun _ _ ↦ .rfl⟩

/-- The weighted scaling by `t` multiplies the coordinates `x_l`, of degree one, by `t`. -/
@[simp] theorem weightedSMul_form (t l) :
    weightedSMul 𝓒.deg t z (𝓒.form l) = t * z (𝓒.form l) := by
  simp [weightedSMul]

/-- The vector `(Θ ∣ g)(y)` is `Θ(g y)`, scaled in the weights of the coordinates by the power `-k`
of the factor of automorphy. -/
theorem translate_eq : 𝓒.translate g y =
    weightedSMul 𝓒.deg (D.automorphyFactor (g.map (↑)) y ^ k)⁻¹ (𝓒.Θ (g *ᵥ y)) := by
  ext i
  simp [translate, slash, weightedSMul, pow_mul, div_eq_inv_mul]

/-- On the domain the translate by the identity is `Θ`. -/
theorem translate_one (hy : y ∈ D.domain) : 𝓒.translate 1 y = 𝓒.Θ y := by
  simp [translate_eq, automorphyFactor_one hy]

/-- The graph is a weighted cone. -/
theorem weightedSMul_mem_graph (t) (ne : t ≠ 0) :
    ∀ w ∈ 𝓒.graph b, weightedSMul (𝓒.deg ⊕ᵥ 𝓒.deg) t w ∈ 𝓒.graph b := by
  rintro _ ⟨t', ne', y, hy, rfl⟩
  exact ⟨_, mul_ne_zero ne ne', y, hy, (weightedSMul_weightedSMul ..).symm⟩

/-- The pair `(Θ ∣ g, Θ ∣ b g)` at `y` lies on the graph of `b`, over the point `g y`. -/
theorem translate_mem_graph (hg : D.IsRealAut g) (hy : y ∈ D.domain) :
    𝓒.translate g y ⊕ᵥ 𝓒.translate (b.1.1.map (↑) * g) y ∈ 𝓒.graph b := by
  refine ⟨_, inv_ne_zero (pow_ne_zero k (hg.automorphyFactor_ne_zero hy)), _, hg.mapsTo hy, ?_⟩
  simp [pair, weightedSMul_sumElim, translate_eq, weightedSMul_weightedSMul,
    hg.automorphyFactor_mul hy, mul_pow]

/-- The graph of `b` lies on the moved graph over the original constants `a`. -/
theorem isOnMovedGraph_of_mem_graph {w} (hw : w ∈ 𝓒.graph b) : 𝓒.IsOnMovedGraph b 𝓒.a w := by
  have ⟨t, ht, y, hy, eq⟩ := hw
  exact {
    mem_spread := subset_spread hw
    comp_const := funext (by simp [← eq, weightedSMul, pair])
    ne_zero := by simpa [← eq, funext_iff, weightedSMul, pair, 𝓒.Θ_f, ht] using 𝓒.tested.ne_zero hy
    copies := hasCopies_self }

namespace IsOnMovedGraph

variable {w} (h : 𝓒.IsOnMovedGraph b a' w)
include h

/-- A moved graph is a weighted cone: it is stable under multiplying each coordinate `w_i` by
`t ^ deg i`, for `t ≠ 0`. -/
theorem weightedSMul {t} (ne : t ≠ 0) :
    𝓒.IsOnMovedGraph b a' (weightedSMul (𝓒.deg ⊕ᵥ 𝓒.deg) t w) := by
  refine ⟨weightedSMul_mem_spread weightedSMul_mem_graph t ne h.mem_spread, ?_, ?_, h.copies⟩
  · simpa [funext_iff, _root_.weightedSMul] using h.comp_const
  · simpa [funext_iff, _root_.weightedSMul, ne] using h.ne_zero

/-- If `Θ_i ∣ b = Θ_i` on the domain, then the two vectors of a point of the moved graph have the
same coordinate `i`. -/
theorem apply_eq {i} (eq : ∀ y ∈ D.domain, 𝓒.translate (b.1.1.map (↑)) y i = 𝓒.Θ y i) :
    w (.inr i) = w (.inl i) := by
  suffices aeval w (X (.inr i) - X (.inl i) : MvPolynomial _ ℤ) = 0 by simpa [sub_eq_zero]
  refine h.mem_spread _ ⟨by small, ?_⟩
  rintro _ ⟨t, -, y, hy, rfl⟩
  simp [_root_.weightedSMul, pair, eq y hy]

end IsOnMovedGraph

/-- The vector `Θ` is holomorphic in the chart. -/
theorem analyticOnNhd_Θ : AnalyticOnNhd ℂ (𝓒.Θ ∘ 𝐜.point) 𝐜.target :=
  .pi fun i ↦ 𝐜.isHolomorphic_iff.1 (𝓒.mem_boundedForms i).1

variable (hg : D.IsRealAut g)
include hg

/-- The translate `Θ ∣ g` by a real automorphism is holomorphic in the chart. -/
theorem analyticOnNhd_translate : AnalyticOnNhd ℂ (𝓒.translate g ∘ 𝐜.point) 𝐜.target :=
  .pi fun i ↦ 𝐜.isHolomorphic_iff.1 ((𝓒.mem_boundedForms i).1.slash hg)

variable (hy : y ∈ D.domain)
include hy

/-- The equation `G_I = ω W_I ^ k` passes to translates: `G_I ∣ g` is `ω` times the `k`-th power of
the Wronskian of the `x_(I l) ∣ g`. -/
theorem translate_wronskianPower (I) : 𝓒.translate g y (𝓒.wronskianPower I) =
    𝓒.ω * 𝐜.wronskian (fun l y ↦ 𝓒.translate g y (𝓒.form (I l))) y ^ k := by
  simp [translate, 𝐜.wronskian_slash (fun _ ↦ (𝓒.mem_boundedForms _).1) hg hy, slash.eq_1 _ _ _ _ y,
    𝓒.Θ_wronskianPower, pow_mul', mul_div_assoc, div_pow]

omit hg in
/-- Let `G_I(y) ≠ 0`, so that the Wronskian of the `N + 1` forms `x_(I l)` is not zero at `y`. Then
the map to `ℙ^N` that these forms define has injective differential at `y`. -/
theorem isProjectiveImmersionAt {I} (ne : 𝓒.Θ y (𝓒.wronskianPower I) ≠ 0) :
    IsProjectiveImmersionAt ((𝓒.Θ · ∘ 𝓒.form ∘ I) ∘ 𝐜.point) (𝐜.coord y) := by
  -- The Wronskian `W` of all `N + 1` forms is not zero, since `ω W ^ k` is not.
  rw [Θ_wronskianPower] at ne
  exact (𝐜.isProjectiveImmersionAt_iff (fun _ ↦ (𝓒.mem_boundedForms _).1) hy).2
    ⟨id, ne_zero_pow 𝓒.embeds.pos.ne' (right_ne_zero_of_mul ne)⟩

end HeckeCoordinates

end HermitianDatum
