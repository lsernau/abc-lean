import Lib.NumberField.Adelic.Quotient
import Lib.Pluricanonical.Moduli.ViehwegZuo
import Lib.Elimination.Coordinates.Shadow
import Lib.Elimination.Coordinates.Frame
import New.Vojta.ShortBasis.Main
import Lib.Elimination.Derivation.SmallRelations

/-!
# The log tensor bound: logarithmic forms and tensors bound heights

**The folder** deduces height bounds of Bombieri–Lang–Vojta type from the
short tangent vectors of `New.Vojta`, on a *big pair*: a variety `X` with a boundary `Δ` such that
`K_X + Δ` is big. On short tangent vectors at a point, a form with logarithmic poles along `Δ` has
small absolute values, so a ratio of two such forms has small height (this file). The forms can be
chosen of bounded degree and height (`SmallTensors`). An induction on the subvarieties through the
point then bounds its height (`DimensionInduction`). `BoundaryPrimes` has the boundary primes of a
point. The main theorem, `IsGenericAtLevel.affineAbsLogHeight_le_of_big`, is in `Main`, whose head
gives the plan. Read this head, that of `Main`, and then the files in the order above.

Here `K / k` is the function field, `X` are its coordinates (indexed by `ν`), `Δ` is a set of
valuation rings of `K`, `τ` are algebraically independent functions (indexed by `ρ`), and `z`
evaluates functions at a generic point over a number field `F`. There are two results.
* The bound for ratios, `IsGenericAtLevel.absLogHeight₁_le_of_mem_tensorRatios`: if the tangent
  space has a short basis, ratios of small forms have values of small height. The general type bound
  needs only this, through `DimensionInduction`, and only for forms (`q = 0` below).
* The *log tensor bound*, `IsGenericAtLevel.absLogHeight₁_le_of_isAlgebraicOverTensorRatios`:
  without constants, `h(z τ) ≪ N + η` if `τ` is algebraic over such ratios. For if `h(z τ)` is
  larger, the short basis theorem applies at `z τ`, so the ratios have small height, and so has
  `z τ`. Constants are excluded because the short basis theorem treats only relations with integer
  coefficients, whereas the short tangent theorem behind `DimensionInduction` allows them. So the
  users have data of bounded height (`Faltings.Cosets.Coset`) or work on the base of a family over
  `ℚ` (the Shafarevich theorems).

## The central estimate, for forms

This is `IsGenericAtLevel.abs_vecMul_twistedPower_le`. The code treats tensors `ψ` with `q`
arguments. For `q = 0` the tensor `ψ` has one entry `g`, and `(ψ ᵥ* M.twistedPower m q j) γ` is `g`
times the `m`-th power of the minor of `M` on the columns `j`. Let `g (dτ)^m` be a small form with
logarithmic poles along `Δ`, let the rows of `v` be short vectors, and fix a place `w`.
1. Some valuation ring `O` of `K` imitates `w`: a small function lies in `O` if its value at `z` is
   `w`-integral, and conversely up to a loss that the heights of the constants bound in the mean
   over all places (`ApproximatesPlace`).
2. In a small frame `u` at `O` the form is `G (dlog u₁ ∧ ⋯ ∧ dlog uₙ)^m`, where
   `G = g * jacobian δ τ ^ m ∈ O` for the fields `δ l = u l ∂/∂(u l)` (`regularTensors`; here `τ` is
   a basis). So `|z G|_w` is at most about `1`.
3. On a short vector each `dlog (u l)` has at most a simple pole at `w`, and it has none if all
   `z (u l)` are `w`-units. At a prime outside `S` the ring `O` is far from `Δ`, so the `u l` are
   units of `O` and their values are nearly units (`IsSmallLogFrame.abs_le_mul_logTangentNorm`).

So `|z g * det v ^ m|_w` is bounded by the lengths of the rows, with simple poles lost only at `S`;
these cost a multiple of `N`. For two forms `g` and `b g` the factor `det v ^ m` cancels, and the
local bounds add up to a bound for `h(z b)`.

## Example

Let `K = ℚ(t)`, `Δ = {0, 1, ∞}`, `τ = t` and `z t = a / c` for coprime `a + b = c`. The point meets
`Δ` at the primes of `a b c`, so `N = log rad (a b c)`. If `h(z t)` is far above `N`, the short
tangent theorem gives a vector `v ≠ 0` on which `dt / t` and `dt / (t - 1)` have at most simple
poles at these primes, no others, and absolute values at most `exp ℓ`, where `ℓ` is a tiny fraction
of `h(z t)`. So the ratio `(t - 1) / t` of the two forms has a value of height `O(N + ℓ)`, which is
absurd. This is a weak form of the abc conjecture. In general `du / u` has a pole on a short vector
only at primes where the value of `u` is not a unit. Away from `Δ` the members of a frame are units,
so poles cost only at the primes counted by `N` (`IsSmallLogFrame.abs_le_mul_logTangentNorm`).

## Glossary

* Size `g`: an integer polynomial has size `g` if its degree is at most `g` and its `ℓ¹`-norm at
  most `2 ^ g`.
* Small root of size `g` over `S` (`smallPolyRoots g S`): a root of a nonzero polynomial that arises
  from an integer polynomial of size `g` by substituting members of `S`. The bound is on the
  equation, not on the root. For example, `√2` has size `2` over `∅`.
* Scale `σ` (`GrowthScale`): a fast growing sequence of sizes; `σ.dim s ≤ σ s` bounds numbers of
  variables. `σ.Absorbs f` says that applying `f` costs one step: `x ≤ σ s` implies
  `f x ≤ σ.dim (s + 1)`.
* Constants: a chosen finite set `𝔠` of elements of `k`, such as coefficients of the
  equations. *No constants* means that this set is empty, not that `k` is `ℚ`.
* Level `s` (`smallFunctions`): a function has level `s` if it is a root of a nonzero polynomial of
  size `σ s` over the transcendence basis of `X` and the constants. *Small* means of level
  `s + O(1)`; it says nothing of absolute values. Numerals added to `s` only leave room, and only
  their order matters: the data have level `s`, small frames `s + 1100`, the entries of small
  log tensors `s + 1540`, and valuation rings approximate places up to `s + 1600`.
* Generic up to level `t` (`IsGenericAtLevel σ s t`; the hypothesis is named `tame`): `X` has level
  `s`, and all functions of level `t` are defined at `z`. As `1 / f` is small with `f`, the point
  then lies on no small hypersurface. In this file `t = s + 3000`.
* `N` (`truncatedCount S`): `∑_{𝔭 ∈ S} log N𝔭 / d`, where `d = [F : ℚ]` and the point reduces into
  `Δ` only modulo the primes in `S` (`MeetsBoundaryOnlyAt`).
* Error term `η` (`degreeDiscrError F b`): `(1 + log d) ^ b + log |D_F| / d`, where `D_F` is the
  discriminant.
* Log tangent vector of a tuple of numbers `x` (`relationTangentSpace`): a vector `u` tangent at `x`
  to the polynomial relations of `x` up to a given size. It is *short* of length `ℓ`
  (`LogTangent.IsShort`) if `u / x` is integral up to simple poles at the primes (`logTangentNorm`)
  and at most `exp ℓ` at infinity.
* Small frame at a valuation ring `O` (`IsSmallLogFrame`, in `Lib.Elimination.Coordinates.Frame`):
  a small transcendence basis `u` with its vector fields `u ∂/∂u`, made of units away from `Δ`. It
  replaces local coordinates on a resolution.
* Tensor: `ψ ⊗ (dτ)^m`, where `dτ` is the wedge product of the `dτ i` and `ψ` is multilinear in the
  `dτ i`, with `q` arguments. For `q = 0`, a last argument `0` in the code, `ψ` is one function `g`
  and the tensor is the pluricanonical form `g (dτ)^m`.
* Small log tensor (`smallLogTensors`), for short a small tensor: one with logarithmic poles along
  `Δ` and small entries.
* Approximating ring of a place `w` (`Specialization.ApproximatesPlace`, in
  `Lib.Elimination.Arithmetic.Shadow`; the hypothesis is named `shadow`): a valuation ring of
  `K / k` whose small members are, up to a bounded loss, the small functions with `w`-integral
  values.
-/

open MvPolynomial Set Size Matrix NumberField IsDedekindDomain Module Vojta LogTangent Real

variable {k K ρ ν ι : Type} [Field k] [CharZero k] [Field K] [Algebra k K]
  {O : ValuationSubring K} [Fintype ρ] [Fintype ι]

/-! ### Two local estimates

A bound for a tensor on some vectors, indexed by `κ`, passes to their linear combinations with the
coefficients `a l r`. Let `exp (α r)` bound the coefficients of the combination `r`, with room for
the number of its terms at an infinite place (`ha`; `w.arch` is `1` there and `0` at a prime). These
two lemmas are bookkeeping at one place, and can be skipped at a first reading. -/

namespace NumberField.Place

variable [NumberField K] [DecidableEq ι] (w : Place K) {κ : Type} [Fintype κ]
  {a : Matrix κ ρ K} {α : ρ → ℝ}
  (ha : ∀ l r, w.abs (a l r) ≤ exp (α r - Fintype.card κ * w.arch))
include ha

omit [Fintype ρ] in
/-- Let a multilinear form have values `y` of absolute value at most `b` on all tuples from a family
of vectors `e l`. Form the combinations `v r = ∑ l, a l r • e l`, where `exp (α r)` bounds the
coefficients with room for the number of terms (`ha`). Then the value of the form on the tuple
`v (J 1), v (J 2), …` is at most `exp (∑ r, α (J r)) * b`. -/
theorem abs_vecMul_tensorPower_le {y : (ι → κ) → K} {b : ℝ} (hb : 0 ≤ b)
    (hy : ∀ l, w.abs (y l) ≤ b) (J : ι → ρ) :
    w.abs ((y ᵥ* a.tensorPower ι) J) ≤ exp (∑ r, α (J r)) * b := by
  set c : ℝ := Fintype.card κ * w.arch
  have term_le (l) : w.abs (y l * ∏ r, a (l r) (J r)) ≤ b * exp (∑ r, (α (J r) - c)) := by
    grw [map_mul, map_prod, hy, ha, exp_sum]
  calc _ ≤ Fintype.card (ι → κ) ^ w.arch * (b * exp (∑ r, (α (J r) - c))) :=
        w.abs.sum_le_card_pow_arch_mul (by positivity) fun l _ ↦ term_le l
    _ ≤ _ := by
        grw [Fintype.card_fun, Nat.cast_pow, pow_right_comm, w.natCast_pow_arch_le, ← exp_nat_mul]
        simp [exp_sub, c, field]

/-- The same for a multilinear form `ψ` times the `m`-th power of the determinant. Let the values
`det (columns j) ^ m * ψ (columns l)` on tuples `j`, `l` of columns of `M` be at most `b` at the
place `w`; they are the entries of `ψ ᵥ* M.twistedPower m q j`. The columns of `M * a` are
combinations of those of `M`, and `exp (α r)` bounds the coefficients of column `r` (`ha`). Then
`det (M * a) ^ m * ψ (columns J of M * a)` is at most `exp (m * ∑ r, α r + ∑ r, α (J r)) * b`. -/
theorem abs_vecMul_twistedPower_le [DecidableEq ρ] [Nonempty (ρ → κ)] {M : Matrix ρ κ K}
    {m q : ℕ} {ψ : (Fin q → ρ) → K} {b : ℝ} (hb : 0 ≤ b)
    (hψ : ∀ j l, w.abs ((ψ ᵥ* M.twistedPower m q j) l) ≤ b) (J : Fin q → ρ) :
    w.abs ((ψ ᵥ* (M * a).twistedPower m q id) J) ≤ exp (m * ∑ r, α r + ∑ r, α (J r)) * b := by
  -- The determinant of `M a` is a combination of the minors of `M`. Let `j` be the largest.
  obtain ⟨j, largest⟩ := Finite.exists_max fun j ↦ w.abs (M.maximalMinor j)
  have minors : (M * a).maximalMinor = M.maximalMinor ᵥ* a.tensorPower ρ :=
    (tensorPower_mulVec_maximalMinor aᵀ M).symm.trans (mulVec_transpose (a.tensorPower ρ) _)
  set c := exp (∑ r, α r)
  have det_le : w.abs ((M * a).maximalMinor id) ≤ c * w.abs (M.maximalMinor j) :=
    minors ▸ w.abs_vecMul_tensorPower_le ha (w.abs.nonneg _) largest id
  set y := (ψ ᵥ* M.tensorPower (Fin q) ᵥ* a.tensorPower (Fin q)) J
  calc _ = w.abs ((M * a).maximalMinor id) ^ m * w.abs y := by
        simp [twistedPower, piKronecker_mul, vecMul_smul, y]
    _ ≤ (c * w.abs (M.maximalMinor j)) ^ m * w.abs y := by grw [det_le]
    _ = c ^ m * w.abs ((ψ ᵥ* M.twistedPower m q j ᵥ* a.tensorPower (Fin q)) J) := by
        simp [twistedPower, vecMul_smul, smul_vecMul, y, mul_pow, mul_assoc]
    _ ≤ _ := by grw [w.abs_vecMul_tensorPower_le ha hb (hψ j), exp_add, exp_nat_mul, mul_assoc]

end NumberField.Place

namespace FunctionField.AffineModel

variable {𝔠 : Finset k} [Finite ν] {X : AffineModel k K ν 𝔠} {σ : GrowthScale} {s t m q : ℕ}
  {Δ : Set (ValuationSubring K)} {τ : ρ → K}

/-! ### Tangent vectors and small log tensors -/

variable {F : Type} [Field F] [NumberField F] {z : Specialization K F}

variable (X σ s z Δ) in
/-- The point `z` reduces into the boundary `Δ` only modulo the finitely many primes in `S`, as far
as functions of level `s` can tell. For `ℙ¹` with `Δ = {0, 1, ∞}` and `z t = a / c` it holds if `S`
contains the primes of `a c (c - a)`: at other primes `t`, `1 / t` and `1 / (1 - t)` have integral
values, and each point of `Δ` is a pole of one of them. For a boundary cut out by forms one takes
for `S` the primes modulo which the point lies on it (`BigPairs.BoundaryPrimes`). -/
structure MeetsBoundaryOnlyAt (S : Set (HeightOneSpectrum (𝓞 F))) : Prop where
  /-- The set `S` is finite, so that its count `N` is a finite sum. -/
  finite : S.Finite
  /-- For `𝔭 ∉ S` the functions of level `s` with `𝔭`-integral values have poles along `Δ`. -/
  off : ∀ 𝔭 ∉ S, HasPolesAlong {a ∈ X.smallFunctions σ s | 𝔭.valuation F (z a) ≤ 1} Δ

omit [CharZero k] in
/-- No ring of `Δ` contains all functions of level `s`, as a prime outside `S` shows. -/
theorem MeetsBoundaryOnlyAt.hasPolesAlong {S} (h : X.MeetsBoundaryOnlyAt σ s Δ z S) :
    HasPolesAlong (X.smallFunctions σ s) Δ :=
  have ⟨𝔭, off⟩ := h.finite.exists_notMem
  (h.off 𝔭 off).mono (sep_subset ..)

/-- There are finitely many functions of a given level, so their values form a tuple. -/
noncomputable instance :
    Fintype (X.smallFunctions σ s) := (finite_smallPolyRoots (toFinite _)).fintype

omit [CharZero k] [NumberField F] in
/-- Independent functions `τ` and all functions of level `s + 1100` make a list of bounded
length. -/
theorem IsGenericAtLevel.card_sum_smallFunctions_le (tame : X.IsGenericAtLevel σ s t z)
    (free : AlgebraicIndependent k τ) :
    Fintype.card (ρ ⊕ X.smallFunctions σ (s + 1100)) ≤ σ (s + 1112) := by
  have few := tame.ncard_le tame.absorbs (t := s + 1100) subset_rfl
  rw [Fintype.card_sum, fintypeCard_eq_ncard]
  small [tame.card_le_of_algebraicIndependent free]

variable (X σ s z τ) in
/-- The vector `v` at the values `z τ` is short at the place `w`. Let `x` list the values of the
`τ i` and of all functions of level `s + 1100`, among them the members of all small frames. Then `v`
extends to a log tangent vector `e` of `x` over the values of the constants, such that the
`logTangentNorm` of `e / x` is at most `exp ℓ`. The entry of `e` at a function `f` plays the
derivative of `f` along `v`, so that of `e / x` plays the value of `df / f`. For `ℙ¹` minus `0`,
`1`, `∞` the vector `v` is a number, and the entry of `e` at `f` is the value of `f'` times `v`. -/
def IsShortTangentAt (w : Place F) (ℓ : ℝ) (v : ρ → F) : Prop :=
  let x : ρ ⊕ X.smallFunctions σ (s + 1100) → F := z ∘ Sum.elim τ (↑)
  ∃ e ∈ relationTangentSpace (σ (s + 1112)) x (z '' (algebraMap k K '' 𝔠)),
    e ∘ .inl = v ∧ logTangentNorm x w (e / x) ≤ exp ℓ

variable (X σ s z τ) in
/-- The tangent space at the values `z τ` has a basis of short vectors, the rows of `v`. Row `r` has
the bound `exp (ℓ r w)` at the place `w` (`IsShortTangentAt`), and its *length* is the mean of `ℓ r`
over the places (`placeAverage`). The lengths add up to at most `H`. This is enough for forms, as a
determinant takes each row once, and the short tangent theorem provides it. A tensor with `q`
arguments may take the same row several times, so any `q` rows must have total length at most `q H`;
the short basis theorem gives this. In the simple case, the one that `DimensionInduction` provides,
`ℓ r` is zero at the primes and constant at infinity (`IsShort`). -/
def HasShortTangentBasis [DecidableEq ρ] (q : ℕ) (H : ℝ) : Prop :=
  ∃ (v : Matrix ρ ρ F) (ℓ : ρ → Place F → ℝ), (∀ r w, X.IsShortTangentAt σ s τ z w (ℓ r w) (v r)) ∧
    v.det ≠ 0 ∧ (∀ r, (ℓ r).HasFiniteSupport) ∧
    ∑ r, placeAverage (ℓ r) ≤ H ∧ ∀ J : Fin q → ρ, ∑ r, placeAverage (ℓ (J r)) ≤ q * H

variable (X σ s m τ Δ) in
/-- The *regular tensors*: an analogue of the global sections of tensor powers of the differentials
with logarithmic poles along `Δ`. They are the multilinear forms `ψ` in the `dτ i`, with `q`
arguments, such that each valuation ring `O` over `k` has a small frame `u` (`IsSmallLogFrame`:
a transcendence basis of bounded degree and height that imitates local coordinates) on whose fields
`δ l = u l ∂/∂(u l)` the tensor
`ψ ⊗ (dτ)^m` has values in `O`, that is, without a pole. Here `X` are the coordinates of `K / k`, of
dimension `X.n`; the scale `σ` and the level `s` say how small the frames are; `τ` are functions
indexed by `ρ`, with `dτ` the wedge product of the `dτ i`; and `ψ I` is the coefficient of
`dτ (I 0) ⊗ dτ (I 1) ⊗ ⋯`.

The matrix `M` has the entries `δ l (τ i)`. The entry of `ψ ᵥ* M.twistedPower m q j` at `γ` is the
value on the fields `δ (j i)` for `dτ` and `δ (γ r)` for `ψ`, namely
`jacobian (δ ∘ j) τ ^ m * ∑ I, ψ I * ∏ r, δ (γ r) (τ (I r))`. For `q = 0`
the form `ψ` has one entry `g`, the value is `g * jacobian (δ ∘ j) τ ^ m`, and the tensor is the
pluricanonical form `g (dτ)^m`. On `ℙ¹` with `Δ = {0, 1, ∞}` and `τ = t` the forms `dt / t` and
`dt / (t - 1)` are examples. At `0` take `u = t`; on `t d/dt` they have the values `1` and
`t / (t - 1)`. At `1` and `∞` take `u = t - 1` and `u = 1 / t`. -/
def regularTensors [DecidableEq ρ] : Set ((Fin q → ρ) → K) :=
  {ψ | ∀ O : ValuationSubring K, O.IsOver k →
    ∃ u : Fin X.n → K, X.IsSmallLogFrame σ s Δ O u ∧
      let M : Matrix ρ (Fin X.n) K := Derivation.jacobian (logPartials k u) τ
      ∀ (j : ρ → Fin X.n) (γ : Fin q → Fin X.n), (ψ ᵥ* M.twistedPower m q j) γ ∈ O}

variable (X σ s m τ Δ) in
/-- The *small log tensors*: the regular tensors of bounded degree and height, that is, with entries
of level `s + 1540` (the level at which they are constructed). -/
def smallLogTensors [DecidableEq ρ] : Set ((Fin q → ρ) → K) :=
  {ψ | (∀ I, ψ I ∈ X.smallFunctions σ (s + 1540)) ∧ ψ ∈ X.regularTensors σ s m Δ τ}

variable (X σ s Δ τ) in
/-- The ratios of proportional small log tensors: the functions `b` such that some `θ ≠ 0` and `b θ`
both lie in `smallLogTensors`, with `q ≤ σ s` arguments and some power `m ≤ σ s`. For `q = 0` these
are the `b` such that `g (dτ)^m` and `b g (dτ)^m` are small forms for some `g ≠ 0`; they imitate
the ratios of two sections of `m (K_X + Δ)`. -/
def tensorRatios [DecidableEq ρ] (q : ℕ) : Set K :=
  {b | q ≤ σ s ∧ ∃ m ≤ σ s, ∃ θ ∈ X.smallLogTensors (q := q) σ s m Δ τ,
    θ ≠ 0 ∧ b • θ ∈ X.smallLogTensors σ s m Δ τ}

variable (X σ s Δ τ) in
/-- The functions `τ` are independent, of level `s`, and algebraic over the ratios of small tensors
with some number `q` of arguments. This is the hypothesis of the log tensor bound. The model case is
`q = 0` and a transcendence basis `τ`, when `|m (K_X + Δ)|` is generically finite. In the
Shafarevich theorems `τ` are the moduli of a family, and so hypotheses of this form are named
`moduli`. -/
structure IsAlgebraicOverTensorRatios [DecidableEq ρ] : Prop where
  /-- The functions `τ` have level `s`. -/
  subset : range τ ⊆ X.smallFunctions σ s
  /-- The functions `τ` are algebraically independent over `k`. -/
  algebraicIndependent : AlgebraicIndependent k τ
  /-- For some `q`, each `τ i` is algebraic over the ratios of small tensors with `q` arguments. -/
  algebraic : ∃ q, ∀ i, IsAlgebraic (IntermediateField.adjoin k (X.tensorRatios σ s Δ τ q)) (τ i)

omit [CharZero k] in
/-- A ratio of small tensors is a quotient of two of their entries, so it is small. -/
theorem tensorRatios_subset_smallFunctions [DecidableEq ρ] :
    X.tensorRatios σ s Δ τ q ⊆ X.smallFunctions σ (s + 1550) := by
  rintro b ⟨-, m, -, θ, hθ, θ_ne, hbθ⟩
  obtain ⟨I, ne : θ I ≠ 0⟩ := Function.ne_iff.1 θ_ne
  simpa [ne] using div_mem_smallPolyRoots (hbθ.1 I) (hθ.1 I)

omit [NumberField F] [Fintype ι] in
/-- Let the entries of a multilinear form `ψ` and of a matrix `M` be defined at the point `z`. The
values of `ψ ⊗ det ^ m` on the columns of `M` are the entries of `ψ ᵥ* M.twistedPower m q j`. At `z`
they may be computed from the values of `ψ` and `M`. -/
theorem _root_.FunctionField.Specialization.map_vecMul_twistedPower [DecidableEq ρ]
    {ψ : (Fin q → ρ) → K} {M : Matrix ρ ι K} (hψ : ∀ I, ψ I ∈ z.domain)
    (hM : ∀ i l, M i l ∈ z.domain) (j γ) :
    z ((ψ ᵥ* M.twistedPower m q j) γ) = (z ∘ ψ ᵥ* (M.map z).twistedPower m q j) γ := by
  -- The entries lie in the ring `z.domain`, and ring homomorphisms respect the value. Apply this to
  -- the inclusion in `K` and to evaluation at `z`.
  lift ψ to (Fin q → ρ) → z.domain using hψ
  obtain ⟨M, rfl⟩ : ∃ N : Matrix ρ ι z.domain, N.map (↑) = M := ⟨of fun i l ↦ ⟨_, hM i l⟩, rfl⟩
  have map {L : Type} [Field L] (f : z.domain →+* L) :
      f ((ψ ᵥ* M.twistedPower m q j) γ) = (f ∘ ψ ᵥ* (M.map f).twistedPower m q j) γ := by
    simp [vecMul, dotProduct, twistedPower, piKronecker, maximalMinor_map]
  exact (congrArg z (map z.domain.subtype).symm).trans (map z.toRingHom)

section Constants

-- Standing hypotheses: `X` has level `s` and the functions of level `s + 3000` are defined at `z`
-- (`tame`); the `τ i` have level `s` (`hτ`) and are algebraically independent (`free`).
variable (hτ : range τ ⊆ X.smallFunctions σ s) (tame : X.IsGenericAtLevel σ s (s + 3000) z)
  (free : AlgebraicIndependent k τ)
include hτ tame free

section Frame

variable {u : Fin X.n → K} (frame : X.IsSmallLogFrame σ s Δ O u)
include frame

omit tame free [Fintype ρ] in
/-- Derivatives of small functions are small. The fields `u ∂/∂u` of a small frame take the `τ i` to
functions of level `s + 1160`, a little above the level `s + 1100` of the `u l`. -/
theorem IsSmallModel.logPartials_mem_smallFunctions (hX : X.IsSmallModel σ s) (l i) :
    logPartials k u l (τ i) ∈ X.smallFunctions σ (s + 1160) := by
  -- The field is `u l` times the partial derivative along the small basis `u`.
  have small := frame.mem_smallFunctions
  have card := (hX.mono (t := s + 1100) le_self_add).card_fin_le
  exact mul_mem_smallPolyRoots (by small [small l])
    (frame.basis.partials_mem_smallPolyRoots X.basis.1 card small (by small [hτ ⟨i, rfl⟩]) l)

omit tame in
/-- The values of the basic tensors on the fields `δ r = u r ∂/∂(u r)` of a small frame `u` have
level `s + 1280`. The entry of `twistedPower` is `jacobian (δ ∘ j) τ ^ m * ∏ r, δ (l r) (τ (I r))`,
the value of `dτ (I 0) ⊗ dτ (I 1) ⊗ ⋯ ⊗ (dτ)^m`. The coordinates have level `s` (`hX`), and `m` and
the number `q` of factors are at most `σ s`; sizes may serve as exponents (`absorbs`). The offset
leaves room above the level `s + 1160` of the `δ r (τ i)` for a determinant and products. -/
theorem IsSmallModel.twistedPower_mem_smallFunctions [DecidableEq ρ] (hX : X.IsSmallModel σ s)
    (absorbs : σ.Absorbs id) (hm : m ≤ σ s) (hq : q ≤ σ s) (j I l) :
    twistedPower m q (Derivation.jacobian (logPartials k u) τ) j I l ∈
      X.smallFunctions σ (s + 1280) := by
  have card_ρ := hX.card_le_of_algebraicIndependent free
  set M := Derivation.jacobian (logPartials k u) τ
  have entry (i l) : M i l ∈ X.smallFunctions σ (s + 1160) :=
    hX.logPartials_mem_smallFunctions hτ frame l i
  have minor (i r) : M.submatrix id j i r ∈ X.smallFunctions σ (s + 1160) := entry ..
  show (M.submatrix id j).det ^ m * ∏ r, M (I r) (l r) ∈ X.smallFunctions σ (s + 1280)
  small

omit free in
/-- **A short vector has small coefficients in a frame.** A vector `v` that is short at `w` is a
combination of the values of the fields `u l ∂/∂(u l)`, by the chain rule
`dτ = ∑ l, (u l ∂τ/∂(u l)) dlog (u l)`. The coefficients `a l` are the values of `dlog (u l)` on
`v`, so they have the same bound. -/
theorem IsShortTangentAt.exists_eq_sum {w ℓ v} (short : X.IsShortTangentAt σ s τ z w ℓ v) :
    ∃ a, (∀ i, v i = ∑ l, z (logPartials k u l (τ i)) * a l) ∧
      logTangentNorm (z ∘ u) w a ≤ exp ℓ := by
  -- The members of the frame have the places `j` in the list of small functions. The coefficients
  -- `a` are the entries of `e / x` at these places, and a part of a vector has a smaller norm.
  obtain ⟨e, tangent, rfl, norm_le⟩ := short
  have u_small := frame.mem_smallFunctions
  let j (l) : ρ ⊕ X.smallFunctions σ (s + 1100) := .inr ⟨u l, u_small l⟩
  let a (l) := e (j l) / z (u l)
  have a_le : logTangentNorm (z ∘ u) w a ≤ exp ℓ := (norm_le.trans' (logTangentNorm_comp_le j) :)
  refine ⟨a, fun i ↦ ?_, a_le⟩
  -- The function `τ i` is small over `u`, so the chain rule holds for the tangent vector `e`.
  have root : τ i ∈ smallPolyRoots (σ (s + 1110)) (algebraMap k K '' 𝔠 ∪ range u) :=
    (tame.mono le_self_add).mem_smallPolyRoots_of_isAlgebraic (by small [hτ ⟨i, rfl⟩]) u_small
      (frame.basis.isAlgebraic_field.1 _)
  have defined : z.IsGenericUpTo (σ (s + 1150)) (algebraMap k K '' 𝔠 ∪ range u) :=
    tame.isGenericUpTo (union_range_subset_smallFunctions u_small)
  -- The partial derivatives by `u` are the `δ l / u l`, for the fields `δ = u ∂/∂u`.
  let δ := logPartials k u
  have quotient (l) : partials k u l (τ i) = δ l (τ i) / u l := by
    simp [δ, logPartials, frame.basis.1.ne_zero]
  have value (l) : z (δ l (τ i) / u l) = z (δ l (τ i)) / z (u l) :=
    tame.map_div (tame.logPartials_mem_smallFunctions hτ frame l i) (u_small l)
  calc e (.inl i) = ∑ l, e (j l) * z (partials k u l (τ i)) :=
        frame.basis.apply_eq_sum_of_mem_relationTangentSpace (e := j) rfl defined tangent root
    _ = ∑ l, e (j l) * (z (δ l (τ i)) / z (u l)) := by simp only [quotient, value]
    _ = ∑ l, z (δ l (τ i)) * a l := by simp only [a, mul_div_left_comm]

end Frame

/-! ### The bound for ratios

Here `C` is a real number. It bounds the heights of the values of the constants (`low`), and `N`
(`count`) for a finite set `S` of primes off which `z` does not meet `Δ` (`good`). The
hypothesis `frames` is a basis of short tangent vectors over `F`, of total length at most `C`
(`HasShortTangentBasis`); it is not a small frame, which consists of functions. The last section
constructs such a basis for the log tensor bound; `DimensionInduction` finds its own. -/

variable {C : ℝ} (low : z '' (algebraMap k K '' 𝔠) ⊆ numbersOfHeightLE F C)
  {S} (good : X.MeetsBoundaryOnlyAt σ s Δ z S) (count : truncatedCount S ≤ C)

omit tame hτ free [CharZero k] [Fintype ρ] in
include good in
/-- The logarithmic tangent norm bounds each coordinate, with a simple pole lost only at the primes
of `S`, outside which the point does not reduce into the boundary `Δ` (`good`). Among functions of
bounded degree and height, let `O` contain those with `|z f|_w ≤ 1`, and let its members have
`|z f|_w ≤ exp loss` (`ApproximatesPlace`). Let `u` be a small log frame at `O` (`IsSmallLogFrame`).
Then `|a l|_w` is at most `exp loss` times the `logTangentNorm` of `a` at `z u`, with the further
factor `|π|⁻¹` for a uniformiser `π` if `w` is a prime of `S`. -/
theorem IsSmallLogFrame.abs_le_mul_logTangentNorm {u} (frame : X.IsSmallLogFrame σ s Δ O u)
    {w loss} (shadow : z.ApproximatesPlace k (X.smallFunctions σ (s + 1600)) loss w O) (a l) :
    w.abs (a l) ≤ exp ((Place.finite '' S).indicator Place.valueGroupStep w + loss) * logTangentNorm
    (z ∘ u) w a := by
  set p := (Place.finite '' S).indicator Place.valueGroupStep
  obtain step_le | lt := le_or_gt w.valueGroupStep (p w)
  · -- The coefficients have at most simple poles.
    have loss_nonneg : 0 ≤ loss := by simpa using shadow.abs_le 1 one_mem_smallPolyRoots O.one_mem
    grw [abs_le_exp_valueGroupStep_mul_logTangentNorm (x := z ∘ u) l, step_le, ← loss_nonneg,
      add_zero]
  -- At a prime outside `S` the ring `O` contains all small functions with integral values. So no
  -- ring of `Δ` contains its small members, and the frame consists of units.
  obtain ⟨𝔭, off, rfl⟩ : ∃ 𝔭 ∉ S, w = .finite 𝔭 := by
    obtain w | 𝔭 := w
    · simp [p] at lt
    · exact ⟨𝔭, fun bad ↦ by simp [p, bad] at lt, rfl⟩
  have far : HasPolesAlong (X.smallFunctions σ s ∩ O) Δ :=
    (good.off 𝔭 off).mono fun b ⟨hb, integral⟩ ↦ ⟨hb, shadow.mem b
      (smallFunctions_mono le_self_add hb) ((Place.abs_finite_le_one_iff 𝔭).2 integral)⟩
  have unit : O.valuation (u l) = 1 := frame.valuation_eq_one far l
  -- The value of a unit is bounded from both sides.
  have log_le : |log ((Place.finite 𝔭).abs (z (u l)))| ≤ loss :=
    shadow.abs_log_le_of_valuation_eq_one (frame.mem_smallFunctions l) unit
  grw [abs_le_exp_abs_log_mul_logTangentNorm (x := z ∘ u) l, Function.comp_apply, log_le]
  simp [p, off]

variable [DecidableEq ρ]

include good in
/-- **Logarithmic tensors have small values on short vectors, at one place.** Let the small members
of the valuation ring `O` be the small functions with `|z f|_w ≤ 1`, up to the error `exp μ`
(`shadow`). Let the rows of `v` be short at `w`, with the bounds `exp (ℓ r)`. Let `ψ ⊗ (dτ)^m` have
logarithmic poles and bounded degree and height, with `m` and the number `q` of arguments at most
`σ s`. Its value on the rows `J` for `ψ` and on all rows for `dτ` is
`(z ψ) (rows J of v) * det v ^ m`. This is at most the product of the bounds for these rows, up to a
factor `exp loss` for each row and `exp μ`. The loss is the sum of `log |π|⁻¹` for a simple pole if
`w` is a prime of `S`, the error `μ`, and the dimension if `w` is infinite. For `q = 0` and a form
`g (dτ)^m` it reads `|z g * det v ^ m|_w ≤ exp (m * ∑ r, (loss + ℓ r) + μ)`. -/
theorem IsGenericAtLevel.abs_vecMul_twistedPower_le (hm : m ≤ σ s) (hq : q ≤ σ s) {w μ}
    (shadow : z.ApproximatesPlace k (X.smallFunctions σ (s + 1600)) μ w O)
    {v : Matrix ρ ρ F} {ℓ : ρ → ℝ} (short : ∀ r, X.IsShortTangentAt σ s τ z w (ℓ r) (v r))
    (J : Fin q → ρ) {ψ} (hψ : ψ ∈ X.smallLogTensors σ s m Δ τ) :
    let loss := (Place.finite '' S).indicator Place.valueGroupStep w + μ + X.n * w.arch
    w.abs ((z ∘ ψ ᵥ* vᵀ.twistedPower m q id) J) ≤
      exp (m * ∑ r, (loss + ℓ r) + ∑ r, (loss + ℓ (J r)) + μ) := by
  -- At `O` the tensor is regular on the fields of a frame. So it is bounded on their values `M`.
  intro loss
  obtain ⟨small, framed⟩ := hψ
  obtain ⟨u, frame, regular⟩ := framed O shadow.isOver
  let M := (Derivation.jacobian (logPartials k u) τ).map z
  have bounded (j γ) : w.abs ((z ∘ ψ ᵥ* M.twistedPower m q j) γ) ≤ exp μ := by
    have entries (i l) : Derivation.jacobian (logPartials k u) τ i l ∈ z.domain :=
      tame.mem_domain (tame.logPartials_mem_smallFunctions hτ frame l i)
    rw [← z.map_vecMul_twistedPower (tame.mem_domain <| small ·) entries]
    have products (I) := tame.twistedPower_mem_smallFunctions hτ free frame tame.absorbs hm hq j I γ
    have card_ρ := tame.card_le_of_algebraicIndependent free
    exact shadow.abs_le _ (by unfold vecMul dotProduct; small [tame.absorbs]) (regular j γ)
  -- The rows of `v` are combinations of these, with small coefficients `a`.
  choose a chain_rule norm_le using fun r ↦ (short r).exists_eq_sum hτ tame frame
  have a_le (l r) : w.abs (a r l) ≤ exp (loss + ℓ r - Fintype.card (Fin X.n) * w.arch) := by
    grw [frame.abs_le_mul_logTangentNorm good shadow, norm_le, ← exp_add]
    simp [loss, add_right_comm]
  -- So `vᵀ = M aᵀ`. Expand the determinant and `ψ` multilinearly; each row brings `loss + ℓ r`.
  have := (frame.basis.exists_jacobian_ne_zero free).nonempty
  rw [show vᵀ = M * (of a)ᵀ from ext fun i r ↦ chain_rule r i, exp_add]
  exact w.abs_vecMul_twistedPower_le a_le (exp_nonneg _) bounded J

variable (one_le : 1 ≤ C) (frames : X.HasShortTangentBasis σ s τ z q C)
include low good count one_le frames

/-- **Short tangent vectors bound the height of ratios.** Let `b` be a ratio of small tensors with
logarithmic poles along `Δ`, and let the tangent space at the values `z τ` of the generic point have
a short basis, of total length at most `C`; for `q ≠ 0` each vector must have length at most `C` too
(`frames`). Then `h(z b) ≤ σ (s + 1910) * C`. Here `C ≥ 1` also bounds `N` (`good`, `count`) and the
heights of the values of the constants (`low`). -/
theorem IsGenericAtLevel.absLogHeight₁_le_of_mem_tensorRatios {b}
    (ratio : b ∈ X.tensorRatios σ s Δ τ q) : absLogHeight₁ (z b) ≤ σ (s + 1910) * C := by
  -- The number `z b` is the quotient of the values `y` of two small tensors `b θ` and `θ` on the
  -- short basis `v`, and these have local bounds of mean `O(C)`. As evaluation `Φ` on a basis is
  -- invertible, `θ` is not zero on some rows `J`.
  have small := tensorRatios_subset_smallFunctions ratio
  obtain ⟨hq, m, hm, θ, hθ, θ_ne, hbθ⟩ := ratio
  obtain ⟨v, ℓ, short, det_ne, finite_ℓ, sum_le, rows_le⟩ := frames
  let Φ := vᵀ.twistedPower m q id
  have Φ_ne : Φ.det ≠ 0 := det_twistedPower_ne_zero q (by simpa)
  obtain ⟨I, entry_ne : θ I ≠ 0⟩ := Function.ne_iff.1 θ_ne
  have zθ_ne : z ∘ θ ≠ 0 := Function.ne_iff.2 ⟨I, tame.map_ne_zero (hθ.1 I) entry_ne⟩
  obtain ⟨J, ne : (z ∘ θ ᵥ* Φ) J ≠ 0⟩ :=
    Function.ne_iff.1 (mt (eq_zero_of_vecMul_eq_zero Φ_ne) zθ_ne)
  have multiple : z ∘ (b • θ) = z b • z ∘ θ := funext fun I ↦ tame.map_mul small (hθ.1 I)
  let y := ![(z ∘ θ ᵥ* Φ) J, (z ∘ (b • θ) ᵥ* Φ) J]
  -- Approximate the places by valuation rings up to level `s + 1600`; the errors `μ` cost `300`
  -- levels more. The loss for each row has three parts, of means at most `C`, `σ (s + 1900) * C`
  -- and `X.n * C`. It raises the bounds `ℓ r` to `α r`.
  obtain ⟨μ, cost_μ : IsEffectiveOfDegreeLE (σ (s + 1900) * C) μ, shadows : ∀ w, ∃ O,
      z.ApproximatesPlace k (X.smallFunctions σ (s + 1600)) (μ w) w O⟩ :=
    (tame.mono (s.le_add_right 1600)).exists_isEffectiveOfDegreeLE_approximatesPlace
      one_le low
  let loss := (Place.finite '' S).indicator Place.valueGroupStep + μ + fun w ↦ X.n * (w.arch : ℝ)
  let B : ℝ := 1 + σ (s + 1900) + X.n
  have poles := (isEffectiveOfDegreeLE_indicator_valueGroupStep good.finite).mono count
  have terms : IsEffectiveOfDegreeLE (X.n * C) fun w : Place F ↦ X.n * (w.arch : ℝ) :=
    (isEffectiveOfDegreeLE_arch.mono one_le).const_mul X.n.cast_nonneg
  obtain ⟨finite_loss, -, loss_le⟩ : IsEffectiveOfDegreeLE (B * C) loss :=
    ((poles.add cost_μ).add terms).mono (le_of_eq (by ring))
  let α (r w) := loss w + ℓ r w
  have α_le (r) : placeAverage (α r) ≤ B * C + placeAverage (ℓ r) := by
    grw [placeAverage_add, loss_le]
  -- The local estimate bounds both entries of `y` by `exp β`.
  let β (w) := m * ∑ r, α r w + ∑ r, α (J r) w + μ w
  have abs_le {ψ} (hψ : ψ ∈ X.smallLogTensors σ s m Δ τ) (w) :
      w.abs ((z ∘ ψ ᵥ* Φ) J) ≤ exp (β w) :=
    have ⟨_, shadow⟩ := shadows w
    tame.abs_vecMul_twistedPower_le hτ free good hm hq shadow (short · w) J hψ
  -- So the height of `y` is at most the mean of `β`. All rows have total length at most `C`, and
  -- the rows `J` at most `q C`.
  have finite_μ := cost_μ.hasFiniteSupport
  calc absLogHeight₁ (z b) = absLogHeight₁ (y 1 / y 0) := by simp [y, multiple, smul_vecMul, ne]
    _ ≤ absLogHeight y := absLogHeight₁_div_le_absLogHeight ..
    _ ≤ placeAverage β := absLogHeight_le_placeAverage (Function.ne_iff.2 ⟨0, ne⟩)
        fun w ↦ Fin.forall_fin_two.2 ⟨abs_le hθ w, abs_le hbθ w⟩
    _ = m * ∑ r, placeAverage (α r) + ∑ r, placeAverage (α (J r)) + placeAverage μ := by
      rw [placeAverage_add, placeAverage_add, placeAverage_const_mul, placeAverage_sum,
        placeAverage_sum]
    _ ≤ (m * (Fintype.card ρ * B + 1) + q * (B + 1) + σ (s + 1900)) * C := by
      grw [α_le, α_le, Finset.sum_add_distrib, Finset.sum_add_distrib, sum_le, rows_le,
        cost_μ.placeAverage_le]
      simp [mul_add, add_mul, mul_assoc]
    _ ≤ σ (s + 1910) * C := by
      -- As `m`, `q`, `#ρ` and `X.n` are at most `σ s`, the factor is polynomial in `σ (s + 1900)`.
      gcongr
      unfold B
      small [tame.n_le, tame.card_le_of_algebraicIndependent free]

end Constants

/-! ### The log tensor bound

From here on there are no constants, and `σ` grows fast (`hσ`). The proof is by contradiction.
Suppose that the largest height `h` of the `z (τ i)` is far above `η` and `N`. Then there is a
tangent basis of total length `J = h / σ (s + 2000)`. So the ratios have values of height at most
`σ (s + 1910) * J`, and the `τ i`, which are small over them, at most `σ (s + 1911) * J`. This is
less than `h`. -/

variable [DecidableEq ρ] {h : ℝ} (hσ : σ.Absorbs (ack 4))
include hσ

/-- Short tangent vectors that form a basis in the directions of the parameters. Let `x` be a tuple
of at most `σ s` numbers of height at most `σ s * h`, with `h` far above the error term (`large`).
Let the parameters `x ∘ j` have no relation of size `σ (s + 42)`. Then there are vectors `v r`,
tangent to the relations of `x` of size `σ s` and of length at most `h / σ s` (`IsShort`),
whose components at the parameters form an invertible matrix. They come from the short basis theorem
(`relationTangentSpace_le_span_isShort`). -/
theorem _root_.Vojta.exists_isShort_det_ne_zero {x : ι → F} {j : ρ → ι}
    (card : Fintype.card ι ≤ σ s) (large : σ (s + 29) * degreeDiscrError F (σ (s + 29)) ≤ h)
    (generic : ¬ HasSmallRelation (σ (s + 42)) ∅ (x ∘ j))
    (height_le : ∀ l, absLogHeight₁ (x l) ≤ σ s * h) :
    ∃ v : ρ → ι → F, (∀ r, v r ∈ relationTangentSpace (σ s) x ∧ IsShort x (h / σ s) (v r)) ∧
      (of fun r ↦ v r ∘ j).det ≠ 0 := by
  -- Apply the short basis theorem at the level `σ s` of a slower scale `𝓈`, where the size is
  -- `T ≥ σ s`. It uses `300 (#ι + 1)` more levels, as the rank is at most `#ι`, and three
  -- exponentials of the size `top` there stay below the size `E`.
  have absorbs := hσ.id_of_ack
  obtain ⟨𝓈, -, 𝓈_le⟩ := hσ.exists_absorbs_id
  let T := 𝓈 (σ s)
  have le_T : σ s ≤ T := 𝓈.strictMono.le_apply
  set E := σ (s + 29)
  let top := 𝓈 (σ s + 300 * (Fintype.card ι + 1))
  have top_le : top ≤ σ (s + 21) := 𝓈_le (by small)
  have tower_le : Growth.tower 3 top ≤ E := by small [absorbs.tower_le top_le 3]
  have nonneg : 0 ≤ h := large.trans' (by positivity [one_le_degreeDiscrError F E])
  have low (l) : absLogHeight₁ (x l) ≤ T * h := by grw [height_le, le_T]
  let A := {u ∈ relationTangentSpace (σ s) x | IsShort x (h / T) u}
  have spans : relationTangentSpace E x ≤ .span F A :=
    relationTangentSpace_le_span_isShort ((Submodule.finrank_le _).trans_eq (finrank_pi F))
      (card.trans le_T) low (le_T.trans GrowthScale.slowest.strictMono.le_apply) tower_le large
  -- As `x ∘ j` has no small relation, the entries at `j` of a tangent vector are free, and those
  -- of the short vectors span.
  have onto : (relationTangentSpace E x).map (.funLeft F F j) = ⊤ :=
    map_relationTangentSpace_eq_top (by small [absorbs]) generic
  have all : Submodule.span F (range fun u : A ↦ u.1 ∘ j) = ⊤ := by
    grw [eq_top_iff, ← onto, spans, Submodule.map_span, image_eq_range]
    rfl
  -- So some `#ρ` of them have a nonzero determinant.
  obtain ⟨v : ρ → A, det_ne⟩ := Matrix.exists_det_ne_zero_of_span_eq_top all
  have length_le : h / T ≤ h / σ s :=
    div_le_div_of_nonneg_left nonneg (σ.cast_pos s) (mod_cast le_T)
  exact ⟨(v ·), fun b ↦ (v b).2.imp_right (·.mono length_le), det_ne⟩

omit [DecidableEq ρ] in
/-- **Tangent lifting with an error that does not depend on heights.** Let `x` have at most `σ s`
entries in `F`. There are a set `S` of integer polynomials in the first entries `x ∘ inl`, of number
and size (degree, and `log₂` of the `ℓ¹`-norm) at most `σ (s + 21)`, and a function `μ ≥ 0` on the
places of `F`, with finite support and average at most `2 ^ σ (s + 21)`, with this property
(`LiftsTangentVectors`). Let the logarithmic derivatives of the members of `S` along a vector at
`x ∘ inl` be at most `r` at a place `w`, after a pole term is removed (`IsSlow`). Then the vector
extends to one tangent to the relations of `x` of size `σ s`, along which all entries of `x` have
the same pole term and the bound `exp (μ w) * r`. -/
theorem _root_.Vojta.exists_liftsTangentVectors_inl (x : ρ ⊕ ι → F)
    (card : Fintype.card (ρ ⊕ ι) ≤ σ s) : ∃ S μ, IsEffectiveOfDegreeLE (2 ^ σ (s + 21)) μ ∧
      LiftsTangentVectors (σ s) (σ (s + 21)) μ x .inl S := by
  -- Apply the tangent lifting theorem on a slower scale `𝓈`, where it needs no share of the
  -- height. Each of the `#ι` further entries costs `33` levels.
  obtain ⟨𝓈, h𝓈, 𝓈_le⟩ := hσ.exists_absorbs_id
  have le_𝓈 : σ s ≤ 𝓈 (σ s) := 𝓈.strictMono.le_apply
  have few : Fintype.card ι ≤ σ s := le_of_add_le_right (Fintype.card_sum.ge.trans card)
  have levels : 𝓈 (σ s + 33 * Fintype.card ι + 1) ≤ σ (s + 21) :=
    𝓈_le (by small)
  have no_share : 𝓈.IsAdmissibleHeightFraction (σ s) 0 := .inr ⟨rfl, h𝓈⟩
  obtain ⟨S, μ, cost, lifts⟩ :=
    exists_liftsTangentVectors x .inl Fintype.card_sum.symm (card.trans le_𝓈) le_𝓈 levels no_share
  exact ⟨S, μ, by simpa using cost, lifts⟩

variable {X : AffineModel k K ν} (tame : X.IsGenericAtLevel σ s (s + 3000) z)
include tame

omit [CharZero k] in
/-- **A tangent basis that is short against the height of the point.** Let there be no constants,
and let `z` be generic (`tame`). Let the `τ i` be independent and of level `s`, and let the
`z (τ i)` have height at most `h`, with `h` far above the
error term (`large`). Then the tangent space at `z τ` has a basis of total length at most
`h / σ (s + 2000)` (`HasShortTangentBasis`). -/
theorem IsGenericAtLevel.hasShortTangentBasis (hτ : range τ ⊆ X.smallFunctions σ s)
    (free : AlgebraicIndependent k τ) (large : σ (s + 2050) * degreeDiscrError F (σ (s + 2050)) ≤ h)
    (height_le : ∀ i, absLogHeight₁ (z (τ i)) ≤ h) :
    X.HasShortTangentBasis σ s τ z q (h / σ (s + 2000)) := by
  -- Take few polynomials `S` in `z τ` that control lifts of tangent vectors to the values `x` of
  -- all small functions. The loss `μ` of the lifts is at most a small share `ℓ` of `h`.
  have absorbs := tame.absorbs
  let x : ρ ⊕ X.smallFunctions σ (s + 1100) → F := z ∘ Sum.elim τ (↑)
  obtain ⟨S, μ, cost, controls : LiftsTangentVectors (σ (s + 1112)) (σ (s + 1133)) μ x .inl S⟩ :=
    exists_liftsTangentVectors_inl hσ x (tame.card_sum_smallFunctions_le free)
  have card_ρ := tame.card_le_of_algebraicIndependent free
  have size_le : σ (s + 2050) ≤ h := by grw [← large, ← one_le_degreeDiscrError, mul_one]
  have one_le : 1 ≤ h := (σ.one_le_cast _).trans size_le
  let ℓ := h / σ (s + 2021)
  replace cost : IsEffectiveOfDegreeLE ℓ μ :=
    cost.mono ((le_div_iff₀ (σ.cast_pos _)).2 (size_le.trans' (mod_cast by small)))
  -- Let `p` list `z τ` and the values of `S`. Take short log tangent vectors `v r` at `p` that are
  -- independent at `τ`. The values of `τ` have no small relation, as it would hold for `τ`.
  let p := Sum.elim (z ∘ τ) fun Q : S ↦ Q.1.aeval (z ∘ τ)
  have value : ∀ a, p a ∈ smallPolyValues (σ (s + 1133)) (range (z ∘ τ))
    | .inl i => mem_smallPolyValues_of_mem ⟨i, rfl⟩
    | .inr Q => (controls.small Q Q.2).aeval_mem _
  have low (a) : absLogHeight₁ (p a) ≤ σ (s + 2021) * h :=
    absLogHeight₁_le_mul_of_mem_smallPolyRoots absorbs (s := s + 2011) (by small [value a]) one_le
      (forall_mem_range.2 height_le)
  have on_τ : z.IsGenericUpTo (σ (s + 2064)) (range τ) := tame.isGenericUpTo hτ
  have generic : ¬ HasSmallRelation (σ (s + 2063)) ∅ (p ∘ .inl) := on_τ.not_hasSmallRelation free
  obtain ⟨v, short, det_ne : (of fun r ↦ v r ∘ .inl).det ≠ 0⟩ :=
    exists_isShort_det_ne_zero hσ (by small [controls.card_le]) large generic low
  -- Each of them lifts at each place to a vector `e` at `x`. The loss `μ` gives the bound `L`.
  let L (w : Place F) := μ w + w.arch * ℓ
  have lifts (r w) : X.IsShortTangentAt σ s τ z w (L w) (v r ∘ .inl) := by
    obtain ⟨keeps, short : IsShort p ℓ (v r)⟩ := short r
    obtain ⟨e, tangent, above,
        norm_le : logTangentNorm x w (e / x) ≤ exp (μ w) * logTangentNorm p w (v r / p)⟩ :=
      controls.exists_logTangentNorm_le rfl (σ.strictMono (by omega)) keeps (cost.nonneg w)
    exact ⟨e, by simpa, above, by grw [norm_le, short w, exp_add]⟩
  -- So their restrictions to `τ` form the basis. The loss adds at most `ℓ` to the lengths.
  have finite := cost.hasFiniteSupport
  have length : placeAverage L ≤ 2 * ℓ := by
    grw [placeAverage_add, placeAverage_arch_mul, cost.placeAverage_le, two_mul]
  have share {c : ℝ} (hc : c ≤ σ (s + 2000) := by small) : c * ℓ ≤ h / σ (s + 2000) :=
    σ.mul_div_le (by linarith) hc (by omega)
  refine ⟨of fun r ↦ v r ∘ .inl, fun _ ↦ L, lifts, det_ne, by fun_prop, ?_, fun J ↦ ?_⟩
  · -- All `#ρ ≤ σ s` rows have total length at most `#ρ * 2 * ℓ`.
    grw [length, Finset.sum_const, nsmul_eq_mul, ← mul_assoc, share]
  · -- Each of `q` rows has length at most `2 * ℓ`.
    grw [length, share, Fin.sum_const, nsmul_eq_mul]

/-- **The log tensor bound.** Let `τ` be algebraic over the ratios of small tensors with logarithmic
poles along `Δ` (`moduli`). Then at a generic point `h(z (τ i)) ≤ b (N + η)` for each `i` and every
`b ≥ σ (s + 2050)`. Here `η = degreeDiscrError F b` is the error term,
`N = ∑_{𝔭 ∈ S} log N𝔭 / [F : ℚ]`, and `z` meets `Δ` only at the finite set `S` (`good`).
The coordinates have level `s`, `z` is generic up to level `s + 3000` (`tame`), and `σ` absorbs
`ack 4` (`hσ`). There are no constants, so the equations have coefficients of bounded
height; the Shafarevich theorems meet this by working on the base of a family over `ℚ`. -/
theorem IsGenericAtLevel.absLogHeight₁_le_of_isAlgebraicOverTensorRatios
    {S} (good : X.MeetsBoundaryOnlyAt σ s Δ z S)
    (moduli : X.IsAlgebraicOverTensorRatios σ s Δ τ) {b} (hb : σ (s + 2050) ≤ b) :
    ∀ i, absLogHeight₁ (z (τ i)) ≤ b * (truncatedCount S + degreeDiscrError F b) := by
  -- The number `C = N + η` bounds both terms.
  obtain ⟨hτ, free, q, algebraic⟩ := moduli
  set C := truncatedCount S + degreeDiscrError F b
  have error : degreeDiscrError F (σ (s + 2050)) ≤ C :=
    le_add_of_nonneg_of_le truncatedCount_nonneg (degreeDiscrError_mono F hb)
  have count : truncatedCount S ≤ C := by linarith [one_le_degreeDiscrError F b]
  have one_le : 1 ≤ C := (one_le_degreeDiscrError ..).trans error
  -- Let `τ i` have the largest height `h`. If the bound fails, even its share `J` exceeds `C`.
  intro j
  have : Nonempty ρ := ⟨j⟩
  obtain ⟨i, largest⟩ := Finite.exists_max fun i ↦ absLogHeight₁ (z (τ i))
  set h := absLogHeight₁ (z (τ i))
  refine (largest j).trans (le_of_not_gt fun high : b * C < h ↦ ?_)
  have large {r} (le : r ≤ s + 2050 := by omega) : σ r * C ≤ h := by grw [σ.mono le, hb, high]
  let J := h / σ (s + 2000)
  have C_le : C ≤ J := (le_div_iff₀' (σ.cast_pos _)).2 large
  have one_le_J : 1 ≤ J := one_le.trans C_le
  -- Then there is a short tangent basis, so the ratios `W` have values of height at most `H`.
  have frames : X.HasShortTangentBasis σ s τ z q J :=
    tame.hasShortTangentBasis hσ hτ free (by grw [error, large]) largest
  set W := X.tensorRatios σ s Δ τ q
  let H := σ (s + 1910) * J
  have low : ∀ a ∈ z '' W, absLogHeight₁ a ≤ H := forall_mem_image.2 fun _ ↦
    tame.absLogHeight₁_le_of_mem_tensorRatios hτ free (by simp) good (count.trans C_le) one_le_J
      frames
  -- The function `τ i` is algebraic over the ratios, so its value is small over their values.
  have small : W ⊆ X.smallFunctions σ (s + 1550) := tensorRatios_subset_smallFunctions
  have value_root : z (τ i) ∈ smallPolyRoots (σ (s + 1567)) (z '' W) := by
    simpa using tame.map_mem_smallPolyRoots_of_isAlgebraic small (by small [hτ ⟨i, rfl⟩])
      (algebraic i)
  -- So `h = O(H)`, which gives `h < h`.
  apply lt_irrefl h
  calc h ≤ σ (s + 1577) * H := absLogHeight₁_le_mul_of_mem_smallPolyRoots tame.absorbs value_root
        (one_le_mul_of_one_le_of_one_le (σ.one_le_cast _) one_le_J) low
    _ ≤ σ (s + 1911) * J := σ.mul_mul_le (by positivity) (by omega)
    _ < σ (s + 2000) * J := by
        gcongr
        exact σ.strictMono (by omega)
    _ = h := mul_div_cancel₀ h (σ.cast_pos _).ne'

end FunctionField.AffineModel
