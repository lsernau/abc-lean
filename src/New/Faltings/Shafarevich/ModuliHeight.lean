import Lib.NumberField.Ideal.Conductor
import Lib.Projective.Smooth.Discriminant
import New.GeneralType.BigPairs.SmallTensors

/-!
# The height of moduli is linear in the conductor

This folder proves effective Shafarevich theorems: smooth hypersurfaces of degree at least three and
varieties of general type with good reduction outside a finite set `S` of primes have models whose
height is linear in the conductor `cond S`. The coefficients of such a variety, however high, are a
point of some `ℚ`-variety of bounded degree and height, and lie on no small hypersurface of it. So
the variety is a fibre of a family over `ℚ` of bounded size, and its own height never enters. The
moduli of the family carry tensors with logarithmic poles where it degenerates, so the log tensor
bound controls the height of their values (this file). These values give a model over an extension
field, and Galois descent brings it down. The tensors come from a Hodge metric for hypersurfaces,
which need not be of general type (a plane cubic is not), and from the theorem of Viehweg and Zuo
(in the generality of Popa and Schnell) for varieties of general type, which are taken up to
birational equivalence. Read this file and then
either subfolder; the theorems are in `Hypersurfaces.Main` and `GeneralType.Main`.

Here `K / ℚ` is the function field of the base, with generators `X`, and the family is cut out by
forms of degree `d` in `N` variables with coefficients `y` in `K`. It degenerates at the valuation
rings in `Δ` (the boundary), and its moduli `τ` are functions on the base, such as `j` for plane
cubics. Let `z` be a point of the base over a number field `F`, on no small hypersurface, whose
fibre is smooth at the primes outside `S`. By `moduli_mem_lowNumbersOfLevel` the absolute height of
`z (τ i)` is at most `([F : ℚ] + 2) ^ σ (r + 4000) * cond S`, if `X` has level `r`, the `τ` are
small moduli of level `r` (see below; assumed in this file), `σ` absorbs `ack 4`, and `z` reduces
into `Δ` only at primes of `S`. The last condition holds if `X`, `y` and `N + d` have a level `s`
with `s + 60 ≤ r`, as a small discriminant detects smoothness (`meetsBoundaryOnlyAt_singular`). The
proof applies the log tensor bound `absLogHeight₁_le_of_isAlgebraicOverTensorRatios`.

## Glossary

* conductor, `cond S`: the number `1 + ∑_{v ∈ S} log N v + log |D_F|`.
* scale, level (`GrowthScale`): a fast growing sequence `σ`; a quantity at most `σ s` has level `s`.
  `σ.Absorbs (ack 4)` says that applying a row of Ackermann's function costs one level. Offsets such
  as `r + 4000` only count steps; their values do not matter.
* small function of level `s` (`smallFunctions`): a root of a nonzero integer polynomial in one
  variable and the transcendence basis, of degree at most `σ s` and length at most `2 ^ σ s`. The
  basis is chosen among the generators `X` (`AffineModel`), and `IsSmallModel` says that these
  are few and have level `s`.
* generic up to level `t` (`IsGenericAtLevel`; the hypothesis `tame`): said of a specialization,
  the evaluation of functions at a point, that is defined on all small functions of level `t`. So
  the point is on no small hypersurface, like `t ↦ n` on `ℚ(t)` for a huge integer `n`.
* smooth over `O` (`DefinesSmoothSystemOver t O y`): the forms `y i` have coefficients in `O` and
  tangent spaces of dimension at most `t` at all nonzero zeros, also modulo the maximal ideal. Here
  `t = n + 1` for a projective variety of dimension `n`.
* small moduli (`IsAlgebraicOverTensorRatios`): independent small functions `τ` that are algebraic
  over the ratios of proportional small tensors in the `dτ` with logarithmic poles along `Δ`.
* low number (`lowNumbersOfLevel`): a number of absolute height at most
  `([F : ℚ] + 2) ^ σ s * cond S`.
-/

open Set Size NumberField IsDedekindDomain Module

namespace FunctionField.AffineModel.IsGenericAtLevel

variable {K F ν : Type} [Field K] [CharZero K] [Field F] [NumberField F] [Finite ν]
  {X : AffineModel ℚ K ν} {σ : GrowthScale} {s r : ℕ} {z : Specialization K F}
  {S : Finset (HeightOneSpectrum (𝓞 F))}

/-- **A smooth fibre keeps the point off the singular boundary.** Let the coefficients of a finite
family `y` of forms have level `s`, with `N + d ≤ σ s`, and let their values at the point `z`,
generic up to level `r + 3000`, be smooth outside `S`. Then `z` reduces into the boundary, where `y`
is not smooth, only
at primes of `S`, as functions of level `r ≥ s + 60` tell: for `𝔭 ∉ S`, if `O` contains the
functions of level `r` with `𝔭`-integral values, then `y` is smooth over `O`. -/
theorem meetsBoundaryOnlyAt_singular {κ : Type} [Finite κ] {N t d : ℕ}
    {y : κ → MvPolynomial.Form K N d} (tame : X.IsGenericAtLevel σ s (r + 3000) z)
    (size : N + d ≤ σ s) (small : ∀ i α, y i α ∈ X.smallFunctions σ s) (le : s + 60 ≤ r)
    (good : ∀ 𝔭 ∉ S, DefinesSmoothSystemOver t 𝔭.valuationRing (z ∘ y ·)) :
    X.MeetsBoundaryOnlyAt σ r {O | ¬ DefinesSmoothSystemOver t O y} z S where
  finite := S.finite_toSet
  off 𝔭 h𝔭 O mem singular := by
    have smooth : DefinesSmoothSystemOver t O y :=
      (good 𝔭 h𝔭).of_specialization tame.absorbs size small (fun _ ↦ (tame.mem_domain ·))
        fun _ hf integral ↦ mem ⟨smallFunctions_mono le hf, integral⟩
    exact singular smooth

/-- **The height of moduli is linear in the conductor.** Let the scale `σ` absorb `ack 4`. Let the
generators `X` of `K` have level `r`, and let the `F`-point `z` be generic up to level `r + 3000`
and reduce into the boundary `Δ` only at primes of `S` (`good`). Let the functions `τ` be small
moduli of level `r`: they are algebraic over ratios of small tensors `ψ ⊗ (dτ₁ ∧ … ∧ dτₚ) ^ m` with
logarithmic poles along `Δ`, where `ψ` is a multilinear form in tangent vectors. Then
the absolute height of `z (τ i)` is at most `([F : ℚ] + 2) ^ σ (r + 4000) * cond S`. For
hypersurfaces `ψ` is a function, and the tensors are pluricanonical forms. For varieties of general
type they are those of Viehweg and Zuo. -/
theorem moduli_mem_lowNumbersOfLevel (tame : X.IsGenericAtLevel σ r (r + 3000) z)
    (hσ : σ.Absorbs (ack 4)) {Δ : Set (ValuationSubring K)}
    (good : X.MeetsBoundaryOnlyAt σ r Δ z S) {ρ : Type} [Fintype ρ] [DecidableEq ρ] {τ : ρ → K}
    (moduli : X.IsAlgebraicOverTensorRatios σ r Δ τ) (i : ρ) :
    z (τ i) ∈ lowNumbersOfLevel S σ (r + 4000) := by
  -- The error term of the field is at most a multiple of the conductor.
  let κ := σ.exp (finrank ℚ F + 2)
  have one_le : 1 ≤ cond S := one_le_cond
  have error_le : degreeDiscrError F (σ (r + 2050)) ≤ κ (r + 2050) * cond S := by
    grw [degreeDiscrError_le_finrank_pow_mul, one_add_log_le_cond (S := S),
      (finrank ℚ F).le_add_right 2, ← Nat.cast_pow]
    rfl
  -- The log tensor bound applies at level `r`. Over `ℚ` there are no constants.
  calc absLogHeight₁ (z (τ i))
    _ ≤ σ (r + 2050) * (truncatedCount (K := F) S + degreeDiscrError F (σ (r + 2050))) :=
        tame.absLogHeight₁_le_of_isAlgebraicOverTensorRatios hσ good moduli le_rfl i
    _ ≤ σ (r + 2050) * (1 + κ (r + 2050)) * cond S := by
        grw [truncatedCount_le_cond, error_le, mul_assoc, one_add_mul]
    _ ≤ κ (r + 4000) * cond S := mul_cond_le_mul_cond (by small [(σ.le_dim_pow · (finrank ℚ F))])

end FunctionField.AffineModel.IsGenericAtLevel
