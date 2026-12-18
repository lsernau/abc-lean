import Lib.Birational.BaseLocus
import Lib.Cartier.Level
import Lib.Cartier.Limit

/-!
# Conductor elements from components of base loci

This file finds, modulo `p`, one function `b ≠ 0` that multiplies all functions on the base of a
family of subvarieties into a space of bounded degree, up to `p`-th powers. We call `b` a conductor
element. In `Lib.Birational.Effective.BigLevel` it serves to pass from the generic fibre to the
whole variety, a step for which the classical proof uses Kawamata's subadjunction formula.

Let `K` have characteristic zero. Let `L / K`, with `q` generators, be the function field of the
base, `Y ⊇ L` that of the total space, and `y` the affine coordinates of the generic fibre, which
lie in `Y`. Assume that `Y` is algebraic over `K(y)`, and that this fibre is a component of the
common zeros of the polynomials over `L` of degree `m` whose value at `y` vanishes to order `a` when
their coefficients move with the base and `y` stays fixed (`polynomialsOfOrder`). Modulo `p`,
measure degrees by a multiplicative filtration `M` of the reduction `Λ` of `Y`, with `y` of degree
`c`, that is, in `M c`. Let `a / m` be a positive integer that divides `c`. Then `L` reduces into
subfields `F` such that, for almost all `p`, some `b ≠ 0` has `F b` in the `F^p`-span of `M (μ p)`,
where `μ = (q + 1) c m / a` (`Reduction.exists_isConductorElement`). For the proof, the ideal of
the diagonal of `L` becomes nilpotent in the tensor square of `Λ` over the `p`-th powers of the
generators. Let `x` be a last nonzero product of polynomials of order `a`. The ideal of `y` is
minimal over the polynomials that annihilate `x` for almost all `p`, so it annihilates a multiple of
`x`. Then `F` consists of the elements that act on this multiple alike from both factors, and `b` is
one of its coordinates.

Reference: cf. Tsuji, Pluricanonical systems of projective varieties of general type I, 2006.
-/

open Cartier Filter FunctionField IntermediateField Set Submodule TensorProduct
open Ultrafilter.Ultraproduct
open MvPolynomial (aeval)
open IsScalarTower (toAlgHom)
open Algebra.TensorProduct hiding map

namespace Cartier

/-! ### The annihilator of the diagonal -/

section Socle

variable {E Λ σ : Type} [Field E] [Field Λ] [Algebra E Λ]

/-- **A last nonzero product.** Let `𝔫 ^ (N + 1) = 0` and `a > 0`. For some `i ≤ N / a` there is
`x ≠ 0` in `H ^ i` that is annihilated by all members of `H` in `𝔫 ^ a`. -/
theorem exists_mem_pow_forall_mul_eq_zero {Q : Type} [CommRing Q] [Nontrivial Q] [Algebra E Q]
    (H : Submodule E Q) {𝔫 : Ideal Q} {N a : ℕ} (nilpotent : 𝔫 ^ (N + 1) = ⊥) (pos : 0 < a) :
    ∃ i : ℕ, a * i ≤ N ∧ ∃ x ∈ H ^ i, x ≠ 0 ∧ ∀ s ∈ H, s ∈ 𝔫 ^ a → s * x = 0 := by
  -- Take `x` in the last nonzero power of the space `S` of these members.
  let S := H ⊓ (𝔫 ^ a).restrictScalars E
  have large {i} (lt : N < a * i) : S ^ i = ⊥ := by
    grw [eq_bot_iff, show S ≤ _ from inf_le_right, ← restrictScalars_pow (by grind), ← pow_mul,
      Ideal.pow_le_pow_right lt, nilpotent, restrictScalars_bot]
  obtain ⟨i, nonzero, last⟩ := Nat.exists_not_and_succ_of_not_zero_of_exists (p := (S ^ · = ⊥))
    one_ne_zero ⟨N + 1, large (Nat.le_mul_of_pos_left _ pos)⟩
  obtain ⟨x, mem, ne⟩ := (Submodule.ne_bot_iff _).1 nonzero
  exact ⟨i, le_of_not_gt (mt large nonzero), x, pow_le_pow_left' (a := S) inf_le_left i mem, ne,
    fun s hs small ↦ last.le (mul_mem_mul_rev mem ⟨hs, small⟩)⟩

/-- If `q` elements `X` have their `p`-th powers in `E`, then a product of `q p + 1` of their
displacements `X l ⊗ 1 - 1 ⊗ X l` is zero, as their `p`-th powers are zero. -/
theorem span_displacement_pow_eq_bot [Fintype σ] {X : σ → Λ} {p : ℕ} [Fact p.Prime] [CharP Λ p]
    (powers : ∀ l, X l ^ p ∈ range (algebraMap E Λ)) :
    Ideal.span (range fun l ↦ displacement E Λ (X l)) ^ (Fintype.card σ * p + 1) = ⊥ := by
  have : CharP (Λ ⊗[E] Λ) p := (Algebra.charP_iff Λ _ p).1 inferInstance
  -- The `p`-th power is the displacement of `X l ^ p`, which lies in `E`.
  have pow_eq (l) : displacement E Λ (X l) ^ p = 0 := by
    obtain ⟨e, eq⟩ := powers l
    simpa [sub_pow_char, sub_eq_zero, ← eq] using tmul_one_eq_one_tmul e
  -- A product of `q p + 1` generators contains some generator `p` times.
  grw [eq_bot_iff, Ideal.span_range_pow_le _ (lt_add_one _), Ideal.span_le]
  simp [pow_eq]

/-- If a polynomial `y ≠ 0` over `Λ`, of degree at most `d` in the `1 ⊗ w j`, is annihilated by
`x ⊗ 1 - 1 ⊗ x` for all `x ∈ X`, then some `b ≠ 0` in `Λ` multiplies `X` into the polynomials over
`E` of degree at most `d` in `w`. -/
theorem exists_mul_mem_of_displacement_mul_eq_zero {X : Set Λ} {w : σ → Λ} {d : ℕ} {y : Λ ⊗[E] Λ}
    (hy : y ∈ affineForms Λ (range fun j ↦ (1 : Λ) ⊗ₜ[E] w j) ^ d) (ne : y ≠ 0)
    (killed : ∀ x ∈ X, displacement E Λ x * y = 0) :
    ∃ b ≠ (0 : Λ), ∀ c ∈ X, c * b ∈ affineForms E (range w) ^ d := by
  -- The polynomial lies in `Λ ⊗ V`. Take for `b` a nonzero coordinate in a basis of the first
  -- factor.
  set V := affineForms E (range w) ^ d
  replace hy : y ∈ V.baseChange Λ := by
    have image : insert 1 (range fun j ↦ (1 : Λ) ⊗ₜ[E] w j) =
        includeRight (R := E) (A := Λ) '' insert 1 (range w) := by
      simp [image_insert_eq, ← range_comp', one_def]
    rw [affineForms, image, span_pow, ← image_pow] at hy
    rwa [show V = _ from span_pow _ d, baseChange_span]
  classical
  let coord := equivFinsuppOfBasisLeft (N := Λ) (Module.Free.chooseBasis E Λ)
  obtain ⟨k, hk⟩ : ∃ k, coord y k ≠ 0 := Finsupp.ne_iff.1 (coord.map_ne_zero_iff.2 ne)
  have linear (a : Λ) (y : Λ ⊗[E] Λ) : coord (1 ⊗ₜ a * y) k = a * coord y k := by
    induction y <;> simp_all [coord, mul_add]
  have mem : ∀ y ∈ V.baseChange Λ, coord y k ∈ V := by
    rintro _ ⟨y, rfl⟩
    induction y <;> simp_all [coord, add_mem, V.smul_mem]
  refine ⟨coord y k, hk, fun c hc ↦ ?_⟩
  have same : c • y = 1 ⊗ₜ c * y := by
    simpa [sub_mul, sub_eq_zero, Algebra.smul_def] using killed c hc
  rw [← linear, ← same]
  exact mem _ (smul_mem _ c hy)

end Socle

/-! ### Reduction of a family of subvarieties

Let `K ⊆ L ⊆ Y` be fields, and `R` a reduction of `Y / K` to fields `Λ p / κ p` of characteristic
`p`: its maps `r p : Y → Λ p` respect each sum and each product for almost all `p`, which refers to
a fixed ultrafilter on the primes. Let `E p` be fields between `κ p` and `Λ p`. -/

variable {K L Y ν : Type} [Field K] [Field L] [Field Y] [Algebra K L] [Algebra K Y] [Algebra L Y]
    [IsScalarTower K L Y]

variable {R : Reduction K Y} {E : ∀ p, IntermediateField (R.κ p) (R.Λ p)}

/-- Reduction modulo `p` extends to tensor products. There are maps
`π p : L ⊗[K] Y → Λ p ⊗[E p] Λ p` that respect each sum and product for almost all `p` and act by
the reduction on both factors; the first factor is that of the scalars. -/
theorem Reduction.exists_tensorProduct : ∃ π : ∀ p, L ⊗[K] Y → R.Λ p ⊗[E p] R.Λ p,
    IsAlmostAlgHom (algebraMap L R.Ultraproduct) π ∧
      ∀ u, ∀ᶠ p in primeUltrafilter, π p (1 ⊗ₜ u) = 1 ⊗ₜ R.red p u := by
  -- The maps `r ⊗ 1` and `1 ⊗ r` to the ultraproduct agree on `K`, which reduces into `κ ⊆ E`.
  -- Multiply them.
  let A := primeUltrafilter.Product fun p ↦ R.Λ p ⊗[E p] R.Λ p
  let x : Y →+* A :=
    (Ultrafilter.Ultraproduct.map _ fun _ ↦ includeLeftRingHom).comp R.hom.toUltraproduct
  let f : Y →+* A :=
    (Ultrafilter.Ultraproduct.map _ fun _ ↦ includeRight.toRingHom).comp R.hom.toUltraproduct
  have constant (c) : x (algebraMap K Y c) = f (algebraMap K Y c) :=
    classOf_eq_iff.2 <| (R.hom.map_algebraMap c).mono fun p ⟨t, eq⟩ ↦
      tmul_one_eq_one_tmul (⟨_, mem_of_eq_of_mem eq ((E p).algebraMap_mem t)⟩ : E p)
  algebraize [f.comp (algebraMap K Y)]
  let x' : Y →ₐ[K] A := { x with commutes' := constant }
  let f' : Y →ₐ[K] A := { f with commutes' _ := rfl }
  let product := productMap (x'.comp (toAlgHom K L Y)) f'
  obtain ⟨π, hπ, represents⟩ := exists_isAlmostAlgHom (ρ := algebraMap L R.Ultraproduct)
    product.toRingHom fun c ↦ productMap_left_apply ..
  refine ⟨π, hπ, fun u ↦ ?_⟩
  rw [hπ.eventually_eq_iff, represents]
  exact productMap_right_apply ..

variable [CharZero K] [Finite ν] {y : ν → Y} {A : ℕ}
  (algebraic : Algebra.IsAlgebraic (Algebra.adjoin K (range y)) Y)
  (minimal : IsBaseLocusComponent K L y A)
  {ρ : Type} [Fintype ρ] {X : ρ → L} (generators : adjoin K (range X) = ⊤)
include algebraic minimal generators

/-- **A polynomial of low degree annihilates the diagonal modulo `p`.** Let `L` be generated over
`K` by `q` elements `X`, and let `Y` be algebraic over `K[y]`. Let `y` be generic on a component of
the common zeros of the polynomials over `L` of degree at most some `m` that vanish at `y` to order
`A * m > 0` (`IsBaseLocusComponent`). Let the maps `r p` reduce `Y` to fields `Λ p` of
characteristic `p` (`Reduction`), and let the subfield `E p` contain the `p`-th powers of the images
of `X`. "Almost all" refers to a fixed ultrafilter on the primes. Then in the tensor square of `Λ p`
over `E p` there are polynomials `x p` in `1 ⊗ r y`, almost all nonzero and of degree at most
`(q + 1) p / A`, such that each displacement `r c ⊗ 1 - 1 ⊗ r c` with `c ∈ L` annihilates almost all
of them. -/
theorem Reduction.exists_lowDegree_annihilates_diagonal
    (powers : ∀ (p : Nat.Primes) l, R.red p (algebraMap L Y (X l)) ^ (p : ℕ) ∈ E p) :
    ∃ x : ∀ p, R.Λ p ⊗[E p] R.Λ p, (∀ᶠ p : Nat.Primes in primeUltrafilter, x p ≠ 0 ∧
      ∃ e : ℕ, A * e ≤ (Fintype.card ρ + 1) * p ∧
        x p ∈ affineForms (R.Λ p) (range fun l ↦ (1 : R.Λ p) ⊗ₜ[E p] R.red p (y l)) ^ e) ∧
      ∀ c, ∀ᶠ p in primeUltrafilter,
        displacement (E p) _ (R.red p (algebraMap L Y c)) * x p = 0 := by
  -- Map `L ⊗ Y` to the ultraproduct of the tensor squares, where the ideal of the diagonal is
  -- nilpotent term by term, and apply `exists_ne_zero_and_displacement_mul_eq_zero` there.
  -- The displacements of the `X` generate a nilpotent ideal `𝔫 p`.
  set r := R.red
  let d' (p) (c : L) := displacement (E p) (R.Λ p) (r p (algebraMap L Y c))
  let 𝔫 (p) := Ideal.span (range fun l ↦ d' p (X l))
  have nilpotent (p : Nat.Primes) : 𝔫 p ^ (Fintype.card ρ * p + 1) = ⊥ :=
    span_displacement_pow_eq_bot fun l ↦ ⟨⟨_, powers p l⟩, rfl⟩
  -- Reduce `L ⊗ Y` by `π`. As `π` is linear over itself, it reduces ideals. The ideal of the
  -- diagonal reduces to `𝔫`.
  obtain ⟨π, hπ, right : ∀ u, ∀ᶠ p in primeUltrafilter, π p (1 ⊗ₜ u) = 1 ⊗ₜ r p u⟩ :=
    R.exists_tensorProduct (L := L) (E := E)
  have overSelf : IsAlmostAlgHom hπ.toUltraproduct π := { hπ with commutes _ := rfl }
  let d (c : L) := displacement K Y c
  have difference (c) : ∀ᶠ p in primeUltrafilter, π p (d c) = d' p c := by
    filter_upwards [classOf_eq_iff.1 (hπ.commutes c), right (algebraMap L Y c),
      hπ.map_add (d c) (1 ⊗ₜ algebraMap L Y c)]
    simp +contextual [d, d', r, displacement]
  have diagonal : overSelf.Reduces (RingHom.ker (toDiagonal K L Y)) 𝔫 := by
    refine ⟨_, finite_range _, ker_toDiagonal_eq_span generators, ?_⟩
    filter_upwards [eventually_all.2 fun l ↦ difference (X l)] with p eq
    simp [𝔫, ← range_comp', ← eq, d]
  -- The values `φ P` of polynomials reduce to polynomials of no larger degree.
  let φ := aevalTmul K L y
  let H (p) := affineForms (R.Λ p) (range fun l ↦ (1 : R.Λ p) ⊗ₜ[E p] r p (y l))
  have degree {P : MvPolynomial ν L} {n : ℕ} (le : P.totalDegree ≤ n) :
      ∀ᶠ p in primeUltrafilter, π p (φ P) ∈ H p ^ n := by
    have mem : φ P ∈ affineForms L (range fun l ↦ (1 : L) ⊗ₜ[K] y l) ^ n :=
      mem_affineForms_pow_range_iff_exists_aeval.2 ⟨P, le, rfl⟩
    filter_upwards [((hπ.reduces_affineForms (finite_range _)).pow n).eventually_mem mem,
      eventually_all.2 fun l ↦ right (y l)] with p mem eq
    simpa only [← range_comp', eq] using mem
  -- Let `x` be a last nonzero product of polynomials of degree `m` in `𝔫 ^ (A m)`, and `i` their
  -- number. Let `f` send `u` to the class of the `π p u`. The values of order `A m` reduce to such
  -- polynomials, so they annihilate the class `ξ` of `x`.
  obtain ⟨m, pos, minimal⟩ := minimal
  have nontrivial (p) : Nontrivial (R.Λ p ⊗[E p] R.Λ p) := (toDiagonal ..).domain_nontrivial
  choose i (few : ∀ p, A * m * i p ≤ Fintype.card ρ * p) x (mem : ∀ p, x p ∈ (H p ^ m) ^ i p)
    (ne : ∀ p, x p ≠ 0) (last : ∀ p, ∀ s ∈ H p ^ m, s ∈ 𝔫 p ^ (A * m) → s * x p = 0) using
    fun p ↦ exists_mem_pow_forall_mul_eq_zero (H p ^ m) (nilpotent p) pos
  let f := hπ.toUltraproduct
  let ξ := primeUltrafilter.classOf x
  have values (P) (hP : P ∈ polynomialsOfOrder K L y m (A * m)) : f (φ P) * ξ = 0 := by
    have order : ∀ᶠ p in primeUltrafilter, π p (φ P) ∈ 𝔫 p ^ (A * m) :=
      (diagonal.pow _).eventually_mem hP.2
    have zero : ∀ᶠ p in primeUltrafilter, π p (φ P) * x p = 0 := by
      filter_upwards [degree hP.1, order] with p using last p _
    exact classOf_eq_zero_iff.2 zero
  -- If `u` does not vanish on the diagonal, a multiple has the form `e + 1`, where `e` vanishes
  -- there. Then `e` becomes nilpotent, so `u` becomes a unit.
  have unit (u) (ne : toDiagonal K L Y u ≠ 0) : IsUnit (f u) := by
    let e := 1 ⊗ₜ (toDiagonal K L Y u)⁻¹ * u - 1
    have small : ∀ᶠ p in primeUltrafilter, π p e ∈ 𝔫 p := diagonal.eventually_mem (by simp [e, ne])
    have units : ∀ᶠ p in primeUltrafilter, IsUnit (π p e + 1) := small.mono fun p mem ↦
      IsNilpotent.isUnit_add_one ⟨_, (nilpotent p).le (Ideal.pow_mem_pow mem _)⟩
    have multiple : IsUnit (f e + 1) := isUnit_classOf units
    rw [map_sub, map_one, sub_add_cancel, map_mul] at multiple
    exact isUnit_of_mul_isUnit_right multiple
  -- So the product of `x` and some polynomial `Q` is not zero, and the displacements annihilate it.
  obtain ⟨Q, nonzero, killed⟩ : ∃ Q, f (φ Q) * ξ ≠ 0 ∧ ∀ c, f (d c) * (f (φ Q) * ξ) = 0 :=
    exists_ne_zero_and_displacement_mul_eq_zero algebraic minimal f unit
      (classOf_ne_zero_iff.2 (.of_forall ne)) values
  refine ⟨fun p ↦ π p (φ Q) * x p, ?_, fun c ↦ ?_⟩
  · -- The fixed degree of `Q` is at most `p / A` for large `p`.
    filter_upwards [classOf_ne_zero_iff.1 nonzero, degree (P := Q) le_rfl,
      tendsto_coe_primeUltrafilter_atTop.eventually_ge_atTop (A * Q.totalDegree)]
      with p ne hQ (large : A * Q.totalDegree ≤ p)
    have low : A * (Q.totalDegree + m * i p) ≤ (Fintype.card ρ + 1) * p := by linarith [few p]
    refine ⟨ne, _, low, ?_⟩
    rw [pow_add, pow_mul]
    exact mul_mem_mul hQ (mem p)
  · filter_upwards [classOf_eq_zero_iff.1 (killed c), difference c]
      with p (zero : π p (d c) * (π p (φ Q) * x p) = 0) eq
    rwa [eq] at zero

/-- **Existence of conductor elements.** Let `K ⊆ L ⊆ Y` be fields, with `L` generated over `K` by
`q` elements `X` and `Y` algebraic over `K[y]`. Let `y` be generic on a component of the common
zeros of the polynomials over `L` of degree at most some `m` and order `A m > 0` at `y`
(`IsBaseLocusComponent`). Let `R` map `Y` to fields of characteristic `p`, compatibly with each sum
and product for almost all primes `p` (`Reduction`). Let `M p` be multiplicative filtrations of
these fields whose step `A * c` contains the image of `y`. Then there are subfields `F p` such that
each element of `L` reduces into `F p` for almost all `p`, and for almost all `p` some `b ≠ 0`
multiplies `F p` into the span of step `(q + 1) * c * p` over the `p`-th powers of `F p`
(`IsConductorElement`). The bound arises because `b` comes from a polynomial of degree at most
`(q + 1) p / A` in `y`. -/
theorem Reduction.exists_isConductorElement
    {M : ∀ p, ℕ → Submodule (R.κ p) (R.Λ p)} (hM : ∀ p, IsAlgebraFiltration (M p)) {c : ℕ}
    (mem : ∀ p, R.red p '' range y ⊆ M p (A * c)) :
    ∃ F : ∀ p, Subfield (R.Λ p),
      (∀ c, ∀ᶠ p in primeUltrafilter, R.red p (algebraMap L Y c) ∈ F p) ∧
      ∀ᶠ p : Nat.Primes in primeUltrafilter,
        ∃ b, IsConductorElement p (M p) (F p) b ((Fintype.card ρ + 1) * c) := by
  -- In `Λ ⊗ Λ` over `E = κ(X^p)` some polynomial `x ≠ 0` of degree `e ≤ (q + 1) p / A` is
  -- annihilated by the displacements `d` of the reductions of `L`.
  let r (p) (c : L) := R.red p (algebraMap L Y c)
  let E (p : Nat.Primes) := adjoin (R.κ p) (range fun j ↦ r p (X j) ^ (p : ℕ))
  let d (p) (u : R.Λ p) := displacement (E p) (R.Λ p) u
  obtain ⟨x, socle, killed : ∀ c, ∀ᶠ p in primeUltrafilter, d p (r p c) * x p = 0⟩ :=
    R.exists_lowDegree_annihilates_diagonal algebraic minimal generators
      fun p j ↦ subset_adjoin _ _ (mem_range_self j)
  -- The elements whose displacement annihilates `x` form a field `F`, into which `L` reduces.
  choose F (mem_F : ∀ p {u}, u ∈ F p ↔ d p u * x p = 0) using
    fun p ↦ exists_mem_iff_displacement_mem (M := R.Λ p) (LinearMap.mulRight _ (x p)).ker
  refine ⟨fun p ↦ (F p).toSubfield, fun c ↦ (killed c).mono fun p ↦ (mem_F p).2, ?_⟩
  filter_upwards [socle, eventually_all.2 (killed <| X ·)] with p ⟨ne, e, low, degree⟩ killed
  -- It contains the perfect field `κ` and the `X`, so `E ⊆ F^p`.
  have roots : (E p).toSubfield ≤ (F p).toSubfield.map (_root_.frobenius _ p) := by
    refine adjoin_le_subfield _ _ (range_subset_iff.2 fun u ↦ ?_)
      (range_subset_iff.2 fun j ↦ ⟨r p (X j), (mem_F p).2 (killed j), rfl⟩)
    obtain ⟨v, rfl⟩ := surjective_frobenius (R.κ p) p u
    have root : algebraMap _ (R.Λ p) v ∈ F p := (F p).algebraMap_mem ⟨_, (E p).algebraMap_mem v⟩
    exact ⟨_, root, (map_pow ..).symm⟩
  -- A coordinate `b` of `x` multiplies `F` into the polynomials of degree `e`. These have the level
  -- `A c e ≤ (q + 1) c p`.
  obtain ⟨b, b_ne, multiples⟩ :=
    exists_mul_mem_of_displacement_mul_eq_zero (X := F p) degree ne fun _ ↦ (mem_F p).1
  have level : affineForms (E p) (range fun j ↦ R.red p (y j)) ^ e ≤
      span (E p) (M p ((Fintype.card ρ + 1) * c * p) : Set (R.Λ p)) :=
    range_comp' .. ▸ affineForms_pow_le_span_step (hM p) (mem p)
      (by linarith [Nat.mul_le_mul_left c low])
  exact ⟨b, b_ne, fun u hu ↦ span_subset_span_of_le roots (level (multiples u hu))⟩

end Cartier
