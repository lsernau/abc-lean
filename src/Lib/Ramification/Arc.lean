import Lib.NumberField.Galois.Complex
import Lib.Valuation.Inertia.FrobeniusLift
import Lib.Elimination.Root.Sign
import Lib.Elimination.Specialization.GenericUpTo
import Lib.LaurentSeries.Convergent
import Lib.LaurentSeries.Eisenstein
import Lib.Padic.Ramification.Witt
import Lib.Ramification.Branch

/-!
# Puiseux branches through an algebraic point

This file computes the value of an algebraic function at a point `p`-adically close to its branch
locus by summing its Puiseux series along a monomial curve. The model is `√t` at a point where `p`
divides `t`.

All functions lie in one finite Galois extension `N` of `ℚ(t)` inside `ℂ`, for algebraically
independent `t`. The point is a place `π` that gives them complex values. Apply `π` to the
coefficients of an expansion (`PadicBranch.series`). Series whose coefficients are integral and
unramified at a `p`-adic place over a number field `k` (`inertiaIntegers`) are summed at a root
of a uniformiser (`PadicBranch.sum`), and inertia acts on the sums as the rotations `X ↦ μ X` act on
the series. A function is *summable* if the sum is its value.

Main result, `exists_isRingOfGerms`: if there is a branch at all (`nonempty_padicBranch`),
then along some branch the summable functions contain a ring that holds `t` and has no unramified
cover in `N`. Take a minimal group of automorphisms whose integral invariants are summable along
some branch, and invert those with a summable inverse. By a variant of Eisenstein's theorem on
algebraic series, the Galois closure of an unramified cover is summable along some branch too
(`exists_forall_mem_summable`), so the group fixes the cover.
`New.Shimura.GaloisOrbit.Families.MonomialCurves` and `DegeneratePlaces` use this.

Reference: Beckmann, On extensions of number fields obtained by specializing branched coverings,
1991, Prop. 4.2 (one variable), as corrected in Legrand, arXiv 1310.2189, §2.2.3; SGA 1, 1971
(Abhyankar's lemma).
-/

open Set LaurentSeries Modular Size FunctionField PlaceOver IntermediateField AffineBranch
open MvPolynomial Valuation.IsRankOneDiscrete

noncomputable section

namespace Ramification

variable {w : ValuationSubring ℂ} {s : ℂ} {m : ℤ} {p : ℕ} [Fact p.Prime] {v : PadicPlace p}
  {e : ℕ}

/-! ### Uniformisers -/

variable {π : PlaceOver AlgebraicNumber ℂ ℂ} {k : IntermediateField ℚ ℂ}

/-- The valuation of `k` at the place `v`. -/
local notation "𝑣ₖ" => Valuation.comap (algebraMap k ℂ) (ValuationSubring.valuation v.ring)

section Uniformizer

variable [NumberField k]

/-- On a number field a `p`-adic place of `ℂ` is discrete: it is the place of a prime `l`. -/
instance : Valuation.IsRankOneDiscrete 𝑣ₖ := by
  obtain ⟨l, -, below⟩ := v.isPadic_abs.exists_liesOver k
  have above : v.ring.LiesOver l.valuationRing := below.comap_valuationSubring
  have : (l.valuation k).IsRankOneDiscrete := .mk' _
  exact .of_isEquiv above.comap_isEquiv.symm

variable (v k) in
/-- The size at `v` of the uniformisers of the number field `k`: the largest value below one. -/
abbrev uniformizerSize : v.ring.ValueGroup := generator 𝑣ₖ

local notation "γ" => uniformizerSize v k

theorem uniformizerSize_mem_Ioo : γ ∈ Ioo 0 1 := ⟨Units.zero_lt _, generator_lt_one 𝑣ₖ⟩

variable (v k) in
theorem exists_valuation_eq_uniformizerSize : ∃ ϖ : k, v.ring.valuation ϖ = γ :=
  generator_mem_range k 𝑣ₖ

variable (v k) in
/-- The number `c` lies in `k` and has the order `n` at `v`: its size is the power `γ ^ n` of the
size `γ` of a uniformiser of `k`. The uniformisers are the numbers of order one. -/
structure HasOrder (c : ℂ) (n : ℕ) : Prop where
  mem : c ∈ k
  valuation_eq : v.ring.valuation c = γ ^ n

/-- An `e`-th root `s` of a uniformiser has `|s| ^ e = γ`. -/
theorem HasOrder.valuation_pow (h : HasOrder v k (s ^ e) 1) : v.ring.valuation s ^ e = γ := by
  simpa using h.valuation_eq

/-- A root of a uniformiser lies in the punctured unit disc. -/
theorem HasOrder.valuation_mem_Ioo [NeZero e] (h : HasOrder v k (s ^ e) 1) :
    v.ring.valuation s ∈ Ioo 0 1 := by
  have mem : γ ∈ Ioo 0 1 := uniformizerSize_mem_Ioo
  simpa [← h.valuation_pow, pow_pos_iff, pow_lt_one_iff, NeZero.ne e] using mem

/-- The size of a nonzero number of `k` is a power of `γ`. -/
theorem exists_valuation_eq_zpow (c : k) (ne : v.ring.valuation c ≠ 0) :
    ∃ n : ℤ, v.ring.valuation c = γ ^ n := by
  simpa [Subgroup.mem_zpowers_iff, eq_comm] using
    (generator_zpowers_eq_range k 𝑣ₖ).ge ⟨⟨c, rfl⟩, ne⟩

/-- An integer of `k` that is larger than the `n`-th power of a uniformiser, of size `γ ^ n`, has
an order `l < n`. -/
theorem exists_lt_hasOrder {c : ℂ} (rational : c ∈ k) (integral : c ∈ v.ring) {n : ℕ}
    (large : γ ^ n < v.ring.valuation c) : ∃ l < n, HasOrder v k c l := by
  obtain ⟨pos, lt⟩ : γ ∈ Ioo 0 1 := uniformizerSize_mem_Ioo
  obtain ⟨l, eq : v.ring.valuation c = γ ^ l⟩ :=
    exists_valuation_eq_zpow ⟨c, rational⟩ (ne_zero_of_lt large)
  -- As `γ < 1`, the bounds `γ ^ n < γ ^ l ≤ 1` mean `0 ≤ l < n`.
  have le_one : γ ^ l ≤ 1 := eq.ge.trans ((v.ring.valuation_le_one_iff c).2 integral)
  lift l to ℕ using (zpow_le_one_iff_right_of_lt_one₀ pos lt).1 le_one
  rw [zpow_natCast] at eq
  exact ⟨l, (pow_lt_pow_iff_right_of_lt_one₀ pos lt).1 (large.trans_eq eq), rational, eq⟩

/-- **Inertia permutes the roots of a uniformiser transitively.** If `s ^ e` is a uniformiser of a
number field `k` and `r ^ e = s ^ e`, some element of the inertia group over `k` takes `s` to
`r`. -/
theorem exists_inertia_apply_eq [NeZero e] (h : HasOrder v k (s ^ e) 1) {r : ℂ}
    (hr : r ^ e = s ^ e) : ∃ τ : v.ring.inertia Gal(ℂ/k), τ.1 s = r := by
  -- The orbit `O` of `s` lies among the roots of `P`. Inertia fixes the product `c` of its members.
  let G := v.ring.inertia Gal(ℂ/k)
  let O := MulAction.orbit G s
  let P : Polynomial k := .X ^ e - .C ⟨s ^ e, h.mem⟩
  have mem_iff {r} : r ∈ P.rootSet ℂ ↔ r ^ e = s ^ e := by
    simp [P, Polynomial.mem_rootSet, Polynomial.X_pow_sub_C_ne_zero (NeZero.pos e), sub_eq_zero]
  have subset : O ⊆ P.rootSet ℂ :=
    range_subset_iff.2 (Polynomial.smul_mem_rootSet · (mem_iff.2 rfl))
  have finite : O.Finite := (P.rootSet_finite ℂ).subset subset
  have := finite.fintype
  let c := ∏ r : O, r.1
  have fixed (τ : G) : τ • c = c :=
    Finset.smul_prod'.trans (Equiv.prod_comp (MulAction.toPerm τ) Subtype.val)
  have value (r : O) : v.ring.valuation r = v.ring.valuation s := by
    simpa [NeZero.ne e] using congrArg v.ring.valuation (mem_iff.1 (subset r.2))
  have size : v.ring.valuation c = v.ring.valuation s ^ O.ncard := by simp [c, value]
  obtain ⟨pos, lt⟩ := h.valuation_mem_Ioo
  -- So `c` has the size of some `a ∈ k`. Hence `e` divides the number of members of the orbit,
  -- which therefore holds all the roots.
  obtain ⟨a, same : v.ring.valuation c = v.ring.valuation a⟩ :=
    v.exists_valuation_eq_of_mem_inertiaField
      (.prod _ fun r _ ↦ (isAlgebraic_of_mem_rootSet (subset r.2)).isIntegral) fixed
  obtain ⟨n, eq⟩ := exists_valuation_eq_zpow (v := v) a (by simp [← same, size, pos.ne'])
  have count : (O.ncard : ℤ) = e * n :=
    (zpow_right_inj₀ pos lt.ne).1
      (by simpa [← h.valuation_pow, ← same, size, zpow_mul] using eq)
  have card : (P.rootSet ℂ).ncard ≤ O.ncard :=
    ((P.ncard_rootSet_le ℂ).trans_eq (Polynomial.natDegree_X_pow_sub_C _)).trans <|
      Nat.le_of_dvd ((MulAction.nonempty_orbit s).ncard_pos finite)
        (Int.natCast_dvd_natCast.1 ⟨n, count⟩)
  have all : O = P.rootSet ℂ := eq_of_subset_of_ncard_le subset card
  exact all.ge (mem_iff.2 hr)

end Uniformizer

/-! ### Series with unramified coefficients

The *unramified* integers are those of the inertia field of `w` over `k` (`inertiaIntegers`). -/

/-- A variant of **Eisenstein's theorem on algebraic series**, with inertia. Let a finite group act
on a ring `C` so that the inertia groups of all primes act trivially. If `χ` takes the invariants
to series with unramified coefficients, it takes all of `C` to such series. -/
theorem mem_coeffSubring_inertiaIntegers_of_free {G C : Type} [Group G] [Finite G] [CommRing C]
    [MulSemiringAction G C] {χ : C →+* ℂ⸨X⸩}
    (invariants : ∀ b, (∀ g : G, g • b = b) →
      χ b ∈ coeffSubring (w.inertiaIntegers k).toSubring)
    (free : ∀ (P : Ideal C) [P.IsPrime], ∀ g ∈ P.inertia G, ∀ b : C, g • b = b) (b : C) :
    χ b ∈ coeffSubring (w.inertiaIntegers k).toSubring := by
  -- The coefficients are integral, so `χ` comes from series `ψ b` over `w`.
  obtain ⟨ψ, lifts⟩ := RingHom.exists_comp_eq_of_forall_mem_range
    (mapRingHom_injective w.subtype_injective) χ fun b ↦ (coeffSubring_eq_range _).le <|
      mem_coeffSubring_of_free (fun b hb n ↦ (invariants b hb n).1) free b
  have coeff (b n) : (χ b).coeff n = (ψ b).coeff n := congr(($(lifts b)).coeff n).symm
  -- An inertia element `τ` fixes the series of the invariants, so it acts as some `g`.
  refine fun n ↦ ⟨coeff b n ▸ ((ψ b).coeff n).2, fun τ ↦ ?_⟩
  obtain ⟨g, moves⟩ : ∃ g : G, ∀ b, (mapRingHom τ.1.toRingHom).comp χ b = χ (g • b) :=
    RingHom.exists_eq_comp_smul_of_finite fun b hb ↦
      HahnSeries.ext (funext fun n ↦ (invariants b hb n).2 τ)
  replace moves (b n) : τ.1 ((χ b).coeff n) = (χ (g • b)).coeff n := congr(($(moves b)).coeff n)
  -- As `τ` keeps the residues, so does `g`. Hence it fixes `b`.
  let residue := (mapRingHom (IsLocalRing.residue w)).comp ψ
  have keeps (b) : residue (g • b) = residue b := by
    ext n
    refine w.residue_eq_iff_valuation_sub_lt_one.2 ?_
    rw [← coeff, ← moves, coeff]
    exact τ.2 _ ((ψ b).coeff n).2
  have := RingHom.ker_isPrime residue
  have fixes : g • b = b := free (RingHom.ker residue) g (by simp [keeps]) b
  exact (moves b n).trans (by rw [fixes])

/-! ### Branches through a point -/

variable {ι : Type} {t : ι → ℂ} {b : ι → ℕ} {N : IntermediateField (adjoin ℚ (range t)) ℂ}
  {c c' : N} {μ : ℂˣ} [NumberField k]

variable (v π k e b N) in
/-- A Puiseux expansion of the functions in an extension `N` of `ℚ(t)` along the monomial curve
`t i * (X ^ e) ^ b i`, with a number `s` that fixes the scale for summing series `p`-adically. Here
`s ^ e` is a uniformiser of `k` at `v`, and the place `π` sends the coordinates `t i` to numbers of
the orders `b i`. -/
structure PadicBranch where
  /-- The number at which series are summed. -/
  s : ℂˣ
  /-- The expansion of functions in series. -/
  χ : N →+* ℂ⸨X⸩
  /-- The number `s ^ e` is a uniformiser of `k`. -/
  uniformizer : HasOrder v k (s ^ e) 1
  /-- The values of the coordinates lie in `k`, and the exponents are their orders. -/
  hasOrder i : HasOrder v k (π.toSpecialization (t i)) (b i)
  /-- The expansion sends `t i` to `t i * X ^ (e * b i)`. -/
  isPuiseuxBranch : IsPuiseuxBranch e b t χ

/-- Let the place `π` send the coordinates `t i` to numbers in `k` of the orders `b i` at the
`p`-adic place `v`. If there is an expansion along the monomial curve through `t`, then there is a
branch. -/
theorem nonempty_padicBranch [NeZero e]
    (orders : ∀ i, HasOrder v k (π.toSpecialization (t i)) (b i)) {χ : N →+* ℂ⸨X⸩}
    (branch : IsPuiseuxBranch e b t χ) : Nonempty (PadicBranch v e π k b N) := by
  obtain ⟨⟨ϖ, mem⟩, size : v.ring.valuation ϖ = _⟩ := exists_valuation_eq_uniformizerSize v k
  obtain ⟨s, rfl⟩ := Complex.exists_units_pow_eq e
    ((Valuation.ne_zero_iff _).1 (size.trans_ne uniformizerSize_mem_Ioo.1.ne'))
  have uniformizer : HasOrder v k (s ^ e) 1 := ⟨mem, by simpa using size⟩
  exact ⟨s, χ, uniformizer, orders, branch⟩

namespace PadicBranch

variable [NeZero e] {β : PadicBranch v e π k b N} {f : ℂ⸨X⸩}

theorem valuation_mem_Ioo : v.ring.valuation β.s ∈ Ioo 0 1 := β.uniformizer.valuation_mem_Ioo

theorem abs_lt_one : v.abs β.s < 1 := PadicPlace.ring_valuation_lt_one_iff.1 valuation_mem_Ioo.2

omit [NeZero e] in
/-- If the coefficients are unramified integers, the term of degree `n` is at most `|s| ^ n`. -/
theorem abs_term_le (mem : f ∈ coeffSubring (v.ring.inertiaIntegers k).toSubring) (n : ℤ) :
    v.abs (f.coeff n * β.s ^ n) ≤ v.abs β.s ^ n := by
  have integral : v.abs (f.coeff n) ≤ 1 := (mem n).1
  simpa using mul_le_of_le_one_left (by positivity) integral

/-- A Laurent series whose coefficients are unramified integers converges absolutely in `ℂ_p` at
the number `s` of a branch, a root of a uniformiser. -/
theorem summable_norm_term (mem : f ∈ coeffSubring (v.ring.inertiaIntegers k).toSubring) :
    Summable fun n : ℤ ↦ ‖v (f.coeff n * β.s ^ n)‖ := by
  -- Compare with the geometric series; the negative powers are finite in number.
  obtain ⟨d, pole⟩ := exists_neg_le_orderTop f
  refine .of_nat_of_neg (.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (abs_term_le mem ·) ?_) ?_
  · simpa using summable_geometric_of_lt_one (v.abs.nonneg _) β.abs_lt_one
  · exact summable_of_ne_finset_zero (s := .Iic d) fun n hn ↦ by
      simp [le_orderTop_iff.1 pole (-n) (by simpa using hn)]

variable (β) in
/-- The sum `∑ aₙ s ^ n` in `ℂ_p` of a series `∑ aₙ X ^ n` whose coefficients are unramified
integers. -/
def sum : Specialization ℂ⸨X⸩ ℂ where
  domain := coeffSubring (v.ring.inertiaIntegers k).toSubring
  toFun f := v.symm (∑' n : ℤ, v (f.coeff n * β.s ^ n))
  map_one := by
    rw [tsum_eq_single 0 (by simp +contextual [HahnSeries.coeff_one])]
    simp
  map_add hf hg := by
    rw [← map_add, ← (summable_norm_term hf).of_norm.tsum_add (summable_norm_term hg).of_norm]
    simp [add_mul]
  map_mul {f g} hf hg := by
    -- Take the Cauchy product of the two series over `ℂ_p`.
    have product := hasSum_coeff_mul_mul_zpow_of_summable_norm
      (f := mapRingHom v.toRingHom f) (g := mapRingHom v.toRingHom g) (s := v β.s) (by simp)
      (by simpa using summable_norm_term hf) (by simpa using summable_norm_term hg)
    rw [← map_mul (mapRingHom _)] at product
    simpa [v.map_mul, v.symm.map_mul, -map_mul] using congrArg v.symm product.tsum_eq

@[simp] theorem sum_single (a : ℂ) : β.sum (.single m a) = a * β.s ^ m := by
  -- Only the term of degree `m` is nonzero.
  refine v.symm_apply_eq.2 (?_ : ∑' n : ℤ, v ((HahnSeries.single m a).coeff n * β.s ^ n) = _)
  rw [tsum_eq_single m (by simp +contextual)]
  simp

/-- The sum of a series that vanishes to order at least `m` has absolute value at most `|s| ^ m`. -/
theorem valuation_sum_le (mem : f ∈ β.sum.domain) (pole : m ≤ f.orderTop) :
    v.ring.valuation (β.sum f) ≤ v.ring.valuation β.s ^ m := by
  -- All terms satisfy this bound, and the absolute value is ultrametric.
  have term (n : ℤ) : v.abs (f.coeff n * β.s ^ n) ≤ v.abs β.s ^ m := by
    obtain low | high := lt_or_ge n m
    · simp [le_orderTop_iff.1 pole n low, zpow_nonneg]
    · exact (abs_term_le mem n).trans (zpow_le_zpow_right_of_le_one₀ (by simp) abs_lt_one.le high)
  rw [← map_zpow₀, PadicPlace.ring_valuation_le_iff, map_zpow₀, v.abs_apply, sum,
    RingEquiv.apply_symm_apply]
  exact IsUltrametricDist.norm_tsum_le_of_forall_le term

/-- If a series vanishes to order at least `m` and its sum has the largest possible size `|s| ^ m`,
the coefficient of `X ^ m` is a unit. -/
theorem one_le_valuation_coeff (mem : f ∈ β.sum.domain) (pole : m ≤ f.orderTop)
    (large : v.ring.valuation β.s ^ m ≤ v.ring.valuation (β.sum f)) :
    1 ≤ v.ring.valuation (f.coeff m) := by
  -- The terms after the first one are smaller than the sum, so the first has the size of the sum.
  obtain ⟨pos, lt⟩ := β.valuation_mem_Ioo
  have first : .single m (f.coeff m) ∈ β.sum.domain := single_mem_coeffSubring m (mem m)
  have tail : (m + 1 : ℤ) ≤ (HahnSeries.single m (f.coeff m) - f).orderTop :=
    (startsWith_single ..).le_orderTop_sub ⟨pole, rfl⟩
  have rest := calc v.ring.valuation (f.coeff m * β.s ^ m - β.sum f)
    _ ≤ v.ring.valuation β.s ^ (m + 1) := by
      simpa [β.sum.map_sub first mem] using β.valuation_sum_le (sub_mem first mem) tail
    _ < v.ring.valuation (β.sum f) :=
      (zpow_lt_zpow_right_of_lt_one₀ pos lt (by simp)).trans_le large
  simpa [zpow_pos pos] using large.trans (Valuation.map_eq_of_sub_lt _ rest).ge

variable (β) in
/-- The expansion at the point `π`, scaled so that the curve meets the point at `X = s`. If a
function has the series `∑ aₙ X ^ n` and `π` is finite at all `aₙ`, it is `∑ π (aₙ) (X / s) ^ n`. -/
def series : Specialization N ℂ⸨X⸩ where
  domain := (coeffSubring π.ring.toSubring).comap β.χ
  toFun c := rescale β.s⁻¹ ((β.χ c).map (ZeroHom.mk π.toSpecialization Specialization.map_zero))
  map_one := by simp [← HahnSeries.single_zero_one]
  map_add hf hg := by
    ext n
    simp [π.toSpecialization.map_add (hf n) (hg n), mul_add]
  map_mul hf hg := by
    -- Both series come from series over the ring of `π`, on which `π` is a homomorphism.
    obtain ⟨f, f_eq⟩ := (coeffSubring_eq_range _).le hf
    obtain ⟨g, g_eq⟩ := (coeffSubring_eq_range _).le hg
    rw [map_mul, ← f_eq, ← g_eq, ← map_mul]
    exact map_mul ((rescale β.s⁻¹).toRingHom.comp (mapRingHom π.toSpecialization.toRingHom)) f g

omit [NeZero e] in
@[simp] theorem coeff_series (n : ℤ) :
    (β.series c).coeff n = π.toSpecialization ((β.χ c).coeff n) / β.s ^ n := by
  simp [series, div_eq_inv_mul]

omit [NeZero e] in
theorem le_orderTop_series (pole : m ≤ (β.χ c).orderTop) : m ≤ (β.series c).orderTop :=
  le_orderTop_iff.2 fun n lt ↦ by simp [le_orderTop_iff.1 pole n lt]

variable (β) in
/-- The ring of the *summable* functions: their expansion at `π` has unramified coefficients and
sums to the value of the function at `π`. For `N = ℚ(√t)`, `b = 1` and `e = 2` there are two
branches, `√t ↦ ± √t X`. For odd `p`, `√t` is summable exactly for the sign `+`. -/
def summable : Subring ℂ :=
  let z := β.sum.comp β.series
  { carrier := {a ∈ π.ring | ∃ c : N, c = a ∧ c ∈ z.domain ∧ z c = π.toSpecialization a}
    zero_mem' := ⟨zero_mem _, 0, by simp⟩
    one_mem' := ⟨one_mem _, 1, by simp⟩
    neg_mem' := fun ⟨finite, c, eq, mem, sums⟩ ↦ ⟨neg_mem finite, -c,
      by simp [eq, mem, sums, z.map_neg, π.toSpecialization.map_neg finite]⟩
    add_mem' := fun ⟨finite, c, eq, mem, sums⟩ ⟨finite', c', eq', mem', sums'⟩ ↦
      ⟨add_mem finite finite', c + c', by simp [*, add_mem, z.map_add, π.toSpecialization.map_add]⟩
    mul_mem' := fun ⟨finite, c, eq, mem, sums⟩ ⟨finite', c', eq', mem', sums'⟩ ↦
      ⟨mul_mem finite finite',
        c * c', by simp [*, mul_mem, z.map_mul, π.toSpecialization.map_mul]⟩ }

theorem mem_summable : ↑c ∈ β.summable ↔ ↑c ∈ π.ring ∧
    (c ∈ β.series.domain ∧ β.series c ∈ β.sum.domain) ∧ β.sum (β.series c) = π.toSpecialization c :=
  and_congr_right' ⟨fun ⟨_, eq, h⟩ ↦ Subtype.ext eq ▸ h, fun h ↦ ⟨c, rfl, h⟩⟩

/-- **Vanishing along the branch gives vanishing at the place.** If the series of a summable
function vanishes to order `m`, then `s ^ m` divides its value. -/
theorem valuation_le (mem : ↑c ∈ β.summable) (pole : m ≤ (β.χ c).orderTop) :
    v.ring.valuation (π.toSpecialization c) ≤ v.ring.valuation β.s ^ m := by
  obtain ⟨-, ⟨-, unramified⟩, sum_eq⟩ := mem_summable.1 mem
  exact sum_eq ▸ valuation_sum_le unramified (le_orderTop_series pole)

/-- If `c ≠ 0` and `1 / c` are summable, the value of `c` has the size `|s| ^ n`, where `X ^ n` is
the lowest power in its series. -/
theorem valuation_eq (ne : c ≠ 0) (unit : ↑c ∈ β.summable.unitsOrZero) :
    v.ring.valuation (π.toSpecialization c) = v.ring.valuation β.s ^ (β.χ c).order := by
  -- Bound the values of `c` and of its inverse, whose series has the opposite order.
  obtain ⟨mem, inv_mem⟩ := unit
  have start := startsWith_order (β.χ c)
  have inverse :
      v.ring.valuation (π.toSpecialization c⁻¹) ≤ v.ring.valuation β.s ^ (-(β.χ c).order) :=
    valuation_le (c := c⁻¹) inv_mem (by simpa only [map_inv₀] using (start.inv (by simpa)).le)
  have value_ne : π.toSpecialization c ≠ 0 :=
    π.toSpecialization.map_ne_zero mem.1 inv_mem.1 (by simpa)
  refine (valuation_le mem start.le).antisymm ?_
  simpa [inv_le_inv₀, Valuation.pos_iff, value_ne, zpow_pos valuation_mem_Ioo.1] using inverse

/-- Let `c` be summable (its series sums to its value at `π`), with a series of order at least `m`.
If the value has the largest possible size `|s| ^ m`, then `1 / c` is summable. -/
theorem inv_mem_summable (mem : ↑c ∈ β.summable) (pole : m ≤ (β.χ c).orderTop)
    (large : v.ring.valuation β.s ^ m ≤ v.ring.valuation (π.toSpecialization c)) :
    (c : ℂ)⁻¹ ∈ β.summable := by
  -- The expansion `f` at `π` starts with `a X ^ m`, for a unit `a` of the ring of coefficients.
  obtain ⟨-, ⟨finite, unramified⟩, sum_eq⟩ := mem_summable.1 mem
  set f := β.series c
  let a := f.coeff m
  have start : StartsWith f m a := ⟨le_orderTop_series pole, rfl⟩
  have one_le : 1 ≤ v.ring.valuation a :=
    one_le_valuation_coeff unramified start.le (by rwa [sum_eq])
  have ne : a ≠ 0 := fun zero ↦ by simp [zero] at one_le
  have unit : a⁻¹ ∈ v.ring.inertiaIntegers k :=
    ⟨v.ring.mem_of_valuation_le_one _ (by simp [inv_le_one_of_one_le₀ one_le]),
      (v.ring.inertiaField k).inv_mem (unramified m).2⟩
  -- Hence both series are units, and the inverse of `f` sums to the inverse value.
  have value_ne : π.toSpecialization ((β.χ c).coeff m) ≠ 0 := fun zero ↦ by simp [a, f, zero] at ne
  have inv_finite : c⁻¹ ∈ β.series.domain := by
    simpa [series] using StartsWith.zpow_mem_coeffSubring ⟨pole, rfl⟩ finite (-1)
      (π.inv_mem value_ne) fun zero ↦ by simp [zero] at value_ne
  have inv_unramified : f⁻¹ ∈ β.sum.domain := by
    simpa using! start.zpow_mem_coeffSubring unramified (-1) unit ne
  have inverse : (c : ℂ)⁻¹ ∈ π.ring :=
    π.inv_mem fun zero ↦ by simpa [zero] using (zpow_pos valuation_mem_Ioo.1 m).trans_le large
  refine (mem_summable (c := c⁻¹)).2 ⟨inverse, ?_⟩
  rw [β.series.map_inv finite inv_finite, β.sum.map_inv unramified inv_unramified, sum_eq]
  exact ⟨⟨inv_finite, inv_unramified⟩, by simp⟩

/-- The inverse of an integer that is prime to the place is summable. -/
theorem inv_natCast_mem_summable {n : ℕ} (unit : v.ring.valuation n = 1) :
    (n : ℂ)⁻¹ ∈ β.summable := by
  have value : π.toSpecialization n = n := by simpa using π.toSpecialization_algebraMap n
  simpa using β.inv_mem_summable (c := n) (m := 0) (by simp)
    (β.isPuiseuxBranch.zero_le_orderTop (by simp)) (by simp [value, unit])

/-- Each coordinate `t i` is a unit of the ring of the functions whose Puiseux series sum to their
values at the point `π` (`summable`). For its expansion at `π` (`series`) is a monomial whose
coefficient is a unit of `k` at `v`. -/
theorem coord_mem_unitsOrZero (i) : t i ∈ β.summable.unitsOrZero := by
  -- The value of `t i` has the size `|s| ^ n`.
  let c : N := ⟨t i, generator_mem_intermediateField N i⟩
  let n : ℤ := e * b i
  have size : v.ring.valuation (π.toSpecialization (t i)) = v.ring.valuation β.s ^ n := by
    simpa [n, zpow_mul, ← β.uniformizer.valuation_pow] using (β.hasOrder i).valuation_eq
  have finite : t i ∈ π.ring := π.mem_of_toSpecialization_ne_zero <|
    (Valuation.ne_zero_iff _).1 (size.trans_ne (zpow_pos β.valuation_mem_Ioo.1 n).ne')
  -- Its series is `t i X ^ n`. The expansion at `π` is `y X ^ n`, where `y` is an integer of `k`.
  have monomial : β.χ c = .single n (t i) := β.isPuiseuxBranch i
  let y := π.toSpecialization (t i) / (β.s ^ e) ^ b i
  have series_eq : β.series c = .single n y := by
    simp [series, monomial, y, n, zpow_mul, div_eq_inv_mul]
  have integral : y ∈ v.ring := v.ring.div_mem_of_valuation_le (by simp [size, n, zpow_mul])
  have in_k : y ∈ k := div_mem (β.hasOrder i).mem (pow_mem β.uniformizer.mem _)
  -- So it is unramified, and its sum is the value of `t i`.
  have defined : β.χ c ∈ coeffSubring π.ring.toSubring :=
    monomial ▸ single_mem_coeffSubring n finite
  have unramified : β.series c ∈ β.sum.domain := series_eq ▸
    single_mem_coeffSubring n ⟨integral, (v.ring.inertiaField k).algebraMap_mem ⟨y, in_k⟩⟩
  have sum_eq : β.sum (β.series c) = π.toSpecialization (t i) := by simp [series_eq, y, n, zpow_mul]
  have mem : ↑c ∈ β.summable := mem_summable.2 ⟨finite, ⟨defined, unramified⟩, sum_eq⟩
  have start : StartsWith (β.χ c) n (t i) := monomial ▸ startsWith_single ..
  exact ⟨mem, inv_mem_summable (c := c) mem start.le size.ge⟩

/-- **A sum without cancellation.** Let `a`, `a'` and their inverses be summable. If the value of
`a + a'` is as large as that of `a'`, its inverse is summable. -/
theorem inv_add_mem_summable {a a' : ℂ} (unit : a ∈ β.summable.unitsOrZero)
    (unit' : a' ∈ β.summable.unitsOrZero)
    (le' : v.ring.valuation (π.toSpecialization a') ≤
      v.ring.valuation (π.toSpecialization (a + a'))) : (a + a')⁻¹ ∈ β.summable := by
  -- Summable numbers lie in `N`.
  obtain ⟨-, c, rfl, -⟩ := unit.1
  obtain ⟨-, c', rfl, -⟩ := unit'.1
  -- The value of the sum is as large as both terms. Let the series of `c` have the lower order.
  have le : v.ring.valuation (π.toSpecialization c) ≤
      v.ring.valuation (π.toSpecialization (c + c')) := by
    simpa [π.toSpecialization.map_add unit.1.1 unit'.1.1] using Valuation.map_sub_le _ le_rfl le'
  wlog lower : (β.χ c).order ≤ (β.χ c').order generalizing c c'
  · simp only [add_comm c.1] at le le' ⊢
    exact this c' unit' c unit le le' (le_of_not_ge lower)
  obtain rfl | ne := eq_or_ne c 0
  · simpa using unit'.2
  -- The series of the sum starts no lower than the order `m` of `c`, whose value has size
  -- `|s| ^ m`.
  have pole : (β.χ c).order ≤ (β.χ (c + c')).orderTop := by
    simpa using le_orderTop_add (startsWith_order _).le (startsWith_order _).le_orderTop
  exact inv_mem_summable (c := c + c') (add_mem unit.1 unit'.1) pole (valuation_eq ne unit ▸ le)

/-- **The constant term detects vanishing modulo `v`.** Let `c` and `1 / c` be summable, with an
integral value of `c`. Then the series has no pole, and its constant term is zero if and only if
the value vanishes modulo `v`. -/
theorem zero_le_orderTop_and_coeff_zero_eq_zero_iff (unit : ↑c ∈ β.summable.unitsOrZero)
    (integral : π.toSpecialization c ∈ v.ring) :
    0 ≤ (β.χ c).orderTop ∧
      ((β.χ c).coeff 0 = 0 ↔ v.ring.valuation (π.toSpecialization c) < 1) := by
  obtain rfl | ne := eq_or_ne c 0
  · simp
  obtain ⟨pos, lt_one⟩ := β.valuation_mem_Ioo
  have order := valuation_eq ne unit
  have nonneg : 0 ≤ (β.χ c).order := by
    rwa [← zpow_le_one_iff_right_of_lt_one₀ pos lt_one, ← order, v.ring.valuation_le_one_iff]
  have pos_iff : (β.χ c).coeff 0 = 0 ↔ 0 < (β.χ c).order :=
    ⟨fun zero ↦ nonneg.lt_of_ne fun eq ↦ by simp [eq, ne] at zero,
      HahnSeries.coeff_eq_zero_of_lt_order⟩
  rw [pos_iff, order, zpow_lt_one_iff_right_of_lt_one₀ pos lt_one]
  exact ⟨(startsWith_order _).le_orderTop, .rfl⟩

variable (β) in
/-- **A rotation of the branch is an inertia element.** Let `μ ^ e = 1`. Some member `τ` of the
inertia group over the number field `k` has this property: if putting `μ X` for `X` takes the series
of a summable function (one whose value at `π` is the sum of its series) to that of another, then
`τ` takes the value of the first to that of the second. -/
theorem exists_inertia_sum_eq (hμ : μ ^ e = 1) :
    ∃ τ : v.ring.inertia Gal(ℂ/k), ∀ c c' : N, ↑c ∈ β.summable → ↑c' ∈ β.summable →
      rescale μ (β.χ c) = β.χ c' → τ.1 (π.toSpecialization c) = π.toSpecialization c' := by
  -- Some `τ` takes `s` to `μ s`. It is an isometry `T` of `ℂ_p`, so it acts on sums term by term.
  have root : (μ : ℂ) ^ e = 1 := congrArg Units.val hμ
  obtain ⟨τ, moves⟩ :=
    exists_inertia_apply_eq β.uniformizer (r := μ * β.s) (by simp [mul_pow, root])
  have isometry : ∀ a, v.abs (τ.1 a) = v.abs a := v.isPadic_abs.apply_map_eq v.isPadic_abs
    τ.1.toRingHom fun _ ↦ (v.ring.smul_mem_iff_of_mem_inertia τ.2).2
  let T := (v.symm.trans τ.1.toRingEquiv).trans v
  have continuous : Continuous T := (AddMonoidHomClass.isometry_of_norm T
    fun a ↦ by simpa [v.abs_apply, T] using isometry (v.symm a)).continuous
  -- It fixes the values of the coefficients, and `π` commutes with the algebraic number `μ`.
  have algebraic : μ.1 ∈ algebraicClosure ℚ ℂ :=
    IsIntegral.of_pow (NeZero.pos e) (by simp [root, isIntegral_one])
  refine ⟨τ, fun c c' mem mem' rotates ↦ ?_⟩
  obtain ⟨-, ⟨finite, unramified⟩, sum_eq⟩ := mem_summable.1 mem
  obtain ⟨-, -, sum_eq'⟩ := mem_summable.1 mem'
  have term (n : ℤ) :
      T (v ((β.series c).coeff n * β.s ^ n)) = v ((β.series c').coeff n * β.s ^ n) := by
    have fixed : τ.1 ((β.series c).coeff n) = (β.series c).coeff n := (unramified n).2 τ
    have value : π.toSpecialization (μ ^ n * (β.χ c).coeff n) =
        μ ^ n * π.toSpecialization ((β.χ c).coeff n) :=
      π.isAlgHomOn.map_smul (⟨_, zpow_mem algebraic n⟩ : AlgebraicNumber) (finite n)
    have rotated : (β.series c').coeff n = μ ^ n * (β.series c).coeff n := by
      simp [← rotates, value, mul_div_assoc]
    simp [T, rotated, fixed, moves, mul_zpow, mul_left_comm, mul_assoc, -coeff_series]
  have sums := (summable_norm_term (β := β) unramified).of_norm.hasSum.map T continuous
  rw [← sum_eq, ← sum_eq']
  exact v.eq_symm_apply.2 (sums.tsum_eq.symm.trans (tsum_congr term))

variable [FiniteDimensional (adjoin ℚ (range t)) N]

/-- **Summability passes to unramified covers.** Let a group `H` of automorphisms act without
inertia on a ring `R` of functions that are finite at `π`. If the invariants are summable along the
branch `β`, then all members of `R` are summable along some branch with the same `v`, `e`, `π`, `k`
and `b`. -/
theorem exists_forall_mem_summable {H : Subgroup Gal(N/adjoin ℚ (range t))} {R : Subring N}
    [IsInvariantSubring H R] (finite : ∀ c : R, ↑c ∈ π.ring)
    (free : ∀ (P : Ideal R) [P.IsPrime], ∀ g ∈ P.inertia H, ∀ c : R, g • c = c)
    (invariants : ∀ c : R, (∀ g : H, g • c = c) → ↑c ∈ β.summable) :
    ∃ β' : PadicBranch v e π k b N, ∀ c : R, ↑c ∈ β'.summable := by
  -- By Eisenstein's theorem all series have an expansion `f` at `π`, with unramified coefficients.
  simp only [mem_summable, imp_and, forall_and] at invariants
  obtain ⟨-, ⟨defined₀, unramified₀⟩, sum_eq⟩ := invariants
  -- It is applied first at the ring of `π`, then at `v`.
  have defined (c : R) : R.subtype c ∈ β.series.domain :=
    mem_coeffSubring_of_free (χ := β.χ.comp R.subtype) defined₀ free c
  let f : R →+* ℂ⸨X⸩ := β.series.toRingHom.comp (.codRestrict _ _ defined)
  have unramified (c : R) : f c ∈ β.sum.domain :=
    mem_coeffSubring_inertiaIntegers_of_free unramified₀ free c
  -- Sums and values are two points of `R` that agree on the invariants, so differ by some `γ`.
  let value : R →+* ℂ :=
    π.toSpecialization.toRingHom.comp (((algebraMap N ℂ).comp R.subtype).codRestrict _ finite)
  obtain ⟨γ, moves : ∀ c : R, π.toSpecialization c = β.sum (f (γ • c))⟩ :=
    RingHom.exists_eq_comp_smul_of_finite (f := β.sum.toRingHom.comp (.codRestrict _ _ unramified))
      (f' := value) fun c fixed ↦ (sum_eq c fixed).symm
  exact ⟨{ β with χ := _, isPuiseuxBranch := β.isPuiseuxBranch.comp γ.1.toAlgHom }, fun c ↦
    mem_summable.2 ⟨finite c, ⟨defined (γ • c), unramified (γ • c)⟩, (moves c).symm⟩⟩

include β in
/-- **Germs along a branch.** Let the `t` be algebraically independent and `N / ℚ(t)` finite Galois,
and let `β` be a branch: a Puiseux expansion of `N` along a monomial curve (`PadicBranch`). Along
some branch with the same data the summable functions contain a ring of germs, in which the
coordinates are units: it is normal, has no unramified cover in `N`, and a sum of two units is a
unit unless their values at `π` cancel at `v`. -/
theorem exists_isRingOfGerms [IsGalois (adjoin ℚ (range t)) N]
    (independent : AlgebraicIndependent ℚ t) :
    ∃ β' : PadicBranch v e π k b N, ∃ C ≤ β'.summable, range t ⊆ C.unitsOrZero ∧
      IsRingOfGerms v.ring π.toSpecialization N C := by
  -- The integral invariants of the Galois group are polynomials, so summable. Take a minimal group
  -- `H` whose integral invariants are summable along some branch.
  let E (H : Subgroup Gal(N/adjoin ℚ (range t))) := lift (fixedField H)
  let Sums (H) := ∃ β' : PadicBranch v e π k b N,
    ∀ z ∈ E H, z ∈ integralOver ℤ (range t) → z ∈ β'.summable
  have whole : Sums ⊤ := by
    refine ⟨β, fun z mem integral ↦ ?_⟩
    have rational : z ∈ adjoin ℚ (range t) := by
      simpa [E, IsGalois.fixedField_top, mem_bot] using mem
    obtain ⟨F, rfl⟩ := independent.exists_aeval_eq_of_isIntegral integral rational
    exact eval₂_mem (by simp) (coord_mem_unitsOrZero · |>.1)
  obtain ⟨H, ⟨β', sums⟩, minimal : ∀ ⦃H'⦄, Sums H' → H' ≤ H → H ≤ H'⟩ :=
    exists_minimal_of_wellFoundedLT Sums ⟨⊤, whole⟩
  -- Invert those with a summable inverse. This gives a ring `C`, integrally closed in `E H`.
  obtain ⟨C, both, base : range t ⊆ C, unit : ∀ c ∈ C, c⁻¹ ∈ β'.summable → c ∈ C.unitsOrZero,
      normal : ∀ z ∈ E H, z ∈ integralOver ℤ (C : Set ℂ) → z ∈ C⟩ :=
    exists_subring_mem_unitsOrZero (E := (E H).toSubfield)
      (range_subset_iff.2 (generator_mem_intermediateField _)) sums
  obtain ⟨le : C ≤ β'.summable, fixed : (C : Set ℂ) ⊆ E H⟩ := le_inf_iff.1 both
  have closed {Φ : Set ℂ} (cover : IsUnramified C Φ) (inside : Φ ⊆ N) : Φ ⊆ C := by
    -- Summability passes to the invariants `R` of a group `H'` that fixes `Φ`, as the
    -- invariants of `H` lie in `C`. So `H' = H`.
    obtain ⟨H', H'_le, fixes : Φ ⊆ E H', R, _, mem_iff, free⟩ :=
      cover.exists_isInvariantSubring inside fixed
    have integral (c : R) : ↑c ∈ integralOver ℤ (C : Set ℂ) := ((mem_iff c).1 c.2).2
    have finite (c : R) : ↑c ∈ π.ring := integralOver_subset (fun _ hz ↦ (le hz).1) (integral c)
    have invariants (c : R) (invariant : ∀ g : H, g • c = c) : ↑c ∈ β'.summable :=
      have mem : (c : ℂ) ∈ E H := ⟨c, fun g ↦ congr($(invariant g)), rfl⟩
      le (normal _ mem (integral c))
    obtain ⟨β'', sums' : ∀ c : R, (c : ℂ) ∈ β''.summable⟩ :=
      β'.exists_forall_mem_summable finite free invariants
    have smaller : Sums H' := by
      refine ⟨β'', forall_mem_image.2 fun c invariant over_t ↦ ?_⟩
      have mem : c ∈ R :=
        (mem_iff c).2 ⟨invariant, integralOver_le (base.trans subset_integralOver) over_t⟩
      exact sums' ⟨c, mem⟩
    obtain rfl : H' = H := H'_le.antisymm (minimal smaller H'_le)
    exact fun z hz ↦ normal z (fixes hz) (cover.subset hz)
  -- The rules for units are those for summable inverses.
  have units {c} (hc : c ∈ C.unitsOrZero) : c ∈ β'.summable.unitsOrZero := ⟨le hc.1, le hc.2⟩
  have coords : range t ⊆ C.unitsOrZero :=
    range_subset_iff.2 fun i ↦ unit _ (base ⟨i, rfl⟩) (coord_mem_unitsOrZero i).2
  have fractions : adjoin ℚ (C : Set ℂ) ≤ (E H).restrictScalars ℚ := adjoin_le_iff.2 fixed
  exact ⟨β', C, le, coords,
    { mem_of_mem_integralOver rational := normal _ (fractions rational)
      subset_of_isUnramified := closed
      add_mem hc hc' large :=
        unit _ (add_mem hc.1 hc'.1) (inv_add_mem_summable (units hc) (units hc') large)
      natCast_mem prime := unit _ (natCast_mem ..) (inv_natCast_mem_summable prime) }⟩

end PadicBranch

end Ramification
