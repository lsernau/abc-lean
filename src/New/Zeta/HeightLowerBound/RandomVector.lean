import Lib.NumberField.House.SmallResidue
import New.Zeta.FixedPrime.Main
import New.Zeta.LocalGain

/-!
# One random vector of integers for all primes

This folder proves the lower bound for heights in the Castelnuovo–Severi inequality: prime sums are
at most sums of heights of digit points (`index_inequality` in `Main`). All digit points are read on
one random vector `V` of algebraic integers, which this file constructs. It has small conjugates, so
that upper bounds for heights apply; it is uniform modulo each small number, so that the local index
inequality holds at many primes; and the sum of its digit points has an opposite of height zero.
Read this file, then `Main`.

Let `L` be a Galois number field, `v` an unramified prime of degree one over `q = v.p`
(`PadicIntPoint`), and `e τ` exponents of mean `N` for the conjugations `τ`. The entries of `V` are
indexed by a finite set `ι` of *copies*, and the sheet `(i, τ)` reads the conjugate `τ (V i)`
(`SplittingHoms.conjugates`). For an integer `M > 0` put `V = U + M W`. Here `U` is a sum of
independent vectors with coordinates uniform in `[0, m)`, for `m = M` and all `m ≤ √M`; so `V` is
uniform modulo each of these `m` (separately, not jointly), and `U` has house `O(M)`. The entries of
`W` have house `O(q ^ N)`, and the residues `τ W mod v ^ e τ` form a uniform vector `E`. Let `Z` be
the finitely many coordinates (*sites*) of the sample space that `U` depends on; it is uniform,
independent of `E`, and determines `V mod M`. `Main` takes `M = Q ^ r`.

In the filtration cone `X` (`FiltrationCone`), with its sum `∔`, a uniform variable `Z` has the
information point `𝓘(Z)` of height zero and squared norm the entropy. Let `g_τ` be a sum of `e τ`
indicators of intervals `(t, q t]`, and `ζ(V)` the point that gives the weight one to `g_τ(μ)`
digits of `τ V` at `μ` (`digitPoint`). Main result (`exists_coneSum_digitPoint_eq_zero`):
`ζ(V) ∔ o = 0` for a point `o` of height zero whose inner products are bounded below; it is stated
for the points of any profiles that add up to these weights. First `ζ(W) = 𝓘(E)`: the two
are equally long, as `∑ ∫ g_τ dμ / μ = ∑ e τ log q` is the entropy of `E` on each copy, and their
product is the squared norm (`digitPoint_eq_info_of_isPeriodSum`). Example: `L = ℚ`, one
interval, `W` uniform in `[0, q)`, `ζ(W) = 𝓘(W)`. A nonzero factor `M` does not change a digit
point, being a unit modulo the base `P → ∞` of the digits (`digitPoint_smul_right`); beside `𝓘(Z)`
neither does a summand that is a function of `Z`. So `ζ(V) ∔ 𝓘(Z) = 𝓘(E, Z)`, and `o` stands for
`𝓘(Z) - 𝓘(E, Z)` (`oppositeInfo`).

This does not make digit points low. Heights are subadditive, so a sum is cheap and its parts need
not be: `Main` cuts `ζ(V)` by scales into points `y i`, and their heights must pay for what cancels
in `∑ y i ∔ o = 0`. Nor can `𝓘(Z)` be subtracted to bound the height of `ζ(V)`: in a cone this
is shown to undo the sum only for centered points that depend on `Z` alone
(`coneAdd_smul_info_coneAdd_smul_oppositeInfo`). Compare `L²` (`LocalGain`): the indicator of the
line through `(1, a)`, `a ≠ 0`, has the height `h(1 : a)`, and its sum with the filtration of jumps
`0` on the line through `(1, 0)` and `-1` off it, of height zero, is zero.
-/

open Function Discrete CatZeroCone NumberField ModP Module Filter DigitProfile
  LatticeBox
open scoped BigOperators RealInnerProductSpace

noncomputable section

namespace FiltrationCone

variable {L : Type} [Field L] [NumberField L] {X : FiltrationCone L} {κ ι : Type} [Fintype κ]

/-- For `M ≠ 0` and any `n` there is a random point of the lattice with basis `ω` that is uniform
modulo `M` and modulo each `m` with `0 < m ≤ n`, and has coordinates at most `M + n²`. -/
theorem exists_forall_uniformMod {Λ : Type} [AddCommGroup Λ] (ω : Basis κ ℤ Λ) (M n : ℕ)
    [NeZero M] : ∃ U : SampleSpace → Λ,
      CoordLE ω U (M + n * n) ∧ UniformMod M U ∧ ∀ m ∈ Finset.Ioc 0 n, UniformMod m U := by
  induction n with
  | zero =>
    -- Take the coordinates uniform in `[0, M)`.
    obtain ⟨E, hE, fresh⟩ := (DependsOnFinite.const ()).exists_uniform_independent (κ → ZMod M)
    exact ⟨_, (coordLE_boxRep ω <| E ·), uniformMod_boxRep ω hE fresh, by simp⟩
  | succ n ih =>
    -- Add to `U` an independent point `D` with coordinates uniform in `[0, n + 1)`. Given one
    -- summand, the sum is uniform modulo the same numbers as the other.
    obtain ⟨U, short, top, low⟩ := ih
    obtain ⟨E, hE, fresh⟩ := top.dependsOnFinite.exists_uniform_independent (κ → ZMod (n + 1))
    let D := boxRep ω ∘ E
    have old {m} (h : UniformMod m U) : UniformMod m (U + D) :=
      ((h.of_independent fresh.symm).add (.comp_left .rfl _)).unconditional
    have new : UniformMod (n + 1) (U + D) := by
      rw [add_comm U]
      exact ((uniformMod_boxRep ω hE fresh).add .rfl).unconditional
    refine ⟨U + D, fun o i => ?_, old top, fun m mem => ?_⟩
    · calc |ω.repr (U o + D o) i| ≤ |ω.repr (U o) i| + |ω.repr (D o) i| := by
            simpa using abs_add_le ..
        _ ≤ (M + n * n : ℕ) + (n + 1 : ℕ) := add_le_add (short o i) (coordLE_boxRep ω (E o) i)
        _ ≤ _ := mod_cast by lia
    · obtain rfl | ne := eq_or_ne m (n + 1)
      · exact new
      · exact old (low m (by grind))

variable [Fintype ι] {v : PadicIntPoint L} {e : Gal(L/ℚ) → ℕ}

/-- **One small, equidistributed random vector for all primes.** Let `q = v.p`. Each `b j` weighs
the digits on the sheets `(i, τ)` by functions of a parameter `μ > 0` (`DigitProfile`). On each
sheet let there be `e τ` intervals `(t, q t]` such that `∑ b j` is one on as many digits as there
are intervals that contain `μ` (`IsPeriodSum`). Let `N` be the mean of `e`, `s` the sum of the
houses of the basis `ω`, `M ≠ 0` and `(s + 1)² M q ^ N ≤ B`. There are a random vector `V` over
`𝓞 L` and a point `o` of height zero in the filtration cone `X` such that:
* the conjugates of the entries of `V` have house at most `B`;
* `V` is uniform modulo `M` and modulo each `m` with `0 < m ≤ √M`;
* the point `ζ (b j) V` that filters by the digits of the conjugates of `V` with the weights `b j`
  (`digitPoint`) has the largest possible norm, of square `∑ ∫ (b j)² dμ / μ` (`HasFullNorm`);
* `∑ ζ (b j) V ∔ o = 0` for the sum `∔` of the cone;
* `⟪ζ θ V, o⟫ ≥ -∑ ∫ θ dμ / μ` for all weights `θ` of compact support;
* `⟪𝓘(V mod M), o⟫ ≥ 0`, where `𝓘(V mod M)` is the point whose squared norm is the entropy of the
  residue (`info`, `coordMod`).
-/
theorem exists_coneSum_digitPoint_eq_zero (ω : Basis Gal(L/ℚ) ℤ (𝓞 L)) {M : ℕ} (hM : M ≠ 0) {B : ℝ}
    {b : κ → ι × Gal(L/ℚ) → DigitProfile} (fills : ∀ k, IsPeriodSum v.p (e k.2) ((∑ j, b j) k))
    (hB : (∑ k, house (ω k : L) + 1) ^ 2 * (M * v.p ^ 𝔼 τ, (e τ : ℝ)) ≤ B) :
    letI C := SplittingHoms.conjugates ω ι
    ∃ (V : SampleSpace → ι → 𝓞 L) (o : X), HeightLE o 0 ∧ (∀ x, C (V x) ∈ houseBall B) ∧
      UniformMod M V ∧ (∀ m ∈ Finset.Ioc 0 M.sqrt, UniformMod m V) ∧
      (∀ j, HasFullNorm X (b j) (C ∘ V)) ∧
      coneSum .univ (fun j => X.digitPoint (b j) (C ∘ V)) ∔ o = 0 ∧
      (∀ θ, IsCompactlySupported θ → -profileMass θ ≤ ⟪X.digitPoint θ (C ∘ V), o⟫) ∧
      0 ≤ ⟪info X (coordMod C.basis M ∘ V), o⟫ := by
  -- Put `V = U + M W`, and let `Z` be the symbols at the finite set `I` of sites that `U` reads.
  -- First take a small `U` that is uniform modulo the given numbers.
  have : NeZero M := ⟨hM⟩
  let C := SplittingHoms.conjugates ω ι
  obtain ⟨U, short, hU, uniform⟩ := exists_forall_uniformMod C.basis M M.sqrt
  obtain ⟨I, reads⟩ := hU.dependsOnFinite
  -- Take uniform residues `E`, independent of `Z`, and lift them to small integers `W`.
  choose lift residue lift_le using exists_toZModPow_smul_eq ω v e
  let Z := pattern I
  obtain ⟨E, joint : Uniform (pair E Z)⟩ :=
    (uniform_pattern I).exists_uniform_pair (∀ k : ι × Gal(L/ℚ), ZMod (v.p ^ e k.2))
  have hE : Uniform E := joint.fst
  let W (o i) := lift fun τ => E o (i, τ)
  let V := U + M • W
  have factors : W.FactorsThrough E := fun _ _ eq => by simp only [W, eq]
  have residues : Uniform fun o (k : ι × Gal(L/ℚ)) => v.toZModPow (e k.2) (k.2 • W o k.1) := by
    simpa only [W, residue]
  have fresh : Independent W Z := joint.independent.mono factors .rfl
  -- The sum `V` is small.
  set t := (v.p : ℝ) ^ 𝔼 τ, (e τ : ℝ)
  set s := ∑ k, house (ω k : L)
  have one_le : 1 ≤ t := Real.one_le_rpow (mod_cast v.prime_p.one_le) (by positivity)
  have nonneg : 0 ≤ s := Finset.sum_nonneg fun _ _ => house_nonneg _
  have U_le (i o) : house (U o i : L) ≤ s * (M + M) := house_le_of_abs_repr_le fun k =>
    mod_cast short.mono (Nat.add_le_add_left M.sqrt_le M) o (i, k)
  have W_le (i o) : house (W o i : L) ≤ s ^ 2 * t := lift_le _
  have size (i o) : house (V o i : L) ≤ B :=
    calc _ ≤ house (U o i : L) + M * house (W o i : L) := by
          grw [← house_nat_mul, ← house_add_le]
          simp [V]
      _ ≤ s * (M + M) + M * (s ^ 2 * t) := by grw [U_le, W_le]
      _ ≤ (s + 1) ^ 2 * (M * t) := by
          linear_combination (2 * s + 1) * M * one_le + M.cast_nonneg (α := ℝ)
      _ ≤ B := hB
  -- Given `W`, the sum is uniform like `U`; so it is uniform.
  have given {m} (h : UniformMod m U) : UniformMod m V := by
    have U_given : UniformMod m U W := h.of_independent (fresh.mono .rfl reads).symm
    exact (U_given.add (.comp_left .rfl (M • ·))).unconditional
  -- The point of `W` is that of its residues, as their entropy is the mass of `a`.
  set a := ∑ j, b j
  let ζ (V) := X.digitPoint a (C ∘ V)
  have hW : HasFullNorm X a (C ∘ W) :=
    (hasFullNorm_and_reduce_eq_of_isPeriodSum X v fills (fresh.left.comp C) residues).1
  have full : ζ W = info X E :=
    hW.digitPoint_eq_info_of_isPeriodSum fills hE (factors.comp_left _)
  -- Beside `𝓘(Z)` the summand `U` and the factor `M` do not change the point. So the point of `V`
  -- has full norm too.
  have absorbs : ζ V ∔ info X Z = ζ W ∔ info X Z :=
    SplittingHoms.digitPoint_add_smul_coneAdd_info hW fresh reads hM fun k => (fills k).le_one
  have long : ‖ζ V‖ = ‖ζ W‖ := by rw [← dist_coneAdd_self, absorbs, dist_coneAdd_self]
  have isLocal : DependsOnFinite V := (given hU).dependsOnFinite
  have hV : HasFullNorm X a (C ∘ V) := hW.of_norm_eq (isLocal.comp _) long
  -- Let `o` be opposite to `𝓘(E, Z) = ζ V ∔ 𝓘(Z)`. These two points split both summands, which
  -- depend only on `(E, Z)`. So `𝓘(Z) ∔ o` is opposite to `ζ V`.
  let o := oppositeInfo X (pair E Z)
  have sum : ζ V ∔ info X Z = info X (pair E Z) := by
    rw [absorbs, full, info_pair joint.independent]
  have known : V.FactorsThrough (pair E Z) := fun _ _ eq => by
    simp [V, reads (congrArg Prod.snd eq), factors (congrArg Prod.fst eq)]
  have left : Splits (info X (pair E Z)) o (ζ V) :=
    joint.splits_oppositeInfo (dependsOnVar_digitPoint_comp.mono known)
  have right : Splits (info X (pair E Z)) o (info X Z) :=
    joint.splits_oppositeInfo (dependsOnVar_info.pair_right E)
  have opposite : IsOpposite (ζ V) (info X Z ∔ o) :=
    left.isOpposite_coneAdd joint.isOpposite_oppositeInfo right sum
  refine ⟨V, info X Z ∔ o, ?_, fun x k => ?_, given hU, fun m hm => given (uniform m hm),
    fun j => ?_, ?_, fun θ compact => ?_, ?_⟩
  · -- Both summands have height zero.
    simpa using (heightLE_info_zero Z).coneAdd (heightLE_oppositeInfo_zero _)
  · -- Conjugation keeps the house.
    exact ⟨(house_map_le k.2 _).trans (size k.1 x), trivial⟩
  · -- `V` has full norm for the sum `a`, hence for each summand.
    exact hV.of_le (Finset.single_le_sum (by simp) (Finset.mem_univ j))
  · -- The sum of the points of the `b j` is `ζ V`.
    rw [← hV.digitPoint_sum]
    exact opposite
  · exact neg_profileMass_le_inner_info_coneAdd compact isLocal joint.snd
  · -- The class of `V` modulo `M` is that of `U`, a function of `Z`.
    have class_known : (coordMod C.basis M ∘ V).FactorsThrough Z :=
      fun _ _ eq => by simp only [V, comp, Pi.add_apply, Pi.smul_apply, coordMod_add_smul, reads eq]
    exact (dependsOnVar_info.mono class_known).inner_info_coneAdd_nonneg joint.snd.dependsOnFinite

end FiltrationCone
