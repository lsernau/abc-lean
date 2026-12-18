import Lib.NumberField.Galois.Inertia
import Lib.ClassField.RayClass

/-!
# Hilbert's theorem 94

This file proves a normed form of Hilbert's theorem 94, in prime degree. Classically, some
nontrivial ideal class becomes principal in an unramified cyclic extension; only the norm of this
relation is proved here. Let `L / K` be a Galois extension of number fields of prime degree `l`,
unramified at all primes and all infinite places, and `S` a set of primes of `K` that split in `L`.
A *divisor* is a fractional ideal, written additively; an `S`-unit of `L` is a unit at all primes
not above `S`. Up to the primes of `S`, some divisor `a` of `K` is not principal while `l a` is the
norm of a principal divisor of `L` (`NumberField.Divisor.hilbert_ninety_four`).

Reduce to finite `S`, and let `σ` generate the Galois group. The `S`-units of `K` and `L` have ranks
`s - 1` and `l s - 1`, where `s` counts `S` and the infinite places of `K`. Counting modulo `l`-th
powers gives an `S`-unit of norm one that is not `σ u / u` for an `S`-unit `u`. By Hilbert's theorem
90 it is `y / σ y` with `y ∈ L`, and outside `S` the divisor of `y` comes from the required `a`.
`Lib.ClassField.UnramifiedReciprocity` uses this in place of the first inequality.

Reference: Hilbert, Die Theorie der algebraischen Zahlkörper (Zahlbericht), 1897, Satz 92, Satz 94;
Aylward, Hilbert's Theorem 94 and the capitulation kernel, talk notes, 2026, §§2.1-2.4.
-/

open AddSubgroup IsDedekindDomain Module Representation
open scoped Pointwise

/-! ### Automorphisms of prime order -/

namespace Module.End

variable {U F : Type*} [AddCommGroup U] [AddCommGroup F]

/-- The index of the image of `δ ^ k` divides the `k`-th power of the index of the image of `δ`. -/
theorem index_range_pow_dvd (δ : End ℤ U) (k : ℕ) :
    (δ ^ k).range.toAddSubgroup.index ∣ δ.range.toAddSubgroup.index ^ k := by
  induction k with
  | zero => simp [End.one_eq_id]
  | succ k ih =>
    rw [pow_succ', End.mul_eq_comp, LinearMap.range_comp, Submodule.map_toAddSubgroup, index_map]
    exact mul_dvd_mul ((index_dvd_of_le le_sup_left).trans ih) dvd_rfl

/-- The restriction of an endomorphism `δ` to its image. -/
abbrev restrictRange (δ : End ℤ U) : End ℤ δ.range := δ.restrict fun x _ => δ.mem_range_self x

variable {l : ℕ} (prime : l.Prime)
include prime

/-- Let `(δ + 1) ^ l = 1` for a prime `l`, and put `B = δ U`. The order of `B / l B` divides that of
`B / δ B` to the power `l - 1`. -/
theorem index_range_nsmul_dvd_pow {δ : End ℤ U} (order : (δ + 1) ^ l = 1) :
    (nsmulAddMonoidHom (α := δ.range) l).range.index ∣
      δ.restrictRange.range.toAddSubgroup.index ^ (l - 1) := by
  -- By the binomial theorem `δ ^ l` is a multiple of `l δ`. So `δ ^ (l - 1) B` lies in `l B`.
  obtain ⟨r, binomial : (δ + 1) ^ l = δ ^ l + 1 ^ l + l * δ * 1 * r⟩ :=
    (Commute.one_right δ).exists_add_pow_prime_eq prime
  have power : δ ^ (l - 1) * δ = l • (δ * -r) := by
    rw [order, one_pow, mul_one, mul_assoc, ← nsmul_eq_mul] at binomial
    rw [pow_sub_one_mul prime.ne_zero, mul_neg]
    linear_combination (norm := module) -binomial
  have le : (δ.restrictRange ^ (l - 1)).range.toAddSubgroup ≤ (nsmulAddMonoidHom l).range := by
    rw [End.pow_restrict]
    rintro _ ⟨⟨_, u, rfl⟩, rfl⟩
    have multiple : l • δ (-r u) = (δ ^ (l - 1)) (δ u) := congr($power.symm u)
    exact ⟨⟨δ (-r u), δ.mem_range_self _⟩, Subtype.ext multiple⟩
  exact (index_dvd_of_le le).trans (index_range_pow_dvd ..)

/-- A bound for the rank of a group in which Hilbert's theorem 90 holds, made for the unit groups
`F ⊆ U` of an extension of prime degree `l`. Let `F` and `U` be finitely generated abelian groups,
and let `σ` act on `U` with `σ ^ l = 1`. Let `i` embed `F` in the invariants, let the norm
`N : U → F` be multiplication by `l` on `F`, and let the `l`-torsion of `F` have at most `l`
elements. If the kernel of `N` lies in the image of `σ - 1`, then `rank U + 1 < l (rank F + 1)`. -/
theorem finrank_lt_of_ker_le_range [Module.Finite ℤ U] [Module.Finite ℤ F]
    {σ : End ℤ U} (order : σ ^ l = 1)
    {i : F →ₗ[ℤ] U} (injective : Function.Injective i) (invariant : ∀ x, σ (i x) = i x)
    {N : U →ₗ[ℤ] F} (norm : ∀ x, N (i x) = l • x) (ker_le : N.ker ≤ (σ - 1).range)
    (roots : Nat.card (nsmulAddMonoidHom (α := F) l).ker ∈ Set.Icc 1 l) :
    finrank ℤ U + 1 < l * (finrank ℤ F + 1) := by
  -- Put `δ = σ - 1` and `B = δ U`. If `N u = l x`, then `u - x` lies in `B`, so `δ u` lies in
  -- `δ B`. Hence the order of `B / δ B` divides that of `F / l F`.
  let δ := σ - 1
  let B := δ.range
  let δB := δ.restrictRange.range.toAddSubgroup
  let lF := (nsmulAddMonoidHom (α := F) l).range
  have le : lF.comap N.toAddMonoidHom ≤ δB.comap δ.rangeRestrict := by
    rintro u ⟨x, eq : l • x = N u⟩
    have mem : u - i x ∈ B := ker_le (by simp [norm, eq])
    have same : δ (u - i x) = δ u := by simp [δ, invariant]
    exact ⟨⟨u - i x, mem⟩, Subtype.ext same⟩
  have upper := calc δB.index
    _ = (δB.comap δ.rangeRestrict).index :=
      (index_comap_of_surjective _ δ.surjective_rangeRestrict).symm
    _ ∣ (lF.comap N.toAddMonoidHom).index := index_dvd_of_le le
    _ ∣ lF.index := (index_comap ..).dvd.trans (relIndex_dvd_index_of_normal ..)
  -- The `l`-torsion subgroup `T` of `F` lies in `B`.
  set T := (nsmulAddMonoidHom (α := F) l).ker
  let j : T →+ B :=
    (i.toAddMonoidHom.comp T.subtype).codRestrict B fun x => ker_le ((norm x).trans x.2)
  have killed (x : T) : l • j x = 0 := by
    rw [← map_nsmul, show l • x = 0 from Subtype.ext x.2, map_zero]
  have torsion : Nat.card T ∣ Nat.card (nsmulAddMonoidHom (α := B) l).ker :=
    card_dvd_of_injective (j.codRestrict _ killed) fun x y eq =>
      Subtype.ext (injective congr(($eq : U)))
  -- Compare the orders of `B / l B` and `F / l F`, where `l = m + 2`.
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' prime.two_le
  have dvd := calc (m + 2) ^ finrank ℤ B * Nat.card T
    _ ∣ (nsmulAddMonoidHom (α := B) (m + 2)).range.index := by
      grw [index_range_nsmul_eq_mul _ prime.ne_zero, torsion]
    _ ∣ lF.index ^ (m + 1) :=
      (index_range_nsmul_dvd_pow prime (by rwa [sub_add_cancel])).trans
        (pow_dvd_pow_of_dvd upper _)
    _ = (m + 2) ^ (finrank ℤ F * (m + 1)) * Nat.card T ^ m * Nat.card T := by
      rw [index_range_nsmul_eq_mul _ prime.ne_zero]
      ring
  -- Cancel one factor `|T|`, and bound the others by `l`.
  have rank_B : finrank ℤ B ≤ finrank ℤ F * (m + 1) + m := by
    grw [← Nat.pow_le_pow_iff_right prime.one_lt, pow_add,
      Nat.le_of_dvd (by positivity [roots.1]) (Nat.dvd_of_mul_dvd_mul_right roots.1 dvd), roots.2]
  have rank_U : finrank ℤ U ≤ finrank ℤ F + finrank ℤ B := by
    grw [← N.finrank_range_add_finrank_ker, N.range.finrank_le, Submodule.finrank_mono ker_le]
  linarith [rank_B, rank_U]

end Module.End

/-! ### `S`-units for a set `S` of split primes -/

namespace NumberField

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  {S : Set (HeightOneSpectrum (𝓞 K))}

namespace Divisor

/-- The Galois conjugates of an `S`-unit of `L` are `S`-units. -/
theorem smul_mem_unit [IsGalois K L] (g : Gal(L/K)) {x : Lˣ}
    (mem : x ∈ (primesLyingOver L S).unit L) : g • x ∈ (primesLyingOver L S).unit L := by
  intro w off
  obtain ⟨w, rfl⟩ := MulAction.surjective g w
  have same : (g • w).under (𝓞 K) = w.under (𝓞 K) :=
    HeightOneSpectrum.ext (Ideal.under_smul (𝓞 K) w.asIdeal g)
  exact (w.valuation_smul g x.1).trans (mem w (by simpa [same] using off))

variable (unramified : ∀ w : HeightOneSpectrum (𝓞 L), w.asIdeal.ramificationIdx (𝓞 K) = 1)
include unramified

/-- Let `σ` generate the Galois group of an extension `L / K` of degree `n` that is unramified at
all primes, and let `y / σ y` be an `S`-unit. Then there is a divisor `a` of `K` such that, outside
`S`, the divisor of `y` is the extension of `a` to `L` and its norm is `n a`. -/
theorem exists_apply_under_eq_ord [IsGalois K L] {σ : Gal(L/K)}
    (hσ : ∀ g, g ∈ Subgroup.zpowers σ) {y : Lˣ} (unit : y / σ • y ∈ (primesLyingOver L S).unit L) :
    ∃ a : Divisor K, (∀ w ∉ primesLyingOver L S, a (w.under (𝓞 K)) = w.ord (y : L)) ∧
      finrank K L • a - norm K (principal L (.ofMul y)) ∈ supportedOn S := by
  -- Outside `S` all conjugates of `y` have the same divisor.
  have conjugate (g : Gal(L/K)) : y / g • y ∈ (primesLyingOver L S).unit L := by
    obtain ⟨k, rfl⟩ := mem_powers_iff_mem_zpowers.2 (hσ g)
    induction k with
    | zero => simp
    | succ k ih => simpa [pow_succ', mul_smul, smul_div'] using mul_mem unit (smul_mem_unit σ ih)
  -- So the divisor `d` of their product, the norm, is `n` times that of `y`. Divide it by `n`.
  let d := principal K (.ofMul (y.map (Algebra.norm K)))
  have multiple (w) (off : w ∉ primesLyingOver L S) :
      d (w.under (𝓞 K)) = finrank K L * w.ord (y : L) := by
    have same (g : Gal(L/K)) : w.valuation L y = w.valuation L (g y) := by
      simpa [div_eq_one_iff_eq] using conjugate g w off
    calc d (w.under (𝓞 K)) = w.ord (∏ g : Gal(L/K), g y) := by
          simp [d, ← Algebra.norm_eq_prod_automorphisms K, w.ord_algebraMap, unramified]
      _ = finrank K L * w.ord (y : L) := by
          -- Each of the `n` factors has the valuation of `y`.
          simp [HeightOneSpectrum.ord, Valuation.ord, ← same, ← IsGalois.card_aut_eq_finrank]
  let a : Divisor K := d.mapRange (· / finrank K L) (Int.zero_ediv _)
  have becomes (w) (off : w ∉ primesLyingOver L S) : a (w.under (𝓞 K)) = w.ord (y : L) := by
    simp [a, multiple w off, finrank_pos.ne']
  rw [show norm K (principal L (.ofMul y)) = d from norm_principal L y]
  refine ⟨a, becomes, mem_supportedOn.2 ((under_surjective L).forall.2 fun w off => ?_)⟩
  simp [becomes w off, multiple w off]

variable (split : ∀ w ∈ primesLyingOver L S, w.asIdeal.inertiaDeg (𝓞 K) = 1)
include split

open Finset in
/-- If `L / K` is unramified and the primes of the finite set `S` split in `L`, then at least
`[L : K] |S|` primes of `L` lie above them. -/
theorem finrank_mul_card_le [Fintype S] [Fintype (primesLyingOver L S)] :
    finrank K L * Fintype.card S ≤ Fintype.card (primesLyingOver L S) := by
  -- Count them by the prime `v` below. In the fundamental identity all terms are one.
  classical
  rw [← Set.toFinset_card, ← Set.toFinset_card]
  refine mul_card_image_le_card_of_maps_to (f := (·.under (𝓞 K))) (by simp) _ fun v hv => ?_
  replace hv : v ∈ S := Set.mem_toFinset.1 hv
  calc finrank K L = #(v.finite_setOf_under_eq L).toFinset := by
        rw [← v.sum_ramificationIdx_mul_inertiaDeg L, card_eq_sum_ones]
        exact sum_congr rfl (by simp +contextual [unramified, split, hv])
    _ ≤ _ := card_le_card (by simp +contextual [subset_iff, hv])

variable [IsGalois K L] [IsUnramifiedAtInfinitePlaces K L] (prime : (finrank K L).Prime)
include prime

/-- Hilbert's theorem 90 fails for `S`-units. Let `L / K` be Galois of prime degree and unramified
at all primes and infinite places, `S` a finite set of split primes, and `σ` in the Galois group.
Then some `S`-unit of `L` has norm one and is not of the form `σ u / u` with an `S`-unit `u`. -/
theorem exists_norm_eq_one_forall_ne (finite : S.Finite) (σ : Gal(L/K)) :
    ∃ x ∈ (primesLyingOver L S).unit L, Algebra.norm K (x : L) = 1 ∧
      ∀ u ∈ (primesLyingOver L S).unit L, σ • u / u ≠ x := by
  -- Restrict the action, the norm `N` and the inclusion `i` to the units `U` of `L` and `F` of `K`.
  by_contra! none
  set S' := primesLyingOver L S
  let U := (S'.unit L).toAddSubgroup.toIntSubmodule
  let F := (S.unit K).toAddSubgroup.toIntSubmodule
  let ρ := (ofMulDistribMulAction Gal(L/K) Lˣ).subrepresentation U fun g _ => smul_mem_unit g
  let N := (Units.map (Algebra.norm K (S := L))).toAdditive.toIntLinearMap
  let i := (Units.map (algebraMap K L : K →* L)).toAdditive.toIntLinearMap
  have norm_mem (x) (mem : x ∈ U) : N x ∈ F := by
    -- The divisor of the norm is the norm of the divisor.
    refine comap_principal_supportedOn.le (mem_comap.2 ((norm_principal L x.toMul).subst ?_))
    exact supportedOn_le_comap_norm L (comap_principal_supportedOn.ge mem)
  have image_mem (x) (mem : x ∈ F) : i x ∈ U := fun w off =>
    w.valuation_algebraMap_eq_one_iff.2 (mem _ off)
  -- By Dirichlet's theorem the rank of `U` is too large, as `l` places lie above each place.
  have := finite.fintype
  have : Fintype S' := (finite_preimage_under L finite).fintype
  obtain ⟨_ : Module.Finite ℤ U, rank_L : finrank ℤ U + 1 = _⟩ := finite_and_finrank_unit S'
  obtain ⟨_ : Module.Finite ℤ F, rank_K : finrank ℤ F + 1 = _⟩ := finite_and_finrank_unit S
  have large : finrank K L * (finrank ℤ F + 1) ≤ finrank ℤ U + 1 := by
    grw [rank_K, rank_L, mul_add, finrank_mul_card_le unramified split,
      IsUnramifiedAtInfinitePlaces.card_infinitePlace K L, mul_comm]
  refine large.not_gt <| End.finrank_lt_of_ker_le_range prime (σ := ρ σ) ?order
    (i := i.restrict image_mem) ?injective ?invariant
      (N := N.restrict norm_mem) ?norm ?ker_le ?roots
  case order => rw [← map_pow, ← IsGalois.card_aut_eq_finrank, pow_card_eq_one', map_one]
  case injective =>
    exact fun x y eq => Subtype.ext (Units.map_injective (algebraMap K L).injective congr($eq.1))
  case invariant => exact fun x => Subtype.ext (Units.ext (σ.commutes _))
  case norm => exact fun x => Subtype.ext (Units.ext (Algebra.norm_algebraMap _))
  case roots =>
    -- There are at most `l` roots of unity of order dividing `l`.
    have := NeZero.mk prime.ne_zero
    have count : Nat.card (rootsOfUnity (finrank K L) K) ∈ Set.Icc 1 (finrank K L) :=
      ⟨Nat.card_pos, card_rootsOfUnity K _⟩
    exact (card_ker_nsmul_of_comap_eq (comap_nsmul_unit S _)).symm.subst count
  case ker_le =>
    -- By assumption every unit of norm one has the form `σ u / u`.
    intro x zero
    obtain ⟨u, mem, eq⟩ := none _ x.2 congr(($zero.1.toMul : K))
    exact ⟨⟨u, mem⟩, Subtype.ext eq⟩

/-- **A normed form of Hilbert's theorem 94**, modulo a set `S` of split primes. Let `L / K` be
Galois of prime degree `l` and unramified at all primes and all infinite places. Modulo divisors
supported on `S`, some divisor `a` of `K` is not principal, while `l a` is the norm of a principal
divisor of `L`. The second clause is the norm of the classical one, that `a` becomes principal in
`L`. -/
theorem hilbert_ninety_four : ∃ a ∉ (principal K).range ⊔ supportedOn S,
    ∃ y, finrank K L • a - norm K (principal L y) ∈ supportedOn S := by
  -- A finite subset `T` has the same classes as `S`.
  set P := (principal K).range
  let cls (v) : Divisor K ⧸ P := QuotientAddGroup.mk (.single v 1)
  obtain ⟨T, subset, finite, same⟩ := (cls '' S).toFinite.exists_subset_finite_image_eq subset_rfl
  have le : supportedOn S ≤ P ⊔ supportedOn T := supportedOn_le_iff.2 fun v hv =>
    have ⟨v', mem, eq⟩ := same.ge ⟨v, hv, rfl⟩
    mem_sup.2 ⟨_, QuotientAddGroup.eq_iff_sub_mem.1 eq.symm, _, single_mem_supportedOn mem 1,
      sub_add_cancel ..⟩
  -- Take a `T`-unit of norm one as above. By Hilbert's theorem 90 it has the form
  -- `y / σ y`.
  have := Fact.mk prime
  have := isCyclic_of_prime_card (IsGalois.card_aut_eq_finrank K L)
  obtain ⟨σ, hσ⟩ := IsCyclic.exists_generator (α := Gal(L/K))
  obtain ⟨x, unit, norm_one, ne⟩ :=
    exists_norm_eq_one_forall_ne unramified (split · <| subset ·) prime finite σ
  obtain ⟨y, rfl⟩ : ∃ y, y / σ • y = x :=
    have ⟨y, eq⟩ := groupCohomology.exists_div_of_norm_eq_one hσ norm_one
    ⟨y, Units.ext (by simpa using! eq)⟩
  -- Outside `T` the divisor of `y` comes from a divisor `a` of `K`.
  obtain ⟨a, becomes, rest⟩ := exists_apply_under_eq_ord unramified hσ unit
  refine ⟨a, fun mem => ?_, _, Finsupp.supported_mono (R := ℤ) subset rest⟩
  -- If `a` is the divisor of `z ∈ K` outside `T`, then `u = z / y` is a `T`-unit with
  -- `σ u / u = y / σ y`.
  obtain ⟨_, ⟨z : Kˣ, rfl⟩, s, hs, eq : principal K (.ofMul z) + s = a⟩ :=
    mem_sup.1 (sup_le le_sup_left le mem)
  let z' := z.map (algebraMap K L : K →* L)
  have quotient : z' / y ∈ (primesLyingOver L T).unit L := fun w off => by
    have same : w.ord (z' : L) = w.ord (y : L) := by
      simp [z', w.ord_algebraMap, unramified, ← becomes w off, ← eq, mem_supportedOn.1 hs _ off]
    exact (w.ord_eq_zero_iff (Units.ne_zero _)).1 (by simp [Valuation.ord_div, same])
  have fixed : σ • z' = z' := Units.ext (σ.commutes _)
  exact ne _ quotient (by rw [smul_div', fixed, div_div_div_cancel_left])

end NumberField.Divisor
