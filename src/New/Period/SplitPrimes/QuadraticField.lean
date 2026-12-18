import New.Period.SplitPrimes.FrobeniusDensity
import Lib.ClassField.Cyclotomic
import Lib.NumberField.Ideal.Kummer
import Lib.NumberField.Place.NormOne
import Lib.Padic.Ramification.Ax

/-!
# Small quadratic extensions in which given primes split

The step Large orbits makes Hecke maps from numbers of norm one that have a prescribed size at given
primes. Such numbers exist in a quadratic extension in which these primes split. This file extends a
totally real or CM field `L ⊆ ℂ` by a root `c = √-a` such that the primes `l` of a given integer `B`
split in `ℚ(c)`, that is, `-a` is a square in `ℚ_l` (`SplitQuadratic`). A *place* `v : PadicPlace l`
is an isomorphism `ℂ ≃ ℂ_l`, so it gives an `l`-adic absolute value on `ℂ`. The conjugation of
`L(c)` over `L`, and complex conjugation, move all places of `L(c)` over these primes
(`SplitQuadratic.not_eqOn`). So for a place `v l` over each prime, some `u = z / z̄` in `L(c)` has
the absolute value of `B` at the `v l`, up to an integer `m ≤ |disc L(c)|`
(`SplitQuadratic.exists_isUnitaryOfSize`).

The main result (`exists_splitQuadratic`) says that, for `L` of bounded degree, `a` and
`|disc L(c)|` can be taken polynomial in `|disc L|`, `log B` and the number of divisors of `B`. The
bounds are terms of two fast-growing sequences `τ.dim s ≤ τ s` (`GrowthScale`), and
`IsSmallNumberField τ s` means `[L : ℚ] ≤ τ.dim s` and `|disc L| ≤ τ s`. The squares have a small
index in the units modulo `N = 4 B |disc L|`, so `FrobeniusDensity` gives a small prime `a ∤ N` with
`-a` a square modulo `N`. As `a` is unramified in `L`, some automorphism over `L` negates `c`. The
results are used in `Translates.FewLattices.DegreeDivisibility` and `Denominator.Parabolic`.
-/

open NumberField IntermediateField Module

/-- The squares have index at most `2 d(N)` in the units modulo `N`, where `d(N)` is the number of
divisors of `N`. -/
theorem ZMod.index_square_le (N : ℕ) [NeZero N] :
    (Subgroup.square (ZMod N)ˣ).index ≤ 2 * N.divisors.card := by
  -- The index is the number of solutions of `x² = 1`. Write `x + 1` as a unit times a divisor
  -- `d x` of `N`. The divisor determines `2 x`, which leaves two choices for `x`.
  let roots : Finset (ZMod N)ˣ := {x | x ^ 2 = 1}
  choose d d_dvd u unit factor using fun x : ZMod N ↦ (x + 1).eq_unit_mul_divisor
  have zero {x y : ZMod N} (root : x ^ 2 = 1) (eq : d x = d y) : (x - 1) * (y + 1) = 0 := by
    -- Up to units, `x + 1` and `y + 1` are the same divisor.
    obtain ⟨t, ht⟩ : x + 1 ∣ y + 1 := by simp [factor, eq, unit]
    linear_combination (x - 1) * ht + t * root
  have double {x y : (ZMod N)ˣ} (hx : x ∈ roots) (hy : y ∈ roots) (eq : d x = d y) :
      2 • (x - y : ZMod N) = 0 := by
    simp only [roots, Finset.mem_filter_univ, Units.ext_iff] at hx hy
    linear_combination zero hx eq - zero hy eq.symm
  have fibre (y) (hy : y ∈ roots) : (roots.filter fun x ↦ d x.1 = d y).card ≤ 2 :=
    calc _ ≤ Finset.card {z : ZMod N | 2 • z = 0} :=
          Finset.card_le_card_of_injOn (·.1 - y) (by grind [Set.MapsTo])
            (by simp [Set.InjOn, Units.val_inj])
      _ ≤ 2 := IsAddCyclic.card_nsmul_eq_zero_le two_pos
  have range : Subgroup.square (ZMod N)ˣ = (powMonoidHom 2).range :=
    Subgroup.ext (by simp [isSquare_iff_exists_sq, eq_comm])
  calc _ = roots.card := by simp [range, Subgroup.index_range, roots, Fintype.card_subtype]
    _ ≤ 2 * (roots.image fun x ↦ d x.1).card :=
      roots.card_le_mul_card_image 2 (Finset.forall_mem_image.2 fibre)
    _ ≤ 2 * N.divisors.card := by
      gcongr
      simp [Finset.image_subset_iff, d_dvd, NeZero.ne]

/-- Let `4 ∣ N` and let `y` be a unit modulo `N`. If `-y ^ f` is a square, so is `-y`: as `-1` is no
square, `f` is odd. -/
theorem ZMod.isSquare_neg_of_isSquare_neg_pow {N f : ℕ} (four : 4 ∣ N) {y : (ZMod N)ˣ}
    (square : IsSquare (-y ^ f)) : IsSquare (-y : ZMod N) := by
  -- Write `f = 2 t` or `f = 2 t + 1`, and divide by the square of `y ^ t`.
  obtain ⟨t, rfl | rfl⟩ := f.even_or_odd' <;>
    replace square := (square.div (.sq (y ^ t))).map (Units.coeHom _)
  · have neg_one : IsSquare (-1 : ZMod N) := by simpa [pow_mul', neg_div] using square
    exact absurd (isSquare_neg_one_of_dvd four neg_one) (by decide)
  · simpa [pow_succ, pow_mul', neg_div] using square

namespace PadicPlace

variable {τ : GrowthScale} {s B N a l : ℕ} [Fact l.Prime] {v : PadicPlace l} {c : ℂ} {φ : ℂ ≃+* ℂ}
  {L : IntermediateField ℚ ℂ}

/-- **A small prime whose negative is a square modulo `N`.** Let `τ s` be a term of the increasing
sequence of bounds `τ`, and let `0 < N ≤ 2 ^ τ s` be a multiple of `4` with at most `τ s` divisors.
Then `-a` is a square modulo `N` for some prime `a ≤ τ (s + 25)` that does not divide `N`. -/
theorem exists_prime_isSquare_neg (hN : N ∈ Set.Ioc 0 (2 ^ τ s)) (four : 4 ∣ N)
    (divisors : N.divisors.card ≤ τ s) :
    ∃ a ≤ τ (s + 25), a.Prime ∧ ¬ a ∣ N ∧ IsSquare (-a : ZMod N) := by
  -- Let `χ` be the cyclotomic character modulo `N`, and `H` the preimage of the squares. Modulo
  -- `H`, a power of Frobenius at some `a` is complex conjugation `ψ`, so `-a ^ f` is a square.
  let k : IntermediateField ℚ ℂ := ⊥
  have := NeZero.mk hN.1.ne'
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot ℂ N
  let χ := hζ.autToPow k
  let H := (Subgroup.square _).comap χ
  let ψ : Gal(ℂ/k) := .ofRingEquiv (f := starRingAut) (by simp [k, mem_bot])
  -- A Frobenius power at `a` has the character `a ^ f`, and `ψ` has `-1`.
  have value {a f : ℕ} [Fact a.Prime] {v : PadicPlace a} {φ : Gal(ℂ/k)}
      (not_dvd : ¬ a ∣ N) (hφ : v.IsFrobeniusPow f φ.toRingEquiv) : (χ φ : ZMod N) = (a ^ f : ℕ) :=
    hζ.coe_autToPow_eq (hφ.apply_rootOfUnity not_dvd hζ.pow_eq_one)
  have inverse : ψ ζ = ζ ^ (N - 1) := by
    simpa [pow_sub₀ ζ (hζ.ne_zero hN.1.ne') hN.1, hζ.pow_eq_one] using!
      (Complex.inv_eq_conj (hζ.norm'_eq_one hN.1.ne')).symm
  have conj : χ ψ = -1 :=
    Units.ext ((hζ.coe_autToPow_eq inverse).trans (by simp [Nat.cast_pred hN.1]))
  -- The group `H` is open, has a small index, and contains inertia outside a small mass.
  have mem {φ} (one : (χ φ : ZMod N) = (1 : ℕ)) : φ ∈ H := ⟨1, Units.ext (by simp [one])⟩
  have : FiniteDimensional k k⟮ζ⟯ := adjoin.finiteDimensional (hζ.isIntegral hN.1).tower_top
  have le : k⟮ζ⟯.fixingSubgroup ≤ H := fun φ fixes ↦
    mem (hζ.coe_autToPow_eq (by simpa using fixes ⟨ζ, mem_adjoin_simple_self k ζ⟩))
  have isOpen : IsOpen (H : Set Gal(ℂ/k)) := Subgroup.isOpen_mono le k⟮ζ⟯.fixingSubgroup_isOpen
  have index : H.index ≤ τ (s + 5) := by
    grw [Subgroup.index_comap, Subgroup.relIndex_le_index, ZMod.index_square_le]
    small
  have N_le : N ≤ 2 ^ τ (s + 5) := by small [hN.2]
  have inertia : OutsideFewPlaces (τ (s + 5)) (·.v.ring.inertia Gal(ℂ/k) ≤ H) :=
    .mono (.trans_le (.not_dvd hN.1) (τ.log_natCast_le N_le)) fun w not_dvd ι inertial ↦
      mem (value (f := 0) not_dvd fun x hx ↦ by simpa using inertial x hx)
  -- By the density theorem the coset `ψ H` contains a power of Frobenius at a small prime off `N`.
  obtain ⟨w, le, off : w.l ∉ N.primeFactors, -, φ, f, frobenius, coset : ψ⁻¹ * φ ^ f ∈ H⟩ :=
    exists_isFrobenius_pow_mem_coset isOpen index inertia (S := ∅) (by simp [k]) (by simp) (by simp)
      ψ (Nat.card_primeFactors_le_of_le_two_pow hN.1 N_le)
  have not_dvd : ¬ w.l ∣ N := (off <| w.prime.out.mem_primeFactors · hN.1.ne')
  have square : IsSquare (-χ φ ^ f) := by simpa [H, conj] using coset
  have character : (χ φ : ZMod N) = w.l := by simpa using value not_dvd frobenius
  exact ⟨w.l, le, w.prime.out, not_dvd,
    character ▸ ZMod.isSquare_neg_of_isSquare_neg_pow four square⟩

variable (sq_eq : c ^ 2 = -a)
include sq_eq

/-- An automorphism of `ℂ` fixes or negates a square root `c` of `-a`. -/
theorem apply_eq_or_eq_neg_of_sq_eq_neg (φ : ℂ ≃+* ℂ) : φ c = c ∨ φ c = -c :=
  sq_eq_sq_iff_eq_or_eq_neg.1 (by simp [← map_pow, sq_eq])

/-- If the prime `a` does not divide the discriminant of `L`, some automorphism over `L` negates the
square root `c` of `-a`. -/
theorem exists_apply_eq_neg [Fact a.Prime] [NumberField L] (unramified : ¬ a ∣ (discr L).natAbs) :
    ∃ ς : ℂ ≃+* ℂ, (∀ z ∈ L, ς z = z) ∧ ς c = -c := by
  -- As `|c| ^ 2 = |a|` at a place over `a`, an element `ς` of inertia moves `c`. It fixes `L`.
  let v : PadicPlace a := Classical.ofNonempty
  have ramified : c ∉ v.inertiaField :=
    notMem_inertiaField_of_abs_sq (by rw [← map_pow, sq_eq, v.abs.map_neg])
  obtain ⟨ς, moves : ς.1 c ≠ c⟩ := not_forall.1 ramified
  exact ⟨ς, fun z hz ↦ v.le_inertiaField_of_not_dvd_discr unramified hz ς,
    (apply_eq_or_eq_neg_of_sq_eq_neg sq_eq ς).resolve_left moves⟩

omit sq_eq

/-- A quadratic extension `L(c)` of a totally real or CM field `L`, where `c = √-a` and all prime
divisors of `B > 0` split in the imaginary quadratic field `ℚ(c)`. An example is `L = ℚ`, `a = 7`
and `B = 22`. -/
structure SplitQuadratic (L : IntermediateField ℚ ℂ) (B : ℕ) where
  /-- All elements of the base field are CM numbers. -/
  base_le_cmNumbers : L ≤ Complex.cmNumbers
  /-- The positive integer whose negative has the root `c`. -/
  a : ℕ
  a_pos : 0 < a
  /-- The square root that generates the extension. -/
  c : ℂ
  sq_eq : c ^ 2 = -a
  /-- The number whose primes split is positive. -/
  size_pos : 0 < B
  /-- For each prime `l` of `B` the number `-a` is a square in `ℚ_l`. -/
  isSquare : ∀ (l : ℕ) [Fact l.Prime], l ∣ B → IsSquare (-a : ℚ_[l])
  /-- An automorphism of `ℂ` that induces the conjugation of `L(c)` over `L`. -/
  ς : ℂ ≃+* ℂ
  fixes : ∀ z ∈ L, ς z = z
  neg : ς c = -c

namespace SplitQuadratic

variable (X : SplitQuadratic L B) {ψ : ℂ ≃+* ℂ} {z : ℂ}

/-- The field `L(c)`. -/
noncomputable def K : IntermediateField ℚ ℂ := adjoin ℚ (insert X.c L)

theorem mem : X.c ∈ X.K := subset_adjoin _ _ (.inl rfl)

theorem le : L ≤ X.K := fun _ hz ↦ subset_adjoin _ _ (.inr hz)

/-- A field that contains `L` and `c` contains `L(c)`. -/
theorem K_le {M : IntermediateField ℚ ℂ} (base : L ≤ M) (root : X.c ∈ M) : X.K ≤ M :=
  adjoin_le_iff.2 (Set.insert_subset root base)

theorem isIntegral : IsIntegral ℤ X.c := .of_pow two_pos (X.sq_eq ▸ (isIntegral_natCast X.a).neg)

/-- All conjugates of `c` are purely imaginary. -/
theorem isTotallyImaginary : X.c.IsTotallyImaginary :=
  Complex.isTotallyImaginary_of_sq_eq (m := -X.a) (by simp [X.a_pos]) (by simp [X.sq_eq])

/-- The extension `L(c)` consists of CM numbers, as `L` does. -/
theorem le_cmNumbers : X.K ≤ Complex.cmNumbers :=
  X.K_le X.base_le_cmNumbers X.isTotallyImaginary.mem_cmNumbers

/-- Two automorphisms of `ℂ` that agree on `L` and at `c` agree on `L(c)`. -/
theorem apply_eq (on_L : ∀ z ∈ L, φ z = ψ z) (on_c : φ X.c = ψ X.c) (hz : z ∈ X.K) : φ z = ψ z := by
  induction hz using adjoin_induction <;> aesop

/-- The conjugation over `L` maps `L(c)` to itself. -/
theorem conj_mem (hz : z ∈ X.K) : X.ς z ∈ X.K := by
  have root : X.ς X.c ∈ X.K := by simp [X.neg, X.mem]
  have base (z) (hz : z ∈ L) : X.ς z ∈ X.K := by simpa [X.fixes z hz] using X.le hz
  exact X.K_le (M := X.K.comap X.ς.toRingHom.toRatAlgHom) base root hz

/-- An automorphism of `ℂ` over `L` acts on `L(c)` as the identity or as the conjugation. -/
theorem eq_or_eq_conj (trivial : ∀ z ∈ L, φ z = z) :
    (∀ z ∈ X.K, φ z = z) ∨ ∀ z ∈ X.K, φ z = X.ς z := by
  obtain fixed | negated := apply_eq_or_eq_neg_of_sq_eq_neg X.sq_eq φ
  · exact .inl fun _ ↦ X.apply_eq (ψ := 1) trivial fixed
  · exact .inr fun _ ↦ X.apply_eq (by simp +contextual [X.fixes, trivial]) (by rw [X.neg, negated])

/-- An automorphism `φ` that negates `c` moves each place of `L(c)` over a prime divisor of `B`.
That is, the absolute value `|·|` of the place `v` and the absolute value `|φ ·|` of its conjugate
`v.twist φ` do not agree on this field. -/
theorem not_eqOn (neg : φ X.c = -X.c) (dvd : l ∣ B) :
    ¬ Set.EqOn (v.twist φ).abs v.abs X.K := fun same ↦ by
  -- Otherwise `φ` keeps absolute values on `L(c)`, so it fixes `c`, which lies in `ℚ_l`.
  have mem : X.c ∈ v.ofPadic.range := by
    obtain ⟨x, root⟩ := X.isSquare l dvd
    have square : X.c ^ 2 = v.ofPadic x ^ 2 := by simp [X.sq_eq, sq x, ← map_pow, ← root]
    obtain eq | eq := sq_eq_sq_iff_eq_or_eq_neg.1 square <;> simp [eq]
  have fixed : φ X.c = X.c := v.apply_eq_of_mem_range_ofPadic (z := ⟨X.c, X.mem⟩)
    (φ := φ.toRingHom.comp (algebraMap X.K ℂ)) (fun z ↦ same z.2) mem
  have zero : X.c = 0 := by simpa [neg, neg_eq_self] using fixed
  simpa [zero, X.a_pos.ne'] using X.sq_eq

/-- The places of the real subfield of `L(c)` over the prime divisors of `B` split in `L(c)`. So an
isometry over the real subfield is not complex conjugation on `L(c)`, and fixes `L`. -/
theorem carries_base (dvd : l ∣ B) (carries : v.Carries (X.K ⊓ Complex.totallyReal) v φ) :
    v.Carries L v φ := by
  obtain fixes | conj := Complex.eq_or_eq_star X.le_cmNumbers carries.fixes
  · exact ⟨fun z hz ↦ fixes z (X.le hz), carries.abs_eq⟩
  · have neg : φ X.c = -X.c := (conj _ X.mem).trans (X.isTotallyImaginary 1)
    exact absurd (fun z _ ↦ carries.abs_eq z) (X.not_eqOn neg dvd)

/-! ### Numbers on the unit circle in `K = L(c)` -/

variable {m n : ℕ} {u : ℂˣ} {v : ∀ (l : ℕ) [Fact l.Prime], PadicPlace l} {w : PadicPlace l}

/-- The number `u ∈ K = L(c)` lies on the unit circle, and up to the positive integer `m` its
divisor is `𝔟 / 𝔟̄`. Here `𝔟` is the part of `B > 0` below the places `v l` (`localPart`), which
are split on `K` for `l ∣ B`. So `|m B| ≤ |u| ≤ |B / m|` at the places `v l`,
and `|m| ≤ |u|` at the other finite places of `K`. An example is `u = π / π̄` with `m = 1`, for a
prime `B = π π̄` that splits in an imaginary quadratic field, with `v B` above `π`. -/
structure IsUnitaryOfSize (v : ∀ (l : ℕ) [Fact l.Prime], PadicPlace l) (m : ℕ) (u : ℂˣ) : Prop where
  pos : 0 < m
  mem : u.1 ∈ X.K
  /-- The conjugates follow (`norm_map`). -/
  norm_eq : ‖u.1‖ = 1
  /-- At every finite place the quotient of `u` by `𝔟 / 𝔟̄` is a unit up to `m`. -/
  isUnitUpTo_quotient {l : ℕ} [Fact l.Prime] (w : PadicPlace l) :
    w.IsUnitUpTo m (u / (localPart X.K v B w / localPart X.K v B (w.twist starRingAut)))

/-- **Numbers of norm one.** Let the primes of `B > 0` split in `ℚ(c)`, put `K = L(c)`, and fix a
place `v l` over each prime `l`. Then there are an integer `0 < m ≤ |disc K|` and `u ∈ K`, with all
conjugates on the unit circle, such that `|m B| ≤ |u| ≤ |B / m|` at the places `v l` and `|m| ≤ |u|`
at the other finite places of `K`. -/
theorem exists_isUnitaryOfSize [NumberField X.K] :
    ∃ m ≤ (discr X.K).natAbs, ∃ u, X.IsUnitaryOfSize v m u := by
  -- Take `u = z / z̄`, where `z / 𝔟`, and so `z̄ / 𝔟̄`, is integral and divides `m`.
  obtain ⟨m, ⟨m_pos, m_le⟩, z, mem, ne, size⟩ :=
    exists_integer_of_size (K := X.K) (v := v) X.size_pos
  refine ⟨m, m_le, .mk0 (z / star z) (by simpa), {
    pos := m_pos
    mem := div_mem mem (Complex.star_mem_of_mem_cmNumbers (X.le_cmNumbers mem) mem)
    norm_eq := by simp [ne]
    isUnitUpTo_quotient w := ?_ }⟩
  rw [Units.val_mk0, div_div_div_comm]
  exact isUnitUpTo_div m_pos (size w) (by simpa using size (w.twist starRingAut))

namespace IsUnitaryOfSize

variable {X} (h : X.IsUnitaryOfSize v m u)
include h

/-- The factor `m` may be replaced by a positive multiple. -/
theorem of_dvd (dvd : m ∣ n) (pos : 0 < n) : X.IsUnitaryOfSize v n u :=
  { h with pos, isUnitUpTo_quotient w := (h.isUnitUpTo_quotient w).of_dvd dvd pos }

/-- All conjugates of `u` lie on the unit circle, as `u` is a CM number. -/
theorem norm_map (φ : ℂ ≃+* ℂ) : ‖φ u‖ = 1 :=
  Complex.norm_map_eq_one (X.le_cmNumbers h.mem) h.norm_eq φ

/-- The number `u` divides `m` at every finite place of `K` except those below the `v l` with
`l ∣ B`. -/
theorem le_abs (off : l ∣ B → ¬ Set.EqOn w.abs (v l).abs X.K) : w.abs m ≤ w.abs u := by
  have le : w.abs m ≤ w.abs u * w.abs (localPart X.K v B (w.twist starRingAut)) := by
    simpa [abs_localPart_eq_one off] using (h.isUnitUpTo_quotient w).1
  grw [le, abs_natCast_le_one, mul_one]

/-- At every finite place `u` is a unit up to `m B`, as `𝔟` and `𝔟̄` divide `B`. -/
theorem isUnitUpTo : w.IsUnitUpTo (m * B) u := by
  have divides (w' : PadicPlace l) : w.abs (localPart X.K v B w') ∈ Set.Icc (w.abs B) 1 :=
    ⟨IsNonarchimedean.abs_natCast_le_of_dvd Fact.out localPart_dvd, abs_natCast_le_one⟩
  have unit := isUnitUpTo_div X.size_pos (divides w) (divides (w.twist starRingAut))
  simpa [ne_zero_of_dvd_ne_zero X.size_pos.ne' localPart_dvd] using
    (h.isUnitUpTo_quotient w).mul unit

/-- At the place `v l` the number `m u` is a multiple of `B`: `|m u| ≤ |B|`. -/
theorem abs_le : (v l).abs m * (v l).abs u ≤ (v l).abs B := by
  -- At the split place `v l` the ideal `𝔟` is `B`, and `𝔟̄` is trivial.
  have part : localPart X.K v B (v l) = B := ite_eq_left (Set.eqOn_refl ..)
  have le : (v l).abs u / (v l).abs B ≤ ((v l).abs m)⁻¹ := by
    simpa [part, abs_localPart_eq_one (X.not_eqOn (φ := starRingAut) (X.isTotallyImaginary 1))]
      using (h.isUnitUpTo_quotient (v l)).2
  simpa [div_le_iff₀, le_inv_mul_iff₀, h.pos.ne', X.size_pos.ne'] using le

/-- **Rotation.** Let `K = L(c)` with `c² = -a` and the conjugation `ς` over `L`, and let `u ∈ K`
lie on the unit circle with divisor `𝔟 / 𝔟̄` up to `m` (`IsUnitaryOfSize`). For each natural number
`j` there is a `u' ∈ K` on the unit circle with this divisor up to `m (j² + a)`, such that
`ς u' / u'` is `ς u / u` times `((j - c) / (j + c))²`. A choice of `j` moves this quotient away
from `1`. -/
theorem exists_rotation (j : ℕ) : ∃ u', X.IsUnitaryOfSize v (m * (j ^ 2 + X.a)) u' ∧
    X.ς u' / u' = X.ς u / u * ((j - X.c) / (j + X.c)) ^ 2 := by
  -- Take `u' = u (j + c) / (j - c)`. The integers `j + c` and `j - c` are complex conjugates with
  -- the product `j² + a`.
  have pos : 0 < j ^ 2 + X.a := by positivity [X.a_pos]
  have product : (j + X.c) * (j - X.c) = (j ^ 2 + X.a : ℕ) := by grind [X.sq_eq]
  obtain ⟨ne, ne'⟩ := mul_ne_zero_iff.1 (product.trans_ne (mod_cast pos.ne'))
  have conj : starRingEnd ℂ X.c = -X.c := X.isTotallyImaginary 1
  have same : ‖j - X.c‖ = ‖j + X.c‖ := by
    rw [← Complex.norm_conj]
    simp [conj]
  -- So their quotient lies on the unit circle and is a unit up to `j² + a`.
  have unit {l} [Fact l.Prime] (w : PadicPlace l) :
      w.IsUnitUpTo (j ^ 2 + X.a) ((j + X.c) / (j - X.c)) := by
    have le := w.abs_le_one_of_isIntegral ((isIntegral_natCast j).add X.isIntegral)
    have le' := w.abs_le_one_of_isIntegral ((isIntegral_natCast j).sub X.isIntegral)
    exact isUnitUpTo_div pos ⟨by grw [← product, map_mul, le', mul_one], le⟩
      ⟨by grw [← product, map_mul, le, one_mul], le'⟩
  exact ⟨u * .mk0 _ (div_ne_zero ne ne'), {
    pos := mul_pos h.pos pos
    mem := mul_mem h.mem
      (div_mem (add_mem (X.K.natCast_mem j) X.mem) (sub_mem (X.K.natCast_mem j) X.mem))
    norm_eq := by simp [h.norm_eq, same, ne]
    isUnitUpTo_quotient w := by
      simpa only [Units.val_mul, Units.val_mk0, mul_div_right_comm] using
        (h.isUnitUpTo_quotient w).mul (unit w) },
    by simp [X.neg, ← sub_eq_add_neg, field]⟩

/-- At the places `v l` the number `m u` is integral. -/
theorem abs_le_inv : (v l).abs u ≤ ((v l).abs m)⁻¹ := by
  simpa [← le_inv_mul_iff₀, h.pos.ne'] using h.abs_le.trans abs_natCast_le_one

/-- Let `u` have the divisor `𝔟 / 𝔟̄` up to `m` (`IsUnitaryOfSize`). Then `|m| ≤ |u| ≤ 1 / |m|` at
`w`, unless `l ∣ B` and `w` agrees with `v l` on the real subfield of `K`: only there can `𝔟` or
`𝔟̄` be nontrivial. -/
theorem isUnitUpTo_of_not_eqOn
    (off : l ∣ B → ¬ Set.EqOn w.abs (v l).abs ↑(X.K ⊓ Complex.totallyReal)) :
    w.IsUnitUpTo m u := by
  -- On the real subfield `w` agrees with its complex conjugate, so `𝔟` and `𝔟̄` are trivial at `w`.
  have part : w.abs (localPart X.K v B w) = 1 :=
    abs_localPart_eq_one fun dvd same ↦ off dvd (same.mono Set.inter_subset_left)
  have part_conj : w.abs (localPart X.K v B (w.twist starRingAut)) = 1 :=
    abs_localPart_eq_one fun dvd same ↦ off dvd fun z hz ↦ by
      have real : starRingAut z = z := hz.2 1
      simpa only [abs_twist, real] using same hz.1
  simpa [IsUnitUpTo, part, part_conj] using h.isUnitUpTo_quotient w

end IsUnitaryOfSize

end SplitQuadratic

/-- **A small quadratic extension in which given primes split.** Let `L` consist of CM numbers, let
`[L : ℚ] ≤ τ.dim s` and `|disc L| ≤ τ s`, and let `0 < B ≤ 2 ^ τ s` have at most `τ s` divisors.
For some `0 < a ≤ τ (s + 30)` the primes of `B` split in `ℚ(√-a)`, and `L(√-a)` is a quadratic
extension of `L` of degree at most `τ.dim (s + 60)` and discriminant at most `τ (s + 60)`. -/
theorem exists_splitQuadratic (small : L.IsSmallNumberField τ s) (cm : L ≤ Complex.cmNumbers)
    (hB : B ∈ Set.Ioc 0 (2 ^ τ s)) (divisors : B.divisors.card ≤ τ s) :
    ∃ X : SplitQuadratic L B, X.a ≤ τ (s + 30) ∧ X.K.IsSmallNumberField τ (s + 60) := by
  -- Take a prime `a` with `-a` a square unit modulo `N = 4 B |disc L|`. It is unramified in `L`.
  have := small.numberField
  let N := 4 * (discr L).natAbs * B
  have count : N.divisors.card ≤ τ (s + 5) :=
    calc N.divisors.card ≤ (4 * (discr L).natAbs).divisors.card * B.divisors.card :=
          Nat.divisors_mul .. ▸ Finset.card_mul_le
      _ ≤ _ := by
        grw [Nat.card_divisors_le_self]
        small [small.natAbs_discr_le]
  obtain ⟨a, le, prime, not_dvd, n, square : (-a : ZMod N) = n * n⟩ := exists_prime_isSquare_neg
    ⟨by positivity [hB.1, discr_ne_zero L], by small [hB.2, small.natAbs_discr_le]⟩
    (by simp [N, mul_assoc]) count
  have congruent : (N : ℤ) ∣ n.cast ^ 2 - -a :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd ..).1 (by simp [← square, sq])
  obtain ⟨c, sq_eq⟩ := IsAlgClosed.exists_pow_nat_eq (-a : ℂ) two_pos
  -- A prime `l ∣ B` differs from `a`, and `-a` is a square modulo `4 l`.
  have isSquare (l : ℕ) [Fact l.Prime] (dvd : l ∣ B) : IsSquare (-a : ℚ_[l]) := by
    have ne : ¬ l ∣ a := fun l_dvd ↦
      not_dvd ((Nat.prime_dvd_prime_iff_eq Fact.out prime).1 l_dvd ▸ dvd.mul_left _)
    exact mod_cast Padic.isSquare_intCast (by simpa [Int.natCast_dvd_natCast])
      (.trans (mod_cast mul_dvd_mul (dvd_mul_right ..) dvd) congruent)
  have := Fact.mk prime
  obtain ⟨ς, fixes, neg⟩ := exists_apply_eq_neg sq_eq (L := L)
    fun dvd ↦ not_dvd ((dvd.mul_left 4).mul_right B)
  -- The number `-a` is a unit outside `a`, so `L(c)` lies in a small field.
  have degree_le : finrank ℚ L * 2 ≤ τ.dim (s + 53) := by
    rw [mul_two]
    small [small.finrank_le]
  obtain ⟨K, L_le, mem, hK⟩ : ∃ K ≥ L, c ∈ K ∧ K.IsSmallNumberField τ (s + 60) :=
    (small.mono le_self_add).exists_mem_of_pow_eq (z := -a) (by simpa) degree_le
      ⟨prime.pos, by small⟩ fun v off ↦ by simp [v.ord_natCast_of_not_dvd off]
  exact ⟨{
    base_le_cmNumbers := cm, a_pos := prime.pos, size_pos := hB.1
    a, c, sq_eq, isSquare, ς, fixes, neg }, le, hK.of_le (SplitQuadratic.K_le _ L_le mem)⟩

/-- **Base change to an extension in which further primes split.** Let `X.K = L(c)` be a quadratic
extension in which the primes of `W` split (`SplitQuadratic`), of degree at most `τ.dim s` and
discriminant at most `τ s`. Let `0 < B ≤ 2 ^ τ s` have at most `τ s` divisors. Then there are a
quadratic extension `Y.K` of `L` in which the primes of `B` split, and a quadratic extension `Z.K`
of `Y.K` in which those of `W` split. The field `Z.K` contains `X.K`, its conjugation over `Y.K`
extends that of `X.K` over `L`, and it has degree at most `τ.dim (s + 60)` and discriminant at most
`τ (s + 60)`, the level that `exists_splitQuadratic` gives. -/
theorem SplitQuadratic.exists_baseChange {W : ℕ} (X : SplitQuadratic L W)
    (small : X.K.IsSmallNumberField τ s) (hB : B ∈ Set.Ioc 0 (2 ^ τ s))
    (divisors : B.divisors.card ≤ τ s) : ∃ (Y : SplitQuadratic L B) (Z : SplitQuadratic Y.K W),
      X.K ≤ Z.K ∧ (∀ z ∈ X.K, Z.ς z = X.ς z) ∧ Z.K.IsSmallNumberField τ (s + 60) := by
  -- Adjoin a root that splits the primes of `B`, to `X.K` and to `L`; `Z.K` will be `Y.K(c)`.
  obtain ⟨Y', -, small'⟩ := exists_splitQuadratic small X.le_cmNumbers hB divisors
  let Y : SplitQuadratic L B := { Y' with
    base_le_cmNumbers := X.base_le_cmNumbers
    fixes z hz := Y'.fixes z (X.le hz) }
  -- The map `X.ς` fixes or negates the new root. In the second case correct it by the conjugation
  -- over `X.K`.
  obtain ⟨ς, agree, root⟩ : ∃ ς : ℂ ≃+* ℂ, (∀ z ∈ X.K, ς z = X.ς z) ∧ ς Y.c = Y.c := by
    obtain fixed | negated := apply_eq_or_eq_neg_of_sq_eq_neg Y'.sq_eq X.ς
    · exact ⟨X.ς, fun _ _ ↦ rfl, fixed⟩
    · exact ⟨Y'.ς.trans X.ς, by simp +contextual [Y'.fixes], by simp [Y, Y'.neg, negated]⟩
  -- Then `ς` fixes `Y.K` and negates the root `X.c`: it is the conjugation over `Y.K`.
  have fixes (z) : z ∈ Y.K → ς z = z :=
    Y.apply_eq (ψ := 1) (fun z hz ↦ (agree z (X.le hz)).trans (X.fixes z hz)) root
  have le : Y.K ≤ Y'.K := Y.K_le (X.le.trans Y'.le) Y'.mem
  have neg : ς X.c = -X.c := (agree _ X.mem).trans X.neg
  let Z : SplitQuadratic Y.K W := { X with base_le_cmNumbers := Y.le_cmNumbers, ς, fixes, neg }
  exact ⟨Y, Z, X.K_le (Y.le.trans Z.le) Z.mem, agree, small'.of_le (Z.K_le le (Y'.le X.mem))⟩

end PadicPlace

