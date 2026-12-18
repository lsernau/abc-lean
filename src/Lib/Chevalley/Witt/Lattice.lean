import Lib.Chevalley.Building.PadicGroup
import Lib.Chevalley.Witt.Lang
import Lib.Lie.Padic.NearIdentity
import Lib.Padic.Ramification.TameField

/-!
# Split groups over the Witt vectors of a place

This file sets up Frobenius-linear maps with values in a split group. Let `v` be a `p`-adic place of
`ℂ` (an isomorphism `ℂ ≃ ℂ_p`), `W` the Witt vectors of its residue field, `K = W[1/p] ⊆ ℂ`, and `σ`
the Frobenius of `K`. Let `G` be the split group of a minuscule Chevalley lattice `H`, and `μ` its
minuscule cocharacter. A matrix `h ∈ GL_n(K)` stands for the lattice `h Wⁿ` (`Lattice`).

The file defines the action of `σ` on matrices over `K` (`frobeniusGL`) and the Hodge frames of an
element `b`: the automorphisms `h` of the Lie algebra over `K` with
`h⁻¹ b σ(h) ∈ G(W) μ(p)` (`IsHodgeFrame`). Classically, the lattices of those in `G(K)` form the
affine Deligne–Lusztig set of `b` and `μ`. Every lattice is fixed by `σ ^ m!` for all large `m`
(`eventually_lattice_eq_frobeniusGL_iterate`). This serves to lift points modulo `p` to points with
complex multiplication in `New.Period.ToralLift`.

Reference: Chen, Kisin, Viehmann, *Connected components of affine Deligne–Lusztig varieties in mixed
characteristic*, 2013, introduction.
-/

open Matrix

noncomputable section

namespace PadicPlace

variable {p : ℕ} [Fact p.Prime] (v : PadicPlace p) {n N : ℕ}

/-! ### Matrices over `K` -/

/-- The Frobenius `σ` of `K`, applied to the entries of an invertible matrix. -/
abbrev frobeniusGL : GL (Fin n) v.WittField →* GL (Fin n) v.WittField :=
  GeneralLinearGroup.map v.frobenius

variable {v} in
theorem frobeniusGL_iterate_apply (f : ℕ) (g : GL (Fin n) v.WittField) (i j : Fin n) :
    (v.frobeniusGL^[f] g).1 i j = v.frobenius^[f] (g.1 i j) :=
  Function.Semiconj.iterate_right (f := fun g : GL (Fin n) v.WittField ↦ g.1 i j) (fun _ ↦ rfl) f g

/-- An invertible matrix over `K` as a complex matrix, through the embedding of `K` in `ℂ`. -/
abbrev toComplexGL : GL (Fin n) v.WittField →* GL (Fin n) ℂ := GeneralLinearGroup.map v.ofWittField

/-- A matrix over `ℚ_p`, read over `K` and then over `ℂ`, is its image under the embedding of `ℚ_p`
in `ℂ`. -/
theorem toComplexGL_map_ofPadic (B : GL (Fin n) ℚ_[p]) :
    v.toComplexGL (B.map (WittVector.ofPadic p _)) = B.map v.ofPadic :=
  GeneralLinearGroup.ext fun _ _ ↦ v.ofWittField_ofPadic _

variable {v} in
/-- An automorphism of `ℂ` that lifts the `f`-th power of Frobenius acts on the matrices over `K` as
`σ ^ f`. -/
theorem IsFrobeniusPow.map_toComplexGL {f : ℕ} {τ : ℂ ≃+* ℂ} (hτ : v.IsFrobeniusPow f τ)
    (g : GL (Fin n) v.WittField) :
    (v.toComplexGL g).map τ.toRingHom = v.toComplexGL (v.frobeniusGL^[f] g) := by
  ext i j
  exact (hτ.map_ofWittField _).trans (congrArg _ (frobeniusGL_iterate_apply f g i j).symm)

variable {v} {g h : GL (Fin n) v.WittField}

/-! ### Denominators -/

/-- The absolute value of `a` is at most `p ^ N` if and only if `p ^ N * a` is integral at `v`. -/
theorem abs_le_pow_iff {a : ℂ} : v.abs a ≤ p ^ N ↔ p ^ N * a ∈ v.ring := by
  simp [v.mem_ring_iff, v.isPadic_abs.apply_prime, inv_mul_le_one₀, NeZero.pos]

theorem matrixNorm_le_one_iff {A : Matrix (Fin n) (Fin n) ℂ} :
    v.abs.matrixNorm A ≤ 1 ↔ A ∈ v.ring.matrix :=
  v.abs.matrixNorm_le_iff zero_le_one

/-- A matrix is bounded by `1` with its inverse if and only if it lies in `GL_n` of the valuation
ring. -/
theorem isBoundedWithInverse_one_iff {g : GL (Fin n) ℂ} :
    v.abs.IsBoundedWithInverse 1 g ↔ g ∈ v.ring.generalLinear (Fin n) := by
  simp only [v.abs.isBoundedWithInverse_iff zero_le_one, forall_and]
  rfl

/-- A group of invertible matrices over the valuation ring, read over `ℂ`, lies in `GL_n` of the
valuation ring. -/
theorem mapRat_le_generalLinear {S : Subgroup (GL (Fin n) v.ring)} :
    S.mapRat ≤ v.ring.generalLinear (Fin n) :=
  fun _ ⟨q, _, eq⟩ ↦ eq ▸ v.ring.map_subtype_mem_generalLinear q

/-- A factor in `GL_n` of the valuation ring keeps a bound for a matrix and its inverse. -/
theorem _root_.AbsoluteValue.IsBoundedWithInverse.mul_of_mem {g k : GL (Fin n) ℂ} {b}
    (hg : v.abs.IsBoundedWithInverse b g) (hk : k ∈ v.ring.generalLinear (Fin n)) :
    v.abs.IsBoundedWithInverse b (g * k) := by
  simpa using hg.mul (isBoundedWithInverse_one_iff.2 hk)

theorem matrixNorm_lt_iff {A : Matrix (Fin n) (Fin n) ℂ} {r : ℝ} (pos : 0 < r) :
    v.abs.matrixNorm A < r ↔ ∀ i j, v.abs (A i j) < r :=
  ⟨fun lt i j ↦ (v.abs.le_matrixNorm i j).trans_lt lt, fun lt ↦ lt_of_not_ge fun le ↦
    (v.abs.exists_le_of_le_supNorm pos le).elim fun a ↦ (lt a.1 a.2).not_ge⟩

/-- The ultrametric inequality for `M d u = M u + M (d - 1) u`. -/
theorem matrixNorm_mul_mul_le (M d u : Matrix (Fin n) (Fin n) ℂ) :
    v.abs.matrixNorm (M * d * u) ≤ max (v.abs.matrixNorm (M * u))
      (v.abs.matrixNorm M * v.abs.matrixNorm u * v.abs.matrixNorm (d - 1)) := by
  have expand : M * d * u = M * u + M * (d - 1) * u := by noncomm_ring
  grw [expand, v.abs.matrixNorm_add_le_max, mul_right_comm,
    v.abs.matrixNorm_mul_le_mul (v.abs.matrixNorm_mul_le (d - 1)) le_rfl]

/-- As `p` is a uniformiser of `K`, it clears the denominators of a matrix over `K` whose entries
have absolute value less than `p ^ 2`. -/
theorem prime_smul_mem_of_matrixNorm_lt (lt : v.abs.matrixNorm (v.toComplexGL g).1 < p ^ 2) :
    (p : v.WittField) • g.1 ∈ v.wittIntegers.matrix := fun i j ↦
  have pos : (0 : ℝ) < p := mod_cast NeZero.pos p
  mem_wittIntegers_of_abs_mul_lt_one <|
    calc _ = v.abs (v.ofWittField (g.1 i j)) / p ^ 2 := by simp [v.isPadic_abs.apply_prime, field]
      _ < 1 := (div_lt_one (pow_pos pos 2)).2 ((v.abs.le_matrixNorm i j).trans_lt lt)

/-! ### Frobenius -/

/-- Frobenius fixes a matrix over `K` if and only if the matrix comes from `ℚ_p`. -/
theorem frobeniusGL_eq_self_iff : v.frobeniusGL g = g ↔
    ∃ B : GL (Fin n) ℚ_[p], B.map (WittVector.ofPadic p _) = g := by
  simp only [GeneralLinearGroup.ext_iff (B := g) (v.frobeniusGL g), GeneralLinearGroup.map_apply,
    WittVector.FractionRing.frobenius_eq_self_iff]
  exact ⟨g.exists_map_eq_of_forall_mem_range _, fun ⟨_, eq⟩ i j ↦ ⟨_, congr(($eq).1 i j)⟩⟩

/-- Frobenius maps `W` into `W`. -/
theorem frobenius_mem_wittIntegers (a : v.WittField) (ha : a ∈ v.wittIntegers) :
    v.frobenius a ∈ v.wittIntegers := by
  obtain ⟨b, rfl⟩ := v.wittIntegers_eq_range.le ha
  exact v.wittIntegers_eq_range.ge ⟨_, (RingHom.rationalize_algebraMap _ b).symm⟩

variable (v n) in
/-- The *lattices* in `Kⁿ`. The matrix `g` gives the lattice spanned over `W` by its columns, and
two matrices give the same lattice if and only if they differ by an invertible matrix over `W`. -/
abbrev Lattice : Type := GL (Fin n) v.WittField ⧸ v.wittIntegers.generalLinear (Fin n)

open Filter Topology in
/-- Every lattice `h Wⁿ` in `Kⁿ` is fixed by `σ ^ m!` for all large `m`. -/
theorem eventually_lattice_eq_frobeniusGL_iterate (h : GL (Fin n) v.WittField) :
    ∀ᶠ m : ℕ in atTop, (h : v.Lattice n) = v.frobeniusGL^[m.factorial] h := by
  -- As `σ` extends to an isometry of `ℂ`, its powers `σ ^ m!` tend to the identity on `K`.
  obtain ⟨φ, hφ⟩ := v.exists_isFrobenius
  let := (v.abs.comp v.ofWittField.injective).toNormedField
  have entry (a : v.WittField) : Tendsto (fun m : ℕ ↦ v.frobenius^[m.factorial] a) atTop (𝓝 a) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa [(hφ.pow _).map_ofWittField, ← map_sub] using!
      tendsto_abs_pow_factorial_sub hφ.abs_map (v.ofWittField a)
  have limit (g : GL (Fin n) v.WittField) :
      Tendsto (fun m : ℕ ↦ (v.frobeniusGL^[m.factorial] g).1) atTop (𝓝 g.1) :=
    tendsto_pi_nhds.2 fun i ↦ tendsto_pi_nhds.2 fun j ↦ by
      simpa only [frobeniusGL_iterate_apply] using entry (g.1 i j)
  -- So `h⁻¹ (σ ^ m!)(h)` and its inverse tend to `1`, and the matrices over `W` form an open set.
  have ball : IsOpen (v.wittIntegers.toSubring : Set v.WittField) :=
    v.wittIntegers.toAddSubgroup.isOpen_of_mem_nhds <|
      mem_of_superset (Metric.closedBall_mem_nhds 0 one_pos) fun _ ↦ mem_closedBall_zero_iff.1
  have near := ball.matrix.mem_nhds (one_mem (v.wittIntegers.matrix (n := Fin n)))
  filter_upwards [((limit h).const_mul h⁻¹.1).eventually_mem (by simpa using near),
    ((limit h⁻¹).mul_const h.1).eventually_mem (by simpa using near)] with m forth back
  exact QuotientGroup.eq.2 ⟨by simpa using! forth, by simpa using! back⟩

end PadicPlace

/-! ### Hodge frames -/

namespace ChevalleyLattice

variable {n p : ℕ} [Fact p.Prime] {H : ChevalleyLattice n} {v : PadicPlace p} {μ : Fin H.rank → ℤ}

/-- The automorphism `h` is a Hodge frame for `b`: in the basis `h` the semilinear map
`b σ` has the matrix `k μ(p)` with `k` in `G(W)`, the group of the elements of `G(K)` that are
invertible matrices over `W`. The model is a basis of a Dieudonné module that is
adapted to its Hodge filtration. -/
structure _root_.MinusculeChevalleyLattice.IsHodgeFrame {d} (H : MinusculeChevalleyLattice n d)
    (v : PadicPlace p) (b h : GL (Fin n) v.WittField) : Prop where
  /-- The frame preserves the bracket. -/
  mem : h ∈ H.autGroup v.WittField
  /-- The factor `k` in `h⁻¹ b σ(h) = k μ(p)` is integral. -/
  mul_mem : H.IsInPosition v.wittIntegers (IsUnit.natCast p).unit (h⁻¹ * b * v.frobeniusGL h) H.μ

/-- If `p` exceeds `H.characteristicBound`, then all positive integers up to this bound are units in
`W`, taken as a valuation subring of `K`. -/
theorem isLargeCharacteristic_wittIntegers (lt : H.characteristicBound < p) :
    H.IsLargeCharacteristic v.wittIntegers :=
  (isLargeCharacteristic_of_lt v.Witt lt).map v.wittIntegersEquiv.toRingHom


