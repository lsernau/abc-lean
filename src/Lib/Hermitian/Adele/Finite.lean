import Lib.Hermitian.Adele.ProfiniteMatrix

/-!
# The finite adeles of `ℚ`

This file defines the topological ring `FiniteAdele` of finite adeles of `ℚ`, as the restricted
product of the fields `ℚ_l` with respect to the rings `ℤ_l`. It has a component at each prime
(`component`), the open subring `ℤ̂` of profinite integers (`ofProfinite`) and the subfield `ℚ`
(`ofRat`).

Every matrix of finite adeles has a positive integer multiple with entries in `ℤ̂`
(`exists_common_denominator`), because `ℤ̂` is compact and open. Also `ℚ ∩ ℤ̂ = ℤ`
(`exists_intCast_of_ofRat_eq_ofProfinite`). The adelic congruence subgroups of
`Lib.Hermitian.Adele.Level` and the lattices of `Lib.NumberField.Adelic.Matrix` are built on this.
-/

open Matrix Filter Topology RestrictedProduct

noncomputable section

/-- Each `ℤ_l` is open in `ℚ_l`. This makes the restricted product below a topological ring. -/
instance PadicInt.fact_isOpen_subring :
    Fact (∀ l : Nat.Primes, IsOpen (PadicInt.subring l : Set ℚ_[l])) :=
  ⟨fun l ↦ by simpa using! (isOpenEmbedding_coe (p := l)).isOpen_range⟩

/-- The finite adeles: the families of `l`-adic numbers that are integral at almost all `l`. -/
def FiniteAdele : Type := Πʳ l : Nat.Primes, [ℚ_[l], PadicInt.subring l]
deriving CommRing, TopologicalSpace, IsTopologicalRing, T2Space

namespace FiniteAdele

/-- The `l`-adic component of a finite adele, as a ring homomorphism. -/
def component (l : ℕ) [prime : Fact l.Prime] : FiniteAdele →+* ℚ_[l] :=
  evalRingHom (fun l : Nat.Primes ↦ ℚ_[l]) ⟨l, prime.out⟩

/-- Matrices of finite adeles with the same component at every prime are equal. -/
theorem ext_component {κ : Type} {A B : Matrix κ κ FiniteAdele}
    (eq : ∀ (l : ℕ) [Fact l.Prime], A.map (component l) = B.map (component l)) : A = B :=
  Matrix.ext fun i j ↦ RestrictedProduct.ext _ _ fun l ↦ congrFun₂ (eq l.1) i j

/-- The inclusion of the profinite integers `ℤ̂`, the product of the rings `ℤ_l`, in the finite
adeles. -/
def ofProfinite : ProfiniteInt →+* FiniteAdele where
  toFun := structureMap _ (fun l : Nat.Primes ↦ (PadicInt.subring l : Set ℚ_[l])) cofinite
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem isOpenEmbedding_ofProfinite : IsOpenEmbedding ofProfinite :=
  isOpenEmbedding_structureMap PadicInt.fact_isOpen_subring.out

@[fun_prop]
theorem continuous_ofProfinite : Continuous ofProfinite := isOpenEmbedding_ofProfinite.continuous

theorem ofProfinite_injective : Function.Injective ofProfinite :=
  isOpenEmbedding_ofProfinite.injective

instance : Nontrivial FiniteAdele := ofProfinite_injective.nontrivial

/-- A rational number is integral at all but finitely many primes. -/
theorem _root_.Padic.eventually_norm_rat_le_one (q : ℚ) :
    ∀ᶠ l : Nat.Primes in cofinite, ‖(q : ℚ_[l])‖ ≤ 1 := by
  -- It is integral at the primes that do not divide its denominator.
  filter_upwards [Nat.Primes.coe_nat_injective.tendsto_cofinite.eventually
    q.den.primeFactors.eventually_cofinite_notMem] with l notMem
  exact Padic.norm_rat_le_one fun dvd ↦ notMem (l.2.mem_primeFactors dvd q.den_ne_zero)

instance : Algebra ℚ FiniteAdele := RingHom.toAlgebra
  { toFun q := ⟨fun _ ↦ q, Padic.eventually_norm_rat_le_one q⟩
    map_one' := RestrictedProduct.ext _ _ fun _ ↦ Rat.cast_one
    map_mul' q r := RestrictedProduct.ext _ _ fun _ ↦ Rat.cast_mul q r
    map_zero' := RestrictedProduct.ext _ _ fun _ ↦ Rat.cast_zero
    map_add' q r := RestrictedProduct.ext _ _ fun _ ↦ Rat.cast_add q r }

/-- The diagonal inclusion of the rational numbers in the finite adeles. -/
abbrev ofRat : ℚ →+* FiniteAdele := algebraMap ℚ FiniteAdele

@[simp]
theorem component_ofRat (l : ℕ) [Fact l.Prime] (q : ℚ) : component l (ofRat q) = q := rfl

/-- A matrix of finite adeles has a positive integer multiple with entries in `ℤ̂`. -/
theorem exists_common_denominator {κ κ' : Type*} [Finite κ] [Finite κ']
    (a : Matrix κ κ' FiniteAdele) :
    ∃ d : ℕ, 0 < d ∧ ∃ z : Matrix κ κ' ProfiniteInt, d • a = z.map ofProfinite := by
  -- The product `x a` is integral for all `x ∈ ℤ̂` near `0`. As `ℤ̂` is compact, the multiples of
  -- `1` return to each neighbourhood of `0`.
  have small : Tendsto (ofProfinite · • a) (𝓝 0) (𝓝 0) :=
    (continuous_ofProfinite.smul continuous_const).tendsto' 0 0 (by simp)
  have integral : ∀ᶠ x in 𝓝 0, ∃ z : Matrix κ κ' _, z.map ofProfinite = ofProfinite x • a :=
    small.eventually_mem (isOpenEmbedding_ofProfinite.matrix_map.isOpen_range.mem_nhds ⟨0, by simp⟩)
  obtain ⟨d, pos, z, eq⟩ := ((eventually_gt_atTop 0).and_frequently
    ((mapClusterPt_zero_atTop_nsmul 1).frequently integral)).exists
  exact ⟨d, pos, z, by simp [eq, Nat.cast_smul_eq_nsmul]⟩

/-- If a rational number and a profinite integer are equal as finite adeles, then both are the same
integer: `ℚ ∩ ℤ̂ = ℤ`. -/
theorem exists_intCast_of_ofRat_eq_ofProfinite {q : ℚ} {z : ProfiniteInt}
    (eq : ofRat q = ofProfinite z) : ∃ m : ℤ, q = m ∧ z = m := by
  -- The rational number is integral at every prime.
  obtain ⟨m, rfl⟩ := Rat.exists_intCast_eq_iff_forall_norm_le_one.2 fun l _ ↦
    congr(‖component l $eq‖).trans_le (PadicInt.norm_le_one _)
  exact ⟨m, rfl, ofProfinite_injective (by simp [← eq])⟩

end FiniteAdele
