import Lib.CommAlg.Complete.Approximation
import Lib.Lie.Nilpotent.Neutral
import Lib.Hermitian.SymmetricSpace.HodgeBound
import Lib.Elimination.Tactic
import Lib.Chevalley.Basic

/-!
# The root system of a Chevalley lattice

This file derives the elementary theory of roots from a Chevalley lattice `H`: a split semisimple
Lie algebra over `ℤ` of dimension `n` and rank `l`, with a basis `eᵢ` of root vectors and
fundamental coweights. The weight `H.wt i` of `eᵢ`, a root or zero, is written in the simple roots.
A coweight (or cocharacter) `ν` is given by its values on the simple roots, and `H.degree ν i` is
the pairing `⟨H.wt i, ν⟩`. The ring `R` has large characteristic if the positive integers up to
`H.characteristicBound` are units.

The coroot `α^∨` is the bracket of opposite root vectors. By `𝔰𝔩₂`-theory the difference of two
roots at an acute angle is a root, so each root is built by adding simple roots or their negatives
(`exists_wt_eq_simple_add`). This bounds the structure constants by `n + 3`
(`sizeLE_dim_add_three`). The last section shows that the points `torusPoint u` lie in the maximal
torus (`torusPoint_mem`). The Weyl group (`Lib.Chevalley.RootSystem.Weyl`) and the Chevalley groups
rest on these facts.

Reference: Humphreys, Introduction to Lie Algebras and Representation Theory, 1972.
-/

open Matrix LieLattice

/-- Let the matrix `M` be block diagonal: it leads from `t` to `s` and from `tᶜ` to `sᶜ`. Then it
maps the part on `t` of a vector to the part on `s` of its image. -/
theorem Matrix.mulVec_indicator {m n R : Type*} [Fintype n] [CommRing R]
    {M : Matrix m n R} (s : Set m) {t : Set n} (block : ∀ i j, M i j ≠ 0 → (i ∈ s ↔ j ∈ t))
    (x : n → R) : M *ᵥ t.indicator x = s.indicator (M *ᵥ x) := by
  classical
  ext i
  simp only [mulVec, dotProduct, Set.indicator_apply, Finset.ite_sum_zero]
  exact Finset.sum_congr rfl (by grind)

/-- In a commutative group, a product of integer powers of `x` is the power by the sum of the
exponents. -/
theorem Finset.prod_zpow_eq_zpow_sum {A ι : Type*} [CommGroup A] (s : Finset ι) (a : ι → ℤ)
    (x : A) : ∏ i ∈ s, x ^ a i = x ^ ∑ i ∈ s, a i := by
  induction s using Finset.cons_induction <;> simp [_root_.zpow_add, *]

namespace ChevalleyLattice

variable {n : ℕ} {H : ChevalleyLattice n} {R : Type} [CommRing R]
  {i j k : Fin n} {ν μ τ : Fin H.rank → ℤ}

/-! ### Rings of large characteristic -/

/-- An algebra over a ring of large characteristic has large characteristic. -/
theorem IsLargeCharacteristic.map {S : Type} [CommRing S] (hR : H.IsLargeCharacteristic R)
    (f : R →+* S) : H.IsLargeCharacteristic S := by
  simpa [IsLargeCharacteristic] using IsUnit.map f hR

variable (H) in
/-- A `ℚ`-algebra, such as a field of characteristic zero, has large characteristic for every
Chevalley lattice. -/
theorem isLargeCharacteristic_of_charZero [Algebra ℚ R] : H.IsLargeCharacteristic R :=
  .natCast_factorial_of_algebra ℚ _

/-- In large characteristic, a nonzero integer of absolute value at most `H.characteristicBound` is
a unit. -/
theorem IsLargeCharacteristic.isUnit_intCast (hR : H.IsLargeCharacteristic R) {m : ℤ} (ne : m ≠ 0)
    (le : m.natAbs ≤ H.characteristicBound) :
    IsUnit (m : R) := by
  have dvd : m ∣ H.characteristicBound.factorial :=
    Int.dvd_natCast.2 (Nat.dvd_factorial (by omega) le)
  exact isUnit_of_dvd_unit (by simpa using Int.cast_dvd_cast (α := R) _ _ dvd) hR

/-- In large characteristic, two is a unit. -/
theorem IsLargeCharacteristic.isUnit_two (hR : H.IsLargeCharacteristic R) : IsUnit (2 : R) := by
  simpa using hR.isUnit_intCast (m := 2) (by simp) (by grind [characteristicBound])

/-- In large characteristic, the Gram matrix of the Killing form is invertible. -/
theorem IsLargeCharacteristic.isUnit_killing (hR : H.IsLargeCharacteristic R) :
    IsUnit (H.killing R) := by
  rw [isUnit_iff_isUnit_det, ← H.map_killing (Int.castRingHom R), Int.coe_castRingHom,
    ← Int.cast_det]
  exact hR.isUnit_intCast H.isKilling (by grind [characteristicBound])

/-- In large characteristic, the inverse of an isometry of the Killing form is its adjoint. -/
theorem IsLargeCharacteristic.inv_eq_adjoint (hR : H.IsLargeCharacteristic R) {S : Type}
    [CommRing S] (f : R →+* S) {g : GL (Fin n) S}
    (isometry : g.1ᵀ * H.killing S * g.1 = H.killing S) :
    g⁻¹.1 = (H.killing R)⁻¹.map f * g.1ᵀ * (H.killing R).map f := by
  refine Units.inv_eq_of_mul_eq_one_left ?_
  rw [mul_assoc _ g.1ᵀ, mul_assoc, H.map_killing, isometry, ← H.map_killing f, ← Matrix.map_mul,
    nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 hR.isUnit_killing)]
  exact f.mapMatrix.map_one

/-! ### Weight spaces and the Killing form -/

/-- A vector lies in the sum of the weight spaces for `Ψ` if and only if its coordinates at the
basis vectors with weights outside `Ψ` vanish. -/
theorem mem_weightSpace_iff {Ψ : Set (Fin H.rank → ℤ)} {x : Fin n → R} :
    x ∈ H.weightSpace R Ψ ↔ ∀ i, H.wt i ∉ Ψ → x i = 0 := Iff.rfl

/-- The sum of the weight spaces for `Ψ` is the span of the basis vectors with weight in `Ψ`. -/
theorem weightSpace_eq_spanSubset (Ψ : Set (Fin H.rank → ℤ)) :
    H.weightSpace R Ψ = Pi.spanSubset R {i | H.wt i ∈ Ψ} :=
  Submodule.ext fun _ ↦ by simp [mem_weightSpace_iff, Pi.mem_spanSubset_iff]

/-- The dimension of the sum of the weight spaces for `Ψ` is the number of basis vectors with weight
in `Ψ`. -/
theorem finrank_weightSpace (K : Type) [Field K] (Ψ : Set (Fin H.rank → ℤ)) :
    Module.finrank K (H.weightSpace K Ψ) = Nat.card {i // H.wt i ∈ Ψ} := by
  rw [weightSpace_eq_spanSubset]
  exact Pi.dim_spanSubset

/-- A multiple of a basis vector with weight in `Ψ` lies in the sum of the weight spaces for `Ψ`. -/
theorem single_mem_weightSpace {Ψ : Set (Fin H.rank → ℤ)} (hi : H.wt i ∈ Ψ) (a : R) :
    Pi.single i a ∈ H.weightSpace R Ψ :=
  mem_weightSpace_iff.2 fun j hj ↦ by simp [show j ≠ i by grind]

theorem weightSpace_mono {Φ Ψ : Set (Fin H.rank → ℤ)} (subset : Φ ⊆ Ψ) :
    H.weightSpace R Φ ≤ H.weightSpace R Ψ :=
  fun _ hx ↦ mem_weightSpace_iff.2 fun i hi ↦ mem_weightSpace_iff.1 hx i fun mem ↦ hi (subset mem)

/-- A submodule that contains the basis vectors with weights in `Ψ` contains the sum of the weight
spaces for `Ψ`. -/
theorem weightSpace_le_of_single_mem {Ψ : Set (Fin H.rank → ℤ)} {V : Submodule R (Fin n → R)}
    (single_mem : ∀ i, H.wt i ∈ Ψ → Pi.single i 1 ∈ V) : H.weightSpace R Ψ ≤ V := by
  simpa [weightSpace_eq_spanSubset, Pi.spanSubset, Submodule.span_le, Set.image_subset_iff]

/-- A vector centralises the sum of the weight spaces for `Ψ` if and only if it commutes with the
basis vectors with weights in `Ψ`. -/
theorem mem_centralizer_weightSpace_iff {Ψ : Set (Fin H.rank → ℤ)} {x : Fin n → R} :
    x ∈ (H.weightSpace R Ψ).centralizer ↔ ∀ i, H.wt i ∈ Ψ → ⁅x, Pi.single i 1⁆ = 0 :=
  Submodule.mem_centralizer_iff'.trans ⟨fun zero _ hi ↦ zero _ (single_mem_weightSpace hi 1),
    fun zero ↦ weightSpace_le_of_single_mem (V := (H.ad R x).mulVecLin.ker) zero⟩

/-- The weight space of a root is the line spanned by its root vector. -/
theorem eq_smul_single_of_mem_weightSpace {x : Fin n → R} (root : H.wt i ≠ 0)
    (hx : x ∈ H.weightSpace R {H.wt i}) : x = x i • Pi.single i 1 := by
  ext k
  rcases eq_or_ne k i with rfl | ne
  · simp
  · simp [ne, mem_weightSpace_iff.1 hx k fun eq => ne (H.eq_of_wt_eq i k eq.symm root).symm]

/-- A matrix whose entries vanish in the rows with weights outside `Ψ` and the columns with weights
in `Φ` maps the sum of the weight spaces for `Φ` into that for `Ψ`. -/
theorem mulVec_mem_weightSpace_of_apply_eq_zero {Φ Ψ : Set (Fin H.rank → ℤ)}
    {M : Matrix (Fin n) (Fin n) R}
    (eq_zero : ∀ i j, H.wt i ∉ Ψ → H.wt j ∈ Φ → M i j = 0) {x : Fin n → R}
    (hx : x ∈ H.weightSpace R Φ) : M *ᵥ x ∈ H.weightSpace R Ψ :=
  weightSpace_le_of_single_mem (V := (H.weightSpace R Ψ).comap M.mulVecLin)
    (fun j hj i hi ↦ by simpa using eq_zero i j hi hj) hx

/-- The entry `(k, j)` of `ad x` vanishes if `x` has no component at the `eᵢ` for which `eₖ` occurs
in `[eᵢ, eⱼ]`. -/
theorem ad_apply_eq_zero {x : Fin n → R} (hx : ∀ i, H.c i k j ≠ 0 → x i = 0) :
    H.ad R x k j = 0 := by
  rw [ad_apply]
  exact Finset.sum_eq_zero fun i _ ↦ by by_cases zero : H.c i k j = 0 <;> simp [*]

/-- Weights add under the bracket: if `Φ + Ψ ⊆ Ω`, the bracket of a vector with weights in `Φ` and a
vector with weights in `Ψ` has its weights in `Ω`. -/
theorem lie_mem_weightSpace {Φ Ψ Ω : Set (Fin H.rank → ℤ)} (add_mem : ∀ α ∈ Φ, ∀ β ∈ Ψ, α + β ∈ Ω)
    {x y : Fin n → R} (hx : x ∈ H.weightSpace R Φ) (hy : y ∈ H.weightSpace R Ψ) :
    ⁅x, y⁆ ∈ H.weightSpace R Ω :=
  mulVec_mem_weightSpace_of_apply_eq_zero (fun k j hk hj ↦ ad_apply_eq_zero fun i occurs ↦
    hx i fun hi ↦ hk (H.wt_eq_add i j k occurs ▸ add_mem _ hi _ hj)) hy

variable (R i j) in
/-- The bracket of two basis vectors has the sum of their weights. -/
theorem single_lie_single_mem :
    ⁅(Pi.single i 1 : _ → R), Pi.single j 1⁆ ∈ H.weightSpace R {H.wt i + H.wt j} :=
  lie_mem_weightSpace (Φ := {_}) (Ψ := {_}) (by simp) (single_mem_weightSpace rfl 1)
    (single_mem_weightSpace rfl 1)

/-- Basis vectors are orthogonal for the Killing form unless their weights are opposite. -/
theorem killing_eq_zero (ne : H.wt i + H.wt j ≠ 0) : H.killing R i j = 0 := by
  have term_eq_zero (a b : Fin n) : H.c i a b * H.c j b a = 0 := by
    by_contra! nonzero
    have wt_a : H.wt a = H.wt i + H.wt b := H.wt_eq_add i b a (left_ne_zero_of_mul nonzero)
    have wt_b : H.wt b = H.wt j + H.wt a := H.wt_eq_add j a b (right_ne_zero_of_mul nonzero)
    exact ne (by linear_combination -wt_a - wt_b)
  simp [LieLattice.killing, Matrix.trace, Matrix.mul_apply, term_eq_zero, -Int.cast_sum]

@[simp, grind =] theorem degree_oppositeRoot : H.degree ν (H.oppositeRoot i) = -H.degree ν i := by
  simp [degree]

theorem degree_neg : H.degree (-ν) i = -H.degree ν i := by simp

/-- If a weight is the sum of two weights, its degree is the sum of their degrees. -/
theorem degree_add_degree (sum : H.wt i = H.wt j + H.wt k) :
    H.degree ν i = H.degree ν j + H.degree ν k := by
  simp only [degree_eq, sum, add_dotProduct]

/-- A weight of nonzero degree for some coweight is a root. -/
theorem wt_ne_zero_of_degree_ne_zero (h : H.degree ν i ≠ 0) : H.wt i ≠ 0 :=
  fun zero ↦ h (by simp [degree, zero])

/-- The Killing form puts opposite weight spaces in duality: in large characteristic, `x` has its
weights in `Ψ` if and only if it is orthogonal to all basis vectors with weights outside `-Ψ`. -/
theorem IsLargeCharacteristic.killing_mulVec_mem_weightSpace_iff (hR : H.IsLargeCharacteristic R)
    {Ψ : Set (Fin H.rank → ℤ)} {x : Fin n → R} :
    H.killing R *ᵥ x ∈ H.weightSpace R {v | -v ∈ Ψ} ↔ x ∈ H.weightSpace R Ψ := by
  -- A vector lies in a sum of weight spaces if and only if its part at the other weights is zero.
  -- The form maps the part of `x` outside `Ψ` to the part of its image outside `-Ψ`.
  have part : H.killing R *ᵥ {j | H.wt j ∉ Ψ}.indicator x =
      {i | -H.wt i ∉ Ψ}.indicator (H.killing R *ᵥ x) :=
    mulVec_indicator _ (fun i j ne ↦ by
      simp [neg_eq_of_add_eq_zero_right (not_imp_comm.1 killing_eq_zero ne)]) x
  calc _ ↔ H.killing R *ᵥ {j | H.wt j ∉ Ψ}.indicator x = 0 := by
        simp [part, funext_iff, mem_weightSpace_iff]
    _ ↔ {j | H.wt j ∉ Ψ}.indicator x = 0 :=
        (mulVec_injective_of_isUnit hR.isUnit_killing).eq_iff' (mulVec_zero _)
    _ ↔ _ := by simp [funext_iff, mem_weightSpace_iff]

/-! ### The Cartan subalgebra -/

/-- A vector `h` of weight zero acts on the basis vector of weight `α` by the scalar
`α(h) = ∑ₐ αₐ hₐ`, where the `hₐ` are the coordinates of `h` at the fundamental coweights. -/
theorem ad_eq_diagonal {h : Fin n → R} (hh : h ∈ H.weightSpace R {0}) :
    H.ad R h = diagonal fun i => ((↑) ∘ H.wt i) ⬝ᵥ (h ∘ H.ω) := by
  -- Only the coordinates of `h` at the fundamental coweights can be nonzero.
  have vanishes (i) (hi : i ∉ Set.range H.ω) : h i = 0 := hh i ((H.wt_eq_zero_iff i).not.2 hi)
  have sum : H.ad R h = ∑ a, h (H.ω a) • (H.c (H.ω a)).map Int.cast :=
    (Fintype.sum_of_injective _ H.ω_injective _ _ (by simp +contextual [vanishes, -Set.mem_range])
      fun _ => rfl).symm
  -- Each coweight acts diagonally, by a coordinate of the weight (`c_ω`).
  ext i j
  by_cases eq : i = j <;> simp [sum, H.c_ω, Matrix.sum_apply, eq, dotProduct, mul_comm]

/-- Vectors of weight zero act diagonally. -/
theorem isDiag_ad {h : Fin n → R} (hh : h ∈ H.weightSpace R {0}) : (H.ad R h).IsDiag :=
  ad_eq_diagonal hh ▸ isDiag_diagonal _

/-- The Cartan subalgebra is abelian. -/
theorem lie_eq_zero_of_mem_cartan {h z : Fin n → R} (hh : h ∈ H.weightSpace R {0})
    (hz : z ∈ H.weightSpace R {0}) : ⁅h, z⁆ = 0 :=
  mem_centralizer_weightSpace_iff.2
    (fun j (zero : H.wt j = 0) ↦ by simp [← ad_mulVec, ad_eq_diagonal hh, zero, dotProduct]) z hz

/-- A vector of weight zero is determined by its coordinates at the fundamental coweights. -/
theorem eq_of_apply_ω_eq {h z : Fin n → R} (hh : h ∈ H.weightSpace R {0})
    (hz : z ∈ H.weightSpace R {0})
    (eq : ∀ a, h (H.ω a) = z (H.ω a)) : h = z := funext fun i ↦ by
  obtain root | ⟨a, rfl⟩ := (ne_or_eq (H.wt i) 0).imp_right (H.wt_eq_zero_iff i).1
  · exact (hh i root).trans (hz i root).symm
  · exact eq a

section Coweight

variable {K : Type} [CommRing K]

variable (H K) in
/-- The coweight `ν` as an element of the Cartan subalgebra: the vector of weight zero on which the
simple root `a` takes the value `ν a`. -/
noncomputable def coweight : (Fin H.rank → ℤ) →+ Fin n → K :=
  (Function.ExtendByZero.hom K H.ω).comp ((Int.castAddHom K).compLeft _)

@[simp]
theorem coweight_apply_ω (ν : Fin H.rank → ℤ) (a : Fin H.rank) : H.coweight K ν (H.ω a) = ν a :=
  H.ω_injective.extend_apply _ _ a

/-- In characteristic zero, distinct coweights are distinct elements of the Cartan subalgebra. -/
theorem coweight_injective [CharZero K] : Function.Injective (H.coweight K) :=
  fun _ _ eq ↦ funext fun a ↦ by simpa using congrFun eq (H.ω a)

/-- The coordinate of a coweight at a root is zero. -/
theorem coweight_apply_eq_zero {ν i} (root : H.wt i ≠ 0) : H.coweight K ν i = 0 :=
  Function.extend_apply' _ _ _ ((H.wt_eq_zero_iff i).not.1 root)

/-- A coweight lies in the Cartan subalgebra, the part of weight zero. -/
theorem coweight_mem_weightSpace_zero (ν : Fin H.rank → ℤ) : H.coweight K ν ∈ H.weightSpace K {0} :=
  fun _ ↦ coweight_apply_eq_zero

/-- A coweight `ν` acts on the basis vector of weight `α` by the scalar `⟨α, ν⟩`. -/
theorem ad_coweight (ν : Fin H.rank → ℤ) :
    H.ad K (H.coweight K ν) = diagonal fun i => (H.degree ν i : K) := by
  simp [ad_eq_diagonal (coweight_mem_weightSpace_zero ν), degree, dotProduct]

/-- The bracket with a coweight `ν` multiplies each coordinate by its degree for `ν`. -/
theorem coweight_lie_apply (ν : Fin H.rank → ℤ) (x : Fin n → K) (i : Fin n) :
    ⁅H.coweight K ν, x⁆ i = H.degree ν i * x i := by
  rw [← ad_mulVec, ad_coweight, mulVec_diagonal]

/-- The basis vector with index `H.ω a` is the fundamental coweight dual to the simple root `a`. -/
theorem single_ω (a : Fin H.rank) : Pi.single (H.ω a) 1 = H.coweight R (Pi.single a 1) :=
  eq_of_apply_ω_eq (single_mem_weightSpace (by simp) 1) (coweight_mem_weightSpace_zero _)
    (by simp [Pi.single_apply, H.ω_injective.eq_iff])

/-- The vector of a coweight commutes with change of rings. -/
theorem comp_coweight (f : R →+* K) (ν : Fin H.rank → ℤ) :
    f ∘ H.coweight R ν = H.coweight K ν := funext fun i ↦ by
  simp [coweight, Function.extend_def, apply_dite f]

/-- The image of a coweight under an invertible matrix commutes with change of rings. -/
theorem comp_mulVec_coweight (f : R →+* K) (g : GL (Fin n) R) (ν : Fin H.rank → ℤ) :
    f ∘ (g.1 *ᵥ H.coweight R ν) = (g.map f).1 *ᵥ H.coweight K ν := by
  rw [f.comp_mulVec, comp_coweight, GeneralLinearGroup.val_map_apply]

/-- The coordinates of a coweight are integers, so they lie in every subring. -/
theorem coweight_apply_mem {S : Type} [SetLike S K] [SubringClass S K] (A : S) (ν : Fin H.rank → ℤ)
    (i : Fin n) : H.coweight K ν i ∈ A :=
  comp_coweight (Int.castRingHom K) ν ▸ intCast_mem A _

/-- A bound for the values of a coweight on the simple roots bounds its coordinates. -/
theorem natAbs_coweight_le {c : ℕ} (le : ∀ a, |ν a| ≤ c) (i : Fin n) :
    (H.coweight ℤ ν i).natAbs ≤ c := by
  -- They are these values, at the basis vectors of weight zero, and `0` elsewhere.
  by_cases zero : H.wt i = 0
  · obtain ⟨a, rfl⟩ := (H.wt_eq_zero_iff i).1 zero
    zify
    simpa [coweight_apply_ω] using le a
  · simp [coweight_apply_eq_zero zero]

/-- The relation `[ν, e] = ⟨α, ν⟩ e` for a coweight `ν` and a multiple `e` of a basis vector of
weight `α`. -/
theorem coweight_lie_single (ν : Fin H.rank → ℤ) (i : Fin n) (c : K := 1) :
    ⁅H.coweight K ν, Pi.single i c⁆ = (H.degree ν i : K) • Pi.single i c := by
  simp [ad_coweight, ← Pi.single_smul, ← ad_mulVec]

/-- Over an integral domain of characteristic zero, the vectors that commute with a coweight `ν` are
those of degree zero. -/
theorem coweight_lie_eq_zero_iff [IsDomain K] [CharZero K] {x : Fin n → K} :
    ⁅H.coweight K ν, x⁆ = 0 ↔ x ∈ H.weightSpace K (AddSubgroup.perp ν) := by
  simp [funext_iff, coweight_lie_apply, mem_weightSpace_iff, AddSubgroup.mem_perp, degree,
    or_iff_not_imp_left]

end Coweight

/-! ### The Killing form on the coweights -/

variable (H) in
/-- The Killing form on the coweights: `(ν, τ) = ∑ ⟨α, ν⟩ ⟨α, τ⟩`, summed over all roots `α`. It is
positive definite and invariant under the Weyl group. -/
def form : LinearMap.BilinForm ℤ (Fin H.rank → ℤ) := (dotProductBilin ℤ ℤ).compl₁₂ H.degree H.degree

theorem form_apply : H.form ν τ = ∑ a, H.degree ν a * H.degree τ a := rfl

theorem form_comm (ν τ : Fin H.rank → ℤ) : H.form ν τ = H.form τ ν :=
  dotProduct_comm (H.degree ν) (H.degree τ)

theorem form_self_nonneg (ν : Fin H.rank → ℤ) : 0 ≤ H.form ν ν :=
  dotProduct_self_star_nonneg (H.degree ν)

/-- The Killing form on the coweights is positive definite. -/
theorem form_self_pos (ne : ν ≠ 0) : 0 < H.form ν ν :=
  dotProduct_self_star_pos_iff.2 ((map_ne_zero_iff _ H.degree_injective).2 ne)

/-- Two coweights at distance zero for the Killing form are equal. -/
theorem eq_of_form_sub_self_nonpos (le : H.form (ν - τ) (ν - τ) ≤ 0) : ν = τ :=
  by_contra fun ne ↦ le.not_gt (form_self_pos (sub_ne_zero.2 ne))

/-! ### Coroots -/

variable (R) in
/-- The bracket of the root vectors of `α` and `-α` is the coroot `α^∨`. -/
theorem single_lie_opposite (i : Fin n) :
    ⁅(Pi.single i 1 : _ → R), Pi.single (H.oppositeRoot i) 1⁆ = H.coweight R (H.coroot i) :=
  eq_of_apply_ω_eq (by simpa using H.single_lie_single_mem R i (H.oppositeRoot i))
    (coweight_mem_weightSpace_zero _) (by simp [H.c_oppositeRoot, H.ad_single, ← ad_mulVec])

/-- By convention, an index of weight zero has the coroot zero. -/
theorem coroot_eq_zero (zero : H.wt i = 0) : H.coroot i = 0 := by
  obtain ⟨a, rfl⟩ := (H.wt_eq_zero_iff i).1 zero
  ext b
  simp [← H.c_oppositeRoot, H.c_ω, diagonal_apply]

/-- A root takes the value two on its coroot. -/
theorem degree_coroot_self (root : H.wt i ≠ 0) : H.degree (H.coroot i) i = 2 :=
  H.wt_dotProduct_coroot_self i root

/-- The Cartan integers `⟨β, α^∨⟩` have absolute value at most three. -/
theorem abs_degree_coroot_le_three (i k : Fin n) : |H.degree (H.coroot i) k| ≤ 3 :=
  H.abs_wt_dotProduct_coroot_le i k

/-- The coroot of `-α` is `-α^∨`. -/
theorem coroot_oppositeRoot (i : Fin n) : H.coroot (H.oppositeRoot i) = -H.coroot i :=
  funext fun a ↦ by
  rw [← H.c_oppositeRoot, H.oppositeRoot_involutive, H.alt, H.c_oppositeRoot]
  rfl

theorem coroot_ne_zero (root : H.wt i ≠ 0) : H.coroot i ≠ 0 := fun zero ↦ by
  simpa [zero, degree] using degree_coroot_self root

/-- The coroot of a root has positive norm for the Killing form. -/
theorem form_coroot_pos (root : H.wt i ≠ 0) : 0 < H.form (H.coroot i) (H.coroot i) :=
  form_self_pos (coroot_ne_zero root)

/-- The coroot `h` of a root with root vector `e` is a neutral element for `e`, as in the
Jacobson–Morozov theorem: it lies in the image of `ad e`, and `[h, e] = 2 e`. -/
theorem isNeutral_coroot {K : Type} [Field K] (root : H.wt i ≠ 0) :
    H.IsNeutral (Pi.single i 1) (H.coweight K (H.coroot i)) :=
  ⟨⟨_, single_lie_opposite K i⟩, by
    rw [coweight_lie_single, degree_coroot_self root, Int.cast_ofNat]⟩

/-! ### Sums of roots -/

/-- If two roots satisfy `⟨β, α^∨⟩ > 0`, their difference `α - β` is a root or zero. -/
theorem exists_wt_eq_add_of_degree_coroot_pos (acute : 0 < H.degree (H.coroot i) k) :
    ∃ p, H.wt i = H.wt k + H.wt p := by
  -- The vector `f` of `-β` has negative degree for `α^∨`, so the vector of `α` does not kill it.
  have root : H.wt i ≠ 0 := fun zero ↦ by simp [coroot_eq_zero zero, degree] at acute
  let f : Fin n → ℚ := Pi.single (H.oppositeRoot k) 1
  have negative : f ∈ H.degreePart (H.coweight ℚ (H.coroot i)) (-H.degree (H.coroot i) k) := by
    simp [f, mem_degreePart, coweight_lie_single]
  have ne : ⁅Pi.single i 1, f⁆ ≠ 0 :=
    mt ((isNeutral_coroot root).eq_zero_of_neg · negative (neg_neg_of_pos acute)) (by simp [f])
  obtain ⟨p, occurs⟩ : ∃ p, H.c i p (H.oppositeRoot k) ≠ 0 := by
    simpa [f, funext_iff, H.ad_single, ← ad_mulVec] using ne
  exact ⟨p, by simp [H.wt_eq_add _ _ _ occurs]⟩

/-! ### Heights -/

/-- The coordinate `ν a` of a coweight is the value of the simple root `a` on it. -/
@[simp] theorem degree_simpleRoot (a : Fin H.rank) : H.degree ν (H.simpleRoot a) = ν a := by
  simp [degree]

/-- The height of a weight is the sum of its coefficients in the simple roots, that is, its degree
for the coweight `1`. As the coefficients have one sign, each lies between zero and the height. -/
theorem wt_mem_uIcc_degree_one (i : Fin n) (a : Fin H.rank) :
    H.wt i a ∈ Set.uIcc 0 (H.degree 1 i) := by
  rw [degree_eq, dotProduct_one]
  obtain nonneg | nonpos := H.nonneg_or_nonpos i
  · exact Set.mem_uIcc_of_le (nonneg a) (Finset.single_le_sum (fun b _ ↦ nonneg b) (by simp))
  · exact Set.mem_uIcc_of_ge (Finset.single_le_sum (N := ℤᵒᵈ) (fun b _ ↦ nonpos b) (by simp))
      (nonpos a)

/-- A root is the sum of a weight `j`, whose height is one step closer to zero, and a weight `s`
that is a simple root or its negative. -/
theorem exists_wt_eq_simple_add (root : H.wt i ≠ 0) :
    ∃ j, (H.degree 1 i).natAbs = (H.degree 1 j).natAbs + 1 ∧
      ∃ a, ∃ s ∈ ({H.simpleRoot a, H.oppositeRoot (H.simpleRoot a)} : Set _),
        H.wt i = H.wt s + H.wt j := by
  -- As `⟨α, α^∨⟩ = 2`, the coefficient of `α` at some simple `αₐ` has the sign of `⟨αₐ, α^∨⟩`.
  have two : ∑ a, H.wt i a * H.coroot i a = 2 := degree_coroot_self root
  obtain ⟨a, -, same_sign⟩ : ∃ a ∈ Finset.univ, 0 < H.wt i a * H.coroot i a :=
    Finset.exists_lt_of_sum_lt (by simp [two])
  -- The height has this sign too. So does one of `± αₐ`, which is then acute to `α`; subtract it.
  obtain ⟨s, simple, acute, closer⟩ :
      ∃ s ∈ ({H.simpleRoot a, H.oppositeRoot (H.simpleRoot a)} : Set _),
        0 < H.degree (H.coroot i) s ∧
        (H.degree 1 i).natAbs = (H.degree 1 i - H.degree 1 s).natAbs + 1 := by
    have between := Set.mem_uIcc.1 (H.wt_mem_uIcc_degree_one i a)
    obtain ⟨pos, acute⟩ | ⟨neg, obtuse⟩ := mul_pos_iff.1 same_sign
    · exact ⟨_, .inl rfl, by simpa, by simp; omega⟩
    · exact ⟨_, .inr rfl, by simpa, by simp; omega⟩
  obtain ⟨j, sum⟩ := exists_wt_eq_add_of_degree_coroot_pos acute
  exact ⟨j, by simpa [degree_add_degree sum] using closer, a, s, simple, sum⟩

/-- The height of a root, which is its degree for the coweight `1`, has absolute value less than the
dimension `n`. -/
theorem abs_degree_one_lt_dim (i : Fin n) : |H.degree 1 i| < n := by
  -- The absolute heights have no gaps: every number below one of them is another.
  have heights : Finset.Iic (H.degree 1 i).natAbs ⊆
      Finset.univ.image fun j ↦ (H.degree 1 j).natAbs := by
    simp only [Finset.subset_iff, Finset.mem_Iic, Finset.mem_image, Finset.mem_univ, true_and]
    intro d le
    induction le using Nat.decreasingInduction with
    | self => exact ⟨i, rfl⟩
    | of_succ d _ ih =>
      obtain ⟨j, eq⟩ := ih
      have root : H.wt j ≠ 0 := wt_ne_zero_of_degree_ne_zero (ν := 1) (by omega)
      obtain ⟨k, height, -⟩ := exists_wt_eq_simple_add root
      exact ⟨k, by omega⟩
  have card := (Finset.card_le_card heights).trans Finset.card_image_le
  grind [Nat.card_Iic, Finset.card_fin]

/-- The coefficients of a root in the simple roots have absolute value less than the dimension
`n`. -/
theorem abs_wt_lt_dim (i : Fin n) (a : Fin H.rank) : |H.wt i a| < n :=
  calc |H.wt i a| ≤ |H.degree 1 i| := by
        simpa using Set.abs_sub_left_of_mem_uIcc (H.wt_mem_uIcc_degree_one i a)
    _ < n := H.abs_degree_one_lt_dim i

variable (H) in
/-- A Chevalley lattice of dimension `n` has size at most `n + 3`: its dimension and the absolute
values of its structure constants are at most this number. -/
theorem sizeLE_dim_add_three : H.SizeLE (n + 3) := by
  -- Each structure constant is a coefficient of a root or is at most three in absolute value.
  have coweights {i} (zero : H.wt i = 0) (k j) : (H.c i k j).natAbs ≤ n + 3 := by
    obtain ⟨a, rfl⟩ := (H.wt_eq_zero_iff i).1 zero
    rw [H.c_ω, diagonal_apply]
    grind [H.abs_wt_lt_dim k a]
  refine ⟨by omega, fun i k j ↦ ?_⟩
  by_cases hi : H.wt i = 0
  · exact coweights hi k j
  by_cases hj : H.wt j = 0
  · simpa [H.alt i] using coweights hj k i
  -- A nonzero constant of two roots belongs to their sum.
  obtain zero | ne := eq_or_ne (H.c i k j) 0
  · simp [zero]
  have sum : H.wt k = H.wt i + H.wt j := H.wt_eq_add i j k ne
  by_cases! hk : H.wt k ≠ 0
  · exact le_add_left (H.natAbs_c_mem i j k hi hj hk sum).2
  -- If the roots are opposite, it is the value of a simple root on the coroot.
  obtain ⟨a, rfl⟩ := (H.wt_eq_zero_iff k).1 hk
  obtain rfl : j = H.oppositeRoot i :=
    H.eq_of_wt_eq _ _ (by simpa [eq_neg_iff_add_eq_zero, add_comm] using sum.symm) hj
  have le : |H.coroot i a| ≤ 3 := by simpa using H.abs_degree_coroot_le_three i (H.simpleRoot a)
  rw [H.c_oppositeRoot]
  grind

variable (H) in
/-- The number `H.characteristicBound`, up to which primes are excluded as residue characteristics,
is bounded in terms of the dimension `n`. Precisely, let `σ` be a growth scale: increasing bounds
`σ.dim s` for dimensions and `σ s` for sizes, where one step allows raising a size to the power of a
dimension. If `n ≤ σ.dim s`, the bound is at most `σ (s + 11)`; the steps pay for the discriminant
of the Killing form and the factorial in its definition. -/
theorem characteristicBound_le_of_le_dim {σ : GrowthScale} {s : ℕ} (hn : n ≤ σ.dim s) :
    H.characteristicBound ≤ σ (s + 11) := by
  have size : H.SizeLE (σ (s + 2)) := H.sizeLE_dim_add_three.mono (by small)
  have det_le : (H.killing ℤ).det.natAbs ≤ σ (s + 7) :=
    GrowthScale.natAbs_det_le (s := s + 5) (by small) size.natAbs_killing_le
  unfold characteristicBound
  small

/-- The rank is at most the dimension. -/
theorem rank_le_dim (H : ChevalleyLattice n) : H.rank ≤ n := by
  simpa using Fintype.card_le_of_injective _ H.ω_injective

/-- If the simple roots are at most `N` in absolute value on a coweight, all roots are at most
`n ^ 2 * N` in absolute value on it. -/
theorem natAbs_degree_le {N : ℕ} (le : ∀ a, (ν a).natAbs ≤ N) (i : Fin n) :
    (H.degree ν i).natAbs ≤ n ^ 2 * N := by
  have wt_le (a) : (H.wt i a).natAbs ≤ n := by grind [H.abs_wt_lt_dim i a]
  calc _ ≤ ∑ a, (H.wt i a * ν a).natAbs := Int.natAbs_sum_le _ _
    _ ≤ ∑ _a : Fin H.rank, n * N := by
      gcongr with a
      grw [Int.natAbs_mul, wt_le, le]
    _ ≤ n ^ 2 * N := by grw [Fin.sum_const, smul_eq_mul, H.rank_le_dim, sq, mul_assoc]

/-! ### The torus and its cocharacters -/

theorem val_torusPoint (u : Fin H.rank → Rˣ) :
    (H.torusPoint u).1 = diagonal fun i ↦ ↑(∏ a, u a ^ H.wt i a) := rfl

/-- For units `u a` of `R`, one for each simple root, the diagonal matrix `torusPoint u` that
multiplies a basis vector of weight `α` by `∏ a, u a ^ α a` lies in the maximal torus: it is an
automorphism that preserves every weight space. -/
theorem torusPoint_mem {u : Fin H.rank → Rˣ} : H.torusPoint u ∈ H.torus R := by
  -- The diagonal entries `d` multiply when the weights add.
  let d (i) : R := ↑(∏ a, u a ^ H.wt i a)
  have term (i j k) : d k * H.c i k j = d i * d j * H.c i k j := by
    by_cases zero : H.c i k j = 0
    · simp [zero]
    · simp [d, H.wt_eq_add i j k zero, _root_.zpow_add, Finset.prod_mul_distrib]
  refine ⟨fun x ↦ Matrix.ext fun k j ↦ ?_, fun i j ne ↦ ?_⟩
  · simp only [val_torusPoint, diagonal_mul, mul_diagonal, ad_apply, mulVec_diagonal,
      Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by linear_combination x i * term i j k
  · exact diagonal_apply_ne d fun same ↦ by simp [same] at ne

/-- An element of the maximal torus has no nonzero entry between different weights. -/
theorem apply_eq_zero_of_mem_torus {t : GL (Fin n) R} (ht : t ∈ H.torus R)
    (ne : H.wt i ≠ H.wt j) : t.1 i j = 0 :=
  ht.2 i j (by simpa [sub_eq_zero] using ne)

/-- The values `ν(u)` of a cocharacter lie in the maximal torus. -/
theorem cocharacter_mem_torus (u : Rˣ) : H.cocharacter ν u ∈ H.torus R := torusPoint_mem

/-- The values `ν(u)` of a cocharacter preserve weights modulo any subgroup `Λ`. -/
theorem cocharacter_mem_gradedAut {Λ} {u : Rˣ} : H.cocharacter ν u ∈ H.gradedAut R Λ :=
  gradedAut_mono bot_le (cocharacter_mem_torus u)

/-- The matrix of `ν(u)` is diagonal, with the power `u ^ k` on a basis vector of degree `k`. -/
theorem val_cocharacter (u : Rˣ) :
    (H.cocharacter ν u).1 = diagonal fun i ↦ ↑(u ^ H.degree ν i) := by
  simp [cocharacter, val_torusPoint, ← _root_.zpow_mul, Finset.prod_zpow_eq_zpow_sum, degree,
    dotProduct, mul_comm, -Units.coe_prod]

/-- Left multiplication by `ν(u)` scales the row of weight `α` by `u ^ ⟨α, ν⟩`. -/
theorem cocharacter_mul_apply (u : Rˣ) (g : GL (Fin n) R) (i j : Fin n) :
    (H.cocharacter ν u * g).1 i j = ↑(u ^ H.degree ν i) * g.1 i j := by
  simp [val_cocharacter]

/-- Right multiplication by `ν(u)` scales the column of weight `α` by `u ^ ⟨α, ν⟩`. -/
theorem mul_cocharacter_apply (u : Rˣ) (g : GL (Fin n) R) (i j : Fin n) :
    (g * H.cocharacter ν u).1 i j = g.1 i j * ↑(u ^ H.degree ν j) := by
  simp [val_cocharacter]

theorem cocharacter_add (ν ν' : Fin H.rank → ℤ) (u : Rˣ) :
    H.cocharacter (ν + ν') u = H.cocharacter ν u * H.cocharacter ν' u :=
  Units.ext (by simp [val_cocharacter, _root_.zpow_add])

theorem cocharacter_neg (ν : Fin H.rank → ℤ) (u : Rˣ) :
    H.cocharacter (-ν) u = (H.cocharacter ν u)⁻¹ :=
  Units.ext (by simp [← map_inv, val_cocharacter])

theorem cocharacter_smul (s : ℤ) (ν : Fin H.rank → ℤ) (u : Rˣ) :
    H.cocharacter (s • ν) u = H.cocharacter ν (u ^ s) :=
  Units.ext (by simp [val_cocharacter, ← _root_.zpow_mul, -zsmul_eq_mul, -map_zpow])

end ChevalleyLattice
