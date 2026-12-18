import Lib.Hermitian.Adele.Level
import Lib.LinearAlgebra.Denominator.Local
import Lib.Valuation.LinearAlgebra.CongruenceSubgroup
import Lib.NumberField.Adelic.Matrix

/-!
# Denominators of adelic matrices

This file measures how far an invertible `n × n` matrix `a` over the finite adeles of `ℚ` is from
`GL n ℤ̂`: it has *denominator* `N` if `N a` and `N a⁻¹` are integral at every prime
(`HasDenominator`). The *level* `M` is the group of the matrices in `GL n ℤ̂` that are `1` modulo
`M`.

Every invertible adelic matrix has a denominator. One of denominator `N` conjugates the level `N² M`
into the level `M`. The matrices of denominator `N` lie in at most `(N² M) ^ n²` cosets of the level
`M > 0` (`exists_coset_coloring_of_hasDenominator`), since the residue of `N a` modulo `N² M`
determines the coset of `a`. A *Hecke map* of denominator `N` (`IsHecke`) is a rational automorphism
of the Lie algebra of a hermitian datum that preserves its domain and has denominator `N` as an
adelic matrix, so that `N α` and `N α⁻¹` are integer matrices (`IsHecke.den_dvd`).
Those with `N ≤ B` form the set `autDenLE B`. The file is used for the finiteness of the class
number and to count level structures in `New.Shimura.CanonicalTower` and `New.Period`.
-/

open Matrix

/-! ### Matrices with a given denominator -/

namespace FiniteAdele

variable {n M N N' : ℕ} {a b : GL (Fin n) FiniteAdele}

/-- The invertible adelic matrix `a` has denominator `N > 0`: `N a` and `N a⁻¹` are integral at
every prime. The number `N` need not be the least one; denominator `1` means `a ∈ GL n ℤ̂`. -/
def HasDenominator (N : ℕ) (a : GL (Fin n) FiniteAdele) : Prop :=
  ∀ (l : ℕ) [Fact l.Prime], (padicAbs l).IsBoundedWithInverse ‖(N : ℚ_[l])‖⁻¹ (localPart l a)

/-- An element of a congruence subgroup is integral. -/
theorem hasDenominator_of_mem_congruenceSubgroup (ha : a ∈ congruenceSubgroup _ M) :
    HasDenominator 1 a :=
  fun l _ ↦ by simpa using (mem_congruenceSubgroup_iff_localPart.1 ha l).1

namespace HasDenominator

theorem inv (ha : HasDenominator N a) : HasDenominator N a⁻¹ := fun l _ ↦ (ha l).inv

theorem mul (ha : HasDenominator N a) (hb : HasDenominator N' b) :
    HasDenominator (N * N') (a * b) :=
  fun l _ ↦ by simpa [mul_comm] using (ha l).mul (hb l)

/-- A left factor from a congruence subgroup, which is integral, keeps a denominator. -/
theorem mul_left_of_mem (ha : HasDenominator N a) (hb : b ∈ congruenceSubgroup _ M) :
    HasDenominator N (b * a) := by
  simpa using (hasDenominator_of_mem_congruenceSubgroup hb).mul ha

/-- A right factor from a congruence subgroup, which is integral, keeps a denominator. -/
theorem mul_right_of_mem (ha : HasDenominator N a) (hb : b ∈ congruenceSubgroup _ M) :
    HasDenominator N (a * b) := by
  simpa using ha.mul (hasDenominator_of_mem_congruenceSubgroup hb)

theorem of_dvd (ha : HasDenominator N a) (dvd : N ∣ N') (pos : 0 < N' := by positivity) :
    HasDenominator N' a := fun l _ ↦
  (ha l).mono (inv_anti₀ (by simpa using pos.ne') (Padic.norm_natCast_le_of_dvd dvd))

/-- If `a` has denominator `N > 0` and `b` has level `N² M`, then `a b a⁻¹` has level `M`. -/
theorem conj_mem_congruenceSubgroup_of_sq_mul (ha : HasDenominator N a)
    (hb : b ∈ congruenceSubgroup _ (N ^ 2 * M))
    (pos : 0 < N := by positivity) : a * b * a⁻¹ ∈ congruenceSubgroup _ M := by
  refine mem_congruenceSubgroup_iff_localPart.2 fun l _ ↦ ?_
  simpa only [map_mul, map_inv] using
    conj_mem_padicCongruenceSubgroup_of_mul_sq pos (ha l)
      (mul_comm M _ ▸ mem_congruenceSubgroup_iff_localPart.1 hb l)

end HasDenominator

theorem hasDenominator_one (pos : 0 < N) : HasDenominator N (1 : GL (Fin n) FiniteAdele) :=
  (hasDenominator_of_mem_congruenceSubgroup (M := 1) (one_mem _)).of_dvd (one_dvd N)

/-- If `N g` and `N g⁻¹` are integral at `q` for some `N > 0`, then the adelic matrix with the
component `g` at `q` and `1` elsewhere has denominator `N`. -/
theorem hasDenominator_placeAt {q : ℕ} [Fact q.Prime] {g : GL (Fin n) ℚ_[q]} (pos : 0 < N)
    (bounded : (padicAbs q).IsBoundedWithInverse ‖(N : ℚ_[q])‖⁻¹ g) :
    HasDenominator N (placeAt q g) := by
  intro l _
  obtain rfl | ne := eq_or_ne l q
  · rwa [localPart_placeAt]
  · simpa [localPart_placeAt_of_ne l ne] using hasDenominator_one pos l

/-- Finitely many invertible adelic matrices have a common denominator. -/
theorem exists_forall_hasDenominator {X : Type*} [Finite X] (a : X → GL (Fin n) FiniteAdele) :
    ∃ N > 0, ∀ x, HasDenominator N (a x) := by
  -- Take a common denominator of the entries of all the matrices and their inverses.
  let A := of fun (x, i) ↦ fromCols (a x).1 (a x)⁻¹.1 i
  obtain ⟨N, pos, z, eq⟩ := exists_common_denominator A
  refine ⟨N, pos, fun x l _ ↦ (isBoundedWithInverse_inv_norm_natCast_iff pos).2 fun i j ↦ ?_⟩
  have integral (j) : ‖N * component l (A (x, i) j)‖ ≤ 1 := by
    rw [← nsmul_eq_mul, ← map_nsmul, ← Matrix.smul_apply, eq]
    exact PadicInt.norm_le_one _
  exact ⟨integral (.inl j), integral (.inr j)⟩

/-- Every invertible adelic matrix has a denominator. -/
theorem exists_hasDenominator (a : GL (Fin n) FiniteAdele) : ∃ N, 0 < N ∧ HasDenominator N a := by
  simpa using exists_forall_hasDenominator fun _ : Unit ↦ a

/-- The matrices of denominator `N > 0` lie in at most `(N² M) ^ n²` cosets of the level `M > 0`: a
family of them can be coloured with that many colours so that two of the same colour lie in the same
coset. -/
theorem exists_coset_coloring_of_hasDenominator (hN : 0 < N) (hM : 0 < M) {X : Type*}
    {a : X → GL (Fin n) FiniteAdele} (denominator : ∀ x, HasDenominator N (a x)) :
    ∃ color : X → Fin ((N ^ 2 * M) ^ n ^ 2),
      ∀ x x', color x = color x' → a x * (a x')⁻¹ ∈ congruenceSubgroup _ M := by
  -- The colour of `x` is the residue of `z x = N (a x)` modulo `N² M`.
  have : NeZero (N ^ 2 * M) := .of_pos (by positivity)
  let z (x i j) : ProfiniteInt := fun l ↦ ⟨N * (localPart l (a x)).1 i j,
    ((isBoundedWithInverse_inv_norm_natCast_iff hN).1 (denominator x l) i j).1⟩
  have encode : (Fin n → Fin n → ZMod (N ^ 2 * M)) ≃ Fin ((N ^ 2 * M) ^ n ^ 2) :=
    Fintype.equivFinOfCardEq (by simp [← pow_mul, sq n])
  refine ⟨fun x ↦ encode fun i j ↦ ProfiniteInt.reduce _ (z x i j), fun x x' eq ↦
    mem_congruenceSubgroup_iff_localPart.2 fun l _ ↦ ?_⟩
  -- Let `g` and `g'` be the components at `l`. If `N² M` divides `z x - z x'`, then `N M` divides
  -- `g - g'`, and `g g'⁻¹ - 1 = (g - g') g'⁻¹`.
  let g := (localPart l (a x)).1
  let g' := (localPart l (a x')).1
  have pos : 0 < ‖(N : ℚ_[l])‖ := by simpa using hN.ne'
  have close : (padicAbs l).matrixNorm (g - g') * ‖(N : ℚ_[l])‖⁻¹ ≤ ‖(M : ℚ_[l])‖ := by
    rw [mul_inv_le_iff₀' pos, matrixNorm_padicAbs_le_iff (by positivity)]
    intro i j
    have dvd : (↑(N ^ 2 * M) : ProfiniteInt) ∣ z x i j - z x' i j :=
      ProfiniteInt.reduce_eq_zero_iff_dvd.1
        ((map_sub ..).trans (sub_eq_zero.2 congr($(encode.injective eq) i j)))
    have le : ‖N * g i j - N * g' i j‖ ≤ ‖(N ^ 2 * M : ℚ_[l])‖ := by
      simpa [PadicInt.dvd_iff_norm_le] using! map_dvd (Pi.evalRingHom _ ⟨l, Fact.out⟩) dvd
    simpa [← mul_sub, sq, mul_assoc, pos] using le
  simpa using mul_inv_mem_padicCongruenceSubgroup (denominator x l) (denominator x' l) close

/-- The colouring at one prime `l`: a family of matrices over `ℚ_l` of denominator `N` can be
coloured with `(N² M) ^ n²` colours so that the quotient of two of one colour is `1` modulo `M`. -/
theorem exists_padic_coset_coloring {l : ℕ} [Fact l.Prime] (hN : 0 < N) (hM : 0 < M) {X : Type*}
    {a : X → GL (Fin n) ℚ_[l]}
    (bounded : ∀ x, (padicAbs l).IsBoundedWithInverse ‖(N : ℚ_[l])‖⁻¹ (a x)) :
    ∃ color : X → Fin ((N ^ 2 * M) ^ n ^ 2),
      ∀ x x', color x = color x' → a x * (a x')⁻¹ ∈ padicCongruenceSubgroup l M := by
  -- Colour the adelic matrices with the component `a x` at `l` and `1` elsewhere.
  obtain ⟨color, same⟩ :=
    exists_coset_coloring_of_hasDenominator hN hM fun x ↦ hasDenominator_placeAt hN (bounded x)
  refine ⟨color, fun x x' eq ↦ ?_⟩
  simpa using mem_congruenceSubgroup_iff_localPart.1 (same x x' eq) l

/-- Let all `a x` have denominator `N`, and let `f x` depend only on the left coset of `a x` modulo
the level `M`, where `N` and `M` are positive. Then `f` takes at most `(N² M) ^ n²` values. -/
theorem encard_range_le_of_hasDenominator (hN : 0 < N) (hM : 0 < M) {X Y : Type*}
    {a : X → GL (Fin n) FiniteAdele} (denominator : ∀ x, HasDenominator N (a x)) {f : X → Y}
    (eq : ∀ x x', (a x)⁻¹ * a x' ∈ congruenceSubgroup _ M → f x = f x') :
    (Set.range f).encard ≤ ((N ^ 2 * M) ^ n ^ 2 : ℕ) := by
  -- Colour each value `f x` as `(a x)⁻¹`, for one choice of `x`. Distinct values get distinct
  -- colours.
  choose x hx using fun y : Set.range f ↦ y.2
  obtain ⟨color, same⟩ := exists_coset_coloring_of_hasDenominator hN hM fun y ↦
    (denominator (x y)).inv
  have injective : color.Injective := fun y y' color_eq ↦ by
    rw [Subtype.ext_iff, ← hx, ← hx]
    exact eq _ _ (same y y' color_eq)
  simpa using! ENat.card_le_card_of_injective injective

end FiniteAdele

/-! ### Hecke maps -/

namespace HermitianDatum

open FiniteAdele

variable {n N N' : ℕ} {D : HermitianDatum n} {α β : GL (Fin n) ℚ}

variable (D) in
/-- `α` is a Hecke map of denominator `N`: a rational automorphism of the domain such that `N α` and
`N α⁻¹` are integral. The positive integer `N` need not be the least such. The model is `τ ↦ N τ` on
the upper half-plane. -/
structure IsHecke (N : ℕ) (α : GL (Fin n) ℚ) : Prop where
  /-- The denominator is positive. -/
  pos : 0 < N
  /-- `α` is an automorphism of the Lie algebra that preserves the domain. -/
  mem : α ∈ D.rationalGroup
  /-- `N α` and `N α⁻¹` are integral at every prime. -/
  hasDenominator : HasDenominator N α.toAdelic

/-- If `α` is a Hecke map of denominator `N`, then `N α` is an integer matrix. -/
theorem IsHecke.den_dvd (hα : D.IsHecke N α) : α.1.den ∣ N :=
  den_dvd_iff_forall_padic_norm_le_one.2 fun l _ i j ↦
    ((isBoundedWithInverse_inv_norm_natCast_iff hα.pos).1 (hα.hasDenominator l) i j).1

/-- A rational automorphism of the domain is a Hecke map of some denominator. -/
theorem exists_isHecke (hα : α ∈ D.rationalGroup) : ∃ N, D.IsHecke N α :=
  have ⟨N, pos, den⟩ := exists_hasDenominator α.toAdelic
  ⟨N, pos, hα, den⟩

/-- The product of Hecke maps of denominators `N` and `N'` is a Hecke map of denominator `N N'`. -/
theorem IsHecke.mul (hα : D.IsHecke N α) (hβ : D.IsHecke N' β) : D.IsHecke (N * N') (α * β) :=
  ⟨mul_pos hα.pos hβ.pos, mul_mem hα.mem hβ.mem,
    by simpa using hα.hasDenominator.mul hβ.hasDenominator⟩

/-- The inverse of a Hecke map of denominator `N` is a Hecke map of denominator `N`. -/
theorem IsHecke.inv (hα : D.IsHecke N α) : D.IsHecke N α⁻¹ :=
  ⟨hα.pos, inv_mem hα.mem, hα.hasDenominator.inv⟩

/-- An integral automorphism is a Hecke map of denominator one. -/
theorem isHecke_one_of_mem_aut {γ : GL (Fin n) ℤ} (hγ : γ ∈ D.aut) : D.IsHecke 1 γ.toRat :=
  ⟨one_pos, toRat_mem_rationalGroup_iff.2 hγ,
    hasDenominator_of_mem_congruenceSubgroup (toRat_toAdelic_mem_congruenceSubgroup_one γ)⟩

/-! ### Rational automorphisms of bounded denominator -/

variable {B B' : ℕ}

variable (D) in
/-- The rational automorphisms `α` of the domain of denominator at most `B`: both `N α` and `N α⁻¹`
are integral for some positive `N ≤ B` (`IsHecke`). For `hα : α ∈ D.autDenLE B`, the part `hα.1`
says that `α` acts on the domain, and `hα.1.slashHom` is its slash operator. -/
def autDenLE (B : ℕ) : Set (GL (Fin n) ℚ) :=
  {α | D.IsRealAut (α.1.map (↑)) ∧ ∃ N ≤ B, D.IsHecke N α}

theorem autDenLE_mono (le : B ≤ B') : D.autDenLE B ⊆ D.autDenLE B' :=
  fun _ ⟨aut, N, hN, den⟩ => ⟨aut, N, hN.trans le, den⟩

/-- A rational automorphism `α` of the domain with `B α` and `B α⁻¹` integral has denominator at
most `B'`, for every `B' ≥ B`. -/
theorem IsHecke.mem_autDenLE (hα : D.IsHecke B α) (le : B ≤ B') : α ∈ D.autDenLE B' :=
  ⟨hα.mem, B, le, hα⟩

/-- An integral automorphism has denominator at most `B`, for every positive `B`. -/
theorem toRat_mem_autDenLE (γ : D.aut) (pos : 0 < B) : γ.1.toRat ∈ D.autDenLE B :=
  (isHecke_one_of_mem_aut γ.2).mem_autDenLE pos

theorem one_mem_autDenLE (pos : 0 < B) : 1 ∈ D.autDenLE B := by
  simpa using toRat_mem_autDenLE (1 : D.aut) pos

theorem inv_mem_autDenLE (hα : α ∈ D.autDenLE B) : α⁻¹ ∈ D.autDenLE B :=
  have ⟨_, le, hecke⟩ := hα.2
  hecke.inv.mem_autDenLE le

/-- For a rational automorphism `α` of denominator at most `B`, both `B! α` and `B! α⁻¹` are
integral. -/
theorem isHecke_factorial (hα : α ∈ D.autDenLE B) : D.IsHecke B.factorial α :=
  have ⟨_, le, hecke⟩ := hα.2
  ⟨B.factorial_pos, hecke.mem, hecke.hasDenominator.of_dvd (Nat.dvd_factorial hecke.pos le)⟩

/-- Bounds for denominators multiply under composition of rational automorphisms. -/
theorem mul_mem_autDenLE (hα : α ∈ D.autDenLE B) (hβ : β ∈ D.autDenLE B') :
    α * β ∈ D.autDenLE (B * B') :=
  have ⟨_, le, hecke⟩ := hα.2
  have ⟨_, le', hecke'⟩ := hβ.2
  (hecke.mul hecke').mem_autDenLE (mul_le_mul' le le')

end HermitianDatum
