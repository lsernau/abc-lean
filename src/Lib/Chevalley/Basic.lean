import Lib.LinearAlgebra.Integral.SubringGL
import Lib.Lie.Lattice.Basic

/-!
# Chevalley lattices and subgroups of their automorphism groups

This file sets up the automorphism groups of split semisimple Lie algebras as groups of `n × n`
matrices over any commutative ring `R`. In large characteristic their identity components are the
split groups of adjoint type (`Lib.Chevalley.Group.Component`). A Chevalley lattice `H`
(`ChevalleyLattice n`) is a split semisimple Lie algebra over `ℤ` of dimension `n` and rank `l`,
with a basis of root vectors and fundamental coweights. Weights are written in the basis of simple
roots and cocharacters `ν` in the dual basis, so that their pairing is the dot product; the degree
of a basis vector is the pairing of its weight with `ν`.

Weights add under the bracket (`wt_eq_add`). The maximal torus (`torus`), the Levi subgroups
(`levi`) and the parabolic subgroups (`parabolic`) are defined by the vanishing of matrix
entries of automorphisms. The theory built on this file, from `Lib.Chevalley.RootSystem.Basic` on,
mostly assumes that the positive integers up to a bound are units of `R` (`IsLargeCharacteristic`).

Reference: Chevalley, *Sur certains groupes simples*, 1955, §I, Théorème 1; Steinberg, *Lectures on
Chevalley Groups*, 1967, ch. 1–3.
-/

open Matrix

noncomputable section

/-- A Chevalley lattice: a split semisimple Lie algebra over `ℤ` of dimension `n` and rank `l`,
given by its structure constants in a Chevalley basis of root vectors and fundamental coweights. It
is the Lie algebra of a split group of adjoint type, such as `PGL₂`. Weights are written in the
basis of simple roots, and `c i k j` is the coefficient of the `k`-th basis vector in the bracket of
the `i`-th with the `j`-th. -/
structure ChevalleyLattice (n : ℕ) extends LieLattice n where
  /-- The rank `l`: the number of simple roots. -/
  rank : ℕ
  /-- The weight of a basis vector, a root or zero, in the basis of simple roots. -/
  wt : Fin n → Fin rank → ℤ
  /-- The index of the basis vector that is the `a`-th fundamental coweight. -/
  ω : Fin rank → Fin n
  /-- The index of the root vector of the `a`-th simple root. -/
  simpleRoot : Fin rank → Fin n
  /-- The index of the root vector of `-α`, if `i` is that of `α`. -/
  oppositeRoot : Fin n → Fin n
  /-- The coroot `α^∨` of the root `α = wt i`, a coweight, given by the values of the simple roots
  on it. -/
  coroot : Fin n → Fin rank → ℤ
  /-- The Killing form is nondegenerate. -/
  isKilling : toLieLattice.IsKilling
  /-- The `a`-th fundamental coweight acts diagonally, by the `a`-th coordinates of the weights. -/
  c_ω : ∀ a, c (ω a) = diagonal (wt · a)
  /-- The basis vectors of weight zero are the fundamental coweights. -/
  wt_eq_zero_iff : ∀ i, wt i = 0 ↔ ∃ a, ω a = i
  /-- The root spaces have rank one. -/
  eq_of_wt_eq : ∀ i j, wt i = wt j → wt i ≠ 0 → i = j
  /-- The simple roots are the basis in which weights are written. -/
  wt_simpleRoot : ∀ a, wt (simpleRoot a) = Pi.single a 1
  /-- Opposite indices have opposite weights. -/
  wt_oppositeRoot : ∀ i, wt (oppositeRoot i) = -wt i
  /-- Passing to the opposite index twice changes nothing. -/
  oppositeRoot_involutive : oppositeRoot.Involutive
  /-- Each root is positive or negative. -/
  nonneg_or_nonpos : ∀ i, 0 ≤ wt i ∨ wt i ≤ 0
  /-- The bracket of the root vectors of `α` and `-α` is the coroot `α^∨`. -/
  c_oppositeRoot : ∀ i a, c i (ω a) (oppositeRoot i) = coroot i a
  /-- A root takes the value two on its coroot. -/
  wt_dotProduct_coroot_self : ∀ i, wt i ≠ 0 → wt i ⬝ᵥ coroot i = 2
  /-- The Cartan integers, the values of the roots on the coroots, lie between `-3` and `3`. -/
  abs_wt_dotProduct_coroot_le : ∀ i k, |wt k ⬝ᵥ coroot i| ≤ 3
  /-- The structure constant of two roots whose sum is a root is `± 1`, `± 2` or `± 3`. -/
  natAbs_c_mem : ∀ i j k, wt i ≠ 0 → wt j ≠ 0 → wt k ≠ 0 → wt k = wt i + wt j →
    (c i k j).natAbs ∈ Set.Icc 1 3

attribute [class] ChevalleyLattice
attribute [simp] ChevalleyLattice.wt_simpleRoot ChevalleyLattice.wt_oppositeRoot

namespace ChevalleyLattice

/-- The Lie lattice that underlies a Chevalley lattice. -/
@[reducible] instance (priority := low) {n : ℕ} [H : ChevalleyLattice n] : LieLattice n :=
  H.toLieLattice

variable {n : ℕ} (H : ChevalleyLattice n)

/-! ### Weights -/

@[simp] theorem wt_ω (a : Fin H.rank) : H.wt (H.ω a) = 0 := (H.wt_eq_zero_iff _).2 ⟨a, rfl⟩

theorem ω_injective : Function.Injective H.ω := fun a b eq => by
  let i := H.simpleRoot a
  have entry : H.c (H.ω b) i i = H.c (H.ω a) i i := by rw [eq]
  simpa [H.c_ω, i, Pi.single_apply, eq_comm] using entry

/-- Exactly `H.rank` basis vectors have weight zero. -/
theorem card_wt_eq_zero : (Finset.univ.filter fun i => H.wt i = 0).card = H.rank := by
  simp only [H.wt_eq_zero_iff]
  rw [Finset.univ_filter_exists, Finset.card_image_of_injective _ H.ω_injective, Finset.card_fin]

/-- Weights add under the bracket: if the `k`-th basis vector occurs in the bracket of the `i`-th
and the `j`-th, its weight is the sum of their weights. -/
theorem wt_eq_add (i j k : Fin n) (ne : H.c i k j ≠ 0) : H.wt k = H.wt i + H.wt j := by
  ext a
  have jacobi : H.wt k a * H.c i k j - H.c i k j * H.wt j a = H.wt i a * H.c i k j := by
    have entry := congrFun₂ (H.jac (H.ω a) i) k j
    simp only [Matrix.sum_apply, Matrix.smul_apply] at entry
    simpa [H.c_ω, diagonal_apply] using entry
  refine mul_right_cancel₀ ne ?_
  rw [Pi.add_apply]
  linear_combination jacobi

/-- The characteristic bound of `H`: the primes up to it are excluded as residue characteristics.
Its four terms account for the denominators of exponential series (`16 (n + 1)`), the values of
roots on coweights with coordinates up to `2 n ^ 2` (`2 n ^ 4`), the order of the Weyl group (`n!`),
and the discriminant of the Killing form. -/
def characteristicBound : ℕ :=
  16 * (n + 1) + 2 * n ^ 4 + n.factorial + (H.killing ℤ).det.natAbs

/-- The ring `R` has large characteristic for `H`: every positive integer up to the characteristic
bound is a unit of `R`. Examples are the fields of characteristic zero and `ℤ_p` for `p` above the
bound. -/
def IsLargeCharacteristic (R : Type) [CommRing R] : Prop :=
  IsUnit (H.characteristicBound.factorial : R)

/-- The degrees of the basis vectors for a cocharacter `ν`: the `i`-th is the pairing of the weight
of `i` with `ν`. They depend linearly on `ν`. -/
def degree : (Fin H.rank → ℤ) →ₗ[ℤ] Fin n → ℤ := .pi fun i ↦ dotProductBilin ℤ ℤ (H.wt i)

theorem degree_eq (ν : Fin H.rank → ℤ) (i : Fin n) : H.degree ν i = H.wt i ⬝ᵥ ν := rfl

variable {R : Type} [CommRing R]

/-- The element of the torus on which the simple roots take the values `u`. It multiplies a basis
vector of weight `α` by `∏ a, u a ^ α a`. -/
def torusPoint : (Fin H.rank → Rˣ) →* GL (Fin n) R :=
  ((Units.map (diagonalRingHom (Fin n) R).toMonoidHom).comp
    MulEquiv.piUnits.symm.toMonoidHom).comp <|
    .mk' (fun u i ↦ ∏ a, u a ^ H.wt i a) fun _ _ ↦ by
      simp [funext_iff, mul_zpow, Finset.prod_mul_distrib]

/-- The cocharacter `ν` as a homomorphism from `Rˣ` to the torus: the simple root `a` takes the
value `u ^ ν a` on `ν(u)`. -/
def cocharacter (ν : Fin H.rank → ℤ) : Rˣ →* GL (Fin n) R :=
  H.torusPoint.comp (.pi fun a ↦ zpowGroupHom (ν a))

/-! ### The groups -/

variable (R) (Λ : AddSubgroup (Fin H.rank → ℤ)) (ν : Fin H.rank → ℤ)

/-- The sum of the weight spaces for the weights in `Ψ`: the span over `R` of the basis vectors
whose weights lie in `Ψ`. -/
def weightSpace (Ψ : Set (Fin H.rank → ℤ)) : Submodule R (Fin n → R) :=
  Submodule.pi {i | H.wt i ∉ Ψ} fun _ => ⊥

/-- The automorphisms of the Lie algebra over `R` that are graded modulo the subgroup `Λ` of
weights: the entry `(i, j)` vanishes unless the weights of `i` and `j` are congruent modulo `Λ`.
This is the maximal torus for `Λ = ⊥` (in large characteristic), the centraliser of the cocharacter
`ν` (a Levi subgroup) for `Λ = perp ν`, and the whole automorphism group for `Λ = ⊤`. -/
def gradedAut : Subgroup (GL (Fin n) R) where
  carrier := {g ∈ H.autGroup R | ∀ i j, H.wt i - H.wt j ∉ Λ → g.1 i j = 0}
  __ := H.autGroup R ⊓ GeneralLinearGroup.netSubgroup ⊥ (H.wt · - H.wt · ∉ Λ) (by simp)
    fun i j k hij ↦ not_and_or.1 fun ⟨hik, hkj⟩ ↦ hij (by simpa using Λ.add_mem hik hkj)

/-- The automorphisms over `R` that preserve every weight space. In large characteristic this is the
split maximal torus (`IsLargeCharacteristic.mem_torus_iff`); for `PGL₂` in characteristic two it is
larger. -/
abbrev torus : Subgroup (GL (Fin n) R) := H.gradedAut R ⊥

/-- The orthogonal of the cocharacter `ν`: the subgroup of the weights that pair to zero with `ν`.
The Levi subgroup of `ν` in `gradedAut R Λ` is `gradedAut R (Λ ⊓ perp ν)`. With a subgroup `A` of
`ℤ`, the orthogonal modulo `A`: the weights whose pairing with `ν` lies in `A`. -/
def _root_.AddSubgroup.perp {l : ℕ} (ν : Fin l → ℤ) (A : AddSubgroup ℤ := ⊥) :
    AddSubgroup (Fin l → ℤ) :=
  A.comap (AddMonoidHom.mk' (· ⬝ᵥ ν) fun a b => add_dotProduct a b ν)

/-- The Levi subgroup of the cocharacter `ν`, its centraliser: the automorphisms over `R` that
preserve the degree for `ν`. -/
abbrev levi : Subgroup (GL (Fin n) R) := H.gradedAut R (.perp ν)

variable {R} in
/-- The matrix `g` maps the filtration of `ν` into that of `μ`. The filtration of a cocharacter
consists of the spans of the basis vectors of degree at least `k`, for all `k`. With an ideal `J`,
the matrix does so modulo `J`: its entries that lower the degree lie in `J`. -/
abbrev MapsFiltration (ν μ : Fin H.rank → ℤ) (g : GL (Fin n) R) (J : Ideal R := ⊥) : Prop :=
  ∀ i j, H.degree μ i < H.degree ν j → g.1 i j ∈ J

variable {H R ν} in
theorem MapsFiltration.mul {μ η g g'} (hg : H.MapsFiltration (R := R) μ η g)
    (hg' : H.MapsFiltration ν μ g') : H.MapsFiltration ν η (g * g') :=
  fun i j lt ↦ mul_apply_eq_zero fun k ↦ by grind [Ideal.mem_bot]

variable {R} in
/-- The invertible matrices that preserve the filtration of `ν` modulo the ideal `J`, called
triangular modulo `J`. They need not preserve the bracket. -/
def triangularMod (J : Ideal R) : Subgroup (GL (Fin n) R) where
  carrier := {g | H.MapsFiltration ν ν g J}
  __ := GeneralLinearGroup.netSubgroup J (H.degree ν · < H.degree ν ·) (by simp) (by omega)

/-- The parabolic subgroup of the cocharacter `ν`: the automorphisms over `R` that preserve its
filtration. With an ideal `J`, those that preserve it modulo `J`: the triangular automorphisms. -/
def parabolic (J : Ideal R := ⊥) : Subgroup (GL (Fin n) R) := H.autGroup R ⊓ H.triangularMod ν J

variable {H R Λ ν} {S : Type} [CommRing S] {g : GL (Fin n) R} {Λ' : AddSubgroup (Fin H.rank → ℤ)}

/-- A cocharacter is determined by the degrees that it gives to the basis vectors. -/
theorem degree_injective : Function.Injective H.degree := fun ν μ eq ↦ funext fun a ↦ by
  simpa [degree] using congrFun eq (H.simpleRoot a)

theorem _root_.AddSubgroup.mem_perp {l : ℕ} {ν α : Fin l → ℤ} :
    α ∈ AddSubgroup.perp ν ↔ α ⬝ᵥ ν = 0 := Iff.rfl

theorem _root_.AddSubgroup.perp_neg : AddSubgroup.perp (-ν) = .perp ν := by
  ext
  simp [AddSubgroup.mem_perp]

/-! ### Change of the ring and of the subgroup of weights -/

/-- A ring homomorphism maps automorphisms graded modulo `Λ` to automorphisms graded modulo `Λ`. -/
theorem map_mem_gradedAut (f : R →+* S) (hg : g ∈ H.gradedAut R Λ) :
    GeneralLinearGroup.map f g ∈ H.gradedAut S Λ :=
  ⟨LieLattice.IsHom.map hg.1 f, fun i j h ↦ by simp [hg.2 i j h]⟩

theorem map_mem_gradedAut_iff {f : R →+* S} (injective : Function.Injective f) :
    GeneralLinearGroup.map f g ∈ H.gradedAut S Λ ↔ g ∈ H.gradedAut R Λ :=
  and_congr (LieLattice.isHom_map_iff f injective) <|
    forall₃_congr fun _ _ _ => map_eq_zero_iff f injective

theorem gradedAut_mono (le : Λ ≤ Λ') : H.gradedAut R Λ ≤ H.gradedAut R Λ' :=
  fun _ hg ↦ ⟨hg.1, fun i j h ↦ hg.2 i j fun mem ↦ h (le mem)⟩

/-- Every automorphism is graded modulo the group of all weights. -/
theorem mem_gradedAut_top (hg : g ∈ H.autGroup R) : g ∈ H.gradedAut R ⊤ := ⟨hg, by simp⟩

end ChevalleyLattice
