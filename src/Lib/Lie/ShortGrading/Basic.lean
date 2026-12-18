import Lib.Lie.Subspace
import Lib.LinearAlgebra.Rank.Basic

/-!
# Short gradings and the Harish-Chandra coordinate

This file gives the algebraic form of the Harish-Chandra embedding of a hermitian symmetric domain.
A short grading of a complex Lie algebra `L` is an element `μ` with `(ad μ)³ = ad μ` (`IsShort`); it
splits `L` into the eigenspaces `L₋₁`, `L₀`, `L₁` of `ad μ`. The tangent part `tangent μ = L₋₁` is
abelian, and `filtrationZero μ = L₀ ⊕ L₁`, the step `F⁰` of the Hodge filtration, is a subalgebra.
Two short gradings are transversal if the tangent part of each meets `F⁰` of the other only in zero.

Let `o` and `μ` be transversal, and `L` finite-dimensional. Then exactly one `Z ∈ tangent o` has
`o + Z ∈ filtrationZero μ` (`IsTransversal.harishChandraCoord_eq_iff`), and `exp (ad Z) o = o + Z`
has the same `F⁰` as `μ` (`IsTransversal.filtrationZero_add_harishChandraCoord`). This `Z` is the
Harish-Chandra coordinate of `μ` centred at `o`. It is found by solving a linear system with
coefficients polynomial in `o` and `μ`. It gives the charts of pure Shimura domains
(`Lib.Hermitian.BoundedDomain.Chart`) and of mixed ones (`Lib.GradedDatum.Chart`,
`Lib.MixedDomain.Analytic.Chart`). Their weakly special subdomains are
the slices (`sliceOf`) of the family of gradings in the direction of a rational subalgebra that is
normalised (`IsStableAt`).

Reference: Satake, Algebraic Structures of Symmetric Domains, 1980, II §4; Loos, Bounded Symmetric
Domains and Jordan Pairs, 1977.
-/

open Module
open LieAlgebra (ad)

noncomputable section

namespace Cocharacter

variable {L L' : Type*} [LieRing L] [LieAlgebra ℂ L] [LieRing L'] [LieAlgebra ℂ L']
  {o μ a b Z : L} {U : Submodule ℂ L}

/-! ### The tangent space, the filtration and the coordinate -/

/-- `μ` is a short grading: `(ad μ)³ = ad μ`, that is, `ad μ` is diagonalisable with eigenvalues
among `-1, 0, 1`. An example is `diag (1/2, -1/2)` in `𝔰𝔩₂`. -/
def IsShort (μ : L) : Prop := ∀ a : L, ⁅μ, ⁅μ, ⁅μ, a⁆⁆⁆ = ⁅μ, a⁆

/-- The image of `ad μ + 1`. For a short grading this is the step `F⁰` of the Hodge filtration, the
sum of the eigenspaces of `ad μ` for `0` and `1`. -/
def filtrationZero (μ : L) : Submodule ℂ L := LinearMap.range (ad ℂ L μ + 1)

/-- The tangent part of `μ`: the eigenspace of `ad μ` for `-1`. For a short grading it is the
tangent space of the flag variety at `F⁰`. -/
def tangent (μ : L) : Submodule ℂ L := LinearMap.ker (ad ℂ L μ + 1)

/-- The operator `((ad μ)² - ad μ) / 2`. For a short grading it is the projection onto `tangent μ`
along `filtrationZero μ`. -/
def tangentProj (μ : L) : End ℂ L := (2⁻¹ : ℂ) • (ad ℂ L μ ^ 2 - ad ℂ L μ)

/-- The Harish-Chandra coordinate of `μ` in the chart centred at `o`. For transversal `o` and `μ` in
finite dimension, it is the only `Z ∈ tangent o` for which `exp (ad Z) o = o + Z` lies in
`filtrationZero μ`. The formula solves the sum of these two conditions, `(ad o + 1) Z = 0` and
`tangentProj μ (o + Z) = 0`. -/
def harishChandraCoord (o μ : L) : L :=
  Ring.inverse (ad ℂ L o + 1 + tangentProj μ) (-tangentProj μ o)

theorem mem_tangent_iff : a ∈ tangent μ ↔ ⁅μ, a⁆ = -a := by
  simp [tangent, add_eq_zero_iff_eq_neg]

/-- The tangent part of `-μ` is the part of degree one for `μ`. -/
theorem mem_tangent_neg_iff : a ∈ tangent (-μ) ↔ ⁅μ, a⁆ = a := by
  rw [mem_tangent_iff, neg_lie, neg_inj]

theorem lie_add_mem_filtrationZero (μ a : L) : ⁅μ, a⁆ + a ∈ filtrationZero μ := ⟨a, rfl⟩

theorem self_mem_filtrationZero (μ : L) : μ ∈ filtrationZero μ := by
  simpa using lie_add_mem_filtrationZero μ μ

/-- For `Z` of degree `-1`, the operator `ad Z` lowers the degree by one: `[ad μ, ad Z] = -ad Z`. -/
theorem lie_lie_of_mem_tangent (hZ : Z ∈ tangent μ) (b : L) :
    ⁅μ, ⁅Z, b⁆⁆ = ⁅Z, ⁅μ, b⁆⁆ - ⁅Z, b⁆ := by
  rw [leibniz_lie, mem_tangent_iff.1 hZ, neg_lie, neg_add_eq_sub]

theorem tangentProj_apply (μ a : L) : tangentProj μ a = (2⁻¹ : ℂ) • (⁅μ, ⁅μ, a⁆⁆ - ⁅μ, a⁆) := rfl

@[simp] theorem harishChandraCoord_self (μ : L) : harishChandraCoord μ μ = 0 := by
  simp [harishChandraCoord, tangentProj_apply]

theorem tangentProj_of_mem_tangent (ha : a ∈ tangent μ) : tangentProj μ a = a := by
  simp only [tangentProj_apply, mem_tangent_iff.1 ha, lie_neg]
  module

theorem tangentProj_mem_of_mem_normalizer (stable : μ ∈ U.normalizer) (ha : a ∈ U) :
    tangentProj μ a ∈ U :=
  U.smul_mem _ (sub_mem (stable _ (stable a ha)) (stable a ha))

/-- A vector is congruent to its tangent projection modulo the image of `ad μ + 1`. -/
theorem sub_tangentProj_mem_filtrationZero (μ a : L) : a - tangentProj μ a ∈ filtrationZero μ := by
  convert lie_add_mem_filtrationZero μ (a - (2⁻¹ : ℂ) • ⁅μ, a⁆) using 1
  rw [tangentProj_apply, lie_sub, lie_smul]
  module

/-! ### Linear maps that intertwine `ad μ` and `ad μ'`

A homomorphism of Lie algebras that takes `μ` to `μ'` is an example. -/

section Intertwining

variable {φ : L →ₗ[ℂ] L'} {μ' : L'} (hφ : ∀ a, φ ⁅μ, a⁆ = ⁅μ', φ a⁆)
include hφ

theorem map_mem_tangent (ha : a ∈ tangent μ) : φ a ∈ tangent μ' := by
  rw [mem_tangent_iff, ← hφ, mem_tangent_iff.1 ha, map_neg]

theorem map_mem_filtrationZero (ha : a ∈ filtrationZero μ) : φ a ∈ filtrationZero μ' :=
  ha.elim fun b eq => ⟨φ b, by simp [← eq, hφ]⟩

end Intertwining

/-! ### Short gradings -/

namespace IsShort

variable (hμ : IsShort μ)
include hμ

omit [LieAlgebra ℂ L] in
theorem neg : IsShort (-μ) := fun a => by simp only [neg_lie, lie_neg, neg_neg, hμ a]

theorem tangentProj_mem_tangent (a : L) : tangentProj μ a ∈ tangent μ := by
  simp [mem_tangent_iff, tangentProj_apply, hμ a]

/-- The kernel of the projection onto the tangent part is `F⁰`. -/
theorem tangentProj_eq_zero_iff : tangentProj μ a = 0 ↔ a ∈ filtrationZero μ := by
  refine ⟨fun zero => by simpa [zero] using sub_tangentProj_mem_filtrationZero μ a, ?_⟩
  rintro ⟨b, rfl⟩
  simp [tangentProj_apply, hμ b, add_comm]

theorem ker_tangentProj : (tangentProj μ).ker = filtrationZero μ :=
  Submodule.ext fun _ => hμ.tangentProj_eq_zero_iff

/-- The tangent part of a short grading is a complement of `F⁰`. -/
theorem isCompl : IsCompl (tangent μ) (filtrationZero μ) := hμ.ker_tangentProj ▸
  LinearMap.IsProj.isCompl ⟨hμ.tangentProj_mem_tangent, fun _ => tangentProj_of_mem_tangent⟩

/-- The projection of a graded subspace consists of its tangent vectors. -/
theorem map_tangentProj (stable : μ ∈ U.normalizer) : U.map (tangentProj μ) = U ⊓ tangent μ :=
  le_antisymm (Submodule.map_le_iff_le_comap.2 fun a ha =>
    ⟨tangentProj_mem_of_mem_normalizer stable ha, hμ.tangentProj_mem_tangent a⟩)
    fun a ha => ⟨a, ha.1, tangentProj_of_mem_tangent ha.2⟩

/-- A linear map that intertwines `ad μ` and `ad μ'` on a graded subspace maps the tangent vectors
in the subspace onto those in its image. -/
theorem map_inf_tangent {φ : L →ₗ[ℂ] L'} {μ' : L'} (hφ : ∀ a ∈ U, φ ⁅μ, a⁆ = ⁅μ', φ a⁆)
    (stable : μ ∈ U.normalizer) : (U ⊓ tangent μ).map φ = U.map φ ⊓ tangent μ' := by
  apply le_antisymm
  · rintro _ ⟨a, ⟨ha, mem⟩, rfl⟩
    refine ⟨⟨a, ha, rfl⟩, mem_tangent_iff.2 ?_⟩
    rw [← hφ a ha, mem_tangent_iff.1 mem, map_neg]
  · -- A tangent vector `φ a` is also the image of the tangent projection of `a`.
    rintro _ ⟨⟨a, ha, rfl⟩, mem⟩
    refine ⟨tangentProj μ a, (hμ.map_tangentProj stable).le ⟨a, ha, rfl⟩, ?_⟩
    rw [← tangentProj_of_mem_tangent mem]
    simp [tangentProj_apply, hφ a ha, hφ _ (stable a ha)]

/-- **Rank and nullity for tangent vectors.** Let `φ` intertwine `ad μ` and `ad μ'` on a graded
subspace `U`. The dimensions of the tangent parts of `φ U` and of `U ∩ ker φ` add up to that of the
tangent part of `U`. -/
theorem finrank_map_inf_tangent_add [FiniteDimensional ℂ L] {φ : L →ₗ[ℂ] L'} {μ' : L'}
    (hφ : ∀ a ∈ U, φ ⁅μ, a⁆ = ⁅μ', φ a⁆) (stable : μ ∈ U.normalizer) :
    finrank ℂ ↥(U.map φ ⊓ tangent μ') + finrank ℂ ↥(U ⊓ φ.ker ⊓ tangent μ) =
      finrank ℂ ↥(U ⊓ tangent μ) := by
  rw [← hμ.map_inf_tangent hφ stable, inf_right_comm, Submodule.finrank_map_add_finrank_inf_ker]

/-- The tangent vectors in a sum of graded subspaces are sums of tangent vectors. -/
theorem sup_inf_tangent {V : Submodule ℂ L} (hU : μ ∈ U.normalizer) (hV : μ ∈ V.normalizer) :
    (U ⊔ V) ⊓ tangent μ = U ⊓ tangent μ ⊔ V ⊓ tangent μ := by
  rw [← hμ.map_tangentProj hU, ← hμ.map_tangentProj hV, ← Submodule.map_sup,
    hμ.map_tangentProj (Submodule.mem_normalizer_sup hU hV)]

/-- `F⁰` is the kernel of `ad μ (ad μ - 1)`. -/
theorem mem_filtrationZero_iff : a ∈ filtrationZero μ ↔ ⁅μ, ⁅μ, a⁆⁆ = ⁅μ, a⁆ := by
  simp [← hμ.tangentProj_eq_zero_iff, tangentProj_apply, sub_eq_zero]

/-- The tangent part of a short grading is abelian. -/
theorem lie_eq_zero_of_mem_tangent (ha : a ∈ tangent μ) (hb : b ∈ tangent μ) : ⁅a, b⁆ = 0 := by
  -- The bracket has the eigenvalue `-2`, which is not a root of `c³ = c`.
  have eigen : ⁅μ, ⁅a, b⁆⁆ = (-2 : ℂ) • ⁅a, b⁆ := by
    rw [lie_lie_of_mem_tangent ha, mem_tangent_iff.1 hb, lie_neg]
    module
  have cube := hμ ⁅a, b⁆
  simp only [eigen, lie_smul] at cube
  linear_combination (norm := module) (-6⁻¹ : ℂ) • cube

/-! The degrees `≥ -1`, `≥ 0`, `1` give the flag `L ⊇ filtrationZero μ ⊇ tangent (-μ)`. -/

/-- A vector `a` has degrees `≥ 0` if and only if `[μ, a]` has the degree `1`. -/
theorem mem_filtrationZero_iff_lie_mem : a ∈ filtrationZero μ ↔ ⁅μ, a⁆ ∈ tangent (-μ) :=
  hμ.mem_filtrationZero_iff.trans mem_tangent_neg_iff.symm

/-- The vectors of degrees `≥ 0` normalise the part of degree `1`. -/
theorem filtrationZero_le_normalizer : filtrationZero μ ≤ (tangent (-μ)).normalizer :=
  fun a ha Z hZ => by
    rw [mem_tangent_neg_iff, leibniz_lie, mem_tangent_neg_iff.1 hZ,
      hμ.neg.lie_eq_zero_of_mem_tangent (hμ.mem_filtrationZero_iff_lie_mem.1 ha) hZ, zero_add]

/-- The step `F⁰` of a short grading is a subalgebra. -/
theorem isSubalgebra_filtrationZero : (filtrationZero μ).IsSubalgebra := fun a ha b hb => by
  -- Both terms of `[μ, [a, b]] = [a, [μ, b]] - [b, [μ, a]]` have the degree `1`.
  have one {a b} (ha : a ∈ filtrationZero μ) (hb : b ∈ filtrationZero μ) :
      ⁅a, ⁅μ, b⁆⁆ ∈ tangent (-μ) :=
    hμ.filtrationZero_le_normalizer ha _ (hμ.mem_filtrationZero_iff_lie_mem.1 hb)
  rw [hμ.mem_filtrationZero_iff_lie_mem, leibniz_lie]
  exact add_mem (Submodule.lie_mem_comm.1 (one hb ha)) (one ha hb)

/-- For `Z` of degree `1`, the values of `ad Z` have degrees `≥ 0`. -/
theorem lie_mem_filtrationZero_of_mem_tangent_neg (hZ : Z ∈ tangent (-μ)) (b : L) :
    ⁅Z, b⁆ ∈ filtrationZero μ := by
  rw [hμ.mem_filtrationZero_iff_lie_mem, leibniz_lie, mem_tangent_neg_iff.1 hZ, add_comm, ← lie_add,
    Submodule.lie_mem_comm]
  exact hμ.filtrationZero_le_normalizer (lie_add_mem_filtrationZero μ b) Z hZ

variable (hZ : Z ∈ tangent μ)
include hZ

theorem tangent_le_tangent_add : tangent μ ≤ tangent (μ + Z) := fun a ha => by
  rw [mem_tangent_iff, add_lie, mem_tangent_iff.1 ha, hμ.lie_eq_zero_of_mem_tangent hZ ha, add_zero]

/-- For `Z` in the tangent part of `μ`, the element `μ + Z = exp (ad Z) μ` is a short grading. -/
theorem add_of_mem_tangent : IsShort (μ + Z) := fun b => by
  -- Let `μ = -ν`. As `ad Z` raises the degrees for `ν`, the map `N = ad (μ + Z)` acts as `1`, `0`,
  -- `-1` on the quotients of the flag of `ν`. So `(N + 1) N (N - 1) = 0`.
  obtain ⟨ν, rfl⟩ := neg_surjective μ
  have hν : IsShort ν := neg_neg ν ▸ hμ.neg
  let a := ⁅-ν + Z, b⁆ - b
  have ha : a ∈ filtrationZero ν := by
    rw [show a = ⁅Z, b⁆ - (⁅ν, b⁆ + b) by grind [add_lie, neg_lie]]
    exact sub_mem (hν.lie_mem_filtrationZero_of_mem_tangent_neg hZ b)
      (lie_add_mem_filtrationZero ..)
  have mem : ⁅-ν + Z, a⁆ ∈ tangent (-ν) := by
    rw [add_lie, neg_lie]
    exact add_mem (neg_mem (hν.mem_filtrationZero_iff_lie_mem.1 ha))
      (Submodule.lie_mem_comm.1 (hν.filtrationZero_le_normalizer ha Z hZ))
  have eigen : ⁅-ν + Z, ⁅-ν + Z, a⁆⁆ = -⁅-ν + Z, a⁆ :=
    mem_tangent_iff.1 (hμ.tangent_le_tangent_add hZ mem)
  -- This reads `N³ b - N² b = N b - N² b`.
  simpa [a, -add_lie] using eigen

/-- For `Z` in the tangent part of `μ`, the element `μ + Z` has the same tangent part as `μ`. -/
theorem tangent_add : tangent (μ + Z) = tangent μ := by
  -- Go from `μ` to `μ + Z` and back.
  have le := hμ.tangent_le_tangent_add hZ
  refine le_antisymm ?_ le
  simpa using (hμ.add_of_mem_tangent hZ).tangent_le_tangent_add (neg_mem (le hZ))

omit hZ in
/-- If `μ - ν` has the degree one for `μ`, then `μ` and `ν` have the same part of degree one. -/
theorem tangent_neg_eq_of_sub_mem {ν} (mem : μ - ν ∈ tangent (-μ)) :
    tangent (-ν) = tangent (-μ) := by
  simpa [sub_eq_add_neg] using hμ.neg.tangent_add mem

end IsShort

/-! ### Transversal gradings -/

/-- Two short gradings are transversal if the tangent part of each meets `F⁰` of the other only in
zero. In the flag variety, each filtration then lies in the big cell centred at the other. Any two
points of a hermitian symmetric domain are an example. -/
structure IsTransversal (o μ : L) : Prop where
  /-- `o` is a short grading. -/
  left : IsShort o
  /-- `μ` is a short grading. -/
  right : IsShort μ
  /-- The tangent part of `o` meets `F⁰` of `μ` only in zero. -/
  disjoint : Disjoint (tangent o) (filtrationZero μ)
  /-- The tangent part of `μ` meets `F⁰` of `o` only in zero. -/
  disjoint' : Disjoint (tangent μ) (filtrationZero o)

namespace IsTransversal

variable (h : IsTransversal o μ)
include h

/-- For transversal `o` and `μ`, the vector `Z` solves the linear system
`(ad o + 1 + tangentProj μ) Z = -tangentProj μ b` if and only if `Z` lies in the tangent part of `o`
and `b + Z` lies in `F⁰` of `μ`. -/
theorem ad_add_one_add_tangentProj_eq_iff :
    (ad ℂ L o + 1 + tangentProj μ) Z = -tangentProj μ b ↔
      Z ∈ tangent o ∧ b + Z ∈ filtrationZero μ :=
  calc _ ↔ tangentProj μ (b + Z) + (⁅o, Z⁆ + Z) = 0 := by
        simp only [LinearMap.add_apply, LieAlgebra.ad_apply, one_apply_eq_self, map_add]
        grind
    -- The two summands lie in disjoint subspaces.
    _ ↔ tangentProj μ (b + Z) = 0 ∧ ⁅o, Z⁆ + Z = 0 :=
        ⟨Submodule.disjoint_iff_add_eq_zero.1 h.disjoint' (h.right.tangentProj_mem_tangent _)
          (lie_add_mem_filtrationZero o Z), by simp +contextual⟩
    _ ↔ _ := by
        rw [h.right.tangentProj_eq_zero_iff, mem_tangent_iff, add_eq_zero_iff_eq_neg, and_comm]

variable [FiniteDimensional ℂ L]

/-- For transversal `o` and `μ`, the operator that `harishChandraCoord o μ` inverts is
invertible. -/
theorem isUnit_ad_add_one_add_tangentProj : IsUnit (ad ℂ L o + 1 + tangentProj μ) := by
  refine (LinearMap.isUnit_iff_ker_eq_bot _).2 (LinearMap.ker_eq_bot'.2 fun Z zero => ?_)
  obtain ⟨hZ, mem⟩ := (h.ad_add_one_add_tangentProj_eq_iff (b := 0)).1 (by simpa using zero)
  exact h.disjoint.le_bot ⟨hZ, by simpa using mem⟩

/-- For transversal `o` and `μ`, the tangent part of `o` is a complement of `F⁰` of `μ`. -/
theorem isCompl : IsCompl (tangent o) (filtrationZero μ) where
  disjoint := h.disjoint
  codisjoint := Submodule.codisjoint_iff_exists_add_eq.2 fun b => by
    obtain ⟨Z, solves⟩ :=
      ((End.isUnit_iff _).1 h.isUnit_ad_add_one_add_tangentProj).2 (-tangentProj μ b)
    obtain ⟨hZ, mem⟩ := h.ad_add_one_add_tangentProj_eq_iff.1 solves
    exact ⟨-Z, b + Z, neg_mem hZ, mem, by abel⟩

/-- A subspace that `μ` grades has no more tangent vectors at `o` than at `μ`: project along
`F⁰`. -/
theorem finrank_inf_tangent_le (stable : μ ∈ U.normalizer) :
    finrank ℂ ↥(U ⊓ tangent o) ≤ finrank ℂ ↥(U ⊓ tangent μ) :=
  have maps (a) (ha : a ∈ U ⊓ tangent o) : tangentProj μ a ∈ U ⊓ tangent μ :=
    (h.right.map_tangentProj stable).le ⟨a, ha.1, rfl⟩
  LinearMap.finrank_le_finrank_of_injective <| (LinearMap.injective_restrict_iff maps).2 <|
    h.disjoint.mono inf_le_right h.right.ker_tangentProj.le

/-- For transversal `o` and `μ`, the Harish-Chandra coordinate is the only `Z ∈ tangent o` with
`o + Z ∈ filtrationZero μ`. -/
theorem harishChandraCoord_eq_iff :
    harishChandraCoord o μ = Z ↔ Z ∈ tangent o ∧ o + Z ∈ filtrationZero μ := by
  obtain ⟨u, hu⟩ := h.isUnit_ad_add_one_add_tangentProj
  rw [← h.ad_add_one_add_tangentProj_eq_iff, harishChandraCoord, ← hu, Ring.inverse_unit]
  exact (inv_smul_eq_iff (g := u)).trans eq_comm

/-- The same with `o - μ` in place of `o`, as `μ` lies in its own `F⁰`. -/
theorem harishChandraCoord_eq_iff_sub :
    harishChandraCoord o μ = Z ↔ Z ∈ tangent o ∧ o - μ + Z ∈ filtrationZero μ := by
  rw [h.harishChandraCoord_eq_iff, sub_add_eq_add_sub,
    Submodule.sub_mem_iff_left _ (self_mem_filtrationZero μ)]

theorem harishChandraCoord_mem_tangent :
    harishChandraCoord o μ ∈ tangent o := (h.harishChandraCoord_eq_iff.1 rfl).1

theorem add_harishChandraCoord_mem_filtrationZero :
    o + harishChandraCoord o μ ∈ filtrationZero μ := (h.harishChandraCoord_eq_iff.1 rfl).2

/-- Let `o`, `μ` and `o'`, `μ'` be transversal pairs. A linear map `φ` that intertwines `ad o` with
`ad o'` and `ad μ` with `ad μ'`, and takes `o - μ` to `o' - μ'`, takes the coordinate of the first
pair to that of the second. An example is a homomorphism of Lie algebras with `o' = φ o + c` and
`μ' = φ μ + c`, where `c` commutes with the image. -/
theorem harishChandraCoord_map [FiniteDimensional ℂ L'] (φ : L →ₗ[ℂ] L') {o' μ' : L'}
    (h' : IsTransversal o' μ') (left : ∀ a, φ ⁅o, a⁆ = ⁅o', φ a⁆)
    (right : ∀ a, φ ⁅μ, a⁆ = ⁅μ', φ a⁆) (sub : φ (o - μ) = o' - μ') :
    harishChandraCoord o' μ' = φ (harishChandraCoord o μ) := by
  -- The map `φ` preserves both conditions of `harishChandraCoord_eq_iff_sub`.
  obtain ⟨tangent, mem⟩ := h.harishChandraCoord_eq_iff_sub.1 rfl
  rw [h'.harishChandraCoord_eq_iff_sub, ← sub, ← map_add]
  exact ⟨map_mem_tangent left tangent, map_mem_filtrationZero right mem⟩

/-- If `o` normalises the subalgebra `U` and `μ - o` lies in `U`, so does the coordinate. -/
theorem harishChandraCoord_mem_of_sub_mem (hU : U.IsSubalgebra) (left : o ∈ U.normalizer)
    (mem : μ - o ∈ U) : harishChandraCoord o μ ∈ U := by
  -- As `μ` normalises `U` too, the linear system restricts to `U`, where it is still injective and
  -- hence solvable.
  have right : μ ∈ U.normalizer := by simpa using add_mem (hU.le_normalizer mem) left
  have stable (b) (hb : b ∈ U) : (ad ℂ L o + 1 + tangentProj μ) b ∈ U :=
    add_mem (add_mem (left b hb) hb) (tangentProj_mem_of_mem_normalizer right hb)
  have rhs : -tangentProj μ (o - μ) ∈ U :=
    neg_mem (tangentProj_mem_of_mem_normalizer right (sub_mem_comm_iff.1 mem))
  obtain ⟨Z, hZ, solves⟩ := (LinearMap.injOn_iff_surjOn stable).1
    ((End.isUnit_iff _).1 h.isUnit_ad_add_one_add_tangentProj).1.injOn rhs
  rwa [h.harishChandraCoord_eq_iff_sub.2 (h.ad_add_one_add_tangentProj_eq_iff.1 solves)]

/-- **The Harish-Chandra coordinate.** For transversal `o` and `μ`, the short grading
`o + harishChandraCoord o μ` has the same `F⁰` as `μ`. -/
theorem filtrationZero_add_harishChandraCoord :
    filtrationZero (o + harishChandraCoord o μ) = filtrationZero μ := by
  -- The grading `ν` has the tangent part of `o`, so both spaces are complements of this part. It is
  -- enough to show that one contains the other.
  have hZ := h.harishChandraCoord_mem_tangent
  set ν := o + harishChandraCoord o μ
  have spans : Codisjoint (filtrationZero ν) (tangent o) :=
    h.left.tangent_add hZ ▸ (h.left.add_of_mem_tangent hZ).isCompl.codisjoint.symm
  rw [← le_iff_eq_of_codisjoint_of_disjoint spans h.disjoint]
  -- The map `ad ν + 1` kills the tangent part and keeps the subalgebra `F⁰` of `μ`, which contains
  -- `ν`.
  rintro _ ⟨b, rfl⟩
  obtain ⟨t, f, ht, hf, rfl⟩ := Submodule.codisjoint_iff_exists_add_eq.1 h.isCompl.codisjoint b
  rw [map_add, (h.left.tangent_add hZ).ge ht, zero_add]
  exact add_mem (h.right.isSubalgebra_filtrationZero ν
    h.add_harishChandraCoord_mem_filtrationZero f hf) hf

/-- The grading `o + harishChandraCoord o μ` has the tangent part of `o` and the `F⁰` of `μ`. So its
`tangentProj` is the projection onto the first of these complementary spaces along the second. -/
theorem tangentProj_add_harishChandraCoord :
    tangentProj (o + harishChandraCoord o μ) = (tangent o).projection _ h.isCompl := by
  -- Both maps fix the tangent part of `o` and kill `F⁰` of `μ`.
  have hZ := h.harishChandraCoord_mem_tangent
  refine LinearMap.ext_on_codisjoint h.isCompl.codisjoint (fun a ha => ?_) fun a ha => ?_
  · rw [Submodule.projection_apply_of_mem_left _ ha,
      tangentProj_of_mem_tangent ((h.left.tangent_add hZ).ge ha)]
  · rwa [Submodule.projection_apply_of_mem_right _ ha,
      (h.left.add_of_mem_tangent hZ).tangentProj_eq_zero_iff,
      h.filtrationZero_add_harishChandraCoord]

/-- If `o'`, `o` and `μ` are pairwise transversal, then `o'` is transversal to
`o + harishChandraCoord o μ`. -/
theorem add_harishChandraCoord {o' : L} (left : IsTransversal o' o) (right : IsTransversal o' μ) :
    IsTransversal o' (o + harishChandraCoord o μ) where
  left := left.left
  right := h.left.add_of_mem_tangent h.harishChandraCoord_mem_tangent
  disjoint := h.filtrationZero_add_harishChandraCoord ▸ right.disjoint
  disjoint' := h.left.tangent_add h.harishChandraCoord_mem_tangent ▸ left.disjoint'

/-- **Change of centre.** If `o'`, `o` and `μ` are pairwise transversal, then
`o + harishChandraCoord o μ` and `μ` have the same coordinate at `o'`, as they have the same
`F⁰`. -/
theorem harishChandraCoord_add_harishChandraCoord {o' : L} (left : IsTransversal o' o)
    (right : IsTransversal o' μ) :
    harishChandraCoord o' (o + harishChandraCoord o μ) = harishChandraCoord o' μ := by
  rw [(h.add_harishChandraCoord left right).harishChandraCoord_eq_iff,
    h.filtrationZero_add_harishChandraCoord, ← right.harishChandraCoord_eq_iff]

end IsTransversal

/-! ### Slices of a family of gradings -/

variable {P : Type*} (X : Set P) (ν : P → L) (W : Submodule ℂ L) (p : P) {q : P}

/-- Let `ν q`, `q ∈ X`, be a family of gradings, such as the Hodge cocharacters of the points of a
period domain. The subspace `W` is stable at the point `p` of `X` if it is a subalgebra normalised
by `ν p`. -/
structure IsStableAt : Prop where
  /-- The point `p` lies in `X`. -/
  mem : p ∈ X
  /-- `W` is closed under the bracket. -/
  isSubalgebra : W.IsSubalgebra
  /-- The grading of `p` normalises `W`. -/
  lie_mem : ν p ∈ W.normalizer

/-- The slice through `p` in the direction `W` of a family of gradings `ν q`, `q ∈ X`: the points
whose grading differs from that of `p` by a vector of `W`. -/
def sliceOf : Set P := {q ∈ X | ν q - ν p ∈ W}

variable {X ν W p}

/-- A slice is the slice in the same direction through any of its points. -/
theorem slice_eq_of_mem (hq : q ∈ sliceOf X ν W p) : sliceOf X ν W q = sliceOf X ν W p :=
  Set.ext fun r => and_congr_right fun _ => by
    rw [← sub_add_sub_cancel _ (ν q) (ν p), Submodule.add_mem_iff_left _ hq.2]

/-- If `W` is stable at `p`, then it is stable at every point of the slice through `p` in the
direction `W`. -/
theorem IsStableAt.of_mem_slice (hW : IsStableAt X ν W p) (hq : q ∈ sliceOf X ν W p) :
    IsStableAt X ν W q :=
  ⟨hq.1, hW.isSubalgebra, by simpa using add_mem (hW.isSubalgebra.le_normalizer hq.2) hW.lie_mem⟩

end Cocharacter
