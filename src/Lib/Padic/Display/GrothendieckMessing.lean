import Lib.Chevalley.Witt.PerfectLattice
import Lib.Lie.Lattice.StructureConstants
import Lib.Padic.Display.Connection

/-!
# Hodge charts and the theorem of Grothendieck and Messing

This file shows that the deformations of a `p`-adic point correspond to those of its Hodge
filtration. Let `𝔤` be a split Lie algebra over `ℤ`, graded in degrees `-1`, `0`, `1` by a
cocharacter `μ`. A *Hodge chart* is a ring `R` with étale coordinates and a flat bundle of Lie
algebras, in a basis that is numbered like that of `𝔤`. The basis vectors of degree at least `k`
span the step `Fᵏ` of the Hodge filtration, so a matrix preserves filtrations if it is *triangular*
(`triangularMod`). The general fibre of a chart is `𝔤` with this filtration, the Killing form is
perfect, Kodaira–Spencer holds, and small primes are units. Griffiths transversality follows.

A *framed point* is a point `R → A` whose fibre is embedded as a lattice in `(A ⊗ ℚ)ⁿ`, so that its
Hodge filtration is a flag there (`Framed.flag`). It is *standard in* the matrix `f` modulo an ideal
`J` if `f` identifies `𝔤_A` with this Lie lattice and, modulo `J`, the filtration of `μ` with the
Hodge filtration; it is *exactly standard* if this holds with `J = 0`.
Over an algebraically closed field the fibre is *split*, that is, it is `𝔤` with its Hodge
filtration (`isSplitBracket_of_isAlgClosed`). If it is split modulo an ideal for which the
torsion-free ring `A` is complete, then some frame over `A` is exactly standard
(`exists_isStandardIn`).

Let `A` be torsion-free and `J`-adically complete, with `J ^ (p - 2) ⊆ (p)`
(`ConvergentDividedPowers`). A point that is standard in `f` modulo `J` has a parallel transport
modulo `J` that is exactly standard in `f`, so has the flag of `f`
(`IsStandardIn.exists_isParallelTransport`), and a transport is determined by its flag
(`IsStandardIn.eq_of_flag_eq`). Indeed the part of degree `-1` of the horizontal section through
`f μ` vanishes just where the filtrations match, with Jacobian matrix `-1` there, so Newton's method
applies. Parallel transport modulo `p` preserves the lattice `∑ p ^ (-i) Fⁱ`
(`isDisplay_of_isParallelTransport`). `Lib.Padic.Display.Isocrystal` builds on these notions, and
`New.Period.Display.DeRhamBundle` constructs a Hodge chart.

Reference: Bakker, Shankar, Tsimerman, *Integral canonical models of exceptional Shimura varieties*,
2024, Prop. 7.10; Bültel, Pappas, *(G,μ)-displays and Rapoport-Zink spaces*, 2020, Thm 3.5.4, 3.5.7,
Thm 3.5.11; Messing, 1972.
-/

open Matrix ChevalleyLattice

noncomputable section

variable {n dim p : ℕ} {R A F B E : Type} [CommRing R] [CommRing A] [CommRing F] [Algebra A F]
  [Algebra ℚ F] [IsRationalization A F] [CommRing B] [CommRing E] [Algebra B E] [Algebra ℚ E]
  [IsRationalization B E] {H : MinusculeChevalleyLattice n dim} {J : Ideal A} {J' : Ideal B}

attribute [local instance] HasUniqueDiv.of_module_rat in
open MvPowerSeries polydiscRing in
/-- **A flat frame gives a fundamental solution that keeps the bracket.** Let `p` be odd and `R` a
`ℤ_(p)`-algebra. Let the partial derivatives extend to commuting derivations `δ` of a `ℚ`-algebra
`F ⊇ R`, and let `g` be an invertible solution of `δ g = ω g` that takes the structure constants of
a Lie lattice `L` to a table `c` over `R`. Then there is a fundamental solution `Z`, and it takes
`c(t)` to `c(t + X)`. -/
theorem EtaleChart.exists_isFundamental (a : EtaleChart dim R) [Fact p.Prime] (odd : p ≠ 2)
    (units : ∀ d : ℕ, ¬p ∣ d → IsUnit (d : R)) {j : R →+* F}
    (injective : Function.Injective j) {K : Type} [CommRing K] [Algebra K F]
    {δ : Fin dim → Derivation K F F} (comm : Derivation.IsCommuting δ)
    (dual : ∀ k l, δ k (j (a.coord l)) = if k = l then 1 else 0)
    {ω : Fin dim → Matrix (Fin n) (Fin n) R} {g : GL (Fin n) F}
    (solves : ∀ i, g.1.map (δ i) = (ω i).map j * g.1)
    {L : LieLattice n} {c : StructureConstants n R} (lie : g • L.table F = c.map j) :
    ∃ Z : GL (Fin n) (polydiscRing p _ R), a.IsFundamental ω Z ∧
      Z • c.map (algebraMap R _) = c.map (a.expansion p) := by
  -- Extend the Taylor expansion to `τ`. Then `G = τ(g) g⁻¹` starts with `1` and solves `∂ G = Ω G`,
  -- where `Ω = ω(t + X)`.
  let τ := (comm.taylorHom (.id K F)).toRingHom
  have origin (x) : constantCoeff (τ x) = x := Derivation.constantCoeff_taylor ..
  have derivative : ∀ i x, pderiv i (τ x) = τ (δ i x) := comm.pderiv_taylor _
  have restriction : τ.comp j = a.taylor j := a.taylorHom_comp comm dual
  let G := g.map τ * (g.map C)⁻¹
  have start : G.map constantCoeff = 1 := by
    simp [G, mul_inv_eq_one, GeneralLinearGroup.ext_iff, origin]
  have system (i) : G.1.map (pderiv i) = (ω i).map (a.taylor j) * G.1 := by
    have series : (g.1.map τ).map (pderiv i) = (ω i).map (a.taylor j) * g.1.map τ := by
      simpa [Function.comp_def, derivative, ← restriction] using congr(($(solves i)).map τ)
    simpa [G, ← map_inv, -coe_units_inv] using map_pderiv_mul_map_C series g⁻¹.1
  -- So `G` comes from a matrix `Z` on the polydisc, and the equation descends from `F` to `R ⊗ ℚ`.
  let J := (MvPowerSeries.map j.rationalize).comp (polydiscRing p (Fin dim) R).val.toRingHom
  have descent := MvPowerSeries.map_injective (σ := Fin dim) (j.rationalize_injective injective)
  obtain ⟨Z, series, linear⟩ := exists_fundamentalSolution odd units injective
    (Ω := fun i ↦ (ω i).map (a.taylor (.id R))) congr(($start).1) system
  have matrix : Z.map J = G := GeneralLinearGroup.ext series
  have point : J.comp (a.expansion p) = a.taylor j :=
    RingHom.ext fun _ ↦ ext fun _ ↦ j.rationalize_algebraMap _
  have fundamental : a.IsFundamental ω Z :=
    { sub_sum_mem := by simpa using linear
      solves i k l := descent <| by
        simpa [← series, ← point, J, pderiv_map, Matrix.mul_apply] using congr($(system i) k l) }
  -- As a series `Z` is `τ(g) g⁻¹`, and `g` takes constants to the table.
  refine ⟨Z, fundamental, StructureConstants.map_injective (f := J)
    (descent.comp Subtype.val_injective) ?_⟩
  have constants : J.comp (algebraMap R _) = C.comp j := RingHom.ext (by simp [J])
  simp only [StructureConstants.map_smul, StructureConstants.map_map, constants, point, matrix]
  simp [G, ← restriction, ← StructureConstants.map_map, ← lie,
    StructureConstants.map_smul, mul_smul]

namespace MinusculeChevalleyLattice

variable (H p R) in
/-- A *Hodge chart*: a flat bundle of Lie algebras on a ring with étale coordinates, given in a
basis that is numbered like that of `𝔤`. The basis vectors of degree at least `k` span the step `Fᵏ`
of the Hodge filtration, and those of degree `-1` correspond to the partial derivatives. The model
is the adjoint de Rham bundle on an affine open part of a Shimura variety: its flat sections are
vector fields, and `Fᵏ` consists of those that vanish to the order `k + 1`. -/
structure Chart extends FlatChart n dim p R where
  /-- The structure constants of the Lie bracket in the basis of the bundle. -/
  table : StructureConstants n R
  /-- Every positive integer up to the characteristic bound of `H` is a unit of `R`. -/
  isLargeCharacteristic : H.IsLargeCharacteristic R
  /-- The Killing form is perfect. -/
  isUnit_killing : IsUnit table.killing
  /-- The bracket is horizontal: parallel transport keeps it. -/
  smul_table :
    fundamental • table.map (algebraMap R _) = table.map (toEtaleChart.expansion p)
  /-- The general fibre is `𝔤` with its Hodge filtration: so is the fibre at some embedding of `R`
  in `ℂ`. -/
  exists_injective_isSplitBracket :
    ∃ x : R →+* ℂ, Function.Injective x ∧ H.IsSplitBracket (table.map x)
  /-- Kodaira–Spencer: on `F⁰` and modulo `F⁰`, the bracket with the `s`-th basis vector of degree
  `-1` is the covariant derivative `∂ s - ω s`. -/
  table_add_form (s i j) : -1 < H.degree H.μ j →
    table (H.tangentRoot s) (H.tangentRoot i) j + form s (H.tangentRoot i) j = 0

namespace Chart

variable {a : H.Chart p R} {x : R →+* A} {g g' : GL (Fin n) A}

variable (a x) in
/-- The Killing form of every fibre is perfect. -/
theorem isUnit_killing_map : IsUnit (a.table.map x).killing :=
  a.table.killing_map x ▸ a.isUnit_killing.map x.mapMatrix

variable (a x) in
/-- The bracket of every fibre is filtered, as that of the general fibre is. -/
theorem isFilteredBracket_map : H.IsFilteredBracket (a.table.map x) := fun k i j lt ↦ by
  obtain ⟨x₀, injective, split⟩ := a.exists_injective_isSplitBracket
  have zero : a.table k i j = 0 := (map_eq_zero_iff x₀ injective).1 (split.isFilteredBracket lt)
  simp [StructureConstants.map, zero]

variable (a) in
/-- **Specialisation.** At a point over an algebraically closed field the fibre is `𝔤` with its
Hodge filtration, as it is at the general point. -/
theorem isSplitBracket_of_isAlgClosed {K : Type} [Field K] [IsAlgClosed K] (x : R →+* K) :
    H.IsSplitBracket (a.table.map x) := by
  -- Both points are values of a point `ψ` over a valuation ring of `ℂ`, where the fibre is split.
  obtain ⟨x₀, injective, split⟩ := a.exists_injective_isSplitBracket
  obtain ⟨V, ψ, π, -, rfl, rfl⟩ := x₀.exists_valuationSubring_comp_eq x
    (by simp +contextual [map_eq_zero_iff x₀ injective])
  obtain ⟨Q, upper, lie⟩ : H.IsSplitBracket (a.table.map ψ) :=
    .of_map_subtype split (a.isLargeCharacteristic.map ψ) (a.isUnit_killing_map ψ)
  exact ⟨Q.map π, map_mem_triangularMod bot_le upper,
    by simpa [StructureConstants.map_smul] using! congr(($lie).map π)⟩

variable (a) in
/-- The same holds at a point over a valuation ring of an algebraically closed field. -/
theorem isSplitBracket_valuationSubring {K : Type} [Field K] [IsAlgClosed K]
    {V : ValuationSubring K} (x : R →+* V) : H.IsSplitBracket (a.table.map x) :=
  .of_map_subtype (a.isSplitBracket_of_isAlgClosed (V.subtype.comp x))
    (a.isLargeCharacteristic.map x) (a.isUnit_killing_map x)

variable (a) in
/-- **Griffiths transversality**: the connection lowers the degree by at most one, as the bracket
with a vector of degree `-1` does. -/
theorem form_eq_zero (s) {i j} (lt : H.degree H.μ i + 1 < H.degree H.μ j) : a.form s i j = 0 := by
  obtain ⟨⟨i, rfl⟩, one⟩ : i ∈ Set.range H.tangentRoot ∧ H.degree H.μ j = 1 := by
    grind [mem_range_tangentRoot, H.degree_cases i, H.degree_cases j]
  -- By Kodaira–Spencer the entry is minus a structure constant. That is zero, as the bracket of
  -- any vector with `F¹` lies in `F⁰`.
  have zero : a.table (H.tangentRoot s) (H.tangentRoot i) j = 0 :=
    a.isFilteredBracket_map (.id R) (by simp [one])
  simpa [zero] using a.table_add_form s i j (by omega)

/-- Let `g` be an isomorphism of Lie algebras from `𝔤_A` to the fibre at `x` that is triangular
modulo `J`. Modulo `J` and `F⁰`, the connection form `ω s` takes `g μ` to
minus the `s`-th basis vector of degree `-1`. So the vector field of the flat section through `g μ`
has the Jacobian matrix `-1` modulo `J`. -/
theorem form_mulVec_coweight_add_mem (lie : g • H.table A = a.table.map x)
    (near : g ∈ H.triangularMod H.μ J) (s i) :
    ((a.form s).map x *ᵥ g.1 *ᵥ H.coweight A H.μ) (H.tangentRoot i) +
      (1 : Matrix _ _ A) s i ∈ J := by
  -- Let `g w` be this vector. As `g μ` lies in `F⁰` modulo `J`, Kodaira–Spencer says that `ω s`
  -- takes it to `-g ⁅w, μ⁆`. The bracket `⁅w, μ⁆` has the same part of degree `-1` as `w`.
  set μ := H.coweight A H.μ
  obtain ⟨w, eq⟩ := mulVec_surjective_iff_isUnit.2 g.isUnit (Pi.single (H.tangentRoot s) 1)
  have sum : (g.1 *ᵥ ⁅w, μ⁆ + (a.form s).map x *ᵥ g.1 *ᵥ μ) (H.tangentRoot i) ∈ J := by
    rw [← ad_mulVec, mulVec_mulVec, ← H.adjoint_table, (H.table A).mul_adjoint w lie,
      ← mulVec_mulVec, ← add_mulVec, eq, StructureConstants.adjoint_single]
    refine dotProduct_mem (fun j nonneg ↦ ?_) (translationPart_mem near)
    simp [StructureConstants.map, ← map_add, a.table_add_form s i j nonneg]
  have error : (g.1 *ᵥ (⁅w, μ⁆ - w)) (H.tangentRoot i) ∈ J :=
    dotProduct_mem (by simpa using near (H.tangentRoot i)) (by simp [μ, lie_coweight_apply])
  simpa [mulVec_sub, eq, Pi.single_apply, Matrix.one_apply, eq_comm] using sub_mem sum error

/-! ### The lattice and the filtration of a framed point -/

variable {y y' : Framed n R A} {f f' k : GL (Fin n) F} {π : A →+* B}

variable (a y) in
/-- The structure constants of the Lie bracket on `Fⁿ` that the frame of `y` transports from the
fibre. -/
abbrev bracket : StructureConstants n F := y.h • a.table.map ((algebraMap A F).comp y.x)

variable (π) in
/-- The bracket of a framed point commutes with base change. -/
theorem bracket_map : a.bracket (y.map π) = (a.bracket y).map π.rationalize := by
  have point : (algebraMap B E).comp (π.comp y.x) =
      π.rationalize.comp ((algebraMap A F).comp y.x) :=
    RingHom.ext (by simp)
  simp [bracket, StructureConstants.map_smul, StructureConstants.map_map, point]

variable (y H) in
/-- The *Hodge filtration* of the framed point `y`: the flag in `Fⁿ` to which the frame carries the
Hodge filtration of the fibre. A flag is a matrix up to triangular matrices (`Flag`), and this one
is the class of the frame `y.h`: its step `Fᵏ` is spanned by the columns of degree at least `k`. -/
abbrev _root_.Framed.flag : H.Flag F := y.h

variable (a y f) in
/-- The framed point `y` is *standard in the frame `f`* modulo `J`, by default modulo `p`: `f` is an
isomorphism of Lie algebras from `𝔤_A` onto the lattice of `y`, which is the image of the fibre `Aⁿ`
under `y.h`, and modulo `J` it takes the filtration of `μ` to the Hodge filtration. The model is a
Dieudonné module with its Hodge filtration inside a fixed isocrystal. -/
structure IsStandardIn (J : Ideal A := .span {(p : A)}) : Prop where
  /-- The matrix `f` takes the bracket of `𝔤_F` to that of `y`. -/
  smul_table : f • H.table F = a.bracket y
  /-- The isomorphism from `𝔤_F` to the fibre is integral, and triangular modulo `J`. -/
  mem : y.h⁻¹ * f ∈ (H.triangularMod H.μ J).mapRat

namespace IsStandardIn

variable (h : a.IsStandardIn y f J)
include h

/-- The frame of the point and `f` may be multiplied by the same matrix. -/
theorem smul (k : GL (Fin n) F) : a.IsStandardIn (k • y) (k * f) J :=
  ⟨by simp [bracket, mul_smul, h.smul_table], by simpa [mul_assoc] using h.mem⟩

/-- Let `y` be standard in `f`. Then `f'` takes the bracket of `𝔤_F` to that of `y` if and only if
`f'⁻¹ * f` is an automorphism of `𝔤_F`. -/
theorem inv_mul_mem_autGroup_iff : f'⁻¹ * f ∈ H.autGroup F ↔ f' • H.table F = a.bracket y := by
  rw [← LieLattice.smul_table_eq_iff, mul_smul, inv_smul_eq_iff, h.smul_table, eq_comm]

/-- Over a torsion-free ring `A`, the map from `𝔤_F` to the fibre comes from an isomorphism `g` of
Lie algebras over `A` that is triangular modulo `J`. -/
theorem exists_smul_eq [IsAddTorsionFree A] : ∃ g ∈ H.triangularMod H.μ J,
    g.rationalize = y.h⁻¹ * f ∧ g • H.table A = a.table.map y.x :=
  h.mem.imp fun _ ⟨near, eq⟩ ↦ ⟨near, eq, StructureConstants.map_injective
    (IsRationalization.injective A (F := F)) <| by
      simp [StructureConstants.map_smul, StructureConstants.map_map, eq, mul_smul, h.smul_table]⟩

omit h in
/-- Conversely, `y` is standard in `f` if the map from `𝔤_F` to the fibre comes from an isomorphism
`g` of Lie algebras over `A` that is triangular modulo `J`. -/
theorem of_smul_eq (lie : g • H.table A = a.table.map y.x) (near : g ∈ H.triangularMod H.μ J)
    (eq : g.rationalize = y.h⁻¹ * f) : a.IsStandardIn y f J where
  smul_table := by
    rw [← inv_smul_eq_iff, ← mul_smul, ← eq]
    simpa [StructureConstants.map_smul] using! congr(($lie).map (algebraMap A F))
  mem := ⟨g, near, eq⟩

theorem mono {I : Ideal A} (le : J ≤ I) : a.IsStandardIn y f I :=
  ⟨h.smul_table, Subgroup.map_mono (fun _ ↦ map_mem_triangularMod (f := .id A) le) h.mem⟩

/-- Being standard modulo `J` is preserved by base change along `π`, modulo any ideal that contains
`π(J)`. -/
theorem map (le : J ≤ J'.comap π) : a.IsStandardIn (y.map π) (f.map π.rationalize) J' :=
  ⟨by rw [bracket_map, ← h.smul_table, StructureConstants.map_smul, H.map_table],
    by simpa using Subgroup.map_mem_rationalize (fun _ ↦ map_mem_triangularMod le) h.mem⟩

omit h in
/-- A frame in which a point is exactly standard gives its Hodge filtration. -/
theorem flag_eq (h : a.IsStandardIn y f ⊥) : y.flag H = f :=
  QuotientGroup.eq.2 (h.mem.elim fun _ ⟨mem, eq⟩ ↦ eq ▸ map_mem_triangularMod bot_le mem)

/-- A point that is standard in `f` modulo `J` is so in `f * k`, for every automorphism `k` of `𝔤_A`
that preserves the filtration modulo `J`. -/
theorem mul (hk : k ∈ H.parahoric J) : a.IsStandardIn y (f * k) J :=
  have ⟨g, hg, eq⟩ := hk
  ⟨h.inv_mul_mem_autGroup_iff.1 (by simpa [← eq] using LieLattice.map_mem_autGroup _ hg.1),
    mul_assoc _ f k ▸ mul_mem h.mem ⟨g, hg.2, eq⟩⟩

variable [IsAddTorsionFree A]

/-- Let `y` be standard in `f` modulo `J`. It is standard in `f'` modulo `J` if and only if
`f'⁻¹ * f` comes from an automorphism of `𝔤_A` that preserves the filtration modulo `J`. -/
theorem inv_mul_mem_iff : f'⁻¹ * f ∈ H.parahoric J ↔ a.IsStandardIn y f' J :=
  ⟨fun mem ↦ by simpa using h.mul (inv_mem mem), fun h' ↦ mem_mapRat_inf_iff.2
    ⟨h.inv_mul_mem_autGroup_iff.2 h'.smul_table,
      by simpa [mul_assoc] using mul_mem (inv_mem h'.mem) h.mem⟩⟩

/-- If `f` gives the lattice of `y` and its Hodge filtration, then `y` is exactly standard in
`f`. -/
theorem of_flag_eq (same : y.flag H = f) : a.IsStandardIn y f ⊥ :=
  ⟨h.smul_table, h.mem.imp fun _ ⟨_, eq⟩ ↦ ⟨fun i j lt ↦ IsRationalization.injective A (F := F)
    (by simpa [← eq] using QuotientGroup.eq.1 same i j lt), eq⟩⟩

variable (le : J ≤ Ring.jacobson A)
include le

/-- **A small translation corrects the filtration.** Let `f` identify `𝔤_A` with the lattice of `y`
and the filtrations modulo an ideal `J` inside the Jacobson radical (`IsStandardIn`). Then `f exp Z`
identifies the filtrations exactly, for some vector `Z` of degree `-1` with entries in `J`. -/
theorem exists_mul_translation :
    ∃ Z, (∀ i, Z i ∈ J) ∧ a.IsStandardIn y (f * (H.translation Z).rationalize) ⊥ := by
  -- Some `g exp Z` is triangular. So `exp Z` is triangular modulo `J`, like `g`.
  obtain ⟨g, near, eq, lie⟩ := h.exists_smul_eq
  have large : H.IsLargeCharacteristic A := a.isLargeCharacteristic.map y.x
  have filtered : H.IsFilteredBracket (g • H.table A) := lie ▸ a.isFilteredBracket_map y.x
  obtain ⟨Z, upper : g * H.translation Z ∈ H.triangularMod H.μ ⊥⟩ :=
    filtered.exists_mul_translation_mem large (isUnit_hasseInvariant_of_mem_triangularMod le near)
  have triangular : H.translation Z ∈ H.triangularMod H.μ J :=
    (mul_mem_cancel_left near).1 (map_mem_triangularMod (f := .id A) bot_le upper)
  have quotient : H.translation Z ∈ H.parabolic A H.μ J :=
    ⟨translation_mem_parabolic_neg.1, triangular⟩
  have standard : a.IsStandardIn y (f * (H.translation Z).rationalize) J := h.mul ⟨_, quotient, rfl⟩
  exact ⟨Z, (translation_mem_filtered_iff large).1 quotient, standard.smul_table,
    g * H.translation Z, upper, by simp [eq, mul_assoc]⟩

/-- Let `y` be standard in `f` modulo an ideal `J` inside the Jacobson radical. Then it is standard
in `f * k` modulo `0`, for some automorphism `k` of `𝔤_A` that preserves the filtration modulo
`J`. -/
theorem exists_mul : ∃ k ∈ H.parahoric J, a.IsStandardIn y (f * k) ⊥ :=
  have ⟨_, small, exact⟩ := h.exists_mul_translation le
  ⟨_, ⟨_, (translation_mem_filtered_iff (a.isLargeCharacteristic.map y.x)).2 small, rfl⟩, exact⟩

end IsStandardIn

variable (a x) in
/-- **Standard frames.** Let `A` be torsion-free and complete for the kernel of a map `π` onto `B`,
and `x` a point over `A`. If the fibre over `B` is `𝔤` with its Hodge filtration, then some basis
`h` identifies the fibre over `A` with `𝔤_A` and its Hodge filtration (`IsStandardIn`). -/
theorem exists_isStandardIn [IsAddTorsionFree A] (onto : Function.Surjective π)
    [IsAdicComplete (RingHom.ker π) A] (split : H.IsSplitBracket (a.table.map (π.comp x))) :
    ∃ h : GL _ F, a.IsStandardIn ⟨x, h⟩ 1 ⊥ := by
  -- Semisimple Lie algebras are rigid, so the isomorphism `Q` over `B` lifts to some `u`. A small
  -- automorphism `k` then corrects the filtration.
  obtain ⟨Q, upper, lie⟩ := split
  obtain ⟨_, injective, _, -, general⟩ := a.exists_injective_isSplitBracket
  obtain ⟨u, table : u • a.table.map x = H.table A, rfl⟩ := LieLattice.exists_smul_eq_table
    (a.isLargeCharacteristic.map x).isUnit_killing
    (LieLattice.jacobi_of_smul_eq_table injective general x) onto lie
  have standard : a.IsStandardIn ⟨x, u.rationalize⟩ (1 : GL _ F) (RingHom.ker π) :=
    .of_smul_eq (inv_smul_eq_iff.2 table.symm) (inv_mem upper) (by simp)
  obtain ⟨k, -, exact⟩ := standard.exists_mul (IsAdicComplete.le_jacobson _)
  exact ⟨k⁻¹ * u.rationalize, by simpa using! exact.smul k⁻¹⟩

/-! ### Parallel transport and the Hodge filtration -/

open FlatChart

/-- Parallel framed points give the same Lie bracket on `Fⁿ`. -/
theorem bracket_eq (parallel : a.IsParallelTransport y y' J) : a.bracket y' = a.bracket y := by
  -- The value `u(Z)` of the fundamental solution takes one table to the other, and the frames
  -- differ by its inverse.
  obtain ⟨u, -, start, rfl⟩ := parallel
  have integral : a.fundamental.map u • a.table.map y.x = a.table.map (u.comp (a.expansion p)) := by
    simpa only [← start, StructureConstants.map_smul] using! congr(($a.smul_table).map u)
  simp [bracket, ← StructureConstants.map_map, ← integral, StructureConstants.map_smul, mul_smul]

namespace IsStandardIn

variable (parallel : a.IsParallelTransport y y' J)

/-- If `y` is standard in `f` modulo `I`, so is every point that is parallel to `y` modulo an ideal
`J ≤ I`. -/
theorem of_isParallelTransport {I : Ideal A} (h : a.IsStandardIn y f I)
    (parallel : a.IsParallelTransport y y' J)
    (le : J ≤ I := by first | exact le_rfl | exact le_top) : a.IsStandardIn y' f I := by
  -- The bracket is constant, and the transport `T` is one modulo `I`.
  obtain ⟨T, T_eq, law⟩ := parallel.exists_sub_sum_mem
  have near : T ∈ H.triangularMod H.μ I := mem_triangularMod_of_sub_one_mem fun i j ↦ le (law i j).1
  exact ⟨h.smul_table.trans (bracket_eq parallel).symm,
    Subgroup.inv_mul_mem_trans ⟨T, near, T_eq⟩ h.mem⟩

variable [IsAddTorsionFree A]

/-- The transport `k` between two points that are standard in the frames `f` and `f'` matches the
lattices of these frames, and their filtrations modulo `J`. -/
theorem mem_of_isParallelTransport (h : a.IsStandardIn y f J) (h' : a.IsStandardIn y' f' J) {k}
    (parallel : a.IsParallelTransport y (k • y') J) : f⁻¹ * (k * f') ∈ H.parahoric J :=
  (inv_mul_mem_iff (h'.smul k)).2 (h.of_isParallelTransport parallel)

include parallel in
/-- **The estimate for Newton's method.** Let `y` and `y'` be parallel modulo `J`, let `g` and `g'`
be the isomorphisms from `𝔤_A` to their fibres that one frame `f` gives, and let `g` preserve the
filtrations modulo `J`. Write `V` and `V'` for the coordinates of degree `-1` of the images of the
Hodge coweight `μ` under `g` and `g'`, and `ε` for the difference of the coordinates of the points.
If `ε` lies in an ideal `I'`, then `V' - V ≡ -ε` modulo `I' J`. -/
theorem newton_estimate (lie : g • H.table A = a.table.map y.x) (near : g ∈ H.triangularMod H.μ J)
    (eq : g.rationalize = y.h⁻¹ * f) (eq' : g'.rationalize = y'.h⁻¹ * f) {I' : Ideal A}
    (mem : ∀ s, y'.x (a.coord s) - y.x (a.coord s) ∈ I') (i) :
    H.translationPart g' i - H.translationPart g i +
      (y'.x (a.coord i) - y.x (a.coord i)) ∈ I' * J := by
  -- The points are parallel modulo `I' ⊓ J`. The transport `T ≡ 1 + ∑ ε s • ω s` modulo the square
  -- of this ideal takes `v = g μ` to `g' μ`.
  have both : a.IsParallelTransport y y' (I' ⊓ J) :=
    parallel.of_sub_mem fun s ↦ ⟨mem s, parallel.eqModIdeal _⟩
  obtain ⟨T, T_eq, law⟩ := both.exists_sub_sum_mem
  obtain rfl : g' = T * g :=
    GeneralLinearGroup.rationalize_injective (by simp [eq, eq', T_eq, mul_assoc])
  let ε (s) := y'.x (a.coord s) - y.x (a.coord s)
  let v := g.1 *ᵥ H.coweight A H.μ
  let error := ((T.1 - 1 - ∑ s, ε s • (a.form s).map y.x) *ᵥ v) (H.tangentRoot i)
  let slope (s) := ((a.form s).map y.x *ᵥ v) (H.tangentRoot i) + (1 : Matrix _ _ A) s i
  have sum : H.translationPart (T * g) i - H.translationPart g i + ε i =
      error + ∑ s, ε s * slope s := by
    simp [translationPart, error, slope, v, sub_mulVec, sum_mulVec, smul_mulVec, mul_add,
      Finset.sum_add_distrib, Matrix.one_apply, ← add_assoc, ← mulVec_mulVec]
  have square : (I' ⊓ J) ^ 2 ≤ I' * J := (sq _).trans_le (Ideal.mul_mono inf_le_left inf_le_right)
  have error_mem : error ∈ I' * J :=
    Ideal.sum_mem _ (t := .univ) fun k _ ↦ Ideal.mul_mem_right _ _ (square (law _ k).2)
  have slope_mem (s) : slope s ∈ J := form_mulVec_coweight_add_mem lie near s i
  rw [sum]
  exact add_mem error_mem (Ideal.sum_mem _ fun s _ ↦ Ideal.mul_mem_mul (mem s) (slope_mem s))

variable [IsAdicComplete J A]

/-- **Grothendieck–Messing, uniqueness.** Let `A` be torsion-free and `J`-adically complete. Let
some frame `f` give the lattice of the framed point `y` and its Hodge filtration modulo `J`
(`IsStandardIn`), and let `y'` be parallel to `y` modulo `J`. If the two points have the same Hodge
filtration, then `y' = y`. -/
theorem eq_of_flag_eq (h : a.IsStandardIn y f J) (parallel : a.IsParallelTransport y y' J)
    (same : y'.flag H = y.flag H) : y' = y := by
  -- Both points are exactly standard in a frame `f k` that gives this filtration. So the
  -- isomorphisms `g`, `g'` to the two fibres take `μ` into `F⁰`.
  obtain ⟨k, -, exact : a.IsStandardIn y (f * k) ⊥⟩ := h.exists_mul (IsAdicComplete.le_jacobson J)
  have exact' : a.IsStandardIn y' (f * k) ⊥ :=
    ((exact.mono le_top).of_isParallelTransport parallel).of_flag_eq (same.trans exact.flag_eq)
  obtain ⟨g, upper, eq, lie⟩ := exact.exists_smul_eq
  obtain ⟨g', upper', eq'⟩ := exact'.mem
  have zero {q : GL _ A} (upper : q ∈ H.triangularMod H.μ ⊥) (s) : H.translationPart q s = 0 :=
    translationPart_mem upper s
  -- Newton's estimate `V' - V ≡ -ε`, with `V = V' = 0`, makes the increments `ε` of the coordinates
  -- combinations of themselves with coefficients in `J`. So they are zero.
  let ε (s) := y'.x (a.coord s) - y.x (a.coord s)
  have mem (s) : ε s ∈ J * .span (.range ε) := by
    simpa [zero upper, zero upper', mul_comm] using newton_estimate parallel lie
      (fun i j lt ↦ bot_le (a := J) (upper i j lt)) eq eq' (fun _ ↦ Ideal.mem_span_range_self) s
  exact parallel.eq_of_coord_eq fun s ↦ sub_eq_zero.1 (IsHausdorff.eq_zero_of_mem_mul_span J mem s)

/-- **Grothendieck–Messing, existence.** Let `A` be torsion-free and complete for an ideal `J` with
convergent divided powers, and let `y` be standard in the frame `f` modulo `J`. Then some point that
is parallel to `y` modulo `J` is exactly standard in `f`: its Hodge filtration is the image under
`f` of the filtration of `μ`. -/
theorem exists_isParallelTransport [Fact p.Prime] [ConvergentDividedPowers p J]
    (h : a.IsStandardIn y f J) :
    ∃ y', a.IsParallelTransport y y' J ∧ a.IsStandardIn y' f ⊥ := by
  -- Let `z ε` be the transport by the increment `ε` in `J`, and `g ε` the isomorphism to its fibre.
  choose z moved coords using fun ε : Fin dim →
    J ↦ a.exists_isParallelTransport_add y fun s ↦ (ε s).2
  choose g near eq lie using fun ε ↦ (h.of_isParallelTransport (moved ε)).exists_smul_eq
  -- Newton's step `T` adds the part `V` of degree `-1` of the image of `μ`. It contracts, as
  -- `V' - V ≡ -(ε' - ε)`. At a fixed point `V` is zero, so the filtration is that of `μ`.
  let T (ε i) : J := ⟨H.translationPart (g ε) i, translationPart_mem (near ε) i⟩ + ε i
  have contracts (ε ε') (m : ℕ) (close : ∀ s, (ε' s - ε s).1 ∈ J ^ m) (i) :
      (T ε' i - T ε i).1 ∈ J ^ m * J := by
    simpa [T, coords, add_sub_add_comm] using newton_estimate ((moved ε).of_left (moved ε'))
      (lie ε) (near ε) (eq ε) (eq ε') (by simpa [coords] using close) i
  obtain ⟨ε, fixed⟩ := IsAdicComplete.exists_isFixedPt_ideal contracts
  have zero (i) : H.translationPart (g ε) i = 0 := by simpa [T] using congr($fixed i)
  have filtered : H.IsFilteredBracket (g ε • H.table A) := lie ε ▸ a.isFilteredBracket_map _
  have upper : g ε ∈ H.triangularMod H.μ ⊥ := filtered.mem_triangularMod_of_translationPart_eq_zero
    (a.isLargeCharacteristic.map y.x)
    (isUnit_hasseInvariant_of_mem_triangularMod (IsAdicComplete.le_jacobson J) (near ε))
    (funext zero)
  exact ⟨z ε, moved ε, .of_smul_eq (lie ε) upper (eq ε)⟩

end IsStandardIn

/-! ### The lattice `∑ p ^ (-i) Fⁱ`

It is the image of the fibre under `μ(p)⁻¹`, so a matrix `u` preserves it if `μ(p) u μ(p)⁻¹` is
invertible over `A`. -/

local notation "μₚ" => (H.cocharacterAtPrime p H.μ : GL (Fin n) F)

variable [Fact p.Prime] [IsAddTorsionFree A]

omit [Algebra A F] [IsRationalization A F] in
/-- The determinant of `μ(p)` has square one, as `μ(p)` preserves the Killing form. -/
@[simp] theorem _root_.MinusculeChevalleyLattice.det_cocharacterAtPrime_sq : μₚ.1.det ^ 2 = 1 := by
  have unit : IsUnit (H.killing F).det := (isUnit_iff_isUnit_det _).1
    H.isLargeCharacteristic_of_charZero.isUnit_killing
  have aut : μₚ • H.table F = H.table F :=
    LieLattice.smul_table_eq_iff.2 (cocharacter_mem_gradedAut (Λ := ⊤)).1
  simpa [unit.mul_eq_right] using StructureConstants.det_sq_mul_det_killing aut

/-- **Parallel transport modulo `p` preserves the lattices `∑ p ^ (-i) Fⁱ`**, by Griffiths
transversality: if `y'` is a parallel transport of `y` and the frame of `y'` is a display `U μ(p)`,
the form of a strongly divisible Frobenius matrix, then so is the frame of `y`. -/
theorem isDisplay_of_isParallelTransport (parallel : a.IsParallelTransport y y')
    (display : H.IsDisplay p A y'.h) :
    H.IsDisplay p A y.h := by
  -- The frames differ by the transport `T`. We need that `p ^ d` divides the entries of `T` that
  -- lower the degree by `d`.
  obtain ⟨T, T_eq, law⟩ := parallel.exists_sub_sum_mem
  rw [← mul_eq_of_eq_inv_mul T_eq, display.mul_iff]
  intro i j lt
  have ne : i ≠ j := ne_of_apply_ne _ lt.ne
  obtain one | two : H.degree H.μ j = H.degree H.μ i + 1 ∨ H.degree H.μ j = H.degree H.μ i + 2 := by
    grind [H.degree_cases i, H.degree_cases j]
  · -- For `d = 1`: the transport is `1` modulo `p`.
    simpa [one, ne, Ideal.mem_span_singleton] using (law i j).1
  · -- For `d = 2`: it is `1 + ∑ ε s • ω s` modulo `p ^ 2`, and the `ω s` have no such entries.
    simpa [Ideal.span_singleton_pow, Ideal.mem_span_singleton, Matrix.sum_apply, a.form_eq_zero,
      two, ne] using (law i j).2

end MinusculeChevalleyLattice.Chart
