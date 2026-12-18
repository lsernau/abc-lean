import Lib.Elimination.Tactic
import Lib.Polynomial.Multivariate.TotalDegree
import Lib.Lie.Lattice.Basic
import Lib.Hermitian.Slice.Direction
import Lib.Hermitian.BoundedDomain.Bounds
import Lib.Hermitian.BoundedDomain.CompactForm
import Lib.Hermitian.Slice.Denominator
import Lib.Hermitian.Slice.Basic
import Lib.Hermitian.SymmetricSpace.HodgeBound
import Lib.Definable.Correspond.Basic
import Lib.Growth.Scale
import Lib.Lie.Semisimple.Jordan
import Lib.Lie.Subalgebra.Cartan
import Lib.Lie.Subalgebra.Generated
import Lib.LinearAlgebra.Spectrum.MinimalDegree

/-!
# Regular elements and tori that fix a point

This file sets up the rational tori that fix a point, for a hermitian datum `D` with Lie algebra
`𝔤`. A torus is represented by its Lie algebra, a commutative rational subspace of `𝔤` that commutes
with a point of the domain (`IsTorusAt`); such a subspace need not come from an algebraic torus.
The vectors `z` such that `ad z` is a polynomial in a
matrix `A` form the space `polynomialsIn A`. An element `a` of a subspace `U` is regular in `U` if
`ad a` is semisimple and its minimal polynomial has the largest possible degree. Every point of
`U_ℝ` is near an integral element of largest degree (`exists_isMaxOn_mulVec_near`). If `a` is
regular, then the centraliser of `a` in `U` acts by polynomials in `ad a`
(`IsRegularIn.ad_mem_adjoin`, in `Lib.Lie.Subalgebra.Cartan`). Hence it is a maximal torus of `U` if
`a` fixes a point (`IsRegularIn.isTorusAt`), and each torus acts by polynomials in one grading with
bounded degrees (`IsTorusAt.exists_forall_ad_mem_adjoin`).

`IsSmallWithSpecialBasePoint` says that the base point lies on a rational torus with bounded
generators; it is the hypothesis of `SpecialPoint.FrameAtPoint`. Bounds are values `σ s` of a growth
scale, a fast increasing sequence indexed by the level `s`; a quantity with such a bound is called
small. Over algebraically closed fields, being an injective homomorphism of small Lie lattices is a
small condition (`SizeLE.agree_isHom`).
-/

open Matrix Submodule

noncomputable section

namespace LieLattice

variable {n : ℕ} {L : LieLattice n} {F : Type} [Field F]
  {U : Submodule F (Fin n → F)} {A B : Matrix (Fin n) (Fin n) F}

variable (L A) in
/-- The subspace of the vectors `z` such that `ad z` is a polynomial in the matrix `A`. The maps
`ad z` commute with each other and preserve each subspace that is stable under `A`. It serves to
attach a torus to a semisimple matrix, such as `ad a` or `exp (ad a)` with `a` semisimple. -/
abbrev polynomialsIn : Submodule F (Fin n → F) :=
  (Algebra.adjoin F {A}).toSubmodule.comap (L.ad F)

theorem self_mem_polynomialsIn (a : Fin n → F) : a ∈ L.polynomialsIn (L.ad F a) :=
  Algebra.self_mem_adjoin_singleton F _

theorem polynomialsIn_mono (mem : A ∈ Algebra.adjoin F {B}) :
    L.polynomialsIn A ≤ L.polynomialsIn B := fun _ ↦ (Algebra.adjoin_singleton_le mem ·)

/-- **One grading generates a torus.** Let the field be algebraically closed of characteristic zero
and the Killing form nondegenerate, and let `U` consist of commuting semisimple elements. All of `U`
acts by polynomials in `ad ν`, for a grading `ν` with degrees at most `8 ^ n` that acts by a
polynomial in an `a ∈ U`. -/
theorem IsKilling.exists_forall_ad_mem_adjoin [CharZero F] [IsAlgClosed F] (hL : L.IsKilling)
    (commute : U ≤ U.centralizer)
    (semisimple : ∀ a ∈ U, Module.End.IsSemisimple (L.ad F a).mulVecLin) :
    ∃ ν, L.IsBoundedGrading (8 ^ n) ν ∧ (∃ a ∈ U, ν ∈ L.polynomialsIn (L.ad F a)) ∧
      U ≤ L.polynomialsIn (L.ad F ν) := by
  -- Take a grading that generates the same algebra as a regular element `a`.
  obtain ⟨a, ha, largest⟩ := L.exists_isMaxOn_minpolyDegree U
  have regular : L.IsRegularIn U a := ⟨ha, largest, semisimple a ha⟩
  obtain ⟨ν, graded, eq, -⟩ := hL.exists_isBoundedGrading regular.isSemisimple
  exact ⟨ν, graded, ⟨a, ha, eq.le (self_mem_polynomialsIn ν)⟩, fun z hz ↦
    eq.ge (regular.ad_mem_adjoin ⟨hz, commute ha z hz⟩)⟩

/-- If `a` brackets `U` to zero, so does what acts by a polynomial in `ad a`. -/
theorem polynomialsIn_le_centralizer {a} (ha : a ∈ U.centralizer) :
    L.polynomialsIn (L.ad F a) ≤ U.centralizer :=
  fun _ polynomial b hb ↦ kerAd_le_of_mem_adjoin polynomial (ha b hb)

/-- If `a` normalises `U`, so does what acts by a polynomial in `ad a`. -/
theorem polynomialsIn_le_normalizer {a} (ha : a ∈ U.normalizer) :
    L.polynomialsIn (L.ad F a) ≤ U.normalizer :=
  fun _ polynomial ↦ mulVec_mem_of_mem_adjoin_singleton polynomial ha

/-- A subspace between `U` and its double centraliser has the centraliser of `U`. -/
theorem centralizer_eq_of_le {V} (contains : U ≤ V) (central : V ≤ U.centralizer.centralizer) :
    V.centralizer = U.centralizer :=
  (centralizer_antitone contains).antisymm (le_transporter_comm.1 central)

/-- The centraliser of the double centraliser is the centraliser. -/
theorem centralizer_centralizer_centralizer :
    U.centralizer.centralizer.centralizer = U.centralizer :=
  centralizer_eq_of_le le_centralizer_centralizer le_rfl

end LieLattice

namespace HermitianDatum

variable {n : ℕ} {D : HermitianDatum n} {U : Submodule ℚ (Fin n → ℚ)} {x y : Fin n → ℝ}
  {a : Fin n → ℚ} {σ : GrowthScale} {s : ℕ}

/-! ### Regular elements -/

/-- Let `ad` be the adjoint representation of the Lie algebra `ℚⁿ` of `D`. For a rational `n × n`
matrix `B` and a real vector `r`, some integer vector `c` is within `n² + 1` of `r` in each
coordinate, and the degree of the minimal polynomial of `ad a`, for `a` in the column space of `B`,
is largest at `a = B c`. Rounding `r` costs `1`; avoiding the zeros of a polynomial of degree at
most `n²` costs `n²`. -/
theorem exists_isMaxOn_mulVec_near (B : Matrix (Fin n) (Fin n) ℚ) (r : Fin n → ℝ) :
    ∃ c : Fin n → ℤ, IsMaxOn (minpolyDegree ∘ D.ad ℚ) B.mulVecLin.range (B *ᵥ (↑) ∘ c) ∧
      ‖r - (↑) ∘ c‖ ≤ n ^ 2 + 1 := by
  -- Round the `r j` down, and move on a grid of side `n²` to a point whose degree is at least that
  -- of an element `B x` of largest degree.
  obtain ⟨_, ⟨x, rfl⟩, largest⟩ := D.exists_isMaxOn_minpolyDegree B.mulVecLin.range
  obtain ⟨k, k_le, large⟩ :=
    exists_grid_point_le_minpolyDegree (D.ad ℚ ∘ₗ B.mulVecLin) x fun j => ⌊r j⌋
  refine ⟨fun j ↦ ⌊r j⌋ + k j, isMaxOn_iff.2 fun b hb ↦ le_trans (largest hb) ?_,
    (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j ↦ ?_⟩
  · simpa [Function.comp_def] using large
  · have mem : (k j : ℝ) ∈ Set.Icc 0 (n ^ 2 : ℝ) := ⟨by positivity, mod_cast by simpa using k_le j⟩
    suffices |r j - (⌊r j⌋ + k j)| ≤ n ^ 2 + 1 by simpa
    grind [Int.floor_le (r j), Int.lt_floor_add_one (r j)]

/-- If a rational element `a` commutes with a point of the domain, then `ad a` is semisimple, as `a`
lies in the compact real form there. -/
theorem isSemisimple_ad_of_mem_stabilizer (hx : x ∈ D.domain) (fixes : a ∈ D.stabilizer x) :
    Module.End.IsSemisimple (D.ad ℚ a).mulVecLin := by
  rw [← isSemisimple_map_iff (Rat.castHom ℂ), D.map_ad]
  -- Both the Cartan involution and complex conjugation fix `a`.
  have fixed : D.cartanInvolution x *ᵥ (↑) ∘ a = (↑) ∘ a :=
    D.cartanInvolution_mulVec_of_lie_eq_zero (mem_stabilizer_iff.1 fixes)
  refine D.isSemisimple_ad_of_compactConj_eq (mem_periodPoints hx) (funext fun i ↦ ?_)
  simpa [LieLattice.compactConj, mulVec, dotProduct] using congr(($fixed i : ℂ))

/-! ### Tori -/

variable (D) in
/-- `𝔷` is a rational torus, in the sense of Lie algebras, that fixes the point `x` of the domain:
it is commutative and commutes with `x`. It need not be the Lie algebra of an algebraic torus. An
example is the torus of a CM point, for `𝔤 = 𝔰𝔩₂`. -/
structure IsTorusAt (𝔷 : Submodule ℚ (Fin n → ℚ)) (x : Fin n → ℝ) : Prop where
  /-- The point `x` lies in the domain. -/
  mem : x ∈ D.domain
  /-- The elements of `𝔷` commute with `x`. -/
  le_stabilizer : 𝔷 ≤ D.stabilizer x
  /-- The elements of `𝔷` commute with each other. -/
  le_centralizer : 𝔷 ≤ 𝔷.centralizer

/-- If `U` commutes with `x`, so does its complex span. -/
theorem ofReal_mem_centralizer (le : U ≤ D.stabilizer x) : (↑) ∘ x ∈ U.complexSpan.centralizer :=
  (D.centralizer_piBaseChange ℂ U).ge
    (ofReal_mem_piBaseChange_iff.2 (le_stabilizer_iff.1 le))

/-- The line through a rational vector that commutes with `x` is a torus that fixes `x`. -/
theorem isTorusAt_span (hx : x ∈ D.domain) (fixes : a ∈ D.stabilizer x) : D.IsTorusAt (ℚ ∙ a) x :=
  ⟨hx, by simpa, by simp [mem_centralizer_span_singleton_iff]⟩

/-- A commutative subalgebra is a torus that fixes the points in its real span. -/
theorem isTorusAt_of_mem_realSpan (hx : x ∈ D.domain) (commutative : U ≤ U.centralizer)
    (mem : x ∈ U.realSpan) : D.IsTorusAt U x :=
  ⟨hx, commutative.trans (centralizer_le_stabilizer mem), commutative⟩

namespace IsTorusAt

variable {𝔷 : Submodule ℚ (Fin n → ℚ)} (torus : D.IsTorusAt 𝔷 x)
include torus

/-- The double centraliser of a torus that fixes `x` is a torus that fixes `x`. -/
theorem centralizer_centralizer : D.IsTorusAt 𝔷.centralizer.centralizer x :=
  ⟨torus.mem, centralizer_le_stabilizer (le_stabilizer_iff.1 torus.le_stabilizer),
    centralizer_antitone (centralizer_antitone torus.le_centralizer)⟩

/-- The torus is a subalgebra normalised by `x`. -/
theorem isNormalisedSubalgebra : D.IsNormalisedSubalgebra 𝔷 x :=
  isNormalisedSubalgebra_of_le_stabilizer torus.mem
    (torus.le_centralizer.trans centralizer_le_normalizer) torus.le_stabilizer

/-- The complexified torus is commutative. -/
theorem lie_eq_zero {a b : Fin n → ℂ} (ha : a ∈ 𝔷.complexSpan) (hb : b ∈ 𝔷.complexSpan) :
    ⁅a, b⁆ = 0 :=
  D.lie_eq_zero_of_le_centralizer torus.le_centralizer ha hb

/-- A torus that fixes a point consists of semisimple elements. So it is a Cartan subalgebra of each
`U` in which it is its own centraliser. -/
theorem isCartanIn (maximal : U ⊓ 𝔷.centralizer = 𝔷) : D.IsCartanIn U 𝔷 where
  inf_centralizer := maximal
  isSemisimple _ ha := isSemisimple_ad_of_mem_stabilizer torus.mem (torus.le_stabilizer ha)

/-- The complexified torus consists of semisimple elements. -/
theorem isSemisimple : ∀ a ∈ 𝔷.complexSpan, Module.End.IsSemisimple (D.ad ℂ a).mulVecLin :=
  (torus.isCartanIn (inf_of_le_left torus.le_centralizer)).piBaseChange.isSemisimple

/-- If `x ∈ U_ℝ` and the torus is a Cartan subalgebra of `U`, then `x` lies in its real span. -/
theorem mem_realSpan (cartan : D.IsCartanIn U 𝔷) (mem : x ∈ U.realSpan) : x ∈ 𝔷.realSpan :=
  piBaseChange_mono cartan.inf_centralizer.le
    (piBaseChange_inf.ge ⟨mem, le_stabilizer_iff.1 torus.le_stabilizer⟩)

/-- Let `𝔷` be a torus that fixes `x`. Its double centraliser has a complex point `ν` that is a
grading with degrees at most `8 ^ n` in absolute value, such that `ad z` is a polynomial in `ad ν`
for all `z ∈ 𝔷_ℂ`, and `ν` normalises the same complex subspaces as `𝔷_ℂ`. -/
theorem exists_forall_ad_mem_adjoin : ∃ ν ∈ 𝔷.centralizer.centralizer.complexSpan,
    D.IsBoundedGrading (8 ^ n) ν ∧ 𝔷.complexSpan ≤ D.polynomialsIn (D.ad ℂ ν) ∧
      ∀ W : Submodule ℂ _, 𝔷.complexSpan ≤ W.normalizer ↔ ν ∈ W.normalizer := by
  -- Take `ν` as for any commuting semisimple elements. It acts by a polynomial in some `a ∈ 𝔷_ℂ`,
  -- so it commutes with what `𝔷` commutes with, and keeps what `𝔷` keeps.
  obtain ⟨ν, graded, ⟨a, ha, polynomial⟩, generates⟩ :=
    D.isKilling.exists_forall_ad_mem_adjoin (fun _ ha _ ↦ torus.lie_eq_zero ha) torus.isSemisimple
  simp only [complexSpan, ← D.centralizer_piBaseChange]
  refine ⟨ν, D.polynomialsIn_le_centralizer (le_centralizer_centralizer ha) polynomial, graded,
    generates, fun W ↦ ⟨fun normal ↦ ?_, fun normal ↦ ?_⟩⟩
  · exact D.polynomialsIn_le_normalizer (normal ha) polynomial
  · exact generates.trans (D.polynomialsIn_le_normalizer normal)

end IsTorusAt

/-- Let `a` be regular in `U` and commute with a point `x` of the domain. Then the centraliser of
`a` in `U` is a torus that fixes `x`, and a Cartan subalgebra of `U`. -/
theorem _root_.LieLattice.IsRegularIn.isTorusAt (ha : D.IsRegularIn U a) (hx : x ∈ D.domain)
    (fixes : a ∈ D.stabilizer x) :
    D.IsTorusAt (U ⊓ (ℚ ∙ a).centralizer) x ∧ D.IsCartanIn U (U ⊓ (ℚ ∙ a).centralizer) := by
  -- It has the centraliser of `a`, which contains it and the Mumford–Tate algebra of `x`.
  have kernel : (ℚ ∙ a).centralizer = D.kerAd a :=
    Submodule.ext fun _ ↦ mem_centralizer_span_singleton_iff.trans lie_eq_zero_comm
  have eq : (U ⊓ D.kerAd a).centralizer = D.kerAd a := ha.centralizer_inf_kerAd
  have torus : D.IsTorusAt (U ⊓ D.kerAd a) x :=
    ⟨hx, le_transporter_comm.1 (le_trans fixes eq.ge), inf_le_right.trans eq.ge⟩
  exact kernel ▸ ⟨torus, torus.isCartanIn (by rw [eq])⟩

/-! ### Sizes -/

open Size in
/-- **Being an injective homomorphism is a small condition.** Let the dimensions and the structure
constants of two Lie lattices be at most `σ t`, and let the entries of the matrices `φ` and `φ'`,
over algebraically closed fields, be paired in `Γ`. If both sides of `Γ` satisfy the same integer
equations of size `σ (t + 100)`, then `φ` is an injective homomorphism if and only if `φ'` is
(`Agree`). -/
theorem _root_.LieLattice.SizeLE.agree_isHom {m t : ℕ} {L : LieLattice n} {L' : LieLattice m}
    {K K' : Type} [Field K] [IsAlgClosed K] [Field K'] [IsAlgClosed K'] {Γ : Set (K × K')}
    {φ : Matrix (Fin n) (Fin m) K} {φ' : Matrix (Fin n) (Fin m) K'}
    (size : L.SizeLE (σ t)) (size' : L'.SizeLE (σ t))
    (same : ∀ i j, SameFraction σ Γ 0 (φ i j) (φ' i j)) :
    Agree σ Γ (t + 100) (L'.IsHom L φ ∧ Function.Injective φ.mulVec)
      (L'.IsHom L φ' ∧ Function.Injective φ'.mulVec) := by
  -- The formulas are `∀ i, φ * c' i = (∑ j, φ j i • c j) * φ` and `∀ a b, φ a = φ b → a = b`, where
  -- `c` and `c'` are the matrices of the small structure constants.
  have ⟨dim_le, constants_le⟩ := size
  have ⟨dim_le', constants_le'⟩ := size'
  simp only [LieLattice.isHom_iff_forall_col, LieLattice.ad_eq_sum, Function.Injective]
  corresponds

/-! ### Data with a special base point of bounded size -/

variable (D) in
/-- The datum is *small with special base point*: it has size at most `g`, and its base point lies
on a rational torus spanned by integer vectors with entries at most `g`. The model case is a
quadratic point of small height in the upper half plane. -/
structure IsSmallWithSpecialBasePoint (g : ℕ) : Prop where
  /-- The rank, the structure constants and the norm of the base point are at most `g`. -/
  sizeLE : D.SizeLE g
  /-- The base point lies in the real span of a commutative subalgebra that is spanned by integer
  vectors with entries at most `g`. It need not be maximal. -/
  exists_torus : ∃ U : Submodule ℚ (Fin n → ℚ), U.SpanSizeLE g ∧ U ≤ U.centralizer ∧
    D.base ∈ U.realSpan

namespace IsSmallWithSpecialBasePoint

variable {g g' t : ℕ}

theorem mono (hD : D.IsSmallWithSpecialBasePoint g) (le : g ≤ g') :
    D.IsSmallWithSpecialBasePoint g' :=
  ⟨hD.sizeLE.mono le, hD.exists_torus.imp fun _ => .imp_left (·.mono le)⟩

theorem of_le (hD : D.IsSmallWithSpecialBasePoint (σ s)) (le : s ≤ t) :
    D.IsSmallWithSpecialBasePoint (σ t) :=
  hD.mono (σ.mono le)

/-- A special base point of bounded size stays so under a bounded homomorphism, since the image of
its torus is a torus. Precisely, let `D` have this property with the bound `σ s`, and let
`n ≤ σ.dim s`. Let a Lie homomorphism `α` map the base point to that of a datum `D'` whose Lie
lattice has size at most `σ s`, and let it have integer entries at most `σ s`. Then `D'` has the
property with the bound `σ (s + 2)`. -/
theorem of_isHom (hD : D.IsSmallWithSpecialBasePoint (σ s)) (dim_le : n ≤ σ.dim s) {n'}
    {D' : HermitianDatum n'} (size : D'.toLieLattice.SizeLE (σ s)) {α : Matrix _ _ ℤ}
    (hα : D.IsHom D'.toLieLattice (α.map ((↑) : ℤ → ℚ))) (base_eq : D'.base = α.map (↑) *ᵥ D.base)
    (α_le : ∀ i j, (α i j).natAbs ≤ σ s) : D'.IsSmallWithSpecialBasePoint (σ (s + 2)) := by
  -- The new torus and base point are the images of the old ones, so the entries bound both.
  obtain ⟨U, spanned, commutative, mem⟩ := hD.exists_torus
  have norm_le : ‖D'.base‖ ≤ σ (s + 2) := by
    grw [base_eq, linfty_opNorm_mulVec, linfty_opNorm_le_card_mul (by positivity)
      fun i j ↦ Int.natAbs_le_iff_abs_cast_le.1 (α_le i j)]
    small [hD.sizeLE.norm_base_le]
  let U' := U.map (α.map (↑)).mulVecLin
  have spanned' : U'.SpanSizeLE (σ (s + 2)) := spanned.map (by simpa) α_le
  have commutative' : U' ≤ U'.centralizer := (map_mono commutative).trans hα.map_centralizer_le
  have mem' : D'.base ∈ U'.realSpan :=
    (Submodule.realSpan_map _).ge ⟨_, mem, by simp [base_eq, Function.comp_def]⟩
  exact
    { sizeLE := ⟨size.mono (by small), norm_le⟩
      exists_torus := ⟨U', spanned', commutative', mem'⟩ }

end IsSmallWithSpecialBasePoint

end HermitianDatum
