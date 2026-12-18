import Lib.Automorphic.Tower.Hecke

/-!
# Symmetries of a congruence tower

This file studies the group of the Hecke and Galois actions on modular forms of all levels. Let
`X` be a hermitian symmetric domain, `G(ℚ) ⊆ GL_n(ℚ)` the rational automorphisms of the Lie algebra
`𝔤` that preserve it, `𝒜` the closure of `G(ℚ)` in `GL_n(𝔸_f)` and `R ⊇ ℚ̄` the graded ring of
forms, on which `𝒜` acts. A *canonical* congruence tower `T` (`CongruenceTower.IsCanonical`)
imitates the canonical model of a Shimura variety: a projective model of `Γ(M) \ X` over `ℚ(ζ)` by
forms `θ_i`, such that `Aut (ℂ / ℚ(ζ))` moves level structures through automorphisms of `R`.

A *symmetry* (`IsPrincipal.IsSymmetry`) is an automorphism of `R` that fixes `ζ` and permutes the
translates of `θ` by `𝒜`, with the matrix by which it acts on level structures. Those that fix the
`θ_i` (matrix `≡ 1` modulo `M`) form the *deck group*, studied in
`Lib.Automorphic.Tower.Deck`. Main result: every symmetry lies in `G(ℚ)` times the deck group, by
density of `G(ℚ)` in `𝒜` (`Symmetry.exists_eq_hecke_mul_deckGroup`).

Reference: Milne, Canonical models of (mixed) Shimura varieties and automorphic vector bundles,
1990, II §6; Milne, Shih, Automorphism groups of Shimura varieties and reciprocity laws, 1981 (cited
there).
-/

open Matrix FiniteAdele HermitianDatum.Model.IsPrincipal.Symmetry

noncomputable section

namespace HermitianDatum.CongruenceTower

variable {n p : ℕ} {D : HermitianDatum n} (T : D.CongruenceTower) [h : T.IsCanonical]

theorem weight_pos : 0 < T.weight := h.pos

/-! ### The group of symmetries -/

/-- A symmetry of the congruence tower: an automorphism of the ring of forms of all levels that
fixes `ζ` and permutes the Hecke translates of `θ`, with its adelic matrix
(`Model.IsPrincipal.IsSymmetry`). -/
abbrev Symmetry : Type := h.isPrincipal.Symmetry T.zeta

variable {T} {j N : ℕ} {F : T.formRing} {ψ ψ' κ : T.Symmetry}
  {l : ℕ} [prime : Fact l.Prime] [Fact p.Prime]

namespace Symmetry

variable (l) in
/-- The `l`-adic component of the adelic matrix of a symmetry. -/
def component : T.Symmetry →* GL (Fin n) ℚ_[l] := (localPart l).comp adelicMatrix

variable (T p) in
/-- The prime-to-`p` Hecke group: the adelic matrices of all symmetries with the component at `p`
replaced by `1`. It plays the part of `G(𝔸_f^p)`. -/
def _root_.HermitianDatum.CongruenceTower.primeToPHeckeGroup : Subgroup (GL (Fin n) FiniteAdele) :=
  ((FiniteAdele.away p).comp (adelicMatrix : T.Symmetry →* _)).range

variable (p) in
/-- The component away from `p` of a symmetry, as an element of the prime-to-`p` Hecke group. -/
def away : T.Symmetry →* T.primeToPHeckeGroup p := MonoidHom.rangeRestrict _

variable (T l) in
/-- The symmetries of base level at `l`: the `l`-adic component and its inverse are integral, and it
is `≡ 1` modulo the level `M` of the lowest model. This is the condition at `l` for lying in the
deck group. -/
def _root_.HermitianDatum.CongruenceTower.integralGroup : Subgroup T.Symmetry :=
  (padicCongruenceSubgroup l T.M).comap (component l)

variable (T p) in
/-- The symmetries whose component away from `p` lies in `T.K`, that is, those of base level at
every prime `l ≠ p` (`mem_integralAwayGroup_iff`): the Hecke correspondences at `p`. -/
def _root_.HermitianDatum.CongruenceTower.integralAwayGroup : Subgroup T.Symmetry :=
  T.K.comap ((FiniteAdele.away p).comp adelicMatrix)

variable (ψ)

variable (l) in
/-- The `l`-adic component is an automorphism of `𝔤 ⊗ ℚ_l`. -/
theorem component_mem_autGroup : component l ψ ∈ D.autGroup ℚ_[l] :=
  ψ.adelicMatrix_mem_autGroup.map _

/-- The `l`-adic component lies in the congruence subgroup of level `N` if and only if it is `≡ 1`
modulo `N`: the inverse of an integral automorphism of `𝔤 ⊗ ℚ_l` is integral. -/
theorem component_mem_padicCongruenceSubgroup_iff :
    component l ψ ∈ padicCongruenceSubgroup l N ↔
    (padicAbs l).matrixNorm ((component l ψ).1 - 1) ≤ ‖(N : ℚ_[l])‖ :=
  mem_padicCongruenceSubgroup_iff_norm_le (ψ.component_mem_autGroup l)

variable {ψ}

/-- Two symmetries agree away from `p` if and only if they have the same component at every prime
`l ≠ p`. -/
theorem away_eq_away_iff : ψ.away p = ψ'.away p ↔
    ∀ (l : ℕ) [Fact l.Prime], l ≠ p → component l ψ = component l ψ' :=
  Subtype.ext_iff.trans FiniteAdele.away_eq_away_iff

theorem away_eq_one_iff :
    ψ.away p = 1 ↔ ∀ (l : ℕ) [Fact l.Prime], l ≠ p → component l ψ = 1 := by
  simpa using away_eq_away_iff (ψ' := 1)

theorem mem_integralAwayGroup_of_away_eq_one (trivial : ψ.away p = 1) :
    ψ ∈ T.integralAwayGroup p :=
  show (ψ.away p).1 ∈ T.K by simp [trivial]

/-- At a prime `l` that does not divide `M`, a symmetry has base level if the entries of its
component are `l`-adic integers. -/
theorem mem_integralGroup_of_norm_le_one (coprime : ¬ l ∣ T.M)
    (le : ∀ i j, ‖(component l ψ).1 i j‖ ≤ 1) : ψ ∈ T.integralGroup l := by
  have unit : ‖((T.M : ℕ) : ℚ_[l])‖ = 1 :=
    Padic.norm_natCast_eq_one_iff.2 (prime.out.coprime_iff_not_dvd.2 coprime)
  rw [integralGroup, Subgroup.mem_comap, component_mem_padicCongruenceSubgroup_iff, unit]
  exact AbsoluteValue.matrixNorm_sub_le_max.trans
    (max_le ((matrixNorm_padicAbs_le_iff zero_le_one).2 le) AbsoluteValue.matrixNorm_one_le)

/-! ### Hecke maps -/

variable (T) in
/-- The Hecke map of `g ∈ G(ℚ)`: the symmetry that sends a form `F` to `F ∘ g⁻¹`, with matrix `g`.
-/
def hecke : D.rationalGroup →* T.Symmetry := adelicHecke.comp D.toAdelicClosure

theorem component_hecke (g : D.rationalGroup) (l : ℕ) [Fact l.Prime] :
    (component l (hecke T g)).1 = g.1.1.map (↑) := rfl

theorem hecke_smul (g : D.rationalGroup) (F : T.formRing) : hecke T g • F = g • F :=
  toAdelicClosure_smul g F

end Symmetry

/-! ### The action on forms and constants -/

/-- Symmetries fix the constant `ζ`. -/
theorem smul_zetaForm (ψ : T.Symmetry) : ψ • T.zetaForm = T.zetaForm := ψ.2.zeta

/-! ### The Hecke group away from `p` -/

section

variable {η : T.primeToPHeckeGroup p}

variable (η) in
/-- An element of the prime-to-`p` Hecke group is an automorphism of `𝔤 ⊗ 𝔸_f`. -/
theorem coe_mem_autGroup : η.1 ∈ D.autGroup FiniteAdele := by
  obtain ⟨_, ψ, rfl⟩ := η
  exact mul_mem ψ.adelicMatrix_mem_autGroup
    (inv_mem (placeAt_mem_autGroup (Symmetry.component_mem_autGroup ψ p)))

@[simp]
theorem away_coe_primeToPHeckeGroup : FiniteAdele.away p η.1 = η.1 := by
  obtain ⟨_, ψ, rfl⟩ := η
  exact away_eq_away_iff.2 fun _ _ ↦ localPart_away_of_ne

/-- An element of the prime-to-`p` Hecke group lies in `T.K` if and only if it is `1` modulo
`T.M`. -/
theorem coe_mem_K_iff : η.1 ∈ T.K ↔ η.1 ∈ FiniteAdele.congruenceSubgroup _ T.M :=
  and_iff_right (coe_mem_autGroup η)

end

theorem mem_integralAwayGroup_iff : ψ ∈ T.integralAwayGroup p ↔
    ∀ (l : ℕ) [Fact l.Prime], l ≠ p → ψ ∈ T.integralGroup l :=
  (coe_mem_K_iff (η := ψ.away p)).trans away_mem_congruenceSubgroup_iff

/-! ### Deck transformations -/

variable (T) in
/-- The symmetries of level `N`: those whose adelic matrix is congruent to `1` modulo `N`. -/
abbrev congruenceGroup (N : ℕ) : Subgroup T.Symmetry :=
  (FiniteAdele.congruenceSubgroup _ N).comap adelicMatrix

variable (T) in
/-- The deck group: the symmetries of level `M`. They are those that fix the coordinates `θ_i`, and
form the Galois group of the tower over `ℚ(ζ)[θ]`. -/
def deckGroup : Subgroup T.Symmetry := T.congruenceGroup T.M

theorem mem_deckGroup_iff : ψ ∈ T.deckGroup ↔ ∀ (l : ℕ) [Fact l.Prime], ψ ∈ T.integralGroup l :=
  mem_congruenceSubgroup_iff_localPart

theorem deckGroup_le_integralGroup : T.deckGroup ≤ T.integralGroup l :=
  fun _ hκ ↦ mem_deckGroup_iff.1 hκ l

theorem deckGroup_le_integralAwayGroup : T.deckGroup ≤ T.integralAwayGroup p :=
  fun _ hκ ↦ mem_integralAwayGroup_iff.2 fun _ _ _ ↦ deckGroup_le_integralGroup hκ

/-- A symmetry of base level at `l` and away from `l` is a deck transformation. -/
theorem mem_deckGroup_of_mem_integralGroup (integral : ψ ∈ T.integralGroup l)
    (away : ψ ∈ T.integralAwayGroup l) : ψ ∈ T.deckGroup :=
  mem_deckGroup_iff.2 fun q _ ↦
    (eq_or_ne q l).elim (by rintro rfl; exact integral) (mem_integralAwayGroup_iff.1 away q)

/-- The deck transformations are the symmetries that fix the coordinates. -/
theorem mem_deckGroup_iff_smul_coord : ψ ∈ T.deckGroup ↔ ∀ i, ψ • T.coord i = T.coord i :=
  coord_eq_iff.symm

theorem smul_coord_of_mem_deckGroup (hκ : κ ∈ T.deckGroup) (i : T.κ) :
    κ • T.coord i = T.coord i :=
  mem_deckGroup_iff_smul_coord.1 hκ i

/-- The conjugate `ψ⁻¹ κ ψ` is a deck transformation if and only if `κ` fixes the translated
coordinates `ψ θ`. -/
theorem conj_mem_deckGroup_iff : ψ⁻¹ * κ * ψ ∈ T.deckGroup ↔ κ • ψ • T.coord = ψ • T.coord := by
  simp [mem_deckGroup_iff_smul_coord, funext_iff, mul_smul, inv_smul_eq_iff]

/-- **Every symmetry is the Hecke map of an element of `G(ℚ)` times a deck transformation.** -/
theorem Symmetry.exists_eq_hecke_mul_deckGroup (ψ : T.Symmetry) :
    ∃ g, ∃ κ ∈ T.deckGroup, ψ = hecke T g * κ := by
  -- Modulo `M` its matrix is that of some `x = g c ∈ 𝒜`, with `g ∈ G(ℚ)` and `c` of level `M`.
  obtain ⟨x, -, level : (adelicHecke x : T.Symmetry)⁻¹ * ψ ∈ T.deckGroup⟩ := ψ.exists_coord_eq
  obtain ⟨g, c, hc : adelicHecke c ∈ T.deckGroup, rfl⟩ := exists_eq_toAdelicClosure_mul x T.M.pos
  exact ⟨g, _, mul_mem hc level, by simp [hecke, mul_assoc]⟩

/-- The same in the other order: a deck transformation times a Hecke map. -/
theorem Symmetry.exists_eq_deckGroup_mul_hecke (ψ : T.Symmetry) :
    ∃ κ ∈ T.deckGroup, ∃ g, ψ = κ * hecke T g :=
  have ⟨g, κ, deck, eq⟩ := ψ⁻¹.exists_eq_hecke_mul_deckGroup
  ⟨κ⁻¹, inv_mem deck, g⁻¹, by simp [inv_eq_iff_eq_inv.1 eq]⟩

end HermitianDatum.CongruenceTower

