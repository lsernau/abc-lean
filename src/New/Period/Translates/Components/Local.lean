import Lib.Hermitian.Datum.ExtensionComponent
import Lib.NumberField.Place.NormOne
import Lib.Padic.Place.Liouville
import New.Period.Translates.Components.Descent

/-!
# Components of `l`-adic vectors and matrices on `𝔤 ⊗ F`

In the period bound lattices in `𝔤 ⊗ F` are given by adelic matrices, the *shifts* (`IsShift`), for
a Lie algebra `𝔤` on `ℤⁿ` and a totally real field `F ⊆ ℂ`. This file lets `FewLattices.Main` and
`Denominator.SmallEnvelope.SmallHull` build them, and bound their denominators, one place of `F` at
a time. The space `𝔤 ⊗ F ⊗ ℂ` is a product of copies of `𝔤_ℂ`, one for each embedding of `F`;
`X.eval φ` projects to the copy of `φ|F`, for an automorphism `φ` of `ℂ`, and `X.eval` to that
of the inclusion. For `F = ℚ(√d)` the two projections take `a ⊗ 1 + b ⊗ √d` to `a ± √d b`. A place
`v` of `ℂ` over `l` embeds `ℚ_l` in `ℂ`, so an `l`-adic vector has a *component* `(v, φ)`
(`X.component v.ofPadic φ`), its part at the place `z ↦ |φ z|_v` of `F`. A matrix `B` has the
*block* `A` from one component to another if the second component of `B a` is `A` applied to the
first component of `a`, for all `a` (`HasBlock`); so the other blocks in that row are zero.

Main result (`matrixNorm_le_of_forall_place`): if `B` has at each place of `F` over `l` a block with
the denominator `b`, then `b B` is integral. The other lemmas find the blocks of exponentials and of
the matrices `A ⊗ 1`, and put a map of `𝔤_ℂ` at one place (`IsExtensionByOne`).
-/

open ConjAct Matrix Matrix.GeneralLinearGroup Submodule AbsoluteValue
open FiniteAdele (localPart)

noncomputable section

/-! ### Components and blocks -/

namespace HermitianDatum

variable {n l : ℕ} [Fact l.Prime] {D : HermitianDatum n} {X : D.WeilRestriction}
    {v w : PadicPlace l}
  {φ φ' : ℂ ≃+* ℂ}

namespace WeilRestriction

namespace HasBlock

variable {B : Matrix (Fin X.lieDim) (Fin X.lieDim) ℚ_[l]} {A : Matrix (Fin n) (Fin n) ℂ}

/-- A block of `B` is bounded at `v` by the largest `l`-adic norm of an entry of `B`, since the
projection to a component and the diagonal embedding are integral. Here `matrixNorm` is the largest
absolute value of an entry. -/
theorem matrixNorm_le (h : X.HasBlock v.ofPadic φ φ' B A) :
    v.abs.matrixNorm A ≤ (padicAbs l).matrixNorm B := by
  have diagonal : v.abs.matrixNorm (X.diagonal ℂ) ≤ 1 := by
    simpa using v.abs.matrixNorm_map_intCast_le_one (X.diagonal ℤ)
  grw [← h.eq, matrixNorm_mul_le_mul le_rfl diagonal, mul_one, ← v.matrixNorm_map_ofPadic,
    matrixNorm_mul_le_mul (X.matrixNorm_evalAt_le_one v _) le_rfl, one_mul]

/-- A bound for an invertible matrix and its inverse holds for its invertible blocks from a
component to itself. -/
theorem isBoundedWithInverse {G : GL _ ℚ_[l]} {a : GL _ ℂ} (h : X.HasBlock v.ofPadic φ φ G.1 a.1)
    {r} (bounded : (padicAbs l).IsBoundedWithInverse r G) : v.abs.IsBoundedWithInverse r a :=
  ⟨h.matrixNorm_le.trans bounded.le, h.inv.matrixNorm_le.trans bounded.inv_le⟩

/-- A matrix has at most one invertible block between two components. -/
theorem unique {a a' : GL _ ℂ} (h : X.HasBlock v.ofPadic φ φ' B a.1)
    (h' : X.HasBlock v.ofPadic φ φ' B a'.1) : a = a' :=
  Units.ext (h.eq.symm.trans h'.eq)

/-- The block on the component `φ` at `v` is the image under `φ` of the block on the first component
at the conjugate place. -/
theorem of_twist (h : X.HasBlock (v.twist φ).ofPadic 1 1 B A) :
    X.HasBlock v.ofPadic φ φ B (A.map φ) :=
  h.map φ PadicPlace.apply_ofPadic_twist

end HasBlock

/-! ### Bounds and constructions place by place -/

/-- **Denominators are tested place by place.** Let `B` be an `l`-adic matrix on `𝔤 ⊗ F` and
`b > 0`. Suppose that for each place `v` over `l` there are `φ` and `A`, with `b A` integral at `v`,
such that the component `(v, 1)` of `B a` is `A` applied to the component `(v, φ)` of `a`, for all
`a` (`HasBlock`). Then `b B` is integral. -/
theorem matrixNorm_le_of_forall_place {b : ℕ} (pos : 0 < b) {B} (le : ∀ v : PadicPlace l,
    ∃ A φ, X.HasBlock v.ofPadic 1 φ B A ∧ v.abs.matrixNorm A ≤ (v.abs b)⁻¹) :
    (padicAbs l).matrixNorm B ≤ ‖(b : ℚ_[l])‖⁻¹ := by
  -- It is enough that the columns of `B' = b B` are integral, and this is tested on components.
  let B' := (b : ℚ_[l]) • B
  suffices (padicAbs l).matrixNorm B' ≤ 1 by
    simpa [B', matrixNorm_smul, ← le_inv_mul_iff₀, pos.ne'] using this
  refine (matrixNorm_le_iff zero_le_one).2 fun i j ↦
    X.norm_le_one_of_forall_place (x := B'.col j) (fun v ↦ ?_) i
  obtain ⟨A, φ, block, A_le⟩ := le v
  have row : v.abs.matrixNorm (X.eval 1 * B'.map v.ofPadic) ≤ 1 := by
    rw [map_smul' _ _ _ (map_mul _), Matrix.mul_smul, block, matrixNorm_smul, _root_.map_natCast]
    grw [matrixNorm_mul_le_mul A_le (X.matrixNorm_evalAt_le_one v _), mul_one, mul_inv_le_one]
  exact (supNorm_le_iff zero_le_one).2 fun k ↦ (matrixNorm_le_iff zero_le_one).1 row k j

/-- If `G` acts on the first component at each place by a map that has the denominator `b` with its
inverse, then so have `G` and `G⁻¹`. -/
theorem isBoundedWithInverse_of_forall_place {b : ℕ} (pos : 0 < b) {G : GL _ ℚ_[l]}
    {a : PadicPlace l → GL _ ℂ} (block : ∀ v : PadicPlace l, X.HasBlock v.ofPadic 1 1 G.1 (a v).1)
    (bounded : ∀ v : PadicPlace l, v.abs.IsBoundedWithInverse (v.abs b)⁻¹ (a v)) :
    (padicAbs l).IsBoundedWithInverse ‖(b : ℚ_[l])‖⁻¹ G where
  le := matrixNorm_le_of_forall_place pos fun v ↦ ⟨_, 1, block v, (bounded v).le⟩
  inv_le := matrixNorm_le_of_forall_place pos fun v ↦ ⟨_, 1, (block v).inv, (bounded v).inv_le⟩

/-- The extension `A ⊗ 1` of a matrix on `𝔤` acts on every component as `A`. -/
theorem hasBlock_tensorOne {K : Type} [Field K] {κ : K →+* ℂ} (A : Matrix (Fin n) (Fin n) K) :
    X.HasBlock κ φ φ (tensorOne finProdFinEquiv A) (A.map κ) := by
  rw [HasBlock, map_tensorOne (map_zero _), X.evalAt_mul_tensorOne]

/-- The extension to `𝔤 ⊗ F` of the projection onto a rational subspace `M` acts on every component
as the projection onto `M_ℂ`. -/
theorem hasBlock_extend_proj (M : Submodule ℚ (Fin n → ℚ)) :
    X.HasBlock (Rat.castHom ℂ) φ φ (tensorOne finProdFinEquiv (D.proj M)) (D.proj M.complexSpan) :=
  D.map_proj M ℂ ▸ hasBlock_tensorOne _

/-- Let all components of `E` be nilpotent. Then `exp (ad E)` acts on the copy of `𝔤_ℂ` for `φ` as
`exp (ad e)`, where `e` is the component of `E` at `φ`. -/
theorem hasBlock_expAdUnit {K : Type} [Field K] [CharZero K] {κ : K →+* ℂ} {E : Fin X.lieDim → K}
    (parts : ∀ χ, IsNilpotent (D.ad ℂ (X.component κ χ E))) :
    X.HasBlock κ φ φ (X.datum.expAdUnit E).1 (D.expAdUnit (X.component κ φ E)).1 := by
  -- The polynomial `Xⁿ` vanishes at `ad` of all components, so at `ad E`.
  have vanishes (χ) : (.X ^ n : Polynomial ℤ).aeval (D.ad ℂ (X.component κ χ E)) = 0 := by
    simpa using D.ad_pow_eq_zero (parts χ)
  have nilpotent : IsNilpotent (X.datum.ad K E) :=
    ⟨n, by simpa using! X.aeval_ad_eq_zero κ vanishes⟩
  have complex : IsNilpotent (X.datum.ad ℂ (κ ∘ E)) :=
    X.datum.map_ad E κ ▸ nilpotent.map κ.mapMatrix
  -- So the exponential commutes with the embedding `κ` and with the projection to a component.
  calc X.eval φ * (X.datum.expAdUnit E).1.map κ
    _ = X.eval φ * (X.datum.expAdUnit (κ ∘ E)).1 := by
      rw [← val_map_apply, LieLattice.map_expAdUnit κ nilpotent]
    _ = (D.expAdUnit (X.component κ φ E)).1 * X.eval φ :=
      (LieLattice.expAdUnit_mul_eq_mul (parts φ) complex (X.isHom_evalAt _ _).symm).symm

/-! ### Extension by one -/

variable {F' : IntermediateField ℚ ℂ}

variable (X w F') in
/-- The `l`-adic map `G` of `𝔤 ⊗ F` *extends* the map `g` of `𝔤_ℂ` *by one* from the place of the
subfield `F'` below `w`: it acts as `g` at this place and as `1` at the other places over `l`. It
imitates a Hecke operator at one prime ideal of `F'`. The blocks are taken on the components
`(v, φ)` with `φ` the identity on `F'`, which lie over the place of `F'` below `v`. -/
structure IsExtensionByOne (g : GL (Fin n) ℂ) (G : GL (Fin X.lieDim) ℚ_[l]) : Prop where
  /-- It is a product of exponentials of nilpotent elements, so a limit of rational maps. -/
  mem : G ∈ X.datum.elementaryGroup ⊤
  /-- An automorphism over `F'` that carries `w` to `v` carries `g` to the blocks at `v`. -/
  near : ∀ v ψ, w.Carries F' v ψ → ∀ φ : ℂ ≃+* ℂ, (∀ z ∈ F', φ z = z) →
    X.HasBlock v.ofPadic φ φ G.1 (g.map ψ.toRingHom).1
  /-- If there is none, so that `v` lies over another place of `F'`, the blocks at `v` are `1`. -/
  far : ∀ v, (¬ ∃ ψ, w.Carries F' v ψ) → ∀ φ : ℂ ≃+* ℂ, (∀ z ∈ F', φ z = z) →
    X.HasBlock v.ofPadic φ φ G.1 1

/-- Let `F' ⊆ F`, and let the nilpotent vector `e` lie over the completion of `F'` at `w`, that is,
be fixed by the part over `F'` of the decomposition group. Some `l`-adic map of `𝔤 ⊗ F` acts as
`exp (ad e)` at this place of `F'` and as `1` at the others (`IsExtensionByOne`). -/
theorem exists_isExtensionByOne_expAdUnit (le : F' ≤ X.F) {e} (nilpotent : IsNilpotent (D.ad ℂ e))
    (fixed : ∀ ρ, w.Carries F' w ρ → ρ ∘ e = e) :
    ∃ G, X.IsExtensionByOne w F' (D.expAdUnit e) G := by
  -- Extend `e` by zero to `E`. A component is zero or a conjugate of `e`, so it is nilpotent.
  obtain ⟨E, conjugate, zero_or⟩ := X.exists_component_eq le fixed
  let b (v : PadicPlace l) (φ) := X.component v.ofPadic φ E
  have part (v φ) : IsNilpotent (D.ad ℂ (b v φ)) := by
    obtain (zero : b v φ = 0) | ⟨ψ, agree, abs_eq⟩ := zero_or v φ
    · simp [zero]
    · rw [show b v φ = ψ.toRingHom ∘ e from conjugate agree abs_eq, ← D.map_ad]
      exact nilpotent.map ψ.toRingHom.mapMatrix
  -- The blocks of `G = exp (ad E)` are the exponentials of the components.
  let G := X.datum.expAdUnit E
  have block (v : PadicPlace l) (φ) : X.HasBlock v.ofPadic φ φ G.1 (D.expAdUnit (b v φ)).1 :=
    hasBlock_expAdUnit (part v)
  refine ⟨G, { mem := X.datum.expAdUnit_mem_elementaryGroup trivial
               near v ψ carries φ fixes := ?_
               far v off φ fixes := ?_ }⟩
  · -- Both `ψ` and `φ` fix `F'`, so the component is `ψ e`.
    have value : b v φ = ψ.toRingHom ∘ e :=
      conjugate (fun z hz ↦ (carries.fixes z hz).trans (fixes z hz).symm) carries.abs_eq
    rw [D.map_expAdUnit _ nilpotent, ← value]
    exact block v φ
  · -- No automorphism over `F'` carries `w` to `v`, so the component is zero.
    have zero : b v φ = 0 := (zero_or v φ).resolve_right fun ⟨ψ, agree, abs_eq⟩ ↦
      off ⟨ψ, fun z hz ↦ (agree hz).trans (fixes z hz), abs_eq⟩
    simpa [zero] using block v φ

/-- Let `g` be a product of exponentials of nilpotent vectors over `ℚ_l`. Some `l`-adic map of
`𝔤 ⊗ F` acts as `g` at the place of `F` below `w` and as `1` at the others (`IsExtensionByOne`). -/
theorem exists_isExtensionByOne_map {g : GL _ ℚ_[l]} (hg : g ∈ D.elementaryGroup ⊤) :
    ∃ G, X.IsExtensionByOne w X.F (g.map w.ofPadic) G := by
  refine D.elementaryGroup_induction (fun e _ nilpotent ↦ ?_)
    ⟨1, by constructor <;> simp [HasBlock.one]⟩ ?_ hg
  · -- A generator `exp (ad e)`: isometries at `w` fix `ℚ_l`, so fix `e`.
    have complex : IsNilpotent (D.ad ℂ (w.ofPadic ∘ e)) :=
      D.map_ad e w.ofPadic ▸ nilpotent.map w.ofPadic.mapMatrix
    rw [D.map_expAdUnit _ nilpotent]
    exact exists_isExtensionByOne_expAdUnit le_rfl complex fun ρ hρ ↦
      funext fun _ ↦ w.apply_ofPadic_of_isometry hρ.abs_eq _
  · -- Blocks multiply.
    rintro g g' ⟨G, h⟩ ⟨G', h'⟩
    exact ⟨G * G', {
      mem := mul_mem h.mem h'.mem
      near v ψ carries φ fixes := by
        simpa only [map_mul] using! (h.near v ψ carries φ fixes).mul (h'.near v ψ carries φ fixes)
      far v off φ fixes := by simpa using (h.far v off φ fixes).mul (h'.far v off φ fixes) }⟩

/-! ### Adelic automorphisms of `𝔤` acting on `𝔤 ⊗ F`

The group `T.K` consists of the integral automorphisms `u` of `𝔤 ⊗ 𝔸_f` that are `1` modulo the
level of the tower `T`. Such a `u` acts on `𝔤_ℂ` through a place `v` (`v.actionAt u`) and on
`𝔤 ⊗ F ⊗ 𝔸_f` as `u ⊗ 1` (`X.extendHom _ u`). In both cases the conjugate `g A g⁻¹` of a matrix
is written `toConjAct g • A`. -/

/-- Let the adelic matrix `a` on `𝔤` be a limit of rational automorphisms of `𝔤` that preserve its
hermitian symmetric domain (`adelicClosure`). Then `a ⊗ 1` (`extendHom`) is such a limit for
`𝔤 ⊗ F`. -/
theorem extendHom_mem_adelicClosure {a} (ha : a ∈ D.adelicClosure) :
    X.extendHom _ a ∈ X.datum.adelicClosure := by
  -- The map `g ↦ g ⊗ 1` is continuous and preserves the rational automorphisms of the domain.
  have continuous : Continuous (X.extendHom FiniteAdele) :=
    .units_map _ <| .congr
      ((continuous_pi fun _ ↦ continuous_id).matrix_blockDiagonal.matrix_reindex _ _)
      fun A ↦ (tensorOne_apply A).symm
  refine map_mem_closure continuous ha ?_
  rintro _ ⟨g, hg, rfl⟩
  exact ⟨_, X.extendHom_mem_rationalGroup hg, X.map_extendHom _ g⟩

/-- For an automorphism `u` of `𝔤 ⊗ 𝔸_f` in the group of the tower, the component at `l` of `u ⊗ 1`
acts on every component of `𝔤 ⊗ F` as `u`, embedded in `ℂ` by `v`. -/
theorem hasBlock_extendHom {T : D.CongruenceTower} (u : T.K) :
    X.HasBlock v.ofPadic φ φ (localPart l (X.extendHom _ u.1)).1 (v.actionAt u).1 := by
  rw [localPart, X.map_extendHom]
  exact hasBlock_tensorOne _

/-- If the `l`-adic matrix `B` has the block `A`, then its conjugate by `u ⊗ 1` has the block
`u A u⁻¹`. -/
theorem HasBlock.conj {T : D.CongruenceTower} (u : T.K) {A B}
    (block : X.HasBlock v.ofPadic φ φ' B A) :
    X.HasBlock v.ofPadic φ φ' (toConjAct (localPart l (X.extendHom _ u.1)) • B)
      (toConjAct (v.actionAt u) • A) :=
  ((hasBlock_extendHom u).mul block).mul (hasBlock_extendHom u).inv

end WeilRestriction

end HermitianDatum
