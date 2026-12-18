import Lib.Padic.Period.TateTwist
import Lib.Padic.Display.Basic
import Lib.Chevalley.Building.PadicGroup
import Lib.Chevalley.Hodge.GeometricClass

/-!
# Period frames

This file defines matrices that play the role of bases of the `ℤ_p`-lattice of Fontaine and
Laffaille of a filtered crystal, and compares them for isogenous crystals. Let `O` be a ring like
the integers of `ℂ_p` (`IsClosedPerfectoid`). Its period rings are `Cris ⊆ B_dR⁺ ⊆ B_dR`, where
`Cris` is a variant of `A_cris` with Frobenius `φ`; as usual `ξ` generates the kernel of
`θ : B_dR⁺ → O[1 / p]`, and `π = [ε] - 1`. Let `H` be a minuscule Chevalley lattice: a split
semisimple Lie algebra over `ℤ` with a minuscule cocharacter `μ`, which defines its Hodge
filtration. Three invertible matrices `b`, `f`, `h` over `Cris[1 / p]` give an isocrystal with
Frobenius `v ↦ b φ(v)`, a lattice in it and a filtration. A *period frame* (`IsPeriodFrame`) is a
matrix `X` over `B_dR` with `b φ(X) = X`, such that `π f⁻¹ X` and `π X⁻¹ f` have entries in `Cris`
and `X` has the same pole at `ξ = 0` as `h μ(ξ)⁻¹`.

The main result (`IsPeriodFrame.exists_map_ofPadic_eq`) is for a valuation ring `O` and `p > 15`: if
each of two lattices contains `p ^ N` times the other, their period frames for the same `b` and `h`
differ by a matrix `c` over `ℚ_p` with `p ^ N c` and `p ^ N c⁻¹` integral. The poles cancel in `c`
and Frobenius fixes it, so a lemma of Fontaine applies. Period frames are used in
`Lib.Padic.Period.Wach` (existence), `Lib.Padic.Period.HodgeTate` and `New.Period.Crystalline`.

Reference: Fontaine, Laffaille, Construction de représentations p-adiques, 1982; Faltings,
Crystalline cohomology and p-adic Galois representations, 1989.
-/

open Matrix GeneralLinearGroup ChevalleyLattice

noncomputable section

attribute [-simp] coe_units_inv

variable {n d p N : ℕ}

variable [Fact p.Prime] {O O' : Type} [CommRing O] [IsClosedPerfectoid p O] [CommRing O']
  [IsClosedPerfectoid p O']

-- The natural maps are `𝔡 : Cris → B_dR`, `𝔢 : B_dR⁺ → B_dR` and `𝔮 : ℚ_p → B_dR⁺`. An invertible
-- matrix over `Cris[1 / p]` is mapped to one over `B_dR` by `𝔦`, and to one over `B_dR⁺` by `𝔭`.
local notation "𝔡" => DeRham.ofCris p O
local notation "𝔢" => algebraMap (DeRhamPlus p O) (DeRham p O)
local notation "𝔦" => GeneralLinearGroup.map (RingHom.rationalize (DeRham.ofCris p O))
local notation "𝔭" => GeneralLinearGroup.map (RingHom.rationalize (DeRhamPlus.ofCris p O))
local notation "𝔮" => DeRhamPlus.ofPadic p O
local notation "φ" => Cris.frobenius p O

namespace DeRham

@[simp] theorem map_map_of_deRhamPlus (f : O →+* O') (g : GL (Fin n) (DeRhamPlus p O)) :
    (g.map 𝔢).map (map p f) = (g.map (DeRhamPlus.map p f)).map (algebraMap ..) :=
  ext fun _ _ ↦ map_algebraMap ..

section

variable (g : GL (Fin n) (Rationalization (Cris p O)))

theorem map_map_ofCris (f : O →+* O') :
    (𝔦 g).map (map p f) = (g.map (Cris.map p f).rationalize).map (ofCris p O').rationalize := by
  rw [← (map p f).rationalize_self, map_rationalize_map_rationalize,
    map_rationalize_map_rationalize, map_comp_ofCris]

theorem map_map_algebraMap : (g.map (DeRhamPlus.ofCris p O).rationalize).map 𝔢 = 𝔦 g := by
  rw [← (𝔢).rationalize_self, map_rationalize_map_rationalize]
  rfl

theorem map_map_theta {F : Type} [CommRing F] [Algebra O F] [Algebra ℚ F] [IsRationalization O F] :
    (g.map (DeRhamPlus.ofCris p O).rationalize).map (DeRhamPlus.theta p O F) =
      g.map (Cris.theta p O).rationalize := by
  rw [← (DeRhamPlus.theta p O F).rationalize_self, map_rationalize_map_rationalize,
    DeRhamPlus.theta_comp_ofCris]
  rfl

end

/-! ### Frobenius on matrices with a denominator -/

variable {s s' : Cris p O} {X X' Y Y' : GL (Fin n) (DeRham p O)}

local notation "π" => Cris.fontainePi p O

variable (s X Y) in
/-- The matrix `Y` over `B_dR` is the *Frobenius image* of `X`, with the *denominator* `s` in
`Cris`: both `V = s X` and `s X⁻¹` have entries in `Cris`, and `φ(V) = φ(s) Y`. Frobenius acts on
`Cris` and not on `B_dR`; this relation gives a meaning to `Y = φ(X)` by treating `X` as the
fraction `V / s`. -/
def IsFrobeniusImage : Prop := ∃ V U : Matrix _ _ (Cris p O),
  V.map 𝔡 = 𝔡 s • X.1 ∧ U.map 𝔡 = 𝔡 s • X⁻¹.1 ∧ (V.map φ).map 𝔡 = 𝔡 (φ s) • Y.1

/-- An invertible matrix `k` over `Cris` has the Frobenius image `φ(k)`, with the denominator
`1`. -/
theorem isFrobeniusImage_ofCris (k : GL (Fin n) (Cris p O)) :
    IsFrobeniusImage 1 (k.map 𝔡) ((k.map φ).map 𝔡) :=
      ⟨k, k⁻¹.1, by simp, by simp [← map_inv], by simp⟩

/-- Let `g` be an invertible matrix over `Cris[1 / p]` such that `p ^ N g` and `p ^ N g⁻¹` have
entries in `Cris`. Then `g`, as a matrix over `B_dR`, has the Frobenius image `φ(g)`, with the
denominator `p ^ N`. -/
theorem isFrobeniusImage_rationalize {g : GL (Fin n) (Rationalization (Cris p O))}
    (den : g.IsIntegralUpToPow p N (Cris p O)) :
    IsFrobeniusImage (p ^ N) (𝔦 g) (𝔦 (g.map (φ).rationalize)) := by
  -- The matrices `V = p ^ N g` and `U = p ^ N g⁻¹` over `Cris` are the witnesses.
  choose V hV using den.1
  choose U hU using den.2
  refine ⟨of V, of U, ?_, ?_, ?_⟩ <;> ext i j
  · -- Map `V = p ^ N g` to `B_dR`.
    simpa using congr((𝔡).rationalize $(hV i j))
  · -- Map `U = p ^ N g⁻¹` to `B_dR`.
    simpa [← map_inv] using congr((𝔡).rationalize $(hU i j))
  · -- Apply `φ` first: `φ(V) = φ(p ^ N) φ(g)`.
    simpa using congr(((𝔡).comp φ).rationalize $(hV i j))

namespace IsFrobeniusImage

variable (h : IsFrobeniusImage s X Y)
include h

/-- The Frobenius image of a product is the product of the images; the denominators multiply. -/
theorem mul (h' : IsFrobeniusImage s' X' Y') : IsFrobeniusImage (s * s') (X * X') (Y * Y') := by
  obtain ⟨V, U, value, inverse, image⟩ := h
  obtain ⟨V', U', value', inverse', image'⟩ := h'
  exact ⟨V * V', U' * U, by simp [*, smul_smul, mul_comm], by simp [*, smul_smul],
    by simp [*, smul_smul, mul_comm, -map_map]⟩

/-- A denominator may be replaced by any multiple of it. -/
theorem of_dvd (dvd : s ∣ s') : IsFrobeniusImage s' X Y := by
  obtain ⟨a, rfl⟩ := dvd
  simpa using h.mul (X' := 1) (Y' := 1) ⟨a • 1, a • 1, by simp [Matrix.map_smul']⟩

/-- If `Y` is the Frobenius image of `X` with the denominator `s`, the same is true of the images of
`Y`, `X` and `s` under the maps of period rings induced by a ring homomorphism `f : O → O'`. -/
theorem map (f : O →+* O') :
    IsFrobeniusImage (Cris.map p f s) (X.map (map p f)) (Y.map (map p f)) := by
  obtain ⟨V, U, value, inverse, image⟩ := h
  have comm (x) : Cris.frobenius p O' (Cris.map p f x) = Cris.map p f (φ x) :=
    congr($(Cris.frobenius_comp_map f) x)
  exact ⟨V.map (Cris.map p f), U.map (Cris.map p f),
    Matrix.ext fun i j ↦ by simpa [ofCris] using congr(DeRham.map p f ($value i j)),
    Matrix.ext fun i j ↦ by simpa [ofCris, ← map_inv] using congr(DeRham.map p f ($inverse i j)),
    Matrix.ext fun i j ↦ by simpa [ofCris, comm] using congr(DeRham.map p f ($image i j))⟩

/-- If `Y` is the Frobenius image of `X` with the denominator `s`, and `φ(s)` is a unit of `B_dR`,
then `Y⁻¹` is the Frobenius image of `X⁻¹` with the same denominator. -/
theorem inv (unit : IsUnit (𝔡 (φ s))) : IsFrobeniusImage s X⁻¹ Y⁻¹ := by
  -- Apply Frobenius to `U V = s ^ 2`, and cancel the unit `φ(s)`.
  obtain ⟨V, U, value, inverse, image⟩ := h
  have square : U * V = (s * s) • 1 := map_injective ofCris_injective <| by
    simp [value, inverse, smul_smul, Matrix.map_smul']
  have product : 𝔡 (φ s) • ((U.map φ).map 𝔡 * Y.1) = 𝔡 (φ s) • 𝔡 (φ s) • 1 := by
    simpa [image, Matrix.map_smul', smul_smul, -map_map] using congr((($square).map φ).map 𝔡)
  refine ⟨U, V, inverse, value, ?_⟩
  rw [Y.eq_mul_inv_iff_mul_eq.2 (unit.smul_left_cancel.1 product), smul_one_mul]

omit h

/-- **A form of Fontaine's lemma** for matrices. Let `O` be a valuation ring, and `g` an invertible
matrix over `B_dR⁺` such that `π ^ 2 p ^ N g` and `π ^ 2 p ^ N g⁻¹` have entries in `Cris`. If
Frobenius fixes `g`, then `g` is the image of an invertible matrix `c` over `ℚ_p`, and `p ^ N c` has
entries in `ℤ_p`. The bound `p > 15` is that of the scalar case, `Cris.exists_ofPadic_eq`. -/
theorem exists_map_ofPadic_eq [Fact (15 < p)] [IsDomain O] [ValuationRing O]
    {g : GL (Fin n) (DeRhamPlus p O)}
    (h : IsFrobeniusImage (π ^ 2 * (p : Cris p O) ^ N) (g.map 𝔢) (g.map 𝔢)) : ∃ c : GL _ ℚ_[p],
      p ^ N • c.1 ∈ (algebraMap ℤ_[p] ℚ_[p]).range.matrix ∧ c.map 𝔮 = g := by
  -- Frobenius multiplies the entries of `x = π ^ 2 p ^ N g` by `φ(ξ) ^ 2`.
  obtain ⟨x, -, value, -, image⟩ := h
  have eigen : x.map φ = φ (algebraMap _ _ (AInf.fontaineXi p O)) ^ 2 • x :=
    map_injective ofCris_injective <| by
    simp [image, value, Matrix.map_smul', mul_pow, mul_smul, -map_map]
  -- So the entries of `p ^ N g` are `p`-adic integers `z i j`. Divide them by `p ^ N`.
  have integral (i j) : ∃ z : ℤ_[p], 𝔮 z = 𝔮 (p ^ N) * g.1 i j :=
    Cris.exists_ofPadic_eq congr($eigen i j)
      (algebraMap_injective (by simpa [mul_assoc] using! congr($value i j)))
  choose z eq using integral
  have rational (i j) : 𝔮 ((p ^ N : ℚ_[p])⁻¹ * z i j) = g.1 i j := by
    rw [map_mul, eq, ← mul_assoc, ← map_mul, inv_mul_cancel₀ (NeZero.ne _), map_one, one_mul]
  obtain ⟨c, rfl⟩ := g.exists_map_eq_of_forall_mem_range 𝔮 fun i j ↦ ⟨_, rational i j⟩
  exact ⟨c, fun i j ↦ ⟨z i j, (𝔮).injective (by simpa using eq i j)⟩, rfl⟩

end IsFrobeniusImage

end DeRham

/-! ### Period frames -/

namespace MinusculeChevalleyLattice

open DeRham

variable {H : MinusculeChevalleyLattice n d}
  {b b' f f' h h' : GL (Fin n) (Rationalization (Cris p O))} {Γ : GL (Fin n) (DeRhamPlus p O)}
  {X X' : GL (Fin n) (DeRham p O)}

-- Below, `𝒢` is the group of the invertible matrices over `B_dR⁺` whose image under `θ` is an
-- automorphism of `H` that preserves the conjugacy class of `μ`, and `𝒢⁺` is its image in
-- `GL_n(B_dR)`.
local notation "π" => Cris.fontainePi p O
local notation "𝔪" => Ideal.span {DeRhamPlus.fontaineXi p O}
local notation "𝛍" =>
  ChevalleyLattice.cocharacter (toChevalleyLattice H) (MinusculeChevalleyLattice.μ H)
local notation "ξ" => DeRham.xiUnit p O
local notation "𝒢" => Subgroup.comap
  (GeneralLinearGroup.map (DeRhamPlus.theta p O (Rationalization O))) (conjClassStabilizer H _)
local notation "𝒢⁺" => Subgroup.map (GeneralLinearGroup.map 𝔢) 𝒢
local notation:max "φ⁎" f:max => GeneralLinearGroup.map (RingHom.rationalize φ) f

/-- Let `𝒢⁺` be the group of the invertible matrices over `B_dR⁺` whose image under `θ` is an
automorphism that preserves the conjugacy class of `μ`. For an invertible matrix `X` over `B_dR`,
the condition `μ(ξ) X ∈ 𝒢⁺` on its pole does not change if `ξ` is replaced by another generator `τ`
of the ideal `(ξ)` of `B_dR⁺`. -/
theorem cocharacter_mul_mem_iff {a} (ha : Associated (DeRhamPlus.fontaineXi p O) a)
    {τ : (DeRham p O)ˣ} (hτ : τ = 𝔢 a) : 𝛍 τ * X ∈ 𝒢⁺ ↔ 𝛍 ξ * X ∈ 𝒢⁺ := by
  obtain ⟨c, rfl⟩ := ha
  obtain rfl : τ = c.map (𝔢).toMonoidHom * ξ := Units.ext (by simp [hτ, mul_comm])
  rw [map_mul, mul_assoc]
  exact mul_mem_cancel_left
    ⟨_, map_mem_classStabilizer _ cocharacter_mem_classStabilizer, map_cocharacter ..⟩

/-- Let `Γ` be an automorphism of `H` over `B_dR⁺` that preserves the Hodge filtration modulo `ξ`.
Then `μ(ξ) Γ μ(ξ)⁻¹` is invertible over `B_dR⁺`, and its image under `θ` is an automorphism that
preserves the conjugacy class of `μ`. -/
theorem cocharacter_conj_mem (hΓ : Γ ∈ H.parabolic _ H.μ 𝔪) : 𝛍 ξ * Γ.map 𝔢 * (𝛍 ξ)⁻¹ ∈ 𝒢⁺ := by
  have good : H.IsLargeCharacteristic (DeRhamPlus p O) := H.isLargeCharacteristic_of_charZero
  -- The automorphism `Γ` lies in the big cell, so it preserves the conjugacy class of `μ`. Its
  -- conjugate comes from such an automorphism over `B_dR⁺`.
  have cell : Γ ∈ H.conjClassStabilizer _ := mem_conjClassStabilizer_of_isUnit good hΓ.1
    (isUnit_hasseInvariant_of_mem_triangularMod (IsAdicComplete.le_jacobson _) hΓ.2)
  obtain ⟨s, hs, eq⟩ : 𝛍 ξ * Γ.map 𝔢 * (𝛍 ξ)⁻¹ ∈
      (H.conjClassStabilizer _).map (GeneralLinearGroup.map 𝔢) :=
    (good.cocharacter_conj_mem_map_iff H.mem_minuscule H.mem_minuscule cell algebraMap_injective
      rfl).2 hΓ.2
  exact ⟨s, map_mem_classStabilizer _ hs, eq⟩

variable (H b f h X) in
/-- The invertible matrix `X` over `B_dR` is a *period frame* for three invertible matrices over
`Cris[1 / p]`: the matrix `b` of an isocrystal with Frobenius `v ↦ b φ(v)`, a matrix `f` whose
columns span a lattice in it, and a matrix `h` that takes the Hodge filtration of `μ` to a given
filtration modulo `ξ`. This means that `b φ(X) = X`, that `π f⁻¹ X` and `π X⁻¹ f` have entries in
`Cris`, and that `X` has the same pole at `ξ = 0` as `h μ(ξ)⁻¹`, in the sense of `noPole`. The
columns of `X` play the role of a basis of the `ℤ_p`-lattice of Fontaine and Laffaille. The
classical model is a basis of the Tate module of an abelian scheme, written in a basis of its
crystalline homology. -/
structure IsPeriodFrame : Prop where
  /-- The matrix `μ(ξ) h⁻¹ X` is invertible over `B_dR⁺`, and its image under `θ` is an automorphism
  of `H` that preserves the conjugacy class of `μ`. -/
  noPole : 𝛍 ξ * ((𝔦 h)⁻¹ * X) ∈ 𝒢⁺
  /-- The matrices `π f⁻¹ X` and `π X⁻¹ f` have entries in `Cris`, and `b φ(X) = X`. -/
  isFrobeniusImage : IsFrobeniusImage π ((𝔦 f)⁻¹ * X) ((𝔦 (b * φ⁎f))⁻¹ * X)

/-- Let `x` in `Cris` and `φ(x)` be units of `B_dR`. Then `μ(x)⁻¹` has the Frobenius image
`μ(φ(x))⁻¹`, with the denominator `x`. -/
theorem isFrobeniusImage_cocharacter {x : Cris p O} {z c : (DeRham p O)ˣ} (hz : z = 𝔡 x)
    (hc : c = 𝔡 (φ x)) : IsFrobeniusImage x (𝛍 z)⁻¹ (𝛍 c)⁻¹ := by
  -- The degrees `d` of `ν = ±μ` are `-1, 0, 1`, so `x ν(x)⁻¹` has the diagonal `x ^ (1 - d)`.
  let V (ν) := diagonal fun i ↦ x ^ (1 - H.degree ν i).toNat
  refine ⟨V H.μ, V (-H.μ), ?_, ?_, ?_⟩
  · exact hz ▸ map_diagonal_pow 𝔡 hz
  · -- Here `μ(x) = (-μ)(x)⁻¹`, and `-μ` is the Hodge cocharacter of the opposite lattice.
    rw [← hz, ← cocharacter_neg]
    exact H.opposite.map_diagonal_pow 𝔡 hz
  · -- Frobenius replaces `x` by `φ(x)` on the diagonal.
    exact hc ▸ map_diagonal_pow ((𝔡).comp φ) hc

variable (H p O) in
/-- For `p > 15`, the isocrystal with the diagonal Frobenius matrix `b = μ(p)`, the standard lattice
(`f = 1`) and the Hodge filtration of `μ` (`h = 1`) has a period frame `μ(τ)⁻¹`, for some unit `τ`
of `B_dR` that is the image of a multiple `t` of `π` in `Cris`. The element `t` plays the role of
Fontaine's period `log [ε]`. -/
theorem exists_isPeriodFrame_cocharacter [Fact (15 < p)] :
    ∃ (t : Cris p O) (τ : (DeRham p O)ˣ), π ∣ t ∧ τ = 𝔡 t ∧
      H.IsPeriodFrame (H.cocharacterAtPrime p H.μ) 1 1 (𝛍 τ)⁻¹ := by
  -- Take Fontaine's `t`, a unit multiple of `π` with `φ(t) = p t`.
  obtain ⟨t, associated, eigen⟩ := Cris.exists_associated_frobenius_eq p O
  obtain ⟨τ, hτ⟩ := (associated.map 𝔡).isUnit Cris.isUnit_pi
  refine ⟨t, τ, associated.dvd, hτ, ?_, ?_⟩
  · -- The element `t` generates the ideal `(ξ)` of `B_dR⁺`, and `μ(t) μ(t)⁻¹ = 1`.
    simp [← cocharacter_mul_mem_iff (Cris.associated_pi.trans (associated.map _)) hτ, one_mem]
  · have image : IsFrobeniusImage t (𝛍 τ)⁻¹ (𝛍 (τ * (IsUnit.natCast p).unit))⁻¹ :=
      isFrobeniusImage_cocharacter hτ (by simp [hτ, eigen, mul_comm])
    rw [map_mul] at image
    simpa using image.of_dvd associated.symm.dvd

namespace IsPeriodFrame

variable (hX : H.IsPeriodFrame b f h X)
include hX

/-- Let `j : O → O'` be a ring homomorphism to a valuation ring. The image under `j` of a period
frame for `b`, `f`, `h` is a period frame for the images of `b`, `f`, `h`. -/
theorem map [IsDomain O'] [ValuationRing O'] (j : O →+* O') :
    H.IsPeriodFrame (b.map (Cris.map p j).rationalize) (f.map (Cris.map p j).rationalize)
      (h.map (Cris.map p j).rationalize) (X.map (DeRham.map p j)) := by
  -- Apply the map `J` of period fields to both conditions. It commutes with `𝔦`, `θ` and `φ`, but
  -- it respects `ξ` and `π` only up to a factor.
  let J := DeRham.map p j
  obtain ⟨⟨Z, hZ, eq : Z.map 𝔢 = 𝛍 ξ * ((𝔦 h)⁻¹ * X)⟩, image⟩ := hX
  constructor
  case noPole =>
    -- The matrix `μ(τ) J(h⁻¹ X)`, for the image `τ` of `ξ`, comes from the image `Z'` of `Z`.
    let τ := (ξ).map J.toMonoidHom
    let Z' := Z.map (DeRhamPlus.map p j)
    have eq' : Z'.map (algebraMap ..) = 𝛍 τ * ((𝔦 h)⁻¹ * X).map J := by
      simp [Z', τ, J, ← map_map_of_deRhamPlus, eq, map_cocharacter]
    have value : Z'.map (DeRhamPlus.theta p O' (Rationalization O')) =
        (Z.map (DeRhamPlus.theta p O _)).map j.rationalize :=
      congr(Z.map $(DeRhamPlus.theta_comp_map (C := Rationalization O) j))
    have keeps : Z'.map (DeRhamPlus.theta p O' _) ∈ H.conjClassStabilizer (Rationalization O') :=
      value ▸ map_mem_classStabilizer _ hZ
    -- As `τ` is a uniformiser, the poles may be tested with `τ` in place of the element `ξ` of
    -- `O'`.
    refine (cocharacter_mul_mem_iff (DeRhamPlus.associated_map_xi j) (τ := τ)
      (map_algebraMap ..)).1 ⟨Z', keeps, ?_⟩
    rw [eq', map_mul, map_inv, map_map_ofCris]
  case isFrobeniusImage =>
    -- The image of `π = ξ τ` divides `π`, so `π` is still a denominator.
    have dvd : Cris.map p j π ∣ Cris.fontainePi p O' := by
      simpa [Cris.fontainePi] using map_dvd (algebraMap (AInf p O') (Cris p O'))
        (mul_dvd_mul (AInf.associated_map_xi j).symm.dvd (AInf.map_tau_dvd j))
    have image' : IsFrobeniusImage (Cris.fontainePi p O') (((𝔦 f)⁻¹ * X).map J)
        (((𝔦 (b * φ⁎f))⁻¹ * X).map J) := (image.map j).of_dvd dvd
    have frobenius : (φ⁎f).map (Cris.map p j).rationalize =
        (f.map (Cris.map p j).rationalize).map (Cris.frobenius p O').rationalize := by
      simp only [map_rationalize_map_rationalize, Cris.frobenius_comp_map]
    rwa [map_mul, map_mul, map_inv, map_inv, map_map_ofCris, map_map_ofCris, map_mul,
      frobenius] at image'

/-- An automorphism over `ℚ_p` that keeps the class of `μ` adds no pole. -/
theorem noPole_mul {k} (hk : k ∈ H.conjClassStabilizer ℚ_[p]) :
    𝛍 ξ * ((𝔦 h)⁻¹ * (X * (k.map 𝔮).map 𝔢)) ∈ 𝒢⁺ := by
  simpa only [mul_assoc] using
    mul_mem hX.noPole ⟨_, map_mem_classStabilizer _ (map_mem_classStabilizer _ hk), rfl⟩

/-- If `X` is a period frame and `k` is an automorphism of `H` over `ℤ_p` that preserves the
conjugacy class of `μ`, then `X k` is a period frame for the same `b`, `f`, `h`. -/
theorem mul_ofPadic {k : GL (Fin n) ℚ_[p]} (hk : k ∈ H.padicIntegralGroup p) :
    H.IsPeriodFrame b f h (X * (k.map 𝔮).map 𝔢) := by
  -- Frobenius fixes `k`, as it is some `u` over `ℤ_p`.
  have fixed : IsFrobeniusImage 1 ((k.map 𝔮).map 𝔢) ((k.map 𝔮).map 𝔢) := by
    obtain ⟨u, -, rfl⟩ := hk
    let j := (algebraMap (AInf p O) (Cris p O)).comp (WittVector.ofPadicInt p _)
    convert isFrobeniusImage_ofCris (u.map j) using 1 <;> exact ext (by simp [j, ofCris])
  exact ⟨hX.noPole_mul (padicIntegralGroup_le_conjClassStabilizer hk),
    by simpa only [mul_assoc, mul_one] using hX.isFrobeniusImage.mul fixed⟩

/-- Change of basis in the isocrystal: if `X` is a period frame for `b`, `f`, `h` and `g` is
invertible over `Cris[1 / p]`, then `g X` is a period frame for `g b φ(g)⁻¹`, `g f`, `g h`. -/
theorem smul (g) : H.IsPeriodFrame (g * b * (φ⁎g)⁻¹) (g * f) (g * h) (𝔦 g * X) where
  noPole := by simpa [mul_assoc] using hX.noPole
  isFrobeniusImage := by simpa [mul_assoc] using hX.isFrobeniusImage

/-- Let `X`, `X'` be period frames for the filtrations given by `h`, `h'`. Let `Γ` be invertible
over `B_dR⁺`, and let `h'⁻¹ Γ h` be an automorphism of `H` that preserves the Hodge filtration
modulo `ξ`. Then `γ = X'⁻¹ Γ X` is invertible over `B_dR⁺`. -/
theorem exists_mul_eq_mul (hX' : H.IsPeriodFrame b' f' h' X')
    (hΓ : (𝔭 h')⁻¹ * Γ * 𝔭 h ∈ H.parabolic _ H.μ 𝔪) :
    ∃ γ : GL _ (DeRhamPlus p O), X' * γ.map 𝔢 = Γ.map 𝔢 * X := by
  obtain ⟨γ, -, eq⟩ := mul_mem (mul_mem (inv_mem hX'.noPole) (cocharacter_conj_mem hΓ)) hX.noPole
  exact ⟨γ, by simp [eq, mul_assoc, map_map_algebraMap]⟩

/-- If `h'⁻¹ h` is an automorphism of `H` over `B_dR⁺` that preserves the Hodge filtration modulo
`ξ`, then a period frame for `h` is one for `h'`. -/
theorem of_mem_filtered (same : 𝔭 (h'⁻¹ * h) ∈ H.parabolic _ H.μ 𝔪) : H.IsPeriodFrame b f h' X :=
  ⟨by simpa [mul_assoc, map_map_algebraMap] using mul_mem (cocharacter_conj_mem same) hX.noPole,
    hX.isFrobeniusImage⟩

/-- If `k` is invertible over `Cris`, so that `f` and `f k` span the same lattice, then a period
frame for `f` is one for `f k`. -/
theorem mul_rationalize (k : GL _ (Cris p O)) : H.IsPeriodFrame b (f * k.rationalize) h X :=
  ⟨hX.1, by simpa [mul_assoc] using (isFrobeniusImage_ofCris k⁻¹).mul hX.isFrobeniusImage⟩

variable [Fact (15 < p)] [IsDomain O] [ValuationRing O]

/-- Period frames of commensurable lattices are commensurable. Let `O` be a valuation ring, and let
`p > 15`, as Fontaine's lemma requires. Let `X`, `X'` be period frames for the lattices of `f`, `f'`
in one filtered isocrystal. Let `f'⁻¹ f` be integral up to `p ^ N`: both `p ^ N f'⁻¹ f` and
`p ^ N f⁻¹ f'` have entries in `Cris`. Then `X = X' c` for an automorphism `c` of `H` over `ℚ_p`
that preserves the conjugacy class of `μ`, and `p ^ N c` and `p ^ N c⁻¹` have entries in `ℤ_p`. -/
theorem exists_map_ofPadic_eq (hX' : H.IsPeriodFrame b f' h X')
    (den : (f'⁻¹ * f).IsIntegralUpToPow p N (Cris p O)) :
    ∃ c ∈ H.conjClassStabilizer ℚ_[p], c.IsIntegralUpToPow p N ℤ_[p] ∧
      X = X' * (c.map 𝔮).map 𝔢 := by
  -- The poles of `X` and `X'` cancel in `s = X'⁻¹ X`.
  obtain ⟨s, hs, eq⟩ : X'⁻¹ * X ∈ 𝒢⁺ := by
    simpa [mul_assoc] using mul_mem (inv_mem hX'.noPole) hX.noPole
  -- The factors of `s = (X'⁻¹ f') (f'⁻¹ f) (f⁻¹ X)` have the denominators `π`, `p ^ N`, `π`, and
  -- Frobenius fixes the product.
  have product : IsFrobeniusImage (π ^ 2 * (p : Cris p O) ^ N) (s.map 𝔢) (s.map 𝔢) := by
    simpa [eq, mul_assoc] using (((hX'.isFrobeniusImage.inv Cris.isUnit_frobenius_pi).mul
      (isFrobeniusImage_rationalize den)).mul hX.isFrobeniusImage).of_dvd (dvd_of_eq (by ring))
  -- So `s` is a matrix `c` over `ℚ_p`. It preserves the conjugacy class of `μ`, as `θ(s)` does.
  obtain ⟨c, integral, rfl⟩ := product.exists_map_ofPadic_eq
  have : Nontrivial (Rationalization O) := (IsRationalization.injective O).nontrivial
  have keeps : c ∈ H.conjClassStabilizer ℚ_[p] :=
    H.isLargeCharacteristic_of_charZero.mem_classStabilizer_of_map (RingHom.comp _ 𝔮).injective hs
  -- The inverse has the same denominator, so Fontaine's lemma bounds it too.
  have unit : IsUnit (𝔡 (φ (π ^ 2 * (p : Cris p O) ^ N))) := by
    simpa [-Cris.frobenius_pi, Cris.isUnit_frobenius_pi] using (IsUnit.natCast p).pow N
  have inverse := product.inv unit
  rw [← map_inv] at inverse
  obtain ⟨c', integral', eq'⟩ := inverse.exists_map_ofPadic_eq
  obtain rfl : c' = c⁻¹ := map_injective (𝔮).injective (by simpa using eq')
  exact ⟨c, keeps, ⟨integral, integral'⟩, by simp [eq]⟩

variable (good : H.IsLargeCharacteristic ℤ_[p])
include good

/-- Uniqueness of period frames. Let `O` be a valuation ring, and let `p` exceed `15` and the
characteristic bound of `H` (`IsLargeCharacteristic`). Let `X`, `X'` be period frames for the same
`b`, `f` and `h`. Then `X = X' k` for an automorphism `k` of `H` over `ℤ_p` that preserves the
conjugacy class of `μ`. -/
theorem exists_eq_mul (hX' : H.IsPeriodFrame b f h X') :
    ∃ k ∈ H.padicIntegralGroup p, X = X' * (k.map 𝔮).map 𝔢 := by
  obtain ⟨k, hk, integral, eq⟩ := hX.exists_map_ofPadic_eq (N := 0) hX'
    (by simpa using isIntegralUpToPow_rationalize (u := 1))
  exact ⟨k, (good.mem_padicIntegralGroup_iff hk).2 (by simpa using! integral.1), eq⟩

/-- A converse of `mul_ofPadic`. Let `O` be a valuation ring, and let `p` exceed `15` and the
characteristic bound of `H` (`IsLargeCharacteristic`). Let `k` be an automorphism of `H` over `ℚ_p`
that preserves the conjugacy class of the Hodge cocharacter `μ`. If `X` and `X k` are period frames
for the same `b` and `f`, with any two filtrations, then `k` is such an automorphism over `ℤ_p`. -/
theorem mem_padicIntegralGroup_of_mul {k} (hk : k ∈ H.conjClassStabilizer ℚ_[p])
    (hX' : H.IsPeriodFrame b f h' (X * (k.map 𝔮).map 𝔢)) : k ∈ H.padicIntegralGroup p := by
  -- As `k` has no pole, `X k` is a period frame for the filtration of `X` too.
  have frame : H.IsPeriodFrame b f h (X * (k.map 𝔮).map 𝔢) :=
    ⟨hX.noPole_mul hk, hX'.isFrobeniusImage⟩
  obtain ⟨u, hu, eq⟩ := frame.exists_eq_mul good hX
  rwa [map_injective (𝔮).injective (map_injective algebraMap_injective (mul_left_cancel eq))]

end IsPeriodFrame

end MinusculeChevalleyLattice
