import New.Period.Denominator.Torus.PlaceIndependence
import New.Period.Denominator.Envelope.OrbitNearParabolic
import Lib.Padic.Ramification.Ax

/-!
# A parabolic subalgebra that holds a Galois orbit modulo a large number

This file reduces the period bound, a bound for the denominator `N` of `U = [mt, mt]`, to showing
that a parabolic subalgebra holds the Galois orbit of a grading only modulo small numbers (we then
call it *preserved*). For two isogenous elliptic curves this is the passage to the kernel of the
isogeny, a point of `X₀(N)`. The notation is that of `Denominator.CrudeDenominator`, and `M ⊇ U` is
the envelope. `Λ` (`AdaptedLift`) is a point isogenous to `y` modulo `p` and fixed by a rational
torus `𝔷`, which `Λ.transport v` carries to `y`. A *grading* has integer eigenvalues, the *degrees*;
those `≥ 0` give its parabolic subalgebra `𝔭`.

Call `W`, prime to `p`, a *modulus* (`IsModulus`) for gradings `h, ν ∈ 𝔷_ℂ` if, at a fixed place
over each prime of `W`, the *Galois conjugates* `u h`, for `u` in the Galois image, have their
components of degree `-1` for `ν` in `W 𝒪ⁿ`; in use they then lie in `𝔭(ν) + W 𝒪ⁿ`. Only
pairs count in which `ν` has the degrees `-1, 0, 1` and some simple ideal of `M_ℂ` commutes with
neither (`IsParabolicDatum`). Main result (`den_le_of_forall_modulus_le`): if all moduli are small,
as `ModulusBound` shows, so is `N`. The torus has few bounded gradings, so the product `P` of the
largest moduli of all pairs is small. Suppose that a power of a small multiple of `P` leaves a large
entry of the projection onto `U` at a prime `l`. Then an approximate form of the theorem of Borel
and Tits gives `h`
(`IsRegularIn.exists_orbitNearParabolic`), and `ν` is a conjugate of the Hodge cocharacter. This
pair is preserved modulo `l P`, as absolute
values are discrete, so its largest modulus is not the largest.
-/

open Matrix Submodule LieLattice AbsoluteValue NumberField

noncomputable section

namespace HermitianDatum

variable {n : ℕ} {D : HermitianDatum n} {T : D.CongruenceTower} {σ τ : GrowthScale} {s : ℕ}
    {y : Fin n → ℝ}

namespace CongruenceTower.AdaptedLift

variable {k : IntermediateField ℚ ℂ} {M V : Submodule ℚ (Fin n → ℚ)}
  (Λ : T.AdaptedLift σ τ s k y M V) {l : ℕ} [Fact l.Prime] (v : PadicPlace l) {W : ℕ}
  {𝔢 : Submodule ℂ (Fin n → ℂ)} {h ν : Fin n → ℂ}

variable (𝔢) in
/-- A *parabolic datum* is a simple ideal `𝔢` of `M_ℂ` and a grading `a` in the torus `𝔷` of `Λ`,
with degrees at most `d` in absolute value, that moves `𝔢`: at each place `v` off `p` its image
under the isogeny (`Λ.transport v`) does not commute with `𝔢`. This excludes the trivial case
`a = 0`. A parabolic subalgebra is described by two such data with one ideal: `h` with the
generous bound `τ.dim (s + 10 ^ 3)`, and `ν` with the degrees `-1, 0, 1`. The congruence between
them is a separate condition (`IsModulus`). -/
structure IsParabolicDatum (d : ℕ) (a : Fin n → ℂ) :
    Prop extends D.IsSimpleIdeal M.complexSpan 𝔢 where
  mem_torus : a ∈ Λ.𝔷.complexSpan
  graded : D.IsBoundedGrading d a
  /-- The grading does not commute with the ideal. -/
  moves {l : ℕ} [Fact l.Prime] {v : PadicPlace l} : l ≠ Λ.p → Λ.transport v a ∉ 𝔢.centralizer

variable (𝔢 ν) in
/-- The component `ρ` of `ν` in the simple ideal `𝔢`: the element of the torus whose image at each
place off `p` is the projection to `𝔢` of the image of `ν` (`exists_transport_eq_proj`). It
remembers `𝔢`, and `ModulusBound` builds from it an algebra that contains `𝔢`. It may have
fractional degrees on `𝔤`: for the upper left `𝔢 = 𝔰𝔩₂` in `𝔰𝔩₃` and `ν = diag(2, -1, -1) / 3` it is
`diag(1, -1, 0) / 2`, of degree `1 / 2` on `E₁₃`. But a multiple is a grading
(`IsParabolicDatum.ρ_graded`). -/
def component : Fin n → ℂ := Classical.epsilon fun ρ ↦ ρ ∈ Λ.𝔷.complexSpan ∧
  ∀ {l} [Fact l.Prime] {v : PadicPlace l}, l ≠ Λ.p →
    Λ.transport v ρ = D.proj 𝔢 *ᵥ Λ.transport v ν

variable (W h ν) in
/-- At the place `v`, the components of degree `-1` for `ν` of the Galois conjugates of `h` are
multiples of `W`. In use `ν` has the degrees `-1, 0, 1`, so modulo `W` the conjugates lie in the
parabolic subalgebra of the degrees `≥ 0`. For `h = ν` in `𝔰𝔩₂` this holds if the Galois image lies
in `Γ₀(W)`. Two gradings occur because the argument of Borel and Tits gives `h`, while the later
estimates need the three degrees. -/
def PreservesParabolicAt : Prop :=
  ∀ u ∈ T.galoisImage k y, v.abs.supNorm
    (D.degreeProj (Λ.transport v ν) (-1) *ᵥ (v.actionAt u).1 *ᵥ Λ.transport v h) ≤ v.abs W

variable {Λ v}

namespace IsParabolicDatum

/-- Whether an element of the torus commutes with `𝔢` does not depend on the place off `p`. So a
grading moves `𝔢` if it does so at one such place. -/
theorem of_notMem {d a} (l_ne : l ≠ Λ.p) (ideal : D.IsSimpleIdeal M.complexSpan 𝔢)
    (mem_torus : a ∈ Λ.𝔷.complexSpan) (graded : D.IsBoundedGrading d (Λ.transport v a))
    (moves : Λ.transport v a ∉ 𝔢.centralizer) : Λ.IsParabolicDatum 𝔢 d a := { ideal with
  mem_torus
  graded := graded.of_actionAt
  moves {_ _ v'} off kills :=
    have same : Λ.centralizerAt v' 𝔢 = Λ.centralizerAt v 𝔢 := centralizerAt_eq off l_ne ideal
    moves (same.le ⟨mem_torus, kills⟩).2 }

variable (data : Λ.IsParabolicDatum 𝔢 1 ν)
include data

local notation "ρ" => component Λ 𝔢 ν

/-- The component `ρ` of `ν` in `𝔢` lies in the torus. -/
theorem ρ_mem : ρ ∈ Λ.𝔷.complexSpan :=
  (Classical.epsilon_spec (exists_transport_eq_proj data.1 data.mem_torus)).1

/-- Off `p` the image of `ρ` is the projection to `𝔢` of the image of `ν`. -/
theorem transport_eq (l_ne : l ≠ Λ.p) : Λ.transport v ρ = D.proj 𝔢 *ᵥ Λ.transport v ν :=
  (Classical.epsilon_spec (exists_transport_eq_proj data.1 data.mem_torus)).2 l_ne

/-- Off `p` the image of `ν` normalises `𝔢`. -/
theorem normal (l_ne : l ≠ Λ.p) : Λ.transport v ν ∈ 𝔢.normalizer :=
  Λ.isAdapted.torusAt_le_normalizer v l_ne data.1 (mem_map_of_mem data.mem_torus)

/-- Off `p` the image of `ρ` lies in `𝔢`. -/
theorem transport_mem (l_ne : l ≠ Λ.p) : Λ.transport v ρ ∈ 𝔢 :=
  data.transport_eq (v := v) l_ne ▸ orthogonalProj_mem _

/-- Off `p` the image of `ρ` does not commute with `𝔢`: that of `ν - ρ` does, and that of `ν` does
not. -/
theorem ρ_moves (l_ne : l ≠ Λ.p) : Λ.transport v ρ ∉ 𝔢.centralizer := fun kills ↦ by
  have rest : Λ.transport v ν - Λ.transport v ρ ∈ 𝔢.centralizer :=
    data.transport_eq (v := v) l_ne ▸ data.sub_proj_mem_centralizer (data.normal l_ne)
  exact data.moves l_ne (by simpa using add_mem rest kills)

/-- The vector `(9 n)! ρ` is a grading of bounded degrees, where `n = dim 𝔤`. A coweight is a
combination of coroots whose denominators are the Killing squares of the coroots. These are sums of
at most `n` squares of Cartan integers, so at most `9 n`. -/
theorem ρ_graded : D.IsBoundedGrading (τ.dim (s + 10 ^ 3)) ((9 * n).factorial • ρ) := by
  -- At a place off `p` the image of `ρ` is the component in `𝔢` of a grading with degrees `≤ 1`.
  -- The count of denominators makes `(9 n)!` times such a component a grading with degrees at most
  -- `2 n² (9 n)!` (`isBoundedGrading_factorial_smul_proj`).
  obtain ⟨⟨l, v⟩, l_ne : l ≠ Λ.p⟩ := PadicPlace.WithPrime.exists_ne Λ.p
  have graded : D.IsBoundedGrading (2 * n ^ 2 * (9 * n).factorial)
      (Λ.transport v ((9 * n).factorial • ρ)) := by
    rw [ToralLift.transport, mulVec_smul, ← ToralLift.transport, data.transport_eq l_ne]
    simpa only [mul_one] using
      data.isBoundedGrading_factorial_smul_proj (data.graded.actionAt v _) (data.normal l_ne)
  -- The scale `σ` passes products, powers and factorials (`absorbs`) of `n ≤ σ s` (`n_le`) in a
  -- few steps, which `small` counts. Each of its terms is below the next term of `τ.dim`.
  have hT := Λ.isBoundedQuasiSplit
  have absorbs := hT.absorbs.id_of_ack
  have n_le : n ≤ σ s := hT.isSmallWithSpecialBasePoint.sizeLE.dim_le
  exact graded.of_actionAt.mono <| hT.le_dim_succ <|
    show 2 * n ^ 2 * (9 * n).factorial ≤ σ (s + 999) by small

/-- The ideal `𝔢` is defined over the splitting field of the torus of the lift: an automorphism of
`ℂ` over this field, applied to the coordinates, maps `𝔢` into itself. -/
theorem ringEquiv_comp_mem {φ : ℂ ≃+* ℂ} (fixes : ∀ z ∈ D.splittingField Λ.𝔷, φ z = z) :
    ∀ z ∈ 𝔢, φ ∘ z ∈ 𝔢 := by
  -- Let `f` apply `φ`. The simple algebra `𝔢` normalises its preimage under `f`.
  let f := φ.toRingHom.compLeftₛₗ (Fin n)
  have bracket (x z) : f ⁅x, z⁆ = ⁅f x, f z⁆ := D.comp_lie x z φ.toRingHom
  have stable : 𝔢 ≤ (𝔢.comap f).normalizer := fun x hx ↦ comap_transporter_le bracket
    (data.normalizes (ringEquiv_comp_mem_complexSpan (data.le hx) φ))
  -- The vector `ρ` is defined over the splitting field, as its multiple by `(9 n)!` is.
  have coords (i) : ρ i ∈ D.splittingField Λ.𝔷 := by
    have multiple : ((9 * n).factorial • ρ) i ∈ D.splittingField Λ.𝔷 :=
      apply_mem_splittingField (data.ρ_graded.mem_cocharacters (nsmul_mem data.ρ_mem _)) i
    simpa [Nat.factorial_ne_zero] using div_mem multiple (natCast_mem _ (9 * n).factorial)
  -- Both spaces hold the image of `ρ` at a place `v ∘ φ` off `p`, which `f` maps to that at `v`.
  obtain ⟨⟨l, v⟩, l_ne : l ≠ Λ.p⟩ := PadicPlace.WithPrime.exists_ne Λ.p
  have image : f (Λ.transport (v.twist φ) ρ) = Λ.transport v ρ :=
    comp_actionAt_mulVec (PadicPlace.carries_twist fixes) coords
  have both : Λ.transport (v.twist φ) ρ ∈ 𝔢 ⊓ 𝔢.comap f := by
    rw [mem_inf, mem_comap, image]
    exact ⟨data.transport_mem l_ne, data.transport_mem l_ne⟩
  -- This vector moves `𝔢`, so is not zero. Hence the preimage contains the simple algebra `𝔢`.
  refine data.le_of_not_disjoint stable fun disjoint ↦ ?_
  have zero : Λ.transport (v.twist φ) ρ = 0 := disjoint.le_bot both
  exact data.ρ_moves l_ne (zero ▸ zero_mem _)

end IsParabolicDatum

/-- The splitting field of the torus is a number field. -/
instance : NumberField (D.splittingField Λ.𝔷) :=
  (Λ.isSmallNumberField_splittingField Λ.isBoundedQuasiSplit Λ.size_le).numberField

variable (Λ) in
/-- A small common denominator for the local estimates: the product of a factorial that is a
multiple of all integers bounded in terms of the Shimura variety (by terms `σ s` of a fast growing
sequence), the size of the lift (which clears the gradings in the torus), the denominator of the
projection onto `M`, and the discriminant of the splitting field of the torus. At a prime that does
not divide it the projection onto `M` is integral and the splitting field is unramified. -/
def commonDenominator : ℕ :=
  (σ (s + 500)).factorial * Λ.size * D.den M * (discr (D.splittingField Λ.𝔷)).natAbs

local notation "A" => Λ.commonDenominator

/-- **Discreteness improves the error.** Let `v` be a place over the prime `l`, `h` and `ν` gradings
in the torus, carried to `y` by the isogeny, and `A` the `commonDenominator`. Take the images of `h`
under the automorphisms of `𝔤_ℂ` that are integral at `v` and keep both `M_ℂ` and `[mt, mt]_ℂ`. Let
their components in the eigenspaces of `ad ν` for negative integers have norm below `|A W|`
(`OrbitNearParabolic`). Then the components for `-1` of the Galois conjugates of `h` have norm at
most `|l W|` (`PreservesParabolicAt`). -/
theorem preservesParabolicAt_of_orbitNearParabolic
    (hh : h ∈ D.cocharacters Λ.𝔷.complexSpan) (hν : ν ∈ D.cocharacters Λ.𝔷.complexSpan)
    (near : D.OrbitNearParabolic v.abs M.complexSpan (D.derivedMumfordTateAlgebra y).complexSpan
      (Λ.transport v h) (Λ.transport v ν) (v.abs (A * W : ℕ))) :
    Λ.PreservesParabolicAt v (l * W) h ν := by
  -- The gain: the entries lie in the completion of a field whose discriminant divides `A`.
  -- The Galois image keeps both algebras, so the component `w` of degree `-1` is small.
  intro u hu
  set w := D.degreeProj (Λ.transport v ν) (-1) *ᵥ (v.actionAt u).1 *ᵥ Λ.transport v h
  have lt : v.abs.supNorm w < v.abs (A * W : ℕ) := near _ (actionAt_mem_autGroup v u)
    (isBoundedWithInverse_actionAt v u).le
    (actionAt_mulVec_mem_complexSpan Λ.isNormalisedSubalgebra hu)
    (actionAt_mulVec_mem_complexSpan (isNormalisedSubalgebra_derivedMumfordTateAlgebra Λ.mem) hu)
    _ neg_one_lt_zero
  -- The entries of `w` lie in the completion of the splitting field `L`: they are fixed by each
  -- isometry `φ` of `ℂ` over `L`.
  let L := D.splittingField Λ.𝔷
  have w_fixed (φ) (isometry : φ ∈ v.decompositionGroup) (fixes : ∀ z ∈ L, φ z = z) :
      φ.toRingHom ∘ w = w := by
    -- The map `φ` fixes the images of gradings in the torus under `l`-adic maps.
    have fixed {a} (ha : a ∈ D.cocharacters Λ.𝔷.complexSpan) (κ : T.K) :
        φ.toRingHom ∘ ((v.actionAt κ).1 *ᵥ a) = (v.actionAt κ).1 *ᵥ a :=
      comp_actionAt_mulVec ⟨fixes, isometry⟩ (apply_mem_splittingField ha)
    -- So it fixes the image of `ν`, hence its projection, and the conjugate of the image of `h`.
    have proj_fixed : (D.degreeProj (Λ.transport v ν) (-1)).map φ.toRingHom =
        D.degreeProj (Λ.transport v ν) (-1) := by
      rw [(hν.2.map (actionAt_mem_autGroup v _)).map_degreeProj, fixed hν]
    have conj_fixed : φ.toRingHom ∘ ((v.actionAt u).1 *ᵥ Λ.transport v h) =
        (v.actionAt u).1 *ᵥ Λ.transport v h := by
      simpa only [map_mul, Units.val_mul, ← mulVec_mulVec] using fixed hh (u * Λ.w)
    rw [RingHom.comp_mulVec, proj_fixed, conj_fixed]
  -- An entry of `w / W` is below `|A|`, so below `|disc L|`, so at most `|l|` by discreteness.
  refine (supNorm_le_iff (v.abs.nonneg _)).2 fun i ↦ ?_
  have pos : 0 < v.abs W := v.abs.pos fun zero ↦ by simpa [zero] using supNorm_nonneg.trans_lt lt
  have small := calc v.abs (w i / W)
    _ < v.abs A := by simpa [div_lt_iff₀ pos] using (le_supNorm i).trans_lt lt
    _ ≤ v.abs (discr L).natAbs := IsNonarchimedean.abs_natCast_le_of_dvd Fact.out (dvd_mul_left ..)
  have le : v.abs (w i / W) ≤ v.abs l := v.abs_le_of_lt_abs_discr L
    (fun φ isometry fixes ↦ by simpa using congr($(w_fixed φ isometry fixes) i / W)) small
  simpa [div_le_iff₀ pos] using le

/-- **A pole gives a preserved parabolic.** Let `v` be a place over a prime `l ≠ p`, `W` a natural
number and `A` the common denominator. Suppose that `(A W) ^ σ (s + 450)` times the projection onto
the derived Mumford–Tate algebra is not integral at `v`; the exponent is not sharp. Then there are
gradings `h`, `ν` in the torus and a simple ideal `𝔢` of `M_ℂ` that commutes with neither
(`IsParabolicDatum`), such that at `v` the Galois conjugates of `h` lie modulo `l W` in the
parabolic subalgebra of `ν`. -/
theorem exists_preservesParabolicAt (l_ne : l ≠ Λ.p)
    (pole : 1 < v.abs ((A * W) ^ σ (s + 450) : ℕ) *
      v.abs.matrixNorm (D.proj (D.derivedMumfordTateAlgebra y).complexSpan)) :
    ∃ 𝔢 h ν, Λ.IsParabolicDatum 𝔢 (τ.dim (s + 10 ^ 3)) h ∧ Λ.IsParabolicDatum 𝔢 1 ν ∧
      Λ.PreservesParabolicAt v (l * W) h ν := by
  -- Let the image of the torus be the centraliser of `X`. The pole gives a grading `g ≠ 0` in `M_ℂ`
  -- that commutes with `X`. It moves some ideal `𝔢`.
  have hy : y ∈ D.domain := Λ.mem
  have hM := Λ.isSemisimpleSubalgebra_complexSpan
  obtain ⟨X, regular, torus : Λ.torusAt v = V.complexSpan ⊓ D.kerAd X⟩ :=
    Λ.exists_isRegularIn v l_ne
  have X_mem : X ∈ Λ.torusAt v := torus.ge ⟨Λ.mem_complexSpan_sup regular, lie_self X⟩
  have dvd : (σ (s + 500)).factorial * Λ.size * D.den M ∣ A * W := (dvd_mul_right ..).mul_right W
  obtain ⟨g, g_mem : g ∈ M.complexSpan ⊓ D.kerAd X, not_mem,
      grading : D.IsBoundedGrading (σ (s + 60)) g, orbit⟩ :=
    regular.exists_orbitNearParabolic (Λ.supNorm_le_of_mem_torusAt X_mem)
      Λ.isBoundedQuasiSplit.toIsSmall Λ.degreeHeightLE.1 Λ.toIsHull
      (isEnvelope_derivedMumfordTateAlgebra hy).toIsHull Λ.toIsHull.le dvd pole
  obtain ⟨𝔢, ideal, h_moves⟩ : ∃ 𝔢, D.IsSimpleIdeal M.complexSpan 𝔢 ∧ g ∉ 𝔢.centralizer := by
    by_contra! kills
    exact not_mem (by simp [hM.eq_zero_of_forall_isSimpleIdeal g_mem.1 kills])
  -- So does some conjugate `μ ∈ V_ℂ` of the Hodge cocharacter. The conjugates of `g` nearly lie in
  -- the parabolic subalgebra of `z = e μ`, for an inner map `e` of `M_ℂ`.
  obtain ⟨φ, μ_moves⟩ := exists_comp_hodgeCocharacter_notMem (Λ.not_le_centralizer ideal)
  set μ := φ ∘ hodgeCocharacter y
  have μ_short : D.IsBoundedGrading 1 μ := isBoundedGrading_comp_hodgeCocharacter hy φ
  have μ_mem : μ ∈ V.complexSpan :=
    piBaseChange_mono Λ.mumfordTateAlgebra_le (comp_hodgeCocharacter_mem_mumfordTateAlgebra φ)
  obtain ⟨e, he, central : e.1 *ᵥ μ ∈ (M.complexSpan ⊓ D.kerAd X).centralizer,
      near : D.OrbitNearParabolic _ _ _ g (e.1 *ᵥ μ) (v.abs (A * W : ℕ))⟩ :=
    orbit μ (μ_short.mem_cocharacters (Λ.complexSpan_sup_le_normalizer μ_mem))
  -- The map `e` keeps the degrees, the algebra `V_ℂ` and the centraliser of `𝔢`.
  have short : D.IsBoundedGrading 1 (e.1 *ᵥ μ) := μ_short.map (elementaryGroup_le_autGroup he)
  have z_mem : e.1 *ᵥ μ ∈ V.complexSpan :=
    mulVec_mem_of_mem_elementaryGroup
      (Λ.envelope_le.trans Λ.normalizer_complexSpan_eq_self.ge) he μ μ_mem
  have ν_moves : e.1 *ᵥ μ ∉ 𝔢.centralizer := fun kills ↦ μ_moves <| by
    simpa using mulVec_mem_of_mem_elementaryGroup
      (ideal.normalizes.trans normalizer_le_normalizer_centralizer) (inv_mem he) _ kills
  -- Both `g` and `z` commute with `X`, so are images of gradings `h` and `ν` in the torus.
  generalize e.1 *ᵥ μ = z at *
  obtain ⟨h, h_mem, rfl : Λ.transport v h = g⟩ := torus.ge ⟨Λ.envelope_le g_mem.1, g_mem.2⟩
  obtain ⟨ν, ν_mem, rfl : Λ.transport v ν = z⟩ :=
    torus.ge ((Λ.inf_centralizer_eq regular).le ⟨z_mem, central⟩)
  have hh : Λ.IsParabolicDatum 𝔢 (τ.dim (s + 10 ^ 3)) h := .of_notMem l_ne ideal h_mem
    (grading.mono (Λ.isBoundedQuasiSplit.le_dim_succ (by small))) h_moves
  have hν : Λ.IsParabolicDatum 𝔢 1 ν := .of_notMem l_ne ideal ν_mem short ν_moves
  exact ⟨𝔢, h, ν, hh, hν, preservesParabolicAt_of_orbitNearParabolic
    (hh.graded.mem_cocharacters h_mem) (hν.graded.mem_cocharacters ν_mem) near⟩

variable (Λ)

open PadicPlace (chosen)

variable (h ν) in
/-- The number `W` is a *modulus* for `h` and `ν` if it is prime to `p`, and the Galois conjugates
of `h` lie in the parabolic subalgebra of `ν` modulo `W`, at the chosen place over each prime of `W`
(`PadicPlace.chosen`). The model is an elliptic curve whose Galois image is upper triangular modulo
`W`, a point of `X₀(W)`. -/
structure IsModulus (W : ℕ) : Prop where
  not_dvd : ¬ Λ.p ∣ W
  preserves : ∀ (l : ℕ) [Fact l.Prime], l ∣ W → Λ.PreservesParabolicAt (chosen l) W h ν

variable {Λ}

theorem IsModulus.pos (modulus : Λ.IsModulus h ν W) : 0 < W :=
  Nat.pos_of_ne_zero fun zero ↦ modulus.not_dvd (by simp [zero])

/-- To pass from a modulus `W` to `l W`, for a prime `l ≠ p`, it suffices to look at `l`, which is a
unit at the other places. -/
theorem IsModulus.mul (modulus : Λ.IsModulus h ν W) (l_ne : l ≠ Λ.p)
    (kept : Λ.PreservesParabolicAt (chosen l) (l * W) h ν) : Λ.IsModulus h ν (l * W) := by
  have other {r : ℕ} (prime : r.Prime) (ne : r ≠ l) : ¬ r ∣ l :=
    mt (Nat.prime_dvd_prime_iff_eq prime Fact.out).1 ne
  refine ⟨Λ.prime.out.not_dvd_mul (other Λ.prime.out l_ne.symm) modulus.not_dvd,
    fun r prime r_dvd ↦ ?_⟩
  obtain rfl | ne := eq_or_ne r l
  · exact kept
  have not_dvd : ¬ r ∣ l := other prime.out ne
  have unit : (chosen r).abs l = 1 := (chosen r).isPadic_abs.apply_natCast_eq_one_iff.2 not_dvd
  simpa [PreservesParabolicAt, unit] using
    modulus.preserves r ((prime.out.dvd_mul.1 r_dvd).resolve_left not_dvd)

/-- **The largest moduli clear the denominator.** For each pair of gradings `h`, `ν` that form
parabolic data with a common simple ideal (`IsParabolicDatum`), let `P` be a multiple of the largest
number modulo which the Galois conjugates of `h` lie in the parabolic subalgebra of `ν`
(`IsModulus`). Let `A` be the common denominator (`commonDenominator`). Then the denominator of the
projection onto the derived Mumford–Tate algebra divides `(A P) ^ σ (s + 450)`; the exponent is not
sharp. -/
theorem den_dvd_pow_of_isGreatest_isModulus {P : ℕ}
    (multiple : ∀ {𝔢 h ν}, Λ.IsParabolicDatum 𝔢 1 ν → Λ.IsParabolicDatum 𝔢 (τ.dim (s + 10 ^ 3)) h →
      ∃ W, IsGreatest {W | Λ.IsModulus h ν W} W ∧ W ∣ P) :
    D.den (D.derivedMumfordTateAlgebra y) ∣ (A * P) ^ σ (s + 450) := by
  -- Otherwise a pole remains at some prime `l`. It is not `p`, which does not divide the
  -- denominator.
  refine D.den_dvd_of_locally_integral fun l prime ↦ ⟨chosen l, le_of_not_gt fun pole ↦ ?_⟩
  have off : l ≠ Λ.p := fun eq ↦ pole.not_ge <| by
    have unit := (chosen l).isPadic_abs.apply_natCast_eq_one_iff.2 (eq ▸ Λ.not_dvd)
    grw [D.matrixNorm_proj_le, unit, (chosen l).abs_natCast_le_one, inv_one, mul_one]
  -- Some pair is preserved modulo `l P` at `l`. So `l` times its largest modulus `W` is a modulus.
  obtain ⟨𝔢, h, ν, hh, hν, kept⟩ := exists_preservesParabolicAt off pole
  obtain ⟨W, ⟨modulus, largest⟩, W_dvd⟩ := multiple hν hh
  have larger : Λ.IsModulus h ν (l * W) := modulus.mul off fun u hu ↦ (kept u hu).trans
    (IsNonarchimedean.abs_natCast_le_of_dvd Fact.out (mul_dvd_mul_left l W_dvd))
  have lt : W < l * W := lt_mul_of_one_lt_left modulus.pos prime.out.one_lt
  exact lt.not_ge (largest larger)

variable (Λ)

/-- **If all moduli are small, so is the denominator.** Let `N` be the denominator of the projection
onto the derived Mumford–Tate algebra, and let `t ≥ s + 1100`. Suppose that `W ≤ τ t` for each
modulus `W`, that is, each number prime to `p` modulo which the Galois conjugates of a grading `h`
of the torus lie in the parabolic subalgebra of a grading `ν` (`IsParabolicDatum`, `IsModulus`).
Then `N ≤ τ (t + 3)`. The offset `1100` leaves room for the number of gradings of bounded degrees in
the torus. -/
theorem den_le_of_forall_modulus_le {t} (le : s + 1100 ≤ t)
    (bound : ∀ {𝔢 h ν W}, Λ.IsParabolicDatum 𝔢 1 ν → Λ.IsParabolicDatum 𝔢 (τ.dim (s + 10 ^ 3)) h →
      Λ.IsModulus h ν W → W ≤ τ t) :
    D.den (D.derivedMumfordTateAlgebra y) ≤ τ (t + 3) := by
  -- For each pair `c = (h, ν)` let `W c` be the largest modulus up to `τ t`; the number `1` is a
  -- modulus.
  classical
  let W (c : _ × _) := Nat.findGreatest (Λ.IsModulus c.1 c.2) (τ t)
  have modulus (c) : Λ.IsModulus c.1 c.2 (W c) := Nat.findGreatest_spec (τ.one_le t)
    ⟨Λ.prime.out.not_dvd_one, fun _ prime ↦ (absurd · prime.out.not_dvd_one)⟩
  -- The torus has few bounded gradings, so the product `P` over the pairs of them is small.
  have hT := Λ.isBoundedQuasiSplit
  have absorbs := hT.dimAbsorbs_two_pow
  obtain ⟨𝒢, card, mem_iff⟩ := D.isKilling.exists_finset_isBoundedGrading_card_le
    (fun _ ha _ ↦ Λ.isTorusAt.lie_eq_zero ha) (τ.dim (s + 1000))
  have count : (𝒢 ×ˢ 𝒢).card ≤ τ.dim (s + 1100) := by
    grw [Finset.card_product, card]
    small [hT.sizeLE_dim.dim_le]
  let P := ∏ c ∈ 𝒢 ×ˢ 𝒢, W c
  have P_le := calc P
    _ ≤ τ t ^ (𝒢 ×ˢ 𝒢).card := Finset.prod_le_pow_card _ _ _ fun _ _ ↦ Nat.findGreatest_le _
    _ ≤ τ (t + 1) := τ.pow_le_size_succ_of_le_dim le_rfl (count.trans (τ.dim_mono le))
  -- If the pair gives parabolic data, all its moduli are at most `τ t`, so `W c` is the largest.
  have dvd : D.den (D.derivedMumfordTateAlgebra y) ∣ (A * P) ^ σ (s + 450) :=
    den_dvd_pow_of_isGreatest_isModulus fun {𝔢 h ν} hν hh ↦
      ⟨W (h, ν), ⟨modulus (h, ν), fun _ other ↦ Nat.le_findGreatest (bound hν hh other) other⟩,
        Finset.dvd_prod_of_mem W <| Finset.mk_mem_product
          (mem_iff.2 ⟨hh.mem_torus, hh.graded⟩)
          (mem_iff.2 ⟨hν.mem_torus, hν.graded.mono (by small)⟩)⟩
  -- The number `A` is small too.
  have A_le : A ≤ τ (s + 700) := by
    unfold commonDenominator
    small [Λ.size_le, Λ.den_envelope_le, hT.size_le_dim (s + 500),
      (Λ.isSmallNumberField_splittingField hT Λ.size_le).natAbs_discr_le]
  have A_pos : 0 < A := by
    unfold commonDenominator
    positivity [Λ.size_pos, (D.proj M).den_pos, discr_ne_zero (D.splittingField Λ.𝔷)]
  have P_pos : 0 < P := Finset.prod_pos fun c _ ↦ (modulus c).pos
  have AP_le : A * P ≤ τ (t + 2) := τ.mul_le (A_le.trans (τ.mono (by omega))) P_le
  calc _ ≤ (A * P) ^ σ (s + 450) :=
        Nat.le_of_dvd (by positivity) dvd
    _ ≤ τ (t + 3) :=
        τ.pow_le_size_succ_of_le_dim AP_le ((hT.size_le_dim _).trans (τ.dim_mono (by omega)))

end CongruenceTower.AdaptedLift

end HermitianDatum
