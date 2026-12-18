import New.Period.Denominator.Envelope.Existence
import New.Period.Denominator.Envelope.BorelTits

/-!
# A pole of a projection gives a parabolic subalgebra that nearly holds a Galois orbit

This file is the step of the period bound that turns a large denominator of `U = [mt, mt]` into a
parabolic subalgebra that nearly holds the Galois orbit of a grading, as the Galois image at a point
of `X₀(W)` is triangular modulo `W`. The notation is that of `Denominator.CrudeDenominator`, and `𝔤`
is quasi-split at all primes (`CongruenceTower.IsSmall`). `v` is a place over `l`, and `V ⊇ U` a
*hull*, a rational semisimple algebra that has the centraliser of `U` and normalises those of the
Hodge ideals (`IsHull`). `X` is a regular element of the Lie algebra of the `l`-adic Galois image
(`IsRegularIn`), so its centraliser `𝔱` in `V_ℂ` is a Cartan subalgebra. A *grading* `h` has `ad h`
diagonalisable with integer eigenvalues, the *degrees*. The number `N` is a multiple of
`(σ (s + 500))! * q * den V`, whose factors clear the constants of the tower (bounded by the term
`σ s` of a fast growing sequence), the gradings in the torus of `X` and the projection onto `V`. The
offsets added to `s` are not sharp.

Main result (`IsRegularIn.exists_orbitNearParabolic`): let `W ≤ V` be a second hull. If the Killing
projection onto `W` has an entry of large `l`-adic size (a *pole*), then some grading `h ∈ 𝔱` lies
outside `W_ℂ`, and its conjugates under the integral automorphisms that keep `V_ℂ` and `W_ℂ` nearly
lie in a parabolic subalgebra of each type. Replace `X` by a nearly integral grading in `U_ℂ` with
the same centraliser in `V_ℂ`, and apply the approximate theorem of Borel and Tits (`BorelTits`).
`Parabolic.PreservedParabolic` takes `W = U`, and `SmallEnvelope.Main` concludes that a hull between
`𝔱` and `V_ℂ` has no pole.
-/

open Matrix Submodule AbsoluteValue

variable {n s l : ℕ} [Fact l.Prime] {v : PadicPlace l}

/-- If the conjugates of `g` lie in the parabolic subalgebra of `z` up to an error below `r`, so do
those of each multiple `M • g` with `M : ℕ`. -/
theorem LieLattice.OrbitNearParabolic.nsmul {L : LieLattice n} {V W g z r}
    (near : L.OrbitNearParabolic v.abs V W g z r) (M : ℕ) :
    L.OrbitNearParabolic v.abs V W (M • g) z r := fun u hu u_le keeps_V keeps_W j neg ↦ by
  rw [← Nat.cast_smul_eq_nsmul ℂ, mulVec_smul, mulVec_smul, supNorm_smul]
  exact (mul_le_of_le_one_left supNorm_nonneg v.abs_natCast_le_one).trans_lt
    (near u hu u_le keeps_V keeps_W j neg)

/-- **Parabolic subalgebras of each type.** Let the conjugates of `h ∈ V` under the integral
automorphisms that keep `V` and `W` lie, up to an error below `r`, in the parabolic subalgebra of
each coweight that no wall separates from the coweight `ν`. Let `ad z` keep `V` and be
diagonalisable with integer eigenvalues. Then some inner conjugate `g z` commutes with the Cartan
subalgebra, and its parabolic subalgebra holds the conjugates of `h` up to an error below `r`. -/
theorem LieLattice.Frame.exists_orbitNearParabolic {L : LieLattice n} {V W m r} (G : L.Frame ℂ V m)
    {h ν} (mem : h ∈ V)
    (near : ∀ μ, G.H.SameSide ν μ → L.OrbitNearParabolic v.abs V W h (G.coweight μ) r) :
    ∀ z ∈ L.cocharacters V.normalizer, ∃ g ∈ L.elementaryGroup V,
      g.1 *ᵥ z ∈ G.cartan.centralizer ∧ L.OrbitNearParabolic v.abs V W h (g.1 *ᵥ z) r := by
  -- The conjugates of `z` act on `V` as a Weyl orbit of coweights. One of them is such a `μ`.
  intro z hz
  obtain ⟨μ, side, g, hg, acts⟩ : ∃ μ, G.H.SameSide ν μ ∧ ∃ g ∈ L.elementaryGroup V,
      g.1 *ᵥ z - G.coweight μ ∈ V.centralizer := by
    obtain ⟨μ, orbit⟩ := G.exists_weylOrbit_conjugates hz.2 hz.1
    obtain ⟨w, -, side⟩ := G.H.exists_mem_reflectionGroup_sameSide μ ν
    exact ⟨w μ, side, orbit w⟩
  have central : g.1 *ᵥ z ∈ G.cartan.centralizer :=
    mem_transporter_of_sub_mem_centralizer acts G.isCartanIn.le
      (G.isCartanIn.le_centralizer (G.coweight_mem_cartan μ))
  refine ⟨g, hg, central, fun u hu u_le keeps_V keeps_W j neg ↦ ?_⟩
  -- Both have the same components on `V`.
  rw [G.degreeProj_mulVec_eq acts (keeps_V h mem)]
  exact near μ side u hu u_le keeps_V keeps_W j neg

namespace HermitianDatum.CongruenceTower

variable {q N : ℕ} {D : HermitianDatum n} {T : D.CongruenceTower} {σ : GrowthScale} {y : Fin n → ℝ}
  {X : Fin n → ℂ} {k : IntermediateField ℚ ℂ} {V W : Submodule ℚ (Fin n → ℚ)}

/-- **A pole gives a parabolic subalgebra.** Let `𝔤` be quasi-split at all primes and the constants
of the tower at most `σ s` (`CongruenceTower.IsSmall`). Let `X` be a regular element of the Lie
algebra of the `l`-adic Galois image at the algebraic point `y`. Let `W ≤ V` be rational semisimple
algebras that contain `U = [mt, mt]`, have its centraliser and normalise those of the Hodge ideals
(`IsHull`), and let `𝔱` be the Cartan subalgebra of `V_ℂ` that commutes with `X`. Let `q` clear the
denominators of the gradings that act by polynomials in `ad X`. Let `N` be a multiple of a large
factorial, of `q` and of the denominator of `V`, and let a high power of `N` times the Killing
projection onto `W` not be integral at `v`. Then some cocharacter `h` of `𝔱` with bounded
eigenvalues lies outside `W_ℂ`. Moreover, each cocharacter `z` that normalises `V_ℂ` has an inner
conjugate `g z` that commutes with `𝔱`, and whose parabolic subalgebra holds, up to an error below
`|N|`, the conjugates of `h` under the integral automorphisms that keep `V_ℂ` and `W_ℂ`. -/
theorem _root_.LieLattice.IsRegularIn.exists_orbitNearParabolic
    (regular : D.IsRegularIn (T.galoisLieAlgebraAt v y) X)
    (integral : ∀ ν ∈ D.cocharacters (D.polynomialsIn (D.ad ℂ X)), v.abs.supNorm ν ≤ (v.abs q)⁻¹)
    (hT : T.IsSmall σ s) (hy : T.IsDefinedOver k y) (hV : D.IsHull y V)
    (hW : D.IsHull y W) (le : W ≤ V) (dvd : (σ (s + 500)).factorial * q * D.den V ∣ N)
    (pole : 1 < v.abs (N ^ σ (s + 450) : ℕ) * v.abs.matrixNorm (D.proj W.complexSpan)) :
    let 𝔱 := V.complexSpan ⊓ D.kerAd X
    ∃ h ∈ 𝔱, h ∉ W.complexSpan ∧ D.IsBoundedGrading (σ (s + 60)) h ∧
      ∀ z ∈ D.cocharacters V.complexSpan.normalizer, ∃ g ∈ D.elementaryGroup V.complexSpan,
        g.1 *ᵥ z ∈ 𝔱.centralizer ∧
          D.OrbitNearParabolic v.abs V.complexSpan W.complexSpan h (g.1 *ᵥ z) (v.abs N) := by
  -- Take a Chevalley basis `G` of `V_ℂ` through `𝔱`. Some grading in the derived Galois algebra has
  -- the centraliser `𝔱`, so is a regular coweight `η`. Its degrees are small.
  intro 𝔱
  have hσ := hT.absorbs.id_of_ack
  have size := hT.isSmallWithSpecialBasePoint.sizeLE.toSizeLE
  have n_le := size.dim_le
  have cartan : D.IsCartanIn V.complexSpan 𝔱 := hV.isCartanIn_inf_kerAd hT hy regular
  obtain ⟨G, eq : G.cartan = 𝔱⟩ := cartan.exists_cartan_eq hV.isSemisimpleSubalgebra_complexSpan
  obtain ⟨x, mem, graded, ker_eq : V.complexSpan ⊓ D.kerAd x = 𝔱, polynomial⟩ :=
    hV.exists_inf_kerAd_eq hT hy regular
  obtain ⟨η, rfl⟩ := G.exists_eq_coweight
    ((ker_eq.trans eq.symm).le ⟨hV.derivedGaloisLieAlgebra_le mem, lie_self x⟩) graded
  have η_small : ∀ i, |G.H.degree η i| ≤ σ (s + 295) :=
    G.abs_degree_le (graded.mono (by small)) (by simp)
  -- The number `N` clears the denominators of `η`, of the projection onto `V` and of the constants.
  have pos : 0 < N := N.pos_of_ne_zero fun zero ↦ by
    simp [zero, Nat.ne_zero_of_lt (σ.one_le _), one_pos.not_gt] at pole
  have clears {b : ℕ} (b_dvd : b ∣ N) : (v.abs b)⁻¹ ≤ v.abs (N : ℂ)⁻¹ := by
    simpa using v.inv_abs_le_of_dvd b_dvd pos
  have η_le : v.abs.supNorm (G.coweight η) ≤ v.abs (N : ℂ)⁻¹ :=
    calc _ ≤ (v.abs q)⁻¹ := integral _ (graded.mem_cocharacters (polynomial ⟨mem, lie_self _⟩))
      _ ≤ _ := clears (dvd_of_mul_left_dvd (dvd_of_mul_right_dvd dvd))
  have proj_le : v.abs.matrixNorm (D.proj V.complexSpan) ≤ v.abs (N : ℂ)⁻¹ :=
    (D.matrixNorm_proj_le V v).trans (clears (dvd_of_mul_left_dvd dvd))
  have integers (k : ℕ) (k_pos : 0 < k) (k_le : k ≤ 2 ^ σ (s + 295 + 155)) :
      (v.abs k)⁻¹ ≤ v.abs (N : ℂ)⁻¹ := clears <|
    calc k ∣ (σ (s + 500)).factorial := Nat.dvd_factorial k_pos (k_le.trans (by small))
      _ ∣ N := dvd_of_mul_right_dvd (dvd_of_mul_right_dvd dvd)
  have large : v.abs (N : ℂ)⁻¹ ^ σ (s + 450) < v.abs.matrixNorm (D.proj W.complexSpan) := by
    simpa [inv_lt_iff_one_lt_mul₀', pos.ne'] using pole
  -- So the approximate theorem, at the level `t` with `t + 155 = s + 450`, gives a coweight `ν`.
  have η_regular : G.H.IsRegular η := G.isRegular_iff.2 (ker_eq.trans eq.symm)
  have η_mem : G.coweight η ∈ W.complexSpan := hW.derivedGaloisLieAlgebra_le mem
  obtain ⟨ν, ν_le : ∀ i, |G.H.degree ν i| ≤ (8 ^ n : ℕ), notMem : G.coweight ν ∉ W.complexSpan,
      near⟩ :=
    G.exists_coweight_of_pow_lt_matrixNorm_proj hσ (size.mono (by small)) (by small) D.isKilling
      hW.isSemisimpleSubalgebra_complexSpan (piBaseChange_mono le) η_regular η_mem η_small
      integers η_le proj_le large
  rw [map_inv₀, inv_inv] at near
  -- Its multiple by `M = (9 n)!` is a grading.
  let M := (9 * n).factorial
  have multiple : D.IsBoundedGrading (σ (s + 60)) (M • G.coweight ν) :=
    (G.isBoundedGrading_factorial_smul ν_le).mono (by small)
  replace notMem : M • G.coweight ν ∉ W.complexSpan := by
    rwa [← Nat.cast_smul_eq_nsmul ℂ, smul_mem_iff _ (mod_cast Nat.factorial_ne_zero _)]
  rw [← eq]
  exact ⟨_, nsmul_mem (G.coweight_mem_cartan ν) M, notMem, multiple, G.exists_orbitNearParabolic
    (nsmul_mem (G.mulVec_mem _) M) fun μ side ↦ (near μ side).nsmul M⟩

end HermitianDatum.CongruenceTower
