import New.Period.Denominator.Torus.AdaptedLift

/-!
# One rational torus gives the centralisers of Frobenius at all places

This file constructs the lift with which the rest of the period bound works (`AdaptedLift`). Its one
rational torus gives the torus of Frobenius at all primes, so that they can be compared; for an
ordinary elliptic curve it is the complex multiplication of the canonical lift. Notation and the
words *small* and *crude* are as in `Denominator.CrudeDenominator`. `M ⊇ [mt, mt]` is a small
envelope, `V = M + Z(V)` a small algebra that contains `mt` (`HasSmallEnvelope`), and `𝔳 = V_ℂ`.
A *lift* (`ToralLift`) is a point isogenous to `y` modulo `p` and fixed by a rational torus, which
the isogeny maps into `𝔤_ℂ` at each place over `l ≠ p` (`torusAt`). In this file `v` is the place
over `p`, and `w` runs over the other places.

Main result (`exists_torusAt_eq`): for a Frobenius element `u` at a small prime `p`, with `log u`
regular and in the torus of some small lift (`IsRegularFrobenius`), there is a small lift at `p`
whose torus has, at each place `w` off `p`, the image `S w`, the centraliser of `log u` in `𝔳`. Such
`p` and `u` exist, so `y` has an adapted lift (`nonempty_adaptedLift`, used in `Denominator.Main`).
At split places (`AtSplitPlaces`) the torus `S w` splits over `ℚ_l`, and a generic cocharacter `ν`
generates it: it consists of the `z` with `ad z` a polynomial in `ad ν` (`exists_isCentralGrading`).
This is the input of `HasReductionAt.exists_toralLift` (`ToralLift.Main`), which gives a small lift
whose torus maps into `S w` at all places and contains the polynomials in `ad ν` at one. All `S w`
are conjugate, so by dimension the image is `S w` everywhere.
-/

open Matrix Submodule

namespace HermitianDatum.CongruenceTower.HasSmallEnvelope

variable {n : ℕ} {D : HermitianDatum n} {T : D.CongruenceTower} {σ τ : GrowthScale} {s : ℕ}
  {k : IntermediateField ℚ ℂ} {y : Fin n → ℝ} {M V : Submodule ℚ (Fin n → ℚ)}
  (h : T.HasSmallEnvelope σ τ s k y M V)
include h

local notation "𝔳" => complexSpan V

/-- What commutes with the projection onto `𝔳` normalises `𝔳`, so lies in it. -/
theorem commutant_proj : D.commutant ((D.proj V).map (↑)) = 𝔳 := by
  rw [show (D.proj V).map (↑) = D.proj 𝔳 from D.map_proj V ℂ,
    D.commutant_proj h.nondegenerateOn_sup, h.normalizer_complexSpan_eq_self]

/-- **Field automorphisms act on cocharacters by inner automorphisms.** An automorphism `φ` of `ℂ`
that fixes the splitting field of one Cartan subalgebra `C` of `V` acts on the cocharacters in each
Cartan subalgebra `S` of `𝔳` as an inner automorphism of `M_ℂ`. For `𝔰𝔩₂` the cocharacters in `S`
are the integer multiples of one of them, `η`; if `φ` keeps `S`, it takes `η` to `± η`. -/
theorem exists_inner_eq_ringEquiv_on_cocharacters {C S} (split_cartan : D.IsCartanIn V C)
    (cartan : D.IsCartanIn 𝔳 S) {φ : ℂ ≃+* ℂ} (split : ∀ a ∈ D.splittingField C, φ a = a) :
    ∃ e ∈ D.elementaryGroup M.complexSpan, ∀ a ∈ D.cocharacters S, e.1 *ᵥ a = φ ∘ a := by
  -- Write `S = g C_ℂ` with `g` inner, and take `e = φ(g) g⁻¹`.
  obtain ⟨g, hg, rfl⟩ := h.exists_map_eq split_cartan.piBaseChange cartan
  let e := g.map φ.toRingHom * g⁻¹
  have inner : e ∈ D.elementaryGroup M.complexSpan := mul_mem (D.map_mem_elementaryGroup _
    (fun _ ↦ (M.ringEquiv_comp_mem_complexSpan · φ)) hg) (inv_mem hg)
  refine ⟨e, inner, fun a ha ↦ ?_⟩
  -- Write `a = g c` for a cocharacter `c` of `C`, which `φ` fixes.
  obtain ⟨c, mem, rfl⟩ := D.exists_mem_cocharacters (D.elementaryGroup_le_autGroup hg) ha
  have fixed : φ ∘ c = c := funext fun i ↦ split _ (apply_mem_splittingField mem i)
  calc e.1 *ᵥ g.1 *ᵥ c
    _ = (g.map φ.toRingHom).1 *ᵥ c := by rw [Units.val_mul, ← mulVec_mulVec, g.inv_mulVec_mulVec]
    _ = (g.map φ.toRingHom).1 *ᵥ φ ∘ c := by rw [fixed]
    _ = φ ∘ (g.1 *ᵥ c) := (φ.toRingHom.comp_mulVec ..).symm

/-- **One `l`-adic grading generates the centraliser of `log u`.** Let a grading `η` over `ℤ_l`
generate the torus of `X = log u`, and let `l` split one Cartan subalgebra of `V`. Then one grading
`ν` over `ℤ_l` generates the centraliser `S` of `X` in `𝔳 = V_ℂ`: it consists of the `z` with `ad z`
a polynomial in `ad ν`. For `𝔳 = 𝔰𝔩₂` and a Frobenius element that is diagonal over `ℤ_l`, take
`ν = diag(1, -1)`.

Here `T.IsCentralGrading w u ν A S` says that the grading `ν` is defined over `ℤ_l`, is fixed by
`u`, generates a space `S` that contains `X`, and is central in the algebra of the vectors that
commute with `X` and the matrix `A`. Here `A` is the projection onto `𝔳`, and what commutes with it
is `𝔳` (`commutant_proj`), so this algebra is `S` itself. The hypotheses are these. The element `u`
lies in the Galois image over a field `K`, and `X` is regular at the place `w` over `l`. The grading
`η` is central for `A = 0` and generates the torus of `X`
(`ToralLift.atSplitPlaces_isCentralGrading`). The splitting field of the Cartan subalgebra `C` of
`V` lies in `ℚ_l`. To make `ν` integral, `l` divides neither the denominator of `𝔳`, nor the Killing
discriminant, nor `(2 · 8 ^ n)!`, where `8 ^ n` bounds degrees. -/
theorem exists_isCentralGrading {l : ℕ} [Fact l.Prime] {w : PadicPlace l} {K u C η}
    (hu : u ∈ T.galoisImage K y) (regular : D.IsRegularIn (T.galoisLieAlgebraAt w y) (T.logAt w u))
    (central : T.IsCentralGrading w u η 0 (D.polynomialsIn (D.ad ℂ (T.logAt w u))))
    (cartan : D.IsCartanIn V C) (split : ∀ a ∈ D.splittingField C, a ∈ w.ofPadic.range)
    (good : D.HasGoodReductionUpTo w.abs (8 ^ n) 1) (not_dvd : ¬ l ∣ D.den V) :
    ∃ ν, T.IsCentralGrading w u ν (D.proj V) (𝔳 ⊓ D.kerAd (T.logAt w u)) := by
  -- As `η` generates the torus of `X`, it lies in `𝔳`, has the centraliser of `X` and is regular in
  -- `M`.
  set X := T.logAt w u
  have normal : normalizer 𝔳 = 𝔳 := h.normalizer_complexSpan_eq_self
  have X_mem : X ∈ 𝔳 := h.mem_complexSpan_sup regular
  have η_graded := central.isBoundedGrading
  have polynomial : η ∈ D.polynomialsIn (D.ad ℂ X) :=
    central.polynomialsIn_eq.le (D.self_mem_polynomialsIn η)
  have ker_eq : D.kerAd η = D.kerAd X := le_antisymm
    (D.kerAd_le_of_mem_adjoin (central.polynomialsIn_eq.ge central.logAt_mem))
    (D.kerAd_le_of_mem_adjoin polynomial)
  have η_mem : η ∈ 𝔳 := normal.le (mulVec_mem_of_mem_adjoin_singleton polynomial (normal.ge X_mem))
  have toral : D.IsCartanIn M.complexSpan (M.complexSpan ⊓ D.kerAd η) :=
    ker_eq ▸ h.isCartanIn_inf_kerAd regular
  -- Let the grading `ν` generate the centraliser `S` of `η` in `𝔳`, a Cartan subalgebra.
  let S := 𝔳 ⊓ D.kerAd η
  have S_cartan : D.IsCartanIn 𝔳 S := by simpa only [← ker_eq] using h.isCartanIn_sup regular
  obtain ⟨ν, graded, generates : D.polynomialsIn (D.ad ℂ ν) = S⟩ :=
    S_cartan.exists_polynomialsIn_eq D.isKilling normal
  have ν_mem : ν ∈ S := generates.le (D.self_mem_polynomialsIn ν)
  have ν_cocharacter : ν ∈ D.cocharacters S := graded.mem_cocharacters ν_mem
  have η_cocharacter : η ∈ D.cocharacters S := η_graded.mem_cocharacters ⟨η_mem, lie_self η⟩
  -- An inner map of `M_ℂ` that fixes `η` fixes `S` pointwise. So a map that fixes `η` and acts on
  -- the cocharacters in `S` as an inner map fixes `ν`.
  have rigid (f : (Fin n → ℂ) → Fin n → ℂ) (fixes : f η = η)
      (inner : ∃ e ∈ D.elementaryGroup M.complexSpan, ∀ a ∈ D.cocharacters S, e.1 *ᵥ a = f a) :
      f ν = ν := by
    obtain ⟨e, he, acts⟩ := inner
    have le := h.complexSpan_sup_le_normalizer
    rw [← acts ν ν_cocharacter]
    exact h.isSemisimpleSubalgebra_complexSpan.mulVec_eq_self he (le η_mem) toral
      ((acts η η_cocharacter).trans fixes) ν ⟨le ν_mem.1, ν_mem.2⟩
  -- This applies to `u`, which acts on `𝔳` as an inner map.
  obtain ⟨e, he, agrees⟩ := h.exists_mem_elementaryGroup w hu
  have fixes_ν : (w.actionAt u).1 *ᵥ ν = ν :=
    rigid ((w.actionAt u).1 *ᵥ ·) central.fixes ⟨e, he, fun a ⟨mem, _⟩ ↦ agrees a mem.1⟩
  -- It applies to the isometries at `w`, which fix `ℚ_l`, so `η` and the splitting field. So `ν` is
  -- `l`-adic.
  have η_padic : ∀ i, η i ∈ w.padicInt := central.mem_padicInt
  have fixed (φ) (hφ : φ ∈ w.decompositionGroup) : φ ∘ ν = ν :=
    rigid (φ ∘ ·) (funext fun i ↦ w.apply_eq_of_mem_range_ofPadic hφ (η_padic i).2)
      (h.exists_inner_eq_ringEquiv_on_cocharacters cartan S_cartan fun a mem ↦
        w.apply_eq_of_mem_range_ofPadic hφ (split a mem))
  have rational (i) : ν i ∈ w.ofPadic.range :=
    w.mem_range_ofPadic fun φ hφ ↦ congrFun (fixed φ hφ) i
  -- As `η` and the projection onto `𝔳` are integral, so is `ν`, by duality.
  have integral : w.abs.supNorm η ≤ 1 :=
    (w.abs.supNorm_le_iff zero_le_one).2 fun i ↦ (η_padic i).1
  have proj_le : w.abs.matrixNorm (D.proj 𝔳) ≤ 1 := by
    simpa [w.isPadic_abs.apply_natCast_eq_one_iff.2 not_dvd] using
      D.matrixNorm_proj_le V w
  have ν_le : w.abs.supNorm ν ≤ 1 :=
    good.supNorm_le_one_of_isCartanIn η_graded integral h.nondegenerateOn_sup
      (normal.ge η_mem) proj_le S_cartan ν ν_cocharacter
  rw [← ker_eq]
  exact ⟨ν, {
    isBoundedGrading := graded
    mem_padicInt i := ⟨(w.abs.le_supNorm i).trans ν_le, rational i⟩
    fixes := fixes_ν
    polynomialsIn_eq := generates
    logAt_mem := ⟨X_mem, ker_eq.ge (lie_self _)⟩
    mem_commutant := h.commutant_proj.ge ν_mem.1
    le_kerAd := by
      rw [h.commutant_proj, ← ker_eq]
      exact fun _ ↦ S_cartan.lie_eq_zero ν_mem }⟩

section

variable {L₀ : T.ToralLift y} {u : T.K}
  (frobenius : L₀.IsRegularFrobenius u) (L₀_le : L₀.size ≤ τ s)
include frobenius L₀_le

/-- Let `u` be a Frobenius element at `p` with `log u` regular off `p`, in the torus of a lift `L₀`
of size at most `τ s`. There is a short list of algebraic numbers of small degree and height
(`AtSplitPlaces`), which split this torus and a small Cartan subalgebra of `V`, such that at each
place off `p` whose `ℤ_l` contains them the conclusion of `exists_isCentralGrading` holds: for some
grading `ν` over `ℤ_l` that `u` fixes, the centraliser of `log u` in `𝔳` consists of the `z` with
`ad z` a polynomial in `ad ν`. -/
theorem atSplitPlaces_isCentralGrading : τ.AtSplitPlaces (s + 3000) fun w ↦ w.l ≠ L₀.p →
    ∃ ν, T.IsCentralGrading w.v u ν (D.proj V) (𝔳 ⊓ D.kerAd (T.logAt w.v u)) := by
  -- Let the place split the torus of `L₀` and a small Cartan subalgebra of `V`, and let the
  -- prime be large and prime to the denominators.
  have hT := h.isBoundedQuasiSplit
  have gradings : τ.AtSplitPlaces (s + 101) fun w ↦ T.logAt w.v u ∈ L₀.torusAt w.v →
      ∃ η, T.IsCentralGrading w.v u η 0 (D.polynomialsIn (D.ad ℂ (T.logAt w.v u))) :=
    L₀.atSplitPlaces_isCentralGrading hT (by small)
  obtain ⟨C, cartan, small⟩ := h.exists_isCartanIn
  have splits : τ.AtSplitPlaces (s + 127) fun w ↦
      ∀ a ∈ D.splittingField C, a ∈ w.v.ofPadic.range := small.expSameDim.atSplitPlaces_mem_range
  have reductions : τ.AtSplitPlaces (s + 420) fun w ↦
      D.HasGoodReductionUpTo w.v.abs (8 ^ n) 1 ∧ ¬ w.l ∣ D.den V :=
    hT.atSplitPlaces_hasGoodReductionUpTo.and_not_dvd (D.proj V).den_pos
      (h.den_sup_le.trans (by small))
  -- Join the three lists of numbers. Fix a place that splits them all.
  refine (gradings.and (splits.and reductions)).mono (by omega) ?_
  rintro ⟨l, w⟩ ⟨grading, split, good, not_dvd⟩ (ne : l ≠ L₀.p)
  obtain ⟨η, central⟩ := grading (frobenius.logAt_mem l w ne)
  obtain ⟨v, reduces⟩ := frobenius.exists_hasReductionAt
  exact h.exists_isCentralGrading reduces.mem_galoisImage
    (frobenius.isRegularIn l w ne) central cartan split good not_dvd

open Module in
/-- **One rational torus gives all centralisers of `log u`.** Let `u` be a Frobenius element at
`p` with `log u` regular, and in the torus of a given lift of size at most `τ s`, at all places off
`p` (`IsRegularFrobenius`). There is a point fixed by a rational torus `𝔷`, with data that stand for
an isogeny to `y` modulo `p` (`ToralLift`), such that at each place off `p` they take `𝔷_ℂ` onto the
centraliser of `log u` in `𝔳 = V_ℂ`. Its size is at most `τ (s + 5200)`; the numeral adds up the
steps of the sequence `τ` that the lemmas use. -/
theorem exists_torusAt_eq : ∃ L : T.ToralLift y, L.size ≤ τ (s + 5200) ∧ L.p = L₀.p ∧
    ∀ (l : ℕ) [Fact l.Prime] (w : PadicPlace l), l ≠ L₀.p →
      L.torusAt w = 𝔳 ⊓ D.kerAd (T.logAt w u) := by
  -- Let `S w` be the centraliser of `log u` at the place `w`. The torus of a small lift maps into
  -- `S w` at all places and onto it at some `w₀`.
  let S {l} [Fact l.Prime] (w : PadicPlace l) := 𝔳 ⊓ D.kerAd (T.logAt w u)
  obtain ⟨v, reduces⟩ := frobenius.exists_hasReductionAt
  obtain ⟨L, size_le, p_eq, le, w₀, ne₀, fills : S w₀.v ≤ L.torusAt w₀.v⟩ :=
    reduces.exists_toralLift (h.isBoundedQuasiSplit.mono le_self_add)
      (by small [L₀.p_le.trans L₀_le]) h.isNormalisedSubalgebra_sup.isHodgeMatrix_proj
      (by small [h.den_sup_le]) (h.atSplitPlaces_isCentralGrading frobenius L₀_le)
  refine ⟨L, size_le, p_eq, fun l _ w ne ↦ ?_⟩
  have inside : L.torusAt w ≤ S w := by simpa only [h.commutant_proj] using (le l w ne).2
  -- The centralisers at `w₀` and `w` are conjugate. Compare dimensions.
  obtain ⟨g, -, eq : (S w₀.v).map g.1.mulVecLin = S w⟩ := h.exists_map_eq
    (h.isCartanIn_sup (frobenius.isRegularIn _ w₀.v ne₀))
    (h.isCartanIn_sup (frobenius.isRegularIn l w ne))
  refine eq_of_le_of_finrank_le inside ?_
  calc finrank ℂ (S w) ≤ finrank ℂ (S w₀.v) := by grw [← eq, finrank_map_le]
    _ ≤ finrank ℂ (L.torusAt w₀.v) := finrank_mono fills
    _ = finrank ℂ (L.torusAt w) := L.finrank_torusAt.trans L.finrank_torusAt.symm

end

/-- **Adapted lifts exist.** Let `τ s` bound `y`, a semisimple `M ⊇ [mt, mt]` and an algebra
`V = M + Z(V)` that contains `mt` (`HasSmallEnvelope`). Then `y` has an `AdaptedLift`: there are a
prime `p` and a point fixed by a rational torus `𝔷`, with data that stand for an isogeny to `y`
modulo `p` (`ToralLift`). At each place over `l ≠ p` they take `𝔷_ℂ` onto the centraliser in `V_ℂ`
of a regular element of the complex Lie algebra of the `l`-adic Galois image. The prime and the
denominators of the torus and the isogeny are at most `τ (s + 10 ^ 10 + 2500 + 5200)`; the numerals
count the steps for the Frobenius element and for the two lifts. -/
theorem nonempty_adaptedLift :
    Nonempty (T.AdaptedLift σ τ (s + 10 ^ 10 + 2500 + 5200) k y M V) := by
  -- Take a regular Frobenius element `u` at a small prime, in the torus of a small lift `L₀`.
  obtain ⟨L₀, u, frobenius, off, L₀_le⟩ :=
    exists_isRegularFrobenius h.isBoundedQuasiSplit h.degreeHeightLE
      (Nat.card_primeFactors_le_of_le_two_pow (den_pos _) h.den_le)
  have not_dvd : ¬ L₀.p ∣ D.den (D.derivedMumfordTateAlgebra y) :=
    (off <| L₀.prime.out.mem_primeFactors · (den_pos _).ne')
  -- At the same prime take the lift `L` whose torus is the centraliser of `log u` in `𝔳`.
  replace h := h.mono (t := s + 10 ^ 10 + 2500) (by omega)
  obtain ⟨L, size_le, same : L.p = L₀.p, torus⟩ := h.exists_torusAt_eq frobenius L₀_le
  have regular := frobenius.isRegularIn
  rw [← same] at regular not_dvd torus
  -- At each place `w` off the prime, `log u` is the regular element that is asked for.
  exact ⟨{ L, h.mono le_self_add with
    size_le, not_dvd
    exists_isRegularIn w ne := ⟨T.logAt w u, regular _ w ne, torus _ w ne⟩ }⟩

end HermitianDatum.CongruenceTower.HasSmallEnvelope
