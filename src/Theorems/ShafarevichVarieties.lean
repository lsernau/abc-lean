import New.Faltings.Shafarevich.GeneralType.Main
import New.Faltings.Shafarevich.Hypersurfaces.Main

/-!
# The Shafarevich conjecture for hypersurfaces and for varieties of general type

Let `K` be a number field of discriminant `D` and `S` a finite set of its primes. Smooth varieties
in a given projective space, cut out by forms of a given degree `d` and with good reduction outside
`S` as embedded varieties, fall into finitely many classes: hypersurfaces with `d ≥ 3` up to
projective equivalence, varieties of general type up to birational equivalence, canonically
polarised varieties and minimal surfaces of general type up to isomorphism, always over `K`.

The results are effective. Put `c = 1 + ∑_{v ∈ S} log N v + log |D|`. There are at most `exp (κ c)`
classes. A hypersurface, after a linear change of variables, and a variety of general type, through
a birational hypersurface model, have equations of height at most `κ c`. Here `κ` is a power of
`2 [K : ℚ]` whose exponent is a value of Ackermann's function `ack` that depends only on `d` and the
number of variables. Heights are logarithmic and relative to `K`. The notions are in
`Definitions.Variety.Hypersurface` and `Definitions.Variety.SmoothProjective`; they are not compared
formally with those of schemes.
-/

open MvPolynomial NumberField IsDedekindDomain Module Real Height ProjectiveIdeal
open Ideal (absNorm)

namespace Theorems

/-! ### Hypersurfaces -/

/-- **The Shafarevich conjecture for hypersurfaces** (formulated by Javanpeykar and Loughran, 2017).
Let `d ≥ 3`. Up to scaling and linear changes of variables over `K` there are finitely many forms of
degree `d` in `n` variables with good reduction outside `S`. The case of binary forms goes back to
Birch and Merriman (1972). -/
theorem shafarevich_hypersurfaces {K : Type} [Field K] [NumberField K]
    (S : Finset (HeightOneSpectrum (𝓞 K))) (n : ℕ) {d : ℕ} (three_le : 3 ≤ d) :
    ∃ T : Finset (MvPolynomial (Fin n) K),
      ∀ F : MvPolynomial (Fin n) K, F.IsHomogeneous d → (∀ v ∉ S, F.HasGoodReduction v) →
        ∃ (a : Kˣ) (g : GL (Fin n) K), a • aeval g.val.toMvPolynomial F ∈ T :=
  (Shafarevich.Hypersurface.exists_finset_card_le_exp_cond n S three_le).imp fun _ ↦ And.right

/-- **The Shafarevich conjecture for hypersurfaces, with a count.** The number of classes is at most
`exp (κ c)`, where `κ = (2 [K : ℚ]) ^ ack 8 (n + d)` and `c = 1 + ∑_{v ∈ S} log N v + log |D|`. -/
theorem shafarevich_hypersurfaces_count {K : Type} [Field K] [NumberField K]
    (S : Finset (HeightOneSpectrum (𝓞 K))) (n : ℕ) {d : ℕ} (three_le : 3 ≤ d) :
    ∃ T : Finset (MvPolynomial (Fin n) K),
      T.card ≤ exp ((2 * finrank ℚ K) ^ ack 8 (n + d) *
        (1 + ∑ v ∈ S, log (absNorm v.asIdeal) + log |(discr K : ℝ)|)) ∧
      ∀ F : MvPolynomial (Fin n) K, F.IsHomogeneous d → (∀ v ∉ S, F.HasGoodReduction v) →
        ∃ (a : Kˣ) (g : GL (Fin n) K), a • aeval g.val.toMvPolynomial F ∈ T :=
  Shafarevich.Hypersurface.exists_finset_card_le_exp_cond n S three_le

/-- **A height bound of Szpiro type for hypersurfaces.** A form of degree `d ≥ 3` in `n` variables
with good reduction outside `S` has, after scaling and a linear change of variables over `K`,
coefficients of height at most `κ c`, where `κ = (2 [K : ℚ]) ^ ack 8 (n + d)` and
`c = 1 + ∑_{v ∈ S} log N v + log |D|`. -/
theorem shafarevich_hypersurfaces_effective {K : Type} [Field K] [NumberField K]
    (S : Finset (HeightOneSpectrum (𝓞 K))) {n d : ℕ} (three_le : 3 ≤ d)
    {F : MvPolynomial (Fin n) K} (homogeneous : F.IsHomogeneous d)
    (good : ∀ v ∉ S, F.HasGoodReduction v) :
    ∃ (a : Kˣ) (g : GL (Fin n) K), ∀ α,
      logHeight₁ ((a • aeval g.val.toMvPolynomial F).coeff α) ≤ (2 * finrank ℚ K) ^ ack 8 (n + d) *
        (1 + ∑ v ∈ S, log (absNorm v.asIdeal) + log |(discr K : ℝ)|) :=
  Shafarevich.Hypersurface.exists_logHeight₁_coeff_le three_le homogeneous good

/-! ### Varieties of general type, up to birational equivalence -/

/-- **A Shafarevich theorem for embedded varieties of general type.** The smooth, geometrically
integral varieties of general type and dimension `n` in `ℙ^(N-1)` over `K` that are cut out by forms
of degree `d` and have good reduction outside `S` lie in finitely many birational classes over `K`.
Good reduction is that of the embedded variety: the closure in projective space is smooth after a
linear change of coordinates that may depend on the prime. -/
theorem shafarevich_generalType {K : Type} [Field K] [NumberField K]
    (S : Finset (HeightOneSpectrum (𝓞 K))) (N n d : ℕ) :
    ∃ T : Finset (Ideal (MvPolynomial (Fin N) K)),
      ∀ I, IsSmoothVariety n d I → IsOfGeneralType I →
        (∀ v ∉ S, HasSmoothReduction n I v) → ∃ J ∈ T, IsSmoothVariety n d J ∧ Birational I J := by
  obtain ⟨T, -, mem⟩ := Shafarevich.exists_finset_birational_card_le_exp_ack S
    (P := IsOfGeneralType (N := N)) (n := n) (d := d) fun _ _ ↦ id
  refine ⟨T, fun I hI general good ↦ ?_⟩
  obtain ⟨J, mem, hJ, -, birational⟩ := mem I hI general good
  exact ⟨J, mem, hJ, birational⟩

/-- **The number of birational classes** in `shafarevich_generalType` is at most `exp (κ c)`, where
`κ = (2 [K : ℚ]) ^ ack (3 N + 10) (N + d + 2)` and `c = 1 + ∑_{v ∈ S} log N v + log |D|`. -/
theorem shafarevich_generalType_count {K : Type} [Field K] [NumberField K]
    (S : Finset (HeightOneSpectrum (𝓞 K))) (N n d : ℕ) :
    ∃ T : Finset (Ideal (MvPolynomial (Fin N) K)),
      T.card ≤ exp ((2 * finrank ℚ K) ^ ack (3 * N + 10) (N + d + 2) *
        (1 + ∑ v ∈ S, log (absNorm v.asIdeal) + log |(discr K : ℝ)|)) ∧
      ∀ I, IsSmoothVariety n d I → IsOfGeneralType I →
        (∀ v ∉ S, HasSmoothReduction n I v) → ∃ J ∈ T, IsSmoothVariety n d J ∧ Birational I J := by
  obtain ⟨T, card_le, mem⟩ := Shafarevich.exists_finset_birational_card_le_exp_ack S
    (P := IsOfGeneralType (N := N)) (n := n) (d := d) fun _ _ ↦ id
  refine ⟨T, card_le, fun I hI general good ↦ ?_⟩
  obtain ⟨J, mem, hJ, -, birational⟩ := mem I hI general good
  exact ⟨J, mem, hJ, birational⟩

/-- **A height bound of Szpiro type for varieties of general type.** A variety as in
`shafarevich_generalType` is birational over `K` to an affine hypersurface `χ = 0` of dimension `n`:
its function field `R` has `n + 1` generators `t` whose relations are the multiples of `χ`. The
degree of `χ` is at most `E = ack (3 N + 10) (N + d + 2)`, and its coefficients have height at most
`(2 [K : ℚ]) ^ E · c` with `c = 1 + ∑_{v ∈ S} log N v + log |D|`. The hypersurface may be singular,
and nothing is said about the height of the given embedding. -/
theorem shafarevich_generalType_effective {K : Type} [Field K] [NumberField K]
    (S : Finset (HeightOneSpectrum (𝓞 K))) {N n d : ℕ} {I : Ideal (MvPolynomial (Fin N) K)}
    (smooth : IsSmoothVariety n d I) (generalType : IsOfGeneralType I)
    (good : ∀ v ∉ S, HasSmoothReduction n I v) :
    ∃ (R : Type) (_ : Field R) (_ : Algebra K R) (x : Fin N → R) (t : Fin (n + 1) → R)
      (χ : MvPolynomial (Fin (n + 1)) K),
      IsGenericZero I x ∧ IntermediateField.adjoin K (Set.range t) = ⊤ ∧
      χ ≠ 0 ∧ (∀ P, aeval t P = 0 ↔ χ ∣ P) ∧
      χ.totalDegree ≤ ack (3 * N + 10) (N + d + 2) ∧
      ∀ α, logHeight₁ (χ.coeff α) ≤ (2 * finrank ℚ K) ^ ack (3 * N + 10) (N + d + 2) *
        (1 + ∑ v ∈ S, log (absNorm v.asIdeal) + log |(discr K : ℝ)|) :=
  Shafarevich.exists_hypersurfaceModel_logHeight₁_le smooth generalType good

/-! ### Canonically polarised varieties and minimal surfaces, up to isomorphism -/

/-- **The Shafarevich conjecture for embedded canonically polarised varieties.** The smooth,
geometrically integral varieties of dimension `n` in `ℙ^(N-1)` over `K` with ample canonical class
that are cut out by forms of degree `d` and have good reduction outside `S`, as embedded varieties,
lie in finitely many isomorphism classes over `K`. The embedding need not be pluricanonical, and the
reductions need not be canonically polarised. The bounds `N` and `d` stand in for a fixed Hilbert
polynomial; the passage from abstract smooth models to embedded ones is not formalised. For curves
this is the embedded form of the conjecture of Shafarevich (1962) proved by Faltings (1983). -/
theorem shafarevich_canonicallyPolarised {K : Type} [Field K] [NumberField K]
    (S : Finset (HeightOneSpectrum (𝓞 K))) (N n d : ℕ) :
    ∃ T : Finset (Ideal (MvPolynomial (Fin N) K)),
      ∀ I, IsSmoothVariety n d I → IsCanonicallyPolarised n I →
        (∀ v ∉ S, HasSmoothReduction n I v) → ∃ J ∈ T, IsSmoothVariety n d J ∧ Isomorphic I J :=
  (Shafarevich.exists_finset_isomorphic_card_le_exp_ack S N n d).imp fun _ ↦ And.right

/-- **The number of isomorphism classes** in `shafarevich_canonicallyPolarised` is at most
`exp (κ c)`, where `κ = (2 [K : ℚ]) ^ ack (3 N + 10) (N + d + 2)` and
`c = 1 + ∑_{v ∈ S} log N v + log |D|`. -/
theorem shafarevich_canonicallyPolarised_count {K : Type} [Field K] [NumberField K]
    (S : Finset (HeightOneSpectrum (𝓞 K))) (N n d : ℕ) :
    ∃ T : Finset (Ideal (MvPolynomial (Fin N) K)),
      T.card ≤ exp ((2 * finrank ℚ K) ^ ack (3 * N + 10) (N + d + 2) *
        (1 + ∑ v ∈ S, log (absNorm v.asIdeal) + log |(discr K : ℝ)|)) ∧
      ∀ I, IsSmoothVariety n d I → IsCanonicallyPolarised n I →
        (∀ v ∉ S, HasSmoothReduction n I v) → ∃ J ∈ T, IsSmoothVariety n d J ∧ Isomorphic I J :=
  Shafarevich.exists_finset_isomorphic_card_le_exp_ack S N n d

/-- **The Shafarevich conjecture for embedded minimal surfaces of general type.** The smooth,
geometrically integral surfaces of general type in `ℙ^(N-1)` over `K` with semiample canonical class
(for these surfaces this means minimal) that are cut out by forms of degree `d` and have good
reduction outside `S`, as embedded varieties, lie in finitely many isomorphism classes over `K`. -/
theorem shafarevich_minimalSurfaces {K : Type} [Field K] [NumberField K]
    (S : Finset (HeightOneSpectrum (𝓞 K))) (N d : ℕ) :
    ∃ T : Finset (Ideal (MvPolynomial (Fin N) K)),
      ∀ I, IsSmoothVariety 2 d I → IsOfGeneralType I → HasSemiampleCanonicalClass 2 I →
        (∀ v ∉ S, HasSmoothReduction 2 I v) → ∃ J ∈ T, IsSmoothVariety 2 d J ∧ Isomorphic I J :=
  (Shafarevich.exists_finset_surface_card_le_exp_ack S N d).imp fun _ ↦ And.right

/-- **The number of isomorphism classes** in `shafarevich_minimalSurfaces` is at most `exp (κ c)`,
where `κ = (2 [K : ℚ]) ^ ack (3 N + 10) (N + d + 2)` and `c = 1 + ∑_{v ∈ S} log N v + log |D|`. -/
theorem shafarevich_minimalSurfaces_count {K : Type} [Field K] [NumberField K]
    (S : Finset (HeightOneSpectrum (𝓞 K))) (N d : ℕ) :
    ∃ T : Finset (Ideal (MvPolynomial (Fin N) K)),
      T.card ≤ exp ((2 * finrank ℚ K) ^ ack (3 * N + 10) (N + d + 2) *
        (1 + ∑ v ∈ S, log (absNorm v.asIdeal) + log |(discr K : ℝ)|)) ∧
      ∀ I, IsSmoothVariety 2 d I → IsOfGeneralType I → HasSemiampleCanonicalClass 2 I →
        (∀ v ∉ S, HasSmoothReduction 2 I v) → ∃ J ∈ T, IsSmoothVariety 2 d J ∧ Isomorphic I J :=
  Shafarevich.exists_finset_surface_card_le_exp_ack S N d

end Theorems
