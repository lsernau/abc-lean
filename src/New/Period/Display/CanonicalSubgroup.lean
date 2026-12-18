import Lib.Padic.Ring.AnnulusRing
import New.Period.Display.FrobeniusStructure

/-!
# The analogue of the canonical subgroup

This file extends the lift of Frobenius by a Hecke map from the ordinary locus of a Shimura variety
to nearly ordinary points, as the canonical subgroup does on modular curves; no subgroup is built.
Let `p` be a large split prime of good reduction (`DeRhamPrime`), `O` the integers of `ℂ` at a place
`v` above `p`, and `c` an affine chart of the integral model. A *framed point* is a point of `c`
with a basis of the de Rham fibre after inverting `p`; the connection transports it to congruent
points, and a lift of Frobenius on the completed chart gives it an image. The Hecke map `β`
(`frobeniusStep`) takes an ordinary one to its *parent* (`IsParent`), a transport of the image.
Write Frobenius as `u μ(p)`, with `μ` the Hodge cocharacter and `u` integral; the *Hasse invariant*
`h` is the minor of `u` on the tangent directions. **Main result**, known for elliptic curves
(`exists_isHeckeTranslate_frobeniusStep`): at a point over `O` of a family over `A` that is generic
modulo `p`, if `p ∤ h ^ 3`, then `β` still takes the point to a transport of its Frobenius image.
Idea: on the annulus `|p| < |h| ^ 2`, with ring `A⟦p / h ^ 2⟧`, transport the image until its Hodge
filtration is that of the family. This ring embeds in the completion at the generic point modulo
`p`, where the result is the parent. `Display.FrobeniusIsogeny` uses this to divide Frobenius by
isogenies.

Reference: Katz, p-adic properties of modular schemes and modular forms, 1973, Thm 3.1 (Lubin).
-/

open Matrix MinusculeChevalleyLattice ChevalleyLattice Chart.FrobeniusStructure
  NilpotentDividedPowers

noncomputable section

variable {n m p : ℕ} [Fact p.Prime] {v : PadicPlace p}

/-- Transport to the standard filtration, for images of points under Frobenius. Let `A` be a
`p`-torsion free, `p`-adically complete ring, `𝔤_A` the split Lie algebra `H` over `A`, filtered by
`μ`, `a` a flat bundle of Lie algebras of type `H` with Hodge filtration over the ring `R`, and `w`
a point over `A` with a matrix that identifies the fibre with `(A ⊗ ℚ)ⁿ`.
Let `u` be an automorphism of `𝔤_A` such that `u μ(p)` takes `𝔤_A` onto the integral fibre and,
modulo `p`, the filtration of `μ` to the Hodge filtration. Let `ε` times the Hasse invariant of `u`
be `p`, where `p ∣ ε ^ (p - 2)` if `p` is odd (`NilpotentDividedPowers`), so that transport modulo
`ε` converges. Then the connection transports `w` modulo `ε` to a point whose Hodge filtration is
exactly that of `μ`. -/
theorem MinusculeChevalleyLattice.Chart.IsStandardIn.exists_flag_eq_of_hasseInvariant_mul_eq
    {H : MinusculeChevalleyLattice n m} {R A : Type} [CommRing R] [CommRing A] [IsPadicRing p A]
    {a : H.Chart p R} {w : Framed n R A} {u} (hu : u ∈ H.autGroup A)
    (standard : a.IsStandardIn w (u.rationalize * H.cocharacterAtPrime p H.μ)) {ε : A}
    [NilpotentDividedPowers p (.span {ε})] (eq : H.hasseInvariant u.1 * ε = p) :
    ∃ x, a.IsParallelTransport w x (.span {ε}) ∧
      x.flag H = (1 : GL (Fin n) (Rationalization A)) := by
  -- Over `F = A ⊗ ℚ` the invariant is a unit, so some `u exp Z` preserves the filtration.
  let F := Rationalization A
  let j := algebraMap A F
  have good := a.isLargeCharacteristic.map w.x
  have unit : IsUnit (H.hasseInvariant (u.1.map j)) := isUnit_of_dvd_unit
    ⟨j ε, by simp [map_hasseInvariant, ← map_mul, eq]⟩ (.natCast p)
  obtain ⟨Z, filtered : u.map j * H.translation Z ∈ H.parabolic F H.μ⟩ :=
    (exists_mul_translation_mem_filtered_iff (good.map j) (H.map_mem_autGroup j hu)).2 unit
  -- Then `b + M Z = 0`, for the translation part `b` and the tangent block `M` of `u`. By Cramer's
  -- rule `p Z = ε Y` with `Y` integral.
  let M := H.tangentBlock u.1
  have zero : j ∘ H.translationPart u + M.map j *ᵥ Z = 0 := by
    simpa only [translationPart_mul_translation (good.map j), translationPart_map] using!
      funext (translationPart_mem filtered.2)
  let Y := -M.adjugate *ᵥ H.translationPart u
  have Z_eq : (IsUnit.natCast (A := F) p).unit.1 • Z = j ∘ (ε • Y) := by
    rw [← smul_mulVec, j.comp_mulVec, eq_neg_of_add_eq_zero_left zero, mulVec_neg, mulVec_mulVec,
      ← Matrix.map_mul, smul_mul_assoc, neg_mul, adjugate_mul, smul_neg, smul_smul, mul_comm ε,
      show M.det * ε = p from eq]
    simp [smul_eq_diagonal_mul]
  -- So `u μ(p) exp (ε Y) = u exp Z μ(p)` preserves the filtration, and modulo `ε` it still gives
  -- the lattice and the Hodge filtration of `w`.
  replace filtered : u.map j * H.cocharacterAtPrime p H.μ * (H.translation (ε • Y)).map j ∈
      H.parabolic F H.μ := by
    rw [map_translation good, ← Z_eq, mul_assoc, cocharacter_mul_translation_smul, ← mul_assoc]
    exact mul_mem filtered (levi_le_parabolic cocharacter_mem_gradedAut)
  obtain ⟨x, parallel, exact⟩ := ((standard.mono span_le).mul
    (translation_smul_mem_parahoric (Z := Y) (a := ε) good)).exists_isParallelTransport
  exact ⟨x, parallel, exact.flag_eq.trans
    (MinusculeChevalleyLattice.Flag.eq_of_mem_filtered (mul_mem (inv_mem filtered) (one_mem _)))⟩

namespace HermitianDatum.CongruenceTower.DeRhamPrime.Chart

variable {D : HermitianDatum n} {T : D.CongruenceTower} [T.IsCanonical] [T.GoodReduction v]
  {e : T.DeRhamPrime v m} {c : e.Chart}

open MvPowerSeries in
/-- Let `K` be an algebraically closed field of characteristic `p`, and `x` a point of the chart
over `W(K)`. At its Taylor expansion, a point over `A = W(K)⟦X⟧`, some frame `h` identifies the
fibre with the split Lie algebra over `A`, and the Hodge filtration with that of `μ`. This is
`IsStandardIn` for the identity matrix `1` and the zero ideal `⊥`: exactly, not only modulo `p`. -/
theorem exists_isStandardIn_taylor {K : Type} [Field K] [CharP K p] [IsAlgClosed K]
    (x : c.ring →+* WittVector p K) : ∃ h, c.bundle.IsStandardIn ⟨c.bundle.taylor x, h⟩ 1 ⊥ := by
  -- The fibre is split over the residue field `K`, and the splitting lifts by completeness.
  let π : MvPowerSeries (Fin D.dim) (WittVector p K) →+* K :=
    WittVector.constantCoeff.comp constantCoeff
  have onto : Function.Surjective π :=
    (WittVector.constantCoeff_surjective p).comp fun a ↦ ⟨C a, rfl⟩
  have complete : IsAdicComplete (RingHom.ker π) (MvPowerSeries (Fin D.dim) (WittVector p K)) :=
    isAdicComplete_comap_constantCoeff (RingHom.ker WittVector.constantCoeff)
  exact c.bundle.exists_isStandardIn _ onto (c.bundle.isSplitBracket_of_isAlgClosed _)

local notation "image" => Chart.FrobeniusStructure.image (Chart.frobeniusStructure c)
local notation "μ" => e.hodge.cocharacterAtPrime p e.hodge.μ

/-- **Near the ordinary locus `frobeniusStep` gives a parallel transport of the Frobenius image.**
Let `y` be a point with a basis of the fibre, over a `p`-adic domain `A` in which `p` is prime, that
reduces to the generic point of the chart modulo `p` (`IsGenericIdeal`). Let the standard basis give
the Hodge filtration of `y`, exactly, and let `u μ(p)` give the lattice and the filtration modulo
`p` of its image under Frobenius, `u` an automorphism of `𝔤_A`. Let `θ : A → O` be a point at which
`p` does not divide the cube of the Hasse invariant of `u`, its minor on the tangent directions.
Then `frobeniusStep`, the Hecke map that lifts Frobenius on the ordinary locus, carries the framed
point `θ(y)` to a parallel transport of the Frobenius image of `θ(y)` modulo `dividedPowerIdeal`,
the ideal of a `(p - 2)`-th root of `p`. This imitates the congruence between Frobenius and the
quotient by the canonical subgroup on modular curves. -/
theorem exists_isHeckeTranslate_frobeniusStep {A : Type} [CommRing A] [IsDomain A] [IsPadicRing p A]
    [(Ideal.span {(p : A)}).IsPrime] {y : Framed m c.ring A}
    (generic : c.IsGenericIdeal ((Ideal.span {(p : A)}).comap y.x)) {u}
    (flag : y.flag e.hodge = (1 : GL (Fin m) (Rationalization A))) (hu : u ∈ e.hodge.autGroup A)
    (standard : c.bundle.IsStandardIn (image y) (u.rationalize * μ)) {θ : A →+* v.ring}
    (near : ¬↑p ∣ θ (e.hodge.hasseInvariant u.1) ^ 3) :
    ∃ w, c.bundle.IsParallelTransport (image (y.map θ)) w v.dividedPowerIdeal ∧
      c.IsHeckeTranslate c e.frobeniusStep (y.map θ) w := by
  -- In the completion `π` at the generic point modulo `p` the family has a parent `y'`, and the
  -- Hasse invariant `h` is a unit.
  obtain ⟨_, _, _, π, saturated, units, y', -, parent : IsParent (y.map π) y', -⟩ :=
    exists_isParent_overlap (one_mem _) generic (.of_mem_inertiaGroup (one_mem _))
  have link : c.IsHeckeTranslate c e.frobeniusStep (y.map π) y' := parent.isHeckeTranslate
  set h := e.hodge.hasseInvariant u.1
  have prime : ¬↑p ∣ h := fun dvd ↦ near (Dvd.dvd.pow (by simpa using map_dvd θ dvd) three_ne_zero)
  have unit : IsUnit (π h) := units h prime
  -- If `p = θ(h) ^ 3 γ`, then `p` divides the cube of the value `θ(h) γ` of `w = p / h ^ 2`. So `θ`
  -- extends to a point `s` of the annulus `A⟦w⟧`, which `π` embeds in the completion.
  obtain ⟨γ, cube : (p : v.ring) = θ h ^ 3 * γ⟩ :=
    (ValuationRing.dvd_total (θ h ^ 3) p).resolve_right near
  have nilpotent : ↑p ∣ (θ h * γ) ^ 3 := ⟨γ ^ 2, by rw [cube]; ring⟩
  have value : θ p = θ (h ^ 2) * (θ h * γ) := by simp [cube, pow_succ, mul_assoc]
  let S := FractionSeries (h ^ 2) (p : A)
  let j := algebraMap A S
  obtain ⟨_, i, s, injective : Function.Injective i, rim : i.comp j = π, inner : s.comp j = θ⟩ :=
    π.exists_annulus (by simpa using! saturated) dvd_rfl (dvd_pow_self _ three_ne_zero)
      (by simpa using unit.pow 2) value nilpotent
  -- On the annulus the image is transported modulo `h w` to a point `x` with the filtration of `y`.
  let w := FractionSeries.root (h ^ 2) p
  have relation : j h * (j h * w) = p := by
    rw [← mul_assoc, ← map_mul, ← sq, FractionSeries.mul_root, map_natCast]
  let I := Ideal.span {j h * w}
  have : NilpotentDividedPowers p I := .span_singleton_of_dvd_of_dvd_pow (e := 2)
    (by grind [e.lt_prime]) (Dvd.intro_left _ relation) ⟨w, by rw [← relation]; ring⟩
  replace standard : c.bundle.IsStandardIn (image (y.map j)) ((u.map j).rationalize * μ) := by
    simpa using standard.map j.span_natCast_le_comap
  obtain ⟨x, parallel : c.bundle.IsParallelTransport (image (y.map j)) x I,
      filtration : x.flag e.hodge = ↑(1 : GL (Fin m) (Rationalization S))⟩ :=
    standard.exists_flag_eq_of_hasseInvariant_mul_eq (e.hodge.map_mem_autGroup j hu)
      (congr($(map_hasseInvariant j u.1) * _).trans relation)
  -- At the generic point `x` is the parent, as both are transports with the same filtration.
  have same : y' = x.map i := by
    have first : c.bundle.IsParallelTransport (image (y.map π)) (x.map i) (I.map i) := by
      simpa [rim] using parallel.map_of_le (ψ := i) Ideal.le_comap_map
    have second : c.bundle.IsParallelTransport (x.map i) y' (I.map i) :=
      first.of_left (parent.isParallelTransport.mono span_le)
    have frame : c.bundle.IsStandardIn (x.map i) _ (I.map i) :=
      ((standard.mono span_le).of_isParallelTransport parallel).map Ideal.le_comap_map
    have flags : y'.flag e.hodge = (x.map i).flag e.hodge := by
      -- Both are the standard filtration: a Hecke map keeps that of `y`.
      refine link.flag_eq.trans ((Flag.map_eq π.rationalize flag).trans ?_)
      simpa using! (Flag.map_eq i.rationalize filtration).symm
    exact frame.eq_of_flag_eq second flags
  -- So `x` is the Hecke translate of `y` on the annulus, and at its point `s`.
  have annulus : c.IsHeckeTranslate c e.frobeniusStep (y.map j) x :=
    .of_map injective (by rwa [← same, y.map_map, rim])
  have point : (y.map j).map s = y.map θ := by rw [y.map_map, inner]
  refine ⟨x.map s, ?_, point ▸ annulus.map s⟩
  -- The ideal `I` has nilpotent divided powers, so `s` takes it into the largest such ideal.
  simpa [point] using parallel.map_of_le (v.le_comap_dividedPowerIdeal s)

end HermitianDatum.CongruenceTower.DeRhamPrime.Chart
