import New.GeneralType.Heights.Projective

/-!
# The Bombieri–Lang conjecture

On a projective variety of general type and positive dimension over a number field the rational
points are not Zariski dense, and off one hypersurface there are finitely many points over each
finite extension. The explicit forms measure the variety `V ⊆ ℙ^M` by one number `g`.
An integer polynomial has size `g` if its degree is at most `g` and the absolute values of its
coefficients sum to at most `2 ^ g`. A chart `x_b ≠ 0` of `V` has size `g` if `M ≤ g` and all
`xᵢ / x_b` satisfy integer equations of size `g` over algebraically independent ones among them,
the parameters `x_(T l) / x_b`; every chart has some size (`exists_chart_size`). The constants are
values of Ackermann's function `ack`. Bounds that are uniform in the coefficients of `V` are in
`Theorems.UniformBombieriLang`, and varieties with a boundary in `Theorems.LangVojta`.
-/

open MvPolynomial NumberField Module FunctionField Size

namespace Theorems

/-- **The Bombieri–Lang conjecture** (the weak Lang conjecture; Bombieri 1980 for surfaces, Lang
1986; for curves it is Faltings's theorem). Let `V` be a projective variety of general type and
positive dimension over a number field `K`. For every number field `L ⊇ K` the
`L`-points are not Zariski dense: some form over `K` that does not vanish on the variety vanishes at
all `L`-points. General type is meant birationally, as a property of the function field, so `V` may
be singular. The comparison of `IsGeneralType` with sections of `m K_X` on a smooth projective model
is not formalised. Fermat curves of degree at least four are examples
(`Theorems.exists_fermatCurve_isGeneralType`). -/
theorem bombieri_lang {K : Type} [Field K] [NumberField K] (V : ProjVariety K)
    (dim_pos : 0 < Algebra.trdeg K V.functionField) (generalType : IsGeneralType K V.functionField)
    (L : Type) [Field L] [NumberField L] [Algebra K L] :
    ∃ (G : MvPolynomial (Fin (V.M + 1)) K) (e : ℕ), G.IsHomogeneous e ∧ G ∉ V.ideal ∧
      ∀ x : Fin (V.M + 1) → L, V.IsPoint x → aeval x G = 0 := by
  -- Take a chart of some size, and the hypersurface for the degree and the discriminant of `L`.
  obtain ⟨b, hb⟩ := V.relevant
  obtain ⟨n, T, basis, size⟩ := exists_chart_of_bounded_size hb
  obtain ⟨g, size, M_le⟩ := (size.and (Filter.eventually_ge_atTop V.M)).exists
  have n_pos : 0 < n := by
    simpa [((Algebra.IsAlgebraic.isTranscendenceBasis_iff ℚ K).1 basis).trdeg_eq_fintypeCard]
      using dim_pos
  obtain ⟨Ψ, e, homogeneous, -, notMem, vanishes⟩ :=
    exists_hypersurface hb basis.1 size M_le generalType n_pos (finrank ℚ L) (discr L).natAbs
  exact ⟨map (Int.castRingHom K) Ψ, e, homogeneous.map _, notMem, fun x hx ↦
    (aeval_map_algebraMap K x Ψ).trans (vanishes L le_rfl le_rfl x hx)⟩

/-- **The strong Lang conjecture** (Lang 1986). Let `V` be a projective variety of general type over
a field `K` finitely generated over `ℚ`, such as a number field. There is one hypersurface `G = 0`
over `K`, not containing `V`, off which `V` has finitely many points over every finitely generated
field `L ⊇ K`. That the exceptional set is Lang's special set, the closure of the images of
nonconstant rational maps from abelian varieties, is not claimed. -/
theorem bombieri_lang_strong {K : Type} [Field K] [CharZero K] [Algebra.EssFiniteType ℚ K]
    (V : ProjVariety K) (generalType : IsGeneralType K V.functionField) :
    ∃ (G : MvPolynomial (Fin (V.M + 1)) K) (e : ℕ), G.IsHomogeneous e ∧ G ∉ V.ideal ∧
      ∀ (L : Type) [Field L] [Algebra K L] [Algebra.EssFiniteType K L],
        {x : Projectivization L (Fin (V.M + 1) → L) |
          V.IsPoint x.rep ∧ aeval x.rep G ≠ 0}.Finite :=
  exists_isHomogeneous_finite_points generalType

/-- **Bombieri–Lang with a bound for heights.** Let `V ⊆ ℙ^M` be of general type over a number field
`K`, and let the chart `x_b ≠ 0` have size `g`. At a point `x` of the chart over a number field
`L ⊇ K`, either the parameters are a zero of a nonzero integer polynomial of size `ack 8 (g + 1)`,
or the logarithmic height of `x` relative to `L` (`[L : ℚ]` times the absolute height) is at most
`ack 8 (g + [L : ℚ] + 1) · (1 + log |D_L|)`. The first case describes finitely many hypersurfaces
that do not contain `V` and do not depend on `L`. Add the hyperplane `x_b = 0` to them: by
Northcott's theorem this is an effective form of `Theorems.bombieri_lang_strong` for number
fields. -/
theorem bombieri_lang_effective {K : Type} [Field K] [NumberField K] (V : ProjVariety K)
    (generalType : IsGeneralType K V.functionField) {g n : ℕ} {b : Fin (V.M + 1)}
    (chart : X b ∉ V.ideal) (T : Fin n → Fin (V.M + 1)) (M_le : V.M ≤ g)
    (independent : AlgebraicIndependent ℚ (V.affineCoord chart ∘ T))
    (size : ∀ i, IsAlgebraicOfSize g (V.affineCoord chart ∘ T) (V.affineCoord chart i))
    (L : Type) [Field L] [NumberField L] [Algebra K L] (x : Fin (V.M + 1) → L)
    (point : V.IsPoint x) (in_chart : x b ≠ 0) :
    HasRelationOfSize (ack 8 (g + 1)) (fun l ↦ x (T l) / x b) ∨
      Height.logHeight x ≤ ack 8 (g + finrank ℚ L + 1) * (1 + Real.log |(discr L : ℝ)|) :=
  exceptional_or_logHeight_le_of_isPoint chart independent size M_le generalType point in_chart

/-- **Bombieri–Lang with an explicit hypersurface.** Let `V ⊆ ℙ^M` be of general type and dimension
`n > 0` over a number field `K`, with a chart of size `g`. For all `d` and `D` there is an integer
form `Ψ` of size `(D + 2) ^ ack 9 (g + d + 1)` that does not vanish on `V` and vanishes at all
points of `V` over all number fields `L ⊇ K` with `[L : ℚ] ≤ d` and `|D_L| ≤ D`. -/
theorem bombieri_lang_explicit {K : Type} [Field K] [NumberField K] (V : ProjVariety K)
    (generalType : IsGeneralType K V.functionField) {g n : ℕ} (dim_pos : 0 < n)
    {b : Fin (V.M + 1)} (chart : X b ∉ V.ideal) (T : Fin n → Fin (V.M + 1)) (M_le : V.M ≤ g)
    (independent : AlgebraicIndependent ℚ (V.affineCoord chart ∘ T))
    (size : ∀ i, IsAlgebraicOfSize g (V.affineCoord chart ∘ T) (V.affineCoord chart i))
    (d D : ℕ) :
    ∃ (Ψ : MvPolynomial (Fin (V.M + 1)) ℤ) (e : ℕ), Ψ.IsHomogeneous e ∧
      PolySizeLE ((D + 2) ^ ack 9 (g + d + 1)) Ψ ∧ map (Int.castRingHom K) Ψ ∉ V.ideal ∧
      ∀ (L : Type) [Field L] [NumberField L] [Algebra K L], finrank ℚ L ≤ d →
        (discr L).natAbs ≤ D → ∀ x : Fin (V.M + 1) → L, V.IsPoint x → aeval x Ψ = 0 :=
  exists_hypersurface chart independent size M_le generalType dim_pos d D

/-- Every chart has some size, so the explicit bounds apply to every variety. If the chart
`x_b ≠ 0` meets `V`, some of the `xᵢ / x_b` form a transcendence basis of the function field over
`ℚ`, and for all large `g` all `xᵢ / x_b` satisfy integer equations of size `g` over them. -/
theorem exists_chart_size {K : Type} [Field K] [NumberField K] (V : ProjVariety K)
    {b : Fin (V.M + 1)} (chart : X b ∉ V.ideal) :
    ∃ (n : ℕ) (T : Fin n → Fin (V.M + 1)), IsTranscendenceBasis ℚ (V.affineCoord chart ∘ T) ∧
      ∀ᶠ g in Filter.atTop, V.M ≤ g ∧
        ∀ i, IsAlgebraicOfSize g (V.affineCoord chart ∘ T) (V.affineCoord chart i) :=
  (exists_chart_of_bounded_size chart).imp fun _ ↦ .imp fun _ ↦
    .imp_right (Filter.eventually_ge_atTop V.M).and

end Theorems
