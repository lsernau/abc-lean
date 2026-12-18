import New.Zeta.HeightUpperBound.Parameters

/-!
# The clip: cutting a family off below `𝓘` and lowering the modulus

A step of the tree (`Defs`) in the upper bound for heights of the Castelnuovo–Severi inequality lies
only below about `2 𝓘`, where `𝓘` is the information point, and it doubles errors. The *clip* that
follows each step cuts it off below `𝓘` and passes from residues modulo `Q ^ m` to residues modulo
`Q ^ (m - 1)`. Vectors of the new size are short against the old modulus, so adding them to an old
residue rarely wraps around, and errors stay bounded. The clip also loses mass but no digits: a step
of weight `r` adds a mass near `r` for each pair of coordinates, the digits it creates have the mass
`r log 2`, and on average over many steps the clips leave no more (`Mass`). Families and the order
`LeAlong` are as in `Family.Order`; `1` is `S ↦ 𝓘(S)` and `infoComp X π` is `S ↦ 𝓘(π S)`.

Let `y` be a family on the cube `(ℤ/q)^κ`, and write `ρ` for least residues. Its clip `y' A` to the
cube of side `q'` is the projection of `y S ∔ 𝓘(ρ S - ρ A)`, for an independent `S`, to the points
that depend on `A` alone (`clipped`, with an example). If carries have entropy at most `e²` on the
old cube and `e'²` on the new one, the clip
* does not raise heights (`heightLE_clipped`);
* keeps an upper bound up to `2 (e + e')` and one more summand `𝓘(d)`
  (`LeAlong.clipped_le_coneAdd`);
* lies below `𝓘` up to `4 √#κ` (`clipped_le_one`);
* misses no more of the digit point of the roof (`missed_clipped_le`).
-/

open Function Discrete CatZeroCone NumberField ModP FiltrationCone LatticeBox
open SplittingHoms (intCoordinates)
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace HeightUpperBound

variable {L : Type} [Field L] [NumberField L] {X : FiltrationCone L} {κ Δ α : Type} [Fintype κ]
  [DecidableEq κ] [Fintype Δ] [Nonempty Δ] {q : ℕ} [NeZero q] {y : CenteredFamily X (κ → ZMod q)}
  {q' : ℕ} [NeZero q'] {u : CenteredFamily X Δ} {δ e e' B : ℝ}

/-! ### The clip -/

variable (y q') in
/-- The family `(A, S) ↦ y S ∔ 𝓘(ρ S - ρ A)` on pairs of points of the cubes of sides `q'` and `q`,
where `ρ` takes least residues: the sum in the cone of `y S` and the information point `𝓘` of the
difference. Its first marginal is `clipped`. -/
abbrev withDifferenceInfo : CenteredFamily X ((κ → ZMod q') × (κ → ZMod q)) :=
  y.comap _ isBalanced_snd ∔ infoComp X (leastResidue ∘ Prod.snd - leastResidue ∘ Prod.fst)

variable (y q') in
/-- The clip of `y`, which transfers it to the cube of side `q'`: the first marginal of
`withDifferenceInfo y q'`. It sends `A` to the projection (`condProj`, like a conditional
expectation given `A`) of `y S ∔ 𝓘(ρ S - ρ A)`, for `S` uniform and independent of `A`. The transfer
works as `A` and the difference determine `S`. It imitates the meet of `y` and `𝓘`
(`meetAlong`, like `min y 1`), which has `S - A` for the difference. For the sides `Q ^ m`
and `Q ^ (m - 1)` and `y = 𝓘`, write `S = T Q ^ (m - 1) + S'` with the top digit `T` in base `Q`. Up
to a borrow with two values, `S - A` carries the information of `T` and of `S' - A` modulo
`Q ^ (m - 1)`. So the sum is near `2 𝓘(T) ∔ 𝓘(S', A)` and the clip is near `𝓘(A)`: the top digit is
lost. -/
abbrev clipped : CenteredFamily X (κ → ZMod q') := (withDifferenceInfo y q').map _ isBalanced_fst

omit [DecidableEq κ] in
/-- If all points of `y` have height at most `B`, then so have all points of its clip. -/
theorem heightLE_clipped (h : ∀ ⦃E⦄, Uniform E → HeightLE (y E) B) ⦃E⦄
    (hE : Uniform E) : HeightLE (clipped y q' E) B := by
  -- The added term has height at most zero, and the projection does not raise the height.
  obtain ⟨S, joint⟩ := hE.exists_uniform_pair (κ → ZMod q)
  have hP : Uniform (pair E S) := joint.swap
  have sum : HeightLE (withDifferenceInfo y q' (pair E S)) B := by
    simpa [hP, infoComp_apply] using! (h hP.snd).coneAdd (heightLE_info_zero _)
  exact (withDifferenceInfo y q').map_apply _ isBalanced_fst hP ▸ sum.condProj E

/-! ### Upper bounds

`LeAlong f y u δ` says that `y (S + f D) ∔ u D` is within `δ` of `y S ∔ u D` for independent uniform
`S`, `D`: `u` knows as much of the shift as `y` sees of it. On `ℤ / 4` and along the identity,
`𝓘(S mod 2)` lies below `𝓘`, but `𝓘` does not lie below `𝓘(D mod 2)`. `HasSmallCarry e ρ f t` says
that the *carry* `ρ S + t D - ρ (S + f D)` has entropy at most `e²`. For least residues modulo `q`
added to each other, a coordinate of the carry is `0` or `q`. -/

/-- **The clip keeps an upper bound, up to an information point.** Let `y` lie below `u` along `f`
up to `δ`. Let the translations `f` and `f'` of the two cubes add the integer vectors `t` and `t'`
to the least residues, up to carries of entropy at most `e²` and `e'²`, and let `d` determine
`t - t'`, the change of `ρ S - ρ A`. Then the clip lies below `u ∔ 𝓘(d)` along `f'` up to
`δ + 2 (e + e')`. In `Mass`, `f` and `f'` are the classes of `t` and `t'` for the two moduli. -/
theorem _root_.ModP.CenteredFamily.LeAlong.clipped_le_coneAdd {f : Δ → κ → ZMod q}
    {f' : Δ → κ → ZMod q'} {t t' : Δ → κ → ℤ} (h : LeAlong f y u δ)
    (adds : HasSmallCarry e leastResidue f t) (adds' : HasSmallCarry e' leastResidue f' t')
    {d : Δ → α} (known : (t - t').FactorsThrough d) :
    LeAlong f' (clipped y q') (u ∔ infoComp X d) (δ + 2 * (e + e')) := by
  -- Translate pairs `(A, S)` by `F = (f', f)`, and bound the two terms of `withDifferenceInfo`.
  let F d := (f' d, f d)
  have moves_y : LeAlong F (y.comap _ isBalanced_snd) u δ :=
    h.comap_left (.snd (κ → ZMod q') _) _ rfl
  -- The difference `ρ S - ρ A` changes by `t - t'`, up to the difference of the two carries.
  have carries : HasSmallCarry (e + e') (leastResidue ∘ Prod.snd - leastResidue ∘ Prod.fst)
      F (t - t') := by
    simpa [comp_def, add_comm] using!
      (adds'.prod adds).comp (AddMonoidHom.snd (κ → ℤ) (κ → ℤ) - AddMonoidHom.fst _ _)
  have moves : LeAlong F (withDifferenceInfo y q') (u ∔ infoComp X d) (δ + 2 * (e + e')) :=
    moves_y.coneAdd (carries.leAlong_infoComp_of_factorsThrough known)
  -- The clip is the first marginal, and `f'` is the first component of `F`.
  exact moves.map_left (.fst _ _) isBalanced_fst

/-- The clip of any family lies below `𝓘`, written `1`, along every map, up to twice the bound
`2 √#κ` for the root of the entropy of a carry (`carryBound`). -/
theorem clipped_le_one (f : Δ → κ → ZMod q') : LeAlong f (clipped y q') 1 (2 * carryBound κ) := by
  simpa using! (CenteredFamily.LeAlong.zero (y := 0)).clipped_le_coneAdd
    (.of_map_add (t := 0) (by simp)) (hasSmallCarry_leastResidue f) (injective_id.factorsThrough _)

/-! ### The missed mass -/

variable {S : HeightBoundParameters L}

variable (S) in
/-- The *missed mass*: how far a family `x` on vectors modulo `q` falls short of the digit point
`ζ_ω` of the roof `ω`, measured against a test profile `a` after the change of coordinates `g`
(`missedMass`). It is `⟪a, ω⟫ - ⟪ζ_ω(g U) ∔ x D, ζ_a(g (U + D))⟫`, where `ζ_a(V)` is the
`digitPoint` of `V` with the weights `a` and `∔` is the sum in the cone; for functions it plays the
role of `∫ a (ω - x)₊`. The constants `S` give the prime `Q`, the number `n` of digits, `R = w n`
and the upper limit `ϖ` for the real parameter `μ` of a profile; `ω` is `μ / ϖ` on its box (`roof`).
Here `D` is uniform modulo `q` and `U` modulo `Q ^ (R + 8 n)`, the side at which a tree ends,
independent, both taken as least residues. The translation by `U` lets values for different moduli
`q` be compared. -/
abbrev HeightBoundParameters.missed (a : κ → DigitProfile) (x : CenteredFamily X (κ → ZMod q))
    (g : (κ → 𝓞 L) ≃ₗ[𝓞 L] κ → 𝓞 L := .refl ..) : ℝ :=
  missedMass S.roof a (g ∘ S.cubePoint κ 8) (g ∘ intCoordinates L κ ∘ leastResidue) x

/-- The missed mass (`missed`) of the clip of `y` to the cube of side `q'` (`clipped`) is at most
that of `y`, for every change of coordinates `g` and every test profile `b` that vanishes off the
box carrying the roof (`roofBox`): the weights `b k j μ` are zero unless the digit `j` is below `n`
and `μ` lies in `(ϖ / Q ^ w, ϖ]`, with the constants `Q`, `w`, `n`, `ϖ` of `S`. -/
theorem missed_clipped_le {b : κ → DigitProfile} (hb : ∀ k, (b k).IsSupportedIn S.roofBox) (g) :
    S.missed b (clipped y q') g ≤ S.missed b y g := by
  -- On pairs `(A, D)` the two shifts differ by a function of `ρ D - ρ A`. So one may replace the
  -- other once the information of this difference is added to `y`. Then project along `D`.
  let ψ := g ∘ S.cubePoint κ 8
  let T := g ∘ intCoordinates L κ
  let t := T ∘ leastResidue (q := q)
  let t' := T ∘ leastResidue (q := q')
  have chart := (S.hasIsometricDigits_cubePoint κ 8 X).linearEquiv_comp g
  have known : (t' ∘ Prod.fst - t ∘ Prod.snd).FactorsThrough
      (leastResidue ∘ Prod.snd - leastResidue ∘ Prod.fst) :=
    fun _ _ same => by simpa [t, t', T] using congrArg (-T ·) same
  -- This information absorbs the digits, of weight at most one, of the change of the shift.
  have absorbs := absorbsDigits_infoComp (X := X) (ϱ := 1) (by simpa using S.roof_le_one) known
  rw [one_smul] at absorbs
  have inside := S.isSupportedIn_roof
  calc S.missed b (clipped y q') g
    _ ≤ missedMass S.roof b ψ (t' ∘ Prod.fst) (withDifferenceInfo y q') := missedMass_map_le ..
    _ ≤ missedMass S.roof b ψ (t ∘ Prod.snd) (y.comap _ isBalanced_snd) :=
        chart.missedMass_le_of_absorbsDigits hb inside le_rfl le_rfl (chart.absorbsDigits inside)
          absorbs
    _ = S.missed b y g := missedMass_comap ..

end HeightUpperBound
