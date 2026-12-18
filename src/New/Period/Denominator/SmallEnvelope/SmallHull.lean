import New.Period.Denominator.Envelope.Existence
import New.Period.Denominator.SmallEnvelope.Expansion
import New.Period.Denominator.SmallEnvelope.FixedIdeal
import New.Period.Denominator.SmallEnvelope.LeastSmallSubspace
import New.Period.Translates.FewLattices.CommonDenominator
import New.Period.Translates.FewLattices.Main

/-!
# From an exponential bound for `[mt, mt]` to a small hull

This file puts `U = [mt, mt]` in an algebra of small denominator, a main step of the period bound.
It is a transcendence argument, by the two translates lemma
(`exists_isSliceIsogeny_of_isBoundedIn`). Main result
(`HasCrudeDenominator.exists_isHull_spanSizeLE`, used in `SmallEnvelope.Main`): under the standing
assumptions `HasCrudeDenominator` (chiefly, `𝔤` is quasi-split at all primes, `y` has small degree
and height, and `U` a crude denominator) some *hull*, a rational semisimple algebra that contains
`U`, has the same centraliser and normalises those of the Hodge ideals (`IsHull`), is spanned by
small integer vectors. Notation and the words *small* and *crude* are as in
`Denominator.CrudeDenominator`; `F` is the totally real field of the extension `X`.

Example: an abelian surface isogenous to `E²`, `E` without complex multiplication. Here
`B = U_ℂ ≅ 𝔰𝔩₂` in `𝔰𝔭₄`, and `Z(U)` is the line of an endomorphism `a` that generates an imaginary
quadratic field `K`; the task is to bound it. At a prime `q = 𝔮 𝔮'` split in `K` take a power of
`𝔮 / 𝔮'` (an *expansion* below); its lattice is that of an isogenous surface. The lemma bounds the
number of these surfaces, so two of many products of such ideals differ by some `β ∈ K`, which is
small as the primes are. Then `ker (β - 1)` is the centraliser of `a`, which is therefore small.

In general, let `B` be a Hodge ideal (`hodgeIdeal`) and `I` the intersection of the small subspaces
of `𝔤 ⊗ F` that contain `B`. It is small, and each small map that fixes `B`, like `β` in the
example, fixes `I`. A hull is cut out by the centralisers `Z(B)`, so it suffices that `I` has the
centraliser of `B` (`LeastSmallSubspace`). Suppose that the part `x ∈ 𝔤_ℂ` of an integer vector of
`I` does not commute with `Z(B)`.
1. By Hodge–Tate one of few gradings in the torus of a lift of `y` generates `B` at each place off
   one prime, so some `ρ` does at enough split primes `q` (`exists_marksDegrees`). There a `q`-adic
   automorphism, like `diag(q, q⁻¹)` on a factor that commutes with `B`, fixes `B` and raises the
   norm of `x` (an *expansion*, `IsExpansion`).
2. The expansions commute with the Galois conjugates of the projection onto the centraliser of `ρ`,
   the *mark*. So these are bounded in the lattices made from expansions (`exists_isBoundedIn`).
3. Few primes carry an expansion (`card_lt_of_isExpansion`). Else take `N` of them. The
   products over `e` of them give `C(N, e)` lattices, enough for the lemma: two differ by a small
   rational map `β`. It fixes `B` (`FixedIdeal`), so the small space `ker (β - 1)` contains `I`. But
   one lattice expands `x` at a prime where the other is standard, so `β` moves `x`.
4. By 3 the small primes with an expansion have a crude product, so a prime as in 1 can be found
   outside them, which is absurd. So `x` commutes with `Z(B)` (`mem_centralizer_centralizer`).
-/

open ConjAct LieLattice Matrix Matrix.GeneralLinearGroup Submodule
open FiniteAdele
open PadicPlace (WithPrime)
open scoped Matrix.Norms.Elementwise

noncomputable section

/-- A set with `N ≥ m (Z + 1)` elements has at least `Z ^ m` subsets of `m` elements. -/
theorem Nat.pow_le_choose_of_mul_le {m Z N : ℕ} (le : m * (Z + 1) ≤ N) : Z ^ m ≤ N.choose m := by
  refine Nat.le_of_mul_le_mul_left ?_ m.factorial_pos
  calc m.factorial * Z ^ m ≤ (m * Z) ^ m := by grw [Nat.factorial_le_pow, mul_pow]
    _ ≤ (N + 1 - m) ^ m := Nat.pow_le_pow_left (by lia) m
    _ ≤ N.descFactorial m := N.pow_sub_le_descFactorial m
    _ = m.factorial * N.choose m := N.descFactorial_eq_factorial_mul_choose m

namespace HermitianDatum

variable {n : ℕ} {D : HermitianDatum n} {T : D.CongruenceTower} {σ τ : GrowthScale} {s : ℕ}
  {k : IntermediateField ℚ ℂ} {y : Fin n → ℝ} {X : D.WeilRestriction} {a ρ : Fin n → ℂ}

local notation "𝔲" => complexSpan (derivedMumfordTateAlgebra D y)

namespace CongruenceTower

/-- **A grading of the torus generates a Hodge ideal.** Let the image at `v` of the torus `𝔷` of `L`
contain a regular element `x` of the Lie algebra of the `r`-adic Galois image. Then each Hodge ideal
is generated, as an ideal of `𝔲`, by the image at `v` (`transport`) of a grading `ρ ∈ 𝔷_ℂ` whose
degrees are at most `2 n² (9 n)!` in absolute value. -/
theorem ToralLift.exists_adLieSpan_eq (L : T.ToralLift y) (hy : T.IsDefinedOver k y) {r}
    [Fact r.Prime] {v : PadicPlace r} {x} (regular : D.IsRegularIn (T.galoisLieAlgebraAt v y) x)
    (x_mem : x ∈ L.torusAt v) (φ) :
    ∃ ρ ∈ L.𝔷.complexSpan, D.IsBoundedGrading (2 * n ^ 2 * (9 * n).factorial) ρ ∧
      adLieSpan 𝔲 (ℂ ∙ L.transport v ρ) = D.hodgeIdeal y φ := by
  -- By Hodge–Tate the ideal has a generator `μ` in the Galois algebra `𝔰` that is the part in `𝔲`
  -- of a short grading `ν`. A multiple `a` of it is a bounded grading.
  have hU := isSemisimpleSubalgebra_complexSpan_derivedMumfordTateAlgebra hy.mem
  obtain ⟨μ, μ_mem, generates, ν, short, acts⟩ := exists_adLieSpan_eq_hodgeIdeal v φ hy
  set 𝔰 := T.derivedGaloisLieAlgebra v y
  have le : 𝔰 ≤ 𝔲 := derivedGaloisLieAlgebra_le_complexSpan hy.mem
  have normal : ν ∈ normalizer 𝔲 :=
    mem_transporter_of_sub_mem_centralizer acts le_rfl (hU.ad_mem μ (le μ_mem))
  have part : D.proj 𝔲 *ᵥ ν = μ := hU.orthogonalProj_eq_of_sub_mem_centralizer (le μ_mem) acts
  let a := (9 * n).factorial • μ
  have graded : D.IsBoundedGrading (2 * n ^ 2 * (9 * n).factorial) a := by
    simpa only [part, mul_one] using hU.isBoundedGrading_factorial_smul_proj short normal
  -- An inner map `g` of `𝔰` moves `a` into the Cartan subalgebra through `x`, so into the torus.
  have h𝔰 : D.IsSemisimpleSubalgebra 𝔰 := isSemisimpleSubalgebra_derivedGaloisLieAlgebra hy
  have cartan : D.IsCartanIn 𝔰 (𝔰 ⊓ D.kerAd x) :=
    regular.isCartanIn_of_isIdeal h𝔰 isIdeal_derivedGaloisLieAlgebra
  obtain ⟨g, hg : g ∈ D.elementaryGroup 𝔰, toral : g.1 *ᵥ a ∈ 𝔰 ⊓ D.kerAd x⟩ :=
    cartan.exists_mulVec_mem h𝔰 (nsmul_mem μ_mem _) graded.isSemisimple_ad
  obtain ⟨ρ, ρ_mem, eq : L.transport v ρ = g.1 *ᵥ a⟩ :=
    L.polynomialsIn_le_torusAt x x_mem
      (regular.ad_mem_adjoin ⟨isIdeal_derivedGaloisLieAlgebra.le toral.1, toral.2⟩)
  -- Automorphisms keep the degrees, and inner maps keep the ideals.
  have moved : D.IsBoundedGrading _ (L.transport v ρ) :=
    eq ▸ graded.map (elementaryGroup_le_autGroup hg)
  refine ⟨ρ, ρ_mem, moved.of_actionAt, ?_⟩
  calc adLieSpan 𝔲 (ℂ ∙ L.transport v ρ) = adLieSpan 𝔲 (ℂ ∙ a) := by
        rw [eq, adLieSpan_mulVec hU.ad_mem (D.elementaryGroup_mono le hg)]
    _ = adLieSpan 𝔲 (ℂ ∙ μ) := by simp only [a, ← Nat.cast_smul_eq_nsmul ℂ, span_singleton_smul_eq
        (Nat.cast_ne_zero (R := ℂ).2 (9 * n).factorial_ne_zero).isUnit]
    _ = D.hodgeIdeal y φ := generates

namespace ToralLift.ToralMark

variable {L : T.ToralLift y}
  {mark : L.ToralMark X ⊤} {x : Fin n → ℂ} {B : Submodule ℂ (Fin n → ℂ)}

/-- Let `τ s` bound the data (`IsSmall`), and let `s + 105 ≤ t`. Let `β` be a slice isogeny at the
level `s` between adelic maps `g` and `g'` of denominators at most `τ t`. The space of the vectors
that `β` fixes is spanned by integer vectors with entries at most `τ (t + 28)`. -/
theorem IsSliceIsogeny.spanSizeLE_ker {b g g' β} (link : mark.IsSliceIsogeny τ s k b g g' β)
    (h : mark.IsSmall σ τ s k) {t d d'} (le : s + 105 ≤ t) (hd : d ∈ Set.Ioc 0 (τ t))
    (hd' : d' ∈ Set.Ioc 0 (τ t)) (den : HasDenominator d g) (den' : HasDenominator d' g') :
    (β.1 - 1).mulVecLin.ker.SpanSizeLE (τ (t + 28)) := by
  -- It is the kernel of the numerator of `β - 1`, a small integer matrix.
  have num_le (i j) : ((β.1 - 1).num i j).natAbs ≤ τ (t + 20) :=
    (link.natAbs_num_le d hd.1 d' hd'.1 den den' i j).trans (by small [hd.2, hd'.2])
  have rank_le : Fintype.card (Fin X.lieDim) ≤ τ.dim (t + 20) := by
    simpa using τ.le_dim_of_level_le h.hasSmallSpecialBasePoint.discrLE.dim_le (by omega)
  simpa [mulVecLin_map_num, LinearMap.ker_smul, den_ne_zero] using
    spanSizeLE_bot.comap rank_le rank_le num_le

namespace MarksDegrees

variable (marks : mark.MarksDegrees 0 ρ) {w : ∀ (l : ℕ) [Fact l.Prime], PadicPlace l}
include marks

/-- Let the image of the grading `ρ` at the place `v` lie in the ideal `B` of `𝔲`. An automorphism
`g` of `𝔤_ℂ` that fixes `B` commutes with the Galois conjugates of `mark.A`, the projection onto the
centraliser of `ρ`. -/
theorem commute_of_mulVec_eq (hy : y ∈ D.domain) (ideal : B.IsIdeal 𝔲) {l} [Fact l.Prime]
    {v : PadicPlace l} (mem : L.transport v ρ ∈ B) {g} (aut : g ∈ D.autGroup ℂ)
    (fixes : ∀ z ∈ B, g.1 *ᵥ z = z) (u) (hu : u ∈ T.galoisImage k y) :
    Commute g.1 (toConjAct (v.actionAt (u * L.w)) • mark.A) := by
  -- Galois keeps `B`, so `g` fixes the conjugate `ρ'` of `ρ` and the projection `P` for `ρ'`.
  let ρ' := (v.actionAt (u * L.w)).1 *ᵥ ρ
  have inside : ρ' ∈ B := by
    simpa [ρ'] using (isEnvelope_derivedMumfordTateAlgebra hy).actionAt_mulVec_mem
      (v := v) ideal hu _ mem
  let P := D.proj (D.multipleDegrees 0 ρ')
  have conj : g.1 * P * g⁻¹.1 = P := (D.conj_proj_degrees aut).trans (by rw [fixes ρ' inside])
  rw [marks.A_eq, D.conj_proj_degrees (actionAt_mem_autGroup _ _)]
  exact (Units.mul_inv_eq_iff_eq_mul _).1 conj

/-- **Local expansions combine into one lattice.** At a place `w l` over each prime `l ∈ R` off
`p` let the image of `ρ` lie in the ideal `B` of `𝔲`, and let the `l`-adic automorphism `g l` fix
`B` and have the denominator `l ^ e` (`IsExpansion`). Some lattice in `𝔤 ⊗ F` is described by maps
`t` of `𝔤_ℂ` that are `g l` at `w l` for `l ∈ R`, and `1` at `w l` for the other primes `l`. It has
the denominator `(∏ l) ^ e`, and the Galois conjugates of the projection onto the centraliser of `ρ`
are bounded in it (`IsBoundedIn`). -/
theorem exists_isBoundedIn (hy : y ∈ D.domain) (ideal : B.IsIdeal 𝔲) {R : Finset ℕ} (off : L.p ∉ R)
    {e} (pos : 0 < (∏ l ∈ R, l) ^ e) {g : ℕ → GL (Fin n) ℂ}
    (expands : ∀ l ∈ R, ∀ [Fact l.Prime], D.IsExpansion B e (w l) x (g l))
    (mem : ∀ l ∈ R, ∀ [Fact l.Prime], L.transport (w l) ρ ∈ B) :
    ∃ t : WithPrime → GL (Fin n) ℂ,
      (∀ (l : ℕ) [Fact l.Prime], t ⟨l, w l⟩ = if l ∈ R then g l else 1) ∧
      mark.IsBoundedIn k ((∏ l ∈ R, l) ^ e) t := by
  -- Each `g l` is the image of an inner map `g₀ l` over `ℚ_l`. So it is an automorphism, and it
  -- extends to `𝔤 ⊗ F` by `1` at the other places of `F`. It has the denominator `d`.
  set d := (∏ l ∈ R, l) ^ e
  choose g₀ inner eq using fun l [Fact l.Prime] hl ↦ (expands l hl).exists_map_eq
  have aut (l) [Fact l.Prime] (hl : l ∈ R) : g l ∈ D.autGroup ℂ :=
    eq l hl ▸ D.map_mem_autGroup _ (elementaryGroup_le_autGroup (inner l hl))
  have extension (l) [Fact l.Prime] (hl : l ∈ R) : ∃ G, X.IsExtensionByOne (w l) X.F (g l) G :=
    eq l hl ▸ X.exists_isExtensionByOne_map (inner l hl)
  have den (l) [Fact l.Prime] (hl : l ∈ R) : (w l).abs.IsBoundedWithInverse ((w l).abs d)⁻¹ (g l) :=
    (expands l hl).isBoundedWithInverse.mono <|
      (w l).inv_abs_le_of_dvd (pow_dvd_pow_of_dvd (Finset.dvd_prod_of_mem _ hl) e) pos
  -- The conjugates of the mark are bounded in the standard lattice, with coordinates `1`. As
  -- `g l` fixes `B`, it commutes with them. So they are bounded in the lattice of `ψ(g l)` at each
  -- place `v` to which some `ψ` carries `w l`.
  have standard : mark.IsBoundedIn k 1 1 := marks.standard k
  have near (l) [Fact l.Prime] (hl : l ∈ R) (v ψ) (carries : (w l).Carries X.F v ψ) :
      L.IsBoundedBlock k v mark.q mark.A ((g l).map ψ.toRingHom) ((g l).map ψ.toRingHom) :=
    standard.isBoundedBlock_map
      (marks.commute_of_mulVec_eq hy ideal (mem l hl) (aut l hl) (expands l hl).fixes) carries
  -- Two more conditions for moving a lattice are trivial here, as `ς = 1` and `M = 𝔤`.
  have fixes : ∀ z ∈ X.F, mark.ς z = z := by simp [marks.ς_eq]
  have keeps (l) [Fact l.Prime] (hl : l ∈ R) : Commute (g l).1 (D.proj (complexSpan ⊤)) :=
    D.commute_proj (aut l hl) (by simp)
  -- So the conjugates stay bounded if we move the standard lattice by the `g l`.
  simpa only [one_mul] using standard.exists_isBoundedIn_mul fixes off extension keeps pos den
    (by simpa [conjMaps] using near)

variable (h : mark.IsSmall σ τ s k) {u e N : ℕ} (far : s + 3 * 10 ^ 10 ≤ u)
  (ideal : B.IsIdeal (D.derivedMumfordTateAlgebra y).complexSpan)
  (often : ¬ τ.AtSplitPlaces (s + 3 * 10 ^ 9) fun w ↦ w.l ≤ τ (s + 10 ^ 10) →
    adLieSpan (D.derivedMumfordTateAlgebra y).complexSpan (ℂ ∙ L.transport w.v ρ) ≠ B)
  (he : e = τ.dim (u + 5)) (subsets : τ u ≤ N.choose e) (crude : (τ u ^ N) ^ e ≤ 2 ^ τ s)
include h far ideal often he subsets crude

section

variable (least : ∀ V : Submodule ℚ _, V.SpanSizeLE (τ (u + 58)) →
  B.map X.incl.mulVecLin ≤ V.complexSpan → x ∈ X.firstComponent V)
include least

/-- **Few primes carry an expansion.** Let `τ s` bound the point `y`, the field `F` and the lift `L`
(`IsSmall`), and let the mark project onto the centraliser of the grading `ρ` (`marks`). Let
`u ≥ s + 3 · 10¹⁰`, and let `e` be the bound `τ.dim (u + 5)` for exponents; the offsets count steps
of the scale `τ` and are not sharp. Put `t = s + 3 · 10⁹`. For each set of at most `τ.dim t` numbers
of size `τ t` (`smallPolyRoots`) let there be a place over a prime `q ≤ τ (s + 10¹⁰)`
whose `ℤ_q` holds them (`AtSplitPlaces`) and at which the image of `ρ` under the isogeny generates
the ideal `B` of `𝔲 = [mt, mt]_ℂ` (`often`). Let `N` be so large
that `N` elements have `τ u` subsets of `e` elements (`subsets`), and so small that the `e`-th power
of a product of `N` primes up to `τ u` is at most `2 ^ τ s` (`crude`). Let each subspace of `𝔤 ⊗ F`
that contains `B`, placed in the summand `𝔤_ℂ`, and is spanned by integer vectors with entries at
most `τ (u + 58)` hold a vector with the part `x` in `𝔤_ℂ` (`least`). Let `I` be a set of primes
`l ≤ τ u` other than `p`. At a place over each let an `l`-adic automorphism of denominator `l ^ e`
fix `B` and raise the norm of `x` (`IsExpansion`), and let the image of `ρ` lie in `B`. Then `I` has
fewer than `N` members. -/
theorem card_lt_of_isExpansion {I : Finset ℕ}
    (primes : ∀ l ∈ I, l ≤ τ u ∧ l.Prime ∧ l ≠ L.p ∧ ∀ [Fact l.Prime],
      (∃ g, D.IsExpansion B e (w l) x g) ∧ L.transport (w l) ρ ∈ B) : I.card < N := by
  -- Else take a set `J` of `N` of these primes, and an expansion `g l` at each.
  by_contra! many
  obtain ⟨J, J_le, card : J.card = N⟩ := I.exists_subset_card_eq many
  choose bound prime ne expands mem using fun l (hl : l ∈ J) ↦ primes l (J_le hl)
  choose! g expands using expands
  -- A subset `c` of `e` primes gives a lattice `t c` of denominator `d c`, moved by `g l` over the
  -- primes `l ∈ c` and not moved over the others.
  let d (R : Finset ℕ) := (∏ l ∈ R, l) ^ e
  have pos {R} (le : R ⊆ J) : 0 < d R := pow_pos (R.prod_pos fun l hl ↦ (prime l (le hl)).pos) _
  let Q := J.powersetCard e
  have subset (c : Q) : c.1 ⊆ J := (Finset.mem_powersetCard.1 c.2).1
  have card_eq (c : Q) : c.1.card = e := (Finset.mem_powersetCard.1 c.2).2
  have lattices (c : Q) : ∃ t : WithPrime → GL (Fin n) ℂ,
      (∀ (l : ℕ) [Fact l.Prime], t ⟨l, w l⟩ = if l ∈ c.1 then g l else 1) ∧
      mark.IsBoundedIn k (d c) t :=
    marks.exists_isBoundedIn h.degreeHeightLE.mem ideal (off := fun hp ↦ ne _ (subset c hp) rfl)
      (pos (subset c)) (fun l hl ↦ expands l (subset c hl)) fun l hl ↦ mem l (subset c hl)
  choose t value bounded using lattices
  -- By the two translates lemma two of these lattices, all of the crude denominator `d J`, differ
  -- by a slice isogeny `β`.
  have common (c : Q) : d c ∣ d J :=
    pow_dvd_pow_of_dvd (Finset.prod_dvd_prod_of_subset _ _ _ (subset c)) e
  have d_le := calc d J
    _ ≤ (τ u ^ N) ^ e := by grw [← card, ← J.prod_le_pow_card _ _ bound]
    _ ≤ 2 ^ τ s := crude
  have enough := calc τ (s + 10 ^ 10 + 6000)
    _ < τ u := τ.strictMono (by omega)
    _ ≤ Fintype.card Q := by simpa [Q, card]
  obtain ⟨i, j, distinct, G, G', β, link : mark.IsSliceIsogeny τ s k _ G G' β, den, den', agree⟩ :=
    h.exists_isSliceIsogeny_of_isBoundedIn (isNormalisedSubalgebra_top h.degreeHeightLE.mem)
      (by omega) ⟨pos subset_rfl, d_le⟩ common bounded enough
  -- The two lattices have small denominators. So the space `V` fixed by `β` is small.
  have small (c : Q) : d c ≤ τ (u + 30) := calc (∏ l ∈ c.1, l) ^ e
    _ ≤ (τ u ^ e) ^ e := by
      grw [c.1.prod_le_pow_card _ _ fun l hl ↦ bound l (subset c hl), card_eq]
    _ ≤ τ (u + 30) := by
      rw [he]
      small
  let V := (β.1 - 1).mulVecLin.ker
  have spanned : V.SpanSizeLE (τ (u + 30 + 28)) := link.spanSizeLE_ker h (by omega)
    ⟨pos (subset i), small i⟩ ⟨pos (subset j), small j⟩ den den'
  -- It contains `B`: else `ρ` would fail to generate `B` at split places, against `often`.
  have contains : B.map X.incl.mulVecLin ≤ V.complexSpan :=
    (link.map_le_ker_or h marks ideal).resolve_right often
  have fixed : x ∈ X.firstComponent V := least V spanned contains
  -- As `β` fixes a vector with the part `x`, both lattices give `x` one norm. But the sets `i ≠ j`
  -- have one size, so some prime `l` lies in `i` and not in `j`. There only the first expands `x`.
  obtain ⟨l, hi : l ∈ i.1, hj : l ∉ j.1⟩ := Finset.not_subset.1
    ((Set.sized_powersetCard J _).isAntichain i.2 j.2 (Subtype.coe_ne_coe.2 distinct))
  have := Fact.mk (prime l (subset i hi))
  have same : (w l).abs.supNorm ((g l).1 *ᵥ x) = (w l).abs.supNorm x := by
    simpa [value, hi, hj] using agree ⟨l, w l⟩ x fixed
  exact (expands l (subset i hi)).lt.ne' same

/-- **What all small subspaces over `B` share commutes with the centraliser of `B`.** Keep the
assumptions of `card_lt_of_isExpansion` on `u`, `ρ`, `e` and `N`, and let each small subspace of
`𝔤 ⊗ F` that contains `B` hold a vector with the part `x` in `𝔤_ℂ` (`least`). Let `x` have entries
of size `τ (s + 200)` (`smallPolyRoots`). Then `x` commutes with the centraliser of
`B`. -/
theorem mem_centralizer_centralizer (x_crude : ∀ i, x i ∈ Size.smallPolyRoots (τ (s + 200)) ∅) :
    x ∈ B.centralizer.centralizer := by
  -- Over each prime `l` choose a place `w l` that has an expansion and at which the image of `ρ`
  -- lies in `B` (`P`), if there is one. Let `I` be the set of the small primes that have one.
  classical
  let P (l : ℕ) [Fact l.Prime] (w : PadicPlace l) :=
    (∃ g, D.IsExpansion B e w x g) ∧ L.transport w ρ ∈ B
  let w (l : ℕ) [Fact l.Prime] := Classical.epsilon (P l)
  let I : Finset ℕ := {l ∈ Finset.Iic (τ u) | l.Prime ∧ l ≠ L.p ∧ ∀ [Fact l.Prime], P l (w l)}
  have mem_I {l} : l ∈ I ↔ l ≤ τ u ∧ l.Prime ∧ l ≠ L.p ∧ ∀ [Fact l.Prime], P l (w l) := by
    rw [Finset.mem_filter, Finset.mem_Iic]
  -- They are few, so their product `d` is crude.
  have few : I.card < N :=
    marks.card_lt_of_isExpansion h far ideal often he subsets crude least fun l ↦ mem_I.1
  let d := ∏ l ∈ I, l
  have pos : 0 < d := I.prod_pos fun l hl ↦ (mem_I.1 hl).2.1.pos
  have d_le := calc d
    _ ≤ τ u ^ N := by
      grw [← few, ← I.prod_le_pow_card _ _ fun l hl ↦ (mem_I.1 hl).1]
      exact τ.one_le u
    _ ≤ (τ u ^ N) ^ e := Nat.le_self_pow (he ▸ Nat.ne_zero_of_lt (τ.two_le_dim _)) _
    _ ≤ 2 ^ τ s := crude
  -- If `x` moves `Z(B)`, split places have an expansion; they also lie over no divisor of `d p`.
  by_contra moves
  have expanded : τ.AtSplitPlaces (s + 420) fun v ↦ ∃ g, D.IsExpansion B e v.v x g :=
    h.atSplitPlaces_isExpansion ideal x_crude moves (he ▸ τ.dim_mono (by omega))
  have avoids : τ.AtSplitPlaces (s + 420 + 20) fun v ↦
      (∃ g, D.IsExpansion B e v.v x g) ∧ ¬ v.l ∣ d * L.p :=
    expanded.and_not_dvd (mul_pos pos (NeZero.pos _)) (by small [L.p_le.trans h.size_le])
  -- At such a place `v` over a small prime `ρ` cannot generate `B`, or the prime would lie in `I`
  -- and divide `d`. This contradicts `often`.
  refine often (avoids.mono (by omega) fun v ⟨expands, off⟩ le generates ↦ ?_)
  have ne : v.l ≠ L.p := fun eq ↦ off (eq.dvd.mul_left d)
  have mem : v.l ∈ I := mem_I.2 ⟨le.trans (τ.mono (by omega)), v.prime.out, ne,
    Classical.epsilon_spec ⟨v.v, expands, generates.le mem_adLieSpan⟩⟩
  exact off ((Finset.dvd_prod_of_mem _ mem).mul_right _)

end

/-- **A small subspace has the centraliser of `B`.** Under the assumptions of
`card_lt_of_isExpansion` on `u`, `ρ`, `e` and `N`, and `τ (u + 64) ≤ 2 ^ τ s`, some subspace of
`𝔤 ⊗ F` spanned by integer vectors with entries at most `τ (u + 64)` has a part in `𝔤_ℂ` with the
same centraliser as `B`. -/
theorem exists_spanSizeLE_centralizer_eq (slow : τ (u + 64) ≤ 2 ^ τ s) :
    ∃ I : Submodule ℚ _, I.SpanSizeLE (τ (u + 64)) ∧
      (X.firstComponent I).centralizer = B.centralizer := by
  -- The intersection `I` of the small subspaces that contain `B` is small, and contains `B`.
  have size := h.hasSmallSpecialBasePoint.sizeIn
  let I := sInf {V : Submodule ℚ _ |
    V.SpanSizeLE (τ (u + 58)) ∧ B.map X.incl.mulVecLin ≤ V.complexSpan}
  have small : I.SpanSizeLE (τ (u + 64)) := spanSizeLE_sInf (fun _ ↦ And.left)
    (by small [size.rank_le])
  have holds : B.map X.incl.mulVecLin ≤ I.complexSpan := fun _ hb ↦
    mem_piBaseChange_sInf.2 fun _ hV ↦ hV.2 hb
  have B_le : B ≤ X.firstComponent I := fun b hb ↦ ⟨_, holds ⟨b, hb, rfl⟩, by simp⟩
  -- It suffices that the first component `x` of each small integer vector `v` of `I` commutes with
  -- `Z(B)`, as these vectors span `I`.
  suffices central : X.firstComponent I ≤ B.centralizer.centralizer from
    ⟨I, small, D.centralizer_eq_of_le B_le central⟩
  refine X.firstComponent_le_iff.2 (small.trans (span_le.2 ?_))
  rintro _ ⟨mem, v, rfl, v_le⟩
  let x := X.eval *ᵥ ((↑) : ℚ → ℂ) ∘ (↑) ∘ v
  -- The vector `v` is crude, hence so is `x`.
  have v_crude (i) : (v i).natAbs ≤ 2 ^ τ s := (v_le i).trans slow
  have x_crude (i) : x i ∈ Size.smallPolyRoots (τ (s + 200)) ∅ := by
    have absorbs := h.1.1.dimAbsorbs_two_pow
    simp only [x, mulVec, dotProduct, Function.comp_apply, Rat.cast_intCast]
    small [size.rank_le, X.evalAt_mem_smallPolyRoots h.isSmallNumberField]
  -- Each small subspace `V` that contains `B` contains `I`, hence `v`.
  refine marks.mem_centralizer_centralizer h far ideal often he subsets crude
    (fun V spanned contains ↦ ?_) x_crude
  exact X.firstComponent_le_iff.1 le_rfl ((sInf_le ⟨spanned, contains⟩ : I ≤ V) mem)

end MarksDegrees

end ToralLift.ToralMark

/-- **One grading generates a Hodge ideal at enough places.** Let `τ s` bound the degree and height
of `y` (`HasCrudeDenominator`), and let `t ≥ s + 10¹²`. For each Hodge ideal there are a totally
real field `F`, a lift `L` of `y` (`ToralLift`) and a mark, with these data bounded by `τ t`
(`IsSmall`), that projects onto the centraliser of a grading `ρ` (`MarksDegrees`)
as follows. Put `r = t + 3 · 10⁹`. For each set of at most `τ.dim r` numbers of size `τ r`
(`smallPolyRoots`) there is a place over a prime `q ≤ τ (t + 10¹⁰)` whose `ℤ_q` holds
them and at which the image of `ρ` under the isogeny generates the ideal. This is stated as: `ρ`
does not fail at split places (`AtSplitPlaces`). The offsets are not sharp. -/
theorem HasCrudeDenominator.exists_marksDegrees (h : T.HasCrudeDenominator y σ τ s k) {t}
    (ht : s + 10 ^ 12 ≤ t) (φ) :
    ∃ (X : D.WeilRestriction) (L : T.ToralLift y) (m : L.ToralMark X ⊤) (ρ : _),
      m.IsSmall σ τ t k ∧ m.MarksDegrees 0 ρ ∧
        ¬ τ.AtSplitPlaces (t + 3 * 10 ^ 9) fun w ↦ w.l ≤ τ (t + 10 ^ 10) →
          adLieSpan 𝔲 (ℂ ∙ L.transport w.v ρ) ≠ D.hodgeIdeal y φ := by
  -- Let `p` have a regular Frobenius element `u`. The torus of the lift `L` at `p` contains the
  -- double centraliser of its logarithm, and `F` is the real subfield of its splitting field `K`.
  -- All this has a size at a level `r` well below `t`.
  have hT := h.isBoundedQuasiSplit
  obtain ⟨r, hr⟩ : ∃ r, s + 10 ^ 10 + 2500 = r := exists_eq'
  obtain ⟨L, u, frobenius, -, size_le : L.size ≤ τ r⟩ :=
    hr ▸ exists_isRegularFrobenius hT h.degreeHeightLE (I := ∅) (by simp)
  have hK : (D.splittingField L.𝔷).IsSmallNumberField τ t :=
    (L.isSmallNumberField_splittingField (hT.mono (by omega)) size_le).mono (by omega)
  have := hK.numberField
  let X : D.WeilRestriction := ⟨D.splittingField L.𝔷 ⊓ Complex.totallyReal, inf_le_right⟩
  -- Let `c` exceed the bound for the degrees of a generator in `exists_adLieSpan_eq`, which
  -- depends only on the dimension `n`.
  let c := τ.dim (s + 50)
  have le_c : 2 * n ^ 2 * (9 * n).factorial ≤ c := hT.le_dim_succ (t := s + 49) <| by
    small [hT.absorbs.id_of_ack, hT.isSmallWithSpecialBasePoint.sizeLE.dim_le]
  -- The set `κ` of the gradings in the torus of degrees at most `c` is small.
  obtain ⟨κ, card_le : κ.card ≤ (2 * c + 1) ^ n,
      mem_κ : ∀ {a}, a ∈ κ ↔ a ∈ L.𝔷.complexSpan ∧ D.IsBoundedGrading c a⟩ :=
    D.isKilling.exists_finset_isBoundedGrading_card_le (fun _ ha _ ↦ L.isTorusAt.lie_eq_zero ha) c
  have absorbs := hT.dimAbsorbs_two_pow
  have few : κ.card ≤ τ.dim (t + 3 * 10 ^ 9) := τ.le_dim_of_level_le (s := s + 60)
    (card_le.trans (by unfold c; small [hT.sizeLE_dim.dim_le])) (by omega)
  -- One of them does not fail to generate the ideal at split places (`Fails`).
  let Fails (ρ) (w : WithPrime) := w.l ≤ τ (t + 10 ^ 10) →
    adLieSpan 𝔲 (ℂ ∙ L.transport w.v ρ) ≠ D.hodgeIdeal y φ
  obtain ⟨ρ, hρ, often⟩ : ∃ ρ ∈ κ, ¬ τ.AtSplitPlaces (t + 3 * 10 ^ 9) (Fails ρ) := by
    -- Else, as they are few, all fail together at split places, so at one place `w` over a small
    -- prime other than `p`.
    by_contra! each
    have together : τ.AtSplitPlaces (t + 3 * 10 ^ 9 + 20) fun w ↦ ∀ ρ ∈ κ, Fails ρ w :=
      .forall absorbs few each
    obtain ⟨w, w_le, ne : w.l ≠ L.p, all : ∀ ρ ∈ κ, Fails ρ w⟩ := together.exists_ne L.p
    -- But there the logarithm of Frobenius is regular, so a generator `ρ` comes from the torus. Its
    -- degrees are at most `c`, so it lies in `κ`.
    obtain ⟨ρ, mem, graded, generates⟩ :=
      L.exists_adLieSpan_eq h.degreeHeightLE.1 (frobenius.isRegularIn _ _ ne)
        (frobenius.logAt_mem _ _ ne) φ
    exact all ρ (mem_κ.2 ⟨mem, graded.mono le_c⟩) (w_le.trans (τ.mono (by omega))) generates
  -- The projection onto its centraliser has a small denominator `q`, so is a small mark of the
  -- lift.
  obtain ⟨mem, graded⟩ := mem_κ.1 hρ
  obtain ⟨q, q_le : q ≤ τ (r + 50), -, common : L.IsCommonDenominator c q⟩ :=
    L.exists_isCommonDenominator hT (s + 50) size_le one_pos (τ.one_le r)
  obtain ⟨m, rfl, marks : m.MarksDegrees 0 ρ⟩ :=
    common.exists_marksDegrees le_rfl 0 mem graded (den_top.dvd.trans (one_dvd q))
  have small : m.IsSmall σ τ t k :=
    { toHasCrudeDenominator := h.mono (by omega), isSmallNumberField := hK.of_le inf_le_left
      size_le := size_le.trans (τ.mono (by omega)), q_le := q_le.trans (τ.mono (by omega)) }
  exact ⟨X, L, m, ρ, small, marks, often⟩

/-- The main theorem in the scale `υ = τ.polySameDim Z` of polynomials in one number `Z`. Let `υ s`
bound the degree and height of `y`, and `2 ^ υ s` the denominators of `U = [mt, mt]` and `Z(mt)`
(`HasCrudeDenominator`). Let the indices satisfy `t ≥ s + 10¹²` and `u ≥ t + 3 · 10¹⁰`, and let
`Z ≥ τ (u + 200)`. The terms of `υ` up to about `u` lie between `Z` and a power of it below `2 ^ Z`;
so all small numbers in the proof are below `2 ^ υ s`. Then some hull (`IsHull`) is spanned by
integer vectors with entries at most `υ (u + 108)`. -/
theorem HasCrudeDenominator.exists_isHull_spanSizeLE_polySameDim {t u Z}
    (h : T.HasCrudeDenominator y σ (τ.polySameDim Z) s k) (ht : s + 10 ^ 12 ≤ t)
    (hu : t + 3 * 10 ^ 10 ≤ u) (le_Z : τ (u + 200) ≤ Z) :
    ∃ E, D.IsHull y E ∧ E.SpanSizeLE (τ.polySameDim Z (u + 108)) := by
  -- First the inequalities between `Z` and the terms of `υ` that the argument needs. The exponent
  -- `e` is below `Z` and `υ (u + 64) ≤ 2 ^ Z`, as `τ (u + 200) ≤ Z`.
  have hτ : τ.DimAbsorbs (ack 4) := h.1.dimAbsorbs_ack_four
  set υ := τ.polySameDim Z
  let e := τ.dim (u + 5)
  have large : e < Z := le_Z.trans_lt' (by small)
  have slow : υ (u + 64) ≤ 2 ^ Z := hτ.polySameDim_le_two_pow (le_Z.trans' (τ.mono (by omega)))
  -- The number of primes is `N = Z²`. It is large enough, as `e (Z + 1) ≤ (Z - 1) (Z + 1) < Z²`.
  have subsets := calc υ u
    _ ≤ Z ^ e := hτ.polySameDim_le_pow_dim le_Z
    _ ≤ (Z ^ 2).choose e := Nat.pow_le_choose_of_mul_le (by nlinarith)
  -- It is small enough, as five steps of `υ` absorb a fourth power.
  have pow_le : Z ^ 4 ≤ υ t :=
    υ.le_size_of_level_le (s := 0 + 5) (by small [τ.le_polySameDim Z 0]) (by omega)
  have crude := calc (υ u ^ Z ^ 2) ^ e
    _ ≤ ((2 ^ Z) ^ Z ^ 2) ^ Z := by grw [(υ.mono le_self_add).trans slow, large]
    _ = 2 ^ Z ^ 4 := by ring
    _ ≤ 2 ^ υ t := by grw [pow_le]
  -- It suffices that the rational points of `Z(B)` and `N(Z(B))` are small for a Hodge ideal `B`.
  have hy := h.degreeHeightLE.mem
  have size := h.1.sizeLE_dim.sizeIn
  refine HermitianDatum.exists_isHull_spanSizeLE (t := u + 82) (size.mono (by omega)) hy fun φ ↦ ?_
  -- A matrix marks the centraliser of a grading `ρ` that generates `B` at places over small primes
  -- (`often`).
  obtain ⟨X, L, mark, ρ, small : mark.IsSmall σ υ t k, marks : mark.MarksDegrees 0 ρ, often⟩ :=
    h.exists_marksDegrees ht φ
  have ideal : (D.hodgeIdeal y φ).IsIdeal (D.derivedMumfordTateAlgebra y).complexSpan :=
    ⟨hodgeIdeal_le hy, le_normalizer_adLieSpan⟩
  replace slow : υ (u + 64) ≤ 2 ^ υ t :=
    slow.trans (Nat.pow_le_pow_right two_pos (τ.le_polySameDim ..))
  -- This gives a small subspace `I` of `𝔤 ⊗ F` with the centraliser of `B`. The counts `subsets`,
  -- `crude` and `slow` are the numerical hypotheses, for `N = Z²` primes.
  obtain ⟨I, I_small : I.SpanSizeLE (υ (u + 64)),
      eq : (X.firstComponent I).centralizer = (D.hodgeIdeal y φ).centralizer⟩ :=
    marks.exists_spanSizeLE_centralizer_eq small hu ideal often (he := rfl) subsets crude slow
  -- The constants of `𝔤`, of `𝔤 ⊗ F` and of the diagonal are small, so smallness descends to `𝔤`.
  rw [← eq]
  exact X.spanSizeLE_comap_centralizer (size.mono (by omega))
    (small.hasSmallSpecialBasePoint.sizeIn.mono (by omega))
    (by small [X.natAbs_diagonal_le small.isSmallNumberField]) I_small

/-- **A small hull.** Let `y` satisfy the standing assumptions `HasCrudeDenominator`:
chiefly, it has degree and height at most `τ s`, and the projection onto its derived Mumford–Tate
algebra `U` has denominator at most `2 ^ τ s`. Then some hull, a semisimple algebra that contains
`U` and has the same centraliser (`IsHull`), is spanned by integer vectors with entries at most
`τ (s + 10 ^ 14)`. -/
theorem HasCrudeDenominator.exists_isHull_spanSizeLE (h : T.HasCrudeDenominator y σ τ s k) :
    ∃ E, D.IsHull y E ∧ E.SpanSizeLE (τ (s + 10 ^ 14)) := by
  -- Pass to the scale of polynomials in a large term `Z`, and back.
  obtain ⟨u, hu⟩ : ∃ u, u = s + 10 ^ 12 + 3 * 10 ^ 10 := ⟨_, rfl⟩
  have hτ := h.1.dimAbsorbs_ack_four
  let Z := τ (u + 200)
  have point : T.HasCrudeDenominator y σ (τ.polySameDim Z) s k :=
    h.of_le rfl le_rfl ((τ.mono (by omega)).trans (τ.le_polySameDim ..))
  obtain ⟨E, hE, small⟩ := point.exists_isHull_spanSizeLE_polySameDim le_rfl hu.ge le_rfl
  exact ⟨E, hE, small.mono <| calc
    _ ≤ Z ^ τ.dim (u + 108 + 5) := hτ.polySameDim_le_pow_dim le_rfl
    _ ≤ τ (u + 200 + 1) := τ.pow_le_size_succ_of_le_dim le_rfl (τ.dim_mono (by omega))
    _ ≤ _ := τ.mono (by omega)⟩

end CongruenceTower

end HermitianDatum
