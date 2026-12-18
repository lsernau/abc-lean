import New.Period.IntegralModel.Frobenius.HasseForm
import New.Period.IntegralModel.Frobenius.Differential

/-!
# The Eichler–Shimura congruence at the lowest level

This file proves that one branch of a Hecke correspondence at `p` reduces to Frobenius, as in the
relation `T_p ≡ F + V` on modular curves. Take a Shimura variety of dimension `N`, a large prime `p`
of good reduction that splits the group, the Hodge cocharacter `μ`, a CM base point and its data
(`SplitPrime`), and a valuation ring `O` of the function field of all levels that lies over the
generic point modulo `p`. An *extremal isometry* `β` is an automorphism of the tower of levels that
preserves the valuation of `O` and is a branch of the Hecke correspondence `μ(p)` whose Jacobian
determinant has the absolute value `|p| ^ N` of a Frobenius lift, like the quotient by the canonical
subgroup.

Main result (`IsExtremalIsometry.valuation_smul_sub_pow_lt`, known): `β t ≡ t ^ p` at `O` for each
affine coordinate `t` of the lowest level.

Idea: let `s` and `t = β s` be the coordinates of the point and of its image, `ρ` the residue
of `t_i - s_i ^ p`, and `q = p ^ N`. Then `ρ ^ q` is a quotient of forms of degree `O(p q)` at the
point, so a count with the Hilbert function gives a relation between `ρ ^ q` and `s`. As `ρ` has
the derivative zero, this leads to a relation of low degree between `ρ` and `s ^ p`. Many special
points with coordinates in `ℚ_p` are fixed by this branch. The relation specialises to them, and `ρ`
vanishes there by Fermat's little theorem; so the relation has no term free of `ρ`, which is absurd
for `ρ ≠ 0`. Used in `Frobenius.CanonicalLift`.

Reference: Madapusi, Youcis, On canonicity for integral models of Shimura varieties with
hyperspecial level, 2026, Lemma 7.4.10, Thm 7.4.21 (large p); Hodge type: S. Y. Lee 2020, §6.1;
Faltings–Chai 1990; Wedhorn 2000.
-/

open Matrix MulAction IsLocalRing MvPolynomial

noncomputable section

namespace HermitianDatum.CongruenceTower

variable {n : ℕ} {D : HermitianDatum n} {T : D.CongruenceTower} [T.IsCanonical] {p : ℕ}
  [Fact p.Prime] {v : PadicPlace p} [T.GoodReduction v]
  {J : T.WronskianChart} {i : T.κ} {j m : ℕ} {M E : T.formRing}
  {O : ValuationSubring T.FunctionField}

local notation "θ" => T.coord

local notation "Λ" => T.baseRing v

local notation "𝕜" => ZMod p

local notation "𝒦" => T.deckGroup

local notation "𝐪" => p ^ dim D

/-! ### The count -/

variable (e : T.SplitPrime v)

/-- A bound, independent of `p`, for the degrees of the relations that are tested in
`sum_smul_eq_zero_of_relation`. The test points of `e` (the translates of the base point by
`testMaps`) detect vanishing modulo `p` up to the degree `N * testExponent`, for the dimension `N`.
The first factor is the constant in the bound for the Hilbert function. The second is `w + 1`: the
forms that express the correspondence have the degree `w p ^ (N + 1)`, and they are multiplied by
the powers `θ ^ p ^ (N + 1)` of the coordinates (`not_linearIndependent_sub_pow`). -/
abbrev SplitPrime.testExponent : ℕ := e.hilbertBound * (n * (2 * (D.dim * T.weight) + 1) + 2)

local notation "𝐜" => SplitPrime.testExponent e

variable {s : T.κ → O} (hs : ∀ b, s b = J.ξ (T.coord b))
include hs

section

variable [Algebra (ZMod p) (ResidueField O)]

/-- **A quotient of invariant forms has a relation of bounded degree.** Let the integral function
`f = M / E` be a quotient of invariant forms of degree `j ≠ 0`. The monomials in `f` and the affine
coordinates, with exponents below `e.hilbertBound` and `j * e.hilbertBound`, are dependent modulo
the place `O` over the generic point modulo `p`, over the prime field `𝕜`: their numerators are more
than the Hilbert function allows. -/
theorem SplitPrime.not_linearIndependent_boxMonomial (chart : T.IsGaussPlace v O)
    (hM : IsHomogeneous j M) (hE : IsHomogeneous j E) (fixed : ∀ κ ∈ 𝒦, κ • M = M ∧ κ • E = E)
    (pos : j ≠ 0) (ne : J.ξ E ≠ 0) {f : O} (eq : J.ξ M = J.ξ E * f) :
    ¬ LinearIndependent 𝕜 (boxMonomial
      (residue O f) (residue O ∘ s ∘ J ∘ .succ) e.hilbertBound (j * e.hilbertBound)) := by
  -- Clear denominators, find a relation over the number field by the count, scale it to be
  -- primitive, and reduce it modulo `p`.
  -- The empty family is independent, so the bound for the number of forms is positive.
  have rank_ne : e.hilbertBound ≠ 0 := fun zero ↦ by
    simpa [zero] using e.not_linearIndependent (c := 1) (F := Empty.elim)
  -- The monomials have the common denominator `E ^ m θ_(J 0) ^ (N j m)` and the numerators `F`.
  set m := e.hilbertBound
  let F (x : Fin m × (Fin D.dim → Fin (j * m))) := M ^ (x.1 : ℕ) * E ^ (m - x.1) *
    ∏ c, θ (J c.succ) ^ (x.2 c : ℕ) * θ (J 0) ^ (j * m - x.2 c)
  have factor {d l A B} (hA : IsHomogeneous d A) (hB : IsHomogeneous d B) (i : Fin l) :
      IsHomogeneous (d * l) (A ^ (i : ℕ) * B ^ (l - i) : T.formRing) := by
    simpa [← mul_add] using (hA.pow i).mul (hB.pow (l - i))
  have degree (x) : IsHomogeneous ((D.dim + 1) * (j * m)) (F x) := by
    simpa [add_mul, add_comm] using! (factor hM hE x.1).mul <|
      SetLike.prod_mem_graded _ _ _ (F := .univ) fun c _ ↦
        factor (isHomogeneous_coord (J c.succ)) (isHomogeneous_coord (J 0)) (x.2 c)
  have invariant (x κ) (hκ : κ ∈ 𝒦) : κ • F x = F x := by
    simp [F, Finset.smul_prod', fixed κ hκ, smul_coord_of_mem_deckGroup hκ]
  -- There are `m (j m) ^ N` of them, so they are dependent.
  obtain ⟨c, dependent : ∑ x, c x • F x = 0, c_ne : ∃ x, c x ≠ 0⟩ :=
    Fintype.not_linearIndependent_iff.1
      (e.not_linearIndependent (mul_ne_zero pos rank_ne) degree invariant (by simp [m]))
  -- Divide by a largest coefficient `c k`. The new coefficients `a` lie in `Λ`.
  obtain ⟨k, ck_ne, largest⟩ := exists_ne_zero_forall_map_le (Λ).valuation (Function.ne_iff.2 c_ne)
  let a (x) : Λ := ⟨c x / c k, (Λ).div_mem_of_valuation_le (largest x)⟩
  have one : a k = 1 := Subtype.ext (div_self ck_ne)
  have scaled : ∑ x, (a x).1 • F x = 0 := by
    simp [a, div_eq_inv_mul, mul_smul, ← Finset.smul_sum, dependent]
  -- Evaluate at `ξ`, where `θ_(J 0) = 1`, and cancel `E ^ m`. This relates the monomials `μ`.
  let ι : Λ →+* O :=
    (J.ξ.toRingHom.comp (algebraMap _ _)).codRestrict O chart.isIntegralOver.algebraMap_mem
  let μ := boxMonomial f (s ∘ J ∘ .succ) m (j * m)
  have value (x) : J.ξ (F x) = μ x * J.ξ E ^ m := by
    rw [← pow_mul_pow_sub _ x.1.is_le']
    simp [F, μ, boxMonomial, hs, eq, J.ξ_coord]
    ring
  have evaluated : (∑ x, ι (a x) * μ x : O) * J.ξ E ^ m = 0 := by
    simpa [Algebra.smul_def, value, mul_assoc, Finset.sum_mul] using! congr(J.ξ $scaled)
  have relation : ∑ x, ι (a x) * μ x = 0 :=
    Subtype.ext (eq_zero_of_ne_zero_of_mul_right_eq_zero (pow_ne_zero m ne) evaluated)
  -- The residues of the coefficients lie in `𝕜`, as `Λ` lies in `ℤ_p`.
  have := O.charP_residueField Fact.out chart.lt
  have digit (x) : ∃ γ : ℕ, ↑p ∣ a x - γ :=
    PadicPlace.integers.exists_dvd_sub e.mem_range_ofPadic (a x)
  choose γ close using digit
  have residues (x) : residue O (ι (a x)) = algebraMap 𝕜 _ (γ x) := by
    simpa [sub_eq_zero] using map_dvd ((residue O).comp ι) (close x)
  refine Fintype.not_linearIndependent_iff.2 ⟨(γ ·), ?_, k, fun zero ↦ ?_⟩
  · simpa [Algebra.smul_def, residues, μ, boxMonomial] using congrArg (residue O) relation
  · -- The coefficient `γ k` is the residue of `a k = 1`.
    simpa [zero, one] using residues k

variable {e} in
/-- **A relation of bounded degree**, the first half of the proof that `ρ = 0`. Let `β` keep `O` and
have the Jacobian of a Frobenius lift (`IsExtremalIsometry`). Let `s` be the affine coordinates of
the point `ξ` over the generic point modulo `p`, `t = β s_i`, `ρ` the residue of `t - s_i ^ p`, and
`q = p ^ N`. The monomials in `ρ ^ q` and the residues of the coordinates of the chart `J`, with
exponents below `e.hilbertBound` and `𝐜 p q` for `𝐜 = testExponent`, are dependent over the prime
field `𝕜`. -/
theorem SplitPrime.IsExtremalIsometry.not_linearIndependent_sub_pow {β}
    (h : e.IsExtremalIsometry O β) {t : O} (ht : t = β • J.ξ (T.coord i)) :
    let ρ := residue O t - residue O (s i) ^ p
    ¬ LinearIndependent 𝕜 (boxMonomial (ρ ^ 𝐪) (residue O ∘ s ∘ J ∘ .succ) e.hilbertBound
      (𝐜 * p ^ (D.dim + 1))) := by
  -- One has `t ^ q ≡ Y_i / Y_0`, with invariant forms `Y` of degree `w p q`.
  intro ρ free
  let w := n * (2 * (D.dim * T.weight) + 1) + 1
  obtain ⟨Y, hY : ∀ a, IsHomogeneous (w * p ^ (D.dim + 1)) (Y a), fixed, ne, near⟩ :=
    h.exists_valuation_sub_lt
  replace near : O.valuation (J.ξ (Y i) / J.ξ (Y (J 0)) - t ^ 𝐪) < 1 := ht ▸ near i
  -- So `ρ ^ q ≡ t ^ q - s_i ^ (p q)` is the residue of `f = Y_i / Y_0 - s_i ^ (p q)`.
  have := O.charP_residueField Fact.out h.isGauss.lt
  let g : O := ⟨J.ξ (Y i) / J.ξ (Y (J 0)), by
    simpa using add_mem (O.mem_of_valuation_le_one _ near.le) (t ^ 𝐪).2⟩
  have g_eq : residue O g = residue O (t ^ 𝐪) := O.residue_eq_iff_valuation_sub_lt_one.2 near
  let f := g - s i ^ p ^ (D.dim + 1)
  have f_eq : residue O f = ρ ^ 𝐪 := by
    simp [f, ρ, g_eq, sub_pow_char_pow, pow_succ', pow_mul]
  -- This is a quotient `M / E` of forms of degree `j = (w + 1) p q`, where `M` is a minor of `Y`
  -- and `θ ^ (p q)`.
  let G (a b) := Y a * θ b ^ p ^ (D.dim + 1)
  let j := (w + 1) * p ^ (D.dim + 1)
  have hG (a b) : IsHomogeneous j (G a b) := by
    simpa only [j, add_one_mul w] using (hY a).mul (isHomogeneous_coord_pow b _)
  let M := G i (J 0) - G (J 0) i
  let E := G (J 0) (J 0)
  have invariant (κ) (hκ : κ ∈ 𝒦) : κ • M = M ∧ κ • E = E := by
    simp [M, E, G, smul_sub, fixed _ κ hκ, smul_coord_of_mem_deckGroup hκ]
  have M_eq : J.ξ M = J.ξ E * f := by
    simp [M, E, G, f, g, hs, J.ξ_coord, mul_sub, mul_div_cancel₀ _ ne]
  -- Apply the count to `f`. It asks for exponents below `j * e.hilbertBound = 𝐜 p q`.
  have size : 𝐜 * p ^ (D.dim + 1) = j * e.hilbertBound := by ring
  have j_ne : j ≠ 0 := by simp [j, NeZero.ne p]
  have E_ne : J.ξ E ≠ 0 := by simpa [E, G, J.ξ_coord] using ne
  rw [← f_eq, size] at free
  exact e.not_linearIndependent_boxMonomial hs h.isGauss (sub_mem (hG ..) (hG ..)) (hG ..)
    invariant j_ne E_ne M_eq free

end

namespace SplitPrime.IsExtremalIsometry

variable {e} {β} (h : e.IsExtremalIsometry O β)
include h

section

variable {t : O} (ht : t = β • J.ξ (T.coord i))
include ht

/-! ### The test points -/

/-- **Relations between a point and its parent specialise.** Let `s` be the affine coordinates of
the point `ξ` over the generic point modulo `p`, and `t` the coordinate `i` of its parent `ξ β` (the
analogue of the quotient by the canonical subgroup). Let `η` be a test point, a translate of the
base point by one of the Hecke maps `testMaps`, with the integral coordinates `z`, `z_(J 0) = 1`.
Its parent has the same coordinates, so each polynomial relation modulo `p` between `t` and `s`
holds between `z_i` and `z`. -/
theorem specializesOver_of_parent {ψ} (hψ : ψ ∈ e.testMaps) {η : T.Point ℂ}
    (multiple : (T.basePoint.translate ψ).IsMultiple η) (one : η (T.coord (J 0)) = 1)
    {z : T.κ → v.ring} (hz : ∀ b, z b = η (T.coord b)) :
    SpecializesOver ℤ (residue O ∘ Option.elim' t s) (residue _ ∘ Option.elim' (z i) z) := by
  -- The conjugate `γ` of the reflex norm by `ψ` leads to the parent `x = γ o` of `η`, whose divided
  -- coordinates `d` are those of `η` times a unit.
  let γ := ψ⁻¹ * e.torusHecke e.μ * ψ
  let x := γ • e.baseVertex
  let d := e.dividedCoordAt x
  obtain ⟨parent, c, size, divided⟩ := e.exists_parent_test (γ := γ) hψ rfl multiple
  have unit : v.ring.valuation (η (d (J 0))) = 1 := by rwa [divided, one, mul_one]
  have ratio : η (d i) = η (d (J 0)) * z i := by rw [divided, divided, one, mul_one, hz]
  -- Read the relation `Q` as a polynomial `P` in `t` over the forms, put `d i / d (J 0)` for `t`,
  -- and clear the denominator. This gives a sum of forms `G`.
  intro Q relation
  let P : Polynomial T.formRing := aeval (Option.elim' .X (.C ∘ T.coord)) Q
  let G := (P.scaleRoots (d (J 0))).eval (d i)
  -- Where the denominator is a unit, the relation says that `G` is small.
  have small_iff {Ω} [Field Ω] {V : ValuationSubring Ω} {ζ : T.Point Ω} {w : _ → V} {u : V}
      (hw : ∀ b, w b = ζ (θ b)) (unit : V.valuation (ζ (d (J 0))) = 1)
      (ratio : ζ (d i) = ζ (d (J 0)) * u) :
      aeval (residue V ∘ Option.elim' u w) Q = 0 ↔ V.valuation (ζ G) < 1 := by
    have evaluated : P.eval₂ ζ.toRingHom u = V.subtype (aeval (Option.elim' u w) Q) := by
      rw [← Polynomial.coe_eval₂RingHom, RingHom.map_aeval, RingHom.map_aeval]
      congr 2
      ext (_ | b) <;> simp [hw]
    have value : ζ G = ζ (d (J 0)) ^ P.natDegree * P.eval₂ ζ.toRingHom u := by
      simpa [← ratio, G] using P.scaleRoots_eval₂_mul ζ.toRingHom u (d (J 0))
    rw [← RingHom.map_aeval, V.residue_eq_zero_iff_valuation_lt_one, value, evaluated, map_mul,
      map_pow, unit, one_pow, one_mul, V.coe_subtype]
  -- The parent at `ξ` is unique. So if `κ x` is a parent, it is `β o`, and at `ξ κ` the ratio is
  -- `t`.
  have conjugates (κ) (hκ : κ ∈ 𝒦) (here : e.HasParent O (κ • x)) :
      O.valuation (J.ξ.translate κ G) < 1 := by
    have value (b) : J.ξ.translate κ (d b) = J.ξ (e.dividedCoordAt (β • e.baseVertex) b) := by
      rw [Point.translate_apply, e.smul_dividedCoordAt hκ, here.unique h.toHasParent]
    refine (small_iff (fun b ↦ ?_) ?_ ?_).1 relation
    · simp [hs, smul_coord_of_mem_deckGroup hκ]
    · rw [value, h.valuation_dividedCoordAt]
    · rw [value, value, ht, ← e.apply_dividedCoordAt_eq_mul h.mem_isometryGroup.1]
  -- So `G` is small at `η`, which is the relation there.
  rw [small_iff hz unit ratio]
  exact parent.valuation_lt_one_of_parent h.isGauss one (fun b ↦ hz b ▸ (z b).2) conjugates

/-- **A relation of low degree has no constant term.** Let `P(t - s_i ^ p, u ^ p) = 0` hold modulo
`p`, for the affine coordinates `s` of the point `ξ` over the generic point, the coordinates `u` of
the chart `J` among them, and `t = β s_i`. Here `P(X, Z)` has the coefficients `a` in the prime
field and a degree below `testExponent`, a bound independent of `p`, in each `Z_c`. Then
`P(0, u) = 0` modulo `p`, as this holds at enough CM points, the translates of the base point by the
Hecke maps `testMaps`. -/
theorem sum_smul_eq_zero_of_relation [Algebra 𝕜 (ResidueField O)] (m) (a : _ → 𝕜) :
    let u := residue O ∘ s ∘ J ∘ Fin.succ
    ∑ k, a k • boxMonomial (residue O t - residue O (s i) ^ p) (u ^ p) m 𝐜 k = 0 →
      ∑ k, a k • boxMonomial 0 u m 𝐜 k = 0 := by
  -- Lift the coefficients to `ℕ`. The polynomial `P(0, Z)` has a low degree.
  intro u relation
  obtain ⟨a, rfl⟩ := ZMod.natCast_zmod_surjective.comp_left a
  let P := ∑ k, C (a k : Λ) * boxMonomial 0 (X ∘ J ∘ Fin.succ) m 𝐜 k
  have degree : P.totalDegree ≤ D.dim * 𝐜 := totalDegree_finsetSum_le fun k _ ↦ by
    grw [totalDegree_mul, totalDegree_C, boxMonomial, totalDegree_mul, totalDegree_pow,
      totalDegree_finsetProd]
    simpa using Finset.univ.sum_le_card_nsmul _ _ fun c _ ↦ (k.2 c).is_le'
  -- At an integral point with the coordinates `w`, `P(0, θ)` is small if and only if `P(0, w) ≡ 0`.
  have small_iff {Ω} [Field Ω] {V : ValuationSubring Ω} {ζ : T.Point Ω} {w : _ → V}
      (hw : ∀ b, w b = ζ (θ b)) : V.valuation (ζ (aeval θ P)) < 1 ↔
        ∑ k, a k • boxMonomial 0 (residue V ∘ w ∘ J ∘ Fin.succ) m 𝐜 k = 0 := by
    have value : ζ (aeval θ P) = (∑ k, a k * boxMonomial 0 (w ∘ J ∘ Fin.succ) m 𝐜 k : V) := by
      simp [P, boxMonomial, hw]
    rw [value, ← V.residue_eq_zero_iff_valuation_lt_one]
    simp [boxMonomial]
  simp only [Function.comp_apply, Nat.cast_smul_eq_nsmul] at relation ⊢
  rw [← small_iff hs]
  -- Test it at a point `η`. Its coordinates `z` lie in `ℤ_p`, so Frobenius fixes their residues
  -- (Fermat's little theorem).
  refine e.valuation_lt_of_forall_test h.isGauss degree fun ψ hψ η multiple one ↦ ?_
  have padic (b) : η (θ b) ∈ v.padicInt := by
    rw [multiple.apply_eq_div one (isHomogeneous_coord b)]
    exact e.hasRatiosIn ψ hψ b (J 0)
  let z (b) : v.ring := ⟨η (θ b), (padic b).1⟩
  let r := residue _ ∘ z
  have fermat : r ^ p = r := funext fun b ↦ by
    simp only [r, Pi.pow_apply, Function.comp_apply, ← map_pow, v.residue_eq_residue_iff]
    exact v.abs_pow_sub_lt_one (padic b)
  -- The relation between `t` and `s` passes to the residues `r` of `z`, with `r_i` in place of `t`.
  have special : ∑ k, a k • boxMonomial (r i - (r ^ p) i) ((r ^ p) ∘ J ∘ Fin.succ) m 𝐜 k = 0 := by
    have := h.specializesOver_of_parent hs ht hψ multiple one (z := z)
      (fun _ ↦ rfl)
      (∑ k, a k • boxMonomial (X none - X (some i) ^ p) ((X ∘ some ∘ J ∘ Fin.succ) ^ p) m 𝐜 k)
      (by simpa [u, boxMonomial] using relation)
    simpa [r, boxMonomial] using this
  -- As `r ^ p = r`, this is `P(0, r) = 0`.
  rw [fermat, sub_self] at special
  exact (small_iff (w := z) fun _ ↦ rfl).2 special

end

omit hs in
/-- **The congruence relation.** Let `O` be a Gauss place, a valuation ring of the function field
over the generic point modulo `p`. Let the symmetry `β` preserve `O` and be a branch of the Hecke
correspondence `μ(p)` with the Jacobian of a lift of Frobenius (`IsExtremalIsometry`). Then
`β t ≡ t ^ p` modulo the maximal ideal of `O`, for each affine coordinate `t = θ_i / θ_(J 0)` of
the chart `J` (the value of `T.coord i` at its generic point `J.ξ`). -/
theorem valuation_smul_sub_pow_lt (i) :
    O.valuation (β • J.ξ (T.coord i) - J.ξ (T.coord i) ^ p) < 1 := by
  -- Consider the coordinates `s` of `ξ` and the coordinate `t` of the parent.
  have chart := h.isGauss
  have := O.charP_residueField Fact.out chart.lt
  let s (b) : O := ⟨J.ξ (θ b), chart.coord_mem b⟩
  have fixed (b) (κ : T.placeInertia O) : κ • (s b).1 = s b :=
    J.smul_chartRing κ.2.1 (J.coordinate v b)
  let t : O := ⟨β • s i, (mem_stabilizer_set.1 h.mem_isometryGroup.2 _).2 (s i).2⟩
  -- The residues of the coordinates are `p`-independent over the constants `S` of the gradient.
  -- These contain the `p`-th powers and the residue of `t`.
  let u := s ∘ J ∘ Fin.succ
  have dual (b c) : gradient J b (u c) = if b = c then 1 else 0 := by
    simp [u, s, ← chartCoord_eq, gradient_chartCoord]
  obtain ⟨S, digits, mem⟩ :=
    (chart.isLogBase J).exists_linearIndependent (p := p) (fun _ ↦ fixed _) dual
  have pow_mem (b) : residue O (s b) ^ p ∈ S := (mem _ (fixed b)).1
  have t_mem : residue O t ∈ S :=
    (mem t (e.placeInertia_smul_smul_eq h (fixed _))).2 (e.valuation_gradient_smul_lt h (fixed _))
  -- They contain the prime field `𝕜`.
  let := ZMod.algebra (ResidueField O) p
  have constants : ∀ c, algebraMap 𝕜 _ c ∈ S := ZMod.natCast_zmod_surjective.forall.2 (by simp)
  -- The relations of low degree between the residue `ρ` of `t - s_i ^ p` and the `u ^ p` have no
  -- term free of `ρ`. So for `ρ ≠ 0` the monomials in `ρ ^ q` and `u` would be independent, against
  -- the count.
  have eq : residue O t = residue O (s i) ^ p := by
    by_contra other
    let ρ := residue O t - residue O (s i) ^ p
    have free : LinearIndependent 𝕜
        (boxMonomial (ρ ^ 𝐪) (residue O ∘ u) e.hilbertBound (𝐜 * p ^ (D.dim + 1))) :=
      linearIndependent_boxMonomial_of_relations (S := { S with algebraMap_mem' := constants })
        digits (fun _ ↦ pow_mem _) (sub_mem t_mem (pow_mem _)) (sub_ne_zero.2 other)
        (h.sum_smul_eq_zero_of_relation (fun _ ↦ rfl) rfl) _
    exact h.not_linearIndependent_sub_pow (fun _ ↦ rfl) rfl free
  exact (O.residue_eq_iff_valuation_sub_lt_one (b := s i ^ p)).1 eq

end SplitPrime.IsExtremalIsometry

end HermitianDatum.CongruenceTower
