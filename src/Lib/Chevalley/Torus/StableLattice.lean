import Lib.Chevalley.Torus.NormElement
import Lib.LinearAlgebra.Subspace.Avoidance

/-!
# Lattices adapted to a tamely ramified torus

This file constructs, for a point `b` of a torus over `ℚ_p`, a lattice like the Dieudonné module of
the reduction of an abelian variety with complex multiplication. Let `G` be the split group of `H`
with torus `T`, let `p` be large, and let `W` be the Witt vectors of the place `v`, with fraction
field `K` and Frobenius `σ`. A frame is an element of `G`; its columns span its lattice. The
cocharacter `μ` is minuscule and nonzero on each simple factor, and `b ∈ G(W) μ(p)` is fixed by `σ`
and lies in the torus `θ T θ⁻¹`. Inertia acts on its cocharacters through `w`, and it splits over
the tame extension `K(ϖ)`, where `ϖ ^ ε = p` for the order `ε` of the Weyl group. The *orbit sum* of
a cocharacter `ν` (`orbitSum`) is `∑ w γ ν`, where `γ ϖ` runs through the `ε` conjugates of `ϖ`.

The main result assumes that the decomposition group preserves the lattice of `θ`, and that the
valuation of `b` is the orbit sum of `μ`. It gives `h` with `h⁻¹ b σ(h) ∈ G(W) μ(p)` whose lattice
agrees with that of `θ` up to a factor `p`, with a Hodge filtration close to one that the torus
fixes (`exists_isHodgeFrame_of_orbitSum_eq`). The valuation of `b` is the cocharacter `β` such that
`θ⁻¹ b θ ∈ G(O) β(ϖ)`, for the valuation ring `O` of `v` (`IsInPosition`). It is always the orbit
sum of a Weyl conjugate of `μ` (`exists_isInPosition_orbitSum`), so `b = y t` with `t` a norm from
`K(ϖ)` and `y` bounded. Then `y σ` moves some lattice by one step at most, so `p h⁻¹ b σ(h) μ(p)⁻¹`
is integral for a basis `h` of its image under `σ`, and the Kottwitz invariant removes the factor
`p`. `Lib.Chevalley.Torus.TorusLattice` applies this to any maximal torus over `ℚ_p`.

Reference: Kisin, *Mod p points on Shimura varieties of abelian type*, JAMS 30, 2017, Lemma 2.2.2
(`exists_isInPosition_orbitSum`) and Prop. 1.1.19; Langlands–Rapoport, Lemma 5.11, as cited there.
-/

open Matrix IsLocalRing MulAction

namespace ChevalleyLattice

variable {n : ℕ} {H : ChevalleyLattice n} {ν β χ : Fin H.rank → ℤ}

/-! ### The valuation of a point of the torus -/

/-- Let `ϖ` lie in the maximal ideal of a valuation ring `O`, and let `t` and `m` be points of the
parabolic subgroup of `χ`. If `t` lies in `GLₙ(O) β(ϖ)` and `m t m⁻¹` in `ν(ϖ) GLₙ(O)`, then `β` and
`ν` have the same Killing product with `χ`. -/
theorem form_eq_of_parabolic_conj {F : Type} [Field F] {O : ValuationSubring F} {ϖ : Fˣ}
    {t m : GL (Fin n) F} (hϖ : O.valuation ϖ < 1) (hm : m ∈ H.parabolic F χ)
    (ht : t ∈ H.parabolic F χ) (order : t * (H.cocharacter β ϖ)⁻¹ ∈ O.generalLinear (Fin n))
    (type : (H.cocharacter ν ϖ)⁻¹ * (m * t * m⁻¹) ∈ O.generalLinear (Fin n)) :
    H.form χ β = H.form χ ν := by
  -- Compare the valuations `D` of the determinants of the diagonal block of each degree `d`.
  have blocks (ν) : H.form χ ν = ∑ d ∈ .image (H.degree χ) .univ,
      d * ∑ i with H.degree χ i = d, H.degree ν i := by
    rw [form_apply, ← Finset.sum_fiberwise_of_maps_to fun _ ↦ Finset.mem_image_of_mem (H.degree χ)]
    simp +contextual [Finset.mul_sum, Finset.sum_filter]
  rw [blocks, blocks]
  congr! 2 with d
  have upper (g : H.parabolic F χ) : H.MapsFiltration χ χ g.1 := g.2.2
  let D : H.parabolic F χ →* O.ValueGroupˣ := MonoidHom.toHomUnits
    { toFun g := O.valuation (g.1.1.principalMinor {i | H.degree χ i = d})
      map_one' := by simp [principalMinor, submatrix_one]
      map_mul' g g' := (congrArg _ <| principalMinor_mul fun i _ j _ k _ ↦ by
        grind [Ideal.mem_bot, upper g i k, upper g' k j]).trans (map_mul ..) }
  -- The character `D` is trivial on integral elements, and known on the values `s ν = ν(ϖ)`.
  have le (k : H.parabolic F χ) (hk : k.1 ∈ O.generalLinear (Fin n)) : D k ≤ 1 :=
    (O.valuation_le_one_iff _).2 (det_mem_of_forall_mem fun _ _ ↦ hk.1 _ _)
  have unit (k : H.parabolic F χ) (hk : k.1 ∈ O.generalLinear (Fin n)) : D k = 1 :=
    (le k hk).antisymm (by simpa using le k⁻¹ (inv_mem hk))
  let s (ν) : H.parabolic F χ := ⟨H.cocharacter ν ϖ, torus_le_parabolic (cocharacter_mem_torus ϖ)⟩
  have value (ν) : D (s ν) = O.valuation ϖ ^ ∑ i with H.degree χ i = d, H.degree ν i := by
    rw [← map_zpow₀, ← Units.val_zpow_eq_zpow_val, ← Finset.prod_zpow_eq_zpow_sum,
      ← Finset.prod_coe_sort]
    simp [D, s, val_cocharacter, principalMinor, submatrix_diagonal]
  -- It has the same value on `t` and on `m t m⁻¹`, so on `s β` and `s ν`.
  lift t to H.parabolic F χ using ht
  lift m to H.parabolic F χ using hm
  have left : D t = D (s β) := by simpa [mul_inv_eq_one] using unit (t * (s β)⁻¹) order
  have right : D (s ν) = D t := by simpa [inv_mul_eq_one] using unit ((s ν)⁻¹ * (m * t * m⁻¹)) type
  apply zpow_right_injective₀ (O.valuation.pos_iff.2 ϖ.ne_zero) hϖ.ne
  simp only [← value, left, right]

variable {d p : ℕ} [Fact p.Prime] {H : MinusculeChevalleyLattice n d} {v : PadicPlace p}
  {θ : GL (Fin n) ℂ} {b : GL (Fin n) v.WittField} (lt : H.characteristicBound < p)
  (position : H.IsInPosition v.wittIntegers (IsUnit.natCast p).unit b H.μ)
  (hb : v.inFrame θ b ∈ H.torus ℂ) (fixed : v.frobeniusGL b = b)

include hb fixed in
/-- An element `γ` of the decomposition group permutes the eigenvalues of `b` as it
permutes the columns of `θ`: if the entry `(i, j)` of `θ⁻¹ γ(θ)` is not zero, then `γ` takes the
`j`-th eigenvalue to the `i`-th. -/
theorem map_apply_eq_of_ne_zero {γ} (hγ : γ ∈ v.decompositionGroup) :
    ∀ i j, (θ.cocycle γ).1 i j ≠ 0 →
      γ ((v.inFrame θ b).1 j j) = (v.inFrame θ b).1 i i := by
  obtain ⟨d, eq⟩ := H.isLargeCharacteristic_of_charZero.exists_eq_diagonal_of_mem_torus hb
  simp only [eq, diagonal_apply_eq]
  refine (GeneralLinearGroup.map_conj_eq_iff eq).1 ?_
  -- The entries of `b` lie in `ℚ_p`, which `γ` fixes.
  have rational : (v.toComplexGL b).map γ.toRingHom = v.toComplexGL b := by
    obtain ⟨B, rfl⟩ := v.frobeniusGL_eq_self_iff.1 fixed
    rw [v.toComplexGL_map_ofPadic]
    exact GeneralLinearGroup.ext fun i j ↦ v.apply_ofPadic_of_isometry hγ (B i j)
  simpa [mul_assoc] using rational

variable {ϖ : ℂˣ} {β χ : Fin H.rank → ℤ} (root : (ϖ : ℂ) ^ Nat.card H.weylGroup = p)
  (order : H.IsInPosition v.ring ϖ (v.inFrame θ b) β) (hθ : θ ∈ H.identityComponent ℂ)

include lt hb fixed root order hθ in
/-- Let `b` have the valuation `β`: its diagonal matrix `θ⁻¹ b θ` lies in `G(O) β(ϖ)`. If `γ` lies
in the decomposition group, then `θ⁻¹ γ(θ)` lies in the centraliser of `β`, since `γ` permutes the
eigenvalues of `b` and preserves their absolute values. -/
theorem cocycle_mem_gradedAut {γ} (hγ : γ ∈ v.decompositionGroup) :
    θ.cocycle γ ∈ H.levi ℂ β := by
  have size (i) : v.abs ϖ ^ H.degree β i = v.abs ((v.inFrame θ b).1 i i) := by
    rw [(mul_inv_mem_integralGroup_iff_abs lt hb (cocharacter_mem_torus _)).1 order]
    simp [val_cocharacter]
  have same (i j) (ne : (θ.cocycle γ).1 i j ≠ 0) : H.degree β i = H.degree β j := by
    apply (v.strictAnti_abs_zpow root).injective
    simp only [size, ← map_apply_eq_of_ne_zero hb fixed hγ i j ne]
    exact hγ _
  exact mem_gradedAut_perp_iff.2 ⟨(cocycle_mem_identityComponent hθ γ).1, same⟩

include lt position hb root order hθ in
/-- Let `b ∈ G(W) μ(p)` have the valuation `β`, so `θ⁻¹ b θ ∈ G(O) β(ϖ)`. If inertia fixes the
cocharacter `θ χ θ⁻¹`, then `β` has the same Killing product (`form`) with `χ` as `ε w₀ μ`, for some
`w₀` in the Weyl group. Here `ε` is the order of the Weyl group and `ϖ ^ ε = p`. A generic `χ`
will show that `β` is an orbit sum. -/
theorem exists_form_valuation_eq (levi : ∀ γ : v.inertia, θ.cocycle γ ∈ H.levi ℂ χ) :
    ∃ w₀ : H.weylGroup, H.form χ β = H.form χ ((Nat.card H.weylGroup : ℤ) • w₀ H.μ) := by
  -- The flag of `θ` for `χ` is that of a frame `g` over `K`, so that of a frame `k` over `W`.
  have hW := isLargeCharacteristic_wittIntegers (v := v) lt
  let ι := GeneralLinearGroup.map (n := Fin n) v.wittIntegers.subtype
  obtain ⟨g, hg, standard : (v.toComplexGL g)⁻¹ * θ ∈ H.levi ℂ χ⟩ :=
    exists_inv_mul_mem_levi_of_cocycle_mem hθ levi
  obtain ⟨k, ⟨hk, -⟩, iwasawa : (ι k)⁻¹ * g ∈ H.parabolic _ χ⟩ :=
    hW.exists_inv_mul_mem_parabolic χ ⟨hg, mem_gradedAut_top hg.1⟩
  -- In another such frame `a = k u` the matrix of `b` is `(w₀ μ)(p)` times an integral one.
  obtain ⟨u, ⟨hu, upper : u ∈ H.parabolic _ χ, -⟩, w₀, integral⟩ :=
    hW.exists_iwasawa_of_minuscule v.irreducible_prime H.mem_minuscule (fun _ _ ↦ le_of_lt)
      (mul_mem (inv_mem (map_subtype_mem_integralGroup hk)) position)
  let a := ι (k * u)
  have ha : a ∈ H.integralGroup v.wittIntegers := map_subtype_mem_integralGroup (mul_mem hk hu)
  have type : (H.cocharacterAtPrime p (w₀ H.μ))⁻¹ * (a⁻¹ * b * a) ∈
      H.integralGroup v.wittIntegers := by
    simpa only [a, map_mul, _root_.mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one] using
      mul_mem integral ha
  have frame : a⁻¹ * g ∈ H.parabolic _ χ := by
    simpa [a, mul_assoc] using mul_mem (inv_mem (map_mem_parabolic _ upper)) iwasawa
  -- The change of frame `m` from `a` to `θ` lies in the parabolic subgroup. It conjugates the
  -- diagonal matrix of `b` to that matrix, in which `p` is the power `ε` of the uniformizer.
  let m := (v.toComplexGL a)⁻¹ * θ
  have parabolic : m ∈ H.parabolic ℂ χ := by
    have image : v.toComplexGL (a⁻¹ * g) ∈ H.parabolic ℂ χ := map_mem_parabolic _ frame
    simpa [m, mul_assoc] using mul_mem image (levi_le_parabolic standard)
  have bounded : (H.cocharacter ((Nat.card H.weylGroup : ℤ) • w₀ H.μ) ϖ)⁻¹ *
      (m * v.inFrame θ b * m⁻¹) ∈ H.integralGroup v.ring := by
    simpa only [m, toComplexGL_cocharacterAtPrime root, map_mul, map_inv, MonoidHom.mk'_apply,
      _root_.mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left] using
      toComplexGL_mem_integralGroup_iff.2 type
  have small := v.ring_valuation_lt_one_iff.2 (v.abs_mem_Ioo_of_pow_eq_prime root).2
  exact ⟨w₀, form_eq_of_parabolic_conj small parabolic (torus_le_parabolic hb) order.2 bounded.2⟩

variable [Fintype (v.inertia ⧸ stabilizer v.inertia ϖ.1)] {w : v.inertia →* H.weylGroup}
  (induces : ∀ γ : v.inertia, H.Induces (θ.cocycle γ) (w γ))
include lt root induces position hb fixed hθ

/-- **The valuation of `b` is an orbit sum.** Let `b ∈ G(W) μ(p)`, with `W` the Witt vectors, be a
`ℚ_p`-point of the torus `θ T θ⁻¹`, on whose cocharacters inertia acts by `w`. Then `θ⁻¹ b θ` is
`β(ϖ)` times an integral point of `G`, where `β` is the orbit sum of `w₀ μ` for some `w₀` in the
Weyl group. -/
theorem exists_isInPosition_orbitSum :
    ∃ w₀ : H.weylGroup, H.IsInPosition v.ring ϖ (v.inFrame θ b) (orbitSum ϖ w (w₀ H.μ)) := by
  -- The stabiliser `J` of `ϖ` fixes the eigenvalues of `b`, so `b` has a valuation `β`.
  let J := stabilizer v.inertia ϖ.1
  have index : J.index = Nat.card H.weylGroup := v.index_stabilizer_of_pow_eq_prime root
  have tame (i) : (v.inFrame θ b).1 i i ∈ FixedPoints.subfield J ℂ := fun γ ↦
    map_apply_eq_of_ne_zero hb fixed γ.1.2.abs_map i i
      (apply_ne_zero_of_mem_torus (cocycle_mem_torus lt root induces γ γ.2) i)
  obtain ⟨β, order : (H.cocharacter β ϖ)⁻¹ * v.inFrame θ b ∈ H.integralGroup v.ring⟩ :=
    (isLargeCharacteristic_of_lt v.ring lt).exists_inv_cocharacter_mul_mem hb fun i ↦ by
      simpa only [← map_zpow₀, v.ring_valuation_eq_iff] using
        v.exists_abs_eq_abs_root_zpow root index.dvd (tame i)
  rw [← (commute_cocharacter_of_mem_torus hb β ϖ).inv_right.eq] at order
  -- Inertia fixes `β` and the orbit sums. If they all differ, it fixes some `χ` that is orthogonal
  -- to none of the differences.
  by_contra! ne
  let V := ⨅ γ, (w γ).1.toLinearMap.fixedSubmodule
  let δ (w₀ : H.weylGroup) := orbitSum ϖ w (w₀ H.μ) - β
  have invariant (w₀) : δ w₀ ∈ V := Submodule.mem_iInf _ |>.2 fun γ ↦ by
    have valuation : (w γ).1 β = β := (induces γ).mem_gradedAut_iff_apply_eq.1
      (cocycle_mem_gradedAut lt hb fixed root order hθ γ.2.abs_map)
    simpa [δ, valuation] using map_orbitSum lt root induces γ _
  have pos (w₀) : 0 < H.form (δ w₀) (δ w₀) :=
    form_self_pos (sub_ne_zero.2 fun eq ↦ ne w₀ (by rwa [eq]))
  obtain ⟨⟨χ, hχ⟩, generic : ∀ w₀, H.form χ (δ w₀) ≠ 0⟩ :=
    Module.Dual.exists_forall_apply_ne_zero (fun w₀ ↦ (H.form.flip (δ w₀)).domRestrict V)
      fun w₀ ↦ ⟨⟨δ w₀, invariant w₀⟩, (pos w₀).ne'⟩
  replace hχ : ∀ γ, (w γ).1 χ = χ := by simpa [V] using hχ
  -- But `χ` has the same product with `β` as with some `ε w₀ μ`, so as with the orbit sum of
  -- `w₀ μ`.
  obtain ⟨w₀, form_eq : H.form χ β = H.form χ ((Nat.card H.weylGroup : ℤ) • w₀ H.μ)⟩ :=
    exists_form_valuation_eq lt position hb root order hθ fun γ ↦
      (induces γ).mem_gradedAut_iff_apply_eq.2 (hχ γ)
  have each (γ) : H.form χ ((w γ).1 (w₀ H.μ)) = H.form χ (w₀ H.μ) := by
    rw [← form_map_map (w γ) χ (w₀ H.μ), hχ]
  refine generic w₀ ?_
  rw [map_sub, form_eq, map_smul]
  simp [each, ← index, J, Subgroup.index_eq_card]

/-! ### The adapted lattice -/

include order in
/-- **An adapted lattice next to a Galois-fixed one.** Let `μ` be nonzero on each simple factor. Let
the decomposition group of `v` preserve the lattice spanned by the columns of `θ`, and let
`θ⁻¹ b θ ∈ G(O) β(ϖ)` for the orbit sum `β = ∑ w γ μ`. Then some Hodge frame `h`
spans the same lattice up to a factor `p`, and its Hodge filtration is close to the filtration of
`θ`, which the torus fixes. Precisely, `h⁻¹ b σ(h) ∈ G(W) μ(p)`, and there is `m` such that
* `m` is filtered and centralises `β`, and `p m`, `p m⁻¹` are integral;
* `m θ⁻¹ h` is an integral automorphism that is filtered modulo a `(p - 2)`-th root of `p`. -/
theorem exists_isHodgeFrame_of_orbitSum_eq (noncompact : H.compactPart ℂ H.μ = ⊥)
    (sum : orbitSum ϖ w H.μ = β)
    (stable : ∀ γ ∈ v.decompositionGroup, θ.cocycle γ ∈ v.ring.generalLinear (Fin n)) :
    ∃ h, H.IsHodgeFrame v b h ∧
      ∃ m ∈ H.parabolic ℂ H.μ ⊓ H.levi ℂ β, v.abs.IsBoundedWithInverse p m ∧
        m * (θ⁻¹ * v.toComplexGL h) ∈ H.parahoric v.dividedPowerIdeal := by
  -- Write `b = y t`, with `t` a norm of valuation `β` and `y` bounded. Next to `θ` there is a
  -- lattice that `y σ` moves by one step at most, and `t` by the step `μ` up to a small error. By
  -- the Kottwitz invariant the first step is zero.
  -- The norm `N` of `μ(ϖ)` is the matrix of a point `t` over `K`, and has the valuation of `b`.
  obtain ⟨t, norm⟩ := exists_inFrame_eq_norm lt root induces rfl
  set N := v.inFrame θ t with ht
  have torus : N ∈ H.torus ℂ := norm ▸ normElement_mem_torus
  have valuation : H.IsInPosition v.ring ϖ N β := by
    -- The conjugates of `ϖ` have the absolute value of `ϖ`.
    rw [IsInPosition, mul_inv_mem_integralGroup_iff_abs lt torus (cocharacter_mem_torus _)]
    simp [norm, ← sum, ← normElement_const, val_normElement, v.abs_inertia_smul]
  let y := b * t⁻¹
  have bounded : v.inFrame θ y ∈ H.integralLevi v β := by
    rw [map_mul, map_inv, ← ht]
    exact ⟨by simpa [mul_assoc] using mul_mem order (inv_mem valuation),
      gradedAut_mono bot_le (mul_mem hb (inv_mem torus))⟩
  -- Hence `‖g⁻¹ y σ(g)‖ < p ^ 2` for some `g` such that `g` and `σ(g)` are next to `θ`.
  have levi (γ) (hγ : γ ∈ v.decompositionGroup) : θ.cocycle γ ∈ H.integralLevi v β :=
    ⟨⟨cocycle_mem_identityComponent hθ γ, stable γ hγ⟩,
      cocycle_mem_gradedAut lt hb fixed root order hθ hγ⟩
  have tame : ¬p ∣ (stabilizer v.inertia ϖ.1).index := by
    simpa only [v.index_stabilizer_of_pow_eq_prime root] using not_dvd_card_weylGroup lt
  obtain ⟨g, step : v.abs.matrixNorm (v.toComplexGL (g⁻¹ * y * v.frobeniusGL g)).1 < p ^ 2,
      source : v.abs.IsBoundedWithInverse p (θ⁻¹ * v.toComplexGL g),
      target : v.abs.IsBoundedWithInverse p (θ⁻¹ * v.toComplexGL (v.frobeniusGL g)),
      central : θ⁻¹ * v.toComplexGL (v.frobeniusGL g) ∈ H.identityComponent ℂ ⊓ H.levi ℂ β⟩ :=
    exists_matrixNorm_sigmaConj_lt lt hθ tame (cocycle_mem_torus lt root induces) levi bounded
  -- The same bound holds for `x = g⁻¹ y t h μ(p)⁻¹`, for some basis `h = σ(g) k` with `k ∈ G(W)`
  -- whose flag is as claimed. So `p` clears the denominators of `x`.
  have near : v.abs.matrixNorm (v.toComplexGL (g⁻¹ * y) * θ).1 ≤ p := by
    simpa [mul_assoc] using (source.inv.mul_of_mem bounded.1.2).le
  let x (h) := g⁻¹ * y * t * h * (H.cocharacterAtPrime p H.μ)⁻¹
  obtain ⟨h, basis : (v.frobeniusGL g)⁻¹ * h ∈ H.integralGroup v.wittIntegers,
      bound : v.abs.matrixNorm (v.toComplexGL (x h)).1 < p ^ 2, flag⟩ :=
    exists_matrixNorm_mul_norm_lt lt root induces (z := g⁻¹ * y) (g := v.frobeniusGL g)
      norm.symm sum central target near step
  refine ⟨h, ?_, flag⟩
  have small : (p : v.WittField) • (x h).1 ∈ v.wittIntegers.matrix :=
    v.prime_smul_mem_of_matrixNorm_lt bound
  have inner : v.frobeniusGL g ∈ H.identityComponent _ :=
    toComplexGL_mem_identityComponent_iff.1 ((mul_mem_cancel_left (inv_mem hθ)).1 central.1)
  have hh : h ∈ H.identityComponent _ := (mul_mem_cancel_left (inv_mem inner)).1 basis.1
  -- Now `h⁻¹ b σ(h) = r μ(p)` with `r = k⁻¹ σ(x)`. By the Kottwitz invariant `r ∈ G(W)`.
  let r := h⁻¹ * b * v.frobeniusGL h * (H.cocharacterAtPrime p H.μ)⁻¹
  have product : r = ((v.frobeniusGL g)⁻¹ * h)⁻¹ * v.frobeniusGL (x h) := by
    simp [r, x, y, fixed, mul_assoc]
  have integral : (p : v.WittField) • r.1 ∈ v.wittIntegers.matrix := by
    rw [product, Units.val_mul, ← mul_smul_comm]
    exact mul_mem basis.2.2 fun i j ↦ by simpa using! v.frobenius_mem_wittIntegers _ (small i j)
  have kottwitz : r ∈ H.integralGroup v.wittIntegers :=
    (isLargeCharacteristic_wittIntegers lt).mem_integralGroup_of_sigmaConj_eq
      v.irreducible_prime H.mem_minuscule noncompact v.frobenius_mem_wittIntegers
      position hh (by simp [r, mul_assoc]) integral
  exact ⟨hh.1, kottwitz⟩

end ChevalleyLattice
