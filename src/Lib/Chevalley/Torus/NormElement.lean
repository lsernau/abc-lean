import Lib.Chevalley.Torus.Parahoric
import Lib.Padic.Display.Basic

/-!
# The norm of a minuscule cocharacter

This file shows that, in a tamely ramified torus of a `p`-adic group `G`, the norm of the value of a
minuscule cocharacter `μ` at a uniformiser moves a lattice as `μ(p)` does, up to a small error. Here
`G` is an adjoint Chevalley group with split torus `T`, `W` is the ring of Witt vectors at a large
`p`-adic place of `ℂ` with valuation ring `O`, and `K = W[1/p]`. The torus is `θ T θ⁻¹`, for a
complex matrix `θ`. It splits over `K(ϖ)`, where `ϖ ^ ε = p` for the order `ε` of the Weyl group
(`map_eq_one_of_smul_eq`), and the *norm* `t` is the product of the `ε` Galois conjugates of
`θ μ(ϖ) θ⁻¹`. The columns of a matrix span a lattice, and `‖·‖` is the largest absolute value of an
entry.

Let `g` and `z` be matrices over `K` with `‖θ⁻¹ g‖, ‖g⁻¹ θ‖, ‖z θ‖ ≤ p` and `‖z g‖ < p ^ 2`.
Let `θ⁻¹ g` lie in `G(ℂ)` and centralise the sum `β` of the Galois conjugates of `μ`. Then
`‖z t h μ(p)⁻¹‖ < p ^ 2` for some `h ∈ g G(W)` (`exists_matrixNorm_mul_norm_lt`). The idea is to
replace `ϖ` by `ϖ - X`. Let `n` be this norm, `E = ±(X ^ ε - p)` the product of the conjugates of
`ϖ - X`, and `f` an automorphism over `O[X]` with `f(0) = 1` such that the values of `h f` at the
conjugates of `ϖ` give the conjugate flags of the torus. Then `z n h f μ(E)⁻¹` has no pole.
At a unit `x` the norm is `β(-x)` times a point congruent to `1`, so the
bound holds there, and at `X = 0` by the maximum principle. `Lib.Chevalley.Torus.StableLattice`
uses the result to find a lattice adapted to the torus.

Reference: Kisin, Mod p points on Shimura varieties of abelian type, JAMS 30, 2017, Prop. 1.1.19(2);
Kottwitz, Isocrystals with additional structure, 1985.
-/

open Matrix IsLocalRing Polynomial

noncomputable section

/-- Let `t` be diagonal with the entries `d i`. An automorphism `γ` of `ℂ` fixes `θ t θ⁻¹` if and
only if `γ (d j) = d i` whenever the entry `(i, j)` of the cocycle `θ⁻¹ γ(θ)` is nonzero. -/
theorem Matrix.GeneralLinearGroup.map_conj_eq_iff {n} {θ t : GL (Fin n) ℂ} {γ : ℂ ≃+* ℂ} {d}
    (eq : t.1 = diagonal d) :
    (θ * t * θ⁻¹).map γ.toRingHom = θ * t * θ⁻¹ ↔
      ∀ i j, (θ.cocycle γ).1 i j ≠ 0 → γ (d j) = d i := by
  set s := θ.cocycle γ with s_eq
  calc _ ↔ s * t.map γ.toRingHom = t * s := by
        rw [map_mul, map_mul, map_inv, mul_inv_eq_iff_eq_mul, s_eq, mul_assoc θ⁻¹,
          inv_mul_eq_iff_eq_mul]
        simp only [mul_assoc]
    _ ↔ ∀ i j, s.1 i j * γ (d j) = d i * s.1 i j := by
        simp [Units.ext_iff, ← Matrix.ext_iff, eq, diagonal_map]
    _ ↔ _ := by simp [mul_comm (d _), or_iff_not_imp_right]

/-- Multiplying an invertible matrix on the right by an element of `GLₙ(O)` does not raise the
largest absolute value of an entry. -/
theorem PadicPlace.matrixNorm_mul_le_of_mem {n p} [Fact p.Prime] {v : PadicPlace p}
    {k : GL (Fin n) ℂ} (hk : k ∈ v.ring.generalLinear (Fin n)) (g : GL (Fin n) ℂ) :
    v.abs.matrixNorm (g * k).1 ≤ v.abs.matrixNorm g.1 := by
  simpa using v.abs.matrixNorm_mul_le_mul (A := g.1) le_rfl (v.matrixNorm_le_one_iff.2 hk.1)

namespace ChevalleyLattice

variable {n : ℕ} {H : ChevalleyLattice n} {Q : Type} [Fintype Q] {μ : Fin H.rank → ℤ}
  {ν : Q → Fin H.rank → ℤ} {c : Q → ℂˣ}

/-! ### Products of values of cocharacters -/

variable (H ν) in
/-- The product of the values at `c q` of finitely many cocharacters `ν q`; it lies in the split
torus. If the `ν q` are the Galois conjugates of `μ` and the `c q` those of `x`, it is the norm of
`μ(x)`. -/
def normElement : (Q → ℂˣ) →* GL (Fin n) ℂ :=
  H.torusPoint.comp (.pi fun a ↦ ∏ q, Pi.evalMonoidHom _ q ^ ν q a)

theorem val_normElement :
    (H.normElement ν c).1 = diagonal fun a ↦ ↑(∏ q, c q ^ H.degree (ν q) a) := by
  -- The simple root `b` takes the value `∏ q, c q ^ ν q b`; exchange the two products.
  refine congrArg diagonal (funext fun a ↦ congrArg Units.val ?_)
  calc _ = ∏ b, ∏ q, c q ^ (H.wt a b * ν q b) := by
        simp [← Finset.prod_zpow, _root_.zpow_mul']
    _ = ∏ q, c q ^ ∑ b, H.wt a b * ν q b := by
        rw [Finset.prod_comm]
        simp only [Finset.prod_zpow_eq_zpow_sum]

theorem normElement_mem_torus : H.normElement ν c ∈ H.torus ℂ := torusPoint_mem

/-- For a constant family `u`, the norm is the value at `u` of the sum of the `ν q`. -/
theorem normElement_const (u : ℂˣ) : H.normElement ν (fun _ ↦ u) = H.cocharacter (∑ q, ν q) u :=
  congrArg H.torusPoint (funext fun a ↦ by simp [Finset.prod_zpow_eq_zpow_sum])

/-- **The poles of the norm cancel.** Let `μ` and the `ν q` be minuscule, and let the numbers `ϖ q`
be distinct. Put `E = ∏ (ϖ q - X)`, and let `n = ∏ (ν q)(ϖ q - X)` be the norm (`normElement`). Let
`g` be an automorphism over `ℂ[X]` such that each `g(ϖ q)` maps the filtration by the degrees for
`μ` into that for `ν q`. Then `n g μ(E)⁻¹` has no pole: it agrees with a polynomial matrix at all
`x` other than the `ϖ q`. -/
theorem exists_polynomial_eq_normElement_mul (hμ : μ ∈ H.minuscule) (hν : ∀ q, ν q ∈ H.minuscule)
    {ϖ : Q → ℂ} (distinct : ϖ.Injective) {g : GL (Fin n) ℂ[X]} (hg : g ∈ H.autGroup ℂ[X])
    (filtered : ∀ q, H.MapsFiltration μ (ν q) (g.map (evalRingHom (ϖ q)))) :
    ∃ A : Matrix (Fin n) (Fin n) ℂ[X], ∀ x, ∀ c : Q → ℂˣ, (∀ q, c q = ϖ q - x) →
      A.map (evalRingHom x) =
        (H.normElement ν c * g.map (evalRingHom x) * (H.cocharacter μ (∏ q, c q))⁻¹).1 := by
  -- The entry `(a, i)` of `g` is multiplied by the powers `(ϖ q - X) ^ (-m a i q)`, and it vanishes
  -- at `ϖ q` to the order `m a i q`.
  let m (a i q) := H.degree μ i - H.degree (ν q) a
  have vanishes (a i q) : (C (ϖ q) - X) ^ (m a i q).toNat ∣ g.1 a i :=
    H.isLargeCharacteristic_of_charZero.pow_dvd_of_minuscule hμ (hν q) hg
      ((mapsFiltration_map_iff (by simp [ker_evalRingHom, ← Ideal.span_singleton_neg (X - _)])).1
        (filtered q)) a i
  have product (a i) : ∏ q, (C (ϖ q) - X) ^ (m a i q).toNat ∣ g.1 a i :=
    Fintype.prod_dvd_of_coprime ((pairwise_coprime_X_sub_C distinct).mono fun _ _ coprime ↦
      .pow (by simpa using coprime.neg_neg)) (vanishes a i)
  choose G eq using product
  -- So the negative powers cancel.
  let A (a i) := (∏ q, (C (ϖ q) - X) ^ (-m a i q).toNat) * G a i
  refine ⟨of A, fun x c hc ↦ Matrix.ext fun a i ↦ ?_⟩
  have power (q) : (c q).1 ^ (-m a i q).toNat = c q ^ (-m a i q) * c q ^ (m a i q).toNat := by
    simp only [← zpow_natCast, ← zpow_add₀ (c q).ne_zero]
    exact congrArg _ (by omega)
  calc _ = (∏ q, (c q).1 ^ (-m a i q).toNat) * (G a i).eval x := by simp [A, eval_prod, hc]
    _ = (∏ q, (c q).1 ^ (-m a i q)) * (g.1 a i).eval x := by
      simp [power, eq, eval_prod, Finset.prod_mul_distrib, ← hc, mul_assoc]
    _ = _ := by
      rw [← map_inv, mul_cocharacter_apply, Units.val_mul, val_normElement, diagonal_mul]
      simp [m, zpow_sub₀, ← Finset.prod_zpow, div_eq_mul_inv, Finset.prod_mul_distrib,
        mul_right_comm]

/-! ### The maximum principle -/

variable {p : ℕ} [Fact p.Prime] {v : PadicPlace p}

/-- The value of a cocharacter at a unit is integral, with integral inverse. -/
theorem cocharacter_mem_generalLinear (ν) {u : ℂˣ} (unit : v.abs u = 1) :
    H.cocharacter ν u ∈ v.ring.generalLinear (Fin n) := by
  let u₀ := v.ring.unitGroupMulEquiv ⟨u, AbsoluteValue.valuation_eq_one_iff.2 unit⟩
  simpa [map_cocharacter] using! v.ring.map_subtype_mem_generalLinear (H.cocharacter ν u₀)

/-- If the numbers `c q` are congruent to `1` modulo the maximal ideal, so is their norm. -/
theorem matrixNorm_normElement_sub_one_lt (near : ∀ q, c q ∈ v.ring.principalUnitGroup) :
    v.abs.matrixNorm ((H.normElement ν c).1 - 1) < 1 := by
  refine (v.matrixNorm_lt_iff one_pos).2 fun i j ↦ v.ring_valuation_lt_one_iff.1 ?_
  obtain rfl | ne := eq_or_ne i j
  · simpa [val_normElement] using
      (v.ring.mem_principalUnitGroup_iff _).1 (prod_mem fun q _ ↦ zpow_mem (near q) _)
  · simp [val_normElement, ne]

/-- **The maximum principle bounds the norm.** Let `μ` and the `ν q` be minuscule. Let the numbers
`ϖ q` be distinct and of absolute value less than `1`, and let `N` be the norm `∏ (ν q)(ϖ q)`.
Let the automorphism `u` centralise the sum `β` of the `ν q`. Let `f` be an automorphism over `O[X]`
with `f(0) = 1` such that `u f(ϖ q)` maps the filtration for `μ` into that for `ν q`. If
`‖M‖ ‖u‖ ≤ r` and `‖M u‖ < r`, then `‖M N u μ(∏ ϖ q)⁻¹‖ < r`. Here `‖·‖` is the largest absolute
value of an entry. -/
theorem matrixNorm_mul_normElement_lt (hμ : μ ∈ H.minuscule) (hν : ∀ q, ν q ∈ H.minuscule)
    {β} (sum : ∑ q, ν q = β) {ϖ : Q → ℂˣ} (distinct : Function.Injective fun q ↦ (ϖ q).1)
    (small : ∀ q, v.abs (ϖ q) < 1) {u} (central : u ∈ H.levi ℂ β)
    {f} (hf : f ∈ H.autGroup v.ring[X]) (zero : f.map (eval₂RingHom v.ring.subtype 0) = 1)
    (filtered : ∀ q, H.MapsFiltration μ (ν q) (u * f.map (eval₂RingHom v.ring.subtype (ϖ q).1)))
    {M : GL (Fin n) ℂ} {r}
    (le : v.abs.matrixNorm M.1 * v.abs.matrixNorm u.1 ≤ r) (near : v.abs.matrixNorm (M * u).1 < r) :
    v.abs.matrixNorm (M * H.normElement ν ϖ * u * (H.cocharacter μ (∏ q, ϖ q))⁻¹).1 < r := by
  -- Let `n(X) = ∏ (ν q)(ϖ q - X)` and `E = ∏ (ϖ q - X)`. The family `F = u f` cancels the poles of
  -- `n`, so `A = M n F μ(E)⁻¹` is a polynomial matrix.
  let F := u.map C * f.map (mapRingHom v.ring.subtype)
  have F_eq (x) : F.map (evalRingHom x) = u * f.map (eval₂RingHom v.ring.subtype x) := by
    ext
    simp [F, Matrix.mul_apply, eval_map]
  obtain ⟨B, B_eq⟩ := exists_polynomial_eq_normElement_mul hμ hν distinct (g := F)
    (mul_mem (H.map_mem_autGroup C central.1) (H.map_mem_autGroup _ hf)) (by simpa only [F_eq])
  let A := M.1.map C * B
  have value (x : ℂ) (c : Q → ℂˣ) (hc : ∀ q, c q = ϖ q - x) : A.map (evalRingHom x) =
      (M * H.normElement ν c * F.map (evalRingHom x) * (H.cocharacter μ (∏ q, c q))⁻¹).1 := by
    rw [Matrix.map_mul, B_eq _ c hc]
    simp [Function.comp_def, mul_assoc]
  -- The claim is about `A(0)`. It suffices to bound `A(x)` for the units `x`.
  have pos : 0 < r := v.abs.matrixNorm_nonneg.trans_lt near
  suffices at_unit : ∀ x, v.abs x = 1 → v.abs.matrixNorm (A.map (evalRingHom x)) < r by
    have at_zero : v.abs.matrixNorm (A.map (evalRingHom 0)) < r :=
      (v.matrixNorm_lt_iff pos).2 fun i j ↦
        have ⟨x, unit, large⟩ := v.exists_abs_eval_zero_le (A i j)
        large.trans_lt ((v.matrixNorm_lt_iff pos).1 (at_unit x unit) i j)
    rwa [value 0 ϖ (by simp), F_eq, zero, mul_one] at at_zero
  -- Write `ϖ q - x = c q (-x)`, where `c q` is congruent to `1`. So is the norm `d` of the `c q`,
  -- and `M d u` is less than `r`.
  intro x unit
  lift x to ℂˣ using .mk0 x fun eq ↦ by simp [eq] at unit
  have size (q) : v.abs (1 - ϖ q / x) = 1 := congrArg NNReal.toReal
    (v.valuation.map_one_sub_of_lt (show v.abs _ < 1 by simpa [unit] using small q))
  let c (q) : ℂˣ := .mk0 (1 - ϖ q / x) fun eq ↦ by simpa [eq] using size q
  let d := H.normElement ν c
  have close : v.abs.matrixNorm (d.1 - 1) < 1 := matrixNorm_normElement_sub_one_lt fun q ↦ by
    rw [v.ring.mem_principalUnitGroup_iff, v.ring_valuation_lt_one_iff]
    simpa [c, unit] using small q
  have main : v.abs.matrixNorm (M * d * u).1 < r :=
    (v.matrixNorm_mul_mul_le ..).trans_lt <| max_lt near <|
      (mul_le_mul_of_nonneg_right le v.abs.matrixNorm_nonneg).trans_lt
        (mul_lt_of_lt_one_right pos close)
  -- Now `n(x) = d β(-x)`, and `β(-x)` commutes with `u`. So `A(x) = M d u k` with `k` integral.
  have at_x : f.map (eval₂RingHom v.ring.subtype x) ∈ v.ring.generalLinear (Fin n) := by
    convert v.ring.map_subtype_mem_generalLinear (f.map (evalRingHom ⟨x, unit.le⟩))
    ext
    exact eval₂_at_apply v.ring.subtype ⟨x, unit.le⟩
  let k := H.cocharacter β (-x) * f.map (eval₂RingHom v.ring.subtype x) *
    (H.cocharacter μ (∏ q, c q * -x))⁻¹
  have integral : k ∈ v.ring.generalLinear (Fin n) :=
    mul_mem (mul_mem (cocharacter_mem_generalLinear _ (by simpa)) at_x)
      (inv_mem (cocharacter_mem_generalLinear μ (by simp [c, size, unit])))
  have product : A.map (evalRingHom x.1) = (M * d * u * k).1 := by
    rw [value x (c * fun _ ↦ -x) fun q ↦ by simp [c, sub_mul], map_mul, normElement_const, sum]
    simp only [F_eq, k, d, mul_assoc, Pi.mul_apply,
      (commute_cocharacter_of_mem_gradedAut central (-x)).left_comm]
  rw [product]
  exact (v.matrixNorm_mul_le_of_mem integral _).trans_lt main

end ChevalleyLattice

/-! ### Flags over the splitting field -/

namespace ChevalleyLattice

open MulAction

attribute [local instance] Units.mulDistribMulActionRight

variable {n d p : ℕ} {H : MinusculeChevalleyLattice n d} (lt : H.characteristicBound < p)
include lt

/-- A large prime exceeds the order of the Weyl group by more than `1`. -/
theorem card_weylGroup_add_one_lt : Nat.card H.weylGroup + 1 < p := by
  grind [card_weylGroup_le, characteristicBound]

theorem not_dvd_card_weylGroup : ¬p ∣ Nat.card H.weylGroup :=
  Nat.not_dvd_of_pos_of_lt Nat.card_pos (by grind [card_weylGroup_add_one_lt lt])

-- Inertia acts on the cocharacters of the torus of `θ` through `w`.
variable [Fact p.Prime] {v : PadicPlace p} {θ : GL (Fin n) ℂ} {ϖ : ℂˣ}
  (root : (ϖ : ℂ) ^ Nat.card H.weylGroup = p)
  {w : v.inertia →* H.weylGroup} (induces : ∀ γ : v.inertia, H.Induces (θ.cocycle γ) (w γ))
include root induces

/-- **The torus `θ T θ⁻¹` splits over `K(ϖ)`**, where `ϖ ^ ε = p` for the order `ε` of the Weyl
group: if inertia acts on its cocharacters through `w`, the elements that fix `ϖ` act trivially. -/
theorem map_eq_one_of_smul_eq {γ : v.inertia} (fixes : γ • ϖ.1 = ϖ) : w γ = 1 := by
  -- An element `τ` fixes the coweight `θ (h ν)` of the torus if and only if `w τ` fixes `ν`: both
  -- say that the cocycle at `τ` centralises `ν`.
  let h := H.coweight ℂ
  have fixed_iff (τ : v.inertia) (ν) : τ • θ.1 *ᵥ h ν = θ.1 *ᵥ h ν ↔ (w τ).1 ν = ν :=
    (cocycle_mem_levi_iff (induces τ).mem).symm.trans (induces τ).mem_gradedAut_iff_apply_eq
  -- So the entries of the coweights lie in the fixed field of the kernel of `w`, which `γ` fixes.
  refine Subtype.ext (LinearEquiv.ext fun ν ↦ (fixed_iff γ ν).1 (funext fun i ↦ ?_))
  exact v.smul_eq_of_smul_root_eq root (not_dvd_card_weylGroup lt) fixes fun τ ↦
    congrFun ((fixed_iff τ ν).2 congr($(τ.2).1 ν)) i

/-- On the stabiliser of `ϖ` the cocycle of `θ` lies in the torus. -/
theorem cocycle_mem_torus : ∀ γ ∈ stabilizer v.inertia ϖ.1, θ.cocycle γ ∈ H.torus ℂ :=
  fun γ fixes ↦ by
    simpa [map_eq_one_of_smul_eq lt root induces fixes, induces_one_iff] using! induces γ

/-- The element `w τ` depends only on the conjugate `τ ϖ`, so `γ` permutes these elements as it
permutes the conjugates. -/
theorem map_out_smul (γ : v.inertia) (q : v.inertia ⧸ stabilizer v.inertia ϖ.1) :
    w (γ • q).out = w γ * w q.out := by
  obtain ⟨h, eq⟩ := QuotientGroup.mk_out_eq_mul (stabilizer v.inertia ϖ.1) (γ • q.out)
  rw [← Quotient.mk_smul_out, eq]
  simp [map_eq_one_of_smul_eq lt root induces h.2]

/-- **A polynomial family of automorphisms through the conjugate flags.** Let `p` be large, `P` the
parabolic subgroup of the minuscule cocharacter `μ`, and `ϖ` the uniformiser of the field `K(ϖ)`,
over which the torus splits.
Inertia acts on the cocharacters of the torus through `w`. As `θ⁻¹ γ(θ)` induces `w γ`, the matrix
`θ` takes the filtration for `w γ μ` to the flag `γ(θ) P`. Let `h` be a matrix over `K` whose flag
is close to that of `θ`: for some `m ∈ P` the matrix `m θ⁻¹ h` is an integral automorphism with its
reduction in `P`. Then `m θ⁻¹ h` lies in `P` even modulo a `(p - 2)`-th root of `p`
(`dividedPowerIdeal`). And there is an automorphism `f` over `O[X]` with `f(0) = 1` such that each
`h f(γ ϖ)` takes the standard flag to `γ(θ) P`; this family cancels the poles of the norm. -/
theorem exists_polynomial_mapsFiltration {h m} (hm : m ∈ H.parabolic ℂ H.μ)
    (close : m * (θ⁻¹ * v.toComplexGL h) ∈ H.parahoric (maximalIdeal v.ring)) :
    m * (θ⁻¹ * v.toComplexGL h) ∈ H.parahoric v.dividedPowerIdeal ∧
      ∃ f ∈ H.autGroup v.ring[X], f.map (eval₂RingHom v.ring.subtype 0) = 1 ∧
        ∀ γ, H.MapsFiltration H.μ (w γ H.μ)
          (θ⁻¹ * v.toComplexGL h * f.map (eval₂RingHom v.ring.subtype (γ • ϖ.1))) := by
  -- The flag `θ P` is some `h exp(Z) P` with `Z` small, so `γ(θ) P` is `h exp(γ Z) P`.
  have hO : H.IsLargeCharacteristic v.ring := isLargeCharacteristic_of_lt _ lt
  have large := hO.map v.ring.subtype
  set a := θ⁻¹ * v.toComplexGL h with a_eq
  obtain ⟨c, hc, c_eq : c.rationalize = m * a⟩ := close
  obtain ⟨Z₀, mem, cell : c * H.translation Z₀ ∈ H.parabolic _ H.μ⟩ :=
    H.exists_mul_translation_mem_of_mem_filtered hO (ringJacobson_eq_maximalIdeal _).ge hc
  let Z := v.ring.subtype ∘ Z₀
  have small (i) : v.abs (Z i) < 1 :=
    v.residue_eq_zero_iff_abs_lt_one.1 ((residue_eq_zero_iff _).2 (mem i))
  have flag : a * H.translation Z ∈ H.parabolic ℂ H.μ := by
    have eq : m * (a * H.translation Z) = (c * H.translation Z₀).rationalize := by
      rw [map_mul, c_eq, H.map_translation hO, ← mul_assoc]
      rfl
    rw [← mul_mem_cancel_left hm, eq]
    exact map_mem_parabolic _ cell
  have moved (γ : v.inertia) : a * H.translation (γ.1.toRingHom ∘ Z) =
      θ.cocycle γ * (a * H.translation Z).map γ.1.toRingHom := by
    simp [a_eq, γ.2.map_toComplexGL, H.map_translation large, mul_assoc,
      -RingEquiv.toRingHom_eq_coe]
  -- The stabiliser of `ϖ` fixes the flag, so its coordinate `Z` on the big cell. Hence `p` divides
  -- `Z ^ ε`, and `ε ≤ p - 2`.
  have fixed (i) : Z i ∈ FixedPoints.subfield (stabilizer v.inertia ϖ.1) ℂ := fun γ ↦ by
    have conjugate : a * H.translation (γ.1.1.toRingHom ∘ Z) ∈ H.parabolic ℂ H.μ := by
      rw [moved]
      exact mul_mem (torus_le_parabolic (cocycle_mem_torus lt root induces γ γ.2))
        (map_mem_parabolic _ flag)
    exact congrFun (H.comp_eq_of_map_eq large (f := .id ℂ) rfl conjugate flag) i
  have dvd (i) : ↑p ∣ Z₀ i ^ Nat.card H.weylGroup := v.natCast_dvd_pow root (fixed i) (small i)
  have near : H.translation Z₀ ∈ H.parabolic _ H.μ v.dividedPowerIdeal :=
    (H.translation_mem_filtered_iff hO).2 fun i ↦ v.mem_dividedPowerIdeal_iff.2 <|
      (dvd i).trans (pow_dvd_pow _ (by grind [card_weylGroup_add_one_lt lt]))
  have c_mem : c ∈ H.parabolic _ H.μ v.dividedPowerIdeal :=
    (mul_mem_cancel_right near).1 (H.parabolic_bot_le cell)
  -- Let `R` take the conjugates of `ϖ` to those of `Z`, and put `f = exp(R)`.
  have interpolation (i) : ∃ R : v.ring[X], R.eval 0 = 0 ∧
      ∀ γ : v.inertia, R.eval₂ v.ring.subtype (γ • ϖ.1) = γ • Z i :=
    v.exists_integral_interpolation root (fixed i) (small i)
  choose R zero value using interpolation
  refine ⟨⟨c, c_mem, c_eq⟩, H.translation R, H.expAdUnit_mem_autGroup, ?_, fun γ ↦ ?_⟩
  · simp [H.map_translation (hO.map C), Function.comp_def, coeff_zero_eq_eval_zero, zero,
      ← Pi.zero_def]
  -- At `γ ϖ` the value of `a f` is `a exp(γ Z)`, the cocycle times an element of `P`.
  have node : eval₂RingHom v.ring.subtype (γ • ϖ.1) ∘ R = γ.1.toRingHom ∘ Z :=
    funext (value · γ)
  rw [H.map_translation (hO.map C), node, moved]
  exact ((induces γ).mapsFiltration H.μ).mul (map_mem_parabolic _ flag).2

-- The conjugates of `ϖ` are the `γ ϖ`, where `γ` runs through the cosets of the stabiliser of `ϖ`
-- in inertia.
variable [Fintype (v.inertia ⧸ stabilizer v.inertia ϖ.1)]

variable (ϖ w) in
/-- The *orbit sum* of a cocharacter `ν`: the sum of its conjugates `w γ ν`, where `γ ϖ` runs
through the conjugates of `ϖ`. It is the valuation of the norm of `ν(ϖ)`. -/
abbrev orbitSum (ν : Fin H.rank → ℤ) : Fin H.rank → ℤ :=
  ∑ q : v.inertia ⧸ stabilizer v.inertia ϖ.1, w q.out ν

/-- Inertia fixes the orbit sums, as it permutes their terms. -/
theorem map_orbitSum (γ ν) : (w γ).1 (orbitSum ϖ w ν) = orbitSum ϖ w ν := by
  simpa [map_out_smul lt root induces] using
    Equiv.sum_comp (toPerm γ) fun q : _ ⧸ stabilizer v.inertia ϖ.1 ↦ (w q.out).1 ν

/-- **The norm is defined over `K`.** The norm `N = ∏ (w γ μ)(γ ϖ)` is `θ⁻¹ t θ` for a matrix `t`
over `K`, as inertia permutes the factors of `θ N θ⁻¹`. -/
theorem exists_inFrame_eq_norm {N} (norm : H.normElement
      (fun q : v.inertia ⧸ stabilizer v.inertia ϖ.1 ↦ w q.out H.μ) (·.out • ϖ) = N) :
    ∃ t, v.inFrame θ t = N := by
  have fixed (γ : v.inertia) : (θ * N * θ⁻¹).map γ.1.toRingHom = θ * N * θ⁻¹ := by
    refine (GeneralLinearGroup.map_conj_eq_iff (norm ▸ val_normElement)).2 fun i j ne ↦ ?_
    have moves (q : v.inertia ⧸ stabilizer v.inertia ϖ.1) :
        γ.1 (q.out • ϖ.1) = (γ • q).out • ϖ.1 := smul_out_smul Subtype.prop γ q
    rw [← Equiv.prod_comp (toPerm γ) fun q ↦ _ ^ H.degree _ i]
    simp [moves, map_out_smul lt root induces, (induces γ).degree_eq_of_apply_ne_zero ne]
  obtain ⟨t, eq⟩ := exists_toComplexGL_eq fixed
  exact ⟨t, by simp [eq, mul_assoc]⟩

/-- **In a suitable basis of a lattice, the Galois norm acts nearly as `μ(p)`**: a bound below
`p ^ 2` for the entries of `z g` passes to `z t h μ(p)⁻¹`.
Let `p` be large, `β` the sum of the conjugates `w γ μ`, and `t` the norm of
`θ μ(ϖ) θ⁻¹`. Let `g` be a matrix over `K` such that `θ⁻¹ g ∈ G(ℂ)` centralises `β`. Let `p` bound
the entries of `θ⁻¹ g` and of its inverse, and let the matrix `z` over `K` satisfy `‖z θ‖ ≤ p`
and `‖z g‖ < p ^ 2`. Then the lattice of `g` has a basis `h` for which also
`‖z t h μ(p)⁻¹‖ < p ^ 2`. The flag of `h` is close to that of `θ`: for some `m` that preserves
the standard flag and centralises `β`, the matrix `m θ⁻¹ h` is integral and preserves this flag
modulo a `(p - 2)`-th root of `p`. -/
theorem exists_matrixNorm_mul_norm_lt {t β g z} (norm : H.normElement
      (fun q : v.inertia ⧸ stabilizer v.inertia ϖ.1 ↦ w q.out H.μ) (·.out • ϖ) = v.inFrame θ t)
    (sum : orbitSum ϖ w H.μ = β)
    (hg : θ⁻¹ * v.toComplexGL g ∈ H.identityComponent ℂ ⊓ H.levi ℂ β)
    (near : v.abs.IsBoundedWithInverse p (θ⁻¹ * v.toComplexGL g))
    (z_le : v.abs.matrixNorm (v.toComplexGL z * θ).1 ≤ p)
    (step : v.abs.matrixNorm (v.toComplexGL (z * g)).1 < p ^ 2) :
    ∃ h, g⁻¹ * h ∈ H.integralGroup v.wittIntegers ∧
      v.abs.matrixNorm (v.toComplexGL (z * t * h * (H.cocharacterAtPrime p H.μ)⁻¹)).1 < p ^ 2 ∧
      ∃ m ∈ H.parabolic ℂ H.μ ⊓ H.levi ℂ β, v.abs.IsBoundedWithInverse p m ∧
        m * (θ⁻¹ * v.toComplexGL h) ∈ H.parahoric v.dividedPowerIdeal := by
  -- By the Iwasawa decomposition `θ` has the flag of some `g a` with `a` integral. Let `k` lift the
  -- reduction of `a` to `W`, and put `h = g k`.
  set u := θ⁻¹ * v.toComplexGL g with u_eq
  obtain ⟨a, ha, iwasawa : a.rationalize⁻¹ * u⁻¹ ∈ H.parabolic ℂ H.μ⟩ :=
    (isLargeCharacteristic_of_lt v.ring lt).exists_inv_mul_mem_parabolic H.μ (inv_mem hg)
  obtain ⟨k₀, hk₀, lifts : (k₀.map v.ofWitt).map (residue _) = a.map (residue _)⟩ :=
    (isLargeCharacteristic_of_lt v.Witt lt).exists_map_eq v.residue_comp_ofWitt_surjective
      (map_mem_inf _ ha)
  set k := k₀.map v.ofWitt
  have hk : k ∈ H.identityComponent _ := map_mem_identityComponent _ hk₀.1
  obtain ⟨integral, centralises⟩ : k.rationalize ∈ H.integralLevi v β :=
    (integralLevi_eq_mapRat lt).ge ⟨k, map_mem_inf _ hk₀, rfl⟩
  let h := g * k₀.rationalize
  have h_eq : θ⁻¹ * v.toComplexGL h = u * k.rationalize := by
    simp [h, k, u_eq, mul_assoc]
  have congruent : a⁻¹ * k ∈ H.parabolic _ H.μ (maximalIdeal _) :=
    (map_mem_parabolic_iff ker_residue (mul_mem (inv_mem ha).1 hk).1).1 (by simp [lifts])
  -- A polynomial family `h f` passes through `h` and the conjugates of the flag of `θ`.
  let m := a.rationalize⁻¹ * u⁻¹
  have reduction : m * (θ⁻¹ * v.toComplexGL h) ∈ H.parahoric (maximalIdeal v.ring) :=
    ⟨a⁻¹ * k, congruent, by simp [m, h_eq, mul_assoc]⟩
  obtain ⟨close, f, hf, zero, passes⟩ :=
    exists_polynomial_mapsFiltration lt root induces iwasawa reduction
  have central : m ∈ H.levi ℂ β :=
    mul_mem (inv_mem (map_mem_gradedAut _ ha.2)) (inv_mem hg).2
  refine ⟨h, ?basis, ?bound, m, ⟨iwasawa, central⟩, ?near, close⟩
  case near =>
    simpa [m] using! (near.mul_of_mem (v.ring.map_subtype_mem_generalLinear a)).inv
  case basis =>
    simpa [h, ← toComplexGL_mem_integralGroup_iff, -Subgroup.mem_inf] using!
      integral
  -- The conjugates `c q` of `ϖ` are distinct and as small as `ϖ`.
  let c (q : v.inertia ⧸ stabilizer v.inertia ϖ.1) := q.out • ϖ
  have size (q) : v.abs (c q) = v.abs ϖ := v.abs_inertia_smul ..
  have small (q) : v.abs (c q) < 1 := (size q).trans_lt (v.abs_mem_Ioo_of_pow_eq_prime root).2
  have distinct : Function.Injective fun q ↦ (c q).1 := fun q q' eq ↦
    injective_ofQuotientStabilizer v.inertia ϖ.1 (by rwa [← q.out_eq', ← q'.out_eq'])
  let s := H.cocharacter H.μ (∏ q, c q)
  -- Apply the maximum principle to `M = z θ` and `θ⁻¹ h = u k`. Like `u`, this matrix centralises
  -- `β` and satisfies the bounds.
  set M := v.toComplexGL z * θ with M_eq
  have levi : θ⁻¹ * v.toComplexGL h ∈ H.levi ℂ β := h_eq ▸ mul_mem hg.2 centralises
  have le : v.abs.matrixNorm M.1 * v.abs.matrixNorm (θ⁻¹ * v.toComplexGL h).1 ≤ p ^ 2 := by
    grw [z_le, h_eq, (near.mul_of_mem integral.2).le, sq]
    exact v.abs.matrixNorm_nonneg
  have product : v.abs.matrixNorm (M * (θ⁻¹ * v.toComplexGL h)).1 < p ^ 2 := by
    simpa [M_eq, h, k, mul_assoc] using (v.matrixNorm_mul_le_of_mem integral.2 _).trans_lt step
  have bound :
      v.abs.matrixNorm (M * v.inFrame θ t * (θ⁻¹ * v.toComplexGL h) * s⁻¹).1 < p ^ 2 :=
    norm ▸ matrixNorm_mul_normElement_lt H.mem_minuscule
      (fun _ ↦ apply_mem_minuscule _ H.mem_minuscule) sum distinct small levi hf zero
      (passes ·.out) le product
  -- The factor `s` differs from `μ(p)` by the value of `μ` at a unit.
  have same : s * (H.cocharacterAtPrime p H.μ)⁻¹ ∈ v.ring.generalLinear (Fin n) := by
    rw [← map_inv, ← map_mul]
    apply cocharacter_mem_generalLinear
    simp [size, ← root, ← v.index_stabilizer_of_pow_eq_prime root, Subgroup.index_eq_card]
  simpa [M_eq, mul_assoc] using (v.matrixNorm_mul_le_of_mem same _).trans_lt bound

end ChevalleyLattice
