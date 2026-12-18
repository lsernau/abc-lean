import Lib.Field.Automorphism.GenericPoint
import Lib.Group.IndexBound
import Lib.Height.Ratio
import Lib.Theta.NullCone.ModularFamily
import Lib.Theta.NullCone.Uniformization

/-!
# Every automorphism of `ℂ` has markings

This file shows that every `σ ∈ Aut ℂ` takes the principally polarised torus of a point `τ` of
Siegel space, of degree `g = |ι|`, to another such torus. Precisely, there are `τ'` and a marking of
`σ` from `τ` to `τ'` (`exists_isMarking_reduce_eq`): a matrix `u ∈ GSp(ℤ̂)` along which `σ` carries
theta values of `τ` at rational `x` to theta values of `τ'` at `u x`. The theta constants of level
`M` have Fourier coefficients in `ℤ[exp(πi / M²)]`, so their conjugates, relabelled, satisfy the
same equations. For `4 ∣ M` they also lie off the boundary, so up to a factor they are those of
some `τ'`. The constants of one large level,
that is `largeThetaLevel g ∣ M`, determine the torus, so the same `τ'` serves at all levels, and a
limit gives `u`.

The automorphisms with a marking from `τ` to `τ` congruent to `1` modulo `N` form the group
`levelStabilizer`. If the group of some level has index at most `d`, that of level `N` has
index at most `N^(4 g²) d` (`index_levelStabilizer_mem_Icc_pow_mul`). All this is used for
fields of moduli (`Lib.Theta.Marking.FieldOfModuli`) and Galois actions on abelian varieties.

Reference: Shimura, On certain reciprocity-laws for theta functions and modular forms, 1978, Prop.
3.9, Thm 3.10; cf. Mumford, On the equations defining abelian varieties II, 1967, and Tata Lectures
on Theta III, 1991.
-/

open Matrix ProfiniteInt

noncomputable section

namespace SiegelSpace

variable {ι : Type} [Fintype ι] [DecidableEq ι] {σ : ℂ ≃+* ℂ} {τ τ' : SiegelSpace ι}
  {u : Matrix (ι ⊕ ι) (ι ⊕ ι) ProfiniteInt} {M N : ℕ} [NeZero M] [NeZero N]

/-- The matrix `diag(1, χ(σ))`, for the cyclotomic character `χ`. -/
local notation "D(" σ ")" =>
  (fromBlocks 1 0 0 (cyclotomic σ • 1) : Matrix (ι ⊕ ι) (ι ⊕ ι) ProfiniteInt)

/-- If `k` is the inverse of `χ(σ)` modulo `N`, the twist `(a, b) ↦ (a, k b)` undoes
`diag(1, χ(σ))` modulo `N`. -/
theorem intCast_comp_eq_twistChar {k : ℕ} (inverse : (k : ZMod N) = reduce N (cyclotomic σ⁻¹))
    {l l' : ι ⊕ ι → ℤ} (congr : MulVecModEq N D(σ) l l') :
    (↑) ∘ l = ((↑) ∘ twistChar k l' : _ → ZMod N) := by
  have entries (i) : (l' (.inl i) : ZMod N) = l (.inl i) ∧
      (l' (.inr i) : ZMod N) = reduce N (cyclotomic σ) * l (.inr i) := by
    simpa [fromBlocks_map, fromBlocks_mulVec, smul_one_eq_diagonal] using
      And.intro (congrFun congr (.inl i)).symm (congrFun congr (.inr i)).symm
  have cancel : k * reduce N (cyclotomic σ) = 1 := by simp [inverse, ← map_mul]
  ext (i | i) <;> simp [twistChar, entries, ← mul_assoc, cancel]

open MvPolynomial in
variable (τ) in
/-- Let `4 ∣ M`, and let `σ⁻¹` raise the `2 M²`-th roots of unity to the odd power `k`. Then the
conjugates of the theta constants of `τ` with characteristics `(a, k b) / M` are, up to one factor
`κ ≠ 0`, the theta constants of some `τ'` with characteristics `(a, b) / M`. -/
theorem exists_map_theta_twistChar_eq_mul_theta (dvd : 4 ∣ M) {k : ℕ} (k_odd : Odd k)
    (root : σ.symm (thetaRootOfUnity M) = thetaRootOfUnity M ^ k) :
    ∃ τ' : SiegelSpace ι, ∃ κ ≠ 0, ∀ l : ι ⊕ ι → ℤ,
      σ (τ.theta (twistChar k l · / M) 0) = κ * τ'.theta (l · / M) 0 := by
  -- The conjugates `p` satisfy all relations between theta constants. Here `p` is a function of the
  -- numerator of the characteristic, and `v c` is the numerator of `c`.
  let p (l : ι ⊕ ι → ℤ) := σ (τ.theta (twistChar k l · / M) 0)
  let v (c : ThetaChar ι M) (s) : ℤ := (c s).val
  have level (c) : (v c · / M : _ → ℝ) = c.toReal := rfl
  have relations (P) (zero : P ∈ vanishingIdeal ℂ (thetaNullCone ι M)) : eval (p ∘ v) P = 0 :=
    eval_map_theta_twistChar_eq_zero root v (fun τ => zero _ ⟨τ, trivial, .rfl⟩) τ
  -- At the characteristics of level `M` they lie off the boundary, so up to a factor they are the
  -- theta nulls of a point `τ'`.
  have off : IsOffZeroLocus (cuspSupports ι M) (p ∘ v) := by
    -- The twist multiplies the entries of a characteristic by odd numbers `m i`.
    let m : ι ⊕ ι → ℕ := Sum.elim 1 fun _ => k
    have odd : ∀ i, Odd (m i) := by simp [m, k_odd]
    have twist (c) : (twistChar k (v c) · / M : _ → ℝ) = fun i => m i * c.toReal i := by
      ext (i | i) <;> simp [twistChar, m, ← level, mul_div_assoc]
    have parity (s) : ∃ c : ThetaChar ι 4, c.parity = s ∧ p (v (c.raiseLevel M)) ≠ 0 := by
      simpa only [p, map_ne_zero, twist, ThetaChar.toReal_raiseLevel dvd] using
        τ.exists_parity_eq_theta_mul_ne_zero odd s
    exact exists_mem_cuspSupports_iff.2 (by simpa using parity)
  obtain ⟨τ', -, κ, κ_ne, map_eq : p ∘ v = κ • τ'.thetaNull M⟩ :=
    (isModularImmersion_thetaNull dvd).mem_coneOver
      ((isBoundary_thetaNull dvd).isSemiproperAt _ off) relations
  -- The same holds at every point `l / M`: it is tied to the characteristic `c = l mod M` by a
  -- linear relation `θ (l / M) = ζ ^ n θ c`, which `p` satisfies too.
  refine ⟨τ', κ, κ_ne, fun l => ?_⟩
  let c : ThetaChar ι M := (↑) ∘ l
  obtain ⟨n, reduction⟩ : ∃ n : ℕ, ∀ τ : SiegelSpace ι,
      τ.theta (l · / M) 0 = thetaRootOfUnity M ^ n * τ.theta c.toReal 0 :=
    (exists_unitaryTheta_eq_pow_mul l).imp fun _ eq τ => by simpa using! eq τ 0
  have conjugate : eval (p ∘ ![l, v c]) (X 0 - C (thetaRootOfUnity M ^ n) * X 1) = 0 :=
    eval_map_theta_twistChar_eq_zero root _ (by simp [reduction, level]) τ
  calc p l = thetaRootOfUnity M ^ n * p (v c) := by simpa [sub_eq_zero] using conjugate
    _ = thetaRootOfUnity M ^ n * (κ * τ'.theta c.toReal 0) := congr(_ * $map_eq c)
    _ = κ * τ'.theta (l · / M) 0 := by rw [reduction, mul_left_comm]

variable (σ τ) in
/-- **Conjugates of theta constants are theta constants.** Let `σ` be an automorphism of `ℂ`, let
`τ` be a period matrix, and let `4 ∣ M`. Then there are a period matrix `τ'` and `κ ≠ 0` such that,
for all divisors `d` of `M` and all integer vectors `l = (a, b)` and `l' ≡ (a, χ b)` modulo `2 d²`,
`σ` takes the theta constant of `τ` with characteristic `l / d` to `κ` times that of `τ'` with
characteristic `l' / d`. Here `χ` is the cyclotomic character of `σ`. -/
theorem exists_map_theta_eq_mul_theta (dvd : 4 ∣ M) :
    ∃ τ' : SiegelSpace ι, ∃ κ ≠ 0, ∀ (d : ℕ) [NeZero d], d ∣ M → ∀ ⦃l l' : ι ⊕ ι → ℤ⦄,
      MulVecModEq (2 * d ^ 2) D(σ) l l' →
        σ (τ.theta (l · / d) 0) = κ * τ'.theta (l' · / d) 0 := by
  -- Let `k` represent `χ⁻¹` modulo `2 M²`.
  let k := (reduce (2 * M ^ 2) (cyclotomic σ⁻¹)).val
  have coprime : k.Coprime (2 * M ^ 2) :=
    ZMod.val_coe_unit_coprime ((isUnit_cyclotomic σ⁻¹).map (reduce _)).unit
  have root : σ.symm (thetaRootOfUnity M) = thetaRootOfUnity M ^ k :=
    map_eq_pow_cyclotomic σ⁻¹ isPrimitiveRoot_thetaRootOfUnity.pow_eq_one
  obtain ⟨τ', κ, κ_ne, value⟩ := exists_map_theta_twistChar_eq_mul_theta τ dvd
    coprime.coprime_mul_right_right.odd_of_right root
  -- For `M = d m` write `l' / d = m l' / M`. Modulo `2 d²` the twist by `k` undoes the matrix.
  refine ⟨τ', κ, κ_ne, fun d _ ⟨m, M_eq⟩ l l' congr => ?_⟩
  have m_ne : m ≠ 0 := right_ne_zero_of_mul (M_eq.symm.trans_ne (NeZero.ne M))
  have scale (x : ι ⊕ ι → ℤ) : (x · / d : _ → ℝ) = ((m • x) · / M : _ → ℝ) :=
    funext (by simp [M_eq, field])
  have modulus_dvd : 2 * d ^ 2 ∣ 2 * M ^ 2 := ⟨m ^ 2, by rw [M_eq]; ring⟩
  have inverse : (k : ZMod (2 * d ^ 2)) = reduce _ (cyclotomic σ⁻¹) := by
    rw [← castHom_reduce modulus_dvd, ZMod.castHom_apply, ZMod.natCast_val]
  calc σ (τ.theta (l · / d) 0) = σ (τ.theta (twistChar k l' · / d) 0) := by
        rw [τ.theta_intCast_div_congr (intCast_comp_eq_twistChar inverse congr)]
    _ = σ (τ.theta (twistChar k (m • l') · / M) 0) :=
        congrArg (σ <| τ.theta · 0) (funext (by simp [twistChar, M_eq, field]))
    _ = κ * τ'.theta (l' · / d) 0 := by rw [value, scale]

/-- An element of the stabiliser of the theta nulls of level `M`, as a matrix over `ℤ̂`, is
congruent to `1` modulo `2 M`. -/
theorem _root_.Siegel.map_reduce_thetaNullStabilizer {γ} (mem : γ ∈ thetaNullStabilizer ι M) :
    (γ.1.map (↑)).map (reduce (2 * M)) = 1 := by
  simpa [Function.comp_def] using! mem.1

/-- **Existence of markings.** For all `σ`, `τ` and `N ≥ 1`, the automorphism `σ` has a marking `u`
from `τ` to some `τ'`, a matrix over `ℤ̂` that gives its action on torsion points, such that `u` is
congruent to `D = diag(1, χ(σ))` modulo `N`. Here `χ` is the cyclotomic character. -/
theorem exists_isMarking_reduce_eq (σ : ℂ ≃+* ℂ) (τ : SiegelSpace ι) (N : ℕ) [NeZero N] :
    ∃ τ' u, IsMarking σ τ τ' u ∧ u.map (reduce N) = D(σ).map (reduce N) := by
  -- Fix a large level `M`. For `d ∣ M n`, the map `σ` takes the constant of `τ` at `l / d` to `κ n`
  -- times that of a point `W n` at `D l / d`.
  let M := largeThetaLevel (Fintype.card ι) * N
  have large : largeThetaLevel (Fintype.card ι) ∣ M := dvd_mul_right ..
  choose W κ κ_ne map_theta using fun n : ℕ+ =>
    exists_map_theta_eq_mul_theta σ τ ((four_dvd_of_largeThetaLevel_dvd large).mul_right n)
  -- All these points have proportional nulls of level `M`, so they differ by some `γ n ≡ 1`
  -- modulo `2 M`.
  have nulls (n) : (W n).thetaNull M = (κ 1 / κ n) • (W 1).thetaNull M := funext fun c => by
    have unit : IsUnit D(σ) := by simp [isUnit_iff_isUnit_det, (isUnit_cyclotomic σ).pow]
    obtain ⟨l, image⟩ := exists_mulVecModEq_of_isUnit unit (2 * M ^ 2) fun s => (c s).val
    have value (n) : σ (τ.theta (l · / M) 0) = κ n * (W n).thetaNull M c :=
      map_theta n M (dvd_mul_right ..) image
    simp [div_mul_eq_mul_div, ← value 1, value n, κ_ne]
  have related (n) : ∃ γ ∈ thetaNullStabilizer ι M, γ • W n = W 1 ∧
      ∀ x, (W n).theta x 0 = κ 1 / κ n * (W 1).theta (γ.1.map (↑) *ᵥ x) 0 :=
    exists_mem_thetaNullStabilizer_theta_eq_mul large (nulls n)
  choose γ mem _ law using related
  -- The marking is a cluster point `u` of the similitudes `γ n D`.
  let V (n) := (γ n).1.map (↑) * D(σ)
  obtain ⟨u, cluster⟩ := exists_clusterPt_map_reduce V
  have similitude : uᵀ * J ι _ * u = cyclotomic σ • J ι _ := ext_map_reduce fun d _ => by
    obtain ⟨n, -, near⟩ := cluster d
    have twist : D(σ)ᵀ * J ι _ * D(σ) = cyclotomic σ • J ι _ := by
      simp [J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_smul]
    have form : (V n)ᵀ * J ι _ * V n = cyclotomic σ • J ι _ := by
      simp [V, ↓pullback_mul, (τ.isMarking_one_smul (γ n)).similitude, twist]
    simp only [← form, Matrix.map_mul, transpose_map, near]
  have conj : IsConjugateFunction σ u (τ.theta · 0) (κ 1 * (W 1).theta · 0) := by
    -- Modulo `2 d²` we have `u ≡ γ n D` for a multiple `n` of `d`. Let `m ≡ D l`, so `γ n m ≡ l'`.
    intro d _ l l' congr
    obtain ⟨n, dvd, near⟩ := cluster (2 * d ^ 2)
    obtain ⟨m, image⟩ := exists_mulVecModEq (2 * d ^ 2) D(σ) l
    have product : MulVecModEq (2 * d ^ 2) (V n) l l' := by rwa [MulVecModEq, near]
    have same : (↑) ∘ ((γ n).1 *ᵥ m) = ((↑) ∘ l' : _ → ZMod (2 * d ^ 2)) :=
      (mulVecModEq_map_intCast ..).symm.trans (image.mul_iff.1 product)
    calc σ (τ.theta (l · / d) 0) = κ n * (W n).theta (m · / d) 0 :=
          map_theta n d (.mul_left (.trans ⟨2 * d, by ring⟩ dvd) M) image
      _ = κ 1 * (W 1).theta (((γ n).1 *ᵥ m) · / d) 0 := by
          rw [law, map_intCast_mulVec_div]
          field [κ_ne n]
      _ = κ 1 * (W 1).theta (l' · / d) 0 := by rw [(W 1).theta_intCast_div_congr same]
  -- So `θ(2 x)` has a conjugate, and `u` is a marking.
  have doubled : IsConjugateFunction σ u (τ.thetaBasis 2 · 0) (κ 1 • ((W 1).thetaBasis 2 · 0)) := by
    simpa only [thetaBasis_zero] using! conj.comp_nsmul 2
  obtain ⟨n, -, near⟩ := cluster N
  refine ⟨W 1, u, isMarking_of_isConjugateFunction similitude
    (Submodule.smul_mem _ _ (thetaBasis_mem_thetaFunctions even_two 0)) doubled, ?_⟩
  have trivial : ((γ n).1.map (↑)).map (reduce N) = 1 := map_reduce_eq_one_of_dvd
    ((dvd_mul_left N _).mul_left 2) (Siegel.map_reduce_thetaNullStabilizer (mem n))
  rw [← near, Matrix.map_mul, trivial, one_mul]

/-- An automorphism with cyclotomic character `1` modulo `N`, that is, one that fixes the `N`-th
roots of unity, has a marking congruent to `1` modulo `N` from any given `τ` to some `τ'`. -/
theorem exists_isMarking_reduce_eq_one (fixes : reduce N (cyclotomic σ) = 1) (τ : SiegelSpace ι) :
    ∃ τ' u, IsMarking σ τ τ' u ∧ u.map (reduce N) = 1 := by
  simpa [fromBlocks_map, map_smul', fixes] using exists_isMarking_reduce_eq σ τ N

/-- Let `M` be a multiple of `largeThetaLevel g`. If `σ` fixes the `2 M²`-th roots of unity and
carries the theta nulls of level `M` of `τ` to a nonzero multiple of those of `τ'`, then it has a
marking from `τ` to `τ'` that is `1` modulo `2 M`. -/
theorem exists_isMarking_of_map_thetaNull (large : largeThetaLevel (Fintype.card ι) ∣ M)
    (fixed : σ (thetaRootOfUnity M) = thetaRootOfUnity M)
    (nulls : Proportional (τ'.thetaNull M) (σ ∘ τ.thetaNull M)) :
    ∃ u, IsMarking σ τ τ' u ∧ u.map (reduce (2 * M)) = 1 := by
  -- Some `W` has a marking from `τ`. Its theta nulls are proportional to those of `τ'`, so
  -- `τ' = γ • W` with `γ ≡ 1`.
  obtain ⟨W, u, hu, level⟩ := exists_isMarking_reduce_eq_one
    ((reduce_cyclotomic_eq_one_iff isPrimitiveRoot_thetaRootOfUnity).2 fixed) τ
  obtain ⟨γ, mem, rfl⟩ :=
    (proportional_thetaNull_iff large).1 ((hu.proportional_thetaNull level).trans nulls.symm)
  refine ⟨γ.1.map (↑) * u, by simpa using hu.trans (W.isMarking_one_smul γ), ?_⟩
  rw [Matrix.map_mul, Siegel.map_reduce_thetaNullStabilizer mem, one_mul]
  exact map_reduce_eq_one_of_dvd ⟨M, by ring⟩ level

/-- Every automorphism of `ℂ` has a marking from any given `τ` to some `τ'`. -/
theorem exists_isMarking (σ : ℂ ≃+* ℂ) (τ : SiegelSpace ι) : ∃ τ' u, IsMarking σ τ τ' u :=
  let ⟨τ', u, hu, _⟩ := exists_isMarking_reduce_eq σ τ 1
  ⟨τ', u, hu⟩

/-! ### Stabilizers of level structures -/

variable (τ N) in
/-- The stabilizer of the level structure: the group of automorphisms of `ℂ` that have a marking
from `τ` to `τ` congruent to `1` modulo `N`. They fix the polarised torus with its structure of
level `N`, so the fixed field is the field of moduli of level `N`. -/
def levelStabilizer : Subgroup (ℂ ≃+* ℂ) where
  carrier := {σ | ∃ u, IsMarking σ τ τ u ∧ u.map (reduce N) = 1}
  one_mem' := ⟨1, τ.isMarking_one, by simp⟩
  mul_mem' := fun ⟨u, hu, congr⟩ ⟨v, hv, congr'⟩ => ⟨u * v, hv.trans hu, by simp [congr, congr']⟩
  inv_mem' := fun ⟨u, hu, congr⟩ =>
    ⟨u⁻¹, hu.symm, by simpa using map_reduce_inv_mul (v := 1) hu.isUnit (by simp [congr])⟩

/-- Let `σ` and `σ'` have markings from `τ` to `τ'` that are congruent modulo `N`. Then `σ'⁻¹ σ`
fixes `τ` with its structure of level `N`. -/
theorem IsMarking.inv_mul_mem_levelStabilizer {σ' u'} (hu : IsMarking σ τ τ' u)
    (hu' : IsMarking σ' τ τ' u') (congr : u.map (reduce N) = u'.map (reduce N)) :
    σ'⁻¹ * σ ∈ τ.levelStabilizer N :=
  ⟨_, hu.trans hu'.symm, map_reduce_inv_mul hu'.isUnit congr⟩

/-- If `M ∣ N`, the stabilizer of level `N` is contained in that of level `M`. -/
theorem levelStabilizer_anti (dvd : M ∣ N) : τ.levelStabilizer N ≤ τ.levelStabilizer M :=
  fun _ ⟨u, hu, congr⟩ => ⟨u, hu, map_reduce_eq_one_of_dvd dvd congr⟩

/-- **Level structures pass to factors.** Let `π` make `τ` a factor of `W` of level `δ`, so that
`π π† = δ`, where `†` is the adjoint for the polarisations. If `3 ≤ m`, an automorphism that fixes
`W` with its structure of level `δ m` fixes `τ` with its structure of level `m`. The hypothesis
`3 ≤ m` makes the marking of `W` commute with all endomorphisms. -/
theorem IsPolarizedQuotient.levelStabilizer_le {κ : Type} [Fintype κ] [DecidableEq κ]
    {W : SiegelSpace κ}
    {δ m : ℕ} [NeZero δ] [NeZero m] {π} (hπ : W.IsPolarizedQuotient τ π δ) (hm : 3 ≤ m) :
    W.levelStabilizer (δ * m) ≤ τ.levelStabilizer m := by
  -- Write the marking on `W` as `v = 1 + δ m y`, and put `u = 1 + m π y π† = δ⁻¹ π v π†`.
  rintro g ⟨v, hv, congr⟩
  let e := Int.castRingHom ProfiniteInt
  obtain ⟨y, v_eq : v = 1 + (δ * m) • y⟩ := (map_reduce_eq_one_iff (δ * m)).1 congr
  let u := 1 + m • (π.map e * (y * π†.map e))
  have cast_eq : π.map e * π†.map e = δ • 1 := by simpa using congr(e.mapMatrix $hπ.mul_adjoint)
  have scaled : π.map e * (v * π†.map e) = δ • u := by
    simp [u, v_eq, cast_eq, Matrix.mul_add, Matrix.add_mul, mul_smul, -nsmul_eq_mul, -nsmul_one]
  -- The marking `v` commutes with the endomorphism `π† π`. Multiply by `π†` and cancel `δ`.
  have commute : Commute v ((π† * π).map e) := hv.commute_of_reduce_eq_one
    (hm.trans (Nat.le_mul_of_pos_left m (NeZero.pos δ))) congr hπ.isProjection.hom
  have comm : v * π†.map e = π†.map e * u := smul_right_injective _ (NeZero.ne (δ : ℤ)) <| by
    simpa [Matrix.mul_assoc, cast_eq, scaled, -nsmul_eq_mul, -nsmul_one] using
      congr($commute.eq * π†.map e)
  -- Pull back along `π†`. The form becomes `δ E`.
  have form : π†ᵀ * -J κ ℤ * π† = δ • -J ι ℤ := by
    rw [transpose_mul_neg_J_mul, symplecticAdjoint_symplecticAdjoint, hπ.mul_adjoint,
      mul_smul_comm, mul_one]
  have pulled := hv.comap hπ.hom.symplecticAdjoint hπ.hom.symplecticAdjoint comm
  rw [form, IsTorusMarking.nsmul_iff] at pulled
  exact ⟨u, pulled, (map_reduce_eq_one_iff m).2 ⟨_, rfl⟩⟩

variable (τ) in
/-- The point `τ` has algebraic moduli: its polarised torus has finitely many conjugates, that is,
the stabilizer of level one has finite index in `Aut ℂ`. The ratios of its theta nulls are then
algebraic numbers. -/
def HasAlgebraicModuli : Prop := (τ.levelStabilizer 1).FiniteIndex

variable (N) in
/-- **The index of a level stabilizer.** If the stabilizer of some level `M` has finite index at
most `d` in `Aut ℂ`, then the stabilizer of level `N` has finite index at most `N^(4 g²) d`. -/
theorem index_levelStabilizer_mem_Icc_pow_mul {d : ℕ}
    (index : (τ.levelStabilizer M).index ∈ Set.Icc 1 d) :
    (τ.levelStabilizer N).index ∈ Set.Icc 1 (N ^ Fintype.card (ι ⊕ ι) ^ 2 * d) := by
  -- If two elements of the stabilizer `H` of level `M` have markings that agree modulo `N`, their
  -- quotient has a marking congruent to `1`. So count the matrices modulo `N`.
  let H := τ.levelStabilizer M
  choose u hu _ using fun σ : H => σ.2
  let residue (σ : H) := (u σ).map (reduce N)
  have fibre (a b : H) (same : residue a = residue b) : b.1⁻¹ * a ∈ τ.levelStabilizer N :=
    (hu a).inv_mul_mem_levelStabilizer (hu b) same
  have count : Nat.card (Matrix (ι ⊕ ι) (ι ⊕ ι) (ZMod N)) = N ^ Fintype.card (ι ⊕ ι) ^ 2 := by
    simp [Matrix, ← pow_mul, sq]
  rw [← Subgroup.relIndex_top_right] at index ⊢
  exact Subgroup.relIndex_mem_Icc_trans
    (count ▸ Subgroup.index_mem_Icc_of_fibers residue fibre) index

/-- The bound `index_levelStabilizer_mem_Icc_pow_mul` on a scale `σ` (`GrowthScale`), one step of
which allows `x ↦ 2 ^ x` on dimensions. If `g ≤ σ.dim s`, the stabilizer of level `M` has finite
index at most `σ s`, and `N ≤ σ (s + r)`, then that of level `N` has finite index at most
`σ (s + r + 8)`. -/
theorem index_levelStabilizer_mem_Icc_size {σ : GrowthScale} {s r : ℕ} (hσ : σ.DimAbsorbs (2 ^ ·))
    (card_le : Fintype.card ι ≤ σ.dim s)
    (index : (τ.levelStabilizer M).index ∈ Set.Icc 1 (σ s)) (N_le : N ≤ σ (s + r)) :
    (τ.levelStabilizer N).index ∈ Set.Icc 1 (σ (s + r + 8)) :=
  Set.Icc_subset_Icc_right (by small) (index_levelStabilizer_mem_Icc_pow_mul N index)

/-- If a subgroup of finite index in `Aut ℂ` lies in the stabilizer of some level, then `τ` has
algebraic moduli. (Mathlib's index is `0` when it is infinite.) -/
theorem hasAlgebraicModuli_of_finiteIndex {H : Subgroup (ℂ ≃+* ℂ)} (le : H ≤ τ.levelStabilizer M)
    (pos : 0 < H.index) : τ.HasAlgebraicModuli :=
  have : H.FiniteIndex := ⟨pos.ne'⟩
  Subgroup.finiteIndex_of_le (le.trans (levelStabilizer_anti (one_dvd M)))

end SiegelSpace

end
