import Lib.Chevalley.Basic
import Lib.Lie.Root.ChevalleyGenerators

/-!
# Chevalley's theorem on integral bases

This file proves that a semisimple Lie algebra `𝔤` over an algebraically closed field `K` of
characteristic zero has a basis with integer structure constants. Semisimplicity is stated as
nondegeneracy of the Killing form (`IsKilling`). Throughout, `H` is a Cartan subalgebra, `α`, `β`,
`γ` are roots, and `h_α` is the coroot of `α`. The main result (`exists_chevalleyLattice`) is that
`𝔤` is the extension of scalars of a *Chevalley lattice*: a split semisimple Lie algebra over `ℤ`
with a basis of root vectors and fundamental coweights (the basis of `H` dual to the simple roots).

The root vectors `x_α` are chosen to form a *Chevalley system*: `[x_α, x_{-α}] = h_α`, and some Lie
algebra endomorphism of `𝔤` maps each `x_α` to `-x_{-α}`. If `α + β = γ`, the representation
theory of `𝔰𝔩₂` on three root strings shows that `[x_α, x_β]` is `± 1`, `± 2` or `± 3` times `x_γ`
(`IsChevalleySystem.exists_lie_eq_zsmul`). So the `ℤ`-span of the `x_α` and the fundamental
coweights is closed under the bracket. `Lib.Lie.Root.Frame` uses the theorem to give a Chevalley
basis to each semisimple subalgebra of a given Lie algebra.
-/

open Matrix Module LieModule LieSubalgebra

namespace LieAlgebra.IsKilling

variable {K 𝔤 : Type} [Field K] [CharZero K] [IsAlgClosed K] [LieRing 𝔤] [LieAlgebra K 𝔤]
  [FiniteDimensional K 𝔤] [IsKilling K 𝔤] {H : LieSubalgebra K 𝔤} [H.IsCartanSubalgebra]
  {α β γ : H.root} {x : H.root → 𝔤}

/-! ### Roots and coweights -/

/-- Root spaces are lines: a nonzero vector of a root space spans it. -/
theorem exists_eq_smul_of_mem_rootSpace {v w : 𝔤} (hv : v ∈ rootSpace H α.1) (ne : v ≠ 0)
    (hw : w ∈ rootSpace H α.1) : ∃ c : K, w = c • v := by
  simpa [eq_comm, Submodule.mem_span_singleton] using
    (toSubmodule_rootSpace_eq_span _ (H.isNonZero_coe_root α) v ne hv).le hw

/-- The value `α(h_β)` of a root on a coroot is an integer, the *Cartan integer* `pairingIn ℤ α β`
of the root system. -/
theorem apply_coroot_eq (α β : H.root) : α.1 (coroot β.1) = (rootSystem H).pairingIn ℤ α β :=
  ((rootSystem H).algebraMap_pairingIn ℤ α β).symm

/-- A Cartan integer has absolute value at most three. -/
theorem abs_pairingIn_le (α β : H.root) : |(rootSystem H).pairingIn ℤ α β| ≤ 3 := by
  have table := (rootSystem H).pairingIn_pairingIn_mem_set_of_isCrystal_of_isRed α β
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at table
  exact abs_le.2 (by omega)

variable (H) in
/-- The Cartan subalgebra has a basis of **fundamental coweights** `ω`, dual to a family `s` of
simple roots. The values `μ α a = α(ω a)` of a root `α`, which are its coefficients in the simple
roots, are integers of one sign, not all zero, and they determine `α`. -/
theorem exists_basis_fundamental_coweights :
    ∃ (l : ℕ) (ω : Module.Basis (Fin l) K H) (s : Fin l → H.root)
    (μ : H.root ↪ Fin l → ℤ), (∀ h a, ω.repr h a = (s a).1 h) ∧ (∀ α a, α.1 (ω a) = μ α a) ∧
      ∀ α, μ α ≠ 0 ∧ (0 ≤ μ α ∨ μ α ≤ 0) := by
  obtain ⟨base⟩ := (rootSystem H).nonempty_base
  let s := (Fintype.equivFin base.support).symm
  let simple : Module.Basis _ K (Dual K H) := base.toWeightBasis.reindex s.symm
  let ω := simple.dualBasis.map (evalEquiv K H).symm
  have repr_eq (h a) : ω.repr h a = simple a h := by simp [ω]
  -- The values are the coefficients `f` of the root in the simple roots.
  choose f _ sign sum using base.exists_root_eq_sum_int
  let μ (α a) := f α (s a)
  have expansion (α : H.root) : α.1 = ∑ a, μ α a • simple a := by
    simpa [simple] using (sum α).trans ((s.sum_comp _).trans (Finset.sum_coe_sort ..)).symm
  have value (α : H.root) (a) : α.1 (ω a) = μ α a := by
    simp [← Weight.coe_coe, expansion, ← repr_eq, Finsupp.single_apply]
  have injective (α β) (eq : μ α = μ β) : α = β :=
    (rootSystem H).root.injective (by simp [expansion, eq])
  have ne (α) : μ α ≠ 0 := fun zero ↦ by simpa [zero] using expansion α
  exact ⟨_, ω, (s ·), ⟨μ, injective⟩, by simp [repr_eq, simple], value,
    fun α ↦ ⟨ne α, (sign α).imp (fun pos _ ↦ pos.le _) fun neg _ ↦ neg.le _⟩⟩

/-! ### Chevalley systems -/

variable (H) in
/-- The **Chevalley involution**: some involution of the Lie algebra `𝔤` is `-1` on the Cartan
subalgebra `H`. -/
theorem exists_involution_eq_neg_on_cartan :
    ∃ θ : 𝔤 →ₗ⁅K⁆ 𝔤, (∀ v, θ (θ v) = v) ∧ ∀ h : H, θ h = -h := by
  -- Exchange the Chevalley generators `e i` and `f i` of `B`. The resulting generators `B'` satisfy
  -- the same relations, so they are the images of `B` under some `θ`.
  obtain ⟨base⟩ := (rootSystem H).nonempty_base
  obtain ⟨B, -⟩ := exists_basis_of_base base
  let B' := B.symm
  obtain ⟨θ, hθ⟩ : ∃ θ : 𝔤 →ₗ⁅K⁆ 𝔤,
      ∀ i, θ (B.h i) = -B.h i ∧ θ (B.e i) = B.f i ∧ θ (B.f i) = B.e i :=
    B.exists_lieHom_of_chevalley_relations B'.h B'.e B'.f (B'.sl2 · |>.lie_e_f) B'.lie_e_f_ne
      B'.lie_h_e B'.lie_h_f
  refine ⟨θ, fun v ↦ ?_, fun ⟨h, mem⟩ ↦ ?_⟩
  · have mem : v ∈ lieSpan K 𝔤 _ := B.span_ef.ge (mem_top v)
    induction mem using lieSpan_induction with
    | mem _ generator => obtain ⟨i, rfl⟩ | ⟨i, rfl⟩ := generator <;> simp [hθ]
    | _ => simp [*]
  · obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 (B.coe_cartan_eq_span.le mem)
    simp [hθ]

/-- A **Chevalley system**: a vector `x_α` in each root space such that `[x_α, x_{-α}]` is the
coroot `h_α` and some Lie algebra endomorphism of `𝔤` maps each `x_α` to `-x_{-α}`. These conditions
make the structure constants of the `x_α` integers. In `𝔰𝔩ₙ` the matrix units `Eᵢⱼ` with `i ≠ j`
form such a system, with the endomorphism `X ↦ -Xᵀ`. -/
structure IsChevalleySystem (x : H.root → 𝔤) : Prop where
  /-- `x α` lies in the root space of `α`. -/
  mem : ∀ α, x α ∈ rootSpace H α.1
  /-- The bracket of the vectors of opposite roots is the coroot. -/
  lie_neg : ∀ α, ⁅x α, x (-α)⁆ = coroot α.1
  /-- Some endomorphism of the Lie algebra maps each `x α` to `-x (-α)`. -/
  exists_lieHom : ∃ θ : 𝔤 →ₗ⁅K⁆ 𝔤, ∀ α, θ (x α) = -x (-α)

variable (H) in
/-- For every Cartan subalgebra `H`, the root vectors can be chosen to form a Chevalley system. -/
theorem exists_isChevalleySystem : ∃ x : H.root → 𝔤, IsChevalleySystem x := by
  -- The Chevalley involution `θ` exchanges the root spaces of `α` and `-α`.
  obtain ⟨θ, involutive, hθ⟩ := exists_involution_eq_neg_on_cartan H
  have map_mem {χ : H → K} {v} (hv : v ∈ rootSpace H χ) : θ v ∈ rootSpace H (-χ) :=
    weightSpace_le_genWeightSpace _ _ <| (mem_weightSpace ..).2 fun h ↦ by
      simpa [hθ, -lie_skew] using congr(-θ $(lie_eq_smul_of_mem_rootSpace hv h))
  -- Take an `𝔰𝔩₂`-triple `h_α`, `e`, `f`. If `θ e = a f`, scale `e` by a square root of `-1 / a`.
  have scaled (α : H.root) : ∃ v ∈ rootSpace H α.1, ⁅θ v, v⁆ = coroot α.1 := by
    have root := H.isNonZero_coe_root α
    obtain ⟨_, e, f, triple, he, hf⟩ := exists_isSl2Triple_of_weight_isNonZero root
    obtain rfl := triple.h_eq_coroot root he hf
    obtain ⟨a, eq : θ e = a • f⟩ :=
      exists_eq_smul_of_mem_rootSpace (α := -α) hf triple.f_ne_zero (map_mem he)
    have ne : a ≠ 0 := fun zero ↦ triple.e_ne_zero (by simpa [involutive, zero] using congr(θ $eq))
    obtain ⟨s, square : -a⁻¹ = s * s⟩ := IsAlgClosed.isSquare (-a⁻¹)
    refine ⟨s • e, SMulMemClass.smul_mem _ he, ?_⟩
    calc ⁅θ (s • e), s • e⁆ = (s * s * a) • ⁅f, e⁆ := by simp [eq, mul_smul]
      _ = _ := by simp [← square, ne, triple.lie_e_f]
  -- Take this vector `v` for a positive root `α`, and `-θ v` for `-α`.
  classical
  choose v mem lie_eq using scaled
  obtain ⟨base⟩ := (rootSystem H).nonempty_base
  have neg (α) : base.IsPos (-α) ↔ ¬base.IsPos α := by
    simpa [rootSystem_reflectionPerm_self_eq_neg] using RootPairing.Base.IsPos.neg_iff_not base α
  have opposite (α) : θ (v (-α)) ∈ rootSpace H α.1 := by simpa using map_mem (mem (-α))
  let x (α) := if base.IsPos α then v α else -θ (v (-α))
  refine ⟨x, fun α ↦ ?_, fun α ↦ ?_, θ, fun α ↦ ?_⟩ <;> by_cases pos : base.IsPos α <;>
    simp [x, pos, neg, mem, opposite, lie_eq, involutive]

namespace IsChevalleySystem

variable (hx : IsChevalleySystem x)
include hx

/-- The coroot of `α` and the vectors of `α` and `-α` form an `𝔰𝔩₂`-triple. -/
theorem isSl2Triple (α : H.root) : IsSl2Triple (coroot α.1 : 𝔤) (x α) (x (-α)) := by
  have weight (β) := lie_eq_smul_of_mem_rootSpace (hx.mem β) (coroot α.1)
  have root := H.isNonZero_coe_root α
  exact ⟨by simp, hx.lie_neg α, by simpa [root_apply_coroot root, two_smul] using weight α,
    by simpa [root_apply_coroot root, two_smul] using weight (-α)⟩

/-- The vectors of a Chevalley system are nonzero. -/
theorem ne_zero (α : H.root) : x α ≠ 0 := (hx.isSl2Triple α).e_ne_zero

/-- If `α + β = γ`, then `[x_α, x_β]` is a multiple of `x_γ`. -/
theorem exists_lie_eq_smul (sum : (α.1 + β.1 : Dual K H) = γ.1) :
    ∃ c : K, ⁅x α, x β⁆ = c • x γ :=
  exists_eq_smul_of_mem_rootSpace (hx.mem γ) (hx.ne_zero γ) <| congr(rootSpace H $sum).le <|
    lie_mem_genWeightSpace_of_mem_genWeightSpace (hx.mem α) (hx.mem β)

/-- `𝔮(α, β)` is the number of steps one can go up from `β` along `α`: the largest `q` such that
`β + q α` is a weight. -/
local notation "𝔮(" α ", " β ")" => chainTopCoeff (Subtype.val α : Weight K H 𝔤) (Subtype.val β)

/-- **Root strings.** Let `x` be a Chevalley system and `α + β = γ`. The `α`-string through `β` and
`γ` runs from `β - p α` to `γ + q α`, where `p = 𝔮(-α, β)` and `q = 𝔮(α, γ)`. Then `p + q ≤ 2`,
`γ(h_α) = p + 1 - q` and `[x_α, [x_{-α}, x_γ]] = (q + 1) (p + 1) x_γ`. -/
theorem lie_lie_eq_smul (sum : (α.1 + β.1 : Dual K H) = γ.1) :
    let p := 𝔮(-α, β)
    let q := 𝔮(α, γ)
    p + q ≤ 2 ∧ (rootSystem H).pairingIn ℤ γ α = p + 1 - q ∧
      ⁅x α, ⁅x (-α), x γ⁆⁆ = ((q + 1) * (p + 1) : K) • x γ := by
  -- Let `δ = γ + q α` be the last root of the string. Its vector is primitive for `𝔰𝔩₂`, of weight
  -- `p + 1 + q`. Lowering it `q` times gives a multiple of `x_γ`.
  intro p q
  have root := H.isNonZero_coe_root α
  let δ : H.root := ⟨chainTop α.1 γ.1, by simpa using chainTop_isNonZero _ _ root⟩
  have below : (chainBotCoeff α.1 γ.1 : ℤ) = p + 1 :=
    chainBotCoeff_of_eq_zsmul_add α.1 β.1 root γ.1 1 (by simpa using congr(⇑$sum.symm))
  have value : γ.1 (coroot α.1) = (p + 1 - q : ℤ) := by rw [apply_coroot_eq_cast, below]
  have weight : δ.1 (coroot α.1) = (p + 1 + q : ℕ) := by
    simp [δ, q, value, root_apply_coroot root, mul_two, add_comm (p + 1)]
  have primitive : (hx.isSl2Triple α).HasPrimitiveVectorWith (x δ) (δ.1 (coroot α.1)) :=
    { ne_zero := hx.ne_zero δ
      lie_h := lie_eq_smul_of_mem_rootSpace (hx.mem δ) (coroot α.1)
      lie_e := (genWeightSpace_add_chainTop α.1 γ.1 root).le
        (lie_mem_genWeightSpace_of_mem_genWeightSpace (hx.mem α) (hx.mem δ)) }
  obtain ⟨s, eq⟩ : ∃ s : K, x γ = s • (toEnd K 𝔤 𝔤 (x (-α)) ^ q) (x δ) :=
    exists_eq_smul_of_mem_rootSpace
      (by simpa [δ, q] using toEnd_pow_apply_mem (hx.mem (-α)) (hx.mem δ) q)
      (primitive.pow_toEnd_f_ne_zero_of_eq_nat weight (by omega)) (hx.mem γ)
  refine ⟨?_, mod_cast (apply_coroot_eq γ α).symm.trans value, ?_⟩
  · rw [apply_coroot_eq] at weight
    norm_cast at weight
    grind [le_of_abs_le (abs_pairingIn_le δ α)]
  · rw [eq, lie_smul, lie_smul, primitive.lie_f_pow_toEnd_f, primitive.lie_e_pow_succ_toEnd_f,
      weight]
    module

/-- Let `α + β = γ` for roots `α`, `β`, `γ`. Then one can go up as many steps from `γ` along `α` as
from `α` along `γ`: the largest `q` with `γ + q α` a root is the largest with `α + q γ` a root. -/
theorem chainTopCoeff_comm (sum : (α.1 + β.1 : Dual K H) = γ.1) : 𝔮(α, γ) = 𝔮(γ, α) := by
  -- Both numbers are at most two, and equal to two exactly if the Cartan integers are negative.
  obtain ⟨le, value, -⟩ := hx.lie_lie_eq_smul sum
  obtain ⟨le', value', -⟩ := hx.lie_lie_eq_smul (α := γ) (β := -β) (γ := α) (by simp [← sum])
  have sign : (rootSystem H).pairingIn ℤ γ α < 0 ↔ (rootSystem H).pairingIn ℤ α γ < 0 :=
    (rootSystem H).pairingIn_lt_zero_iff ℤ
  -- Both are positive exactly if `α + γ` is a weight.
  have weight (α γ : H.root) : 1 ≤ 𝔮(α, γ) ↔ rootSpace H (α.1 + γ.1) ≠ ⊥ := by
    simpa using (rootSpace_zsmul_add_ne_bot_iff α.1 γ.1 (H.isNonZero_coe_root α) 1).symm
  have positive : 1 ≤ 𝔮(α, γ) ↔ 1 ≤ 𝔮(γ, α) := by rw [weight, weight, add_comm]
  omega

/-- If `α + β = γ`, `[x_α, x_β] = c x_γ` and `[x_{-γ}, x_α] = e x_{-β}`, then
`e c = (𝔮(γ, α) + 1) (𝔮(-α, β) + 1)`. -/
theorem mul_eq_of_lie_eq_smul (sum : (α.1 + β.1 : Dual K H) = γ.1) {c e : K}
    (hc : ⁅x α, x β⁆ = c • x γ) (he : ⁅x (-γ), x α⁆ = e • x (-β)) :
    e * c = (𝔮(γ, α) + 1) * (𝔮(-α, β) + 1) := by
  -- The endomorphism `θ` passes to the opposite roots.
  obtain ⟨θ, hθ⟩ := hx.exists_lieHom
  have opposite : ⁅x (-α), x γ⁆ = e • x β := by
    simpa [hθ, ← lie_skew (x (-α)), -lie_skew] using congr(-θ $he)
  -- Compute `[x_α, [x_{-α}, x_γ]]` from the constants and from the root string.
  apply smul_left_injective K (hx.ne_zero γ)
  calc (e * c) • x γ = ⁅x α, ⁅x (-α), x γ⁆⁆ := by rw [opposite, lie_smul, hc, smul_smul]
    _ = ((𝔮(γ, α) + 1) * (𝔮(-α, β) + 1) : K) • x γ :=
      hx.chainTopCoeff_comm sum ▸ (hx.lie_lie_eq_smul sum).2.2

/-- **A weak form of Chevalley's lemma.** In a Chevalley system, if `α + β = γ` for three roots,
then `[x_α, x_β]` is `± 1`, `± 2` or `± 3` times `x_γ`. The proof gives the classical factor
`± (u + 1)`, for the largest `u` such that `β - u α` is a root; this is not stated here. -/
theorem exists_lie_eq_zsmul (sum : (α.1 + β.1 : Dual K H) = γ.1) :
    ∃ c : ℤ, c.natAbs ∈ Set.Icc 1 3 ∧ ⁅x α, x β⁆ = c • x γ := by
  -- The roots `α`, `β`, `-γ` add up to zero and have three constants `c`, `d`, `e`. Permuting the
  -- roots cyclically gives their three products.
  have sum_β : (β.1 + (-γ).1 : Dual K H) = (-α).1 := by simp [← sum]
  have sum_γ : ((-γ).1 + α.1 : Dual K H) = (-β).1 := by simp [← sum]
  obtain ⟨c, hc⟩ : ∃ c : K, ⁅x α, x β⁆ = c • x γ := hx.exists_lie_eq_smul sum
  obtain ⟨d, hd⟩ : ∃ d : K, ⁅x β, x (-γ)⁆ = d • x (-α) := hx.exists_lie_eq_smul sum_β
  obtain ⟨e, he⟩ : ∃ e : K, ⁅x (-γ), x α⁆ = e • x (-β) := hx.exists_lie_eq_smul sum_γ
  let u := 𝔮(-α, β)
  let v := 𝔮(-β, -γ)
  let w := 𝔮(γ, α)
  have ec : e * c = (w + 1) * (u + 1) := hx.mul_eq_of_lie_eq_smul sum hc he
  have cd : c * d = (u + 1) * (v + 1) :=
    hx.mul_eq_of_lie_eq_smul sum_β hd (by rwa [neg_neg, neg_neg])
  have de : d * e = (v + 1) * (w + 1) := by
    simpa only [neg_neg] using hx.mul_eq_of_lie_eq_smul sum_γ he (by rwa [neg_neg])
  -- So `c² = (e c) (c d) / (d e) = (u + 1)²`, and `u ≤ 2`.
  have square : c ^ 2 = (u + 1) ^ 2 :=
    mul_right_cancel₀ (mul_ne_zero v.cast_add_one_ne_zero w.cast_add_one_ne_zero)
      (by linear_combination c * d * ec + (w + 1) * (u + 1) * cd - c ^ 2 * de)
  have le : u ≤ 2 := le_of_add_le_left (hx.lie_lie_eq_smul sum).1
  obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 square
  · exact ⟨u + 1, ⟨by omega, by omega⟩, by rw [hc]; module⟩
  · exact ⟨-(u + 1), ⟨by omega, by omega⟩, by rw [hc]; module⟩

/-! ### Chevalley bases -/

/-- A basis of the Cartan subalgebra and the vectors of a Chevalley system together form a basis
of `𝔤`. -/
theorem exists_basis_eq_sumElim {ι} (ω : Module.Basis ι K H) :
    ∃ b : Module.Basis (ι ⊕ H.root) K 𝔤, b = Sum.elim ((↑) ∘ ω) x := by
  have spaces : iSupIndep fun χ ↦ (rootSpace H χ).toSubmodule :=
    LieSubmodule.iSupIndep_toSubmodule.2 (iSupIndep_genWeightSpace K H 𝔤)
  have cartan : Submodule.span K (Set.range ((↑) ∘ ω)) = (rootSpace H 0).toSubmodule := by
    rw [rootSpace_zero_eq, Set.range_comp]
    exact (Submodule.span_val_image_eq_iff H.toSubmodule _).2 ω.span_eq
  have lines : Submodule.span K (Set.range x) = ⨆ α : H.root, (rootSpace H α.1).toSubmodule :=
    Submodule.span_range_eq_iSup.trans <| iSup_congr fun α ↦ .symm <|
      toSubmodule_rootSpace_eq_span _ (H.isNonZero_coe_root α) _ (hx.ne_zero α) (hx.mem α)
  -- The weight spaces are independent, and they span.
  have roots : LinearIndependent K x :=
    (spaces.comp (DFunLike.coe_injective.comp Subtype.val_injective)).linearIndependent _ hx.mem
      hx.ne_zero
  have nonzero : Submodule.span K (Set.range x) ≤ ⨆ χ ≠ 0, (rootSpace H χ).toSubmodule :=
    lines.trans_le (iSup_le fun α ↦ le_iSup₂_of_le _ (H.isNonZero_coe_root α) le_rfl)
  have independent : LinearIndependent K (Sum.elim ((↑) ∘ ω) x) :=
    .sum_type (ω.linearIndependent.map' _ H.toSubmodule.ker_subtype) roots
      ((spaces 0).mono cartan.le nonzero)
  refine ⟨.mk independent ?_, Module.Basis.coe_mk ..⟩
  rw [Set.Sum.elim_range, Submodule.span_union, cartan, lines]
  simpa [iSup_subtype] using congr($(cartan_sup_iSup_rootSpace_eq_top H).toSubmodule)

variable {ι : Type} {ω : ι → H} {μ η : H.root → ι → ℤ} {b : ι ⊕ H.root → 𝔤}
  (hb : b = Sum.elim ((↑) ∘ ω) x) (value : ∀ α a, α.1 (ω a) = μ α a)
include hb value

/-- Let the family `b` consist of elements `ω a` of `H` and a Chevalley system, and let each root
`α` take integer values `μ α a` on the `ω a`. Then `ad (ω a)` is zero on the members of `b` in `H`
and multiplies `x_α` by `μ α a`. -/
theorem lie_inl_eq_zsmul (a : ι) (u : ι ⊕ H.root) :
    ⁅b (.inl a), b u⁆ = (u.elim 0 μ : ι → ℤ) a • b u := by
  obtain a' | α := u
  · simp [hb, ← coe_bracket, trivial_lie_zero]
  · simpa [hb, value, Int.cast_smul_eq_zsmul] using lie_eq_smul_of_mem_rootSpace (hx.mem α) (ω a)

/-- Let the family `b` consist of elements `ω a` of `H` and a Chevalley system. Suppose that each
root `α` takes integer values `μ α a` on the `ω a`, and that each coroot `h_α` is a combination of
the `ω a` with integer coefficients `η α a`. Then the bracket of two members of `b` lies in the
`ℤ`-span of `b`. -/
theorem lie_mem_span_int [Fintype ι] (coroot_eq : ∀ α, coroot α.1 = ∑ a, η α a • ω a) (u w) :
    ⁅b u, b w⁆ ∈ Submodule.span ℤ (Set.range b) := by
  have mem (u) (k : ℤ) : k • b u ∈ Submodule.span ℤ (Set.range b) :=
    zsmul_mem (Submodule.subset_span (Set.mem_range_self u)) k
  match u, w with
  | .inl a, w => simp [hx.lie_inl_eq_zsmul hb value, mem]
  | u, .inl a => simp [← lie_skew (b u), -lie_skew, hx.lie_inl_eq_zsmul hb value, mem]
  | .inr α, .inr β =>
    -- The sum of the two roots is zero or a root `γ`, unless the bracket is zero.
    obtain opposite | root := eq_or_ne (α.1 + β.1 : H → K) 0
    · obtain rfl : β = -α :=
        Subtype.ext (DFunLike.coe_injective (eq_neg_of_add_eq_zero_right opposite))
      simpa [hb, hx.lie_neg, coroot_eq] using sum_mem fun a _ ↦ mem (.inl a) (η α a)
    obtain zero | nonzero := eq_or_ne ⁅x α, x β⁆ 0
    · simp [hb, zero]
    have sum := lie_mem_genWeightSpace_of_mem_genWeightSpace (hx.mem α) (hx.mem β)
    let γ : H.root := ⟨⟨α.1 + β.1, fun bot ↦ nonzero (bot.le sum)⟩, by simpa using! root⟩
    obtain ⟨c, -, eq⟩ := hx.exists_lie_eq_zsmul (γ := γ) rfl
    simpa [hb, eq] using mem (.inr γ) c

end IsChevalleySystem

end LieAlgebra.IsKilling

/-! ### The Chevalley lattice -/

open LieLattice in
/-- Let `𝔤` be a semisimple Lie algebra over a field `K` of characteristic zero, and `b` a basis
whose `ℤ`-span is closed under the bracket. Then the structure constants of `b` define a Lie lattice
(a Lie algebra structure on `ℤⁿ`) with nondegenerate Killing form, whose extension of scalars to `K`
is isomorphic to `𝔤`. -/
theorem Module.Basis.exists_lieLattice {K 𝔤 : Type} [Field K] [CharZero K] [LieRing 𝔤]
    [LieAlgebra K 𝔤] [LieAlgebra.IsKilling K 𝔤] {n : ℕ} (b : Basis (Fin n) K 𝔤)
    (closed : ∀ i j, ⁅b i, b j⁆ ∈ Submodule.span ℤ (Set.range b)) :
    ∃ L : LieLattice n, Nonempty ((Fin n → K) ≃ₗ⁅K⁆ 𝔤) ∧ L.IsKilling ∧
      ∀ i k j, L.c i k j = b.repr ⁅b i, b j⁆ k := by
  -- The brackets have integer coordinates `c`.
  choose c hc using fun i j ↦ (Submodule.mem_span_range_iff_exists_fun ℤ).1 (closed i j)
  let L := ofLinearIndependent (b.linearIndependent.restrict_scalars' ℤ) fun i j ↦ (hc i j).symm
  have c_eq (i k j) : L.c i k j = c i j k := rfl
  -- The extension of scalars of `L` to `K` is isomorphic to `𝔤`, so it is semisimple.
  let e : (Fin n → K) ≃ₗ⁅K⁆ 𝔤 := { b.equivFun.symm with
    map_lie' := L.map_lie_of_single (by simp [c_eq, Pi.single_apply, hc]) _ _ }
  have : LieAlgebra.IsKilling K (Fin n → K) := LieAlgebra.isKilling_of_equiv e.symm
  have nondegenerate : (L.killing K).Nondegenerate := by
    simpa [nondegenerate_def, ← killingForm_eq] using!
      LieAlgebra.IsKilling.killingForm_nondegenerate K (Fin n → K)
  exact ⟨L, ⟨e⟩, (isKilling_iff_det_ne_zero K).2 (nondegenerate_iff_det_ne_zero.1 nondegenerate),
    by simp [c_eq, ← hc, Finsupp.single_apply]⟩

open LieLattice LieAlgebra LieAlgebra.IsKilling in
/-- **Chevalley's theorem.** A semisimple Lie algebra of dimension `n` over an algebraically closed
field `K` of characteristic zero is isomorphic to the extension of scalars to `K` of a Chevalley
lattice, a split semisimple Lie algebra on `ℤⁿ` with a Chevalley basis. In this basis fundamental
coweights take the place of the simple coroots. -/
theorem LieAlgebra.IsKilling.exists_chevalleyLattice (K 𝔤 : Type) [Field K] [CharZero K]
    [IsAlgClosed K] [LieRing 𝔤] [LieAlgebra K 𝔤] [FiniteDimensional K 𝔤] [IsKilling K 𝔤] {n : ℕ}
    (rank : finrank K 𝔤 = n) :
    ∃ _ : ChevalleyLattice n, Nonempty ((Fin n → K) ≃ₗ⁅K⁆ 𝔤) := by
  -- Take a Cartan subalgebra `H`, its fundamental coweights `o` and a Chevalley system `x`.
  classical
  obtain ⟨z, _⟩ := exists_isCartanSubalgebra_engel K 𝔤
  let H := engel K z
  obtain ⟨l, o, s, μ, dual : ∀ h a, o.repr h a = (s a).1 h,
      value : ∀ α a, α.1 (o a) = μ α a, sign : ∀ α, μ α ≠ 0 ∧ (0 ≤ μ α ∨ μ α ≤ 0)⟩ :=
    exists_basis_fundamental_coweights H
  obtain ⟨x, hx⟩ := exists_isChevalleySystem H
  obtain ⟨b, hb : b = Sum.elim ((↑) ∘ o) x⟩ := hx.exists_basis_eq_sumElim o
  -- The coordinates of the coroots are Cartan integers. So the basis `b` spans a lattice `L`.
  let P := rootSystem H
  have coroot_eq (α) : coroot α.1 = ∑ a, P.pairingIn ℤ (s a) α • o a := by
    simp only [P, ← Int.cast_smul_eq_zsmul K, ← apply_coroot_eq, ← dual, o.sum_repr]
  let ε := b.indexEquiv (finBasisOfFinrankEq K 𝔤 rank)
  obtain ⟨L, equiv, isKilling, c_eq : ∀ i k j, L.c i k j =
      (b.reindex ε).repr ⁅b.reindex ε i, b.reindex ε j⁆ k⟩ := (b.reindex ε).exists_lieLattice
    (by simp [hx.lie_mem_span_int hb value coroot_eq])
  -- An index belongs to a coweight `ω a`, of weight zero, or to a root vector `e α`, of weight
  -- `μ α ≠ 0`. The opposite root has the opposite weight.
  let ω (a) := ε (.inl a)
  let e (α) := ε (.inr α)
  let wt (i) : Fin l → ℤ := (ε.symm i).elim 0 μ
  have cast {m m' : ℤ} : m = m' ↔ (m : K) = m' := Int.cast_inj.symm
  have wt_ω (a) : wt (ω a) = 0 := by simp [wt, ω]
  have wt_e (α) : wt (e α) = μ α := by simp [wt, e]
  have index {p : Fin n → Prop} : (∀ i, p i) ↔ (∀ a, p (ω a)) ∧ ∀ α, p (e α) :=
    ε.surjective.forall.trans Sum.forall
  have μ_neg (α) : -μ α = μ (-α) := funext fun a ↦ by simp [cast, ← value]
  -- Passing to the opposite index fixes `ω a` and exchanges `e α` with `e (-α)`.
  let opp (i) := ε ((ε.symm i).map id (-·))
  have opp_ω (a) : opp (ω a) = ω a := by simp [opp, ω]
  have opp_e (α) : opp (e α) = e (-α) := by simp [opp, e]
  -- The bracket `[e α, e (-α)]` is the coroot of `α`, on which `β` takes the Cartan integer.
  let co (i a) : ℤ := (ε.symm i).elim 0 (P.pairingIn ℤ (s a))
  have co_ω (a) : co (ω a) = 0 := by simp [co, ω, funext_iff]
  have entry (α a) : L.c (e α) (ω a) (e (-α)) = co (e α) a := by
    have bracket : ⁅b (.inr α), b (.inr (-α))⁆ = ∑ a, P.pairingIn ℤ (s a) α • b (.inl a) := by
      simp [hb, hx.lie_neg, coroot_eq]
    simp [cast, c_eq, co, ω, e, bracket, Finsupp.single_apply]
  have pairing (α β) : μ β ⬝ᵥ co (e α) = P.pairingIn ℤ β α := by
    simp [dotProduct, co, e, cast, P, ← apply_coroot_eq β α, coroot_eq, value, mul_comm]
  -- The coweight `ω a` multiplies each basis vector by the `a`-th coordinate of its weight.
  have c_ω (a) : L.c (ω a) = Matrix.diagonal (wt · a) := Matrix.ext fun k j ↦ by
    by_cases eq : k = j <;> simp [cast, c_eq, ω, wt, hx.lie_inl_eq_zsmul hb value, eq]
  -- The simple roots are dual to the coweights.
  have simple (a) : wt (e (s a)) = Pi.single a 1 := funext fun a' ↦ by
    simp [wt_e, cast, ← value, ← dual, Finsupp.single_apply, Pi.single_apply]
  -- Each axiom is checked on coweights and on root vectors.
  refine ⟨{ L with
    rank := l, isKilling, wt, ω, c_ω
    simpleRoot a := e (s a)
    oppositeRoot := opp
    coroot := co
    eq_of_wt_eq := by simp [index, wt_ω, wt_e, sign, e]
    wt_eq_zero_iff := index.2 ⟨by simp [wt_ω], by simp [wt_e, sign, ω, e]⟩
    nonneg_or_nonpos := by simp [index, wt_ω, wt_e, sign]
    wt_simpleRoot := simple
    wt_oppositeRoot := by simp [index, opp_ω, opp_e, wt_ω, wt_e, μ_neg]
    oppositeRoot_involutive := index.2 ⟨by simp [opp_ω], by simp [opp_e]⟩
    c_oppositeRoot := by simp [index, opp_ω, opp_e, wt_ω, co_ω, c_ω, Matrix.diagonal_apply, entry]
    wt_dotProduct_coroot_self := by simp [index, wt_ω, wt_e, pairing]
    abs_wt_dotProduct_coroot_le := by simp [index, wt_ω, wt_e, co_ω, pairing, P, abs_pairingIn_le]
    natAbs_c_mem := ?_ }, equiv⟩
  -- The bound on the structure constants of two roots is Chevalley's lemma.
  suffices ∀ α β γ, μ γ = μ α + μ β → (L.c (e α) (e γ) (e β)).natAbs ∈ Set.Icc 1 3 by
    simpa [index, wt_ω, wt_e, sign]
  intro α β γ sum
  have linear : (α.1 + β.1 : Dual K H) = γ.1 := o.ext (by simp [value, sum])
  obtain ⟨m, mem, eq⟩ :
      ∃ m : ℤ, m.natAbs ∈ Set.Icc 1 3 ∧ ⁅b (.inr α), b (.inr β)⁆ = m • b (.inr γ) := by
    simpa only [hb] using! hx.exists_lie_eq_zsmul linear
  rwa [show L.c (e α) (e γ) (e β) = m by simp [cast, c_eq, e, eq]]
