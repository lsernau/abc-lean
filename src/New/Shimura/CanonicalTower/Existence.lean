import New.Shimura.CanonicalTower.LevelDetection
import Lib.Automorphic.BailyBorel.EtaleLocus
import Lib.Automorphic.Tower.Conjugation
import Lib.Automorphic.Tower.Construction
import Lib.Elimination.Root.GeneratedField
import Lib.Elimination.Specialization.GenericUpTo
import Lib.Optimal.Complexity.Small
import Lib.Optimal.FormModel.Rigidity
import New.Shimura.CanonicalTower.Graph
import New.Shimura.CanonicalTower.Small

/-!
# Existence of small canonical towers

This file constructs the model of `Γ(M)\X`, with the Galois action on level structures, to which the
Szpiro bound and step 15 (Dichotomy) are applied; `EffectiveTower` adds these bounds. It is a weak
form, with bounds, of the canonical models of Shimura, Deligne, Borovoi and Milne: there is no
reflex field and no reciprocity law (`Extras.ArithmeticQuotients`). Here `X` is the hermitian
symmetric domain of a Lie algebra `𝔤` on `ℤⁿ`, with a special (CM) base point `y₀`. *Small* means
bounded by a term `σ (s + c)` of a fast growing sequence (`GrowthScale`), where `σ s` bounds the
data. The plan of the folder and its glossary are in `Small`.

**Main result** (`IsSmallWithSpecialBasePoint.exists_congruenceTower_isSmall`). Let `𝔤` be faithful
(no nonzero rational element acts trivially on `X`) and quasi-split at all primes; this supplies the
unipotent elements whose commutators detect the level (`LevelDetection`). For a factorial
`M` of a small number there is a small model `θ` by automorphic forms over a small field `ℚ(ζ)`, on
whose level structures `Aut (ℂ / ℚ(ζ))` acts through automorphisms of the ring of forms of all
levels (`CongruenceTower.IsCanonical`), as `GL₂(𝔸_f)` acts on the modular functions. Other quotients
are reached from these towers. Any datum has a small morphism `α` to a faithful, quasi-split one
(`QuasiSplit`); any arithmetic `Γ ⊆ Γ(3)`, congruence or not, of small index has a small model over
`ℚ̄` (`SmallForms.Model.Existence`); and the graph of `α` has small equations, so it carries points
and their conjugates to the tower (`Graph`).

**Idea.** Let `τ` fix the small numbers, and let the denominator `q` detect the factor `2` of the
level (`LevelDetection`).
1. The Hecke translates `b θ` of denominator `q` have level `M q²`. As `τ` keeps a small model of
   that level and the graphs of the `b` (`Graph`), it carries their values at a generic point `y` to
   those at some point `x`, up to scalars.
2. So the Galois actions on the `2`-adic level structures at the points `τ ∘ ev_y` and `ev_x` of the
   tower are conjugate: this is what detection gives.
3. This conjugacy extends to all Hecke maps, and `τ` lifts to an automorphism of the ring of forms
   (`exists_isMarking` in `Lib.Automorphic.Tower.Conjugation`). There Wronskians fix the scalar by
   which values of translates could differ (`apply_smul_coord_eq_of_proportional`).

Reference: Milne, Canonical models of (mixed) Shimura varieties and automorphic vector bundles,
1990, II Theorems 4.2, 6.1; Faltings, Arithmetic varieties and rigidity, 1984 (model over Q̄, no
bounds).
-/

open Matrix MvPolynomial IntermediateField

/-! ### Small models of principal level

A model is *principal* (`Q.IsPrincipal k L`) if its group is `Γ(L)` and its coordinates span the
cusp forms of weight `k` and are algebraic on `G(ℚ) y₀`, like `Y(L)` with forms that are algebraic
at CM points. It is *small* (`Model.IsSmall`) if its weight, its index and its values at enough
points `g y₀`, with `g ∈ G(ℚ)` of small denominator, are small; its equations are then small too.
The class `D.HasPrincipalModels k` says
that `𝔤` is faithful, that there are principal models of weight `k` of all levels divisible by
`3`, and that Hecke maps detect levels (`DetectsLevel`); the ring of forms of all levels
(`D.formRing k`) has its Galois theory under these hypotheses. -/

namespace HermitianDatum

open CongruenceTower

variable {n : ℕ} {D : HermitianDatum n} {P : D.Model} {σ : GrowthScale} {s t k : ℕ} {M : ℕ+}
  {τ : ℂ ≃+* ℂ}

/-- **Models over `ℚ̄` of one weight for all levels divisible by `3`.** Let one step of `σ` outgrow
Ackermann's `ack 4`, and let `σ s` bound the structure constants of `𝔤` and its special base point.
For one weight `k ≤ σ (s + 2700)`, all `t ≥ s` and all positive multiples `L ≤ σ t` of `3`, the
quotient `Γ(L)\X` has a projective model by forms of weight `k` that are algebraic on `G(ℚ) y₀`
(`IsPrincipal`). It is small with bound `σ (t + 6520)` (`IsSmall`): its values at enough Hecke
translates of `y₀` of denominator at most this bound have size `2 ^ σ (t + 6520)`. -/
theorem IsSmallWithSpecialBasePoint.exists_model_isPrincipal_isSmall (hσ : σ.Absorbs (ack 4))
    (hD : D.IsSmallWithSpecialBasePoint (σ s)) : ∃ k ≤ σ (s + 2700), ∀ t ≥ s, ∀ {L}, 3 ∣ L → 0 < L →
      L ≤ σ t → ∃ Q : D.Model, Q.IsPrincipal k L ∧ Q.IsSmall k σ (t + 6520) := by
  -- The index of `Γ(L)` is bounded `10` steps up the scale, and its model `θ` `6510` steps later.
  obtain ⟨k, ⟨-, k_le⟩, models⟩ := hD.exists_model_isSmall hσ
  refine ⟨k, k_le, fun t le L three_dvd level_pos hL => ?_⟩
  have := D.finiteIndex_congruenceSubgroup level_pos
  have index_le : (D.congruenceSubgroup L).index ≤ σ (t + 8 + 2) :=
    index_congruenceSubgroup_le (by small [(hD.of_le le).sizeLE.dim_le]) ⟨level_pos, by small⟩
  obtain ⟨_, θ, hθ, isSmall : hθ.toModel.IsSmall k σ (t + 6520)⟩ :=
    models _ (by omega) (congruenceSubgroup_anti three_dvd) index_le
  refine ⟨_, { isSmall with three_dvd, level_pos, group_eq := rfl, isAlgebraic i g := ?_ }, isSmall⟩
  -- It remains to see that the value at `g y₀` is algebraic. A denominator `d` of `g` is small `d`
  -- steps further up the scale, so this value has bounded degree and height.
  obtain ⟨d, hecke : D.IsHecke d g.1⟩ := exists_isHecke g.2
  have den_le : g.1 ∈ D.autDenLE (σ (t + 6520 + d)) :=
    hecke.mem_autDenLE (le_add_self.trans σ.strictMono.le_apply)
  have value : D.heckeValue k (θ · i) g.1 ∈ Size.smallPolyRoots _ ∅ :=
    isSmall.heckeValue_mem_smallPolyRoots le_self_add den_le le_rfl i
  exact Size.isAlgebraic_of_mem_smallPolyRoots_of_isAlgebraic (K := ℚ) (by simp) value

/-! ### The tower

A point `w = (y, r)` of `X × ℂˣ` is a point of `X` with a trivialisation of the automorphy factor;
`evalForm w` takes a form `f` of weight `k j` to `r ^ j f(y)`. The coordinate `θ_i` as an element of
the ring of forms is `P.coord i`, and `b • f` is the action of the adelic closure of `G(ℚ)` on
this ring, which extends the slash action. -/

/-- **Automorphisms of `ℂ` that fix the small numbers lift to the ring of forms.** Assume
`D.HasPrincipalModels k`: `𝔤` is faithful, there are principal models of weight `k` of all levels
divisible by `3`, and Hecke maps detect levels. Let `P` embed `Γ(M)\X` by cusp forms `θ` of weight
`k` (`IsPrincipal`), let `Q` embed `Γ(M q²)\X`, and let commutators with the Hecke maps of
denominator `q` improve congruences by the factor `2` (`DetectsLevel`). Let the term `σ s` of a fast
growing sequence bound `P`, `Q` and `q`, and let `ℚ(ζ)` contain the algebraic numbers of size
`σ (s + 10 ^ 6)` (see `Small`), a crude bound for those that define the two models and the graphs
of the Hecke maps. If `τ` fixes `ζ`, there are `y, x ∈ X` and an automorphism `p` of the ring of
forms of all levels, with an adelic matrix `≡ 1` modulo `M`, such that `τ (F(y)) = c ^ j (p F)(x)`
for one `c ≠ 0` and all forms `F` of weight `k j` (`IsMarking`). -/
theorem Model.SizeLE.exists_isMarking [D.HasPrincipalModels k] (base : P.SizeLE (σ s))
    (hσ : σ.Absorbs (ack 4)) (hP : P.IsPrincipal k M) {q} (two : D.DetectsLevel 2 q)
    (q_le : q ≤ σ s) {Q : D.Model} (deep : Q.SizeLE (σ s))
    (group : Q.Γ = D.congruenceSubgroup (M * q ^ 2)) {ζ : algebraicClosure ℚ ℂ}
    (generates : Size.smallPolyRoots (σ (s + 10 ^ 6)) ∅ ⊆ (ℚ⟮ζ.1⟯ : Set ℂ)) (hτ : τ ζ = ζ) :
    ∃ y x, ∃ p : hP.Symmetry ζ, p.IsMarking τ y x := by
  -- Let `w` be a point of `X × ℂˣ` at which no nonzero form vanishes. We find a point `z` such that
  -- `τ (θ(w)) = θ(z)`, and `τ ((b θ)(w))` is proportional to `(b θ)(z)` for all adelic Hecke maps
  -- `b` of denominator `q`; compare the pairs `(j(z), j(q z))`. As `q` detects the level, this is
  -- enough to lift `τ`. First, `τ` fixes the small numbers.
  have fixes (a) (ha : a ∈ Size.smallPolyRoots (σ (s + 10 ^ 6)) ∅) : τ a = a :=
    (forall_mem_adjoin_smul_eq_self_iff ℚ τ).2 (by simpa using hτ) a (generates ha)
  obtain ⟨w, generic⟩ := exists_injective_evalForm D k
  -- As `τ` keeps the cone of `Q`, it takes the point `y` under `w` to some point `x` there.
  let y := w.1
  obtain ⟨x, hx, carries⟩ : τ ∘ Q.θ y ∈ Q.cone :=
    (deep.isSmallConstructible.of_le le_self_add).ringHom_comp_mem τ fixes ⟨y, y.2, .rfl⟩
  lift x to D.domain using hx
  -- For each scale `c` at `x` the values of `b θ` are proportional.
  have near (c) (b : D.adelicClosure) (den : FiniteAdele.HasDenominator q b.1) :
      Proportional (τ ∘ evalForm w ∘ (b • P.coord)) (evalForm (x, c) ∘ (b • P.coord)) := by
    -- Take a rational `g` with `g b ≡ 1` modulo `M`. Up to scale, the values of `b θ` at a point
    -- are those of `θ` at its image under `g`.
    obtain ⟨g, hg, close⟩ := exists_isHecke_of_hasDenominator b den two.1 M.pos
    have values (z) : Proportional (P.θ (g.1 • z.1.1)) (evalForm z ∘ (b • P.coord)) :=
      proportional_evalForm_smul_coord close z
    -- The map `g` conjugates `Γ(M q²)` into `Γ(M)`. As `τ` keeps its graph from `Q` to `P`, it
    -- takes `g y` to `g x` in `P`.
    have maps : Q.Γ ≤ conjInto g.1 P.Γ := by
      simpa only [group, hP.group_eq] using hg.congruenceSubgroup_le_conjInto M
    have image : Proportional (P.θ (g.1 • x.1)) (τ ∘ P.θ (g.1 • y.1)) :=
      deep.proportional_comp_smul hσ base (hg.mem_autDenLE q_le) y.2 maps fixes x.2 carries
    have at_w : Proportional (τ ∘ P.θ (g.1 • y.1)) (τ ∘ evalForm w ∘ (b • P.coord)) :=
      (values w).map τ
    exact (image.trans at_w).symm.trans (values (x, c))
  -- Choose the scale `c` at `x` so that the values of `θ` itself agree.
  obtain ⟨c, ne, eq⟩ := (near 1 1 (FiniteAdele.hasDenominator_one two.1)).symm
  -- So evaluation at `z = (x, c)` and `τ` after evaluation at `w` are conjugate embeddings of the
  -- ring of forms. Such embeddings differ by an automorphism `p` with a matrix `≡ 1` modulo `M`.
  have conj : IsConjugateEmbedding P (evalForm (x, .mk0 c ne)) (τ.toRingHom.comp (evalForm w)) :=
    { injective := τ.injective.comp generic
      coord i := by simpa [evalForm_coord] using (congrFun eq i).symm
      translates := ⟨q, two, near _⟩ }
  exact ⟨y, x, CongruenceTower.exists_isMarking hτ conj.symm⟩

/-- **Canonical towers.** Let no nonzero rational element of `𝔤` act trivially on the domain
(`faithful`), let `𝔤` be quasi-split at all primes, and let `σ s` bound its structure constants and
its special base point. For `M = (σ (s + 2700 + 15000))!` there is a small canonical tower of level
`M` (`CongruenceTower.IsSmall`, which extends `CongruenceTower.IsCanonical`). This is a model of
`Γ(M)\X` by automorphic forms over a field `ℚ(ζ)`, with the action of `Aut (ℂ / ℚ(ζ))` on level
structures given by automorphisms of the ring of forms, whose equations and `ζ` are bounded by `σ (s
+ 10 ^ 7)`.

The term `σ (s + 2700)` bounds the weight. The factorial makes all numbers up to `15000` steps above
it divide `M`, as the level covers and the Szpiro bound need. These numbers and `10 ^ 7` are crude
counts of steps. One step of `σ` outgrows Ackermann's function `ack 7` (`absorbs`), as
`CongruenceTower.IsSmall` asks. -/
theorem IsSmallWithSpecialBasePoint.exists_congruenceTower_isSmall
    (hD : D.IsSmallWithSpecialBasePoint (σ s))
    (absorbs : σ.Absorbs (ack 7)) (faithful : D.IsFaithful) (split : D.IsQuasiSplitAtAllPrimes) :
    ∃ T : D.CongruenceTower, T.M = (σ (s + 2700 + 15000)).factorial ∧ T.IsSmall σ (s + 10 ^ 7) := by
  -- Take a small model of level `M` and a number `ζ` that generates all numbers computed from it.
  -- The offsets only have to leave room, in turn, for `q`, `M`, the model, and what `ζ` generates.
  have hσ : σ.Absorbs (ack 4) := absorbs.of_ack_le (by norm_num)
  have hid := hσ.id_of_ack
  -- Let the denominator `q` detect the factor `2` of the level.
  obtain ⟨q, q_le, two⟩ : ∃ q ≤ σ (s + 100), D.DetectsLevel 2 q :=
    faithful.exists_le_detectsLevel split hid hD.sizeLE ⟨two_pos, σ.two_le s⟩
  -- Take models `P` of level `M` and `Q` of level `M q²`. Both levels are at most `σ (s + 17810)`,
  -- so the models are small `6520` steps further up, and their equations `4030` steps after that.
  let M : ℕ+ := ⟨_, (σ (s + 2700 + 15000)).factorial_pos⟩
  have M_le : M ≤ σ (s + 17800) := show (σ (s + 2700 + 15000)).factorial ≤ _ by small
  have three : 3 ∣ (M : ℕ) := Nat.dvd_factorial three_pos (by small)
  have four : 4 ∣ (M : ℕ) := Nat.dvd_factorial four_pos (by small)
  have deep_le : M * q ^ 2 ≤ σ (s + 17810) := by small
  obtain ⟨k, k_le : k ≤ σ (s + 2700), models⟩ := hD.exists_model_isPrincipal_isSmall hσ
  obtain ⟨P, isPrincipal : P.IsPrincipal k M, base : P.IsSmall k σ (s + 17810 + 6520)⟩ :=
    models (s + 17810) le_self_add three M.pos (by small)
  obtain ⟨Q, hQ : Q.IsPrincipal k (M * q ^ 2), cover : Q.IsSmall k σ (s + 17810 + 6520)⟩ :=
    models (s + 17810) le_self_add (three.mul_right (q ^ 2)) (by positivity [two.1]) deep_le
  set t := s + 17810 + 6520 + 4030 with t_eq
  have P_le : P.SizeLE (σ t) := base.sizeLE_model hid
  have Q_le : Q.SizeLE (σ t) := cover.sizeLE_model hid
  -- Further up the scale, every level `L` is small.
  have allLevels : D.HasPrincipalModels k :=
    { isFaithful := faithful
      exists_isPrincipal {L} three_dvd pos :=
        (models (s + L) le_self_add three_dvd pos (le_add_self.trans σ.strictMono.le_apply)).imp
          fun _ ↦ And.left
      exists_detectsLevel _ pos := ⟨_, faithful.detectsLevel split pos⟩ }
  -- Let `ζ` generate the small numbers.
  obtain ⟨ζ, ζ_small, integral, generates⟩ :
      ∃ ζ ∈ Size.smallPolyRoots (σ (t + 10 ^ 6 + 70)) (∅ : Set ℂ),
        IsIntegral ℤ ζ ∧ Size.smallPolyRoots (σ (t + 10 ^ 6)) ∅ ⊆ (ℚ⟮ζ⟯ : Set ℂ) :=
    Size.exists_isIntegral_smallPolyRoots_subset_adjoin (s := t + 10 ^ 6) hid
  lift ζ to algebraicClosure ℚ ℂ using mem_algebraicClosure_iff'.2 integral.tower_top
  -- What fixes `ζ` has a marking.
  have marked (τ : ℂ ≃+* ℂ) (hτ : τ ζ = ζ) :
      ∃ y x, ∃ p : isPrincipal.Symmetry ζ, p.IsMarking τ y x :=
    P_le.exists_isMarking hσ isPrincipal two (by small) Q_le hQ.group_eq generates hτ
  -- These markings define the tower. It is canonical by construction, and it has the bounds above.
  let T := isPrincipal.tower four integral marked
  have canonical : T.IsCanonical :=
    { isPrincipal
      toHasPrincipalModels := allLevels
      boundary_eq _ := id
      marking_iff := .rfl }
  exact ⟨T, rfl,
    { toIsCanonical := canonical
      absorbs
      level_le := σ.le_size_of_level_le M_le (by omega)
      isQuasiSplitAtAllPrimes := split
      exists_factorial_dvd := ⟨s + 2700, by omega, hD.of_le le_self_add, k_le, dvd_rfl⟩
      exists_smallPolyRoots_subset :=
        ⟨s + 17810 + 6520, by omega, base,
          (Size.smallPolyRoots_mono (by small) subset_rfl).trans generates⟩
      ζ_mem_smallPolyRoots := Size.mem_smallPolyRoots_of_le ζ_small (by omega) }⟩

end HermitianDatum
