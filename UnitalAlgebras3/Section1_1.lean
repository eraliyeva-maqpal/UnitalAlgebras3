import Mathlib.LinearAlgebra.Basis.Bilinear
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.Module
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Section 1.1 of *Classification of 3-dimensional unital algebras*: symmetric and skew-symmetric parts

Formalization of Section 1.1 of the paper by M. Eraliyeva and I. Kaygorodov:

* the products `x ∘ y = ½(xy + yx)` and `[x, y] = xy - yx` and the unnumbered facts about them;
* **Definition 1**: the algebra `𝒜[ξ]` (`withXi`);
* the unnumbered facts after Definition 1 and the determinant `det(ḡ)` of the induced map
  `ḡ : 𝒜/ℂe₁ → 𝒜'/ℂe₁` (`detBar`), together with its explicit formula `ps - qr`;
* **Lemma 2** (`lemma2`), **Lemma 3** (`lemma3`), **Corollary 4** (`corollary4_i`, `corollary4_ii`,
  `corollary4_iii`).

## Conventions

* An algebra structure on a complex vector space `V` is a bilinear map `V →ₗ V →ₗ V`
  (`Mult V`); it is *not* assumed associative or commutative.
* The paper's basis `e₁, e₂, e₃` is a basis `b : Basis (Fin 3) ℂ V`, with
  `e₁ = b 0`, `e₂ = b 1`, `e₃ = b 2`; a basis indexed by `Fin 3` makes `V` 3-dimensional.
  The coordinates `(ξ₀, ξ₁, ξ₂)` of `ξ` are `b.repr ξ 0`, `b.repr ξ 1`, `b.repr ξ 2`.
* The algebras of Theorem 5 (= [EK, Theorem 11]) live on `ℂ³ = Fin 3 → ℂ` with the standard basis.
  Theorem 5 is a cited result (its existence part is proved later: `theorem5Existence` in
  `Theorem5Exist.lean`; unconditional statements in `Final.lean`): its existence part enters Corollary 4(i) as the explicit hypothesis
  `Theorem5Existence`, never as an axiom.
-/

noncomputable section

namespace UnitalAlgebras3

open Module

/-! ## Algebras, units, isomorphisms -/

/-- An algebra structure (a bilinear multiplication) on the complex vector space `V`. -/
abbrev Mult (V : Type*) [AddCommGroup V] [Module ℂ V] := V →ₗ[ℂ] V →ₗ[ℂ] V

section Basic

variable {V W U : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup U] [Module ℂ U]

/-- `e` is the unit of the algebra `(V, m)`. -/
def IsUnitOf (m : Mult V) (e : V) : Prop := ∀ x, m e x = x ∧ m x e = x

/-- The algebra `(V, m)` is unital. -/
def IsUnital (m : Mult V) : Prop := ∃ e, IsUnitOf m e

/-- The algebra `(V, m)` is commutative. -/
def IsCommutative (m : Mult V) : Prop := ∀ x y, m x y = m y x

/-- The linear map `g` is multiplicative: `g (x y) = g(x) g(y)`. -/
def IsMultiplicative (m : Mult V) (m' : Mult W) (g : V →ₗ[ℂ] W) : Prop :=
  ∀ x y, g (m x y) = m' (g x) (g y)

/-- The linear map `g` is an isomorphism of algebras `(V, m) → (W, m')`. -/
def IsIso (m : Mult V) (m' : Mult W) (g : V →ₗ[ℂ] W) : Prop :=
  Function.Bijective g ∧ IsMultiplicative m m' g

/-- The algebras `(V, m)` and `(W, m')` are isomorphic. -/
def Isomorphic (m : Mult V) (m' : Mult W) : Prop :=
  ∃ g : V ≃ₗ[ℂ] W, IsMultiplicative m m' g

/-- The unit of an algebra is unique. -/
theorem IsUnitOf.unique {m : Mult V} {e e' : V} (he : IsUnitOf m e) (he' : IsUnitOf m e') :
    e = e' := by
  rw [← (he e').2, (he' e).1]

/-- Every isomorphism of unital algebras maps the unit to the unit. -/
theorem IsIso.map_unit {m : Mult V} {m' : Mult W} {g : V →ₗ[ℂ] W} (hg : IsIso m m' g) {e : V}
    {e' : W} (he : IsUnitOf m e) (he' : IsUnitOf m' e') : g e = e' := by
  obtain ⟨x, hx⟩ := hg.1.2 e'
  calc g e = m' (g e) e' := ((he' (g e)).2).symm
    _ = m' (g e) (g x) := by rw [hx]
    _ = g (m e x) := (hg.2 e x).symm
    _ = e' := by rw [(he x).1, hx]

theorem Isomorphic.refl (m : Mult V) : Isomorphic m m := ⟨LinearEquiv.refl ℂ V, fun _ _ => rfl⟩

theorem Isomorphic.symm {m : Mult V} {m' : Mult W} (h : Isomorphic m m') : Isomorphic m' m := by
  obtain ⟨g, hg⟩ := h
  refine ⟨g.symm, fun x y => g.injective ?_⟩
  simp only [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
  have := hg (g.symm x) (g.symm y)
  simp only [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at this
  exact this.symm

theorem Isomorphic.trans {m : Mult V} {m' : Mult W} {m'' : Mult U} (h : Isomorphic m m')
    (h' : Isomorphic m' m'') : Isomorphic m m'' := by
  obtain ⟨g, hg⟩ := h
  obtain ⟨g', hg'⟩ := h'
  refine ⟨g.trans g', fun x y => ?_⟩
  have h1 := hg x y
  have h2 := hg' (g x) (g y)
  simp only [LinearEquiv.coe_coe] at h1 h2
  simp only [LinearEquiv.coe_coe, LinearEquiv.trans_apply]
  rw [h1, h2]

/-! ## The products `x ∘ y` and `[x, y]` -/

/-- `x ∘ y := ½(xy + yx)`; the algebra `𝔄⁺ = (𝔄, ∘)`. -/
noncomputable def symm (m : Mult V) : Mult V := (1 / 2 : ℂ) • (m + m.flip)

/-- `[x, y] := xy - yx`. -/
def bracket (m : Mult V) : Mult V := m - m.flip

@[simp] theorem symm_apply (m : Mult V) (x y : V) :
    symm m x y = (1 / 2 : ℂ) • (m x y + m y x) := rfl

@[simp] theorem bracket_apply (m : Mult V) (x y : V) : bracket m x y = m x y - m y x := rfl

/-- `𝔄⁺` is commutative. -/
theorem symm_isCommutative (m : Mult V) : IsCommutative (symm m) := by
  intro x y; simp only [symm_apply, add_comm]

/-- `𝔄⁺` is unital with the same unit `e₁`. -/
theorem symm_isUnitOf {m : Mult V} {e : V} (he : IsUnitOf m e) : IsUnitOf (symm m) e := by
  intro x
  simp only [symm_apply, (he x).1, (he x).2]
  constructor <;> module

/-- `𝔄⁺` is a unital commutative algebra with the same unit (unnumbered statement of §1.1). -/
theorem symm_unital_commutative {m : Mult V} {e : V} (he : IsUnitOf m e) :
    IsUnitOf (symm m) e ∧ IsCommutative (symm m) :=
  ⟨symm_isUnitOf he, symm_isCommutative m⟩

/-- `[·,·]` is alternating. -/
theorem bracket_self (m : Mult V) (x : V) : bracket m x x = 0 := by simp

/-- `[e₁, x] = 0` for all `x`. -/
theorem bracket_unit {m : Mult V} {e : V} (he : IsUnitOf m e) (x : V) : bracket m e x = 0 := by
  simp [(he x).1, (he x).2]

/-- `xy = x ∘ y + ½[x, y]`; hence `𝔄` is determined by `𝔄⁺` and `[·,·]`. -/
theorem mul_eq_symm_add_bracket (m : Mult V) (x y : V) :
    m x y = symm m x y + (1 / 2 : ℂ) • bracket m x y := by
  simp only [symm_apply, bracket_apply]; module

/-! ## Multiplication tables, Definition 1 -/

variable (b : Basis (Fin 3) ℂ V)

/-- The multiplication with the table `e_i e_j = T i j` in the basis `b`. -/
noncomputable def ofTable (T : Fin 3 → Fin 3 → V) : Mult V :=
  b.constr ℂ fun i => b.constr ℂ fun j => T i j

@[simp] theorem ofTable_basis (T : Fin 3 → Fin 3 → V) (i j : Fin 3) :
    ofTable b T (b i) (b j) = T i j := by
  simp [ofTable]

/-- **Definition 1.** `𝒜[ξ]` is the vector space `𝒜` with the multiplication defined by the table
of `𝒜` (in the basis `e₁ = b 0, e₂ = b 1, e₃ = b 2`), except for the products
`e₂e₃ = (e₂e₃)_𝒜 + ξ` and `e₃e₂ = (e₂e₃)_𝒜 - ξ`.
(In the paper `𝒜` is a 3-dimensional unital commutative algebra with unit `e₁`; these hypotheses
are not needed to form the table and are assumed in every statement below.) -/
noncomputable def withXi (A : Mult V) (ξ : V) : Mult V :=
  ofTable b fun i j =>
    if i = 1 ∧ j = 2 then A (b 1) (b 2) + ξ
    else if i = 2 ∧ j = 1 then A (b 1) (b 2) - ξ
    else A (b i) (b j)

/-- Bilinear expansion in a basis. -/
theorem expand (m : Mult V) (x y : V) :
    m x y = ∑ i, ∑ j, (b.repr x i * b.repr y j) • m (b i) (b j) := by
  conv_lhs => rw [← b.sum_repr x, ← b.sum_repr y]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.smul_sum,
    smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm]

/-- `y = y₀e₁ + y₁e₂ + y₂e₃`. -/
theorem repr_three (y : V) : y = b.repr y 0 • b 0 + b.repr y 1 • b 1 + b.repr y 2 • b 2 :=
  ((Fin.sum_univ_three (fun i => b.repr y i • b i)).symm.trans (b.sum_repr y)).symm

/-- `ω(x, y) = x₁y₂ - x₂y₁` (coordinates of `x, y` at `e₂, e₃`). -/
def omega (x y : V) : ℂ := b.repr x 1 * b.repr y 2 - b.repr x 2 * b.repr y 1

variable {b}

theorem omega_swap (x y : V) : omega b y x = - omega b x y := by unfold omega; ring

/-- In `𝒜[ξ]`, `xy = x ∘_𝒜 y + ω(x,y) ξ` (for commutative `𝒜`). -/
theorem withXi_apply {A : Mult V} (hA : IsCommutative A) (ξ x y : V) :
    withXi b A ξ x y = A x y + omega b x y • ξ := by
  rw [expand b (withXi b A ξ) x y, expand b A x y]
  simp only [withXi, ofTable_basis, Fin.sum_univ_three]
  simp only [Fin.isValue, Fin.reduceEq, and_self, and_false, false_and, ↓reduceIte]
  rw [hA (b 2) (b 1)]
  unfold omega
  module

/-- `e₁` is the unit of `𝒜[ξ]`. -/
theorem withXi_isUnitOf {A : Mult V} (hA : IsCommutative A) (hu : IsUnitOf A (b 0)) (ξ : V) :
    IsUnitOf (withXi b A ξ) (b 0) := by
  intro x
  simp only [withXi_apply hA, omega, Basis.repr_self, Finsupp.single_apply, (hu x).1, (hu x).2]
  simp

/-- `𝒜[ξ]⁺ = 𝒜`. -/
theorem symm_withXi {A : Mult V} (hA : IsCommutative A) (ξ : V) : symm (withXi b A ξ) = A := by
  ext x y
  simp only [symm_apply, withXi_apply hA, omega_swap x y, hA y x]
  module

/-- `[x, y] = 2 ω(x, y) ξ` in `𝒜[ξ]`. -/
theorem bracket_withXi {A : Mult V} (hA : IsCommutative A) (ξ x y : V) :
    bracket (withXi b A ξ) x y = (2 * omega b x y) • ξ := by
  simp only [bracket_apply, withXi_apply hA, omega_swap x y, hA y x]
  module

theorem omega_b12 : omega b (b 1) (b 2) = 1 := by
  simp [omega, Basis.repr_self]

/-- `[e₂, e₃] = 2ξ` in `𝒜[ξ]`. -/
theorem bracket_withXi_b12 {A : Mult V} (hA : IsCommutative A) (ξ : V) :
    bracket (withXi b A ξ) (b 1) (b 2) = (2 : ℂ) • ξ := by
  rw [bracket_withXi hA, omega_b12, mul_one]

/-- `𝒜[ξ]` is commutative if and only if `ξ = 0`. -/
theorem withXi_isCommutative_iff {A : Mult V} (hA : IsCommutative A) (ξ : V) :
    IsCommutative (withXi b A ξ) ↔ ξ = 0 := by
  constructor
  · intro h
    have h2 := bracket_withXi_b12 (b := b) hA ξ
    rw [bracket_apply, h (b 1) (b 2), sub_self] at h2
    have h3 : (2 : ℂ) • ξ = 0 := h2.symm
    exact (smul_eq_zero.mp h3).resolve_left two_ne_zero
  · rintro rfl x y
    simp [withXi_apply hA, hA x y]

/-- `𝒜[0] = 𝒜`. -/
theorem withXi_zero {A : Mult V} (hA : IsCommutative A) : withXi b A 0 = A := by
  ext x y; simp [withXi_apply hA]

/-- The unnumbered statement after Definition 1: `𝒜[ξ]` is a unital algebra with the unit `e₁`,
`𝒜[ξ]⁺ = 𝒜` and `[e₂, e₃] = 2ξ` in `𝒜[ξ]`; `𝒜[ξ]` is commutative iff `ξ = 0`; `𝒜[0] = 𝒜`. -/
theorem withXi_properties {A : Mult V} (hA : IsCommutative A) (hu : IsUnitOf A (b 0)) (ξ : V) :
    IsUnitOf (withXi b A ξ) (b 0) ∧ symm (withXi b A ξ) = A ∧
      bracket (withXi b A ξ) (b 1) (b 2) = (2 : ℂ) • ξ ∧
      (IsCommutative (withXi b A ξ) ↔ ξ = 0) ∧ withXi b A 0 = A :=
  ⟨withXi_isUnitOf hA hu ξ, symm_withXi hA ξ, bracket_withXi_b12 hA ξ,
    withXi_isCommutative_iff hA ξ, withXi_zero hA⟩

/-! ## The determinant `det(ḡ)` -/

variable (b)

/-- The line `ℂe₁`. -/
abbrev unitLine : Submodule ℂ V := ℂ ∙ b 0

theorem mk_eq (y : V) :
    (Submodule.Quotient.mk y : V ⧸ unitLine b) =
      b.repr y 1 • Submodule.Quotient.mk (b 1) + b.repr y 2 • Submodule.Quotient.mk (b 2) := by
  have hy := repr_three b y
  have h0 : (Submodule.Quotient.mk (b 0) : V ⧸ unitLine b) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).2 (Submodule.mem_span_singleton_self _)
  conv_lhs => rw [hy]
  simp only [Submodule.Quotient.mk_add, Submodule.Quotient.mk_smul, h0, smul_zero, zero_add]

/-- The vectors `ē₂, ē₃` of `𝒜 / ℂe₁`. -/
def quotVec : Fin 2 → V ⧸ unitLine b := ![Submodule.Quotient.mk (b 1), Submodule.Quotient.mk (b 2)]

/-- The basis `ē₂, ē₃` of `𝒜 / ℂe₁`. -/
noncomputable def quotBasis : Basis (Fin 2) ℂ (V ⧸ unitLine b) :=
  Basis.mk (v := quotVec b)
    (by
      rw [quotVec, LinearIndependent.pair_iff]
      intro s t hst
      have h : (Submodule.Quotient.mk (s • b 1 + t • b 2) : V ⧸ unitLine b) = 0 := by
        simpa only [Submodule.Quotient.mk_add, Submodule.Quotient.mk_smul] using hst
      rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_span_singleton] at h
      obtain ⟨c, hc⟩ := h
      have h1 := congrArg (fun z => b.repr z 1) hc
      have h2 := congrArg (fun z => b.repr z 2) hc
      simp [Basis.repr_self] at h1 h2
      exact ⟨h1.symm, h2.symm⟩)
    (by
      rintro q -
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective (unitLine b) q
      rw [mk_eq]
      have h0 : Submodule.Quotient.mk (b 1) ∈ Set.range (quotVec b) := ⟨0, rfl⟩
      have h1 : Submodule.Quotient.mk (b 2) ∈ Set.range (quotVec b) := ⟨1, rfl⟩
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span h0))
        (Submodule.smul_mem _ _ (Submodule.subset_span h1)))

theorem quotBasis_zero : quotBasis b 0 = Submodule.Quotient.mk (b 1) := by
  rw [quotBasis, Basis.mk_apply]; rfl

theorem quotBasis_one : quotBasis b 1 = Submodule.Quotient.mk (b 2) := by
  rw [quotBasis, Basis.mk_apply]; rfl

theorem quotBasis_repr_mk (y : V) :
    (quotBasis b).repr (Submodule.Quotient.mk y) 0 = b.repr y 1 ∧
      (quotBasis b).repr (Submodule.Quotient.mk y) 1 = b.repr y 2 := by
  rw [mk_eq, ← quotBasis_zero, ← quotBasis_one]
  simp [Basis.repr_self]

variable {b} (b' : Basis (Fin 3) ℂ W)

/-- The map `ḡ : 𝒜/ℂe₁ → 𝒜'/ℂe₁` induced by a linear map `g` with `g(e₁) = e₁`. -/
noncomputable def gBar (g : V →ₗ[ℂ] W) (hg : g (b 0) = b' 0) :
    (V ⧸ unitLine b) →ₗ[ℂ] (W ⧸ unitLine b') :=
  (unitLine b).mapQ (unitLine b') g (by
    rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_comap, hg]
    exact Submodule.mem_span_singleton_self _)

/-- `det(ḡ)`: the determinant of `ḡ` with respect to the bases `ē₂, ē₃`. -/
noncomputable def detBar (g : V →ₗ[ℂ] W) (hg : g (b 0) = b' 0) : ℂ :=
  (LinearMap.toMatrix (quotBasis b) (quotBasis b') (gBar b' g hg)).det

variable (b)

/-- The explicit formula: if `g(e₂) = p e₂ + q e₃ + * e₁` and `g(e₃) = r e₂ + s e₃ + * e₁`, then
`ps - qr`. -/
def detBarCoord (g : V →ₗ[ℂ] W) : ℂ :=
  b'.repr (g (b 1)) 1 * b'.repr (g (b 2)) 2 - b'.repr (g (b 1)) 2 * b'.repr (g (b 2)) 1

variable {b b'}

/-- "Explicitly, if `g(e₂) = pe₂ + qe₃ + *e₁` and `g(e₃) = re₂ + se₃ + *e₁`, then
`det(ḡ) = ps - qr`." -/
theorem detBar_eq (g : V →ₗ[ℂ] W) (hg : g (b 0) = b' 0) :
    detBar b' g hg = detBarCoord b b' g := by
  rw [detBar, Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply, quotBasis_zero, quotBasis_one, gBar, Submodule.mapQ_apply,
    (quotBasis_repr_mk b' _).1, (quotBasis_repr_mk b' _).2, detBarCoord]
  ring

/-- Coordinates of `g(y)` at `e₂, e₃` when `g(e₁) = e₁`. -/
theorem repr_map {g : V →ₗ[ℂ] W} (hg : g (b 0) = b' 0) (y : V) (k : Fin 3) (hk : k ≠ 0) :
    b'.repr (g y) k = b.repr y 1 * b'.repr (g (b 1)) k + b.repr y 2 * b'.repr (g (b 2)) k := by
  conv_lhs => rw [repr_three b y]
  have h0 : b'.repr (b' 0) k = 0 := by
    rw [Basis.repr_self, Finsupp.single_apply, ite_eq_right_iff.2 fun h => absurd h.symm hk]
  simp only [map_add, map_smul, hg, Finsupp.add_apply, Finsupp.smul_apply, h0, smul_eq_mul,
    mul_zero, zero_add]

/-- `ω(g x, g y) = det(ḡ) ω(x, y)` when `g(e₁) = e₁`. -/
theorem omega_map {g : V →ₗ[ℂ] W} (hg : g (b 0) = b' 0) (x y : V) :
    omega b' (g x) (g y) = detBarCoord b b' g * omega b x y := by
  simp only [omega, detBarCoord]
  rw [repr_map hg x 1 (by decide), repr_map hg x 2 (by decide), repr_map hg y 1 (by decide),
    repr_map hg y 2 (by decide)]
  ring

/-- `det(ḡ) ≠ 0` for an injective `g` with `g(e₁) = e₁`. -/
theorem detBarCoord_ne_zero {g : V →ₗ[ℂ] W} (hinj : Function.Injective g)
    (hg : g (b 0) = b' 0) : detBarCoord b b' g ≠ 0 := by
  set p := b'.repr (g (b 1)) 1
  set q := b'.repr (g (b 1)) 2
  set r := b'.repr (g (b 2)) 1
  set s := b'.repr (g (b 2)) 2
  have key : ∀ a c : ℂ, a * p + c * r = 0 → a * q + c * s = 0 → a = 0 ∧ c = 0 := by
    intro a c h1 h2
    set u := a • b 1 + c • b 2 with hu
    have hu1 : b'.repr (g u) 1 = 0 := by
      rw [repr_map hg _ 1 (by decide)]; simp [hu, Basis.repr_self]
      linear_combination h1
    have hu2 : b'.repr (g u) 2 = 0 := by
      rw [repr_map hg _ 2 (by decide)]; simp [hu, Basis.repr_self]
      linear_combination h2
    have hgu : g u = g (b'.repr (g u) 0 • b 0) := by
      rw [map_smul, hg]
      conv_lhs => rw [repr_three b' (g u)]
      simp only [hu1, hu2, zero_smul, add_zero]
    have h := hinj hgu
    have e1 := congrArg (fun z => b.repr z 1) h
    have e2 := congrArg (fun z => b.repr z 2) h
    simp [hu, Basis.repr_self] at e1 e2
    exact ⟨e1, e2⟩
  intro hD
  change p * s - q * r = 0 at hD
  by_cases h1 : p = 0 ∧ r = 0
  · by_cases h2 : q = 0 ∧ s = 0
    · have := key 1 0 (by simp [h1.1]) (by simp [h2.1])
      exact one_ne_zero this.1
    · have := key s (-q) (by linear_combination hD) (by ring)
      exact h2 ⟨neg_eq_zero.mp this.2, this.1⟩
  · have := key r (-p) (by ring) (by linear_combination -hD)
    exact h1 ⟨neg_eq_zero.mp this.2, this.1⟩

/-! ## Lemma 2 -/

/-- **Lemma 2.** Let `𝔄` be a 3-dimensional unital algebra and let `e₁, e₂, e₃` be a basis of `𝔄`,
where `e₁` is the unit. Then, in this basis, `𝔄 = 𝔄⁺[ξ]` with `ξ = ½[e₂, e₃]`. -/
theorem lemma2 (m : Mult V) (b : Basis (Fin 3) ℂ V) (he : IsUnitOf m (b 0)) :
    m = withXi b (symm m) ((1 / 2 : ℂ) • bracket m (b 1) (b 2)) := by
  refine LinearMap.ext_basis b b fun i j => ?_
  rw [withXi_apply (symm_isCommutative m)]
  fin_cases i <;> fin_cases j <;>
    simp [omega, Basis.repr_self, (he _).1, (he _).2] <;> module

/-! ## Lemma 3 -/

/-- **Lemma 3.** Let `𝒜, 𝒜'` be 3-dimensional unital commutative algebras with fixed bases as above
(`e₁` the unit) and let `ξ ∈ 𝒜`, `ξ' ∈ 𝒜'`. A linear map `g : 𝒜 → 𝒜'` is an isomorphism
`𝒜[ξ] → 𝒜'[ξ']` if and only if `g` is an isomorphism `𝒜 → 𝒜'` and `g(ξ) = det(ḡ) ξ'`.
(`ḡ` is defined because an isomorphism maps `e₁` to `e₁`; this is the witness `hg`.) -/
theorem lemma3 (A : Mult V) (A' : Mult W) (b : Basis (Fin 3) ℂ V) (b' : Basis (Fin 3) ℂ W)
    (hAc : IsCommutative A) (hAu : IsUnitOf A (b 0)) (hA'c : IsCommutative A')
    (hA'u : IsUnitOf A' (b' 0)) (ξ : V) (ξ' : W) (g : V →ₗ[ℂ] W) :
    IsIso (withXi b A ξ) (withXi b' A' ξ') g ↔
      IsIso A A' g ∧ ∃ hg : g (b 0) = b' 0, g ξ = detBar b' g hg • ξ' := by
  constructor
  · intro hiso
    have hg : g (b 0) = b' 0 :=
      hiso.map_unit (withXi_isUnitOf hAc hAu ξ) (withXi_isUnitOf hA'c hA'u ξ')
    refine ⟨⟨hiso.1, fun x y => ?_⟩, hg, ?_⟩
    · rw [← symm_withXi (b := b) hAc ξ, ← symm_withXi (b := b') hA'c ξ']
      simp only [symm_apply, map_smul, map_add]
      rw [hiso.2 x y, hiso.2 y x]
    · have h12 : g (bracket (withXi b A ξ) (b 1) (b 2)) =
          bracket (withXi b' A' ξ') (g (b 1)) (g (b 2)) := by
        simp only [bracket_apply, map_sub]
        rw [hiso.2 (b 1) (b 2), hiso.2 (b 2) (b 1)]
      rw [bracket_withXi_b12 hAc, bracket_withXi hA'c, omega_map hg, omega_b12, mul_one,
        map_smul, ← detBar_eq g hg, mul_smul] at h12
      exact (smul_right_inj (two_ne_zero : (2 : ℂ) ≠ 0)).1 h12
  · rintro ⟨hiso, hg, hξ⟩
    refine ⟨hiso.1, fun x y => ?_⟩
    rw [withXi_apply hAc, withXi_apply hA'c, map_add, map_smul, hiso.2 x y, hξ, omega_map hg,
      ← detBar_eq g hg, smul_smul, mul_comm]

/-! ## Corollary 4 -/

/-- The table of a unital commutative algebra on `ℂ³` (standard basis `e₁, e₂, e₃`) given by the
products `e₂e₂ = t₂₂`, `e₂e₃ = e₃e₂ = t₂₃`, `e₃e₃ = t₃₃`; `e₁` is the unit. -/
noncomputable def commTable (t22 t23 t33 : Fin 3 → ℂ) : Mult (Fin 3 → ℂ) :=
  ofTable (Pi.basisFun ℂ (Fin 3)) fun i j =>
    if i = 0 then Pi.basisFun ℂ (Fin 3) j
    else if j = 0 then Pi.basisFun ℂ (Fin 3) i
    else if i = 1 ∧ j = 1 then t22
    else if i = 2 ∧ j = 2 then t33
    else t23

/-- The standard basis `e₁, e₂, e₃` of `ℂ³`. -/
noncomputable abbrev E : Basis (Fin 3) ℂ (Fin 3 → ℂ) := Pi.basisFun ℂ (Fin 3)

theorem commTable_isCommutative (t22 t23 t33 : Fin 3 → ℂ) :
    IsCommutative (commTable t22 t23 t33) := by
  intro x y
  rw [expand E (commTable t22 t23 t33) x y, expand E (commTable t22 t23 t33) y x]
  simp only [commTable, ofTable_basis, Fin.sum_univ_three]
  simp only [Fin.isValue, Fin.reduceEq, and_self, and_false, false_and, ↓reduceIte]
  module

theorem commTable_isUnitOf (t22 t23 t33 : Fin 3 → ℂ) :
    IsUnitOf (commTable t22 t23 t33) (E 0) := by
  intro x
  rw [expand E (commTable t22 t23 t33) (E 0) x, expand E (commTable t22 t23 t33) x (E 0)]
  simp only [commTable, ofTable_basis, Fin.sum_univ_three]
  simp only [Fin.isValue, Fin.reduceEq, and_self, and_false, false_and, ↓reduceIte,
    Basis.repr_self, Finsupp.single_apply]
  constructor <;> (conv_rhs => rw [← E.sum_repr x]) <;> simp [Fin.sum_univ_three]

/-- `𝒜₀₁`: all products `e_ie_j` `(2 ≤ i,j ≤ 3)` are zero. -/
noncomputable def A01 : Mult (Fin 3 → ℂ) := commTable 0 0 0
/-- `𝒜₀₂`: `e₃e₃ = e₁`. -/
noncomputable def A02 : Mult (Fin 3 → ℂ) := commTable 0 0 (E 0)
/-- `𝒜₀₃`: `e₂e₃ = e₁`, `e₃e₃ = e₁`. -/
noncomputable def A03 : Mult (Fin 3 → ℂ) := commTable 0 (E 0) (E 0)
/-- `𝒜₀₄`: `e₂e₂ = e₃`. -/
noncomputable def A04 : Mult (Fin 3 → ℂ) := commTable (E 2) 0 0
/-- `𝒜₀₅`: `e₂e₂ = e₁ + e₃`. -/
noncomputable def A05 : Mult (Fin 3 → ℂ) := commTable (E 0 + E 2) 0 0
/-- `𝒜₀₆`: `e₂e₂ = e₃`, `e₂e₃ = e₁`. -/
noncomputable def A06 : Mult (Fin 3 → ℂ) := commTable (E 2) (E 0) 0
/-- `𝒜₀₇^α`: `e₂e₂ = αe₁ + e₃`, `e₃e₃ = e₁`. -/
noncomputable def A07 (α : ℂ) : Mult (Fin 3 → ℂ) := commTable (α • E 0 + E 2) 0 (E 0)
/-- `𝒜₀₈^α`: `e₂e₂ = αe₁ + e₂`. -/
noncomputable def A08 (α : ℂ) : Mult (Fin 3 → ℂ) := commTable (α • E 0 + E 1) 0 0
/-- `𝒜₀₉^α`: `e₂e₂ = αe₁ + e₂`, `e₂e₃ = e₁`. -/
noncomputable def A09 (α : ℂ) : Mult (Fin 3 → ℂ) := commTable (α • E 0 + E 1) (E 0) 0
/-- `𝒜₁₀^{α,β}`: `e₂e₂ = αe₁ + e₂`, `e₂e₃ = βe₁`, `e₃e₃ = e₁`. -/
noncomputable def A10 (α β : ℂ) : Mult (Fin 3 → ℂ) := commTable (α • E 0 + E 1) (β • E 0) (E 0)
/-- `𝒜₁₁^{α,β,γ}`: `e₂e₂ = αe₁ + e₃`, `e₂e₃ = βe₁`, `e₃e₃ = γe₁ + e₂`. -/
noncomputable def A11 (α β γ : ℂ) : Mult (Fin 3 → ℂ) :=
  commTable (α • E 0 + E 2) (β • E 0) (γ • E 0 + E 1)

/-- `m` is one of the algebras `𝒜₀₁, …, 𝒜₁₁^{α,β,γ}` of Theorem 5. -/
def InTheorem5List (m : Mult (Fin 3 → ℂ)) : Prop :=
  m = A01 ∨ m = A02 ∨ m = A03 ∨ m = A04 ∨ m = A05 ∨ m = A06 ∨ (∃ α, m = A07 α) ∨
    (∃ α, m = A08 α) ∨ (∃ α, m = A09 α) ∨ (∃ α β, m = A10 α β) ∨ (∃ α β γ, m = A11 α β γ)

theorem InTheorem5List.isCommutative_isUnitOf {m : Mult (Fin 3 → ℂ)} (h : InTheorem5List m) :
    IsCommutative m ∧ IsUnitOf m (E 0) := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ |
      ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;>
    exact ⟨commTable_isCommutative _ _ _, commTable_isUnitOf _ _ _⟩

/-- The existence part of **Theorem 5** (= [EK, Theorem 11], cited in the paper; proved in
`Theorem5Exist.lean` as `theorem5Existence`): every complex
3-dimensional unital commutative algebra is isomorphic to one of the algebras of the list. -/
def Theorem5Existence : Prop :=
  ∀ (W : Type*) [AddCommGroup W] [Module ℂ W] (m : Mult W), finrank ℂ W = 3 → IsUnital m →
    IsCommutative m → ∃ m₀, InTheorem5List m₀ ∧ Isomorphic m m₀

/-- The second statement of Corollary 4 for arbitrary unital commutative algebras with bases. -/
theorem isomorphic_withXi_iff {A : Mult V} {A' : Mult W} {b : Basis (Fin 3) ℂ V}
    {b' : Basis (Fin 3) ℂ W} (hAc : IsCommutative A) (hAu : IsUnitOf A (b 0))
    (hA'c : IsCommutative A') (hA'u : IsUnitOf A' (b' 0)) (ξ : V) (ξ' : W) :
    Isomorphic (withXi b A ξ) (withXi b' A' ξ') ↔
      ∃ (g : V ≃ₗ[ℂ] W) (_ : IsMultiplicative A A' g) (hg : g (b 0) = b' 0),
        ξ' = (detBar b' (g : V →ₗ[ℂ] W) hg)⁻¹ • g ξ := by
  constructor
  · rintro ⟨g, hmul⟩
    obtain ⟨hiso, hg, hξ⟩ :=
      (lemma3 A A' b b' hAc hAu hA'c hA'u ξ ξ' g).1 ⟨g.bijective, hmul⟩
    refine ⟨g, hiso.2, hg, ?_⟩
    have hne : detBar b' (g : V →ₗ[ℂ] W) hg ≠ 0 := by
      rw [detBar_eq]; exact detBarCoord_ne_zero g.injective hg
    simp only [LinearEquiv.coe_coe] at hξ
    rw [hξ, smul_smul, inv_mul_cancel₀ hne, one_smul]
  · rintro ⟨g, hmul, hg, hξ⟩
    have hne : detBar b' (g : V →ₗ[ℂ] W) hg ≠ 0 := by
      rw [detBar_eq]; exact detBarCoord_ne_zero g.injective hg
    refine ⟨g, ((lemma3 A A' b b' hAc hAu hA'c hA'u ξ ξ' g).2
      ⟨⟨g.bijective, hmul⟩, hg, ?_⟩).2⟩
    rw [LinearEquiv.coe_coe, hξ, smul_smul, mul_inv_cancel₀ hne, one_smul]

/-- **Corollary 4**, first statement. Every 3-dimensional unital algebra `𝔄` is isomorphic to an
algebra `𝒜[ξ]`, where `𝒜 ≅ 𝔄⁺` is one of the algebras `𝒜₀₁, …, 𝒜₁₁^{α,β,γ}` of Theorem 5
(the cited Theorem 5 is the hypothesis `thm5`). -/
theorem corollary4_i (thm5 : Theorem5Existence.{u}) (V : Type u) [AddCommGroup V] [Module ℂ V]
    (m : Mult V) (hdim : finrank ℂ V = 3) (hu : IsUnital m) :
    ∃ (A : Mult (Fin 3 → ℂ)) (ξ : Fin 3 → ℂ), InTheorem5List A ∧ Isomorphic (symm m) A ∧
      Isomorphic m (withXi E A ξ) := by
  obtain ⟨u, hu⟩ := hu
  obtain ⟨A, hA, ψ, hψ⟩ :=
    thm5 V (symm m) hdim ⟨u, symm_isUnitOf hu⟩ (symm_isCommutative m)
  obtain ⟨hAc, hAu⟩ := hA.isCommutative_isUnitOf
  -- the basis `ψ⁻¹(e₁), ψ⁻¹(e₂), ψ⁻¹(e₃)` of `𝔄`
  let c : Basis (Fin 3) ℂ V := E.map ψ.symm
  have hc : ∀ i, ψ (c i) = E i := fun i => by simp [c]
  -- `ψ⁻¹(e₁)` is the unit of `𝔄`
  have hψu : ψ u = E 0 :=
    IsIso.map_unit (m := symm m) (m' := A) (g := (ψ : V →ₗ[ℂ] (Fin 3 → ℂ)))
      ⟨ψ.bijective, hψ⟩ (symm_isUnitOf hu) hAu
  have hc0 : c 0 = u := by
    apply ψ.injective; rw [hc 0, hψu]
  have hcu : IsUnitOf m (c 0) := hc0 ▸ hu
  set ξ := (1 / 2 : ℂ) • bracket m (c 1) (c 2)
  have h2 := lemma2 m c hcu
  refine ⟨A, ψ ξ, hA, ⟨ψ, hψ⟩, ψ, ?_⟩
  have hg : (ψ : V →ₗ[ℂ] (Fin 3 → ℂ)) (c 0) = E 0 := hc 0
  have hdet : detBarCoord c E (ψ : V →ₗ[ℂ] (Fin 3 → ℂ)) = 1 := by
    simp [detBarCoord, hc]
  have := (lemma3 (symm m) A c E (symm_isCommutative m) (symm_isUnitOf hcu) hAc hAu ξ (ψ ξ)
    ψ).2 ⟨⟨ψ.bijective, hψ⟩, hg, by rw [detBar_eq, hdet, one_smul]; rfl⟩
  rw [h2]
  exact this.2

/-- **Corollary 4**, second statement. `𝒜[ξ] ≅ 𝒜'[ξ']` if and only if there is an isomorphism
`g : 𝒜 → 𝒜'` with `ξ' = det(ḡ)⁻¹ g(ξ)` (`𝒜, 𝒜'` algebras of Theorem 5). -/
theorem corollary4_ii {A A' : Mult (Fin 3 → ℂ)} (hA : InTheorem5List A) (hA' : InTheorem5List A')
    (ξ ξ' : Fin 3 → ℂ) :
    Isomorphic (withXi E A ξ) (withXi E A' ξ') ↔
      ∃ (g : (Fin 3 → ℂ) ≃ₗ[ℂ] (Fin 3 → ℂ)) (_ : IsMultiplicative A A' g) (hg : g (E 0) = E 0),
        ξ' = (detBar E (g : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ)) hg)⁻¹ • g ξ :=
  isomorphic_withXi_iff hA.isCommutative_isUnitOf.1 hA.isCommutative_isUnitOf.2
    hA'.isCommutative_isUnitOf.1 hA'.isCommutative_isUnitOf.2 ξ ξ'

/-! ### The group `Aut(𝒜)` and the twisted action `g ⋆ ξ = det(ḡ)⁻¹ g(ξ)` -/

/-- `Aut(𝒜)`: the automorphisms of the algebra `(V, A)`. -/
def Aut (A : Mult V) : Subgroup (V ≃ₗ[ℂ] V) where
  carrier := {g | IsMultiplicative A A g}
  mul_mem' {g h} hg hh x y := by
    change g (h (A x y)) = A (g (h x)) (g (h y))
    rw [show h (A x y) = A (h x) (h y) from hh x y]
    exact hg (h x) (h y)
  one_mem' x y := rfl
  inv_mem' {g} hg x y := by
    change g.symm (A x y) = A (g.symm x) (g.symm y)
    apply g.injective
    rw [LinearEquiv.apply_symm_apply]
    have := hg (g.symm x) (g.symm y)
    simp only [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at this
    exact this.symm

/-- Automorphisms fix the unit `e₁`. -/
theorem Aut.map_unit {A : Mult V} (hAu : IsUnitOf A (b 0)) (g : Aut A) :
    ((g : V ≃ₗ[ℂ] V) : V →ₗ[ℂ] V) (b 0) = b 0 :=
  IsIso.map_unit ⟨(g : V ≃ₗ[ℂ] V).bijective, g.2⟩ hAu hAu

theorem detBarCoord_one : detBarCoord b b (LinearMap.id : V →ₗ[ℂ] V) = 1 := by
  simp [detBarCoord, Basis.repr_self]

theorem detBarCoord_comp {g : V →ₗ[ℂ] V} (h : V →ₗ[ℂ] V) (hg : g (b 0) = b 0) :
    detBarCoord b b (g ∘ₗ h) = detBarCoord b b g * detBarCoord b b h := by
  simp only [detBarCoord, LinearMap.comp_apply]
  rw [repr_map hg (h (b 1)) 1 (by decide), repr_map hg (h (b 1)) 2 (by decide),
    repr_map hg (h (b 2)) 1 (by decide), repr_map hg (h (b 2)) 2 (by decide)]
  ring

/-- The twisted action `g ⋆ ξ := det(ḡ)⁻¹ g(ξ)`, `g ∈ Aut(𝒜)`, `ξ ∈ 𝒜`. -/
def star {A : Mult V} (hAu : IsUnitOf A (b 0)) (g : Aut A) (ξ : V) : V :=
  (detBar b ((g : V ≃ₗ[ℂ] V) : V →ₗ[ℂ] V) (Aut.map_unit hAu g))⁻¹ • (g : V ≃ₗ[ℂ] V) ξ

/-- `1 ⋆ ξ = ξ`. -/
theorem star_one {A : Mult V} (hAu : IsUnitOf A (b 0)) (ξ : V) : star hAu 1 ξ = ξ := by
  rw [star, detBar_eq, OneMemClass.coe_one, LinearEquiv.coe_toLinearMap_one, detBarCoord_one,
    inv_one, one_smul]
  rfl

/-- `(gh) ⋆ ξ = g ⋆ (h ⋆ ξ)`. -/
theorem star_mul {A : Mult V} (hAu : IsUnitOf A (b 0)) (g h : Aut A) (ξ : V) :
    star hAu (g * h) ξ = star hAu g (star hAu h ξ) := by
  rw [star, star, star, detBar_eq, detBar_eq, detBar_eq, Subgroup.coe_mul,
    LinearEquiv.coe_toLinearMap_mul, Module.End.mul_eq_comp,
    detBarCoord_comp _ (Aut.map_unit hAu g), map_smul, smul_smul, mul_inv]
  rfl

/-- `⋆` is an action of the group `Aut(𝒜)` on `𝒜`. -/
@[instance_reducible]
def twistedAction {A : Mult V} (hAu : IsUnitOf A (b 0)) : MulAction (Aut A) V where
  smul := star hAu
  one_smul := star_one hAu
  mul_smul := star_mul hAu

/-- The relation "`ξ` lies in the orbit of `ξ'` under `⋆`", an equivalence relation on `𝒜`. -/
def orbitSetoid {A : Mult V} (hAu : IsUnitOf A (b 0)) : Setoid V where
  r ξ ξ' := ∃ g : Aut A, star hAu g ξ' = ξ
  iseqv := by
    refine ⟨fun ξ => ⟨1, star_one hAu ξ⟩, ?_, ?_⟩
    · rintro ξ ξ' ⟨g, rfl⟩
      exact ⟨g⁻¹, by rw [← star_mul, inv_mul_cancel, star_one]⟩
    · rintro ξ ξ' ξ'' ⟨g, rfl⟩ ⟨h, rfl⟩
      exact ⟨g * h, star_mul hAu g h ξ''⟩

/-- The relation "`𝒜[ξ] ≅ 𝒜[ξ']`" on `𝒜`, an equivalence relation. -/
def isoSetoid (b : Basis (Fin 3) ℂ V) (A : Mult V) : Setoid V where
  r ξ ξ' := Isomorphic (withXi b A ξ) (withXi b A ξ')
  iseqv := ⟨fun _ => Isomorphic.refl _, Isomorphic.symm, Isomorphic.trans⟩

/-- **Corollary 4**, third statement, for a unital commutative `𝒜` with a basis `e₁, e₂, e₃`
(`e₁` the unit): the isomorphism classes of the algebras `𝒜[ξ]` are in bijection with the orbits
of the action `g ⋆ ξ = det(ḡ)⁻¹ g(ξ)` of `Aut(𝒜)` on `𝒜`; the bijection sends the class of `𝒜[ξ]`
to the orbit of `ξ`. -/
theorem isoClasses_equiv_orbits {A : Mult V} (hAc : IsCommutative A) (hAu : IsUnitOf A (b 0)) :
    ∃ Φ : Quotient (isoSetoid b A) ≃ Quotient (orbitSetoid hAu),
      ∀ ξ, Φ (Quotient.mk _ ξ) = Quotient.mk _ ξ := by
  have key : ∀ ξ ξ' : V, Isomorphic (withXi b A ξ) (withXi b A ξ') ↔
      ∃ g : Aut A, star hAu g ξ' = ξ := by
    intro ξ ξ'
    rw [isomorphic_withXi_iff hAc hAu hAc hAu]
    constructor
    · rintro ⟨g, hmul, hg, hξ⟩
      let g' : Aut A := ⟨g, hmul⟩
      have h' : ξ' = star hAu g' ξ := hξ
      exact ⟨g'⁻¹, by rw [h', ← star_mul, inv_mul_cancel, star_one]⟩
    · rintro ⟨g, hξ⟩
      have h' : ξ' = star hAu g⁻¹ ξ := by rw [← hξ, ← star_mul, inv_mul_cancel, star_one]
      exact ⟨((g⁻¹ : Aut A) : V ≃ₗ[ℂ] V), (g⁻¹).2, Aut.map_unit hAu g⁻¹, h'⟩
  exact ⟨Quotient.congr (Equiv.refl V) key, fun _ => rfl⟩

/-- **Corollary 4**, third statement, for the algebras `𝒜` of Theorem 5: for a fixed `𝒜`, the
isomorphism classes of the algebras `𝒜[ξ]` are in bijection with the orbits of the action
`g ⋆ ξ = det(ḡ)⁻¹ g(ξ)` of the group `Aut(𝒜)` on the space `𝒜`. -/
theorem corollary4_iii {A : Mult (Fin 3 → ℂ)} (hA : InTheorem5List A) :
    ∃ Φ : Quotient (isoSetoid E A) ≃ Quotient (orbitSetoid hA.isCommutative_isUnitOf.2),
      ∀ ξ, Φ (Quotient.mk _ ξ) = Quotient.mk _ ξ :=
  isoClasses_equiv_orbits hA.isCommutative_isUnitOf.1 hA.isCommutative_isUnitOf.2
end Basic

end UnitalAlgebras3
