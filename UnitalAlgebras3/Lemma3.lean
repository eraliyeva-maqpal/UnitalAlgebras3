import UnitalAlgebras3.Section1_2
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# [EK, Lemma 3], proved

The result of [EK] cited in Section 1.2: every complex `2`-dimensional commutative algebra with
`tr(L_x) + tr(R_x) = 0` is isomorphic to exactly one of `N, A, D, E` (`lemma3_traceless`). As a
corollary, `EKLemma3` holds (`ekLemma3`): the canonical non-unital kernel of a `3`-dimensional
unital commutative algebra is isomorphic to exactly one of `N, A, D, E`.

The proof does not use [KV] (the classification of `2`-dimensional algebras).

Plan:
* in coordinates, a commutative traceless table is `kT a b c f`:
  `e₂e₂ = a e₂ + b e₃`, `e₂e₃ = c e₂ - a e₃`, `e₃e₃ = f e₂ - c e₃`;
* a root `s` of `b s³ - 3a s² - 3c s - f` gives a basis change to `b = 0`;
* for `b = 0` explicit bases give `N, A, D` or `E`;
* uniqueness: the invariants "zero multiplication", "a nonzero idempotent", "a nonzero
  `x` with `x² = 0`".
-/

noncomputable section

set_option maxHeartbeats 4000000

namespace UnitalAlgebras3

open Module

/-! ## Coordinates on `ℂ²` -/

theorem vec2_ext {x y : Fin 2 → ℂ} : x = y ↔ x 0 = y 0 ∧ x 1 = y 1 := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · rintro ⟨h0, h1⟩; ext i; fin_cases i <;> assumption

theorem vec2_decomp (x : Fin 2 → ℂ) : x = x 0 • E2 0 + x 1 • E2 1 := by
  ext i; fin_cases i <;> simp

theorem ofTable2_apply (T : Fin 2 → Fin 2 → (Fin 2 → ℂ)) (x y : Fin 2 → ℂ) :
    ofTable2 T x y = (x 0 * y 0) • T 0 0 + (x 0 * y 1) • T 0 1 + (x 1 * y 0) • T 1 0 +
      (x 1 * y 1) • T 1 1 := by
  conv_lhs => rw [vec2_decomp x, vec2_decomp y]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, ofTable2_basis,
    smul_add, smul_smul]
  module

/-- The commutative traceless table with parameters `a, b, c, f`. -/
def kT (a b c f : ℂ) : Fin 2 → Fin 2 → (Fin 2 → ℂ) :=
  ![![![a, b], ![c, -a]], ![![c, -a], ![f, -c]]]

/-- The commutative traceless algebra with parameters `a, b, c, f`. -/
def kM (a b c f : ℂ) : Mult (Fin 2 → ℂ) := ofTable2 (kT a b c f)

@[simp] theorem kM_apply0 (a b c f : ℂ) (x y : Fin 2 → ℂ) :
    kM a b c f x y 0 = a * (x 0 * y 0) + c * (x 0 * y 1 + x 1 * y 0) + f * (x 1 * y 1) := by
  simp [kM, ofTable2_apply, kT]; ring

@[simp] theorem kM_apply1 (a b c f : ℂ) (x y : Fin 2 → ℂ) :
    kM a b c f x y 1 = b * (x 0 * y 0) - a * (x 0 * y 1 + x 1 * y 0) - c * (x 1 * y 1) := by
  simp [kM, ofTable2_apply, kT]; ring

@[simp] theorem kernelModel_apply0 (t : KernelType) (x y : Fin 2 → ℂ) :
    kernelModel t x y 0 = match t with
      | .N => 0 | .A => 0 | .D => x 0 * y 0 | .E => x 1 * y 1 := by
  cases t <;> simp [kernelModel, ofTable2_apply, kernelTable]

@[simp] theorem kernelModel_apply1 (t : KernelType) (x y : Fin 2 → ℂ) :
    kernelModel t x y 1 = match t with
      | .N => 0 | .A => x 0 * y 0 | .D => -(x 0 * y 1 + x 1 * y 0) | .E => x 0 * y 0 := by
  cases t <;> simp [kernelModel, ofTable2_apply, kernelTable] <;> ring

/-- The linear map sending `e₂ ↦ u`, `e₃ ↦ v`. -/
def mk2 (u v : Fin 2 → ℂ) : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) := E2.constr ℂ ![u, v]

@[simp] theorem mk2_apply0 (u v x : Fin 2 → ℂ) : mk2 u v x 0 = x 0 * u 0 + x 1 * v 0 := by
  simp [mk2, Basis.constr_apply, Fin.sum_univ_two]

@[simp] theorem mk2_apply1 (u v x : Fin 2 → ℂ) : mk2 u v x 1 = x 0 * u 1 + x 1 * v 1 := by
  simp [mk2, Basis.constr_apply, Fin.sum_univ_two]

theorem mk2_bijective {u v : Fin 2 → ℂ} (hd : u 0 * v 1 - u 1 * v 0 ≠ 0) :
    Function.Bijective (mk2 u v) := by
  have hinj : Function.Injective (mk2 u v) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have h0 := congrFun hx 0
    have h1 := congrFun hx 1
    simp only [mk2_apply0, mk2_apply1, Pi.zero_apply] at h0 h1
    have e0 : x 0 * (u 0 * v 1 - u 1 * v 0) = 0 := by linear_combination v 1 * h0 - v 0 * h1
    have e1 : x 1 * (u 0 * v 1 - u 1 * v 0) = 0 := by linear_combination u 0 * h1 - u 1 * h0
    have := (mul_eq_zero.1 e0).resolve_right hd
    have := (mul_eq_zero.1 e1).resolve_right hd
    rw [vec2_ext]; simp_all
  exact ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩

/-- An isomorphism criterion on `ℂ²`: it suffices to check the products of `e₂, e₃`. -/
theorem iso2 {m₁ m₂ : Mult (Fin 2 → ℂ)} (u v : Fin 2 → ℂ) (hd : u 0 * v 1 - u 1 * v 0 ≠ 0)
    (h : ∀ i j, mk2 u v (m₁ (E2 i) (E2 j)) = m₂ (mk2 u v (E2 i)) (mk2 u v (E2 j))) :
    Isomorphic m₁ m₂ := by
  refine ⟨LinearEquiv.ofBijective (mk2 u v) (mk2_bijective hd), fun x y => ?_⟩
  have : m₁.compr₂ (mk2 u v) = m₂.compl₁₂ (mk2 u v) (mk2 u v) := by
    refine LinearMap.ext_basis E2 E2 fun i j => ?_
    simpa using h i j
  have hxy := congrArg (fun F => F x y) this
  simpa using hxy

/-! ## Existence -/

theorem kernelModel_E2 (t : KernelType) (i j : Fin 2) :
    kernelModel t (E2 i) (E2 j) = kernelTable t i j := ofTable2_basis _ i j

/-- Every `kM a 0 c f` is isomorphic to one of `N, A, D, E`. -/
theorem exists_kernel_b0 (a c f : ℂ) : ∃ t, Isomorphic (kernelModel t) (kM a 0 c f) := by
  by_cases ha : a = 0
  · subst ha
    by_cases hc : c = 0
    · subst hc
      by_cases hf : f = 0
      · subst hf
        refine ⟨.N, iso2 (E2 0) (E2 1) (by simp) fun i j => ?_⟩
        fin_cases i <;> fin_cases j <;> refine vec2_ext.2 ⟨?_, ?_⟩ <;> simp
      · -- `A`: `e₂ ↦ e₃`, `e₃ ↦ f e₂`
        refine ⟨.A, iso2 ![0, 1] ![f, 0] (by simpa using hf) fun i j => ?_⟩
        fin_cases i <;> fin_cases j <;> refine vec2_ext.2 ⟨?_, ?_⟩ <;> simp
    · -- `D`: `e₂ ↦ -(e₃ - f/(3c) e₂)/c`, `e₃ ↦ e₂`
      refine ⟨.D, iso2 ![f / (3 * c ^ 2), -1 / c] ![1, 0] (by simp; exact hc) fun i j => ?_⟩
      fin_cases i <;> fin_cases j <;> refine vec2_ext.2 ⟨?_, ?_⟩ <;> simp <;> field_simp <;> ring
  · by_cases hα : a * f - 3 * c ^ 2 / 4 = 0
    · -- `D`: `e₂ ↦ e₂/a`, `e₃ ↦ e₃ - c/(2a) e₂`
      have hf : f = 3 * c ^ 2 / (4 * a) := by field_simp; linear_combination 4 * hα
      subst hf
      refine ⟨.D, iso2 ![1 / a, 0] ![-c / (2 * a), 1] (by simpa using ha) fun i j => ?_⟩
      fin_cases i <;> fin_cases j <;> refine vec2_ext.2 ⟨?_, ?_⟩ <;> simp <;> field_simp <;> ring
    · obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (a * f - 3 * c ^ 2 / 4) two_pos
      have hr0 : r ≠ 0 := by rintro rfl; exact hα (by rw [← hr]; ring)
      -- `E`: `e₂ ↦ (u + y)/2`, `e₃ ↦ (u - y)/2`, `u = e₂/a`, `y = (e₃ - c/(2a) e₂)/r`
      have hf : f = (r ^ 2 + 3 * c ^ 2 / 4) / a := by rw [eq_div_iff ha]; linear_combination -hr
      subst hf
      refine ⟨.E, iso2 ![(1 / a - c / (2 * a * r)) / 2, 1 / (2 * r)]
        ![(1 / a + c / (2 * a * r)) / 2, -1 / (2 * r)] ?_ fun i j => ?_⟩
      · have hd : ((1 / a - c / (2 * a * r)) / 2) * (-1 / (2 * r)) - 1 / (2 * r) *
            ((1 / a + c / (2 * a * r)) / 2) = -1 / (2 * a * r) := by field_simp; ring
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        rw [hd]; simp [ha, hr0]
      · fin_cases i <;> fin_cases j <;> refine vec2_ext.2 ⟨?_, ?_⟩ <;> simp <;> field_simp <;> ring

/-- The basis change `e₂ ↦ s e₂ + e₃`, `e₃ ↦ e₂` for a root `s` of `b s³ - 3a s² - 3c s - f`. -/
theorem kM_change (a b c f s : ℂ) (hs : b * s ^ 3 - 3 * a * s ^ 2 - 3 * c * s - f = 0) :
    Isomorphic (kM (b * s ^ 2 - 2 * a * s - c) 0 (s * b - a) b) (kM a b c f) := by
  refine iso2 ![s, 1] ![1, 0] (by simp) fun i j => ?_
  fin_cases i <;> fin_cases j <;> refine vec2_ext.2 ⟨?_, ?_⟩ <;> simp <;>
    first | ring1 | linear_combination hs | linear_combination -hs

/-- Every commutative traceless table `kM a b c f` is isomorphic to one of `N, A, D, E`. -/
theorem exists_kernel (a b c f : ℂ) : ∃ t, Isomorphic (kernelModel t) (kM a b c f) := by
  by_cases hb : b = 0
  · subst hb; exact exists_kernel_b0 a c f
  · let p : Polynomial ℂ := Polynomial.C b * Polynomial.X ^ 3 + Polynomial.C (-3 * a) *
      Polynomial.X ^ 2 + Polynomial.C (-3 * c) * Polynomial.X + Polynomial.C (-f)
    have hp : 0 < p.degree := by rw [Polynomial.degree_cubic hb]; norm_num
    obtain ⟨s, hs⟩ := Complex.exists_root hp
    have hs' : b * s ^ 3 - 3 * a * s ^ 2 - 3 * c * s - f = 0 := by
      simp only [p, Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X] at hs
      linear_combination hs
    obtain ⟨t, ht⟩ := exists_kernel_b0 (b * s ^ 2 - 2 * a * s - c) (s * b - a) b
    exact ⟨t, ht.trans (kM_change a b c f s hs')⟩

/-! ## Uniqueness -/

section Invariants

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- A nonzero idempotent. -/
def HasIdem (m : Mult V) : Prop := ∃ x, x ≠ 0 ∧ m x x = x

/-- A nonzero `x` with `x² = 0`. -/
def HasNil (m : Mult V) : Prop := ∃ x, x ≠ 0 ∧ m x x = 0

/-- The zero multiplication. -/
def IsZeroMult (m : Mult V) : Prop := ∀ x y, m x y = 0

theorem Isomorphic.hasIdem {m : Mult V} {m' : Mult W} (h : Isomorphic m m') :
    HasIdem m → HasIdem m' := by
  obtain ⟨g, hg⟩ := h
  rintro ⟨x, hx, hxx⟩
  refine ⟨g x, by simpa using hx, ?_⟩
  have := hg x x
  simp only [LinearEquiv.coe_coe] at this
  rw [← this, hxx]

theorem Isomorphic.hasNil {m : Mult V} {m' : Mult W} (h : Isomorphic m m') :
    HasNil m → HasNil m' := by
  obtain ⟨g, hg⟩ := h
  rintro ⟨x, hx, hxx⟩
  refine ⟨g x, by simpa using hx, ?_⟩
  have := hg x x
  simp only [LinearEquiv.coe_coe] at this
  rw [← this, hxx, map_zero]

theorem Isomorphic.isZeroMult {m : Mult V} {m' : Mult W} (h : Isomorphic m m') :
    IsZeroMult m → IsZeroMult m' := by
  obtain ⟨g, hg⟩ := h
  intro hz x y
  obtain ⟨x, rfl⟩ := g.surjective x
  obtain ⟨y, rfl⟩ := g.surjective y
  have := hg x y
  simp only [LinearEquiv.coe_coe] at this
  rw [← this, hz, map_zero]

end Invariants

theorem kernel_isZeroMult_iff (t : KernelType) : IsZeroMult (kernelModel t) ↔ t = .N := by
  constructor
  · intro h
    have := congrFun (h (E2 0) (E2 0))
    have h0 := this 0
    have h1 := this 1
    cases t <;> simp at h0 h1 ⊢
  · rintro rfl x y
    rw [vec2_ext]; simp

theorem kernel_hasIdem_iff (t : KernelType) : HasIdem (kernelModel t) ↔ t = .D ∨ t = .E := by
  constructor
  · rintro ⟨x, hx, hxx⟩
    rw [vec2_ext] at hxx
    simp at hxx
    cases t <;> simp at hxx ⊢
    all_goals exact hx (vec2_ext.2 (by simp; grind))
  · rintro (rfl | rfl)
    · exact ⟨E2 0, by simp [vec2_ext], by rw [vec2_ext]; simp⟩
    · exact ⟨E2 0 + E2 1, by simp [vec2_ext], by rw [vec2_ext]; simp⟩

theorem kernel_hasNil_iff (t : KernelType) : HasNil (kernelModel t) ↔ t ≠ .E := by
  constructor
  · rintro ⟨x, hx, hxx⟩ rfl
    rw [vec2_ext] at hxx
    simp at hxx
    apply hx; rw [vec2_ext]; simp [hxx]
  · intro ht
    refine ⟨E2 1, by simp [vec2_ext], ?_⟩
    rw [vec2_ext]
    cases t <;> simp at ht ⊢

/-- `N, A, D, E` are pairwise non-isomorphic. -/
theorem kernelModel_iso_eq {t t' : KernelType} (h : Isomorphic (kernelModel t) (kernelModel t')) :
    t = t' := by
  have hz := (kernel_isZeroMult_iff t).symm.trans
    (Iff.intro h.isZeroMult h.symm.isZeroMult |>.trans (kernel_isZeroMult_iff t'))
  have hi := (kernel_hasIdem_iff t).symm.trans
    (Iff.intro h.hasIdem h.symm.hasIdem |>.trans (kernel_hasIdem_iff t'))
  have hn := (kernel_hasNil_iff t).symm.trans
    (Iff.intro h.hasNil h.symm.hasNil |>.trans (kernel_hasNil_iff t'))
  cases t <;> cases t' <;> simp at hz hi hn ⊢

/-! ## Lemma 3 for abstract traceless commutative algebras -/

section Abstract

variable {U : Type*} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]

/-- **[EK, Lemma 3]**, general form: a `2`-dimensional commutative algebra with
`tr(L_x) + tr(R_x) = 0` for all `x` is isomorphic to exactly one of `N, A, D, E`. -/
theorem lemma3_traceless (μ : Mult U) (hdim : finrank ℂ U = 2) (hc : IsCommutative μ)
    (htr : ∀ x, LinearMap.trace ℂ U (μ x) + LinearMap.trace ℂ U (μ.flip x) = 0) :
    ∃! t : KernelType, Isomorphic μ (kernelModel t) := by
  let b : Basis (Fin 2) ℂ U := Module.finBasisOfFinrankEq ℂ U hdim
  let ψ : U ≃ₗ[ℂ] (Fin 2 → ℂ) := b.equivFun
  let P : Fin 2 → Fin 2 → (Fin 2 → ℂ) := fun i j => ψ (μ (b i) (b j))
  -- transport to `ℂ²`
  have hiso : Isomorphic μ (ofTable2 P) := by
    refine ⟨ψ, fun x y => ?_⟩
    have : μ.compr₂ (ψ : U →ₗ[ℂ] (Fin 2 → ℂ)) =
        (ofTable2 P).compl₁₂ (ψ : U →ₗ[ℂ] (Fin 2 → ℂ)) (ψ : U →ₗ[ℂ] (Fin 2 → ℂ)) := by
      refine LinearMap.ext_basis b b fun i j => ?_
      simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearEquiv.coe_coe]
      have hi : ψ (b i) = E2 i := by ext k; simp [ψ, Basis.equivFun_self, Pi.single_apply, eq_comm]
      have hj : ψ (b j) = E2 j := by ext k; simp [ψ, Basis.equivFun_self, Pi.single_apply, eq_comm]
      rw [hi, hj, ofTable2_basis]
    exact congrArg (fun F => F x y) this
  -- traces
  have htr' : ∀ i, (P i 0) 0 + (P i 1) 1 = 0 := by
    intro i
    have h := htr (b i)
    have hflip : μ.flip (b i) = μ (b i) := LinearMap.ext fun y => hc y (b i)
    rw [hflip, ← two_mul, LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace_fin_two] at h
    simp only [LinearMap.toMatrix_apply] at h
    have : (P i 0) 0 + (P i 1) 1 = b.repr (μ (b i) (b 0)) 0 + b.repr (μ (b i) (b 1)) 1 := rfl
    rw [this]
    linear_combination (1 / 2 : ℂ) * h
  have hsym : P 1 0 = P 0 1 := by simp only [P]; rw [hc]
  have hP : P = kT (P 0 0 0) (P 0 0 1) (P 0 1 0) (P 1 1 0) := by
    have h0 := htr' 0
    have h1 := htr' 1
    funext i j k
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [kT]
    · linear_combination h0
    · rw [hsym]
    · rw [hsym]; linear_combination h0
    · linear_combination h1 + 0 * h0 - (congrFun hsym 0)
  obtain ⟨t, ht⟩ := exists_kernel (P 0 0 0) (P 0 0 1) (P 0 1 0) (P 1 1 0)
  refine ⟨t, ?_, fun t' ht' => ?_⟩
  · rw [hP] at hiso
    exact hiso.trans ht.symm
  · exact kernelModel_iso_eq ((ht'.symm.trans hiso).trans (by rw [hP] at *; exact ht.symm))

end Abstract

/-- **[EK, Lemma 3]**, proved: the canonical non-unital kernel of a `3`-dimensional unital
commutative algebra is isomorphic to exactly one of `N, A, D, E`. -/
theorem ekLemma3 : EKLemma3.{u} := by
  intro W _ _ _ m e h6 hdim he hc
  refine lemma3_traceless (mu m e h6) (finrank_canonComp hdim h6) ?_ (mu_traceless he h6)
  intro x y
  rw [mu_apply, mu_apply, hc]

end UnitalAlgebras3
