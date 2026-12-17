import UnitalAlgebras3.Section1_1
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.NormNum

/-!
# Section 1.2 of *Classification of 3-dimensional unital algebras*: the canonical non-unital kernel

Formalization of Section 1.2 of the paper by M. Eraliyeva and I. Kaygorodov.

* `τ(x) := tr(L_x) + tr(R_x)` (`tau`): a linear form, `τ(e₁) = 6` (`tau_unit`), invariant under
  isomorphisms (`tau_iso`);
* `tr(L_x) + tr(R_x) = 2 tr(L°_x)` (`tau_eq_two_trace_symm`), hence `V(𝔄) := ker τ` coincides with
  `V(𝔄⁺)` (`canonComp_symm`);
* for `x, y ∈ V(𝔄)`: `xy = φ(x,y)e₁ + μ(x,y)` with `φ(x,y) ∈ ℂ`, `μ(x,y) ∈ V(𝔄)`, uniquely
  (`mul_eq_phi_smul_add_mu`, `phi_mu_unique`); `(V(𝔄), μ)` is 2-dimensional (`finrank_canonComp`);
* `tr(μ(x,·)) + tr(μ(·,x)) = 0` (`mu_traceless`); the symmetrization of `μ` is the canonical
  non-unital kernel of `𝔄⁺` (`symm_mu`);
* the traceless commutative algebras `N, A, D, E` (`kernelModel`); [EK, Lemma 3] (cited in the paper, proved in `Lemma3.lean` as
  `ekLemma3`) enters as
  the explicit hypothesis `EKLemma3`; the type is well defined (`type_existsUnique`) and is an
  isomorphism invariant (`type_invariant`);
* the skew-symmetric part of `μ` is determined by the `V(𝔄)`-component of `ξ = ½[e₂,e₃]`
  (`mu_skew`).

As in the paper, `𝔄` is a 3-dimensional unital algebra with unit `e₁` (here `e`).
-/

noncomputable section

namespace UnitalAlgebras3

open Module

section Kernel

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-! ## The linear form `τ` -/

/-- `τ(x) := tr(L_x) + tr(R_x)`, where `L_x : y ↦ xy` and `R_x : y ↦ yx`. -/
def tau (m : Mult V) : V →ₗ[ℂ] ℂ :=
  LinearMap.trace ℂ V ∘ₗ m + LinearMap.trace ℂ V ∘ₗ m.flip

theorem tau_apply (m : Mult V) (x : V) :
    tau m x = LinearMap.trace ℂ V (m x) + LinearMap.trace ℂ V (m.flip x) := rfl

/-- `τ(e₁) = 6`. -/
theorem tau_unit [FiniteDimensional ℂ V] {m : Mult V} {e : V} (hdim : finrank ℂ V = 3) (he : IsUnitOf m e) :
    tau m e = 6 := by
  have h1 : m e = LinearMap.id := LinearMap.ext fun y => (he y).1
  have h2 : m.flip e = LinearMap.id := LinearMap.ext fun y => (he y).2
  rw [tau_apply, h1, h2, LinearMap.trace_id, hdim]
  norm_num

/-- An isomorphism `ψ : 𝔄 → 𝔅` satisfies `τ_𝔅(ψ(x)) = τ_𝔄(x)`. -/
theorem tau_iso {m : Mult V} {m' : Mult W} (ψ : V ≃ₗ[ℂ] W) (hψ : IsMultiplicative m m' ψ)
    (x : V) : tau m' (ψ x) = tau m x := by
  have h1 : m' (ψ x) = ψ.conj (m x) := by
    ext y
    have := hψ x (ψ.symm y)
    simp only [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at this
    simp [LinearEquiv.conj_apply, this]
  have h2 : m'.flip (ψ x) = ψ.conj (m.flip x) := by
    ext y
    have := hψ (ψ.symm y) x
    simp only [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at this
    simp [LinearEquiv.conj_apply, this]
  rw [tau_apply, tau_apply, h1, h2, LinearMap.trace_conj', LinearMap.trace_conj']

theorem symm_apply_eq (m : Mult V) (x : V) : symm m x = (1 / 2 : ℂ) • (m x + m.flip x) := by
  ext y; simp

theorem symm_flip_apply_eq (m : Mult V) (x : V) :
    (symm m).flip x = (1 / 2 : ℂ) • (m x + m.flip x) := by
  ext y; simp [add_comm]

/-- `tr(L_x) + tr(R_x) = 2 tr(L°_x)`, where `L°_x` is the multiplication operator of `𝔄⁺`. -/
theorem tau_eq_two_trace_symm (m : Mult V) (x : V) :
    tau m x = 2 * LinearMap.trace ℂ V (symm m x) := by
  rw [tau_apply, symm_apply_eq, map_smul, map_add, smul_eq_mul]
  ring

/-- `τ_{𝔄⁺} = τ_𝔄`. -/
theorem tau_symm (m : Mult V) : tau (symm m) = tau m := by
  ext x
  rw [tau_apply, symm_apply_eq, symm_flip_apply_eq, tau_apply, map_smul, map_add, smul_eq_mul]
  ring

/-! ## The canonical complement `V(𝔄) = ker τ` -/

/-- `V(𝔄) := ker τ`. -/
def canonComp (m : Mult V) : Submodule ℂ V := LinearMap.ker (tau m)

/-- `V(𝔄)` coincides with the canonical complement `V(𝔄⁺)`. -/
theorem canonComp_symm (m : Mult V) : canonComp (symm m) = canonComp m := by
  rw [canonComp, canonComp, tau_symm]

/-- `V(𝔄)` is 2-dimensional. -/
theorem finrank_canonComp [FiniteDimensional ℂ V] {m : Mult V} {e : V} (hdim : finrank ℂ V = 3) (h6 : tau m e = 6) :
    finrank ℂ (canonComp m) = 2 := by
  have hsurj : Function.Surjective (tau m) := fun c =>
    ⟨(c / 6) • e, by rw [map_smul, h6, smul_eq_mul]; field_simp⟩
  have h := LinearMap.finrank_range_add_finrank_ker (tau m)
  rw [LinearMap.range_eq_top.2 hsurj, finrank_top, finrank_self, hdim] at h
  rw [canonComp]
  omega

/-! ## The decomposition `xy = φ(x,y)e₁ + μ(x,y)` -/

/-- The projection `z ↦ z - (τ(z)/6) e₁` of `𝔄 = ℂe₁ ⊕ V(𝔄)` onto `V(𝔄)`. -/
def proj (m : Mult V) (e : V) (h6 : tau m e = 6) : V →ₗ[ℂ] canonComp m :=
  LinearMap.codRestrict (canonComp m)
    (LinearMap.id - ((1 / 6 : ℂ) • tau m).smulRight e) (by
      intro z
      rw [canonComp, LinearMap.mem_ker]
      simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smulRight_apply,
        LinearMap.smul_apply, map_sub, map_smul, h6, smul_eq_mul]
      ring)

theorem proj_apply (m : Mult V) (e : V) (h6 : tau m e = 6) (z : V) :
    (proj m e h6 z : V) = z - ((1 / 6 : ℂ) * tau m z) • e := by
  simp [proj]

/-- `φ(x, y) ∈ ℂ`: the `e₁`-component of `xy`, `x, y ∈ V(𝔄)`. -/
def phi (m : Mult V) : canonComp m →ₗ[ℂ] canonComp m →ₗ[ℂ] ℂ :=
  (m.domRestrict₁₂ (canonComp m) (canonComp m)).compr₂ ((1 / 6 : ℂ) • tau m)

/-- `μ(x, y) ∈ V(𝔄)`: the `V(𝔄)`-component of `xy`, `x, y ∈ V(𝔄)`; `(V(𝔄), μ)` is the canonical
non-unital kernel of `𝔄`. -/
def mu (m : Mult V) (e : V) (h6 : tau m e = 6) : Mult (canonComp m) :=
  (m.domRestrict₁₂ (canonComp m) (canonComp m)).compr₂ (proj m e h6)

theorem phi_apply (m : Mult V) (x y : canonComp m) :
    phi m x y = (1 / 6 : ℂ) * tau m (m x y) := rfl

theorem mu_apply (m : Mult V) (e : V) (h6 : tau m e = 6) (x y : canonComp m) :
    mu m e h6 x y = proj m e h6 (m x y) := rfl

/-- For `x, y ∈ V(𝔄)`: `xy = φ(x,y)e₁ + μ(x,y)`. -/
theorem mul_eq_phi_smul_add_mu (m : Mult V) (e : V) (h6 : tau m e = 6) (x y : canonComp m) :
    m x y = phi m x y • e + (mu m e h6 x y : V) := by
  rw [mu_apply, proj_apply, phi_apply]
  abel

/-- The decomposition `xy = φ(x,y)e₁ + μ(x,y)`, `φ(x,y) ∈ ℂ`, `μ(x,y) ∈ V(𝔄)`, is unique. -/
theorem phi_mu_unique (m : Mult V) (e : V) (h6 : tau m e = 6) (x y : canonComp m) (c : ℂ)
    (v : canonComp m) (h : m x y = c • e + (v : V)) : c = phi m x y ∧ v = mu m e h6 x y := by
  have hv : tau m (v : V) = 0 := v.2
  have hc : c = phi m x y := by
    rw [phi_apply, h, map_add, map_smul, h6, hv, smul_eq_mul]
    ring
  refine ⟨hc, Subtype.ext ?_⟩
  have := mul_eq_phi_smul_add_mu m e h6 x y
  rw [← hc, h] at this
  exact add_left_cancel this

/-! ## `μ` is traceless -/

/-- `tr(F) = tr(π ∘ F|_{V(𝔄)}) + τ(F e₁)/6` for every linear `F : 𝔄 → 𝔄`. -/
theorem trace_eq_trace_proj [FiniteDimensional ℂ V] (m : Mult V) (e : V) (h6 : tau m e = 6) (F : V →ₗ[ℂ] V) :
    LinearMap.trace ℂ V F =
      LinearMap.trace ℂ (canonComp m) (proj m e h6 ∘ₗ F ∘ₗ (canonComp m).subtype) +
        (1 / 6 : ℂ) * tau m (F e) := by
  have hid : (LinearMap.id : V →ₗ[ℂ] V) =
      (canonComp m).subtype ∘ₗ proj m e h6 + ((1 / 6 : ℂ) • tau m).smulRight e := by
    ext z
    simp only [LinearMap.id_apply, LinearMap.add_apply, LinearMap.comp_apply,
      Submodule.coe_subtype, proj_apply, LinearMap.smulRight_apply, LinearMap.smul_apply,
      smul_eq_mul]
    abel
  have hF : F ∘ₗ ((1 / 6 : ℂ) • tau m).smulRight e = ((1 / 6 : ℂ) • tau m).smulRight (F e) := by
    ext z; simp
  calc LinearMap.trace ℂ V F = LinearMap.trace ℂ V (F ∘ₗ LinearMap.id) := by
        rw [LinearMap.comp_id]
    _ = LinearMap.trace ℂ V ((F ∘ₗ (canonComp m).subtype) ∘ₗ proj m e h6) +
          LinearMap.trace ℂ V (F ∘ₗ ((1 / 6 : ℂ) • tau m).smulRight e) := by
        rw [hid, LinearMap.comp_add, map_add, LinearMap.comp_assoc]
    _ = _ := by
        rw [LinearMap.trace_comp_comm', hF, LinearMap.trace_smulRight, LinearMap.smul_apply,
          smul_eq_mul]

/-- The canonical non-unital kernel satisfies `tr(μ(x,·)) + tr(μ(·,x)) = 0` for all `x ∈ V(𝔄)`. -/
theorem mu_traceless [FiniteDimensional ℂ V] {m : Mult V} {e : V} (he : IsUnitOf m e) (h6 : tau m e = 6)
    (x : canonComp m) :
    LinearMap.trace ℂ (canonComp m) (mu m e h6 x) +
      LinearMap.trace ℂ (canonComp m) ((mu m e h6).flip x) = 0 := by
  have hx : tau m (x : V) = 0 := x.2
  have hL : mu m e h6 x = proj m e h6 ∘ₗ m x ∘ₗ (canonComp m).subtype := rfl
  have hR : (mu m e h6).flip x = proj m e h6 ∘ₗ m.flip x ∘ₗ (canonComp m).subtype := rfl
  have h1 := trace_eq_trace_proj m e h6 (m x)
  have h2 := trace_eq_trace_proj m e h6 (m.flip x)
  rw [(he (x : V)).2] at h1
  rw [LinearMap.flip_apply, (he (x : V)).1] at h2
  rw [hL, hR]
  have h3 : tau m (x : V) = LinearMap.trace ℂ V (m x) + LinearMap.trace ℂ V (m.flip x) := rfl
  rw [hx] at h3 h1 h2
  linear_combination -h1 - h2 - h3

/-- The symmetrization of the canonical non-unital kernel of `𝔄` is the canonical non-unital
kernel of `𝔄⁺` (on the same subspace `V(𝔄) = V(𝔄⁺)`). -/
theorem symm_mu (m : Mult V) (e : V) (h6 : tau m e = 6) (x y : canonComp m) :
    (symm (mu m e h6) x y : V) =
      (mu (symm m) e (by rw [tau_symm]; exact h6)
        ⟨x, (canonComp_symm m).symm ▸ x.2⟩ ⟨y, (canonComp_symm m).symm ▸ y.2⟩ : V) := by
  simp only [symm_apply, mu_apply, Submodule.coe_smul, Submodule.coe_add, proj_apply,
    tau_symm, map_smul, map_add]

/-! ## The four traceless commutative algebras `N, A, D, E` -/

/-- The standard basis `e₂, e₃` of `ℂ²`. -/
abbrev E2 : Basis (Fin 2) ℂ (Fin 2 → ℂ) := Pi.basisFun ℂ (Fin 2)

/-- The multiplication on `ℂ²` with the table `e_ie_j = T i j` in the basis `e₂, e₃`. -/
def ofTable2 (T : Fin 2 → Fin 2 → (Fin 2 → ℂ)) : Mult (Fin 2 → ℂ) :=
  E2.constr ℂ fun i => E2.constr ℂ fun j => T i j

@[simp] theorem ofTable2_basis (T : Fin 2 → Fin 2 → (Fin 2 → ℂ)) (i j : Fin 2) :
    ofTable2 T (E2 i) (E2 j) = T i j := by
  simp [ofTable2]

/-- The types of the canonical non-unital kernel. -/
inductive KernelType
  | N
  | A
  | D
  | E
  deriving DecidableEq

/-- `N`: all products are zero; `A`: `e₂e₂ = e₃`; `D`: `e₂e₂ = e₂`, `e₂e₃ = -e₃`;
`E`: `e₂e₂ = e₃`, `e₃e₃ = e₂`. -/
def kernelTable : KernelType → Fin 2 → Fin 2 → (Fin 2 → ℂ)
  | .N => ![![0, 0], ![0, 0]]
  | .A => ![![E2 1, 0], ![0, 0]]
  | .D => ![![E2 0, -E2 1], ![-E2 1, 0]]
  | .E => ![![E2 1, 0], ![0, E2 0]]

/-- The algebras `N, A, D, E`. -/
def kernelModel (t : KernelType) : Mult (Fin 2 → ℂ) := ofTable2 (kernelTable t)

theorem kernelModel_flip (t : KernelType) : (kernelModel t).flip = kernelModel t := by
  refine LinearMap.ext_basis E2 E2 fun i j => ?_
  rw [LinearMap.flip_apply, kernelModel, ofTable2_basis, ofTable2_basis]
  cases t <;> fin_cases i <;> fin_cases j <;> rfl

/-- `N, A, D, E` are commutative. -/
theorem kernelModel_isCommutative (t : KernelType) : IsCommutative (kernelModel t) := by
  intro x y
  conv_rhs => rw [← LinearMap.flip_apply (kernelModel t), kernelModel_flip]

theorem kernelModel_trace_basis (t : KernelType) (i : Fin 2) :
    LinearMap.trace ℂ (Fin 2 → ℂ) (kernelModel t (E2 i)) = 0 := by
  rw [LinearMap.trace_eq_matrix_trace ℂ E2, Matrix.trace, Fin.sum_univ_two]
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, kernelModel, ofTable2_basis,
    Pi.basisFun_repr]
  cases t <;> fin_cases i <;> simp [kernelTable]

/-- `N, A, D, E` are traceless: `tr(L_x) + tr(R_x) = 0`. -/
theorem kernelModel_traceless (t : KernelType) (x : Fin 2 → ℂ) :
    LinearMap.trace ℂ (Fin 2 → ℂ) (kernelModel t x) +
      LinearMap.trace ℂ (Fin 2 → ℂ) ((kernelModel t).flip x) = 0 := by
  have h : LinearMap.trace ℂ (Fin 2 → ℂ) ∘ₗ kernelModel t = 0 :=
    E2.ext fun i => by
      rw [LinearMap.comp_apply, kernelModel_trace_basis, LinearMap.zero_apply]
  have hx : LinearMap.trace ℂ (Fin 2 → ℂ) (kernelModel t x) = 0 := by
    rw [← LinearMap.comp_apply, h, LinearMap.zero_apply]
  rw [kernelModel_flip, hx, add_zero]

/-! ## The type of `𝔄` -/

/-- **[EK, Lemma 3]** (cited in the paper; proved in `Lemma3.lean` as `ekLemma3`): the canonical non-unital kernel of
a 3-dimensional unital commutative algebra is isomorphic to exactly one of `N, A, D, E`. -/
def EKLemma3 : Prop :=
  ∀ (W : Type*) [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] (m : Mult W) (e : W)
    (h6 : tau m e = 6), finrank ℂ W = 3 → IsUnitOf m e → IsCommutative m →
    ∃! t : KernelType, Isomorphic (mu m e h6) (kernelModel t)

/-- `τ_{𝔄⁺}(e₁) = 6`. -/
theorem tau_symm_unit [FiniteDimensional ℂ V] {m : Mult V} {e : V} (hdim : finrank ℂ V = 3) (he : IsUnitOf m e) :
    tau (symm m) e = 6 := by
  rw [tau_symm]; exact tau_unit hdim he

/-- `𝔄` has the canonical non-unital kernel of type `t`: the canonical non-unital kernel of `𝔄⁺`
is isomorphic to `t ∈ {N, A, D, E}`. -/
def HasType (m : Mult V) (e : V) (h6 : tau (symm m) e = 6) (t : KernelType) : Prop :=
  Isomorphic (mu (symm m) e h6) (kernelModel t)

/-- The type of `𝔄` is well defined (by [EK, Lemma 3]). -/
theorem type_existsUnique (lem3 : EKLemma3.{u}) {V : Type u} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {m : Mult V} {e : V} (hdim : finrank ℂ V = 3) (he : IsUnitOf m e) :
    ∃! t : KernelType, HasType m e (tau_symm_unit hdim he) t :=
  lem3 V (symm m) e (tau_symm_unit hdim he) hdim (symm_isUnitOf he) (symm_isCommutative m)

/-- An isomorphism of unital algebras induces an isomorphism of the canonical non-unital
kernels. -/
theorem mu_isomorphic {m : Mult V} {m' : Mult W} {e : V} {e' : W} (h6 : tau m e = 6)
    (h6' : tau m' e' = 6) (ψ : V ≃ₗ[ℂ] W) (hψ : IsMultiplicative m m' ψ) (hψe : ψ e = e') :
    Isomorphic (mu m e h6) (mu m' e' h6') := by
  have hmap : (canonComp m).map (ψ : V →ₗ[ℂ] W) = canonComp m' := by
    ext w
    rw [Submodule.map_equiv_eq_comap_symm, Submodule.mem_comap, canonComp, canonComp,
      LinearMap.mem_ker, LinearMap.mem_ker, LinearEquiv.coe_coe, ← tau_iso ψ hψ,
      LinearEquiv.apply_symm_apply]
  refine ⟨ψ.ofSubmodules _ _ hmap, fun x y => Subtype.ext ?_⟩
  simp only [LinearEquiv.coe_coe, LinearEquiv.ofSubmodules_apply, mu_apply, proj_apply]
  have := hψ x y
  simp only [LinearEquiv.coe_coe] at this
  rw [map_sub, map_smul, hψe, ← this, tau_iso ψ hψ]

/-- The type is an isomorphism invariant of `𝔄`. -/
theorem type_invariant (lem3 : EKLemma3.{u}) {V W : Type u} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    {m : Mult V} {m' : Mult W} {e : V} {e' : W} (hdim : finrank ℂ V = 3)
    (hdim' : finrank ℂ W = 3) (he : IsUnitOf m e) (he' : IsUnitOf m' e')
    (hiso : Isomorphic m m') {t t' : KernelType} (ht : HasType m e (tau_symm_unit hdim he) t)
    (ht' : HasType m' e' (tau_symm_unit hdim' he') t') : t = t' := by
  obtain ⟨ψ, hψ⟩ := hiso
  have hψe : ψ e = e' :=
    IsIso.map_unit (g := (ψ : V →ₗ[ℂ] W)) ⟨ψ.bijective, hψ⟩ he he'
  have hψs : IsMultiplicative (symm m) (symm m') ψ := by
    intro x y
    simp only [symm_apply, map_smul, map_add]
    rw [hψ x y, hψ y x]
  have hk := mu_isomorphic (tau_symm_unit hdim he) (tau_symm_unit hdim' he') ψ hψs hψe
  obtain ⟨t₀, -, huniq⟩ := type_existsUnique lem3 hdim' he'
  have h1 : t = t₀ := huniq t (hk.symm.trans ht)
  have h2 : t' = t₀ := huniq t' ht'
  rw [h1, h2]

/-! ## The skew-symmetric part of `μ` -/

/-- The skew-symmetric part of `μ` is determined by the `V(𝔄)`-component of
`ξ = ½[e₂, e₃]`, where `e₂, e₃` is a basis of `V(𝔄)`:
`μ(x,y) - μ(y,x) = 2ω(x,y) π(ξ)`, `π` the projection onto `V(𝔄)` along `ℂe₁`. -/
theorem mu_skew {m : Mult V} (b : Basis (Fin 3) ℂ V) (he : IsUnitOf m (b 0))
    (h6 : tau m (b 0) = 6) (_hb1 : b 1 ∈ canonComp m) (_hb2 : b 2 ∈ canonComp m)
    (x y : canonComp m) :
    mu m (b 0) h6 x y - mu m (b 0) h6 y x =
      (2 * omega b (x : V) (y : V)) • proj m (b 0) h6 ((1 / 2 : ℂ) • bracket m (b 1) (b 2)) := by
  have hbr : bracket m (x : V) (y : V) =
      (2 * omega b (x : V) (y : V)) • ((1 / 2 : ℂ) • bracket m (b 1) (b 2)) := by
    have h := congrArg (fun M : Mult V => bracket M (x : V) (y : V)) (lemma2 m b he)
    rw [h]
    exact bracket_withXi (symm_isCommutative m) _ _ _
  rw [mu_apply, mu_apply, ← map_sub, ← map_smul, ← hbr, bracket_apply]

end Kernel

end UnitalAlgebras3
