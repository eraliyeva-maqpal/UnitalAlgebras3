import UnitalAlgebras3.Introduction
import UnitalAlgebras3.General
import UnitalAlgebras3.Lemma3
import UnitalAlgebras3.Theorem5Exist

/-!
# Unconditional versions of all statements that used a cited result

The cited results `Theorem5Existence` ([EK, Theorem 11], existence) and `EKLemma3`
([EK, Lemma 3]) are now theorems (`theorem5Existence`, `ekLemma3`). Every statement that had one
of them as a hypothesis is restated here without it, word for word otherwise, in the namespace
`UnitalAlgebras3.Final`.
-/

noncomputable section

universe u

namespace UnitalAlgebras3.Final

open Module UnitalAlgebras3

/-- **Introduction (A)**. -/
theorem intro_A_classification (V : Type u) [AddCommGroup V]
    [Module ℂ V] (m : Mult V) (hdim : finrank ℂ V = 3) (hu : IsUnital m) :
    ∃ X : MainAlg, Isomorphic m X.mult ∧ ∀ Y : MainAlg, Isomorphic m Y.mult ↔ X.Rel Y :=
  UnitalAlgebras3.intro_A_classification theorem5Existence V m hdim hu

/-- **Introduction (B)**: `T₂`. -/
theorem intro_B_T2 (V : Type u) [AddCommGroup V] [Module ℂ V]
    (m : Mult V) (hdim : finrank ℂ V = 3) (hu : IsUnital m) (ha : IsAssociative m)
    (hnc : ¬ IsCommutative m) : Isomorphic m (LinearMap.mul ℂ T2) :=
  UnitalAlgebras3.intro_B_T2 theorem5Existence V m hdim hu ha hnc

/-- **Introduction (B)**: semi-alternative. -/
theorem intro_B_semiAlternative (V : Type u) [AddCommGroup V]
    [Module ℂ V] (m : Mult V) (hdim : finrank ℂ V = 3) (hu : IsUnital m) :
    (IsSemiAlternative m ∧ ¬ IsAssociative m) ↔ Isomorphic m (MainAlg.a15 0 1).mult :=
  UnitalAlgebras3.intro_B_semiAlternative theorem5Existence V m hdim hu

/-- **Introduction (B)**: assosymmetric. -/
theorem intro_B_assosymmetric (V : Type u) [AddCommGroup V]
    [Module ℂ V] (m : Mult V) (hdim : finrank ℂ V = 3) (hu : IsUnital m) :
    (IsAssosymmetric m ∧ ¬ IsAssociative m) ↔ Isomorphic m (MainAlg.a15 0 1).mult :=
  UnitalAlgebras3.intro_B_assosymmetric theorem5Existence V m hdim hu

/-- **Introduction (B)**: flexible. -/
theorem intro_B_flexible (V : Type u) [AddCommGroup V]
    [Module ℂ V] (m : Mult V) (hdim : finrank ℂ V = 3) (hu : IsUnital m)
    (hnc : ¬ IsCommutative m) : IsFlexible m ↔ IsNoncommJordan m :=
  UnitalAlgebras3.intro_B_flexible theorem5Existence V m hdim hu hnc

/-- **Introduction (B)**: power-associative ⇒ Jordan-admissible. -/
theorem intro_B_powerAssociative (V : Type u) [AddCommGroup V]
    [Module ℂ V] (m : Mult V) (hdim : finrank ℂ V = 3) (hu : IsUnital m)
    (h : IsPowerAssociative m) : IsJordanAdmissible m :=
  UnitalAlgebras3.intro_B_powerAssociative theorem5Existence V m hdim hu h

/-- **Corollary 4**, first statement. -/
theorem corollary4_i (V : Type u) [AddCommGroup V] [Module ℂ V]
    (m : Mult V) (hdim : finrank ℂ V = 3) (hu : IsUnital m) :
    ∃ (A : Mult (Fin 3 → ℂ)) (ξ : Fin 3 → ℂ), InTheorem5List A ∧ Isomorphic (symm m) A ∧
      Isomorphic m (withXi E A ξ) :=
  UnitalAlgebras3.corollary4_i theorem5Existence V m hdim hu

/-- The type of `𝔄` is well defined. -/
theorem type_existsUnique {V : Type u} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {m : Mult V} {e : V} (hdim : finrank ℂ V = 3) (he : IsUnitOf m e) :
    ∃! t : KernelType, HasType m e (tau_symm_unit hdim he) t :=
  UnitalAlgebras3.type_existsUnique ekLemma3 hdim he

/-- The type is an isomorphism invariant. -/
theorem type_invariant {V W : Type u} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    {m : Mult V} {m' : Mult W} {e : V} {e' : W} (hdim : finrank ℂ V = 3)
    (hdim' : finrank ℂ W = 3) (he : IsUnitOf m e) (he' : IsUnitOf m' e')
    (hiso : Isomorphic m m') {t t' : KernelType} (ht : HasType m e (tau_symm_unit hdim he) t)
    (ht' : HasType m' e' (tau_symm_unit hdim' he') t') : t = t' :=
  UnitalAlgebras3.type_invariant ekLemma3 hdim hdim' he he' hiso ht ht'

/-- **Theorem 5** (= [EK, Theorem 11]), both statements. -/
theorem theorem5 :
    (∀ (W : Type u) [AddCommGroup W] [Module ℂ W] (m : Mult W), finrank ℂ W = 3 → IsUnital m →
      IsCommutative m → ∃ X : Thm5Alg, Isomorphic m X.mult) ∧
    ∀ X Y : Thm5Alg, Isomorphic X.mult Y.mult ↔ X.Rel Y :=
  UnitalAlgebras3.theorem5 theorem5Existence

/-- **Proposition 7**, existence. -/
theorem proposition7_existence {V : Type u} [AddCommGroup V]
    [Module ℂ V] [FiniteDimensional ℂ V] {m : Mult V} {e : V} (hdim : finrank ℂ V = 3)
    (he : IsUnitOf m e) (hN : HasType m e (tau_symm_unit hdim he) .N) :
    ∃ Y : PropN, Isomorphic m Y.mult :=
  UnitalAlgebras3.proposition7_existence theorem5Existence hdim he hN

/-- **Proposition 8**, existence. -/
theorem proposition8_existence {V : Type u} [AddCommGroup V]
    [Module ℂ V] [FiniteDimensional ℂ V] {m : Mult V} {e : V} (hdim : finrank ℂ V = 3)
    (he : IsUnitOf m e) (hA : HasType m e (tau_symm_unit hdim he) .A) :
    ∃ Y : PropA, Isomorphic m Y.mult :=
  UnitalAlgebras3.proposition8_existence theorem5Existence hdim he hA

/-- **Proposition 9**, existence. -/
theorem proposition9_existence {V : Type u} [AddCommGroup V]
    [Module ℂ V] [FiniteDimensional ℂ V] {m : Mult V} {e : V} (hdim : finrank ℂ V = 3)
    (he : IsUnitOf m e) (hD : HasType m e (tau_symm_unit hdim he) .D) :
    ∃ Y : PropD, Isomorphic m Y.mult :=
  UnitalAlgebras3.proposition9_existence theorem5Existence hdim he hD

/-- **Proposition 10**, existence. -/
theorem proposition10_existence {V : Type u} [AddCommGroup V]
    [Module ℂ V] [FiniteDimensional ℂ V] {m : Mult V} {e : V} (hdim : finrank ℂ V = 3)
    (he : IsUnitOf m e) (hE : HasType m e (tau_symm_unit hdim he) .E) :
    ∃ α β γ : ℂ, ∃ ξ : Fin 3 → ℂ, Isomorphic m (withXi E (A11 α β γ) ξ) :=
  UnitalAlgebras3.proposition10_existence theorem5Existence hdim he hE

/-- **Theorem 11** (Main Theorem), existence. -/
theorem mainTheorem_existence (V : Type u) [AddCommGroup V]
    [Module ℂ V] (m : Mult V) (hdim : finrank ℂ V = 3) (hu : IsUnital m) :
    ∃ X : MainAlg, Isomorphic m X.mult :=
  UnitalAlgebras3.mainTheorem_existence theorem5Existence V m hdim hu

/-- **Theorem 11** (Main Theorem), both parts. -/
theorem mainTheorem :
    (∀ (V : Type u) [AddCommGroup V] [Module ℂ V] (m : Mult V), finrank ℂ V = 3 → IsUnital m →
      ∃ X : MainAlg, Isomorphic m X.mult) ∧
    ∀ X Y : MainAlg, Isomorphic X.mult Y.mult ↔ X.Rel Y :=
  UnitalAlgebras3.mainTheorem theorem5Existence

/-- **Corollary 15**. -/
theorem corollary15 (V : Type u) [AddCommGroup V] [Module ℂ V]
    (m : Mult V) (hdim : finrank ℂ V = 3) (hu : IsUnital m) :
    IsAssociative m ↔ Isomorphic m MainAlg.a01.mult ∨ Isomorphic m MainAlg.a10.mult ∨
      Isomorphic m (MainAlg.a20 0 0).mult ∨ Isomorphic m (MainAlg.a23 0 1 0 0 0 0).mult ∨
      Isomorphic m (MainAlg.a05 1).mult :=
  UnitalAlgebras3.corollary15 theorem5Existence V m hdim hu

/-- **Corollary 15**, the noncommutative one. -/
theorem corollary15_noncomm (V : Type u) [AddCommGroup V]
    [Module ℂ V] (m : Mult V) (hdim : finrank ℂ V = 3) (hu : IsUnital m) (ha : IsAssociative m)
    (hnc : ¬ IsCommutative m) : Isomorphic m (MainAlg.a05 1).mult :=
  UnitalAlgebras3.corollary15_noncomm theorem5Existence V m hdim hu ha hnc

/-- **Corollary 16 (A)**. -/
theorem corollary16_A (V : Type u) [AddCommGroup V] [Module ℂ V]
    (m : Mult V) (hdim : finrank ℂ V = 3) (hu : IsUnital m) :
    (IsAssosymmetric m ↔ IsSemiAlternative m) ∧
      (IsSemiAlternative m ↔ IsAssociative m ∨ Isomorphic m (MainAlg.a15 0 1).mult) :=
  UnitalAlgebras3.corollary16_A theorem5Existence V m hdim hu

/-- **Corollary 17 (A)**. -/
theorem corollary17_A (V : Type u) [AddCommGroup V] [Module ℂ V]
    (m : Mult V) (hdim : finrank ℂ V = 3) (hu : IsUnital m) :
    IsFlexible m ↔ IsCommutative m ∨ Isomorphic m MainAlg.a03.mult ∨
      ∃ α : ℂ, Isomorphic m (MainAlg.a05 α).mult :=
  UnitalAlgebras3.corollary17_A theorem5Existence V m hdim hu

/-- **Corollary 17 (B)**, first statement. (For arbitrary flexible algebras of any dimension see
`popov_general`.) -/
theorem corollary17_B (V : Type u) [AddCommGroup V] [Module ℂ V]
    (m : Mult V) (hdim : finrank ℂ V = 3) (hu : IsUnital m) :
    IsNoncommJordan m ↔ IsFlexible m ∧ IsJordan (symm m) :=
  UnitalAlgebras3.corollary17_B theorem5Existence V m hdim hu

end UnitalAlgebras3.Final
