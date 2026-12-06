import Theorems.RobinsonJointConsistency.A
import Theorems.RobinsonJointConsistency.B

/-!
# Robinson's joint consistency theorem: A ↔ B (Euler)

The two statements are matched, not proved. The dictionary is:
* `IsSatisfiable T` (A) ↔ `HasModel T` (B): a structure for `L.sum E` is the same thing as an
  `L`-structure plus an `E`-structure (`sum_eq_reducts`).
* `T₁ ⊨ᵇ φ` (A, through `ModelType`) ↔ `Proves T₁ φ` (B, through triples of structures).
* The union theory is satisfiable (A) ↔ a triple of structures models `T₁` and `T₂` (B).
-/

universe u v

namespace TuriMath.RobinsonJointConsistency

open FirstOrder FirstOrder.Language

section Helpers

variable {L E : FirstOrder.Language.{u, v}} {M : Type*}

/-- Every structure for `L.sum E` is the sum of its two reducts. -/
theorem sum_eq_reducts (S : (L.sum E).Structure M) :
    S = @sumStructure L E M ((LHom.sumInl : L →ᴸ L.sum E).reduct M)
      ((LHom.sumInr : E →ᴸ L.sum E).reduct M) := by
  obtain ⟨f, r⟩ := S
  unfold sumStructure LHom.reduct
  congr
  · funext n x; cases x <;> rfl
  · funext n x; cases x <;> rfl

theorem model_sum_iff [Nonempty M] (S : (L.sum E).Structure M) (T : (L.sum E).Theory) :
    @Theory.Model _ M S T ↔
      @Theory.Model _ M (@sumStructure L E M ((LHom.sumInl : L →ᴸ L.sum E).reduct M)
        ((LHom.sumInr : E →ᴸ L.sum E).reduct M)) T := by
  rw [← sum_eq_reducts S]

theorem sat_iff (T : (L.sum E).Theory) : T.IsSatisfiable ↔ B.HasModel T := by
  constructor
  · rintro ⟨M⟩
    refine ⟨M, inferInstance, (LHom.sumInl : L →ᴸ L.sum E).reduct M,
      (LHom.sumInr : E →ᴸ L.sum E).reduct M, ?_⟩
    exact (model_sum_iff _ _).1 M.is_model
  · rintro ⟨M, hne, _, _, h⟩
    exact Theory.Model.isSatisfiable M

theorem proves_iff (T : (L.sum E).Theory) (φ : L.Sentence) :
    T ⊨ᵇ (LHom.sumInl : L →ᴸ L.sum E).onSentence φ ↔ B.Proves T φ := by
  rw [Theory.models_sentence_iff]
  constructor
  · intro h M _ _ _ hM
    have : M ⊨ (LHom.sumInl : L →ᴸ L.sum E).onSentence φ := h (Theory.ModelType.of T M)
    exact (LHom.realize_onSentence _ _ _).1 this
  · intro h M
    let := (LHom.sumInl : L →ᴸ L.sum E).reduct M
    let := (LHom.sumInr : E →ᴸ L.sum E).reduct M
    exact (LHom.realize_onSentence _ _ _).2 (h M ((model_sum_iff _ _).1 M.is_model))

theorem provesNot_iff (T : (L.sum E).Theory) (φ : L.Sentence) :
    T ⊨ᵇ ((LHom.sumInl : L →ᴸ L.sum E).onSentence φ).not ↔ B.ProvesNot T φ := by
  rw [Theory.models_sentence_iff]
  constructor
  · intro h M _ _ _ hM hφ
    have : M ⊨ ((LHom.sumInl : L →ᴸ L.sum E).onSentence φ).not := h (Theory.ModelType.of T M)
    exact (Sentence.realize_not _).1 this ((LHom.realize_onSentence _ _ _).2 hφ)
  · intro h M
    let := (LHom.sumInl : L →ᴸ L.sum E).reduct M
    let := (LHom.sumInr : E →ᴸ L.sum E).reduct M
    rw [Sentence.realize_not]
    intro hφ
    exact h M ((model_sum_iff _ _).1 M.is_model) ((LHom.realize_onSentence _ _ _).1 hφ)

variable {E₁ E₂ : FirstOrder.Language.{u, v}}

theorem union_iff (T₁ : (L.sum E₁).Theory) (T₂ : (L.sum E₂).Theory) :
    ((LHom.sumMap (LHom.id L) (LHom.sumInl : E₁ →ᴸ E₁.sum E₂)).onTheory T₁ ∪
      (LHom.sumMap (LHom.id L) (LHom.sumInr : E₂ →ᴸ E₁.sum E₂)).onTheory T₂).IsSatisfiable ↔
    ∃ (P : Type (max u v)) (_ : Nonempty P)
      (_ : L.Structure P) (_ : E₁.Structure P) (_ : E₂.Structure P),
      P ⊨ T₁ ∧ P ⊨ T₂ := by
  constructor
  · rintro ⟨M⟩
    have := M.nonempty'
    let sL : L.Structure M := (LHom.sumInl : L →ᴸ L.sum (E₁.sum E₂)).reduct M
    let sE : (E₁.sum E₂).Structure M := (LHom.sumInr : (E₁.sum E₂) →ᴸ L.sum (E₁.sum E₂)).reduct M
    let sE₁ : E₁.Structure M := (LHom.sumInl : E₁ →ᴸ E₁.sum E₂).reduct M
    let sE₂ : E₂.Structure M := (LHom.sumInr : E₂ →ᴸ E₁.sum E₂).reduct M
    have e₁ : (LHom.sumMap (LHom.id L) (LHom.sumInl : E₁ →ᴸ E₁.sum E₂)).IsExpansionOn M :=
      ⟨fun f _ => by cases f <;> rfl, fun f _ => by cases f <;> rfl⟩
    have e₂ : (LHom.sumMap (LHom.id L) (LHom.sumInr : E₂ →ᴸ E₁.sum E₂)).IsExpansionOn M :=
      ⟨fun f _ => by cases f <;> rfl, fun f _ => by cases f <;> rfl⟩
    have h := M.is_model
    rw [Theory.model_union_iff] at h
    exact ⟨M, inferInstance, sL, sE₁, sE₂, (LHom.onTheory_model _ _).1 h.1,
      (LHom.onTheory_model _ _).1 h.2⟩
  · rintro ⟨P, hne, _, _, _, h₁, h₂⟩
    have : (LHom.sumMap (LHom.id L) (LHom.sumInl : E₁ →ᴸ E₁.sum E₂)).IsExpansionOn P := inferInstance
    have : (LHom.sumMap (LHom.id L) (LHom.sumInr : E₂ →ᴸ E₁.sum E₂)).IsExpansionOn P := inferInstance
    have : P ⊨ ((LHom.sumMap (LHom.id L) (LHom.sumInl : E₁ →ᴸ E₁.sum E₂)).onTheory T₁ ∪
      (LHom.sumMap (LHom.id L) (LHom.sumInr : E₂ →ᴸ E₁.sum E₂)).onTheory T₂) :=
      Theory.model_union_iff.2 ⟨(LHom.onTheory_model _ _).2 h₁, (LHom.onTheory_model _ _).2 h₂⟩
    exact Theory.Model.isSatisfiable P

end Helpers

/-- Statements A and B are equivalent. -/
theorem equiv : A.Statement.{u, v} ↔ B.Statement.{u, v} := by
  constructor
  · intro hA L E₁ E₂ T₁ T₂ h₁ h₂ hsep
    refine (union_iff T₁ T₂).1 (hA L E₁ E₂ T₁ T₂ ((sat_iff _).2 h₁) ((sat_iff _).2 h₂) ?_)
    rintro ⟨φ, a, b⟩
    exact hsep ⟨φ, (proves_iff _ _).1 a, (provesNot_iff _ _).1 b⟩
  · intro hB L E₁ E₂ T₁ T₂ h₁ h₂ hsep
    refine (union_iff T₁ T₂).2 (hB L E₁ E₂ T₁ T₂ ((sat_iff _).1 h₁) ((sat_iff _).1 h₂) ?_)
    rintro ⟨φ, a, b⟩
    exact hsep ⟨φ, (proves_iff _ _).2 a, (provesNot_iff _ _).2 b⟩

end TuriMath.RobinsonJointConsistency
