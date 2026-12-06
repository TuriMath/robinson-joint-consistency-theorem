import Mathlib

/-!
# Robinson's joint consistency theorem — statement B (Gauss)

Source (Wikipedia, "Robinson's joint consistency theorem", the variant; A. Robinson 1956):
> Let T₁ and T₂ be first-order theories. If T₁ and T₂ are consistent and if there is no formula φ
> in the common language of T₁ and T₂ such that T₁ ⊢ φ and T₂ ⊢ ¬φ, then the union T₁ ∪ T₂ is
> consistent.

Setting (same page, "Proof"): L is a first-order language, L₁ and L₂ are expansions of L with
L₁ ∩ L₂ = L, T₁ is a theory in L₁ and T₂ a theory in L₂.

## How this phrasing works (elementary, model-by-model)

* The symbols of L₁ not in L form a language `E₁`, and likewise `E₂` for L₂. So L₁ is `L.sum E₁`
  and L₂ is `L.sum E₂`; `Language.sum` keeps the summands disjoint, so the extra symbols of the two
  sides are distinct and L₁ ∩ L₂ = L exactly. Every pair of expansions with L₁ ∩ L₂ = L is of this
  form (take Eᵢ = Lᵢ \ L).
* A structure for L₁ on a type `M` is the same as an `L`-structure plus an `E₁`-structure on `M`
  (Mathlib's instance `Language.sumStructure`). So we never build the union language as a separate
  object: a model of T₁ ∪ T₂ (in the language L₁ ∪ L₂ = L + E₁ + E₂) is a nonempty type carrying an
  `L`-, an `E₁`- and an `E₂`-structure that satisfies every sentence of T₁ and every sentence of T₂.
* Mathlib has no proof calculus. By Gödel's completeness theorem we read "consistent" as "has a
  model" and "T ⊢ ψ" as "ψ is true in every model of T" (the issue's notes). Models are nonempty
  (first-order structures are nonempty) and live in `Type (max u v)`, the universe Mathlib's own
  `Theory.IsSatisfiable` / `ModelType` use for a language in `Language.{u, v}`.
* An `L`-sentence φ is read in a model of T₁ through that model's own `L`-part, which is exactly
  "φ seen as an L₁-sentence" (the `L`-reduct of an `L.sum E₁`-structure is its `L`-structure).

## Line-by-line mapping

* "first-order language L"                  ↦ `L : Language.{u, v}`
* "L₁, L₂ expansions with L₁ ∩ L₂ = L"      ↦ extra-symbol languages `E₁ E₂`; L₁ = `L.sum E₁`, L₂ = `L.sum E₂`
* "T₁ theory in L₁, T₂ theory in L₂"        ↦ `T₁ : (L.sum E₁).Theory`, `T₂ : (L.sum E₂).Theory`
* "T₁ is consistent"                        ↦ `∃ M` nonempty with `L`- and `E₁`-structure, `M ⊨ T₁`
* "T₂ is consistent"                        ↦ `∃ N` nonempty with `L`- and `E₂`-structure, `N ⊨ T₂`
* "formula φ in the common language"        ↦ `φ : L.Sentence`
* "T₁ ⊢ φ"                                  ↦ every model `M` of T₁ has `M ⊨ φ`
* "T₂ ⊢ ¬φ"                                 ↦ every model `N` of T₂ has `¬ N ⊨ φ`
* "there is no such φ"                      ↦ `¬ ∃ φ, (T₁ ⊢ φ) ∧ (T₂ ⊢ ¬φ)`
* "T₁ ∪ T₂ is consistent"                   ↦ `∃ P` nonempty with `L`-, `E₁`-, `E₂`-structures,
                                               `P ⊨ T₁ ∧ P ⊨ T₂`
-/

namespace TuriMath.RobinsonJointConsistency.B

open FirstOrder

-- `Language` alone would clash with Mathlib's formal-language `Language`; we write it in full.
universe u v

/-- "T has a model": a nonempty type with an `L`-structure and an `E`-structure satisfying `T`. -/
def HasModel {L E : FirstOrder.Language.{u, v}} (T : (L.sum E).Theory) : Prop :=
  ∃ (M : Type (max u v)) (_ : Nonempty M) (_ : L.Structure M) (_ : E.Structure M), M ⊨ T

/-- "T ⊢ φ" read semantically: the `L`-sentence `φ` is true in every model of `T`. -/
def Proves {L E : FirstOrder.Language.{u, v}} (T : (L.sum E).Theory) (φ : L.Sentence) : Prop :=
  ∀ (M : Type (max u v)) [Nonempty M] [L.Structure M] [E.Structure M], M ⊨ T → M ⊨ φ

/-- "T ⊢ ¬φ" read semantically: the `L`-sentence `φ` is false in every model of `T`. -/
def ProvesNot {L E : FirstOrder.Language.{u, v}} (T : (L.sum E).Theory) (φ : L.Sentence) : Prop :=
  ∀ (M : Type (max u v)) [Nonempty M] [L.Structure M] [E.Structure M], M ⊨ T → ¬ M ⊨ φ

/-- Robinson's joint consistency theorem (variant form). -/
def Statement : Prop :=
  ∀ (L E₁ E₂ : FirstOrder.Language.{u, v}) (T₁ : (L.sum E₁).Theory) (T₂ : (L.sum E₂).Theory),
    HasModel T₁ → HasModel T₂ →
    (¬ ∃ φ : L.Sentence, Proves T₁ φ ∧ ProvesNot T₂ φ) →
    ∃ (P : Type (max u v)) (_ : Nonempty P)
      (_ : L.Structure P) (_ : E₁.Structure P) (_ : E₂.Structure P),
      P ⊨ T₁ ∧ P ⊨ T₂

/-! ## Sanity section -/

section Sanity

open FirstOrder.Language

/-- The common language `L`: empty (pure equality), at universes `0, 0`. -/
abbrev L0 : FirstOrder.Language.{0, 0} := FirstOrder.Language.empty

/-- The extra symbols `E`: one constant symbol (a genuinely different language from `L0`, so the
`L`- and `E`-structures on a model can never be confused). -/
abbrev E0 : FirstOrder.Language.{0, 0} := constantsOn Unit

/-- "There is at most one element": `∀ x y, x = y`, an `L0`-sentence. -/
def atMostOne : L0.Sentence :=
  ((Term.var (Sum.inr 0)).bdEqual (Term.var (Sum.inr 1))).all.all

/-- `T₁ = {∀ x y, x = y}`, seen in the language `L0 + E0`. -/
def T₁ : (L0.sum E0).Theory := {LHom.sumInl.onSentence atMostOne}

/-- `T₂ = {¬ ∀ x y, x = y}`, seen in the language `L0 + E0`. -/
def T₂ : (L0.sum E0).Theory := {LHom.sumInl.onSentence atMostOne.not}

instance : L0.Structure PUnit := emptyStructure
instance : L0.Structure Bool := emptyStructure
instance : E0.Structure PUnit := constantsOn.structure fun _ => PUnit.unit
instance : E0.Structure Bool := constantsOn.structure fun _ => true

/-- In `Bool` (two points), `∀ x y, x = y` is false; in `PUnit` (one point) it is true. -/
example : ¬ Bool ⊨ atMostOne := by
  simp [atMostOne, Sentence.Realize, Formula.Realize, Fin.snoc]
example : PUnit ⊨ atMostOne := by
  simp [atMostOne, Sentence.Realize, Formula.Realize]

/-- The hypotheses "T₁ consistent" and "T₂ consistent" can both hold: T₁ has the one-point model,
T₂ the two-point model. -/
example : HasModel T₁ := ⟨PUnit, inferInstance, inferInstance, inferInstance, by
  simp only [T₁, Theory.model_singleton_iff, LHom.realize_onSentence]
  simp [atMostOne, Sentence.Realize, Formula.Realize]⟩

example : HasModel T₂ := ⟨Bool, inferInstance, inferInstance, inferInstance, by
  simp only [T₂, Theory.model_singleton_iff, LHom.realize_onSentence, Sentence.realize_not]
  simp [atMostOne, Sentence.Realize, Formula.Realize, Fin.snoc]⟩

/-- Concrete case where the "no separating sentence" hypothesis FAILS, as it should: with
T₁ = {∀ x y, x = y} and T₂ = {¬ ∀ x y, x = y}, the common sentence φ = `∀ x y, x = y` has
T₁ ⊢ φ and T₂ ⊢ ¬φ (and indeed T₁ ∪ T₂ has no model). This checks that an `L`-sentence is read
in a model of T₁ through that model's own `L`-part. -/
example : ∃ φ : L0.Sentence, Proves T₁ φ ∧ ProvesNot T₂ φ := by
  refine ⟨atMostOne, ?_, ?_⟩
  · intro M _ _ _ h
    simpa [T₁] using h
  · intro M _ _ _ h
    simpa [T₂] using h

/-- Concrete case where all three hypotheses hold at once: T₁ = T₂ = ∅ over `L0 + E0`.
`PUnit` is a model of ∅, so no `L`-sentence is true in all models of T₁ and false in all models
of T₂. -/
example :
    HasModel (∅ : (L0.sum E0).Theory) ∧ HasModel (∅ : (L0.sum E0).Theory) ∧
    ¬ ∃ φ : L0.Sentence, Proves (E := E0) ∅ φ ∧ ProvesNot (E := E0) ∅ φ := by
  have hP : HasModel (∅ : (L0.sum E0).Theory) :=
    ⟨PUnit, inferInstance, inferInstance, inferInstance, inferInstance⟩
  refine ⟨hP, hP, ?_⟩
  rintro ⟨φ, h₁, h₂⟩
  exact h₂ PUnit inferInstance (h₁ PUnit inferInstance)

end Sanity

end TuriMath.RobinsonJointConsistency.B
