import Mathlib.ModelTheory.Satisfiability

/-!
# Robinson's joint consistency theorem: statement A (Noether)

Source: Wikipedia, "Robinson's joint consistency theorem" (variant form); A. Robinson,
*A result on consistency and its application to the theory of definition*,
Indag. Math. 18 (1956) 47–58.

Choices, each named:

* **Languages.** "L₁ and L₂ expansions of L with L₁ ∩ L₂ = L" is modelled as
  `L₁ = L.sum E₁` and `L₂ = L.sum E₂`, where `E₁`, `E₂` are arbitrary languages of
  extra symbols. `Language.sum` tags symbols with `Sum.inl`/`Sum.inr`, so the extra
  symbols of `L₁` and `L₂` are disjoint and the common language is exactly `L`.
  Every pair of expansions with intersection `L` has this shape up to renaming symbols.
* **Union language.** `L₁ ∪ L₂` is `L.sum (E₁.sum E₂)` (all symbols of both).
  `L₁` and `L₂` sit inside it by `LHom.sumMap (LHom.id L) LHom.sumInl` and
  `LHom.sumMap (LHom.id L) LHom.sumInr`; `T₁ ∪ T₂` is the union of the images
  (`LHom.onTheory`).
* **Theories.** A theory is a set of sentences (`Language.Theory`), not required to be
  deductively closed (the variant does not need it).
* **Consistent.** Mathlib has no proof calculus. By Gödel's completeness theorem
  "consistent" is read as `Theory.IsSatisfiable` (has a nonempty model), as the issue directs.
* **`T ⊢ φ`.** Read as semantic consequence `T ⊨ᵇ φ` (`Theory.ModelsBoundedFormula`):
  `φ` holds in every model of `T`.
* **"Formula in the common language".** An `L.Sentence` (no free variables), seen in `L₁`
  and in `L₂` through `LHom.sumInl.onSentence`; `¬φ` is `BoundedFormula.not`.
* **Universes.** All three languages live in the same universes `u` (functions) and
  `v` (relations). No cardinality or countability assumption. Equality is built into
  Mathlib's first-order logic.
-/

universe u v

namespace TuriMath.RobinsonJointConsistency.A

open FirstOrder FirstOrder.Language

/-- Robinson's joint consistency theorem (variant form).

Source → Lean, one line each:
* "Let L be a first-order language" → `L : Language.{u, v}`.
* "L₁ and L₂ its expansions such that L₁ ∩ L₂ = L" → `L.sum E₁`, `L.sum E₂`, extra
  symbols `E₁`, `E₂` disjoint by `Language.sum`.
* "Let T₁ and T₂ be first-order theories" → `T₁ : (L.sum E₁).Theory`,
  `T₂ : (L.sum E₂).Theory`.
* "T₁ and T₂ are consistent" → `T₁.IsSatisfiable`, `T₂.IsSatisfiable`.
* "there is no formula φ in the common language of T₁ and T₂" → `¬ ∃ φ : L.Sentence, …`.
* "such that T₁ ⊢ φ" → `T₁ ⊨ᵇ LHom.sumInl.onSentence φ`.
* "and T₂ ⊢ ¬φ" → `T₂ ⊨ᵇ (LHom.sumInl.onSentence φ).not`.
* "then the union T₁ ∪ T₂ is consistent" → the union of the images of `T₁`, `T₂` in
  `L.sum (E₁.sum E₂)` is `IsSatisfiable`.
-/
def Statement : Prop :=
  ∀ (L E₁ E₂ : Language.{u, v}) (T₁ : (L.sum E₁).Theory) (T₂ : (L.sum E₂).Theory),
    T₁.IsSatisfiable → T₂.IsSatisfiable →
    (¬ ∃ φ : L.Sentence,
        T₁ ⊨ᵇ (LHom.sumInl : L →ᴸ L.sum E₁).onSentence φ ∧
        T₂ ⊨ᵇ ((LHom.sumInl : L →ᴸ L.sum E₂).onSentence φ).not) →
    ((LHom.sumMap (LHom.id L) (LHom.sumInl : E₁ →ᴸ E₁.sum E₂)).onTheory T₁ ∪
      (LHom.sumMap (LHom.id L) (LHom.sumInr : E₂ →ᴸ E₁.sum E₂)).onTheory T₂).IsSatisfiable

/-! ## Sanity section

The hypotheses can all hold at once: take `L = E₁ = E₂` the language with no symbols and
`T₁ = T₂ = ∅`. Both are satisfiable, and no sentence `φ` has `∅ ⊨ φ` and `∅ ⊨ ¬φ`,
since the empty theory has a model. -/

example :
    let L : Language.{u, v} := ⟨fun _ => PEmpty, fun _ => PEmpty⟩
    let T₁ : (L.sum L).Theory := ∅
    let T₂ : (L.sum L).Theory := ∅
    T₁.IsSatisfiable ∧ T₂.IsSatisfiable ∧
    ¬ ∃ φ : L.Sentence,
        T₁ ⊨ᵇ (LHom.sumInl : L →ᴸ L.sum L).onSentence φ ∧
        T₂ ⊨ᵇ ((LHom.sumInl : L →ᴸ L.sum L).onSentence φ).not := by
  intro L T₁ T₂
  refine ⟨Theory.isSatisfiable_empty _, Theory.isSatisfiable_empty _, ?_⟩
  rintro ⟨φ, h₁, h₂⟩
  obtain ⟨M⟩ := Theory.isSatisfiable_empty (L.sum L)
  have a := Theory.models_sentence_iff.1 h₁ M
  have b := Theory.models_sentence_iff.1 h₂ M
  exact (Sentence.realize_not M).1 b a

end TuriMath.RobinsonJointConsistency.A
