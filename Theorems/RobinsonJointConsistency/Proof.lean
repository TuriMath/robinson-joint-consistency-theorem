import Theorems.RobinsonJointConsistency.Equiv
import Mathlib.ModelTheory.DirectLimit
import Mathlib.ModelTheory.Complexity

/-!
# Robinson's joint consistency theorem: proof (Euler)

Proof of `A.Statement` by the elementary-chain argument.
1. `EquivModelsAux.exists_models_equiv`: by compactness, there are models `M₁ ⊨ T₁`, `M₂ ⊨ T₂`
   whose `L`-reducts are elementarily equivalent (uses the no-separating-sentence hypothesis).
2. `ExElemStep.exists_elementary_step`: compactness amalgamation step (elementary diagrams).
3. `Stage`/`round`/`Chain`: alternate the step to build elementary chains in `L₁` and `L₂`
   whose `L`-reducts interleave.
4. `ChainLimit.exists_chain_limit`: Tarski's union of elementary chains (Mathlib `DirectLimit`).
5. `chain_model`: the two limits have isomorphic `L`-reducts; transport the `E₂`-structure.
Mathlib lemmas used: `DirectLimit`, `ElementaryEmbedding.ofModelsElementaryDiagram`,
`Theory.isSatisfiable_iff_isFinitelySatisfiable`, `Formula.iExs`, `LHom.onTheory_model`.
-/

open FirstOrder FirstOrder.Language

universe u v


namespace ChainLimit

open DirectedSystem

theorem natLERec_elem {K : FirstOrder.Language.{u, v}} {G : ℕ → Type (max u v)} [∀ n, K.Structure (G n)]
    (f : ∀ n, G n ↪ₑ[K] G (n + 1)) (j k : ℕ) {l : ℕ} {α : Type*} (φ : K.BoundedFormula α l)
    (v : α → G j) (xs : Fin l → G j) :
    φ.Realize (natLERec (fun n => (f n).toEmbedding) j (j + k) (Nat.le_add_right j k) ∘ v)
      (natLERec (fun n => (f n).toEmbedding) j (j + k) (Nat.le_add_right j k) ∘ xs) ↔
      φ.Realize v xs := by
  induction k generalizing v xs with
  | zero =>
    have : natLERec (fun n => (f n).toEmbedding) j (j + 0) (Nat.le_add_right j 0) =
        Embedding.refl K _ := by
      simp [natLERec, Nat.leRecOn_self]
    rw [this]; rfl
  | succ k ih =>
    have : natLERec (fun n => (f n).toEmbedding) j (j + (k + 1)) (Nat.le_add_right j _) =
        ((f (j + k)).toEmbedding).comp
          (natLERec (fun n => (f n).toEmbedding) j (j + k) (Nat.le_add_right j k)) := by
      unfold natLERec
      exact Nat.leRecOn_succ (Nat.le_add_right j k) _
    rw [this]
    have h2 := (f (j + k)).map_boundedFormula φ
      (natLERec (fun n => (f n).toEmbedding) j (j + k) (Nat.le_add_right j k) ∘ v)
      (natLERec (fun n => (f n).toEmbedding) j (j + k) (Nat.le_add_right j k) ∘ xs)
    rw [← ih v xs, ← h2]
    rfl

theorem of_elem {K : FirstOrder.Language.{u, v}} {G : ℕ → Type (max u v)} [∀ n, K.Structure (G n)]
    (f : ∀ n, G n ↪ₑ[K] G (n + 1)) {α : Type} {l : ℕ} (φ : K.BoundedFormula α l) :
    ∀ (j : ℕ) (v : α → G j) (xs : Fin l → G j),
    φ.Realize (Language.DirectLimit.of K ℕ G (fun i j h => natLERec (fun n => (f n).toEmbedding) i j h) j ∘ v)
      (Language.DirectLimit.of K ℕ G (fun i j h => natLERec (fun n => (f n).toEmbedding) i j h) j ∘ xs)
      ↔ φ.Realize v xs := by
  let g : ∀ i j, i ≤ j → G i ↪[K] G j := fun i j h => natLERec (fun n => (f n).toEmbedding) i j h
  let of' : ∀ n, G n ↪[K] Language.DirectLimit G g := fun n => Language.DirectLimit.of K ℕ G g n
  have ofg : ∀ i j (h : i ≤ j) x, of' j (g i j h x) = of' i x := fun i j h x => Language.DirectLimit.of_f
  have gE : ∀ j n (h : j ≤ n) {l : ℕ} {α : Type} (φ : K.BoundedFormula α l) (v : α → G j)
      (xs : Fin l → G j), φ.Realize (g j n h ∘ v) (g j n h ∘ xs) ↔ φ.Realize v xs := by
    intro j n h l α φ v xs
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    exact natLERec_elem f j k φ v xs
  show ∀ (j : ℕ) (v : α → G j) (xs : Fin l → G j),
    φ.Realize (of' j ∘ v) (of' j ∘ xs) ↔ φ.Realize v xs
  induction φ with
  | falsum => intro j v xs; exact Iff.rfl
  | equal t₁ t₂ =>
    intro j v xs
    exact BoundedFormula.IsQF.realize_embedding (BoundedFormula.IsAtomic.equal t₁ t₂).isQF (of' j)
  | rel R ts =>
    intro j v xs
    exact BoundedFormula.IsQF.realize_embedding (BoundedFormula.IsAtomic.rel R ts).isQF (of' j)
  | imp φ ψ ihφ ihψ =>
    intro j v xs
    simp only [BoundedFormula.realize_imp, ihφ, ihψ]
  | all φ ih =>
    intro j v xs
    simp only [BoundedFormula.realize_all]
    constructor
    · intro H x
      have := H (of' j x)
      rw [← Fin.comp_snoc] at this
      exact (ih j v (Fin.snoc xs x)).1 (by simpa [Fin.comp_snoc] using this)
    · intro H x
      obtain ⟨m, y, rfl⟩ := Language.DirectLimit.exists_of x
      have H' := (gE j (j + m) (Nat.le_add_right j m) (BoundedFormula.all φ) v xs).2
        (by simpa only [BoundedFormula.realize_all] using H)
      simp only [BoundedFormula.realize_all] at H'
      have hm : m ≤ j + m := Nat.le_add_left m j
      have H'' := H' (g m (j + m) hm y)
      have e1 : of' j ∘ v = of' (j + m) ∘ (g j (j + m) (Nat.le_add_right j m) ∘ v) := by
        funext a; simp [ofg]
      have e2 : of' j ∘ xs = of' (j + m) ∘ (g j (j + m) (Nat.le_add_right j m) ∘ xs) := by
        funext a; simp [ofg]
      have e3 : of' m y = of' (j + m) (g m (j + m) hm y) := (ofg _ _ _ _).symm
      rw [e1, e2, e3, ← Fin.comp_snoc]
      refine (ih (j + m) _ (Fin.snoc _ _)).2 ?_
      exact H''

theorem exists_chain_limit {K : FirstOrder.Language.{u, v}} (G : ℕ → Type (max u v)) [∀ n, K.Structure (G n)]
    (f : ∀ n, G n ↪ₑ[K] G (n + 1)) :
    ∃ (D : Type (max u v)) (_ : K.Structure D) (i : ∀ n, G n ↪ₑ[K] D),
      (∀ n x, i (n + 1) (f n x) = i n x) ∧ ∀ d, ∃ n x, i n x = d := by
  let g : ∀ i j, i ≤ j → G i ↪[K] G j := fun i j h => natLERec (fun n => (f n).toEmbedding) i j h
  refine ⟨Language.DirectLimit G g, inferInstance,
    fun n => ⟨Language.DirectLimit.of K ℕ G g n, ?_⟩, ?_, ?_⟩
  · intro m φ x
    have := of_elem f φ n x default
    rw [Formula.Realize, Formula.Realize, ← this, Unique.eq_default (Language.DirectLimit.of K ℕ G g n ∘ default)]
  · intro n x
    have h1 : g n (n + 1) (Nat.le_succ n) x = f n x := by
      simp only [g, natLERec]
      rw [Nat.leRecOn_succ (le_refl n), Nat.leRecOn_self]
      rfl
    show Language.DirectLimit.of K ℕ G g (n + 1) (f n x) = Language.DirectLimit.of K ℕ G g n x
    rw [← h1]
    exact Language.DirectLimit.of_f
  · intro d
    obtain ⟨n, x, hx⟩ := Language.DirectLimit.exists_of d
    exact ⟨n, x, hx⟩

end ChainLimit





namespace EquivModelsAux

open Theory

/-- conjunction of a list of sentences -/
def conj {L : FirstOrder.Language.{u, v}} (s : List L.Sentence) : L.Sentence := s.foldr (· ⊓ ·) ⊤

theorem realize_on {L K : FirstOrder.Language.{u, v}} (f : L →ᴸ K) (M : Type*) [K.Structure M] [Nonempty M]
    (φ : L.Sentence) :
    M ⊨ f.onSentence φ ↔ @Sentence.Realize L M (f.reduct M) φ := by
  let := f.reduct M
  exact f.realize_onSentence M φ

theorem realize_on_conj {L K : FirstOrder.Language.{u, v}} (f : L →ᴸ K) (M : Type*) [K.Structure M]
    [Nonempty M] (s : List L.Sentence) :
    M ⊨ f.onSentence (conj s) ↔ ∀ σ ∈ s, M ⊨ f.onSentence σ := by
  rw [realize_on]
  let := f.reduct M
  have : M ⊨ conj s ↔ ∀ σ ∈ s, M ⊨ σ := by
    unfold conj
    exact BoundedFormula.realize_foldr_inf _ _ _
  rw [this]
  exact forall_congr' fun σ => forall_congr' fun _ => (realize_on f M σ).symm

theorem key {L K : FirstOrder.Language.{u, v}} (f : L →ᴸ K) (T : K.Theory) (S : L.Theory)
    (H : ∀ s : List L.Sentence, (∀ σ ∈ s, σ ∈ S) →
      ∃ M : T.ModelType.{u, v, max u v}, M ⊨ f.onSentence (conj s)) :
    (T ∪ f.onTheory S).IsSatisfiable := by
  classical
  rw [isSatisfiable_iff_isFinitelySatisfiable]
  intro F hF
  have claim : ∀ F : Finset K.Sentence, (F : K.Theory) ⊆ f.onTheory S →
      ∃ s : List L.Sentence, (∀ σ ∈ s, σ ∈ S) ∧ ∀ (M : Type (max u v)) [K.Structure M],
        (∀ σ ∈ s, M ⊨ f.onSentence σ) → ∀ φ ∈ F, M ⊨ φ := by
    intro F
    induction F using Finset.induction_on with
    | empty => intro _; exact ⟨[], by simp, by simp⟩
    | insert a F ha ih =>
      intro h
      obtain ⟨s, hs, hM⟩ := ih (fun x hx => h (by simp [hx]))
      have : a ∈ f.onTheory S := h (by simp)
      obtain ⟨σ, hσ, rfl⟩ := this
      refine ⟨σ :: s, by intro x hx; rcases List.mem_cons.1 hx with rfl | hx; exact hσ; exact hs x hx, fun M _ hMs φ hφ => ?_⟩
      rcases Finset.mem_insert.1 hφ with rfl | hφ
      · exact hMs σ (by simp)
      · exact hM M (fun τ hτ => hMs τ (by simp [hτ])) φ hφ
  obtain ⟨s, hs, hM⟩ := claim (F.filter (· ∈ f.onTheory S)) (by
    intro x hx; simpa using (Finset.mem_filter.1 hx).2)
  obtain ⟨N, hN⟩ := H s hs
  rw [realize_on_conj] at hN
  have : N ⊨ (F : K.Theory) := by
    refine ⟨fun φ hφ => ?_⟩
    have hφ' : φ ∈ F := hφ
    by_cases hc : φ ∈ f.onTheory S
    · exact hM N hN φ (Finset.mem_filter.2 ⟨hφ', hc⟩)
    · have := hF hφ
      rcases this with h | h
      · exact realize_sentence_of_mem T h
      · exact absurd h hc
  exact Model.isSatisfiable N

variable {L E₁ E₂ : FirstOrder.Language.{u, v}}

theorem real_not {K : FirstOrder.Language.{u, v}} (f : L →ᴸ K) (M : Type*) [K.Structure M] [Nonempty M]
    (φ : L.Sentence) : M ⊨ f.onSentence φ.not ↔ ¬ M ⊨ f.onSentence φ := by
  rw [realize_on, realize_on, Sentence.realize_not]

theorem exists_models_equiv {L E₁ E₂ : FirstOrder.Language.{u, v}} (T₁ : (L.sum E₁).Theory)
    (T₂ : (L.sum E₂).Theory)
    (h₁ : T₁.IsSatisfiable) (h₂ : T₂.IsSatisfiable)
    (hsep : ¬ ∃ φ : L.Sentence,
        T₁ ⊨ᵇ (LHom.sumInl : L →ᴸ L.sum E₁).onSentence φ ∧
        T₂ ⊨ᵇ ((LHom.sumInl : L →ᴸ L.sum E₂).onSentence φ).not) :
    ∃ (M₁ : T₁.ModelType.{u, v, max u v}) (M₂ : T₂.ModelType.{u, v, max u v}),
      ∀ σ : L.Sentence,
        (M₁ ⊨ (LHom.sumInl : L →ᴸ L.sum E₁).onSentence σ ↔
          M₂ ⊨ (LHom.sumInl : L →ᴸ L.sum E₂).onSentence σ) := by
  set i₁ : L →ᴸ L.sum E₁ := LHom.sumInl
  set i₂ : L →ᴸ L.sum E₂ := LHom.sumInl
  let S₁ : L.Theory := {σ | T₁ ⊨ᵇ i₁.onSentence σ}
  have step1 : (T₂ ∪ i₂.onTheory S₁).IsSatisfiable := by
    apply key
    intro s hs
    by_contra hcon
    have hcon' : ∀ M : T₂.ModelType.{u, v, max u v}, ¬ M ⊨ i₂.onSentence (conj s) :=
      fun M hM => hcon ⟨M, hM⟩
    refine hsep ⟨conj s, ?_, ?_⟩
    · rw [models_sentence_iff]
      intro M
      rw [realize_on_conj]
      exact fun σ hσ => (models_sentence_iff.1 (hs σ hσ)) M
    · rw [models_sentence_iff]
      intro M
      rw [Sentence.realize_not]
      exact hcon' M
  obtain ⟨N₂⟩ := step1
  let M₂ : T₂.ModelType.{u, v, max u v} := N₂.subtheoryModel Set.subset_union_left
  have hM₂S : ∀ σ ∈ S₁, M₂ ⊨ i₂.onSentence σ := by
    intro σ hσ
    exact Theory.realize_sentence_of_mem (T₂ ∪ i₂.onTheory S₁) (Or.inr ⟨σ, hσ, rfl⟩)
  let Th₂ : L.Theory := {τ | M₂ ⊨ i₂.onSentence τ}
  have step2 : (T₁ ∪ i₁.onTheory Th₂).IsSatisfiable := by
    apply key
    intro s hs
    by_contra hcon
    have hcon' : ∀ M : T₁.ModelType.{u, v, max u v}, ¬ M ⊨ i₁.onSentence (conj s) :=
      fun M hM => hcon ⟨M, hM⟩
    have h1 : (conj s).not ∈ S₁ := by
      show T₁ ⊨ᵇ i₁.onSentence (conj s).not
      rw [models_sentence_iff]
      intro M
      rw [real_not]
      exact hcon' M
    have h2 := hM₂S _ h1
    rw [real_not] at h2
    apply h2
    rw [realize_on_conj]
    intro σ hσ
    exact hs σ hσ
  obtain ⟨N₁⟩ := step2
  let M₁ : T₁.ModelType.{u, v, max u v} := N₁.subtheoryModel Set.subset_union_left
  have hM₁ : ∀ τ ∈ Th₂, M₁ ⊨ i₁.onSentence τ := by
    intro τ hτ
    exact Theory.realize_sentence_of_mem (T₁ ∪ i₁.onTheory Th₂) (Or.inr ⟨τ, hτ, rfl⟩)
  refine ⟨M₁, M₂, fun σ => ⟨fun h => ?_, fun h => hM₁ σ h⟩⟩
  by_contra h'
  have : σ.not ∈ Th₂ := by
    show M₂ ⊨ i₂.onSentence σ.not
    rw [real_not]; exact h'
  have := hM₁ _ this
  rw [real_not] at this
  exact this h

end EquivModelsAux





namespace ExElemStep

theorem core {L : FirstOrder.Language.{u, v}} {ι N P : Type*} [L.Structure N] [L.Structure P] [Nonempty N]
    (a : ι → N) (b : ι → P)
    (h : ∀ ψ : L.Formula ι, ψ.Realize b ↔ ψ.Realize a) (χ : L.Formula P)
    (hχ : χ.Realize (id : P → P)) :
    ∃ s : P → N, (∀ i, s (b i) = a i) ∧ χ.Realize s := by
  classical
  have hinj : ∀ i j, b i = b j → a i = a j := by
    intro i j hij
    have := h ((Term.var i).equal (Term.var j))
    simpa [hij] using this
  let F := χ.freeVarFinset
  let Q := {p : F // p.1 ∉ Set.range b}
  let r : F → ι ⊕ Q := fun p =>
    if hb : p.1 ∈ Set.range b then Sum.inl (Classical.choose hb) else Sum.inr ⟨p, hb⟩
  have hr1 : ∀ (p : F) (hb : p.1 ∈ Set.range b), r p = Sum.inl (Classical.choose hb) :=
    fun p hb => dif_pos hb
  have hr2 : ∀ (p : F) (hb : p.1 ∉ Set.range b), r p = Sum.inr ⟨p, hb⟩ :=
    fun p hb => dif_neg hb
  let χ0 : L.Formula F := BoundedFormula.restrictFreeVar χ id
  let χ1 : L.Formula (ι ⊕ Q) := χ0.relabel r
  have hP : (χ1.iExs Q).Realize b := by
    rw [Formula.realize_iExs]
    refine ⟨fun q => q.1.1, ?_⟩
    rw [Formula.realize_relabel]
    refine (BoundedFormula.realize_restrictFreeVar (v' := id) (fun p => ?_)).2 hχ
    show Sum.elim b (fun q : Q => q.1.1) (r p) = p.1
    by_cases hb : p.1 ∈ Set.range b
    · rw [hr1 p hb]
      exact Classical.choose_spec hb
    · rw [hr2 p hb]; rfl
  obtain ⟨w, hw⟩ := (Formula.realize_iExs.1 ((h _).1 hP))
  let s : P → N := fun p =>
    if hb : p ∈ Set.range b then a (Classical.choose hb)
    else if hF : p ∈ F then w ⟨⟨p, hF⟩, hb⟩ else Classical.arbitrary N
  refine ⟨s, fun i => ?_, ?_⟩
  · have hb : b i ∈ Set.range b := ⟨i, rfl⟩
    simp only [s, dif_pos hb]
    exact hinj _ _ (Classical.choose_spec hb)
  · rw [Formula.realize_relabel] at hw
    refine (BoundedFormula.realize_restrictFreeVar (v' := s) (fun p => ?_)).1 hw
    show Sum.elim a w (r p) = s p.1
    by_cases hb : p.1 ∈ Set.range b
    · rw [hr1 p hb]
      simp only [s, dif_pos hb]; rfl
    · rw [hr2 p hb]
      simp only [s, dif_neg hb]; rw [dif_pos p.2]; rfl

theorem sentence_core {L : FirstOrder.Language.{u, v}} {ι N P : Type*} [L.Structure N]
    [L.Structure P] [Nonempty N]
    (a : ι → N) (b : ι → P)
    (h : ∀ ψ : L.Formula ι, ψ.Realize b ↔ ψ.Realize a) (σ : L[[P]].Sentence)
    (hσ : P ⊨ σ) :
    ∃ s : P → N, (∀ i, s (b i) = a i) ∧ (letI := constantsOn.structure s; N ⊨ σ) := by
  let χ : L.Formula (P ⊕ Empty) := BoundedFormula.constantsVarsEquiv σ
  let g : P ⊕ Empty → P := Sum.elim id Empty.elim
  let χ1 : L.Formula P := χ.relabel g
  have hχ : χ1.Realize (id : P → P) := by
    rw [Formula.realize_relabel]
    have := (BoundedFormula.realize_constantsVarsEquiv (M := P) (L := L) (α := P) (β := Empty)
      (n := 0) (φ := σ) (v := default) (xs := default)).2 hσ
    have e : (id ∘ g : P ⊕ Empty → P) =
        Sum.elim (fun a => (↑(L.con a) : P)) (default : Empty → P) := by
      funext x
      rcases x with x | x
      · rfl
      · exact x.elim
    rw [e]
    exact this
  obtain ⟨s, hs, hs2⟩ := core a b h χ1 hχ
  refine ⟨s, hs, ?_⟩
  let _ := constantsOn.structure s
  rw [Formula.realize_relabel] at hs2
  have := (BoundedFormula.realize_constantsVarsEquiv (M := N) (L := L) (α := P) (β := Empty)
      (n := 0) (φ := σ) (v := default) (xs := default)).1
  have e : (s ∘ g : P ⊕ Empty → N) =
      Sum.elim (fun a => (↑(L.con a) : N)) (default : Empty → N) := by
    funext x
    rcases x with x | x
    · rfl
    · exact x.elim
  rw [e] at hs2
  exact this hs2

section main

variable {L K : FirstOrder.Language.{u, v}}

/-- Language map `K[[N]] → K[[N ⊕ P]]`. -/
def rho (K : FirstOrder.Language.{u, v}) (N P : Type (max u v)) : K[[N]] →ᴸ K[[N ⊕ P]] :=
  K.lhomWithConstantsMap Sum.inl

/-- Language map `L[[P]] → K[[N ⊕ P]]`. -/
def psi (φ : L →ᴸ K) (N P : Type (max u v)) : L[[P]] →ᴸ K[[N ⊕ P]] :=
  φ.sumMap (LHom.constantsOnMap Sum.inr)

/-- The identification sentences. -/
def eqS (K : FirstOrder.Language.{u, v}) {ι : Type*} {N P : Type (max u v)} (a : ι → N)
    (b : ι → P) (i : ι) : K[[N ⊕ P]].Sentence :=
  Term.equal (K.con (Sum.inl (a i))).term (K.con (Sum.inr (b i))).term

/-- The theory. -/
def bigT (φ : L →ᴸ K) {ι : Type*} {N P : Type (max u v)} [K.Structure N] [L.Structure P]
    (a : ι → N) (b : ι → P) : K[[N ⊕ P]].Theory :=
  ((rho K N P).onTheory (K.elementaryDiagram N) ∪
    (psi φ N P).onTheory (L.elementaryDiagram P)) ∪ Set.range (eqS K a b)

theorem claim (φ : L →ᴸ K) {N P : Type (max u v)} [K.Structure N] [L.Structure P]
    (U : Finset (K[[N ⊕ P]].Sentence))
    (hU : ∀ t ∈ U, t ∈ (psi φ N P).onTheory (L.elementaryDiagram P)) :
    ∃ σ : L[[P]].Sentence, P ⊨ σ ∧
      ∀ (M : Type (max u v)) [K[[N ⊕ P]].Structure M] [L[[P]].Structure M]
        [(psi φ N P).IsExpansionOn M], M ⊨ σ → ∀ t ∈ U, M ⊨ t := by
  classical
  induction U using Finset.induction_on with
  | empty =>
    refine ⟨⊤, ?_, ?_⟩
    · simp [Sentence.Realize, Formula.Realize]
    · simp
  | insert t U htU ih =>
    obtain ⟨σ, hσ, H⟩ := ih (fun t' ht' => hU t' (Finset.mem_insert_of_mem ht'))
    obtain ⟨σ', hσ', rfl⟩ := LHom.mem_onTheory.1 (hU t (Finset.mem_insert_self _ _))
    refine ⟨σ ⊓ σ', ?_, ?_⟩
    · have h2 : P ⊨ σ' := (mem_completeTheory).1 hσ'
      simp only [Sentence.Realize, Formula.Realize, BoundedFormula.realize_inf] at hσ h2 ⊢
      exact ⟨hσ, h2⟩
    · intro M _ _ _ hM t' ht'
      simp only [Sentence.Realize, Formula.Realize, BoundedFormula.realize_inf] at hM
      rcases Finset.mem_insert.1 ht' with rfl | ht'
      · exact (LHom.realize_onSentence _ _ _).2 (by
          have h2 : P ⊨ σ' := (mem_completeTheory).1 hσ'
          exact hM.2)
      · exact H M hM.1 t' ht'

theorem bigT_satisfiable (φ : L →ᴸ K) {ι N P : Type (max u v)} [K.Structure N] [L.Structure P]
    [Nonempty N] (a : ι → N) (b : ι → P)
    (h : ∀ ψ : L.Formula ι, ψ.Realize b ↔ @Formula.Realize L N (φ.reduct N) ι ψ a) :
    (bigT φ a b).IsSatisfiable := by
  classical
  rw [Theory.isSatisfiable_iff_isFinitelySatisfiable]
  intro T0 hT0
  obtain ⟨σ, hσP, hσ⟩ := claim φ (N := N) (T0.filter (· ∈ (psi φ N P).onTheory
    (L.elementaryDiagram P))) (fun t ht => (Finset.mem_filter.1 ht).2)
  letI : L.Structure N := φ.reduct N
  obtain ⟨s, hs, hsσ⟩ := sentence_core a b h σ hσP
  letI : (constantsOn (N ⊕ P)).Structure N := constantsOn.structure (Sum.elim id s)
  letI : (constantsOn P).Structure N := constantsOn.structure s
  haveI e1 : (LHom.constantsOnMap Sum.inr : constantsOn P →ᴸ constantsOn (N ⊕ P)).IsExpansionOn N :=
    constantsOnMap_isExpansionOn (fα := s) (fβ := Sum.elim id s) rfl
  haveI e2 : (LHom.constantsOnMap Sum.inl : constantsOn N →ᴸ constantsOn (N ⊕ P)).IsExpansionOn N :=
    constantsOnMap_isExpansionOn (fα := id) (fβ := Sum.elim id s) rfl
  haveI : (psi φ N P).IsExpansionOn N := LHom.sumMap_isExpansionOn _ _ _
  haveI : (rho K N P).IsExpansionOn N := LHom.sumMap_isExpansionOn _ _ _
  haveI : N ⊨ ((rho K N P).onTheory (K.elementaryDiagram N)) :=
    (LHom.onTheory_model _ _).2 inferInstance
  have hM : N ⊨ (T0 : K[[N ⊕ P]].Theory) := by
    refine (Theory.model_iff _).2 fun t ht => ?_
    have ht' := ht
    rcases hT0 ht with (h1 | h2) | ⟨i, rfl⟩
    · exact Theory.realize_sentence_of_mem _ h1
    · exact hσ N hsσ t (Finset.mem_filter.2 ⟨ht', h2⟩)
    · have e : (Sum.elim id s : N ⊕ P → N) (Sum.inl (a i)) = (Sum.elim id s) (Sum.inr (b i)) :=
        (hs i).symm
      simp only [eqS, Sentence.Realize, Formula.realize_equal, Term.realize_constants]
      exact e
  exact Theory.Model.isSatisfiable N

end main

end ExElemStep

open ExElemStep in
theorem exists_elementary_step {L K : FirstOrder.Language.{u, v}} (φ : L →ᴸ K) {ι N P : Type (max u v)}
    [K.Structure N] [L.Structure P] [Nonempty N] [Nonempty P] (a : ι → N) (b : ι → P)
    (h : ∀ ψ : L.Formula ι, ψ.Realize b ↔ @Formula.Realize L N (φ.reduct N) ι ψ a) :
    ∃ (N' : Type (max u v)) (_ : K.Structure N') (g : N ↪ₑ[K] N')
      (f : @ElementaryEmbedding L P N' _ (φ.reduct N')), ∀ i, f (b i) = g (a i) := by
  obtain ⟨Y⟩ := bigT_satisfiable φ a b h
  letI : K[[N ⊕ P]].Structure Y := Y.struc
  letI instK : K.Structure Y := (K.lhomWithConstants (N ⊕ P)).reduct Y
  letI instKN : K[[N]].Structure Y := (rho K N P).reduct Y
  letI instLP : L[[P]].Structure Y := (psi φ N P).reduct Y
  have hY : Y ⊨ bigT φ a b := Y.is_model
  haveI eK : (K.lhomWithConstants N).IsExpansionOn Y := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  letI instL : L.Structure Y := φ.reduct Y
  haveI eL : (L.lhomWithConstants P).IsExpansionOn Y := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  haveI m1 : Y ⊨ K.elementaryDiagram N := by
    haveI : Y ⊨ (rho K N P).onTheory (K.elementaryDiagram N) :=
      Theory.Model.mono hY (fun t ht => Or.inl (Or.inl ht))
    exact (LHom.onTheory_model _ _).1 this
  haveI m2 : Y ⊨ L.elementaryDiagram P := by
    haveI : Y ⊨ (psi φ N P).onTheory (L.elementaryDiagram P) :=
      Theory.Model.mono hY (fun t ht => Or.inl (Or.inr ht))
    exact (LHom.onTheory_model _ _).1 this
  refine ⟨Y, instK, ElementaryEmbedding.ofModelsElementaryDiagram K N Y,
    ElementaryEmbedding.ofModelsElementaryDiagram L P Y, fun i => ?_⟩
  have hi : Y ⊨ eqS K a b i := Theory.realize_sentence_of_mem (bigT φ a b) (Or.inr (Set.mem_range_self i))
  simp only [eqS, Sentence.Realize, Formula.realize_equal, Term.realize_constants] at hi
  exact hi.symm





open FirstOrder.Language.Structure

namespace TuriMath.RobinsonJointConsistency


/-! ### Abstract chains of sets -/
section AbstractChain

variable {A : ℕ → Type*} {D : Type*}

/-- Push an element up `k` stages. -/
def up (g : ∀ n, A n → A (n + 1)) {n : ℕ} : (k : ℕ) → A n → A (n + k)
  | 0, x => x
  | k + 1, x => g (n + k) (up g k x)

theorem i_up (g : ∀ n, A n → A (n + 1)) (i : ∀ n, A n → D)
    (hi : ∀ n x, i (n + 1) (g n x) = i n x) {n : ℕ} (k : ℕ) (x : A n) :
    i (n + k) (up g k x) = i n x := by
  induction k with
  | zero => rfl
  | succ k ih => exact (hi (n + k) (up g k x)).trans ih

theorem phi_up {Y : Type*} (g : ∀ n, A n → A (n + 1)) (φ : ∀ n, A n → Y)
    (hφ : ∀ n x, φ (n + 1) (g n x) = φ n x) {n : ℕ} (k : ℕ) (x : A n) :
    φ (n + k) (up g k x) = φ n x := by
  induction k with
  | zero => rfl
  | succ k ih => exact (hφ (n + k) (up g k x)).trans ih

theorem exists_up (g : ∀ n, A n → A (n + 1)) (i : ∀ n, A n → D)
    (hi : ∀ n x, i (n + 1) (g n x) = i n x) {n N : ℕ} (h : n ≤ N) (x : A n) :
    ∃ y : A N, i N y = i n x := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  exact ⟨up g k x, i_up g i hi k x⟩

theorem exists_lift {Y : Type*} (g : ∀ n, A n → A (n + 1)) (i : ∀ n, A n → D)
    (hi : ∀ n x, i (n + 1) (g n x) = i n x) (hinj : ∀ n, Function.Injective (i n))
    (hsurj : ∀ d, ∃ n x, i n x = d) (φ : ∀ n, A n → Y)
    (hφ : ∀ n x, φ (n + 1) (g n x) = φ n x) :
    ∃ Φ : D → Y, ∀ n x, Φ (i n x) = φ n x := by
  have key : ∀ n m (x : A n) (y : A m), n ≤ m → i n x = i m y → φ n x = φ m y := by
    intro n m x y hnm hxy
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
    have : up g k x = y := hinj (n + k) ((i_up g i hi k x).trans hxy)
    rw [← this, phi_up g φ hφ]
  have key' : ∀ n m (x : A n) (y : A m), i n x = i m y → φ n x = φ m y := by
    intro n m x y h
    rcases le_total n m with hnm | hmn
    · exact key n m x y hnm h
    · exact (key m n y x hmn h.symm).symm
  refine ⟨fun d => φ (hsurj d).choose (hsurj d).choose_spec.choose, fun n x => ?_⟩
  exact key' _ _ _ _ ((hsurj (i n x)).choose_spec.choose_spec)

theorem exists_tuple (g : ∀ n, A n → A (n + 1)) (i : ∀ n, A n → D)
    (hi : ∀ n x, i (n + 1) (g n x) = i n x) (hsurj : ∀ d, ∃ n x, i n x = d)
    {m : ℕ} (x : Fin m → D) : ∃ N, ∃ x' : Fin m → A N, ∀ j, i N (x' j) = x j := by
  choose n y hy using fun j => hsurj (x j)
  have hle : ∀ j, n j ≤ Finset.univ.sup n := fun j => Finset.le_sup (Finset.mem_univ j)
  choose z hz using fun j => exists_up g i hi (hle j) (y j)
  exact ⟨_, z, fun j => (hz j).trans (hy j)⟩

end AbstractChain




section Chain

variable {L E₁ E₂ : FirstOrder.Language.{u, v}}

/-- A stage of the alternating chain: a `K₁`-structure `N`, a `K₂`-structure `P`, and an
`L`-elementary embedding of the `L`-reduct of `N` into that of `P`. -/
structure Stage (L E₁ E₂ : FirstOrder.Language.{u, v}) where
  N : Type (max u v)
  sN : (L.sum E₁).Structure N
  nN : Nonempty N
  P : Type (max u v)
  sP : (L.sum E₂).Structure P
  nP : Nonempty P
  e : @ElementaryEmbedding L N P (@LHom.reduct _ _ (LHom.sumInl : L →ᴸ L.sum E₁) N sN)
    (@LHom.reduct _ _ (LHom.sumInl : L →ᴸ L.sum E₂) P sP)

/-- One round of the chain. -/
theorem round (S : Stage L E₁ E₂) : ∃ S' : Stage L E₁ E₂,
    ∃ (g : @ElementaryEmbedding (L.sum E₁) S.N S'.N S.sN S'.sN)
      (f : @ElementaryEmbedding L S.P S'.N
        (@LHom.reduct _ _ (LHom.sumInl : L →ᴸ L.sum E₂) S.P S.sP)
        (@LHom.reduct _ _ (LHom.sumInl : L →ᴸ L.sum E₁) S'.N S'.sN))
      (h : @ElementaryEmbedding (L.sum E₂) S.P S'.P S.sP S'.sP),
      (∀ x, f (S.e x) = g x) ∧ (∀ y, S'.e (f y) = h y) := by
  let _ := S.sN; let _ := S.sP; have := S.nN; have := S.nP
  let : L.Structure S.N := (LHom.sumInl : L →ᴸ L.sum E₁).reduct S.N
  let : L.Structure S.P := (LHom.sumInl : L →ᴸ L.sum E₂).reduct S.P
  obtain ⟨N₁, sN₁, g, f, hf⟩ := exists_elementary_step (LHom.sumInl : L →ᴸ L.sum E₁)
    (ι := S.N) (N := S.N) (P := S.P) id S.e (fun ψ => S.e.map_formula ψ id)
  let _ := sN₁
  have : Nonempty N₁ := ⟨g (Classical.choice S.nN)⟩
  let : L.Structure N₁ := (LHom.sumInl : L →ᴸ L.sum E₁).reduct N₁
  obtain ⟨P₁, sP₁, h, e₁, he⟩ := exists_elementary_step (LHom.sumInl : L →ᴸ L.sum E₂)
    (ι := S.P) (N := S.P) (P := N₁) id f (fun ψ => f.map_formula ψ id)
  let _ := sP₁
  have : Nonempty P₁ := ⟨h (Classical.choice S.nP)⟩
  exact ⟨⟨N₁, sN₁, inferInstance, P₁, sP₁, inferInstance, e₁⟩, g, f, h, hf, he⟩


/-- An alternating chain. -/
structure Chain (L E₁ E₂ : FirstOrder.Language.{u, v}) where
  seq : ℕ → Stage L E₁ E₂
  g : ∀ n, @ElementaryEmbedding (L.sum E₁) (seq n).N (seq (n + 1)).N (seq n).sN (seq (n + 1)).sN
  f : ∀ n, @ElementaryEmbedding L (seq n).P (seq (n + 1)).N
    (@LHom.reduct _ _ (LHom.sumInl : L →ᴸ L.sum E₂) (seq n).P (seq n).sP)
    (@LHom.reduct _ _ (LHom.sumInl : L →ᴸ L.sum E₁) (seq (n + 1)).N (seq (n + 1)).sN)
  h : ∀ n, @ElementaryEmbedding (L.sum E₂) (seq n).P (seq (n + 1)).P (seq n).sP (seq (n + 1)).sP
  hfe : ∀ n x, f n ((seq n).e x) = g n x
  hef : ∀ n y, (seq (n + 1)).e (f n y) = h n y

theorem chain_model (C : Chain L E₁ E₂) (T₁ : (L.sum E₁).Theory) (T₂ : (L.sum E₂).Theory)
    (h₁ : @Theory.Model _ (C.seq 0).N (C.seq 0).sN T₁)
    (h₂ : @Theory.Model _ (C.seq 0).P (C.seq 0).sP T₂) :
    ∃ (X : Type (max u v)) (_ : Nonempty X) (_ : L.Structure X) (_ : E₁.Structure X)
      (_ : E₂.Structure X), X ⊨ T₁ ∧ X ⊨ T₂ := by
  let instN : ∀ n, (L.sum E₁).Structure (C.seq n).N := fun n => (C.seq n).sN
  let instP : ∀ n, (L.sum E₂).Structure (C.seq n).P := fun n => (C.seq n).sP
  let LN : ∀ n, L.Structure (C.seq n).N := fun n => (LHom.sumInl : L →ᴸ L.sum E₁).reduct _
  let LP : ∀ n, L.Structure (C.seq n).P := fun n => (LHom.sumInl : L →ᴸ L.sum E₂).reduct _
  obtain ⟨DN, S₁, iN, hcN, hsN⟩ :=
    ChainLimit.exists_chain_limit (K := L.sum E₁) (fun n => (C.seq n).N) C.g
  obtain ⟨DP, S₂P, iP, hcP, hsP⟩ :=
    ChainLimit.exists_chain_limit (K := L.sum E₂) (fun n => (C.seq n).P) C.h
  have hinjN : ∀ n, Function.Injective (iN n) := fun n => (iN n).injective
  have hinjP : ∀ n, Function.Injective (iP n) := fun n => (iP n).injective
  obtain ⟨Φ, hΦ⟩ := exists_lift (A := fun n => (C.seq n).N) (D := DN) (fun n => C.g n)
    (fun n => iN n) hcN hinjN hsN (fun n x => iP n ((C.seq n).e x)) (by
      intro n x
      show iP (n + 1) ((C.seq (n + 1)).e (C.g n x)) = iP n ((C.seq n).e x)
      rw [← C.hfe n x, C.hef n, hcP])
  have Φinj : Function.Injective Φ := by
    intro a b hab
    obtain ⟨N, xs, hxs⟩ := exists_tuple (fun n => C.g n) (fun n => iN n) hcN hsN
      (m := 2) ![a, b]
    have ha : a = iN N (xs 0) := (hxs 0).symm
    have hb : b = iN N (xs 1) := (hxs 1).symm
    rw [ha, hb, hΦ, hΦ] at hab
    have := (C.seq N).e.injective (hinjP N hab)
    rw [ha, hb, this]
  have Φsurj : Function.Surjective Φ := by
    intro d
    obtain ⟨n, y, rfl⟩ := hsP d
    refine ⟨iN (n + 1) (C.f n y), ?_⟩
    rw [hΦ, C.hef n, hcP]
  have hfun : ∀ {m} (F : L.Functions m) (x : Fin m → DN),
      Φ (@funMap (L.sum E₁) DN S₁ m (Sum.inl F) x) =
        @funMap (L.sum E₂) DP S₂P m (Sum.inl F) (Φ ∘ x) := by
    intro m F x
    obtain ⟨N, xs, hxs⟩ := exists_tuple (fun n => C.g n) (fun n => iN n) hcN hsN x
    have hx : x = iN N ∘ xs := funext fun j => (hxs j).symm
    subst hx
    have e1 : Φ ∘ (iN N ∘ xs) = iP N ∘ ((C.seq N).e ∘ xs) := funext fun j => hΦ N (xs j)
    rw [e1, ← (iN N).map_fun (Sum.inl F) xs, hΦ]
    have e2 := (C.seq N).e.map_fun F xs
    have e3 := (iP N).map_fun (Sum.inl F) ((C.seq N).e ∘ xs)
    exact (congrArg (iP N) e2).trans e3
  have hrel : ∀ {m} (R : L.Relations m) (x : Fin m → DN),
      @RelMap (L.sum E₁) DN S₁ m (Sum.inl R) x ↔
        @RelMap (L.sum E₂) DP S₂P m (Sum.inl R) (Φ ∘ x) := by
    intro m R x
    obtain ⟨N, xs, hxs⟩ := exists_tuple (fun n => C.g n) (fun n => iN n) hcN hsN x
    have hx : x = iN N ∘ xs := funext fun j => (hxs j).symm
    subst hx
    have e1 : Φ ∘ (iN N ∘ xs) = iP N ∘ ((C.seq N).e ∘ xs) := funext fun j => hΦ N (xs j)
    rw [e1, (iN N).map_rel (Sum.inl R) xs]
    have e2 := (C.seq N).e.map_rel R xs
    have e3 := (iP N).map_rel (Sum.inl R) ((C.seq N).e ∘ xs)
    exact e2.symm.trans e3.symm
  let Φe : DN ≃ DP := Equiv.ofBijective Φ ⟨Φinj, Φsurj⟩
  let S₂ : (L.sum E₂).Structure DN := @Equiv.inducedStructure (L.sum E₂) DP DN S₂P Φe.symm
  have hne : Nonempty DN := ⟨iN 0 (Classical.choice (C.seq 0).nN)⟩
  have hT₁ : @Theory.Model _ DN S₁ T₁ := ((iN 0).theory_model_iff T₁).1 h₁
  have hDP : @Theory.Model _ DP S₂P T₂ := ((iP 0).theory_model_iff T₂).1 h₂
  have hT₂ : @Theory.Model _ DN S₂ T₂ := by
    have : Nonempty DP := ⟨Φ (Classical.choice hne)⟩
    letI := S₂P
    letI := S₂
    haveI := hDP
    exact StrongHomClass.theory_model (Equiv.inducedStructureEquiv Φe.symm)
  have hL : @LHom.reduct _ _ (LHom.sumInl : L →ᴸ L.sum E₂) DN S₂ =
      @LHom.reduct _ _ (LHom.sumInl : L →ᴸ L.sum E₁) DN S₁ := by
    unfold LHom.reduct
    congr 1
    · funext m F x
      show Φe.symm (@funMap (L.sum E₂) DP S₂P m (Sum.inl F) (Φ ∘ x)) = @funMap (L.sum E₁) DN S₁ m (Sum.inl F) x
      rw [← hfun]
      exact Φe.symm_apply_apply _
    · funext m R x
      show @RelMap (L.sum E₂) DP S₂P m (Sum.inl R) (Φe ∘ x) = _
      exact propext (hrel R x).symm
  refine ⟨DN, hne, (LHom.sumInl : L →ᴸ L.sum E₁).reduct DN,
    (LHom.sumInr : E₁ →ᴸ L.sum E₁).reduct DN, (LHom.sumInr : E₂ →ᴸ L.sum E₂).reduct DN, ?_, ?_⟩
  · exact (model_sum_iff S₁ T₁).1 hT₁
  · have := (model_sum_iff S₂ T₂).1 hT₂
    rw [hL] at this
    exact this


theorem exists_triple (T₁ : (L.sum E₁).Theory) (T₂ : (L.sum E₂).Theory)
    (h₁ : T₁.IsSatisfiable) (h₂ : T₂.IsSatisfiable)
    (hsep : ¬ ∃ φ : L.Sentence,
        T₁ ⊨ᵇ (LHom.sumInl : L →ᴸ L.sum E₁).onSentence φ ∧
        T₂ ⊨ᵇ ((LHom.sumInl : L →ᴸ L.sum E₂).onSentence φ).not) :
    ∃ (X : Type (max u v)) (_ : Nonempty X) (_ : L.Structure X) (_ : E₁.Structure X)
      (_ : E₂.Structure X), X ⊨ T₁ ∧ X ⊨ T₂ := by
  obtain ⟨M₁, M₂, hM⟩ := EquivModelsAux.exists_models_equiv T₁ T₂ h₁ h₂ hsep
  have := M₁.nonempty'
  have := M₂.nonempty'
  let _ : L.Structure M₁ := (LHom.sumInl : L →ᴸ L.sum E₁).reduct M₁
  obtain ⟨P₀, sP₀, gP, e₀, -⟩ := exists_elementary_step (LHom.sumInl : L →ᴸ L.sum E₂)
    (ι := PEmpty.{max u v + 1}) (N := M₂) (P := M₁) (fun e => e.elim) (fun e => e.elim)
    (fun ψ => by
      have := hM (ψ.relabel (fun e => (e.elim : Empty)))
      rw [LHom.realize_onSentence, LHom.realize_onSentence] at this
      simp only [Sentence.Realize, Formula.realize_relabel] at this
      convert this using 2 <;> exact funext fun e => e.elim)
  have hP₀ : @Theory.Model _ P₀ sP₀ T₂ := by
    have : Nonempty P₀ := ⟨gP (Classical.choice this)⟩
    exact (gP.theory_model_iff T₂).1 M₂.is_model
  have : Nonempty P₀ := ⟨gP (Classical.choice (M₂.nonempty'))⟩
  let S₀ : Stage L E₁ E₂ := ⟨M₁, M₁.struc, inferInstance, P₀, sP₀, inferInstance, e₀⟩
  choose next g f h hfe hef using round (L := L) (E₁ := E₁) (E₂ := E₂)
  let C : Chain L E₁ E₂ :=
    { seq := fun n => Nat.rec S₀ (fun _ S => next S) n
      g := fun n => g _
      f := fun n => f _
      h := fun n => h _
      hfe := fun n x => hfe _ x
      hef := fun n y => hef _ y }
  exact chain_model C T₁ T₂ M₁.is_model hP₀

end Chain

/-- Robinson's joint consistency theorem (variant form). -/
theorem main : A.Statement.{u, v} := by
  intro L E₁ E₂ T₁ T₂ h₁ h₂ hsep
  exact (union_iff T₁ T₂).2 (exists_triple T₁ T₂ h₁ h₂ hsep)

end TuriMath.RobinsonJointConsistency
