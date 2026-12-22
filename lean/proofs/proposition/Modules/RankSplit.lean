import Rank

open Finset

def takenRanks {β : Type} [Fintype β] {n : ℕ} (p : β ↪ Fin n) : Finset (Fin n) :=
  Finset.univ.map p

theorem mem_takenRanks {β : Type} [Fintype β] {n : ℕ} (p : β ↪ Fin n) (v : Fin n) :
    v ∈ takenRanks p ↔ ∃ b, p b = v := by
  simp [takenRanks]

theorem card_takenRanks {β : Type} [Fintype β] {n : ℕ} (p : β ↪ Fin n) :
    (takenRanks p).card = Fintype.card β := by
  simp [takenRanks]

noncomputable def freeRanks {β : Type} [Fintype β] {k n : ℕ}
    (h : n = k + Fintype.card β) (p : β ↪ Fin n) :
    Fin k ≃o ↥(takenRanks p)ᶜ :=
  (Fin.castOrderIso (by rw [card_takenRanks,h,Nat.add_sub_cancel])).trans (rankGap (takenRanks p))

theorem freeRanks_lt {β : Type} [Fintype β] {n k : ℕ}
    (h : n = k + Fintype.card β) (p : β ↪ Fin n) (v : Fin n) (i : Fin k) :
    (freeRanks h p i).val < v ↔ i.val < (Finset.Iio v \ takenRanks p).card := by
  exact rankGap_compare _ _ _

noncomputable def mergeRanks {A B : Type} [Fintype B] {n k : ℕ}
    (h : n = k + Fintype.card B) (f : A ≃ Fin k) (p : B ↪ Fin n) :
    (A ⊕ B) ≃ Fin n := by
  let g : A ⊕ B → Fin n :=
    Sum.elim (fun a => (freeRanks h p (f a)).val) p
  apply Equiv.ofBijective g
  constructor
  · intro x y e
    cases x with
    | inl a =>
      cases y with
      | inl b =>
        exact congrArg Sum.inl (f.injective ((freeRanks h p).injective (Subtype.ext e)))
      | inr b =>
        have ht := (freeRanks h p (f a)).property
        apply False.elim (mem_compl.mp ht _)
        exact (mem_takenRanks p _).mpr ⟨b,e.symm⟩
    | inr a =>
      cases y with
      | inl b =>
        have ht := (freeRanks h p (f b)).property
        apply False.elim (mem_compl.mp ht _)
        exact (mem_takenRanks p _).mpr ⟨a,e⟩
      | inr b => exact congrArg Sum.inr (p.injective e)
  · intro v
    by_cases hv : v ∈ takenRanks p
    · obtain ⟨b,hb⟩ := (mem_takenRanks p v).mp hv
      exact ⟨Sum.inr b,hb⟩
    · obtain ⟨i,hi⟩ := (freeRanks h p).surjective ⟨v,mem_compl.mpr hv⟩
      obtain ⟨a,ha⟩ := f.surjective i
      exact ⟨Sum.inl a,by change (freeRanks h p (f a)).val = v; rw [ha,hi]⟩

theorem mergeRanks_left {A B : Type} [Fintype B] {k n : ℕ}
    (h : n = k + Fintype.card B) (f : A ≃ Fin k) (p : B ↪ Fin n) (a : A) :
    mergeRanks h f p (Sum.inl a) = (freeRanks h p (f a)).val := rfl

theorem mergeRanks_right {A B : Type} [Fintype B] {k n : ℕ}
    (h : n = k + Fintype.card B) (f : A ≃ Fin k) (p : B ↪ Fin n) (b : B) :
    mergeRanks h f p (Sum.inr b) = p b := rfl

def markedRanks {A B : Type} {n : ℕ} (g : (A ⊕ B) ≃ Fin n) : B ↪ Fin n :=
  ⟨fun b => g (.inr b),fun _ _ h => Sum.inr.inj (g.injective h)⟩

noncomputable def compressedRanks {A B : Type} [Fintype B] {k n : ℕ}
    (h : n = k + Fintype.card B) (g : (A ⊕ B) ≃ Fin n) : A ≃ Fin k := by
  let e : A → ↥(takenRanks (markedRanks g))ᶜ :=
    fun a => ⟨g (.inl a),mem_compl.mpr (fun ha => by
      obtain ⟨b,hb⟩ := (mem_takenRanks _ _).mp ha
      have he : (Sum.inr b : A ⊕ B) = Sum.inl a := g.injective hb
      cases he)⟩
  refine (Equiv.ofBijective e ⟨?_,?_⟩).trans (freeRanks h (markedRanks g)).symm.toEquiv
  · intro a₁ a₂ ha
    exact Sum.inl.inj (g.injective (congrArg (fun z : ↥(takenRanks (markedRanks g))ᶜ => z.val) ha))
  · intro z
    obtain ⟨x,hx⟩ := g.surjective z.val
    cases x with
    | inl a => exact ⟨a,Subtype.ext hx⟩
    | inr b =>
      exact False.elim (mem_compl.mp z.property ((mem_takenRanks _ _).mpr ⟨b,hx⟩))

theorem merge_compress {A B : Type} [Fintype B] {k n : ℕ}
    (h : n = k + Fintype.card B) (g : (A ⊕ B) ≃ Fin n) :
    mergeRanks h (compressedRanks h g) (markedRanks g) = g := by
  ext z
  cases z with
  | inr b => rfl
  | inl a =>
    rw [mergeRanks_left]
    simp [compressedRanks]
    rfl


theorem compressedRanks_delete {A B : Type} [Fintype B] {k n : ℕ}
    (h : n = k + Fintype.card B) (f : A ≃ Fin k) (p : B ↪ Fin n) :
    compressedRanks h (mergeRanks h f p) = f := by
  have hp : markedRanks (mergeRanks h f p) = p := by
    ext b
    rfl
  ext a
  have he := congrArg (fun e : A ⊕ B ≃ Fin n => e (Sum.inl a))
    (merge_compress h (mergeRanks h f p))
  simp only [mergeRanks_left] at he
  rw [hp] at he
  exact congrArg Fin.val ((freeRanks h p).injective (Subtype.ext he))

theorem mergeRanks_left_lt {A B : Type} [Fintype B] {k n : ℕ}
    (h : n = k + Fintype.card B) (f : A ≃ Fin k) (p : B ↪ Fin n) (a b : A) :
    mergeRanks h f p (.inl a) < mergeRanks h f p (.inl b) ↔ f a < f b := by
  exact (freeRanks h p).lt_iff_lt

theorem mergeRanks_left_right {A B : Type} [Fintype B] {k n : ℕ}
    (h : n = k + Fintype.card B) (f : A ≃ Fin k) (p : B ↪ Fin n) (a : A) (b : B) :
    mergeRanks h f p (.inl a) < mergeRanks h f p (.inr b) ↔
     (f a).val < (Finset.Iio (p b) \ takenRanks p).card := by
  exact freeRanks_lt h p (p b) (f a)

theorem mergeRanks_right_left {A B : Type} [Fintype B] {k n : ℕ}
    (h : n = k + Fintype.card B) (f : A ≃ Fin k) (p : B ↪ Fin n) (a : A) (b : B) :
    mergeRanks h f p (.inr b) < mergeRanks h f p (.inl a) ↔
     (Finset.Iio (p b) \ takenRanks p).card ≤ (f a).val := by
  have hn : mergeRanks h f p (.inl a) ≠ mergeRanks h f p (.inr b) :=
    fun e => by have he := (mergeRanks h f p).injective e; cases he
  rw [← not_lt, ← mergeRanks_left_right h f p a b]
  exact ⟨fun hab hba => (lt_asymm hab hba).elim,fun hab => lt_of_le_of_ne (le_of_not_gt hab) (Ne.symm hn)⟩

/-- A permutation of ordinary and marked elements consists of the ordinary
permutation and a distinct rank for each marked element. -/
noncomputable def mergeRanksEquiv {A B : Type} [Fintype B] {k n : ℕ}
    (h : n = k + Fintype.card B) :
    ((A ≃ Fin k) × (B ↪ Fin n)) ≃ ((A ⊕ B) ≃ Fin n) :=
  { toFun := fun fp => mergeRanks h fp.1 fp.2
    invFun := fun g => (compressedRanks h g,markedRanks g)
    left_inv := fun ⟨f,p⟩ => Prod.ext (compressedRanks_delete h f p) (by ext b; rfl)
    right_inv := merge_compress h }
