import Insertion

open Finset
variable {α : Type} [DecidableEq α] [PartialOrder α]

noncomputable def splitElements {S Q : Finset α} {B : Type} (hQ : Q ⊆ S)
    (p : B ↪ α) (hp : ∀ b, p b ∈ S) (hd : ∀ b, p b ∉ Q)
    (hc : ∀ a ∈ S, a ∈ Q ∨ ∃ b, p b = a) : (Q ⊕ B) ≃ S := by
  let f : Q ⊕ B → S := Sum.elim (fun q => ⟨q.val,hQ q.property⟩) (fun b => ⟨p b,hp b⟩)
  apply Equiv.ofBijective f
  constructor
  · rintro (a|a) (b|b) h
    · exact congrArg Sum.inl (Subtype.ext (congrArg (fun z : S => z.val) h))
    · have he : a.val = p b := congrArg (fun z : S => z.val) h
      exact (hd b (he ▸ a.property)).elim
    · have he : p a = b.val := congrArg (fun z : S => z.val) h
      exact (hd a (he.symm ▸ b.property)).elim
    · exact congrArg Sum.inr (p.injective (congrArg (fun z : S => z.val) h))
  · intro z
    rcases hc z.val z.property with hz|⟨b,hb⟩
    · exact ⟨.inl ⟨z.val,hz⟩,rfl⟩
    · exact ⟨.inr b,Subtype.ext hb⟩

omit [DecidableEq α] [PartialOrder α] in
theorem split_card {S Q : Finset α} {B : Type} [Fintype B] (e : (Q ⊕ B) ≃ S) :
    S.card = Q.card + Fintype.card B := by
  simpa only [Fintype.card_sum,Fintype.card_coe] using Fintype.card_congr e.symm

omit [PartialOrder α] in
theorem mem_base {s : Finset α} {x y a : α} :
    a ∈ sQ s x y ↔ a ≠ y ∧ a ≠ x ∧ a ∈ s := by
  simp [sQ,mem_erase]

omit [DecidableEq α] [PartialOrder α] in
def endpointEmbedding {x y : α} (hxy : x ≠ y) : Bool ↪ α where
  toFun b := if b then y else x
  inj' := by
    intro a b h
    cases a <;> cases b <;> simp_all

noncomputable def twoElements {s : Finset α} {x y : α}
    (hx : x ∈ s) (hy : y ∈ s) (hxy : x ≠ y) : (sQ s x y ⊕ Bool) ≃ s :=
  splitElements (fun _ h => (mem_base.mp h).2.2) (endpointEmbedding hxy)
    (by intro b; cases b <;> assumption)
    (by
      intro b
      cases b
      · change x ∉ sQ s x y
        simp [mem_base]
      · change y ∉ sQ s x y
        simp [mem_base])
    (by
      intro a ha
      by_cases hx' : a = x
      · exact Or.inr ⟨false,hx'.symm⟩
      by_cases hy' : a = y
      · exact Or.inr ⟨true,hy'.symm⟩
      exact Or.inl (mem_base.mpr ⟨hy',hx',ha⟩))

noncomputable def lastElement {s : Finset α} {x y : α}
    (hy : y ∈ s) (hxy : x ≠ y) : (sQ s x y ⊕ Unit) ≃ (s.erase x : Finset α) :=
  splitElements (fun _ h => mem_erase.mpr ⟨(mem_base.mp h).2.1,(mem_base.mp h).2.2⟩)
    ⟨fun _ => y,fun a b _ => Subsingleton.elim a b⟩
    (fun _ => mem_erase.mpr ⟨hxy.symm,hy⟩)
    (by intro b; change y ∉ sQ s x y; simp [mem_base])
    (by
      intro a ha
      by_cases h : a = y
      · exact Or.inr ⟨(),h.symm⟩
      exact Or.inl (mem_base.mpr ⟨h,(mem_erase.mp ha).1,(mem_erase.mp ha).2⟩))

noncomputable def firstElement {s : Finset α} {x y : α}
    (hx : x ∈ s) (hxy : x ≠ y) : (sQ s x y ⊕ Unit) ≃ (s.erase y : Finset α) :=
  splitElements (fun _ h => mem_erase.mpr ⟨(mem_base.mp h).1,(mem_base.mp h).2.2⟩)
    ⟨fun _ => x,fun a b _ => Subsingleton.elim a b⟩
    (fun _ => mem_erase.mpr ⟨hxy,hx⟩)
    (by intro b; change x ∉ sQ s x y; simp [mem_base])
    (by
      intro a ha
      by_cases h : a = x
      · exact Or.inr ⟨(),h.symm⟩
      exact Or.inl (mem_base.mpr ⟨(mem_erase.mp ha).1,h,(mem_erase.mp ha).2⟩))

theorem twoInsertionOrder {s D U : Finset α} {x y : α}
    (h : OrdinalFamily s D U x y) :
    InsertionOrder s (sQ s x y) D U Bool (· = true)
      (twoElements h.1.1 h.1.2.1 h.1.2.2.1) := by
  rcases h with ⟨⟨hx,hy,hxy,hxmin,hymax⟩,⟨hxn,hyn⟩,_,_,_,hU,hD⟩
  constructor
  · intro q
    rfl
  · intro q b
    have hq := (mem_base.mp q.property).2.2
    cases b
    · exact iff_of_false (hxmin q.val hq) (by simp)
    · exact (hD q.val hq).trans (by simp)
  · intro q b
    have hq := (mem_base.mp q.property).2.2
    cases b
    · exact (hU q.val hq).trans (by simp)
    · exact iff_of_false (hymax q.val hq) (by simp)
  · intro b c
    cases b <;> cases c
    · exact lt_irrefl x
    · exact fun hx' => hxn (le_of_lt hx')
    · exact fun hy' => hyn (le_of_lt hy')
    · exact lt_irrefl y

theorem lastInsertionOrder {s D U : Finset α} {x y : α}
    (h : OrdinalFamily s D U x y) :
    InsertionOrder (s.erase x) (sQ s x y) D U Unit (fun _ => True)
      (lastElement h.1.2.1 h.1.2.2.1) := by
  rcases h with ⟨⟨hx,hy,hxy,hxmin,hymax⟩,_,_,_,_,hU,hD⟩
  constructor
  · intro q
    rfl
  · intro q b
    exact (hD q.val (mem_base.mp q.property).2.2).trans (by simp)
  · intro q b
    exact iff_of_false (hymax q.val (mem_base.mp q.property).2.2) (by simp)
  · intro b c
    exact lt_irrefl y

theorem firstInsertionOrder {s D U : Finset α} {x y : α}
    (h : OrdinalFamily s D U x y) :
    InsertionOrder (s.erase y) (sQ s x y) D U Unit (fun _ => False)
      (firstElement h.1.1 h.1.2.2.1) := by
  rcases h with ⟨⟨hx,hy,hxy,hxmin,hymax⟩,_,_,_,_,hU,hD⟩
  constructor
  · intro q
    rfl
  · intro q b
    exact iff_of_false (hxmin q.val (mem_base.mp q.property).2.2) (by simp)
  · intro q b
    exact (hU q.val (mem_base.mp q.property).2.2).trans (by simp)
  · intro b c
    exact lt_irrefl x
