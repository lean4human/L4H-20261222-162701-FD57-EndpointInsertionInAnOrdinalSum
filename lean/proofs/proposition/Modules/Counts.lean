import Domains

open Finset

theorem ranksBefore_unit {n : ℕ} (p : Unit ↪ Fin n) (b : Unit) :
    ranksBefore p b = (p ()).val := by
  cases b
  have hs : takenRanks p = {p ()} := by
    ext v
    simp only [mem_takenRanks,mem_singleton]
    exact ⟨fun ⟨⟨⟩,h⟩ => h.symm,fun h => ⟨(),h.symm⟩⟩
  unfold ranksBefore
  rw [hs,card_before_single]

theorem ranksBefore_bool {n : ℕ} (p : Bool ↪ Fin n) (b : Bool) :
    ranksBefore p b = (p b).val - (if p (!b) < p b then 1 else 0) := by
  have hs : takenRanks p = {p b,p (!b)} := by
    ext v
    simp only [mem_takenRanks,mem_insert,mem_singleton]
    constructor
    · rintro ⟨i,hi⟩
      cases b <;> cases i
      · exact Or.inl hi.symm
      · exact Or.inr hi.symm
      · exact Or.inr hi.symm
      · exact Or.inl hi.symm
    · rintro (h|h)
      · exact ⟨b,h.symm⟩
      · exact ⟨!b,h.symm⟩
  unfold ranksBefore
  rw [hs,card_before_pair]

noncomputable def validRanksDouble (k m : ℕ) :
    ValidRanks (k+m+2) k (fun b : Bool => b = true) ≃ EndpointSlots k m := by
  let g (p : ValidRanks (k+m+2) k (fun b : Bool => b = true)) : EndpointSlots k m :=
    ⟨(p.val false,p.val true),fun he => Bool.false_ne_true (p.val.injective he),by
      have h := (p.property false).2 Bool.false_ne_true
      rwa [ranksBefore_bool] at h,by
      have h := (p.property true).1 rfl
      rwa [ranksBefore_bool] at h⟩
  apply Equiv.ofBijective g
  constructor
  · intro p q h
    apply Subtype.ext
    ext b
    have h' := congrArg Subtype.val h
    cases b
    · exact congrArg (fun z : Fin (k+m+2) × Fin (k+m+2) => z.1.val) h'
    · exact congrArg (fun z : Fin (k+m+2) × Fin (k+m+2) => z.2.val) h'
  · rintro ⟨⟨a,b⟩,hab,ha,hb⟩
    let p : Bool ↪ Fin (k+m+2) :=
      ⟨fun t => if t then b else a,by intro i j h; cases i <;> cases j <;> simp_all⟩
    have hp (t : Bool) : (t = true → k ≤ ranksBefore p t) ∧ (t ≠ true → ranksBefore p t ≤ k) := by
      rw [ranksBefore_bool]
      cases t
      · exact ⟨fun h => (Bool.false_ne_true h).elim,fun _ => ha⟩
      · exact ⟨fun _ => hb,fun h => (h rfl).elim⟩
    exact ⟨⟨p,hp⟩,rfl⟩

noncomputable def validRanksLast (k m : ℕ) :
    ValidRanks (k+m+1) k (fun _ : Unit => True) ≃ Fin (m+1) := by
  let g (i : Fin (m+1)) : ValidRanks (k+m+1) k (fun _ : Unit => True) :=
    ⟨⟨fun _ => ⟨k+i.val,by have := i.isLt; omega⟩,fun a b _ => Subsingleton.elim a b⟩,
      fun b => ⟨by intro _; rw [ranksBefore_unit]; exact Nat.le_add_right _ _,fun h => (h trivial).elim⟩⟩
  apply (Equiv.ofBijective g ⟨?_,?_⟩).symm
  · intro a b h
    have he : k + a.val = k + b.val := congrArg (fun z : ValidRanks _ k (fun _ : Unit => True) => (z.val ()).val) h
    exact Fin.ext (Nat.add_left_cancel he)
  · intro p
    have hp := (p.property ()).1 trivial
    rw [ranksBefore_unit] at hp
    have hn := (p.val ()).isLt
    refine ⟨⟨(p.val ()).val-k,by omega⟩,?_⟩
    apply Subtype.ext
    ext ⟨⟩
    change k + ((p.val ()).val-k) = (p.val ()).val
    omega

noncomputable def validRanksFirst (k m : ℕ) :
    ValidRanks (k+m+1) k (fun _ : Unit => False) ≃ Fin (k+1) := by
  let g (i : Fin (k+1)) : ValidRanks (k+m+1) k (fun _ : Unit => False) :=
    ⟨⟨fun _ => ⟨i.val,by have := i.isLt; omega⟩,fun a b _ => Subsingleton.elim a b⟩,
      fun b => ⟨False.elim,by intro _; rw [ranksBefore_unit]; exact Nat.le_of_lt_succ i.isLt⟩⟩
  apply (Equiv.ofBijective g ⟨?_,?_⟩).symm
  · intro a b h
    exact Fin.ext (congrArg (fun z : ValidRanks _ k (fun _ : Unit => False) => (z.val ()).val) h)
  · intro p
    have hp := (p.property ()).2 id
    rw [ranksBefore_unit] at hp
    refine ⟨⟨(p.val ()).val,Nat.lt_succ_of_le hp⟩,?_⟩
    apply Subtype.ext
    ext ⟨⟩
    rfl
