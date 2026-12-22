import Target
import Mathlib

/-- Rank insertion data. The two endpoint ranks are distinct, and after deleting
the other endpoint the first may be inserted before the first upper element
and the last may be inserted after the last lower element. -/
def EndpointSlots (k m : ℕ) : Type :=
  {a : Fin (k+m+2) × Fin (k+m+2) //
    a.1 ≠ a.2 ∧ a.1.val - (if a.2 < a.1 then 1 else 0) ≤ k ∧
      k ≤ a.2.val - (if a.1 < a.2 then 1 else 0)}

theorem EndpointSlots.classify {k m : ℕ} {a b : Fin (k+m+2)} :
    (a ≠ b ∧ a.val-(if b<a then 1 else 0) ≤ k ∧
      k ≤ b.val-(if a<b then 1 else 0)) ↔
    (a.val ≤ k ∧ k+1 ≤ b.val) ∨ (a.val=k+1 ∧ b.val=k) := by
  by_cases h : a < b
  · have he : ¬ b<a := Nat.not_lt_of_ge h.le
    simp only [h,he,ite_true,ite_false,Nat.sub_zero]
    have hh : a.val < b.val := h
    omega
  · by_cases h' : b < a
    · simp only [h,h',ite_true,ite_false,Nat.sub_zero]
      have hh : b.val < a.val := h'
      omega
    · have e : a=b := le_antisymm (le_of_not_gt h') (le_of_not_gt h)
      subst b
      simp
      omega

noncomputable def endpointSlotsEquiv (k m : ℕ) :
    EndpointSlots k m ≃ ((Fin (k+1) × Fin (m+1)) ⊕ Unit) := by
  classical
  let f : ((Fin (k+1) × Fin (m+1)) ⊕ Unit) → EndpointSlots k m :=
    fun z => match z with
      | .inl (a,b) =>
        ⟨(⟨a.val,by have := a.isLt; omega⟩,⟨k+1+b.val,by have := b.isLt; omega⟩),
          EndpointSlots.classify.mpr (Or.inl ⟨by change a.val ≤ k; have := a.isLt; omega,by change k+1 ≤ k+1+b.val; omega⟩)⟩
      | .inr _ => ⟨(⟨k+1,by omega⟩,⟨k,by omega⟩),
          EndpointSlots.classify.mpr (Or.inr ⟨rfl,rfl⟩)⟩
  apply (Equiv.ofBijective f ⟨?_,?_⟩).symm
  · intro a b h
    have hx := congrArg (fun z : EndpointSlots k m => z.val.1.val) h
    have hy := congrArg (fun z : EndpointSlots k m => z.val.2.val) h
    rcases a with ⟨a₁,a₂⟩ | ⟨⟩ <;> rcases b with ⟨b₁,b₂⟩ | ⟨⟩
    · apply congrArg Sum.inl
      apply Prod.ext
      · exact Fin.ext hx
      · apply Fin.ext
        change k+1+a₂.val = k+1+b₂.val at hy
        change a₂.val=b₂.val
        omega
    · have := a₁.isLt
      dsimp [f] at hx
      omega
    · have := b₁.isLt
      dsimp [f] at hx
      omega
    · rfl
  · rintro ⟨⟨a,b⟩,hp⟩
    have hs := EndpointSlots.classify.mp hp
    dsimp only at hs
    rcases hs with ⟨ha,hb⟩|⟨ha,hb⟩
    · have hbn := b.isLt
      let i : Fin (k+1) := ⟨a.val,by omega⟩
      let j : Fin (m+1) := ⟨b.val-(k+1),by omega⟩
      refine ⟨Sum.inl (i,j),Subtype.ext (Prod.ext (Fin.ext rfl) (Fin.ext ?_))⟩
      change k+1+(b.val-(k+1))=b.val
      omega
    · exact ⟨Sum.inr (),Subtype.ext (Prod.ext (Fin.ext ha.symm) (Fin.ext hb.symm))⟩

theorem endpointSlots_count (k m : ℕ) :
    Nat.card (EndpointSlots k m) = (k+1)*(m+1)+1 := by
  rw [Nat.card_congr (endpointSlotsEquiv k m),Nat.card_sum,Nat.card_prod]
  simp
