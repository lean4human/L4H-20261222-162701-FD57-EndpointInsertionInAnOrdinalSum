import Counts

open Finset
variable {α : Type} [DecidableEq α] [PartialOrder α]

omit [DecidableEq α] in
theorem numLE_pos' (s : Finset α) : 0 < numLE s := by
  let e : s ≃ LinearExtension s := Equiv.refl s
  let _ : Fintype (LinearExtension s) := Fintype.ofEquiv s e
  let f := monoEquivOfFin (LinearExtension s)
    (show Fintype.card (LinearExtension s) = s.card from
      (Fintype.card_congr e.symm).trans (Fintype.card_coe s))
  have _ : Finite (LinExt s) := by unfold LinExt; infer_instance
  have _ : Nonempty (LinExt s) := by
    refine ⟨⟨e.trans f.symm.toEquiv,?_⟩⟩
    intro a b hab
    exact f.symm.strictMono ((toLinearExtension.monotone.strictMono_of_injective e.injective) hab)
  exact Nat.card_pos

theorem countInsertions {s D U : Finset α} {x y : α} (h : OrdinalFamily s D U x y) :
    numLE s = ((D.card+1)*(U.card+1)+1)*numLE (sQ s x y) ∧
    numLE (s.erase x) = (U.card+1)*numLE (sQ s x y) ∧
    numLE (s.erase y) = (D.card+1)*numLE (sQ s x y) ∧
    s.card = D.card+U.card+2 := by
  let Q := sQ s x y
  have hQ : Q = D ∪ U := h.2.2.1
  have hd : Disjoint D U := h.2.2.2.1
  have hdu : ∀ d ∈ D, ∀ u ∈ U, d < u := h.2.2.2.2.1
  have hcQ : Q.card = D.card+U.card := hQ ▸ card_union_of_disjoint hd
  have hc : s.card = Q.card + Fintype.card Bool := split_card (twoElements h.1.1 h.1.2.1 h.1.2.2.1)
  have hlast : (s.erase x).card = Q.card + Fintype.card Unit := split_card (lastElement h.1.2.1 h.1.2.2.1)
  have hfirst : (s.erase y).card = Q.card + Fintype.card Unit := split_card (firstElement h.1.1 h.1.2.2.1)
  have hc' : s.card = D.card + U.card + 2 := by simpa [hcQ] using hc
  have hlast' : (s.erase x).card = D.card + U.card + 1 := by simpa [hcQ] using hlast
  have hfirst' : (s.erase y).card = D.card + U.card + 1 := by simpa [hcQ] using hfirst
  have h0 := Nat.card_congr (insertionEquiv (twoInsertionOrder h) hQ hd hdu hc).symm
  have h1 := Nat.card_congr (insertionEquiv (lastInsertionOrder h) hQ hd hdu hlast).symm
  have h2 := Nat.card_congr (insertionEquiv (firstInsertionOrder h) hQ hd hdu hfirst).symm
  rw [Nat.card_prod,hc',Nat.card_congr (validRanksDouble D.card U.card),endpointSlots_count,mul_comm] at h0
  rw [Nat.card_prod,hlast',Nat.card_congr (validRanksLast D.card U.card),Nat.card_fin,mul_comm] at h1
  rw [Nat.card_prod,hfirst',Nat.card_congr (validRanksFirst D.card U.card),Nat.card_fin,mul_comm] at h2
  exact ⟨h0,h1,h2,hc'⟩
