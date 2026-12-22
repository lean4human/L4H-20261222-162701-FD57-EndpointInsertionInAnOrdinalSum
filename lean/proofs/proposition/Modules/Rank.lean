import Slots

open Finset

/-- Embed ranks into the slots left after removing a finite set of ranks. -/
noncomputable def rankGap {n : ℕ} (H : Finset (Fin n)) :
    Fin (n-H.card) ≃o ↥Hᶜ :=
  Hᶜ.orderIsoOfFin (by rw [card_compl,Fintype.card_fin])

theorem rankGap_compare {n : ℕ} (H : Finset (Fin n)) (v : Fin n)
    (i : Fin (n-H.card)) :
    ((rankGap H i).val < v ↔ i.val < ((Finset.Iio v) \ H).card) := by
  classical
  let T := Finset.Iio v \ H
  have hi (j : Fin (n-H.card)) :
      (rankGap H j).val ∈ T ↔ (rankGap H j).val < v := by
    simp only [T,mem_sdiff,mem_Iio]
    exact and_iff_left (mem_compl.mp (rankGap H j).property)
  constructor
  · intro h
    have hmem : ∀ j ∈ Finset.Iic i, (rankGap H j).val ∈ T := by
      intro j hj
      apply (hi j).mpr
      exact lt_of_le_of_lt (show (rankGap H j).val ≤ (rankGap H i).val from
        (rankGap H).monotone (mem_Iic.mp hj)) h
    have hcard := card_le_card (show (Finset.Iic i).image (fun j => (rankGap H j).val) ⊆ T
      from fun a ha => by
        obtain ⟨j,hj,rfl⟩ := mem_image.mp ha
        exact hmem j hj)
    rw [card_image_of_injective _ (fun a b e => (rankGap H).injective (Subtype.ext e)),
      Fin.card_Iic] at hcard
    change i.val + 1 ≤ ((Finset.Iio v) \ H).card at hcard
    omega
  · intro h
    by_contra hnot
    let f (a : T) : Fin (n-H.card) :=
      (rankGap H).symm ⟨a.val,mem_compl.mpr (mem_sdiff.mp a.property).2⟩
    have hinj : Function.Injective f := by
      intro a b hab
      exact Subtype.ext (congrArg (fun z : ↥Hᶜ => z.val) ((rankGap H).symm.injective hab))
    have hsub : Finset.univ.image f ⊆ Finset.Iio i := by
      intro a ha
      obtain ⟨z,_,rfl⟩ := mem_image.mp ha
      have hz : z.val < v := mem_Iio.mp (mem_sdiff.mp z.property).1
      apply mem_Iio.mpr
      apply (rankGap H).lt_iff_lt.mp
      change rankGap H ((rankGap H).symm ⟨z.val,_⟩) < rankGap H i
      rw [OrderIso.apply_symm_apply]
      change z.val < (rankGap H i).val
      exact lt_of_lt_of_le hz (le_of_not_gt hnot)
    have hcard := card_le_card hsub
    rw [card_image_of_injective _ hinj,card_univ,Fintype.card_coe,Fin.card_Iio] at hcard
    change ((Finset.Iio v) \ H).card ≤ i.val at hcard
    omega

theorem card_before_single {n : ℕ} (v : Fin n) :
    (Finset.Iio v \ {v}).card = v.val := by
  have h : Finset.Iio v \ {v} = Finset.Iio v := by
    ext i
    simp only [mem_sdiff,mem_Iio,mem_singleton]
    exact and_iff_left_of_imp ne_of_lt
  rw [h,Fin.card_Iio]

theorem card_before_pair {n : ℕ} (a b : Fin n) :
    (Finset.Iio a \ {a,b}).card = a.val - (if b<a then 1 else 0) := by
  have h : Finset.Iio a \ {a,b} = (Finset.Iio a).erase b := by
    ext i
    simp only [mem_sdiff,mem_Iio,mem_insert,mem_singleton,mem_erase,not_or]
    constructor
    · rintro ⟨ha,_,hb⟩
      exact ⟨hb,ha⟩
    · rintro ⟨hb,ha⟩
      exact ⟨ha,ha.ne,hb⟩
  rw [h]
  by_cases hb : b < a
  · rw [card_erase_of_mem (mem_Iio.mpr hb),Fin.card_Iio,ite_eq_left hb]
  · rw [erase_eq_of_notMem (fun h => hb (mem_Iio.mp h)),Fin.card_Iio,ite_eq_right hb,Nat.sub_zero]
