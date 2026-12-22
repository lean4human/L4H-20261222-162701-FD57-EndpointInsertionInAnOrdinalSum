import RankSplit

open Finset

variable {α : Type} [DecidableEq α] [PartialOrder α]

omit [PartialOrder α] in
theorem cut_card {Q D : Finset α} (hD : D ⊆ Q) (f : Q ≃ Fin Q.card) :
    (Finset.univ.filter (fun i : Fin Q.card => ((f.symm i : Q) : α) ∈ D)).card = D.card := by
  let emb : D ↪ Fin Q.card :=
    ⟨fun d => f ⟨d.val,hD d.property⟩,fun a b h => Subtype.ext (congrArg (fun z : Q => z.val) (f.injective h))⟩
  have he : Finset.univ.filter (fun i : Fin Q.card => ((f.symm i : Q) : α) ∈ D) =
      Finset.univ.map emb := by
    ext i
    simp only [mem_filter,mem_univ,true_and,mem_map]
    constructor
    · intro hi
      refine ⟨⟨(f.symm i).val,hi⟩,?_⟩
      change f ⟨(f.symm i).val,_⟩ = i
      exact f.apply_symm_apply i
    · rintro ⟨d,hd⟩
      rw [← hd]
      change ((f.symm (f ⟨d.val,hD d.property⟩) : Q) : α) ∈ D
      simp [d.property]
  rw [he,card_map,card_univ,Fintype.card_coe]

theorem ordinal_cut {Q D U : Finset α} (hQ : Q = D ∪ U) (_hdis : Disjoint D U)
    (hdu : ∀ d ∈ D, ∀ u ∈ U, d < u) (f : LinExt Q) (q : Q) :
    ((f.val q).val < D.card ↔ (q : α) ∈ D) := by
  classical
  let T := Finset.univ.filter (fun i : Fin Q.card => ((f.val.symm i : Q) : α) ∈ D)
  have hc : T.card = D.card := cut_card (hQ ▸ subset_union_left) f.val
  have hmem (i : Fin Q.card) : i ∈ T ↔ ((f.val.symm i : Q) : α) ∈ D := by simp [T]
  constructor
  · intro hlt
    by_contra hn
    have hu : (q : α) ∈ U := (mem_union.mp (hQ ▸ q.property)).resolve_left hn
    have hs : T ⊆ Finset.Iio (f.val q) := by
      intro i hi
      have h := f.property (f.val.symm i) q (hdu _ ((hmem i).mp hi) _ hu)
      simpa using h
    have hb := card_le_card hs
    rw [hc,Fin.card_Iio] at hb
    omega
  · intro hd
    have hs : Finset.Iic (f.val q) ⊆ T := by
      intro i hi
      apply (hmem i).mpr
      by_contra hn
      have hu : ((f.val.symm i : Q) : α) ∈ U :=
        (mem_union.mp (hQ ▸ (f.val.symm i).property)).resolve_left hn
      have hh := f.property q (f.val.symm i) (hdu _ hd _ hu)
      rw [f.val.apply_symm_apply] at hh
      exact (not_lt_of_ge (mem_Iic.mp hi)) hh
    have hb := card_le_card hs
    rw [Fin.card_Iic,hc] at hb
    change (f.val q).val + 1 ≤ D.card at hb
    omega

theorem ordinal_upper_cut {Q D U : Finset α} (hQ : Q = D ∪ U) (hdis : Disjoint D U)
    (hdu : ∀ d ∈ D, ∀ u ∈ U, d < u) (f : LinExt Q) (q : Q) :
    (D.card ≤ (f.val q).val ↔ (q : α) ∈ U) := by
  rw [← not_lt,ordinal_cut hQ hdis hdu f q]
  constructor
  · exact fun hn => (mem_union.mp (hQ ▸ q.property)).resolve_left hn
  · exact fun hu hd => Finset.disjoint_left.mp hdis hd hu

theorem lower_threshold {Q D U : Finset α} (hQ : Q = D ∪ U) (hdis : Disjoint D U)
    (hdu : ∀ d ∈ D, ∀ u ∈ U, d < u) (f : LinExt Q) (t : ℕ) :
    (∀ q : Q, (q : α) ∈ D → (f.val q).val < t) ↔ D.card ≤ t := by
  constructor
  · intro h
    by_contra hn
    have hc : D.card ≤ Q.card := card_le_card (hQ ▸ subset_union_left)
    let i : Fin Q.card := ⟨t,by omega⟩
    have hd := (ordinal_cut hQ hdis hdu f (f.val.symm i)).mp (by rw [f.val.apply_symm_apply]; exact Nat.lt_of_not_ge hn)
    have hi := h (f.val.symm i) hd
    rw [f.val.apply_symm_apply] at hi
    exact (Nat.lt_irrefl t) hi
  · intro ht q hd
    exact lt_of_lt_of_le ((ordinal_cut hQ hdis hdu f q).mpr hd) ht

theorem upper_threshold {Q D U : Finset α} (hQ : Q = D ∪ U) (hdis : Disjoint D U)
    (hdu : ∀ d ∈ D, ∀ u ∈ U, d < u) (f : LinExt Q) (t : ℕ)
    (ht : t ≤ Q.card) :
    (∀ q : Q, (q : α) ∈ U → t ≤ (f.val q).val) ↔ t ≤ D.card := by
  constructor
  · intro h
    by_contra hn
    let i : Fin Q.card := ⟨D.card,by omega⟩
    have hu := (ordinal_upper_cut hQ hdis hdu f (f.val.symm i)).mp (by rw [f.val.apply_symm_apply])
    have hi := h (f.val.symm i) hu
    rw [f.val.apply_symm_apply] at hi
    exact hn hi
  · intro h q hu
    exact le_trans h ((ordinal_upper_cut hQ hdis hdu f q).mpr hu)
