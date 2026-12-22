import Cut

open Finset
variable {α : Type} [DecidableEq α] [PartialOrder α]

/-- The part of a rank interval occupied by ordinary elements. -/
def ranksBefore {B : Type} [Fintype B] {n : ℕ} (p : B ↪ Fin n) (b : B) : ℕ :=
  (Finset.Iio (p b) \ takenRanks p).card

theorem ranksBefore_le {B : Type} [Fintype B] {n k : ℕ}
    (h : n = k + Fintype.card B) (p : B ↪ Fin n) (b : B) :
    ranksBefore p b ≤ k := by
  have hs : Finset.Iio (p b) \ takenRanks p ⊆ (takenRanks p)ᶜ :=
    fun i hi => mem_compl.mpr (mem_sdiff.mp hi).2
  have hc := card_le_card hs
  rw [card_compl,Fintype.card_fin,card_takenRanks] at hc
  unfold ranksBefore
  omega

/-- The marked elements may only have predecessors in the lower block or
successors in the upper block, according to their endpoint role. -/
structure InsertionOrder (S Q D U : Finset α) (B : Type) (last : B → Prop)
    (e : (Q ⊕ B) ≃ S) : Prop where
  ordinary : ∀ q : Q, (e (.inl q)).val = q.val
  before : ∀ (q : Q) (b : B), (e (.inl q)).val < (e (.inr b)).val ↔
    last b ∧ q.val ∈ D
  after : ∀ (q : Q) (b : B), (e (.inr b)).val < (e (.inl q)).val ↔
    ¬ last b ∧ q.val ∈ U
  marked : ∀ b c : B, ¬ (e (.inr b)).val < (e (.inr c)).val

def ValidRanks {B : Type} [Fintype B] (n k : ℕ) (last : B → Prop) :=
  {p : B ↪ Fin n // ∀ b, (last b → k ≤ ranksBefore p b) ∧
    (¬ last b → ranksBefore p b ≤ k)}

theorem merged_order_iff {S Q D U : Finset α} {B : Type} [Fintype B]
    {last : B → Prop} {e : (Q ⊕ B) ≃ S} (he : InsertionOrder S Q D U B last e)
    (hQ : Q = D ∪ U) (hd : Disjoint D U) (hdu : ∀ d ∈ D, ∀ u ∈ U, d < u)
    (h : S.card = Q.card + Fintype.card B) (f : Q ≃ Fin Q.card) (p : B ↪ Fin S.card) :
    (∀ i j : S, i.val < j.val → (e.symm.trans (mergeRanks h f p)) i <
      (e.symm.trans (mergeRanks h f p)) j) ↔
    (∃ _hf : ∀ i j : Q, i.val < j.val → f i < f j,
      ∀ b, (last b → D.card ≤ ranksBefore p b) ∧
        (¬ last b → ranksBefore p b ≤ D.card)) := by
  constructor
  · intro hg
    have hf : ∀ i j : Q, i.val < j.val → f i < f j := by
      intro i j hij
      have ht := hg (e (.inl i)) (e (.inl j)) (by rw [he.ordinary,he.ordinary]; exact hij)
      simp only [Equiv.trans_apply,Equiv.symm_apply_apply] at ht
      exact (mergeRanks_left_lt h f p i j).mp ht
    refine ⟨hf,fun b => ⟨?_,?_⟩⟩
    · intro hb
      apply (lower_threshold hQ hd hdu ⟨f,hf⟩ (ranksBefore p b)).mp
      intro q hq
      have ht := hg (e (.inl q)) (e (.inr b)) ((he.before q b).mpr ⟨hb,hq⟩)
      simp only [Equiv.trans_apply,Equiv.symm_apply_apply] at ht
      exact (mergeRanks_left_right h f p q b).mp ht
    · intro hb
      apply (upper_threshold hQ hd hdu ⟨f,hf⟩ (ranksBefore p b) (ranksBefore_le h p b)).mp
      intro q hq
      have ht := hg (e (.inr b)) (e (.inl q)) ((he.after q b).mpr ⟨hb,hq⟩)
      simp only [Equiv.trans_apply,Equiv.symm_apply_apply] at ht
      exact (mergeRanks_right_left h f p q b).mp ht
  · rintro ⟨hf,hp⟩ i j hij
    obtain ⟨i,rfl⟩ := e.surjective i
    obtain ⟨j,rfl⟩ := e.surjective j
    simp only [Equiv.trans_apply,Equiv.symm_apply_apply]
    rcases i with i|i <;> rcases j with j|j
    · apply (mergeRanks_left_lt h f p i j).mpr
      apply hf
      rwa [he.ordinary,he.ordinary] at hij
    · obtain ⟨hj,hi⟩ := (he.before i j).mp hij
      apply (mergeRanks_left_right h f p i j).mpr
      exact lt_of_lt_of_le ((ordinal_cut hQ hd hdu ⟨f,hf⟩ i).mpr hi) ((hp j).1 hj)
    · obtain ⟨hi,hj⟩ := (he.after j i).mp hij
      apply (mergeRanks_right_left h f p j i).mpr
      exact le_trans ((hp i).2 hi) ((ordinal_upper_cut hQ hd hdu ⟨f,hf⟩ j).mpr hj)
    · exact False.elim (he.marked i j hij)

noncomputable def insertionEquiv {S Q D U : Finset α} {B : Type} [Fintype B]
    {last : B → Prop} {e : (Q ⊕ B) ≃ S} (he : InsertionOrder S Q D U B last e)
    (hQ : Q = D ∪ U) (hd : Disjoint D U) (hdu : ∀ d ∈ D, ∀ u ∈ U, d < u)
    (h : S.card = Q.card + Fintype.card B) :
    LinExt Q × ValidRanks S.card D.card last ≃ LinExt S := by
  let g (fp : LinExt Q × ValidRanks S.card D.card last) : LinExt S :=
    ⟨e.symm.trans (mergeRanks h fp.1.val fp.2.val),
      (merged_order_iff he hQ hd hdu h fp.1.val fp.2.val).mpr ⟨fp.1.property,fp.2.property⟩⟩
  apply Equiv.ofBijective g
  constructor
  · intro a b hab
    have hm : mergeRanks h a.1.val a.2.val = mergeRanks h b.1.val b.2.val := by
      ext i
      have hi := congrArg (fun z : LinExt S => z.val (e i)) hab
      simpa only [g,Equiv.trans_apply,Equiv.symm_apply_apply] using congrArg Fin.val hi
    have hr : (a.1.val,a.2.val) = (b.1.val,b.2.val) := (mergeRanksEquiv h).injective hm
    exact Prod.ext (Subtype.ext (congrArg Prod.fst hr)) (Subtype.ext (congrArg Prod.snd hr))
  · intro z
    let t := e.trans z.val
    let f := compressedRanks h t
    let p := markedRanks t
    have ht : e.symm.trans (mergeRanks h f p) = z.val := by
      change e.symm.trans (mergeRanks h (compressedRanks h t) (markedRanks t)) = _
      rw [merge_compress]
      ext i
      simp [t]
    have hm := (merged_order_iff he hQ hd hdu h f p).mp (by rw [ht]; exact z.property)
    obtain ⟨hf,hp⟩ := hm
    exact ⟨(⟨f,hf⟩,⟨p,hp⟩),Subtype.ext ht⟩
