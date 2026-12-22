import Target
import OrdinalCounts

theorem wishpool_solution : wishpool_target_prop := by
  intro α _ _ s D U x y h
  dsimp only
  obtain ⟨h0,h1,h2,hc⟩ := countInsertions h
  refine ⟨h0,h1,h2,?_⟩
  have hq : (numLE (sQ s x y) : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (numLE_pos' _))
  have hk : (D.card : ℝ) + 1 ≠ 0 := by positivity
  have hm : (U.card : ℝ) + 1 ≠ 0 := by positivity
  have hn : (D.card : ℝ) + (U.card : ℝ) + 2 ≠ 0 := by positivity
  unfold r R
  rw [h0,h1,h2,hc]
  push_cast
  field_simp
  ring
