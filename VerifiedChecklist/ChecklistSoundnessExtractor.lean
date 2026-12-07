import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Int.Basic

/-!
Soundness boundaries for Checklist two-server punctured-set PIR
(Kogan, Corrigan-Gibbs, USENIX Security 2021).

Reusing one hint block for two private URLs lets Server 2 recover both
URLs and the whole hint by a set difference. Puncturing an index that
was never in the block returns the zero difference, so a missing
membership check reports a phishing URL as absent.
-/

namespace VerifiedChecklist.ChecklistSoundnessExtractor

/-- A client that reuses one hint `S` for two private URLs leaks both
URLs and the entire hint to Server 2. -/
theorem reusing_same_hint_set_for_two_queries_exposes_both_urls_to_server2 :
    let S : Finset ℕ := {10, 20, 30, 40}
    let Q1 : Finset ℕ := S.erase 10
    let Q2 : Finset ℕ := S.erase 30
    (Q2 \ Q1 = {10}) ∧ (Q1 \ Q2 = {30}) ∧ (Q1 ∪ Q2 = S) := by
  decide

/-- For an arbitrary hint, the second punctured query minus the first
is exactly the first private URL. -/
theorem general_hint_reuse_leaks_first_url_via_set_difference
    (S : Finset ℕ) {x1 x2 : ℕ} (hx1 : x1 ∈ S) (hx2 : x2 ∈ S) (hne : x1 ≠ x2) :
    (S.erase x2) \ (S.erase x1) = {x1} := by
  suffices ((S.erase x2) \ (S.erase x1) = {x1}) ∧ x2 ∈ S from this.1
  refine ⟨?_, hx2⟩
  ext y
  simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨_, hyS⟩, hnot⟩
    by_contra hy1
    exact hnot ⟨hy1, hyS⟩
  · rintro rfl
    refine ⟨⟨hne, hx1⟩, ?_⟩
    rintro ⟨hy1, _⟩
    exact hy1 rfl

/-- Erasing a URL that is not in the hint leaves the block unchanged, so
the parity difference is `0` even when the database marks the URL. -/
theorem puncturing_non_member_url_silently_returns_zero_instead_of_record
    (db : ℕ → ℤ) (S : Finset ℕ) {x : ℕ} (hx : x ∉ S) (hdb : db x = 1) :
    S.erase x = S ∧
      ((∑ j ∈ S, db j) - (∑ j ∈ S.erase x, db j) = 0 ∧ (0 : ℤ) ≠ db x) := by
  rw [Finset.erase_eq_of_notMem hx]
  simp [hdb]

/-- Server 1's hint minus Server 2's punctured query is exactly the URL. -/
theorem colluding_server1_and_server2_recover_queried_url
    (S : Finset ℕ) {x : ℕ} (hx : x ∈ S) :
    S \ (S.erase x) = {x} := by
  ext y
  simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_singleton]
  constructor
  · rintro ⟨hyS, hnot⟩
    by_contra hy
    exact hnot ⟨hy, hyS⟩
  · rintro rfl
    refine ⟨hx, ?_⟩
    rintro ⟨hxeq, _⟩
    exact hxeq rfl

end VerifiedChecklist.ChecklistSoundnessExtractor
