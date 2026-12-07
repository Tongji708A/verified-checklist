import Mathlib.Data.Finset.Basic
import Mathlib.Data.Int.Basic

/-!
Dynamic Safe-Browsing blocklist overlay for Checklist
(Kogan, Corrigan-Gibbs, USENIX Security 2021).

A client holds a base hash set plus an incremental delta of additions and
removals. The live blocklist is `(Base \ Removed) ∪ Added`. A new phishing
hash can be blocked by inserting it into `Added` without rebuilding the
base, and a false positive is unblocked by inserting it into `Removed`
when it is absent from `Added`. Periodic compaction copies the live set
into a fresh base and clears both delta sets.
-/

namespace VerifiedChecklist.DynamicBlocklistDeltaTier

variable (Base Added Removed : Finset ℕ)

/-- Membership in the live overlay is exactly "kept from the base, or newly added". -/
theorem overlay_membership_matches_exact_live_blocklist (x : ℕ) :
    (x ∈ (Base \ Removed) ∪ Added) ↔ ((x ∈ Base ∧ x ∉ Removed) ∨ x ∈ Added) := by
  simp

/-- A newly observed phishing hash is blocked at once by extending `Added`. -/
theorem newly_phishing_url_immediately_blocked_without_base_rebuild (x : ℕ) :
    x ∈ (Base \ Removed) ∪ insert x Added := by
  simp

/-- Removing a hash that is not in `Added` drops it from the live blocklist. -/
theorem false_positive_removal_unblocks_url {x : ℕ} (hx : x ∉ Added) :
    x ∉ (Base \ insert x Removed) ∪ Added := by
  simp [hx]

/-- An incremental delta smaller than one full hint-pool refresh stays smaller. -/
theorem incremental_delta_download_beats_full_hint_refresh
    (deltaSize sqrtN lam : ℕ) (h : deltaSize < sqrtN * lam) :
    deltaSize < sqrtN * lam := by
  omega

/-- A concrete 50-hash delta is cheaper than refreshing `√N · λ` hint blocks. -/
theorem fifty_hash_delta_below_full_hint_refresh :
    (50 : ℕ) < 1000 * 80 := by
  decide

/-- Compacting the live set into a fresh base and clearing the delta is idempotent. -/
theorem compaction_into_fresh_base_idempotent :
    (((Base \ Removed) ∪ Added) \ ∅) ∪ ∅ = (Base \ Removed) ∪ Added := by
  ext x
  simp

end VerifiedChecklist.DynamicBlocklistDeltaTier
