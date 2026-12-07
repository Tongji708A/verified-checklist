import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Abel

/-!
Online recovery for Checklist two-server punctured-set PIR
(Kogan, Corrigan-Gibbs, USENIX Security 2021).

Offline, Server 1 hands the client `hintParity S db = ∑ j ∈ S, db j`.
Online, the client looks up `x ∈ S` by sending the punctured set
`Q = S.erase x` to Server 2 and receiving
`puncturedParity = ∑ j ∈ S.erase x, db j`.
Subtracting the two parities recovers `db x`. Server 2 never observes `x`.
-/

namespace VerifiedChecklist.PuncturedSetOnlineParity

variable {G : Type} [AddCommGroup G]

/-- Offline hint from Server 1: parity of database block `S`. -/
def hintParity (S : Finset ℕ) (db : ℕ → G) : G :=
  ∑ j ∈ S, db j

/-- Online reply from Server 2 on the punctured query `S.erase x`. -/
def puncturedParity (S : Finset ℕ) (x : ℕ) (db : ℕ → G) : G :=
  ∑ j ∈ S.erase x, db j

/-- Subtracting the punctured parity from the offline hint recovers `db x`. -/
theorem punctured_set_subtraction_recovers_exact_blocklist_entry
    (db : ℕ → G) (S : Finset ℕ) {x : ℕ} (hx : x ∈ S) :
    (∑ j ∈ S, db j) - (∑ j ∈ S.erase x, db j) = db x := by
  rw [← Finset.add_sum_erase S db hx]
  abel

/-- The online query is one element shorter than the offline block. -/
theorem punctured_query_set_cardinality_one_less
    (S : Finset ℕ) {x : ℕ} (hx : x ∈ S) :
    (S.erase x).card + 1 = S.card :=
  Finset.card_erase_add_one hx

/-- Online Server 2 receives `Q = S.erase x`, which does not contain `x`. -/
theorem queried_url_absent_from_online_server2_set (S : Finset ℕ) (x : ℕ) :
    x ∉ S.erase x :=
  Finset.notMem_erase x S

/-- For `N = 10^6` blocked URLs and blocks of size `√N = 1000`,
Server 2 touches `(√N - 1) · √N` entries, strictly less than a linear scan. -/
theorem sublinear_online_server2_work :
    let N : ℕ := 1000000
    let setSize : ℕ := 1000
    (setSize - 1) * setSize < N := by
  decide

/-- Any index outside `Q` is an equally plausible punctured target:
reinserting it and erasing it again yields `Q`. -/
theorem any_non_member_equally_plausible_punctured_target
    (Q : Finset ℕ) {y1 y2 : ℕ} (hy1 : y1 ∉ Q) (hy2 : y2 ∉ Q) :
    (insert y1 Q).erase y1 = Q ∧ (insert y2 Q).erase y2 = Q := by
  simp [hy1, hy2]

end VerifiedChecklist.PuncturedSetOnlineParity
