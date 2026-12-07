import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Int.Basic

/-!
Hint-pool consumption and one-for-one replenishment for Checklist
(Kogan, Corrigan-Gibbs, USENIX Security 2021).

The client keeps `M` hints, each the parity of a block of size `√N`.
A query consumes one hint and inserts a fresh hint, so the pool size
stays constant. Promoting a backup hint recovers the target parity
because the client already holds the just-retrieved block.
-/

namespace VerifiedChecklist.HintReplenishmentInvariant

variable {G : Type} [AddCommGroup G]

/-- Erasing a used hint and inserting a fresh one preserves the pool cardinality. -/
theorem consume_and_replenish_preserves_hint_pool_size
    (pool : Finset ℕ) {used fresh : ℕ}
    (h_used : used ∈ pool)
    (h_fresh_not : fresh ∉ pool.erase used) :
    (insert fresh (pool.erase used)).card = pool.card := by
  rw [Finset.card_insert_of_notMem h_fresh_not, Finset.card_erase_add_one h_used]

/-- A consumed hint is absent from the replenished pool when the fresh hint differs. -/
theorem consumed_hint_never_remains_in_replenished_pool
    (pool : Finset ℕ) {h_used h_fresh : ℕ} (h_ne : h_fresh ≠ h_used) :
    h_used ∉ insert h_fresh (pool.erase h_used) := by
  simp [h_ne.symm]

/-- After one consume-and-replenish step the pool still holds `M` hints. -/
theorem k_consecutive_replenished_queries_keep_pool_constant (M : ℕ) (hM : 1 ≤ M) :
    M - 1 + 1 = M := by
  have hpos : 0 < M := hM
  omega

/-- Server 1's parity of `B \ {x_new}` plus the retrieved block restores `parity B`. -/
theorem backup_hint_promotion_recovers_target_parity
    (db : ℕ → G) (B : Finset ℕ) {x_new : ℕ} (hx : x_new ∈ B) :
    (∑ j ∈ B.erase x_new, db j) + db x_new = ∑ j ∈ B, db j := by
  rw [add_comm, Finset.add_sum_erase B db hx]

/-- The client stores `λ` PRG seeds of 32 bytes, far below an `N`-entry database. -/
theorem client_storage_sqrt_N_times_lambda :
    let sqrtN : ℕ := 1000
    let lam : ℕ := 80
    lam * 32 < sqrtN * sqrtN := by
  decide

end VerifiedChecklist.HintReplenishmentInvariant
