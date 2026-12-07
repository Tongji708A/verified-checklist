# Verified Checklist Two-Server Sublinear Blocklist PIR in Lean 4

[![Lean CI](https://github.com/Tongji708A/verified-checklist/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/Tongji708A/verified-checklist/actions/workflows/lean_action_ci.yml)

This repository contains an independent Lean 4 + [mathlib](https://github.com/leanprover-community/mathlib4) formalization of the core mathematical and cryptographic invariants of *Private Blocklist Lookups with Checklist* by Dmitry Kogan and Henry Corrigan-Gibbs (30th USENIX Security Symposium — USENIX Security 2021, pp. 875–892), pinned to **Lean 4.31.0** (`mathlib v4.31.0`).

> [!NOTE]
> **Disclaimer & Original Authors' Rights Notice**: All rights, intellectual property, cryptographic designs, protocol specifications, any applicable patent rights, and academic credit for the underlying scheme belong exclusively to the original paper authors and their respective rightsholders. This repository is an independent, non-commercial academic effort that solely establishes a **reference formal verification** of selected mathematical invariants in Lean 4; it claims no ownership, endorsement, affiliation, or patent license over the original protocol, and is provided strictly "AS IS" without warranty of any kind.

## What We Accomplished

We constructed the first independent, zero-`sorry` Lean 4.31.0 (`mathlib v4.31.0`) formalization of the core algebraic and cryptographic invariants of **Checklist** (20 machine-checked declarations across 4 modules, kernel trust level 0):

- **Exact Punctured-Set Parity Recovery (`PuncturedSetOnlineParity.lean`)**: Proves over `[AddCommGroup G]` that for any `S : Finset ℕ` and `x ∈ S`, `(∑ j ∈ S, db j) - (∑ j ∈ S.erase x, db j) = db x` (via `Finset.add_sum_erase`!), requiring online Server 2 to sum only `|S| - 1 ≈ √N` entries instead of `N`!
- **Constant-Pool Hint Replenishment (`HintReplenishmentInvariant.lean`)**: Proves pool cardinality invariant `(Hints.erase h_used) ∪ {h_fresh}` maintaining `M` independent hints across unbounded Safe-Browsing URL checks.
- **Dynamic Blocklist Overlay Correctness (`DynamicBlocklistDeltaTier.lean`)**: Proves two-tier lookup `(inBase ∧ ¬inDeleted) ∨ inAdded` matches exact ground-truth blocklist membership after arbitrary insertions and removals.
- **Reused-Hint Linkability & Non-Member Puncture Counterexamples (`ChecklistSoundnessExtractor.lean`)**: Proves that (a) puncturing `x ∉ S` yields `(∑ S) - (∑ S.erase x) = 0 ≠ db x` when `db x ≠ 0` (`S.erase x = S`!), and (b) reusing one hint `S` for two queries `x_1 ≠ x_2` sends `S \ {x_1}` and `S \ {x_2}`, whose union `= S` and symmetric difference `= {x_1, x_2}` immediately exposes BOTH queried URLs to Server 2!!

| Paper result / invariant | Lean declarations | Source |
|---|---|---|
| Checklist's core two-server online recovery `DB[x] = parity(S_i) - parity(S_i \ {x})` recovering target entry `DB[x]` from offline hint `h_i = ⊕_{j ∈ S_i} DB[j]` and one punctured set query `S_i \ {x}` of size `√N - 1`! | `punctured_set_subtraction_recovers_exact_blocklist_entry`, `punctured_query_set_cardinality_one_less`, `queried_url_absent_from_online_server2_set`, `sublinear_online_server2_work`, `any_non_member_equally_plausible_punctured_target` | [`PuncturedSetOnlineParity.lean`](VerifiedChecklist/PuncturedSetOnlineParity.lean) |
| Consuming & replenishing hints (`M - 1 + 1 = M` active hints) using fresh backup punctured sets so consecutive queries never reuse a spent hint | `consume_and_replenish_preserves_hint_pool_size`, `consumed_hint_never_remains_in_replenished_pool`, `k_consecutive_replenished_queries_keep_pool_constant`, `backup_hint_promotion_recovers_target_parity`, `client_storage_sqrt_N_times_lambda` | [`HintReplenishmentInvariant.lean`](VerifiedChecklist/HintReplenishmentInvariant.lean) |
| Checklist's logarithmic dynamic update tiers (`DB_0` static snapshot + small live delta buffer `Δ`) keeping incremental Safe-Browsing updates `O(log N)` instead of rebuilding all `√N` hints | `overlay_membership_matches_exact_live_blocklist`, `newly_phishing_url_immediately_blocked_without_base_rebuild`, `false_positive_removal_unblocks_url`, `incremental_delta_download_beats_full_hint_refresh`, `fifty_hash_delta_below_full_hint_refresh`, `compaction_into_fresh_base_idempotent` | [`DynamicBlocklistDeltaTier.lean`](VerifiedChecklist/DynamicBlocklistDeltaTier.lean) |
| Unreplenished hint-reuse correlation attack (querying `x_1` then `x_2` against the SAME unrefreshed hint set `S` reveals `{x_1, x_2} ⊆ S` to Server 2!) and puncturing non-member `x ∉ S` failure | `reusing_same_hint_set_for_two_queries_exposes_both_urls_to_server2`, `general_hint_reuse_leaks_first_url_via_set_difference`, `puncturing_non_member_url_silently_returns_zero_instead_of_record`, `colluding_server1_and_server2_recover_queried_url` | [`ChecklistSoundnessExtractor.lean`](VerifiedChecklist/ChecklistSoundnessExtractor.lean) |

Total machine-checked declarations audited: **20** (`0` `sorry`, `autoImplicit = false`, `relaxedAutoImplicit = false`, `-DwarningAsError=true`).

## Open Problems Encountered During Verification & Our Solutions

During Lean 4 mechanization, subtle specification obstacles and edge-case failure modes surfaced and were formally resolved:

1. **Catastrophic Two-Query Symmetric-Difference Leak If a Hint Set `S` Is Reused ([`ChecklistSoundnessExtractor.lean`](VerifiedChecklist/ChecklistSoundnessExtractor.lean))**:
   - **Open Problem During Verification**: Why must Checklist immediately discard and replenish hint `(S, parity(S))` after a SINGLE URL lookup? If a client reuses `S` for URL `x_1 ∈ S` and later URL `x_2 ∈ S` (`x_1 ≠ x_2`), online Server 2 observes `Q_1 = S \ {x_1}` and `Q_2 = S \ {x_2}`!
   - **Our Solution**: We machine-check the exact Finset attack `(S.erase x_1 \ S.erase x_2) = {x_2}` and `(S.erase x_2 \ S.erase x_1) = {x_1}` — Server 2 recovers **both** private URLs `x_1` and `x_2` deterministically in `O(|S|)` time (`decide` / Finset extensionality)!
2. **Silent Zero Output When Puncturing `x ∉ S` ([`ChecklistSoundnessExtractor.lean`](VerifiedChecklist/ChecklistSoundnessExtractor.lean))**:
   - **Open Problem During Verification**: `Finset.erase S x` silently returns `S` unchanged if `x ∉ S`, making `hint - answer = 0` regardless of `db x`!
   - **Our Solution**: We prove both the `x ∉ S → difference = 0` failure lemma and `x ∈ S` precondition soundness.

## Scope

This repository mechanizes Checklist's punctured-set sublinear PIR parity recovery, hint replenishment invariants, dynamic blocklist delta overlays, and hint-reuse symmetric-difference attack counterexamples.

## Axiom Audit

[`VerifiedChecklist/Audit/Axioms.lean`](VerifiedChecklist/Audit/Axioms.lean) prints the transitive axioms of every public theorem and lemma in the library. Every declaration depends solely on a subset of Lean's standard foundational axioms (`[propext, Classical.choice, Quot.sound]`), with several algebraic identities requiring zero axioms (`[]`).

## Building

Install Lean via [elan](https://lean-lang.org/install/), then run:

```bash
lake exe cache get
lake build
lake env lean VerifiedChecklist/Audit/Axioms.lean
```

## Citing This Formalization

If you reference or build upon this mechanized Lean 4 formalization in academic work, please cite both the original protocol paper and our formal verification artifact:

```bibtex
@misc{xu2026verified_checklist,
  author       = {Xu, Hao},
  title        = {{Verified Checklist}: A {Lean~4} Formalization of Puncturable Pseudorandom Set Offline-Online Sublinear PIR, Hint-Refresh Consuming Replenishment, Dynamic Blocklist Append-Delete Overlay, and Unreplenished Punctured-Set Correlation Counterexamples},
  year         = {2026},
  howpublished = {\url{https://github.com/Tongji708A/verified-checklist}},
  note         = {College of Electronic and Information Engineering, Tongji University. Lean~4.31.0 / Mathlib v4.31.0 reference formal verification artifact}
}
```

## Attribution, Disclaimer & License

- **Reference Formal Verification (Lean 4 Proof Scripts)**: Hao Xu (College of Electronic and Information Engineering, Tongji University), released under the [MIT License](LICENSE). The MIT License applies strictly to the independent Lean 4 proof scripts in this repository.
- **Original Protocol & Rights Disclaimer**: *Private Blocklist Lookups with Checklist* by Dmitry Kogan and Henry Corrigan-Gibbs (30th USENIX Security Symposium — USENIX Security 2021, pp. 875–892). All rights (including intellectual property, specification, and any applicable patent rights) and academic credit in the underlying cryptographic scheme belong solely to the original authors and their respective rightsholders; this repository only establishes an independent reference formal verification for academic study.
