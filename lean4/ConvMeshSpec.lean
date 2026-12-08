/-
ConvMeshSpec.lean
=================
Root library barrel importing all 6 domain modules of the zero-dependency
Lean 4 v4.30.0 formal specification for `conv-mesh` v1.2.0.
`ConvMeshSpec.AxiomCheck` is intentionally excluded from the root barrel to
avoid circular imports and is compiled as an independent fail-closed audit.
-/

import ConvMeshSpec.FencingAndOCC
import ConvMeshSpec.HierarchicalSlotsAndHealth
import ConvMeshSpec.MergeQueueAndDelegation
import ConvMeshSpec.NatsRefinement
import ConvMeshSpec.MailboxCacheAndTrust
import ConvMeshSpec.Witnesses
