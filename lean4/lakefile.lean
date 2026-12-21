import Lake
open Lake DSL

package «ConvMeshSpec» where
  moreLeanArgs := #["-DwarningAsError=true"]

@[default_target]
lean_lib «ConvMeshSpec» where
  roots := #[`ConvMeshSpec, `ConvMeshSpec.AxiomCheck]

lean_exe «trace_monitor» where
  root := `TraceMonitorMain
