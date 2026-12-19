import Lake
open Lake DSL

package cfgz where
  leanOptions := #[
    ⟨`warningAsError, true⟩
  ]

@[default_target]
lean_lib CFGZ where
  roots := #[`CFGZ]

lean_lib AuditAxioms where
  roots := #[`AuditAxioms]
