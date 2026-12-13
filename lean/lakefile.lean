import Lake
open Lake DSL

package NonShannonIndexCoding where
  leanOptions := #[
    ⟨`autoImplicit, false⟩
  ]

@[default_target]
lean_lib NonShannonIndexCoding where
  roots := #[`NonShannonIndexCoding]
