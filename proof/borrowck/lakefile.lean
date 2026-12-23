import Lake
open Lake DSL

package borrowck

@[default_target]
lean_lib Borrowck

@[default_target]
lean_exe «borrowck-verify» where
  root := `Main
