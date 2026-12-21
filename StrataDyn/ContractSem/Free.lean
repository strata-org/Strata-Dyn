/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataDyn.Exec.Sem

set_option autoImplicit false

/-!
# Tags whose values hold no handle

A tag is free under `heads` (`Ty.freeBy`) if no value of it can hold a ref or a closure: its head
is neither a ref's (`0`) nor a closure's (`1`), `heads` holds of it, and each of its arguments is
free.  A list of tags is free if each of its tags is.  `FreeProps.lean` proves that every value at
a free tag holds no handle, given that the parts of such a value are at free tags.
-/

namespace Strata.Dyn.ContractSem

open Exec

@[expose] public section

mutual
/-- Whether the values of tag `t` hold no handle, where `heads h` says it of the head `h`'s
values, given free arguments.  A ref's and a closure's tags are never free. -/
def Ty.freeBy (heads : Nat → Bool) : Ty → Bool
  | .app 0 _ | .app 1 _ => false
  | .app h args => heads h && Ty.freeByList heads args
  | .list ts => Ty.freeByList heads ts

/-- `Ty.freeBy` of every tag of a list. -/
def Ty.freeByList (heads : Nat → Bool) : List Ty → Bool
  | [] => true
  | t :: ts => Ty.freeBy heads t && Ty.freeByList heads ts
end

end

end Strata.Dyn.ContractSem
