/-! Lean definitions for symbols that kdrag declares but does not define. -/

namespace kdrag

open Classical in
/-- Some integer in `P`, if there is one. -/
noncomputable def choose (P : Int → Bool) : Int :=
  if h : ∃ n, P n then h.choose else 0

end kdrag
