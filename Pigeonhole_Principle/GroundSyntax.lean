module

public import Pigeonhole_Principle.OracleProgramCodes

@[expose] public section

namespace Pigeonhole_Principle.UniversalSequence.Ground

open ExpArith

variable {M : Type*} [ExpArith M]

noncomputable def lit (a : M) : M := mPair 0 a + 1

noncomputable def app (f s t : M) : M := mPair (f+1) (mPair s t) + 1

noncomputable def atom (p s t : M) : M := mPair p (mPair s t)

end Pigeonhole_Principle.UniversalSequence.Ground
