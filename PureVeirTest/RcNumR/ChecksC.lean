import PureVeirTest.RcNumR.Prem

/-!
# `a % b` that returns its argument, with the plain allocator: evaluations, see `Checks.lean`
-/

namespace PureVeirTest.RcNumR

#guard badP modLessDs ``modLessT modLessT == []
#guard badP modZeroDs ``modZeroT modZeroT == []
#guard badP modLastDs ``modLastT modLastT == []
#guard badP modCopyDs ``modCopyT modCopyT == []

end PureVeirTest.RcNumR
