import PureVeirTest.ReuseJp.Count
import PureVeirTest.BorrowRet.Progs
import PureVeirTest.RcNumR.Progs
import PureVeirTest.Corpus.CorpusDefects
import PureVeirTest.Corpus.CorpusRegress
import PureVeirTest.Corpus.BuiltinsCheck

/-! # Old rule and new rule of the real pass on the smaller modules of programs -/

set_option compiler.extract_closed false

rr_counts 0/1 [PureVeirTest.BorrowRet.Progs, PureVeirTest.RcNumR.Progs, PureVeirTest.Corpus.CorpusDefects,
  PureVeirTest.Corpus.CorpusRegress, PureVeirTest.Corpus.BuiltinsCheck]
