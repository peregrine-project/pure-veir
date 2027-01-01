import PureVeirTest.ReuseJp.Count
import PureVeirTest.Corpus.CorpusTests

/-! # Old rule and new rule of the real pass on `CorpusTests`, second half -/

set_option compiler.extract_closed false

rr_counts 1/2 [PureVeirTest.Corpus.CorpusTests]
