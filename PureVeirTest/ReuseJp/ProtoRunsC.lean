import PureVeirTest.ReuseJp.Proto
import PureVeirTest.Corpus.CorpusDefects
import PureVeirTest.Corpus.CorpusRegress
import PureVeirTest.Corpus.BuiltinsCheck

/-! # The counts of the rules on the other corpus modules -/

set_option compiler.extract_closed false

jp_counts 0/1 [PureVeirTest.Corpus.CorpusDefects, PureVeirTest.Corpus.CorpusRegress, PureVeirTest.Corpus.BuiltinsCheck]
