import PureVeirTest.ReuseJp.Stock
import PureVeirTest.Corpus.CorpusDefects
import PureVeirTest.Corpus.CorpusRegress

/-! # Stock Lean's places for the reuse of memory against ours: the other corpus modules -/

set_option compiler.extract_closed false

open PureVeirTest.ReuseJp

stock_counts 0/1 [PureVeirTest.Corpus.CorpusDefects, PureVeirTest.Corpus.CorpusRegress]
