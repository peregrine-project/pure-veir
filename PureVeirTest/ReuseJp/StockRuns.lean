import PureVeirTest.ReuseJp.Stock
import PureVeirTest.ReuseJp.Progs
import PureVeirTest.BorrowRet.Progs
import PureVeirTest.RcNumR.Progs

/-! # Stock Lean's places for the reuse of memory against ours: the programs with join points and two smaller modules -/

set_option compiler.extract_closed false

open PureVeirTest.ReuseJp

stock_counts_of tallyT clampT dropT twoT insT sharedT rareT

stock_counts 0/1 [PureVeirTest.BorrowRet.Progs, PureVeirTest.RcNumR.Progs]
