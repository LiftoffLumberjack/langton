import ThinWalks

/-! `test` and its parts are programs: they run and answer. Only `r = 0` is small enough for the whole test. -/

open ThinWalks

/-- info: (false, false) -/
#guard_msgs in #eval (test 0 0, test 1 0)

/-- info: [(0, 0), (1, 0), (1, -1), (0, -1), (0, 0), (-1, 0)] -/
#guard_msgs in #eval leftSquares [] 6

/-- info: (false, true, false, true) -/
#guard_msgs in #eval (thinCheck 1 [] 4, thinCheck 2 [] 4, thinCheck 2 [(1, 0)] 6, thinCheck 3 [(1, 0)] 6)
