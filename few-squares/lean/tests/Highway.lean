module
import all Challenge
open AntSurgery
partial def walk (a : World) (n : Nat) (acc : Array (Bool × Square × Nat)) : Array (Bool × Square × Nat) :=
  if n = 0 then acc else walk (step a) (n - 1) (acc.push (a.black a.pos, a.pos, a.dir.val))
#eval
  let w := walk (start []) 10700 #[]
  let r := fun i => (w[i]!).1
  let p := fun i => (w[i]!).2.1
  (p 1, p 2, p 3, r 9976 == r 10080, (List.range 500).all (fun i => r (9977+i) == r (10081+i)), p 9977, p 10081, (List.range 500).all (fun i => p (10081+i) == plus (p (9977+i)) ((p 10081).1-(p 9977).1,(p 10081).2-(p 9977).2)))
