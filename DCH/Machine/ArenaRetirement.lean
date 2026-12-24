module

public import DCH.Machine.ArenaAllocation
import Mathlib.Tactic

/-! Removing one owned row updates its two neighbors and frees the row.
The scratch registers retain the old neighbor addresses during the edit. -/
@[expose] public section
noncomputable section
namespace DCH.PointerMachine.Arena
open RecordFields HeapFrame Merger.Physical.BridgeCode
open scoped Classical

def detach (r : Fin R) : Code R F :=
  .seq (load (port r) (before F) (prev R)) <|
  .seq (load (port r) (after F) (next R)) <|
  .seq (patchLink (prev R) 1 (next R)) <|
  .seq (patchLink (next R) 0 (prev R)) <|
  .branch (.equal (prev R) (null R)) (assign (.copy (next R) (head R))) (assign (.copy (head R) (head R)))

def release (r : Fin R) : Routine (R+4) (F+2) :=
  .seq (head R) ((detach r).code (head R)) (freePtr (port r))

def neighbors (regs : Fin (R+4)→Word) (l n : Word) :=
  Function.update (Function.update regs (prev R) l) (next R) n

def without (regs : Fin (R+4)→Word) (pre post : List ℕ) :=
  Function.update (neighbors regs (back pre .nil) (front post .nil)) (head R) (front (pre++post) .nil)

theorem extra_ne {j k : Fin 4} (ne : j≠k) : Fin.natAdd R j ≠ Fin.natAdd R k := (Fin.natAdd_inj R).not.mpr ne

theorem loadLink_exec (regs : Fin (R+4)→Word) (e : Extra 2) {h : Rows F} (slot dst : Fin (R+4))
    (field : Fin 2) {a : ℕ} (at_ : regs slot=.ptr a) (live : a∈h) :
    (load slot (Fin.natAdd F field) dst : Code R F).exec (wrap regs e h)=
      some (wrap (Function.update regs dst (e a field)) e h) := by
  obtain ⟨v,rd⟩ := Finmap.mem_iff.mp live
  simp [load,wrap,Script.exec,Atom.exec,at_,rd,Store.put]

private theorem back_exists (xs : List ℕ) (a : ℕ) : ∃ i, back (a::xs) .nil=.ptr i := by
  exact ⟨_,by rw [back,List.getLast?_cons];rfl⟩

theorem release_runs (regs : Fin (R+4)→Word) (e : Extra 2) (h : Rows F) (pre post : List ℕ) (r : Fin R)
    (a : ℕ) (owned : Resident h e (pre++a::post)) (addr : regs (port r)=.ptr a)
    (first : regs (head R)=front (pre++a::post) .nil) (zero : regs (null R)=.nil) :
    (release r).Runs (wrap regs e h) (wrap (without regs pre post) (unlinked e pre post) (h.erase a)) 16 h.keys.card := by
  let l := back pre .nil
  let n := front post .nil
  let v := Function.update regs (prev R) l
  let w := neighbors regs l n
  have live := owned.live (List.mem_append_right pre (List.mem_cons_self (a:=a) (l:=post)))
  have chain := ((thread_append ..).mp owned.thread).2
  have getL := loadLink_exec regs e (port r) (prev R) 0 addr live
  rw [chain.1] at getL
  change (load (port r) (before F) (prev R) : Code R F).exec _=some (wrap v e h) at getL
  have addr' : v (port r)=.ptr a := (Function.update_of_ne (port_ne r 1) ..).trans addr
  have getN := loadLink_exec v e (port r) (next R) 1 addr' live
  rw [chain.2.1] at getN
  change (load (port r) (after F) (next R) : Code R F).exec _=some (wrap w e h) at getN
  have wl : w (prev R)=l := (Function.update_of_ne (extra_ne (by decide : (1 : Fin 4)≠2)) ..).trans (Function.update_self ..)
  have wn : w (next R)=n := Function.update_self ..
  have wz : w (null R)=.nil :=
    (Function.update_of_ne (extra_ne (by decide : (3 : Fin 4)≠2)) ..).trans
      ((Function.update_of_ne (extra_ne (by decide : (3 : Fin 4)≠1)) ..).trans zero)
  have wh : w (head R)=front (pre++a::post) .nil :=
    (Function.update_of_ne (extra_ne (by decide : (0 : Fin 4)≠2)) ..).trans
      ((Function.update_of_ne (extra_ne (by decide : (0 : Fin 4)≠1)) ..).trans first)
  have left : Reachable h (w (prev R)) := by
    rw [wl];cases pre with
    | nil => exact .inl rfl
    | cons i is =>
      obtain ⟨b,hb⟩ := back_exists is i
      exact .inr ⟨b,owned.live (List.mem_append_left _ (back_mem hb.symm)),hb⟩
  have right : Reachable h (w (next R)) := by
    rw [wn];cases post with
    | nil => exact .inl rfl
    | cons i is => exact .inr ⟨i,owned.live (List.mem_append_right _ (.tail _ (.head _))),rfl⟩
  have one := patchLink_exec w e (prev R) (next R) 1 wz left
  rw [wl,wn] at one
  have two := patchLink_exec w (setLink e l 1 n) (next R) (prev R) 0 wz right
  rw [wn,wl] at two
  have ev : (detach r).exec (wrap regs e h)=some (wrap (without regs pre post) (unlinked e pre post) h) := by
    rw [detach,Script.exec,getL,Option.bind_some,Script.exec,getN,Option.bind_some,Script.exec,one,
      Option.bind_some,Script.exec,two,Option.bind_some]
    simp only [Script.exec,Comparison.target,wrap,wl,wz]
    cases pre with
    | nil =>
      simp only [l,back_nil,decide_true,Option.bind_some,ite_true]
      change some (wrap (Function.update w (head R) (w (next R))) _ h)=_
      rw [wn];rfl
    | cons i is =>
      obtain ⟨b,hb⟩ := back_exists is i
      have lh : l=.ptr b := hb
      simp only [lh,reduceCtorEq,decide_false,Option.bind_some,ite_false]
      change some (wrap (Function.update w (head R) (w (head R))) _ h)=_
      rw [wh,←lh];rfl
  have ptr : without regs pre post (port r)=.ptr a :=
    (Function.update_of_ne (port_ne r 0) ..).trans ((Function.update_of_ne (port_ne r 2) ..).trans
      ((Function.update_of_ne (port_ne r 1) ..).trans addr))
  have actual : a∈(wrap (without regs pre post) (unlinked e pre post) h).heap := by
    change a∈(heap _ h).keys;rw [keys];exact live
  have free := freePtr_runs _ _ ptr actual
  have run := Routine.seq_runs (head R) ((detach r).sound (head R) ev).1 free
  have out := run.mono (show (detach r).cost+1+1≤16 by change 14≤16;decide)
    (show max (wrap regs e h).size (wrap (without regs pre post) (unlinked e pre post) h).size≤h.keys.card by simp [wrap,Store.size])
  simpa only [release,wrap,erase] using out

end DCH.PointerMachine.Arena
