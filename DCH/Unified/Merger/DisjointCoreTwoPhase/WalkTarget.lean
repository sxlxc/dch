module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.Exhaust
public import DCH.Unified.Merger.DisjointCoreTwoPhase.CrossingEmit
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase.Walk
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Split)
open FingerTree24Mut (Step)
open DCH.Unified.JoinDelete
open scoped Classical

/-- Only inverted endpoints use the stop field as an optional *source cache*.
An awaiting endpoint instead carries a locator for the ray sweep. -/
def target (s : State) (z : SiteData) (b : Bool) := field s.heap (boundary z b).addr 3

def readTarget (b : Bool) : Step R_tp 10 := .seq
  (.read (port 0) (if b then 3 else 2) (port 2)) (.read (port 2) 3 (slot (arg 7)))

def aimed (s : State) (z : SiteData) (b : Bool) :=
  (s.put (port 2) (.ptr (boundary z b).addr)).put (slot (arg 7)) (target s z b)

def chooseHit (b : Bool) (hit : Machine) : Machine :=
  .seq (port 27) ((readTarget b).toRoutine (port 27))
    (ifEq (slot (arg 7)) (slot (arg 9)) (allReversed b) hit)

def dispatch (b : Bool) : Machine := chooseHit b (Crossing.emit b)

variable {s t : State} {z : SiteData} {b : Bool} {p q l r w : Word} {f : Heap} {n : ℕ}

theorem aimed_target (s : State) (z : SiteData) (b : Bool) :
    saved (aimed s z b) (arg 7) = target s z b := Function.update_self ..

theorem aimed_keep (s : State) (z : SiteData) (b : Bool) (i : Fin R_core) (h : i ≠ arg 7) :
    saved (aimed s z b) i = saved s i := by
  have ne : slot i ≠ slot (arg 7) := fun eq => h (Fin.ext (Nat.add_left_cancel (congrArg Fin.val eq)))
  change (aimed s z b).reg (slot i) = _
  simp only [aimed,Store.put,Function.update_of_ne ne,Function.update_of_ne (apart _ _)]
  rfl

theorem aimed_pos (cur : (low s).reg 0 = .ptr z.addr) (b : Bool) :
    (low (aimed s z b)).reg 0 = .ptr z.addr := by
  change (aimed s z b).reg (port 0) = _
  simp +decide [aimed,Store.put]
  exact cur

theorem read_runs (cur : (low s).reg 0 = .ptr z.addr)
    (head : s.heap.lookup z.addr = some (siteRow z p q l r))
    (bound : ∃ x, s.heap.lookup (boundary z b).addr = some (boundRow (boundary z b) x)) :
    ((readTarget b).toRoutine (port 27)).Runs s (aimed s z b) 3 s.size := by
  obtain ⟨x,lk⟩ := bound
  change s.reg (port 0) = _ at cur
  have hd : siteRow z p q l r .nil (if b then 3 else 2) = .ptr (boundary z b).addr :=
    by cases b <;> rfl
  apply (Step.sound _ _ ?_).1
  simp [readTarget,Step.exec,cur,head,hd,Store.put,lk,aimed,target,field]

theorem hit_runs {k : ℕ} (cur : (low s).reg 0 = .ptr z.addr)
    (head : s.heap.lookup z.addr = some (siteRow z p q l r))
    (bound : ∃ x, s.heap.lookup (boundary z b).addr = some (boundRow (boundary z b) x))
    (zero : saved s (arg 9) = .nil) (hit : target s z b ≠ .nil)
    (run : (Crossing.emit b).Runs (aimed s z b) t k (s.size+2)) :
    (dispatch b).Runs s t (k+5) (s.size+2) := by
  have ne : saved (aimed s z b) (arg 7) ≠ saved (aimed s z b) (arg 9) := by
    rw [aimed_keep _ _ _ _ (by decide : arg 9 ≠ arg 7),zero,aimed_target]
    exact hit
  exact (Routine.seq_runs (port 27) (read_runs cur head bound)
    (ifEq_false (P:=allReversed b) ne run)).mono (by omega)
    (by change max s.size (max s.size (s.size+2)) ≤ _;omega)

theorem miss_runs (cur : (low s).reg 0 = .ptr z.addr)
    (miss : target s z b = .nil) (a : NoContact s z b p q l r w n f) (hit : Machine := Crossing.emit b) :
    ∃ t k, (chooseHit b hit).Runs s t k s.size ∧
      t.heap = tagged f (fragment z) (saved s (arg 2)) (saved s (arg 3)) ∧
      saved t = Function.update (saved (aimed s z b)) (arg 3) (.ptr z.addr) ∧
      (low t).reg 0 = w ∧ k + siteReserve (fragment z) ≤ siteReserve z + 55 := by
  have bound : ∃ x, s.heap.lookup (boundary z b).addr = some (boundRow (boundary z b) x) := by
    have rows := a.rows.lift a.part
    cases b
    · exact rows.lo
    exact rows.hi
  have res : NoContact (aimed s z b) z b p q l r w n f :=
    { a with
      anchor_ := (aimed_keep _ _ _ _ (by decide)).trans a.anchor_
      flags := (aimed_keep _ _ _ _ (by decide)).trans a.flags
      zero := (aimed_keep _ _ _ _ (by decide)).trans a.zero
      tail := (aimed_keep _ _ _ _ (by decide)).trans a.tail }
  obtain ⟨u,k,go,hp,bank,ptr,fee⟩ := allReversed_runs (aimed_pos cur b) res
  have eq : saved (aimed s z b) (arg 7) = saved (aimed s z b) (arg 9) :=
    (aimed_target ..).trans (miss.trans res.zero.symm)
  have one := read_runs cur ((swapSplit a.part).read a.head) bound
  rw [aimed_keep _ _ _ _ (by decide : arg 2 ≠ arg 7),aimed_keep _ _ _ _ (by decide : arg 3 ≠ arg 7)] at hp
  exact ⟨u,_,(Routine.seq_runs (port 27) one (ifEq_true (Q:=hit) eq go)).mono
    le_rfl (by change max s.size (max s.size s.size) ≤ _;omega),hp,bank,ptr,by omega⟩

end DCH.Unified.Merger.DisjointCoreTwoPhase.Walk
