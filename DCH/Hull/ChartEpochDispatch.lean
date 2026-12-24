module

public import DCH.Hull.ChartEpochRouted
import Mathlib.Tactic

/-! The dispatcher reads a linked list of commands, keeping the
old command address in port five for the callee to retire. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal
open PointerMachine HeapFrame Parametric IntervalTree Outer.Catalog
open Merger.Physical.BridgeCode (Script Atom ops assign)
open scoped Classical

variable {K : ℕ}

structure Driver (K : ℕ) where
  cursor : Fin K
  transact : Routine (9+K) 6
  erase : Routine (9+K) 6

namespace Driver
abbrev Row := Fin 6 → Word
variable (G : Driver K)

def flag : Script (9+K) 6 :=
  .seq (assign (.clear (port 0))) (.branch (.equal (slot G.cursor) (port 0))
    (assign (.constant 1 (port 1))) (assign (.clear (port 1))))

def fetch : Script (9+K) 6 := ops [
  .read (slot G.cursor) 0 (port 1),.read (slot G.cursor) 1 (port 2),
  .read (slot G.cursor) 2 (port 3),.read (slot G.cursor) 3 (port 4),
  .assignment (.copy (slot G.cursor) (port 5)),
  .assignment (.copy (port 1) (slot G.cursor))]

def active (K : ℕ) : Comparison (9+K) := .equal (port 1) (port 0)
def dispatch : Routine (9+K) 6 :=
  .branch (.equal (port 2) (port 0)) G.transact G.erase
def body := Routine.seq (port 0) (G.fetch.code (port 0))
  (.seq (port 0) G.dispatch (G.flag.code (port 0)))
def loop := Routine.repeatWhile (active K) (port 0) G.body
def program := Routine.seq (port 0) (G.flag.code (port 0)) G.loop

def kind : SCall → Bool
  | .publish .. => true
  | .erase _ => false

def callee (c : SCall) := if kind c then G.transact else G.erase

structure Guard (s : Memory K 6) : Prop where
  zero : s.reg (port 0)=.nil
  test : (active K).target s=some (decide (s.extra G.cursor≠.nil))

theorem flag_runs (s : Memory K 6) :
    ∃t,(G.flag.code (port 0)).Runs s t 4 s.size ∧ t.heap=s.heap ∧ t.extra=s.extra ∧ G.Guard t := by
  let found := if s.reg (slot G.cursor)=.nil then Word.scalar 1 else Word.nil
  let t := (s.put (port 0) .nil).put (port 1) found
  have ev : G.flag.exec s=some t := by
    by_cases h : s.reg (slot G.cursor)=.nil <;>
      simp [flag,assign,Script.exec,Atom.exec,Comparison.target,Assignment.eval,Store.put,
        Function.update_of_ne (slot_ne _ _),h,t,found]
  have eq : t.extra=s.extra := by
    funext i
    change t.reg (slot i)=s.reg (slot i)
    simp [t,Store.put,Function.update_of_ne (slot_ne _ _)]
  refine ⟨_,(G.flag.sound (port 0) ev).1,rfl,eq,rfl,?_⟩
  rw [eq]
  change some (decide (found=Word.nil))=some (decide (s.reg (slot G.cursor)≠.nil))
  by_cases h : s.reg (slot G.cursor)=.nil <;> simp [found,h]

def loaded (s : Memory K 6) (i : ℕ) (r : Row) :=
  (((((s.put (port 1) (r 0)).put (port 2) (r 1)).put (port 3) (r 2)).put (port 4) (r 3)).put
    (port 5) (.ptr i)).put (slot G.cursor) (r 0)

theorem fetch_runs (s : Memory K 6) {i r} (ptr : s.extra G.cursor=.ptr i)
    (rd : s.heap.lookup i=some r) :
    (G.fetch.code (port 0)).Runs s (G.loaded s i r) 12 s.size := by
  change s.reg (slot G.cursor)=_ at ptr
  have ev : G.fetch.exec s=some (G.loaded s i r) := by
    simp [fetch,ops,Script.exec,Atom.exec,Assignment.eval,Store.put,
      Function.update_of_ne (slot_ne _ _),port_diff,ptr,rd,loaded]
  exact (G.fetch.sound (port 0) ev).1

theorem loaded_ports (s : Memory K 6) (i : ℕ) (r : Row) :
    let t := G.loaded s i r
    t.heap=s.heap ∧ t.extra=Function.update s.extra G.cursor (r 0) ∧
      t.reg (port 0)=s.reg (port 0) ∧ t.reg (port 1)=r 0 ∧ t.reg (port 2)=r 1 ∧
      t.reg (port 3)=r 2 ∧ t.reg (port 4)=r 3 ∧ t.reg (port 5)=.ptr i := by
  refine ⟨rfl,?_,?_⟩
  · funext a
    change (G.loaded s i r).reg (slot a)=_
    by_cases eq : a=G.cursor
    · subst a;simp [loaded,Store.put]
    · rw [Function.update_of_ne eq]
      change _=s.reg (slot a)
      simp [loaded,Store.put,Function.update_of_ne (slot_ne _ _),
        Function.update_of_ne (Roster.different eq)]
  · simp [loaded,Store.put,port_diff,Function.update_of_ne (Ne.symm (slot_ne _ _))]

theorem dispatch_runs {s t : Memory K 6} {i r c cost peak} (guard_ : G.Guard s)
    (tag : decide ((r : Row) 1=.nil)=kind c)
    (go : (G.callee c).Runs (G.loaded s i r) t cost peak) :
    G.dispatch.Runs (G.loaded s i r) t (cost+1) peak := by
  obtain ⟨_,_,zero,_,bit,_⟩ := G.loaded_ports s i r
  have check : (Comparison.equal (port 2) (port 0)).target (G.loaded s i r)=some (kind c) := by
    simp only [Comparison.target,zero,guard_.zero,bit,tag]
  exact (Routine.branch_runs (P:=G.transact) (Q:=G.erase) check go).mono le_rfl
    (max_le go.input_size le_rfl)

end Driver
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal
