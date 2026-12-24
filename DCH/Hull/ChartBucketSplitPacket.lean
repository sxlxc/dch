module

public import DCH.Hull.ChartBucketSplitOne
import Mathlib.Tactic

/-! A split record is linked to the next higher overflow through its
fifth word. Its remaining payload is the four-field historical event
read by the native classifier. Page backlinks remain readable across
all previous evacuations. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Split
open PointerMachine HeapFrame IntervalTree Parametric
open Sentinels.Symbolic.RecordKeys hiding Event
open BucketMemory.Native.Historical (EventAt Preserves archive)
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Batch (Mem pin upper Ready)
open scoped Classical

structure Retained (c : Config) (h : Rows 6) (m : Fleet) (d : Rows 6) : Prop where
  keep : Preserves d h
  outside : ∀i∈d.keys,i∈c.pages ∨ i∉c.area m

def Queue (c : Config) (d : Rows 6) (fb : Row) : Word → List Event → Prop
  | w,[] => w=.nil
  | w,ev::xs => ∃i row,w=.ptr i ∧ d.lookup i=some row ∧
    EventAt c.registry c.page fb c.tag d (Sentinels.Symbolic.RecordKeys.Event.named c.tag ev) i ∧
    Queue c d fb (row 4) xs

def Events (c : Config) (h : Rows 6) (m : Fleet) (fb : Row) (head : Word) (xs : List Event) :=
  ∃d,Retained c h m d ∧ Queue c d fb head xs

variable {c : Config} {fb : Row} {epoch : Epoch} {h d k : Rows 6} {m b : Fleet} {s : Mem}

theorem Retained.after (r : Retained c h m d) {db} (step : c.step h k m b db) :
    Retained c k b d := by
  have live := Payload.kept r.keep
  refine ⟨?_,?_⟩
  · intro i row rd
    have hi := Finmap.mem_of_lookup_eq_some rd
    have same : k.lookup i=h.lookup i := (r.outside i hi).elim (step.pages i) (step.frame.rows i (live hi))
    exact same.trans (r.keep _ _ rd)
  · exact fun i hi => (r.outside i hi).imp_right (step.frame.free (live hi))

theorem Retained.saved (r : Retained c h m d) (a : At c h m epoch) : Preserves d (archive c.registry h) := by
  intro i row rd
  have outside : i∉c.registry.areaAll := by
    intro hit
    rcases r.outside i (Finmap.mem_of_lookup_eq_some rd) with page | external
    · exact Finset.disjoint_right.mp a.joint.apart
        (Finset.mem_biUnion.mpr ⟨i,page,Finset.mem_insert_self ..⟩) (Finset.mem_union_right _ hit)
    · exact external (Finset.mem_union_right _ (Finset.mem_union_right _ hit))
  simp [archive,Arena.clearedRows_lookup,outside,r.keep _ _ rd]

def load : Batch.Code := ops [.assignment (.copy (upper 0) (pin 20)),.read (upper 0) 4 (upper 0)]
def loaded (s : Mem) (row : Batch.Cell) :=
  (s.put (pin 20) (s.reg (upper 0))).put (upper 0) (row 4)
def body : Batch.Prog := .seq (upper 2) (load.code (upper 2))
  (.seq (upper 2) (program.bank 8) (Batch.mark.code (upper 2)))
def loop : Batch.Prog := Routine.repeatWhile Batch.more (upper 2) body
def cascade : Batch.Prog := .seq (upper 2) (Batch.init.code (upper 2)) loop

theorem mark_exec (s : Mem) (zero : s.reg (upper 2)=.nil) :
    Batch.mark.exec s=some (Batch.marked s) := by
  by_cases hit : s.reg (upper 0)=.nil <;>
    simp [Batch.mark,Script.exec,assign,Atom.exec,Assignment.eval,Comparison.target,zero,Batch.marked,ResidentCommands.marker,hit]

theorem body_runs {i row} (cursor : Ready s (.ptr i)) (rd : s.heap.lookup i=some row)
    {v work peak} (run : program.Runs ((loaded s row).base (K:=8)) v work peak) :
    ∃t,body.Runs s t (work+8) peak ∧ t.heap=v.heap ∧ Ready t (row 4) := by
  let x := loaded s row
  have ev : load.exec s=some x := by
    simp [load,ops,Script.exec,Atom.exec,Assignment.eval,Store.put,x,loaded,pin,cursor.1,rd]
  let z := v.extend (x.extra (K:=8))
  have inner := program.bank_runs (x.extra (K:=8)) run
  rw [show loaded s row=x from rfl,Store.extend_base] at inner
  have keep (j) : z.reg (upper j)=x.reg (upper j) := by
    have eq : Batch.upper j=Fin.natAdd Write.R (Fin.natAdd 5 j) := by
      apply Fin.ext;exact Nat.add_assoc Write.R 5 j.val
    simp [z,eq,Store.extend,Store.extra]
  have zero : z.reg (upper 2)=.nil := (keep 2).trans (by simp [x,loaded,Store.put,pin,cursor.2.1])
  have tail : z.reg (upper 0)=row 4 := (keep 0).trans (by simp [x,loaded,Store.put])
  have all_ := Routine.seq_runs (upper 2) (load.sound (upper 2) ev).1
    (Routine.seq_runs (upper 2) inner (Batch.mark.sound (upper 2) (mark_exec z zero)).1)
  have size : s.size≤peak := run.input_size
  have room : z.size≤peak := run.output_size
  exact ⟨_,all_.mono (by change 4+1+(work+1+2)≤_;omega) (by omega),rfl,
    by simp [Ready,Batch.marked,Store.put,zero,tail]⟩

end DCH.Primal.Physical.ChartIndex.Buckets.Split
