module

public import DCH.Hull.ChartSlotGroveIndexRefresh
import Mathlib.Tactic

/-! Traverse the cache header and the corresponding public child header, then anchor all private shells in that operand. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare.Operand.Index
open PointerMachine HeapFrame Kinetic JoinDelete.Physical
open Merger.Physical (Extends head)
open Merger.Physical.SourceSplice (Thread setField set_keys set_read Links nextAt build_chain)
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Merger.Physical.SharedHandle (base_copy)
open Merger.Physical.SharedHandle.Retained (read_live)
open Wire (pair Vertex)
open scoped Classical

variable {H J K : Rows 9} {i j k node child leaf root : ℕ}
  {d : JoinDelete.Physical.Directory} {A B X Y : List Vertex} {S T : Finset Point}
  {x y : Vertex} {lo hi : Word} {s t : Store 16 9} {p : Point}

variable {dir : ℕ} {e : Bool}

def prepare (e : Bool) : Script 16 9 :=
  ops [.read 12 0 1,.read 1 (Merger.Physical.SharedHandle.side e) 1,.read 1 1 1,
    .read 12 (Merger.Physical.SharedHandle.side e) 8,.read 8 1 8]

def arm (e : Bool) : Routine 16 9 := .seq 0 ((prepare e).code 0) (Write.bind.bank 6)

theorem prepare_runs (src : s.reg 12=.ptr child)
    (base : Wire.word s.heap child 0=some (.ptr dir))
    (private_ : Wire.word s.heap dir (Merger.Physical.SharedHandle.side e)=some (.ptr i))
    (public_ : Wire.word s.heap child (Merger.Physical.SharedHandle.side e)=some (.ptr j))
    (a : Thread s.heap i A) (b : Thread s.heap j B) :
    ∃t,((prepare e).code 0).Runs s t 10 s.size ∧ t.heap=s.heap ∧ Wire.Held s t ∧
      t.reg 1=head A ∧ t.reg 8=head B := by
  obtain ⟨r,lk,f⟩ := Option.map_eq_some_iff.mp base
  obtain ⟨q,lq,g⟩ := Option.map_eq_some_iff.mp private_
  have tag : r (Merger.Physical.SharedHandle.side e)=.ptr j := by
    simpa [Wire.word,FingerTree.Code.read,lk] using public_
  obtain ⟨x,hx,xx⟩ := Option.map_eq_some_iff.mp (Wire.thread_head a)
  obtain ⟨y,hy,yy⟩ := Option.map_eq_some_iff.mp (Wire.thread_head b)
  let t := (s.put 1 (head A)).put 8 (head B)
  have ev : (prepare e).exec s=some t := by
    simp [prepare,ops,Script.exec,Atom.exec,src,lk,f,lq,g,tag,hx,hy,xx,yy,
      t,Store.put,Wire.cursor]
  refine ⟨t,((prepare e).sound 0 ev).1,rfl,?_,rfl,rfl⟩
  intro i hi
  simp [t,Store.put,Function.update_of_ne (show i≠1 by omega),
    Function.update_of_ne (show i≠8 by omega)]

theorem arm_runs (src : s.reg 12=.ptr child)
    (base : Wire.word s.heap child 0=some (.ptr dir))
    (private_ : Wire.word s.heap dir (Merger.Physical.SharedHandle.side e)=some (.ptr i))
    (public_ : Wire.word s.heap child (Merger.Physical.SharedHandle.side e)=some (.ptr j))
    (a : Thread s.heap i A) (b : Thread s.heap j B)
    (points : A.map Merger.Physical.Cell.point=B.map Merger.Physical.Cell.point) :
    ∃t,(arm e).Runs s t (11*A.length+20) s.size ∧ Wire.Held s t ∧
      Write.Changes s.heap t.heap A ∧ Write.Aligned t.heap A B := by
  obtain ⟨u,go,hp,held,l,r⟩ := prepare_runs src base private_ public_ a b
  have begin_ : nextAt (Write.ids B) .nil=head B := by cases B <;> rfl
  rw [←begin_] at r
  obtain ⟨v,run,_,edit,links⟩ := Write.bind_runs (a:=Store.base (K:=6) u) l r
    (hp.symm ▸ a.forward.2) (hp.symm ▸ b.forward.2) a.cells.nodup points
  have act := Write.bind.bank_runs (Store.extra (R:=10) (K:=6) u) run
  rw [Store.extend_base] at act
  refine ⟨_,(Routine.seq_runs 0 go act).mono (by omega) (max_le le_rfl go.output_size),
    ?_,?_,links⟩
  · intro i hi
    rw [←held i hi]
    fin_cases i <;> first | rfl | contradiction
  · rw [←hp];exact edit

theorem arm_growing (e : Bool) : RecordFields.Growing (arm e) :=
  (RecordFields.script_effect true _ _).seq (Write.growing.bank 6) _

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare.Operand.Index
