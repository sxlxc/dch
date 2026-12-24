module

public import DCH.Hull.ChartSlotSoloWalk
import Mathlib.Tactic

/-! The departing source is now empty. Clear both header cursors in place and retain the old shell in the release arena. No scan, free pass or locator search is performed. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.SingletonEdit
open PointerMachine HeapFrame JoinDelete
open Merger.Physical (Cell)
open Merger.Physical.SharedHandle.Alignment (Item locate locate_mem addresses)
open Merger.Physical.SharedHandle.Creation (headers cells)
open Merger.Physical.SourceSplice (Thread setField set_keys set_read)
open scoped Classical

variable {H K J : Rows 9} {i j n : ℕ} {x y : Cell} {e : Item} {p : Point}
variable {q : Model}

open Merger.Physical.BridgeCode (Script Atom ops assign)
open Merger.Physical.SourceSplice (Links nextAt)
variable {s t u : Machine} {node : ℕ} {d : JoinDelete.Physical.Directory} {v w stop tail : Word}
  {X Y Z : List Cell} {ps : List Point}

def clear (side : Bool) : Script16 := ops [.read 9 (Merger.Physical.SharedHandle.side side) 11,
  .write 11 1 4,.write 11 8 4]
def emptyAt (H : Rows 9) (addr : ℕ) := setField (setField H addr 1 .nil) addr 8 .nil

theorem empty_keys : (emptyAt H i).keys=H.keys := by simp [emptyAt,set_keys]

theorem empty_read (live : i∈H.keys) (a : ℕ) (f : Fin 9) :
    FingerTree.Code.read (emptyAt H i) a f =
    if a=i ∧ (f=1 ∨ f=8) then some .nil else FingerTree.Code.read H a f := by
  have live' : i∈(setField H i 1 .nil).keys := by rw [set_keys];exact live
  rw [emptyAt,set_read live',set_read live]
  split_ifs <;> first | rfl | tauto

theorem empty_outside (ne : j≠i) : (emptyAt H i).lookup j=H.lookup j := by
  cases hit : H.lookup i with
  | none => simp [emptyAt,setField,hit]
  | some r => simp [emptyAt,setField,hit,Finmap.insert_insert,Finmap.lookup_insert_of_ne _ ne]

theorem clear_runs (old : q.Ready H) (done_ : Marked q H s.heap ps)
    (arg : s.reg 9=.ptr q.dir) (zero : s.reg 4=.nil) :
    ∃t, ((clear q.right).code 0).Runs s t 6 s.size ∧ Saved s t ∧ t.reg 0=s.reg 0 ∧
      t.heap=emptyAt s.heap q.clear := by
  have where_ := old.directory.header q.right
  have rd := (done_.same _ (Merger.Physical.SharedHandle.Retained.read_live where_) _
    (.inr (by cases q.right <;> decide))).trans where_
  obtain ⟨r,hit,head⟩ := Option.map_eq_some_iff.mp rd
  have here := done_.live (Merger.Physical.SharedHandle.Retained.read_live (q.cut old).forward.1)
  obtain ⟨v,lk⟩ := Finmap.mem_iff.mp here
  let t : Machine := ⟨(s.put 11 (.ptr q.clear)).reg,emptyAt s.heap q.clear⟩
  change r _=.ptr q.clear at head
  have ev : (clear q.right).exec s=some t := by
    simp [clear,ops,Script.exec,Atom.exec,Store.put,arg,zero,hit,head,lk,t,emptyAt,setField,
      Finmap.insert_insert]
  refine ⟨t,((clear q.right).sound 0 ev).1,?_,rfl,rfl⟩
  intro i hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem Marked.finished (old : q.Ready H) (done_ : Marked q H J q.revealed) :
    Edited q H (emptyAt J q.clear) := by
  have live := done_.live (Merger.Physical.SharedHandle.Retained.read_live (q.cut old).forward.1)
  refine ⟨⟨by rw [empty_keys];exact done_.live,?_⟩,?_,?_,?_⟩
  · intro i hi f away off
    rw [empty_read live,ite_eq_right (by tauto)]
    exact done_.broad.same _ hi f away off
  · rw [empty_read live,ite_eq_left (by simp)]
  · rw [empty_read live,ite_eq_left (by simp)]
  · intro p hp
    rw [empty_read live,ite_eq_right (by simp)]
    by_cases seen : p∈q.before
    · have outside : q.loc p∉q.revealed.map q.loc := by
        intro mem
        obtain ⟨a,ha,same⟩ := List.mem_map.mp mem
        obtain ⟨inA,notSeen⟩ := List.mem_filter.mp ha
        have eq : a=p := by
          have names (z : Point) (inZ : z∈q.after_) :
              ∃e∈q.es,e.group.primary.point=z ∧ q.loc z=e.addr := by
            rw [←q.others old] at inZ
            obtain ⟨x,hx,rfl⟩ := List.mem_map.mp inZ
            obtain ⟨e,he,_,pt,eq⟩ := Model.indexed old hx
            exact ⟨e,(Model.kept.mp he).1,pt.symm,eq⟩
          obtain ⟨e,he,pt,addr⟩ := names a inA
          obtain ⟨f,hf,pt',addr'⟩ := names p hp
          have eq := List.inj_on_of_nodup_map old.handles he hf
            (addr.symm.trans (same.trans addr'))
          exact pt.symm.trans ((congrArg (fun x : Item => x.group.primary.point) eq).trans pt')
        exact of_decide_eq_true notSeen (eq.symm ▸ seen)
      rw [←q.others old] at hp
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hp
      obtain ⟨e,he,_,pt,addr⟩ := Model.indexed old hx
      have mark := (old.refs e (Model.kept.mp he).1).2.2.2
      rw [Merger.Physical.SharedHandle.Creation.markWord,q.visible,←pt,ite_eq_left seen,←addr] at mark
      exact (done_.same _ (Merger.Physical.SharedHandle.Retained.read_live mark) _ (.inl outside)).trans mark
    · exact done_.wrote _ (List.mem_filter.mpr ⟨hp,decide_eq_true seen⟩)

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.SingletonEdit
