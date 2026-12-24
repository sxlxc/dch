module

public import DCH.Hull.ChartSlotSoloClear
import Mathlib.Tactic

/-! Finish the bounded interval walk, preserve the transferred list across the final source edit, and export the complete post-state and surviving locator equations. -/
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

theorem Built.committed (a : Built q d H J node ps w) (old : q.Ready H)
    (marks : Marked q H J ps) : Built q d H (emptyAt J q.clear) node ps w := by
  obtain ⟨xs,head,chain,points,distinct,records,children⟩ := a.contents
  have oldHead := Wire.thread_head (q.cut old)
  have root := Merger.Physical.SharedHandle.Retained.read_live oldHead
  have held := (marks.same _ root 1 (.inr (by decide))).trans oldHead
  have sep (x) (hx : x∈xs) : x.addr≠q.clear :=
    fun eq => (records _ hx).1 (eq.symm ▸ root)
  refine ⟨xs,head,?_,points,distinct,?_,?_⟩
  · clear head points distinct records children
    induction xs with
    | nil => trivial
    | cons x xs ih =>
      obtain ⟨r,lk,payload,next,⟨v,hit,xx,yy⟩,rest⟩ := chain
      have ne : x.base≠q.clear := by
        intro eq
        have num : FingerTree.Code.read J x.base 1=some (.scalar x.point.2) :=
          Option.map_eq_some_iff.mpr ⟨_,hit,yy⟩
        rw [eq,held] at num
        cases h : q.erased <;> rw [h] at num <;> cases num
      exact ⟨r,(empty_outside (sep _ List.mem_cons_self)).trans lk,payload,next,
        ⟨v,(empty_outside ne).trans hit,xx,yy⟩,ih rest (fun _ h => sep _ (.tail _ h))⟩
  · intro x hx
    obtain ⟨off,base,parent,handle,j,lower,ptr⟩ := records x hx
    have same (i f) (ne : f≠(1 : Fin 9) ∧ f≠8) :
        FingerTree.Code.read (emptyAt J q.clear) i f=FingerTree.Code.read J i f := by
      rw [empty_read (marks.live root),ite_eq_right (by tauto)]
    exact ⟨off,base,(same _ _ (by decide)).trans parent,(same _ _ (by decide)).trans handle,
      j,(same _ _ (by decide)).trans lower,(same _ _ (by decide)).trans ptr⟩
  · intro x hx
    obtain ⟨y,occ,pt,link⟩ := children x hx
    refine ⟨y,occ,pt,?_⟩
    rw [empty_read (marks.live root)];simpa using link

def publish (right : Bool) : Code := .seq 0 walk ((clear right).code 0)

structure Returned (q : Model) (d : JoinDelete.Physical.Directory) (H K : Rows 9)
    (node : ℕ) (w : Word) : Prop where
  heap : Edited q H K
  next : q.Next K
  stable : ∀p∈q.input.visible,p∈q.output.visible → locate q.survivors p=q.loc p
  output : Built q d H K node q.revealed w
  packet : JoinDelete.Physical.ForkPath.Packet d K (q.input.report q.output) w

theorem publish_runs (old : q.Ready s.heap)
    (ready : Window q d s.heap stop tail X Y) (order : (X.map Cell.point).reverse=q.revealed)
    (attached : ∀y∈Y,Belongs q s.heap node y)
    (ports : Ports s node (start Y tail) (start X stop) stop)
    (root : s.reg 9=.ptr q.dir) (empty_ : s.reg 0=.nil) :
    ∃t,(publish q.right).Runs s t (35*q.revealed.length+8) (s.size+q.revealed.length) ∧
      Saved s t ∧ Returned q d s.heap t.heap node (t.reg 0) := by
  have reserved : ∀i∈q.es.map Item.addr,i∈s.heap.keys := by
    intro i hi
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hi
    exact Merger.Physical.SharedHandle.Retained.read_live (old.refs e he).2.2.1
  obtain ⟨u,go,save,marks,out⟩ := walk_runs reserved ready ports attached (.refl ..)
    (empty_.symm ▸ Built.empty q d s.heap node)
  rw [List.append_nil,order] at marks out
  obtain ⟨t,finish,fixed,front,heap⟩ := clear_runs old marks
    ((save 9 (by decide)).trans root) ((save 4 (by decide)).trans ports.zero)
  have result : Built q d s.heap t.heap node q.revealed (t.reg 0) := by
    rw [front,heap];exact out.committed old marks
  have post : Edited q s.heap t.heap := heap.symm ▸ marks.finished old
  have cap := go.output_size
  have len := congrArg List.length order
  rw [List.length_reverse,List.length_map] at len
  refine ⟨t,(Routine.seq_runs 0 go finish).mono (by omega) (by omega),save.trans fixed,
    post,Model.successor old post,?_,result,?_⟩
  · intro p _ hp
    rw [q.shown] at hp
    exact Model.stable old hp
  · rw [q.report];exact result.packet

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.SingletonEdit
