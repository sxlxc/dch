module

public import DCH.Hull.ChartSlotGroveLiftCopy
import Mathlib.Tactic

/-! Translate the caller packet and prove its addresses are fresh, its points dereference correctly, and each locator is the original base record. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
open PointerMachine HeapFrame Parametric Kinetic Epoch.Group Group.Native
open Merger.Physical (Extends)
open Merger.Physical.SourceSplice (Thread)
open Outer (Block)
open scoped Classical
variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {H J K L D : Rows 9} {i j k node child leaf root : ℕ}
  {d : JoinDelete.Physical.Directory} {v : Fin 9 → Word} {w : Word}
  {l r out : Block rep} {bs : List (Block rep)} {ranks pool : Finset ℕ}
  {A B X : List Merger.Physical.Cell} {S T : Finset Point}
  {q : Wire.Mounted H J d S T A B i j child leaf root}


open Wire (pair Mounted)
open Merger.Physical.SharedHandle.Alignment (locate)
open Merger.Physical (Cell)
variable {p : Point} {x y z : Merger.Physical.Cell} {n a : ℕ} {side : Bool}


open Merger.Physical.SourceSplice (setField set_keys set_read)
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Descent (Machine Untouched marker Search)
open Lift (Kept)
variable {s t u : Machine} {m k frame : Rows 6} {mate : ℕ → ℕ}
  {base : ℕ}

open JoinDelete (inputsAt)
variable {e : Destination hs ranks d p K} {next : ℕ → ℕ}

open SingletonEdit.Join (potential)


open Merger.Physical.SourceSplice (firstWord headAddr ptr)
open JoinDelete.Physical
variable {v : Layer hs ranks d p H} {src dst : ExtractorMove.Mem} {back : Word}

namespace Upward
open PointerMachine.RecordFields
open JoinDelete.ReplyPath (Pending volume remaining balance credit reply)
variable {bad : List Point} {work : ℕ} {mid : ExtractorMove.Mem} {xs : List (Finset Point)}

variable {g : Names} {a b : Lift.Host 16}
open Merger.Physical (head)
open Merger.Physical.SourceSplice (Chain.hasPayload)
open Lift (moved)

def External (d : JoinDelete.Physical.Directory) (L J : Rows 9) (ps : List Point) (w : Word) :=
  ∃cs : List Merger.Physical.Cell,w=head cs ∧ Merger.Physical.Chain J 1 cs ∧
    cs.map Merger.Physical.Cell.point=ps ∧ cs.map Merger.Physical.Cell.base=ps.map d.base ∧
    (cs.map Merger.Physical.Cell.addr).Nodup ∧
    (∀i∈cs.map Merger.Physical.Cell.addr,i∉L.keys) ∧
    (∀q∈ps,readable d L q ∧ readable d J q)

theorem named (win : Window d p S node src) {ps : List Point}
    (copy : PacketCopy.FreshPacket d src.heap dst.heap ps w) (same : ps=packet S p)
    (emb : Embeds g ∅ dst.heap J) (fixed : ∀i∈src.heap.keys,g i=i) (ext : Extends src.heap J) :
    External d src.heap J ps (word g w) := by
  obtain ⟨pre,ys,post,th,ord,bases,_⟩ := win.rows
  have live (q : Point) (hit : q∈ps) : readable d src.heap q := by
    rw [same,←ord] at hit
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hit
    obtain ⟨row,rd,hx,hy⟩ := (Chain.hasPayload th.cells
      (List.mem_append_left _ (List.mem_append_right _ hz))).2
    rw [readable,←bases _ hz]
    exact ⟨Option.map_eq_some_iff.mpr ⟨_,rd,hx⟩,Option.map_eq_some_iff.mpr ⟨_,rd,hy⟩⟩
  obtain ⟨cs,alloc,hd,chain,points,handles⟩ := copy
  have addr : (cs.map (moved g)).map Merger.Physical.Cell.addr=(cs.map Merger.Physical.Cell.addr).map g := by
    rw [List.map_map,List.map_map];rfl
  refine ⟨_,?_,Lift.renamed_chain emb chain,?_,?_,?_,?_,?_⟩
  · rw [hd];cases cs <;> rfl
  · rw [List.map_map];exact points
  · rw [List.map_map,←points,List.map_map]
    apply List.map_congr_left
    intro c hc
    change g c.base=d.base c.point
    rw [handles _ hc]
    exact fixed _ (Merger.Physical.SharedHandle.Retained.read_live
      (live _ (points ▸ List.mem_map_of_mem (f:=Merger.Physical.Cell.point) hc)).1)
  · rw [addr];exact alloc.nodup.map g.injective
  · rw [addr]
    intro i hi old
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hi
    have eq := g.injective (fixed _ old)
    exact ForkPath.Borrowed.new_cells alloc z hz (eq ▸ old)
  · intro q hit
    have at_ := live q hit
    exact ⟨at_,Merger.Physical.SourceSplice.Extends.read ext at_.1,
      Merger.Physical.SourceSplice.Extends.read ext at_.2⟩

theorem publish_packed (initial : Lift.Start a m frame L mate)
    (win : Window d p S node (Lift.window a L)) (zero : a.reg 8=.nil) :
    ∃b k J next,(Lift.program publish).Runs a b (56*(packet S p).length+245) b.size ∧
      Lift.Start b k frame J next ∧ Kept L m mate J k next ∧ Extends L J ∧
      Window d p S node (Lift.window b J) ∧ b.reg 8=.nil ∧
      External d L J (packet S p) (b.reg 2) ∧
      b.size=a.size+2*(packet S p).length := by
  obtain ⟨dst,go,copy,more,l,r,h,z⟩ := publish_runs win
  obtain ⟨b,k,g,J,next,run,post⟩ := Lift.translated publish_growing go initial.ready initial.data
  have opened := Lift.opened_out go initial.ready publish_growing
  have final_ := Lift.renamed_opened (a:=dst) opened post.image
  have eq : b.reg ∘ Lift.reg=HeapFrame.row g dst.reg := funext post.heap.ports
  have ext := Lift.retained post.image more initial.ready.1 post.held
  have result := named win copy rfl post.image post.held ext
  obtain ⟨cs,alloc,_,_,points,_⟩ := copy
  have len := congrArg List.length points
  rw [List.length_map] at len
  have raw : dst.size=(Lift.window a L).size+(packet S p).length := by
    rw [Store.size,alloc.size,List.length_map,len];rfl
  have total := post.size
  have size : b.size=a.size+2*(packet S p).length := by omega
  refine ⟨b,k,J,next,run.mono (by omega) (by omega),
    ⟨by rw [eq];exact final_,by rw [eq];exact post.heap⟩,post.retains,ext,?_,?_,?_,size⟩
  · obtain ⟨lo,hi,address⟩ := win.live
    exact carry_window win ext
      ((congrFun eq 0).trans ((congrArg (word g) l).trans (Lift.live_fixed lo post.held)))
      ((congrFun eq 1).trans ((congrArg (word g) r).trans (Lift.live_fixed hi post.held)))
      ((congrFun eq 4).trans ((congrArg (word g) h).trans (Lift.live_fixed address post.held)))
  · change b.reg (Lift.reg 8)=_
    have out : dst.reg 8=.nil := z.trans zero
    rw [post.heap.ports,HeapFrame.row_apply,out];rfl
  · change External d L J _ (b.reg (Lift.reg 2))
    rw [post.heap.ports,HeapFrame.row_apply]
    exact result

end Upward

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
