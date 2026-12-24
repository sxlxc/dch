module

public import DCH.Hull.ChartSlotSoloCall
import Mathlib.Tactic

/-! A continuous six-field execution from an upper occurrence in a new join through the first real parent Replace. No abstract execution hypothesis, merger oracle or precomputed search position is used. -/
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

namespace Join
open Wire (Mounted)
variable {d : JoinDelete.Physical.Directory} {S T : Finset Point} {A B : List Cell}
  {l r child leaf root : ℕ} {side : Bool} {a : Descent.Machine}
  {fork : Mounted H K d S T A B l r child leaf root}
  (issued : Wire.Issued fork x p side J a)
  (outside : p∉(if side then S else T))
variable {s : Descent.Machine} {m frame : Rows 6} {mate : ℕ → ℕ}

def replaceFirst : Descent.Program := .seq 0 Descent.firstReturn select

structure Replaced (fork : Mounted H K d S T A B l r child leaf root)
    (x : Cell) (p : Point) (side : Bool) (outside : p∉(if side then S else T))
    (J : Rows 9) (a : Descent.Machine) (G : Rows 9) (t : Descent.Machine) : Prop where
  issued : Wire.Issued fork x p side J a
  result : Returned (model issued outside) d J G child (t.reg 0)
  registers : Restored a t

theorem from_issue (issued : Wire.Issued fork x p side J a)
    (outside : p∉(if side then S else T)) (src : Children H d S T l r A B)
    (single : (if side then T else S)={p}) (hx : x∈fork.fork.upper) (pt : x.point=p)
    (ready : Descent.Ready a J mate m frame) (closed : Lift.Closed K) :
    let L := (model issued outside).revealed
    ∃t k G next,select.Runs a t (245*L.length+358) (a.size+2*L.length) ∧
      Descent.Ready t G next k frame ∧ Lift.Kept J m mate G k next ∧ Lift.Closed G ∧
      Replaced fork x p side outside J a G t := by
  obtain ⟨slot,arg,top,⟨entry⟩⟩ := supplied issued outside src single hx pt
  obtain ⟨_,_,_,_,site⟩ := issued.selected
  obtain ⟨_,sent⟩ := issued.old
  obtain ⟨t,k,G,next,run,end_,keep,live,post,fixed⟩ := select_runs ready (sent.closed closed)
    (initial issued outside) entry arg top site.directoryAt site.pick
  exact ⟨t,k,G,next,run,end_,keep,live,issued,post,fixed⟩

theorem replaceFirst_runs (fork : Mounted H K d S T A B l r child leaf root)
    (src : Children H d S T l r A B) (lhs : Paths H l A) (rhs : Paths H r B)
    (source : Wire.Solo H d A B l r p side) (single : (if side then T else S)={p})
    (outside : p∉(if side then S else T)) (hx : x∈fork.fork.upper) (pt : x.point=p)
    (ready : Descent.Ready s K mate m frame) (closed : Lift.Closed K)
    (arg : s.reg 0=.ptr (d.base p)) (header : s.reg 1=.ptr root) (slot : s.reg 2=.ptr x.addr) :
    let I := inputsAt false S T
    let L := I.report (I.replace side p [])
    ∃t k G next a J,
      replaceFirst.Runs s t (245*L.length+446) (s.size+2*L.length) ∧
      Descent.Ready t G next k frame ∧ Lift.Kept K m mate G k next ∧ Lift.Closed G ∧
      Replaced fork x p side outside J a G t ∧
      Descent.firstReturn.Runs s a 87 s.size ∧ select.Runs a t (245*L.length+358) (a.size+2*L.length) ∧
      Merger.LegalReplace I side p [] ∧ JoinDelete.Physical.ForkPath.Packet d G L (t.reg 0) := by
  obtain ⟨a,z,J,launch,open_,first,issued,_⟩ :=
    fork.issue lhs rhs source single hx pt ready arg header slot
  obtain ⟨t,k,G,next,run,done_,more,live,reply⟩ :=
    from_issue issued outside src single hx pt open_ closed
  let q := model issued outside
  have eq : inputsAt false S T=q.input := issued.input
  have points : (inputsAt false S T).report ((inputsAt false S T).replace side p [])=q.revealed := by
    rw [eq];exact Descent.report_single q.hit
  have all_ := Routine.seq_runs 0 launch run
  have cap := launch.output_size
  dsimp only
  rw [points]
  unfold q
  exact ⟨t,k,G,next,a,J,all_.mono (by omega) (by omega),done_,first.trans more,live,reply,
    launch,run,issued.legal,reply.result.output.packet⟩

end Join

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.SingletonEdit
