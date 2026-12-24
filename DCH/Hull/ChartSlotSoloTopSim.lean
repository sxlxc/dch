module

public import DCH.Hull.ChartSlotSoloTopRename
import Mathlib.Tactic

/-! The field translation charges six physical records per output vertex. Linking the two views needs no additional space. -/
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

namespace Upper
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Merger.Physical.SourceSplice (Links nextAt)
variable {s t u : Machine} {node : ℕ} {d : JoinDelete.Physical.Directory} {v w stop tail : Word}
  {X Y Z : List Cell} {ps : List Point}
open Merger.Physical (head)
open Merger.Physical.SourceSplice (HasPayload)
open Merger.Physical.SharedHandle.Retained (read_live)
variable {dir l r : ℕ} {pre post xs : List Cell}

open Merger.Physical.SourceSplice (ptr headAddr)
variable {old child slot shell : ℕ} {zs : List Promotion} {L R : List Cell}
  {m frame : Rows 6} {mate : ℕ → ℕ} {a : Lift.Host 16}

theorem issue_packed (ready : Lift.Start a m frame H mate)
    (src : Interval H old child pre post xs) (site : Site H old node slot dir l shell)
    (arg : a.reg 2=.ptr old) (right : a.reg 1=ptr (headAddr post)) (head_ : a.reg 4=.ptr child) :
    ∃b k K next ys,(Lift.program issue).Runs a b (378*xs.length+203) (a.size+6*xs.length) ∧
      Lift.Start b k frame K next ∧ Lift.Kept H m mate K k next ∧
      Prepared H K node dir ys ∧ ys.map Promotion.child=xs ∧
      b.reg 0=head (above ys) ∧ b.reg 1=head (aside ys) ∧
      Open (Lift.window b K) slot node shell dir l := by
  obtain ⟨t,zs,go,made,order,active,private_,opened⟩ :=
    issue_runs (s:=Lift.window a H) src site arg right head_
  obtain ⟨b,k,g,K,next,run,res⟩ := Lift.translated growing_issue go ready.ready ready.data
  have opened_ := Lift.opened_out go ready.ready growing_issue
  have actual := Lift.renamed_opened (a:=t) opened_ res.image
  have eq : b.reg ∘ Lift.reg=HeapFrame.row g t.reg := funext res.heap.ports
  have held := res.held
  have keep {i j} (old : t.reg i=.ptr j) (live : j∈H.keys) :
      (Lift.window b K).reg i=.ptr j := by
    change b.reg (Lift.reg i)=_
    rw [res.heap.ports,row_apply,old,word,held j live]
  obtain ⟨h,_,ptr_⟩ := site.handle
  have read_ {i f j} (rd : FingerTree.Code.read H i f=some (.ptr j)) : j∈H.keys := by
    obtain ⟨r,lk,eq⟩ := FingerTree.Code.fetch rd
    exact ready.ready.1 _ _ lk f j eq
  refine ⟨b,k,K,next,zs.map (moved g),run.mono (by omega) ?_,
    ⟨by rw [eq];exact actual,by rw [eq];exact res.heap⟩,res.retains,
    made.rename ready.ready.1 (read_live site.directory) (read_live site.entry) res.image held,
    src.valid.fixed order held,?_,?_,keep opened.pivot (read_live site.level),
    keep opened.parent (read_live site.directory),keep opened.source (read_ ptr_),
    keep opened.directory (read_live site.entry),keep opened.header (read_ site.entry)⟩
  · change a.size+2*(H.keys.card+3*xs.length-H.keys.card)≤_;omega
  · change b.reg (Lift.reg 0)=_
    rw [res.heap.ports,row_apply,active]
    cases zs <;> rfl
  · change b.reg (Lift.reg 1)=_
    rw [res.heap.ports,row_apply,private_]
    cases zs <;> rfl

theorem both_packed (ready : Lift.Start a m frame J mate)
    (src : Layout J node l pre post L R x y zs)
    (made : Prepared H J node dir zs) (opened : Open (Lift.window a J) x.addr node y.addr dir l)
    (active : a.reg 0=head (above zs)) (source : a.reg 1=head (aside zs)) :
    ∃b k K next M,(Lift.program applyBoth).Runs a b (301*zs.length+889) a.size ∧
      Lift.Start b k frame K next ∧ Lift.Kept J m mate K k next ∧
      Patch.Installed J M node pre post (above zs) x ∧ Spliced M K l L R (aside zs) y ∧
      PortsOut (Lift.window b K) node x.addr post zs := by
  obtain ⟨t,M,go,ports,upd,source_⟩ := applyBoth_runs (s:=Lift.window a J) src made opened active source
  obtain ⟨b,k,g,K,next,run,res⟩ := Lift.translated growing_both go ready.ready ready.data
  have live := Lift.opened_out go ready.ready growing_both
  have id_ (i) (hi : i∈t.heap.keys) : g i=i := res.held i ((source_.keys.trans upd.keys) ▸ hi)
  have same := Patch.fixed res.image live.1 id_
  have actual := Lift.renamed_opened (a:=t) live res.image
  have eq : b.reg ∘ Lift.reg=HeapFrame.row g t.reg := funext res.heap.ports
  have reg (i : Fin 16) : (Lift.window b K).reg i=t.reg i := by
    change b.reg (Lift.reg i)=_
    rw [res.heap.ports,row_apply]
    cases h : t.reg i with
    | ptr j => exact congrArg Word.ptr (id_ j (live.2 i j h))
    | nil | scalar => rfl
  refine ⟨b,k,K,next,M,run.mono (by omega) ?_,
    ⟨by rw [eq];exact actual,by rw [eq];exact res.heap⟩,res.retains,upd,
    same.symm ▸ source_,(reg 0).trans ports.front,(reg 1).trans ports.stop,
    (reg 2).trans ports.old,(reg 4).trans ports.parent⟩
  change a.size+2*(J.keys.card-J.keys.card)≤_;omega

end Upper

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.SingletonEdit
