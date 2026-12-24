module

public import DCH.Hull.ChartSlotGroveOperandResolve
import Mathlib.Tactic

/-! Carry all downward links of the new cells through both counted splices and the owner writes. -/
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
variable {p : Point} {x y z : Merger.Physical.Cell} {n a : ℕ}


namespace Prepare
open JoinDelete.Physical.ForkPath (Packet)
open Merger.Physical (head Chain)
open JoinDelete.Physical.ForkPath.Borrowed.Compact.Zig.Trim (Receipt)

variable {v : Layer hs ranks d p H} {s t u : Store 16 9} {skipped : List Point} {loc : Point → ℕ}

open SingletonEdit.Upper (side)
open JoinDelete.Physical.ReplyCopy (Passed)
variable {b : Store 16 9} {name : Point → ℕ}

local notation "report_" => (packet v.lines p)
local notation "input_" => (packet v.chosen.lines p)

open SingletonEdit (Counted)
open SingletonEdit.Upper (scope)
open SingletonEdit.Patch (Installed)
open Merger.Physical.SourceSplice (build_chain Chain.hasPayload firstWord ptr headAddr)
open Merger.Physical.SharedHandle (base_copy)

variable {pre post Xs Ys : List Merger.Physical.Cell} {ls : List Point}

open Merger.Physical.BridgeCode (Script Atom ops)
variable {Y E F : List Merger.Physical.Cell}


namespace Operand
open Merger.Physical.SourceSplice (setField set_keys set_read Links nextAt nextAt_head links_append lastWord_head)
open Wire (marked Scanned marked_read)
open Merger.Physical.SharedHandle.Retained (read_live)

variable {c : Store 16 9} {lo hi : Word}




open JoinDelete.Physical
open JoinDelete.Physical.ForkPath.Borrowed
open JoinDelete (inputsAt)
open Merger.Physical (Base)


local notation "left_" => (v.leftBlock.lines.erase p)
local notation "right_" => (v.rightBlock.lines.erase p)

variable {P Q : List Vertex}

theorem attached (done_ : Patched v w s u t X Y loc name A B E F K)
    (arg : Attached v u P Q)
    (frame : ∀i,i∉ReturnLinks.ids Y → Wire.word c.heap i 5=Wire.word t.heap i 5) :
    Below c.heap P Q X := by
  obtain ⟨J,_,part,links⟩ := arg
  have old : Below u.heap P Q X := links.same part.chain done_.input.returned.low.chain
    (part.front.symm.trans done_.input.returned.saved.reply)
  intro x hx
  obtain ⟨e,y,hy,pt,ref⟩ := old x hx
  exact ⟨e,y,hy,pt,(frame _ (done_.input.returned.apart (List.mem_map_of_mem hx))).trans
    ((done_.upper.same x.addr 5 (by decide) (by decide) (by decide)
      (.inr (by decide)) (.inr (by decide))).trans
      ((done_.lower.same x.addr 5 (by decide) (by decide) (by decide)
        (.inr (by decide)) (.inr (by decide))).trans ref))⟩

def program : Routine 16 9 := .seq 0 (.seq 0 resolveChildren patch) ReturnLinks.code

structure Complete (v : Layer hs ranks d p H) (w : Word) (s c : Store 16 9)
    (skip : List Point) (P Q : List Vertex) : Prop where
  repaired : ReturnLinks.Repaired v w s c skip
  record : ∃t u X Y loc name A B E F K,Resolved v w s u skip ∧
    Patched v w s u t X Y loc name A B E F K ∧ Scanned t.heap c.heap (X++Y) ∧
    ReturnLinks.Paired c.heap X Y v.child v.root ∧ Below c.heap P Q X

open ReturnLinks in
theorem program_runs (pending : Dormant v s.heap w)
    (passed : Passed s v.y.addr v.x.addr v.child w (head v.pair.fork.lower))
    (pkt : Packet d s.heap input_ (s.reg 1)) (active : Access v s P Q) :
    ∃skipped c,program.Runs s c (stepCost v skipped+extra v+15*(report_).length+15)
      (s.size+volume v) ∧ Complete v w s c skipped P Q := by
  obtain ⟨skip,u,first,res,arg⟩ := resolveChildren_runs pending passed pkt active
  obtain ⟨X,Y,loc,name,A,B,E,F,edits⟩ := res.edits
  obtain ⟨t,K,last,done_⟩ := patch_runs res edits
  have prior : Step v w s t skip :=
    ⟨res.path,done_.window,done_.parent,fun _ hi off => done_.frame res hi off,
      u,X,Y,loc,name,A,B,E,F,K,res,done_⟩
  obtain ⟨c,links,fixed,fr,paired,outside⟩ := code_runs_keep res done_
  have len : X.length=(report_).length := by
    simpa using congrArg List.length done_.input.returned.low.order
  have amount : c.size=t.size := congrArg Finset.card fr.1
  have go := Routine.seq_runs 0 first last
  refine ⟨skip,c,(Routine.seq_runs 0 go links).mono ?_ ?_,
    ⟨prior.receipt,keep_window prior.window fixed fr (untouched_root done_),
      (fixed _ (by decide)).trans prior.parent,amount.trans prior.size,
      fun _ live off => paired_frame res done_ fr live off,
      t,u,X,Y,loc,name,A,B,E,F,K,prior,res,done_,fixed,fr,paired⟩,
    t,u,X,Y,loc,name,A,B,E,F,K,res,done_,fr,paired,attached done_ arg outside⟩
  · unfold stepCost;omega
  exact max_le (max_le le_rfl first.output_size)
    (le_trans last.output_size first.output_size)

theorem program_growing : RecordFields.Growing program :=
  (resolve_growing.seq patch_effect 0).seq ReturnLinks.growing 0

end Operand
end Prepare

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
