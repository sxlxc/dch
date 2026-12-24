module

public import DCH.Hull.ChartSlotVerticalBridge
import Mathlib.Tactic

/-! Run the selected native Replace on the actual bottom packet and locator. The packed return carries the same public result, a transferred ordered list, and a fresh release head. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary
open PointerMachine HeapFrame JoinDelete.Physical
open Merger.Physical.SourceSplice (setField set_keys set_read)
open scoped Classical
variable {H K J : Rows 9} {base node i j n : ℕ}

namespace Descent
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Lift (Kept)

variable {s t u : Machine} {m k z frame : Rows 6} {mate : ℕ → ℕ}
  {b parent child leaf last : ℕ}

variable {d : JoinDelete.Physical.Directory} {p : Point} {a slot : ℕ} {side : Bool}
  {σ : Type} {op : Merger.Operations σ}
  {rep : Rows 9 → ℕ → σ → Merger.Inputs → Merger.LocatorTable → Prop}
  {M : Bool → Lift.Code 10} {cap dir handle : ℕ}

def merge (M : Bool → Lift.Code 10) : Program := .branch isLeft (execute (M false)) (execute (M true))

structure Site (H : Rows 9) (d : JoinDelete.Physical.Directory) (p : Point)
    (a slot leaf last dir handle : ℕ) (side : Bool) (s : Machine) : Prop where
  args : Arguments H d p a slot leaf last side s
  pick : isLeft.target s=some (!side)
  handleAt : s.reg 0=.ptr handle
  directoryAt : s.reg 9=.ptr dir
  back : FingerTree.Code.read H handle 8=some (.ptr dir)

theorem site (args : Arguments H d p a slot leaf last side s)
    (pick : isLeft.target s=some (!side)) :
    ∃dir handle,Site H d p a slot leaf last dir handle side s := by
  obtain ⟨handle,dir,_,_,ptr,root,_,_,back,_⟩ := args.locator
  exact ⟨dir,handle,args,pick,ptr,root,back⟩

theorem moved_packet {g : Names} {xs : List Point} {w : Word}
    (e : Embeds g ∅ H K) (packet : ForkPath.Packet d H xs w) :
    ForkPath.Packet (Lift.directory g d) K xs (word g w) := by
  obtain ⟨ys,ptr,old,pts,same⟩ := packet.contents
  refine ⟨ys.map (Lift.moved g),?_,Lift.renamed_chain e old,?_,?_⟩
  · rw [ptr];cases ys <;> rfl
  · rw [List.map_map];exact pts
  · intro c hc
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hc
    exact congrArg g (same _ hv)

structure Merged (op : Merger.Operations σ)
    (rep : Rows 9 → ℕ → σ → Merger.Inputs → Merger.LocatorTable → Prop)
    (d : JoinDelete.Physical.Directory) (p : Point) (side : Bool) (dir handle : ℕ)
    (cache : σ) (I : Merger.Inputs) (s t : Machine) (H K : Rows 9)
    (ans : Merger.CallResult σ) : Prop where
  chosen : op.replace cache side handle [] ans
  readout : ans.output.map (op.read ans.state)=(I.report (I.replace side p [])).map some
  result : let newI := I.replace side p []
           let L := I.report newI
           ∃b : Lift.Raw 10,∃g : Names,∃loc : Merger.LocatorTable,
             Reply s t b H K g ∧ rep b.heap dir ans.state newI loc ∧
             ForkPath.Transfer d b.heap L (b.reg 0) loc (fun k => rep k dir ans.state newI loc) ∧
             ForkPath.Packet (Lift.directory g d) K L (t.reg 0)

theorem merge_runs (contract : ForkPath.Replace M op d rep cap)
    (safe : RecordFields.Growing (M side)) (ok : Ready s H mate m frame) (closed : Lift.Closed H)
    (entry : Site H d p a slot leaf last dir handle side s)
    (cache : σ) (I : Merger.Inputs) (loc : Merger.LocatorTable)
    (resident : rep H dir cache I loc) (legal : Merger.LegalReplace I side p [])
    (same : loc.locate p=handle) (fit : H.keys.card≤cap) :
    let L := I.report (I.replace side p [])
    ∃t k K next ans, (merge M).Runs s t (7*ans.time+49*L.length+87)
      (s.size+2*(cap-H.keys.card)) ∧
      Ready t K next k frame ∧ Kept H m mate K k next ∧
      Merged op rep d p side dir handle cache I s t H K ans := by
  obtain ⟨start,ready,ptr,packet,name⟩ := boot_runs ok closed entry.args
  obtain ⟨b,ans,loc',step,chosen,now,readout,send⟩ :=
    contract (raw (startAt s) H) dir cache I loc side p [] resident legal fit
      (ptr.trans (entry.handleAt.trans (congrArg Word.ptr same.symm)))
      (packet.symm ▸ entry.args.packet) (name.trans entry.directoryAt)
  obtain ⟨t,k,K,next,g,run,done_,kept,reply⟩ := execute_runs safe ready start step
  have output := congrArg List.length readout
  rw [List.length_map,List.length_map] at output
  rw [output] at run
  have selected : (if !side then execute (M false) else execute (M true)).Runs s t
      (7*(ans.time+7*(I.report (I.replace side p [])).length+6)+44)
      (s.size+2*(cap-H.keys.card)) := by cases side <;> exact run
  have full := Routine.branch_runs (P:=execute (M false)) (Q:=execute (M true)) entry.pick selected
  rw [same] at chosen
  refine ⟨t,k,K,next,ans,full.mono (by omega) (by omega),done_,kept,chosen,readout,b,g,loc',
    reply,now,send,?_⟩
  rw [reply.packet]
  exact moved_packet reply.image send.packet

end Descent

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary
