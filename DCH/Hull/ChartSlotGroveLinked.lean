module

public import DCH.Hull.ChartSlotGroveLinkEntry
import Mathlib.Tactic

/-! One upward step including both counted splices and the owner and extractor downlink pass. The surviving public interval returns unchanged. -/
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


namespace ReturnLinks
open Merger.Physical.SourceSplice (setField set_keys set_read Links nextAt nextAt_head links_append lastWord_head)
open Wire (marked Scanned marked_read)
open Merger.Physical.SharedHandle.Retained (read_live)

variable {c : Store 16 9} {lo hi : Word}




theorem Paired.upper (pair_ : Paired H X Y child root) (hy : y∈Y) :
    ∃x∈X,x.point=y.point ∧ aligned H x y child root := by
  induction pair_ with
  | nil => contradiction
  | cons here _ ih =>
    rcases List.mem_cons.mp hy with rfl|mem
    · exact ⟨_,List.mem_cons_self,here⟩
    obtain ⟨x,hx,p⟩ := ih mem
    exact ⟨_,.tail _ hx,p⟩

theorem Paired.lower (pair_ : Paired H X Y child root) (hx : x∈X) :
    Wire.word H x.addr 2=some (.ptr child) := by
  induction pair_ with
  | nil => contradiction
  | cons here _ ih =>
    rcases List.mem_cons.mp hx with rfl|mem
    · exact here.2.1
    exact ih mem

theorem untouched_root (done_ : Patched v w s u t X Y loc name A B E F K) :
    v.root∉(X++Y).map Merger.Physical.Cell.addr := by
  rw [List.map_append]
  intro mem
  rcases List.mem_append.mp mem with left|right
  · exact done_.input.separate (List.mem_append_right _ left) (List.mem_append_left _ List.mem_cons_self)
  · exact done_.input.disjoint₂ right List.mem_cons_self

theorem keep_window (win : Window d p S node t)
    (fixed : Fixed t c) (fr : Scanned t.heap c.heap X)
    (off : node∉X.map Merger.Physical.Cell.addr) : Window d p S node c := by
  obtain ⟨pre,xs,post,cnt,hull,pts,slot,tail⟩ := win.stored
  have th := fr.thread cnt.chain
  refine ⟨(fixed _ (by decide)).trans win.header,pre,xs,post,⟨th,?_⟩,
    ⟨th.cells,hull.points,hull.handles⟩,pts,(fixed _ (by decide)).trans slot,
    (fixed _ (by decide)).trans tail⟩
  rw [FingerTree.Code.read,fr.2.1 _ off]
  exact cnt.count

theorem paired_frame (res : Resolved v w s u skipped)
    (done_ : Patched v w s u t X Y loc name A B E F K)
    (fr : Scanned t.heap c.heap (X++Y))
    (live : i∈s.heap.keys) (off : i∉v.pair.issued.ownedRows) :
    c.heap.lookup i=s.heap.lookup i := by
  have safe : shield v s i := ⟨live,fun h => off (v.pair.private_ h)⟩
  exact (fr.2.1 i (by rw [List.map_append];exact done_.input.returned.fresh i safe)).trans
    (done_.frame res live off)

structure Repaired (v : Layer hs ranks d p H) (w : Word) (s c : Store 16 9) (skipped : List Point) : Prop where
  receipt : Receipt v.before v.side p (packet v.chosen.lines p) skipped
  window : Window d p v.lines v.root c
  parent : c.reg 8=w
  size : c.size=s.size+volume v
  frame : ∀i∈s.heap.keys,i∉v.pair.issued.ownedRows → c.heap.lookup i=s.heap.lookup i
  records : ∃t u X Y loc name A B E F K,Step v w s t skipped ∧
    Resolved v w s u skipped ∧ Patched v w s u t X Y loc name A B E F K ∧
    Fixed t c ∧ Scanned t.heap c.heap (X++Y) ∧ Paired c.heap X Y v.child v.root

def run : Routine 16 9 := .seq 0 Prepare.step code

theorem runs (pending : Dormant v s.heap w)
    (passed : Passed s v.y.addr v.x.addr v.child w (head v.pair.fork.lower))
    (pkt : Packet d s.heap input_ (s.reg 1)) :
    ∃skipped c,run.Runs s c (stepCost v skipped+15*(report_).length+14)
      (s.size+volume v) ∧ Repaired v w s c skipped := by
  obtain ⟨skip,t,go,first⟩ := step_runs pending passed pkt
  obtain ⟨u,X,Y,lo,hi,A,B,E,F,K,res,done_⟩ := first.records
  obtain ⟨c,links,fixed,fr,paired⟩ := code_runs res done_
  have len : X.length=(report_).length := by
    simpa using congrArg List.length done_.input.returned.low.order
  have amount : c.size=t.size := congrArg Finset.card fr.1
  exact ⟨skip,c,(Routine.seq_runs 0 go links).mono (by omega) (max_le le_rfl go.output_size),
    first.receipt,keep_window first.window fixed fr (untouched_root done_),(fixed _ (by decide)).trans first.parent,
    amount.trans first.size,fun _ live off => paired_frame res done_ fr live off,
    t,u,X,Y,lo,hi,A,B,E,F,K,first,res,done_,fixed,fr,paired⟩

theorem run_growing : RecordFields.Growing run :=
  (step_growing growing_arena).seq growing _

end ReturnLinks
end Prepare

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
