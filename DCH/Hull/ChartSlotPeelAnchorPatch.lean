module

public import DCH.Hull.ChartSlotPeelAnchorDuo
import Mathlib.Tactic

/-! Transport the paid controller to the next call through the header patch and backlink loop. -/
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

open Merger.Physical (Base)
open JoinDelete.Physical.ForkPath.Borrowed
open SingletonEdit.Upper (side)
open Wire (Scanned)

variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {ranks : Finset ℕ} {v : Layer hs ranks d p H}
  {I : Merger.Inputs} {loc name : Point → ℕ} {dir ll rr : ℕ}
  {P Q U V E F Z W : List Vertex} {skipped : List Point}
  {b a c u : Store 16 9} {w : Word}

local notation "report_" => (packet v.lines p)
local notation "lowerRows" => v.pair.fork.lowerCache
local notation "upperRows" => v.pair.fork.upperCache

local notation "left_" => (v.leftBlock.lines.erase p)
local notation "right_" => (v.rightBlock.lines.erase p)

open Merger.Physical.SharedHandle.Alignment (locate)
open JoinDelete (inputsAt)
open Charged (Ledger JoinCall)
open Merger.Physical.PaperReplace.Direct.Junction.Gaps
variable {e e' : Ledger} {ticks high : ℕ}
local notation "input_" => (packet v.chosen.lines p)
local notation "lowerRate" => (Compact.Zig.Port.Anchor.rate Books.rate)
local notation "lowerSpace" => (Compact.Zig.Port.Anchor.capacity Books.rate)

open JoinDelete.Physical.ReplyCopy (Passed)
open JoinDelete.Physical.ForkPath (Packet)
variable {first : Word}
def Renewed (v : Layer hs ranks d p H) (e : Ledger) (J : Rows 9) :=
  ∀{D : Rows 9} {P Q : List Vertex},
    ∀q : Wire.Mounted D J d (v.leftBlock.lines.erase p) (v.rightBlock.lines.erase p) P Q
      v.leftNode v.rightNode v.child v.leaf v.root, Managed q e

def Scratch (v : Layer hs ranks d p H) (J : Rows 9) :=
    Wire.word J v.child 7=Wire.word H v.child 7 ∧
      Wire.word J v.root 7=Wire.word H v.root 7

theorem Pin.renew {lo up : Point → ℕ} {pre post lhs rhs : List Vertex}
    (h : Pin v e w s u skipped P Q) (res : Resolved v w s u skipped)
    (put : Patched v w s u t X Y lo up pre post lhs rhs K)
    (scan : Scanned t.heap c.heap (X++Y))
    (scratch : Scratch v c.heap) : Renewed v e c.heap := by
  obtain ⟨a,k,b,loc,name,R,low,same,high,carry,back,phase,paid⟩ := h
  obtain ⟨_,_,_,_,record⟩ := retained_caches res low same high carry back phase put scan
  intro D U V q
  exact managed q (kept_roots res put scan scratch).1 record.low paid

def PatchTrace (v : Layer hs ranks d p H) (e : Ledger) (s : Store 16 9) (first : Word)
    (e' : Ledger) (c : Store 16 9) (ticks high : ℕ) :=
  let R := packet v.lines p
  ∃u t time,
    Duo v e s first e' u time high ∧
    patch.Runs u t (48*R.length+132) u.size ∧
    ReturnLinks.code.Runs t c (15*R.length+13) t.size ∧
    ticks=time+63*R.length+147

open ReturnLinks in
theorem back (ledger : Managed v.pair e) (active : Online v.pair) (pending : Dormant v s.heap w)
    (passed : Passed s v.y.addr v.x.addr v.child w (head v.pair.fork.lower))
    (pkt : Packet d s.heap input_ (s.reg 1)) (feed : Fresh v s P Q first) :
    ∃e' skipped c ticks high,PatchTrace v e s first e' c ticks high ∧
      ticks+e'.phi≤e.phi+(lowerRate+1360)*(1+(input_).length+(report_).length) ∧
      high≤max (s.size+lowerSpace*(1+Compact.Zig.RimDelete.count v.before+(input_).length)) c.size ∧
      Complete v w s c skipped P Q ∧ RepairedCaches v w s c skipped P Q ∧
      Scratch v c.heap ∧ Renewed v e' c.heap := by
  obtain ⟨e',skip,u,cost,cap,first_,paid,bound,res,arg,index⟩ :=
    duplex ledger active pending passed pkt feed
  obtain ⟨X,Y,loc,name,A,B,E,F,edits⟩ := res.edits
  obtain ⟨t,K,last,done_⟩ := patch_runs res edits
  have prior : Step v w s t skip :=
    ⟨res.path,done_.window,done_.parent,fun _ hi off => done_.frame res hi off,
      u,X,Y,loc,name,A,B,E,F,K,res,done_⟩
  obtain ⟨c,links,fixed,fr,paired,outside⟩ := code_runs_keep res done_
  have len : X.length=(report_).length := by
    simpa using congrArg List.length done_.input.returned.low.order
  have amount : c.size=t.size := congrArg Finset.card fr.1
  have scratch : Scratch v c.heap := by
    obtain ⟨bot,top⟩ := patch_scratch res edits last
    have pass (i) (hi : i∈publicNodes v) :
        Wire.word u.heap i 7=Wire.word H i 7 :=
      (active_rows res _ hi 7).trans (res.old.records _ (categories v hi).1 7 (.inl (by decide)))
    exact ⟨(fr.2.2 _ 7 (by decide) (by decide)).trans
        (bot.trans (pass _ (List.mem_append_left _ List.mem_cons_self))),
      (fr.2.2 _ 7 (by decide) (by decide)).trans
        (top.trans (pass _ (List.mem_append_right _ List.mem_cons_self)))⟩
  rw [len] at links
  refine ⟨e',skip,c,_,_,⟨u,t,cost,first_,last,links,rfl⟩,?_,?_,
    ⟨⟨prior.receipt,keep_window prior.window fixed fr (untouched_root done_),
      (fixed _ (by decide)).trans prior.parent,amount.trans prior.size,
      fun _ live off => paired_frame res done_ fr live off,
      t,u,X,Y,loc,name,A,B,E,F,K,prior,res,done_,fixed,fr,paired⟩,
    t,u,X,Y,loc,name,A,B,E,F,K,res,done_,fr,paired,attached done_ arg outside⟩,
    ⟨t,u,X,Y,loc,name,A,B,E,F,K,res,index.anchors,done_,fr,paired,attached done_ arg outside⟩,
    scratch,index.renew res done_ fr scratch⟩
  · rw [Nat.add_mul] at paid ⊢
    omega
  rw [amount,prior.size,←res.size]
  exact bound

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare.Operand.Index
