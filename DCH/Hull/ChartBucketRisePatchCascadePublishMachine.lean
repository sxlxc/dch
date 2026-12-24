module

public import DCH.Hull.ChartBucketRisePatchCascadePublishDischarge
public import DCH.Hull.ChartBucketRisePatchProbeCommand
import Mathlib.Tactic

/-! A single executable on the widened physical registers performs the descent, propagation, admission, and historical transaction. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
open PointerMachine HeapFrame IntervalTree Parametric Kinetic
open Sentinels.Symbolic.RecordKeys
open Sentinels.Symbolic (Leaf)
open BucketMemory.Native.Historical (Preserves SideAt)
open NavigationChildren (Cell Spine)
open NavigationSpliceRepack (externalHeap)
open PairPage (Seat Named Child)
open scoped Classical

variable {c post : Config} {epoch : Epoch} {fb : Row} {x : Leaf} {z : Parent} {o : Ordering}
    {a : Layout} {r : Splice} {u v : Split.Log.Mem} {l : Side}
    {h k q source : Rows 6} {m b : Fleet}

variable {slot : ResidentFleet.Slot} {j side left_ right_ root : ℕ} {ord nav : List ℕ} {db : DB}
open BucketMemory.Native (Joint)
open NavigationSpliceRepack (localKept)
open PairPage (Bare plain mask mask_project kept_page mask_keep mask_keys hidden opaque_)
open QueryPageMachine (selected directory)
open HierarchySeekMachine (Held Handles)
variable {f : Named→ℕ} {cs : List Cell} {es : List Entry} {keys : ℕ→ℕ}
open NavigationChildren (cells)
variable {s t : PairPage.Mem} {i next d n : ℕ} {y : Child} {q' : Rows 6} {e : Entry}
variable {w : Word}

open Batch (atExtra Extras)
open PairPage (mask_lookup)
variable {e' : Extras} {out : Epoch}


variable {A : Finset ℕ} {frame own after : Rows 6}

namespace Rise
open NavigationPublishSplit (footprint)
open Shield (More marker)
open NavigationCommit (higher)
open Merger.Physical.BridgeCode (Script Atom ops)
variable {k' : Side} {ord' nav' : List ℕ} {p hd hd' : ℕ}

open Enrol (Book Added Vacant expand)
variable {P : Config} {w' : Fin 6→Word} {book : Book} {s' t' : PairPage.Mem}

variable {P' : Config} {m' b' : Fleet} {src dst after_ : Split.Log.Mem}
    {id_ : Branch→ℕ} {node other : Branch} {pick : Branch→ℕ}

namespace ChildEdit
variable {names : Names} {g : ℕ} {a' : Layout}
open Incremental.ResidentBase (emptyImage)


namespace Ancestor
open Carry (Tip Tier Shelf Agree namedStore namedFocus Element)
open NavigationRepairFocus (prior following)
variable {height : ℕ} {parent : Tier (height+2)} {nodeX : Tier (height+1)}
    {page : ℕ→ℕ} {T L R : Layout}

open Patch (Shell Ports Mutation Foot Pin)
open HierarchySeekMachine.Headers (Managed)
open HierarchySeekMachine (frameRow)
open NavigationBuildMachine (Bounds)
open PageEditMachine (Kept)
open Carry (location)
open scoped Classical

variable {f_ : Shell} {pin_ pin' : Ports} {A' R₀ : Finset ℕ} {stack : List Record}
    {ptr tail : Word} {base heap : Rows 4} {cursor : Word}
    {src_ : Item ℕ → Ports → ℕ → Prop} {slots : ℕ→ℕ} {elem : Item ℕ}

local notation "paths" => Seek.frames

variable {trash : List ℕ} {frame_ : Record}

open Carry (key growth grow fixPage cost)
variable {child_ : Tier (height+1)} {first : ℕ}

variable {changed_ remaining above : Finset ℕ}

open Merger.Physical.BridgeCode (set assign)
open HierarchySeekMachine (flagWord)
variable {n₀ : ℕ} {origin updated : Tier (n₀+1)} {finalTree : Tier (height+1)}

variable {final_ : Finset ℕ} {marker_ : ℕ}

variable {before mid afterW : Seek.Full} {extra : Fin 16→Word} {ids : Finset ℕ} {layout_ : ℕ→Layout}
local notation "ξ" => NavigationRoute.port
open Registry.Native (fresh fresh_free)

open NavigationPublishSplit (Published available)
open NavigationSpliceRepack (localized projectedCore hide projected no_alias)
open NavigationChildren (start)
open PageEditMachine (Ref)

variable {cut : Finset ℕ}

variable {N M : ℕ}

variable {stop dst' : Up.Wide}

variable {barrier slice : Finset ℕ}


namespace Cascade
variable {lhs rhs : Tier (height+1)} {de : ℕ}
open Carry (Args)
open NavigationOverflow (sequence newCells)
open NavigationRepairFocus (prior following)
local notation "Entries" => Sentinels.Symbolic.RecordKeys.Store ℕ


namespace Publish
open Sentinels.Symbolic (nodes powers self writeRoots publish)
open SymbolicPath (cache_map contexts well_map cluster cluster_middle)
variable {n : ℕ} {t : Tier n} {v₀ : Tier (n+1)}
  {G H : Tier n → Prop} {g₀ g₁ : ℕ→Sentinels.Symbolic.Site}
  {gr : Carry.Results n} {rows : List ℕ}
  {shelf : Sentinels.Symbolic.Store (Tier n)}

variable {batch : Sentinels.Symbolic.Batch n} {wr : List Sentinels.Symbolic.Site}
    {fresh_ addr : ℕ} {valid : List ℕ}

variable {hasRoot : Bool} {requested : List ℕ} {marks : ℕ→ℕ}
def machine : Routine Rise.R 6 := .seq (Rise.regs (slot_ 62)) (Entry.program.bank width_)
  (RegisterMap.program history Rise.regs)

theorem project_regs (s : Up.Wide) (e : Fin width_→Word) :
    RegisterMap.gather Rise.regs (s.extend e)=(RegisterMap.gather Up.mapRegs s).extend e := by
  have eq := Rise.mapped (s.base (K:=16)) (s.extra (K:=16)) e
  rw [←Up.view,Store.extend_base] at eq
  exact eq

def fee (N M : ℕ) (c : Config) (epoch : Epoch) (x : Leaf) :=
  Entry.budget N M c epoch x + 37 + 37*keyTime c epoch x

theorem machine_runs
    (limit : PageKeyMachine.clock=N) (compareTime : NavigationCompare.clock=M)
    (large : 256≤c.exponent) (logical : Packet.Current c epoch)
    (old : Endpoint c m before.heap frame epoch fb source w)
    (miss : ¬Fits c epoch x)
    (input : SideAt fb c.tag source i (.key (Key.named c.tag x)))
    (query : before.reg (ξ 22)=.ptr i) (atNode : before.reg (ξ 20)=c.root)
    (side : before.reg (ξ 21)=w) (degree_ : before.reg (ξ 26)=.scalar ((degree c.exponent:ℕ):ℝ))
    (extra : Fin 16→Word) (e : Fin width_→Word) :
    ∃t P b time,machine.Runs ((before.extend extra).extend e) t time
        (c.space before.heap m+allowance c epoch x+Buckets.spare c) ∧
      t.reg (Rise.regs (slot_ 0))=P.root ∧
      Ancestor.Executed c P b epoch x fb source frame before.heap t.heap (t.reg (Rise.regs (slot_ 1))) ∧
      Rise.Charged M c P epoch x m b time (fee N M c epoch x) ∧
      P.space t.heap b≤c.space before.heap m+allowance c epoch x := by
  obtain ⟨height,nodeX,ids,layout_,marks,tree_,covered⟩ := old.pages
  obtain ⟨stop,go,post,b,mid,afterW,r,q,u,start_,P,b',v,page,hasRoot,done,build⟩ :=
    underway split_layout limit compareTime large logical old tree_ covered miss input query atNode side degree_ extra
  obtain ⟨n,t,ready⟩ := snapshot start_ done tree_ large logical
  obtain ⟨view_,pages⟩ := build ready
  obtain ⟨out,next,time,last,result⟩ := return_runs compareTime start_ done tree_ large logical old rfl
    go.output_size ready view_ pages e
  rw [←project_regs] at last
  have run := RegisterMap.runs history Rise.regs (stop.extend e).reg last
  rw [RegisterMap.store_gather] at run
  have body := Routine.seq_runs (Rise.regs (slot_ 62)) (Entry.program.bank_runs e go) run
  have le : before.size≤c.space before.heap m := (LeafPage.lift_archive old.archive (mask_keep _ _)).index.space
  refine ⟨_,reopen P t.1,next,_,body.mono le_rfl (max_le ?_ le_rfl),
    (RegisterMap.inside Rise.regs _ _ _).trans result.root,?_,result.bill.more ?_,result.space⟩
  · rw [Entry.room_eq]
    unfold allowance;omega
  · rw [show (RegisterMap.store Rise.regs (stop.extend e).reg out).reg (Rise.regs (slot_ 1))=out.reg (slot_ 1)
      from RegisterMap.inside ..]
    exact result.executed
  · unfold fee;omega

end Publish

end Cascade
end Ancestor
end ChildEdit
end Rise
end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
