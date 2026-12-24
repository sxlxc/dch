module

public import DCH.Hull.ChartBucketRisePatchCascadeNumericCommit
import Mathlib.Tactic

/-! Localize the precise linked sequence read by packing, including the terminal descriptor and both key addresses of each child. -/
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

variable {r' : Splice} {B : Finset ℕ}

open Sentinels.Symbolic (nodes powers)
open SymbolicPath (Snapshot)
variable {tX : Tier n} {yT : Tier (height+1)}

variable {marks : ℕ→ℕ} {st : Sentinels.Symbolic.RecordKeys.Store ℕ} {tag : Point→ℕ}
open NavigationSpliceRepack (hide)
open PageResidentMachine (item)
open PageEditMachine (keyRow descRow)
open QueryPageMachine (endpoint)
open BTree.Addressed.DirectoryMachine (Stored)
variable {h₀ h₁ h₂ : Rows 4} {lo hi root_ : ℕ}

namespace Numeric
open NavigationCommit (core ParentTip)
open NavigationRetirement (Owned)
open PagePackMachine (Forest)
open Arena (clearedRows)
open NavigationSpliceRepack (projected)
variable {α : Type} {addr flag : α→ℕ}
  {s₀ s₁ s₂ : NavigationPageArena.Mem}
  {fallback : Item α} {xs : List (Item α)} {arity : ℕ}
  {prev old : List ℕ} {cell hd_ : ℕ} {head : Word}
  {image : Incremental.ResidentBase.Image}

def shared (h k : Rows 4) := mask h (h.keys.filter (fun i => h.lookup i≠k.lookup i))

theorem common {r : Fin 4→Word} (one : h₀.lookup i=some r) (two : h₁.lookup i=some r) :
    (shared h₀ h₁).lookup i=some r := by
  simp [shared,mask_lookup,one,two]

theorem shared_first (h k : Rows 4) : Kept (shared h k) h := localKept _ _

theorem shared_second (h k : Rows 4) : Kept (shared h k) k := by
  intro i row rd
  rw [shared,mask_lookup] at rd
  split at rd
  · contradiction
  rename_i clear
  have same : h.lookup i=k.lookup i := by
    by_contra fail
    exact clear (Finset.mem_filter.mpr ⟨Finmap.mem_of_lookup_eq_some rd,fail⟩)
  exact same.symm.trans rd

theorem terminal_shared (mv : Transfer h₀ h₁ p a st) (keep : Kept base h₀)
    (ref : Ref id base (.tip elem) d) (ptr : Held h₀ elem.data 3 (.ptr d))
    (mem : elem∈PageCollectMachine.items st.dir) :
    Ref id (shared base h₁) (.tip elem) d := by
  obtain ⟨l,u,m,rd,low_,high_,leaf⟩ := ref.read
  have supported : Terminal h₀ elem d l u m :=
    ⟨ptr,keep _ _ rd,keep _ _ low_,keep _ _ high_,leaf.mono keep⟩
  have later := mv.outside _ mem _ _ _ _ supported
  refine ⟨l,u,m,common rd later.descriptor,common low_ later.lower,common high_ later.upper,?_⟩
  cases leaf with
  | tip entry =>
    cases later.leaf with
    | tip read => exact .tip (common entry read)

def cellRow (u : Cell) (cs : List Cell) := PagePackMachine.listRow u.descriptor (NavigationChildren.start cs)

def Sequence (h : Rows 4) : List Cell → Prop
  | [] => True
  | v::vs => h.lookup v.address=some (cellRow v vs) ∧ Sequence h vs

theorem sequence_of_rows
    (chain : NavigationChildren.RowsAt h cs) : Sequence (Arena.project h) cs := by
  induction cs with
  | nil => trivial
  | cons v vs ih =>
    refine ⟨?_,ih chain.2⟩
    rw [Arena.project_lookup,chain.1]
    apply congrArg some;funext j;fin_cases j <;> rfl

abbrev Pointers (h : Rows 4) :=
  List.Forall₂ (fun (v : Cell) (e : Item ℕ) => Held h e.data 3 (.ptr v.descriptor))

theorem forest_shared {ys : List (Item ℕ)}
    (mv : Transfer h₀ h₁ p a st) (keep : Kept base h₀)
    (chain : Sequence h₀ cs)
    (since_ : ∀u∈cs,u∈a.children)
    (member : ∀e∈ys,e∈PageCollectMachine.items st.dir)
    (pins : Pointers h₀ cs ys)
    (stream : Forest id base (NavigationChildren.start cs) (ys.map Page.tip)) :
    Forest id (shared base h₁) (NavigationChildren.start cs) (ys.map Page.tip) := by
  induction pins with
  | nil => exact .nil
  | @cons c e cs ys pin _ ih =>
    rw [NavigationChildren.start,List.map_cons] at stream
    cases stream with
    | cons rd ref rest =>
      rename_i next _
      have equal := Option.some.inj ((keep _ _ rd).symm.trans chain.1)
      have ptr := Word.ptr.inj (congrFun equal 0)
      have tail := congrFun equal 1
      change next=NavigationChildren.start cs at tail
      rw [tail] at rest
      rw [ptr] at ref
      have live : c.address∈localRows a p :=
        List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_append_right _ (List.mem_map.mpr ⟨_,since_ _ List.mem_cons_self,rfl⟩)))
      rw [equal] at rd
      exact .cons (i:=c.descriptor) (tail:=NavigationChildren.start cs) (common rd (mv.inside _ live _ chain.1))
        (terminal_shared mv keep ref pin (member _ List.mem_cons_self))
        (ih chain.2 (fun u mem => since_ _ (List.mem_cons_of_mem _ mem))
          (fun v mem => member _ (List.mem_cons_of_mem _ mem)) rest)

end Numeric

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
