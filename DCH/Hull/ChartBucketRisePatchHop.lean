module

public import DCH.Hull.ChartBucketRisePatchReserved
import Mathlib.Tactic

/-! Lift the in-place singleton return to the merger’s register bank. Read the actual predecessor frame from register 56 and restore the carrying page and descriptor for the next iteration. -/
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


theorem retarget {α β γ : Type} {paths_ : List (Sentinels.Symbolic.Page.Frame α)}
    {map_ : α→β} (next_ : α→γ)
    (input : Patch.Raw heap ptr (paths_.map (Page.Frame.named c.tag map_)) R₀) :
    Patch.Raw heap ptr (paths_.map (Page.Frame.named c.tag next_)) R₀ := by
  induction paths_ generalizing ptr R₀ with
  | nil => cases input;exact .nil
  | cons hd tl ih =>
    rw [List.map_cons] at input ⊢
    cases input with
    | cons rd free rest =>
      have same : PageEditMachine.side (Page.Frame.named c.tag map_ hd)=
          PageEditMachine.side (Page.Frame.named c.tag next_ hd) := by cases hd <;> rfl
      rw [same] at rd
      exact .cons rd free (ih rest)

theorem transfer (c : Config) (page : ℕ→ℕ) (x : Leaf) (height : ℕ) (parent : Tier (height+2))
    (input : Patch.Raw heap ptr (Carry.frame c x (height+1) parent).focus.path R₀) :
    let st := namedStore c page (height+1) parent
    Patch.Raw heap ptr (st.dir.seek (Key.named c.tag x) []).ret.1.path R₀ := by
  let f := namedFocus c page x (height+1) parent
  have named := Page.seek_named c.tag (location page (height+1)) x parent.2.dir []
  simp only [List.map_nil] at named
  have eq : ((namedStore c page (height+1) parent).dir.seek (Key.named c.tag x) []).ret.1=f :=
    congrArg (fun u => u.ret.1) named
  dsimp only
  rw [eq]
  exact retarget (c:=c) (paths_:=(Up.focus c x (height+1) parent).path) (map_:=treeNamed c.tag (height+1))
    (location page (height+1)) input

def bring : Split.Log.Code := ops [.assignment (.copy 45 28),.read 56 0 29,.read 56 2 21,.read 56 3 56]
def announce : Split.Log.Code := ops [.assignment (.copy 29 45),.assignment (.copy 25 1),.assignment (.clear 2)]
def hop := Routine.seq 62 (bring.code 62) (.seq 62 (Patch.repair.bank 31) (announce.code 62))

theorem bring_exec (s : Split.Log.Mem) (pg : s.reg 45=.ptr i) (hd_ : s.reg 56=.ptr j)
    (rd : (Arena.project (F:=4) s.heap).lookup j=some (frameRow p n cursor tail)) :
    ∃t,bring.exec s=some t ∧ t.heap=s.heap ∧ t.reg 28=.ptr i ∧ t.reg 29=.ptr p ∧
      t.reg 21=cursor ∧ t.reg 56=tail ∧ ∀k : Fin 63,57≤k → t.reg k=s.reg k := by
  obtain ⟨row,hit,eq⟩ := LeafPage.Numeric.physical rd
  have page_ : row 0=.ptr p := congrFun eq 0
  have path : row 2=cursor := congrFun eq 2
  have next_ : row 3=tail := congrFun eq 3
  let t := (((s.put 28 (.ptr i)).put 29 (.ptr p)).put 21 cursor).put 56 tail
  refine ⟨t,?_,rfl,rfl,rfl,rfl,rfl,?_⟩
  · simp [bring,ops,Script.exec,Atom.exec,Assignment.eval,pg,hd_,hit,page_,path,next_,t,Store.put]
  · intro k hi
    simp [t,Store.put,show k≠28 by omega,show k≠29 by omega,show k≠21 by omega,show k≠56 by omega]

theorem announce_exec (s : Split.Log.Mem) (pg : s.reg 29=.ptr p) (arg : s.reg 25=.ptr d) :
    ∃t,announce.exec s=some t ∧ t.heap=s.heap ∧ t.reg 45=.ptr p ∧ t.reg 1=.ptr d ∧
      t.reg 2=.nil ∧ ∀k : Fin 63,56≤k → t.reg k=s.reg k := by
  let t := ((s.put 45 (.ptr p)).put 1 (.ptr d)).put 2 .nil
  refine ⟨t,?_,rfl,rfl,rfl,rfl,?_⟩
  · simp [announce,ops,Script.exec,Atom.exec,Assignment.eval,pg,arg,t,Store.put]
  · intro k hi
    simp [t,Store.put,show k≠45 by omega,show k≠1 by omega,show k≠2 by omega]

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
