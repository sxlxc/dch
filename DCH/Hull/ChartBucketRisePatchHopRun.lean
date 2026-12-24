module

public import DCH.Hull.ChartBucketRisePatchScope
import Mathlib.Tactic

/-! A complete physical singleton step in the ascent loop. The routine reads its pending ancestor, repairs both directories in place and returns the parent in exactly the carrying registers. -/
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


structure Carried (s t : Split.Log.Mem) (f : Shell) (tail : Word) : Prop where
  page : t.reg 45=.ptr f.page
  descriptor : t.reg 1=.ptr f.descriptor
  one : t.reg 2=.nil
  next : t.reg 56=tail
  saved : ∀j : Fin 63,57≤j → t.reg j=s.reg j

def answer (c : Config) (page : ℕ→ℕ) (x : Leaf) (height : ℕ)
    (parent : Tier (height+2)) (e : Item ℕ) :=
  let st := namedStore c page (height+1) parent
  let site := (st.dir.seek (Key.named c.tag x) []).ret.1
  st.repair (degree c.exponent) site (.one e)

def costOne (c : Config) (page : ℕ→ℕ) (x : Leaf) (height : ℕ)
    (parent : Tier (height+2)) (e : Item ℕ) :=
  40*(answer c page x height parent e).time+60

def Others (c : Config) (page : ℕ→ℕ) (x : Leaf) (height : ℕ)
    (parent : Tier (height+2)) (src_ : Item ℕ → Ports → ℕ → Prop)
    (slots : ℕ→ℕ) (fb : Row) (base : Rows 4) :=
  let st := namedStore c page (height+1) parent
  let fs := (st.dir.seek (Key.named c.tag x) []).ret.1.path
  ∀z∈prior fs++following fs,∀v arg,src_ z v arg → Pin id slots fb c.tag base z v arg

theorem hop_runs (s : Split.Log.Mem)
    (canonical : NavigationTraversal.Canonical (namedStore c page (height+1) parent).dir)
    (arity : f_.arity=parent.2.arity)
    (lay : Foot id src_ heap (namedStore c page (height+1) parent).dir pin_ A)
    (same : ∀i∈A,(Arena.project (F:=4) s.heap).lookup i=heap.lookup i)
    (unchanged : (namedFocus c page x (height+1) parent).entry.data=elem.data)
    (base_ : Kept base (Arena.project s.heap)) (off : Disjoint base.keys (R₀∪A))
    (other : Others c page x height parent src_ slots fb base)
    (fresh : NavigationBuildMachine.Bounds id slots fb c.tag base elem)
    (raw : Patch.Raw (Arena.project s.heap) cursor (Carry.frame c x (height+1) parent).focus.path R₀)
    (separate : Disjoint R₀ A)
    (face : Patch.Face (Arena.project s.heap) f_ pin_)
    (clear : Disjoint f_.region (R₀∪A)) (outside_ : Disjoint base.keys f_.region)
    (pg : s.reg 45=.ptr elem.data) (hd_ : s.reg 56=.ptr j)
    (rd : (Arena.project (F:=4) s.heap).lookup j=some (frameRow f_.page parent.2.arity cursor tail)) :
    ∃t dir new_,hop.Runs s t (costOne c page x height parent elem) s.size ∧
      (answer c page x height parent elem).ret=.one ⟨f_.arity,dir⟩ ∧
      Mutation s.heap t.heap ((R₀∪A)∪f_.mutable) ∧
      Patch.Active id slots fb c.tag base (Arena.project t.heap) dir new_ f_ A ∧ new_.node=pin_.node ∧
      Carried s t f_ tail := by
  obtain ⟨a,enter,held,target,at_,zip,next_,keep⟩ := bring_exec s pg hd_ rd
  let b := a.base (K:=31) (R:=32)
  let st := namedStore c page (height+1) parent
  have view : (Patch.lower b).heap=Arena.project s.heap := congrArg Arena.project held
  have named := Page.seek_named c.tag (location page (height+1)) x parent.2.dir []
  simp only [List.map_nil] at named
  have eq : (st.dir.seek (Key.named c.tag x) []).ret.1=namedFocus c page x (height+1) parent :=
    congrArg (fun u => u.ret.1) named
  obtain ⟨v,dir,new_,repair_,result,changed,active,root,up,_,_,d⟩ :=
    Patch.return_runs b st (degree c.exponent) (Key.named c.tag x) canonical arity lay
      (by rw [view];exact same) (by rw [eq];exact unchanged)
      (by rw [view];exact base_) off other fresh (by rw [view];exact transfer c page x height parent raw)
      separate (by rw [view];exact face) clear outside_ at_ target zip
  let u := v.extend (a.extra (K:=31) (R:=32))
  have mid := Patch.repair.bank_runs (a.extra (K:=31) (R:=32)) repair_
  unfold b at mid
  rw [Store.extend_base] at mid
  obtain ⟨t,ev,final,res,desc,one,save⟩ := announce_exec u up d
  have calls := Routine.seq_runs 62 (bring.sound 62 enter).1 (Routine.seq_runs 62 mid (announce.sound 62 ev).1)
  have sizes : a.size=s.size := congrArg (fun h => h.keys.card) held
  have final_ : u.size=a.size := congrArg Finset.card changed.shape
  have bh : b.heap=s.heap := held
  have vh : t.heap=v.heap := final
  rw [bh,←vh] at changed
  change Patch.Active id slots fb c.tag base (Arena.project v.heap) dir new_ f_ A at active
  rw [←vh] at active
  refine ⟨t,dir,new_,calls.mono ?_ ?_,result,changed,active,root,res,desc,one,
    (save 56 (by decide)).trans ((untouched mid 56 (by decide)).trans next_),?_⟩
  · have a₀ : bring.cost=8 := by decide
    have a₁ : announce.cost=6 := by decide
    unfold costOne answer
    dsimp only
    rw [a₀,a₁]
    unfold st
    omega
  · change max s.size (max a.size u.size)≤_;omega
  · intro j ge
    exact (save j (by omega)).trans ((untouched mid j (by omega)).trans (keep j ge))

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
