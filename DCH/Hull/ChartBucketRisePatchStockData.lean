module

public import DCH.Hull.ChartBucketRisePatchRacked
import Mathlib.Tactic

/-! Recover the parent data needed by search and overflow from refreshed bounds and stable descriptor pointers. -/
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

def Pointers (c : Config) (h k : Rows 6) :=
  ∀i,c.active i → ∀d,Held (Arena.project h) (c.page i) 3 (.ptr d) →
    Held (Arena.project k) (c.page i) 3 (.ptr d)

theorem Pointers.follow (one : Pointers c h k) (two : Pointers c k q) : Pointers c h q :=
  fun i hi d old => two i hi d (one i hi d old)

def Label (c : Config) (h : Rows 6) (u : Cell) (e : Element) :=
  Held (Arena.project h) e.data 3 (.ptr u.descriptor) ∧ ∃i,c.active i ∧ e.data=c.page i

theorem Edge.lab {u : Cell} (old : Edge c m h fb p a u elem) : Label c h u elem :=
  ⟨old.1,old.2.2⟩

theorem Label.move {u : Cell} {e' : Element} (old : Label c h u elem) (same : elem.data=e'.data) :
    Label c h u e' := by
  unfold Label
  rw [←same]
  exact old

theorem edges_of_labels {entries_ : List Element}
    (old : List.Forall₂ (Label c h) cs entries_) (ptr : Pointers c h k)
    (visible : ∀e∈entries_,let base := Arena.project (F:=4) (masked a p k (images c m))
      Bounds id (Carry.slot base) fb c.tag base e) :
    List.Forall₂ (Edge c m k fb p a) cs entries_ := by
  induction old with
  | nil => exact .nil
  | @cons u e _ _ label _ ih =>
    have first_ := label.1
    obtain ⟨j,active,loc⟩ := label.2
    rw [loc] at first_
    have stable := ptr j active _ first_
    rw [←loc] at stable
    have valid := visible e List.mem_cons_self
    obtain ⟨row,d,read,field,ref⟩ := valid.indexed e List.mem_cons_self
    have through : Preserves (masked a p k (images c m)) k :=
      fun _ _ hit => a.subset p k _ _ (mask_keep _ _ _ _ hit)
    have at_ : Held (Arena.project k) e.data 3 (.ptr d) :=
      ⟨row,NavigationSpliceRepack.projected through _ _ read,field⟩
    obtain rfl := Word.ptr.inj (Carry.field_unique at_ stable)
    exact .cons ⟨stable,⟨ref,valid⟩,label.2⟩ (ih (fun e hit => visible e (List.mem_cons_of_mem _ hit)))

theorem agree_layer {pg : Sentinels.Symbolic.Page (Tier (height+1))}
    (young : Well (height+1) (fun z => z.1<first ∧ c.active z.1) pg)
    (agree : Agree c first page) :
    Page.named c.tag (location page (height+1)) pg=Page.named c.tag (location c.page (height+1)) pg := by
  induction young with
  | @tip t ok =>
    change Page.tip (key c page (height+1) t)=Page.tip (key c c.page (height+1) t)
    obtain ⟨j,st⟩ := t
    rw [Carry.key_node,Carry.key_node,agree _ ok.1]
  | link _ _ il ir => simp only [Sentinels.Symbolic.Page.link,Page.named,il,ir]

theorem Racked.data
    (made : Racked c m k fb height (updatedParent c x height parent child_) a)
    (old : Data c m h source fb first height parent a)
    (same : (Carry.child c x (height+1) parent).1=child_.1)
    (ptr : Pointers c h k) (payload : Preserves source k) :
    Data c m k source fb first height (updatedParent c x height parent child_) a := by
  let t := updatedParent c x height parent child_
  have young : Well (height+1) (fun z => z.1<first ∧ c.active z.1) t.2.dir := by
    have chosen : (Carry.child c x (height+1) parent).1<first ∧ c.active (Carry.child c x (height+1) parent).1 :=
      (retrace (Sentinels.Symbolic.powers c.tag) x old.young []).1
    rw [same] at chosen
    exact old.young.closed _ x [] (fun _ h => h) (.tip (t:=child_) chosen)
  refine ⟨old.active,made.reserved,old.ordinary,old.history,old.length,old.distinct,?_,young,
    fun page => updated_canonical (old.canonical page) x child_,?_⟩
  · intro i row rd
    exact (a.outside (c.page parent.1) k (off (Finmap.mem_of_lookup_eq_some (old.source_ _ _ rd)))).trans
      (payload _ _ rd)
  intro page agree
  have named : (namedStore c page (height+1) t).dir=(namedStore c c.page (height+1) t).dir :=
    agree_layer young agree
  rw [named]
  refine edges_of_labels ?_ ptr made.children
  obtain ⟨left,at_,right,split,pre,cur,post⟩ := locate old x (fun _ _ => rfl)
  rw [updated_items,split]
  exact List.rel_append (pre.imp (fun _ _ lab => lab.lab))
    (.cons (cur.lab.move (congrArg c.page same)) (post.imp (fun _ _ lab => lab.lab)))

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
