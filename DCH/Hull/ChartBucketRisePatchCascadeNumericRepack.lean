module

public import DCH.Hull.ChartBucketRisePatchCascadeNumericBuild
import Mathlib.Tactic

/-! Construct a reusable ordinary directory directly from the repacking run, including its allocation receipt. -/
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

open NavigationTraversal (Canonical)
open NavigationRepack (Resident)

theorem repack {time peak} {ys : List (Item ℕ)} {firstKey : Item ℕ}
    (resident : Resident s₀.heap p d hd image n prev old)
    (first : s₀.reg 17=NavigationChildren.start a.children)
    (present : ys≠[]) (dest : s₀.reg 45=.ptr p) (count : s₀.reg 40=.scalar (arity:ℝ))
    (tip : Ref id (core (clearedRows s₀.heap prev) p d hd old) (.tip firstKey) i)
    (stream : Forest id (core (clearedRows s₀.heap prev) p d hd old)
      (NavigationChildren.start a.children) (ys.map Page.tip))
    (bounds : ∀e∈ys,Bounds id slots fb tag (core (clearedRows s₀.heap prev) p d hd old) e)
    (call : NavigationRepack.program.Runs s₀ s₁ time peak)
    (later : Preserves s₁.heap h)
    (where_ : a.descriptor=d)
    (receipt : Owned h d a.ordinary)
    (chain : Sequence (Arena.project h) a.children)
    (pins : Pointers (Arena.project h) a.children ys) :
    Independent (Arena.project h) p a (Sentinels.Symbolic.RecordKeys.Store.pack firstKey ys arity).ret := by
  let h₀ := Arena.clearedRows s₀.heap prev
  let store := (Sentinels.Symbolic.RecordKeys.Store.pack firstKey ys arity).ret
  obtain ⟨page,pageRead,descPort⟩ := resident.tip.field
  obtain ⟨descriptor,term,dRead,branch,empty,termRead⟩ := resident.tip.descriptor
  obtain ⟨_,hRead,_⟩ := resident.base.header
  have dLive : d∈h₀.keys := Finmap.mem_of_lookup_eq_some dRead
  have rLive : p∈h₀.keys := Finmap.mem_of_lookup_eq_some pageRead
  have aLive : hd∈h₀.keys := Finmap.mem_of_lookup_eq_some hRead
  have navLive {j} (hit : j∈old) : j∈h₀.keys := resident.nav.managed.live (List.mem_toFinset.mpr hit)
  have live : (p::d::hd::old).toFinset⊆h₀.keys := by
    intro j hit;simp only [List.mem_toFinset,List.mem_cons] at hit
    rcases hit with rfl|rfl|rfl|mem
    · exact rLive
    · exact dLive
    · exact aLive
    · exact navLive mem
  obtain ⟨t,os,z,pack,ptr,dest',count',numeric,owned,keys,_,_,frame,desc,restore⟩ :=
    NavigationPageArena.renew_runs id s₀ firstKey ys arity p d hd old prev resident.receipt (alive dLive).2
      ⟨page,localKept _ _ _ _ pageRead,descPort⟩ dest live tip stream first (fun bad => (present bad).elim)
  have whole : Kept (Arena.project h₀) (Arena.project t.heap) := by
    intro j row rd;unfold h₀ at rd;rw [←restore] at rd;exact localKept _ _ _ _ rd
  have grow : Kept (core h₀ p d hd old) (core t.heap p d hd old) := by
    rw [NavigationPageArena.flat,NavigationPageArena.flat];exact NavigationSpliceRepack.hide whole _
  have stay (j) (ne : j≠d) (mem : j∈h₀.keys) : t.heap.lookup j=h₀.lookup j := by
    obtain ⟨row,hit⟩ := Finmap.mem_iff.mp mem
    exact (frame j row ne hit).trans hit.symm
  have sec := NavigationRetirement.base_move resident.base (stay _ resident.tip.distinct.symm rLive)
    (stay _ resident.tip.external.1.symm aLive)
    (fun j mem => stay j (fun eq => resident.tip.external.2.2 (eq ▸ mem)) (resident.base.state.live mem))
  have navigation := resident.nav.move (stay _ resident.tip.external.1.symm aLive)
    (fun j mem => stay _ (fun eq => resident.tip.external.2.1 (eq ▸ mem)) (navLive mem))
  obtain ⟨_,rd,fields,_⟩ := desc descriptor dRead
  have ttip : ParentTip t.heap p d hd old image :=
    ⟨⟨_,(stay _ resident.tip.distinct.symm rLive).trans pageRead,descPort⟩,
      ⟨_,term,rd,(congrFun fields 2).trans branch,(congrFun fields 3).trans empty,grow _ _ termRead⟩,
      resident.tip.distinct,resident.tip.external⟩
  have entries (e) (mem : e∈PageCollectMachine.items store.dir) :
      Bounds id slots fb tag (core t.heap p d hd old) e := by
    apply Bounds.mono _ grow
    apply bounds
    unfold store at mem
    rwa [NavigationCanonical.pack_items,ite_eq_right present] at mem
  have canonical : Canonical store.dir := NavigationCanonical.pack ..
  obtain ⟨u,nav,_,_,_,_,commit,_,_,_,_,_,_,_,_,_,_,_,outTip,_,_,_,_,other,kernel,_,highD⟩ :=
    NavigationCommit.commit_runs id slots id id t p store old sec navigation
      resident.external dest' ptr (count'.trans count) ttip numeric canonical entries
  obtain rfl := PairPage.identical call (Routine.seq_runs 0 pack commit)
  have unique (j) (mem : j∈os) : j∉h₀.keys := (Finset.mem_sdiff.mp (keys ▸ List.mem_toFinset.mpr mem)).2
  have here (j) (mem : j∈os) : s₁.heap.lookup j=t.heap.lookup j :=
    other j (fun e => unique j mem (e ▸ aLive)) (fun e => unique j mem (e ▸ rLive))
      (fun e => unique j mem (e ▸ dLive)) (fun h => unique j mem (navLive h))
      (owned.managed.live (List.mem_toFinset.mpr mem))
  obtain ⟨inDesc,ir,front_⟩ := owned.head
  obtain ⟨outDesc,_,od,_,_,_⟩ := outTip.descriptor
  have links : (fun j : Fin 4 => outDesc (Fin.natAdd 2 j))=(fun j : Fin 4 => inDesc (Fin.natAdd 2 j)) := by
    simpa [NavigationCommit.tail,od,ir] using highD
  have installed : Owned s₁.heap d os :=
    ⟨NavigationRetirement.Managed.move owned.managed here,_,od,(congrFun links 3).trans front_⟩
  have eq : os=a.ordinary := owned_identical installed receipt later
  have link : Kept (core t.heap p d hd old) (Arena.project s₁.heap) := by
    simp only [id_eq] at kernel
    rw [←kernel,NavigationPageArena.flat]
    exact localKept _ _
  have support : Kept (core h₀ p d hd old) (Arena.project s₁.heap) :=
    fun _ _ rd => link _ _ (grow _ _ rd)
  obtain ⟨l,r,root,en,_,_,_⟩ := numeric.read
  have actual := at_commit sec navigation resident.external dest' ptr (count'.trans count) ttip numeric
    canonical entries en commit
  rw [←where_] at actual
  have ext := NavigationSpliceRepack.projected later
  obtain ⟨mark,desc⟩ := actual.desc
  refine materialized (h₂:=Arena.project t.heap) present (fun _ _ rd => ext _ _ (support _ _ rd)) ?_ ?_
    chain pins stream (ext _ _ (link _ _ en)) ⟨actual.entry.mono ext,mark,ext _ _ desc⟩
  · intro f j
    rw [←eq]
    exact replay resident.receipt (alive dLive).2 ⟨page,localKept _ _ _ _ pageRead,descPort⟩
      dest live first (fun hit => (present hit).elim) pack keys ptr
  · intro j hj r rd
    apply ext
    rw [Arena.project_lookup,here _ (eq.symm ▸ hj),←Arena.project_lookup]
    exact rd

end Numeric

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
