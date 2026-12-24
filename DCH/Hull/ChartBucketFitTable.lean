module

public import DCH.Hull.ChartBucketFitRoute
public import DCH.Hull.ChartBucketSeekOrigin
import Mathlib.Tactic

/-! Regenerate the editable table from the spine and both arena
receipts. The registry backlink for the parent comes from its exact
physical write footprint, independently of its secondary image. -/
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

theorem aligned {e} (row : List.Forall₂ (Located c h fb keys) cs es) (mem : e∈es) :
    ∃p∈cs,Located c h fb keys p e := by
  induction row with
  | nil => contradiction
  | cons r _ ih =>
    rcases List.mem_cons.mp mem with rfl|in_
    · exact ⟨_,List.mem_cons_self,r⟩
    obtain ⟨p,hp,good⟩ := ih in_
    exact ⟨p,List.mem_cons_of_mem _ hp,good⟩

theorem move (row : List.Forall₂ (Located c h fb keys) cs es) (keep : Preserves h k) :
    List.Forall₂ (Located c k fb keys) cs es := by
  induction row with
  | nil => exact .nil
  | cons r _ ih =>
    obtain ⟨y,rfl,seat,desc⟩ := r
    exact .cons ⟨y,rfl,seat.mono keep,desc.mono (NavigationSpliceRepack.projected keep)⟩ ih

theorem real {p} (res : Contains h a p slot) (spine : Spine h a.children)
    (head : ∃row,h.lookup a.descriptor=some row ∧ row 4=NavigationChildren.start a.children) :
    ∀i∈a.mask p,i∈h.keys := by
  obtain ⟨_,read,_⟩ := head
  obtain ⟨_,ptr,_⟩ := res.base.ports
  obtain ⟨_,hd,_⟩ := res.base.header
  intro i hit
  simp only [Layout.mask,List.mem_cons,List.mem_append] at hit
  rcases hit with eq|eq|eq|(member|member)|member
  · subst i;exact (alive (alive (Finmap.mem_of_lookup_eq_some ptr)).1).1
  · subst i;exact Finmap.mem_of_lookup_eq_some read
  · subst i;exact (alive (alive (Finmap.mem_of_lookup_eq_some hd)).1).1
  · exact (alive (alive (res.nav.managed.live (List.mem_toFinset.mpr member))).1).1
  · exact (alive (res.receipt.managed.live (List.mem_toFinset.mpr member))).1
  · obtain ⟨_,mem,rfl⟩ := List.mem_map.mp member
    exact spine.chain.live mem

theorem packed {es : List Entry} (tag : post.tag=c.tag)
    (shape : namedSide c l=(Sentinels.Symbolic.RecordKeys.Store.pack (lo c epoch x z o) es (z.2.arity+1)).ret)
    (len : es.length=z.2.arity+1) :
    PageCollectMachine.items (store post (z.1,l)).dir=es := by
  have pos : es≠[] := fun eq => by rw [eq,List.length_nil] at len;omega
  change PageCollectMachine.items (namedSide post l).dir=_
  have same : namedSide post l=namedSide c l := by simp only [namedSide,tag]
  rw [same,shape,NavigationCanonical.pack_items,ite_eq_right pos]

theorem seats (row : List.Forall₂ (Located c (a.kept (c.page z.1) h) fb a.slot) a.children
    (PageCollectMachine.items (store c z).dir)) (slots_ : ∀y,f y=a.slot y.1) :
    ∀e∈PageCollectMachine.items (store c z).dir,∃y,e=PairPage.item c y ∧ Seat c h fb y (f e.data) := by
  intro e he
  obtain ⟨_,_,y,rfl,seat,_⟩ := aligned row he
  rw [slots_]
  exact ⟨y,rfl,seat.mono (a.subset _ _)⟩

variable (made : Built c post epoch fb z a r l u v slot j ord nav side left_ right_ root)
include made

theorem Built.page : ∃row,v.heap.lookup (c.page z.1)=some row ∧ row 0=.ptr root := by
  obtain ⟨_,rd,ptr⟩ := made.source.entry
  obtain ⟨q,read,rfl⟩ := LeafPage.Numeric.physical rd
  exact ⟨q,read,ptr⟩

theorem Built.table (tag : post.tag=c.tag) (page : post.page z.1=c.page z.1)
    (arity_ : l.arity=z.2.arity+1)
    (rows : List.Forall₂ (Located post (a.kept (c.page z.1) u.heap) fb
      (Function.update a.slot (epoch.tree.fresh+1) r.loc)) (joined r j)
      (PageCollectMachine.items (store post (z.1,l)).dir))
    (len : (joined r j).length=z.2.arity+1)
    (nd : ((joined r j).map Cell.descriptor).Nodup)
    (payload : Preserves source (a.kept (c.page z.1) u.heap)) :
    Table post v.heap source fb (z.1,l) (updated a r epoch j ord nav) := by
  have same : store post (z.1,l)=namedSide c l := by
    change namedSide post l=_
    simp only [namedSide,tag]
  have res := made.resident
  rw [←page] at res
  refine ⟨⟨_,_,res⟩,made.spine,made.head,nd,len.trans arity_.symm,made.ordinary,?_,
    real res made.spine made.head,?_,?_,?_⟩
  · rw [same];exact made.history
  · simp only [page]
    exact fun _ _ rd => made.keep _ _ (payload _ _ rd)
  · rw [same];exact made.source.canonical
  · simp only [page]
    exact move rows made.keep

theorem Built.route (tag : post.tag=c.tag) (page : post.page z.1=c.page z.1)
    (header : (b (c.page z.1)).header=a.header)
    (back : ∃row,u.heap.lookup (c.page z.1)=some row ∧ row 4=.ptr (post.registry.nodes.address (.head z.1)))
    (tab : Table post v.heap source fb (z.1,l) (updated a r epoch j ord nav)) :
    ResidentRoot post b v.heap fb (z.1,l) (flags a r epoch) side left_ right_ := by
  have same : store post (z.1,l)=namedSide c l := by
    change namedSide post l=_
    simp only [namedSide,tag]
  obtain ⟨w,old,hi⟩ := back
  obtain ⟨q,now,ptr⟩ := made.page
  have high := made.higher
  simp only [NavigationCommit.higher,old,now,Option.map_some,Option.some.injEq] at high
  have link : q 4=w 4 := congrFun high 0
  refine ⟨?_,?_,?_,seats tab.alignment ?_⟩
  · rw [same];dsimp only;rw [page]
    exact ⟨q,root,now,ptr,link.trans hi,made.source.ordinary.mono
      (fun _ _ rd => localKept _ (a.header::nav) _ _ rd)⟩
  · rw [same];exact made.sidecar
  · simp only [page,header];exact made.link
  · intro y
    simp [flags,slots,updated,Function.update_apply]

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
