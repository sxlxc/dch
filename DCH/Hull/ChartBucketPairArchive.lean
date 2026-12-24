module

public import DCH.Hull.ChartBucketPairRoute
import Mathlib.Tactic

/-! Enrolling the new parent changes its fifth field only. Its actual
header points at the sidecar produced by the native build. Both new
limits and the whole previous catalog are readable outside the mutable
area of the extended fleet. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.PairPage
open PointerMachine HeapFrame IntervalTree Parametric
open Sentinels.Symbolic.RecordKeys hiding expand
open BucketMemory.Native (Joint)
open BucketMemory.Native.Historical (Preserves)
open Enrol (Added Vacant expand extend)
open scoped Classical

variable {c : Config} {m : Fleet} {h k q g : Rows 6} {fb : Row} {x y : Child} {l b u r a side lo hi : ℕ}
variable {epoch : Epoch} {db : DB} {v : Fin 6→Word} {d : Enrol.Book}

theorem Parent.linked (parent : Parent c fb x y l b h g r) (vacant : Vacant c m g r a)
    (left : x.1≠u) (right : y.1≠u) (rd : g.lookup r=some v)
    (add : Added c u r g k db d v) :
    let post := expand c d u r (.ptr r)
    ∃s lo hi,RootData post (extend m r a) k fb x y l b u s lo hi := by
  let post := expand c d u r (.ptr r)
  have first : Locate.addr post 0 (name c x)=c.page x.1 := Function.update_of_ne left ..
  have second : Locate.addr post 0 (name c y)=c.page y.1 := Function.update_of_ne right ..
  obtain ⟨desc,head,cs,ord,nav,made⟩ := parent.know (Locate.addr post 0) first second
  obtain ⟨s,lo,hi,root,source,sidecar,_,base⟩ := made.created.directory
  have keep := added_project add rd
  have ptr : post.page u=r := Function.update_self ..
  have hdr : head=a := by
    obtain ⟨row,hit,site,_⟩ := made.created.resident.base.ports
    have lk := NavigationSpliceRepack.localKept g ord _ _ hit
    obtain ⟨same,lookup,top,_⟩ := vacant.page.ports
    obtain rfl := Option.some.inj (lk.symm.trans lookup)
    exact Word.ptr.inj (site.symm.trans top)
  obtain ⟨row,lookup,entry⟩ := source.entry
  obtain rfl := Option.some.inj (lookup.symm.trans (LeafPage.data rd))
  refine ⟨s,lo,hi,⟨?_,sidecar.mono keep,?_⟩⟩
  · change ∃row p,k.lookup (post.page u)=some row ∧ row 0=.ptr p ∧ row 4=.ptr (d.nodes.address (.head u)) ∧ _
    rw [ptr]
    exact ⟨_,root,add.back,entry,Function.update_self ..,
      source.ordinary.mono (fun j z read => keep _ _ (NavigationSpliceRepack.localKept _ (head::nav) j z read))⟩
  · change HierarchySeekMachine.Held (Arena.project k) (extend m r a (post.page u)).header 3 (.ptr s)
    rw [ptr,extend,Function.update_self,←hdr]
    exact base.mono keep

theorem RootData.site (data : RootData c m h fb x y l b u side lo hi)
    (joint : Joint c.registry c.extra c.pages c.page c.point h db.links m) (bare : Bare c h m) :
    Enrol.Extent c.tag h (mask h (c.area m)) fb (m (c.page u)).header
      (Sentinels.Symbolic.self 1 (Sentinels.Symbolic.pair u x y)) := by
  obtain ⟨base,rd,ptr⟩ := data.base
  obtain ⟨v,read,rfl⟩ := LeafPage.Numeric.physical rd
  obtain ⟨idx,p,key,lk,_,lower,upper,_,lv,uv⟩ := data.nav.get
  have op := opaque_ joint bare
  have side_ : (Arena.project (F:=4) (mask h (c.area m))).lookup side=some
      (BTree.Addressed.DirectoryMachine.row (.ptr idx) (.scalar ((layout c x y).arity:ℝ)) (.ptr lo) (.ptr hi)) := by
    rw [mask_project];exact op.second lk rfl
  obtain ⟨w,look,eq⟩ := LeafPage.Numeric.physical side_
  refine ⟨v,side,w,lo,hi,read,ptr,look,congrFun eq 2,congrFun eq 3,⟨?_,lv⟩,⟨?_,uv⟩⟩
  · rw [mask_project];exact op.cut lower
  · rw [mask_project];exact op.cut upper

theorem kept (old : Archive c h m epoch q fb) (add : Added c u r h k epoch.db d v)
    (vacant : Vacant c m h r a) (off : r∉q.keys) (free : a∉q.keys) :
    Preserves q (mask k ((expand c d u r (.ptr r)).area (extend m r a))) := by
  intro i row rd
  have hi := Finmap.mem_of_lookup_eq_some rd
  have live := Payload.kept old.reads hi
  have ne : i≠r := fun eq => off (eq ▸ hi)
  have ok := add.free vacant (.ptr r) live ne (fun eq => free (eq ▸ hi)) (Finset.disjoint_left.mp old.apart hi)
  rw [mask_lookup,ite_eq_right ok,add.same _ live ne,old.reads _ _ rd]

theorem RootData.archive (old : Archive c h m epoch q fb) (add : Added c u r h k epoch.db d v)
    (vacant : Vacant c m h r a) (read : h.lookup r=some v) (unused : ¬c.active u)
    (off : r∉q.keys) (free : a∉q.keys)
    (tree : Sentinels.Symbolic.State) (root : tree.root=.live 1 (Sentinels.Symbolic.pair u x y))
    (head : tree.extents u=Sentinels.Symbolic.self 1 (Sentinels.Symbolic.pair u x y))
    (same : ∀j,c.active j → tree.extents j=epoch.tree.extents j)
    (left : Seat (expand c d u r (.ptr r)) k fb x l) (right : Seat (expand c d u r (.ptr r)) k fb y b)
    (distinct : x.1≠y.1) (bare : Bare (expand c d u r (.ptr r)) k (extend m r a))
    (data : RootData (expand c d u r (.ptr r)) (extend m r a) k fb x y l b u side lo hi) :
    let post := expand c d u r (.ptr r)
    let epoch' := {epoch with tree := tree}
    Archive post k (extend m r a) epoch' (mask k (post.area (extend m r a))) fb ∧
    Stream.Stable post k (extend m r a) epoch' fb (.ptr side) := by
  let post := expand c d u r (.ptr r)
  let fleet := extend m r a
  let q' := mask k (post.area fleet)
  let epoch' := {epoch with tree := tree}
  have joint := add.page old.index vacant read unused
  have live : post.active u := (add.head_iff _).mpr (Or.inl rfl)
  have ptr : post.page u=r := Function.update_self ..
  have keep := kept old add vacant off free
  have route : Routing post k fleet epoch' :=
    data.routing joint bare left right live (congrArg Word.ptr ptr.symm) root
  refine ⟨⟨⟨route,joint,add.aligned old.index vacant unused,old.index.valid,old.index.distinct,?_⟩,
    old.dense,old.fallback,mask_keep _ _,?_,?_,?_⟩,
    data.stable joint bare left right live distinct root⟩
  · intro j hj
    rcases (add.head_iff j).mp hj with eq|prior
    · subst j
      change (epoch.db.heaps u).epoch.history≤_
      rw [(Enrol.dormant old.index unused).2.1];exact Nat.zero_le _
    · exact old.index.bound _ prior
  · rw [mask_keys];exact Finset.sdiff_disjoint
  · intro j hj
    obtain ⟨p,b,left,right,lo,hi⟩ := (old.endpoints j hj).keys
    refine ⟨p,b,?_,?_,lo.mono keep,hi.mono keep⟩
    · simpa [expand,Registry.Native.moreExtra] using left
    · simpa [expand,Registry.Native.moreExtra] using right
  · intro j hj
    change Enrol.Extent c.tag k q' fb (fleet (post.page j)).header (tree.extents j)
    rcases (add.head_iff j).mp hj with eq|prior
    · subst j;rw [head];exact data.site joint bare
    · change Enrol.Extent c.tag k q' fb (extend m r a (Function.update c.page u r j)).header (tree.extents j)
      rw [Function.update_of_ne (fun (eq : j=u) => unused (eq ▸ prior)),extend,
        Function.update_of_ne (vacant.fresh old.index _ prior),same _ prior]
      obtain ⟨p,e,z,X,Y,hd,edge,hit,low,high,lo,hi⟩ := old.limits _ prior
      have reg : (m (c.page j)).header∈c.area m := Finset.mem_union_left _
        (Finset.mem_biUnion.mpr ⟨_,old.index.joint.allocated _ prior,
          Finset.mem_insert_of_mem (Finset.mem_insert_self ..)⟩)
      exact ⟨_,_,_,_,_,(add.same _ (Finmap.mem_of_lookup_eq_some hd)
        (fun eq => vacant.free (eq ▸ reg))).trans hd,edge,keep _ _ hit,low,high,lo.mono keep,hi.mono keep⟩

end DCH.Primal.Physical.ChartIndex.Buckets.PairPage
