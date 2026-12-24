module

public import DCH.Hull.ChartBucketFitGuard
import Mathlib.Tactic

/-! A variable number of children share the historical parent and its
two navigation structures. Each selected child has a live address and
stored key in the heap used for the next call. -/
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

def layers (f : Named→ℕ) (low : ℕ) : Handles
  | 0,y => f y
  | _+1,_ => low

structure ResidentRoot (c : Config) (m : Fleet) (h : Rows 6) (fb : Row) (z : Parent)
    (f : Named→ℕ) (side low high : ℕ) : Prop where
  link : ∃row p,h.lookup (c.page z.1)=some row ∧ row 0=.ptr p ∧ row 4=.ptr (c.registry.nodes.address (.head z.1)) ∧
    BTree.Addressed.DirectoryMachine.Stored (fun v => Locate.addr c 0 v.data)
      (Arena.project h) (directory (store c z).dir) p
  nav : NavigationSidecar.At (Locate.addr c 0) f fb c.tag (Arena.project h) (store c z) side low high
  base : Held (Arena.project h) (m (c.page z.1)).header 3 (.ptr side)
  children : ∀e∈PageCollectMachine.items (store c z).dir,∃y,e=PairPage.item c y ∧ Seat c h fb y (f e.data)

variable {f : Named→ℕ}

theorem path {α : Type} (x : WithTop ℝ) (p : Page α) :
    (selected x p).ret.data ∈ (PageCollectMachine.items p).map Item.data := by
  induction p with
  | tip e => exact List.mem_singleton_self _
  | fork lo hi a b l r il ir =>
    simp only [selected,directory,BTree.Addressed.DirectoryMachine.selectChild,BTree.Addressed.branch] at *
    split <;> simp_all [PageCollectMachine.items]

theorem items_named (c : Config) (p : Sentinels.Symbolic.Page Child) :
    PageCollectMachine.items (Page.named c.tag (treeNamed c.tag 0) p) =
      p.items.map (Item.named c.tag (treeNamed c.tag 0)) := by
  induction p <;> simp_all [PageCollectMachine.items,Page.named,Sentinels.Symbolic.Page.items]

theorem ResidentRoot.nodes (data : ResidentRoot c m h fb z f side left_ right_) {i : ℕ}
    (hi : i∈(Sentinels.Symbolic.Root.live 1 z).nodes) : i=z.1 ∨ ∃y l, i=y.1 ∧ Seat c h fb y l := by
  change i∈z.1::z.2.dir.items.flatMap (fun e => [e.data.1]) at hi
  rcases List.mem_cons.mp hi with rfl|ht
  · exact Or.inl rfl
  obtain ⟨e,he,hi⟩ := List.mem_flatMap.mp ht
  have mem : Item.named c.tag (treeNamed c.tag 0) e ∈ PageCollectMachine.items (store c z).dir := by
    change _∈PageCollectMachine.items (Page.named c.tag (treeNamed c.tag 0) z.2.dir)
    rw [items_named];exact List.mem_map_of_mem he
  obtain ⟨y,eq,seat⟩ := data.children _ mem
  exact Or.inr ⟨_,_,(List.mem_singleton.mp hi).trans (congrArg (fun u => u.data.1) eq),seat⟩

theorem ResidentRoot.routing (data : ResidentRoot c m h fb z f side left_ right_)
    (safe : Closed c m h)
    (active : c.active z.1) (root_ : c.root=.ptr (c.page z.1)) (eq : epoch.tree.root=.live 1 z) :
    Routing c h m epoch := by
  obtain ⟨v,rt,rd,ptr,_,dir⟩ := data.link
  let q := mask h (hidden c m)
  refine ⟨⟨Arena.project q,?_,NavigationSpliceRepack.projected (mask_keep h (hidden c m)),?_⟩,?_⟩
  · rw [eq,Root.named]
    refine ⟨root_,_,rt,LeafPage.data (kept_page (safe.allocated _ active) rd),ptr,?_,?_⟩
    · unfold q;rw [mask_project];exact (safe.guarded).query dir
    · intro w
      let e := (selected (↑w) (store c z).dir).ret
      change VerticalPathMachine.Rep c.page (Arena.project q) 0 e.data
      obtain ⟨i,hi,hie⟩ := List.mem_map.mp (path (↑w) (store c z).dir)
      obtain ⟨y,hy,seat⟩ := data.children i hi
      obtain ⟨row,look,leaf,_⟩ := seat.page
      rw [←hie,hy]
      exact ⟨_,LeafPage.data (kept_page (safe.allocated _ seat.live) look),leaf⟩
  · rw [Arena.project_keys,show q.keys=h.keys\hidden c m from mask_keys ..]
    intro i hi
    have := (Finset.mem_sdiff.mp hi).2
    simp only [PairPage.hidden,Finset.mem_sdiff] at this
    tauto
  · rw [eq]
    intro i hi
    rcases data.nodes hi with rfl|⟨y,_,rfl,seat⟩
    · exact active
    · exact seat.live

theorem ResidentRoot.stable (data : ResidentRoot c m h fb z f side left_ right_)
    (safe : Closed c m h)
    (active : c.active z.1) (eq : epoch.tree.root=.live 1 z) :
    Stream.Stable c h m epoch fb (.ptr side) := by
  let q := mask h (hidden c m)
  let addr := Locate.addr c
  let sl := layers f left_
  have p := safe.guarded
  refine ⟨q,⟨?_,?_⟩,mask_keep h (hidden c m),?_⟩
  · rw [eq,Root.named]
    have at_ : NavigationSidecar.At (addr 0) (sl 0) fb c.tag (Arena.project q)
        (store c z) side left_ right_ := by
      unfold q;rw [mask_project];exact p.sidecar data.nav
    refine ⟨sl,NavigationSidecar.At.hierarchy (addr:=addr) (slots:=sl) (t:=tree c 1 z)
      at_ rfl (next:=fun _ => .nil) ?_⟩
    intro e he
    obtain ⟨y,hy,seat⟩ := data.children _ he
    subst e
    have bound := seat.tip (addr 0) (sl 0) rfl rfl
    obtain ⟨_,_,_,_,_,_,_,key,_,valid,_⟩ := bound.get
    change PageKeyMachine.CutAt (Arena.project h) fb (sl 0 (PairPage.name c y)) (.key (PairPage.name c y).2) at key
    unfold q
    rw [mask_project]
    exact .leaf (p.shield.hold key seat.use.closed) (p.shield.cut key) valid
  · rw [eq]
    intro i hi
    rcases data.nodes hi with rfl|⟨y,_,rfl,seat⟩
    · obtain ⟨_,_,rd,_,back,_⟩ := data.link
      exact ⟨_,kept_page (safe.allocated _ active) rd,back⟩
    · obtain ⟨_,rd,_,back⟩ := seat.page
      exact ⟨_,kept_page (safe.allocated _ seat.live) rd,back⟩
  · unfold q;rw [mask_keys]
    intro i hi
    have := (Finset.mem_sdiff.mp hi).2
    simp only [PairPage.hidden,Finset.mem_sdiff] at this
    tauto

theorem ResidentRoot.site (data : ResidentRoot c m h fb z f side left_ right_)
    (safe : Closed c m h) :
    Enrol.Extent c.tag h (mask h (c.area m)) fb (m (c.page z.1)).header
      (Sentinels.Symbolic.self 1 z) := by
  obtain ⟨base,rd,ptr⟩ := data.base
  obtain ⟨v,read,rfl⟩ := LeafPage.Numeric.physical rd
  obtain ⟨idx,p,key,lk,_,lower,upper,_,lv,uv⟩ := data.nav.get
  have op := safe.shield
  have side_ : (Arena.project (F:=4) (mask h (c.area m))).lookup side=some
      (BTree.Addressed.DirectoryMachine.row (.ptr idx) (.scalar ((store c z).arity:ℝ)) (.ptr left_) (.ptr right_)) := by
    rw [mask_project];exact op.second lk rfl
  obtain ⟨w,look,eq⟩ := LeafPage.Numeric.physical side_
  unfold Enrol.Extent
  rw [←self_named]
  refine ⟨v,side,w,left_,right_,read,ptr,look,congrFun eq 2,congrFun eq 3,⟨?_,lv⟩,⟨?_,uv⟩⟩
  · rw [mask_project];exact op.cut lower
  · rw [mask_project];exact op.cut upper

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
