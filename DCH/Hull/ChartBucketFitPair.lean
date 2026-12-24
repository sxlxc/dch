module

public import DCH.Hull.ChartBucketFitFirstBoundary
import Mathlib.Tactic

/-! Seed a writable pair on the existing machine. The two child seats,
logical labels, directory ownership and caller payload all refer to
the actual allocation result. -/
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
variable {s t : PairPage.Mem} {i next d n : ℕ} {y : Child} {q' : Rows 6} {p : Cell} {e : Entry}
variable {w : Word}
open Merger.Physical.BridgeCode (Script Atom ops)
variable {N M : ℕ}
variable {xx yy : Child} {lo_ hi_ p : ℕ} {rep : Sentinels.Symbolic.Report} {ids : List ℕ} {ticket : Point→ℕ}

theorem pair_masked {A : Finset ℕ} (old : Archive c s.heap m epoch q fb) (bare : Bare c s.heap m)
    (left : Seat c (mask s.heap A) fb xx lo_) (right : Seat c (mask s.heap A) fb yy hi_) (ne : xx.1≠yy.1)
    (lo : s.reg 0=.ptr (c.page xx.1)) (hi : s.reg 1=.ptr (c.page yy.1))
    (unused : ¬c.active p) (term : Coverage c (mask s.heap A) epoch fb p)
    (tree : Sentinels.Symbolic.State) (shape : tree.root=.live 1 (Sentinels.Symbolic.pair p xx yy))
    (head : tree.extents p=Sentinels.Symbolic.self 1 (Sentinels.Symbolic.pair p xx yy))
    (same : ∀i,c.active i → tree.extents i=epoch.tree.extents i)
    (keys_ : Catalog c source epoch fb) (saved : Preserves source q)
    (live : A⊆q.keys) (clear : ∀i∈source.keys,i∉A) :
    ∃t post b a,PairPage.install.Runs s t 41119 (s.size+64) ∧ t.reg 0=post.root ∧
      Ready post b (mask t.heap A) {epoch with tree:=tree} fb source (Sentinels.Symbolic.pair p xx yy) a (t.reg 1) ∧
      Continuation c post source source fb ∧
      (∀j,post.active j ↔ j=p ∨ c.active j) ∧ post.potential b epoch=c.potential m epoch ∧
      Preserves s.heap t.heap := by
  obtain ⟨g,r,build,ptr,parent⟩ := PairPage.root_runs s (left.mono (mask_keep _ _))
    (right.mono (mask_keep _ _)) ne lo hi
  obtain ⟨d,a,cs,ord,nav,made⟩ := parent.know (Locate.addr c 0) rfl rfl
  have slot := made.vacant old.index
  have prior := LeafPage.lift_archive old made.keep
  obtain ⟨_,_,_,_,source_,_⟩ := made.created.directory
  obtain ⟨row,read,entry⟩ := source_.entry
  obtain ⟨v,rd,rfl⟩ := LeafPage.Numeric.physical read
  obtain ⟨w,D,record,add,page⟩ := PairPage.enroll_runs g prior slot unused ptr rd
  let post := Enrol.expand c D p r (.ptr r)
  let fleet := Enrol.extend m r a
  have blank : Bare post w.heap fleet := (bare.mono old.index.joint made.keep).added prior.index.joint
    add slot _ (fun z eq => Word.noConfusion (entry.symm.trans eq))
  have lx : xx.1≠p := fun eq => unused (eq ▸ left.live)
  have ly : yy.1≠p := fun eq => unused (eq ▸ right.live)
  obtain ⟨side,low,high,data⟩ := parent.linked slot lx ly rd add
  obtain ⟨ready,cont⟩ := first_ready old made add rd (left.mono (mask_keep _ _))
    (right.mono (mask_keep _ _)) ne unused (term.mono (mask_keep _ _)) tree shape head same keys_ saved blank data
  have address : post.page p=r := Function.update_self ..
  have lx' : Locate.addr post 0 (PairPage.name c xx)=c.page xx.1 := Function.update_of_ne lx ..
  have ly' : Locate.addr post 0 (PairPage.name c yy)=c.page yy.1 := Function.update_of_ne ly ..
  obtain ⟨seen,tip⟩ := Shield.pair build ptr made
    (left.tip (Locate.addr post 0) (PairPage.slots xx lo_ hi_) lx' (by simp [PairPage.slots,PairPage.name,treeNamed]))
    (right.tip (Locate.addr post 0) (PairPage.slots xx lo_ hi_) ly' (by simp [PairPage.slots,PairPage.name,treeNamed,ne.symm]))
    (lo.trans (congrArg Word.ptr lx'.symm)) (hi.trans (congrArg Word.ptr ly'.symm)) (live.trans (Payload.kept old.reads))
  have empty := no_images blank
  have bound := Shield.initial_boundary old made add left right unused ne term tree same live clear tip empty ready
  have view : Shield.Visible (Locate.addr post 0) (PairPage.slots xx lo_ hi_) fb post.tag w.heap
      (post.page p) (fleet (post.page p)).header (store post (Sentinels.Symbolic.pair p xx yy)) (A∪images post fleet) := by
    rw [address,empty,Finset.union_empty]
    have hdr : (fleet r).header=a := by unfold fleet Enrol.extend;rw [Function.update_self];rfl
    rw [hdr]
    exact seen.move (PairPage.added_project add rd)
  obtain ⟨l,h,root⟩ := bound.resident view (fun _ => rfl)
  have local_ := bound.ready root head
  obtain ⟨t,last,heap,rt,result⟩ := PairPage.return_runs w ready.archive data
    (page.trans (congrArg Word.ptr address.symm)) ready.active
  have all_ := Routine.seq_runs 0 build (Routine.seq_runs 0 record last)
  have sg := build.output_size
  have sw := record.output_size
  refine ⟨t,post,fleet,layout xx lo_ hi_ d a ord nav cs,all_.mono (by decide) (by omega),rt.trans page,
    by rw [heap,result];exact local_,cont,add.head_iff,add.potential prior.index slot unused _,?_⟩
  rw [heap]
  intro j z hit
  have seen := made.keep j z hit
  exact (add.same _ (Finmap.mem_of_lookup_eq_some seen)
    (made.apart j (Finmap.mem_of_lookup_eq_some hit)).2.2.2.1).trans seen

theorem pair_runs (old : Archive c s.heap m epoch q fb) (bare : Bare c s.heap m)
    (left : Seat c s.heap fb xx lo_) (right : Seat c s.heap fb yy hi_) (ne : xx.1≠yy.1)
    (lo : s.reg 0=.ptr (c.page xx.1)) (hi : s.reg 1=.ptr (c.page yy.1))
    (unused : ¬c.active p) (term : Coverage c s.heap epoch fb p)
    (tree : Sentinels.Symbolic.State) (shape : tree.root=.live 1 (Sentinels.Symbolic.pair p xx yy))
    (head : tree.extents p=Sentinels.Symbolic.self 1 (Sentinels.Symbolic.pair p xx yy))
    (same : ∀i,c.active i → tree.extents i=epoch.tree.extents i)
    (keys_ : Catalog c source epoch fb) (saved : Preserves source q) :
    ∃t post b a,PairPage.install.Runs s t 41119 (s.size+64) ∧ t.reg 0=post.root ∧
      Ready post b t.heap {epoch with tree:=tree} fb source (Sentinels.Symbolic.pair p xx yy) a (t.reg 1) ∧
      Continuation c post source source fb ∧
      (∀j,post.active j ↔ j=p ∨ c.active j) ∧ post.potential b epoch=c.potential m epoch ∧
      Preserves s.heap t.heap := by
  obtain ⟨t,post,b,a,run,ptr,full,other⟩ := pair_masked (A:=∅) old bare
    (by rw [mask_empty];exact left) (by rw [mask_empty];exact right) ne lo hi unused
    (by rw [mask_empty];exact term) tree shape head same keys_ saved (Finset.empty_subset _) (by simp)
  rw [mask_empty] at full
  exact ⟨t,post,b,a,run,ptr,full,other⟩

theorem limits (epoch : Epoch) (rep : Sentinels.Symbolic.Report) :
    let left := First.low epoch rep
    let right := First.high epoch rep
    let tree := (First.staged epoch rep).tree
    tree.extents left.1=Sentinels.Symbolic.self 0 left ∧ tree.extents right.1=Sentinels.Symbolic.self 0 right := by
  simp only [First.staged,First.start,First.low,First.high,First.reserve,LeafPage.leaf,LeafPage.tree]
  rw [Function.update_of_ne (show epoch.tree.fresh≠epoch.tree.fresh+1+1 by omega),Function.update_self,
    Function.update_self]
  exact ⟨rfl,rfl⟩

theorem blank_owner (old : Archive c h m epoch q fb) (blank : c.pages=∅) (i : ℕ) :
    epoch.db.links.canonical.owner i=none := by
  cases eq : epoch.db.links.canonical.owner i with
  | none => rfl
  | some j =>
    have active : c.active j := old.index.joint.registry.room .canonical i j eq
    have live := old.index.joint.allocated _ active
    simp [blank] at live

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
