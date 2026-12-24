module

public import DCH.Hull.ChartBucketContinuation
import Mathlib.Tactic

/-! Install the new two-child root and return both physical entry
pointers. The state includes every incidence list, both routing views,
the original pending report stacks and the newly published extents. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.PairPage
open PointerMachine HeapFrame IntervalTree Parametric
open Sentinels.Symbolic.RecordKeys (Row)
open BucketMemory.Native.Historical (Preserves)
open Enrol (expand extend)
open Merger.Physical.BridgeCode (Script Atom ops assign)
open scoped Classical

variable {c : Config} {h q : Rows 6} {m : Fleet} {epoch : Epoch} {fb : Row} {x y : Child} {l b u : ℕ}

def select : Code := assign (.copy 45 0)
def returnSide : Code := ops [.read 0 1 1,.read 1 3 1]
def enroll : Program := .seq 0 (select.code 0) ((Registry.Native.register true).bank 33)
def install : Program := .seq 0 program (.seq 0 enroll (returnSide.code 0))

theorem enroll_runs (s : Mem) (old : Archive c s.heap m epoch q fb)
    {r a v} (slot : Enrol.Vacant c m s.heap r a) (unused : ¬c.active u)
    (ptr : s.reg 45=.ptr r) (read : s.heap.lookup r=some v) :
    ∃t d,enroll.Runs s t 53 (s.size+4) ∧ Enrol.Added c u r s.heap t.heap epoch.db d v ∧ t.reg 0=.ptr r := by
  let w := s.put 0 (.ptr r)
  have copy : select.exec s=some w := by simp [w,select,assign,Script.exec,Atom.exec,Assignment.eval,ptr]
  have free : r∉BucketMemory.Native.storage c.registry := fun hit => slot.free (Finset.mem_union_right _ hit)
  obtain ⟨t,d,go,add,root⟩ := Enrol.register_runs (c:=c) (db:=epoch.db)
    (w.base (R:=14) (K:=33)) old.index.joint.registry old.index.joint.closed unused free _ read rfl
  have run := (Registry.Native.register true).bank_runs (w.extra (R:=14) (K:=33)) go
  rw [Store.extend_base] at run
  have both := Routine.seq_runs 0 (select.sound 0 copy).1 run
  refine ⟨_,d,both.mono (by decide) (max_le (by omega) le_rfl),add,?_⟩
  change (t.extend (w.extra (R:=14) (K:=33))).reg (Fin.castAdd 33 0)=_
  simp only [Store.extend,Fin.addCases_left,root]

theorem return_runs (s : Mem) {side lo hi}
    (old : Archive c s.heap m epoch q fb) (data : RootData c m s.heap fb x y l b u side lo hi)
    (ptr : s.reg 0=.ptr (c.page u)) (live : c.active u) :
    ∃t,(returnSide.code 0).Runs s t 4 s.size ∧ t.heap=s.heap ∧ t.reg 0=s.reg 0 ∧ t.reg 1=.ptr side := by
  let a := (m (c.page u)).header
  obtain ⟨row,rd,base,_⟩ := (old.index.joint.fleet.slots _ (old.index.joint.allocated _ live)).ports
  obtain ⟨hdr,hit,edge⟩ := data.base
  obtain ⟨v,read,rfl⟩ := LeafPage.Numeric.physical hit
  have first : row 1=.ptr a := base
  have second : v 3=.ptr side := edge
  let t := (s.put 1 (.ptr a)).put 1 (.ptr side)
  have hd : s.heap.lookup a=some v := read
  have exec : returnSide.exec s=some t := by
    simp [returnSide,ops,Script.exec,Atom.exec,ptr,rd,first,hd,second,Store.put,t]
  exact ⟨t,(returnSide.sound 0 exec).1,rfl,rfl,rfl⟩

/-- All original allocation receipts for the first mutable parent. -/
def Origin (post : Config) (k source : Rows 6) (fb : Row) (z : Sentinels.Symbolic.Root) :=
  ∃c : Config,∃h g x y l b u r d a cs ord nav v D db,
    z=.live 1 (Sentinels.Symbolic.pair u x y) ∧ x.1≠y.1 ∧ ¬c.active u ∧
    Seat c h fb x l ∧ Seat c h fb y b ∧ Preserves source h ∧
    Built (Locate.addr c 0) (slots x l b) fb c.tag (item c x) (item c y) h g r d a cs ord nav ∧
    g.lookup r=some v ∧ Enrol.Added c u r g k db D v ∧ post=expand c D u r (.ptr r)

structure Installed (c : Config) (epoch : Epoch) (q : Rows 6) (fb : Row) (newTree : Sentinels.Symbolic.State)
    (u : ℕ) (s t : Mem) (m : Fleet) (post : Config) (b : Fleet) (q' : Rows 6) : Prop where
  root : t.reg 0=post.root
  current : Archive post t.heap b {epoch with tree := newTree} q' fb
  stable : Stream.Stable post t.heap b {epoch with tree := newTree} fb (t.reg 1)
  continuation : Continuation c post q q' fb
  previous : Preserves s.heap t.heap
  active : ∀j,post.active j ↔ j=u ∨ c.active j
  empty : Bare post t.heap b
  origin : Origin post t.heap q fb newTree.root
  space : post.space t.heap b≤c.space s.heap m+66
  paid : 41119+post.potential b {epoch with tree := newTree}≤c.potential m epoch+41119

theorem install_runs (s : Mem) (old : Archive c s.heap m epoch q fb) (bare : Bare c s.heap m)
    (left : Seat c s.heap fb x l) (right : Seat c s.heap fb y b)
    (distinct : x.1≠y.1) (lo : s.reg 0=.ptr (c.page x.1)) (hi : s.reg 1=.ptr (c.page y.1))
    (unused : ¬c.active u) (tree : Sentinels.Symbolic.State)
    (structure_ : tree.root=.live 1 (Sentinels.Symbolic.pair u x y))
    (head : tree.extents u=Sentinels.Symbolic.self 1 (Sentinels.Symbolic.pair u x y))
    (same : ∀j,c.active j → tree.extents j=epoch.tree.extents j) :
    ∃t post fleet q',install.Runs s t 41119 (s.size+64) ∧
      Installed c epoch q fb tree u s t m post fleet q' := by
  obtain ⟨g,r,build,ptr,parent⟩ := root_runs s left right distinct lo hi
  obtain ⟨d,a,cs,ord,nav,made⟩ := parent.know (Locate.addr c 0) rfl rfl
  have slot := made.vacant old.index
  have prior := LeafPage.lift_archive old made.keep
  obtain ⟨_,_,_,root,source,_⟩ := made.created.directory
  obtain ⟨row,read,entry⟩ := source.entry
  obtain ⟨v,rd,rfl⟩ := LeafPage.Numeric.physical read
  obtain ⟨w,D,record,add,page⟩ := enroll_runs g prior slot unused ptr rd
  let post := expand c D u r (.ptr r)
  let fleet := extend m r a
  let q' := mask w.heap (post.area fleet)
  have blank : Bare post w.heap fleet := (bare.mono old.index.joint made.keep).added prior.index.joint
    add slot _ (fun z eq => Word.noConfusion (entry.symm.trans eq))
  have lx : x.1≠u := fun eq => unused (eq ▸ left.live)
  have ly : y.1≠u := fun eq => unused (eq ▸ right.live)
  have lp := (left.mono made.keep).added add rd lx (slot.fresh prior.index _ left.live) (.ptr r)
  have rp := (right.mono made.keep).added add rd ly (slot.fresh prior.index _ right.live) (.ptr r)
  obtain ⟨side,low,high,data⟩ := parent.linked slot lx ly rd add
  have off : r∉q.keys := fun hit => (made.apart _ (Payload.kept old.reads hit)).2.2.2.1 rfl
  have free : a∉q.keys := fun hit => (made.apart _ (Payload.kept old.reads hit)).2.2.2.2.2 rfl
  obtain ⟨after_,stable⟩ := RootData.archive prior add slot rd unused off free tree structure_ head same
    lp rp distinct blank data
  have live : post.active u := (add.head_iff u).mpr (Or.inl rfl)
  have address : post.page u=r := Function.update_self ..
  obtain ⟨t,last,heap,rt,result⟩ := return_runs w after_ data
    (page.trans (congrArg Word.ptr address.symm)) live
  have all_ := Routine.seq_runs 0 build (Routine.seq_runs 0 record last)
  have sg := build.output_size
  have sw := record.output_size
  have oldSpace := space (n:=60) old.index made.keep sg
  refine ⟨t,post,fleet,q',all_.mono (by decide) (by omega),rt.trans page,?_,?_,
    add.continuation _ (kept prior add slot off free),?_,add.head_iff,?_,?_,?_,?_⟩
  · rw [heap];exact after_
  · rw [heap,result];exact stable
  · rw [heap]
    intro j z hit
    have seen := made.keep j z hit
    exact (add.same _ (Finmap.mem_of_lookup_eq_some seen)
      (made.apart j (Finmap.mem_of_lookup_eq_some hit)).2.2.2.1).trans seen
  · rw [heap];exact blank
  · rw [heap]
    exact ⟨c,s.heap,g.heap,x,y,l,b,u,r,d,a,cs,ord,nav,v,D,epoch.db,structure_,distinct,
      unused,left,right,old.reads,made,rd,add,rfl⟩
  · rw [heap];exact (add.space slot _).trans (Nat.add_le_add_right oldSpace _)
  · change 41119+post.potential fleet epoch≤_
    rw [show post.potential fleet epoch=c.potential m epoch from add.potential prior.index slot unused _]
    exact (Nat.add_comm _ _).le

end DCH.Primal.Physical.ChartIndex.Buckets.PairPage
