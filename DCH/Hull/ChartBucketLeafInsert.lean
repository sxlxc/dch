module

public import DCH.Hull.ChartBucketLeafPrepare
import Mathlib.Tactic

/-! First endpoint insertion on the six-field chart. The program takes
only an endpoint pointer. It does not need a ghost page address, a
preallocated registry, a resident header, or a prepared routing tree. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.LeafPage
open PointerMachine HeapFrame IntervalTree Parametric Filter Perturb
open Sentinels.Symbolic.RecordKeys (Key)
open Sentinels.Symbolic (Leaf)
open Registry.Native (Mem)
open BucketMemory.Native.Historical (Preserves SideAt)
open Enrol (Book Added expand extend)
open scoped Classical

variable {c : Config} {m : Fleet} {q h k : Rows 6} {epoch : Epoch} {u r a i l : ℕ}
variable {v : Row} {d : Book} {fb : Record} {x : Leaf}

def program : Program := .seq 13 prepare (Registry.Native.register true)

theorem legal {db : DB} (add : Added c u r h k db d v) (root : Word) {ids ticket rs}
    (old : Stream.Legal c epoch ids ticket rs) : Stream.Legal (expand c d u r root) epoch ids ticket rs := by
  filter_upwards [old] with η p
  obtain ⟨z,simple⟩ := p
  let w := z.old.state
  let post := expand c d u r root
  let cur : Packet.Catalog post epoch η :=
    ⟨⟨w.order,w.shadow,w.decoder,w.tag,w.state,w.point,w.activity,w.sound,w.domain,w.blocks,
      w.parts,w.few,w.ticket,w.published,w.pool,w.scope,w.injective,w.enrolled,w.good,w.rows⟩,
      fun j hj => z.old.registry j ((add.line_iff j).mp hj)⟩
  exact ⟨⟨cur,z.frame,z.gone,z.drop,z.published,z.apart,z.blocks,z.parts,z.few,z.ticketed,z.transform,
    z.now,z.ordered,z.labels,z.past,z.track,z.room⟩,simple⟩

structure Prepared (c : Config) (epoch : Epoch) (x : Leaf) (q : Rows 6) (fb : Record)
    (s t : Mem) (m : Fleet) (post : Config) (b : Fleet) (q' : Rows 6) (out : Epoch) : Prop where
  root : t.reg 0=post.root
  nonempty : ∃l,post.root=.ptr (post.page epoch.tree.fresh) ∧ Available c.tag fb t.heap x (post.page epoch.tree.fresh) l
  address : ∀j,c.active j → post.page j=c.page j
  heads : ∀j,c.active j → post.registry.nodes.address (.head j)=c.registry.nodes.address (.head j)
  inventory : ∀j∈post.pages,(j∈c.pages ∧ b j=m j) ∨
    ((b j).image=Incremental.ResidentBase.emptyImage ∧ ∃v,t.heap.lookup j=some v ∧ v 0=.nil)
  archive : Archive post t.heap b out q' fb
  stable : Stream.Stable post t.heap b out fb .nil
  before : Preserves s.heap t.heap
  reads : Preserves q q'
  point : post.point=c.point
  tag : post.tag=c.tag
  exponent : post.exponent=c.exponent
  active : ∀j,post.active j ↔ j=epoch.tree.fresh ∨ c.active j
  line : ∀j,post.line j ↔ c.line j
  labels : ∀j,c.line j → post.registry.nodes.address (.line j)=c.registry.nodes.address (.line j)
  gone : ∀w ids,Packet.LineStack c q w ids → Packet.LineStack post q' w ids
  born : ∀ticket w rs,Stream.Input c q fb ticket w rs → Stream.Input post q' fb ticket w rs
  logical : ∀origin ids ticket rs,Stream.Legal c origin ids ticket rs → Stream.Legal post origin ids ticket rs
  space : post.space t.heap b≤c.space s.heap m+13
  cost : 147+post.potential b out≤c.potential m epoch+147

theorem prepare_leaf_runs (s : Mem) (old : Archive c s.heap m epoch q fb)
    (unused : ¬c.active epoch.tree.fresh)
    (x : Leaf) (arg : s.reg 1=.ptr i) (key : SideAt fb c.tag q i (.key (Key.named c.tag x))) :
    ∃t post b q',program.Runs s t 147 (s.size+11) ∧ Prepared c epoch x q fb s t m post b q' (leaf epoch x) := by
  obtain ⟨w,r,a,l,e,f,q',first,page_,seed⟩ := prepare_runs s old x arg key
  have slot := seed.vacant
  have prior := seed.state
  have free : r∉BucketMemory.Native.storage c.registry :=
    fun h => slot.free (Finset.mem_union_right _ h)
  obtain ⟨t,d,second,add,root⟩ := Enrol.register_runs (c:=c) (db:=epoch.db) w
    prior.index.joint.registry prior.index.joint.closed unused free _ seed.page_ page_
  let u := epoch.tree.fresh
  let post := expand c d u r (.ptr r)
  let b := extend m r a
  obtain ⟨routing,index⟩ := route add prior slot seed.off seed.free x seed.key seed.nil_ rfl
  have site : Enrol.Extent c.tag w.heap q' fb a ((tree epoch.tree x).extents u) := by
    simp only [tree,u,Function.update_self]
    exact ⟨_,_,_,l,l,seed.header_,rfl,seed.limits,rfl,rfl,seed.key,seed.key⟩
  have retained (j) (hj : c.active j) : (tree epoch.tree x).extents j=epoch.tree.extents j :=
    Function.update_of_ne (fun (eq : j=epoch.tree.fresh) => unused (eq ▸ hj)) ..
  have final_ : Archive post t.heap b (leaf epoch x) q' fb :=
    add.archive prior slot seed.page_ unused seed.off seed.free _ _ site retained routing
  have cost := Routine.seq_runs 13 first second
  have sz := first.output_size
  refine ⟨t,post,b,q',cost.mono (by decide) (by omega),
    root,?_,?_,fun _ live => add.old _ live,?_,final_,index,?_,seed.keep,rfl,rfl,rfl,add.head_iff,add.line_iff,fun j live => add.old _ live,
    fun _ _ => add.lines _ seed.keep,fun _ _ _ => add.reports _ seed.keep,fun _ _ _ _ => legal add _,?_,?_⟩
  · have ptr : post.page epoch.tree.fresh=r := Function.update_self ..
    rw [ptr];exact ⟨l,rfl,seed.published add⟩
  · intro j hj
    exact Function.update_of_ne (fun (eq : j=epoch.tree.fresh) => unused (eq ▸ hj)) ..
  · intro j hj
    rcases Finset.mem_insert.mp hj with eq|mem
    · subst j
      right
      refine ⟨?_,_,add.back,rfl⟩
      rw [show b r=Enrol.start a from Function.update_self ..];rfl
    · exact Or.inl ⟨mem,Function.update_of_ne (fun (eq : j=r) => slot.new (eq ▸ mem)) ..⟩
  · intro j row read
    have now := seed.prior _ _ read
    have diff : j≠r := fun eq => seed.fresh (eq ▸ Finmap.mem_of_lookup_eq_some read)
    exact (add.same _ (Finmap.mem_of_lookup_eq_some now) diff).trans now
  · exact (add.space slot _).trans (Nat.add_le_add_right seed.space _)
  · change 147+post.potential b epoch≤_
    rw [show post.potential b epoch=c.potential m epoch from add.potential prior.index slot unused _]
    exact (Nat.add_comm _ _).le

abbrev Ready (c : Config) (epoch : Epoch) (x : Leaf) (q : Rows 6) (fb : Record)
    (s t : Mem) (m : Fleet) (post : Config) (b : Fleet) (q' : Rows 6) :=
  Prepared c epoch x q fb s t m post b q' (Split.inserted c epoch x)

theorem program_runs (s : Mem) (old : Archive c s.heap m epoch q fb)
    (empty : epoch.tree.root=.empty) (unused : ¬c.active epoch.tree.fresh)
    (x : Leaf) (arg : s.reg 1=.ptr i) (key : SideAt fb c.tag q i (.key (Key.named c.tag x))) :
    ∃t post b q',program.Runs s t 147 (s.size+11) ∧ Ready c epoch x q fb s t m post b q' := by
  unfold Ready
  rw [leaf_eq c x empty]
  exact prepare_leaf_runs s old unused x arg key

end DCH.Primal.Physical.ChartIndex.Buckets.LeafPage
