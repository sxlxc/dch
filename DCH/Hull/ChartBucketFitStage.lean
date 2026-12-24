module

public import DCH.Hull.ChartBucketFitOwner
import Mathlib.Tactic

/-! The complete staging receipt is derived from enrollment and the
authoritative old page. No new allocator addresses, split descriptors
or output registers occur in the entry hypotheses. -/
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

structure Stage (c post : Config) (epoch : Epoch) (fb : Row) (x : Leaf) (z : Parent)
    (o : Ordering) (a : Layout) (r : Splice) (u : Split.Log.Mem) (b : Fleet) (source q : Rows 6) : Prop where
  g : Growth c post (epoch.tree.fresh+1)
  active : c.active z.1
  old : Archive post u.heap b (terminal epoch x) q fb
  pub : Public post u.heap
  tip : ∀i,Shield.marker u.heap a.descriptor=some (.ptr i) → i∉images post b
  safe : Private post b (c.page z.1) a
  prep : Prepared c post epoch fb x z o a r u
  ready : MapAfter c post epoch fb x z o a r (masked a (c.page z.1) u.heap (images post b))
  wired : List.Forall₂ (Wire post (masked a (c.page z.1) u.heap (images post b)) fb (flags a r epoch))
    r.descriptors (entries c epoch x z o)
  term : Coverage post (masked a (c.page z.1) u.heap (images post b)) (terminal epoch x) fb z.1
  keys_ : Catalog post source (terminal epoch x) fb
  catalog : Preserves source q
  payload : Preserves source (a.kept (c.page z.1) u.heap)
  contents : Contains u.heap a (c.page z.1) (b (c.page z.1))
  header : a.header=(b (c.page z.1)).header
  back : ∃row,u.heap.lookup (c.page z.1)=some row ∧ row 4=.ptr (post.registry.nodes.address (.head z.1))

structure Protected (c post : Config) (epoch : Epoch) (fb : Row) (x : Leaf) (z : Parent)
    (o : Ordering) (a : Layout) (r : Splice) (u : Split.Log.Mem) (b : Fleet) (A : Finset ℕ) : Prop where
  ready : MapAfter c post epoch fb x z o a r (masked a (c.page z.1) u.heap (A∪images post b))
  wired : List.Forall₂ (Wire post (masked a (c.page z.1) u.heap (A∪images post b)) fb (flags a r epoch))
    r.descriptors (entries c epoch x z o)
  term : Coverage post (masked a (c.page z.1) u.heap (A∪images post b)) (terminal epoch x) fb z.1

theorem stageWith {A : Finset ℕ} (old : Ready c m s.heap epoch fb source z a w)
    (made : Allocated c epoch fb (frozen c m s.heap) m x (site c x z).entry.data n i o s t post b q')
    (unused : ¬c.active (epoch.tree.fresh+1))
    (input : SideAt fb c.tag source i (.key (Key.named c.tag x))) (extra : Fin 16→Word)
    (liveA : A⊆s.heap.keys) (off : ∀j∈source.keys,j∉A)
    (alignment : Aligned c (masked a (c.page z.1) s.heap (A∪images c m)) fb z a)
    (term : Coverage c (masked a (c.page z.1) s.heap (A∪images c m)) epoch fb z.1) :
    ∃r,Stage c post epoch fb x z o a r (t.extend extra) b source q' ∧
      Protected c post epoch fb x z o a r (t.extend extra) b A := by
  obtain ⟨_,_,leaf,prior,result⟩ := made.fresh
  have g : Growth c post (epoch.tree.fresh+1) :=
    ⟨unused,leaf.active,leaf.tag,leaf.address,leaf.heads⟩
  have now : Archive post t.heap b (terminal epoch x) q' fb := by rw [←result];exact leaf.archive
  have pub : Public post t.heap := by
    intro j hj row hit
    rcases leaf.inventory _ hj with ⟨prior,_⟩|⟨_,_,read,nil_⟩
    · obtain ⟨_,rd,_⟩ := (old.archive.index.joint.fleet.slots _ prior).ports
      obtain rfl := Option.some.inj (hit.symm.trans (made.before _ _ rd))
      exact old.pub _ prior _ rd
    · rw [result] at read
      obtain rfl := Option.some.inj (hit.symm.trans read)
      simp [nil_]
  have sub : images post b⊆images c m := by
    intro j hj
    obtain ⟨p,hp,mem⟩ := Finset.mem_biUnion.mp hj
    rcases leaf.inventory _ hp with ⟨before,eq⟩|⟨empty,_⟩
    · rw [eq] at mem;exact Finset.mem_biUnion.mpr ⟨p,before,mem⟩
    · rw [empty] at mem;exact False.elim (Finset.notMem_empty _ mem)
  have sub' : A∪images post b⊆A∪images c m := Finset.union_subset_union_right sub
  have kept : A∪images post b⊆s.heap.keys :=
    Finset.union_subset liveA (fun _ hi => old.archive.index.joint.live (images_inside _ _ (sub hi)))
  have source_ : Preserves source (masked a (c.page z.1) s.heap (A∪images post b)) := by
    intro j row rd
    have outside := (Finset.mem_sdiff.mp (show j∈s.heap.keys\c.area m by
      rw [←mask_keys];exact Finmap.mem_of_lookup_eq_some (old.payload _ _ rd))).2
    rw [masked,PairPage.mask_lookup,ite_eq_right (fun hj =>
      (Finset.mem_union.mp hj).elim (off _ (Finmap.mem_of_lookup_eq_some rd)) (fun hi => outside (images_inside _ _ (sub hi))))]
    exact old.tab.keys _ _ rd
  have align := move alignment (mask_subset sub' _)
  obtain ⟨r,prepared,ready,seat,wired⟩ := order_splice made unused old.payload input old.tab extra kept align source_
  have live := (g.active _).mpr (Or.inr old.active)
  have root_ := now.index.joint.allocated _ live
  rw [g.address _ old.active] at root_
  obtain ⟨row,p,rd,ptr,back⟩ := old.page
  have same : b (c.page z.1)=m (c.page z.1) := by
    rcases leaf.inventory _ root_ with before|⟨_,_,hit,nil_⟩
    · exact before.2
    rw [result] at hit
    obtain rfl := Option.some.inj (hit.symm.trans (made.before _ _ rd))
    cases nil_.symm.trans ptr
  have keep := a.mono (c.page z.1) made.before
  have protected_ : Preserves (masked a (c.page z.1) s.heap (A∪images c m))
      (masked a (c.page z.1) t.heap (A∪images post b)) :=
    fun _ _ rd => NavigationSpliceRepack.hide keep (A∪images post b).toList _ _ (mask_subset sub' _ _ _ rd)
  have tip : ∀i,Shield.marker t.heap a.descriptor=some (.ptr i) → i∉images post b := by
    obtain ⟨row,hit,_⟩ := old.tab.head
    intro i ptr mem
    apply old.tip i _ (sub mem)
    rw [Shield.marker,made.before _ _ hit] at ptr
    rw [Shield.marker,hit];exact ptr
  have terms := g.term term protected_ seat
  have project : Preserves (masked a (c.page z.1) t.heap (A∪images post b))
      (masked a (c.page z.1) t.heap (images post b)) := mask_subset Finset.subset_union_right _
  refine ⟨r,⟨g,old.active,now,pub,tip,private_added old.tab old.safe rfl now leaf.reads,prepared,
    fun j => ⟨move (ready j).1 project,(ready j).2⟩,
    List.Forall₂.imp (fun _ _ w => lift_wire w project) wired,terms.mono project,catalog_added old.archive now (First.continuation leaf) made.before old.keys_,
    (fun _ _ h => leaf.reads _ _ (old.payload _ _ h)),(fun _ _ h => keep _ _ (old.tab.keys _ _ h)),
    ?_,?_,row,made.before _ _ rd,back.trans (congrArg Word.ptr (g.back _ old.active).symm)⟩,ready,wired,terms⟩
  · rw [same]
    exact NavigationSpliceRepack.lift old.contents (NavigationSpliceRepack.hide made.before _)
  · rw [same];exact old.header

theorem stage (old : Ready c m s.heap epoch fb source z a w)
    (made : Allocated c epoch fb (frozen c m s.heap) m x (site c x z).entry.data n i o s t post b q')
    (unused : ¬c.active (epoch.tree.fresh+1))
    (input : SideAt fb c.tag source i (.key (Key.named c.tag x))) (extra : Fin 16→Word) :
    ∃r,Stage c post epoch fb x z o a r (t.extend extra) b source q' := by
  obtain ⟨r,st,_⟩ := stageWith (A:=∅) old made unused input extra
    (Finset.empty_subset _) (by simp) (by rw [Finset.empty_union];exact old.align)
    (by rw [Finset.empty_union];exact old.term)
  exact ⟨r,st⟩

theorem public_repacked (st : Stage c post epoch fb x z o a r u b source q)
    (made : Built c post epoch fb z a r l u v slot j ord nav side left_ right_ root) :
    Public post v.heap := by
  have joint := st.old.index.joint
  have atRoot := joint.allocated _ ((st.g.active _).mpr (Or.inr st.active))
  rw [st.g.address _ st.active] at atRoot
  have ext_ := (external made st.safe joint).2
  intro i hi
  have old := st.pub _ hi
  by_cases eq : i=c.page z.1
  · subst i
    obtain ⟨p,rd,ptr⟩ := made.page
    intro row hit t
    obtain rfl := Option.some.inj (hit.symm.trans rd)
    simp [ptr]
  · have mem : i∈(b i).region i := Finset.mem_insert_self ..
    have diff : i≠a.header := by
      rw [st.header]
      exact fun eq' => Finset.disjoint_left.mp (joint.fleet.apart i hi _ atRoot eq) mem
        (eq'.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self ..))
    have kept := ext_ i (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i,hi,mem⟩)) eq diff
    rw [kept];exact old

theorem mask_payload (st : Stage c post epoch fb x z o a r u b source q)
    (made : Built c post epoch fb z a r l u v slot j ord nav side left_ right_ root) :
    Preserves source (frozen post b v.heap) := by
  intro i row rd
  have mem := Finmap.mem_of_lookup_eq_some (st.catalog _ _ rd)
  have off := Finset.disjoint_left.mp st.old.apart mem
  rw [frozen,PairPage.mask_lookup,ite_eq_right off]
  exact Layout.subset _ _ _ _ _ (made.keep _ _ (st.payload _ _ rd))

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
