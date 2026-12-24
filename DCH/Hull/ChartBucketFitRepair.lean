module

public import DCH.Hull.ChartBucketFitResume
public import DCH.Hull.ChartBucketFitFramed
public import DCH.Hull.ChartBucketSeekBound
import Mathlib.Tactic

/-! The local edit runs from the returned terminal, comparison and
parent. A hit preserves the entire heap. A miss registers and packs a
new leaf. Both paths return the physical root and historical sidecar. -/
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

abbrev Local := Routine 63 6
def output : Split.Log.Code := ops [.assignment (.copy 45 0),.read 45 1 1,.read 1 3 1]
def add : Local := .seq 62 (allocate.bank 16) fit
def equal_ : Comparison 63 := .equal 2 46
def repair : Local := .seq 62 (.branch equal_ (.skip _ _) add) (output.code 62)
def price_ (c : Config) (epoch : Epoch) (x : Leaf) := 31000*keyTime c epoch x+25200
def cap (c : Config) (epoch : Epoch) (x : Leaf) := 43+30*keyTime c epoch x

structure LocalInput (c : Config) (x : Leaf) (z : Parent) (i : ℕ) (s : PairPage.Mem) : Prop where
  query : s.reg 22=.ptr i
  page : s.reg 20=.ptr (c.page (site c x z).entry.data.1)
  sign : s.reg 2=.scalar (Perturb.Sparse.Physical.encode (order c x 1 z))
  zero : s.reg 46=.scalar 0
  head : s.reg 45=.ptr (c.page z.1)
  arity : s.reg 40=.scalar ((z.2.arity+1:ℕ):ℝ)

structure Done (c post : Config) (m b : Fleet) (epoch : Epoch) (fb : Row) (x : Leaf)
    (source : Rows 6) (z y : Parent) (a : Layout) (h : Rows 6) (w : Word) : Prop where
  ready : Ready post b h (Split.inserted c epoch x) fb source y a w
  resume : Continuation c post source source fb
  potential : post.potential b (Split.inserted c epoch x)≤c.potential m epoch
  fresh : ∀i,post.active i → c.active i ∨ i=epoch.tree.fresh+1 ∧ order c x 1 z≠.eq
  old : ∀i,c.active i → post.active i ∧ post.page i=c.page i ∧
      post.registry.nodes.address (.head i)=c.registry.nodes.address (.head i)
  root_ : y.1=z.1
  arity : y.2.arity≤z.2.arity+1

theorem output_runs (old : Ready c m u.heap epoch fb source z a w)
    (ptr : u.reg 45=.ptr (c.page z.1)) :
    ∃v,(output.code 62).Runs u v 6 u.size ∧ v.heap=u.heap ∧ v.reg 0=c.root ∧ v.reg 1=w := by
  obtain ⟨row,rd,base,_⟩ := (old.archive.index.joint.fleet.slots _
    (old.archive.index.joint.allocated _ old.active)).ports
  rw [←old.header] at base
  obtain ⟨_,hit,edge⟩ := old.edge
  obtain ⟨header,read,rfl⟩ := LeafPage.Numeric.physical hit
  have value : header 3=w := edge
  let v := ((u.put 0 (.ptr (c.page z.1))).put 1 (.ptr a.header)).put 1 w
  have exec : output.exec u=some v := by
    simp [output,ops,Script.exec,Atom.exec,Assignment.eval,Store.put,ptr,rd,base,read,value,v]
  exact ⟨v,(output.sound 62 exec).1.mono (by decide) le_rfl,rfl,by simp [v,Store.put,old.ptr],by simp [v,Store.put]⟩

theorem low (s : PairPage.Mem) (e : Fin 16→Word) (j : Fin 47) :
    (s.extend e).reg (Fin.castAdd 16 j)=s.reg j := by simp only [Store.extend,Fin.addCases_left]

theorem add_framed {frame own : Rows 6} (union : s.heap=own ∪ frame) (dis : own.Disjoint frame)
    (old : Ready c m own epoch fb source z a w) (e : Fin 16→Word)
    (cached : Cached epoch.tree.extents 1 z) (room : z.2.arity<2*degree c.exponent)
    (unused : ¬c.active (epoch.tree.fresh+1))
    (input : SideAt fb c.tag source i (.key (Key.named c.tag x)))
    (args : LocalInput c x z i s) (miss : order c x 1 z≠.eq) :
    ∃v post b y a' w',add.Runs (s.extend e) v (price_ c epoch x) (s.size+cap c epoch x) ∧
      v.reg 45=.ptr (post.page y.1) ∧ Preserves frame v.heap ∧ Retained c s.heap v.heap ∧
      Done c post m b epoch fb x source z y a' (mask v.heap frame.keys) w' := by
  have wide := old.attach (k:=s.heap) (by rw [union];exact First.retain _ _)
  obtain ⟨n,seat⟩ := wide.seat x
  obtain ⟨t,post,b,q',run,made⟩ := allocate_runs s wide.archive unused seat (input.mono wide.payload)
    args.query args.page args.sign args.zero
  obtain ⟨r,st,shield,free⟩ := stage_framed union dis old made unused input e
  have ptr := (low t e 45).trans ((made.saved 45 (by decide) (by decide)).trans args.head)
  have arity := (low t e 40).trans ((made.saved 40 (by decide) (by decide)).trans args.arity)
  obtain ⟨v,l,j,ord,nav,side,L,H,R,eq,len,packed_,call,built⟩ :=
    splice_runs st.prep ptr arity _ st.contents room cached
  have mem := st.old.index.joint.allocated _ ((st.g.active _).mpr (Or.inr st.active))
  rw [st.g.address _ st.active] at mem
  have visible := shield_splice st.prep ptr arity packed_ shield.wired
    (Finset.union_subset (Payload.kept free.kept) (images_kept st.old.index.joint mem st.header st.safe)) call
  obtain ⟨keep,after⟩ := prepared_framed st shield free built len packed_ visible.1 visible.2
  have ne : (site c x z).entry.data.1≠epoch.tree.fresh+1 := fun eq => unused (eq ▸ seat.live)
  have same := inserted old.root_ cached ne rfl miss eq
  let target := reopen post z.1
  let y : Parent := (z.1,l)
  let a' := updated a r epoch j ord nav
  obtain ⟨_,_,leaf,_,_⟩ := made.fresh
  have done : Done c target m b epoch fb x source z y a' (mask v.heap frame.keys) (.ptr side) := by
    refine ⟨same.symm ▸ after,resume (First.continuation leaf) (fun _ _ rd => rd),?_,?_,?_,rfl,len.le⟩
    · rw [same]
      exact Nat.le_of_add_le_add_left (leaf.cost.trans_eq (Nat.add_comm ..))
    · intro j hj
      exact ((st.g.active _).mp hj).symm.imp_right fun eq => ⟨eq,miss⟩
    · intro j hj
      exact ⟨(st.g.active _).mpr (Or.inr hj),st.g.address _ hj,st.g.back _ hj⟩
  have stable := (Retained.of_kept wide.archive.index made.before).trans
    (First.continuation leaf) (Retained.built built st.safe st.old.index.joint mem st.header)
  have cost := Routine.seq_runs 62 (allocate.bank_runs e run) call
  refine ⟨v,target,b,y,a',.ptr side,?_,?_,keep,stable,done⟩
  · have length : (entries c epoch x z (order c x 1 z)).length=z.2.arity+1 := st.prep.length
    have size := fitSize cached eq
    have budget := st.prep.budget
    have pre := st.prep.wired.length_eq.trans st.prep.length
    simp only [Splice.descriptors,List.length_append,List.length_map,List.length_cons] at pre
    have paid : (entries c epoch x z (order c x 1 z)).length≤keyTime c epoch x :=
      entries_le (k:=0) old.root_ miss _
    have bound : (t.extend e).size≤s.size+11 := run.output_size
    apply cost.mono
    · unfold fitTime price_;omega
    · unfold fitSpace cap;omega
  · change v.reg 45=.ptr (post.page z.1)
    rw [st.g.address _ old.active];exact built.addr

theorem add_runs (old : Ready c m s.heap epoch fb source z a w) (e : Fin 16→Word)
    (cached : Cached epoch.tree.extents 1 z) (room : z.2.arity<2*degree c.exponent)
    (unused : ¬c.active (epoch.tree.fresh+1))
    (input : SideAt fb c.tag source i (.key (Key.named c.tag x)))
    (args : LocalInput c x z i s) (miss : order c x 1 z≠.eq) :
    ∃v post b y a' w',add.Runs (s.extend e) v (price_ c epoch x) (s.size+cap c epoch x) ∧
      v.reg 45=.ptr (post.page y.1) ∧ Done c post m b epoch fb x source z y a' v.heap w' := by
  obtain ⟨v,post,b,y,a',w',run,ptr,_,_,done⟩ :=
    add_framed Finmap.union_empty.symm (Finmap.disjoint_empty _).symm old e cached room unused input args miss
  rw [Finmap.keys_empty,mask_empty] at done
  exact ⟨v,post,b,y,a',w',run,ptr,done⟩

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
