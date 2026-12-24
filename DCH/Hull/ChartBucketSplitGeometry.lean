module

public import DCH.Hull.ChartBucketSplitCascade
import Mathlib.Tactic

/-! Certify every intermediate evacuation against the original catalog.
The additional sibling term in the partial canonical count is covered by
the epoch parameters. This keeps the same history cap during the split. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Split
open PointerMachine HeapFrame IntervalTree Parametric Perturb Filter
open Sentinels.Symbolic (Leaf powers realBounds)
open Packet (Catalog Current)
open Maintenance Kinetic BTree
open scoped Classical

def changed (c : Config) (epoch : Epoch) (x : Leaf) :=
  (Sentinels.Symbolic.put (powers c.tag) (degree c.exponent) x epoch.tree).ret

def staged (c : Config) (epoch : Epoch) (x : Leaf) : Epoch :=
  {epoch with tree := (changed c epoch x).state}

def inserted (c : Config) (epoch : Epoch) (x : Leaf) :=
  (Sentinels.Symbolic.insertKey baseHeap.toVerticalHeap c.point (powers c.tag) (degree c.exponent) epoch x).ret.data

theorem inserted_eq (c : Config) (epoch : Epoch) (x : Leaf) :
    applyAll c (staged c epoch x) (changed c epoch x).events.reverse=inserted c epoch x := by
  rw [apply_reverse];rfl

variable {c : Config} {epoch : Epoch} {η : ℝ}

theorem geometry (p : Catalog c epoch η) :
    let v := p.state
    v.shadow.toState.Inj v.decoder ∧ v.shadow.toState.Origin v.decoder v.blocks v.parts := by
  let v := p.state
  have row (i u) (kept : v.shadow.db.links.canonical.owner i=some u) :
      v.tag (v.decoder i)=i ∧ ∃ B ∈ v.blocks,∃ z ∈ Maintained.pieces (v.parts B).chunks,
        v.decoder i∈z.lines ∧ v.shadow.bounds i=(Sentinels.encode z.range.lo,Sentinels.encode z.range.hi) := by
    obtain ⟨r,hr,a,ha,idx,eq⟩ := v.published i (v.shadow.bounds i,v.activity i) (by simp [readRecord,kept])
    obtain ⟨B,hB,good,piece⟩ := (catalogs_spec v.blocks v.parts).1 r hr
    have line : a.point ∈ r.chunk.asChunk.lines := List.mem_toFinset.mpr (good.lines ▸ List.mem_map_of_mem ha)
    have vert := (Maintained.member_iff (v.parts B) a.point).mp ⟨_,piece,line⟩
    have coord := v.ticket _ (Finset.mem_biUnion.mpr ⟨_,hB,upperVertices_subset _ (mem_upperChain.mp vert)⟩)
    have pt : v.decoder i=a.point := idx ▸ coord
    exact ⟨(congrArg v.tag pt).trans idx,B,hB,_,piece,pt ▸ line,(congrArg Prod.fst eq).symm⟩
  refine ⟨?_,fun i u hu => (row i u hu).2⟩
  intro i k hi hk eq
  obtain ⟨u,hu⟩ := Option.ne_none_iff_exists'.mp hi
  obtain ⟨z,hz⟩ := Option.ne_none_iff_exists'.mp hk
  exact (row i u hu).1.symm.trans ((congrArg v.tag eq).trans (row k z hz).1)

theorem history_limit {j n : ℕ} (large : 256≤j) (few : n≤blockCap j) :
    4*transient n (degree j) (chunkSize j)≤j^4 := by
  obtain ⟨hg,deg,_,width,_⟩ := epoch_parameters large
  have hlog : 8 ≤ Nat.log 2 j := Nat.le_log_of_pow_le (by decide) (by norm_num;omega)
  have small : n*8≤j^2 := (Nat.mul_le_mul few (show 8≤Nat.log 2 j+1 by omega)).trans
    (epoch_blocks (n:=0) large (Nat.zero_le _)).2.2
  have bound := Nat.mul_le_mul (Nat.mul_le_mul small deg) width
  have slack := Nat.mul_le_mul_left (n*chunkSize j) hg
  unfold transient
  nlinarith only [bound,slack]

def realEvents (c : Config) (η : ℝ) (xs : List Event) := xs.map (Sentinels.Symbolic.Event.real c.tag η)

theorem projected_events (large : 256≤c.exponent) (epoch : Epoch) (x : Leaf) :
    ∀ᶠ η in PositiveLimit,∀p : Catalog c epoch η,
      realEvents c η (changed c epoch x).events=
        (Addressed.add (degree c.exponent) (x.value c.tag η) p.state.shadow.endpoints).ret.2 := by
  filter_upwards [(Sentinels.Symbolic.put_real c.tag (degree c.exponent) x epoch.tree).2] with η equal
  intro p
  let v := p.state
  have keys : epoch.tree.real c.tag η=v.shadow.endpoints :=
    congrArg (fun z => z.endpoints) v.state
  have fields : epoch.tree.table c.tag η=v.shadow.extents :=
    congrArg (fun z => z.extents) v.state
  rw [keys,fields] at equal
  have edit := Addressed.putExtent_ok (epoch_parameters large).1 (x.value c.tag η)
    v.shadow.endpoints v.sound.tree v.shadow.extents v.sound.fields
  have eq := congrArg (fun z => z.ret.1.2) equal
  rw [edit.1] at eq
  exact eq.symm

def shadow (p : Catalog c epoch η) (xs : List Event) :=
  let v := p.state
  (BucketMemory.splits (Relabel.both baseHeap.toVerticalHeap v.order) v.decoder
    v.shadow.bounds v.shadow.db (realEvents c η xs)).ret

theorem projected (c : Config) (epoch : Epoch) (xs : List Event) :
    ∀ᶠ η in PositiveLimit,∀p : Catalog c epoch η,
      (afterSplits c epoch xs).db=Relabel.buckets p.state.order (shadow p xs) := by
  filter_upwards [(Sentinels.Symbolic.splits_real baseHeap.toVerticalHeap c.point c.tag
    epoch.bounds epoch.db xs).2] with η equal
  intro p
  let v := p.state
  have db : epoch.db=Relabel.buckets v.order v.shadow.db := congrArg (fun z => z.db) v.state
  have bounds : realBounds c.tag η epoch.bounds=v.shadow.bounds := congrArg (fun z => z.bounds) v.state
  have eq := congrArg Cslib.Algorithms.Lean.TimeM.ret equal
  conv_lhs at eq => rw [db,bounds,v.point,(Relabel.splits_projects _ _ _ _ _ _).1]
  exact eq.symm

theorem limits (large : 256≤c.exponent) (x : Leaf) (old : Current c epoch)
    (xs : List Event) (sub : xs.Sublist (changed c epoch x).events) :
    Limits c (afterSplits c (staged c epoch x) xs) := by
  obtain ⟨η,⟨p⟩,events,out⟩ := (old.and ((projected_events large epoch x).and (projected c epoch xs))).exists
  let v := p.state
  let hp := Relabel.both baseHeap.toVerticalHeap v.order
  obtain ⟨inj,source⟩ := geometry p
  have part : (realEvents c η xs).Sublist
      (Addressed.add (degree c.exponent) (x.value c.tag η) v.shadow.endpoints).ret.2 := by
    rw [←events p];exact sub.map _
  have actual := BucketMemory.splits_ok hp v.decoder v.shadow.bounds v.shadow.db v.sound.store (realEvents c η xs)
  have bound (u) : 4*(shadow p xs).links.canonical.count u≤c.exponent^4 :=
    (Nat.mul_le_mul_left 4 (partial_size (epoch_parameters large).1 hp v.decoder v.shadow.toState
      v.sound.tree v.domain v.sound.homes v.sound.store inj v.blocks v.parts source (x.value c.tag η) _
      part u)).trans (history_limit large v.few)
  have eq : (afterSplits c (staged c epoch x) xs).db=Relabel.buckets v.order (shadow p xs) := out p
  constructor
  · intro u
    have dense := BucketMemory.splits_density hp v.decoder v.shadow.bounds v.shadow.db v.sound.store
      (realEvents c η xs) u (v.sound.dense u)
    have counts := counts_bound actual.1 u dense
    have live : (BucketMemory.contents (shadow p xs) u).card=((shadow p xs).heaps u).epoch.live :=
      (actual.1.2.1 u).2.1
    have density := ((shadow p xs).heaps u).epoch.density
    have cap : (BucketMemory.contents (shadow p xs) u).card≤2*(shadow p xs).links.canonical.count u :=
      counts.1.trans counts.2
    have := bound u
    rw [eq]
    change ((shadow p xs).heaps u).epoch.history≤_
    omega
  · intro u
    rw [eq]
    change (shadow p xs).links.canonical.count u≤_
    have := bound u
    omega

theorem safe (large : 256≤c.exponent) (x : Leaf) (old : Current c epoch) :
    Safe c (staged c epoch x) (changed c epoch x).events.reverse := by
  intro ys zs eq
  have sub : ys.reverse.Sublist (changed c epoch x).events := by
    rw [←List.reverse_reverse (changed c epoch x).events,eq,List.reverse_append]
    exact List.sublist_append_right ..
  have cap := limits large x old _ sub
  rw [←apply_reverse,List.reverse_reverse] at cap
  exact cap

end DCH.Primal.Physical.ChartIndex.Buckets.Split
