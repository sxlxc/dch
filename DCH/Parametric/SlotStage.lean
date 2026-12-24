module

public import DCH.Parametric.CatalogNames
public import DCH.IntervalTree.Promotion

/-! Geometric publication invariants for the actual ranked block slots.
Hydrating the query proof uses the maintained partition of each slot. -/

@[expose] public section
noncomputable section
namespace DCH.Parametric.Outer.Catalog
open Kinetic Tournament ChainTree IntervalTree IntervalTree.Maintenance Cslib.Algorithms.Lean
open scoped Classical

structure View (h : ℕ) where
  lines : Finset Point
  tree : Tree
  valid : Represents tree lines h

def View.part {h} (v : View h) : Maintained.Partition v.lines h := ⟨_,v.valid.1,v.valid.2⟩
def View.payloads {h} (v : View h) := reports none none (sequence v.tree)
def payloads {h} (rs : List (View h)) := rs.flatMap View.payloads
def covered {h} (rs : List (View h)) := (rs.map View.lines).toFinset.biUnion id
def separate {h} (rs : List (View h)) := rs.Pairwise (fun x y => Disjoint x.lines y.lines)

theorem mem_covered {h} {rs : List (View h)} {p} : p ∈ covered rs ↔ ∃ r ∈ rs, p ∈ r.lines := by
  simp [covered]

theorem frame_handles {h} (tag : Point→ℕ) (rs : List (View h)) :
    reportHandles tag (payloads rs) = (rs.flatMap (fun r => UpperChain r.lines)).map tag := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    change reportHandles tag (r.payloads++payloads rs)=_
    rw [handles_append,show reportHandles tag r.payloads=_ from block_handles r.part tag,ih,List.flatMap_cons,List.map_append]

theorem frame_member {h} {rs : List (View h)} {tag : Point→ℕ} {i} (mem : i ∈ reportHandles tag (payloads rs)) :
    ∃ p ∈ covered rs, tag p=i := by
  rw [frame_handles] at mem; obtain ⟨p,m,e⟩ := List.mem_map.mp mem
  obtain ⟨v,m',p'⟩ := List.mem_flatMap.mp m
  exact ⟨p,mem_covered.mpr ⟨v,m',upperVertices_subset _ (mem_upperChain.mp p')⟩,e⟩

theorem frame_nodup {h} {rs : List (View h)} (sep : separate rs) (tag : Point→ℕ) (point : ℕ→Point)
    (decode : ∀ p ∈ covered rs, point (tag p)=p) : (reportHandles tag (payloads rs)).Nodup := by
  rw [frame_handles]
  have owns (p) (m : p ∈ rs.flatMap (fun r => UpperChain r.lines)) : p ∈ covered rs := by
    obtain ⟨r,hit,v⟩ := List.mem_flatMap.mp m; exact mem_covered.mpr ⟨r,hit,upperVertices_subset _ (mem_upperChain.mp v)⟩
  apply List.Nodup.map_on
  · intro a ma b mb e; exact (decode a (owns _ ma)).symm.trans ((congrArg point e).trans (decode b (owns _ mb)))
  · apply List.nodup_flatMap.mpr
    exact ⟨fun r _ => (upperChain_increasing _).imp (fun lt e => lt.ne (congrArg Prod.fst e)),sep.imp
      (fun dis p left right => Finset.disjoint_left.mp dis (upperVertices_subset _ (mem_upperChain.mp left)) (upperVertices_subset _ (mem_upperChain.mp right)))⟩

theorem view_good {h} (v : View h) : ∀ r ∈ v.payloads, r.Good v.lines := by
  let part := v.part
  exact (describe_ok [] [] part.chunks v.lines (by simpa using part.sequence.symm)
    (fun c m => List.ne_nil_of_length_pos (part.packed c m).1)).2.1

theorem view_allow {h} (r : View h) (tag : Point→ℕ) (pool : Finset ℕ) (inPool : ∀ p ∈ r.lines, tag p ∈ pool) :
    ∀ a ∈ r.payloads, ∀ v ∈ a.arcs, tag v.point ∈ pool := by
  intro a ha v hv
  have raw : tag v.point ∈ reportHandles tag r.payloads := mem_reportHandles.mpr ⟨_,a,ha,v,hv,rfl,rfl⟩
  rw [show reportHandles tag r.payloads=(UpperChain r.lines).map tag from block_handles r.part tag] at raw
  obtain ⟨q,m,e⟩ := List.mem_map.mp raw
  exact e ▸ inPool q (upperVertices_subset _ (mem_upperChain.mp m))

def Store.view {σ rep dep h} (s : Store (σ := σ) rep dep) (ok : s.Valid h) (r : Route dep) : View h :=
  ⟨(s.head.blocks.get r).lines,s.chunks.get r,ok r⟩

def Store.views {σ rep dep h} (s : Store (σ := σ) rep dep) (ok : s.Valid h) :=
  s.head.ranks.flatten.map (s.view ok)

theorem frame_separate {σ ops rep φ C H D j} {hs : Merger.Spec (σ := σ) ops rep φ C} {A : Instance H D} (s : Frame hs A j) :
    separate (s.store.views s.valid) := by
  have base := s.epoch.valid.1.apart
  rw [flatten_rank] at base
  unfold separate Store.views
  apply List.pairwise_map.mpr
  change s.epoch.shadow.layer.ranks.flatten.Pairwise (fun i k => Disjoint (s.epoch.shadow.layer.blocks.get i).lines (s.epoch.shadow.layer.blocks.get k).lines)
  exact (List.pairwise_map (f := s.epoch.shadow.layer.blocks.get) (R := fun a b => Disjoint a.lines b.lines)).mp base

theorem frame_covered {σ ops rep φ C H D j} {hs : Merger.Spec (σ := σ) ops rep φ C} {A : Instance H D} (s : Frame hs A j) :
    covered (s.store.views s.valid)=s.epoch.lines := by
  ext p
  change _ ↔ p ∈ blockUnion (BlockState.primary hs) (rankData s.epoch.head.blocks.get s.epoch.head.ranks).flatten
  rw [mem_covered,mem_blockUnion,flatten_rank]
  simp [Store.views,Store.view,Frame.store,BlockState.primary]

end DCH.Parametric.Outer.Catalog
