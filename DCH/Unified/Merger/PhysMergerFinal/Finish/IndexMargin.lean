module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.IndexRecords
import Mathlib.Tactic

/-! Disjoint physical ranges suffice for segment isolation and for the liveness of shared endpoints. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack MergerBands
open TieBookWrapper (Heap Row)
open DisjointCoreCreate.Incident (Read)
open scoped Classical
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
namespace Indexing

variable {M : Layout} {h g k : Heap} {i j n : ℕ} {r : Row} {z : SiteData} {d : Bool}
  {us vs : List Reindex.Update} {ss : List SiteData} {w : Word} {p q : ℕ → List Word}

open DisjointCoreCreate InitLane
open Incident (Route start Tour walk endSplit)
variable {x : Data} {v : Loc} {l t : Segment} {P : ℕ → Prop}

def Side (l : Segment) (i : ℕ) := i = l.root ∨ l.pre = some i ∨ l.post = some i
def Part (l : Segment) (i : ℕ) := i ∈ l.fresh.flatMap SiteData.ids
def OnLane (x : Data) (i : ℕ) := ∃ v ∈ x.all, i = v.addr ∨ i = v.cache

structure Margin (M : Layout) (P : ℕ → Prop) (x : Data) (h : Heap) (l : Segment) : Prop where
  side : ∀ i, Side l i → i ∈ h ∧ ¬ M.mutable i ∧ ¬ P i ∧ ¬ OnLane x i
  rows : ∀ i, Part l i → ¬ M.mutable i ∧ ¬ P i ∧ ¬ OnLane x i
  caches : ∀ v ∈ x.all, ¬ P v.cache

theorem untouched (side : ¬ Side l i) (site : ¬ Part l i) : Unwritten l i := by
  have free : i ∉ l.fresh.map SiteData.addr := by
    intro m
    obtain ⟨x,mx,rfl⟩ := List.mem_map.mp m
    exact site (List.mem_flatMap.mpr ⟨x,mx,by simp [SiteData.ids]⟩)
  refine ⟨fun p => side (.inr (.inl p)),fun p => side (.inr (.inr p)),
    fun p => free (List.mem_of_head? p),fun p => free (List.mem_of_getLast? p),?_⟩
  unfold Ends.top
  split
  · simp
  exact fun p => side (.inl (Option.some.inj p).symm)

theorem Records.outside (_sites : Records x h d l.fresh)
    (side : ¬ Side l i) (site : ¬ Part l i) (_cache : ∀ v ∈ x.all, v.cache ≠ i) : Outside l i := by
  refine ⟨untouched side site,?_⟩
  simp [Anchor.batch]

theorem Records.side_rows (sites : Records x h d l.fresh)
    (mz : z ∈ l.fresh) (m : i ∈ Anchor.siteRows z) : Part l i ∨ OnLane x i := by
  obtain ⟨_,site⟩ := sites.mem mz
  rcases Finset.mem_union.mp m with h|h
  · left
    refine List.mem_flatMap.mpr ⟨_,mz,?_⟩
    simp only [Finset.mem_insert,Finset.mem_singleton] at h
    simp only [SiteData.ids,List.mem_append,List.mem_cons,List.not_mem_nil,or_false]
    tauto
  obtain ⟨u,mu,mu'⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp h)
  exact .inr ⟨u,site.loc mu,by simpa using mu'⟩

theorem Margin.ends (a : Margin M P x h l) (sites : Records x h d l.fresh) :
    l.ends.Ready h := by
  have live (i) (m : i ∈ l.fresh.map SiteData.addr) : i ∈ h.keys := by
    obtain ⟨v,mv,rfl⟩ := List.mem_map.mp m
    obtain ⟨_,row⟩ := sites.mem mv
    obtain ⟨_,_,_,_,rd⟩ := row.header
    exact Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some rd)
  exact ⟨fun i m => Finmap.mem_keys.mpr (a.side i (.inr (.inl m))).1,
    fun i m => Finmap.mem_keys.mpr (a.side i (.inr (.inr m))).1,
    fun i m => live i (List.mem_of_head? m),fun i m => live i (List.mem_of_getLast? m),
    Finmap.mem_keys.mpr (a.side _ (.inl rfl)).1⟩

theorem Margin.start (a : Margin M P x h l) (sites : Records x h d l.fresh)
    (pins : PinsAt M x h) : StartRows M h l :=
  sites.start pins (fun _ mz _ m => (a.rows _ (List.mem_flatMap.mpr ⟨_,mz,m⟩)).1) (a.ends sites)

theorem Margin.frame (a : Margin M P x h l) (sites : Records x h d l.fresh)
    (pins : PinsAt M x h) (safe : ∀ i, P i → ¬ M.mutable i) : Frame M P l := by
  constructor
  · intro i m
    refine ⟨safe _ m,sites.outside (fun n => (a.side _ n).2.2.1 m)
      (fun n => (a.rows _ n).2.1 m) ?_⟩
    exact fun v mv eq => a.caches v mv (eq.symm ▸ m)
  · intro i m
    exact sites.outside (fun n => (a.side _ n).2.1 m) (fun n => (a.rows _ n).1 m)
      (fun v mv eq => pins.cache v mv (eq.symm ▸ m))
  intro z mz i m
  rcases sites.side_rows mz m with n|⟨v,mv,rfl|rfl⟩
  · exact (a.rows _ n).1
  · exact (pins.origin v mv).stable
  exact pins.cache v mv

theorem separated (a : Margin M P x h l) (b : Margin M P x h t)
    (west : Records x h false l.fresh) (east : Records x h true t.fresh)
    (dis : ∀ i, Part t i → ¬ Part l i) (gap : ∀ i, Part t i → ¬ Side l i) :
    Apart l t := by
  constructor
  · intro z mz i mi
    have live : Part t i := List.mem_flatMap.mpr ⟨_,mz,mi⟩
    exact west.outside (gap _ live) (dis _ live) fun v mv eq =>
      (b.rows _ live).2.2 ⟨v,mv,.inr eq.symm⟩
  intro z mz i mi
  rcases east.side_rows mz mi with m|m
  · exact untouched (gap _ m) (dis _ m)
  exact untouched (fun n => (a.side _ n).2.2.2 m) (fun n => (a.rows _ n).2.2 m)

structure Survey (M : Layout) (P : ℕ → Prop) (x : Data) (h : Heap) (l t : Segment) : Prop where
  pins : PinsAt M x h
  west : Records x h false l.fresh
  east : Records x h true t.fresh
  low : Margin M P x h l
  high : Margin M P x h t
  disjoint : ∀ i, Part t i → ¬ Part l i
  side : ∀ i, Part t i → ¬ Side l i
  clear : ∀ i, P i → ¬ M.mutable i

theorem Survey.input (a : Survey M P x h l t) {keep}
    (source : Source M x h l t keep) (bound : Bounded x) (full : Full M x) :
    Input M P h l t := by
  have low := a.low.start a.west a.pins
  have high := a.high.start a.east a.pins
  exact ⟨low,high,a.low.frame a.west a.pins a.clear,a.high.frame a.east a.pins a.clear,
    separated a.low a.high a.west a.east a.disjoint a.side,
    source.capacity bound full low.pins high.pins⟩

theorem Survey.indexed (a : Survey M P x h l t) {keep : Bool → List SiteData}
    (src : Source M x h l t keep) (bound : Bounded x) (full : Full M x)
    (old : ∀ d, Covered x d (keep (!d))) {l' t' : Segment}
    (one : l'.Ready h) (two : t'.Ready (l'.result 4 h)) (eq : siteArgs l' t' = siteArgs l t)
    {tab : IncidentTable} (stored : ∀ d s, s ∈ HitBalance.slots x d →
      Stored M (siteHeap l' t' h) tab s) :
    HitIndex x tab ∧ HitBalance.Complete x tab := by
  have prep := a.input src bound full
  obtain ⟨us,vs,out,same⟩ := prep.replay one two eq
  rw [same] at stored
  have hits := out.indexed src stored
  exact ⟨hits,complete hits (src.covered full old prep.west.pins prep.east.pins)⟩

end Indexing

end DCH.Unified.Merger.PhysMergerFinal.Finish
