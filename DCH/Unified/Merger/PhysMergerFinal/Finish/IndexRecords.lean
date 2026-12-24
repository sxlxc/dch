module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.IndexLane
import Mathlib.Tactic

/-! The concrete stored descriptors, lane links and splitter intervals supply the two scans of a segment. -/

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

structure PinsAt (M : Layout) (x : Data) (h : Heap) : Prop where
  links : Links x h
  origin : ∀ v ∈ x.all, Origin M h v
  cache : ∀ v ∈ x.all, ¬ M.mutable v.cache
  cut : ∀ c ∈ x.cuts false ++ x.cuts true, c.addr ∈ h ∧ M.mutable c.addr ∧ M.cut c.addr = true

structure Site (x : Data) (h : Heap) (d : Bool) (z : SiteData) (n : Word) : Prop where
  header : ∃ p q r s, h.lookup z.addr = some (siteRow z p n q r s)
  low : z.lo.stored x h
  high : z.hi.stored x h
  wall : ∀ high, (z.endAt high).kind = .established →
    ∃ l ∈ (z.endAt high).line, l.hitB.isSome → l.hitA.isSome
  owner : z.owner ≠ none → z.inner = []
  span : z.owner = none → Log.Slice x d z

def Records (x : Data) (h : Heap) (d : Bool) (ss : List SiteData) :=
  ∀ pre z tail, ss = pre ++ z::tail → Site x h d z (Archive.top tail)

theorem Records.mem (a : Records x h d ss) (m : z ∈ ss) : ∃ n, Site x h d z n := by
  obtain ⟨pre,tail,cut⟩ := List.append_of_mem m
  exact ⟨_,a pre z tail cut⟩

theorem Site.loc (a : Site x h d z w)
    (m : v ∈ z.lo.vertex :: z.hi.vertex :: z.inner.dropLast) : v ∈ x.all := by
  rcases List.mem_cons.mp m with rfl|m
  · exact a.low.1
  rcases List.mem_cons.mp m with rfl|m
  · exact a.high.1
  by_cases e : z.owner = none
  · obtain ⟨xs,ys,eq,_⟩ := a.span e
    have mv : v ∈ x.lane d := by
      rw [eq]
      exact List.mem_append_left _ (List.mem_append_right _ (List.mem_of_mem_dropLast m))
    cases d
    · exact List.mem_append_left _ mv
    exact List.mem_append_right _ mv
  simp [a.owner e] at m

theorem Site.ready (a : Site x h d z w) (p : Links x h) :
    Incident.Ready h z w ∧
      ∀ v ∈ z.lo.vertex :: z.hi.vertex :: z.inner.dropLast, Anchor.Linked h v := by
  obtain ⟨_,_,_,_,hdr⟩ := a.header
  obtain ⟨⟨_,lk,_⟩,_⟩ := (p.read a.low.1).1
  exact ⟨⟨⟨_,hdr,rfl⟩,⟨_,hdr,rfl⟩,⟨_,hdr,rfl⟩,⟨_,hdr,rfl⟩,⟨_,a.low.2.1,rfl⟩,
    ⟨_,a.high.2.1,rfl⟩,Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some lk),
    p.route a.high.1 a.owner a.span⟩,fun _ m => (p.read (a.loc m)).1⟩

theorem Records.anchors (a : Records x h d ss) (p : Links x h) : Anchor.Path h ss := by
  induction ss with
  | nil => trivial
  | cons z ss ih =>
    exact ⟨(a [] z ss rfl).ready p,ih fun pre x tail eq =>
      a (z::pre) x tail (by rw [eq];rfl)⟩

theorem Site.endpoint (a : Site x h d z w) (p : PinsAt M x h)
    (quiet : ∀ i ∈ z.ids, ¬ M.mutable i) (hi : Bool) : Endpoint M h z hi := by
  obtain ⟨_,_,_,_,hdr⟩ := a.header
  have s : (z.endAt hi).stored x h := by cases hi;exact a.low;exact a.high
  refine ⟨⟨_,hdr,by cases hi <;> rfl⟩,quiet _ (by simp [SiteData.ids]),s.2.1,
    quiet _ (by cases hi <;> simp [SiteData.ids,SiteData.endAt]),?_⟩
  intro k
  obtain ⟨l,ml,leg⟩ := a.wall hi k
  obtain ⟨_,_,lk,side,_⟩ := s.2.2 l ml
  have m : l.addr ∈ z.ids := by
    have eq : (z.endAt hi).line = some l := ml
    cases hi <;> simp [SiteData.endAt] at eq <;> simp [SiteData.ids,eq]
  refine ⟨p.origin _ s.1,l,ml,lk,quiet _ m,?_⟩
  intro hit
  rcases side with ⟨eq,all⟩|⟨c,mc,eq,_⟩
  · rw [eq]
    obtain ⟨q,hq⟩ := Option.isSome_iff_exists.mp (leg hit)
    have mv := all _ hq
    exact ⟨q,hq,p.links.back _ mv,p.cache _ mv,p.origin _ mv⟩
  rw [eq]
  exact p.cut c mc

theorem Records.start (a : Records x h d l.fresh) (p : PinsAt M x h)
    (quiet : ∀ z ∈ l.fresh, ∀ i ∈ z.ids, ¬ M.mutable i) (live : l.ends.Ready h) :
    StartRows M h l := by
  refine ⟨?_,a.anchors p.links,live⟩
  intro z m
  obtain ⟨_,site⟩ := a.mem m
  exact site.endpoint p (quiet z m)

end Indexing

end DCH.Unified.Merger.PhysMergerFinal.Finish
