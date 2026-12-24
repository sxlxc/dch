module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OriginFlow
import Mathlib.Tactic

/-! Compose endpoint writes over the fresh archive chains, preserving the four contact registers. -/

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

variable {M : Layout} {h g k : Heap} {i n : ℕ} {r : Row} {z : SiteData} {d : Bool}
  {us vs : List Reindex.Update} {ss : List SiteData} {w : Word} {j : Fin 10}
  {x : Data} {v : Loc} {P Q : SiteData → Prop}

def WritesAt (v : Loc) (j : Fin 10) (ss : List SiteData) (z : SiteData) :=
  z ∈ ss ∧ ∃ d, Installs j v d z

def Valid (x : Data) (ss : List SiteData) := ∀ z ∈ ss, ∀ d, (z.endAt d).vertex ∈ x.all

theorem Records.valid (rows : Records x h d ss) : Valid x ss := by
  intro z m high
  obtain ⟨_,a⟩ := rows.mem m
  cases high
  · exact a.low.1
  exact a.high.1

theorem through_path (run : Reindex.Path h ss us) (only_ : Only M us) (pins : Pins M h ss)
    (uniq : UniqueAddress M x) (mv : v ∈ x.all) (valid : Valid x ss)
    (off : M.cut (M.index v) = false) (low : j.val < 6) :
    Through h (Reindex.apply h us) (M.index v) j (WritesAt v j ss) := by
  induction run with
  | nil => exact .inr ⟨by simp [WritesAt], fun _ m => m⟩
  | @cons h z ss lo hi us l r _ _ ih =>
    have first : Only M lo := fun u m =>
      only_ _ (List.mem_append_left _ (List.mem_append_left _ m))
    have second : Only M hi := fun u m =>
      only_ _ (List.mem_append_left _ (List.mem_append_right _ m))
    have third : Only M us := fun u m => only_ _ (List.mem_append_right _ m)
    have same := first.keeps h
    have next := same.trans (second.keeps _)
    have lp := through_end l first (pins z List.mem_cons_self false) uniq mv
      (valid z List.mem_cons_self false) off low
    have rp := through_end r second ((pins z List.mem_cons_self true).keep same) uniq mv
      (valid z List.mem_cons_self true) off low
    have rest := ih third (fun z m d => (pins z (.tail _ m) d).keep next)
      (fun z m d => valid z (.tail _ m) d)
    rw [Reindex.apply,List.foldl_append,List.foldl_append]
    refine ((lp.step rp).step rest).adapt (fun s => ?_)
    simp only [WritesAt,List.mem_cons,Bool.exists_bool]
    grind

variable {l t : Segment} {f : Fin 10} {V : ℕ → Prop}

theorem Audit.through (a : Audit M V l h f us) (pins : Pins M h l.fresh)
    (active : M.mutable (M.index v)) (edge : M.cut (M.index v) = false) (uniq : UniqueAddress M x) (mv : v ∈ x.all)
    (valid : Valid x l.fresh) (low : j.val < 6) :
    Through h ((replaces l us).result f h) (M.index v) j (WritesAt v j l.fresh) := by
  have one : Reindex.Path h l.fresh us := a.ready.slots
  refine (through_path one a.only pins uniq mv valid edge low).keep ?_
  rintro _ ⟨_,lk,ptr⟩
  exact ⟨_,(a.index _ active).trans lk,ptr⟩

theorem Survey.through (s : Survey M V x h l t) (uniq : UniqueAddress M x)
    (a : Input M V h l t) (done : Finished M V h l t us vs)
    (mv : v ∈ x.all) (low : j.val < 6) :
    Through h (siteHeap (replaces l us) (replaces t vs) h) (M.index v) j
      (WritesAt v j (l.fresh ++ t.fresh)) := by
  have old := s.pins.origin _ mv
  have first := done.west.through a.west.pins old.active old.edge uniq mv s.west.valid low
  have outer := done.west.after a.apart a.high a.east
  have second := done.east.through outer.pins old.active old.edge uniq mv s.east.valid low
  refine (first.step second).adapt (fun z => ?_)
  simp only [WritesAt,List.mem_append,or_and_right]

end Indexing
end DCH.Unified.Merger.PhysMergerFinal.Finish
