module

public import DCH.Merger.SearchSpineSeek
public import DCH.Merger.ReestablishWindowPair
import Mathlib.Tactic

/-! Comparison with the abstract directed station list on a contiguous
subpath. Splitting this proof neither traverses nor copies any cells. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.ReversePatch
open Set Overlay Historical GuardIndex OracleArray TreeSplitter Reestablish Cslib.Algorithms.Lean
open scoped Classical

namespace Spine
variable {x y z : Slot} {xs ys zs as' bs cs : Tape} {a b c : Point} {n t : ℕ}

open ReverseWing Links
variable {S T V : Finset Point} {H K : Finset Shortcut}
  {tab : CandidateTable T} {table : CandidateTable S}
  {p q r : SiteEnd T S K} {u w i j : SiteEnd S T H} {ss : Sites table u w}
  {rev : Opposite (K:=K) tab ss.bands} {g : Store}
local notation "End" => SiteEnd S T H

variable {part : ss.Local i j} {v : SpliceView} {l r' : Point}

open Physical.PaperReplace Physical.PaperReplace.EqualityIndex
variable {book : StationStore} {names : Stations.Names} {data : Stations.Exits}
  {d : Bool} {h : ℝ} {es : List (SiteEnd S T H)} {fuel : ℕ} {z : SiteEnd S T H}

structure Along (g : Store) (b : Point) (book : StationStore) (names : Stations.Names)
    (data : Stations.Exits) (path : Sites table i j) : Prop where
  line : StationLine book names.atSite names.port path
  labels : data.Valid names path
  chain : (i::path.records).IsChain (Adjacent g b)
  lights : ∀u∈i::path.records, (probe g (address b u)).ret=some (signal u)

theorem split_chain {R : End → End → Prop}
    {pre : Sites table i z} {post : Sites table z j}
    (chain : (i::(pre.append post).records).IsChain R) :
    (i::pre.records).IsChain R ∧ (z::post.records).IsChain R := by
  induction pre with
  | done => exact ⟨List.isChain_singleton _,chain⟩
  | step first tail ih =>
    obtain ⟨hd,rest⟩ := List.isChain_cons_cons.mp chain
    obtain ⟨xs,ys⟩ := ih rest
    exact ⟨List.isChain_cons_cons.mpr ⟨hd,xs⟩,ys⟩

theorem Along.split {pre : Sites table i z} {post : Sites table z j}
    (ok : Along g b book names data (pre.append post)) :
    Along g b book names data pre ∧ Along g b book names data post := by
  have lights := ok.lights
  rw [Sites.append_records,←List.cons_append] at lights
  have links := split_chain ok.chain
  refine ⟨⟨ok.line.split.1,ok.labels.split.1,links.1,fun x m => lights x (List.mem_append_left _ m)⟩,
    ⟨ok.line.split.2,ok.labels.split.2,links.2,fun x m => lights x ?_⟩⟩
  rcases List.mem_cons.mp m with rfl|m
  · exact List.mem_append_left _ pre.last_record
  · exact List.mem_append_right _ m

theorem Resident.along (live : Resident g ss rev)
    (fr : FringeInput part rev v l r' V) (shown : v.old∈upperVertices (S∪T : Finset Point))
    (line : StationLine book names.atSite names.port ss) (labels : data.Valid names ss) :
    Along g w.point book names data part.live := by
  have width := part.before.order.trans_lt (fr.width.trans_le part.after.order)
  have ne : u≠w := fun eq => width.ne (congrArg (fun t : End => t.point.1) eq)
  exact ⟨(line.slice part).2.1,labels.slice part,live.adjacent fr shown,fun _ m =>
    live.probe ne ((ss.index _).mp (Stations.interval_member part m))⟩

def Match (g : Store) (b : Point) (book : StationStore) (names : Stations.Names)
    (data : Stations.Exits) (d : Bool) (h : ℝ) (z y : End) :=
  (Stations.seek book data d h 25 (names.atSite z)).ret=some (names.atSite y) ∧
  (seek g d h 25 (address b z)).ret=some (address b y)

variable {path : Sites table i j}

theorem Along.from_right (ok : Along g b book names data path)
    (near : Stations.eligible false h i) (cap : path.records.length≤24) :
    ∃y∈i::path.records, Match g b book names data false h j y := by
  obtain ⟨es,eq⟩ := Stations.last_site path
  have mem (p : End) : p∈j::es ↔ p∈i::path.records := by rw [←eq,List.mem_reverse]
  have old := (Stations.directions ok.line).2
  have links : (i::path.records).reverse.IsChain (Hop g b false) :=
    List.isChain_reverse.mpr (ok.chain.imp fun _ _ edge => edge.2)
  rw [eq] at old links
  have length_ := congrArg List.length eq
  simp only [List.length_reverse,List.length_cons] at length_
  obtain ⟨u,m,hit⟩ := match_seek (fuel:=25) (by omega) links old
    (fun p mp => ok.lights p ((mem p).mp mp)) (fun p mp => ok.labels p ((mem p).mp mp))
    ⟨_,(mem _).mpr List.mem_cons_self,near⟩
  exact ⟨u,(mem _).mp m,hit⟩

theorem Along.from_left (ok : Along g b book names data path)
    (near : Stations.eligible true h j) (cap : path.records.length≤24) :
    ∃y∈i::path.records, Match g b book names data true h i y :=
  match_seek (by omega) (ok.chain.imp fun _ _ edge => edge.1)
    (Stations.directions ok.line).1 ok.lights ok.labels ⟨_,path.last_record,near⟩

end Spine
end DCH.Merger.ReversePatch
