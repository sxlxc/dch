module
public import DCH.Unified.Merger.PhysMergerFinal.Refresh.Layout
import Mathlib.Tactic

/-! Updating a boundary preserves the splitter representation, storage, and all the links before and after the site. -/
@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Refresh
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open TwoPhaseEngine.Contact
open DCH.Unified.JoinDelete (ifEq ifEq_true ifEq_false)
open SymbolicApply (TaggedPointRow)
open CertRefine.Seed (Contains)
open FingerTree24Mut (Step)
open scoped Classical

variable {q : Exact.Query} {z : SiteData} {back : Bool} {l a d : Line}
  {h : Heap} {x : Data} {sd : Bool} {p u : Word} {xs ys : List SiteData}

variable (live : Live z back l)
include live

theorem Live.header :
    (write h z back l q).lookup z.addr = h.lookup z.addr := by
  obtain ⟨lo,hi,_,head,_⟩ := live.split
  exact away (by cases back;exact lo;exact hi) head.symm

theorem Live.lines (pay : StampedPayload x sd h z p u) (c : Line)
    (hit : c ∈ (update z back l q).lo.line ∨ c ∈ (update z back l q).hi.line) :
    (write h z back l q).lookup c.addr = some (lineRow c) := by
  have fresh : (write h z back l q).lookup (line q l).addr = some (lineRow (line q l)) := by
    rw [write,Finmap.lookup_insert_of_ne _ (show (line q l).addr ≠ _ from live.diff.symm)]
    exact Finmap.lookup_insert _
  have other (m : c ∈ (boundary z (!back)).line) :
      (write h z back l q).lookup c.addr = some (lineRow c) := by
    have old : Live z (!back) c := ⟨live.nd,m⟩
    obtain ⟨_,_,_,_,lo,hi,_⟩ := old.split
    rw [away (by cases back;exact lo;exact hi) (live.split.2.2.2.2.2.2 _ m)]
    exact pay.lines c old.in_lines
  cases back
  · rcases hit with m|m
    · obtain rfl := Option.mem_some_iff.mp (show c ∈ some (line q l) from m)
      exact fresh
    exact other m
  rcases hit with m|m
  · exact other m
  obtain rfl := Option.mem_some_iff.mp (show c ∈ some (line q l) from m)
  exact fresh

theorem Live.payload (pay : StampedPayload x sd h z p u) (q : Exact.Query) :
    StampedPayload x sd (write h z back l q) (update z back l q) p u := by
  obtain ⟨a,b,c,read,rep⟩ := pay.header
  have storage : Contains z.storage (write h z back l q) := by
    intro i row lk
    have m := Finmap.mem_of_lookup_eq_some lk
    rw [away (fun eq => Trim.fixed_off live.nd live.mem.1 (eq ▸ m))
      (fun eq => Trim.fixed_off live.nd live.mem.2 (eq ▸ m))]
    exact pay.storage _ _ lk
  have header := (live.header (h:=h) (q:=q)).trans read
  refine ⟨?_,⟨a,b,c,?_,?_⟩,?_,?_,live.lines pay,?_,?_,?_⟩
  all_goals cases back
  all_goals first | exact storage | exact header | exact rep | exact pay.closed |
    exact pay.flags | exact pay.plain | exact pay.length | exact pay.inner

theorem Live.queue (work : Worklist h (xs ++ z::ys))
    (nd : ((xs ++ z::ys).flatMap SiteData.ids).Nodup) (q : Exact.Query) :
    Worklist (write h z back l q) (xs ++ update z back l q::ys) := by
  induction xs with
  | nil =>
    obtain ⟨⟨a,b,c,d,e,g,read,lo,hi⟩,rest⟩ := work
    rw [List.nil_append,List.flatMap_cons,List.nodup_append] at nd
    have tail : Worklist (write h z back l q) ys :=
      Phase.worklist_move rest (fun i m _ rd => (live.preserve (fun j => nd.2.2 i j i m rfl)).trans rd)
    have fresh : (write h z back l q).lookup (boundary z back).addr =
        some (boundRow (bound q back l (boundary z back))) := Finmap.lookup_insert _
    have same := (live.header (q:=q)).trans read
    obtain ⟨_,_,ne,_,left,right,_⟩ := live.split
    cases back
    · have kept := (away (z:=z) (back:=false) (q:=q) ne.symm right.symm).trans hi
      exact ⟨⟨a,b,c,d,.nil,g,same,fresh,kept⟩,tail⟩
    have kept := (away (z:=z) (back:=true) (q:=q) ne left.symm).trans lo
    exact ⟨⟨a,b,c,d,e,.nil,same,kept,fresh⟩,tail⟩
  | cons w xs ih =>
    rw [List.cons_append,List.flatMap_cons,List.nodup_append] at nd
    obtain ⟨⟨a,b,c,d,e,g,hd,lo,hi⟩,rest⟩ := work
    have keep {i : ℕ} (mi : i ∈ w.ids) {row : Row} (rd : h.lookup i = some row) :=
      (live.preserve (q:=q) (fun hit => nd.2.2 _ mi _ (List.mem_flatMap.mpr ⟨z,by simp,hit⟩) rfl)).trans rd
    refine ⟨⟨a,b,c,d,e,g,?_,keep (by simp [SiteData.ids]) lo,keep (by simp [SiteData.ids]) hi⟩,
      ih rest nd.2.1⟩
    have eq : (update z back l q).addr = z.addr := by cases back <;> rfl
    change (write h z back l q).lookup w.addr = some (siteRow w a b c d
      (front ((xs ++ update z back l q::ys).map SiteData.addr)))
    change h.lookup w.addr = some (siteRow w a b c d (front ((xs ++ z::ys).map SiteData.addr))) at hd
    rw [List.map_append,List.map_cons,eq]
    rw [List.map_append,List.map_cons] at hd
    exact keep (by simp [SiteData.ids]) hd

end DCH.Unified.Merger.PhysMergerFinal.Start.Refresh
