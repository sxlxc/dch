module
public import DCH.Unified.Merger.DisjointCoreWindow.ClipLanes
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

open ArchivePath
namespace CutList

open DCH.JoinDelete.Physical (Directory)
open Scrubbing

variable {D : Directory} {r cost : ℕ} {I J : Inputs} {K G : Finset Point} {u u' : Name}
  {b flip : Bool} {p : Point} {xs : List Point} {h f : Heap} {s v t : Store R_win 10}
  {pkt : Word} {x : Data} {a : Anchors} {lo hi : Loc} {zs : List SiteData}
open TaggedLane
variable {core g saved : Heap} {gone : Finset Cut} {d : Bool} {z : Loc}

def retainedCuts (x : Data) (b : Bool) (gone : Finset Cut) (d : Bool) :=
  if d = b then (x.cuts d).filter fun c => decide (c ∉ gone) else x.cuts d

structure Indices (x : Data) (b flip : Bool) (a : Anchors) (r : ℕ) (gone : Finset Cut)
    (t : Store R_win 10) (g : Heap) : Prop where
  decks : ∀ d, Deck g r d ((retainedCuts x b gone d).map (scrubCut t))
  cuts : ∀ d, ∀ c ∈ retainedCuts x b gone d,
    (scrubCut t c).hitSites.read.Perm (hitList (exterior t (x.archive (!d))) c.edge)
  incidents : ∃ tab : IncidentTable, ∀ d, ∀ v ∈ x.lane d, flip = true ∨ v ≠ a.pivot →
    ∃ u, u.addr = (tab v).addr ∧ t.heap.lookup u.addr = some (incidentRow u) ∧
      (∀ high i, Origins.get u high = some i ↔
        ∃ z ∈ exterior t x.both, OriginAt z high v ∧ i = z.addr) ∧
      u.hitSites.read.Perm (hitList (exterior t (x.archive (!d))) (x.segment d v))

theorem Clipped.indices
    (out : CleanSplice D r I K u cost b p xs J G flip pkt h f x a lo hi v)
    (q : Queued x r b flip a lo hi v s f zs) (clip : Clipped r x b gone s t core g)
    (sp : Split s.heap core (saved ∪ f)) (part : Split t.heap g (saved ∪ f)) :
    Indices x b flip a r gone t g := by
  obtain ⟨_,_,_,_,_,tab,st,_,joined,_⟩ := out.state
  obtain ⟨_,_,_,_,prep,_⟩ := st.stage.history
  obtain ⟨_,_,_,_,_,_,_,live,log,idx,det,_⟩ := st.history
  obtain ⟨_,frame,keep⟩ := joined.outside prep.near
  have mp := inAll (anchor_lane prep.near (by simp : a.pivot ∈ [lo,a.pivot,hi]))
  have sel (i) := (out.selection i).trans (st.stage.selection i).symm
  have old := surviving_indices live log idx det mp sel keep
  have reg (i : Fin 124) (n : 5 ≤ i.val) : t.reg (win i) = v.reg (win i) :=
    (clip.regs _).trans (q.keep i n)
  have ext (ys) : exterior t ys = exterior v ys := by
    simp [exterior,keep_selected (s:=t) (v:=v) reg]
  constructor
  · intro d
    rw [scrub_eq clip.regs]
    by_cases eq : d = b
    · rw [retainedCuts,ite_eq_left eq,eq];exact clip.survivors
    rw [retainedCuts,ite_eq_right eq,show d = !b by cases b <;> cases d <;> first | rfl | contradiction]
    exact clip.opposite
  · intro d c m
    have mc : c ∈ x.cuts d := by
      unfold retainedCuts at m
      split at m
      · exact (List.mem_filter.mp m).1
      exact m
    have same : omitSite t = omitSite v := by
      funext z;cases z <;> simp [omitSite,keep_selected (s:=t) (v:=v) reg]
    have eq : scrubCut t c = scrubCut v c := by
      rw [scrubCut,scrubCut,omitHits,omitHits,same]
    rw [eq,ext]
    obtain ⟨_,_,_,hits⟩ := old.shortcut _ _ mc
    exact hits
  refine ⟨tab,?_⟩
  intro d z mz stays
  obtain ⟨u,eq,rd,origin,hits⟩ := old.incident _ _ mz stays
  have post := q.preserve (frame.read rd) (.inr (by
    intro n
    change optPtr (u.hitSites 0) ≠ Word.scalar n
    cases u.hitSites 0 <;> simp [optPtr]))
  have mark : tag x tab u.addr = some false := by rw [eq];exact tag_incident live log (inAll mz)
  rw [ext,ext]
  refine ⟨u,eq,clip.keep sp part ?_ ?_ post,origin,hits⟩
  · intro e;rw [e,root_tag live log] at mark;contradiction
  rw [eq];exact incident_off live log (inAll mz)

end CutList

end DCH.Unified.Merger.DisjointCoreWindow
