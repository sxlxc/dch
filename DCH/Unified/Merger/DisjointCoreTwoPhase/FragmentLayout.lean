module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.CutRows
public import DCH.Unified.Merger.DisjointCoreTwoPhase.OpenWalk
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Split)
open DCH.Unified.JoinDelete Fusion Dispatch
open scoped Classical

namespace Walk

variable {z : SiteData} {s u : State} {lane : Bool → List Loc} {p q l r w : Word} {f : Heap}

theorem fragment_layout (site : OpenedSite s lane z) (nd : z.ids.Nodup)
    (pop : Popped (Phase.ready s w) u z p q l r w)
    (data : ProbeFrame u (lane z.polarity) z p q l r w f) (a b : Word) :
    let y := fragment z
    let h := tagged f y a b
    Cuts (cutHeap y a b) y a b ∧ (∃ frame, Split h (cutHeap y a b) frame) ∧
    (∀ i ∈ z.storage, i ∉ h) ∧
    ∀ i ∉ z.ids, h.lookup i = s.heap.lookup i := by
  intro y h
  have eq : h = ((f.insert z.lo.addr (boundRow z.lo)).insert z.hi.addr (boundRow z.hi)).insert
      z.addr (siteRow y a b (.ptr z.addr)) := by
    unfold h tagged Archive.clean
    rw [Finmap.insert_insert]
    rfl
  obtain ⟨left,right,diff⟩ := site.separate
  have outside (i) (ne : z.addr ≠ i) (lo : z.lo.addr ≠ i) (hi : z.hi.addr ≠ i)
      (off : i ∉ z.storage) : h.lookup i = s.heap.lookup i := by
    rw [eq,Finmap.lookup_insert_of_ne _ ne.symm,Finmap.lookup_insert_of_ne _ hi.symm,
      Finmap.lookup_insert_of_ne _ lo.symm,← Finmap.lookup_union_right off (s₂:=f),← data.split.eq,
      pop.heap,Finmap.lookup_insert_of_ne _ ne.symm]
    rfl
  have simple : y.ids.Nodup := by
    have top := (List.nodup_append.mp nd).1
    simpa [y,fragment,Archive.suspend,SiteData.install,SiteData.ids] using top
  have dis := (List.nodup_append.mp nd).2.2
  rw [Phase.ids_eq] at nd
  obtain ⟨x,rest⟩ := List.nodup_cons.mp nd
  obtain ⟨i,rest⟩ := List.nodup_cons.mp rest
  obtain ⟨j,_⟩ := List.nodup_cons.mp rest
  have lines (d : Line) (m : d ∈ z.lo.line ∨ d ∈ z.hi.line) :
      h.lookup d.addr = some (lineRow d) := by
    have mem := Phase.aux_line m
    have off : d.addr ∉ z.storage := by
      intro hit
      exact dis d.addr (by rcases m with m|m <;> simp [show _ = some d from m])
        _ (Finset.mem_toList.mpr (Finmap.mem_keys.mpr hit)) rfl
    rw [outside _ (fun e => x (e.symm ▸ .tail _ (.tail _ mem)))
      (fun e => i (e.symm ▸ .tail _ mem)) (fun e => j (e.symm ▸ mem)) off]
    exact site.lines d m
  have lo : h.lookup z.lo.addr = some (boundRow z.lo) := by
    rw [eq,Finmap.lookup_insert_of_ne _ left.symm,Finmap.lookup_insert_of_ne _ diff,Finmap.lookup_insert]
  have hi : h.lookup z.hi.addr = some (boundRow z.hi) := by
    rw [eq,Finmap.lookup_insert_of_ne _ right.symm,Finmap.lookup_insert]
  obtain ⟨cuts,part⟩ := cutHeap_split (p:=a) (w:=b) site.plain (z:=y) rfl simple
    (by rw [eq];exact Finmap.lookup_insert _) lo hi lines
  refine ⟨cuts,part,?_,?_⟩
  · intro k m hit
    apply data.split.sep _ m
    rw [eq] at hit
    obtain ⟨_,hd⟩ := data.detached.lo
    obtain ⟨_,hd'⟩ := data.detached.hi
    simp only [Finmap.mem_insert] at hit
    rcases hit with rfl|rfl|rfl|m
    · exact Finmap.mem_of_lookup_eq_some data.head
    · exact Finmap.mem_of_lookup_eq_some hd'
    · exact Finmap.mem_of_lookup_eq_some hd
    exact m
  intro k m
  simp only [SiteData.ids,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,
    Finset.mem_toList,Finmap.mem_keys,not_or] at m
  exact outside _ (Ne.symm m.1.1.1.1.1) (Ne.symm m.1.1.1.1.2.1) (Ne.symm m.1.1.1.1.2.2) m.2

end Walk
end DCH.Unified.Merger.DisjointCoreTwoPhase
