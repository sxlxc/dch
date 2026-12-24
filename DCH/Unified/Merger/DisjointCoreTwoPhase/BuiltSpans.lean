module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.ArchiveRouting
public import DCH.Unified.Merger.DisjointCoreTwoPhase.TerminalFrame
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap)
open Engine Fusion
open scoped Classical

variable {side : Bool}

/-- The owned rows added to the borrowed frame by fusion. Endpoint
descriptors remain in the frame. Neither job header survives as scratch. -/
def Fusion.owned (xs : List SiteData) :=
  xs.flatMap fun z => z.addr :: z.storage.keys.toList

theorem Fusion.Made.domain {g h : Heap} {x y : Word} {js : List Job} {xs ys : List SiteData}
    (made : Made side g x y js h xs ys) (i : ℕ) :
    i ∈ h ↔ i ∈ g ∨ i ∈ owned xs ∨ i ∈ owned ys := by
  induction made with
  | nil => simp [owned]
  | cons _ _ ih =>
    rw [ih]
    simp only [layer,Finmap.mem_insert,Finmap.mem_union,owned,List.flatMap_cons,
      List.mem_append,List.mem_cons,Finset.mem_toList,Finmap.mem_keys]
    tauto

variable {s u : State} {d : WindowData} {J : Inputs} {G : Finset Point}
    {old r p k : ℕ} {a : Phase.Queue} {xs jobs kept : List SiteData} {f : Heap}

theorem phaseOne_to_packAll (input : OpenedFrame s d J G old xs)
    (first : PhaseResult s u xs a r p k) :
    saved u (arg 3) = front (a.done.map SiteData.addr) ∧ saved u (arg 9) = .nil ∧
    saved u (cell 31) = .nil ∧ saved u (Emit.source 2) = .nil :=
  ⟨first.visited.cursor input.initial,first.visited.zero input.zero,
   (first.visited.fixed _ (by decide) (by decide)).trans input.retained_nil,
   (first.visited.fixed _ (by decide) (by decide)).trans (input.emit_blank 2 (by decide))⟩

theorem packAll_to_fuseAll (side : Bool) {js : List Job} (out : TapeAt u a f js) :
    ∃ v zs ys work, (fuseAllRoutine side).Runs u v work (u.size + space js) ∧ Fused side v f js zs ys ∧
      Preserved u v ∧ work + archiveReserve zs + archiveReserve ys ≤ credit js + charges js + 9 := by
  obtain ⟨_,tape,part⟩ := out.rows
  obtain ⟨v,zs,ys,w,go,made,_,_,stop,list,chain,nil,bank,fee⟩ :=
    fuseAllRoutine_runs side tape part out.paths
  exact ⟨v,zs,ys,w,go,⟨made,stop,list,chain,nil⟩,bank,fee⟩

/-- Packing reads the incident links of each joined site. Its wrapper is
released before allocating the reverse record. Fusion consumes both job
headers, leaving precisely the retained headers and the two new forests. -/
theorem packAll_builds_spans (side : Bool)
    (rows : Mixed f s.heap (saved s (arg 3)) a.done jobs kept)
    (zero : saved s (arg 9) = .nil) (start : saved s (cell 31) = .nil) :
    ∃ t js g v zs ys work,
      packAllRoutine.Runs s t (110*a.done.length+3) s.size ∧ t.size = s.size ∧
      TapeAt t a g js ∧ jobs.reverse.Forall₂ Represents js ∧
      credit js + archiveReserve kept.reverse ≤ archiveReserve a.done ∧
      js.length + kept.length = a.done.length ∧
      (fuseAllRoutine side).Runs t v work (t.size + space js) ∧ Fused side v g js zs ys ∧
      Retained f .nil g (saved v (cell 31)) kept.reverse ∧
      (∀ i, i ∈ v.heap ↔ i ∈ f ∨ i ∈ kept.map SiteData.addr ∨ i ∈ owned zs ∨ i ∈ owned ys) ∧
      110*a.done.length+3+1+work + archiveReserve zs + archiveReserve ys +
        archiveReserve kept.reverse ≤ archiveReserve a.done + 110*a.done.length + charges js + 13 := by
  obtain ⟨t,js,g,go,sz,out,ret,rep,budget,count,_⟩ := packAll_handles_all rows zero start
  obtain ⟨v,zs,ys,w,run,built,bank,fee⟩ := packAll_to_fuseAll side out
  refine ⟨t,js,g,v,zs,ys,w,go,sz,out,rep,budget,count,run,built,?_,?_,by omega⟩
  · rw [bank _ (by unfold Protected;decide)]
    exact ret
  intro i
  rw [built.cells.domain,(ret.lookup i).1,List.map_reverse,List.mem_reverse]
  tauto

end DCH.Unified.Merger.DisjointCoreTwoPhase
