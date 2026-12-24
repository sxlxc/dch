module
public import DCH.Unified.Merger.TwoPhaseEngine.StampOrder
import DCH.Machine.Call
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split)
open PerturbCmp PhysMergerStep Historical Overlay Filter
open scoped Classical

variable {n : ℕ} {I J : Inputs} {K G : Finset Point} {b flip : Bool}
  {p : Point} {xs : List Point} {f : Heap} {τ : Params}
  {scan : StageSource n I J K G b flip p xs f} {e : EngineInput τ scan}
  {v : Opening.Mem} {y : State} {hist : List (Bool × SiteData)}
  {m : ℕ} {gone : Finset ℕ} {line : Line} {work peak : ℕ}
  {site : SiteData} {o h out : Heap} {l r : Word}

open SideQueue Opening DCH.Unified.JoinDelete

private theorem line_outside (rd : e.state.heap.lookup line.addr = some (lineRow line)) :
    line.addr ∉ e.sites.flatMap DisjointCoreWindow.Cursor.keys := by
  intro hit
  obtain ⟨z,mz,addr⟩ := List.mem_flatMap.mp hit
  obtain ⟨_,_,_,_,_,_,_,head,lo,hi⟩ := reverse_available e.queue z mz
  simp only [DisjointCoreWindow.Cursor.keys,List.mem_cons,List.not_mem_nil,or_false] at addr
  rcases addr with eq|eq|eq
  · rw [eq,head] at rd
    have diff := congrFun (Option.some.inj rd) 6
    change Word.scalar _ = Word.nil at diff
    contradiction
  · rw [eq,lo] at rd
    have diff := congrFun (Option.some.inj rd) 0
    change Word.scalar _ = Word.ptr _ at diff
    contradiction
  rw [eq,hi] at rd
  have diff := congrFun (Option.some.inj rd) 0
  change Word.scalar _ = Word.ptr _ at diff
  contradiction

/-- Recover preservation of surviving lines from the actual call. The
side routing writes only headers. The opening can also update bounds and
free storage rows, but never writes a surviving line. -/
theorem EngineInput.openStationary_lines (e : EngineInput τ scan)
    (run : ReleasesAll (openStationary b) (routeStart e) v work peak gone)
    (rd : e.state.heap.lookup line.addr = some (lineRow line)) (live : line.addr ∈ v.heap) :
    v.heap.lookup line.addr = some (lineRow line) := by
  obtain ⟨u,first,log,heads,queues,_⟩ := e.route
  obtain ⟨q,act,hp,ready,_⟩ := activate_runs_preserving_extra heads (!b)
  have input : Queue q.heap (!b) (side e.sites (!b)) := hp.symm ▸ queues _
  have small : (side e.sites (!b)).length ≤ 32 := by
    rw [side,List.length_map]
    apply (List.length_filter_le _ _).trans
    simpa [Slab.sites] using e.small.trans (show 24 ≤ 32 by decide)
  let w := q.put (Handoff.cell 8) (q.reg (win (SideQueue.head b)))
  have save := rCopy_runs q (win (SideQueue.head b)) (Handoff.cell 8)
  have zero : w.reg (Handoff.cell 9) = .nil :=
    (Function.update_of_ne (mt Handoff.cells.mp (by decide : (9 : Fin 35) ≠ 8)) ..).trans ready.ready.zero
  have ptr : w.reg (win 0) = Opening.first (side e.sites (!b)) :=
    by simp only [w,Store.put,Function.update_of_ne (Handoff.apart (i:=0) (by decide) 8)];exact ready.current
  obtain ⟨t,_,_,_,loop,_,_,eff⟩ := loop_runs (s:=w) input small zero ptr
  have actual : (openStationary b).Runs (routeStart e) t _ _ :=
    Routine.seq_runs (win 8) first (Routine.seq_runs (win 8) act (Routine.seq_runs (win 8) save loop))
  obtain ⟨_,eq,call,_⟩ := actual.call
  obtain ⟨_,_,other,_⟩ := run
  have same : t = v := eq.symm.trans (congrArg (openStationary b).memory (call.unique other).1)
  rw [same] at eff
  rw [←Finmap.mem_keys,eff.domain,Finset.mem_sdiff] at live
  have off := line_outside (e:=e) rd
  rw [eff.fixed line.addr (fun hit => off (SideQueue.subkeys hit)) live.2]
  change q.heap.lookup _ = _
  rw [hp,log.away]
  · exact rd
  intro hit
  obtain ⟨z,mz,eq⟩ := List.mem_map.mp hit
  exact off (List.mem_flatMap.mpr ⟨z,mz,by rw [←eq];exact List.mem_cons_self⟩)

theorem OpenOrder.stamped_lines (order : OpenOrder e v y hist m gone)
    (run : ReleasesAll (openStationary b) (routeStart e) v work peak gone)
    (sp : Split h o y.heap) (log : Stamped h out ((hist.map Prod.snd).map SiteData.addr) l r)
    (mem : site ∈ stream false hist) (hit : line ∈ site.lo.line ∨ line ∈ site.hi.line) :
    out.lookup line.addr = some (lineRow line) := by
  obtain ⟨_,batch⟩ := order.opened
  obtain ⟨_,old,_,_,_,_,ch,_⟩ := batch.source mem
  obtain ⟨z,mz,rfl⟩ := List.mem_map.mp old
  have src := (e.live z ((collect e.rows).symm.subset (List.mem_append_left _ mz))).2
  have rd : e.state.heap.lookup line.addr = some (lineRow line) := by
    rw [ch.bounds.1,ch.bounds.2] at hit
    rcases hit with lo|hi
    · exact (src.lo.2.2 _ lo).2.2.1
    exact (src.hi.2.2 _ hi).2.2.1
  have off : line.addr ∉ e.ids := by
    intro collision
    obtain ⟨z,mz,eq⟩ := List.mem_map.mp collision
    exact line_outside (e:=e) rd (List.mem_flatMap.mpr ⟨z,mz,by rw [←eq];exact List.mem_cons_self⟩)
  have live : line.addr ∈ v.heap := by
    obtain ⟨g,part,keys,_⟩ := order.frame
    rw [←Finmap.mem_keys,←order.order.keys,part.eq,Finmap.keys_union,keys]
    refine Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_flatMap.mpr
      ⟨site,(collect hist).symm.subset (List.mem_append_left _ mem),?_⟩))
    rcases hit with lo|hi
    · simp [SiteData.ids,show site.lo.line = some line from lo]
    simp [SiteData.ids,show site.hi.line = some line from hi]
  rw [order.ids] at log
  rw [log.away _ off]
  exact (swapSplit sp).read ((order.order.away _ off).trans (e.openStationary_lines run rd live))

end DCH.Unified.Merger.TwoPhaseEngine
