module
public import DCH.Unified.Merger.PhysMergerFinal.CrossingSeek
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Name Split)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical

namespace FindCrossing
open Candidate (openCode closedCode)

private theorem away (i : Fin 32) (hi : 8 ≤ i.val) (j) : slots j ≠ high i := by
  apply Fusion.slots_ne
  change j.val ≠ i.val
  omega

theorem seek_runs {zs : List SiteData} {z : SiteData} {b : Bool} {s : State}
    {vs : List Loc} {phi : ℕ} {o : Heap}
    (work : Worklist s.heap zs) (head : bankRegs s 0 = front (zs.map SiteData.addr))
    (small : zs.length ≤ 24) (first : First b zs z) (tree : Padded s vs phi o) :
    ∃ y, (seekCrossing b).Runs s y 408 s.size ∧ y.heap = s.heap ∧
      bankRegs y 0 = .ptr z.addr ∧ bankRegs y 1 = bankRegs s 1 ∧
      bankRegs y 2 = bankRegs s 2 ∧ Padded y vs phi o ∧
      ∀ i : Fin 32, 8 ≤ i.val → bankRegs y i = bankRegs s i := by
  obtain ⟨v,go,hp,k,c,ptr⟩ := runs (s:=RegisterMap.gather slots s) work head small first
  have run := RegisterMap.runs _ slots s.reg go
  rw [RegisterMap.store_gather] at run
  let y := RegisterMap.store slots s.reg v
  have highKeep (i : Fin 32) (hi : 8 ≤ i.val) : bankRegs y i = bankRegs s i :=
    RegisterMap.outside slots s.reg v.reg (away i hi)
  have lowKeep (i : Fin 32) : (low y).reg i = (low s).reg i :=
    RegisterMap.outside slots s.reg v.reg (i:=port i) (fun _ => (Fusion.separate _ _).symm)
  have atSlot (i : Fin 8) : y.reg (slots i) = v.reg i := RegisterMap.inside ..
  refine ⟨y,run,hp,(atSlot 0).trans ptr,(atSlot 1).trans k,(atSlot 2).trans c,?_,highKeep⟩
  unfold Padded
  rw [lowKeep,lowKeep,lowKeep,highKeep 16 (by decide),highKeep 17 (by decide),
    highKeep 18 (by decide),highKeep 19 (by decide)]
  exact tree

theorem of_flags {z : SiteData} {b : Bool} (kind : z.lo.kind = .equality)
    (flags : Handoff.flags z = (.scalar (closedCode (!b)),.scalar (openCode (!b)))) :
    Matches b z := by
  refine ⟨kind,?_⟩
  cases cl : z.closed
  · left
    rw [SiteData.flags,cl]
    exact congrArg Prod.snd flags
  right
  rw [SiteData.flags,cl]
  exact congrArg Prod.fst flags

theorem polarity {z : SiteData} {b : Bool} (hit : Matches b z) : z.polarity = !b := by
  have color {x : SiteData} (same : z.flags = x.flags) : z.polarity = x.polarity := by
    have p := congrArg (fun u => DisjointCoreWindow.Cursor.opposite u DisjointCoreWindow.Cursor.evens) same
    simp only [DisjointCoreWindow.Cursor.opposite_flags] at p
    simpa using p
  rcases hit.2 with open_|closed
  · exact color (x:={z with polarity := !b,closed := false,leftUsed := false,rightUsed := false}) open_
  exact color (x:={z with polarity := !b,closed := true,leftUsed := false,rightUsed := false}) closed

end FindCrossing

variable {r : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {s out : Memory}
  {w : Work r I J K G u b flip p xs h f s out} {t : CursorMem}

theorem Work.first_stationary (w : Work r I J K G u b flip p xs h f s out)
    {z : SiteData} (first : FindCrossing.First b w.sites z) :
    z ∈ stream false w.hist ∧ z.lo.kind = .equality := by
  obtain ⟨l,r,eq,hit,_⟩ := first
  have mem : z ∈ w.sites := by rw [eq];simp
  refine ⟨?_,hit.1⟩
  rcases List.mem_append.mp ((collect w.hist).subset mem) with yes|no
  · exact yes
  obtain ⟨_,e,_,_,_,_,_,order,_⟩ := w.ordered.exists
  rw [order.reverse] at no
  obtain ⟨q,mq,rfl⟩ := List.mem_map.mp no
  have side : q.polarity = b := (e.toSlab.archive mq).2.2
  have diff := FindCrossing.polarity hit
  exact ((Bool.not_eq_self b).mp (diff.symm.trans side)).elim

theorem Enclosed.seekCrossing_runs (a : Enclosed w t)
    (hit : ∃ z ∈ stream false w.hist, z.lo.kind = .equality) :
    ∃ y z, (seekCrossing b).Runs (crossingBank w t) y 408 (crossingBank w t).size ∧
      y.heap = (copied t w.a.pivot).heap ∧ z ∈ stream false w.hist ∧ z.lo.kind = .equality ∧
      bankRegs y 0 = .ptr z.addr ∧ bankRegs y 1 = .ptr w.a.pivot.cache ∧
      bankRegs y 2 = .ptr (copyAddr t) ∧ Padded y (frontSource w.post).patch.rows w.q w.o ∧
      ∀ i : Fin 32, 8 ≤ i.val → bankRegs y i = bankRegs (crossingBank w t) i := by
  obtain ⟨site,mem,kind⟩ := hit
  have chosen : ∃ z ∈ w.sites, FindCrossing.Matches b z :=
    ⟨site,(collect w.hist).symm.subset (List.mem_append_left _ mem),
      FindCrossing.of_flags kind (a.stationary mem).flags⟩
  obtain ⟨z,first⟩ := FindCrossing.first_exists chosen
  obtain ⟨mz,low⟩ := w.first_stationary first
  have work := Fusion.Worklist_mono a.writes.queue (copied_contains t w.a.pivot)
  have head : bankRegs (crossingBank w t) 0 = front w.addresses := by
    simp (disch := first | apply Fusion.slots_ne;decide)
      only [crossingBank,bankRegs,Fusion.reg_saved,Store.put,high,Function.update_self,
        Function.update_of_ne]
  obtain ⟨y,go,hp,ptr,k,c,tree,keep⟩ := FindCrossing.seek_runs work head w.small first
    (w.crossing_tree t)
  obtain ⟨key,copy,_⟩ := w.crossing_args t
  exact ⟨y,z,go,hp,mz,low,ptr,k.trans key,c.trans copy,tree,keep⟩

theorem Work.singleton_hit (w : Work r (single p) ⟨[],[]⟩ ∅ ∅ u true false p [] h f s out) :
    ∃ z ∈ stream false w.hist, z.lo.kind = .equality := by
  obtain ⟨_,z,mem,_,low,_⟩ := w.singleton_lost.exists
  exact ⟨z,mem,low.1⟩

end DCH.Unified.Merger.PhysMergerFinal.Start
