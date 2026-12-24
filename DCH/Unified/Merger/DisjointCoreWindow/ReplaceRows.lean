module
public import DCH.Unified.Merger.DisjointCoreWindow.PatchRun
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open FingerTree24Mut (Step)
open InitLane (Wide)
open scoped Classical

open DisjointCoreFront (bank)
def chooseSide : Routine 35 10 :=
  ifEq 3 4 ((buildPatch false false).bank 19) ((buildPatch true false).bank 19)
def replaceRows : Routine 35 10 :=
  .seq 8 (dropFour.toRoutine 8) (.seq 8 chooseSide PatchIndex.finish)

structure Replaced (D : Directory) (xs : List Point) (a : Anchors) (u : IncidentRec)
    (h f : Heap) (s t : Wide) : Prop where
  ports : SavedPorts a s t
  built : ∃ v, PatchRows D a.pivot.side false xs (stripped a u h ∪ f)
    (v.base (R:=16) (K:=19)) ∧ PatchIndex.Result v t a.pivot.side false xs ∧
    IndexedPatch (v.base (R:=16) (K:=19)) (t.base (R:=16) (K:=19)) a.pivot.side xs
      (stripped a u h ∪ f)
  size : t.size + 4 = s.size + 4 * xs.length

variable {s t : Wide} {a : Anchors} {u : IncidentRec} {h f : Heap}
  {D : Directory} {xs : List Point}

theorem chooseSide_runs {b : Bool} (side : s.reg 3 = TieBookWrapper.bit b)
    (zero : s.reg 4 = .scalar 0) (input : Ready D xs false (s.base (R:=16) (K:=19))) :
    ∃ t, chooseSide.Runs s t (87*xs.length+27) (s.size+3*xs.length+1) ∧
      PatchRows D b false xs s.heap (t.base (R:=16) (K:=19)) ∧ bank t = bank s := by
  obtain ⟨v,run,rows⟩ := buildPatch_runs b input
  have call := (buildPatch b false).bank_runs (bank s) run
  unfold DisjointCoreFront.bank at call
  rw [Store.extend_base] at call
  refine ⟨v.extend (bank s),?_,by rw [Store.base_extend];exact rows,?_⟩
  · cases b
    · exact (ifEq_true (side.trans zero.symm) call).mono (by omega)
        (max_le (by change s.size ≤ s.size + _ + _;omega) le_rfl)
    have ne : s.reg 3 ≠ s.reg 4 := by simp [side,zero,TieBookWrapper.bit]
    exact (ifEq_false ne call).mono (by omega) (max_le (by change s.size ≤ s.size + _ + _;omega) le_rfl)
  funext i
  simp [DisjointCoreFront.bank,Store.extra,Store.extend]

theorem replaceRows_runs (rd : PivotRows a u h) (sp : Split s.heap h f)
    (node : s.reg 16 = .ptr a.pivot.node) (input : Supplied D f (s.reg 30) false xs) :
    ∃ t, replaceRows.Runs s t (96*xs.length+66) (s.size+4*xs.length) ∧
      Replaced D xs a u h f s t := by
  obtain ⟨m,first,cut,ports,head,side,zero⟩ := dropFour_runs rd sp node
  obtain ⟨ids,pkt,dir⟩ := input rfl
  have sub : SymbolicCreate.HeapSub f m.heap := by
    intro i r lk
    rw [cut.eq];exact TieBookWrapper.rightRead cut.sep lk
  rw [← head] at pkt
  have ready : Ready D xs false (m.base (R:=16) (K:=19)) :=
    ⟨ids,InitLane.packet_keep sub pkt,InitLane.dir_keep sub dir⟩
  obtain ⟨v,build,rows,keep⟩ := chooseSide_runs side zero ready
  obtain ⟨t,last,result,idx⟩ := index_finish rows
  have sz : m.size + 4 = s.size := by
    rw [Store.size,Store.size,sp.size,cut.size];have := stripped_size rd;omega
  have vt : v.size = m.size + 3*xs.length := rows.size
  obtain ⟨ys,book,pts,_⟩ := result.index.records
  have len : ys.length = xs.length := by simpa [packet] using congrArg List.length pts
  have tt : t.size = v.size + ys.length := book.size
  have same (j : Fin 35) (l : 16 ≤ j.val) (r : j.val < 34) : t.reg j = m.reg j := by
    let i : Fin 19 := ⟨j.val-16,by omega⟩
    have eq : Fin.natAdd 16 i = j := Fin.ext (Nat.add_sub_of_le l)
    rw [← eq];exact (result.keep i (by dsimp [i];omega)).trans (congrFun keep i)
  rw [cut.eq] at rows idx
  refine ⟨t,(Routine.seq_runs 8 first (Routine.seq_runs 8 build last)).mono
    (by omega) (by omega),?_,⟨v,rows,result,idx⟩,by omega⟩
  exact ⟨(same 20 (by decide) (by decide)).trans ports.pre,
    (same 21 (by decide) (by decide)).trans ports.post,
    (same 22 (by decide) (by decide)).trans ports.lo,
    (same 23 (by decide) (by decide)).trans ports.hi,
    fun j l p r => (same j l r).trans (ports.other j l p r)⟩

end DCH.Unified.Merger.DisjointCoreWindow
