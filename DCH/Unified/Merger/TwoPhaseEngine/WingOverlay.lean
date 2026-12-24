module
public import DCH.Unified.Merger.TwoPhaseEngine.WingEdges
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split Name)
open DCH.JoinDelete.Physical (Directory)
open PerturbCmp PhysMergerStep Historical Overlay Filter
open scoped Classical


open ColumnRay SymbolicApply Set SpineCore DisjointCoreCreate.Bridge
namespace Wing
variable {x : Data} {d east : Bool} {J : Inputs} {τ : Params} {r : ℕ}
  {base g h : Heap} {tab : IncidentTable} {a b : Point} {p q : Loc} {c : Cut}
local notation "U" => List.toFinset (Inputs.side J d)
local notation "F" => Data.family x τ d

theorem cache_fields (live : LiveGraph x r base g tab) (ov : SpineOverlay x g h)
    (m : p ∈ x.lane d) :
    TaggedPointRow h p.cache p.point ∧ ∃ row, h.lookup p.cache = some row ∧ row 6 = .ptr p.addr := by
  obtain ⟨row,lk,fields⟩ := ov.rows _ _ (live.placed.cache p (List.mem_toFinset.mpr (inAll m)))
  have hold (j : Fin 10) (lt : j.val < 6) := (fields j).resolve_right fun e => lt.not_ge e.1
  exact ⟨⟨_,lk,hold 0 (by decide),hold 1 (by decide),hold 2 (by decide)⟩,
    _,lk,(fields 6).resolve_right (by rintro ⟨_,bad,_⟩;cases bad)⟩

theorem ordinary_hop (live : LiveGraph x r base g tab) (ov : SpineOverlay x g h)
    (pair : Consecutive (x.lane d) p q) (ep : p.shortcut = none) (eq : q.shortcut = none) :
    Hop h true p q ∧ Hop h false q p := by
  obtain ⟨⟨_,lk,next⟩,_,rd,prev⟩ := DisjointCoreCreate.Back.link (live.graph.lanes d) pair
  have mp := inAll pair.mem.1
  have mq := inAll pair.mem.2
  have pl := Extract.loc_read live ov mp (live.placed.loc _ (List.mem_toFinset.mpr mp) _ lk)
  have ql := Extract.loc_read live ov mq (live.placed.loc _ (List.mem_toFinset.mpr mq) _ rd)
  obtain ⟨_,cp,pa⟩ := (cache_fields live ov pair.mem.1).2
  obtain ⟨_,cq,qa⟩ := (cache_fields live ov pair.mem.2).2
  obtain ⟨_,rl,pc,_,po⟩ := (Extract.vertex live ov mp).loc
  obtain ⟨_,rr,qc,_,qo⟩ := (Extract.vertex live ov mq).loc
  rw [ep] at po
  rw [eq] at qo
  exact ⟨⟨_,_,_,_,cp,pa,pl,next,rr,.inl ⟨qo,qc⟩⟩,⟨_,_,_,_,cq,qa,ql,prev,rl,.inl ⟨po,pc⟩⟩⟩

theorem jump (live : LiveGraph x r base g tab) (ov : SpineOverlay x g h)
    (dir : Direction τ J x d) (legal : J.Legal) (chords : Chords x d)
    (mc : c ∈ x.cuts d) (mp : p ∈ x.lane d) (eq : p.point = (tip east c).point)
    (out : ∀ row, h.lookup c.addr = some row → row (target east) = .ptr q.cache) :
    Hop h east p q := by
  obtain ⟨w,adj,hit⟩ := tip_adjacent live.graph dir legal chords mc east mp eq
  have mw := adjacent_mem live.graph mp adj
  have sp : Split g g ∅ := ⟨by simp,fun _ _ m => Finmap.notMem_empty m⟩
  obtain ⟨_,rd,_,_,nxt⟩ := adjacent_row live sp mp east
  obtain ⟨_,lk,_,cut,_⟩ := adjacent_row live sp mw east
  obtain ⟨_,cache,addr⟩ := (cache_fields live ov mp).2
  obtain ⟨_,_,_,row,read,_⟩ := ov.endpoints d c mc
  rw [show adjacentLoc x east p = some w from adj] at nxt
  rw [show linkedCut x w = some c from hit] at cut
  exact ⟨_,_,_,_,cache,addr,Extract.loc_read live ov (inAll mp) rd,nxt,
    Extract.loc_read live ov (inAll mw) lk,.inr ⟨_,_,cut,read,out row read⟩⟩

end Wing

end DCH.Unified.Merger.TwoPhaseEngine
