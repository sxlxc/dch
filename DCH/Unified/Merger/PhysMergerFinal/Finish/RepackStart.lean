module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.RepackLoop
import Mathlib.Tactic

/-! Read the untouched neighbors on either side and initialize the local packing scan. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreCreate DisjointCoreWindow SpineCore
open TieBookWrapper (Heap Row Split Mem Code Micro Name)
open FingerTree24Mut (Step)
open PerturbCmp Filter
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {h g f : Heap} {root i j : ℕ} {d : Bool} {l r v : Loc} {vs : List Loc}
  {s : Mem} {c : Cut} {x : Data} {pre tail xs ys : List Loc} {row : Row}
  {I : Inputs} {K : Finset Point} {u : Name} {enc : Bool}

variable {D : ℕ → Prop} {q p w : Word}


namespace Repack

theorem previous (lay : HistoricalLayout x root I K u h)
    (span : x.lane d = pre ++ v::tail) :
    ∃ row, h.lookup v.addr = some row ∧ row 3 = optPtr (pre.map Loc.addr).getLast? := by
  obtain ⟨_,_,_,live,ov⟩ := lay.physical
  have lt : pre.length < (x.lane d).length := by simp [span]
  have eq : (x.lane d)[pre.length] = v := by simp [span]
  obtain ⟨_,_,_,_,_,_,lk⟩ := (live.graph.lanes d).cells _ lt
  rw [eq] at lk
  have m : v ∈ x.all := inAll (b:=d) (by simp [span])
  refine ⟨_,Extract.loc_read live ov m (live.placed.loc v (List.mem_toFinset.mpr m) _ lk),?_⟩
  change DisjointCore.prev ((x.lane d).map Loc.addr) pre.length = _
  rw [DisjointCore.prev,span,List.map_append]
  simp

def setup : Micro := .seqList [.read 10 1 10,.clear 6,.const 1 7,.read 2 3 5,
  .ifEq 5 6 .skip (.read 5 7 5)]

theorem behind (a : Rows x root h) (lane : x.lane d = pre ++ v::tail)
    (mask : Packed D h g) (safe : sound x D) :
    ∃ q, follows x pre q ∧
      (optPtr (pre.map Loc.addr).getLast? = .nil ∧ q = .nil ∨
        ∃ i row, optPtr (pre.map Loc.addr).getLast? = .ptr i ∧ g.lookup i = some row ∧ row 7 = q) := by
  cases pre using List.reverseRecOn with
  | nil => exact ⟨.nil,.inl rfl,.inl ⟨rfl,rfl⟩⟩
  | append_singleton xs l =>
    obtain ⟨_,rd,_,mark⟩ := a.cell d xs l (v::tail) (by simpa using lane)
    exact ⟨tag D l,next safe l xs,.inr ⟨_,_,by simp [optPtr],mask.read rd,read_mark mark⟩⟩

def localCode : Code := .seq 6 (setup.toRoutine 6) scan

theorem local_runs (lay : HistoricalLayout x root I K u h) (sp : Split g h f)
    (lane : x.lane d = pre ++ ((l::vs++[r]) ++ tail))
    (mask : Packed D g s.heap) (safe : sound x D)
    (complete : ∀ i, Deep x i → D i ∨ i ∈ (l::vs++[r]).map Loc.addr)
    (left : s.reg 2 = .ptr l.addr) (right : s.reg 10 = .ptr r.addr) :
    ∃ t, localCode.Runs s t (26*vs.length+70) s.size ∧ Compressed x g t.heap ∧ Into s t := by
  have rows := (bare lay).frame sp
  have first : x.lane d = pre ++ l::((vs++[r])++tail) := lane
  have last : x.lane d = (pre ++ l::vs) ++ r::tail := by simp [lane]
  obtain ⟨lrow,lk,prev⟩ := previous lay first
  obtain ⟨rrow,rd,following,_⟩ := rows.cell _ _ _ _ last
  have lrd := mask.read (sp.read lk)
  have rrd := mask.read rd
  have lprev : compress D l.addr lrow 3 = optPtr (pre.map Loc.addr).getLast? :=
    (compress_other (by decide)).trans prev
  have rnext : compress D r.addr rrow 1 = front (tail.map Loc.addr) :=
    (compress_other (by decide)).trans following
  obtain ⟨q,good,b⟩ := behind rows first mask safe
  let end_ := front (tail.map Loc.addr)
  let u := ((((s.put 10 end_).put 6 .nil).put 7 (.scalar 1)).put 5 q)
  have ev : setup.exec s = some u := by
    rcases b with ⟨e,rfl⟩|⟨_,row,e,read,key⟩
    · rw [e] at lprev
      simp +decide [setup,Step.seqList,Step.exec,left,right,lrd,rrd,rnext,
        lprev,u,end_,Store.put]
    rw [e] at lprev
    simp +decide [setup,Step.seqList,Step.exec,left,right,lrd,rrd,rnext,
      lprev,u,end_,Store.put,read,key]
  have one := (Step.sound setup 6 ev).1.mono (show setup.cost ≤ 14 by decide)
    (show s.size + setup.allocs ≤ s.size from le_rfl)
  have here : At x u pre ((l::vs++[r])++tail) end_ := by
    simp +decide [u,At,Ready,Store.put,left,good,front,optPtr]
  obtain ⟨_,more,done_,into⟩ := scan_runs rows lane (s:=u) mask safe complete here
  have keeps : Into s u := by simp +decide [u,Into,Store.put]
  exact ⟨_,(Routine.seq_runs 6 one more).mono (by simp;omega) (by simpa using one.output_size),
    done_,into.1.trans keeps.1,into.2.trans keeps.2⟩

end Repack

end DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
