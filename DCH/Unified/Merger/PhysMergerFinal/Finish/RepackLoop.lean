module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.RepackStep
import Mathlib.Tactic

/-! Scan the replacement interval only. A mark outside that interval is already correctly compressed. -/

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

def scan : Code := repeatWhileNeq 2 10 6 (tick.toRoutine 6)

theorem scan_runs (a : Rows x root h) (lane : x.lane d = pre ++ (vs ++ tail))
    (mask : Packed D h s.heap) (safe : sound x D)
    (complete : ∀ i, Deep x i → D i ∨ i ∈ vs.map Loc.addr)
    (start : At x s pre (vs++tail) (front (tail.map Loc.addr))) :
    ∃ t, scan.Runs s t (26*vs.length+1) s.size ∧ Compressed x h t.heap ∧ Into s t := by
  induction vs generalizing pre s D with
  | nil =>
    have stop : s.reg 2 = s.reg 10 := start.1.trans start.2.1.symm
    exact ⟨s,whileNeq_done stop,mask.change (fun i _ =>
      ⟨safe i,fun m => (complete _ m).resolve_right (by simp)⟩),rfl,rfl⟩
  | cons v vs ih =>
    obtain ⟨t,go,next_,after_,kept⟩ := tick_runs a (v:=v) (tail:=vs++tail) lane mask safe start
    have left (i) (m : Deep x i) : stepMask x D v i ∨ i ∈ vs.map Loc.addr := by
      rcases complete i m with old|hit
      · exact .inl (.inl old)
      rcases List.mem_cons.mp hit with e|e
      · exact .inl (.inr ⟨e,m⟩)
      exact .inr e
    obtain ⟨u,rest,pack,out⟩ := ih (pre:=pre++[v]) (by simp [lane]) next_ (safe.step v)
      left after_
    have ne : s.reg 2 ≠ s.reg 10 := by
      have unique := a.lane d
      rw [lane,List.map_append,List.cons_append,List.map_cons,List.map_append] at unique
      have off := (List.nodup_cons.mp (List.nodup_append.mp unique).2.1).1
      rw [show s.reg 2 = .ptr v.addr from start.1,start.2.1]
      cases tail with
      | nil => simp [front]
      | cons r tail =>
        intro e
        have same : v.addr = r.addr := Word.ptr.inj e
        exact off (List.mem_append_right _ (by simp [same]))
    exact ⟨u,(whileNeq_step ne go rest).mono (by simp;omega) (by simpa using go.output_size),
      pack,out.1.trans kept.1,out.2.trans kept.2⟩

end Repack

end DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
