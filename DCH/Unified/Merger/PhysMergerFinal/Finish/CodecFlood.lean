module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecBlank
import Mathlib.Tactic

/-! Deep packet cells need a single scalar mark and no orientation tests. -/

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

open DisjointCoreFront SpineFront CutList
variable {b flip : Bool} {a : Anchors} {J : Inputs} {G : Finset Point}
  {lo hi : Loc} {pkt : List Point} {y : Data} {τ : Params}

open ArchivePath TaggedLane
variable {start : State} {owner : TaggedPoint → Word}

def Flooding (h : Heap) (vs : List Loc) :=
  ∀ pre v tail, vs = pre ++ v::tail → ∃ row,
    h.lookup v.node = some row ∧ row 4 = TaggedLane.after tail ∧
      row 7 = .ptr v.addr ∧ v.addr ∈ h

def floodStep : Step 124 10 :=
  .seqList [.read 3 7 5,.write 5 7 6,.read 3 4 3]

def floodLoop : Routine 124 10 := repeatWhileNeq 3 0 8 (floodStep.toRoutine 8)

theorem floodLoop_runs (nd : (vs.flatMap CutList.pair).Nodup) (rows : Flooding start.heap vs)
    (cur : start.reg 3 = TaggedLane.after vs) (nil : start.reg 0 = .nil)
    (one : start.reg 6 = .scalar 1) :
    ∃ t, floodLoop.Runs start t (8*vs.length+1) start.size ∧
      Committed start.heap t.heap (fun _ => .scalar 1) vs ∧
      ∀ i, i ≠ 3 → i ≠ 5 → t.reg i = start.reg i := by
  induction vs generalizing start with
  | nil => exact ⟨start,whileNeq_done (cur.trans nil.symm),⟨rfl,by simp,by simp,fun _ _ => rfl⟩,
      fun _ _ _ => rfl⟩
  | cons v vs ih =>
    have pos : start.reg 3 = .ptr v.node := cur
    have diff : start.reg 3 ≠ start.reg 0 := by simp [pos,nil]
    rw [List.flatMap_cons] at nd
    obtain ⟨head,tail,sep⟩ := List.nodup_append.mp nd
    have ne : v.node ≠ v.addr := by simpa [CutList.pair] using head
    obtain ⟨node,read,next,ptr,live⟩ := rows [] v vs rfl
    obtain ⟨loc,lk⟩ := Finmap.mem_iff.mp live
    let y : State := ⟨((start.put 5 (.ptr v.addr)).put 3 (node 4)).reg,
      start.heap.insert v.addr (Function.update loc 7 (.scalar 1))⟩
    have ev : floodStep.exec start = some y := by
      simp +decide [floodStep,Step.seqList,Step.exec,Store.put,y,pos,one,read,ptr,lk,
        Finmap.lookup_insert_of_ne _ ne]
    have go := (Step.sound _ 8 ev).1
    have save (i : Port) (m : i ≠ 3) (n : i ≠ 5) : y.reg i = start.reg i := by
      simp [y,Store.put,m,n]
    have ks : y.heap.keys = start.heap.keys := by
      simp only [y,keys_insert_eq,Finset.insert_eq_of_mem (Finmap.mem_keys.mpr live)]
    have sz : y.size = start.size := congrArg Finset.card ks
    have away (i) (off : i ≠ v.addr) : y.heap.lookup i = start.heap.lookup i :=
      Finmap.lookup_insert_of_ne _ off
    have both (w) (m : w ∈ vs) : w.node ≠ v.addr ∧ w.addr ≠ v.addr :=
      ⟨fun e => sep _ (by simp [CutList.pair] : v.addr ∈ CutList.pair v) _
        (List.mem_flatMap.mpr ⟨w,m,by simp [CutList.pair]⟩) e.symm,
       fun e => sep _ (by simp [CutList.pair] : v.addr ∈ CutList.pair v) _
        (List.mem_flatMap.mpr ⟨w,m,by simp [CutList.pair]⟩) e.symm⟩
    have more : Flooding y.heap vs := by
      intro l w r eq
      obtain ⟨_,a,b,c,d⟩ := rows (v::l) w r (by rw [eq];rfl)
      exact ⟨_,(away _ (both w (by simp [eq])).1).trans a,b,c,
        Finmap.mem_keys.mp (ks.symm ▸ Finmap.mem_keys.mpr d)⟩
    obtain ⟨t,run,out,keep⟩ := ih (start:=y) tail more (by simpa [y,Store.put] using next)
      ((save 0 (by decide) (by decide)).trans nil)
      ((save 6 (by decide) (by decide)).trans one)
    have off (i) (m : i ∈ CutList.pair v) : t.heap.lookup i = y.heap.lookup i := by
      apply out.away
      intro hit
      obtain ⟨w,mw,rfl⟩ := List.mem_map.mp hit
      exact sep _ m _ (List.mem_flatMap.mpr ⟨w,mw,by simp [CutList.pair]⟩) rfl
    refine ⟨t,(whileNeq_step diff go run).mono (by simp [floodStep,Step.cost,Step.seqList];omega)
      (by simp [show floodStep.allocs = 0 by decide,sz]),
      ⟨out.keys.trans ks,?_,?_,?_⟩,fun i a b => (keep i a b).trans (save i a b)⟩
    · intro w m
      rcases List.mem_cons.mp m with rfl|hit
      · exact (off _ (by simp [CutList.pair])).trans (away _ ne)
      exact (out.nodes w hit).trans (away _ (both w hit).1)
    · intro w m
      rcases List.mem_cons.mp m with rfl|hit
      · exact ⟨loc,lk,(off _ (by simp [CutList.pair])).trans (Finmap.lookup_insert _)⟩
      obtain ⟨r,rd,wr⟩ := out.locs w hit
      exact ⟨r,(away _ (both w hit).2).symm.trans rd,wr⟩
    intro i m
    rw [List.map_cons,List.mem_cons,not_or] at m
    exact (out.away _ m.2).trans (away _ m.1)

end DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
