module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecFlood
import Mathlib.Tactic

/-! A scalar packet is the compression of any assignment of logical owners. -/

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

theorem realize (owner : TaggedPoint → Word)
    (nd : (vs.flatMap CutList.pair).Nodup) (live : ∀ v ∈ vs, v.addr ∈ h) :
    ∃ g, Committed h g owner vs := by
  induction vs with
  | nil => exact ⟨h,rfl,by simp,by simp,fun _ _ => rfl⟩
  | cons v vs ih =>
    obtain ⟨loc,lk⟩ := Finmap.mem_iff.mp (live _ List.mem_cons_self)
    have sep := pair_apart nd
    rw [List.flatMap_cons] at nd
    obtain ⟨_,tail,off⟩ := List.nodup_append.mp nd
    obtain ⟨g,out⟩ := ih tail (fun _ m => live _ (.tail _ m))
    refine ⟨g.insert v.addr (Function.update loc 7 (owner v.point)),?_,?_,?_,?_⟩
    · simp only [keys_insert_eq,out.keys,Finset.insert_eq_of_mem
        (Finmap.mem_keys.mpr (live _ List.mem_cons_self))]
    · intro w m
      have ne : w.node ≠ v.addr := fun eq => sep (List.mem_map_of_mem m) (by simp [eq])
      rw [Finmap.lookup_insert_of_ne _ ne]
      rcases List.mem_cons.mp m with rfl|hit
      · apply out.away
        intro bad
        exact sep (List.mem_map_of_mem m) (List.mem_cons_of_mem _ bad)
      exact out.nodes _ hit
    · intro w m
      rcases List.mem_cons.mp m with rfl|hit
      · exact ⟨_,lk,Finmap.lookup_insert _⟩
      have ne : w.addr ≠ v.addr := fun eq => off _ (by simp [CutList.pair] : v.addr ∈ CutList.pair v)
        _ (List.mem_flatMap.mpr ⟨w,hit,by simp [CutList.pair]⟩) eq.symm
      rw [Finmap.lookup_insert_of_ne _ ne]
      exact out.locs w hit
    intro i m
    rw [List.map_cons,List.mem_cons,not_or] at m
    rw [Finmap.lookup_insert_of_ne _ m.1,out.away _ m.2]

theorem realized {c : Heap} (logical : Committed h g owner vs)
    (actual : Committed h c (fun _ => .scalar 1) vs) :
    Packed (fun i => i ∈ vs.map Loc.addr) g c := by
  refine ⟨fun i => ?_⟩
  by_cases m : i ∈ vs.map Loc.addr
  · obtain ⟨v,mv,rfl⟩ := List.mem_map.mp m
    obtain ⟨row,lk,rd⟩ := logical.locs _ mv
    obtain ⟨_,bk,wr⟩ := actual.locs _ mv
    cases Option.some.inj (lk.symm.trans bk)
    simp [rd,wr,compress,m,Function.update_idem,-List.mem_map]
  rw [logical.away _ m,actual.away _ m]
  cases h.lookup i <;> simp [compress,m,-List.mem_map]

def flood : Routine 124 10 :=
  .seq 8 ((Step.seqList [.clear 0,.const 1 6,.copy 34 3]).toRoutine 8) floodLoop

theorem flood_runs (owner : TaggedPoint → Word) {s : Store R_win 10}
    {j : PointerBridgeSearch.Links} (path : Tagged s.heap vs j)
    (nd : (vs.flatMap CutList.pair).Nodup) (live : ∀ w ∈ vs, w.addr ∈ s.heap)
    (cur : s.reg (win 34) = TaggedLane.after vs) :
    ∃ t, (flood.bank spare).Runs s t (8*vs.length+7) s.size ∧
      ∃ g, Committed s.heap g owner vs ∧
      Packed (fun i => i ∈ vs.map Loc.addr) g t.heap ∧
      (∀ i : Fin 124, i = 4 ∨ 7 ≤ i.val → t.reg (win i) = s.reg (win i)) := by
  have rows : Flooding s.heap vs := by
    intro l v r e
    obtain ⟨_,_,_,_,rd⟩ := TaggedLane.read path e
    exact ⟨_,rd,rfl,rfl,live _ (by simp [e])⟩
  let a := windowBank s
  let u := ((a.put 0 .nil).put 6 (.scalar 1)).put 3 (a.reg 34)
  let begin_ : Step 124 10 := .seqList [.clear 0,.const 1 6,.copy 34 3]
  have init : (begin_.toRoutine 8).Runs a u 5 a.size :=
    (Step.sound _ _ (show begin_.exec a = some u from rfl)).1
  obtain ⟨t,run,out,keep⟩ := floodLoop_runs (start:=u) nd rows cur rfl rfl
  have all : flood.Runs a t (8*vs.length+7) a.size :=
    (Routine.seq_runs 8 init run).mono (by omega) (max_le le_rfl init.output_size)
  let extra := s.extra (R:=124) (K:=spare)
  have go := flood.bank_runs extra all
  rw [show a.extend extra = s from Store.extend_base _] at go
  obtain ⟨g,logical⟩ := realize owner nd live
  refine ⟨_,go,g,logical,realized logical out,?_⟩
  intro i hi
  have old := keep i (by omega) (by omega)
  simpa [Store.extend,win,u,Store.put,a,windowBank,Store.base,show i ≠ 0 by omega,
    show i ≠ 3 by omega,show i ≠ 6 by omega] using old

end DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
