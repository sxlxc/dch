module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseCleanChunk
import Mathlib.Tactic

/-! Clear pins over one eligible interval without visiting the interiors of old cuts. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse.AdjacentRun
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreCreate SymbolicCreate
open TieBookWrapper (Heap Row Split Mem Code Micro)
open FingerTree24Mut (Step)
open PerturbCmp Filter
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {h g f : Heap} {root i j : ℕ} {d : Bool} {l r v : Loc} {vs : List Loc}
  {top : Option ℕ} {s : Mem} {c : Cut}

variable {p q : Option ℕ} {a z : Loc} {x : Data} {pre tail : List Loc}

open DisjointCoreWindow
variable {cs left right : List Cut} {u : Cut} {b : Bool} {row : Row}

open Chord
variable {I : Params → Inputs} {y : Loc} {xs ys past mid rest : List Loc}
  {base : Heap} {gone : List Cut} {n : ℕ}

variable {k : Heap} {t : Mem}

open MarkerGap
variable {S T : Finset Point} {H : Finset Shortcut} {gap : MarkerGap S T H}
  {w : Shortcut} {τ : Params}



def washLoop : Code := repeatWhileNeq 0 8 8 (wipeOne.toRoutine 8)

theorem washLoop_runs (a : State x root h)
    (links : ∀ b, Links h root b (x.cuts b)) (mask : Compressed x h s.heap) (ok : Allowed x h)
    (lane : x.lane d = pre ++ vs ++ tail)
    (west : Separate vs pre) (east : Separate vs tail)
    (stop : vs ≠ [] → vs.getLast? = some r)
    (pos : s.reg 0 = front (vs.map Loc.addr)) (safe : Safe root r s) (le : score vs ≤ n) :
    ∃ t, washLoop.Runs s t (20 * score vs + 1) s.size ∧ Safe root r t ∧
      t.reg 3 = s.reg 3 ∧ t.heap = rinse s.heap vs := by
  induction n using Nat.strong_induction_on generalizing h s vs pre with
  | h n ih =>
    cases vs with
    | nil =>
      have done : washLoop.Runs s s 1 s.size := whileNeq_done (pos.trans safe.2.2.2.symm)
      exact ⟨_,done.mono (by omega) le_rfl,safe,rfl,rfl⟩
    | cons v vs =>
      obtain ⟨z,mid,xs,span,last,apart,bill,drift,pin⟩ :=
        clean_chunk a (links d) mask ok lane west east
      have trip : x.lane d = pre ++ ((v::mid)++xs) ++ tail := by rw [lane,←span]
      obtain ⟨init,end_⟩ := List.getLast?_eq_some_iff.mp last
      have here : x.lane d = (pre++init) ++ z::(xs++tail) := by rw [trip,end_];simp
      have bound := stop (by simp)
      rw [span,end_,List.append_assoc,List.singleton_append] at bound
      have last' : (z::xs).getLast? = some r := by simpa using bound
      have next := follow_of_lane (Frame.init a (links d) mask) here last'
      have mv : v ∈ x.lane d := by simp [trip]
      have loc : x.lane d = pre ++ v::(vs++tail) := by simp [lane]
      obtain ⟨_,rd,key,_⟩ := line a loc
      obtain ⟨_,old,_⟩ := (cache a mv).1
      have live := Finmap.mem_of_lookup_eq_some
        ((mask.outside (off_addr (b:=d) a mv).2.2).trans old)
      obtain ⟨u,one,valid,left,cur,hp⟩ := wipeOne_runs drift
        ⟨_,mask.read rd,(compress_other (by decide)).trans key⟩ live next pos safe

      have head : v::mid ⊆ x.lane d := by intro u m;rw [trip];simp at m ⊢;tauto
      rw [←pin] at hp
      obtain ⟨a',ls,comp⟩ := wash_state a links mask head
      rw [←hp] at comp
      have sub : xs ⊆ v::vs := by rw [span]; exact List.subset_append_right ..
      have later : x.lane d = (pre++v::mid) ++ xs ++ tail := by simp [trip]
      have past' : Separate xs (pre++v::mid) := by
        intro u mu i e w mw
        rcases List.mem_append.mp mw with m|m
        · exact west _ (sub mu) _ e w m
        exact apart _ mu _ e w m
      have stop' : xs ≠ [] → xs.getLast? = some r := by
        intro nz
        cases xs with
        | nil => contradiction
        | cons w ys => simpa using last'
      obtain ⟨t,run,valid',left',heat⟩ := ih (score xs) (by omega) a' ls comp ok.rinse later past'
        (fun _ m => east _ (sub m)) stop' cur valid le_rfl
      have ne : s.reg 0 ≠ s.reg 8 := by
        change s.reg 0 = .ptr v.addr at pos
        simp [pos,safe.2.2.2]
      refine ⟨t,(whileNeq_step ne one run).mono (by omega) (by simpa using one.output_size),
        valid',left'.trans left,?_⟩
      rw [heat,hp,span,rinse_append]

end DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse.AdjacentRun
