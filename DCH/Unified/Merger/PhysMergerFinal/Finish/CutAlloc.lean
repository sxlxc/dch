module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.Stationary
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CutPicked
import Mathlib.Tactic

/-! Each surviving line is retained in place. The two allocation lists are empty. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore SpineFront
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical
open ArchivePath TaggedLane Crossing CutList Extract
namespace Retiring
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u u' : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f owned ext : Heap} {s : ArchivePath.State}
  {x data : Data} {a : Anchors} {lo hi : Loc} {rows : List (Bool × SiteData)} {l r : List ℕ}
  {vs : List Loc}
variable {base g k dst before rawHeap : Heap} {tab : IncidentTable} {ws : Port → Word}
  {mid : Machine} {d : Bool} {v z : Loc} {i : ℕ} {row : Row} {c : Cut}
  {gone : Finset Cut} {cs : List Cut}

open Start DisjointCoreBack DisjointCoreCreate RenewPrep MergerBands SymbolicCreate
variable {src out : Memory} {job : Work root I J K G u b flip p xs h f src out}
  {pre tail : List Loc} {left right : List Cut} {w : Renew.Window}

open TieBookWrapper (Mem)
open BackChain

variable {low_ : Choice job false} {high_ : Choice job true}

set_option maxHeartbeats 800000
set_option maxRecDepth 4096

variable {west : low_.Input} {east : high_.Input} {m : Mem}
  {sd : Bool} {z' : Choice job d} {j : Fin 10}


open FingerTree24Mut (Step)
open Stationary (Assessed)
variable {ls rs bank : Tip.Register}

def ignoreStep : Step (16+16) 10 := .seq (.clear 0) (.clear 1)
def alloc (b d : Bool) :=
  if d = b then pick d else Routine.seq 8 (ignoreStep.toRoutine 8) (choose d)
def allocTime (b d : Bool) :=
  if d = b then pickTime d else ignoreStep.cost + 1 + (chooseStep d).cost

def toRetire (b d : Bool) (ls rs : Tip.Register) :=
  if d = b then Tip.picked ls rs else []

theorem selected (verified : Assessed job d bank) :
    (bank 5 = .nil ∨ ∃ i, bank 5 = .ptr i) ∧
    ∀ i, bank 5 = .ptr i → bank 0 = .ptr i ∧
      ∃ c ∈ job.data.cuts b, c.addr = i ∧ ∃ v, ¬ Shorten.Place.More job.data b c v := by
  rcases verified.seen.1 with nil|⟨j,hit⟩
  · simp [verified.miss nil]
  obtain ⟨c,l,r,v,mc,addr,_,_,_,_,eq,_⟩ := verified.hit j hit
  by_cases more : Shorten.Place.More job.data b c v
  · simp [eq,more]
  rw [ite_eq_right more] at eq
  refine ⟨.inr ⟨_,eq⟩,?_⟩
  intro i e
  obtain rfl := Word.ptr.inj (eq.symm.trans e)
  exact ⟨hit,c,mc,addr,v,more⟩

theorem pending (left : Assessed job false ls) (right : Assessed job true rs)
    (hit : i ∈ Tip.picked ls rs) :
    ∃ c ∈ job.data.cuts b, c.addr = i ∧ ∃ v, ¬ Shorten.Place.More job.data b c v := by
  unfold Tip.picked at hit
  split at hit
  next h =>
    obtain rfl := List.mem_singleton.mp hit
    exact ((selected left).2 _ h).2
  next h _ =>
    obtain rfl := List.mem_singleton.mp hit
    exact ((selected right).2 _ h).2
  contradiction

structure Chosen (ls rs : Tip.Register) (g : Heap) (z : Choice job d) : Prop where
  cuts : z.cs.map Cut.addr = toRetire b d ls rs
  focus : z = Choice.idle job d ∨ ∃ i, z.Focus g i
  single : z.cs.length ≤ 1
  span : z.vs.length ≤ 3

theorem Chosen.idle (a : Chosen ls rs g z') (empty : toRetire b d ls rs = []) :
    z' = Choice.idle job d := by
  rcases a.focus with eq|⟨_,_,_,_,_,eq,_⟩
  · exact eq
  have hit := a.cuts.trans empty
  simp [eq] at hit

theorem alloc_runs (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip)
    (sub : HeapSub job.ext g) (left : Assessed job false ls) (right : Assessed job true rs)
    (d : Bool) :
    ∃ z : Choice job d, (alloc b d).Runs (answers root (ls 5) (rs 5) g) (z.registers g)
      (allocTime b d) g.keys.card ∧ Chosen ls rs g z := by
  by_cases eq : d = b
  · subst d
    have known : Tip.picked ls rs ⊆ (job.data.cuts b).map Cut.addr := by
      intro i hit
      obtain ⟨c,mc,addr,_⟩ := pending left right hit
      exact List.mem_map.mpr ⟨c,mc,addr⟩
    have e : (if ls 5 = .nil then rs 5 else ls 5) = front (Tip.picked ls rs) := by
      rcases (selected left).1 with l|⟨_,l⟩ <;> rcases (selected right).1 with r|⟨_,r⟩ <;>
        simp [Tip.picked,l,r] <;> rfl
    have first := pickStep_exec (root:=root) (g:=g) (l:=ls 5) (r:=rs 5)
    rw [e] at first
    obtain ⟨z,go,ids,focus⟩ := choose_runs actual edit sub known (Tip.small ..)
    rw [alloc,allocTime,ite_eq_left rfl,ite_eq_left rfl]
    refine ⟨z,(Routine.seq_runs _ (Step.sound _ 8 first).1 go).mono le_rfl
      (max_le le_rfl le_rfl),by simpa [toRetire] using ids,focus,?_,?_⟩
    · rw [←List.length_map (f:=Cut.addr),ids]
      exact Tip.small ..
    rcases focus with rfl | ⟨i,fo⟩
    · exact Nat.zero_le _
    have hit : i ∈ Tip.picked ls rs := by
      obtain ⟨_,_,_,_,a,c,_⟩ := fo
      simp [←ids,a,c]
    obtain ⟨_,_,addr,v,no⟩ := pending left right hit
    exact fo.short addr no
  have first : ignoreStep.exec (answers root (ls 5) (rs 5) g) = some (seed root .nil g) := by
    simp [ignoreStep,Step.exec,Store.put]
    congr 1
    funext k
    fin_cases k <;> rfl
  have second := Choice.exec_idle ((view_ext actual edit d).sub sub)
  rw [alloc,allocTime,ite_eq_right eq,ite_eq_right eq]
  exact ⟨_,(Routine.seq_runs _ (Step.sound _ 8 first).1 (Step.sound _ 8 second).1).mono
    le_rfl (max_le le_rfl le_rfl),by rw [toRetire,ite_eq_right eq];rfl,
    .inl rfl,Nat.zero_le _,Nat.zero_le _⟩

end Retiring
end DCH.Unified.Merger.PhysMergerFinal.Finish
