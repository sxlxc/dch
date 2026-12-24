module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CutChoose
public import DCH.Unified.Merger.PhysMergerFinal.Finish.Ends
import Mathlib.Tactic

/-! Combine the two constant-size tip probes into a physical window.
The blank side uses a nil result for both probes. -/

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
variable {ls rs : Tip.Register}

def pickStep : Step (16+16) 10 :=
  .seq (.ifEq 0 8 (.copy 1 0) .skip) (.clear 1)

def pick (d : Bool) := Routine.seq 8 (pickStep.toRoutine 8) (choose d)
def pickTime (d : Bool) := pickStep.cost + 1 + (chooseStep d).cost

def answers (root : ℕ) (l r : Word) (g : Heap) : Store (16+16) 10 :=
  Banks.store ![l,r,.nil,.nil,.nil,.nil,.nil,.nil,.nil,.ptr root,.nil,.nil,.nil,.nil,.nil,.nil]
    (fun _ : Fin 16 => .nil) g

theorem pickStep_exec {l r : Word} :
    pickStep.exec (answers root l r g) =
      some (seed root (if l = .nil then r else l) g) := by
  have head : (answers root l r g).reg 0 = l := rfl
  have next : (answers root l r g).reg 1 = r := rfl
  have nil : (answers root l r g).reg 8 = .nil := rfl
  simp only [pickStep,Step.exec,Store.put,head,next,nil]
  split
  · simp
    congr 1
    funext k
    fin_cases k <;> rfl
  simp
  congr 1
  funext k
  fin_cases k <;> rfl

theorem pick_runs (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip)
    (sub : HeapSub job.ext g) (old : Chords job.x b) (seen : Tip.Seen job ls rs) :
    ∃ z : Choice job b, (pick b).Runs (answers root (ls 5) (rs 5) g) (z.registers g)
      (pickTime b) g.keys.card ∧ z.cs.map Cut.addr = Tip.picked ls rs ∧
      (z = Choice.idle job b ∨ ∃ i, z.Focus g i) ∧
      ∀ i, i ∈ z.cs.map Cut.addr ↔
        ∃ c ∈ job.x.cuts b, c.addr = i ∧ ¬ Avoids job.a.pivot.point c.symbolic := by
  have known : Tip.picked ls rs ⊆ (job.data.cuts b).map Cut.addr := by
    intro i hit
    rcases (seen.picked_iff old).mp hit with l|r
    · obtain ⟨c,mc,eq,_⟩ := Shorten.current_tip job (east:=false) (l ▸
        (show Tip.Matches job false (ls 5) from seen false))
      exact List.mem_map.mpr ⟨c,mc,eq⟩
    obtain ⟨c,mc,eq,_⟩ := Shorten.current_tip job (east:=true) (r ▸
      (show Tip.Matches job true (rs 5) from seen true))
    exact List.mem_map.mpr ⟨c,mc,eq⟩
  have e : (if ls 5 = .nil then rs 5 else ls 5) = front (Tip.picked ls rs) := by
    have left : ls 5 = .nil ∨ ∃ i, ls 5 = .ptr i := (seen false).1
    have right : rs 5 = .nil ∨ ∃ i, rs 5 = .ptr i := (seen true).1
    rcases left with l|⟨_,l⟩ <;> rcases right with r|⟨_,r⟩ <;>
      simp [Tip.picked,l,r] <;> rfl
  have first := pickStep_exec (root:=root) (g:=g) (l:=ls 5) (r:=rs 5)
  rw [e] at first
  obtain ⟨z,go,eq,focus⟩ := choose_runs actual edit sub known (Tip.small ..)
  refine ⟨z,(Routine.seq_runs _ (Step.sound _ 8 first).1 go).mono le_rfl
    (max_le le_rfl le_rfl),eq,focus,?_⟩
  rw [eq]
  exact fun _ => seen.exact old edit

theorem Choice.Focus.short (ok : z'.Focus g i) (key : c.addr = i)
    (small : ¬ Shorten.Place.More job.data d c v) : z'.vs.length ≤ 3 := by
  obtain ⟨_,lo,hi,mid,_,_,span,_,mark,_⟩ := ok
  have nd := (addr_cut z'.span).of_map
  rw [span,List.nodup_append,List.nodup_cons] at nd
  have sub : mid ⊆ [v] := by
    intro y hy
    obtain ⟨my,hit⟩ := (mark _).mp hy
    rw [←key] at hit
    exact List.mem_singleton.mpr (by_contra fun ne => small ⟨_,my,hit,ne⟩)
  have len := nd.1.2.length_le_of_subset sub
  simp only [span,List.length_append,List.length_cons,List.length_nil] at *
  omega

end Retiring
end DCH.Unified.Merger.PhysMergerFinal.Finish
