module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseResetMarks
import Mathlib.Tactic

/-! A physical replacement admits an exact description of all resulting active marks. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse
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



open AdjacentRun
open SpineCore (Enabled)
variable {dst : Data} {us : List Loc} {job : Job}
  {tab : IncidentTable} {h' g' : Heap}


theorem AdjacentRun.Processed.marked (p : Processed x h root d us dst g t gone)
    (old : Chord.State x root h') (lane : x.lane d = pre ++ us ++ tail) :
    ∃ lab : Relabeled x dst, RepairedMarks x dst us lab := by
  have inc : us ⊆ x.lane d := fun _ m => by simp [lane,m]
  rcases p.trace with ⟨rfl,_,rfl,_⟩|⟨cs,k,m,_,install⟩
  · exact ⟨Relabeled.refl _,⟨fun _ _ _ => rfl,by simp,by simp⟩⟩
  rcases install.born with ⟨few,rfl,_⟩|⟨l,mid,r,c,i,eq,ne,model,rfl,_⟩
  · exact ⟨.clear x d cs us,shortcut_wipe old inc few (fun _ => rfl)⟩
  cases mid with
  | nil => contradiction
  | cons v vs =>
    let src := cleared x d cs us
    let lab := (Relabeled.clear x d cs us).trans
      (Relabeled.add src d (src.cuts d) c ((v::vs).map (wipe us)))
    have sub : v::vs ⊆ us := fun q mq => by rw [eq];exact List.mem_append_left _ (.tail _ mq)
    have info (u : Loc) : (Relabel.loc lab.tags u).shortcut =
        if u.addr ∈ (v::vs).map Loc.addr then some c.addr else
          if u.addr ∈ us.map Loc.addr then none else u.shortcut := by
      change (paint c.addr ((v::vs).map (wipe us)) (wipe us u)).shortcut = _
      rw [paint,cleared_addresses];rfl

    have nd := (old.lanes d).unique
    rw [lane,List.map_append,List.map_append,List.nodup_append,List.nodup_append] at nd
    have nd' := nd.1.2.1
    rw [eq,List.map_append,List.nodup_append,List.map_cons,List.nodup_cons] at nd'
    have bare : (Relabel.loc lab.tags l).shortcut = none := by
      rw [info,ite_eq_right nd'.1.1]
      exact ite_eq_left (List.mem_map_of_mem (by simp [eq]))
    have far : (Relabel.loc lab.tags r).shortcut = none := by
      have no : r.addr ∉ (v::vs).map Loc.addr :=
        fun m => nd'.2.2 _ (.tail _ m) _ (by simp) rfl
      rw [info,ite_eq_right no]
      exact ite_eq_left (List.mem_map_of_mem (by simp [eq]))
    have all (w) (mw : w ∈ v::vs) : (Relabel.loc lab.tags w).shortcut = some c.addr := by
      rw [info,ite_eq_left (List.mem_map_of_mem mw)]
    refine ⟨lab,⟨?_,?_,?_⟩⟩
    · intro w mw off
      have one := address_out old inc mw off
      have two : w.addr ∉ (v::vs).map Loc.addr := fun m => one (List.map_subset _ sub m)
      rw [info,ite_eq_right two,ite_eq_right one]
    · intro w mw
      rw [eq,List.getLast?_concat] at mw
      cases Option.some.inj mw
      exact far
    have cut := lane.trans (congrArg (fun z => pre++z++tail) eq)
    exact eq.symm ▸ large_reset p.state lab cut bare far all

end DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse
