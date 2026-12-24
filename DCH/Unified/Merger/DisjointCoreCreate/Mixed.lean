module
public import DCH.Unified.Merger.DisjointCoreCreate.Build
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreCreate
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore InitLane PerturbCmp CertRefine.PerturbBridge
open TieBookWrapper (Mem Heap Row Micro)
open MergerInit.Machine
open FingerTree24Mut (Step)
open scoped Classical

open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Padded Name)
open Filter

def mixedFrom (p : Loc) : List Loc → List (Loc × Loc)
  | [] => []
  | q::qs => if p.side = q.side then mixedFrom q qs else (p,q)::mixedFrom q qs

def mixed : List Loc → List (Loc × Loc)
  | [] => []
  | p::ps => mixedFrom p ps

def evalEdge (t : Params) (e : Loc × Loc) := (e.1.eval t,e.2.eval t)

private def tagOf (t : Params) (v : Loc) : SourceTag := ⟨v.eval t,!v.side,v.side⟩

theorem mixed_length (xs : List Loc) : (mixed xs).length ≤ xs.length := by
  cases xs with
  | nil => simp [mixed]
  | cons p ps =>
    suffices (mixedFrom p ps).length ≤ ps.length from by simp [mixed];omega
    induction ps generalizing p with
    | nil => simp [mixedFrom]
    | cons q qs ih =>
      rw [mixedFrom];split <;> simp only [List.length_cons] <;> specialize ih q <;> omega

private theorem mapped (t : Params) (p : Loc) (ps : List Loc) :
    (mixedFrom p ps).map (evalEdge t) =
      bridgesFrom (some (tagOf t p)) (ps.map (tagOf t)) := by
  induction ps generalizing p with
  | nil => rfl
  | cons q qs ih =>
    cases a : p.side <;> cases b : q.side <;>
      simp [mixedFrom,bridgesFrom,incoming,ih,tagOf,evalEdge,a,b]

variable {d : Directory} {I J : Inputs} {s : Store R_core 10} {x : Data} {u : Name}
  {f h : Heap} {t : Params}

private theorem source_tag (m : Merged d I f s x u h) (pad : Padded I J)
    (lanes : ∀ b, (x.lane b).map (Loc.eval t) = J.side b)
    (v : Loc) (mem : v ∈ x.hull) : SourceTag.ofPoint J (v.eval t) = tagOf t v := by
  have aux {b} (hv : v ∈ x.lane b) : v.side = b ∧ v.eval t ∈ J.side b := by
    rw [← lanes]
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hv
    exact ⟨((m.body.lanes b).cells i hi).1,List.mem_map_of_mem hv⟩
  rcases List.mem_append.mp (m.bare.hull mem) with l|r
  · obtain ⟨side,yes⟩ := aux (b:=false) l
    change v.eval t ∈ J.left at yes
    have no : v.eval t ∉ J.right := fun bad =>
      Finset.disjoint_left.mp pad.apart (List.mem_toFinset.mpr yes) (List.mem_toFinset.mpr bad)
    simp [SourceTag.ofPoint,tagOf,side,yes,no]
  obtain ⟨side,yes⟩ := aux (b:=true) r
  change v.eval t ∈ J.right at yes
  have no : v.eval t ∉ J.left := fun bad =>
    Finset.disjoint_left.mp pad.apart (List.mem_toFinset.mpr bad) (List.mem_toFinset.mpr yes)
  simp [SourceTag.ofPoint,tagOf,side,yes,no]

theorem Merged.bridges (m : Merged d I f s x u h) :
    ∀ᶠ t in levels, let J := painted t I ∅
      (mixed x.hull).map (evalEdge t) = (initialBridges J.left J.right).1 := by
  filter_upwards [m.geometry] with t g
  let J := painted t I ∅
  obtain ⟨pad,_,lanes,vis,_⟩ := g
  have eq : (staticUnion J.left J.right).1 = J.visible :=
    staticUnion_correct _ _ (pad.legal.1 ▸ (upperChain_increasing _).imp (fun lt => lt.le))
      (pad.legal.2 ▸ (upperChain_increasing _).imp (fun lt => lt.le))
  have tags : J.visible.map (SourceTag.ofPoint J) = x.hull.map (tagOf t) := by
    rw [← vis,List.map_map]
    exact List.map_congr_left (source_tag m pad lanes)
  change _ = (initialBridges J.left J.right).1
  simp only [initialBridges,eq,(annotate_correct J pad.legal).1,tags]
  cases x.hull with
  | nil => rfl
  | cons p ps => exact mapped t p ps

theorem Merged.has_bridge (m : Merged d I f s x u h) : mixed x.hull ≠ [] := by
  obtain ⟨t,g,e⟩ := (m.geometry.and m.bridges).exists
  exact fun bad => g.2.2.2.2 (e.symm.trans (by rw [bad];rfl))

end DCH.Unified.Merger.DisjointCoreCreate
