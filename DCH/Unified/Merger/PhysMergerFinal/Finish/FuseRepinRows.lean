module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseRepin
import Mathlib.Tactic

/-! The data needed to restore pins survive previous writes. -/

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



open Seek
variable {job : Job}

structure Anchored (h : Heap) (job : Job) (vs : List Loc) : Prop where
  origin : TaggedPointRow h job.west.vertex.cache job.west.vertex.point
  get : ∀ v ∈ vs, Cached h v
  adjacent : ∀ l r xs, vs = l::r::xs → Slot h l.addr 1 (.ptr r.addr)
  distinct : (vs.map Loc.addr).Nodup

private theorem keepTag {p : TaggedPoint} (tag : TaggedPointRow h i p) :
    TaggedPointRow (setPin job v h) i p := by
  obtain ⟨_,lk,fst,snd,thd⟩ := tag
  obtain ⟨_,rd,old,_⟩ := read_setPin (v:=v) (job:=job) lk
  exact ⟨_,rd,(old _ (by decide)).trans fst,(old _ (by decide)).trans snd,(old _ (by decide)).trans thd⟩

theorem Anchored.set (a : Anchored h job vs) (v : Loc) : Anchored (setPin job v h) job vs := by
  refine ⟨keepTag a.origin,?_,?_,a.distinct⟩
  · intro u mu
    obtain ⟨⟨_,lk,val⟩,tag⟩ := a.get u mu
    obtain ⟨_,rd,old,_⟩ := read_setPin (v:=v) (job:=job) lk
    exact ⟨⟨_,rd,(old _ (by decide)).trans val⟩,keepTag tag⟩
  intro l r xs same
  obtain ⟨_,lk,val⟩ := a.adjacent _ _ _ same
  obtain ⟨_,rd,old,_⟩ := read_setPin (v:=v) (job:=job) lk
  exact ⟨_,rd,(old _ (by decide)).trans val⟩

end DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse
