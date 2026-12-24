module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCorePreserve
import Mathlib.Tactic

/-! Install the incidence addresses on source shells and preserve every off-chain row and the opposite guard field. -/
@[expose] public section
noncomputable section
namespace DCH.JoinDelete.Physical.ForkPath.Borrowed.Compact.Zig.Port.Host.Zip.Mirror.Core
open PointerMachine FingerTree.Code Merger Merger.Physical SourceSplice SharedHandle SharedHandle.Creation
open BridgeCode PaperReplace PaperReplace.Direct ClippedLookup Overlay ApplyShortcuts SpliceView
open HeapFrame (Names)
open scoped Classical

variable {h k : Storage} {i : ℕ} {I : Inputs} {d : Bool} {φ : Names} {manager : Direct.Active I}
local notation "initial_" => List.toFinset (Inputs.side I d)
open BridgeCode.Capture SharedHandle.Alignment TwoSource

namespace Guide
open Historical GuardIndex
variable {S V : Finset Point} {G : Finset Shortcut} {table : CandidateTable S}
local notation "End" => SiteEnd S V G
local notation "Line" => GuardSeek.Row S V G
variable {a b : SiteEnd S V G} {ss : Sites table a b} {g : Bool}

variable {id : Plan.Map} {xs ys : List (Plan.Label × ℝ)} {u : Storage}
variable {ps : List Point} {j : Storage} {c₁ c₂ cost : ℕ}

open FingerTree.Code.Flow
local notation "queries_" => (refs id (queue g ps))
local notation "events_" => (refs id (targets g ss))
local notation "markers_" => (rows g ss (markerAt id))

variable {src : List Cell} {loc : SiteEnd S V G → ℕ}
  {as_ : List ℕ} {m : Memory} {v : Storage}


/-- The source chain and its matching queue run in the same order.
For the reverse scan take both tails first. The address is carried
by the allocated incidence cell. -/
inductive Attach (h : Storage) (g : Bool) (id : Plan.Map) : List Cell → Storage → ℕ → Prop
  | nil : Attach h g id [] h 1
  | cons {x : Cell} {xs u t} : Attach h g id xs u t → x.addr∈u.keys →
      Attach h g id (x::xs)
        (setField u x.addr (GuardFingers.sourceField g) (.ptr (id (.record x.point)))) (t+4)

theorem Attach.keys (run : Attach h g id src k cost) : k.keys=h.keys := by
  induction run with
  | nil => rfl
  | cons _ _ ih => rw [set_keys,ih]

theorem attach (g : Bool) (id : Plan.Map) (live : ∀x∈src,x.addr∈h.keys) :
    ∃k,Attach h g id src k (4*src.length+1) := by
  induction src with
  | nil => exact ⟨h,.nil⟩
  | cons x xs ih =>
    obtain ⟨k,run⟩ := ih (fun _ m => live _ (.tail _ m))
    have here := live _ List.mem_cons_self
    rw [←run.keys] at here
    rw [List.length_cons,show 4*(xs.length+1)+1=4*xs.length+1+4 by omega]
    exact ⟨_,.cons run here⟩

theorem Attach.outside (run : Attach h g id src k cost) (off : i∉src.map Cell.addr) :
    k.lookup i=h.lookup i := by
  induction run with
  | nil => rfl
  | cons _ _ ih =>
    simp only [List.map_cons,List.mem_cons,not_or] at off
    unfold setField
    split
    · exact ih off.2
    rw [Finmap.lookup_insert_of_ne _ off.1,ih off.2]

theorem Attach.shield (run : Attach h g id src k cost) (sub : src.map Cell.addr⊆as_) :
    Shield h k as_ := by
  refine ⟨fun i _ off => run.outside (fun m => off (sub m)),?_⟩
  clear sub
  intro i f ne nf w rd
  induction run with
  | nil => exact rd
  | cons _ live ih =>
    have diff : f≠GuardFingers.sourceField g := by cases g <;> assumption
    simp [set_read live,diff,ih]

theorem Attach.other (run : Attach h g id src k cost) (f : Bool) (neq : f≠g) (i : ℕ) :
    read k i (GuardFingers.sourceField f)=read h i (GuardFingers.sourceField f) := by
  have diff : GuardFingers.sourceField f≠GuardFingers.sourceField g := by
    cases f <;> cases g <;> first | contradiction | decide
  induction run with
  | nil => rfl
  | cons _ live ih => simp [set_read live,diff,ih]

theorem Attach.attached (run : Attach h g id src k cost) (nd : (src.map Cell.addr).Nodup)
    (pts : src.map Cell.point=ps) : GuardFingers.Attached k g queries_ src := by
  have link : ∀x∈src,read k x.addr (GuardFingers.sourceField g)=some (.ptr (id (.record x.point))) := by
    clear pts
    induction run with
    | nil => simp
    | @cons y ys u t tail live ih =>
      obtain ⟨away,rest⟩ := List.nodup_cons.mp nd
      intro x m
      rcases List.mem_cons.mp m with rfl|in_
      · simp [set_read live]
      have ne : x.addr≠y.addr := fun eq => away (eq ▸ List.mem_map_of_mem in_)
      simp [set_read live,ne,ih rest _ in_]
  intro x m
  refine ⟨_,?_,link _ m⟩
  have mem : x.point∈ps := pts ▸ List.mem_map_of_mem m
  have pos : x.point∈(if g then ps.reverse else ps) := by split <;> simp [mem]
  exact List.mem_map.mpr ⟨(.record x.point,key g x.point.1),List.mem_map_of_mem pos,rfl⟩

end Guide

end DCH.JoinDelete.Physical.ForkPath.Borrowed.Compact.Zig.Port.Host.Zip.Mirror.Core
