module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreAttached
import Mathlib.Tactic

/-! Resolve ordered sample requests using a single forward scan and charge every skipped row. -/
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

open FingerTree.Code.Flow
namespace Plan

variable {id : Map} {ls : List Label} {rs : Entries} {cost : ℕ} {u : Storage}

/-- One monotone pass over the sample stream for an ordered list of
requests. The comparison is only on the columns. At a hit return the
actual pointer carried by the stream, consuming both heads. -/
def gather : List (Point × ℕ) → List Point → List ℕ × ℕ
  | [],_ => ([],1)
  | _::_,[] => ([],1)
  | (p,i)::xs,q::qs =>
    if p.1=q.1 then
      let r := gather xs qs
      (i::r.1,r.2+6)
    else
      let r := gather xs (q::qs)
      (r.1,r.2+3)

abbrev Increasing (ps : List Point) := ps.Pairwise (fun p q => p.1<q.1)
def sourced (f : Point→ℕ) (ps : List Point) := ps.map (fun p => (p,f p))

theorem gather_ok (f : Point→ℕ) {ps qs : List Point} (src : Increasing ps) (req : Increasing qs)
    (sub : qs⊆ps) :
    (gather (sourced f ps) qs).1=qs.map f ∧ (gather (sourced f ps) qs).2≤6*ps.length+1 := by
  induction ps generalizing qs with
  | nil =>
    have nil : qs=[] := List.eq_nil_iff_forall_not_mem.mpr (fun _ m => List.not_mem_nil (sub m))
    subst qs
    exact ⟨rfl,by simp [sourced,gather]⟩
  | cons p ps ih =>
    cases qs with
    | nil => exact ⟨rfl,by simp [sourced,gather]⟩
    | cons q qs =>
      obtain ⟨lower,tail⟩ := List.pairwise_cons.mp src
      obtain ⟨above,rest⟩ := List.pairwise_cons.mp req
      have mq := List.mem_cons.mp (sub (List.mem_cons_self (a:=q)))
      have le : p.1≤q.1 := mq.elim (by rintro rfl;exact le_rfl) (fun m => (lower _ m).le)
      have remain : qs⊆ps := by
        intro x mx
        exact (List.mem_cons.mp (sub (.tail _ mx))).resolve_left
          (by rintro rfl; exact (above _ mx).not_ge le)
      simp only [sourced,List.map_cons,gather,List.length_cons]
      split
      · rename_i eq
        have same := mq.resolve_right (fun m => (lower _ m).ne eq)
        obtain ⟨got,paid⟩ := ih tail rest remain
        unfold sourced at got paid
        exact ⟨congrArg₂ List.cons (congrArg f same.symm) got,by omega⟩
      rename_i ne
      have mem := mq.resolve_left (by rintro rfl; exact ne rfl)
      obtain ⟨got,paid⟩ := ih tail req (List.cons_subset.mpr ⟨mem,remain⟩)
      unfold sourced at got paid
      exact ⟨got,by omega⟩

end Plan

end DCH.JoinDelete.Physical.ForkPath.Borrowed.Compact.Zig.Port.Host.Zip.Mirror.Core
