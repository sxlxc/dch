module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.DeckCopies
import Mathlib.Tactic

/-! A shortened tip replaces exactly one copy while retaining the two deck links. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreFront DisjointCoreWindow PerturbCmp Filter
open SpineCore SpineBack MergerBands
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Heap Name Split volume values delivered)
open scoped Classical
open Start.Launch (StageWidth Report Register Refreshed)
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {src out : Start.Memory} {mid : Start.CursorMem}
  {job : Start.Work root I J K G u b flip p xs h f src out}
open Start
open Start.Refinement (First RunMem Slots arena active)
open TwoPhaseEngine
open DisjointCoreTwoPhase (R_tp port saved)
open GuardWindowBridge.Schedule (Event)
variable {a : Start.Enclosed job mid} {target : RunMem} {elapsed : ℕ} {τ : Params}
  {N : ℕ} {events : List Event} {div : Heap}

open DisjointCoreTwoPhase
open GuardWindowBridge Schedule
open CertRefine.Seed (Contains)
variable {s y : DisjointCoreTwoPhase.State} {work : ℕ} {initial final : Refine.Scratch}
  {archive : Heap}

variable {first : First a target elapsed τ}

namespace Block
open Retiring
variable {r : Frame (3+N)}
  (q : Routed r y events div initial final s a elapsed work)


open DisjointCoreCreate.Relabel (Links)
variable {ids : List ℕ} {tags : Links} {x : Data} {tab : IncidentTable}
  {base : Heap} {D : Directory} {P : Invariant}

open Indexing hiding Routed
variable {q : Block.Routed r y events div initial final s a elapsed work} {ctx : Context q} {c : Block.Records q ctx}
namespace Body
variable (a' : Body q c)



open GraphRows (Raw)
variable {v : Loc} {word : Word} {g : Heap} {d : Bool} {w : SpineBack.Window}
  {name : Name} {row : TieBookWrapper.Row} {a'}

open PinCourse (Interval)
open Overlay Historical Set SpineCore.Init


open GraphRows
open DisjointCoreCreate.Relabel (loc)
variable {i : ℕ}


open Retiring
variable {z t : Cut}

open SpineCore.Init.Ends
open Shorten (Tried Place Assessed move installed nearField)
open Outlook (scratch)
variable {e : Bool} {ls rs bank : Tip.Register} {k dst : Heap}

theorem Follow.keep (s : Follow g z row)
    (frame : ∀ i ∈ z.ids, k.lookup i = g.lookup i) : Follow k z row := by
  obtain ⟨u,lk,low⟩ := s.head
  exact ⟨(frame _ (by simp [Cut.ids])).trans s.left,
    (frame _ (by simp [Cut.ids])).trans s.right,
    u,(frame _ List.mem_cons_self).trans lk,low⟩

theorem Follow.stable (s : Follow g z row)
    (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip)
    (mc : z ∈ job.data.cuts d) (step : Tried job e g ⟨bank,k⟩)
    (off : d = b → bank 0 ≠ .ptr z.addr) : Follow k z row := by
  rcases step.1.1 with nil|⟨i,hit⟩
  · exact (show k = g from step.2.2.1 nil).symm ▸ s
  obtain ⟨u,_,_,v,mu,rfl,_,place,res⟩ := step.2.2.2 i hit
  have diff : z.addr ≠ u.addr := fun eq => off (Outlook.joint_side mc mu eq)
    (hit.trans (congrArg Word.ptr eq.symm))
  have eq : k = if Place.More job.data b u v then installed g e u v else g := res.2.2.2.2
  rw [eq]
  split
  · apply s.keep
    intro j mj
    have sep : ∀ i ∈ u.ids, j ≠ i := fun i mi same =>
      cut_sep mc mu diff mj (same.symm ▸ mi)
    rw [Shorten.installed,updField_lookup_ne _ _ (mt Option.some.inj
      (nonloc actual edit mc place.live mj).symm),
      updField_lookup_ne _ _ (mt Option.some.inj (sep _ List.mem_cons_self).symm),
      Finmap.lookup_insert_of_ne _ (sep (tip e u).cache (by cases e <;> simp [Cut.ids,tip]))]
  exact s

theorem Follow.moving (s : Follow g z row)
    (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip)
    (mc : z ∈ job.data.cuts b) (mv : v ∈ job.data.lane b) (e : Bool) :
    Follow (installed g e z v) (move e z v) row := by
  have nd := cut_nd actual edit mc
  simp [Cut.ids] at nd
  let table := g.insert (tip e z).cache (cutPointRow v.point)
  have copy (i : ℕ) (mi : i ∈ z.ids) (diff : i ≠ z.addr) :
      (installed g e z v).lookup i = table.lookup i := by
    rw [Shorten.installed,updField_lookup_ne _ _ (mt Option.some.inj
      (nonloc actual edit mc mv mi).symm),
      updField_lookup_ne _ _ (mt Option.some.inj diff.symm)]
  have left := copy z.left.cache (by simp [Cut.ids]) (Ne.symm nd.1.1)
  have right := copy z.right.cache (by simp [Cut.ids]) (Ne.symm nd.1.2)
  obtain ⟨u,lk,low⟩ := s.head
  have rd : table.lookup z.addr = some u := by
    apply Eq.trans _ lk
    exact Finmap.lookup_insert_of_ne _ (by cases e;exact nd.1.2;exact nd.1.1)
  obtain ⟨r,read,eq⟩ := SpineFront.read_update rd (some z.addr) (nearField e) (.ptr v.cache)
  have head : (installed g e z v).lookup z.addr = some r := by
    rw [Shorten.installed,updField_lookup_ne _ _ (mt Option.some.inj
      (nonloc actual edit mc mv List.mem_cons_self).symm)]
    exact read
  have fields (j : Fin 10) (lt : j.val < 8) : r j = row j := by
    have ne : j ≠ nearField e := by rintro rfl;cases e <;> contradiction
    simpa [eq,ne] using low j lt
  cases e
  · refine ⟨left.trans ?_,right.trans ?_,r,head,fields⟩
    · exact (Finmap.lookup_insert_of_ne _ nd.2).trans s.left
    exact Finmap.lookup_insert _
  refine ⟨left.trans ?_,right.trans ?_,r,head,fields⟩
  · exact Finmap.lookup_insert _
  exact (Finmap.lookup_insert_of_ne _ (Ne.symm nd.2)).trans s.right

end Body
end Block
end DCH.Unified.Merger.PhysMergerFinal.Finish
