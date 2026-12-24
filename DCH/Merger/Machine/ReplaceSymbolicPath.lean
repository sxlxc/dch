module

public import DCH.Merger.Machine.ReplaceSymbolicPublic
public import DCH.Merger.Machine.ReplaceSymbolicCandidates
public import DCH.Merger.Machine.ReplaceUniformPath

import Mathlib.Tactic

/-! Each admitted raw call charges its source decoder and candidate
packet inside the manager clock. The separate search charge is added
once for the same invocation. The two-call path shares the exact
intermediate tagged store. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open CertificateEventDelta EqualityIndex Historical GuardIndex LostEquality Publish
open WorkingGuard Reestablish
open Cslib.Algorithms.Lean CreateShortcuts ReverseJobs
open ReversePatch
open scoped Classical


variable {I : Inputs} {d : Bool} {p lo hi : Point} {L : List Point}
local notation "J" => I.replace d p L
local notation "S" => List.toFinset (Inputs.side I (!d))
local notation "V" => List.toFinset (Inputs.side I d)
local notation "T" => List.toFinset (Inputs.side J d)


namespace Direct.Symbolic
open Filter
open Specialized (Setting)
open Labelled (Manager)
variable {Y : Inputs}
namespace Online.Search
open Augment (Invocation TraceForm)
open Direct.Symbolic.Uniform (Projected Tagged Step Tags)
open Labelled (Core)
variable {s : Setting} {A : Finset Point} {b u : Core s.inner} {a : Invocation s}
  {v : State scale} {loc : LocatorTable} {out : CallResult (State scale)}
local notation "after_" => I.replace d p L
local notation "range_" => Inputs.points I ∪ Inputs.points (Inputs.replace I d p L)
local notation "charge_" => Uniform.potential meter
local notation "unit_" => Uniform.rate meter
local notation "machine_" => Uniform.ops meter

structure CheckedStep (s : Setting) (A : Finset Point) (b : Core s.inner) (a : Invocation s)
    (u : Core s.inner) (clock : ℕ) : Prop where
  call : Step augmentation s A b a u
  checked : ∃ I Y H K loc next p,Tags s A b a u I Y H K loc next p ∧
      Issued s b.raw a.d a.id p a.packet a.out clock ∧
      Verified s (s.inner.pad b.raw.inputs) a.d p u Y K a.fee

theorem checked_step (sub : A⊆s.domain) (step : Step augmentation s A b a u) :
    ∃clock,CheckedStep s A b a u clock := by
  obtain ⟨I,Y,H,K,loc,next,p,info⟩ := step.tags
  have edit := s.cover.edit info.domain.within info.after.within info.legal
  have run := step.run
  rw [info.handle] at run
  obtain ⟨clock,reads⟩ := issued info.stored.ready edit info.removed run
  rw [←info.handle] at reads
  refine ⟨clock,step,I,Y,H,K,loc,next,p,info,reads,?_⟩
  obtain ⟨q,read,_,measured⟩ := step.charged
  rw [info.handle] at read
  have got := (Bordered.read info.stored.ready p (Tie.visible_point info.legal.exposed)).1
  obtain rfl := Option.some.inj (read.symm.trans got)
  rw [←step.state] at measured
  have pre := info.domain.geometry s.cover
  have post := (info.renewed.domain s.code K).geometry s.cover
  have ok := s.cover.legal info.domain.within info.domain.legal
  have old := info.stored.ready.1
  have new_ := info.returned.ready.1
  apply measured.verified info.returned (info.later.trans sub) (L:=a.packet)
  · rw [old];exact ok
  · rw [old];exact edit
  · exact info.removed
  · rw [old];exact pre.1
  · rw [new_];exact post.1
  · rw [old];exact pre.2
  · rw [new_];exact post.2
  · rw [old,new_,s.cover.commute info.domain.within info.legal.present,info.effect]

inductive CheckedTrace (s : Setting) (A : Finset Point) :
    Core s.inner → List (Invocation s) → List ℕ → Core s.inner → Prop where
  | nil {b : Core s.inner} : CheckedTrace s A b [] [] b
  | cons {b u z : Core s.inner} {a : Invocation s} {xs : List (Invocation s)}
      {clock : ℕ} {clocks : List ℕ} (first : CheckedStep s A b a u clock)
      (rest : CheckedTrace s A u xs clocks z) :
      CheckedTrace s A b (a::xs) (clock::clocks) z

variable {xs : List (Invocation s)} {clocks : List ℕ}

theorem checked_trace (sub : A⊆s.domain) (trace : Tagged augmentation s A b xs u) :
    ∃clocks,CheckedTrace s A b xs clocks u := by
  induction trace with
  | nil => exact ⟨[],.nil⟩
  | cons step _ ih =>
    obtain ⟨clock,checked⟩ := checked_step sub step
    obtain ⟨clocks,tail⟩ := ih
    exact ⟨clock::clocks,.cons checked tail⟩

theorem CheckedTrace.member (trace : CheckedTrace s A b xs clocks u) (mem : a∈xs) :
    ∃v w clock,clock∈clocks ∧ CheckedStep s A v a w clock := by
  induction trace with
  | nil => simp at mem
  | cons first _ ih =>
    rcases List.mem_cons.mp mem with rfl|later
    · exact ⟨_,_,_,List.mem_cons_self,first⟩
    obtain ⟨v,w,k,hit,step⟩ := ih later
    exact ⟨v,w,k,List.mem_cons_of_mem _ hit,step⟩

/-- The gate includes 32 of the 128 fixed ticks. The other 96 and
the candidate packet's 56 fixed ticks account for the constant 152. -/
theorem CheckedTrace.cost (trace : CheckedTrace s A b xs clocks u) :
    clocks.length=xs.length ∧ clocks.sum≤656*xs.length ∧
    clocks.sum+22*(xs.map (fun a => a.packet.length)).sum+152*xs.length≤
      (xs.map (fun a => a.out.time)).sum := by
  induction trace with
  | nil => simp
  | cons first _ ih =>
    obtain ⟨_,_,_,_,_,_,_,_,reads,_⟩ := first.checked
    obtain ⟨bound,paid⟩ := reads.cost
    simp only [List.length_cons,List.map_cons,List.sum_cons]
    omega

def Path (I : Inputs) (d : Bool) (p : Point) (L : List Point) (loc : LocatorTable)
    (v : State scale) (out : CallResult (State scale)) :=
  ∀s,∀n : s∈out.state.support,∃m : s∈v.support,∃r xs clocks,
    Projected meter I d p L loc v out s m n r (xs.map Invocation.fee).sum ∧
    Tagged augmentation s (I.points ∪ (I.replace d p L).points)
      (v.view s m).core xs (out.state.view s n).core ∧
    r.time+(xs.map Invocation.fee).sum=out.time ∧
    TraceForm s d L xs ∧ xs.length≤2 ∧ (xs.map (fun a => a.packet.length)).sum≤1+L.length ∧
    CheckedTrace s (I.points ∪ (I.replace d p L).points)
      (v.view s m).core xs clocks (out.state.view s n).core ∧
    clocks.length=xs.length ∧ clocks.sum≤656*xs.length ∧
    clocks.sum+22*(xs.map (fun a => a.packet.length)).sum+152*xs.length≤
      (xs.map (fun a => a.out.time)).sum ∧
    (xs.map (fun a => a.out.time)).sum≤r.time

theorem path (ready : Rep v I loc) (edit : LegalReplace I d p L)
    (run : (machine_).replace v d (loc.locate p) L out) : Path I d p L loc v out := by
  intro s n
  obtain ⟨m,r,k,xs,proj,trace,fees,form,clock⟩ :=
    Uniform.project_path augmentation (M:=meter) rfl ready edit run n
  subst k
  obtain ⟨clocks,checked⟩ := checked_trace (Finset.union_subset proj.domain proj.after) trace
  obtain ⟨size,bound,paid⟩ := checked.cost
  exact ⟨m,r,xs,clocks,proj,trace,proj.time,form,form.counts.1,form.counts.2,
    checked,size,bound,paid,clock⟩

end Online.Search

end Direct.Symbolic

end DCH.Merger.Physical.PaperReplace
